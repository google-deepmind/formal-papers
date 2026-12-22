/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Convex.MaxAffineEnvelope
public import PaperLib.Optimization.FirstOrder.BregmanIteration
public import PaperLib.Optimization.TrustRegion.ProjectedGradient

/-!
# Projected Subgradient Trajectories and Weighted Moving-Reference Inequalities

Constrained Hilbert subdifferential calculus, 1-based projected and normalized subgradient
trajectories, weighted moving-reference Lyapunov inequalities, and best-iterate / ergodic
convergence rates on real inner product spaces.

## Main declarations

- **Constrained subdifferentials & bounded subgradients on `X`**: `Optimization.subdiffOn`,
  `Optimization.mem_subdiffOn_iff`, `Optimization.isMinOn_iff_zero_mem_subdiffOn`,
  `Optimization.IsSubdifferentiableOn`, `Optimization.IsSubdifferentiableOn.mono`,
  `Optimization.IsSubdifferentiableOn.convexOn`, `Optimization.HasBoundedSubgradOn`,
  `Optimization.HasBoundedSubgradOn.mono`, `Optimization.HasBoundedSubgradOn.nonneg`,
  `Optimization.HasBoundedSubgradOn.eq_of_zero`,
  `Optimization.hasBoundedSubgradOn_of_lipschitzWith`,
  `Optimization.hasBoundedSubgradOn_univ_of_lipschitzWith`,
  `Optimization.maxAffineFun_eq_and_mem_activeMaxAffineSet`,
  `Optimization.mem_hilbertSubdiff_maxAffineFun_of_mem_activeMaxAffineSet`,
  `Optimization.mem_subdiffOn_maxAffineFun_of_mem_activeMaxAffineSet`,
  `Optimization.isSubdifferentiableOn_maxAffineFun`,
  `Optimization.hasBoundedSubgradOn_maxAffineFun`,
  `Optimization.hasBoundedSubgradOn_univ_maxAffineFun`.
- **1-based projected & normalized trajectories**: `Optimization.projSubgradStep`,
  `Optimization.projSubgradStep_mem`, `Optimization.norm_projSubgradStep_sub_le`,
  `Optimization.IsProjSubgradTraj`, `Optimization.IsProjSubgradTraj.mem_of_le`,
  `Optimization.IsProjSubgradTraj.exists_extended_subgrad`,
  `Optimization.projNormSubgradStep`, `Optimization.projNormSubgradStep_eq_projSubgradStep`,
  `Optimization.IsProjNormSubgradTraj`, `Optimization.IsProjNormSubgradTraj.isProjSubgradTraj`,
  `Optimization.IsProjNormSubgradTraj.mem_of_le`.
- **Weighted moving-reference inequality & rates**: `Optimization.subgradRefCoeff`,
  `Optimization.subgradRefCoeff_last`, `Optimization.sum_subgradRefCoeff`,
  `Optimization.weighted_subgrad_ref_ineq`, `Optimization.weighted_subgrad_ref_gap_ineq`,
  `Optimization.sum_mul_sub_le_of_isProjSubgradTraj`, `Optimization.best_iterate_sub_le_of_norm_le`,
  `Optimization.best_iterate_sub_le_of_isProjSubgradTraj`, `Optimization.ergodicSubgradAvg`,
  `Optimization.ergodicSubgradAvg_mem`, `Optimization.ergodicSubgradAvg_sub_le_of_norm_le`,
  `Optimization.ergodicSubgradAvg_sub_le_of_isProjSubgradTraj`,
  `Optimization.best_iterate_sub_le_div_sqrt`, `Optimization.ergodicSubgradAvg_sub_le_div_sqrt`.
- **Non-vacuity & sharpness witnesses**:
  `Optimization.exists_constrained_projSubgradTraj_closedBall`,
  `Optimization.exists_boundedSubgradOn_closedBall_not_univ`,
  `Optimization.exists_jump_without_isSubdifferentiableOn`.

## References

* Moslem Zamani, François Glineur, *Exact convergence rate of the last iterate in subgradient
  methods*, arXiv:2307.11134 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Set BigOperators
open scoped InnerProductSpace NNReal

namespace Optimization

private lemma finset_Icc_one_succ (m : ℕ) :
    Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
  ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega

/-! ### 1. Constrained Hilbert subdifferentials and bounded subgradient predicates -/

section SubdiffOn

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Constrained Hilbert subdifferential `∂_X f(x)` of `f : E → ℝ` relative to `X : Set E`, defined
as `TauCeti.subdifferential (innerₗ E)` of the extended-real indicator extension of `f` to `X`. -/
noncomputable def subdiffOn (X : Set E) (f : E → ℝ) (x : E) : Set E :=
  TauCeti.subdifferential (innerₗ E)
    (fun z ↦ @ite EReal (z ∈ X) (Classical.propDecidable _) (f z : EReal) ⊤) x

/-- Definitional unfolding of `subdiffOn`. -/
theorem subdiffOn_def (X : Set E) (f : E → ℝ) (x : E) :
    subdiffOn X f x = TauCeti.subdifferential (innerₗ E)
      (fun z ↦ @ite EReal (z ∈ X) (Classical.propDecidable _) (f z : EReal) ⊤) x := rfl

/-- At `x ∈ X`, `g ∈ subdiffOn X f x` iff `f x + ⟪g, y - x⟫_ℝ ≤ f y` for all `y ∈ X`. -/
@[simp, grind =] theorem mem_subdiffOn_iff {X : Set E} {f : E → ℝ} {x g : E} (hx : x ∈ X) :
    g ∈ subdiffOn X f x ↔ ∀ y ∈ X, f x + ⟪g, y - x⟫_ℝ ≤ f y := by
  rw [subdiffOn_def, TauCeti.mem_subdifferential_iff]
  simp only [hx, ↓reduceIte, ne_eq, EReal.coe_ne_bot, EReal.coe_ne_top, not_false_eq_true, true_and]
  refine ⟨fun h y hy ↦ ?_, fun h y ↦ ?_⟩
  · simpa only [hy, ↓reduceIte, ← EReal.coe_add, EReal.coe_le_coe_iff, innerₗ_apply_apply,
      real_inner_comm] using h y
  · by_cases hy : y ∈ X
    · simpa only [hy, ↓reduceIte, ← EReal.coe_add, EReal.coe_le_coe_iff, innerₗ_apply_apply,
        real_inner_comm] using h y hy
    · simp [hy]

/-- Outside `X`, the constrained Hilbert subdifferential is empty. -/
theorem subdiffOn_of_notMem {X : Set E} {f : E → ℝ} {x : E} (hx : x ∉ X) : subdiffOn X f x = ∅ := by
  rw [subdiffOn_def]; exact TauCeti.subdifferential_eq_empty_of_eq_top (innerₗ E) (by simp [hx])

@[simp, grind =] theorem subdiffOn_univ (f : E → ℝ) (x : E) :
    subdiffOn Set.univ f x = hilbertSubdiff f x := by
  rw [subdiffOn_def, hilbertSubdiff_def]; simp

/-- At `x ∈ X`, every global Hilbert subgradient of `f` belongs to `subdiffOn X f x`. -/
theorem hilbertSubdiff_subset_subdiffOn {X : Set E} {f : E → ℝ} {x : E} (hx : x ∈ X) :
    hilbertSubdiff f x ⊆ subdiffOn X f x :=
  fun _ hg ↦ (mem_subdiffOn_iff hx).mpr fun y _ ↦ mem_hilbertSubdiff_iff.mp hg y

/-- The constrained Hilbert subdifferential `subdiffOn X f x` is convex. -/
theorem convex_subdiffOn (X : Set E) (f : E → ℝ) (x : E) : Convex ℝ (subdiffOn X f x) := by
  rw [subdiffOn_def]; exact TauCeti.convex_subdifferential (innerₗ E) _ x

/-- The constrained Hilbert subdifferential `subdiffOn X f x` is norm-closed. -/
theorem isClosed_subdiffOn (X : Set E) (f : E → ℝ) (x : E) : IsClosed (subdiffOn X f x) := by
  rw [subdiffOn_def]; refine TauCeti.isClosed_subdifferential (innerₗ E) (fun u ↦ ?_) _ x
  change Continuous (fun v : E ↦ ⟪u, v⟫_ℝ); fun_prop

/-- **Constrained Fermat optimality condition**: `x ∈ X` minimizes `f` over `X` iff
`0 ∈ subdiffOn X f x`. -/
theorem isMinOn_iff_zero_mem_subdiffOn {X : Set E} {f : E → ℝ} {x : E} (hx : x ∈ X) :
    IsMinOn f X x ↔ (0 : E) ∈ subdiffOn X f x := by
  rw [isMinOn_iff, mem_subdiffOn_iff hx]; simp

/-- `f : E → ℝ` is subdifferentiable on `X : Set E` when `hilbertSubdiff f x` is nonempty on `X`. -/
def IsSubdifferentiableOn (X : Set E) (f : E → ℝ) : Prop := ∀ x ∈ X, (hilbertSubdiff f x).Nonempty

/-- Definitional unfolding of `IsSubdifferentiableOn`. -/
theorem isSubdifferentiableOn_def (X : Set E) (f : E → ℝ) :
    IsSubdifferentiableOn X f = ∀ x ∈ X, (hilbertSubdiff f x).Nonempty := rfl

@[simp, grind =] theorem isSubdifferentiableOn_iff {X : Set E} {f : E → ℝ} :
    IsSubdifferentiableOn X f ↔ ∀ x ∈ X, (hilbertSubdiff f x).Nonempty := Iff.rfl

/-- Subdifferentiability on `Y` restricts to any subset `X ⊆ Y`. -/
theorem IsSubdifferentiableOn.mono {X Y : Set E} {f : E → ℝ} (hXY : X ⊆ Y)
    (hf : IsSubdifferentiableOn Y f) : IsSubdifferentiableOn X f := fun x hx ↦ hf x (hXY hx)

/-- Any function subdifferentiable on a convex set `X` is convex on `X`. -/
theorem IsSubdifferentiableOn.convexOn {X : Set E} {f : E → ℝ} (hX : Convex ℝ X)
    (hf : IsSubdifferentiableOn X f) : ConvexOn ℝ X f := by
  refine ⟨hX, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]; set w : E := a • x + b • y
  obtain ⟨g, hg⟩ := hf w (hX hx hy ha hb hab)
  have hinner : a * ⟪g, x - w⟫_ℝ + b * ⟪g, y - w⟫_ℝ = 0 := by
    rw [← real_inner_smul_right, ← real_inner_smul_right, ← inner_add_right,
      show a • (x - w) + b • (y - w) = w - (a + b) • w by dsimp [w]; module, hab, one_smul,
      sub_self, inner_zero_right]
  nlinarith [mul_le_mul_of_nonneg_left (mem_hilbertSubdiff_iff.mp hg x) ha,
    mul_le_mul_of_nonneg_left (mem_hilbertSubdiff_iff.mp hg y) hb,
    show a * f w + b * f w = f w by rw [← add_mul, hab, one_mul]]

/-- `f : E → ℝ` has `B`-bounded subgradients on `X` when `‖g‖ ≤ B` for all `x ∈ X` and
`g ∈ hilbertSubdiff f x`. -/
def HasBoundedSubgradOn (X : Set E) (f : E → ℝ) (B : ℝ) : Prop :=
  ∀ x ∈ X, ∀ g ∈ hilbertSubdiff f x, ‖g‖ ≤ B

/-- Definitional unfolding of `HasBoundedSubgradOn`. -/
theorem hasBoundedSubgradOn_def (X : Set E) (f : E → ℝ) (B : ℝ) :
    HasBoundedSubgradOn X f B = ∀ x ∈ X, ∀ g ∈ hilbertSubdiff f x, ‖g‖ ≤ B := rfl

@[simp, grind =] theorem hasBoundedSubgradOn_iff {X : Set E} {f : E → ℝ} {B : ℝ} :
    HasBoundedSubgradOn X f B ↔ ∀ x ∈ X, ∀ g ∈ hilbertSubdiff f x, ‖g‖ ≤ B := Iff.rfl

/-- Bounded subgradients on `Y` restrict to any subset `X ⊆ Y`. -/
theorem HasBoundedSubgradOn.mono {X Y : Set E} {f : E → ℝ} {B : ℝ} (hXY : X ⊆ Y)
    (hb : HasBoundedSubgradOn Y f B) : HasBoundedSubgradOn X f B := fun x hx ↦ hb x (hXY hx)

/-- A subgradient norm bound `B` on a nonempty set where `f` is subdifferentiable is nonnegative. -/
theorem HasBoundedSubgradOn.nonneg {X : Set E} {f : E → ℝ} {B : ℝ} (hne : X.Nonempty)
    (hsub : IsSubdifferentiableOn X f) (hb : HasBoundedSubgradOn X f B) : 0 ≤ B := by
  obtain ⟨x, hx⟩ := hne; obtain ⟨g, hg⟩ := hsub x hx; exact (norm_nonneg g).trans (hb x hx g hg)

/-- If `f` is subdifferentiable on `X` and `HasBoundedSubgradOn X f 0`, then `f` is constant on
`X`. -/
theorem HasBoundedSubgradOn.eq_of_zero {X : Set E} {f : E → ℝ}
    (hsub : IsSubdifferentiableOn X f) (hb : HasBoundedSubgradOn X f 0) {x y : E}
    (hx : x ∈ X) (hy : y ∈ X) : f x = f y := by
  have hle : ∀ u ∈ X, ∀ v ∈ X, f u ≤ f v := fun u hu v _ ↦ by
    obtain ⟨g, hg⟩ := hsub u hu
    have hg0 : ‖g‖ = 0 := le_antisymm (hb u hu g hg) (norm_nonneg g)
    have hcs : ⟪g, u - v⟫_ℝ ≤ 0 := by simpa [hg0] using real_inner_le_norm g (u - v)
    linarith [mem_hilbertSubdiff_iff.mp hg v,
      show -⟪g, v - u⟫_ℝ = ⟪g, u - v⟫_ℝ by rw [← inner_neg_right, neg_sub]]
  exact le_antisymm (hle x hx y hy) (hle y hy x hx)

/-- Every globally `K`-Lipschitz function on `E` has `K`-bounded Hilbert subgradients on every
subset `X : Set E`. -/
theorem hasBoundedSubgradOn_of_lipschitzWith {f : E → ℝ} {K : ℝ≥0} (hf : LipschitzWith K f)
    (X : Set E) : HasBoundedSubgradOn X f K := fun x _ g hg ↦ by
  have hstep := mem_hilbertSubdiff_iff.mp hg (x + g)
  rw [add_sub_cancel_left, real_inner_self_eq_norm_sq] at hstep
  have hd := hf.dist_le_mul (x + g) x; rw [Real.dist_eq, dist_eq_norm, add_sub_cancel_left] at hd
  rcases eq_or_lt_of_le (norm_nonneg g) with h0 | hpos
  · rw [← h0]; exact K.coe_nonneg
  · exact le_of_mul_le_mul_right (by linarith [(le_abs_self _).trans hd]) hpos

/-- Every globally `K`-Lipschitz function on `E` has `K`-bounded global Hilbert subgradients on
`Set.univ`. -/
theorem hasBoundedSubgradOn_univ_of_lipschitzWith {f : E → ℝ} {K : ℝ≥0} (hf : LipschitzWith K f) :
    HasBoundedSubgradOn Set.univ f K := hasBoundedSubgradOn_of_lipschitzWith hf Set.univ

end SubdiffOn

section MaxAffineBridges

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Pointwise dominance by piece `i ∈ s` characterizes both the value of `TauCeti.maxAffineFun`
and membership `i ∈ TauCeti.activeMaxAffineSet` at `x`. -/
theorem maxAffineFun_eq_and_mem_activeMaxAffineSet {ι : Type*} {s : Finset ι} (hne : s.Nonempty)
    (θ : ι → ℝ) (ξ z : ι → E) {x : E} {i : ι} (hi : i ∈ s)
    (hle : ∀ j ∈ s, θ j + ⟪ξ j, x - z j⟫_ℝ ≤ θ i + ⟪ξ i, x - z i⟫_ℝ) :
    TauCeti.maxAffineFun s hne θ ξ z x = θ i + ⟪ξ i, x - z i⟫_ℝ ∧
      i ∈ TauCeti.activeMaxAffineSet s hne θ ξ z x := by
  have heq : TauCeti.maxAffineFun s hne θ ξ z x = θ i + ⟪ξ i, x - z i⟫_ℝ :=
    le_antisymm ((TauCeti.maxAffineFun_le_iff hne θ ξ z).mpr hle)
      (TauCeti.le_maxAffineFun hne θ ξ z hi x)
  exact ⟨heq, (TauCeti.mem_activeMaxAffineSet_iff hne θ ξ z).mpr ⟨hi, heq.symm⟩⟩

/-- Any active slope `ξ j` (`j ∈ TauCeti.activeMaxAffineSet s hne θ ξ z x`) of a finite max-affine
envelope belongs to `hilbertSubdiff` at `x`. -/
theorem mem_hilbertSubdiff_maxAffineFun_of_mem_activeMaxAffineSet {ι : Type*} {s : Finset ι}
    (hne : s.Nonempty) (θ : ι → ℝ) (ξ z : ι → E) {x : E} {j : ι}
    (hj : j ∈ TauCeti.activeMaxAffineSet s hne θ ξ z x) :
    ξ j ∈ hilbertSubdiff (TauCeti.maxAffineFun s hne θ ξ z) x := by
  rw [hilbertSubdiff_def]
  exact TauCeti.mem_subdifferential_maxAffineFun_of_mem_activeMaxAffineSet hne θ ξ z hj

/-- Any active slope `ξ j` (`j ∈ TauCeti.activeMaxAffineSet s hne θ ξ z x`) of a finite max-affine
envelope belongs to `subdiffOn X` at `x ∈ X`. -/
theorem mem_subdiffOn_maxAffineFun_of_mem_activeMaxAffineSet {ι : Type*} {s : Finset ι}
    (hne : s.Nonempty) (θ : ι → ℝ) (ξ z : ι → E) {X : Set E} {x : E} (hx : x ∈ X) {j : ι}
    (hj : j ∈ TauCeti.activeMaxAffineSet s hne θ ξ z x) :
    ξ j ∈ subdiffOn X (TauCeti.maxAffineFun s hne θ ξ z) x :=
  hilbertSubdiff_subset_subdiffOn hx
    (mem_hilbertSubdiff_maxAffineFun_of_mem_activeMaxAffineSet hne θ ξ z hj)

/-- Every finite max-affine envelope `TauCeti.maxAffineFun s hne θ ξ z` is subdifferentiable on
every subset `X : Set E`. -/
theorem isSubdifferentiableOn_maxAffineFun {ι : Type*} {s : Finset ι} (hne : s.Nonempty)
    (θ : ι → ℝ) (ξ z : ι → E) (X : Set E) :
    IsSubdifferentiableOn X (TauCeti.maxAffineFun s hne θ ξ z) := fun x _ ↦ by
  obtain ⟨j, hj⟩ := TauCeti.nonempty_activeMaxAffineSet hne θ ξ z x
  exact ⟨ξ j, mem_hilbertSubdiff_maxAffineFun_of_mem_activeMaxAffineSet hne θ ξ z hj⟩

/-- If `0 ≤ B` and `∀ j ∈ s, ‖ξ j‖ ≤ B`, then `TauCeti.maxAffineFun s hne θ ξ z` has `B`-bounded
subgradients on every subset `X : Set E`. -/
theorem hasBoundedSubgradOn_maxAffineFun {ι : Type*} {s : Finset ι} (hne : s.Nonempty)
    (θ : ι → ℝ) (ξ z : ι → E) (X : Set E) {B : ℝ} (hB_nonneg : 0 ≤ B)
    (hξ : ∀ j ∈ s, ‖ξ j‖ ≤ B) :
    HasBoundedSubgradOn X (TauCeti.maxAffineFun s hne θ ξ z) B :=
  hasBoundedSubgradOn_of_lipschitzWith
    (TauCeti.lipschitzWith_maxAffineFun (L := ⟨B, hB_nonneg⟩) hne θ ξ z hξ) X

/-- If `0 ≤ B` and `∀ j ∈ s, ‖ξ j‖ ≤ B`, then `TauCeti.maxAffineFun s hne θ ξ z` has `B`-bounded
subgradients on `Set.univ`. -/
theorem hasBoundedSubgradOn_univ_maxAffineFun {ι : Type*} {s : Finset ι} (hne : s.Nonempty)
    (θ : ι → ℝ) (ξ z : ι → E) {B : ℝ} (hB_nonneg : 0 ≤ B) (hξ : ∀ j ∈ s, ‖ξ j‖ ≤ B) :
    HasBoundedSubgradOn Set.univ (TauCeti.maxAffineFun s hne θ ξ z) B :=
  hasBoundedSubgradOn_maxAffineFun hne θ ξ z Set.univ hB_nonneg hξ

end MaxAffineBridges

/-! ### 2. 1-based projected subgradient and normalized step-length trajectories -/

section Trajectories

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Single projected subgradient update `P_X(x - h • g)` using `Optimization.metricProj`. -/
noncomputable def projSubgradStep (X : Set H) (h : ℝ) (g x : H) : H := metricProj X (x - h • g)

/-- Definitional unfolding of `projSubgradStep`. -/
theorem projSubgradStep_def (X : Set H) (h : ℝ) (g x : H) :
    projSubgradStep X h g x = metricProj X (x - h • g) := rfl

@[simp, grind =] theorem projSubgradStep_zero_step (X : Set H) (g x : H) :
    projSubgradStep X 0 g x = metricProj X x := by simp [projSubgradStep_def]

@[simp, grind =] theorem projSubgradStep_zero_subgrad (X : Set H) (h : ℝ) (x : H) :
    projSubgradStep X h 0 x = metricProj X x := by simp [projSubgradStep_def]

@[simp, grind =] theorem projSubgradStep_univ (h : ℝ) (g x : H) :
    projSubgradStep Set.univ h g x = x - h • g := by
  rw [projSubgradStep_def, metricProj_eq_self (mem_univ _)]

/-- On a nonempty closed convex set `X`, `projSubgradStep X h g x ∈ X`. -/
theorem projSubgradStep_mem {X : Set H} (hne : X.Nonempty) (hclosed : IsClosed X)
    (hconv : Convex ℝ X) (h : ℝ) (g x : H) : projSubgradStep X h g x ∈ X := by
  rw [projSubgradStep_def]; exact metricProj_mem hne hclosed hconv (x - h • g)

/-- Non-expansiveness of `projSubgradStep` relative to any feasible reference point `y ∈ X`. -/
theorem norm_projSubgradStep_sub_le {X : Set H} (h : ℝ) (g x : H) {y : H} (hy : y ∈ X) :
    ‖projSubgradStep X h g x - y‖ ≤ ‖x - h • g - y‖ := by
  simpa [projSubgradStep_def, metricProj_eq_self hy, dist_eq_norm] using
    (lipschitzWith_one_metricProj X).dist_le_mul (x - h • g) y

/-- 1-based projected subgradient trajectory `(x, g)` of horizon `N` on `X` with step sizes `h`:
`x 1 ∈ X`, `g k ∈ hilbertSubdiff f (x k)` for `1 ≤ k ≤ N`, and
`x (k + 1) = projSubgradStep X (h k) (g k) (x k)` for `1 ≤ k ≤ N`. -/
def IsProjSubgradTraj (X : Set H) (f : H → ℝ) (N : ℕ) (h : ℕ → ℝ) (x g : ℕ → H) : Prop :=
  x 1 ∈ X ∧ (∀ k ∈ Finset.Icc 1 N, g k ∈ hilbertSubdiff f (x k)) ∧
    ∀ k ∈ Finset.Icc 1 N, x (k + 1) = projSubgradStep X (h k) (g k) (x k)

/-- Definitional unfolding of `IsProjSubgradTraj`. -/
theorem isProjSubgradTraj_def (X : Set H) (f : H → ℝ) (N : ℕ) (h : ℕ → ℝ) (x g : ℕ → H) :
    IsProjSubgradTraj X f N h x g = (x 1 ∈ X ∧
      (∀ k ∈ Finset.Icc 1 N, g k ∈ hilbertSubdiff f (x k)) ∧
      ∀ k ∈ Finset.Icc 1 N, x (k + 1) = projSubgradStep X (h k) (g k) (x k)) := rfl

@[simp, grind =] theorem isProjSubgradTraj_iff {X : Set H} {f : H → ℝ} {N : ℕ} {h : ℕ → ℝ}
    {x g : ℕ → H} : IsProjSubgradTraj X f N h x g ↔
      x 1 ∈ X ∧ (∀ k ∈ Finset.Icc 1 N, g k ∈ hilbertSubdiff f (x k)) ∧
        ∀ k ∈ Finset.Icc 1 N, x (k + 1) = projSubgradStep X (h k) (g k) (x k) := Iff.rfl

/-- Any projected subgradient trajectory witnesses `X.Nonempty` via `x 1 ∈ X`. -/
theorem IsProjSubgradTraj.nonempty {X : Set H} {f : H → ℝ} {N : ℕ} {h : ℕ → ℝ} {x g : ℕ → H}
    (htraj : IsProjSubgradTraj X f N h x g) : X.Nonempty := ⟨x 1, htraj.1⟩

/-- On a closed convex set `X`, every iterate `x k` (`1 ≤ k ≤ N + 1`) belongs to `X`. -/
theorem IsProjSubgradTraj.mem_of_le {X : Set H} {f : H → ℝ} {N : ℕ} {h : ℕ → ℝ} {x g : ℕ → H}
    (hclosed : IsClosed X) (hconv : Convex ℝ X) (htraj : IsProjSubgradTraj X f N h x g)
    {k : ℕ} (hk : k ∈ Finset.Icc 1 (N + 1)) : x k ∈ X := by
  obtain ⟨hk1, hkN⟩ := Finset.mem_Icc.mp hk
  rcases eq_or_lt_of_le hk1 with rfl | hgt
  · exact htraj.1
  · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    rw [htraj.2.2 m (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)]
    exact projSubgradStep_mem htraj.nonempty hclosed hconv (h m) (g m) (x m)

/-- Extending `g` at `N + 1` by a subgradient at `x (N + 1) ∈ X` preserves `IsProjSubgradTraj` and
supplies `‖g' k‖ ≤ B` across `1 ≤ k ≤ N + 1`. -/
theorem IsProjSubgradTraj.exists_extended_subgrad {X : Set H} {f : H → ℝ} {N : ℕ} {h : ℕ → ℝ}
    {x g : ℕ → H} {B : ℝ} (hclosed : IsClosed X) (hconv : Convex ℝ X)
    (hsub : IsSubdifferentiableOn X f) (hb : HasBoundedSubgradOn X f B)
    (htraj : IsProjSubgradTraj X f N h x g) :
    ∃ g' : ℕ → H, IsProjSubgradTraj X f N h x g' ∧ g' (N + 1) ∈ hilbertSubdiff f (x (N + 1)) ∧
      ∀ k ∈ Finset.Icc 1 (N + 1), ‖g' k‖ ≤ B := by
  obtain ⟨gLast, hgLast⟩ := hsub (x (N + 1)) (htraj.mem_of_le hclosed hconv (by simp))
  let g' : ℕ → H := fun k ↦ if k = N + 1 then gLast else g k
  have htraj' : IsProjSubgradTraj X f N h x g' := ⟨htraj.1, fun k hk ↦ by
    have := (Finset.mem_Icc.mp hk).2; simpa [g', show k ≠ N + 1 by omega] using htraj.2.1 k hk,
    fun k hk ↦ by
      have := (Finset.mem_Icc.mp hk).2; simpa [g', show k ≠ N + 1 by omega] using htraj.2.2 k hk⟩
  refine ⟨g', htraj', by simp [g', hgLast], fun k hk ↦ ?_⟩
  have hxk : x k ∈ X := htraj'.mem_of_le hclosed hconv hk
  rcases eq_or_lt_of_le (Finset.mem_Icc.mp hk).2 with rfl | hlt
  · simpa [g'] using hb (x (N + 1)) hxk gLast hgLast
  · simpa [g', show k ≠ N + 1 by omega] using
      hb (x k) hxk (g k) (htraj.2.1 k (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1, by omega⟩))

/-- If `h k = 0` for all `1 ≤ k ≤ N`, every iterate `x k` (`1 ≤ k ≤ N + 1`) equals `x 1`. -/
theorem IsProjSubgradTraj.eq_init_of_forall_step_eq_zero {X : Set H} {f : H → ℝ} {N : ℕ}
    {h : ℕ → ℝ} {x g : ℕ → H} (htraj : IsProjSubgradTraj X f N h x g)
    (hz : ∀ k ∈ Finset.Icc 1 N, h k = 0) {k : ℕ} (hk : k ∈ Finset.Icc 1 (N + 1)) :
    x k = x 1 := by
  have ⟨hk1, hkN⟩ := Finset.mem_Icc.mp hk; clear hk; revert hkN
  induction k, hk1 using Nat.le_induction with
  | base => exact fun _ ↦ rfl
  | succ m hm ih =>
    intro hm1; have hmN : m ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨hm, by omega⟩
    rw [htraj.2.2 m hmN, hz m hmN, ih (by omega), projSubgradStep_zero_step,
      metricProj_eq_self htraj.1]

/-- Single projected normalized subgradient step `P_X(x - (t / ‖g‖) • g)`, reducing to
`metricProj X x` when `g = 0`. -/
noncomputable def projNormSubgradStep (X : Set H) (t : ℝ) (g x : H) : H :=
  metricProj X (x - (t / ‖g‖) • g)

/-- Definitional unfolding of `projNormSubgradStep`. -/
theorem projNormSubgradStep_def (X : Set H) (t : ℝ) (g x : H) :
    projNormSubgradStep X t g x = metricProj X (x - (t / ‖g‖) • g) := rfl

@[simp, grind =] theorem projNormSubgradStep_zero_step (X : Set H) (g x : H) :
    projNormSubgradStep X 0 g x = metricProj X x := by simp [projNormSubgradStep_def]

@[simp, grind =] theorem projNormSubgradStep_zero_subgrad (X : Set H) (t : ℝ) (x : H) :
    projNormSubgradStep X t 0 x = metricProj X x := by simp [projNormSubgradStep_def]

@[simp, grind =] theorem projNormSubgradStep_univ (t : ℝ) (g x : H) :
    projNormSubgradStep Set.univ t g x = x - (t / ‖g‖) • g := by
  rw [projNormSubgradStep_def, metricProj_eq_self (mem_univ _)]

/-- Every projected normalized subgradient step coincides with `projSubgradStep` using effective
step size `if g = 0 then c else t / ‖g‖` for any fallback scalar `c : ℝ`. -/
theorem projNormSubgradStep_eq_projSubgradStep (X : Set H) (t c : ℝ) (g x : H) :
    projNormSubgradStep X t g x =
      projSubgradStep X (@ite ℝ (g = 0) (Classical.propDecidable _) c (t / ‖g‖)) g x := by
  by_cases hg : g = 0 <;> simp [hg, projNormSubgradStep_def, projSubgradStep_def]

/-- 1-based projected normalized subgradient trajectory `(x, g)` of horizon `N` on `X` with step
lengths `t`. -/
def IsProjNormSubgradTraj (X : Set H) (f : H → ℝ) (N : ℕ) (t : ℕ → ℝ) (x g : ℕ → H) : Prop :=
  x 1 ∈ X ∧ (∀ k ∈ Finset.Icc 1 N, g k ∈ hilbertSubdiff f (x k)) ∧
    ∀ k ∈ Finset.Icc 1 N, x (k + 1) = projNormSubgradStep X (t k) (g k) (x k)

/-- Definitional unfolding of `IsProjNormSubgradTraj`. -/
theorem isProjNormSubgradTraj_def (X : Set H) (f : H → ℝ) (N : ℕ) (t : ℕ → ℝ) (x g : ℕ → H) :
    IsProjNormSubgradTraj X f N t x g = (x 1 ∈ X ∧
      (∀ k ∈ Finset.Icc 1 N, g k ∈ hilbertSubdiff f (x k)) ∧
      ∀ k ∈ Finset.Icc 1 N, x (k + 1) = projNormSubgradStep X (t k) (g k) (x k)) := rfl

@[simp, grind =] theorem isProjNormSubgradTraj_iff {X : Set H} {f : H → ℝ} {N : ℕ} {t : ℕ → ℝ}
    {x g : ℕ → H} : IsProjNormSubgradTraj X f N t x g ↔
      x 1 ∈ X ∧ (∀ k ∈ Finset.Icc 1 N, g k ∈ hilbertSubdiff f (x k)) ∧
        ∀ k ∈ Finset.Icc 1 N, x (k + 1) = projNormSubgradStep X (t k) (g k) (x k) := Iff.rfl

/-- Any projected normalized subgradient trajectory witnesses `X.Nonempty` via `x 1 ∈ X`. -/
theorem IsProjNormSubgradTraj.nonempty {X : Set H} {f : H → ℝ} {N : ℕ} {t : ℕ → ℝ} {x g : ℕ → H}
    (htraj : IsProjNormSubgradTraj X f N t x g) : X.Nonempty := ⟨x 1, htraj.1⟩

/-- Every projected normalized subgradient trajectory is a projected subgradient trajectory with
effective step sizes `fun k ↦ if g k = 0 then c k else t k / ‖g k‖`. -/
theorem IsProjNormSubgradTraj.isProjSubgradTraj {X : Set H} {f : H → ℝ} {N : ℕ} {t : ℕ → ℝ}
    {x g : ℕ → H} (htraj : IsProjNormSubgradTraj X f N t x g) (c : ℕ → ℝ) :
    IsProjSubgradTraj X f N
      (fun k ↦ @ite ℝ (g k = 0) (Classical.propDecidable _) (c k) (t k / ‖g k‖)) x g :=
  ⟨htraj.1, htraj.2.1, fun k hk ↦ by
    rw [htraj.2.2 k hk, projNormSubgradStep_eq_projSubgradStep X (t k) (c k) (g k) (x k)]⟩

/-- On a closed convex set `X`, every iterate `x k` (`1 ≤ k ≤ N + 1`) of a normalized trajectory
belongs to `X`. -/
theorem IsProjNormSubgradTraj.mem_of_le {X : Set H} {f : H → ℝ} {N : ℕ} {t : ℕ → ℝ} {x g : ℕ → H}
    (hclosed : IsClosed X) (hconv : Convex ℝ X) (htraj : IsProjNormSubgradTraj X f N t x g)
    {k : ℕ} (hk : k ∈ Finset.Icc 1 (N + 1)) : x k ∈ X :=
  (htraj.isProjSubgradTraj (fun _ ↦ 0)).mem_of_le hclosed hconv hk

/-- If `t k = 0` for all `1 ≤ k ≤ N`, every iterate `x k` (`1 ≤ k ≤ N + 1`) equals `x 1`. -/
theorem IsProjNormSubgradTraj.eq_init_of_forall_step_eq_zero {X : Set H} {f : H → ℝ} {N : ℕ}
    {t : ℕ → ℝ} {x g : ℕ → H} (htraj : IsProjNormSubgradTraj X f N t x g)
    (hz : ∀ k ∈ Finset.Icc 1 N, t k = 0) {k : ℕ} (hk : k ∈ Finset.Icc 1 (N + 1)) :
    x k = x 1 := by
  refine (htraj.isProjSubgradTraj (fun _ ↦ 0)).eq_init_of_forall_step_eq_zero (fun j hj ↦ ?_) hk
  by_cases hg : g j = 0 <;> simp [hg, hz j hj]

end Trajectories

/-! ### 3. Weighted moving-reference subgradient inequality and standard best/ergodic rates -/

section WeightedMovingReference

/-- Moving-reference subgradient weight at index `k` over horizon `N`:
`h k * (v k) ^ 2 - (v k - v (k - 1)) * ∑ i ∈ Finset.Icc k (N + 1), h i * v i`. -/
def subgradRefCoeff (N : ℕ) (h v : ℕ → ℝ) (k : ℕ) : ℝ :=
  h k * (v k) ^ 2 - (v k - v (k - 1)) * ∑ i ∈ Finset.Icc k (N + 1), h i * v i

/-- Definitional unfolding of `subgradRefCoeff`. -/
theorem subgradRefCoeff_def (N : ℕ) (h v : ℕ → ℝ) (k : ℕ) :
    subgradRefCoeff N h v k =
      h k * (v k) ^ 2 - (v k - v (k - 1)) * ∑ i ∈ Finset.Icc k (N + 1), h i * v i := rfl

@[simp, grind =] theorem subgradRefCoeff_last (N : ℕ) (h v : ℕ → ℝ) :
    subgradRefCoeff N h v (N + 1) = h (N + 1) * v (N + 1) * v N := by
  rw [subgradRefCoeff_def, Nat.add_sub_cancel, Finset.Icc_self, Finset.sum_singleton]; ring

private lemma sum_Icc_mul_sum_Icc_comm (M : ℕ) (a b : ℕ → ℝ) :
    ∑ k ∈ Finset.Icc 1 M, a k * ∑ i ∈ Finset.Icc k M, b i =
      ∑ i ∈ Finset.Icc 1 M, (∑ k ∈ Finset.Icc 1 i, a k) * b i := by
  induction M with
  | zero => simp
  | succ m ih =>
    rw [finset_Icc_one_succ m, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
      Finset.Icc_self, Finset.sum_singleton, ← ih]
    have hsplit : ∀ k ∈ Finset.Icc 1 m,
        ∑ i ∈ Finset.Icc k (m + 1), b i = b (m + 1) + ∑ i ∈ Finset.Icc k m, b i := fun k hk ↦ by
      obtain ⟨hk1, hkm⟩ := Finset.mem_Icc.mp hk
      rw [show Finset.Icc k (m + 1) = insert (m + 1) (Finset.Icc k m) by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega, Finset.sum_insert (by simp)]
    have hlhs : ∑ k ∈ Finset.Icc 1 m, a k * ∑ i ∈ Finset.Icc k (m + 1), b i =
        (∑ k ∈ Finset.Icc 1 m, a k * b (m + 1)) +
          ∑ k ∈ Finset.Icc 1 m, a k * ∑ i ∈ Finset.Icc k m, b i := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k hk ↦ by rw [hsplit k hk, mul_add]
    rw [hlhs, finset_Icc_one_succ m, Finset.sum_insert (by simp), ← Finset.sum_mul]; ring

private lemma sum_Icc_sub_pred (v : ℕ → ℝ) (i : ℕ) :
    ∑ k ∈ Finset.Icc 1 i, (v k - v (k - 1)) = if i = 0 then 0 else v i - v 0 := by
  induction i with
  | zero => simp
  | succ m ih =>
    rw [finset_Icc_one_succ m, Finset.sum_insert (by simp), ih]
    rcases eq_or_ne m 0 with rfl | hm
    · simp
    · simp only [hm, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.add_sub_cancel]
      ring

/-- Weight-sum conservation for `subgradRefCoeff`:
`∑ k ∈ Finset.Icc 1 (N + 1), subgradRefCoeff N h v k =
v 0 * ∑ k ∈ Finset.Icc 1 (N + 1), h k * v k`. -/
theorem sum_subgradRefCoeff (N : ℕ) (h v : ℕ → ℝ) :
    ∑ k ∈ Finset.Icc 1 (N + 1), subgradRefCoeff N h v k =
      v 0 * ∑ k ∈ Finset.Icc 1 (N + 1), h k * v k := by
  simp_rw [subgradRefCoeff_def, Finset.sum_sub_distrib]
  rw [sum_Icc_mul_sum_Icc_comm (N + 1) (fun k ↦ v k - v (k - 1)) (fun i ↦ h i * v i)]
  have hinner :
      ∑ i ∈ Finset.Icc 1 (N + 1), (∑ k ∈ Finset.Icc 1 i, (v k - v (k - 1))) * (h i * v i) =
        (∑ i ∈ Finset.Icc 1 (N + 1), h i * (v i) ^ 2) -
          v 0 * ∑ i ∈ Finset.Icc 1 (N + 1), h i * v i := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi0 : i ≠ 0 := by have := (Finset.mem_Icc.mp hi).1; omega
    simp only [sum_Icc_sub_pred, hi0, ↓reduceIte]; ring
  rw [hinner]; ring

section ErgodicAvg

variable {H : Type*} [AddCommGroup H] [Module ℝ H]

/-- Step-weighted ergodic subgradient average over `1 ≤ k ≤ N + 1`. -/
noncomputable def ergodicSubgradAvg (N : ℕ) (h : ℕ → ℝ) (x : ℕ → H) : H :=
  (∑ k ∈ Finset.Icc 1 (N + 1), h k)⁻¹ • ∑ k ∈ Finset.Icc 1 (N + 1), h k • x k

/-- Definitional unfolding of `ergodicSubgradAvg`. -/
theorem ergodicSubgradAvg_def (N : ℕ) (h : ℕ → ℝ) (x : ℕ → H) :
    ergodicSubgradAvg N h x =
      (∑ k ∈ Finset.Icc 1 (N + 1), h k)⁻¹ • ∑ k ∈ Finset.Icc 1 (N + 1), h k • x k := rfl

@[simp, grind =] theorem ergodicSubgradAvg_zero (h : ℕ → ℝ) (x : ℕ → H) :
    ergodicSubgradAvg 0 h x = (h 1)⁻¹ • (h 1 • x 1) := by simp [ergodicSubgradAvg_def]

/-- Whenever `X` is convex, `h k ≥ 0` on `1..N+1`, `0 < ∑ k ∈ Finset.Icc 1 (N + 1), h k`, and
`x k ∈ X` on `1..N+1`, `ergodicSubgradAvg N h x ∈ X`. -/
theorem ergodicSubgradAvg_mem {X : Set H} (hconv : Convex ℝ X) {N : ℕ} {h : ℕ → ℝ} {x : ℕ → H}
    (hh : ∀ k ∈ Finset.Icc 1 (N + 1), 0 ≤ h k) (hsum_pos : 0 < ∑ k ∈ Finset.Icc 1 (N + 1), h k)
    (hx : ∀ k ∈ Finset.Icc 1 (N + 1), x k ∈ X) : ergodicSubgradAvg N h x ∈ X := by
  set S : ℝ := ∑ k ∈ Finset.Icc 1 (N + 1), h k
  have hrew : ergodicSubgradAvg N h x = ∑ k ∈ Finset.Icc 1 (N + 1), (h k / S) • x k := by
    rw [ergodicSubgradAvg_def, Finset.smul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [smul_smul, inv_mul_eq_div]
  rw [hrew]; refine hconv.sum_mem (fun k hk ↦ div_nonneg (hh k hk) hsum_pos.le) ?_ hx
  rw [← Finset.sum_div, div_self hsum_pos.ne']

end ErgodicAvg

section HilbertRates

private noncomputable def movingRefSeq {H : Type*} [AddCommGroup H] [Module ℝ H] (xHat : H)
    (v : ℕ → ℝ) (x : ℕ → H) : ℕ → H
  | 0 => xHat
  | k + 1 => (1 - v k / v (k + 1)) • x (k + 1) + (v k / v (k + 1)) • movingRefSeq xHat v x k

private lemma movingRefSeq_mem_and_jensen {H : Type*} [AddCommGroup H] [Module ℝ H] {X : Set H}
    {f : H → ℝ} {N : ℕ} {v : ℕ → ℝ} {x : ℕ → H} {xHat : H} (hf : ConvexOn ℝ X f) (hxHat : xHat ∈ X)
    (hx_mem : ∀ k ∈ Finset.Icc 1 (N + 1), x k ∈ X) (hv_pos : ∀ k ≤ N + 1, 0 < v k)
    (hv_mono : ∀ k ≤ N, v k ≤ v (k + 1)) :
    ∀ k ≤ N + 1, movingRefSeq xHat v x k ∈ X ∧
      v k * f (movingRefSeq xHat v x k) ≤
        (∑ i ∈ Finset.Icc 1 k, (v i - v (i - 1)) * f (x i)) + v 0 * f xHat := by
  intro k hk; induction k with
  | zero => simp [movingRefSeq, hxHat]
  | succ m ih =>
    obtain ⟨hzm, hjm⟩ := ih (by omega)
    have hvm1_pos : 0 < v (m + 1) := hv_pos (m + 1) hk
    have hb_nn : 0 ≤ v m / v (m + 1) := div_nonneg (hv_pos m (by omega)).le hvm1_pos.le
    have ha_nn : 0 ≤ 1 - v m / v (m + 1) :=
      sub_nonneg.mpr ((div_le_one hvm1_pos).mpr (hv_mono m (by omega)))
    have hab : (1 - v m / v (m + 1)) + v m / v (m + 1) = 1 := sub_add_cancel 1 _
    have hxm1 : x (m + 1) ∈ X := hx_mem (m + 1) (Finset.mem_Icc.mpr ⟨by omega, hk⟩)
    have hconv_step := hf.2 hxm1 hzm ha_nn hb_nn hab; simp only [smul_eq_mul] at hconv_step
    have hmul_step := mul_le_mul_of_nonneg_left hconv_step hvm1_pos.le
    have hrhs_eq : v (m + 1) * ((1 - v m / v (m + 1)) * f (x (m + 1)) +
          (v m / v (m + 1)) * f (movingRefSeq xHat v x m)) =
        (v (m + 1) - v m) * f (x (m + 1)) + v m * f (movingRefSeq xHat v x m) := by
      field_simp [hvm1_pos.ne']
    refine ⟨hf.1 hxm1 hzm ha_nn hb_nn hab, ?_⟩
    rw [finset_Icc_one_succ m, Finset.sum_insert (by simp), Nat.add_sub_cancel]
    change v (m + 1) * f ((1 - v m / v (m + 1)) • x (m + 1) +
      (v m / v (m + 1)) • movingRefSeq xHat v x m) ≤ _; linarith

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Weighted moving-reference subgradient inequality (expanded form)**: along any 1-based
projected subgradient trajectory on a closed set `X` for convex `f` (`ConvexOn ℝ X f`), with
`xHat ∈ X`, `g (N + 1) ∈ hilbertSubdiff f (x (N + 1))`, `h k ≥ 0` (`1 ≤ k ≤ N + 1`), `0 < v 0`,
and `v k ≤ v (k + 1)` (`k ≤ N`), proved without dividing by `h k`. -/
theorem weighted_subgrad_ref_ineq {X : Set H} {f : H → ℝ} {N : ℕ} {h v : ℕ → ℝ} {x g : ℕ → H}
    {xHat : H} (hclosed : IsClosed X) (hf : ConvexOn ℝ X f) (hxHat : xHat ∈ X)
    (htraj : IsProjSubgradTraj X f N h x g) (hg_last : g (N + 1) ∈ hilbertSubdiff f (x (N + 1)))
    (hh : ∀ k ∈ Finset.Icc 1 (N + 1), 0 ≤ h k) (hv0 : 0 < v 0)
    (hv_mono : ∀ k ≤ N, v k ≤ v (k + 1)) :
    (∑ k ∈ Finset.Icc 1 (N + 1), subgradRefCoeff N h v k * f (x k)) -
        v 0 * (∑ k ∈ Finset.Icc 1 (N + 1), h k * v k) * f xHat ≤
      (v 0) ^ 2 / 2 * ‖x 1 - xHat‖ ^ 2 +
        (1 / 2) * ∑ k ∈ Finset.Icc 1 (N + 1), (h k) ^ 2 * (v k) ^ 2 * ‖g k‖ ^ 2 := by
  have hv_pos : ∀ k ≤ N + 1, 0 < v k := fun k hk ↦ by
    induction k with
    | zero => exact hv0
    | succ m ih => exact (ih (by omega)).trans_le (hv_mono m (by omega))
  have hx_mem : ∀ k ∈ Finset.Icc 1 (N + 1), x k ∈ X := fun k hk ↦ htraj.mem_of_le hclosed hf.1 hk
  have hg_mem : ∀ k ∈ Finset.Icc 1 (N + 1), g k ∈ hilbertSubdiff f (x k) := fun k hk ↦ by
    rcases eq_or_lt_of_le (Finset.mem_Icc.mp hk).2 with rfl | hlt
    · exact hg_last
    · exact htraj.2.1 k (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1, by omega⟩)
  set z : ℕ → H := movingRefSeq xHat v x
  have hz := movingRefSeq_mem_and_jensen hf hxHat hx_mem hv_pos hv_mono
  have hjensen_sum : ∑ k ∈ Finset.Icc 1 (N + 1), h k * (v k) ^ 2 * f (z k) ≤
      (∑ k ∈ Finset.Icc 1 (N + 1),
        ((v k - v (k - 1)) * ∑ i ∈ Finset.Icc k (N + 1), h i * v i) * f (x k)) +
        v 0 * (∑ k ∈ Finset.Icc 1 (N + 1), h k * v k) * f xHat := by
    have hterm : ∑ k ∈ Finset.Icc 1 (N + 1), h k * (v k) ^ 2 * f (z k) ≤
        ∑ k ∈ Finset.Icc 1 (N + 1),
          ((∑ i ∈ Finset.Icc 1 k, (v i - v (i - 1)) * f (x i)) * (h k * v k) +
            v 0 * (h k * v k) * f xHat) := Finset.sum_le_sum fun k hk ↦ by
      have hk_le : k ≤ N + 1 := (Finset.mem_Icc.mp hk).2
      have hmul := mul_le_mul_of_nonneg_right (hz k hk_le).2
        (mul_nonneg (hh k hk) (hv_pos k hk_le).le)
      linarith [show v k * f (z k) * (h k * v k) = h k * (v k) ^ 2 * f (z k) by ring,
        show ((∑ i ∈ Finset.Icc 1 k, (v i - v (i - 1)) * f (x i)) + v 0 * f xHat) * (h k * v k) =
          (∑ i ∈ Finset.Icc 1 k, (v i - v (i - 1)) * f (x i)) * (h k * v k) +
            v 0 * (h k * v k) * f xHat by ring]
    rw [Finset.sum_add_distrib, ← sum_Icc_mul_sum_Icc_comm (N + 1)
      (fun k ↦ (v k - v (k - 1)) * f (x k)) (fun i ↦ h i * v i),
      Finset.sum_congr rfl fun k _ ↦ show ((v k - v (k - 1)) * f (x k)) *
        (∑ i ∈ Finset.Icc k (N + 1), h i * v i) =
        ((v k - v (k - 1)) * ∑ i ∈ Finset.Icc k (N + 1), h i * v i) * f (x k) by ring,
      ← Finset.sum_mul, ← Finset.mul_sum] at hterm
    exact hterm
  set u : ℕ → H := fun k ↦ v k • (z k - x k)
  have hu_succ : ∀ m ≤ N, u (m + 1) = v m • (z m - x (m + 1)) := fun m hm ↦ by
    have hvm1 : v (m + 1) ≠ 0 := (hv_pos (m + 1) (by omega)).ne'
    dsimp [u, z, movingRefSeq]
    rw [show (1 - v m / v (m + 1)) • x (m + 1) + (v m / v (m + 1)) • movingRefSeq xHat v x m -
        x (m + 1) = (v m / v (m + 1)) • (movingRefSeq xHat v x m - x (m + 1)) by module,
      smul_smul, mul_div_cancel₀ _ hvm1]
  have hu1_sq : ‖u 1‖ ^ 2 = (v 0) ^ 2 * ‖x 1 - xHat‖ ^ 2 := by
    rw [hu_succ 0 (Nat.zero_le N), norm_smul, Real.norm_of_nonneg hv0.le, mul_pow, norm_sub_rev]
    rfl
  have hu_step_sq : ∀ k ∈ Finset.Icc 1 N, ‖u (k + 1)‖ ^ 2 ≤ ‖u k + (h k * v k) • g k‖ ^ 2 := by
    intro k hk; obtain ⟨hk1, hkN⟩ := Finset.mem_Icc.mp hk
    have hvk_pos : 0 < v k := hv_pos k (by omega)
    have hproj : ‖x (k + 1) - z k‖ ≤ ‖x k - h k • g k - z k‖ := by
      rw [htraj.2.2 k hk]; exact norm_projSubgradStep_sub_le (h k) (g k) (x k) (hz k (by omega)).1
    have hnorm_le : ‖u (k + 1)‖ ≤ ‖u k + (h k * v k) • g k‖ := by
      rw [hu_succ k hkN, norm_smul, Real.norm_of_nonneg hvk_pos.le, norm_sub_rev (z k) (x (k + 1))]
      refine (mul_le_mul_of_nonneg_left hproj hvk_pos.le).trans_eq ?_
      have hvec : v k • (x k - h k • g k - z k) = -(u k + (h k * v k) • g k) := by dsimp [u]; module
      symm; rw [← norm_neg (u k + _), ← hvec, norm_smul, Real.norm_of_nonneg hvk_pos.le]
    exact sq_le_sq' (by linarith [norm_nonneg (u (k + 1))]) hnorm_le
  have hsub_step : ∀ k ∈ Finset.Icc 1 (N + 1), 2 * (h k * (v k) ^ 2 * (f (x k) - f (z k))) ≤
      ‖u k‖ ^ 2 - ‖u k + (h k * v k) • g k‖ ^ 2 + (h k) ^ 2 * (v k) ^ 2 * ‖g k‖ ^ 2 := fun k hk ↦ by
    have hsub := mem_hilbertSubdiff_iff.mp (hg_mem k hk) (z k)
    have hmul := mul_le_mul_of_nonneg_left
      (show f (x k) - f (z k) ≤ -⟪g k, z k - x k⟫_ℝ by linarith)
      (by have := hh k hk; positivity : 0 ≤ 2 * h k * (v k) ^ 2)
    have hinner_id :
        (2 * h k * (v k) ^ 2) * (-⟪g k, z k - x k⟫_ℝ) = -2 * ⟪u k, (h k * v k) • g k⟫_ℝ := by
      dsimp [u]; rw [real_inner_smul_left, real_inner_smul_right, real_inner_comm _ (g k)]; ring
    linarith [show ‖u k + (h k * v k) • g k‖ ^ 2 =
      ‖u k‖ ^ 2 + 2 * ⟪u k, (h k * v k) • g k⟫_ℝ + (h k) ^ 2 * (v k) ^ 2 * ‖g k‖ ^ 2 by
        rw [norm_add_sq_real, norm_smul (h k * v k) (g k), Real.norm_eq_abs, mul_pow, sq_abs,
          mul_pow]]
  have htel_N : ∀ m : ℕ,
      ∑ k ∈ Finset.Icc 1 m, (‖u k‖ ^ 2 - ‖u (k + 1)‖ ^ 2) = ‖u 1‖ ^ 2 - ‖u (m + 1)‖ ^ 2 := by
    intro m; induction m with
    | zero => simp
    | succ r ih => rw [finset_Icc_one_succ r, Finset.sum_insert (by simp), ih]; ring
  have hsum_fxz : 2 * ∑ k ∈ Finset.Icc 1 (N + 1), h k * (v k) ^ 2 * (f (x k) - f (z k)) ≤
      ‖u 1‖ ^ 2 + ∑ k ∈ Finset.Icc 1 (N + 1), (h k) ^ 2 * (v k) ^ 2 * ‖g k‖ ^ 2 := by
    rw [Finset.mul_sum, finset_Icc_one_succ N, Finset.sum_insert (by simp),
      Finset.sum_insert (by simp)]
    have hsum_prefix : ∑ k ∈ Finset.Icc 1 N, 2 * (h k * (v k) ^ 2 * (f (x k) - f (z k))) ≤
        (∑ k ∈ Finset.Icc 1 N, (‖u k‖ ^ 2 - ‖u (k + 1)‖ ^ 2)) +
          ∑ k ∈ Finset.Icc 1 N, (h k) ^ 2 * (v k) ^ 2 * ‖g k‖ ^ 2 := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun k hk ↦ ?_
      linarith [hsub_step k (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1,
        by have := (Finset.mem_Icc.mp hk).2; omega⟩), hu_step_sq k hk]
    rw [htel_N N] at hsum_prefix
    linarith [hsub_step (N + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩),
      sq_nonneg ‖u (N + 1) + (h (N + 1) * v (N + 1)) • g (N + 1)‖]
  have hcoeff_split : ∑ k ∈ Finset.Icc 1 (N + 1), h k * (v k) ^ 2 * (f (x k) - f (z k)) =
      (∑ k ∈ Finset.Icc 1 (N + 1), subgradRefCoeff N h v k * f (x k)) +
        (∑ k ∈ Finset.Icc 1 (N + 1),
          ((v k - v (k - 1)) * ∑ i ∈ Finset.Icc k (N + 1), h i * v i) * f (x k)) -
        ∑ k ∈ Finset.Icc 1 (N + 1), h k * (v k) ^ 2 * f (z k) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [subgradRefCoeff_def]; ring
  rw [hu1_sq] at hsum_fxz; linarith

/-- **Weighted moving-reference subgradient inequality (gap form)**: equivalent reformulation of
`weighted_subgrad_ref_ineq` in terms of `f (x k) - f xHat` via `sum_subgradRefCoeff`. -/
theorem weighted_subgrad_ref_gap_ineq {X : Set H} {f : H → ℝ} {N : ℕ} {h v : ℕ → ℝ} {x g : ℕ → H}
    {xHat : H} (hclosed : IsClosed X) (hf : ConvexOn ℝ X f) (hxHat : xHat ∈ X)
    (htraj : IsProjSubgradTraj X f N h x g) (hg_last : g (N + 1) ∈ hilbertSubdiff f (x (N + 1)))
    (hh : ∀ k ∈ Finset.Icc 1 (N + 1), 0 ≤ h k) (hv0 : 0 < v 0)
    (hv_mono : ∀ k ≤ N, v k ≤ v (k + 1)) :
    ∑ k ∈ Finset.Icc 1 (N + 1), subgradRefCoeff N h v k * (f (x k) - f xHat) ≤
      (v 0) ^ 2 / 2 * ‖x 1 - xHat‖ ^ 2 +
        (1 / 2) * ∑ k ∈ Finset.Icc 1 (N + 1), (h k) ^ 2 * (v k) ^ 2 * ‖g k‖ ^ 2 := by
  have hexp := weighted_subgrad_ref_ineq hclosed hf hxHat htraj hg_last hh hv0 hv_mono
  have hgap : ∑ k ∈ Finset.Icc 1 (N + 1), subgradRefCoeff N h v k * (f (x k) - f xHat) =
      (∑ k ∈ Finset.Icc 1 (N + 1), subgradRefCoeff N h v k * f (x k)) -
        v 0 * (∑ k ∈ Finset.Icc 1 (N + 1), h k * v k) * f xHat := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_subgradRefCoeff]
  linarith

/-- Classical constant-weight (`v ≡ 1`) projected subgradient telescoping inequality. -/
theorem sum_mul_sub_le_of_isProjSubgradTraj {X : Set H} {f : H → ℝ} {N : ℕ} {h : ℕ → ℝ}
    {x g : ℕ → H} {xHat : H} (hclosed : IsClosed X) (hf : ConvexOn ℝ X f) (hxHat : xHat ∈ X)
    (htraj : IsProjSubgradTraj X f N h x g) (hg_last : g (N + 1) ∈ hilbertSubdiff f (x (N + 1)))
    (hh : ∀ k ∈ Finset.Icc 1 (N + 1), 0 ≤ h k) :
    ∑ k ∈ Finset.Icc 1 (N + 1), h k * (f (x k) - f xHat) ≤
      (1 / 2) * ‖x 1 - xHat‖ ^ 2 +
        (1 / 2) * ∑ k ∈ Finset.Icc 1 (N + 1), (h k) ^ 2 * ‖g k‖ ^ 2 := by
  have h1 := weighted_subgrad_ref_gap_ineq (v := fun _ ↦ (1 : ℝ)) hclosed hf hxHat htraj hg_last hh
    zero_lt_one (fun _ _ ↦ le_rfl)
  rw [Finset.sum_congr rfl fun k _ ↦ show subgradRefCoeff N h (fun _ ↦ (1 : ℝ)) k *
      (f (x k) - f xHat) = h k * (f (x k) - f xHat) by simp [subgradRefCoeff_def],
    Finset.sum_congr rfl fun k _ ↦ show (h k) ^ 2 * (1 : ℝ) ^ 2 * ‖g k‖ ^ 2 =
      (h k) ^ 2 * ‖g k‖ ^ 2 by ring] at h1
  linarith

private lemma sum_mul_sub_le_quad_bound {X : Set H} {f : H → ℝ} {N : ℕ} {h : ℕ → ℝ} {x g : ℕ → H}
    {xHat : H} {B R : ℝ} (hclosed : IsClosed X) (hf : ConvexOn ℝ X f) (hxHat : xHat ∈ X)
    (htraj : IsProjSubgradTraj X f N h x g) (hg_last : g (N + 1) ∈ hilbertSubdiff f (x (N + 1)))
    (hh : ∀ k ∈ Finset.Icc 1 (N + 1), 0 ≤ h k)
    (hg_norm : ∀ k ∈ Finset.Icc 1 (N + 1), ‖g k‖ ≤ B) (hR : ‖x 1 - xHat‖ ≤ R) :
    2 * ∑ k ∈ Finset.Icc 1 (N + 1), h k * (f (x k) - f xHat) ≤
      R ^ 2 + B ^ 2 * ∑ k ∈ Finset.Icc 1 (N + 1), (h k) ^ 2 := by
  have htel := sum_mul_sub_le_of_isProjSubgradTraj hclosed hf hxHat htraj hg_last hh
  have hR_sq : ‖x 1 - xHat‖ ^ 2 ≤ R ^ 2 := sq_le_sq' (by linarith [norm_nonneg (x 1 - xHat)]) hR
  have hg_sq : ∑ k ∈ Finset.Icc 1 (N + 1), (h k) ^ 2 * ‖g k‖ ^ 2 ≤
      B ^ 2 * ∑ k ∈ Finset.Icc 1 (N + 1), (h k) ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k hk ↦ ?_
    have hgk := sq_le_sq' (by linarith [norm_nonneg (g k), hg_norm k hk]) (hg_norm k hk)
    nlinarith [sq_nonneg (h k)]
  linarith

/-- Best-iterate suboptimality bound along any projected subgradient trajectory on a closed set `X`
when `‖g k‖ ≤ B` for `1 ≤ k ≤ N + 1`. -/
theorem best_iterate_sub_le_of_norm_le {X : Set H} {f : H → ℝ} {N : ℕ} {h : ℕ → ℝ} {x g : ℕ → H}
    {xHat : H} {B R : ℝ} (hclosed : IsClosed X) (hf : ConvexOn ℝ X f) (hxHat : xHat ∈ X)
    (htraj : IsProjSubgradTraj X f N h x g) (hg_last : g (N + 1) ∈ hilbertSubdiff f (x (N + 1)))
    (hh : ∀ k ∈ Finset.Icc 1 (N + 1), 0 ≤ h k) (hsum_pos : 0 < ∑ k ∈ Finset.Icc 1 (N + 1), h k)
    (hg_norm : ∀ k ∈ Finset.Icc 1 (N + 1), ‖g k‖ ≤ B) (hR : ‖x 1 - xHat‖ ≤ R) :
    (Finset.Icc 1 (N + 1)).inf' (by simp) (fun k ↦ f (x k)) - f xHat ≤
      (R ^ 2 + B ^ 2 * ∑ k ∈ Finset.Icc 1 (N + 1), (h k) ^ 2) /
        (2 * ∑ k ∈ Finset.Icc 1 (N + 1), h k) := by
  have hquad := sum_mul_sub_le_quad_bound hclosed hf hxHat htraj hg_last hh hg_norm hR
  have hmin_sum : (∑ k ∈ Finset.Icc 1 (N + 1), h k) *
      ((Finset.Icc 1 (N + 1)).inf' (by simp) (fun k ↦ f (x k)) - f xHat) ≤
      ∑ k ∈ Finset.Icc 1 (N + 1), h k * (f (x k) - f xHat) := by
    rw [Finset.sum_mul]; exact Finset.sum_le_sum fun k hk ↦
      mul_le_mul_of_nonneg_left (sub_le_sub_right (Finset.inf'_le _ hk) _) (hh k hk)
  rw [le_div_iff₀ (by positivity)]; linarith

/-- Best-iterate suboptimality bound under `IsSubdifferentiableOn` and `HasBoundedSubgradOn`. -/
theorem best_iterate_sub_le_of_isProjSubgradTraj {X : Set H} {f : H → ℝ} {N : ℕ} {h : ℕ → ℝ}
    {x g : ℕ → H} {xHat : H} {B R : ℝ} (hclosed : IsClosed X) (hconv : Convex ℝ X)
    (hsub : IsSubdifferentiableOn X f) (hb : HasBoundedSubgradOn X f B) (hxHat : xHat ∈ X)
    (htraj : IsProjSubgradTraj X f N h x g) (hh : ∀ k ∈ Finset.Icc 1 (N + 1), 0 ≤ h k)
    (hsum_pos : 0 < ∑ k ∈ Finset.Icc 1 (N + 1), h k) (hR : ‖x 1 - xHat‖ ≤ R) :
    (Finset.Icc 1 (N + 1)).inf' (by simp) (fun k ↦ f (x k)) - f xHat ≤
      (R ^ 2 + B ^ 2 * ∑ k ∈ Finset.Icc 1 (N + 1), (h k) ^ 2) /
        (2 * ∑ k ∈ Finset.Icc 1 (N + 1), h k) := by
  obtain ⟨g', htraj', hg'_last, hg'_norm⟩ := htraj.exists_extended_subgrad hclosed hconv hsub hb
  exact best_iterate_sub_le_of_norm_le hclosed (hsub.convexOn hconv) hxHat htraj' hg'_last hh
    hsum_pos hg'_norm hR

/-- Ergodic suboptimality bound when `‖g k‖ ≤ B` for `1 ≤ k ≤ N + 1`. -/
theorem ergodicSubgradAvg_sub_le_of_norm_le {X : Set H} {f : H → ℝ} {N : ℕ} {h : ℕ → ℝ}
    {x g : ℕ → H} {xHat : H} {B R : ℝ} (hclosed : IsClosed X) (hf : ConvexOn ℝ X f)
    (hxHat : xHat ∈ X) (htraj : IsProjSubgradTraj X f N h x g)
    (hg_last : g (N + 1) ∈ hilbertSubdiff f (x (N + 1))) (hh : ∀ k ∈ Finset.Icc 1 (N + 1), 0 ≤ h k)
    (hsum_pos : 0 < ∑ k ∈ Finset.Icc 1 (N + 1), h k)
    (hg_norm : ∀ k ∈ Finset.Icc 1 (N + 1), ‖g k‖ ≤ B) (hR : ‖x 1 - xHat‖ ≤ R) :
    f (ergodicSubgradAvg N h x) - f xHat ≤
      (R ^ 2 + B ^ 2 * ∑ k ∈ Finset.Icc 1 (N + 1), (h k) ^ 2) /
        (2 * ∑ k ∈ Finset.Icc 1 (N + 1), h k) := by
  have hquad := sum_mul_sub_le_quad_bound hclosed hf hxHat htraj hg_last hh hg_norm hR
  set S : ℝ := ∑ k ∈ Finset.Icc 1 (N + 1), h k
  have hrew : ergodicSubgradAvg N h x = ∑ k ∈ Finset.Icc 1 (N + 1), (h k / S) • x k := by
    rw [ergodicSubgradAvg_def, Finset.smul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [smul_smul, inv_mul_eq_div]
  have hw_sum : ∑ k ∈ Finset.Icc 1 (N + 1), h k / S = 1 := by
    rw [← Finset.sum_div, div_self hsum_pos.ne']
  have hjensen := hf.map_sum_le (fun k hk ↦ div_nonneg (hh k hk) hsum_pos.le) hw_sum
    (fun k hk ↦ htraj.mem_of_le hclosed hf.1 hk)
  rw [← hrew] at hjensen; simp only [smul_eq_mul] at hjensen
  have hm := mul_le_mul_of_nonneg_left hjensen hsum_pos.le
  rw [Finset.mul_sum, Finset.sum_congr rfl fun k _ ↦
    show S * (h k / S * f (x k)) = h k * f (x k) by field_simp [hsum_pos.ne']] at hm
  have hsub_eq : ∑ k ∈ Finset.Icc 1 (N + 1), h k * (f (x k) - f xHat) =
      (∑ k ∈ Finset.Icc 1 (N + 1), h k * f (x k)) - S * f xHat := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]; rfl
  rw [le_div_iff₀ (by positivity)]; linarith

/-- Ergodic suboptimality bound under `IsSubdifferentiableOn` and `HasBoundedSubgradOn`. -/
theorem ergodicSubgradAvg_sub_le_of_isProjSubgradTraj {X : Set H} {f : H → ℝ} {N : ℕ} {h : ℕ → ℝ}
    {x g : ℕ → H} {xHat : H} {B R : ℝ} (hclosed : IsClosed X) (hconv : Convex ℝ X)
    (hsub : IsSubdifferentiableOn X f) (hb : HasBoundedSubgradOn X f B) (hxHat : xHat ∈ X)
    (htraj : IsProjSubgradTraj X f N h x g) (hh : ∀ k ∈ Finset.Icc 1 (N + 1), 0 ≤ h k)
    (hsum_pos : 0 < ∑ k ∈ Finset.Icc 1 (N + 1), h k) (hR : ‖x 1 - xHat‖ ≤ R) :
    f (ergodicSubgradAvg N h x) - f xHat ≤
      (R ^ 2 + B ^ 2 * ∑ k ∈ Finset.Icc 1 (N + 1), (h k) ^ 2) /
        (2 * ∑ k ∈ Finset.Icc 1 (N + 1), h k) := by
  obtain ⟨g', htraj', hg'_last, hg'_norm⟩ := htraj.exists_extended_subgrad hclosed hconv hsub hb
  exact ergodicSubgradAvg_sub_le_of_norm_le hclosed (hsub.convexOn hconv) hxHat htraj' hg'_last hh
    hsum_pos hg'_norm hR

private lemma const_step_rate_eval {N : ℕ} {B R : ℝ} (hB : 0 < B) (hR : 0 < R)
    {h : ℕ → ℝ} (hh : ∀ k ∈ Finset.Icc 1 (N + 1), h k = R / (B * Real.sqrt (N + 1))) :
    (0 < ∑ k ∈ Finset.Icc 1 (N + 1), h k) ∧
      (R ^ 2 + B ^ 2 * ∑ k ∈ Finset.Icc 1 (N + 1), (h k) ^ 2) /
          (2 * ∑ k ∈ Finset.Icc 1 (N + 1), h k) = B * R / Real.sqrt (N + 1) := by
  set M : ℝ := (N : ℝ) + 1; set η : ℝ := R / (B * Real.sqrt M); have hM_pos : 0 < M := by positivity
  have hsM_pos : 0 < Real.sqrt M := Real.sqrt_pos.mpr hM_pos
  have hη_pos : 0 < η := div_pos hR (mul_pos hB hsM_pos)
  have hcard : ((Finset.Icc 1 (N + 1)).card : ℝ) = M := by rw [Nat.card_Icc]; push_cast; ring
  have hsum_h : ∑ k ∈ Finset.Icc 1 (N + 1), h k = M * η := by
    rw [Finset.sum_congr rfl fun k hk ↦ hh k hk, Finset.sum_const, nsmul_eq_mul, hcard]
  have hsum_sq : ∑ k ∈ Finset.Icc 1 (N + 1), (h k) ^ 2 = M * η ^ 2 := by
    rw [Finset.sum_congr rfl fun k hk ↦ by rw [hh k hk], Finset.sum_const, nsmul_eq_mul, hcard]
  refine ⟨by rw [hsum_h]; positivity, ?_⟩
  rw [hsum_h, hsum_sq]; dsimp [η]; field_simp [hB.ne', hR.ne', hM_pos.ne', hsM_pos.ne']
  rw [Real.sq_sqrt hM_pos.le]; ring

/-- Optimal constant step-size `h k = R / (B * √(N + 1))` best-iterate rate `B * R / √(N + 1)`. -/
theorem best_iterate_sub_le_div_sqrt {X : Set H} {f : H → ℝ} {N : ℕ} {h : ℕ → ℝ} {x g : ℕ → H}
    {xHat : H} {B R : ℝ} (hclosed : IsClosed X) (hconv : Convex ℝ X)
    (hsub : IsSubdifferentiableOn X f) (hb : HasBoundedSubgradOn X f B) (hxHat : xHat ∈ X)
    (htraj : IsProjSubgradTraj X f N h x g) (hR : ‖x 1 - xHat‖ ≤ R)
    (hh_eq : ∀ k ∈ Finset.Icc 1 (N + 1), h k = R / (B * Real.sqrt (N + 1))) :
    (Finset.Icc 1 (N + 1)).inf' (by simp) (fun k ↦ f (x k)) - f xHat ≤
      B * R / Real.sqrt (N + 1) := by
  have hinf := Finset.inf'_le (fun k ↦ f (x k)) (Finset.mem_Icc.mpr ⟨le_rfl, Nat.le_add_left 1 N⟩)
  rcases eq_or_lt_of_le (hb.nonneg htraj.nonempty hsub) with rfl | hB_pos
  · simp only [zero_mul, zero_div]; linarith [hb.eq_of_zero hsub htraj.1 hxHat]
  · rcases eq_or_lt_of_le ((norm_nonneg _).trans hR) with rfl | hR_pos
    · simp only [mul_zero, zero_div, sub_eq_zero.mp (norm_le_zero_iff.mp hR)] at hinf ⊢; linarith
    · obtain ⟨hsum_pos, hval⟩ := const_step_rate_eval hB_pos hR_pos hh_eq
      rw [← hval]; exact best_iterate_sub_le_of_isProjSubgradTraj hclosed hconv hsub hb hxHat htraj
        (fun k hk ↦ by rw [hh_eq k hk]; positivity) hsum_pos hR

/-- Optimal constant step-size `h k = R / (B * √(N + 1))` ergodic rate `B * R / √(N + 1)`. -/
theorem ergodicSubgradAvg_sub_le_div_sqrt {X : Set H} {f : H → ℝ} {N : ℕ} {h : ℕ → ℝ}
    {x g : ℕ → H} {xHat : H} {B R : ℝ} (hclosed : IsClosed X) (hconv : Convex ℝ X)
    (hsub : IsSubdifferentiableOn X f) (hb : HasBoundedSubgradOn X f B) (hxHat : xHat ∈ X)
    (htraj : IsProjSubgradTraj X f N h x g) (hB : 0 < B) (hR_pos : 0 < R) (hR : ‖x 1 - xHat‖ ≤ R)
    (hh_eq : ∀ k ∈ Finset.Icc 1 (N + 1), h k = R / (B * Real.sqrt (N + 1))) :
    f (ergodicSubgradAvg N h x) - f xHat ≤ B * R / Real.sqrt (N + 1) := by
  obtain ⟨hsum_pos, hval⟩ := const_step_rate_eval hB hR_pos hh_eq
  rw [← hval]; exact ergodicSubgradAvg_sub_le_of_isProjSubgradTraj hclosed hconv hsub hb hxHat htraj
    (fun k hk ↦ by rw [hh_eq k hk]; positivity) hsum_pos hR

end HilbertRates

end WeightedMovingReference

/-! ### 4. Non-vacuity and hypothesis-sharpness witnesses -/

section Witnesses

private lemma exists_unit_vec {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [Nontrivial H] :
    ∃ u : H, ‖u‖ = 1 ∧ u ≠ 0 ∧ ∀ z : H, u ∈ hilbertSubdiff (fun y ↦ ⟪u, y⟫_ℝ) z := by
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : H); have hv₀_pos : 0 < ‖v₀‖ := norm_pos_iff.mpr hv₀
  set u : H := ‖v₀‖⁻¹ • v₀
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv₀_pos.le), inv_mul_cancel₀ hv₀_pos.ne']
  exact ⟨u, hu_norm, fun h0 ↦ by rw [h0, norm_zero] at hu_norm; norm_num at hu_norm,
    fun z ↦ mem_hilbertSubdiff_iff.mpr fun y ↦ by rw [inner_sub_right]; linarith⟩

/-- `[Nontrivial H]` constrained closed-ball witness: on `X = Metric.closedBall (0 : H) 1`
(`X ≠ Set.univ`), a continuous linear objective `f` admits minimizer `xStar ∈ X` and a 1-step
projected subgradient trajectory `(x, g)` with `g 1 ≠ 0`, `x 1 - h 1 • g 1 ∉ X`, and `x 2 ≠ x 1`. -/
theorem exists_constrained_projSubgradTraj_closedBall {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [Nontrivial H] :
    ∃ (X : Set H) (f : H → ℝ) (xStar : H) (h : ℕ → ℝ) (x g : ℕ → H),
      X ≠ Set.univ ∧ IsClosed X ∧ Convex ℝ X ∧ IsSubdifferentiableOn X f ∧
        HasBoundedSubgradOn X f 1 ∧ xStar ∈ X ∧ IsMinOn f X xStar ∧
        IsProjSubgradTraj X f 1 h x g ∧ g 1 ≠ 0 ∧ x 1 - h 1 • g 1 ∉ X ∧ x 2 ≠ x 1 := by
  obtain ⟨u, hu_norm, hu_ne, hu_global⟩ := exists_unit_vec (H := H)
  set X : Set H := Metric.closedBall (0 : H) 1; set f : H → ℝ := fun z ↦ ⟪u, z⟫_ℝ
  have hlip : LipschitzWith 1 f := LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ by
    rw [Real.dist_eq, dist_eq_norm]; dsimp [f]; rw [← inner_sub_right]
    simpa [hu_norm] using abs_real_inner_le_norm u (z₁ - z₂)
  have hX_ne : X ≠ Set.univ := fun heq ↦ by
    have h2 : (2 : ℝ) • u ∈ X := heq ▸ mem_univ _
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, hu_norm] at h2; norm_num at h2
  let h : ℕ → ℝ := fun _ ↦ 2; let g : ℕ → H := fun _ ↦ u
  let x : ℕ → H := fun k ↦ if k ≤ 1 then (1 / 2 : ℝ) • u else -u
  have hx1_mem : x 1 ∈ X := by
    simp only [x, le_rfl, ↓reduceIte, X, Metric.mem_closedBall, dist_zero_right, norm_smul, hu_norm]
    norm_num
  have hmin_mem : -u ∈ X := by simp [X, Metric.mem_closedBall, dist_zero_right, hu_norm]
  have hmin : IsMinOn f X (-u) := fun y hy ↦ by
    dsimp [f]; rw [inner_neg_right, real_inner_self_eq_norm_sq, hu_norm]
    have habs := abs_real_inner_le_norm u y; rw [hu_norm, one_mul] at habs
    have hy_norm : ‖y‖ ≤ 1 := by simpa [X, Metric.mem_closedBall, dist_zero_right] using hy
    linarith [(abs_le.mp habs).1]
  have hproj_eq : metricProj X (-(3 / 2 : ℝ) • u) = -u := by
    refine ((eq_metricProj_iff ⟨x 1, hx1_mem⟩ Metric.isClosed_closedBall
      (convex_closedBall 0 1)).mpr ⟨hmin_mem, fun y hy ↦ ?_⟩).symm
    rw [show -(3 / 2 : ℝ) • u - -u = -(1 / 2 : ℝ) • u by module, sub_neg_eq_add,
      real_inner_smul_left, inner_add_right, real_inner_self_eq_norm_sq, hu_norm]
    have habs := abs_real_inner_le_norm u y; rw [hu_norm, one_mul] at habs
    have hy_norm : ‖y‖ ≤ 1 := by simpa [X, Metric.mem_closedBall, dist_zero_right] using hy
    linarith [(abs_le.mp habs).1]
  have htraj : IsProjSubgradTraj X f 1 h x g := ⟨hx1_mem, fun k _ ↦ hu_global (x k), fun k hk ↦ by
    obtain rfl : k = 1 := by simpa using hk
    simp only [x, show ¬(2 ≤ 1) by omega, ↓reduceIte, le_rfl, h, g, projSubgradStep_def,
      show (1 / 2 : ℝ) • u - (2 : ℝ) • u = -(3 / 2 : ℝ) • u by module, hproj_eq]⟩
  have hout : x 1 - h 1 • g 1 ∉ X := by
    rw [show x 1 - h 1 • g 1 = -(3 / 2 : ℝ) • u by simp only [x, le_rfl, ↓reduceIte, h, g]; module,
      Metric.mem_closedBall, dist_zero_right, norm_smul, hu_norm]; norm_num
  have hx2_ne : x 2 ≠ x 1 := fun heq ↦ by
    have hdiff : ‖x 2 - x 1‖ = 3 / 2 := by
      rw [show x 2 - x 1 = -(3 / 2 : ℝ) • u by
        simp only [x, show ¬(2 ≤ 1) by omega, ↓reduceIte, le_rfl]; module, norm_smul, hu_norm]
      norm_num
    rw [heq, sub_self, norm_zero] at hdiff; norm_num at hdiff
  exact ⟨X, f, -u, h, x, g, hX_ne, Metric.isClosed_closedBall, convex_closedBall 0 1,
    fun z _ ↦ ⟨u, hu_global z⟩, by simpa using hasBoundedSubgradOn_of_lipschitzWith hlip X,
    hmin_mem, hmin, htraj, hu_ne, hout, hx2_ne⟩

/-- Domain-locality witness on `[Nontrivial H]`: `f z = (1 / 2) * ‖z‖ ^ 2` is subdifferentiable and
has `1`-bounded subgradients on `Metric.closedBall (0 : H) 1`, yet fails `HasBoundedSubgradOn` on
`Set.univ` for every `B : ℝ`. -/
theorem exists_boundedSubgradOn_closedBall_not_univ {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [Nontrivial H] :
    let X : Set H := Metric.closedBall (0 : H) 1
    let f : H → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2
    IsClosed X ∧ Convex ℝ X ∧ IsSubdifferentiableOn X f ∧ HasBoundedSubgradOn X f 1 ∧
      ∀ B : ℝ, ¬ HasBoundedSubgradOn Set.univ f B := by
  dsimp only; obtain ⟨u, hu_norm, _, _⟩ := exists_unit_vec (H := H)
  have hself : ∀ z : H, z ∈ hilbertSubdiff (fun w : H ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2) z := fun z ↦
    mem_hilbertSubdiff_iff.mpr fun y ↦ by
      linarith [sq_nonneg ‖y - z‖,
        show ‖y - z‖ ^ 2 = ‖y‖ ^ 2 - 2 * ⟪z, y⟫_ℝ + ‖z‖ ^ 2 by
          rw [norm_sub_sq_real, real_inner_comm y z],
        show ⟪z, y - z⟫_ℝ = ⟪z, y⟫_ℝ - ‖z‖ ^ 2 by rw [inner_sub_right, real_inner_self_eq_norm_sq]]
  have heq : ∀ z g : H, g ∈ hilbertSubdiff (fun w : H ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2) z → g = z :=
    fun z g hg ↦ by
      set w : H := g - z; have hstep := mem_hilbertSubdiff_iff.mp hg (z + (1 / 2 : ℝ) • w)
      rw [add_sub_cancel_left, norm_add_sq_real, real_inner_smul_right, real_inner_smul_right,
        norm_smul, show ‖(1 / 2 : ℝ)‖ = 1 / 2 by norm_num, mul_pow] at hstep
      have hgw : ⟪g, w⟫_ℝ - ⟪z, w⟫_ℝ = ‖w‖ ^ 2 := by
        rw [← inner_sub_left, real_inner_self_eq_norm_sq]
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith [sq_nonneg ‖w‖])))
  refine ⟨Metric.isClosed_closedBall, convex_closedBall 0 1, fun z _ ↦ ⟨z, hself z⟩,
    fun z hz g hg ↦ by rw [heq z g hg]; simpa [Metric.mem_closedBall, dist_zero_right] using hz,
    fun B hb ↦ ?_⟩
  set c : ℝ := |B| + 1; have hc_pos : 0 < c := by positivity
  have hle := hb (c • u) (mem_univ _) (c • u) (hself (c • u))
  rw [norm_smul, Real.norm_of_nonneg hc_pos.le, hu_norm, mul_one] at hle; linarith [le_abs_self B]

/-- Boundary-jump sharpness counterexample on `X = Set.Ici (0 : ℝ)`
(`f x = if x = 0 then 1 else 0`): `X` is closed and convex, `f` is convex on `X`, and
`HasBoundedSubgradOn X f 0` holds, yet `¬ IsSubdifferentiableOn X f` and `f 0 - f 1 = 1 > 0`. -/
theorem exists_jump_without_isSubdifferentiableOn :
    let X : Set ℝ := Set.Ici 0
    let f : ℝ → ℝ := fun x ↦ if x = 0 then 1 else 0
    IsClosed X ∧ Convex ℝ X ∧ ConvexOn ℝ X f ∧ HasBoundedSubgradOn X f 0 ∧
      ¬ IsSubdifferentiableOn X f ∧ f 0 - f 1 = 1 := by
  dsimp only
  have hconvOn : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun x ↦ if x = 0 then (1 : ℝ) else 0) := by
    refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
    rw [Set.mem_Ici] at hx hy; simp only [smul_eq_mul]
    by_cases hcomb : a * x + b * y = 0
    · simp only [hcomb, ↓reduceIte]
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · simp [show y = 0 by nlinarith, show b = 1 by linarith]
      · rcases eq_or_lt_of_le hy with rfl | hy_pos
        · simp [show x = 0 by nlinarith]; linarith
        · simp [show x = 0 by nlinarith, hy_pos.ne', show a = 1 by nlinarith]
    · simp only [hcomb, ↓reduceIte]; split_ifs <;> positivity
  have hsub0_empty : ∀ g : ℝ, g ∉ hilbertSubdiff (fun x : ℝ ↦ if x = 0 then 1 else 0) 0 := by
    intro g hg; set y : ℝ := 1 / (|g| + 1); have hy_pos : 0 < y := by positivity
    have hineq := mem_hilbertSubdiff_iff.mp hg y
    simp only [↓reduceIte, hy_pos.ne', sub_zero, RCLike.inner_apply, conj_trivial] at hineq
    have hdenom : 0 < |g| + 1 := by positivity
    have hmul := mul_nonpos_of_nonneg_of_nonpos hdenom.le hineq
    rw [show (|g| + 1) * (1 + y * g) = |g| + 1 + g by dsimp [y]; field_simp [hdenom.ne']] at hmul
    linarith [neg_abs_le g]
  have hb0 : HasBoundedSubgradOn (Set.Ici (0 : ℝ)) (fun x ↦ if x = 0 then (1 : ℝ) else 0) 0 := by
    intro x hx g hg; rw [Set.mem_Ici] at hx; rcases eq_or_lt_of_le hx with rfl | hx_pos
    · exact False.elim (hsub0_empty g hg)
    · have h1 := mem_hilbertSubdiff_iff.mp hg (x + 1)
      have h2 := mem_hilbertSubdiff_iff.mp hg (x / 2)
      simp only [hx_pos.ne', (show x + 1 ≠ 0 by linarith), (show x / 2 ≠ 0 by linarith), ↓reduceIte,
        zero_add, RCLike.inner_apply, conj_trivial] at h1 h2
      simp [show g = 0 by nlinarith]
  refine ⟨isClosed_Ici, convex_Ici 0, hconvOn, hb0, fun hsub ↦ ?_, by norm_num⟩
  obtain ⟨g, hg⟩ := hsub 0 (Set.mem_Ici.mpr le_rfl); exact hsub0_empty g hg

end Witnesses

end Optimization
