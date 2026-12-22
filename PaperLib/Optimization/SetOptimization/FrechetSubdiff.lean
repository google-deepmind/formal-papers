module

public import PaperLib.Optimization.Conic.ProperCone
public import PaperLib.Optimization.SetOptimization.Excess
public import PaperLib.Optimization.VariationalAnalysis.NormalCone

import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Conic Fréchet Subdifferentials and K-Lipschitz Continuity

This module develops conic first-order Fréchet differentiation and $K$-Lipschitz continuity for
set-valued maps $F : Z \to \mathrm{Set}\, X$ between real normed spaces relative to a proper cone
$K : \mathrm{ProperCone}\,\mathbb{R}\, X$:

1. **Epigraphical set-valued maps (`SetValuedMap.epigraphMap`)**:
   the epigraphical map $z \mapsto F(z) + K$, membership formulas, constant-set additivity, and
   cone absorption.
2. **Conic Fréchet lower and upper subdifferentials (`SetValuedMap.conicFrechetSubdiff`,
   `SetValuedMap.conicUpperFrechetSubdiff`)**:
   excess-quotient definitions along $\mathcal{N}_{\neq}(\bar{z})$, ball characterizations, norm
   closedness, convexity under epigraphical convexity, monotonicity in the cone, singleton-shift
   invariance, and exact correspondences with `VariationalAnalysis.frechetSubdiff` and `HasFDerivAt`
   for scalar and interval maps relative to `ProperCone.positive ℝ ℝ`.
3. **$K$-Lipschitz continuity (`SetValuedMap.IsKLipschitzAt`)**:
   local $K$-Lipschitz continuity in direction $e \in S_X \cap K$ (equivalent to local Lipschitz
   continuity on scalar singletons).
4. **Concrete scalar/interval witnesses on `ℝ`**:
   with $K = \mathrm{ProperCone.positive}\,\mathbb{R}\,\mathbb{R}$, $z \mapsto [z^2, z^2 + 1]$
   has $0$ in both subdifferentials at $0$, whereas $z \mapsto [|z|, |z| + 1]$ is $K$-Lipschitz at
   $0$ with $0$ in its lower subdifferential and empty upper subdifferential.

## Main declarations

- `SetValuedMap.epigraphMap` (`_def`, `_apply`, `mem_epigraphMap_iff`, `epigraphMap_add_const`,
  `subset_epigraphMap`, `epigraphMap_add_cone`).
- `SetValuedMap.conicFrechetSubdiff` (`_def`, `mem_conicFrechetSubdiff_iff`,
  `mem_conicFrechetSubdiff_iff_ball`, `mem_conicFrechetSubdiff_iff_subset`,
  `isClosed_conicFrechetSubdiff`, `convex_conicFrechetSubdiff`,
  `conicFrechetSubdiff_mono_cone`, `conicFrechetSubdiff_subset_add_const`,
  `conicFrechetSubdiff_add_singleton`).
- `SetValuedMap.conicUpperFrechetSubdiff` (`_def`, `mem_conicUpperFrechetSubdiff_iff`,
  `mem_conicUpperFrechetSubdiff_iff_ball`, `mem_conicUpperFrechetSubdiff_iff_subset`,
  `isClosed_conicUpperFrechetSubdiff`, `conicUpperFrechetSubdiff_mono_cone`,
  `conicUpperFrechetSubdiff_subset_add_const`, `conicUpperFrechetSubdiff_add_singleton`).
- `SetValuedMap.epigraphMap_singleton_positive`, `SetValuedMap.epigraphMap_Icc_positive`,
  `SetValuedMap.mem_conicFrechetSubdiff_singleton_positive_iff`,
  `SetValuedMap.mem_conicUpperFrechetSubdiff_singleton_positive_iff`,
  `SetValuedMap.hasFDerivAt_iff_mem_conicFrechetSubdiff_and_upper`,
  `SetValuedMap.conicFrechetSubdiff_Icc_positive`,
  `SetValuedMap.conicUpperFrechetSubdiff_Icc_positive`.
- `SetValuedMap.IsKLipschitzAt` (`_def`, `_iff`, `.epigraphMap_subset`, `.mono`,
  `isKLipschitzAt_singleton_positive_iff`).
- `SetValuedMap.zero_mem_conicFrechetSubdiff_Icc_sq`,
  `SetValuedMap.zero_mem_conicUpperFrechetSubdiff_Icc_sq`,
  `SetValuedMap.zero_mem_conicFrechetSubdiff_Icc_abs`,
  `SetValuedMap.conicUpperFrechetSubdiff_Icc_abs_eq_empty`, `SetValuedMap.isKLipschitzAt_Icc_abs`.

## References

* Marius Durea, Elena-Andreea Florea, *Conic cancellation laws and some applications*,
  arXiv:2307.07185 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set
open scoped Pointwise ENNReal NNReal Topology

namespace SetValuedMap

/-! ### Epigraphical set-valued maps -/

section EpigraphMap

variable {Z X : Type*} [AddCommMonoid X] [TopologicalSpace X] [Module ℝ X]

/-- The `K`-epigraphical set-valued map `z ↦ F z + (K : Set X)` associated with `F : Z → Set X`
and a proper cone `K : ProperCone ℝ X`. -/
def epigraphMap (K : ProperCone ℝ X) (F : Z → Set X) (z : Z) : Set X :=
  F z + (K : Set X)

/-- Definitional formula for `SetValuedMap.epigraphMap`. -/
lemma epigraphMap_def (K : ProperCone ℝ X) (F : Z → Set X) :
    epigraphMap K F = fun z ↦ F z + (K : Set X) := rfl

/-- Evaluation formula for `SetValuedMap.epigraphMap`. -/
@[simp, grind =] lemma epigraphMap_apply (K : ProperCone ℝ X) (F : Z → Set X) (z : Z) :
    epigraphMap K F z = F z + (K : Set X) := rfl

/-- Membership characterization for `SetValuedMap.epigraphMap`. -/
lemma mem_epigraphMap_iff {K : ProperCone ℝ X} {F : Z → Set X} {z : Z} {x : X} :
    x ∈ epigraphMap K F z ↔ ∃ y ∈ F z, ∃ k ∈ K, y + k = x := by
  simp only [epigraphMap_apply, Set.mem_add, SetLike.mem_coe]

/-- Adding a constant set `A` commutes with taking the `K`-epigraphical map. -/
theorem epigraphMap_add_const (K : ProperCone ℝ X) (F : Z → Set X) (A : Set X) (z : Z) :
    epigraphMap K (fun w ↦ F w + A) z = epigraphMap K F z + A := by
  simp only [epigraphMap_apply, add_right_comm]

/-- Every value `F z` is contained in `epigraphMap K F z`. -/
theorem subset_epigraphMap (K : ProperCone ℝ X) (F : Z → Set X) (z : Z) :
    F z ⊆ epigraphMap K F z :=
  fun y hy ↦ ⟨y, hy, 0, K.zero_mem, add_zero y⟩

/-- Adding `K` to `epigraphMap K F z` leaves it unchanged. -/
theorem epigraphMap_add_cone (K : ProperCone ℝ X) (F : Z → Set X) (z : Z) :
    epigraphMap K F z + (K : Set X) = epigraphMap K F z := by
  refine Subset.antisymm ?_ (fun x hx ↦ ⟨x, hx, 0, K.zero_mem, add_zero x⟩)
  rintro _ ⟨_, ⟨y, hy, k₁, hk₁, rfl⟩, k₂, hk₂, rfl⟩
  exact ⟨y, hy, k₁ + k₂, K.add_mem hk₁ hk₂, (add_assoc y k₁ k₂).symm⟩

private lemma add_cone_eq_of_le {K₁ K₂ : ProperCone ℝ X} (hK : K₁ ≤ K₂) :
    (K₁ : Set X) + (K₂ : Set X) = (K₂ : Set X) := by
  refine Subset.antisymm ?_ (fun x hx ↦ ⟨0, K₁.zero_mem, x, hx, zero_add x⟩)
  rintro _ ⟨a, ha, b, hb, rfl⟩
  exact K₂.add_mem (hK ha) hb

private lemma epigraphMap_mono_cone_eq {K₁ K₂ : ProperCone ℝ X} (hK : K₁ ≤ K₂) (F : Z → Set X)
    (z : Z) : epigraphMap K₂ F z = epigraphMap K₁ F z + (K₂ : Set X) := by
  rw [epigraphMap_apply, epigraphMap_apply, add_assoc, add_cone_eq_of_le hK]

end EpigraphMap

/-! ### Conic Fréchet lower and upper subdifferentials -/

section ConicSubdiffBall

variable {Z X : Type*} [NormedAddCommGroup Z] [NormedAddCommGroup X] [NormedSpace ℝ X]

private lemma tendsto_setExcess_div_norm_iff_ball {zbar : Z} {P Q : Z → Set X}
    (hPQ : P zbar ⊆ Q zbar) :
    Tendsto (fun z : Z ↦ Metric.setExcess (P z) (Q z) / ENNReal.ofReal ‖z - zbar‖)
      (𝓝[≠] zbar) (𝓝 0) ↔
      ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ z ∈ Metric.ball zbar δ,
        P z ⊆ Q z + (ε * ‖z - zbar‖) • Metric.closedBall (0 : X) 1 := by
  constructor
  · intro h ε hε
    have hev := (ENNReal.nhds_zero_basis.tendsto_right_iff.mp h) (ENNReal.ofReal ε)
      (ENNReal.ofReal_pos.mpr hε)
    rw [eventually_nhdsWithin_iff, Metric.nhds_basis_ball.eventually_iff] at hev
    obtain ⟨δ, hδ, hball⟩ := hev
    refine ⟨δ, hδ, fun z hz ↦ ?_⟩
    rcases eq_or_ne z zbar with rfl | hzne
    · have hzero : (ε * ‖z - z‖) • Metric.closedBall (0 : X) 1 = {0} := by
        rw [sub_self, norm_zero, mul_zero]
        exact Set.zero_smul_set ⟨0, Metric.mem_closedBall_self zero_le_one⟩
      rw [hzero, Set.add_singleton]
      simpa using hPQ
    · have hdiv : Metric.setExcess (P z) (Q z) / ENNReal.ofReal ‖z - zbar‖ < ENNReal.ofReal ε :=
        hball hz hzne
      have hr_pos : 0 < ‖z - zbar‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzne)
      have hne0 : ENNReal.ofReal ‖z - zbar‖ ≠ 0 := (ENNReal.ofReal_pos.mpr hr_pos).ne'
      have hneTop : ENNReal.ofReal ‖z - zbar‖ ≠ ⊤ := ENNReal.ofReal_ne_top
      rw [ENNReal.div_lt_iff (Or.inl hne0) (Or.inl hneTop), ← ENNReal.ofReal_mul hε.le] at hdiv
      exact (Metric.subset_add_smul_ball_of_setExcess_lt hdiv).trans
        (Set.add_subset_add_left (Set.smul_set_mono Metric.ball_subset_closedBall))
  · intro h
    rw [ENNReal.tendsto_nhds_zero]
    intro r hr
    obtain ⟨ε, _, hε_pos, hεr⟩ := ENNReal.lt_iff_exists_real_btwn.mp hr
    have hε : 0 < ε := ENNReal.ofReal_pos.mp hε_pos
    obtain ⟨δ, hδ, hball⟩ := h ε hε
    rw [eventually_nhdsWithin_iff]
    refine Filter.mem_of_superset (Metric.ball_mem_nhds zbar hδ) fun z hz _ ↦ ?_
    have hle : Metric.setExcess (P z) (Q z) ≤ ENNReal.ofReal (ε * ‖z - zbar‖) :=
      Metric.setExcess_le_ofReal_of_subset_add_smul_closedBall
        (mul_nonneg hε.le (norm_nonneg _)) (hball z hz)
    rw [ENNReal.ofReal_mul hε.le] at hle
    exact (ENNReal.div_le_of_le_mul hle).trans hεr.le

end ConicSubdiffBall

section ConicSubdiff

variable {Z X : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup X] [NormedSpace ℝ X]

private lemma mem_smul_closedBall_add_clm {ε : ℝ} {h : Z} {w : X} {D : Z →L[ℝ] X}
    (hε : 0 < ε) (hw : w ∈ ((ε / 2) * ‖h‖) • Metric.closedBall (0 : X) 1)
    (hD : ‖D‖ ≤ ε / 2) :
    w + D h ∈ (ε * ‖h‖) • Metric.closedBall (0 : X) 1 := by
  have h1 : 0 ≤ (ε / 2) * ‖h‖ := mul_nonneg (half_pos hε).le (norm_nonneg _)
  have h2 : 0 ≤ ε * ‖h‖ := mul_nonneg hε.le (norm_nonneg _)
  rw [_root_.smul_unitClosedBall_of_nonneg h1, _root_.mem_closedBall_zero_iff] at hw
  rw [_root_.smul_unitClosedBall_of_nonneg h2, _root_.mem_closedBall_zero_iff]
  calc
    ‖w + D h‖ ≤ ‖w‖ + ‖D h‖ := norm_add_le _ _
    _ ≤ (ε / 2) * ‖h‖ + ‖D‖ * ‖h‖ := add_le_add hw (D.le_opNorm h)
    _ ≤ (ε / 2) * ‖h‖ + (ε / 2) * ‖h‖ :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_right hD (norm_nonneg _))
    _ = ε * ‖h‖ := by ring

/-- The conic Fréchet (lower) subdifferential of `F : Z → Set X` at `zbar : Z` with respect to
`K : ProperCone ℝ X`. -/
def conicFrechetSubdiff (K : ProperCone ℝ X) (F : Z → Set X) (zbar : Z) : Set (Z →L[ℝ] X) :=
  {T : Z →L[ℝ] X | Tendsto (fun z : Z ↦
    Metric.setExcess (epigraphMap K F z) (epigraphMap K F zbar + {T (z - zbar)}) /
      ENNReal.ofReal ‖z - zbar‖) (𝓝[≠] zbar) (𝓝 0)}

/-- Definitional formula for `SetValuedMap.conicFrechetSubdiff`. -/
lemma conicFrechetSubdiff_def (K : ProperCone ℝ X) (F : Z → Set X) (zbar : Z) :
    conicFrechetSubdiff K F zbar = {T : Z →L[ℝ] X | Tendsto (fun z : Z ↦
      Metric.setExcess (epigraphMap K F z) (epigraphMap K F zbar + {T (z - zbar)}) /
        ENNReal.ofReal ‖z - zbar‖) (𝓝[≠] zbar) (𝓝 0)} := rfl

/-- Membership characterization for `SetValuedMap.conicFrechetSubdiff`. -/
@[simp, grind =] lemma mem_conicFrechetSubdiff_iff {K : ProperCone ℝ X} {F : Z → Set X} {zbar : Z}
    {T : Z →L[ℝ] X} :
    T ∈ conicFrechetSubdiff K F zbar ↔ Tendsto (fun z : Z ↦
      Metric.setExcess (epigraphMap K F z) (epigraphMap K F zbar + {T (z - zbar)}) /
        ENNReal.ofReal ‖z - zbar‖) (𝓝[≠] zbar) (𝓝 0) := Iff.rfl

/-- Ball-inclusion characterization of `SetValuedMap.conicFrechetSubdiff`. -/
theorem mem_conicFrechetSubdiff_iff_ball {K : ProperCone ℝ X} {F : Z → Set X} {zbar : Z}
    {T : Z →L[ℝ] X} :
    T ∈ conicFrechetSubdiff K F zbar ↔
      ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ z ∈ Metric.ball zbar δ,
        epigraphMap K F z ⊆ epigraphMap K F zbar + {T (z - zbar)} +
          (ε * ‖z - zbar‖) • Metric.closedBall (0 : X) 1 := by
  rw [mem_conicFrechetSubdiff_iff]
  refine tendsto_setExcess_div_norm_iff_ball ?_
  rw [sub_self, map_zero, Set.add_singleton]; simp

/-- Value-inclusion characterization of `SetValuedMap.conicFrechetSubdiff` without the left `+ K`
term. -/
theorem mem_conicFrechetSubdiff_iff_subset {K : ProperCone ℝ X} {F : Z → Set X} {zbar : Z}
    {T : Z →L[ℝ] X} :
    T ∈ conicFrechetSubdiff K F zbar ↔
      ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ z ∈ Metric.ball zbar δ,
        F z ⊆ epigraphMap K F zbar + {T (z - zbar)} +
          (ε * ‖z - zbar‖) • Metric.closedBall (0 : X) 1 := by
  rw [mem_conicFrechetSubdiff_iff_ball]
  refine forall₂_congr fun ε _ ↦ exists_congr fun δ ↦ and_congr_right fun _ ↦
    forall₂_congr fun z _ ↦ ⟨fun h ↦ (subset_epigraphMap K F z).trans h, fun h ↦ ?_⟩
  have h1 : epigraphMap K F z ⊆ epigraphMap K F zbar + {T (z - zbar)} +
      (ε * ‖z - zbar‖) • Metric.closedBall (0 : X) 1 + (K : Set X) :=
    Set.add_subset_add_right h
  rwa [add_right_comm _ _ (K : Set X), add_right_comm (epigraphMap K F zbar),
    epigraphMap_add_cone] at h1

/-- The conic Fréchet lower subdifferential `conicFrechetSubdiff K F zbar` is norm-closed. -/
theorem isClosed_conicFrechetSubdiff (K : ProperCone ℝ X) (F : Z → Set X) (zbar : Z) :
    IsClosed (conicFrechetSubdiff K F zbar) := by
  rw [← isSeqClosed_iff_isClosed]; intro η T hη hlim
  rw [mem_conicFrechetSubdiff_iff_ball]; intro ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim (ε / 2) hε2
  have hnorm : ‖η N - T‖ ≤ ε / 2 := (dist_eq_norm (η N) T ▸ hN N le_rfl).le
  obtain ⟨δ, hδ, hball⟩ := (mem_conicFrechetSubdiff_iff_ball.mp (hη N)) (ε / 2) hε2
  refine ⟨δ, hδ, fun z hz y hy ↦ ?_⟩
  obtain ⟨_, ⟨e, he, _, rfl, rfl⟩, w, hw, rfl⟩ := Set.mem_add.mp (hball z hz hy)
  refine ⟨e + T (z - zbar), Set.add_mem_add he rfl, w + (η N - T) (z - zbar),
    mem_smul_closedBall_add_clm hε hw hnorm, ?_⟩
  simp only [sub_apply]; abel

/-- If `epigraphMap K F zbar` is convex, then `conicFrechetSubdiff K F zbar` is convex. -/
theorem convex_conicFrechetSubdiff {K : ProperCone ℝ X} {F : Z → Set X} {zbar : Z}
    (hconv : Convex ℝ (epigraphMap K F zbar)) : Convex ℝ (conicFrechetSubdiff K F zbar) := by
  intro T₁ hT₁ T₂ hT₂ a b ha hb hab
  rw [mem_conicFrechetSubdiff_iff_ball]
  intro ε hε
  obtain ⟨δ₁, hδ₁, hball₁⟩ := (mem_conicFrechetSubdiff_iff_ball.mp hT₁) ε hε
  obtain ⟨δ₂, hδ₂, hball₂⟩ := (mem_conicFrechetSubdiff_iff_ball.mp hT₂) ε hε
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun z hz y hy ↦ ?_⟩
  obtain ⟨_, ⟨e₁, he₁, _, rfl, rfl⟩, w₁, hw₁, rfl⟩ :=
    Set.mem_add.mp (hball₁ z (Metric.ball_subset_ball (min_le_left _ _) hz) hy)
  obtain ⟨_, ⟨e₂, he₂, _, rfl, hw₂eq⟩, w₂, hw₂, hy₂⟩ :=
    Set.mem_add.mp (hball₂ z (Metric.ball_subset_ball (min_le_right _ _) hz) hy)
  have hr : 0 ≤ ε * ‖z - zbar‖ := mul_nonneg hε.le (norm_nonneg _)
  rw [_root_.smul_unitClosedBall_of_nonneg hr, _root_.mem_closedBall_zero_iff] at hw₁ hw₂
  refine ⟨(a • e₁ + b • e₂) + (a • T₁ + b • T₂) (z - zbar),
    Set.add_mem_add (hconv he₁ he₂ ha hb hab) rfl, a • w₁ + b • w₂, ?_, ?_⟩
  · rw [_root_.smul_unitClosedBall_of_nonneg hr, _root_.mem_closedBall_zero_iff]
    calc
      ‖a • w₁ + b • w₂‖ ≤ ‖a • w₁‖ + ‖b • w₂‖ := norm_add_le _ _
      _ = a * ‖w₁‖ + b * ‖w₂‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      _ ≤ a * (ε * ‖z - zbar‖) + b * (ε * ‖z - zbar‖) :=
          add_le_add (mul_le_mul_of_nonneg_left hw₁ ha) (mul_le_mul_of_nonneg_left hw₂ hb)
      _ = ε * ‖z - zbar‖ := by rw [← add_mul, hab, one_mul]
  · have hcomb : a • (e₁ + T₁ (z - zbar) + w₁) + b • (e₂ + T₂ (z - zbar) + w₂) =
        e₁ + T₁ (z - zbar) + w₁ := by
      rw [← hy₂, ← hw₂eq, ← add_smul, hab, one_smul]
    rw [← hcomb]
    simp only [add_apply, smul_apply, smul_add]
    abel

/-- Enlarging the cone `K₁ ≤ K₂` enlarges `conicFrechetSubdiff`. -/
theorem conicFrechetSubdiff_mono_cone {K₁ K₂ : ProperCone ℝ X} (hK : K₁ ≤ K₂) (F : Z → Set X)
    (zbar : Z) : conicFrechetSubdiff K₁ F zbar ⊆ conicFrechetSubdiff K₂ F zbar := by
  intro T hT
  rw [mem_conicFrechetSubdiff_iff_ball] at hT ⊢
  intro ε hε
  obtain ⟨δ, hδ, hball⟩ := hT ε hε
  refine ⟨δ, hδ, fun z hz ↦ ?_⟩
  have h1 := Set.add_subset_add_right (t := (K₂ : Set X)) (hball z hz)
  rw [← epigraphMap_mono_cone_eq hK, add_right_comm _ _ (K₂ : Set X),
    add_right_comm (epigraphMap K₁ F zbar), ← epigraphMap_mono_cone_eq hK] at h1
  exact h1

/-- Adding a constant set `A` cannot shrink `conicFrechetSubdiff`. -/
theorem conicFrechetSubdiff_subset_add_const (K : ProperCone ℝ X) (F : Z → Set X) (A : Set X)
    (zbar : Z) : conicFrechetSubdiff K F zbar ⊆ conicFrechetSubdiff K (fun z ↦ F z + A) zbar := by
  intro T hT
  rw [mem_conicFrechetSubdiff_iff] at hT ⊢
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hT
    (fun _ ↦ bot_le) (fun z ↦ ENNReal.div_le_div_right ?_ _)
  rw [epigraphMap_add_const, epigraphMap_add_const, add_right_comm _ A]
  exact Metric.setExcess_add_le _ _ _

/-- Shifting `F` by a singleton `{a}` leaves `conicFrechetSubdiff` unchanged. -/
theorem conicFrechetSubdiff_add_singleton (K : ProperCone ℝ X) (F : Z → Set X) (a : X)
    (zbar : Z) :
    conicFrechetSubdiff K (fun z ↦ F z + {a}) zbar = conicFrechetSubdiff K F zbar := by
  ext T; simp only [mem_conicFrechetSubdiff_iff, epigraphMap_add_const]
  exact tendsto_congr fun z ↦ by rw [add_right_comm, Metric.setExcess_add_right]

/-- The conic upper Fréchet subdifferential of `F : Z → Set X` at `zbar : Z` with respect to
`K : ProperCone ℝ X`. -/
def conicUpperFrechetSubdiff (K : ProperCone ℝ X) (F : Z → Set X) (zbar : Z) : Set (Z →L[ℝ] X) :=
  {T : Z →L[ℝ] X | Tendsto (fun z : Z ↦
    Metric.setExcess (epigraphMap K F zbar + {T (z - zbar)}) (epigraphMap K F z) /
      ENNReal.ofReal ‖z - zbar‖) (𝓝[≠] zbar) (𝓝 0)}

/-- Definitional formula for `SetValuedMap.conicUpperFrechetSubdiff`. -/
lemma conicUpperFrechetSubdiff_def (K : ProperCone ℝ X) (F : Z → Set X) (zbar : Z) :
    conicUpperFrechetSubdiff K F zbar = {T : Z →L[ℝ] X | Tendsto (fun z : Z ↦
      Metric.setExcess (epigraphMap K F zbar + {T (z - zbar)}) (epigraphMap K F z) /
        ENNReal.ofReal ‖z - zbar‖) (𝓝[≠] zbar) (𝓝 0)} := rfl

/-- Membership characterization for `SetValuedMap.conicUpperFrechetSubdiff`. -/
@[simp, grind =] lemma mem_conicUpperFrechetSubdiff_iff {K : ProperCone ℝ X} {F : Z → Set X}
    {zbar : Z} {T : Z →L[ℝ] X} :
    T ∈ conicUpperFrechetSubdiff K F zbar ↔ Tendsto (fun z : Z ↦
      Metric.setExcess (epigraphMap K F zbar + {T (z - zbar)}) (epigraphMap K F z) /
        ENNReal.ofReal ‖z - zbar‖) (𝓝[≠] zbar) (𝓝 0) := Iff.rfl

/-- Ball-inclusion characterization of `SetValuedMap.conicUpperFrechetSubdiff`. -/
theorem mem_conicUpperFrechetSubdiff_iff_ball {K : ProperCone ℝ X} {F : Z → Set X} {zbar : Z}
    {T : Z →L[ℝ] X} :
    T ∈ conicUpperFrechetSubdiff K F zbar ↔
      ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ z ∈ Metric.ball zbar δ,
        epigraphMap K F zbar + {T (z - zbar)} ⊆
          epigraphMap K F z + (ε * ‖z - zbar‖) • Metric.closedBall (0 : X) 1 := by
  rw [mem_conicUpperFrechetSubdiff_iff]
  refine tendsto_setExcess_div_norm_iff_ball ?_
  rw [sub_self, map_zero, Set.add_singleton]; simp

/-- Value-inclusion characterization of `SetValuedMap.conicUpperFrechetSubdiff` without the left
`+ K` term. -/
theorem mem_conicUpperFrechetSubdiff_iff_subset {K : ProperCone ℝ X} {F : Z → Set X} {zbar : Z}
    {T : Z →L[ℝ] X} :
    T ∈ conicUpperFrechetSubdiff K F zbar ↔
      ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ z ∈ Metric.ball zbar δ,
        F zbar + {T (z - zbar)} ⊆
          epigraphMap K F z + (ε * ‖z - zbar‖) • Metric.closedBall (0 : X) 1 := by
  rw [mem_conicUpperFrechetSubdiff_iff_ball]
  refine forall₂_congr fun ε _ ↦ exists_congr fun δ ↦ and_congr_right fun _ ↦
    forall₂_congr fun z _ ↦
      ⟨fun h ↦ (Set.add_subset_add_right (subset_epigraphMap K F zbar)).trans h, fun h ↦ ?_⟩
  have h1 := Set.add_subset_add_right (t := (K : Set X)) h
  rwa [add_right_comm (F zbar), ← epigraphMap_apply, add_right_comm _ _ (K : Set X),
    epigraphMap_add_cone] at h1

/-- The conic Fréchet upper subdifferential `conicUpperFrechetSubdiff K F zbar` is norm-closed. -/
theorem isClosed_conicUpperFrechetSubdiff (K : ProperCone ℝ X) (F : Z → Set X) (zbar : Z) :
    IsClosed (conicUpperFrechetSubdiff K F zbar) := by
  rw [← isSeqClosed_iff_isClosed]; intro η T hη hlim
  rw [mem_conicUpperFrechetSubdiff_iff_ball]; intro ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim (ε / 2) hε2
  have hnorm : ‖T - η N‖ ≤ ε / 2 := (norm_sub_rev (η N) T ▸ dist_eq_norm (η N) T ▸ hN N le_rfl).le
  obtain ⟨δ, hδ, hball⟩ := (mem_conicUpperFrechetSubdiff_iff_ball.mp (hη N)) (ε / 2) hε2
  refine ⟨δ, hδ, fun z hz y hy ↦ ?_⟩
  obtain ⟨e, he, _, rfl, rfl⟩ := Set.mem_add.mp hy
  obtain ⟨a, ha, w, hw, hsum⟩ := Set.mem_add.mp (hball z hz (Set.add_mem_add he rfl))
  refine ⟨a, ha, w + (T - η N) (z - zbar), mem_smul_closedBall_add_clm hε hw hnorm, ?_⟩
  calc
    a + (w + (T - η N) (z - zbar)) = (a + w) + (T - η N) (z - zbar) := (add_assoc _ _ _).symm
    _ = e + η N (z - zbar) + (T - η N) (z - zbar) := by rw [hsum]
    _ = e + T (z - zbar) := by simp only [sub_apply]; abel

/-- Enlarging the cone `K₁ ≤ K₂` enlarges `conicUpperFrechetSubdiff`. -/
theorem conicUpperFrechetSubdiff_mono_cone {K₁ K₂ : ProperCone ℝ X} (hK : K₁ ≤ K₂) (F : Z → Set X)
    (zbar : Z) : conicUpperFrechetSubdiff K₁ F zbar ⊆ conicUpperFrechetSubdiff K₂ F zbar := by
  intro T hT
  rw [mem_conicUpperFrechetSubdiff_iff_ball] at hT ⊢
  intro ε hε
  obtain ⟨δ, hδ, hball⟩ := hT ε hε
  refine ⟨δ, hδ, fun z hz ↦ ?_⟩
  have h1 := Set.add_subset_add_right (t := (K₂ : Set X)) (hball z hz)
  rwa [add_right_comm _ _ (K₂ : Set X), ← epigraphMap_mono_cone_eq hK,
    add_right_comm (epigraphMap K₁ F z), ← epigraphMap_mono_cone_eq hK] at h1

/-- Adding a constant set `A` cannot shrink `conicUpperFrechetSubdiff`. -/
theorem conicUpperFrechetSubdiff_subset_add_const (K : ProperCone ℝ X) (F : Z → Set X) (A : Set X)
    (zbar : Z) :
    conicUpperFrechetSubdiff K F zbar ⊆ conicUpperFrechetSubdiff K (fun z ↦ F z + A) zbar := by
  intro T hT
  rw [mem_conicUpperFrechetSubdiff_iff] at hT ⊢
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hT
    (fun _ ↦ bot_le) (fun z ↦ ENNReal.div_le_div_right ?_ _)
  rw [epigraphMap_add_const, epigraphMap_add_const, add_right_comm _ A]
  exact Metric.setExcess_add_le _ _ _

/-- Shifting `F` by a singleton `{a}` leaves `conicUpperFrechetSubdiff` unchanged. -/
theorem conicUpperFrechetSubdiff_add_singleton (K : ProperCone ℝ X) (F : Z → Set X) (a : X)
    (zbar : Z) :
    conicUpperFrechetSubdiff K (fun z ↦ F z + {a}) zbar = conicUpperFrechetSubdiff K F zbar := by
  ext T
  simp only [mem_conicUpperFrechetSubdiff_iff, epigraphMap_add_const]
  refine tendsto_congr fun z ↦ ?_
  rw [add_right_comm, Metric.setExcess_add_right]

end ConicSubdiff

/-! ### Scalar and Fréchet-differentiability correspondences -/

section EpigraphPositive

/-- For a real-valued function `f : Z → ℝ` and `ProperCone.positive ℝ ℝ`, `epigraphMap` reduces
to the upward ray `Set.Ici (f z)`. -/
theorem epigraphMap_singleton_positive {Z : Type*} (f : Z → ℝ) (z : Z) :
    epigraphMap (ProperCone.positive ℝ ℝ) (fun w ↦ {f w}) z = Set.Ici (f z) := by
  ext y
  rw [mem_epigraphMap_iff]
  constructor
  · rintro ⟨a, ha, k, hk, rfl⟩
    rw [Set.mem_singleton_iff] at ha
    rw [ProperCone.mem_positive] at hk
    exact Set.mem_Ici.mpr (by linarith)
  · intro hy
    exact ⟨f z, rfl, y - f z, ProperCone.mem_positive.mpr (sub_nonneg.mpr (Set.mem_Ici.mp hy)),
      add_sub_cancel _ _⟩

/-- For an interval-valued map `z ↦ Set.Icc (f z) (g z)` with `f z ≤ g z`, `epigraphMap` with
respect to `ProperCone.positive ℝ ℝ` collapses to `Set.Ici (f z)`. -/
theorem epigraphMap_Icc_positive {Z : Type*} {f g : Z → ℝ} {z : Z} (hfg : f z ≤ g z) :
    epigraphMap (ProperCone.positive ℝ ℝ) (fun w ↦ Set.Icc (f w) (g w)) z = Set.Ici (f z) := by
  ext y
  rw [mem_epigraphMap_iff]
  constructor
  · rintro ⟨a, ha, k, hk, rfl⟩
    rw [ProperCone.mem_positive] at hk
    exact Set.mem_Ici.mpr (by linarith [ha.1])
  · intro hy
    have hfy : f z ≤ y := Set.mem_Ici.mp hy
    rcases le_or_gt y (g z) with hy_le | hy_gt
    · exact ⟨y, ⟨hfy, hy_le⟩, 0, ProperCone.mem_positive.mpr le_rfl, add_zero y⟩
    · exact ⟨g z, ⟨hfg, le_rfl⟩, y - g z, ProperCone.mem_positive.mpr (sub_nonneg.mpr hy_gt.le),
        add_sub_cancel _ _⟩

end EpigraphPositive

section ScalarCorrespondence

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

private lemma Ici_add_singleton (a b : ℝ) : Set.Ici a + {b} = Set.Ici (a + b) := by
  ext y
  simp only [Set.add_singleton, Set.mem_image, Set.mem_Ici]
  exact ⟨fun ⟨x, hx, hxy⟩ ↦ by linarith, fun hy ↦ ⟨y - b, by linarith, sub_add_cancel _ _⟩⟩

private lemma mem_Ici_add_smul_closedBall_iff {a r y : ℝ} (hr : 0 ≤ r) :
    y ∈ Set.Ici a + r • Metric.closedBall (0 : ℝ) 1 ↔ a - r ≤ y := by
  rw [Set.mem_add]
  constructor
  · rintro ⟨b, hb, w, hw, rfl⟩
    rw [_root_.smul_unitClosedBall_of_nonneg hr, _root_.mem_closedBall_zero_iff,
      Real.norm_eq_abs, abs_le] at hw
    linarith [Set.mem_Ici.mp hb]
  · intro hy
    rcases le_or_gt a y with hay | hya
    · refine ⟨y, hay, 0, ?_, add_zero y⟩
      rwa [_root_.smul_unitClosedBall_of_nonneg hr, _root_.mem_closedBall_zero_iff, norm_zero]
    · refine ⟨a, le_rfl, y - a, ?_, add_sub_cancel a y⟩
      rw [_root_.smul_unitClosedBall_of_nonneg hr, _root_.mem_closedBall_zero_iff,
        Real.norm_eq_abs, abs_le]
      exact ⟨by linarith, by linarith⟩

/-- For a real-valued function `f : Z → ℝ`, the conic Fréchet subdifferential of `fun z ↦ {f z}`
with respect to `ProperCone.positive ℝ ℝ` coincides with `VariationalAnalysis.frechetSubdiff`. -/
theorem mem_conicFrechetSubdiff_singleton_positive_iff {f : Z → ℝ} {zbar : Z}
    {T : Z →L[ℝ] ℝ} :
    T ∈ conicFrechetSubdiff (ProperCone.positive ℝ ℝ) (fun z ↦ {f z}) zbar ↔
      T ∈ VariationalAnalysis.frechetSubdiff (fun z ↦ (f z : EReal)) zbar := by
  rw [mem_conicFrechetSubdiff_iff_ball, VariationalAnalysis.mem_frechetSubdiff_coe_iff]
  refine forall₂_congr fun ε hε ↦ ?_
  rw [Metric.nhds_basis_ball.eventually_iff]
  refine exists_congr fun δ ↦ and_congr_right fun _ ↦ forall₂_congr fun z _ ↦ ?_
  rw [epigraphMap_singleton_positive, epigraphMap_singleton_positive, Ici_add_singleton]
  exact ⟨fun h ↦ (mem_Ici_add_smul_closedBall_iff (mul_nonneg hε.le (norm_nonneg _))).mp
      (h (Set.mem_Ici.mpr le_rfl)),
    fun h y hy ↦ (mem_Ici_add_smul_closedBall_iff (mul_nonneg hε.le (norm_nonneg _))).mpr
      (h.trans (Set.mem_Ici.mp hy))⟩

/-- For a real-valued function `f : Z → ℝ`, `T` belongs to the conic upper Fréchet subdifferential
of `fun z ↦ {f z}` with respect to `ProperCone.positive ℝ ℝ` iff `-T` belongs to
`VariationalAnalysis.frechetSubdiff` of `-f`. -/
theorem mem_conicUpperFrechetSubdiff_singleton_positive_iff {f : Z → ℝ} {zbar : Z}
    {T : Z →L[ℝ] ℝ} :
    T ∈ conicUpperFrechetSubdiff (ProperCone.positive ℝ ℝ) (fun z ↦ {f z}) zbar ↔
      -T ∈ VariationalAnalysis.frechetSubdiff (fun z ↦ ((-f z : ℝ) : EReal)) zbar := by
  rw [mem_conicUpperFrechetSubdiff_iff_ball, VariationalAnalysis.mem_frechetSubdiff_coe_iff]
  refine forall₂_congr fun ε hε ↦ ?_
  rw [Metric.nhds_basis_ball.eventually_iff]
  refine exists_congr fun δ ↦ and_congr_right fun _ ↦ forall₂_congr fun z _ ↦ ?_
  rw [epigraphMap_singleton_positive, epigraphMap_singleton_positive, Ici_add_singleton]
  constructor
  · intro h
    have hmem := (mem_Ici_add_smul_closedBall_iff (mul_nonneg hε.le (norm_nonneg _))).mp
      (h (Set.mem_Ici.mpr le_rfl))
    change -f zbar + -(T (z - zbar)) - ε * ‖z - zbar‖ ≤ -f z; linarith
  · intro h y hy
    change -f zbar + -(T (z - zbar)) - ε * ‖z - zbar‖ ≤ -f z at h
    rw [mem_Ici_add_smul_closedBall_iff (mul_nonneg hε.le (norm_nonneg _))]
    linarith [Set.mem_Ici.mp hy]

/-- A real-valued function `f : Z → ℝ` has Fréchet derivative `T` at `zbar` if and only if `T`
belongs to both the conic Fréchet lower and upper subdifferentials of `fun z ↦ {f z}` relative
to `ProperCone.positive ℝ ℝ`. -/
theorem hasFDerivAt_iff_mem_conicFrechetSubdiff_and_upper {f : Z → ℝ} {zbar : Z}
    {T : Z →L[ℝ] ℝ} :
    HasFDerivAt f T zbar ↔
      T ∈ conicFrechetSubdiff (ProperCone.positive ℝ ℝ) (fun z ↦ {f z}) zbar ∧
        T ∈ conicUpperFrechetSubdiff (ProperCone.positive ℝ ℝ) (fun z ↦ {f z}) zbar := by
  rw [mem_conicFrechetSubdiff_singleton_positive_iff,
    mem_conicUpperFrechetSubdiff_singleton_positive_iff,
    VariationalAnalysis.mem_frechetSubdiff_coe_iff,
    VariationalAnalysis.mem_frechetSubdiff_coe_iff,
    hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  constructor
  · intro h
    refine ⟨fun ε hε ↦ ?_, fun ε hε ↦ ?_⟩ <;>
    · filter_upwards [h hε] with z hz
      rw [Real.norm_eq_abs, abs_le] at hz
      try (change -f zbar + -(T (z - zbar)) - ε * ‖z - zbar‖ ≤ -f z)
      linarith [hz.1, hz.2]
  · rintro ⟨h1, h2⟩ ε hε
    filter_upwards [h1 ε hε, h2 ε hε] with z hz1 hz2
    change -f zbar + -(T (z - zbar)) - ε * ‖z - zbar‖ ≤ -f z at hz2
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith, by linarith⟩

/-- Whenever `∀ z, f z ≤ g z`, the conic Fréchet subdifferential of the interval map
`z ↦ Set.Icc (f z) (g z)` agrees with that of `z ↦ {f z}`. -/
theorem conicFrechetSubdiff_Icc_positive {f g : Z → ℝ} (hfg : ∀ z, f z ≤ g z) (zbar : Z) :
    conicFrechetSubdiff (ProperCone.positive ℝ ℝ) (fun z ↦ Set.Icc (f z) (g z)) zbar =
      conicFrechetSubdiff (ProperCone.positive ℝ ℝ) (fun z ↦ {f z}) zbar := by
  have hepi : epigraphMap (ProperCone.positive ℝ ℝ) (fun z ↦ Set.Icc (f z) (g z)) =
      epigraphMap (ProperCone.positive ℝ ℝ) (fun z ↦ {f z}) := by
    ext z y; rw [epigraphMap_Icc_positive (hfg z), epigraphMap_singleton_positive]
  ext T; simp only [mem_conicFrechetSubdiff_iff, hepi]

/-- Whenever `∀ z, f z ≤ g z`, the conic upper Fréchet subdifferential of the interval map
`z ↦ Set.Icc (f z) (g z)` agrees with that of `z ↦ {f z}`. -/
theorem conicUpperFrechetSubdiff_Icc_positive {f g : Z → ℝ} (hfg : ∀ z, f z ≤ g z) (zbar : Z) :
    conicUpperFrechetSubdiff (ProperCone.positive ℝ ℝ) (fun z ↦ Set.Icc (f z) (g z)) zbar =
      conicUpperFrechetSubdiff (ProperCone.positive ℝ ℝ) (fun z ↦ {f z}) zbar := by
  have hepi : epigraphMap (ProperCone.positive ℝ ℝ) (fun z ↦ Set.Icc (f z) (g z)) =
      epigraphMap (ProperCone.positive ℝ ℝ) (fun z ↦ {f z}) := by
    ext z y; rw [epigraphMap_Icc_positive (hfg z), epigraphMap_singleton_positive]
  ext T; simp only [mem_conicUpperFrechetSubdiff_iff, hepi]

end ScalarCorrespondence

/-! ### K-Lipschitz continuity -/

section KLipschitz

variable {Z X : Type*} [SeminormedAddCommGroup Z] [SeminormedAddCommGroup X] [NormedSpace ℝ X]

/-- A set-valued map `F : Z → Set X` is `K`-Lipschitz around `zbar` with constant `l > 0` and
direction `e ∈ Metric.sphere (0 : X) 1 ∩ (K : Set X)` if there is a neighborhood `U ∈ 𝓝 zbar`
such that `F z'' + {(l * ‖z'' - z'‖) • e} ⊆ F z' + (K : Set X)` for all `z', z'' ∈ U`. -/
def IsKLipschitzAt (K : ProperCone ℝ X) (F : Z → Set X) (zbar : Z) (l : ℝ) (e : X) : Prop :=
  0 < l ∧ e ∈ Metric.sphere (0 : X) 1 ∩ (K : Set X) ∧
    ∃ U ∈ 𝓝 zbar, ∀ z' ∈ U, ∀ z'' ∈ U, F z'' + {(l * ‖z'' - z'‖) • e} ⊆ F z' + (K : Set X)

/-- Definitional formula for `SetValuedMap.IsKLipschitzAt`. -/
lemma isKLipschitzAt_def (K : ProperCone ℝ X) (F : Z → Set X) (zbar : Z) (l : ℝ) (e : X) :
    IsKLipschitzAt K F zbar l e = (0 < l ∧ e ∈ Metric.sphere (0 : X) 1 ∩ (K : Set X) ∧
      ∃ U ∈ 𝓝 zbar, ∀ z' ∈ U, ∀ z'' ∈ U,
        F z'' + {(l * ‖z'' - z'‖) • e} ⊆ F z' + (K : Set X)) := rfl

/-- Characterization of `SetValuedMap.IsKLipschitzAt`. -/
@[simp, grind =] lemma isKLipschitzAt_iff {K : ProperCone ℝ X} {F : Z → Set X} {zbar : Z}
    {l : ℝ} {e : X} : IsKLipschitzAt K F zbar l e ↔
      0 < l ∧ e ∈ Metric.sphere (0 : X) 1 ∩ (K : Set X) ∧ ∃ U ∈ 𝓝 zbar, ∀ z' ∈ U, ∀ z'' ∈ U,
        F z'' + {(l * ‖z'' - z'‖) • e} ⊆ F z' + (K : Set X) := Iff.rfl

/-- Epigraphical reformulation of `SetValuedMap.IsKLipschitzAt` on a witness neighborhood. -/
theorem IsKLipschitzAt.epigraphMap_subset {K : ProperCone ℝ X} {F : Z → Set X} {zbar : Z}
    {l : ℝ} {e : X} (h : IsKLipschitzAt K F zbar l e) :
    ∃ U ∈ 𝓝 zbar, ∀ z' ∈ U, ∀ z'' ∈ U,
      epigraphMap K F z'' + {(l * ‖z'' - z'‖) • e} ⊆ epigraphMap K F z' := by
  obtain ⟨_, _, U, hU, hsub⟩ := h
  refine ⟨U, hU, fun z' hz' z'' hz'' ↦ ?_⟩
  have h1 := Set.add_subset_add_right (t := (K : Set X)) (hsub z' hz' z'' hz'')
  rwa [add_right_comm (F z''), ← epigraphMap_apply K F z'', ← epigraphMap_apply K F z',
    epigraphMap_add_cone] at h1

/-- Monotonicity of `SetValuedMap.IsKLipschitzAt` in the Lipschitz constant `l`. -/
theorem IsKLipschitzAt.mono {K : ProperCone ℝ X} {F : Z → Set X} {zbar : Z} {l₁ l₂ : ℝ} {e : X}
    (h : IsKLipschitzAt K F zbar l₁ e) (hl : l₁ ≤ l₂) : IsKLipschitzAt K F zbar l₂ e := by
  obtain ⟨hl₁, he, U, hU, hsub⟩ := h
  refine ⟨hl₁.trans_le hl, he, U, hU, fun z' hz' z'' hz'' x hx ↦ ?_⟩
  obtain ⟨y, hy, _, rfl, rfl⟩ := Set.mem_add.mp hx
  have hmul : (l₂ * ‖z'' - z'‖) • e = (l₁ * ‖z'' - z'‖) • e + ((l₂ - l₁) * ‖z'' - z'‖) • e := by
    rw [← add_smul]; congr 1; ring
  obtain ⟨y', hy', k, hk, hsum⟩ := Set.mem_add.mp (hsub z' hz' z'' hz'' (Set.add_mem_add hy rfl))
  have hk' : ((l₂ - l₁) * ‖z'' - z'‖) • e ∈ K :=
    K.smul_mem he.2 (mul_nonneg (sub_nonneg.mpr hl) (norm_nonneg _))
  refine ⟨y', hy', k + ((l₂ - l₁) * ‖z'' - z'‖) • e, K.add_mem hk hk', ?_⟩
  calc
    y' + (k + ((l₂ - l₁) * ‖z'' - z'‖) • e)
      = (y' + k) + ((l₂ - l₁) * ‖z'' - z'‖) • e := (add_assoc _ _ _).symm
    _ = y + (l₂ * ‖z'' - z'‖) • e := by rw [hsum, add_assoc, ← hmul]

/-- On a singleton real function `fun z ↦ {f z}`, `IsKLipschitzAt` with `ProperCone.positive ℝ ℝ`
and direction `e = 1` is equivalent to local Lipschitz continuity of `f` around `zbar`. -/
theorem isKLipschitzAt_singleton_positive_iff {f : Z → ℝ} {zbar : Z} {l : ℝ} :
    IsKLipschitzAt (ProperCone.positive ℝ ℝ) (fun z ↦ {f z}) zbar l 1 ↔
      0 < l ∧ ∃ U ∈ 𝓝 zbar, ∀ z' ∈ U, ∀ z'' ∈ U, |f z' - f z''| ≤ l * ‖z' - z''‖ := by
  have he : (1 : ℝ) ∈ Metric.sphere (0 : ℝ) 1 ∩ (ProperCone.positive ℝ ℝ : Set ℝ) :=
    ⟨by simp, ProperCone.mem_positive.mpr zero_le_one⟩
  rw [isKLipschitzAt_iff]; refine and_congr_right fun _ ↦ ?_; rw [and_iff_right he]
  refine exists_congr fun U ↦ and_congr_right fun _ ↦ ⟨fun h z' hz' z'' hz'' ↦ ?_,
    fun h z' hz' z'' hz'' x hx ↦ ?_⟩
  · obtain ⟨_, rfl, k₁, hk₁, heq₁⟩ := Set.mem_add.mp (h z' hz' z'' hz'' (Set.add_mem_add rfl rfl))
    obtain ⟨_, rfl, k₂, hk₂, heq₂⟩ := Set.mem_add.mp (h z'' hz'' z' hz' (Set.add_mem_add rfl rfl))
    rw [SetLike.mem_coe, ProperCone.mem_positive] at hk₁ hk₂
    simp only [smul_eq_mul, mul_one] at heq₁ heq₂
    rw [norm_sub_rev z'' z'] at heq₁
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · obtain ⟨_, rfl, _, rfl, rfl⟩ := Set.mem_add.mp hx
    have hle := abs_le.mp (h z' hz' z'' hz'')
    rw [norm_sub_rev] at hle
    refine ⟨f z', rfl, f z'' + (l * ‖z'' - z'‖) • 1 - f z', ProperCone.mem_positive.mpr ?_,
      add_sub_cancel _ _⟩
    simp only [smul_eq_mul, mul_one]; linarith [hle.1]

end KLipschitz

/-! ### Concrete scalar and interval witnesses on `ℝ` -/

section Witnesses

private lemma hasFDerivAt_sq_zero : HasFDerivAt (fun z : ℝ ↦ z ^ 2) (0 : ℝ →L[ℝ] ℝ) 0 := by
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hc] with z hz
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hz
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, zero_apply,
    Real.norm_eq_abs, abs_pow]
  nlinarith [abs_nonneg z]

/-- The quadratic interval map `z ↦ Set.Icc (z ^ 2) (z ^ 2 + 1)` has `0` in its conic Fréchet
lower subdifferential at `0` relative to `ProperCone.positive ℝ ℝ`. -/
theorem zero_mem_conicFrechetSubdiff_Icc_sq :
    (0 : ℝ →L[ℝ] ℝ) ∈ conicFrechetSubdiff (ProperCone.positive ℝ ℝ)
      (fun z : ℝ ↦ Set.Icc (z ^ 2) (z ^ 2 + 1)) 0 := by
  rw [conicFrechetSubdiff_Icc_positive (fun z ↦ by linarith)]
  exact (hasFDerivAt_iff_mem_conicFrechetSubdiff_and_upper.mp hasFDerivAt_sq_zero).1

/-- The quadratic interval map `z ↦ Set.Icc (z ^ 2) (z ^ 2 + 1)` has `0` in its conic Fréchet
upper subdifferential at `0` relative to `ProperCone.positive ℝ ℝ`. -/
theorem zero_mem_conicUpperFrechetSubdiff_Icc_sq :
    (0 : ℝ →L[ℝ] ℝ) ∈ conicUpperFrechetSubdiff (ProperCone.positive ℝ ℝ)
      (fun z : ℝ ↦ Set.Icc (z ^ 2) (z ^ 2 + 1)) 0 := by
  rw [conicUpperFrechetSubdiff_Icc_positive (fun z ↦ by linarith)]
  exact (hasFDerivAt_iff_mem_conicFrechetSubdiff_and_upper.mp hasFDerivAt_sq_zero).2

/-- The absolute-value interval map `z ↦ Set.Icc |z| (|z| + 1)` has `0` in its conic Fréchet lower
subdifferential at `0` relative to `ProperCone.positive ℝ ℝ`. -/
theorem zero_mem_conicFrechetSubdiff_Icc_abs :
    (0 : ℝ →L[ℝ] ℝ) ∈
      conicFrechetSubdiff (ProperCone.positive ℝ ℝ) (fun z : ℝ ↦ Set.Icc |z| (|z| + 1)) 0 := by
  rw [conicFrechetSubdiff_Icc_positive (fun z ↦ by linarith),
    mem_conicFrechetSubdiff_singleton_positive_iff, VariationalAnalysis.mem_frechetSubdiff_coe_iff]
  intro ε hε
  refine Eventually.of_forall fun z ↦ ?_
  simp only [abs_zero, sub_zero, zero_apply, add_zero, zero_sub]
  exact (neg_nonpos.mpr (mul_nonneg hε.le (norm_nonneg _))).trans (abs_nonneg z)

/-- The absolute-value interval map `z ↦ Set.Icc |z| (|z| + 1)` has empty conic Fréchet upper
subdifferential at `0` relative to `ProperCone.positive ℝ ℝ`. -/
theorem conicUpperFrechetSubdiff_Icc_abs_eq_empty :
    conicUpperFrechetSubdiff (ProperCone.positive ℝ ℝ)
      (fun z : ℝ ↦ Set.Icc |z| (|z| + 1)) 0 = ∅ := by
  rw [conicUpperFrechetSubdiff_Icc_positive (fun z ↦ by linarith)]
  refine Set.eq_empty_of_forall_notMem fun T hT ↦ ?_
  rw [mem_conicUpperFrechetSubdiff_singleton_positive_iff,
    VariationalAnalysis.mem_frechetSubdiff_coe_iff] at hT
  obtain ⟨δ, hδ, hball⟩ := Metric.nhds_basis_ball.eventually_iff.mp (hT (1 / 2) (by norm_num))
  let t : ℝ := δ / 2
  have ht_pos : 0 < t := half_pos hδ
  have ht1 : t ∈ Metric.ball (0 : ℝ) δ := by
    simpa [Metric.mem_ball, Real.dist_eq, t, abs_of_pos hδ] using half_lt_self hδ
  have h1 := hball ht1
  have h2 := hball (x := -t) (by simpa [Metric.mem_ball] using ht1)
  simp only [abs_zero, sub_zero, neg_zero, zero_add, neg_apply, neg_neg, abs_neg,
    Real.norm_eq_abs, abs_of_pos ht_pos, T.map_neg] at h1 h2
  linarith

/-- The absolute-value interval map `z ↦ Set.Icc |z| (|z| + 1)` is `ProperCone.positive ℝ ℝ`-
Lipschitz around `0` with constant `l = 1` and direction `e = 1`. -/
theorem isKLipschitzAt_Icc_abs :
    IsKLipschitzAt (ProperCone.positive ℝ ℝ) (fun z : ℝ ↦ Set.Icc |z| (|z| + 1)) 0 1 1 := by
  refine ⟨zero_lt_one, ⟨by simp, ProperCone.mem_positive.mpr zero_le_one⟩,
    Set.univ, Filter.univ_mem, fun z' _ z'' _ x hx ↦ ?_⟩
  obtain ⟨y, hy, _, rfl, rfl⟩ := Set.mem_add.mp hx
  simp only [smul_eq_mul, one_mul, mul_one, Real.norm_eq_abs]
  have hle : |z'| ≤ y + |z'' - z'| := by
    have htri := abs_sub_le z' z'' 0
    simp only [sub_zero] at htri; linarith [hy.1, abs_sub_comm z' z'']
  refine ⟨|z'|, ⟨le_rfl, by linarith⟩, y + |z'' - z'| - |z'|,
    ProperCone.mem_positive.mpr (sub_nonneg.mpr hle), add_sub_cancel _ _⟩

end Witnesses

end SetValuedMap
