/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.Convex.FenchelRockafellar
public import PaperLib.Optimization.FirstOrder.BregmanIteration
public import Mathlib.Order.SaddlePoint

import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Affine.AsymptoticCone

/-!
# Slater Strong Duality, Perturbation Value Subgradients, and Convex Sublevel Compactness

This module develops geometric Lagrange multiplier theory under `TauCeti.HasSlaterCondition`,
primal perturbation sensitivity subgradients in real inner product spaces, and Rockafellar sublevel
compactness for convex programs with bounded minimizer sets, extending
`TauCeti.ineqFeasibleSet`, `TauCeti.HasSlaterCondition`, `TauCeti.ineqLagrangian`, and
`TauCeti.IsLagrangianSaddleOn` from `PaperLib.Optimization.Convex.FenchelRockafellar` under
standard Lean axioms:

1. **Geometric Lagrange multipliers, weak duality, and saddle points**:
   `Optimization.IsGeomLagrangeMultiplier`, weak duality
   (`Optimization.ineqLagrangian_le_of_mem_ineqFeasibleSet`,
   `Optimization.le_of_isGeomLagrangeMultiplier_of_mem`,
   `Optimization.le_of_isGeomLagrangeMultiplier_of_isGLB`), complementary-slackness equivalence
   with `TauCeti.IsLagrangianSaddleOn`, and equivalence with Mathlib's `IsSaddlePointOn` over
   `C × {c : ι → ℝ | ∀ m, 0 ≤ c m}` (Boyd & Vandenberghe, *Convex Optimization*, §5.2.3, §5.4.2).
2. **Strong duality under Slater's condition without topological assumptions on `E`**:
   `Optimization.exists_isGeomLagrangeMultiplier_of_slater` proves Bertsekas, *Nonlinear
   Programming*, Proposition 3.5.1 on an arbitrary real vector space `E` without requiring
   attainment of the primal infimum, by applying geometric Hahn–Banach separation
   (`geometric_hahn_banach_point_open`) to the open strict epigraph-image subset of `ℝ × (ι → ℝ)`.
3. **Perturbation value convexity and sensitivity subgradients**:
   `Optimization.perturbedIneqVal`, `Optimization.convexOn_perturbedIneqVal`,
   `Optimization.perturbedIneqVal_ge_add_sum`, and
   `Optimization.mem_hilbertSubdiff_comp_affine_perturbedIneqVal` establish convexity of the
   primal perturbation function and express Hilbert-space subgradients of affine compositions
   `y ↦ p*(⟨w ·, y⟩ + r)` via geometric Lagrange multipliers (Boyd & Vandenberghe, *Convex
   Optimization*, §5.6.2).
4. **Sublevel compactness and minimizing-trajectory convergence**:
   `Optimization.isCompact_sublevel_of_isBounded_minimizers`,
   `Optimization.tendsto_infDist_minimizers_of_tendsto_obj`, and
   `Optimization.tendsto_unique_minimizer_of_tendsto_obj` prove compactness of all sublevel sets
   `{x ∈ D | f x ≤ α}` on closed convex finite-dimensional domains whenever the minimizer set is
   nonempty and bounded (Rockafellar, *Convex Analysis*, Theorem 8.4 and Corollary 8.7.1),
   deducing asymptotic convergence to the minimizer set along objective-minimizing families.
5. **Hypothesis-sharpness counterexamples**:
   a multiplier nonexistence counterexample derived from `TauCeti.slater_counterexample_real`,
   and an unbounded-minimizer counterexample with noncompact sublevel sets.

## Main declarations

- **Geometric multipliers, weak duality & saddle points**:
  `Optimization.IsGeomLagrangeMultiplier`, `Optimization.ineqLagrangian_le_of_mem_ineqFeasibleSet`,
  `Optimization.le_of_isGeomLagrangeMultiplier_of_mem`,
  `Optimization.le_of_isGeomLagrangeMultiplier_of_isGLB`,
  `Optimization.isMinOn_and_isGeomLagrangeMultiplier_iff_isLagrangianSaddleOn`,
  `Optimization.isMinOn_and_isGeomLagrangeMultiplier_iff`,
  `Optimization.isSaddlePointOn_ineqLagrangian_iff_isLagrangianSaddleOn`,
  `Optimization.isSaddlePointOn_ineqLagrangian_iff`,
  `Optimization.isMinOn_and_isGeomLagrangeMultiplier_iff_isSaddlePointOn`.
- **Slater strong duality**: `Optimization.exists_isGeomLagrangeMultiplier_of_slater`,
  `Optimization.exists_isGeomLagrangeMultiplier_of_slater_bddBelow`,
  `Optimization.exists_isGeomLagrangeMultiplier_of_slater_isMinOn`.
- **Perturbation value & sensitivity subgradients**: `Optimization.perturbedIneqVal`,
  `Optimization.perturbedIneqVal_zero`, `Optimization.convexOn_perturbedIneqVal`,
  `Optimization.bddBelow_perturbed_of_isGeomLagrangeMultiplier`,
  `Optimization.perturbedIneqVal_ge_add_sum`,
  `Optimization.mem_hilbertSubdiff_comp_affine_perturbedIneqVal`,
  `Optimization.exists_mem_hilbertSubdiff_comp_affine_perturbedIneqVal_of_slater`.
- **Sublevel compactness & convergence**:
  `Optimization.isCompact_sublevel_of_isBounded_minimizers`,
  `Optimization.tendsto_infDist_minimizers_of_tendsto_obj`,
  `Optimization.tendsto_unique_minimizer_of_tendsto_obj`.
- **Counterexamples**: `Optimization.not_exists_isGeomLagrangeMultiplier_sq_real`,
  `Optimization.not_isCompact_sublevel_unbounded_minimizers_real`.

## References

* Xiao Tan, Changxin Liu, Karl H. Johansson, Dimos V. Dimarogonas, *A continuous-time
  violation-free multi-agent optimization algorithm and its applications to safe distributed
  control*, arXiv:2404.07571 (2024) (source licensed under CC BY 4.0).
-/

public section

open Set Filter
open scoped BigOperators InnerProductSpace Topology

namespace Optimization

/-! ### 1. Geometric Lagrange multipliers, weak duality, and saddle points -/

section Lagrangian

variable {E ι : Type*} [Fintype ι]

/-- Geometric Lagrange multiplier vector at primal threshold `pStar` (Bertsekas, *Nonlinear
Programming*, §3.5): `c` is componentwise nonnegative and `TauCeti.ineqLagrangian f g x c ≥ pStar`
for all `x ∈ C`. -/
def IsGeomLagrangeMultiplier (C : Set E) (f : E → ℝ) (g : ι → E → ℝ)
    (pStar : ℝ) (c : ι → ℝ) : Prop :=
  (∀ m, 0 ≤ c m) ∧ ∀ x ∈ C, pStar ≤ TauCeti.ineqLagrangian f g x c

theorem isGeomLagrangeMultiplier_def (C : Set E) (f : E → ℝ) (g : ι → E → ℝ)
    (pStar : ℝ) (c : ι → ℝ) :
    IsGeomLagrangeMultiplier C f g pStar c =
      ((∀ m, 0 ≤ c m) ∧ ∀ x ∈ C, pStar ≤ TauCeti.ineqLagrangian f g x c) := by rfl

theorem isGeomLagrangeMultiplier_iff {C : Set E} {f : E → ℝ} {g : ι → E → ℝ}
    {pStar : ℝ} {c : ι → ℝ} :
    IsGeomLagrangeMultiplier C f g pStar c ↔
      (∀ m, 0 ≤ c m) ∧ ∀ x ∈ C, pStar ≤ TauCeti.ineqLagrangian f g x c := by rfl

/-- For any feasible point `x ∈ TauCeti.ineqFeasibleSet C g` and nonnegative multiplier `c`, the
Lagrangian underestimates the primal objective: `TauCeti.ineqLagrangian f g x c ≤ f x`. -/
theorem ineqLagrangian_le_of_mem_ineqFeasibleSet {C : Set E} {f : E → ℝ} {g : ι → E → ℝ}
    {x : E} {c : ι → ℝ} (hx : x ∈ TauCeti.ineqFeasibleSet C g) (hc : ∀ m, 0 ≤ c m) :
    TauCeti.ineqLagrangian f g x c ≤ f x := by
  rw [TauCeti.mem_ineqFeasibleSet_iff] at hx
  rw [TauCeti.ineqLagrangian_def, add_le_iff_nonpos_right]
  exact Finset.sum_nonpos fun m _ ↦ mul_nonpos_of_nonneg_of_nonpos (hc m) (hx.2 m)

/-- Weak duality at a feasible point: if `c` is a geometric Lagrange multiplier at level `dStar`
and `x ∈ TauCeti.ineqFeasibleSet C g`, then `dStar ≤ f x`. -/
theorem le_of_isGeomLagrangeMultiplier_of_mem {C : Set E} {f : E → ℝ} {g : ι → E → ℝ}
    {dStar : ℝ} {c : ι → ℝ} {x : E}
    (hmult : IsGeomLagrangeMultiplier C f g dStar c) (hx : x ∈ TauCeti.ineqFeasibleSet C g) :
    dStar ≤ f x :=
  (hmult.2 x (TauCeti.mem_ineqFeasibleSet_iff.mp hx).1).trans
    (ineqLagrangian_le_of_mem_ineqFeasibleSet hx hmult.1)

/-- Weak duality against the greatest lower bound `pStar` of the feasible objective values. -/
theorem le_of_isGeomLagrangeMultiplier_of_isGLB {C : Set E} {f : E → ℝ} {g : ι → E → ℝ}
    {dStar pStar : ℝ} {c : ι → ℝ}
    (hmult : IsGeomLagrangeMultiplier C f g dStar c)
    (hglb : IsGLB (f '' TauCeti.ineqFeasibleSet C g) pStar) :
    dStar ≤ pStar := by
  refine hglb.2 ?_
  rintro _ ⟨x, hx, rfl⟩
  exact le_of_isGeomLagrangeMultiplier_of_mem hmult hx

/-- At a feasible point `xStar ∈ TauCeti.ineqFeasibleSet C g`, primal optimality together with
geometric Lagrange multiplier optimality at level `f xStar` is equivalent to
`TauCeti.IsLagrangianSaddleOn C f g xStar c`. -/
theorem isMinOn_and_isGeomLagrangeMultiplier_iff_isLagrangianSaddleOn
    {C : Set E} {f : E → ℝ} {g : ι → E → ℝ}
    {xStar : E} {c : ι → ℝ} (hxStar : xStar ∈ TauCeti.ineqFeasibleSet C g) :
    (IsMinOn f (TauCeti.ineqFeasibleSet C g) xStar ∧ IsGeomLagrangeMultiplier C f g (f xStar) c) ↔
      TauCeti.IsLagrangianSaddleOn C f g xStar c := by
  rw [TauCeti.isLagrangianSaddleOn_iff_feasible_compl]
  constructor
  · rintro ⟨_, hc_nonneg, hc_low⟩
    have hxStar' := TauCeti.mem_ineqFeasibleSet_iff.mp hxStar
    have hsum_nonneg : 0 ≤ ∑ m, c m * g m xStar := by
      have h0 := hc_low xStar hxStar'.1
      rw [TauCeti.ineqLagrangian_def] at h0
      linarith
    have hterm_nonpos : ∀ m ∈ (Finset.univ : Finset ι), c m * g m xStar ≤ 0 :=
      fun m _ ↦ mul_nonpos_of_nonneg_of_nonpos (hc_nonneg m) (hxStar'.2 m)
    have hsum_zero : ∑ m, c m * g m xStar = 0 :=
      le_antisymm (Finset.sum_nonpos hterm_nonpos) hsum_nonneg
    have hcs : ∀ m, c m * g m xStar = 0 := fun m ↦
      (Finset.sum_eq_zero_iff_of_nonpos hterm_nonpos).mp hsum_zero m (Finset.mem_univ m)
    refine ⟨hxStar, hc_nonneg, hcs, fun x hxC ↦ ?_⟩
    rw [TauCeti.ineqLagrangian_def, hsum_zero, add_zero]
    exact hc_low x hxC
  · rintro ⟨_, hc_nonneg, hcs, hminL⟩
    have hL_eq : TauCeti.ineqLagrangian f g xStar c = f xStar := by
      rw [TauCeti.ineqLagrangian_def, Finset.sum_eq_zero fun m _ ↦ hcs m, add_zero]
    have hmult : IsGeomLagrangeMultiplier C f g (f xStar) c :=
      ⟨hc_nonneg, fun x hxC ↦ hL_eq ▸ hminL x hxC⟩
    exact ⟨fun _ hx ↦ le_of_isGeomLagrangeMultiplier_of_mem hmult hx, hmult⟩

/-- Primal optimality and geometric Lagrange multiplier optimality at a feasible point `xStar` are
jointly equivalent to dual nonnegativity, complementary slackness `c m * g m xStar = 0`, and
minimization of `x ↦ TauCeti.ineqLagrangian f g x c` over `C`. -/
theorem isMinOn_and_isGeomLagrangeMultiplier_iff {C : Set E} {f : E → ℝ} {g : ι → E → ℝ}
    {xStar : E} {c : ι → ℝ} (hxStar : xStar ∈ TauCeti.ineqFeasibleSet C g) :
    (IsMinOn f (TauCeti.ineqFeasibleSet C g) xStar ∧ IsGeomLagrangeMultiplier C f g (f xStar) c) ↔
      (∀ m, 0 ≤ c m) ∧ (∀ m, c m * g m xStar = 0) ∧
        ∀ x ∈ C, TauCeti.ineqLagrangian f g xStar c ≤ TauCeti.ineqLagrangian f g x c := by
  rw [isMinOn_and_isGeomLagrangeMultiplier_iff_isLagrangianSaddleOn hxStar,
    TauCeti.isLagrangianSaddleOn_iff_feasible_compl]
  exact ⟨fun ⟨_, hc, hcs, hmin⟩ ↦ ⟨hc, hcs, hmin⟩,
    fun ⟨hc, hcs, hmin⟩ ↦ ⟨hxStar, hc, hcs, hmin⟩⟩

/-- For `xStar ∈ C` and `c ≥ 0`, Mathlib's `IsSaddlePointOn` for `TauCeti.ineqLagrangian f g` on
`C × {c' : ι → ℝ | ∀ m, 0 ≤ c' m}` is equivalent to `TauCeti.IsLagrangianSaddleOn C f g xStar c`.
-/
theorem isSaddlePointOn_ineqLagrangian_iff_isLagrangianSaddleOn
    {C : Set E} {f : E → ℝ} {g : ι → E → ℝ}
    {xStar : E} {c : ι → ℝ} (hxStarC : xStar ∈ C) (hc : ∀ m, 0 ≤ c m) :
    IsSaddlePointOn C {c' : ι → ℝ | ∀ m, 0 ≤ c' m} (TauCeti.ineqLagrangian f g) xStar c ↔
      TauCeti.IsLagrangianSaddleOn C f g xStar c := by
  rw [TauCeti.isLagrangianSaddleOn_iff]
  exact ⟨fun hsad ↦ ⟨hxStarC, hc, fun c' hc' ↦ hsad xStar hxStarC c' hc',
      fun x hxC ↦ hsad x hxC c hc⟩,
    fun hsad x hxC c' hc' ↦ (hsad.2.2.1 c' hc').trans (hsad.2.2.2 x hxC)⟩

/-- Saddle-point characterization: for `xStar ∈ C` and `c ≥ 0`, `(xStar, c)` is a saddle point of
`TauCeti.ineqLagrangian f g` on `C × {c' : ι → ℝ | ∀ m, 0 ≤ c' m}` if and only if `xStar` is
primal feasible, minimizes `f` on `TauCeti.ineqFeasibleSet C g`, and `c` is a geometric Lagrange
multiplier at level `f xStar`. -/
theorem isSaddlePointOn_ineqLagrangian_iff {C : Set E} {f : E → ℝ} {g : ι → E → ℝ}
    {xStar : E} {c : ι → ℝ} (hxStarC : xStar ∈ C) (hc : ∀ m, 0 ≤ c m) :
    IsSaddlePointOn C {c' : ι → ℝ | ∀ m, 0 ≤ c' m} (TauCeti.ineqLagrangian f g) xStar c ↔
      xStar ∈ TauCeti.ineqFeasibleSet C g ∧ IsMinOn f (TauCeti.ineqFeasibleSet C g) xStar ∧
        IsGeomLagrangeMultiplier C f g (f xStar) c := by
  rw [isSaddlePointOn_ineqLagrangian_iff_isLagrangianSaddleOn hxStarC hc]
  constructor
  · intro hsad
    have hxfeas : xStar ∈ TauCeti.ineqFeasibleSet C g :=
      (TauCeti.isLagrangianSaddleOn_iff_feasible_compl.mp hsad).1
    exact ⟨hxfeas, (isMinOn_and_isGeomLagrangeMultiplier_iff_isLagrangianSaddleOn hxfeas).mpr hsad⟩
  · rintro ⟨hxfeas, hmin, hmult⟩
    exact (isMinOn_and_isGeomLagrangeMultiplier_iff_isLagrangianSaddleOn hxfeas).mp ⟨hmin, hmult⟩

/-- At a feasible point `xStar`, primal optimality together with geometric Lagrange multiplier
optimality is equivalent to nonnegativity of `c` and `IsSaddlePointOn` for
`TauCeti.ineqLagrangian f g` on `C × {c' : ι → ℝ | ∀ m, 0 ≤ c' m}`. -/
theorem isMinOn_and_isGeomLagrangeMultiplier_iff_isSaddlePointOn
    {C : Set E} {f : E → ℝ} {g : ι → E → ℝ} {xStar : E} {c : ι → ℝ}
    (hxStar : xStar ∈ TauCeti.ineqFeasibleSet C g) :
    (IsMinOn f (TauCeti.ineqFeasibleSet C g) xStar ∧ IsGeomLagrangeMultiplier C f g (f xStar) c) ↔
      (∀ m, 0 ≤ c m) ∧
        IsSaddlePointOn C {c' : ι → ℝ | ∀ m, 0 ≤ c' m} (TauCeti.ineqLagrangian f g) xStar c := by
  have hxStarC : xStar ∈ C := (TauCeti.mem_ineqFeasibleSet_iff.mp hxStar).1
  constructor
  · rintro ⟨hmin, hmult⟩
    exact ⟨hmult.1,
      (isSaddlePointOn_ineqLagrangian_iff hxStarC hmult.1).mpr ⟨hxStar, hmin, hmult⟩⟩
  · rintro ⟨hc, hsad⟩
    have h := (isSaddlePointOn_ineqLagrangian_iff hxStarC hc).mp hsad
    exact ⟨h.2.1, h.2.2⟩

end Lagrangian

/-! ### 2. Bertsekas Proposition 3.5.1: Strong duality under Slater's condition -/

section SlaterStrongDuality

variable {E ι : Type*} [AddCommGroup E] [Module ℝ E] [Fintype ι]

/-- **Slater strong duality** (Bertsekas, *Nonlinear Programming*, Proposition 3.5.1): let `E` be
any real vector space (with no topology assumed on `E`), let `C ⊆ E` be convex, let `f` and each
`g m` (`m : ι`, `Fintype ι`) be convex on `C`, and assume `TauCeti.HasSlaterCondition C g`. If
`pStar` is the greatest lower bound of `f` over `TauCeti.ineqFeasibleSet C g`, then there exists
a geometric Lagrange multiplier `c : ι → ℝ` at level `pStar`. -/
theorem exists_isGeomLagrangeMultiplier_of_slater
    {C : Set E} {f : E → ℝ} {g : ι → E → ℝ}
    (hC : Convex ℝ C) (hf : ConvexOn ℝ C f) (hg : ∀ m, ConvexOn ℝ C (g m))
    (hslater : TauCeti.HasSlaterCondition C g) {pStar : ℝ}
    (hglb : IsGLB (f '' TauCeti.ineqFeasibleSet C g) pStar) :
    ∃ c : ι → ℝ, IsGeomLagrangeMultiplier C f g pStar c := by
  classical
  let U : Set (ℝ × (ι → ℝ)) :=
    {p | ∃ x ∈ C, f x - pStar < p.1 ∧ ∀ m, g m x < p.2 m}
  have hU_conv : Convex ℝ U := by
    rintro ⟨w₁, z₁⟩ ⟨x₁, hx₁, hfw₁, hgz₁⟩ ⟨w₂, z₂⟩ ⟨x₂, hx₂, hfw₂, hgz₂⟩ a b ha hb hab
    refine ⟨a • x₁ + b • x₂, hC hx₁ hx₂ ha hb hab, ?_, fun m ↦ ?_⟩
    · have hf_comb := hf.2 hx₁ hx₂ ha hb hab
      have habp : a * pStar + b * pStar = pStar := by rw [← add_mul, hab, one_mul]
      simp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul] at hf_comb hfw₁ hfw₂ ⊢
      rcases lt_or_eq_of_le ha with ha_pos | rfl
      · have h1 : a * (f x₁ - pStar) < a * w₁ := mul_lt_mul_of_pos_left hfw₁ ha_pos
        have h2 : b * (f x₂ - pStar) ≤ b * w₂ := mul_le_mul_of_nonneg_left hfw₂.le hb
        linarith
      · have hb1 : b = 1 := by linarith
        subst hb1
        simpa using hfw₂
    · have hg_comb := (hg m).2 hx₁ hx₂ ha hb hab
      simp only [Prod.smul_snd, Prod.snd_add, Pi.smul_apply, Pi.add_apply,
        smul_eq_mul] at hg_comb hgz₁ hgz₂ ⊢
      rcases lt_or_eq_of_le ha with ha_pos | rfl
      · have h1 : a * g m x₁ < a * z₁ m := mul_lt_mul_of_pos_left (hgz₁ m) ha_pos
        have h2 : b * g m x₂ ≤ b * z₂ m := mul_le_mul_of_nonneg_left (hgz₂ m).le hb
        linarith
      · have hb1 : b = 1 := by linarith
        subst hb1
        simpa using hgz₂ m
  have hU_open : IsOpen U := by
    have hU_eq : U = ⋃ x : E, ⋃ (_ : x ∈ C),
        {p : ℝ × (ι → ℝ) | f x - pStar < p.1} ∩
          ⋂ m : ι, {p : ℝ × (ι → ℝ) | g m x < p.2 m} := by
      ext p
      simp only [U, mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_iInter]
      exact ⟨fun ⟨x, hxC, h1, h2⟩ ↦ ⟨x, hxC, h1, h2⟩,
        fun ⟨x, hxC, h1, h2⟩ ↦ ⟨x, hxC, h1, h2⟩⟩
    rw [hU_eq]
    refine isOpen_iUnion fun x ↦ isOpen_iUnion fun _ ↦ IsOpen.inter ?_ ?_
    · exact isOpen_lt continuous_const continuous_fst
    · exact isOpen_iInter_of_finite fun m ↦
        isOpen_lt continuous_const ((continuous_apply m).comp continuous_snd)
  have h0_notMem : (0 : ℝ × (ι → ℝ)) ∉ U := by
    rintro ⟨x, hxC, hfx, hgx⟩
    have hx_feas : x ∈ TauCeti.ineqFeasibleSet C g :=
      TauCeti.mem_ineqFeasibleSet_iff.mpr ⟨hxC, fun m ↦ (hgx m).le⟩
    have hp_le : pStar ≤ f x := hglb.1 ⟨x, hx_feas, rfl⟩
    simp only [Prod.fst_zero] at hfx
    linarith
  obtain ⟨ℓ, hℓ⟩ := geometric_hahn_banach_point_open hU_conv hU_open h0_notMem
  have hℓ_pos : ∀ p ∈ U, 0 < ℓ p := by
    intro p hp
    simpa using hℓ p hp
  let μ₀ : ℝ := ℓ (1, 0)
  let μ : ι → ℝ := fun m ↦ ℓ (0, Pi.single m 1)
  have hℓ_decomp : ∀ (w : ℝ) (z : ι → ℝ), ℓ (w, z) = μ₀ * w + ∑ m, μ m * z m := by
    intro w z
    have hz_eq : z = ∑ m : ι, z m • (Pi.single m (1 : ℝ) : ι → ℝ) := by
      ext m
      rw [Finset.sum_apply, Finset.sum_eq_single m]
      · simp
      · intro b _ hb
        simp [Pi.single_eq_of_ne hb.symm]
      · intro hm
        exact False.elim (hm (Finset.mem_univ m))
    have hp_eq : ((w, z) : ℝ × (ι → ℝ)) =
        w • ((1 : ℝ), (0 : ι → ℝ)) + LinearMap.inr ℝ ℝ (ι → ℝ) z := by
      ext <;> simp
    calc ℓ (w, z)
        = ℓ (w • ((1 : ℝ), (0 : ι → ℝ)) +
            LinearMap.inr ℝ ℝ (ι → ℝ) (∑ m : ι, z m • (Pi.single m (1 : ℝ) : ι → ℝ))) := by
          conv_lhs => rw [hp_eq, hz_eq]
      _ = w * μ₀ + ∑ m : ι, z m * μ m := by
          rw [map_sum, map_add, map_smul, map_sum]
          simp only [map_smul, LinearMap.inr_apply, smul_eq_mul, μ₀, μ]
      _ = μ₀ * w + ∑ m : ι, μ m * z m := by
          rw [mul_comm w]
          congr 1
          exact Finset.sum_congr rfl fun m _ ↦ mul_comm _ _
  obtain ⟨xBar, hxBarC, hxBarg⟩ := TauCeti.hasSlaterCondition_iff.mp hslater
  let w₀ : ℝ := max 1 (f xBar - pStar + 1)
  have hw₀_pos : 0 < w₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hw₀_mem : (w₀, (0 : ι → ℝ)) ∈ U := by
    refine ⟨xBar, hxBarC, ?_, fun m ↦ ?_⟩
    · have hlt : f xBar - pStar < f xBar - pStar + 1 := lt_add_one _
      exact hlt.trans_le (le_max_right _ _)
    · simpa using hxBarg m
  have hμ₀_pos : 0 < μ₀ := by
    have h0 := hℓ_pos (w₀, 0) hw₀_mem
    rw [hℓ_decomp] at h0
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero] at h0
    exact pos_of_mul_pos_left h0 hw₀_pos.le
  have hμ_nonneg : ∀ m, 0 ≤ μ m := by
    intro m₀
    by_contra! hm₀
    let t : ℝ := (μ₀ * w₀ + 1) / (-μ m₀)
    have ht_pos : 0 < t := div_pos (by positivity) (neg_pos.mpr hm₀)
    have hmem : (w₀, (Pi.single m₀ t : ι → ℝ)) ∈ U := by
      refine ⟨xBar, hxBarC, ?_, fun m ↦ ?_⟩
      · exact (lt_add_one (f xBar - pStar)).trans_le (le_max_right _ _)
      · by_cases hm : m = m₀
        · subst hm; simp [(hxBarg m).trans ht_pos]
        · simp [Pi.single_eq_of_ne hm, hxBarg m]
    have hpos := hℓ_pos _ hmem
    rw [hℓ_decomp] at hpos
    have hsum_single : ∑ m, μ m * (Pi.single m₀ t : ι → ℝ) m = μ m₀ * t := by
      rw [Finset.sum_eq_single m₀]
      · simp
      · intro m _ hm; simp [Pi.single_eq_of_ne hm]
      · intro hm₀_abs; exact False.elim (hm₀_abs (Finset.mem_univ m₀))
    rw [hsum_single] at hpos
    have hcalc : μ m₀ * t = -(μ₀ * w₀ + 1) := by
      dsimp [t]
      calc μ m₀ * ((μ₀ * w₀ + 1) / -μ m₀)
          = -(μ m₀ / μ m₀ * (μ₀ * w₀ + 1)) := by ring
        _ = -(1 * (μ₀ * w₀ + 1)) := by rw [div_self (ne_of_lt hm₀)]
        _ = -(μ₀ * w₀ + 1) := by ring
    linarith
  have hsep_C : ∀ x ∈ C, 0 ≤ μ₀ * (f x - pStar) + ∑ m, μ m * g m x := by
    intro x hxC
    by_contra! hneg
    set S : ℝ := μ₀ * (f x - pStar) + ∑ m, μ m * g m x
    let K : ℝ := μ₀ + ∑ m, μ m
    have hsum_μ : 0 ≤ ∑ m, μ m := Finset.sum_nonneg fun m _ ↦ hμ_nonneg m
    have hK_pos : 0 < K := by linarith
    let ε : ℝ := (-S) / (2 * K)
    have hε_pos : 0 < ε := div_pos (neg_pos.mpr hneg) (by positivity)
    have hmem : (f x - pStar + ε, fun m ↦ g m x + ε) ∈ U :=
      ⟨x, hxC, lt_add_of_pos_right _ hε_pos, fun m ↦ lt_add_of_pos_right _ hε_pos⟩
    have hpos := hℓ_pos _ hmem
    rw [hℓ_decomp] at hpos
    have hexpand : μ₀ * (f x - pStar + ε) + ∑ m, μ m * (g m x + ε) = S + ε * K := by
      have hsum_add : ∑ m, μ m * (g m x + ε) = (∑ m, μ m * g m x) + ε * ∑ m, μ m := by
        simp_rw [mul_add, Finset.sum_add_distrib, mul_comm (μ _) ε, ← Finset.mul_sum]
      rw [mul_add, hsum_add]
      dsimp [S, K]
      ring
    rw [hexpand] at hpos
    have hεK : ε * K = (-S) / 2 := by
      have hK_ne : K ≠ 0 := ne_of_gt hK_pos
      dsimp [ε]
      field_simp [hK_ne]
    linarith
  refine ⟨fun m ↦ μ m / μ₀, fun m ↦ div_nonneg (hμ_nonneg m) hμ₀_pos.le, fun x hxC ↦ ?_⟩
  rw [TauCeti.ineqLagrangian_def]
  have hx0 := hsep_C x hxC
  have hμ₀_ne : μ₀ ≠ 0 := ne_of_gt hμ₀_pos
  have hdiv : 0 ≤ (μ₀ * (f x - pStar) + ∑ m, μ m * g m x) / μ₀ :=
    div_nonneg hx0 hμ₀_pos.le
  have hrew : (μ₀ * (f x - pStar) + ∑ m, μ m * g m x) / μ₀ =
      (f x + ∑ m, (μ m / μ₀) * g m x) - pStar := by
    rw [add_div, mul_div_cancel_left₀ _ hμ₀_ne, Finset.sum_div]
    have hsum_eq : ∑ m, μ m * g m x / μ₀ = ∑ m, μ m / μ₀ * g m x :=
      Finset.sum_congr rfl fun m _ ↦ by ring
    rw [hsum_eq]
    ring
  linarith

/-- Convenient form of Slater strong duality when `f` is bounded below on
`TauCeti.ineqFeasibleSet C g`, yielding a geometric Lagrange multiplier at level
`sInf (f '' TauCeti.ineqFeasibleSet C g)`. -/
theorem exists_isGeomLagrangeMultiplier_of_slater_bddBelow
    {C : Set E} {f : E → ℝ} {g : ι → E → ℝ}
    (hC : Convex ℝ C) (hf : ConvexOn ℝ C f) (hg : ∀ m, ConvexOn ℝ C (g m))
    (hslater : TauCeti.HasSlaterCondition C g)
    (hbdd : BddBelow (f '' TauCeti.ineqFeasibleSet C g)) :
    ∃ c : ι → ℝ,
      IsGeomLagrangeMultiplier C f g (sInf (f '' TauCeti.ineqFeasibleSet C g)) c :=
  exists_isGeomLagrangeMultiplier_of_slater hC hf hg hslater
    (isGLB_csInf (hslater.nonempty_ineqFeasibleSet.image f) hbdd)

/-- Slater strong duality at an attained primal minimizer `xStar ∈ TauCeti.ineqFeasibleSet C g`.
-/
theorem exists_isGeomLagrangeMultiplier_of_slater_isMinOn
    {C : Set E} {f : E → ℝ} {g : ι → E → ℝ} {xStar : E}
    (hC : Convex ℝ C) (hf : ConvexOn ℝ C f) (hg : ∀ m, ConvexOn ℝ C (g m))
    (hslater : TauCeti.HasSlaterCondition C g) (hxStar : xStar ∈ TauCeti.ineqFeasibleSet C g)
    (hmin : IsMinOn f (TauCeti.ineqFeasibleSet C g) xStar) :
    ∃ c : ι → ℝ, IsGeomLagrangeMultiplier C f g (f xStar) c := by
  refine exists_isGeomLagrangeMultiplier_of_slater hC hf hg hslater ⟨?_, ?_⟩
  · rintro _ ⟨x, _, rfl⟩
    exact hmin ‹_›
  · intro b hb
    exact hb ⟨xStar, hxStar, rfl⟩

end SlaterStrongDuality

/-! ### 3. Perturbation optimal-value convexity and sensitivity subgradients -/

section PerturbationSensitivity

/-- The optimal-value (primal perturbation) function
`p*(u) = sInf (f '' {x ∈ C | ∀ m, g m x + u m ≤ 0})` associated with right-hand-side perturbations
`g m x + u m ≤ 0`. -/
noncomputable def perturbedIneqVal {E ι : Type*} (C : Set E) (f : E → ℝ) (g : ι → E → ℝ)
    (u : ι → ℝ) : ℝ :=
  sInf (f '' TauCeti.ineqFeasibleSet C (fun m x ↦ g m x + u m))

theorem perturbedIneqVal_def {E ι : Type*} (C : Set E) (f : E → ℝ) (g : ι → E → ℝ)
    (u : ι → ℝ) :
    perturbedIneqVal C f g u =
      sInf (f '' TauCeti.ineqFeasibleSet C (fun m x ↦ g m x + u m)) := by rfl

@[simp, grind =]
theorem perturbedIneqVal_zero {E ι : Type*} (C : Set E) (f : E → ℝ) (g : ι → E → ℝ) :
    perturbedIneqVal C f g 0 = sInf (f '' TauCeti.ineqFeasibleSet C g) := by
  simp [perturbedIneqVal_def]

/-- Convexity of the primal perturbation optimal-value function `perturbedIneqVal C f g` over any
convex set `U` of perturbations on which the perturbed problem is feasible and bounded below
(Boyd & Vandenberghe, *Convex Optimization*, §5.6.1). -/
theorem convexOn_perturbedIneqVal {E ι : Type*} [AddCommMonoid E] [Module ℝ E]
    {C : Set E} {f : E → ℝ} {g : ι → E → ℝ} {U : Set (ι → ℝ)}
    (hC : Convex ℝ C) (hf : ConvexOn ℝ C f) (hg : ∀ m, ConvexOn ℝ C (g m))
    (hU : Convex ℝ U)
    (hne : ∀ u ∈ U, (TauCeti.ineqFeasibleSet C (fun m x ↦ g m x + u m)).Nonempty)
    (hbdd : ∀ u ∈ U, BddBelow (f '' TauCeti.ineqFeasibleSet C (fun m x ↦ g m x + u m))) :
    ConvexOn ℝ U (perturbedIneqVal C f g) := by
  refine ⟨hU, fun u₁ hu₁ u₂ hu₂ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hu_mem : a • u₁ + b • u₂ ∈ U := hU hu₁ hu₂ ha hb hab
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  obtain ⟨_, ⟨x₁, hx₁, rfl⟩, hx₁_lt⟩ := exists_lt_of_csInf_lt
    ((hne u₁ hu₁).image f) (lt_add_of_pos_right (perturbedIneqVal C f g u₁) hε)
  obtain ⟨_, ⟨x₂, hx₂, rfl⟩, hx₂_lt⟩ := exists_lt_of_csInf_lt
    ((hne u₂ hu₂).image f) (lt_add_of_pos_right (perturbedIneqVal C f g u₂) hε)
  rw [TauCeti.mem_ineqFeasibleSet_iff] at hx₁ hx₂
  have hx_feas : a • x₁ + b • x₂ ∈
      TauCeti.ineqFeasibleSet C (fun m x ↦ g m x + (a • u₁ + b • u₂) m) := by
    rw [TauCeti.mem_ineqFeasibleSet_iff]
    refine ⟨hC hx₁.1 hx₂.1 ha hb hab, fun m ↦ ?_⟩
    have hgm := (hg m).2 hx₁.1 hx₂.1 ha hb hab
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hgm ⊢
    have h1 : a * (g m x₁ + u₁ m) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ha (hx₁.2 m)
    have h2 : b * (g m x₂ + u₂ m) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hb (hx₂.2 m)
    linarith
  have hval_le : perturbedIneqVal C f g (a • u₁ + b • u₂) ≤ f (a • x₁ + b • x₂) :=
    csInf_le (hbdd _ hu_mem) ⟨a • x₁ + b • x₂, hx_feas, rfl⟩
  have hf_comb := hf.2 hx₁.1 hx₂.1 ha hb hab
  have habε : a * ε + b * ε = ε := by rw [← add_mul, hab, one_mul]
  simp only [smul_eq_mul] at hf_comb
  rcases lt_or_eq_of_le ha with ha_pos | rfl
  · have h1 : a * f x₁ < a * (perturbedIneqVal C f g u₁ + ε) :=
      mul_lt_mul_of_pos_left hx₁_lt ha_pos
    have h2 : b * f x₂ ≤ b * (perturbedIneqVal C f g u₂ + ε) :=
      mul_le_mul_of_nonneg_left hx₂_lt.le hb
    linarith
  · have hb1 : b = 1 := by linarith
    subst hb1
    simp only [zero_smul, one_smul, zero_mul, one_mul, zero_add] at hval_le ⊢
    linarith

/-- Any geometric Lagrange multiplier `c` at `u` automatically bounds the perturbed objective from
below at every perturbation `u'`. -/
theorem bddBelow_perturbed_of_isGeomLagrangeMultiplier {E ι : Type*} [Fintype ι]
    {C : Set E} {f : E → ℝ} {g : ι → E → ℝ} {u : ι → ℝ} {dStar : ℝ} {c : ι → ℝ}
    (hmult : IsGeomLagrangeMultiplier C f (fun m x ↦ g m x + u m) dStar c) (u' : ι → ℝ) :
    BddBelow (f '' TauCeti.ineqFeasibleSet C (fun m x ↦ g m x + u' m)) := by
  refine ⟨dStar + ∑ m, c m * (u' m - u m), ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  rw [TauCeti.mem_ineqFeasibleSet_iff] at hx
  have h0 := hmult.2 x hx.1
  rw [TauCeti.ineqLagrangian_def] at h0
  have hnonpos : ∑ m, c m * (g m x + u' m) ≤ 0 :=
    Finset.sum_nonpos fun m _ ↦ mul_nonpos_of_nonneg_of_nonpos (hmult.1 m) (hx.2 m)
  have hident : ∑ m, c m * (g m x + u m) =
      ∑ m, c m * (g m x + u' m) - ∑ m, c m * (u' m - u m) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ by ring
  linarith

/-- Global sensitivity inequality (Boyd & Vandenberghe, *Convex Optimization*, §5.6.2): if `c` is
a geometric Lagrange multiplier for the perturbed problem at `u` with threshold
`perturbedIneqVal C f g u`, and the perturbed problem at `u'` is feasible, then
`perturbedIneqVal C f g u + ∑ m, c m * (u' m - u m) ≤ perturbedIneqVal C f g u'`. -/
theorem perturbedIneqVal_ge_add_sum {E ι : Type*} [Fintype ι]
    {C : Set E} {f : E → ℝ} {g : ι → E → ℝ} {u u' c : ι → ℝ}
    (hmult : IsGeomLagrangeMultiplier C f (fun m x ↦ g m x + u m)
      (perturbedIneqVal C f g u) c)
    (hne : (TauCeti.ineqFeasibleSet C (fun m x ↦ g m x + u' m)).Nonempty) :
    perturbedIneqVal C f g u + ∑ m, c m * (u' m - u m) ≤ perturbedIneqVal C f g u' := by
  refine le_csInf (hne.image f) ?_
  rintro _ ⟨x, hx, rfl⟩
  rw [TauCeti.mem_ineqFeasibleSet_iff] at hx
  have h0 := hmult.2 x hx.1
  rw [TauCeti.ineqLagrangian_def] at h0
  have hnonpos : ∑ m, c m * (g m x + u' m) ≤ 0 :=
    Finset.sum_nonpos fun m _ ↦ mul_nonpos_of_nonneg_of_nonpos (hmult.1 m) (hx.2 m)
  have hident : ∑ m, c m * (g m x + u m) =
      ∑ m, c m * (g m x + u' m) - ∑ m, c m * (u' m - u m) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ by ring
  linarith

/-- Hilbert-space sensitivity subgradient rule: for an inner product space `H`, directions
`w : ι → H`, offsets `r : ι → ℝ`, and anchor `y₀ : H`, if `c` is a geometric Lagrange multiplier
for the problem at `u₀ m = ⟪w m, y₀⟫_ℝ + r m` at level `perturbedIneqVal C f g u₀` and the
perturbed problem is feasible for every `y : H`, then `∑ m, c m • w m` lies in `hilbertSubdiff`
of `y ↦ perturbedIneqVal C f g (fun m ↦ ⟪w m, y⟫_ℝ + r m)` at `y₀`. -/
theorem mem_hilbertSubdiff_comp_affine_perturbedIneqVal
    {E H ι : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H] [Fintype ι]
    {C : Set E} {f : E → ℝ} {g : ι → E → ℝ}
    {w : ι → H} {r : ι → ℝ} {y₀ : H} {c : ι → ℝ}
    (hmult : IsGeomLagrangeMultiplier C f (fun m x ↦ g m x + (⟪w m, y₀⟫_ℝ + r m))
      (perturbedIneqVal C f g (fun m ↦ ⟪w m, y₀⟫_ℝ + r m)) c)
    (hne : ∀ y : H,
      (TauCeti.ineqFeasibleSet C (fun m x ↦ g m x + (⟪w m, y⟫_ℝ + r m))).Nonempty) :
    ∑ m, c m • w m ∈
      hilbertSubdiff (fun y ↦ perturbedIneqVal C f g (fun m ↦ ⟪w m, y⟫_ℝ + r m)) y₀ := by
  rw [mem_hilbertSubdiff_iff]
  intro y
  have hineq := perturbedIneqVal_ge_add_sum hmult (hne y)
  have hinner : ⟪∑ m, c m • w m, y - y₀⟫_ℝ =
      ∑ m, c m * ((⟪w m, y⟫_ℝ + r m) - (⟪w m, y₀⟫_ℝ + r m)) := by
    rw [sum_inner]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [real_inner_smul_left, inner_sub_right]
    ring
  rwa [hinner]

/-- Combining Slater strong duality at `y₀` with the sensitivity subgradient rule yields a
geometric Lagrange multiplier `c` whose weighted combination `∑ m, c m • w m` belongs to
`hilbertSubdiff` of `y ↦ perturbedIneqVal C f g (fun m ↦ ⟪w m, y⟫_ℝ + r m)` at `y₀`. -/
theorem exists_mem_hilbertSubdiff_comp_affine_perturbedIneqVal_of_slater
    {E H ι : Type*} [AddCommGroup E] [Module ℝ E]
    [SeminormedAddCommGroup H] [InnerProductSpace ℝ H] [Fintype ι]
    {C : Set E} {f : E → ℝ} {g : ι → E → ℝ}
    (hC : Convex ℝ C) (hf : ConvexOn ℝ C f) (hg : ∀ m, ConvexOn ℝ C (g m))
    {w : ι → H} {r : ι → ℝ} {y₀ : H}
    (hslater : TauCeti.HasSlaterCondition C (fun m x ↦ g m x + (⟪w m, y₀⟫_ℝ + r m)))
    (hbdd₀ : BddBelow (f '' TauCeti.ineqFeasibleSet C (fun m x ↦ g m x + (⟪w m, y₀⟫_ℝ + r m))))
    (hne : ∀ y : H,
      (TauCeti.ineqFeasibleSet C (fun m x ↦ g m x + (⟪w m, y⟫_ℝ + r m))).Nonempty) :
    ∃ c : ι → ℝ,
      IsGeomLagrangeMultiplier C f (fun m x ↦ g m x + (⟪w m, y₀⟫_ℝ + r m))
        (perturbedIneqVal C f g (fun m ↦ ⟪w m, y₀⟫_ℝ + r m)) c ∧
      ∑ m, c m • w m ∈
        hilbertSubdiff (fun y ↦ perturbedIneqVal C f g (fun m ↦ ⟪w m, y⟫_ℝ + r m)) y₀ := by
  have hg_shift : ∀ m, ConvexOn ℝ C (fun x ↦ g m x + (⟪w m, y₀⟫_ℝ + r m)) :=
    fun m ↦ (hg m).add_const _
  obtain ⟨c, hc⟩ :=
    exists_isGeomLagrangeMultiplier_of_slater_bddBelow hC hf hg_shift hslater hbdd₀
  exact ⟨c, hc, mem_hilbertSubdiff_comp_affine_perturbedIneqVal hc hne⟩

end PerturbationSensitivity

/-! ### 4. Rockafellar sublevel compactness for bounded minimizer sets -/

section SublevelCompactness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Rockafellar sublevel compactness** (Rockafellar, *Convex Analysis*, Theorem 8.4 and
Corollary 8.7.1): on a closed convex subset `D` of a finite-dimensional real normed space `E`, if
`f : E → ℝ` is continuous and convex on `D` and its minimizer set `{x ∈ D | IsMinOn f D x}` is
nonempty and bounded, then every sublevel set `{x ∈ D | f x ≤ α}` is compact. -/
theorem isCompact_sublevel_of_isBounded_minimizers
    {D : Set E} (hD_closed : IsClosed D) (hD_conv : Convex ℝ D)
    {f : E → ℝ} (hf_cont : ContinuousOn f D) (hf_conv : ConvexOn ℝ D f)
    (hM_ne : {x ∈ D | IsMinOn f D x}.Nonempty)
    (hM_bdd : Bornology.IsBounded {x ∈ D | IsMinOn f D x}) (α : ℝ) :
    IsCompact {x ∈ D | f x ≤ α} := by
  let S : Set E := {x ∈ D | f x ≤ α}
  have hS_closed : IsClosed S := by
    have hS_eq : S = D ∩ f ⁻¹' Iic α := rfl
    rw [hS_eq]
    exact hf_cont.preimage_isClosed_of_isClosed hD_closed isClosed_Iic
  have hS_conv : Convex ℝ S := by
    intro x hx y hy a b ha hb hab
    refine ⟨hD_conv hx.1 hy.1 ha hb hab, ?_⟩
    have hf_ineq := hf_conv.2 hx.1 hy.1 ha hb hab
    have habα : a * α + b * α = α := by rw [← add_mul, hab, one_mul]
    simp only [smul_eq_mul] at hf_ineq
    have haα : a * f x ≤ a * α := mul_le_mul_of_nonneg_left hx.2 ha
    have hbα : b * f y ≤ b * α := mul_le_mul_of_nonneg_left hy.2 hb
    linarith
  have hS_bdd : Bornology.IsBounded S := by
    rw [isBounded_iff_asymptoticCone_subset_singleton, subset_singleton_iff]
    intro v hv
    rcases S.eq_empty_or_nonempty with hS_emp | ⟨x₁, hx₁⟩
    · rw [hS_emp, asymptoticCone_empty] at hv
      exact False.elim hv
    rcases hM_ne with ⟨x₀, hx₀D, hx₀_min⟩
    have hSD : S ⊆ D := fun _ h ↦ h.1
    have hv_ray_M : ∀ t : ℝ, 0 ≤ t → t • v + x₀ ∈ {x ∈ D | IsMinOn f D x} := by
      intro t ht
      have hvD : v ∈ asymptoticCone ℝ D := asymptoticCone_mono hSD hv
      have htx₀_D : t • v + x₀ ∈ D := by
        simpa [vadd_eq_add] using
          hD_conv.smul_vadd_mem_of_isClosed_of_mem_asymptoticCone hD_closed ht hvD hx₀D
      refine ⟨htx₀_D, fun y hyD ↦ ?_⟩
      suffices hle : f (t • v + x₀) ≤ f x₀ from hle.trans (hx₀_min hyD)
      let lam : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 2)
      let z : ℕ → E := fun n ↦ (1 - lam n) • x₀ + t • v + lam n • x₁
      have hlam_pos : ∀ n : ℕ, 0 < lam n := fun n ↦ by dsimp [lam]; positivity
      have hlam_lt_one : ∀ n : ℕ, lam n < 1 := by
        intro n
        dsimp [lam]
        rw [div_lt_one (by positivity)]
        linarith
      have hz_mem_and_le : ∀ n : ℕ,
          z n ∈ D ∧ f (z n) ≤ (1 - lam n) * f x₀ + lam n * α := by
        intro n
        let c : ℝ := t * ((n : ℝ) + 2)
        have hc_nonneg : 0 ≤ c := by dsimp [c]; positivity
        have hc_mem_S : c • v + x₁ ∈ S := by
          simpa [vadd_eq_add] using
            hS_conv.smul_vadd_mem_of_isClosed_of_mem_asymptoticCone hS_closed hc_nonneg hv hx₁
        have hz_eq : z n = (1 - lam n) • x₀ + lam n • (c • v + x₁) := by
          have hmul : lam n * c = t := by
            dsimp [lam, c]
            have hne : ((n : ℝ) + 2) ≠ 0 := by positivity
            field_simp [hne]
          dsimp [z]
          rw [smul_add, smul_smul, hmul]
          abel
        have h1 : 0 ≤ 1 - lam n := sub_nonneg.mpr (hlam_lt_one n).le
        have h2 : 0 ≤ lam n := (hlam_pos n).le
        have h12 : (1 - lam n) + lam n = 1 := sub_add_cancel 1 (lam n)
        rw [hz_eq]
        refine ⟨hD_conv hx₀D hc_mem_S.1 h1 h2 h12, ?_⟩
        have hconv_n := hf_conv.2 hx₀D hc_mem_S.1 h1 h2 h12
        simp only [smul_eq_mul] at hconv_n
        have hbound_n : lam n * f (c • v + x₁) ≤ lam n * α :=
          mul_le_mul_of_nonneg_left hc_mem_S.2 h2
        linarith
      have hlam_tendsto : Tendsto lam atTop (𝓝 0) := by
        have h_atTop : Tendsto (fun n : ℕ ↦ (n : ℝ) + 2) atTop atTop :=
          tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
        simp_rw [lam, one_div]
        exact tendsto_inv_atTop_zero.comp h_atTop
      have hz_tendsto : Tendsto z atTop (𝓝 (t • v + x₀)) := by
        have h0 : Tendsto (fun n : ℕ ↦ (1 - lam n) • x₀ + t • v + lam n • x₁) atTop
            (𝓝 (((1 : ℝ) - 0) • x₀ + t • v + (0 : ℝ) • x₁)) :=
          (((tendsto_const_nhds.sub hlam_tendsto).smul_const x₀).add
            tendsto_const_nhds).add (hlam_tendsto.smul_const x₁)
        have htarget : ((1 : ℝ) - 0) • x₀ + t • v + (0 : ℝ) • x₁ = t • v + x₀ := by
          simp [add_comm]
        rwa [htarget] at h0
      have hfz_tendsto : Tendsto (fun n ↦ f (z n)) atTop (𝓝 (f (t • v + x₀))) :=
        (hf_cont (t • v + x₀) htx₀_D).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within z hz_tendsto
            (Eventually.of_forall fun n ↦ (hz_mem_and_le n).1))
      have hrhs_tendsto : Tendsto (fun n ↦ (1 - lam n) * f x₀ + lam n * α) atTop
          (𝓝 (f x₀)) := by
        have h0 : Tendsto (fun n ↦ (1 - lam n) * f x₀ + lam n * α) atTop
            (𝓝 ((1 - 0) * f x₀ + 0 * α)) :=
          ((tendsto_const_nhds.sub hlam_tendsto).mul tendsto_const_nhds).add
            (hlam_tendsto.mul tendsto_const_nhds)
        simpa using h0
      exact le_of_tendsto_of_tendsto hfz_tendsto hrhs_tendsto
        (Eventually.of_forall fun n ↦ (hz_mem_and_le n).2)
    by_contra hv_ne
    obtain ⟨R, hR⟩ := hM_bdd.exists_norm_le
    have hv_norm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
    let c : ℝ := (|R| + ‖x₀‖ + 1) / ‖v‖
    have hc_nonneg : 0 ≤ c := div_nonneg (by positivity) hv_norm_pos.le
    have hc_norm_le : ‖c • v + x₀‖ ≤ R := hR _ (hv_ray_M c hc_nonneg)
    have hc_norm_eq : ‖c • v‖ = |R| + ‖x₀‖ + 1 := by
      rw [norm_smul, Real.norm_of_nonneg hc_nonneg]
      dsimp [c]
      exact div_mul_cancel₀ _ (ne_of_gt hv_norm_pos)
    have htri : ‖c • v‖ ≤ ‖c • v + x₀‖ + ‖x₀‖ := by
      simpa using norm_sub_le (c • v + x₀) x₀
    have hR_abs : R ≤ |R| := le_abs_self R
    linarith
  exact Metric.isCompact_iff_isClosed_bounded.mpr ⟨hS_closed, hS_bdd⟩

/-- Along any filter `l` (in particular `Filter.atTop` on `ℝ` or `ℕ`), if `x t ∈ D` eventually
and `f (x t)` converges to the minimum value `f xStar` on a closed convex finite-dimensional
domain `D` whose minimizer set `M = {y ∈ D | IsMinOn f D y}` is bounded, then
`Metric.infDist (x t) M → 0`. -/
theorem tendsto_infDist_minimizers_of_tendsto_obj
    {D : Set E} (hD_closed : IsClosed D) (hD_conv : Convex ℝ D)
    {f : E → ℝ} (hf_cont : ContinuousOn f D) (hf_conv : ConvexOn ℝ D f)
    (hM_bdd : Bornology.IsBounded {y ∈ D | IsMinOn f D y})
    {xStar : E} (hxStar : xStar ∈ {y ∈ D | IsMinOn f D y})
    {α : Type*} {l : Filter α} {x : α → E}
    (hxD : ∀ᶠ t in l, x t ∈ D)
    (hfx : Tendsto (fun t ↦ f (x t)) l (𝓝 (f xStar))) :
    Tendsto (fun t ↦ Metric.infDist (x t) {y ∈ D | IsMinOn f D y}) l (𝓝 0) := by
  let M : Set E := {y ∈ D | IsMinOn f D y}
  rw [Metric.tendsto_nhds]
  intro ε hε
  by_contra hnot_ev
  have hfreq_dist : ∃ᶠ t in l, ε ≤ Metric.infDist (x t) M := by
    rw [not_eventually] at hnot_ev
    refine hnot_ev.mono fun t ht ↦ ?_
    rw [not_lt, Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg] at ht
    exact ht
  let K : Set E := {y ∈ D | f y ≤ f xStar + 1}
  have hK_compact : IsCompact K :=
    isCompact_sublevel_of_isBounded_minimizers hD_closed hD_conv hf_cont hf_conv
      ⟨xStar, hxStar⟩ hM_bdd (f xStar + 1)
  let K' : Set E := K ∩ {y : E | ε ≤ Metric.infDist y M}
  have hK'_compact : IsCompact K' :=
    hK_compact.inter_right (isClosed_le continuous_const (Metric.continuous_infDist_pt M))
  have hev_K : ∀ᶠ t in l, x t ∈ K := by
    have hev_lt : ∀ᶠ t in l, f (x t) < f xStar + 1 :=
      hfx.eventually (Iio_mem_nhds (lt_add_one (f xStar)))
    exact hxD.mp (hev_lt.mono fun t hflt htD ↦ ⟨htD, hflt.le⟩)
  have hfreq_K' : ∃ᶠ t in l, x t ∈ K' :=
    (hfreq_dist.and_eventually hev_K).mono fun t ⟨h1, h2⟩ ↦ ⟨h2, h1⟩
  obtain ⟨t₀, ht₀⟩ := hfreq_K'.exists
  obtain ⟨y₀, hy₀_mem, hy₀_min⟩ :=
    hK'_compact.exists_isMinOn ⟨x t₀, ht₀⟩ (hf_cont.mono fun y hy ↦ hy.1.1)
  have hfy₀_gt : f xStar < f y₀ := by
    by_contra! hle
    have hy₀_M : y₀ ∈ M := ⟨hy₀_mem.1.1, fun z hz ↦ hle.trans (hxStar.2 hz)⟩
    have hzero : Metric.infDist y₀ M = 0 := Metric.infDist_zero_of_mem hy₀_M
    have hε_le : ε ≤ Metric.infDist y₀ M := hy₀_mem.2
    have hε_pos : 0 < ε := hε
    linarith
  have hev_below : ∀ᶠ t in l, f (x t) < f y₀ :=
    hfx.eventually (Iio_mem_nhds hfy₀_gt)
  obtain ⟨t₁, ht₁_K', ht₁_lt⟩ := (hfreq_K'.and_eventually hev_below).exists
  exact (not_le_of_gt ht₁_lt) (hy₀_min ht₁_K')

/-- Corollary of `tendsto_infDist_minimizers_of_tendsto_obj` when `xStar` is the unique minimizer
of `f` on `D`: any eventually feasible family `x` with `f (x t) → f xStar` converges to
`xStar`. -/
theorem tendsto_unique_minimizer_of_tendsto_obj
    {D : Set E} (hD_closed : IsClosed D) (hD_conv : Convex ℝ D)
    {f : E → ℝ} (hf_cont : ContinuousOn f D) (hf_conv : ConvexOn ℝ D f)
    {xStar : E} (hxStar : xStar ∈ {y ∈ D | IsMinOn f D y})
    (huniq : ∀ y ∈ D, IsMinOn f D y → y = xStar)
    {α : Type*} {l : Filter α} {x : α → E}
    (hxD : ∀ᶠ t in l, x t ∈ D)
    (hfx : Tendsto (fun t ↦ f (x t)) l (𝓝 (f xStar))) :
    Tendsto x l (𝓝 xStar) := by
  have hM_eq : {y ∈ D | IsMinOn f D y} = {xStar} := by
    ext y
    exact ⟨fun hy ↦ huniq y hy.1 hy.2, fun hy ↦ hy.symm ▸ hxStar⟩
  have hM_bdd : Bornology.IsBounded {y ∈ D | IsMinOn f D y} := by
    rw [hM_eq]
    exact Bornology.isBounded_singleton
  have hinf := tendsto_infDist_minimizers_of_tendsto_obj hD_closed hD_conv hf_cont hf_conv
    hM_bdd hxStar hxD hfx
  rw [hM_eq] at hinf
  simp_rw [Metric.infDist_singleton] at hinf
  exact tendsto_iff_dist_tendsto_zero.mpr hinf

end SublevelCompactness

/-! ### 5. Hypothesis-sharpness counterexamples -/

section Counterexamples

/-- Sharpness of Slater's condition (Bertsekas §3.5), derived from
`TauCeti.slater_counterexample_real`: for `min { x : ℝ | x ^ 2 ≤ 0 }`, the objective `id` and
constraint `x ^ 2` are convex with optimal value `0`, Slater's condition fails, and no geometric
Lagrange multiplier exists at level `0`. -/
theorem not_exists_isGeomLagrangeMultiplier_sq_real :
    Convex ℝ (univ : Set ℝ) ∧
      ConvexOn ℝ (univ : Set ℝ) (id : ℝ → ℝ) ∧
      ConvexOn ℝ (univ : Set ℝ) (fun x : ℝ ↦ x ^ 2) ∧
      ¬ TauCeti.HasSlaterCondition (univ : Set ℝ) (fun (_ : Unit) (x : ℝ) ↦ x ^ 2) ∧
      IsGLB (id '' TauCeti.ineqFeasibleSet (univ : Set ℝ) (fun (_ : Unit) (x : ℝ) ↦ x ^ 2)) 0 ∧
      ¬ ∃ c : Unit → ℝ,
        IsGeomLagrangeMultiplier (univ : Set ℝ) id (fun (_ : Unit) (x : ℝ) ↦ x ^ 2) 0 c := by
  obtain ⟨hC, hf₀, hg, hnot_sl, hfeas_eq, h0_feas, hmin, _, _, hnot_sad, _⟩ :=
    TauCeti.slater_counterexample_real (ι := Unit)
  refine ⟨hC, hf₀, hg (), hnot_sl, ?_, ?_⟩
  · rw [hfeas_eq, image_singleton, id_eq]
    exact isGLB_singleton
  · rintro ⟨c, hc⟩
    exact hnot_sad ⟨c,
      (isMinOn_and_isGeomLagrangeMultiplier_iff_isLagrangianSaddleOn h0_feas).mp ⟨hmin, hc⟩⟩

/-- Sharpness of the bounded-minimizer hypothesis in `isCompact_sublevel_of_isBounded_minimizers`:
the constant convex objective `fun _ : ℝ ↦ 0` on `univ` has nonempty but unbounded minimizer set,
and its `0`-sublevel set `univ` is not compact. -/
theorem not_isCompact_sublevel_unbounded_minimizers_real :
    IsClosed (univ : Set ℝ) ∧ Convex ℝ (univ : Set ℝ) ∧
      ContinuousOn (fun _ : ℝ ↦ (0 : ℝ)) univ ∧ ConvexOn ℝ univ (fun _ : ℝ ↦ (0 : ℝ)) ∧
      {x ∈ (univ : Set ℝ) | IsMinOn (fun _ : ℝ ↦ (0 : ℝ)) univ x}.Nonempty ∧
      ¬ IsCompact {x ∈ (univ : Set ℝ) | (fun _ : ℝ ↦ (0 : ℝ)) x ≤ 0} := by
  refine ⟨isClosed_univ, convex_univ, continuousOn_const, convexOn_const 0 convex_univ,
    ⟨0, mem_univ 0, fun _ _ ↦ le_rfl⟩, ?_⟩
  have heq : {x ∈ (univ : Set ℝ) | (fun _ : ℝ ↦ (0 : ℝ)) x ≤ 0} = univ := by
    ext x; simp
  rw [heq]
  intro hcomp
  obtain ⟨R, hR⟩ := hcomp.isBounded.exists_norm_le
  have hmem := hR (|R| + 1) (mem_univ _)
  rw [Real.norm_eq_abs] at hmem
  linarith [le_abs_self R, le_abs_self (|R| + 1)]

end Counterexamples

end Optimization
