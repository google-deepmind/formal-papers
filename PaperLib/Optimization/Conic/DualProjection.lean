module

public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Optimization.Conic.Duality
public import PaperLib.Optimization.Conic.SecondOrderCone
public import Mathlib.Analysis.Calculus.Gradient.Basic

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Lagrangian Dual Formulations of Conic Best Approximation in Hilbert Spaces

This module develops the primal and Lagrangian dual theory of closest-point projection onto a
conic-linear feasible slice `K.primalFeasible A b = {x ∈ K | A x = b}` for a proper cone
`K : ProperCone ℝ X` and a continuous linear operator `A : X →L[ℝ] Y` between complete real inner
product spaces `X` and `Y` (reusing `ProperCone.primalFeasible`, `ProperCone.HasPrimalSlater`,
`ProperCone.polar`, `ProperCone.proj`, and Moreau decomposition from
`PaperLib.Optimization.Conic.ProperCone`):

1. **Primal conic projection**: quadratic objective `ProperCone.conicProjObj`, `1`-strong
   convexity, obtuse-angle variational inequality characterization
   `ProperCone.isMinOn_conicProjObj_iff_inner_le_zero`, and unique existence
   `ProperCone.existsUnique_conicProj` whenever `K.primalFeasible A b` is nonempty.
2. **Smooth dual formulations and partial minimization**: the two-block smooth dual objective
   `ProperCone.conicDualProjSmooth` over `ProperCone.innerDual (K : Set X) ×ˢ Set.univ`, the
   Moreau-reduced unconstrained smooth dual objective `ProperCone.conicDualPhi`, exact quadratic
   partial-minimization excess bound
   `ProperCone.conicDualPhi_add_half_norm_sq_le_conicDualProjSmooth`, and self-dual
   simplifications.
3. **Smoothness, convexity, weak duality, and KKT characterization**: identification of
   `ProperCone.conicDualPhi` with squared `Metric.infDist` to `ProperCone.innerDual K`,
   exact Fréchet gradient `A (K.proj (A.adjoint ξ + Z)) - b`
   (`ProperCone.hasGradientAt_conicDualPhi`), global `‖A‖ ^ 2`-Lipschitz gradient
   (`ProperCone.lipschitzWith_grad_conicDualPhi`, `ProperCone.hasLipschitzGrad_conicDualPhi`),
   convexity (`ProperCone.convexOn_conicDualPhi`), exact duality-gap identity
   (`ProperCone.conicProjObj_sub_dual_eq`), weak duality, and full equivalence between
   `ProperCone.IsConicProjKKT`, zero duality gap, unconstrained minimization of
   `ProperCone.conicDualPhi`, and constrained minimization of `ProperCone.conicDualProjSmooth`.
4. **Coercivity, sublevel compactness, and dual attainment**: exact primal-anchor expansion
   `ProperCone.conicDualPhi_eq_of_primal`, adjoint coercivity from Banach open mapping under
   `Function.Surjective A`, linear coercive growth and boundedness of sublevels in arbitrary
   complete Hilbert spaces, finite-dimensional `Y` equivalences for `Function.Surjective A`,
   `Function.Injective A.adjoint`, and `Function.Bijective (A.comp A.adjoint)`, compact sublevels,
   dual attainment, and strong zero-gap duality under `K.HasPrimalSlater A b` and
   `Function.Surjective A`.
5. **Nontrivial `[Nontrivial]` witnesses**: an active-boundary `ℝ²` nonnegative-orthant KKT
   witness together with sharpness counterexamples showing non-compact sublevels and non-unique
   dual optima when surjectivity fails, non-compact sublevels when Slater fails on `ℝ²`, and
   complete failure of dual attainment (`¬ ∃ ξ, IsMinOn ...`) when Slater fails on the 3D Lorentz
   cone `ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2))`.

## Main declarations

- `ProperCone.conicProjObj`, `ProperCone.strongConvexOn_conicProjObj`,
  `ProperCone.isMinOn_conicProjObj_iff_inner_le_zero`, `ProperCone.existsUnique_conicProj`.
- `ProperCone.conicDualProjSmooth`, `ProperCone.conicDualPhi`,
  `ProperCone.conicDualPhi_add_half_norm_sq_le_conicDualProjSmooth`,
  `ProperCone.conicDualProjSmooth_eq_conicDualPhi_iff`,
  `ProperCone.isLeast_conicDualProjSmooth_innerDual`.
- `ProperCone.conicDualPhi_eq_half_infDist_sq_sub_inner`, `ProperCone.hasGradientAt_conicDualPhi`,
  `ProperCone.convexOn_conicDualPhi`, `ProperCone.lipschitzWith_grad_conicDualPhi`,
  `ProperCone.hasLipschitzGrad_conicDualPhi`, `ProperCone.isMinOn_conicDualPhi_iff_apply_proj_eq`,
  `ProperCone.conicProjObj_sub_dual_eq`, `ProperCone.conicProj_weak_duality_smooth`,
  `ProperCone.conicProj_weak_duality`, `ProperCone.IsConicProjKKT`,
  `ProperCone.isConicProjKKT_iff_zero_gap`,
  `ProperCone.isConicProjKKT_iff_eq_proj_and_isMinOn_conicDualPhi`,
  `ProperCone.isConicProjKKT_iff_eq_proj_and_isMinOn_conicDualProjSmooth`,
  `ProperCone.isMinOn_conicDualPhi_implies_kkt`,
  `ProperCone.exists_isConicProjKKT_iff_exists_isMinOn_conicDualPhi`.
- `ProperCone.conicDualPhi_eq_of_primal`,
  `ProperCone.exists_pos_mul_norm_le_norm_adjoint_of_surjective`,
  `ProperCone.exists_coercive_bound_conicDualPhi_of_hasPrimalSlater`,
  `ProperCone.isBounded_sublevel_conicDualPhi_of_hasPrimalSlater`,
  `ProperCone.surjective_iff_injective_adjoint`,
  `ProperCone.surjective_comp_adjoint_iff_surjective`,
  `ProperCone.bijective_comp_adjoint_iff_surjective`,
  `ProperCone.isCompact_sublevel_conicDualPhi_of_hasPrimalSlater`,
  `ProperCone.exists_isMinOn_conicDualPhi_of_hasPrimalSlater`,
  `ProperCone.exists_isConicProjKKT_of_hasPrimalSlater`,
  `ProperCone.conicProj_strong_duality_of_hasPrimalSlater`.
- `ProperCone.exists_conicProj_kkt_witness_fin_two`,
  `ProperCone.not_surjective_nonunique_dual_and_unbounded_sublevel_fin_two`,
  `ProperCone.not_hasPrimalSlater_unbounded_sublevel_fin_two`,
  `ProperCone.not_hasPrimalSlater_unattained_conicDualPhi_socp`.

## References

* Heng Yang, Ling Liang, Luca Carlone, Kim-Chuan Toh, *An inexact projected gradient method with
  rounding and lifting by nonlinear programming for solving rank-one semidefinite relaxation of
  polynomial optimization*, arXiv:2105.14033 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped NNReal RealInnerProductSpace

namespace ProperCone

/-! ### Primal conic projection objective, variational inequality, and unique existence -/

section PrimalProjNormed
variable {X : Type*} [NormedAddCommGroup X]

/-- Quadratic closest-point objective `x ↦ (1 / 2) * ‖x - Z‖ ^ 2` for projection onto a
conic-linear feasible slice. -/
noncomputable def conicProjObj (Z x : X) : ℝ := (1 / 2 : ℝ) * ‖x - Z‖ ^ 2

/-- Definitional unfolding of `ProperCone.conicProjObj`. -/
lemma conicProjObj_def (Z x : X) : conicProjObj Z x = (1 / 2 : ℝ) * ‖x - Z‖ ^ 2 := rfl

/-- Evaluating `ProperCone.conicProjObj Z` at `Z` yields `0`. -/
@[simp, grind =] lemma conicProjObj_self (Z : X) : conicProjObj Z Z = 0 := by
  simp [conicProjObj_def]

/-- Evaluating `ProperCone.conicProjObj` with target `0` yields `(1 / 2) * ‖x‖ ^ 2`. -/
@[simp, grind =] lemma conicProjObj_zero_left (x : X) :
    conicProjObj (0 : X) x = (1 / 2 : ℝ) * ‖x‖ ^ 2 := by
  simp [conicProjObj_def]

/-- `ProperCone.conicProjObj Z x` is always nonnegative. -/
theorem conicProjObj_nonneg (Z x : X) : 0 ≤ conicProjObj Z x := by
  rw [conicProjObj_def]; positivity

/-- `ProperCone.conicProjObj Z x = 0` if and only if `x = Z`. -/
@[simp, grind =] theorem conicProjObj_eq_zero_iff {Z x : X} : conicProjObj Z x = 0 ↔ x = Z := by
  rw [conicProjObj_def, mul_eq_zero, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero,
    or_iff_right (by norm_num : (1 / 2 : ℝ) ≠ 0)]

end PrimalProjNormed

section PrimalProjection
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- Exact quadratic expansion of `ProperCone.conicProjObj Z` between `x` and `y`. -/
theorem conicProjObj_sub_eq (Z x y : X) :
    conicProjObj Z y - conicProjObj Z x =
      ⟪x - Z, y - x⟫ + (1 / 2 : ℝ) * ‖y - x‖ ^ 2 := by
  rw [conicProjObj_def, conicProjObj_def,
    show y - Z = (x - Z) + (y - x) by abel, norm_add_sq_real]
  ring

/-- `ProperCone.conicProjObj Z` is `1`-strongly convex on `Set.univ`. -/
theorem strongConvexOn_conicProjObj (Z : X) : StrongConvexOn Set.univ 1 (conicProjObj Z) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, conicProjObj_def]
  have hsub : a • x + b • y - Z = a • (x - Z) + b • (y - Z) := by
    calc
      a • x + b • y - Z = a • x + b • y - (a + b) • Z := by rw [hab, one_smul]
      _ = a • (x - Z) + b • (y - Z) := by rw [add_smul, smul_sub, smul_sub]; abel
  have hsq_sub := norm_sub_sq_real (x - Z) (y - Z)
  rw [show (x - Z) - (y - Z) = x - y by abel] at hsq_sub
  have hpar : ‖a • (x - Z) + b • (y - Z)‖ ^ 2 =
      a * ‖x - Z‖ ^ 2 + b * ‖y - Z‖ ^ 2 - a * b * ‖x - y‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg ha,
      Real.norm_of_nonneg hb, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
      mul_pow, mul_pow]
    have ha2 : a ^ 2 = a * (1 - b) := by nlinarith
    have hb2 : b ^ 2 = b * (1 - a) := by nlinarith
    nlinarith
  rw [hsub, hpar]
  linarith

/-- First-order variational inequality characterization of closest-point projection onto
`K.primalFeasible A b`. -/
theorem isMinOn_conicProjObj_iff_inner_le_zero {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {K : ProperCone ℝ X} {A : X →L[ℝ] Y} {b : Y} {Z x : X} (hx : x ∈ K.primalFeasible A b) :
    IsMinOn (conicProjObj Z) (K.primalFeasible A b) x ↔
      ∀ y ∈ K.primalFeasible A b, ⟪Z - x, y - x⟫ ≤ 0 := by
  constructor
  · intro hmin y hy
    have hconv := K.convex_primalFeasible A b
    by_contra hpos; push Not at hpos
    have hnorm : y - x ≠ 0 := fun hz ↦ by
      rw [sub_eq_zero] at hz; subst hz; simp at hpos
    have hnorm_pos : 0 < ‖y - x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hnorm)
    let t : ℝ := min (1 : ℝ) (⟪Z - x, y - x⟫ / ‖y - x‖ ^ 2)
    have ht_pos : 0 < t := lt_min zero_lt_one (div_pos hpos hnorm_pos)
    have ht_le : t ≤ 1 := min_le_left _ _
    have ht_bd : t * ‖y - x‖ ^ 2 ≤ ⟪Z - x, y - x⟫ := (le_div_iff₀ hnorm_pos).mp (min_le_right _ _)
    let yₜ : X := (1 - t) • x + t • y
    have hyₜ : yₜ ∈ K.primalFeasible A b := hconv hx hy (sub_nonneg.mpr ht_le) ht_pos.le (by ring)
    have hdiff : yₜ - x = t • (y - x) := by
      dsimp [yₜ]; rw [sub_smul, one_smul, smul_sub]; abel
    have hexp := conicProjObj_sub_eq Z x yₜ
    rw [hdiff, inner_smul_right, norm_smul, Real.norm_of_nonneg ht_pos.le, mul_pow,
      show ⟪x - Z, y - x⟫ = -⟪Z - x, y - x⟫ by rw [← neg_sub Z x, inner_neg_left]] at hexp
    have hmin_y : conicProjObj Z x ≤ conicProjObj Z yₜ := hmin hyₜ
    have hmul : t * (t * ‖y - x‖ ^ 2) ≤ t * ⟪Z - x, y - x⟫ :=
      mul_le_mul_of_nonneg_left ht_bd ht_pos.le
    have hprod : 0 < t * ⟪Z - x, y - x⟫ := mul_pos ht_pos hpos
    nlinarith
  · intro hle y hy
    change conicProjObj Z x ≤ conicProjObj Z y
    have hexp := conicProjObj_sub_eq Z x y
    have hnonneg : 0 ≤ (1 / 2 : ℝ) * ‖y - x‖ ^ 2 := by positivity
    have hinner : 0 ≤ ⟪x - Z, y - x⟫ := by
      rw [← neg_sub Z x, inner_neg_left, neg_nonneg]
      exact hle y hy
    linarith

end PrimalProjection

section PrimalProjectionComplete
variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

private lemma hasGradientAt_iff_hasFDerivAt_innerSL {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f : H → ℝ} {v x : H} :
    HasGradientAt f v x ↔ HasFDerivAt f (innerSL ℝ v) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h : InnerProductSpace.toDual ℝ H v = innerSL ℝ v := by
    ext y; simp [InnerProductSpace.toDual_apply_apply, innerSL_apply_apply]
  rw [h]

private lemma isMinOn_iff_gradient_eq_zero_of_convexOn {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f : H → ℝ} {g : H → H}
    (hf : ConvexOn ℝ Set.univ f) (hg : ∀ x, HasGradientAt f (g x) x) (x : H) :
    IsMinOn f Set.univ x ↔ g x = 0 := by
  constructor
  · intro hmin
    have hfd := hasGradientAt_iff_hasFDerivAt_innerSL.mp (hg x)
    have h0 : innerSL ℝ (g x) = 0 := by
      rw [← hfd.fderiv]
      exact (hmin.isLocalMin Filter.univ_mem).fderiv_eq_zero
    have hself : ⟪g x, g x⟫ = 0 := by
      simpa only [innerSL_apply_apply, zero_apply] using
        congrArg (fun L : H →L[ℝ] ℝ ↦ L (g x)) h0
    rwa [real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero] at hself
  · intro hgx y _
    have hle := hf.add_inner_le_of_hasFDerivAt
      (hasGradientAt_iff_hasFDerivAt_innerSL.mp (hg x)) y
    rw [hgx, inner_zero_left, add_zero] at hle
    exact hle

/-- Fréchet gradient of `ProperCone.conicProjObj Z` at `x` is `x - Z`. -/
theorem hasGradientAt_conicProjObj (Z x : X) : HasGradientAt (conicProjObj Z) (x - Z) x := by
  rw [hasGradientAt_iff_hasFDerivAt_innerSL, hasFDerivAt_iff_isLittleO_nhds_zero]
  refine (Asymptotics.IsBigO.of_bound (1 / 2 : ℝ) (g := fun h : X ↦ ‖h‖ ^ 2)
    (Filter.Eventually.of_forall fun h ↦ ?_)).trans_isLittleO
    (Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_)
  · have hexp := conicProjObj_sub_eq Z x (x + h)
    rw [add_sub_cancel_left] at hexp
    rw [innerSL_apply_apply, show conicProjObj Z (x + h) - conicProjObj Z x - ⟪x - Z, h⟫ =
      (1 / 2 : ℝ) * ‖h‖ ^ 2 by linarith, Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (sq_nonneg _)]
  · filter_upwards [Metric.ball_mem_nhds (0 : X) hc] with h hh
    rw [Metric.mem_ball, dist_zero_right] at hh
    rw [Real.norm_of_nonneg (sq_nonneg _), sq]
    exact mul_le_mul_of_nonneg_right hh.le (norm_nonneg _)

/-- Global `1`-smoothness of `ProperCone.conicProjObj Z`. -/
theorem hasLipschitzGrad_conicProjObj (Z : X) :
    TauCeti.HasLipschitzGrad 1 (conicProjObj Z) (fun x ↦ x - Z) :=
  ⟨zero_le_one, fun x ↦ hasGradientAt_iff_hasFDerivAt_innerSL.mp (hasGradientAt_conicProjObj Z x),
    fun x y ↦ by rw [one_mul, sub_sub_sub_cancel_right]⟩

/-- Whenever `K.primalFeasible A b` is nonempty, there exists a unique closest-point projection
minimizing `ProperCone.conicProjObj Z` over `K.primalFeasible A b`. -/
theorem existsUnique_conicProj {K : ProperCone ℝ X} {A : X →L[ℝ] Y} {b : Y}
    (hne : (K.primalFeasible A b).Nonempty) (Z : X) :
    ∃! x : X, x ∈ K.primalFeasible A b ∧ IsMinOn (conicProjObj Z) (K.primalFeasible A b) x := by
  obtain ⟨x, hx_mem, hx_inf⟩ := exists_norm_eq_iInf_of_complete_convex hne
    (K.isClosed_primalFeasible A b).isComplete (K.convex_primalFeasible A b) Z
  have hx_var : ∀ y ∈ K.primalFeasible A b, ⟪Z - x, y - x⟫ ≤ 0 :=
    (norm_eq_iInf_iff_real_inner_le_zero (K.convex_primalFeasible A b) hx_mem).mp hx_inf
  have hx_min : IsMinOn (conicProjObj Z) (K.primalFeasible A b) x :=
    (isMinOn_conicProjObj_iff_inner_le_zero hx_mem).mpr hx_var
  refine ⟨x, ⟨hx_mem, hx_min⟩, fun y ⟨hy_mem, hy_min⟩ ↦ ?_⟩
  have hle1 : conicProjObj Z x ≤ conicProjObj Z y := hx_min hy_mem
  have hle2 : conicProjObj Z y ≤ conicProjObj Z x := hy_min hx_mem
  have hvar : 0 ≤ ⟪x - Z, y - x⟫ := by
    rw [← neg_sub Z x, inner_neg_left, neg_nonneg]
    exact hx_var y hy_mem
  have hexp := conicProjObj_sub_eq Z x y
  have hsq : ‖y - x‖ ^ 2 ≤ 0 := by linarith
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
    (le_antisymm hsq (sq_nonneg _))))

end PrimalProjectionComplete

/-! ### Smooth dual formulations and Moreau partial minimization -/

section DualObjectivesAndMoreau
variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Two-block smooth Lagrangian dual objective
`(w, ξ) ↦ (1 / 2) * ‖w + A.adjoint ξ + Z‖ ^ 2 - ⟪b, ξ⟫`, minimized over
`w ∈ ProperCone.innerDual (K : Set X)` and `ξ : Y`. -/
noncomputable def conicDualProjSmooth (A : X →L[ℝ] Y) (b : Y) (Z w : X) (ξ : Y) : ℝ :=
  (1 / 2 : ℝ) * ‖w + A.adjoint ξ + Z‖ ^ 2 - ⟪b, ξ⟫

/-- Definitional unfolding of `ProperCone.conicDualProjSmooth`. -/
lemma conicDualProjSmooth_def (A : X →L[ℝ] Y) (b : Y) (Z w : X) (ξ : Y) :
    conicDualProjSmooth A b Z w ξ = (1 / 2 : ℝ) * ‖w + A.adjoint ξ + Z‖ ^ 2 - ⟪b, ξ⟫ := rfl

/-- Evaluating `ProperCone.conicDualProjSmooth` at `(0, 0)` yields `(1 / 2) * ‖Z‖ ^ 2`. -/
@[simp, grind =] lemma conicDualProjSmooth_zero (A : X →L[ℝ] Y) (b : Y) (Z : X) :
    conicDualProjSmooth A b Z 0 0 = (1 / 2 : ℝ) * ‖Z‖ ^ 2 := by
  simp [conicDualProjSmooth_def]

/-- Moreau-reduced unconstrained smooth dual objective
`ξ ↦ (1 / 2) * ‖K.proj (A.adjoint ξ + Z)‖ ^ 2 - ⟪b, ξ⟫`. -/
noncomputable def conicDualPhi (K : ProperCone ℝ X) (A : X →L[ℝ] Y) (b : Y) (Z : X) (ξ : Y) : ℝ :=
  (1 / 2 : ℝ) * ‖K.proj (A.adjoint ξ + Z)‖ ^ 2 - ⟪b, ξ⟫

/-- Definitional unfolding of `ProperCone.conicDualPhi`. -/
lemma conicDualPhi_def (K : ProperCone ℝ X) (A : X →L[ℝ] Y) (b : Y) (Z : X) (ξ : Y) :
    conicDualPhi K A b Z ξ = (1 / 2 : ℝ) * ‖K.proj (A.adjoint ξ + Z)‖ ^ 2 - ⟪b, ξ⟫ := rfl

/-- Evaluating `ProperCone.conicDualPhi` at `0` yields `(1 / 2) * ‖K.proj Z‖ ^ 2`. -/
@[simp, grind =] lemma conicDualPhi_zero (K : ProperCone ℝ X) (A : X →L[ℝ] Y) (b : Y) (Z : X) :
    conicDualPhi K A b Z 0 = (1 / 2 : ℝ) * ‖K.proj Z‖ ^ 2 := by
  simp [conicDualPhi_def]

private lemma innerDual_proj_neg_eq_neg_polar_proj (K : ProperCone ℝ X) (u : X) :
    (ProperCone.innerDual (K : Set X)).proj (-u) = -(K.polar.proj u) := by
  rw [K.polar_proj_eq_neg_innerDual_proj_neg u, neg_neg]

private lemma polar_innerDual_proj_neg (K : ProperCone ℝ X) (u : X) :
    (ProperCone.innerDual (K : Set X)).polar.proj (-u) = -(K.proj u) := by
  symm
  rw [eq_proj_iff]
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_polar_iff_neg_mem_innerDual, neg_neg, K.innerDual_innerDual]
    exact K.proj_mem u
  · rw [show -u - -(K.proj u) = -(u - K.proj u) by abel, inner_neg_left, inner_neg_right, neg_neg]
    exact K.inner_sub_proj_self u
  · rw [polar_polar]
    have hpol := K.sub_proj_mem_polar u
    rw [mem_polar_iff_neg_mem_innerDual] at hpol
    rwa [show -u - -(K.proj u) = -(u - K.proj u) by abel]

/-- Exact quadratic excess identity for partial minimization of `ProperCone.conicDualProjSmooth`
over `w ∈ ProperCone.innerDual (K : Set X)`. -/
theorem conicDualPhi_add_half_norm_sq_le_conicDualProjSmooth {K : ProperCone ℝ X}
    {A : X →L[ℝ] Y} {b : Y} {Z w : X} {ξ : Y} (hw : w ∈ ProperCone.innerDual (K : Set X)) :
    conicDualPhi K A b Z ξ +
        (1 / 2 : ℝ) * ‖w - (ProperCone.innerDual (K : Set X)).proj (-(A.adjoint ξ + Z))‖ ^ 2 ≤
      conicDualProjSmooth A b Z w ξ := by
  set u : X := A.adjoint ξ + Z
  set w₀ : X := (ProperCone.innerDual (K : Set X)).proj (-u)
  have hw₀_add : w₀ + u = K.proj u := by
    dsimp [w₀]
    rw [innerDual_proj_neg_eq_neg_polar_proj, neg_add_eq_sub]
    exact (eq_sub_of_add_eq (K.add_polar_proj_eq_self u)).symm
  have hsplit : w + u = (w - w₀) + K.proj u := by
    rw [← hw₀_add]; abel
  have hnorm : ‖w + u‖ ^ 2 =
      ‖w - w₀‖ ^ 2 + 2 * ⟪w - w₀, K.proj u⟫ + ‖K.proj u‖ ^ 2 := by
    rw [hsplit, norm_add_sq_real]
  have hcross : 0 ≤ ⟪w - w₀, K.proj u⟫ := by
    rw [inner_sub_left]
    have h₁ : 0 ≤ ⟪w, K.proj u⟫ := by
      rw [real_inner_comm]
      exact hw (K.proj_mem u)
    have h₂ : ⟪w₀, K.proj u⟫ = 0 := by
      dsimp [w₀]
      rw [innerDual_proj_neg_eq_neg_polar_proj, inner_neg_left, real_inner_comm,
        K.inner_proj_polar_proj u, neg_zero]
    linarith
  rw [conicDualPhi_def, conicDualProjSmooth_def, add_assoc w (A.adjoint ξ) Z]
  change (1 / 2 : ℝ) * ‖K.proj u‖ ^ 2 - ⟪b, ξ⟫ + (1 / 2 : ℝ) * ‖w - w₀‖ ^ 2 ≤
    (1 / 2 : ℝ) * ‖w + u‖ ^ 2 - ⟪b, ξ⟫
  linarith

/-- Lower bound `conicDualPhi K A b Z ξ ≤ conicDualProjSmooth A b Z w ξ` for every
`w ∈ ProperCone.innerDual (K : Set X)`. -/
theorem conicDualPhi_le_conicDualProjSmooth {K : ProperCone ℝ X} {A : X →L[ℝ] Y} {b : Y}
    {Z w : X} {ξ : Y} (hw : w ∈ ProperCone.innerDual (K : Set X)) :
    conicDualPhi K A b Z ξ ≤ conicDualProjSmooth A b Z w ξ := by
  have hsq : 0 ≤ (1 / 2 : ℝ) *
      ‖w - (ProperCone.innerDual (K : Set X)).proj (-(A.adjoint ξ + Z))‖ ^ 2 := by positivity
  linarith [conicDualPhi_add_half_norm_sq_le_conicDualProjSmooth
    (K := K) (A := A) (b := b) (Z := Z) (ξ := ξ) hw]

/-- `ProperCone.conicDualPhi K A b Z ξ` is attained by `ProperCone.conicDualProjSmooth` at
`w = (ProperCone.innerDual (K : Set X)).proj (-(A.adjoint ξ + Z))`. -/
theorem conicDualProjSmooth_proj_eq_conicDualPhi (K : ProperCone ℝ X) (A : X →L[ℝ] Y)
    (b : Y) (Z : X) (ξ : Y) :
    conicDualProjSmooth A b Z
        ((ProperCone.innerDual (K : Set X)).proj (-(A.adjoint ξ + Z))) ξ =
      conicDualPhi K A b Z ξ := by
  rw [conicDualProjSmooth_def, conicDualPhi_def, innerDual_proj_neg_eq_neg_polar_proj,
    add_assoc, neg_add_eq_sub, eq_sub_of_add_eq (K.add_polar_proj_eq_self (A.adjoint ξ + Z))]

/-- Uniqueness of the partial minimizer: for `w ∈ ProperCone.innerDual (K : Set X)`,
`conicDualProjSmooth A b Z w ξ = conicDualPhi K A b Z ξ` if and only if `w` equals
`(ProperCone.innerDual (K : Set X)).proj (-(A.adjoint ξ + Z))`. -/
theorem conicDualProjSmooth_eq_conicDualPhi_iff {K : ProperCone ℝ X} {A : X →L[ℝ] Y} {b : Y}
    {Z w : X} {ξ : Y} (hw : w ∈ ProperCone.innerDual (K : Set X)) :
    conicDualProjSmooth A b Z w ξ = conicDualPhi K A b Z ξ ↔
      w = (ProperCone.innerDual (K : Set X)).proj (-(A.adjoint ξ + Z)) := by
  refine ⟨fun heq ↦ ?_, fun h ↦ ?_⟩
  · have hbd := conicDualPhi_add_half_norm_sq_le_conicDualProjSmooth
      (K := K) (A := A) (b := b) (Z := Z) (ξ := ξ) hw
    have hsq : ‖w - (ProperCone.innerDual (K : Set X)).proj (-(A.adjoint ξ + Z))‖ ^ 2 ≤ 0 := by
      linarith
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))))
  · subst h
    exact conicDualProjSmooth_proj_eq_conicDualPhi K A b Z ξ

/-- `ProperCone.conicDualPhi K A b Z ξ` is the exact minimum of `ProperCone.conicDualProjSmooth`
over `w ∈ ProperCone.innerDual (K : Set X)`. -/
theorem isLeast_conicDualProjSmooth_innerDual (K : ProperCone ℝ X) (A : X →L[ℝ] Y) (b : Y)
    (Z : X) (ξ : Y) :
    IsLeast ((fun w ↦ conicDualProjSmooth A b Z w ξ) '' (ProperCone.innerDual (K : Set X) : Set X))
      (conicDualPhi K A b Z ξ) := by
  refine ⟨⟨(ProperCone.innerDual (K : Set X)).proj (-(A.adjoint ξ + Z)),
      (ProperCone.innerDual (K : Set X)).proj_mem _,
      conicDualProjSmooth_proj_eq_conicDualPhi K A b Z ξ⟩, ?_⟩
  rintro _ ⟨w, hw, rfl⟩
  exact conicDualPhi_le_conicDualProjSmooth hw

/-- Self-dual specialization of `ProperCone.conicDualPhi_le_conicDualProjSmooth`. -/
theorem conicDualPhi_le_conicDualProjSmooth_of_isSelfDual {K : ProperCone ℝ X}
    (hK : K.IsSelfDual) {A : X →L[ℝ] Y} {b : Y} {Z w : X} {ξ : Y} (hw : w ∈ K) :
    conicDualPhi K A b Z ξ ≤ conicDualProjSmooth A b Z w ξ :=
  conicDualPhi_le_conicDualProjSmooth (hK.innerDual_eq.symm ▸ hw)

/-- Self-dual specialization of `ProperCone.conicDualProjSmooth_proj_eq_conicDualPhi`. -/
theorem conicDualProjSmooth_proj_eq_conicDualPhi_of_isSelfDual {K : ProperCone ℝ X}
    (hK : K.IsSelfDual) (A : X →L[ℝ] Y) (b : Y) (Z : X) (ξ : Y) :
    conicDualProjSmooth A b Z (K.proj (-(A.adjoint ξ + Z))) ξ = conicDualPhi K A b Z ξ := by
  simpa only [hK.innerDual_eq] using conicDualProjSmooth_proj_eq_conicDualPhi K A b Z ξ

end DualObjectivesAndMoreau

/-! ### Smoothness, convexity, Lipschitz gradient, weak duality, and KKT theory -/

section DualSmoothnessAndKKT
variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

private lemma sub_half_norm_proj_sq_ge (K : ProperCone ℝ X) (u v : X) :
    (1 / 2 : ℝ) * ‖K.proj v‖ ^ 2 + ⟪K.proj v, u - v⟫ ≤ (1 / 2 : ℝ) * ‖K.proj u‖ ^ 2 := by
  have hu : u = K.proj u + K.polar.proj u := (K.add_polar_proj_eq_self u).symm
  have hv : v = K.proj v + K.polar.proj v := (K.add_polar_proj_eq_self v).symm
  have hpol_u : ⟪K.proj v, K.polar.proj u⟫ ≤ 0 :=
    (ProperCone.mem_polar_iff).mp (K.polar.proj_mem u) (K.proj v) (K.proj_mem v)
  have hpol_v : ⟪K.proj v, K.polar.proj v⟫ = 0 := K.inner_proj_polar_proj v
  have huv : u - v = (K.proj u + K.polar.proj u) - (K.proj v + K.polar.proj v) := by
    rw [← hu, ← hv]
  have hinn : ⟪K.proj v, u - v⟫ =
      ⟪K.proj v, K.proj u⟫ - ‖K.proj v‖ ^ 2 + ⟪K.proj v, K.polar.proj u⟫ := by
    rw [huv]
    simp only [inner_sub_right, inner_add_right, hpol_v, real_inner_self_eq_norm_sq]
    ring
  have hsq : 0 ≤ (1 / 2 : ℝ) * ‖K.proj u - K.proj v‖ ^ 2 := by positivity
  rw [norm_sub_sq_real] at hsq
  have hcomm : ⟪K.proj v, K.proj u⟫ = ⟪K.proj u, K.proj v⟫ := real_inner_comm _ _
  linarith

private lemma hasGradientAt_half_norm_proj_sq (K : ProperCone ℝ X) (z : X) :
    HasGradientAt (fun u : X ↦ (1 / 2 : ℝ) * ‖K.proj u‖ ^ 2) (K.proj z) z := by
  rw [hasGradientAt_iff_hasFDerivAt_innerSL, hasFDerivAt_iff_isLittleO_nhds_zero]
  refine (Asymptotics.IsBigO.of_bound (1 : ℝ) (g := fun h : X ↦ ‖h‖ ^ 2)
    (Filter.Eventually.of_forall fun h ↦ ?_)).trans_isLittleO
    (Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_)
  · have h1 := sub_half_norm_proj_sq_ge K (z + h) z
    rw [add_sub_cancel_left] at h1
    have h2 := sub_half_norm_proj_sq_ge K z (z + h)
    rw [sub_add_cancel_left, inner_neg_right] at h2
    have hlow : 0 ≤ (1 / 2 : ℝ) * ‖K.proj (z + h)‖ ^ 2 -
        (1 / 2 : ℝ) * ‖K.proj z‖ ^ 2 - ⟪K.proj z, h⟫ := by linarith
    have hup : (1 / 2 : ℝ) * ‖K.proj (z + h)‖ ^ 2 -
        (1 / 2 : ℝ) * ‖K.proj z‖ ^ 2 - ⟪K.proj z, h⟫ ≤ ‖h‖ ^ 2 := by
      have hlip : ‖K.proj (z + h) - K.proj z‖ ≤ ‖h‖ := by
        simpa only [NNReal.coe_one, one_mul, dist_eq_norm, add_sub_cancel_left] using
          K.lipschitzWith_one_proj.dist_le_mul (z + h) z
      have hcs : ⟪K.proj (z + h) - K.proj z, h⟫ ≤ ‖K.proj (z + h) - K.proj z‖ * ‖h‖ :=
        real_inner_le_norm _ _
      have hsub : ⟪K.proj (z + h), h⟫ - ⟪K.proj z, h⟫ = ⟪K.proj (z + h) - K.proj z, h⟫ := by
        rw [inner_sub_left]
      have hprod : ‖K.proj (z + h) - K.proj z‖ * ‖h‖ ≤ ‖h‖ ^ 2 := by
        rw [sq]; exact mul_le_mul_of_nonneg_right hlip (norm_nonneg h)
      linarith
    rw [innerSL_apply_apply, Real.norm_of_nonneg hlow, Real.norm_of_nonneg (sq_nonneg _), one_mul]
    exact hup
  · filter_upwards [Metric.ball_mem_nhds (0 : X) hc] with h hh
    rw [Metric.mem_ball, dist_zero_right] at hh
    rw [Real.norm_of_nonneg (sq_nonneg _), sq]
    exact mul_le_mul_of_nonneg_right hh.le (norm_nonneg _)

private lemma convexOn_half_norm_proj_sq (K : ProperCone ℝ X) :
    ConvexOn ℝ Set.univ (fun u : X ↦ (1 / 2 : ℝ) * ‖K.proj u‖ ^ 2) := by
  refine ⟨convex_univ, fun u₁ _ u₂ _ a₁ a₂ ha₁ ha₂ ha₁₂ ↦ ?_⟩
  set v := a₁ • u₁ + a₂ • u₂
  have h1 := sub_half_norm_proj_sq_ge K u₁ v
  have h2 := sub_half_norm_proj_sq_ge K u₂ v
  have hlin : a₁ • (u₁ - v) + a₂ • (u₂ - v) = 0 := by
    rw [smul_sub, smul_sub]
    have hv : a₁ • v + a₂ • v = v := by rw [← add_smul, ha₁₂, one_smul]
    calc
      (a₁ • u₁ - a₁ • v) + (a₂ • u₂ - a₂ • v)
          = (a₁ • u₁ + a₂ • u₂) - (a₁ • v + a₂ • v) := by abel
      _ = v - v := by rw [hv]
      _ = 0 := sub_self v
  have hinner0 : a₁ * ⟪K.proj v, u₁ - v⟫ + a₂ * ⟪K.proj v, u₂ - v⟫ = 0 := by
    rw [← real_inner_smul_right, ← real_inner_smul_right, ← inner_add_right, hlin,
      inner_zero_right]
  have hm1 := mul_le_mul_of_nonneg_left h1 ha₁
  have hm2 := mul_le_mul_of_nonneg_left h2 ha₂
  simp only [smul_eq_mul]
  nlinarith

/-- Identification of `ProperCone.conicDualPhi` with squared `Metric.infDist` to the
inner dual cone `ProperCone.innerDual (K : Set X)`. -/
theorem conicDualPhi_eq_half_infDist_sq_sub_inner (K : ProperCone ℝ X) (A : X →L[ℝ] Y)
    (b : Y) (Z : X) (ξ : Y) :
    conicDualPhi K A b Z ξ =
      (1 / 2 : ℝ) * Metric.infDist (-(A.adjoint ξ + Z))
        (ProperCone.innerDual (K : Set X) : Set X) ^ 2 - ⟪b, ξ⟫ := by
  rw [conicDualPhi_def]
  set u := A.adjoint ξ + Z
  have hinf : Metric.infDist (-u) (ProperCone.innerDual (K : Set X) : Set X) =
      ‖-u - (ProperCone.innerDual (K : Set X)).proj (-u)‖ := by
    rw [Metric.infDist_eq_iInf, (ProperCone.innerDual (K : Set X)).norm_sub_proj_eq_iInf (-u)]
    refine iInf_congr fun w ↦ ?_
    rw [dist_eq_norm]
  have hvec : -u - (ProperCone.innerDual (K : Set X)).proj (-u) = -K.proj u := by
    rw [sub_eq_add_neg, ← K.polar_proj_eq_neg_innerDual_proj_neg u]
    have hadd := K.add_polar_proj_eq_self u
    calc
      -u + K.polar.proj u = -(K.proj u + K.polar.proj u) + K.polar.proj u := by rw [hadd]
      _ = -K.proj u := by abel
  rw [hinf, hvec, norm_neg]

/-- Exact Fréchet gradient of `ProperCone.conicDualPhi K A b Z` at `ξ` is
`A (K.proj (A.adjoint ξ + Z)) - b`. -/
theorem hasGradientAt_conicDualPhi (K : ProperCone ℝ X) (A : X →L[ℝ] Y) (b : Y) (Z : X)
    (ξ : Y) :
    HasGradientAt (conicDualPhi K A b Z) (A (K.proj (A.adjoint ξ + Z)) - b) ξ := by
  have hfun : conicDualPhi K A b Z =
      fun η : Y ↦ (1 / 2 : ℝ) * ‖K.proj (A.adjoint η + Z)‖ ^ 2 - ⟪b, η⟫ :=
    funext (conicDualPhi_def K A b Z)
  rw [hfun]
  have houter := hasGradientAt_iff_hasFDerivAt_innerSL.mp
    (hasGradientAt_half_norm_proj_sq K (A.adjoint ξ + Z))
  have hlin : HasFDerivAt (fun η : Y ↦ A.adjoint η + Z) A.adjoint ξ :=
    A.adjoint.hasFDerivAt.add_const Z
  have hcomp := houter.comp ξ hlin
  have hpair : (innerSL ℝ (K.proj (A.adjoint ξ + Z))).comp A.adjoint =
      innerSL ℝ (A (K.proj (A.adjoint ξ + Z))) := by
    ext v
    simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, A.adjoint_inner_right]
  rw [hpair] at hcomp
  have hsub := hcomp.sub (innerSL ℝ b).hasFDerivAt
  have hgrad_fd : HasFDerivAt (fun η : Y ↦
      (1 / 2 : ℝ) * ‖K.proj (A.adjoint η + Z)‖ ^ 2 - ⟪b, η⟫)
      (innerSL ℝ (A (K.proj (A.adjoint ξ + Z)) - b)) ξ := by
    rw [map_sub]
    exact hsub
  exact hasGradientAt_iff_hasFDerivAt_innerSL.mpr hgrad_fd

/-- Global convexity of `ProperCone.conicDualPhi K A b Z` on `Set.univ`. -/
theorem convexOn_conicDualPhi (K : ProperCone ℝ X) (A : X →L[ℝ] Y) (b : Y) (Z : X) :
    ConvexOn ℝ Set.univ (conicDualPhi K A b Z) := by
  have hsq := convexOn_half_norm_proj_sq K
  refine ⟨convex_univ, fun ξ₁ _ ξ₂ _ a₁ a₂ ha₁ ha₂ ha₁₂ ↦ ?_⟩
  simp only [conicDualPhi_def, smul_eq_mul]
  have harg : A.adjoint (a₁ • ξ₁ + a₂ • ξ₂) + Z =
      a₁ • (A.adjoint ξ₁ + Z) + a₂ • (A.adjoint ξ₂ + Z) := by
    rw [map_add, map_smul, map_smul]
    calc
      a₁ • A.adjoint ξ₁ + a₂ • A.adjoint ξ₂ + Z
          = a₁ • A.adjoint ξ₁ + a₂ • A.adjoint ξ₂ + (a₁ + a₂) • Z := by rw [ha₁₂, one_smul]
      _ = a₁ • (A.adjoint ξ₁ + Z) + a₂ • (A.adjoint ξ₂ + Z) := by
          rw [add_smul, smul_add, smul_add]; abel
  have hconv := hsq.2 (Set.mem_univ (A.adjoint ξ₁ + Z)) (Set.mem_univ (A.adjoint ξ₂ + Z))
    ha₁ ha₂ ha₁₂
  simp only [smul_eq_mul] at hconv
  rw [harg, inner_add_right, inner_smul_right, inner_smul_right]
  linarith

/-- Global continuity of `ProperCone.conicDualPhi K A b Z`. -/
theorem continuous_conicDualPhi (K : ProperCone ℝ X) (A : X →L[ℝ] Y) (b : Y) (Z : X) :
    Continuous (conicDualPhi K A b Z) :=
  continuous_iff_continuousAt.mpr fun ξ ↦ (hasGradientAt_conicDualPhi K A b Z ξ).continuousAt

/-- The gradient map `ξ ↦ A (K.proj (A.adjoint ξ + Z)) - b` of `ProperCone.conicDualPhi` is
globally `(‖A‖₊ ^ 2)`-Lipschitz. -/
theorem lipschitzWith_grad_conicDualPhi (K : ProperCone ℝ X) (A : X →L[ℝ] Y) (b : Y) (Z : X) :
    LipschitzWith (‖A‖₊ ^ 2) (fun ξ ↦ A (K.proj (A.adjoint ξ + Z)) - b) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro ξ₁ ξ₂
  simp only [NNReal.coe_pow, coe_nnNorm, dist_eq_norm, sub_sub_sub_cancel_right, ← map_sub]
  calc
    ‖A (K.proj (A.adjoint ξ₁ + Z) - K.proj (A.adjoint ξ₂ + Z))‖
        ≤ ‖A‖ * ‖K.proj (A.adjoint ξ₁ + Z) - K.proj (A.adjoint ξ₂ + Z)‖ := A.le_opNorm _
    _ ≤ ‖A‖ * (1 * ‖(A.adjoint ξ₁ + Z) - (A.adjoint ξ₂ + Z)‖) := by
        gcongr
        simpa only [NNReal.coe_one, dist_eq_norm] using
          K.lipschitzWith_one_proj.dist_le_mul (A.adjoint ξ₁ + Z) (A.adjoint ξ₂ + Z)
    _ = ‖A‖ * ‖A.adjoint (ξ₁ - ξ₂)‖ := by rw [one_mul, add_sub_add_right_eq_sub, map_sub]
    _ ≤ ‖A‖ * (‖A.adjoint‖ * ‖ξ₁ - ξ₂‖) := by gcongr; exact A.adjoint.le_opNorm _
    _ = ‖A‖ ^ 2 * ‖ξ₁ - ξ₂‖ := by rw [ContinuousLinearMap.adjoint.norm_map]; ring

/-- Global `‖A‖ ^ 2`-smoothness of `ProperCone.conicDualPhi K A b Z`. -/
theorem hasLipschitzGrad_conicDualPhi (K : ProperCone ℝ X) (A : X →L[ℝ] Y) (b : Y) (Z : X) :
    TauCeti.HasLipschitzGrad (‖A‖ ^ 2) (conicDualPhi K A b Z)
      (fun ξ ↦ A (K.proj (A.adjoint ξ + Z)) - b) := by
  refine ⟨sq_nonneg _, fun ξ ↦
    hasGradientAt_iff_hasFDerivAt_innerSL.mp (hasGradientAt_conicDualPhi K A b Z ξ),
    fun ξ₁ ξ₂ ↦ ?_⟩
  simpa only [NNReal.coe_pow, coe_nnNorm, dist_eq_norm] using
    (lipschitzWith_grad_conicDualPhi K A b Z).dist_le_mul ξ₁ ξ₂

/-- First-order Fermat characterization: `ξ` globally minimizes `ProperCone.conicDualPhi K A b Z`
if and only if `A (K.proj (A.adjoint ξ + Z)) = b`. -/
theorem isMinOn_conicDualPhi_iff_apply_proj_eq {K : ProperCone ℝ X} {A : X →L[ℝ] Y} {b : Y}
    {Z : X} {ξ : Y} :
    IsMinOn (conicDualPhi K A b Z) Set.univ ξ ↔ A (K.proj (A.adjoint ξ + Z)) = b := by
  rw [isMinOn_iff_gradient_eq_zero_of_convexOn (convexOn_conicDualPhi K A b Z)
    (hasGradientAt_conicDualPhi K A b Z) ξ, sub_eq_zero]

/-- Exact algebraic duality-gap identity between `ProperCone.conicProjObj` and
`ProperCone.conicDualProjSmooth`. -/
theorem conicProjObj_sub_dual_eq (A : X →L[ℝ] Y) (b : Y) (Z x w : X) (ξ : Y) :
    conicProjObj Z x - ((1 / 2 : ℝ) * ‖Z‖ ^ 2 - conicDualProjSmooth A b Z w ξ) =
      (1 / 2 : ℝ) * ‖x - (w + A.adjoint ξ + Z)‖ ^ 2 + ⟪x, w⟫ + ⟪A x - b, ξ⟫ := by
  rw [conicProjObj_def, conicDualProjSmooth_def, norm_sub_sq_real x Z,
    norm_sub_sq_real x (w + A.adjoint ξ + Z), norm_add_sq_real (w + A.adjoint ξ) Z,
    inner_add_right, inner_add_right, inner_add_left, inner_sub_left, A.adjoint_inner_right]
  ring

/-- Weak duality for `ProperCone.conicDualProjSmooth`: for any primal feasible `x` and dual
cone multiplier `w ∈ ProperCone.innerDual (K : Set X)`,
`(1 / 2) * ‖Z‖ ^ 2 - conicDualProjSmooth A b Z w ξ ≤ conicProjObj Z x`. -/
theorem conicProj_weak_duality_smooth {K : ProperCone ℝ X} {A : X →L[ℝ] Y} {b : Y} {Z x w : X}
    {ξ : Y} (hx : x ∈ K.primalFeasible A b) (hw : w ∈ ProperCone.innerDual (K : Set X)) :
    (1 / 2 : ℝ) * ‖Z‖ ^ 2 - conicDualProjSmooth A b Z w ξ ≤ conicProjObj Z x := by
  have hid := conicProjObj_sub_dual_eq A b Z x w ξ
  rw [hx.2, sub_self, inner_zero_left, add_zero] at hid
  have hsq : 0 ≤ (1 / 2 : ℝ) * ‖x - (w + A.adjoint ξ + Z)‖ ^ 2 := by positivity
  have hxw : 0 ≤ ⟪x, w⟫ := hw hx.1
  linarith

/-- Weak duality for `ProperCone.conicDualPhi`: for any primal feasible `x`,
`(1 / 2) * ‖Z‖ ^ 2 - conicDualPhi K A b Z ξ ≤ conicProjObj Z x`. -/
theorem conicProj_weak_duality {K : ProperCone ℝ X} {A : X →L[ℝ] Y} {b : Y} {Z x : X} {ξ : Y}
    (hx : x ∈ K.primalFeasible A b) :
    (1 / 2 : ℝ) * ‖Z‖ ^ 2 - conicDualPhi K A b Z ξ ≤ conicProjObj Z x := by
  rw [← conicDualProjSmooth_proj_eq_conicDualPhi K A b Z ξ]
  exact conicProj_weak_duality_smooth hx ((ProperCone.innerDual (K : Set X)).proj_mem _)

/-- Karush–Kuhn–Tucker (KKT) optimality conditions for conic best approximation `(x, w, ξ)`:
primal feasibility `x ∈ K.primalFeasible A b`, dual cone membership `w ∈ K*`, complementary
slackness `⟪x, w⟫ = 0`, and stationarity `A.adjoint ξ + w = x - Z`. -/
def IsConicProjKKT (K : ProperCone ℝ X) (A : X →L[ℝ] Y) (b : Y) (Z x w : X) (ξ : Y) : Prop :=
  x ∈ K.primalFeasible A b ∧ w ∈ ProperCone.innerDual (K : Set X) ∧
    ⟪x, w⟫ = 0 ∧ A.adjoint ξ + w = x - Z

/-- Definitional unfolding of `ProperCone.IsConicProjKKT`. -/
lemma isConicProjKKT_def (K : ProperCone ℝ X) (A : X →L[ℝ] Y) (b : Y) (Z x w : X) (ξ : Y) :
    IsConicProjKKT K A b Z x w ξ =
      (x ∈ K.primalFeasible A b ∧ w ∈ ProperCone.innerDual (K : Set X) ∧
        ⟪x, w⟫ = 0 ∧ A.adjoint ξ + w = x - Z) := rfl

/-- Characterization of `ProperCone.IsConicProjKKT`. -/
@[simp, grind =] lemma isConicProjKKT_iff {K : ProperCone ℝ X} {A : X →L[ℝ] Y} {b : Y}
    {Z x w : X} {ξ : Y} :
    IsConicProjKKT K A b Z x w ξ ↔
      x ∈ K.primalFeasible A b ∧ w ∈ ProperCone.innerDual (K : Set X) ∧
        ⟪x, w⟫ = 0 ∧ A.adjoint ξ + w = x - Z := Iff.rfl

/-- Zero-gap characterization of `ProperCone.IsConicProjKKT`. -/
theorem isConicProjKKT_iff_zero_gap {K : ProperCone ℝ X} {A : X →L[ℝ] Y} {b : Y}
    {Z x w : X} {ξ : Y} :
    IsConicProjKKT K A b Z x w ξ ↔
      x ∈ K.primalFeasible A b ∧ w ∈ ProperCone.innerDual (K : Set X) ∧
        conicProjObj Z x = (1 / 2 : ℝ) * ‖Z‖ ^ 2 - conicDualProjSmooth A b Z w ξ := by
  refine ⟨fun ⟨hx, hw, hcomp, hstat⟩ ↦ ⟨hx, hw, ?_⟩, fun ⟨hx, hw, hgap⟩ ↦ ⟨hx, hw, ?_, ?_⟩⟩
  · have hid := conicProjObj_sub_dual_eq A b Z x w ξ
    have hdiff : x - (w + A.adjoint ξ + Z) = 0 := by
      rw [sub_eq_zero, add_comm w (A.adjoint ξ), hstat]; abel
    rw [hx.2, sub_self, inner_zero_left, add_zero, hcomp, add_zero, hdiff, norm_zero,
      zero_pow two_ne_zero, mul_zero] at hid
    linarith
  · have hid := conicProjObj_sub_dual_eq A b Z x w ξ
    rw [hx.2, sub_self, inner_zero_left, add_zero] at hid
    have hsq : 0 ≤ (1 / 2 : ℝ) * ‖x - (w + A.adjoint ξ + Z)‖ ^ 2 := by positivity
    have hxw : 0 ≤ ⟪x, w⟫ := hw hx.1
    linarith
  · have hid := conicProjObj_sub_dual_eq A b Z x w ξ
    rw [hx.2, sub_self, inner_zero_left, add_zero] at hid
    have hxw : 0 ≤ ⟪x, w⟫ := hw hx.1
    have hsq : ‖x - (w + A.adjoint ξ + Z)‖ ^ 2 ≤ 0 := by linarith
    have hdiff : x - (w + A.adjoint ξ + Z) = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _)))
    rw [sub_eq_zero] at hdiff
    rw [hdiff]; abel

/-- Equivalence between `ProperCone.IsConicProjKKT K A b Z x w ξ` and unconstrained optimality
of `ξ` for `ProperCone.conicDualPhi K A b Z` paired with Moreau recovery of `(x, w)`. -/
theorem isConicProjKKT_iff_eq_proj_and_isMinOn_conicDualPhi {K : ProperCone ℝ X} {A : X →L[ℝ] Y}
    {b : Y} {Z x w : X} {ξ : Y} :
    IsConicProjKKT K A b Z x w ξ ↔
      x = K.proj (A.adjoint ξ + Z) ∧
        w = (ProperCone.innerDual (K : Set X)).proj (-(A.adjoint ξ + Z)) ∧
        IsMinOn (conicDualPhi K A b Z) Set.univ ξ := by
  rw [isConicProjKKT_iff, isMinOn_conicDualPhi_iff_apply_proj_eq]
  constructor
  · rintro ⟨⟨hxK, hxA⟩, hw, hcomp, hstat⟩
    have hmoreau : x = K.proj (A.adjoint ξ + Z) ∧ -w = K.polar.proj (A.adjoint ξ + Z) := by
      rw [eq_proj_and_polar_proj_iff]
      refine ⟨hxK, neg_mem_polar_iff_mem_innerDual.mpr hw, by rw [inner_neg_right, hcomp, neg_zero],
        ?_⟩
      calc
        A.adjoint ξ + Z = (A.adjoint ξ + w) + Z + -w := by abel
        _ = (x - Z) + Z + -w := by rw [hstat]
        _ = x + -w := by abel
    have hw_eq : w = (ProperCone.innerDual (K : Set X)).proj (-(A.adjoint ξ + Z)) := by
      rw [innerDual_proj_neg_eq_neg_polar_proj, ← hmoreau.2, neg_neg]
    exact ⟨hmoreau.1, hw_eq, hmoreau.1 ▸ hxA⟩
  · rintro ⟨rfl, rfl, hA⟩
    refine ⟨⟨K.proj_mem _, hA⟩, (ProperCone.innerDual (K : Set X)).proj_mem _, ?_, ?_⟩
    · rw [innerDual_proj_neg_eq_neg_polar_proj, inner_neg_right, K.inner_proj_polar_proj, neg_zero]
    · rw [innerDual_proj_neg_eq_neg_polar_proj, ← sub_eq_add_neg,
        eq_sub_of_add_eq' (K.add_polar_proj_eq_self (A.adjoint ξ + Z))]
      abel

/-- Equivalence between `ProperCone.IsConicProjKKT K A b Z x w ξ` and constrained minimization
of `ProperCone.conicDualProjSmooth` over `ProperCone.innerDual (K : Set X) ×ˢ Set.univ`. -/
theorem isConicProjKKT_iff_eq_proj_and_isMinOn_conicDualProjSmooth {K : ProperCone ℝ X}
    {A : X →L[ℝ] Y} {b : Y} {Z x w : X} {ξ : Y} :
    IsConicProjKKT K A b Z x w ξ ↔
      x = K.proj (A.adjoint ξ + Z) ∧ w ∈ ProperCone.innerDual (K : Set X) ∧
        IsMinOn (fun p : X × Y ↦ conicDualProjSmooth A b Z p.1 p.2)
          ((ProperCone.innerDual (K : Set X) : Set X) ×ˢ Set.univ) (w, ξ) := by
  rw [isConicProjKKT_iff_eq_proj_and_isMinOn_conicDualPhi]
  constructor
  · rintro ⟨hx, hw, hmin⟩
    refine ⟨hx, hw ▸ (ProperCone.innerDual (K : Set X)).proj_mem _, fun p hp ↦ ?_⟩
    change conicDualProjSmooth A b Z w ξ ≤ conicDualProjSmooth A b Z p.1 p.2
    rw [hw, conicDualProjSmooth_proj_eq_conicDualPhi]
    exact (hmin (Set.mem_univ p.2)).trans (conicDualPhi_le_conicDualProjSmooth hp.1)
  · rintro ⟨hx, hw, hmin⟩
    have hw_eq : w = (ProperCone.innerDual (K : Set X)).proj (-(A.adjoint ξ + Z)) := by
      refine (conicDualProjSmooth_eq_conicDualPhi_iff
        (K := K) (A := A) (b := b) (Z := Z) (ξ := ξ) hw).mp
        (le_antisymm ?_ (conicDualPhi_le_conicDualProjSmooth hw))
      have hle := hmin (Set.mk_mem_prod
        ((ProperCone.innerDual (K : Set X)).proj_mem (-(A.adjoint ξ + Z))) (Set.mem_univ ξ))
      change conicDualProjSmooth A b Z w ξ ≤
        conicDualProjSmooth A b Z ((ProperCone.innerDual (K : Set X)).proj (-(A.adjoint ξ + Z))) ξ
        at hle
      rwa [conicDualProjSmooth_proj_eq_conicDualPhi] at hle
    refine ⟨hx, hw_eq, fun η _ ↦ ?_⟩
    have hle := hmin (Set.mk_mem_prod
      ((ProperCone.innerDual (K : Set X)).proj_mem (-(A.adjoint η + Z))) (Set.mem_univ η))
    change conicDualProjSmooth A b Z w ξ ≤ conicDualProjSmooth A b Z
      ((ProperCone.innerDual (K : Set X)).proj (-(A.adjoint η + Z))) η at hle
    rwa [hw_eq, conicDualProjSmooth_proj_eq_conicDualPhi,
      conicDualProjSmooth_proj_eq_conicDualPhi] at hle

/-- Every KKT point `x` minimizes `ProperCone.conicProjObj Z` over `K.primalFeasible A b`. -/
theorem IsConicProjKKT.isMinOn_primal {K : ProperCone ℝ X} {A : X →L[ℝ] Y} {b : Y}
    {Z x w : X} {ξ : Y} (h : IsConicProjKKT K A b Z x w ξ) :
    IsMinOn (conicProjObj Z) (K.primalFeasible A b) x := by
  have hgap := (isConicProjKKT_iff_zero_gap.mp h).2.2
  intro y hy
  exact hgap.symm ▸ conicProj_weak_duality_smooth hy h.2.1

/-- Extracting the primal KKT component `x = K.proj (A.adjoint ξ + Z)`. -/
theorem IsConicProjKKT.primal_eq_proj {K : ProperCone ℝ X} {A : X →L[ℝ] Y} {b : Y}
    {Z x w : X} {ξ : Y} (h : IsConicProjKKT K A b Z x w ξ) :
    x = K.proj (A.adjoint ξ + Z) :=
  (isConicProjKKT_iff_eq_proj_and_isMinOn_conicDualPhi.mp h).1

/-- Extracting the dual cone KKT component
`w = (ProperCone.innerDual (K : Set X)).proj (-(A.adjoint ξ + Z))`. -/
theorem IsConicProjKKT.dual_eq_proj {K : ProperCone ℝ X} {A : X →L[ℝ] Y} {b : Y}
    {Z x w : X} {ξ : Y} (h : IsConicProjKKT K A b Z x w ξ) :
    w = (ProperCone.innerDual (K : Set X)).proj (-(A.adjoint ξ + Z)) :=
  (isConicProjKKT_iff_eq_proj_and_isMinOn_conicDualPhi.mp h).2.1

/-- Any global minimizer `ξ` of `ProperCone.conicDualPhi K A b Z` produces a full primal–dual KKT
triple, primal optimality, and zero duality gap. -/
theorem isMinOn_conicDualPhi_implies_kkt {K : ProperCone ℝ X} {A : X →L[ℝ] Y} {b : Y} {Z : X}
    {ξ : Y} (hξ : IsMinOn (conicDualPhi K A b Z) Set.univ ξ) :
    IsConicProjKKT K A b Z (K.proj (A.adjoint ξ + Z))
        ((ProperCone.innerDual (K : Set X)).proj (-(A.adjoint ξ + Z))) ξ ∧
      IsMinOn (conicProjObj Z) (K.primalFeasible A b) (K.proj (A.adjoint ξ + Z)) ∧
      conicProjObj Z (K.proj (A.adjoint ξ + Z)) =
        (1 / 2 : ℝ) * ‖Z‖ ^ 2 - conicDualPhi K A b Z ξ := by
  have hkkt : IsConicProjKKT K A b Z (K.proj (A.adjoint ξ + Z))
      ((ProperCone.innerDual (K : Set X)).proj (-(A.adjoint ξ + Z))) ξ :=
    isConicProjKKT_iff_eq_proj_and_isMinOn_conicDualPhi.mpr ⟨rfl, rfl, hξ⟩
  have hgap := (isConicProjKKT_iff_zero_gap.mp hkkt).2.2
  rw [conicDualProjSmooth_proj_eq_conicDualPhi] at hgap
  exact ⟨hkkt, hkkt.isMinOn_primal, hgap⟩

/-- Existence of a KKT triple `(x, w, ξ)` is equivalent to existence of an unconstrained global
minimizer `ξ` of `ProperCone.conicDualPhi K A b Z`. -/
theorem exists_isConicProjKKT_iff_exists_isMinOn_conicDualPhi {K : ProperCone ℝ X} {A : X →L[ℝ] Y}
    {b : Y} {Z : X} :
    (∃ x w ξ, IsConicProjKKT K A b Z x w ξ) ↔ ∃ ξ, IsMinOn (conicDualPhi K A b Z) Set.univ ξ :=
  ⟨fun ⟨_, _, ξ, h⟩ ↦ ⟨ξ, (isConicProjKKT_iff_eq_proj_and_isMinOn_conicDualPhi.mp h).2.2⟩,
    fun ⟨ξ, hξ⟩ ↦ ⟨_, _, ξ, (isMinOn_conicDualPhi_implies_kkt hξ).1⟩⟩

end DualSmoothnessAndKKT

/-! ### Coercivity, sublevel compactness, and Slater dual attainment -/

section CoercivityGeneral
variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Exact primal-anchor decomposition of `ProperCone.conicDualPhi`: whenever `A x₀ = b`,
`conicDualPhi K A b Z ξ` splits into nonnegative distance to `x₀`, nonnegative pairing
`⟪x₀, w⟫`, and a constant depending only on `(x₀, Z)`. -/
theorem conicDualPhi_eq_of_primal (K : ProperCone ℝ X) {A : X →L[ℝ] Y} {b : Y} {x₀ : X}
    (hx₀ : A x₀ = b) (Z : X) (ξ : Y) :
    conicDualPhi K A b Z ξ =
      (1 / 2 : ℝ) * ‖K.proj (A.adjoint ξ + Z) - x₀‖ ^ 2 +
        ⟪x₀, (ProperCone.innerDual (K : Set X)).proj (-(A.adjoint ξ + Z))⟫ +
        (⟪x₀, Z⟫ - (1 / 2 : ℝ) * ‖x₀‖ ^ 2) := by
  set u : X := A.adjoint ξ + Z
  set x : X := K.proj u
  set w : X := (ProperCone.innerDual (K : Set X)).proj (-u)
  have hsub : x - w = u := by
    dsimp [x, w]
    rw [innerDual_proj_neg_eq_neg_polar_proj, sub_neg_eq_add]
    exact K.add_polar_proj_eq_self u
  have hbξ : ⟪b, ξ⟫ = ⟪x₀, x⟫ - ⟪x₀, w⟫ - ⟪x₀, Z⟫ := by
    calc
      ⟪b, ξ⟫ = ⟪A x₀, ξ⟫ := by rw [hx₀]
      _ = ⟪x₀, A.adjoint ξ⟫ := (A.adjoint_inner_right x₀ ξ).symm
      _ = ⟪x₀, x - w - Z⟫ := by rw [hsub]; dsimp [u]; rw [add_sub_cancel_right]
      _ = ⟪x₀, x⟫ - ⟪x₀, w⟫ - ⟪x₀, Z⟫ := by rw [inner_sub_right, inner_sub_right]
  rw [conicDualPhi_def, hbξ, norm_sub_sq_real x x₀, real_inner_comm x x₀]
  ring

/-- Whenever `K.primalFeasible A b` is nonempty, the range of `ProperCone.conicDualPhi K A b Z` is
bounded below. -/
theorem bddBelow_range_conicDualPhi_of_nonempty {K : ProperCone ℝ X} {A : X →L[ℝ] Y} {b : Y}
    (hne : (K.primalFeasible A b).Nonempty) (Z : X) :
    BddBelow (Set.range (conicDualPhi K A b Z)) := by
  obtain ⟨x, hx⟩ := hne
  refine ⟨(1 / 2 : ℝ) * ‖Z‖ ^ 2 - conicProjObj Z x, ?_⟩
  rintro _ ⟨ξ, rfl⟩
  linarith [conicProj_weak_duality (Z := Z) (ξ := ξ) hx]

/-- Banach open-mapping dual coercivity for `ContinuousLinearMap.adjoint`: if `A : X →L[ℝ] Y` is
surjective between Hilbert spaces, then `∃ κ > 0, ∀ ξ : Y, κ * ‖ξ‖ ≤ ‖A.adjoint ξ‖`. -/
theorem exists_pos_mul_norm_le_norm_adjoint_of_surjective {A : X →L[ℝ] Y}
    (hsurj : Function.Surjective A) :
    ∃ κ > 0, ∀ ξ : Y, κ * ‖ξ‖ ≤ ‖A.adjoint ξ‖ := by
  obtain ⟨C, hC, hpre⟩ := A.exists_preimage_norm_le hsurj
  refine ⟨C⁻¹, inv_pos.mpr hC, fun ξ ↦ ?_⟩
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp
  · obtain ⟨x, hxA, hxn⟩ := hpre ξ
    have hsq : ‖ξ‖ ^ 2 ≤ C * ‖ξ‖ * ‖A.adjoint ξ‖ := by
      calc
        ‖ξ‖ ^ 2 = ⟪ξ, ξ⟫ := (real_inner_self_eq_norm_sq ξ).symm
        _ = ⟪A x, ξ⟫ := by rw [hxA]
        _ = ⟪x, A.adjoint ξ⟫ := (A.adjoint_inner_right x ξ).symm
        _ ≤ ‖x‖ * ‖A.adjoint ξ‖ := real_inner_le_norm x (A.adjoint ξ)
        _ ≤ (C * ‖ξ‖) * ‖A.adjoint ξ‖ := mul_le_mul_of_nonneg_right hxn (norm_nonneg _)
        _ = C * ‖ξ‖ * ‖A.adjoint ξ‖ := by ring
    have hpos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
    have hmul : ‖ξ‖ ≤ C * ‖A.adjoint ξ‖ := le_of_mul_le_mul_left (by nlinarith) hpos
    exact (inv_mul_le_iff₀ hC).mpr hmul

/-- Linear coercive lower bound for `ProperCone.conicDualPhi` under `K.HasPrimalSlater A b` and
`Function.Surjective A` over arbitrary complete real Hilbert spaces `X` and `Y`. -/
theorem exists_coercive_bound_conicDualPhi_of_hasPrimalSlater {K : ProperCone ℝ X}
    {A : X →L[ℝ] Y} {b : Y} (hS : K.HasPrimalSlater A b) (hsurj : Function.Surjective A)
    (Z : X) :
    ∃ α β : ℝ, 0 < α ∧ ∀ ξ : Y, α * ‖ξ‖ - β ≤ conicDualPhi K A b Z ξ := by
  obtain ⟨x₀, hx₀_int, hx₀_A⟩ := hS
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx₀_int)
  obtain ⟨κ, hκ, hcoerc⟩ := exists_pos_mul_norm_le_norm_adjoint_of_surjective hsurj
  have hdual_cone : ∀ w ∈ ProperCone.innerDual (K : Set X), (r / 2) * ‖w‖ ≤ ⟪x₀, w⟫ := by
    intro w hw
    rcases eq_or_ne w 0 with rfl | hw0
    · simp
    · have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw0
      let t : ℝ := r / (2 * ‖w‖)
      have ht : 0 < t := by positivity
      have hmem : x₀ - t • w ∈ K := hball (by
        rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
          Real.norm_of_nonneg ht.le]
        have htw : t * ‖w‖ = r / 2 := by dsimp [t]; field_simp
        linarith)
      have hnonneg : 0 ≤ ⟪x₀ - t • w, w⟫ := hw hmem
      rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real,
        real_inner_self_eq_norm_sq] at hnonneg
      have htw : t * ‖w‖ ^ 2 = (r / 2) * ‖w‖ := by dsimp [t]; field_simp
      linarith
  let C₀ : ℝ := ⟪x₀, Z⟫ - (1 / 2 : ℝ) * ‖x₀‖ ^ 2
  refine ⟨(r / 2) * κ, r ^ 2 / 8 + (r / 2) * ‖Z - x₀‖ - C₀, by positivity, fun ξ ↦ ?_⟩
  set u : X := A.adjoint ξ + Z
  set x : X := K.proj u
  set w : X := (ProperCone.innerDual (K : Set X)).proj (-u)
  have heq := conicDualPhi_eq_of_primal K hx₀_A Z ξ
  have hxw_eq : x - w = u := by
    dsimp [x, w]
    rw [innerDual_proj_neg_eq_neg_polar_proj, sub_neg_eq_add]
    exact K.add_polar_proj_eq_self u
  have hquad : (r / 2) * ‖x - x₀‖ - r ^ 2 / 8 ≤ (1 / 2 : ℝ) * ‖x - x₀‖ ^ 2 := by
    nlinarith [sq_nonneg (‖x - x₀‖ - r / 2)]
  have hw_bd : (r / 2) * ‖w‖ ≤ ⟪x₀, w⟫ :=
    hdual_cone w ((ProperCone.innerDual (K : Set X)).proj_mem _)
  have htri : κ * ‖ξ‖ - ‖Z - x₀‖ ≤ ‖x - x₀‖ + ‖w‖ := by
    have hdiff : A.adjoint ξ = (x - x₀) - w - (Z - x₀) := by
      rw [← add_sub_cancel_right (A.adjoint ξ) Z, ← show u = A.adjoint ξ + Z from rfl, ← hxw_eq]
      abel
    have hnorm : ‖A.adjoint ξ‖ ≤ ‖x - x₀‖ + ‖w‖ + ‖Z - x₀‖ := by
      have h1 : ‖A.adjoint ξ‖ = ‖((x - x₀) - w) - (Z - x₀)‖ := by rw [hdiff]
      linarith [h1, norm_sub_le ((x - x₀) - w) (Z - x₀), norm_sub_le (x - x₀) w]
    linarith [hcoerc ξ]
  have hr2 : 0 ≤ r / 2 := by positivity
  have hstep := mul_le_mul_of_nonneg_left htri hr2
  change conicDualPhi K A b Z ξ =
    (1 / 2 : ℝ) * ‖x - x₀‖ ^ 2 + ⟪x₀, w⟫ + (⟪x₀, Z⟫ - (1 / 2 : ℝ) * ‖x₀‖ ^ 2) at heq
  dsimp [C₀]
  rw [heq]
  linarith

/-- Under `K.HasPrimalSlater A b` and `Function.Surjective A`, every sublevel set of
`ProperCone.conicDualPhi K A b Z` is bounded in `Y` (over arbitrary Hilbert spaces `X`, `Y`). -/
theorem isBounded_sublevel_conicDualPhi_of_hasPrimalSlater {K : ProperCone ℝ X} {A : X →L[ℝ] Y}
    {b : Y} (hS : K.HasPrimalSlater A b) (hsurj : Function.Surjective A) (Z : X) (c : ℝ) :
    Bornology.IsBounded {ξ : Y | conicDualPhi K A b Z ξ ≤ c} := by
  obtain ⟨α, β, hα, hcoerc⟩ := exists_coercive_bound_conicDualPhi_of_hasPrimalSlater hS hsurj Z
  rw [Metric.isBounded_iff_subset_closedBall (0 : Y)]
  refine ⟨(max c (-β) + β) / α, fun ξ hξ ↦ ?_⟩
  rw [Set.mem_ofPred_eq] at hξ
  rw [Metric.mem_closedBall, dist_zero_right, le_div_iff₀ hα, mul_comm]
  have hmax : c ≤ max c (-β) := le_max_left _ _
  linarith [hcoerc ξ]

end CoercivityGeneral

section CoercivityFiniteDimY
variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]

/-- When `Y` is finite-dimensional, `A : X →L[ℝ] Y` is surjective if and only if `A.adjoint` is
injective. -/
theorem surjective_iff_injective_adjoint {A : X →L[ℝ] Y} :
    Function.Surjective A ↔ Function.Injective A.adjoint := by
  constructor
  · intro hsurj ξ₁ ξ₂ heq
    have h0 : A.adjoint (ξ₁ - ξ₂) = 0 := by rw [map_sub, heq, sub_self]
    obtain ⟨x, hx⟩ := hsurj (ξ₁ - ξ₂)
    have hsq : ‖ξ₁ - ξ₂‖ ^ 2 = 0 := by
      calc
        ‖ξ₁ - ξ₂‖ ^ 2 = ⟪ξ₁ - ξ₂, ξ₁ - ξ₂⟫ := (real_inner_self_eq_norm_sq _).symm
        _ = ⟪A x, ξ₁ - ξ₂⟫ := by rw [hx]
        _ = ⟪x, A.adjoint (ξ₁ - ξ₂)⟫ := (A.adjoint_inner_right x _).symm
        _ = 0 := by rw [h0, inner_zero_right]
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
  · intro hinj
    change Function.Surjective A.toLinearMap
    rw [← LinearMap.range_eq_top]
    by_contra hne
    let R : Submodule ℝ Y := LinearMap.range A.toLinearMap
    have hR : Rᗮ ≠ ⊥ := by rw [ne_eq, Submodule.orthogonal_eq_bot_iff]; exact hne
    obtain ⟨y, hyR, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hR
    have hadj0 : A.adjoint y = 0 := by
      have hself : ⟪A.adjoint y, A.adjoint y⟫ = 0 := by
        rw [A.adjoint_inner_right (A.adjoint y) y, real_inner_comm]
        exact (Submodule.mem_orthogonal' R y).mp hyR (A (A.adjoint y)) ⟨A.adjoint y, rfl⟩
      exact real_inner_self_nonpos.mp hself.le
    exact hy0 (hinj (hadj0.trans (map_zero A.adjoint).symm))

/-- When `Y` is finite-dimensional, `A.comp A.adjoint : Y →L[ℝ] Y` is surjective if and only if
`A` is surjective. -/
theorem surjective_comp_adjoint_iff_surjective {A : X →L[ℝ] Y} :
    Function.Surjective (A.comp A.adjoint) ↔ Function.Surjective A := by
  constructor
  · intro h y
    obtain ⟨ξ, hξ⟩ := h y
    exact ⟨A.adjoint ξ, hξ⟩
  · intro hsurj
    have hinj : Function.Injective (A.comp A.adjoint).toLinearMap := by
      rw [injective_iff_map_eq_zero]
      intro ξ hξ
      have hcomp : A (A.adjoint ξ) = 0 := hξ
      have hsq : ‖A.adjoint ξ‖ ^ 2 = 0 := by
        calc
          ‖A.adjoint ξ‖ ^ 2 = ⟪A.adjoint ξ, A.adjoint ξ⟫ := (real_inner_self_eq_norm_sq _).symm
          _ = ⟪A (A.adjoint ξ), ξ⟫ := A.adjoint_inner_right (A.adjoint ξ) ξ
          _ = ⟪0, ξ⟫ := by rw [hcomp]
          _ = 0 := inner_zero_left ξ
      exact surjective_iff_injective_adjoint.mp hsurj
        ((norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)).trans (map_zero A.adjoint).symm)
    exact LinearMap.injective_iff_surjective.mp hinj

/-- When `Y` is finite-dimensional, `A.comp A.adjoint : Y →L[ℝ] Y` is bijective if and only if
`A` is surjective. -/
theorem bijective_comp_adjoint_iff_surjective {A : X →L[ℝ] Y} :
    Function.Bijective (A.comp A.adjoint) ↔ Function.Surjective A := by
  rw [← surjective_comp_adjoint_iff_surjective]
  exact ⟨fun h ↦ h.2, fun h ↦
    ⟨LinearMap.injective_iff_surjective.mpr h, h⟩⟩

/-- When `Y` is finite-dimensional, `K.HasPrimalSlater A b` and `Function.Surjective A` imply
compactness of every sublevel set `{ξ : Y | conicDualPhi K A b Z ξ ≤ c}`. -/
theorem isCompact_sublevel_conicDualPhi_of_hasPrimalSlater {K : ProperCone ℝ X} {A : X →L[ℝ] Y}
    {b : Y} (hS : K.HasPrimalSlater A b) (hsurj : Function.Surjective A) (Z : X) (c : ℝ) :
    IsCompact {ξ : Y | conicDualPhi K A b Z ξ ≤ c} :=
  Metric.isCompact_of_isClosed_isBounded
    (isClosed_le (continuous_conicDualPhi K A b Z) continuous_const)
    (isBounded_sublevel_conicDualPhi_of_hasPrimalSlater hS hsurj Z c)

/-- Under `K.HasPrimalSlater A b` and `Function.Surjective A` (with `Y` finite-dimensional),
`ProperCone.conicDualPhi K A b Z` attains a global minimizer on `Y`. -/
theorem exists_isMinOn_conicDualPhi_of_hasPrimalSlater {K : ProperCone ℝ X} {A : X →L[ℝ] Y}
    {b : Y} (hS : K.HasPrimalSlater A b) (hsurj : Function.Surjective A) (Z : X) :
    ∃ ξStar : Y, IsMinOn (conicDualPhi K A b Z) Set.univ ξStar := by
  let S : Set Y := {ξ : Y | conicDualPhi K A b Z ξ ≤ conicDualPhi K A b Z 0}
  obtain ⟨ξStar, _, hξ_min⟩ :=
    (isCompact_sublevel_conicDualPhi_of_hasPrimalSlater hS hsurj Z
      (conicDualPhi K A b Z 0)).exists_isMinOn
      ⟨0, show conicDualPhi K A b Z 0 ≤ conicDualPhi K A b Z 0 from le_rfl⟩
      (continuous_conicDualPhi K A b Z).continuousOn
  refine ⟨ξStar, fun ξ _ ↦ ?_⟩
  by_cases hξ : ξ ∈ S
  · exact hξ_min hξ
  · have h0S : (0 : Y) ∈ S := show conicDualPhi K A b Z 0 ≤ conicDualPhi K A b Z 0 from le_rfl
    exact (hξ_min h0S).trans (lt_of_not_ge hξ).le

/-- Under `K.HasPrimalSlater A b` and `Function.Surjective A` (with `Y` finite-dimensional), there
exists a KKT triple `(x, w, ξ)` for conic best approximation. -/
theorem exists_isConicProjKKT_of_hasPrimalSlater {K : ProperCone ℝ X} {A : X →L[ℝ] Y} {b : Y}
    (hS : K.HasPrimalSlater A b) (hsurj : Function.Surjective A) (Z : X) :
    ∃ x w ξ, IsConicProjKKT K A b Z x w ξ :=
  exists_isConicProjKKT_iff_exists_isMinOn_conicDualPhi.mpr
    (exists_isMinOn_conicDualPhi_of_hasPrimalSlater hS hsurj Z)

/-- Strong zero-gap duality and primal-dual attainment under `K.HasPrimalSlater A b` and
`Function.Surjective A` (with `Y` finite-dimensional). -/
theorem conicProj_strong_duality_of_hasPrimalSlater {K : ProperCone ℝ X} {A : X →L[ℝ] Y} {b : Y}
    (hS : K.HasPrimalSlater A b) (hsurj : Function.Surjective A) (Z : X) :
    ∃ x ξ, x ∈ K.primalFeasible A b ∧ IsMinOn (conicProjObj Z) (K.primalFeasible A b) x ∧
      IsMinOn (conicDualPhi K A b Z) Set.univ ξ ∧
      conicProjObj Z x = (1 / 2 : ℝ) * ‖Z‖ ^ 2 - conicDualPhi K A b Z ξ := by
  obtain ⟨ξ, hξ⟩ := exists_isMinOn_conicDualPhi_of_hasPrimalSlater hS hsurj Z
  obtain ⟨hkkt, hmin, hgap⟩ := isMinOn_conicDualPhi_implies_kkt hξ
  exact ⟨K.proj (A.adjoint ξ + Z), ξ, hkkt.1, hmin, hξ, hgap⟩

end CoercivityFiniteDimY

/-! ### Nontrivial positive and sharpness witnesses -/

section Witnesses

/-- Coordinate-sum continuous linear functional `(x₀, x₁) ↦ x₀ + x₁` on `ℝ²`. -/
noncomputable def witnessSumCLM : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  innerSL ℝ (!₂[1, 1] : EuclideanSpace ℝ (Fin 2))

/-- Definitional formula for `ProperCone.witnessSumCLM`. -/
lemma witnessSumCLM_def :
    witnessSumCLM = innerSL ℝ (!₂[1, 1] : EuclideanSpace ℝ (Fin 2)) := rfl

/-- Evaluation formula `witnessSumCLM x = x.ofLp 0 + x.ofLp 1`. -/
@[simp, grind =] lemma witnessSumCLM_apply (x : EuclideanSpace ℝ (Fin 2)) :
    witnessSumCLM x = x.ofLp 0 + x.ofLp 1 := by
  simp [witnessSumCLM_def, PiLp.inner_apply, Fin.sum_univ_two]

/-- Adjoint formula `witnessSumCLM.adjoint ξ = ξ • !₂[1, 1]`. -/
@[simp] lemma adjoint_witnessSumCLM (ξ : ℝ) :
    witnessSumCLM.adjoint ξ = ξ • (!₂[1, 1] : EuclideanSpace ℝ (Fin 2)) := by
  apply ext_inner_left ℝ
  intro x
  rw [ContinuousLinearMap.adjoint_inner_right]
  simp [witnessSumCLM_apply, inner_smul_right, PiLp.inner_apply, Fin.sum_univ_two]

private lemma witnessSumCLM_surjective : Function.Surjective witnessSumCLM := fun y ↦
  ⟨!₂[y, 0], by simp⟩

private lemma hasPrimalSlater_nonnegOrthant_witnessSumCLM :
    (nonnegOrthant (Fin 2)).HasPrimalSlater witnessSumCLM 1 := by
  refine ⟨!₂[1 / 2, 1 / 2], ?_, by simp; norm_num⟩
  rw [mem_interior_nonnegOrthant_iff, Fin.forall_fin_two]
  norm_num

private lemma conicDualPhi_witnessSumCLM_eval (ξ : ℝ) :
    conicDualPhi (nonnegOrthant (Fin 2)) witnessSumCLM 1 !₂[2, 0] ξ =
      (1 / 2 : ℝ) * (max (ξ + 2) 0 ^ 2 + max ξ 0 ^ 2) - ξ := by
  rw [conicDualPhi_def, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [adjoint_witnessSumCLM, nonnegOrthant_proj_apply, WithLp.ofLp_add, Pi.add_apply,
    WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, mul_one, Real.norm_eq_abs, sq_abs, Real.inner_apply, one_mul,
    add_zero]

/-- Positive active-boundary KKT witness on `nonnegOrthant (Fin 2)` together with negative
checks refuting non-optimal dual candidates and zero-slack KKT triples. -/
theorem exists_conicProj_kkt_witness_fin_two :
    (nonnegOrthant (Fin 2)).HasPrimalSlater witnessSumCLM 1 ∧
      Function.Surjective witnessSumCLM ∧
      IsConicProjKKT (nonnegOrthant (Fin 2)) witnessSumCLM 1 !₂[2, 0] !₂[1, 0] !₂[0, 1] (-1) ∧
      IsMinOn (conicDualPhi (nonnegOrthant (Fin 2)) witnessSumCLM 1 !₂[2, 0]) Set.univ (-1) ∧
      ¬ IsMinOn (conicDualPhi (nonnegOrthant (Fin 2)) witnessSumCLM 1 !₂[2, 0]) Set.univ 0 ∧
      ¬ IsConicProjKKT (nonnegOrthant (Fin 2)) witnessSumCLM 1 !₂[2, 0] !₂[1, 0] 0 (-1) := by
  have hkkt : IsConicProjKKT (nonnegOrthant (Fin 2)) witnessSumCLM 1
      !₂[2, 0] !₂[1, 0] !₂[0, 1] (-1) := by
    refine ⟨⟨fun i ↦ by fin_cases i <;> norm_num, by simp⟩, ?_, ?_, ?_⟩
    · rw [(isSelfDual_nonnegOrthant (Fin 2)).innerDual_eq, mem_nonnegOrthant_iff,
        Fin.forall_fin_two]
      norm_num
    · simp [PiLp.inner_apply, Fin.sum_univ_two]
    · ext i
      fin_cases i
      · simp; norm_num
      · simp
  have hmin : IsMinOn (conicDualPhi (nonnegOrthant (Fin 2)) witnessSumCLM 1 !₂[2, 0])
      Set.univ (-1) :=
    (isConicProjKKT_iff_eq_proj_and_isMinOn_conicDualPhi.mp hkkt).2.2
  have hnot_min : ¬ IsMinOn (conicDualPhi (nonnegOrthant (Fin 2)) witnessSumCLM 1 !₂[2, 0])
      Set.univ 0 := by
    intro h0
    have hle : conicDualPhi (nonnegOrthant (Fin 2)) witnessSumCLM 1 !₂[2, 0] 0 ≤
        conicDualPhi (nonnegOrthant (Fin 2)) witnessSumCLM 1 !₂[2, 0] (-1) := h0 (Set.mem_univ _)
    rw [conicDualPhi_witnessSumCLM_eval, conicDualPhi_witnessSumCLM_eval] at hle
    norm_num at hle
  have hnot_kkt : ¬ IsConicProjKKT (nonnegOrthant (Fin 2)) witnessSumCLM 1
      !₂[2, 0] !₂[1, 0] 0 (-1) := by
    intro h0
    have hc := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 1) h0.2.2.2
    simp at hc
  exact ⟨hasPrimalSlater_nonnegOrthant_witnessSumCLM, witnessSumCLM_surjective, hkkt, hmin,
    hnot_min, hnot_kkt⟩

/-- Sharpness witness for surjectivity in `isCompact_sublevel_conicDualPhi_of_hasPrimalSlater`:
with `A = planarCoordZeroProj`, primal Slater holds while `A` is not surjective, dual optima are
non-unique (`!₂[-1, 0] ≠ !₂[-1, 1]`), and the optimal sublevel set fails to be compact. -/
theorem not_surjective_nonunique_dual_and_unbounded_sublevel_fin_two :
    (nonnegOrthant (Fin 2)).HasPrimalSlater planarCoordZeroProj !₂[1, 0] ∧
      ¬ Function.Surjective planarCoordZeroProj ∧
      IsMinOn (conicDualPhi (nonnegOrthant (Fin 2)) planarCoordZeroProj !₂[1, 0] !₂[2, 0])
        Set.univ !₂[-1, 0] ∧
      IsMinOn (conicDualPhi (nonnegOrthant (Fin 2)) planarCoordZeroProj !₂[1, 0] !₂[2, 0])
        Set.univ !₂[-1, 1] ∧
      (!₂[-1, 0] : EuclideanSpace ℝ (Fin 2)) ≠ !₂[-1, 1] ∧
      ¬ IsCompact {ξ : EuclideanSpace ℝ (Fin 2) |
        conicDualPhi (nonnegOrthant (Fin 2)) planarCoordZeroProj !₂[1, 0] !₂[2, 0] ξ ≤
          conicDualPhi (nonnegOrthant (Fin 2))
            planarCoordZeroProj !₂[1, 0] !₂[2, 0] !₂[-1, 0]} := by
  have hS : (nonnegOrthant (Fin 2)).HasPrimalSlater planarCoordZeroProj !₂[1, 0] :=
    hasPrimalSlater_and_hasDualSlater_and_kkt_nonnegOrthant.1
  have hnot_surj : ¬ Function.Surjective planarCoordZeroProj := fun hs ↦ by
    obtain ⟨x, hx⟩ := hs !₂[0, 1]
    have hc := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 1) hx
    simp [planarCoordZeroProj_apply] at hc
  have hmin_line : ∀ t : ℝ, IsMinOn (conicDualPhi (nonnegOrthant (Fin 2)) planarCoordZeroProj
      !₂[1, 0] !₂[2, 0]) Set.univ !₂[-1, t] := fun t ↦ by
    rw [isMinOn_conicDualPhi_iff_apply_proj_eq]
    ext i
    fin_cases i
    · simp [planarCoordZeroProj_apply, adjoint_planarCoordZeroProj]
      norm_num
    · simp [planarCoordZeroProj_apply]
  have hne : (!₂[-1, 0] : EuclideanSpace ℝ (Fin 2)) ≠ !₂[-1, 1] := fun h ↦ by
    have hc := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 1) h
    norm_num at hc
  have hnot_comp : ¬ IsCompact {ξ : EuclideanSpace ℝ (Fin 2) |
      conicDualPhi (nonnegOrthant (Fin 2)) planarCoordZeroProj !₂[1, 0] !₂[2, 0] ξ ≤
        conicDualPhi (nonnegOrthant (Fin 2))
          planarCoordZeroProj !₂[1, 0] !₂[2, 0] !₂[-1, 0]} := by
    intro hcomp
    obtain ⟨R, hR⟩ := hcomp.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin 2))
    let t : ℝ := max R 0 + 1
    have hmem : (!₂[-1, t] : EuclideanSpace ℝ (Fin 2)) ∈ {ξ : EuclideanSpace ℝ (Fin 2) |
        conicDualPhi (nonnegOrthant (Fin 2)) planarCoordZeroProj !₂[1, 0] !₂[2, 0] ξ ≤
          conicDualPhi (nonnegOrthant (Fin 2))
            planarCoordZeroProj !₂[1, 0] !₂[2, 0] !₂[-1, 0]} := by
      rw [Set.mem_ofPred_eq]
      exact hmin_line t (Set.mem_univ !₂[-1, 0])
    have hball := hR hmem
    rw [Metric.mem_closedBall, dist_zero_right] at hball
    have ht_le : |t| ≤ ‖(!₂[-1, t] : EuclideanSpace ℝ (Fin 2))‖ := by
      have hcomp_le := PiLp.norm_apply_le (!₂[-1, t] : EuclideanSpace ℝ (Fin 2)) 1
      simpa [Real.norm_eq_abs] using hcomp_le
    have hR0 : t ≤ R := (le_abs_self t).trans (ht_le.trans hball)
    dsimp [t] at hR0
    linarith [le_max_left R 0]
  exact ⟨hS, hnot_surj, hmin_line 0, hmin_line 1, hne, hnot_comp⟩

/-- Polyhedral sharpness witness for primal Slater: with coordinate projection `x ↦ x.ofLp 0` on
`nonnegOrthant (Fin 2)` and `b = 0`, `A` is surjective and the primal feasible set is nonempty,
yet `HasPrimalSlater` fails and the `0`-sublevel of `conicDualPhi` is non-compact. -/
theorem not_hasPrimalSlater_unbounded_sublevel_fin_two :
    let A : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := innerSL ℝ (!₂[1, 0] : EuclideanSpace ℝ (Fin 2))
    Function.Surjective A ∧
      ((nonnegOrthant (Fin 2)).primalFeasible A 0).Nonempty ∧
      ¬ (nonnegOrthant (Fin 2)).HasPrimalSlater A 0 ∧
      ¬ IsCompact {ξ : ℝ | conicDualPhi (nonnegOrthant (Fin 2)) A 0 !₂[-1, 0] ξ ≤ 0} := by
  let A : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := innerSL ℝ (!₂[1, 0] : EuclideanSpace ℝ (Fin 2))
  have hsurj : Function.Surjective A := fun y ↦
    ⟨!₂[y, 0], by simp [A, PiLp.inner_apply, Fin.sum_univ_two]⟩
  have hne : ((nonnegOrthant (Fin 2)).primalFeasible A 0).Nonempty :=
    ⟨0, (nonnegOrthant (Fin 2)).zero_mem, map_zero A⟩
  have hnotS : ¬ (nonnegOrthant (Fin 2)).HasPrimalSlater A 0 := by
    rintro ⟨x, hx_int, hxA⟩
    have hx0 : 0 < x.ofLp 0 := (mem_interior_nonnegOrthant_iff.mp hx_int) 0
    have hxA0 : x.ofLp 0 = 0 := by simpa [A, PiLp.inner_apply, Fin.sum_univ_two] using hxA
    linarith
  have hadj : ∀ ξ : ℝ, A.adjoint ξ = ξ • (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) := fun ξ ↦ by
    apply ext_inner_left ℝ; intro x
    rw [ContinuousLinearMap.adjoint_inner_right]
    simp [A, PiLp.inner_apply, Fin.sum_univ_two, inner_smul_right, mul_comm]
  have hnot_comp :
      ¬ IsCompact {ξ : ℝ | conicDualPhi (nonnegOrthant (Fin 2)) A 0 !₂[-1, 0] ξ ≤ 0} := by
    intro hcomp
    obtain ⟨R, hR⟩ := hcomp.isBounded.subset_closedBall (0 : ℝ)
    let ξ : ℝ := -(max R 0 + 1)
    have hle0 : conicDualPhi (nonnegOrthant (Fin 2)) A 0 !₂[-1, 0] ξ ≤ 0 := by
      rw [conicDualPhi_def, hadj, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [nonnegOrthant_proj_apply, WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_smul,
        Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, mul_one, mul_zero, add_zero, max_self, Real.norm_eq_abs, sq_abs,
        inner_zero_left, sub_zero]
      have hξ_le : ξ + -1 ≤ 0 := by dsimp [ξ]; linarith [le_max_right R 0]
      rw [max_eq_right hξ_le]
      norm_num
    have hball := hR hle0
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hball
    have hbd : -ξ ≤ R := (neg_le_abs ξ).trans hball
    dsimp [ξ] at hbd
    linarith [le_max_left R 0]
  exact ⟨hsurj, hne, hnotS, hnot_comp⟩

/-- Continuous linear functional `(t, (x₀, x₁)) ↦ t - x₀` on `WithLp 2 (ℝ × ℝ²)`. -/
noncomputable def socpDualGapCLM : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)) →L[ℝ] ℝ :=
  innerSL ℝ (WithLp.toLp 2 ((1 : ℝ), (!₂[-1, 0] : EuclideanSpace ℝ (Fin 2))))

/-- Definitional formula for `ProperCone.socpDualGapCLM`. -/
lemma socpDualGapCLM_def :
    socpDualGapCLM =
      innerSL ℝ (WithLp.toLp 2 ((1 : ℝ), (!₂[-1, 0] : EuclideanSpace ℝ (Fin 2)))) := rfl

/-- Evaluation formula `socpDualGapCLM z = z.fst - z.snd.ofLp 0`. -/
@[simp, grind =] lemma socpDualGapCLM_apply (z : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2))) :
    socpDualGapCLM z = z.fst - z.snd.ofLp 0 := by
  simp [socpDualGapCLM_def, WithLp.prod_inner_apply, PiLp.inner_apply, Fin.sum_univ_two]
  ring

/-- Adjoint formula `socpDualGapCLM.adjoint ξ = ξ • (1, !₂[-1, 0])`. -/
@[simp] lemma adjoint_socpDualGapCLM (ξ : ℝ) :
    socpDualGapCLM.adjoint ξ =
      ξ • WithLp.toLp 2 ((1 : ℝ), (!₂[-1, 0] : EuclideanSpace ℝ (Fin 2))) := by
  apply ext_inner_left ℝ
  intro z
  rw [ContinuousLinearMap.adjoint_inner_right, socpDualGapCLM_apply, Real.inner_apply,
    inner_smul_right, WithLp.prod_inner_apply, PiLp.inner_apply, Fin.sum_univ_two]
  simp only [Real.inner_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    mul_zero, add_zero]
  change (z.ofLp.1 - z.ofLp.2.ofLp 0) * ξ = ξ * (z.ofLp.1 * 1 + z.ofLp.2.ofLp 0 * -1)
  ring

/-- Sharpness witness showing dual attainment fails completely without Slater on a non-polyhedral
Lorentz cone: on `secondOrderCone (EuclideanSpace ℝ (Fin 2))` with `A = socpDualGapCLM`, `b = 0`,
and `Z = (0, !₂[0, 1])`, `A` is surjective and the primal feasible set is nonempty, yet
`HasPrimalSlater` fails and `conicDualPhi` admits no global minimizer on `ℝ`. -/
theorem not_hasPrimalSlater_unattained_conicDualPhi_socp :
    let K := secondOrderCone (EuclideanSpace ℝ (Fin 2))
    let Z : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)) := WithLp.toLp 2 ((0 : ℝ), !₂[0, 1])
    Function.Surjective socpDualGapCLM ∧
      (K.primalFeasible socpDualGapCLM 0).Nonempty ∧
      ¬ K.HasPrimalSlater socpDualGapCLM 0 ∧
      ¬ ∃ ξ : ℝ, IsMinOn (conicDualPhi K socpDualGapCLM 0 Z) Set.univ ξ := by
  let K := secondOrderCone (EuclideanSpace ℝ (Fin 2))
  let Z : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)) := WithLp.toLp 2 ((0 : ℝ), !₂[0, 1])
  have hsurj : Function.Surjective socpDualGapCLM := fun y ↦
    ⟨WithLp.toLp 2 (y, 0), by simp⟩
  have hne : (K.primalFeasible socpDualGapCLM 0).Nonempty := ⟨0, K.zero_mem, map_zero _⟩
  have hnotS : ¬ K.HasPrimalSlater socpDualGapCLM 0 := by
    rintro ⟨z, hz_int, hzA⟩
    rw [mem_interior_secondOrderCone_iff] at hz_int
    have hx0 : z.snd.ofLp 0 ≤ ‖z.snd‖ := by
      have hle := PiLp.norm_apply_le z.snd 0
      exact (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hle)
    have hzA0 : z.fst - z.snd.ofLp 0 = 0 := by simpa using hzA
    linarith
  have hno_min : ¬ ∃ ξ : ℝ, IsMinOn (conicDualPhi K socpDualGapCLM 0 Z) Set.univ ξ := by
    rintro ⟨ξ, hξ⟩
    rw [isMinOn_conicDualPhi_iff_apply_proj_eq] at hξ
    let u : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)) := socpDualGapCLM.adjoint ξ + Z
    let p : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)) := K.proj u
    have hp_mem : p ∈ K := K.proj_mem u
    have hpA : p.fst - p.snd.ofLp 0 = 0 := by simpa [p, u] using hξ
    have hp_sq : p.snd.ofLp 0 ^ 2 + p.snd.ofLp 1 ^ 2 ≤ p.fst ^ 2 := by
      have hle := mem_secondOrderCone_iff.mp hp_mem
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hle 2
      rwa [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs,
        sq_abs, sq_abs] at hsq
    have hp1_sq : p.snd.ofLp 1 ^ 2 ≤ 0 := by
      have hfst_eq : p.fst = p.snd.ofLp 0 := sub_eq_zero.mp hpA
      rw [hfst_eq] at hp_sq
      linarith
    have hp1 : p.snd.ofLp 1 = 0 :=
      sq_eq_zero_iff.mp (le_antisymm hp1_sq (sq_nonneg _))
    have hup : ⟪u, p⟫ = 0 := by
      have hfst_eq : p.fst = p.snd.ofLp 0 := sub_eq_zero.mp hpA
      have hu_fst : u.fst = ξ := by simp [u, Z]
      have hu_snd0 : u.snd.ofLp 0 = -ξ := by simp [u, Z]
      have hu_snd1 : u.snd.ofLp 1 = 1 := by simp [u, Z]
      rw [WithLp.prod_inner_apply, PiLp.inner_apply, Fin.sum_univ_two]
      simp only [Real.inner_apply]
      change u.fst * p.fst + (u.snd.ofLp 0 * p.snd.ofLp 0 + u.snd.ofLp 1 * p.snd.ofLp 1) = 0
      rw [hu_fst, hu_snd0, hu_snd1, hfst_eq, hp1]
      ring
    have horth : ⟪u - p, p⟫ = 0 := K.inner_sub_proj_self u
    rw [inner_sub_left, hup, zero_sub, neg_eq_zero, real_inner_self_eq_norm_sq, sq_eq_zero_iff,
      norm_eq_zero] at horth
    have hpol : u ∈ K.polar := by
      have hsp := K.sub_proj_mem_polar u
      rwa [show K.proj u = p from rfl, horth, sub_zero] at hsp
    have hneg_mem : -u ∈ K := by
      dsimp [K]
      rw [← (isSelfDual_secondOrderCone (E := EuclideanSpace ℝ (Fin 2))).innerDual_eq]
      exact mem_polar_iff_neg_mem_innerDual.mp hpol
    have hneg_sq : ‖(-u).snd‖ ^ 2 ≤ (-u).fst ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (mem_secondOrderCone_iff.mp hneg_mem) 2
    have hneg_fst : (-u).fst = -ξ := by simp [u, Z]
    have hneg_snd0 : (-u).snd.ofLp 0 = ξ := by simp [u, Z]
    have hneg_snd1 : (-u).snd.ofLp 1 = -1 := by simp [u, Z]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs,
      sq_abs, sq_abs, hneg_snd0, hneg_snd1, hneg_fst] at hneg_sq
    linarith
  exact ⟨hsurj, hne, hnotS, hno_min⟩

end Witnesses

end ProperCone
