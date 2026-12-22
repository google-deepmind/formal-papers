module

public import PaperLib.Analysis.NonlinearPotentialPDE.PLaplacian.Variational
public import TauCeti.Analysis.Sobolev.W1p.Restriction

import PaperLib.Analysis.Sobolev.Duality.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.Quasiconvex
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.Analysis.Sobolev.Poincare.W1p0
import TauCeti.Analysis.Sobolev.Poincare.Wirtinger.W1p
import TauCeti.Analysis.Sobolev.W1p.MeasurePreserving
import TauCeti.Analysis.Variational.DirectMethod
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Weighted `p`-Dirichlet Energy, Direct Method with Extreme Conductors, and Monotonicity

This module develops the variational theory of the weighted `p`-conductivity equation
`-\mathrm{div}(\sigma |\nabla u|^{p-2} \nabla u) = 0` on `TauCeti.W1p m Ω p` (`1 < p < ∞`),
including extreme-conductor regions (`D_∞` and `D_0`), and establishes pointwise and integral
two-sided monotonicity inequalities.

## Main declarations

* `PaperLib.PDE.weightedPEnergy`, `PaperLib.PDE.weightedPDirichletEnergy`,
  `PaperLib.PDE.weightedPLaplacePairing`, `PaperLib.PDE.ennWeightedPEnergy`,
  `PaperLib.PDE.ennWeightedPEnergy_eq_ofReal_weightedPEnergy`,
  `PaperLib.PDE.ennWeightedPEnergy_lt_top_imp_gradient_ae_eq_zero_on_infty`,
  `PaperLib.PDE.integrable_weighted_norm_rpow`,
  `PaperLib.PDE.integrable_weighted_inner_pLaplaceVec`,
  `PaperLib.PDE.continuous_weightedPEnergy`, `PaperLib.PDE.convexOn_univ_weightedPEnergy`,
  `PaperLib.PDE.hasDerivAt_weightedPDirichletEnergy_line`.
* `PaperLib.PDE.exists_supportsPPoincare_of_isBounded`,
  `PaperLib.PDE.admissibleZeroGradOn`, `PaperLib.PDE.isClosed_admissibleZeroGradOn`,
  `PaperLib.PDE.convex_admissibleZeroGradOn`, `PaperLib.PDE.IsWeakWeightedPLaplaceDirichletSol`,
  `PaperLib.PDE.hasBoundedSublevelsOn_weightedPEnergy_zeroGradOn`,
  `PaperLib.PDE.isMinOn_weightedPEnergy_iff_pairing_eq_zero`,
  `PaperLib.PDE.eq_of_isMinOn_weightedPEnergy_zeroGradOn`,
  `PaperLib.PDE.existsUnique_isMinOn_weightedPEnergy_zeroGradOn`,
  `PaperLib.PDE.existsUnique_isWeakWeightedPLaplaceDirichletSol`,
  `PaperLib.PDE.exists_value_ae_eq_const_on_open_subset_of_admissibleZeroGradOn`,
  `PaperLib.PDE.ae_gradient_eq_outside_of_isMinOn_weightedPEnergy`,
  `PaperLib.PDE.exists_isMinOn_weightedPEnergy_with_insulator_of_extension`,
  `PaperLib.PDE.exists_isMinOn_ennWeightedPEnergy_with_insulator_of_extension`.
* `PaperLib.PDE.weighted_monotonicity_pointwise_lower`,
  `PaperLib.PDE.integral_weighted_monotonicity_bounds`,
  `PaperLib.PDE.weightedPEnergy_monotonicity_bounds`,
  `PaperLib.PDE.exists_weightedPEnergy_witnesses_unitBallR2`.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Set TauCeti TauCeti.PDE TopologicalSpace
open scoped ENNReal InnerProductSpace Topology

namespace PaperLib.PDE

/-! ### Weighted `p`-Dirichlet energy, pairing, and extended-real energy -/

section WeightedEnergyAndPairing

private lemma norm_le_of_nonneg_le {E : Type*} [MeasurableSpace E] {μ : Measure E}
    {σ : E → ℝ} {M : ℝ} (hσ : ∀ᵐ x ∂μ, 0 ≤ σ x ∧ σ x ≤ M) : ∀ᵐ x ∂μ, ‖σ x‖ ≤ M :=
  hσ.mono fun _ hx ↦ by rw [Real.norm_of_nonneg hx.1]; exact hx.2

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [BorelSpace E] {m : Measure E} [m.IsAddHaarMeasure] {Ω : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The weighted `p`-energy `E_{σ, p}(u) = ∫_Ω σ(x) * ‖∇u(x)‖ ^ p dm(x)` of `u ∈ W^{1,p}(Ω, m)`. -/
def weightedPEnergy (σ : E → ℝ) (u : W1p m Ω p) : ℝ :=
  ∫ x, σ x * ‖W1p.gradient u x‖ ^ p.toReal ∂m.restrict Ω

/-- Definitional unfolding of `weightedPEnergy σ u`. -/
theorem weightedPEnergy_def (σ : E → ℝ) (u : W1p m Ω p) :
    weightedPEnergy σ u = ∫ x, σ x * ‖W1p.gradient u x‖ ^ p.toReal ∂m.restrict Ω := by rfl

/-- The normalized weighted `p`-Dirichlet energy `weightedPEnergy σ u / p.toReal`. -/
def weightedPDirichletEnergy (σ : E → ℝ) (u : W1p m Ω p) : ℝ := weightedPEnergy σ u / p.toReal

/-- Definitional unfolding of `weightedPDirichletEnergy σ u`. -/
theorem weightedPDirichletEnergy_def (σ : E → ℝ) (u : W1p m Ω p) :
    weightedPDirichletEnergy σ u = weightedPEnergy σ u / p.toReal := by rfl

/-- The weighted `p`-Laplace pairing `∫_Ω σ(x) * ⟪J_p(∇u(x)), ∇v(x)⟫ dm(x)` on `W^{1,p}(Ω, m)`. -/
def weightedPLaplacePairing (σ : E → ℝ) (u v : W1p m Ω p) : ℝ :=
  ∫ x, σ x * ⟪pLaplaceVec p.toReal (W1p.gradient u x), W1p.gradient v x⟫_ℝ ∂m.restrict Ω

/-- Definitional unfolding of `weightedPLaplacePairing σ u v`. -/
theorem weightedPLaplacePairing_def (σ : E → ℝ) (u v : W1p m Ω p) :
    weightedPLaplacePairing σ u v =
      ∫ x, σ x * ⟪pLaplaceVec p.toReal (W1p.gradient u x), W1p.gradient v x⟫_ℝ ∂m.restrict Ω := by
  rfl

/-- Extended-real weighted `p`-energy `∫⁻_Ω σ(x) * ‖∇u(x)‖ₑ ^ p dm(x)` for `σ : E → ℝ≥0∞`. -/
def ennWeightedPEnergy (σ : E → ℝ≥0∞) (u : W1p m Ω p) : ℝ≥0∞ :=
  ∫⁻ x, σ x * ‖W1p.gradient u x‖ₑ ^ p.toReal ∂m.restrict Ω

/-- Definitional unfolding of `ennWeightedPEnergy σ u`. -/
theorem ennWeightedPEnergy_def (σ : E → ℝ≥0∞) (u : W1p m Ω p) :
    ennWeightedPEnergy σ u = ∫⁻ x, σ x * ‖W1p.gradient u x‖ₑ ^ p.toReal ∂m.restrict Ω := by rfl

/-- Nonnegativity of `weightedPEnergy σ u` whenever `σ ≥ 0` a.e. on `Ω`. -/
theorem weightedPEnergy_nonneg {σ : E → ℝ} (hσ : ∀ᵐ x ∂m.restrict Ω, 0 ≤ σ x) (u : W1p m Ω p) :
    0 ≤ weightedPEnergy σ u :=
  integral_nonneg_of_ae <| hσ.mono fun _ h ↦ mul_nonneg h (Real.rpow_nonneg (norm_nonneg _) _)

/-- Nonnegativity of `weightedPDirichletEnergy σ u` whenever `σ ≥ 0` a.e. on `Ω`. -/
theorem weightedPDirichletEnergy_nonneg {σ : E → ℝ} (hσ : ∀ᵐ x ∂m.restrict Ω, 0 ≤ σ x)
    (u : W1p m Ω p) : 0 ≤ weightedPDirichletEnergy σ u :=
  div_nonneg (weightedPEnergy_nonneg hσ u) ENNReal.toReal_nonneg

/-- For `σ ≡ 1`, `weightedPEnergy` reduces to `‖∇u‖_{L^p(Ω)}^p` (`p ≠ ∞`). -/
theorem weightedPEnergy_const_one (hp_top : p ≠ ∞) (u : W1p m Ω p) :
    weightedPEnergy (fun _ ↦ 1) u = ‖W1p.gradient u‖ ^ p.toReal := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : (1 : ℝ≥0∞) ≤ p)).ne'
  simp only [weightedPEnergy, one_mul, Lp.integral_norm_rpow_eq_norm_rpow hp0 hp_top]

/-- For `σ ≡ 1`, `weightedPDirichletEnergy` equals `pDirichletEnergy` (`p ≠ ∞`). -/
theorem weightedPDirichletEnergy_const_one (hp_top : p ≠ ∞) (u : W1p m Ω p) :
    weightedPDirichletEnergy (fun _ ↦ 1) u = pDirichletEnergy u := by
  rw [weightedPDirichletEnergy, weightedPEnergy_const_one hp_top, pDirichletEnergy_def]

/-- For `σ ≡ 1`, `weightedPLaplacePairing` equals `pLaplacePairing`. -/
theorem weightedPLaplacePairing_const_one (u v : W1p m Ω p) :
    weightedPLaplacePairing (fun _ ↦ 1) u v = pLaplacePairing u v := by
  simp only [weightedPLaplacePairing, one_mul, pLaplacePairing_def]

@[simp, grind =] theorem weightedPEnergy_zero (hp_top : p ≠ ∞) (σ : E → ℝ) :
    weightedPEnergy σ (0 : W1p m Ω p) = 0 := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : (1 : ℝ≥0∞) ≤ p)).ne'
  rw [weightedPEnergy, map_zero]
  exact integral_eq_zero_of_ae <| (Lp.coeFn_zero E p (m.restrict Ω)).mono fun _ hx ↦ by
    dsimp only [Pi.zero_apply] at hx ⊢
    rw [hx, norm_zero, Real.zero_rpow (ENNReal.toReal_pos hp0 hp_top).ne', mul_zero]

@[simp, grind =] theorem weightedPEnergy_neg (σ : E → ℝ) (u : W1p m Ω p) :
    weightedPEnergy σ (-u) = weightedPEnergy σ u := by
  rw [weightedPEnergy, weightedPEnergy, map_neg]
  exact integral_congr_ae <| (Lp.coeFn_neg (W1p.gradient u)).mono fun _ hx ↦ by
    dsimp only [Pi.neg_apply] at hx ⊢; rw [hx, norm_neg]

@[simp, grind =] theorem weightedPEnergy_smul (σ : E → ℝ) (c : ℝ) (u : W1p m Ω p) :
    weightedPEnergy σ (c • u) = |c| ^ p.toReal * weightedPEnergy σ u := by
  rw [weightedPEnergy, weightedPEnergy, map_smul, ← integral_const_mul]
  exact integral_congr_ae <| (Lp.coeFn_smul c (W1p.gradient u)).mono fun _ hx ↦ by
    dsimp only [Pi.smul_apply] at hx ⊢
    rw [hx, norm_smul, Real.norm_eq_abs, Real.mul_rpow (abs_nonneg c) (norm_nonneg _)]; ring

@[simp, grind =] theorem weightedPLaplacePairing_zero_left (σ : E → ℝ) (v : W1p m Ω p) :
    weightedPLaplacePairing σ 0 v = 0 := by
  rw [weightedPLaplacePairing, map_zero]
  exact integral_eq_zero_of_ae <| (Lp.coeFn_zero E p (m.restrict Ω)).mono fun _ hx ↦ by
    dsimp only [Pi.zero_apply] at hx ⊢; rw [hx, pLaplaceVec_zero, inner_zero_left, mul_zero]

@[simp, grind =] theorem weightedPLaplacePairing_zero_right (σ : E → ℝ) (u : W1p m Ω p) :
    weightedPLaplacePairing σ u 0 = 0 := by
  rw [weightedPLaplacePairing, map_zero]
  exact integral_eq_zero_of_ae <| (Lp.coeFn_zero E p (m.restrict Ω)).mono fun _ hx ↦ by
    dsimp only [Pi.zero_apply] at hx ⊢; rw [hx, inner_zero_right, mul_zero]

@[simp, grind =] theorem weightedPLaplacePairing_neg_left (σ : E → ℝ) (u v : W1p m Ω p) :
    weightedPLaplacePairing σ (-u) v = -weightedPLaplacePairing σ u v := by
  rw [weightedPLaplacePairing, weightedPLaplacePairing, map_neg, ← integral_neg]
  exact integral_congr_ae <| (Lp.coeFn_neg (W1p.gradient u)).mono fun _ hx ↦ by
    dsimp only [Pi.neg_apply] at hx ⊢; rw [hx, pLaplaceVec_neg, inner_neg_left, mul_neg]

@[simp, grind =] theorem weightedPLaplacePairing_neg_right (σ : E → ℝ) (u v : W1p m Ω p) :
    weightedPLaplacePairing σ u (-v) = -weightedPLaplacePairing σ u v := by
  rw [weightedPLaplacePairing, weightedPLaplacePairing, map_neg, ← integral_neg]
  exact integral_congr_ae <| (Lp.coeFn_neg (W1p.gradient v)).mono fun _ hx ↦ by
    dsimp only [Pi.neg_apply] at hx ⊢; rw [hx, inner_neg_right, mul_neg]

@[simp, grind =] theorem weightedPLaplacePairing_smul_right (σ : E → ℝ) (c : ℝ) (u v : W1p m Ω p) :
    weightedPLaplacePairing σ u (c • v) = c * weightedPLaplacePairing σ u v := by
  rw [weightedPLaplacePairing, weightedPLaplacePairing, map_smul, ← integral_const_mul]
  exact integral_congr_ae <| (Lp.coeFn_smul c (W1p.gradient v)).mono fun _ hx ↦ by
    dsimp only [Pi.smul_apply] at hx ⊢; rw [hx, real_inner_smul_right]; ring

/-- Positive homogeneity of degree `p - 1` of `weightedPLaplacePairing` in the first argument. -/
theorem weightedPLaplacePairing_smul_left (hp1 : 1 < p) (hp_top : p ≠ ∞) (σ : E → ℝ) {c : ℝ}
    (hc : 0 ≤ c) (u v : W1p m Ω p) :
    weightedPLaplacePairing σ (c • u) v = c ^ (p.toReal - 1) * weightedPLaplacePairing σ u v := by
  have hp_gt : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hp_top hp1
  rw [weightedPLaplacePairing, weightedPLaplacePairing, map_smul, ← integral_const_mul]
  exact integral_congr_ae <| (Lp.coeFn_smul c (W1p.gradient u)).mono fun _ hx ↦ by
    dsimp only [Pi.smul_apply] at hx ⊢
    rw [hx, pLaplaceVec_smul_of_nonneg hp_gt hc, real_inner_smul_left]; ring

@[simp, grind =] theorem weightedPLaplacePairing_self (hp1 : 1 < p) (hp_top : p ≠ ∞) (σ : E → ℝ)
    (u : W1p m Ω p) : weightedPLaplacePairing σ u u = weightedPEnergy σ u := by
  have hp_gt : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hp_top hp1
  rw [weightedPLaplacePairing, weightedPEnergy]
  exact integral_congr_ae <| Eventually.of_forall fun _ ↦ by
    dsimp only; rw [inner_pLaplaceVec_self hp_gt]

/-- Integrability of `x ↦ σ(x) * ‖∇u(x)‖^p` for a.e. bounded measurable `σ` (`p ≠ ∞`). -/
theorem integrable_weighted_norm_rpow (hp_top : p ≠ ∞) {σ : E → ℝ} {M : ℝ}
    (hσ_meas : AEStronglyMeasurable σ (m.restrict Ω))
    (hσ_bdd : ∀ᵐ x ∂m.restrict Ω, ‖σ x‖ ≤ M) (u : W1p m Ω p) :
    Integrable (fun x ↦ σ x * ‖W1p.gradient u x‖ ^ p.toReal) (m.restrict Ω) :=
  ((Lp.memLp (W1p.gradient u)).integrable_norm_rpow
    (zero_lt_one.trans_le (Fact.out : (1 : ℝ≥0∞) ≤ p)).ne' hp_top).bdd_mul hσ_meas hσ_bdd

/-- Integrability of `x ↦ σ(x) * ⟪J_p(∇u(x)), ∇v(x)⟫` for a.e. bounded measurable `σ`
(`1 < p < ∞`). -/
theorem integrable_weighted_inner_pLaplaceVec (hp1 : 1 < p) (hp_top : p ≠ ∞) {σ : E → ℝ} {M : ℝ}
    (hσ_meas : AEStronglyMeasurable σ (m.restrict Ω))
    (hσ_bdd : ∀ᵐ x ∂m.restrict Ω, ‖σ x‖ ≤ M) (u v : W1p m Ω p) :
    Integrable (fun x ↦ σ x * ⟪pLaplaceVec p.toReal (W1p.gradient u x), W1p.gradient v x⟫_ℝ)
      (m.restrict Ω) :=
  (integrable_inner_pLaplaceVec_gradient hp1 hp_top u v).bdd_mul hσ_meas hσ_bdd

/-- Additivity of `weightedPLaplacePairing σ u` in the test argument (`1 < p < ∞`). -/
theorem weightedPLaplacePairing_add_right (hp1 : 1 < p) (hp_top : p ≠ ∞) {σ : E → ℝ} {M : ℝ}
    (hσ_meas : AEStronglyMeasurable σ (m.restrict Ω))
    (hσ_bdd : ∀ᵐ x ∂m.restrict Ω, ‖σ x‖ ≤ M) (u v₁ v₂ : W1p m Ω p) :
    weightedPLaplacePairing σ u (v₁ + v₂) =
      weightedPLaplacePairing σ u v₁ + weightedPLaplacePairing σ u v₂ := by
  rw [weightedPLaplacePairing, weightedPLaplacePairing, weightedPLaplacePairing,
    ← integral_add (integrable_weighted_inner_pLaplaceVec hp1 hp_top hσ_meas hσ_bdd u v₁)
      (integrable_weighted_inner_pLaplaceVec hp1 hp_top hσ_meas hσ_bdd u v₂), map_add]
  exact integral_congr_ae <| (Lp.coeFn_add (W1p.gradient v₁) (W1p.gradient v₂)).mono fun _ hx ↦ by
    dsimp only [Pi.add_apply] at hx ⊢; rw [hx, inner_add_right, mul_add]

/-- Subtraction linearity of `weightedPLaplacePairing σ u` in the test argument (`1 < p < ∞`). -/
theorem weightedPLaplacePairing_sub_right (hp1 : 1 < p) (hp_top : p ≠ ∞) {σ : E → ℝ} {M : ℝ}
    (hσ_meas : AEStronglyMeasurable σ (m.restrict Ω))
    (hσ_bdd : ∀ᵐ x ∂m.restrict Ω, ‖σ x‖ ≤ M) (u v₁ v₂ : W1p m Ω p) :
    weightedPLaplacePairing σ u (v₁ - v₂) =
      weightedPLaplacePairing σ u v₁ - weightedPLaplacePairing σ u v₂ := by
  rw [sub_eq_add_neg, weightedPLaplacePairing_add_right hp1 hp_top hσ_meas hσ_bdd,
    weightedPLaplacePairing_neg_right, sub_eq_add_neg]

/-- Weighted integrated subgradient inequality (`1 < p < ∞`). -/
theorem weightedPDirichletEnergy_add_pairing_sub_le (hp1 : 1 < p) (hp_top : p ≠ ∞) {σ : E → ℝ}
    {M : ℝ} (hσ_meas : AEStronglyMeasurable σ (m.restrict Ω))
    (hσ_bdd : ∀ᵐ x ∂m.restrict Ω, 0 ≤ σ x ∧ σ x ≤ M) (u v : W1p m Ω p) :
    weightedPDirichletEnergy σ u + weightedPLaplacePairing σ u (v - u) ≤
      weightedPDirichletEnergy σ v := by
  have hp_gt : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hp_top hp1
  have hnorm := norm_le_of_nonneg_le hσ_bdd
  have hint_u := (integrable_weighted_norm_rpow hp_top hσ_meas hnorm u).div_const p.toReal
  have hint_pair := integrable_weighted_inner_pLaplaceVec hp1 hp_top hσ_meas hnorm u (v - u)
  rw [weightedPDirichletEnergy, weightedPDirichletEnergy, weightedPEnergy, weightedPEnergy,
    ← integral_div, ← integral_div, weightedPLaplacePairing, ← integral_add hint_u hint_pair]
  refine integral_mono_ae (hint_u.add hint_pair)
    ((integrable_weighted_norm_rpow hp_top hσ_meas hnorm v).div_const p.toReal) ?_
  filter_upwards [hσ_bdd,
    map_sub W1p.gradient v u ▸ Lp.coeFn_sub (W1p.gradient v) (W1p.gradient u)] with x hσx hx
  have hpt := mul_le_mul_of_nonneg_left
    (rpow_div_add_inner_pLaplaceVec_le hp_gt (W1p.gradient u x) (W1p.gradient v x)) hσx.1
  rw [mul_add, mul_div_assoc', mul_div_assoc'] at hpt; simpa only [hx, Pi.sub_apply] using hpt

private lemma abs_weightedPLaplacePairing_le (hp1 : 1 < p) (hp_top : p ≠ ∞) {σ : E → ℝ} {M : ℝ}
    (hσ_meas : AEStronglyMeasurable σ (m.restrict Ω))
    (hσ_bdd : ∀ᵐ x ∂m.restrict Ω, 0 ≤ σ x ∧ σ x ≤ M) (u v : W1p m Ω p) :
    |weightedPLaplacePairing σ u v| ≤
      max M 0 * ‖W1p.gradient u‖ ^ (p.toReal - 1) * ‖W1p.gradient v‖ := by
  let _ : Fact (1 ≤ ENNReal.conjExponent p) :=
    ⟨ENNReal.HolderConjugate.one_le (ENNReal.conjExponent p) p⟩
  set J := (memLp_pLaplaceVec_gradient hp1 hp_top u).toLp _
  set h1 := (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).holder 1 J (W1p.gradient v)
  have hnorm_inner : ‖(innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by rw [innerSL_apply_norm, one_mul]
  have hae_le : ∀ᵐ x ∂m.restrict Ω,
      ‖σ x * ⟪pLaplaceVec p.toReal (W1p.gradient u x), W1p.gradient v x⟫_ℝ‖ ≤
        max M 0 * ‖h1 x‖ := by
    filter_upwards [hσ_bdd, (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).coeFn_holder (r := 1) J
      (W1p.gradient v), (memLp_pLaplaceVec_gradient hp1 hp_top u).coeFn_toLp] with x hσx hh hx
    dsimp only [h1] at hh ⊢; rw [norm_mul, Real.norm_of_nonneg hσx.1, hh, hx, innerSL_apply_apply]
    exact mul_le_mul_of_nonneg_right (hσx.2.trans (le_max_left M 0)) (norm_nonneg _)
  calc |weightedPLaplacePairing σ u v|
      ≤ ∫ x, ‖σ x * ⟪pLaplaceVec p.toReal (W1p.gradient u x), W1p.gradient v x⟫_ℝ‖
          ∂m.restrict Ω := by rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
    _ ≤ max M 0 * ∫ x, ‖h1 x‖ ∂m.restrict Ω := by
        rw [← integral_const_mul]
        exact integral_mono_ae (integrable_weighted_inner_pLaplaceVec hp1 hp_top hσ_meas
          (norm_le_of_nonneg_le hσ_bdd) u v).norm
          ((memLp_one_iff_integrable.mp (Lp.memLp h1)).norm.const_mul _) hae_le
    _ = max M 0 * ‖h1‖ := by rw [L1.norm_eq_integral_norm]
    _ ≤ max M 0 * (1 * ‖J‖ * ‖W1p.gradient v‖) := mul_le_mul_of_nonneg_left
        (((innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).norm_holder_apply_apply_le (r := 1) J
          (W1p.gradient v)).trans (by gcongr)) (le_max_right M 0)
    _ = max M 0 * ‖W1p.gradient u‖ ^ (p.toReal - 1) * ‖W1p.gradient v‖ := by
        rw [one_mul, norm_toLp_pLaplaceVec_gradient hp1 hp_top u, mul_assoc]

/-- Continuity of `weightedPEnergy σ` on `W1p m Ω p` for `1 < p < ∞` and measurable bounded
nonnegative `σ`. -/
theorem continuous_weightedPEnergy (hp1 : 1 < p) (hp_top : p ≠ ∞) {σ : E → ℝ} {M : ℝ}
    (hσ_meas : AEStronglyMeasurable σ (m.restrict Ω))
    (hσ_bdd : ∀ᵐ x ∂m.restrict Ω, 0 ≤ σ x ∧ σ x ≤ M) :
    Continuous (weightedPEnergy σ : W1p m Ω p → ℝ) := by
  have hp_gt : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hp_top hp1
  have hp_pos : 0 < p.toReal := zero_lt_one.trans hp_gt
  rw [continuous_iff_continuousAt]; intro u; rw [Metric.continuousAt_iff]; intro ε hε
  set K : ℝ := p.toReal * max M 0 * (‖W1p.gradient u‖ + 1) ^ (p.toReal - 1)
  have hK_nn : 0 ≤ K := by positivity
  refine ⟨min 1 (ε / (K + 1)), lt_min zero_lt_one (div_pos hε (by linarith)), fun v hv ↦ ?_⟩
  have hdist : ‖v - u‖ < min 1 (ε / (K + 1)) := by simpa [dist_eq_norm] using hv
  have hgrad_v : ‖W1p.gradient v‖ ≤ ‖W1p.gradient u‖ + 1 := by
    have : ‖W1p.gradient v - W1p.gradient u‖ ≤ 1 := by
      rw [← map_sub]
      exact (W1p.norm_gradient_le _).trans (lt_of_lt_of_le hdist (min_le_left _ _)).le
    linarith [norm_sub_norm_le (W1p.gradient v) (W1p.gradient u)]
  have hstep : ∀ a b : W1p m Ω p, ‖W1p.gradient a‖ ≤ ‖W1p.gradient u‖ + 1 →
      ‖W1p.gradient (b - a)‖ ≤ ‖v - u‖ →
      weightedPEnergy σ a - weightedPEnergy σ b ≤ K * ‖v - u‖ := fun a b ha hba ↦ by
    have hm := mul_le_mul_of_nonneg_left
      (weightedPDirichletEnergy_add_pairing_sub_le hp1 hp_top hσ_meas hσ_bdd a b) hp_pos.le
    rw [weightedPDirichletEnergy_def, weightedPDirichletEnergy_def, mul_add,
      mul_div_cancel₀ _ hp_pos.ne', mul_div_cancel₀ _ hp_pos.ne'] at hm
    have hp_le : p.toReal * |weightedPLaplacePairing σ a (b - a)| ≤ K * ‖v - u‖ :=
      (mul_le_mul_of_nonneg_left (abs_weightedPLaplacePairing_le hp1 hp_top hσ_meas hσ_bdd a _)
        hp_pos.le).trans ((by gcongr : p.toReal * (max M 0 * ‖W1p.gradient a‖ ^ (p.toReal - 1) *
          ‖W1p.gradient (b - a)‖) ≤ p.toReal * (max M 0 * (‖W1p.gradient u‖ + 1) ^ (p.toReal - 1) *
          ‖v - u‖)).trans_eq (by dsimp only [K]; ring))
    nlinarith [neg_abs_le (weightedPLaplacePairing σ a (b - a))]
  have h1 := hstep u v (by linarith) (W1p.norm_gradient_le _)
  have h2 := hstep v u hgrad_v (by
    rw [← neg_sub v u, map_neg, norm_neg]; exact W1p.norm_gradient_le _)
  rw [Real.dist_eq]
  exact ((abs_le.mpr ⟨by linarith, by linarith⟩).trans
    (mul_le_mul_of_nonneg_right (by linarith : K ≤ K + 1) (norm_nonneg _))).trans_lt
    ((mul_lt_mul_of_pos_left (lt_of_lt_of_le hdist (min_le_right _ _)) (by linarith)).trans_eq
      (mul_div_cancel₀ ε (by linarith)))

/-- Convexity of `weightedPEnergy σ` on `W1p m Ω p` for `p ≠ ∞` and measurable bounded
nonnegative `σ`. -/
theorem convexOn_univ_weightedPEnergy (hp_top : p ≠ ∞) {σ : E → ℝ} {M : ℝ}
    (hσ_meas : AEStronglyMeasurable σ (m.restrict Ω))
    (hσ_bdd : ∀ᵐ x ∂m.restrict Ω, 0 ≤ σ x ∧ σ x ≤ M) :
    ConvexOn ℝ univ (weightedPEnergy σ : W1p m Ω p → ℝ) := by
  have h1le : 1 ≤ p.toReal := by
    simpa using ENNReal.toReal_mono hp_top (Fact.out : (1 : ℝ≥0∞) ≤ p)
  have hnorm := norm_le_of_nonneg_le hσ_bdd
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, weightedPEnergy]
  have hu := integrable_weighted_norm_rpow hp_top hσ_meas hnorm u
  have hv := integrable_weighted_norm_rpow hp_top hσ_meas hnorm v
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hu.const_mul a) (hv.const_mul b)]
  refine integral_mono_ae (integrable_weighted_norm_rpow hp_top hσ_meas hnorm (a • u + b • v))
    ((hu.const_mul a).add (hv.const_mul b)) ?_
  rw [map_add, map_smul, map_smul]
  filter_upwards [hσ_bdd, Lp.coeFn_add (a • W1p.gradient u) (b • W1p.gradient v),
    Lp.coeFn_smul a (W1p.gradient u), Lp.coeFn_smul b (W1p.gradient v)] with x hσx hadd hsa hsb
  rw [hadd, Pi.add_apply, hsa, hsb, Pi.smul_apply, Pi.smul_apply]
  have htri : ‖a • W1p.gradient u x + b • W1p.gradient v x‖ ≤
      a * ‖W1p.gradient u x‖ + b * ‖W1p.gradient v x‖ :=
    (norm_add_le _ _).trans_eq (by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])
  have hrpow : ‖a • W1p.gradient u x + b • W1p.gradient v x‖ ^ p.toReal ≤
      a * ‖W1p.gradient u x‖ ^ p.toReal + b * ‖W1p.gradient v x‖ ^ p.toReal := by
    simpa only [smul_eq_mul] using (Real.rpow_le_rpow (norm_nonneg _) htri
      (zero_le_one.trans h1le)).trans
      ((convexOn_rpow h1le).2 (norm_nonneg _) (norm_nonneg _) ha hb hab)
  linarith [mul_le_mul_of_nonneg_left hrpow hσx.1]

/-- **Directional Gâteaux derivative of `weightedPDirichletEnergy σ`.** -/
theorem hasDerivAt_weightedPDirichletEnergy_line (hp1 : 1 < p) (hp_top : p ≠ ∞) {σ : E → ℝ}
    {M : ℝ} (hσ_meas : AEStronglyMeasurable σ (m.restrict Ω))
    (hσ_bdd : ∀ᵐ x ∂m.restrict Ω, ‖σ x‖ ≤ M) (u w : W1p m Ω p) :
    HasDerivAt (fun t : ℝ ↦ weightedPDirichletEnergy σ (u + t • w))
      (weightedPLaplacePairing σ u w) 0 := by
  have hp_gt : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hp_top hp1
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  have hp_pos : 0 < p.toReal := zero_lt_one.trans hp_gt
  set a := W1p.gradient u; set b := W1p.gradient w
  let F : ℝ → E → ℝ := fun t x ↦ σ x * (‖a x + t • b x‖ ^ p.toReal / p.toReal)
  let F' : ℝ → E → ℝ := fun t x ↦ σ x * ⟪pLaplaceVec p.toReal (a x + t • b x), b x⟫_ℝ
  let bound : E → ℝ := fun x ↦ max M 0 * ((‖a x‖ + ‖b x‖) ^ (p.toReal - 1) * ‖b x‖)
  have hline_eq : (fun t : ℝ ↦ weightedPDirichletEnergy σ (u + t • w)) =
      fun t : ℝ ↦ ∫ x, F t x ∂m.restrict Ω := funext fun t ↦ by
    rw [weightedPDirichletEnergy, weightedPEnergy, ← integral_div, map_add, map_smul]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_add a (t • b), Lp.coeFn_smul t b] with x hx1 hx2
    dsimp only [F]; rw [hx1, Pi.add_apply, hx2, Pi.smul_apply, mul_div_assoc]
  have hF_meas : ∀ᶠ t in 𝓝 (0 : ℝ), AEStronglyMeasurable (F t) (m.restrict Ω) :=
    Eventually.of_forall fun t ↦ hσ_meas.mul <|
      ((continuous_id.rpow_const fun _ ↦ Or.inr hp_pos.le).div_const
        p.toReal).comp_aestronglyMeasurable
        (((Lp.aestronglyMeasurable a).add ((Lp.aestronglyMeasurable b).const_smul t)).norm)
  have hbound_int : Integrable bound (m.restrict Ω) := by
    have hsum_mem : MemLp (fun x ↦ ‖a x‖ + ‖b x‖) p (m.restrict Ω) :=
      (Lp.memLp a).norm.add (Lp.memLp b).norm
    have hq0 := ENNReal.HolderConjugate.ne_zero (ENNReal.conjExponent p) p
    have hq_top := ((ENNReal.HolderConjugate.lt_top_iff_one_lt (ENNReal.conjExponent p) p).mpr
      hp1).ne
    have hq_eq := (ENNReal.HolderConjugate.toReal (q := ENNReal.conjExponent p) hp_gt).conjugate_eq
    have hcont_p1 : Continuous (fun r : ℝ ↦ r ^ (p.toReal - 1)) :=
      continuous_id.rpow_const fun _ ↦ Or.inr (sub_pos.mpr hp_gt).le
    have hrpow_mem : MemLp (fun x ↦ (‖a x‖ + ‖b x‖) ^ (p.toReal - 1))
        (ENNReal.conjExponent p) (m.restrict Ω) :=
      (integrable_norm_rpow_iff (hcont_p1.comp_aestronglyMeasurable hsum_mem.aestronglyMeasurable)
        hq0 hq_top).mp <| (hsum_mem.integrable_norm_rpow hp0 hp_top).congr <|
        Eventually.of_forall fun x ↦ by
          have hnn : 0 ≤ ‖a x‖ + ‖b x‖ := by positivity
          dsimp only; rw [Real.norm_of_nonneg (Real.rpow_nonneg hnn _), Real.norm_of_nonneg hnn,
            hq_eq, ← Real.rpow_mul hnn, mul_div_cancel₀ _ (sub_pos.mpr hp_gt).ne']
    exact (hrpow_mem.integrable_mul (Lp.memLp b).norm).const_mul (max M 0)
  have hdiff : ∀ᵐ x ∂m.restrict Ω, ∀ t ∈ ball (0 : ℝ) 1, HasDerivAt (F · x) (F' t x) t :=
    Eventually.of_forall fun x t _ ↦ by
      have hpath : HasDerivAt (fun s : ℝ ↦ a x + s • b x) (b x) t := by
        simpa using ((hasDerivAt_id t).smul_const (b x)).const_add (a x)
      refine ((((hasFDerivAt_norm_rpow (a x + t • b x) hp_gt).comp_hasDerivAt t hpath).div_const
        p.toReal).const_mul (σ x)).congr_deriv ?_
      simp only [F', pLaplaceVec_def, smul_apply, innerSL_apply_apply, real_inner_smul_left,
        smul_eq_mul]; field_simp [hp_pos.ne']
  have hbound : ∀ᵐ x ∂m.restrict Ω, ∀ t ∈ ball (0 : ℝ) 1, ‖F' t x‖ ≤ bound x := by
    filter_upwards [hσ_bdd] with x hσx t ht
    have ht_le : |t| ≤ 1 := (mem_ball_zero_iff.mp ht).le
    rw [norm_mul, Real.norm_eq_abs]
    refine mul_le_mul (hσx.trans (le_max_left M 0)) ?_ (abs_nonneg _) (le_max_right M 0)
    refine (abs_inner_pLaplaceVec_le hp_gt _ _).trans (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (norm_nonneg _) ?_ (sub_pos.mpr hp_gt).le) (norm_nonneg _))
    exact (norm_add_le _ _).trans (by
      rw [norm_smul, Real.norm_eq_abs]; nlinarith [norm_nonneg (b x)])
  rw [hline_eq]
  simpa [F', weightedPLaplacePairing, a, b] using
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le (ball_mem_nhds (0 : ℝ) zero_lt_one)
      hF_meas (by simpa [F, mul_div_assoc] using
        (integrable_weighted_norm_rpow hp_top hσ_meas hσ_bdd u).div_const p.toReal)
      (by simpa [F'] using
        (integrable_weighted_inner_pLaplaceVec hp1 hp_top hσ_meas hσ_bdd u w).aestronglyMeasurable)
      hbound hbound_int hdiff).2

/-- Agreement between `ennWeightedPEnergy (ENNReal.ofReal ∘ σ)` and `ENNReal.ofReal` of
`weightedPEnergy σ` for measurable bounded nonnegative `σ` (`p ≠ ∞`). -/
theorem ennWeightedPEnergy_eq_ofReal_weightedPEnergy (hp_top : p ≠ ∞) {σ : E → ℝ} {M : ℝ}
    (hσ_meas : AEStronglyMeasurable σ (m.restrict Ω))
    (hσ_bdd : ∀ᵐ x ∂m.restrict Ω, 0 ≤ σ x ∧ σ x ≤ M) (u : W1p m Ω p) :
    ennWeightedPEnergy (fun x ↦ ENNReal.ofReal (σ x)) u =
      ENNReal.ofReal (weightedPEnergy σ u) := by
  rw [ennWeightedPEnergy, weightedPEnergy,
    ofReal_integral_eq_lintegral_ofReal
      (integrable_weighted_norm_rpow hp_top hσ_meas (norm_le_of_nonneg_le hσ_bdd) u)
      (hσ_bdd.mono fun _ hx ↦ mul_nonneg hx.1 (Real.rpow_nonneg (norm_nonneg _) _))]
  exact lintegral_congr_ae <| hσ_bdd.mono fun _ hx ↦ by
    dsimp only
    rw [ENNReal.ofReal_mul hx.1, ← ofReal_norm,
      ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) ENNReal.toReal_nonneg]

/-- Finite extended-real weighted energy forces `∇u = 0` almost everywhere on `{x | σ x = ⊤}`
(`p ≠ ∞`). -/
theorem ennWeightedPEnergy_lt_top_imp_gradient_ae_eq_zero_on_infty (hp_top : p ≠ ∞)
    {σ : E → ℝ≥0∞} (hσ_meas : AEMeasurable σ (m.restrict Ω)) {u : W1p m Ω p}
    (hfin : ennWeightedPEnergy σ u < ⊤) :
    ∀ᵐ x ∂m.restrict Ω, σ x = ⊤ → W1p.gradient u x = 0 := by
  have hp_pos : 0 < p.toReal :=
    ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : (1 : ℝ≥0∞) ≤ p)).ne' hp_top
  filter_upwards [ae_lt_top'
    (hσ_meas.mul ((Lp.aestronglyMeasurable (W1p.gradient u)).eNorm.pow_const p.toReal))
    hfin.ne] with x hx htop
  by_contra hne
  have hen_pos : 0 < ‖W1p.gradient u x‖ₑ ^ p.toReal :=
    ENNReal.rpow_pos (eNorm_pos.mpr hne) eNorm_lt_top.ne
  change σ x * ‖W1p.gradient u x‖ₑ ^ p.toReal < ⊤ at hx
  rw [htop, ENNReal.top_mul hen_pos.ne'] at hx; exact lt_irrefl ⊤ hx

end WeightedEnergyAndPairing

/-! ### Direct method with extreme conductors (`D_∞` and `D_0`) -/

section DirectMethodAndExtremeConductors

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {m : Measure E} [m.IsAddHaarMeasure]
  {Ω : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Admissible Sobolev class with Dirichlet boundary data `g` and vanishing gradient on `D_inf`. -/
def admissibleZeroGradOn (g : W1p m Ω p) (D_inf : Set E) : Set (W1p m Ω p) :=
  {v | v - g ∈ w1p0Submodule m Ω p ∧ ∀ᵐ x ∂m.restrict Ω, x ∈ D_inf → W1p.gradient v x = 0}

/-- Definitional unfolding of membership in `admissibleZeroGradOn g D_inf`. -/
theorem mem_admissibleZeroGradOn_def (g : W1p m Ω p) (D_inf : Set E) (v : W1p m Ω p) :
    v ∈ admissibleZeroGradOn g D_inf ↔
      v - g ∈ w1p0Submodule m Ω p ∧ ∀ᵐ x ∂m.restrict Ω, x ∈ D_inf → W1p.gradient v x = 0 := by rfl

@[grind =] theorem mem_admissibleZeroGradOn_iff {g : W1p m Ω p} {D_inf : Set E}
    {v : W1p m Ω p} :
    v ∈ admissibleZeroGradOn g D_inf ↔
      v - g ∈ w1p0Submodule m Ω p ∧ ∀ᵐ x ∂m.restrict Ω, x ∈ D_inf → W1p.gradient v x = 0 := by rfl

@[simp] theorem admissibleZeroGradOn_empty (g : W1p m Ω p) :
    admissibleZeroGradOn g ∅ = {v : W1p m Ω p | v - g ∈ w1p0Submodule m Ω p} := by
  ext v; simp [admissibleZeroGradOn]

/-- Weak solution of the homogeneous weighted `p`-Laplace Dirichlet problem
`-\mathrm{div}(σ |∇u|^{p-2} ∇u) = 0` with boundary data `g`. -/
def IsWeakWeightedPLaplaceDirichletSol (σ : E → ℝ) (g u : W1p m Ω p) : Prop :=
  u - g ∈ w1p0Submodule m Ω p ∧
    ∀ φ : W1p0 m Ω p, weightedPLaplacePairing σ u (φ : W1p m Ω p) = 0

/-- Definitional unfolding of `IsWeakWeightedPLaplaceDirichletSol σ g u`. -/
theorem isWeakWeightedPLaplaceDirichletSol_def (σ : E → ℝ) (g u : W1p m Ω p) :
    IsWeakWeightedPLaplaceDirichletSol σ g u ↔
      u - g ∈ w1p0Submodule m Ω p ∧
        ∀ φ : W1p0 m Ω p, weightedPLaplacePairing σ u (φ : W1p m Ω p) = 0 := by rfl

@[grind =] theorem isWeakWeightedPLaplaceDirichletSol_iff {σ : E → ℝ} {g u : W1p m Ω p} :
    IsWeakWeightedPLaplaceDirichletSol σ g u ↔
      u - g ∈ w1p0Submodule m Ω p ∧
        ∀ φ : W1p0 m Ω p, weightedPLaplacePairing σ u (φ : W1p m Ω p) = 0 := by rfl

/-- The admissible class `admissibleZeroGradOn g D_inf` is norm-closed in `W^{1,p}(Ω, m)`. -/
theorem isClosed_admissibleZeroGradOn (g : W1p m Ω p) (D_inf : Set E) :
    IsClosed (admissibleZeroGradOn g D_inf) := by
  change IsClosed ({v : W1p m Ω p | v - g ∈ w1p0Submodule m Ω p} ∩
    {v : W1p m Ω p | ∀ᵐ x ∂m.restrict Ω, x ∈ D_inf → W1p.gradient v x = 0})
  refine (isClosed_affineDirichletSet g).inter (isSeqClosed_iff_isClosed.mp fun u v hu hlim ↦ ?_)
  have hgrad_lim : Tendsto (fun n ↦ W1p.gradient (u n)) atTop (𝓝 (W1p.gradient v)) :=
    ((W1p.gradient (mu := m) (Omega := Ω) (p := p)).continuous.tendsto v).comp hlim
  obtain ⟨ns, -, hns_ae⟩ := (tendstoInMeasure_of_tendsto_Lp hgrad_lim).exists_seq_tendsto_ae
  filter_upwards [hns_ae, ae_all_iff.mpr fun k ↦ hu (ns k)] with x hlim_x hall_x hxD
  exact tendsto_nhds_unique hlim_x (by simpa only [hall_x _ hxD] using tendsto_const_nhds)

/-- The admissible class `admissibleZeroGradOn g D_inf` is convex in `W^{1,p}(Ω, m)`. -/
theorem convex_admissibleZeroGradOn (g : W1p m Ω p) (D_inf : Set E) :
    Convex ℝ (admissibleZeroGradOn g D_inf) := by
  intro v₁ hv₁ v₂ hv₂ a b ha hb hab
  refine ⟨convex_affineDirichletSet g hv₁.1 hv₂.1 ha hb hab, ?_⟩
  rw [map_add, map_smul, map_smul]
  filter_upwards [hv₁.2, hv₂.2, Lp.coeFn_add (a • W1p.gradient v₁) (b • W1p.gradient v₂),
    Lp.coeFn_smul a (W1p.gradient v₁), Lp.coeFn_smul b (W1p.gradient v₂)] with
    x h1 h2 hadd hsa hsb hxD
  rw [hadd, Pi.add_apply, hsa, hsb, Pi.smul_apply, Pi.smul_apply, h1 hxD, h2 hxD,
    smul_zero, smul_zero, add_zero]

/-- On every preconnected open subset `U ⊆ Ω ∩ D_inf`, any `v ∈ admissibleZeroGradOn g D_inf`
is almost everywhere constant on `U`. -/
theorem exists_value_ae_eq_const_on_open_subset_of_admissibleZeroGradOn {g : W1p m Ω p}
    {D_inf : Set E} {v : W1p m Ω p} (hv : v ∈ admissibleZeroGradOn g D_inf) {U : Opens E}
    (hUΩ : U ≤ Ω) (hUD : (U : Set E) ⊆ D_inf) (hUconn : IsPreconnected (U : Set E)) :
    ∃ c : ℝ, ∀ᵐ x ∂m.restrict U, W1p.value v x = c := by
  have hgrad_zero : W1p.gradient (W1p.restrictL hUΩ v) = 0 := Lp.eq_zero_iff_ae_eq_zero.mpr <| by
    have hv_U := ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr hUΩ) hv.2
    filter_upwards [W1p.gradient_restrictL_ae hUΩ v, hv_U,
      ae_restrict_mem U.isOpen.measurableSet] with x hres hzero hxU
    exact hres.trans (hzero (hUD hxU))
  obtain ⟨c, hc⟩ := W1p.exists_value_ae_eq_const_of_gradient_eq_zero hUconn hgrad_zero
  exact ⟨c, (W1p.value_restrictL_ae hUΩ v).symm.trans hc⟩

/-- **Bounded sublevels of `weightedPEnergy σ` on `admissibleZeroGradOn g D_inf`.** -/
theorem hasBoundedSublevelsOn_weightedPEnergy_zeroGradOn (hp1 : 1 < p) (hp_top : p ≠ ∞) {C_P : ℝ}
    (hP : SupportsPPoincare m Ω p C_P) {σ : E → ℝ} {c M : ℝ} (hc : 0 < c)
    (hσ_meas : AEStronglyMeasurable σ (m.restrict Ω))
    (hσ_bdd : ∀ᵐ x ∂m.restrict Ω, 0 ≤ σ x ∧ σ x ≤ M) {D_inf : Set E}
    (hσ_low : ∀ᵐ x ∂m.restrict Ω, x ∉ D_inf → c ≤ σ x) (g : W1p m Ω p) :
    HasBoundedSublevelsOn (weightedPEnergy σ : W1p m Ω p → ℝ) (admissibleZeroGradOn g D_inf) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  have hC1_pos : 0 < 1 + C_P := by linarith [(supportsPPoincare_iff.mp hP).1]
  refine hasBoundedSublevelsOn_iff.mpr fun t ↦ isBounded_iff_forall_norm_le.mpr
    ⟨‖g‖ + (1 + C_P) * ((max t 0 / c) ^ (1 / p.toReal) + ‖W1p.gradient g‖), fun v ⟨hv, hvt⟩ ↦ ?_⟩
  have hlow : c * ‖W1p.gradient v‖ ^ p.toReal ≤ weightedPEnergy σ v := by
    rw [weightedPEnergy, ← Lp.integral_norm_rpow_eq_norm_rpow hp0 hp_top, ← integral_const_mul]
    refine integral_mono_ae
      (((Lp.memLp (W1p.gradient v)).integrable_norm_rpow hp0 hp_top).const_mul c)
      (integrable_weighted_norm_rpow hp_top hσ_meas (norm_le_of_nonneg_le hσ_bdd) v) ?_
    filter_upwards [hσ_low, hv.2] with x hlow hzero
    by_cases hxD : x ∈ D_inf
    · rw [hzero hxD, norm_zero, Real.zero_rpow hp_pos.ne', mul_zero, mul_zero]
    · exact mul_le_mul_of_nonneg_right (hlow hxD) (Real.rpow_nonneg (norm_nonneg _) _)
  have hgrad_v : ‖W1p.gradient v‖ ≤ (max t 0 / c) ^ (1 / p.toReal) := by
    rw [← Real.rpow_rpow_inv (norm_nonneg (W1p.gradient v)) hp_pos.ne', ← one_div]
    exact Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _)
      ((le_div_iff₀ hc).mpr (by linarith [le_max_left t 0])) (by positivity)
  have hgrad_diff : ‖W1p.gradient (v - g)‖ ≤ (max t 0 / c) ^ (1 / p.toReal) + ‖W1p.gradient g‖ := by
    rw [map_sub]; exact (norm_sub_le _ _).trans (add_le_add_left hgrad_v _)
  have hdiff_norm : ‖v - g‖ ≤ (1 + C_P) * ((max t 0 / c) ^ (1 / p.toReal) + ‖W1p.gradient g‖) :=
    (hP.norm_le_one_add_mul_norm_gradient hv.1).trans
      (mul_le_mul_of_nonneg_left hgrad_diff hC1_pos.le)
  rw [(add_sub_cancel g v).symm]
  exact (norm_add_le g (v - g)).trans (add_le_add_right hdiff_norm ‖g‖)

private lemma sub_mem_w1p0_and_zeroGradOn {g v₁ v₂ : W1p m Ω p} {D_inf : Set E}
    (hv₁ : v₁ ∈ admissibleZeroGradOn g D_inf) (hv₂ : v₂ ∈ admissibleZeroGradOn g D_inf) :
    v₁ - v₂ ∈ w1p0Submodule m Ω p ∧
      ∀ᵐ x ∂m.restrict Ω, x ∈ D_inf → W1p.gradient (v₁ - v₂) x = 0 := by
  refine ⟨(show v₁ - v₂ = (v₁ - g) - (v₂ - g) by abel) ▸ Submodule.sub_mem _ hv₁.1 hv₂.1, ?_⟩
  rw [map_sub]
  filter_upwards [hv₁.2, hv₂.2, Lp.coeFn_sub (W1p.gradient v₁) (W1p.gradient v₂)] with
    x h1 h2 hs hxD
  rw [hs, Pi.sub_apply, h1 hxD, h2 hxD, sub_self]

/-- **Euler–Lagrange characterization on `admissibleZeroGradOn g D_inf`.** -/
theorem isMinOn_weightedPEnergy_iff_pairing_eq_zero (hp1 : 1 < p) (hp_top : p ≠ ∞) {σ : E → ℝ}
    {M : ℝ} (hσ_meas : AEStronglyMeasurable σ (m.restrict Ω))
    (hσ_bdd : ∀ᵐ x ∂m.restrict Ω, 0 ≤ σ x ∧ σ x ≤ M) {g : W1p m Ω p} {D_inf : Set E}
    {u : W1p m Ω p} (hu : u ∈ admissibleZeroGradOn g D_inf) :
    IsMinOn (weightedPEnergy σ) (admissibleZeroGradOn g D_inf) u ↔
      ∀ φ : W1p0 m Ω p, (∀ᵐ x ∂m.restrict Ω, x ∈ D_inf → W1p.gradient (φ : W1p m Ω p) x = 0) →
        weightedPLaplacePairing σ u (φ : W1p m Ω p) = 0 := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans hp1).ne' hp_top
  refine ⟨fun hmin φ hφD ↦ ?_, fun horth ↦ isMinOn_iff.mpr fun v hv ↦ ?_⟩
  · have hmin_line : IsLocalMin (fun t : ℝ ↦ weightedPDirichletEnergy σ (u + t • (φ : W1p m Ω p)))
        0 := Eventually.of_forall fun t ↦ by
      have hmem : u + t • (φ : W1p m Ω p) ∈ admissibleZeroGradOn g D_inf := by
        refine ⟨(show u + t • (φ : W1p m Ω p) - g = (u - g) + t • (φ : W1p m Ω p) by abel) ▸
          Submodule.add_mem _ hu.1 (Submodule.smul_mem _ t φ.property), ?_⟩
        rw [map_add, map_smul]
        filter_upwards [hu.2, hφD,
          Lp.coeFn_add (W1p.gradient u) (t • W1p.gradient (φ : W1p m Ω p)),
          Lp.coeFn_smul t (W1p.gradient (φ : W1p m Ω p))] with x hux hφx hadd hsm hxD
        rw [hadd, Pi.add_apply, hsm, Pi.smul_apply, hux hxD, hφx hxD, smul_zero, add_zero]
      simpa only [zero_smul, add_zero, weightedPDirichletEnergy] using
        div_le_div_of_nonneg_right (isMinOn_iff.mp hmin _ hmem) hp_pos.le
    exact hmin_line.hasDerivAt_eq_zero (hasDerivAt_weightedPDirichletEnergy_line hp1 hp_top
      hσ_meas (norm_le_of_nonneg_le hσ_bdd) u (φ : W1p m Ω p))
  · obtain ⟨hdiff_mem, hdiff_D⟩ := sub_mem_w1p0_and_zeroGradOn hv hu
    have hsub := weightedPDirichletEnergy_add_pairing_sub_le hp1 hp_top hσ_meas hσ_bdd u v
    rw [horth ⟨v - u, hdiff_mem⟩ hdiff_D, add_zero, weightedPDirichletEnergy,
      weightedPDirichletEnergy] at hsub
    exact (div_le_div_iff_of_pos_right hp_pos).mp hsub

/-- **Gradient uniqueness outside the insulator `D_0`.** Any two minimizers
`u₁, u₂ ∈ admissibleZeroGradOn g D_inf` of `weightedPEnergy σ` (when `0 < c ≤ σ` a.e. outside
`D_0 ∪ D_inf`) satisfy `u₁ - u₂ ∈ W^{1,p}_0(Ω, m)` and `∇u₁ = ∇u₂` a.e. outside `D_0`. -/
theorem ae_gradient_eq_outside_of_isMinOn_weightedPEnergy (hp1 : 1 < p) (hp_top : p ≠ ∞)
    {σ : E → ℝ} {c M : ℝ} (hc : 0 < c) (hσ_meas : AEStronglyMeasurable σ (m.restrict Ω))
    (hσ_bdd : ∀ᵐ x ∂m.restrict Ω, 0 ≤ σ x ∧ σ x ≤ M) {D_0 D_inf : Set E}
    (hσ_low : ∀ᵐ x ∂m.restrict Ω, x ∉ D_0 → x ∉ D_inf → c ≤ σ x) {g u₁ u₂ : W1p m Ω p}
    (hu₁ : u₁ ∈ admissibleZeroGradOn g D_inf) (hu₂ : u₂ ∈ admissibleZeroGradOn g D_inf)
    (hmin₁ : IsMinOn (weightedPEnergy σ) (admissibleZeroGradOn g D_inf) u₁)
    (hmin₂ : IsMinOn (weightedPEnergy σ) (admissibleZeroGradOn g D_inf) u₂) :
    u₁ - u₂ ∈ w1p0Submodule m Ω p ∧
      ∀ᵐ x ∂m.restrict Ω, x ∉ D_0 → W1p.gradient u₁ x = W1p.gradient u₂ x := by
  have hp_gt : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hp_top hp1
  have hnorm := norm_le_of_nonneg_le hσ_bdd
  obtain ⟨hdiff_mem, hdiff_D⟩ := sub_mem_w1p0_and_zeroGradOn hu₁ hu₂
  have hp1_0 := (isMinOn_weightedPEnergy_iff_pairing_eq_zero hp1 hp_top hσ_meas hσ_bdd hu₁).mp
    hmin₁ ⟨u₁ - u₂, hdiff_mem⟩ hdiff_D
  have hp2_0 := (isMinOn_weightedPEnergy_iff_pairing_eq_zero hp1 hp_top hσ_meas hσ_bdd hu₂).mp
    hmin₂ ⟨u₁ - u₂, hdiff_mem⟩ hdiff_D
  have hint₁ := integrable_weighted_inner_pLaplaceVec hp1 hp_top hσ_meas hnorm u₁ (u₁ - u₂)
  have hint₂ := integrable_weighted_inner_pLaplaceVec hp1 hp_top hσ_meas hnorm u₂ (u₁ - u₂)
  set φ : E → ℝ := fun x ↦ σ x *
    ⟪pLaplaceVec p.toReal (W1p.gradient u₁ x) - pLaplaceVec p.toReal (W1p.gradient u₂ x),
      W1p.gradient u₁ x - W1p.gradient u₂ x⟫_ℝ
  have hφ_ae : (fun x ↦
      σ x * ⟪pLaplaceVec p.toReal (W1p.gradient u₁ x), W1p.gradient (u₁ - u₂) x⟫_ℝ -
      σ x * ⟪pLaplaceVec p.toReal (W1p.gradient u₂ x), W1p.gradient (u₁ - u₂) x⟫_ℝ)
      =ᵐ[m.restrict Ω] φ :=
    (map_sub W1p.gradient u₁ u₂ ▸ Lp.coeFn_sub (W1p.gradient u₁) (W1p.gradient u₂)).mono
      fun _ hx ↦ by dsimp only [φ]; rw [hx, Pi.sub_apply, ← mul_sub, inner_sub_left]
  have hφ_zero : φ =ᵐ[m.restrict Ω] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae
      (hσ_bdd.mono fun _ hσx ↦ mul_nonneg hσx.1 (inner_pLaplaceVec_sub_nonneg hp_gt _ _))
      ((hint₁.sub hint₂).congr hφ_ae)).mp (by
      rw [← integral_congr_ae hφ_ae, integral_sub hint₁ hint₂, ← weightedPLaplacePairing_def,
        ← weightedPLaplacePairing_def, hp1_0, hp2_0, sub_self])
  refine ⟨hdiff_mem, ?_⟩
  filter_upwards [hφ_zero, hσ_low, hu₁.2, hu₂.2] with x hφx hlow h1D h2D hx0
  by_cases hxD : x ∈ D_inf
  · rw [h1D hxD, h2D hxD]
  · exact (inner_pLaplaceVec_sub_eq_zero_iff hp_gt).mp
      ((mul_eq_zero.mp hφx).resolve_left (hc.trans_le (hlow hx0 hxD)).ne')

/-- **Uniqueness of minimizers on `admissibleZeroGradOn g D_inf`** (`1 < p < ∞`). -/
theorem eq_of_isMinOn_weightedPEnergy_zeroGradOn (hp1 : 1 < p) (hp_top : p ≠ ∞) {C_P : ℝ}
    (hP : SupportsPPoincare m Ω p C_P) {σ : E → ℝ} {c M : ℝ} (hc : 0 < c)
    (hσ_meas : AEStronglyMeasurable σ (m.restrict Ω))
    (hσ_bdd : ∀ᵐ x ∂m.restrict Ω, 0 ≤ σ x ∧ σ x ≤ M) {D_inf : Set E}
    (hσ_low : ∀ᵐ x ∂m.restrict Ω, x ∉ D_inf → c ≤ σ x) {g u₁ u₂ : W1p m Ω p}
    (hu₁ : u₁ ∈ admissibleZeroGradOn g D_inf) (hu₂ : u₂ ∈ admissibleZeroGradOn g D_inf)
    (hmin₁ : IsMinOn (weightedPEnergy σ) (admissibleZeroGradOn g D_inf) u₁)
    (hmin₂ : IsMinOn (weightedPEnergy σ) (admissibleZeroGradOn g D_inf) u₂) : u₁ = u₂ := by
  obtain ⟨hdiff_mem, hgrad_ae⟩ := ae_gradient_eq_outside_of_isMinOn_weightedPEnergy hp1 hp_top hc
    hσ_meas hσ_bdd (D_0 := ∅) (hσ_low.mono fun _ h _ ↦ h) hu₁ hu₂ hmin₁ hmin₂
  exact sub_eq_zero.mp <| hP.eq_zero_of_gradient_eq_zero hdiff_mem <| by
    rw [map_sub, Lp.ext (hgrad_ae.mono fun _ h ↦ h (notMem_empty _)), sub_self]

/-- **Direct Method Existence & Uniqueness with `D_∞` constraint (`1 < p < ∞`).** -/
theorem existsUnique_isMinOn_weightedPEnergy_zeroGradOn (hp1 : 1 < p) (hp_top : p ≠ ∞) {C_P : ℝ}
    (hP : SupportsPPoincare m Ω p C_P) {σ : E → ℝ} {c M : ℝ} (hc : 0 < c)
    (hσ_meas : AEStronglyMeasurable σ (m.restrict Ω))
    (hσ_bdd : ∀ᵐ x ∂m.restrict Ω, 0 ≤ σ x ∧ σ x ≤ M) {D_inf : Set E}
    (hσ_low : ∀ᵐ x ∂m.restrict Ω, x ∉ D_inf → c ≤ σ x) {g : W1p m Ω p}
    (hg : g ∈ admissibleZeroGradOn g D_inf) :
    ∃! u : W1p m Ω p, u ∈ admissibleZeroGradOn g D_inf ∧
      IsMinOn (weightedPEnergy σ) (admissibleZeroGradOn g D_inf) u := by
  let A := admissibleZeroGradOn g D_inf
  have hA_closed := isClosed_admissibleZeroGradOn g D_inf
  have hA_conv := convex_admissibleZeroGradOn g D_inf
  have hqconv : QuasiconvexOn ℝ A (weightedPEnergy σ : W1p m Ω p → ℝ) :=
    ((convexOn_univ_weightedPEnergy hp_top hσ_meas hσ_bdd).subset (subset_univ A)
      hA_conv).quasiconvexOn
  obtain ⟨u₀, hu₀A, hmin₀⟩ :=
    hqconv.exists_isMinOn_of_isClosed (W1p.surjective_inclusionInDoubleDual hp1 hp_top)
      (continuous_weightedPEnergy hp1 hp_top hσ_meas hσ_bdd).continuousOn.lowerSemicontinuousOn
      ⟨g, hg⟩ hA_conv hA_closed
      (hasBoundedSublevelsOn_weightedPEnergy_zeroGradOn hp1 hp_top hP hc hσ_meas hσ_bdd hσ_low g)
  exact ⟨u₀, ⟨hu₀A, hmin₀⟩, fun u₁ ⟨hu₁A, hmin₁⟩ ↦
    eq_of_isMinOn_weightedPEnergy_zeroGradOn hp1 hp_top hP hc hσ_meas hσ_bdd hσ_low hu₁A hu₀A
      hmin₁ hmin₀⟩

/-- **Unique solvability of the uniformly elliptic weighted `p`-Laplace Dirichlet problem**
(`D_inf = ∅`, `1 < p < ∞`). -/
theorem existsUnique_isWeakWeightedPLaplaceDirichletSol (hp1 : 1 < p) (hp_top : p ≠ ∞) {C_P : ℝ}
    (hP : SupportsPPoincare m Ω p C_P) {σ : E → ℝ} {c M : ℝ} (hc : 0 < c)
    (hσ_meas : AEStronglyMeasurable σ (m.restrict Ω))
    (hσ_bdd : ∀ᵐ x ∂m.restrict Ω, c ≤ σ x ∧ σ x ≤ M) (g : W1p m Ω p) :
    ∃! u : W1p m Ω p, IsWeakWeightedPLaplaceDirichletSol σ g u := by
  have hσ_nn : ∀ᵐ x ∂m.restrict Ω, 0 ≤ σ x ∧ σ x ≤ M :=
    hσ_bdd.mono fun _ h ↦ ⟨hc.le.trans h.1, h.2⟩
  obtain ⟨u₀, ⟨hu₀A, hmin₀⟩, huniq⟩ := existsUnique_isMinOn_weightedPEnergy_zeroGradOn hp1 hp_top hP
    hc hσ_meas hσ_nn (D_inf := ∅) (hσ_bdd.mono fun _ h _ ↦ h.1) (by simp [admissibleZeroGradOn])
  have hiff : ∀ u, IsWeakWeightedPLaplaceDirichletSol σ g u ↔
      u ∈ admissibleZeroGradOn g ∅ ∧ IsMinOn (weightedPEnergy σ) (admissibleZeroGradOn g ∅) u :=
    fun u ↦ by
      rw [isWeakWeightedPLaplaceDirichletSol_iff]
      refine ⟨fun ⟨hmem, horth⟩ ↦ ?_, fun ⟨hmem, hmin⟩ ↦ ⟨hmem.1, fun φ ↦
        (isMinOn_weightedPEnergy_iff_pairing_eq_zero hp1 hp_top hσ_meas hσ_nn hmem).mp hmin φ
          (Eventually.of_forall fun _ h ↦ False.elim h)⟩⟩
      have hA : u ∈ admissibleZeroGradOn g ∅ := by simpa [admissibleZeroGradOn] using hmem
      exact ⟨hA, (isMinOn_weightedPEnergy_iff_pairing_eq_zero hp1 hp_top hσ_meas hσ_nn hA).mpr
        fun φ _ ↦ horth φ⟩
  exact ⟨u₀, (hiff u₀).mpr ⟨hu₀A, hmin₀⟩, fun u₁ hu₁ ↦ huniq u₁ ((hiff u₁).mp hu₁)⟩

private lemma weightedPEnergy_eq_restrictL_of_ae_zero_outside (hp_top : p ≠ ∞) {Ω' : Opens E}
    (hΩ' : Ω' ≤ Ω) {σ : E → ℝ} {M : ℝ} (hσ_meas : AEStronglyMeasurable σ (m.restrict Ω))
    (hσ_bdd : ∀ᵐ x ∂m.restrict Ω, 0 ≤ σ x ∧ σ x ≤ M)
    (hσ_zero : ∀ᵐ x ∂m.restrict Ω, x ∉ (Ω' : Set E) → σ x = 0) (v : W1p m Ω p) :
    weightedPEnergy σ v = weightedPEnergy σ (W1p.restrictL hΩ' v) := by
  have hint := integrable_weighted_norm_rpow hp_top hσ_meas (norm_le_of_nonneg_le hσ_bdd) v
  rw [weightedPEnergy, weightedPEnergy]
  have hsplit := (integral_add_compl Ω'.isOpen.measurableSet hint).symm
  have hcompl0 : ∫ x in (Ω' : Set E)ᶜ, σ x * ‖W1p.gradient v x‖ ^ p.toReal ∂m.restrict Ω = 0 :=
    setIntegral_eq_zero_of_ae_eq_zero <| hσ_zero.mono fun _ hx hxmem ↦ by rw [hx hxmem, zero_mul]
  rw [hcompl0, add_zero,
    Measure.restrict_restrict_of_subset (SetLike.coe_subset_coe.mpr hΩ')] at hsplit
  rw [hsplit]
  exact integral_congr_ae <| (W1p.gradient_restrictL_ae hΩ' v).mono fun _ hx ↦ by
    dsimp only; rw [hx]

/-- **Extension-based existence with insulator (`D_0`) and perfect conductor (`D_∞`).** -/
theorem exists_isMinOn_weightedPEnergy_with_insulator_of_extension (hp1 : 1 < p) (hp_top : p ≠ ∞)
    {Ω' : Opens E} (hΩ' : Ω' ≤ Ω) {C_P : ℝ} (hP' : SupportsPPoincare m Ω' p C_P)
    {σ : E → ℝ} {c M : ℝ} (hc : 0 < c) (hσ_meas : AEStronglyMeasurable σ (m.restrict Ω))
    (hσ_bdd : ∀ᵐ x ∂m.restrict Ω, 0 ≤ σ x ∧ σ x ≤ M)
    (hσ_zero : ∀ᵐ x ∂m.restrict Ω, x ∉ (Ω' : Set E) → σ x = 0) {D_inf : Set E}
    (hσ_low' : ∀ᵐ x ∂m.restrict Ω', x ∉ D_inf → c ≤ σ x) {g : W1p m Ω p}
    (hg : g ∈ admissibleZeroGradOn g D_inf)
    (hres_mem : ∀ v ∈ admissibleZeroGradOn g D_inf,
      W1p.restrictL hΩ' v ∈ admissibleZeroGradOn (W1p.restrictL hΩ' g) D_inf)
    (hext : ∀ u' ∈ admissibleZeroGradOn (W1p.restrictL hΩ' g) D_inf,
      ∃ u ∈ admissibleZeroGradOn g D_inf, W1p.restrictL hΩ' u = u') :
    ∃ u ∈ admissibleZeroGradOn g D_inf,
      IsMinOn (weightedPEnergy σ) (admissibleZeroGradOn g D_inf) u := by
  have hsub : (Ω' : Set E) ⊆ (Ω : Set E) := SetLike.coe_subset_coe.mpr hΩ'
  obtain ⟨u', ⟨hu'A, hmin'⟩, -⟩ := existsUnique_isMinOn_weightedPEnergy_zeroGradOn hp1 hp_top hP'
    hc (hσ_meas.mono_measure (Measure.restrict_mono hsub le_rfl))
    (ae_restrict_of_ae_restrict_of_subset hsub hσ_bdd) hσ_low' (hres_mem g hg)
  obtain ⟨u, huA, hru⟩ := hext u' hu'A
  refine ⟨u, huA, isMinOn_iff.mpr fun v hv ↦ ?_⟩
  rw [weightedPEnergy_eq_restrictL_of_ae_zero_outside hp_top hΩ' hσ_meas hσ_bdd hσ_zero u,
    weightedPEnergy_eq_restrictL_of_ae_zero_outside hp_top hΩ' hσ_meas hσ_bdd hσ_zero v, hru]
  exact isMinOn_iff.mp hmin' (W1p.restrictL hΩ' v) (hres_mem v hv)

/-- **Extended-real existence with insulator (`D_0`) and perfect conductor (`D_∞`).** -/
theorem exists_isMinOn_ennWeightedPEnergy_with_insulator_of_extension (hp1 : 1 < p) (hp_top : p ≠ ∞)
    {Ω' : Opens E} (hΩ' : Ω' ≤ Ω) {C_P : ℝ} (hP' : SupportsPPoincare m Ω' p C_P)
    {σ : E → ℝ} {c M : ℝ} (hc : 0 < c) (hσ_meas : AEStronglyMeasurable σ (m.restrict Ω))
    (hσ_bdd : ∀ᵐ x ∂m.restrict Ω, 0 ≤ σ x ∧ σ x ≤ M)
    (hσ_zero : ∀ᵐ x ∂m.restrict Ω, x ∉ (Ω' : Set E) → σ x = 0) {D_inf : Set E}
    (hσ_low' : ∀ᵐ x ∂m.restrict Ω', x ∉ D_inf → c ≤ σ x)
    {σ_enn : E → ℝ≥0∞} (hσ_enn_meas : AEMeasurable σ_enn (m.restrict Ω))
    (hσ_enn_top : ∀ᵐ x ∂m.restrict Ω, x ∈ D_inf → σ_enn x = ⊤)
    (hσ_enn_fin : ∀ᵐ x ∂m.restrict Ω, x ∉ D_inf → σ_enn x = ENNReal.ofReal (σ x))
    {g : W1p m Ω p} (hg : g ∈ admissibleZeroGradOn g D_inf)
    (hres_mem : ∀ v ∈ admissibleZeroGradOn g D_inf,
      W1p.restrictL hΩ' v ∈ admissibleZeroGradOn (W1p.restrictL hΩ' g) D_inf)
    (hext : ∀ u' ∈ admissibleZeroGradOn (W1p.restrictL hΩ' g) D_inf,
      ∃ u ∈ admissibleZeroGradOn g D_inf, W1p.restrictL hΩ' u = u') :
    ∃ u ∈ admissibleZeroGradOn g D_inf,
      ennWeightedPEnergy σ_enn u < ⊤ ∧
        IsMinOn (ennWeightedPEnergy σ_enn) {v | v - g ∈ w1p0Submodule m Ω p} u := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans hp1).ne' hp_top
  obtain ⟨u, huA, hmin⟩ := exists_isMinOn_weightedPEnergy_with_insulator_of_extension hp1 hp_top hΩ'
    hP' hc hσ_meas hσ_bdd hσ_zero hσ_low' hg hres_mem hext
  have hagree : ∀ v ∈ admissibleZeroGradOn g D_inf,
      ennWeightedPEnergy σ_enn v = ENNReal.ofReal (weightedPEnergy σ v) := fun v hv ↦ by
    rw [← ennWeightedPEnergy_eq_ofReal_weightedPEnergy hp_top hσ_meas hσ_bdd v,
      ennWeightedPEnergy, ennWeightedPEnergy]
    refine lintegral_congr_ae ?_
    filter_upwards [hσ_enn_fin, hv.2] with x hfin hvD
    by_cases hxD : x ∈ D_inf
    · rw [hvD hxD, eNorm_zero, ENNReal.zero_rpow_of_pos hp_pos, mul_zero, mul_zero]
    · rw [hfin hxD]
  refine ⟨u, huA, (hagree u huA).symm ▸ ENNReal.ofReal_lt_top, isMinOn_iff.mpr fun v hv ↦ ?_⟩
  by_cases hfin : ennWeightedPEnergy σ_enn v < ⊤
  · have hvA : v ∈ admissibleZeroGradOn g D_inf := ⟨hv, by
      filter_upwards [ennWeightedPEnergy_lt_top_imp_gradient_ae_eq_zero_on_infty hp_top hσ_enn_meas
        hfin, hσ_enn_top] with x h1 h2 hxD using h1 (h2 hxD)⟩
    rw [hagree u huA, hagree v hvA]
    exact ENNReal.ofReal_le_ofReal (isMinOn_iff.mp hmin v hvA)
  · rw [not_lt, top_le_iff] at hfin; rw [hfin]; exact le_top

end DirectMethodAndExtremeConductors

/-! ### Pointwise and integral two-sided monotonicity inequalities -/

section Monotonicity

/-- **Pointwise lower monotonicity inequality.** For `1 < p`, `0 < s₀, s₁`, and `ξ₀, ξ₁ : E`,
`(p - 1) * (s₀ / s₁^(1/(p-1))) * (s₁^(1/(p-1)) - s₀^(1/(p-1))) * ‖ξ₀‖^p +`
`p * s₀ * ⟪J_p(ξ₀), ξ₁ - ξ₀⟫ ≤ s₁ * ‖ξ₁‖^p - s₀ * ‖ξ₀‖^p`. -/
theorem weighted_monotonicity_pointwise_lower {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {p s₀ s₁ : ℝ} (hp : 1 < p) (hs₀ : 0 < s₀) (hs₁ : 0 < s₁)
    (ξ₀ ξ₁ : E) :
    (p - 1) * (s₀ / s₁ ^ (1 / (p - 1))) * (s₁ ^ (1 / (p - 1)) - s₀ ^ (1 / (p - 1))) * ‖ξ₀‖ ^ p +
      p * s₀ * ⟪pLaplaceVec p ξ₀, ξ₁ - ξ₀⟫_ℝ ≤ s₁ * ‖ξ₁‖ ^ p - s₀ * ‖ξ₀‖ ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  set α : ℝ := (s₀ / s₁) ^ (1 / (p - 1))
  have hα_pos : 0 < α := Real.rpow_pos_of_pos (div_pos hs₀ hs₁) _
  have hscale : p * s₁ * (‖α • ξ₀‖ ^ p / p + ⟪pLaplaceVec p (α • ξ₀), ξ₁ - α • ξ₀⟫_ℝ) ≤
      s₁ * ‖ξ₁‖ ^ p := (mul_le_mul_of_nonneg_left
    (rpow_div_add_inner_pLaplaceVec_le hp (α • ξ₀) ξ₁) (mul_pos hp0 hs₁).le).trans_eq
    (by field_simp [hp0.ne'])
  have hα_p1 : α ^ (p - 1) = s₀ / s₁ := by
    dsimp only [α]
    rw [← Real.rpow_mul (div_pos hs₀ hs₁).le, one_div_mul_cancel hp1.ne', Real.rpow_one]
  have hs₁_αp1 : s₁ * α ^ (p - 1) = s₀ := by rw [hα_p1]; field_simp [hs₁.ne']
  have hs₁_αp : s₁ * α ^ p = s₀ * α := by
    rw [show p = (p - 1) + 1 by ring, Real.rpow_add hα_pos, Real.rpow_one, ← mul_assoc, hs₁_αp1]
  have hinner : ⟪pLaplaceVec p (α • ξ₀), ξ₁ - α • ξ₀⟫_ℝ =
      α ^ (p - 1) * (⟪pLaplaceVec p ξ₀, ξ₁ - ξ₀⟫_ℝ + (1 - α) * ‖ξ₀‖ ^ p) := by
    rw [pLaplaceVec_smul_of_nonneg hp hα_pos.le ξ₀, real_inner_smul_left]; congr 1
    rw [show ξ₁ - α • ξ₀ = (ξ₁ - ξ₀) + (1 - α) • ξ₀ by rw [sub_smul, one_smul]; abel,
      inner_add_right, real_inner_smul_right, inner_pLaplaceVec_self hp]
  rw [norm_smul, Real.norm_of_nonneg hα_pos.le, Real.mul_rpow hα_pos.le (norm_nonneg _), hinner,
    mul_add, show p * s₁ * (α ^ p * ‖ξ₀‖ ^ p / p) = (s₁ * α ^ p) * ‖ξ₀‖ ^ p by field_simp [hp0.ne'],
    hs₁_αp, show p * s₁ * (α ^ (p - 1) * (⟪pLaplaceVec p ξ₀, ξ₁ - ξ₀⟫_ℝ + (1 - α) * ‖ξ₀‖ ^ p)) =
      p * (s₁ * α ^ (p - 1)) * (⟪pLaplaceVec p ξ₀, ξ₁ - ξ₀⟫_ℝ + (1 - α) * ‖ξ₀‖ ^ p) by ring,
    hs₁_αp1] at hscale
  have hs₁r_pos : 0 < s₁ ^ (1 / (p - 1)) := Real.rpow_pos_of_pos hs₁ _
  have hcoeff : (p - 1) * (s₀ / s₁ ^ (1 / (p - 1))) *
      (s₁ ^ (1 / (p - 1)) - s₀ ^ (1 / (p - 1))) = (p - 1) * s₀ * (1 - α) := by
    rw [show α = s₀ ^ (1 / (p - 1)) / s₁ ^ (1 / (p - 1)) from
      Real.div_rpow hs₀.le hs₁.le (1 / (p - 1))]
    field_simp [hs₁r_pos.ne']
  rw [hcoeff]; linarith

/-- **General measure-space integral two-sided monotonicity inequalities.** -/
theorem integral_weighted_monotonicity_bounds {X E : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {p : ℝ} (hp : 1 < p)
    {σ₀ σ₁ : X → ℝ} {g₀ g₁ : X → E}
    (hσ₀_pos : ∀ᵐ x ∂μ, 0 < σ₀ x) (hσ₁_pos : ∀ᵐ x ∂μ, 0 < σ₁ x)
    (hint₀ : Integrable (fun x ↦ σ₀ x * ‖g₀ x‖ ^ p) μ)
    (hint₁ : Integrable (fun x ↦ σ₁ x * ‖g₁ x‖ ^ p) μ)
    (hint₁₀ : Integrable (fun x ↦ σ₁ x * ‖g₀ x‖ ^ p) μ)
    (hint_pair : Integrable (fun x ↦ σ₀ x * ⟪pLaplaceVec p (g₀ x), g₁ x - g₀ x⟫_ℝ) μ)
    (hint_low : Integrable (fun x ↦ (σ₀ x / σ₁ x ^ (1 / (p - 1))) *
      (σ₁ x ^ (1 / (p - 1)) - σ₀ x ^ (1 / (p - 1))) * ‖g₀ x‖ ^ p) μ)
    (horth : ∫ x, σ₀ x * ⟪pLaplaceVec p (g₀ x), g₁ x - g₀ x⟫_ℝ ∂μ = 0)
    (hmin₁ : ∫ x, σ₁ x * ‖g₁ x‖ ^ p ∂μ ≤ ∫ x, σ₁ x * ‖g₀ x‖ ^ p ∂μ) :
    (p - 1) * ∫ x, (σ₀ x / σ₁ x ^ (1 / (p - 1))) *
        (σ₁ x ^ (1 / (p - 1)) - σ₀ x ^ (1 / (p - 1))) * ‖g₀ x‖ ^ p ∂μ ≤
      (∫ x, σ₁ x * ‖g₁ x‖ ^ p ∂μ) - (∫ x, σ₀ x * ‖g₀ x‖ ^ p ∂μ) ∧
    (∫ x, σ₁ x * ‖g₁ x‖ ^ p ∂μ) - (∫ x, σ₀ x * ‖g₀ x‖ ^ p ∂μ) ≤
      ∫ x, (σ₁ x - σ₀ x) * ‖g₀ x‖ ^ p ∂μ := by
  constructor
  · have hstep := integral_mono_ae ((hint_low.const_mul (p - 1)).add (hint_pair.const_mul p))
      (hint₁.sub hint₀) (by
        filter_upwards [hσ₀_pos, hσ₁_pos] with x h0 h1
        simpa [Pi.add_apply, Pi.sub_apply, mul_assoc] using
          weighted_monotonicity_pointwise_lower hp h0 h1 (g₀ x) (g₁ x))
    change ∫ x, ((p - 1) * ((σ₀ x / σ₁ x ^ (1 / (p - 1))) *
        (σ₁ x ^ (1 / (p - 1)) - σ₀ x ^ (1 / (p - 1))) * ‖g₀ x‖ ^ p) +
        p * (σ₀ x * ⟪pLaplaceVec p (g₀ x), g₁ x - g₀ x⟫_ℝ)) ∂μ ≤
      ∫ x, (σ₁ x * ‖g₁ x‖ ^ p - σ₀ x * ‖g₀ x‖ ^ p) ∂μ at hstep
    rw [integral_add (hint_low.const_mul (p - 1)) (hint_pair.const_mul p),
      integral_const_mul, integral_const_mul, horth, mul_zero, add_zero,
      integral_sub hint₁ hint₀] at hstep
    exact hstep
  · have hsub : ∫ x, (σ₁ x - σ₀ x) * ‖g₀ x‖ ^ p ∂μ =
        (∫ x, σ₁ x * ‖g₀ x‖ ^ p ∂μ) - (∫ x, σ₀ x * ‖g₀ x‖ ^ p ∂μ) := by
      simp_rw [sub_mul]; exact integral_sub hint₁₀ hint₀
    linarith

/-- **Sobolev two-sided monotonicity inequalities.** For `1 < p < ∞`, measurable `0 < c ≤ σ₀, σ₁`
bounded above by `M` a.e. on `Ω`, and weak solutions `u₀, u₁ ∈ W^{1,p}(Ω, m)` with boundary data
`u₁ - u₀ ∈ W^{1,p}_0(Ω, m)`, `(p - 1) * ∫_Ω (σ₀ / σ₁^(1/(p-1))) * (σ₁^(1/(p-1)) - σ₀^(1/(p-1))) *`
`‖∇u₀‖^p ≤ weightedPEnergy σ₁ u₁ - weightedPEnergy σ₀ u₀ ≤ ∫_Ω (σ₁ - σ₀) * ‖∇u₀‖^p`. -/
theorem weightedPEnergy_monotonicity_bounds {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] {m : Measure E}
    [m.IsAddHaarMeasure] {Ω : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ∞)
    {σ₀ σ₁ : E → ℝ} {c M : ℝ} (hc : 0 < c)
    (hσ₀_meas : AEStronglyMeasurable σ₀ (m.restrict Ω))
    (hσ₁_meas : AEStronglyMeasurable σ₁ (m.restrict Ω))
    (hσ₀_bdd : ∀ᵐ x ∂m.restrict Ω, c ≤ σ₀ x ∧ σ₀ x ≤ M)
    (hσ₁_bdd : ∀ᵐ x ∂m.restrict Ω, c ≤ σ₁ x ∧ σ₁ x ≤ M)
    {u₀ u₁ : W1p m Ω p} (hdiff_mem : u₁ - u₀ ∈ w1p0Submodule m Ω p)
    (hu₀ : ∀ φ : W1p0 m Ω p, weightedPLaplacePairing σ₀ u₀ (φ : W1p m Ω p) = 0)
    (hu₁ : ∀ φ : W1p0 m Ω p, weightedPLaplacePairing σ₁ u₁ (φ : W1p m Ω p) = 0) :
    (p.toReal - 1) * ∫ x, (σ₀ x / σ₁ x ^ (1 / (p.toReal - 1))) *
        (σ₁ x ^ (1 / (p.toReal - 1)) - σ₀ x ^ (1 / (p.toReal - 1))) *
        ‖W1p.gradient u₀ x‖ ^ p.toReal ∂m.restrict Ω ≤
      weightedPEnergy σ₁ u₁ - weightedPEnergy σ₀ u₀ ∧
    weightedPEnergy σ₁ u₁ - weightedPEnergy σ₀ u₀ ≤
      ∫ x, (σ₁ x - σ₀ x) * ‖W1p.gradient u₀ x‖ ^ p.toReal ∂m.restrict Ω := by
  have hp_gt : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hp_top hp1
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  have hσ₀_nn : ∀ᵐ x ∂m.restrict Ω, 0 ≤ σ₀ x ∧ σ₀ x ≤ M :=
    hσ₀_bdd.mono fun _ h ↦ ⟨hc.le.trans h.1, h.2⟩
  have hσ₁_nn : ∀ᵐ x ∂m.restrict Ω, 0 ≤ σ₁ x ∧ σ₁ x ≤ M :=
    hσ₁_bdd.mono fun _ h ↦ ⟨hc.le.trans h.1, h.2⟩
  have hsub : ⇑(W1p.gradient (u₁ - u₀)) =ᵐ[m.restrict Ω]
      ⇑(W1p.gradient u₁) - ⇑(W1p.gradient u₀) :=
    map_sub W1p.gradient u₁ u₀ ▸ Lp.coeFn_sub (W1p.gradient u₁) (W1p.gradient u₀)
  have horth : ∫ x, σ₀ x * ⟪pLaplaceVec p.toReal (W1p.gradient u₀ x),
      W1p.gradient u₁ x - W1p.gradient u₀ x⟫_ℝ ∂m.restrict Ω = 0 := by
    rw [← hu₀ ⟨u₁ - u₀, hdiff_mem⟩, weightedPLaplacePairing]
    exact integral_congr_ae <| hsub.mono fun _ hx ↦ by dsimp only; rw [hx, Pi.sub_apply]
  have hmin₁ : weightedPEnergy σ₁ u₁ ≤ weightedPEnergy σ₁ u₀ := by
    have hu₁A : u₁ ∈ admissibleZeroGradOn u₀ ∅ := by simpa [admissibleZeroGradOn] using hdiff_mem
    exact isMinOn_iff.mp ((isMinOn_weightedPEnergy_iff_pairing_eq_zero hp1 hp_top hσ₁_meas
      hσ₁_nn hu₁A).mpr fun φ _ ↦ hu₁ φ) u₀ (by simp [admissibleZeroGradOn])
  have hcont_rpow : Continuous (fun r : ℝ ↦ r ^ (1 / (p.toReal - 1))) :=
    continuous_id.rpow_const fun _ ↦ Or.inr (by positivity)
  have hweight_meas : AEStronglyMeasurable
      (fun x ↦ (σ₀ x / σ₁ x ^ (1 / (p.toReal - 1))) *
        (σ₁ x ^ (1 / (p.toReal - 1)) - σ₀ x ^ (1 / (p.toReal - 1)))) (m.restrict Ω) :=
    ((hσ₀_meas.aemeasurable.div
      (hcont_rpow.comp_aestronglyMeasurable hσ₁_meas).aemeasurable).mul
      ((hcont_rpow.comp_aestronglyMeasurable hσ₁_meas).sub
        (hcont_rpow.comp_aestronglyMeasurable hσ₀_meas)).aemeasurable).aestronglyMeasurable
  have hM_pos : 0 < max M c := lt_of_lt_of_le hc (le_max_right M c)
  have hcr_pos : 0 < c ^ (1 / (p.toReal - 1)) := Real.rpow_pos_of_pos hc _
  have hweight_bdd : ∀ᵐ x ∂m.restrict Ω,
      ‖(σ₀ x / σ₁ x ^ (1 / (p.toReal - 1))) *
        (σ₁ x ^ (1 / (p.toReal - 1)) - σ₀ x ^ (1 / (p.toReal - 1)))‖ ≤
        (max M c / c ^ (1 / (p.toReal - 1))) * (2 * (max M c) ^ (1 / (p.toReal - 1))) := by
    filter_upwards [hσ₀_bdd, hσ₁_bdd] with x h0 h1
    have hnn_exp : 0 ≤ 1 / (p.toReal - 1) := by positivity
    have h1r_low := Real.rpow_le_rpow hc.le h1.1 hnn_exp
    have h1r_hi := Real.rpow_le_rpow (hc.le.trans h1.1) (h1.2.trans (le_max_left M c)) hnn_exp
    have h0r_hi := Real.rpow_le_rpow (hc.le.trans h0.1) (h0.2.trans (le_max_left M c)) hnn_exp
    rw [norm_mul, Real.norm_of_nonneg (div_nonneg (hc.le.trans h0.1) (Real.rpow_nonneg
      (hc.le.trans h1.1) _)), Real.norm_eq_abs]
    refine mul_le_mul (div_le_div₀ hM_pos.le (h0.2.trans (le_max_left M c)) hcr_pos h1r_low) ?_
      (abs_nonneg _) (by positivity)
    have := abs_sub (σ₁ x ^ (1 / (p.toReal - 1))) (σ₀ x ^ (1 / (p.toReal - 1)))
    rw [abs_of_nonneg (Real.rpow_nonneg (hc.le.trans h1.1) _),
      abs_of_nonneg (Real.rpow_nonneg (hc.le.trans h0.1) _)] at this; linarith
  exact integral_weighted_monotonicity_bounds hp_gt
    (hσ₀_bdd.mono fun _ h ↦ hc.trans_le h.1) (hσ₁_bdd.mono fun _ h ↦ hc.trans_le h.1)
    (integrable_weighted_norm_rpow hp_top hσ₀_meas (norm_le_of_nonneg_le hσ₀_nn) u₀)
    (integrable_weighted_norm_rpow hp_top hσ₁_meas (norm_le_of_nonneg_le hσ₁_nn) u₁)
    (integrable_weighted_norm_rpow hp_top hσ₁_meas (norm_le_of_nonneg_le hσ₁_nn) u₀)
    ((integrable_weighted_inner_pLaplaceVec hp1 hp_top hσ₀_meas (norm_le_of_nonneg_le hσ₀_nn)
      u₀ (u₁ - u₀)).congr (hsub.mono fun _ hx ↦ by dsimp only; rw [hx, Pi.sub_apply]))
    (((Lp.memLp (W1p.gradient u₀)).integrable_norm_rpow hp0 hp_top).bdd_mul hweight_meas
      hweight_bdd) horth hmin₁

end Monotonicity

/-! ### $p$-Poincaré inequality on arbitrary bounded open domains -/

section BoundedDomainPoincare

/-- Every bounded open subset $\Omega$ of a nontrivial finite-dimensional real inner product space
supports a $p$-Poincaré inequality on $W_0^{1,p}(\Omega)$ for all $1 \le p \le \infty$. -/
theorem exists_supportsPPoincare_of_isBounded {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    [Nontrivial F] {Ω : Opens F} (hΩ : IsBounded (Ω : Set F)) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ∃ C_P : ℝ, SupportsPPoincare volume Ω p C_P := by
  have hpos : 0 < Module.finrank ℝ F := Module.finrank_pos
  let n : ℕ := Module.finrank ℝ F - 1
  let e : F ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
    ((stdOrthonormalBasis ℝ F).reindex (finCongr (Nat.sub_add_cancel hpos).symm)).repr
  obtain ⟨R, hR⟩ := hΩ.subset_ball (0 : F)
  set R' : ℝ := max R 1
  have hR'_pos : 0 < R' := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  let V : Opens (EuclideanSpace ℝ (Fin (n + 1))) :=
    ⟨e.symm ⁻¹' (Ω : Set F), Ω.isOpen.preimage e.symm.continuous⟩
  have hV_eq : (V : Set (EuclideanSpace ℝ (Fin (n + 1)))) =
      e.symm.toAffineIsometryEquiv ⁻¹' (Ω : Set F) := rfl
  have hV_ball : (V : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ ball 0 R' := by
    intro y hy
    have hx : e.symm y ∈ ball (0 : F) R := hR hy
    rw [mem_ball_zero_iff] at hx ⊢
    rw [← e.symm.norm_map]
    exact hx.trans_le (le_max_left R 1)
  have hPV := supportsPPoincare_of_subset_ball (p := p) hR'_pos.le hV_ball
  refine ⟨2 * R', supportsPPoincare_iff.mpr ⟨by positivity, fun u hu ↦ ?_⟩⟩
  let uV : W1p volume V p :=
    W1p.compAffineIsometryEquivL e.symm.toAffineIsometryEquiv hV_eq u
  have huV : uV ∈ w1p0Submodule volume V p :=
    W1p.compAffineIsometryEquivL_mem_w1p0Submodule e.symm.toAffineIsometryEquiv hV_eq hu
  have hle := (supportsPPoincare_iff.mp hPV).2 huV
  have hmp : MeasurePreserving e.symm (volume.restrict (V : Set _)) (volume.restrict (Ω : Set F)) :=
    e.symm.measurePreserving.restrict_preimage Ω.isOpen.measurableSet
  have hval_norm : ‖W1p.value uV‖ = ‖W1p.value u‖ := by
    rw [Lp.norm_def, Lp.norm_def]
    congr 1
    rw [eLpNorm_congr_ae
      (W1p.value_compAffineIsometryEquivL_ae e.symm.toAffineIsometryEquiv hV_eq u)]
    exact eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable (W1p.value u)) hmp
  have hgrad_norm : ‖W1p.gradient uV‖ = ‖W1p.gradient u‖ := by
    rw [Lp.norm_def, Lp.norm_def]
    congr 1
    have hae := W1p.gradient_compAffineIsometryEquivL_ae e.symm.toAffineIsometryEquiv hV_eq u
    have hnorm_ae : (fun y ↦ ‖W1p.gradient uV y‖) =ᵐ[volume.restrict (V : Set _)]
        fun y ↦ ‖W1p.gradient u (e.symm y)‖ := by
      filter_upwards [hae] with y hy
      rw [hy]
      exact LinearIsometryEquiv.norm_map _ _
    rw [← eLpNorm_norm (W1p.gradient uV) (Lp.aestronglyMeasurable _),
      ← eLpNorm_norm (W1p.gradient u) (Lp.aestronglyMeasurable _), eLpNorm_congr_ae hnorm_ae]
    exact eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable (W1p.gradient u)).norm hmp
  rwa [hval_norm, hgrad_norm] at hle

end BoundedDomainPoincare

/-! ### Domain-authentic non-vacuity and separation witnesses on the planar unit disk -/

section Witnesses

/-- Domain-authentic positive and negative witnesses on `W1p volume unitBallR2 2`:
constant conductivities `σ₀ ≡ 1` and `σ₁ ≡ 2` yield strictly ordered positive energies on a
nontrivial Sobolev function, exhibit both a weak solution and a non-solution of
`IsWeakWeightedPLaplaceDirichletSol`, and witness both membership and non-membership in
`admissibleZeroGradOn`. -/
theorem exists_weightedPEnergy_witnesses_unitBallR2 :
    (∃ u : W1p volume unitBallR2 2,
      0 < weightedPEnergy (fun _ ↦ (1 : ℝ)) u ∧
      weightedPEnergy (fun _ ↦ (1 : ℝ)) u < weightedPEnergy (fun _ ↦ (2 : ℝ)) u) ∧
    (∃ u : W1p volume unitBallR2 2,
      IsWeakWeightedPLaplaceDirichletSol (fun _ ↦ (1 : ℝ)) 0 u) ∧
    (∃ u : W1p volume unitBallR2 2,
      ¬ IsWeakWeightedPLaplaceDirichletSol (fun _ ↦ (1 : ℝ)) 0 u) ∧
    (∃ u : W1p volume unitBallR2 2, u ∈ admissibleZeroGradOn 0 (unitBallR2 : Set _)) ∧
    (∃ u : W1p volume unitBallR2 2, u ∉ admissibleZeroGradOn 0 (unitBallR2 : Set _)) := by
  obtain ⟨_, _, _, _, _, _, _, _, ⟨w, hnot_harm⟩⟩ := exists_weakPLaplace_witnesses_unitBallR2
  have hw_grad : W1p.gradient w ≠ 0 := fun h0 ↦ hnot_harm <| isWeakPHarmonic_iff.mpr fun φ ↦ by
    rw [pLaplacePairing_def, h0]
    exact integral_eq_zero_of_ae <| (Lp.coeFn_zero _ _ _).mono fun _ hx ↦ by
      dsimp only [Pi.zero_apply] at hx ⊢; rw [hx, pLaplaceVec_zero, inner_zero_left]
  have hpos : 0 < weightedPEnergy (fun _ ↦ (1 : ℝ)) w := by
    rw [weightedPEnergy_const_one (ENNReal.ofNat_ne_top : (2 : ℝ≥0∞) ≠ ∞)]
    exact Real.rpow_pos_of_pos (norm_pos_iff.mpr hw_grad) _
  have he2 : weightedPEnergy (fun _ ↦ (2 : ℝ)) w = 2 * weightedPEnergy (fun _ ↦ (1 : ℝ)) w := by
    rw [weightedPEnergy, weightedPEnergy, ← integral_const_mul]
    exact integral_congr_ae <| Eventually.of_forall fun _ ↦ by ring
  refine ⟨⟨w, hpos, by linarith⟩,
    ⟨0, ⟨by rw [sub_self]; exact Submodule.zero_mem _, fun _ ↦ by simp⟩⟩,
    ⟨w, fun h ↦ hnot_harm <| isWeakPHarmonic_iff.mpr fun φ ↦ by
      simpa only [weightedPLaplacePairing_const_one] using h.2 φ⟩,
    ⟨0, ⟨by rw [sub_self]; exact Submodule.zero_mem _,
      (map_zero (W1p.gradient (mu := volume) (Omega := unitBallR2) (p := 2))) ▸
        (Lp.coeFn_zero _ _ _).mono fun _ hx _ ↦ hx⟩⟩,
    ⟨w, fun h ↦ hw_grad <| Lp.eq_zero_iff_ae_eq_zero.mpr <| ?_⟩⟩
  filter_upwards [h.2, ae_restrict_mem unitBallR2.isOpen.measurableSet] with x hx hm using hx hm

end Witnesses

end PaperLib.PDE
