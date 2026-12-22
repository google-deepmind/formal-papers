module

public import TauCeti.Probability.Distributions.AsymmetricLaplace.Basic

import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Cdf.Density
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Kou's Double Exponential Distribution

This module develops Kou's asymmetric double exponential distribution on `ℝ` under standard Lean
axioms, parameterized by an upward-jump mixture weight `u ∈ [0, 1]`, an upward exponential decay
rate `η₁ > 0`, and a downward exponential decay rate `η₂ > 0`.

For valid parameters `0 ≤ u ≤ 1`, `0 < η₁`, and `0 < η₂`, `kouDoubleExpMeasure u η₁ η₂` is the
convex mixture of `expMeasure η₁` on `[0, ∞)` with weight `u` and `(expMeasure η₂).neg` on
`(-∞, 0)` with weight `1 - u`, defaulting to `0` outside the valid parameter domain. We prove
the Lebesgue density presentation, atomlessness, Bochner integral transfer, cumulative
distribution function, specializations to centered asymmetric and symmetric Laplace laws, mean,
moment-generating function on `(-η₂, η₁)`, and relative jump-multiplier mean excess.

## Main declarations

* `ProbabilityTheory.kouDoubleExpPDFReal`
* `ProbabilityTheory.kouDoubleExpPDF`
* `ProbabilityTheory.kouDoubleExpMeasure`
* `ProbabilityTheory.kouDoubleExpMeasure_eq_withDensity`
* `ProbabilityTheory.cdf_kouDoubleExpMeasure_eq`
* `ProbabilityTheory.kouDoubleExpMeasure_eq_asymmetricLaplaceMeasure`
* `ProbabilityTheory.kouDoubleExpMeasure_half_eq_laplaceMeasure`
* `ProbabilityTheory.integral_id_kouDoubleExpMeasure`
* `ProbabilityTheory.mgf_id_kouDoubleExpMeasure`
* `ProbabilityTheory.kouJumpMeanExcess`
* `ProbabilityTheory.integral_exp_sub_one_kouDoubleExpMeasure`

## References

* Peter A. Forsyth, Yuying Li, *Risk Measures for DC Pension Plan Decumulation*,
  arXiv:2502.16364 (2025) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace ProbabilityTheory

/-! ### Piecewise exponential density -/

/-- Real-valued probability density function of Kou's double exponential distribution with
upward weight `u`, upward rate `η₁`, and downward rate `η₂`. Outside `0 ≤ u ≤ 1`, `0 < η₁`,
`0 < η₂`, the density vanishes identically. -/
noncomputable def kouDoubleExpPDFReal (u η₁ η₂ y : ℝ) : ℝ :=
  if 0 ≤ u ∧ u ≤ 1 ∧ 0 < η₁ ∧ 0 < η₂ then
    if 0 ≤ y then u * η₁ * Real.exp (-(η₁ * y))
    else (1 - u) * η₂ * Real.exp (η₂ * y)
  else 0

theorem kouDoubleExpPDFReal_def (u η₁ η₂ : ℝ) :
    kouDoubleExpPDFReal u η₁ η₂ = fun y ↦
      if 0 ≤ u ∧ u ≤ 1 ∧ 0 < η₁ ∧ 0 < η₂ then
        if 0 ≤ y then u * η₁ * Real.exp (-(η₁ * y))
        else (1 - u) * η₂ * Real.exp (η₂ * y)
      else 0 := by rfl

@[simp, grind =]
theorem kouDoubleExpPDFReal_apply (u η₁ η₂ y : ℝ) :
    kouDoubleExpPDFReal u η₁ η₂ y =
      if 0 ≤ u ∧ u ≤ 1 ∧ 0 < η₁ ∧ 0 < η₂ then
        if 0 ≤ y then u * η₁ * Real.exp (-(η₁ * y))
        else (1 - u) * η₂ * Real.exp (η₂ * y)
      else 0 := by rfl

/-- On `0 ≤ y` and for valid parameters, Kou's double exponential density equals the weighted
upward exponential branch `u * η₁ * exp (-(η₁ * y))`. -/
theorem kouDoubleExpPDFReal_of_nonneg {u η₁ η₂ y : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hη₁ : 0 < η₁) (hη₂ : 0 < η₂) (hy : 0 ≤ y) :
    kouDoubleExpPDFReal u η₁ η₂ y = u * η₁ * Real.exp (-(η₁ * y)) := by
  rw [kouDoubleExpPDFReal_apply, ite_eq_left_iff.mpr fun h ↦ (h ⟨hu0, hu1, hη₁, hη₂⟩).elim,
    ite_eq_left_iff.mpr fun h ↦ (h hy).elim]

/-- On `y < 0` and for valid parameters, Kou's double exponential density equals the weighted
downward exponential branch `(1 - u) * η₂ * exp (η₂ * y)`. -/
theorem kouDoubleExpPDFReal_of_neg {u η₁ η₂ y : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hη₁ : 0 < η₁) (hη₂ : 0 < η₂) (hy : y < 0) :
    kouDoubleExpPDFReal u η₁ η₂ y = (1 - u) * η₂ * Real.exp (η₂ * y) := by
  rw [kouDoubleExpPDFReal_apply, ite_eq_left_iff.mpr fun h ↦ (h ⟨hu0, hu1, hη₁, hη₂⟩).elim,
    ite_eq_right_iff.mpr fun h ↦ (not_le_of_gt hy h).elim]

/-- Kou's real-valued double exponential density is nonnegative for all parameters. -/
theorem kouDoubleExpPDFReal_nonneg (u η₁ η₂ y : ℝ) :
    0 ≤ kouDoubleExpPDFReal u η₁ η₂ y := by
  rw [kouDoubleExpPDFReal_apply]
  split_ifs with h
  · exact mul_nonneg (mul_nonneg h.1 h.2.2.1.le) (Real.exp_nonneg _)
  · exact mul_nonneg (mul_nonneg (sub_nonneg.mpr h.2.1) h.2.2.2.le) (Real.exp_nonneg _)
  · exact le_rfl

/-- When `0 < u < 1` and both rates are positive, Kou's double exponential density is strictly
positive everywhere on `ℝ`. -/
theorem kouDoubleExpPDFReal_pos {u η₁ η₂ : ℝ}
    (hu0 : 0 < u) (hu1 : u < 1) (hη₁ : 0 < η₁) (hη₂ : 0 < η₂) (y : ℝ) :
    0 < kouDoubleExpPDFReal u η₁ η₂ y := by
  rcases le_or_gt 0 y with hy | hy
  · rw [kouDoubleExpPDFReal_of_nonneg hu0.le hu1.le hη₁ hη₂ hy]
    exact mul_pos (mul_pos hu0 hη₁) (Real.exp_pos _)
  · rw [kouDoubleExpPDFReal_of_neg hu0.le hu1.le hη₁ hη₂ hy]
    exact mul_pos (mul_pos (sub_pos.mpr hu1) hη₂) (Real.exp_pos _)

/-- Kou's real-valued double exponential density is Borel measurable for all parameters. -/
@[fun_prop]
theorem measurable_kouDoubleExpPDFReal (u η₁ η₂ : ℝ) :
    Measurable (kouDoubleExpPDFReal u η₁ η₂) := by
  rw [kouDoubleExpPDFReal_def]
  split_ifs
  · exact Measurable.ite measurableSet_Ici (by fun_prop) (by fun_prop)
  · exact measurable_const

/-- `ℝ≥0∞`-valued probability density function of Kou's double exponential distribution. -/
noncomputable def kouDoubleExpPDF (u η₁ η₂ y : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (kouDoubleExpPDFReal u η₁ η₂ y)

theorem kouDoubleExpPDF_def (u η₁ η₂ : ℝ) :
    kouDoubleExpPDF u η₁ η₂ = fun y ↦ ENNReal.ofReal (kouDoubleExpPDFReal u η₁ η₂ y) := by rfl

@[simp, grind =]
theorem kouDoubleExpPDF_apply (u η₁ η₂ y : ℝ) :
    kouDoubleExpPDF u η₁ η₂ y = ENNReal.ofReal (kouDoubleExpPDFReal u η₁ η₂ y) := by rfl

/-- Kou's `ℝ≥0∞`-valued double exponential density is Borel measurable for all parameters. -/
@[fun_prop]
theorem measurable_kouDoubleExpPDF (u η₁ η₂ : ℝ) :
    Measurable (kouDoubleExpPDF u η₁ η₂) := by
  rw [kouDoubleExpPDF_def]
  exact (measurable_kouDoubleExpPDFReal u η₁ η₂).ennreal_ofReal

/-! ### Double exponential mixture measure and Lebesgue density representation -/

/-- Kou's double exponential measure on `ℝ` with upward mixture weight `u`, upward rate `η₁`,
and downward rate `η₂`: `ofReal u • expMeasure η₁ + ofReal (1 - u) • (expMeasure η₂).neg` on
`0 ≤ u ≤ 1`, `0 < η₁`, `0 < η₂`, and the zero measure outside the valid parameter domain. -/
noncomputable def kouDoubleExpMeasure (u η₁ η₂ : ℝ) : Measure ℝ :=
  if 0 ≤ u ∧ u ≤ 1 ∧ 0 < η₁ ∧ 0 < η₂ then
    ENNReal.ofReal u • expMeasure η₁ + ENNReal.ofReal (1 - u) • (expMeasure η₂).neg
  else 0

theorem kouDoubleExpMeasure_def (u η₁ η₂ : ℝ) :
    kouDoubleExpMeasure u η₁ η₂ =
      if 0 ≤ u ∧ u ≤ 1 ∧ 0 < η₁ ∧ 0 < η₂ then
        ENNReal.ofReal u • expMeasure η₁ + ENNReal.ofReal (1 - u) • (expMeasure η₂).neg
      else 0 := by rfl

/-- For valid parameters `0 ≤ u ≤ 1`, `0 < η₁`, and `0 < η₂`, `kouDoubleExpMeasure u η₁ η₂`
equals the convex mixture of `expMeasure η₁` and `(expMeasure η₂).neg`. -/
theorem kouDoubleExpMeasure_of_valid {u η₁ η₂ : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hη₁ : 0 < η₁) (hη₂ : 0 < η₂) :
    kouDoubleExpMeasure u η₁ η₂ =
      ENNReal.ofReal u • expMeasure η₁ + ENNReal.ofReal (1 - u) • (expMeasure η₂).neg := by
  rw [kouDoubleExpMeasure_def, ite_eq_left_iff.mpr fun h ↦ (h ⟨hu0, hu1, hη₁, hη₂⟩).elim]

/-- For valid parameters `0 ≤ u ≤ 1`, `0 < η₁`, and `0 < η₂`, Kou's double exponential measure
is a probability measure on `ℝ`. -/
theorem isProbabilityMeasure_kouDoubleExpMeasure {u η₁ η₂ : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hη₁ : 0 < η₁) (hη₂ : 0 < η₂) :
    IsProbabilityMeasure (kouDoubleExpMeasure u η₁ η₂) := by
  have := isProbabilityMeasure_expMeasure hη₁
  have := isProbabilityMeasure_expMeasure hη₂
  refine ⟨?_⟩
  rw [kouDoubleExpMeasure_of_valid hu0 hu1 hη₁ hη₂, add_apply, smul_apply, smul_apply,
    Measure.neg_apply, neg_univ, measure_univ, measure_univ, smul_eq_mul, smul_eq_mul, mul_one,
    mul_one, ← ENNReal.ofReal_add hu0 (sub_nonneg.mpr hu1), add_sub_cancel, ENNReal.ofReal_one]

private lemma neg_expMeasure_eq_withDensity (η₂ : ℝ) :
    (expMeasure η₂).neg = volume.withDensity (fun y ↦ exponentialPDF η₂ (-y)) := by
  have hneg : (expMeasure η₂).neg =
      (volume.withDensity (exponentialPDF η₂)).map (MeasurableEquiv.neg ℝ) := by
    rw [Measure.neg_def, TauCeti.Probability.expMeasure_eq_withDensity]
    rfl
  have hvol : (volume : Measure ℝ).map (MeasurableEquiv.neg ℝ) = volume :=
    Measure.map_neg_eq_self (volume : Measure ℝ)
  rw [hneg, (MeasurableEquiv.neg ℝ).map_withDensity, hvol]
  rfl

/-- Kou's double exponential measure equals Lebesgue measure weighted by
`kouDoubleExpPDF u η₁ η₂` for all real parameters `u`, `η₁`, and `η₂`. -/
theorem kouDoubleExpMeasure_eq_withDensity (u η₁ η₂ : ℝ) :
    kouDoubleExpMeasure u η₁ η₂ = volume.withDensity (kouDoubleExpPDF u η₁ η₂) := by
  rw [kouDoubleExpMeasure_def]
  split_ifs with h
  · obtain ⟨hu0, hu1, hη₁, hη₂⟩ := h
    have hm_exp : Measurable (exponentialPDF η₁) := by
      rw [funext (exponentialPDF_eq η₁)]
      exact (Measurable.ite measurableSet_Ici (by fun_prop) measurable_const).ennreal_ofReal
    rw [TauCeti.Probability.expMeasure_eq_withDensity, neg_expMeasure_eq_withDensity,
      ← withDensity_smul' _ _ ENNReal.ofReal_ne_top,
      ← withDensity_smul' _ _ ENNReal.ofReal_ne_top,
      ← withDensity_add_left (hm_exp.const_smul _)]
    refine withDensity_congr_ae ?_
    have h0 : ∀ᵐ y : ℝ, y ≠ 0 := by rw [ae_iff]; simp
    filter_upwards [h0] with y hy
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, kouDoubleExpPDF_apply]
    rcases lt_or_gt_of_ne hy with hy_neg | hy_pos
    · rw [exponentialPDF_of_neg hy_neg, mul_zero, zero_add,
        exponentialPDF_of_nonneg (neg_nonneg.mpr hy_neg.le),
        kouDoubleExpPDFReal_of_neg hu0 hu1 hη₁ hη₂ hy_neg,
        ← ENNReal.ofReal_mul (sub_nonneg.mpr hu1)]
      congr 1; ring_nf
    · rw [exponentialPDF_of_nonneg hy_pos.le,
        exponentialPDF_of_neg (neg_lt_zero.mpr hy_pos), mul_zero, add_zero,
        kouDoubleExpPDFReal_of_nonneg hu0 hu1 hη₁ hη₂ hy_pos.le,
        ← ENNReal.ofReal_mul hu0, mul_assoc]
  · have hzero : kouDoubleExpPDF u η₁ η₂ = 0 := by
      funext y
      rw [kouDoubleExpPDF_apply, kouDoubleExpPDFReal_apply,
        ite_eq_right_iff.mpr fun hv ↦ (h hv).elim, ENNReal.ofReal_zero, Pi.zero_apply]
    rw [hzero, withDensity_zero]

/-- Kou's double exponential measure assigns zero mass to every singleton for all parameters. -/
instance nullSingletonClass_kouDoubleExpMeasure (u η₁ η₂ : ℝ) :
    NullSingletonClass (kouDoubleExpMeasure u η₁ η₂) := by
  rw [kouDoubleExpMeasure_eq_withDensity]
  infer_instance

/-- Integration against `kouDoubleExpMeasure u η₁ η₂` coincides with Lebesgue integration
weighted by `kouDoubleExpPDFReal u η₁ η₂`, for all parameters and any normed space `E`. -/
theorem integral_kouDoubleExpMeasure_eq (u η₁ η₂ : ℝ)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (g : ℝ → E) :
    ∫ y, g y ∂kouDoubleExpMeasure u η₁ η₂ = ∫ y, kouDoubleExpPDFReal u η₁ η₂ y • g y := by
  rw [kouDoubleExpMeasure_eq_withDensity, kouDoubleExpPDF_def]
  exact TauCeti.MeasureTheory.integral_withDensity_ofReal
    (measurable_kouDoubleExpPDFReal u η₁ η₂).aemeasurable
    (Filter.Eventually.of_forall (kouDoubleExpPDFReal_nonneg u η₁ η₂)) g

/-! ### Cumulative distribution function and Laplace specializations -/

/-- Closed-form cumulative distribution function of Kou's double exponential distribution for
valid parameters `0 ≤ u ≤ 1`, `0 < η₁`, and `0 < η₂`. -/
theorem cdf_kouDoubleExpMeasure_eq {u η₁ η₂ : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hη₁ : 0 < η₁) (hη₂ : 0 < η₂) (x : ℝ) :
    cdf (kouDoubleExpMeasure u η₁ η₂) x =
      if 0 ≤ x then 1 - u * Real.exp (-(η₁ * x))
      else (1 - u) * Real.exp (η₂ * x) := by
  have := isProbabilityMeasure_kouDoubleExpMeasure hu0 hu1 hη₁ hη₂
  have := isProbabilityMeasure_expMeasure hη₁
  rw [cdf_eq_real, Measure.real, kouDoubleExpMeasure_of_valid hu0 hu1 hη₁ hη₂, add_apply,
    smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, ← ofReal_cdf, cdf_expMeasure_eq hη₁,
    Measure.neg_apply, Set.neg_Iic, measure_congr Ioi_ae_eq_Ici.symm,
    TauCeti.Probability.measure_Ioi_expMeasure hη₂]
  rcases le_or_gt 0 x with hx | hx
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hx).elim, ite_eq_left_iff.mpr fun h ↦ (h hx).elim]
    have htail : (if 0 ≤ -x then Real.exp (-(η₂ * -x)) else 1) = 1 := by
      rcases eq_or_lt_of_le hx with rfl | hxpos
      · simp
      · exact ite_eq_right_iff.mpr fun h ↦ (not_le_of_gt (neg_lt_zero.mpr hxpos) h).elim
    have h1 : 0 ≤ 1 - Real.exp (-(η₁ * x)) :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hη₁.le hx)))
    rw [htail, ENNReal.ofReal_one, mul_one, ← ENNReal.ofReal_mul hu0,
      ← ENNReal.ofReal_add (mul_nonneg hu0 h1) (sub_nonneg.mpr hu1),
      ENNReal.toReal_ofReal (add_nonneg (mul_nonneg hu0 h1) (sub_nonneg.mpr hu1))]
    ring
  · have hnx : ¬ 0 ≤ x := not_le_of_gt hx
    have hxneg : 0 ≤ -x := neg_nonneg.mpr hx.le
    rw [ite_eq_right_iff.mpr fun h ↦ (hnx h).elim,
      ite_eq_left_iff.mpr fun h ↦ (h hxneg).elim,
      ite_eq_right_iff.mpr fun h ↦ (hnx h).elim,
      ENNReal.ofReal_zero, mul_zero, zero_add, ← ENNReal.ofReal_mul (sub_nonneg.mpr hu1),
      ENNReal.toReal_ofReal (mul_nonneg (sub_nonneg.mpr hu1) (Real.exp_nonneg _))]
    congr 1; ring_nf

/-- The cumulative distribution function of Kou's double exponential measure is continuous on
`ℝ` for valid parameters `0 ≤ u ≤ 1`, `0 < η₁`, and `0 < η₂`. -/
theorem continuous_cdf_kouDoubleExpMeasure {u η₁ η₂ : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hη₁ : 0 < η₁) (hη₂ : 0 < η₂) :
    Continuous (cdf (kouDoubleExpMeasure u η₁ η₂)) := by
  have := isProbabilityMeasure_kouDoubleExpMeasure hu0 hu1 hη₁ hη₂
  exact Measure.continuous_cdf_of_noAtoms _

/-- When `0 < u < 1` and both exponential rates are positive, the cumulative distribution
function of Kou's double exponential measure is strictly increasing on `ℝ`. -/
theorem strictMono_cdf_kouDoubleExpMeasure {u η₁ η₂ : ℝ}
    (hu0 : 0 < u) (hu1 : u < 1) (hη₁ : 0 < η₁) (hη₂ : 0 < η₂) :
    StrictMono (cdf (kouDoubleExpMeasure u η₁ η₂)) := by
  have := isProbabilityMeasure_kouDoubleExpMeasure hu0.le hu1.le hη₁ hη₂
  exact TauCeti.Probability.strictMono_cdf_of_eq_withDensity
    (by rw [kouDoubleExpMeasure_eq_withDensity, kouDoubleExpPDF_def])
    (measurable_kouDoubleExpPDFReal u η₁ η₂).aemeasurable
    (kouDoubleExpPDFReal_pos hu0 hu1 hη₁ hη₂)

/-- Choosing the upward weight `u = l / (l + r)` with upward rate `r` and downward rate `l`
recovers the centered asymmetric Laplace law
`TauCeti.Probability.asymmetricLaplaceMeasure 0 l r` with continuous density at the origin. -/
theorem kouDoubleExpMeasure_eq_asymmetricLaplaceMeasure {l r : ℝ} (hl : 0 < l) (hr : 0 < r) :
    kouDoubleExpMeasure (l / (l + r)) r l =
      TauCeti.Probability.asymmetricLaplaceMeasure 0 l r := by
  have hlr : 0 < l + r := add_pos hl hr
  have hu0 : 0 ≤ l / (l + r) := div_nonneg hl.le hlr.le
  have hu1 : l / (l + r) ≤ 1 := (div_le_one hlr).mpr (le_add_of_nonneg_right hr.le)
  rw [kouDoubleExpMeasure_eq_withDensity,
    TauCeti.Probability.asymmetricLaplaceMeasure_eq_withDensity]
  congr 1; funext y
  rw [kouDoubleExpPDF_apply, TauCeti.Probability.asymmetricLaplacePDF_eq_ofReal]
  congr 1
  rcases lt_trichotomy y 0 with hy | rfl | hy
  · rw [kouDoubleExpPDFReal_of_neg hu0 hu1 hr hl hy,
      TauCeti.Probability.asymmetricLaplacePDFReal_of_le hl hr hy.le]
    simp only [sub_zero]; field_simp [hlr.ne']; ring
  · rw [kouDoubleExpPDFReal_of_nonneg hu0 hu1 hr hl le_rfl,
      TauCeti.Probability.asymmetricLaplacePDFReal_of_le hl hr le_rfl]
    simp only [mul_zero, neg_zero, sub_self, Real.exp_zero, mul_one]; field_simp [hlr.ne']
  · rw [kouDoubleExpPDFReal_of_nonneg hu0 hu1 hr hl hy.le,
      TauCeti.Probability.asymmetricLaplacePDFReal_of_lt hl hr hy]
    simp only [sub_zero]; field_simp [hlr.ne']

/-- With equal mixture weights `u = 1 / 2` and equal exponential rates `r > 0`, Kou's double
exponential measure reduces to the centered Laplace law of scale `r⁻¹`. -/
theorem kouDoubleExpMeasure_half_eq_laplaceMeasure {r : ℝ} (hr : 0 < r) :
    kouDoubleExpMeasure (1 / 2) r r = TauCeti.Probability.laplaceMeasure 0 r⁻¹ := by
  have hhalf : (1 : ℝ) / 2 = r / (r + r) := by field_simp [hr.ne']; ring
  rw [hhalf, kouDoubleExpMeasure_eq_asymmetricLaplaceMeasure hr hr,
    TauCeti.Probability.asymmetricLaplaceMeasure_self]

/-! ### Mean, moment-generating function, and jump-multiplier mean excess -/

private lemma integrable_neg_expMeasure {E : Type*} [NormedAddCommGroup E] {η₂ : ℝ} {f : ℝ → E}
    (hf : Integrable (fun y ↦ f (-y)) (expMeasure η₂)) :
    Integrable f (expMeasure η₂).neg := by
  have hneg : (expMeasure η₂).neg = (expMeasure η₂).map (MeasurableEquiv.neg ℝ) := rfl
  rwa [hneg, (MeasurableEquiv.neg ℝ).measurableEmbedding.integrable_map_iff]

private lemma integral_neg_expMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (η₂ : ℝ) (f : ℝ → E) :
    ∫ y, f y ∂(expMeasure η₂).neg = ∫ y, f (-y) ∂expMeasure η₂ := by
  have hneg : (expMeasure η₂).neg = (expMeasure η₂).map (MeasurableEquiv.neg ℝ) := rfl
  rw [hneg, (MeasurableEquiv.neg ℝ).measurableEmbedding.integral_map]
  rfl

private lemma integrable_kouDoubleExpMeasure_of_valid {E : Type*} [NormedAddCommGroup E]
    {u η₁ η₂ : ℝ} {f : ℝ → E} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hη₁ : 0 < η₁) (hη₂ : 0 < η₂)
    (hf1 : Integrable f (expMeasure η₁))
    (hf2 : Integrable (fun y ↦ f (-y)) (expMeasure η₂)) :
    Integrable f (kouDoubleExpMeasure u η₁ η₂) := by
  rw [kouDoubleExpMeasure_of_valid hu0 hu1 hη₁ hη₂]
  exact (hf1.smul_measure ENNReal.ofReal_ne_top).add_measure
    ((integrable_neg_expMeasure hf2).smul_measure ENNReal.ofReal_ne_top)

private lemma integral_kouDoubleExpMeasure_of_valid {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {u η₁ η₂ : ℝ} {f : ℝ → E}
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hη₁ : 0 < η₁) (hη₂ : 0 < η₂)
    (hf1 : Integrable f (expMeasure η₁))
    (hf2 : Integrable (fun y ↦ f (-y)) (expMeasure η₂)) :
    ∫ y, f y ∂kouDoubleExpMeasure u η₁ η₂ =
      u • ∫ y, f y ∂expMeasure η₁ + (1 - u) • ∫ y, f (-y) ∂expMeasure η₂ := by
  rw [kouDoubleExpMeasure_of_valid hu0 hu1 hη₁ hη₂,
    integral_add_measure (hf1.smul_measure ENNReal.ofReal_ne_top)
      ((integrable_neg_expMeasure hf2).smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, ENNReal.toReal_ofReal hu0,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hu1), integral_neg_expMeasure]

/-- The identity function on `ℝ` is integrable under `kouDoubleExpMeasure u η₁ η₂` for every
choice of parameters `u`, `η₁`, and `η₂`. -/
theorem integrable_id_kouDoubleExpMeasure (u η₁ η₂ : ℝ) :
    Integrable id (kouDoubleExpMeasure u η₁ η₂) := by
  by_cases h : 0 ≤ u ∧ u ≤ 1 ∧ 0 < η₁ ∧ 0 < η₂
  · obtain ⟨hu0, hu1, hη₁, hη₂⟩ := h
    have := isProbabilityMeasure_expMeasure hη₁
    have := isProbabilityMeasure_expMeasure hη₂
    exact integrable_kouDoubleExpMeasure_of_valid hu0 hu1 hη₁ hη₂
      ((TauCeti.Probability.memLp_id_expMeasure hη₁).integrable one_le_two)
      (((TauCeti.Probability.memLp_id_expMeasure hη₂).integrable one_le_two).neg)
  · rw [kouDoubleExpMeasure_def, ite_eq_right_iff.mpr fun hv ↦ (h hv).elim]
    exact integrable_zero_measure

/-- The mean of Kou's double exponential distribution with valid parameters `0 ≤ u ≤ 1`,
`0 < η₁`, and `0 < η₂` equals `u / η₁ - (1 - u) / η₂`. -/
theorem integral_id_kouDoubleExpMeasure {u η₁ η₂ : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hη₁ : 0 < η₁) (hη₂ : 0 < η₂) :
    ∫ y, y ∂kouDoubleExpMeasure u η₁ η₂ = u / η₁ - (1 - u) / η₂ := by
  have := isProbabilityMeasure_expMeasure hη₁
  have := isProbabilityMeasure_expMeasure hη₂
  have hid1 : Integrable (fun y : ℝ ↦ y) (expMeasure η₁) :=
    (TauCeti.Probability.memLp_id_expMeasure hη₁).integrable one_le_two
  have hid2 : Integrable (fun y : ℝ ↦ -y) (expMeasure η₂) :=
    ((TauCeti.Probability.memLp_id_expMeasure hη₂).integrable one_le_two).neg
  rw [integral_kouDoubleExpMeasure_of_valid hu0 hu1 hη₁ hη₂ hid1 hid2,
    TauCeti.Probability.integral_id_expMeasure hη₁, integral_neg,
    TauCeti.Probability.integral_id_expMeasure hη₂, smul_eq_mul, smul_eq_mul]
  ring

/-- For valid parameters `0 ≤ u ≤ 1`, `0 < η₁`, `0 < η₂` and any `t` in `-η₂ < t < η₁`,
`y ↦ exp (t * y)` is integrable under `kouDoubleExpMeasure u η₁ η₂`. -/
theorem integrable_exp_mul_kouDoubleExpMeasure {u η₁ η₂ t : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hη₁ : 0 < η₁) (hη₂ : 0 < η₂)
    (ht1 : -η₂ < t) (ht2 : t < η₁) :
    Integrable (fun y ↦ Real.exp (t * y)) (kouDoubleExpMeasure u η₁ η₂) := by
  have hf1 : Integrable (fun y ↦ Real.exp (t * y)) (expMeasure η₁) :=
    (TauCeti.Probability.integrable_exp_mul_expMeasure_iff hη₁).mpr ht2
  have hf2 : Integrable (fun y ↦ Real.exp (t * -y)) (expMeasure η₂) := by
    have hneg : (fun y : ℝ ↦ Real.exp (t * -y)) = fun y ↦ Real.exp (-t * y) := by
      funext y; ring_nf
    rw [hneg]
    exact (TauCeti.Probability.integrable_exp_mul_expMeasure_iff hη₂).mpr (neg_lt.mp ht1)
  exact integrable_kouDoubleExpMeasure_of_valid hu0 hu1 hη₁ hη₂ hf1 hf2

/-- Moment-generating function of Kou's double exponential distribution on its strip of
convergence `-η₂ < t < η₁` for valid parameters `0 ≤ u ≤ 1`, `0 < η₁`, and `0 < η₂`. -/
theorem mgf_id_kouDoubleExpMeasure {u η₁ η₂ t : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hη₁ : 0 < η₁) (hη₂ : 0 < η₂)
    (ht1 : -η₂ < t) (ht2 : t < η₁) :
    mgf id (kouDoubleExpMeasure u η₁ η₂) t =
      u * η₁ / (η₁ - t) + (1 - u) * η₂ / (η₂ + t) := by
  have hf1 : Integrable (fun y ↦ Real.exp (t * id y)) (expMeasure η₁) :=
    (TauCeti.Probability.integrable_exp_mul_expMeasure_iff hη₁).mpr ht2
  have hf2 : Integrable (fun y ↦ Real.exp (t * id (-y))) (expMeasure η₂) := by
    have hneg : (fun y : ℝ ↦ Real.exp (t * id (-y))) = fun y ↦ Real.exp (-t * y) := by
      funext y; simp only [id_eq]; ring_nf
    rw [hneg]
    exact (TauCeti.Probability.integrable_exp_mul_expMeasure_iff hη₂).mpr (neg_lt.mp ht1)
  rw [kouDoubleExpMeasure_of_valid hu0 hu1 hη₁ hη₂,
    mgf_add_measure (hf1.smul_measure ENNReal.ofReal_ne_top)
      ((integrable_neg_expMeasure hf2).smul_measure ENNReal.ofReal_ne_top),
    mgf_smul_measure, mgf_smul_measure, ENNReal.toReal_ofReal hu0,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hu1), Measure.neg_def,
    mgf_id_map measurable_neg.aemeasurable]
  have hneg_id : (Neg.neg : ℝ → ℝ) = -id := rfl
  rw [hneg_id, mgf_neg, TauCeti.Probability.mgf_id_expMeasure hη₁ ht2,
    TauCeti.Probability.mgf_id_expMeasure hη₂ (neg_lt.mp ht1), sub_neg_eq_add]
  ring

/-- Mean relative jump size `E[exp Y - 1]` of Kou's double exponential log-jump distribution
with upward mixture weight `u`, upward rate `η₁`, and downward rate `η₂`. -/
noncomputable def kouJumpMeanExcess (u η₁ η₂ : ℝ) : ℝ :=
  u * η₁ / (η₁ - 1) + (1 - u) * η₂ / (η₂ + 1) - 1

theorem kouJumpMeanExcess_def :
    kouJumpMeanExcess = fun u η₁ η₂ ↦ u * η₁ / (η₁ - 1) + (1 - u) * η₂ / (η₂ + 1) - 1 := by rfl

@[simp, grind =]
theorem kouJumpMeanExcess_apply (u η₁ η₂ : ℝ) :
    kouJumpMeanExcess u η₁ η₂ = u * η₁ / (η₁ - 1) + (1 - u) * η₂ / (η₂ + 1) - 1 := by rfl

/-- When `0 ≤ u ≤ 1`, `1 < η₁`, and `0 < η₂`, the exponential jump multiplier `Real.exp` is
integrable under `kouDoubleExpMeasure u η₁ η₂`. -/
theorem integrable_exp_kouDoubleExpMeasure {u η₁ η₂ : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hη₁ : 1 < η₁) (hη₂ : 0 < η₂) :
    Integrable Real.exp (kouDoubleExpMeasure u η₁ η₂) := by
  have hexp : Real.exp = fun y : ℝ ↦ Real.exp (1 * y) := by funext y; rw [one_mul]
  rw [hexp]
  exact integrable_exp_mul_kouDoubleExpMeasure hu0 hu1 (zero_lt_one.trans hη₁) hη₂
    (by linarith) hη₁

/-- Expected gross jump multiplier `∫ y, exp y ∂kouDoubleExpMeasure u η₁ η₂` under `0 ≤ u ≤ 1`,
`1 < η₁`, and `0 < η₂`. -/
theorem integral_exp_kouDoubleExpMeasure {u η₁ η₂ : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hη₁ : 1 < η₁) (hη₂ : 0 < η₂) :
    ∫ y, Real.exp y ∂kouDoubleExpMeasure u η₁ η₂ =
      u * η₁ / (η₁ - 1) + (1 - u) * η₂ / (η₂ + 1) := by
  have hexp : Real.exp = fun y : ℝ ↦ Real.exp (1 * id y) := by
    funext y
    simp only [one_mul, id_eq]
  rw [hexp]
  exact mgf_id_kouDoubleExpMeasure hu0 hu1 (zero_lt_one.trans hη₁) hη₂ (by linarith) hη₁

/-- Expected net relative jump size `∫ y, (exp y - 1) ∂kouDoubleExpMeasure u η₁ η₂` equals
`kouJumpMeanExcess u η₁ η₂` whenever `0 ≤ u ≤ 1`, `1 < η₁`, and `0 < η₂`. -/
theorem integral_exp_sub_one_kouDoubleExpMeasure {u η₁ η₂ : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hη₁ : 1 < η₁) (hη₂ : 0 < η₂) :
    ∫ y, (Real.exp y - 1) ∂kouDoubleExpMeasure u η₁ η₂ = kouJumpMeanExcess u η₁ η₂ := by
  have := isProbabilityMeasure_kouDoubleExpMeasure hu0 hu1 (zero_lt_one.trans hη₁) hη₂
  rw [integral_sub (integrable_exp_kouDoubleExpMeasure hu0 hu1 hη₁ hη₂) (integrable_const 1),
    integral_exp_kouDoubleExpMeasure hu0 hu1 hη₁ hη₂, integral_const, probReal_univ, one_smul,
    kouJumpMeanExcess_apply]

end ProbabilityTheory
