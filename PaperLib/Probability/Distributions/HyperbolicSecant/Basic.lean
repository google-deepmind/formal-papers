/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Beta
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Density
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Distributions.Beta.Basic

/-!
# The Hyperbolic Secant Distribution and Half-Line Inverse Hyperbolic Secant Beta Laws

This module formalizes the standard hyperbolic secant distribution on `ℝ` and the half-line
inverse hyperbolic secant pushforwards of `Beta(1 / 2, k + 1 / 2)` distributions (`k : ℕ`).

## Main declarations

* `ProbabilityTheory.hyperbolicSecantPDFReal`, `ProbabilityTheory.hyperbolicSecantPDF`,
  `ProbabilityTheory.hyperbolicSecantMeasure`: real density, `ℝ≥0∞` density, and Borel probability
  measure of the standard hyperbolic secant law on `ℝ`.
* `ProbabilityTheory.sechTwo`, `ProbabilityTheory.halfArsech`,
  `ProbabilityTheory.halfArsechBetaPDFReal`: half-line hyperbolic secant `x ↦ (cosh (2 * x))⁻¹`,
  its inverse `z ↦ (1 / 2) * log ((1 + √(1 - z ^ 2)) / z)`, and the pushforward Lebesgue density
  of `betaMeasure (1 / 2) (k + 1 / 2)` under `halfArsech`.
* `ProbabilityTheory.map_halfArsech_betaMeasure`: exact `withDensity` identification for the
  pushforward of `betaMeasure (1 / 2) (k + 1 / 2)` under `halfArsech`.

## References

* Ludwig Baringhaus, Rudolf Grübel, *Mixture representations of noncentral distributions*,
  arXiv:2206.10236 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Real Set
open scoped ENNReal Nat Topology

namespace ProbabilityTheory

/-! ### 1. Real and extended-real hyperbolic secant densities -/

/-- The real-valued density of the standard hyperbolic secant distribution on `ℝ`,
`(π * cosh x)⁻¹`. -/
def hyperbolicSecantPDFReal (x : ℝ) : ℝ :=
  (Real.pi * Real.cosh x)⁻¹

/-- Definitional unfolding of `hyperbolicSecantPDFReal`. -/
theorem hyperbolicSecantPDFReal_def (x : ℝ) :
    hyperbolicSecantPDFReal x = (Real.pi * Real.cosh x)⁻¹ := by
  rw [hyperbolicSecantPDFReal]

/-- Exponential presentation of `hyperbolicSecantPDFReal`:
`2 / (π * (exp x + exp (-x)))`. -/
theorem hyperbolicSecantPDFReal_eq_exp (x : ℝ) :
    hyperbolicSecantPDFReal x = 2 / (Real.pi * (Real.exp x + Real.exp (-x))) := by
  rw [hyperbolicSecantPDFReal_def, Real.cosh_eq]
  field_simp [Real.pi_ne_zero, (add_pos (Real.exp_pos x) (Real.exp_pos (-x))).ne']

/-- At the origin, `hyperbolicSecantPDFReal 0 = π⁻¹`. -/
@[simp, grind =]
theorem hyperbolicSecantPDFReal_zero :
    hyperbolicSecantPDFReal 0 = Real.pi⁻¹ := by
  rw [hyperbolicSecantPDFReal_def, Real.cosh_zero, mul_one]

/-- The hyperbolic secant density is strictly positive everywhere on `ℝ`. -/
theorem hyperbolicSecantPDFReal_pos (x : ℝ) :
    0 < hyperbolicSecantPDFReal x := by
  rw [hyperbolicSecantPDFReal_def]
  exact inv_pos.mpr (mul_pos Real.pi_pos (Real.cosh_pos x))

/-- The hyperbolic secant density is nonnegative everywhere on `ℝ`. -/
theorem hyperbolicSecantPDFReal_nonneg (x : ℝ) :
    0 ≤ hyperbolicSecantPDFReal x :=
  (hyperbolicSecantPDFReal_pos x).le

/-- The hyperbolic secant density is an even function. -/
@[simp, grind =]
theorem hyperbolicSecantPDFReal_neg (x : ℝ) :
    hyperbolicSecantPDFReal (-x) = hyperbolicSecantPDFReal x := by
  rw [hyperbolicSecantPDFReal_def, hyperbolicSecantPDFReal_def, Real.cosh_neg]

/-- `hyperbolicSecantPDFReal` is continuous on `ℝ`. -/
@[fun_prop]
theorem continuous_hyperbolicSecantPDFReal :
    Continuous hyperbolicSecantPDFReal := by
  unfold hyperbolicSecantPDFReal
  exact (continuous_const.mul Real.continuous_cosh).inv₀
    fun x ↦ (mul_pos Real.pi_pos (Real.cosh_pos x)).ne'

/-- `hyperbolicSecantPDFReal` is Borel measurable on `ℝ`. -/
@[fun_prop]
theorem measurable_hyperbolicSecantPDFReal :
    Measurable hyperbolicSecantPDFReal :=
  continuous_hyperbolicSecantPDFReal.measurable

/-- The `ℝ≥0∞`-valued density of the standard hyperbolic secant distribution. -/
def hyperbolicSecantPDF (x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (hyperbolicSecantPDFReal x)

/-- Definitional unfolding of `hyperbolicSecantPDF`. -/
theorem hyperbolicSecantPDF_def (x : ℝ) :
    hyperbolicSecantPDF x = ENNReal.ofReal (hyperbolicSecantPDFReal x) := by
  rw [hyperbolicSecantPDF]

/-- `hyperbolicSecantPDF` is the `ENNReal.ofReal` coercion of `hyperbolicSecantPDFReal`. -/
theorem hyperbolicSecantPDF_eq_ofReal (x : ℝ) :
    hyperbolicSecantPDF x = ENNReal.ofReal (hyperbolicSecantPDFReal x) := by
  rw [hyperbolicSecantPDF]

/-- Converting `hyperbolicSecantPDF` back to `ℝ` via `ENNReal.toReal` recovers
`hyperbolicSecantPDFReal`. -/
@[simp, grind =]
theorem toReal_hyperbolicSecantPDF (x : ℝ) :
    (hyperbolicSecantPDF x).toReal = hyperbolicSecantPDFReal x :=
  ENNReal.toReal_ofReal (hyperbolicSecantPDFReal_nonneg x)

/-- `hyperbolicSecantPDF` is even. -/
@[simp, grind =]
theorem hyperbolicSecantPDF_neg (x : ℝ) :
    hyperbolicSecantPDF (-x) = hyperbolicSecantPDF x := by
  rw [hyperbolicSecantPDF_def, hyperbolicSecantPDF_def, hyperbolicSecantPDFReal_neg]

/-- `hyperbolicSecantPDF` is Borel measurable on `ℝ`. -/
@[fun_prop]
theorem measurable_hyperbolicSecantPDF :
    Measurable hyperbolicSecantPDF :=
  measurable_hyperbolicSecantPDFReal.ennreal_ofReal

/-! ### 2. Antiderivative, normalization, and integrability -/

private def hyperbolicSecantAuxCDF (x : ℝ) : ℝ :=
  2 / Real.pi * Real.arctan (Real.exp x)

private lemma hasDerivAt_hyperbolicSecantAuxCDF (x : ℝ) :
    HasDerivAt hyperbolicSecantAuxCDF (hyperbolicSecantPDFReal x) x := by
  unfold hyperbolicSecantAuxCDF
  have hderiv := ((Real.hasDerivAt_arctan (Real.exp x)).comp x
    (Real.hasDerivAt_exp x)).const_mul (2 / Real.pi)
  refine hderiv.congr_deriv ?_
  rw [hyperbolicSecantPDFReal_eq_exp]
  have hexp : Real.exp (-x) = (Real.exp x)⁻¹ := Real.exp_neg x
  rw [hexp]
  have hpos : 0 < Real.exp x := Real.exp_pos x
  field_simp [Real.pi_ne_zero, hpos.ne']
  ring

private lemma tendsto_hyperbolicSecantAuxCDF_atBot :
    Tendsto hyperbolicSecantAuxCDF atBot (𝓝 0) := by
  unfold hyperbolicSecantAuxCDF
  have h0 : Tendsto (fun x : ℝ ↦ Real.arctan (Real.exp x)) atBot (𝓝 0) := by
    simpa [Function.comp_def, Real.arctan_zero] using
      (Real.continuous_arctan.tendsto 0).comp Real.tendsto_exp_atBot
  simpa using h0.const_mul (2 / Real.pi)

private lemma tendsto_hyperbolicSecantAuxCDF_atTop :
    Tendsto hyperbolicSecantAuxCDF atTop (𝓝 1) := by
  unfold hyperbolicSecantAuxCDF
  have htop : Tendsto (fun x : ℝ ↦ Real.arctan (Real.exp x)) atTop (𝓝 (Real.pi / 2)) :=
    (tendsto_nhdsWithin_iff.mp Real.tendsto_arctan_atTop).1.comp Real.tendsto_exp_atTop
  have hmul := htop.const_mul (2 / Real.pi)
  have hone : 2 / Real.pi * (Real.pi / 2) = 1 := by
    field_simp [Real.pi_ne_zero]
  rwa [hone] at hmul

/-- `hyperbolicSecantPDFReal` is Lebesgue integrable on `ℝ`. -/
theorem integrable_hyperbolicSecantPDFReal :
    Integrable hyperbolicSecantPDFReal := by
  have hIoi : IntegrableOn hyperbolicSecantPDFReal (Ioi 0) :=
    integrableOn_Ioi_deriv_of_nonneg
      (hasDerivAt_hyperbolicSecantAuxCDF 0).continuousAt.continuousWithinAt
      (fun x _ ↦ hasDerivAt_hyperbolicSecantAuxCDF x)
      (fun x _ ↦ hyperbolicSecantPDFReal_nonneg x)
      tendsto_hyperbolicSecantAuxCDF_atTop
  have hIio : IntegrableOn hyperbolicSecantPDFReal (Iio 0) := by
    have hcomp : IntegrableOn (fun x : ℝ ↦ hyperbolicSecantPDFReal (-x)) (Iio 0) := by
      have himg : (fun x : ℝ ↦ -x) ⁻¹' Ioi (0 : ℝ) = Iio 0 := by
        ext x; simp
      rw [← himg]
      exact (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
        (Homeomorph.neg ℝ).measurableEmbedding |>.mpr hIoi
    simpa only [hyperbolicSecantPDFReal_neg] using hcomp
  have hIic : IntegrableOn hyperbolicSecantPDFReal (Iic 0) :=
    hIio.congr_set_ae Iio_ae_eq_Iic.symm
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  exact hIic.union hIoi

/-- The total integral of `hyperbolicSecantPDFReal` over `ℝ` is `1`. -/
@[simp, grind =]
theorem integral_hyperbolicSecantPDFReal :
    ∫ x : ℝ, hyperbolicSecantPDFReal x = 1 := by
  rw [integral_of_hasDerivAt_of_tendsto hasDerivAt_hyperbolicSecantAuxCDF
    integrable_hyperbolicSecantPDFReal
    tendsto_hyperbolicSecantAuxCDF_atBot
    tendsto_hyperbolicSecantAuxCDF_atTop, sub_zero]

/-- The lower Lebesgue integral of `hyperbolicSecantPDF` over `ℝ` is `1`. -/
@[simp, grind =]
theorem lintegral_hyperbolicSecantPDF :
    ∫⁻ x, hyperbolicSecantPDF x = 1 := by
  simp_rw [hyperbolicSecantPDF_eq_ofReal]
  rw [← ofReal_integral_eq_lintegral_ofReal integrable_hyperbolicSecantPDFReal
      (ae_of_all _ hyperbolicSecantPDFReal_nonneg),
    integral_hyperbolicSecantPDFReal, ENNReal.ofReal_one]

/-! ### 3. The hyperbolic secant probability measure, symmetry, CDF, and PDF bridges -/

/-- The standard hyperbolic secant probability measure on `ℝ`, with Lebesgue density
`hyperbolicSecantPDF`. -/
def hyperbolicSecantMeasure : Measure ℝ :=
  volume.withDensity hyperbolicSecantPDF

/-- Definitional unfolding of `hyperbolicSecantMeasure`. -/
theorem hyperbolicSecantMeasure_def :
    hyperbolicSecantMeasure = volume.withDensity hyperbolicSecantPDF := by
  rw [hyperbolicSecantMeasure]

/-- Presentation of `hyperbolicSecantMeasure` as `volume.withDensity hyperbolicSecantPDF`. -/
theorem hyperbolicSecantMeasure_eq_withDensity :
    hyperbolicSecantMeasure = volume.withDensity hyperbolicSecantPDF := by
  rw [hyperbolicSecantMeasure]

/-- `hyperbolicSecantMeasure` is a Borel probability measure on `ℝ`. -/
instance isProbabilityMeasure_hyperbolicSecantMeasure :
    IsProbabilityMeasure hyperbolicSecantMeasure where
  measure_univ := by
    rw [hyperbolicSecantMeasure_def, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ, lintegral_hyperbolicSecantPDF]

/-- `hyperbolicSecantMeasure` assigns zero mass to every singleton. -/
instance nullSingletonClass_hyperbolicSecantMeasure :
    NullSingletonClass hyperbolicSecantMeasure := by
  rw [hyperbolicSecantMeasure_def]
  infer_instance

/-- `hyperbolicSecantMeasure` is symmetric about the origin (`Measure.IsNegInvariant`). -/
instance isNegInvariant_hyperbolicSecantMeasure :
    Measure.IsNegInvariant hyperbolicSecantMeasure where
  neg_eq_self := by
    rw [Measure.neg_def]
    refine Measure.ext fun s hs ↦ ?_
    have hpre : MeasurableSet ((fun x : ℝ ↦ -x) ⁻¹' s) := hs.preimage measurable_neg
    rw [Measure.map_apply measurable_neg hs, hyperbolicSecantMeasure_def,
      withDensity_apply _ hpre, withDensity_apply _ hs]
    have h := (Measure.measurePreserving_neg (volume : Measure ℝ)).setLIntegral_comp_preimage_emb
      (Homeomorph.neg ℝ).measurableEmbedding hyperbolicSecantPDF s
    simpa only [hyperbolicSecantPDF_neg] using h

/-- Closed-form cumulative distribution function of `hyperbolicSecantMeasure`:
`cdf hyperbolicSecantMeasure x = (2 / π) * arctan (exp x)`. -/
@[simp, grind =]
theorem cdf_hyperbolicSecantMeasure (x : ℝ) :
    cdf hyperbolicSecantMeasure x = 2 / Real.pi * Real.arctan (Real.exp x) := by
  rw [cdf_eq_real, hyperbolicSecantMeasure_def, funext hyperbolicSecantPDF_eq_ofReal,
    TauCeti.MeasureTheory.measureReal_withDensity_ofReal
      (ae_of_all _ hyperbolicSecantPDFReal_nonneg) measurableSet_Iic.nullMeasurableSet
      integrable_hyperbolicSecantPDFReal.aemeasurable.restrict]
  have hint := integral_Iic_of_hasDerivAt_of_tendsto'
    (a := x) (fun y _ ↦ hasDerivAt_hyperbolicSecantAuxCDF y)
    integrable_hyperbolicSecantPDFReal.integrableOn
    tendsto_hyperbolicSecantAuxCDF_atBot
  simpa [hyperbolicSecantAuxCDF] using hint

/-- Median witness: the cumulative distribution function of `hyperbolicSecantMeasure` at `0`
equals `1 / 2`. -/
theorem cdf_hyperbolicSecantMeasure_zero :
    cdf hyperbolicSecantMeasure 0 = 1 / 2 := by
  rw [cdf_hyperbolicSecantMeasure, Real.exp_zero, Real.arctan_one]
  field_simp [Real.pi_ne_zero]
  norm_num

section DensityBridge

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}

/-- Any random variable with law `hyperbolicSecantMeasure` admits a Lebesgue probability density
function. -/
theorem hasPDF_of_hasLaw_hyperbolicSecantMeasure
    (hX : HasLaw X hyperbolicSecantMeasure P) :
    HasPDF X P volume :=
  (by rwa [hyperbolicSecantMeasure_eq_withDensity] at hX : HasLaw X _ P).hasPDF
    measurable_hyperbolicSecantPDF.aemeasurable

/-- If `X` has law `hyperbolicSecantMeasure`, its Radon–Nikodym density `pdf X P volume` agrees
almost everywhere with `hyperbolicSecantPDF`. -/
theorem pdf_eq_hyperbolicSecantPDF_of_hasLaw_hyperbolicSecantMeasure
    (hX : HasLaw X hyperbolicSecantMeasure P) :
    pdf X P volume =ᵐ[volume] hyperbolicSecantPDF :=
  (by rwa [hyperbolicSecantMeasure_eq_withDensity] at hX : HasLaw X _ P).pdf_eq
    measurable_hyperbolicSecantPDF.aemeasurable

end DensityBridge

/-! ### 4. Half-line hyperbolic secant `sechTwo` and inverse `halfArsech` -/

/-- The doubled-argument hyperbolic secant `x ↦ 2 / (exp (2 * x) + exp (-2 * x))`. -/
def sechTwo (x : ℝ) : ℝ :=
  2 / (Real.exp (2 * x) + Real.exp (-2 * x))

/-- Definitional unfolding of `sechTwo`. -/
theorem sechTwo_def (x : ℝ) :
    sechTwo x = 2 / (Real.exp (2 * x) + Real.exp (-2 * x)) := by
  rw [sechTwo]

/-- `sechTwo x` equals `(Real.cosh (2 * x))⁻¹`. -/
theorem sechTwo_eq_inv_cosh (x : ℝ) :
    sechTwo x = (Real.cosh (2 * x))⁻¹ := by
  rw [sechTwo_def, Real.cosh_eq, show -(2 * x) = -2 * x by ring]
  field_simp [(add_pos (Real.exp_pos (2 * x)) (Real.exp_pos (-2 * x))).ne']

/-- At `0`, `sechTwo 0 = 1`. -/
@[simp, grind =]
theorem sechTwo_zero :
    sechTwo 0 = 1 := by
  rw [sechTwo_eq_inv_cosh, mul_zero, Real.cosh_zero, inv_one]

/-- For `x > 0`, `sechTwo x` lies strictly between `0` and `1`. -/
theorem sechTwo_mem_Ioo {x : ℝ} (hx : 0 < x) :
    sechTwo x ∈ Set.Ioo 0 1 := by
  rw [sechTwo_eq_inv_cosh, mem_Ioo]
  have hcosh_gt : 1 < Real.cosh (2 * x) := by
    have h2x : (2 * x : ℝ) ≠ 0 := by linarith
    exact (Real.one_lt_cosh).mpr h2x
  exact ⟨inv_pos.mpr (lt_trans zero_lt_one hcosh_gt), inv_lt_one_of_one_lt₀ hcosh_gt⟩

/-- `sechTwo` is strictly decreasing on `[0, ∞)`. -/
theorem strictAntiOn_sechTwo :
    StrictAntiOn sechTwo (Set.Ici 0) := by
  intro x hx y hy hxy
  rw [sechTwo_eq_inv_cosh, sechTwo_eq_inv_cosh]
  refine inv_strictAnti₀ (Real.cosh_pos _) ?_
  have hcosh_mono : StrictMonoOn Real.cosh (Set.Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) Real.continuous_cosh.continuousOn ?_
    intro t ht
    rw [interior_Ici] at ht
    rw [Real.deriv_cosh]
    exact Real.sinh_pos_iff.mpr ht
  exact hcosh_mono (mul_nonneg zero_le_two hx) (mul_nonneg zero_le_two hy) (by linarith)

/-- The half-line inverse hyperbolic secant
`z ↦ (1 / 2) * log ((1 + √(1 - z ^ 2)) / z)`. -/
def halfArsech (z : ℝ) : ℝ :=
  (1 / 2) * Real.log ((1 + Real.sqrt (1 - z ^ 2)) / z)

/-- Definitional unfolding of `halfArsech`. -/
theorem halfArsech_def (z : ℝ) :
    halfArsech z = (1 / 2) * Real.log ((1 + Real.sqrt (1 - z ^ 2)) / z) := by
  rw [halfArsech]

/-- At `1`, `halfArsech 1 = 0`. -/
@[simp, grind =]
theorem halfArsech_one :
    halfArsech 1 = 0 := by
  simp [halfArsech_def]

/-- Left inverse identity on `[0, ∞)`: `halfArsech (sechTwo x) = x`. -/
@[simp, grind =]
theorem halfArsech_sechTwo {x : ℝ} (hx : 0 ≤ x) :
    halfArsech (sechTwo x) = x := by
  rw [halfArsech_def, sechTwo_def]
  set E := Real.exp (2 * x)
  have hE_pos : 0 < E := Real.exp_pos (2 * x)
  have hE_ge : 1 ≤ E := Real.one_le_exp (mul_nonneg zero_le_two hx)
  have hEm : Real.exp (-2 * x) = E⁻¹ := by
    rw [show -2 * x = -(2 * x) by ring, Real.exp_neg]
  rw [hEm]
  have hsum_pos : 0 < E + E⁻¹ := add_pos hE_pos (inv_pos.mpr hE_pos)
  have h1z2 : 1 - (2 / (E + E⁻¹)) ^ 2 = ((E - E⁻¹) / (E + E⁻¹)) ^ 2 := by
    field_simp [hE_pos.ne', hsum_pos.ne']
    ring
  have hEnn : 0 ≤ (E - E⁻¹) / (E + E⁻¹) := by
    refine div_nonneg (sub_nonneg.mpr ?_) hsum_pos.le
    exact (inv_le_one_of_one_le₀ hE_ge).trans hE_ge
  rw [h1z2, Real.sqrt_sq hEnn]
  have hquot : (1 + (E - E⁻¹) / (E + E⁻¹)) / (2 / (E + E⁻¹)) = E := by
    field_simp [hsum_pos.ne']
    ring
  rw [hquot, Real.log_exp]
  ring

/-- Right inverse identity on `(0, 1]`: `sechTwo (halfArsech z) = z`. -/
@[simp, grind =]
theorem sechTwo_halfArsech {z : ℝ} (hz0 : 0 < z) (hz1 : z ≤ 1) :
    sechTwo (halfArsech z) = z := by
  rw [sechTwo_def, halfArsech_def]
  set s := Real.sqrt (1 - z ^ 2)
  have h1z2_nn : 0 ≤ 1 - z ^ 2 := by nlinarith
  have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
  have hs_sq : s ^ 2 = 1 - z ^ 2 := Real.sq_sqrt h1z2_nn
  set u := (1 + s) / z
  have hu_pos : 0 < u := div_pos (by linarith) hz0
  have h2half : 2 * (1 / 2 * Real.log u) = Real.log u := by ring
  have hm2half : -2 * (1 / 2 * Real.log u) = -Real.log u := by ring
  rw [h2half, hm2half, Real.exp_log hu_pos, Real.exp_neg, Real.exp_log hu_pos]
  have h1s_pos : 0 < 1 + s := by linarith
  dsimp only [u]
  field_simp [hz0.ne', h1s_pos.ne']
  nlinarith [hs_sq]

/-- For `z ∈ (0, 1)`, `halfArsech z` is strictly positive. -/
theorem halfArsech_pos {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) :
    0 < halfArsech z := by
  rw [halfArsech_def]
  refine mul_pos (by norm_num) (Real.log_pos ?_)
  rw [one_lt_div hz0]
  have hsub : 0 < 1 - z ^ 2 := by nlinarith
  have hs : 0 < Real.sqrt (1 - z ^ 2) := Real.sqrt_pos.mpr hsub
  linarith

/-- `halfArsech` is strictly decreasing on `(0, 1]`. -/
theorem strictAntiOn_halfArsech :
    StrictAntiOn halfArsech (Set.Ioc 0 1) := by
  intro z₁ hz₁ z₂ hz₂ hzlt
  have hx₁ : 0 ≤ halfArsech z₁ := by
    rcases hz₁.2.eq_or_lt with rfl | hlt
    · simp
    · exact (halfArsech_pos hz₁.1 hlt).le
  have hx₂ : 0 ≤ halfArsech z₂ := by
    rcases hz₂.2.eq_or_lt with rfl | hlt
    · simp
    · exact (halfArsech_pos hz₂.1 hlt).le
  by_contra hle
  push Not at hle
  rcases hle.eq_or_lt with hEq | hlt
  · have hEq' := congrArg sechTwo hEq
    rw [sechTwo_halfArsech hz₂.1 hz₂.2, sechTwo_halfArsech hz₁.1 hz₁.2] at hEq'
    exact hzlt.ne hEq'
  · have hanti := strictAntiOn_sechTwo hx₁ hx₂ hlt
    rw [sechTwo_halfArsech hz₁.1 hz₁.2, sechTwo_halfArsech hz₂.1 hz₂.2] at hanti
    exact hzlt.not_gt hanti

/-- `halfArsech` is continuous on `(0, 1]`. -/
theorem continuousOn_halfArsech :
    ContinuousOn halfArsech (Set.Ioc 0 1) := by
  unfold halfArsech
  refine continuousOn_const.mul ?_
  have hinner : ContinuousOn (fun z : ℝ ↦ (1 + Real.sqrt (1 - z ^ 2)) / z) (Set.Ioc 0 1) := by
    refine ContinuousOn.div ?_ continuousOn_id (fun z hz ↦ hz.1.ne')
    exact continuousOn_const.add ((continuous_const.sub (continuous_pow 2)).sqrt.continuousOn)
  refine Real.continuousOn_log.comp hinner fun z hz ↦ ?_
  exact (div_pos (by positivity) hz.1).ne'

/-- `halfArsech` is Borel measurable on `ℝ`. -/
@[fun_prop]
theorem measurable_halfArsech :
    Measurable halfArsech := by
  unfold halfArsech
  fun_prop

/-- Explicit derivative of `halfArsech` on `(0, 1)`:
`HasDerivAt halfArsech (-(1 / (2 * z * √(1 - z ^ 2)))) z`. -/
theorem hasDerivAt_halfArsech {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) :
    HasDerivAt halfArsech (-(1 / (2 * z * Real.sqrt (1 - z ^ 2)))) z := by
  unfold halfArsech
  have hsub_pos : 0 < 1 - z ^ 2 := by nlinarith
  set s := Real.sqrt (1 - z ^ 2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hsub_pos
  have hs_sq : s ^ 2 = 1 - z ^ 2 := Real.sq_sqrt hsub_pos.le
  have hpoly : HasDerivAt (fun t : ℝ ↦ 1 - t ^ 2) (-2 * z) z := by
    simpa [show -(2 * z ^ (2 - 1)) = -2 * z by ring] using
      (hasDerivAt_pow 2 z).const_sub (1 : ℝ)
  have hsqrt : HasDerivAt (fun t : ℝ ↦ Real.sqrt (1 - t ^ 2)) ((-2 * z) / (2 * s)) z := by
    have hc := (Real.hasDerivAt_sqrt hsub_pos.ne').comp z hpoly
    exact hc.congr_deriv (by dsimp only [s]; ring)
  have hnum : HasDerivAt (fun t : ℝ ↦ 1 + Real.sqrt (1 - t ^ 2)) ((-2 * z) / (2 * s)) z := by
    simpa using hsqrt.const_add 1
  have hquot : HasDerivAt (fun t : ℝ ↦ (1 + Real.sqrt (1 - t ^ 2)) / t)
      (((-2 * z) / (2 * s) * z - (1 + s) * 1) / z ^ 2) z :=
    hnum.div (hasDerivAt_id z) hz0.ne'
  have hu_pos : 0 < (1 + s) / z := div_pos (by linarith) hz0
  have hlog := (hquot.log hu_pos.ne').const_mul (1 / 2)
  refine hlog.congr_deriv ?_
  dsimp only [s] at *
  field_simp [hz0.ne', hs_pos.ne', (show (1 + s) ≠ 0 by linarith)]
  nlinarith [hs_sq]

/-! ### 5. Pushforward density of `Beta(1 / 2, k + 1 / 2)` under `halfArsech` -/

/-- The Lebesgue density on `(0, ∞)` of `halfArsech(Z)` for `Z ~ Beta(1 / 2, k + 1 / 2)`. -/
def halfArsechBetaPDFReal (k : ℕ) (x : ℝ) : ℝ :=
  if 0 < x then
    (2 ^ (2 * (k : ℝ) + 3 / 2) / (Real.pi * (Nat.choose (2 * k) k : ℝ))) *
      ((Real.exp x + Real.exp (-x)) / (Real.exp (2 * x) + Real.exp (-2 * x))) *
      ((Real.exp x - Real.exp (-x)) ^ 2 / (Real.exp (2 * x) + Real.exp (-2 * x))) ^ k
  else 0

/-- Definitional unfolding of `halfArsechBetaPDFReal`. -/
theorem halfArsechBetaPDFReal_def (k : ℕ) (x : ℝ) :
    halfArsechBetaPDFReal k x =
      if 0 < x then
        (2 ^ (2 * (k : ℝ) + 3 / 2) / (Real.pi * (Nat.choose (2 * k) k : ℝ))) *
          ((Real.exp x + Real.exp (-x)) / (Real.exp (2 * x) + Real.exp (-2 * x))) *
          ((Real.exp x - Real.exp (-x)) ^ 2 / (Real.exp (2 * x) + Real.exp (-2 * x))) ^ k
      else 0 := by
  rw [halfArsechBetaPDFReal]

/-- `halfArsechBetaPDFReal k x` vanishes for `x ≤ 0`. -/
@[simp, grind =]
theorem halfArsechBetaPDFReal_of_nonpos (k : ℕ) {x : ℝ} (hx : x ≤ 0) :
    halfArsechBetaPDFReal k x = 0 := by
  rw [halfArsechBetaPDFReal_def, ite_eq_right (not_lt.mpr hx)]

/-- Explicit formula for `halfArsechBetaPDFReal k x` when `x > 0`. -/
@[simp, grind =]
theorem halfArsechBetaPDFReal_of_pos (k : ℕ) {x : ℝ} (hx : 0 < x) :
    halfArsechBetaPDFReal k x =
      (2 ^ (2 * (k : ℝ) + 3 / 2) / (Real.pi * (Nat.choose (2 * k) k : ℝ))) *
        ((Real.exp x + Real.exp (-x)) / (Real.exp (2 * x) + Real.exp (-2 * x))) *
        ((Real.exp x - Real.exp (-x)) ^ 2 / (Real.exp (2 * x) + Real.exp (-2 * x))) ^ k := by
  rw [halfArsechBetaPDFReal_def, ite_eq_left hx]

/-- `halfArsechBetaPDFReal k` is nonnegative everywhere on `ℝ`. -/
theorem halfArsechBetaPDFReal_nonneg (k : ℕ) (x : ℝ) :
    0 ≤ halfArsechBetaPDFReal k x := by
  rw [halfArsechBetaPDFReal_def]
  split_ifs with hx
  · have hchoose : (0 : ℝ) < (Nat.choose (2 * k) k : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have hpow2 : (0 : ℝ) < 2 ^ (2 * (k : ℝ) + 3 / 2) := Real.rpow_pos_of_pos zero_lt_two _
    have hden : 0 < Real.exp (2 * x) + Real.exp (-2 * x) :=
      add_pos (Real.exp_pos _) (Real.exp_pos _)
    have hnum : 0 < Real.exp x + Real.exp (-x) :=
      add_pos (Real.exp_pos _) (Real.exp_pos _)
    exact mul_nonneg (mul_nonneg (div_nonneg hpow2.le (mul_pos Real.pi_pos hchoose).le)
      (div_nonneg hnum.le hden.le)) (pow_nonneg (div_nonneg (sq_nonneg _) hden.le) k)
  · exact le_rfl

/-- `halfArsechBetaPDFReal k` is Borel measurable on `ℝ`. -/
@[fun_prop]
theorem measurable_halfArsechBetaPDFReal (k : ℕ) :
    Measurable (halfArsechBetaPDFReal k) := by
  unfold halfArsechBetaPDFReal
  exact Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const

private lemma inv_beta_half_nat_add_half (k : ℕ) :
    1 / beta (1 / 2) ((k : ℝ) + 1 / 2) =
      (4 : ℝ) ^ k / (Real.pi * (Nat.choose (2 * k) k : ℝ)) := by
  have hsum : (1 / 2 : ℝ) + ((k : ℝ) + 1 / 2) = (k : ℝ) + 1 := by ring
  rw [beta, hsum, Real.Gamma_one_half_eq, Real.Gamma_nat_add_half_eq_factorial k,
    Real.Gamma_nat_eq_factorial]
  have hchoose_eq : ((2 * k)! : ℝ) = (Nat.choose (2 * k) k : ℝ) * (k ! : ℝ) * (k ! : ℝ) := by
    have hnat := Nat.choose_mul_factorial_mul_factorial (show k ≤ 2 * k by omega)
    rw [show 2 * k - k = k by omega] at hnat
    exact_mod_cast hnat.symm
  rw [hchoose_eq]
  have hchoose_pos : (0 : ℝ) < (Nat.choose (2 * k) k : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hkfac_pos : (0 : ℝ) < (k ! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hsqrt_pi_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hsq_pi : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
  field_simp [hchoose_pos.ne', hkfac_pos.ne', hsqrt_pi_pos.ne', Real.pi_ne_zero]
  nlinarith [hsq_pi]

private lemma hasDerivAt_sechTwo (x : ℝ) :
    HasDerivAt sechTwo (-2 * Real.sinh (2 * x) / (Real.cosh (2 * x)) ^ 2) x := by
  have h2 : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 x := by
    simpa using (hasDerivAt_id x).const_mul 2
  have hcosh : HasDerivAt (fun t : ℝ ↦ Real.cosh (2 * t)) (Real.sinh (2 * x) * 2) x :=
    (Real.hasDerivAt_cosh (2 * x)).comp x h2
  have hinv := hcosh.inv (Real.cosh_pos (2 * x)).ne'
  have heq : sechTwo = fun t : ℝ ↦ (Real.cosh (2 * t))⁻¹ := funext sechTwo_eq_inv_cosh
  rw [heq]
  refine hinv.congr_deriv ?_
  ring

private lemma beta_jacobian_algebra {C A B D K : ℝ} (hA : A ≠ 0) (hD : 0 < D) :
    C * (Real.sqrt D / Real.sqrt 2) * (K * (Real.sqrt D / A)) * (2 * (A * B / 2) / (D / 2) ^ 2) =
      C * (2 * Real.sqrt 2) * (B / D) * K := by
  have hD_sq : Real.sqrt D ^ 2 = D := Real.sq_sqrt hD.le
  have h2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hsqrt2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  field_simp [hD.ne', hA, hsqrt2_ne]
  linear_combination 2 * C * K * B * hD_sq - C * D * K * B * h2_sq

private lemma betaPDFReal_sechTwo_mul_abs_deriv (k : ℕ) {x : ℝ} (hx : 0 < x) :
    betaPDFReal (1 / 2) ((k : ℝ) + 1 / 2) (sechTwo x) *
        |-2 * Real.sinh (2 * x) / (Real.cosh (2 * x)) ^ 2| =
      halfArsechBetaPDFReal k x := by
  have hz_mem : sechTwo x ∈ Ioo (0 : ℝ) 1 := sechTwo_mem_Ioo hx
  rw [betaPDFReal, ite_eq_left ⟨hz_mem.1, hz_mem.2⟩, halfArsechBetaPDFReal_of_pos k hx,
    inv_beta_half_nat_add_half k]
  have hsinh2_pos : 0 < Real.sinh (2 * x) := Real.sinh_pos_iff.mpr (by linarith)
  have hcosh2_pos : 0 < Real.cosh (2 * x) := Real.cosh_pos (2 * x)
  have habs : |-2 * Real.sinh (2 * x) / (Real.cosh (2 * x)) ^ 2| =
      2 * Real.sinh (2 * x) / (Real.cosh (2 * x)) ^ 2 := by
    rw [show -2 * Real.sinh (2 * x) / (Real.cosh (2 * x)) ^ 2 =
        -(2 * Real.sinh (2 * x) / (Real.cosh (2 * x)) ^ 2) by ring,
      abs_neg, abs_of_pos (div_pos (mul_pos zero_lt_two hsinh2_pos) (sq_pos_of_pos hcosh2_pos))]
  rw [habs]
  have hexp1 : (1 / 2 : ℝ) - 1 = -(1 / 2) := by ring
  have hexp2 : (k : ℝ) + 1 / 2 - 1 = (k : ℝ) - 1 / 2 := by ring
  rw [hexp1, hexp2]
  set E := Real.exp x
  have hE_pos : 0 < E := Real.exp_pos x
  have hE_gt : 1 < E := Real.one_lt_exp_iff.mpr hx
  set D := Real.exp (2 * x) + Real.exp (-2 * x)
  have hD_eq : D = E ^ 2 + (E ^ 2)⁻¹ := by
    dsimp only [D]
    rw [show 2 * x = x + x by ring, Real.exp_add,
      show -2 * x = -(x + x) by ring, Real.exp_neg, Real.exp_add]
    ring
  have hD_pos : 0 < D := add_pos (Real.exp_pos _) (Real.exp_pos _)
  set A := Real.exp x - Real.exp (-x)
  have hA_eq : A = E - E⁻¹ := by
    dsimp only [A]; rw [Real.exp_neg]
  have hA_pos : 0 < A := by
    rw [hA_eq]
    have hinv_lt : E⁻¹ < 1 := inv_lt_one_of_one_lt₀ hE_gt
    linarith
  set B := Real.exp x + Real.exp (-x)
  have hB_eq : B = E + E⁻¹ := by
    dsimp only [B]; rw [Real.exp_neg]
  have hsech : sechTwo x = 2 / D := sechTwo_def x
  have hcosh2 : Real.cosh (2 * x) = D / 2 := by
    rw [Real.cosh_eq, show -(2 * x) = -2 * x by ring]
  have hsinh2 : Real.sinh (2 * x) = A * B / 2 := by
    rw [Real.sinh_eq, show -(2 * x) = -2 * x by ring,
      show 2 * x = x + x by ring, Real.exp_add,
      show -2 * x = -(x + x) by ring, Real.exp_neg, Real.exp_add, hA_eq, hB_eq]
    field_simp [hE_pos.ne']
    ring
  have h1_sub_sech : 1 - sechTwo x = A ^ 2 / D := by
    rw [hsech, hD_eq, hA_eq]
    field_simp [hE_pos.ne', (hD_eq ▸ hD_pos).ne']
    ring
  have hsech_rpow : (sechTwo x) ^ (-(1 / 2 : ℝ)) = Real.sqrt D / Real.sqrt 2 := by
    rw [hsech, Real.rpow_neg (div_nonneg zero_le_two hD_pos.le),
      ← Real.sqrt_eq_rpow, Real.sqrt_div zero_le_two, inv_div]
  have h1sub_rpow : (1 - sechTwo x) ^ ((k : ℝ) - 1 / 2) =
      (A ^ 2 / D) ^ k * (Real.sqrt D / A) := by
    have hpos_base : 0 < A ^ 2 / D := div_pos (sq_pos_of_pos hA_pos) hD_pos
    rw [h1_sub_sech, show (k : ℝ) - 1 / 2 = (k : ℝ) + (-(1 / 2 : ℝ)) by ring,
      Real.rpow_add hpos_base, Real.rpow_natCast, Real.rpow_neg hpos_base.le,
      ← Real.sqrt_eq_rpow, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hA_pos.le, inv_div]
  have hpow2 : (2 : ℝ) ^ (2 * (k : ℝ) + 3 / 2) = (4 : ℝ) ^ k * (2 * Real.sqrt 2) := by
    have h4k : (2 : ℝ) ^ (2 * (k : ℝ)) = (4 : ℝ) ^ k := by
      rw [Real.rpow_mul zero_le_two, show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num, Real.rpow_natCast]
    have h32 : (2 : ℝ) ^ (3 / 2 : ℝ) = 2 * Real.sqrt 2 := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add zero_lt_two,
        Real.rpow_one, Real.sqrt_eq_rpow]
    rw [Real.rpow_add zero_lt_two, h4k, h32]
  rw [hsech_rpow, h1sub_rpow, hcosh2, hsinh2, hpow2]
  have halg := beta_jacobian_algebra (C := (4 : ℝ) ^ k / (Real.pi * (Nat.choose (2 * k) k : ℝ)))
    (K := (A ^ 2 / D) ^ k) (B := B) hA_pos.ne' hD_pos
  rw [halg]
  ring

/-- **Exact pushforward density of `Beta(1 / 2, k + 1 / 2)` under `halfArsech`.**
For every `k : ℕ`, pushing `betaMeasure (1 / 2) (k + 1 / 2)` forward along `halfArsech` yields
`volume.withDensity (fun x ↦ ENNReal.ofReal (halfArsechBetaPDFReal k x))`. -/
theorem map_halfArsech_betaMeasure (k : ℕ) :
    (betaMeasure (1 / 2) ((k : ℝ) + 1 / 2)).map halfArsech =
      volume.withDensity (fun x ↦ ENNReal.ofReal (halfArsechBetaPDFReal k x)) := by
  have himage_Ioi : sechTwo '' Ioi (0 : ℝ) = Ioo 0 1 := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact sechTwo_mem_Ioo hx
    · intro hz
      refine ⟨halfArsech z, halfArsech_pos hz.1 hz.2, sechTwo_halfArsech hz.1 hz.2.le⟩
  have hinj : InjOn sechTwo (Ioi (0 : ℝ)) :=
    strictAntiOn_sechTwo.injOn.mono Ioi_subset_Ici_self
  have hpush_sech :
      ((volume.restrict (Ioi (0 : ℝ))).withDensity
          (fun x ↦ ENNReal.ofReal (halfArsechBetaPDFReal k x))).map sechTwo =
        betaMeasure (1 / 2) ((k : ℝ) + 1 / 2) := by
    have hcongr : (fun x ↦ ENNReal.ofReal (halfArsechBetaPDFReal k x)) =ᵐ[volume.restrict (Ioi 0)]
        fun x ↦ ENNReal.ofReal |-2 * Real.sinh (2 * x) / (Real.cosh (2 * x)) ^ 2| *
          betaPDF (1 / 2) ((k : ℝ) + 1 / 2) (sechTwo x) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      rw [← betaPDFReal_sechTwo_mul_abs_deriv k hx, betaPDF,
        ← ENNReal.ofReal_mul (abs_nonneg _), mul_comm]
    rw [withDensity_congr_ae hcongr,
      TauCeti.MeasureTheory.map_withDensity_abs_deriv_mul measurableSet_Ioi
        (fun x _ ↦ (hasDerivAt_sechTwo x).hasDerivWithinAt) hinj,
      himage_Ioi, ← TauCeti.Probability.betaMeasure_eq_withDensity_restrict_Ioo]
  rw [← hpush_sech]
  have hmeas_sech : Measurable sechTwo := by
    unfold sechTwo; fun_prop
  rw [Measure.map_map measurable_halfArsech hmeas_sech]
  have hid : (halfArsech ∘ sechTwo) =ᵐ[(volume.restrict (Ioi (0 : ℝ))).withDensity
      (fun x ↦ ENNReal.ofReal (halfArsechBetaPDFReal k x))] id := by
    refine withDensity_absolutelyContinuous _ _ ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact halfArsech_sechTwo (mem_Ioi.mp hx).le
  rw [Measure.map_congr hid, Measure.map_id, ← restrict_withDensity measurableSet_Ioi]
  refine Measure.restrict_eq_self_of_ae_mem ?_
  rw [ae_withDensity_iff (measurable_halfArsechBetaPDFReal k).ennreal_ofReal]
  refine ae_of_all _ fun x hx ↦ ?_
  by_contra hle
  exact hx (by simp [halfArsechBetaPDFReal_of_nonpos k (not_lt.mp hle)])

/-- The measure `volume.withDensity (fun x ↦ ENNReal.ofReal (halfArsechBetaPDFReal k x))` is a
Borel probability measure on `ℝ` for every `k : ℕ`. -/
theorem isProbabilityMeasure_withDensity_halfArsechBetaPDFReal (k : ℕ) :
    IsProbabilityMeasure
      (volume.withDensity (fun x ↦ ENNReal.ofReal (halfArsechBetaPDFReal k x))) := by
  rw [← map_halfArsech_betaMeasure k]
  have hα : (0 : ℝ) < 1 / 2 := by norm_num
  have hβ : (0 : ℝ) < (k : ℝ) + 1 / 2 := by positivity
  let _ : IsProbabilityMeasure (betaMeasure (1 / 2) ((k : ℝ) + 1 / 2)) :=
    isProbabilityMeasureBeta hα hβ
  exact (Measure.isProbabilityMeasure_map_iff measurable_halfArsech.aemeasurable).mpr inferInstance

/-- For every `k : ℕ`, `halfArsechBetaPDFReal k` integrates to `1` on `(0, ∞)`. -/
@[simp, grind =]
theorem integral_halfArsechBetaPDFReal (k : ℕ) :
    ∫ x in Set.Ioi (0 : ℝ), halfArsechBetaPDFReal k x = 1 := by
  let μ := volume.withDensity (fun x ↦ ENNReal.ofReal (halfArsechBetaPDFReal k x))
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_withDensity_halfArsechBetaPDFReal k
  have hmass : μ.real Set.univ = ∫ x in Set.univ, halfArsechBetaPDFReal k x :=
    TauCeti.MeasureTheory.measureReal_withDensity_ofReal
      (ae_of_all _ (halfArsechBetaPDFReal_nonneg k)) MeasurableSet.univ.nullMeasurableSet
      (measurable_halfArsechBetaPDFReal k).aemeasurable.restrict
  rw [probReal_univ, Measure.restrict_univ] at hmass
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx ↦ halfArsechBetaPDFReal_of_nonpos k (not_lt.mp hx))]
  exact hmass.symm

end ProbabilityTheory
