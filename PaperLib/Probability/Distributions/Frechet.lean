/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.MeasureTheory.Measure.Typeclasses.NullSingletonClass
public import TauCeti.Probability.Distributions.GeneralizedExtremeValue.Basic
public import TauCeti.Probability.Distributions.Weibull.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
import TauCeti.Probability.Distributions.GeneralizedExtremeValue.Cdf

/-!
# The Shape–Scale Fréchet Distribution and Power-Law Tail Bounds

This module develops the two-parameter shape–scale Fréchet extreme-value distribution
`ProbabilityTheory.frechetScaleMeasure α s` on `ℝ` with shape `α > 0` and scale `s > 0`, together
with its explicit Lebesgue density, cumulative distribution function, reciprocal-Weibull and
generalized extreme-value identifications, extreme-value Poisson-limit convergence, and layer-cake
truncated moment bounds for fourth-power heavy tails.

Invalid parameters (`α ≤ 0` or `s ≤ 0`) yield the zero measure, matching
`TauCeti.Probability.weibullMeasure` and keeping `frechetScaleMeasure` a total family without
conflating nonpositive parameters with probability laws. The name `frechetScaleMeasure` parallels
`ProbabilityTheory.gammaScaleMeasure` and avoids colliding with the one-parameter unit-scale
`ProbabilityTheory.frechetMeasure α` in `PaperLib.Probability.ExtremeValue.DomainsOfAttraction`.

## Main declarations

* `ProbabilityTheory.frechetPDFReal`, `ProbabilityTheory.frechetPDF`,
  `ProbabilityTheory.frechetScaleMeasure`: density and law of the shape–scale Fréchet distribution,
  with `frechetScaleMeasure_def`, `frechetPDF_eq_ofReal`, `frechetPDFReal_of_pos`,
  `frechetPDFReal_of_nonpos`, `frechetPDFReal_of_shape_nonpos`, `frechetPDFReal_of_scale_nonpos`,
  `frechetPDFReal_nonneg`, `measurable_frechetPDFReal`, `measurable_frechetPDF`,
  `integrable_frechetScaleMeasure_iff`, and `integral_frechetScaleMeasure_eq`.
* `ProbabilityTheory.integrable_frechetPDFReal`,
  `ProbabilityTheory.integral_frechetPDFReal_Ioc_zero`,
  `ProbabilityTheory.integral_frechetPDFReal`, `ProbabilityTheory.lintegral_frechetPDF_eq_one`,
  `ProbabilityTheory.isProbabilityMeasure_frechetScaleMeasure`,
  `ProbabilityTheory.isProbabilityMeasure_frechetScaleMeasure_iff`,
  `ProbabilityTheory.frechetScaleMeasure_Iic_zero`,
  `ProbabilityTheory.ae_pos_frechetScaleMeasure`,
  `ProbabilityTheory.nullSingletonClass_frechetScaleMeasure`,
  `ProbabilityTheory.cdf_frechetScaleMeasure_of_pos`,
  `ProbabilityTheory.cdf_frechetScaleMeasure_of_nonpos`,
  `ProbabilityTheory.cdf_frechetScaleMeasure_eq`,
  `ProbabilityTheory.continuous_cdf_frechetScaleMeasure`,
  `ProbabilityTheory.cdf_frechetScaleMeasure_four_of_pos`: normalization, positivity, atomlessness,
  and closed-form CDF via the explicit antiderivative `t ↦ exp (-(t / s) ^ (-α))`.
* `ProbabilityTheory.frechetScaleMeasure_eq_map_inv_weibullMeasure` and
  `ProbabilityTheory.frechetScaleMeasure_eq_generalizedExtremeValueMeasure`: exact law
  identifications with the reciprocal Weibull law and the positive-shape GEV law.
* `ProbabilityTheory.tendsto_one_sub_pow_of_tendsto_mul_tail` and
  `ProbabilityTheory.tendsto_pow_tail_frechet_cdf`: extreme-value limit convergence to the Fréchet
  CDF for regularly varying power-law tails.
* `ProbabilityTheory.eventually_tail_abs_le`,
  `ProbabilityTheory.integral_sq_indicator_abs_gt_le`,
  `ProbabilityTheory.integral_pow_four_indicator_abs_le_le`, and
  `ProbabilityTheory.integral_pow_even_indicator_abs_le_le`: sharp layer-cake truncated moment
  bounds for probability measures with fourth-power absolute tails.
* `ProbabilityTheory.exists_isProbabilityMeasure_frechetScaleMeasure` and
  `ProbabilityTheory.not_isProbabilityMeasure_frechetScaleMeasure_zero`: non-vacuity and
  parameter-sharpness witnesses.

## References

* Simona Diaconu, *More Limiting Distributions for Eigenvalues of Wigner Matrices*,
  arXiv:2203.08712 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Real Set
open scoped ENNReal Topology

namespace ProbabilityTheory

variable {α s x : ℝ}

/-! ### Density and measure -/

/-- The real-valued Fréchet density with shape `α` and scale `s`.

It vanishes unless `α`, `s`, and the sample point `x` are all strictly positive. -/
def frechetPDFReal (α s x : ℝ) : ℝ :=
  if 0 < α ∧ 0 < s ∧ 0 < x then
    (α / s) * (x / s) ^ (-α - 1) * Real.exp (-(x / s) ^ (-α))
  else 0

/-- The Fréchet density, valued in `ℝ≥0∞`. -/
def frechetPDF (α s x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (frechetPDFReal α s x)

/-- The shape–scale Fréchet distribution on `ℝ` with shape `α` and scale `s`.

At nonpositive shape or scale this equals the zero measure. -/
def frechetScaleMeasure (α s : ℝ) : Measure ℝ :=
  volume.withDensity (frechetPDF α s)

/-- Unfolding formula expressing `frechetScaleMeasure α s` as Lebesgue measure weighted by
`frechetPDF α s`. -/
theorem frechetScaleMeasure_def (α s : ℝ) :
    frechetScaleMeasure α s = volume.withDensity (frechetPDF α s) := by rfl

/-- The `ℝ≥0∞`-valued Fréchet density is `ENNReal.ofReal` of `frechetPDFReal`. -/
theorem frechetPDF_eq_ofReal (α s x : ℝ) :
    frechetPDF α s x = ENNReal.ofReal (frechetPDFReal α s x) := by rw [frechetPDF]

/-- The real Fréchet density takes its explicit formula when shape, scale, and point are
positive. -/
@[simp, grind =]
theorem frechetPDFReal_of_pos (hα : 0 < α) (hs : 0 < s) (hx : 0 < x) :
    frechetPDFReal α s x = (α / s) * (x / s) ^ (-α - 1) * Real.exp (-(x / s) ^ (-α)) := by
  simp [frechetPDFReal, hα, hs, hx]

/-- The real Fréchet density vanishes on the nonpositive half-line. -/
@[simp, grind =]
theorem frechetPDFReal_of_nonpos (hx : x ≤ 0) (α s : ℝ) : frechetPDFReal α s x = 0 := by
  simp [frechetPDFReal, not_lt.mpr hx]

/-- The real Fréchet density vanishes when the shape parameter is nonpositive. -/
@[simp, grind =]
theorem frechetPDFReal_of_shape_nonpos (hα : α ≤ 0) (s x : ℝ) : frechetPDFReal α s x = 0 := by
  simp [frechetPDFReal, not_lt.mpr hα]

/-- The real Fréchet density vanishes when the scale parameter is nonpositive. -/
@[simp, grind =]
theorem frechetPDFReal_of_scale_nonpos (hs : s ≤ 0) (α x : ℝ) : frechetPDFReal α s x = 0 := by
  simp [frechetPDFReal, not_lt.mpr hs]

/-- The `ℝ≥0∞`-valued Fréchet density vanishes on the nonpositive half-line. -/
@[simp, grind =]
theorem frechetPDF_of_nonpos (hx : x ≤ 0) (α s : ℝ) : frechetPDF α s x = 0 := by
  rw [frechetPDF_eq_ofReal, frechetPDFReal_of_nonpos hx, ENNReal.ofReal_zero]

/-- The `ℝ≥0∞`-valued Fréchet density vanishes when the shape parameter is nonpositive. -/
@[simp, grind =]
theorem frechetPDF_of_shape_nonpos (hα : α ≤ 0) (s x : ℝ) : frechetPDF α s x = 0 := by
  rw [frechetPDF_eq_ofReal, frechetPDFReal_of_shape_nonpos hα, ENNReal.ofReal_zero]

/-- The `ℝ≥0∞`-valued Fréchet density vanishes when the scale parameter is nonpositive. -/
@[simp, grind =]
theorem frechetPDF_of_scale_nonpos (hs : s ≤ 0) (α x : ℝ) : frechetPDF α s x = 0 := by
  rw [frechetPDF_eq_ofReal, frechetPDFReal_of_scale_nonpos hs, ENNReal.ofReal_zero]

/-- At positive parameters and a positive point, `frechetPDF` equals `ENNReal.ofReal` of the
explicit Fréchet density formula. -/
@[simp, grind =]
theorem frechetPDF_of_pos (hα : 0 < α) (hs : 0 < s) (hx : 0 < x) :
    frechetPDF α s x =
      ENNReal.ofReal ((α / s) * (x / s) ^ (-α - 1) * Real.exp (-(x / s) ^ (-α))) := by
  rw [frechetPDF_eq_ofReal, frechetPDFReal_of_pos hα hs hx]

/-- The real-valued Fréchet density is everywhere nonnegative. -/
theorem frechetPDFReal_nonneg (α s x : ℝ) : 0 ≤ frechetPDFReal α s x := by
  rw [frechetPDFReal]
  split_ifs with h
  · exact mul_nonneg (mul_nonneg (div_nonneg h.1.le h.2.1.le)
      (Real.rpow_nonneg (div_nonneg h.2.2.le h.2.1.le) _)) (Real.exp_pos _).le
  · exact le_rfl

/-- At positive parameters, `frechetPDFReal α s x` is strictly positive iff `0 < x`. -/
theorem frechetPDFReal_pos_iff (hα : 0 < α) (hs : 0 < s) : 0 < frechetPDFReal α s x ↔ 0 < x := by
  constructor
  · contrapose!; intro hx; rw [frechetPDFReal_of_nonpos hx α s]
  · intro hx; rw [frechetPDFReal_of_pos hα hs hx]; positivity

/-- Converting `frechetPDF` back to `ℝ` recovers `frechetPDFReal`. -/
@[simp]
theorem toReal_frechetPDF (α s x : ℝ) : (frechetPDF α s x).toReal = frechetPDFReal α s x :=
  ENNReal.toReal_ofReal (frechetPDFReal_nonneg α s x)

/-- The real-valued Fréchet density is Borel measurable in the sample point. -/
@[fun_prop]
theorem measurable_frechetPDFReal (α s : ℝ) : Measurable (frechetPDFReal α s) := by
  unfold frechetPDFReal
  exact Measurable.ite (by measurability) (by fun_prop) measurable_const

/-- The `ℝ≥0∞`-valued Fréchet density is Borel measurable in the sample point. -/
@[fun_prop]
theorem measurable_frechetPDF (α s : ℝ) : Measurable (frechetPDF α s) :=
  (measurable_frechetPDFReal α s).ennreal_ofReal

/-- If either parameter is nonpositive, `frechetScaleMeasure α s` is the zero measure. -/
@[simp]
theorem frechetScaleMeasure_of_not_pos (h : ¬ (0 < α ∧ 0 < s)) : frechetScaleMeasure α s = 0 := by
  have hpdf : frechetPDF α s = 0 := by
    funext y; simp only [frechetPDF, frechetPDFReal]
    rw [ite_eq_right (fun hy ↦ h ⟨hy.1, hy.2.1⟩), ENNReal.ofReal_zero]; rfl
  rw [frechetScaleMeasure_def, hpdf, withDensity_zero]

/-- Every shape–scale Fréchet measure assigns zero mass to `(-∞, 0]`. -/
@[simp, grind =]
theorem frechetScaleMeasure_Iic_zero (α s : ℝ) : frechetScaleMeasure α s (Iic 0) = 0 := by
  rw [frechetScaleMeasure_def, withDensity_apply _ measurableSet_Iic]
  refine lintegral_eq_zero_of_ae_eq_zero ?_
  filter_upwards [ae_restrict_mem measurableSet_Iic] with y hy
  simpa only [Pi.zero_apply] using frechetPDF_of_nonpos hy α s

/-- Every shape–scale Fréchet measure is concentrated on the open positive half-line `(0, ∞)`. -/
theorem ae_pos_frechetScaleMeasure (α s : ℝ) : ∀ᵐ x ∂frechetScaleMeasure α s, 0 < x := by
  rw [ae_iff]; simpa only [not_lt, ← Iic_def] using frechetScaleMeasure_Iic_zero α s

/-- Every shape–scale Fréchet measure has null singletons (is atomless). -/
instance nullSingletonClass_frechetScaleMeasure (α s : ℝ) :
    NullSingletonClass (frechetScaleMeasure α s) := by rw [frechetScaleMeasure_def]; infer_instance

section Transfer

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Integrability transfer.** A function is integrable against `frechetScaleMeasure α s` iff its
density-weighted version is Lebesgue integrable. -/
theorem integrable_frechetScaleMeasure_iff (α s : ℝ) {g : ℝ → E} :
    Integrable g (frechetScaleMeasure α s) ↔
      Integrable (fun y ↦ frechetPDFReal α s y • g y) := by
  rw [frechetScaleMeasure_def, funext (frechetPDF_eq_ofReal α s)]
  exact TauCeti.MeasureTheory.integrable_withDensity_ofReal_iff
    (measurable_frechetPDFReal α s).aemeasurable
    (ae_of_all _ (frechetPDFReal_nonneg α s))

/-- **Integral transfer.** An integral against `frechetScaleMeasure α s` equals the density-weighted
Lebesgue integral. -/
theorem integral_frechetScaleMeasure_eq (α s : ℝ) (g : ℝ → E) :
    ∫ y, g y ∂frechetScaleMeasure α s = ∫ y, frechetPDFReal α s y • g y := by
  rw [frechetScaleMeasure_def, funext (frechetPDF_eq_ofReal α s)]
  exact TauCeti.MeasureTheory.integral_withDensity_ofReal
    (measurable_frechetPDFReal α s).aemeasurable
    (ae_of_all _ (frechetPDFReal_nonneg α s)) g

end Transfer

/-! ### Antiderivative, normalization, probability measure, and CDF -/

private def frechetAuxCDF (α s t : ℝ) : ℝ :=
  if 0 < t then Real.exp (-(t / s) ^ (-α)) else 0

private lemma hasDerivAt_frechetAuxCDF (hα : 0 < α) (hs : 0 < s) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (frechetAuxCDF α s) (frechetPDFReal α s t) t := by
  have hraw : HasDerivAt (fun z ↦ Real.exp (-(z / s) ^ (-α))) (frechetPDFReal α s t) t := by
    have hpow := ((hasDerivAt_id t).div_const s).rpow_const (p := -α)
      (Or.inl (div_pos ht hs).ne')
    rw [frechetPDFReal_of_pos hα hs ht]
    refine hpow.neg.exp.congr_deriv ?_
    simp only [Pi.neg_apply, id_eq]
    ring
  refine hraw.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds ht] with z hz
  exact ite_eq_left hz

private lemma tendsto_frechetAuxCDF_nhdsGT_zero (hα : 0 < α) (hs : 0 < s) :
    Tendsto (frechetAuxCDF α s) (𝓝[>] 0) (𝓝 0) := by
  have hdiv : Tendsto (fun t : ℝ ↦ t / s) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨by simpa using (continuous_id.div_const s).tendsto 0 |>.mono_left nhdsWithin_le_nhds,
        by filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t); exact div_pos ht hs⟩
  have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-((t / s)⁻¹) ^ α)) (𝓝[>] 0) (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((tendsto_rpow_atTop hα).comp (tendsto_inv_nhdsGT_zero.comp hdiv))
  refine hexp.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  simp only [frechetAuxCDF, ite_eq_left ht]
  rw [Real.inv_rpow (div_nonneg ht.le hs.le), Real.rpow_neg (div_nonneg ht.le hs.le)]

private lemma continuousWithinAt_frechetAuxCDF_zero (hα : 0 < α) (hs : 0 < s) :
    ContinuousWithinAt (frechetAuxCDF α s) (Ici 0) 0 := by
  have h0 : frechetAuxCDF α s 0 = 0 := by simp [frechetAuxCDF]
  have hIci : Ici (0 : ℝ) = insert 0 (Ioi 0) := by
    ext t
    simp [le_iff_eq_or_lt, eq_comm]
  rw [ContinuousWithinAt, h0, hIci, nhdsWithin_insert, tendsto_sup]
  exact ⟨by simpa [h0] using tendsto_pure_nhds (frechetAuxCDF α s) 0,
    tendsto_frechetAuxCDF_nhdsGT_zero hα hs⟩

private lemma tendsto_frechetAuxCDF_atTop (hα : 0 < α) (hs : 0 < s) :
    Tendsto (frechetAuxCDF α s) atTop (𝓝 1) := by
  have hpow : Tendsto (fun t : ℝ ↦ -((t / s) ^ (-α))) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop hα).comp (tendsto_id.atTop_div_const hs)).neg
  have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-(t / s) ^ (-α))) atTop (𝓝 1) := by
    simpa [Function.comp_def] using (Real.continuous_exp.tendsto 0).comp hpow
  refine hexp.congr' ?_
  filter_upwards [Ioi_mem_atTop (0 : ℝ)] with t ht
  exact (ite_eq_left ht).symm

/-- The real Fréchet density is Lebesgue integrable for all parameters `α, s : ℝ`. -/
theorem integrable_frechetPDFReal (α s : ℝ) : Integrable (frechetPDFReal α s) := by
  by_cases hvalid : 0 < α ∧ 0 < s
  · rcases hvalid with ⟨hα, hs⟩
    have hIoi : IntegrableOn (frechetPDFReal α s) (Ioi 0) :=
      integrableOn_Ioi_deriv_of_nonneg (continuousWithinAt_frechetAuxCDF_zero hα hs)
        (fun t ht ↦ hasDerivAt_frechetAuxCDF hα hs ht)
        (fun t _ ↦ frechetPDFReal_nonneg α s t)
        (tendsto_frechetAuxCDF_atTop hα hs)
    refine (integrableOn_iff_integrable_of_support_subset fun y hy ↦ ?_).mp hIoi
    by_contra hy'
    exact hy (frechetPDFReal_of_nonpos (not_lt.mp hy') α s)
  · have hzero : frechetPDFReal α s = fun _ ↦ 0 := by
      funext z
      simp only [frechetPDFReal]
      rw [ite_eq_right (fun hz ↦ hvalid ⟨hz.1, hz.2.1⟩)]
    rw [hzero]
    exact integrable_zero ℝ ℝ volume

/-- For `0 < α`, `0 < s`, and `0 < x`, the integral of `frechetPDFReal α s` on `(0, x]` equals
`Real.exp (-(x / s) ^ (-α))`. -/
theorem integral_frechetPDFReal_Ioc_zero (hα : 0 < α) (hs : 0 < s) {x : ℝ} (hx : 0 < x) :
    ∫ t in Ioc 0 x, frechetPDFReal α s t = Real.exp (-(x / s) ^ (-α)) := by
  have hcont : ContinuousOn (frechetAuxCDF α s) (Icc 0 x) := by
    intro t ht
    rcases ht.1.eq_or_lt with rfl | ht0
    · exact (continuousWithinAt_frechetAuxCDF_zero hα hs).mono Icc_subset_Ici_self
    · exact (hasDerivAt_frechetAuxCDF hα hs ht0).continuousAt.continuousWithinAt
  have hderiv : ∀ t ∈ Ioo 0 x, HasDerivAt (frechetAuxCDF α s) (frechetPDFReal α s t) t :=
    fun t ht ↦ hasDerivAt_frechetAuxCDF hα hs ht.1
  have hint : IntervalIntegrable (frechetPDFReal α s) volume 0 x :=
    (integrable_frechetPDFReal α s).intervalIntegrable
  rw [← intervalIntegral.integral_of_le hx.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.le hcont hderiv hint]
  simp [frechetAuxCDF, hx]

/-- For positive shape and scale, `frechetPDFReal α s` integrates to `1` over `ℝ`. -/
theorem integral_frechetPDFReal (hα : 0 < α) (hs : 0 < s) :
    ∫ t, frechetPDFReal α s t = 1 := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioi 0)
      (fun t ht ↦ frechetPDFReal_of_nonpos (not_lt.mp ht) α s),
    integral_Ioi_of_hasDerivAt_of_nonneg (continuousWithinAt_frechetAuxCDF_zero hα hs)
      (fun t ht ↦ hasDerivAt_frechetAuxCDF hα hs ht)
      (fun t _ ↦ frechetPDFReal_nonneg α s t)
      (tendsto_frechetAuxCDF_atTop hα hs)]
  simp [frechetAuxCDF]

/-- For positive shape and scale, `frechetPDF α s` has Lebesgue integral `1`. -/
theorem lintegral_frechetPDF_eq_one (hα : 0 < α) (hs : 0 < s) :
    ∫⁻ t, frechetPDF α s t = 1 := by
  simp_rw [frechetPDF_eq_ofReal]
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_frechetPDFReal α s)
      (ae_of_all _ fun t ↦ frechetPDFReal_nonneg α s t),
    integral_frechetPDFReal hα hs, ENNReal.ofReal_one]

/-- For positive shape and scale, `frechetScaleMeasure α s` is a probability measure. -/
theorem isProbabilityMeasure_frechetScaleMeasure (hα : 0 < α) (hs : 0 < s) :
    IsProbabilityMeasure (frechetScaleMeasure α s) := by
  constructor
  rw [frechetScaleMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    lintegral_frechetPDF_eq_one hα hs]

/-- `frechetScaleMeasure α s` is a probability measure iff both shape and scale are positive. -/
@[simp]
theorem isProbabilityMeasure_frechetScaleMeasure_iff :
    IsProbabilityMeasure (frechetScaleMeasure α s) ↔ 0 < α ∧ 0 < s := by
  constructor
  · intro hp
    by_contra h
    rw [frechetScaleMeasure_of_not_pos h] at hp
    have hone : (0 : Measure ℝ) Set.univ = 1 :=
      @IsProbabilityMeasure.measure_univ ℝ _ (0 : Measure ℝ) hp
    have hzero_eq_one : (0 : ℝ≥0∞) = 1 := hone
    exact zero_ne_one hzero_eq_one
  · rintro ⟨hα, hs⟩
    exact isProbabilityMeasure_frechetScaleMeasure hα hs

/-- Every shape–scale Fréchet measure is finite, including the zero measure at invalid
parameters. -/
instance instIsFiniteMeasureFrechetScaleMeasure (α s : ℝ) :
    IsFiniteMeasure (frechetScaleMeasure α s) := by
  by_cases h : 0 < α ∧ 0 < s
  · let _ : IsProbabilityMeasure (frechetScaleMeasure α s) :=
      isProbabilityMeasure_frechetScaleMeasure h.1 h.2
    infer_instance
  · rw [frechetScaleMeasure_of_not_pos h]
    infer_instance

private lemma measureReal_frechetScaleMeasure {S : Set ℝ} (hS : MeasurableSet S) :
    (frechetScaleMeasure α s).real S = ∫ y in S, frechetPDFReal α s y := by
  rw [frechetScaleMeasure_def, funext (frechetPDF_eq_ofReal α s)]
  exact TauCeti.MeasureTheory.measureReal_withDensity_ofReal
    (ae_of_all _ (frechetPDFReal_nonneg α s)) hS.nullMeasurableSet
    (integrable_frechetPDFReal α s).aemeasurable.restrict

/-- On `(0, ∞)`, the CDF of `frechetScaleMeasure α s` equals `Real.exp (-(x / s) ^ (-α))`. -/
theorem cdf_frechetScaleMeasure_of_pos (hα : 0 < α) (hs : 0 < s) {x : ℝ} (hx : 0 < x) :
    cdf (frechetScaleMeasure α s) x = Real.exp (-(x / s) ^ (-α)) := by
  let _ : IsProbabilityMeasure (frechetScaleMeasure α s) :=
    isProbabilityMeasure_frechetScaleMeasure hα hs
  rw [cdf_eq_real, measureReal_frechetScaleMeasure measurableSet_Iic,
    (Iic_union_Ioc_eq_Iic hx.le).symm,
    setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
      (integrable_frechetPDFReal α s).integrableOn (integrable_frechetPDFReal α s).integrableOn]
  have hzero : ∫ y in Iic (0 : ℝ), frechetPDFReal α s y = 0 :=
    integral_eq_zero_of_ae ((ae_restrict_mem measurableSet_Iic).mono fun y hy ↦
      frechetPDFReal_of_nonpos hy α s)
  rw [hzero, zero_add, integral_frechetPDFReal_Ioc_zero hα hs hx]

/-- On `(-∞, 0]`, the CDF of `frechetScaleMeasure α s` vanishes. -/
theorem cdf_frechetScaleMeasure_of_nonpos (hα : 0 < α) (hs : 0 < s) {x : ℝ} (hx : x ≤ 0) :
    cdf (frechetScaleMeasure α s) x = 0 := by
  let _ : IsProbabilityMeasure (frechetScaleMeasure α s) :=
    isProbabilityMeasure_frechetScaleMeasure hα hs
  rw [cdf_eq_real, measureReal_frechetScaleMeasure measurableSet_Iic]
  exact integral_eq_zero_of_ae ((ae_restrict_mem measurableSet_Iic).mono fun y hy ↦
    frechetPDFReal_of_nonpos (hy.trans hx) α s)

/-- Closed-form CDF of `frechetScaleMeasure α s` on all of `ℝ`. -/
theorem cdf_frechetScaleMeasure_eq (hα : 0 < α) (hs : 0 < s) (x : ℝ) :
    cdf (frechetScaleMeasure α s) x =
      if x ≤ 0 then 0 else Real.exp (-(x / s) ^ (-α)) := by
  split_ifs with hx
  · exact cdf_frechetScaleMeasure_of_nonpos hα hs hx
  · exact cdf_frechetScaleMeasure_of_pos hα hs (not_le.mp hx)

/-- For positive shape and scale, the CDF of `frechetScaleMeasure α s` is continuous on `ℝ`. -/
theorem continuous_cdf_frechetScaleMeasure (hα : 0 < α) (hs : 0 < s) :
    Continuous (cdf (frechetScaleMeasure α s)) := by
  let _ : IsProbabilityMeasure (frechetScaleMeasure α s) :=
    isProbabilityMeasure_frechetScaleMeasure hα hs
  exact Measure.continuous_cdf_of_noAtoms (frechetScaleMeasure α s)

/-- Specialization of the Fréchet CDF to shape `4` and scale `(c / 2) ^ (1 / 4 : ℝ)` (`0 < c`):
for `0 < x`, `cdf (frechetScaleMeasure 4 ((c / 2) ^ (1 / 4 : ℝ))) x = Real.exp (-c * x ^ (-4) / 2)`.
-/
theorem cdf_frechetScaleMeasure_four_of_pos {c : ℝ} (hc : 0 < c) {x : ℝ} (hx : 0 < x) :
    cdf (frechetScaleMeasure 4 ((c / 2) ^ (1 / 4 : ℝ))) x =
      Real.exp (-c * x ^ (-4 : ℝ) / 2) := by
  have hs : 0 < (c / 2) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos (half_pos hc) _
  rw [cdf_frechetScaleMeasure_of_pos (by norm_num : (0 : ℝ) < 4) hs hx]
  congr 1
  rw [Real.div_rpow hx.le hs.le, ← Real.rpow_mul (half_pos hc).le,
    show (1 / 4 : ℝ) * (-4 : ℝ) = -1 by norm_num, Real.rpow_neg_one, div_inv_eq_mul]
  ring

/-! ### Reciprocal-Weibull and generalized extreme-value identifications -/

/-- **Reciprocal-Weibull identification.** For `0 < α` and `0 < s`, `frechetScaleMeasure α s` is
the pushforward of `TauCeti.Probability.weibullMeasure α s⁻¹` under `x ↦ x⁻¹`. -/
theorem frechetScaleMeasure_eq_map_inv_weibullMeasure (hα : 0 < α) (hs : 0 < s) :
    frechetScaleMeasure α s =
      (TauCeti.Probability.weibullMeasure α s⁻¹).map (fun x : ℝ ↦ x⁻¹) := by
  let _ : IsProbabilityMeasure (frechetScaleMeasure α s) :=
    isProbabilityMeasure_frechetScaleMeasure hα hs
  let _ : IsProbabilityMeasure (TauCeti.Probability.weibullMeasure α s⁻¹) :=
    TauCeti.Probability.isProbabilityMeasure_weibullMeasure hα (inv_pos.mpr hs)
  let _ : IsProbabilityMeasure
      ((TauCeti.Probability.weibullMeasure α s⁻¹).map (fun x : ℝ ↦ x⁻¹)) :=
    (Measure.isProbabilityMeasure_map_iff measurable_inv.aemeasurable).mpr inferInstance
  have hnullW : NullSingletonClass (TauCeti.Probability.weibullMeasure α s⁻¹) := by
    rw [TauCeti.Probability.weibullMeasure_def]; infer_instance
  apply Measure.eq_of_cdf
  ext x
  rcases le_or_gt x 0 with hx | hx
  · rw [cdf_frechetScaleMeasure_of_nonpos hα hs hx, cdf_eq_real, Measure.real,
      Measure.map_apply measurable_inv measurableSet_Iic]
    have hsub : (fun t : ℝ ↦ t⁻¹) ⁻¹' Iic x ⊆ Iic 0 := fun t ht ↦ by
      by_contra hpos; exact not_lt.mpr (ht.trans hx) (inv_pos.mpr (not_le.mp hpos))
    rw [measure_mono_null hsub (TauCeti.Probability.weibullMeasure_Iic_zero α s⁻¹),
      ENNReal.toReal_zero]
  · rw [cdf_frechetScaleMeasure_of_pos hα hs hx, cdf_eq_real, Measure.real,
      Measure.map_apply measurable_inv measurableSet_Iic]
    have hne : ∀ᵐ t ∂TauCeti.Probability.weibullMeasure α s⁻¹, t ≠ x⁻¹ := by
      rw [ae_iff]
      simpa only [not_not, ofPred_eq_eq_singleton] using
        measure_singleton (μ := TauCeti.Probability.weibullMeasure α s⁻¹) x⁻¹
    have hae : ((fun t : ℝ ↦ t⁻¹) ⁻¹' Iic x) =ᵐ[TauCeti.Probability.weibullMeasure α s⁻¹]
        Ioi x⁻¹ := by
      filter_upwards [TauCeti.Probability.ae_pos_weibullMeasure α s⁻¹, hne] with t ht htx
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_Ioi]
      exact ⟨fun hinv ↦ lt_of_le_of_ne ((inv_le_comm₀ hx ht).mpr hinv) htx.symm,
        fun hlt ↦ (inv_le_comm₀ hx ht).mp hlt.le⟩
    rw [measure_congr hae, ← Measure.real,
      TauCeti.Probability.measureReal_Ioi_weibullMeasure hα (inv_pos.mpr hs) (inv_pos.mpr hx)]
    congr 2
    rw [div_inv_eq_mul, inv_mul_eq_div, ← inv_div, Real.inv_rpow (div_nonneg hs.le hx.le),
      Real.rpow_neg (div_nonneg hs.le hx.le), inv_inv]

/-- **GEV identification.** For `0 < α` and `0 < s`, `frechetScaleMeasure α s` coincides with the
generalized extreme-value law `TauCeti.Probability.generalizedExtremeValueMeasure s (s / α) α⁻¹`.
-/
theorem frechetScaleMeasure_eq_generalizedExtremeValueMeasure (hα : 0 < α) (hs : 0 < s) :
    frechetScaleMeasure α s =
      TauCeti.Probability.generalizedExtremeValueMeasure s (s / α) α⁻¹ := by
  have hσ : 0 < s / α := div_pos hs hα
  have hξ : 0 < α⁻¹ := inv_pos.mpr hα
  let _ : IsProbabilityMeasure (frechetScaleMeasure α s) :=
    isProbabilityMeasure_frechetScaleMeasure hα hs
  let _ : IsProbabilityMeasure
      (TauCeti.Probability.generalizedExtremeValueMeasure s (s / α) α⁻¹) :=
    TauCeti.Probability.isProbabilityMeasure_generalizedExtremeValueMeasure hσ s α⁻¹
  apply Measure.eq_of_cdf
  ext x
  rw [cdf_frechetScaleMeasure_eq hα hs,
    TauCeti.Probability.cdf_generalizedExtremeValueMeasure_eq hσ hξ.ne' s x]
  have harg : 1 + α⁻¹ * ((x - s) / (s / α)) = x / s := by field_simp [hα.ne', hs.ne']; ring
  have hexp : -1 / α⁻¹ = -α := by field_simp [hα.ne']
  rw [harg, hexp, ite_eq_left hξ]
  rcases le_or_gt x 0 with hx | hx
  · rw [ite_eq_left hx, ite_eq_right (not_lt.mpr (div_nonpos_of_nonpos_of_nonneg hx hs.le))]
  · rw [ite_eq_right (not_le.mpr hx), ite_eq_left (div_pos hx hs)]

/-! ### Extreme-value limit convergence for power-law tails -/

private lemma log_one_sub_bounds {t : ℝ} (ht1 : t ≤ 1 / 2) :
    -t - 2 * t ^ 2 ≤ Real.log (1 - t) ∧ Real.log (1 - t) ≤ -t := by
  have h1t : 0 < 1 - t := by linarith
  refine ⟨?_, by linarith [Real.log_le_sub_one_of_pos h1t]⟩
  have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr h1t)
  rw [Real.log_inv] at hinv
  have hdiv : (1 - t)⁻¹ - 1 = t + t ^ 2 / (1 - t) := by field_simp [h1t.ne']; ring
  have hsq : t ^ 2 / (1 - t) ≤ 2 * t ^ 2 := by rw [div_le_iff₀ h1t]; nlinarith [sq_nonneg t]
  linarith

/-- **Poisson-limit exponential convergence.** If `N n → ∞` and `N n * p n → a`, then
`(1 - p n) ^ N n → Real.exp (-a)`. -/
theorem tendsto_one_sub_pow_of_tendsto_mul_tail {p : ℕ → ℝ} {N : ℕ → ℕ} {a : ℝ}
    (hN : Tendsto N atTop atTop)
    (hNp : Tendsto (fun n ↦ (N n : ℝ) * p n) atTop (𝓝 a)) :
    Tendsto (fun n ↦ (1 - p n) ^ N n) atTop (𝓝 (Real.exp (-a))) := by
  have hNreal : Tendsto (fun n ↦ (N n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hN
  have hp0 : Tendsto p atTop (𝓝 0) := by
    refine (hNp.div_atTop hNreal).congr' ?_
    filter_upwards [hNreal.eventually_gt_atTop 0] with n hn
    exact mul_div_cancel_left₀ (p n) hn.ne'
  have hp_half : ∀ᶠ n in atTop, p n < 1 / 2 :=
    hp0.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  have hlog : Tendsto (fun n ↦ (N n : ℝ) * Real.log (1 - p n)) atTop (𝓝 (-a)) := by
    have hlo : Tendsto (fun n ↦ -((N n : ℝ) * p n) - 2 * ((N n : ℝ) * p n) * p n)
        atTop (𝓝 (-a)) := by
      simpa using hNp.neg.sub ((hNp.const_mul 2).mul hp0)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hNp.neg ?_ ?_
    · filter_upwards [hp_half] with n hn
      have hmul := mul_le_mul_of_nonneg_left (log_one_sub_bounds hn.le).1
        (Nat.cast_nonneg (N n) : (0 : ℝ) ≤ N n)
      linarith
    · filter_upwards [hp_half] with n hn
      have hmul := mul_le_mul_of_nonneg_left (log_one_sub_bounds hn.le).2
        (Nat.cast_nonneg (N n) : (0 : ℝ) ≤ N n)
      linarith
  have hexp : Tendsto (fun n ↦ Real.exp ((N n : ℝ) * Real.log (1 - p n)))
      atTop (𝓝 (Real.exp (-a))) :=
    (Real.continuous_exp.tendsto (-a)).comp hlog
  refine hexp.congr' ?_
  filter_upwards [hp_half] with n hn
  rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by linarith : 0 < 1 - p n), mul_comm]

/-- **Extreme-value limit for power-law tails.** If `x ^ α * μ.real {t | x ≤ |t|} → c` with
`0 < α`, and `N n / (a n) ^ α → lam > 0` with `a n → +∞` eventually positive, then for every
`x > 0`, `(1 - μ.real {t | x * a n ≤ |t|}) ^ N n → Real.exp (-lam * c * x ^ (-α))`. -/
theorem tendsto_pow_tail_frechet_cdf {μ : Measure ℝ} {α c lam : ℝ}
    (hα : 0 < α) (hlam : 0 < lam)
    (htail : Tendsto (fun x : ℝ ↦ x ^ α * μ.real {t | x ≤ |t|}) atTop (𝓝 c))
    {N : ℕ → ℕ} {a : ℕ → ℝ}
    (ha_pos : ∀ᶠ n in atTop, 0 < a n) (ha_top : Tendsto a atTop atTop)
    (hNa : Tendsto (fun n ↦ (N n : ℝ) / (a n) ^ α) atTop (𝓝 lam))
    {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n ↦ (1 - μ.real {t | x * a n ≤ |t|}) ^ N n) atTop
      (𝓝 (Real.exp (-lam * c * x ^ (-α)))) := by
  have hNreal_top : Tendsto (fun n ↦ (N n : ℝ)) atTop atTop := by
    have hprod := Filter.Tendsto.pos_mul_atTop hlam hNa ((tendsto_rpow_atTop hα).comp ha_top)
    refine hprod.congr' ?_
    filter_upwards [ha_pos] with n hn
    exact div_mul_cancel₀ _ (Real.rpow_pos_of_pos hn α).ne'
  have hNp : Tendsto (fun n ↦ (N n : ℝ) * μ.real {t | x * a n ≤ |t|}) atTop
      (𝓝 (lam * c * x ^ (-α))) := by
    have hprod := (hNa.mul (htail.comp (ha_top.const_mul_atTop hx))).mul_const (x ^ (-α))
    refine hprod.congr' ?_
    filter_upwards [ha_pos] with n hn
    have hxa_pow : (x * a n) ^ α = x ^ α * (a n) ^ α := Real.mul_rpow hx.le hn.le
    have hcancel : x ^ α * x ^ (-α) = 1 := by
      rw [← Real.rpow_add hx, add_neg_cancel, Real.rpow_zero]
    have ha_ne : (a n) ^ α ≠ 0 := (Real.rpow_pos_of_pos hn α).ne'
    calc
      (N n : ℝ) / (a n) ^ α * ((x * a n) ^ α * μ.real {t | x * a n ≤ |t|}) * x ^ (-α)
          = (N n : ℝ) * (((a n) ^ α)⁻¹ * (a n) ^ α) * (x ^ α * x ^ (-α)) *
              μ.real {t | x * a n ≤ |t|} := by
            rw [hxa_pow, div_eq_mul_inv]
            ring
      _ = (N n : ℝ) * μ.real {t | x * a n ≤ |t|} := by
            rw [inv_mul_cancel₀ ha_ne, hcancel, mul_one, mul_one]
  have hlim := tendsto_one_sub_pow_of_tendsto_mul_tail
    (tendsto_natCast_atTop_iff.mp hNreal_top) hNp
  rwa [show -(lam * c * x ^ (-α)) = -lam * c * x ^ (-α) by ring] at hlim

/-! ### Power-law truncated moment bounds for fourth-power tails -/

/-- **Two-sided asymptotic tail bounds for a fourth-power tail.** If
`x ^ 4 * μ.real {t | x ≤ |t|} → c > 0`, then for all sufficiently large `t ≥ 1`,
`(c / 2) * t ^ (-4) ≤ μ.real {x | t ≤ |x|} ≤ (2 * c) * t ^ (-4)`. -/
theorem eventually_tail_abs_le {μ : Measure ℝ} {c : ℝ} (hc : 0 < c)
    (htail : Tendsto (fun x : ℝ ↦ x ^ (4 : ℝ) * μ.real {t | x ≤ |t|}) atTop (𝓝 c)) :
    ∃ T₀ ≥ (1 : ℝ), ∀ t ≥ T₀,
      (c / 2) * t ^ (-4 : ℝ) ≤ μ.real {x | t ≤ |x|} ∧
        μ.real {x | t ≤ |x|} ≤ (2 * c) * t ^ (-4 : ℝ) := by
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp
    (htail.eventually (Ioo_mem_nhds (by linarith : c / 2 < c) (by linarith : c < 2 * c)))
  refine ⟨max T₁ 1, le_max_right T₁ 1, fun t ht ↦ ?_⟩
  have htpos : 0 < t := lt_of_lt_of_le zero_lt_one ((le_max_right T₁ 1).trans ht)
  have hmem := hT₁ t ((le_max_left T₁ 1).trans ht)
  have hmul : t ^ (-4 : ℝ) * (t ^ (4 : ℝ) * μ.real {x | t ≤ |x|}) = μ.real {x | t ≤ |x|} := by
    rw [← mul_assoc, ← Real.rpow_add htpos, show (-4 : ℝ) + 4 = 0 by norm_num, Real.rpow_zero,
      one_mul]
  have hpow_nn : 0 ≤ t ^ (-4 : ℝ) := Real.rpow_nonneg htpos.le _
  exact ⟨by rw [← hmul, mul_comm (c / 2)]; exact mul_le_mul_of_nonneg_left hmem.1.le hpow_nn,
    by rw [← hmul, mul_comm (2 * c)]; exact mul_le_mul_of_nonneg_left hmem.2.le hpow_nn⟩

private lemma lintegral_ofReal_rpow_Ioc_zero {a p : ℝ} (ha : 0 ≤ a) (hp : -1 < p) :
    ∫⁻ t in Ioc (0 : ℝ) a, ENNReal.ofReal (t ^ p) = ENNReal.ofReal (a ^ (p + 1) / (p + 1)) := by
  have hint : IntegrableOn (fun t : ℝ ↦ t ^ p) (Ioc 0 a) :=
    (intervalIntegral.intervalIntegrable_rpow' hp).1
  rw [← ofReal_integral_eq_lintegral_ofReal hint
      ((ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ Real.rpow_nonneg ht.1.le p),
    ← intervalIntegral.integral_of_le ha, integral_rpow (Or.inl hp),
    Real.zero_rpow (by linarith), sub_zero]

private lemma lintegral_ofReal_rpow_Ioi {a p : ℝ} (ha : 0 < a) (hp : p < -1) :
    ∫⁻ t in Ioi a, ENNReal.ofReal (t ^ p) = ENNReal.ofReal (-a ^ (p + 1) / (p + 1)) := by
  have hint : IntegrableOn (fun t : ℝ ↦ t ^ p) (Ioi a) :=
    integrableOn_Ioi_rpow_of_lt hp ha
  rw [← ofReal_integral_eq_lintegral_ofReal hint
      ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ Real.rpow_nonneg (ha.trans ht).le p),
    integral_Ioi_rpow_of_lt hp ha]

section FourthPowerTail

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {c : ℝ}

private lemma measure_le_ofReal_tail {S : Set ℝ} {t b : ℝ}
    (hsub : S ⊆ {x | t ≤ |x|}) (hle : μ.real {x | t ≤ |x|} ≤ b) :
    μ S ≤ ENNReal.ofReal b :=
  calc
    μ S ≤ μ {x | t ≤ |x|} := measure_mono hsub
    _ = ENNReal.ofReal (μ.real {x | t ≤ |x|}) := (ENNReal.ofReal_toReal (measure_ne_top μ _)).symm
    _ ≤ ENNReal.ofReal b := ENNReal.ofReal_le_ofReal hle

/-- **Layer-cake upper-tail second-moment bound.** For a probability measure `μ` with
`x ^ 4 * μ.real {t | x ≤ |t|} → c > 0`, there exists `T₀ ≥ 1` such that for all `T ≥ T₀`,
`∫ x, (if T < |x| then x ^ 2 else 0) ∂μ ≤ 4 * c * T ^ (-2)`. -/
theorem integral_sq_indicator_abs_gt_le (hc : 0 < c)
    (htail : Tendsto (fun x : ℝ ↦ x ^ (4 : ℝ) * μ.real {t | x ≤ |t|}) atTop (𝓝 c)) :
    ∃ T₀ ≥ (1 : ℝ), ∀ T ≥ T₀,
      ∫ x, (if T < |x| then x ^ 2 else 0) ∂μ ≤ 4 * c * T ^ (-2 : ℝ) := by
  obtain ⟨T₀, hT₀1, hT₀⟩ := eventually_tail_abs_le hc htail
  refine ⟨T₀, hT₀1, fun T hT ↦ ?_⟩
  have hTpos : 0 < T := lt_of_lt_of_le zero_lt_one (hT₀1.trans hT)
  let g : ℝ → ℝ := fun x ↦ if T < |x| then |x| else 0
  have hg_meas : Measurable g :=
    Measurable.ite (measurableSet_lt measurable_const continuous_abs.measurable)
      continuous_abs.measurable measurable_const
  have hg_nn : ∀ x, 0 ≤ g x := fun x ↦ by dsimp only [g]; split_ifs <;> positivity
  have hfg : ∀ x, (if T < |x| then x ^ 2 else 0) = g x ^ (2 : ℝ) := fun x ↦ by
    dsimp only [g]; split_ifs <;> simp
  simp_rw [hfg]
  rw [integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ fun x ↦ Real.rpow_nonneg (hg_nn x) 2)
    (hg_meas.pow_const 2).aestronglyMeasurable]
  have hlayer : ∫⁻ x, ENNReal.ofReal (g x ^ (2 : ℝ)) ∂μ =
      ENNReal.ofReal 2 * ∫⁻ t in Ioi (0 : ℝ), μ {x | t < g x} * ENNReal.ofReal (t ^ (1 : ℝ)) := by
    simpa only [show (2 : ℝ) - 1 = 1 by norm_num] using
      lintegral_rpow_eq_lintegral_meas_lt_mul μ (ae_of_all _ hg_nn) hg_meas.aemeasurable
        (by norm_num : (0 : ℝ) < 2)
  have hIoc_le : ∫⁻ t in Ioc (0 : ℝ) T, μ {x | t < g x} * ENNReal.ofReal (t ^ (1 : ℝ)) ≤
      ENNReal.ofReal (c * T ^ (-2 : ℝ)) := by
    have hpt : ∀ t ∈ Ioc (0 : ℝ) T,
        μ {x | t < g x} * ENNReal.ofReal (t ^ (1 : ℝ)) ≤
          ENNReal.ofReal (2 * c * T ^ (-4 : ℝ)) * ENNReal.ofReal (t ^ (1 : ℝ)) := by
      intro t ht
      gcongr
      refine measure_le_ofReal_tail (fun x hx ↦ ?_) (hT₀ T hT).2
      simp only [mem_ofPred_eq, g] at hx ⊢
      split_ifs at hx with hTx
      · exact hTx.le
      · exact absurd hx (not_lt.mpr ht.1.le)
    calc
      ∫⁻ t in Ioc (0 : ℝ) T, μ {x | t < g x} * ENNReal.ofReal (t ^ (1 : ℝ))
          ≤ ∫⁻ t in Ioc (0 : ℝ) T,
              ENNReal.ofReal (2 * c * T ^ (-4 : ℝ)) * ENNReal.ofReal (t ^ (1 : ℝ)) :=
            setLIntegral_mono' measurableSet_Ioc hpt
      _ = ENNReal.ofReal (2 * c * T ^ (-4 : ℝ)) * ENNReal.ofReal (T ^ (2 : ℝ) / 2) := by
            rw [lintegral_const_mul _ (by fun_prop),
              lintegral_ofReal_rpow_Ioc_zero hTpos.le (by norm_num : (-1 : ℝ) < 1)]
            norm_num
      _ = ENNReal.ofReal (c * T ^ (-2 : ℝ)) := by
            rw [← ENNReal.ofReal_mul (by positivity)]
            congr 1
            have hpow : T ^ (-4 : ℝ) * T ^ (2 : ℝ) = T ^ (-2 : ℝ) := by
              rw [← Real.rpow_add hTpos]; norm_num
            rw [show 2 * c * T ^ (-4 : ℝ) * (T ^ (2 : ℝ) / 2) =
              c * (T ^ (-4 : ℝ) * T ^ (2 : ℝ)) by ring, hpow]
  have hIoi_le : ∫⁻ t in Ioi T, μ {x | t < g x} * ENNReal.ofReal (t ^ (1 : ℝ)) ≤
      ENNReal.ofReal (c * T ^ (-2 : ℝ)) := by
    have hpt : ∀ t ∈ Ioi T,
        μ {x | t < g x} * ENNReal.ofReal (t ^ (1 : ℝ)) ≤
          ENNReal.ofReal (2 * c) * ENNReal.ofReal (t ^ (-3 : ℝ)) := by
      intro t ht
      have htpos : 0 < t := hTpos.trans ht
      calc
        μ {x | t < g x} * ENNReal.ofReal (t ^ (1 : ℝ))
            ≤ ENNReal.ofReal (2 * c * t ^ (-4 : ℝ)) * ENNReal.ofReal (t ^ (1 : ℝ)) := by
              gcongr
              refine measure_le_ofReal_tail (fun x hx ↦ ?_) (hT₀ t (hT.trans ht.le)).2
              simp only [mem_ofPred_eq, g] at hx ⊢
              split_ifs at hx with hTx
              · exact hx.le
              · exact absurd hx (not_lt.mpr htpos.le)
        _ = ENNReal.ofReal (2 * c) * ENNReal.ofReal (t ^ (-3 : ℝ)) := by
              rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
              congr 1; rw [mul_assoc, ← Real.rpow_add htpos]; norm_num
    calc
      ∫⁻ t in Ioi T, μ {x | t < g x} * ENNReal.ofReal (t ^ (1 : ℝ))
          ≤ ∫⁻ t in Ioi T, ENNReal.ofReal (2 * c) * ENNReal.ofReal (t ^ (-3 : ℝ)) :=
            setLIntegral_mono' measurableSet_Ioi hpt
      _ = ENNReal.ofReal (2 * c) * ENNReal.ofReal (T ^ (-2 : ℝ) / 2) := by
            rw [lintegral_const_mul _ (by fun_prop),
              lintegral_ofReal_rpow_Ioi hTpos (by norm_num : (-3 : ℝ) < -1)]
            congr 2; norm_num
      _ = ENNReal.ofReal (c * T ^ (-2 : ℝ)) := by
            rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
  have hlin_le : ∫⁻ x, ENNReal.ofReal (g x ^ (2 : ℝ)) ∂μ ≤
      ENNReal.ofReal (4 * c * T ^ (-2 : ℝ)) := by
    rw [hlayer, (Ioc_union_Ioi_eq_Ioi hTpos.le).symm,
      lintegral_union measurableSet_Ioi Ioc_disjoint_Ioi_same]
    calc
      ENNReal.ofReal 2 *
          ((∫⁻ t in Ioc 0 T, μ {x | t < g x} * ENNReal.ofReal (t ^ (1 : ℝ))) +
           (∫⁻ t in Ioi T, μ {x | t < g x} * ENNReal.ofReal (t ^ (1 : ℝ))))
          ≤ ENNReal.ofReal 2 *
              (ENNReal.ofReal (c * T ^ (-2 : ℝ)) + ENNReal.ofReal (c * T ^ (-2 : ℝ))) := by gcongr
      _ = ENNReal.ofReal (4 * c * T ^ (-2 : ℝ)) := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity),
              ← ENNReal.ofReal_mul (by norm_num)]; congr 1; ring
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hlin_le).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

/-- **Layer-cake truncated fourth-moment bound.** For a probability measure `μ` with
`x ^ 4 * μ.real {t | x ≤ |t|} → c > 0`, there exists `C > 0` such that for all `R ≥ 2`,
`∫ x, (if |x| ≤ R then x ^ 4 else 0) ∂μ ≤ C * Real.log R`. -/
theorem integral_pow_four_indicator_abs_le_le (hc : 0 < c)
    (htail : Tendsto (fun x : ℝ ↦ x ^ (4 : ℝ) * μ.real {t | x ≤ |t|}) atTop (𝓝 c)) :
    ∃ C > (0 : ℝ), ∀ R ≥ (2 : ℝ),
      ∫ x, (if |x| ≤ R then x ^ 4 else 0) ∂μ ≤ C * Real.log R := by
  obtain ⟨T₀, hT₀1, hT₀⟩ := eventually_tail_abs_le hc htail
  have hT₀pos : 0 < T₀ := lt_of_lt_of_le zero_lt_one hT₀1
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨T₀ ^ (4 : ℝ) / Real.log 2 + 8 * c, by positivity, fun R hR ↦ ?_⟩
  have hRpos : 0 < R := by linarith
  have hR1 : (1 : ℝ) ≤ R := by linarith
  let g : ℝ → ℝ := fun x ↦ if |x| ≤ R then |x| else 0
  have hg_meas : Measurable g :=
    Measurable.ite (measurableSet_le continuous_abs.measurable measurable_const)
      continuous_abs.measurable measurable_const
  have hg_nn : ∀ x, 0 ≤ g x := fun x ↦ by dsimp only [g]; split_ifs <;> positivity
  have hfg : ∀ x, (if |x| ≤ R then x ^ 4 else 0) = g x ^ (4 : ℝ) := fun x ↦ by
    dsimp only [g]
    split_ifs with h
    · have heven : (4 : ℕ) = 2 * 2 := rfl
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, heven, pow_mul, pow_mul,
        sq_abs]
    · simp
  simp_rw [hfg]
  rw [integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ fun x ↦ Real.rpow_nonneg (hg_nn x) 4)
    (hg_meas.pow_const 4).aestronglyMeasurable]
  have hlayer : ∫⁻ x, ENNReal.ofReal (g x ^ (4 : ℝ)) ∂μ =
      ENNReal.ofReal 4 * ∫⁻ t in Ioi (0 : ℝ), μ {x | t < g x} * ENNReal.ofReal (t ^ (3 : ℝ)) := by
    simpa only [show (4 : ℝ) - 1 = 3 by norm_num] using
      lintegral_rpow_eq_lintegral_meas_lt_mul μ (ae_of_all _ hg_nn) hg_meas.aemeasurable
        (by norm_num : (0 : ℝ) < 4)
  have hcut : ∫⁻ t in Ioi (0 : ℝ), μ {x | t < g x} * ENNReal.ofReal (t ^ (3 : ℝ)) =
      ∫⁻ t in Ioc (0 : ℝ) R, μ {x | t < g x} * ENNReal.ofReal (t ^ (3 : ℝ)) := by
    rw [← Ioc_union_Ioi_eq_Ioi hRpos.le, lintegral_union measurableSet_Ioi Ioc_disjoint_Ioi_same]
    have htail0 : ∫⁻ t in Ioi R, μ {x | t < g x} * ENNReal.ofReal (t ^ (3 : ℝ)) = 0 := by
      refine setLIntegral_eq_zero measurableSet_Ioi fun t ht ↦ ?_
      have hempty : {x | t < g x} = ∅ := by
        ext x; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt, g]
        split_ifs with hx
        · exact hx.trans ht.le
        · exact hRpos.le.trans ht.le
      simp [hempty]
    rw [htail0, add_zero]
  have hsub_union : Ioc (0 : ℝ) R ⊆ Ioc 0 T₀ ∪ Ioc T₀ R := fun t ht ↦ by
    rcases le_or_gt t T₀ with hle | hgt
    · exact Or.inl ⟨ht.1, hle⟩
    · exact Or.inr ⟨hgt, ht.2⟩
  have hpart1 : ∫⁻ t in Ioc (0 : ℝ) T₀, μ {x | t < g x} * ENNReal.ofReal (t ^ (3 : ℝ)) ≤
      ENNReal.ofReal (T₀ ^ (4 : ℝ) / 4) := by
    calc
      ∫⁻ t in Ioc (0 : ℝ) T₀, μ {x | t < g x} * ENNReal.ofReal (t ^ (3 : ℝ))
          ≤ ∫⁻ t in Ioc (0 : ℝ) T₀, ENNReal.ofReal (t ^ (3 : ℝ)) :=
            setLIntegral_mono' measurableSet_Ioc fun t _ ↦ by
              calc
                μ {x | t < g x} * ENNReal.ofReal (t ^ (3 : ℝ))
                    ≤ 1 * ENNReal.ofReal (t ^ (3 : ℝ)) := by gcongr; exact prob_le_one
                _ = ENNReal.ofReal (t ^ (3 : ℝ)) := one_mul _
      _ = ENNReal.ofReal (T₀ ^ (4 : ℝ) / 4) := by
            rw [lintegral_ofReal_rpow_Ioc_zero hT₀pos.le (by norm_num : (-1 : ℝ) < 3)]; norm_num
  have hpart2 : ∫⁻ t in Ioc T₀ R, μ {x | t < g x} * ENNReal.ofReal (t ^ (3 : ℝ)) ≤
      ENNReal.ofReal (2 * c * Real.log R) := by
    have hpt : ∀ t ∈ Ioc T₀ R,
        μ {x | t < g x} * ENNReal.ofReal (t ^ (3 : ℝ)) ≤
          ENNReal.ofReal (2 * c) * ENNReal.ofReal t⁻¹ := by
      intro t ht
      have htpos : 0 < t := hT₀pos.trans ht.1
      calc
        μ {x | t < g x} * ENNReal.ofReal (t ^ (3 : ℝ))
            ≤ ENNReal.ofReal (2 * c * t ^ (-4 : ℝ)) * ENNReal.ofReal (t ^ (3 : ℝ)) := by
              gcongr
              refine measure_le_ofReal_tail (fun x hx ↦ ?_) (hT₀ t ht.1.le).2
              simp only [mem_ofPred_eq, g] at hx ⊢
              split_ifs at hx with hRx
              · exact hx.le
              · exact absurd hx (not_lt.mpr htpos.le)
        _ = ENNReal.ofReal (2 * c) * ENNReal.ofReal t⁻¹ := by
              rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
              congr 1
              rw [mul_assoc, ← Real.rpow_add htpos, show (-4 : ℝ) + 3 = -1 by norm_num,
                Real.rpow_neg_one]
    have hlog_int : ∫⁻ t in Ioc (1 : ℝ) R, ENNReal.ofReal t⁻¹ = ENNReal.ofReal (Real.log R) := by
      have hint : IntegrableOn (fun t : ℝ ↦ t⁻¹) (Ioc 1 R) :=
        (intervalIntegral.intervalIntegrable_inv (fun t ht ↦ by
          rw [Set.uIcc_of_le hR1] at ht
          exact ne_of_gt (lt_of_lt_of_le zero_lt_one ht.1)) continuousOn_id).1
      rw [← ofReal_integral_eq_lintegral_ofReal hint
          ((ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ inv_nonneg.mpr (by linarith [ht.1])),
        ← intervalIntegral.integral_of_le hR1, integral_inv_of_pos zero_lt_one hRpos, div_one]
    calc
      ∫⁻ t in Ioc T₀ R, μ {x | t < g x} * ENNReal.ofReal (t ^ (3 : ℝ))
          ≤ ∫⁻ t in Ioc T₀ R, ENNReal.ofReal (2 * c) * ENNReal.ofReal t⁻¹ :=
            setLIntegral_mono' measurableSet_Ioc hpt
      _ ≤ ∫⁻ t in Ioc (1 : ℝ) R, ENNReal.ofReal (2 * c) * ENNReal.ofReal t⁻¹ :=
            lintegral_mono_set (Ioc_subset_Ioc_left hT₀1)
      _ = ENNReal.ofReal (2 * c * Real.log R) := by
            rw [lintegral_const_mul _ (by fun_prop), hlog_int, ← ENNReal.ofReal_mul (by positivity)]
  have hlin_le : ∫⁻ x, ENNReal.ofReal (g x ^ (4 : ℝ)) ∂μ ≤
      ENNReal.ofReal (T₀ ^ (4 : ℝ) + 8 * c * Real.log R) := by
    rw [hlayer, hcut]
    calc
      ENNReal.ofReal 4 * ∫⁻ t in Ioc (0 : ℝ) R, μ {x | t < g x} * ENNReal.ofReal (t ^ (3 : ℝ))
          ≤ ENNReal.ofReal 4 *
              ((∫⁻ t in Ioc (0 : ℝ) T₀, μ {x | t < g x} * ENNReal.ofReal (t ^ (3 : ℝ))) +
               (∫⁻ t in Ioc T₀ R, μ {x | t < g x} * ENNReal.ofReal (t ^ (3 : ℝ)))) := by
            gcongr; exact (lintegral_mono_set hsub_union).trans (lintegral_union_le _ _ _)
      _ ≤ ENNReal.ofReal 4 *
            (ENNReal.ofReal (T₀ ^ (4 : ℝ) / 4) + ENNReal.ofReal (2 * c * Real.log R)) := by gcongr
      _ = ENNReal.ofReal (T₀ ^ (4 : ℝ) + 8 * c * Real.log R) := by
            have hlogR_nn : 0 ≤ Real.log R := Real.log_nonneg hR1
            rw [← ENNReal.ofReal_add (by positivity) (by positivity),
              ← ENNReal.ofReal_mul (by norm_num)]; congr 1; ring
  have hT₀_le : T₀ ^ (4 : ℝ) ≤ (T₀ ^ (4 : ℝ) / Real.log 2) * Real.log R := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (by norm_num) hR) (by positivity)
  have hreal_le := (ENNReal.toReal_mono ENNReal.ofReal_ne_top hlin_le).trans_eq
    (ENNReal.toReal_ofReal (add_nonneg (by positivity)
      (mul_nonneg (by positivity) (Real.log_nonneg hR1))))
  linarith

/-- **Truncated higher even-moment bound.** For a probability measure `μ` with
`x ^ 4 * μ.real {t | x ≤ |t|} → c > 0`, there exists `C > 0` such that for all `R ≥ 2` and all
`q ≥ 2`, `∫ x, (if |x| ≤ R then x ^ (2 * q) else 0) ∂μ ≤ C * Real.log R * R ^ (2 * q - 4)`. -/
theorem integral_pow_even_indicator_abs_le_le (hc : 0 < c)
    (htail : Tendsto (fun x : ℝ ↦ x ^ (4 : ℝ) * μ.real {t | x ≤ |t|}) atTop (𝓝 c)) :
    ∃ C > (0 : ℝ), ∀ R ≥ (2 : ℝ), ∀ q : ℕ, 2 ≤ q →
      ∫ x, (if |x| ≤ R then x ^ (2 * q) else 0) ∂μ ≤ C * Real.log R * R ^ (2 * q - 4) := by
  obtain ⟨C, hC, h4⟩ := integral_pow_four_indicator_abs_le_le hc htail
  refine ⟨C, hC, fun R hR q hq ↦ ?_⟩
  have hRnn : 0 ≤ R := by linarith
  have hpt : ∀ x : ℝ,
      (if |x| ≤ R then x ^ (2 * q) else 0) ≤
        R ^ (2 * q - 4) * (if |x| ≤ R then x ^ 4 else 0) := by
    intro x
    split_ifs with hx
    · have hexp : 2 * q = 4 + (2 * q - 4) := by omega
      have hpow_even : x ^ (2 * q) = |x| ^ (2 * q) := by rw [pow_mul, pow_mul, sq_abs]
      have hpow4 : x ^ 4 = |x| ^ 4 := by
        have h4eq : (4 : ℕ) = 2 * 2 := rfl
        rw [h4eq, pow_mul, pow_mul, sq_abs]
      rw [hpow_even, hpow4]
      conv_lhs => rw [hexp, pow_add]
      rw [mul_comm (R ^ (2 * q - 4))]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg x) hx _)
        (pow_nonneg (abs_nonneg x) 4)
    · simp
  have hint_pow : ∀ k : ℕ, Integrable (fun x : ℝ ↦ if |x| ≤ R then x ^ k else 0) μ := fun k ↦ by
    refine Integrable.of_bound
      ((Measurable.ite (measurableSet_le continuous_abs.measurable measurable_const)
        (measurable_id.pow_const k) measurable_const).aestronglyMeasurable)
      (R ^ k) (ae_of_all _ fun x ↦ ?_)
    split_ifs with hx
    · rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg x) hx _
    · rw [norm_zero]
      exact pow_nonneg hRnn _
  calc
    ∫ x, (if |x| ≤ R then x ^ (2 * q) else 0) ∂μ
        ≤ ∫ x, R ^ (2 * q - 4) * (if |x| ≤ R then x ^ 4 else 0) ∂μ :=
          integral_mono (hint_pow (2 * q)) ((hint_pow 4).const_mul _) hpt
    _ = R ^ (2 * q - 4) * ∫ x, (if |x| ≤ R then x ^ 4 else 0) ∂μ :=
          integral_const_mul _ _
    _ ≤ R ^ (2 * q - 4) * (C * Real.log R) :=
          mul_le_mul_of_nonneg_left (h4 R hR) (pow_nonneg hRnn _)
    _ = C * Real.log R * R ^ (2 * q - 4) := by ring

end FourthPowerTail

/-! ### Non-vacuity and sharpness witnesses -/

/-- Non-vacuity witness: there exist positive parameters `(α, s)` (for instance `α = 4, s = 1`)
for which `frechetScaleMeasure α s` is a probability measure. -/
theorem exists_isProbabilityMeasure_frechetScaleMeasure :
    ∃ α s : ℝ, IsProbabilityMeasure (frechetScaleMeasure α s) :=
  ⟨4, 1, isProbabilityMeasure_frechetScaleMeasure (by norm_num) zero_lt_one⟩

/-- Sharpness witness: neither shape `α = 0` nor scale `s = 0` yields a probability measure. -/
theorem not_isProbabilityMeasure_frechetScaleMeasure_zero :
    ¬ IsProbabilityMeasure (frechetScaleMeasure 0 1) ∧
      ¬ IsProbabilityMeasure (frechetScaleMeasure 1 0) := by
  simp

end ProbabilityTheory
