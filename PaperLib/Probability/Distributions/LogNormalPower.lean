/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.Probability.Distributions.Kumaraswamy.Basic
public import TauCeti.Probability.Distributions.LogNormal.Basic
public import TauCeti.Probability.Distributions.Uniform.Basic

import PaperLib.Probability.Distributions.MonotonePushforward
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Products of Independent Log-Normal and Bounded Power-Law Distributions

This module develops under standard Lean axioms the scaled bounded power-law distribution on
`(0, u₀)` and the product distribution of independent log-normal and bounded power-law random
variables on `(0, ∞)`, including exact densities, Tonelli product-measure identification,
closed-form cumulative distribution functions, unit-mean specializations, scaled quadratic
pushforwards, and concrete non-vacuity and parameter-sharpness witnesses:

1. **Scaled bounded power-law distribution**: `boundedPowerPDFReal`, `boundedPowerPDF`, and
   `boundedPowerMeasure` on `(0, u₀)` for shape `a > 0` and upper bound `u₀ > 0` (totalized to
   `0` outside `(0, ∞)²`), identified with `(kumaraswamyMeasure a 1).map (fun t ↦ u₀ * t)`,
   yielding probability normalization, null singletons, density integration transfer, and the
   exact piecewise closed-form CDF `(x / u₀) ^ a` on `(0, u₀)`.
2. **Tail exponential--Gaussian integral and multiplicative product law**: exact evaluation of
   `∫ t in Ioi x, t ^ (-a) * logNormalPDFReal m v t` in terms of `TauCeti.Real.erfc`, and the
   Tonelli product-measure identity
   `((logNormalMeasure m v).prod (boundedPowerMeasure a u₀)).map (fun p ↦ p.1 * p.2) =`
   `logNormalPowerMeasure m v a u₀` for `v ≠ 0`, `a > 0`, and `u₀ > 0`.
3. **Closed-form CDF and unit-mean specialization**: exact closed-form CDF of
   `logNormalPowerMeasure m v a c` on `(0, ∞)` combining `TauCeti.Real.erfc` and the standard
   Gaussian CDF `cdf (gaussianReal 0 1)`, plus its normalized specialization at `m = -(v / 2)`
   where `∫ t, t ∂logNormalMeasure (-(v / 2)) v = 1`.
4. **Scaled quadratic pushforward**: exact density and closed-form CDF of `(logNormalPowerMeasure`
   `m v a c).map (fun z ↦ γ₀ * z ^ 2)` for `γ₀ > 0`, together with active non-vacuity and
   parameter-sharpness witnesses.

## Main declarations

* `ProbabilityTheory.boundedPowerPDFReal`, `ProbabilityTheory.boundedPowerPDF`,
  `ProbabilityTheory.boundedPowerMeasure`: density and law of the scaled bounded power-law
  distribution on `(0, u₀)`.
* `ProbabilityTheory.boundedPowerMeasure_eq_map_kumaraswamyMeasure`,
  `ProbabilityTheory.isProbabilityMeasure_boundedPowerMeasure`,
  `ProbabilityTheory.isProbabilityMeasure_boundedPowerMeasure_iff`,
  `ProbabilityTheory.ae_mem_Ioo_boundedPowerMeasure`,
  `ProbabilityTheory.nullSingletonClass_boundedPowerMeasure`,
  `ProbabilityTheory.integrable_boundedPowerMeasure_iff`,
  `ProbabilityTheory.integral_boundedPowerMeasure_eq`,
  `ProbabilityTheory.cdf_boundedPowerMeasure_eq`: Kumaraswamy scaling bridge, normalization,
  atomlessness, integration transfer, and closed-form CDF.
* `ProbabilityTheory.logNormalPowerPDFReal`, `ProbabilityTheory.logNormalPowerPDF`,
  `ProbabilityTheory.logNormalPowerMeasure`: density and law of the product of independent
  log-normal and bounded power-law random variables.
* `ProbabilityTheory.integral_Ioi_rpow_neg_mul_logNormalPDFReal`,
  `ProbabilityTheory.map_prod_logNormalPowerMeasure`,
  `ProbabilityTheory.IndepFun.hasLaw_mul_logNormalPowerMeasure`: tail exponential--Gaussian
  integral identity and Tonelli product-measure identification.
* `ProbabilityTheory.isProbabilityMeasure_logNormalPowerMeasure`,
  `ProbabilityTheory.isProbabilityMeasure_logNormalPowerMeasure_iff`,
  `ProbabilityTheory.ae_pos_logNormalPowerMeasure`,
  `ProbabilityTheory.nullSingletonClass_logNormalPowerMeasure`,
  `ProbabilityTheory.hasPDF_logNormalPowerMeasure`,
  `ProbabilityTheory.pdf_logNormalPowerMeasure`,
  `ProbabilityTheory.cdf_logNormalPowerMeasure_eq`,
  `ProbabilityTheory.cdf_logNormalPowerMeasure_neg_half_var`,
  `ProbabilityTheory.integral_id_logNormalMeasure_neg_half_var`: normalization, atomlessness,
  Lebesgue density interface, closed-form CDF, and unit-mean specialization.
* `ProbabilityTheory.map_const_mul_sq_logNormalPowerMeasure`,
  `ProbabilityTheory.map_const_mul_sq_logNormalPowerMeasure_eq_withDensity`,
  `ProbabilityTheory.cdf_map_const_mul_sq_logNormalPowerMeasure`,
  `ProbabilityTheory.cdf_map_const_mul_sq_logNormalPowerMeasure_neg_half_var`: scaled quadratic
  pushforward density and CDF.
* `ProbabilityTheory.boundedPowerMeasure_one_eq_uniformMeasure`,
  `ProbabilityTheory.witness_boundedPowerMeasure_two_three`,
  `ProbabilityTheory.not_isProbabilityMeasure_boundedPowerMeasure_zero_shape`,
  `ProbabilityTheory.not_isProbabilityMeasure_boundedPowerMeasure_zero_scale`,
  `ProbabilityTheory.witness_logNormalPowerMeasure_active`,
  `ProbabilityTheory.not_isProbabilityMeasure_logNormalPowerMeasure_zero_var`,
  `ProbabilityTheory.map_prod_logNormalMeasure_zero_var_ne_logNormalPowerMeasure`: non-vacuity and
  sharpness witnesses.

## References

* Pouya Agheli, Hamzeh Beyranvand, Mohammad Javad Emadi, *UAV-Assisted Underwater Sensor
  Networks using RF and Optical Wireless Links*, arXiv:2104.13236 (2021) (source licensed under
  CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### Part A: Scaled Bounded Power-Law Distribution -/

section BoundedPower

/-- Real-valued density of the scaled bounded power-law distribution with shape `a` on `(0, u₀)`,
equal to `(a / u₀ ^ a) * x ^ (a - 1)` on `(0, u₀)` when `0 < a` and `0 < u₀`, and `0`
otherwise. -/
def boundedPowerPDFReal (a u₀ x : ℝ) : ℝ :=
  if 0 < a ∧ 0 < u₀ ∧ 0 < x ∧ x < u₀ then (a / u₀ ^ a) * x ^ (a - 1) else 0

/-- Extended-nonnegative density of the scaled bounded power-law distribution. -/
def boundedPowerPDF (a u₀ x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (boundedPowerPDFReal a u₀ x)

/-- Scaled bounded power-law measure on `ℝ` with shape `a` and upper bound `u₀`, defined as
Lebesgue measure weighted by `boundedPowerPDF a u₀`. -/
def boundedPowerMeasure (a u₀ : ℝ) : Measure ℝ :=
  volume.withDensity (boundedPowerPDF a u₀)

/-- Definitional unfolding of `boundedPowerPDFReal`. -/
theorem boundedPowerPDFReal_def (a u₀ x : ℝ) :
    boundedPowerPDFReal a u₀ x =
      if 0 < a ∧ 0 < u₀ ∧ 0 < x ∧ x < u₀ then (a / u₀ ^ a) * x ^ (a - 1) else 0 := rfl

/-- The `ℝ≥0∞`-valued bounded power-law density is `ENNReal.ofReal` of `boundedPowerPDFReal`. -/
theorem boundedPowerPDF_eq_ofReal (a u₀ x : ℝ) :
    boundedPowerPDF a u₀ x = ENNReal.ofReal (boundedPowerPDFReal a u₀ x) := rfl

/-- Definitional unfolding of `boundedPowerMeasure`. -/
theorem boundedPowerMeasure_def (a u₀ : ℝ) :
    boundedPowerMeasure a u₀ = volume.withDensity (boundedPowerPDF a u₀) := rfl

/-- Inside `(0, u₀)` at positive parameters, `boundedPowerPDFReal` takes its explicit power
formula. -/
@[simp]
theorem boundedPowerPDFReal_of_mem_Ioo {a u₀ x : ℝ} (ha : 0 < a) (hu : 0 < u₀)
    (hx : x ∈ Ioo 0 u₀) :
    boundedPowerPDFReal a u₀ x = (a / u₀ ^ a) * x ^ (a - 1) := by
  rw [boundedPowerPDFReal_def, ite_eq_left ⟨ha, hu, hx.1, hx.2⟩]

/-- Outside `(0, u₀)`, `boundedPowerPDFReal` vanishes. -/
@[simp]
theorem boundedPowerPDFReal_of_notMem_Ioo {a u₀ x : ℝ} (hx : x ∉ Ioo 0 u₀) :
    boundedPowerPDFReal a u₀ x = 0 :=
  ite_eq_right fun h ↦ hx ⟨h.2.2.1, h.2.2.2⟩

/-- Outside the positive parameter quadrant `(0, ∞)²`, `boundedPowerPDFReal` vanishes. -/
@[simp]
theorem boundedPowerPDFReal_of_not_pos {a u₀ : ℝ} (h : ¬ (0 < a ∧ 0 < u₀)) (x : ℝ) :
    boundedPowerPDFReal a u₀ x = 0 :=
  ite_eq_right fun hx ↦ h ⟨hx.1, hx.2.1⟩

/-- The real-valued bounded power-law density is strictly positive on `(0, u₀)` at positive
parameters. -/
theorem boundedPowerPDFReal_pos {a u₀ x : ℝ} (ha : 0 < a) (hu : 0 < u₀) (hx : x ∈ Ioo 0 u₀) :
    0 < boundedPowerPDFReal a u₀ x := by
  rw [boundedPowerPDFReal_of_mem_Ioo ha hu hx]
  exact mul_pos (div_pos ha (Real.rpow_pos_of_pos hu a)) (Real.rpow_pos_of_pos hx.1 _)

/-- The real-valued bounded power-law density is everywhere nonnegative. -/
theorem boundedPowerPDFReal_nonneg (a u₀ x : ℝ) : 0 ≤ boundedPowerPDFReal a u₀ x := by
  by_cases h : 0 < a ∧ 0 < u₀ ∧ 0 < x ∧ x < u₀
  · exact (boundedPowerPDFReal_pos h.1 h.2.1 ⟨h.2.2.1, h.2.2.2⟩).le
  · rw [boundedPowerPDFReal_def, ite_eq_right h]

/-- Converting `boundedPowerPDF` back to `ℝ` recovers `boundedPowerPDFReal`. -/
@[simp]
theorem toReal_boundedPowerPDF (a u₀ x : ℝ) :
    (boundedPowerPDF a u₀ x).toReal = boundedPowerPDFReal a u₀ x :=
  ENNReal.toReal_ofReal (boundedPowerPDFReal_nonneg a u₀ x)

/-- Inside `(0, u₀)` at positive parameters, `boundedPowerPDF` takes its explicit `ENNReal.ofReal`
formula. -/
@[simp]
theorem boundedPowerPDF_of_mem_Ioo {a u₀ x : ℝ} (ha : 0 < a) (hu : 0 < u₀)
    (hx : x ∈ Ioo 0 u₀) :
    boundedPowerPDF a u₀ x = ENNReal.ofReal ((a / u₀ ^ a) * x ^ (a - 1)) := by
  rw [boundedPowerPDF_eq_ofReal, boundedPowerPDFReal_of_mem_Ioo ha hu hx]

/-- Outside `(0, u₀)`, `boundedPowerPDF` vanishes. -/
@[simp]
theorem boundedPowerPDF_of_notMem_Ioo {a u₀ x : ℝ} (hx : x ∉ Ioo 0 u₀) :
    boundedPowerPDF a u₀ x = 0 := by
  rw [boundedPowerPDF_eq_ofReal, boundedPowerPDFReal_of_notMem_Ioo hx, ENNReal.ofReal_zero]

/-- Outside the positive parameter quadrant `(0, ∞)²`, `boundedPowerPDF` vanishes. -/
@[simp]
theorem boundedPowerPDF_of_not_pos {a u₀ : ℝ} (h : ¬ (0 < a ∧ 0 < u₀)) (x : ℝ) :
    boundedPowerPDF a u₀ x = 0 := by
  rw [boundedPowerPDF_eq_ofReal, boundedPowerPDFReal_of_not_pos h, ENNReal.ofReal_zero]

/-- The real-valued bounded power-law density is Borel measurable in its sample point. -/
@[fun_prop]
theorem measurable_boundedPowerPDFReal (a u₀ : ℝ) : Measurable (boundedPowerPDFReal a u₀) := by
  have hfun : boundedPowerPDFReal a u₀ = fun x ↦
      if 0 < a ∧ 0 < u₀ ∧ 0 < x ∧ x < u₀ then (a / u₀ ^ a) * x ^ (a - 1) else 0 :=
    funext (boundedPowerPDFReal_def a u₀)
  rw [hfun]
  exact Measurable.ite (by measurability) (by fun_prop) measurable_const

/-- The `ℝ≥0∞`-valued bounded power-law density is Borel measurable in its sample point. -/
@[fun_prop]
theorem measurable_boundedPowerPDF (a u₀ : ℝ) : Measurable (boundedPowerPDF a u₀) :=
  (measurable_boundedPowerPDFReal a u₀).ennreal_ofReal

/-- Outside the positive parameter quadrant `(0, ∞)²`, `boundedPowerMeasure` is the zero
measure. -/
@[simp]
theorem boundedPowerMeasure_of_not_pos {a u₀ : ℝ} (h : ¬ (0 < a ∧ 0 < u₀)) :
    boundedPowerMeasure a u₀ = 0 := by
  have hpdf : boundedPowerPDF a u₀ = 0 := funext (boundedPowerPDF_of_not_pos h)
  rw [boundedPowerMeasure_def, hpdf, withDensity_zero]

/-- For `0 < a` and `0 < u₀`, `boundedPowerMeasure a u₀` is the pushforward of
`TauCeti.Probability.kumaraswamyMeasure a 1` under scaling by `u₀`. -/
theorem boundedPowerMeasure_eq_map_kumaraswamyMeasure {a u₀ : ℝ} (ha : 0 < a) (hu : 0 < u₀) :
    boundedPowerMeasure a u₀ =
      (TauCeti.Probability.kumaraswamyMeasure a 1).map (fun t ↦ u₀ * t) := by
  have hf_neg : ∀ t < 0, TauCeti.Probability.kumaraswamyPDFReal a 1 t = 0 := fun t ht ↦
    TauCeti.Probability.kumaraswamyPDFReal_of_notMem_Ioo (fun h ↦ ht.not_ge h.1.le) a 1
  have hg_inv : ∀ t > 0, 0 < u₀ * t ∧ (u₀ * t) / u₀ = t :=
    fun t ht ↦ ⟨mul_pos hu ht, mul_div_cancel_left₀ t hu.ne'⟩
  have hh_inv : ∀ y > 0, 0 < y / u₀ ∧ u₀ * (y / u₀) = y :=
    fun y hy ↦ ⟨div_pos hy hu, mul_div_cancel₀ y hu.ne'⟩
  have hh_deriv : ∀ y > 0, HasDerivAt (fun s : ℝ ↦ s / u₀) (1 / u₀) y := fun y _ ↦ by
    simpa only [one_div] using (hasDerivAt_id' y).div_const u₀
  have hmap := map_withDensity_eq_withDensity_of_hasDerivAt_nonneg_Ioi (f :=
      TauCeti.Probability.kumaraswamyPDFReal a 1) (g := fun t ↦ u₀ * t)
    (h := fun y ↦ y / u₀) (h' := fun _ ↦ 1 / u₀)
    (by fun_prop) hg_inv hh_inv hh_deriv (fun _ _ ↦ by positivity) hf_neg
  have hkum : TauCeti.Probability.kumaraswamyMeasure a 1 =
      volume.withDensity
        (fun t ↦ ENNReal.ofReal (TauCeti.Probability.kumaraswamyPDFReal a 1 t)) := by
    rw [TauCeti.Probability.kumaraswamyMeasure_eq_withDensity,
      funext (TauCeti.Probability.kumaraswamyPDF_eq_ofReal a 1)]
  rw [hkum, hmap, boundedPowerMeasure_def]
  congr 1; funext y
  rw [boundedPowerPDF_eq_ofReal]
  congr 1
  by_cases hy : 0 < y
  · rw [ite_eq_left hy]
    by_cases hyu : y < u₀
    · have hmem : y / u₀ ∈ Ioo 0 1 := ⟨div_pos hy hu, (div_lt_one hu).mpr hyu⟩
      rw [TauCeti.Probability.kumaraswamyPDFReal_of_mem_Ioo ha one_pos hmem,
        boundedPowerPDFReal_of_mem_Ioo ha hu ⟨hy, hyu⟩]
      simp only [mul_one, sub_self, Real.rpow_zero]
      rw [Real.div_rpow hy.le hu.le (a - 1), Real.rpow_sub_one hu.ne' a]
      field_simp [hu.ne']
    · have hnmem : y / u₀ ∉ Ioo 0 1 := fun h ↦ hyu ((div_lt_one hu).mp h.2)
      rw [TauCeti.Probability.kumaraswamyPDFReal_of_notMem_Ioo hnmem, zero_mul,
        boundedPowerPDFReal_of_notMem_Ioo (fun h ↦ hyu h.2)]
  · rw [ite_eq_right hy, boundedPowerPDFReal_of_notMem_Ioo (fun h ↦ hy h.1)]

/-- For positive `a` and `u₀`, `boundedPowerMeasure a u₀` is a probability measure. -/
theorem isProbabilityMeasure_boundedPowerMeasure {a u₀ : ℝ} (ha : 0 < a) (hu : 0 < u₀) :
    IsProbabilityMeasure (boundedPowerMeasure a u₀) := by
  have _ := TauCeti.Probability.isProbabilityMeasure_kumaraswamyMeasure ha one_pos
  rw [boundedPowerMeasure_eq_map_kumaraswamyMeasure ha hu]
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance

/-- `boundedPowerMeasure a u₀` is a probability measure if and only if `0 < a` and `0 < u₀`. -/
@[simp]
theorem isProbabilityMeasure_boundedPowerMeasure_iff (a u₀ : ℝ) :
    IsProbabilityMeasure (boundedPowerMeasure a u₀) ↔ 0 < a ∧ 0 < u₀ := by
  refine ⟨fun h ↦ ?_, fun h ↦ isProbabilityMeasure_boundedPowerMeasure h.1 h.2⟩
  by_contra hab
  rw [boundedPowerMeasure_of_not_pos hab] at h
  exact not_isProbabilityMeasure_zero h

/-- `boundedPowerMeasure a u₀` is concentrated almost everywhere on `(0, u₀)`. -/
theorem ae_mem_Ioo_boundedPowerMeasure (a u₀ : ℝ) :
    ∀ᵐ x ∂boundedPowerMeasure a u₀, x ∈ Ioo 0 u₀ := by
  by_cases h : 0 < a ∧ 0 < u₀
  · rw [boundedPowerMeasure_eq_map_kumaraswamyMeasure h.1 h.2]
    refine (ae_map_iff (by fun_prop) measurableSet_Ioo).mpr ?_
    filter_upwards [TauCeti.Probability.ae_mem_Ioo_kumaraswamyMeasure a 1] with t ht
    exact ⟨mul_pos h.2 ht.1, mul_lt_of_lt_one_right h.2 ht.2⟩
  · rw [boundedPowerMeasure_of_not_pos h]
    simp

/-- Every `boundedPowerMeasure a u₀` is concentrated almost everywhere on `(0, ∞)`. -/
theorem ae_pos_boundedPowerMeasure (a u₀ : ℝ) :
    ∀ᵐ x ∂boundedPowerMeasure a u₀, 0 < x :=
  (ae_mem_Ioo_boundedPowerMeasure a u₀).mono fun _ hx ↦ hx.1

/-- Every `boundedPowerMeasure a u₀` has null singletons (is atomless). -/
instance nullSingletonClass_boundedPowerMeasure (a u₀ : ℝ) :
    NullSingletonClass (boundedPowerMeasure a u₀) := by
  rw [boundedPowerMeasure_def]
  infer_instance

/-- Every `boundedPowerMeasure a u₀` is sigma-finite. -/
instance sigmaFinite_boundedPowerMeasure (a u₀ : ℝ) :
    SigmaFinite (boundedPowerMeasure a u₀) := by
  rw [boundedPowerMeasure_def]
  exact SigmaFinite.withDensity_of_ne_top' fun x ↦ by
    rw [boundedPowerPDF_eq_ofReal]
    exact ENNReal.ofReal_ne_top

section BoundedPowerTransfer

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Integrability transfer for `boundedPowerMeasure a u₀`. -/
theorem integrable_boundedPowerMeasure_iff (a u₀ : ℝ) {g : ℝ → E} :
    Integrable g (boundedPowerMeasure a u₀) ↔
      Integrable (fun x ↦ boundedPowerPDFReal a u₀ x • g x) := by
  rw [boundedPowerMeasure_def, funext (boundedPowerPDF_eq_ofReal a u₀)]
  exact TauCeti.MeasureTheory.integrable_withDensity_ofReal_iff
    (measurable_boundedPowerPDFReal a u₀).aemeasurable
    (ae_of_all _ (boundedPowerPDFReal_nonneg a u₀))

/-- Bochner integral transfer for `boundedPowerMeasure a u₀`. -/
theorem integral_boundedPowerMeasure_eq (a u₀ : ℝ) (g : ℝ → E) :
    ∫ x, g x ∂boundedPowerMeasure a u₀ = ∫ x, boundedPowerPDFReal a u₀ x • g x := by
  rw [boundedPowerMeasure_def, funext (boundedPowerPDF_eq_ofReal a u₀)]
  exact TauCeti.MeasureTheory.integral_withDensity_ofReal
    (measurable_boundedPowerPDFReal a u₀).aemeasurable
    (ae_of_all _ (boundedPowerPDFReal_nonneg a u₀)) g

end BoundedPowerTransfer

/-- Exact closed-form CDF of `boundedPowerMeasure a u₀` for `0 < a` and `0 < u₀`. -/
theorem cdf_boundedPowerMeasure_eq {a u₀ : ℝ} (ha : 0 < a) (hu : 0 < u₀) (x : ℝ) :
    cdf (boundedPowerMeasure a u₀) x =
      if x ≤ 0 then 0 else if u₀ ≤ x then 1 else (x / u₀) ^ a := by
  have _ := TauCeti.Probability.isProbabilityMeasure_kumaraswamyMeasure ha one_pos
  have hpos_ae : ∀ᵐ t ∂TauCeti.Probability.kumaraswamyMeasure a 1, 0 < t :=
    (TauCeti.Probability.ae_mem_Ioo_kumaraswamyMeasure a 1).mono fun _ ht ↦ ht.1
  have hmono : StrictMonoOn (fun t : ℝ ↦ u₀ * t) (Ioi 0) :=
    fun _ _ _ _ hlt ↦ mul_lt_mul_of_pos_left hlt hu
  have hh_inv : ∀ y > 0, 0 < y / u₀ ∧ u₀ * (y / u₀) = y :=
    fun y hy ↦ ⟨div_pos hy hu, mul_div_cancel₀ y hu.ne'⟩
  rw [boundedPowerMeasure_eq_map_kumaraswamyMeasure ha hu,
    cdf_map_of_strictMonoOn_Ioi_eq hpos_ae (by fun_prop) hmono hh_inv
      (fun t ht ↦ mul_pos hu ht)]
  by_cases hx0 : x ≤ 0
  · rw [ite_eq_right hx0.not_gt, ite_eq_left hx0]
  · push Not at hx0
    rw [ite_eq_left hx0, ite_eq_right hx0.not_ge,
      TauCeti.Probability.cdf_kumaraswamyMeasure_eq ha one_pos (x / u₀),
      ite_eq_right (div_pos hx0 hu).not_ge]
    by_cases hxu : u₀ ≤ x
    · rw [ite_eq_right ((div_lt_one hu).not.mpr (not_lt.mpr hxu)), ite_eq_left hxu]
    · push Not at hxu
      rw [ite_eq_left ((div_lt_one hu).mpr hxu), ite_eq_right hxu.not_ge]
      simp

/-- The CDF of `boundedPowerMeasure a u₀` is continuous for `0 < a` and `0 < u₀`. -/
theorem continuous_cdf_boundedPowerMeasure {a u₀ : ℝ} (ha : 0 < a) (hu : 0 < u₀) :
    Continuous (cdf (boundedPowerMeasure a u₀)) := by
  have _ := isProbabilityMeasure_boundedPowerMeasure ha hu
  exact Measure.continuous_cdf_of_noAtoms _

/-- Exact `q`-th real-power moment of `boundedPowerMeasure a u₀` for `0 < a`, `0 < u₀`, and
`-a < q`. -/
theorem integral_rpow_boundedPowerMeasure {a u₀ : ℝ} (ha : 0 < a) (hu : 0 < u₀) {q : ℝ}
    (hq : -a < q) :
    ∫ x, x ^ q ∂boundedPowerMeasure a u₀ = (a / (a + q)) * u₀ ^ q := by
  rw [integral_boundedPowerMeasure_eq]
  have hcomp : (fun x : ℝ ↦ boundedPowerPDFReal a u₀ x * x ^ q) =
      (Ioo 0 u₀).indicator (fun x ↦ (a / u₀ ^ a) * x ^ (a + q - 1)) := by
    ext x
    by_cases hx : x ∈ Ioo 0 u₀
    · rw [indicator_of_mem hx, boundedPowerPDFReal_of_mem_Ioo ha hu hx]
      have hpow : x ^ (a - 1) * x ^ q = x ^ (a + q - 1) := by
        rw [← Real.rpow_add hx.1, show a - 1 + q = a + q - 1 by ring]
      rw [mul_assoc, hpow]
    · rw [indicator_of_notMem hx, boundedPowerPDFReal_of_notMem_Ioo hx, zero_mul]
  simp_rw [smul_eq_mul, hcomp]
  rw [integral_indicator measurableSet_Ioo, setIntegral_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le hu.le, intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl (by linarith : -1 < a + q - 1))]
  have haq : a + q - 1 + 1 = a + q := by ring
  have haq_pos : 0 < a + q := by linarith
  rw [haq, Real.zero_rpow haq_pos.ne', sub_zero]
  have hdiv : u₀ ^ (a + q) / u₀ ^ a = u₀ ^ q := by
    rw [Real.rpow_add hu, mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos hu a).ne']
  calc
    (a / u₀ ^ a) * (u₀ ^ (a + q) / (a + q))
        = (a / (a + q)) * (u₀ ^ (a + q) / u₀ ^ a) := by ring
    _ = (a / (a + q)) * u₀ ^ q := by rw [hdiv]

/-- Exact mean of `boundedPowerMeasure a u₀` for `0 < a` and `0 < u₀`. -/
theorem integral_id_boundedPowerMeasure {a u₀ : ℝ} (ha : 0 < a) (hu : 0 < u₀) :
    ∫ x, x ∂boundedPowerMeasure a u₀ = (a / (a + 1)) * u₀ := by
  simpa using integral_rpow_boundedPowerMeasure ha hu (q := 1) (by linarith)

end BoundedPower

/-! ### Part B: Product of Independent Log-Normal and Bounded Power-Law Variables -/

section LogNormalPower

/-- Real-valued density of the product of independent log-normal `(m, v)` and bounded
power-law `(a, c)` random variables, vanishing unless `0 < v`, `0 < a`, `0 < c`, and `0 < z`. -/
def logNormalPowerPDFReal (m : ℝ) (v : ℝ≥0) (a c z : ℝ) : ℝ :=
  if 0 < v ∧ 0 < a ∧ 0 < c ∧ 0 < z then
    (a * z ^ (a - 1) / (2 * c ^ a)) * Real.exp (a ^ 2 * (v : ℝ) / 2 - a * m) *
      TauCeti.Real.erfc ((Real.log (z / c) - m + a * (v : ℝ)) / √(2 * (v : ℝ)))
  else 0

/-- Extended-nonnegative density of the product of independent log-normal and bounded power-law
random variables. -/
def logNormalPowerPDF (m : ℝ) (v : ℝ≥0) (a c z : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (logNormalPowerPDFReal m v a c z)

/-- Law of the product of independent log-normal `(m, v)` and bounded power-law `(a, c)`
variables, defined as Lebesgue measure weighted by `logNormalPowerPDF m v a c`. -/
def logNormalPowerMeasure (m : ℝ) (v : ℝ≥0) (a c : ℝ) : Measure ℝ :=
  volume.withDensity (logNormalPowerPDF m v a c)

/-- Definitional unfolding of `logNormalPowerPDFReal`. -/
theorem logNormalPowerPDFReal_def (m : ℝ) (v : ℝ≥0) (a c z : ℝ) :
    logNormalPowerPDFReal m v a c z =
      if 0 < v ∧ 0 < a ∧ 0 < c ∧ 0 < z then
        (a * z ^ (a - 1) / (2 * c ^ a)) * Real.exp (a ^ 2 * (v : ℝ) / 2 - a * m) *
          TauCeti.Real.erfc ((Real.log (z / c) - m + a * (v : ℝ)) / √(2 * (v : ℝ)))
      else 0 := rfl

/-- The `ℝ≥0∞`-valued log-normal--power density is `ENNReal.ofReal` of `logNormalPowerPDFReal`. -/
theorem logNormalPowerPDF_eq_ofReal (m : ℝ) (v : ℝ≥0) (a c z : ℝ) :
    logNormalPowerPDF m v a c z = ENNReal.ofReal (logNormalPowerPDFReal m v a c z) := rfl

/-- Definitional unfolding of `logNormalPowerMeasure`. -/
theorem logNormalPowerMeasure_def (m : ℝ) (v : ℝ≥0) (a c : ℝ) :
    logNormalPowerMeasure m v a c = volume.withDensity (logNormalPowerPDF m v a c) := rfl

/-- At positive variance, positive shape/scale, and positive point `z`, `logNormalPowerPDFReal`
takes its explicit complementary-error-function formula. -/
@[simp]
theorem logNormalPowerPDFReal_of_pos (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) {a c z : ℝ} (ha : 0 < a)
    (hc : 0 < c) (hz : 0 < z) :
    logNormalPowerPDFReal m v a c z =
      (a * z ^ (a - 1) / (2 * c ^ a)) * Real.exp (a ^ 2 * (v : ℝ) / 2 - a * m) *
        TauCeti.Real.erfc ((Real.log (z / c) - m + a * (v : ℝ)) / √(2 * (v : ℝ))) := by
  rw [logNormalPowerPDFReal_def, ite_eq_left ⟨pos_iff_ne_zero.mpr hv, ha, hc, hz⟩]

/-- On the nonpositive half-line `z ≤ 0`, `logNormalPowerPDFReal` vanishes. -/
@[simp]
theorem logNormalPowerPDFReal_of_nonpos (m : ℝ) (v : ℝ≥0) (a c : ℝ) {z : ℝ} (hz : z ≤ 0) :
    logNormalPowerPDFReal m v a c z = 0 :=
  ite_eq_right fun h ↦ hz.not_gt h.2.2.2

/-- Outside the valid parameter region, `logNormalPowerPDFReal` vanishes. -/
@[simp]
theorem logNormalPowerPDFReal_of_not_pos (m : ℝ) {v : ℝ≥0} {a c : ℝ}
    (h : ¬ (v ≠ 0 ∧ 0 < a ∧ 0 < c)) (z : ℝ) :
    logNormalPowerPDFReal m v a c z = 0 :=
  ite_eq_right fun hz ↦ h ⟨hz.1.ne', hz.2.1, hz.2.2.1⟩

/-- The real-valued log-normal--power density is strictly positive on `(0, ∞)` at valid
parameters. -/
theorem logNormalPowerPDFReal_pos (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) {a c z : ℝ} (ha : 0 < a)
    (hc : 0 < c) (hz : 0 < z) : 0 < logNormalPowerPDFReal m v a c z := by
  rw [logNormalPowerPDFReal_of_pos m hv ha hc hz]
  exact mul_pos
    (mul_pos (div_pos (mul_pos ha (Real.rpow_pos_of_pos hz _))
      (mul_pos two_pos (Real.rpow_pos_of_pos hc a))) (Real.exp_pos _))
    (TauCeti.Real.erfc_pos _)

/-- The real-valued log-normal--power density is everywhere nonnegative. -/
theorem logNormalPowerPDFReal_nonneg (m : ℝ) (v : ℝ≥0) (a c z : ℝ) :
    0 ≤ logNormalPowerPDFReal m v a c z := by
  by_cases h : 0 < v ∧ 0 < a ∧ 0 < c ∧ 0 < z
  · exact (logNormalPowerPDFReal_pos m h.1.ne' h.2.1 h.2.2.1 h.2.2.2).le
  · rw [logNormalPowerPDFReal_def, ite_eq_right h]

/-- Converting `logNormalPowerPDF` back to `ℝ` recovers `logNormalPowerPDFReal`. -/
@[simp]
theorem toReal_logNormalPowerPDF (m : ℝ) (v : ℝ≥0) (a c z : ℝ) :
    (logNormalPowerPDF m v a c z).toReal = logNormalPowerPDFReal m v a c z :=
  ENNReal.toReal_ofReal (logNormalPowerPDFReal_nonneg m v a c z)

/-- At valid parameters and `0 < z`, `logNormalPowerPDF` equals `ENNReal.ofReal` of the explicit
formula. -/
@[simp]
theorem logNormalPowerPDF_of_pos (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) {a c z : ℝ} (ha : 0 < a)
    (hc : 0 < c) (hz : 0 < z) :
    logNormalPowerPDF m v a c z = ENNReal.ofReal
      ((a * z ^ (a - 1) / (2 * c ^ a)) * Real.exp (a ^ 2 * (v : ℝ) / 2 - a * m) *
        TauCeti.Real.erfc ((Real.log (z / c) - m + a * (v : ℝ)) / √(2 * (v : ℝ)))) := by
  rw [logNormalPowerPDF_eq_ofReal, logNormalPowerPDFReal_of_pos m hv ha hc hz]

/-- On the nonpositive half-line `z ≤ 0`, `logNormalPowerPDF` vanishes. -/
@[simp]
theorem logNormalPowerPDF_of_nonpos (m : ℝ) (v : ℝ≥0) (a c : ℝ) {z : ℝ} (hz : z ≤ 0) :
    logNormalPowerPDF m v a c z = 0 := by
  rw [logNormalPowerPDF_eq_ofReal, logNormalPowerPDFReal_of_nonpos m v a c hz, ENNReal.ofReal_zero]

/-- Outside the valid parameter region, `logNormalPowerPDF` vanishes. -/
@[simp]
theorem logNormalPowerPDF_of_not_pos (m : ℝ) {v : ℝ≥0} {a c : ℝ}
    (h : ¬ (v ≠ 0 ∧ 0 < a ∧ 0 < c)) (z : ℝ) :
    logNormalPowerPDF m v a c z = 0 := by
  rw [logNormalPowerPDF_eq_ofReal, logNormalPowerPDFReal_of_not_pos m h z, ENNReal.ofReal_zero]

/-- The real-valued log-normal--power density is Borel measurable in `z`. -/
@[fun_prop]
theorem measurable_logNormalPowerPDFReal (m : ℝ) (v : ℝ≥0) (a c : ℝ) :
    Measurable (logNormalPowerPDFReal m v a c) := by
  have hfun : logNormalPowerPDFReal m v a c = fun z ↦
      if 0 < v ∧ 0 < a ∧ 0 < c ∧ 0 < z then
        (a * z ^ (a - 1) / (2 * c ^ a)) * Real.exp (a ^ 2 * (v : ℝ) / 2 - a * m) *
          TauCeti.Real.erfc ((Real.log (z / c) - m + a * (v : ℝ)) / √(2 * (v : ℝ)))
      else 0 :=
    funext (logNormalPowerPDFReal_def m v a c)
  rw [hfun]
  refine Measurable.ite (by measurability) ?_ measurable_const
  · exact ((by fun_prop : Measurable fun z : ℝ ↦
      (a * z ^ (a - 1) / (2 * c ^ a)) * Real.exp (a ^ 2 * (v : ℝ) / 2 - a * m)).mul
      (TauCeti.Real.continuous_erfc.measurable.comp (by fun_prop)))

/-- The `ℝ≥0∞`-valued log-normal--power density is Borel measurable in `z`. -/
@[fun_prop]
theorem measurable_logNormalPowerPDF (m : ℝ) (v : ℝ≥0) (a c : ℝ) :
    Measurable (logNormalPowerPDF m v a c) :=
  (measurable_logNormalPowerPDFReal m v a c).ennreal_ofReal

/-- Outside the valid parameter region, `logNormalPowerMeasure` is the zero measure. -/
@[simp]
theorem logNormalPowerMeasure_of_not_pos (m : ℝ) {v : ℝ≥0} {a c : ℝ}
    (h : ¬ (v ≠ 0 ∧ 0 < a ∧ 0 < c)) :
    logNormalPowerMeasure m v a c = 0 := by
  have hpdf : logNormalPowerPDF m v a c = 0 := funext (logNormalPowerPDF_of_not_pos m h)
  rw [logNormalPowerMeasure_def, hpdf, withDensity_zero]

section LogNormalPowerTransfer

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Integrability transfer for `logNormalPowerMeasure`. -/
theorem integrable_logNormalPowerMeasure_iff (m : ℝ) (v : ℝ≥0) (a c : ℝ) {g : ℝ → E} :
    Integrable g (logNormalPowerMeasure m v a c) ↔
      Integrable (fun z ↦ logNormalPowerPDFReal m v a c z • g z) := by
  rw [logNormalPowerMeasure_def, funext (logNormalPowerPDF_eq_ofReal m v a c)]
  exact TauCeti.MeasureTheory.integrable_withDensity_ofReal_iff
    (measurable_logNormalPowerPDFReal m v a c).aemeasurable
    (ae_of_all _ (logNormalPowerPDFReal_nonneg m v a c))

/-- Bochner integral transfer for `logNormalPowerMeasure`. -/
theorem integral_logNormalPowerMeasure_eq (m : ℝ) (v : ℝ≥0) (a c : ℝ) (g : ℝ → E) :
    ∫ z, g z ∂logNormalPowerMeasure m v a c = ∫ z, logNormalPowerPDFReal m v a c z • g z := by
  rw [logNormalPowerMeasure_def, funext (logNormalPowerPDF_eq_ofReal m v a c)]
  exact TauCeti.MeasureTheory.integral_withDensity_ofReal
    (measurable_logNormalPowerPDFReal m v a c).aemeasurable
    (ae_of_all _ (logNormalPowerPDFReal_nonneg m v a c)) g

end LogNormalPowerTransfer

/-! #### Tail Exponential--Gaussian Integral Identity -/

private lemma rpow_neg_mul_logNormalPDFReal_eq (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (a t : ℝ) :
    t ^ (-a) * TauCeti.Probability.logNormalPDFReal m v t =
      Real.exp (a ^ 2 * (v : ℝ) / 2 - a * m) *
        TauCeti.Probability.logNormalPDFReal (m - a * (v : ℝ)) v t := by
  rcases le_or_gt t 0 with ht | ht
  · rw [TauCeti.Probability.logNormalPDFReal_of_nonpos ht,
      TauCeti.Probability.logNormalPDFReal_of_nonpos ht, mul_zero, mul_zero]
  · rw [TauCeti.Probability.logNormalPDFReal_of_pos ht,
      TauCeti.Probability.logNormalPDFReal_of_pos ht, Real.rpow_def_of_pos ht]
    have hv_pos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
    have hexp : Real.exp (Real.log t * -a) *
        Real.exp (-(Real.log t - m) ^ 2 / (2 * (v : ℝ))) =
        Real.exp (a ^ 2 * (v : ℝ) / 2 - a * m) *
        Real.exp (-(Real.log t - (m - a * (v : ℝ))) ^ 2 / (2 * (v : ℝ))) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      field_simp [hv_pos.ne']
      ring
    calc
      Real.exp (Real.log t * -a) *
          ((t * √(2 * π * (v : ℝ)))⁻¹ * Real.exp (-(Real.log t - m) ^ 2 / (2 * (v : ℝ))))
          = (t * √(2 * π * (v : ℝ)))⁻¹ *
              (Real.exp (Real.log t * -a) * Real.exp (-(Real.log t - m) ^ 2 / (2 * (v : ℝ)))) := by
            ring
      _ = (t * √(2 * π * (v : ℝ)))⁻¹ *
              (Real.exp (a ^ 2 * (v : ℝ) / 2 - a * m) *
                Real.exp (-(Real.log t - (m - a * (v : ℝ))) ^ 2 / (2 * (v : ℝ)))) := by
            rw [hexp]
      _ = Real.exp (a ^ 2 * (v : ℝ) / 2 - a * m) *
            ((t * √(2 * π * (v : ℝ)))⁻¹ *
              Real.exp (-(Real.log t - (m - a * (v : ℝ))) ^ 2 / (2 * (v : ℝ)))) := by
            ring

/-- For any `m : ℝ`, `v : ℝ≥0`, and `a : ℝ`, `t ↦ t ^ (-a) * logNormalPDFReal m v t` is Lebesgue
integrable on `ℝ`. -/
theorem integrable_rpow_neg_mul_logNormalPDFReal (m : ℝ) (v : ℝ≥0) (a : ℝ) :
    Integrable (fun t : ℝ ↦ t ^ (-a) * TauCeti.Probability.logNormalPDFReal m v t) := by
  rcases eq_or_ne v 0 with rfl | hv
  · have hzero : (fun t : ℝ ↦ t ^ (-a) * TauCeti.Probability.logNormalPDFReal m 0 t) = 0 := by
      ext t
      by_cases ht : t ≤ 0
      · simp [ht]
      · simp [TauCeti.Probability.logNormalPDFReal_of_pos (not_le.mp ht)]
    rw [hzero]
    exact integrable_zero ℝ ℝ volume
  · simp_rw [rpow_neg_mul_logNormalPDFReal_eq m hv a]
    have hlog_int : Integrable (TauCeti.Probability.logNormalPDFReal (m - a * (v : ℝ)) v) := by
      have _ := TauCeti.Probability.isProbabilityMeasure_logNormalMeasure (m - a * (v : ℝ)) v
      refine TauCeti.MeasureTheory.integrable_of_eq_withDensity
        (ν := TauCeti.Probability.logNormalMeasure (m - a * (v : ℝ)) v) ?_
        (TauCeti.Probability.measurable_logNormalPDFReal (m - a * (v : ℝ)) v).aemeasurable
        (ae_of_all _ (TauCeti.Probability.logNormalPDFReal_nonneg _ v))
      rw [TauCeti.Probability.logNormalMeasure_eq_withDensity _ hv,
        funext (TauCeti.Probability.logNormalPDF_eq_ofReal _ v)]
    exact hlog_int.const_mul _

/-- Exact tail exponential--Gaussian integral identity: for `v ≠ 0`, `a : ℝ`, and `0 < x`,
`∫ t in Set.Ioi x, t ^ (-a) * logNormalPDFReal m v t` equals
`(1 / 2) * exp (a ^ 2 * v / 2 - a * m) * erfc ((log x - m + a * v) / √(2 * v))`. -/
theorem integral_Ioi_rpow_neg_mul_logNormalPDFReal (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (a : ℝ)
    {x : ℝ} (hx : 0 < x) :
    ∫ t in Set.Ioi x, t ^ (-a) * TauCeti.Probability.logNormalPDFReal m v t =
      (1 / 2) * Real.exp (a ^ 2 * (v : ℝ) / 2 - a * m) *
        TauCeti.Real.erfc ((Real.log x - m + a * (v : ℝ)) / √(2 * (v : ℝ))) := by
  simp_rw [rpow_neg_mul_logNormalPDFReal_eq m hv a]
  rw [integral_const_mul]
  set m' : ℝ := m - a * (v : ℝ)
  have _ := TauCeti.Probability.isProbabilityMeasure_logNormalMeasure m' v
  have hmeas : ∫ t in Ioi x, TauCeti.Probability.logNormalPDFReal m' v t =
      (TauCeti.Probability.logNormalMeasure m' v).real (Ioi x) := by
    rw [TauCeti.Probability.logNormalMeasure_eq_withDensity m' hv,
      funext (TauCeti.Probability.logNormalPDF_eq_ofReal m' v)]
    exact (TauCeti.MeasureTheory.measureReal_withDensity_ofReal
      (ae_of_all _ (TauCeti.Probability.logNormalPDFReal_nonneg m' v))
      measurableSet_Ioi.nullMeasurableSet
      (TauCeti.Probability.measurable_logNormalPDFReal m' v).aemeasurable.restrict).symm
  rw [hmeas, Measure.measureReal_Ioi_eq_one_sub_cdf,
    TauCeti.Probability.cdf_logNormalMeasure_eq m' hv x, ite_eq_right hx.not_ge,
    TauCeti.Real.erfc_def, show Real.log x - m' = Real.log x - m + a * (v : ℝ) by simp [m']; ring]
  ring

/-! #### Multiplicative Product-Measure Identification via Tonelli -/

private lemma boundedPowerMeasure_preimage_mul_left {a u₀ x : ℝ} (hx : 0 < x)
    {s : Set ℝ} (hs : MeasurableSet s) :
    boundedPowerMeasure a u₀ ((x * ·) ⁻¹' s) =
      ∫⁻ z in s, ENNReal.ofReal x⁻¹ * boundedPowerPDF a u₀ (z / x) := by
  let e : ℝ ≃ᵐ ℝ := MeasurableEquiv.mulLeft₀ x hx.ne'
  have hmap : (volume.withDensity (boundedPowerPDF a u₀)).map e =
      volume.withDensity (fun z ↦ ENNReal.ofReal x⁻¹ * boundedPowerPDF a u₀ (z / x)) := by
    rw [MeasurableEquiv.map_withDensity, MeasurableEquiv.coe_mulLeft₀,
      Real.map_volume_mul_left hx.ne', withDensity_smul_measure,
      ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
    congr 1; funext z
    simp [e, abs_of_pos (inv_pos.mpr hx), div_eq_inv_mul, Pi.smul_apply, smul_eq_mul]
  have hpre : (x * ·) ⁻¹' s = e ⁻¹' s := rfl
  rw [boundedPowerMeasure_def, hpre, ← e.map_apply s, hmap, withDensity_apply _ hs]

private lemma logNormal_mul_boundedPower_integrand_eq {m : ℝ} {v : ℝ≥0} (hv : v ≠ 0)
    {a u₀ : ℝ} (ha : 0 < a) (hu : 0 < u₀) {z : ℝ} (hz : 0 < z) (x : ℝ) :
    TauCeti.Probability.logNormalPDF m v x *
        (ENNReal.ofReal x⁻¹ * boundedPowerPDF a u₀ (z / x)) =
      (Ioi (z / u₀)).indicator
        (fun t ↦ ENNReal.ofReal (a * z ^ (a - 1) / u₀ ^ a) *
          ENNReal.ofReal (t ^ (-a) * TauCeti.Probability.logNormalPDFReal m v t)) x := by
  by_cases hx : z / u₀ < x
  · have hx0 : 0 < x := (div_pos hz hu).trans hx
    have hzx_mem : z / x ∈ Ioo 0 u₀ :=
      ⟨div_pos hz hx0, (div_lt_iff₀ hx0).mpr (by rw [mul_comm]; exact (div_lt_iff₀ hu).mp hx)⟩
    rw [indicator_of_mem hx, TauCeti.Probability.logNormalPDF_of_pos hx0,
      TauCeti.Probability.logNormalPDFReal_of_pos hx0,
      boundedPowerPDF_of_mem_Ioo ha hu hzx_mem,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hx0.le),
      ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [Real.div_rpow hz.le hx0.le (a - 1), Real.rpow_sub_one hx0.ne' a]
    have hpow : x⁻¹ * (z ^ (a - 1) / (x ^ a / x)) = z ^ (a - 1) * x ^ (-a) := by
      rw [Real.rpow_neg hx0.le]
      field_simp [hx0.ne']
    calc
      (x * √(2 * π * (v : ℝ)))⁻¹ * Real.exp (-(Real.log x - m) ^ 2 / (2 * (v : ℝ))) *
          (x⁻¹ * (a / u₀ ^ a * (z ^ (a - 1) / (x ^ a / x))))
          = (a / u₀ ^ a) * (x⁻¹ * (z ^ (a - 1) / (x ^ a / x))) *
              ((x * √(2 * π * (v : ℝ)))⁻¹ * Real.exp (-(Real.log x - m) ^ 2 / (2 * (v : ℝ)))) := by
            ring
      _ = (a / u₀ ^ a) * (z ^ (a - 1) * x ^ (-a)) *
              ((x * √(2 * π * (v : ℝ)))⁻¹ * Real.exp (-(Real.log x - m) ^ 2 / (2 * (v : ℝ)))) := by
            rw [hpow]
      _ = a * z ^ (a - 1) / u₀ ^ a *
            (x ^ (-a) * ((x * √(2 * π * (v : ℝ)))⁻¹ *
              Real.exp (-(Real.log x - m) ^ 2 / (2 * (v : ℝ))))) := by
            ring
  · rw [indicator_of_notMem hx]
    rcases le_or_gt x 0 with hx0 | hx0
    · rw [TauCeti.Probability.logNormalPDF_of_nonpos hx0, zero_mul]
    · have hzx_not : z / x ∉ Ioo 0 u₀ := fun h ↦ hx ((div_lt_iff₀ hu).mpr
        (by rw [mul_comm]; exact (div_lt_iff₀ hx0).mp h.2))
      rw [boundedPowerPDF_of_notMem_Ioo hzx_not, mul_zero, mul_zero]

private lemma rpow_neg_mul_logNormalPDFReal_nonneg (m : ℝ) (v : ℝ≥0) (a t : ℝ) :
    0 ≤ t ^ (-a) * TauCeti.Probability.logNormalPDFReal m v t := by
  rcases le_or_gt t 0 with ht | ht
  · rw [TauCeti.Probability.logNormalPDFReal_of_nonpos ht, mul_zero]
  · exact mul_nonneg (Real.rpow_nonneg ht.le _)
      (TauCeti.Probability.logNormalPDFReal_nonneg m v t)

/-- Multiplicative product-measure identification via Tonelli: for `v ≠ 0`, `0 < a`, and
`0 < u₀`, the product of `TauCeti.Probability.logNormalMeasure m v` and `boundedPowerMeasure a u₀`
pushed forward by multiplication equals `logNormalPowerMeasure m v a u₀`. -/
theorem map_prod_logNormalPowerMeasure (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) {a u₀ : ℝ}
    (ha : 0 < a) (hu : 0 < u₀) :
    ((TauCeti.Probability.logNormalMeasure m v).prod (boundedPowerMeasure a u₀)).map
      (fun p ↦ p.1 * p.2) = logNormalPowerMeasure m v a u₀ := by
  have hmul : Measurable (fun p : ℝ × ℝ ↦ p.1 * p.2) := by fun_prop
  ext s hs
  rw [Measure.map_apply hmul hs, Measure.prod_apply (hmul hs), logNormalPowerMeasure_def,
    withDensity_apply _ hs]
  have hlog : TauCeti.Probability.logNormalMeasure m v =
      volume.withDensity (TauCeti.Probability.logNormalPDF m v) :=
    TauCeti.Probability.logNormalMeasure_eq_withDensity m hv
  have houter : ∀ x : ℝ, TauCeti.Probability.logNormalPDF m v x *
      boundedPowerMeasure a u₀ (Prod.mk x ⁻¹' ((fun p : ℝ × ℝ ↦ p.1 * p.2) ⁻¹' s)) =
      ∫⁻ z in s, TauCeti.Probability.logNormalPDF m v x *
        (ENNReal.ofReal x⁻¹ * boundedPowerPDF a u₀ (z / x)) := fun x ↦ by
    rcases le_or_gt x 0 with hx | hx
    · simp [TauCeti.Probability.logNormalPDF_of_nonpos hx]
    · have hpre : Prod.mk x ⁻¹' ((fun p : ℝ × ℝ ↦ p.1 * p.2) ⁻¹' s) = (x * ·) ⁻¹' s := rfl
      rw [hpre, boundedPowerMeasure_preimage_mul_left hx hs,
        ← lintegral_const_mul _ (by fun_prop)]
  have hmeas_prod : Measurable (fun p : ℝ × ℝ ↦
      TauCeti.Probability.logNormalPDF m v p.1 *
        (ENNReal.ofReal (p.1)⁻¹ * boundedPowerPDF a u₀ (p.2 / p.1))) := by
    exact ((TauCeti.Probability.measurable_logNormalPDF m v).comp measurable_fst).mul
      ((ENNReal.measurable_ofReal.comp (measurable_fst.inv)).mul
        ((measurable_boundedPowerPDF a u₀).comp (measurable_snd.div measurable_fst)))
  rw [hlog, lintegral_withDensity_eq_lintegral_mul _
    (TauCeti.Probability.measurable_logNormalPDF m v)
    (measurable_measure_prodMk_left (hmul hs))]
  simp_rw [Pi.mul_apply, houter]
  rw [← lintegral_prod _ hmeas_prod.aemeasurable, lintegral_prod_symm _ hmeas_prod.aemeasurable]
  refine setLIntegral_congr_fun hs fun z _ ↦ ?_
  rcases le_or_gt z 0 with hz | hz
  · have hzero : ∀ x : ℝ, TauCeti.Probability.logNormalPDF m v x *
        (ENNReal.ofReal x⁻¹ * boundedPowerPDF a u₀ (z / x)) = 0 := fun x ↦ by
      rcases le_or_gt x 0 with hx | hx
      · rw [TauCeti.Probability.logNormalPDF_of_nonpos hx, zero_mul]
      · have hzx : z / x ∉ Ioo 0 u₀ := fun h ↦ by
          have := div_nonpos_of_nonpos_of_nonneg hz hx.le
          linarith [h.1]
        rw [boundedPowerPDF_of_notMem_Ioo hzx, mul_zero, mul_zero]
    simp_rw [hzero]
    rw [lintegral_zero, logNormalPowerPDF_of_nonpos m v a u₀ hz]
  · simp_rw [logNormal_mul_boundedPower_integrand_eq hv ha hu hz]
    rw [lintegral_indicator measurableSet_Ioi,
      lintegral_const_mul _ (by fun_prop),
      ← ofReal_integral_eq_lintegral_ofReal
        (integrable_rpow_neg_mul_logNormalPDFReal m v a).integrableOn
        (ae_of_all _ (rpow_neg_mul_logNormalPDFReal_nonneg m v a)),
      integral_Ioi_rpow_neg_mul_logNormalPDFReal m hv a (div_pos hz hu),
      ← ENNReal.ofReal_mul (by positivity), logNormalPowerPDF_of_pos m hv ha hu hz]
    congr 1
    ring

/-- Random-variable form of `map_prod_logNormalPowerMeasure`: the product of independent
log-normal `(m, v)` (`v ≠ 0`) and bounded power-law `(a, u₀)` (`0 < a`, `0 < u₀`) random variables
has law `logNormalPowerMeasure m v a u₀`. -/
theorem IndepFun.hasLaw_mul_logNormalPowerMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {X U : Ω → ℝ} {m : ℝ} {v : ℝ≥0} (hv : v ≠ 0)
    {a u₀ : ℝ} (ha : 0 < a) (hu : 0 < u₀)
    (hX : HasLaw X (TauCeti.Probability.logNormalMeasure m v) P)
    (hU : HasLaw U (boundedPowerMeasure a u₀) P) (hind : IndepFun X U P) :
    HasLaw (fun ω ↦ X ω * U ω) (logNormalPowerMeasure m v a u₀) P := by
  have hpair : HasLaw (fun ω ↦ (X ω, U ω))
      ((TauCeti.Probability.logNormalMeasure m v).prod (boundedPowerMeasure a u₀)) P :=
    hind.hasLaw_prod hX hU
  have hmul : HasLaw (fun p : ℝ × ℝ ↦ p.1 * p.2) (logNormalPowerMeasure m v a u₀)
      ((TauCeti.Probability.logNormalMeasure m v).prod (boundedPowerMeasure a u₀)) :=
    ⟨(by fun_prop : Measurable fun p : ℝ × ℝ ↦ p.1 * p.2).aemeasurable,
      map_prod_logNormalPowerMeasure m hv ha hu⟩
  exact hmul.comp hpair

/-! #### Normalization, Support, Density, and Closed-Form CDF -/

/-- For `v ≠ 0`, `0 < a`, and `0 < c`, `logNormalPowerMeasure m v a c` is a probability
measure. -/
theorem isProbabilityMeasure_logNormalPowerMeasure (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0)
    {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    IsProbabilityMeasure (logNormalPowerMeasure m v a c) := by
  have _ := TauCeti.Probability.isProbabilityMeasure_logNormalMeasure m v
  have _ := isProbabilityMeasure_boundedPowerMeasure ha hc
  rw [← map_prod_logNormalPowerMeasure m hv ha hc]
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance

/-- `logNormalPowerMeasure m v a c` is a probability measure if and only if `v ≠ 0`, `0 < a`,
and `0 < c`. -/
@[simp]
theorem isProbabilityMeasure_logNormalPowerMeasure_iff (m : ℝ) (v : ℝ≥0) (a c : ℝ) :
    IsProbabilityMeasure (logNormalPowerMeasure m v a c) ↔ v ≠ 0 ∧ 0 < a ∧ 0 < c := by
  refine ⟨fun h ↦ ?_, fun h ↦ isProbabilityMeasure_logNormalPowerMeasure m h.1 h.2.1 h.2.2⟩
  by_contra hnot
  rw [logNormalPowerMeasure_of_not_pos m hnot] at h
  exact not_isProbabilityMeasure_zero h

/-- `logNormalPowerMeasure` assigns zero mass to `(-∞, 0]` for all parameters. -/
@[simp]
theorem logNormalPowerMeasure_Iic_zero (m : ℝ) (v : ℝ≥0) (a c : ℝ) :
    logNormalPowerMeasure m v a c (Iic 0) = 0 := by
  rw [logNormalPowerMeasure_def, withDensity_apply _ measurableSet_Iic]
  refine lintegral_eq_zero_of_ae_eq_zero ?_
  filter_upwards [ae_restrict_mem measurableSet_Iic] with z hz
  simpa only [Pi.zero_apply] using logNormalPowerPDF_of_nonpos m v a c hz

/-- Every `logNormalPowerMeasure m v a c` is concentrated almost everywhere on `(0, ∞)`. -/
theorem ae_pos_logNormalPowerMeasure (m : ℝ) (v : ℝ≥0) (a c : ℝ) :
    ∀ᵐ z ∂logNormalPowerMeasure m v a c, 0 < z := by
  rw [ae_iff]
  simpa only [not_lt, ← Iic_def] using logNormalPowerMeasure_Iic_zero m v a c

/-- Every `logNormalPowerMeasure m v a c` has null singletons (is atomless). -/
instance nullSingletonClass_logNormalPowerMeasure (m : ℝ) (v : ℝ≥0) (a c : ℝ) :
    NullSingletonClass (logNormalPowerMeasure m v a c) := by
  rw [logNormalPowerMeasure_def]
  infer_instance

/-- Every `logNormalPowerMeasure m v a c` is sigma-finite. -/
instance sigmaFinite_logNormalPowerMeasure (m : ℝ) (v : ℝ≥0) (a c : ℝ) :
    SigmaFinite (logNormalPowerMeasure m v a c) := by
  rw [logNormalPowerMeasure_def]
  exact SigmaFinite.withDensity_of_ne_top' fun z ↦ by
    rw [logNormalPowerPDF_eq_ofReal]
    exact ENNReal.ofReal_ne_top

/-- The identity map on `(ℝ, logNormalPowerMeasure m v a c)` admits a Lebesgue PDF. -/
theorem hasPDF_logNormalPowerMeasure (m : ℝ) (v : ℝ≥0) (a c : ℝ) :
    HasPDF (id : ℝ → ℝ) (logNormalPowerMeasure m v a c) volume :=
  HasLaw.hasPDF (by rw [logNormalPowerMeasure_def]; exact HasLaw.id)
    (measurable_logNormalPowerPDF m v a c).aemeasurable

/-- Any random variable with law `logNormalPowerMeasure m v a c` admits a Lebesgue PDF. -/
theorem HasLaw.hasPDF_logNormalPowerMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → ℝ} {m : ℝ} {v : ℝ≥0} {a c : ℝ}
    (hZ : HasLaw Z (logNormalPowerMeasure m v a c) P) : HasPDF Z P volume :=
  HasLaw.hasPDF (by rwa [logNormalPowerMeasure_def] at hZ)
    (measurable_logNormalPowerPDF m v a c).aemeasurable

/-- The Lebesgue PDF of `(ℝ, logNormalPowerMeasure m v a c)` agrees almost everywhere with
`logNormalPowerPDF m v a c`. -/
theorem pdf_logNormalPowerMeasure (m : ℝ) (v : ℝ≥0) (a c : ℝ) :
    pdf (id : ℝ → ℝ) (logNormalPowerMeasure m v a c) volume =ᵐ[volume]
      logNormalPowerPDF m v a c :=
  HasLaw.pdf_eq (by rw [logNormalPowerMeasure_def]; exact HasLaw.id)
    (measurable_logNormalPowerPDF m v a c).aemeasurable

/-- The Lebesgue PDF of any random variable with law `logNormalPowerMeasure m v a c` agrees
almost everywhere with `logNormalPowerPDF m v a c`. -/
theorem HasLaw.pdf_eq_logNormalPowerPDF {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → ℝ} {m : ℝ} {v : ℝ≥0} {a c : ℝ}
    (hZ : HasLaw Z (logNormalPowerMeasure m v a c) P) :
    pdf Z P volume =ᵐ[volume] logNormalPowerPDF m v a c :=
  HasLaw.pdf_eq (by rwa [logNormalPowerMeasure_def] at hZ)
    (measurable_logNormalPowerPDF m v a c).aemeasurable

/-- On the nonpositive half-line `z ≤ 0`, the CDF of `logNormalPowerMeasure` vanishes when
`v ≠ 0`, `0 < a`, and `0 < c`. -/
theorem cdf_logNormalPowerMeasure_of_nonpos (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) {a c : ℝ}
    (ha : 0 < a) (hc : 0 < c) {z : ℝ} (hz : z ≤ 0) :
    cdf (logNormalPowerMeasure m v a c) z = 0 := by
  have _ := isProbabilityMeasure_logNormalPowerMeasure m hv ha hc
  rw [cdf_eq_real, measureReal_def,
    measure_mono_null (Iic_subset_Iic.mpr hz) (logNormalPowerMeasure_Iic_zero m v a c),
    ENNReal.toReal_zero]

private lemma measureReal_prod_apply {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {s : Set (ℝ × ℝ)} (hs : MeasurableSet s) :
    (μ.prod ν).real s = ∫ x, ν.real (Prod.mk x ⁻¹' s) ∂μ := by
  have hm : Measurable fun x ↦ ν.real (Prod.mk x ⁻¹' s) :=
    (measurable_measure_prodMk_left hs).ennreal_toReal
  have hint : Integrable (fun x ↦ ν.real (Prod.mk x ⁻¹' s)) μ :=
    Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun _ ↦ by
      rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
  rw [measureReal_def, Measure.prod_apply hs]
  have hof : (∫⁻ x, ν (Prod.mk x ⁻¹' s) ∂μ) =
      ∫⁻ x, ENNReal.ofReal (ν.real (Prod.mk x ⁻¹' s)) ∂μ :=
    lintegral_congr fun x ↦ (ofReal_measureReal (measure_ne_top ν _)).symm
  rw [hof, ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ measureReal_nonneg),
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ measureReal_nonneg)]

/-- Exact closed-form CDF of `logNormalPowerMeasure m v a c` for `v ≠ 0`, `0 < a`, `0 < c`, and
`0 < z`. -/
theorem cdf_logNormalPowerMeasure_eq (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) {a c : ℝ} (ha : 0 < a)
    (hc : 0 < c) {z : ℝ} (hz : 0 < z) :
    cdf (logNormalPowerMeasure m v a c) z =
      (1 / 2) * Real.exp (a ^ 2 * (v : ℝ) / 2 - a * m) *
        ((z / c) ^ a *
          TauCeti.Real.erfc ((Real.log (z / c) - m + a * (v : ℝ)) / √(2 * (v : ℝ)))) +
        cdf (gaussianReal 0 1) ((Real.log (z / c) - m) / √(v : ℝ)) := by
  set μ := TauCeti.Probability.logNormalMeasure m v
  set ν := boundedPowerMeasure a c
  have _ := TauCeti.Probability.isProbabilityMeasure_logNormalMeasure m v
  have _ := isProbabilityMeasure_boundedPowerMeasure ha hc
  have hmul : Measurable (fun p : ℝ × ℝ ↦ p.1 * p.2) := by fun_prop
  rw [← map_prod_logNormalPowerMeasure m hv ha hc,
    Measure.cdf_map (μ.prod ν) _ hmul.aemeasurable z,
    measureReal_prod_apply (hmul measurableSet_Iic)]
  have hae : (fun x ↦ ν.real (Prod.mk x ⁻¹' ((fun p : ℝ × ℝ ↦ p.1 * p.2) ⁻¹' Iic z))) =ᵐ[μ]
      (Iic (z / c)).piecewise (fun _ ↦ 1) (fun x ↦ (z / c) ^ a * x ^ (-a)) := by
    filter_upwards [TauCeti.Probability.ae_pos_logNormalMeasure m v] with x hx
    have hpre : Prod.mk x ⁻¹' ((fun p : ℝ × ℝ ↦ p.1 * p.2) ⁻¹' Iic z) = Iic (z / x) := by
      ext y; simp [le_div_iff₀' hx]
    rw [hpre, ← cdf_eq_real, cdf_boundedPowerMeasure_eq ha hc (z / x),
      ite_eq_right (div_pos hz hx).not_ge]
    by_cases hxz : x ≤ z / c
    · have hcx : c ≤ z / x := (le_div_iff₀ hx).mpr (by rw [mul_comm]; exact (le_div_iff₀ hc).mp hxz)
      rw [ite_eq_left hcx, piecewise_eq_of_mem _ _ _ hxz]
    · have hcx : ¬ (c ≤ z / x) :=
        fun h ↦ hxz ((le_div_iff₀ hc).mpr (by rw [mul_comm]; exact (le_div_iff₀ hx).mp h))
      rw [ite_eq_right hcx, piecewise_eq_of_notMem _ _ _ hxz]
      rw [Real.div_rpow (div_pos hz hx).le hc.le, Real.div_rpow hz.le hx.le,
        Real.div_rpow hz.le hc.le, Real.rpow_neg hx.le]
      ring
  have hint1 : Integrable (fun _ : ℝ ↦ (1 : ℝ)) μ := integrable_const 1
  have hint2 : Integrable (fun x : ℝ ↦ (z / c) ^ a * x ^ (-a)) μ :=
    (TauCeti.Probability.integrable_rpow_logNormalMeasure m v (-a)).const_mul _
  rw [integral_congr_ae hae,
    integral_piecewise measurableSet_Iic hint1.integrableOn hint2.integrableOn]
  have hpart1 : ∫ x in Iic (z / c), (1 : ℝ) ∂μ =
      cdf (gaussianReal 0 1) ((Real.log (z / c) - m) / √(v : ℝ)) := by
    rw [setIntegral_const, smul_eq_mul, mul_one, ← cdf_eq_real,
      TauCeti.Probability.cdf_logNormalMeasure_eq m hv (z / c),
      ite_eq_right (div_pos hz hc).not_ge,
      ← TauCeti.Probability.cdf_gaussianReal_eq m hv (Real.log (z / c)),
      TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one m hv (Real.log (z / c))]
  have hpart2 : ∫ x in (Iic (z / c))ᶜ, (z / c) ^ a * x ^ (-a) ∂μ =
      (1 / 2) * Real.exp (a ^ 2 * (v : ℝ) / 2 - a * m) *
        ((z / c) ^ a *
          TauCeti.Real.erfc ((Real.log (z / c) - m + a * (v : ℝ)) / √(2 * (v : ℝ)))) := by
    rw [compl_Iic, integral_const_mul]
    have hset : ∫ x in Ioi (z / c), x ^ (-a) ∂μ =
        ∫ x in Ioi (z / c), x ^ (-a) * TauCeti.Probability.logNormalPDFReal m v x := by
      change ∫ x in Ioi (z / c), x ^ (-a) ∂(TauCeti.Probability.logNormalMeasure m v) = _
      rw [TauCeti.Probability.logNormalMeasure_eq_withDensity m hv,
        funext (TauCeti.Probability.logNormalPDF_eq_ofReal m v),
        restrict_withDensity measurableSet_Ioi]
      rw [TauCeti.MeasureTheory.integral_withDensity_ofReal
        (TauCeti.Probability.measurable_logNormalPDFReal m v).aemeasurable
        (ae_of_all _ (TauCeti.Probability.logNormalPDFReal_nonneg m v))]
      refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
      rw [smul_eq_mul, mul_comm]
    rw [hset, integral_Ioi_rpow_neg_mul_logNormalPDFReal m hv a (div_pos hz hc)]
    ring
  rw [hpart1, hpart2, add_comm]

/-- For `v ≠ 0`, `0 < a`, and `0 < c`, the CDF of `logNormalPowerMeasure m v a c` is continuous
on `ℝ`. -/
theorem continuous_cdf_logNormalPowerMeasure (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) {a c : ℝ}
    (ha : 0 < a) (hc : 0 < c) : Continuous (cdf (logNormalPowerMeasure m v a c)) := by
  have _ := isProbabilityMeasure_logNormalPowerMeasure m hv ha hc
  exact Measure.continuous_cdf_of_noAtoms _

/-- Unit-mean log-normal specialization: when `m = -((v : ℝ) / 2)`, the mean of
`TauCeti.Probability.logNormalMeasure m v` equals `1`. -/
theorem integral_id_logNormalMeasure_neg_half_var (v : ℝ≥0) :
    ∫ t, t ∂TauCeti.Probability.logNormalMeasure (-((v : ℝ) / 2)) v = 1 := by
  rw [TauCeti.Probability.integral_id_logNormalMeasure]
  simp

/-- Normalized CDF specialization when `m = -((v : ℝ) / 2)` (unit-mean log-normal factor). -/
theorem cdf_logNormalPowerMeasure_neg_half_var {v : ℝ≥0} (hv : v ≠ 0) {a c : ℝ} (ha : 0 < a)
    (hc : 0 < c) {z : ℝ} (hz : 0 < z) :
    cdf (logNormalPowerMeasure (-((v : ℝ) / 2)) v a c) z =
      (1 / 2) * Real.exp (a * (a + 1) * (v : ℝ) / 2) *
        ((z / c) ^ a *
          TauCeti.Real.erfc ((Real.log (z / c) + (a + 1 / 2) * (v : ℝ)) / √(2 * (v : ℝ)))) +
        cdf (gaussianReal 0 1) ((Real.log (z / c) + (v : ℝ) / 2) / √(v : ℝ)) := by
  rw [cdf_logNormalPowerMeasure_eq (-((v : ℝ) / 2)) hv ha hc hz,
    show a ^ 2 * (v : ℝ) / 2 - a * -((v : ℝ) / 2) = a * (a + 1) * (v : ℝ) / 2 by ring,
    show (Real.log (z / c) - -((v : ℝ) / 2) + a * (v : ℝ)) / √(2 * (v : ℝ)) =
      (Real.log (z / c) + (a + 1 / 2) * (v : ℝ)) / √(2 * (v : ℝ)) by ring,
    show (Real.log (z / c) - -((v : ℝ) / 2)) / √(v : ℝ) =
      (Real.log (z / c) + (v : ℝ) / 2) / √(v : ℝ) by ring]

/-! #### Scaled Quadratic Pushforward `Y = γ₀ * Z ^ 2` -/

private lemma logNormalPowerPDFReal_sq_rescale {m : ℝ} {v : ℝ≥0} (hv : v ≠ 0) {a c γ₀ y : ℝ}
    (ha : 0 < a) (hc : 0 < c) (hγ : 0 < γ₀) (hy : 0 < y) :
    logNormalPowerPDFReal m v a c (√(y / γ₀)) * (2 * γ₀ * √(y / γ₀))⁻¹ =
      (a * y ^ (a / 2 - 1) / (4 * (γ₀ * c ^ 2) ^ (a / 2))) *
        Real.exp (a ^ 2 * (v : ℝ) / 2 - a * m) *
        TauCeti.Real.erfc
          ((Real.log (y / (γ₀ * c ^ 2)) / 2 - m + a * (v : ℝ)) / √(2 * (v : ℝ))) := by
  set z : ℝ := √(y / γ₀)
  have hz : 0 < z := Real.sqrt_pos.mpr (div_pos hy hγ)
  rw [logNormalPowerPDFReal_of_pos m hv ha hc hz]
  have hlog : Real.log (z / c) = Real.log (y / (γ₀ * c ^ 2)) / 2 := by
    have hsq : y / (γ₀ * c ^ 2) = (z / c) ^ 2 := by
      rw [div_pow, Real.sq_sqrt (div_nonneg hy.le hγ.le)]
      ring
    rw [hsq, Real.log_pow]
    ring
  have hpref : (a * z ^ (a - 1) / (2 * c ^ a)) * (2 * γ₀ * z)⁻¹ =
      a * y ^ (a / 2 - 1) / (4 * (γ₀ * c ^ 2) ^ (a / 2)) := by
    have hz_pow : z ^ (a - 1) * z⁻¹ = (y / γ₀) ^ (a / 2 - 1) := by
      calc
        z ^ (a - 1) * z⁻¹ = z ^ (a - 1) * z ^ (-1 : ℝ) := by rw [Real.rpow_neg_one]
        _ = z ^ (a - 2) := by rw [← Real.rpow_add hz, show a - 1 + -1 = a - 2 by ring]
        _ = ((y / γ₀) ^ (1 / 2 : ℝ)) ^ (a - 2) := by
          rw [show z = (y / γ₀) ^ (1 / 2 : ℝ) from Real.sqrt_eq_rpow _]
        _ = (y / γ₀) ^ (a / 2 - 1) := by
          rw [← Real.rpow_mul (div_nonneg hy.le hγ.le),
            show (1 / 2 : ℝ) * (a - 2) = a / 2 - 1 by ring]
    have hdiv_pow : (y / γ₀) ^ (a / 2 - 1) = y ^ (a / 2 - 1) / (γ₀ ^ (a / 2) * γ₀⁻¹) := by
      rw [Real.div_rpow hy.le hγ.le, show a / 2 - 1 = a / 2 + -1 by ring,
        Real.rpow_add hγ, Real.rpow_neg_one]
    have hdenom : (γ₀ * c ^ 2) ^ (a / 2) = γ₀ ^ (a / 2) * c ^ a := by
      rw [Real.mul_rpow hγ.le (sq_nonneg c), ← Real.rpow_natCast c 2,
        ← Real.rpow_mul hc.le, show ((2 : ℕ) : ℝ) * (a / 2) = a by norm_num; ring]
    calc
      (a * z ^ (a - 1) / (2 * c ^ a)) * (2 * γ₀ * z)⁻¹
          = (a / (4 * γ₀ * c ^ a)) * (z ^ (a - 1) * z⁻¹) := by ring
      _ = (a / (4 * γ₀ * c ^ a)) * (y ^ (a / 2 - 1) / (γ₀ ^ (a / 2) * γ₀⁻¹)) := by
        rw [hz_pow, hdiv_pow]
      _ = a * y ^ (a / 2 - 1) / (4 * (γ₀ ^ (a / 2) * c ^ a)) := by
        field_simp [hγ.ne', (Real.rpow_pos_of_pos hγ (a / 2)).ne',
          (Real.rpow_pos_of_pos hc a).ne']
      _ = a * y ^ (a / 2 - 1) / (4 * (γ₀ * c ^ 2) ^ (a / 2)) := by rw [hdenom]
  rw [hlog]
  calc
    (a * z ^ (a - 1) / (2 * c ^ a)) * Real.exp (a ^ 2 * (v : ℝ) / 2 - a * m) *
        TauCeti.Real.erfc
          ((Real.log (y / (γ₀ * c ^ 2)) / 2 - m + a * (v : ℝ)) / √(2 * (v : ℝ))) *
        (2 * γ₀ * z)⁻¹
        = ((a * z ^ (a - 1) / (2 * c ^ a)) * (2 * γ₀ * z)⁻¹) *
            Real.exp (a ^ 2 * (v : ℝ) / 2 - a * m) *
            TauCeti.Real.erfc
              ((Real.log (y / (γ₀ * c ^ 2)) / 2 - m + a * (v : ℝ)) / √(2 * (v : ℝ))) := by ring
    _ = (a * y ^ (a / 2 - 1) / (4 * (γ₀ * c ^ 2) ^ (a / 2))) *
          Real.exp (a ^ 2 * (v : ℝ) / 2 - a * m) *
          TauCeti.Real.erfc
            ((Real.log (y / (γ₀ * c ^ 2)) / 2 - m + a * (v : ℝ)) / √(2 * (v : ℝ))) := by
        rw [hpref]

private lemma sqrt_two_mul_four_coe (v : ℝ≥0) :
    √(2 * (((4 : ℝ≥0) * v : ℝ≥0) : ℝ)) = 2 * √(2 * (v : ℝ)) := by
  have h4v : (2 : ℝ) * (((4 : ℝ≥0) * v : ℝ≥0) : ℝ) = 2 ^ 2 * (2 * (v : ℝ)) := by
    push_cast; ring
  rw [h4v, Real.sqrt_mul (sq_nonneg 2), Real.sqrt_sq zero_le_two]

private lemma sqrt_four_coe (v : ℝ≥0) :
    √((((4 : ℝ≥0) * v : ℝ≥0) : ℝ)) = 2 * √(v : ℝ) := by
  have h4v : (((4 : ℝ≥0) * v : ℝ≥0) : ℝ) = 2 ^ 2 * (v : ℝ) := by push_cast; ring
  rw [h4v, Real.sqrt_mul (sq_nonneg 2), Real.sqrt_sq zero_le_two]

private lemma logNormalPowerPDFReal_sq_params (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) {a c γ₀ : ℝ}
    (ha : 0 < a) (hc : 0 < c) (hγ : 0 < γ₀) (y : ℝ) :
    logNormalPowerPDFReal (2 * m) (4 * v) (a / 2) (γ₀ * c ^ 2) y =
      if 0 < y then
        (a * y ^ (a / 2 - 1) / (4 * (γ₀ * c ^ 2) ^ (a / 2))) *
          Real.exp (a ^ 2 * (v : ℝ) / 2 - a * m) *
          TauCeti.Real.erfc
            ((Real.log (y / (γ₀ * c ^ 2)) / 2 - m + a * (v : ℝ)) / √(2 * (v : ℝ)))
      else 0 := by
  have hv4 : (4 : ℝ≥0) * v ≠ 0 := mul_ne_zero (by norm_num) hv
  by_cases hy : 0 < y
  · rw [ite_eq_left hy,
      logNormalPowerPDFReal_of_pos (2 * m) hv4 (half_pos ha) (mul_pos hγ (sq_pos_of_pos hc)) hy,
      sqrt_two_mul_four_coe,
      show a / 2 * y ^ (a / 2 - 1) / (2 * (γ₀ * c ^ 2) ^ (a / 2)) =
        a * y ^ (a / 2 - 1) / (4 * (γ₀ * c ^ 2) ^ (a / 2)) by ring,
      show (a / 2) ^ 2 * (((4 : ℝ≥0) * v : ℝ≥0) : ℝ) / 2 - a / 2 * (2 * m) =
        a ^ 2 * (v : ℝ) / 2 - a * m by push_cast; ring,
      show (Real.log (y / (γ₀ * c ^ 2)) - 2 * m + a / 2 * (((4 : ℝ≥0) * v : ℝ≥0) : ℝ)) /
          (2 * √(2 * (v : ℝ))) =
        (Real.log (y / (γ₀ * c ^ 2)) / 2 - m + a * (v : ℝ)) / √(2 * (v : ℝ)) by
        push_cast; ring]
  · rw [ite_eq_right hy, logNormalPowerPDFReal_of_nonpos _ _ _ _ (not_lt.mp hy)]

/-- Parameter-closure identity under `z ↦ γ₀ * z ^ 2` for `0 < c` and `0 < γ₀`: pushing
`logNormalPowerMeasure m v a c` forward by `z ↦ γ₀ * z ^ 2` produces
`logNormalPowerMeasure (2 * m) (4 * v) (a / 2) (γ₀ * c ^ 2)`. -/
theorem map_const_mul_sq_logNormalPowerMeasure (m : ℝ) (v : ℝ≥0) (a : ℝ) {c γ₀ : ℝ}
    (hc : 0 < c) (hγ : 0 < γ₀) :
    (logNormalPowerMeasure m v a c).map (fun z ↦ γ₀ * z ^ 2) =
      logNormalPowerMeasure (2 * m) (4 * v) (a / 2) (γ₀ * c ^ 2) := by
  by_cases hvalid : v ≠ 0 ∧ 0 < a
  · rcases hvalid with ⟨hv, ha⟩
    have hf_neg : ∀ z < 0, logNormalPowerPDFReal m v a c z = 0 :=
      fun z hz ↦ logNormalPowerPDFReal_of_nonpos m v a c hz.le
    have hg_inv : ∀ z > 0, 0 < γ₀ * z ^ 2 ∧ √((γ₀ * z ^ 2) / γ₀) = z := fun z hz ↦
      ⟨mul_pos hγ (sq_pos_of_pos hz), by rw [mul_div_cancel_left₀ _ hγ.ne', Real.sqrt_sq hz.le]⟩
    have hh_inv : ∀ y > 0, 0 < √(y / γ₀) ∧ γ₀ * √(y / γ₀) ^ 2 = y := fun y hy ↦
      ⟨Real.sqrt_pos.mpr (div_pos hy hγ),
        by rw [Real.sq_sqrt (div_nonneg hy.le hγ.le), mul_div_cancel₀ _ hγ.ne']⟩
    have hh_deriv : ∀ y > 0,
        HasDerivAt (fun s : ℝ ↦ √(s / γ₀)) (2 * γ₀ * √(y / γ₀))⁻¹ y := fun y hy ↦ by
      have hdiv : HasDerivAt (fun s : ℝ ↦ s / γ₀) (1 / γ₀) y := by
        simpa only [one_div] using (hasDerivAt_id' y).div_const γ₀
      refine (HasDerivAt.sqrt hdiv (div_pos hy hγ).ne').congr_deriv ?_
      ring
    have hmap := map_withDensity_eq_withDensity_of_hasDerivAt_nonneg_Ioi
      (f := logNormalPowerPDFReal m v a c) (g := fun z ↦ γ₀ * z ^ 2)
      (h := fun y ↦ √(y / γ₀)) (h' := fun y ↦ (2 * γ₀ * √(y / γ₀))⁻¹)
      (by fun_prop) hg_inv hh_inv hh_deriv (fun _ _ ↦ by positivity) hf_neg
    rw [logNormalPowerMeasure_def, logNormalPowerMeasure_def,
      funext (logNormalPowerPDF_eq_ofReal m v a c),
      funext (logNormalPowerPDF_eq_ofReal (2 * m) (4 * v) (a / 2) (γ₀ * c ^ 2)), hmap]
    congr 1; funext y; congr 1
    rw [logNormalPowerPDFReal_sq_params m hv ha hc hγ y]
    by_cases hy : 0 < y
    · rw [ite_eq_left hy, ite_eq_left hy, logNormalPowerPDFReal_sq_rescale hv ha hc hγ hy]
    · rw [ite_eq_right hy, ite_eq_right hy]
  · have hnot1 : ¬ (v ≠ 0 ∧ 0 < a ∧ 0 < c) := fun h ↦ hvalid ⟨h.1, h.2.1⟩
    have hnot2 : ¬ ((4 : ℝ≥0) * v ≠ 0 ∧ 0 < a / 2 ∧ 0 < γ₀ * c ^ 2) := fun h ↦
      hvalid ⟨fun hv0 ↦ by simp [hv0] at h, by linarith [h.2.1]⟩
    rw [logNormalPowerMeasure_of_not_pos m hnot1, logNormalPowerMeasure_of_not_pos _ hnot2,
      Measure.map_zero]

/-- Explicit Lebesgue density presentation of `(logNormalPowerMeasure m v a c).map`
`(fun z ↦ γ₀ * z ^ 2)` for `v ≠ 0`, `0 < a`, `0 < c`, and `0 < γ₀`. -/
theorem map_const_mul_sq_logNormalPowerMeasure_eq_withDensity (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0)
    {a c γ₀ : ℝ} (ha : 0 < a) (hc : 0 < c) (hγ : 0 < γ₀) :
    (logNormalPowerMeasure m v a c).map (fun z ↦ γ₀ * z ^ 2) =
      volume.withDensity (fun y ↦ ENNReal.ofReal (if 0 < y then
        (a * y ^ (a / 2 - 1) / (4 * (γ₀ * c ^ 2) ^ (a / 2))) *
          Real.exp (a ^ 2 * (v : ℝ) / 2 - a * m) *
          TauCeti.Real.erfc
            ((Real.log (y / (γ₀ * c ^ 2)) / 2 - m + a * (v : ℝ)) / √(2 * (v : ℝ)))
      else 0)) := by
  rw [map_const_mul_sq_logNormalPowerMeasure m v a hc hγ, logNormalPowerMeasure_def,
    funext (logNormalPowerPDF_eq_ofReal (2 * m) (4 * v) (a / 2) (γ₀ * c ^ 2))]
  congr 1; funext y; congr 1
  exact logNormalPowerPDFReal_sq_params m hv ha hc hγ y

/-- Exact closed-form CDF of `(logNormalPowerMeasure m v a c).map (fun z ↦ γ₀ * z ^ 2)` for
`v ≠ 0`, `0 < a`, `0 < c`, `0 < γ₀`, and `0 < y`. -/
theorem cdf_map_const_mul_sq_logNormalPowerMeasure (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) {a c γ₀ : ℝ}
    (ha : 0 < a) (hc : 0 < c) (hγ : 0 < γ₀) {y : ℝ} (hy : 0 < y) :
    cdf ((logNormalPowerMeasure m v a c).map (fun z ↦ γ₀ * z ^ 2)) y =
      (1 / 2) * Real.exp (a ^ 2 * (v : ℝ) / 2 - a * m) *
        ((y / (γ₀ * c ^ 2)) ^ (a / 2) *
          TauCeti.Real.erfc
            ((Real.log (y / (γ₀ * c ^ 2)) / 2 - m + a * (v : ℝ)) / √(2 * (v : ℝ)))) +
        cdf (gaussianReal 0 1) ((Real.log (y / (γ₀ * c ^ 2)) / 2 - m) / √(v : ℝ)) := by
  have hv4 : (4 : ℝ≥0) * v ≠ 0 := mul_ne_zero (by norm_num) hv
  rw [map_const_mul_sq_logNormalPowerMeasure m v a hc hγ,
    cdf_logNormalPowerMeasure_eq (2 * m) hv4 (half_pos ha) (mul_pos hγ (sq_pos_of_pos hc)) hy,
    sqrt_two_mul_four_coe, sqrt_four_coe,
    show (a / 2) ^ 2 * (((4 : ℝ≥0) * v : ℝ≥0) : ℝ) / 2 - a / 2 * (2 * m) =
      a ^ 2 * (v : ℝ) / 2 - a * m by push_cast; ring,
    show (Real.log (y / (γ₀ * c ^ 2)) - 2 * m + a / 2 * (((4 : ℝ≥0) * v : ℝ≥0) : ℝ)) /
        (2 * √(2 * (v : ℝ))) =
      (Real.log (y / (γ₀ * c ^ 2)) / 2 - m + a * (v : ℝ)) / √(2 * (v : ℝ)) by
      push_cast; ring,
    show (Real.log (y / (γ₀ * c ^ 2)) - 2 * m) / (2 * √(v : ℝ)) =
      (Real.log (y / (γ₀ * c ^ 2)) / 2 - m) / √(v : ℝ) by ring]

/-- Unit-mean log-normal specialization of `cdf_map_const_mul_sq_logNormalPowerMeasure` at
`m = -((v : ℝ) / 2)`. -/
theorem cdf_map_const_mul_sq_logNormalPowerMeasure_neg_half_var {v : ℝ≥0} (hv : v ≠ 0)
    {a c γ₀ : ℝ} (ha : 0 < a) (hc : 0 < c) (hγ : 0 < γ₀) {y : ℝ} (hy : 0 < y) :
    cdf ((logNormalPowerMeasure (-((v : ℝ) / 2)) v a c).map (fun z ↦ γ₀ * z ^ 2)) y =
      (1 / 2) * Real.exp (a * (a + 1) * (v : ℝ) / 2) *
        ((y / (γ₀ * c ^ 2)) ^ (a / 2) *
          TauCeti.Real.erfc
            ((Real.log (y / (γ₀ * c ^ 2)) / 2 + (a + 1 / 2) * (v : ℝ)) / √(2 * (v : ℝ)))) +
        cdf (gaussianReal 0 1) ((Real.log (y / (γ₀ * c ^ 2)) / 2 + (v : ℝ) / 2) / √(v : ℝ)) := by
  rw [cdf_map_const_mul_sq_logNormalPowerMeasure (-((v : ℝ) / 2)) hv ha hc hγ hy,
    show a ^ 2 * (v : ℝ) / 2 - a * -((v : ℝ) / 2) = a * (a + 1) * (v : ℝ) / 2 by ring,
    show (Real.log (y / (γ₀ * c ^ 2)) / 2 - -((v : ℝ) / 2) + a * (v : ℝ)) / √(2 * (v : ℝ)) =
      (Real.log (y / (γ₀ * c ^ 2)) / 2 + (a + 1 / 2) * (v : ℝ)) / √(2 * (v : ℝ)) by ring,
    show (Real.log (y / (γ₀ * c ^ 2)) / 2 - -((v : ℝ) / 2)) / √(v : ℝ) =
      (Real.log (y / (γ₀ * c ^ 2)) / 2 + (v : ℝ) / 2) / √(v : ℝ) by ring]

/-! #### Active Non-Vacuity and Sharpness Witnesses -/

/-- At unit shape `a = 1` and `0 < u₀`, `boundedPowerMeasure 1 u₀` coincides with
`TauCeti.Probability.uniformMeasure 0 u₀`. -/
theorem boundedPowerMeasure_one_eq_uniformMeasure {u₀ : ℝ} (hu : 0 < u₀) :
    boundedPowerMeasure 1 u₀ = TauCeti.Probability.uniformMeasure 0 u₀ := by
  have _ := isProbabilityMeasure_boundedPowerMeasure one_pos hu
  have _ := TauCeti.Probability.isProbabilityMeasure_uniformMeasure hu
  apply Measure.eq_of_cdf
  ext x
  rw [cdf_boundedPowerMeasure_eq one_pos hu x, TauCeti.Probability.cdf_uniformMeasure hu]
  by_cases hx0 : x ≤ 0
  · rw [ite_eq_left hx0, ite_eq_left hx0]
  · push Not at hx0
    rw [ite_eq_right hx0.not_ge, ite_eq_right hx0.not_ge]
    by_cases hxu : u₀ ≤ x
    · rw [ite_eq_left hxu, ite_eq_left hxu]
    · push Not at hxu
      rw [ite_eq_right hxu.not_ge, ite_eq_right hxu.not_ge]
      simp

/-- Active non-vacuity witness for `boundedPowerMeasure`: at `a = 2, u₀ = 3`, it is a probability
measure with `cdf (boundedPowerMeasure 2 3) (3 / 2) = 1 / 4`, `cdf (boundedPowerMeasure 2 3) 4 = 1`,
and mean `2`. -/
theorem witness_boundedPowerMeasure_two_three :
    IsProbabilityMeasure (boundedPowerMeasure 2 3) ∧
      cdf (boundedPowerMeasure 2 3) (3 / 2) = 1 / 4 ∧
      cdf (boundedPowerMeasure 2 3) 4 = 1 ∧
      ∫ x, x ∂boundedPowerMeasure 2 3 = 2 := by
  refine ⟨isProbabilityMeasure_boundedPowerMeasure (by norm_num) (by norm_num), ?_, ?_, ?_⟩
  · rw [cdf_boundedPowerMeasure_eq (by norm_num) (by norm_num) (3 / 2)]
    norm_num
  · rw [cdf_boundedPowerMeasure_eq (by norm_num) (by norm_num) 4]
    norm_num
  · rw [integral_id_boundedPowerMeasure (by norm_num) (by norm_num)]
    norm_num

/-- Sharpness witness for `boundedPowerMeasure`: at nonpositive shape `a = 0`,
`boundedPowerMeasure 0 1` is not a probability measure. -/
theorem not_isProbabilityMeasure_boundedPowerMeasure_zero_shape :
    ¬ IsProbabilityMeasure (boundedPowerMeasure 0 1) := by
  simp

/-- Sharpness witness for `boundedPowerMeasure`: at nonpositive upper bound `u₀ = 0`,
`boundedPowerMeasure 1 0` is not a probability measure. -/
theorem not_isProbabilityMeasure_boundedPowerMeasure_zero_scale :
    ¬ IsProbabilityMeasure (boundedPowerMeasure 1 0) := by
  simp

/-- Active non-vacuity witness for `logNormalPowerMeasure`: at `m = -(1 / 2)`, `v = 1`, `a = 2`,
`c = 1`, `logNormalPowerMeasure` is a probability measure with a Lebesgue PDF, strictly positive
density at `z = 1`, and unit-mean log-normal factor. -/
theorem witness_logNormalPowerMeasure_active :
    IsProbabilityMeasure (logNormalPowerMeasure (-(1 / 2)) 1 2 1) ∧
      HasPDF (id : ℝ → ℝ) (logNormalPowerMeasure (-(1 / 2)) 1 2 1) volume ∧
      0 < logNormalPowerPDFReal (-(1 / 2)) 1 2 1 1 ∧
      ∫ t, t ∂TauCeti.Probability.logNormalMeasure (-(1 / 2 : ℝ)) 1 = 1 := by
  refine ⟨isProbabilityMeasure_logNormalPowerMeasure _ one_ne_zero two_pos one_pos,
    hasPDF_logNormalPowerMeasure _ 1 2 1,
    logNormalPowerPDFReal_pos _ one_ne_zero two_pos one_pos one_pos, ?_⟩
  simpa using integral_id_logNormalMeasure_neg_half_var 1

/-- Sharpness witness for `logNormalPowerMeasure`: at zero log-variance `v = 0`,
`logNormalPowerMeasure m 0 a c` is not a probability measure. -/
theorem not_isProbabilityMeasure_logNormalPowerMeasure_zero_var (m a c : ℝ) :
    ¬ IsProbabilityMeasure (logNormalPowerMeasure m 0 a c) := by
  simp

/-- Sharpness witness for `map_prod_logNormalPowerMeasure`: at `v = 0` (`0 < a`, `0 < c`), the
product pushforward is `boundedPowerMeasure a (Real.exp m * c)` (a probability measure), whereas
`logNormalPowerMeasure m 0 a c = 0`, so `hv : v ≠ 0` cannot be omitted. -/
theorem map_prod_logNormalMeasure_zero_var_ne_logNormalPowerMeasure (m : ℝ) {a c : ℝ}
    (ha : 0 < a) (hc : 0 < c) :
    ((TauCeti.Probability.logNormalMeasure m 0).prod (boundedPowerMeasure a c)).map
        (fun p ↦ p.1 * p.2) = boundedPowerMeasure a (Real.exp m * c) ∧
      ((TauCeti.Probability.logNormalMeasure m 0).prod (boundedPowerMeasure a c)).map
        (fun p ↦ p.1 * p.2) ≠ logNormalPowerMeasure m 0 a c := by
  have hmap : ((TauCeti.Probability.logNormalMeasure m 0).prod (boundedPowerMeasure a c)).map
      (fun p ↦ p.1 * p.2) = boundedPowerMeasure a (Real.exp m * c) := by
    have _ := isProbabilityMeasure_boundedPowerMeasure ha hc
    have _ := isProbabilityMeasure_boundedPowerMeasure ha (mul_pos (Real.exp_pos m) hc)
    rw [TauCeti.Probability.logNormalMeasure_zero_var, Measure.dirac_prod,
      Measure.map_map (by fun_prop) (by fun_prop)]
    apply Measure.eq_of_cdf
    ext x
    have hpos_ae : ∀ᵐ u ∂boundedPowerMeasure a c, 0 < u := ae_pos_boundedPowerMeasure a c
    have hmono : StrictMonoOn (fun u : ℝ ↦ Real.exp m * u) (Ioi 0) :=
      fun _ _ _ _ hlt ↦ mul_lt_mul_of_pos_left hlt (Real.exp_pos m)
    have hh_inv : ∀ y > 0, 0 < y / Real.exp m ∧ Real.exp m * (y / Real.exp m) = y :=
      fun y hy ↦ ⟨div_pos hy (Real.exp_pos m), mul_div_cancel₀ y (Real.exp_ne_zero m)⟩
    change cdf ((boundedPowerMeasure a c).map (fun u : ℝ ↦ Real.exp m * u)) x = _
    rw [cdf_map_of_strictMonoOn_Ioi_eq hpos_ae (by fun_prop) hmono hh_inv
        (fun u hu ↦ mul_pos (Real.exp_pos m) hu),
      cdf_boundedPowerMeasure_eq ha (mul_pos (Real.exp_pos m) hc) x]
    by_cases hx0 : x ≤ 0
    · rw [ite_eq_right hx0.not_gt, ite_eq_left hx0]
    · push Not at hx0
      rw [ite_eq_left hx0, ite_eq_right hx0.not_ge,
        cdf_boundedPowerMeasure_eq ha hc (x / Real.exp m),
        ite_eq_right (div_pos hx0 (Real.exp_pos m)).not_ge]
      by_cases hxc : Real.exp m * c ≤ x
      · have hcx : c ≤ x / Real.exp m := (le_div_iff₀' (Real.exp_pos m)).mpr hxc
        rw [ite_eq_left hcx, ite_eq_left hxc]
      · push Not at hxc
        have hcx : ¬ (c ≤ x / Real.exp m) :=
          fun h ↦ hxc.not_ge ((le_div_iff₀' (Real.exp_pos m)).mp h)
        rw [ite_eq_right hcx, ite_eq_right hxc.not_ge, div_div]
  refine ⟨hmap, fun heq ↦ ?_⟩
  rw [hmap, logNormalPowerMeasure_of_not_pos m (by simp)] at heq
  have hprob := isProbabilityMeasure_boundedPowerMeasure ha (mul_pos (Real.exp_pos m) hc)
  rw [heq] at hprob
  exact not_isProbabilityMeasure_zero hprob

end LogNormalPower

end ProbabilityTheory
