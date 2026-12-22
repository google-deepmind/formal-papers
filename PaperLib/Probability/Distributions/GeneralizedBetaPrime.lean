/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
public import TauCeti.Probability.Distributions.BetaPrime.Basic
public import TauCeti.Probability.Distributions.GeneralizedGamma.Basic
public import TauCeti.Probability.Distributions.LogLogistic.Basic

import PaperLib.Probability.Distributions.MonotonePushforward
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Probability.Cdf
import TauCeti.Probability.Distributions.BetaPrime.Gamma
import TauCeti.Probability.Distributions.BetaPrime.Moments

/-!
# The Generalized Beta-Prime Distribution

Reusable theory for the four-parameter generalized beta-prime distribution (also known as the
generalized beta distribution of the second kind, $\mathrm{GB2}(\alpha, \beta, p, q)$) on `ℝ`,
built on `Mathlib`, `TauCeti.Probability`, and
`PaperLib.Probability.Distributions.MonotonePushforward`:

1. **Law and basic properties**: `generalizedBetaPrimeMeasure α β p q`, defined for positive
   parameters `0 < α, 0 < β, 0 < p, 0 < q` as the pushforward of `betaPrimeMeasure α β` under
   `y ↦ q * y ^ p⁻¹` and `0` outside that range, with probability characterization, a.e. positivity,
   vanishing on `Iic 0` and `Iio 0`, and positive scale equivariance.
2. **Lebesgue density and atomlessness**: `generalizedBetaPrimePDFReal`, `generalizedBetaPrimePDF`,
   nonnegativity, measurability, `generalizedBetaPrimeMeasure_eq_withDensity`,
   `nullSingletonClass_generalizedBetaPrimeMeasure`, `HasPDF`/`pdf`, and Radon–Nikodym derivative.
3. **Cumulative distribution function**: closed-form `cdf_generalizedBetaPrimeMeasure_eq` and
   `cdf_generalizedBetaPrimeMeasure_eq_div_add` in terms of `TauCeti.regularizedIncompleteBeta`,
   together with continuity.
4. **Real-power moments and finite mean**: sharp integrability threshold
   `-(α * p) < r ∧ r < β * p`, exact real-power moments in beta-function form, and finite mean
   (iff `1 < β * p`) in both beta and Gamma forms.
5. **Distributional characterizations and special cases**: pushforward from `betaMeasure`,
   quotient of independent `generalizedGammaMeasure` variables with common shape-power `p`, and
   exact identifications with `fisherSnedecorMeasure`, `singhMaddalaMeasure` (Burr Type XII),
   `dagumMeasure` (Burr Type III), and `logLogisticMeasure`.
6. **Active witnesses**: exact evaluation `∫ x, x ∂generalizedBetaPrimeMeasure 1 2 2 1 = π / 4`
   and boundary sharpness `¬ Integrable id (generalizedBetaPrimeMeasure 1 (1/2) 2 1)`.

## Main declarations

- Law and scaling: `generalizedBetaPrimeMeasure`, `generalizedBetaPrimeMeasure_def`,
  `generalizedBetaPrimeMeasure_of_pos`, `generalizedBetaPrimeMeasure_of_not_pos`,
  `isProbabilityMeasure_generalizedBetaPrimeMeasure`,
  `isProbabilityMeasure_generalizedBetaPrimeMeasure_iff`,
  `ae_mem_Ioi_generalizedBetaPrimeMeasure`, `generalizedBetaPrimeMeasure_Iic_zero`,
  `generalizedBetaPrimeMeasure_Iio_zero`, `map_mul_generalizedBetaPrimeMeasure`.
- Density: `generalizedBetaPrimePDFReal`, `generalizedBetaPrimePDF`,
  `generalizedBetaPrimePDF_eq_ofReal`, `generalizedBetaPrimePDFReal_of_pos`,
  `generalizedBetaPrimePDFReal_of_nonpos`, `generalizedBetaPrimePDFReal_of_not_pos`,
  `generalizedBetaPrimePDFReal_nonneg`, `generalizedBetaPrimePDF_of_pos`,
  `generalizedBetaPrimePDF_of_nonpos`, `generalizedBetaPrimePDF_of_not_pos`,
  `toReal_generalizedBetaPrimePDF`, `measurable_generalizedBetaPrimePDFReal`,
  `measurable_generalizedBetaPrimePDF`, `generalizedBetaPrimeMeasure_eq_withDensity`,
  `nullSingletonClass_generalizedBetaPrimeMeasure`,
  `hasPDF_of_hasLaw_generalizedBetaPrimeMeasure`,
  `pdf_eq_generalizedBetaPrimePDF_of_hasLaw_generalizedBetaPrimeMeasure`,
  `rnDeriv_generalizedBetaPrimeMeasure`.
- CDF: `cdf_generalizedBetaPrimeMeasure_eq`, `cdf_generalizedBetaPrimeMeasure_eq_div_add`,
  `continuous_cdf_generalizedBetaPrimeMeasure`.
- Moments: `integrable_rpow_generalizedBetaPrimeMeasure_iff`,
  `integral_rpow_generalizedBetaPrimeMeasure`,
  `integrable_id_generalizedBetaPrimeMeasure_iff`,
  `integral_id_generalizedBetaPrimeMeasure`,
  `integral_id_generalizedBetaPrimeMeasure_eq_Gamma`.
- Characterizations and special cases: `generalizedBetaPrimeMeasure_eq_map_betaMeasure`,
  `hasLaw_generalizedBetaPrime_of_betaMeasure`, `map_div_generalizedGammaMeasure`,
  `hasLaw_div_generalizedGammaMeasure`, `generalizedBetaPrimeMeasure_eq_fisherSnedecorMeasure`,
  `singhMaddalaMeasure`, `singhMaddalaMeasure_def`, `isProbabilityMeasure_singhMaddalaMeasure`,
  `isProbabilityMeasure_singhMaddalaMeasure_iff`, `cdf_singhMaddalaMeasure_eq`,
  `integrable_id_singhMaddalaMeasure_iff`, `integral_id_singhMaddalaMeasure`,
  `integral_id_singhMaddalaMeasure_eq_Gamma`, `dagumMeasure`, `dagumMeasure_def`,
  `isProbabilityMeasure_dagumMeasure`, `isProbabilityMeasure_dagumMeasure_iff`,
  `cdf_dagumMeasure_eq`, `integrable_id_dagumMeasure_iff`, `integral_id_dagumMeasure`,
  `integral_id_dagumMeasure_eq_Gamma`,
  `generalizedBetaPrimeMeasure_one_one_eq_logLogisticMeasure`.
- Witnesses: `integral_id_generalizedBetaPrimeMeasure_witness`,
  `not_integrable_id_generalizedBetaPrimeMeasure_sharpness`.

## References

* Matthew LeDuc, *The Continuous Rank Probability Score of a Generalized Beta-Prime Distribution
  and Some Special Cases*, arXiv:2603.13622 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Real Set
open scoped ENNReal Topology

namespace ProbabilityTheory

variable {α β p q c r x z : ℝ}

/-! ### 1. Law and basic API -/

/-- The four-parameter generalized beta-prime law with shapes `α, β > 0`, power `p > 0`, and
scale `q > 0`, defined as the pushforward of `TauCeti.Probability.betaPrimeMeasure α β` under
`y ↦ q * y ^ p⁻¹`. Outside `(0, ∞)⁴` it is totalized to the zero measure. -/
def generalizedBetaPrimeMeasure (α β p q : ℝ) : Measure ℝ :=
  if 0 < α ∧ 0 < β ∧ 0 < p ∧ 0 < q then
    (TauCeti.Probability.betaPrimeMeasure α β).map (fun y ↦ q * y ^ p⁻¹)
  else 0

/-- Definitional unfolding of `generalizedBetaPrimeMeasure`. -/
theorem generalizedBetaPrimeMeasure_def (α β p q : ℝ) :
    generalizedBetaPrimeMeasure α β p q =
      if 0 < α ∧ 0 < β ∧ 0 < p ∧ 0 < q then
        (TauCeti.Probability.betaPrimeMeasure α β).map (fun y ↦ q * y ^ p⁻¹)
      else 0 := rfl

/-- At positive parameters, `generalizedBetaPrimeMeasure` is the power-scale pushforward of
`betaPrimeMeasure`. -/
theorem generalizedBetaPrimeMeasure_of_pos (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p) (hq : 0 < q) :
    generalizedBetaPrimeMeasure α β p q =
      (TauCeti.Probability.betaPrimeMeasure α β).map (fun y ↦ q * y ^ p⁻¹) := by
  rw [generalizedBetaPrimeMeasure_def, ite_eq_left ⟨hα, hβ, hp, hq⟩]

/-- Outside the positive orthant, `generalizedBetaPrimeMeasure` is the zero measure. -/
@[simp]
theorem generalizedBetaPrimeMeasure_of_not_pos (h : ¬ (0 < α ∧ 0 < β ∧ 0 < p ∧ 0 < q)) :
    generalizedBetaPrimeMeasure α β p q = 0 := by
  rw [generalizedBetaPrimeMeasure_def, ite_eq_right h]

/-- At positive parameters, `generalizedBetaPrimeMeasure α β p q` is a probability measure. -/
theorem isProbabilityMeasure_generalizedBetaPrimeMeasure (hα : 0 < α) (hβ : 0 < β)
    (hp : 0 < p) (hq : 0 < q) :
    IsProbabilityMeasure (generalizedBetaPrimeMeasure α β p q) := by
  let _ := TauCeti.Probability.isProbabilityMeasure_betaPrimeMeasure hα hβ
  rw [generalizedBetaPrimeMeasure_of_pos hα hβ hp hq]
  infer_instance

/-- Every totalized generalized beta-prime measure is finite. -/
instance isFiniteMeasure_generalizedBetaPrimeMeasure (α β p q : ℝ) :
    IsFiniteMeasure (generalizedBetaPrimeMeasure α β p q) := by
  by_cases h : 0 < α ∧ 0 < β ∧ 0 < p ∧ 0 < q
  · let _ := isProbabilityMeasure_generalizedBetaPrimeMeasure h.1 h.2.1 h.2.2.1 h.2.2.2
    infer_instance
  · rw [generalizedBetaPrimeMeasure_of_not_pos h]
    infer_instance

/-- `generalizedBetaPrimeMeasure α β p q` is a probability measure iff all four parameters are
strictly positive. -/
@[simp]
theorem isProbabilityMeasure_generalizedBetaPrimeMeasure_iff :
    IsProbabilityMeasure (generalizedBetaPrimeMeasure α β p q) ↔
      0 < α ∧ 0 < β ∧ 0 < p ∧ 0 < q := by
  refine ⟨fun h ↦ ?_, fun h ↦
    isProbabilityMeasure_generalizedBetaPrimeMeasure h.1 h.2.1 h.2.2.1 h.2.2.2⟩
  by_contra hnot
  rw [generalizedBetaPrimeMeasure_of_not_pos hnot] at h
  exact not_isProbabilityMeasure_zero h

/-- A generalized beta-prime measure is concentrated on `(0, ∞)` (vacuously at invalid
parameters). -/
theorem ae_mem_Ioi_generalizedBetaPrimeMeasure (α β p q : ℝ) :
    ∀ᵐ x ∂generalizedBetaPrimeMeasure α β p q, x ∈ Ioi 0 := by
  by_cases h : 0 < α ∧ 0 < β ∧ 0 < p ∧ 0 < q
  · rw [generalizedBetaPrimeMeasure_of_pos h.1 h.2.1 h.2.2.1 h.2.2.2]
    refine (ae_map_iff (by fun_prop) measurableSet_Ioi).2 ?_
    filter_upwards [TauCeti.Probability.ae_mem_Ioi_betaPrimeMeasure α β] with y hy
    exact mul_pos h.2.2.2 (Real.rpow_pos_of_pos hy _)
  · rw [generalizedBetaPrimeMeasure_of_not_pos h]
    simp

/-- A generalized beta-prime measure gives zero mass to `(-∞, 0]`. -/
@[simp]
theorem generalizedBetaPrimeMeasure_Iic_zero (α β p q : ℝ) :
    generalizedBetaPrimeMeasure α β p q (Iic 0) = 0 :=
  measure_mono_null (fun _ hx ↦ not_lt.mpr (mem_Iic.mp hx))
    (ae_iff.mp (ae_mem_Ioi_generalizedBetaPrimeMeasure α β p q))

/-- A generalized beta-prime measure gives zero mass to `(-∞, 0)`. -/
@[simp]
theorem generalizedBetaPrimeMeasure_Iio_zero (α β p q : ℝ) :
    generalizedBetaPrimeMeasure α β p q (Iio 0) = 0 :=
  measure_mono_null Iio_subset_Iic_self (generalizedBetaPrimeMeasure_Iic_zero α β p q)

/-- Positive scaling multiplies the scale parameter `q` by `c`, including at invalid parameters. -/
theorem map_mul_generalizedBetaPrimeMeasure (hc : 0 < c) (α β p q : ℝ) :
    (generalizedBetaPrimeMeasure α β p q).map (c * ·) =
      generalizedBetaPrimeMeasure α β p (c * q) := by
  by_cases h : 0 < α ∧ 0 < β ∧ 0 < p ∧ 0 < q
  · rw [generalizedBetaPrimeMeasure_of_pos h.1 h.2.1 h.2.2.1 h.2.2.2,
      generalizedBetaPrimeMeasure_of_pos h.1 h.2.1 h.2.2.1 (mul_pos hc h.2.2.2),
      Measure.map_map (by fun_prop) (by fun_prop)]
    congr 1
    funext y
    simp only [Function.comp_apply]
    ring
  · have h' : ¬ (0 < α ∧ 0 < β ∧ 0 < p ∧ 0 < c * q) := by
      simpa only [mul_pos_iff_of_pos_left hc] using h
    rw [generalizedBetaPrimeMeasure_of_not_pos h, generalizedBetaPrimeMeasure_of_not_pos h',
      Measure.map_zero]

/-! ### 2. PDF and density API -/

/-- Real-valued Lebesgue density of the generalized beta-prime distribution, vanishing outside
`0 < α, 0 < β, 0 < p, 0 < q, 0 < z`. -/
def generalizedBetaPrimePDFReal (α β p q z : ℝ) : ℝ :=
  if 0 < α ∧ 0 < β ∧ 0 < p ∧ 0 < q ∧ 0 < z then
    (p / (q * beta α β)) * (z / q) ^ (α * p - 1) / (1 + (z / q) ^ p) ^ (α + β)
  else 0

/-- Extended-nonnegative Lebesgue density of the generalized beta-prime distribution. -/
def generalizedBetaPrimePDF (α β p q z : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (generalizedBetaPrimePDFReal α β p q z)

/-- The `ℝ≥0∞`-valued density is `ENNReal.ofReal` of `generalizedBetaPrimePDFReal`. -/
theorem generalizedBetaPrimePDF_eq_ofReal (α β p q z : ℝ) :
    generalizedBetaPrimePDF α β p q z = ENNReal.ofReal (generalizedBetaPrimePDFReal α β p q z) :=
  rfl

/-- Closed-form formula for `generalizedBetaPrimePDFReal` at positive parameters and `0 < z`. -/
@[simp]
theorem generalizedBetaPrimePDFReal_of_pos (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p)
    (hq : 0 < q) (hz : 0 < z) :
    generalizedBetaPrimePDFReal α β p q z =
      (p / (q * beta α β)) * (z / q) ^ (α * p - 1) / (1 + (z / q) ^ p) ^ (α + β) := by
  rw [generalizedBetaPrimePDFReal, ite_eq_left ⟨hα, hβ, hp, hq, hz⟩]

/-- `generalizedBetaPrimePDFReal` vanishes for `z ≤ 0`. -/
@[simp]
theorem generalizedBetaPrimePDFReal_of_nonpos (hz : z ≤ 0) (α β p q : ℝ) :
    generalizedBetaPrimePDFReal α β p q z = 0 := by
  rw [generalizedBetaPrimePDFReal, ite_eq_right fun h ↦ hz.not_gt h.2.2.2.2]

/-- `generalizedBetaPrimePDFReal` vanishes outside the positive parameter orthant. -/
@[simp]
theorem generalizedBetaPrimePDFReal_of_not_pos (h : ¬ (0 < α ∧ 0 < β ∧ 0 < p ∧ 0 < q))
    (z : ℝ) :
    generalizedBetaPrimePDFReal α β p q z = 0 := by
  rw [generalizedBetaPrimePDFReal, ite_eq_right fun hz ↦ h ⟨hz.1, hz.2.1, hz.2.2.1, hz.2.2.2.1⟩]

/-- `generalizedBetaPrimePDFReal` is everywhere nonnegative. -/
theorem generalizedBetaPrimePDFReal_nonneg (α β p q z : ℝ) :
    0 ≤ generalizedBetaPrimePDFReal α β p q z := by
  rw [generalizedBetaPrimePDFReal]
  split_ifs with h
  · obtain ⟨hα, hβ, hp, hq, hz⟩ := h
    have hbeta : 0 < beta α β := beta_pos hα hβ
    have hzq : 0 < z / q := div_pos hz hq
    have hden : 0 < 1 + (z / q) ^ p := by positivity
    positivity
  · exact le_rfl

/-- `generalizedBetaPrimePDF` agrees with `ENNReal.ofReal` of the closed-form formula at positive
parameters and `0 < z`. -/
@[simp]
theorem generalizedBetaPrimePDF_of_pos (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p) (hq : 0 < q)
    (hz : 0 < z) :
    generalizedBetaPrimePDF α β p q z = ENNReal.ofReal
      ((p / (q * beta α β)) * (z / q) ^ (α * p - 1) / (1 + (z / q) ^ p) ^ (α + β)) := by
  rw [generalizedBetaPrimePDF_eq_ofReal, generalizedBetaPrimePDFReal_of_pos hα hβ hp hq hz]

/-- `generalizedBetaPrimePDF` vanishes for `z ≤ 0`. -/
@[simp]
theorem generalizedBetaPrimePDF_of_nonpos (hz : z ≤ 0) (α β p q : ℝ) :
    generalizedBetaPrimePDF α β p q z = 0 := by
  rw [generalizedBetaPrimePDF_eq_ofReal, generalizedBetaPrimePDFReal_of_nonpos hz,
    ENNReal.ofReal_zero]

/-- `generalizedBetaPrimePDF` vanishes outside the positive parameter orthant. -/
@[simp]
theorem generalizedBetaPrimePDF_of_not_pos (h : ¬ (0 < α ∧ 0 < β ∧ 0 < p ∧ 0 < q)) (z : ℝ) :
    generalizedBetaPrimePDF α β p q z = 0 := by
  rw [generalizedBetaPrimePDF_eq_ofReal, generalizedBetaPrimePDFReal_of_not_pos h,
    ENNReal.ofReal_zero]

/-- Converting `generalizedBetaPrimePDF` to `ℝ` recovers `generalizedBetaPrimePDFReal`. -/
@[simp]
theorem toReal_generalizedBetaPrimePDF (α β p q z : ℝ) :
    (generalizedBetaPrimePDF α β p q z).toReal = generalizedBetaPrimePDFReal α β p q z :=
  ENNReal.toReal_ofReal (generalizedBetaPrimePDFReal_nonneg α β p q z)

/-- `generalizedBetaPrimePDFReal α β p q` is Borel measurable. -/
@[fun_prop]
theorem measurable_generalizedBetaPrimePDFReal (α β p q : ℝ) :
    Measurable (generalizedBetaPrimePDFReal α β p q) := by
  by_cases h : 0 < α ∧ 0 < β ∧ 0 < p ∧ 0 < q
  · have hfun : generalizedBetaPrimePDFReal α β p q = fun z ↦
        if 0 < z then
          (p / (q * beta α β)) * (z / q) ^ (α * p - 1) / (1 + (z / q) ^ p) ^ (α + β)
        else 0 := by
      ext z
      by_cases hz : 0 < z
      · rw [generalizedBetaPrimePDFReal_of_pos h.1 h.2.1 h.2.2.1 h.2.2.2 hz, ite_eq_left hz]
      · rw [generalizedBetaPrimePDFReal_of_nonpos (not_lt.mp hz), ite_eq_right hz]
    rw [hfun]
    exact Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const
  · have hfun : generalizedBetaPrimePDFReal α β p q = fun _ ↦ 0 := by
      ext z
      exact generalizedBetaPrimePDFReal_of_not_pos h z
    rw [hfun]
    exact measurable_const

/-- `generalizedBetaPrimePDF α β p q` is Borel measurable. -/
@[fun_prop]
theorem measurable_generalizedBetaPrimePDF (α β p q : ℝ) :
    Measurable (generalizedBetaPrimePDF α β p q) :=
  (measurable_generalizedBetaPrimePDFReal α β p q).ennreal_ofReal

private lemma gb2_inv_right (hp : 0 < p) (hq : 0 < q) :
    ∀ y > (0 : ℝ), 0 < q * y ^ p⁻¹ ∧ ((q * y ^ p⁻¹) / q) ^ p = y := fun y hy ↦
  ⟨mul_pos hq (Real.rpow_pos_of_pos hy _), by
    rw [mul_div_cancel_left₀ _ hq.ne', Real.rpow_inv_rpow hy.le hp.ne']⟩

private lemma gb2_inv_left (hp : 0 < p) (hq : 0 < q) :
    ∀ z > (0 : ℝ), 0 < (z / q) ^ p ∧ q * ((z / q) ^ p) ^ p⁻¹ = z := fun z hz ↦
  ⟨Real.rpow_pos_of_pos (div_pos hz hq) _, by
    rw [Real.rpow_rpow_inv (div_pos hz hq).le hp.ne', mul_div_cancel₀ _ hq.ne']⟩

private lemma gb2_density_jacobian (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p) (hq : 0 < q)
    {z : ℝ} (hz : 0 < z) :
    TauCeti.Probability.betaPrimePDFReal α β ((z / q) ^ p) * ((p / q) * (z / q) ^ (p - 1)) =
      generalizedBetaPrimePDFReal α β p q z := by
  have hu : 0 < z / q := div_pos hz hq
  have hup : 0 < (z / q) ^ p := Real.rpow_pos_of_pos hu p
  have h1up : 0 < 1 + (z / q) ^ p := by linarith
  rw [TauCeti.Probability.betaPrimePDFReal_of_pos hα hβ hup,
    generalizedBetaPrimePDFReal_of_pos hα hβ hp hq hz, ← Real.rpow_mul hu.le]
  have hpow : (z / q) ^ (p * (α - 1)) * (z / q) ^ (p - 1) = (z / q) ^ (α * p - 1) := by
    rw [← Real.rpow_add hu]
    congr 1
    ring
  have hden : (1 + (z / q) ^ p) ^ (-α - β) = ((1 + (z / q) ^ p) ^ (α + β))⁻¹ := by
    rw [show -α - β = -(α + β) by ring, Real.rpow_neg h1up.le]
  rw [hden]
  calc
    (z / q) ^ (p * (α - 1)) * ((1 + (z / q) ^ p) ^ (α + β))⁻¹ / beta α β *
          ((p / q) * (z / q) ^ (p - 1))
        = (p / (q * beta α β)) *
            ((z / q) ^ (p * (α - 1)) * (z / q) ^ (p - 1)) / (1 + (z / q) ^ p) ^ (α + β) := by
          ring
    _ = (p / (q * beta α β)) * (z / q) ^ (α * p - 1) / (1 + (z / q) ^ p) ^ (α + β) := by
          rw [hpow]

/-- `generalizedBetaPrimeMeasure α β p q` equals
`volume.withDensity (generalizedBetaPrimePDF α β p q)` at every parameter tuple. -/
theorem generalizedBetaPrimeMeasure_eq_withDensity (α β p q : ℝ) :
    generalizedBetaPrimeMeasure α β p q = volume.withDensity (generalizedBetaPrimePDF α β p q) := by
  by_cases h : 0 < α ∧ 0 < β ∧ 0 < p ∧ 0 < q
  · obtain ⟨hα, hβ, hp, hq⟩ := h
    have hh_deriv : ∀ z > (0 : ℝ),
        HasDerivAt (fun t : ℝ ↦ (t / q) ^ p) ((p / q) * (z / q) ^ (p - 1)) z := by
      intro z hz
      have hd := (Real.hasDerivAt_rpow_const (p := p)
        (Or.inl (div_pos hz hq).ne')).comp z ((hasDerivAt_id z).div_const q)
      refine hd.congr_deriv ?_
      ring
    have hmap := map_withDensity_eq_withDensity_of_hasDerivAt_nonneg_Ioi
      (f := TauCeti.Probability.betaPrimePDFReal α β)
      (g := fun y : ℝ ↦ q * y ^ p⁻¹) (h := fun z : ℝ ↦ (z / q) ^ p)
      (h' := fun z : ℝ ↦ (p / q) * (z / q) ^ (p - 1))
      (by fun_prop) (gb2_inv_right hp hq) (gb2_inv_left hp hq) hh_deriv
      (fun z hz ↦ by have hzq : 0 < z / q := div_pos hz hq; positivity)
      (fun x hx ↦ TauCeti.Probability.betaPrimePDFReal_of_nonpos hx.le α β)
    have hpdf_bp : (fun x ↦ ENNReal.ofReal (TauCeti.Probability.betaPrimePDFReal α β x)) =
        TauCeti.Probability.betaPrimePDF α β := by
      funext x
      exact (TauCeti.Probability.betaPrimePDF_eq_ofReal α β x).symm
    rw [generalizedBetaPrimeMeasure_of_pos hα hβ hp hq,
      TauCeti.Probability.betaPrimeMeasure_eq_withDensity, ← hpdf_bp, hmap]
    congr 1
    funext z
    rw [generalizedBetaPrimePDF_eq_ofReal]
    by_cases hz : 0 < z
    · rw [ite_eq_left hz, gb2_density_jacobian hα hβ hp hq hz]
    · rw [ite_eq_right hz, generalizedBetaPrimePDFReal_of_nonpos (not_lt.mp hz)]
  · have hpdf : generalizedBetaPrimePDF α β p q = 0 := by
      funext z
      rw [generalizedBetaPrimePDF_of_not_pos h, Pi.zero_apply]
    rw [generalizedBetaPrimeMeasure_of_not_pos h, hpdf, withDensity_zero]

/-- Generalized beta-prime measures have null singletons at all parameters. -/
instance nullSingletonClass_generalizedBetaPrimeMeasure (α β p q : ℝ) :
    NullSingletonClass (generalizedBetaPrimeMeasure α β p q) := by
  rw [generalizedBetaPrimeMeasure_eq_withDensity]
  infer_instance

section DensityCorollaries

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}

/-- A random variable with a generalized beta-prime law has a Lebesgue density. -/
theorem hasPDF_of_hasLaw_generalizedBetaPrimeMeasure
    (hX : HasLaw X (generalizedBetaPrimeMeasure α β p q) P) :
    HasPDF X P volume :=
  HasLaw.hasPDF (by rwa [generalizedBetaPrimeMeasure_eq_withDensity] at hX)
    (measurable_generalizedBetaPrimePDF α β p q).aemeasurable

/-- The Lebesgue density of a generalized beta-prime random variable is
`generalizedBetaPrimePDF α β p q` almost everywhere. -/
theorem pdf_eq_generalizedBetaPrimePDF_of_hasLaw_generalizedBetaPrimeMeasure
    (hX : HasLaw X (generalizedBetaPrimeMeasure α β p q) P) :
    pdf X P volume =ᵐ[volume] generalizedBetaPrimePDF α β p q :=
  HasLaw.pdf_eq (by rwa [generalizedBetaPrimeMeasure_eq_withDensity] at hX)
    (measurable_generalizedBetaPrimePDF α β p q).aemeasurable

end DensityCorollaries

/-- The Radon–Nikodym derivative of `generalizedBetaPrimeMeasure α β p q` against Lebesgue
measure is `generalizedBetaPrimePDF α β p q` almost everywhere. -/
theorem rnDeriv_generalizedBetaPrimeMeasure (α β p q : ℝ) :
    (generalizedBetaPrimeMeasure α β p q).rnDeriv volume =ᵐ[volume]
      generalizedBetaPrimePDF α β p q := by
  rw [generalizedBetaPrimeMeasure_eq_withDensity]
  exact Measure.rnDeriv_withDensity volume (measurable_generalizedBetaPrimePDF α β p q)

/-! ### 3. Cumulative distribution function -/

/-- Closed-form CDF of `generalizedBetaPrimeMeasure α β p q` in terms of
`TauCeti.regularizedIncompleteBeta`. -/
@[simp]
theorem cdf_generalizedBetaPrimeMeasure_eq (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p) (hq : 0 < q)
    (x : ℝ) :
    cdf (generalizedBetaPrimeMeasure α β p q) x =
      if x ≤ 0 then 0
      else TauCeti.regularizedIncompleteBeta α β ((x / q) ^ p / (1 + (x / q) ^ p)) := by
  let _ := TauCeti.Probability.isProbabilityMeasure_betaPrimeMeasure hα hβ
  have hg_mono : StrictMonoOn (fun y : ℝ ↦ q * y ^ p⁻¹) (Ioi 0) :=
    fun a ha _ _ hab ↦ mul_lt_mul_of_pos_left (Real.rpow_lt_rpow ha.le hab (inv_pos.mpr hp)) hq
  have hcdf := cdf_map_of_strictMonoOn_Ioi_eq
    (TauCeti.Probability.ae_mem_Ioi_betaPrimeMeasure α β) (by fun_prop) hg_mono
    (gb2_inv_left hp hq) (fun y hy ↦ mul_pos hq (Real.rpow_pos_of_pos hy _)) x
  rw [generalizedBetaPrimeMeasure_of_pos hα hβ hp hq, hcdf]
  by_cases hx : x ≤ 0
  · rw [ite_eq_right hx.not_gt, ite_eq_left hx]
  · have hx' : 0 < x := lt_of_not_ge hx
    rw [ite_eq_left hx', ite_eq_right hx,
      TauCeti.Probability.cdf_betaPrimeMeasure_eq hα hβ ((x / q) ^ p),
      ite_eq_right (Real.rpow_pos_of_pos (div_pos hx' hq) p).not_ge]

/-- Alternative rational form of the generalized beta-prime CDF using `x ^ p / (q ^ p + x ^ p)`. -/
theorem cdf_generalizedBetaPrimeMeasure_eq_div_add (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p)
    (hq : 0 < q) (x : ℝ) :
    cdf (generalizedBetaPrimeMeasure α β p q) x =
      if x ≤ 0 then 0
      else TauCeti.regularizedIncompleteBeta α β (x ^ p / (q ^ p + x ^ p)) := by
  rw [cdf_generalizedBetaPrimeMeasure_eq hα hβ hp hq]
  split_ifs with hx
  · rfl
  · have hx' : 0 < x := lt_of_not_ge hx
    have hqp : 0 < q ^ p := Real.rpow_pos_of_pos hq p
    have hxp : 0 < x ^ p := Real.rpow_pos_of_pos hx' p
    congr 1
    rw [Real.div_rpow hx'.le hq.le]
    field_simp

/-- The cumulative distribution function of `generalizedBetaPrimeMeasure α β p q` is continuous
on `ℝ` at positive parameters. -/
theorem continuous_cdf_generalizedBetaPrimeMeasure (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p)
    (hq : 0 < q) :
    Continuous (cdf (generalizedBetaPrimeMeasure α β p q)) := by
  let _ := isProbabilityMeasure_generalizedBetaPrimeMeasure hα hβ hp hq
  exact Measure.continuous_cdf_of_noAtoms _

/-! ### 4. Real-power moments and finite mean -/

private lemma gb2_rpow_ae (hq : 0 < q) (α β p r : ℝ) :
    (fun y : ℝ ↦ (q * y ^ p⁻¹) ^ r) =ᵐ[TauCeti.Probability.betaPrimeMeasure α β]
      fun y ↦ q ^ r * y ^ (r / p) := by
  filter_upwards [TauCeti.Probability.ae_mem_Ioi_betaPrimeMeasure α β] with y hy
  rw [Real.mul_rpow hq.le (Real.rpow_nonneg hy.le _), ← Real.rpow_mul hy.le]
  congr 2
  rw [inv_mul_eq_div]

/-- Sharp integrability threshold for real powers under `generalizedBetaPrimeMeasure`:
`x ↦ x ^ r` is integrable iff `-(α * p) < r ∧ r < β * p`. -/
@[simp]
theorem integrable_rpow_generalizedBetaPrimeMeasure_iff (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p)
    (hq : 0 < q) (r : ℝ) :
    Integrable (fun x : ℝ ↦ x ^ r) (generalizedBetaPrimeMeasure α β p q) ↔
      -(α * p) < r ∧ r < β * p := by
  rw [generalizedBetaPrimeMeasure_of_pos hα hβ hp hq,
    integrable_map_measure (by fun_prop) (by fun_prop)]
  simp only [Function.comp_def]
  rw [integrable_congr (gb2_rpow_ae hq α β p r),
    integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (Real.rpow_pos_of_pos hq r).ne'),
    TauCeti.Probability.integrable_rpow_betaPrimeMeasure_iff hα hβ (r / p),
    lt_div_iff₀ hp, div_lt_iff₀ hp, neg_mul]

/-- Real-power moment of `generalizedBetaPrimeMeasure` on its exact domain
`-(α * p) < r < β * p`. -/
@[simp]
theorem integral_rpow_generalizedBetaPrimeMeasure (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p)
    (hq : 0 < q) (hrα : -(α * p) < r) (hrβ : r < β * p) :
    ∫ x, x ^ r ∂generalizedBetaPrimeMeasure α β p q =
      q ^ r * beta (α + r / p) (β - r / p) / beta α β := by
  rw [generalizedBetaPrimeMeasure_of_pos hα hβ hp hq,
    integral_map (by fun_prop) (by fun_prop),
    integral_congr_ae (gb2_rpow_ae hq α β p r), integral_const_mul,
    TauCeti.Probability.integral_rpow_betaPrimeMeasure hα hβ
      ((lt_div_iff₀ hp).mpr (by linarith)) ((div_lt_iff₀ hp).mpr hrβ),
    mul_div_assoc]

/-- The first moment of `generalizedBetaPrimeMeasure α β p q` exists iff `1 < β * p`. -/
@[simp]
theorem integrable_id_generalizedBetaPrimeMeasure_iff (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p)
    (hq : 0 < q) :
    Integrable id (generalizedBetaPrimeMeasure α β p q) ↔ 1 < β * p := by
  have h1 : -(α * p) < 1 := by nlinarith
  simpa only [Function.id_def, Real.rpow_one, h1, true_and] using
    integrable_rpow_generalizedBetaPrimeMeasure_iff hα hβ hp hq 1

/-- Mean of `generalizedBetaPrimeMeasure α β p q` in beta-function form when `1 < β * p`. -/
@[simp]
theorem integral_id_generalizedBetaPrimeMeasure (hα : 0 < α) (hp : 0 < p) (hq : 0 < q)
    (hβp : 1 < β * p) :
    ∫ x, x ∂generalizedBetaPrimeMeasure α β p q =
      q * beta (α + p⁻¹) (β - p⁻¹) / beta α β := by
  have hβ : 0 < β := pos_of_mul_pos_left (zero_lt_one.trans hβp) hp.le
  have h1 : -(α * p) < 1 := by nlinarith
  simpa only [Real.rpow_one, one_div] using
    integral_rpow_generalizedBetaPrimeMeasure hα hβ hp hq h1 hβp

private lemma beta_shift_div_beta_eq_Gamma {u v δ : ℝ} (hu : 0 < u) (hv : 0 < v)
    (huδ : 0 < u + δ) (hvδ : 0 < v - δ) :
    beta (u + δ) (v - δ) / beta u v =
      Real.Gamma (u + δ) * Real.Gamma (v - δ) / (Real.Gamma u * Real.Gamma v) := by
  have huv : u + δ + (v - δ) = u + v := by ring
  rw [ProbabilityTheory.beta, ProbabilityTheory.beta, huv]
  have hΓuv : Real.Gamma (u + v) ≠ 0 := (Real.Gamma_pos_of_pos (add_pos hu hv)).ne'
  have hΓu : Real.Gamma u ≠ 0 := (Real.Gamma_pos_of_pos hu).ne'
  have hΓv : Real.Gamma v ≠ 0 := (Real.Gamma_pos_of_pos hv).ne'
  have hΓuδ : Real.Gamma (u + δ) ≠ 0 := (Real.Gamma_pos_of_pos huδ).ne'
  have hΓvδ : Real.Gamma (v - δ) ≠ 0 := (Real.Gamma_pos_of_pos hvδ).ne'
  field_simp

/-- Mean of `generalizedBetaPrimeMeasure α β p q` in Gamma-function form when `1 < β * p`. -/
theorem integral_id_generalizedBetaPrimeMeasure_eq_Gamma (hα : 0 < α) (hp : 0 < p) (hq : 0 < q)
    (hβp : 1 < β * p) :
    ∫ x, x ∂generalizedBetaPrimeMeasure α β p q =
      q * Real.Gamma (α + p⁻¹) * Real.Gamma (β - p⁻¹) / (Real.Gamma α * Real.Gamma β) := by
  have hβ : 0 < β := pos_of_mul_pos_left (zero_lt_one.trans hβp) hp.le
  have hp1 : p⁻¹ < β := (inv_lt_iff_one_lt_mul₀ hp).mpr hβp
  rw [integral_id_generalizedBetaPrimeMeasure hα hp hq hβp, mul_div_assoc,
    beta_shift_div_beta_eq_Gamma hα hβ (add_pos hα (inv_pos.mpr hp)) (sub_pos.mpr hp1)]
  ring

/-! ### 5. Distributional characterizations and special cases -/

/-- `generalizedBetaPrimeMeasure α β p q` as the pushforward of `betaMeasure α β` under
`x ↦ q * (x / (1 - x)) ^ p⁻¹`. -/
theorem generalizedBetaPrimeMeasure_eq_map_betaMeasure (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p)
    (hq : 0 < q) :
    generalizedBetaPrimeMeasure α β p q =
      (betaMeasure α β).map (fun x ↦ q * (x / (1 - x)) ^ p⁻¹) := by
  rw [generalizedBetaPrimeMeasure_of_pos hα hβ hp hq,
    TauCeti.Probability.betaPrimeMeasure_eq_map hα hβ,
    Measure.map_map (by fun_prop) (TauCeti.Probability.measurable_fisherSnedecorMap 2 2)]
  congr 1
  funext u
  simp only [Function.comp_apply, TauCeti.Probability.fisherSnedecorMap_def,
    div_self (by norm_num : (2 : ℝ) ≠ 0), one_mul]

/-- If `X ~ betaMeasure α β`, then
`q * (X / (1 - X)) ^ p⁻¹ ~ generalizedBetaPrimeMeasure α β p q`. -/
theorem hasLaw_generalizedBetaPrime_of_betaMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p) (hq : 0 < q)
    (hX : HasLaw X (betaMeasure α β) P) :
    HasLaw (fun ω ↦ q * (X ω / (1 - X ω)) ^ p⁻¹) (generalizedBetaPrimeMeasure α β p q) P := by
  rw [generalizedBetaPrimeMeasure_eq_map_betaMeasure hα hβ hp hq]
  have hm : Measurable fun x : ℝ ↦ q * (x / (1 - x)) ^ p⁻¹ := by fun_prop
  exact (hasLaw_map hm.aemeasurable).comp hX

/-- The quotient of independent generalized Gamma laws with common positive power `p` is generalized
beta-prime with scale `q₁ / q₂`. -/
theorem map_div_generalizedGammaMeasure {q₁ q₂ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p)
    (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) :
    ((TauCeti.Probability.generalizedGammaMeasure α p q₁).prod
        (TauCeti.Probability.generalizedGammaMeasure β p q₂)).map (fun z ↦ z.1 / z.2) =
      generalizedBetaPrimeMeasure α β p (q₁ / q₂) := by
  let _ := isProbabilityMeasure_gammaMeasure hα one_pos
  let _ := isProbabilityMeasure_gammaMeasure hβ one_pos
  rw [TauCeti.Probability.generalizedGammaMeasure_of_valid hα hp.ne' hq₁,
    TauCeti.Probability.generalizedGammaMeasure_of_valid hβ hp.ne' hq₂,
    Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)]
  have hcongr : ((gammaMeasure α 1).prod (gammaMeasure β 1)).map
      ((fun z : ℝ × ℝ ↦ z.1 / z.2) ∘
        Prod.map (fun x : ℝ ↦ q₁ * x ^ p⁻¹) (fun y : ℝ ↦ q₂ * y ^ p⁻¹)) =
      ((gammaMeasure α 1).prod (gammaMeasure β 1)).map
        ((fun u : ℝ ↦ (q₁ / q₂) * u ^ p⁻¹) ∘ (fun z : ℝ × ℝ ↦ z.1 / z.2)) := by
    apply Measure.map_congr
    filter_upwards [TauCeti.Probability.ae_mem_prod_Ioi_gammaMeasure] with z hz
    change (q₁ * z.1 ^ p⁻¹) / (q₂ * z.2 ^ p⁻¹) = (q₁ / q₂) * (z.1 / z.2) ^ p⁻¹
    rw [Real.div_rpow hz.1.le hz.2.le]
    ring
  rw [hcongr, ← Measure.map_map (by fun_prop) (by fun_prop),
    TauCeti.Probability.map_div_gammaMeasure hα hβ one_pos,
    generalizedBetaPrimeMeasure_of_pos hα hβ hp (div_pos hq₁ hq₂)]

/-- Random-variable form of `map_div_generalizedGammaMeasure`: for independent generalized Gamma
variables `X ~ GG(α, p, q₁)` and `Y ~ GG(β, p, q₂)`, `X / Y ~ GB2(α, β, p, q₁ / q₂)`. -/
theorem hasLaw_div_generalizedGammaMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} {q₁ q₂ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p)
    (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) (hXY : IndepFun X Y P)
    (hX : HasLaw X (TauCeti.Probability.generalizedGammaMeasure α p q₁) P)
    (hY : HasLaw Y (TauCeti.Probability.generalizedGammaMeasure β p q₂) P) :
    HasLaw (fun ω ↦ X ω / Y ω) (generalizedBetaPrimeMeasure α β p (q₁ / q₂)) P := by
  let _ := TauCeti.Probability.isProbabilityMeasure_generalizedGammaMeasure hα hp.ne' hq₁
  let _ := TauCeti.Probability.isProbabilityMeasure_generalizedGammaMeasure hβ hp.ne' hq₂
  let _ : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hpair : HasLaw (fun ω ↦ (X ω, Y ω))
      ((TauCeti.Probability.generalizedGammaMeasure α p q₁).prod
        (TauCeti.Probability.generalizedGammaMeasure β p q₂)) P := hXY.hasLaw_prod hX hY
  have hratio : HasLaw (fun z : ℝ × ℝ ↦ z.1 / z.2)
      (generalizedBetaPrimeMeasure α β p (q₁ / q₂))
      ((TauCeti.Probability.generalizedGammaMeasure α p q₁).prod
        (TauCeti.Probability.generalizedGammaMeasure β p q₂)) :=
    ⟨by fun_prop, map_div_generalizedGammaMeasure hα hβ hp hq₁ hq₂⟩
  exact hratio.fun_comp hpair

/-- Specialization to Fisher's $F$ distribution: `GB2(α, β, 1, β / α) = F(2 * α, 2 * β)`,
including zero laws at invalid parameters. -/
theorem generalizedBetaPrimeMeasure_eq_fisherSnedecorMeasure (α β : ℝ) :
    generalizedBetaPrimeMeasure α β 1 (β / α) =
      TauCeti.Probability.fisherSnedecorMeasure (2 * α) (2 * β) := by
  by_cases h : 0 < α ∧ 0 < β
  · obtain ⟨hα, hβ⟩ := h
    rw [generalizedBetaPrimeMeasure_of_pos hα hβ one_pos (div_pos hβ hα),
      TauCeti.Probability.betaPrimeMeasure_eq_map_fisherSnedecorMeasure,
      Measure.map_map (by fun_prop) (by fun_prop)]
    have hid : (fun y : ℝ ↦ (β / α) * ((α / β) * y) ^ (1 : ℝ)⁻¹) = id := by
      funext y
      rw [inv_one, Real.rpow_one, id_eq]
      field_simp [hα.ne', hβ.ne']
    rw [show ((fun y : ℝ ↦ (β / α) * y ^ (1 : ℝ)⁻¹) ∘ fun y : ℝ ↦ (α / β) * y) = id from hid,
      Measure.map_id]
  · have h1 : ¬ (0 < α ∧ 0 < β ∧ 0 < (1 : ℝ) ∧ 0 < β / α) := fun h' ↦ h ⟨h'.1, h'.2.1⟩
    have h2 : ¬ (0 < 2 * α ∧ 0 < 2 * β) := fun h' ↦ h ⟨by linarith, by linarith⟩
    rw [generalizedBetaPrimeMeasure_of_not_pos h1,
      TauCeti.Probability.fisherSnedecorMeasure_of_not_pos h2]

/-- The Singh–Maddala (Burr Type XII) law with shapes `β, p > 0` and scale `q > 0`, defined as the
`α = 1` specialization of `generalizedBetaPrimeMeasure`. -/
def singhMaddalaMeasure (β p q : ℝ) : Measure ℝ :=
  generalizedBetaPrimeMeasure 1 β p q

/-- Definitional unfolding of `singhMaddalaMeasure`. -/
theorem singhMaddalaMeasure_def (β p q : ℝ) :
    singhMaddalaMeasure β p q = generalizedBetaPrimeMeasure 1 β p q := rfl

/-- At positive parameters, `singhMaddalaMeasure β p q` is a probability measure. -/
theorem isProbabilityMeasure_singhMaddalaMeasure (hβ : 0 < β) (hp : 0 < p) (hq : 0 < q) :
    IsProbabilityMeasure (singhMaddalaMeasure β p q) :=
  isProbabilityMeasure_generalizedBetaPrimeMeasure zero_lt_one hβ hp hq

/-- `singhMaddalaMeasure β p q` is a probability measure iff `0 < β ∧ 0 < p ∧ 0 < q`. -/
@[simp]
theorem isProbabilityMeasure_singhMaddalaMeasure_iff :
    IsProbabilityMeasure (singhMaddalaMeasure β p q) ↔ 0 < β ∧ 0 < p ∧ 0 < q := by
  rw [singhMaddalaMeasure_def, isProbabilityMeasure_generalizedBetaPrimeMeasure_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨zero_lt_one, h⟩⟩

/-- Closed-form CDF of the Singh–Maddala law: `1 - (1 + (x / q) ^ p) ^ (-β)` for `x > 0`. -/
@[simp]
theorem cdf_singhMaddalaMeasure_eq (hβ : 0 < β) (hp : 0 < p) (hq : 0 < q) (x : ℝ) :
    cdf (singhMaddalaMeasure β p q) x =
      if x ≤ 0 then 0 else 1 - (1 + (x / q) ^ p) ^ (-β) := by
  rw [singhMaddalaMeasure_def, cdf_generalizedBetaPrimeMeasure_eq zero_lt_one hβ hp hq x]
  split_ifs with hx
  · rfl
  · have hx' : 0 < x := lt_of_not_ge hx
    have hzq : 0 < (x / q) ^ p := Real.rpow_pos_of_pos (div_pos hx' hq) p
    have hden : 0 < 1 + (x / q) ^ p := by linarith
    have hu0 : 0 ≤ (x / q) ^ p / (1 + (x / q) ^ p) := by positivity
    have hu1 : (x / q) ^ p / (1 + (x / q) ^ p) ≤ 1 := by
      rw [div_le_one hden]; linarith
    rw [TauCeti.regularizedIncompleteBeta_one_left hβ hu0 hu1,
      show 1 - (x / q) ^ p / (1 + (x / q) ^ p) = (1 + (x / q) ^ p)⁻¹ by
        field_simp; ring,
      Real.rpow_neg hden.le, Real.inv_rpow hden.le]

/-- The Singh–Maddala law has finite mean iff `1 < β * p`. -/
@[simp]
theorem integrable_id_singhMaddalaMeasure_iff (hβ : 0 < β) (hp : 0 < p) (hq : 0 < q) :
    Integrable id (singhMaddalaMeasure β p q) ↔ 1 < β * p :=
  integrable_id_generalizedBetaPrimeMeasure_iff zero_lt_one hβ hp hq

/-- Mean of the Singh–Maddala law in beta-function form when `1 < β * p`. -/
@[simp]
theorem integral_id_singhMaddalaMeasure (hp : 0 < p) (hq : 0 < q) (hβp : 1 < β * p) :
    ∫ x, x ∂singhMaddalaMeasure β p q = q * β * beta (1 + p⁻¹) (β - p⁻¹) := by
  have hβ : 0 < β := pos_of_mul_pos_left (zero_lt_one.trans hβp) hp.le
  rw [singhMaddalaMeasure_def, integral_id_generalizedBetaPrimeMeasure zero_lt_one hp hq hβp,
    ProbabilityTheory.beta_one_left hβ.le]
  field_simp

/-- Mean of the Singh–Maddala law in Gamma-function form when `1 < β * p`. -/
theorem integral_id_singhMaddalaMeasure_eq_Gamma (hp : 0 < p) (hq : 0 < q) (hβp : 1 < β * p) :
    ∫ x, x ∂singhMaddalaMeasure β p q =
      q * Real.Gamma (1 + p⁻¹) * Real.Gamma (β - p⁻¹) / Real.Gamma β := by
  rw [singhMaddalaMeasure_def,
    integral_id_generalizedBetaPrimeMeasure_eq_Gamma zero_lt_one hp hq hβp,
    Real.Gamma_one, one_mul]

/-- The Dagum (Burr Type III) law with shapes `α, p > 0` and scale `q > 0`, defined as the
`β = 1` specialization of `generalizedBetaPrimeMeasure`. -/
def dagumMeasure (α p q : ℝ) : Measure ℝ :=
  generalizedBetaPrimeMeasure α 1 p q

/-- Definitional unfolding of `dagumMeasure`. -/
theorem dagumMeasure_def (α p q : ℝ) :
    dagumMeasure α p q = generalizedBetaPrimeMeasure α 1 p q := rfl

/-- At positive parameters, `dagumMeasure α p q` is a probability measure. -/
theorem isProbabilityMeasure_dagumMeasure (hα : 0 < α) (hp : 0 < p) (hq : 0 < q) :
    IsProbabilityMeasure (dagumMeasure α p q) :=
  isProbabilityMeasure_generalizedBetaPrimeMeasure hα zero_lt_one hp hq

/-- `dagumMeasure α p q` is a probability measure iff `0 < α ∧ 0 < p ∧ 0 < q`. -/
@[simp]
theorem isProbabilityMeasure_dagumMeasure_iff :
    IsProbabilityMeasure (dagumMeasure α p q) ↔ 0 < α ∧ 0 < p ∧ 0 < q := by
  rw [dagumMeasure_def, isProbabilityMeasure_generalizedBetaPrimeMeasure_iff]
  exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, zero_lt_one, h.2⟩⟩

/-- Closed-form CDF of the Dagum law: `(x ^ p / (q ^ p + x ^ p)) ^ α` for `x > 0`. -/
@[simp]
theorem cdf_dagumMeasure_eq (hα : 0 < α) (hp : 0 < p) (hq : 0 < q) (x : ℝ) :
    cdf (dagumMeasure α p q) x =
      if x ≤ 0 then 0 else (x ^ p / (q ^ p + x ^ p)) ^ α := by
  rw [dagumMeasure_def, cdf_generalizedBetaPrimeMeasure_eq_div_add hα zero_lt_one hp hq x]
  split_ifs with hx
  · rfl
  · have hx' : 0 < x := lt_of_not_ge hx
    have hqp : 0 < q ^ p := Real.rpow_pos_of_pos hq p
    have hxp : 0 < x ^ p := Real.rpow_pos_of_pos hx' p
    have hu0 : 0 ≤ x ^ p / (q ^ p + x ^ p) := by positivity
    have hu1 : x ^ p / (q ^ p + x ^ p) ≤ 1 := by
      rw [div_le_one (by linarith)]; linarith
    exact TauCeti.regularizedIncompleteBeta_one_right hα hu0 hu1

/-- The Dagum law has finite mean iff `1 < p`. -/
@[simp]
theorem integrable_id_dagumMeasure_iff (hα : 0 < α) (hp : 0 < p) (hq : 0 < q) :
    Integrable id (dagumMeasure α p q) ↔ 1 < p := by
  simpa only [dagumMeasure_def, one_mul] using
    integrable_id_generalizedBetaPrimeMeasure_iff hα zero_lt_one hp hq

/-- Mean of the Dagum law in beta-function form when `1 < p`. -/
@[simp]
theorem integral_id_dagumMeasure (hα : 0 < α) (hp : 1 < p) (hq : 0 < q) :
    ∫ x, x ∂dagumMeasure α p q = q * α * beta (α + p⁻¹) (1 - p⁻¹) := by
  rw [dagumMeasure_def,
    integral_id_generalizedBetaPrimeMeasure hα (zero_lt_one.trans hp) hq (by simpa),
    ProbabilityTheory.beta_one_right hα.le]
  field_simp

/-- Mean of the Dagum law in Gamma-function form when `1 < p`. -/
theorem integral_id_dagumMeasure_eq_Gamma (hα : 0 < α) (hp : 1 < p) (hq : 0 < q) :
    ∫ x, x ∂dagumMeasure α p q =
      q * Real.Gamma (α + p⁻¹) * Real.Gamma (1 - p⁻¹) / Real.Gamma α := by
  rw [dagumMeasure_def,
    integral_id_generalizedBetaPrimeMeasure_eq_Gamma hα (zero_lt_one.trans hp) hq (by simpa),
    Real.Gamma_one, mul_one]

/-- Specialization to the log-logistic distribution:
`generalizedBetaPrimeMeasure 1 1 p q = TauCeti.Probability.logLogisticMeasure q p`
at all parameters. -/
theorem generalizedBetaPrimeMeasure_one_one_eq_logLogisticMeasure (p q : ℝ) :
    generalizedBetaPrimeMeasure 1 1 p q = TauCeti.Probability.logLogisticMeasure q p := by
  by_cases h : 0 < p ∧ 0 < q
  · obtain ⟨hp, hq⟩ := h
    let _ := isProbabilityMeasure_generalizedBetaPrimeMeasure zero_lt_one zero_lt_one hp hq
    let _ := TauCeti.Probability.isProbabilityMeasure_logLogisticMeasure hq hp
    apply Measure.eq_of_cdf
    ext x
    rw [cdf_generalizedBetaPrimeMeasure_eq zero_lt_one zero_lt_one hp hq x,
      TauCeti.Probability.cdf_logLogisticMeasure_eq hq hp x]
    split_ifs with hx
    · rfl
    · have hx' : 0 < x := lt_of_not_ge hx
      have hzq : 0 < x / q := div_pos hx' hq
      have hpow : 0 < (x / q) ^ p := Real.rpow_pos_of_pos hzq p
      have hu0 : 0 ≤ (x / q) ^ p / (1 + (x / q) ^ p) := by positivity
      have hu1 : (x / q) ^ p / (1 + (x / q) ^ p) ≤ 1 := by
        rw [div_le_one (by linarith)]; linarith
      rw [TauCeti.regularizedIncompleteBeta_one_right zero_lt_one hu0 hu1, Real.rpow_one,
        Real.rpow_neg hzq.le]
      field_simp
      ring
  · have h1 : ¬ (0 < (1 : ℝ) ∧ 0 < (1 : ℝ) ∧ 0 < p ∧ 0 < q) := fun h' ↦ h ⟨h'.2.2.1, h'.2.2.2⟩
    have h2 : ¬ (0 < q ∧ 0 < p) := fun h' ↦ h ⟨h'.2, h'.1⟩
    rw [generalizedBetaPrimeMeasure_of_not_pos h1,
      TauCeti.Probability.logLogisticMeasure_of_not_pos h2]

/-! ### 6. Active witnesses and sharpness -/

/-- Exact mean witness for `(α, β, p, q) = (1, 2, 2, 1)`: the first moment equals `π / 4`. -/
theorem integral_id_generalizedBetaPrimeMeasure_witness :
    ∫ x, x ∂generalizedBetaPrimeMeasure 1 2 2 1 = Real.pi / 4 := by
  rw [integral_id_generalizedBetaPrimeMeasure zero_lt_one two_pos one_pos (by norm_num),
    ProbabilityTheory.beta_one_left two_pos.le]
  norm_num [ProbabilityTheory.beta_three_halves_three_halves]
  ring

/-- Boundary sharpness witness: at `(α, β, p, q) = (1, 1 / 2, 2, 1)` one has `β * p = 1`, and the
first moment diverges. -/
theorem not_integrable_id_generalizedBetaPrimeMeasure_sharpness :
    ¬ Integrable id (generalizedBetaPrimeMeasure 1 (1 / 2) 2 1) := by
  rw [integrable_id_generalizedBetaPrimeMeasure_iff zero_lt_one (by norm_num) two_pos one_pos]
  norm_num

end ProbabilityTheory
