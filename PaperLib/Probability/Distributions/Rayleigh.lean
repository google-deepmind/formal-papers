/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.MeasureTheory.Measure.Typeclasses.NullSingletonClass
public import TauCeti.Probability.Distributions.Chi.Basic
public import TauCeti.Probability.Distributions.Weibull.Basic

import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
import TauCeti.Probability.Distributions.Chi.Moments
import TauCeti.Probability.Distributions.Weibull.Scaling

/-!
# The Rayleigh Distribution

This module develops the one-parameter Rayleigh distribution `ProbabilityTheory.rayleighMeasure σ`
on `ℝ` with scale parameter `σ > 0`, defined by the Lebesgue density
`rayleighPDFReal σ x = (x / σ ^ 2) * exp (-x ^ 2 / (2 * σ ^ 2))` on `(0, ∞)` and zero elsewhere.

Nonpositive scales (`σ ≤ 0`) produce the zero measure, matching `TauCeti.Probability.chiMeasure`
and `TauCeti.Probability.weibullMeasure` and making `rayleighMeasure` a total, Giry-measurable
family without treating invalid scales as probability laws. At valid scales `σ > 0`,
`rayleighPDFReal σ` vanishes at `x = 0` from the right and is therefore continuous on all of `ℝ`.

We establish the exact measure-theoretic identifications of `rayleighMeasure σ` with the two-degree
chi law `TauCeti.Probability.chiMeasure 2 σ` and the shape-two Weibull law
`TauCeti.Probability.weibullMeasure 2 (√2 * σ)`, deduce probability normalization, atomlessness,
almost-sure positivity, the bundled `ProbabilityMeasure ℝ` constructor, the closed-form and
unit-scale cumulative distribution functions, raw and real-power moments, mean, second moment,
variance, exponential-moment integrability, the unique global mode at `x = σ`, and positive and
sharpness witnesses.

## Main declarations

* `ProbabilityTheory.rayleighPDFReal`, `ProbabilityTheory.rayleighPDF`,
  `ProbabilityTheory.rayleighMeasure`, `ProbabilityTheory.rayleighProbabilityMeasure`: real and
  `ℝ≥0∞`-valued Rayleigh densities, Borel measure, and bundled `ProbabilityMeasure ℝ`, with
  `rayleighPDFReal_def`, `rayleighPDF_eq_ofReal`, `rayleighMeasure_def`,
  `rayleighProbabilityMeasure_def`, `coe_rayleighProbabilityMeasure`, `rayleighPDFReal_of_pos`,
  `rayleighPDFReal_of_nonpos`, `rayleighPDFReal_of_scale_nonpos`, `rayleighPDF_of_pos`,
  `rayleighPDF_of_nonpos`, `rayleighPDF_of_scale_nonpos`, `rayleighMeasure_of_scale_nonpos`,
  `rayleighPDFReal_nonneg`, `toReal_rayleighPDF`, `measurable_rayleighPDFReal`,
  `measurable_rayleighPDF`, `continuous_rayleighPDFReal`, `integrable_rayleighMeasure_iff`, and
  `integral_rayleighMeasure_eq`.
* `ProbabilityTheory.rayleighMeasure_eq_chiMeasure`,
  `ProbabilityTheory.rayleighMeasure_eq_ite_chiMeasure`,
  `ProbabilityTheory.rayleighMeasure_eq_weibullMeasure`,
  `ProbabilityTheory.rayleighMeasure_map_const_mul`,
  `ProbabilityTheory.rayleighMeasure_map_sq`: exact law identifications with `chiMeasure 2 σ` and
  `weibullMeasure 2 (√2 * σ)`, positive scaling, and exponential/chi-squared squaring.
* `ProbabilityTheory.isProbabilityMeasure_rayleighMeasure`,
  `ProbabilityTheory.isProbabilityMeasure_rayleighMeasure_iff`,
  `ProbabilityTheory.nullSingletonClass_rayleighMeasure`,
  `ProbabilityTheory.rayleighMeasure_Iic_zero`,
  `ProbabilityTheory.ae_pos_rayleighMeasure`: probability normalization, atomlessness, and support
  concentration on `(0, ∞)`.
* `ProbabilityTheory.cdf_rayleighMeasure`, `ProbabilityTheory.cdf_rayleighMeasure_of_nonneg`,
  `ProbabilityTheory.cdf_rayleighMeasure_of_neg`,
  `ProbabilityTheory.continuous_cdf_rayleighMeasure`, `ProbabilityTheory.cdf_rayleighMeasure_one`,
  `ProbabilityTheory.cdf_rayleighMeasure_one_of_nonneg`:
  closed-form and unit-scale cumulative distribution functions and continuity.
* `ProbabilityTheory.integrable_rpow_rayleighMeasure_iff`,
  `ProbabilityTheory.integral_rpow_rayleighMeasure`,
  `ProbabilityTheory.integrable_pow_rayleighMeasure`,
  `ProbabilityTheory.integral_pow_rayleighMeasure`,
  `ProbabilityTheory.integral_id_rayleighMeasure`,
  `ProbabilityTheory.integral_id_rayleighMeasure_one`,
  `ProbabilityTheory.integral_sq_rayleighMeasure`,
  `ProbabilityTheory.integral_sq_rayleighMeasure_one`,
  `ProbabilityTheory.variance_id_rayleighMeasure`,
  `ProbabilityTheory.variance_id_rayleighMeasure_one`,
  `ProbabilityTheory.integrable_exp_mul_id_rayleighMeasure`: real-power and natural moments, mean,
  second moment, variance, and exponential moments.
* `ProbabilityTheory.rayleighPDFReal_le_self`, `ProbabilityTheory.rayleighPDFReal_lt_self_of_ne`:
  unique global maximum (mode) of `rayleighPDFReal σ` at `x = σ`.
* `ProbabilityTheory.exists_isProbabilityMeasure_rayleighMeasure`,
  `ProbabilityTheory.not_isProbabilityMeasure_rayleighMeasure_zero`: non-vacuity and sharpness
  witnesses.

## References

* Rudolf Frühwirth, Roman Malina, Winfried Mitaroff, *A new discrete distribution arising from a
  generalised random game and its asymptotic properties*, arXiv:2102.03030 (2021) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Real Set
open scoped ENNReal Topology

namespace ProbabilityTheory

variable {σ c x q : ℝ}

/-! ### 1. Density, measure, and global continuity -/

/-- The real-valued Rayleigh probability density function with scale parameter `σ`.

It equals `(x / σ ^ 2) * exp (-x ^ 2 / (2 * σ ^ 2))` when `0 < σ` and `0 < x`, and vanishes
otherwise. -/
def rayleighPDFReal (σ x : ℝ) : ℝ :=
  if 0 < σ ∧ 0 < x then (x / σ ^ 2) * Real.exp (-x ^ 2 / (2 * σ ^ 2)) else 0

/-- The `ℝ≥0∞`-valued Rayleigh density with scale parameter `σ`. -/
def rayleighPDF (σ x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (rayleighPDFReal σ x)

/-- The Rayleigh Borel measure on `ℝ` with scale parameter `σ`.

For nonpositive scale `σ ≤ 0` this is the zero measure. -/
def rayleighMeasure (σ : ℝ) : Measure ℝ :=
  volume.withDensity (rayleighPDF σ)

/-- Unfolding formula for `rayleighPDFReal`. -/
theorem rayleighPDFReal_def (σ x : ℝ) :
    rayleighPDFReal σ x =
      if 0 < σ ∧ 0 < x then (x / σ ^ 2) * Real.exp (-x ^ 2 / (2 * σ ^ 2)) else 0 := by rfl

/-- The `ℝ≥0∞`-valued Rayleigh density is `ENNReal.ofReal` of `rayleighPDFReal`. -/
theorem rayleighPDF_eq_ofReal (σ x : ℝ) :
    rayleighPDF σ x = ENNReal.ofReal (rayleighPDFReal σ x) := by rfl

/-- Unfolding formula expressing `rayleighMeasure σ` as Lebesgue measure weighted by
`rayleighPDF σ`. -/
theorem rayleighMeasure_def (σ : ℝ) :
    rayleighMeasure σ = volume.withDensity (rayleighPDF σ) := by rfl

/-- At positive scale and a positive sample point, `rayleighPDFReal` takes its explicit formula. -/
@[simp, grind =]
theorem rayleighPDFReal_of_pos (hσ : 0 < σ) (hx : 0 < x) :
    rayleighPDFReal σ x = (x / σ ^ 2) * Real.exp (-x ^ 2 / (2 * σ ^ 2)) := by
  simp [rayleighPDFReal, hσ, hx]

/-- The real Rayleigh density vanishes on the nonpositive half-line `(-∞, 0]`. -/
@[simp, grind =]
theorem rayleighPDFReal_of_nonpos (hx : x ≤ 0) : rayleighPDFReal σ x = 0 := by
  simp [rayleighPDFReal, not_lt.mpr hx]

/-- The real Rayleigh density vanishes when the scale parameter is nonpositive. -/
@[simp, grind =]
theorem rayleighPDFReal_of_scale_nonpos (hσ : σ ≤ 0) : rayleighPDFReal σ x = 0 := by
  simp [rayleighPDFReal, not_lt.mpr hσ]

/-- At positive scale and a positive sample point, `rayleighPDF` equals `ENNReal.ofReal` of the
explicit Rayleigh density formula. -/
@[simp, grind =]
theorem rayleighPDF_of_pos (hσ : 0 < σ) (hx : 0 < x) :
    rayleighPDF σ x = ENNReal.ofReal ((x / σ ^ 2) * Real.exp (-x ^ 2 / (2 * σ ^ 2))) := by
  rw [rayleighPDF_eq_ofReal, rayleighPDFReal_of_pos hσ hx]

/-- The `ℝ≥0∞`-valued Rayleigh density vanishes on the nonpositive half-line `(-∞, 0]`. -/
@[simp, grind =]
theorem rayleighPDF_of_nonpos (hx : x ≤ 0) : rayleighPDF σ x = 0 := by
  rw [rayleighPDF_eq_ofReal, rayleighPDFReal_of_nonpos hx, ENNReal.ofReal_zero]

/-- The `ℝ≥0∞`-valued Rayleigh density vanishes when the scale parameter is nonpositive. -/
@[simp, grind =]
theorem rayleighPDF_of_scale_nonpos (hσ : σ ≤ 0) : rayleighPDF σ x = 0 := by
  rw [rayleighPDF_eq_ofReal, rayleighPDFReal_of_scale_nonpos hσ, ENNReal.ofReal_zero]

/-- When the scale parameter is nonpositive, `rayleighMeasure σ` is the zero measure. -/
@[simp, grind =]
theorem rayleighMeasure_of_scale_nonpos (hσ : σ ≤ 0) : rayleighMeasure σ = 0 := by
  have hpdf : rayleighPDF σ = 0 := funext fun y ↦ rayleighPDF_of_scale_nonpos hσ
  rw [rayleighMeasure_def, hpdf, withDensity_zero]

/-- The real-valued Rayleigh density is everywhere nonnegative. -/
theorem rayleighPDFReal_nonneg (σ x : ℝ) : 0 ≤ rayleighPDFReal σ x := by
  rw [rayleighPDFReal_def]
  split_ifs with h
  · have hσ : 0 < σ := h.1
    have hx : 0 < x := h.2
    positivity
  · exact le_rfl

/-- At positive scale, `rayleighPDFReal σ x` is strictly positive if and only if `0 < x`. -/
theorem rayleighPDFReal_pos_iff (hσ : 0 < σ) : 0 < rayleighPDFReal σ x ↔ 0 < x := by
  constructor
  · contrapose!; intro hx; rw [rayleighPDFReal_of_nonpos hx]
  · intro hx; rw [rayleighPDFReal_of_pos hσ hx]; positivity

/-- Converting `rayleighPDF` back to `ℝ` via `ENNReal.toReal` recovers `rayleighPDFReal`. -/
@[simp, grind =]
theorem toReal_rayleighPDF (σ x : ℝ) : (rayleighPDF σ x).toReal = rayleighPDFReal σ x :=
  ENNReal.toReal_ofReal (rayleighPDFReal_nonneg σ x)

/-- The real Rayleigh density is jointly Borel measurable in scale and sample point. -/
@[fun_prop]
theorem measurable_uncurry_rayleighPDFReal :
    Measurable fun p : ℝ × ℝ ↦ rayleighPDFReal p.1 p.2 := by
  unfold rayleighPDFReal
  exact Measurable.ite (by measurability) (by fun_prop) measurable_const

/-- The real Rayleigh density is Borel measurable in the sample point. -/
@[fun_prop]
theorem measurable_rayleighPDFReal (σ : ℝ) : Measurable (rayleighPDFReal σ) :=
  measurable_uncurry_rayleighPDFReal.comp (measurable_const.prodMk measurable_id)

/-- The `ℝ≥0∞`-valued Rayleigh density is jointly Borel measurable in scale and sample point. -/
@[fun_prop]
theorem measurable_uncurry_rayleighPDF :
    Measurable fun p : ℝ × ℝ ↦ rayleighPDF p.1 p.2 :=
  measurable_uncurry_rayleighPDFReal.ennreal_ofReal

/-- The `ℝ≥0∞`-valued Rayleigh density is Borel measurable in the sample point. -/
@[fun_prop]
theorem measurable_rayleighPDF (σ : ℝ) : Measurable (rayleighPDF σ) :=
  (measurable_rayleighPDFReal σ).ennreal_ofReal

/-- For every scale `σ : ℝ` (in particular for `0 < σ`), `rayleighPDFReal σ` is continuous on all
of `ℝ`, including at the boundary point `x = 0` where both branches vanish. -/
@[fun_prop]
theorem continuous_rayleighPDFReal (σ : ℝ) : Continuous (rayleighPDFReal σ) := by
  by_cases hσ : 0 < σ
  · have hEq : rayleighPDFReal σ =
        fun x : ℝ ↦ if x ≤ 0 then (0 : ℝ) else (x / σ ^ 2) * Real.exp (-x ^ 2 / (2 * σ ^ 2)) := by
      ext x
      rcases le_or_gt x 0 with hx | hx
      · simp [hx]
      · simp [not_le.mpr hx, rayleighPDFReal_of_pos hσ hx]
    rw [hEq]
    refine Continuous.if_le continuous_const (by fun_prop) continuous_id continuous_const ?_
    intro x hx
    simp [hx]
  · have hEq : rayleighPDFReal σ = fun _ ↦ 0 :=
      funext fun x ↦ rayleighPDFReal_of_scale_nonpos (not_lt.mp hσ)
    rw [hEq]
    exact continuous_const

/-- The Rayleigh measure family `σ ↦ rayleighMeasure σ` is Giry measurable. -/
@[fun_prop]
theorem measurable_rayleighMeasure : Measurable rayleighMeasure :=
  measurable_withDensity (μ := volume) measurable_uncurry_rayleighPDF

section Transfer

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Integrability transfer.** A function is integrable against `rayleighMeasure σ` if and only if
its density-weighted version is Lebesgue integrable. -/
theorem integrable_rayleighMeasure_iff (σ : ℝ) {g : ℝ → E} :
    Integrable g (rayleighMeasure σ) ↔
      Integrable (fun x ↦ rayleighPDFReal σ x • g x) := by
  rw [rayleighMeasure_def, funext (rayleighPDF_eq_ofReal σ)]
  exact TauCeti.MeasureTheory.integrable_withDensity_ofReal_iff
    (measurable_rayleighPDFReal σ).aemeasurable (ae_of_all _ (rayleighPDFReal_nonneg σ))

/-- **Integral transfer.** An integral against `rayleighMeasure σ` equals the density-weighted
Lebesgue integral. -/
theorem integral_rayleighMeasure_eq (σ : ℝ) (g : ℝ → E) :
    ∫ x, g x ∂rayleighMeasure σ = ∫ x, rayleighPDFReal σ x • g x := by
  rw [rayleighMeasure_def, funext (rayleighPDF_eq_ofReal σ)]
  exact TauCeti.MeasureTheory.integral_withDensity_ofReal
    (measurable_rayleighPDFReal σ).aemeasurable (ae_of_all _ (rayleighPDFReal_nonneg σ)) g

end Transfer

section HasPDF

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}

/-- A random variable with law `rayleighMeasure σ` admits a Lebesgue density. -/
theorem hasPDF_of_hasLaw_rayleighMeasure (hX : HasLaw X (rayleighMeasure σ) P) :
    HasPDF X P volume := by
  rw [rayleighMeasure_def] at hX
  exact hX.hasPDF (measurable_rayleighPDF σ).aemeasurable

/-- The canonical Lebesgue density of a random variable with law `rayleighMeasure σ` agrees almost
everywhere with `rayleighPDF σ`. -/
theorem pdf_eq_rayleighPDF_of_hasLaw_rayleighMeasure (hX : HasLaw X (rayleighMeasure σ) P) :
    pdf X P volume =ᵐ[volume] rayleighPDF σ := by
  rw [rayleighMeasure_def] at hX
  exact hX.pdf_eq (measurable_rayleighPDF σ).aemeasurable

/-- The Radon–Nikodym derivative of `rayleighMeasure σ` with respect to Lebesgue measure agrees
almost everywhere with `rayleighPDF σ`. -/
theorem rnDeriv_rayleighMeasure (σ : ℝ) :
    (rayleighMeasure σ).rnDeriv volume =ᵐ[volume] rayleighPDF σ := by
  rw [rayleighMeasure_def]
  exact Measure.rnDeriv_withDensity volume (measurable_rayleighPDF σ)

end HasPDF

/-! ### 2. Exact identifications with two-degree Chi and shape-two Weibull laws -/

/-- Pointwise identity between `rayleighPDFReal σ` and the two-degree chi density
`TauCeti.Probability.chiPDFReal 2 σ` at every scale `σ : ℝ` and point `x : ℝ`. -/
theorem rayleighPDFReal_eq_chiPDFReal (σ x : ℝ) :
    rayleighPDFReal σ x = TauCeti.Probability.chiPDFReal 2 σ x := by
  by_cases hσ : 0 < σ
  · rcases le_or_gt x 0 with hx | hx
    · rw [rayleighPDFReal_of_nonpos hx, TauCeti.Probability.chiPDFReal_of_nonpos hx]
    · rw [rayleighPDFReal_of_pos hσ hx,
        TauCeti.Probability.chiPDFReal_of_pos two_pos hσ hx]
      have hdiv : (2 : ℝ) / 2 = 1 := by norm_num
      rw [hdiv, sub_self, Real.rpow_zero, Real.Gamma_one, div_one, one_mul,
        show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
      have harg : -((x / σ) ^ 2) / 2 = -x ^ 2 / (2 * σ ^ 2) := by
        field_simp [hσ.ne']
      rw [harg]
      field_simp [hσ.ne']
  · rw [rayleighPDFReal_of_scale_nonpos (not_lt.mp hσ),
      TauCeti.Probability.chiPDFReal_of_not_pos (fun h ↦ hσ h.2.1)]

/-- Pointwise identity between `rayleighPDFReal σ` and the shape-two Weibull density
`TauCeti.Probability.weibullPDFReal 2 (√2 * σ)` at every scale `σ : ℝ` and point `x : ℝ`. -/
theorem rayleighPDFReal_eq_weibullPDFReal (σ x : ℝ) :
    rayleighPDFReal σ x = TauCeti.Probability.weibullPDFReal 2 (√2 * σ) x := by
  have hsqrt2 : (0 : ℝ) < √2 := Real.sqrt_pos.2 two_pos
  have hsq2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt two_pos.le
  by_cases hσ : 0 < σ
  · have hlam : 0 < √2 * σ := mul_pos hsqrt2 hσ
    rcases le_or_gt x 0 with hx | hx
    · rw [rayleighPDFReal_of_nonpos hx, TauCeti.Probability.weibullPDFReal_of_nonpos hx]
    · rw [rayleighPDFReal_of_pos hσ hx,
        TauCeti.Probability.weibullPDFReal_of_pos two_pos hlam hx]
      have hexp1 : (2 : ℝ) - 1 = 1 := by norm_num
      have hexp2 : (x / (√2 * σ)) ^ (2 : ℝ) = (x / (√2 * σ)) ^ (2 : ℕ) := by norm_cast
      rw [hexp1, Real.rpow_one, hexp2, div_pow, mul_pow, hsq2]
      have harg : -(x ^ 2 / (2 * σ ^ 2)) = -x ^ 2 / (2 * σ ^ 2) := (neg_div _ _).symm
      have hpre : 2 / (√2 * σ) * (x / (√2 * σ)) = x / σ ^ 2 := by
        field_simp [hσ.ne', hsqrt2.ne']
        nlinarith [hsq2]
      rw [harg, hpre]
  · have hlam : √2 * σ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hsqrt2.le (not_lt.mp hσ)
    rw [rayleighPDFReal_of_scale_nonpos (not_lt.mp hσ),
      TauCeti.Probability.weibullPDFReal_of_scale_nonpos hlam]

/-- **Two-degree Chi identification (unconditional).** For every `σ : ℝ`, `rayleighMeasure σ`
coincides with `TauCeti.Probability.chiMeasure 2 σ` (both being zero when `σ ≤ 0`). -/
theorem rayleighMeasure_eq_ite_chiMeasure (σ : ℝ) :
    rayleighMeasure σ = if 0 < σ then TauCeti.Probability.chiMeasure 2 σ else 0 := by
  by_cases hσ : 0 < σ
  · rw [ite_eq_left hσ, rayleighMeasure_def, TauCeti.Probability.chiMeasure_eq_withDensity two_pos]
    congr 1
    funext x
    rw [rayleighPDF_eq_ofReal, TauCeti.Probability.chiPDF_eq_ofReal,
      rayleighPDFReal_eq_chiPDFReal]
  · rw [ite_eq_right hσ, rayleighMeasure_of_scale_nonpos (not_lt.mp hσ)]

/-- **Two-degree Chi identification.** For `0 < σ`, `rayleighMeasure σ` equals the two-degree chi
law `TauCeti.Probability.chiMeasure 2 σ` (and in fact at every `σ : ℝ`). -/
theorem rayleighMeasure_eq_chiMeasure {σ : ℝ} (hσ : 0 < σ) :
    rayleighMeasure σ = TauCeti.Probability.chiMeasure 2 σ := by
  rw [rayleighMeasure_eq_ite_chiMeasure, ite_eq_left hσ]

/-- **Shape-two Weibull identification.** For every `σ : ℝ`, `rayleighMeasure σ` equals the
shape-two Weibull law `TauCeti.Probability.weibullMeasure 2 (√2 * σ)` (both being zero when
`σ ≤ 0`). -/
theorem rayleighMeasure_eq_weibullMeasure (σ : ℝ) :
    rayleighMeasure σ = TauCeti.Probability.weibullMeasure 2 (√2 * σ) := by
  rw [rayleighMeasure_def, TauCeti.Probability.weibullMeasure_def]
  congr 1
  funext x
  rw [rayleighPDF_eq_ofReal, TauCeti.Probability.weibullPDF_eq_ofReal,
    rayleighPDFReal_eq_weibullPDFReal]

/-- Positive scaling multiplies the Rayleigh scale parameter in every parameter regime. -/
@[simp]
theorem rayleighMeasure_map_const_mul (hc : 0 < c) (σ : ℝ) :
    (rayleighMeasure σ).map (fun x ↦ c * x) = rayleighMeasure (c * σ) := by
  rw [rayleighMeasure_eq_weibullMeasure σ, rayleighMeasure_eq_weibullMeasure (c * σ),
    TauCeti.Probability.weibullMeasure_map_const_mul hc]
  congr 1
  ring

/-- Squaring a Rayleigh random variable of positive scale `σ` yields `σ ^ 2` times a two-degree
chi-squared variable, i.e. an exponential law of rate `(2 * σ ^ 2)⁻¹`. -/
theorem rayleighMeasure_map_sq (hσ : 0 < σ) :
    (rayleighMeasure σ).map (fun x ↦ x ^ 2) = expMeasure ((2 * σ ^ 2)⁻¹) := by
  rw [rayleighMeasure_eq_chiMeasure hσ, TauCeti.Probability.chiMeasure_map_sq hσ,
    TauCeti.Probability.chiSquaredMeasure_eq_gammaMeasure two_pos]
  have h2 : (2 : ℝ) / 2 = 1 := by norm_num
  have hexp : gammaMeasure 1 (1 / 2) = TauCeti.Probability.weibullMeasure 1 2 := by
    rw [TauCeti.Probability.weibullMeasure_one_eq_expMeasure, expMeasure]
    congr 1
    norm_num
  rw [h2, hexp, TauCeti.Probability.weibullMeasure_map_const_mul (sq_pos_of_pos hσ),
    TauCeti.Probability.weibullMeasure_one_eq_expMeasure]
  congr 1
  ring

/-! ### 3. Probability normalization, atomlessness, support, and `ProbabilityMeasure ℝ` -/

/-- The real Rayleigh density is Lebesgue integrable for all scales `σ : ℝ`. -/
theorem integrable_rayleighPDFReal (σ : ℝ) : Integrable (rayleighPDFReal σ) := by
  have hEq : rayleighPDFReal σ = TauCeti.Probability.weibullPDFReal 2 (√2 * σ) :=
    funext (rayleighPDFReal_eq_weibullPDFReal σ)
  rw [hEq]
  exact TauCeti.Probability.integrable_weibullPDFReal 2 (√2 * σ)

/-- At positive scale `0 < σ`, `rayleighPDFReal σ` integrates to `1` over `ℝ`. -/
theorem integral_rayleighPDFReal (hσ : 0 < σ) : ∫ x, rayleighPDFReal σ x = 1 := by
  have hEq : rayleighPDFReal σ = TauCeti.Probability.weibullPDFReal 2 (√2 * σ) :=
    funext (rayleighPDFReal_eq_weibullPDFReal σ)
  rw [hEq]
  exact TauCeti.Probability.integral_weibullPDFReal two_pos
    (mul_pos (Real.sqrt_pos.2 two_pos) hσ)

/-- At positive scale `0 < σ`, `rayleighPDF σ` has total Lebesgue integral `1`. -/
theorem lintegral_rayleighPDF_eq_one (hσ : 0 < σ) : ∫⁻ x, rayleighPDF σ x = 1 := by
  simp_rw [rayleighPDF_eq_ofReal]
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_rayleighPDFReal σ)
      (ae_of_all _ (rayleighPDFReal_nonneg σ)),
    integral_rayleighPDFReal hσ, ENNReal.ofReal_one]

/-- For positive scale `0 < σ`, `rayleighMeasure σ` is a probability measure. -/
theorem isProbabilityMeasure_rayleighMeasure {σ : ℝ} (hσ : 0 < σ) :
    IsProbabilityMeasure (rayleighMeasure σ) := by
  rw [rayleighMeasure_eq_chiMeasure hσ]
  exact TauCeti.Probability.isProbabilityMeasure_chiMeasure two_pos.le hσ

/-- `rayleighMeasure σ` is a probability measure if and only if `0 < σ`. -/
@[simp, grind =]
theorem isProbabilityMeasure_rayleighMeasure_iff {σ : ℝ} :
    IsProbabilityMeasure (rayleighMeasure σ) ↔ 0 < σ := by
  constructor
  · intro hp
    by_contra hσ
    rw [rayleighMeasure_of_scale_nonpos (not_lt.mp hσ)] at hp
    exact not_isProbabilityMeasure_zero hp
  · exact isProbabilityMeasure_rayleighMeasure

/-- Every Rayleigh measure is finite, including the zero measure at nonpositive scale. -/
instance instIsFiniteMeasureRayleighMeasure (σ : ℝ) : IsFiniteMeasure (rayleighMeasure σ) := by
  rw [rayleighMeasure_eq_weibullMeasure]
  infer_instance

/-- Every Rayleigh measure has null singletons (is atomless). -/
instance nullSingletonClass_rayleighMeasure (σ : ℝ) :
    NullSingletonClass (rayleighMeasure σ) := by
  rw [rayleighMeasure_def]
  infer_instance

/-- Every Rayleigh measure assigns zero mass to the nonpositive half-line `(-∞, 0]`. -/
@[simp, grind =]
theorem rayleighMeasure_Iic_zero (σ : ℝ) : rayleighMeasure σ (Iic 0) = 0 := by
  rw [rayleighMeasure_eq_weibullMeasure]
  exact TauCeti.Probability.weibullMeasure_Iic_zero 2 (√2 * σ)

/-- For positive scale `0 < σ`, `rayleighMeasure σ` is concentrated on `(0, ∞)`. -/
theorem ae_pos_rayleighMeasure {σ : ℝ} (hσ : 0 < σ) : ∀ᵐ x ∂rayleighMeasure σ, 0 < x := by
  rw [rayleighMeasure_eq_chiMeasure hσ]
  exact TauCeti.Probability.ae_pos_chiMeasure two_pos

/-- Bundled Rayleigh probability measure on `ℝ` for positive scale `0 < σ`. -/
def rayleighProbabilityMeasure (σ : ℝ) (hσ : 0 < σ) : ProbabilityMeasure ℝ :=
  ⟨rayleighMeasure σ, isProbabilityMeasure_rayleighMeasure hσ⟩

/-- Unfolding formula for `rayleighProbabilityMeasure`. -/
theorem rayleighProbabilityMeasure_def (σ : ℝ) (hσ : 0 < σ) :
    rayleighProbabilityMeasure σ hσ =
      ⟨rayleighMeasure σ, isProbabilityMeasure_rayleighMeasure hσ⟩ := by rfl

/-- Coercing `rayleighProbabilityMeasure σ hσ` to `Measure ℝ` recovers `rayleighMeasure σ`. -/
@[simp, grind =]
theorem coe_rayleighProbabilityMeasure {σ : ℝ} (hσ : 0 < σ) :
    ((rayleighProbabilityMeasure σ hσ : ProbabilityMeasure ℝ) : Measure ℝ) =
      rayleighMeasure σ := by rfl

/-! ### 4. Cumulative distribution function and survival function -/

/-- Upper-tail probability `(rayleighMeasure σ).real (Ioi x) = exp (-x ^ 2 / (2 * σ ^ 2))` for
`0 < σ` and `0 ≤ x`. -/
theorem measureReal_Ioi_rayleighMeasure {σ x : ℝ} (hσ : 0 < σ) (hx : 0 ≤ x) :
    (rayleighMeasure σ).real (Ioi x) = Real.exp (-x ^ 2 / (2 * σ ^ 2)) := by
  have hsqrt2 : (0 : ℝ) < √2 := Real.sqrt_pos.2 two_pos
  have hsq2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt two_pos.le
  have hlam : 0 < √2 * σ := mul_pos hsqrt2 hσ
  rcases hx.eq_or_lt with rfl | hxpos
  · let _ : IsProbabilityMeasure (rayleighMeasure σ) := isProbabilityMeasure_rayleighMeasure hσ
    rw [← compl_Iic, measureReal_compl measurableSet_Iic]
    simp [measureReal_def]
  · rw [rayleighMeasure_eq_weibullMeasure σ,
      TauCeti.Probability.measureReal_Ioi_weibullMeasure two_pos hlam hxpos]
    congr 1
    have hexp2 : (x / (√2 * σ)) ^ (2 : ℝ) = (x / (√2 * σ)) ^ (2 : ℕ) := by norm_cast
    rw [hexp2, div_pow, mul_pow, hsq2]
    ring

/-- Closed-form cumulative distribution function of `rayleighMeasure σ` (`0 < σ`) on all of `ℝ`. -/
theorem cdf_rayleighMeasure {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    cdf (rayleighMeasure σ) x =
      if 0 ≤ x then 1 - Real.exp (-x ^ 2 / (2 * σ ^ 2)) else 0 := by
  have hsqrt2 : (0 : ℝ) < √2 := Real.sqrt_pos.2 two_pos
  have hsq2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt two_pos.le
  have hlam : 0 < √2 * σ := mul_pos hsqrt2 hσ
  rw [rayleighMeasure_eq_weibullMeasure σ,
    TauCeti.Probability.cdf_weibullMeasure_eq two_pos hlam x]
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · simp [hx.le, not_le.mpr hx]
  · simp
  · rw [ite_eq_right (not_le.mpr hx), ite_eq_left hx.le]
    congr 2
    have hexp2 : (x / (√2 * σ)) ^ (2 : ℝ) = (x / (√2 * σ)) ^ (2 : ℕ) := by norm_cast
    rw [hexp2, div_pow, mul_pow, hsq2]
    ring

/-- On `[0, ∞)`, the CDF of `rayleighMeasure σ` (`0 < σ`) equals
`1 - exp (-x ^ 2 / (2 * σ ^ 2))`. -/
@[simp]
theorem cdf_rayleighMeasure_of_nonneg {σ x : ℝ} (hσ : 0 < σ) (hx : 0 ≤ x) :
    cdf (rayleighMeasure σ) x = 1 - Real.exp (-x ^ 2 / (2 * σ ^ 2)) := by
  rw [cdf_rayleighMeasure hσ, ite_eq_left hx]

/-- On `(-∞, 0)`, the CDF of `rayleighMeasure σ` (`0 < σ`) vanishes. -/
@[simp]
theorem cdf_rayleighMeasure_of_neg {σ x : ℝ} (hσ : 0 < σ) (hx : x < 0) :
    cdf (rayleighMeasure σ) x = 0 := by
  rw [cdf_rayleighMeasure hσ, ite_eq_right (not_le.mpr hx)]

/-- A valid Rayleigh law has strictly positive survival probability (`cdf < 1`) at every finite
point `x : ℝ`. -/
theorem cdf_rayleighMeasure_lt_one {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    cdf (rayleighMeasure σ) x < 1 := by
  rw [cdf_rayleighMeasure hσ]
  split_ifs <;> linarith [Real.exp_pos (-x ^ 2 / (2 * σ ^ 2))]

/-- For positive scale `0 < σ`, the CDF of `rayleighMeasure σ` is continuous on `ℝ`. -/
@[fun_prop]
theorem continuous_cdf_rayleighMeasure {σ : ℝ} (hσ : 0 < σ) :
    Continuous (cdf (rayleighMeasure σ)) := by
  let _ : IsProbabilityMeasure (rayleighMeasure σ) := isProbabilityMeasure_rayleighMeasure hσ
  exact Measure.continuous_cdf_of_noAtoms (rayleighMeasure σ)

/-- Unit-scale (`σ = 1`) Rayleigh cumulative distribution function on all of `ℝ`. -/
theorem cdf_rayleighMeasure_one (x : ℝ) :
    cdf (rayleighMeasure 1) x = if 0 ≤ x then 1 - Real.exp (-x ^ 2 / 2) else 0 := by
  simpa using cdf_rayleighMeasure zero_lt_one x

/-- Unit-scale (`σ = 1`) Rayleigh cumulative distribution function on `[0, ∞)`. -/
theorem cdf_rayleighMeasure_one_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    cdf (rayleighMeasure 1) x = 1 - Real.exp (-x ^ 2 / 2) := by
  simpa using cdf_rayleighMeasure_of_nonneg zero_lt_one hx

/-! ### 5. Moments, mean, variance, mode, and witnesses -/

/-- Under a valid Rayleigh law (`0 < σ`), `x ↦ x ^ q` is integrable if and only if `-2 < q`. -/
@[simp]
theorem integrable_rpow_rayleighMeasure_iff {σ : ℝ} (hσ : 0 < σ) (q : ℝ) :
    Integrable (fun x : ℝ ↦ x ^ q) (rayleighMeasure σ) ↔ -2 < q := by
  rw [rayleighMeasure_eq_chiMeasure hσ,
    TauCeti.Probability.integrable_rpow_chiMeasure_iff two_pos hσ q]

/-- Real-power moment of `rayleighMeasure σ` (`0 < σ`) on its exact domain `-2 < q`:
`∫ x, x ^ q ∂rayleighMeasure σ = (√2 * σ) ^ q * Gamma (1 + q / 2)`. -/
theorem integral_rpow_rayleighMeasure {σ : ℝ} (hσ : 0 < σ) {q : ℝ} (hq : -2 < q) :
    ∫ x, x ^ q ∂rayleighMeasure σ = (√2 * σ) ^ q * Real.Gamma (1 + q / 2) := by
  have hlam : 0 < √2 * σ := mul_pos (Real.sqrt_pos.2 two_pos) hσ
  rw [rayleighMeasure_eq_weibullMeasure σ,
    TauCeti.Probability.integral_rpow_weibullMeasure two_pos hlam hq]

/-- Every natural power `x ↦ x ^ n` is integrable under `rayleighMeasure σ` for any `σ : ℝ`
(including the zero measure when `σ ≤ 0`). -/
theorem integrable_pow_rayleighMeasure (σ : ℝ) (n : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ n) (rayleighMeasure σ) := by
  rw [rayleighMeasure_eq_weibullMeasure]
  exact TauCeti.Probability.integrable_pow_weibullMeasure 2 (√2 * σ) n

/-- Raw `n`th moment of `rayleighMeasure σ` (`0 < σ`). -/
theorem integral_pow_rayleighMeasure {σ : ℝ} (hσ : 0 < σ) (n : ℕ) :
    ∫ x, x ^ n ∂rayleighMeasure σ = (√2 * σ) ^ n * Real.Gamma (1 + (n : ℝ) / 2) := by
  have hlam : 0 < √2 * σ := mul_pos (Real.sqrt_pos.2 two_pos) hσ
  rw [rayleighMeasure_eq_weibullMeasure σ,
    TauCeti.Probability.integral_pow_weibullMeasure two_pos hlam n]

/-- Mean of `rayleighMeasure σ` (`0 < σ`): `∫ x, x ∂rayleighMeasure σ = σ * √(π / 2)`. -/
theorem integral_id_rayleighMeasure {σ : ℝ} (hσ : 0 < σ) :
    ∫ x, x ∂rayleighMeasure σ = σ * √(Real.pi / 2) := by
  rw [rayleighMeasure_eq_chiMeasure hσ,
    TauCeti.Probability.integral_id_chiMeasure two_pos.le hσ]
  have h32 : ((2 : ℝ) + 1) / 2 = 1 / 2 + 1 := by ring
  have h1 : (2 : ℝ) / 2 = 1 := by norm_num
  rw [h32, h1, Real.Gamma_add_one (by positivity), Real.Gamma_one_half_eq, Real.Gamma_one, div_one]
  have hsqrt : √2 * (1 / 2 * √Real.pi) = √(Real.pi / 2) := by
    rw [Real.sqrt_div Real.pi_nonneg]
    have hsq2 : √2 * √2 = 2 := Real.mul_self_sqrt two_pos.le
    field_simp [(Real.sqrt_pos.2 two_pos).ne']
    nlinarith [hsq2, Real.sqrt_nonneg Real.pi]
  calc
    σ * √2 * (1 / 2 * √Real.pi) = σ * (√2 * (1 / 2 * √Real.pi)) := by ring
    _ = σ * √(Real.pi / 2) := by rw [hsqrt]

/-- Unit-scale (`σ = 1`) Rayleigh mean: `∫ x, x ∂rayleighMeasure 1 = √(π / 2)`. -/
theorem integral_id_rayleighMeasure_one :
    ∫ x, x ∂rayleighMeasure 1 = √(Real.pi / 2) := by
  simpa using integral_id_rayleighMeasure zero_lt_one

/-- Second moment of `rayleighMeasure σ` (`0 < σ`): `∫ x, x ^ 2 ∂rayleighMeasure σ = 2 * σ ^ 2`. -/
theorem integral_sq_rayleighMeasure {σ : ℝ} (hσ : 0 < σ) :
    ∫ x, x ^ 2 ∂rayleighMeasure σ = 2 * σ ^ 2 := by
  rw [rayleighMeasure_eq_chiMeasure hσ,
    TauCeti.Probability.integral_sq_chiMeasure two_pos.le hσ]
  ring

/-- Unit-scale (`σ = 1`) Rayleigh second moment: `∫ x, x ^ 2 ∂rayleighMeasure 1 = 2`. -/
theorem integral_sq_rayleighMeasure_one :
    ∫ x, x ^ 2 ∂rayleighMeasure 1 = 2 := by
  simpa using integral_sq_rayleighMeasure zero_lt_one

/-- Variance of `rayleighMeasure σ` (`0 < σ`):
`variance id (rayleighMeasure σ) = (2 - π / 2) * σ ^ 2`. -/
theorem variance_id_rayleighMeasure {σ : ℝ} (hσ : 0 < σ) :
    variance id (rayleighMeasure σ) = (2 - Real.pi / 2) * σ ^ 2 := by
  let _ : IsProbabilityMeasure (rayleighMeasure σ) := isProbabilityMeasure_rayleighMeasure hσ
  have hLp : MemLp id 2 (rayleighMeasure σ) :=
    (memLp_two_iff_integrable_sq aestronglyMeasurable_id).2 (integrable_pow_rayleighMeasure σ 2)
  rw [variance_eq_sub hLp]
  simp only [Pi.pow_apply, id_eq, integral_sq_rayleighMeasure hσ, integral_id_rayleighMeasure hσ]
  rw [mul_pow, Real.sq_sqrt (div_nonneg Real.pi_nonneg two_pos.le)]
  ring

/-- Unit-scale (`σ = 1`) Rayleigh variance: `variance id (rayleighMeasure 1) = 2 - π / 2`. -/
theorem variance_id_rayleighMeasure_one :
    variance id (rayleighMeasure 1) = 2 - Real.pi / 2 := by
  simpa using variance_id_rayleighMeasure zero_lt_one

/-- Every exponential moment `x ↦ exp (t * x)` is integrable under `rayleighMeasure σ` at every
scale `σ : ℝ` (including `σ ≤ 0`). -/
theorem integrable_exp_mul_id_rayleighMeasure (σ t : ℝ) :
    Integrable (fun x : ℝ ↦ Real.exp (t * x)) (rayleighMeasure σ) := by
  by_cases hσ : 0 < σ
  · rw [rayleighMeasure_eq_chiMeasure hσ]
    exact TauCeti.Probability.integrable_exp_mul_id_chiMeasure 2 σ t
  · simp [rayleighMeasure_of_scale_nonpos (not_lt.mp hσ)]

/-- The exponential-integrability set of `rayleighMeasure σ` is all of `ℝ`. -/
@[simp]
theorem integrableExpSet_id_rayleighMeasure (σ : ℝ) :
    integrableExpSet id (rayleighMeasure σ) = univ := by
  ext t
  simp only [integrableExpSet, id_eq, mem_ofPred_eq, mem_univ, iff_true]
  exact integrable_exp_mul_id_rayleighMeasure σ t

/-- Value of `rayleighPDFReal σ` at its scale `x = σ` (`0 < σ`): `(σ * √e)⁻¹ = exp (-1 / 2) / σ`. -/
theorem rayleighPDFReal_self {σ : ℝ} (hσ : 0 < σ) :
    rayleighPDFReal σ σ = Real.exp (-1 / 2) / σ := by
  rw [rayleighPDFReal_of_pos hσ hσ]
  have hexp : -σ ^ 2 / (2 * σ ^ 2) = -1 / 2 := by field_simp [hσ.ne']
  rw [hexp]
  field_simp [hσ.ne']

/-- **Global mode at `x = σ`.** For `0 < σ`, `rayleighPDFReal σ` attains its global maximum over
`ℝ` at `x = σ`. -/
theorem rayleighPDFReal_le_self {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    rayleighPDFReal σ x ≤ rayleighPDFReal σ σ := by
  rcases le_or_gt x 0 with hx | hx
  · rw [rayleighPDFReal_of_nonpos hx]
    exact rayleighPDFReal_nonneg σ σ
  · rw [rayleighPDFReal_of_pos hσ hx, rayleighPDFReal_self hσ]
    set u := x / σ
    have hquad : u ≤ (u ^ 2 - 1) / 2 + 1 := by nlinarith [sq_nonneg (u - 1)]
    have hexp_bound : u ≤ Real.exp ((u ^ 2 - 1) / 2) :=
      hquad.trans (Real.add_one_le_exp ((u ^ 2 - 1) / 2))
    have hmul : u * Real.exp (-u ^ 2 / 2) ≤ Real.exp (-1 / 2) := by
      calc
        u * Real.exp (-u ^ 2 / 2)
            ≤ Real.exp ((u ^ 2 - 1) / 2) * Real.exp (-u ^ 2 / 2) :=
              mul_le_mul_of_nonneg_right hexp_bound (Real.exp_pos _).le
        _ = Real.exp (-1 / 2) := by
              rw [← Real.exp_add]
              congr 1
              ring
    have hrewrite : x / σ ^ 2 * Real.exp (-x ^ 2 / (2 * σ ^ 2)) =
        (u * Real.exp (-u ^ 2 / 2)) / σ := by
      have hx_arg : -x ^ 2 / (2 * σ ^ 2) = -u ^ 2 / 2 := by
        dsimp [u]; field_simp [hσ.ne']
      rw [hx_arg]
      dsimp [u]
      field_simp [hσ.ne']
    rw [hrewrite]
    exact div_le_div_of_nonneg_right hmul hσ.le

/-- **Strict uniqueness of the mode at `x = σ`.** For `0 < σ` and `x ≠ σ`,
`rayleighPDFReal σ x < rayleighPDFReal σ σ`. -/
theorem rayleighPDFReal_lt_self_of_ne {σ x : ℝ} (hσ : 0 < σ) (hx_ne : x ≠ σ) :
    rayleighPDFReal σ x < rayleighPDFReal σ σ := by
  rcases le_or_gt x 0 with hx | hx
  · rw [rayleighPDFReal_of_nonpos hx]
    exact (rayleighPDFReal_pos_iff hσ).2 hσ
  · rw [rayleighPDFReal_of_pos hσ hx, rayleighPDFReal_self hσ]
    set u := x / σ
    have hu_ne : u ≠ 1 := by
      dsimp [u]
      exact div_ne_one_of_ne hx_ne
    have hquad_lt : u < (u ^ 2 - 1) / 2 + 1 := by
      have hsq_pos : 0 < (u - 1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hu_ne)
      nlinarith
    have hexp_lt : u < Real.exp ((u ^ 2 - 1) / 2) :=
      hquad_lt.trans_le (Real.add_one_le_exp ((u ^ 2 - 1) / 2))
    have hmul_lt : u * Real.exp (-u ^ 2 / 2) < Real.exp (-1 / 2) := by
      calc
        u * Real.exp (-u ^ 2 / 2)
            < Real.exp ((u ^ 2 - 1) / 2) * Real.exp (-u ^ 2 / 2) :=
              mul_lt_mul_of_pos_right hexp_lt (Real.exp_pos _)
        _ = Real.exp (-1 / 2) := by
              rw [← Real.exp_add]
              congr 1
              ring
    have hrewrite : x / σ ^ 2 * Real.exp (-x ^ 2 / (2 * σ ^ 2)) =
        (u * Real.exp (-u ^ 2 / 2)) / σ := by
      have hx_arg : -x ^ 2 / (2 * σ ^ 2) = -u ^ 2 / 2 := by
        dsimp [u]; field_simp [hσ.ne']
      rw [hx_arg]
      dsimp [u]
      field_simp [hσ.ne']
    rw [hrewrite]
    exact div_lt_div_of_pos_right hmul_lt hσ

/-! ### 6. Non-vacuity and sharpness witnesses -/

/-- Non-vacuity witness: there exists a scale `σ : ℝ` (namely `σ = 1`) for which
`rayleighMeasure σ` is a probability measure. -/
theorem exists_isProbabilityMeasure_rayleighMeasure :
    ∃ σ : ℝ, IsProbabilityMeasure (rayleighMeasure σ) :=
  ⟨1, isProbabilityMeasure_rayleighMeasure zero_lt_one⟩

/-- Sharpness witness: at the boundary scale `σ = 0`, `rayleighMeasure 0` is the zero measure and
therefore not a probability measure. -/
theorem not_isProbabilityMeasure_rayleighMeasure_zero :
    ¬ IsProbabilityMeasure (rayleighMeasure 0) := by
  simp

end ProbabilityTheory
