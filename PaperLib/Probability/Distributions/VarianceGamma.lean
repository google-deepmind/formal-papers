/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.SecondKind
public import PaperLib.Probability.Moments.Kurtosis
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Density
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Moments.Basic
public import TauCeti.Probability.Distributions.Laplace.Basic

import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Connection
import PaperLib.Probability.Distributions.GeneralizedInverseGaussian
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
import TauCeti.Probability.Cdf.Density
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gamma.CharFun
import TauCeti.Probability.Distributions.Gamma.PDF
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Mixture.Basic

/-!
# One-Dimensional Variance--Gamma Distributions

This module develops the four-parameter one-dimensional Variance--Gamma distribution
`ProbabilityTheory.varianceGammaMeasure α β lam μ` on `ℝ`, together with its modified-Bessel
density `ProbabilityTheory.varianceGammaPDFReal`, `ℝ≥0∞` density
`ProbabilityTheory.varianceGammaPDF`, cumulative distribution function
`ProbabilityTheory.varianceGammaCDF`, normal mean--variance mixture representation with Gamma mixing
law `gammaMeasure`, characteristic function, exact exponential integrability domain
`Ioo (-(α + β)) (α - β)`, moment-generating function, `Lᵖ` moments, mean, variance, symmetric
fourth central moment and Pearson kurtosis `3 * (1 + 1 / lam)`, and the $\lambda = 1, \beta = 0$
Laplace reduction (`TauCeti.Probability.laplaceMeasure`).

## Main declarations

* `ProbabilityTheory.varianceGammaGamma`, `ProbabilityTheory.varianceGammaPDFReal`,
  `ProbabilityTheory.varianceGammaPDF`, `ProbabilityTheory.varianceGammaMeasure`,
  `ProbabilityTheory.varianceGammaCDF`: skewness-adjusted scale parameter
  $\gamma = \sqrt{\alpha^2 - \beta^2}$, modified-Bessel Lebesgue densities, measure, and CDF.
* `ProbabilityTheory.bind_gammaMeasure_gaussianReal_eq_varianceGammaMeasure`,
  `ProbabilityTheory.varianceGammaMeasure_eq_bind_gammaMeasure`: exact equivalence with a
  Gamma-mixed normal mean--variance mixture (`gammaMeasure lam r` mixed with `gaussianReal`).
* `ProbabilityTheory.isProbabilityMeasure_varianceGammaMeasure`,
  `ProbabilityTheory.isProbabilityMeasure_varianceGammaMeasure_iff`,
  `ProbabilityTheory.integrable_varianceGammaPDFReal`,
  `ProbabilityTheory.integral_varianceGammaPDFReal_eq_one`,
  `ProbabilityTheory.cdf_varianceGammaMeasure_eq_varianceGammaCDF`: normalization, probability
  characterization, `HasPDF`, and CDF identity.
* `ProbabilityTheory.charFun_varianceGammaMeasure`,
  `ProbabilityTheory.integrableExpSet_id_varianceGammaMeasure`,
  `ProbabilityTheory.mgf_id_varianceGammaMeasure`: characteristic function, exact MGF strip, and
  moment-generating function.
* `ProbabilityTheory.memLp_id_varianceGammaMeasure`,
  `ProbabilityTheory.integral_id_varianceGammaMeasure`,
  `ProbabilityTheory.variance_id_varianceGammaMeasure`,
  `ProbabilityTheory.centralMoment_four_id_varianceGammaMeasure_zero_beta`,
  `ProbabilityTheory.pearsonKurtosis_id_varianceGammaMeasure_zero_beta`,
  `ProbabilityTheory.varianceGammaPDFReal_one_zero`,
  `ProbabilityTheory.varianceGammaMeasure_one_zero_eq_laplaceMeasure`: exact moments, heavy-tailed
  kurtosis, Laplace reduction, and concrete witnesses.

## References

* John Fry, Mark Austin, Silvio Fanzon, *Elementary econometric and strategic analysis of
  curling matches*, arXiv:2406.18601 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal ProbabilityTheory Real Topology

namespace ProbabilityTheory

/-! ### Definitions, nonnegativity, measurability, and symmetry -/

/-- Auxiliary parameter $\gamma = \sqrt{\alpha^2 - \beta^2}$ of the one-dimensional
Variance--Gamma distribution. -/
def varianceGammaGamma (α β : ℝ) : ℝ :=
  √(α ^ 2 - β ^ 2)

/-- Definitional unfolding of `ProbabilityTheory.varianceGammaGamma`. -/
theorem varianceGammaGamma_def (α β : ℝ) :
    varianceGammaGamma α β = √(α ^ 2 - β ^ 2) := by
  rfl

private lemma sq_sub_sq_pos_of_abs_lt {α β : ℝ} (hβ : |β| < α) : 0 < α ^ 2 - β ^ 2 := by
  have hα : 0 < α := lt_of_le_of_lt (abs_nonneg β) hβ
  have hsq : β ^ 2 < α ^ 2 := by
    have h1 : |β| < |α| := by rwa [abs_of_pos hα]
    exact sq_lt_sq.mpr h1
  exact sub_pos.mpr hsq

/-- When $|\beta| < \alpha$, $\gamma = \sqrt{\alpha^2 - \beta^2} > 0$. -/
theorem varianceGammaGamma_pos {α β : ℝ} (hβ : |β| < α) :
    0 < varianceGammaGamma α β :=
  Real.sqrt_pos.mpr (sq_sub_sq_pos_of_abs_lt hβ)

/-- Negating the skewness parameter leaves `varianceGammaGamma` invariant. -/
@[simp]
theorem varianceGammaGamma_neg_right (α β : ℝ) :
    varianceGammaGamma α (-β) = varianceGammaGamma α β := by
  simp [varianceGammaGamma_def]

/-- Real-valued Lebesgue density of the one-dimensional Variance--Gamma distribution
$\mathrm{VG}(\alpha, \beta, \lambda, \mu)$, totalized to `0` outside `{|β| < α ∧ 0 < lam}`. -/
def varianceGammaPDFReal (α β lam μ x : ℝ) : ℝ :=
  if |β| < α ∧ 0 < lam then
    (varianceGammaGamma α β) ^ (2 * lam) / (√Real.pi * Real.Gamma lam) *
      (|x - μ| / (2 * α)) ^ (lam - 1 / 2) * Real.exp (β * (x - μ)) *
      Real.besselK (lam - 1 / 2) (α * |x - μ|)
  else 0

/-- Definitional unfolding of `ProbabilityTheory.varianceGammaPDFReal`. -/
theorem varianceGammaPDFReal_def (α β lam μ x : ℝ) :
    varianceGammaPDFReal α β lam μ x =
      if |β| < α ∧ 0 < lam then
        (varianceGammaGamma α β) ^ (2 * lam) / (√Real.pi * Real.Gamma lam) *
          (|x - μ| / (2 * α)) ^ (lam - 1 / 2) * Real.exp (β * (x - μ)) *
          Real.besselK (lam - 1 / 2) (α * |x - μ|)
      else 0 := by
  rfl

/-- Closed formula for `varianceGammaPDFReal` on the valid parameter domain `|β| < α`, `0 < lam`. -/
theorem varianceGammaPDFReal_of_mem {α β lam : ℝ} (hβ : |β| < α) (hlam : 0 < lam)
    (μ x : ℝ) :
    varianceGammaPDFReal α β lam μ x =
      (varianceGammaGamma α β) ^ (2 * lam) / (√Real.pi * Real.Gamma lam) *
        (|x - μ| / (2 * α)) ^ (lam - 1 / 2) * Real.exp (β * (x - μ)) *
        Real.besselK (lam - 1 / 2) (α * |x - μ|) := by
  simp [varianceGammaPDFReal_def, hβ, hlam]

/-- Outside `{|β| < α ∧ 0 < lam}`, `varianceGammaPDFReal` vanishes identically. -/
@[simp]
theorem varianceGammaPDFReal_of_not_mem {α β lam : ℝ} (h : ¬(|β| < α ∧ 0 < lam))
    (μ x : ℝ) :
    varianceGammaPDFReal α β lam μ x = 0 := by
  simp [varianceGammaPDFReal_def, h]

private lemma besselK_nonneg_vg (ν z : ℝ) : 0 ≤ Real.besselK ν z := by
  rw [Real.besselK_def]
  exact setIntegral_nonneg measurableSet_Ioi fun t _ ↦
    mul_nonneg (Real.exp_pos _).le (Real.cosh_pos _).le

/-- `varianceGammaPDFReal` is everywhere nonnegative for all parameters. -/
theorem varianceGammaPDFReal_nonneg (α β lam μ x : ℝ) :
    0 ≤ varianceGammaPDFReal α β lam μ x := by
  by_cases h : |β| < α ∧ 0 < lam
  · rw [varianceGammaPDFReal_of_mem h.1 h.2]
    have hα : 0 < α := lt_of_le_of_lt (abs_nonneg β) h.1
    have hγ : 0 < varianceGammaGamma α β := varianceGammaGamma_pos h.1
    have hG : 0 < Real.Gamma lam := Real.Gamma_pos_of_pos h.2
    refine mul_nonneg (mul_nonneg (mul_nonneg ?_ ?_) (Real.exp_pos _).le)
      (besselK_nonneg_vg _ _)
    · positivity
    · exact Real.rpow_nonneg (by positivity) _
  · rw [varianceGammaPDFReal_of_not_mem h]

/-- `varianceGammaPDFReal` is strictly positive whenever `|β| < α`, `0 < lam`, and `x ≠ μ`. -/
theorem varianceGammaPDFReal_pos {α β lam μ x : ℝ} (hβ : |β| < α) (hlam : 0 < lam)
    (hx : x ≠ μ) :
    0 < varianceGammaPDFReal α β lam μ x := by
  rw [varianceGammaPDFReal_of_mem hβ hlam]
  have hα : 0 < α := lt_of_le_of_lt (abs_nonneg β) hβ
  have hγ : 0 < varianceGammaGamma α β := varianceGammaGamma_pos hβ
  have hG : 0 < Real.Gamma lam := Real.Gamma_pos_of_pos hlam
  have hsub : 0 < |x - μ| := abs_pos.mpr (sub_ne_zero.mpr hx)
  refine mul_pos (mul_pos (mul_pos ?_ ?_) (Real.exp_pos _))
    (Real.besselK_pos (lam - 1 / 2) (mul_pos hα hsub))
  · positivity
  · exact Real.rpow_pos_of_pos (div_pos hsub (by positivity)) _

/-- Reflection identity around the location `μ`: negating the displacement negates `β`. -/
theorem varianceGammaPDFReal_neg_sub (α β lam μ x : ℝ) :
    varianceGammaPDFReal α β lam μ (2 * μ - x) =
      varianceGammaPDFReal α (-β) lam μ x := by
  have hdom : (|β| < α ∧ 0 < lam) ↔ (|-β| < α ∧ 0 < lam) := by simp [abs_neg]
  by_cases h : |β| < α ∧ 0 < lam
  · have h' : |-β| < α ∧ 0 < lam := hdom.mp h
    rw [varianceGammaPDFReal_of_mem h.1 h.2, varianceGammaPDFReal_of_mem h'.1 h'.2]
    have hsub : 2 * μ - x - μ = -(x - μ) := by ring
    simp only [hsub, abs_neg, varianceGammaGamma_neg_right, mul_neg, neg_mul]
  · have h' : ¬(|-β| < α ∧ 0 < lam) := mt hdom.mpr h
    rw [varianceGammaPDFReal_of_not_mem h, varianceGammaPDFReal_of_not_mem h']

/-- `ℝ≥0∞`-valued Lebesgue density of the one-dimensional Variance--Gamma distribution. -/
def varianceGammaPDF (α β lam μ x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (varianceGammaPDFReal α β lam μ x)

/-- `varianceGammaPDF` is `ENNReal.ofReal` of `varianceGammaPDFReal`. -/
theorem varianceGammaPDF_eq_ofReal (α β lam μ x : ℝ) :
    varianceGammaPDF α β lam μ x = ENNReal.ofReal (varianceGammaPDFReal α β lam μ x) := by
  rfl

/-- Outside `{|β| < α ∧ 0 < lam}`, `varianceGammaPDF` vanishes identically. -/
@[simp]
theorem varianceGammaPDF_of_not_mem {α β lam : ℝ} (h : ¬(|β| < α ∧ 0 < lam)) (μ x : ℝ) :
    varianceGammaPDF α β lam μ x = 0 := by
  rw [varianceGammaPDF_eq_ofReal, varianceGammaPDFReal_of_not_mem h, ENNReal.ofReal_zero]

/-- Coercing `varianceGammaPDF` back to `ℝ` recovers `varianceGammaPDFReal`. -/
@[simp]
theorem toReal_varianceGammaPDF (α β lam μ x : ℝ) :
    (varianceGammaPDF α β lam μ x).toReal = varianceGammaPDFReal α β lam μ x :=
  ENNReal.toReal_ofReal (varianceGammaPDFReal_nonneg α β lam μ x)

private lemma measurable_besselK_right_vg (ν : ℝ) : Measurable (Real.besselK ν) := by
  have h : Real.besselK ν = fun x ↦
      ∫ t in Ioi (0 : ℝ), Real.exp (-x * Real.cosh t) * Real.cosh (ν * t) :=
    funext (Real.besselK_def ν)
  rw [h]
  exact (show Continuous fun q : ℝ × ℝ ↦
      Real.exp (-q.1 * Real.cosh q.2) * Real.cosh (ν * q.2) by fun_prop)
    |>.stronglyMeasurable.integral_prod_right.measurable

/-- `varianceGammaPDFReal α β lam μ` is Borel measurable for all parameters. -/
@[fun_prop]
theorem measurable_varianceGammaPDFReal (α β lam μ : ℝ) :
    Measurable (varianceGammaPDFReal α β lam μ) := by
  by_cases h : |β| < α ∧ 0 < lam
  · have heq : varianceGammaPDFReal α β lam μ = fun x ↦
        (varianceGammaGamma α β) ^ (2 * lam) / (√Real.pi * Real.Gamma lam) *
          (|x - μ| / (2 * α)) ^ (lam - 1 / 2) * Real.exp (β * (x - μ)) *
          Real.besselK (lam - 1 / 2) (α * |x - μ|) :=
      funext (varianceGammaPDFReal_of_mem h.1 h.2 μ)
    rw [heq]
    exact (((measurable_const.mul (by fun_prop)).mul (by fun_prop)).mul
      ((measurable_besselK_right_vg (lam - 1 / 2)).comp (by fun_prop)))
  · have heq : varianceGammaPDFReal α β lam μ = 0 := funext (varianceGammaPDFReal_of_not_mem h μ)
    rw [heq]
    exact measurable_zero

/-- `varianceGammaPDF α β lam μ` is measurable for all parameters. -/
@[fun_prop]
theorem measurable_varianceGammaPDF (α β lam μ : ℝ) :
    Measurable (varianceGammaPDF α β lam μ) :=
  (measurable_varianceGammaPDFReal α β lam μ).ennreal_ofReal

/-- One-dimensional Variance--Gamma measure on `ℝ`, defined as Lebesgue measure with density
`varianceGammaPDF α β lam μ`. Outside `{|β| < α ∧ 0 < lam}`, it reduces to `0`. -/
def varianceGammaMeasure (α β lam μ : ℝ) : Measure ℝ :=
  volume.withDensity (varianceGammaPDF α β lam μ)

/-- Unfolds `varianceGammaMeasure` to `volume.withDensity (varianceGammaPDF α β lam μ)`. -/
theorem varianceGammaMeasure_eq_withDensity (α β lam μ : ℝ) :
    varianceGammaMeasure α β lam μ = volume.withDensity (varianceGammaPDF α β lam μ) := by
  rfl

/-- Outside `{|β| < α ∧ 0 < lam}`, `varianceGammaMeasure` is the zero measure. -/
@[simp]
theorem varianceGammaMeasure_of_not_mem {α β lam : ℝ} (h : ¬(|β| < α ∧ 0 < lam)) (μ : ℝ) :
    varianceGammaMeasure α β lam μ = 0 := by
  rw [varianceGammaMeasure_eq_withDensity,
    show varianceGammaPDF α β lam μ = 0 from funext (varianceGammaPDF_of_not_mem h μ),
    withDensity_zero]

instance (α β lam μ : ℝ) : NullSingletonClass (varianceGammaMeasure α β lam μ) := by
  rw [varianceGammaMeasure_eq_withDensity]
  infer_instance

/-- Cumulative distribution function $\mathrm{VG}_{\alpha,\beta,\lambda,\mu}(x) =
\int_{-\infty}^x f(t)\,dt$ of the one-dimensional Variance--Gamma distribution. -/
def varianceGammaCDF (α β lam μ x : ℝ) : ℝ :=
  ∫ t in Iic x, varianceGammaPDFReal α β lam μ t

/-- Definitional unfolding of `ProbabilityTheory.varianceGammaCDF`. -/
theorem varianceGammaCDF_def (α β lam μ x : ℝ) :
    varianceGammaCDF α β lam μ x = ∫ t in Iic x, varianceGammaPDFReal α β lam μ t := by
  rfl

/-! ### Gamma--Gaussian normal mean--variance mixture equivalence -/

private lemma gammaPDFReal_mul_gaussianPDFReal_eq_gigKernel {lam r σ μ₀ θ x n : ℝ}
    (hσ : 0 < σ) (hn : 0 < n) :
    gammaPDFReal lam r n * gaussianPDFReal (μ₀ + n * θ) (Real.toNNReal (n * σ ^ 2)) x =
      (r ^ lam * Real.exp ((θ / σ ^ 2) * (x - μ₀)) /
          (√(2 * Real.pi) * σ * Real.Gamma lam)) *
        gigKernel (lam - 1 / 2) (2 * r + θ ^ 2 / σ ^ 2) ((x - μ₀) ^ 2 / σ ^ 2) n := by
  have hvar : 0 < n * σ ^ 2 := by positivity
  rw [TauCeti.Probability.gammaPDFReal_of_nonneg hn.le, gaussianPDFReal,
    Real.coe_toNNReal _ hvar.le, gigKernel_of_pos _ _ _ hn]
  have hsqrt : √(2 * Real.pi * (n * σ ^ 2)) = √(2 * Real.pi) * σ * n ^ (1 / 2 : ℝ) := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul hn.le, Real.sqrt_sq hσ.le,
      Real.sqrt_eq_rpow n]
    ring
  have hpow : n ^ (lam - 1) * (n ^ (1 / 2 : ℝ))⁻¹ = n ^ (lam - 1 / 2 - 1) := by
    rw [← Real.rpow_neg hn.le, ← Real.rpow_add hn]
    congr 1
    ring
  have hexp :
      Real.exp (-(r * n)) * Real.exp (-(x - (μ₀ + n * θ)) ^ 2 / (2 * (n * σ ^ 2))) =
        Real.exp ((θ / σ ^ 2) * (x - μ₀)) *
          Real.exp (-((2 * r + θ ^ 2 / σ ^ 2) * n + ((x - μ₀) ^ 2 / σ ^ 2) / n) / 2) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    field_simp [hn.ne', hσ.ne']
    ring
  rw [hsqrt, mul_inv, mul_inv]
  calc
    r ^ lam / Real.Gamma lam * n ^ (lam - 1) * Real.exp (-(r * n)) *
        (((√(2 * Real.pi))⁻¹ * σ⁻¹ * (n ^ (1 / 2 : ℝ))⁻¹) *
          Real.exp (-(x - (μ₀ + n * θ)) ^ 2 / (2 * (n * σ ^ 2)))) =
      (r ^ lam / (√(2 * Real.pi) * σ * Real.Gamma lam)) *
        (n ^ (lam - 1) * (n ^ (1 / 2 : ℝ))⁻¹) *
        (Real.exp (-(r * n)) * Real.exp (-(x - (μ₀ + n * θ)) ^ 2 / (2 * (n * σ ^ 2)))) := by
      ring
    _ = (r ^ lam * Real.exp ((θ / σ ^ 2) * (x - μ₀)) /
          (√(2 * Real.pi) * σ * Real.Gamma lam)) *
        (n ^ (lam - 1 / 2 - 1) *
          Real.exp (-((2 * r + θ ^ 2 / σ ^ 2) * n + ((x - μ₀) ^ 2 / σ ^ 2) / n) / 2)) := by
      rw [hpow, hexp]
      ring

private lemma vg_prefactor_mul_gigNormConst {lam r σ μ₀ θ x : ℝ}
    (hlam : 0 < lam) (hr : 0 < r) (hσ : 0 < σ) (hx : x ≠ μ₀) :
    (r ^ lam * Real.exp ((θ / σ ^ 2) * (x - μ₀)) /
        (√(2 * Real.pi) * σ * Real.Gamma lam)) *
      gigNormConst (lam - 1 / 2) (2 * r + θ ^ 2 / σ ^ 2) ((x - μ₀) ^ 2 / σ ^ 2) =
      varianceGammaPDFReal (√(2 * r / σ ^ 2 + (θ / σ ^ 2) ^ 2)) (θ / σ ^ 2) lam μ₀ x := by
  set α : ℝ := √(2 * r / σ ^ 2 + (θ / σ ^ 2) ^ 2)
  set β : ℝ := θ / σ ^ 2
  set a : ℝ := 2 * r + θ ^ 2 / σ ^ 2
  set b : ℝ := (x - μ₀) ^ 2 / σ ^ 2
  have ha : 0 < a := by positivity
  have hsub : 0 < |x - μ₀| := abs_pos.mpr (sub_ne_zero.mpr hx)
  have hβ : |β| < α := by
    rw [← Real.sqrt_sq_eq_abs β]
    exact Real.sqrt_lt_sqrt (sq_nonneg β)
      (by dsimp [β]; linarith [show 0 < 2 * r / σ ^ 2 by positivity])
  have hα : 0 < α := lt_of_le_of_lt (abs_nonneg β) hβ
  have hα_sq : α ^ 2 = a / σ ^ 2 := by
    rw [Real.sq_sqrt (by positivity)]
    dsimp [a, β]
    field_simp [hσ.ne']
  have hγ_sq : varianceGammaGamma α β ^ 2 = 2 * r / σ ^ 2 := by
    have hα_def : α ^ 2 = 2 * r / σ ^ 2 + β ^ 2 := Real.sq_sqrt (by positivity)
    rw [varianceGammaGamma_def, Real.sq_sqrt (by linarith [show 0 < 2 * r / σ ^ 2 by positivity]),
      hα_def]
    ring
  have hγ_pow : (varianceGammaGamma α β) ^ (2 * lam) = r ^ lam * (2 / σ ^ 2) ^ lam := by
    have hγpos : 0 < varianceGammaGamma α β := varianceGammaGamma_pos hβ
    rw [Real.rpow_mul hγpos.le, Real.rpow_two, hγ_sq,
      show 2 * r / σ ^ 2 = r * (2 / σ ^ 2) by ring, Real.mul_rpow hr.le (by positivity)]
  have hab_sqrt : √(a * b) = α * |x - μ₀| := by
    have hab_eq : a * b = (α * |x - μ₀|) ^ 2 := by
      rw [mul_pow, hα_sq, sq_abs]
      dsimp [b]
      ring
    rw [hab_eq, Real.sqrt_sq (mul_nonneg hα.le hsub.le)]
  have hba_eq : b / a = (|x - μ₀| / (2 * α) * (2 / σ ^ 2)) ^ 2 := by
    rw [mul_pow, div_pow, div_pow, mul_pow, sq_abs, hα_sq]
    dsimp [b]
    field_simp [ha.ne', hσ.ne']
  have hba_pow : (b / a) ^ ((lam - 1 / 2) / 2) =
      (|x - μ₀| / (2 * α)) ^ (lam - 1 / 2) * (2 / σ ^ 2) ^ (lam - 1 / 2) := by
    rw [hba_eq, ← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity),
      show ((2 : ℕ) : ℝ) * ((lam - 1 / 2) / 2) = lam - 1 / 2 by ring,
      Real.mul_rpow (by positivity) (by positivity)]
  have h2σ : (2 / √(2 * Real.pi) / σ) * (2 / σ ^ 2) ^ (lam - 1 / 2) =
      (2 / σ ^ 2) ^ lam / √Real.pi := by
    have hsqrt2 : (2 : ℝ) / √(2 * Real.pi) / σ = √(2 / σ ^ 2) / √Real.pi := by
      have h2ne : (0 : ℝ) < √2 := Real.sqrt_pos.mpr two_pos
      have hpine : (0 : ℝ) < √Real.pi := Real.sqrt_pos.mpr Real.pi_pos
      rw [Real.sqrt_mul zero_le_two, Real.sqrt_div zero_le_two, Real.sqrt_sq hσ.le,
        div_div, div_div, div_eq_div_iff (by positivity) (by positivity)]
      calc
        2 * (σ * √Real.pi) = (√2 * √2) * (σ * √Real.pi) := by
          rw [Real.mul_self_sqrt zero_le_two]
        _ = √2 * (√2 * √Real.pi * σ) := by ring
    rw [hsqrt2, Real.sqrt_eq_rpow, div_mul_eq_mul_div,
      ← Real.rpow_add (by positivity : 0 < 2 / σ ^ 2),
      show (1 / 2 : ℝ) + (lam - 1 / 2) = lam by ring]
  rw [varianceGammaPDFReal_of_mem hβ hlam, gigNormConst_def, hab_sqrt, hba_pow, hγ_pow]
  have hGne : Real.Gamma lam ≠ 0 := (Real.Gamma_pos_of_pos hlam).ne'
  have hpine : √Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have h2pine : √(2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  calc
    r ^ lam * Real.exp (β * (x - μ₀)) / (√(2 * Real.pi) * σ * Real.Gamma lam) *
        (2 * ((|x - μ₀| / (2 * α)) ^ (lam - 1 / 2) * (2 / σ ^ 2) ^ (lam - 1 / 2)) *
          Real.besselK (lam - 1 / 2) (α * |x - μ₀|)) =
      r ^ lam * ((2 / √(2 * Real.pi) / σ) * (2 / σ ^ 2) ^ (lam - 1 / 2)) / Real.Gamma lam *
        (|x - μ₀| / (2 * α)) ^ (lam - 1 / 2) * Real.exp (β * (x - μ₀)) *
        Real.besselK (lam - 1 / 2) (α * |x - μ₀|) := by
      field_simp [h2pine, hσ.ne', hGne]
    _ = r ^ lam * (2 / σ ^ 2) ^ lam / (√Real.pi * Real.Gamma lam) *
          (|x - μ₀| / (2 * α)) ^ (lam - 1 / 2) * Real.exp (β * (x - μ₀)) *
          Real.besselK (lam - 1 / 2) (α * |x - μ₀|) := by
      rw [h2σ]
      field_simp [hpine, hGne]

/-- **Normal mean--variance mixture representation**: mixing `gaussianReal (μ₀ + n * θ) (n * σ^2)`
against a Gamma law `gammaMeasure lam r` yields the Variance--Gamma measure with
`α = √(2 * r / σ ^ 2 + (θ / σ ^ 2) ^ 2)` and `β = θ / σ ^ 2`. -/
theorem bind_gammaMeasure_gaussianReal_eq_varianceGammaMeasure
    {lam r σ : ℝ} (hlam : 0 < lam) (hr : 0 < r) (hσ : 0 < σ) (μ₀ θ : ℝ) :
    (gammaMeasure lam r).bind
        (fun n ↦ gaussianReal (μ₀ + n * θ) (Real.toNNReal (n * σ ^ 2))) =
      varianceGammaMeasure (√(2 * r / σ ^ 2 + (θ / σ ^ 2) ^ 2)) (θ / σ ^ 2) lam μ₀ := by
  set α : ℝ := √(2 * r / σ ^ 2 + (θ / σ ^ 2) ^ 2)
  set β : ℝ := θ / σ ^ 2
  let K : ℝ → Measure ℝ := fun n ↦ gaussianReal (μ₀ + n * θ) (Real.toNNReal (n * σ ^ 2))
  have hK : Measurable K :=
    measurable_gaussianReal.comp
      ((measurable_const.add (measurable_id.mul measurable_const)).prodMk
        (measurable_real_toNNReal.comp (measurable_id.mul measurable_const)))
  ext s hs
  rw [Measure.bind_apply hs hK.aemeasurable,
    TauCeti.Probability.gammaMeasure_eq_withDensity_restrict_Ioi lam r,
    lintegral_withDensity_eq_lintegral_mul₀ (μ := volume.restrict (Ioi (0 : ℝ)))
      (TauCeti.Probability.measurable_gammaPDF lam r).aemeasurable
      (show AEMeasurable (fun n ↦ K n s) _ from ((Measure.measurable_coe hs).comp hK).aemeasurable)]
  have hinner :
      (∫⁻ n in Ioi (0 : ℝ), gammaPDF lam r n * K n s) =
        ∫⁻ n in Ioi (0 : ℝ),
          ∫⁻ x in s, gammaPDF lam r n *
            gaussianPDF (μ₀ + n * θ) (Real.toNNReal (n * σ ^ 2)) x := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun n (hn : 0 < n) ↦ ?_
    have hv : Real.toNNReal (n * σ ^ 2) ≠ 0 := by
      rw [← NNReal.coe_ne_zero, Real.coe_toNNReal _ (by positivity)]
      positivity
    rw [show K n s = ∫⁻ x in s, gaussianPDF (μ₀ + n * θ) (Real.toNNReal (n * σ ^ 2)) x from
        gaussianReal_apply _ hv s,
      ← lintegral_const_mul _ (measurable_gaussianPDF _ _)]
  have hmap : Measurable (fun q : ℝ × ℝ ↦
      (μ₀ + q.1 * θ, (Real.toNNReal (q.1 * σ ^ 2), q.2))) :=
    (measurable_const.add (measurable_fst.mul measurable_const)).prodMk
      ((measurable_real_toNNReal.comp (measurable_fst.mul measurable_const)).prodMk
        measurable_snd)
  have hprod_meas :
      AEMeasurable (Function.uncurry fun n x ↦
          gammaPDF lam r n * gaussianPDF (μ₀ + n * θ) (Real.toNNReal (n * σ ^ 2)) x)
        ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict s)) :=
    (((TauCeti.Probability.measurable_gammaPDF lam r).comp measurable_fst).mul
      (measurable_uncurry_gaussianPDF.comp hmap)).aemeasurable
  dsimp only [Pi.mul_apply]
  rw [hinner, lintegral_lintegral_swap hprod_meas, varianceGammaMeasure_eq_withDensity,
    withDensity_apply _ hs]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae ((volume : Measure ℝ).ae_ne μ₀)] with x (hx : x ≠ μ₀)
  set a : ℝ := 2 * r + θ ^ 2 / σ ^ 2
  set b : ℝ := (x - μ₀) ^ 2 / σ ^ 2
  set C : ℝ := r ^ lam * Real.exp (β * (x - μ₀)) / (√(2 * Real.pi) * σ * Real.Gamma lam)
  have ha : 0 < a := by positivity
  have hb : 0 < b := div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hx)) (sq_pos_of_pos hσ)
  have hC : 0 ≤ C := by
    have hG : 0 ≤ Real.Gamma lam := (Real.Gamma_pos_of_pos hlam).le
    positivity
  have hcongr :
      (∫⁻ n in Ioi (0 : ℝ),
          gammaPDF lam r n * gaussianPDF (μ₀ + n * θ) (Real.toNNReal (n * σ ^ 2)) x) =
        ∫⁻ n in Ioi (0 : ℝ), ENNReal.ofReal C * ENNReal.ofReal (gigKernel (lam - 1 / 2) a b n) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun n (hn : 0 < n) ↦ ?_
    have hgp : gammaPDF lam r n = ENNReal.ofReal (gammaPDFReal lam r n) := by
      rw [gammaPDF_eq, TauCeti.Probability.gammaPDFReal_of_nonneg hn.le]
      simp [hn.le]
    rw [hgp, gaussianPDF_def]
    dsimp only
    rw [← ENNReal.ofReal_mul (gammaPDFReal_nonneg hlam hr n),
      ← ENNReal.ofReal_mul hC, gammaPDFReal_mul_gaussianPDFReal_eq_gigKernel hσ hn]
  rw [hcongr, lintegral_const_mul _ (measurable_gigKernel _ _ _).ennreal_ofReal,
    ← ofReal_integral_eq_lintegral_ofReal (integrableOn_gigKernel_Ioi (lam - 1 / 2) ha hb)
      (ae_of_all _ (gigKernel_nonneg _ _ _)),
    integral_gigKernel_Ioi (lam - 1 / 2) ha hb, ← ENNReal.ofReal_mul hC,
    vg_prefactor_mul_gigNormConst hlam hr hσ hx, varianceGammaPDF_eq_ofReal]

private lemma measurable_vgMixtureKernel (μ θ v₀ : ℝ) :
    Measurable (fun n : ℝ ↦ gaussianReal (μ + n * θ) (Real.toNNReal (n * v₀))) :=
  measurable_gaussianReal.comp
    ((measurable_const.add (measurable_id.mul measurable_const)).prodMk
      (measurable_real_toNNReal.comp (measurable_id.mul measurable_const)))

/-- Every nondegenerate Variance--Gamma law `varianceGammaMeasure α β lam μ` (`|β| < α`,
`0 < lam`) equals a Gamma(lam, 1)-mixed normal mean--variance mixture. -/
theorem varianceGammaMeasure_eq_bind_gammaMeasure {α β lam : ℝ} (hβ : |β| < α) (hlam : 0 < lam)
    (μ : ℝ) :
    varianceGammaMeasure α β lam μ =
      (gammaMeasure lam 1).bind
        (fun n ↦ gaussianReal (μ + n * (2 * β / (α ^ 2 - β ^ 2)))
          (Real.toNNReal (n * (2 / (α ^ 2 - β ^ 2))))) := by
  have hγsq : 0 < α ^ 2 - β ^ 2 := sq_sub_sq_pos_of_abs_lt hβ
  set σ : ℝ := √(2 / (α ^ 2 - β ^ 2))
  set θ : ℝ := 2 * β / (α ^ 2 - β ^ 2)
  have hσ : 0 < σ := Real.sqrt_pos.mpr (by positivity)
  have hσsq : σ ^ 2 = 2 / (α ^ 2 - β ^ 2) := Real.sq_sqrt (by positivity)
  have hβeq : θ / σ ^ 2 = β := by
    rw [hσsq]
    dsimp [θ]
    field_simp [hγsq.ne']
  have hαeq : √(2 * 1 / σ ^ 2 + (θ / σ ^ 2) ^ 2) = α := by
    rw [hβeq, hσsq, show 2 * 1 / (2 / (α ^ 2 - β ^ 2)) + β ^ 2 = α ^ 2 by
      field_simp [hγsq.ne']; ring]
    exact Real.sqrt_sq (lt_of_le_of_lt (abs_nonneg β) hβ).le
  have hbind := bind_gammaMeasure_gaussianReal_eq_varianceGammaMeasure hlam one_pos hσ μ θ
  rw [hαeq, hβeq, hσsq] at hbind
  exact hbind.symm

/-! ### Normalization, density interface, and cumulative distribution function -/

/-- When `|β| < α` and `0 < lam`, `varianceGammaMeasure α β lam μ` is a probability measure. -/
theorem isProbabilityMeasure_varianceGammaMeasure {α β lam : ℝ} (hβ : |β| < α) (hlam : 0 < lam)
    (μ : ℝ) :
    IsProbabilityMeasure (varianceGammaMeasure α β lam μ) := by
  rw [varianceGammaMeasure_eq_bind_gammaMeasure hβ hlam μ]
  have _ : IsProbabilityMeasure (gammaMeasure lam 1) :=
    ProbabilityTheory.isProbabilityMeasure_gammaMeasure hlam one_pos
  exact MeasureTheory.isProbabilityMeasure_bind
    (measurable_gaussianReal.comp
      ((measurable_const.add (measurable_id.mul measurable_const)).prodMk
        (measurable_real_toNNReal.comp (measurable_id.mul measurable_const)))).aemeasurable
    (ae_of_all _ fun _ ↦ inferInstance)

/-- Characterization of when `varianceGammaMeasure α β lam μ` is a probability measure. -/
@[simp]
theorem isProbabilityMeasure_varianceGammaMeasure_iff (α β lam μ : ℝ) :
    IsProbabilityMeasure (varianceGammaMeasure α β lam μ) ↔ |β| < α ∧ 0 < lam := by
  refine ⟨fun h ↦ ?_, fun h ↦ isProbabilityMeasure_varianceGammaMeasure h.1 h.2 μ⟩
  by_contra hnot
  have hu := h.measure_univ
  rw [varianceGammaMeasure_of_not_mem hnot] at hu
  simp at hu

instance (α β lam μ : ℝ) : IsFiniteMeasure (varianceGammaMeasure α β lam μ) := by
  by_cases h : |β| < α ∧ 0 < lam
  · have _ : IsProbabilityMeasure (varianceGammaMeasure α β lam μ) :=
      isProbabilityMeasure_varianceGammaMeasure h.1 h.2 μ
    infer_instance
  · rw [varianceGammaMeasure_of_not_mem h]
    infer_instance

/-- The real Variance--Gamma density `varianceGammaPDFReal α β lam μ` is Lebesgue integrable on
`ℝ` for all parameters. -/
theorem integrable_varianceGammaPDFReal (α β lam μ : ℝ) :
    Integrable (varianceGammaPDFReal α β lam μ) :=
  TauCeti.MeasureTheory.integrable_of_eq_withDensity (ν := varianceGammaMeasure α β lam μ) rfl
    (measurable_varianceGammaPDFReal α β lam μ).aemeasurable
    (ae_of_all _ (varianceGammaPDFReal_nonneg α β lam μ))

/-- When `|β| < α` and `0 < lam`, `varianceGammaPDF α β lam μ` has `lintegral` `1`. -/
@[simp]
theorem lintegral_varianceGammaPDF_eq_one {α β lam : ℝ} (hβ : |β| < α) (hlam : 0 < lam)
    (μ : ℝ) :
    ∫⁻ x, varianceGammaPDF α β lam μ x = 1 := by
  have h := (isProbabilityMeasure_varianceGammaMeasure hβ hlam μ).measure_univ
  rwa [varianceGammaMeasure_eq_withDensity, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ] at h

/-- When `|β| < α` and `0 < lam`, `varianceGammaPDFReal α β lam μ` integrates to `1` on `ℝ`. -/
theorem integral_varianceGammaPDFReal_eq_one {α β lam : ℝ} (hβ : |β| < α) (hlam : 0 < lam)
    (μ : ℝ) :
    ∫ x, varianceGammaPDFReal α β lam μ x = 1 := by
  have h := lintegral_varianceGammaPDF_eq_one hβ hlam μ
  simp_rw [varianceGammaPDF_eq_ofReal] at h
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_varianceGammaPDFReal α β lam μ)
      (ae_of_all _ (varianceGammaPDFReal_nonneg α β lam μ)), ← ENNReal.ofReal_one] at h
  exact (ENNReal.ofReal_eq_ofReal_iff
    (integral_nonneg (varianceGammaPDFReal_nonneg α β lam μ)) zero_le_one).mp h

section Transfer

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Integrability against `varianceGammaMeasure` reduces to `varianceGammaPDFReal`-weighted
Lebesgue integrability. -/
theorem integrable_varianceGammaMeasure_iff (α β lam μ : ℝ) {g : ℝ → E} :
    Integrable g (varianceGammaMeasure α β lam μ) ↔
      Integrable fun x ↦ varianceGammaPDFReal α β lam μ x • g x := by
  rw [varianceGammaMeasure_eq_withDensity]
  exact TauCeti.MeasureTheory.integrable_withDensity_ofReal_iff
    (measurable_varianceGammaPDFReal α β lam μ).aemeasurable
    (ae_of_all _ (varianceGammaPDFReal_nonneg α β lam μ))

/-- Integration against `varianceGammaMeasure` equals `varianceGammaPDFReal`-weighted Lebesgue
integration. -/
theorem integral_varianceGammaMeasure_eq (α β lam μ : ℝ) (g : ℝ → E) :
    ∫ x, g x ∂varianceGammaMeasure α β lam μ =
      ∫ x, varianceGammaPDFReal α β lam μ x • g x := by
  rw [varianceGammaMeasure_eq_withDensity]
  exact TauCeti.MeasureTheory.integral_withDensity_ofReal
    (measurable_varianceGammaPDFReal α β lam μ).aemeasurable
    (ae_of_all _ (varianceGammaPDFReal_nonneg α β lam μ)) g

end Transfer

section RandomVariables

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ} {α β lam μ : ℝ}

/-- A random variable distributed as `varianceGammaMeasure α β lam μ` has a Lebesgue density. -/
theorem hasPDF_of_hasLaw_varianceGammaMeasure
    (hX : HasLaw X (varianceGammaMeasure α β lam μ) P) : HasPDF X P volume :=
  hX.hasPDF (measurable_varianceGammaPDF α β lam μ).aemeasurable

/-- The canonical Lebesgue density of a `varianceGammaMeasure`-distributed random variable is
`varianceGammaPDF`. -/
theorem pdf_eq_varianceGammaPDF_of_hasLaw_varianceGammaMeasure
    (hX : HasLaw X (varianceGammaMeasure α β lam μ) P) :
    pdf X P volume =ᵐ[volume] varianceGammaPDF α β lam μ :=
  hX.pdf_eq (measurable_varianceGammaPDF α β lam μ).aemeasurable

end RandomVariables

/-- The Radon--Nikodym derivative of `varianceGammaMeasure` with respect to Lebesgue measure. -/
theorem rnDeriv_varianceGammaMeasure (α β lam μ : ℝ) :
    (varianceGammaMeasure α β lam μ).rnDeriv volume =ᵐ[volume] varianceGammaPDF α β lam μ :=
  Measure.rnDeriv_withDensity volume (measurable_varianceGammaPDF α β lam μ)

/-- The Mathlib `ProbabilityTheory.cdf` of `varianceGammaMeasure α β lam μ` coincides everywhere
with `varianceGammaCDF α β lam μ`. -/
theorem cdf_varianceGammaMeasure_eq_varianceGammaCDF {α β lam : ℝ} (hβ : |β| < α)
    (hlam : 0 < lam) (μ x : ℝ) :
    cdf (varianceGammaMeasure α β lam μ) x = varianceGammaCDF α β lam μ x := by
  have _ : IsProbabilityMeasure (varianceGammaMeasure α β lam μ) :=
    isProbabilityMeasure_varianceGammaMeasure hβ hlam μ
  rw [cdf_eq_real, measureReal_def, varianceGammaMeasure_eq_withDensity,
    withDensity_apply _ measurableSet_Iic, varianceGammaCDF_def]
  simp_rw [varianceGammaPDF_eq_ofReal]
  rw [← ofReal_integral_eq_lintegral_ofReal
      (integrable_varianceGammaPDFReal α β lam μ).integrableOn
      (ae_of_all _ (varianceGammaPDFReal_nonneg α β lam μ)),
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Iic fun t _ ↦
      varianceGammaPDFReal_nonneg α β lam μ t)]

/-! ### Characteristic function, moment-generating function, moments, and kurtosis -/

/-- Characteristic function of `varianceGammaMeasure α β lam μ` for `|β| < α` and `0 < lam`:
$\widehat{\nu}(t) = e^{i \mu t}
\left(1 + \frac{t^2 - 2 i \beta t}{\alpha^2 - \beta^2}\right)^{-\lambda}$. -/
theorem charFun_varianceGammaMeasure {α β lam : ℝ} (hβ : |β| < α) (hlam : 0 < lam) (μ t : ℝ) :
    charFun (varianceGammaMeasure α β lam μ) t =
      Complex.exp (Complex.I * (μ : ℂ) * (t : ℂ)) *
        (1 + (t : ℂ) ^ 2 / ((α : ℂ) ^ 2 - (β : ℂ) ^ 2) -
          2 * Complex.I * (β : ℂ) * (t : ℂ) / ((α : ℂ) ^ 2 - (β : ℂ) ^ 2)) ^ (-(lam : ℂ)) := by
  have hγsq : 0 < α ^ 2 - β ^ 2 := sq_sub_sq_pos_of_abs_lt hβ
  set θ : ℝ := 2 * β / (α ^ 2 - β ^ 2)
  set v₀ : ℝ := 2 / (α ^ 2 - β ^ 2)
  have hv0 : 0 < v₀ := div_pos zero_lt_two hγsq
  let K : ℝ → Measure ℝ := fun n ↦ gaussianReal (μ + n * θ) (Real.toNNReal (n * v₀))
  have hK : Measurable K := measurable_vgMixtureKernel μ θ v₀
  have _ : IsProbabilityMeasure (gammaMeasure lam 1) :=
    ProbabilityTheory.isProbabilityMeasure_gammaMeasure hlam one_pos
  have _ : IsProbabilityMeasure (varianceGammaMeasure α β lam μ) :=
    isProbabilityMeasure_varianceGammaMeasure hβ hlam μ
  have _ : IsProbabilityMeasure ((gammaMeasure lam 1).bind K) :=
    MeasureTheory.isProbabilityMeasure_bind hK.aemeasurable (ae_of_all _ fun _ ↦ inferInstance)
  rw [varianceGammaMeasure_eq_bind_gammaMeasure hβ hlam μ,
    Measure.charFun_bind (gammaMeasure lam 1) hK.aemeasurable t]
  set z : ℂ := ((θ : ℂ) * (t : ℂ) * Complex.I - (v₀ : ℂ) * (t : ℂ) ^ 2 / 2)
  have hcongr :
      (∫ n, charFun (K n) t ∂gammaMeasure lam 1) =
        Complex.exp (Complex.I * (μ : ℂ) * (t : ℂ)) *
          ∫ n, Complex.exp (z * (n : ℂ)) ∂gammaMeasure lam 1 := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [TauCeti.Probability.ae_pos_gammaMeasure lam 1] with n (hn : 0 < n)
    dsimp only [K]
    rw [charFun_gaussianReal, Real.coe_toNNReal _ (mul_nonneg hn.le hv0.le), ← Complex.exp_add]
    congr 1
    push_cast
    dsimp [z]
    ring
  have hzre : z.re < 1 := by
    have hzeq : z = Complex.ofReal (-(v₀ * t ^ 2 / 2)) + Complex.ofReal (θ * t) * Complex.I := by
      dsimp [z]
      push_cast
      ring
    have hre : z.re = -(v₀ * t ^ 2 / 2) := by
      simp only [hzeq, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
      ring
    rw [hre]
    have hnn : 0 ≤ v₀ * t ^ 2 / 2 := by positivity
    linarith
  rw [hcongr]
  change Complex.exp (Complex.I * (μ : ℂ) * (t : ℂ)) * complexMGF id (gammaMeasure lam 1) z = _
  rw [TauCeti.Probability.complexMGF_id_gammaMeasure hlam one_pos hzre]
  congr 2
  dsimp [z, θ, v₀]
  push_cast
  have hne : ((α : ℂ) ^ 2 - (β : ℂ) ^ 2) ≠ 0 := by exact_mod_cast hγsq.ne'
  field_simp [hne]
  ring

/-- Exact exponential-integrability domain of `varianceGammaMeasure α β lam μ` for `|β| < α` and
`0 < lam`: `Ioo (-(α + β)) (α - β)`. -/
@[simp]
theorem integrableExpSet_id_varianceGammaMeasure {α β lam : ℝ} (hβ : |β| < α)
    (hlam : 0 < lam) (μ : ℝ) :
    integrableExpSet id (varianceGammaMeasure α β lam μ) = Ioo (-(α + β)) (α - β) := by
  have hγsq : 0 < α ^ 2 - β ^ 2 := sq_sub_sq_pos_of_abs_lt hβ
  set θ : ℝ := 2 * β / (α ^ 2 - β ^ 2)
  set v₀ : ℝ := 2 / (α ^ 2 - β ^ 2)
  let K : ℝ → Measure ℝ := fun n ↦ gaussianReal (μ + n * θ) (Real.toNNReal (n * v₀))
  have hK : Measurable K := measurable_vgMixtureKernel μ θ v₀
  have hv0 : 0 ≤ v₀ := div_nonneg zero_le_two hγsq.le
  ext t
  rw [varianceGammaMeasure_eq_bind_gammaMeasure hβ hlam μ,
    Measure.mem_integrableExpSet_bind_iff (gammaMeasure lam 1) hK.aemeasurable measurable_id t]
  set r₀ : ℝ := t * θ + v₀ * t ^ 2 / 2
  have hcongr :
      (∫⁻ n, ∫⁻ x, ENNReal.ofReal (Real.exp (t * id x)) ∂K n ∂gammaMeasure lam 1) =
        ENNReal.ofReal (Real.exp (t * μ)) *
          ∫⁻ n, ENNReal.ofReal (Real.exp (r₀ * n)) ∂gammaMeasure lam 1 := by
    rw [← lintegral_const_mul _ (by fun_prop)]
    refine lintegral_congr_ae ?_
    filter_upwards [TauCeti.Probability.ae_pos_gammaMeasure lam 1] with n (hn : 0 < n)
    have hmgf := congrFun (mgf_id_gaussianReal (μ := μ + n * θ) (v := Real.toNNReal (n * v₀))) t
    dsimp only [mgf, id_eq] at hmgf
    have hln :
        ∫⁻ x, ENNReal.ofReal (Real.exp (t * x)) ∂K n =
          ENNReal.ofReal (∫ x, Real.exp (t * x) ∂K n) :=
      (ofReal_integral_eq_lintegral_ofReal (integrable_exp_mul_gaussianReal t)
        (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)).symm
    dsimp only [K, id_eq] at hln ⊢
    rw [hln, hmgf, Real.coe_toNNReal _ (mul_nonneg hn.le hv0),
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    exact congrArg (fun u ↦ ENNReal.ofReal (Real.exp u)) (by dsimp [r₀]; ring)
  have hequiv : r₀ < 1 ↔ t ∈ Ioo (-(α + β)) (α - β) := by
    have hdiff : 1 - r₀ = (α ^ 2 - (t + β) ^ 2) / (α ^ 2 - β ^ 2) := by
      dsimp [r₀, θ, v₀]
      field_simp [hγsq.ne']
      ring
    have hα : 0 < α := lt_of_le_of_lt (abs_nonneg β) hβ
    have hlt : (t + β) ^ 2 < α ^ 2 ↔ t ∈ Ioo (-(α + β)) (α - β) := by
      rw [sq_lt_sq, abs_of_pos hα, abs_lt, mem_Ioo]
      constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
    rw [← sub_pos, hdiff, div_pos_iff_of_pos_right hγsq, sub_pos, hlt]
  have hc_pos : ENNReal.ofReal (Real.exp (t * μ)) ≠ 0 :=
    ENNReal.ofReal_ne_zero_iff.mpr (Real.exp_pos _)
  rw [hcongr, ENNReal.mul_lt_top_iff]
  simp only [ENNReal.ofReal_lt_top, true_and, hc_pos, false_or]
  rw [or_iff_left_of_imp fun h0 ↦ h0 ▸ ENNReal.zero_lt_top]
  have hf_int :
      (∫⁻ n, ENNReal.ofReal (Real.exp (r₀ * n)) ∂gammaMeasure lam 1) < ⊤ ↔
        r₀ ∈ integrableExpSet id (gammaMeasure lam 1) := by
    simp only [integrableExpSet, mem_ofPred_eq, id_eq, Integrable,
      hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
    exact ⟨fun h ↦ ⟨(by fun_prop), h⟩, fun h ↦ h.2⟩
  rw [hf_int, TauCeti.Probability.integrableExpSet_id_gammaMeasure hlam one_pos, mem_Iio, hequiv]

/-- For `|β| < α` and `0 < lam`, `0` lies in the interior of `integrableExpSet id` for
`varianceGammaMeasure α β lam μ`. -/
theorem zero_mem_interior_integrableExpSet_id_varianceGammaMeasure {α β lam : ℝ}
    (hβ : |β| < α) (hlam : 0 < lam) (μ : ℝ) :
    (0 : ℝ) ∈ interior (integrableExpSet id (varianceGammaMeasure α β lam μ)) := by
  rw [integrableExpSet_id_varianceGammaMeasure hβ hlam μ, isOpen_Ioo.interior_eq, mem_Ioo]
  have h1 := (abs_lt.mp hβ).1
  have h2 := (abs_lt.mp hβ).2
  constructor <;> linarith

/-- Moment-generating function of `varianceGammaMeasure α β lam μ` on `Ioo (-(α + β)) (α - β)`:
`mgf id ν t = exp (t * μ) * ((α ^ 2 - β ^ 2) / (α ^ 2 - (β + t) ^ 2)) ^ lam`. -/
theorem mgf_id_varianceGammaMeasure {α β lam : ℝ} (hβ : |β| < α) (hlam : 0 < lam) (μ : ℝ)
    {t : ℝ} (ht : t ∈ Ioo (-(α + β)) (α - β)) :
    mgf id (varianceGammaMeasure α β lam μ) t =
      Real.exp (t * μ) * ((α ^ 2 - β ^ 2) / (α ^ 2 - (β + t) ^ 2)) ^ lam := by
  have hγsq : 0 < α ^ 2 - β ^ 2 := sq_sub_sq_pos_of_abs_lt hβ
  set θ : ℝ := 2 * β / (α ^ 2 - β ^ 2)
  set v₀ : ℝ := 2 / (α ^ 2 - β ^ 2)
  have hv0 : 0 ≤ v₀ := div_nonneg zero_le_two hγsq.le
  let K : ℝ → Measure ℝ := fun n ↦ gaussianReal (μ + n * θ) (Real.toNNReal (n * v₀))
  have hK : Measurable K := measurable_vgMixtureKernel μ θ v₀
  have htmem : t ∈ integrableExpSet id (varianceGammaMeasure α β lam μ) := by
    rwa [integrableExpSet_id_varianceGammaMeasure hβ hlam μ]
  rw [varianceGammaMeasure_eq_bind_gammaMeasure hβ hlam μ] at htmem ⊢
  rw [Measure.mgf_bind (gammaMeasure lam 1) hK.aemeasurable id t htmem]
  set r₀ : ℝ := t * θ + v₀ * t ^ 2 / 2
  have hcongr :
      (∫ n, mgf id (K n) t ∂gammaMeasure lam 1) =
        Real.exp (t * μ) * ∫ n, Real.exp (r₀ * n) ∂gammaMeasure lam 1 := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [TauCeti.Probability.ae_pos_gammaMeasure lam 1] with n (hn : 0 < n)
    dsimp only [K]
    rw [mgf_id_gaussianReal, Real.coe_toNNReal _ (mul_nonneg hn.le hv0),
      ← Real.exp_add]
    exact congrArg Real.exp (by dsimp [r₀]; ring)
  have hnum : 0 < α ^ 2 - (β + t) ^ 2 :=
    sq_sub_sq_pos_of_abs_lt (abs_lt.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  have hr0 : r₀ < 1 := by
    have hdiff : 1 - r₀ = (α ^ 2 - (β + t) ^ 2) / (α ^ 2 - β ^ 2) := by
      dsimp [r₀, θ, v₀]
      field_simp [hγsq.ne']
      ring
    linarith [div_pos hnum hγsq]
  rw [hcongr]
  change Real.exp (t * μ) * mgf id (gammaMeasure lam 1) r₀ = _
  rw [TauCeti.Probability.mgf_id_gammaMeasure hlam one_pos hr0, div_one,
    show 1 - r₀ = (α ^ 2 - (β + t) ^ 2) / (α ^ 2 - β ^ 2) by
      dsimp [r₀, θ, v₀]; field_simp [hγsq.ne']; ring,
    Real.rpow_neg (div_pos hnum hγsq).le, ← Real.inv_rpow (div_pos hnum hγsq).le, inv_div]

/-- Every finite moment (`MemLp id p`) of `varianceGammaMeasure` exists for all parameters. -/
theorem memLp_id_varianceGammaMeasure (α β lam μ : ℝ) (p : ℝ≥0) :
    MemLp id p (varianceGammaMeasure α β lam μ) := by
  by_cases h : |β| < α ∧ 0 < lam
  · exact memLp_of_mem_interior_integrableExpSet
      (zero_mem_interior_integrableExpSet_id_varianceGammaMeasure h.1 h.2 μ) p
  · rw [varianceGammaMeasure_of_not_mem h]
    exact MeasureTheory.memLp_measure_zero

/-- Every natural power `x ↦ x ^ k` is integrable under `varianceGammaMeasure`. -/
theorem integrable_pow_varianceGammaMeasure (α β lam μ : ℝ) (k : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ k) (varianceGammaMeasure α β lam μ) := by
  by_cases h : |β| < α ∧ 0 < lam
  · exact integrable_pow_of_zero_mem_interior_integrableExpSet
      (zero_mem_interior_integrableExpSet_id_varianceGammaMeasure h.1 h.2 μ) k
  · rw [varianceGammaMeasure_of_not_mem h]
    exact integrable_zero_measure

/-- The identity function is integrable under `varianceGammaMeasure`. -/
theorem integrable_id_varianceGammaMeasure (α β lam μ : ℝ) :
    Integrable id (varianceGammaMeasure α β lam μ) := by
  convert integrable_pow_varianceGammaMeasure α β lam μ 1 using 1
  ext x
  simp

/-- Mean of `varianceGammaMeasure α β lam μ` for `|β| < α`, `0 < lam`:
$\mathbb{E}[X] = \mu + \frac{2 \lambda \beta}{\alpha^2 - \beta^2}$. -/
@[simp]
theorem integral_id_varianceGammaMeasure {α β lam : ℝ} (hβ : |β| < α) (hlam : 0 < lam)
    (μ : ℝ) :
    ∫ x, x ∂varianceGammaMeasure α β lam μ = μ + 2 * lam * β / (α ^ 2 - β ^ 2) := by
  set θ : ℝ := 2 * β / (α ^ 2 - β ^ 2)
  set v₀ : ℝ := 2 / (α ^ 2 - β ^ 2)
  let K : ℝ → Measure ℝ := fun n ↦ gaussianReal (μ + n * θ) (Real.toNNReal (n * v₀))
  have hK : Measurable K := measurable_vgMixtureKernel μ θ v₀
  have hint : Integrable id (varianceGammaMeasure α β lam μ) :=
    integrable_id_varianceGammaMeasure α β lam μ
  rw [varianceGammaMeasure_eq_bind_gammaMeasure hβ hlam μ] at hint ⊢
  change Integrable (fun x : ℝ ↦ x) ((gammaMeasure lam 1).bind K) at hint
  rw [Measure.integral_bind (f := fun x : ℝ ↦ x) hK.aemeasurable hint]
  have hinner :
      (∫ n, ∫ x, x ∂K n ∂gammaMeasure lam 1) = ∫ n, μ + n * θ ∂gammaMeasure lam 1 := by
    refine integral_congr_ae (ae_of_all _ fun n ↦ ?_)
    dsimp only [K]
    exact integral_id_gaussianReal
  have _ : IsProbabilityMeasure (gammaMeasure lam 1) :=
    ProbabilityTheory.isProbabilityMeasure_gammaMeasure hlam one_pos
  have hid_int : Integrable (fun n : ℝ ↦ n) (gammaMeasure lam 1) :=
    by simpa using TauCeti.Probability.integrable_pow_gammaMeasure hlam one_pos 1
  rw [hinner, integral_add (integrable_const μ) (hid_int.mul_const θ), integral_const,
    probReal_univ, one_smul, integral_mul_const,
    TauCeti.Probability.integral_id_gammaMeasure hlam one_pos, div_one]
  dsimp [θ]
  ring

/-- Variance of `varianceGammaMeasure α β lam μ` for `|β| < α`, `0 < lam`:
$\mathrm{Var}(X) = \frac{2 \lambda (\alpha^2 + \beta^2)}{(\alpha^2 - \beta^2)^2}$. -/
@[simp]
theorem variance_id_varianceGammaMeasure {α β lam : ℝ} (hβ : |β| < α) (hlam : 0 < lam)
    (μ : ℝ) :
    variance id (varianceGammaMeasure α β lam μ) =
      2 * lam * (α ^ 2 + β ^ 2) / (α ^ 2 - β ^ 2) ^ 2 := by
  have hγsq : 0 < α ^ 2 - β ^ 2 := sq_sub_sq_pos_of_abs_lt hβ
  set θ : ℝ := 2 * β / (α ^ 2 - β ^ 2)
  set v₀ : ℝ := 2 / (α ^ 2 - β ^ 2)
  let K : ℝ → Measure ℝ := fun n ↦ gaussianReal (μ + n * θ) (Real.toNNReal (n * v₀))
  have hK : Measurable K := measurable_vgMixtureKernel μ θ v₀
  have _ : IsProbabilityMeasure (varianceGammaMeasure α β lam μ) :=
    isProbabilityMeasure_varianceGammaMeasure hβ hlam μ
  have _ : IsProbabilityMeasure (gammaMeasure lam 1) :=
    ProbabilityTheory.isProbabilityMeasure_gammaMeasure hlam one_pos
  have hsq_int : Integrable (fun x : ℝ ↦ x ^ 2) (varianceGammaMeasure α β lam μ) :=
    integrable_pow_varianceGammaMeasure α β lam μ 2
  have hv0 : 0 ≤ v₀ := div_nonneg zero_le_two hγsq.le
  rw [variance_eq_sub (memLp_id_varianceGammaMeasure α β lam μ 2)]
  simp only [Pi.pow_apply, id_eq]
  rw [integral_id_varianceGammaMeasure hβ hlam μ]
  rw [varianceGammaMeasure_eq_bind_gammaMeasure hβ hlam μ] at hsq_int ⊢
  rw [Measure.integral_bind (f := fun x : ℝ ↦ x ^ 2) hK.aemeasurable hsq_int]
  have hinner :
      (∫ n, ∫ x, x ^ 2 ∂K n ∂gammaMeasure lam 1) =
        ∫ n, (μ ^ 2 + (v₀ + 2 * μ * θ) * n) + θ ^ 2 * n ^ 2 ∂gammaMeasure lam 1 := by
    refine integral_congr_ae ?_
    filter_upwards [TauCeti.Probability.ae_pos_gammaMeasure lam 1] with n (hn : 0 < n)
    dsimp only [K]
    rw [TauCeti.Probability.integral_sq_gaussianReal,
      Real.coe_toNNReal _ (mul_nonneg hn.le hv0)]
    ring
  have h1 : Integrable (fun n : ℝ ↦ n) (gammaMeasure lam 1) := by
    simpa using TauCeti.Probability.integrable_pow_gammaMeasure hlam one_pos 1
  have h2 : Integrable (fun n : ℝ ↦ n ^ 2) (gammaMeasure lam 1) :=
    TauCeti.Probability.integrable_pow_gammaMeasure hlam one_pos 2
  have hlin : Integrable (fun n : ℝ ↦ μ ^ 2 + (v₀ + 2 * μ * θ) * n) (gammaMeasure lam 1) :=
    (integrable_const _).add (h1.const_mul _)
  have hquad : Integrable (fun n : ℝ ↦ θ ^ 2 * n ^ 2) (gammaMeasure lam 1) :=
    h2.const_mul _
  have hlin_int :
      (∫ n, μ ^ 2 + (v₀ + 2 * μ * θ) * n ∂gammaMeasure lam 1) =
        μ ^ 2 + (v₀ + 2 * μ * θ) * lam := by
    rw [integral_add (f := fun _ ↦ μ ^ 2) (g := fun n ↦ (v₀ + 2 * μ * θ) * n)
        (integrable_const _) (h1.const_mul _),
      integral_const, probReal_univ, one_smul, integral_const_mul,
      TauCeti.Probability.integral_id_gammaMeasure hlam one_pos, div_one]
  have hquad_int :
      (∫ n, θ ^ 2 * n ^ 2 ∂gammaMeasure lam 1) = θ ^ 2 * (lam * (lam + 1)) := by
    rw [integral_const_mul, TauCeti.Probability.integral_sq_gammaMeasure hlam one_pos,
      one_pow, div_one]
  rw [hinner, integral_add (f := fun n ↦ μ ^ 2 + (v₀ + 2 * μ * θ) * n)
      (g := fun n ↦ θ ^ 2 * n ^ 2) hlin hquad, hlin_int, hquad_int]
  dsimp [θ, v₀]
  field_simp [hγsq.ne']
  ring

/-- Fourth central moment of a symmetric ($\beta = 0$) Variance--Gamma distribution with
$\alpha > 0$ and $\lambda > 0$:
$\mu_4 = \frac{12 \lambda (\lambda + 1)}{\alpha^4}$. -/
theorem centralMoment_four_id_varianceGammaMeasure_zero_beta {α lam : ℝ} (hα : 0 < α)
    (hlam : 0 < lam) (μ : ℝ) :
    centralMoment id 4 (varianceGammaMeasure α 0 lam μ) =
      12 * lam * (lam + 1) / α ^ 4 := by
  have hβ : |(0 : ℝ)| < α := by rwa [abs_zero]
  set v₀ : ℝ := 2 / α ^ 2
  let K : ℝ → Measure ℝ := fun n ↦ gaussianReal μ (Real.toNNReal (n * v₀))
  have hK : Measurable K :=
    measurable_gaussianReal.comp
      (measurable_const.prodMk (measurable_real_toNNReal.comp (measurable_id.mul measurable_const)))
  have _ : IsProbabilityMeasure (gammaMeasure lam 1) :=
    ProbabilityTheory.isProbabilityMeasure_gammaMeasure hlam one_pos
  have h4int : Integrable (fun x : ℝ ↦ (x - μ) ^ 4) (varianceGammaMeasure α 0 lam μ) := by
    have heq :
        (fun x : ℝ ↦ (x - μ) ^ 4) =
          fun x : ℝ ↦
            x ^ 4 - 4 * μ * x ^ 3 + 6 * μ ^ 2 * x ^ 2 - 4 * μ ^ 3 * x ^ 1 + μ ^ 4 := by
      ext x
      ring
    rw [heq]
    exact ((((integrable_pow_varianceGammaMeasure α 0 lam μ 4).sub
      ((integrable_pow_varianceGammaMeasure α 0 lam μ 3).const_mul _)).add
      ((integrable_pow_varianceGammaMeasure α 0 lam μ 2).const_mul _)).sub
      ((integrable_pow_varianceGammaMeasure α 0 lam μ 1).const_mul _)).add
      (integrable_const _)
  have hvgm : varianceGammaMeasure α 0 lam μ = (gammaMeasure lam 1).bind K := by
    simpa [K, v₀] using varianceGammaMeasure_eq_bind_gammaMeasure hβ hlam μ
  simp only [centralMoment, Pi.sub_apply, Pi.pow_apply, id_eq]
  rw [integral_id_varianceGammaMeasure hβ hlam μ, mul_zero, zero_div, add_zero]
  rw [hvgm] at h4int ⊢
  rw [Measure.integral_bind (f := fun x : ℝ ↦ (x - μ) ^ 4) hK.aemeasurable h4int]
  have hinner :
      (∫ n, ∫ x, (x - μ) ^ 4 ∂K n ∂gammaMeasure lam 1) =
        ∫ n, 3 * v₀ ^ 2 * n ^ 2 ∂gammaMeasure lam 1 := by
    refine integral_congr_ae ?_
    filter_upwards [TauCeti.Probability.ae_pos_gammaMeasure lam 1] with n (hn : 0 < n)
    dsimp only [K]
    rw [TauCeti.Probability.integral_sub_pow_four_gaussianReal,
      Real.coe_toNNReal _ (mul_nonneg hn.le (by positivity))]
    ring
  rw [hinner, integral_const_mul, TauCeti.Probability.integral_sq_gammaMeasure hlam one_pos,
    one_pow, div_one]
  dsimp [v₀]
  field_simp [hα.ne']
  ring

/-- Exact Pearson kurtosis of a symmetric ($\beta = 0$) Variance--Gamma distribution:
$\mathrm{Kurt}(X) = 3(1 + 1/\lambda)$. -/
@[simp]
theorem pearsonKurtosis_id_varianceGammaMeasure_zero_beta {α lam : ℝ} (hα : 0 < α)
    (hlam : 0 < lam) (μ : ℝ) :
    pearsonKurtosis id (varianceGammaMeasure α 0 lam μ) = 3 * (1 + 1 / lam) := by
  have hβ : |(0 : ℝ)| < α := by rwa [abs_zero]
  rw [pearsonKurtosis_def, centralMoment_four_id_varianceGammaMeasure_zero_beta hα hlam μ,
    variance_id_varianceGammaMeasure hβ hlam μ]
  field_simp [hα.ne', hlam.ne']
  ring

/-- Every symmetric ($\beta = 0$) Variance--Gamma distribution has Pearson kurtosis strictly greater
than `3` and is strictly super-kurtotic. -/
theorem three_lt_pearsonKurtosis_id_varianceGammaMeasure_zero_beta {α lam : ℝ} (hα : 0 < α)
    (hlam : 0 < lam) (μ : ℝ) :
    3 < pearsonKurtosis id (varianceGammaMeasure α 0 lam μ) ∧
      IsSuperkurtotic id (varianceGammaMeasure α 0 lam μ) := by
  have hβ : |(0 : ℝ)| < α := by rwa [abs_zero]
  have _ : IsProbabilityMeasure (varianceGammaMeasure α 0 lam μ) :=
    isProbabilityMeasure_varianceGammaMeasure hβ hlam μ
  have h3 : 3 < pearsonKurtosis id (varianceGammaMeasure α 0 lam μ) := by
    rw [pearsonKurtosis_id_varianceGammaMeasure_zero_beta hα hlam μ]
    have hpos : 0 < 3 / lam := by positivity
    linarith [show 3 * (1 + 1 / lam) = 3 + 3 / lam by ring]
  have hvar : 0 < variance id (varianceGammaMeasure α 0 lam μ) := by
    rw [variance_id_varianceGammaMeasure hβ hlam μ]
    simp only [zero_pow two_ne_zero, add_zero, sub_zero]
    positivity
  have hmem : MemLp (id : ℝ → ℝ) 4 (varianceGammaMeasure α 0 lam μ) := by
    simpa using memLp_id_varianceGammaMeasure α 0 lam μ 4
  exact ⟨h3, (isSuperkurtotic_iff_three_lt_pearsonKurtosis hmem hvar).mpr h3⟩

/-- Specialization of a symmetric shape-one Variance--Gamma density ($\lambda = 1, \beta = 0$) to
the Laplace density $(\alpha / 2) \exp(-\alpha |x - \mu|)$ for $x \neq \mu$. -/
theorem varianceGammaPDFReal_one_zero {α : ℝ} (hα : 0 < α) (μ : ℝ) {x : ℝ} (hx : x ≠ μ) :
    varianceGammaPDFReal α 0 1 μ x = (α / 2) * Real.exp (-α * |x - μ|) := by
  have hβ : |(0 : ℝ)| < α := by rwa [abs_zero]
  have hxabs : 0 < |x - μ| := abs_pos.mpr (sub_ne_zero.mpr hx)
  have hγ : varianceGammaGamma α 0 = α := by
    rw [varianceGammaGamma_def, zero_pow two_ne_zero, sub_zero, Real.sqrt_sq hα.le]
  rw [varianceGammaPDFReal_of_mem hβ one_pos, hγ, show (2 : ℝ) * 1 = (2 : ℕ) by norm_num,
    Real.rpow_natCast, zero_mul, Real.exp_zero, Real.Gamma_one, mul_one, mul_one,
    show (1 : ℝ) - 1 / 2 = 1 / 2 by ring, ← Real.sqrt_eq_rpow,
    Real.besselK_one_half (mul_pos hα hxabs)]
  have hprod :
      α ^ 2 / √Real.pi * √(|x - μ| / (2 * α)) * √(Real.pi / (2 * (α * |x - μ|))) = α / 2 := by
    have hpi : 0 < √Real.pi := Real.sqrt_pos.mpr Real.pi_pos
    rw [mul_assoc, ← Real.sqrt_mul (by positivity),
      show |x - μ| / (2 * α) * (Real.pi / (2 * (α * |x - μ|))) = Real.pi / (2 * α) ^ 2 by
        field_simp [hα.ne', hxabs.ne'],
      Real.sqrt_div Real.pi_pos.le, Real.sqrt_sq (by positivity)]
    field_simp [hpi.ne', hα.ne']
  rw [← mul_assoc, hprod, neg_mul]

/-- Specialization of a symmetric shape-one Variance--Gamma density ($\lambda = 1, \beta = 0$) to
the real Laplace density with location `μ` and scale `α⁻¹` for `x ≠ μ`. -/
theorem varianceGammaPDFReal_one_zero_eq_laplacePDFReal {α : ℝ} (hα : 0 < α) (μ : ℝ) {x : ℝ}
    (hx : x ≠ μ) :
    varianceGammaPDFReal α 0 1 μ x = TauCeti.Probability.laplacePDFReal μ α⁻¹ x := by
  rw [varianceGammaPDFReal_one_zero hα μ hx,
    TauCeti.Probability.laplacePDFReal_of_pos (inv_pos.mpr hα), mul_inv_rev, inv_inv,
    div_inv_eq_mul]
  have h1 : α / 2 = α * 2⁻¹ := div_eq_mul_inv α 2
  have h2 : -α * |x - μ| = -|x - μ| * α := by ring
  rw [h1, h2]

/-- Specialization of a symmetric shape-one Variance--Gamma measure ($\lambda = 1, \beta = 0$) to
the Laplace distribution `TauCeti.Probability.laplaceMeasure μ α⁻¹`. -/
theorem varianceGammaMeasure_one_zero_eq_laplaceMeasure {α : ℝ} (hα : 0 < α) (μ : ℝ) :
    varianceGammaMeasure α 0 1 μ = TauCeti.Probability.laplaceMeasure μ α⁻¹ := by
  rw [varianceGammaMeasure_eq_withDensity, TauCeti.Probability.laplaceMeasure_eq_withDensity]
  refine withDensity_congr_ae ?_
  have hae : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ μ :=
    ae_iff.mpr (by simp)
  filter_upwards [hae] with x hx
  rw [varianceGammaPDF_eq_ofReal, TauCeti.Probability.laplacePDF_eq_ofReal,
    varianceGammaPDFReal_one_zero_eq_laplacePDFReal hα μ hx]

/-! ### Non-vacuity concrete witnesses -/

/-- Concrete asymmetric shifted Variance--Gamma witness `varianceGammaMeasure 2 1 3 (1 / 2)`
verifying probability normalization, positive density at `0 ≠ 1 / 2`, exact mean `5 / 2`, exact
variance `10 / 3`, and exact MGF value at `t = 1 / 2`. -/
theorem witnessVarianceGamma_asymmetric_properties :
    let ν := varianceGammaMeasure 2 1 3 (1 / 2)
    IsProbabilityMeasure ν ∧ HasPDF id ν ∧ 0 < varianceGammaPDFReal 2 1 3 (1 / 2) 0 ∧
      (∫ x, x ∂ν) = 5 / 2 ∧ variance id ν = 10 / 3 ∧
      mgf id ν (1 / 2) = Real.exp (1 / 4) * (12 / 7) ^ (3 : ℕ) := by
  intro ν
  have hβ : |(1 : ℝ)| < 2 := by norm_num
  have hlam : (0 : ℝ) < 3 := by norm_num
  have hprob : IsProbabilityMeasure ν := isProbabilityMeasure_varianceGammaMeasure hβ hlam (1 / 2)
  have hpdf : HasPDF id ν := hasPDF_of_hasLaw_varianceGammaMeasure HasLaw.id
  have hpos : 0 < varianceGammaPDFReal 2 1 3 (1 / 2) 0 :=
    varianceGammaPDFReal_pos hβ hlam (by norm_num)
  have hmean : ∫ x, x ∂ν = 5 / 2 := by
    rw [integral_id_varianceGammaMeasure hβ hlam (1 / 2)]
    norm_num
  have hvar : variance id ν = 10 / 3 := by
    rw [variance_id_varianceGammaMeasure hβ hlam (1 / 2)]
    norm_num
  have hmgf : mgf id ν (1 / 2) = Real.exp (1 / 4) * (12 / 7) ^ (3 : ℕ) := by
    rw [mgf_id_varianceGammaMeasure hβ hlam (1 / 2) (by norm_num)]
    have hnum : ((2 : ℝ) ^ 2 - 1 ^ 2) / (2 ^ 2 - (1 + 1 / 2) ^ 2) = 12 / 7 := by norm_num
    rw [show (1 / 2 : ℝ) * (1 / 2) = 1 / 4 by norm_num, hnum,
      show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  exact ⟨hprob, hpdf, hpos, hmean, hvar, hmgf⟩

/-- Concrete symmetric heavy-tailed Variance--Gamma witness `varianceGammaMeasure 2 0 2 0`,
showing exact Pearson kurtosis `9 / 2 > 3` and strict super-kurtoticity. -/
theorem witnessVarianceGamma_symmetric_kurtosis :
    let ν := varianceGammaMeasure 2 0 2 0
    IsProbabilityMeasure ν ∧ pearsonKurtosis id ν = 9 / 2 ∧ IsSuperkurtotic id ν := by
  intro ν
  have hα : (0 : ℝ) < 2 := by norm_num
  have hlam : (0 : ℝ) < 2 := by norm_num
  have hβ : |(0 : ℝ)| < 2 := by norm_num
  have hk : pearsonKurtosis id ν = 9 / 2 := by
    rw [pearsonKurtosis_id_varianceGammaMeasure_zero_beta hα hlam 0]
    norm_num
  exact ⟨isProbabilityMeasure_varianceGammaMeasure hβ hlam 0, hk,
    (three_lt_pearsonKurtosis_id_varianceGammaMeasure_zero_beta hα hlam 0).2⟩

end ProbabilityTheory

end
