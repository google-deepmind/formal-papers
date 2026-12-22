/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Statistics.Bayesian.SmoothedNegentropy
public import PaperLib.Statistics.Bayesian.TiltedChannel
public import PaperLib.Statistics.Bayesian.TweedieFreeEnergy
public import Mathlib.Analysis.Matrix.PosDef

import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Mismatched Scalar Gaussian Channels and Diagonal-Plus-Rank-One Precision Resolvents

This module develops the posterior estimation calculus of the scalar additive Gaussian channel
$Y = \Theta^* + Z$ under prior and noise-precision mismatch, together with closed-form shifted
Gaussian location posteriors and the Sherman-Morrison resolvent quadratic form for
diagonal-plus-rank-one precision matrices:

1. **Precision-parametrized scalar Gaussian channel and mismatched moments**: building on
   `ProbabilityTheory.tiltedPosterior`, `ProbabilityTheory.tiltedPosteriorMean`, and
   `ProbabilityTheory.gaussianSmoothedPDF`, we define `gaussianChannelPosterior P ω y`,
   `gaussianChannelPostMean P ω y`, `gaussianChannelPostVar P ω y`,
   `gaussianChannelMarginalPDF P ω y`, and the true observation law
   `gaussianChannelObsLaw P_star ω_star`, proving probability-measure normalization, Tweedie's
   log-marginal score identity, posterior variance decomposition, and mismatched mean-square-error
   expansion.
2. **Shifted Gaussian location-prior closed forms and critical-point uniqueness**: for a Gaussian
   location prior $\mathcal{N}(\alpha, v_0)$ ($v_0 > 0$, precision $\omega_0 = v_0^{-1}$) and
   channel precision $\omega > 0$, we establish exact closed forms for the posterior measure,
   posterior mean $\frac{\omega_0 \alpha + \omega y}{\omega_0 + \omega}$, posterior variance
   $(\omega_0 + \omega)^{-1}$, and unique stationary solution $\alpha = \alpha^*$ of the population
   expected posterior mean fixed-point equation.
3. **Diagonal-plus-rank-one positive-definite precision matrices**: for $A = \mathrm{diag}(a)$ with
   $a_m > 0$ and $\Lambda = A + \sigma^{-2} c c^\top$ ($\sigma^2 > 0$), we prove positive
   definiteness, explicit inverse action $\Lambda^{-1} c$, and the Sherman-Morrison quadratic form
   $c^\top \Lambda^{-1} c = \frac{\sum_m c_m^2 / a_m}{1 + \sigma^{-2} \sum_m c_m^2 / a_m}$.

## Main declarations

* `ProbabilityTheory.gaussianChannelPosterior`, `ProbabilityTheory.gaussianChannelPostMean`,
  `ProbabilityTheory.gaussianChannelPostVar`, `ProbabilityTheory.gaussianChannelMarginalPDF`,
  `ProbabilityTheory.gaussianChannelObsLaw`: precision-parametrized scalar Gaussian channel
  carriers.
* `ProbabilityTheory.deriv_log_gaussianChannelMarginalPDF`,
  `ProbabilityTheory.gaussianChannelPostVar_eq_sub`,
  `ProbabilityTheory.mismatchedChannelVar`, `ProbabilityTheory.mismatchedChannelMSE`: Tweedie
  log-marginal score and posterior variance / mismatched MSE identities.
* `ProbabilityTheory.gaussianChannelPosterior_gaussianReal`,
  `ProbabilityTheory.gaussianChannelPostMean_gaussianReal`,
  `ProbabilityTheory.gaussianChannelPostVar_gaussianReal`,
  `ProbabilityTheory.expectedPostMean_gaussianReal_eq_self_iff`: shifted Gaussian location-prior
  posterior closed forms and critical-point uniqueness.
* `Matrix.diagAddRankOne`, `Matrix.posDef_diagAddRankOne`,
  `Matrix.mulVec_inv_diagAddRankOne`, `Matrix.dotProduct_inv_diagAddRankOne`,
  `Matrix.one_sub_inv_mul_dotProduct_inv_diagAddRankOne`: diagonal-plus-rank-one precision matrix
  positivity and Sherman-Morrison quadratic forms.

## References

* Dipankar Das, *A Model of Competitive Assortment Planning Algorithm*, arXiv:2307.09479 (2023)
  (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory
open scoped ENNReal NNReal Real Matrix

namespace ProbabilityTheory

/-! ### Precision-parametrized scalar Gaussian channel and mismatched moments -/

/-- Posterior measure $\mathsf{P}_{P, \omega}(\cdot \mid y)$ of $\Theta$ given $Y = y$ in the
scalar Gaussian channel $Y = \Theta + Z$ with prior $P$ and noise precision $\omega$ (noise
variance $\omega^{-1}$). -/
noncomputable def gaussianChannelPosterior (P : Measure ℝ) (ω y : ℝ) : Measure ℝ :=
  tiltedPosterior P ω (ω * y)

theorem gaussianChannelPosterior_def (P : Measure ℝ) (ω y : ℝ) :
    gaussianChannelPosterior P ω y = tiltedPosterior P ω (ω * y) := by
  rfl

@[simp]
theorem gaussianChannelPosterior_apply (P : Measure ℝ) (ω y : ℝ) :
    gaussianChannelPosterior P ω y = tiltedPosterior P ω (ω * y) := by
  rfl

/-- Posterior mean $\langle \theta \rangle_{P, \omega}(y)$ in the scalar Gaussian channel with
prior $P$ and noise precision $\omega$. -/
noncomputable def gaussianChannelPostMean (P : Measure ℝ) (ω y : ℝ) : ℝ :=
  tiltedPosteriorMean P ω (ω * y)

theorem gaussianChannelPostMean_def (P : Measure ℝ) (ω y : ℝ) :
    gaussianChannelPostMean P ω y = tiltedPosteriorMean P ω (ω * y) := by
  rfl

@[simp]
theorem gaussianChannelPostMean_apply (P : Measure ℝ) (ω y : ℝ) :
    gaussianChannelPostMean P ω y = tiltedPosteriorMean P ω (ω * y) := by
  rfl

/-- Posterior variance $\langle (\theta - \langle \theta \rangle)^2 \rangle_{P, \omega}(y)$
in the scalar Gaussian channel with prior $P$ and noise precision $\omega$. -/
noncomputable def gaussianChannelPostVar (P : Measure ℝ) (ω y : ℝ) : ℝ :=
  ∫ θ, (θ - gaussianChannelPostMean P ω y) ^ 2 ∂gaussianChannelPosterior P ω y

theorem gaussianChannelPostVar_def (P : Measure ℝ) (ω y : ℝ) :
    gaussianChannelPostVar P ω y =
      ∫ θ, (θ - gaussianChannelPostMean P ω y) ^ 2 ∂gaussianChannelPosterior P ω y := by
  rfl

@[simp]
theorem gaussianChannelPostVar_apply (P : Measure ℝ) (ω y : ℝ) :
    gaussianChannelPostVar P ω y =
      ∫ θ, (θ - gaussianChannelPostMean P ω y) ^ 2 ∂gaussianChannelPosterior P ω y := by
  rfl

/-- Marginal observation density $\mathsf{P}_{P, \omega}(y) = \int \phi_{\omega^{-1}}(y - \theta)\,
\mathrm{d}P(\theta)$ of $Y = \Theta + Z$ under prior $P$ and noise precision $\omega > 0$. -/
noncomputable def gaussianChannelMarginalPDF (P : Measure ℝ) (ω y : ℝ) : ℝ :=
  gaussianSmoothedPDF P ω⁻¹ y

theorem gaussianChannelMarginalPDF_def (P : Measure ℝ) (ω : ℝ) :
    gaussianChannelMarginalPDF P ω = gaussianSmoothedPDF P ω⁻¹ := by
  rfl

@[simp]
theorem gaussianChannelMarginalPDF_apply (P : Measure ℝ) (ω y : ℝ) :
    gaussianChannelMarginalPDF P ω y = gaussianSmoothedPDF P ω⁻¹ y := by
  rfl

/-- True marginal observation law of $Y = \Theta^* + Z$ on $\mathbb{R}$ induced by true prior
$P_*$ and true noise precision $\omega_* > 0$. -/
noncomputable def gaussianChannelObsLaw (P_star : Measure ℝ) (ω_star : ℝ) : Measure ℝ :=
  volume.withDensity fun y ↦ ENNReal.ofReal (gaussianChannelMarginalPDF P_star ω_star y)

theorem gaussianChannelObsLaw_def (P_star : Measure ℝ) (ω_star : ℝ) :
    gaussianChannelObsLaw P_star ω_star =
      volume.withDensity fun y ↦ ENNReal.ofReal (gaussianChannelMarginalPDF P_star ω_star y) := by
  rfl

/-- Expected posterior variance under true channel parameters $(P_*, \omega_*)$ and postulated
parameters $(P, \omega)$. -/
noncomputable def mismatchedChannelVar (P_star : Measure ℝ) (ω_star : ℝ) (P : Measure ℝ)
    (ω : ℝ) : ℝ :=
  ∫ y, gaussianChannelPostVar P ω y ∂gaussianChannelObsLaw P_star ω_star

theorem mismatchedChannelVar_def (P_star : Measure ℝ) (ω_star : ℝ) (P : Measure ℝ) (ω : ℝ) :
    mismatchedChannelVar P_star ω_star P ω =
      ∫ y, gaussianChannelPostVar P ω y ∂gaussianChannelObsLaw P_star ω_star := by
  rfl

/-- Mismatched Bayes mean-square estimation error
$\mathbb{E}_{\Theta^* \sim P_*,\, Z \sim \mathcal{N}(0, \omega_*^{-1})}[(\Theta^* -
\langle \theta \rangle_{P, \omega}(\Theta^* + Z))^2]$. -/
noncomputable def mismatchedChannelMSE (P_star : Measure ℝ) (ω_star : ℝ) (P : Measure ℝ)
    (ω : ℝ) : ℝ :=
  ∫ θ_star, (∫ z, (θ_star - gaussianChannelPostMean P ω (θ_star + z)) ^ 2
    ∂gaussianReal 0 (ω_star⁻¹).toNNReal) ∂P_star

theorem mismatchedChannelMSE_def (P_star : Measure ℝ) (ω_star : ℝ) (P : Measure ℝ) (ω : ℝ) :
    mismatchedChannelMSE P_star ω_star P ω =
      ∫ θ_star, (∫ z, (θ_star - gaussianChannelPostMean P ω (θ_star + z)) ^ 2
        ∂gaussianReal 0 (ω_star⁻¹).toNNReal) ∂P_star := by
  rfl

/-- For any nonzero finite measure `P` and precision `0 < ω`, `gaussianChannelPosterior P ω y` is a
probability measure. -/
theorem isProbabilityMeasure_gaussianChannelPosterior (P : Measure ℝ) [IsFiniteMeasure P] [NeZero P]
    {ω : ℝ} (hω : 0 < ω) (y : ℝ) :
    IsProbabilityMeasure (gaussianChannelPosterior P ω y) :=
  isProbabilityMeasure_tiltedPosterior P hω (ω * y)

/-- The expectation of the identity under `gaussianChannelPosterior P ω y` equals
`gaussianChannelPostMean P ω y`. -/
theorem integral_id_gaussianChannelPosterior (P : Measure ℝ) (ω y : ℝ) :
    ∫ θ, θ ∂gaussianChannelPosterior P ω y = gaussianChannelPostMean P ω y :=
  integral_id_tiltedPosterior P ω (ω * y)

/-- For a probability measure `P` and `0 < ω`, `gaussianChannelMarginalPDF P ω y` is strictly
positive at every `y ∈ ℝ`. -/
theorem gaussianChannelMarginalPDF_pos (P : Measure ℝ) [IsProbabilityMeasure P] {ω : ℝ}
    (hω : 0 < ω) (y : ℝ) : 0 < gaussianChannelMarginalPDF P ω y :=
  gaussianSmoothedPDF_pos P (inv_pos.mpr hω) y

/-- For a probability measure `P_star` and `0 < ω_star`, `gaussianChannelObsLaw P_star ω_star` is
a probability measure on `ℝ`. -/
theorem isProbabilityMeasure_gaussianChannelObsLaw (P_star : Measure ℝ)
    [IsProbabilityMeasure P_star] {ω_star : ℝ} (hω : 0 < ω_star) :
    IsProbabilityMeasure (gaussianChannelObsLaw P_star ω_star) := by
  have hτ : 0 < ω_star⁻¹ := inv_pos.mpr hω
  constructor
  rw [gaussianChannelObsLaw_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hnn : ∀ y, 0 ≤ gaussianChannelMarginalPDF P_star ω_star y :=
    fun y ↦ (gaussianChannelMarginalPDF_pos P_star hω y).le
  have hint : Integrable (gaussianChannelMarginalPDF P_star ω_star) volume :=
    integrable_gaussianSmoothedPDF P_star hτ
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall hnn)]
  rw [gaussianChannelMarginalPDF_def, integral_gaussianSmoothedPDF_eq_one P_star hτ,
    ENNReal.ofReal_one]

/-- Factorization of the marginal observation density into the centered Gaussian density times the
tilted partition function:
`gaussianChannelMarginalPDF P ω y =
  gaussianPDFReal 0 (ω⁻¹).toNNReal y * tiltedPartitionZ P ω (ω * y)`. -/
theorem gaussianChannelMarginalPDF_eq_mul_tiltedPartitionZ (P : Measure ℝ) {ω : ℝ} (hω : 0 < ω)
    (y : ℝ) :
    gaussianChannelMarginalPDF P ω y =
      gaussianPDFReal 0 (ω⁻¹).toNNReal y * tiltedPartitionZ P ω (ω * y) := by
  have h := gaussianSmoothedPDF_eq_mul_tiltedPartitionZ P (inv_pos.mpr hω) y
  rw [inv_inv, div_inv_eq_mul, mul_comm y ω] at h
  exact h

/-- **Tweedie's score identity** for the precision-parametrized scalar Gaussian channel: for any
probability measure `P` and `0 < ω`,
`deriv (fun z ↦ log (gaussianChannelMarginalPDF P ω z)) y =
  ω * (gaussianChannelPostMean P ω y - y)`. -/
theorem deriv_log_gaussianChannelMarginalPDF (P : Measure ℝ) [IsProbabilityMeasure P] {ω : ℝ}
    (hω : 0 < ω) (y : ℝ) :
    deriv (fun z ↦ Real.log (gaussianChannelMarginalPDF P ω z)) y =
      ω * (gaussianChannelPostMean P ω y - y) := by
  have hτ : 0 < ω⁻¹ := inv_pos.mpr hω
  have hpos : 0 < gaussianSmoothedPDF P ω⁻¹ y := gaussianSmoothedPDF_pos P hτ y
  have hd_pdf := (hasDerivAt_gaussianSmoothedPDF P hτ y).log hpos.ne'
  have hlog : deriv (fun z ↦ Real.log (gaussianChannelMarginalPDF P ω z)) y =
      deriv (gaussianSmoothedPDF P ω⁻¹) y / gaussianSmoothedPDF P ω⁻¹ y := by
    rw [gaussianChannelMarginalPDF_def, hd_pdf.deriv, (hasDerivAt_gaussianSmoothedPDF P hτ y).deriv]
  rw [hlog, deriv_gaussianSmoothedPDF_div_eq P hτ y]
  rw [inv_inv, div_inv_eq_mul, div_inv_eq_mul, mul_comm y ω, mul_comm _ ω]
  rfl

/-- Posterior variance is nonnegative for all `P`, `ω`, `y`. -/
theorem gaussianChannelPostVar_nonneg (P : Measure ℝ) (ω y : ℝ) :
    0 ≤ gaussianChannelPostVar P ω y :=
  integral_nonneg fun _ ↦ sq_nonneg _

/-- Bias-variance decomposition of the scalar channel posterior variance:
`gaussianChannelPostVar P ω y =
  (∫ θ, θ ^ 2 ∂gaussianChannelPosterior P ω y) - (gaussianChannelPostMean P ω y) ^ 2`. -/
theorem gaussianChannelPostVar_eq_sub (P : Measure ℝ) [IsFiniteMeasure P] [NeZero P] {ω : ℝ}
    (hω : 0 < ω) (y : ℝ) :
    gaussianChannelPostVar P ω y =
      (∫ θ, θ ^ 2 ∂gaussianChannelPosterior P ω y) - (gaussianChannelPostMean P ω y) ^ 2 := by
  have hprob : IsProbabilityMeasure (gaussianChannelPosterior P ω y) :=
    isProbabilityMeasure_gaussianChannelPosterior P hω y
  set μ := gaussianChannelPosterior P ω y
  set m := gaussianChannelPostMean P ω y
  have hZ_pos : 0 < tiltedPartitionZ P ω (ω * y) := tiltedPartitionZ_pos_of_pos P hω (ω * y)
  have hint_k : ∀ k : ℕ, Integrable (fun θ : ℝ ↦ θ ^ k) μ := by
    intro k
    change Integrable (fun θ : ℝ ↦ θ ^ k) (P.tilted fun x ↦ ω * y * x - ω * x ^ 2 / 2)
    rw [Measure.tilted,
      integrable_withDensity_iff (by fun_prop) (ae_of_all P fun _ ↦ ENNReal.ofReal_lt_top)]
    have h1 := (integrable_pow_mul_exp_tilted P hω (ω * y) k).const_mul
      (tiltedPartitionZ P ω (ω * y))⁻¹
    refine h1.congr (ae_of_all P fun θ ↦ ?_)
    have hnn : 0 ≤ Real.exp (ω * y * θ - ω * θ ^ 2 / 2) / tiltedPartitionZ P ω (ω * y) :=
      div_nonneg (Real.exp_pos _).le hZ_pos.le
    dsimp only
    rw [← tiltedPartitionZ_def, ENNReal.toReal_ofReal hnn]
    ring
  have hint1 : Integrable (fun θ : ℝ ↦ θ) μ := by simpa using hint_k 1
  have hint2 : Integrable (fun θ : ℝ ↦ θ ^ 2) μ := hint_k 2
  have hsub_int : Integrable (fun θ : ℝ ↦ θ ^ 2 - 2 * m * θ) μ :=
    hint2.sub (hint1.const_mul (2 * m))
  have hexp : (fun θ : ℝ ↦ (θ - m) ^ 2) =
      fun θ ↦ (θ ^ 2 - 2 * m * θ) + m ^ 2 := by
    ext θ; ring
  change ∫ θ, (θ - m) ^ 2 ∂μ = (∫ θ, θ ^ 2 ∂μ) - m ^ 2
  rw [hexp, integral_add hsub_int (integrable_const (m ^ 2)),
    integral_sub hint2 (hint1.const_mul (2 * m)), integral_const_mul, integral_const,
    probReal_univ, one_smul]
  have hm_eq : ∫ θ, θ ∂μ = m := integral_id_gaussianChannelPosterior P ω y
  rw [hm_eq]
  ring

/-! ### Shifted Gaussian location-prior closed forms and critical-point uniqueness -/

private lemma gaussianPDFReal_shift_mul_exp_eq (α : ℝ) {v₀ : ℝ≥0} (hv : v₀ ≠ 0) {ω : ℝ}
    (hω : 0 < ω) (y x : ℝ) :
    gaussianPDFReal α v₀ x * Real.exp (ω * y * x - ω * x ^ 2 / 2) =
      ((Real.sqrt (1 + (v₀ : ℝ) * ω))⁻¹ *
        Real.exp (-α ^ 2 / (2 * (v₀ : ℝ)) +
          ((α / (v₀ : ℝ) + ω * y) ^ 2 * (v₀ : ℝ)) / (2 * (1 + (v₀ : ℝ) * ω)))) *
        gaussianPDFReal ((α + (v₀ : ℝ) * ω * y) / (1 + (v₀ : ℝ) * ω))
          (v₀ / (1 + (v₀ : ℝ) * ω).toNNReal) x := by
  have hv_ne : (v₀ : ℝ) ≠ 0 := (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)).ne'
  have hden : 0 < 1 + (v₀ : ℝ) * ω := by positivity
  rw [gaussianPDFReal, gaussianPDFReal, NNReal.coe_div, Real.coe_toNNReal _ hden.le]
  have hsqrt : (Real.sqrt (2 * Real.pi * (v₀ : ℝ)))⁻¹ =
      (Real.sqrt (1 + (v₀ : ℝ) * ω))⁻¹ *
        (Real.sqrt (2 * Real.pi * ((v₀ : ℝ) / (1 + (v₀ : ℝ) * ω))))⁻¹ := by
    rw [← mul_inv, ← Real.sqrt_mul hden.le]
    congr 2
    field_simp [hden.ne']
  have hexp : Real.exp (-(x - α) ^ 2 / (2 * (v₀ : ℝ))) * Real.exp (ω * y * x - ω * x ^ 2 / 2) =
      Real.exp (-α ^ 2 / (2 * (v₀ : ℝ)) +
        ((α / (v₀ : ℝ) + ω * y) ^ 2 * (v₀ : ℝ)) / (2 * (1 + (v₀ : ℝ) * ω))) *
      Real.exp (-(x - (α + (v₀ : ℝ) * ω * y) / (1 + (v₀ : ℝ) * ω)) ^ 2 /
        (2 * ((v₀ : ℝ) / (1 + (v₀ : ℝ) * ω)))) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    field_simp [hv_ne, hden.ne']
    ring
  rw [mul_assoc, hsqrt, hexp]
  ring

/-- **Gaussian location-prior posterior law**: for a Gaussian prior `gaussianReal α v₀` and channel
precision `ω > 0`, the posterior `gaussianChannelPosterior (gaussianReal α v₀) ω y` is Gaussian
with mean `(α + v₀ * ω * y) / (1 + v₀ * ω)` and variance `v₀ / (1 + v₀ * ω)`. -/
theorem gaussianChannelPosterior_gaussianReal (α : ℝ) (v₀ : ℝ≥0) {ω : ℝ} (hω : 0 < ω) (y : ℝ) :
    gaussianChannelPosterior (gaussianReal α v₀) ω y =
      gaussianReal ((α + (v₀ : ℝ) * ω * y) / (1 + (v₀ : ℝ) * ω))
        (v₀ / (1 + (v₀ : ℝ) * ω).toNNReal) := by
  by_cases hv : v₀ = 0
  · subst hv
    simp only [NNReal.coe_zero, zero_mul, add_zero, div_one, zero_div]
    rw [gaussianChannelPosterior_def, tiltedPosterior_def, gaussianReal_zero_var]
    have h_ae : (fun x : ℝ ↦ ω * y * x - ω * x ^ 2 / 2) =ᵐ[Measure.dirac α]
        fun _ ↦ ω * y * α - ω * α ^ 2 / 2 := by
      rw [Filter.EventuallyEq,
        ae_dirac_iff (isClosed_eq (by fun_prop) continuous_const).measurableSet]
    rw [MeasureTheory.tilted_congr h_ae]
    ext s hs
    rw [Measure.tilted, withDensity_apply _ hs]
    simp only [integral_dirac]
    have hpos : 0 < Real.exp (ω * y * α - ω * α ^ 2 / 2) := Real.exp_pos _
    rw [div_self hpos.ne', ENNReal.ofReal_one]
    simp [hs]
  · have hden : 0 < 1 + (v₀ : ℝ) * ω := by positivity
    have hv_post : v₀ / (1 + (v₀ : ℝ) * ω).toNNReal ≠ 0 :=
      div_ne_zero hv (Real.toNNReal_pos.mpr hden).ne'
    let C : ℝ := (Real.sqrt (1 + (v₀ : ℝ) * ω))⁻¹ *
      Real.exp (-α ^ 2 / (2 * (v₀ : ℝ)) +
        ((α / (v₀ : ℝ) + ω * y) ^ 2 * (v₀ : ℝ)) / (2 * (1 + (v₀ : ℝ) * ω)))
    have hC_pos : 0 < C := by positivity
    have hZ : ∫ x, Real.exp (ω * y * x - ω * x ^ 2 / 2) ∂gaussianReal α v₀ = C := by
      rw [integral_gaussianReal_eq_integral_smul hv]
      have hfun : (fun x ↦ gaussianPDFReal α v₀ x • Real.exp (ω * y * x - ω * x ^ 2 / 2)) =
          fun x ↦ C * gaussianPDFReal ((α + (v₀ : ℝ) * ω * y) / (1 + (v₀ : ℝ) * ω))
            (v₀ / (1 + (v₀ : ℝ) * ω).toNNReal) x := by
        ext x
        rw [smul_eq_mul]
        exact gaussianPDFReal_shift_mul_exp_eq α hv hω y x
      rw [hfun, integral_const_mul, integral_gaussianPDFReal_eq_one _ hv_post, mul_one]
    rw [gaussianChannelPosterior_def, tiltedPosterior_def, Measure.tilted, hZ,
      gaussianReal_of_var_ne_zero α hv,
      ← withDensity_mul volume (measurable_gaussianPDF α v₀) (by fun_prop),
      gaussianReal_of_var_ne_zero _ hv_post]
    congr 1
    ext x
    rw [Pi.mul_apply, gaussianPDF, gaussianPDF,
      ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg α v₀ x)]
    congr 1
    rw [mul_div_assoc', gaussianPDFReal_shift_mul_exp_eq α hv hω y x,
      mul_div_cancel_left₀ _ hC_pos.ne']

/-- **Gaussian location-prior posterior mean**: when $v_0 = \omega_0^{-1}$ with $\omega_0 > 0$ and
$\omega > 0$,
`gaussianChannelPostMean (gaussianReal α (ω₀⁻¹).toNNReal) ω y =
  (ω₀ / (ω₀ + ω)) * α + (ω / (ω₀ + ω)) * y`. -/
theorem gaussianChannelPostMean_gaussianReal (α : ℝ) {ω₀ ω : ℝ} (hω₀ : 0 < ω₀) (hω : 0 < ω)
    (y : ℝ) :
    gaussianChannelPostMean (gaussianReal α (ω₀⁻¹).toNNReal) ω y =
      (ω₀ / (ω₀ + ω)) * α + (ω / (ω₀ + ω)) * y := by
  rw [← integral_id_gaussianChannelPosterior,
    gaussianChannelPosterior_gaussianReal α (ω₀⁻¹).toNNReal hω y, integral_id_gaussianReal]
  rw [Real.coe_toNNReal _ (inv_nonneg.mpr hω₀.le)]
  have hsum : 0 < ω₀ + ω := add_pos hω₀ hω
  field_simp [hω₀.ne', hsum.ne']

/-- **Gaussian location-prior posterior variance**: when $v_0 = \omega_0^{-1}$ with $\omega_0 > 0$
and $\omega > 0$, `gaussianChannelPostVar (gaussianReal α ⟨ω₀⁻¹, ...⟩) ω y = (ω₀ + ω)⁻¹`. -/
theorem gaussianChannelPostVar_gaussianReal (α : ℝ) {ω₀ ω : ℝ} (hω₀ : 0 < ω₀) (hω : 0 < ω)
    (y : ℝ) :
    gaussianChannelPostVar (gaussianReal α (ω₀⁻¹).toNNReal) ω y = (ω₀ + ω)⁻¹ := by
  have hpost := gaussianChannelPosterior_gaussianReal α (ω₀⁻¹).toNNReal hω y
  have hm := integral_id_gaussianChannelPosterior (gaussianReal α (ω₀⁻¹).toNNReal) ω y
  rw [gaussianChannelPostVar_apply, ← hm, hpost, integral_id_gaussianReal]
  have hvar := TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal
    ((α + ((ω₀⁻¹).toNNReal : ℝ) * ω * y) / (1 + ((ω₀⁻¹).toNNReal : ℝ) * ω))
    ((ω₀⁻¹).toNNReal / (1 + ((ω₀⁻¹).toNNReal : ℝ) * ω).toNNReal) 1
  have hdf1 : Nat.doubleFactorial (2 * 1 - 1) = 1 := rfl
  rw [show 2 * 1 = 2 by rfl, pow_one, hdf1, Nat.cast_one, mul_one] at hvar
  rw [hvar]
  simp only [NNReal.coe_div, Real.coe_toNNReal _ (inv_nonneg.mpr hω₀.le),
    Real.coe_toNNReal _ (by positivity : 0 ≤ 1 + ω₀⁻¹ * ω)]
  have hsum : 0 < ω₀ + ω := add_pos hω₀ hω
  field_simp [hω₀.ne', hsum.ne']

/-- **Unique population critical point for Gaussian location priors**: for any true prior `P_star`
with finite first moment `∫ θ_star, θ_star ∂P_star = α_star`, true precision `ω_star > 0`, prior
precision `ω₀ > 0`, and channel precision `ω > 0`, the expected posterior mean equals `α` if and
only if `α = α_star`. -/
theorem expectedPostMean_gaussianReal_eq_self_iff {P_star : Measure ℝ}
    [IsProbabilityMeasure P_star] {α_star : ℝ} (hP : Integrable (fun θ ↦ θ) P_star)
    (hmean : ∫ θ_star, θ_star ∂P_star = α_star) {ω₀ ω ω_star : ℝ} (hω₀ : 0 < ω₀) (hω : 0 < ω)
    (hωs : 0 < ω_star) (α : ℝ) :
    (∫ θ_star, (∫ z, gaussianChannelPostMean (gaussianReal α (ω₀⁻¹).toNNReal) ω (θ_star + z)
      ∂gaussianReal 0 (ω_star⁻¹).toNNReal) ∂P_star = α) ↔ α = α_star := by
  have _ := hωs
  simp_rw [gaussianChannelPostMean_gaussianReal α hω₀ hω]
  have hinner : ∀ θ_star : ℝ,
      ∫ z, ((ω₀ / (ω₀ + ω)) * α + (ω / (ω₀ + ω)) * (θ_star + z))
        ∂gaussianReal 0 (ω_star⁻¹).toNNReal =
        (ω₀ / (ω₀ + ω)) * α + (ω / (ω₀ + ω)) * θ_star := by
    intro θ_star
    have hz_int : Integrable (fun z : ℝ ↦ z) (gaussianReal 0 (ω_star⁻¹).toNNReal) :=
      (memLp_id_gaussianReal' (μ := 0) (v := (ω_star⁻¹).toNNReal) 1 ENNReal.one_ne_top).integrable
        le_rfl
    have hrew : (fun z : ℝ ↦ (ω₀ / (ω₀ + ω)) * α + (ω / (ω₀ + ω)) * (θ_star + z)) =
        fun z ↦ ((ω₀ / (ω₀ + ω)) * α + (ω / (ω₀ + ω)) * θ_star) + (ω / (ω₀ + ω)) * z := by
      ext z; ring
    rw [hrew, integral_add (integrable_const _) (hz_int.const_mul _), integral_const,
      probReal_univ, one_smul, integral_const_mul, integral_id_gaussianReal, mul_zero, add_zero]
  simp_rw [hinner]
  rw [integral_add (integrable_const _) (hP.const_mul _), integral_const, probReal_univ,
    one_smul, integral_const_mul, hmean]
  have hsum : 0 < ω₀ + ω := add_pos hω₀ hω
  constructor <;> intro h
  · have hsub : (ω / (ω₀ + ω)) * (α - α_star) = 0 := by
      have h1 : α - ((ω₀ / (ω₀ + ω)) * α + (ω / (ω₀ + ω)) * α_star) = 0 :=
        sub_eq_zero.mpr h.symm
      calc
        (ω / (ω₀ + ω)) * (α - α_star)
          = α - ((ω₀ / (ω₀ + ω)) * α + (ω / (ω₀ + ω)) * α_star) := by
              field_simp [hsum.ne']
              ring
        _ = 0 := h1
    rcases mul_eq_zero.mp hsub with hdiv0 | hdiff0
    · exfalso
      exact (div_pos hω hsum).ne' hdiv0
    · exact sub_eq_zero.mp hdiff0
  · subst h
    field_simp [hsum.ne']

end ProbabilityTheory

namespace Matrix

/-! ### Diagonal-plus-rank-one positive-definite matrices and Sherman-Morrison resolvents -/

/-- Diagonal-plus-rank-one symmetric precision matrix
`Λ = Matrix.diagonal a + σSq⁻¹ • Matrix.vecMulVec c c`. -/
noncomputable def diagAddRankOne {M : ℕ} (a c : Fin M → ℝ) (σSq : ℝ) :
    Matrix (Fin M) (Fin M) ℝ :=
  Matrix.diagonal a + σSq⁻¹ • Matrix.vecMulVec c c

theorem diagAddRankOne_def {M : ℕ} (a c : Fin M → ℝ) (σSq : ℝ) :
    diagAddRankOne a c σSq = Matrix.diagonal a + σSq⁻¹ • Matrix.vecMulVec c c := by
  rfl

@[simp]
theorem diagAddRankOne_apply {M : ℕ} (a c : Fin M → ℝ) (σSq : ℝ) (i j : Fin M) :
    diagAddRankOne a c σSq i j =
      (if i = j then a i else 0) + σSq⁻¹ * (c i * c j) := by
  simp [diagAddRankOne, Matrix.diagonal_apply, Matrix.vecMulVec_apply]

/-- `diagAddRankOne a c σSq` is symmetric (`IsHermitian`). -/
theorem isHermitian_diagAddRankOne {M : ℕ} (a c : Fin M → ℝ) (σSq : ℝ) :
    (diagAddRankOne a c σSq).IsHermitian := by
  ext i j
  simp only [conjTranspose_apply, star_trivial, diagAddRankOne_apply]
  by_cases hij : i = j
  · subst hij; simp
  · have hji : j ≠ i := Ne.symm hij
    simp only [hij, hji, ↓reduceIte]
    ring

/-- When `∀ m, 0 < a m` and `0 < σSq`, `diagAddRankOne a c σSq` is strictly positive definite. -/
theorem posDef_diagAddRankOne {M : ℕ} {a : Fin M → ℝ} (ha : ∀ m, 0 < a m) (c : Fin M → ℝ)
    {σSq : ℝ} (hσ : 0 < σSq) : (diagAddRankOne a c σSq).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_diagAddRankOne a c σSq, ?_⟩
  intro x hx
  have hquad : dotProduct (star x) ((diagAddRankOne a c σSq).mulVec x) =
      (∑ m : Fin M, a m * (x m) ^ 2) + σSq⁻¹ * (∑ m : Fin M, c m * x m) ^ 2 := by
    have hexp : dotProduct (star x) ((diagAddRankOne a c σSq).mulVec x) =
        (∑ i : Fin M, ∑ j : Fin M, x i * ((if i = j then a i else 0) * x j)) +
          ∑ i : Fin M, ∑ j : Fin M, x i * (σSq⁻¹ * (c i * c j) * x j) := by
      simp only [dotProduct, Matrix.mulVec, diagAddRankOne_apply, star_trivial]
      simp_rw [Finset.mul_sum, add_mul, mul_add, Finset.sum_add_distrib]
    rw [hexp]
    have hpart1 : (∑ i : Fin M, ∑ j : Fin M, x i * ((if i = j then a i else 0) * x j)) =
        ∑ m : Fin M, a m * (x m) ^ 2 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single i]
      · simp only [↓reduceIte]
        ring
      · intro j _ hji
        simp [hji.symm]
      · intro hi
        exact (hi (Finset.mem_univ i)).elim
    have hpart2 : (∑ i : Fin M, ∑ j : Fin M, x i * (σSq⁻¹ * (c i * c j) * x j)) =
        σSq⁻¹ * (∑ m : Fin M, c m * x m) ^ 2 := by
      rw [sq, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hpart1, hpart2]
  rw [hquad]
  obtain ⟨m₀, hm₀⟩ : ∃ m₀ : Fin M, x m₀ ≠ 0 := Function.ne_iff.mp hx
  have hsum_pos : 0 < ∑ m : Fin M, a m * (x m) ^ 2 := by
    refine Finset.sum_pos' (fun m _ ↦ mul_nonneg (ha m).le (sq_nonneg _))
      ⟨m₀, Finset.mem_univ m₀, ?_⟩
    exact mul_pos (ha m₀) (sq_pos_of_ne_zero hm₀)
  have hrk1_nn : 0 ≤ σSq⁻¹ * (∑ m : Fin M, c m * x m) ^ 2 :=
    mul_nonneg (inv_nonneg.mpr hσ.le) (sq_nonneg _)
  linarith

/-- Under `∀ m, 0 < a m` and `0 < σSq`, `diagAddRankOne a c σSq` is invertible (`IsUnit`). -/
theorem isUnit_diagAddRankOne {M : ℕ} {a : Fin M → ℝ} (ha : ∀ m, 0 < a m) (c : Fin M → ℝ)
    {σSq : ℝ} (hσ : 0 < σSq) : IsUnit (diagAddRankOne a c σSq) :=
  (posDef_diagAddRankOne ha c hσ).isUnit

/-- Explicit inverse action `(diagAddRankOne a c σSq)⁻¹ *ᵥ c` via Sherman-Morrison. -/
theorem mulVec_inv_diagAddRankOne {M : ℕ} {a : Fin M → ℝ} (ha : ∀ m, 0 < a m) (c : Fin M → ℝ)
    {σSq : ℝ} (hσ : 0 < σSq) :
    (diagAddRankOne a c σSq)⁻¹.mulVec c =
      (1 + σSq⁻¹ * ∑ m : Fin M, c m ^ 2 / a m)⁻¹ • fun m ↦ c m / a m := by
  set S : ℝ := ∑ m : Fin M, c m ^ 2 / a m
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun m _ ↦ div_nonneg (sq_nonneg _) (ha m).le
  have hden_pos : 0 < 1 + σSq⁻¹ * S := by positivity
  let w : Fin M → ℝ := (1 + σSq⁻¹ * S)⁻¹ • fun m ↦ c m / a m
  have hw : (diagAddRankOne a c σSq).mulVec w = c := by
    ext i
    simp only [Matrix.mulVec, dotProduct, diagAddRankOne_apply, w, Pi.smul_apply, smul_eq_mul,
      add_mul, Finset.sum_add_distrib]
    have hdiag : (∑ j : Fin M, (if i = j then a i else 0) * ((1 + σSq⁻¹ * S)⁻¹ * (c j / a j))) =
        (1 + σSq⁻¹ * S)⁻¹ * c i := by
      rw [Finset.sum_eq_single i]
      · simp only [↓reduceIte]
        have hai : a i ≠ 0 := (ha i).ne'
        field_simp [hai]
      · intro j _ hji; simp [hji.symm]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    have hrk1 : (∑ j : Fin M, σSq⁻¹ * (c i * c j) * ((1 + σSq⁻¹ * S)⁻¹ * (c j / a j))) =
        (1 + σSq⁻¹ * S)⁻¹ * (σSq⁻¹ * S) * c i := by
      have hfactor : ∀ j : Fin M,
          σSq⁻¹ * (c i * c j) * ((1 + σSq⁻¹ * S)⁻¹ * (c j / a j)) =
            ((1 + σSq⁻¹ * S)⁻¹ * σSq⁻¹ * c i) * (c j ^ 2 / a j) := fun j ↦ by ring
      simp_rw [hfactor, ← Finset.mul_sum]
      change ((1 + σSq⁻¹ * S)⁻¹ * σSq⁻¹ * c i) * S = _
      ring
    rw [hdiag, hrk1]
    have hne : 1 + σSq⁻¹ * S ≠ 0 := hden_pos.ne'
    field_simp [hne]
  have hdet : IsUnit (diagAddRankOne a c σSq).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_diagAddRankOne ha c hσ)
  calc
    (diagAddRankOne a c σSq)⁻¹.mulVec c
      = (diagAddRankOne a c σSq)⁻¹.mulVec ((diagAddRankOne a c σSq).mulVec w) := by rw [hw]
    _ = ((diagAddRankOne a c σSq)⁻¹ * diagAddRankOne a c σSq).mulVec w :=
        Matrix.mulVec_mulVec w (diagAddRankOne a c σSq)⁻¹ (diagAddRankOne a c σSq)
    _ = w := by rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]

/-- **Sherman-Morrison quadratic form**: for `Λ = diag(a) + σSq⁻¹ c cᵀ` with `a_m > 0` and
`σSq > 0`, `c ⬝ᵥ (Λ⁻¹ *ᵥ c) = (∑ m, c_m^2 / a_m) / (1 + σSq⁻¹ * ∑ m, c_m^2 / a_m)`. -/
theorem dotProduct_inv_diagAddRankOne {M : ℕ} {a : Fin M → ℝ} (ha : ∀ m, 0 < a m)
    (c : Fin M → ℝ) {σSq : ℝ} (hσ : 0 < σSq) :
    dotProduct c ((diagAddRankOne a c σSq)⁻¹.mulVec c) =
      (∑ m : Fin M, c m ^ 2 / a m) / (1 + σSq⁻¹ * ∑ m : Fin M, c m ^ 2 / a m) := by
  rw [mulVec_inv_diagAddRankOne ha c hσ]
  simp only [dotProduct, Pi.smul_apply, smul_eq_mul]
  have hterm : ∀ m : Fin M,
      c m * ((1 + σSq⁻¹ * ∑ j : Fin M, c j ^ 2 / a j)⁻¹ * (c m / a m)) =
        (1 + σSq⁻¹ * ∑ j : Fin M, c j ^ 2 / a j)⁻¹ * (c m ^ 2 / a m) := fun m ↦ by ring
  simp_rw [hterm, ← Finset.mul_sum, div_eq_inv_mul]

/-- Complementarity identity
`1 - σSq⁻¹ * (c ⬝ᵥ (Λ⁻¹ *ᵥ c)) = 1 / (1 + σSq⁻¹ * ∑ m, c_m^2 / a_m)`. -/
theorem one_sub_inv_mul_dotProduct_inv_diagAddRankOne {M : ℕ} {a : Fin M → ℝ}
    (ha : ∀ m, 0 < a m) (c : Fin M → ℝ) {σSq : ℝ} (hσ : 0 < σSq) :
    1 - σSq⁻¹ * dotProduct c ((diagAddRankOne a c σSq)⁻¹.mulVec c) =
      1 / (1 + σSq⁻¹ * ∑ m : Fin M, c m ^ 2 / a m) := by
  rw [dotProduct_inv_diagAddRankOne ha c hσ]
  set S : ℝ := ∑ m : Fin M, c m ^ 2 / a m
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun m _ ↦ div_nonneg (sq_nonneg _) (ha m).le
  have hden_pos : 0 < 1 + σSq⁻¹ * S := by positivity
  field_simp [hden_pos.ne']
  ring

/-- Strict upper bound `c ⬝ᵥ (Λ⁻¹ *ᵥ c) < σSq` for any `a_m > 0`, `c : Fin M → ℝ`, and `σSq > 0`. -/
theorem dotProduct_inv_diagAddRankOne_lt_sigmaSq {M : ℕ} {a : Fin M → ℝ} (ha : ∀ m, 0 < a m)
    (c : Fin M → ℝ) {σSq : ℝ} (hσ : 0 < σSq) :
    dotProduct c ((diagAddRankOne a c σSq)⁻¹.mulVec c) < σSq := by
  have h := one_sub_inv_mul_dotProduct_inv_diagAddRankOne ha c hσ
  set S : ℝ := ∑ m : Fin M, c m ^ 2 / a m
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun m _ ↦ div_nonneg (sq_nonneg _) (ha m).le
  have hrhs_pos : 0 < 1 / (1 + σSq⁻¹ * S) := by positivity
  have hlt1 : σSq⁻¹ * dotProduct c ((diagAddRankOne a c σSq)⁻¹.mulVec c) < 1 := by linarith
  have hmul := mul_lt_mul_of_pos_left hlt1 hσ
  rwa [← mul_assoc, mul_inv_cancel₀ hσ.ne', one_mul, mul_one] at hmul

end Matrix
