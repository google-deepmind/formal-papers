/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Probability.Distributions.Gaussian.Basic

/-!
# Logarithmic Resolvent Moment Bounds for Univariate and Bivariate Gaussians

This module establishes explicit, non-asymptotic logarithmic moment bounds for the resolvent
modulus `‖(Z : ℂ) + i η‖⁻¹` of univariate and nondegenerate bivariate Gaussian random variables,
together with a sharpness counterexample for the positive-part logarithm:

1. **Univariate Gaussian resolvent moment bound**: for any mean `μ : ℝ`, standard deviation
   `σ > 0`, and spectral scale `η > 0`,
   `∫ x, ‖(x : ℂ) + I * η‖⁻¹ ∂(gaussianReal μ ⟨σ ^ 2, _⟩) ≤ (2 / σ) * (1 + max 0 (log (σ / η)))`,
   with the specialization `(2 / σ) * (1 + log (σ / η))` whenever `η ≤ σ`, and the `HasLaw` form
   for arbitrary probability spaces.
2. **Sharpness of the positive-part logarithm**: omitting `max 0` in `1 + max 0 (log (σ / η))`
   renders the bound false for every constant `C > 0` whenever `σ < e⁻¹ η` (e.g. `σ = 1`, `η = 10`).
3. **Bivariate Gaussian resolvent product bound**: for `0 < σ₁`, `0 < σ₂`, `δ : ℝ` with
   determinant `D = σ₁ ^ 2 * σ₂ ^ 2 - δ ^ 2 > 0`, let `bivariateCovMatrix σ₁ σ₂ δ` be the
   symmetric positive-definite `2 × 2` covariance matrix `[[σ₁², δ], [δ, σ₂²]]`. Conditioning
   on one coordinate via the Cholesky representation of `multivariateGaussian 0 S` bounds
   `∫ z, (‖z 0 + I η‖ * ‖z 1 + I η‖)⁻¹ ∂μ₂` by `(4 / √D)` times
   `min ((1 + log₊(σ₁ / η))(1 + log₊(√D / (η σ₁))), (1 + log₊(σ₂ / η))(1 + log₊(√D / (η σ₂))))`.

## Main declarations

* `ProbabilityTheory.integrable_inv_norm_add_I_mul_gaussianReal`: integrability of
  `x ↦ ‖(x : ℂ) + Complex.I * η‖⁻¹` under `gaussianReal μ v`.
* `ProbabilityTheory.integral_inv_norm_add_I_mul_gaussianReal_le`: explicit univariate Gaussian
  logarithmic resolvent bound with `max 0 (Real.log (σ / η))`.
* `ProbabilityTheory.integral_inv_norm_add_I_mul_gaussianReal_le_of_le`: specialization for
  `0 < η ≤ σ`.
* `ProbabilityTheory.HasLaw.integral_inv_norm_add_I_mul_le`: `HasLaw` form on arbitrary
  probability spaces.
* `ProbabilityTheory.exists_counterexample_gaussianResolvent_without_posPart`: counterexample
  showing `1 + Real.log (σ / η)` fails without `max 0` when `σ < e⁻¹ η`.
* `ProbabilityTheory.bivariateCovMatrix`: canonical `2 × 2` symmetric covariance matrix
  `[[σ₁², δ], [δ, σ₂²]]`, with `_def`, entry `@[simp]` lemmas, `det_bivariateCovMatrix`, and
  `posSemidef_bivariateCovMatrix`.
* `ProbabilityTheory.integral_inv_norm_prod_multivariateGaussian_le`: bivariate Gaussian
  resolvent product bound with explicit `min` over both conditioning orders.
* `ProbabilityTheory.HasLaw.integral_inv_norm_prod_multivariateGaussian_le`: `HasLaw` form on
  arbitrary probability spaces.

## References

* Albert Zhang, *Almost-optimal bulk regularity conditions in the CLT for G$β$E*,
  arXiv:2610.24211 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Complex Matrix MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Real RealInnerProductSpace

namespace ProbabilityTheory

/-! ### 1. Univariate Gaussian Resolvent Moment Bound -/

section UnivariateGaussianResolvent

private lemma norm_ofReal_add_I_mul_eq (x η : ℝ) :
    ‖(x : ℂ) + Complex.I * (η : ℂ)‖ = Real.sqrt (x ^ 2 + η ^ 2) := by
  rw [Complex.norm_def, Complex.normSq_apply]
  simp [sq]

private lemma inv_norm_add_I_mul_le_inv_abs {x η : ℝ} (hx : x ≠ 0) :
    ‖(x : ℂ) + Complex.I * (η : ℂ)‖⁻¹ ≤ |x|⁻¹ := by
  rw [norm_ofReal_add_I_mul_eq]
  refine inv_anti₀ (abs_pos.mpr hx) ?_
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by linarith [sq_nonneg η])

private lemma inv_norm_add_I_mul_le_inv_eta {x η : ℝ} (hη : 0 < η) :
    ‖(x : ℂ) + Complex.I * (η : ℂ)‖⁻¹ ≤ η⁻¹ := by
  rw [norm_ofReal_add_I_mul_eq]
  refine inv_anti₀ hη ?_
  calc η = Real.sqrt (η ^ 2) := (Real.sqrt_sq hη.le).symm
    _ ≤ Real.sqrt (x ^ 2 + η ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg x])

private lemma continuous_inv_norm_add_I_mul {η : ℝ} (hη : 0 < η) :
    Continuous (fun x : ℝ ↦ ‖(x : ℂ) + Complex.I * (η : ℂ)‖⁻¹) := by
  refine Continuous.inv₀ (by fun_prop) fun x ↦ ?_
  rw [norm_ofReal_add_I_mul_eq]
  positivity

private lemma continuous_inv_sqrt_sq_add_sq {η : ℝ} (hη : 0 < η) :
    Continuous (fun x : ℝ ↦ (Real.sqrt (x ^ 2 + η ^ 2))⁻¹) :=
  Continuous.inv₀ (by fun_prop) fun x ↦ by positivity

/-- For `η > 0`, `x ↦ ‖(x : ℂ) + I * η‖⁻¹` is integrable under any real Gaussian law. -/
theorem integrable_inv_norm_add_I_mul_gaussianReal (μ : ℝ) (v : ℝ≥0) {η : ℝ} (hη : 0 < η) :
    Integrable (fun x : ℝ ↦ ‖(x : ℂ) + Complex.I * (η : ℂ)‖⁻¹) (gaussianReal μ v) := by
  refine Integrable.of_bound (continuous_inv_norm_add_I_mul hη).aestronglyMeasurable
    η⁻¹ (.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
  exact inv_norm_add_I_mul_le_inv_eta hη

private lemma gaussianPDFReal_le_inv_sqrt_two_pi_mul (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    gaussianPDFReal μ (NNReal.mk (σ ^ 2) (sq_nonneg σ)) x ≤ (Real.sqrt (2 * π) * σ)⁻¹ := by
  rw [gaussianPDFReal_def]
  simp only [NNReal.coe_mk]
  have hsq : Real.sqrt (2 * π * σ ^ 2) = Real.sqrt (2 * π) * σ := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hσ.le]
  rw [hsq]
  have hexp : Real.exp (-(x - μ) ^ 2 / (2 * σ ^ 2)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
  calc (Real.sqrt (2 * π) * σ)⁻¹ * Real.exp (-(x - μ) ^ 2 / (2 * σ ^ 2))
      ≤ (Real.sqrt (2 * π) * σ)⁻¹ * 1 :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = (Real.sqrt (2 * π) * σ)⁻¹ := mul_one _

private lemma integral_inv_sqrt_sq_add_sq {σ η : ℝ} (hσ : 0 < σ) (hη : 0 < η) :
    ∫ x in (0 : ℝ)..σ, (Real.sqrt (x ^ 2 + η ^ 2))⁻¹ =
      Real.log (σ / η + Real.sqrt ((σ / η) ^ 2 + 1)) := by
  let F : ℝ → ℝ := fun x ↦ Real.log (x + Real.sqrt (x ^ 2 + η ^ 2))
  have hpos : ∀ x : ℝ, 0 < x + Real.sqrt (x ^ 2 + η ^ 2) := fun x ↦ by
    have hlt : |x| < Real.sqrt (x ^ 2 + η ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg x) (by linarith [sq_pos_of_pos hη])
    linarith [neg_abs_le x]
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) σ, HasDerivAt F (Real.sqrt (x ^ 2 + η ^ 2))⁻¹ x := by
    intro x _
    have hrad : 0 < x ^ 2 + η ^ 2 := by positivity
    have hsqd : HasDerivAt (fun t : ℝ ↦ Real.sqrt (t ^ 2 + η ^ 2))
        (x / Real.sqrt (x ^ 2 + η ^ 2)) x := by
      have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2 + η ^ 2) (2 * x) x := by
        simpa using (hasDerivAt_pow 2 x).add_const (η ^ 2)
      have h2 := h1.rpow_const (p := (1 / 2 : ℝ)) (Or.inl hrad.ne')
      have hfun : (fun t : ℝ ↦ Real.sqrt (t ^ 2 + η ^ 2)) =
          fun t : ℝ ↦ (t ^ 2 + η ^ 2) ^ (1 / 2 : ℝ) := funext fun t ↦ Real.sqrt_eq_rpow _
      rw [hfun]
      convert h2 using 1
      have hden1 : Real.sqrt (x ^ 2 + η ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hrad).ne'
      have hrpow : (x ^ 2 + η ^ 2) ^ ((1 / 2 : ℝ) - 1) = (Real.sqrt (x ^ 2 + η ^ 2))⁻¹ := by
        rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hrad.le,
          ← Real.sqrt_eq_rpow]
      rw [hrpow]
      field_simp [hden1]
    have hsumd : HasDerivAt (fun t : ℝ ↦ t + Real.sqrt (t ^ 2 + η ^ 2))
        (1 + x / Real.sqrt (x ^ 2 + η ^ 2)) x := (hasDerivAt_id x).add hsqd
    convert hsumd.log (hpos x).ne' using 1
    have hden1 : Real.sqrt (x ^ 2 + η ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hrad).ne'
    have hden2 : x + Real.sqrt (x ^ 2 + η ^ 2) ≠ 0 := (hpos x).ne'
    field_simp [hden1, hden2]
    ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((continuous_inv_sqrt_sq_add_sq hη).intervalIntegrable (0 : ℝ) σ)
  rw [hftc]
  dsimp only [F]
  rw [zero_pow two_ne_zero, zero_add, zero_add, Real.sqrt_sq hη.le,
    ← Real.log_div (hpos σ).ne' hη.ne']
  congr 1
  have hsq : Real.sqrt ((σ / η) ^ 2 + 1) = Real.sqrt (σ ^ 2 + η ^ 2) / η := by
    rw [show (σ / η) ^ 2 + 1 = (σ ^ 2 + η ^ 2) / η ^ 2 by field_simp [hη.ne'],
      Real.sqrt_div (by positivity), Real.sqrt_sq hη.le]
  rw [hsq]
  ring

private lemma log_add_sqrt_sq_add_one_le {t : ℝ} (ht : 1 ≤ t) :
    Real.log (t + Real.sqrt (t ^ 2 + 1)) ≤ 1 + Real.log t := by
  have ht_pos : 0 < t := by linarith
  have h1 : t + Real.sqrt (t ^ 2 + 1) ≤ Real.exp 1 * t := by
    have hsq : Real.sqrt (t ^ 2 + 1) ≤ (3 / 2 : ℝ) * t := by
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith
    have he : (5 / 2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    nlinarith
  calc Real.log (t + Real.sqrt (t ^ 2 + 1))
      ≤ Real.log (Real.exp 1 * t) :=
        Real.log_le_log (by positivity) h1
    _ = Real.log (Real.exp 1) + Real.log t :=
        Real.log_mul (Real.exp_pos 1).ne' ht_pos.ne'
    _ = 1 + Real.log t := by rw [Real.log_exp]

private lemma two_div_sqrt_two_pi_le_one : 2 / Real.sqrt (2 * π) ≤ 1 := by
  rw [div_le_one (Real.sqrt_pos.mpr (by positivity))]
  have hpi : (2 : ℝ) ≤ π := Real.two_le_pi
  have h4 : (2 : ℝ) ^ 2 ≤ 2 * π := by nlinarith
  exact (Real.le_sqrt (by norm_num) (by positivity)).mpr h4

/-- **Univariate Gaussian logarithmic resolvent moment bound.**
For any mean `μ : ℝ`, standard deviation `σ > 0`, and imaginary shift `η > 0`,
`∫ x, ‖(x : ℂ) + i η‖⁻¹ ∂N(μ, σ²) ≤ (2 / σ) * (1 + max 0 (log (σ / η)))`. -/
theorem integral_inv_norm_add_I_mul_gaussianReal_le (μ : ℝ) {σ η : ℝ}
    (hσ : 0 < σ) (hη : 0 < η) :
    ∫ x : ℝ, ‖(x : ℂ) + Complex.I * (η : ℂ)‖⁻¹ ∂(gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩) ≤
      (2 / σ) * (1 + max 0 (Real.log (σ / η))) := by
  set v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hv_ne : v ≠ 0 := by
    intro h
    have hv0 : (v : ℝ) = 0 := congrArg (fun r : ℝ≥0 ↦ (r : ℝ)) h
    have hsq : σ ^ 2 = 0 := hv0
    nlinarith
  by_cases hση : σ ≤ η
  · have hbound : ∫ x : ℝ, ‖(x : ℂ) + Complex.I * (η : ℂ)‖⁻¹ ∂(gaussianReal μ v) ≤ η⁻¹ := by
      calc ∫ x : ℝ, ‖(x : ℂ) + Complex.I * (η : ℂ)‖⁻¹ ∂(gaussianReal μ v)
          ≤ ∫ _ : ℝ, η⁻¹ ∂(gaussianReal μ v) :=
            integral_mono (integrable_inv_norm_add_I_mul_gaussianReal μ v hη)
              (integrable_const _) fun x ↦ inv_norm_add_I_mul_le_inv_eta hη
        _ = η⁻¹ := by simp
    have hinv : η⁻¹ ≤ σ⁻¹ := inv_anti₀ hσ hση
    have hlog : 0 ≤ max 0 (Real.log (σ / η)) := le_max_left _ _
    calc ∫ x : ℝ, ‖(x : ℂ) + Complex.I * (η : ℂ)‖⁻¹ ∂(gaussianReal μ v)
        ≤ σ⁻¹ := hbound.trans hinv
      _ ≤ (2 / σ) * (1 + max 0 (Real.log (σ / η))) := by
          rw [div_eq_mul_inv]
          have : (0 : ℝ) < σ⁻¹ := inv_pos.mpr hσ
          nlinarith
  · push Not at hση
    have hratio : 1 ≤ σ / η := (one_le_div hη).mpr hση.le
    have hlog_nn : 0 ≤ Real.log (σ / η) := Real.log_nonneg hratio
    have hmax : max 0 (Real.log (σ / η)) = Real.log (σ / η) := max_eq_right hlog_nn
    rw [hmax]
    set s : Set ℝ := Icc (-σ) σ
    have hs : MeasurableSet s := measurableSet_Icc
    have hint := integrable_inv_norm_add_I_mul_gaussianReal μ v hη
    have hsplit : ∫ x : ℝ, ‖(x : ℂ) + Complex.I * (η : ℂ)‖⁻¹ ∂(gaussianReal μ v) =
        (∫ x in s, ‖(x : ℂ) + Complex.I * (η : ℂ)‖⁻¹ ∂(gaussianReal μ v)) +
        (∫ x in sᶜ, ‖(x : ℂ) + Complex.I * (η : ℂ)‖⁻¹ ∂(gaussianReal μ v)) :=
      (integral_add_compl hs hint).symm
    rw [hsplit]
    have htail : ∫ x in sᶜ, ‖(x : ℂ) + Complex.I * (η : ℂ)‖⁻¹ ∂(gaussianReal μ v) ≤ σ⁻¹ := by
      calc ∫ x in sᶜ, ‖(x : ℂ) + Complex.I * (η : ℂ)‖⁻¹ ∂(gaussianReal μ v)
          ≤ ∫ _ in sᶜ, σ⁻¹ ∂(gaussianReal μ v) := by
            refine setIntegral_mono_on hint.integrableOn (integrable_const _).integrableOn
              hs.compl fun x hx ↦ ?_
            have hgt : σ < |x| := by
              rw [mem_compl_iff, mem_Icc, not_and_or, not_le, not_le] at hx
              rcases hx with h1 | h2
              · rw [abs_of_neg (by linarith)]; linarith
              · rw [abs_of_pos (by linarith)]; linarith
            have hx0 : x ≠ 0 := by
              intro h0; rw [h0, abs_zero] at hgt; linarith
            exact (inv_norm_add_I_mul_le_inv_abs hx0).trans (inv_anti₀ hσ hgt.le)
        _ = (gaussianReal μ v).real sᶜ * σ⁻¹ := by simp [smul_eq_mul]
        _ ≤ 1 * σ⁻¹ := by
            refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr hσ.le)
            exact measureReal_le_one
        _ = σ⁻¹ := one_mul _
    have hcore : ∫ x in s, ‖(x : ℂ) + Complex.I * (η : ℂ)‖⁻¹ ∂(gaussianReal μ v) ≤
        σ⁻¹ * (1 + Real.log (σ / η)) := by
      rw [← integral_indicator hs, integral_gaussianReal_eq_integral_smul hv_ne]
      have hfn : (fun x : ℝ ↦ gaussianPDFReal μ v x •
            s.indicator (fun y : ℝ ↦ ‖(y : ℂ) + Complex.I * (η : ℂ)‖⁻¹) x) =
          s.indicator (fun x : ℝ ↦ gaussianPDFReal μ v x *
            (Real.sqrt (x ^ 2 + η ^ 2))⁻¹) := by
        ext x
        by_cases hx : x ∈ s
        · simp [hx, norm_ofReal_add_I_mul_eq]
        · simp [hx]
      rw [hfn, integral_indicator hs]
      have hint_core : IntegrableOn (fun x : ℝ ↦ gaussianPDFReal μ v x *
          (Real.sqrt (x ^ 2 + η ^ 2))⁻¹) s volume := by
        refine ContinuousOn.integrableOn_Icc ?_
        have h1 : Continuous (gaussianPDFReal μ v) := by
          rw [gaussianPDFReal_def]; fun_prop
        exact (h1.mul (continuous_inv_sqrt_sq_add_sq hη)).continuousOn
      have hint_dom : IntegrableOn (fun x : ℝ ↦ (Real.sqrt (2 * π) * σ)⁻¹ *
          (Real.sqrt (x ^ 2 + η ^ 2))⁻¹) s volume :=
        (continuous_const.mul (continuous_inv_sqrt_sq_add_sq hη)).continuousOn.integrableOn_Icc
      have hle1 : ∫ x in s, gaussianPDFReal μ v x * (Real.sqrt (x ^ 2 + η ^ 2))⁻¹ ≤
          (Real.sqrt (2 * π) * σ)⁻¹ * ∫ x in s, (Real.sqrt (x ^ 2 + η ^ 2))⁻¹ := by
        rw [← integral_const_mul]
        refine setIntegral_mono_on hint_core hint_dom hs fun x _ ↦ ?_
        exact mul_le_mul_of_nonneg_right (gaussianPDFReal_le_inv_sqrt_two_pi_mul μ hσ x)
          (by positivity)
      have hsym : ∫ x in s, (Real.sqrt (x ^ 2 + η ^ 2))⁻¹ =
          2 * ∫ x in (0 : ℝ)..σ, (Real.sqrt (x ^ 2 + η ^ 2))⁻¹ := by
        rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : -σ ≤ σ)]
        rw [← intervalIntegral.integral_add_adjacent_intervals
          (b := (0 : ℝ)) ((continuous_inv_sqrt_sq_add_sq hη).intervalIntegrable (-σ) 0)
          ((continuous_inv_sqrt_sq_add_sq hη).intervalIntegrable 0 σ)]
        have hneg : ∫ x in (-σ)..(0 : ℝ), (Real.sqrt (x ^ 2 + η ^ 2))⁻¹ =
            ∫ x in (0 : ℝ)..σ, (Real.sqrt (x ^ 2 + η ^ 2))⁻¹ := by
          have hcomp := intervalIntegral.integral_comp_neg
            (f := fun x : ℝ ↦ (Real.sqrt (x ^ 2 + η ^ 2))⁻¹) (a := (0 : ℝ)) (b := σ)
          simpa [neg_zero, neg_sq] using hcomp.symm
        linarith
      rw [hsym, integral_inv_sqrt_sq_add_sq hσ hη] at hle1
      have hlog_le := log_add_sqrt_sq_add_one_le hratio
      have hc : (Real.sqrt (2 * π) * σ)⁻¹ * 2 ≤ σ⁻¹ := by
        have h2pi := two_div_sqrt_two_pi_le_one
        have : (Real.sqrt (2 * π) * σ)⁻¹ * 2 = (2 / Real.sqrt (2 * π)) * σ⁻¹ := by
          field_simp [hσ.ne', (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < 2 * π)).ne']
        rw [this]
        exact mul_le_of_le_one_left (inv_nonneg.mpr hσ.le) h2pi
      have hlog_pos : 0 ≤ Real.log (σ / η + Real.sqrt ((σ / η) ^ 2 + 1)) := by
        refine Real.log_nonneg ?_
        linarith [Real.sqrt_nonneg ((σ / η) ^ 2 + 1)]
      calc ∫ x in s, gaussianPDFReal μ v x * (Real.sqrt (x ^ 2 + η ^ 2))⁻¹
          ≤ ((Real.sqrt (2 * π) * σ)⁻¹ * 2) *
              Real.log (σ / η + Real.sqrt ((σ / η) ^ 2 + 1)) := by linarith
        _ ≤ σ⁻¹ * Real.log (σ / η + Real.sqrt ((σ / η) ^ 2 + 1)) :=
            mul_le_mul_of_nonneg_right hc hlog_pos
        _ ≤ σ⁻¹ * (1 + Real.log (σ / η)) :=
            mul_le_mul_of_nonneg_left hlog_le (inv_nonneg.mpr hσ.le)
    have hfin : σ⁻¹ * (1 + Real.log (σ / η)) + σ⁻¹ ≤ (2 / σ) * (1 + Real.log (σ / η)) := by
      have hinv_pos : (0 : ℝ) < σ⁻¹ := inv_pos.mpr hσ
      have h2div : 2 / σ = 2 * σ⁻¹ := div_eq_mul_inv 2 σ
      rw [h2div]
      nlinarith
    linarith

/-- **Univariate Gaussian logarithmic resolvent bound for `0 < η ≤ σ`.**
In the regime `η ≤ σ`, `log (σ / η) ≥ 0` and the positive-part truncation disappears:
`∫ x, ‖(x : ℂ) + i η‖⁻¹ ∂N(μ, σ²) ≤ (2 / σ) * (1 + log (σ / η))`. -/
theorem integral_inv_norm_add_I_mul_gaussianReal_le_of_le (μ : ℝ) {σ η : ℝ}
    (hη : 0 < η) (hησ : η ≤ σ) :
    ∫ x : ℝ, ‖(x : ℂ) + Complex.I * (η : ℂ)‖⁻¹ ∂(gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩) ≤
      (2 / σ) * (1 + Real.log (σ / η)) := by
  have hσ : 0 < σ := hη.trans_le hησ
  have h := integral_inv_norm_add_I_mul_gaussianReal_le μ hσ hη
  rwa [max_eq_right (Real.log_nonneg ((one_le_div hη).mpr hησ))] at h

/-- **`HasLaw` form of the univariate Gaussian logarithmic resolvent bound.** -/
theorem HasLaw.integral_inv_norm_add_I_mul_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → ℝ} {μ σ η : ℝ} (hσ : 0 < σ) (hη : 0 < η)
    (hZ : HasLaw Z (gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩) P) :
    ∫ ω, ‖(Z ω : ℂ) + Complex.I * (η : ℂ)‖⁻¹ ∂P ≤
      (2 / σ) * (1 + max 0 (Real.log (σ / η))) := by
  have hmap := integral_map hZ.aemeasurable (continuous_inv_norm_add_I_mul hη).aestronglyMeasurable
  rw [hZ.map_eq] at hmap
  rw [← hmap]
  exact integral_inv_norm_add_I_mul_gaussianReal_le μ hσ hη

/-- **Sharpness of the positive-part logarithm in the univariate Gaussian resolvent bound.**
Without `max 0`, the raw bound `C * σ⁻¹ * (1 + log (σ / η))` fails for every constant `C > 0`
at `μ = 0`, `σ = 1`, `η = 10` (since the expectation is strictly positive while
`1 + log (1 / 10) < 0`). -/
theorem exists_counterexample_gaussianResolvent_without_posPart :
    ∃ (μ σ η : ℝ), 0 < σ ∧ 0 < η ∧ ∀ C > 0,
      ¬ (∫ x : ℝ, ‖(x : ℂ) + Complex.I * (η : ℂ)‖⁻¹ ∂(gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩) ≤
          C * σ⁻¹ * (1 + Real.log (σ / η))) := by
  refine ⟨0, 1, 10, zero_lt_one, by norm_num, fun C hC hle ↦ ?_⟩
  have hv_ne : (⟨(1 : ℝ) ^ 2, sq_nonneg 1⟩ : ℝ≥0) ≠ 0 := by simp
  have hpos : 0 < ∫ x : ℝ, ‖(x : ℂ) + Complex.I * ((10 : ℝ) : ℂ)‖⁻¹
      ∂(gaussianReal 0 ⟨(1 : ℝ) ^ 2, sq_nonneg 1⟩) := by
    rw [integral_gaussianReal_eq_integral_smul hv_ne]
    refine integral_pos_of_integrable_nonneg_ne_zero (x := (0 : ℝ)) ?_ ?_ ?_ ?_
    · have h1 : Continuous (gaussianPDFReal 0 (NNReal.mk ((1 : ℝ) ^ 2) (sq_nonneg 1))) := by
        rw [gaussianPDFReal_def]; fun_prop
      exact h1.smul (continuous_inv_norm_add_I_mul (by norm_num : (0 : ℝ) < 10))
    · rw [← TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul hv_ne]
      exact integrable_inv_norm_add_I_mul_gaussianReal 0 _ (by norm_num)
    · intro x
      exact smul_nonneg (gaussianPDFReal_nonneg _ _ _) (inv_nonneg.mpr (norm_nonneg _))
    · simp only [smul_eq_mul, Complex.ofReal_zero, zero_add, norm_mul, Complex.norm_I, one_mul,
        Complex.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 10)]
      exact mul_ne_zero (gaussianPDFReal_pos 0 _ 0 hv_ne).ne' (by norm_num)
  have hlog : 1 + Real.log (1 / 10 : ℝ) < 0 := by
    have he : Real.exp 1 < 10 := by linarith [Real.exp_one_lt_d9]
    have h1 : Real.log (Real.exp 1) < Real.log 10 := Real.log_lt_log (Real.exp_pos 1) he
    rw [Real.log_exp] at h1
    rw [one_div, Real.log_inv]
    linarith
  have hrhs : C * (1 : ℝ)⁻¹ * (1 + Real.log (1 / 10 : ℝ)) < 0 := by
    rw [inv_one, mul_one]
    exact mul_neg_of_pos_of_neg hC hlog
  linarith

end UnivariateGaussianResolvent

/-! ### 2. Bivariate Gaussian Resolvent Product Bound -/

section BivariateGaussianResolvent

/-- Canonical `2 × 2` symmetric covariance matrix `[[σ₁², δ], [δ, σ₂²]]`. -/
def bivariateCovMatrix (σ₁ σ₂ δ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then σ₁ ^ 2 else δ)
    else (if j = 0 then δ else σ₂ ^ 2)

/-- Definitional unfolding of `ProbabilityTheory.bivariateCovMatrix`. -/
theorem bivariateCovMatrix_def (σ₁ σ₂ δ : ℝ) :
    bivariateCovMatrix σ₁ σ₂ δ =
      Matrix.of fun i j ↦
        if i = 0 then (if j = 0 then σ₁ ^ 2 else δ)
        else (if j = 0 then δ else σ₂ ^ 2) := rfl

@[simp, grind =] theorem bivariateCovMatrix_00 (σ₁ σ₂ δ : ℝ) :
    bivariateCovMatrix σ₁ σ₂ δ 0 0 = σ₁ ^ 2 := rfl

@[simp, grind =] theorem bivariateCovMatrix_01 (σ₁ σ₂ δ : ℝ) :
    bivariateCovMatrix σ₁ σ₂ δ 0 1 = δ := rfl

@[simp, grind =] theorem bivariateCovMatrix_10 (σ₁ σ₂ δ : ℝ) :
    bivariateCovMatrix σ₁ σ₂ δ 1 0 = δ := rfl

@[simp, grind =] theorem bivariateCovMatrix_11 (σ₁ σ₂ δ : ℝ) :
    bivariateCovMatrix σ₁ σ₂ δ 1 1 = σ₂ ^ 2 := rfl

/-- The determinant of `bivariateCovMatrix σ₁ σ₂ δ` is `σ₁² σ₂² - δ²`. -/
@[simp, grind =] theorem det_bivariateCovMatrix (σ₁ σ₂ δ : ℝ) :
    (bivariateCovMatrix σ₁ σ₂ δ).det = σ₁ ^ 2 * σ₂ ^ 2 - δ ^ 2 := by
  simp [Matrix.det_fin_two, sq]

/-- `bivariateCovMatrix σ₁ σ₂ δ` is positive semidefinite whenever `0 < σ₁` and
`0 ≤ σ₁² σ₂² - δ²`. -/
theorem posSemidef_bivariateCovMatrix {σ₁ σ₂ δ : ℝ} (hσ₁ : 0 < σ₁)
    (hD : 0 ≤ σ₁ ^ 2 * σ₂ ^ 2 - δ ^ 2) :
    (bivariateCovMatrix σ₁ σ₂ δ).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · ext i j; fin_cases i <;> fin_cases j <;> simp
  · simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, star_trivial,
      bivariateCovMatrix_00, bivariateCovMatrix_01, bivariateCovMatrix_10, bivariateCovMatrix_11]
    have hsq : x 0 * (σ₁ ^ 2 * x 0 + δ * x 1) + x 1 * (δ * x 0 + σ₂ ^ 2 * x 1) =
        (σ₁ * x 0 + (δ / σ₁) * x 1) ^ 2 + ((σ₁ ^ 2 * σ₂ ^ 2 - δ ^ 2) / σ₁ ^ 2) * x 1 ^ 2 := by
      field_simp [hσ₁.ne']
      ring
    rw [hsq]
    exact add_nonneg (sq_nonneg _) (mul_nonneg (div_nonneg hD (sq_nonneg _)) (sq_nonneg _))

private lemma variance_linear_bivariate {σ₁ σ₂ δ : ℝ}
    (hS : (bivariateCovMatrix σ₁ σ₂ δ).PosSemidef) (a b : ℝ) :
    Var[fun z : EuclideanSpace ℝ (Fin 2) ↦ a * z 0 + b * z 1;
        multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) (bivariateCovMatrix σ₁ σ₂ δ)] =
      a ^ 2 * σ₁ ^ 2 + 2 * a * b * δ + b ^ 2 * σ₂ ^ 2 := by
  set μ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) (bivariateCovMatrix σ₁ σ₂ δ)
  have hid : MemLp (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) 2 μ :=
    IsGaussian.memLp_id μ 2 (by simp)
  have h0 : MemLp (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) 2 μ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp_memLp' hid
  have h1 : MemLp (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) 2 μ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp_memLp' hid
  have heq : (fun z : EuclideanSpace ℝ (Fin 2) ↦ a * z 0 + b * z 1) =
      (fun z ↦ a * z 0) + (fun z ↦ b * z 1) := rfl
  rw [heq, variance_add (h0.const_mul a) (h1.const_mul b),
    variance_const_mul, variance_const_mul, covariance_const_mul_left, covariance_const_mul_right]
  have hc00 : Var[fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0; μ] = σ₁ ^ 2 := by
    rw [← covariance_self h0.aemeasurable]
    simpa [μ] using covariance_eval_multivariateGaussian hS 0 0
  have hc11 : Var[fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1; μ] = σ₂ ^ 2 := by
    rw [← covariance_self h1.aemeasurable]
    simpa [μ] using covariance_eval_multivariateGaussian hS 1 1
  have hc01 : cov[fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0,
      fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1; μ] = δ := by
    simpa [μ] using covariance_eval_multivariateGaussian hS 0 1
  rw [hc00, hc11, hc01]
  ring

private lemma continuous_bivariate_cholesky (a b c : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦
      WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then a * p.1 else b * p.1 + c * p.2)) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
  fin_cases i
  · have : (fun p : ℝ × ℝ ↦ if (0 : Fin 2) = 0 then a * p.1 else b * p.1 + c * p.2) =
        fun p ↦ a * p.1 := by ext p; simp
    change Continuous (fun p : ℝ × ℝ ↦ if (0 : Fin 2) = 0 then a * p.1 else b * p.1 + c * p.2)
    rw [this]; fun_prop
  · have : (fun p : ℝ × ℝ ↦ if (1 : Fin 2) = 0 then a * p.1 else b * p.1 + c * p.2) =
        fun p ↦ b * p.1 + c * p.2 := by ext p; simp
    change Continuous (fun p : ℝ × ℝ ↦ if (1 : Fin 2) = 0 then a * p.1 else b * p.1 + c * p.2)
    rw [this]; fun_prop

private lemma continuous_inv_norm_prod_add_I_mul {η : ℝ} (hη : 0 < η) :
    Continuous (fun z : EuclideanSpace ℝ (Fin 2) ↦
      (‖(z 0 : ℂ) + Complex.I * (η : ℂ)‖ * ‖(z 1 : ℂ) + Complex.I * (η : ℂ)‖)⁻¹) := by
  refine Continuous.inv₀ (Continuous.mul ?_ ?_) fun z ↦ ?_
  · exact (Complex.continuous_ofReal.comp (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous
      |>.add continuous_const).norm
  · exact (Complex.continuous_ofReal.comp (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous
      |>.add continuous_const).norm
  · rw [norm_ofReal_add_I_mul_eq, norm_ofReal_add_I_mul_eq]
    positivity

private lemma continuous_swap_fin2 :
    Continuous (fun z : EuclideanSpace ℝ (Fin 2) ↦
      WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then z 1 else z 0)) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
  fin_cases i
  · exact (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous
  · exact (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous

private lemma multivariateGaussian_bivariate_eq_map {σ₁ σ₂ δ : ℝ} (hσ₁ : 0 < σ₁)
    (hD : 0 < σ₁ ^ 2 * σ₂ ^ 2 - δ ^ 2) :
    let D := σ₁ ^ 2 * σ₂ ^ 2 - δ ^ 2
    let φ : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) := fun p ↦
      WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then σ₁ * p.1
        else (δ / σ₁) * p.1 + (Real.sqrt D / σ₁) * p.2)
    multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) (bivariateCovMatrix σ₁ σ₂ δ) =
      ((gaussianReal 0 1).prod (gaussianReal 0 1)).map φ := by
  intro D φ
  have hS : (bivariateCovMatrix σ₁ σ₂ δ).PosSemidef := posSemidef_bivariateCovMatrix hσ₁ hD.le
  apply Measure.ext_of_charFunDual
  ext L
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  set t₀ : ℝ := L e0
  set t₁ : ℝ := L e1
  have hL_apply : ∀ z : EuclideanSpace ℝ (Fin 2), L z = t₀ * z 0 + t₁ * z 1 := fun z ↦ by
    have hz : z = z 0 • e0 + z 1 • e1 := by
      ext i; fin_cases i <;> simp [e0, e1]
    conv_lhs => rw [hz]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm (z 0), mul_comm (z 1)]
  have hφ_meas : Measurable φ :=
    (continuous_bivariate_cholesky σ₁ (δ / σ₁) (Real.sqrt D / σ₁)).measurable
  have hrhs : charFunDual (((gaussianReal 0 1).prod (gaussianReal 0 1)).map φ) L =
      Complex.exp (-(((t₀ ^ 2 * σ₁ ^ 2 + 2 * t₀ * t₁ * δ + t₁ ^ 2 * σ₂ ^ 2 : ℝ) : ℂ) / 2)) := by
    rw [charFunDual_apply, integral_map hφ_meas.aemeasurable (by fun_prop)]
    have hfn : (fun p : ℝ × ℝ ↦ Complex.exp ((L (φ p) : ℂ) * Complex.I)) =
        fun p : ℝ × ℝ ↦
          Complex.exp (((t₀ * σ₁ + t₁ * (δ / σ₁) : ℝ) : ℂ) * (p.1 : ℂ) * Complex.I) *
          Complex.exp (((t₁ * (Real.sqrt D / σ₁) : ℝ) : ℂ) * (p.2 : ℂ) * Complex.I) := by
      ext p
      rw [hL_apply, ← Complex.exp_add]
      congr 1
      simp only [φ, ↓reduceIte, Fin.one_eq_zero_iff]
      push_cast
      ring
    rw [hfn, integral_prod_mul (μ := gaussianReal 0 1) (ν := gaussianReal 0 1)
      (fun u : ℝ ↦ Complex.exp (((t₀ * σ₁ + t₁ * (δ / σ₁) : ℝ) : ℂ) * (u : ℂ) * Complex.I))
      (fun v : ℝ ↦ Complex.exp (((t₁ * (Real.sqrt D / σ₁) : ℝ) : ℂ) * (v : ℂ) * Complex.I)),
      ← charFun_apply_real, ← charFun_apply_real, charFun_gaussianReal, charFun_gaussianReal,
      ← Complex.exp_add]
    congr 1
    have hquad : (t₀ * σ₁ + t₁ * (δ / σ₁)) ^ 2 + (t₁ * (Real.sqrt D / σ₁)) ^ 2 =
        t₀ ^ 2 * σ₁ ^ 2 + 2 * t₀ * t₁ * δ + t₁ ^ 2 * σ₂ ^ 2 := by
      have hsq : Real.sqrt D ^ 2 = D := Real.sq_sqrt hD.le
      have hDdef : D = σ₁ ^ 2 * σ₂ ^ 2 - δ ^ 2 := rfl
      field_simp [hσ₁.ne']
      nlinarith [hsq, hDdef]
    have hqC := congrArg Complex.ofReal hquad
    simp only [Complex.ofReal_zero, zero_mul, mul_zero, zero_sub, NNReal.coe_one,
      Complex.ofReal_one, one_mul]
    push_cast at hqC ⊢
    linear_combination -hqC / 2
  have hlhs : charFunDual
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) (bivariateCovMatrix σ₁ σ₂ δ)) L =
      Complex.exp (-(((t₀ ^ 2 * σ₁ ^ 2 + 2 * t₀ * t₁ * δ + t₁ ^ 2 * σ₂ ^ 2 : ℝ) : ℂ) / 2)) := by
    rw [IsGaussian.charFunDual_eq, integral_complex_ofReal]
    have hmean : ∫ x, L x ∂(multivariateGaussian 0 (bivariateCovMatrix σ₁ σ₂ δ)) = 0 := by
      have hcomm := L.integral_comp_comm
        (IsGaussian.integrable_id (μ := multivariateGaussian 0 (bivariateCovMatrix σ₁ σ₂ δ)))
      simpa only [id_eq, integral_id_multivariateGaussian, map_zero] using hcomm
    have hvar : Var[L; multivariateGaussian 0 (bivariateCovMatrix σ₁ σ₂ δ)] =
        t₀ ^ 2 * σ₁ ^ 2 + 2 * t₀ * t₁ * δ + t₁ ^ 2 * σ₂ ^ 2 := by
      have hL_eq : (L : EuclideanSpace ℝ (Fin 2) → ℝ) =
          fun z ↦ t₀ * z 0 + t₁ * z 1 := funext hL_apply
      rw [hL_eq]
      exact variance_linear_bivariate hS t₀ t₁
    rw [hmean, hvar]
    simp [div_eq_mul_inv, mul_comm]
  rw [hlhs, hrhs]

private lemma integral_inv_norm_prod_multivariateGaussian_le_single {σ₁ σ₂ δ η : ℝ}
    (hσ₁ : 0 < σ₁) (hη : 0 < η) (hD : 0 < σ₁ ^ 2 * σ₂ ^ 2 - δ ^ 2) :
    let D := σ₁ ^ 2 * σ₂ ^ 2 - δ ^ 2
    ∫ z : EuclideanSpace ℝ (Fin 2),
        (‖(z 0 : ℂ) + Complex.I * (η : ℂ)‖ * ‖(z 1 : ℂ) + Complex.I * (η : ℂ)‖)⁻¹
        ∂(multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) (bivariateCovMatrix σ₁ σ₂ δ)) ≤
      (4 / Real.sqrt D) *
        ((1 + max 0 (Real.log (σ₁ / η))) * (1 + max 0 (Real.log (Real.sqrt D / (η * σ₁))))) := by
  intro D
  let φ : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) := fun p ↦
    WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then σ₁ * p.1
      else (δ / σ₁) * p.1 + (Real.sqrt D / σ₁) * p.2)
  have hφ_cont : Continuous φ := continuous_bivariate_cholesky σ₁ (δ / σ₁) (Real.sqrt D / σ₁)
  have hcont := continuous_inv_norm_prod_add_I_mul hη
  rw [multivariateGaussian_bivariate_eq_map hσ₁ hD,
    integral_map hφ_cont.measurable.aemeasurable hcont.aestronglyMeasurable]
  set f : ℝ × ℝ → ℝ := fun p ↦
    (‖((σ₁ * p.1 : ℝ) : ℂ) + Complex.I * (η : ℂ)‖ *
      ‖(((δ / σ₁) * p.1 + (Real.sqrt D / σ₁) * p.2 : ℝ) : ℂ) + Complex.I * (η : ℂ)‖)⁻¹
  have hsimp : (fun p : ℝ × ℝ ↦
      (‖((φ p) 0 : ℂ) + Complex.I * (η : ℂ)‖ * ‖((φ p) 1 : ℂ) + Complex.I * (η : ℂ)‖)⁻¹) = f := by
    ext p; simp [φ, f]
  have hint_prod : Integrable f ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
    have hmeas : AEStronglyMeasurable f ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
      rw [← hsimp]
      exact (hcont.comp hφ_cont).aestronglyMeasurable
    refine Integrable.of_bound hmeas (η⁻¹ * η⁻¹) (.of_forall fun p ↦ ?_)
    dsimp only [f]
    rw [Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (mul_nonneg (norm_nonneg _) (norm_nonneg _))), mul_inv]
    exact mul_le_mul (inv_norm_add_I_mul_le_inv_eta hη) (inv_norm_add_I_mul_le_inv_eta hη)
      (inv_nonneg.mpr (norm_nonneg _)) (inv_nonneg.mpr hη.le)
  rw [hsimp, integral_prod f hint_prod]
  set s₂ : ℝ := Real.sqrt D / σ₁
  have hs₂ : 0 < s₂ := div_pos (Real.sqrt_pos.mpr hD) hσ₁
  have hinner : ∀ u : ℝ,
      ∫ v : ℝ, f (u, v) ∂(gaussianReal 0 1) ≤
        ‖((σ₁ * u : ℝ) : ℂ) + Complex.I * (η : ℂ)‖⁻¹ *
          ((2 / s₂) * (1 + max 0 (Real.log (s₂ / η)))) := by
    intro u
    have hfactor : (fun v : ℝ ↦ f (u, v)) =
        fun v : ℝ ↦ ‖((σ₁ * u : ℝ) : ℂ) + Complex.I * (η : ℂ)‖⁻¹ *
          ‖(((δ / σ₁) * u + s₂ * v : ℝ) : ℂ) + Complex.I * (η : ℂ)‖⁻¹ := by
      ext v; dsimp only [f, s₂]; rw [mul_inv]
    rw [hfactor, integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (norm_nonneg _))
    have hlaw : HasLaw (fun v : ℝ ↦ (δ / σ₁) * u + s₂ * v)
        (gaussianReal ((δ / σ₁) * u) (NNReal.mk (s₂ ^ 2) (sq_nonneg s₂))) (gaussianReal 0 1) := by
      refine ⟨by fun_prop, ?_⟩
      have hmap := gaussianReal_map_const_mul (μ := (0 : ℝ)) (v := (1 : ℝ≥0)) s₂
      have hadd := gaussianReal_map_const_add (μ := s₂ * 0)
        (v := NNReal.mk (s₂ ^ 2) (sq_nonneg s₂) * 1) ((δ / σ₁) * u)
      have hcomp : (fun v : ℝ ↦ (δ / σ₁) * u + s₂ * v) =
          (fun w : ℝ ↦ (δ / σ₁) * u + w) ∘ (fun v : ℝ ↦ s₂ * v) := rfl
      rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop), hmap, hadd]
      simp [mul_zero, mul_one]
    exact hlaw.integral_inv_norm_add_I_mul_le hs₂ hη
  have houter_int : Integrable (fun u : ℝ ↦
      ‖((σ₁ * u : ℝ) : ℂ) + Complex.I * (η : ℂ)‖⁻¹ *
        ((2 / s₂) * (1 + max 0 (Real.log (s₂ / η))))) (gaussianReal 0 1) := by
    refine Integrable.mul_const ?_ _
    have hcontu : Continuous (fun u : ℝ ↦ ‖((σ₁ * u : ℝ) : ℂ) + Complex.I * (η : ℂ)‖⁻¹) := by
      refine Continuous.inv₀ (by fun_prop) fun u ↦ ?_
      rw [norm_ofReal_add_I_mul_eq]; positivity
    refine Integrable.of_bound hcontu.aestronglyMeasurable η⁻¹ (.of_forall fun u ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
    exact inv_norm_add_I_mul_le_inv_eta hη
  have hstep1 : ∫ u : ℝ, (∫ v : ℝ, f (u, v) ∂(gaussianReal 0 1)) ∂(gaussianReal 0 1) ≤
      (∫ u : ℝ, ‖((σ₁ * u : ℝ) : ℂ) + Complex.I * (η : ℂ)‖⁻¹ ∂(gaussianReal 0 1)) *
        ((2 / s₂) * (1 + max 0 (Real.log (s₂ / η)))) := by
    rw [← integral_mul_const]
    exact integral_mono hint_prod.integral_prod_left houter_int hinner
  have hlaw1 : HasLaw (fun u : ℝ ↦ σ₁ * u)
      (gaussianReal 0 (NNReal.mk (σ₁ ^ 2) (sq_nonneg σ₁))) (gaussianReal 0 1) := by
    refine ⟨by fun_prop, ?_⟩
    simpa [mul_zero, mul_one] using gaussianReal_map_const_mul (μ := (0 : ℝ)) (v := (1 : ℝ≥0)) σ₁
  have h1 := hlaw1.integral_inv_norm_add_I_mul_le hσ₁ hη
  have hstep2 : (∫ u : ℝ, ‖((σ₁ * u : ℝ) : ℂ) + Complex.I * (η : ℂ)‖⁻¹ ∂(gaussianReal 0 1)) *
      ((2 / s₂) * (1 + max 0 (Real.log (s₂ / η)))) ≤
      ((2 / σ₁) * (1 + max 0 (Real.log (σ₁ / η)))) *
        ((2 / s₂) * (1 + max 0 (Real.log (s₂ / η)))) := by
    refine mul_le_mul_of_nonneg_right h1 ?_
    have : 0 ≤ max 0 (Real.log (s₂ / η)) := le_max_left _ _
    positivity
  have hcoeff : (2 / σ₁) * (2 / s₂) = 4 / Real.sqrt D := by
    dsimp only [s₂]
    field_simp [hσ₁.ne', (Real.sqrt_pos.mpr hD).ne']
    ring
  have hs₂_div : s₂ / η = Real.sqrt D / (η * σ₁) := by
    dsimp only [s₂]
    field_simp [hσ₁.ne', hη.ne']
  calc ∫ u : ℝ, (∫ v : ℝ, f (u, v) ∂(gaussianReal 0 1)) ∂(gaussianReal 0 1)
      ≤ ((2 / σ₁) * (1 + max 0 (Real.log (σ₁ / η)))) *
          ((2 / s₂) * (1 + max 0 (Real.log (s₂ / η)))) := hstep1.trans hstep2
    _ = ((2 / σ₁) * (2 / s₂)) *
          ((1 + max 0 (Real.log (σ₁ / η))) * (1 + max 0 (Real.log (s₂ / η)))) := by ring
    _ = (4 / Real.sqrt D) *
          ((1 + max 0 (Real.log (σ₁ / η))) * (1 + max 0 (Real.log (Real.sqrt D / (η * σ₁))))) := by
        rw [hcoeff, hs₂_div]

private lemma map_swap_multivariateGaussian_bivariate {σ₁ σ₂ δ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (hD : 0 < σ₁ ^ 2 * σ₂ ^ 2 - δ ^ 2) :
    let swap : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun z ↦ WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then z 1 else z 0)
    (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) (bivariateCovMatrix σ₁ σ₂ δ)).map swap =
      multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) (bivariateCovMatrix σ₂ σ₁ δ) := by
  intro swap
  have hS12 : (bivariateCovMatrix σ₁ σ₂ δ).PosSemidef := posSemidef_bivariateCovMatrix hσ₁ hD.le
  have hD' : 0 < σ₂ ^ 2 * σ₁ ^ 2 - δ ^ 2 := by linarith
  have hS21 : (bivariateCovMatrix σ₂ σ₁ δ).PosSemidef := posSemidef_bivariateCovMatrix hσ₂ hD'.le
  have hswap_cont : Continuous swap := continuous_swap_fin2
  apply Measure.ext_of_charFunDual
  ext L
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  set t₀ : ℝ := L e0
  set t₁ : ℝ := L e1
  let swapCLM : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    LinearMap.toContinuousLinearMap
      { toFun := swap
        map_add' := fun x y ↦ by ext i; fin_cases i <;> simp [swap]
        map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp [swap] }
  have hL_comp : charFunDual ((multivariateGaussian 0 (bivariateCovMatrix σ₁ σ₂ δ)).map swap) L =
      charFunDual (multivariateGaussian 0 (bivariateCovMatrix σ₁ σ₂ δ)) (L.comp swapCLM) := by
    rw [charFunDual_apply, charFunDual_apply,
      integral_map hswap_cont.measurable.aemeasurable (by fun_prop)]
    rfl
  rw [hL_comp, IsGaussian.charFunDual_eq, IsGaussian.charFunDual_eq,
    integral_complex_ofReal, integral_complex_ofReal]
  have hmean1 :
      ∫ x, (L.comp swapCLM) x ∂(multivariateGaussian 0 (bivariateCovMatrix σ₁ σ₂ δ)) = 0 := by
    have hcomm := (L.comp swapCLM).integral_comp_comm
      (IsGaussian.integrable_id (μ := multivariateGaussian 0 (bivariateCovMatrix σ₁ σ₂ δ)))
    simpa only [id_eq, integral_id_multivariateGaussian, map_zero] using hcomm
  have hmean2 : ∫ x, L x ∂(multivariateGaussian 0 (bivariateCovMatrix σ₂ σ₁ δ)) = 0 := by
    have hcomm := L.integral_comp_comm
      (IsGaussian.integrable_id (μ := multivariateGaussian 0 (bivariateCovMatrix σ₂ σ₁ δ)))
    simpa only [id_eq, integral_id_multivariateGaussian, map_zero] using hcomm
  have hL_apply : ∀ z : EuclideanSpace ℝ (Fin 2), L z = t₀ * z 0 + t₁ * z 1 := fun z ↦ by
    have hz : z = z 0 • e0 + z 1 • e1 := by ext i; fin_cases i <;> simp [e0, e1]
    conv_lhs => rw [hz]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm (z 0), mul_comm (z 1)]
  have hvar_eq : Var[L.comp swapCLM; multivariateGaussian 0 (bivariateCovMatrix σ₁ σ₂ δ)] =
      Var[L; multivariateGaussian 0 (bivariateCovMatrix σ₂ σ₁ δ)] := by
    have hL1 : ((L.comp swapCLM) : EuclideanSpace ℝ (Fin 2) → ℝ) =
        fun z ↦ t₁ * z 0 + t₀ * z 1 := by
      ext z; change L (swap z) = _; rw [hL_apply]; simp [swap, add_comm]
    have hL2 : (L : EuclideanSpace ℝ (Fin 2) → ℝ) = fun z ↦ t₀ * z 0 + t₁ * z 1 := funext hL_apply
    rw [hL1, hL2, variance_linear_bivariate hS12 t₁ t₀, variance_linear_bivariate hS21 t₀ t₁]
    ring
  rw [hmean1, hmean2, hvar_eq]

/-- **Bivariate Gaussian logarithmic resolvent product bound.**
For `0 < σ₁`, `0 < σ₂`, `η > 0`, and nondegenerate determinant `D = σ₁² σ₂² - δ² > 0`,
`∫ z, (‖z 0 + i η‖ * ‖z 1 + i η‖)⁻¹ ∂N(0, [[σ₁², δ], [δ, σ₂²]])` is bounded by `(4 / √D)` times
`min ((1 + log₊(σ₁ / η))(1 + log₊(√D / (η σ₁))), (1 + log₊(σ₂ / η))(1 + log₊(√D / (η σ₂))))`. -/
theorem integral_inv_norm_prod_multivariateGaussian_le {σ₁ σ₂ δ η : ℝ}
    (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hη : 0 < η) (hD : 0 < σ₁ ^ 2 * σ₂ ^ 2 - δ ^ 2) :
    let D := σ₁ ^ 2 * σ₂ ^ 2 - δ ^ 2
    ∫ z : EuclideanSpace ℝ (Fin 2),
        (‖(z 0 : ℂ) + Complex.I * (η : ℂ)‖ * ‖(z 1 : ℂ) + Complex.I * (η : ℂ)‖)⁻¹
        ∂(multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) (bivariateCovMatrix σ₁ σ₂ δ)) ≤
      (4 / Real.sqrt D) *
        min ((1 + max 0 (Real.log (σ₁ / η))) *
              (1 + max 0 (Real.log (Real.sqrt D / (η * σ₁)))))
            ((1 + max 0 (Real.log (σ₂ / η))) *
              (1 + max 0 (Real.log (Real.sqrt D / (η * σ₂))))) := by
  intro D
  rw [mul_min_of_nonneg _ _ (by positivity)]
  refine le_min (integral_inv_norm_prod_multivariateGaussian_le_single hσ₁ hη hD) ?_
  have hD' : 0 < σ₂ ^ 2 * σ₁ ^ 2 - δ ^ 2 := by linarith
  have hsym_int : ∫ z : EuclideanSpace ℝ (Fin 2),
        (‖(z 0 : ℂ) + Complex.I * (η : ℂ)‖ * ‖(z 1 : ℂ) + Complex.I * (η : ℂ)‖)⁻¹
        ∂(multivariateGaussian 0 (bivariateCovMatrix σ₁ σ₂ δ)) =
      ∫ z : EuclideanSpace ℝ (Fin 2),
        (‖(z 0 : ℂ) + Complex.I * (η : ℂ)‖ * ‖(z 1 : ℂ) + Complex.I * (η : ℂ)‖)⁻¹
        ∂(multivariateGaussian 0 (bivariateCovMatrix σ₂ σ₁ δ)) := by
    rw [← map_swap_multivariateGaussian_bivariate hσ₁ hσ₂ hD,
      integral_map continuous_swap_fin2.measurable.aemeasurable
        (continuous_inv_norm_prod_add_I_mul hη).aestronglyMeasurable]
    congr 1; ext z; simp [mul_comm]
  rw [hsym_int]
  have hD_eq : σ₂ ^ 2 * σ₁ ^ 2 - δ ^ 2 = D := by dsimp only [D]; ring
  simpa only [hD_eq] using integral_inv_norm_prod_multivariateGaussian_le_single hσ₂ hη hD'

/-- **`HasLaw` form of the bivariate Gaussian logarithmic resolvent product bound.** -/
theorem HasLaw.integral_inv_norm_prod_multivariateGaussian_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Z : Ω → EuclideanSpace ℝ (Fin 2)} {σ₁ σ₂ δ η : ℝ}
    (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hη : 0 < η) (hD : 0 < σ₁ ^ 2 * σ₂ ^ 2 - δ ^ 2)
    (hZ : HasLaw Z (multivariateGaussian 0 (bivariateCovMatrix σ₁ σ₂ δ)) P) :
    let D := σ₁ ^ 2 * σ₂ ^ 2 - δ ^ 2
    ∫ ω, (‖(Z ω 0 : ℂ) + Complex.I * (η : ℂ)‖ * ‖(Z ω 1 : ℂ) + Complex.I * (η : ℂ)‖)⁻¹ ∂P ≤
      (4 / Real.sqrt D) *
        min ((1 + max 0 (Real.log (σ₁ / η))) *
              (1 + max 0 (Real.log (Real.sqrt D / (η * σ₁)))))
            ((1 + max 0 (Real.log (σ₂ / η))) *
              (1 + max 0 (Real.log (Real.sqrt D / (η * σ₂))))) := by
  have hmap := integral_map hZ.aemeasurable
    (continuous_inv_norm_prod_add_I_mul hη).aestronglyMeasurable
  rw [hZ.map_eq] at hmap
  rw [← hmap]
  exact ProbabilityTheory.integral_inv_norm_prod_multivariateGaussian_le hσ₁ hσ₂ hη hD

end BivariateGaussianResolvent

end ProbabilityTheory
