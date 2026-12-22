/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Statistics.Nonparametric.Regression

import PaperLib.Statistics.TimeSeries.WeightedLLN
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Asymptotic Kernel Regression Error, Optimal Bandwidth Scaling, and Gaussian Smoothers

Exact minimization of the parametric bias--variance objective
$A \sigma^4 + B \sigma^{-\iota}$ on $(0, \infty)$ via weighted AM--GM, closed-form asymptotic
optimal bandwidth and MSE/RMSE sample-size scaling for second-order kernel regression in
$\iota$ dimensions, an $L^1$--$L^2$ probability RMSE bridge, and positivity, normalization,
and range-preservation properties of metric-space Nadaraya--Watson smoothers with the Gaussian
kernel $K(u) = \exp(-u^2)$. All results are proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `ProbabilityTheory.biasVarianceObjective`: parametric bias--variance tradeoff objective
  $F_{A, B, \iota}(\sigma) = A \sigma^4 + B \sigma^{-\iota}$.
* `ProbabilityTheory.optimalBiasVarianceBandwidth`: global minimizer
  $\sigma_\star(A, B, \iota) = (\iota B / (4 A))^{(\iota + 4)^{-1}}$.
* `ProbabilityTheory.kernelRegressionMSE`: leading-order asymptotic second-order kernel
  regression mean squared error in $\iota$ dimensions.
* `ProbabilityTheory.optimalKernelBandwidth`: asymptotically optimal bandwidth balancing squared
  bias against kernel-regression variance.
* `ProbabilityTheory.gaussianKernelReal`: unnormalized radial Gaussian kernel
  $K(u) = \exp(-u^2)$ on $\mathbb{R}$.

## Main results

* `ProbabilityTheory.biasVarianceObjective_at_opt`,
  `ProbabilityTheory.biasVarianceObjective_ge_at_opt`,
  `ProbabilityTheory.biasVarianceObjective_gt_at_opt_of_ne`,
  `ProbabilityTheory.biasVarianceObjective_eq_at_opt_iff`: exact global minimization and
  uniqueness of the minimizer of $A \sigma^4 + B \sigma^{-\iota}$ on $(0, \infty)$.
* `ProbabilityTheory.optimalKernelBandwidth_scaling`,
  `ProbabilityTheory.kernelRegressionMSE_ge_at_optimalBandwidth`,
  `ProbabilityTheory.kernelRegressionMSE_gt_at_optimalBandwidth_of_ne`,
  `ProbabilityTheory.kernelRegressionMSE_at_optimalBandwidth`,
  `ProbabilityTheory.sqrt_kernelRegressionMSE_at_optimalBandwidth`,
  `ProbabilityTheory.exists_const_kernelRegressionRMSE_le`: optimal bandwidth scaling
  $S^{-1 / (4 + \iota)}$, optimal MSE scaling $S^{-4 / (4 + \iota)}$, and uniform-constant
  optimal RMSE scaling $S^{-2 / (4 + \iota)}$.
* `ProbabilityTheory.integral_abs_sub_le_sqrt_mse`,
  `ProbabilityTheory.abs_integral_sub_le_sqrt_mse`: probability-measure $L^1$--$L^2$ RMSE and
  absolute-bias bounds for square-integrable random variables.
* `ProbabilityTheory.nadarayaWatsonDenom_gaussianKernel_pos`,
  `ProbabilityTheory.nadarayaWatsonWeight_gaussianKernel_pos`,
  `ProbabilityTheory.sum_nadarayaWatsonWeight_gaussianKernel_eq_one`,
  `ProbabilityTheory.nadarayaWatsonEstimator_gaussianKernel_add_const`,
  `ProbabilityTheory.nadarayaWatsonEstimator_gaussianKernel_mem_Icc`: strictly positive
  denominators, weight normalization, shift equivariance, and convex-hull range preservation for
  the Gaussian Nadaraya--Watson estimator.
* `ProbabilityTheory.optimalBiasVarianceBandwidth_witness`,
  `ProbabilityTheory.biasVarianceObjective_witness`,
  `ProbabilityTheory.kernelRegressionMSE_witness`,
  `ProbabilityTheory.nadarayaWatson_gaussianKernel_fin2_witness`: non-vacuity and sharpness
  witnesses.

## References

* E. A. Nadaraya, *On Estimating Regression*, Theory of Probability and Its Applications
  **9** (1964), no. 1, 141–142, `doi:10.1137/1109020`.
* G. S. Watson, *Smooth Regression Analysis*, Sankhyā: The Indian Journal of Statistics, Series A
  **26** (1964), no. 4, 359–372, `zbmath:0137.13002`.
* L. Wasserman, *All of Nonparametric Statistics*, Springer Texts in Statistics, Springer,
  New York, 2006, `doi:10.1007/0-387-30623-4`, ISBN `0-387-25145-6`.
* A. B. Tsybakov, *Introduction to Nonparametric Estimation*, Springer Series in Statistics,
  Springer, New York, 2008, `doi:10.1007/b13794`, ISBN `9780387790510`.
* Ning Qi, Yousuf Baker, Bolun Xu, *Online Convex Optimization for Coordinated Long-Term and
  Short-Term Isolated Microgrid Dispatch*, arXiv:2507.02636 (2025) (source licensed under CC BY
  4.0).

## Tags

nonparametric regression, kernel regression, Nadaraya-Watson estimator, bandwidth selection,
bias-variance tradeoff, Gaussian kernel
-/

public section

open MeasureTheory

namespace ProbabilityTheory

/-! ### Bias--Variance Tradeoff Minimization -/

section BiasVarianceTradeoff

/-- Parametric bias--variance objective $F_{A, B, \iota}(\sigma) = A \sigma^4 + B \sigma^{-\iota}$
for bandwidth $\sigma \in \mathbb{R}$. -/
@[expose]
noncomputable def biasVarianceObjective (A B ι σ : ℝ) : ℝ :=
  A * σ ^ 4 + B * σ ^ (-ι)

/-- Unfolding lemma for `biasVarianceObjective`. -/
theorem biasVarianceObjective_def (A B ι : ℝ) :
    biasVarianceObjective A B ι = fun σ ↦ A * σ ^ 4 + B * σ ^ (-ι) :=
  rfl

/-- Pointwise evaluation of `biasVarianceObjective`. -/
@[simp, grind =]
theorem biasVarianceObjective_apply (A B ι σ : ℝ) :
    biasVarianceObjective A B ι σ = A * σ ^ 4 + B * σ ^ (-ι) :=
  rfl

/-- For positive coefficients $A, B > 0$ and positive bandwidth $\sigma > 0$, the bias--variance
objective is strictly positive. -/
theorem biasVarianceObjective_pos {A B ι σ : ℝ} (hA : 0 < A) (hB : 0 < B) (hσ : 0 < σ) :
    0 < biasVarianceObjective A B ι σ := by
  rw [biasVarianceObjective_apply]
  exact add_pos (mul_pos hA (pow_pos hσ 4)) (mul_pos hB (Real.rpow_pos_of_pos hσ (-ι)))

/-- Optimal bandwidth $\sigma_\star(A, B, \iota) = (\iota B / (4 A))^{(\iota + 4)^{-1}}$ minimizing
$A \sigma^4 + B \sigma^{-\iota}$ on $(0, \infty)$. -/
@[expose]
noncomputable def optimalBiasVarianceBandwidth (A B ι : ℝ) : ℝ :=
  (ι * B / (4 * A)) ^ ((ι + 4)⁻¹)

/-- Unfolding lemma for `optimalBiasVarianceBandwidth`. -/
theorem optimalBiasVarianceBandwidth_def (A B : ℝ) :
    optimalBiasVarianceBandwidth A B = fun ι ↦ (ι * B / (4 * A)) ^ ((ι + 4)⁻¹) :=
  rfl

/-- Pointwise evaluation of `optimalBiasVarianceBandwidth`. -/
@[simp, grind =]
theorem optimalBiasVarianceBandwidth_apply (A B ι : ℝ) :
    optimalBiasVarianceBandwidth A B ι = (ι * B / (4 * A)) ^ ((ι + 4)⁻¹) :=
  rfl

/-- For positive $A, B, \iota > 0$, the optimal bandwidth is strictly positive. -/
theorem optimalBiasVarianceBandwidth_pos {A B ι : ℝ} (hA : 0 < A) (hB : 0 < B) (hι : 0 < ι) :
    0 < optimalBiasVarianceBandwidth A B ι := by
  rw [optimalBiasVarianceBandwidth_apply]
  exact Real.rpow_pos_of_pos (div_pos (mul_pos hι hB) (mul_pos (by norm_num) hA)) _

private lemma biasVarianceObjective_geom_mean_eq {A B ι σ : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hι : 0 < ι) (hσ : 0 < σ) :
    ((ι + 4) / ι * A * σ ^ 4) ^ (ι / (ι + 4)) *
      ((ι + 4) / 4 * B * σ ^ (-ι)) ^ (4 / (ι + 4)) =
      (1 + 4 / ι) * A * (ι * B / (4 * A)) ^ (4 / (ι + 4)) := by
  have hι4 : 0 < ι + 4 := by linarith
  have hι4_ne : ι + 4 ≠ 0 := hι4.ne'
  have hι_ne : ι ≠ 0 := hι.ne'
  have hp_pos : 0 < (ι + 4) / ι * A := mul_pos (div_pos hι4 hι) hA
  have hq_pos : 0 < (ι + 4) / 4 * B := mul_pos (div_pos hι4 (by norm_num)) hB
  -- Step 1: Factor out the powers of `σ` and show they cancel cleanly.
  rw [Real.mul_rpow hp_pos.le (pow_nonneg hσ.le 4),
    Real.mul_rpow hq_pos.le (Real.rpow_nonneg hσ.le (-ι))]
  have hσ_cancel : (σ ^ 4) ^ (ι / (ι + 4)) * (σ ^ (-ι)) ^ (4 / (ι + 4)) = 1 := by
    rw [← Real.rpow_natCast σ 4, ← Real.rpow_mul hσ.le, ← Real.rpow_mul hσ.le, ← Real.rpow_add hσ]
    have hexp : (4 : ℕ) * (ι / (ι + 4)) + -ι * (4 / (ι + 4)) = 0 := by
      push_cast
      field_simp [hι4_ne]
      ring
    rw [hexp, Real.rpow_zero]
  -- Step 2: Combine the remaining `(ι + 4) / ι * A` and `(ι + 4) / 4 * B` factors.
  calc
    ((ι + 4) / ι * A) ^ (ι / (ι + 4)) * (σ ^ 4) ^ (ι / (ι + 4)) *
        (((ι + 4) / 4 * B) ^ (4 / (ι + 4)) * (σ ^ (-ι)) ^ (4 / (ι + 4)))
      = ((ι + 4) / ι * A) ^ (ι / (ι + 4)) * ((ι + 4) / 4 * B) ^ (4 / (ι + 4)) *
          ((σ ^ 4) ^ (ι / (ι + 4)) * (σ ^ (-ι)) ^ (4 / (ι + 4))) := by ring
    _ = ((ι + 4) / ι * A) ^ (1 - 4 / (ι + 4)) * ((ι + 4) / 4 * B) ^ (4 / (ι + 4)) := by
          rw [hσ_cancel, mul_one, show ι / (ι + 4) = 1 - 4 / (ι + 4) by field_simp [hι4_ne]; ring]
    _ = ((ι + 4) / ι * A) * (((ι + 4) / 4 * B) / ((ι + 4) / ι * A)) ^ (4 / (ι + 4)) := by
          rw [Real.rpow_sub hp_pos, Real.rpow_one, Real.div_rpow hq_pos.le hp_pos.le]
          ring
    _ = (1 + 4 / ι) * A * (ι * B / (4 * A)) ^ (4 / (ι + 4)) := by
          rw [show (ι + 4) / ι * A = (1 + 4 / ι) * A by field_simp [hι_ne],
            show ((ι + 4) / 4 * B) / ((1 + 4 / ι) * A) = ι * B / (4 * A) by
              field_simp [hι_ne, hA.ne']]

private lemma biasVarianceObjective_amgm_terms_eq_iff {A B ι σ : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hι : 0 < ι) (hσ : 0 < σ) :
    (ι + 4) / ι * A * σ ^ 4 = (ι + 4) / 4 * B * σ ^ (-ι) ↔
      σ = optimalBiasVarianceBandwidth A B ι := by
  have hι4 : 0 < ι + 4 := by linarith
  have hι4_ne : ι + 4 ≠ 0 := hι4.ne'
  have hR_pos : 0 < ι * B / (4 * A) := div_pos (mul_pos hι hB) (mul_pos (by norm_num) hA)
  rw [optimalBiasVarianceBandwidth_apply]
  have hpow : σ ^ (ι + 4) = ι * B / (4 * A) ↔ σ = (ι * B / (4 * A)) ^ ((ι + 4)⁻¹) :=
    ⟨fun h ↦ by rw [← h, ← Real.rpow_mul hσ.le, mul_inv_cancel₀ hι4_ne, Real.rpow_one],
     fun h ↦ by rw [h, ← Real.rpow_mul hR_pos.le, inv_mul_cancel₀ hι4_ne, Real.rpow_one]⟩
  rw [← hpow]
  have hσ_rpow_ne : σ ^ ι ≠ 0 := (Real.rpow_pos_of_pos hσ ι).ne'
  have hσ_add : σ ^ (ι + 4) = σ ^ ι * σ ^ 4 := by
    rw [Real.rpow_add hσ, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [hσ_add, Real.rpow_neg hσ.le]
  constructor
  · intro h
    have hmul : (ι + 4) * (4 * A * (σ ^ ι * σ ^ 4)) = (ι + 4) * (ι * B) := by
      have hstep := congrArg (fun t ↦ (4 * ι * σ ^ ι) * t) h
      have hlhs : 4 * ι * σ ^ ι * ((ι + 4) / ι * A * σ ^ 4) =
          (ι + 4) * (4 * A * (σ ^ ι * σ ^ 4)) := by
        field_simp [hι.ne']
      have hrhs : 4 * ι * σ ^ ι * ((ι + 4) / 4 * B * (σ ^ ι)⁻¹) = (ι + 4) * (ι * B) := by
        field_simp [hσ_rpow_ne]
      linarith
    have h4A : 4 * A * (σ ^ ι * σ ^ 4) = ι * B := mul_left_cancel₀ hι4_ne hmul
    rw [eq_div_iff (mul_ne_zero (by norm_num) hA.ne')]
    linarith
  · intro h
    have h4A : 4 * A * (σ ^ ι * σ ^ 4) = ι * B := by
      have := (eq_div_iff (mul_ne_zero (by norm_num) hA.ne')).mp h
      linarith
    field_simp [hι.ne', hσ_rpow_ne]
    nlinarith

/-- Closed-form value of `biasVarianceObjective` at `optimalBiasVarianceBandwidth`. -/
theorem biasVarianceObjective_at_opt {A B ι : ℝ} (hA : 0 < A) (hB : 0 < B) (hι : 0 < ι) :
    biasVarianceObjective A B ι (optimalBiasVarianceBandwidth A B ι) =
      (1 + 4 / ι) * A * (ι * B / (4 * A)) ^ (4 / (ι + 4)) := by
  have hι4 : 0 < ι + 4 := by linarith
  have hR_pos : 0 < ι * B / (4 * A) := div_pos (mul_pos hι hB) (mul_pos (by norm_num) hA)
  set R : ℝ := ι * B / (4 * A)
  rw [biasVarianceObjective_apply, optimalBiasVarianceBandwidth_apply]
  have h1 : (R ^ ((ι + 4)⁻¹)) ^ 4 = R ^ (4 / (ι + 4)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hR_pos.le]
    congr 1
    push_cast
    ring
  have h2 : (R ^ ((ι + 4)⁻¹)) ^ (-ι) = R ^ (-(ι / (ι + 4))) := by
    rw [← Real.rpow_mul hR_pos.le]
    congr 1
    ring
  have hB_eq : B = (4 / ι) * A * R := by
    dsimp only [R]
    field_simp [hι.ne', hA.ne']
  have h3 : B * (R ^ ((ι + 4)⁻¹)) ^ (-ι) = (4 / ι) * A * R ^ (4 / (ι + 4)) := by
    rw [h2, hB_eq, mul_assoc]
    congr 2
    conv_lhs => arg 1; rw [← Real.rpow_one R]
    rw [← Real.rpow_add hR_pos]
    congr 1
    field_simp [hι4.ne']
    ring
  rw [h1, h3]
  ring

private lemma biasVarianceObjective_weighted_sum_eq {A B ι σ : ℝ}
    (hι : 0 < ι) :
    (ι / (ι + 4)) * ((ι + 4) / ι * A * σ ^ 4) +
        (4 / (ι + 4)) * ((ι + 4) / 4 * B * σ ^ (-ι)) =
      biasVarianceObjective A B ι σ := by
  have hι4_ne : ι + 4 ≠ 0 := (by linarith : 0 < ι + 4).ne'
  rw [biasVarianceObjective_apply]
  field_simp [hι4_ne, hι.ne']

/-- Global optimality of `optimalBiasVarianceBandwidth` for `biasVarianceObjective` on
$(0, \infty)$, proved via weighted AM--GM. -/
theorem biasVarianceObjective_ge_at_opt {A B ι σ : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hι : 0 < ι) (hσ : 0 < σ) :
    biasVarianceObjective A B ι (optimalBiasVarianceBandwidth A B ι) ≤
      biasVarianceObjective A B ι σ := by
  have hι4 : 0 < ι + 4 := by linarith
  have hw₁ : 0 ≤ ι / (ι + 4) := (div_pos hι hι4).le
  have hw₂ : 0 ≤ 4 / (ι + 4) := (div_pos (by norm_num) hι4).le
  have hw : ι / (ι + 4) + 4 / (ι + 4) = 1 := by field_simp [hι4.ne']
  have hp₁ : 0 ≤ (ι + 4) / ι * A * σ ^ 4 :=
    mul_nonneg (mul_nonneg (div_pos hι4 hι).le hA.le) (pow_nonneg hσ.le 4)
  have hp₂ : 0 ≤ (ι + 4) / 4 * B * σ ^ (-ι) :=
    mul_nonneg (mul_nonneg (div_pos hι4 (by norm_num)).le hB.le) (Real.rpow_nonneg hσ.le (-ι))
  have hamgm := Real.geom_mean_le_arith_mean2_weighted hw₁ hw₂ hp₁ hp₂ hw
  rw [biasVarianceObjective_geom_mean_eq hA hB hι hσ, ← biasVarianceObjective_at_opt hA hB hι]
    at hamgm
  exact hamgm.trans_eq (biasVarianceObjective_weighted_sum_eq hι)

/-- Strict suboptimality of `biasVarianceObjective` away from `optimalBiasVarianceBandwidth`,
establishing uniqueness of the global minimizer on $(0, \infty)$. -/
theorem biasVarianceObjective_gt_at_opt_of_ne {A B ι σ : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hι : 0 < ι) (hσ : 0 < σ)
    (hne : σ ≠ optimalBiasVarianceBandwidth A B ι) :
    biasVarianceObjective A B ι (optimalBiasVarianceBandwidth A B ι) <
      biasVarianceObjective A B ι σ := by
  have hι4 : 0 < ι + 4 := by linarith
  have hw₁ : 0 < ι / (ι + 4) := div_pos hι hι4
  have hw₂ : 0 < 4 / (ι + 4) := div_pos (by norm_num) hι4
  have hw : ι / (ι + 4) + 4 / (ι + 4) = 1 := by field_simp [hι4.ne']
  have hp₁ : 0 ≤ (ι + 4) / ι * A * σ ^ 4 :=
    mul_nonneg (mul_nonneg (div_pos hι4 hι).le hA.le) (pow_nonneg hσ.le 4)
  have hp₂ : 0 ≤ (ι + 4) / 4 * B * σ ^ (-ι) :=
    mul_nonneg (mul_nonneg (div_pos hι4 (by norm_num)).le hB.le) (Real.rpow_nonneg hσ.le (-ι))
  have hterms_ne : (ι + 4) / ι * A * σ ^ 4 ≠ (ι + 4) / 4 * B * σ ^ (-ι) :=
    mt (biasVarianceObjective_amgm_terms_eq_iff hA hB hι hσ).mp hne
  have hamgm :=
    (Real.geom_mean_lt_arith_mean2_weighted_iff_of_pos hw₁ hw₂ hp₁ hp₂ hw).mpr hterms_ne
  rw [biasVarianceObjective_geom_mean_eq hA hB hι hσ, ← biasVarianceObjective_at_opt hA hB hι]
    at hamgm
  exact hamgm.trans_eq (biasVarianceObjective_weighted_sum_eq hι)

/-- On $(0, \infty)$, `biasVarianceObjective` attains its minimum at $\sigma$ if and only if
$\sigma = \sigma_\star(A, B, \iota)$. -/
theorem biasVarianceObjective_eq_at_opt_iff {A B ι σ : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hι : 0 < ι) (hσ : 0 < σ) :
    biasVarianceObjective A B ι σ =
        biasVarianceObjective A B ι (optimalBiasVarianceBandwidth A B ι) ↔
      σ = optimalBiasVarianceBandwidth A B ι := by
  constructor
  · intro heq
    by_contra hne
    exact (biasVarianceObjective_gt_at_opt_of_ne hA hB hι hσ hne).ne' heq
  · intro heq
    rw [heq]

end BiasVarianceTradeoff

/-! ### Asymptotic Kernel Regression MSE, Optimal Bandwidth, and RMSE Scaling -/

section AsymptoticKernelMSE

/-- Leading-order asymptotic mean squared error of second-order kernel regression in $\iota$
dimensions with kernel second moment $\mu_2$, curvature constant $\Lambda$, noise variance
$\nu_{\mathrm{sq}}$, kernel roughness $R_K$, design density $\pi_0$, sample size $S$, and
bandwidth $\sigma$:
$$\mathrm{MSE}(\sigma) = \frac{\sigma^4}{4} \mu_2^2 \Lambda^2 +
  \frac{\nu_{\mathrm{sq}} R_K}{S \sigma^\iota \pi_0}.$$ -/
@[expose]
noncomputable def kernelRegressionMSE (μ₂ Λ νsq RK π₀ S ι σ : ℝ) : ℝ :=
  (σ ^ 4 / 4) * μ₂ ^ 2 * Λ ^ 2 + νsq * RK / (S * σ ^ ι * π₀)

/-- Unfolding lemma for `kernelRegressionMSE`. -/
theorem kernelRegressionMSE_def (μ₂ Λ νsq RK π₀ S ι : ℝ) :
    kernelRegressionMSE μ₂ Λ νsq RK π₀ S ι =
      fun σ ↦ (σ ^ 4 / 4) * μ₂ ^ 2 * Λ ^ 2 + νsq * RK / (S * σ ^ ι * π₀) :=
  rfl

/-- Pointwise evaluation of `kernelRegressionMSE`. -/
@[simp, grind =]
theorem kernelRegressionMSE_apply (μ₂ Λ νsq RK π₀ S ι σ : ℝ) :
    kernelRegressionMSE μ₂ Λ νsq RK π₀ S ι σ =
      (σ ^ 4 / 4) * μ₂ ^ 2 * Λ ^ 2 + νsq * RK / (S * σ ^ ι * π₀) :=
  rfl

/-- For $\sigma \ge 0$, `kernelRegressionMSE` coincides with `biasVarianceObjective` at
$A = \mu_2^2 \Lambda^2 / 4$ and $B = \nu_{\mathrm{sq}} R_K / (S \pi_0)$. -/
theorem kernelRegressionMSE_eq_biasVarianceObjective
    (μ₂ Λ νsq RK π₀ S ι : ℝ) {σ : ℝ} (hσ : 0 ≤ σ) :
    kernelRegressionMSE μ₂ Λ νsq RK π₀ S ι σ =
      biasVarianceObjective ((μ₂ ^ 2 * Λ ^ 2) / 4) (νsq * RK / (S * π₀)) ι σ := by
  rw [kernelRegressionMSE_apply, biasVarianceObjective_apply, Real.rpow_neg hσ]
  ring

/-- Asymptotically optimal kernel regression bandwidth
$\sigma_\star = (\iota \nu_{\mathrm{sq}} R_K / (S \Lambda^2 \mu_2^2 \pi_0))^{(\iota + 4)^{-1}}$.
-/
@[expose]
noncomputable def optimalKernelBandwidth (μ₂ Λ νsq RK π₀ S ι : ℝ) : ℝ :=
  (ι * νsq * RK / (S * Λ ^ 2 * μ₂ ^ 2 * π₀)) ^ ((ι + 4)⁻¹)

/-- Unfolding lemma for `optimalKernelBandwidth`. -/
theorem optimalKernelBandwidth_def (μ₂ Λ νsq RK π₀ S : ℝ) :
    optimalKernelBandwidth μ₂ Λ νsq RK π₀ S =
      fun ι ↦ (ι * νsq * RK / (S * Λ ^ 2 * μ₂ ^ 2 * π₀)) ^ ((ι + 4)⁻¹) :=
  rfl

/-- Pointwise evaluation of `optimalKernelBandwidth`. -/
@[simp, grind =]
theorem optimalKernelBandwidth_apply (μ₂ Λ νsq RK π₀ S ι : ℝ) :
    optimalKernelBandwidth μ₂ Λ νsq RK π₀ S ι =
      (ι * νsq * RK / (S * Λ ^ 2 * μ₂ ^ 2 * π₀)) ^ ((ι + 4)⁻¹) :=
  rfl

/-- Identification of `optimalKernelBandwidth` with `optimalBiasVarianceBandwidth`. -/
theorem optimalKernelBandwidth_eq_optimalBiasVariance (μ₂ Λ νsq RK π₀ S ι : ℝ) :
    optimalKernelBandwidth μ₂ Λ νsq RK π₀ S ι =
      optimalBiasVarianceBandwidth ((μ₂ ^ 2 * Λ ^ 2) / 4) (νsq * RK / (S * π₀)) ι := by
  rw [optimalKernelBandwidth_apply, optimalBiasVarianceBandwidth_apply]
  congr 1
  ring

private lemma kernel_coeffA_pos {μ₂ Λ : ℝ} (hμ₂ : μ₂ ≠ 0) (hΛ : Λ ≠ 0) :
    0 < (μ₂ ^ 2 * Λ ^ 2) / 4 :=
  div_pos (mul_pos (sq_pos_of_ne_zero hμ₂) (sq_pos_of_ne_zero hΛ)) (by norm_num)

private lemma kernel_coeffB_pos {νsq RK π₀ S : ℝ}
    (hν : 0 < νsq) (hRK : 0 < RK) (hπ : 0 < π₀) (hS : 0 < S) :
    0 < νsq * RK / (S * π₀) :=
  div_pos (mul_pos hν hRK) (mul_pos hS hπ)

/-- Under positive kernel-regression parameters, `optimalKernelBandwidth` is strictly positive. -/
theorem optimalKernelBandwidth_pos {μ₂ Λ νsq RK π₀ S ι : ℝ}
    (hμ₂ : μ₂ ≠ 0) (hΛ : Λ ≠ 0) (hν : 0 < νsq) (hRK : 0 < RK) (hπ : 0 < π₀)
    (hS : 0 < S) (hι : 0 < ι) :
    0 < optimalKernelBandwidth μ₂ Λ νsq RK π₀ S ι := by
  rw [optimalKernelBandwidth_eq_optimalBiasVariance]
  exact optimalBiasVarianceBandwidth_pos
    (kernel_coeffA_pos hμ₂ hΛ) (kernel_coeffB_pos hν hRK hπ hS) hι

/-- Exact sample-size scaling of the optimal bandwidth:
$\sigma_\star(S) = C_\sigma S^{-1 / (4 + \iota)}$. -/
theorem optimalKernelBandwidth_scaling {μ₂ Λ νsq RK π₀ S ι : ℝ}
    (hμ₂ : μ₂ ≠ 0) (hΛ : Λ ≠ 0) (hν : 0 < νsq) (hRK : 0 < RK) (hπ : 0 < π₀)
    (hS : 0 < S) (hι : 0 < ι) :
    optimalKernelBandwidth μ₂ Λ νsq RK π₀ S ι =
      (ι * νsq * RK / (Λ ^ 2 * μ₂ ^ 2 * π₀)) ^ ((ι + 4)⁻¹) * S ^ (-(1 / (4 + ι))) := by
  have hbase : 0 ≤ ι * νsq * RK / (Λ ^ 2 * μ₂ ^ 2 * π₀) :=
    (div_pos (mul_pos (mul_pos hι hν) hRK)
      (mul_pos (mul_pos (sq_pos_of_ne_zero hΛ) (sq_pos_of_ne_zero hμ₂)) hπ)).le
  rw [optimalKernelBandwidth_apply,
    show ι * νsq * RK / (S * Λ ^ 2 * μ₂ ^ 2 * π₀) =
      (ι * νsq * RK / (Λ ^ 2 * μ₂ ^ 2 * π₀)) * S⁻¹ by ring,
    Real.mul_rpow hbase (inv_nonneg.mpr hS.le), Real.inv_rpow hS.le, ← Real.rpow_neg hS.le]
  congr 2
  ring

/-- Global optimality of `optimalKernelBandwidth` for `kernelRegressionMSE` on $(0, \infty)$. -/
theorem kernelRegressionMSE_ge_at_optimalBandwidth {μ₂ Λ νsq RK π₀ S ι σ : ℝ}
    (hμ₂ : μ₂ ≠ 0) (hΛ : Λ ≠ 0) (hν : 0 < νsq) (hRK : 0 < RK) (hπ : 0 < π₀)
    (hS : 0 < S) (hι : 0 < ι) (hσ : 0 < σ) :
    kernelRegressionMSE μ₂ Λ νsq RK π₀ S ι (optimalKernelBandwidth μ₂ Λ νsq RK π₀ S ι) ≤
      kernelRegressionMSE μ₂ Λ νsq RK π₀ S ι σ := by
  have hopt_pos := optimalKernelBandwidth_pos hμ₂ hΛ hν hRK hπ hS hι
  rw [kernelRegressionMSE_eq_biasVarianceObjective μ₂ Λ νsq RK π₀ S ι hopt_pos.le,
    kernelRegressionMSE_eq_biasVarianceObjective μ₂ Λ νsq RK π₀ S ι hσ.le,
    optimalKernelBandwidth_eq_optimalBiasVariance]
  exact biasVarianceObjective_ge_at_opt
    (kernel_coeffA_pos hμ₂ hΛ) (kernel_coeffB_pos hν hRK hπ hS) hι hσ

/-- Strict suboptimality of `kernelRegressionMSE` for any positive bandwidth distinct from
`optimalKernelBandwidth`. -/
theorem kernelRegressionMSE_gt_at_optimalBandwidth_of_ne {μ₂ Λ νsq RK π₀ S ι σ : ℝ}
    (hμ₂ : μ₂ ≠ 0) (hΛ : Λ ≠ 0) (hν : 0 < νsq) (hRK : 0 < RK) (hπ : 0 < π₀)
    (hS : 0 < S) (hι : 0 < ι) (hσ : 0 < σ)
    (hne : σ ≠ optimalKernelBandwidth μ₂ Λ νsq RK π₀ S ι) :
    kernelRegressionMSE μ₂ Λ νsq RK π₀ S ι (optimalKernelBandwidth μ₂ Λ νsq RK π₀ S ι) <
      kernelRegressionMSE μ₂ Λ νsq RK π₀ S ι σ := by
  have hopt_pos := optimalKernelBandwidth_pos hμ₂ hΛ hν hRK hπ hS hι
  rw [kernelRegressionMSE_eq_biasVarianceObjective μ₂ Λ νsq RK π₀ S ι hopt_pos.le,
    kernelRegressionMSE_eq_biasVarianceObjective μ₂ Λ νsq RK π₀ S ι hσ.le,
    optimalKernelBandwidth_eq_optimalBiasVariance]
  exact biasVarianceObjective_gt_at_opt_of_ne
    (kernel_coeffA_pos hμ₂ hΛ) (kernel_coeffB_pos hν hRK hπ hS) hι hσ
    (by rwa [← optimalKernelBandwidth_eq_optimalBiasVariance])

private lemma kernelRegressionMSE_const_pos {μ₂ Λ νsq RK π₀ ι : ℝ}
    (hμ₂ : μ₂ ≠ 0) (hΛ : Λ ≠ 0) (hν : 0 < νsq) (hRK : 0 < RK) (hπ : 0 < π₀) (hι : 0 < ι) :
    0 < ((ι + 4) / (4 * ι)) * μ₂ ^ 2 * Λ ^ 2 *
      (ι * νsq * RK / (Λ ^ 2 * μ₂ ^ 2 * π₀)) ^ (4 / (4 + ι)) := by
  have hι4 : 0 < ι + 4 := by linarith
  have hbase : 0 < ι * νsq * RK / (Λ ^ 2 * μ₂ ^ 2 * π₀) :=
    div_pos (mul_pos (mul_pos hι hν) hRK)
      (mul_pos (mul_pos (sq_pos_of_ne_zero hΛ) (sq_pos_of_ne_zero hμ₂)) hπ)
  exact mul_pos (mul_pos (mul_pos (div_pos hι4 (mul_pos (by norm_num) hι))
    (sq_pos_of_ne_zero hμ₂)) (sq_pos_of_ne_zero hΛ)) (Real.rpow_pos_of_pos hbase _)

/-- Exact closed form of `kernelRegressionMSE` at `optimalKernelBandwidth`, factoring out the
sample-size scaling $S^{-4 / (4 + \iota)}$. -/
theorem kernelRegressionMSE_at_optimalBandwidth {μ₂ Λ νsq RK π₀ S ι : ℝ}
    (hμ₂ : μ₂ ≠ 0) (hΛ : Λ ≠ 0) (hν : 0 < νsq) (hRK : 0 < RK) (hπ : 0 < π₀)
    (hS : 0 < S) (hι : 0 < ι) :
    kernelRegressionMSE μ₂ Λ νsq RK π₀ S ι (optimalKernelBandwidth μ₂ Λ νsq RK π₀ S ι) =
      ((ι + 4) / (4 * ι)) * μ₂ ^ 2 * Λ ^ 2 *
        (ι * νsq * RK / (Λ ^ 2 * μ₂ ^ 2 * π₀)) ^ (4 / (4 + ι)) * S ^ (-(4 / (4 + ι))) := by
  have hopt_pos := optimalKernelBandwidth_pos hμ₂ hΛ hν hRK hπ hS hι
  have hA := kernel_coeffA_pos hμ₂ hΛ
  have hB := kernel_coeffB_pos hν hRK hπ hS
  have hbase : 0 ≤ ι * νsq * RK / (Λ ^ 2 * μ₂ ^ 2 * π₀) :=
    (div_pos (mul_pos (mul_pos hι hν) hRK)
      (mul_pos (mul_pos (sq_pos_of_ne_zero hΛ) (sq_pos_of_ne_zero hμ₂)) hπ)).le
  rw [kernelRegressionMSE_eq_biasVarianceObjective μ₂ Λ νsq RK π₀ S ι hopt_pos.le,
    optimalKernelBandwidth_eq_optimalBiasVariance, biasVarianceObjective_at_opt hA hB hι]
  have harg : ι * (νsq * RK / (S * π₀)) / (4 * (μ₂ ^ 2 * Λ ^ 2 / 4)) =
      (ι * νsq * RK / (Λ ^ 2 * μ₂ ^ 2 * π₀)) * S⁻¹ := by
    ring
  have hpref : (1 + 4 / ι) * (μ₂ ^ 2 * Λ ^ 2 / 4) = ((ι + 4) / (4 * ι)) * μ₂ ^ 2 * Λ ^ 2 := by
    field_simp [hι.ne']
  have hexp : 4 / (ι + 4) = 4 / (4 + ι) := by ring
  rw [harg, hpref, hexp, Real.mul_rpow hbase (inv_nonneg.mpr hS.le), Real.inv_rpow hS.le,
    ← Real.rpow_neg hS.le]
  ring

/-- Exact closed-form RMSE scaling at `optimalKernelBandwidth`:
$\sqrt{\mathrm{MSE}(\sigma_\star)} = \sqrt{C_{\mathrm{MSE}}} \, S^{-2 / (4 + \iota)}$. -/
theorem sqrt_kernelRegressionMSE_at_optimalBandwidth {μ₂ Λ νsq RK π₀ S ι : ℝ}
    (hμ₂ : μ₂ ≠ 0) (hΛ : Λ ≠ 0) (hν : 0 < νsq) (hRK : 0 < RK) (hπ : 0 < π₀)
    (hS : 0 < S) (hι : 0 < ι) :
    Real.sqrt (kernelRegressionMSE μ₂ Λ νsq RK π₀ S ι
        (optimalKernelBandwidth μ₂ Λ νsq RK π₀ S ι)) =
      Real.sqrt (((ι + 4) / (4 * ι)) * μ₂ ^ 2 * Λ ^ 2 *
          (ι * νsq * RK / (Λ ^ 2 * μ₂ ^ 2 * π₀)) ^ (4 / (4 + ι))) *
        S ^ (-(2 / (4 + ι))) := by
  have hC_pos := kernelRegressionMSE_const_pos hμ₂ hΛ hν hRK hπ hι
  rw [kernelRegressionMSE_at_optimalBandwidth hμ₂ hΛ hν hRK hπ hS hι,
    Real.sqrt_mul hC_pos.le]
  congr 1
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hS.le]
  congr 1
  ring

/-- Uniform-constant RMSE scaling: there exists $C > 0$, independent of the sample size $S$,
such that $\sqrt{\mathrm{MSE}(\sigma_\star(S))} = C S^{-2 / (4 + \iota)}$ for every $S > 0$. -/
theorem exists_const_kernelRegressionRMSE_le {μ₂ Λ νsq RK π₀ ι : ℝ}
    (hμ₂ : μ₂ ≠ 0) (hΛ : Λ ≠ 0) (hν : 0 < νsq) (hRK : 0 < RK) (hπ : 0 < π₀) (hι : 0 < ι) :
    ∃ C > 0, ∀ S > 0,
      Real.sqrt (kernelRegressionMSE μ₂ Λ νsq RK π₀ S ι
          (optimalKernelBandwidth μ₂ Λ νsq RK π₀ S ι)) =
        C * S ^ (-(2 / (4 + ι))) := by
  have hC_pos := kernelRegressionMSE_const_pos hμ₂ hΛ hν hRK hπ hι
  refine ⟨Real.sqrt (((ι + 4) / (4 * ι)) * μ₂ ^ 2 * Λ ^ 2 *
      (ι * νsq * RK / (Λ ^ 2 * μ₂ ^ 2 * π₀)) ^ (4 / (4 + ι))), Real.sqrt_pos.mpr hC_pos, ?_⟩
  intro S hS
  exact sqrt_kernelRegressionMSE_at_optimalBandwidth hμ₂ hΛ hν hRK hπ hS hι

end AsymptoticKernelMSE

/-! ### Probability $L^1$--$L^2$ RMSE Bridge -/

section ProbabilityL1L2Bridge

/-- Mean absolute error about a target value $c$ is bounded above by the corresponding root mean
squared error. -/
theorem integral_abs_sub_le_sqrt_mse {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : MemLp f 2 μ) (c : ℝ) :
    ∫ ω, |f ω - c| ∂μ ≤ Real.sqrt (∫ ω, (f ω - c) ^ 2 ∂μ) := by
  have hmem : MemLp (fun ω ↦ f ω - c) 2 μ := hf.sub (memLp_const c)
  simpa only [pow_one, mul_one, Real.norm_eq_abs, sq_abs] using
    (hmem.integrable_norm_pow two_ne_zero).integral_norm_pow_le_sqrt_integral_norm_pow_two_mul
      (k := 1) (by simp)

/-- Absolute bias $|\mathbb{E}[f - c]|$ is bounded above by the mean absolute error and hence by
the root mean squared error $\sqrt{\mathbb{E}[(f - c)^2]}$. -/
theorem abs_integral_sub_le_sqrt_mse {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : MemLp f 2 μ) (c : ℝ) :
    |∫ ω, (f ω - c) ∂μ| ≤ Real.sqrt (∫ ω, (f ω - c) ^ 2 ∂μ) :=
  (MeasureTheory.abs_integral_le_integral_abs (f := fun ω ↦ f ω - c)).trans
    (integral_abs_sub_le_sqrt_mse hf c)

end ProbabilityL1L2Bridge

/-! ### Gaussian Kernel Nadaraya--Watson Properties -/

section GaussianNadarayaWatson

/-- Unnormalized radial Gaussian kernel $K(u) = \exp(-u^2)$ on $\mathbb{R}$. -/
@[expose]
noncomputable def gaussianKernelReal (u : ℝ) : ℝ :=
  Real.exp (-(u ^ 2))

/-- Unfolding lemma for `gaussianKernelReal`. -/
theorem gaussianKernelReal_def : gaussianKernelReal = fun u ↦ Real.exp (-(u ^ 2)) :=
  rfl

/-- Pointwise evaluation of `gaussianKernelReal`. -/
@[simp, grind =]
theorem gaussianKernelReal_apply (u : ℝ) : gaussianKernelReal u = Real.exp (-(u ^ 2)) :=
  rfl

/-- The Gaussian kernel is strictly positive everywhere. -/
theorem gaussianKernelReal_pos (u : ℝ) : 0 < gaussianKernelReal u :=
  Real.exp_pos _

/-- The Gaussian kernel is nonnegative everywhere. -/
theorem gaussianKernelReal_nonneg (u : ℝ) : 0 ≤ gaussianKernelReal u :=
  (gaussianKernelReal_pos u).le

/-- The Gaussian kernel takes values at most $1$. -/
theorem gaussianKernelReal_le_one (u : ℝ) : gaussianKernelReal u ≤ 1 := by
  rw [gaussianKernelReal_apply, Real.exp_le_one_iff]
  linarith [sq_nonneg u]

/-- At the origin, `gaussianKernelReal 0 = 1`. -/
theorem gaussianKernelReal_zero : gaussianKernelReal 0 = 1 := by
  simp [gaussianKernelReal_apply]

/-- The Gaussian kernel is an even function. -/
theorem gaussianKernelReal_neg (u : ℝ) : gaussianKernelReal (-u) = gaussianKernelReal u := by
  simp [gaussianKernelReal_apply]

/-- On any nonempty finite design, the Gaussian Nadaraya--Watson denominator is strictly positive
for every bandwidth $h \in \mathbb{R}$ and query point $z$. -/
theorem nadarayaWatsonDenom_gaussianKernel_pos {α κ : Type*} [PseudoMetricSpace α]
    [Fintype κ] [Nonempty κ] (h : ℝ) (x : κ → α) (z : α) :
    0 < nadarayaWatsonDenom gaussianKernelReal h x z := by
  rw [nadarayaWatsonDenom_apply]
  exact Finset.sum_pos (fun i _ ↦ gaussianKernelReal_pos _) Finset.univ_nonempty

/-- On any nonempty finite design, every Gaussian Nadaraya--Watson weight is strictly positive. -/
theorem nadarayaWatsonWeight_gaussianKernel_pos {α κ : Type*} [PseudoMetricSpace α]
    [Fintype κ] [Nonempty κ] (h : ℝ) (x : κ → α) (z : α) (i : κ) :
    0 < nadarayaWatsonWeight gaussianKernelReal h x z i := by
  have hpos := nadarayaWatsonDenom_gaussianKernel_pos h x z
  rw [nadarayaWatsonWeight_of_ne_zero hpos.ne']
  exact div_pos (gaussianKernelReal_pos _) hpos

/-- On any nonempty finite design, the Gaussian Nadaraya--Watson weights sum to $1$. -/
theorem sum_nadarayaWatsonWeight_gaussianKernel_eq_one {α κ : Type*} [PseudoMetricSpace α]
    [Fintype κ] [Nonempty κ] (h : ℝ) (x : κ → α) (z : α) :
    ∑ i, nadarayaWatsonWeight gaussianKernelReal h x z i = 1 :=
  sum_nadarayaWatsonWeight_eq_one (nadarayaWatsonDenom_gaussianKernel_pos h x z).ne'

/-- Constant-shift equivariance of the Gaussian Nadaraya--Watson estimator on any nonempty
finite design. -/
theorem nadarayaWatsonEstimator_gaussianKernel_add_const {α κ : Type*} [PseudoMetricSpace α]
    [Fintype κ] [Nonempty κ] (h : ℝ) (x : κ → α) (y : κ → ℝ) (z : α) (c : ℝ) :
    nadarayaWatsonEstimator gaussianKernelReal h x (fun i ↦ y i + c) z =
      nadarayaWatsonEstimator gaussianKernelReal h x y z + c :=
  nadarayaWatsonEstimator_add_const (nadarayaWatsonDenom_gaussianKernel_pos h x z).ne' y c

/-- Range preservation: if every response $y_i$ lies in $[a, b]$, then the Gaussian
Nadaraya--Watson estimator also lies in $[a, b]$. -/
theorem nadarayaWatsonEstimator_gaussianKernel_mem_Icc {α κ : Type*} [PseudoMetricSpace α]
    [Fintype κ] [Nonempty κ] {a b : ℝ} (h : ℝ) (x : κ → α) {y : κ → ℝ} (z : α)
    (hy : ∀ i, y i ∈ Set.Icc a b) :
    nadarayaWatsonEstimator gaussianKernelReal h x y z ∈ Set.Icc a b := by
  have hne := (nadarayaWatsonDenom_gaussianKernel_pos h x z).ne'
  exact ⟨le_nadarayaWatsonEstimator hne gaussianKernelReal_nonneg fun i ↦ (hy i).1,
    nadarayaWatsonEstimator_le hne gaussianKernelReal_nonneg fun i ↦ (hy i).2⟩

end GaussianNadarayaWatson

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Concrete evaluation of `optimalBiasVarianceBandwidth` at $(A, B, \iota) = (1, 256, 4)$,
yielding $\sigma_\star = 2$. -/
theorem optimalBiasVarianceBandwidth_witness :
    optimalBiasVarianceBandwidth 1 256 4 = 2 := by
  rw [optimalBiasVarianceBandwidth_apply,
    show (4 * 256 / (4 * 1) : ℝ) = (2 : ℝ) ^ (8 : ℝ) by norm_num,
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

/-- Sharpness witness for `biasVarianceObjective`: at $(A, B, \iota) = (1, 256, 4)$, the optimal
value is $32$ and the perturbed bandwidth $\sigma = 1$ gives a strictly larger objective. -/
theorem biasVarianceObjective_witness :
    biasVarianceObjective 1 256 4 (optimalBiasVarianceBandwidth 1 256 4) = 32 ∧
      biasVarianceObjective 1 256 4 (optimalBiasVarianceBandwidth 1 256 4) <
        biasVarianceObjective 1 256 4 1 := by
  have hopt : optimalBiasVarianceBandwidth 1 256 4 = 2 := optimalBiasVarianceBandwidth_witness
  refine ⟨?_, biasVarianceObjective_gt_at_opt_of_ne
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [hopt]; norm_num)⟩
  rw [hopt, biasVarianceObjective_apply, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

/-- Concrete non-vacuity and sharpness witness for `optimalKernelBandwidth` and
`kernelRegressionMSE` at $(\mu_2, \Lambda, \nu_{\mathrm{sq}}, R_K, \pi_0, S, \iota) =
(2, 1, 64, 64, 1, 16, 4)$: optimal bandwidth $\sigma_\star = 2$, optimal MSE $32$, optimal RMSE
$4 \sqrt{2}$, and strict suboptimality at $\sigma = 1$. -/
theorem kernelRegressionMSE_witness :
    optimalKernelBandwidth 2 1 64 64 1 16 4 = 2 ∧
      kernelRegressionMSE 2 1 64 64 1 16 4 (optimalKernelBandwidth 2 1 64 64 1 16 4) = 32 ∧
      Real.sqrt (kernelRegressionMSE 2 1 64 64 1 16 4
          (optimalKernelBandwidth 2 1 64 64 1 16 4)) = 4 * Real.sqrt 2 ∧
      kernelRegressionMSE 2 1 64 64 1 16 4 (optimalKernelBandwidth 2 1 64 64 1 16 4) <
        kernelRegressionMSE 2 1 64 64 1 16 4 1 := by
  have hopt : optimalKernelBandwidth 2 1 64 64 1 16 4 = 2 := by
    rw [optimalKernelBandwidth_apply,
      show (4 * 64 * 64 / (16 * 1 ^ 2 * 2 ^ 2 * 1) : ℝ) = (2 : ℝ) ^ (8 : ℝ) by norm_num,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hmse : kernelRegressionMSE 2 1 64 64 1 16 4 (optimalKernelBandwidth 2 1 64 64 1 16 4) =
      32 := by
    rw [hopt, kernelRegressionMSE_apply]
    norm_num [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  refine ⟨hopt, hmse, ?_, ?_⟩
  · rw [hmse, show (32 : ℝ) = 4 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  · exact kernelRegressionMSE_gt_at_optimalBandwidth_of_ne
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by rw [hopt]; norm_num)

/-- Concrete two-point Gaussian Nadaraya--Watson witness on `Fin 2` with design points $0, 1$,
responses $2, 6$, bandwidth $h = 1$, and query $z = 0$. -/
theorem nadarayaWatson_gaussianKernel_fin2_witness :
    let x : Fin 2 → ℝ := ![0, 1]
    let y : Fin 2 → ℝ := ![2, 6]
    0 < nadarayaWatsonDenom gaussianKernelReal 1 x 0 ∧
      ∑ i, nadarayaWatsonWeight gaussianKernelReal 1 x 0 i = 1 ∧
      nadarayaWatsonEstimator gaussianKernelReal 1 x y 0 ∈ Set.Icc 2 6 ∧
      nadarayaWatsonEstimator gaussianKernelReal 1 x y 0 =
        (2 + 6 * Real.exp (-1)) / (1 + Real.exp (-1)) := by
  intro x y
  have hpos : 0 < nadarayaWatsonDenom gaussianKernelReal 1 x 0 :=
    nadarayaWatsonDenom_gaussianKernel_pos 1 x 0
  have hsum : ∑ i, nadarayaWatsonWeight gaussianKernelReal 1 x 0 i = 1 :=
    sum_nadarayaWatsonWeight_gaussianKernel_eq_one 1 x 0
  have hmem : nadarayaWatsonEstimator gaussianKernelReal 1 x y 0 ∈ Set.Icc 2 6 := by
    refine nadarayaWatsonEstimator_gaussianKernel_mem_Icc 1 x 0 fun i ↦ ?_
    fin_cases i <;> simp [y] <;> norm_num
  refine ⟨hpos, hsum, hmem, ?_⟩
  rw [nadarayaWatsonEstimator_of_denom_ne_zero y hpos.ne', nadarayaWatsonDenom_apply,
    Fin.sum_univ_two, Fin.sum_univ_two]
  simp [x, y, gaussianKernelReal_apply]
  ring

end Witnesses

end ProbabilityTheory
