/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Statistics.Nonparametric.HigherMoments
public import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Paired Ensemble Separation and Gaussian Threshold Exceedance

Finite-sample variance decomposition for paired differences, correlation-independent spread
sandwich bounds, parameterized and empirical pairwise separation statistics (paired versus
independent-variance denominators), and Gaussian upper-tail threshold exceedance probabilities on
top of `PaperLib.Statistics.Nonparametric.HigherMoments` and
`TauCeti.Probability.Distributions.Gaussian.Cdf`. All results are proved under standard Lean
axioms.

Totalized real division (`x / 0 = 0`) handles empty index types and constant vectors uniformly; all
correlation-formula identities, covariance-omission monotonicity theorems, and Gaussian
standardization equivalences carry explicit positivity or non-degeneracy guards.

## Main definitions

- `ProbabilityTheory.paramSeparation`: parameterized pairwise separation
  `(μ₁ - μ₂) / √(σ₁ ^ 2 + σ₂ ^ 2 - 2 * ρ * σ₁ * σ₂)`.
- `ProbabilityTheory.pairedSeparation`, `ProbabilityTheory.indepSeparation`: empirical paired and
  independent-variance separation statistics for paired real samples on a finite index type.
- `ProbabilityTheory.gaussianExceedanceProb`: upper-tail exceedance probability `ℙ(X > τ)` for
  `X ~ 𝒩(μ, σ²)`.

## Main results

- `ProbabilityTheory.sampleVariance_sub_eq`,
  `ProbabilityTheory.sampleVariance_sub_eq_correlation`: exact variance decomposition for paired
  differences in terms of sample covariance and empirical Pearson correlation.
- `ProbabilityTheory.sq_sub_sampleStdDev_le_sampleVariance_sub`,
  `ProbabilityTheory.sampleVariance_sub_le_add_sq`,
  `ProbabilityTheory.abs_sub_sampleStdDev_le_sampleStdDev_sub`,
  `ProbabilityTheory.sampleStdDev_sub_le_add`: correlation-independent variance and standard
  deviation sandwich bounds for paired differences.
- `ProbabilityTheory.sampleVariance_sub_le_add_of_cov_nonneg`,
  `ProbabilityTheory.add_le_sampleVariance_sub_of_cov_nonpos`: sign comparisons between paired
  difference variance and the independent-variance sum.
- `ProbabilityTheory.sq_sub_le_quad_of_abs_le_one`,
  `ProbabilityTheory.quad_le_add_sq_of_abs_le_one`,
  `ProbabilityTheory.abs_paramSeparation_le_div_abs_sub`,
  `ProbabilityTheory.abs_paramSeparation_zero_le_of_nonneg`,
  `ProbabilityTheory.abs_paramSeparation_le_zero_of_nonpos`: quadratic form bounds,
  correlation-independent upper bound, and correlation-sign monotonicity for parameterized
  separation.
- `ProbabilityTheory.pairedSeparation_eq_paramSeparation`,
  `ProbabilityTheory.indepSeparation_eq_paramSeparation_zero`,
  `ProbabilityTheory.abs_indepSeparation_le_abs_pairedSeparation_of_cov_nonneg`,
  `ProbabilityTheory.abs_indepSeparation_lt_abs_pairedSeparation_of_cov_pos`,
  `ProbabilityTheory.abs_pairedSeparation_le_abs_indepSeparation_of_cov_nonpos`,
  `ProbabilityTheory.abs_pairedSeparation_lt_abs_indepSeparation_of_cov_neg`,
  `ProbabilityTheory.abs_pairedSeparation_le_div_abs_sub_sampleStdDev`: bridges between empirical
  and parameterized separation, covariance-omission monotonicity, and correlation-independent
  empirical upper bound.
- `ProbabilityTheory.gaussianExceedanceProb_eq_cdf_zero_one`,
  `ProbabilityTheory.gaussianExceedanceProb_gt_half_iff`,
  `ProbabilityTheory.gaussianExceedanceProb_lt_iff`,
  `ProbabilityTheory.gaussianExceedanceProb_le_iff`: standardization to the standard Gaussian CDF,
  median-threshold equivalence, and exact standardized-margin ordering characterization.
- `ProbabilityTheory.exists_indepSeparation_lt_pairedSeparation_pos_cov`,
  `ProbabilityTheory.exists_pairedSeparation_lt_indepSeparation_neg_cov`,
  `ProbabilityTheory.exists_higher_mean_lower_gaussianExceedanceProb`: concrete nontrivial
  witnesses for positive/negative covariance separation ordering and mean–spread threshold
  inversion.

## References

- E. L. Lehmann and J. P. Romano, *Testing Statistical Hypotheses*, Springer, New York, 2005,
  doi:10.1007/0-387-27605-x.
- L. Wasserman, *All of Statistics: A Concise Course in Statistical Inference*, Springer Texts in
  Statistics, Springer, New York, 2004, doi:10.1007/978-0-387-21736-9, ISBN 0-387-40272-1.
- J. Cohen, *Statistical Power Analysis for the Behavioral Sciences*, Routledge, 2013,
  doi:10.4324/9780203771587.
- A. W. van der Vaart, *Asymptotic Statistics*, Cambridge University Press, 1998,
  doi:10.1017/cbo9780511802256, ISBN 978-0-521-78450-4.
* Nan Chen, Quanling Deng, Samuel N. Stechmann, *Superfloe Parameterization with Physics
  Constraints for Uncertainty Quantification of Sea Ice Floes*, arXiv:2105.13569 (2021) (source
  licensed under CC BY 4.0).
-/

public section

namespace ProbabilityTheory

private lemma abs_div_le_div_of_pos_of_le {a b c : ℝ} (hb : 0 < b) (hbc : b ≤ c) :
    |a / c| ≤ |a| / b := by
  rw [abs_div, abs_of_pos (hb.trans_le hbc)]
  exact div_le_div_of_nonneg_left (abs_nonneg a) hb hbc

private lemma abs_div_le_abs_div_of_pos_of_le {a b c : ℝ} (hb : 0 < b) (hbc : b ≤ c) :
    |a / c| ≤ |a / b| := by
  rw [abs_div a b, abs_of_pos hb]
  exact abs_div_le_div_of_pos_of_le hb hbc

private lemma abs_div_lt_abs_div_of_pos_of_lt {a b c : ℝ} (ha : a ≠ 0) (hb : 0 < b)
    (hbc : b < c) : |a / c| < |a / b| := by
  rw [abs_div, abs_div, abs_of_pos (hb.trans hbc), abs_of_pos hb]
  exact div_lt_div_of_pos_left (abs_pos.mpr ha) hb hbc

/-! ### Variance and Standard Deviation of Paired Differences -/

section PairedDifferenceVariance

variable {ι : Type*} [Fintype ι]

private lemma sampleMean_sub_aux (x y : ι → ℝ) :
    sampleMean (fun i ↦ x i - y i) = sampleMean x - sampleMean y := by
  rw [sampleMean_apply, sampleMean_apply, sampleMean_apply, Finset.sum_sub_distrib, sub_div]

private lemma centerVec_sub_aux (x y : ι → ℝ) (i : ι) :
    centerVec (fun j ↦ x j - y j) i = centerVec x i - centerVec y i := by
  rw [centerVec_apply, centerVec_apply, centerVec_apply, sampleMean_sub_aux]
  ring

/-- Exact variance decomposition for paired differences:
$\mathrm{Var}(x - y) = \mathrm{Var}(x) + \mathrm{Var}(y) - 2\,\mathrm{Cov}(x, y)$. -/
theorem sampleVariance_sub_eq (x y : ι → ℝ) :
    sampleVariance (fun i ↦ x i - y i) =
      sampleVariance x + sampleVariance y - 2 * sampleCovariance x y := by
  rw [sampleVariance_def, sampleCentralMoment_eq_sum_centerVec,
    sampleVariance_def, sampleCentralMoment_eq_sum_centerVec,
    sampleVariance_def, sampleCentralMoment_eq_sum_centerVec,
    sampleCovariance_eq_sum_centerVec]
  have hterm : ∀ i : ι,
      centerVec (fun j ↦ x j - y j) i ^ 2 =
        centerVec x i ^ 2 + centerVec y i ^ 2 - 2 * (centerVec x i * centerVec y i) := by
    intro i
    rw [centerVec_sub_aux]
    ring
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    sub_div, add_div, mul_div_assoc]

/-- Correlation form of the paired-difference variance decomposition when both samples have
positive variance. -/
theorem sampleVariance_sub_eq_correlation {x y : ι → ℝ} (hx : 0 < sampleVariance x)
    (hy : 0 < sampleVariance y) :
    sampleVariance (fun i ↦ x i - y i) =
      sampleStdDev x ^ 2 + sampleStdDev y ^ 2 -
        2 * empiricalCorrelation x y * sampleStdDev x * sampleStdDev y := by
  have hprod : sampleStdDev x * sampleStdDev y ≠ 0 :=
    mul_ne_zero ((sampleStdDev_pos_iff_sampleVariance_pos x).mpr hx).ne'
      ((sampleStdDev_pos_iff_sampleVariance_pos y).mpr hy).ne'
  have hcov : empiricalCorrelation x y * (sampleStdDev x * sampleStdDev y) =
      sampleCovariance x y := by
    rw [empiricalCorrelation_def, div_mul_cancel₀ _ hprod]
  rw [sampleVariance_sub_eq, sampleStdDev_sq, sampleStdDev_sq, ← hcov]
  ring

/-- Correlation-independent lower bound on the variance of paired differences:
$(\sigma(x) - \sigma(y))^2 \le \mathrm{Var}(x - y)$. -/
theorem sq_sub_sampleStdDev_le_sampleVariance_sub (x y : ι → ℝ) :
    (sampleStdDev x - sampleStdDev y) ^ 2 ≤ sampleVariance (fun i ↦ x i - y i) := by
  have hcov : sampleCovariance x y ≤ sampleStdDev x * sampleStdDev y :=
    (le_abs_self _).trans (abs_sampleCovariance_le x y)
  rw [sampleVariance_sub_eq, ← sampleStdDev_sq x, ← sampleStdDev_sq y]
  nlinarith

/-- Correlation-independent upper bound on the variance of paired differences:
$\mathrm{Var}(x - y) \le (\sigma(x) + \sigma(y))^2$. -/
theorem sampleVariance_sub_le_add_sq (x y : ι → ℝ) :
    sampleVariance (fun i ↦ x i - y i) ≤ (sampleStdDev x + sampleStdDev y) ^ 2 := by
  have hcov : -(sampleStdDev x * sampleStdDev y) ≤ sampleCovariance x y :=
    (abs_le.mp (abs_sampleCovariance_le x y)).1
  rw [sampleVariance_sub_eq, ← sampleStdDev_sq x, ← sampleStdDev_sq y]
  nlinarith

/-- Reverse triangle inequality for empirical standard deviations:
$|\sigma(x) - \sigma(y)| \le \sigma(x - y)$. -/
theorem abs_sub_sampleStdDev_le_sampleStdDev_sub (x y : ι → ℝ) :
    |sampleStdDev x - sampleStdDev y| ≤ sampleStdDev (fun i ↦ x i - y i) := by
  rw [sampleStdDev_def, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (sq_sub_sampleStdDev_le_sampleVariance_sub x y)

/-- Triangle inequality for empirical standard deviations:
$\sigma(x - y) \le \sigma(x) + \sigma(y)$. -/
theorem sampleStdDev_sub_le_add (x y : ι → ℝ) :
    sampleStdDev (fun i ↦ x i - y i) ≤ sampleStdDev x + sampleStdDev y := by
  rw [sampleStdDev_def,
    ← Real.sqrt_sq (add_nonneg (sampleStdDev_nonneg x) (sampleStdDev_nonneg y))]
  exact Real.sqrt_le_sqrt (sampleVariance_sub_le_add_sq x y)

/-- Nonnegative sample covariance reduces paired-difference variance relative to the
independent-variance sum. -/
theorem sampleVariance_sub_le_add_of_cov_nonneg {x y : ι → ℝ} (hcov : 0 ≤ sampleCovariance x y) :
    sampleVariance (fun i ↦ x i - y i) ≤ sampleVariance x + sampleVariance y := by
  rw [sampleVariance_sub_eq]
  linarith

/-- Nonpositive sample covariance inflates paired-difference variance relative to the
independent-variance sum. -/
theorem add_le_sampleVariance_sub_of_cov_nonpos {x y : ι → ℝ} (hcov : sampleCovariance x y ≤ 0) :
    sampleVariance x + sampleVariance y ≤ sampleVariance (fun i ↦ x i - y i) := by
  rw [sampleVariance_sub_eq]
  linarith

end PairedDifferenceVariance

/-! ### Parameterized Pairwise Separation -/

section ParameterizedSeparation

/-- Parameterized pairwise separation
$(\mu_1 - \mu_2) / \sqrt{\sigma_1^2 + \sigma_2^2 - 2\rho\sigma_1\sigma_2}$ for means
$\mu_1, \mu_2$, spreads $\sigma_1, \sigma_2$, and correlation parameter $\rho$. -/
@[expose] noncomputable def paramSeparation (μ₁ μ₂ σ₁ σ₂ ρ : ℝ) : ℝ :=
  (μ₁ - μ₂) / √(σ₁ ^ 2 + σ₂ ^ 2 - 2 * ρ * σ₁ * σ₂)

/-- Unfolding lemma for `ProbabilityTheory.paramSeparation`. -/
lemma paramSeparation_def (μ₁ μ₂ σ₁ σ₂ ρ : ℝ) :
    paramSeparation μ₁ μ₂ σ₁ σ₂ ρ = (μ₁ - μ₂) / √(σ₁ ^ 2 + σ₂ ^ 2 - 2 * ρ * σ₁ * σ₂) := rfl

/-- Swapping the two distributions negates `ProbabilityTheory.paramSeparation`. -/
theorem paramSeparation_swap (μ₁ μ₂ σ₁ σ₂ ρ : ℝ) :
    paramSeparation μ₂ μ₁ σ₂ σ₁ ρ = -paramSeparation μ₁ μ₂ σ₁ σ₂ ρ := by
  rw [paramSeparation_def, paramSeparation_def,
    show σ₂ ^ 2 + σ₁ ^ 2 - 2 * ρ * σ₂ * σ₁ = σ₁ ^ 2 + σ₂ ^ 2 - 2 * ρ * σ₁ * σ₂ by ring,
    ← neg_sub μ₁ μ₂, neg_div]

/-- Equal means yield zero parameterized separation. -/
@[simp, grind =]
lemma paramSeparation_self_mean (μ σ₁ σ₂ ρ : ℝ) : paramSeparation μ μ σ₁ σ₂ ρ = 0 := by
  rw [paramSeparation_def, sub_self, zero_div]

/-- Shifting both means by the same constant leaves `ProbabilityTheory.paramSeparation`
unchanged. -/
@[simp, grind =]
lemma paramSeparation_add_const (μ₁ μ₂ c σ₁ σ₂ ρ : ℝ) :
    paramSeparation (μ₁ + c) (μ₂ + c) σ₁ σ₂ ρ = paramSeparation μ₁ μ₂ σ₁ σ₂ ρ := by
  rw [paramSeparation_def, paramSeparation_def, add_sub_add_right_eq_sub]

/-- Positive scaling invariance of `ProbabilityTheory.paramSeparation`: scaling both means and
both standard deviations by $c > 0$ preserves separation. -/
theorem paramSeparation_smul {c : ℝ} (hc : 0 < c) (μ₁ μ₂ σ₁ σ₂ ρ : ℝ) :
    paramSeparation (c * μ₁) (c * μ₂) (c * σ₁) (c * σ₂) ρ = paramSeparation μ₁ μ₂ σ₁ σ₂ ρ := by
  rw [paramSeparation_def, paramSeparation_def, ← mul_sub,
    show (c * σ₁) ^ 2 + (c * σ₂) ^ 2 - 2 * ρ * (c * σ₁) * (c * σ₂) =
      c ^ 2 * (σ₁ ^ 2 + σ₂ ^ 2 - 2 * ρ * σ₁ * σ₂) by ring,
    Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le, mul_div_mul_left _ _ hc.ne']

/-- Quadratic lower bound: for $\sigma_1, \sigma_2 \ge 0$ and $|\rho| \le 1$,
$(\sigma_1 - \sigma_2)^2 \le \sigma_1^2 + \sigma_2^2 - 2\rho\sigma_1\sigma_2$. -/
theorem sq_sub_le_quad_of_abs_le_one {σ₁ σ₂ ρ : ℝ} (hσ₁ : 0 ≤ σ₁) (hσ₂ : 0 ≤ σ₂)
    (hρ : |ρ| ≤ 1) :
    (σ₁ - σ₂) ^ 2 ≤ σ₁ ^ 2 + σ₂ ^ 2 - 2 * ρ * σ₁ * σ₂ := by
  have hρ₁ : ρ ≤ 1 := (abs_le.mp hρ).2
  have hprod : 0 ≤ σ₁ * σ₂ := mul_nonneg hσ₁ hσ₂
  nlinarith

/-- Quadratic upper bound: for $\sigma_1, \sigma_2 \ge 0$ and $|\rho| \le 1$,
$\sigma_1^2 + \sigma_2^2 - 2\rho\sigma_1\sigma_2 \le (\sigma_1 + \sigma_2)^2$. -/
theorem quad_le_add_sq_of_abs_le_one {σ₁ σ₂ ρ : ℝ} (hσ₁ : 0 ≤ σ₁) (hσ₂ : 0 ≤ σ₂)
    (hρ : |ρ| ≤ 1) :
    σ₁ ^ 2 + σ₂ ^ 2 - 2 * ρ * σ₁ * σ₂ ≤ (σ₁ + σ₂) ^ 2 := by
  have hρ₁ : -1 ≤ ρ := (abs_le.mp hρ).1
  have hprod : 0 ≤ σ₁ * σ₂ := mul_nonneg hσ₁ hσ₂
  nlinarith

/-- Correlation-independent upper bound on `ProbabilityTheory.paramSeparation` when the two spreads
differ: $|\Delta(\mu_1, \mu_2, \sigma_1, \sigma_2, \rho)| \le |\mu_1 - \mu_2| / |\sigma_1 -
\sigma_2|$ for all $\sigma_1, \sigma_2 \ge 0$ with $\sigma_1 \ne \sigma_2$ and $|\rho| \le 1$. -/
theorem abs_paramSeparation_le_div_abs_sub {μ₁ μ₂ σ₁ σ₂ ρ : ℝ} (hσ₁ : 0 ≤ σ₁) (hσ₂ : 0 ≤ σ₂)
    (hρ : |ρ| ≤ 1) (hne : σ₁ ≠ σ₂) :
    |paramSeparation μ₁ μ₂ σ₁ σ₂ ρ| ≤ |μ₁ - μ₂| / |σ₁ - σ₂| := by
  have hsqrt : |σ₁ - σ₂| ≤ √(σ₁ ^ 2 + σ₂ ^ 2 - 2 * ρ * σ₁ * σ₂) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (sq_sub_le_quad_of_abs_le_one hσ₁ hσ₂ hρ)
  exact abs_div_le_div_of_pos_of_le (abs_pos.mpr (sub_ne_zero.mpr hne)) hsqrt

/-- Nonnegative correlation increases parameterized separation magnitude relative to the
uncorrelated baseline $\rho = 0$, provided the paired-difference variance remains positive. -/
theorem abs_paramSeparation_zero_le_of_nonneg {μ₁ μ₂ σ₁ σ₂ ρ : ℝ} (hσ₁ : 0 ≤ σ₁) (hσ₂ : 0 ≤ σ₂)
    (hρ : 0 ≤ ρ) (hden : 0 < σ₁ ^ 2 + σ₂ ^ 2 - 2 * ρ * σ₁ * σ₂) :
    |paramSeparation μ₁ μ₂ σ₁ σ₂ 0| ≤ |paramSeparation μ₁ μ₂ σ₁ σ₂ ρ| := by
  have hle : σ₁ ^ 2 + σ₂ ^ 2 - 2 * ρ * σ₁ * σ₂ ≤ σ₁ ^ 2 + σ₂ ^ 2 := by
    have : 0 ≤ ρ * (σ₁ * σ₂) := mul_nonneg hρ (mul_nonneg hσ₁ hσ₂)
    linarith
  simpa [paramSeparation_def] using
    abs_div_le_abs_div_of_pos_of_le (Real.sqrt_pos.mpr hden) (Real.sqrt_le_sqrt hle)

/-- Nonpositive correlation decreases parameterized separation magnitude relative to the
uncorrelated baseline $\rho = 0$, provided $\sigma_1^2 + \sigma_2^2 > 0$. -/
theorem abs_paramSeparation_le_zero_of_nonpos {μ₁ μ₂ σ₁ σ₂ ρ : ℝ} (hσ₁ : 0 ≤ σ₁) (hσ₂ : 0 ≤ σ₂)
    (hρ : ρ ≤ 0) (hden : 0 < σ₁ ^ 2 + σ₂ ^ 2) :
    |paramSeparation μ₁ μ₂ σ₁ σ₂ ρ| ≤ |paramSeparation μ₁ μ₂ σ₁ σ₂ 0| := by
  have hle : σ₁ ^ 2 + σ₂ ^ 2 ≤ σ₁ ^ 2 + σ₂ ^ 2 - 2 * ρ * σ₁ * σ₂ := by
    have : ρ * (σ₁ * σ₂) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hρ (mul_nonneg hσ₁ hσ₂)
    linarith
  simpa [paramSeparation_def] using
    abs_div_le_abs_div_of_pos_of_le (Real.sqrt_pos.mpr hden) (Real.sqrt_le_sqrt hle)

end ParameterizedSeparation

/-! ### Empirical Paired and Independent Separation -/

section EmpiricalSeparation

variable {ι ι' : Type*} [Fintype ι] [Fintype ι']

/-- Empirical paired separation $(\bar{x} - \bar{y}) / \sigma(x - y)$, using the standard
deviation of the coordinatewise paired differences. -/
@[expose] noncomputable def pairedSeparation (x y : ι → ℝ) : ℝ :=
  (sampleMean x - sampleMean y) / sampleStdDev (fun i ↦ x i - y i)

/-- Unfolding lemma for `ProbabilityTheory.pairedSeparation`. -/
lemma pairedSeparation_def (x y : ι → ℝ) :
    pairedSeparation x y = (sampleMean x - sampleMean y) / sampleStdDev (fun i ↦ x i - y i) := rfl

/-- Empirical independent-variance separation
$(\bar{x} - \bar{y}) / \sqrt{\mathrm{Var}(x) + \mathrm{Var}(y)}$, omitting sample covariance. -/
@[expose] noncomputable def indepSeparation (x y : ι → ℝ) : ℝ :=
  (sampleMean x - sampleMean y) / √(sampleVariance x + sampleVariance y)

/-- Unfolding lemma for `ProbabilityTheory.indepSeparation`. -/
lemma indepSeparation_def (x y : ι → ℝ) :
    indepSeparation x y = (sampleMean x - sampleMean y) / √(sampleVariance x + sampleVariance y) :=
  rfl

/-- Over an empty index type, `ProbabilityTheory.pairedSeparation` vanishes. -/
@[simp, grind =]
lemma pairedSeparation_of_isEmpty [IsEmpty ι] (x y : ι → ℝ) : pairedSeparation x y = 0 := by
  simp [pairedSeparation_def]

/-- Over an empty index type, `ProbabilityTheory.indepSeparation` vanishes. -/
@[simp, grind =]
lemma indepSeparation_of_isEmpty [IsEmpty ι] (x y : ι → ℝ) : indepSeparation x y = 0 := by
  simp [indepSeparation_def]

/-- Self paired separation vanishes identically. -/
@[simp, grind =]
lemma pairedSeparation_self (x : ι → ℝ) : pairedSeparation x x = 0 := by
  rw [pairedSeparation_def, sub_self, zero_div]

/-- Self independent separation vanishes identically. -/
@[simp, grind =]
lemma indepSeparation_self (x : ι → ℝ) : indepSeparation x x = 0 := by
  rw [indepSeparation_def, sub_self, zero_div]

/-- Swapping the two samples negates `ProbabilityTheory.pairedSeparation`. -/
theorem pairedSeparation_swap (x y : ι → ℝ) : pairedSeparation y x = -pairedSeparation x y := by
  have hneg : (fun i ↦ y i - x i) = -(fun i ↦ x i - y i) := funext fun i ↦ by simp
  rw [pairedSeparation_def, pairedSeparation_def, hneg, sampleStdDev_neg, ← neg_sub (sampleMean x),
    neg_div]

/-- Swapping the two samples negates `ProbabilityTheory.indepSeparation`. -/
theorem indepSeparation_swap (x y : ι → ℝ) : indepSeparation y x = -indepSeparation x y := by
  rw [indepSeparation_def, indepSeparation_def, add_comm (sampleVariance y),
    ← neg_sub (sampleMean x), neg_div]

/-- Simultaneous constant-shift invariance of `ProbabilityTheory.pairedSeparation`. -/
@[simp]
theorem pairedSeparation_add_const (x y : ι → ℝ) (c : ℝ) :
    pairedSeparation (fun i ↦ x i + c) (fun i ↦ y i + c) = pairedSeparation x y := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp [pairedSeparation_of_isEmpty]
  · rw [pairedSeparation_def, pairedSeparation_def, sampleMean_add_const, sampleMean_add_const,
      add_sub_add_right_eq_sub]
    simp only [add_sub_add_right_eq_sub]

/-- Simultaneous constant-shift invariance of `ProbabilityTheory.indepSeparation`. -/
@[simp]
theorem indepSeparation_add_const (x y : ι → ℝ) (c : ℝ) :
    indepSeparation (fun i ↦ x i + c) (fun i ↦ y i + c) = indepSeparation x y := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp [indepSeparation_of_isEmpty]
  · rw [indepSeparation_def, indepSeparation_def, sampleMean_add_const, sampleMean_add_const,
      add_sub_add_right_eq_sub, sampleVariance_add_const, sampleVariance_add_const]

/-- Positive scaling invariance of `ProbabilityTheory.pairedSeparation`. -/
theorem pairedSeparation_const_mul_pos {c : ℝ} (hc : 0 < c) (x y : ι → ℝ) :
    pairedSeparation (fun i ↦ c * x i) (fun i ↦ c * y i) = pairedSeparation x y := by
  have hsub : (fun i ↦ c * x i - c * y i) = fun i ↦ c * (x i - y i) :=
    funext fun i ↦ (mul_sub c (x i) (y i)).symm
  rw [pairedSeparation_def, pairedSeparation_def, sampleMean_const_mul, sampleMean_const_mul,
    ← mul_sub, hsub, sampleStdDev_const_mul, abs_of_pos hc, mul_div_mul_left _ _ hc.ne']

/-- Positive scaling invariance of `ProbabilityTheory.indepSeparation`. -/
theorem indepSeparation_const_mul_pos {c : ℝ} (hc : 0 < c) (x y : ι → ℝ) :
    indepSeparation (fun i ↦ c * x i) (fun i ↦ c * y i) = indepSeparation x y := by
  rw [indepSeparation_def, indepSeparation_def, sampleMean_const_mul, sampleMean_const_mul,
    ← mul_sub, sampleVariance_const_mul, sampleVariance_const_mul, ← mul_add,
    Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le, mul_div_mul_left _ _ hc.ne']

/-- Reindexing along a bijection preserves `ProbabilityTheory.pairedSeparation`. -/
@[simp, grind =]
lemma pairedSeparation_comp_equiv (e : ι' ≃ ι) (x y : ι → ℝ) :
    pairedSeparation (x ∘ e) (y ∘ e) = pairedSeparation x y := by
  have hsub : (fun i ↦ (x ∘ e) i - (y ∘ e) i) = (fun i ↦ x i - y i) ∘ e := rfl
  rw [pairedSeparation_def, pairedSeparation_def, sampleMean_comp_equiv, sampleMean_comp_equiv,
    hsub, sampleStdDev_comp_equiv]

/-- Reindexing along a bijection preserves `ProbabilityTheory.indepSeparation`. -/
@[simp, grind =]
lemma indepSeparation_comp_equiv (e : ι' ≃ ι) (x y : ι → ℝ) :
    indepSeparation (x ∘ e) (y ∘ e) = indepSeparation x y := by
  rw [indepSeparation_def, indepSeparation_def, sampleMean_comp_equiv, sampleMean_comp_equiv,
    sampleVariance_comp_equiv, sampleVariance_comp_equiv]

/-- Exact bridge expressing `ProbabilityTheory.pairedSeparation` as
`ProbabilityTheory.paramSeparation` at the empirical means, standard deviations, and Pearson
correlation when both samples have positive variance. -/
theorem pairedSeparation_eq_paramSeparation {x y : ι → ℝ} (hx : 0 < sampleVariance x)
    (hy : 0 < sampleVariance y) :
    pairedSeparation x y =
      paramSeparation (sampleMean x) (sampleMean y) (sampleStdDev x) (sampleStdDev y)
        (empiricalCorrelation x y) := by
  rw [pairedSeparation_def, paramSeparation_def, sampleStdDev_def,
    sampleVariance_sub_eq_correlation hx hy]

/-- Exact bridge expressing `ProbabilityTheory.indepSeparation` as
`ProbabilityTheory.paramSeparation` at zero correlation. -/
theorem indepSeparation_eq_paramSeparation_zero (x y : ι → ℝ) :
    indepSeparation x y =
      paramSeparation (sampleMean x) (sampleMean y) (sampleStdDev x) (sampleStdDev y) 0 := by
  rw [indepSeparation_def, paramSeparation_def, sampleStdDev_sq, sampleStdDev_sq]
  simp only [mul_zero, zero_mul, sub_zero]

/-- Under nonnegative sample covariance and positive paired-difference variance, omitting
covariance weakly underestimates separation magnitude. -/
theorem abs_indepSeparation_le_abs_pairedSeparation_of_cov_nonneg {x y : ι → ℝ}
    (hcov : 0 ≤ sampleCovariance x y) (hvar : 0 < sampleVariance (fun i ↦ x i - y i)) :
    |indepSeparation x y| ≤ |pairedSeparation x y| :=
  abs_div_le_abs_div_of_pos_of_le ((sampleStdDev_pos_iff_sampleVariance_pos _).mpr hvar)
    (Real.sqrt_le_sqrt (sampleVariance_sub_le_add_of_cov_nonneg hcov))

/-- Under strictly positive sample covariance, distinct means, and positive paired-difference
variance, omitting covariance strictly underestimates separation magnitude. -/
theorem abs_indepSeparation_lt_abs_pairedSeparation_of_cov_pos {x y : ι → ℝ}
    (hcov : 0 < sampleCovariance x y) (hmean : sampleMean x ≠ sampleMean y)
    (hvar : 0 < sampleVariance (fun i ↦ x i - y i)) :
    |indepSeparation x y| < |pairedSeparation x y| := by
  have hlt : sampleVariance (fun i ↦ x i - y i) < sampleVariance x + sampleVariance y := by
    rw [sampleVariance_sub_eq]
    linarith
  exact abs_div_lt_abs_div_of_pos_of_lt (sub_ne_zero.mpr hmean)
    ((sampleStdDev_pos_iff_sampleVariance_pos _).mpr hvar)
    (Real.sqrt_lt_sqrt (sampleVariance_nonneg _) hlt)

/-- Under nonpositive sample covariance and positive independent-variance sum, omitting covariance
weakly overestimates separation magnitude. -/
theorem abs_pairedSeparation_le_abs_indepSeparation_of_cov_nonpos {x y : ι → ℝ}
    (hcov : sampleCovariance x y ≤ 0) (hvar : 0 < sampleVariance x + sampleVariance y) :
    |pairedSeparation x y| ≤ |indepSeparation x y| :=
  abs_div_le_abs_div_of_pos_of_le (Real.sqrt_pos.mpr hvar)
    (Real.sqrt_le_sqrt (add_le_sampleVariance_sub_of_cov_nonpos hcov))

/-- Under strictly negative sample covariance, distinct means, and positive independent-variance
sum, omitting covariance strictly overestimates separation magnitude. -/
theorem abs_pairedSeparation_lt_abs_indepSeparation_of_cov_neg {x y : ι → ℝ}
    (hcov : sampleCovariance x y < 0) (hmean : sampleMean x ≠ sampleMean y)
    (hvar : 0 < sampleVariance x + sampleVariance y) :
    |pairedSeparation x y| < |indepSeparation x y| := by
  have hlt : sampleVariance x + sampleVariance y < sampleVariance (fun i ↦ x i - y i) := by
    rw [sampleVariance_sub_eq]
    linarith
  exact abs_div_lt_abs_div_of_pos_of_lt (sub_ne_zero.mpr hmean) (Real.sqrt_pos.mpr hvar)
    (Real.sqrt_lt_sqrt hvar.le hlt)

/-- Correlation-independent upper bound on empirical paired separation when the two sample standard
deviations differ:
$|\mathrm{sep}_{\mathrm{paired}}(x, y)| \le |\bar{x} - \bar{y}| / |\sigma(x) - \sigma(y)|$. -/
theorem abs_pairedSeparation_le_div_abs_sub_sampleStdDev {x y : ι → ℝ}
    (hne : sampleStdDev x ≠ sampleStdDev y) :
    |pairedSeparation x y| ≤ |sampleMean x - sampleMean y| / |sampleStdDev x - sampleStdDev y| :=
  abs_div_le_div_of_pos_of_le (abs_pos.mpr (sub_ne_zero.mpr hne))
    (abs_sub_sampleStdDev_le_sampleStdDev_sub x y)

end EmpiricalSeparation

/-! ### Gaussian Threshold Exceedance Probability -/

section GaussianExceedance

/-- Upper-tail exceedance probability $\mathbb{P}(X > \tau)$ for $X \sim \mathcal{N}(\mu,
\sigma^2)$. -/
@[expose] noncomputable def gaussianExceedanceProb (μ σ τ : ℝ) : ℝ :=
  (gaussianReal μ (Real.toNNReal (σ ^ 2))).real (Set.Ioi τ)

/-- Unfolding lemma for `ProbabilityTheory.gaussianExceedanceProb`. -/
lemma gaussianExceedanceProb_def (μ σ τ : ℝ) :
    gaussianExceedanceProb μ σ τ = (gaussianReal μ (Real.toNNReal (σ ^ 2))).real (Set.Ioi τ) :=
  rfl

/-- `ProbabilityTheory.gaussianExceedanceProb` is nonnegative. -/
theorem gaussianExceedanceProb_nonneg (μ σ τ : ℝ) : 0 ≤ gaussianExceedanceProb μ σ τ :=
  MeasureTheory.measureReal_nonneg

/-- `ProbabilityTheory.gaussianExceedanceProb` is at most $1$. -/
theorem gaussianExceedanceProb_le_one (μ σ τ : ℝ) : gaussianExceedanceProb μ σ τ ≤ 1 :=
  (MeasureTheory.measureReal_mono (Set.subset_univ _)).trans_eq MeasureTheory.probReal_univ

/-- For $\sigma > 0$, the Gaussian upper-tail exceedance probability equals the standard Gaussian
cumulative distribution function evaluated at the standardized margin $(\mu - \tau) / \sigma$. -/
theorem gaussianExceedanceProb_eq_cdf_zero_one (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (τ : ℝ) :
    gaussianExceedanceProb μ σ τ = cdf (gaussianReal 0 1) ((μ - τ) / σ) := by
  have hv_ne : Real.toNNReal (σ ^ 2) ≠ 0 := by
    rw [ne_eq, Real.toNNReal_eq_zero, not_le]
    exact sq_pos_of_pos hσ
  have hv_coe : (Real.toNNReal (σ ^ 2) : ℝ) = σ ^ 2 := Real.coe_toNNReal _ (sq_nonneg σ)
  rw [gaussianExceedanceProb_def, TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf μ hv_ne τ,
    hv_coe, Real.sqrt_sq hσ.le]

/-- At the mean threshold $\tau = \mu$ with $\sigma > 0$, the Gaussian exceedance probability
equals $1/2$. -/
theorem gaussianExceedanceProb_self (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    gaussianExceedanceProb μ σ μ = 1 / 2 := by
  rw [gaussianExceedanceProb_eq_cdf_zero_one μ hσ μ, sub_self, zero_div,
    TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]

/-- For $\sigma > 0$, the Gaussian exceedance probability exceeds $1/2$ if and only if the
threshold lies strictly below the mean ($\tau < \mu$). -/
theorem gaussianExceedanceProb_gt_half_iff (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (τ : ℝ) :
    1 / 2 < gaussianExceedanceProb μ σ τ ↔ τ < μ := by
  rw [gaussianExceedanceProb_eq_cdf_zero_one μ hσ τ,
    ← TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero,
    (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).lt_iff_lt,
    div_pos_iff_of_pos_right hσ, sub_pos]

/-- Strict ordering characterization for Gaussian exceedance probabilities with positive standard
deviations: $\mathbb{P}(X_1 > \tau) < \mathbb{P}(X_2 > \tau)$ holds if and only if
$(\mu_1 - \tau) / \sigma_1 < (\mu_2 - \tau) / \sigma_2$. -/
theorem gaussianExceedanceProb_lt_iff {μ₁ μ₂ σ₁ σ₂ τ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) :
    gaussianExceedanceProb μ₁ σ₁ τ < gaussianExceedanceProb μ₂ σ₂ τ ↔
      (μ₁ - τ) / σ₁ < (μ₂ - τ) / σ₂ := by
  rw [gaussianExceedanceProb_eq_cdf_zero_one μ₁ hσ₁ τ,
    gaussianExceedanceProb_eq_cdf_zero_one μ₂ hσ₂ τ,
    (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).lt_iff_lt]

/-- Weak ordering characterization for Gaussian exceedance probabilities with positive standard
deviations. -/
theorem gaussianExceedanceProb_le_iff {μ₁ μ₂ σ₁ σ₂ τ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) :
    gaussianExceedanceProb μ₁ σ₁ τ ≤ gaussianExceedanceProb μ₂ σ₂ τ ↔
      (μ₁ - τ) / σ₁ ≤ (μ₂ - τ) / σ₂ := by
  rw [gaussianExceedanceProb_eq_cdf_zero_one μ₁ hσ₁ τ,
    gaussianExceedanceProb_eq_cdf_zero_one μ₂ hσ₂ τ,
    (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).le_iff_le]

/-- For $\sigma > 0$, `ProbabilityTheory.gaussianExceedanceProb` is strictly positive. -/
theorem gaussianExceedanceProb_pos (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (τ : ℝ) :
    0 < gaussianExceedanceProb μ σ τ := by
  rw [gaussianExceedanceProb_eq_cdf_zero_one μ hσ τ]
  exact TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero _

/-- For $\sigma > 0$, `ProbabilityTheory.gaussianExceedanceProb` is strictly less than $1$. -/
theorem gaussianExceedanceProb_lt_one (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (τ : ℝ) :
    gaussianExceedanceProb μ σ τ < 1 := by
  rw [gaussianExceedanceProb_eq_cdf_zero_one μ hσ τ]
  exact TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero _

end GaussianExceedance

/-! ### Nontrivial Witnesses -/

section PairedSeparationWitnesses

/-- Concrete witness on `Fin 3 → ℝ` with strictly positive sample covariance and strictly larger
paired separation magnitude than independent separation magnitude. -/
theorem exists_indepSeparation_lt_pairedSeparation_pos_cov :
    ∃ x y : Fin 3 → ℝ, 0 < sampleCovariance x y ∧ 0 < sampleVariance (fun i ↦ x i - y i) ∧
      |indepSeparation x y| < |pairedSeparation x y| := by
  let x : Fin 3 → ℝ := ![1, 3, 5]
  let y : Fin 3 → ℝ := ![0, 1, 2]
  have hxm : sampleMean x = 3 := by
    rw [sampleMean_apply, Fin.sum_univ_three, Fintype.card_fin]
    norm_num [x]
  have hym : sampleMean y = 1 := by
    rw [sampleMean_apply, Fin.sum_univ_three, Fintype.card_fin]
    norm_num [y]
  have hcov : 0 < sampleCovariance x y := by
    rw [sampleCovariance_def, hxm, hym, Fin.sum_univ_three, Fintype.card_fin]
    norm_num [x, y]
  have hvar : 0 < sampleVariance (fun i ↦ x i - y i) :=
    (sampleVariance_pos_iff _).mpr ⟨0, 1, by norm_num [x, y]⟩
  have hmean : sampleMean x ≠ sampleMean y := by rw [hxm, hym]; norm_num
  exact ⟨x, y, hcov, hvar,
    abs_indepSeparation_lt_abs_pairedSeparation_of_cov_pos hcov hmean hvar⟩

/-- Concrete witness on `Fin 3 → ℝ` with strictly negative sample covariance and strictly smaller
paired separation magnitude than independent separation magnitude. -/
theorem exists_pairedSeparation_lt_indepSeparation_neg_cov :
    ∃ x y : Fin 3 → ℝ, sampleCovariance x y < 0 ∧ 0 < sampleVariance x + sampleVariance y ∧
      |pairedSeparation x y| < |indepSeparation x y| := by
  let x : Fin 3 → ℝ := ![1, 3, 5]
  let y : Fin 3 → ℝ := ![2, 1, 0]
  have hxm : sampleMean x = 3 := by
    rw [sampleMean_apply, Fin.sum_univ_three, Fintype.card_fin]
    norm_num [x]
  have hym : sampleMean y = 1 := by
    rw [sampleMean_apply, Fin.sum_univ_three, Fintype.card_fin]
    norm_num [y]
  have hcov : sampleCovariance x y < 0 := by
    rw [sampleCovariance_def, hxm, hym, Fin.sum_univ_three, Fintype.card_fin]
    norm_num [x, y]
  have hvar : 0 < sampleVariance x + sampleVariance y :=
    add_pos_of_pos_of_nonneg ((sampleVariance_pos_iff x).mpr ⟨0, 1, by norm_num [x]⟩)
      (sampleVariance_nonneg y)
  have hmean : sampleMean x ≠ sampleMean y := by rw [hxm, hym]; norm_num
  exact ⟨x, y, hcov, hvar,
    abs_pairedSeparation_lt_abs_indepSeparation_of_cov_neg hcov hmean hvar⟩

/-- Concrete witness showing that a Gaussian distribution with a strictly higher mean (both above
the threshold $\tau$) can have a strictly lower threshold exceedance probability when its standard
deviation is sufficiently larger. -/
theorem exists_higher_mean_lower_gaussianExceedanceProb :
    ∃ μ₁ μ₂ σ₁ σ₂ τ : ℝ, 0 < σ₁ ∧ 0 < σ₂ ∧ μ₁ < μ₂ ∧ τ < μ₁ ∧
      gaussianExceedanceProb μ₂ σ₂ τ < gaussianExceedanceProb μ₁ σ₁ τ := by
  refine ⟨1, 2, 1, 4, 0, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [gaussianExceedanceProb_lt_iff (by norm_num) (by norm_num)]
  norm_num

end PairedSeparationWitnesses

end ProbabilityTheory
