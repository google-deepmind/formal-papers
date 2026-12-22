module

public import Mathlib.Probability.Moments.Variance
public import TauCeti.Analysis.Convex.FiniteMean

/-!
# Multi-Level Monte Carlo Estimators, Empirical Moments, and Telescoping

This module develops Monte Carlo and Multi-Level Monte Carlo (MLMC) estimator primitives,
finite-sample empirical moments, and measure-theoretic telescoping and bias--variance
decompositions:
1. Measure-theoretic estimator bias (`ProbabilityTheory.estimatorBias`), mean squared error
   (`ProbabilityTheory.meanSquaredError`), empirical Monte Carlo sample mean
   (`ProbabilityTheory.mcSampleMean`), and Bessel-corrected sample variance
   (`ProbabilityTheory.mcSampleBesselVariance`), together with bridges to `Finset.expect` and
   `TauCeti.finiteMean`, the Huygens--Steiner centered sum-of-squares identity
   (`ProbabilityTheory.sum_sq_sub_mcSampleMean`), and Bessel unbiasedness under homoscedastic
   pairwise uncorrelated observations (`ProbabilityTheory.integral_mcSampleBesselVariance_eq`).
2. Multi-level correction differences (`ProbabilityTheory.mlmcLevelDiff`), unified, split, and
   random MLMC estimators (`ProbabilityTheory.mlmcEstimator`,
   `ProbabilityTheory.mlmcSplitEstimator`, `ProbabilityTheory.randomMLMCEstimator`), empirical
   sample bias (`ProbabilityTheory.sampleBias`), and guarded empirical sample MSE
   (`ProbabilityTheory.sampleMSE`), together with pointwise and Bochner telescoping, $L^p$
   integrability closure, pairwise-independent MLMC variance, and bias--variance MSE decomposition.

## Main declarations

- `ProbabilityTheory.estimatorBias`, `ProbabilityTheory.meanSquaredError`,
  `ProbabilityTheory.mcSampleMean`, `ProbabilityTheory.mcSampleBesselVariance`,
  `ProbabilityTheory.mcSampleMean_eq_expect`, `ProbabilityTheory.mcSampleMean_eq_finiteMean`,
  `ProbabilityTheory.sum_sq_sub_mcSampleMean`,
  `ProbabilityTheory.covariance_mcSampleMean_mcSampleMean`,
  `ProbabilityTheory.integral_mcSampleBesselVariance_eq`
- `ProbabilityTheory.mlmcLevelDiff`, `ProbabilityTheory.mlmcEstimator`,
  `ProbabilityTheory.mlmcSplitEstimator`, `ProbabilityTheory.randomMLMCEstimator`,
  `ProbabilityTheory.sampleBias`, `ProbabilityTheory.sampleMSE`,
  `ProbabilityTheory.sum_mlmcLevelDiff_eq`,
  `ProbabilityTheory.meanSquaredError_eq_variance_add_estimatorBias_sq`,
  `ProbabilityTheory.integral_sum_mlmcLevelDiff_eq`,
  `ProbabilityTheory.variance_randomMLMCEstimator_eq`,
  `ProbabilityTheory.meanSquaredError_randomMLMCEstimator_eq`

## References

* S. Ashwin Renganathan, Jeffrey Larson, Stefan Wild, *Recursive Two-Step Lookahead Expected
  Payoff for Time-Dependent Bayesian Optimization*, arXiv:2006.08037 (2020) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

section EstimatorMoments

open Finset MeasureTheory
open scoped ENNReal

namespace ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The bias $\mathrm{Bias}(\widehat{\theta}, q; \mu) =
(\int_\Omega \widehat{\theta}\,\mathrm{d}\mu) - q$ of a real-valued estimator
$\widehat{\theta} : \Omega \to \mathbb{R}$ with respect to $q \in \mathbb{R}$ under $\mu$. -/
noncomputable def estimatorBias (θHat : Ω → ℝ) (q : ℝ) (μ : Measure Ω) : ℝ :=
  (∫ ω, θHat ω ∂μ) - q

/-- Definitional evaluation formula for `ProbabilityTheory.estimatorBias`. -/
@[simp, grind =]
lemma estimatorBias_apply (θHat : Ω → ℝ) (q : ℝ) (μ : Measure Ω) :
    estimatorBias θHat q μ = (∫ ω, θHat ω ∂μ) - q := rfl

/-- The mean squared error $\mathrm{MSE}(\widehat{\theta}, q; \mu) =
\int_\Omega (\widehat{\theta}(\omega) - q)^2\,\mathrm{d}\mu(\omega)$ of a real-valued estimator
$\widehat{\theta} : \Omega \to \mathbb{R}$ with respect to $q \in \mathbb{R}$ under $\mu$. -/
noncomputable def meanSquaredError (θHat : Ω → ℝ) (q : ℝ) (μ : Measure Ω) : ℝ :=
  ∫ ω, (θHat ω - q) ^ 2 ∂μ

/-- Definitional evaluation formula for `ProbabilityTheory.meanSquaredError`. -/
@[simp, grind =]
lemma meanSquaredError_apply (θHat : Ω → ℝ) (q : ℝ) (μ : Measure Ω) :
    meanSquaredError θHat q μ = ∫ ω, (θHat ω - q) ^ 2 ∂μ := rfl

/-- The $N$-sample empirical Monte Carlo mean $\bar{y}_N = N^{-1} \sum_{n=0}^{N-1} y_n$. -/
noncomputable def mcSampleMean (N : ℕ) (samples : ℕ → ℝ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ n ∈ range N, samples n

/-- Definitional evaluation formula for `ProbabilityTheory.mcSampleMean`. -/
@[simp, grind =]
lemma mcSampleMean_apply (N : ℕ) (samples : ℕ → ℝ) :
    mcSampleMean N samples = (N : ℝ)⁻¹ * ∑ n ∈ range N, samples n := rfl

/-- The Bessel-corrected sample variance
$S_N^2(y) = (N - 1)^{-1} \sum_{n=0}^{N-1} (y_n - \bar{y}_N)^2$. -/
noncomputable def mcSampleBesselVariance (N : ℕ) (y : ℕ → ℝ) : ℝ :=
  ((N : ℝ) - 1)⁻¹ * ∑ n ∈ range N, (y n - mcSampleMean N y) ^ 2

/-- Definitional evaluation formula for `ProbabilityTheory.mcSampleBesselVariance`. -/
@[simp, grind =]
lemma mcSampleBesselVariance_apply (N : ℕ) (y : ℕ → ℝ) :
    mcSampleBesselVariance N y =
      ((N : ℝ) - 1)⁻¹ * ∑ n ∈ range N, (y n - mcSampleMean N y) ^ 2 := rfl

/-- The empirical Monte Carlo mean coincides with `Finset.expect` over $\{0, \dots, N - 1\}$. -/
theorem mcSampleMean_eq_expect (N : ℕ) (samples : ℕ → ℝ) :
    mcSampleMean N samples = (range N).expect samples := by
  simp [mcSampleMean_apply, Finset.expect, NNRat.smul_def]

/-- The empirical Monte Carlo mean coincides with `TauCeti.finiteMean` on `Fin N`. -/
theorem mcSampleMean_eq_finiteMean (N : ℕ) (samples : ℕ → ℝ) :
    mcSampleMean N samples = TauCeti.finiteMean ℝ (fun i : Fin N ↦ samples i) := by
  rw [mcSampleMean_apply, TauCeti.finiteMean_eq_inv_smul_sum, Fintype.card_fin, smul_eq_mul,
    ← Fin.sum_univ_eq_sum_range]

/-- At $N = 0$ samples, the empirical Monte Carlo mean vanishes. -/
lemma mcSampleMean_zero (y : ℕ → ℝ) : mcSampleMean 0 y = 0 := by simp [mcSampleMean_apply]

/-- For a single sample ($N = 1$), the empirical Monte Carlo mean equals $y_0$. -/
lemma mcSampleMean_one (y : ℕ → ℝ) : mcSampleMean 1 y = y 0 := by simp [mcSampleMean_apply]

/-- Linearity of `ProbabilityTheory.mcSampleMean` under pointwise addition. -/
lemma mcSampleMean_add (N : ℕ) (x y : ℕ → ℝ) :
    mcSampleMean N (fun n ↦ x n + y n) = mcSampleMean N x + mcSampleMean N y := by
  simp only [mcSampleMean_apply, sum_add_distrib, mul_add]

/-- Linearity of `ProbabilityTheory.mcSampleMean` under pointwise subtraction. -/
lemma mcSampleMean_sub (N : ℕ) (x y : ℕ → ℝ) :
    mcSampleMean N (fun n ↦ x n - y n) = mcSampleMean N x - mcSampleMean N y := by
  simp only [mcSampleMean_apply, sum_sub_distrib, mul_sub]

/-- Homogeneous scalar multiplication for `ProbabilityTheory.mcSampleMean`. -/
lemma mcSampleMean_const_mul (N : ℕ) (a : ℝ) (y : ℕ → ℝ) :
    mcSampleMean N (fun n ↦ a * y n) = a * mcSampleMean N y := by
  simp only [mcSampleMean_apply, ← mul_sum]; ring

/-- The empirical Monte Carlo mean of a constant sequence equals the constant when $N \ge 1$. -/
lemma mcSampleMean_const {N : ℕ} (hN : 1 ≤ N) (c : ℝ) :
    mcSampleMean N (fun _ ↦ c) = c := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp [mcSampleMean_apply, hN0]

/-- Shifting every sample by $c$ shifts `ProbabilityTheory.mcSampleMean` by $c$ when $N \ge 1$. -/
lemma mcSampleMean_add_const {N : ℕ} (hN : 1 ≤ N) (y : ℕ → ℝ) (c : ℝ) :
    mcSampleMean N (fun n ↦ y n + c) = mcSampleMean N y + c := by
  rw [mcSampleMean_add, mcSampleMean_const hN]

/-- At $N = 0$ samples, the Bessel-corrected sample variance vanishes. -/
lemma mcSampleBesselVariance_zero (y : ℕ → ℝ) : mcSampleBesselVariance 0 y = 0 := by
  simp [mcSampleBesselVariance_apply]

/-- For a single sample ($N = 1$), the Bessel-corrected sample variance vanishes. -/
lemma mcSampleBesselVariance_one (y : ℕ → ℝ) : mcSampleBesselVariance 1 y = 0 := by
  simp [mcSampleBesselVariance_apply]

/-- For every $N \in \mathbb{N}$, `ProbabilityTheory.mcSampleBesselVariance` is nonnegative. -/
theorem mcSampleBesselVariance_nonneg (N : ℕ) (y : ℕ → ℝ) :
    0 ≤ mcSampleBesselVariance N y := by
  rcases N with _ | _ | m
  · simp [mcSampleBesselVariance_apply]
  · simp [mcSampleBesselVariance_apply]
  · rw [mcSampleBesselVariance_apply]
    have hm : (1 : ℝ) ≤ (m + 2 : ℕ) := by exact_mod_cast (by omega : 1 ≤ m + 2)
    exact mul_nonneg (inv_nonneg.mpr (sub_nonneg.mpr hm)) (sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Translation invariance of `ProbabilityTheory.mcSampleBesselVariance`. -/
theorem mcSampleBesselVariance_add_const (N : ℕ) (y : ℕ → ℝ) (c : ℝ) :
    mcSampleBesselVariance N (fun n ↦ y n + c) = mcSampleBesselVariance N y := by
  rcases eq_or_ne N 0 with rfl | hN0
  · simp [mcSampleBesselVariance_apply]
  · have hN : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr hN0
    simp only [mcSampleBesselVariance_apply, mcSampleMean_add_const hN, add_sub_add_right_eq_sub]

/-- The Bessel-corrected sample variance of a constant sequence vanishes. -/
theorem mcSampleBesselVariance_const (N : ℕ) (c : ℝ) :
    mcSampleBesselVariance N (fun _ ↦ c) = 0 := by
  rcases eq_or_ne N 0 with rfl | hN0
  · simp [mcSampleBesselVariance_apply]
  · have hN : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr hN0
    rw [mcSampleBesselVariance_apply, mcSampleMean_const hN]
    simp

/-- Quadratic scaling of `ProbabilityTheory.mcSampleBesselVariance` under $y_n \mapsto a y_n$. -/
theorem mcSampleBesselVariance_const_mul (N : ℕ) (a : ℝ) (y : ℕ → ℝ) :
    mcSampleBesselVariance N (fun n ↦ a * y n) = a ^ 2 * mcSampleBesselVariance N y := by
  rw [mcSampleBesselVariance_apply, mcSampleBesselVariance_apply, mcSampleMean_const_mul]
  have h_sum : ∑ n ∈ range N, (a * y n - a * mcSampleMean N y) ^ 2 =
      a ^ 2 * ∑ n ∈ range N, (y n - mcSampleMean N y) ^ 2 := by
    rw [mul_sum]
    refine sum_congr rfl fun n _ ↦ by ring
  rw [h_sum]
  ring

/-- Huygens--Steiner centered sum-of-squares identity: for $N \ge 1$,
$\sum_{n=0}^{N-1} (y_n - \bar{y}_N)^2 = \sum_{n=0}^{N-1} y_n^2 - N \bar{y}_N^2$. -/
theorem sum_sq_sub_mcSampleMean {N : ℕ} (hN : 1 ≤ N) (y : ℕ → ℝ) :
    ∑ n ∈ range N, (y n - mcSampleMean N y) ^ 2 =
      (∑ n ∈ range N, (y n) ^ 2) - (N : ℝ) * (mcSampleMean N y) ^ 2 := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsum : ∑ n ∈ range N, y n = (N : ℝ) * mcSampleMean N y := by
    rw [mcSampleMean_apply, ← mul_assoc, mul_inv_cancel₀ hN0, one_mul]
  calc ∑ n ∈ range N, (y n - mcSampleMean N y) ^ 2
      = ∑ n ∈ range N, ((y n) ^ 2 - 2 * mcSampleMean N y * y n + (mcSampleMean N y) ^ 2) :=
        sum_congr rfl fun n _ ↦ by ring
    _ = (∑ n ∈ range N, (y n) ^ 2) - 2 * mcSampleMean N y * (∑ n ∈ range N, y n) +
          (N : ℝ) * (mcSampleMean N y) ^ 2 := by
        rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul]
    _ = (∑ n ∈ range N, (y n) ^ 2) - (N : ℝ) * (mcSampleMean N y) ^ 2 := by
        rw [hsum]; ring

/-- Bochner integrability of `ProbabilityTheory.mcSampleMean` for integrable observations. -/
lemma integrable_mcSampleMean {N : ℕ} {Y : ℕ → Ω → ℝ}
    (hY : ∀ n < N, Integrable (Y n) μ) :
    Integrable (fun ω ↦ mcSampleMean N (fun n ↦ Y n ω)) μ := by
  simp only [mcSampleMean_apply]
  exact (integrable_finsetSum (range N) fun n hn ↦ hY n (mem_range.mp hn)).const_mul _

/-- $L^p(\mu)$ closure of `ProbabilityTheory.mcSampleMean`. -/
lemma memLp_mcSampleMean {N : ℕ} {Y : ℕ → Ω → ℝ} {p : ℝ≥0∞}
    (hY : ∀ n < N, MemLp (Y n) p μ) :
    MemLp (fun ω ↦ mcSampleMean N (fun n ↦ Y n ω)) p μ := by
  simp only [mcSampleMean_apply]
  exact (memLp_finsetSum (range N) fun n hn ↦ hY n (mem_range.mp hn)).const_mul _

/-- Expectation of `ProbabilityTheory.mcSampleMean` for integrable observations. -/
theorem integral_mcSampleMean {N : ℕ} {Y : ℕ → Ω → ℝ}
    (hY : ∀ n < N, Integrable (Y n) μ) :
    ∫ ω, mcSampleMean N (fun n ↦ Y n ω) ∂μ = mcSampleMean N (fun n ↦ ∫ ω, Y n ω ∂μ) := by
  simp only [mcSampleMean_apply]
  rw [integral_const_mul, integral_finsetSum (range N) fun n hn ↦ hY n (mem_range.mp hn)]

/-- Unbiasedness of `ProbabilityTheory.mcSampleMean` when $N \ge 1$ and all observations have
common expectation $m$. -/
theorem integral_mcSampleMean_eq {N : ℕ} (hN : 1 ≤ N) {Y : ℕ → Ω → ℝ} {m : ℝ}
    (hY : ∀ n < N, Integrable (Y n) μ) (hm : ∀ n < N, ∫ ω, Y n ω ∂μ = m) :
    ∫ ω, mcSampleMean N (fun n ↦ Y n ω) ∂μ = m := by
  rw [integral_mcSampleMean hY, mcSampleMean_apply]
  have hsum : ∑ n ∈ range N, ∫ ω, Y n ω ∂μ = (N : ℝ) * m := by
    rw [sum_congr rfl fun n hn ↦ hm n (mem_range.mp hn), sum_const, card_range, nsmul_eq_mul]
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [hsum, inv_mul_cancel_left₀ hN0]

/-- Bilinearity of covariance for `ProbabilityTheory.mcSampleMean`: for a finite measure $\mu$
and $L^2(\mu)$ sample sequences $U_0, \dots, U_{M_1 - 1}$ and $V_0, \dots, V_{M_2 - 1}$,
$\mathrm{Cov}_\mu(\bar{U}_{M_1}, \bar{V}_{M_2}) =
M_1^{-1} M_2^{-1} \sum_{j=0}^{M_1 - 1} \sum_{i=0}^{M_2 - 1} \mathrm{Cov}_\mu(U_j, V_i)$. -/
theorem covariance_mcSampleMean_mcSampleMean [IsFiniteMeasure μ]
    {M₁ M₂ : ℕ} {U V : ℕ → Ω → ℝ}
    (hU : ∀ j < M₁, MemLp (U j) 2 μ) (hV : ∀ i < M₂, MemLp (V i) 2 μ) :
    cov[fun ω ↦ mcSampleMean M₁ (fun j ↦ U j ω), fun ω ↦ mcSampleMean M₂ (fun i ↦ V i ω); μ] =
      (M₁ : ℝ)⁻¹ * (M₂ : ℝ)⁻¹ * ∑ j ∈ range M₁, ∑ i ∈ range M₂, cov[U j, V i; μ] := by
  have hU_eq : (fun ω ↦ mcSampleMean M₁ (fun j ↦ U j ω)) =
      (M₁ : ℝ)⁻¹ • ∑ j ∈ range M₁, U j := by
    ext ω; simp [mcSampleMean_apply, Finset.sum_apply]
  have hV_eq : (fun ω ↦ mcSampleMean M₂ (fun i ↦ V i ω)) =
      (M₂ : ℝ)⁻¹ • ∑ i ∈ range M₂, V i := by
    ext ω; simp [mcSampleMean_apply, Finset.sum_apply]
  rw [hU_eq, hV_eq, covariance_smul_left, covariance_smul_right,
    covariance_sum_sum' (fun j hj ↦ hU j (mem_range.mp hj))
      (fun i hi ↦ hV i (mem_range.mp hi)),
    mul_assoc]

/-- Variance of `ProbabilityTheory.mcSampleMean` under homoscedastic pairwise uncorrelated
observations in $L^2(\mu)$ on a probability space. -/
theorem variance_mcSampleMean_of_cov_eq_zero [IsProbabilityMeasure μ]
    {N : ℕ} (hN : 1 ≤ N) {Y : ℕ → Ω → ℝ} {V : ℝ}
    (hY : ∀ n < N, MemLp (Y n) 2 μ) (hvar : ∀ n < N, variance (Y n) μ = V)
    (hcov : ∀ i < N, ∀ j < N, i ≠ j → cov[Y i, Y j; μ] = 0) :
    variance (fun ω ↦ mcSampleMean N (fun n ↦ Y n ω)) μ = V / (N : ℝ) := by
  have h_eq : (fun ω ↦ mcSampleMean N (fun n ↦ Y n ω)) =
      (N : ℝ)⁻¹ • ∑ n ∈ range N, Y n := by
    ext ω; simp [mcSampleMean_apply, Finset.sum_apply]
  rw [h_eq, variance_smul, variance_sum' fun n hn ↦ hY n (mem_range.mp hn)]
  have hsum : ∑ i ∈ range N, ∑ j ∈ range N, cov[Y i, Y j; μ] = (N : ℝ) * V := by
    calc ∑ i ∈ range N, ∑ j ∈ range N, cov[Y i, Y j; μ]
        = ∑ i ∈ range N, variance (Y i) μ := by
          refine sum_congr rfl fun i hi ↦ ?_
          rw [← add_sum_erase _ _ hi, covariance_self (hY i (mem_range.mp hi)).aemeasurable]
          have h0 : ∑ j ∈ (range N).erase i, cov[Y i, Y j; μ] = 0 :=
            sum_eq_zero fun j hj ↦ hcov i (mem_range.mp hi) j
              (mem_range.mp (mem_erase.mp hj).2) (Ne.symm (mem_erase.mp hj).1)
          rw [h0, add_zero]
      _ = (N : ℝ) * V := by
          rw [sum_congr rfl fun i hi ↦ hvar i (mem_range.mp hi), sum_const, card_range,
            nsmul_eq_mul]
  rw [hsum]
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hN_ne]

/-- Unbiasedness of `ProbabilityTheory.mcSampleBesselVariance` under homoscedastic pairwise
uncorrelated observations: on a probability space $(\Omega, \mu)$ with $N \ge 2$, if
$Y_0, \dots, Y_{N-1} \in L^2(\mu)$ have common mean $m$, common variance $V$, and zero pairwise
covariances, then $\int_\Omega S_N^2(n \mapsto Y_n(\omega))\,\mathrm{d}\mu(\omega) = V$. -/
theorem integral_mcSampleBesselVariance_eq [IsProbabilityMeasure μ]
    {N : ℕ} (hN : 2 ≤ N) {Y : ℕ → Ω → ℝ} {m V : ℝ}
    (hY : ∀ n < N, MemLp (Y n) 2 μ) (hm : ∀ n < N, ∫ ω, Y n ω ∂μ = m)
    (hvar : ∀ n < N, variance (Y n) μ = V)
    (hcov : ∀ i < N, ∀ j < N, i ≠ j → cov[Y i, Y j; μ] = 0) :
    ∫ ω, mcSampleBesselVariance N (fun n ↦ Y n ω) ∂μ = V := by
  have hN1 : 1 ≤ N := by omega
  let barY : Ω → ℝ := fun ω ↦ mcSampleMean N (fun n ↦ Y n ω)
  have hBar_L2 : MemLp barY 2 μ := memLp_mcSampleMean hY
  have hBar_mean : ∫ ω, barY ω ∂μ = m :=
    integral_mcSampleMean_eq hN1 (fun n hn ↦ (hY n hn).integrable one_le_two) hm
  have h_pt : (fun ω ↦ mcSampleBesselVariance N (fun n ↦ Y n ω)) =
      fun ω ↦ ((N : ℝ) - 1)⁻¹ *
        ((∑ n ∈ range N, (Y n ω - m) ^ 2) - (N : ℝ) * (barY ω - m) ^ 2) := by
    ext ω
    rw [← mcSampleBesselVariance_add_const N (fun n ↦ Y n ω) (-m),
      mcSampleBesselVariance_apply, sum_sq_sub_mcSampleMean hN1]
    simp only [barY, mcSampleMean_add_const hN1 (fun n ↦ Y n ω) (-m), sub_eq_add_neg]
  have hint_Y : ∀ n ∈ range N, Integrable (fun ω ↦ (Y n ω - m) ^ 2) μ :=
    fun n hn ↦ ((hY n (mem_range.mp hn)).sub (memLp_const m)).integrable_sq
  have hint_sum : Integrable (fun ω ↦ ∑ n ∈ range N, (Y n ω - m) ^ 2) μ :=
    integrable_finsetSum (range N) hint_Y
  have hint_bar : Integrable (fun ω ↦ (N : ℝ) * (barY ω - m) ^ 2) μ :=
    ((hBar_L2.sub (memLp_const m)).integrable_sq).const_mul (N : ℝ)
  have h_int_Y : ∀ n ∈ range N, ∫ ω, (Y n ω - m) ^ 2 ∂μ = V := by
    intro n hn
    have hn' : n < N := mem_range.mp hn
    rw [← hm n hn', ← variance_eq_integral (hY n hn').aemeasurable, hvar n hn']
  have h_int_bar : ∫ ω, (barY ω - m) ^ 2 ∂μ = V / (N : ℝ) := by
    rw [← hBar_mean, ← variance_eq_integral hBar_L2.aemeasurable]
    exact variance_mcSampleMean_of_cov_eq_zero hN1 hY hvar hcov
  rw [h_pt, integral_const_mul, integral_sub hint_sum hint_bar,
    integral_finsetSum (range N) hint_Y, sum_congr rfl h_int_Y, sum_const, card_range,
    nsmul_eq_mul, integral_const_mul, h_int_bar]
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN1_ne : (N : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  field_simp [hN_ne, hN1_ne]

end ProbabilityTheory

end EstimatorMoments

section DeterministicMultiLevel

open Finset

namespace ProbabilityTheory

variable {Ω : Type*}

/-- The level-$\ell$ correction $\Delta_\ell \widehat{Q}$ of a hierarchy of approximations
$\{\widehat{Q}_\ell\}_{\ell \in \mathbb{N}}$: $\Delta_0 \widehat{Q}(\omega) = \widehat{Q}_0(\omega)$
and $\Delta_\ell \widehat{Q}(\omega) = \widehat{Q}_\ell(\omega) - \widehat{Q}_{\ell-1}(\omega)$ for
$\ell \ge 1$. -/
def mlmcLevelDiff (qHat : ℕ → Ω → ℝ) (ℓ : ℕ) (ω : Ω) : ℝ :=
  if ℓ = 0 then qHat 0 ω else qHat ℓ ω - qHat (ℓ - 1) ω

/-- Definitional expansion of `ProbabilityTheory.mlmcLevelDiff`. -/
lemma mlmcLevelDiff_def (qHat : ℕ → Ω → ℝ) (ℓ : ℕ) (ω : Ω) :
    mlmcLevelDiff qHat ℓ ω = if ℓ = 0 then qHat 0 ω else qHat ℓ ω - qHat (ℓ - 1) ω := rfl

/-- At base level $\ell = 0$, the multi-level correction equals $\widehat{Q}_0(\omega)$. -/
@[simp, grind =]
lemma mlmcLevelDiff_zero (qHat : ℕ → Ω → ℝ) (ω : Ω) :
    mlmcLevelDiff qHat 0 ω = qHat 0 ω := rfl

/-- At successor level $\ell + 1$, the multi-level correction equals
$\widehat{Q}_{\ell + 1}(\omega) - \widehat{Q}_\ell(\omega)$. -/
@[simp, grind =]
lemma mlmcLevelDiff_succ (qHat : ℕ → Ω → ℝ) (ℓ : ℕ) (ω : Ω) :
    mlmcLevelDiff qHat (ℓ + 1) ω = qHat (ℓ + 1) ω - qHat ℓ ω := rfl

/-- For any positive level $\ell > 0$, $\Delta_\ell \widehat{Q}(\omega) =
\widehat{Q}_\ell(\omega) - \widehat{Q}_{\ell-1}(\omega)$. -/
lemma mlmcLevelDiff_of_pos (qHat : ℕ → Ω → ℝ) {ℓ : ℕ} (hℓ : 0 < ℓ) (ω : Ω) :
    mlmcLevelDiff qHat ℓ ω = qHat ℓ ω - qHat (ℓ - 1) ω := by
  simp [mlmcLevelDiff_def, hℓ.ne']

/-- The unified deterministic $L$-level MLMC estimator
$\widehat{Q}^{\mathrm{ML}}_{L, N}(Y) = \sum_{\ell=0}^{L-1} \overline{Y_\ell}_{N_\ell}$. -/
noncomputable def mlmcEstimator (L : ℕ) (N : ℕ → ℕ) (Y : ℕ → ℕ → ℝ) : ℝ :=
  ∑ ℓ ∈ range L, mcSampleMean (N ℓ) (Y ℓ)

/-- Definitional expansion of `ProbabilityTheory.mlmcEstimator` via
`ProbabilityTheory.mcSampleMean`. -/
lemma mlmcEstimator_def (L : ℕ) (N : ℕ → ℕ) (Y : ℕ → ℕ → ℝ) :
    mlmcEstimator L N Y = ∑ ℓ ∈ range L, mcSampleMean (N ℓ) (Y ℓ) := rfl

/-- Expanded double-sum evaluation formula for `ProbabilityTheory.mlmcEstimator`. -/
@[simp, grind =]
lemma mlmcEstimator_apply (L : ℕ) (N : ℕ → ℕ) (Y : ℕ → ℕ → ℝ) :
    mlmcEstimator L N Y = ∑ ℓ ∈ range L, (N ℓ : ℝ)⁻¹ * ∑ n ∈ range (N ℓ), Y ℓ n := rfl

/-- The split deterministic $L$-level MLMC estimator separating level $0$ from $\ell \ge 1$. -/
noncomputable def mlmcSplitEstimator (L : ℕ) (N : ℕ → ℕ) (qHat : ℕ → ℕ → ℝ) : ℝ :=
  mcSampleMean (N 0) (qHat 0) +
    ∑ ℓ ∈ Ico 1 L, (N ℓ : ℝ)⁻¹ * ∑ n ∈ range (N ℓ), (qHat ℓ n - qHat (ℓ - 1) n)

/-- Definitional evaluation formula for `ProbabilityTheory.mlmcSplitEstimator`. -/
@[simp, grind =]
lemma mlmcSplitEstimator_apply (L : ℕ) (N : ℕ → ℕ) (qHat : ℕ → ℕ → ℝ) :
    mlmcSplitEstimator L N qHat =
      mcSampleMean (N 0) (qHat 0) +
        ∑ ℓ ∈ Ico 1 L, (N ℓ : ℝ)⁻¹ * ∑ n ∈ range (N ℓ), (qHat ℓ n - qHat (ℓ - 1) n) := rfl

/-- The random $L$-level MLMC estimator
$\widehat{Q}^{\mathrm{ML}}_{L, N}(Y)(\omega) =
\sum_{\ell=0}^{L-1} N_\ell^{-1} \sum_{n=0}^{N_\ell-1} Y_{\ell, n}(\omega)$. -/
noncomputable def randomMLMCEstimator (L : ℕ) (N : ℕ → ℕ) (Y : ℕ → ℕ → Ω → ℝ) (ω : Ω) : ℝ :=
  ∑ ℓ ∈ range L, (N ℓ : ℝ)⁻¹ * ∑ n ∈ range (N ℓ), Y ℓ n ω

/-- Definitional evaluation formula for `ProbabilityTheory.randomMLMCEstimator`. -/
@[simp, grind =]
lemma randomMLMCEstimator_apply (L : ℕ) (N : ℕ → ℕ) (Y : ℕ → ℕ → Ω → ℝ) (ω : Ω) :
    randomMLMCEstimator L N Y ω =
      ∑ ℓ ∈ range L, (N ℓ : ℝ)⁻¹ * ∑ n ∈ range (N ℓ), Y ℓ n ω := rfl

/-- The empirical sample bias $\widehat{B}_N(\widehat{q}, q) =
N^{-1} \sum_{n=0}^{N-1} (\widehat{q}_n - q_n)$. -/
noncomputable def sampleBias (N : ℕ) (qHat qTrue : ℕ → ℝ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ n ∈ range N, (qHat n - qTrue n)

/-- Definitional evaluation formula for `ProbabilityTheory.sampleBias`. -/
@[simp, grind =]
lemma sampleBias_apply (N : ℕ) (qHat qTrue : ℕ → ℝ) :
    sampleBias N qHat qTrue = (N : ℝ)⁻¹ * ∑ n ∈ range N, (qHat n - qTrue n) := rfl

/-- The empirical sample bias equals the difference of empirical sample means. -/
theorem sampleBias_eq_sub (N : ℕ) (qHat qTrue : ℕ → ℝ) :
    sampleBias N qHat qTrue = mcSampleMean N qHat - mcSampleMean N qTrue := by
  simp only [sampleBias_apply, mcSampleMean_apply, sum_sub_distrib, mul_sub]

/-- The empirical sample bias of any sequence relative to itself vanishes. -/
theorem sampleBias_self (N : ℕ) (q : ℕ → ℝ) : sampleBias N q q = 0 := by simp

/-- The guarded empirical sample MSE estimator for an $L$-level MLMC hierarchy, equal to $0$ when
$L = 0$ and to $\sum_{\ell=0}^{L-1} N_\ell^{-1} S_{N_\ell}^2(y_\ell) +
\widehat{B}_{N_{L-1}}(\widehat{q}, q)^2$ when $L \ge 1$. -/
noncomputable def sampleMSE (L : ℕ) (N : ℕ → ℕ) (y : ℕ → ℕ → ℝ)
    (qHatTop qTrueTop : ℕ → ℝ) : ℝ :=
  if L = 0 then 0
  else (∑ ℓ ∈ range L, (N ℓ : ℝ)⁻¹ * mcSampleBesselVariance (N ℓ) (y ℓ)) +
    (sampleBias (N (L - 1)) qHatTop qTrueTop) ^ 2

/-- Definitional expansion of `ProbabilityTheory.sampleMSE`. -/
lemma sampleMSE_def (L : ℕ) (N : ℕ → ℕ) (y : ℕ → ℕ → ℝ) (qHatTop qTrueTop : ℕ → ℝ) :
    sampleMSE L N y qHatTop qTrueTop =
      if L = 0 then 0
      else (∑ ℓ ∈ range L, (N ℓ : ℝ)⁻¹ * mcSampleBesselVariance (N ℓ) (y ℓ)) +
        (sampleBias (N (L - 1)) qHatTop qTrueTop) ^ 2 := rfl

/-- For $L = 0$ levels, the empirical sample MSE estimator vanishes. -/
@[simp, grind =]
lemma sampleMSE_zero (N : ℕ → ℕ) (y : ℕ → ℕ → ℝ) (qHatTop qTrueTop : ℕ → ℝ) :
    sampleMSE 0 N y qHatTop qTrueTop = 0 := rfl

/-- Evaluation of `ProbabilityTheory.sampleMSE` at $L + 1$ levels. -/
@[simp, grind =]
lemma sampleMSE_succ (L : ℕ) (N : ℕ → ℕ) (y : ℕ → ℕ → ℝ) (qHatTop qTrueTop : ℕ → ℝ) :
    sampleMSE (L + 1) N y qHatTop qTrueTop =
      (∑ ℓ ∈ range (L + 1), (N ℓ : ℝ)⁻¹ * mcSampleBesselVariance (N ℓ) (y ℓ)) +
        (sampleBias (N L) qHatTop qTrueTop) ^ 2 := rfl

/-- Unfolding of `ProbabilityTheory.sampleMSE` for $L \ge 1$. -/
lemma sampleMSE_of_pos {L : ℕ} (hL : 1 ≤ L) (N : ℕ → ℕ) (y : ℕ → ℕ → ℝ)
    (qHatTop qTrueTop : ℕ → ℝ) :
    sampleMSE L N y qHatTop qTrueTop =
      (∑ ℓ ∈ range L, (N ℓ : ℝ)⁻¹ * mcSampleBesselVariance (N ℓ) (y ℓ)) +
        (sampleBias (N (L - 1)) qHatTop qTrueTop) ^ 2 := by
  have hL0 : L ≠ 0 := by omega
  simp [sampleMSE_def, hL0]

/-- Nonnegativity of the empirical sample MSE estimator `ProbabilityTheory.sampleMSE`. -/
theorem sampleMSE_nonneg (L : ℕ) (N : ℕ → ℕ) (y : ℕ → ℕ → ℝ) (qHatTop qTrueTop : ℕ → ℝ) :
    0 ≤ sampleMSE L N y qHatTop qTrueTop := by
  rcases eq_or_ne L 0 with rfl | hL0
  · simp
  · rw [sampleMSE_of_pos (Nat.one_le_iff_ne_zero.mpr hL0)]
    refine add_nonneg (sum_nonneg fun ℓ _ ↦ ?_) (sq_nonneg _)
    exact mul_nonneg (by positivity) (mcSampleBesselVariance_nonneg (N ℓ) (y ℓ))

/-- Pointwise multi-level telescoping: for $L \ge 1$,
$\sum_{\ell=0}^{L-1} \Delta_\ell \widehat{Q}(\omega) = \widehat{Q}_{L-1}(\omega)$. -/
theorem sum_mlmcLevelDiff_eq (qHat : ℕ → Ω → ℝ) {L : ℕ} (hL : 1 ≤ L) (ω : Ω) :
    ∑ ℓ ∈ range L, mlmcLevelDiff qHat ℓ ω = qHat (L - 1) ω := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : L ≠ 0)
  induction k with
  | zero => simp
  | succ m ih => rw [sum_range_succ, ih (by omega)]; simp

/-- Split form of pointwise multi-level telescoping separating level $0$ from $1 \le \ell < L$. -/
theorem sum_mlmcLevelDiff_eq_add_sum_Ico (qHat : ℕ → Ω → ℝ) {L : ℕ} (hL : 1 ≤ L) (ω : Ω) :
    ∑ ℓ ∈ range L, mlmcLevelDiff qHat ℓ ω =
      qHat 0 ω + ∑ ℓ ∈ Ico 1 L, (qHat ℓ ω - qHat (ℓ - 1) ω) := by
  rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot (by omega : 0 < L)]
  simp only [mlmcLevelDiff_zero, add_right_inj]
  refine sum_congr rfl fun ℓ hℓ ↦ ?_
  rw [mem_Ico] at hℓ
  exact mlmcLevelDiff_of_pos qHat (by omega) ω

/-- Equivalence of unified and split deterministic MLMC estimators for $L \ge 1$. -/
theorem mlmcEstimator_eq_mlmcSplitEstimator {L : ℕ} (hL : 1 ≤ L) (N : ℕ → ℕ)
    (qHat : ℕ → ℕ → ℝ) :
    mlmcEstimator L N (mlmcLevelDiff qHat) = mlmcSplitEstimator L N qHat := by
  rw [mlmcEstimator_apply, mlmcSplitEstimator_apply, range_eq_Ico,
    sum_eq_sum_Ico_succ_bot (by omega : 0 < L)]
  simp only [mcSampleMean_apply, mlmcLevelDiff_zero, add_right_inj]
  refine sum_congr rfl fun ℓ hℓ ↦ ?_
  rw [mem_Ico] at hℓ
  congr 1
  exact sum_congr rfl fun n _ ↦ mlmcLevelDiff_of_pos qHat (by omega) n

/-- Pointwise evaluation of `ProbabilityTheory.randomMLMCEstimator` as
`ProbabilityTheory.mlmcEstimator`. -/
theorem randomMLMCEstimator_eq_mlmcEstimator (L : ℕ) (N : ℕ → ℕ)
    (Y : ℕ → ℕ → Ω → ℝ) (ω : Ω) :
    randomMLMCEstimator L N Y ω = mlmcEstimator L N (fun ℓ n ↦ Y ℓ n ω) := rfl

/-- Single-sum representation of `ProbabilityTheory.randomMLMCEstimator` over the dependent sigma
finset $\Sigma_{\ell < L} \{0, \dots, N_\ell - 1\}$. -/
theorem randomMLMCEstimator_eq_sum_sigma (L : ℕ) (N : ℕ → ℕ) (Y : ℕ → ℕ → Ω → ℝ) :
    randomMLMCEstimator L N Y =
      ∑ p ∈ (range L).sigma (fun ℓ ↦ range (N ℓ)), ((N p.1 : ℝ)⁻¹ • Y p.1 p.2) := by
  ext ω
  simp [randomMLMCEstimator_apply, sum_sigma, mul_sum, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul]

end ProbabilityTheory

end DeterministicMultiLevel

section MeasureTheoreticMLMC

open Finset MeasureTheory
open scoped ENNReal

namespace ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- When the target parameter is $\int_\Omega Q\,\mathrm{d}\mu$, the bias of an integrable
estimator $\widehat{\theta}$ equals $\int_\Omega (\widehat{\theta} - Q)\,\mathrm{d}\mu$. -/
lemma estimatorBias_eq_integral_sub {θHat Q : Ω → ℝ}
    (hθ : Integrable θHat μ) (hQ : Integrable Q μ) :
    estimatorBias θHat (∫ ω, Q ω ∂μ) μ = ∫ ω, (θHat ω - Q ω) ∂μ := by
  rw [estimatorBias_apply, ← integral_sub hθ hQ]

/-- Nonnegativity of `ProbabilityTheory.meanSquaredError`. -/
theorem meanSquaredError_nonneg (θHat : Ω → ℝ) (q : ℝ) (μ : Measure Ω) :
    0 ≤ meanSquaredError θHat q μ :=
  integral_nonneg fun _ ↦ sq_nonneg _

/-- Bias--variance decomposition of Mean Squared Error on a probability space: for
$\widehat{\theta} \in L^2(\mu)$ and $q \in \mathbb{R}$,
$\mathrm{MSE}(\widehat{\theta}, q; \mu) =
\mathrm{Var}_\mu(\widehat{\theta}) + \mathrm{Bias}(\widehat{\theta}, q; \mu)^2$. -/
theorem meanSquaredError_eq_variance_add_estimatorBias_sq [IsProbabilityMeasure μ]
    {θHat : Ω → ℝ} (hθ : MemLp θHat 2 μ) (q : ℝ) :
    meanSquaredError θHat q μ = variance θHat μ + (estimatorBias θHat q μ) ^ 2 := by
  have hsub : MemLp (fun ω ↦ θHat ω - q) 2 μ := hθ.sub (memLp_const q)
  have hvar := variance_eq_sub hsub
  simp only [Pi.pow_apply] at hvar
  rw [variance_sub_const hθ.aestronglyMeasurable q,
    integral_sub (hθ.integrable one_le_two) (integrable_const q),
    integral_const, probReal_univ, smul_eq_mul, one_mul] at hvar
  rw [meanSquaredError_apply, estimatorBias_apply, hvar]
  ring

/-- Bias--variance decomposition of MSE relative to $\int_\Omega Q\,\mathrm{d}\mu$ on a probability
space. -/
theorem meanSquaredError_integral_eq_variance_add_integral_sub_sq [IsProbabilityMeasure μ]
    {θHat Q : Ω → ℝ} (hθ : MemLp θHat 2 μ) (hQ : Integrable Q μ) :
    meanSquaredError θHat (∫ ω, Q ω ∂μ) μ =
      variance θHat μ + (∫ ω, (θHat ω - Q ω) ∂μ) ^ 2 := by
  rw [meanSquaredError_eq_variance_add_estimatorBias_sq hθ (∫ ω, Q ω ∂μ),
    estimatorBias_eq_integral_sub (hθ.integrable one_le_two) hQ]

/-- Bochner integrability of level corrections $\Delta_\ell \widehat{Q}$ for $0 \le \ell < L$. -/
lemma integrable_mlmcLevelDiff {qHat : ℕ → Ω → ℝ} {L ℓ : ℕ}
    (hint : ∀ k < L, Integrable (qHat k) μ) (hℓ : ℓ < L) :
    Integrable (mlmcLevelDiff qHat ℓ) μ := by
  rcases eq_or_ne ℓ 0 with rfl | hℓ0
  · exact hint 0 hℓ
  · have h_eq : mlmcLevelDiff qHat ℓ = fun ω ↦ qHat ℓ ω - qHat (ℓ - 1) ω := by
      ext ω; exact mlmcLevelDiff_of_pos qHat (Nat.pos_of_ne_zero hℓ0) ω
    rw [h_eq]
    exact (hint ℓ hℓ).sub (hint (ℓ - 1) (by omega))

/-- Bochner expectation telescoping identity: for $L \ge 1$ and $\mu$-integrable level
approximations $\widehat{Q}_0, \dots, \widehat{Q}_{L-1}$,
$\int_\Omega \widehat{Q}_{L-1}\,\mathrm{d}\mu =
\sum_{\ell=0}^{L-1} \int_\Omega \Delta_\ell \widehat{Q}\,\mathrm{d}\mu$. -/
theorem integral_sum_mlmcLevelDiff_eq {qHat : ℕ → Ω → ℝ} {L : ℕ} (hL : 1 ≤ L)
    (hint : ∀ ℓ < L, Integrable (qHat ℓ) μ) :
    ∫ ω, qHat (L - 1) ω ∂μ = ∑ ℓ ∈ range L, ∫ ω, mlmcLevelDiff qHat ℓ ω ∂μ := by
  have h_pt : (fun ω ↦ qHat (L - 1) ω) = fun ω ↦ ∑ ℓ ∈ range L, mlmcLevelDiff qHat ℓ ω := by
    ext ω; exact (sum_mlmcLevelDiff_eq qHat hL ω).symm
  rw [h_pt, integral_finsetSum]
  intro ℓ hℓ
  exact integrable_mlmcLevelDiff hint (mem_range.mp hℓ)

/-- Split form of Bochner expectation telescoping separating level $0$ from $1 \le \ell < L$. -/
theorem integral_mlmcLevelDiff_telescoping {qHat : ℕ → Ω → ℝ} {L : ℕ} (hL : 1 ≤ L)
    (hint : ∀ ℓ < L, Integrable (qHat ℓ) μ) :
    ∫ ω, qHat (L - 1) ω ∂μ =
      (∫ ω, qHat 0 ω ∂μ) + ∑ ℓ ∈ Ico 1 L, ∫ ω, (qHat ℓ ω - qHat (ℓ - 1) ω) ∂μ := by
  rw [integral_sum_mlmcLevelDiff_eq hL hint, range_eq_Ico,
    sum_eq_sum_Ico_succ_bot (by omega : 0 < L)]
  simp only [mlmcLevelDiff_zero, add_right_inj]
  refine sum_congr rfl fun ℓ hℓ ↦ ?_
  rw [mem_Ico] at hℓ
  congr 1; ext ω
  exact mlmcLevelDiff_of_pos qHat (by omega) ω

/-- Bochner integrability of `ProbabilityTheory.randomMLMCEstimator` when all level samples are
integrable. -/
lemma integrable_randomMLMCEstimator {L : ℕ} {N : ℕ → ℕ} {Y : ℕ → ℕ → Ω → ℝ}
    (hint : ∀ ℓ < L, ∀ n < N ℓ, Integrable (Y ℓ n) μ) :
    Integrable (randomMLMCEstimator L N Y) μ := by
  rw [randomMLMCEstimator_eq_sum_sigma]
  refine integrable_finsetSum' _ fun p hp ↦ ?_
  rw [mem_sigma, mem_range, mem_range] at hp
  exact (hint p.1 hp.1 p.2 hp.2).smul _

/-- $L^p(\mu)$ closure of `ProbabilityTheory.randomMLMCEstimator` for $p \in [0, \infty]$. -/
lemma memLp_randomMLMCEstimator {L : ℕ} {N : ℕ → ℕ} {Y : ℕ → ℕ → Ω → ℝ} {p : ℝ≥0∞}
    (hmem : ∀ ℓ < L, ∀ n < N ℓ, MemLp (Y ℓ n) p μ) :
    MemLp (randomMLMCEstimator L N Y) p μ := by
  rw [randomMLMCEstimator_eq_sum_sigma]
  refine memLp_finsetSum' _ fun q hq ↦ ?_
  rw [mem_sigma, mem_range, mem_range] at hq
  exact (hmem q.1 hq.1 q.2 hq.2).const_smul _

/-- Expectation of `ProbabilityTheory.randomMLMCEstimator`: when $L \ge 1$, $N_\ell \ge 1$, and
$\int_\Omega Y_{\ell, n}\,\mathrm{d}\mu = \int_\Omega \Delta_\ell \widehat{Q}\,\mathrm{d}\mu$,
$\int_\Omega \widehat{Q}^{\mathrm{ML}}_{L, N}(Y)\,\mathrm{d}\mu =
\int_\Omega \widehat{Q}_{L-1}\,\mathrm{d}\mu$. -/
theorem integral_randomMLMCEstimator_eq {L : ℕ} {N : ℕ → ℕ} {Y : ℕ → ℕ → Ω → ℝ}
    {qHat : ℕ → Ω → ℝ} (hL : 1 ≤ L) (hN : ∀ ℓ < L, 0 < N ℓ)
    (hintQ : ∀ ℓ < L, Integrable (qHat ℓ) μ)
    (hintY : ∀ ℓ < L, ∀ n < N ℓ, Integrable (Y ℓ n) μ)
    (hmean : ∀ ℓ < L, ∀ n < N ℓ, ∫ ω, Y ℓ n ω ∂μ = ∫ ω, mlmcLevelDiff qHat ℓ ω ∂μ) :
    ∫ ω, randomMLMCEstimator L N Y ω ∂μ = ∫ ω, qHat (L - 1) ω ∂μ := by
  simp only [randomMLMCEstimator_apply]
  rw [integral_finsetSum, integral_sum_mlmcLevelDiff_eq hL hintQ]
  · refine sum_congr rfl fun ℓ hℓ ↦ ?_
    rw [mem_range] at hℓ
    have hNℓ : (N ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hN ℓ hℓ).ne'
    rw [integral_const_mul, integral_finsetSum]
    · have h_inner : ∑ n ∈ range (N ℓ), ∫ ω, Y ℓ n ω ∂μ =
          ∑ _n ∈ range (N ℓ), ∫ ω, mlmcLevelDiff qHat ℓ ω ∂μ :=
        sum_congr rfl fun n hn ↦ hmean ℓ hℓ n (mem_range.mp hn)
      rw [h_inner, sum_const, card_range, nsmul_eq_mul, inv_mul_cancel_left₀ hNℓ]
    · intro n hn; exact hintY ℓ hℓ n (mem_range.mp hn)
  · intro ℓ hℓ
    rw [mem_range] at hℓ
    exact (integrable_finsetSum _ fun n hn ↦ hintY ℓ hℓ n (mem_range.mp hn)).const_mul _

/-- Variance of `ProbabilityTheory.randomMLMCEstimator` under pairwise independent $L^2(\mu)$
level samples with variances $V_\ell$ and positive sample counts $N_\ell \ge 1$. -/
theorem variance_randomMLMCEstimator_eq {L : ℕ} {N : ℕ → ℕ} {Y : ℕ → ℕ → Ω → ℝ} {V : ℕ → ℝ}
    (hN : ∀ ℓ < L, 0 < N ℓ)
    (hmem : ∀ ℓ < L, ∀ n < N ℓ, MemLp (Y ℓ n) 2 μ)
    (hindep : (↑((range L).sigma (fun ℓ ↦ range (N ℓ))) : Set (Σ _ : ℕ, ℕ)).Pairwise
      (fun p q ↦ IndepFun (Y p.1 p.2) (Y q.1 q.2) μ))
    (hvar : ∀ ℓ < L, ∀ n < N ℓ, variance (Y ℓ n) μ = V ℓ) :
    variance (randomMLMCEstimator L N Y) μ = ∑ ℓ ∈ range L, V ℓ / (N ℓ : ℝ) := by
  rw [randomMLMCEstimator_eq_sum_sigma, IndepFun.variance_sum]
  · rw [sum_sigma]
    refine sum_congr rfl fun ℓ hℓ ↦ ?_
    rw [mem_range] at hℓ
    have hNℓ : (N ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hN ℓ hℓ).ne'
    have h_inner : ∑ n ∈ range (N ℓ), variance ((N ℓ : ℝ)⁻¹ • Y ℓ n) μ =
        ∑ _n ∈ range (N ℓ), ((N ℓ : ℝ)⁻¹) ^ 2 * V ℓ := by
      refine sum_congr rfl fun n hn ↦ ?_
      rw [mem_range] at hn
      rw [variance_smul, hvar ℓ hℓ n hn]
    rw [h_inner, sum_const, card_range, nsmul_eq_mul]
    field_simp [hNℓ]
  · intro p hp
    rw [mem_sigma, mem_range, mem_range] at hp
    exact (hmem p.1 hp.1 p.2 hp.2).const_smul _
  · intro p hp q hq hpq
    exact (hindep hp hq hpq).comp (measurable_const_smul (N p.1 : ℝ)⁻¹)
      (measurable_const_smul (N q.1 : ℝ)⁻¹)

/-- Measure-theoretic MLMC Mean Squared Error identity on a probability space: under pairwise
independent $L^2(\mu)$ level samples with means $\int_\Omega \Delta_\ell \widehat{Q}\,\mathrm{d}\mu$
and variances $V_\ell$,
$\mathrm{MSE}(\widehat{Q}^{\mathrm{ML}}_{L, N}(Y), \int_\Omega Q\,\mathrm{d}\mu; \mu) =
\sum_{\ell=0}^{L-1} V_\ell / N_\ell + (\int_\Omega (\widehat{Q}_{L-1} - Q)\,\mathrm{d}\mu)^2$. -/
theorem meanSquaredError_randomMLMCEstimator_eq [IsProbabilityMeasure μ]
    {L : ℕ} {N : ℕ → ℕ} {Y : ℕ → ℕ → Ω → ℝ} {qHat : ℕ → Ω → ℝ} {Q : Ω → ℝ} {V : ℕ → ℝ}
    (hL : 1 ≤ L) (hN : ∀ ℓ < L, 0 < N ℓ)
    (hintQHat : ∀ ℓ < L, Integrable (qHat ℓ) μ) (hintQ : Integrable Q μ)
    (hmem : ∀ ℓ < L, ∀ n < N ℓ, MemLp (Y ℓ n) 2 μ)
    (hindep : (↑((range L).sigma (fun ℓ ↦ range (N ℓ))) : Set (Σ _ : ℕ, ℕ)).Pairwise
      (fun p q ↦ IndepFun (Y p.1 p.2) (Y q.1 q.2) μ))
    (hmean : ∀ ℓ < L, ∀ n < N ℓ, ∫ ω, Y ℓ n ω ∂μ = ∫ ω, mlmcLevelDiff qHat ℓ ω ∂μ)
    (hvar : ∀ ℓ < L, ∀ n < N ℓ, variance (Y ℓ n) μ = V ℓ) :
    meanSquaredError (randomMLMCEstimator L N Y) (∫ ω, Q ω ∂μ) μ =
      (∑ ℓ ∈ range L, V ℓ / (N ℓ : ℝ)) + (∫ ω, (qHat (L - 1) ω - Q ω) ∂μ) ^ 2 := by
  have hintY : ∀ ℓ < L, ∀ n < N ℓ, Integrable (Y ℓ n) μ :=
    fun ℓ hℓ n hn ↦ (hmem ℓ hℓ n hn).integrable one_le_two
  rw [meanSquaredError_eq_variance_add_estimatorBias_sq (memLp_randomMLMCEstimator hmem)
      (∫ ω, Q ω ∂μ),
    variance_randomMLMCEstimator_eq hN hmem hindep hvar,
    estimatorBias_apply, integral_randomMLMCEstimator_eq hL hN hintQHat hintY hmean,
    ← estimatorBias_apply,
    estimatorBias_eq_integral_sub (hintQHat (L - 1) (by omega)) hintQ]

end ProbabilityTheory

end MeasureTheoreticMLMC
