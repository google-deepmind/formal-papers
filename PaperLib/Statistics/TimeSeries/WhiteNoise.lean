module

public import PaperLib.Statistics.TimeSeries.Autocovariance
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Independence.InfinitePi

import Mathlib.Probability.Independence.Integration

/-!
# Centered White-Noise Processes and Separation Witnesses

This module formalizes centered second-order white-noise sequences (`IsWhiteNoise`), their bridge to
weak stationarity (`IsWeaklyStationary`), autocovariance (`autocovariance`), and long-run variance
(`longRunVariance`), variance orthogonality of finite integer- and natural-lag linear combinations,
the over-differenced white-noise zero-long-run-variance cancellation phenomenon, and nontrivial
bi-infinite Rademacher and moving-average separation witnesses.

## Main declarations

- `ProbabilityTheory.IsWhiteNoise`: centered second-order white-noise sequence with constant
  innovation variance and vanishing off-diagonal lag covariances.
- `ProbabilityTheory.IsWhiteNoise.isWeaklyStationary`,
  `ProbabilityTheory.IsWhiteNoise.autocovariance_zero`,
  `ProbabilityTheory.IsWhiteNoise.autocovariance_of_ne_zero`,
  `ProbabilityTheory.IsWhiteNoise.summable_abs_autocovariance`,
  `ProbabilityTheory.IsWhiteNoise.longRunVariance_eq`: weak stationarity, exact lag autocovariance,
  absolute summability, and long-run variance of weak white noise.
- `ProbabilityTheory.IsWhiteNoise.variance_sum_int_lag`,
  `ProbabilityTheory.IsWhiteNoise.variance_fun_sum_int_lag`,
  `ProbabilityTheory.IsWhiteNoise.variance_sum_lag`,
  `ProbabilityTheory.IsWhiteNoise.variance_fun_sum_lag`: exact variance orthogonality for finite
  integer-lag and nonnegative-lag linear combinations.
- `ProbabilityTheory.IsWhiteNoise.isWeaklyStationary_sub_lag_one`,
  `ProbabilityTheory.IsWhiteNoise.longRunVariance_sub_lag_one_eq_zero`,
  `ProbabilityTheory.exists_nontrivial_pos_autocovariance_longRunVariance_eq_zero`: first-difference
  over-differenced white-noise autocovariance cancellation with vanishing long-run variance.
- `ProbabilityTheory.fairCoinMeasure`, `ProbabilityTheory.rademacherCoordProcess`,
  `ProbabilityTheory.maOneCoordProcess`, `ProbabilityTheory.isWhiteNoise_rademacherCoordProcess`,
  `ProbabilityTheory.isWeaklyStationary_maOneCoordProcess`,
  `ProbabilityTheory.not_isWhiteNoise_maOneCoordProcess`: nontrivial positive and negative
  separation witnesses on `ℤ → Bool`.

## References

* M. Karanasos, A. Paraskevopoulos, T. Magdalinos, A. Canepa, *A unified theory for ARMA models
  with varying coefficients: One solution fits all*, arXiv:2110.06168 (2021) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory
open scoped ProbabilityTheory ENNReal NNReal

namespace ProbabilityTheory

section WhiteNoiseDefs

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- A discrete-time real-valued stochastic process $\varepsilon : \mathbb{Z} \to \Omega \to
\mathbb{R}$ is weak white noise with innovation variance $\sigma^2$ under $\mu$ if every coordinate
belongs to $L^2(\mu)$, has zero expectation, has constant variance $\sigma^2$, and has zero
covariance across distinct time indices. -/
def IsWhiteNoise (ε : ℤ → Ω → ℝ) (σSq : ℝ) (μ : Measure Ω) : Prop :=
  (∀ t : ℤ, MemLp (ε t) 2 μ) ∧
    (∀ t : ℤ, ∫ ω, ε t ω ∂μ = 0) ∧
    (∀ t : ℤ, Var[ε t; μ] = σSq) ∧
    (∀ t s : ℤ, t ≠ s → cov[ε t, ε s; μ] = 0)

/-- Definitional equality for `IsWhiteNoise`. -/
lemma isWhiteNoise_def (ε : ℤ → Ω → ℝ) (σSq : ℝ) (μ : Measure Ω) :
    IsWhiteNoise ε σSq μ =
      ((∀ t : ℤ, MemLp (ε t) 2 μ) ∧
        (∀ t : ℤ, ∫ ω, ε t ω ∂μ = 0) ∧
        (∀ t : ℤ, Var[ε t; μ] = σSq) ∧
        (∀ t s : ℤ, t ≠ s → cov[ε t, ε s; μ] = 0)) :=
  rfl

/-- Unfolding equivalence characterizing `IsWhiteNoise`. -/
@[grind =]
lemma isWhiteNoise_iff {ε : ℤ → Ω → ℝ} {σSq : ℝ} {μ : Measure Ω} :
    IsWhiteNoise ε σSq μ ↔
      (∀ t : ℤ, MemLp (ε t) 2 μ) ∧
        (∀ t : ℤ, ∫ ω, ε t ω ∂μ = 0) ∧
        (∀ t : ℤ, Var[ε t; μ] = σSq) ∧
        (∀ t s : ℤ, t ≠ s → cov[ε t, ε s; μ] = 0) :=
  Iff.rfl

/-- Every coordinate of a weak white-noise process belongs to $L^2(\mu)$. -/
lemma IsWhiteNoise.memLp {ε : ℤ → Ω → ℝ} {σSq : ℝ} {μ : Measure Ω}
    (h : IsWhiteNoise ε σSq μ) (t : ℤ) :
    MemLp (ε t) 2 μ :=
  h.1 t

/-- Every coordinate of a weak white-noise process has expectation zero. -/
lemma IsWhiteNoise.integral_eq_zero {ε : ℤ → Ω → ℝ} {σSq : ℝ} {μ : Measure Ω}
    (h : IsWhiteNoise ε σSq μ) (t : ℤ) :
    ∫ ω, ε t ω ∂μ = 0 :=
  h.2.1 t

/-- Every coordinate of a weak white-noise process has variance $\sigma^2$. -/
lemma IsWhiteNoise.variance_eq {ε : ℤ → Ω → ℝ} {σSq : ℝ} {μ : Measure Ω}
    (h : IsWhiteNoise ε σSq μ) (t : ℤ) :
    Var[ε t; μ] = σSq :=
  h.2.2.1 t

/-- Distinct coordinates of a weak white-noise process are uncorrelated. -/
lemma IsWhiteNoise.cov_eq_zero {ε : ℤ → Ω → ℝ} {σSq : ℝ} {μ : Measure Ω}
    (h : IsWhiteNoise ε σSq μ) {t s : ℤ} (hts : t ≠ s) :
    cov[ε t, ε s; μ] = 0 :=
  h.2.2.2 t s hts

/-- The innovation variance $\sigma^2$ of any weak white-noise process is nonnegative. -/
theorem IsWhiteNoise.sigmaSq_nonneg {ε : ℤ → Ω → ℝ} {σSq : ℝ} {μ : Measure Ω}
    (h : IsWhiteNoise ε σSq μ) :
    0 ≤ σSq := by
  rw [← h.variance_eq 0]
  exact variance_nonneg (ε 0) μ

/-- On a probability space, every coordinate of a weak white-noise process has second moment
$\sigma^2$. -/
theorem IsWhiteNoise.integral_sq_eq {ε : ℤ → Ω → ℝ} {σSq : ℝ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (h : IsWhiteNoise ε σSq μ) (t : ℤ) :
    ∫ ω, (ε t ω) ^ 2 ∂μ = σSq := by
  have hv := variance_eq_sub (h.memLp t)
  rw [h.variance_eq t, h.integral_eq_zero t] at hv
  simpa only [Pi.pow_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero]
    using hv.symm

/-- On a probability space, distinct coordinates of a weak white-noise process are orthogonal in
$L^2(\mu)$. -/
theorem IsWhiteNoise.integral_mul_eq_zero {ε : ℤ → Ω → ℝ} {σSq : ℝ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (h : IsWhiteNoise ε σSq μ) {t s : ℤ} (hts : t ≠ s) :
    ∫ ω, ε t ω * ε s ω ∂μ = 0 := by
  have hc := covariance_eq_sub (h.memLp t) (h.memLp s)
  rw [h.cov_eq_zero hts, h.integral_eq_zero t, h.integral_eq_zero s, zero_mul, sub_zero] at hc
  simpa only [Pi.mul_apply] using hc.symm

/-- Every weak white-noise process is weakly stationary. -/
theorem IsWhiteNoise.isWeaklyStationary {ε : ℤ → Ω → ℝ} {σSq : ℝ} {μ : Measure Ω}
    (hε : IsWhiteNoise ε σSq μ) :
    IsWeaklyStationary ε μ := by
  rw [isWeaklyStationary_iff]
  refine ⟨hε.memLp, fun t ↦ ?_, fun t s ↦ ?_⟩
  · rw [hε.integral_eq_zero t, hε.integral_eq_zero 0]
  · by_cases hts : t = s
    · subst hts
      rw [sub_self, covariance_self (hε.memLp t).aemeasurable,
        covariance_self (hε.memLp 0).aemeasurable, hε.variance_eq t, hε.variance_eq 0]
    · rw [hε.cov_eq_zero hts, hε.cov_eq_zero (sub_ne_zero.mpr hts)]

/-- The lag-$0$ autocovariance of a weak white-noise process with innovation variance $\sigma^2$
equals $\sigma^2$. -/
theorem IsWhiteNoise.autocovariance_zero {ε : ℤ → Ω → ℝ} {σSq : ℝ} {μ : Measure Ω}
    (hε : IsWhiteNoise ε σSq μ) :
    autocovariance ε μ 0 = σSq := by
  rw [autocovariance_apply, covariance_self (hε.memLp 0).aemeasurable, hε.variance_eq 0]

/-- Every nonzero-lag autocovariance of a weak white-noise process vanishes. -/
theorem IsWhiteNoise.autocovariance_of_ne_zero {ε : ℤ → Ω → ℝ} {σSq : ℝ} {μ : Measure Ω}
    (hε : IsWhiteNoise ε σSq μ) {h : ℤ} (hh : h ≠ 0) :
    autocovariance ε μ h = 0 := by
  rw [autocovariance_apply, hε.cov_eq_zero hh]

/-- The autocovariance sequence of any weak white-noise process is absolutely summable over
$\mathbb{Z}$. -/
theorem IsWhiteNoise.summable_abs_autocovariance {ε : ℤ → Ω → ℝ} {σSq : ℝ} {μ : Measure Ω}
    (hε : IsWhiteNoise ε σSq μ) :
    Summable (fun h : ℤ ↦ |autocovariance ε μ h|) := by
  refine summable_of_ne_finset_zero (s := {0}) fun h hh ↦ ?_
  rw [hε.autocovariance_of_ne_zero (fun h0 ↦ hh (Finset.mem_singleton.mpr h0)), abs_zero]

/-- The long-run variance of a weak white-noise process with innovation variance $\sigma^2$ equals
$\sigma^2$. -/
theorem IsWhiteNoise.longRunVariance_eq {ε : ℤ → Ω → ℝ} {σSq : ℝ} {μ : Measure Ω}
    (hε : IsWhiteNoise ε σSq μ) :
    longRunVariance ε μ = σSq := by
  rw [longRunVariance_def, tsum_eq_single 0 (fun h hh ↦ hε.autocovariance_of_ne_zero hh),
    hε.autocovariance_zero]

/-- Variance orthogonality for a finite integer-lag linear combination of white-noise innovations
on a finite measure space. -/
theorem IsWhiteNoise.variance_sum_int_lag {ε : ℤ → Ω → ℝ} {σSq : ℝ} {μ : Measure Ω}
    [IsFiniteMeasure μ] (h : IsWhiteNoise ε σSq μ) (s : Finset ℤ) (c : ℤ → ℝ) (t : ℤ) :
    Var[∑ j ∈ s, fun ω ↦ c j * ε (t - j) ω; μ] = σSq * ∑ j ∈ s, (c j) ^ 2 := by
  rw [variance_sum' (fun (j : ℤ) _ ↦ (h.memLp (t - j)).const_mul (c j))]
  have hrow : ∀ i ∈ s,
      (∑ j ∈ s, cov[fun ω ↦ c i * ε (t - i) ω, fun ω ↦ c j * ε (t - j) ω; μ]) =
        (c i) ^ 2 * σSq := by
    intro i hi
    rw [Finset.sum_eq_single i]
    · rw [covariance_self ((h.memLp (t - i)).const_mul (c i)).aemeasurable,
        variance_const_mul, h.variance_eq]
    · intro j _ hji
      rw [covariance_const_mul_left, covariance_const_mul_right,
        h.cov_eq_zero (fun hsub ↦ hji (by omega))]
      ring
    · intro his
      exact absurd hi his
  rw [Finset.sum_congr rfl hrow, ← Finset.sum_mul, mul_comm]

/-- Pointwise-sum form of variance orthogonality for finite integer-lag linear combinations of
white-noise innovations on a finite measure space. -/
theorem IsWhiteNoise.variance_fun_sum_int_lag {ε : ℤ → Ω → ℝ} {σSq : ℝ} {μ : Measure Ω}
    [IsFiniteMeasure μ] (h : IsWhiteNoise ε σSq μ) (s : Finset ℤ) (c : ℤ → ℝ) (t : ℤ) :
    Var[fun ω ↦ ∑ j ∈ s, c j * ε (t - j) ω; μ] = σSq * ∑ j ∈ s, (c j) ^ 2 := by
  have heq : (fun ω ↦ ∑ j ∈ s, c j * ε (t - j) ω) =
      ∑ j ∈ s, fun ω ↦ c j * ε (t - j) ω := by
    ext ω
    simp only [Finset.sum_apply]
  rw [heq, h.variance_sum_int_lag]

/-- Variance orthogonality for a finite linear combination of lagged white-noise innovations on a
finite measure space. -/
theorem IsWhiteNoise.variance_sum_lag {ε : ℤ → Ω → ℝ} {σSq : ℝ} {μ : Measure Ω}
    [IsFiniteMeasure μ] (h : IsWhiteNoise ε σSq μ) (c : ℕ → ℝ) (s : Finset ℕ) (t : ℤ) :
    Var[∑ j ∈ s, fun ω ↦ c j * ε (t - (j : ℤ)) ω; μ] = σSq * ∑ j ∈ s, (c j) ^ 2 := by
  simpa only [Finset.sum_map, Nat.castEmbedding_apply, Int.natAbs_natCast] using
    h.variance_sum_int_lag (s.map Nat.castEmbedding) (fun k ↦ c k.natAbs) t

/-- Pointwise-sum form of variance orthogonality for finite linear combinations of lagged
white-noise innovations on a finite measure space. -/
theorem IsWhiteNoise.variance_fun_sum_lag {ε : ℤ → Ω → ℝ} {σSq : ℝ} {μ : Measure Ω}
    [IsFiniteMeasure μ] (h : IsWhiteNoise ε σSq μ) (c : ℕ → ℝ) (s : Finset ℕ) (t : ℤ) :
    Var[fun ω ↦ ∑ j ∈ s, c j * ε (t - (j : ℤ)) ω; μ] = σSq * ∑ j ∈ s, (c j) ^ 2 := by
  have heq : (fun ω ↦ ∑ j ∈ s, c j * ε (t - (j : ℤ)) ω) =
      ∑ j ∈ s, fun ω ↦ c j * ε (t - (j : ℤ)) ω := by
    ext ω
    simp only [Finset.sum_apply]
  rw [heq, h.variance_sum_lag]

private lemma IsWhiteNoise.cov_add_mul_lag_one {ε : ℤ → Ω → ℝ} {σSq : ℝ} {μ : Measure Ω}
    [IsFiniteMeasure μ] (hε : IsWhiteNoise ε σSq μ) (a : ℝ) (t s : ℤ) :
    cov[fun ω ↦ ε t ω + a * ε (t - 1) ω, fun ω ↦ ε s ω + a * ε (s - 1) ω; μ] =
      (1 + a ^ 2) * autocovariance ε μ (t - s) +
        a * autocovariance ε μ (t - s + 1) +
        a * autocovariance ε μ (t - s - 1) := by
  have hstat := hε.isWeaklyStationary
  have hL (k : ℤ) : MemLp (fun ω ↦ a * ε k ω) 2 μ := (hε.memLp k).const_mul a
  have heqL : (fun ω ↦ ε t ω + a * ε (t - 1) ω) = ε t + fun ω ↦ a * ε (t - 1) ω := rfl
  have heqR : (fun ω ↦ ε s ω + a * ε (s - 1) ω) = ε s + fun ω ↦ a * ε (s - 1) ω := rfl
  rw [heqL, heqR,
    covariance_add_left (hε.memLp t) (hL (t - 1)) ((hε.memLp s).add (hL (s - 1))),
    covariance_add_right (hε.memLp t) (hε.memLp s) (hL (s - 1)),
    covariance_add_right (hL (t - 1)) (hε.memLp s) (hL (s - 1)),
    covariance_const_mul_right, covariance_const_mul_left,
    covariance_const_mul_left, covariance_const_mul_right,
    hstat.cov_eq_autocovariance t s,
    hstat.cov_eq_autocovariance t (s - 1),
    hstat.cov_eq_autocovariance (t - 1) s,
    hstat.cov_eq_autocovariance (t - 1) (s - 1)]
  have h1 : t - (s - 1) = t - s + 1 := by omega
  have h2 : t - 1 - s = t - s - 1 := by omega
  have h3 : t - 1 - (s - 1) = t - s := by omega
  rw [h1, h2, h3]
  ring

private lemma IsWhiteNoise.isWeaklyStationary_add_mul_lag_one {ε : ℤ → Ω → ℝ} {σSq : ℝ}
    {μ : Measure Ω} [IsFiniteMeasure μ] (hε : IsWhiteNoise ε σSq μ) (a : ℝ) :
    IsWeaklyStationary (fun t ω ↦ ε t ω + a * ε (t - 1) ω) μ := by
  rw [isWeaklyStationary_iff]
  have hmean : ∀ t : ℤ, ∫ ω, (ε t ω + a * ε (t - 1) ω) ∂μ = 0 := by
    intro t
    rw [integral_add ((hε.memLp t).integrable one_le_two)
      (((hε.memLp (t - 1)).const_mul a).integrable one_le_two),
      integral_const_mul, hε.integral_eq_zero t, hε.integral_eq_zero (t - 1)]
    ring
  refine ⟨fun t ↦ (hε.memLp t).add ((hε.memLp (t - 1)).const_mul a),
    fun t ↦ by rw [hmean t, hmean 0], fun t s ↦ ?_⟩
  rw [hε.cov_add_mul_lag_one a t s, hε.cov_add_mul_lag_one a (t - s) 0, sub_zero]

private lemma fun_sub_lag_one_eq (ε : ℤ → Ω → ℝ) :
    (fun t ω ↦ ε t ω - ε (t - 1) ω) = fun t ω ↦ ε t ω + (-1 : ℝ) * ε (t - 1) ω := by
  ext t ω
  ring

/-- On a finite measure space, the first-difference process $X_t = \varepsilon_t -
\varepsilon_{t-1}$ of a weak white-noise sequence is weakly stationary. -/
theorem IsWhiteNoise.isWeaklyStationary_sub_lag_one {ε : ℤ → Ω → ℝ} {σSq : ℝ} {μ : Measure Ω}
    [IsFiniteMeasure μ] (hε : IsWhiteNoise ε σSq μ) :
    IsWeaklyStationary (fun t ω ↦ ε t ω - ε (t - 1) ω) μ := by
  rw [fun_sub_lag_one_eq]
  exact hε.isWeaklyStationary_add_mul_lag_one (-1)

/-- On a finite measure space, the lag-$0$ autocovariance of the first-difference process
$X_t = \varepsilon_t - \varepsilon_{t-1}$ of weak white noise with variance $\sigma^2$ equals
$2 \sigma^2$. -/
theorem IsWhiteNoise.autocovariance_sub_lag_one_zero {ε : ℤ → Ω → ℝ} {σSq : ℝ} {μ : Measure Ω}
    [IsFiniteMeasure μ] (hε : IsWhiteNoise ε σSq μ) :
    autocovariance (fun t ω ↦ ε t ω - ε (t - 1) ω) μ 0 = 2 * σSq := by
  rw [fun_sub_lag_one_eq, autocovariance_apply, hε.cov_add_mul_lag_one (-1) 0 0, sub_self,
    zero_add, zero_sub, hε.autocovariance_zero,
    hε.autocovariance_of_ne_zero (by decide : (1 : ℤ) ≠ 0),
    hε.autocovariance_of_ne_zero (by decide : (-1 : ℤ) ≠ 0)]
  ring

/-- On a finite measure space, the lag-$1$ autocovariance of the first-difference process
$X_t = \varepsilon_t - \varepsilon_{t-1}$ of weak white noise with variance $\sigma^2$ equals
$-\sigma^2$. -/
theorem IsWhiteNoise.autocovariance_sub_lag_one_one {ε : ℤ → Ω → ℝ} {σSq : ℝ} {μ : Measure Ω}
    [IsFiniteMeasure μ] (hε : IsWhiteNoise ε σSq μ) :
    autocovariance (fun t ω ↦ ε t ω - ε (t - 1) ω) μ 1 = -σSq := by
  rw [fun_sub_lag_one_eq, autocovariance_apply, hε.cov_add_mul_lag_one (-1) 1 0, sub_zero,
    sub_self, hε.autocovariance_of_ne_zero (by decide : (1 : ℤ) ≠ 0),
    hε.autocovariance_of_ne_zero (by decide : (1 + 1 : ℤ) ≠ 0), hε.autocovariance_zero]
  ring

/-- On a finite measure space, the lag-$(-1)$ autocovariance of the first-difference process
$X_t = \varepsilon_t - \varepsilon_{t-1}$ of weak white noise with variance $\sigma^2$ equals
$-\sigma^2$. -/
theorem IsWhiteNoise.autocovariance_sub_lag_one_neg_one {ε : ℤ → Ω → ℝ} {σSq : ℝ} {μ : Measure Ω}
    [IsFiniteMeasure μ] (hε : IsWhiteNoise ε σSq μ) :
    autocovariance (fun t ω ↦ ε t ω - ε (t - 1) ω) μ (-1) = -σSq := by
  rw [hε.isWeaklyStationary_sub_lag_one.autocovariance_neg 1, hε.autocovariance_sub_lag_one_one]

/-- On a finite measure space, all autocovariances at lags $|h| \ge 2$ of the first-difference
process $X_t = \varepsilon_t - \varepsilon_{t-1}$ of weak white noise vanish. -/
theorem IsWhiteNoise.autocovariance_sub_lag_one_of_two_le_natAbs {ε : ℤ → Ω → ℝ} {σSq : ℝ}
    {μ : Measure Ω} [IsFiniteMeasure μ] (hε : IsWhiteNoise ε σSq μ) {h : ℤ}
    (hh : 2 ≤ h.natAbs) :
    autocovariance (fun t ω ↦ ε t ω - ε (t - 1) ω) μ h = 0 := by
  rw [fun_sub_lag_one_eq, autocovariance_apply, hε.cov_add_mul_lag_one (-1) h 0, sub_zero,
    hε.autocovariance_of_ne_zero (by omega),
    hε.autocovariance_of_ne_zero (by omega),
    hε.autocovariance_of_ne_zero (by omega)]
  ring

/-- On a finite measure space, the autocovariance sequence of the first-difference process
$X_t = \varepsilon_t - \varepsilon_{t-1}$ of weak white noise is absolutely summable over
$\mathbb{Z}$. -/
theorem IsWhiteNoise.summable_abs_autocovariance_sub_lag_one {ε : ℤ → Ω → ℝ} {σSq : ℝ}
    {μ : Measure Ω} [IsFiniteMeasure μ] (hε : IsWhiteNoise ε σSq μ) :
    Summable (fun h : ℤ ↦ |autocovariance (fun t ω ↦ ε t ω - ε (t - 1) ω) μ h|) := by
  refine summable_of_ne_finset_zero (s := Finset.Icc (-1 : ℤ) 1) fun h hh ↦ ?_
  rw [hε.autocovariance_sub_lag_one_of_two_le_natAbs
    (by simp only [Finset.mem_Icc] at hh; omega), abs_zero]

/-- On a finite measure space, the over-differenced white-noise process
$X_t = \varepsilon_t - \varepsilon_{t-1}$ has vanishing long-run variance
$\sum_{h \in \mathbb{Z}} \gamma_X(h) = 0$. -/
theorem IsWhiteNoise.longRunVariance_sub_lag_one_eq_zero {ε : ℤ → Ω → ℝ} {σSq : ℝ} {μ : Measure Ω}
    [IsFiniteMeasure μ] (hε : IsWhiteNoise ε σSq μ) :
    longRunVariance (fun t ω ↦ ε t ω - ε (t - 1) ω) μ = 0 := by
  rw [longRunVariance_def,
    tsum_eq_sum (s := Finset.Icc (-1 : ℤ) 1) fun h hh ↦
      hε.autocovariance_sub_lag_one_of_two_le_natAbs
        (by simp only [Finset.mem_Icc] at hh; omega)]
  have hset : Finset.Icc (-1 : ℤ) 1 = {-1, 0, 1} := by decide
  rw [hset, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    hε.autocovariance_sub_lag_one_neg_one, hε.autocovariance_sub_lag_one_zero,
    hε.autocovariance_sub_lag_one_one]
  ring

end WhiteNoiseDefs

section WhiteNoiseWitnesses

/-- The fair-coin probability measure on `Bool` assigning probability $1/2$ to `true` and $1/2$ to
`false`. -/
noncomputable def fairCoinMeasure : Measure Bool :=
  bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩

/-- Definitional equality for `fairCoinMeasure`. -/
lemma fairCoinMeasure_def :
    fairCoinMeasure = bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩ :=
  rfl

/-- `fairCoinMeasure` is a probability measure on `Bool`. -/
instance instIsProbabilityMeasureFairCoinMeasure : IsProbabilityMeasure fairCoinMeasure := by
  rw [fairCoinMeasure_def]
  infer_instance

/-- The infinite product of `fairCoinMeasure` over `ℤ` is a probability measure on `ℤ → Bool`. -/
instance instIsProbabilityMeasureInfinitePiFairCoinMeasure :
    IsProbabilityMeasure (Measure.infinitePi (Function.const ℤ fairCoinMeasure)) := by
  change IsProbabilityMeasure (Measure.infinitePi (fun _ : ℤ ↦ fairCoinMeasure))
  infer_instance

/-- Integration against `fairCoinMeasure` averages the values at `true` and `false`. -/
@[simp, grind =]
lemma integral_fairCoinMeasure (f : Bool → ℝ) :
    ∫ b, f b ∂fairCoinMeasure = (1 / 2 : ℝ) * f true + (1 / 2 : ℝ) * f false := by
  rw [fairCoinMeasure_def, integral_bernoulliMeasure]
  norm_num

/-- Coordinate Rademacher process $\varepsilon_t(\omega) = \pm 1$ on $\Omega = \mathbb{Z} \to
\mathrm{Bool}$. -/
def rademacherCoordProcess (t : ℤ) (ω : ℤ → Bool) : ℝ :=
  if ω t then 1 else -1

/-- Definitional equality for `rademacherCoordProcess`. -/
lemma rademacherCoordProcess_def :
    rademacherCoordProcess = fun (t : ℤ) (ω : ℤ → Bool) ↦ if ω t then (1 : ℝ) else -1 :=
  rfl

/-- Pointwise evaluation of `rademacherCoordProcess`. -/
@[simp, grind =]
lemma rademacherCoordProcess_apply (t : ℤ) (ω : ℤ → Bool) :
    rademacherCoordProcess t ω = if ω t then 1 else -1 :=
  rfl

/-- First-order moving-average process $X_t(\omega) = \varepsilon_t(\omega) +
\varepsilon_{t-1}(\omega)$ constructed from `rademacherCoordProcess` on $\mathbb{Z} \to
\mathrm{Bool}$. -/
def maOneCoordProcess (t : ℤ) (ω : ℤ → Bool) : ℝ :=
  rademacherCoordProcess t ω + rademacherCoordProcess (t - 1) ω

/-- Definitional equality for `maOneCoordProcess`. -/
lemma maOneCoordProcess_def :
    maOneCoordProcess = fun t ω ↦
      rademacherCoordProcess t ω + rademacherCoordProcess (t - 1) ω :=
  rfl

/-- Pointwise evaluation of `maOneCoordProcess`. -/
@[simp, grind =]
lemma maOneCoordProcess_apply (t : ℤ) (ω : ℤ → Bool) :
    maOneCoordProcess t ω = rademacherCoordProcess t ω + rademacherCoordProcess (t - 1) ω :=
  rfl

private lemma maOneCoordProcess_eq_add_one_mul :
    maOneCoordProcess =
      fun t ω ↦ rademacherCoordProcess t ω + (1 : ℝ) * rademacherCoordProcess (t - 1) ω := by
  ext t ω
  simp only [maOneCoordProcess_apply, one_mul]

/-- The Rademacher coordinate process on $\mathbb{Z} \to \mathrm{Bool}$ under the infinite product
of `fairCoinMeasure` is weak white noise with unit variance $\sigma^2 = 1$. -/
theorem isWhiteNoise_rademacherCoordProcess :
    IsWhiteNoise rademacherCoordProcess 1
      (Measure.infinitePi (Function.const ℤ fairCoinMeasure)) := by
  let μ : Measure (ℤ → Bool) := Measure.infinitePi (fun _ : ℤ ↦ fairCoinMeasure)
  let φ : Bool → ℝ := fun b ↦ if b then 1 else -1
  have hφ : Measurable φ := Measurable.of_discrete
  have hmeas : ∀ t : ℤ, Measurable (rademacherCoordProcess t) := fun t ↦
    hφ.comp (measurable_pi_apply t)
  have hL2 : ∀ t : ℤ, MemLp (rademacherCoordProcess t) 2 μ := by
    intro t
    refine MemLp.of_bound (hmeas t).aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, rademacherCoordProcess_apply]
    cases ω t <;> norm_num
  have hmean : ∀ t : ℤ, ∫ ω, rademacherCoordProcess t ω ∂μ = 0 := by
    intro t
    have hmap : μ.map (fun ω : ℤ → Bool ↦ ω t) = fairCoinMeasure :=
      Measure.infinitePi_map_eval (fun _ : ℤ ↦ fairCoinMeasure) t
    have hint : ∫ ω, φ (ω t) ∂μ = ∫ b, φ b ∂fairCoinMeasure := by
      rw [← hmap, integral_map (measurable_pi_apply t).aemeasurable hφ.aestronglyMeasurable]
    have hval : ∫ b, φ b ∂fairCoinMeasure = 0 := by
      rw [integral_fairCoinMeasure]
      simp only [φ]
      norm_num
    simpa only [φ, rademacherCoordProcess_apply] using hint.trans hval
  have hvar : ∀ t : ℤ, Var[rademacherCoordProcess t; μ] = 1 := by
    intro t
    rw [variance_eq_sub (hL2 t), hmean t]
    have hsq : (fun ω : ℤ → Bool ↦ (rademacherCoordProcess t ω) ^ 2) = fun _ ↦ (1 : ℝ) := by
      ext ω
      rw [rademacherCoordProcess_apply]
      cases ω t <;> norm_num
    simp only [Pi.pow_apply, hsq, integral_const, probReal_univ, smul_eq_mul, mul_one,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero]
  have hind : iIndepFun rademacherCoordProcess μ :=
    iIndepFun_infinitePi (P := fun _ : ℤ ↦ fairCoinMeasure)
      (X := fun _ : ℤ ↦ φ) (fun _ ↦ hφ)
  exact ⟨hL2, hmean, hvar, fun t s hts ↦ (hind.indepFun hts).covariance_eq_zero (hL2 t) (hL2 s)⟩

/-- Positive separation witness on a nontrivial sample space: $\mathbb{Z} \to \mathrm{Bool}$ is
nontrivial and `rademacherCoordProcess` is weak white noise with variance $1$ under the infinite
fair-coin product measure. -/
theorem nontrivial_and_isWhiteNoise_rademacherCoordProcess :
    Nontrivial (ℤ → Bool) ∧
      IsWhiteNoise rademacherCoordProcess 1
        (Measure.infinitePi (Function.const ℤ fairCoinMeasure)) :=
  ⟨inferInstance, isWhiteNoise_rademacherCoordProcess⟩

/-- Every coordinate of `maOneCoordProcess` has zero expectation under the infinite fair-coin
product measure. -/
theorem integral_maOneCoordProcess (t : ℤ) :
    ∫ ω, maOneCoordProcess t ω ∂Measure.infinitePi (Function.const ℤ fairCoinMeasure) = 0 := by
  have hε := isWhiteNoise_rademacherCoordProcess
  simp_rw [maOneCoordProcess_apply]
  rw [integral_add ((hε.memLp t).integrable one_le_two)
    ((hε.memLp (t - 1)).integrable one_le_two),
    hε.integral_eq_zero t, hε.integral_eq_zero (t - 1), add_zero]

/-- The first-order moving-average coordinate process `maOneCoordProcess` is weakly stationary
under the infinite fair-coin product measure. -/
theorem isWeaklyStationary_maOneCoordProcess :
    IsWeaklyStationary maOneCoordProcess
      (Measure.infinitePi (Function.const ℤ fairCoinMeasure)) := by
  rw [maOneCoordProcess_eq_add_one_mul]
  exact isWhiteNoise_rademacherCoordProcess.isWeaklyStationary_add_mul_lag_one 1

/-- Every coordinate of `maOneCoordProcess` has variance $2$ under the infinite fair-coin product
measure. -/
theorem variance_maOneCoordProcess (t : ℤ) :
    Var[maOneCoordProcess t; Measure.infinitePi (Function.const ℤ fairCoinMeasure)] = 2 := by
  have hε := isWhiteNoise_rademacherCoordProcess
  rw [← isWeaklyStationary_maOneCoordProcess.autocovariance_zero_eq_variance t,
    maOneCoordProcess_eq_add_one_mul, autocovariance_apply,
    hε.cov_add_mul_lag_one 1 0 0, sub_self, zero_add, zero_sub, hε.autocovariance_zero,
    hε.autocovariance_of_ne_zero (by decide : (1 : ℤ) ≠ 0),
    hε.autocovariance_of_ne_zero (by decide : (-1 : ℤ) ≠ 0)]
  ring

/-- The moving-average `MA(1)` coordinate process $X_t = \varepsilon_t + \varepsilon_{t-1}$ has
nonzero lag-$1$ autocovariance $\mathrm{Cov}(X_1, X_0) = 1$ under the infinite fair-coin product
measure. -/
theorem cov_maOneCoordProcess_one_zero :
    cov[maOneCoordProcess 1, maOneCoordProcess 0;
      Measure.infinitePi (Function.const ℤ fairCoinMeasure)] = 1 := by
  have hε := isWhiteNoise_rademacherCoordProcess
  rw [maOneCoordProcess_eq_add_one_mul, hε.cov_add_mul_lag_one 1 1 0, sub_zero, sub_self,
    hε.autocovariance_of_ne_zero (by decide : (1 : ℤ) ≠ 0),
    hε.autocovariance_of_ne_zero (by decide : (1 + 1 : ℤ) ≠ 0), hε.autocovariance_zero]
  ring

/-- Negative separation witness: the `MA(1)` process $X_t = \varepsilon_t + \varepsilon_{t-1}$ on
$\mathbb{Z} \to \mathrm{Bool}$ is not weak white noise for any candidate variance $\sigma^2$. -/
theorem not_isWhiteNoise_maOneCoordProcess (σSq : ℝ) :
    ¬ IsWhiteNoise maOneCoordProcess σSq
        (Measure.infinitePi (Function.const ℤ fairCoinMeasure)) := by
  intro hX
  have h0 := hX.cov_eq_zero (by decide : (1 : ℤ) ≠ 0)
  rw [cov_maOneCoordProcess_one_zero] at h0
  exact one_ne_zero h0

/-- Existential positive witness for `IsWhiteNoise` on a nontrivial probability space. -/
theorem exists_nontrivial_isWhiteNoise :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (μ : @Measure Ω mΩ) (ε : ℤ → Ω → ℝ),
      Nontrivial Ω ∧ @IsProbabilityMeasure Ω mΩ μ ∧ IsWhiteNoise ε 1 μ :=
  ⟨ℤ → Bool, inferInstance, Measure.infinitePi (Function.const ℤ fairCoinMeasure),
    rademacherCoordProcess, inferInstance, inferInstance, isWhiteNoise_rademacherCoordProcess⟩

/-- Existential negative witness for `IsWhiteNoise`: a centered, weakly stationary process on a
nontrivial probability space with constant variance $2$ and lag-$1$ covariance $1$ that fails
`IsWhiteNoise` for every $\sigma^2 \in \mathbb{R}$. -/
theorem exists_nontrivial_not_isWhiteNoise :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (μ : @Measure Ω mΩ) (X : ℤ → Ω → ℝ),
      Nontrivial Ω ∧ @IsProbabilityMeasure Ω mΩ μ ∧
        IsWeaklyStationary X μ ∧ (∀ t : ℤ, ∫ ω, X t ω ∂μ = 0) ∧
        (∀ t : ℤ, Var[X t; μ] = 2) ∧ cov[X 1, X 0; μ] = 1 ∧
        ∀ σSq : ℝ, ¬ IsWhiteNoise X σSq μ :=
  ⟨ℤ → Bool, inferInstance, Measure.infinitePi (Function.const ℤ fairCoinMeasure),
    maOneCoordProcess, inferInstance, inferInstance, isWeaklyStationary_maOneCoordProcess,
    integral_maOneCoordProcess, variance_maOneCoordProcess, cov_maOneCoordProcess_one_zero,
    not_isWhiteNoise_maOneCoordProcess⟩

/-- Cancellation witness on a nontrivial probability space: an over-differenced white-noise
process $X_t = \varepsilon_t - \varepsilon_{t-1}$ that is weakly stationary with strictly
positive lag-$0$ autocovariance $\gamma_X(0) = 2$ and absolutely summable autocovariance
sequence, yet has vanishing long-run variance $\sum_{h \in \mathbb{Z}} \gamma_X(h) = 0$. -/
theorem exists_nontrivial_pos_autocovariance_longRunVariance_eq_zero :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (μ : @Measure Ω mΩ) (X : ℤ → Ω → ℝ),
      Nontrivial Ω ∧ @IsProbabilityMeasure Ω mΩ μ ∧
        IsWeaklyStationary X μ ∧ autocovariance X μ 0 = 2 ∧
        Summable (fun h : ℤ ↦ |autocovariance X μ h|) ∧
        longRunVariance X μ = 0 := by
  have hε := isWhiteNoise_rademacherCoordProcess
  refine ⟨ℤ → Bool, inferInstance, Measure.infinitePi (Function.const ℤ fairCoinMeasure),
    fun t ω ↦ rademacherCoordProcess t ω - rademacherCoordProcess (t - 1) ω,
    inferInstance, inferInstance, hε.isWeaklyStationary_sub_lag_one, ?_,
    hε.summable_abs_autocovariance_sub_lag_one, hε.longRunVariance_sub_lag_one_eq_zero⟩
  rw [hε.autocovariance_sub_lag_one_zero, mul_one]

end WhiteNoiseWitnesses

end ProbabilityTheory
