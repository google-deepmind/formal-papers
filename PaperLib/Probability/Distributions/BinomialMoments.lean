module

public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Moments.Basic
public import Mathlib.Probability.Moments.Variance

import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.MeanInequalities

/-!
# Raw Moments of Binomial Distributions and Ahle's Bound

This module develops raw-moment identities, convexity lower bounds, and sharp non-asymptotic
polynomial upper bounds for the binomial distribution `Bin(n, p)` (`ProbabilityTheory.binomial`)
and its real-cast pushforward `Bin(ℝ, n, p)`:

1. **Size-bias expectation and raw-moment recurrence**:
   multiplying an observable `f : ℕ → ℝ` by the count `k` shifts `Bin(n + 1, p)` to `(n + 1) * p`
   times the shifted expectation of `f (k + 1)` under `Bin(n, p)`
   (`ProbabilityTheory.integral_mul_binomial`), yielding the degree-stepping recurrence
   `∫ k, (k : ℝ) ^ (ℓ + 1) ∂Bin(n + 1, p) = (n + 1) * p * ∫ k, ((k : ℝ) + 1) ^ ℓ ∂Bin(n, p)`
   (`ProbabilityTheory.integral_pow_succ_binomial`).
2. **Exact low-order raw moments and variance**:
   closed forms for the zeroth, first, and second raw moments together with the variance on `ℕ`
   (`ProbabilityTheory.integral_pow_zero_binomial`, `ProbabilityTheory.integral_id_binomial`,
   `ProbabilityTheory.integral_sq_binomial`, `ProbabilityTheory.variance_natCast_binomial`).
3. **Jensen lower bound and strict convexity gap**:
   `((n : ℝ) * (p : ℝ)) ^ ℓ ≤ ∫ k, (k : ℝ) ^ ℓ ∂Bin(n, p)` for all `n, ℓ : ℕ` and
   `p : unitInterval` (`ProbabilityTheory.pow_mean_le_integral_pow_binomial`), with strict
   inequality whenever `1 ≤ n`, `2 ≤ ℓ`, and `0 < (p : ℝ) < 1`
   (`ProbabilityTheory.pow_mean_lt_integral_pow_binomial`).
4. **Ahle's sharp raw-moment upper bound and relative tightness sandwich**:
   following Thomas D. Ahle (2022), *"Sharp and simple bounds for the raw moments of the binomial
   and Poisson distributions"*, *Statistics & Probability Letters* 182, 109306,
   `∫ k, (k : ℝ) ^ ℓ ∂Bin(n, p) ≤ ((n : ℝ) * (p : ℝ) + (ℓ : ℝ) / 2) ^ ℓ`
   (`ProbabilityTheory.integral_pow_binomial_le_add_half_pow`), together with cast-law and
   `HasLaw`/`moment` forms (`ProbabilityTheory.integral_pow_map_cast_binomial_le_add_half_pow`,
   `ProbabilityTheory.integral_pow_le_add_half_pow_of_hasLaw_binomial`,
   `ProbabilityTheory.moment_le_add_half_pow_of_hasLaw_binomial`), the normalized ratio sandwich
   on `[1, (1 + ℓ / (2 n p)) ^ ℓ]` (`ProbabilityTheory.div_pow_mean_integral_pow_binomial_mem_Icc`),
   and a concrete cubic-moment witness on `Bin(4, 1 / 2)`
   (`ProbabilityTheory.binomial_four_one_half_cubic_moment_bounds`).

## Main declarations

- `ProbabilityTheory.integral_mul_binomial`, `ProbabilityTheory.integral_pow_succ_binomial`:
  count size-bias expectation identity and raw-moment recurrence on `Bin(n + 1, p)`.
- `ProbabilityTheory.integral_pow_zero_binomial`, `ProbabilityTheory.integral_id_binomial`,
  `ProbabilityTheory.integral_sq_binomial`, `ProbabilityTheory.variance_natCast_binomial`:
  exact low-order raw moments and variance of `Bin(n, p)`.
- `ProbabilityTheory.pow_mean_le_integral_pow_binomial`,
  `ProbabilityTheory.pow_mean_lt_integral_pow_binomial`:
  non-strict and strict Jensen lower bounds on binomial raw moments.
- `ProbabilityTheory.integral_pow_binomial_le_add_half_pow`,
  `ProbabilityTheory.integral_pow_map_cast_binomial_le_add_half_pow`,
  `ProbabilityTheory.integral_pow_le_add_half_pow_of_hasLaw_binomial`,
  `ProbabilityTheory.moment_le_add_half_pow_of_hasLaw_binomial`,
  `ProbabilityTheory.div_pow_mean_integral_pow_binomial_mem_Icc`,
  `ProbabilityTheory.binomial_four_one_half_cubic_moment_bounds`:
  Ahle's raw-moment upper bound, `HasLaw` transfers, relative tightness sandwich, and concrete
  cubic-moment benchmark.

## References

* Sujin Kook, Won-Yong Shin, Seong-Lyun Kim, Seung-Woo Ko, *Energy-Efficient Edge Learning via
  Joint Data Deepening-and-Prefetching*, arXiv:2402.11925 (2024) (source licensed under CC0
  1.0).
-/

public section

open MeasureTheory
open scoped unitInterval Finset

namespace ProbabilityTheory

/-! ### Finite binomial weight helpers -/

/-- Point mass weight `(n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k)` of `Bin(n, p)` at `k`. -/
private def binomialWeight (n : ℕ) (p : unitInterval) (k : ℕ) : ℝ :=
  (n.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - k)

private lemma binomialWeight_nonneg (n : ℕ) (p : unitInterval) (k : ℕ) :
    0 ≤ binomialWeight n p k :=
  binomial_nonneg

private lemma integral_binomial_eq_sum_weight (n : ℕ) (p : unitInterval) (f : ℕ → ℝ) :
    ∫ k : ℕ, f k ∂Bin(n, p) = ∑ k ∈ Finset.Iic n, binomialWeight n p k * f k := by
  rw [integral_binomial]
  rfl

private lemma sum_binomialWeight (n : ℕ) (p : unitInterval) :
    ∑ k ∈ Finset.Iic n, binomialWeight n p k = 1 := by
  have h := integral_binomial_eq_sum_weight n p (fun _ ↦ (1 : ℝ))
  simp only [integral_const, probReal_univ, smul_eq_mul, mul_one] at h
  exact h.symm

/-! ### Size-bias expectation and raw-moment recurrence -/

/-- **Count size-bias expectation identity for `Bin(n + 1, p)`**: multiplying an observable
`f : ℕ → ℝ` by `(k : ℝ)` under `Bin(n + 1, p)` equals `(n + 1) * p` times the expectation of the
shifted observable `k ↦ f (k + 1)` under `Bin(n, p)`. -/
theorem integral_mul_binomial (n : ℕ) (p : unitInterval) (f : ℕ → ℝ) :
    ∫ k : ℕ, (k : ℝ) * f k ∂Bin(n + 1, p) =
      ((n + 1 : ℕ) : ℝ) * (p : ℝ) * ∫ k : ℕ, f (k + 1) ∂Bin(n, p) := by
  rw [integral_binomial_eq_sum_weight, integral_binomial_eq_sum_weight,
    ← Nat.range_succ_eq_Iic, ← Nat.range_succ_eq_Iic, Finset.sum_range_succ', Finset.mul_sum]
  simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hchoose :
      ((n + 1).choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) =
        ((n + 1 : ℕ) : ℝ) * (n.choose k : ℝ) := by
    exact_mod_cast (Nat.add_one_mul_choose_eq n k).symm
  dsimp only [binomialWeight]
  rw [Nat.succ_sub_succ_eq_sub, pow_succ]
  calc
    ((n + 1).choose (k + 1) : ℝ) * ((p : ℝ) ^ k * (p : ℝ)) *
        (1 - (p : ℝ)) ^ (n - k) * (((k + 1 : ℕ) : ℝ) * f (k + 1))
      = (((n + 1).choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ)) *
          ((p : ℝ) * ((p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - k) * f (k + 1))) := by ring
    _ = (((n + 1 : ℕ) : ℝ) * (n.choose k : ℝ)) *
          ((p : ℝ) * ((p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - k) * f (k + 1))) := by rw [hchoose]
    _ = ((n + 1 : ℕ) : ℝ) * (p : ℝ) *
          ((n.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - k) * f (k + 1)) := by ring

/-- **Raw-moment degree-stepping recurrence for `Bin(n + 1, p)`**: the `(ℓ + 1)`-th raw moment of
`Bin(n + 1, p)` equals `(n + 1) * p` times the `ℓ`-th moment of `k + 1` under `Bin(n, p)`. -/
theorem integral_pow_succ_binomial (n : ℕ) (p : unitInterval) (ℓ : ℕ) :
    ∫ k : ℕ, (k : ℝ) ^ (ℓ + 1) ∂Bin(n + 1, p) =
      ((n + 1 : ℕ) : ℝ) * (p : ℝ) * ∫ k : ℕ, ((k : ℝ) + 1) ^ ℓ ∂Bin(n, p) := by
  have hpow : (fun k : ℕ ↦ (k : ℝ) ^ (ℓ + 1)) = fun k : ℕ ↦ (k : ℝ) * (k : ℝ) ^ ℓ := by
    funext k; exact pow_succ' (k : ℝ) ℓ
  rw [hpow, integral_mul_binomial]
  simp only [Nat.cast_add, Nat.cast_one]

/-! ### Exact low-order raw moments and variance -/

/-- The zeroth raw moment of `Bin(n, p)` equals `1`. -/
theorem integral_pow_zero_binomial (n : ℕ) (p : unitInterval) :
    ∫ k : ℕ, (k : ℝ) ^ 0 ∂Bin(n, p) = 1 := by
  simp only [pow_zero, integral_const, probReal_univ, smul_eq_mul, mul_one]

/-- The first raw moment (mean) of `Bin(n, p)` equals `n * p`. -/
theorem integral_id_binomial (n : ℕ) (p : unitInterval) :
    ∫ k : ℕ, (k : ℝ) ∂Bin(n, p) = (n : ℝ) * (p : ℝ) := by
  cases n with
  | zero => rw [binomial_zero]; simp
  | succ n =>
    have h1 : (fun k : ℕ ↦ (k : ℝ)) = fun k : ℕ ↦ (k : ℝ) ^ (0 + 1) := by funext k; simp
    rw [h1, integral_pow_succ_binomial]
    simp

/-- The second raw moment of `Bin(n, p)` equals `(n * p) ^ 2 + n * p * (1 - p)`. -/
theorem integral_sq_binomial (n : ℕ) (p : unitInterval) :
    ∫ k : ℕ, (k : ℝ) ^ 2 ∂Bin(n, p) =
      ((n : ℝ) * (p : ℝ)) ^ 2 + (n : ℝ) * (p : ℝ) * (1 - (p : ℝ)) := by
  cases n with
  | zero => rw [binomial_zero]; simp
  | succ n =>
    rw [show (2 : ℕ) = 1 + 1 from rfl, integral_pow_succ_binomial]
    simp only [pow_one]
    rw [integral_add (integrable_binomial _) (integrable_const _), integral_id_binomial]
    simp only [integral_const, probReal_univ, smul_eq_mul, mul_one, Nat.cast_add, Nat.cast_one]
    ring

/-- The variance of the canonical cast `k ↦ (k : ℝ)` under `Bin(n, p)` equals `n * p * (1 - p)`. -/
theorem variance_natCast_binomial (n : ℕ) (p : unitInterval) :
    variance (fun k : ℕ ↦ (k : ℝ)) Bin(n, p) = (n : ℝ) * (p : ℝ) * (1 - (p : ℝ)) := by
  have hLp : MemLp (fun k : ℕ ↦ (k : ℝ)) 2 Bin(n, p) :=
    (memLp_two_iff_integrable_sq Measurable.of_discrete.aestronglyMeasurable).2
      (integrable_binomial fun k : ℕ ↦ (k : ℝ) ^ 2)
  rw [variance_eq_sub hLp]
  simp only [Pi.pow_apply, integral_sq_binomial, integral_id_binomial]
  ring

/-! ### Jensen lower bound and strict convexity gap -/

/-- **Jensen lower bound for binomial raw moments**: for all `n, ℓ : ℕ` and `p : unitInterval`,
`((n : ℝ) * (p : ℝ)) ^ ℓ ≤ ∫ k : ℕ, (k : ℝ) ^ ℓ ∂Bin(n, p)`. -/
theorem pow_mean_le_integral_pow_binomial (n : ℕ) (p : unitInterval) (ℓ : ℕ) :
    ((n : ℝ) * (p : ℝ)) ^ ℓ ≤ ∫ k : ℕ, (k : ℝ) ^ ℓ ∂Bin(n, p) := by
  have hmean : ∑ k ∈ Finset.Iic n, binomialWeight n p k * (k : ℝ) = (n : ℝ) * (p : ℝ) := by
    rw [← integral_binomial_eq_sum_weight, integral_id_binomial]
  rw [integral_binomial_eq_sum_weight, ← hmean]
  exact (convexOn_pow ℓ).map_sum_le
    (fun k _ ↦ binomialWeight_nonneg n p k)
    (sum_binomialWeight n p)
    (fun k _ ↦ Set.mem_Ici.mpr (Nat.cast_nonneg k))

/-- **Strict Jensen gap for non-degenerate binomial raw moments**: whenever `1 ≤ n`, `2 ≤ ℓ`, and
`0 < (p : ℝ) < 1`, the `ℓ`-th raw moment of `Bin(n, p)` strictly exceeds `(n * p) ^ ℓ`. -/
theorem pow_mean_lt_integral_pow_binomial {n ℓ : ℕ} {p : unitInterval}
    (hn : 1 ≤ n) (hℓ : 2 ≤ ℓ) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    ((n : ℝ) * (p : ℝ)) ^ ℓ < ∫ k : ℕ, (k : ℝ) ^ ℓ ∂Bin(n, p) := by
  let μ : ℝ := (n : ℝ) * (p : ℝ)
  let q : ℝ := (ℓ : ℝ) / 2
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.succ_le_iff.mp hn
  have hμ_pos : 0 < μ := mul_pos hn_pos hp0
  have h1p_pos : 0 < 1 - (p : ℝ) := sub_pos.mpr hp1
  have hq_ge_one : 1 ≤ q := by
    dsimp only [q]
    have hℓR : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
    linarith
  have hq_pos : 0 < q := lt_of_lt_of_le zero_lt_one hq_ge_one
  have h2q : (2 : ℝ) * q = (ℓ : ℝ) := by dsimp only [q]; ring
  have hsq_lt : μ ^ 2 < ∫ k : ℕ, (k : ℝ) ^ 2 ∂Bin(n, p) := by
    rw [integral_sq_binomial]
    have hexcess : 0 < μ * (1 - (p : ℝ)) := mul_pos hμ_pos h1p_pos
    linarith
  have hpow_lhs : (μ ^ 2) ^ q = μ ^ ℓ := by
    rw [← Real.rpow_two μ, ← Real.rpow_mul hμ_pos.le, h2q, Real.rpow_natCast]
  have hlt_rpow : μ ^ ℓ < (∫ k : ℕ, (k : ℝ) ^ 2 ∂Bin(n, p)) ^ q := by
    rw [← hpow_lhs]
    exact Real.rpow_lt_rpow (sq_nonneg μ) hsq_lt hq_pos
  have hconv :
      (∫ k : ℕ, (k : ℝ) ^ 2 ∂Bin(n, p)) ^ q ≤ ∫ k : ℕ, (k : ℝ) ^ ℓ ∂Bin(n, p) := by
    rw [integral_binomial_eq_sum_weight, integral_binomial_eq_sum_weight]
    have hjensen := (convexOn_rpow hq_ge_one).map_sum_le
      (t := Finset.Iic n) (w := binomialWeight n p) (p := fun k : ℕ ↦ (k : ℝ) ^ 2)
      (fun k _ ↦ binomialWeight_nonneg n p k) (sum_binomialWeight n p)
      (fun k _ ↦ Set.mem_Ici.mpr (sq_nonneg (k : ℝ)))
    refine hjensen.trans_eq (Finset.sum_congr rfl fun k _ ↦ ?_)
    simp only [smul_eq_mul]
    congr 1
    rw [← Real.rpow_two (k : ℝ), ← Real.rpow_mul (Nat.cast_nonneg k), h2q, Real.rpow_natCast]
  exact hlt_rpow.trans_le hconv

/-! ### Ahle's sharp raw-moment upper bound -/

/-- Weighted discrete Minkowski bound for shifted binomial `L^ℓ` expectations: if the `ℓ`-th raw
moment of `Bin(m, p)` is at most `A ^ ℓ` for `A ≥ 0` and `1 ≤ ℓ`, then the `ℓ`-th moment of
`k + 1` under `Bin(m, p)` is at most `(A + 1) ^ ℓ`. -/
private lemma integral_add_one_pow_binomial_le {m ℓ : ℕ} (hℓ : 1 ≤ ℓ) (p : unitInterval)
    {A : ℝ} (hA : 0 ≤ A)
    (hih : ∫ k : ℕ, (k : ℝ) ^ ℓ ∂Bin(m, p) ≤ A ^ ℓ) :
    ∫ k : ℕ, ((k : ℝ) + 1) ^ ℓ ∂Bin(m, p) ≤ (A + 1) ^ ℓ := by
  let r : ℝ := (ℓ : ℝ)
  have hr1 : 1 ≤ r := by dsimp only [r]; exact_mod_cast hℓ
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr1
  have hr_ne : r ≠ 0 := hr_pos.ne'
  have hinv_nonneg : 0 ≤ 1 / r := div_nonneg zero_le_one hr_pos.le
  let u : ℕ → ℝ := fun k ↦ (binomialWeight m p k) ^ (1 / r) * (k : ℝ)
  let v : ℕ → ℝ := fun k ↦ (binomialWeight m p k) ^ (1 / r)
  have hu_nonneg : ∀ k ∈ Finset.Iic m, 0 ≤ u k := fun k _ ↦
    mul_nonneg (Real.rpow_nonneg (binomialWeight_nonneg m p k) _) (Nat.cast_nonneg k)
  have hv_nonneg : ∀ k ∈ Finset.Iic m, 0 ≤ v k := fun k _ ↦
    Real.rpow_nonneg (binomialWeight_nonneg m p k) _
  have hw_rpow (k : ℕ) : ((binomialWeight m p k) ^ (1 / r)) ^ r = binomialWeight m p k := by
    rw [← Real.rpow_mul (binomialWeight_nonneg m p k), one_div_mul_cancel hr_ne, Real.rpow_one]
  have hsum_uv :
      ∑ k ∈ Finset.Iic m, (u k + v k) ^ r = ∫ k : ℕ, ((k : ℝ) + 1) ^ ℓ ∂Bin(m, p) := by
    rw [integral_binomial_eq_sum_weight]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hfactor : u k + v k = (binomialWeight m p k) ^ (1 / r) * ((k : ℝ) + 1) := by
      dsimp only [u, v]; ring
    rw [hfactor, Real.mul_rpow (Real.rpow_nonneg (binomialWeight_nonneg m p k) _) (by positivity),
      hw_rpow, Real.rpow_natCast]
  have hsum_u : ∑ k ∈ Finset.Iic m, u k ^ r = ∫ k : ℕ, (k : ℝ) ^ ℓ ∂Bin(m, p) := by
    rw [integral_binomial_eq_sum_weight]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [u]
    rw [Real.mul_rpow (Real.rpow_nonneg (binomialWeight_nonneg m p k) _) (Nat.cast_nonneg k),
      hw_rpow, Real.rpow_natCast]
  have hsum_v : ∑ k ∈ Finset.Iic m, v k ^ r = 1 :=
    (Finset.sum_congr rfl fun k _ ↦ hw_rpow k).trans (sum_binomialWeight m p)
  have hmink := Real.Lp_add_le_of_nonneg (s := Finset.Iic m) hr1 hu_nonneg hv_nonneg
  rw [hsum_uv, hsum_u, hsum_v, Real.one_rpow] at hmink
  have hInt_nonneg : 0 ≤ ∫ k : ℕ, (k : ℝ) ^ ℓ ∂Bin(m, p) :=
    integral_nonneg fun k ↦ pow_nonneg (Nat.cast_nonneg k) ℓ
  have hInt1_nonneg : 0 ≤ ∫ k : ℕ, ((k : ℝ) + 1) ^ ℓ ∂Bin(m, p) :=
    integral_nonneg fun k ↦ by positivity
  have hu_le_A : (∫ k : ℕ, (k : ℝ) ^ ℓ ∂Bin(m, p)) ^ (1 / r) ≤ A := by
    calc
      (∫ k : ℕ, (k : ℝ) ^ ℓ ∂Bin(m, p)) ^ (1 / r) ≤ (A ^ ℓ) ^ (1 / r) :=
        Real.rpow_le_rpow hInt_nonneg hih hinv_nonneg
      _ = A := by
        rw [← Real.rpow_natCast A ℓ, ← Real.rpow_mul hA]
        dsimp only [r]
        rw [mul_one_div_cancel hr_ne, Real.rpow_one]
  have hnorm_le : (∫ k : ℕ, ((k : ℝ) + 1) ^ ℓ ∂Bin(m, p)) ^ (1 / r) ≤ A + 1 := by
    linarith [hmink, hu_le_A]
  calc
    ∫ k : ℕ, ((k : ℝ) + 1) ^ ℓ ∂Bin(m, p)
      = ((∫ k : ℕ, ((k : ℝ) + 1) ^ ℓ ∂Bin(m, p)) ^ (1 / r)) ^ r := by
          rw [← Real.rpow_mul hInt1_nonneg, one_div_mul_cancel hr_ne, Real.rpow_one]
    _ ≤ (A + 1) ^ r := Real.rpow_le_rpow (Real.rpow_nonneg hInt1_nonneg _) hnorm_le hr_pos.le
    _ = (A + 1) ^ ℓ := Real.rpow_natCast (A + 1) ℓ

/-- Key Bernoulli-inequality step in Ahle's induction: for `0 ≤ μ` and every `ℓ : ℕ`,
`μ * (μ + (ℓ + 2) / 2) ^ ℓ ≤ (μ + (ℓ + 1) / 2) ^ (ℓ + 1)`. -/
private lemma mul_add_succ_div_two_pow_le {μ : ℝ} (hμ : 0 ≤ μ) (ℓ : ℕ) :
    μ * (μ + ((ℓ : ℝ) + 2) / 2) ^ ℓ ≤ (μ + ((ℓ : ℝ) + 1) / 2) ^ (ℓ + 1) := by
  let B : ℝ := μ + ((ℓ : ℝ) + 2) / 2
  let A : ℝ := μ + ((ℓ : ℝ) + 1) / 2
  have hℓ_nonneg : (0 : ℝ) ≤ (ℓ : ℝ) := Nat.cast_nonneg ℓ
  have hB_ge_one : 1 ≤ B := by
    dsimp only [B]
    linarith
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one hB_ge_one
  have h2B_pos : 0 < 2 * B := by positivity
  let x : ℝ := -(1 / (2 * B))
  have hx_ge : -2 ≤ x := by
    dsimp only [x]
    have hdiv_le : 1 / (2 * B) ≤ 1 := by
      rw [div_le_one h2B_pos]
      linarith
    linarith
  have hbern := one_add_mul_le_pow hx_ge (ℓ + 1)
  have h1x : 1 + x = A / B := by
    dsimp only [x, A, B]
    field_simp [hB_pos.ne']
    ring
  have hlhs : μ / B ≤ 1 + ((ℓ + 1 : ℕ) : ℝ) * x := by
    have hrew : 1 + ((ℓ + 1 : ℕ) : ℝ) * x = (2 * μ + 1) / (2 * B) := by
      dsimp only [x, B]
      push_cast
      field_simp [hB_pos.ne']
      ring
    have hμB : μ / B = (2 * μ) / (2 * B) := by
      field_simp [hB_pos.ne']
    rw [hrew, hμB]
    exact div_le_div_of_nonneg_right (by linarith) h2B_pos.le
  have hdiv_pow : μ / B ≤ (A / B) ^ (ℓ + 1) := by
    rw [← h1x]
    exact hlhs.trans hbern
  rw [div_pow, div_le_div_iff₀ hB_pos (pow_pos hB_pos (ℓ + 1))] at hdiv_pow
  have hB_pow : μ * B ^ (ℓ + 1) = (μ * B ^ ℓ) * B := by
    rw [pow_succ]
    ring
  rw [hB_pow] at hdiv_pow
  exact le_of_mul_le_mul_right hdiv_pow hB_pos

/-- **Ahle's raw-moment upper bound for `Bin(n, p)`** (Ahle 2022, Theorem 1): for all `n, ℓ : ℕ`
and `p : unitInterval`, the `ℓ`-th raw moment of `Bin(n, p)` is at most `(n * p + ℓ / 2) ^ ℓ`. -/
theorem integral_pow_binomial_le_add_half_pow (n : ℕ) (p : unitInterval) (ℓ : ℕ) :
    ∫ k : ℕ, (k : ℝ) ^ ℓ ∂Bin(n, p) ≤ ((n : ℝ) * (p : ℝ) + (ℓ : ℝ) / 2) ^ ℓ := by
  induction ℓ generalizing n with
  | zero =>
    simp
  | succ ℓ ih =>
    cases ℓ with
    | zero =>
      simp only [zero_add, pow_one, integral_id_binomial, Nat.cast_one]
      linarith
    | succ d =>
      let m_exp : ℕ := d + 1
      have hm_exp : 1 ≤ m_exp := Nat.succ_le_succ (Nat.zero_le d)
      cases n with
      | zero =>
        rw [binomial_zero]
        simp only [Nat.cast_zero, zero_mul, zero_add]
        rw [integral_dirac]
        simp only [Nat.cast_zero]
        rw [zero_pow (Nat.succ_ne_zero m_exp)]
        positivity
      | succ m =>
        let μ : ℝ := ((m + 1 : ℕ) : ℝ) * (p : ℝ)
        have hp_nonneg : 0 ≤ (p : ℝ) := p.property.1
        have hμ_nonneg : 0 ≤ μ := by positivity
        rw [integral_pow_succ_binomial m p m_exp]
        have hA_nonneg : 0 ≤ (m : ℝ) * (p : ℝ) + (m_exp : ℝ) / 2 := by positivity
        have hshift := integral_add_one_pow_binomial_le hm_exp p hA_nonneg (ih m)
        have hbase_le :
            (m : ℝ) * (p : ℝ) + (m_exp : ℝ) / 2 + 1 ≤ μ + ((m_exp : ℝ) + 2) / 2 := by
          dsimp only [μ]
          push_cast
          linarith
        have hpow_le :
            ∫ k : ℕ, ((k : ℝ) + 1) ^ m_exp ∂Bin(m, p) ≤ (μ + ((m_exp : ℝ) + 2) / 2) ^ m_exp :=
          hshift.trans (pow_le_pow_left₀ (by positivity) hbase_le m_exp)
        calc
          μ * ∫ k : ℕ, ((k : ℝ) + 1) ^ m_exp ∂Bin(m, p)
            ≤ μ * (μ + ((m_exp : ℝ) + 2) / 2) ^ m_exp :=
              mul_le_mul_of_nonneg_left hpow_le hμ_nonneg
          _ ≤ (μ + ((m_exp : ℝ) + 1) / 2) ^ (m_exp + 1) :=
              mul_add_succ_div_two_pow_le hμ_nonneg m_exp
          _ = (((m + 1 : ℕ) : ℝ) * (p : ℝ) + ((m_exp + 1 : ℕ) : ℝ) / 2) ^ (m_exp + 1) := by
              dsimp only [μ]
              push_cast
              rfl

/-- **Ahle's raw-moment upper bound for the real-cast law `Bin(ℝ, n, p)`**: for all `n, ℓ : ℕ`
and `p : unitInterval`, `∫ x : ℝ, x ^ ℓ ∂Bin(ℝ, n, p) ≤ (n * p + ℓ / 2) ^ ℓ`. -/
theorem integral_pow_map_cast_binomial_le_add_half_pow (n : ℕ) (p : unitInterval) (ℓ : ℕ) :
    ∫ x : ℝ, x ^ ℓ ∂Bin(ℝ, n, p) ≤ ((n : ℝ) * (p : ℝ) + (ℓ : ℝ) / 2) ^ ℓ := by
  rw [integral_map_cast_binomial, ← integral_binomial (fun k : ℕ ↦ (k : ℝ) ^ ℓ)]
  exact integral_pow_binomial_le_add_half_pow n p ℓ

/-- **`HasLaw` raw-moment upper bound on `ℕ`**: if `X : Ω → ℕ` has law `Bin(n, p)` under `P`, then
`∫ ω, (X ω : ℝ) ^ ℓ ∂P ≤ (n * p + ℓ / 2) ^ ℓ` for every `ℓ : ℕ`. -/
theorem integral_pow_le_add_half_pow_of_hasLaw_binomial {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℕ} {n : ℕ} {p : unitInterval} (hX : HasLaw X Bin(n, p) P) (ℓ : ℕ) :
    ∫ ω, (X ω : ℝ) ^ ℓ ∂P ≤ ((n : ℝ) * (p : ℝ) + (ℓ : ℝ) / 2) ^ ℓ := by
  have hcomp :=
    hX.integral_comp (f := fun k : ℕ ↦ (k : ℝ) ^ ℓ) (integrable_binomial _).aestronglyMeasurable
  simpa only [Function.comp_def] using hcomp.trans_le (integral_pow_binomial_le_add_half_pow n p ℓ)

/-- **`HasLaw` raw-moment upper bound via `ProbabilityTheory.moment`**: if `X : Ω → ℝ` has law
`Bin(ℝ, n, p)` under `P`, then `moment X ℓ P ≤ (n * p + ℓ / 2) ^ ℓ` for every `ℓ : ℕ`. -/
theorem moment_le_add_half_pow_of_hasLaw_binomial {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} {n : ℕ} {p : unitInterval} (hX : HasLaw X Bin(ℝ, n, p) P)
    (ℓ : ℕ) :
    moment X ℓ P ≤ ((n : ℝ) * (p : ℝ) + (ℓ : ℝ) / 2) ^ ℓ := by
  rw [moment_def]
  have hcomp :=
    hX.integral_comp (f := fun x : ℝ ↦ x ^ ℓ)
      (integrable_map_cast_binomial _).aestronglyMeasurable
  simpa only [Pi.pow_apply, Function.comp_def] using
    hcomp.trans_le (integral_pow_map_cast_binomial_le_add_half_pow n p ℓ)

/-! ### Relative tightness sandwich and concrete cubic-moment benchmark -/

/-- **Normalized binomial raw-moment sandwich**: whenever `0 < (n : ℝ) * (p : ℝ)`, the ratio of the
`ℓ`-th raw moment of `Bin(n, p)` to `(n * p) ^ ℓ` lies in `[1, (1 + ℓ / (2 * (n * p))) ^ ℓ]`. -/
theorem div_pow_mean_integral_pow_binomial_mem_Icc {n : ℕ} {p : unitInterval}
    (hμ : 0 < (n : ℝ) * (p : ℝ)) (ℓ : ℕ) :
    (∫ k : ℕ, (k : ℝ) ^ ℓ ∂Bin(n, p)) / ((n : ℝ) * (p : ℝ)) ^ ℓ ∈
      Set.Icc 1 ((1 + (ℓ : ℝ) / (2 * ((n : ℝ) * (p : ℝ)))) ^ ℓ) := by
  let μ : ℝ := (n : ℝ) * (p : ℝ)
  have hμ_pow_pos : 0 < μ ^ ℓ := pow_pos hμ ℓ
  refine ⟨?_, ?_⟩
  · rw [one_le_div hμ_pow_pos]
    exact pow_mean_le_integral_pow_binomial n p ℓ
  · have hratio : (μ + (ℓ : ℝ) / 2) / μ = 1 + (ℓ : ℝ) / (2 * μ) := by
      rw [add_div, div_self hμ.ne', div_div]
    calc
      (∫ k : ℕ, (k : ℝ) ^ ℓ ∂Bin(n, p)) / μ ^ ℓ
        ≤ (μ + (ℓ : ℝ) / 2) ^ ℓ / μ ^ ℓ :=
          div_le_div_of_nonneg_right (integral_pow_binomial_le_add_half_pow n p ℓ) hμ_pow_pos.le
      _ = ((μ + (ℓ : ℝ) / 2) / μ) ^ ℓ := (div_pow (μ + (ℓ : ℝ) / 2) μ ℓ).symm
      _ = (1 + (ℓ : ℝ) / (2 * μ)) ^ ℓ := by rw [hratio]

/-- **Concrete cubic-moment witness on `Bin(4, 1 / 2)`**: the third power of the mean is `8`, the
exact third raw moment is `14`, the Jensen gap `8 < 14` is strict, and Ahle's upper bound
`(4 * (1 / 2) + 3 / 2) ^ 3 = 343 / 8` dominates `14`. -/
theorem binomial_four_one_half_cubic_moment_bounds :
    (4 * (1 / 2 : ℝ)) ^ 3 = 8 ∧
      ∫ k : ℕ, (k : ℝ) ^ 3 ∂Bin(4, ⟨1 / 2, by norm_num⟩) = 14 ∧
      8 < (14 : ℝ) ∧
      (14 : ℝ) ≤ (4 * (1 / 2 : ℝ) + 3 / 2) ^ 3 := by
  refine ⟨by norm_num, ?_, by norm_num, by norm_num⟩
  rw [integral_binomial]
  have hIic : Finset.Iic 4 = ({0, 1, 2, 3, 4} : Finset ℕ) := by decide
  rw [hIic]
  norm_num [Nat.choose]

end ProbabilityTheory
