module

public import PaperLib.Analysis.SpecialFunctions.LogCosine

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import TauCeti.Analysis.SpecialFunctions.Trigonometric.TanhSeries

/-!
# Maclaurin Series and Factorial Convolutions of Tangent and Hyperbolic Tangent

This module develops the Maclaurin coefficient sequences `Real.tanCoeff` and `Real.tanhCoeff` of
`Real.tan` and `Real.tanh`, their Bernoulli and `Real.logCosCoeff` bridges, their odd-integer
Dirichlet series representations and sharp two-sided geometric bounds, the Mittag-Leffler
partial-fraction expansions of `Real.tan` (away from zeros of `Real.cos`) and `Real.tanh` (on all
of `ℝ`), the exact Maclaurin expansions and quantitative geometric remainder bounds on
`(-π / 2, π / 2)`, sharp divergence of both Maclaurin series for `π / 2 ≤ |x|`, and the finite-sum
even-factorial Cauchy-product convolutions arising from `tanh x * cosh x = sinh x` and
`tan x * cos x = sin x`.

## Main declarations

* `Real.tanCoeff`, `Real.tanCoeff_def`, `Real.tanCoeff_succ`, `Real.tanCoeff_eq_bernoulli`,
  `Real.tanCoeff_eq_abs_bernoulli`, `Real.tanCoeff_eq_two_mul_logCosCoeff`, `Real.tanCoeff_zero`,
  `Real.tanCoeff_one`..`Real.tanCoeff_five`, `Real.tanCoeff_pos`, `Real.tanCoeff_nonneg`,
  `Real.tanCoeff_pos_iff`, `Real.tanCoeff_eq_zero_iff`: odd Maclaurin coefficients of `Real.tan`,
  Bernoulli and log-cosine bridges, positivity, and evaluations up to order `5`.
* `Real.tanhCoeff`, `Real.tanhCoeff_def`, `Real.tanhCoeff_eq_bernoulli`,
  `Real.tanhCoeff_eq_two_mul_logCosCoeff`, `Real.tanCoeff_eq_sign_mul_tanhCoeff`,
  `Real.abs_tanhCoeff`, `Real.tanhCoeff_eq_zero_iff`, `Real.tanhCoeff_zero`,
  `Real.tanhCoeff_one`..`Real.tanhCoeff_five`: odd Maclaurin coefficients of `Real.tanh`,
  alternating bridge to `Real.tanCoeff`, and evaluations up to order `5`.
* `Real.hasSum_inv_odd_pow_tanCoeff`, `Real.hasSum_two_mul_div_odd_pi_pow_tanCoeff`,
  `Real.tanCoeff_succ_le`, `Real.two_mul_two_div_pi_pow_lt_tanCoeff`,
  `Real.two_mul_two_div_pi_pow_le_tanCoeff`, `Real.four_div_pi_mul_two_div_pi_pow_lt_tanCoeff`,
  `Real.four_div_pi_mul_two_div_pi_pow_le_tanCoeff`,
  `Real.four_div_pi_mul_two_div_pi_pow_le_abs_tanhCoeff`,
  `Real.tanCoeff_le_pi_sq_div_four_mul_two_div_pi_pow`, `Real.tanCoeff_le_two_div_pi_pow`,
  `Real.abs_tanhCoeff_le_pi_sq_div_four_mul_two_div_pi_pow`: odd-integer Dirichlet series and
  sharp two-sided geometric bounds.
* `Real.hasSum_tan_partial_fraction`, `Real.hasSum_tan_partial_fraction'`,
  `Real.hasSum_tanh_partial_fraction`, `Real.hasSum_tanh_partial_fraction'`: Mittag-Leffler
  partial-fraction expansions of `Real.tan` and `Real.tanh`.
* `Real.hasSum_tan_succ`, `Real.hasSum_tan_tanCoeff`, `Real.tan_eq_tsum`, `Real.hasSum_tanh_succ`,
  `Real.hasSum_tanh`, `Real.tanh_eq_tsum`, `Real.abs_tan_sub_sum_le_mul_tanCoeff`,
  `Real.abs_tan_sub_sum_le`, `Real.abs_tanh_sub_sum_le_mul_tanCoeff`, `Real.abs_tanh_sub_sum_le`:
  convergent Maclaurin expansions and quantitative Taylor remainder bounds on `|x| < π / 2`.
* `Real.four_div_pi_lt_abs_tanCoeff_mul_pow_of_pi_div_two_le`,
  `Real.four_div_pi_lt_abs_tanhCoeff_mul_pow_of_pi_div_two_le`,
  `Real.not_summable_tanCoeff_of_pi_div_two_le`, `Real.not_summable_tanhCoeff_of_pi_div_two_le`,
  `Real.summable_tanCoeff_iff`, `Real.summable_tanhCoeff_iff`: boundary divergence for
  `π / 2 ≤ |x|` and exact summability characterization `|x| < π / 2`.
* `Real.sum_range_tanhCoeff_succ_div_even_factorial`, `Real.sum_Icc_tanhCoeff_div_even_factorial`,
  `Real.sum_range_tanhCoeff_div_even_factorial`, `Real.tanhCoeff_succ_eq_sub_sum_Icc`,
  `Real.sum_Icc_sign_mul_tanCoeff_div_even_factorial`,
  `Real.sum_Icc_alt_tanCoeff_div_even_factorial`,
  `Real.sum_range_alt_tanCoeff_succ_div_even_factorial`: finite-sum even-factorial convolutions.

## References

* Andrey A. Shoom, *Computation of the Schläfli Function*, arXiv:2401.11517 (2025) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Finset Set
open scoped Nat Topology

namespace Real

/-! ### Tangent and hyperbolic tangent Maclaurin coefficients and Bernoulli bridges -/

/-- The `k`-th odd Maclaurin coefficient of `Real.tan`: `tanCoeff 0 = 0`, and for `k ≥ 1`,
`tanCoeff k` is the coefficient of `x ^ (2 * k - 1)` in `Real.tan x`, given in terms of the even
Bernoulli number `B_{2 k}` by `(-1)^(k - 1) * 2^(2 * k) * (2^(2 * k) - 1) * B_{2 k} / (2 k)!`. -/
noncomputable def tanCoeff : ℕ → ℝ
  | 0 => 0
  | k + 1 => (-1 : ℝ) ^ k * (2 : ℝ) ^ (2 * (k + 1)) * ((2 : ℝ) ^ (2 * (k + 1)) - 1) *
      (bernoulli (2 * (k + 1)) : ℝ) / ((2 * (k + 1)).factorial : ℝ)

/-- The `k`-th odd Maclaurin coefficient of `Real.tanh`: `tanhCoeff k = (-1)^(k - 1) * tanCoeff k`,
so `tanhCoeff 0 = 0` and `tanh x = ∑' k, tanhCoeff k * x ^ (2 * k - 1)` for `|x| < π / 2`. -/
noncomputable def tanhCoeff (k : ℕ) : ℝ := (-1 : ℝ) ^ (k - 1) * tanCoeff k

/-- Zeroth tangent coefficient vanishes. -/
@[simp, grind =] theorem tanCoeff_zero : tanCoeff 0 = 0 := rfl

/-- Definitional formula for `tanCoeff (k + 1)`. -/
theorem tanCoeff_succ (k : ℕ) : tanCoeff (k + 1) =
    (-1 : ℝ) ^ k * (2 : ℝ) ^ (2 * (k + 1)) * ((2 : ℝ) ^ (2 * (k + 1)) - 1) *
      (bernoulli (2 * (k + 1)) : ℝ) / ((2 * (k + 1)).factorial : ℝ) := rfl

/-- Closed-form Bernoulli expression for `tanCoeff k` at `k ≥ 1`. -/
theorem tanCoeff_def {k : ℕ} (hk : 1 ≤ k) : tanCoeff k =
    (-1 : ℝ) ^ (k - 1) * (2 : ℝ) ^ (2 * k) * ((2 : ℝ) ^ (2 * k) - 1) *
      (bernoulli (2 * k) : ℝ) / ((2 * k).factorial : ℝ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0); rfl

/-- Unconditional Bernoulli formula for `tanCoeff k` valid for all `k : ℕ` (including `k = 0`,
where `2 ^ (2 * 0) - 1 = 0`). -/
theorem tanCoeff_eq_bernoulli (k : ℕ) : tanCoeff k =
    (-1 : ℝ) ^ (k - 1) * (2 : ℝ) ^ (2 * k) * ((2 : ℝ) ^ (2 * k) - 1) *
      (bernoulli (2 * k) : ℝ) / ((2 * k).factorial : ℝ) := by
  cases k <;> simp [tanCoeff_succ]

/-- Unsigned Bernoulli representation `2^(2 k) (2^(2 k) - 1) |B_{2 k}| / (2 k)!` for all `k : ℕ`. -/
theorem tanCoeff_eq_abs_bernoulli (k : ℕ) : tanCoeff k =
    (2 : ℝ) ^ (2 * k) * ((2 : ℝ) ^ (2 * k) - 1) *
      |(bernoulli (2 * k) : ℝ)| / ((2 * k).factorial : ℝ) := by
  cases k with
  | zero => simp
  | succ m =>
    rw [tanCoeff_succ, abs_bernoulli_two_mul (m + 1) (Nat.succ_pos m),
      show m + 1 + 1 = m + 2 by omega, pow_add]; norm_num; ring

/-- Bridge between `Real.tanCoeff` and `Real.logCosCoeff`: `tanCoeff k = 2 * k * logCosCoeff k` for
every `k : ℕ`, reflecting termwise differentiation of `-log (cos x)` to `tan x`. -/
theorem tanCoeff_eq_two_mul_logCosCoeff (k : ℕ) : tanCoeff k = 2 * (k : ℝ) * logCosCoeff k := by
  cases k with
  | zero => simp
  | succ m =>
    have hm_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have h4 : (4 : ℝ) ^ (m + 1) = (2 : ℝ) ^ (2 * (m + 1)) := by rw [pow_mul]; norm_num
    rw [tanCoeff_eq_abs_bernoulli (m + 1), logCosCoeff_def (Nat.succ_pos m), h4]; field_simp [hm_ne]

/-- Definitional unfolding of `Real.tanhCoeff`. -/
theorem tanhCoeff_def (k : ℕ) : tanhCoeff k = (-1 : ℝ) ^ (k - 1) * tanCoeff k := rfl

/-- Zeroth hyperbolic tangent coefficient vanishes. -/
@[simp, grind =] theorem tanhCoeff_zero : tanhCoeff 0 = 0 := by simp [tanhCoeff_def]

private lemma neg_one_pow_mul_self_eq_one (n : ℕ) : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by
  rw [← sq, ← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]

/-- Inverse sign relation `tanCoeff k = (-1)^(k - 1) * tanhCoeff k` for all `k : ℕ`. -/
theorem tanCoeff_eq_sign_mul_tanhCoeff (k : ℕ) : tanCoeff k = (-1 : ℝ) ^ (k - 1) * tanhCoeff k := by
  rw [tanhCoeff_def, ← mul_assoc, neg_one_pow_mul_self_eq_one, one_mul]

/-- Closed-form Bernoulli identity `tanhCoeff k = 2^(2 k) (2^(2 k) - 1) B_{2 k} / (2 k)!` for all
`k : ℕ`, with no alternating sign factor. -/
theorem tanhCoeff_eq_bernoulli (k : ℕ) : tanhCoeff k =
    (2 : ℝ) ^ (2 * k) * ((2 : ℝ) ^ (2 * k) - 1) *
      (bernoulli (2 * k) : ℝ) / ((2 * k).factorial : ℝ) := by
  rw [tanhCoeff_def, tanCoeff_eq_bernoulli, mul_div_assoc', ← mul_assoc, ← mul_assoc, ← mul_assoc,
    neg_one_pow_mul_self_eq_one, one_mul]

/-- Bridge between `Real.tanhCoeff` and `Real.logCosCoeff` for all `k : ℕ`. -/
theorem tanhCoeff_eq_two_mul_logCosCoeff (k : ℕ) :
    tanhCoeff k = (-1 : ℝ) ^ (k - 1) * (2 * (k : ℝ) * logCosCoeff k) := by
  rw [tanhCoeff_def, tanCoeff_eq_two_mul_logCosCoeff]

/-- Strict positivity `0 < tanCoeff k` for every `k ≥ 1`. -/
@[simp] theorem tanCoeff_pos {k : ℕ} (hk : 1 ≤ k) : 0 < tanCoeff k := by
  rw [tanCoeff_eq_two_mul_logCosCoeff]; exact mul_pos (by positivity) (logCosCoeff_pos hk)

/-- Nonnegativity `0 ≤ tanCoeff k` for every `k : ℕ`. -/
@[simp] theorem tanCoeff_nonneg (k : ℕ) : 0 ≤ tanCoeff k := by
  rw [tanCoeff_eq_two_mul_logCosCoeff]; exact mul_nonneg (by positivity) (logCosCoeff_nonneg k)

/-- Exact positivity characterization `0 < tanCoeff k ↔ 1 ≤ k`. -/
@[simp, grind =] theorem tanCoeff_pos_iff {k : ℕ} : 0 < tanCoeff k ↔ 1 ≤ k := by
  cases k with
  | zero => simp
  | succ m => exact ⟨fun _ ↦ Nat.succ_pos m, fun _ ↦ tanCoeff_pos (Nat.succ_pos m)⟩

/-- Exact vanishing characterization `tanCoeff k = 0 ↔ k = 0`. -/
@[simp, grind =] theorem tanCoeff_eq_zero_iff {k : ℕ} : tanCoeff k = 0 ↔ k = 0 := by
  cases k with
  | zero => simp
  | succ m =>
    exact ⟨fun h ↦ absurd h (tanCoeff_pos (Nat.succ_pos m)).ne', fun h ↦ absurd h (by omega)⟩

/-- The magnitude of `tanhCoeff k` equals `tanCoeff k` for every `k : ℕ`. -/
@[simp, grind =] theorem abs_tanhCoeff (k : ℕ) : |tanhCoeff k| = tanCoeff k := by
  rw [tanhCoeff_def, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_nonneg (tanCoeff_nonneg k)]

/-- Exact vanishing characterization `tanhCoeff k = 0 ↔ k = 0`. -/
@[simp, grind =] theorem tanhCoeff_eq_zero_iff {k : ℕ} : tanhCoeff k = 0 ↔ k = 0 := by
  rw [← abs_eq_zero, abs_tanhCoeff, tanCoeff_eq_zero_iff]

/-- Concrete evaluation `tanCoeff 1 = 1`. -/
@[simp, grind =] theorem tanCoeff_one : tanCoeff 1 = 1 := by
  rw [tanCoeff_eq_two_mul_logCosCoeff, logCosCoeff_one]; norm_num

/-- Concrete evaluation `tanCoeff 2 = 1 / 3`. -/
@[simp, grind =] theorem tanCoeff_two : tanCoeff 2 = 1 / 3 := by
  rw [tanCoeff_eq_two_mul_logCosCoeff, logCosCoeff_two]; norm_num

/-- Concrete evaluation `tanCoeff 3 = 2 / 15`. -/
@[simp, grind =] theorem tanCoeff_three : tanCoeff 3 = 2 / 15 := by
  rw [tanCoeff_eq_two_mul_logCosCoeff, logCosCoeff_three]; norm_num

/-- Concrete evaluation `tanhCoeff 1 = 1`. -/
@[simp, grind =] theorem tanhCoeff_one : tanhCoeff 1 = 1 := by
  rw [tanhCoeff_def, tanCoeff_one]; simp

/-- Concrete evaluation `tanhCoeff 2 = -1 / 3`. -/
@[simp, grind =] theorem tanhCoeff_two : tanhCoeff 2 = -1 / 3 := by
  rw [tanhCoeff_def, tanCoeff_two]; norm_num

/-- Concrete evaluation `tanhCoeff 3 = 2 / 15`. -/
@[simp, grind =] theorem tanhCoeff_three : tanhCoeff 3 = 2 / 15 := by
  rw [tanhCoeff_def, tanCoeff_three]; norm_num

/-! ### Odd-integer Dirichlet series and sharp two-sided coefficient bounds -/

/-- Odd-integer Dirichlet series representation in terms of `Real.tanCoeff`: for every `k ≥ 1`,
`∑_{m=0}^∞ 1 / (2 m + 1)^(2 k) = (π^(2 k) / (2 * 2^(2 k))) * tanCoeff k`. -/
theorem hasSum_inv_odd_pow_tanCoeff {k : ℕ} (hk : 1 ≤ k) :
    HasSum (fun m : ℕ ↦ (1 : ℝ) / (2 * m + 1) ^ (2 * k))
      (π ^ (2 * k) / (2 * (2 : ℝ) ^ (2 * k)) * tanCoeff k) := by
  have h := hasSum_inv_odd_pow k hk
  have h4 : (4 : ℝ) ^ k = (2 : ℝ) ^ (2 * k) := by rw [pow_mul]; norm_num
  have hfac : ((2 * k).factorial : ℝ) ≠ 0 := by positivity
  convert h using 1
  · ext m; rw [one_div]
  · rw [tanCoeff_eq_abs_bernoulli, h4]; field_simp [hfac]

/-- Scaled odd-integer Dirichlet series representation: for every `k ≥ 1`,
`∑_{m=0}^∞ 2 * (2 / ((2 m + 1) * π))^(2 k) = tanCoeff k`. -/
theorem hasSum_two_mul_div_odd_pi_pow_tanCoeff {k : ℕ} (hk : 1 ≤ k) :
    HasSum (fun m : ℕ ↦ 2 * (2 / ((2 * m + 1 : ℝ) * π)) ^ (2 * k)) (tanCoeff k) := by
  have h := (hasSum_inv_odd_pow_tanCoeff hk).mul_left (2 * (2 / π) ^ (2 * k))
  convert h using 1
  · ext m
    have hm : (2 * (m : ℝ) + 1) ≠ 0 := by positivity
    rw [div_pow, mul_pow, div_pow]; field_simp [pi_ne_zero, hm]
  · rw [div_pow]; field_simp [pi_ne_zero]

/-- Ratio bound between consecutive tangent coefficients: for every `k ≥ 1`,
`tanCoeff (k + 1) ≤ (2 / π)^2 * tanCoeff k`. -/
theorem tanCoeff_succ_le {k : ℕ} (hk : 1 ≤ k) : tanCoeff (k + 1) ≤ (2 / π) ^ 2 * tanCoeff k := by
  refine hasSum_le (fun m ↦ ?_)
    (hasSum_two_mul_div_odd_pi_pow_tanCoeff (Nat.succ_pos k))
    ((hasSum_two_mul_div_odd_pi_pow_tanCoeff hk).mul_left ((2 / π) ^ 2))
  have hbase : 2 / ((2 * (m : ℝ) + 1) * π) ≤ 2 / π := by
    rw [div_le_div_iff₀ (by positivity [pi_pos]) pi_pos]
    nlinarith [pi_pos, Nat.cast_nonneg (α := ℝ) m]
  have hsq := pow_le_pow_left₀ (by positivity [pi_pos]) hbase 2
  rw [show 2 * (k + 1) = 2 + 2 * k by omega, pow_add,
    show 2 * ((2 / ((2 * (m : ℝ) + 1) * π)) ^ 2 * (2 / ((2 * (m : ℝ) + 1) * π)) ^ (2 * k)) =
      (2 / ((2 * (m : ℝ) + 1) * π)) ^ 2 * (2 * (2 / ((2 * (m : ℝ) + 1) * π)) ^ (2 * k)) by ring]
  exact mul_le_mul_of_nonneg_right hsq (by positivity [pi_pos])

/-- Strict lower bound `2 * (2 / π)^(2 k) < tanCoeff k` for every `k ≥ 1`. -/
theorem two_mul_two_div_pi_pow_lt_tanCoeff {k : ℕ} (hk : 1 ≤ k) :
    (2 : ℝ) * (2 / π) ^ (2 * k) < tanCoeff k := by
  have h := hasSum_two_mul_div_odd_pi_pow_tanCoeff hk
  have h01 : ∑ m ∈ Finset.range 2, 2 * (2 / ((2 * m + 1 : ℝ) * π)) ^ (2 * k) ≤ tanCoeff k :=
    h.tsum_eq ▸ h.summable.sum_le_tsum (Finset.range 2) fun m _ ↦ by positivity [pi_pos]
  rw [Finset.sum_range_succ, Finset.sum_range_one] at h01
  have h0 : 2 * (2 / ((2 * ((0 : ℕ) : ℝ) + 1) * π)) ^ (2 * k) = 2 * (2 / π) ^ (2 * k) := by simp
  have h1 : 0 < 2 * (2 / ((2 * ((1 : ℕ) : ℝ) + 1) * π)) ^ (2 * k) := by positivity [pi_pos]
  linarith

/-- Sharp geometric lower bound `2 * (2 / π)^(2 k) ≤ tanCoeff k` for every `k ≥ 1`. -/
theorem two_mul_two_div_pi_pow_le_tanCoeff {k : ℕ} (hk : 1 ≤ k) :
    (2 : ℝ) * (2 / π) ^ (2 * k) ≤ tanCoeff k := (two_mul_two_div_pi_pow_lt_tanCoeff hk).le

/-- Odd-exponent strict lower bound `(4 / π) * (2 / π)^(2 k - 1) < tanCoeff k` for `k ≥ 1`. -/
theorem four_div_pi_mul_two_div_pi_pow_lt_tanCoeff {k : ℕ} (hk : 1 ≤ k) :
    (4 / π) * (2 / π) ^ (2 * k - 1) < tanCoeff k := by
  rw [show (4 / π) * (2 / π) ^ (2 * k - 1) = (2 : ℝ) * (2 / π) ^ (2 * k) by
    rw [show 4 / π = 2 * (2 / π) by ring, mul_assoc, ← pow_succ',
      Nat.sub_add_cancel (by omega : 1 ≤ 2 * k)]]
  exact two_mul_two_div_pi_pow_lt_tanCoeff hk

/-- Odd-exponent lower bound `(4 / π) * (2 / π)^(2 k - 1) ≤ tanCoeff k` for `k ≥ 1`. -/
theorem four_div_pi_mul_two_div_pi_pow_le_tanCoeff {k : ℕ} (hk : 1 ≤ k) :
    (4 / π) * (2 / π) ^ (2 * k - 1) ≤ tanCoeff k :=
  (four_div_pi_mul_two_div_pi_pow_lt_tanCoeff hk).le

/-- Odd-exponent lower bound `(4 / π) * (2 / π)^(2 k - 1) ≤ |tanhCoeff k|` for `k ≥ 1`. -/
theorem four_div_pi_mul_two_div_pi_pow_le_abs_tanhCoeff {k : ℕ} (hk : 1 ≤ k) :
    (4 / π) * (2 / π) ^ (2 * k - 1) ≤ |tanhCoeff k| := by
  rw [abs_tanhCoeff]; exact four_div_pi_mul_two_div_pi_pow_le_tanCoeff hk

/-- Sharp geometric upper bound `tanCoeff k ≤ (π^2 / 4) * (2 / π)^(2 k)` for every `k ≥ 1`
(attained with equality at `k = 1`, where both sides equal `1`). -/
theorem tanCoeff_le_pi_sq_div_four_mul_two_div_pi_pow {k : ℕ} (hk : 1 ≤ k) :
    tanCoeff k ≤ (π ^ 2 / 4) * (2 / π) ^ (2 * k) := by
  have hbound : tanCoeff k ≤ 2 * (2 / π) ^ (2 * k) * (π ^ 2 / 8) := by
    refine hasSum_le (fun m ↦ ?_) (hasSum_two_mul_div_odd_pi_pow_tanCoeff hk)
      (hasSum_inv_odd_sq.mul_left (2 * (2 / π) ^ (2 * k)))
    have hm1 : (1 : ℝ) ≤ 2 * (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
    have hinv : ((2 * (m : ℝ) + 1) ^ (2 * k))⁻¹ ≤ ((2 * (m : ℝ) + 1) ^ 2)⁻¹ :=
      inv_anti₀ (by positivity) (pow_le_pow_right₀ hm1 (by omega : 2 ≤ 2 * k))
    rw [show 2 * (2 / ((2 * (m : ℝ) + 1) * π)) ^ (2 * k) =
      2 * (2 / π) ^ (2 * k) * ((2 * (m : ℝ) + 1) ^ (2 * k))⁻¹ by
        rw [div_pow, mul_pow, div_pow]; field_simp [pi_ne_zero]]
    exact mul_le_mul_of_nonneg_left hinv (by positivity [pi_pos])
  exact hbound.trans_eq (by ring)

/-- Simplified sharp upper bound `tanCoeff k ≤ (2 / π)^(2 k - 2)` for every `k ≥ 1` (with equality
at `k = 1`). -/
theorem tanCoeff_le_two_div_pi_pow {k : ℕ} (hk : 1 ≤ k) : tanCoeff k ≤ (2 / π) ^ (2 * k - 2) := by
  refine (tanCoeff_le_pi_sq_div_four_mul_two_div_pi_pow hk).trans_eq ?_
  have hsq : (π ^ 2 / 4) * (2 / π) ^ 2 = 1 := by field_simp [pi_ne_zero]; ring
  calc
    (π ^ 2 / 4) * (2 / π) ^ (2 * k)
        = ((π ^ 2 / 4) * (2 / π) ^ 2) * (2 / π) ^ (2 * k - 2) := by
          rw [mul_assoc, mul_comm ((2 / π) ^ 2), ← pow_add, show 2 * k - 2 + 2 = 2 * k by omega]
    _ = (2 / π) ^ (2 * k - 2) := by rw [hsq, one_mul]

/-- Sharp geometric upper bound `|tanhCoeff k| ≤ (π^2 / 4) * (2 / π)^(2 k)` for every `k ≥ 1`. -/
theorem abs_tanhCoeff_le_pi_sq_div_four_mul_two_div_pi_pow {k : ℕ} (hk : 1 ≤ k) :
    |tanhCoeff k| ≤ (π ^ 2 / 4) * (2 / π) ^ (2 * k) := by
  rw [abs_tanhCoeff]; exact tanCoeff_le_pi_sq_div_four_mul_two_div_pi_pow hk

/-! ### Mittag-Leffler partial-fraction expansions -/

private lemma summable_tan_partial_fraction_aux (x : ℝ) :
    Summable (fun m : ℕ ↦ 8 * x / ((2 * m + 1 : ℝ) ^ 2 * π ^ 2 - 4 * x ^ 2)) := by
  let N₀ : ℕ := Nat.ceil |x| + 1
  rw [← summable_nat_add_iff N₀]
  refine (hasSum_inv_odd_sq.summable.mul_left (8 * |x|)).of_norm_bounded fun k ↦ ?_
  set m : ℕ := k + N₀
  have hxm : |x| ≤ (m : ℝ) :=
    (Nat.le_ceil |x|).trans (by exact_mod_cast (by omega : Nat.ceil |x| ≤ m))
  have hx_sq : x ^ 2 ≤ (m : ℝ) ^ 2 := by
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg x) hxm 2
  have hpi_sq : (4 : ℝ) ≤ π ^ 2 := by nlinarith [two_le_pi]
  have hkm : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : k ≤ m)
  have hden_ge : (2 * (k : ℝ) + 1) ^ 2 ≤ (2 * (m : ℝ) + 1) ^ 2 * π ^ 2 - 4 * x ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hpi_sq (sq_nonneg (2 * (m : ℝ) + 1))
    nlinarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) m]
  have hden_pos : 0 < (2 * (m : ℝ) + 1) ^ 2 * π ^ 2 - 4 * x ^ 2 :=
    lt_of_lt_of_le (by positivity) hden_ge
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8),
    abs_of_pos hden_pos, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hden_ge) (by positivity)

/-- Mittag-Leffler partial-fraction expansion of `Real.tan`: for every `x : ℝ` with `cos x ≠ 0`,
`∑_{m=0}^∞ 8 * x / ((2 m + 1)^2 * π^2 - 4 * x^2) = tan x`. -/
theorem hasSum_tan_partial_fraction {x : ℝ} (hcos : cos x ≠ 0) :
    HasSum (fun m : ℕ ↦ 8 * x / ((2 * m + 1 : ℝ) ^ 2 * π ^ 2 - 4 * x ^ 2)) (tan x) := by
  let u : ℝ := x / π
  let w : ℂ := ((1 / 2 - u : ℝ) : ℂ)
  have hnot_int : ∀ k : ℤ, 1 / 2 - u ≠ (k : ℝ) := by
    intro k hk
    have hmul : (1 / 2 - u) * π = (k : ℝ) * π := congrArg (· * π) hk
    have hu : u * π = x := div_mul_cancel₀ x pi_ne_zero
    exact hcos (by rw [show x = π / 2 - (k : ℝ) * π by linarith, cos_pi_div_two_sub,
      sin_int_mul_pi])
  have hsub_ne : ∀ m : ℕ, 2 * (m : ℝ) + 1 - 2 * u ≠ 0 := fun m hm ↦
    hnot_int (-(m : ℤ)) (by push_cast; linarith)
  have hadd_ne : ∀ m : ℕ, 2 * (m : ℝ) + 1 + 2 * u ≠ 0 := fun m hm ↦
    hnot_int ((m : ℤ) + 1) (by push_cast; linarith)
  have hw : w ∈ Complex.integerComplement := fun ⟨k, hk⟩ ↦
    hnot_int k (by simpa [w] using congrArg Complex.re hk.symm)
  have hcot_hasSum : HasSum (cotTerm w) (π * Complex.cot (π * w) - 1 / w) :=
    cot_series_rep' hw ▸ (summable_cotTerm hw).hasSum
  have hcot_lim : Tendsto (fun N : ℕ ↦ 1 / w + ∑ n ∈ Finset.range N, cotTerm w n)
      atTop (𝓝 (π * Complex.cot (π * w))) := by
    simpa [add_sub_cancel] using (tendsto_const_nhds (x := 1 / w)).add hcot_hasSum.tendsto_sum_nat
  have hcot_re : Tendsto (fun N : ℕ ↦ (1 / w + ∑ n ∈ Finset.range N, cotTerm w n).re)
      atTop (𝓝 (π * Complex.cot (π * w)).re) := (Complex.continuous_re.tendsto _).comp hcot_lim
  have hrhs : (π * Complex.cot (π * w)).re = π * tan x := by
    have hpiw : (π : ℂ) * w = ((π / 2 - x : ℝ) : ℂ) := by
      dsimp only [w, u]; push_cast; field_simp [pi_ne_zero]
    rw [hpiw, Complex.cot_eq_cos_div_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      ← Complex.ofReal_div, ← Complex.ofReal_mul, Complex.ofReal_re, cos_pi_div_two_sub,
      sin_pi_div_two_sub, ← tan_eq_sin_div_cos]
  rw [hrhs] at hcot_re
  have hlhs : ∀ N : ℕ, (1 / w + ∑ n ∈ Finset.range N, cotTerm w n).re =
      1 / (1 / 2 - u) + ∑ n ∈ Finset.range N,
        (1 / (1 / 2 - u - ((n : ℝ) + 1)) + 1 / (1 / 2 - u + ((n : ℝ) + 1))) := by
    intro N
    have hw_inv : (1 : ℂ) / w = ((1 / (1 / 2 - u) : ℝ) : ℂ) := by dsimp only [w]; push_cast; rfl
    have hterm : ∀ n : ℕ, cotTerm w n =
        ((1 / (1 / 2 - u - ((n : ℝ) + 1)) + 1 / (1 / 2 - u + ((n : ℝ) + 1)) : ℝ) : ℂ) := by
      intro n; rw [cotTerm]; dsimp only [w]; push_cast; rfl
    simp_rw [hw_inv, hterm, ← Complex.ofReal_sum, ← Complex.ofReal_add, Complex.ofReal_re]
  simp_rw [hlhs] at hcot_re
  have htel : ∀ N : ℕ, 1 / (1 / 2 - u) +
      ∑ n ∈ Finset.range N, (1 / (1 / 2 - u - ((n : ℝ) + 1)) + 1 / (1 / 2 - u + ((n : ℝ) + 1))) =
      (∑ m ∈ Finset.range N, 8 * u / ((2 * (m : ℝ) + 1) ^ 2 - 4 * u ^ 2)) +
        2 / (2 * (N : ℝ) + 1 - 2 * u) := by
    intro N; induction N with
    | zero =>
      simp only [Finset.sum_range_zero, add_zero, zero_add, CharP.cast_eq_zero, mul_zero]
      have h0 : 1 - 2 * u ≠ 0 := by simpa using hsub_ne 0
      have h0' : 1 / 2 - u ≠ 0 := fun h ↦ h0 (by linarith)
      rw [div_eq_div_iff h0' h0]; ring
    | succ N ih =>
      rw [Finset.sum_range_succ, ← add_assoc, ih, Finset.sum_range_succ]
      have hsN := hsub_ne N
      have haN := hadd_ne N
      have hd1 : 1 / 2 - u - ((N : ℝ) + 1) ≠ 0 := fun h ↦ haN (by linarith)
      have hd2 : 1 / 2 - u + ((N : ℝ) + 1) ≠ 0 := fun h ↦ hsub_ne (N + 1) (by push_cast; linarith)
      have hd3 : (2 * (N : ℝ) + 1) ^ 2 - 4 * u ^ 2 ≠ 0 := by
        rw [show (2 * (N : ℝ) + 1) ^ 2 - 4 * u ^ 2 =
          (2 * (N : ℝ) + 1 - 2 * u) * (2 * (N : ℝ) + 1 + 2 * u) by ring]
        exact mul_ne_zero hsN haN
      have hd4 : 2 * ((N + 1 : ℕ) : ℝ) + 1 - 2 * u ≠ 0 := hsub_ne (N + 1)
      have h_l : 1 / (1 / 2 - u - ((N : ℝ) + 1)) = -2 / (2 * (N : ℝ) + 1 + 2 * u) := by
        rw [div_eq_div_iff hd1 haN]; ring
      have h_r : 1 / (1 / 2 - u + ((N : ℝ) + 1)) = 2 / (2 * ((N + 1 : ℕ) : ℝ) + 1 - 2 * u) := by
        rw [div_eq_div_iff hd2 hd4]; push_cast; ring
      have h_m : 2 / (2 * (N : ℝ) + 1 - 2 * u) + (-2 / (2 * (N : ℝ) + 1 + 2 * u)) =
          8 * u / ((2 * (N : ℝ) + 1) ^ 2 - 4 * u ^ 2) := by
        rw [div_add_div _ _ hsN haN, div_eq_div_iff (mul_ne_zero hsN haN) hd3]; ring
      linarith
  simp_rw [htel] at hcot_re
  have hrem_zero : Tendsto (fun N : ℕ ↦ 2 / (2 * (N : ℝ) + 1 - 2 * u)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_atTop_add_const_right _ (1 - 2 * u)
      (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos)).congr fun N ↦ by ring)
  have hsum_u : Tendsto
      (fun N : ℕ ↦ ∑ m ∈ Finset.range N, 8 * u / ((2 * (m : ℝ) + 1) ^ 2 - 4 * u ^ 2))
      atTop (𝓝 (π * tan x)) := by simpa using hcot_re.sub hrem_zero
  have hsum_x : Tendsto
      (fun N : ℕ ↦ ∑ m ∈ Finset.range N, 8 * x / ((2 * (m : ℝ) + 1) ^ 2 * π ^ 2 - 4 * x ^ 2))
      atTop (𝓝 (tan x)) := by
    have hmul := hsum_u.const_mul (1 / π)
    rw [← mul_assoc, one_div_mul_cancel pi_ne_zero, one_mul] at hmul
    exact hmul.congr fun N ↦ by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun m _ ↦ by dsimp [u]; field_simp [pi_ne_zero]
  exact (summable_tan_partial_fraction_aux x).hasSum_iff_tendsto_nat.mpr hsum_x

/-- Equivalent pole-centered form of `hasSum_tan_partial_fraction` for `cos x ≠ 0`:
`∑_{m=0}^∞ 2 * x / (((2 m + 1) * π / 2)^2 - x^2) = tan x`. -/
theorem hasSum_tan_partial_fraction' {x : ℝ} (hcos : cos x ≠ 0) :
    HasSum (fun m : ℕ ↦ 2 * x / (((2 * m + 1 : ℝ) * π / 2) ^ 2 - x ^ 2)) (tan x) :=
  (hasSum_tan_partial_fraction hcos).congr_fun fun m ↦ by
    rw [show ((2 * (m : ℝ) + 1) * π / 2) ^ 2 - x ^ 2 =
        ((2 * (m : ℝ) + 1) ^ 2 * π ^ 2 - 4 * x ^ 2) / 4 by ring, div_div_eq_mul_div,
      show 2 * x * 4 / ((2 * (m : ℝ) + 1) ^ 2 * π ^ 2 - 4 * x ^ 2) =
        8 * x / ((2 * (m : ℝ) + 1) ^ 2 * π ^ 2 - 4 * x ^ 2) by ring]

/-- Mittag-Leffler partial-fraction expansion of `Real.tanh`: for every `x : ℝ`,
`∑_{m=0}^∞ 8 * x / ((2 m + 1)^2 * π^2 + 4 * x^2) = tanh x`. -/
theorem hasSum_tanh_partial_fraction (x : ℝ) :
    HasSum (fun m : ℕ ↦ 8 * x / ((2 * m + 1 : ℝ) ^ 2 * π ^ 2 + 4 * x ^ 2)) (tanh x) := by
  have h := (TauCeti.hasSum_pi_div_two_mul_tanh (2 * x / π)).mul_left (2 / π)
  convert h using 1
  · ext m
    have hden : (2 * x / π) ^ 2 + (2 * (m : ℝ) + 1) ^ 2 ≠ 0 := by positivity
    have hden2 : (2 * (m : ℝ) + 1) ^ 2 * π ^ 2 + 4 * x ^ 2 ≠ 0 := by positivity [pi_pos]
    field_simp [pi_ne_zero, hden, hden2]; ring
  · field_simp [pi_ne_zero]

/-- Equivalent pole-centered form of `hasSum_tanh_partial_fraction` for all `x : ℝ`:
`∑_{m=0}^∞ 2 * x / (((2 m + 1) * π / 2)^2 + x^2) = tanh x`. -/
theorem hasSum_tanh_partial_fraction' (x : ℝ) :
    HasSum (fun m : ℕ ↦ 2 * x / (((2 * m + 1 : ℝ) * π / 2) ^ 2 + x ^ 2)) (tanh x) :=
  (hasSum_tanh_partial_fraction x).congr_fun fun m ↦ by
    rw [show ((2 * (m : ℝ) + 1) * π / 2) ^ 2 + x ^ 2 =
        ((2 * (m : ℝ) + 1) ^ 2 * π ^ 2 + 4 * x ^ 2) / 4 by ring, div_div_eq_mul_div,
      show 2 * x * 4 / ((2 * (m : ℝ) + 1) ^ 2 * π ^ 2 + 4 * x ^ 2) =
        8 * x / ((2 * (m : ℝ) + 1) ^ 2 * π ^ 2 + 4 * x ^ 2) by ring]

/-! ### Maclaurin expansions, quantitative remainder bounds, and boundary divergence -/

private lemma hasSum_odd_pi_geom_row {y s : ℝ} (hy : |y| < π / 2) (hs : |s| ≤ 1) (m : ℕ) :
    HasSum
      (fun j : ℕ ↦ s ^ j * 2 * (2 / ((2 * (m : ℝ) + 1) * π)) ^ (2 * (j + 1)) * y ^ (2 * j + 1))
      (8 * y / ((2 * (m : ℝ) + 1) ^ 2 * π ^ 2 - s * (4 * y ^ 2))) := by
  let d : ℝ := (2 * (m : ℝ) + 1) * π
  have hd_pos : 0 < d := by dsimp only [d]; positivity [pi_pos]
  have hd_ne : d ≠ 0 := hd_pos.ne'
  have hm1 : (1 : ℝ) ≤ 2 * (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hr_lt : (2 * |y| / d) ^ 2 < 1 := by
    have habs : 2 * |y| / d < 1 := (div_lt_one hd_pos).mpr <| by
      calc 2 * |y| < 1 * π := by linarith
        _ ≤ d := mul_le_mul_of_nonneg_right hm1 pi_pos.le
    exact pow_lt_one₀ (by positivity) habs two_ne_zero
  let q : ℝ := s * (2 * y / d) ^ 2
  have hq_norm : ‖q‖ < 1 := by
    dsimp only [q]; rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_div, abs_mul,
      show |(2 : ℝ)| = 2 by norm_num, abs_of_pos hd_pos]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (sq_nonneg _) hs) hr_lt
  have hgeom := (hasSum_geometric_of_norm_lt_one hq_norm).mul_left (8 * y / d ^ 2)
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr fun h ↦ by rw [← h] at hq_norm; norm_num at hq_norm
  have h_goal : HasSum (fun j : ℕ ↦ s ^ j * 2 * (2 / d) ^ (2 * (j + 1)) * y ^ (2 * j + 1))
      (8 * y / (d ^ 2 - s * (4 * y ^ 2))) := by
    convert hgeom using 1
    · ext j
      have hterm_q : (s * (2 * y / d) ^ 2) ^ j = s ^ j * (4 / d ^ 2) ^ j * (y ^ 2) ^ j := by
        rw [mul_pow, show (2 * y / d) ^ 2 = (4 / d ^ 2) * y ^ 2 by rw [div_pow, mul_pow]; ring,
          mul_pow, ← mul_assoc]
      have hterm_d : (2 / d) ^ (2 * (j + 1)) = (4 / d ^ 2) * (4 / d ^ 2) ^ j := by
        rw [show 2 * (j + 1) = 2 + 2 * j by omega, pow_add, pow_mul, div_pow]; norm_num
      have hterm_y : y ^ (2 * j + 1) = y * (y ^ 2) ^ j := by rw [pow_succ', pow_mul]
      dsimp only [q]; rw [hterm_q, hterm_d, hterm_y]; ring
    · have hd_sub : d ^ 2 - s * (4 * y ^ 2) ≠ 0 := fun h0 ↦
        h1q (by dsimp only [q]; rw [div_pow, mul_pow]; field_simp [hd_ne]; linarith)
      dsimp only [q] at h1q ⊢; field_simp [hd_ne, h1q, hd_sub]; ring
  simpa only [d, mul_pow] using h_goal

private lemma hasSum_signed_tanCoeff_succ {x s L : ℝ} (hx : |x| < π / 2) (hs : |s| ≤ 1)
    (hpf : HasSum (fun m : ℕ ↦ 8 * x / ((2 * m + 1 : ℝ) ^ 2 * π ^ 2 - s * (4 * x ^ 2))) L) :
    HasSum (fun j : ℕ ↦ s ^ j * tanCoeff (j + 1) * x ^ (2 * j + 1)) L := by
  let G : ℕ × ℕ → ℝ := fun p ↦
    (1 : ℝ) ^ p.2 * 2 * (2 / ((2 * (p.1 : ℝ) + 1) * π)) ^ (2 * (p.2 + 1)) * |x| ^ (2 * p.2 + 1)
  let F : ℕ × ℕ → ℝ := fun p ↦
    s ^ p.2 * 2 * (2 / ((2 * (p.1 : ℝ) + 1) * π)) ^ (2 * (p.2 + 1)) * x ^ (2 * p.2 + 1)
  have hrow_G : ∀ m : ℕ, HasSum (fun j : ℕ ↦ G (m, j))
      (8 * |x| / ((2 * (m : ℝ) + 1) ^ 2 * π ^ 2 - 4 * |x| ^ 2)) := fun m ↦ by
    simpa [G] using hasSum_odd_pi_geom_row (y := |x|) (s := 1) (by rwa [abs_abs]) (by norm_num) m
  have hcos_abs : cos |x| ≠ 0 := (cos_pos_of_mem_Ioo ⟨by linarith [abs_nonneg x], hx⟩).ne'
  have hG_summable : Summable G := by
    rw [summable_prod_of_nonneg (fun p ↦ by dsimp only [G]; positivity [pi_pos])]
    exact ⟨fun m ↦ (hrow_G m).summable,
      (hasSum_tan_partial_fraction hcos_abs).summable.congr fun m ↦ (hrow_G m).tsum_eq.symm⟩
  have hF_summable : Summable F := hG_summable.of_norm_bounded fun p ↦ by
    dsimp only [F, G]
    have hpos : 0 < 2 / ((2 * (p.1 : ℝ) + 1) * π) := by positivity [pi_pos]
    rw [one_pow, one_mul, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_pow, abs_pow, abs_pow,
      abs_of_pos hpos, show |(2 : ℝ)| = 2 by norm_num]
    nlinarith [pow_le_one₀ (abs_nonneg s) hs (n := p.2),
      show 0 ≤ 2 * (2 / ((2 * (p.1 : ℝ) + 1) * π)) ^ (2 * (p.2 + 1)) * |x| ^ (2 * p.2 + 1)
        by positivity [pi_pos]]
  have hcol_F : ∀ j : ℕ, HasSum (fun m : ℕ ↦ F (m, j))
      (s ^ j * tanCoeff (j + 1) * x ^ (2 * j + 1)) := fun j ↦
    (((hasSum_two_mul_div_odd_pi_pow_tanCoeff (k := j + 1) (by omega)).mul_left (s ^ j)).mul_right
      (x ^ (2 * j + 1))).congr_fun fun m ↦ by dsimp only [F]; ring
  have hiter_row := hF_summable.hasSum.prod_fiberwise (hasSum_odd_pi_geom_row hx hs)
  have hiter_col := ((Equiv.prodComm ℕ ℕ).hasSum_iff.mpr hF_summable.hasSum).prod_fiberwise hcol_F
  rwa [hiter_row.unique hpf] at hiter_col

/-- Zero-indexed Maclaurin power series for `Real.tan x` on `|x| < π / 2`:
`∑_{m=0}^∞ tanCoeff (m + 1) * x^(2 m + 1) = tan x`. -/
theorem hasSum_tan_succ {x : ℝ} (hx : |x| < π / 2) :
    HasSum (fun m : ℕ ↦ tanCoeff (m + 1) * x ^ (2 * m + 1)) (tan x) := by
  have hcos : cos x ≠ 0 := (cos_pos_of_mem_Ioo (abs_lt.mp hx)).ne'
  exact (hasSum_signed_tanCoeff_succ hx (s := 1) (by norm_num)
    ((hasSum_tan_partial_fraction hcos).congr_fun fun m ↦ by rw [one_mul])).congr_fun
      fun m ↦ by simp

/-- Maclaurin power series for `Real.tan x` on `|x| < π / 2`:
`∑_{k=0}^∞ tanCoeff k * x^(2 k - 1) = tan x` (with the `k = 0` summand equal to `0`). -/
theorem hasSum_tan_tanCoeff {x : ℝ} (hx : |x| < π / 2) :
    HasSum (fun k : ℕ ↦ tanCoeff k * x ^ (2 * k - 1)) (tan x) := by
  rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one, tanCoeff_zero, zero_mul, sub_zero]
  exact (hasSum_tan_succ hx).congr_fun fun n ↦ by rw [show 2 * (n + 1) - 1 = 2 * n + 1 by omega]

/-- `tsum` Maclaurin expansion `tan x = ∑' k, tanCoeff k * x ^ (2 * k - 1)` on `|x| < π / 2`. -/
theorem tan_eq_tsum {x : ℝ} (hx : |x| < π / 2) :
    tan x = ∑' k : ℕ, tanCoeff k * x ^ (2 * k - 1) := (hasSum_tan_tanCoeff hx).tsum_eq.symm

/-- Zero-indexed Maclaurin power series for `Real.tanh x` on `|x| < π / 2`:
`∑_{m=0}^∞ tanhCoeff (m + 1) * x^(2 m + 1) = tanh x`. -/
theorem hasSum_tanh_succ {x : ℝ} (hx : |x| < π / 2) :
    HasSum (fun m : ℕ ↦ tanhCoeff (m + 1) * x ^ (2 * m + 1)) (tanh x) :=
  (hasSum_signed_tanCoeff_succ hx (s := -1) (by norm_num)
    ((hasSum_tanh_partial_fraction x).congr_fun fun m ↦ by
      rw [neg_one_mul, sub_neg_eq_add])).congr_fun fun m ↦ by rw [tanhCoeff_def]; simp

/-- Maclaurin power series for `Real.tanh x` on `|x| < π / 2`:
`∑_{k=0}^∞ tanhCoeff k * x^(2 k - 1) = tanh x` (with the `k = 0` summand equal to `0`). -/
theorem hasSum_tanh {x : ℝ} (hx : |x| < π / 2) :
    HasSum (fun k : ℕ ↦ tanhCoeff k * x ^ (2 * k - 1)) (tanh x) := by
  rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one, tanhCoeff_zero, zero_mul, sub_zero]
  exact (hasSum_tanh_succ hx).congr_fun fun n ↦ by rw [show 2 * (n + 1) - 1 = 2 * n + 1 by omega]

/-- `tsum` Maclaurin expansion `tanh x = ∑' k, tanhCoeff k * x ^ (2 * k - 1)` on `|x| < π / 2`. -/
theorem tanh_eq_tsum {x : ℝ} (hx : |x| < π / 2) :
    tanh x = ∑' k : ℕ, tanhCoeff k * x ^ (2 * k - 1) := (hasSum_tanh hx).tsum_eq.symm

private lemma tanCoeff_add_le_pow_mul (N j : ℕ) :
    tanCoeff (j + N + 1) ≤ ((2 / π) ^ 2) ^ j * tanCoeff (N + 1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    calc tanCoeff (j + 1 + N + 1) = tanCoeff ((j + N + 1) + 1) := by congr 1; omega
      _ ≤ (2 / π) ^ 2 * tanCoeff (j + N + 1) := tanCoeff_succ_le (Nat.succ_pos _)
      _ ≤ (2 / π) ^ 2 * (((2 / π) ^ 2) ^ j * tanCoeff (N + 1)) :=
        mul_le_mul_of_nonneg_left ih (sq_nonneg _)
      _ = ((2 / π) ^ 2) ^ (j + 1) * tanCoeff (N + 1) := by rw [pow_succ']; ring

private lemma one_sub_two_mul_div_pi_sq_pos {x : ℝ} (hx : |x| < π / 2) :
    0 < 1 - (2 * x / π) ^ 2 := by
  rw [sub_pos, ← sq_abs, abs_div, abs_mul, show |(2 : ℝ)| = 2 by norm_num, abs_of_pos pi_pos]
  exact pow_lt_one₀ (by positivity [pi_pos]) ((div_lt_one pi_pos).mpr (by linarith)) two_ne_zero

private lemma abs_sub_sum_Icc_le_aux {c : ℕ → ℝ} {x L : ℝ} (hx : |x| < π / 2)
    (hc0 : c 0 = 0) (hc_abs : ∀ k, |c k| = tanCoeff k)
    (hsum : HasSum (fun k : ℕ ↦ c k * x ^ (2 * k - 1)) L) (N : ℕ) :
    |L - ∑ k ∈ Finset.Icc 1 N, c k * x ^ (2 * k - 1)| ≤
      tanCoeff (N + 1) * |x| ^ (2 * N + 1) / (1 - (2 * x / π) ^ 2) := by
  have hrange_eq : ∑ k ∈ Finset.range (N + 1), c k * x ^ (2 * k - 1) =
      ∑ k ∈ Finset.Icc 1 N, c k * x ^ (2 * k - 1) := by
    rw [Finset.range_eq_Ico, show Finset.Ico 0 (N + 1) = insert 0 (Finset.Icc 1 N) by
        ext k; simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_Icc]; omega,
      Finset.sum_insert (by simp), hc0, zero_mul, zero_add]
  have htail : HasSum (fun j : ℕ ↦ c (j + N + 1) * x ^ (2 * (j + N + 1) - 1))
      (L - ∑ k ∈ Finset.Icc 1 N, c k * x ^ (2 * k - 1)) := by
    rw [← hrange_eq]; simpa [add_assoc] using (hasSum_nat_add_iff' (N + 1)).mpr hsum
  have hq_lt : (2 * x / π) ^ 2 < 1 := sub_pos.mp (one_sub_two_mul_div_pi_sq_pos hx)
  have hgeom := (hasSum_geometric_of_lt_one (sq_nonneg _) hq_lt).mul_left
    (tanCoeff (N + 1) * |x| ^ (2 * N + 1))
  have hmaj : ∀ j : ℕ, ‖c (j + N + 1) * x ^ (2 * (j + N + 1) - 1)‖ ≤
      tanCoeff (N + 1) * |x| ^ (2 * N + 1) * ((2 * x / π) ^ 2) ^ j := by
    intro j
    have hpow : ((2 / π) ^ 2) ^ j * |x| ^ (2 * j) = ((2 * x / π) ^ 2) ^ j := by
      rw [pow_mul |x|, sq_abs, ← mul_pow]; congr 1; ring
    rw [Real.norm_eq_abs, abs_mul, hc_abs, abs_pow,
      show 2 * (j + N + 1) - 1 = (2 * N + 1) + 2 * j by omega, pow_add]
    calc tanCoeff (j + N + 1) * (|x| ^ (2 * N + 1) * |x| ^ (2 * j))
        ≤ (((2 / π) ^ 2) ^ j * tanCoeff (N + 1)) * (|x| ^ (2 * N + 1) * |x| ^ (2 * j)) :=
          mul_le_mul_of_nonneg_right (tanCoeff_add_le_pow_mul N j) (by positivity)
      _ = tanCoeff (N + 1) * |x| ^ (2 * N + 1) * (((2 / π) ^ 2) ^ j * |x| ^ (2 * j)) := by ring
      _ = tanCoeff (N + 1) * |x| ^ (2 * N + 1) * ((2 * x / π) ^ 2) ^ j := by rw [hpow]
  have hnorm_sum := hgeom.summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hmaj
  rw [← htail.tsum_eq, ← Real.norm_eq_abs]
  exact (norm_tsum_le_tsum_norm hnorm_sum).trans
    ((hnorm_sum.tsum_le_tsum hmaj hgeom.summable).trans_eq
      (by rw [hgeom.tsum_eq, ← div_eq_mul_inv]))

/-- Sharp next-coefficient remainder bound for `Real.tan` on `|x| < π / 2`: for every `N : ℕ`,
`|tan x - ∑_{k=1}^N tanCoeff k * x^(2 k - 1)|` is bounded by
`tanCoeff (N + 1) * |x|^(2 N + 1) / (1 - (2 x / π)^2)`. -/
theorem abs_tan_sub_sum_le_mul_tanCoeff (N : ℕ) {x : ℝ} (hx : |x| < π / 2) :
    |tan x - ∑ k ∈ Finset.Icc 1 N, tanCoeff k * x ^ (2 * k - 1)| ≤
      tanCoeff (N + 1) * |x| ^ (2 * N + 1) / (1 - (2 * x / π) ^ 2) :=
  abs_sub_sum_Icc_le_aux hx tanCoeff_zero (fun k ↦ abs_of_nonneg (tanCoeff_nonneg k))
    (hasSum_tan_tanCoeff hx) N

/-- Quantitative geometric Taylor remainder bound for `Real.tan` on `|x| < π / 2`:
`|tan x - ∑_{k=1}^N tanCoeff k * x^(2 k - 1)|` is bounded by
`(2 / π)^(2 N) * |x|^(2 N + 1) / (1 - (2 x / π)^2)`. -/
theorem abs_tan_sub_sum_le (N : ℕ) {x : ℝ} (hx : |x| < π / 2) :
    |tan x - ∑ k ∈ Finset.Icc 1 N, tanCoeff k * x ^ (2 * k - 1)| ≤
      (2 / π) ^ (2 * N) * |x| ^ (2 * N + 1) / (1 - (2 * x / π) ^ 2) := by
  have hc := tanCoeff_le_two_div_pi_pow (Nat.succ_pos N)
  rw [show 2 * (N + 1) - 2 = 2 * N by omega] at hc
  exact (abs_tan_sub_sum_le_mul_tanCoeff N hx).trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hc (by positivity)) (one_sub_two_mul_div_pi_sq_pos hx).le)

/-- Sharp next-coefficient remainder bound for `Real.tanh` on `|x| < π / 2`: for every `N : ℕ`,
`|tanh x - ∑_{k=1}^N tanhCoeff k * x^(2 k - 1)|` is bounded by
`tanCoeff (N + 1) * |x|^(2 N + 1) / (1 - (2 x / π)^2)`. -/
theorem abs_tanh_sub_sum_le_mul_tanCoeff (N : ℕ) {x : ℝ} (hx : |x| < π / 2) :
    |tanh x - ∑ k ∈ Finset.Icc 1 N, tanhCoeff k * x ^ (2 * k - 1)| ≤
      tanCoeff (N + 1) * |x| ^ (2 * N + 1) / (1 - (2 * x / π) ^ 2) :=
  abs_sub_sum_Icc_le_aux hx tanhCoeff_zero abs_tanhCoeff (hasSum_tanh hx) N

/-- Quantitative geometric Taylor remainder bound for `Real.tanh` on `|x| < π / 2`:
`|tanh x - ∑_{k=1}^N tanhCoeff k * x^(2 k - 1)|` is bounded by
`(2 / π)^(2 N) * |x|^(2 N + 1) / (1 - (2 x / π)^2)`. -/
theorem abs_tanh_sub_sum_le (N : ℕ) {x : ℝ} (hx : |x| < π / 2) :
    |tanh x - ∑ k ∈ Finset.Icc 1 N, tanhCoeff k * x ^ (2 * k - 1)| ≤
      (2 / π) ^ (2 * N) * |x| ^ (2 * N + 1) / (1 - (2 * x / π) ^ 2) := by
  have hc := tanCoeff_le_two_div_pi_pow (Nat.succ_pos N)
  rw [show 2 * (N + 1) - 2 = 2 * N by omega] at hc
  exact (abs_tanh_sub_sum_le_mul_tanCoeff N hx).trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hc (by positivity)) (one_sub_two_mul_div_pi_sq_pos hx).le)

/-- Uniform general-term lower bound `4 / π < |tanCoeff k * x^(2 k - 1)|` for all `k ≥ 1` whenever
`π / 2 ≤ |x|`. -/
theorem four_div_pi_lt_abs_tanCoeff_mul_pow_of_pi_div_two_le {x : ℝ} (hx : π / 2 ≤ |x|)
    {k : ℕ} (hk : 1 ≤ k) : 4 / π < |tanCoeff k * x ^ (2 * k - 1)| := by
  have hx_pos : 0 < |x| := lt_of_lt_of_le (by positivity [pi_pos]) hx
  have h1 : 1 ≤ (2 / π) * |x| := by rw [div_mul_eq_mul_div, one_le_div pi_pos]; linarith
  rw [abs_mul, abs_of_nonneg (tanCoeff_nonneg k), abs_pow]
  calc 4 / π ≤ (4 / π) * ((2 / π) * |x|) ^ (2 * k - 1) :=
        le_mul_of_one_le_right (by positivity [pi_pos]) (one_le_pow₀ h1)
    _ = ((4 / π) * (2 / π) ^ (2 * k - 1)) * |x| ^ (2 * k - 1) := by rw [mul_pow]; ring
    _ < tanCoeff k * |x| ^ (2 * k - 1) :=
        mul_lt_mul_of_pos_right (four_div_pi_mul_two_div_pi_pow_lt_tanCoeff hk) (by positivity)

/-- Uniform general-term lower bound `4 / π < |tanhCoeff k * x^(2 k - 1)|` for all `k ≥ 1` whenever
`π / 2 ≤ |x|`. -/
theorem four_div_pi_lt_abs_tanhCoeff_mul_pow_of_pi_div_two_le {x : ℝ} (hx : π / 2 ≤ |x|)
    {k : ℕ} (hk : 1 ≤ k) : 4 / π < |tanhCoeff k * x ^ (2 * k - 1)| := by
  rw [abs_mul, abs_tanhCoeff, ← abs_of_nonneg (tanCoeff_nonneg k), ← abs_mul]
  exact four_div_pi_lt_abs_tanCoeff_mul_pow_of_pi_div_two_le hx hk

/-- Divergence of the tangent Maclaurin series at and beyond the boundary `|x| = π / 2`: for
`π / 2 ≤ |x|`, `fun k ↦ tanCoeff k * x ^ (2 * k - 1)` is not summable. -/
theorem not_summable_tanCoeff_of_pi_div_two_le {x : ℝ} (hx : π / 2 ≤ |x|) :
    ¬Summable (fun k : ℕ ↦ tanCoeff k * x ^ (2 * k - 1)) := by
  intro hs
  have hlim : Tendsto (fun k : ℕ ↦ ‖tanCoeff k * x ^ (2 * k - 1)‖) atTop (𝓝 0) := by
    simpa only [norm_zero] using hs.tendsto_atTop_zero.norm
  have hge : ∀ᶠ k : ℕ in atTop, 4 / π ≤ ‖tanCoeff k * x ^ (2 * k - 1)‖ := by
    filter_upwards [eventually_ge_atTop 1] with k hk
    simpa only [Real.norm_eq_abs] using
      (four_div_pi_lt_abs_tanCoeff_mul_pow_of_pi_div_two_le hx hk).le
  linarith [ge_of_tendsto hlim hge, show (0 : ℝ) < 4 / π by positivity [pi_pos]]

/-- Divergence of the hyperbolic tangent Maclaurin series at and beyond the boundary `|x| = π / 2`:
for `π / 2 ≤ |x|`, `fun k ↦ tanhCoeff k * x ^ (2 * k - 1)` is not summable. -/
theorem not_summable_tanhCoeff_of_pi_div_two_le {x : ℝ} (hx : π / 2 ≤ |x|) :
    ¬Summable (fun k : ℕ ↦ tanhCoeff k * x ^ (2 * k - 1)) := by
  intro hs
  have hlim : Tendsto (fun k : ℕ ↦ ‖tanhCoeff k * x ^ (2 * k - 1)‖) atTop (𝓝 0) := by
    simpa only [norm_zero] using hs.tendsto_atTop_zero.norm
  have hge : ∀ᶠ k : ℕ in atTop, 4 / π ≤ ‖tanhCoeff k * x ^ (2 * k - 1)‖ := by
    filter_upwards [eventually_ge_atTop 1] with k hk
    simpa only [Real.norm_eq_abs] using
      (four_div_pi_lt_abs_tanhCoeff_mul_pow_of_pi_div_two_le hx hk).le
  linarith [ge_of_tendsto hlim hge, show (0 : ℝ) < 4 / π by positivity [pi_pos]]

/-- Exact radius-of-convergence characterization for the Maclaurin series of `Real.tan`:
`Summable (fun k ↦ tanCoeff k * x ^ (2 * k - 1)) ↔ |x| < π / 2`. -/
@[simp] theorem summable_tanCoeff_iff {x : ℝ} :
    Summable (fun k : ℕ ↦ tanCoeff k * x ^ (2 * k - 1)) ↔ |x| < π / 2 :=
  ⟨fun hs ↦ by by_contra hge; exact not_summable_tanCoeff_of_pi_div_two_le (not_lt.mp hge) hs,
    fun hx ↦ (hasSum_tan_tanCoeff hx).summable⟩

/-- Exact radius-of-convergence characterization for the Maclaurin series of `Real.tanh`:
`Summable (fun k ↦ tanhCoeff k * x ^ (2 * k - 1)) ↔ |x| < π / 2`. -/
@[simp] theorem summable_tanhCoeff_iff {x : ℝ} :
    Summable (fun k : ℕ ↦ tanhCoeff k * x ^ (2 * k - 1)) ↔ |x| < π / 2 :=
  ⟨fun hs ↦ by by_contra hge; exact not_summable_tanhCoeff_of_pi_div_two_le (not_lt.mp hge) hs,
    fun hx ↦ (hasSum_tanh hx).summable⟩

/-! ### Cauchy-product factorial convolutions -/

private lemma eq_zero_of_hasSum_pow_eq_zero {c : ℕ → ℝ} {R : ℝ} (hR : 0 < R)
    (hc : ∀ t ∈ Ioo 0 R, HasSum (fun n : ℕ ↦ c n * t ^ n) 0) : ∀ m : ℕ, c m = 0 := by
  intro m; induction m using Nat.strong_induction_on with
  | _ m ih =>
    set r : ℝ := R / 2 with hr_def
    have hr_pos : 0 < r := by rw [hr_def]; exact half_pos hR
    have hr_mem : r ∈ Ioo 0 R := ⟨hr_pos, by rw [hr_def]; exact half_lt_self hR⟩
    have hlim : Tendsto (fun n : ℕ ↦ ‖c n * r ^ n‖) atTop (𝓝 0) := by
      simpa only [norm_zero] using (hc r hr_mem).summable.tendsto_atTop_zero.norm
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hlim 1 zero_lt_one
    let B : ℝ := 1 + ∑ k ∈ Finset.range N₀, |c k * r ^ k|
    have hB_pos : 0 < B := by
      dsimp only [B]
      linarith [Finset.sum_nonneg fun k (_ : k ∈ Finset.range N₀) ↦ abs_nonneg (c k * r ^ k)]
    have hterm_le : ∀ n : ℕ, |c n| * r ^ n ≤ B := by
      intro n; rw [← abs_of_pos (pow_pos hr_pos n), ← abs_mul]
      by_cases hn : n < N₀
      · have hle := Finset.single_le_sum (fun k _ ↦ abs_nonneg (c k * r ^ k))
          (Finset.mem_range.mpr hn)
        dsimp only [B]; linarith
      · have hlt := hN₀ n (not_lt.mp hn)
        rw [Real.dist_eq, sub_zero, Real.norm_eq_abs, abs_abs] at hlt
        dsimp only [B]
        linarith [Finset.sum_nonneg fun k (_ : k ∈ Finset.range N₀) ↦ abs_nonneg (c k * r ^ k)]
    by_contra hcm
    have hcm_pos : 0 < |c m| := abs_pos.mpr hcm
    have hbound : ∀ t ∈ Ioo 0 (r / 2), |c m| ≤ (2 * B / r ^ (m + 1)) * t := by
      intro t ht
      have ht_pos : 0 < t := ht.1
      have ht_R : t ∈ Ioo 0 R := ⟨ht.1, by linarith [ht.2, hr_mem.2]⟩
      have hshift := (hasSum_nat_add_iff' (m + 1)).mpr (hc t ht_R)
      have hinit : ∑ k ∈ Finset.range (m + 1), c k * t ^ k = c m * t ^ m := by
        rw [Finset.sum_range_succ, Finset.sum_eq_zero (fun k hk ↦ by
          rw [ih k (Finset.mem_range.mp hk), zero_mul]), zero_add]
      rw [hinit, zero_sub] at hshift
      have hdom_geom := hasSum_geometric_two.mul_left (B * (t / r) ^ (m + 1))
      have hmaj : ∀ j : ℕ, ‖c (j + (m + 1)) * t ^ (j + (m + 1))‖ ≤
          B * (t / r) ^ (m + 1) * (1 / 2 : ℝ) ^ j := by
        intro j
        have htr_le : t / r ≤ 1 / 2 := by rw [div_le_div_iff₀ hr_pos two_pos]; linarith [ht.2]
        have ht_split : t ^ (j + (m + 1)) = r ^ (j + (m + 1)) * (t / r) ^ (j + (m + 1)) := by
          conv_lhs => rw [show t = r * (t / r) from (mul_div_cancel₀ t hr_pos.ne').symm]
          rw [mul_pow]
        rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos ht_pos, ht_split, ← mul_assoc]
        calc (|c (j + (m + 1))| * r ^ (j + (m + 1))) * (t / r) ^ (j + (m + 1))
            ≤ B * (t / r) ^ (j + (m + 1)) :=
              mul_le_mul_of_nonneg_right (hterm_le _) (by positivity)
          _ = B * (t / r) ^ (m + 1) * (t / r) ^ j := by rw [pow_add]; ring
          _ ≤ B * (t / r) ^ (m + 1) * (1 / 2 : ℝ) ^ j :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) htr_le j) (by positivity)
      have hnorm_sum := hdom_geom.summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hmaj
      have habs_le : |-(c m * t ^ m)| ≤ 2 * B * (t / r) ^ (m + 1) := by
        rw [← hshift.tsum_eq, ← Real.norm_eq_abs]
        exact (norm_tsum_le_tsum_norm hnorm_sum).trans
          ((hnorm_sum.tsum_le_tsum hmaj hdom_geom.summable).trans_eq
            (by rw [hdom_geom.tsum_eq]; ring))
      rw [abs_neg, abs_mul, abs_pow, abs_of_pos ht_pos, div_pow, pow_succ' t m] at habs_le
      exact le_of_mul_le_mul_right (habs_le.trans_eq (by ring)) (pow_pos ht_pos m)
    let t₀ : ℝ := min (r / 4) (|c m| * r ^ (m + 1) / (4 * B))
    have h1 := hbound t₀ ⟨lt_min (by positivity) (by positivity),
      lt_of_le_of_lt (min_le_left _ _) (by linarith)⟩
    have h2 : (2 * B / r ^ (m + 1)) * t₀ ≤ |c m| / 2 :=
      (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans_eq
        (by field_simp [(pow_pos hr_pos (m + 1)).ne', hB_pos.ne']; ring)
    linarith

/-- Zero-indexed Cauchy-product factorial convolution from `tanh x * cosh x = sinh x`: for all
`m : ℕ`, `∑_{k=0}^m tanhCoeff (k + 1) / (2 (m - k))! = 1 / (2 m + 1)!`. -/
theorem sum_range_tanhCoeff_succ_div_even_factorial (m : ℕ) :
    ∑ k ∈ Finset.range (m + 1), tanhCoeff (k + 1) / ((2 * (m - k)).factorial : ℝ) =
      1 / ((2 * m + 1).factorial : ℝ) := by
  let a : ℕ → ℝ := fun n ↦
    ∑ k ∈ Finset.range (n + 1), tanhCoeff (k + 1) / ((2 * (n - k)).factorial : ℝ)
  let b : ℕ → ℝ := fun n ↦ 1 / ((2 * n + 1).factorial : ℝ)
  suffices hdiff : a m - b m = 0 by exact sub_eq_zero.mp hdiff
  refine eq_zero_of_hasSum_pow_eq_zero (c := fun n ↦ a n - b n) (R := (π / 2) ^ 2)
    (by positivity [pi_pos]) ?_ m
  intro t ht
  let x : ℝ := √t
  have hx_pos : 0 < x := sqrt_pos.mpr ht.1
  have hx_sq : x ^ 2 = t := sq_sqrt ht.1.le
  have hx_lt : |x| < π / 2 := by
    rw [abs_of_pos hx_pos]
    have h1 : √t < √((π / 2) ^ 2) := sqrt_lt_sqrt ht.1.le ht.2
    rwa [sqrt_sq (by positivity [pi_pos])] at h1
  let f : ℕ → ℝ := fun k ↦ tanhCoeff (k + 1) * x ^ (2 * k + 1)
  let g : ℕ → ℝ := fun j ↦ x ^ (2 * j) / ((2 * j).factorial : ℝ)
  have hf_hasSum : HasSum f (tanh x) := hasSum_tanh_succ hx_lt
  have hg_hasSum : HasSum g (cosh x) := Real.hasSum_cosh x
  have hf_norm : Summable (fun k : ℕ ↦ ‖f k‖) :=
    (hasSum_tan_succ hx_lt).summable.congr fun k ↦ by
      dsimp only [f]; rw [Real.norm_eq_abs, abs_mul, abs_tanhCoeff, abs_pow, abs_of_pos hx_pos]
  have hg_norm : Summable (fun j : ℕ ↦ ‖g j‖) :=
    hg_hasSum.summable.congr fun j ↦ by
      dsimp only [g]; rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hprod_sum : Summable (fun n : ℕ ↦ ∑ k ∈ Finset.range (n + 1), f k * g (n - k)) :=
    summable_sum_mul_range_of_summable_mul (summable_mul_of_summable_norm hf_norm hg_norm)
  have hprod_val : ∑' n : ℕ, (∑ k ∈ Finset.range (n + 1), f k * g (n - k)) = sinh x := by
    rw [← tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hf_norm hg_norm,
      hf_hasSum.tsum_eq, hg_hasSum.tsum_eq, tanh_eq_sinh_div_cosh,
      div_mul_cancel₀ _ (cosh_pos x).ne']
  have ha_hasSum : HasSum (fun n : ℕ ↦ a n * x ^ (2 * n + 1)) (sinh x) :=
    hprod_val ▸ hprod_sum.hasSum.congr_fun fun n ↦ by
      dsimp only [a, f, g]; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [show x ^ (2 * n + 1) = x ^ (2 * k + 1) * x ^ (2 * (n - k)) by
        rw [← pow_add]; congr 1; omega]
      ring
  have hb_hasSum : HasSum (fun n : ℕ ↦ b n * x ^ (2 * n + 1)) (sinh x) :=
    (Real.hasSum_sinh x).congr_fun fun n ↦ by dsimp only [b]; ring
  have hsub := (ha_hasSum.sub hb_hasSum).mul_right x⁻¹
  rw [sub_self, zero_mul] at hsub
  exact hsub.congr_fun fun n ↦ by
    rw [← sub_mul, mul_assoc, pow_succ, mul_assoc, mul_inv_cancel₀ hx_pos.ne', mul_one, pow_mul,
      hx_sq]

/-- Exact finite-sum factorial convolution for `Real.tanhCoeff`: for every `m : ℕ`,
`∑_{k=1}^{m+1} tanhCoeff k / (2 (m + 1 - k))! = 1 / (2 m + 1)!`. -/
theorem sum_Icc_tanhCoeff_div_even_factorial (m : ℕ) :
    ∑ k ∈ Finset.Icc 1 (m + 1), tanhCoeff k / ((2 * (m + 1 - k)).factorial : ℝ) =
      1 / ((2 * m + 1).factorial : ℝ) := by
  rw [← sum_range_tanhCoeff_succ_div_even_factorial m]
  symm
  refine Finset.sum_bij (fun k _ ↦ k + 1)
    (fun k hk ↦ Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hk; omega⟩)
    (fun _ _ _ _ h ↦ by omega)
    (fun b hb ↦ ⟨b - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hb; omega),
      by have := Finset.mem_Icc.mp hb; omega⟩)
    (fun k _ ↦ by rw [Nat.add_sub_add_right])

/-- Full `Finset.range (m + 2)` factorial convolution (including the vanishing `k = 0` term):
`∑_{k=0}^{m+1} tanhCoeff k / (2 (m + 1 - k))! = 1 / (2 m + 1)!`. -/
theorem sum_range_tanhCoeff_div_even_factorial (m : ℕ) :
    ∑ k ∈ Finset.range (m + 2), tanhCoeff k / ((2 * (m + 1 - k)).factorial : ℝ) =
      1 / ((2 * m + 1).factorial : ℝ) := by
  rw [Finset.range_eq_Ico, show Finset.Ico 0 (m + 2) = insert 0 (Finset.Icc 1 (m + 1)) by
      ext k; simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_Icc]; omega,
    Finset.sum_insert (by simp), tanhCoeff_zero, zero_div, zero_add,
    sum_Icc_tanhCoeff_div_even_factorial]

/-- Recursive formula isolating `tanhCoeff (m + 1)` from lower-order coefficients without
referencing Bernoulli numbers:
`tanhCoeff (m + 1) = 1 / (2 m + 1)! - ∑_{k=1}^m tanhCoeff k / (2 (m + 1 - k))!`. -/
theorem tanhCoeff_succ_eq_sub_sum_Icc (m : ℕ) :
    tanhCoeff (m + 1) = 1 / ((2 * m + 1).factorial : ℝ) -
      ∑ k ∈ Finset.Icc 1 m, tanhCoeff k / ((2 * (m + 1 - k)).factorial : ℝ) := by
  have h := sum_Icc_tanhCoeff_div_even_factorial m
  rw [show Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp), tsub_self, mul_zero, Nat.factorial_zero, Nat.cast_one,
      div_one] at h; linarith

/-- Concrete evaluation `tanhCoeff 4 = -17 / 315`. -/
@[simp, grind =] theorem tanhCoeff_four : tanhCoeff 4 = -17 / 315 := by
  rw [tanhCoeff_succ_eq_sub_sum_Icc 3, show Finset.Icc 1 3 = {1, 2, 3} by decide]
  norm_num [Nat.factorial]

/-- Concrete evaluation `tanCoeff 4 = 17 / 315`. -/
@[simp, grind =] theorem tanCoeff_four : tanCoeff 4 = 17 / 315 := by
  rw [tanCoeff_eq_sign_mul_tanhCoeff, tanhCoeff_four]; norm_num

/-- Concrete evaluation `tanhCoeff 5 = 62 / 2835`. -/
@[simp, grind =] theorem tanhCoeff_five : tanhCoeff 5 = 62 / 2835 := by
  rw [tanhCoeff_succ_eq_sub_sum_Icc 4, show Finset.Icc 1 4 = {1, 2, 3, 4} by decide]
  norm_num [Nat.factorial]

/-- Concrete evaluation `tanCoeff 5 = 62 / 2835`. -/
@[simp, grind =] theorem tanCoeff_five : tanCoeff 5 = 62 / 2835 := by
  rw [tanCoeff_eq_sign_mul_tanhCoeff, tanhCoeff_five]; norm_num

/-- Alternating factorial convolution for `Real.tanCoeff` (`tan x * cos x = sin x` form):
`∑_{k=1}^{m+1} (-1)^(m + 1 - k) * tanCoeff k / (2 (m + 1 - k))! = (-1)^m / (2 m + 1)!`. -/
theorem sum_Icc_sign_mul_tanCoeff_div_even_factorial (m : ℕ) : ∑ k ∈ Finset.Icc 1 (m + 1),
    (-1 : ℝ) ^ (m + 1 - k) * tanCoeff k / ((2 * (m + 1 - k)).factorial : ℝ) =
      (-1 : ℝ) ^ m / ((2 * m + 1).factorial : ℝ) := by
  have h := congrArg (((-1 : ℝ) ^ m) * ·) (sum_Icc_tanhCoeff_div_even_factorial m)
  rw [Finset.mul_sum, mul_one_div] at h; rw [← h]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  obtain ⟨hk1, hkm⟩ := Finset.mem_Icc.mp hk
  have hsign : (-1 : ℝ) ^ m * (-1 : ℝ) ^ (k - 1) = (-1 : ℝ) ^ (m + 1 - k) := by
    conv_lhs => rw [show m = (m + 1 - k) + (k - 1) by omega]
    rw [pow_add, mul_assoc, neg_one_pow_mul_self_eq_one, mul_one]
  rw [tanhCoeff_def, ← mul_div_assoc, ← mul_assoc, hsign]

/-- Alternating `(-1)^(k - 1)` factorial convolution for `Real.tanCoeff` over `Icc 1 (m + 1)`. -/
theorem sum_Icc_alt_tanCoeff_div_even_factorial (m : ℕ) : ∑ k ∈ Finset.Icc 1 (m + 1),
    (-1 : ℝ) ^ (k - 1) * tanCoeff k / ((2 * (m + 1 - k)).factorial : ℝ) =
      1 / ((2 * m + 1).factorial : ℝ) := by
  simpa only [tanhCoeff_def] using sum_Icc_tanhCoeff_div_even_factorial m

/-- Zero-indexed alternating factorial convolution for `Real.tanCoeff` over `range (m + 1)`. -/
theorem sum_range_alt_tanCoeff_succ_div_even_factorial (m : ℕ) : ∑ k ∈ Finset.range (m + 1),
    (-1 : ℝ) ^ k * tanCoeff (k + 1) / ((2 * (m - k)).factorial : ℝ) =
      1 / ((2 * m + 1).factorial : ℝ) := by
  simpa only [tanhCoeff_def, Nat.add_sub_cancel] using sum_range_tanhCoeff_succ_div_even_factorial m

end Real
