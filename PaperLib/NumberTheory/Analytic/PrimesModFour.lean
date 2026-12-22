module

public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.LegendreSymbol.ZModChar

import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Totient
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Primes Congruent to `1` and `3` Modulo `4` in Doubling Intervals
This module proves Bertrand's postulate for primes in both primitive residue classes modulo `4`
from first principles under standard Lean axioms, together with sharp small-argument threshold
characterizations and Chebyshev estimates twisted by the non-principal character `ZMod.χ₄`:

1. **Chebyshev's `30`-periodic step kernel (`Chebyshev.chebyshev30Const`)**: using the periodic
   step weight `s₃₀(m) = m - ⌊m/2⌋ - ⌊m/3⌋ - ⌊m/5⌋ + ⌊m/30⌋ ∈ {0, 1}` on the logarithmic summatory
   function `T(y) = ∑_{1 ≤ n ≤ y} log n`, we obtain explicit lower and upper bounds on
   `Chebyshev.psi` (`Chebyshev.psi_ge_chebyshev30`, `Chebyshev.psi_le_chebyshev30`) with main
   constant `A = (7/15) log 2 + (3/10) log 3 + (1/6) log 5 ∈ (0.92129, 0.92130)`.
2. **Twisted Chebyshev sum (`Chebyshev.psiChi4`)**: expanding `∑_{n ≤ y} χ₄(n) log n` by divisor
   summation and differencing at `2x` and `x` yields the explicit dyadic cancellation bound
   `Chebyshev.abs_psiChi4_double_sub_le` with linear coefficient `(82/105) A < (84/105) A`, proving
   existence of primes `p ≡ 1 (mod 4)` and `p ≡ 3 (mod 4)` in `(x, 2x]` for all `x ≥ 10^8`.
3. **Certified Lucas primality ladders and sharp thresholds**: binary modular exponentiation and
   Euler-totient order certification (`Nat.totient_eq_iff_prime`) verify explicit doubling chains
   of primes congruent to `1` and `3` modulo `4` across `[4, 10^8]`, yielding the sharp theorems
   for `n ≥ 7` (`x ≥ 7`), the `3 (mod 4)` threshold `n ≥ 4` (`x ≥ 4`), exact small-`n` criteria,
   and infinitude of primes in both residue classes.

## Main declarations

- `Chebyshev.chebyshev30Const`, `Chebyshev.chebyshev30Const_def`,
  `Chebyshev.chebyshev30Const_gt`, `Chebyshev.chebyshev30Const_lt`: Chebyshev's `30`-step constant
  `A` and six-digit rational enclosure.
- `Chebyshev.psi_le_chebyshev30`, `Chebyshev.psi_ge_of_one_le`, `Chebyshev.psi_le_linear_add_log`:
  explicit lower and upper bounds on `Chebyshev.psi` in terms of `Chebyshev.chebyshev30Const`.
- `Chebyshev.psiChi4`, `Chebyshev.psiChi4_def`, `Chebyshev.psiChi4_apply`,
  `Chebyshev.abs_psiChi4_double_sub_le`: `χ₄`-twisted Chebyshev summatory function and its dyadic
  difference bound.
- `Nat.exists_prime_mod_four_eq_one_in_double`, `Nat.exists_prime_mod_four_eq_three_in_double`,
  `Nat.exists_prime_mod_four_eq_three_in_double_of_four_le`,
  `Nat.exists_prime_mod_four_eq_one_in_half_window`,
  `Nat.exists_prime_mod_four_eq_three_in_half_window`,
  `Nat.exists_prime_mod_four_eq_one_lt_two_mul`,
  `Nat.exists_prime_mod_four_eq_three_lt_two_mul`: Bertrand's postulate modulo `4` on `ℕ`.
- `Nat.not_exists_prime_mod_four_eq_one_in_double_six`,
  `Nat.not_exists_prime_mod_four_eq_three_in_double_three`,
  `Nat.not_exists_prime_mod_four_eq_three_in_double_one`,
  `Nat.not_exists_prime_mod_four_eq_one_in_half_window_twelve`,
  `Nat.not_exists_prime_mod_four_eq_three_in_half_window_six`,
  `Nat.exists_prime_mod_four_eq_one_in_double_iff`,
  `Nat.exists_prime_mod_four_eq_three_in_double_iff`,
  `Nat.exists_prime_mod_four_eq_one_in_half_window_iff`,
  `Nat.exists_prime_mod_four_eq_three_in_half_window_iff`: sharp counterexamples and complete `ℕ`
  characterizations.
- `Nat.infinite_prime_mod_four_eq_one`, `Nat.infinite_prime_mod_four_eq_three`: infinitude of
  primes congruent to `1` and `3` modulo `4`.
- `Real.exists_prime_mod_four_eq_one_in_double`, `Real.exists_prime_mod_four_eq_three_in_double`,
  `Real.exists_prime_mod_four_eq_three_in_double_of_four_le`: Bertrand's postulate modulo `4` on
  real intervals `(x, 2x]`.

## References

* Janko Bra ci c, Bojan Kuzma, *On the diameter of a super-order-commuting graph*,
  arXiv:2401.14335 (2024) (source licensed under CC BY 4.0). -/

public section

open scoped ArithmeticFunction

namespace Chebyshev

/-! ### Chebyshev's 30-step constant and logarithmic summatory estimates -/

/-- Chebyshev's constant `(7 / 15) * log 2 + (3 / 10) * log 3 + (1 / 6) * log 5` arising from the
`30`-periodic step kernel `m - ⌊m/2⌋ - ⌊m/3⌋ - ⌊m/5⌋ + ⌊m/30⌋`. -/
noncomputable def chebyshev30Const : ℝ :=
  (7 / 15 : ℝ) * Real.log 2 + (3 / 10 : ℝ) * Real.log 3 + (1 / 6 : ℝ) * Real.log 5

/-- Definitional expansion of `Chebyshev.chebyshev30Const`. -/
theorem chebyshev30Const_def :
    chebyshev30Const =
      (7 / 15 : ℝ) * Real.log 2 + (3 / 10 : ℝ) * Real.log 3 + (1 / 6 : ℝ) * Real.log 5 := by
  rfl

private lemma chebyshev30Const_eq_linear_logs :
    chebyshev30Const =
      (2113 / 1590 : ℝ) * Real.log 2 +
        (79 / 1590 : ℝ) * Real.log (32805 / 32768 : ℝ) +
        (31 / 1590 : ℝ) * Real.log (15625 / 15552 : ℝ) := by
  have h1 : (32805 : ℝ) = (3 : ℝ) ^ 8 * 5 := by norm_num
  have h2 : (32768 : ℝ) = (2 : ℝ) ^ 15 := by norm_num
  have h3 : (15625 : ℝ) = (5 : ℝ) ^ 6 := by norm_num
  have h4 : (15552 : ℝ) = (2 : ℝ) ^ 6 * (3 : ℝ) ^ 5 := by norm_num
  have hlog1 :
      Real.log (32805 / 32768 : ℝ) = 8 * Real.log 3 + Real.log 5 - 15 * Real.log 2 := by
    rw [Real.log_div (by positivity) (by positivity), h1, h2,
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    ring
  have hlog2 :
      Real.log (15625 / 15552 : ℝ) = 6 * Real.log 5 - 6 * Real.log 2 - 5 * Real.log 3 := by
    rw [Real.log_div (by positivity) (by positivity), h3, h4,
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow]
    ring
  rw [chebyshev30Const_def, hlog1, hlog2]
  ring

/-- Lower rational bound `0.92129 < Chebyshev.chebyshev30Const`. -/
theorem chebyshev30Const_gt : (0.92129 : ℝ) < chebyshev30Const := by
  have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hu1 : (37 / 32805 : ℝ) ≤ Real.log (32805 / 32768 : ℝ) := by
    have h := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 32768 / 32805)
    have hneg : Real.log (32768 / 32805 : ℝ) = -Real.log (32805 / 32768 : ℝ) := by
      rw [← Real.log_inv, inv_div]
    linarith
  have hu2 : (73 / 15625 : ℝ) ≤ Real.log (15625 / 15552 : ℝ) := by
    have h := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 15552 / 15625)
    have hneg : Real.log (15552 / 15625 : ℝ) = -Real.log (15625 / 15552 : ℝ) := by
      rw [← Real.log_inv, inv_div]
    linarith
  rw [chebyshev30Const_eq_linear_logs]
  linarith

/-- Upper rational bound `Chebyshev.chebyshev30Const < 0.92130`. -/
theorem chebyshev30Const_lt : chebyshev30Const < (0.92130 : ℝ) := by
  have hlog2 : Real.log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9
  have hu1 : Real.log (32805 / 32768 : ℝ) ≤ (37 / 32768 : ℝ) := by
    linarith [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 32805 / 32768)]
  have hu2 : Real.log (15625 / 15552 : ℝ) ≤ (73 / 15552 : ℝ) := by
    linarith [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 15625 / 15552)]
  rw [chebyshev30Const_eq_linear_logs]
  linarith

private noncomputable def logSum (y : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, Real.log n

private lemma sum_Icc_sum_divisors_mul (N : ℕ) (f g : ℕ → ℝ) :
    ∑ n ∈ Finset.Icc 1 N, ∑ d ∈ n.divisors, f d * g (n / d) =
      ∑ d ∈ Finset.Icc 1 N, f d * ∑ m ∈ Finset.Icc 1 (N / d), g m := by
  simp_rw [Finset.mul_sum, Finset.sum_sigma']
  refine Finset.sum_bij (fun p _ ↦ ⟨p.2, p.1 / p.2⟩) ?_ ?_ ?_ ?_
  · rintro ⟨n, d⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hp ⊢
    rcases hp with ⟨⟨hn1, hnN⟩, ⟨hdn, _⟩⟩
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdn (by omega)
    have hdn_le : d ≤ n := Nat.le_of_dvd (by omega) hdn
    exact ⟨⟨by omega, by omega⟩, ⟨Nat.div_pos hdn_le hd_pos, Nat.div_le_div_right hnN⟩⟩
  · rintro ⟨n₁, d₁⟩ hp₁ ⟨n₂, d₂⟩ hp₂ h_eq
    simp only [Sigma.mk.inj_iff, heq_eq_eq] at h_eq
    rcases h_eq with ⟨rfl, hdiv⟩
    simp only [Finset.mem_sigma, Nat.mem_divisors] at hp₁ hp₂
    have hn1 : d₁ * (n₁ / d₁) = n₁ := Nat.mul_div_cancel' hp₁.2.1
    have hn2 : d₁ * (n₂ / d₁) = n₂ := Nat.mul_div_cancel' hp₂.2.1
    have hn_eq : n₁ = n₂ := by rw [← hn1, ← hn2, hdiv]
    subst hn_eq
    rfl
  · rintro ⟨d, m⟩ hq
    simp only [Finset.mem_sigma, Finset.mem_Icc] at hq
    rcases hq with ⟨⟨hd1, _⟩, ⟨hm1, hmN⟩⟩
    refine ⟨⟨d * m, d⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors]
      have hdm_le : d * m ≤ N := le_trans (Nat.mul_le_mul_left d hmN) (Nat.mul_div_le N d)
      exact ⟨⟨Nat.mul_pos (by omega) (by omega), hdm_le⟩,
        ⟨dvd_mul_right d m, Nat.mul_ne_zero (by omega) (by omega)⟩⟩
    · simp [Nat.mul_div_right m (by omega : 0 < d)]
  · rintro ⟨_, _⟩ _
    rfl

private lemma logSum_eq_sum_vonMangoldt (y : ℝ) :
    logSum y = ∑ d ∈ Finset.Icc 1 ⌊y⌋₊, Λ d * (⌊y / d⌋₊ : ℝ) := by
  unfold logSum
  have hlog : ∀ n ∈ Finset.Icc 1 ⌊y⌋₊,
      Real.log (n : ℝ) = ∑ d ∈ n.divisors, Λ d * (1 : ℝ) := fun n _ ↦ by
    simp [ArithmeticFunction.vonMangoldt_sum]
  rw [Finset.sum_congr rfl hlog,
    sum_Icc_sum_divisors_mul ⌊y⌋₊ (fun d ↦ Λ d) (fun _ ↦ (1 : ℝ))]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one,
    Nat.floor_div_natCast]

private lemma sum_Icc_log_bounds :
    ∀ N : ℕ, 1 ≤ N →
      (N : ℝ) * Real.log N - N + 1 ≤ ∑ k ∈ Finset.Icc 1 N, Real.log k ∧
        ∑ k ∈ Finset.Icc 1 N, Real.log k ≤ (N : ℝ) * Real.log N - N + 1 + Real.log N := by
  intro N hN
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hk_pos : (0 : ℝ) < k := by positivity
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    rw [Finset.sum_Icc_succ_top (by omega)]
    push_cast
    constructor
    · have h1 := Real.log_le_sub_one_of_pos (div_pos hk1_pos hk_pos)
      rw [Real.log_div hk1_pos.ne' hk_pos.ne'] at h1
      have hmul := mul_le_mul_of_nonneg_left h1 hk_pos.le
      have hsimpl : (k : ℝ) * (((k : ℝ) + 1) / k - 1) = 1 := by field_simp; ring
      linarith [ih.1]
    · have h1 := Real.log_le_sub_one_of_pos (div_pos hk_pos hk1_pos)
      rw [Real.log_div hk_pos.ne' hk1_pos.ne'] at h1
      have hmul := mul_le_mul_of_nonneg_left h1 hk1_pos.le
      have hsimpl : ((k : ℝ) + 1) * ((k : ℝ) / ((k : ℝ) + 1) - 1) = -1 := by field_simp; ring
      linarith [ih.2]

private lemma logSum_sub_stirling_bounds {y : ℝ} (hy : 0 ≤ y) :
    -(max (Real.log y) 0 + 1) ≤ logSum y - (y * Real.log y - y + 1) ∧
      logSum y - (y * Real.log y - y + 1) ≤ max (Real.log y) 0 ∧
      (1 ≤ y → -Real.log y ≤ logSum y - (y * Real.log y - y + 1)) := by
  by_cases hy1 : y < 1
  · have hfloor : ⌊y⌋₊ < 2 := by rw [Nat.floor_lt hy]; push_cast; linarith
    have hT : logSum y = 0 := by unfold logSum; interval_cases ⌊y⌋₊ <;> simp
    have hmax : max (Real.log y) 0 = 0 := max_eq_right (Real.log_nonpos hy hy1.le)
    rw [hT, hmax, zero_add]
    rcases eq_or_lt_of_le hy with rfl | hy_pos
    · simp
    · have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hy_pos)
      rw [Real.log_inv] at h1
      have hmul := mul_le_mul_of_nonneg_left h1 hy_pos.le
      have hsimpl : y * (y⁻¹ - 1) = 1 - y := by field_simp
      have hylog_nonpos : y * Real.log y ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hy_pos.le (Real.log_nonpos hy_pos.le hy1.le)
      exact ⟨by linarith, by linarith, fun h ↦ absurd h hy1.not_ge⟩
  · push Not at hy1
    have hmax : max (Real.log y) 0 = Real.log y := max_eq_left (Real.log_nonneg hy1)
    rw [hmax]
    set N := ⌊y⌋₊
    have hN1 : 1 ≤ N := Nat.le_floor (by exact_mod_cast hy1)
    have hN_pos : (0 : ℝ) < N := by positivity
    have hy_pos : (0 : ℝ) < y := by positivity
    have hNy : (N : ℝ) ≤ y := Nat.floor_le hy
    have hyN1 : y ≤ (N : ℝ) + 1 := (Nat.lt_floor_add_one y).le
    have hS := sum_Icc_log_bounds N hN1
    have hlogN_nonneg : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN1)
    have hlog_y_nonneg : 0 ≤ Real.log y := Real.log_nonneg hy1
    have hlog_le : Real.log N ≤ Real.log y := Real.log_le_log hN_pos hNy
    have hlo : (y - 1) * Real.log y - y ≤ (N : ℝ) * Real.log N - N := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos hy_pos hN_pos)
      rw [Real.log_div hy_pos.ne' hN_pos.ne'] at h1
      have hmul := mul_le_mul_of_nonneg_left h1 hN_pos.le
      have hsimpl : (N : ℝ) * (y / N - 1) = y - N := by field_simp
      have h2 : (y - 1) * Real.log y ≤ (N : ℝ) * Real.log y :=
        mul_le_mul_of_nonneg_right (by linarith) hlog_y_nonneg
      linarith
    have hhi : (N : ℝ) * Real.log N - N ≤ y * Real.log y - y := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos hN_pos hy_pos)
      rw [Real.log_div hN_pos.ne' hy_pos.ne'] at h1
      have hmul := mul_le_mul_of_nonneg_left h1 hy_pos.le
      have hsimpl : y * ((N : ℝ) / y - 1) = (N : ℝ) - y := by field_simp
      have h2 : (N : ℝ) * Real.log N ≤ y * Real.log N :=
        mul_le_mul_of_nonneg_right hNy hlogN_nonneg
      linarith
    change -(Real.log y + 1) ≤ ∑ k ∈ Finset.Icc 1 N, Real.log k - (y * Real.log y - y + 1) ∧
      ∑ k ∈ Finset.Icc 1 N, Real.log k - (y * Real.log y - y + 1) ≤ Real.log y ∧
      (1 ≤ y → -Real.log y ≤ ∑ k ∈ Finset.Icc 1 N, Real.log k - (y * Real.log y - y + 1))
    exact ⟨by linarith [hS.1], by linarith [hS.2], fun _ ↦ by linarith [hS.1]⟩

private lemma abs_logSum_sub_le {y : ℝ} (hy : 0 ≤ y) :
    |logSum y - (y * Real.log y - y)| ≤ Real.log (max y 1) + 1 := by
  have hb := logSum_sub_stirling_bounds hy
  have hlog : max (Real.log y) 0 = Real.log (max y 1) := by
    by_cases hy1 : y ≤ 1
    · rw [max_eq_right (Real.log_nonpos hy hy1), max_eq_right hy1, Real.log_one]
    · push Not at hy1
      rw [max_eq_left (Real.log_nonneg hy1.le), max_eq_left hy1.le]
  rw [← hlog, abs_le]
  exact ⟨by linarith [hb.1, Real.log_nonneg (le_max_right y 1)], by linarith [hb.2.1]⟩

private def s30 (m : ℕ) : ℤ :=
  (m : ℤ) - ((m / 2 : ℕ) : ℤ) - ((m / 3 : ℕ) : ℤ) - ((m / 5 : ℕ) : ℤ) + ((m / 30 : ℕ) : ℤ)

private lemma s30_bounds (m : ℕ) : 0 ≤ s30 m ∧ s30 m ≤ 1 := by
  unfold s30; omega

private lemma s30_eq_one {m : ℕ} (hm1 : 1 ≤ m) (hm5 : m ≤ 5) : s30 m = 1 := by
  unfold s30; omega

private noncomputable def chebyshevE (x : ℝ) : ℝ :=
  logSum x - logSum (x / 2) - logSum (x / 3) - logSum (x / 5) + logSum (x / 30)

private lemma le_floor_div_iff {y : ℝ} (hy : 0 ≤ y) {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k) :
    k ≤ ⌊y / d⌋₊ ↔ d ≤ ⌊y / k⌋₊ := by
  have hd_pos : (0 : ℝ) < d := by positivity
  have hk_pos : (0 : ℝ) < k := by positivity
  rw [Nat.le_floor_iff (div_nonneg hy hd_pos.le), le_div_iff₀ hd_pos, mul_comm,
    ← le_div_iff₀ hk_pos, Nat.le_floor_iff (div_nonneg hy hk_pos.le)]

private lemma logSum_div_eq_sum_full {x : ℝ} (hx : 0 ≤ x) {k : ℕ} (hk : 1 ≤ k) :
    logSum (x / k) = ∑ d ∈ Finset.Icc 1 ⌊x⌋₊, Λ d * ((⌊x / d⌋₊ / k : ℕ) : ℝ) := by
  rw [logSum_eq_sum_vonMangoldt]
  have hsub : Finset.Icc 1 ⌊x / k⌋₊ ⊆ Finset.Icc 1 ⌊x⌋₊ :=
    Finset.Icc_subset_Icc_right (Nat.floor_mono (div_le_self hx (by exact_mod_cast hk)))
  rw [Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [div_right_comm, Nat.floor_div_natCast]
  · intro d hd hnot
    simp only [Finset.mem_Icc] at hd hnot
    have hzero : ⌊x / k / d⌋₊ = 0 := by
      rw [div_right_comm, Nat.floor_div_natCast, Nat.div_eq_zero_iff]
      right
      by_contra hle
      push Not at hle
      have := (le_floor_div_iff hx hd.1 hk).mp hle
      omega
    simp [hzero]

private lemma chebyshevE_eq_sum {x : ℝ} (hx : 0 ≤ x) :
    chebyshevE x = ∑ d ∈ Finset.Icc 1 ⌊x⌋₊, Λ d * (s30 ⌊x / d⌋₊ : ℝ) := by
  unfold chebyshevE
  have h1 : logSum x = ∑ d ∈ Finset.Icc 1 ⌊x⌋₊, Λ d * (⌊x / d⌋₊ : ℝ) :=
    logSum_eq_sum_vonMangoldt x
  have h2 : logSum (x / 2) = ∑ d ∈ Finset.Icc 1 ⌊x⌋₊, Λ d * ((⌊x / d⌋₊ / 2 : ℕ) : ℝ) := by
    simpa using logSum_div_eq_sum_full hx (by norm_num : 1 ≤ 2)
  have h3 : logSum (x / 3) = ∑ d ∈ Finset.Icc 1 ⌊x⌋₊, Λ d * ((⌊x / d⌋₊ / 3 : ℕ) : ℝ) := by
    simpa using logSum_div_eq_sum_full hx (by norm_num : 1 ≤ 3)
  have h5 : logSum (x / 5) = ∑ d ∈ Finset.Icc 1 ⌊x⌋₊, Λ d * ((⌊x / d⌋₊ / 5 : ℕ) : ℝ) := by
    simpa using logSum_div_eq_sum_full hx (by norm_num : 1 ≤ 5)
  have h30 : logSum (x / 30) = ∑ d ∈ Finset.Icc 1 ⌊x⌋₊, Λ d * ((⌊x / d⌋₊ / 30 : ℕ) : ℝ) := by
    simpa using logSum_div_eq_sum_full hx (by norm_num : 1 ≤ 30)
  rw [h1, h2, h3, h5, h30]
  simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  simp only [s30, Int.cast_add, Int.cast_sub, Int.cast_natCast]
  ring

private lemma psi_eq_sum_Icc_one (y : ℝ) :
    ψ y = ∑ d ∈ Finset.Icc 1 ⌊y⌋₊, Λ d := by
  rw [Chebyshev.psi_eq_sum_Icc]
  have hsub : Finset.Icc 1 ⌊y⌋₊ ⊆ Finset.Icc 0 ⌊y⌋₊ :=
    Finset.Icc_subset_Icc_left (Nat.zero_le 1)
  rw [← Finset.sum_subset hsub]
  intro d hd0 hnot
  simp only [Finset.mem_Icc] at hd0 hnot
  have hd_eq : d = 0 := by omega
  subst hd_eq
  simp

private lemma psi_sub_psi_eq_sum_Ioc {a b : ℝ} (hab : a ≤ b) :
    ψ b - ψ a = ∑ d ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, Λ d := by
  rw [psi_eq_sum_Icc_one, psi_eq_sum_Icc_one]
  have hfloor : ⌊a⌋₊ ≤ ⌊b⌋₊ := Nat.floor_mono hab
  have hunion : Finset.Icc 1 ⌊a⌋₊ ∪ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊ = Finset.Icc 1 ⌊b⌋₊ := by
    ext d; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]; omega
  have hdisj : Disjoint (Finset.Icc 1 ⌊a⌋₊) (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊) := by
    rw [Finset.disjoint_left]
    intro d hd1 hd2; simp only [Finset.mem_Icc, Finset.mem_Ioc] at hd1 hd2; omega
  rw [← hunion, Finset.sum_union hdisj]
  ring

private lemma chebyshevE_le_psi {x : ℝ} (hx : 0 ≤ x) :
    chebyshevE x ≤ ψ x := by
  rw [chebyshevE_eq_sum hx, psi_eq_sum_Icc_one]
  refine Finset.sum_le_sum fun d _ ↦ ?_
  have hs_real : (s30 ⌊x / d⌋₊ : ℝ) ≤ 1 := by exact_mod_cast (s30_bounds ⌊x / d⌋₊).2
  calc Λ d * (s30 ⌊x / d⌋₊ : ℝ) ≤ Λ d * 1 :=
        mul_le_mul_of_nonneg_left hs_real ArithmeticFunction.vonMangoldt_nonneg
    _ = Λ d := mul_one _

private lemma psi_sub_psi_div_six_le_chebyshevE {x : ℝ} (hx : 0 ≤ x) :
    ψ x - ψ (x / 6) ≤ chebyshevE x := by
  rw [psi_sub_psi_eq_sum_Ioc (by linarith : x / 6 ≤ x), chebyshevE_eq_sum hx]
  have hsub : Finset.Ioc ⌊x / 6⌋₊ ⌊x⌋₊ ⊆ Finset.Icc 1 ⌊x⌋₊ := fun d hd ↦ by
    simp only [Finset.mem_Ioc, Finset.mem_Icc] at hd ⊢; omega
  calc ∑ d ∈ Finset.Ioc ⌊x / 6⌋₊ ⌊x⌋₊, Λ d
      = ∑ d ∈ Finset.Ioc ⌊x / 6⌋₊ ⌊x⌋₊, Λ d * (s30 ⌊x / d⌋₊ : ℝ) := by
        refine Finset.sum_congr rfl fun d hd ↦ ?_
        simp only [Finset.mem_Ioc] at hd
        have hd1 : 1 ≤ d := by omega
        have hm1 : 1 ≤ ⌊x / d⌋₊ := by
          have h := (le_floor_div_iff hx hd1 (by norm_num : 1 ≤ 1)).mpr
          simp only [Nat.cast_one, div_one] at h
          exact h hd.2
        have hm5 : ⌊x / d⌋₊ ≤ 5 := by
          by_contra h6
          push Not at h6
          have h := (le_floor_div_iff hx hd1 (by norm_num : 1 ≤ 6)).mp h6
          have h6_eq : ⌊x / (6 : ℕ)⌋₊ = ⌊x / 6⌋₊ := by norm_num
          omega
        rw [s30_eq_one hm1 hm5]
        simp
    _ ≤ ∑ d ∈ Finset.Icc 1 ⌊x⌋₊, Λ d * (s30 ⌊x / d⌋₊ : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun d _ _ ↦
          mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
            (by exact_mod_cast (s30_bounds ⌊x / d⌋₊).1)

private lemma abs_chebyshevE_sub_le {x : ℝ} (hx : 0 ≤ x) :
    |chebyshevE x - chebyshev30Const * x| ≤ 5 * Real.log (max x 1) + 5 := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · unfold chebyshevE logSum; simp
  · have hmain :
        (x * Real.log x - x) -
          (x / 2 * Real.log (x / 2) - x / 2) -
          (x / 3 * Real.log (x / 3) - x / 3) -
          (x / 5 * Real.log (x / 5) - x / 5) +
          (x / 30 * Real.log (x / 30) - x / 30) = chebyshev30Const * x := by
      have h30 : (30 : ℝ) = 2 * 3 * 5 := by norm_num
      rw [Real.log_div hx_pos.ne' (by positivity),
        Real.log_div hx_pos.ne' (by positivity),
        Real.log_div hx_pos.ne' (by positivity),
        Real.log_div hx_pos.ne' (by positivity),
        h30, Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity), chebyshev30Const_def]
      ring
    have hb1 := abs_logSum_sub_le hx
    have hb2 := abs_logSum_sub_le (div_nonneg hx (by positivity : (0 : ℝ) ≤ 2))
    have hb3 := abs_logSum_sub_le (div_nonneg hx (by positivity : (0 : ℝ) ≤ 3))
    have hb5 := abs_logSum_sub_le (div_nonneg hx (by positivity : (0 : ℝ) ≤ 5))
    have hb30 := abs_logSum_sub_le (div_nonneg hx (by positivity : (0 : ℝ) ≤ 30))
    have hlog_mono : ∀ {c : ℝ}, 1 ≤ c → Real.log (max (x / c) 1) ≤ Real.log (max x 1) :=
      fun hc ↦ Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
        (max_le_max_right 1 (div_le_self hx hc))
    have hm2 := hlog_mono (by norm_num : (1 : ℝ) ≤ 2)
    have hm3 := hlog_mono (by norm_num : (1 : ℝ) ≤ 3)
    have hm5 := hlog_mono (by norm_num : (1 : ℝ) ≤ 5)
    have hm30 := hlog_mono (by norm_num : (1 : ℝ) ≤ 30)
    unfold chebyshevE
    rw [← hmain]
    rw [abs_le] at hb1 hb2 hb3 hb5 hb30 ⊢
    constructor <;> linarith

/-- Explicit Chebyshev lower bound for all `x ≥ 0` via Chebyshev's `30`-periodic step kernel. -/
private theorem psi_ge_chebyshev30 {x : ℝ} (hx : 0 ≤ x) :
    chebyshev30Const * x - 5 * Real.log (max x 1) - 5 ≤ ψ x := by
  linarith [chebyshevE_le_psi hx, (abs_le.mp (abs_chebyshevE_sub_le hx)).1]

/-- Explicit Chebyshev upper bound for all `x ≥ 1` via telescoping
`ψ(x / 6^j) - ψ(x / 6^(j+1))`. -/
theorem psi_le_chebyshev30 {x : ℝ} (hx : 1 ≤ x) :
    ψ x ≤ (6 / 5 : ℝ) * chebyshev30Const * x + 5 * (Real.log x + 1) ^ 2 := by
  set K := ⌊Real.log x⌋₊ + 1
  have hlog_nonneg : 0 ≤ Real.log x := Real.log_nonneg hx
  have hK_gt : Real.log x < (K : ℝ) := by
    push_cast [K]; exact Nat.lt_floor_add_one (Real.log x)
  have hK_le : (K : ℝ) ≤ Real.log x + 1 := by
    push_cast [K]; linarith [Nat.floor_le hlog_nonneg]
  have hlog6_gt_one : (1 : ℝ) < Real.log 6 := by
    have hexp : Real.exp 1 < 6 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    simpa using Real.log_lt_log (Real.exp_pos 1) hexp
  have hx_lt_pow : x < (6 : ℝ) ^ K := by
    have hlog_lt : Real.log x < Real.log ((6 : ℝ) ^ K) := by
      rw [Real.log_pow]
      have hK_pos : (0 : ℝ) < K := by positivity
      nlinarith
    exact (Real.log_lt_log_iff (by positivity) (by positivity)).mp hlog_lt
  have hpsi_tail : ψ (x / (6 : ℝ) ^ K) = 0 := by
    refine Chebyshev.psi_eq_zero_of_lt_two ?_
    linarith [(div_lt_one (by positivity : (0 : ℝ) < (6 : ℝ) ^ K)).mpr hx_lt_pow]
  have hstep : ∀ j : ℕ,
      ψ (x / (6 : ℝ) ^ j) - ψ (x / (6 : ℝ) ^ (j + 1)) ≤
        chebyshev30Const * x * ((1 / 6 : ℝ) ^ j) + (5 * Real.log x + 5) := by
    intro j
    have hy_nonneg : 0 ≤ x / (6 : ℝ) ^ j := by positivity
    have hdiv : (x / (6 : ℝ) ^ j) / 6 = x / (6 : ℝ) ^ (j + 1) := by rw [div_div, ← pow_succ]
    have h1 := psi_sub_psi_div_six_le_chebyshevE hy_nonneg
    rw [hdiv] at h1
    have h2 := (abs_le.mp (abs_chebyshevE_sub_le hy_nonneg)).2
    have hmax : Real.log (max (x / (6 : ℝ) ^ j) 1) ≤ Real.log x :=
      Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
        (max_le (div_le_self (by positivity) (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 6))) hx)
    have hpow : chebyshev30Const * (x / (6 : ℝ) ^ j) =
        chebyshev30Const * x * ((1 / 6 : ℝ) ^ j) := by rw [one_div, inv_pow]; ring
    linarith
  have htele :
      ψ x - ψ (x / (6 : ℝ) ^ K) =
        ∑ j ∈ Finset.range K, (ψ (x / (6 : ℝ) ^ j) - ψ (x / (6 : ℝ) ^ (j + 1))) := by
    simpa using (Finset.sum_range_sub' (fun j ↦ ψ (x / (6 : ℝ) ^ j)) K).symm
  have hsum_le :
      ψ x ≤
        chebyshev30Const * x * (∑ j ∈ Finset.range K, (1 / 6 : ℝ) ^ j) +
          (K : ℝ) * (5 * Real.log x + 5) := by
    have h := Finset.sum_le_sum fun j (_ : j ∈ Finset.range K) ↦ hstep j
    rw [← htele, hpsi_tail, sub_zero, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
    exact h
  have hgeom : ∑ j ∈ Finset.range K, (1 / 6 : ℝ) ^ j ≤ 6 / 5 := by
    rw [geom_sum_eq (by norm_num : (1 / 6 : ℝ) ≠ 1)]
    have hpow_nonneg : (0 : ℝ) ≤ (1 / 6 : ℝ) ^ K := by positivity
    have hident : ((1 / 6 : ℝ) ^ K - 1) / (1 / 6 - 1) = (6 / 5 : ℝ) * (1 - (1 / 6 : ℝ) ^ K) := by
      ring
    linarith
  have hA_nonneg : 0 ≤ chebyshev30Const * x := by nlinarith [chebyshev30Const_gt]
  have hmain := mul_le_mul_of_nonneg_left hgeom hA_nonneg
  have herr : (K : ℝ) * (5 * Real.log x + 5) ≤ 5 * (Real.log x + 1) ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_right hK_le (by positivity : 0 ≤ 5 * Real.log x + 5)
    nlinarith
  linarith

private lemma chebyshevE_bounds_of_one_le {x : ℝ} (hx : 1 ≤ x) :
    chebyshev30Const * x - 5 * Real.log x - 2 ≤ chebyshevE x ∧
      chebyshevE x ≤ chebyshev30Const * x + 5 * Real.log x + 2 := by
  have hx0 : 0 < x := by linarith
  have hcomb : (x * Real.log x - x + 1) - (x / 2 * Real.log (x / 2) - x / 2 + 1) -
      (x / 3 * Real.log (x / 3) - x / 3 + 1) - (x / 5 * Real.log (x / 5) - x / 5 + 1) +
      (x / 30 * Real.log (x / 30) - x / 30 + 1) = chebyshev30Const * x - 1 := by
    rw [Real.log_div hx0.ne' (by norm_num), Real.log_div hx0.ne' (by norm_num),
      Real.log_div hx0.ne' (by norm_num), Real.log_div hx0.ne' (by norm_num),
      show (30 : ℝ) = 2 * 3 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num), chebyshev30Const_def]; ring
  have hmlog : ∀ d : ℝ, 1 ≤ d → max (Real.log (x / d)) 0 ≤ Real.log x := fun d hd ↦
    max_le (Real.log_le_log (div_pos hx0 (by linarith)) (div_le_self hx0.le hd))
      (Real.log_nonneg hx)
  have b1 := logSum_sub_stirling_bounds hx0.le
  have b2 := logSum_sub_stirling_bounds (by positivity : 0 ≤ x / 2)
  have b3 := logSum_sub_stirling_bounds (by positivity : 0 ≤ x / 3)
  have b5 := logSum_sub_stirling_bounds (by positivity : 0 ≤ x / 5)
  have b30 := logSum_sub_stirling_bounds (by positivity : 0 ≤ x / 30)
  have m1 : max (Real.log x) 0 = Real.log x := max_eq_left (Real.log_nonneg hx)
  have m2 := hmlog 2 (by norm_num); have m3 := hmlog 3 (by norm_num)
  have m5 := hmlog 5 (by norm_num); have m30 := hmlog 30 (by norm_num)
  have h1 := b1.2.2 hx
  unfold chebyshevE; exact ⟨by linarith, by linarith⟩

private lemma chebyshevE_le_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    chebyshevE x ≤ chebyshev30Const * x + 5 * max (Real.log x) 0 + 2 := by
  rcases lt_or_ge x 1 with hx1 | hx1
  · have hz : ∀ {y : ℝ}, y < 1 → logSum y = 0 := fun {y} hy ↦ by
      unfold logSum; rw [Nat.floor_eq_zero.mpr hy]; simp
    have he0 : chebyshevE x = 0 := by
      unfold chebyshevE; rw [hz hx1, hz (by linarith), hz (by linarith),
        hz (by linarith), hz (by linarith)]; ring
    rw [he0]; nlinarith [chebyshev30Const_gt, le_max_right (Real.log x) 0]
  · rw [max_eq_left (Real.log_nonneg hx1)]; exact (chebyshevE_bounds_of_one_le hx1).2

/-- Explicit elementary lower bound on `Chebyshev.psi x` for all `x ≥ 1`, proved via
Chebyshev's `30`-adic combination. -/
theorem psi_ge_of_one_le {x : ℝ} (hx : 1 ≤ x) :
    (921 / 1000 : ℝ) * x - 5 * Real.log x - 2 ≤ Chebyshev.psi x := by
  nlinarith [(chebyshevE_bounds_of_one_le hx).1, chebyshevE_le_psi (by linarith : 0 ≤ x),
    chebyshev30Const_gt]

/-- Explicit elementary upper bound on `Chebyshev.psi x` for all `x ≥ 1`, obtained by iterating
`Chebyshev.psi t ≤ E(t) + Chebyshev.psi (t / 6)` three times. -/
theorem psi_le_linear_add_log {x : ℝ} (hx : 1 ≤ x) :
    Chebyshev.psi x ≤ (1127 / 1000 : ℝ) * x + 15 * Real.log x + 6 := by
  have hx0 : 0 ≤ x := by linarith
  have hs1 := psi_sub_psi_div_six_le_chebyshevE hx0
  have hs2 := psi_sub_psi_div_six_le_chebyshevE (by positivity : 0 ≤ x / 6)
  have hs3 := psi_sub_psi_div_six_le_chebyshevE (by positivity : 0 ≤ x / 36)
  rw [div_div, show (6 : ℝ) * 6 = 36 by norm_num] at hs2
  rw [div_div, show (36 : ℝ) * 6 = 216 by norm_num] at hs3
  have htail := Chebyshev.psi_le_const_mul_self (by positivity : 0 ≤ x / 216)
  rw [show Real.log 4 = 2 * Real.log 2 by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num] at htail
  have hm : ∀ d : ℝ, 1 ≤ d → max (Real.log (x / d)) 0 ≤ Real.log x := fun d hd ↦
    max_le (Real.log_le_log (div_pos (by linarith) (by linarith)) (div_le_self hx0 hd))
      (Real.log_nonneg hx)
  nlinarith [(chebyshevE_bounds_of_one_le hx).2,
    chebyshevE_le_of_nonneg (by positivity : 0 ≤ x / 6),
    chebyshevE_le_of_nonneg (by positivity : 0 ≤ x / 36),
    hm 6 (by norm_num), hm 36 (by norm_num), chebyshev30Const_lt, Real.log_two_lt_d9]

/-! ### Twisted Chebyshev sum with `ZMod.χ₄` and dyadic cancellation -/

/-- The `χ₄`-twisted Chebyshev summatory function `∑_{1 ≤ n ≤ x} Λ(n) χ₄(n)`. -/
noncomputable def psiChi4 (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, Λ n * (ZMod.χ₄ n : ℝ)

/-- Unapplied definitional equation for `Chebyshev.psiChi4`. -/
theorem psiChi4_def :
    psiChi4 = fun x ↦ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, Λ n * (ZMod.χ₄ n : ℝ) := by
  rfl

/-- Pointwise evaluation of `Chebyshev.psiChi4`. -/
@[simp, grind =]
theorem psiChi4_apply (x : ℝ) :
    psiChi4 x = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, Λ n * (ZMod.χ₄ n : ℝ) := by
  rfl

private def sChi4Nat (M : ℕ) : ℝ :=
  ∑ m ∈ Finset.Icc 1 M, (ZMod.χ₄ m : ℝ)

private lemma chi4_nat_vals (n : ℕ) :
    (ZMod.χ₄ n : ℝ) = if n % 2 = 0 then 0 else if n % 4 = 1 then 1 else -1 := by
  rw [ZMod.χ₄_nat_eq_if_mod_four]
  split_ifs <;> norm_num

private lemma abs_chi4_le_one (n : ℕ) : |(ZMod.χ₄ n : ℝ)| ≤ 1 := by
  rw [chi4_nat_vals]; split_ifs <;> norm_num

private lemma sChi4Nat_add_four (M : ℕ) : sChi4Nat (M + 4) = sChi4Nat M := by
  unfold sChi4Nat
  have h1 : M + 4 = (M + 3) + 1 := by omega
  have h2 : M + 3 = (M + 2) + 1 := by omega
  have h3 : M + 2 = (M + 1) + 1 := by omega
  rw [h1, Finset.sum_Icc_succ_top (by omega), h2, Finset.sum_Icc_succ_top (by omega),
    h3, Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega)]
  simp only [chi4_nat_vals]
  have hm : M % 4 = 0 ∨ M % 4 = 1 ∨ M % 4 = 2 ∨ M % 4 = 3 := by omega
  rcases hm with h | h | h | h <;> · split_ifs <;> first | omega | linarith

private lemma sChi4Nat_eq_ite (M : ℕ) :
    sChi4Nat M = if M % 4 = 1 ∨ M % 4 = 2 then 1 else 0 := by
  induction M using Nat.strong_induction_on with
  | ind M ih =>
    by_cases hM : M < 4
    · interval_cases M <;> simp [sChi4Nat, Finset.sum_Icc_succ_top]
    · have h_eq : M = (M - 4) + 4 := by omega
      have hmod : (M - 4) % 4 = M % 4 := by omega
      rw [h_eq, sChi4Nat_add_four, ih (M - 4) (by omega), hmod, ← h_eq]

private noncomputable def logSumChi4 (y : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, (ZMod.χ₄ n : ℝ) * Real.log n

private lemma logSumChi4_eq_sum (y : ℝ) :
    logSumChi4 y =
      ∑ d ∈ Finset.Icc 1 ⌊y⌋₊, Λ d * (ZMod.χ₄ d : ℝ) * sChi4Nat ⌊y / d⌋₊ := by
  unfold logSumChi4 sChi4Nat
  have hterm : ∀ n ∈ Finset.Icc 1 ⌊y⌋₊,
      (ZMod.χ₄ n : ℝ) * Real.log n =
        ∑ d ∈ n.divisors, (Λ d * (ZMod.χ₄ d : ℝ)) * (ZMod.χ₄ (n / d) : ℝ) := fun n _ ↦ by
    rw [← ArithmeticFunction.vonMangoldt_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hdn : d * (n / d) = n := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
    have hmul : (ZMod.χ₄ d : ℝ) * (ZMod.χ₄ (n / d) : ℝ) = (ZMod.χ₄ n : ℝ) := by
      have hm : ZMod.χ₄ (d * (n / d) : ℕ) = ZMod.χ₄ d * ZMod.χ₄ (n / d) := by
        push_cast; exact map_mul ZMod.χ₄ _ _
      rw [hdn] at hm; exact_mod_cast hm.symm
    calc (ZMod.χ₄ n : ℝ) * Λ d = Λ d * ((ZMod.χ₄ d : ℝ) * (ZMod.χ₄ (n / d) : ℝ)) := by
          rw [hmul, mul_comm]
      _ = (Λ d * (ZMod.χ₄ d : ℝ)) * (ZMod.χ₄ (n / d) : ℝ) := by ring
  rw [Finset.sum_congr rfl hterm,
    sum_Icc_sum_divisors_mul ⌊y⌋₊ (fun d ↦ Λ d * (ZMod.χ₄ d : ℝ)) (fun m ↦ (ZMod.χ₄ m : ℝ))]
  exact Finset.sum_congr rfl fun d _ ↦ by rw [Nat.floor_div_natCast]

private lemma log_nat_mono {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) :
    Real.log (a : ℝ) ≤ Real.log (b : ℝ) :=
  Real.log_le_log (Nat.cast_pos.mpr ha) (Nat.cast_le.mpr hab)

private lemma abs_logSumChi4_le {y : ℝ} (hy : 0 ≤ y) :
    |logSumChi4 y| ≤ Real.log (max y 1) := by
  let s : ℕ → ℝ := fun m ↦ ∑ n ∈ Finset.Icc 1 m, (ZMod.χ₄ n : ℝ) * Real.log n
  have hs_succ : ∀ m : ℕ,
      s (m + 1) = s m + (ZMod.χ₄ (m + 1 : ℕ) : ℝ) * Real.log ((m + 1 : ℕ) : ℝ) := fun m ↦ by
    simpa [s] using
      Finset.sum_Icc_succ_top (Nat.succ_pos m) (fun n : ℕ ↦ (ZMod.χ₄ n : ℝ) * Real.log n)
  have hr1 : ∀ q, s (4 * q + 1) = s (4 * q) + Real.log ((4 * q + 1 : ℕ) : ℝ) := fun q ↦ by
    rw [hs_succ, chi4_nat_vals]
    split_ifs <;> first | omega | (push_cast; ring)
  have hr2 : ∀ q, s (4 * q + 2) = s (4 * q + 1) := fun q ↦ by
    rw [show 4 * q + 2 = (4 * q + 1) + 1 by omega, hs_succ,
      show (4 * q + 1) + 1 = 4 * q + 2 by omega, chi4_nat_vals]
    split_ifs <;> first | omega | simp
  have hr3 : ∀ q, s (4 * q + 3) = s (4 * q + 1) - Real.log ((4 * q + 3 : ℕ) : ℝ) := fun q ↦ by
    rw [show 4 * q + 3 = (4 * q + 2) + 1 by omega, hs_succ, hr2,
      show (4 * q + 2) + 1 = 4 * q + 3 by omega, chi4_nat_vals]
    split_ifs <;> first | omega | (push_cast; ring)
  have hr4 : ∀ q, s (4 * (q + 1)) = s (4 * q + 3) := fun q ↦ by
    rw [show 4 * (q + 1) = (4 * q + 3) + 1 by omega, hs_succ,
      show (4 * q + 3) + 1 = 4 * q + 4 by omega, chi4_nat_vals]
    split_ifs <;> first | omega | simp
  have hs4_np : ∀ q, s (4 * q) ≤ 0 := fun q ↦ by
    induction q with
    | zero => simp [s]
    | succ q ih =>
      linarith [hr4 q, hr3 q, hr1 q, log_nat_mono (by omega) (by omega : 4 * q + 1 ≤ 4 * q + 3)]
  have hs41_nn : ∀ q, 0 ≤ s (4 * q + 1) := fun q ↦ by
    induction q with
    | zero => simp [s]
    | succ q ih =>
      linarith [hr1 (q + 1), hr4 q, hr3 q,
        log_nat_mono (by omega) (by omega : 4 * q + 3 ≤ 4 * (q + 1) + 1)]
  suffices hN : |s ⌊y⌋₊| ≤ Real.log (⌊y⌋₊ : ℝ) by
    change |s ⌊y⌋₊| ≤ Real.log (max y 1)
    rcases eq_or_lt_of_le (Nat.zero_le ⌊y⌋₊) with h0 | hpos
    · rw [← h0]; simpa [s] using Real.log_nonneg (le_max_right y 1)
    · exact hN.trans (Real.log_le_log (by positivity) ((Nat.floor_le hy).trans (le_max_left y 1)))
  set N := ⌊y⌋₊; let q := N / 4
  have hdiv : N = 4 * q + N % 4 := (Nat.div_add_mod N 4).symm
  rcases (by omega : N % 4 = 0 ∨ N % 4 = 1 ∨ N % 4 = 2 ∨ N % 4 = 3) with hr | hr | hr | hr
  · rw [hr, add_zero] at hdiv; rw [hdiv]
    rcases eq_or_ne q 0 with hq0 | hq0
    · simp [s, hq0]
    · rw [show q = (q - 1) + 1 by omega]
      have hlog0 := log_nat_mono (by omega) (by omega : 4 * (q - 1) + 3 ≤ 4 * (q - 1 + 1))
      exact abs_le.mpr ⟨by linarith [hr4 (q - 1), hr3 (q - 1), hs41_nn (q - 1)],
        by linarith [hs4_np (q - 1 + 1), Real.log_natCast_nonneg (4 * (q - 1 + 1))]⟩
  · rw [hr] at hdiv; rw [hdiv]
    exact abs_le.mpr ⟨by linarith [hs41_nn q, Real.log_natCast_nonneg (4 * q + 1)],
      by linarith [hr1 q, hs4_np q]⟩
  · rw [hr] at hdiv; rw [hdiv]
    have hlog2 := log_nat_mono (by omega) (by omega : 4 * q + 1 ≤ 4 * q + 2)
    exact abs_le.mpr ⟨by linarith [hr2 q, hs41_nn q, Real.log_natCast_nonneg (4 * q + 2)],
      by linarith [hr2 q, hr1 q, hs4_np q]⟩
  · rw [hr] at hdiv; rw [hdiv]
    exact abs_le.mpr ⟨by linarith [hr3 q, hs41_nn q],
      by linarith [hr4 q, hs4_np (q + 1), Real.log_natCast_nonneg (4 * q + 3)]⟩

private def gChi4 (m : ℕ) : ℝ :=
  sChi4Nat m - sChi4Nat (m / 2)

private lemma abs_gChi4_le_one (m : ℕ) : |gChi4 m| ≤ 1 := by
  unfold gChi4; rw [sChi4Nat_eq_ite, sChi4Nat_eq_ite]; split_ifs <;> norm_num

private lemma gChi4_small :
    gChi4 1 = 1 ∧ gChi4 2 = 0 ∧ gChi4 5 = 0 ∧ gChi4 7 = 0 ∧ gChi4 8 = 0 := by
  unfold gChi4; simp [sChi4Nat_eq_ite]

private lemma psiChi4_double_sub_eq {x : ℝ} (hx0 : 0 ≤ x) :
    psiChi4 (2 * x) - psiChi4 x =
      (logSumChi4 (2 * x) - logSumChi4 x) -
        ∑ d ∈ Finset.Icc 1 ⌊x⌋₊, Λ d * (ZMod.χ₄ d : ℝ) * gChi4 ⌊2 * x / d⌋₊ := by
  have h2x0 : 0 ≤ 2 * x := by linarith
  have hsub_x : Finset.Icc 1 ⌊x⌋₊ ⊆ Finset.Icc 1 ⌊2 * x⌋₊ :=
    Finset.Icc_subset_Icc_right (Nat.floor_mono (by linarith))
  have hT_x :
      logSumChi4 x =
        ∑ d ∈ Finset.Icc 1 ⌊2 * x⌋₊, Λ d * (ZMod.χ₄ d : ℝ) * sChi4Nat ⌊x / d⌋₊ := by
    rw [logSumChi4_eq_sum, Finset.sum_subset hsub_x]
    intro d hd hnot
    simp only [Finset.mem_Icc] at hd hnot
    have hzero : ⌊x / d⌋₊ = 0 := by
      rw [Nat.floor_eq_zero]
      by_contra hge
      push Not at hge
      have h1 := (le_floor_div_iff hx0 hd.1 (by norm_num : 1 ≤ 1)).mp
        (Nat.le_floor (by exact_mod_cast hge))
      simp only [Nat.cast_one, div_one] at h1
      omega
    simp [hzero, sChi4Nat]
  have hdiff :
      logSumChi4 (2 * x) - logSumChi4 x =
        ∑ d ∈ Finset.Icc 1 ⌊2 * x⌋₊, Λ d * (ZMod.χ₄ d : ℝ) * gChi4 ⌊2 * x / d⌋₊ := by
    rw [logSumChi4_eq_sum, hT_x, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    have hfl2 : ⌊x / (d : ℝ)⌋₊ = ⌊2 * x / (d : ℝ)⌋₊ / 2 := by
      have hdiv2 : x / (d : ℝ) = (2 * x / d) / (2 : ℕ) := by push_cast; ring
      rw [hdiv2, Nat.floor_div_natCast]
    rw [hfl2]
    unfold gChi4
    ring
  have hunion : Finset.Icc 1 ⌊x⌋₊ ∪ Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊ = Finset.Icc 1 ⌊2 * x⌋₊ := by
    have hfl : ⌊x⌋₊ ≤ ⌊2 * x⌋₊ := Nat.floor_mono (by linarith)
    ext d; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]; omega
  have hdisj : Disjoint (Finset.Icc 1 ⌊x⌋₊) (Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊) := by
    rw [Finset.disjoint_left]
    intro d hd1 hd2; simp only [Finset.mem_Icc, Finset.mem_Ioc] at hd1 hd2; omega
  have hIoc_eq :
      ∑ d ∈ Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊, Λ d * (ZMod.χ₄ d : ℝ) * gChi4 ⌊2 * x / d⌋₊ =
        psiChi4 (2 * x) - psiChi4 x := by
    rw [psiChi4_apply, psiChi4_apply, ← hunion, Finset.sum_union hdisj, add_sub_cancel_left]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    simp only [Finset.mem_Ioc] at hd
    have hd1 : 1 ≤ d := by omega
    have hm1 : 1 ≤ ⌊2 * x / d⌋₊ := by
      have h := (le_floor_div_iff h2x0 hd1 (by norm_num : 1 ≤ 1)).mpr
      simp only [Nat.cast_one, div_one] at h
      exact h hd.2
    have hm_lt2 : ⌊2 * x / d⌋₊ < 2 := by
      by_contra h2
      push Not at h2
      have h := (le_floor_div_iff h2x0 hd1 (by norm_num : 1 ≤ 2)).mp h2
      have h2x : (2 * x) / (2 : ℕ) = x := by push_cast; ring
      rw [h2x] at h; omega
    have hm_eq1 : ⌊2 * x / d⌋₊ = 1 := by omega
    rw [hm_eq1, gChi4_small.1, mul_one]
  rw [← hunion, Finset.sum_union hdisj, hIoc_eq] at hdiff
  linarith

/-- Explicit upper bound on `|psiChi4 (2 * x) - psiChi4 x|` via `χ₄`-divisor differencing: the
dyadic sum `∑_{x < d ≤ 2x} Λ(d) χ₄(d)` is bounded by `log(2x) + log x` plus three residual
`Chebyshev.psi` intervals of total asymptotic weight `(82 / 105) * A * x`. -/
theorem abs_psiChi4_double_sub_le {x : ℝ} (hx : 1 ≤ x) :
    |psiChi4 (2 * x) - psiChi4 x| ≤
      Real.log (2 * x) + Real.log x +
        (ψ (2 * x / 3) - ψ (2 * x / 5)) +
        (ψ (x / 3) - ψ (2 * x / 7)) +
        ψ (2 * x / 9) := by
  have hx0 : 0 ≤ x := by linarith
  have h2x0 : 0 ≤ 2 * x := by linarith
  have hisol := psiChi4_double_sub_eq hx0
  set I₁ := Finset.Ioc ⌊2 * x / 5⌋₊ ⌊2 * x / 3⌋₊
  set I₂ := Finset.Ioc ⌊2 * x / 7⌋₊ ⌊x / 3⌋₊
  set I₃ := Finset.Icc 1 ⌊2 * x / 9⌋₊
  have hrem_bound :
      |∑ d ∈ Finset.Icc 1 ⌊x⌋₊, Λ d * (ZMod.χ₄ d : ℝ) * gChi4 ⌊2 * x / d⌋₊| ≤
        (ψ (2 * x / 3) - ψ (2 * x / 5)) + (ψ (x / 3) - ψ (2 * x / 7)) + ψ (2 * x / 9) := by
    calc |∑ d ∈ Finset.Icc 1 ⌊x⌋₊, Λ d * (ZMod.χ₄ d : ℝ) * gChi4 ⌊2 * x / d⌋₊|
        ≤ ∑ d ∈ Finset.Icc 1 ⌊x⌋₊, |Λ d * (ZMod.χ₄ d : ℝ) * gChi4 ⌊2 * x / d⌋₊| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ d ∈ Finset.Icc 1 ⌊x⌋₊,
            ((if d ∈ I₁ then Λ d else 0) +
              (if d ∈ I₂ then Λ d else 0) +
              (if d ∈ I₃ then Λ d else 0)) := by
          refine Finset.sum_le_sum fun d hd ↦ ?_
          simp only [Finset.mem_Icc] at hd
          have hΛ : 0 ≤ Λ d := ArithmeticFunction.vonMangoldt_nonneg
          have h_nonneg1 : 0 ≤ if d ∈ I₁ then Λ d else 0 := by split_ifs <;> positivity
          have h_nonneg2 : 0 ≤ if d ∈ I₂ then Λ d else 0 := by split_ifs <;> positivity
          have h_nonneg3 : 0 ≤ if d ∈ I₃ then Λ d else 0 := by split_ifs <;> positivity
          generalize hm_eq : ⌊2 * x / d⌋₊ = m
          have h_abs_le : |Λ d * (ZMod.χ₄ d : ℝ) * gChi4 m| ≤ Λ d := by
            rw [abs_mul, abs_mul, abs_of_nonneg hΛ]
            have h1 : |(ZMod.χ₄ d : ℝ)| * |gChi4 m| ≤ 1 * 1 :=
              mul_le_mul (abs_chi4_le_one d) (abs_gChi4_le_one m) (abs_nonneg _) zero_le_one
            calc Λ d * |(ZMod.χ₄ d : ℝ)| * |gChi4 m|
                = Λ d * (|(ZMod.χ₄ d : ℝ)| * |gChi4 m|) := by ring
              _ ≤ Λ d * 1 := mul_le_mul_of_nonneg_left (by linarith) hΛ
              _ = Λ d := mul_one _
          have hm2 : 2 ≤ m := by
            rw [← hm_eq]
            have h := (le_floor_div_iff h2x0 hd.1 (by norm_num : 1 ≤ 2)).mpr
            have h2x : (2 * x) / (2 : ℕ) = x := by push_cast; ring
            rw [h2x] at h; exact h hd.2
          have hmem_I1 : 3 ≤ m → m < 5 → d ∈ I₁ := fun hm3 hm5 ↦ by
            simp only [I₁, Finset.mem_Ioc]
            have hle := (le_floor_div_iff h2x0 hd.1 (by norm_num : 1 ≤ 3)).mp
              (by omega : 3 ≤ ⌊2 * x / d⌋₊)
            have hgt : ¬ d ≤ ⌊2 * x / (5 : ℕ)⌋₊ := fun h5 ↦ by
              have := (le_floor_div_iff h2x0 hd.1 (by norm_num : 1 ≤ 5)).mpr h5; omega
            have h3 : (2 * x) / (3 : ℕ) = 2 * x / 3 := by norm_num
            have h5 : (2 * x) / (5 : ℕ) = 2 * x / 5 := by norm_num
            rw [h3] at hle; rw [h5] at hgt; omega
          by_cases hm9 : 9 ≤ m
          · have hd_mem : d ∈ I₃ := by
              simp only [I₃, Finset.mem_Icc]
              have h := (le_floor_div_iff h2x0 hd.1 (by norm_num : 1 ≤ 9)).mp
                (by omega : 9 ≤ ⌊2 * x / d⌋₊)
              have h9 : (2 * x) / (9 : ℕ) = 2 * x / 9 := by norm_num
              rw [h9] at h; exact ⟨hd.1, h⟩
            simp only [hd_mem, ↓reduceIte]; linarith
          · interval_cases m
            · simp [gChi4_small.2.1]; linarith
            · have hd_mem := hmem_I1 (by norm_num) (by norm_num)
              simp only [hd_mem, ↓reduceIte]; linarith
            · have hd_mem := hmem_I1 (by norm_num) (by norm_num)
              simp only [hd_mem, ↓reduceIte]; linarith
            · simp [gChi4_small.2.2.1]; linarith
            · have hd_mem : d ∈ I₂ := by
                simp only [I₂, Finset.mem_Ioc]
                have hle := (le_floor_div_iff h2x0 hd.1 (by norm_num : 1 ≤ 6)).mp
                  (by omega : 6 ≤ ⌊2 * x / d⌋₊)
                have hgt : ¬ d ≤ ⌊2 * x / (7 : ℕ)⌋₊ := fun h7 ↦ by
                  have := (le_floor_div_iff h2x0 hd.1 (by norm_num : 1 ≤ 7)).mpr h7; omega
                have h6 : (2 * x) / (6 : ℕ) = x / 3 := by push_cast; ring
                have h7 : (2 * x) / (7 : ℕ) = 2 * x / 7 := by norm_num
                rw [h6] at hle; rw [h7] at hgt; omega
              simp only [hd_mem, ↓reduceIte]; linarith
            · simp [gChi4_small.2.2.2.1]; linarith
            · simp [gChi4_small.2.2.2.2]; linarith
      _ = (ψ (2 * x / 3) - ψ (2 * x / 5)) + (ψ (x / 3) - ψ (2 * x / 7)) + ψ (2 * x / 9) := by
          simp only [Finset.sum_add_distrib, ← Finset.sum_filter]
          have hf1 : (Finset.Icc 1 ⌊x⌋₊).filter (· ∈ I₁) = I₁ := by
            ext d; simp only [Finset.mem_filter, Finset.mem_Icc, I₁, Finset.mem_Ioc]
            have hle : ⌊2 * x / 3⌋₊ ≤ ⌊x⌋₊ := Nat.floor_mono (by linarith); omega
          have hf2 : (Finset.Icc 1 ⌊x⌋₊).filter (· ∈ I₂) = I₂ := by
            ext d; simp only [Finset.mem_filter, Finset.mem_Icc, I₂, Finset.mem_Ioc]
            have hle : ⌊x / 3⌋₊ ≤ ⌊x⌋₊ := Nat.floor_mono (by linarith); omega
          have hf3 : (Finset.Icc 1 ⌊x⌋₊).filter (· ∈ I₃) = I₃ := by
            ext d; simp only [Finset.mem_filter, Finset.mem_Icc, I₃]
            have hle : ⌊2 * x / 9⌋₊ ≤ ⌊x⌋₊ := Nat.floor_mono (by linarith); omega
          rw [hf1, hf2, hf3,
            ← psi_sub_psi_eq_sum_Ioc (by linarith : 2 * x / 5 ≤ 2 * x / 3),
            ← psi_sub_psi_eq_sum_Ioc (by linarith : 2 * x / 7 ≤ x / 3),
            ← psi_eq_sum_Icc_one (2 * x / 9)]
  have hb_2x : |logSumChi4 (2 * x)| ≤ Real.log (2 * x) := by
    simpa [max_eq_left (by linarith : 1 ≤ 2 * x)] using abs_logSumChi4_le h2x0
  have hb_x : |logSumChi4 x| ≤ Real.log x := by
    simpa [max_eq_left hx] using abs_logSumChi4_le hx0
  rw [hisol]
  have h1 := abs_sub (logSumChi4 (2 * x) - logSumChi4 x)
    (∑ d ∈ Finset.Icc 1 ⌊x⌋₊, Λ d * (ZMod.χ₄ d : ℝ) * gChi4 ⌊2 * x / d⌋₊)
  have h2 := abs_sub (logSumChi4 (2 * x)) (logSumChi4 x)
  linarith

/-! ### Analytic existence for `x ≥ 10^8` -/

private lemma analytic_gap_pos {x : ℝ} (hx : (10 ^ 8 : ℝ) ≤ x) :
    4 * Real.sqrt (2 * x) * Real.log (2 * x) <
      (ψ (2 * x) - ψ x) - |psiChi4 (2 * x) - psiChi4 x| := by
  set L := Real.log (2 * x) + 1
  have hx1 : 1 ≤ x := by linarith
  have hlog_le : ∀ {y : ℝ}, 1 ≤ y → y ≤ 2 * x → Real.log y + 1 ≤ L := by
    intro y hy1 hy2; linarith [Real.log_le_log (by positivity) hy2]
  have hsq_le : ∀ {y : ℝ}, 1 ≤ y → y ≤ 2 * x → (Real.log y + 1) ^ 2 ≤ L ^ 2 := by
    intro y hy1 hy2
    have h1 := hlog_le hy1 hy2
    have h0 : 0 ≤ Real.log y + 1 := by linarith [Real.log_nonneg hy1]
    nlinarith
  have hpsi_2x : chebyshev30Const * (2 * x) - 5 * L ≤ ψ (2 * x) := by
    have h := psi_ge_chebyshev30 (by positivity : 0 ≤ 2 * x)
    rw [max_eq_left (by linarith : 1 ≤ 2 * x)] at h; linarith
  have hpsi_x : ψ x ≤ (6 / 5 : ℝ) * chebyshev30Const * x + 5 * L ^ 2 := by
    linarith [psi_le_chebyshev30 hx1, hsq_le hx1 (by linarith)]
  have hpsi_2x3 : ψ (2 * x / 3) ≤ (4 / 5 : ℝ) * chebyshev30Const * x + 5 * L ^ 2 := by
    linarith [psi_le_chebyshev30 (by linarith : 1 ≤ 2 * x / 3),
      hsq_le (by linarith : 1 ≤ 2 * x / 3) (by linarith)]
  have hpsi_2x5 : chebyshev30Const * (2 * x / 5) - 5 * L ≤ ψ (2 * x / 5) := by
    have h := psi_ge_chebyshev30 (by positivity : 0 ≤ 2 * x / 5)
    rw [max_eq_left (by linarith : 1 ≤ 2 * x / 5)] at h
    linarith [hlog_le (by linarith : 1 ≤ 2 * x / 5) (by linarith)]
  have hpsi_x3 : ψ (x / 3) ≤ (2 / 5 : ℝ) * chebyshev30Const * x + 5 * L ^ 2 := by
    linarith [psi_le_chebyshev30 (by linarith : 1 ≤ x / 3),
      hsq_le (by linarith : 1 ≤ x / 3) (by linarith)]
  have hpsi_2x7 : chebyshev30Const * (2 * x / 7) - 5 * L ≤ ψ (2 * x / 7) := by
    have h := psi_ge_chebyshev30 (by positivity : 0 ≤ 2 * x / 7)
    rw [max_eq_left (by linarith : 1 ≤ 2 * x / 7)] at h
    linarith [hlog_le (by linarith : 1 ≤ 2 * x / 7) (by linarith)]
  have hpsi_2x9 : ψ (2 * x / 9) ≤ (4 / 15 : ℝ) * chebyshev30Const * x + 5 * L ^ 2 := by
    linarith [psi_le_chebyshev30 (by linarith : 1 ≤ 2 * x / 9),
      hsq_le (by linarith : 1 ≤ 2 * x / 9) (by linarith)]
  have hchi := abs_psiChi4_double_sub_le hx1
  have hlogx : Real.log x ≤ L := by
    linarith [Real.log_le_log (by positivity) (by linarith : x ≤ 2 * x)]
  have hcomb :
      (2 / 105 : ℝ) * chebyshev30Const * x - 20 * L ^ 2 - 17 * L ≤
        (ψ (2 * x) - ψ x) - |psiChi4 (2 * x) - psiChi4 x| := by linarith
  have hmain_lo : (0.0172 : ℝ) * x ≤ (2 / 105 : ℝ) * chebyshev30Const * x := by
    nlinarith [chebyshev30Const_gt]
  set s := Real.sqrt (2 * x)
  set w := Real.sqrt s
  have hs_sq : s ^ 2 = 2 * x := Real.sq_sqrt (by positivity)
  have hw_sq : w ^ 2 = s := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hw4 : w ^ 4 = 2 * x := by
    calc w ^ 4 = (w ^ 2) ^ 2 := by ring
      _ = 2 * x := by rw [hw_sq, hs_sq]
  have hw_ge : 118 ≤ w := by
    have hw_nonneg : 0 ≤ w := Real.sqrt_nonneg _
    by_contra hlt
    push Not at hlt
    have h118 : (118 : ℝ) ^ 4 ≤ w ^ 4 := by rw [hw4]; linarith
    have hfac : w ^ 4 - (118 : ℝ) ^ 4 = (w - 118) * ((w + 118) * (w ^ 2 + 118 ^ 2)) := by ring
    have hpos : 0 < (w + 118) * (w ^ 2 + 118 ^ 2) := by positivity
    nlinarith
  have hw_pos : 0 < w := by linarith
  have hlog_2x_le : Real.log (2 * x) ≤ w / 8 + 10 := by
    have hlogw : Real.log w ≤ w / 32 + 2.5 := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos hw_pos (by positivity : (0 : ℝ) < 32))
      rw [Real.log_div hw_pos.ne' (by positivity)] at h1
      have h32 : Real.log 32 = 5 * Real.log 2 := by
        have : (32 : ℝ) = (2 : ℝ) ^ 5 := by norm_num
        rw [this, Real.log_pow]; norm_num
      linarith [Real.log_two_lt_d9]
    have hlog4 : Real.log (2 * x) = 4 * Real.log w := by rw [← hw4, Real.log_pow]; norm_num
    linarith
  have hL_le : L ≤ w / 8 + 11 := by linarith
  have hL_nonneg : 0 ≤ L := by linarith [Real.log_nonneg (by linarith : 1 ≤ 2 * x)]
  have hL2_le : L ^ 2 ≤ (w / 8 + 11) ^ 2 := by nlinarith
  have hpp_le : 4 * s * Real.log (2 * x) ≤ 4 * w ^ 2 * (w / 8 + 10) := by
    rw [← hw_sq]; exact mul_le_mul_of_nonneg_left hlog_2x_le (by positivity)
  set u := w - 118
  have hu_nonneg : 0 ≤ u := by linarith
  have hpoly :
      (0.0172 : ℝ) * (w ^ 4 / 2) -
          (4 * w ^ 2 * (w / 8 + 10) + 20 * (w / 8 + 11) ^ 2 + 17 * (w / 8 + 11)) =
        (43 / 5000 : ℝ) * u ^ 4 + (4449 / 1250 : ℝ) * u ^ 3 +
          (5011659 / 10000 : ℝ) * u ^ 2 + (130317129 / 5000 : ℝ) * u +
          (171983671 / 625 : ℝ) := by
    have hw_u : w = u + 118 := by ring
    rw [hw_u]; ring
  have hpoly_pos :
      0 < (0.0172 : ℝ) * (w ^ 4 / 2) -
          (4 * w ^ 2 * (w / 8 + 10) + 20 * (w / 8 + 11) ^ 2 + 17 * (w / 8 + 11)) := by
    rw [hpoly]; positivity
  linarith

private lemma exists_prime_mod_four_analytic (r : ℕ) (hr : r = 1 ∨ r = 3)
    {x : ℝ} (hx : (10 ^ 8 : ℝ) ≤ x) :
    ∃ p : ℕ, x < (p : ℝ) ∧ (p : ℝ) ≤ 2 * x ∧ p.Prime ∧ p % 4 = r := by
  classical
  set s : ℝ := if r = 1 then 1 else -1
  have hs_abs : |s| = 1 := by rcases hr with rfl | rfl <;> simp [s]
  have hgap := analytic_gap_pos hx
  have hnonprime :
      ∑ d ∈ (Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter (fun d ↦ ¬ d.Prime),
          Λ d * (1 + s * (ZMod.χ₄ d : ℝ)) ≤
        4 * Real.sqrt (2 * x) * Real.log (2 * x) := by
    have hsub :
        (Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter (fun d ↦ ¬ d.Prime) ⊆
          (Finset.Ioc 0 ⌊2 * x⌋₊).filter (fun d ↦ ¬ d.Prime) :=
      Finset.filter_subset_filter _ (Finset.Ioc_subset_Ioc_left (Nat.zero_le _))
    calc ∑ d ∈ (Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter (fun d ↦ ¬ d.Prime),
            Λ d * (1 + s * (ZMod.χ₄ d : ℝ))
        ≤ ∑ d ∈ (Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter (fun d ↦ ¬ d.Prime), 2 * Λ d := by
          refine Finset.sum_le_sum fun d _ ↦ ?_
          have h1 : |s * (ZMod.χ₄ d : ℝ)| ≤ 1 := by
            rw [abs_mul, hs_abs, one_mul]; exact abs_chi4_le_one d
          have h2 : 1 + s * (ZMod.χ₄ d : ℝ) ≤ 2 := by linarith [(abs_le.mp h1).2]
          nlinarith [ArithmeticFunction.vonMangoldt_nonneg (n := d)]
      _ ≤ ∑ d ∈ (Finset.Ioc 0 ⌊2 * x⌋₊).filter (fun d ↦ ¬ d.Prime), 2 * Λ d :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun d _ _ ↦ by
            nlinarith [ArithmeticFunction.vonMangoldt_nonneg (n := d)]
      _ = 2 * (ψ (2 * x) - θ (2 * x)) := by
          rw [← Finset.mul_sum, Chebyshev.psi_sub_theta_eq_sum_not_prime]
      _ ≤ 4 * Real.sqrt (2 * x) * Real.log (2 * x) := by
          linarith [Chebyshev.psi_sub_theta_le (by linarith : 1 ≤ 2 * x)]
  have hsum_eq :
      ∑ d ∈ Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊, Λ d * (1 + s * (ZMod.χ₄ d : ℝ)) =
        (ψ (2 * x) - ψ x) + s * (psiChi4 (2 * x) - psiChi4 x) := by
    have hpsi := psi_sub_psi_eq_sum_Ioc (by linarith : x ≤ 2 * x)
    have hunion : Finset.Icc 1 ⌊x⌋₊ ∪ Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊ = Finset.Icc 1 ⌊2 * x⌋₊ := by
      have hfl : ⌊x⌋₊ ≤ ⌊2 * x⌋₊ := Nat.floor_mono (by linarith)
      ext d; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]; omega
    have hdisj : Disjoint (Finset.Icc 1 ⌊x⌋₊) (Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊) := by
      rw [Finset.disjoint_left]
      intro d hd1 hd2; simp only [Finset.mem_Icc, Finset.mem_Ioc] at hd1 hd2; omega
    have hchi : psiChi4 (2 * x) - psiChi4 x =
        ∑ d ∈ Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊, Λ d * (ZMod.χ₄ d : ℝ) := by
      rw [psiChi4_apply, psiChi4_apply, ← hunion, Finset.sum_union hdisj]; ring
    rw [hpsi, hchi, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hs_ge : -|psiChi4 (2 * x) - psiChi4 x| ≤ s * (psiChi4 (2 * x) - psiChi4 x) := by
    have h : |s * (psiChi4 (2 * x) - psiChi4 x)| = |psiChi4 (2 * x) - psiChi4 x| := by
      rw [abs_mul, hs_abs, one_mul]
    linarith [(abs_le.mp h.le).1]
  have hprime_sum_pos :
      0 < ∑ p ∈ (Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter Nat.Prime,
            Λ p * (1 + s * (ZMod.χ₄ p : ℝ)) := by
    have hsplit :=
      (Finset.sum_filter_add_sum_filter_not (Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊) Nat.Prime
        (fun d ↦ Λ d * (1 + s * (ZMod.χ₄ d : ℝ)))).symm
    linarith
  have hexists : ∃ p ∈ (Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter Nat.Prime,
      Λ p * (1 + s * (ZMod.χ₄ p : ℝ)) ≠ 0 := by
    by_contra hall
    push Not at hall
    rw [Finset.sum_eq_zero hall] at hprime_sum_pos
    exact lt_irrefl 0 hprime_sum_pos
  obtain ⟨p, hp_mem, hp_ne⟩ := hexists
  simp only [Finset.mem_filter, Finset.mem_Ioc] at hp_mem
  rcases hp_mem with ⟨⟨hp_gt, hp_le⟩, hp_prime⟩
  have hp_gt_two : 2 < p := by
    have hfl : 10 ^ 8 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)
    omega
  have hp_odd : p % 2 = 1 := hp_prime.eq_two_or_odd.resolve_left (by omega)
  have hp_mod : p % 4 = r := by
    have hmod : p % 4 = 1 ∨ p % 4 = 3 := by omega
    rcases hr with rfl | rfl <;> rcases hmod with hm | hm
    · exact hm
    · exfalso
      have hc : (ZMod.χ₄ p : ℝ) = -1 := by rw [chi4_nat_vals]; split_ifs <;> first | omega | rfl
      rw [hc] at hp_ne
      norm_num [s] at hp_ne
    · exfalso
      have hc : (ZMod.χ₄ p : ℝ) = 1 := by rw [chi4_nat_vals]; split_ifs <;> first | omega | rfl
      rw [hc] at hp_ne
      norm_num [s] at hp_ne
    · exact hm
  have hx_lt_p : x < (p : ℝ) := by
    have h2 : (⌊x⌋₊ : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast (by omega : ⌊x⌋₊ + 1 ≤ p)
    linarith [Nat.lt_floor_add_one x]
  have hp_le_2x : (p : ℝ) ≤ 2 * x :=
    le_trans (by exact_mod_cast hp_le) (Nat.floor_le (by positivity))
  exact ⟨p, hx_lt_p, hp_le_2x, hp_prime, hp_mod⟩

end Chebyshev

namespace Nat

/-! ### Fast verified Lucas primality ladder for `n < 10^8` -/

private def binPowModAux : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, acc => acc
  | fuel + 1, a, e, m, acc =>
      if e = 0 then acc
      else
        binPowModAux fuel ((a * a) % m) (e / 2) m
          (if e % 2 = 1 then (acc * a) % m else acc)

private lemma binPowModAux_lt (fuel : ℕ) {m : ℕ} (hm : 0 < m) :
    ∀ a e acc : ℕ, acc < m → binPowModAux fuel a e m acc < m := by
  induction fuel with
  | zero => intro _ _ acc hacc; exact hacc
  | succ fuel ih =>
    intro a e acc hacc
    unfold binPowModAux
    split_ifs with he hodd
    · exact hacc
    · exact ih _ _ _ (Nat.mod_lt _ hm)
    · exact ih _ _ _ hacc

private lemma binPowModAux_cast_zmod (fuel m : ℕ) :
    ∀ a e acc : ℕ, e < 2 ^ fuel →
      (binPowModAux fuel a e m acc : ZMod m) = (acc : ZMod m) * (a : ZMod m) ^ e := by
  induction fuel with
  | zero =>
    intro a e acc he
    have he0 : e = 0 := by omega
    subst he0; simp [binPowModAux]
  | succ fuel ih =>
    intro a e acc he
    unfold binPowModAux
    split_ifs with he0 hodd
    · subst he0; simp
    · have he_div : e / 2 < 2 ^ fuel := by rw [pow_succ] at he; omega
      rw [ih _ _ _ he_div]
      simp only [ZMod.natCast_mod, Nat.cast_mul]
      have hsq : ((a : ZMod m) * (a : ZMod m)) ^ (e / 2) = (a : ZMod m) ^ (2 * (e / 2)) := by
        rw [← sq, ← pow_mul]
      have he_eq : 2 * (e / 2) + 1 = e := by omega
      calc (acc : ZMod m) * (a : ZMod m) * ((a : ZMod m) * (a : ZMod m)) ^ (e / 2)
          = (acc : ZMod m) * (a : ZMod m) ^ (2 * (e / 2) + 1) := by rw [hsq, pow_succ]; ring
        _ = (acc : ZMod m) * (a : ZMod m) ^ e := by rw [he_eq]
    · have he_div : e / 2 < 2 ^ fuel := by rw [pow_succ] at he; omega
      rw [ih _ _ _ he_div]
      simp only [ZMod.natCast_mod, Nat.cast_mul]
      have hsq : ((a : ZMod m) * (a : ZMod m)) ^ (e / 2) = (a : ZMod m) ^ (2 * (e / 2)) := by
        rw [← sq, ← pow_mul]
      have he_eq : 2 * (e / 2) = e := by omega
      rw [hsq, he_eq]

private def binPowMod (a e m : ℕ) : ℕ :=
  if m ≤ 1 then 0 else binPowModAux 30 (a % m) e m 1

private lemma binPowMod_eq_one_iff {a e p : ℕ} (hp : 2 ≤ p) (he : e < 2 ^ 30) :
    binPowMod a e p = 1 ↔ (a : ZMod p) ^ e = 1 := by
  unfold binPowMod
  split_ifs with hp_lt
  · omega
  · have hlt : binPowModAux 30 (a % p) e p 1 < p :=
      binPowModAux_lt 30 (by omega) _ _ _ (by omega)
    have hcast : (binPowModAux 30 (a % p) e p 1 : ZMod p) = (a : ZMod p) ^ e := by
      rw [binPowModAux_cast_zmod 30 p _ _ _ he, ZMod.natCast_mod, Nat.cast_one, one_mul]
    constructor
    · intro h
      rw [← hcast, h, Nat.cast_one]
    · intro h
      have hz : (binPowModAux 30 (a % p) e p 1 : ZMod p) = ((1 : ℕ) : ZMod p) := by
        rw [hcast, h, Nat.cast_one]
      have hval := congr_arg ZMod.val hz
      rwa [ZMod.val_natCast_of_lt hlt, ZMod.val_natCast_of_lt (by omega : 1 < p)] at hval

private def smallPrimes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53]

private lemma prime_of_mem_smallPrimes {q : ℕ} (hq : q ∈ smallPrimes) : q.Prime := by
  simp only [smallPrimes, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl <;> norm_num

private lemma exists_mem_of_prime_dvd_prod {q : ℕ} (hq : q.Prime) :
    ∀ {l : List (ℕ × ℕ)},
      (∀ qe ∈ l, qe.1.Prime) →
      q ∣ (l.map fun qe ↦ qe.1 ^ qe.2).prod →
      ∃ qe ∈ l, qe.1 = q
  | [], _, hdvd => absurd hdvd hq.not_dvd_one
  | qe :: tl, hl, hdvd => by
    simp only [List.map_cons, List.prod_cons] at hdvd
    rcases hq.dvd_mul.mp hdvd with hhead | htail
    · have hqe_prime : qe.1.Prime := hl qe List.mem_cons_self
      exact ⟨qe, List.mem_cons_self,
        ((Nat.prime_dvd_prime_iff_eq hq hqe_prime).mp (hq.dvd_of_dvd_pow hhead)).symm⟩
    · obtain ⟨qe', hmem, heq⟩ :=
        exists_mem_of_prime_dvd_prod hq (fun x hx ↦ hl x (List.mem_cons_of_mem _ hx)) htail
      exact ⟨qe', List.mem_cons_of_mem _ hmem, heq⟩

private structure LucasCert where
  p : ℕ
  a : ℕ
  factors : List (ℕ × ℕ)

private def checkCert (c : LucasCert) : Bool :=
  decide (2 ≤ c.p) &&
    decide (c.p - 1 < 2 ^ 30) &&
    decide ((c.factors.map fun qe ↦ qe.1 ^ qe.2).prod = c.p - 1) &&
    c.factors.all (fun qe ↦ decide (qe.1 ∈ smallPrimes)) &&
    decide (binPowMod c.a (c.p - 1) c.p = 1) &&
    c.factors.all (fun qe ↦ decide (binPowMod c.a ((c.p - 1) / qe.1) c.p ≠ 1))

private lemma prime_of_checkCert {c : LucasCert} (hc : checkCert c = true) : c.p.Prime := by
  unfold checkCert at hc
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hc
  rcases hc with ⟨⟨⟨⟨⟨hp2, hp_pow⟩, hprod⟩, hsmall⟩, hpow1⟩, hpownot⟩
  have h_ne : NeZero c.p := ⟨by omega⟩
  have ha_pow : (c.a : ZMod c.p) ^ (c.p - 1) = 1 := (binPowMod_eq_one_iff hp2 hp_pow).mp hpow1
  have ha_unit_mul : (c.a : ZMod c.p) * (c.a : ZMod c.p) ^ (c.p - 2) = 1 := by
    have hp_sub : c.p - 1 = (c.p - 2) + 1 := by omega
    have h := ha_pow
    rw [hp_sub, pow_succ, mul_comm] at h
    exact h
  let u : (ZMod c.p)ˣ :=
    Units.mkOfMulEqOne (c.a : ZMod c.p) ((c.a : ZMod c.p) ^ (c.p - 2)) ha_unit_mul
  have hu_pow_iff : ∀ k : ℕ, u ^ k = 1 ↔ (c.a : ZMod c.p) ^ k = 1 := fun k ↦ by
    rw [Units.ext_iff, Units.val_pow_eq_pow_val, Units.val_one]; rfl
  have hu_ord_dvd : orderOf u ∣ c.p - 1 :=
    orderOf_dvd_iff_pow_eq_one.mpr ((hu_pow_iff (c.p - 1)).mpr ha_pow)
  have hu_ord_le : orderOf u ≤ c.p - 1 := Nat.le_of_dvd (by omega) hu_ord_dvd
  have hu_ord_eq : orderOf u = c.p - 1 := by
    by_contra hne
    obtain ⟨m, hm⟩ := hu_ord_dvd
    have hm_ne1 : m ≠ 1 := fun hm1 ↦ by rw [hm1, mul_one] at hm; omega
    obtain ⟨q, hq_prime, t, rfl⟩ := Nat.exists_prime_and_dvd hm_ne1
    have hq_dvd_p1 : q ∣ c.p - 1 := ⟨orderOf u * t, by linarith⟩
    have hdiv_eq : (c.p - 1) / q = orderOf u * t := by
      have hp1_eq : c.p - 1 = q * (orderOf u * t) := by linarith
      rw [hp1_eq, Nat.mul_div_right _ hq_prime.pos]
    have h_ord_dvd_div : orderOf u ∣ (c.p - 1) / q := ⟨t, hdiv_eq⟩
    obtain ⟨qe, hqe_mem, rfl⟩ :=
      exists_mem_of_prime_dvd_prod hq_prime
        (fun qe hqe ↦ prime_of_mem_smallPrimes (hsmall qe hqe)) (hprod.symm ▸ hq_dvd_p1)
    have ha_div_one : (c.a : ZMod c.p) ^ ((c.p - 1) / qe.1) = 1 :=
      (hu_pow_iff _).mp (orderOf_dvd_iff_pow_eq_one.mp h_ord_dvd_div)
    have hdiv_lt : (c.p - 1) / qe.1 < 2 ^ 30 := lt_of_le_of_lt (Nat.div_le_self _ _) hp_pow
    exact hpownot qe hqe_mem ((binPowMod_eq_one_iff hp2 hdiv_lt).mpr ha_div_one)
  have hcard_ge : c.p - 1 ≤ Fintype.card (ZMod c.p)ˣ := hu_ord_eq ▸ orderOf_le_card_univ
  rw [ZMod.card_units_eq_totient] at hcard_ge
  have htot_lt : c.p.totient < c.p := Nat.totient_lt c.p (by omega)
  exact (Nat.totient_eq_iff_prime (by omega)).mp (by omega : c.p.totient = c.p - 1)

private def checkChainAux (r : ℕ) : LucasCert → List LucasCert → ℕ → Bool
  | c, [], target =>
      checkCert c && decide (c.p % 4 = r) && decide (target < c.p)
  | c, d :: rest, target =>
      checkCert c && decide (c.p % 4 = r) && decide (c.p < d.p) && decide (d.p ≤ 2 * c.p) &&
        checkChainAux r d rest target

private lemma cover_of_checkChainAux {r : ℕ} :
    ∀ {c : LucasCert} {rest : List LucasCert} {target n : ℕ},
      checkChainAux r c rest target = true →
      c.p ≤ 2 * n →
      n ≤ target →
      ∃ p, n < p ∧ p ≤ 2 * n ∧ p.Prime ∧ p % 4 = r
  | c, [], _, n, hch, hle2n, _ => by
    unfold checkChainAux at hch
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hch
    rcases hch with ⟨⟨hcert, hmod⟩, _⟩
    exact ⟨c.p, by omega, hle2n, prime_of_checkCert hcert, hmod⟩
  | c, _ :: _, _, n, hch, hle2n, hnt => by
    unfold checkChainAux at hch
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hch
    rcases hch with ⟨⟨⟨⟨hcert, hmod⟩, _⟩, _⟩, hrest⟩
    by_cases hnc : n < c.p
    · exact ⟨c.p, hnc, hle2n, prime_of_checkCert hcert, hmod⟩
    · exact cover_of_checkChainAux hrest (by omega) hnt

private def chain1 : List LucasCert :=
  [ ⟨17, 3, [(2, 4)]⟩, ⟨29, 2, [(2, 2), (7, 1)]⟩, ⟨41, 6, [(2, 3), (5, 1)]⟩,
    ⟨73, 5, [(2, 3), (3, 2)]⟩, ⟨113, 3, [(2, 4), (7, 1)]⟩, ⟨197, 2, [(2, 2), (7, 2)]⟩,
    ⟨337, 10, [(2, 4), (3, 1), (7, 1)]⟩, ⟨673, 5, [(2, 5), (3, 1), (7, 1)]⟩,
    ⟨1297, 10, [(2, 4), (3, 4)]⟩, ⟨2593, 7, [(2, 5), (3, 4)]⟩,
    ⟨4861, 11, [(2, 2), (3, 5), (5, 1)]⟩, ⟨9721, 7, [(2, 3), (3, 5), (5, 1)]⟩,
    ⟨19441, 13, [(2, 4), (3, 5), (5, 1)]⟩, ⟨37633, 5, [(2, 8), (3, 1), (7, 2)]⟩,
    ⟨72901, 2, [(2, 2), (3, 6), (5, 2)]⟩, ⟨144061, 2, [(2, 2), (3, 1), (5, 1), (7, 4)]⟩,
    ⟨286721, 11, [(2, 13), (5, 1), (7, 1)]⟩, ⟨562501, 14, [(2, 2), (3, 2), (5, 6)]⟩,
    ⟨1125001, 7, [(2, 3), (3, 2), (5, 6)]⟩,
    ⟨2236081, 17, [(2, 4), (3, 1), (5, 1), (7, 1), (11, 3)]⟩,
    ⟨4455001, 19, [(2, 3), (3, 4), (5, 4), (11, 1)]⟩,
    ⟨8910001, 19, [(2, 4), (3, 4), (5, 4), (11, 1)]⟩,
    ⟨17819341, 22, [(2, 2), (3, 1), (5, 1), (7, 2), (11, 1), (19, 1), (29, 1)]⟩,
    ⟨35622401, 3, [(2, 9), (5, 2), (11, 2), (23, 1)]⟩,
    ⟨71232253, 6, [(2, 2), (3, 1), (7, 1), (13, 1), (37, 1), (41, 1), (43, 1)]⟩,
    ⟨142449121, 19, [(2, 5), (3, 2), (5, 1), (11, 1), (17, 1), (23, 2)]⟩ ]

private def chain1Head : LucasCert := ⟨13, 2, [(2, 2), (3, 1)]⟩

private lemma checkChain1_ok :
    checkChainAux 1 chain1Head chain1 (10 ^ 8) = true := by decide

private def chain3 : List LucasCert :=
  [ ⟨11, 2, [(2, 1), (5, 1)]⟩, ⟨19, 2, [(2, 1), (3, 2)]⟩, ⟨31, 3, [(2, 1), (3, 1), (5, 1)]⟩,
    ⟨43, 3, [(2, 1), (3, 1), (7, 1)]⟩, ⟨71, 7, [(2, 1), (5, 1), (7, 1)]⟩,
    ⟨127, 3, [(2, 1), (3, 2), (7, 1)]⟩, ⟨251, 6, [(2, 1), (5, 3)]⟩,
    ⟨491, 2, [(2, 1), (5, 1), (7, 2)]⟩,
    ⟨883, 2, [(2, 1), (3, 2), (7, 2)]⟩, ⟨1471, 6, [(2, 1), (3, 1), (5, 1), (7, 2)]⟩,
    ⟨2647, 3, [(2, 1), (3, 3), (7, 2)]⟩, ⟨4051, 10, [(2, 1), (3, 4), (5, 2)]⟩,
    ⟨7351, 6, [(2, 1), (3, 1), (5, 2), (7, 2)]⟩, ⟨14407, 19, [(2, 1), (3, 1), (7, 4)]⟩,
    ⟨28351, 6, [(2, 1), (3, 4), (5, 2), (7, 1)]⟩,
    ⟨51031, 3, [(2, 1), (3, 6), (5, 1), (7, 1)]⟩, ⟨85751, 14, [(2, 1), (5, 3), (7, 3)]⟩,
    ⟨168071, 7, [(2, 1), (5, 1), (7, 5)]⟩, ⟨328051, 2, [(2, 1), (3, 8), (5, 2)]⟩,
    ⟨641411, 6, [(2, 1), (5, 1), (7, 3), (11, 1), (17, 1)]⟩,
    ⟨1275751, 3, [(2, 1), (3, 6), (5, 3), (7, 1)]⟩,
    ⟨2539351, 6, [(2, 1), (3, 5), (5, 2), (11, 1), (19, 1)]⟩,
    ⟨5071951, 3, [(2, 1), (3, 3), (5, 2), (13, 1), (17, 2)]⟩,
    ⟨10134671, 14, [(2, 1), (5, 1), (7, 2), (13, 1), (37, 1), (43, 1)]⟩,
    ⟨20263751, 7, [(2, 1), (5, 4), (13, 1), (29, 1), (43, 1)]⟩,
    ⟨40512599, 14, [(2, 1), (7, 1), (17, 3), (19, 1), (31, 1)]⟩,
    ⟨81017179, 10, [(2, 1), (3, 1), (11, 1), (19, 1), (23, 1), (53, 2)]⟩,
    ⟨162030367, 5, [(2, 1), (3, 2), (17, 1), (19, 1), (29, 1), (31, 2)]⟩ ]

private def chain3Head : LucasCert := ⟨7, 3, [(2, 1), (3, 1)]⟩

private lemma checkChain3_ok :
    checkChainAux 3 chain3Head chain3 (10 ^ 8) = true := by decide

/-! ### Public Bertrand-type theorems and sharpness characterizations on `ℕ` -/

/-- Bertrand's postulate for primes congruent to `1` modulo `4`: for every `n ≥ 7`, the interval
`(n, 2n]` contains a prime `p ≡ 1 (mod 4)`. -/
theorem exists_prime_mod_four_eq_one_in_double {n : ℕ} (hn : 7 ≤ n) :
    ∃ p, n < p ∧ p ≤ 2 * n ∧ p.Prime ∧ p % 4 = 1 := by
  by_cases hsmall : n ≤ 10 ^ 8
  · exact cover_of_checkChainAux checkChain1_ok (by change 13 ≤ 2 * n; omega) hsmall
  · push Not at hsmall
    have hx : (10 ^ 8 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hsmall.le
    obtain ⟨p, hgt, hle, hp, hmod⟩ :=
      Chebyshev.exists_prime_mod_four_analytic 1 (Or.inl rfl) hx
    exact ⟨p, by exact_mod_cast hgt, by exact_mod_cast hle, hp, hmod⟩

/-- Bertrand's postulate for primes congruent to `3` modulo `4` from the sharp threshold `n ≥ 4`:
for every `n ≥ 4`, the interval `(n, 2n]` contains a prime `p ≡ 3 (mod 4)`. -/
theorem exists_prime_mod_four_eq_three_in_double_of_four_le {n : ℕ} (hn : 4 ≤ n) :
    ∃ p, n < p ∧ p ≤ 2 * n ∧ p.Prime ∧ p % 4 = 3 := by
  by_cases hsmall : n ≤ 10 ^ 8
  · exact cover_of_checkChainAux checkChain3_ok (by change 7 ≤ 2 * n; omega) hsmall
  · push Not at hsmall
    have hx : (10 ^ 8 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hsmall.le
    obtain ⟨p, hgt, hle, hp, hmod⟩ :=
      Chebyshev.exists_prime_mod_four_analytic 3 (Or.inr rfl) hx
    exact ⟨p, by exact_mod_cast hgt, by exact_mod_cast hle, hp, hmod⟩

/-- Bertrand's postulate for primes congruent to `3` modulo `4` at the common threshold `n ≥ 7`:
for every `n ≥ 7`, the interval `(n, 2n]` contains a prime `p ≡ 3 (mod 4)`. -/
theorem exists_prime_mod_four_eq_three_in_double {n : ℕ} (hn : 7 ≤ n) :
    ∃ p, n < p ∧ p ≤ 2 * n ∧ p.Prime ∧ p % 4 = 3 :=
  exists_prime_mod_four_eq_three_in_double_of_four_le (by omega)

/-- Sharpness witness for `1 (mod 4)` at `n = 6`: no prime in `(6, 12]` is congruent to `1` modulo
`4` (the only primes in `(6, 12]` are `7` and `11`). -/
theorem not_exists_prime_mod_four_eq_one_in_double_six :
    ¬ ∃ p, 6 < p ∧ p ≤ 12 ∧ p.Prime ∧ p % 4 = 1 := by
  rintro ⟨p, hp1, hp2, hprime, hmod⟩
  interval_cases p <;> first | omega | (revert hprime; norm_num)

/-- Sharpness witness for `3 (mod 4)` at `n = 3`: no prime in `(3, 6]` is congruent to `3` modulo
`4` (the only prime in `(3, 6]` is `5`). -/
theorem not_exists_prime_mod_four_eq_three_in_double_three :
    ¬ ∃ p, 3 < p ∧ p ≤ 6 ∧ p.Prime ∧ p % 4 = 3 := by
  rintro ⟨p, hp1, hp2, _, hmod⟩
  interval_cases p <;> omega

/-- Non-existence of primes congruent to `3` modulo `4` in `(1, 2]`. -/
theorem not_exists_prime_mod_four_eq_three_in_double_one :
    ¬ ∃ p, 1 < p ∧ p ≤ 2 ∧ p.Prime ∧ p % 4 = 3 := by
  rintro ⟨p, hp1, hp2, _, hmod⟩
  have hp_eq : p = 2 := by omega
  omega

/-- Exact characterization of all natural numbers `n` for which `(n, 2n]` contains a prime
congruent to `1` modulo `4`. -/
theorem exists_prime_mod_four_eq_one_in_double_iff {n : ℕ} :
    (∃ p, n < p ∧ p ≤ 2 * n ∧ p.Prime ∧ p % 4 = 1) ↔ n = 3 ∨ n = 4 ∨ 7 ≤ n := by
  constructor
  · rintro ⟨p, hp1, hp2, hprime, hmod⟩
    by_cases hn7 : 7 ≤ n
    · exact Or.inr (Or.inr hn7)
    · interval_cases n
      · omega
      · omega
      · omega
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · interval_cases p <;> first | omega | (revert hprime; norm_num)
      · exfalso
        exact not_exists_prime_mod_four_eq_one_in_double_six ⟨p, hp1, hp2, hprime, hmod⟩
  · rintro (rfl | rfl | hn7)
    · exact ⟨5, by omega, by omega, by norm_num, by omega⟩
    · exact ⟨5, by omega, by omega, by norm_num, by omega⟩
    · exact exists_prime_mod_four_eq_one_in_double hn7

/-- Exact characterization of all natural numbers `n` for which `(n, 2n]` contains a prime
congruent to `3` modulo `4`. -/
theorem exists_prime_mod_four_eq_three_in_double_iff {n : ℕ} :
    (∃ p, n < p ∧ p ≤ 2 * n ∧ p.Prime ∧ p % 4 = 3) ↔ n = 2 ∨ 4 ≤ n := by
  constructor
  · rintro ⟨p, hp1, hp2, hprime, hmod⟩
    by_cases hn4 : 4 ≤ n
    · exact Or.inr hn4
    · interval_cases n
      · omega
      · exfalso
        exact not_exists_prime_mod_four_eq_three_in_double_one ⟨p, hp1, hp2, hprime, hmod⟩
      · exact Or.inl rfl
      · exfalso
        exact not_exists_prime_mod_four_eq_three_in_double_three ⟨p, hp1, hp2, hprime, hmod⟩
  · rintro (rfl | hn4)
    · exact ⟨3, by omega, by omega, by norm_num, by omega⟩
    · exact exists_prime_mod_four_eq_three_in_double_of_four_le hn4

/-- There are infinitely many primes congruent to `1` modulo `4`. -/
theorem infinite_prime_mod_four_eq_one : {p : ℕ | p.Prime ∧ p % 4 = 1}.Infinite := by
  rw [Set.infinite_iff_exists_gt]
  intro n
  obtain ⟨p, hgt, _, hp, hmod⟩ :=
    exists_prime_mod_four_eq_one_in_double (show 7 ≤ max n 7 by omega)
  exact ⟨p, ⟨hp, hmod⟩, lt_of_le_of_lt (le_max_left n 7) hgt⟩

/-- There are infinitely many primes congruent to `3` modulo `4`. -/
theorem infinite_prime_mod_four_eq_three : {p : ℕ | p.Prime ∧ p % 4 = 3}.Infinite := by
  rw [Set.infinite_iff_exists_gt]
  intro n
  obtain ⟨p, hgt, _, hp, hmod⟩ :=
    exists_prime_mod_four_eq_three_in_double (show 7 ≤ max n 7 by omega)
  exact ⟨p, ⟨hp, hmod⟩, lt_of_le_of_lt (le_max_left n 7) hgt⟩

private lemma half_lt_cast_iff_lt_two_mul {n p : ℕ} : (n : ℝ) / 2 < (p : ℝ) ↔ n < 2 * p := by
  rw [div_lt_iff₀ two_pos, show (p : ℝ) * 2 = ((2 * p : ℕ) : ℝ) by push_cast; ring, Nat.cast_lt]

/-- **Erdős's Modulo-4 Bertrand Theorem (`p % 4 = 3`, natural-number form)**: for every `n ≥ 7`,
there exists a prime `p` with `p % 4 = 3`, `n < 2 * p`, and `p ≤ n`. -/
theorem exists_prime_mod_four_eq_three_lt_two_mul {n : ℕ} (hn : 7 ≤ n) :
    ∃ p : ℕ, p.Prime ∧ p % 4 = 3 ∧ n < 2 * p ∧ p ≤ n := by
  rcases eq_or_lt_of_le hn with rfl | h8
  · exact ⟨7, by norm_num, by decide, by omega, le_rfl⟩
  · obtain ⟨p, hgt, hle, hp, hmod⟩ :=
      exists_prime_mod_four_eq_three_in_double_of_four_le (by omega : 4 ≤ n / 2)
    exact ⟨p, hp, hmod, by omega, by omega⟩

/-- **Erdős's Modulo-4 Bertrand Theorem (`p % 4 = 3`, half-window form)**: for every `n ≥ 7`,
there exists a prime `p` with `p % 4 = 3` and `(n : ℝ) / 2 < p ≤ n`. -/
theorem exists_prime_mod_four_eq_three_in_half_window {n : ℕ} (hn : 7 ≤ n) :
    ∃ p : ℕ, p.Prime ∧ p % 4 = 3 ∧ (n : ℝ) / 2 < (p : ℝ) ∧ p ≤ n :=
  let ⟨p, hp, hmod, hgt, hle⟩ := exists_prime_mod_four_eq_three_lt_two_mul hn
  ⟨p, hp, hmod, half_lt_cast_iff_lt_two_mul.mpr hgt, hle⟩

/-- Exact classification of all natural numbers `n` whose half-window `(n / 2, n]` contains a
prime `p ≡ 3 (mod 4)`: such a prime exists if and only if `n ∉ {0, 1, 2, 6}`. -/
theorem exists_prime_mod_four_eq_three_in_half_window_iff (n : ℕ) :
    (∃ p : ℕ, p.Prime ∧ p % 4 = 3 ∧ (n : ℝ) / 2 < (p : ℝ) ∧ p ≤ n) ↔
      n ∉ ({0, 1, 2, 6} : Finset ℕ) := by
  simp only [half_lt_cast_iff_lt_two_mul, Finset.mem_insert, Finset.mem_singleton, not_or]
  by_cases hn7 : 7 ≤ n
  · exact ⟨fun _ ↦ by omega, fun _ ↦ exists_prime_mod_four_eq_three_lt_two_mul hn7⟩
  · exact ⟨fun ⟨p, _, hmod, h1, h2⟩ ↦ by omega,
      fun _ ↦ ⟨3, by norm_num, by decide, by omega, by omega⟩⟩

/-- Sharpness counterexample at `n = 6`: the half-window `(3, 6]` contains no prime congruent to
`3` modulo `4` (its only prime is `5 ≡ 1 (mod 4)`). -/
theorem not_exists_prime_mod_four_eq_three_in_half_window_six :
    ¬∃ p : ℕ, p.Prime ∧ p % 4 = 3 ∧ (6 : ℝ) / 2 < (p : ℝ) ∧ p ≤ 6 := by
  intro h; rw [← Nat.cast_ofNat (n := 6), exists_prime_mod_four_eq_three_in_half_window_iff] at h
  exact h (by decide)

/-- **Erdős's Modulo-4 Bertrand Theorem (`p % 4 = 1`, natural-number form)**: for every `n ≥ 13`,
there exists a prime `p` with `p % 4 = 1`, `n < 2 * p`, and `p ≤ n`. -/
theorem exists_prime_mod_four_eq_one_lt_two_mul {n : ℕ} (hn : 13 ≤ n) :
    ∃ p : ℕ, p.Prime ∧ p % 4 = 1 ∧ n < 2 * p ∧ p ≤ n := by
  rcases eq_or_lt_of_le hn with rfl | h14
  · exact ⟨13, by norm_num, by decide, by omega, le_rfl⟩
  · obtain ⟨p, hgt, hle, hp, hmod⟩ := exists_prime_mod_four_eq_one_in_double (by omega : 7 ≤ n / 2)
    exact ⟨p, hp, hmod, by omega, by omega⟩

/-- **Erdős's Modulo-4 Bertrand Theorem (`p % 4 = 1`, half-window form)**: for every `n ≥ 13`,
there exists a prime `p` with `p % 4 = 1` and `(n : ℝ) / 2 < p ≤ n`. -/
theorem exists_prime_mod_four_eq_one_in_half_window {n : ℕ} (hn : 13 ≤ n) :
    ∃ p : ℕ, p.Prime ∧ p % 4 = 1 ∧ (n : ℝ) / 2 < (p : ℝ) ∧ p ≤ n :=
  let ⟨p, hp, hmod, hgt, hle⟩ := exists_prime_mod_four_eq_one_lt_two_mul hn
  ⟨p, hp, hmod, half_lt_cast_iff_lt_two_mul.mpr hgt, hle⟩

/-- Exact classification of all natural numbers `n` whose half-window `(n / 2, n]` contains a
prime `p ≡ 1 (mod 4)`: such a prime exists if and only if
`n ∉ {0, 1, 2, 3, 4, 10, 11, 12}`. -/
theorem exists_prime_mod_four_eq_one_in_half_window_iff (n : ℕ) :
    (∃ p : ℕ, p.Prime ∧ p % 4 = 1 ∧ (n : ℝ) / 2 < (p : ℝ) ∧ p ≤ n) ↔
      n ∉ ({0, 1, 2, 3, 4, 10, 11, 12} : Finset ℕ) := by
  simp only [half_lt_cast_iff_lt_two_mul, Finset.mem_insert, Finset.mem_singleton, not_or]
  by_cases hn13 : 13 ≤ n
  · exact ⟨fun _ ↦ by omega, fun _ ↦ exists_prime_mod_four_eq_one_lt_two_mul hn13⟩
  · refine ⟨fun ⟨p, hp, hmod, h1, h2⟩ ↦ ?_,
      fun _ ↦ ⟨5, by norm_num, by decide, by omega, by omega⟩⟩
    have hp2 := hp.two_le
    have hp9 : p ≠ 9 := by rintro rfl; norm_num at hp
    omega

/-- Sharpness counterexample at `n = 12`: the half-window `(6, 12]` contains no prime congruent to
`1` modulo `4` (its primes are `7` and `11`, both congruent to `3` modulo `4`). -/
theorem not_exists_prime_mod_four_eq_one_in_half_window_twelve :
    ¬∃ p : ℕ, p.Prime ∧ p % 4 = 1 ∧ (12 : ℝ) / 2 < (p : ℝ) ∧ p ≤ 12 := by
  intro h; rw [← Nat.cast_ofNat (n := 12), exists_prime_mod_four_eq_one_in_half_window_iff] at h
  exact h (by decide)

end Nat

namespace Real

private lemma exists_prime_mod_four_in_double_of_nat {k r : ℕ} {x : ℝ} (hx : (k : ℝ) ≤ x)
    (H : ∀ n, k ≤ n → ∃ p, n < p ∧ p ≤ 2 * n ∧ p.Prime ∧ p % 4 = r) :
    ∃ p : ℕ, x < (p : ℝ) ∧ (p : ℝ) ≤ 2 * x ∧ p.Prime ∧ p % 4 = r := by
  obtain ⟨p, hgt, hle, hp, hmod⟩ := H ⌊x⌋₊ (Nat.le_floor (by exact_mod_cast hx))
  exact ⟨p, (Nat.lt_floor_add_one x).trans_le (by exact_mod_cast (by omega : ⌊x⌋₊ + 1 ≤ p)),
    (by exact_mod_cast hle : (p : ℝ) ≤ 2 * ⌊x⌋₊).trans
      (by linarith [Nat.floor_le ((Nat.cast_nonneg k).trans hx)]), hp, hmod⟩

/-- Real-interval Bertrand theorem for primes congruent to `1` modulo `4`: for every `x ≥ 7`,
there exists a prime `p` with `x < p ≤ 2x` and `p ≡ 1 (mod 4)`. -/
theorem exists_prime_mod_four_eq_one_in_double {x : ℝ} (hx : 7 ≤ x) :
    ∃ p : ℕ, x < (p : ℝ) ∧ (p : ℝ) ≤ 2 * x ∧ p.Prime ∧ p % 4 = 1 :=
  exists_prime_mod_four_in_double_of_nat (k := 7) hx fun _ ↦
    Nat.exists_prime_mod_four_eq_one_in_double

/-- Real-interval Bertrand theorem for primes congruent to `3` modulo `4` from the sharp threshold
`x ≥ 4`: for every `x ≥ 4`, there exists a prime `p` with `x < p ≤ 2x` and `p ≡ 3 (mod 4)`. -/
theorem exists_prime_mod_four_eq_three_in_double_of_four_le {x : ℝ} (hx : 4 ≤ x) :
    ∃ p : ℕ, x < (p : ℝ) ∧ (p : ℝ) ≤ 2 * x ∧ p.Prime ∧ p % 4 = 3 :=
  exists_prime_mod_four_in_double_of_nat (k := 4) hx fun _ ↦
    Nat.exists_prime_mod_four_eq_three_in_double_of_four_le

/-- Real-interval Bertrand theorem for primes congruent to `3` modulo `4` at the common threshold
`x ≥ 7`: for every `x ≥ 7`, there exists a prime `p` with `x < p ≤ 2x` and `p ≡ 3 (mod 4)`. -/
theorem exists_prime_mod_four_eq_three_in_double {x : ℝ} (hx : 7 ≤ x) :
    ∃ p : ℕ, x < (p : ℝ) ∧ (p : ℝ) ≤ 2 * x ∧ p.Prime ∧ p % 4 = 3 :=
  exists_prime_mod_four_eq_three_in_double_of_four_le (by linarith)

end Real
