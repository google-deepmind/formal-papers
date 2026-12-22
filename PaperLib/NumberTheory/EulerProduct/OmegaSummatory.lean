module

public import PaperLib.NumberTheory.EulerProduct.MeisselMertens
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.NumberTheory.ArithmeticFunction.Misc

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.Chebyshev

/-!
# Summatory Function of Distinct Prime Factors and Mertens Estimates

Establishes the elementary divisor-swap summatory identity, boundary evaluations, two-sided
Mertens comparisons, refined asymptotic formula with the Meissel--Mertens constant, average-order
limit, and global Mertens-type `O(N log log N)` bounds for the distinct-prime-factor counting
function `ω = ArithmeticFunction.cardDistinctFactors`.

## Main declarations

- `ArithmeticFunction.sum_Icc_cardDistinctFactors_eq`:
  `∑ n ∈ Finset.Icc 1 N, ω n = ∑ p ∈ Nat.primesLE N, N / p`.
- `ArithmeticFunction.sum_Icc_cardDistinctFactors_zero`,
  `ArithmeticFunction.sum_Icc_cardDistinctFactors_one`,
  `ArithmeticFunction.sum_Icc_cardDistinctFactors_two`,
  `ArithmeticFunction.sum_Icc_cardDistinctFactors_six`: concrete evaluations for `N = 0, 1, 2, 6`.
- `ArithmeticFunction.primeCounting_le_sum_Icc_cardDistinctFactors`:
  elementary lower bound `Nat.primeCounting N ≤ ∑ n ∈ Finset.Icc 1 N, ω n`.
- `ArithmeticFunction.sum_Icc_cardDistinctFactors_le_mul_mertensSecondSum`,
  `ArithmeticFunction.mul_mertensSecondSum_sub_primeCounting_le`:
  two-sided comparison `N * M₂(N) - π(N) ≤ ∑ n ∈ Icc 1 N, ω n ≤ N * M₂(N)`.
- `ArithmeticFunction.exists_pos_const_sum_Icc_cardDistinctFactors_le`:
  global explicit bound `∑ n ∈ Finset.Icc 1 N, (ω n : ℝ) ≤ C * N * log (log N)` for all `N ≥ 3`.
- `ArithmeticFunction.isBigO_sum_Icc_cardDistinctFactors`:
  `(fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N, (ω n : ℝ)) =O[atTop] fun N ↦ N * log (log N)`.
- `ArithmeticFunction.sum_Icc_cardDistinctFactors_sub_mertens_isBigO`:
  refined asymptotic `(∑ n ∈ Icc 1 N, ω n) - N * log (log N) - B * N =O[atTop] (N / log N)`.
- `ArithmeticFunction.tendsto_sum_Icc_cardDistinctFactors_div_mul_log_log`,
  `ArithmeticFunction.isTheta_sum_Icc_cardDistinctFactors`:
  average-order limit `(∑ n ∈ Icc 1 N, ω n) / (N * log (log N)) → 1` and exact `Θ`-order.

## References

* A. P. Sowa, J. Fransson, *Solving the Bose-Hubbard model in new ways*, arXiv:2106.09324 (2021)
  (source licensed under CC BY 4.0).
-/

public section

open Filter Finset
open scoped Asymptotics Topology

namespace ArithmeticFunction

open scoped omega

/-! ### Elementary Summatory Identity and Boundary Checks -/

section ElementaryIdentity

private lemma card_Icc_filter_dvd_eq_div (N p : ℕ) (hp : 0 < p) :
    ((Icc 1 N).filter (p ∣ ·)).card = N / p := by
  have hcard : (Icc 1 (N / p)).card = ((Icc 1 N).filter (p ∣ ·)).card := by
    refine Finset.card_bij (fun k _ ↦ p * k) (fun k hk ↦ ?_)
      (fun k₁ _ k₂ _ h ↦ Nat.mul_left_cancel hp h) (fun n hn ↦ ?_)
    · simp only [mem_Icc] at hk
      simp only [mem_filter, mem_Icc]
      exact ⟨⟨Nat.succ_le_of_lt (Nat.mul_pos hp hk.1),
        (Nat.mul_le_mul_left p hk.2).trans (Nat.mul_div_le N p)⟩, dvd_mul_right p k⟩
    · simp only [mem_filter, mem_Icc] at hn
      rcases hn.2 with ⟨k, rfl⟩
      have hk0 : k ≠ 0 := by rintro rfl; omega
      have hk_le : k ≤ N / p := Nat.le_div_iff_mul_le hp |>.mpr (by rw [mul_comm]; exact hn.1.2)
      exact ⟨k, mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr hk0, hk_le⟩, rfl⟩
  rw [← hcard, Nat.card_Icc, Nat.add_sub_cancel]

/-- Exact summatory identity for the distinct-prime-factor counting function `ω`:
`∑ n ∈ Finset.Icc 1 N, ω n = ∑ p ∈ Nat.primesLE N, N / p`. -/
theorem sum_Icc_cardDistinctFactors_eq (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, ω n = ∑ p ∈ Nat.primesLE N, N / p := by
  have hpf (n : ℕ) (hn : n ∈ Icc 1 N) :
      n.primeFactors = (Nat.primesLE N).filter (· ∣ n) := by
    simp only [mem_Icc] at hn
    have hn0 : n ≠ 0 := Nat.pos_iff_ne_zero.mp hn.1
    ext p
    simp only [mem_filter, Nat.mem_primesLE, Nat.mem_primeFactors, ne_eq]
    refine ⟨fun ⟨hp, hdvd, _⟩ ↦ ⟨⟨?_, hp⟩, hdvd⟩, fun ⟨⟨_, hp⟩, hdvd⟩ ↦ ⟨hp, hdvd, hn0⟩⟩
    exact (Nat.le_of_dvd hn.1 hdvd).trans hn.2
  calc ∑ n ∈ Icc 1 N, ω n
      = ∑ n ∈ Icc 1 N, n.primeFactors.card :=
        sum_congr rfl fun _ _ ↦ cardDistinctFactors_eq_card_primeFactors
    _ = ∑ n ∈ Icc 1 N, ((Nat.primesLE N).filter (· ∣ n)).card :=
        sum_congr rfl fun n hn ↦ by rw [hpf n hn]
    _ = ∑ n ∈ Icc 1 N, ∑ p ∈ Nat.primesLE N, (if p ∣ n then 1 else 0) :=
        sum_congr rfl fun _ _ ↦ by rw [card_filter]
    _ = ∑ p ∈ Nat.primesLE N, ∑ n ∈ Icc 1 N, (if p ∣ n then 1 else 0) := sum_comm
    _ = ∑ p ∈ Nat.primesLE N, ((Icc 1 N).filter (p ∣ ·)).card :=
        sum_congr rfl fun _ _ ↦ by rw [card_filter]
    _ = ∑ p ∈ Nat.primesLE N, N / p :=
        sum_congr rfl fun p hp ↦ card_Icc_filter_dvd_eq_div N p (Nat.prime_of_mem_primesLE hp).pos

/-- Boundary evaluation at `N = 0`: `∑ n ∈ Finset.Icc 1 0, ω n = 0`. -/
theorem sum_Icc_cardDistinctFactors_zero : ∑ n ∈ Finset.Icc 1 0, ω n = 0 := by simp

/-- Boundary evaluation at `N = 1`: `∑ n ∈ Finset.Icc 1 1, ω n = 0`. -/
theorem sum_Icc_cardDistinctFactors_one : ∑ n ∈ Finset.Icc 1 1, ω n = 0 := by simp

/-- Boundary evaluation at `N = 2`: `∑ n ∈ Finset.Icc 1 2, ω n = 1`. -/
theorem sum_Icc_cardDistinctFactors_two : ∑ n ∈ Finset.Icc 1 2, ω n = 1 := by
  have hP : Nat.primesLE 2 = {2} := by decide
  rw [sum_Icc_cardDistinctFactors_eq, hP, sum_singleton]

/-- Concrete check at `N = 6`: `∑ n ∈ Finset.Icc 1 6, ω n = 6`
(since `6 / 2 + 6 / 3 + 6 / 5 = 3 + 2 + 1 = 6`). -/
theorem sum_Icc_cardDistinctFactors_six : ∑ n ∈ Finset.Icc 1 6, ω n = 6 := by
  have hP : Nat.primesLE 6 = {2, 3, 5} := by decide
  rw [sum_Icc_cardDistinctFactors_eq, hP]
  simp [sum_insert, sum_singleton]

/-- Elementary lower bound by the prime counting function:
`Nat.primeCounting N ≤ ∑ n ∈ Finset.Icc 1 N, ω n`. -/
theorem primeCounting_le_sum_Icc_cardDistinctFactors (N : ℕ) :
    Nat.primeCounting N ≤ ∑ n ∈ Finset.Icc 1 N, ω n := by
  rw [sum_Icc_cardDistinctFactors_eq, ← Nat.primesLE_card_eq_primeCounting, card_eq_sum_ones]
  exact sum_le_sum fun p hp ↦
    Nat.div_pos (Nat.le_of_mem_primesLE hp) (Nat.prime_of_mem_primesLE hp).pos

end ElementaryIdentity

/-! ### Mertens Comparison Inequalities -/

section MertensComparison

/-- Mertens-type upper bound for the summatory function of `ω`:
`∑ n ∈ Finset.Icc 1 N, (ω n : ℝ) ≤ (N : ℝ) * EulerProduct.mertensSecondSum (N : ℝ)`. -/
theorem sum_Icc_cardDistinctFactors_le_mul_mertensSecondSum (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, (ω n : ℝ) ≤ (N : ℝ) * EulerProduct.mertensSecondSum (N : ℝ) := by
  rw [← Nat.cast_sum, sum_Icc_cardDistinctFactors_eq, Nat.cast_sum,
    EulerProduct.mertensSecondSum_eq, Nat.floor_natCast, mul_sum]
  refine sum_le_sum fun p hp ↦ ?_
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Nat.prime_of_mem_primesLE hp).pos
  rw [mul_one_div, le_div_iff₀ hp_pos]
  exact_mod_cast Nat.div_mul_le_self N p

/-- Elementary lower bound comparing the summatory function of `ω` with `N * M₂(N) - π(N)`:
`(N : ℝ) * EulerProduct.mertensSecondSum (N : ℝ) - (Nat.primeCounting N : ℝ) ≤
  ∑ n ∈ Finset.Icc 1 N, (ω n : ℝ)`. -/
theorem mul_mertensSecondSum_sub_primeCounting_le (N : ℕ) :
    (N : ℝ) * EulerProduct.mertensSecondSum (N : ℝ) - (Nat.primeCounting N : ℝ) ≤
      ∑ n ∈ Finset.Icc 1 N, (ω n : ℝ) := by
  rw [← Nat.cast_sum, sum_Icc_cardDistinctFactors_eq, Nat.cast_sum,
    EulerProduct.mertensSecondSum_eq, Nat.floor_natCast, mul_sum,
    ← Nat.primesLE_card_eq_primeCounting, card_eq_sum_ones, Nat.cast_sum, Nat.cast_one,
    ← sum_sub_distrib]
  refine sum_le_sum fun p hp ↦ ?_
  have hp_prime : p.Prime := Nat.prime_of_mem_primesLE hp
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_prime.pos
  rw [mul_one_div, sub_le_iff_le_add, div_le_iff₀ hp_pos]
  have hdiv : N = p * (N / p) + N % p := (Nat.div_add_mod N p).symm
  have hmod : N % p < p := Nat.mod_lt N hp_prime.pos
  have hnat : N ≤ (N / p + 1) * p := by
    calc N = p * (N / p) + N % p := hdiv
      _ ≤ p * (N / p) + p := Nat.add_le_add_left hmod.le _
      _ = (N / p + 1) * p := by ring
  exact_mod_cast hnat

end MertensComparison

/-! ### Global Bounds and Mertens-Type Asymptotics -/

section Asymptotics

private lemma one_lt_log_of_three_le {N : ℕ} (hN : 3 ≤ N) : 1 < Real.log (N : ℝ) := by
  rw [← Real.log_exp 1]
  exact Real.log_lt_log (Real.exp_pos 1) (Real.exp_one_lt_three.trans_le (by exact_mod_cast hN))

private lemma log_log_pos_of_three_le {N : ℕ} (hN : 3 ≤ N) :
    0 < Real.log (Real.log (N : ℝ)) :=
  Real.log_pos (one_lt_log_of_three_le hN)

/-- Explicit global Mertens-type upper bound for `∑ n ∈ Finset.Icc 1 N, (ω n : ℝ)` valid for all
`N ≥ 3`. -/
theorem exists_pos_const_sum_Icc_cardDistinctFactors_le :
    ∃ C > 0, ∀ N : ℕ, 3 ≤ N →
      ∑ n ∈ Finset.Icc 1 N, (ω n : ℝ) ≤ C * (N : ℝ) * Real.log (Real.log N) := by
  let c₀ : ℝ := Real.log (Real.log 3)
  have hc₀_pos : 0 < c₀ := log_log_pos_of_three_le le_rfl
  let M : ℝ := |EulerProduct.meisselMertensConstant| + 15
  have hM_nonneg : 0 ≤ M := by positivity
  refine ⟨1 + M / c₀, by positivity, fun N hN ↦ ?_⟩
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 2 ≤ N)
  have hlog_gt1 : 1 < Real.log (N : ℝ) := one_lt_log_of_three_le hN
  have hc₀_le : c₀ ≤ Real.log (Real.log (N : ℝ)) := by
    refine Real.log_le_log (one_lt_log_of_three_le le_rfl |> zero_lt_one.trans) ?_
    exact Real.log_le_log (by norm_num) (by exact_mod_cast hN)
  have hmert := (abs_le.mp
    (EulerProduct.abs_mertensSecondSum_sub_log_log_sub_meisselMertensConstant_le hN2)).2
  have h15 : 15 / Real.log (N : ℝ) ≤ 15 := div_le_self (by norm_num) hlog_gt1.le
  have hm_le : EulerProduct.meisselMertensConstant ≤ |EulerProduct.meisselMertensConstant| :=
    le_abs_self _
  have hmert_upper : EulerProduct.mertensSecondSum (N : ℝ) ≤ Real.log (Real.log (N : ℝ)) + M := by
    simp only [M]; linarith
  have hratio : 1 ≤ Real.log (Real.log (N : ℝ)) / c₀ := (one_le_div hc₀_pos).mpr hc₀_le
  have hmul : M ≤ (M / c₀) * Real.log (Real.log (N : ℝ)) := by
    calc M = M * 1 := (mul_one M).symm
      _ ≤ M * (Real.log (Real.log (N : ℝ)) / c₀) := mul_le_mul_of_nonneg_left hratio hM_nonneg
      _ = (M / c₀) * Real.log (Real.log (N : ℝ)) := by ring
  have hN_nonneg : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  calc ∑ n ∈ Icc 1 N, (ω n : ℝ)
      ≤ (N : ℝ) * EulerProduct.mertensSecondSum (N : ℝ) :=
        sum_Icc_cardDistinctFactors_le_mul_mertensSecondSum N
    _ ≤ (N : ℝ) * ((1 + M / c₀) * Real.log (Real.log (N : ℝ))) :=
        mul_le_mul_of_nonneg_left (by linarith) hN_nonneg
    _ = (1 + M / c₀) * (N : ℝ) * Real.log (Real.log (N : ℝ)) := by ring

/-- Mertens-type asymptotic upper bound:
`∑ n ∈ Finset.Icc 1 N, ω n = O(N * log (log N))` as `N → ∞`. -/
theorem isBigO_sum_Icc_cardDistinctFactors :
    (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N, (ω n : ℝ)) =O[Filter.atTop]
      fun N ↦ (N : ℝ) * Real.log (Real.log N) := by
  obtain ⟨C, _, hC⟩ := exists_pos_const_sum_Icc_cardDistinctFactors_le
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [eventually_ge_atTop 3] with N hN
  have hS_nonneg : 0 ≤ ∑ n ∈ Icc 1 N, (ω n : ℝ) := sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have hR_nonneg : 0 ≤ (N : ℝ) * Real.log (Real.log (N : ℝ)) :=
    mul_nonneg (Nat.cast_nonneg N) (log_log_pos_of_three_le hN).le
  rw [Real.norm_of_nonneg hS_nonneg, Real.norm_of_nonneg hR_nonneg, ← mul_assoc]
  exact hC N hN

/-- Refined Mertens asymptotic formula for the summatory function of `ω`:
`(∑ n ∈ Finset.Icc 1 N, ω n) - N * log (log N) - B * N = O(N / log N)` as `N → ∞`,
where `B = EulerProduct.meisselMertensConstant`. -/
theorem sum_Icc_cardDistinctFactors_sub_mertens_isBigO :
    (fun N : ℕ ↦ (∑ n ∈ Finset.Icc 1 N, (ω n : ℝ)) -
        (N : ℝ) * Real.log (Real.log N) - EulerProduct.meisselMertensConstant * (N : ℝ))
      =O[Filter.atTop] fun N : ℕ ↦ (N : ℝ) / Real.log N := by
  have hpi : ∀ᶠ N : ℕ in atTop,
      (Nat.primeCounting N : ℝ) ≤ (Real.log 4 + 1) * (N : ℝ) / Real.log N := by
    have hcheb := tendsto_natCast_atTop_atTop.eventually
      (Chebyshev.eventually_primeCounting_le (ε := 1) one_pos)
    filter_upwards [hcheb] with N hN
    simpa only [Nat.floor_natCast] using hN
  refine Asymptotics.IsBigO.of_bound (Real.log 4 + 16) ?_
  filter_upwards [eventually_ge_atTop 3, hpi] with N hN hpiN
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 2 ≤ N)
  have hN_nonneg : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hlog_pos : 0 < Real.log (N : ℝ) := zero_lt_one.trans (one_lt_log_of_three_le hN)
  have hrhs_nonneg : 0 ≤ (N : ℝ) / Real.log N := div_nonneg hN_nonneg hlog_pos.le
  have hupper := sum_Icc_cardDistinctFactors_le_mul_mertensSecondSum N
  have hlower := mul_mertensSecondSum_sub_primeCounting_le N
  have hdiff_mert : |∑ n ∈ Icc 1 N, (ω n : ℝ) -
      (N : ℝ) * EulerProduct.mertensSecondSum (N : ℝ)| ≤ (Nat.primeCounting N : ℝ) :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  have hmert := EulerProduct.abs_mertensSecondSum_sub_log_log_sub_meisselMertensConstant_le hN2
  rw [Real.norm_eq_abs, Real.norm_of_nonneg hrhs_nonneg]
  calc |∑ n ∈ Icc 1 N, (ω n : ℝ) - (N : ℝ) * Real.log (Real.log (N : ℝ)) -
          EulerProduct.meisselMertensConstant * (N : ℝ)|
      = |(∑ n ∈ Icc 1 N, (ω n : ℝ) - (N : ℝ) * EulerProduct.mertensSecondSum (N : ℝ)) +
          (N : ℝ) * (EulerProduct.mertensSecondSum (N : ℝ) - Real.log (Real.log (N : ℝ)) -
            EulerProduct.meisselMertensConstant)| := by congr 1; ring
    _ ≤ |∑ n ∈ Icc 1 N, (ω n : ℝ) - (N : ℝ) * EulerProduct.mertensSecondSum (N : ℝ)| +
          |(N : ℝ) * (EulerProduct.mertensSecondSum (N : ℝ) - Real.log (Real.log (N : ℝ)) -
            EulerProduct.meisselMertensConstant)| := abs_add_le _ _
    _ = |∑ n ∈ Icc 1 N, (ω n : ℝ) - (N : ℝ) * EulerProduct.mertensSecondSum (N : ℝ)| +
          (N : ℝ) * |EulerProduct.mertensSecondSum (N : ℝ) - Real.log (Real.log (N : ℝ)) -
            EulerProduct.meisselMertensConstant| := by
        rw [abs_mul, abs_of_nonneg hN_nonneg]
    _ ≤ (Nat.primeCounting N : ℝ) + (N : ℝ) * (15 / Real.log (N : ℝ)) :=
        add_le_add hdiff_mert (mul_le_mul_of_nonneg_left hmert hN_nonneg)
    _ ≤ (Real.log 4 + 1) * (N : ℝ) / Real.log N + (N : ℝ) * (15 / Real.log (N : ℝ)) :=
        add_le_add hpiN le_rfl
    _ = (Real.log 4 + 16) * ((N : ℝ) / Real.log N) := by ring

/-- Average order of `ω`:
`(∑ n ∈ Finset.Icc 1 N, ω n) / (N * log (log N)) → 1` as `N → ∞`. -/
theorem tendsto_sum_Icc_cardDistinctFactors_div_mul_log_log :
    Tendsto (fun N : ℕ ↦
        (∑ n ∈ Finset.Icc 1 N, (ω n : ℝ)) / ((N : ℝ) * Real.log (Real.log N)))
      atTop (𝓝 1) := by
  obtain ⟨C, hC⟩ := sum_Icc_cardDistinctFactors_sub_mertens_isBigO.bound
  let A : ℝ := max C 0 + |EulerProduct.meisselMertensConstant|
  have hbound : ∀ᶠ N : ℕ in atTop,
      ‖(∑ n ∈ Icc 1 N, (ω n : ℝ)) / ((N : ℝ) * Real.log (Real.log N)) - 1‖ ≤
        A / Real.log (Real.log N) := by
    filter_upwards [eventually_ge_atTop 3, hC] with N hN hCN
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlog_gt1 : 1 < Real.log (N : ℝ) := one_lt_log_of_three_le hN
    have hll_pos : 0 < Real.log (Real.log (N : ℝ)) := log_log_pos_of_three_le hN
    have hden_pos : 0 < (N : ℝ) * Real.log (Real.log (N : ℝ)) := mul_pos hN_pos hll_pos
    rw [Real.norm_eq_abs,
      Real.norm_of_nonneg (div_nonneg hN_pos.le (zero_lt_one.trans hlog_gt1).le)] at hCN
    rw [Real.norm_eq_abs]
    have hN_div_le : (N : ℝ) / Real.log (N : ℝ) ≤ (N : ℝ) := div_le_self hN_pos.le hlog_gt1.le
    have hC_bound : C * ((N : ℝ) / Real.log (N : ℝ)) ≤ max C 0 * (N : ℝ) := by
      calc C * ((N : ℝ) / Real.log (N : ℝ))
          ≤ max C 0 * ((N : ℝ) / Real.log (N : ℝ)) :=
            mul_le_mul_of_nonneg_right (le_max_left C 0)
              (div_nonneg hN_pos.le (zero_lt_one.trans hlog_gt1).le)
        _ ≤ max C 0 * (N : ℝ) := mul_le_mul_of_nonneg_left hN_div_le (le_max_right C 0)
    have hnum : |∑ n ∈ Icc 1 N, (ω n : ℝ) - (N : ℝ) * Real.log (Real.log (N : ℝ))| ≤
        A * (N : ℝ) := by
      calc |∑ n ∈ Icc 1 N, (ω n : ℝ) - (N : ℝ) * Real.log (Real.log (N : ℝ))|
          = |(∑ n ∈ Icc 1 N, (ω n : ℝ) - (N : ℝ) * Real.log (Real.log (N : ℝ)) -
              EulerProduct.meisselMertensConstant * (N : ℝ)) +
              EulerProduct.meisselMertensConstant * (N : ℝ)| := by congr 1; ring
        _ ≤ |∑ n ∈ Icc 1 N, (ω n : ℝ) - (N : ℝ) * Real.log (Real.log (N : ℝ)) -
              EulerProduct.meisselMertensConstant * (N : ℝ)| +
              |EulerProduct.meisselMertensConstant * (N : ℝ)| := abs_add_le _ _
        _ ≤ C * ((N : ℝ) / Real.log (N : ℝ)) +
              |EulerProduct.meisselMertensConstant| * (N : ℝ) := by
            rw [abs_mul, abs_of_nonneg hN_pos.le]; exact add_le_add hCN le_rfl
        _ ≤ max C 0 * (N : ℝ) + |EulerProduct.meisselMertensConstant| * (N : ℝ) :=
            add_le_add hC_bound le_rfl
        _ = A * (N : ℝ) := by simp only [A]; ring
    have hdiv_eq : (∑ n ∈ Icc 1 N, (ω n : ℝ)) / ((N : ℝ) * Real.log (Real.log (N : ℝ))) - 1 =
        (∑ n ∈ Icc 1 N, (ω n : ℝ) - (N : ℝ) * Real.log (Real.log (N : ℝ))) /
          ((N : ℝ) * Real.log (Real.log (N : ℝ))) := by
      rw [sub_div, div_self hden_pos.ne']
    rw [hdiv_eq, abs_div, abs_of_pos hden_pos]
    calc |∑ n ∈ Icc 1 N, (ω n : ℝ) - (N : ℝ) * Real.log (Real.log (N : ℝ))| /
            ((N : ℝ) * Real.log (Real.log (N : ℝ)))
        ≤ (A * (N : ℝ)) / ((N : ℝ) * Real.log (Real.log (N : ℝ))) :=
          div_le_div_of_nonneg_right hnum hden_pos.le
      _ = A / Real.log (Real.log (N : ℝ)) := by
          have : (N : ℝ) ≠ 0 := hN_pos.ne'; field_simp
  have hlim_zero : Tendsto (fun N : ℕ ↦
      (∑ n ∈ Icc 1 N, (ω n : ℝ)) / ((N : ℝ) * Real.log (Real.log N)) - 1) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
      (Eventually.of_forall fun _ ↦ norm_nonneg _) hbound ?_)
    exact tendsto_const_nhds.div_atTop
      (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
  simpa using hlim_zero.add_const (1 : ℝ)

/-- Exact asymptotic `Θ`-order for the summatory function of `ω`:
`∑ n ∈ Finset.Icc 1 N, ω n = Θ(N * log (log N))` as `N → ∞`. -/
theorem isTheta_sum_Icc_cardDistinctFactors :
    (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N, (ω n : ℝ)) =Θ[Filter.atTop]
      fun N ↦ (N : ℝ) * Real.log (Real.log N) := by
  refine isBigO_sum_Icc_cardDistinctFactors.antisymm ?_
  have hge : ∀ᶠ N : ℕ in atTop,
      (1 / 2 : ℝ) ≤ (∑ n ∈ Icc 1 N, (ω n : ℝ)) / ((N : ℝ) * Real.log (Real.log N)) :=
    tendsto_sum_Icc_cardDistinctFactors_div_mul_log_log.eventually
      (Ici_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
  refine Asymptotics.IsBigO.of_bound 2 ?_
  filter_upwards [eventually_ge_atTop 3, hge] with N hN hratio
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hll_pos : 0 < Real.log (Real.log (N : ℝ)) := log_log_pos_of_three_le hN
  have hden_pos : 0 < (N : ℝ) * Real.log (Real.log (N : ℝ)) := mul_pos hN_pos hll_pos
  have hS_nonneg : 0 ≤ ∑ n ∈ Icc 1 N, (ω n : ℝ) := sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  rw [Real.norm_of_nonneg hden_pos.le, Real.norm_of_nonneg hS_nonneg]
  have hle : (1 / 2 : ℝ) * ((N : ℝ) * Real.log (Real.log (N : ℝ))) ≤
      ∑ n ∈ Icc 1 N, (ω n : ℝ) := (le_div_iff₀ hden_pos).mp hratio
  linarith

end Asymptotics

end ArithmeticFunction
