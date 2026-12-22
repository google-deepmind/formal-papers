module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Topology.Order.Basic
public import PaperLib.NumberTheory.ExplicitPrimeBounds.Mertens

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Sum
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Data.Nat.Prime.Int
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.AbelSummation
import Mathlib.NumberTheory.Chebyshev
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.PrimeLogError

/-!
# Mertens' First Theorem, Asymptotic Constant, and Factorial Identities

This module develops Legendre's prime-power identity for `log (n!)`, the `O(√n log n)` asymptotic
for the first-power divisor sum `∑_{p ≤ n} ⌊n / p⌋ log p`, the convergence of Mertens' first sum
`∑_{p ≤ x} (log p) / p - log x` with arbitrary-power logarithmic error `O(1 / (log x)^A)` to the
Mertens first constant `E`, and the exact closed-form identification
`E = -γ - ∑_p (log p) / (p (p - 1))`.

## Main declarations

- `EulerProduct.sum_primesLE_div_mul_log_eq_log_factorial_sub`
- `EulerProduct.sum_primesLE_div_mul_log_asymptotic`
- `EulerProduct.mertensFirstConstant`, `EulerProduct.mertensFirstConstant_def`
- `EulerProduct.exists_abs_sum_primesLE_log_div_sub_log_sub_mertensFirstConstant_le`
- `EulerProduct.tendsto_sum_primesLE_log_div_sub_log`,
  `EulerProduct.tendsto_mertensFirstSum_sub_log`
- `EulerProduct.mertensFirstSum_sub_log_sub_mertensFirstConstant_isBigO`
- `EulerProduct.mertensFirstConstant_eq_neg_eulerMascheroni_sub_primePowerLogDefect`
- `EulerProduct.sum_primesLE_div_mul_log_sub_asymptotic`

## References

* Mehdi Hassani, Mohammadreza Esfandiari, *On the geometric mean of the values of positive
  multiplicative arithmetical functions*, arXiv:2210.04605 (2022) (source licensed under CC BY
  4.0).
-/

public section

open Asymptotics Filter Finset MeasureTheory
open scoped Topology

namespace EulerProduct

/-! ### Legendre's Formula and the Prime-Divisor Log Sum Asymptotic -/

section LegendreAsymptotic

private lemma primeFactors_factorial_eq_primesLE (n : ℕ) :
    n.factorial.primeFactors = Nat.primesLE n := by
  ext p
  rw [Nat.mem_primeFactors, Nat.mem_primesLE]
  exact ⟨fun ⟨hp, hdvd, _⟩ ↦ ⟨hp.dvd_factorial.mp hdvd, hp⟩,
    fun ⟨hle, hp⟩ ↦ ⟨hp, hp.dvd_factorial.mpr hle, Nat.factorial_ne_zero n⟩⟩

/-- **Legendre's prime-logarithm identity**: the sum `∑_{p ≤ n} ⌊n / p⌋ log p` equals `log (n!)`
minus the contribution of prime powers `p ^ i` with `2 ≤ i ≤ ⌊log_p n⌋`. -/
theorem sum_primesLE_div_mul_log_eq_log_factorial_sub (n : ℕ) :
    (∑ p ∈ Nat.primesLE n, ((n / p : ℕ) : ℝ) * Real.log (p : ℝ)) =
      Real.log (n.factorial : ℝ) -
        ∑ p ∈ Nat.primesLE n,
          (∑ i ∈ Finset.Ico 2 (Nat.log p n + 1), ((n / p ^ i : ℕ) : ℝ)) * Real.log (p : ℝ) := by
  have hfac_ne : n.factorial ≠ 0 := Nat.factorial_ne_zero n
  have hprod : (n.factorial : ℝ) =
      ∏ p ∈ Nat.primesLE n, ((p : ℝ) ^ (n.factorial.factorization p)) := by
    have hnat : n.factorial =
        ∏ p ∈ n.factorial.primeFactors, p ^ (n.factorial.factorization p) := by
      simpa [Finsupp.prod] using (Nat.prod_factorization_pow_eq_self hfac_ne).symm
    rw [primeFactors_factorial_eq_primesLE] at hnat
    exact_mod_cast hnat
  have hlog_fac : Real.log (n.factorial : ℝ) =
      ∑ p ∈ Nat.primesLE n, ((n.factorial.factorization p : ℕ) : ℝ) * Real.log (p : ℝ) := by
    rw [hprod, Real.log_prod]
    · refine sum_congr rfl fun p _ ↦ ?_
      rw [Real.log_pow]
    · intro p hp
      exact pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primesLE hp).ne_zero)
  have hsplit : Real.log (n.factorial : ℝ) =
      (∑ p ∈ Nat.primesLE n, ((n / p : ℕ) : ℝ) * Real.log (p : ℝ)) +
        ∑ p ∈ Nat.primesLE n,
          (∑ i ∈ Finset.Ico 2 (Nat.log p n + 1), ((n / p ^ i : ℕ) : ℝ)) * Real.log (p : ℝ) := by
    rw [hlog_fac, ← sum_add_distrib]
    refine sum_congr rfl fun p hp ↦ ?_
    have hp_prime : p.Prime := Nat.prime_of_mem_primesLE hp
    have hpn : p ≤ n := Nat.le_of_mem_primesLE hp
    have hlog_pos : 1 ≤ Nat.log p n := Nat.log_pos hp_prime.one_lt hpn
    rw [Nat.factorization_factorial hp_prime (Nat.lt_succ_self (Nat.log p n))]
    rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < Nat.log p n + 1), pow_one]
    push_cast
    ring
  linarith

private lemma sum_Ico_two_inv_pow_eq {y : ℝ} (hy : 1 < y) :
    ∀ k : ℕ, 1 ≤ k →
      (∑ i ∈ Finset.Ico 2 (k + 1), (1 : ℝ) / y ^ i) =
        1 / (y * (y - 1)) - 1 / (y ^ k * (y - 1)) := by
  have hy0 : y ≠ 0 := (zero_lt_one.trans hy).ne'
  have hy1 : y - 1 ≠ 0 := (sub_pos.mpr hy).ne'
  refine Nat.le_induction (by simp) fun k hk ih ↦ ?_
  rw [Finset.sum_Ico_succ_top (by omega : 2 ≤ k + 1), ih, pow_succ]
  field_simp
  ring

private lemma log_div_mul_sub_one_le_diff {m : ℕ} (hm : 2 ≤ m) :
    Real.log (m : ℝ) / ((m : ℝ) * ((m : ℝ) - 1)) ≤
      (Real.log (((m - 1 : ℕ) : ℝ)) + 2) / (((m - 1 : ℕ) : ℝ)) -
        (Real.log (m : ℝ) + 2) / (m : ℝ) := by
  have hm_real : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm0 : 0 < (m : ℝ) := by linarith
  have hm1 : 0 < (m : ℝ) - 1 := by linarith
  have hcast : (((m - 1 : ℕ) : ℝ)) = (m : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
  rw [hcast]
  have hlog_diff : Real.log (m : ℝ) - Real.log ((m : ℝ) - 1) ≤ 1 / ((m : ℝ) - 1) := by
    rw [← Real.log_div hm0.ne' hm1.ne']
    have h1 := Real.log_le_sub_one_of_pos (div_pos hm0 hm1)
    have h2 : (m : ℝ) / ((m : ℝ) - 1) - 1 = 1 / ((m : ℝ) - 1) := by field_simp; ring
    linarith
  have hmul_le : (m : ℝ) * (Real.log (m : ℝ) - Real.log ((m : ℝ) - 1)) ≤ 2 := by
    calc (m : ℝ) * (Real.log (m : ℝ) - Real.log ((m : ℝ) - 1))
        ≤ (m : ℝ) * (1 / ((m : ℝ) - 1)) := mul_le_mul_of_nonneg_left hlog_diff hm0.le
      _ = (m : ℝ) / ((m : ℝ) - 1) := mul_one_div _ _
      _ ≤ 2 := by rw [div_le_iff₀ hm1]; linarith
  have hnum : Real.log (m : ℝ) ≤
      (m : ℝ) * (Real.log ((m : ℝ) - 1) + 2) - ((m : ℝ) - 1) * (Real.log (m : ℝ) + 2) := by
    nlinarith
  have hden : 0 < (m : ℝ) * ((m : ℝ) - 1) := mul_pos hm0 hm1
  have hrhs : (Real.log ((m : ℝ) - 1) + 2) / ((m : ℝ) - 1) - (Real.log (m : ℝ) + 2) / (m : ℝ) =
      ((m : ℝ) * (Real.log ((m : ℝ) - 1) + 2) - ((m : ℝ) - 1) * (Real.log (m : ℝ) + 2)) /
        ((m : ℝ) * ((m : ℝ) - 1)) := by
    field_simp
  rw [hrhs]
  exact div_le_div_of_nonneg_right hnum hden.le

private lemma summable_primePowerLogDefect_nat :
    Summable (fun p : ℕ ↦
      if p.Prime then Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) else 0) := by
  let g : ℕ → ℝ := fun p ↦ if p.Prime then Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) else 0
  have hg_nonneg : ∀ p : ℕ, 0 ≤ g p := fun p ↦ by
    dsimp [g]
    split_ifs with hp
    · have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
      exact div_nonneg (Real.log_nonneg (by linarith)) (mul_nonneg (by linarith) (by linarith))
    · exact le_rfl
  refine summable_of_sum_range_le hg_nonneg (c := 2) fun N ↦ ?_
  let f : ℕ → ℝ := fun k ↦ (Real.log (k : ℝ) + 2) / (k : ℝ)
  have hstep : ∀ k ∈ Finset.Ico 2 N, g k ≤ f (k - 1) - f k := fun k hk ↦ by
    have hk2 : 2 ≤ k := (Finset.mem_Ico.mp hk).1
    have hle := log_div_mul_sub_one_le_diff hk2
    dsimp [g, f]
    split_ifs with hp
    · exact hle
    · have h0 : 0 ≤ Real.log (k : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) := by
        have hk_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
        exact div_nonneg (Real.log_nonneg (by linarith)) (mul_nonneg (by linarith) (by linarith))
      exact h0.trans hle
  rcases le_or_gt N 2 with hN | hN
  · have hzero : ∀ k ∈ Finset.range N, g k = 0 := fun k hk ↦ by
      have hk_lt : k < 2 := lt_of_lt_of_le (Finset.mem_range.mp hk) hN
      have hnp : ¬ k.Prime := by intro hp; have := hp.two_le; omega
      simp [g, hnp]
    rw [Finset.sum_eq_zero hzero]
    norm_num
  · have hsplit : Finset.range N = Finset.range 2 ∪ Finset.Ico 2 N := by
      ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range 2) (Finset.Ico 2 N) := by
      rw [Finset.disjoint_left]; intro k hk1 hk2
      rw [Finset.mem_range] at hk1; rw [Finset.mem_Ico] at hk2; omega
    have hzero2 : ∑ k ∈ Finset.range 2, g k = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hk_lt : k < 2 := Finset.mem_range.mp hk
      have hnp : ¬ k.Prime := by intro hp; have := hp.two_le; omega
      simp [g, hnp]
    rw [hsplit, Finset.sum_union hdisj, hzero2, zero_add]
    calc ∑ k ∈ Finset.Ico 2 N, g k
        ≤ ∑ k ∈ Finset.Ico 2 N, (f (k - 1) - f k) := Finset.sum_le_sum hstep
      _ = ∑ j ∈ Finset.range (N - 2), (f (j + 1) - f (j + 2)) := by
          refine Finset.sum_bij (fun k _ ↦ k - 2) (fun k hk ↦ ?_) (fun k₁ hk₁ k₂ hk₂ h ↦ ?_)
            (fun j hj ↦ ⟨j + 2, ?_, by omega⟩) (fun k hk ↦ ?_)
          · rw [Finset.mem_Ico] at hk; rw [Finset.mem_range]; omega
          · rw [Finset.mem_Ico] at hk₁ hk₂; omega
          · rw [Finset.mem_range] at hj; rw [Finset.mem_Ico]; omega
          · rw [Finset.mem_Ico] at hk
            have h1 : k - 1 = k - 2 + 1 := by omega
            have h2 : k = k - 2 + 2 := by omega
            rw [h1, ← h2]
      _ = f 1 - f (N - 1) := by
          have htele := Finset.sum_range_sub' (fun j ↦ f (j + 1)) (N - 2)
          have hN1 : N - 2 + 1 = N - 1 := by omega
          simpa [hN1] using htele
      _ ≤ 2 := by
          have hf1 : f 1 = 2 := by simp [f]
          have hfN : 0 ≤ f (N - 1) := by
            dsimp [f]
            have hN1_ge : (1 : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ N - 1)
            exact div_nonneg (by linarith [Real.log_nonneg hN1_ge]) (by linarith)
          linarith

private lemma tsum_primePowerLogDefect_tail_le {M : ℕ} (hM : 1 ≤ M) :
    (∑' k : ℕ, if (k + (M + 1)).Prime then
      Real.log ((k + (M + 1) : ℕ) : ℝ) /
        (((k + (M + 1) : ℕ) : ℝ) * (((k + (M + 1) : ℕ) : ℝ) - 1)) else 0) ≤
      (Real.log (M : ℝ) + 2) / (M : ℝ) := by
  let g : ℕ → ℝ := fun p ↦ if p.Prime then Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) else 0
  let f : ℕ → ℝ := fun k ↦ (Real.log ((k + M : ℕ) : ℝ) + 2) / ((k + M : ℕ) : ℝ)
  have hg_shift : Summable (fun k : ℕ ↦ g (k + (M + 1))) :=
    (summable_nat_add_iff (M + 1)).mpr summable_primePowerLogDefect_nat
  refine le_of_tendsto hg_shift.hasSum.tendsto_sum_nat (Eventually.of_forall fun N ↦ ?_)
  have hterm : ∀ k ∈ Finset.range N, g (k + (M + 1)) ≤ f k - f (k + 1) := fun k _ ↦ by
    have hk2 : 2 ≤ k + (M + 1) := by omega
    have hle := log_div_mul_sub_one_le_diff hk2
    have hsub : k + (M + 1) - 1 = k + M := by omega
    have hadd : k + (M + 1) = k + 1 + M := by omega
    rw [hsub] at hle
    change (if (k + (M + 1)).Prime then _ else 0) ≤ f k - f (k + 1)
    have hrhs : f k - f (k + 1) =
        (Real.log ((k + M : ℕ) : ℝ) + 2) / ((k + M : ℕ) : ℝ) -
          (Real.log ((k + (M + 1) : ℕ) : ℝ) + 2) / ((k + (M + 1) : ℕ) : ℝ) := by
      simp [f, hadd]
    rw [hrhs]
    split_ifs with hp
    · exact hle
    · have h0 : 0 ≤ Real.log ((k + (M + 1) : ℕ) : ℝ) /
          (((k + (M + 1) : ℕ) : ℝ) * (((k + (M + 1) : ℕ) : ℝ) - 1)) := by
        have hk_real : (2 : ℝ) ≤ ((k + (M + 1) : ℕ) : ℝ) := by exact_mod_cast hk2
        exact div_nonneg (Real.log_nonneg (by linarith)) (mul_nonneg (by linarith) (by linarith))
      exact h0.trans hle
  calc ∑ k ∈ Finset.range N, g (k + (M + 1))
      ≤ ∑ k ∈ Finset.range N, (f k - f (k + 1)) := Finset.sum_le_sum hterm
    _ = f 0 - f N := Finset.sum_range_sub' f N
    _ ≤ f 0 := by
        have hfN : 0 ≤ f N := by
          dsimp [f]
          have hNM : (1 : ℝ) ≤ ((N + M : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ N + M)
          exact div_nonneg (by linarith [Real.log_nonneg hNM]) (by linarith)
        linarith
    _ = (Real.log (M : ℝ) + 2) / (M : ℝ) := by simp [f]

private lemma abs_primePowerSum_sub_defect_mul_le {n : ℕ} (hn : 4 ≤ n) :
    |(∑ p ∈ Nat.primesLE n,
        (∑ i ∈ Finset.Ico 2 (Nat.log p n + 1), ((n / p ^ i : ℕ) : ℝ)) * Real.log (p : ℝ)) -
        ArithmeticFunction.primePowerLogDefect * (n : ℝ)| ≤
      11 * Real.sqrt (n : ℝ) * Real.log (n : ℝ) := by
  let M : ℕ := Nat.sqrt n
  have hM2 : 2 ≤ M := by
    rw [Nat.le_sqrt]
    omega
  have hM1 : 1 ≤ M := by omega
  have hM_le_n : M ≤ n := Nat.sqrt_le_self n
  have hM_sq_le : M * M ≤ n := Nat.sqrt_le n
  have hn_lt_M1 : n < (M + 1) * (M + 1) := Nat.lt_succ_sqrt n
  have hn_real : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hM_real : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM2
  have hlogn_ge : 1 ≤ Real.log (n : ℝ) := by
    have h4 : Real.exp 1 ≤ (4 : ℝ) := by
      linarith [Real.exp_one_lt_d9]
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (n : ℝ) := Real.log_le_log (Real.exp_pos 1) (h4.trans hn_real)
  have hM_le_sqrt : (M : ℝ) ≤ Real.sqrt (n : ℝ) := by
    rw [Real.le_sqrt (by positivity) (by positivity), sq]
    exact_mod_cast hM_sq_le
  have hsqrt_le_2M : Real.sqrt (n : ℝ) ≤ 2 * (M : ℝ) := by
    rw [Real.sqrt_le_left (by positivity)]
    have h1 : (n : ℝ) < ((M + 1 : ℕ) : ℝ) * ((M + 1 : ℕ) : ℝ) := by exact_mod_cast hn_lt_M1
    push_cast at h1
    nlinarith
  have hS2_eq :
      (∑ p ∈ Nat.primesLE n,
        (∑ i ∈ Finset.Ico 2 (Nat.log p n + 1), ((n / p ^ i : ℕ) : ℝ)) * Real.log (p : ℝ)) =
      ∑ p ∈ Nat.primesLE M,
        (∑ i ∈ Finset.Ico 2 (Nat.log p n + 1), ((n / p ^ i : ℕ) : ℝ)) * Real.log (p : ℝ) := by
    refine (Finset.sum_subset (Nat.primesLE_mono hM_le_n) fun p hp hnot ↦ ?_).symm
    have hp_prime : p.Prime := Nat.prime_of_mem_primesLE hp
    have hMp : M < p := by
      by_contra hle
      exact hnot (Nat.mem_primesLE.mpr ⟨by omega, hp_prime⟩)
    have hn_lt_p2 : n < p ^ 2 := by
      have : M + 1 ≤ p := hMp
      have hsq : (M + 1) * (M + 1) ≤ p * p := Nat.mul_le_mul this this
      rw [sq]; omega
    have hlog_lt : Nat.log p n < 2 := Nat.log_lt_of_lt_pow (by omega) hn_lt_p2
    have hIco : Finset.Ico 2 (Nat.log p n + 1) = ∅ := Finset.Ico_eq_empty (by omega)
    simp [hIco]
  let g : ℕ → ℝ := fun p ↦ if p.Prime then Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) else 0
  have hP2_split : ArithmeticFunction.primePowerLogDefect =
      (∑ p ∈ Nat.primesLE M, Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) +
        ∑' k : ℕ, g (k + (M + 1)) := by
    rw [ArithmeticFunction.primePowerLogDefect_eq_tsum_nat]
    have h := summable_primePowerLogDefect_nat.sum_add_tsum_nat_add (M + 1)
    rw [← h]
    congr 1
    rw [Nat.primesLE_eq_filter_range, Finset.sum_filter]
  have hhead_nonneg : ∀ p ∈ Nat.primesLE M,
      0 ≤ (n : ℝ) * (Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) -
        (∑ i ∈ Finset.Ico 2 (Nat.log p n + 1), ((n / p ^ i : ℕ) : ℝ)) * Real.log (p : ℝ) := by
    intro p hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primesLE hp
    have hp1 : 1 < (p : ℝ) := by exact_mod_cast hp_prime.one_lt
    have hpn : p ≤ n := (Nat.le_of_mem_primesLE hp).trans hM_le_n
    have hlog_pos : 1 ≤ Nat.log p n := Nat.log_pos hp_prime.one_lt hpn
    have hlogp : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg hp1.le
    have hle1 : (∑ i ∈ Finset.Ico 2 (Nat.log p n + 1), ((n / p ^ i : ℕ) : ℝ)) ≤
        (n : ℝ) * ∑ i ∈ Finset.Ico 2 (Nat.log p n + 1), (1 : ℝ) / (p : ℝ) ^ i := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hpi : 0 < ((p ^ i : ℕ) : ℝ) := by exact_mod_cast pow_pos hp_prime.pos i
      have hdiv : ((n / p ^ i : ℕ) : ℝ) ≤ (n : ℝ) / ((p ^ i : ℕ) : ℝ) :=
        (le_div_iff₀ hpi).mpr (by exact_mod_cast Nat.div_mul_le_self n (p ^ i))
      rw [Nat.cast_pow] at hdiv
      rw [mul_one_div]
      exact hdiv
    have hgeom := sum_Ico_two_inv_pow_eq hp1 (Nat.log p n) hlog_pos
    have hle2 : ∑ i ∈ Finset.Ico 2 (Nat.log p n + 1), (1 : ℝ) / (p : ℝ) ^ i ≤
        1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
      rw [hgeom]
      have hpos : 0 ≤ 1 / ((p : ℝ) ^ Nat.log p n * ((p : ℝ) - 1)) := by
        exact div_nonneg zero_le_one (mul_nonneg (by positivity) (sub_nonneg.mpr hp1.le))
      linarith
    have hmul : (∑ i ∈ Finset.Ico 2 (Nat.log p n + 1), ((n / p ^ i : ℕ) : ℝ)) * Real.log (p : ℝ) ≤
        (n : ℝ) * (Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) := by
      calc (∑ i ∈ Finset.Ico 2 (Nat.log p n + 1), ((n / p ^ i : ℕ) : ℝ)) * Real.log (p : ℝ)
          ≤ ((n : ℝ) * ∑ i ∈ Finset.Ico 2 (Nat.log p n + 1), (1 : ℝ) / (p : ℝ) ^ i) *
              Real.log (p : ℝ) := mul_le_mul_of_nonneg_right hle1 hlogp
        _ ≤ ((n : ℝ) * (1 / ((p : ℝ) * ((p : ℝ) - 1)))) * Real.log (p : ℝ) := by
            gcongr
        _ = (n : ℝ) * (Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) := by ring
    linarith
  have hhead_le : ∀ p ∈ Nat.primesLE M,
      (n : ℝ) * (Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) -
        (∑ i ∈ Finset.Ico 2 (Nat.log p n + 1), ((n / p ^ i : ℕ) : ℝ)) * Real.log (p : ℝ) ≤
        3 * Real.log (n : ℝ) := by
    intro p hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primesLE hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.two_le
    have hp1 : 1 < (p : ℝ) := by linarith
    have hpn : p ≤ n := (Nat.le_of_mem_primesLE hp).trans hM_le_n
    have hlog_pos : 1 ≤ Nat.log p n := Nat.log_pos hp_prime.one_lt hpn
    have hlogp_nonneg : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg hp1.le
    have hlogp_le : Real.log (p : ℝ) ≤ Real.log (n : ℝ) :=
      Real.log_le_log (by linarith) (by exact_mod_cast hpn)
    have hgeom := sum_Ico_two_inv_pow_eq hp1 (Nat.log p n) hlog_pos
    have hfloor_err : (n : ℝ) * (∑ i ∈ Finset.Ico 2 (Nat.log p n + 1), (1 : ℝ) / (p : ℝ) ^ i) -
        ∑ i ∈ Finset.Ico 2 (Nat.log p n + 1), ((n / p ^ i : ℕ) : ℝ) ≤ (Nat.log p n : ℝ) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      calc ∑ i ∈ Finset.Ico 2 (Nat.log p n + 1),
            ((n : ℝ) * ((1 : ℝ) / (p : ℝ) ^ i) - ((n / p ^ i : ℕ) : ℝ))
          ≤ ∑ _i ∈ Finset.Ico 2 (Nat.log p n + 1), (1 : ℝ) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have hpi_nat : 0 < p ^ i := pow_pos hp_prime.pos i
            have hpi : 0 < ((p ^ i : ℕ) : ℝ) := by exact_mod_cast hpi_nat
            have hlt : (n : ℝ) ≤ ((p ^ i : ℕ) : ℝ) * (((n / p ^ i : ℕ) : ℝ) + 1) := by
              exact_mod_cast (Nat.lt_mul_div_succ n hpi_nat).le
            have hdiv : (n : ℝ) / ((p ^ i : ℕ) : ℝ) ≤ ((n / p ^ i : ℕ) : ℝ) + 1 :=
              (div_le_iff₀ hpi).mpr (by linarith)
            rw [mul_one_div]
            rw [Nat.cast_pow] at hdiv
            linarith
        _ = ((Finset.Ico 2 (Nat.log p n + 1)).card : ℝ) := by simp
        _ ≤ (Nat.log p n : ℝ) := by
            rw [Nat.card_Ico]
            exact_mod_cast (by omega : Nat.log p n + 1 - 2 ≤ Nat.log p n)
    have hpow_le : (Nat.log p n : ℝ) * Real.log (p : ℝ) ≤ Real.log (n : ℝ) := by
      have hnat : p ^ Nat.log p n ≤ n := Nat.pow_log_le_self p (by omega)
      have hreal : ((p : ℝ) ^ Nat.log p n) ≤ (n : ℝ) := by exact_mod_cast hnat
      calc (Nat.log p n : ℝ) * Real.log (p : ℝ)
          = Real.log ((p : ℝ) ^ Nat.log p n) := (Real.log_pow _ _).symm
        _ ≤ Real.log (n : ℝ) := Real.log_le_log (by positivity) hreal
    have htail_p : (n : ℝ) / ((p : ℝ) ^ Nat.log p n * ((p : ℝ) - 1)) ≤ 2 := by
      have hlt : (n : ℝ) < (p : ℝ) ^ (Nat.log p n + 1) := by
        exact_mod_cast Nat.lt_pow_succ_log_self hp_prime.one_lt n
      rw [pow_succ] at hlt
      have hden : 0 < (p : ℝ) ^ Nat.log p n * ((p : ℝ) - 1) := by
        exact mul_pos (by positivity) (by linarith)
      rw [div_le_iff₀ hden]
      have hpow_pos : (0 : ℝ) < (p : ℝ) ^ Nat.log p n := by positivity
      nlinarith
    have hdiff_eq : (n : ℝ) * (Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) -
        (∑ i ∈ Finset.Ico 2 (Nat.log p n + 1), ((n / p ^ i : ℕ) : ℝ)) * Real.log (p : ℝ) =
        ((n : ℝ) / ((p : ℝ) ^ Nat.log p n * ((p : ℝ) - 1)) +
          ((n : ℝ) * (∑ i ∈ Finset.Ico 2 (Nat.log p n + 1), (1 : ℝ) / (p : ℝ) ^ i) -
            ∑ i ∈ Finset.Ico 2 (Nat.log p n + 1), ((n / p ^ i : ℕ) : ℝ))) *
          Real.log (p : ℝ) := by
      rw [hgeom]; ring
    rw [hdiff_eq]
    calc ((n : ℝ) / ((p : ℝ) ^ Nat.log p n * ((p : ℝ) - 1)) +
            ((n : ℝ) * (∑ i ∈ Finset.Ico 2 (Nat.log p n + 1), (1 : ℝ) / (p : ℝ) ^ i) -
              ∑ i ∈ Finset.Ico 2 (Nat.log p n + 1), ((n / p ^ i : ℕ) : ℝ))) * Real.log (p : ℝ)
        ≤ (2 + (Nat.log p n : ℝ)) * Real.log (p : ℝ) :=
          mul_le_mul_of_nonneg_right (add_le_add htail_p hfloor_err) hlogp_nonneg
      _ = 2 * Real.log (p : ℝ) + (Nat.log p n : ℝ) * Real.log (p : ℝ) := by ring
      _ ≤ 2 * Real.log (n : ℝ) + Real.log (n : ℝ) := add_le_add (by linarith) hpow_le
      _ = 3 * Real.log (n : ℝ) := by ring
  have hhead_sum_nonneg : 0 ≤ (n : ℝ) *
      (∑ p ∈ Nat.primesLE M, Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) -
      ∑ p ∈ Nat.primesLE M,
        (∑ i ∈ Finset.Ico 2 (Nat.log p n + 1), ((n / p ^ i : ℕ) : ℝ)) * Real.log (p : ℝ) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_nonneg hhead_nonneg
  have hhead_sum_le : (n : ℝ) *
      (∑ p ∈ Nat.primesLE M, Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) -
      ∑ p ∈ Nat.primesLE M,
        (∑ i ∈ Finset.Ico 2 (Nat.log p n + 1), ((n / p ^ i : ℕ) : ℝ)) * Real.log (p : ℝ) ≤
      3 * Real.sqrt (n : ℝ) * Real.log (n : ℝ) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    have hcard : ((Nat.primesLE M).card : ℝ) ≤ (M : ℝ) := by
      have hsub : Nat.primesLE M ⊆ Finset.Icc 1 M := by
        intro p hp
        rw [Finset.mem_Icc]
        exact ⟨(Nat.prime_of_mem_primesLE hp).one_le, Nat.le_of_mem_primesLE hp⟩
      calc ((Nat.primesLE M).card : ℝ) ≤ ((Finset.Icc 1 M).card : ℝ) :=
            by exact_mod_cast Finset.card_le_card hsub
        _ = (M : ℝ) := by rw [Nat.card_Icc]; simp
    calc ∑ p ∈ Nat.primesLE M,
          ((n : ℝ) * (Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) -
            (∑ i ∈ Finset.Ico 2 (Nat.log p n + 1), ((n / p ^ i : ℕ) : ℝ)) * Real.log (p : ℝ))
        ≤ ∑ _p ∈ Nat.primesLE M, (3 * Real.log (n : ℝ)) := Finset.sum_le_sum hhead_le
      _ = ((Nat.primesLE M).card : ℝ) * (3 * Real.log (n : ℝ)) := by simp
      _ ≤ Real.sqrt (n : ℝ) * (3 * Real.log (n : ℝ)) :=
          mul_le_mul_of_nonneg_right (hcard.trans hM_le_sqrt) (by positivity)
      _ = 3 * Real.sqrt (n : ℝ) * Real.log (n : ℝ) := by ring
  have htail_nonneg : 0 ≤ ∑' k : ℕ, g (k + (M + 1)) := by
    refine tsum_nonneg fun k ↦ ?_
    dsimp [g]
    split_ifs with hp
    · have hp2 : (2 : ℝ) ≤ ((k + (M + 1) : ℕ) : ℝ) := by exact_mod_cast hp.two_le
      exact div_nonneg (Real.log_nonneg (by linarith)) (mul_nonneg (by linarith) (by linarith))
    · exact le_rfl
  have htail_le : (n : ℝ) * (∑' k : ℕ, g (k + (M + 1))) ≤
      6 * Real.sqrt (n : ℝ) * Real.log (n : ℝ) := by
    have h1 := tsum_primePowerLogDefect_tail_le hM1
    have hlogM_le : Real.log (M : ℝ) ≤ Real.log (n : ℝ) :=
      Real.log_le_log (by linarith) (by exact_mod_cast hM_le_n)
    have hdiv_le : (n : ℝ) / (M : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
      rw [div_le_iff₀ (by linarith)]
      have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
        Real.mul_self_sqrt (by positivity)
      nlinarith [hsqrt_le_2M, Real.sqrt_nonneg (n : ℝ)]
    calc (n : ℝ) * (∑' k : ℕ, g (k + (M + 1)))
        ≤ (n : ℝ) * ((Real.log (M : ℝ) + 2) / (M : ℝ)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = ((n : ℝ) / (M : ℝ)) * (Real.log (M : ℝ) + 2) := by ring
      _ ≤ (2 * Real.sqrt (n : ℝ)) * (3 * Real.log (n : ℝ)) :=
          mul_le_mul hdiv_le (by linarith)
            (by linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ M)]) (by positivity)
      _ = 6 * Real.sqrt (n : ℝ) * Real.log (n : ℝ) := by ring
  rw [hS2_eq, hP2_split]
  have hrew : (∑ p ∈ Nat.primesLE M,
      (∑ i ∈ Finset.Ico 2 (Nat.log p n + 1), ((n / p ^ i : ℕ) : ℝ)) * Real.log (p : ℝ)) -
      ((∑ p ∈ Nat.primesLE M, Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) +
        ∑' k : ℕ, g (k + (M + 1))) * (n : ℝ) =
      -((n : ℝ) * (∑ p ∈ Nat.primesLE M, Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) -
          ∑ p ∈ Nat.primesLE M,
            (∑ i ∈ Finset.Ico 2 (Nat.log p n + 1), ((n / p ^ i : ℕ) : ℝ)) * Real.log (p : ℝ)) -
        (n : ℝ) * (∑' k : ℕ, g (k + (M + 1))) := by ring
  rw [hrew, abs_le]
  constructor <;> nlinarith [hhead_sum_nonneg, hhead_sum_le, htail_nonneg, htail_le,
    Real.sqrt_nonneg (n : ℝ)]

/-- **Asymptotic for `∑_{p ≤ n} ⌊n / p⌋ log p`**: the prime-divisor logarithmic sum satisfies
`∑_{p ≤ n} ⌊n / p⌋ log p = n log n - (1 + P₂) n + O(√n log n)`, where `P₂` is the prime-power
logarithmic defect `ArithmeticFunction.primePowerLogDefect`. -/
theorem sum_primesLE_div_mul_log_asymptotic :
    (fun n : ℕ ↦ (∑ p ∈ Nat.primesLE n, ((n / p : ℕ) : ℝ) * Real.log (p : ℝ)) -
      ((n : ℝ) * Real.log (n : ℝ) - (1 + ArithmeticFunction.primePowerLogDefect) * (n : ℝ)))
      =O[atTop] (fun n : ℕ ↦ Real.sqrt (n : ℝ) * Real.log (n : ℝ)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨13, Filter.eventually_atTop.mpr ⟨4, fun n hn ↦ ?_⟩⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  have hn_real : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h1 : (1 : ℝ) ≤ (n : ℝ) := by linarith
  have hlogn_ge : 1 ≤ Real.log (n : ℝ) := by
    have h4 : Real.exp 1 ≤ (4 : ℝ) := by linarith [Real.exp_one_lt_d9]
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (n : ℝ) := Real.log_le_log (Real.exp_pos 1) (h4.trans hn_real)
  have hsqrt_ge : 2 ≤ Real.sqrt (n : ℝ) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]; linarith
  have hfac_up : Real.log (n.factorial : ℝ) ≤
      (n : ℝ) * Real.log (n : ℝ) - (n : ℝ) + Real.log (n : ℝ) + 1 := by
    have h := Real.sum_log_le h1
    rw [Nat.floor_natCast, Real.sum_log_eq_log_factorial] at h
    exact h
  have hfac_lo : (n : ℝ) * Real.log (n : ℝ) - (n : ℝ) - Real.log (n : ℝ) + 1 ≤
      Real.log (n.factorial : ℝ) := by
    have h := Real.le_sum_log h1
    rw [Nat.floor_natCast, Real.sum_log_eq_log_factorial] at h
    exact h
  have hfac_err : |Real.log (n.factorial : ℝ) - ((n : ℝ) * Real.log (n : ℝ) - (n : ℝ))| ≤
      2 * Real.sqrt (n : ℝ) * Real.log (n : ℝ) := by
    rw [abs_le]
    constructor <;> nlinarith
  have hS2_err := abs_primePowerSum_sub_defect_mul_le hn
  rw [sum_primesLE_div_mul_log_eq_log_factorial_sub n]
  have hrew : Real.log (n.factorial : ℝ) -
      (∑ p ∈ Nat.primesLE n,
        (∑ i ∈ Finset.Ico 2 (Nat.log p n + 1), ((n / p ^ i : ℕ) : ℝ)) * Real.log (p : ℝ)) -
      ((n : ℝ) * Real.log (n : ℝ) - (1 + ArithmeticFunction.primePowerLogDefect) * (n : ℝ)) =
      (Real.log (n.factorial : ℝ) - ((n : ℝ) * Real.log (n : ℝ) - (n : ℝ))) -
        ((∑ p ∈ Nat.primesLE n,
          (∑ i ∈ Finset.Ico 2 (Nat.log p n + 1), ((n / p ^ i : ℕ) : ℝ)) * Real.log (p : ℝ)) -
          ArithmeticFunction.primePowerLogDefect * (n : ℝ)) := by ring
  rw [hrew, abs_of_nonneg (by positivity : 0 ≤ Real.sqrt (n : ℝ) * Real.log (n : ℝ))]
  calc |(Real.log (n.factorial : ℝ) - ((n : ℝ) * Real.log (n : ℝ) - (n : ℝ))) -
          ((∑ p ∈ Nat.primesLE n,
            (∑ i ∈ Finset.Ico 2 (Nat.log p n + 1), ((n / p ^ i : ℕ) : ℝ)) * Real.log (p : ℝ)) -
            ArithmeticFunction.primePowerLogDefect * (n : ℝ))|
      ≤ |Real.log (n.factorial : ℝ) - ((n : ℝ) * Real.log (n : ℝ) - (n : ℝ))| +
          |(∑ p ∈ Nat.primesLE n,
            (∑ i ∈ Finset.Ico 2 (Nat.log p n + 1), ((n / p ^ i : ℕ) : ℝ)) * Real.log (p : ℝ)) -
            ArithmeticFunction.primePowerLogDefect * (n : ℝ)| := abs_sub _ _
    _ ≤ 2 * Real.sqrt (n : ℝ) * Real.log (n : ℝ) + 11 * Real.sqrt (n : ℝ) * Real.log (n : ℝ) :=
        add_le_add hfac_err hS2_err
    _ = 13 * (Real.sqrt (n : ℝ) * Real.log (n : ℝ)) := by ring

end LegendreAsymptotic

/-! ### Mertens' First Constant and Arbitrary-Power Logarithmic Convergence -/

section MertensFirstConvergence

/-- The **Mertens first constant**, defined as the asymptotic limit
`lim_{x → ∞} (∑_{p ≤ ⌊x⌋₊} (log p) / p - log x)`. -/
noncomputable def mertensFirstConstant : ℝ :=
  limUnder atTop (fun x : ℝ ↦
    (∑ p ∈ Nat.primesLE ⌊x⌋₊, Real.log (p : ℝ) / (p : ℝ)) - Real.log x)

/-- Unfolding identity for `EulerProduct.mertensFirstConstant`. -/
lemma mertensFirstConstant_def :
    mertensFirstConstant =
      limUnder atTop (fun x : ℝ ↦
        (∑ p ∈ Nat.primesLE ⌊x⌋₊, Real.log (p : ℝ) / (p : ℝ)) - Real.log x) := by
  rw [mertensFirstConstant]

private lemma hasDerivAt_neg_inv_mul_log_pow {A : ℕ} (hA : 1 ≤ A) {t : ℝ} (ht : 1 < t) :
    HasDerivAt (fun u : ℝ ↦ -1 / ((A : ℝ) * (Real.log u) ^ A))
      (1 / (t * (Real.log t) ^ (A + 1))) t := by
  have ht0 : 0 < t := zero_lt_one.trans ht
  have hlog : 0 < Real.log t := Real.log_pos ht
  have hA0 : (0 : ℝ) < (A : ℝ) := by exact_mod_cast hA
  have h1 : HasDerivAt (fun u : ℝ ↦ (Real.log u) ^ A)
      ((A : ℝ) * (Real.log t) ^ (A - 1) * t⁻¹) t :=
    (Real.hasDerivAt_log ht0.ne').pow A
  have h2 : HasDerivAt (fun u : ℝ ↦ (A : ℝ) * (Real.log u) ^ A)
      ((A : ℝ) * ((A : ℝ) * (Real.log t) ^ (A - 1) * t⁻¹)) t := h1.const_mul (A : ℝ)
  have hden_ne : (A : ℝ) * (Real.log t) ^ A ≠ 0 := by positivity
  have h3 : HasDerivAt (fun u : ℝ ↦ -1 / ((A : ℝ) * (Real.log u) ^ A))
      (-(-((A : ℝ) * ((A : ℝ) * (Real.log t) ^ (A - 1) * t⁻¹)) /
        ((A : ℝ) * (Real.log t) ^ A) ^ 2)) t := by
    refine ((h2.inv hden_ne).neg).congr_of_eventuallyEq (Eventually.of_forall fun u ↦ ?_)
    simp [neg_div, one_div]
  refine h3.congr_deriv ?_
  have hpow : (Real.log t) ^ (A + 1) = (Real.log t) ^ (A - 1) * (Real.log t) ^ 2 := by
    rw [← pow_add]; congr 1; omega
  have hpow2 : (Real.log t) ^ A = (Real.log t) ^ (A - 1) * Real.log t := by
    rw [← pow_succ]; congr 1; omega
  have hA_ne : (A : ℝ) ≠ 0 := hA0.ne'
  have ht_ne : t ≠ 0 := ht0.ne'
  have hlog_ne : Real.log t ≠ 0 := hlog.ne'
  have hpow_ne : (Real.log t) ^ (A - 1) ≠ 0 := pow_ne_zero _ hlog_ne
  rw [hpow, hpow2]
  field_simp

private lemma tendsto_neg_inv_mul_log_pow {A : ℕ} (hA : 1 ≤ A) :
    Tendsto (fun u : ℝ ↦ -1 / ((A : ℝ) * (Real.log u) ^ A)) atTop (𝓝 0) := by
  have hA0 : (0 : ℝ) < (A : ℝ) := by exact_mod_cast hA
  have hpow : Tendsto (fun u : ℝ ↦ (Real.log u) ^ A) atTop atTop :=
    (tendsto_pow_atTop (by omega : A ≠ 0)).comp Real.tendsto_log_atTop
  have hmul : Tendsto (fun u : ℝ ↦ (A : ℝ) * (Real.log u) ^ A) atTop atTop :=
    Tendsto.const_mul_atTop hA0 hpow
  exact (tendsto_const_nhds (x := (-1 : ℝ))).div_atTop hmul

private lemma integrableOn_inv_mul_log_pow {A : ℕ} (hA : 1 ≤ A) {x : ℝ} (hx : 2 ≤ x) :
    IntegrableOn (fun t : ℝ ↦ 1 / (t * (Real.log t) ^ (A + 1))) (Set.Ioi x) := by
  refine MeasureTheory.integrableOn_Ioi_deriv_of_nonneg
    (g := fun u : ℝ ↦ -1 / ((A : ℝ) * (Real.log u) ^ A))
    (g' := fun t : ℝ ↦ 1 / (t * (Real.log t) ^ (A + 1))) (a := x) (l := 0) ?_ ?_ ?_
    (tendsto_neg_inv_mul_log_pow hA)
  · exact (hasDerivAt_neg_inv_mul_log_pow hA (by linarith)).continuousAt.continuousWithinAt
  · intro t ht
    exact hasDerivAt_neg_inv_mul_log_pow hA (by linarith [Set.mem_Ioi.mp ht])
  · intro t ht
    have ht1 : 1 < t := by linarith [Set.mem_Ioi.mp ht]
    have hlog : 0 < Real.log t := Real.log_pos ht1
    positivity

private lemma integral_Ioi_inv_mul_log_pow {A : ℕ} (hA : 1 ≤ A) {x : ℝ} (hx : 2 ≤ x) :
    (∫ t in Set.Ioi x, 1 / (t * (Real.log t) ^ (A + 1))) =
      1 / ((A : ℝ) * (Real.log x) ^ A) := by
  have h := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto'
    (f := fun u : ℝ ↦ -1 / ((A : ℝ) * (Real.log u) ^ A))
    (f' := fun t : ℝ ↦ 1 / (t * (Real.log t) ^ (A + 1))) (a := x) (m := 0)
    (fun t ht ↦ hasDerivAt_neg_inv_mul_log_pow hA (by linarith [Set.mem_Ici.mp ht]))
    (integrableOn_inv_mul_log_pow hA hx) (tendsto_neg_inv_mul_log_pow hA)
  rw [h]; ring

private lemma sum_primesLE_log_div_eq_theta_add_integral (x : ℝ) :
    (∑ p ∈ Nat.primesLE ⌊x⌋₊, Real.log (p : ℝ) / (p : ℝ)) =
      Chebyshev.theta x / x + ∫ t in Set.Ioc (2 : ℝ) x, Chebyshev.theta t / t ^ 2 := by
  let c : ℕ → ℝ := fun k ↦ if k.Prime then Real.log (k : ℝ) else 0
  have hc0 : c 0 = 0 := by simp [c, Nat.not_prime_zero]
  have hc1 : c 1 = 0 := by simp [c, Nat.not_prime_one]
  have htheta_eq : ∀ t : ℝ, (∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k) = Chebyshev.theta t := fun t ↦ by
    rw [Chebyshev.theta_eq_theta_coe_floor, Chebyshev.theta_eq_sum_primesLE_log,
      Nat.primesLE_eq_filter_Icc_zero, Finset.sum_filter]
  have hdiff : ∀ t ∈ Set.Icc (2 : ℝ) x, DifferentiableAt ℝ (fun u : ℝ ↦ u⁻¹) t := fun t ht ↦
    differentiableAt_inv (by linarith [ht.1])
  have hderiv : ∀ t ∈ Set.Icc (2 : ℝ) x, deriv (fun u : ℝ ↦ u⁻¹) t = -(t ^ 2)⁻¹ := fun t ht ↦
    (hasDerivAt_inv (by linarith [ht.1])).deriv
  have hint : IntegrableOn (deriv (fun u : ℝ ↦ u⁻¹)) (Set.Icc (2 : ℝ) x) := by
    refine (ContinuousOn.integrableOn_Icc (f := fun t : ℝ ↦ -(t ^ 2)⁻¹) ?_).congr_fun
      (fun t ht ↦ (hderiv t ht).symm) measurableSet_Icc
    exact ((continuousOn_pow 2).inv₀ (fun t ht ↦ by
      have : (2 : ℝ) ≤ t := ht.1; positivity)).neg
  have habel := sum_mul_eq_sub_integral_mul₁ (f := fun u : ℝ ↦ u⁻¹) (c := c) hc0 hc1 x hdiff hint
  have hlhs : (∑ k ∈ Finset.Icc 0 ⌊x⌋₊, (k : ℝ)⁻¹ * c k) =
      ∑ p ∈ Nat.primesLE ⌊x⌋₊, Real.log (p : ℝ) / (p : ℝ) := by
    rw [Nat.primesLE_eq_filter_Icc_zero, Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp [c]
    split_ifs <;> ring
  have hrhs_int : (∫ t in Set.Ioc (2 : ℝ) x,
      deriv (fun u : ℝ ↦ u⁻¹) t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k) =
      -(∫ t in Set.Ioc (2 : ℝ) x, Chebyshev.theta t / t ^ 2) := by
    rw [← MeasureTheory.integral_neg]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    rw [hderiv t ⟨ht.1.le, ht.2⟩, htheta_eq t]
    ring
  rw [hlhs, htheta_eq x, hrhs_int] at habel
  linarith [show x⁻¹ * Chebyshev.theta x = Chebyshev.theta x / x by ring]

private lemma integrableOn_theta_sub_self_div_sq {x : ℝ} (hx : 2 ≤ x) :
    IntegrableOn (fun t : ℝ ↦ (Chebyshev.theta t - t) / t ^ 2) (Set.Ioi x) := by
  obtain ⟨C, hCpos, hC⟩ := Chebyshev.exists_abs_theta_sub_self_le 2
  have hmeas : Measurable (fun t : ℝ ↦ (Chebyshev.theta t - t) / t ^ 2) :=
    ((Chebyshev.theta_mono.measurable.sub measurable_id).div (measurable_id.pow_const 2))
  refine ((integrableOn_inv_mul_log_pow le_rfl hx).const_mul C).mono' hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht2 : 2 ≤ t := le_trans hx (le_of_lt ht)
  have ht0 : 0 < t := by linarith
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (sq_pos_of_pos ht0)]
  calc |Chebyshev.theta t - t| / t ^ 2
      ≤ (C * t / (Real.log t) ^ 2) / t ^ 2 := div_le_div_of_nonneg_right (hC t ht2) (by positivity)
    _ = C * (1 / (t * (Real.log t) ^ (1 + 1))) := by
        have : t ≠ 0 := ht0.ne'
        field_simp

private lemma sum_primesLE_log_div_sub_log_eq_const_add {x : ℝ} (hx : 2 ≤ x) :
    ((∑ p ∈ Nat.primesLE ⌊x⌋₊, Real.log (p : ℝ) / (p : ℝ)) - Real.log x) -
      ((1 - Real.log 2) + ∫ t in Set.Ioi (2 : ℝ), (Chebyshev.theta t - t) / t ^ 2) =
      (Chebyshev.theta x - x) / x - ∫ t in Set.Ioi x, (Chebyshev.theta t - t) / t ^ 2 := by
  have hx0 : 0 < x := by linarith
  have hlog : Real.log x - Real.log 2 = ∫ t in Set.Ioc (2 : ℝ) x, t / t ^ 2 := by
    rw [← intervalIntegral.integral_of_le hx]
    have hcongr : (∫ t in (2 : ℝ)..x, t / t ^ 2) = ∫ t in (2 : ℝ)..x, t⁻¹ := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le hx] at ht
      have ht0 : t ≠ 0 := by linarith [ht.1]
      field_simp
    rw [hcongr, integral_inv_of_pos two_pos hx0, Real.log_div hx0.ne' two_ne_zero]
  have hint_Ioc : IntegrableOn (fun t : ℝ ↦ (Chebyshev.theta t - t) / t ^ 2) (Set.Ioc 2 x) :=
    (integrableOn_theta_sub_self_div_sq le_rfl).mono_set (fun _ ht ↦ ht.1)
  have hint_t : IntegrableOn (fun t : ℝ ↦ t / t ^ 2) (Set.Ioc 2 x) := by
    refine (ContinuousOn.integrableOn_Icc ?_).mono_set Set.Ioc_subset_Icc_self
    exact continuousOn_id.div (continuousOn_pow 2) (fun t ht ↦ by
      have : (2 : ℝ) ≤ t := ht.1; positivity)
  have hint_theta : IntegrableOn (fun t : ℝ ↦ Chebyshev.theta t / t ^ 2) (Set.Ioc 2 x) := by
    have hsum := hint_Ioc.add hint_t
    refine hsum.congr_fun (fun t _ ↦ ?_) measurableSet_Ioc
    dsimp only [Pi.add_apply]
    ring
  have hIoc_sub : (∫ t in Set.Ioc (2 : ℝ) x, (Chebyshev.theta t - t) / t ^ 2) =
      (∫ t in Set.Ioc (2 : ℝ) x, Chebyshev.theta t / t ^ 2) -
        (∫ t in Set.Ioc (2 : ℝ) x, t / t ^ 2) := by
    rw [← MeasureTheory.integral_sub hint_theta hint_t]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ ?_
    ring
  have hsplit_Ioi : (∫ t in Set.Ioi (2 : ℝ), (Chebyshev.theta t - t) / t ^ 2) =
      (∫ t in Set.Ioc (2 : ℝ) x, (Chebyshev.theta t - t) / t ^ 2) +
        (∫ t in Set.Ioi x, (Chebyshev.theta t - t) / t ^ 2) := by
    have hunion : Set.Ioi (2 : ℝ) = Set.Ioc 2 x ∪ Set.Ioi x := by
      ext t; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
      constructor
      · intro ht; by_cases htx : t ≤ x
        · exact Or.inl ⟨ht, htx⟩
        · exact Or.inr (lt_of_not_ge htx)
      · rintro (⟨ht, _⟩ | ht)
        · exact ht
        · exact lt_of_le_of_lt hx ht
    have hdisj : Disjoint (Set.Ioc (2 : ℝ) x) (Set.Ioi x) := by
      rw [Set.disjoint_left]; intro t ht1 ht2; linarith [ht1.2, Set.mem_Ioi.mp ht2]
    rw [hunion, MeasureTheory.setIntegral_union hdisj measurableSet_Ioi hint_Ioc
      (integrableOn_theta_sub_self_div_sq hx)]
  have habel := sum_primesLE_log_div_eq_theta_add_integral x
  have hdiv : Chebyshev.theta x / x - 1 = (Chebyshev.theta x - x) / x := by
    have : x ≠ 0 := hx0.ne'; field_simp
  linarith

private lemma exists_abs_sub_integral_const_le {A : ℕ} (hA : 1 ≤ A) :
    ∃ C > 0, ∀ x : ℝ, 2 ≤ x →
      |((∑ p ∈ Nat.primesLE ⌊x⌋₊, Real.log (p : ℝ) / (p : ℝ)) - Real.log x) -
        ((1 - Real.log 2) + ∫ t in Set.Ioi (2 : ℝ), (Chebyshev.theta t - t) / t ^ 2)| ≤
        C / (Real.log x) ^ A := by
  obtain ⟨C₀, hC₀pos, hC₀⟩ := Chebyshev.exists_abs_theta_sub_self_le (A + 1)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hA0 : (0 : ℝ) < (A : ℝ) := by exact_mod_cast hA
  refine ⟨C₀ / Real.log 2 + C₀ / (A : ℝ), by positivity, fun x hx ↦ ?_⟩
  have hx0 : 0 < x := by linarith
  have hlogx_ge : Real.log 2 ≤ Real.log x := Real.log_le_log two_pos hx
  have hlogx_pos : 0 < Real.log x := lt_of_lt_of_le hlog2_pos hlogx_ge
  rw [sum_primesLE_log_div_sub_log_eq_const_add hx]
  have hterm1 : |(Chebyshev.theta x - x) / x| ≤ (C₀ / Real.log 2) / (Real.log x) ^ A := by
    rw [abs_div, abs_of_pos hx0]
    calc |Chebyshev.theta x - x| / x
        ≤ (C₀ * x / (Real.log x) ^ (A + 1)) / x :=
          div_le_div_of_nonneg_right (hC₀ x hx) hx0.le
      _ = (C₀ / Real.log x) / (Real.log x) ^ A := by
          have : x ≠ 0 := hx0.ne'
          rw [pow_succ]; field_simp
      _ ≤ (C₀ / Real.log 2) / (Real.log x) ^ A := by
          gcongr
  have hterm2 : |∫ t in Set.Ioi x, (Chebyshev.theta t - t) / t ^ 2| ≤
      (C₀ / (A : ℝ)) / (Real.log x) ^ A := by
    have hbound : ∀ t ∈ Set.Ioi x,
        ‖(Chebyshev.theta t - t) / t ^ 2‖ ≤ C₀ * (1 / (t * (Real.log t) ^ (A + 1))) := by
      intro t ht
      have ht2 : 2 ≤ t := le_trans hx (le_of_lt ht)
      have ht0 : 0 < t := by linarith
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (sq_pos_of_pos ht0)]
      calc |Chebyshev.theta t - t| / t ^ 2
          ≤ (C₀ * t / (Real.log t) ^ (A + 1)) / t ^ 2 :=
            div_le_div_of_nonneg_right (hC₀ t ht2) (by positivity)
        _ = C₀ * (1 / (t * (Real.log t) ^ (A + 1))) := by
            have : t ≠ 0 := ht0.ne'; field_simp
    calc |∫ t in Set.Ioi x, (Chebyshev.theta t - t) / t ^ 2|
        = ‖∫ t in Set.Ioi x, (Chebyshev.theta t - t) / t ^ 2‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ t in Set.Ioi x, ‖(Chebyshev.theta t - t) / t ^ 2‖ :=
          MeasureTheory.norm_integral_le_integral_norm _
      _ ≤ ∫ t in Set.Ioi x, C₀ * (1 / (t * (Real.log t) ^ (A + 1))) :=
          MeasureTheory.setIntegral_mono_on (integrableOn_theta_sub_self_div_sq hx).norm
            ((integrableOn_inv_mul_log_pow hA hx).const_mul C₀) measurableSet_Ioi hbound
      _ = C₀ * ∫ t in Set.Ioi x, 1 / (t * (Real.log t) ^ (A + 1)) :=
          MeasureTheory.integral_const_mul _ _
      _ = C₀ * (1 / ((A : ℝ) * (Real.log x) ^ A)) := by
          rw [integral_Ioi_inv_mul_log_pow hA hx]
      _ = (C₀ / (A : ℝ)) / (Real.log x) ^ A := by ring
  calc |(Chebyshev.theta x - x) / x - ∫ t in Set.Ioi x, (Chebyshev.theta t - t) / t ^ 2|
      ≤ |(Chebyshev.theta x - x) / x| + |∫ t in Set.Ioi x, (Chebyshev.theta t - t) / t ^ 2| :=
        abs_sub _ _
    _ ≤ (C₀ / Real.log 2) / (Real.log x) ^ A + (C₀ / (A : ℝ)) / (Real.log x) ^ A :=
        add_le_add hterm1 hterm2
    _ = (C₀ / Real.log 2 + C₀ / (A : ℝ)) / (Real.log x) ^ A := by ring

private lemma tendsto_sum_primesLE_log_div_sub_log_integral_const :
    Tendsto (fun x : ℝ ↦ (∑ p ∈ Nat.primesLE ⌊x⌋₊, Real.log (p : ℝ) / (p : ℝ)) - Real.log x)
      atTop (𝓝 ((1 - Real.log 2) + ∫ t in Set.Ioi (2 : ℝ), (Chebyshev.theta t - t) / t ^ 2)) := by
  obtain ⟨C, _, hC⟩ := exists_abs_sub_integral_const_le (A := 1) le_rfl
  rw [Metric.tendsto_atTop]
  intro ε hε
  refine ⟨max 2 (Real.exp (C / ε + 1)), fun x hx ↦ ?_⟩
  have hx2 : 2 ≤ x := le_trans (le_max_left _ _) hx
  have hxexp : Real.exp (C / ε + 1) ≤ x := le_trans (le_max_right _ _) hx
  have hlog_ge : C / ε + 1 ≤ Real.log x := by
    calc C / ε + 1 = Real.log (Real.exp (C / ε + 1)) := (Real.log_exp _).symm
      _ ≤ Real.log x := Real.log_le_log (Real.exp_pos _) hxexp
  have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
  rw [Real.dist_eq]
  have hle := hC x hx2
  rw [pow_one] at hle
  calc |(∑ p ∈ Nat.primesLE ⌊x⌋₊, Real.log (p : ℝ) / (p : ℝ)) - Real.log x -
        ((1 - Real.log 2) + ∫ t in Set.Ioi (2 : ℝ), (Chebyshev.theta t - t) / t ^ 2)|
      ≤ C / Real.log x := hle
    _ < ε := by
        rw [div_lt_iff₀ hlog_pos]
        have hC_lt : C < ε * (C / ε + 1) := by
          have : ε * (C / ε + 1) = C + ε := by field_simp
          linarith
        exact lt_of_lt_of_le hC_lt (mul_le_mul_of_nonneg_left hlog_ge hε.le)

private lemma mertensFirstConstant_eq_integral_const :
    mertensFirstConstant =
      (1 - Real.log 2) + ∫ t in Set.Ioi (2 : ℝ), (Chebyshev.theta t - t) / t ^ 2 :=
  tendsto_sum_primesLE_log_div_sub_log_integral_const.limUnder_eq

/-- **Convergence in Mertens' first theorem**: as `x → ∞`,
`∑_{p ≤ ⌊x⌋₊} (log p) / p - log x` converges to `EulerProduct.mertensFirstConstant`. -/
theorem tendsto_sum_primesLE_log_div_sub_log :
    Tendsto (fun x : ℝ ↦ (∑ p ∈ Nat.primesLE ⌊x⌋₊, Real.log (p : ℝ) / (p : ℝ)) - Real.log x)
      atTop (𝓝 mertensFirstConstant) := by
  rw [mertensFirstConstant_eq_integral_const]
  exact tendsto_sum_primesLE_log_div_sub_log_integral_const

/-- **Arbitrary-power logarithmic error bound for Mertens' first theorem**: for every `A : ℕ`,
there exists `C > 0` such that for all `x ≥ 2`,
`|∑_{p ≤ ⌊x⌋₊} (log p) / p - log x - E| ≤ C / (log x)^A`. -/
theorem exists_abs_sum_primesLE_log_div_sub_log_sub_mertensFirstConstant_le (A : ℕ) :
    ∃ C > 0, ∀ x : ℝ, 2 ≤ x →
      |(∑ p ∈ Nat.primesLE ⌊x⌋₊, Real.log (p : ℝ) / (p : ℝ)) - Real.log x -
        mertensFirstConstant| ≤ C / (Real.log x) ^ A := by
  rw [mertensFirstConstant_eq_integral_const]
  rcases Nat.eq_zero_or_pos A with rfl | hA
  · obtain ⟨C, hCpos, hC⟩ := exists_abs_sub_integral_const_le (A := 1) le_rfl
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    refine ⟨C / Real.log 2, div_pos hCpos hlog2_pos, fun x hx ↦ ?_⟩
    have hle := hC x hx
    rw [pow_one] at hle
    rw [pow_zero, div_one]
    exact hle.trans (div_le_div_of_nonneg_left hCpos.le hlog2_pos (Real.log_le_log two_pos hx))
  · exact exists_abs_sub_integral_const_le hA

private lemma mertensFirstSum_eq_sum_primesLE (n : ℕ) :
    ArithmeticFunction.mertensFirstSum n =
      ∑ p ∈ Nat.primesLE n, Real.log (p : ℝ) / (p : ℝ) := by
  rw [ArithmeticFunction.mertensFirstSum_def, Nat.primesLE_eq_filter_Icc_one]

/-- **Sequential convergence in Mertens' first theorem**: as `n → ∞`,
`ArithmeticFunction.mertensFirstSum n - log n` converges to `EulerProduct.mertensFirstConstant`. -/
theorem tendsto_mertensFirstSum_sub_log :
    Tendsto (fun n : ℕ ↦ ArithmeticFunction.mertensFirstSum n - Real.log (n : ℝ))
      atTop (𝓝 mertensFirstConstant) := by
  have hcomp : Tendsto (fun n : ℕ ↦
      (∑ p ∈ Nat.primesLE ⌊(n : ℝ)⌋₊, Real.log (p : ℝ) / (p : ℝ)) - Real.log (n : ℝ))
      atTop (𝓝 mertensFirstConstant) :=
    tendsto_sum_primesLE_log_div_sub_log.comp tendsto_natCast_atTop_atTop
  refine hcomp.congr fun n ↦ ?_
  rw [Nat.floor_natCast, mertensFirstSum_eq_sum_primesLE]

/-- **Sequential `O(1 / (log n)^A)` bound for Mertens' first sum**: for every `A : ℕ`,
`ArithmeticFunction.mertensFirstSum n - log n - E = O(1 / (log n)^A)` as `n → ∞`. -/
theorem mertensFirstSum_sub_log_sub_mertensFirstConstant_isBigO (A : ℕ) :
    (fun n : ℕ ↦ ArithmeticFunction.mertensFirstSum n - Real.log (n : ℝ) - mertensFirstConstant)
      =O[atTop] (fun n : ℕ ↦ 1 / (Real.log (n : ℝ)) ^ A) := by
  obtain ⟨C, hCpos, hC⟩ :=
    exists_abs_sum_primesLE_log_div_sub_log_sub_mertensFirstConstant_le A
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, Filter.eventually_atTop.mpr ⟨2, fun n hn ↦ ?_⟩⟩
  have hn_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (by positivity : 0 < 1 / (Real.log (n : ℝ)) ^ A)]
  have hle := hC (n : ℝ) hn_real
  rw [Nat.floor_natCast, ← mertensFirstSum_eq_sum_primesLE] at hle
  rw [mul_one_div]
  exact hle

end MertensFirstConvergence

/-! ### Exact Closed Form of Mertens' First Constant -/

section MertensFirstConstantValue

private lemma integral_theta_div_eq {n : ℕ} (hn : 1 ≤ n) :
    (∫ u in (1 : ℝ)..(n : ℝ), Chebyshev.theta ((n : ℝ) / u)) =
      (n : ℝ) * (∑ p ∈ Nat.primesLE n, Real.log (p : ℝ) / (p : ℝ)) - Chebyshev.theta (n : ℝ) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
  have hpoint : ∀ u ∈ Set.uIcc (1 : ℝ) (n : ℝ),
      Chebyshev.theta ((n : ℝ) / u) =
        ∑ p ∈ Nat.primesLE n, if u ≤ (n : ℝ) / (p : ℝ) then Real.log (p : ℝ) else 0 := by
    intro u hu
    rw [Set.uIcc_of_le hn1] at hu
    have hu0 : 0 < u := by linarith [hu.1]
    have hdiv_le : (n : ℝ) / u ≤ (n : ℝ) := div_le_self hn0.le hu.1
    have hfloor_le : ⌊(n : ℝ) / u⌋₊ ≤ n := Nat.floor_le_of_le hdiv_le
    rw [Chebyshev.theta_eq_theta_coe_floor, Chebyshev.theta_eq_sum_primesLE_log,
      ← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
    ext p
    rw [Finset.mem_filter, Nat.mem_primesLE, Nat.mem_primesLE]
    constructor
    · rintro ⟨hp_le, hp⟩
      have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
      have hpr : (p : ℝ) ≤ (n : ℝ) / u := (Nat.le_floor_iff (by positivity)).mp hp_le
      exact ⟨⟨hp_le.trans hfloor_le, hp⟩, (le_div_iff₀ hp0).mpr (by
        have := (le_div_iff₀ hu0).mp hpr; linarith)⟩
    · rintro ⟨⟨_, hp⟩, hu_le⟩
      have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
      have hpr : (p : ℝ) ≤ (n : ℝ) / u := (le_div_iff₀ hu0).mpr (by
        have := (le_div_iff₀ hp0).mp hu_le; linarith)
      exact ⟨(Nat.le_floor_iff (by positivity)).mpr hpr, hp⟩
  rw [intervalIntegral.integral_congr hpoint]
  have hint : ∀ p ∈ Nat.primesLE n,
      IntervalIntegrable (fun u : ℝ ↦ if u ≤ (n : ℝ) / (p : ℝ) then Real.log (p : ℝ) else 0)
        volume 1 (n : ℝ) := by
    intro p hp
    have hanti : Antitone (fun u : ℝ ↦ if u ≤ (n : ℝ) / (p : ℝ) then Real.log (p : ℝ) else 0) := by
      intro a b hab
      have hlogp : 0 ≤ Real.log (p : ℝ) := Real.log_natCast_nonneg p
      dsimp only
      split_ifs with h1 h2
      · exact le_rfl
      · exact absurd (hab.trans h1) h2
      · exact hlogp
      · exact le_rfl
    exact hanti.intervalIntegrable
  rw [intervalIntegral.integral_finsetSum hint]
  have hterm : ∀ p ∈ Nat.primesLE n,
      (∫ u in (1 : ℝ)..(n : ℝ), if u ≤ (n : ℝ) / (p : ℝ) then Real.log (p : ℝ) else 0) =
        ((n : ℝ) / (p : ℝ) - 1) * Real.log (p : ℝ) := by
    intro p hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primesLE hp
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.one_le
    have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
    have hpn : (p : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.le_of_mem_primesLE hp
    set c : ℝ := (n : ℝ) / (p : ℝ)
    have hc1 : 1 ≤ c := (one_le_div hp0).mpr hpn
    have hcn : c ≤ (n : ℝ) := div_le_self hn0.le hp1
    have hanti : Antitone (fun u : ℝ ↦ if u ≤ c then Real.log (p : ℝ) else 0) := by
      intro a b hab
      have hlogp : 0 ≤ Real.log (p : ℝ) := Real.log_natCast_nonneg p
      dsimp only
      split_ifs with h1 h2
      · exact le_rfl
      · exact absurd (hab.trans h1) h2
      · exact hlogp
      · exact le_rfl
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := c)
      hanti.intervalIntegrable hanti.intervalIntegrable]
    have hleft : (∫ u in (1 : ℝ)..c, if u ≤ c then Real.log (p : ℝ) else 0) =
        (c - 1) * Real.log (p : ℝ) := by
      rw [intervalIntegral.integral_of_le hc1]
      have heq : (∫ u in Set.Ioc (1 : ℝ) c, if u ≤ c then Real.log (p : ℝ) else 0) =
          ∫ _u in Set.Ioc (1 : ℝ) c, Real.log (p : ℝ) :=
        MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun u hu ↦
          ite_eq_left_iff.mpr fun h ↦ absurd hu.2 h
      rw [heq, ← intervalIntegral.integral_of_le hc1, intervalIntegral.integral_const, smul_eq_mul]
    have hright : (∫ u in c..(n : ℝ), if u ≤ c then Real.log (p : ℝ) else 0) = 0 := by
      rw [intervalIntegral.integral_of_le hcn]
      have heq : (∫ u in Set.Ioc c (n : ℝ), if u ≤ c then Real.log (p : ℝ) else 0) =
          ∫ _u in Set.Ioc c (n : ℝ), (0 : ℝ) :=
        MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun u hu ↦
          ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt hu.1)
      rw [heq, MeasureTheory.integral_zero]
    rw [hleft, hright, add_zero]
  rw [Finset.sum_congr rfl hterm, Chebyshev.theta_eq_sum_primesLE_log n,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  ring

private lemma sum_theta_div_eq {n : ℕ} (hn : 1 ≤ n) :
    (∑ k ∈ Finset.Icc 1 n, Chebyshev.theta ((n : ℝ) / (k : ℝ))) =
      ∑ p ∈ Nat.primesLE n, ((n / p : ℕ) : ℝ) * Real.log (p : ℝ) := by
  have hpoint : ∀ k ∈ Finset.Icc 1 n,
      Chebyshev.theta ((n : ℝ) / (k : ℝ)) =
        ∑ p ∈ Nat.primesLE n, if k ≤ n / p then Real.log (p : ℝ) else 0 := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hfloor_le : ⌊(n : ℝ) / (k : ℝ)⌋₊ ≤ n :=
      Nat.floor_le_of_le (div_le_self (by positivity) (by exact_mod_cast hk1))
    rw [Chebyshev.theta_eq_theta_coe_floor, Chebyshev.theta_eq_sum_primesLE_log,
      ← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
    ext p
    rw [Finset.mem_filter, Nat.mem_primesLE, Nat.mem_primesLE]
    constructor
    · rintro ⟨hp_le, hp⟩
      have hpr : (p : ℝ) ≤ (n : ℝ) / (k : ℝ) := (Nat.le_floor_iff (by positivity)).mp hp_le
      have hpk : k * p ≤ n := by
        have h1 : (p : ℝ) * (k : ℝ) ≤ (n : ℝ) := (le_div_iff₀ hk0).mp hpr
        exact_mod_cast (by linarith : (k : ℝ) * (p : ℝ) ≤ (n : ℝ))
      exact ⟨⟨hp_le.trans hfloor_le, hp⟩, (Nat.le_div_iff_mul_le hp.pos).mpr hpk⟩
    · rintro ⟨⟨_, hp⟩, hk_le⟩
      have hkp : k * p ≤ n := (Nat.le_div_iff_mul_le hp.pos).mp hk_le
      have hpr : (p : ℝ) ≤ (n : ℝ) / (k : ℝ) :=
        (le_div_iff₀ hk0).mpr (by exact_mod_cast (by linarith : p * k ≤ n))
      exact ⟨(Nat.le_floor_iff (by positivity)).mpr hpr, hp⟩
  rw [Finset.sum_congr rfl hpoint, Finset.sum_comm]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hfilt : (Finset.Icc 1 n).filter (· ≤ n / p) = Finset.Icc 1 (n / p) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc]
    have hdiv_le : n / p ≤ n := Nat.div_le_self n p
    omega
  rw [hfilt, Nat.card_Icc]
  simp

private lemma diff_mertens_div_eq_integral_sub_sum {n : ℕ} (hn : 1 ≤ n) :
    (∑ p ∈ Nat.primesLE n, Real.log (p : ℝ) / (p : ℝ)) -
      (1 / (n : ℝ)) * (∑ p ∈ Nat.primesLE n, ((n / p : ℕ) : ℝ) * Real.log (p : ℝ)) =
      (1 / (n : ℝ)) * ((∫ u in (1 : ℝ)..(n : ℝ), Chebyshev.theta ((n : ℝ) / u)) -
        ∑ k ∈ Finset.Icc 2 n, Chebyshev.theta ((n : ℝ) / (k : ℝ))) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hint := integral_theta_div_eq hn
  have hsum := sum_theta_div_eq hn
  have hsplit : ∑ k ∈ Finset.Icc 1 n, Chebyshev.theta ((n : ℝ) / (k : ℝ)) =
      Chebyshev.theta (n : ℝ) + ∑ k ∈ Finset.Icc 2 n, Chebyshev.theta ((n : ℝ) / (k : ℝ)) := by
    have hIcc : Finset.Icc 1 n = insert 1 (Finset.Icc 2 n) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), Nat.cast_one, div_one]
  rw [hsplit] at hsum
  have hmul : (n : ℝ) * (∑ p ∈ Nat.primesLE n, Real.log (p : ℝ) / (p : ℝ)) -
      (∑ p ∈ Nat.primesLE n, ((n / p : ℕ) : ℝ) * Real.log (p : ℝ)) =
      (∫ u in (1 : ℝ)..(n : ℝ), Chebyshev.theta ((n : ℝ) / u)) -
        ∑ k ∈ Finset.Icc 2 n, Chebyshev.theta ((n : ℝ) / (k : ℝ)) := by linarith
  calc (∑ p ∈ Nat.primesLE n, Real.log (p : ℝ) / (p : ℝ)) -
        (1 / (n : ℝ)) * (∑ p ∈ Nat.primesLE n, ((n / p : ℕ) : ℝ) * Real.log (p : ℝ))
      = (1 / (n : ℝ)) * ((n : ℝ) * (∑ p ∈ Nat.primesLE n, Real.log (p : ℝ) / (p : ℝ)) -
          (∑ p ∈ Nat.primesLE n, ((n / p : ℕ) : ℝ) * Real.log (p : ℝ))) := by field_simp
    _ = (1 / (n : ℝ)) * ((∫ u in (1 : ℝ)..(n : ℝ), Chebyshev.theta ((n : ℝ) / u)) -
          ∑ k ∈ Finset.Icc 2 n, Chebyshev.theta ((n : ℝ) / (k : ℝ))) := by rw [hmul]

private lemma harmonic_cast_eq_one_add_sum_Icc {K : ℕ} (hK : 1 ≤ K) :
    ((harmonic K : ℚ) : ℝ) = 1 + ∑ k ∈ Finset.Icc 2 K, ((k : ℝ))⁻¹ := by
  have hrec : ∀ m : ℕ, ((harmonic m : ℚ) : ℝ) = ∑ k ∈ Finset.Icc 1 m, ((k : ℝ))⁻¹ := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast, ih]
      have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp), add_comm]
  rw [hrec K]
  have hIcc : Finset.Icc 1 K = insert 1 (Finset.Icc 2 K) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hIcc, Finset.sum_insert (by simp), Nat.cast_one, inv_one]

private lemma tendsto_diff_mertens_div_one_sub_gamma :
    Tendsto (fun n : ℕ ↦
      (∑ p ∈ Nat.primesLE n, Real.log (p : ℝ) / (p : ℝ)) -
        (1 / (n : ℝ)) * (∑ p ∈ Nat.primesLE n, ((n / p : ℕ) : ℝ) * Real.log (p : ℝ)))
      atTop (𝓝 (1 - Real.eulerMascheroniConstant)) := by
  obtain ⟨C, hCpos, hC⟩ := Chebyshev.exists_abs_theta_sub_self_le 2
  have hsqrt_top : Tendsto (fun n : ℕ ↦ Nat.sqrt n) atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    exact ⟨b * b, fun n hn ↦ Nat.le_sqrt.mpr hn⟩
  have hmain : Tendsto (fun n : ℕ ↦
      1 - (((harmonic (Nat.sqrt n) : ℚ) : ℝ) - Real.log ((Nat.sqrt n : ℕ) : ℝ)))
      atTop (𝓝 (1 - Real.eulerMascheroniConstant)) :=
    tendsto_const_nhds.sub (Real.tendsto_harmonic_sub_log.comp hsqrt_top)
  have herr_bound : ∀ᶠ n : ℕ in atTop,
      |((∑ p ∈ Nat.primesLE n, Real.log (p : ℝ) / (p : ℝ)) -
          (1 / (n : ℝ)) * (∑ p ∈ Nat.primesLE n, ((n / p : ℕ) : ℝ) * Real.log (p : ℝ))) -
        (1 - (((harmonic (Nat.sqrt n) : ℚ) : ℝ) - Real.log ((Nat.sqrt n : ℕ) : ℝ)))| ≤
        8 * C / Real.log (n : ℝ) + Real.log 4 / (Nat.sqrt n : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop 16] with n hn
    set K : ℕ := Nat.sqrt n
    have hK4 : 4 ≤ K := Nat.le_sqrt.mpr (by omega)
    have hK1 : 1 ≤ K := by omega
    have hKn : K ≤ n := Nat.sqrt_le_self n
    have hK_sq : K * K ≤ n := Nat.sqrt_le n
    have hn_real : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
    have hK_real : (4 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK4
    have hK0 : (0 : ℝ) < (K : ℝ) := by linarith
    have hK_le_sqrt : (K : ℝ) ≤ Real.sqrt (n : ℝ) := by
      rw [Real.le_sqrt hK0.le hn0.le, sq]; exact_mod_cast hK_sq
    have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
    have hanti_full : AntitoneOn (fun u : ℝ ↦ Chebyshev.theta ((n : ℝ) / u))
        (Set.Icc (1 : ℝ) (n : ℝ)) := by
      intro a ha b hb hab
      refine Chebyshev.theta_mono ?_
      exact div_le_div_of_nonneg_left hn0.le (by linarith [ha.1]) hab
    have hanti_1K : AntitoneOn (fun u : ℝ ↦ Chebyshev.theta ((n : ℝ) / u))
        (Set.Icc (1 : ℝ) (K : ℝ)) :=
      hanti_full.mono (Set.Icc_subset_Icc_right (by exact_mod_cast hKn))
    have hanti_Kn : AntitoneOn (fun u : ℝ ↦ Chebyshev.theta ((n : ℝ) / u))
        (Set.Icc (K : ℝ) (n : ℝ)) :=
      hanti_full.mono (Set.Icc_subset_Icc_left (by linarith))
    have hint_1K : IntervalIntegrable (fun u : ℝ ↦ Chebyshev.theta ((n : ℝ) / u)) volume 1 K := by
      refine AntitoneOn.intervalIntegrable ?_
      rwa [Set.uIcc_of_le (by linarith)]
    have hint_Kn : IntervalIntegrable (fun u : ℝ ↦ Chebyshev.theta ((n : ℝ) / u)) volume K n := by
      refine AntitoneOn.intervalIntegrable ?_
      rwa [Set.uIcc_of_le (by exact_mod_cast hKn)]
    have hint_split : (∫ u in (1 : ℝ)..(n : ℝ), Chebyshev.theta ((n : ℝ) / u)) =
        (∫ u in (1 : ℝ)..(K : ℝ), Chebyshev.theta ((n : ℝ) / u)) +
          (∫ u in (K : ℝ)..(n : ℝ), Chebyshev.theta ((n : ℝ) / u)) :=
      (intervalIntegral.integral_add_adjacent_intervals hint_1K hint_Kn).symm
    have hsum_split : (∑ k ∈ Finset.Icc 2 n, Chebyshev.theta ((n : ℝ) / (k : ℝ))) =
        (∑ k ∈ Finset.Icc 2 K, Chebyshev.theta ((n : ℝ) / (k : ℝ))) +
          (∑ k ∈ Finset.Ico K n, Chebyshev.theta ((n : ℝ) / ((k + 1 : ℕ) : ℝ))) := by
      have hIcc : Finset.Icc 2 n = Finset.Icc 2 K ∪ Finset.Icc (K + 1) n := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      have hdisj : Disjoint (Finset.Icc 2 K) (Finset.Icc (K + 1) n) := by
        rw [Finset.disjoint_left]; intro k h1 h2
        rw [Finset.mem_Icc] at h1 h2; omega
      rw [hIcc, Finset.sum_union hdisj]
      congr 1
      refine Finset.sum_bij (fun k _ ↦ k - 1) (fun k hk ↦ ?_) (fun k₁ hk₁ k₂ hk₂ h ↦ ?_)
        (fun j hj ↦ ⟨j + 1, ?_, by omega⟩) (fun k hk ↦ ?_)
      · rw [Finset.mem_Icc] at hk; rw [Finset.mem_Ico]; omega
      · rw [Finset.mem_Icc] at hk₁ hk₂; omega
      · rw [Finset.mem_Ico] at hj; rw [Finset.mem_Icc]; omega
      · rw [Finset.mem_Icc] at hk
        have h1 : k - 1 + 1 = k := by omega
        rw [h1]
    have htail_lo : 0 ≤ (∫ u in (K : ℝ)..(n : ℝ), Chebyshev.theta ((n : ℝ) / u)) -
        (∑ k ∈ Finset.Ico K n, Chebyshev.theta ((n : ℝ) / ((k + 1 : ℕ) : ℝ))) :=
      sub_nonneg.mpr (hanti_Kn.sum_le_integral_Ico hKn)
    have htail_hi : (∫ u in (K : ℝ)..(n : ℝ), Chebyshev.theta ((n : ℝ) / u)) -
        (∑ k ∈ Finset.Ico K n, Chebyshev.theta ((n : ℝ) / ((k + 1 : ℕ) : ℝ))) ≤
        Real.log 4 * ((n : ℝ) / (K : ℝ)) := by
      have h1 := hanti_Kn.integral_le_sum_Ico hKn
      have htele : (∑ k ∈ Finset.Ico K n, Chebyshev.theta ((n : ℝ) / (k : ℝ))) -
          (∑ k ∈ Finset.Ico K n, Chebyshev.theta ((n : ℝ) / ((k + 1 : ℕ) : ℝ))) =
          Chebyshev.theta ((n : ℝ) / (K : ℝ)) - Chebyshev.theta ((n : ℝ) / (n : ℝ)) := by
        rw [← Finset.sum_sub_distrib]
        have hrec : ∀ m : ℕ, K ≤ m →
            (∑ k ∈ Finset.Ico K m,
              (Chebyshev.theta ((n : ℝ) / (k : ℝ)) -
                Chebyshev.theta ((n : ℝ) / ((k + 1 : ℕ) : ℝ)))) =
              Chebyshev.theta ((n : ℝ) / (K : ℝ)) - Chebyshev.theta ((n : ℝ) / (m : ℝ)) := by
          intro m hm
          refine Nat.le_induction (by simp) (fun j hj ih ↦ ?_) m hm
          rw [Finset.sum_Ico_succ_top hj, ih]; ring
        exact hrec n hKn
      have htheta_n_nonneg : 0 ≤ Chebyshev.theta ((n : ℝ) / (n : ℝ)) := by
        rw [div_self hn0.ne', Chebyshev.theta_one]
      have htheta_K_le := Chebyshev.theta_le_log4_mul_x (div_nonneg hn0.le hK0.le)
      linarith
    have htail_abs : |(1 / (n : ℝ)) * ((∫ u in (K : ℝ)..(n : ℝ), Chebyshev.theta ((n : ℝ) / u)) -
        (∑ k ∈ Finset.Ico K n, Chebyshev.theta ((n : ℝ) / ((k + 1 : ℕ) : ℝ))))| ≤
        Real.log 4 / (K : ℝ) := by
      rw [abs_of_nonneg (mul_nonneg (by positivity) htail_lo)]
      calc (1 / (n : ℝ)) * ((∫ u in (K : ℝ)..(n : ℝ), Chebyshev.theta ((n : ℝ) / u)) -
              (∑ k ∈ Finset.Ico K n, Chebyshev.theta ((n : ℝ) / ((k + 1 : ℕ) : ℝ))))
          ≤ (1 / (n : ℝ)) * (Real.log 4 * ((n : ℝ) / (K : ℝ))) :=
            mul_le_mul_of_nonneg_left htail_hi (by positivity)
        _ = Real.log 4 / (K : ℝ) := by field_simp
    have hpoint_err : ∀ u ∈ Set.Icc (1 : ℝ) (K : ℝ),
        |Chebyshev.theta ((n : ℝ) / u) - (n : ℝ) / u| ≤
          (4 * C / (Real.log (n : ℝ)) ^ 2) * ((n : ℝ) / u) := by
      intro u hu
      have hu0 : 0 < u := by linarith [hu.1]
      have hnu_ge_sqrt : Real.sqrt (n : ℝ) ≤ (n : ℝ) / u := by
        calc Real.sqrt (n : ℝ) = (n : ℝ) / Real.sqrt (n : ℝ) := by
              rw [eq_div_iff (Real.sqrt_pos.mpr hn0).ne', Real.mul_self_sqrt hn0.le]
          _ ≤ (n : ℝ) / (K : ℝ) := div_le_div_of_nonneg_left hn0.le hK0 hK_le_sqrt
          _ ≤ (n : ℝ) / u := div_le_div_of_nonneg_left hn0.le hu0 hu.2
      have hsqrt_ge4 : (4 : ℝ) ≤ Real.sqrt (n : ℝ) := by
        rw [Real.le_sqrt (by norm_num) hn0.le]; linarith
      have hnu2 : 2 ≤ (n : ℝ) / u := by linarith
      have hlog_nu : (1 / 2) * Real.log (n : ℝ) ≤ Real.log ((n : ℝ) / u) := by
        calc (1 / 2) * Real.log (n : ℝ) = Real.log (Real.sqrt (n : ℝ)) := by
              rw [Real.log_sqrt hn0.le]; ring
          _ ≤ Real.log ((n : ℝ) / u) :=
              Real.log_le_log (Real.sqrt_pos.mpr hn0) hnu_ge_sqrt
      have hsq_le : ((1 / 2) * Real.log (n : ℝ)) ^ 2 ≤ (Real.log ((n : ℝ) / u)) ^ 2 :=
        sq_le_sq' (by linarith) hlog_nu
      calc |Chebyshev.theta ((n : ℝ) / u) - (n : ℝ) / u|
          ≤ C * ((n : ℝ) / u) / (Real.log ((n : ℝ) / u)) ^ 2 := hC _ hnu2
        _ ≤ C * ((n : ℝ) / u) / ((1 / 2) * Real.log (n : ℝ)) ^ 2 := by
            gcongr
        _ = (4 * C / (Real.log (n : ℝ)) ^ 2) * ((n : ℝ) / u) := by ring
    have hint_nu : IntervalIntegrable (fun u : ℝ ↦ (n : ℝ) / u) volume 1 K := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le (by linarith : (1 : ℝ) ≤ (K : ℝ))]
      exact continuousOn_const.div continuousOn_id (fun u hu ↦ by linarith [hu.1])
    have hint_logK : (∫ u in (1 : ℝ)..(K : ℝ), (n : ℝ) / u) = (n : ℝ) * Real.log (K : ℝ) := by
      have h1 : (∫ u in (1 : ℝ)..(K : ℝ), (n : ℝ) / u) =
          (n : ℝ) * ∫ u in (1 : ℝ)..(K : ℝ), u⁻¹ := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun u _ ↦ by ring
      rw [h1, integral_inv_of_pos zero_lt_one hK0, div_one]
    have hlogK_le : Real.log (K : ℝ) ≤ Real.log (n : ℝ) :=
      Real.log_le_log hK0 (by exact_mod_cast hKn)
    have herr_int : |(1 / (n : ℝ)) * ((∫ u in (1 : ℝ)..(K : ℝ), Chebyshev.theta ((n : ℝ) / u)) -
        (n : ℝ) * Real.log (K : ℝ))| ≤ 4 * C / Real.log (n : ℝ) := by
      rw [← hint_logK, ← intervalIntegral.integral_sub hint_1K hint_nu, abs_mul,
        abs_of_pos (by positivity : (0 : ℝ) < 1 / (n : ℝ))]
      have h1 : |∫ u in (1 : ℝ)..(K : ℝ), (Chebyshev.theta ((n : ℝ) / u) - (n : ℝ) / u)| ≤
          ∫ u in (1 : ℝ)..(K : ℝ), (4 * C / (Real.log (n : ℝ)) ^ 2) * ((n : ℝ) / u) := by
        calc |∫ u in (1 : ℝ)..(K : ℝ), (Chebyshev.theta ((n : ℝ) / u) - (n : ℝ) / u)|
            = ‖∫ u in (1 : ℝ)..(K : ℝ), (Chebyshev.theta ((n : ℝ) / u) - (n : ℝ) / u)‖ :=
              (Real.norm_eq_abs _).symm
          _ ≤ ∫ u in (1 : ℝ)..(K : ℝ), ‖Chebyshev.theta ((n : ℝ) / u) - (n : ℝ) / u‖ :=
              intervalIntegral.norm_integral_le_integral_norm (by linarith)
          _ ≤ ∫ u in (1 : ℝ)..(K : ℝ), (4 * C / (Real.log (n : ℝ)) ^ 2) * ((n : ℝ) / u) := by
              refine intervalIntegral.integral_mono_on (by linarith)
                (hint_1K.sub hint_nu).norm (hint_nu.const_mul _) fun u hu ↦ ?_
              rw [Real.norm_eq_abs]
              exact hpoint_err u hu
      have h2 : (∫ u in (1 : ℝ)..(K : ℝ), (4 * C / (Real.log (n : ℝ)) ^ 2) * ((n : ℝ) / u)) =
          (4 * C / (Real.log (n : ℝ)) ^ 2) * ((n : ℝ) * Real.log (K : ℝ)) := by
        rw [intervalIntegral.integral_const_mul, hint_logK]
      calc (1 / (n : ℝ)) *
              |∫ u in (1 : ℝ)..(K : ℝ), (Chebyshev.theta ((n : ℝ) / u) - (n : ℝ) / u)|
          ≤ (1 / (n : ℝ)) * ((4 * C / (Real.log (n : ℝ)) ^ 2) * ((n : ℝ) * Real.log (K : ℝ))) :=
            mul_le_mul_of_nonneg_left (h2 ▸ h1) (by positivity)
        _ = (4 * C / (Real.log (n : ℝ)) ^ 2) * Real.log (K : ℝ) := by field_simp
        _ ≤ (4 * C / (Real.log (n : ℝ)) ^ 2) * Real.log (n : ℝ) :=
            mul_le_mul_of_nonneg_left hlogK_le (by positivity)
        _ = 4 * C / Real.log (n : ℝ) := by
            have : Real.log (n : ℝ) ≠ 0 := hlogn_pos.ne'; field_simp
    have hsum_inv_le : (∑ k ∈ Finset.Icc 2 K, ((k : ℝ))⁻¹) ≤ Real.log (K : ℝ) := by
      have hanti_inv : AntitoneOn (fun u : ℝ ↦ u⁻¹) (Set.Icc ((1 : ℕ) : ℝ) (K : ℝ)) := by
        intro a ha b hb hab
        rw [Nat.cast_one] at ha
        exact inv_anti₀ (by linarith [ha.1]) hab
      have h1 := hanti_inv.sum_le_integral_Ico hK1
      have h2 : (∫ u in ((1 : ℕ) : ℝ)..(K : ℝ), u⁻¹) = Real.log (K : ℝ) := by
        rw [Nat.cast_one, integral_inv_of_pos zero_lt_one hK0, div_one]
      have h3 : (∑ k ∈ Finset.Ico 1 K, (((k + 1 : ℕ) : ℝ))⁻¹) =
          ∑ k ∈ Finset.Icc 2 K, ((k : ℝ))⁻¹ := by
        refine Finset.sum_bij (fun k _ ↦ k + 1) (fun k hk ↦ ?_) (fun _ _ _ _ h ↦ Nat.succ.inj h)
          (fun j hj ↦ ⟨j - 1, ?_, by rw [Finset.mem_Icc] at hj; omega⟩) (fun _ _ ↦ rfl)
        · rw [Finset.mem_Ico] at hk; rw [Finset.mem_Icc]; omega
        · rw [Finset.mem_Icc] at hj; rw [Finset.mem_Ico]; omega
      rw [h2, h3] at h1
      exact h1
    have herr_sum : |(1 / (n : ℝ)) * ((∑ k ∈ Finset.Icc 2 K, Chebyshev.theta ((n : ℝ) / (k : ℝ))) -
        (n : ℝ) * (((harmonic K : ℚ) : ℝ) - 1))| ≤ 4 * C / Real.log (n : ℝ) := by
      have hharm : (n : ℝ) * (((harmonic K : ℚ) : ℝ) - 1) =
          ∑ k ∈ Finset.Icc 2 K, (n : ℝ) / (k : ℝ) := by
        rw [harmonic_cast_eq_one_add_sum_Icc hK1, add_sub_cancel_left, Finset.mul_sum]
        refine Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hharm, ← Finset.sum_sub_distrib, abs_mul,
        abs_of_pos (by positivity : (0 : ℝ) < 1 / (n : ℝ))]
      calc (1 / (n : ℝ)) *
              |∑ k ∈ Finset.Icc 2 K, (Chebyshev.theta ((n : ℝ) / (k : ℝ)) - (n : ℝ) / (k : ℝ))|
          ≤ (1 / (n : ℝ)) *
              ∑ k ∈ Finset.Icc 2 K, |Chebyshev.theta ((n : ℝ) / (k : ℝ)) - (n : ℝ) / (k : ℝ)| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
        _ ≤ (1 / (n : ℝ)) *
              ∑ k ∈ Finset.Icc 2 K, (4 * C / (Real.log (n : ℝ)) ^ 2) * ((n : ℝ) / (k : ℝ)) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk ↦ ?_) (by positivity)
            rw [Finset.mem_Icc] at hk
            exact hpoint_err (k : ℝ) ⟨by exact_mod_cast (by omega : 1 ≤ k),
              by exact_mod_cast hk.2⟩
        _ = (4 * C / (Real.log (n : ℝ)) ^ 2) * ∑ k ∈ Finset.Icc 2 K, ((k : ℝ))⁻¹ := by
            rw [Finset.mul_sum, Finset.mul_sum]
            have : (n : ℝ) ≠ 0 := hn0.ne'
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            field_simp
        _ ≤ (4 * C / (Real.log (n : ℝ)) ^ 2) * Real.log (n : ℝ) :=
            mul_le_mul_of_nonneg_left (hsum_inv_le.trans hlogK_le) (by positivity)
        _ = 4 * C / Real.log (n : ℝ) := by
            have : Real.log (n : ℝ) ≠ 0 := hlogn_pos.ne'; field_simp
    rw [diff_mertens_div_eq_integral_sub_sum (by omega : 1 ≤ n), hint_split, hsum_split]
    have hdecomp : (1 / (n : ℝ)) *
        (((∫ u in (1 : ℝ)..(K : ℝ), Chebyshev.theta ((n : ℝ) / u)) +
            (∫ u in (K : ℝ)..(n : ℝ), Chebyshev.theta ((n : ℝ) / u))) -
          ((∑ k ∈ Finset.Icc 2 K, Chebyshev.theta ((n : ℝ) / (k : ℝ))) +
            (∑ k ∈ Finset.Ico K n, Chebyshev.theta ((n : ℝ) / ((k + 1 : ℕ) : ℝ))))) -
        (1 - (((harmonic K : ℚ) : ℝ) - Real.log (K : ℝ))) =
        (1 / (n : ℝ)) * ((∫ u in (1 : ℝ)..(K : ℝ), Chebyshev.theta ((n : ℝ) / u)) -
            (n : ℝ) * Real.log (K : ℝ)) -
          (1 / (n : ℝ)) * ((∑ k ∈ Finset.Icc 2 K, Chebyshev.theta ((n : ℝ) / (k : ℝ))) -
            (n : ℝ) * (((harmonic K : ℚ) : ℝ) - 1)) +
          (1 / (n : ℝ)) * ((∫ u in (K : ℝ)..(n : ℝ), Chebyshev.theta ((n : ℝ) / u)) -
            (∑ k ∈ Finset.Ico K n, Chebyshev.theta ((n : ℝ) / ((k + 1 : ℕ) : ℝ)))) := by
      have : (n : ℝ) ≠ 0 := hn0.ne'; field_simp; ring
    rw [hdecomp]
    calc |(1 / (n : ℝ)) * ((∫ u in (1 : ℝ)..(K : ℝ), Chebyshev.theta ((n : ℝ) / u)) -
              (n : ℝ) * Real.log (K : ℝ)) -
            (1 / (n : ℝ)) * ((∑ k ∈ Finset.Icc 2 K, Chebyshev.theta ((n : ℝ) / (k : ℝ))) -
              (n : ℝ) * (((harmonic K : ℚ) : ℝ) - 1)) +
            (1 / (n : ℝ)) * ((∫ u in (K : ℝ)..(n : ℝ), Chebyshev.theta ((n : ℝ) / u)) -
              (∑ k ∈ Finset.Ico K n, Chebyshev.theta ((n : ℝ) / ((k + 1 : ℕ) : ℝ))))|
        ≤ |(1 / (n : ℝ)) * ((∫ u in (1 : ℝ)..(K : ℝ), Chebyshev.theta ((n : ℝ) / u)) -
              (n : ℝ) * Real.log (K : ℝ)) -
            (1 / (n : ℝ)) * ((∑ k ∈ Finset.Icc 2 K, Chebyshev.theta ((n : ℝ) / (k : ℝ))) -
              (n : ℝ) * (((harmonic K : ℚ) : ℝ) - 1))| +
          |(1 / (n : ℝ)) * ((∫ u in (K : ℝ)..(n : ℝ), Chebyshev.theta ((n : ℝ) / u)) -
              (∑ k ∈ Finset.Ico K n, Chebyshev.theta ((n : ℝ) / ((k + 1 : ℕ) : ℝ))))| :=
          abs_add_le _ _
      _ ≤ |(1 / (n : ℝ)) * ((∫ u in (1 : ℝ)..(K : ℝ), Chebyshev.theta ((n : ℝ) / u)) -
              (n : ℝ) * Real.log (K : ℝ))| +
          |(1 / (n : ℝ)) * ((∑ k ∈ Finset.Icc 2 K, Chebyshev.theta ((n : ℝ) / (k : ℝ))) -
              (n : ℝ) * (((harmonic K : ℚ) : ℝ) - 1))| +
          |(1 / (n : ℝ)) * ((∫ u in (K : ℝ)..(n : ℝ), Chebyshev.theta ((n : ℝ) / u)) -
              (∑ k ∈ Finset.Ico K n, Chebyshev.theta ((n : ℝ) / ((k + 1 : ℕ) : ℝ))))| :=
          add_le_add (abs_sub _ _) le_rfl
      _ ≤ 4 * C / Real.log (n : ℝ) + 4 * C / Real.log (n : ℝ) + Real.log 4 / (K : ℝ) :=
          add_le_add (add_le_add herr_int herr_sum) htail_abs
      _ = 8 * C / Real.log (n : ℝ) + Real.log 4 / (K : ℝ) := by ring
  have herr_zero : Tendsto (fun n : ℕ ↦
      ((∑ p ∈ Nat.primesLE n, Real.log (p : ℝ) / (p : ℝ)) -
          (1 / (n : ℝ)) * (∑ p ∈ Nat.primesLE n, ((n / p : ℕ) : ℝ) * Real.log (p : ℝ))) -
        (1 - (((harmonic (Nat.sqrt n) : ℚ) : ℝ) - Real.log ((Nat.sqrt n : ℕ) : ℝ))))
      atTop (𝓝 0) := by
    have htop1 : Tendsto (fun n : ℕ ↦ 8 * C / Real.log (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    have htop2 : Tendsto (fun n : ℕ ↦ Real.log 4 / (Nat.sqrt n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hsqrt_top)
    have hsum0 : Tendsto (fun n : ℕ ↦ 8 * C / Real.log (n : ℝ) + Real.log 4 / (Nat.sqrt n : ℝ))
        atTop (𝓝 0) := by simpa using htop1.add htop2
    exact squeeze_zero_norm' (by simpa [Real.norm_eq_abs] using herr_bound) hsum0
  simpa using herr_zero.add hmain

/-- **Exact value of Mertens' first constant**:
`mertensFirstConstant = -γ - ∑_p (log p) / (p (p - 1))`, where `γ` is the Euler–Mascheroni
constant and the series is `ArithmeticFunction.primePowerLogDefect`. -/
theorem mertensFirstConstant_eq_neg_eulerMascheroni_sub_primePowerLogDefect :
    mertensFirstConstant =
      -Real.eulerMascheroniConstant - ArithmeticFunction.primePowerLogDefect := by
  have h1 : Tendsto (fun n : ℕ ↦
      (∑ p ∈ Nat.primesLE n, Real.log (p : ℝ) / (p : ℝ)) - Real.log (n : ℝ))
      atTop (𝓝 mertensFirstConstant) := by
    refine tendsto_mertensFirstSum_sub_log.congr fun n ↦ ?_
    rw [mertensFirstSum_eq_sum_primesLE]
  have h2 : Tendsto (fun n : ℕ ↦
      (1 / (n : ℝ)) * (∑ p ∈ Nat.primesLE n, ((n / p : ℕ) : ℝ) * Real.log (p : ℝ)) -
        Real.log (n : ℝ))
      atTop (𝓝 (-(1 + ArithmeticFunction.primePowerLogDefect))) := by
    obtain ⟨C, hC⟩ := sum_primesLE_div_mul_log_asymptotic.bound
    have hlog_div_sqrt : Tendsto (fun n : ℕ ↦ C * (Real.log (n : ℝ) / Real.sqrt (n : ℝ)))
        atTop (𝓝 0) := by
      have hpow : Tendsto (fun x : ℝ ↦ Real.log x / x ^ (1 / 2 : ℝ)) atTop (𝓝 0) :=
        isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2) |>.tendsto_div_nhds_zero
      have hsqrt_eq : ∀ x : ℝ, 0 ≤ x → x ^ (1 / 2 : ℝ) = Real.sqrt x := fun x _ ↦
        (Real.sqrt_eq_rpow x).symm
      have hcomp : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / Real.sqrt (n : ℝ)) atTop (𝓝 0) := by
        refine (hpow.comp tendsto_natCast_atTop_atTop).congr' ?_
        filter_upwards with n
        rw [Function.comp_apply, hsqrt_eq _ (Nat.cast_nonneg n)]
      simpa using hcomp.const_mul C
    have hdiff0 : Tendsto (fun n : ℕ ↦
        ((1 / (n : ℝ)) * (∑ p ∈ Nat.primesLE n, ((n / p : ℕ) : ℝ) * Real.log (p : ℝ)) -
          Real.log (n : ℝ)) - (-(1 + ArithmeticFunction.primePowerLogDefect))) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ hlog_div_sqrt
      filter_upwards [hC, Filter.eventually_ge_atTop 1] with n hnC hn1
      have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
      have hlogn : 0 ≤ Real.log (n : ℝ) := Real.log_natCast_nonneg n
      rw [Real.norm_eq_abs, Real.norm_eq_abs] at hnC
      rw [Real.norm_eq_abs]
      rw [abs_of_nonneg (by positivity : 0 ≤ Real.sqrt (n : ℝ) * Real.log (n : ℝ))] at hnC
      have hrew : ((1 / (n : ℝ)) * (∑ p ∈ Nat.primesLE n, ((n / p : ℕ) : ℝ) * Real.log (p : ℝ)) -
          Real.log (n : ℝ)) - (-(1 + ArithmeticFunction.primePowerLogDefect)) =
          (1 / (n : ℝ)) * ((∑ p ∈ Nat.primesLE n, ((n / p : ℕ) : ℝ) * Real.log (p : ℝ)) -
            ((n : ℝ) * Real.log (n : ℝ) -
              (1 + ArithmeticFunction.primePowerLogDefect) * (n : ℝ))) := by
        have : (n : ℝ) ≠ 0 := hn0.ne'; field_simp; ring
      rw [hrew, abs_mul, abs_of_pos (by positivity : 0 < 1 / (n : ℝ))]
      calc (1 / (n : ℝ)) * |(∑ p ∈ Nat.primesLE n, ((n / p : ℕ) : ℝ) * Real.log (p : ℝ)) -
              ((n : ℝ) * Real.log (n : ℝ) -
                (1 + ArithmeticFunction.primePowerLogDefect) * (n : ℝ))|
          ≤ (1 / (n : ℝ)) * (C * (Real.sqrt (n : ℝ) * Real.log (n : ℝ))) :=
            mul_le_mul_of_nonneg_left hnC (by positivity)
        _ = C * (Real.log (n : ℝ) / Real.sqrt (n : ℝ)) := by
            have hsq0 : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn0).ne'
            field_simp [hn0.ne', hsq0]
            rw [Real.sq_sqrt hn0.le]; ring
    have hadd := hdiff0.add
      (tendsto_const_nhds (x := -(1 + ArithmeticFunction.primePowerLogDefect)))
    rw [zero_add] at hadd
    exact hadd.congr fun n ↦ by ring
  have hsub : Tendsto (fun n : ℕ ↦
      (∑ p ∈ Nat.primesLE n, Real.log (p : ℝ) / (p : ℝ)) -
        (1 / (n : ℝ)) * (∑ p ∈ Nat.primesLE n, ((n / p : ℕ) : ℝ) * Real.log (p : ℝ)))
      atTop (𝓝 (mertensFirstConstant + 1 + ArithmeticFunction.primePowerLogDefect)) := by
    have h := h1.sub h2
    have heq : mertensFirstConstant - -(1 + ArithmeticFunction.primePowerLogDefect) =
        mertensFirstConstant + 1 + ArithmeticFunction.primePowerLogDefect := by ring
    rw [heq] at h
    exact h.congr fun n ↦ by ring
  have hlim := tendsto_nhds_unique hsub tendsto_diff_mertens_div_one_sub_gamma
  linarith

/-- **Asymptotic for `∑_{p ≤ n} ⌊n / p⌋ log p` in terms of `γ` and `mertensFirstConstant`**:
`∑_{p ≤ n} ⌊n / p⌋ log p = n log n + (γ + E - 1) n + O(√n log n)`. -/
theorem sum_primesLE_div_mul_log_sub_asymptotic :
    (fun n : ℕ ↦ (∑ p ∈ Nat.primesLE n, ((n / p : ℕ) : ℝ) * Real.log (p : ℝ)) -
      ((n : ℝ) * Real.log (n : ℝ) +
        (Real.eulerMascheroniConstant + mertensFirstConstant - 1) * (n : ℝ)))
      =O[atTop] (fun n : ℕ ↦ Real.sqrt (n : ℝ) * Real.log (n : ℝ)) := by
  have hconst : Real.eulerMascheroniConstant + mertensFirstConstant - 1 =
      -(1 + ArithmeticFunction.primePowerLogDefect) := by
    rw [mertensFirstConstant_eq_neg_eulerMascheroni_sub_primePowerLogDefect]; ring
  refine sum_primesLE_div_mul_log_asymptotic.congr' (Eventually.of_forall fun n ↦ ?_)
    EventuallyEq.rfl
  rw [hconst]; ring

end MertensFirstConstantValue

end EulerProduct
