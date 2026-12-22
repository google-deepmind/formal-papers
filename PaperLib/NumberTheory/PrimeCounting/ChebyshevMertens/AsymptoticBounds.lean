/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.NumberTheory.Chebyshev

import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Tactic.NormNum.Prime
import PaperLib.NumberTheory.EulerProduct.MertensProduct

/-!
# Chebyshev Factorial Identity, Non-Asymptotic Prime Bounds, and Mertens Asymptotics

This module proves prime-counting and Mertens estimates under standard Lean axioms, building on
Mathlib's `Chebyshev.theta`, `Chebyshev.psi`, `Nat.primeCounting`, `Nat.primesLE`, and
`Nat.factorization_factorial`, together with the explicit Euler-product and Meissel–Mertens
estimates from `PaperLib.NumberTheory.EulerProduct`.

## Main results

- `PaperLib.NumberTheory.PrimeCounting.ChebyshevMertens.log_factorial_eq_sum_chebyshevPsi`:
  Chebyshev's factorial identity $\log(n!) = \sum_{m=1}^{n} \psi(n/m)$.
- `PaperLib.NumberTheory.PrimeCounting.ChebyshevMertens.chebyshev_psi_twoSidedLinearBounds`:
  non-asymptotic linear bounds $c_1 x \le \theta(x) \le \psi(x) \le c_2 x$ for $x \ge 2$.
- `PaperLib.NumberTheory.PrimeCounting.ChebyshevMertens.primeCounting_twoSidedBounds`:
  non-asymptotic bounds $a x / \log x \le \pi(\lfloor x \rfloor) \le b x / \log x$ for $x \ge 2$.
- `PaperLib.NumberTheory.PrimeCounting.ChebyshevMertens.mertens_sumLogPrimeDiv_asymptotic`:
  $\sum_{p \le \lfloor x \rfloor} (\log p)/p - \log x = O(1)$ as $x \to \infty$.
- `PaperLib.NumberTheory.PrimeCounting.ChebyshevMertens.mertens_sumReciprocalPrime_logLog`:
  $\sum_{p \le \lfloor x \rfloor} 1/p - \log\log x = O(1)$ as $x \to \infty$.
- `PaperLib.NumberTheory.PrimeCounting.ChebyshevMertens.mertens_prodOneSubInvPrime_twoSidedBounds`
  and `PaperLib.NumberTheory.PrimeCounting.ChebyshevMertens.mertens_prodOneSubInvPrime_isTheta`:
  uniform two-sided bounds and $\Theta(1 / \log x)$ order of magnitude for Mertens's third product
  $\prod_{p \le \lfloor x \rfloor} (1 - 1/p)$.

## References

- T. M. Apostol, *Introduction to Analytic Number Theory*, Springer, 1976, Chapter 4
  (`doi:10.1007/978-1-4757-5579-4`).
- G. H. Hardy, E. M. Wright, D. R. Heath-Brown, and J. H. Silverman, *An Introduction to the
  Theory of Numbers*, 6th ed., Oxford University Press, 2008, Chapter XXII
  (`doi:10.1093/oso/9780199219858.001.0001`).
- H. L. Montgomery and R. C. Vaughan, *Multiplicative Number Theory I: Classical Theory*,
  Cambridge University Press, 2006, Chapter 2 (`doi:10.1017/cbo9780511618314`).
- J. B. Rosser and L. Schoenfeld, *Approximate formulas for some functions of prime numbers*,
  Illinois Journal of Mathematics **6** (1962), 64–94 (`doi:10.1215/ijm/1255631807`).
* William Verreault, *Almost sure upper bound for sums of random multiplicative functions and
  critical chaos*, arXiv:2608.21354 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter Finset
open scoped Asymptotics Nat Topology

namespace PaperLib.NumberTheory.PrimeCounting.ChebyshevMertens

/-! ### Section 1: Chebyshev's factorial identity -/

/-- Expansion of `Chebyshev.psi` as a sum of `Λ(n)` over `1 ≤ n ≤ ⌊x⌋₊`. -/
private lemma chebyshevPsi_eq_sum_Icc_one (x : ℝ) :
    Chebyshev.psi x = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n := by
  rw [Chebyshev.psi_eq_sum_Icc]
  refine (Finset.sum_subset (Finset.Icc_subset_Icc_left (Nat.zero_le 1)) fun n hn0 hn ↦ ?_).symm
  rw [Finset.mem_Icc] at hn0 hn
  obtain rfl : n = 0 := by omega
  exact ArithmeticFunction.map_zero

/-- The prime factors of $n!$ are precisely the primes $p \le n$. -/
private lemma primeFactors_factorial_eq_primesLE (n : ℕ) :
    (n !).primeFactors = Nat.primesLE n := by
  ext p
  simp only [Nat.mem_primeFactors, Nat.factorial_ne_zero, ne_eq, not_false_eq_true, and_true,
    Nat.primesLE_eq_filter_Icc_one, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨hp, hdvd⟩
    exact ⟨⟨hp.one_le, (Nat.Prime.dvd_factorial hp).mp hdvd⟩, hp⟩
  · rintro ⟨⟨_, hle⟩, hp⟩
    exact ⟨hp, (Nat.Prime.dvd_factorial hp).mpr hle⟩

/-- Expanding $\log(n!)$ using the prime factorization of $n!$ and Legendre's formula. -/
private lemma log_factorial_eq_sum_primesLE_legendre (n : ℕ) :
    Real.log (n !) =
      ∑ p ∈ Nat.primesLE n,
        ∑ k ∈ Finset.Ico 1 (Nat.log p n + 1), ((n / p ^ k : ℕ) : ℝ) * Real.log (p : ℝ) := by
  have hfac : ∏ p ∈ Nat.primesLE n, p ^ (n !).factorization p = n ! := by
    have h1 := Nat.prod_factorization_pow_eq_self (Nat.factorial_ne_zero n)
    rw [Finsupp.prod, Nat.support_factorization, primeFactors_factorial_eq_primesLE] at h1
    exact h1
  have hcast : ((n ! : ℕ) : ℝ) =
      ∏ p ∈ Nat.primesLE n, ((p : ℝ) ^ (n !).factorization p) := by
    calc ((n ! : ℕ) : ℝ) = ((∏ p ∈ Nat.primesLE n, p ^ (n !).factorization p : ℕ) : ℝ) := by
          rw [hfac]
      _ = ∏ p ∈ Nat.primesLE n, ((p : ℝ) ^ (n !).factorization p) := by
          push_cast
          rfl
  rw [hcast, Real.log_prod]
  · refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hp_prime : p.Prime := (Nat.mem_primesLE.mp hp).2
    rw [Real.log_pow, Nat.factorization_factorial hp_prime (Nat.lt_succ_self (Nat.log p n))]
    push_cast
    rw [Finset.sum_mul]
  · intro p hp
    have hp_prime : p.Prime := (Nat.mem_primesLE.mp hp).2
    exact pow_ne_zero _ (Nat.cast_ne_zero.mpr hp_prime.ne_zero)

/-- Matching the prime-power sum over $p \le n$ and $1 \le k \le \lfloor \log_p n \rfloor$ with
the weighted von Mangoldt sum $\sum_{d=1}^{n} \lfloor n/d \rfloor \Lambda(d)$. -/
private lemma sum_primesLE_legendre_eq_sum_div_mul_vonMangoldt (n : ℕ) :
    ∑ p ∈ Nat.primesLE n,
        ∑ k ∈ Finset.Ico 1 (Nat.log p n + 1), ((n / p ^ k : ℕ) : ℝ) * Real.log (p : ℝ) =
      ∑ d ∈ Finset.Icc 1 n, ((n / d : ℕ) : ℝ) * ArithmeticFunction.vonMangoldt d := by
  -- Step 1: Flatten the nested sum over `(p, k)` into a sigma sum and restrict the RHS to prime
  -- powers.
  have hsig :
      ∑ p ∈ Nat.primesLE n,
          ∑ k ∈ Finset.Ico 1 (Nat.log p n + 1), ((n / p ^ k : ℕ) : ℝ) * Real.log (p : ℝ) =
        ∑ pk ∈ (Nat.primesLE n).sigma (fun p ↦ Finset.Ico 1 (Nat.log p n + 1)),
          ((n / pk.1 ^ pk.2 : ℕ) : ℝ) * Real.log (pk.1 : ℝ) :=
    Finset.sum_sigma' (Nat.primesLE n) (fun p ↦ Finset.Ico 1 (Nat.log p n + 1))
      (fun p k ↦ ((n / p ^ k : ℕ) : ℝ) * Real.log (p : ℝ))
  rw [hsig]
  have hfilter :
      ∑ d ∈ Finset.Icc 1 n, ((n / d : ℕ) : ℝ) * ArithmeticFunction.vonMangoldt d =
        ∑ d ∈ (Finset.Icc 1 n).filter IsPrimePow,
          ((n / d : ℕ) : ℝ) * ArithmeticFunction.vonMangoldt d := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    by_cases hd : IsPrimePow d
    · simp only [hd, ↓reduceIte]
    · have hzero : ArithmeticFunction.vonMangoldt d = 0 :=
        (ArithmeticFunction.vonMangoldt_eq_zero_iff).mpr hd
      simp only [hd, ↓reduceIte, hzero, mul_zero]
  rw [hfilter]
  -- Step 2: Biject `(p, k)` with `d = p^k` via `minFac` and `factorization`.
  refine Finset.sum_nbij' (fun pk ↦ pk.1 ^ pk.2)
    (fun d ↦ ⟨d.minFac, d.factorization d.minFac⟩) ?_ ?_ ?_ ?_ ?_
  · intro pk hpk
    simp only [Finset.mem_sigma, Nat.mem_primesLE, Finset.mem_Ico] at hpk
    rcases hpk with ⟨⟨hpn, hp_prime⟩, ⟨hk1, hkle⟩⟩
    have hn0 : n ≠ 0 := by
      have hp2 := hp_prime.two_le
      omega
    have hlog : pk.2 ≤ Nat.log pk.1 n := Nat.lt_succ_iff.mp hkle
    have hpow_le : pk.1 ^ pk.2 ≤ n := Nat.pow_le_of_le_log hn0 hlog
    have hpow_pos : 1 ≤ pk.1 ^ pk.2 := Nat.one_le_pow pk.2 pk.1 hp_prime.pos
    simp only [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hpow_pos, hpow_le⟩, hp_prime.isPrimePow.pow (by omega)⟩
  · intro d hd
    simp only [Finset.mem_filter, Finset.mem_Icc] at hd
    rcases hd with ⟨⟨hd1, hdn⟩, hpp⟩
    rcases (isPrimePow_nat_iff d).mp hpp with ⟨p, k, hp, hk, rfl⟩
    have hmin : (p ^ k).minFac = p := hp.pow_minFac (by omega)
    have hfac : (p ^ k).factorization p = k := by
      rw [hp.factorization_pow, Finsupp.single_eq_same]
    have hp_le : p ≤ n := le_trans (Nat.le_self_pow (by omega : k ≠ 0) p) hdn
    have hk_le : k ≤ Nat.log p n := Nat.le_log_of_pow_le hp.one_lt hdn
    simp only [Finset.mem_sigma, Nat.mem_primesLE, Finset.mem_Ico, hmin, hfac]
    exact ⟨⟨hp_le, hp⟩, ⟨hk, Nat.lt_succ_of_le hk_le⟩⟩
  · intro pk hpk
    simp only [Finset.mem_sigma, Nat.mem_primesLE, Finset.mem_Ico] at hpk
    rcases hpk with ⟨⟨_, hp_prime⟩, ⟨hk1, _⟩⟩
    have hmin : (pk.1 ^ pk.2).minFac = pk.1 := hp_prime.pow_minFac (by omega)
    have hfac : (pk.1 ^ pk.2).factorization pk.1 = pk.2 := by
      rw [hp_prime.factorization_pow, Finsupp.single_eq_same]
    refine Sigma.ext hmin ?_
    rw [hmin, hfac]
  · intro d hd
    simp only [Finset.mem_filter, Finset.mem_Icc] at hd
    rcases (isPrimePow_nat_iff d).mp hd.2 with ⟨p, k, hp, hk, rfl⟩
    have hmin : (p ^ k).minFac = p := hp.pow_minFac (by omega)
    have hfac : (p ^ k).factorization p = k := by
      rw [hp.factorization_pow, Finsupp.single_eq_same]
    dsimp only
    rw [hmin, hfac]
  · intro pk hpk
    simp only [Finset.mem_sigma, Nat.mem_primesLE, Finset.mem_Ico] at hpk
    rcases hpk with ⟨⟨_, hp_prime⟩, ⟨hk1, _⟩⟩
    rw [ArithmeticFunction.vonMangoldt_apply_pow (by omega : pk.2 ≠ 0),
      ArithmeticFunction.vonMangoldt_apply_prime hp_prime]

/-- Counting pairs $(d, m)$ with $d m \le n$ in both orders relates the weighted von Mangoldt sum
to the Chebyshev $\psi$ sum $\sum_{m=1}^{n} \psi(n/m)$. -/
private lemma sum_div_mul_vonMangoldt_eq_sum_chebyshevPsi (n : ℕ) :
    ∑ d ∈ Finset.Icc 1 n, ((n / d : ℕ) : ℝ) * ArithmeticFunction.vonMangoldt d =
      ∑ m ∈ Finset.Icc 1 n, Chebyshev.psi ((n : ℝ) / m) := by
  let S : Finset (ℕ × ℕ) := (Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter (fun dm ↦ dm.1 * dm.2 ≤ n)
  -- Step 1: Sum `Λ(dm.1)` over `S` by fixing `d = dm.1` first.
  have hLHS :
      ∑ dm ∈ S, ArithmeticFunction.vonMangoldt dm.1 =
        ∑ d ∈ Finset.Icc 1 n, ((n / d : ℕ) : ℝ) * ArithmeticFunction.vonMangoldt d := by
    rw [Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    have hdpos : 0 < d := hd1
    have hfilt :
        (Finset.Icc 1 n).filter (fun m ↦ d * m ≤ n) = Finset.Icc 1 (n / d) := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨hm1, _⟩, hdm⟩
        exact ⟨hm1, (Nat.le_div_iff_mul_le hdpos).mpr (by rwa [mul_comm])⟩
      · rintro ⟨hm1, hmd⟩
        have hdm : d * m ≤ n := by
          rw [mul_comm]
          exact (Nat.le_div_iff_mul_le hdpos).mp hmd
        have hmn : m ≤ n := le_trans (Nat.le_mul_of_pos_left m hdpos) hdm
        exact ⟨⟨hm1, hmn⟩, hdm⟩
    rw [← Finset.sum_filter, hfilt]
    dsimp only
    rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel]
  -- Step 2: Sum `Λ(dm.1)` over `S` by fixing `m = dm.2` first.
  have hRHS :
      ∑ dm ∈ S, ArithmeticFunction.vonMangoldt dm.1 =
        ∑ m ∈ Finset.Icc 1 n, Chebyshev.psi ((n : ℝ) / m) := by
    rw [Finset.sum_filter, Finset.sum_product_right]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hmpos : 0 < m := hm1
    have hfilt :
        (Finset.Icc 1 n).filter (fun d ↦ d * m ≤ n) = Finset.Icc 1 (n / m) := by
      ext d
      simp only [Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨hd1, _⟩, hdm⟩
        exact ⟨hd1, (Nat.le_div_iff_mul_le hmpos).mpr hdm⟩
      · rintro ⟨hd1, hdm⟩
        have hmul : d * m ≤ n := (Nat.le_div_iff_mul_le hmpos).mp hdm
        have hdn : d ≤ n := le_trans (Nat.le_mul_of_pos_right d hmpos) hmul
        exact ⟨⟨hd1, hdn⟩, hmul⟩
    have hfloor : ⌊(n : ℝ) / (m : ℝ)⌋₊ = n / m := Nat.floor_div_eq_div n m
    rw [← Finset.sum_filter, hfilt, chebyshevPsi_eq_sum_Icc_one, hfloor]
  rw [← hLHS, hRHS]

/-- Chebyshev's factorial identity: $\log(n!) = \sum_{m=1}^{n} \psi(n/m)$ for every
$n \in \mathbb{N}$. -/
theorem log_factorial_eq_sum_chebyshevPsi (n : ℕ) :
    Real.log (n !) = ∑ m ∈ Finset.Icc 1 n, Chebyshev.psi ((n : ℝ) / m) := by
  rw [log_factorial_eq_sum_primesLE_legendre, sum_primesLE_legendre_eq_sum_div_mul_vonMangoldt,
    sum_div_mul_vonMangoldt_eq_sum_chebyshevPsi]

/-! ### Section 2: Non-asymptotic two-sided Chebyshev and prime-counting bounds -/

/-- Elementary bound $\frac{1}{2} \le \log 2$. -/
private lemma half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
  linarith

/-- Elementary bound $\log 2 \le 1$. -/
private lemma log_two_le_one : Real.log 2 ≤ 1 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  linarith

/-- For $x \ge 2^{20}$, $\log(x + 2) \le \frac{1}{16} x$. -/
private lemma log_add_two_le_div_sixteen {x : ℝ} (hx : (2 : ℝ) ^ 20 ≤ x) :
    Real.log (x + 2) ≤ (1 / 16 : ℝ) * x := by
  have hxpos : 0 < x + 2 := by linarith [show (0 : ℝ) < (2 : ℝ) ^ 20 by norm_num]
  have hdiv : Real.log ((x + 2) / 32) ≤ (x + 2) / 32 - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have hlog32 : Real.log 32 = 5 * Real.log 2 := by
    have h32 : (32 : ℝ) = (2 : ℝ) ^ (5 : ℕ) := by norm_num
    rw [h32, Real.log_pow]
    norm_num
  have hsplit : Real.log ((x + 2) / 32) = Real.log (x + 2) - Real.log 32 :=
    Real.log_div hxpos.ne' (by norm_num)
  linarith [log_two_le_one]

/-- For $x \ge 2^{20}$, $2 \sqrt{x} \log x \le \frac{1}{4} x$. -/
private lemma two_mul_sqrt_mul_log_le_quarter {x : ℝ} (hx : (2 : ℝ) ^ 20 ≤ x) :
    2 * Real.sqrt x * Real.log x ≤ (1 / 4 : ℝ) * x := by
  have hxpos : 0 < x := by linarith [show (0 : ℝ) < (2 : ℝ) ^ 20 by norm_num]
  set u := Real.sqrt x
  have hu_pos : 0 < u := Real.sqrt_pos.mpr hxpos
  have hu_sq : u * u = x := Real.mul_self_sqrt hxpos.le
  have hu_ge : (1024 : ℝ) ≤ u := by
    have h1 : Real.sqrt ((1024 : ℝ) ^ 2) ≤ Real.sqrt x :=
      Real.sqrt_le_sqrt (by linarith [show (2 : ℝ) ^ 20 = (1024 : ℝ) ^ 2 by norm_num])
    rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1024)] at h1
  set v := Real.sqrt u
  have hv_pos : 0 < v := Real.sqrt_pos.mpr hu_pos
  have hv_sq : v * v = u := Real.mul_self_sqrt hu_pos.le
  have hlogx : Real.log x = 4 * Real.log v := by
    calc Real.log x = Real.log (u * u) := by rw [hu_sq]
      _ = 2 * Real.log u := by rw [Real.log_mul hu_pos.ne' hu_pos.ne']; ring
      _ = 2 * Real.log (v * v) := by rw [hv_sq]
      _ = 4 * Real.log v := by rw [Real.log_mul hv_pos.ne' hv_pos.ne']; ring
  have hlogv : Real.log v ≤ v := by
    linarith [Real.log_le_sub_one_of_pos hv_pos]
  have hstep1 : 2 * u * Real.log x ≤ 8 * u * v := by
    rw [hlogx]
    nlinarith
  have hstep2 : 32 * (u * v) ≤ x := by
    have hprod : v * (u * v) = x := by
      calc v * (u * v) = u * (v * v) := by ring
        _ = u * u := by rw [hv_sq]
        _ = x := hu_sq
    nlinarith [mul_pos hu_pos hv_pos]
  linarith

/-- Explicit lower bound $\theta(x) \ge \frac{1}{8} x$ for all $x \ge 2^{20}$. -/
private lemma chebyshevTheta_ge_eighth_of_large {x : ℝ} (hx : (2 : ℝ) ^ 20 ≤ x) :
    (1 / 8 : ℝ) * x ≤ Chebyshev.theta x := by
  have hx1 : 1 ≤ x := by linarith [show (1 : ℝ) ≤ (2 : ℝ) ^ 20 by norm_num]
  have hge := Chebyshev.theta_ge' hx1
  have hlog2 := half_le_log_two
  have h1 : (x - 1) * (1 / 2 : ℝ) ≤ (x - 1) * Real.log 2 :=
    mul_le_mul_of_nonneg_left hlog2 (by linarith)
  have h2 := log_add_two_le_div_sixteen hx
  have h3 := two_mul_sqrt_mul_log_le_quarter hx
  linarith

/-- Evaluation of `Chebyshev.theta` at $x = 2$. -/
private lemma chebyshevTheta_two_eq : Chebyshev.theta 2 = Real.log 2 := by
  rw [Chebyshev.theta_eq_sum_primesLE]
  have hfloor : ⌊(2 : ℝ)⌋₊ = 2 := by norm_num
  rw [hfloor]
  have hset : Nat.primesLE 2 = {2} := by
    ext p
    simp only [Nat.primesLE_eq_filter_Icc_one, Finset.mem_filter, Finset.mem_Icc,
      Finset.mem_singleton]
    constructor
    · rintro ⟨⟨_, hle⟩, hp⟩
      have h2 := hp.two_le
      omega
    · rintro rfl
      exact ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩
  rw [hset, Finset.sum_singleton]
  norm_num

/-- Non-asymptotic two-sided linear Chebyshev bounds: there exist positive constants $c_1, c_2 > 0$
such that $c_1 x \le \theta(x) \le \psi(x) \le c_2 x$ for all $x \ge 2$. -/
theorem chebyshev_psi_twoSidedLinearBounds :
    ∃ c₁ > (0 : ℝ), ∃ c₂ > (0 : ℝ), ∀ x : ℝ, 2 ≤ x →
      c₁ * x ≤ Chebyshev.theta x ∧
      Chebyshev.theta x ≤ Chebyshev.psi x ∧
      Chebyshev.psi x ≤ c₂ * x := by
  refine ⟨Real.log 2 / (2 : ℝ) ^ 20, by positivity, Real.log 4 + 4, by positivity, fun x hx ↦ ?_⟩
  refine ⟨?_, Chebyshev.theta_le_psi x, Chebyshev.psi_le_const_mul_self (by linarith)⟩
  by_cases hlarge : (2 : ℝ) ^ 20 ≤ x
  · have h8 := chebyshevTheta_ge_eighth_of_large hlarge
    have hc : Real.log 2 / (2 : ℝ) ^ 20 ≤ 1 / 8 := by
      have hlog : Real.log 2 ≤ 1 := log_two_le_one
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ 20)]
      linarith
    have hmul : (Real.log 2 / (2 : ℝ) ^ 20) * x ≤ (1 / 8 : ℝ) * x :=
      mul_le_mul_of_nonneg_right hc (by linarith)
    linarith
  · push Not at hlarge
    have hmono : Chebyshev.theta 2 ≤ Chebyshev.theta x := Chebyshev.theta_mono hx
    rw [chebyshevTheta_two_eq] at hmono
    have hdiv : (Real.log 2 / (2 : ℝ) ^ 20) * x ≤ Real.log 2 := by
      have h1 : x / (2 : ℝ) ^ 20 ≤ 1 := by
        rw [div_le_one (by positivity : (0 : ℝ) < (2 : ℝ) ^ 20)]
        exact hlarge.le
      calc (Real.log 2 / (2 : ℝ) ^ 20) * x = Real.log 2 * (x / (2 : ℝ) ^ 20) := by ring
        _ ≤ Real.log 2 * 1 :=
          mul_le_mul_of_nonneg_left h1 (Real.log_nonneg (by norm_num))
        _ = Real.log 2 := mul_one _
    linarith

/-- Non-asymptotic Chebyshev two-sided bounds on the prime-counting function: there exist positive
constants $a, b > 0$ such that $a x / \log x \le \pi(\lfloor x \rfloor) \le b x / \log x$ for all
$x \ge 2$. -/
theorem primeCounting_twoSidedBounds :
    ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∀ x : ℝ, 2 ≤ x →
      a * x / Real.log x ≤ (Nat.primeCounting ⌊x⌋₊ : ℝ) ∧
      (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ b * x / Real.log x := by
  obtain ⟨c₁, hc₁, _, _, hcheb⟩ := chebyshev_psi_twoSidedLinearBounds
  refine ⟨c₁, hc₁, 2 * Real.log 4 + 2, by positivity, fun x hx ↦ ?_⟩
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hxpos : 0 < x := by linarith
  constructor
  · have hlow := (hcheb x hx).1
    have hpi := Chebyshev.theta_le_pi_mul_log' x
    rw [div_le_iff₀ hlogx_pos]
    exact le_trans hlow hpi
  · have hpi_up := Chebyshev.pi_le_log4_mul_div (by linarith : (1 : ℝ) < x)
    have hsqrt_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hxpos
    have hlog_sqrt : Real.log (Real.sqrt x) = Real.log x / 2 := by
      rw [Real.log_sqrt hxpos.le]
    have hterm1 : Real.log 4 * x / Real.log (Real.sqrt x) = 2 * Real.log 4 * x / Real.log x := by
      rw [hlog_sqrt]
      field_simp [hlogx_pos.ne']
    have hterm2 : Real.sqrt x ≤ 2 * x / Real.log x := by
      rw [le_div_iff₀ hlogx_pos]
      have hlog_le : Real.log x ≤ 2 * Real.sqrt x := by
        have h1 : Real.log (Real.sqrt x) ≤ Real.sqrt x - 1 :=
          Real.log_le_sub_one_of_pos hsqrt_pos
        linarith [hlog_sqrt]
      calc Real.sqrt x * Real.log x ≤ Real.sqrt x * (2 * Real.sqrt x) :=
            mul_le_mul_of_nonneg_left hlog_le hsqrt_pos.le
        _ = 2 * (Real.sqrt x * Real.sqrt x) := by ring
        _ = 2 * x := by rw [Real.mul_self_sqrt hxpos.le]
    have hsum :
        2 * Real.log 4 * x / Real.log x + 2 * x / Real.log x =
          (2 * Real.log 4 + 2) * x / Real.log x := by
      ring
    linarith

/-! ### Section 3: Asymptotic and uniform-order Mertens theorems -/

/-- Asymptotic form of Mertens's first theorem:
$\sum_{p \le \lfloor x \rfloor} \frac{\log p}{p} - \log x = O(1)$ as $x \to \infty$. -/
theorem mertens_sumLogPrimeDiv_asymptotic :
    (fun x : ℝ ↦ (∑ p ∈ Nat.primesLE ⌊x⌋₊, Real.log (p : ℝ) / (p : ℝ)) - Real.log x)
      =O[Filter.atTop] fun _ ↦ (1 : ℝ) := by
  refine Asymptotics.IsBigO.of_bound 7 ?_
  filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with x hx
  simpa [Real.norm_eq_abs] using EulerProduct.abs_sum_primesLE_log_div_sub_log_le hx

/-- Asymptotic form of Mertens's second theorem:
$\sum_{p \le \lfloor x \rfloor} \frac{1}{p} - \log\log x = O(1)$ as $x \to \infty$. -/
theorem mertens_sumReciprocalPrime_logLog :
    (fun x : ℝ ↦ (∑ p ∈ Nat.primesLE ⌊x⌋₊, (1 : ℝ) / (p : ℝ)) - Real.log (Real.log x))
      =O[Filter.atTop] fun _ ↦ (1 : ℝ) := by
  set B := EulerProduct.meisselMertensConstant
  refine Asymptotics.IsBigO.of_bound (15 / Real.log 2 + |B|) ?_
  filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with x hx
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_le : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx
  have hdiv_le : 15 / Real.log x ≤ 15 / Real.log 2 :=
    div_le_div_of_nonneg_left (by norm_num) hlog2_pos hlog_le
  have hexp :
      |(∑ p ∈ Nat.primesLE ⌊x⌋₊, (1 : ℝ) / (p : ℝ)) - Real.log (Real.log x) - B| ≤
        15 / Real.log x := by
    simpa [EulerProduct.mertensSecondSum_eq] using
      EulerProduct.abs_mertensSecondSum_sub_log_log_sub_meisselMertensConstant_le hx
  have htri :
      |(∑ p ∈ Nat.primesLE ⌊x⌋₊, (1 : ℝ) / (p : ℝ)) - Real.log (Real.log x)| ≤
        |(∑ p ∈ Nat.primesLE ⌊x⌋₊, (1 : ℝ) / (p : ℝ)) - Real.log (Real.log x) - B| + |B| := by
    calc |(∑ p ∈ Nat.primesLE ⌊x⌋₊, (1 : ℝ) / (p : ℝ)) - Real.log (Real.log x)|
        = |((∑ p ∈ Nat.primesLE ⌊x⌋₊, (1 : ℝ) / (p : ℝ)) - Real.log (Real.log x) - B) + B| := by
          rw [sub_add_cancel]
      _ ≤ |(∑ p ∈ Nat.primesLE ⌊x⌋₊, (1 : ℝ) / (p : ℝ)) - Real.log (Real.log x) - B| + |B| :=
          abs_add_le _ _
  simp only [Real.norm_eq_abs, abs_one, mul_one]
  linarith

/-- Positivity of the finite Euler product $\prod_{p \le n} (1 - 1/p)$. -/
private lemma prod_primesLE_one_sub_inv_pos (n : ℕ) :
    0 < ∏ p ∈ Nat.primesLE n, (1 - 1 / (p : ℝ)) := by
  refine Finset.prod_pos fun p hp ↦ ?_
  have hp_prime : p.Prime := (Nat.mem_primesLE.mp hp).2
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.two_le
  have hlt : (1 : ℝ) / (p : ℝ) < 1 := by
    rw [div_lt_one (by linarith)]
    linarith
  linarith

/-- Antitonicity of $n \mapsto \prod_{p \le n} (1 - 1/p)$. -/
private lemma prod_primesLE_one_sub_inv_anti {m n : ℕ} (hmn : m ≤ n) :
    ∏ p ∈ Nat.primesLE n, (1 - 1 / (p : ℝ)) ≤ ∏ p ∈ Nat.primesLE m, (1 - 1 / (p : ℝ)) := by
  have hsub : Nat.primesLE m ⊆ Nat.primesLE n := Nat.primesLE_mono hmn
  rw [← Finset.prod_sdiff hsub]
  have hpos : 0 ≤ ∏ p ∈ Nat.primesLE m, (1 - 1 / (p : ℝ)) := (prod_primesLE_one_sub_inv_pos m).le
  have hle1 : ∏ p ∈ Nat.primesLE n \ Nat.primesLE m, (1 - 1 / (p : ℝ)) ≤ 1 := by
    refine Finset.prod_le_one₀ (fun p hp ↦ ?_) (fun p hp ↦ ?_)
    · have hp_prime : p.Prime := (Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hp).1).2
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.two_le
      have hlt : (1 : ℝ) / (p : ℝ) ≤ 1 := by
        rw [div_le_one (by linarith)]
        linarith
      linarith
    · have hp_prime : p.Prime := (Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hp).1).2
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.pos
      have hdiv_pos : 0 ≤ (1 : ℝ) / (p : ℝ) := by positivity
      linarith
  calc (∏ p ∈ Nat.primesLE n \ Nat.primesLE m, (1 - 1 / (p : ℝ))) *
          (∏ p ∈ Nat.primesLE m, (1 - 1 / (p : ℝ)))
      ≤ 1 * ∏ p ∈ Nat.primesLE m, (1 - 1 / (p : ℝ)) := mul_le_mul_of_nonneg_right hle1 hpos
    _ = ∏ p ∈ Nat.primesLE m, (1 - 1 / (p : ℝ)) := one_mul _

/-- Non-asymptotic two-sided bounds for Mertens's third product: there exist $a, b > 0$ such that
$a / \log x \le \prod_{p \le \lfloor x \rfloor} (1 - 1/p) \le b / \log x$ for all $x \ge 2$. -/
theorem mertens_prodOneSubInvPrime_twoSidedBounds :
    ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∀ x : ℝ, 2 ≤ x →
      a / Real.log x ≤ (∏ p ∈ Nat.primesLE ⌊x⌋₊, (1 - 1 / (p : ℝ))) ∧
      (∏ p ∈ Nat.primesLE ⌊x⌋₊, (1 - 1 / (p : ℝ))) ≤ b / Real.log x := by
  -- Step 1: Set `L = exp(-γ)`, cutoff `X₀ = max 2 (exp (2C / L))`, and `m₀ = P(X₀)`.
  obtain ⟨C, hCpos, hbound⟩ := EulerProduct.exists_abs_prod_prime_one_sub_one_div_mul_log_sub_le
  set L := Real.exp (-Real.eulerMascheroniConstant)
  have hLpos : 0 < L := Real.exp_pos _
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set X₀ := max (2 : ℝ) (Real.exp (2 * C / L))
  set m₀ := ∏ p ∈ Nat.primesLE ⌊X₀⌋₊, (1 - 1 / (p : ℝ))
  have hm₀_pos : 0 < m₀ := prod_primesLE_one_sub_inv_pos ⌊X₀⌋₊
  refine ⟨min (L / 2) (m₀ * Real.log 2), lt_min (by positivity) (by positivity),
    L + C / Real.log 2, by positivity, fun x hx ↦ ?_⟩
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hlog_ge : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx
  have hbx : |(∏ p ∈ Nat.primesLE ⌊x⌋₊, (1 - 1 / (p : ℝ))) * Real.log x - L| ≤ C / Real.log x := by
    simpa only [← Nat.primesLE_eq_filter_Icc_one] using hbound x hx
  -- Step 2: Prove the lower bound by splitting at `X₀`, using the asymptotic error for `x ≥ X₀`
  -- and antitonicity of the finite product for `2 ≤ x < X₀`.
  constructor
  · rw [div_le_iff₀ hlogx_pos]
    by_cases hlarge : X₀ ≤ x
    · have hexp_le : Real.exp (2 * C / L) ≤ x := le_trans (le_max_right _ _) hlarge
      have hlogx_ge : 2 * C / L ≤ Real.log x := by
        rw [← Real.log_exp (2 * C / L)]
        exact Real.log_le_log (Real.exp_pos _) hexp_le
      have hCdiv : C / Real.log x ≤ L / 2 := by
        rw [div_le_iff₀ hlogx_pos]
        have h1 : 2 * C ≤ Real.log x * L := by
          have := (div_le_iff₀ hLpos).mp hlogx_ge
          linarith
        linarith
      have hsub : L - C / Real.log x ≤
          (∏ p ∈ Nat.primesLE ⌊x⌋₊, (1 - 1 / (p : ℝ))) * Real.log x := by
        linarith [(abs_le.mp hbx).1]
      exact le_trans (min_le_left _ _) (by linarith)
    · push Not at hlarge
      have hfloor_le : ⌊x⌋₊ ≤ ⌊X₀⌋₊ := Nat.floor_mono hlarge.le
      have hprod_ge : m₀ ≤ ∏ p ∈ Nat.primesLE ⌊x⌋₊, (1 - 1 / (p : ℝ)) :=
        prod_primesLE_one_sub_inv_anti hfloor_le
      have hmul : m₀ * Real.log 2 ≤ (∏ p ∈ Nat.primesLE ⌊x⌋₊, (1 - 1 / (p : ℝ))) * Real.log x :=
        mul_le_mul hprod_ge hlog_ge hlog2_pos.le (prod_primesLE_one_sub_inv_pos ⌊x⌋₊).le
      exact le_trans (min_le_right _ _) hmul
  -- Step 3: Prove the upper bound uniformly on `[2, ∞)` from `C / log x ≤ C / log 2`.
  · rw [le_div_iff₀ hlogx_pos]
    have hdiv_le : C / Real.log x ≤ C / Real.log 2 :=
      div_le_div_of_nonneg_left hCpos.le hlog2_pos hlog_ge
    have hadd : (∏ p ∈ Nat.primesLE ⌊x⌋₊, (1 - 1 / (p : ℝ))) * Real.log x ≤ L + C / Real.log x := by
      linarith [(abs_le.mp hbx).2]
    linarith

/-- Exact order of magnitude for Mertens's third product:
$\prod_{p \le \lfloor x \rfloor} (1 - 1/p) = \Theta(1 / \log x)$ as $x \to \infty$. -/
theorem mertens_prodOneSubInvPrime_isTheta :
    (fun x : ℝ ↦ ∏ p ∈ Nat.primesLE ⌊x⌋₊, (1 - 1 / (p : ℝ)))
      =Θ[Filter.atTop] fun x ↦ 1 / Real.log x := by
  obtain ⟨a, hapos, b, _, hbounds⟩ := mertens_prodOneSubInvPrime_twoSidedBounds
  refine ⟨?_, ?_⟩
  · refine Asymptotics.IsBigO.of_bound b ?_
    filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with x hx
    have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
    have hprod_pos : 0 ≤ ∏ p ∈ Nat.primesLE ⌊x⌋₊, (1 - 1 / (p : ℝ)) :=
      (prod_primesLE_one_sub_inv_pos ⌊x⌋₊).le
    rw [Real.norm_of_nonneg hprod_pos, Real.norm_of_nonneg (by positivity)]
    have hup := (hbounds x hx).2
    simpa [div_eq_mul_inv] using hup
  · refine Asymptotics.IsBigO.of_bound (1 / a) ?_
    filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with x hx
    have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
    have hprod_pos : 0 ≤ ∏ p ∈ Nat.primesLE ⌊x⌋₊, (1 - 1 / (p : ℝ)) :=
      (prod_primesLE_one_sub_inv_pos ⌊x⌋₊).le
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg hprod_pos]
    have hlow := (hbounds x hx).1
    have hmul : 1 / Real.log x ≤ (1 / a) * (∏ p ∈ Nat.primesLE ⌊x⌋₊, (1 - 1 / (p : ℝ))) := by
      rw [one_div_mul_eq_div, le_div_iff₀ hapos]
      linarith [show a * (1 / Real.log x) = a / Real.log x by ring]
    exact hmul

/-! ### Section 4: Private sanity examples -/

example : Chebyshev.theta 5 = Real.log 2 + Real.log 3 + Real.log 5 := by
  rw [Chebyshev.theta_eq_sum_primesLE]
  have hfloor : ⌊(5 : ℝ)⌋₊ = 5 := by norm_num
  rw [hfloor]
  have hset : Nat.primesLE 5 = {2, 3, 5} := by
    ext p
    simp only [Nat.primesLE_eq_filter_Icc_one, Finset.mem_filter, Finset.mem_Icc,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨_, hle⟩, hp⟩
      have h2 := hp.two_le
      interval_cases p
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact absurd hp (by norm_num)
      · exact Or.inr (Or.inr rfl)
    · rintro (rfl | rfl | rfl) <;> exact ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩
  rw [hset]
  simp only [Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3, 5} : Finset ℕ)),
    Finset.sum_insert (by decide : (3 : ℕ) ∉ ({5} : Finset ℕ)), Finset.sum_singleton]
  push_cast
  ring

example : Chebyshev.psi 4 = 2 * Real.log 2 + Real.log 3 := by
  rw [chebyshevPsi_eq_sum_Icc_one]
  have hfloor : ⌊(4 : ℝ)⌋₊ = 4 := by norm_num
  rw [hfloor]
  have hset : Finset.Icc 1 4 = {1, 2, 3, 4} := by decide
  rw [hset]
  simp only [Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3, 4} : Finset ℕ)),
    Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3, 4} : Finset ℕ)),
    Finset.sum_insert (by decide : (3 : ℕ) ∉ ({4} : Finset ℕ)), Finset.sum_singleton]
  have h1 : ArithmeticFunction.vonMangoldt 1 = 0 := ArithmeticFunction.vonMangoldt_apply_one
  have h2 : ArithmeticFunction.vonMangoldt 2 = Real.log 2 := by
    simpa using ArithmeticFunction.vonMangoldt_apply_prime (by norm_num : Nat.Prime 2)
  have h3 : ArithmeticFunction.vonMangoldt 3 = Real.log 3 := by
    simpa using ArithmeticFunction.vonMangoldt_apply_prime (by norm_num : Nat.Prime 3)
  have h4 : ArithmeticFunction.vonMangoldt 4 = Real.log 2 := by
    have h4eq : (4 : ℕ) = 2 ^ 2 := by norm_num
    rw [h4eq, ArithmeticFunction.vonMangoldt_apply_pow (by norm_num : 2 ≠ 0)]
    exact h2
  rw [h1, h2, h3, h4]
  ring

end PaperLib.NumberTheory.PrimeCounting.ChebyshevMertens
