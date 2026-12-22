module

public import PaperLib.Probability.Exchangeability.AsymptoticDensity
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.NumberTheory.Primorial

import PaperLib.NumberTheory.EulerProduct.MeisselMertens
import PaperLib.NumberTheory.EulerProduct.MertensProduct
import PaperLib.NumberTheory.Pretentious.Lipschitz
import PaperLib.NumberTheory.Sieve.ProgressionReciprocal
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.NumberTheory.ArithmeticFunction.Moebius

/-!
# The Sum-of-Proper-Divisors Function, Rough Numbers, and Divisor-Sum Divisibility

This module develops basic arithmetic properties of the sum-of-proper-divisors function
$s(n) = \sum_{d \mid n,\, d < n} d$, formulates the canonical Erdős--Granville--Pomerance--Spiro
(EGPS) conjecture on density-zero preimages of $s$, establishes an elementary Möbius-sieve upper
bound and zero-density limit for rough integers, and proves Pollack's unconditional upper bound on
the count of integers $n \le x$ whose divisor sum $\sigma_1(n)$ is not divisible by a modulus $q$.
All results are proved under standard Lean axioms.

## Main declarations

* `Nat.sumProperDivisors`: the sum-of-proper-divisors function $s(n) = \sum_{d \mid n,\, d < n} d$,
  together with its definitional, special-value, prime-power, positivity, classification,
  coprime-multiplicativity, multiplicative-shift, reciprocal-divisor, composite lower-bound,
  and average-order API (`Nat.sumProperDivisors_add_self`, `Nat.sumProperDivisors_eq_sigma_sub`,
  `Nat.sumProperDivisors_prime_pow`, `Nat.sumProperDivisors_eq_zero_iff`,
  `Nat.sumProperDivisors_pos_iff`, `Nat.perfect_iff_sumProperDivisors_eq`,
  `Nat.Coprime.sumProperDivisors_mul`, `Nat.sumProperDivisors_mul_prime_of_not_dvd`,
  `Nat.sumProperDivisors_div_self_eq_sum_inv`, `Nat.div_minFac_le_sumProperDivisors`,
  `Nat.sqrt_le_sumProperDivisors_of_not_prime`, `Nat.real_sqrt_le_sumProperDivisors_of_not_prime`,
  `Nat.sum_Icc_sumProperDivisors_div_le`).
* `Nat.ErdosGranvillePomeranceSpiroConjecture`: the Erdős--Granville--Pomerance--Spiro (1990)
  conjecture that $s^{-1}(A)$ has asymptotic density $0$ whenever $A \subseteq \mathbb{N}$ has
  asymptotic density $0$, together with the unconditional finiteness and zero-density property of
  every singleton fiber $s^{-1}(\{k\})$ with $k \neq 1$
  (`Nat.finite_preimage_sumProperDivisors_singleton`,
  `Nat.hasAsymptoticDensity_preimage_sumProperDivisors_singleton`).
* `Nat.filter_rough_Icc_eq_filter_prime_not_dvd`, `Nat.card_rough_Icc_le_mul_prod`,
  `Nat.cast_primorial_le_four_pow`, `Nat.tendsto_card_rough_div_zero`: elementary
  inclusion--exclusion upper bound via the primorial and Mertens' product limit showing that
  integers free of prime factors $\le k(x)$ have asymptotic density $0$ whenever $k(x) \to \infty$.
* `Nat.exists_card_not_dvd_sigma_le`: Pollack's uniform upper bound
  $\#\{1 \le n \le x \mid q \nmid \sigma_1(n)\} \le C\,x / (\log x)^{1/\varphi(q)}$ for all
  integers $q \ge 1$ and reals $x \ge 3$.

## References

* Kübra Benli, Cécile Dartyge, Charlotte Dombrowsky, Paul Pollack, Lola Thompson, *On the digits
  of the sum of proper divisors*, arXiv:2607.18981 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace Nat

open Finset Filter
open scoped Topology

/-! ### Sum of Proper Divisors -/

/-- The sum of proper divisors of a natural number $n$, defined by
$s(n) = \sum_{d \mid n,\, d < n} d$ (with $s(0) = s(1) = 0$). -/
@[expose] def sumProperDivisors (n : ℕ) : ℕ :=
  ∑ d ∈ n.properDivisors, d

/-- Definitional identity for `Nat.sumProperDivisors`. -/
theorem sumProperDivisors_def :
    sumProperDivisors = fun n : ℕ ↦ ∑ d ∈ n.properDivisors, d := by
  rfl

/-- Pointwise expansion of `Nat.sumProperDivisors` as a sum over `Nat.properDivisors`. -/
theorem sumProperDivisors_eq_sum_properDivisors (n : ℕ) :
    sumProperDivisors n = ∑ d ∈ n.properDivisors, d := by
  rfl

@[simp]
theorem sumProperDivisors_zero : sumProperDivisors 0 = 0 := by
  simp [sumProperDivisors]

@[simp]
theorem sumProperDivisors_one : sumProperDivisors 1 = 0 := by
  simp [sumProperDivisors]

@[simp]
theorem sumProperDivisors_prime {p : ℕ} (hp : p.Prime) : sumProperDivisors p = 1 := by
  simp [sumProperDivisors, hp.properDivisors]

/-- Concrete witness: $s(4) = 1 + 2 = 3$. -/
theorem sumProperDivisors_four : sumProperDivisors 4 = 3 := by
  rw [sumProperDivisors_eq_sum_properDivisors]
  decide

/-- Concrete perfect-number witness: $s(6) = 1 + 2 + 3 = 6$. -/
theorem sumProperDivisors_six : sumProperDivisors 6 = 6 := by
  rw [sumProperDivisors_eq_sum_properDivisors]
  decide

/-- For every positive integer $n \ge 1$, adding $n$ to its sum of proper divisors recovers the
sum-of-divisors function: $s(n) + n = \sigma_1(n)$. -/
theorem sumProperDivisors_add_self {n : ℕ} (hn : 1 ≤ n) :
    sumProperDivisors n + n = ArithmeticFunction.sigma 1 n := by
  rw [sumProperDivisors_eq_sum_properDivisors, ArithmeticFunction.sigma_one_apply]
  have hne : n ≠ 0 := by omega
  have hnotmem : n ∉ n.properDivisors := by simp [Nat.mem_properDivisors]
  rw [← Nat.insert_self_properDivisors hne, Finset.sum_insert hnotmem, add_comm]

/-- For every natural number $n$, $s(n) = \sigma_1(n) - n$ (using truncated subtraction in `ℕ`). -/
theorem sumProperDivisors_eq_sigma_sub (n : ℕ) :
    sumProperDivisors n = ArithmeticFunction.sigma 1 n - n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [← sumProperDivisors_add_self hn, Nat.add_sub_cancel]

/-- For every natural number $n$, $s(n) \le \sigma_1(n)$. -/
theorem sumProperDivisors_le_sigma (n : ℕ) :
    sumProperDivisors n ≤ ArithmeticFunction.sigma 1 n := by
  rw [sumProperDivisors_eq_sigma_sub]
  exact Nat.sub_le _ _

/-- Every integer $n \ge 2$ has at least one positive proper divisor (namely $1$), so $s(n) > 0$. -/
theorem sumProperDivisors_pos_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    0 < sumProperDivisors n := by
  rw [sumProperDivisors_eq_sum_properDivisors]
  have h1 : 1 ∈ n.properDivisors := Nat.mem_properDivisors.mpr ⟨one_dvd n, by omega⟩
  exact Nat.lt_of_lt_of_le Nat.zero_lt_one
    (Finset.single_le_sum (f := fun d ↦ d) (fun _ _ ↦ Nat.zero_le _) h1)

/-- For a prime `p` and exponent `e`,
`sumProperDivisors (p ^ e) = ∑ j ∈ Finset.range e, p ^ j`. -/
theorem sumProperDivisors_prime_pow {p e : ℕ} (hp : p.Prime) :
    sumProperDivisors (p ^ e) = ∑ j ∈ Finset.range e, p ^ j := by
  simp [sumProperDivisors_eq_sum_properDivisors, properDivisors_prime_pow hp]

/-- The sum of proper divisors vanishes if and only if `n = 0` or `n = 1`. -/
@[simp, grind =]
theorem sumProperDivisors_eq_zero_iff (n : ℕ) :
    sumProperDivisors n = 0 ↔ n = 0 ∨ n = 1 := by
  rcases le_or_gt n 1 with hle | hgt
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with rfl | rfl <;> simp
  · refine ⟨fun h ↦ ?_, ?_⟩
    · have h1mem : 1 ∈ n.properDivisors := one_mem_properDivisors_iff_one_lt.mpr hgt
      have h1le : 1 ≤ sumProperDivisors n := by
        rw [sumProperDivisors_eq_sum_properDivisors]
        exact Finset.single_le_sum (f := fun d ↦ d) (fun _ _ ↦ Nat.zero_le _) h1mem
      omega
    · rintro (rfl | rfl) <;> simp at hgt

/-- The sum of proper divisors is strictly positive if and only if `1 < n`. -/
@[simp, grind =]
theorem sumProperDivisors_pos_iff (n : ℕ) : 0 < sumProperDivisors n ↔ 1 < n := by
  rw [Nat.pos_iff_ne_zero, ne_eq, sumProperDivisors_eq_zero_iff]
  omega

/-- A nonzero natural number `n` is perfect if and only if `sumProperDivisors n = n`. -/
theorem perfect_iff_sumProperDivisors_eq {n : ℕ} (hn : n ≠ 0) :
    n.Perfect ↔ sumProperDivisors n = n := by
  rw [sumProperDivisors_eq_sum_properDivisors,
    perfect_iff_sum_properDivisors (Nat.pos_of_ne_zero hn)]

/-- For coprime `m` and `n`, `sumProperDivisors (m * n) = σ 1 m * σ 1 n - m * n`. -/
theorem Coprime.sumProperDivisors_mul {m n : ℕ} (h : m.Coprime n) :
    sumProperDivisors (m * n) =
      ArithmeticFunction.sigma 1 m * ArithmeticFunction.sigma 1 n - m * n := by
  rw [sumProperDivisors_eq_sigma_sub,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h]

/-- Multiplicative shift identity for $s$: if $p$ is prime and $p \nmid m$, then
$s(m p) = p\, s(m) + \sigma_1(m)$. -/
theorem sumProperDivisors_mul_prime_of_not_dvd {p m : ℕ} (hp : p.Prime) (hpm : ¬ p ∣ m) :
    sumProperDivisors (m * p) = p * sumProperDivisors m + ArithmeticFunction.sigma 1 m := by
  have hm_ne : m ≠ 0 := fun h ↦ hpm (h ▸ dvd_zero p)
  have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm_ne
  have hmp1 : 1 ≤ m * p := Nat.one_le_iff_ne_zero.mpr (mul_ne_zero hm_ne hp.ne_zero)
  have hcop : Nat.Coprime m p := (hp.coprime_iff_not_dvd.mpr hpm).symm
  have hsig_mp : ArithmeticFunction.sigma 1 (m * p) =
      ArithmeticFunction.sigma 1 m * ArithmeticFunction.sigma 1 p :=
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop
  have hsig_p : ArithmeticFunction.sigma 1 p = p + 1 := by
    rw [ArithmeticFunction.sigma_one_apply, hp.divisors,
      Finset.sum_pair hp.ne_one.symm, add_comm]
  have hadd_mp := sumProperDivisors_add_self hmp1
  have hadd_m := sumProperDivisors_add_self hm1
  have hkey : sumProperDivisors (m * p) + m * p =
      (p * sumProperDivisors m + ArithmeticFunction.sigma 1 m) + m * p := by
    calc sumProperDivisors (m * p) + m * p
        = ArithmeticFunction.sigma 1 (m * p) := hadd_mp
      _ = ArithmeticFunction.sigma 1 m * (p + 1) := by rw [hsig_mp, hsig_p]
      _ = p * ArithmeticFunction.sigma 1 m + ArithmeticFunction.sigma 1 m := by ring
      _ = p * (sumProperDivisors m + m) + ArithmeticFunction.sigma 1 m := by rw [hadd_m]
      _ = (p * sumProperDivisors m + ArithmeticFunction.sigma 1 m) + m * p := by ring
  exact Nat.add_right_cancel hkey

/-- Reciprocal divisor-sum representation: for every integer $n \ge 1$,
$$s(n) / n = \sum_{\substack{d \mid n \\ d > 1}} \frac{1}{d}.$$ -/
theorem sumProperDivisors_div_self_eq_sum_inv {n : ℕ} (hn : 1 ≤ n) :
    (sumProperDivisors n : ℝ) / (n : ℝ) = ∑ d ∈ n.divisors.filter (1 < ·), (d : ℝ)⁻¹ := by
  have hn_ne : n ≠ 0 := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [sumProperDivisors_eq_sum_properDivisors, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_bij (fun d _ ↦ n / d) ?_ ?_ ?_ ?_
  · intro d hd
    rcases Nat.mem_properDivisors.mp hd with ⟨hd_dvd, hd_lt⟩
    rw [Finset.mem_filter, Nat.mem_divisors]
    refine ⟨⟨Nat.div_dvd_of_dvd hd_dvd, hn_ne⟩, ?_⟩
    have hmul : d * (n / d) = n := Nat.mul_div_cancel' hd_dvd
    by_contra hle
    have hle1 : n / d ≤ 1 := by omega
    have : n ≤ d := by nlinarith
    omega
  · intro d₁ hd₁ d₂ hd₂ hEq
    have h1 := Nat.mul_div_cancel' (Nat.mem_properDivisors.mp hd₁).1
    have h2 := Nat.mul_div_cancel' (Nat.mem_properDivisors.mp hd₂).1
    have hd1_dvd := (Nat.mem_properDivisors.mp hd₁).1
    have hq_pos : 0 < n / d₁ :=
      Nat.div_pos (Nat.le_of_dvd hn hd1_dvd) (Nat.pos_of_dvd_of_pos hd1_dvd hn)
    exact Nat.eq_of_mul_eq_mul_right hq_pos (by rw [h1, hEq, h2])
  · intro e he
    rw [Finset.mem_filter, Nat.mem_divisors] at he
    rcases he with ⟨⟨he_dvd, _⟩, he_gt⟩
    exact ⟨n / e, Nat.mem_properDivisors.mpr ⟨Nat.div_dvd_of_dvd he_dvd, Nat.div_lt_self hn he_gt⟩,
      Nat.div_div_self he_dvd hn_ne⟩
  · intro d hd
    have hd_dvd := (Nat.mem_properDivisors.mp hd).1
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_dvd_of_pos hd_dvd hn)
    have hmul : (d : ℝ) * ((n / d : ℕ) : ℝ) = (n : ℝ) := by
      exact_mod_cast Nat.mul_div_cancel' hd_dvd
    rw [← hmul, div_mul_eq_div_div, div_self hd_pos.ne', one_div]

/-- For every integer $n \ge 2$, the largest proper divisor $n / p_{\min}(n)$ satisfies
$n / p_{\min}(n) \le s(n)$. -/
theorem div_minFac_le_sumProperDivisors {n : ℕ} (hn : 2 ≤ n) :
    n / n.minFac ≤ sumProperDivisors n := by
  have hp : n.minFac.Prime := Nat.minFac_prime (by omega)
  have hdvd : n.minFac ∣ n := Nat.minFac_dvd n
  have hmem : n / n.minFac ∈ n.properDivisors :=
    Nat.mem_properDivisors.mpr ⟨Nat.div_dvd_of_dvd hdvd, Nat.div_lt_self (by omega) hp.one_lt⟩
  rw [sumProperDivisors_eq_sum_properDivisors]
  exact Finset.single_le_sum (f := fun d ↦ d) (fun _ _ ↦ Nat.zero_le _) hmem

private lemma le_div_minFac_sq_of_not_prime {n : ℕ} (hn : 2 ≤ n) (hnp : ¬ n.Prime) :
    n ≤ (n / n.minFac) ^ 2 := by
  have hsq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
  have hmul : n.minFac * (n / n.minFac) = n := Nat.mul_div_cancel' (Nat.minFac_dvd n)
  have hp_pos : 0 < n.minFac := (Nat.minFac_prime (by omega)).pos
  have hp_le : n.minFac ≤ n / n.minFac :=
    Nat.le_of_mul_le_mul_left (by simpa [sq, hmul] using hsq) hp_pos
  calc n = n.minFac * (n / n.minFac) := hmul.symm
    _ ≤ (n / n.minFac) * (n / n.minFac) := Nat.mul_le_mul_right _ hp_le
    _ = (n / n.minFac) ^ 2 := (sq _).symm

/-- For every composite integer $n \ge 2$, $\lfloor \sqrt{n} \rfloor \le s(n)$. -/
theorem sqrt_le_sumProperDivisors_of_not_prime {n : ℕ} (hn : 2 ≤ n) (hnp : ¬ n.Prime) :
    n.sqrt ≤ sumProperDivisors n := by
  have h1 : n.sqrt ^ 2 ≤ (n / n.minFac) ^ 2 :=
    (Nat.sqrt_le' n).trans (le_div_minFac_sq_of_not_prime hn hnp)
  have hsqrt_le : n.sqrt ≤ n / n.minFac := (Nat.pow_le_pow_iff_left (by norm_num : 2 ≠ 0)).mp h1
  exact hsqrt_le.trans (div_minFac_le_sumProperDivisors hn)

/-- For every composite integer $n \ge 2$, $\sqrt{n} \le s(n)$ over `ℝ`. -/
theorem real_sqrt_le_sumProperDivisors_of_not_prime {n : ℕ} (hn : 2 ≤ n) (hnp : ¬ n.Prime) :
    Real.sqrt (n : ℝ) ≤ (sumProperDivisors n : ℝ) := by
  have hn_le_sq : (n : ℝ) ≤ ((n / n.minFac : ℕ) : ℝ) ^ 2 := by
    exact_mod_cast le_div_minFac_sq_of_not_prime hn hnp
  have h1 : Real.sqrt (n : ℝ) ≤ ((n / n.minFac : ℕ) : ℝ) :=
    (Real.sqrt_le_sqrt hn_le_sq).trans (by rw [Real.sqrt_sq (Nat.cast_nonneg _)])
  exact h1.trans (Nat.cast_le.mpr (div_minFac_le_sumProperDivisors hn))

private lemma card_Icc_dvd (N d : ℕ) (hd : 1 ≤ d) :
    ((Finset.Icc 1 N).filter (d ∣ ·)).card = N / d := by
  have hbij : (Finset.Icc 1 N).filter (d ∣ ·) = (Finset.Icc 1 (N / d)).image (d * ·) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨⟨hn1, hnN⟩, k, rfl⟩
      refine ⟨k, ⟨?_, (Nat.le_div_iff_mul_le hd).mpr (by rwa [mul_comm])⟩, rfl⟩
      by_contra hk0
      have : k = 0 := by omega
      subst this
      omega
    · rintro ⟨k, ⟨hk1, hkd⟩, rfl⟩
      refine ⟨⟨by nlinarith, ?_⟩, dvd_mul_right d k⟩
      have := (Nat.le_div_iff_mul_le hd).mp hkd
      linarith [mul_comm k d]
  rw [hbij, Finset.card_image_of_injective _ (mul_right_injective₀ (by omega : d ≠ 0))]
  simp [Nat.card_Icc]

private lemma sum_Icc_inv_sq_le_one (N : ℕ) :
    ∑ d ∈ Finset.Icc 2 N, (1 / (d : ℝ) ^ 2) ≤ 1 := by
  have hstep : ∀ d ∈ Finset.Icc 2 N,
      (1 / (d : ℝ) ^ 2) ≤ 1 / ((d - 1 : ℕ) : ℝ) - 1 / (d : ℝ) := by
    intro d hd
    have hd2 : 2 ≤ d := (Finset.mem_Icc.mp hd).1
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
    have hcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
      exact_mod_cast Nat.cast_sub (by omega : 1 ≤ d)
    rw [hcast]
    have hdm1 : (0 : ℝ) < (d : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2
      linarith
    have hsub : 1 / ((d : ℝ) - 1) - 1 / (d : ℝ) = 1 / (((d : ℝ) - 1) * (d : ℝ)) := by
      field_simp [hdm1.ne', hd_pos.ne']
      ring
    rw [hsub]
    exact one_div_le_one_div_of_le (by nlinarith) (by nlinarith)
  have htel : ∀ M : ℕ, ∑ d ∈ Finset.Icc 2 M, (1 / ((d - 1 : ℕ) : ℝ) - 1 / (d : ℝ)) ≤ 1 := by
    intro M
    rcases lt_or_ge M 2 with hM | hM
    · have hemp : Finset.Icc 2 M = ∅ := Finset.Icc_eq_empty (by omega)
      simp [hemp]
    · have hexact : ∀ k : ℕ, 2 ≤ k →
          ∑ d ∈ Finset.Icc 2 k, (1 / ((d - 1 : ℕ) : ℝ) - 1 / (d : ℝ)) = 1 - 1 / (k : ℝ) := by
        intro k hk
        induction k, hk using Nat.le_induction with
        | base => norm_num
        | succ j hj ihj =>
          rw [Finset.sum_Icc_succ_top (by omega), ihj]
          simp only [Nat.add_sub_cancel]
          ring
      rw [hexact M hM]
      have hpos : (0 : ℝ) ≤ 1 / (M : ℝ) := by positivity
      linarith
  exact (Finset.sum_le_sum hstep).trans (htel N)

/-- Elementary average-order upper bound for $s(n)/n$: for every real $x \ge 0$,
$$\sum_{1 \le n \le x} \frac{s(n)}{n} \le x.$$ -/
theorem sum_Icc_sumProperDivisors_div_le (x : ℝ) (hx : 0 ≤ x) :
    ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (sumProperDivisors n : ℝ) / (n : ℝ) ≤ x := by
  set N := ⌊x⌋₊
  have hN_le : (N : ℝ) ≤ x := Nat.floor_le hx
  have hrew : ∑ n ∈ Finset.Icc 1 N, (sumProperDivisors n : ℝ) / (n : ℝ) =
      ∑ n ∈ Finset.Icc 1 N, ∑ d ∈ Finset.Icc 2 N, if d ∣ n then (d : ℝ)⁻¹ else 0 := by
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hnN : n ≤ N := (Finset.mem_Icc.mp hn).2
    rw [sumProperDivisors_div_self_eq_sum_inv hn1, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc]
    exact ⟨fun ⟨⟨hd, _⟩, hd1⟩ ↦ ⟨⟨hd1, (Nat.le_of_dvd hn1 hd).trans hnN⟩, hd⟩,
      fun ⟨⟨hd2, _⟩, hd⟩ ↦ ⟨⟨hd, by omega⟩, by omega⟩⟩
  rw [hrew, Finset.sum_comm]
  have hswap : (∑ d ∈ Finset.Icc 2 N, ∑ n ∈ Finset.Icc 1 N, if d ∣ n then (d : ℝ)⁻¹ else 0) =
      ∑ d ∈ Finset.Icc 2 N, (d : ℝ)⁻¹ * ((N / d : ℕ) : ℝ) := by
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
      card_Icc_dvd N d (by have := (Finset.mem_Icc.mp hd).1; omega), mul_comm]
  rw [hswap]
  have hle : (∑ d ∈ Finset.Icc 2 N, (d : ℝ)⁻¹ * ((N / d : ℕ) : ℝ)) ≤
      x * ∑ d ∈ Finset.Icc 2 N, (1 / (d : ℝ) ^ 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun d hd ↦ ?_
    have hd_pos : (0 : ℝ) < (d : ℝ) := by
      have := (Finset.mem_Icc.mp hd).1
      exact_mod_cast (by omega : 0 < d)
    have hdiv : ((N / d : ℕ) : ℝ) ≤ x / (d : ℝ) := by
      rw [le_div_iff₀ hd_pos]
      have hmul : ((N / d : ℕ) : ℝ) * (d : ℝ) ≤ (N : ℝ) := by
        exact_mod_cast Nat.div_mul_le_self N d
      exact hmul.trans hN_le
    calc (d : ℝ)⁻¹ * ((N / d : ℕ) : ℝ)
        ≤ (d : ℝ)⁻¹ * (x / (d : ℝ)) := mul_le_mul_of_nonneg_left hdiv (by positivity)
      _ = x * (1 / (d : ℝ) ^ 2) := by field_simp [hd_pos.ne']
  exact hle.trans (by nlinarith [sum_Icc_inv_sq_le_one N])

/-! ### The Erdős–Granville–Pomerance–Spiro Conjecture -/

/-- The **Erdős--Granville--Pomerance--Spiro (EGPS) conjecture** (1990): if a set
$A \subseteq \mathbb{N}$ has asymptotic density $0$, then its preimage
$s^{-1}(A) = \{n \in \mathbb{N} \mid s(n) \in A\}$ under the sum-of-proper-divisors function $s$
also has asymptotic density $0$. -/
def ErdosGranvillePomeranceSpiroConjecture : Prop :=
  ∀ A : Set ℕ, ProbabilityTheory.HasAsymptoticDensity A 0 →
    ProbabilityTheory.HasAsymptoticDensity (sumProperDivisors ⁻¹' A) 0

/-- Definitional equality for `Nat.ErdosGranvillePomeranceSpiroConjecture`. -/
theorem erdosGranvillePomeranceSpiroConjecture_def :
    ErdosGranvillePomeranceSpiroConjecture =
      (∀ A : Set ℕ, ProbabilityTheory.HasAsymptoticDensity A 0 →
        ProbabilityTheory.HasAsymptoticDensity (sumProperDivisors ⁻¹' A) 0) := by
  rfl

/-- Characterization of `Nat.ErdosGranvillePomeranceSpiroConjecture`. -/
theorem erdosGranvillePomeranceSpiroConjecture_iff :
    ErdosGranvillePomeranceSpiroConjecture ↔
      ∀ A : Set ℕ, ProbabilityTheory.HasAsymptoticDensity A 0 →
        ProbabilityTheory.HasAsymptoticDensity (sumProperDivisors ⁻¹' A) 0 := by
  rfl

/-- Unconditional finiteness of singleton fibers: for every $k \neq 1$, the fiber
$s^{-1}(\{k\}) = \{n \in \mathbb{N} \mid s(n) = k\}$ is finite. -/
theorem finite_preimage_sumProperDivisors_singleton {k : ℕ} (hk : k ≠ 1) :
    (sumProperDivisors ⁻¹' {k}).Finite := by
  refine (Set.finite_Iic (max 1 (k ^ 2))).subset fun n hn ↦ ?_
  have hsn : sumProperDivisors n = k := hn
  rcases lt_or_ge n 2 with hn2 | hn2
  · exact le_trans (by omega) (le_max_left 1 (k ^ 2))
  · have hnp : ¬ n.Prime := fun hp ↦ hk (by rw [← hsn, sumProperDivisors_prime hp])
    have hsq := real_sqrt_le_sumProperDivisors_of_not_prime hn2 hnp
    rw [hsn] at hsq
    have hn_le : (n : ℝ) ≤ (k : ℝ) ^ 2 := by
      have := mul_le_mul hsq hsq (Real.sqrt_nonneg _) (Nat.cast_nonneg _)
      rw [Real.mul_self_sqrt (Nat.cast_nonneg n), ← sq] at this
      exact this
    have hn_le_nat : n ≤ k ^ 2 := by exact_mod_cast hn_le
    exact le_trans hn_le_nat (le_max_right 1 (k ^ 2))

/-- Unconditional singleton-fiber case of the EGPS conjecture: for every $k \neq 1$, the fiber
$s^{-1}(\{k\})$ has asymptotic density $0$. -/
theorem hasAsymptoticDensity_preimage_sumProperDivisors_singleton {k : ℕ} (hk : k ≠ 1) :
    ProbabilityTheory.HasAsymptoticDensity (sumProperDivisors ⁻¹' {k}) 0 :=
  (finite_preimage_sumProperDivisors_singleton hk).hasAsymptoticDensity_zero

/-! ### Elementary Rough-Number Bounds -/

/-- Real-cast version of the Chebyshev primorial bound: $(n\# : \mathbb{R}) \le 4^n$. -/
theorem cast_primorial_le_four_pow (n : ℕ) : (primorial n : ℝ) ≤ (4 : ℝ) ^ n := by
  exact_mod_cast _root_.primorial_le_four_pow n

private lemma sum_divisors_moebius_div_eq_prod_primeFactors {s : Finset ℕ}
    (hs : ∀ p ∈ s, p.Prime) :
    ∑ d ∈ (∏ p ∈ s, p).divisors, ((ArithmeticFunction.moebius d : ℤ) : ℝ) / (d : ℝ) =
      ∏ p ∈ s, (1 - 1 / (p : ℝ)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp_not_mem ih =>
    have hp : p.Prime := hs p (Finset.mem_insert_self p s)
    have hs' : ∀ q ∈ s, q.Prime := fun q hq ↦ hs q (Finset.mem_insert_of_mem hq)
    set m := ∏ q ∈ s, q
    have hm_ne : m ≠ 0 := Finset.prod_ne_zero_iff.mpr fun q hq ↦ (hs' q hq).ne_zero
    have hcop : Nat.Coprime p m :=
      Nat.Coprime.prod_right fun q hq ↦
        (Nat.coprime_primes hp (hs' q hq)).mpr (fun hEq ↦ hp_not_mem (hEq ▸ hq))
    have hp_ndvd_m : ¬ p ∣ m := hp.coprime_iff_not_dvd.mp hcop
    rw [Finset.prod_insert hp_not_mem, Finset.prod_insert hp_not_mem, ← ih hs']
    have hdisj : Disjoint m.divisors (m.divisors.image (p * ·)) := by
      rw [Finset.disjoint_left]
      intro d hd1 hd2
      rcases Finset.mem_image.mp hd2 with ⟨b, _, rfl⟩
      exact hp_ndvd_m ((dvd_mul_right p b).trans (Nat.dvd_of_mem_divisors hd1))
    have hunion : (p * m).divisors = m.divisors ∪ m.divisors.image (p * ·) := by
      ext d
      simp only [Nat.mem_divisors, Finset.mem_union, Finset.mem_image, mul_ne_zero_iff]
      constructor
      · rintro ⟨hd, _⟩
        by_cases hpd : p ∣ d
        · rcases hpd with ⟨b, rfl⟩
          exact Or.inr ⟨b, ⟨(Nat.mul_dvd_mul_iff_left hp.pos).mp hd, hm_ne⟩, rfl⟩
        · exact Or.inl ⟨(hp.coprime_iff_not_dvd.mpr hpd).symm.dvd_of_dvd_mul_left hd, hm_ne⟩
      · rintro (⟨hdm, _⟩ | ⟨b, ⟨hbm, _⟩, rfl⟩)
        · exact ⟨hdm.trans (dvd_mul_left m p), hp.ne_zero, hm_ne⟩
        · exact ⟨Nat.mul_dvd_mul_left p hbm, hp.ne_zero, hm_ne⟩
    rw [hunion, Finset.sum_union hdisj,
      Finset.sum_image (fun _ _ _ _ h ↦ Nat.eq_of_mul_eq_mul_left hp.pos h)]
    have himg : (∑ b ∈ m.divisors,
          ((ArithmeticFunction.moebius (p * b) : ℤ) : ℝ) / ((p * b : ℕ) : ℝ)) =
        -(1 / (p : ℝ)) * ∑ b ∈ m.divisors,
          ((ArithmeticFunction.moebius b : ℤ) : ℝ) / (b : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b hb ↦ ?_
      have hcop_pb : Nat.Coprime p b := hcop.coprime_dvd_right (Nat.dvd_of_mem_divisors hb)
      rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_pb,
        ArithmeticFunction.moebius_apply_prime hp]
      push_cast
      ring
    rw [himg]
    ring

private lemma abs_moebius_le_one (d : ℕ) : |((ArithmeticFunction.moebius d : ℤ) : ℝ)| ≤ 1 := by
  rcases eq_or_ne (ArithmeticFunction.moebius d) 0 with h0 | hne
  · simp [h0]
  · have hsq : Squarefree d := by
      by_contra hnsq
      exact hne (ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq)
    rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]
    push_cast
    rw [abs_pow, abs_neg, abs_one, one_pow]

private lemma sum_moebius_divisors_gcd_eq_ite {n P : ℕ} (hP : 0 < P) :
    (∑ d ∈ P.divisors, if d ∣ n then ((ArithmeticFunction.moebius d : ℤ) : ℝ) else 0) =
      if Nat.Coprime n P then 1 else 0 := by
  have hg_ne : Nat.gcd n P ≠ 0 := by
    intro h0
    have := (Nat.gcd_eq_zero_iff.mp h0).2
    omega
  have hsub : P.divisors.filter (· ∣ n) = (Nat.gcd n P).divisors := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors]
    exact ⟨fun ⟨⟨hdP, _⟩, hdn⟩ ↦ ⟨Nat.dvd_gcd hdn hdP, hg_ne⟩,
      fun ⟨hdg, _⟩ ↦ ⟨⟨hdg.trans (Nat.gcd_dvd_right n P), by omega⟩,
        hdg.trans (Nat.gcd_dvd_left n P)⟩⟩
  rw [← Finset.sum_filter, hsub]
  have hmu : ∑ d ∈ (Nat.gcd n P).divisors, ArithmeticFunction.moebius d =
      if Nat.gcd n P = 1 then 1 else 0 := by
    have h := congr_arg (fun f : ArithmeticFunction ℤ ↦ f (Nat.gcd n P))
      ArithmeticFunction.moebius_mul_coe_zeta
    rw [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply] at h
    have hsum : ∑ x ∈ (Nat.gcd n P).divisorsAntidiagonal,
        ArithmeticFunction.moebius x.1 *
          ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) x.2 : ℤ) =
        ∑ d ∈ (Nat.gcd n P).divisors, ArithmeticFunction.moebius d := by
      rw [Nat.sum_divisorsAntidiagonal (f := fun x y ↦
        ArithmeticFunction.moebius x * ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) y : ℤ))]
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      have hq_ne : Nat.gcd n P / d ≠ 0 :=
        (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hg_ne) (Nat.dvd_of_mem_divisors hd))
          (Nat.pos_of_mem_divisors hd)).ne'
      simp [ArithmeticFunction.zeta_apply, hq_ne]
    exact hsum.symm.trans h
  have hcast : (∑ d ∈ (Nat.gcd n P).divisors, ((ArithmeticFunction.moebius d : ℤ) : ℝ)) =
      ((∑ d ∈ (Nat.gcd n P).divisors, ArithmeticFunction.moebius d : ℤ) : ℝ) := by
    push_cast; rfl
  rw [hcast, hmu]
  by_cases h1 : Nat.gcd n P = 1
  · simp [h1]
  · simp [h1]

/-- Equivalence between the prime-divisibility and `primeFactors` rough-number filters on
$\{1, \dots, \lfloor x \rfloor_+\}$. -/
theorem filter_rough_Icc_eq_filter_prime_not_dvd (x w : ℝ)
    [DecidablePred (fun n : ℕ ↦ ∀ p : ℕ, p.Prime → (p : ℝ) ≤ w → ¬ p ∣ n)] :
    (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ ↦ ∀ p : ℕ, p.Prime → (p : ℝ) ≤ w → ¬ p ∣ n) =
      (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ ↦ ∀ p ∈ n.primeFactors, w < (p : ℝ)) := by
  refine Finset.filter_congr fun n hn ↦ ?_
  have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
  constructor
  · intro h p hp
    rcases Nat.mem_primeFactors.mp hp with ⟨hp_prime, hp_dvd, _⟩
    by_contra hle
    exact h p hp_prime (not_lt.mp hle) hp_dvd
  · intro h p hp hp_le hp_dvd
    have hgt := h p (Nat.mem_primeFactors.mpr ⟨hp, hp_dvd, hn0⟩)
    linarith

/-- Elementary Möbius-sieve upper bound for rough numbers: for all reals $x \ge 0$ and $w \ge 0$,
the number of integers $1 \le n \le x$ with all prime factors strictly greater than $w$ satisfies
$$\#\{1 \le n \le x \mid \forall p \mid n\text{ prime},\; p > w\}
\le x \prod_{p \le w} \left(1 - \frac{1}{p}\right) + \lfloor w \rfloor_+\#.$$ -/
theorem card_rough_Icc_le_mul_prod (x w : ℝ) (hx : 0 ≤ x) (hw : 0 ≤ w) :
    (((Finset.Icc 1 ⌊x⌋₊).filter
        (fun n : ℕ ↦ ∀ p ∈ n.primeFactors, w < (p : ℝ))).card : ℝ) ≤
      x * (∏ p ∈ Nat.primesLE ⌊w⌋₊, (1 - 1 / (p : ℝ))) + (primorial ⌊w⌋₊ : ℝ) := by
  set N := ⌊x⌋₊
  set W := ⌊w⌋₊
  set P := primorial W
  have hP_pos : 0 < P := primorial_pos W
  have hfilt : (Finset.Icc 1 N).filter (fun n : ℕ ↦ ∀ p ∈ n.primeFactors, w < (p : ℝ)) =
      (Finset.Icc 1 N).filter (fun n ↦ Nat.Coprime n P) := by
    refine Finset.filter_congr fun n hn ↦ ?_
    have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
    constructor
    · intro hrough
      rw [Nat.coprime_iff_gcd_eq_one]
      by_contra hg1
      set p := (Nat.gcd n P).minFac
      have hp : p.Prime := Nat.minFac_prime hg1
      have hp_dvd_g : p ∣ Nat.gcd n P := Nat.minFac_dvd _
      have hp_le_w : (p : ℝ) ≤ w := (Nat.le_floor_iff hw).mp
        ((hp.dvd_primorial_iff).mp (hp_dvd_g.trans (Nat.gcd_dvd_right n P)))
      have hp_gt_w : w < (p : ℝ) :=
        hrough p (Nat.mem_primeFactors.mpr ⟨hp, hp_dvd_g.trans (Nat.gcd_dvd_left n P), hn0⟩)
      linarith
    · intro hcop p hp
      rcases Nat.mem_primeFactors.mp hp with ⟨hp_prime, hp_dvd_n, _⟩
      by_contra hle
      have hp_dvd_P : p ∣ P :=
        (hp_prime.dvd_primorial_iff).mpr ((Nat.le_floor_iff hw).mpr (not_lt.mp hle))
      have hp_dvd_g : p ∣ Nat.gcd n P := Nat.dvd_gcd hp_dvd_n hp_dvd_P
      rw [hcop.gcd_eq_one] at hp_dvd_g
      exact hp_prime.ne_one (Nat.dvd_one.mp hp_dvd_g)
  rw [hfilt]
  have hcard : (((Finset.Icc 1 N).filter (fun n ↦ Nat.Coprime n P)).card : ℝ) =
      ∑ d ∈ P.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℝ) * ((N / d : ℕ) : ℝ) := by
    calc (((Finset.Icc 1 N).filter (fun n ↦ Nat.Coprime n P)).card : ℝ)
        = ∑ n ∈ Finset.Icc 1 N, if Nat.Coprime n P then (1 : ℝ) else 0 := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      _ = ∑ n ∈ Finset.Icc 1 N, ∑ d ∈ P.divisors,
            if d ∣ n then ((ArithmeticFunction.moebius d : ℤ) : ℝ) else 0 := by
          refine Finset.sum_congr rfl fun n _ ↦ (sum_moebius_divisors_gcd_eq_ite hP_pos).symm
      _ = ∑ d ∈ P.divisors, ∑ n ∈ Finset.Icc 1 N,
            if d ∣ n then ((ArithmeticFunction.moebius d : ℤ) : ℝ) else 0 :=
          Finset.sum_comm
      _ = ∑ d ∈ P.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℝ) * ((N / d : ℕ) : ℝ) := by
          refine Finset.sum_congr rfl fun d hd ↦ ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
            card_Icc_dvd N d (Nat.pos_of_mem_divisors hd), mul_comm]
  rw [hcard]
  have hterm : ∀ d ∈ P.divisors,
      ((ArithmeticFunction.moebius d : ℤ) : ℝ) * ((N / d : ℕ) : ℝ) ≤
        x * (((ArithmeticFunction.moebius d : ℤ) : ℝ) / (d : ℝ)) + 1 := by
    intro d hd
    have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors hd
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
    have hdiff_abs : |((N / d : ℕ) : ℝ) - x / (d : ℝ)| ≤ 1 := by
      rw [abs_le]
      have hupper : ((N / d : ℕ) : ℝ) ≤ x / (d : ℝ) := by
        rw [le_div_iff₀ hd_pos]
        have hmul : ((N / d : ℕ) : ℝ) * (d : ℝ) ≤ (N : ℝ) := by
          exact_mod_cast Nat.div_mul_le_self N d
        exact hmul.trans (Nat.floor_le hx)
      have hlower : x / (d : ℝ) - 1 ≤ ((N / d : ℕ) : ℝ) := by
        have hnat : N + 1 ≤ (N / d + 1) * d := by
          have := Nat.lt_mul_div_succ N hd1
          nlinarith
        have hreal : x < (((N / d : ℕ) : ℝ) + 1) * (d : ℝ) := by
          calc x < (N : ℝ) + 1 := Nat.lt_floor_add_one x
            _ = ((N + 1 : ℕ) : ℝ) := by push_cast; ring
            _ ≤ (((N / d + 1) * d : ℕ) : ℝ) := by exact_mod_cast hnat
            _ = (((N / d : ℕ) : ℝ) + 1) * (d : ℝ) := by push_cast; ring
        have hdiv_lt : x / (d : ℝ) < ((N / d : ℕ) : ℝ) + 1 := (div_lt_iff₀ hd_pos).mpr hreal
        linarith
      constructor <;> linarith
    have herr : ((ArithmeticFunction.moebius d : ℤ) : ℝ) *
        (((N / d : ℕ) : ℝ) - x / (d : ℝ)) ≤ 1 := by
      calc ((ArithmeticFunction.moebius d : ℤ) : ℝ) * (((N / d : ℕ) : ℝ) - x / (d : ℝ))
          ≤ |((ArithmeticFunction.moebius d : ℤ) : ℝ) * (((N / d : ℕ) : ℝ) - x / (d : ℝ))| :=
            le_abs_self _
        _ = |((ArithmeticFunction.moebius d : ℤ) : ℝ)| * |((N / d : ℕ) : ℝ) - x / (d : ℝ)| :=
            abs_mul _ _
        _ ≤ 1 * 1 := mul_le_mul (abs_moebius_le_one d) hdiff_abs (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    have hsplit : ((ArithmeticFunction.moebius d : ℤ) : ℝ) * ((N / d : ℕ) : ℝ) =
        x * (((ArithmeticFunction.moebius d : ℤ) : ℝ) / (d : ℝ)) +
          ((ArithmeticFunction.moebius d : ℤ) : ℝ) * (((N / d : ℕ) : ℝ) - x / (d : ℝ)) := by ring
    linarith
  have hsum_le : (∑ d ∈ P.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℝ) * ((N / d : ℕ) : ℝ)) ≤
      x * (∑ d ∈ P.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℝ) / (d : ℝ)) +
        (P.divisors.card : ℝ) := by
    calc (∑ d ∈ P.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℝ) * ((N / d : ℕ) : ℝ))
        ≤ ∑ d ∈ P.divisors,
            (x * (((ArithmeticFunction.moebius d : ℤ) : ℝ) / (d : ℝ)) + 1) :=
          Finset.sum_le_sum hterm
      _ = x * (∑ d ∈ P.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℝ) / (d : ℝ)) +
            (P.divisors.card : ℝ) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hprod : ∑ d ∈ P.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℝ) / (d : ℝ) =
      ∏ p ∈ Nat.primesLE W, (1 - 1 / (p : ℝ)) := by
    rw [show P = ∏ p ∈ Nat.primesLE W, p from primorial_eq_prod_primesLE W]
    exact sum_divisors_moebius_div_eq_prod_primeFactors fun p hp ↦ (Nat.mem_primesLE.mp hp).2
  have hcard_div : (P.divisors.card : ℝ) ≤ (P : ℝ) := by
    have hsub : P.divisors ⊆ Finset.Icc 1 P := fun d hd ↦
      Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd,
        Nat.le_of_dvd hP_pos (Nat.dvd_of_mem_divisors hd)⟩
    have hle : P.divisors.card ≤ P := by simpa [Nat.card_Icc] using Finset.card_le_card hsub
    exact_mod_cast hle
  rw [hprod] at hsum_le
  linarith

private lemma log_four_lt_two : Real.log (4 : ℝ) < 2 := by
  have he : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h4 : (4 : ℝ) < Real.exp 2 := by
    have : (4 : ℝ) < Real.exp 1 * Real.exp 1 := by nlinarith
    rwa [← Real.exp_add, one_add_one_eq_two] at this
  calc Real.log (4 : ℝ) < Real.log (Real.exp 2) := Real.log_lt_log (by norm_num) h4
    _ = 2 := Real.log_exp 2

private lemma tendsto_prod_primesLE_one_sub_inv_zero :
    Tendsto (fun y : ℝ ↦ ∏ p ∈ Nat.primesLE ⌊y⌋₊, (1 - 1 / (p : ℝ))) atTop (𝓝 0) := by
  have hmert := EulerProduct.tendsto_prod_prime_one_sub_one_div_mul_log
  have hinv : Tendsto (fun y : ℝ ↦ (Real.log y)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop
  have hmul := hmert.mul hinv
  rw [mul_zero] at hmul
  refine hmul.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with y hy
  have hlogy : Real.log y ≠ 0 := (Real.log_pos hy).ne'
  rw [Nat.primesLE_eq_filter_Icc_one, mul_assoc, mul_inv_cancel₀ hlogy, mul_one]

/-- Zero asymptotic density of rough numbers: if $k : \mathbb{R} \to \mathbb{R}$ satisfies
$k(x) \to \infty$ as $x \to \infty$, then the proportion of integers $1 \le n \le x$ having all
prime factors strictly greater than $k(x)$ tends to $0$ as $x \to \infty$. -/
theorem tendsto_card_rough_div_zero {k : ℝ → ℝ} (hk : Tendsto k atTop atTop) :
    Tendsto (fun x : ℝ ↦
      (((Finset.Icc 1 ⌊x⌋₊).filter
          (fun n : ℕ ↦ ∀ p ∈ n.primeFactors, k x < (p : ℝ))).card : ℝ) / x)
      atTop (𝓝 0) := by
  let w : ℝ → ℝ := fun x ↦ min (k x) ((1 / 4 : ℝ) * Real.log x)
  have hlog4_top : Tendsto (fun x : ℝ ↦ (1 / 4 : ℝ) * Real.log x) atTop atTop :=
    Filter.Tendsto.const_mul_atTop (by norm_num) Real.tendsto_log_atTop
  have hw_top : Tendsto w atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    obtain ⟨x₁, hx₁⟩ := Filter.tendsto_atTop_atTop.mp hk b
    obtain ⟨x₂, hx₂⟩ := Filter.tendsto_atTop_atTop.mp hlog4_top b
    exact ⟨max x₁ x₂, fun x hx ↦
      le_min (hx₁ x ((le_max_left _ _).trans hx)) (hx₂ x ((le_max_right _ _).trans hx))⟩
  have hterm1 : Tendsto (fun x : ℝ ↦ ∏ p ∈ Nat.primesLE ⌊w x⌋₊, (1 - 1 / (p : ℝ)))
      atTop (𝓝 0) :=
    tendsto_prod_primesLE_one_sub_inv_zero.comp hw_top
  have hterm2 : Tendsto (fun x : ℝ ↦ Real.exp (((1 / 4 : ℝ) * Real.log 4 - 1) * Real.log x))
      atTop (𝓝 0) := by
    have hcoeff : (1 / 4 : ℝ) * Real.log 4 - 1 < 0 := by linarith [log_four_lt_two]
    exact Real.tendsto_exp_atBot.comp
      (Filter.Tendsto.const_mul_atTop_of_neg hcoeff Real.tendsto_log_atTop)
  have hsum_top : Tendsto (fun x : ℝ ↦
      (∏ p ∈ Nat.primesLE ⌊w x⌋₊, (1 - 1 / (p : ℝ))) +
        Real.exp (((1 / 4 : ℝ) * Real.log 4 - 1) * Real.log x)) atTop (𝓝 0) := by
    simpa [add_zero] using hterm1.add hterm2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_top ?_ ?_
  · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
    positivity
  · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ),
        hw_top.eventually (Filter.eventually_ge_atTop (0 : ℝ))] with x hx1 hwx
    have hx_pos : 0 < x := by linarith
    have hw_le_k : w x ≤ k x := min_le_left _ _
    have hw_le_log : w x ≤ (1 / 4 : ℝ) * Real.log x := min_le_right _ _
    have hsub : (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ ↦ ∀ p ∈ n.primeFactors, k x < (p : ℝ)) ⊆
        (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ ↦ ∀ p ∈ n.primeFactors, w x < (p : ℝ)) := by
      intro n hn
      simp only [Finset.mem_filter] at hn ⊢
      exact ⟨hn.1, fun p hp ↦ lt_of_le_of_lt hw_le_k (hn.2 p hp)⟩
    have hcard_le : (((Finset.Icc 1 ⌊x⌋₊).filter
          (fun n : ℕ ↦ ∀ p ∈ n.primeFactors, k x < (p : ℝ))).card : ℝ) ≤
        x * (∏ p ∈ Nat.primesLE ⌊w x⌋₊, (1 - 1 / (p : ℝ))) + (primorial ⌊w x⌋₊ : ℝ) :=
      (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans
        (card_rough_Icc_le_mul_prod x (w x) hx_pos.le hwx)
    have hprim_le : (primorial ⌊w x⌋₊ : ℝ) / x ≤
        Real.exp (((1 / 4 : ℝ) * Real.log 4 - 1) * Real.log x) := by
      have h4_le : (primorial ⌊w x⌋₊ : ℝ) ≤
          Real.exp (((1 / 4 : ℝ) * Real.log 4) * Real.log x) := by
        calc (primorial ⌊w x⌋₊ : ℝ)
            ≤ (4 : ℝ) ^ (⌊w x⌋₊ : ℕ) := cast_primorial_le_four_pow ⌊w x⌋₊
          _ = (4 : ℝ) ^ (⌊w x⌋₊ : ℝ) := (Real.rpow_natCast 4 _).symm
          _ = Real.exp (Real.log 4 * (⌊w x⌋₊ : ℝ)) := Real.rpow_def_of_pos (by norm_num) _
          _ ≤ Real.exp (Real.log 4 * w x) :=
              Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Nat.floor_le hwx)
                (Real.log_nonneg (by norm_num)))
          _ ≤ Real.exp (Real.log 4 * ((1 / 4 : ℝ) * Real.log x)) :=
              Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hw_le_log
                (Real.log_nonneg (by norm_num)))
          _ = Real.exp (((1 / 4 : ℝ) * Real.log 4) * Real.log x) := by ring_nf
      calc (primorial ⌊w x⌋₊ : ℝ) / x
          ≤ Real.exp (((1 / 4 : ℝ) * Real.log 4) * Real.log x) / Real.exp (Real.log x) := by
            rw [Real.exp_log hx_pos]
            exact div_le_div_of_nonneg_right h4_le hx_pos.le
        _ = Real.exp (((1 / 4 : ℝ) * Real.log 4 - 1) * Real.log x) := by
            rw [← Real.exp_sub]; ring_nf
    calc (((Finset.Icc 1 ⌊x⌋₊).filter
            (fun n : ℕ ↦ ∀ p ∈ n.primeFactors, k x < (p : ℝ))).card : ℝ) / x
        ≤ (x * (∏ p ∈ Nat.primesLE ⌊w x⌋₊, (1 - 1 / (p : ℝ))) + (primorial ⌊w x⌋₊ : ℝ)) / x :=
          div_le_div_of_nonneg_right hcard_le hx_pos.le
      _ = (∏ p ∈ Nat.primesLE ⌊w x⌋₊, (1 - 1 / (p : ℝ))) + (primorial ⌊w x⌋₊ : ℝ) / x := by
          rw [add_div, mul_div_cancel_left₀ _ hx_pos.ne']
      _ ≤ (∏ p ∈ Nat.primesLE ⌊w x⌋₊, (1 - 1 / (p : ℝ))) +
            Real.exp (((1 / 4 : ℝ) * Real.log 4 - 1) * Real.log x) := by linarith

/-! ### Pollack's Divisor-Sum Divisibility Bound -/

private lemma odd_le_totient_sq {m : ℕ} (hm : Odd m) : m ≤ m.totient ^ 2 := by
  have hm_pos : 0 < m := by rcases hm with ⟨k, rfl⟩; omega
  induction m using Nat.recOnPosPrimePosCoprime with
  | zero => exact (Nat.lt_irrefl 0 hm_pos).elim
  | one => simp
  | prime_pow p k hp hk =>
    have hp_ne2 : p ≠ 2 := by
      intro h2
      subst h2
      rcases hm with ⟨t, ht⟩
      have h2dvd : 2 ∣ 2 ^ k := dvd_pow_self 2 (by omega)
      omega
    have hp3 : 3 ≤ p := by have := hp.two_le; omega
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rw [Nat.totient_prime_pow_succ hp j, mul_pow]
    have hpow : p ^ j ≤ (p ^ j) ^ 2 := by
      have h1 : 1 ≤ p ^ j := Nat.one_le_pow j p hp.pos
      nlinarith
    have hsub : p ≤ (p - 1) ^ 2 := by zify [hp.one_le]; nlinarith
    calc p ^ (j + 1) = p ^ j * p := by rw [pow_succ]
      _ ≤ (p ^ j) ^ 2 * (p - 1) ^ 2 := Nat.mul_le_mul hpow hsub
  | coprime a b ha hb hcop iha ihb =>
    rw [Nat.totient_mul hcop, mul_pow]
    exact Nat.mul_le_mul (iha (Nat.odd_mul.mp hm).1 (by omega))
      (ihb (Nat.odd_mul.mp hm).2 (by omega))

private lemma nat_le_two_mul_totient_sq (q : ℕ) : q ≤ 2 * q.totient ^ 2 := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp
  · set a := q.factorization 2
    set m := ordCompl[2] q
    have hsplit : 2 ^ a * m = q := Nat.ordProj_mul_ordCompl_eq_self q 2
    have hcop : Nat.Coprime (2 ^ a) m := (Nat.coprime_ordCompl Nat.prime_two hq.ne').pow_left a
    have hm_odd : Odd m := Nat.odd_iff.mpr (by
      have hnot2 : ¬ 2 ∣ m := Nat.not_dvd_ordCompl Nat.prime_two hq.ne'
      omega)
    have hm_le : m ≤ m.totient ^ 2 := odd_le_totient_sq hm_odd
    rw [← hsplit, Nat.totient_mul hcop, mul_pow]
    rcases Nat.eq_zero_or_pos a with ha0 | ha_pos
    · simp only [ha0, pow_zero, one_mul, Nat.totient_one, one_pow]
      omega
    · obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero ha_pos.ne'
      rw [hj, Nat.totient_prime_pow_succ Nat.prime_two j]
      simp only [Nat.reduceSub, mul_one]
      have h2pow : 2 ^ (j + 1) ≤ 2 * (2 ^ j) ^ 2 := by
        have h1 : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by norm_num)
        rw [pow_succ']
        nlinarith
      calc 2 ^ (j + 1) * m ≤ (2 * (2 ^ j) ^ 2) * m.totient ^ 2 := Nat.mul_le_mul h2pow hm_le
        _ = 2 * ((2 ^ j) ^ 2 * m.totient ^ 2) := by ring

private lemma one_add_log_div_totient_le_two {q : ℕ} (hq : 1 ≤ q) :
    (1 + Real.log (q : ℝ)) / (q.totient : ℝ) ≤ 2 := by
  have htp : (0 : ℝ) < (q.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq)
  have hqp : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hq_le : (q : ℝ) ≤ 2 * (q.totient : ℝ) ^ 2 := by
    exact_mod_cast nat_le_two_mul_totient_sq q
  have hlogq : Real.log (q : ℝ) ≤ Real.log 2 + 2 * Real.log (q.totient : ℝ) := by
    calc Real.log (q : ℝ)
        ≤ Real.log (2 * (q.totient : ℝ) ^ 2) := Real.log_le_log hqp hq_le
      _ = Real.log 2 + Real.log ((q.totient : ℝ) ^ 2) :=
          Real.log_mul (by norm_num) (by positivity)
      _ = Real.log 2 + 2 * Real.log (q.totient : ℝ) := by rw [Real.log_pow]; push_cast; ring
  have hlogt : Real.log (q.totient : ℝ) ≤ (q.totient : ℝ) - 1 :=
    Real.log_le_sub_one_of_pos htp
  have hlog2 : Real.log (2 : ℝ) < 1 := by
    have he : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    calc Real.log (2 : ℝ) < Real.log (Real.exp 1) := Real.log_lt_log (by norm_num) he
      _ = 1 := Real.log_exp 1
  rw [div_le_iff₀ htp]
  linarith

private noncomputable def sigmaAvoidIndicator (q : ℕ) : ArithmeticFunction ℝ :=
  { toFun := fun n ↦
      by
        classical
        exact if n ≠ 0 ∧ ∀ p ∈ n.primeFactors,
            ¬ (n.factorization p = 1 ∧ (p : ℤ) ≡ -1 [ZMOD (q : ℤ)]) then 1 else 0
    map_zero' := by classical simp }

private lemma sigmaAvoidIndicator_nonneg (q n : ℕ) : 0 ≤ sigmaAvoidIndicator q n := by
  classical
  change 0 ≤ if _ then (1 : ℝ) else 0
  split_ifs <;> norm_num

private lemma sigmaAvoidIndicator_le_one (q n : ℕ) : sigmaAvoidIndicator q n ≤ 1 := by
  classical
  change (if _ then (1 : ℝ) else 0) ≤ 1
  split_ifs <;> norm_num

private lemma sigmaAvoidIndicator_isMultiplicative (q : ℕ) :
    (sigmaAvoidIndicator q).IsMultiplicative := by
  classical
  refine ⟨?_, ?_⟩
  · change (if _ then (1 : ℝ) else 0) = 1
    simp
  · intro m n hcop
    change (if _ then (1 : ℝ) else 0) =
      (if _ then (1 : ℝ) else 0) * (if _ then (1 : ℝ) else 0)
    rcases eq_or_ne m 0 with rfl | hm
    · simp
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    have hmn : m * n ≠ 0 := mul_ne_zero hm hn
    have hpf : (m * n).primeFactors = m.primeFactors ∪ n.primeFactors :=
      Nat.primeFactors_mul hm hn
    have hdisj : Disjoint m.primeFactors n.primeFactors := hcop.disjoint_primeFactors
    have hfac : (m * n).factorization = m.factorization + n.factorization :=
      Nat.factorization_mul hm hn
    have hzero_n : ∀ p ∈ m.primeFactors, n.factorization p = 0 := fun p hp ↦ by
      apply Finsupp.notMem_support_iff.mp
      rw [Nat.support_factorization]
      exact Finset.disjoint_left.mp hdisj hp
    have hzero_m : ∀ p ∈ n.primeFactors, m.factorization p = 0 := fun p hp ↦ by
      apply Finsupp.notMem_support_iff.mp
      rw [Nat.support_factorization]
      exact Finset.disjoint_right.mp hdisj hp
    have hiff : (m * n ≠ 0 ∧ ∀ p ∈ (m * n).primeFactors,
          ¬ ((m * n).factorization p = 1 ∧ (p : ℤ) ≡ -1 [ZMOD (q : ℤ)])) ↔
        (m ≠ 0 ∧ ∀ p ∈ m.primeFactors,
          ¬ (m.factorization p = 1 ∧ (p : ℤ) ≡ -1 [ZMOD (q : ℤ)])) ∧
        (n ≠ 0 ∧ ∀ p ∈ n.primeFactors,
          ¬ (n.factorization p = 1 ∧ (p : ℤ) ≡ -1 [ZMOD (q : ℤ)])) := by
      simp only [hmn, hm, hn, ne_eq, not_false_eq_true, true_and, hpf, Finset.mem_union,
        hfac, add_apply]
      constructor
      · intro h
        exact ⟨fun p hp ↦ by simpa [hzero_n p hp] using h p (Or.inl hp),
          fun p hp ↦ by simpa [hzero_m p hp] using h p (Or.inr hp)⟩
      · rintro ⟨hm', hn'⟩ p (hp | hp)
        · simpa [hzero_n p hp] using hm' p hp
        · simpa [hzero_m p hp] using hn' p hp
    by_cases h2 : m ≠ 0 ∧ ∀ p ∈ m.primeFactors,
        ¬ (m.factorization p = 1 ∧ (p : ℤ) ≡ -1 [ZMOD (q : ℤ)])
    · by_cases h3 : n ≠ 0 ∧ ∀ p ∈ n.primeFactors,
          ¬ (n.factorization p = 1 ∧ (p : ℤ) ≡ -1 [ZMOD (q : ℤ)])
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (hiff.mpr ⟨h2, h3⟩) h),
          ite_eq_left_iff.mpr (fun h ↦ absurd h2 h),
          ite_eq_left_iff.mpr (fun h ↦ absurd h3 h), mul_one]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd (hiff.mp h).2 h3),
          ite_eq_right_iff.mpr (fun h ↦ absurd h h3), mul_zero]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd (hiff.mp h).1 h2),
        ite_eq_right_iff.mpr (fun h ↦ absurd h h2), zero_mul]

private lemma sigmaAvoidIndicator_prime (q : ℕ) {p : ℕ} (hp : p.Prime) :
    sigmaAvoidIndicator q p = if (p : ℤ) ≡ -1 [ZMOD (q : ℤ)] then 0 else 1 := by
  classical
  change (if _ then (1 : ℝ) else 0) = if (p : ℤ) ≡ -1 [ZMOD (q : ℤ)] then 0 else 1
  simp [hp.ne_zero, hp.primeFactors, hp.factorization_self]

private lemma sigmaAvoidIndicator_eq_one_of_not_dvd_sigma {q n : ℕ} (hn : 1 ≤ n)
    (hndvd : ¬ q ∣ ArithmeticFunction.sigma 1 n) :
    sigmaAvoidIndicator q n = 1 := by
  classical
  change (if _ then (1 : ℝ) else 0) = 1
  rw [ite_eq_left_iff]
  intro hnot
  exfalso
  apply hnot
  refine ⟨by omega, fun p hp ⟨hfac, hcong⟩ ↦ ?_⟩
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hp_dvd : p ∣ n := Nat.dvd_of_mem_primeFactors hp
  have hnot_dvd_div : ¬ p ∣ (n / p) := by
    intro hdiv
    have hsq_dvd : p ^ 2 ∣ n := by
      rcases hdiv with ⟨t, ht⟩
      exact ⟨t, by calc n = p * (n / p) := (Nat.mul_div_cancel' hp_dvd).symm
        _ = p * (p * t) := by rw [ht]
        _ = p ^ 2 * t := by ring⟩
    have hle2 : 2 ≤ n.factorization p :=
      (hpp.pow_dvd_iff_le_factorization (by omega)).mp hsq_dvd
    omega
  have hcop : Nat.Coprime p (n / p) := hpp.coprime_iff_not_dvd.mpr hnot_dvd_div
  have hsig_eq : ArithmeticFunction.sigma 1 n =
      (p + 1) * ArithmeticFunction.sigma 1 (n / p) := by
    conv_lhs => rw [← Nat.mul_div_cancel' hp_dvd]
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop,
      ArithmeticFunction.sigma_one_apply, hpp.divisors,
      Finset.sum_pair hpp.ne_one.symm, add_comm]
  have hq_dvd_int : (q : ℤ) ∣ ((p + 1 : ℕ) : ℤ) := by
    have h1 := Int.modEq_iff_dvd.mp hcong.symm
    have h2 : (p : ℤ) - (-1 : ℤ) = ((p + 1 : ℕ) : ℤ) := by push_cast; ring
    rwa [h2] at h1
  exact hndvd (hsig_eq ▸ dvd_mul_of_dvd_left (Int.ofNat_dvd.mp hq_dvd_int) _)

private lemma sum_primesInRange_sigmaAvoidIndicator_le (q : ℕ) (x : ℝ) :
    ∑ p ∈ Pretentious.primesInRange 0 x, sigmaAvoidIndicator q p / (p : ℝ) ≤
      EulerProduct.mertensSecondSum x -
        ∑ p ∈ (Nat.primesMod q (-1) x).filter (fun p ↦ q < p), (1 / (p : ℝ)) := by
  have hrange : Pretentious.primesInRange 0 x = Nat.primesLE ⌊x⌋₊ := by
    ext p
    rw [Pretentious.primesInRange_def, Nat.primesLE_eq_filter_Icc_one]
    simp only [Finset.mem_filter]
    exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2, Nat.cast_pos.mpr h2.pos⟩⟩
  rw [hrange, EulerProduct.mertensSecondSum_eq]
  have heq : (∑ p ∈ Nat.primesLE ⌊x⌋₊, sigmaAvoidIndicator q p / (p : ℝ)) =
      (∑ p ∈ Nat.primesLE ⌊x⌋₊, (1 / (p : ℝ))) -
        ∑ p ∈ Nat.primesMod q (-1) x, (1 / (p : ℝ)) := by
    rw [Nat.primesMod_def, Finset.sum_filter, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [sigmaAvoidIndicator_prime q (Nat.mem_primesLE.mp hp).2]
    split_ifs <;> ring
  rw [heq]
  have hsub : (∑ p ∈ (Nat.primesMod q (-1) x).filter (fun p ↦ q < p), (1 / (p : ℝ))) ≤
      ∑ p ∈ Nat.primesMod q (-1) x, (1 / (p : ℝ)) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ by positivity
  linarith

private lemma two_mul_sq_le_exp_of_twelve_le {v : ℝ} (hv : 12 ≤ v) :
    2 * v ^ 2 ≤ Real.exp v := by
  have hsum := Real.sum_le_exp_of_nonneg (by linarith : 0 ≤ v) 4
  have hval : ∑ i ∈ Finset.range 4, v ^ i / (Nat.factorial i : ℝ) =
      1 + v + v ^ 2 / 2 + v ^ 3 / 6 := by
    simp [Finset.sum_range_succ, Nat.factorial]
  rw [hval] at hsum
  nlinarith

/-- **Pollack's uniform divisor-sum divisibility bound**: there exists an absolute constant $C > 0$
such that for every integer $q \ge 1$ and every real $x \ge 3$,
$$\#\{1 \le n \le x \mid q \nmid \sigma_1(n)\} \le \frac{C\, x}{(\log x)^{1/\varphi(q)}}.$$ -/
theorem exists_card_not_dvd_sigma_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ), 1 ≤ q → ∀ (x : ℝ), 3 ≤ x →
      (((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ ¬ q ∣ ArithmeticFunction.sigma 1 n)).card : ℝ) ≤
        C * x / (Real.log x) ^ ((q.totient : ℝ)⁻¹) := by
  obtain ⟨C₂, hC₂, hPR⟩ := Nat.exists_abs_sum_inv_primesMod_gt_sub_le 1 zero_lt_one
  let X₀ : ℝ := Real.exp (Real.exp 12)
  let M : ℝ := EulerProduct.meisselMertensConstant + 15 + 2 * C₂
  let C : ℝ := max (Real.exp 12) (25 * Real.exp 1 * Real.exp M)
  have hC_pos : 0 < C := lt_of_lt_of_le (Real.exp_pos 12) (le_max_left _ _)
  refine ⟨C, hC_pos, fun q hq x hx3 ↦ ?_⟩
  have hx_pos : 0 < x := by linarith
  have hlogx_gt1 : 1 < Real.log x := by
    have he3 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ < Real.log x := Real.log_lt_log (Real.exp_pos 1) (he3.trans_le hx3)
  have hlogx_pos : 0 < Real.log x := by linarith
  have htp_pos : (0 : ℝ) < (q.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq)
  have htp_ge1 : (1 : ℝ) ≤ (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  have hrpow_pos : 0 < (Real.log x) ^ ((q.totient : ℝ)⁻¹) := Real.rpow_pos_of_pos hlogx_pos _
  have hrpow_le_logx : (Real.log x) ^ ((q.totient : ℝ)⁻¹) ≤ Real.log x := by
    have hinv_le1 : (q.totient : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ htp_ge1
    calc (Real.log x) ^ ((q.totient : ℝ)⁻¹)
        ≤ (Real.log x) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hlogx_gt1.le hinv_le1
      _ = Real.log x := Real.rpow_one _
  have htriv : (((Finset.Icc 1 ⌊x⌋₊).filter
      (fun n ↦ ¬ q ∣ ArithmeticFunction.sigma 1 n)).card : ℝ) ≤ x := by
    have h1 : ((Finset.Icc 1 ⌊x⌋₊).filter
        (fun n ↦ ¬ q ∣ ArithmeticFunction.sigma 1 n)).card ≤ ⌊x⌋₊ := by
      simpa [Nat.card_Icc] using Finset.card_le_card
        (Finset.filter_subset (fun n ↦ ¬ q ∣ ArithmeticFunction.sigma 1 n) (Finset.Icc 1 ⌊x⌋₊))
    exact (Nat.cast_le.mpr h1).trans (Nat.floor_le hx_pos.le)
  by_cases hx_small : x ≤ X₀
  · have hlogx_le : Real.log x ≤ Real.exp 12 := by
      calc Real.log x ≤ Real.log X₀ := Real.log_le_log hx_pos hx_small
        _ = Real.exp 12 := Real.log_exp _
    have hrpow_le_C : (Real.log x) ^ ((q.totient : ℝ)⁻¹) ≤ C :=
      (hrpow_le_logx.trans hlogx_le).trans (le_max_left _ _)
    rw [le_div_iff₀ hrpow_pos]
    calc (((Finset.Icc 1 ⌊x⌋₊).filter
            (fun n ↦ ¬ q ∣ ArithmeticFunction.sigma 1 n)).card : ℝ) *
            (Real.log x) ^ ((q.totient : ℝ)⁻¹)
        ≤ x * C := mul_le_mul htriv hrpow_le_C hrpow_pos.le hx_pos.le
      _ = C * x := mul_comm x C
  · push Not at hx_small
    by_cases hphi_big : Real.log (Real.log x) ≤ (q.totient : ℝ)
    · have hrpow_le_e : (Real.log x) ^ ((q.totient : ℝ)⁻¹) ≤ Real.exp 12 := by
        rw [Real.rpow_def_of_pos hlogx_pos]
        refine Real.exp_le_exp.mpr ?_
        have hdiv_le1 : Real.log (Real.log x) * (q.totient : ℝ)⁻¹ ≤ 1 := by
          rw [← div_eq_mul_inv, div_le_one htp_pos]
          exact hphi_big
        linarith
      have hrpow_le_C : (Real.log x) ^ ((q.totient : ℝ)⁻¹) ≤ C :=
        hrpow_le_e.trans (le_max_left _ _)
      rw [le_div_iff₀ hrpow_pos]
      calc (((Finset.Icc 1 ⌊x⌋₊).filter
              (fun n ↦ ¬ q ∣ ArithmeticFunction.sigma 1 n)).card : ℝ) *
              (Real.log x) ^ ((q.totient : ℝ)⁻¹)
          ≤ x * C := mul_le_mul htriv hrpow_le_C hrpow_pos.le hx_pos.le
        _ = C * x := mul_comm x C
    · push Not at hphi_big
      have hlogx_ge_e12 : Real.exp 12 ≤ Real.log x := by
        have := Real.log_le_log (Real.exp_pos _) hx_small.le
        rwa [Real.log_exp] at this
      have hllx_ge12 : 12 ≤ Real.log (Real.log x) := by
        have := Real.log_le_log (Real.exp_pos 12) hlogx_ge_e12
        rwa [Real.log_exp] at this
      have hx_ee : Real.exp (Real.exp 1) ≤ x := by
        have h1 : Real.exp 1 ≤ Real.exp 12 := Real.exp_le_exp.mpr (by norm_num)
        exact (Real.exp_le_exp.mpr h1).trans hx_small.le
      have hq_le_logx : (q : ℝ) ≤ (Real.log x) ^ (1 : ℝ) := by
        rw [Real.rpow_one]
        have hq2 : (q : ℝ) ≤ 2 * (q.totient : ℝ) ^ 2 := by
          exact_mod_cast nat_le_two_mul_totient_sq q
        have hsq_le : (q.totient : ℝ) ^ 2 ≤ (Real.log (Real.log x)) ^ 2 :=
          pow_le_pow_left₀ htp_pos.le hphi_big.le 2
        have hexp_llx : 2 * (Real.log (Real.log x)) ^ 2 ≤ Real.log x := by
          simpa [Real.exp_log hlogx_pos] using two_mul_sq_le_exp_of_twelve_le hllx_ge12
        linarith
      have hcard_le_sum : (((Finset.Icc 1 ⌊x⌋₊).filter
          (fun n ↦ ¬ q ∣ ArithmeticFunction.sigma 1 n)).card : ℝ) ≤
          ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, sigmaAvoidIndicator q n := by
        calc (((Finset.Icc 1 ⌊x⌋₊).filter
                (fun n ↦ ¬ q ∣ ArithmeticFunction.sigma 1 n)).card : ℝ)
            = ∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter
                (fun n ↦ ¬ q ∣ ArithmeticFunction.sigma 1 n), (1 : ℝ) := by
              rw [Finset.sum_const, nsmul_eq_mul, mul_one]
          _ = ∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter
                (fun n ↦ ¬ q ∣ ArithmeticFunction.sigma 1 n), sigmaAvoidIndicator q n := by
              refine Finset.sum_congr rfl fun n hn ↦ ?_
              rcases Finset.mem_filter.mp hn with ⟨hnIcc, hndvd⟩
              exact (sigmaAvoidIndicator_eq_one_of_not_dvd_sigma
                (Finset.mem_Icc.mp hnIcc).1 hndvd).symm
          _ ≤ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, sigmaAvoidIndicator q n :=
              Finset.sum_le_sum_of_subset_of_nonneg
                (Finset.filter_subset _ _) fun n _ _ ↦ sigmaAvoidIndicator_nonneg q n
      have hHT := Pretentious.sum_Icc_le_of_isMultiplicative_nonneg
        (sigmaAvoidIndicator_isMultiplicative q)
        (sigmaAvoidIndicator_nonneg q) (A := 1) zero_le_one
        (fun p k _ _ ↦ sigmaAvoidIndicator_le_one q (p ^ k)) (by linarith : 2 ≤ x)
      have hmert := EulerProduct.abs_mertensSecondSum_sub_log_log_sub_meisselMertensConstant_le
        (by linarith : 2 ≤ x)
      have hmert_ub : EulerProduct.mertensSecondSum x ≤
          Real.log (Real.log x) + EulerProduct.meisselMertensConstant + 15 := by
        have h1 := (abs_le.mp hmert).2
        have hdiv : 15 / Real.log x ≤ 15 := by rw [div_le_iff₀ hlogx_pos]; linarith
        linarith
      have hcop_neg1 : IsCoprime (-1 : ℤ) (q : ℤ) := ⟨-1, 0, by ring⟩
      have hpr := hPR q hq (-1) hcop_neg1 x hx_ee hq_le_logx
      have hpr_lb : Real.log (Real.log x) / (q.totient : ℝ) - 2 * C₂ ≤
          ∑ p ∈ (Nat.primesMod q (-1) x).filter (fun p ↦ q < p), (1 / (p : ℝ)) := by
        have h1 := (abs_le.mp hpr).1
        have h2 : C₂ * (1 + Real.log (q : ℝ)) / (q.totient : ℝ) ≤ 2 * C₂ := by
          rw [mul_div_assoc]
          have := mul_le_mul_of_nonneg_left (one_add_log_div_totient_le_two hq) hC₂.le
          linarith
        linarith
      have hprime_ub : (∑ p ∈ Pretentious.primesInRange 0 x,
            sigmaAvoidIndicator q p / (p : ℝ)) ≤
          Real.log (Real.log x) - Real.log (Real.log x) / (q.totient : ℝ) + M := by
        have hsum_ub := sum_primesInRange_sigmaAvoidIndicator_le q x
        dsimp only [M]
        linarith
      have hexp_ub : Real.exp (∑ p ∈ Pretentious.primesInRange 0 x,
            sigmaAvoidIndicator q p / (p : ℝ)) ≤
          Real.log x / (Real.log x) ^ ((q.totient : ℝ)⁻¹) * Real.exp M := by
        calc Real.exp (∑ p ∈ Pretentious.primesInRange 0 x, sigmaAvoidIndicator q p / (p : ℝ))
            ≤ Real.exp (Real.log (Real.log x) - Real.log (Real.log x) / (q.totient : ℝ) + M) :=
              Real.exp_le_exp.mpr hprime_ub
          _ = Real.exp (Real.log (Real.log x)) /
                Real.exp (Real.log (Real.log x) * (q.totient : ℝ)⁻¹) * Real.exp M := by
              rw [Real.exp_add, Real.exp_sub, ← div_eq_mul_inv]
          _ = Real.log x / (Real.log x) ^ ((q.totient : ℝ)⁻¹) * Real.exp M := by
              rw [Real.exp_log hlogx_pos, ← Real.rpow_def_of_pos hlogx_pos]
      have hconst_le : 25 * Real.exp 1 * Real.exp M ≤ C := le_max_right _ _
      calc (((Finset.Icc 1 ⌊x⌋₊).filter
              (fun n ↦ ¬ q ∣ ArithmeticFunction.sigma 1 n)).card : ℝ)
          ≤ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, sigmaAvoidIndicator q n := hcard_le_sum
        _ ≤ (24 * 1 + 1) * Real.exp 1 * (x / Real.log x) *
              Real.exp (∑ p ∈ Pretentious.primesInRange 0 x, sigmaAvoidIndicator q p / (p : ℝ)) :=
            hHT
        _ ≤ (24 * 1 + 1) * Real.exp 1 * (x / Real.log x) *
              (Real.log x / (Real.log x) ^ ((q.totient : ℝ)⁻¹) * Real.exp M) :=
            mul_le_mul_of_nonneg_left hexp_ub (by positivity)
        _ = (25 * Real.exp 1 * Real.exp M) * x / (Real.log x) ^ ((q.totient : ℝ)⁻¹) := by
            field_simp [hlogx_pos.ne', hrpow_pos.ne']
            ring
        _ ≤ C * x / (Real.log x) ^ ((q.totient : ℝ)⁻¹) :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right hconst_le hx_pos.le) hrpow_pos.le

end Nat
