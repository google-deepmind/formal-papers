/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.PadicValNat
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# Legendre's Formula, Central Binomial 2-adic Valuations, and Stirling Valuation Trees

This module develops $p$-adic valuations of factorials, central binomial coefficients, and Stirling
numbers of the second kind on canonical $\mathbb{N}$ carriers, together with the canonical open
conjecture predicate for the Amdeberhan--Manna--Moll (2008) dyadic valuation-tree phenomenon.
All results are proved unconditionally under standard Lean axioms:

1. **Legendre's formula and central binomial $2$-adic valuation**: base-$p$ digit-sum and
   floor-quotient series forms of `padicValNat p n.factorial` for primes $p$, Kummer's $2$-adic
   valuation identity `padicValNat 2 n.centralBinom = (Nat.digits 2 n).sum`, and exact $2$-adic
   valuation $1$ at $n = 2^k$.
2. **Exact $2$-adic valuations of `Nat.stirlingSecond n k` for $1 \le k \le 4$**: algebraic closed
   forms and exact parity formulas for $v_2(S(n, k))$ on the natural domain $k \le n$.
3. **Canonical Amdeberhan--Manna--Moll (2008) conjecture**: level-$m$ dyadic congruence classes
   `PaperLib.Nat.stirlingCongruenceClass`, terminality predicate
   `PaperLib.Nat.IsStirlingTerminalClass`, recursive nonterminal residue representatives
   `PaperLib.Nat.stirlingNonterminalRes`, the canonical open-conjecture predicate
   `PaperLib.Nat.AmdeberhanMannaMollStirlingConjecture`, unconditional proofs for $1 \le k \le 4$,
   and concrete evaluations.

## Main definitions

- `PaperLib.Nat.stirlingCongruenceClass`: shifted dyadic arithmetic progressions
  $C_{m, j}^{(k)} = \{n \ge k : n = 2^m i + j\}$.
- `PaperLib.Nat.IsStirlingTerminalClass`: constancy of $n \mapsto v_2(S(n, k))$ on $C_{m, j}^{(k)}$.
- `PaperLib.Nat.stirlingNonterminalRes`: finite set of nonterminal residue representatives
  $< 2^m$ at level $m$.
- `PaperLib.Nat.SatisfiesAmdeberhanMannaMollAt`: eventual stabilization and binary-splitting
  property at fixed $k$.
- `PaperLib.Nat.AmdeberhanMannaMollStirlingConjecture`: canonical open-conjecture `Prop` predicate
  asserting `PaperLib.Nat.SatisfiesAmdeberhanMannaMollAt k` for all $k \ge 1$.

## Main results

- `PaperLib.Nat.sub_one_mul_padicValNat_factorial`,
  `PaperLib.Nat.padicValNat_factorial_eq_sum_div`: Legendre's formula in digit-sum and
  floor-quotient series form.
- `PaperLib.Nat.padicValNat_two_centralBinom`,
  `PaperLib.Nat.padicValNat_two_centralBinom_two_pow`,
  `PaperLib.Nat.odd_centralBinom_two_pow_div_two`: $2$-adic valuations and parity properties of
  central binomial coefficients.
- `PaperLib.Nat.padicValNat_two_stirlingSecond_one`, `PaperLib.Nat.stirlingSecond_two_formula`,
  `PaperLib.Nat.padicValNat_two_stirlingSecond_two`, `PaperLib.Nat.stirlingSecond_three_formula`,
  `PaperLib.Nat.padicValNat_two_stirlingSecond_three`, `PaperLib.Nat.stirlingSecond_four_formula`,
  `PaperLib.Nat.padicValNat_two_stirlingSecond_four`: closed forms and $2$-adic valuations of
  `Nat.stirlingSecond n k` for $1 \le k \le 4$.
- `PaperLib.Nat.mem_stirlingNonterminalRes_iff`,
  `PaperLib.Nat.stirlingNonterminalRes_eq_empty_of_eq_empty`: characterization and empty-level
  stabilization of nonterminal residue sets.
- `PaperLib.Nat.satisfiesAmdeberhanMannaMollAt_of_le_four`: unconditional verification of the
  Amdeberhan--Manna--Moll property for $1 \le k \le 4$.

## References

- E. E. Kummer, *Über die Ergänzungssätze zu den allgemeinen Reciprocitätsgesetzen*,
  J. Reine Angew. Math. **44** (1852), 93--146, doi:10.1515/crll.1852.44.93.
- G. H. Hardy and E. M. Wright, *An Introduction to the Theory of Numbers*, 6th ed.,
  Oxford University Press, 2008, ISBN 978-0-19-921986-5.
- T. Amdeberhan, D. Manna, and V. H. Moll, *The 2-adic valuation of Stirling numbers*,
  Experiment. Math. **17** (2008), no. 1, 69--82.
* Shubham, *The 2-adic valuation of the general degree 2 polynomial in 2 variables*,
  arXiv:2203.02197 (2022) (source licensed under CC BY 4.0).

## Tags

p-adic valuation, Legendre's formula, central binomial coefficient, Stirling numbers,
Amdeberhan--Manna--Moll conjecture
-/

public section

namespace PaperLib.Nat

open _root_.Nat

private lemma padicValNat_eq_of_dvd_of_not_dvd {p k n : ℕ} (hp : p ≠ 1) (hn : n ≠ 0)
    (hdvd : p ^ k ∣ n) (hndvd : ¬ p ^ (k + 1) ∣ n) : padicValNat p n = k := by
  have hle : k ≤ padicValNat p n := by
    rwa [padicValNat_def, ← pow_dvd_iff_le_multiplicity hp hn]
  have hlt : padicValNat p n < k + 1 := lt_of_not_ge fun hge ↦
    hndvd ((pow_dvd_iff_le_multiplicity hp hn).mpr (padicValNat_def ▸ hge))
  omega

private lemma padicValNat_two_eq_zero_of_not_dvd {n : ℕ} (h : ¬ 2 ∣ n) :
    padicValNat 2 n = 0 := by
  rw [padicValNat_def, multiplicity_eq_zero_of_not_dvd h]

private lemma padicValNat_two_eq_two_of_mod_eight {n : ℕ} (hmod : n ≡ 4 [MOD 8]) :
    padicValNat 2 n = 2 := by
  have hmod8 : n % 8 = 4 := hmod
  have hne : n ≠ 0 := fun hn ↦ by subst hn; omega
  have hdvd4 : 2 ^ 2 ∣ n := ⟨n / 4, by omega⟩
  have hndvd8 : ¬ 2 ^ 3 ∣ n := fun h8 ↦ by
    rw [show (2 ^ 3 : ℕ) = 8 by norm_num] at h8
    exact absurd (_root_.Nat.dvd_iff_mod_eq_zero.mp h8) (by omega)
  exact padicValNat_eq_of_dvd_of_not_dvd (by decide) hne hdvd4 hndvd8

private lemma padicValNat_two_of_mul_mod_eight {c s : ℕ} (hc2 : 2 ∣ c) (hc4 : ¬ 4 ∣ c)
    (hmod : c * s ≡ 4 [MOD 8]) : padicValNat 2 s = 1 := by
  rcases hc2 with ⟨m, rfl⟩
  have hm_ndvd : ¬ 2 ∣ m := fun hm ↦ hc4 (by rcases hm with ⟨q, rfl⟩; exact ⟨q, by ring⟩)
  have hmul_val : padicValNat 2 (2 * (m * s)) = 2 := by
    rw [← mul_assoc]
    exact padicValNat_two_eq_two_of_mod_eight hmod
  have hms_ne : m * s ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero, padicValNat_def, multiplicity_zero_right] at hmul_val
    omega
  have hm_ne : m ≠ 0 := left_ne_zero_of_mul hms_ne
  have hs_ne : s ≠ 0 := right_ne_zero_of_mul hms_ne
  have hprime2 : Fact (Nat.Prime 2) := ⟨_root_.Nat.prime_two⟩
  rw [padicValNat_def, multiplicity_base_mul (by decide) hms_ne,
    multiplicity_mul hm_ne hs_ne, multiplicity_eq_zero_of_not_dvd hm_ndvd, zero_add] at hmul_val
  rw [padicValNat_def]
  omega

/-! ### 1. Legendre's Formula and Central Binomial 2-adic Valuations -/

section LegendreAndCentralBinom

/-- Legendre's digit-sum identity: for every prime $p$ and $n \in \mathbb{N}$,
$(p - 1)\,v_p(n!) = n - s_p(n)$, where $s_p(n)$ is the sum of base-$p$ digits of $n$. -/
theorem sub_one_mul_padicValNat_factorial {p : ℕ} (hp : p.Prime) (n : ℕ) :
    (p - 1) * padicValNat p n.factorial = n - (p.digits n).sum := by
  rw [padicValNat_def]
  exact hp.sub_one_mul_multiplicity_factorial

/-- Legendre's floor-quotient series: for every prime $p$ and $n \in \mathbb{N}$,
$v_p(n!) = \sum_{k=1}^{\lfloor \log_p n \rfloor + 1} \lfloor n / p^k \rfloor$. -/
theorem padicValNat_factorial_eq_sum_div {p : ℕ} (hp : p.Prime) (n : ℕ) :
    padicValNat p n.factorial = ∑ k ∈ Finset.Icc 1 (_root_.Nat.log p n + 1), n / p ^ k := by
  have hp_fact : Fact p.Prime := ⟨hp⟩
  rw [padicValNat_def, multiplicity_factorial (b := _root_.Nat.log p n + 2) (by omega),
    show _root_.Nat.log p n + 2 = Order.succ (_root_.Nat.log p n + 1) from rfl,
    Finset.Ico_succ_right_eq_Icc]

/-- Kummer's $2$-adic valuation of the central binomial coefficient:
$v_2\binom{2n}{n} = s_2(n)$, the sum of binary digits of $n$. -/
theorem padicValNat_two_centralBinom (n : ℕ) :
    padicValNat 2 n.centralBinom = (_root_.Nat.digits 2 n).sum := by
  rcases _root_.Nat.eq_zero_or_pos n with rfl | hn
  · simp [padicValNat_def]
  · have h2 : Fact (Nat.Prime 2) := ⟨_root_.Nat.prime_two⟩
    have hkum := sub_one_mul_multiplicity_choose_eq_sub_sum_digits' (p := 2) (k := n) (n := n)
    have hdig : (_root_.Nat.digits 2 (n + n)).sum = (_root_.Nat.digits 2 n).sum := by
      rw [← two_mul, digits_base_mul one_lt_two hn, List.sum_cons, zero_add]
    have hs : (_root_.Nat.digits 2 n).sum ≤
        (_root_.Nat.digits 2 n).sum + (_root_.Nat.digits 2 n).sum :=
      _root_.Nat.le_add_right _ _
    rw [padicValNat_def, centralBinom_eq_two_mul_choose, two_mul]
    rw [show (2 - 1 : ℕ) * multiplicity 2 ((n + n).choose n) =
        multiplicity 2 ((n + n).choose n) by omega] at hkum
    rw [hkum, hdig]
    omega

/-- When $n = 2^k$ is a power of $2$, the $2$-adic valuation of $\binom{2 \cdot 2^k}{2^k}$ is
exactly $1$. -/
theorem padicValNat_two_centralBinom_two_pow (k : ℕ) :
    padicValNat 2 (2 ^ k).centralBinom = 1 := by
  have hdig : _root_.Nat.digits 2 (2 ^ k) = List.replicate k 0 ++ [1] := by
    have hmul := digits_base_pow_mul (b := 2) (k := k) (m := 1) one_lt_two one_pos
    simpa only [mul_one, digits_of_lt 2 1 one_ne_zero one_lt_two] using hmul
  rw [padicValNat_two_centralBinom, hdig]
  simp

/-- When $n = 2^k$ is a power of $2$, $\binom{2 \cdot 2^k}{2^k} / 2$ is odd. -/
theorem odd_centralBinom_two_pow_div_two (k : ℕ) :
    Odd ((2 ^ k).centralBinom / 2) := by
  have hdvd : 2 ∣ (2 ^ k).centralBinom :=
    _root_.Nat.two_dvd_centralBinom_of_one_le (pow_pos two_pos k)
  rw [← not_even_iff_odd, even_iff_two_dvd]
  intro h2
  have h4 : 2 ^ 2 ∣ (2 ^ k).centralBinom := by
    rcases h2 with ⟨m, hm⟩
    refine ⟨m, ?_⟩
    calc
      (2 ^ k).centralBinom = 2 * ((2 ^ k).centralBinom / 2) :=
        (_root_.Nat.mul_div_cancel' hdvd).symm
      _ = 2 * (2 * m) := by rw [hm]
      _ = 2 ^ 2 * m := by ring
  have hval := padicValNat_two_centralBinom_two_pow k
  rw [padicValNat_def] at hval
  have hle : 2 ≤ multiplicity 2 (2 ^ k).centralBinom :=
    (pow_dvd_iff_le_multiplicity (by decide) (centralBinom_ne_zero _)).mp h4
  omega

-- Sharpness of `Nat.two_dvd_centralBinom_of_one_le`: at `n = 0`, `centralBinom 0 = 1` is odd.
example : ¬ 2 ∣ _root_.Nat.centralBinom 0 := by decide

end LegendreAndCentralBinom

/-! ### 2. Exact 2-adic Valuations of Stirling Numbers of the Second Kind for `1 ≤ k ≤ 4` -/

section LowKStirling

/-- For every $n \ge 1$, $v_2(S(n, 1)) = 0$. -/
theorem padicValNat_two_stirlingSecond_one (n : ℕ) (hn : 1 ≤ n) :
    padicValNat 2 (_root_.Nat.stirlingSecond n 1) = 0 := by
  obtain ⟨m, rfl⟩ := _root_.Nat.exists_eq_add_of_le' hn
  rw [stirlingSecond_one_right, padicValNat_def, multiplicity_one_right]

/-- Exact closed form for $S(n, 2)$: for every $n \ge 1$, $S(n, 2) = 2^{n-1} - 1$. -/
theorem stirlingSecond_two_formula (n : ℕ) (hn : 1 ≤ n) :
    _root_.Nat.stirlingSecond n 2 = 2 ^ (n - 1) - 1 := by
  obtain ⟨m, rfl⟩ := _root_.Nat.exists_eq_add_of_le' hn
  induction m with
  | zero => simp [stirlingSecond]
  | succ m ih =>
    rw [show m + 1 + 1 = (m + 1) + 1 from rfl, stirlingSecond_succ_succ]
    rw [ih (by omega), stirlingSecond_one_right]
    simp only [_root_.Nat.add_sub_cancel]
    have hpow : 1 ≤ 2 ^ m := _root_.Nat.one_le_pow m 2 two_pos
    rw [pow_succ']
    omega

/-- For every $n \ge 2$, $v_2(S(n, 2)) = 0$. -/
theorem padicValNat_two_stirlingSecond_two (n : ℕ) (hn : 2 ≤ n) :
    padicValNat 2 (_root_.Nat.stirlingSecond n 2) = 0 := by
  rw [stirlingSecond_two_formula n (by omega)]
  have h2 : 2 ∣ 2 ^ (n - 1) := dvd_pow_self 2 (by omega)
  have hpos : 2 ≤ 2 ^ (n - 1) := by
    calc
      2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ (n - 1) := _root_.Nat.pow_le_pow_right two_pos (by omega)
  rcases h2 with ⟨q, hq⟩
  have hndvd : ¬ 2 ∣ 2 ^ (n - 1) - 1 := by
    rw [hq]
    omega
  exact padicValNat_two_eq_zero_of_not_dvd hndvd

/-- Exact identity for $S(n, 3)$: for every $n \ge 1$,
$2\,S(n, 3) + 2^n = 3^{n-1} + 1$. -/
theorem stirlingSecond_three_formula (n : ℕ) (hn : 1 ≤ n) :
    2 * _root_.Nat.stirlingSecond n 3 + 2 ^ n = 3 ^ (n - 1) + 1 := by
  obtain ⟨m, rfl⟩ := _root_.Nat.exists_eq_add_of_le' hn
  induction m with
  | zero => simp [stirlingSecond]
  | succ m ih =>
    have hm1 : 1 ≤ m + 1 := by omega
    have ih' := ih hm1
    have h2 := stirlingSecond_two_formula (m + 1) hm1
    have hpow2 : 1 ≤ 2 ^ m := _root_.Nat.one_le_pow m 2 two_pos
    rw [show m + 1 + 1 = (m + 1) + 1 from rfl, stirlingSecond_succ_succ]
    simp only [_root_.Nat.add_sub_cancel] at ih' h2 ⊢
    zify [hpow2] at ih' h2 ⊢
    calc
      (2 : ℤ) * (3 * (_root_.Nat.stirlingSecond (m + 1) 3 : ℤ) +
          (_root_.Nat.stirlingSecond (m + 1) 2 : ℤ)) + 2 ^ (m + 2)
        = 3 * (2 * (_root_.Nat.stirlingSecond (m + 1) 3 : ℤ) + 2 ^ (m + 1)) +
            2 * (_root_.Nat.stirlingSecond (m + 1) 2 : ℤ) - 3 * 2 ^ (m + 1) + 2 ^ (m + 2) := by ring
      _ = 3 * (3 ^ m + 1) + 2 * (2 ^ m - 1) - 3 * 2 ^ (m + 1) + 2 ^ (m + 2) := by
          rw [ih', h2]
      _ = 3 ^ (m + 1) + 1 := by ring

private lemma three_pow_even_mod_four {t : ℕ} : 3 ^ (2 * t) ≡ 1 [MOD 4] := by
  rw [pow_mul, show (3 ^ 2 : ℕ) = 9 by norm_num, ModEq, _root_.Nat.pow_mod]
  norm_num

private lemma three_pow_odd_mod_eight {t : ℕ} : 3 ^ (2 * t + 1) ≡ 3 [MOD 8] := by
  rw [pow_succ, pow_mul, show (3 ^ 2 : ℕ) = 9 by norm_num, ModEq, _root_.Nat.mul_mod,
    _root_.Nat.pow_mod]
  norm_num

/-- Exact $2$-adic valuation of $S(n, 3)$ for $n \ge 3$:
$v_2(S(n, 3)) = 1$ if $n$ is even, and $0$ if $n$ is odd. -/
theorem padicValNat_two_stirlingSecond_three (n : ℕ) (hn : 3 ≤ n) :
    padicValNat 2 (_root_.Nat.stirlingSecond n 3) = if Even n then 1 else 0 := by
  have hform := stirlingSecond_three_formula n (by omega)
  have h8 : 8 ∣ 2 ^ n := by
    rw [show (8 : ℕ) = 2 ^ 3 by norm_num]
    exact _root_.Nat.pow_dvd_pow 2 hn
  by_cases heven : Even n
  · rw [ite_eq_left heven]
    rcases heven with ⟨t, rfl⟩
    have hn_sub : t + t - 1 = 2 * (t - 1) + 1 := by omega
    have hmod3 : 3 ^ (t + t - 1) + 1 ≡ 4 [MOD 8] := by
      rw [hn_sub]
      exact (three_pow_odd_mod_eight (t := t - 1)).add_right 1
    have hmod2 : 2 * _root_.Nat.stirlingSecond (t + t) 3 + 2 ^ (t + t) ≡ 4 [MOD 8] :=
      hform ▸ hmod3
    have hmul_mod : 2 * _root_.Nat.stirlingSecond (t + t) 3 ≡ 4 [MOD 8] := by
      have hsub := hmod2
      rw [ModEq, _root_.Nat.add_mod, _root_.Nat.dvd_iff_mod_eq_zero.mp h8, add_zero,
        _root_.Nat.mod_mod] at hsub
      exact hsub
    exact padicValNat_two_of_mul_mod_eight (dvd_refl 2) (by decide) hmul_mod
  · rw [ite_eq_right heven]
    have hodd : Odd n := not_even_iff_odd.mp heven
    rcases hodd with ⟨t, rfl⟩
    have hmod3 : 3 ^ (2 * t + 1 - 1) + 1 ≡ 2 [MOD 4] := by
      rw [_root_.Nat.add_sub_cancel]
      exact three_pow_even_mod_four.add_right 1
    have h4 : 4 ∣ 2 ^ (2 * t + 1) := dvd_trans (by decide : 4 ∣ 8) h8
    have hndvd : ¬ 2 ∣ _root_.Nat.stirlingSecond (2 * t + 1) 3 := fun hd ↦ by
      have h4s : 4 ∣ 2 * _root_.Nat.stirlingSecond (2 * t + 1) 3 := by
        rcases hd with ⟨q, hq⟩
        exact ⟨q, by rw [hq]; ring⟩
      have h4sum : 4 ∣ 3 ^ (2 * t + 1 - 1) + 1 := hform ▸ dvd_add h4s h4
      exact absurd (_root_.Nat.dvd_iff_mod_eq_zero.mp h4sum) (by
        have hmod2 : (3 ^ (2 * t + 1 - 1) + 1) % 4 = 2 := hmod3
        omega)
    exact padicValNat_two_eq_zero_of_not_dvd hndvd

/-- Exact identity for $S(n, 4)$: for every $n \ge 1$,
$6\,S(n, 4) + 3^n + 1 = 4^{n-1} + 3 \cdot 2^{n-1}$. -/
theorem stirlingSecond_four_formula (n : ℕ) (hn : 1 ≤ n) :
    6 * _root_.Nat.stirlingSecond n 4 + 3 ^ n + 1 = 4 ^ (n - 1) + 3 * 2 ^ (n - 1) := by
  obtain ⟨m, rfl⟩ := _root_.Nat.exists_eq_add_of_le' hn
  induction m with
  | zero => simp [stirlingSecond]
  | succ m ih =>
    have hm1 : 1 ≤ m + 1 := by omega
    have ih' := ih hm1
    have h3 := stirlingSecond_three_formula (m + 1) hm1
    rw [show m + 1 + 1 = (m + 1) + 1 from rfl, stirlingSecond_succ_succ]
    simp only [_root_.Nat.add_sub_cancel] at ih' h3 ⊢
    zify at ih' h3 ⊢
    calc
      (6 : ℤ) * (4 * (_root_.Nat.stirlingSecond (m + 1) 4 : ℤ) +
          (_root_.Nat.stirlingSecond (m + 1) 3 : ℤ)) + 3 ^ (m + 2) + 1
        = 4 * (6 * (_root_.Nat.stirlingSecond (m + 1) 4 : ℤ) + 3 ^ (m + 1) + 1) +
            3 * (2 * (_root_.Nat.stirlingSecond (m + 1) 3 : ℤ) + 2 ^ (m + 1)) -
            4 * 3 ^ (m + 1) - 4 - 3 * 2 ^ (m + 1) + 3 ^ (m + 2) + 1 := by ring
      _ = 4 * (4 ^ m + 3 * 2 ^ m) + 3 * (3 ^ m + 1) -
            4 * 3 ^ (m + 1) - 4 - 3 * 2 ^ (m + 1) + 3 ^ (m + 2) + 1 := by rw [ih', h3]
      _ = 4 ^ (m + 1) + 3 * 2 ^ (m + 1) := by ring

/-- Exact $2$-adic valuation of $S(n, 4)$ for $n \ge 4$:
$v_2(S(n, 4)) = 1$ if $n$ is odd, and $0$ if $n$ is even. -/
theorem padicValNat_two_stirlingSecond_four (n : ℕ) (hn : 4 ≤ n) :
    padicValNat 2 (_root_.Nat.stirlingSecond n 4) = if Odd n then 1 else 0 := by
  have hform := stirlingSecond_four_formula n (by omega)
  have h8_two : 8 ∣ 2 ^ (n - 1) := by
    rw [show (8 : ℕ) = 2 ^ 3 by norm_num]
    exact _root_.Nat.pow_dvd_pow 2 (by omega)
  have h8_four : 8 ∣ 4 ^ (n - 1) := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
    exact dvd_trans (by decide : 8 ∣ 2 ^ 3) (_root_.Nat.pow_dvd_pow 2 (by omega))
  have h8_rhs : 8 ∣ 4 ^ (n - 1) + 3 * 2 ^ (n - 1) := dvd_add h8_four (dvd_mul_of_dvd_right h8_two 3)
  by_cases hodd : Odd n
  · rw [ite_eq_left hodd]
    rcases hodd with ⟨t, rfl⟩
    have hmod_lhs :
        6 * _root_.Nat.stirlingSecond (2 * t + 1) 4 + (3 ^ (2 * t + 1) + 1) ≡ 0 [MOD 8] := by
      rw [← add_assoc, hform]
      exact _root_.Nat.modEq_zero_iff_dvd.mpr h8_rhs
    have hmod3 : 3 ^ (2 * t + 1) + 1 ≡ 4 [MOD 8] := three_pow_odd_mod_eight.add_right 1
    have hmul_mod : 6 * _root_.Nat.stirlingSecond (2 * t + 1) 4 ≡ 4 [MOD 8] := by
      have h0 : (6 * _root_.Nat.stirlingSecond (2 * t + 1) 4 + (3 ^ (2 * t + 1) + 1)) % 8 = 0 :=
        hmod_lhs
      have h4 : (3 ^ (2 * t + 1) + 1) % 8 = 4 := hmod3
      rw [_root_.Nat.add_mod, h4] at h0
      rw [ModEq]
      omega
    exact padicValNat_two_of_mul_mod_eight (by decide) (by decide) hmul_mod
  · rw [ite_eq_right hodd]
    have heven : Even n := not_odd_iff_even.mp hodd
    rcases heven with ⟨t, rfl⟩
    have h4_rhs : 4 ∣ 4 ^ (t + t - 1) + 3 * 2 ^ (t + t - 1) :=
      dvd_trans (by decide : 4 ∣ 8) h8_rhs
    have hmod3 : 3 ^ (t + t) + 1 ≡ 2 [MOD 4] := by
      rw [← two_mul]
      exact three_pow_even_mod_four.add_right 1
    have hndvd : ¬ 2 ∣ _root_.Nat.stirlingSecond (t + t) 4 := fun hd ↦ by
      have h4s : 4 ∣ 6 * _root_.Nat.stirlingSecond (t + t) 4 := by
        rcases hd with ⟨q, hq⟩
        exact ⟨3 * q, by rw [hq]; ring⟩
      have h4sum : 4 ∣ 3 ^ (t + t) + 1 := by
        have : 6 * _root_.Nat.stirlingSecond (t + t) 4 + (3 ^ (t + t) + 1) =
            4 ^ (t + t - 1) + 3 * 2 ^ (t + t - 1) := by
          rw [← add_assoc]; exact hform
        exact (_root_.Nat.dvd_add_right h4s).mp (this ▸ h4_rhs)
      exact absurd (_root_.Nat.dvd_iff_mod_eq_zero.mp h4sum) (by
        have hmod2 : (3 ^ (t + t) + 1) % 4 = 2 := hmod3
        omega)
    exact padicValNat_two_eq_zero_of_not_dvd hndvd

end LowKStirling

/-! ### 3. Dyadic Stirling Valuation Trees and the Amdeberhan--Manna--Moll (2008) Conjecture -/

section AmdeberhanMannaMoll

/-- The level-$m$ dyadic Stirling congruence class
$C_{m, j}^{(k)} = \{n \in \mathbb{N} : k \le n \text{ and } n = 2^m i + j \text{ for some }
i \in \mathbb{N}\}$. -/
def stirlingCongruenceClass (k m j : ℕ) : Set ℕ :=
  {n : ℕ | k ≤ n ∧ ∃ i : ℕ, n = 2 ^ m * i + j}

/-- Definitional unfolding of `PaperLib.Nat.stirlingCongruenceClass`. -/
theorem stirlingCongruenceClass_def (k m j : ℕ) :
    stirlingCongruenceClass k m j = {n : ℕ | k ≤ n ∧ ∃ i : ℕ, n = 2 ^ m * i + j} := by rfl

/-- Membership characterization for `PaperLib.Nat.stirlingCongruenceClass`. -/
@[grind =]
theorem mem_stirlingCongruenceClass_iff {k m j n : ℕ} :
    n ∈ stirlingCongruenceClass k m j ↔ k ≤ n ∧ ∃ i : ℕ, n = 2 ^ m * i + j := by rfl

/-- When $j < 2^m$, `PaperLib.Nat.stirlingCongruenceClass k m j` agrees with the modular arithmetic
progression $\{n \in \mathbb{N} : k \le n \text{ and } n \equiv j \pmod{2^m}\}$. -/
theorem stirlingCongruenceClass_eq_modEq_of_lt (k : ℕ) {m j : ℕ} (hj : j < 2 ^ m) :
    stirlingCongruenceClass k m j = {n : ℕ | k ≤ n ∧ n ≡ j [MOD 2 ^ m]} := by
  ext n
  simp only [mem_stirlingCongruenceClass_iff, Set.mem_ofPred_eq]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨i, rfl⟩
    rw [ModEq, add_comm, _root_.Nat.add_mul_mod_self_left]
  · intro hmod
    have hrem : n % 2 ^ m = j := by rwa [ModEq, _root_.Nat.mod_eq_of_lt hj] at hmod
    refine ⟨n / 2 ^ m, ?_⟩
    have hdiv := _root_.Nat.div_add_mod n (2 ^ m)
    rw [hrem] at hdiv
    exact hdiv.symm

/-- Every dyadic Stirling congruence class `PaperLib.Nat.stirlingCongruenceClass k m j` is
nonempty. -/
theorem stirlingCongruenceClass_nonempty (k m j : ℕ) :
    (stirlingCongruenceClass k m j).Nonempty := by
  refine ⟨2 ^ m * k + j, mem_stirlingCongruenceClass_iff.mpr ⟨?_, k, rfl⟩⟩
  calc
    k = 1 * k := (one_mul k).symm
    _ ≤ 2 ^ m * k := _root_.Nat.mul_le_mul_right k (_root_.Nat.one_le_pow m 2 two_pos)
    _ ≤ 2 ^ m * k + j := _root_.Nat.le_add_right _ _

/-- Each level-$m$ dyadic Stirling congruence class splits into the union of its two level-$(m+1)$
child classes. -/
theorem stirlingCongruenceClass_eq_union_succ (k m j : ℕ) :
    stirlingCongruenceClass k m j =
      stirlingCongruenceClass k (m + 1) j ∪ stirlingCongruenceClass k (m + 1) (j + 2 ^ m) := by
  ext n
  simp only [Set.mem_union, mem_stirlingCongruenceClass_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨hnk, i, rfl⟩
    rcases even_or_odd' i with ⟨q, rfl | rfl⟩
    · exact Or.inl ⟨hnk, q, by rw [pow_succ']; ring⟩
    · exact Or.inr ⟨hnk, q, by rw [pow_succ']; ring⟩
  · rintro (⟨hnk, i, rfl⟩ | ⟨hnk, i, rfl⟩)
    · exact ⟨hnk, 2 * i, by rw [pow_succ']; ring⟩
    · exact ⟨hnk, 2 * i + 1, by rw [pow_succ']; ring⟩

/-- The two level-$(m+1)$ child classes of `PaperLib.Nat.stirlingCongruenceClass k m j` are
disjoint. -/
theorem disjoint_stirlingCongruenceClass_succ (k m j : ℕ) :
    Disjoint (stirlingCongruenceClass k (m + 1) j)
      (stirlingCongruenceClass k (m + 1) (j + 2 ^ m)) := by
  rw [Set.disjoint_left]
  intro n h1 h2
  rcases mem_stirlingCongruenceClass_iff.mp h1 with ⟨_, i1, hi1⟩
  rcases mem_stirlingCongruenceClass_iff.mp h2 with ⟨_, i2, hi2⟩
  have heq : 2 ^ (m + 1) * i1 + j = 2 ^ (m + 1) * i2 + (j + 2 ^ m) := hi1.symm.trans hi2
  rw [pow_succ'] at heq
  have hpow_pos : 0 < 2 ^ m := pow_pos two_pos m
  have heq2 : 2 ^ m * (2 * i1) = 2 ^ m * (2 * i2 + 1) := by linarith
  have h2i : 2 * i1 = 2 * i2 + 1 := _root_.Nat.mul_left_cancel hpow_pos heq2
  omega

/-- Congruence invariance of `PaperLib.Nat.stirlingCongruenceClass k m j` when both
representatives lie below $k$. -/
theorem stirlingCongruenceClass_eq_of_le_of_modEq {k m j₁ j₂ : ℕ}
    (hj₁ : j₁ ≤ k) (hj₂ : j₂ ≤ k) (h : j₁ ≡ j₂ [MOD 2 ^ m]) :
    stirlingCongruenceClass k m j₁ = stirlingCongruenceClass k m j₂ := by
  have hsub : ∀ {a b : ℕ}, b ≤ k → a ≡ b [MOD 2 ^ m] →
      stirlingCongruenceClass k m a ⊆ stirlingCongruenceClass k m b := by
    intro a b hb hab n hn
    rcases mem_stirlingCongruenceClass_iff.mp hn with ⟨hnk, i, rfl⟩
    refine mem_stirlingCongruenceClass_iff.mpr ⟨hnk, ?_⟩
    have hbn : b ≤ 2 ^ m * i + a := le_trans hb hnk
    have hmod_n : (b : ℤ) ≡ ((2 ^ m * i + a : ℕ) : ℤ) [ZMOD (2 ^ m : ℕ)] := by
      have h1 : 2 ^ m * i + a ≡ a [MOD 2 ^ m] := by
        rw [ModEq, _root_.Nat.mul_add_mod_self_left]
      exact (Int.natCast_modEq_iff.mpr (h1.trans hab)).symm
    have hdvd_z : ((2 ^ m : ℕ) : ℤ) ∣ (((2 ^ m * i + a - b : ℕ) : ℕ) : ℤ) := by
      zify [hbn]
      exact Int.modEq_iff_dvd.mp hmod_n
    rcases Int.natCast_dvd_natCast.mp hdvd_z with ⟨q, hq⟩
    refine ⟨q, ?_⟩
    omega
  exact Set.Subset.antisymm (hsub hj₂ h) (hsub hj₁ h.symm)

/-- A level-$m$ dyadic congruence class `PaperLib.Nat.stirlingCongruenceClass k m j` is terminal
if the $2$-adic valuation $v_2(S(n, k))$ is constant on all $n \in C_{m, j}^{(k)}$. -/
def IsStirlingTerminalClass (k m j : ℕ) : Prop :=
  ∃ v : ℕ, ∀ n ∈ stirlingCongruenceClass k m j, padicValNat 2 (_root_.Nat.stirlingSecond n k) = v

/-- Definitional unfolding of `PaperLib.Nat.IsStirlingTerminalClass`. -/
theorem isStirlingTerminalClass_def (k m j : ℕ) :
    IsStirlingTerminalClass k m j =
      (∃ v : ℕ, ∀ n ∈ stirlingCongruenceClass k m j,
        padicValNat 2 (_root_.Nat.stirlingSecond n k) = v) := by rfl

/-- Unfolding characterization of `PaperLib.Nat.IsStirlingTerminalClass`. -/
@[grind =]
theorem isStirlingTerminalClass_iff {k m j : ℕ} :
    IsStirlingTerminalClass k m j ↔
      ∃ v : ℕ, ∀ n ∈ stirlingCongruenceClass k m j,
        padicValNat 2 (_root_.Nat.stirlingSecond n k) = v := by rfl

/-- Congruence invariance of `PaperLib.Nat.IsStirlingTerminalClass` when both representatives
satisfy $j_1, j_2 \le k$. -/
theorem isStirlingTerminalClass_congr {k m j₁ j₂ : ℕ}
    (hj₁ : j₁ ≤ k) (hj₂ : j₂ ≤ k) (h : j₁ ≡ j₂ [MOD 2 ^ m]) :
    IsStirlingTerminalClass k m j₁ ↔ IsStirlingTerminalClass k m j₂ := by
  simp only [isStirlingTerminalClass_iff, stirlingCongruenceClass_eq_of_le_of_modEq hj₁ hj₂ h]

/-- Terminality passes from a parent class to its left child at level $m + 1$. -/
theorem IsStirlingTerminalClass.mono_succ_left {k m j : ℕ}
    (h : IsStirlingTerminalClass k m j) : IsStirlingTerminalClass k (m + 1) j := by
  rcases h with ⟨v, hv⟩
  refine ⟨v, fun n hn ↦ hv n ?_⟩
  rw [stirlingCongruenceClass_eq_union_succ]
  exact Or.inl hn

/-- Terminality passes from a parent class to its right child $j + 2^m$ at level $m + 1$. -/
theorem IsStirlingTerminalClass.mono_succ_right {k m j : ℕ}
    (h : IsStirlingTerminalClass k m j) : IsStirlingTerminalClass k (m + 1) (j + 2 ^ m) := by
  rcases h with ⟨v, hv⟩
  refine ⟨v, fun n hn ↦ hv n ?_⟩
  rw [stirlingCongruenceClass_eq_union_succ]
  exact Or.inr hn

/-- Recursive canonical residue representatives $< 2^m$ of nonterminal dyadic congruence classes
for $v_2(S(n, k))$ at level $m$. -/
noncomputable def stirlingNonterminalRes (k : ℕ) : ℕ → Finset ℕ
  | 0 => @ite (Finset ℕ) (¬ IsStirlingTerminalClass k 0 0) (Classical.propDecidable _) {0} ∅
  | m + 1 => (stirlingNonterminalRes k m).biUnion fun j ↦
      @Finset.filter ℕ (fun r ↦ ¬ IsStirlingTerminalClass k (m + 1) r) (Classical.decPred _)
        {j, j + 2 ^ m}

/-- Definitional unfolding of `PaperLib.Nat.stirlingNonterminalRes` at level $0$. -/
theorem stirlingNonterminalRes_zero (k : ℕ) :
    stirlingNonterminalRes k 0 =
      @ite (Finset ℕ) (¬ IsStirlingTerminalClass k 0 0) (Classical.propDecidable _) {0} ∅ := by
  rfl

/-- Definitional unfolding of `PaperLib.Nat.stirlingNonterminalRes` at level $m + 1$. -/
theorem stirlingNonterminalRes_succ (k m : ℕ) :
    stirlingNonterminalRes k (m + 1) =
      (stirlingNonterminalRes k m).biUnion fun j ↦
        @Finset.filter ℕ (fun r ↦ ¬ IsStirlingTerminalClass k (m + 1) r) (Classical.decPred _)
          {j, j + 2 ^ m} := by
  rfl

/-- Membership characterization of `PaperLib.Nat.stirlingNonterminalRes k 0`. -/
@[grind =]
theorem mem_stirlingNonterminalRes_zero_iff {k r : ℕ} :
    r ∈ stirlingNonterminalRes k 0 ↔ r = 0 ∧ ¬ IsStirlingTerminalClass k 0 0 := by
  classical
  rw [stirlingNonterminalRes_zero]
  by_cases h : IsStirlingTerminalClass k 0 0
  · simp only [h, not_true_eq_false, ite_false, Finset.notMem_empty, and_false]
  · simp only [h, not_false_eq_true, ite_true, Finset.mem_singleton, and_true]

/-- Membership characterization of `PaperLib.Nat.stirlingNonterminalRes k (m + 1)`. -/
@[grind =]
theorem mem_stirlingNonterminalRes_succ_iff {k m r : ℕ} :
    r ∈ stirlingNonterminalRes k (m + 1) ↔
      (∃ j ∈ stirlingNonterminalRes k m, r = j ∨ r = j + 2 ^ m) ∧
        ¬ IsStirlingTerminalClass k (m + 1) r := by
  rw [stirlingNonterminalRes_succ, Finset.mem_biUnion]
  constructor
  · rintro ⟨j, hj, hr⟩
    rw [@Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hr
    exact ⟨⟨j, hj, hr.1⟩, hr.2⟩
  · rintro ⟨⟨j, hj, hchild⟩, hnt⟩
    refine ⟨j, hj, ?_⟩
    rw [@Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨hchild, hnt⟩

/-- Every residue representative in `PaperLib.Nat.stirlingNonterminalRes k m` is strictly less
than $2^m$. -/
theorem lt_of_mem_stirlingNonterminalRes {k m r : ℕ} (hr : r ∈ stirlingNonterminalRes k m) :
    r < 2 ^ m := by
  induction m generalizing r with
  | zero =>
    rw [mem_stirlingNonterminalRes_zero_iff] at hr
    rw [hr.1, pow_zero]
    exact one_pos
  | succ m ih =>
    rw [mem_stirlingNonterminalRes_succ_iff] at hr
    rcases hr.1 with ⟨j, hj, rfl | rfl⟩
    · exact lt_trans (ih hj) (_root_.Nat.pow_lt_pow_right one_lt_two (_root_.Nat.lt_succ_self m))
    · have hlt := ih hj
      rw [pow_succ']
      omega

/-- Every residue representative in `PaperLib.Nat.stirlingNonterminalRes k m` represents a
nonterminal class at level $m$. -/
theorem not_isStirlingTerminalClass_of_mem_stirlingNonterminalRes {k m r : ℕ}
    (hr : r ∈ stirlingNonterminalRes k m) : ¬ IsStirlingTerminalClass k m r := by
  cases m with
  | zero =>
    rcases mem_stirlingNonterminalRes_zero_iff.mp hr with ⟨rfl, hnt⟩
    exact hnt
  | succ m => exact (mem_stirlingNonterminalRes_succ_iff.mp hr).2

/-- Exact characterization: `PaperLib.Nat.stirlingNonterminalRes k m` consists of all $r < 2^m$
whose level-$m$ dyadic congruence class is nonterminal. -/
theorem mem_stirlingNonterminalRes_iff {k m r : ℕ} :
    r ∈ stirlingNonterminalRes k m ↔ r < 2 ^ m ∧ ¬ IsStirlingTerminalClass k m r := by
  induction m generalizing r with
  | zero =>
    rw [mem_stirlingNonterminalRes_zero_iff, pow_zero, _root_.Nat.lt_one_iff]
    exact ⟨fun ⟨hr, hnt⟩ ↦ ⟨hr, hr ▸ hnt⟩, fun ⟨hr, hnt⟩ ↦ ⟨hr, hr ▸ hnt⟩⟩
  | succ m ih =>
    refine ⟨fun hr ↦ ⟨lt_of_mem_stirlingNonterminalRes hr,
      not_isStirlingTerminalClass_of_mem_stirlingNonterminalRes hr⟩, ?_⟩
    rintro ⟨hr_lt, hr_nt⟩
    rw [mem_stirlingNonterminalRes_succ_iff]
    refine ⟨?_, hr_nt⟩
    by_cases hlt : r < 2 ^ m
    · refine ⟨r, (ih.mpr ⟨hlt, fun ht ↦ hr_nt ht.mono_succ_left⟩), Or.inl rfl⟩
    · have hge : 2 ^ m ≤ r := _root_.Nat.le_of_not_lt hlt
      have hj_lt : r - 2 ^ m < 2 ^ m := by
        rw [pow_succ'] at hr_lt
        omega
      refine ⟨r - 2 ^ m, (ih.mpr ⟨hj_lt, fun ht ↦ ?_⟩),
        Or.inr (_root_.Nat.sub_add_cancel hge).symm⟩
      have ht' := ht.mono_succ_right
      rw [_root_.Nat.sub_add_cancel hge] at ht'
      exact hr_nt ht'

/-- If level $0$ is already terminal, then `PaperLib.Nat.stirlingNonterminalRes k m` is empty for
all $m$. -/
theorem stirlingNonterminalRes_eq_empty_of_isTerminal_zero {k : ℕ}
    (ht : IsStirlingTerminalClass k 0 0) (m : ℕ) : stirlingNonterminalRes k m = ∅ := by
  induction m with
  | zero =>
    ext r
    simp only [mem_stirlingNonterminalRes_zero_iff, Finset.notMem_empty, iff_false, not_and]
    intro _ hnt
    exact hnt ht
  | succ m ih =>
    ext r
    simp only [mem_stirlingNonterminalRes_succ_iff, ih, Finset.notMem_empty, false_and,
      exists_false]

/-- Once `PaperLib.Nat.stirlingNonterminalRes k m₀` is empty, it remains empty for all
$m \ge m_0$. -/
theorem stirlingNonterminalRes_eq_empty_of_eq_empty {k m₀ : ℕ}
    (hempty : stirlingNonterminalRes k m₀ = ∅) {m : ℕ} (hm : m₀ ≤ m) :
    stirlingNonterminalRes k m = ∅ := by
  obtain ⟨d, rfl⟩ := _root_.Nat.exists_eq_add_of_le hm
  induction d with
  | zero => simpa using hempty
  | succ d ih =>
    have hprev := ih (_root_.Nat.le_add_right m₀ d)
    ext r
    rw [← add_assoc]
    simp only [mem_stirlingNonterminalRes_succ_iff, hprev, Finset.notMem_empty, false_and,
      exists_false]

/-- Fixed-$k$ stabilization and binary-splitting property from the Amdeberhan--Manna--Moll (2008)
conjecture: there exist $m_0, \mu \in \mathbb{N}$ such that for all $m \ge m_0$, there are
$\mu$ nonterminal classes at level $m$, and each nonterminal class splits into one terminal child
and one nonterminal child at level $m + 1$.

Reference: T. Amdeberhan, D. Manna, and V. H. Moll, *The 2-adic valuation of Stirling numbers*,
Experiment. Math. **17** (2008), no. 1, 69--82. -/
def SatisfiesAmdeberhanMannaMollAt (k : ℕ) : Prop :=
  ∃ m₀ μ : ℕ,
    (∀ m ≥ m₀, (stirlingNonterminalRes k m).card = μ) ∧
    (∀ m ≥ m₀, ∀ j ∈ stirlingNonterminalRes k m,
      (¬ IsStirlingTerminalClass k (m + 1) j ∧ IsStirlingTerminalClass k (m + 1) (j + 2 ^ m)) ∨
      (IsStirlingTerminalClass k (m + 1) j ∧ ¬ IsStirlingTerminalClass k (m + 1) (j + 2 ^ m)))

/-- Definitional unfolding of `PaperLib.Nat.SatisfiesAmdeberhanMannaMollAt`. -/
theorem satisfiesAmdeberhanMannaMollAt_def (k : ℕ) :
    SatisfiesAmdeberhanMannaMollAt k =
      (∃ m₀ μ : ℕ,
        (∀ m ≥ m₀, (stirlingNonterminalRes k m).card = μ) ∧
        (∀ m ≥ m₀, ∀ j ∈ stirlingNonterminalRes k m,
          (¬ IsStirlingTerminalClass k (m + 1) j ∧
            IsStirlingTerminalClass k (m + 1) (j + 2 ^ m)) ∨
          (IsStirlingTerminalClass k (m + 1) j ∧
            ¬ IsStirlingTerminalClass k (m + 1) (j + 2 ^ m)))) := by rfl

/-- Unfolding characterization of `PaperLib.Nat.SatisfiesAmdeberhanMannaMollAt`. -/
theorem satisfiesAmdeberhanMannaMollAt_iff (k : ℕ) :
    SatisfiesAmdeberhanMannaMollAt k ↔
      ∃ m₀ μ : ℕ,
        (∀ m ≥ m₀, (stirlingNonterminalRes k m).card = μ) ∧
        (∀ m ≥ m₀, ∀ j ∈ stirlingNonterminalRes k m,
          (¬ IsStirlingTerminalClass k (m + 1) j ∧
            IsStirlingTerminalClass k (m + 1) (j + 2 ^ m)) ∨
          (IsStirlingTerminalClass k (m + 1) j ∧
            ¬ IsStirlingTerminalClass k (m + 1) (j + 2 ^ m))) := by rfl

/-- **The Amdeberhan--Manna--Moll (2008) Conjecture** on the $2$-adic valuation of Stirling
numbers of the second kind: for every $k \ge 1$, the dyadic valuation tree of
$n \mapsto v_2(S(n, k))$ eventually stabilizes to a constant number $\mu(k)$ of nonterminal
congruence classes per level, each splitting into one terminal and one nonterminal subclass.

Reference: T. Amdeberhan, D. Manna, and V. H. Moll, *The 2-adic valuation of Stirling numbers*,
Experiment. Math. **17** (2008), no. 1, 69--82. -/
def AmdeberhanMannaMollStirlingConjecture : Prop :=
  ∀ k ≥ 1, SatisfiesAmdeberhanMannaMollAt k

/-- Definitional unfolding of `PaperLib.Nat.AmdeberhanMannaMollStirlingConjecture`. -/
theorem amdeberhanMannaMollStirlingConjecture_def :
    AmdeberhanMannaMollStirlingConjecture =
      (∀ k ≥ 1, SatisfiesAmdeberhanMannaMollAt k) := by rfl

/-- Unfolding characterization of `PaperLib.Nat.AmdeberhanMannaMollStirlingConjecture`. -/
theorem amdeberhanMannaMollStirlingConjecture_iff :
    AmdeberhanMannaMollStirlingConjecture ↔
      ∀ k ≥ 1, SatisfiesAmdeberhanMannaMollAt k := by rfl

/-- Conditional eliminator: assuming `PaperLib.Nat.AmdeberhanMannaMollStirlingConjecture`, the
Amdeberhan--Manna--Moll stabilization property holds at every $k \ge 1$. -/
theorem AmdeberhanMannaMollStirlingConjecture.at (h : AmdeberhanMannaMollStirlingConjecture)
    {k : ℕ} (hk : 1 ≤ k) : SatisfiesAmdeberhanMannaMollAt k :=
  h k hk

/-! ### 4. Unconditional Base Cases (`1 ≤ k ≤ 4`) and Concrete Evaluations -/

private theorem satisfiesAmdeberhanMannaMollAt_of_empty_level {k m₀ : ℕ}
    (hempty : stirlingNonterminalRes k m₀ = ∅) : SatisfiesAmdeberhanMannaMollAt k := by
  refine ⟨m₀, 0, fun m hm ↦ ?_, fun m hm j hj ↦ ?_⟩
  · rw [stirlingNonterminalRes_eq_empty_of_eq_empty hempty hm, Finset.card_empty]
  · rw [stirlingNonterminalRes_eq_empty_of_eq_empty hempty hm] at hj
    exact False.elim (Finset.notMem_empty j hj)

/-- At $k = 1$, the root class $C_{0, 0}^{(1)}$ is terminal with constant $2$-adic valuation $0$. -/
theorem isStirlingTerminalClass_one_zero : IsStirlingTerminalClass 1 0 0 :=
  ⟨0, fun n hn ↦ padicValNat_two_stirlingSecond_one n (mem_stirlingCongruenceClass_iff.mp hn).1⟩

/-- At $k = 2$, the root class $C_{0, 0}^{(2)}$ is terminal with constant $2$-adic valuation $0$. -/
theorem isStirlingTerminalClass_two_zero : IsStirlingTerminalClass 2 0 0 :=
  ⟨0, fun n hn ↦ padicValNat_two_stirlingSecond_two n (mem_stirlingCongruenceClass_iff.mp hn).1⟩

/-- At $k = 3$, the root class $C_{0, 0}^{(3)}$ is nonterminal. -/
theorem not_isStirlingTerminalClass_three_zero : ¬ IsStirlingTerminalClass 3 0 0 := by
  rintro ⟨v, hv⟩
  have h3 : padicValNat 2 (_root_.Nat.stirlingSecond 3 3) = v :=
    hv 3 ⟨le_refl 3, 3, by simp⟩
  have h4 : padicValNat 2 (_root_.Nat.stirlingSecond 4 3) = v :=
    hv 4 ⟨by omega, 4, by simp⟩
  rw [padicValNat_two_stirlingSecond_three 3 (le_refl 3), ite_eq_right (by decide)] at h3
  rw [padicValNat_two_stirlingSecond_three 4 (by omega), ite_eq_left (by decide)] at h4
  omega

/-- At $k = 3$ and level $1$, the even class $C_{1, 0}^{(3)}$ is terminal with valuation $1$. -/
theorem isStirlingTerminalClass_three_one_zero : IsStirlingTerminalClass 3 1 0 := by
  refine ⟨1, fun n hn ↦ ?_⟩
  rcases mem_stirlingCongruenceClass_iff.mp hn with ⟨hn3, i, rfl⟩
  rw [padicValNat_two_stirlingSecond_three (2 ^ 1 * i + 0) hn3,
    ite_eq_left ⟨i, by simp [two_mul]⟩]

/-- At $k = 3$ and level $1$, the odd class $C_{1, 1}^{(3)}$ is terminal with valuation $0$. -/
theorem isStirlingTerminalClass_three_one_one : IsStirlingTerminalClass 3 1 1 := by
  refine ⟨0, fun n hn ↦ ?_⟩
  rcases mem_stirlingCongruenceClass_iff.mp hn with ⟨hn3, i, rfl⟩
  rw [padicValNat_two_stirlingSecond_three (2 ^ 1 * i + 1) hn3,
    ite_eq_right (by simpa only [pow_one] using not_even_two_mul_add_one i)]

/-- At $k = 3$, the level-$0$ nonterminal residue set is `{0}`. -/
theorem stirlingNonterminalRes_three_zero : stirlingNonterminalRes 3 0 = {0} := by
  ext r
  simp only [mem_stirlingNonterminalRes_zero_iff, Finset.mem_singleton,
    not_isStirlingTerminalClass_three_zero, not_false_eq_true, and_true]

/-- At $k = 3$, the level-$1$ nonterminal residue set is empty. -/
theorem stirlingNonterminalRes_three_one : stirlingNonterminalRes 3 1 = ∅ := by
  ext r
  simp only [mem_stirlingNonterminalRes_succ_iff, stirlingNonterminalRes_three_zero,
    Finset.mem_singleton, exists_eq_left, pow_zero, zero_add, Finset.notMem_empty, iff_false,
    not_and, not_not]
  rintro (rfl | rfl)
  · exact isStirlingTerminalClass_three_one_zero
  · exact isStirlingTerminalClass_three_one_one

/-- At $k = 4$, the root class $C_{0, 0}^{(4)}$ is nonterminal. -/
theorem not_isStirlingTerminalClass_four_zero : ¬ IsStirlingTerminalClass 4 0 0 := by
  rintro ⟨v, hv⟩
  have h4 : padicValNat 2 (_root_.Nat.stirlingSecond 4 4) = v :=
    hv 4 ⟨le_refl 4, 4, by simp⟩
  have h5 : padicValNat 2 (_root_.Nat.stirlingSecond 5 4) = v :=
    hv 5 ⟨by omega, 5, by simp⟩
  rw [padicValNat_two_stirlingSecond_four 4 (le_refl 4), ite_eq_right (by decide)] at h4
  rw [padicValNat_two_stirlingSecond_four 5 (by omega), ite_eq_left (by decide)] at h5
  omega

/-- At $k = 4$ and level $1$, the even class $C_{1, 0}^{(4)}$ is terminal with valuation $0$. -/
theorem isStirlingTerminalClass_four_one_zero : IsStirlingTerminalClass 4 1 0 := by
  refine ⟨0, fun n hn ↦ ?_⟩
  rcases mem_stirlingCongruenceClass_iff.mp hn with ⟨hn4, i, rfl⟩
  rw [padicValNat_two_stirlingSecond_four (2 ^ 1 * i + 0) hn4,
    ite_eq_right (not_odd_iff_even.mpr ⟨i, by simp [two_mul]⟩)]

/-- At $k = 4$ and level $1$, the odd class $C_{1, 1}^{(4)}$ is terminal with valuation $1$. -/
theorem isStirlingTerminalClass_four_one_one : IsStirlingTerminalClass 4 1 1 := by
  refine ⟨1, fun n hn ↦ ?_⟩
  rcases mem_stirlingCongruenceClass_iff.mp hn with ⟨hn4, i, rfl⟩
  rw [padicValNat_two_stirlingSecond_four (2 ^ 1 * i + 1) hn4, ite_eq_left ⟨i, by simp⟩]

/-- At $k = 4$, the level-$0$ nonterminal residue set is `{0}`. -/
theorem stirlingNonterminalRes_four_zero : stirlingNonterminalRes 4 0 = {0} := by
  ext r
  simp only [mem_stirlingNonterminalRes_zero_iff, Finset.mem_singleton,
    not_isStirlingTerminalClass_four_zero, not_false_eq_true, and_true]

/-- At $k = 4$, the level-$1$ nonterminal residue set is empty. -/
theorem stirlingNonterminalRes_four_one : stirlingNonterminalRes 4 1 = ∅ := by
  ext r
  simp only [mem_stirlingNonterminalRes_succ_iff, stirlingNonterminalRes_four_zero,
    Finset.mem_singleton, exists_eq_left, pow_zero, zero_add, Finset.notMem_empty, iff_false,
    not_and, not_not]
  rintro (rfl | rfl)
  · exact isStirlingTerminalClass_four_one_zero
  · exact isStirlingTerminalClass_four_one_one

/-- Unconditional verification of `PaperLib.Nat.SatisfiesAmdeberhanMannaMollAt` at $k = 1$. -/
theorem satisfiesAmdeberhanMannaMollAt_one : SatisfiesAmdeberhanMannaMollAt 1 :=
  satisfiesAmdeberhanMannaMollAt_of_empty_level
    (stirlingNonterminalRes_eq_empty_of_isTerminal_zero isStirlingTerminalClass_one_zero 0)

/-- Unconditional verification of `PaperLib.Nat.SatisfiesAmdeberhanMannaMollAt` at $k = 2$. -/
theorem satisfiesAmdeberhanMannaMollAt_two : SatisfiesAmdeberhanMannaMollAt 2 :=
  satisfiesAmdeberhanMannaMollAt_of_empty_level
    (stirlingNonterminalRes_eq_empty_of_isTerminal_zero isStirlingTerminalClass_two_zero 0)

/-- Unconditional verification of `PaperLib.Nat.SatisfiesAmdeberhanMannaMollAt` at $k = 3$. -/
theorem satisfiesAmdeberhanMannaMollAt_three : SatisfiesAmdeberhanMannaMollAt 3 :=
  satisfiesAmdeberhanMannaMollAt_of_empty_level stirlingNonterminalRes_three_one

/-- Unconditional verification of `PaperLib.Nat.SatisfiesAmdeberhanMannaMollAt` at $k = 4$. -/
theorem satisfiesAmdeberhanMannaMollAt_four : SatisfiesAmdeberhanMannaMollAt 4 :=
  satisfiesAmdeberhanMannaMollAt_of_empty_level stirlingNonterminalRes_four_one

/-- Unconditional base cases of the Amdeberhan--Manna--Moll conjecture for all $1 \le k \le 4$. -/
theorem satisfiesAmdeberhanMannaMollAt_of_le_four {k : ℕ} (hk1 : 1 ≤ k) (hk4 : k ≤ 4) :
    SatisfiesAmdeberhanMannaMollAt k := by
  interval_cases k
  · exact satisfiesAmdeberhanMannaMollAt_one
  · exact satisfiesAmdeberhanMannaMollAt_two
  · exact satisfiesAmdeberhanMannaMollAt_three
  · exact satisfiesAmdeberhanMannaMollAt_four

-- Concrete Stirling and 2-adic valuation sanity checks for `1 ≤ k ≤ 4`.
example : _root_.Nat.stirlingSecond 4 3 = 6 := by decide

example : padicValNat 2 (_root_.Nat.stirlingSecond 4 3) = 1 := by
  rw [padicValNat_two_stirlingSecond_three 4 (by omega), ite_eq_left (by decide)]

example : padicValNat 2 (_root_.Nat.stirlingSecond 5 4) = 1 := by
  rw [padicValNat_two_stirlingSecond_four 5 (by omega), ite_eq_left (by decide)]

end AmdeberhanMannaMoll

end PaperLib.Nat
