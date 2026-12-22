module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Data.Nat.Factorial.Basic

import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Gould's Sequence and Signed Stirling Falling-Factorial Expansion

This module develops Gould's sequence `G(k) = ∑_{i=0}^k (Nat.choose k i % 2)` (counting odd
binomial coefficients in row `k` of Pascal's triangle), its binary-digit power identity
`G(k) = 2 ^ (Nat.digits 2 k).sum`, its factorial-gcd quotient identity
`G(k) = 2 ^ k / Nat.gcd (2 ^ k) k!` together with the odd factorial denominator
`μ(k) = k! / Nat.gcd (2 ^ k) k!`, and the signed Stirling-number-of-the-first-kind expansion of
the descending factorial `n.descFactorial d`, all proved under standard Lean axioms.

## Main definitions

* `PaperLib.Nat.gould`: the number of odd binomial coefficients in row `k` of Pascal's triangle.
* `PaperLib.Nat.oddFactorialDenom`: the odd part `k! / gcd(2^k, k!)` of `k!`.
* `PaperLib.Nat.signedStirlingFirst`: the signed Stirling number of the first kind
  `(-1)^(n - k) * Nat.stirlingFirst n k`.

## Main results

* `PaperLib.Nat.gould_mul_two` and `PaperLib.Nat.gould_mul_two_add_one`: binary recurrences for
  Gould's sequence.
* `PaperLib.Nat.gould_eq_two_pow_sum_digits`: `gould k = 2 ^ (Nat.digits 2 k).sum`.
* `PaperLib.Nat.gould_eq_two_pow_div_gcd`: `gould k = 2 ^ k / Nat.gcd (2 ^ k) k.factorial`.
* `PaperLib.Nat.gould_div_oddFactorialDenom`: `(gould k : ℝ) / oddFactorialDenom k = 2 ^ k / k!`.
* `PaperLib.Nat.descFactorial_eq_sum_pow_mul_signedStirlingFirst`: expansion of `n.descFactorial d`
  in powers of `n` weighted by signed Stirling numbers of the first kind.

## References

* J. W. L. Glaisher, "On the residue of a binomial-theorem coefficient with respect to a prime
  modulus", *The Quarterly Journal of Pure and Applied Mathematics* **30** (1899), 150–156.
* R. L. Graham, D. E. Knuth, and O. Patashnik, *Concrete Mathematics*, 2nd ed., Addison-Wesley,
  1994, ISBN 978-0-201-55802-9, Sections 5.2 and 6.1.
* Daniel García Solla, *On the time complexity analysis of numerical percolation threshold
  estimation*, arXiv:2410.11874 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Nat

open Finset

/-- Gould's sequence (OEIS A001316): the count of odd binomial coefficients in row `k` of Pascal's
triangle, given by `∑ i ∈ Finset.range (k + 1), k.choose i % 2`. -/
def gould (k : ℕ) : ℕ :=
  ∑ i ∈ range (k + 1), k.choose i % 2

/-- The odd part of `k!` (OEIS A049606), given by `k! / Nat.gcd (2 ^ k) k!`. -/
def oddFactorialDenom (k : ℕ) : ℕ :=
  k.factorial / _root_.Nat.gcd (2 ^ k) k.factorial

/-- The signed Stirling number of the first kind `s(n, k) = (-1)^(n - k) * Nat.stirlingFirst n k`
(OEIS A008275). -/
def signedStirlingFirst (n k : ℕ) : ℤ :=
  (-1) ^ (n - k) * (_root_.Nat.stirlingFirst n k : ℤ)

@[simp]
theorem gould_zero : gould 0 = 1 := by
  simp [gould]

@[simp]
theorem gould_one : gould 1 = 2 := by
  decide

private lemma choose_mul_two_mod_two (k j : ℕ) :
    (2 * k).choose (2 * j) % 2 = k.choose j % 2 := by
  have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := 2 * k) (k := 2 * j) (p := 2)
  have h1 : (2 * k) % 2 = 0 := by omega
  have h2 : (2 * j) % 2 = 0 := by omega
  have h3 : 2 * k / 2 = k := by omega
  have h4 : 2 * j / 2 = j := by omega
  rw [h1, h2, h3, h4, _root_.Nat.choose_zero_right, one_mul] at h
  exact h

private lemma choose_mul_two_odd_mod_two (k j : ℕ) :
    (2 * k).choose (2 * j + 1) % 2 = 0 := by
  have h :=
    Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := 2 * k) (k := 2 * j + 1) (p := 2)
  have h1 : (2 * k) % 2 = 0 := by omega
  have h2 : (2 * j + 1) % 2 = 1 := by omega
  rw [h1, h2, _root_.Nat.choose_zero_succ, zero_mul] at h
  exact h

private lemma choose_mul_two_add_one_even_mod_two (k j : ℕ) :
    (2 * k + 1).choose (2 * j) % 2 = k.choose j % 2 := by
  have h :=
    Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := 2 * k + 1) (k := 2 * j) (p := 2)
  have h1 : (2 * k + 1) % 2 = 1 := by omega
  have h2 : (2 * j) % 2 = 0 := by omega
  have h3 : (2 * k + 1) / 2 = k := by omega
  have h4 : 2 * j / 2 = j := by omega
  rw [h1, h2, h3, h4, _root_.Nat.choose_zero_right, one_mul] at h
  exact h

private lemma choose_mul_two_add_one_odd_mod_two (k j : ℕ) :
    (2 * k + 1).choose (2 * j + 1) % 2 = k.choose j % 2 := by
  have h :=
    Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := 2 * k + 1) (k := 2 * j + 1) (p := 2)
  have h1 : (2 * k + 1) % 2 = 1 := by omega
  have h2 : (2 * j + 1) % 2 = 1 := by omega
  have h3 : (2 * k + 1) / 2 = k := by omega
  have h4 : (2 * j + 1) / 2 = j := by omega
  rw [h1, h2, h3, h4, _root_.Nat.choose_self, one_mul] at h
  exact h

private lemma sum_range_two_mul_add_two (f : ℕ → ℕ) (k : ℕ) :
    ∑ i ∈ range (2 * k + 2), f i =
      ∑ j ∈ range (k + 1), (f (2 * j) + f (2 * j + 1)) := by
  induction k with
  | zero => simp [sum_range_succ]
  | succ m ih =>
    have hsplit : 2 * (m + 1) + 2 = (2 * m + 2) + 1 + 1 := by omega
    rw [hsplit, sum_range_succ (n := 2 * m + 2 + 1), sum_range_succ (n := 2 * m + 2), ih,
      sum_range_succ (n := m + 1)]
    have h1 : 2 * m + 2 = 2 * (m + 1) := by omega
    rw [h1, add_assoc]

/-- Doubling the argument leaves Gould's sequence invariant: `gould (2 * k) = gould k`. -/
theorem gould_mul_two (k : ℕ) : gould (2 * k) = gould k := by
  have hadd : gould (2 * k) + (2 * k).choose (2 * k + 1) % 2 =
      ∑ i ∈ range (2 * k + 2), (2 * k).choose i % 2 := by
    rw [gould, ← sum_range_succ (n := 2 * k + 1)]
  have hzero : (2 * k).choose (2 * k + 1) = 0 :=
    _root_.Nat.choose_eq_zero_of_lt (by omega)
  rw [hzero, _root_.Nat.zero_mod, add_zero, sum_range_two_mul_add_two] at hadd
  rw [hadd, gould]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [choose_mul_two_mod_two, choose_mul_two_odd_mod_two, add_zero]

/-- Appending a `1` bit doubles Gould's sequence: `gould (2 * k + 1) = 2 * gould k`. -/
theorem gould_mul_two_add_one (k : ℕ) : gould (2 * k + 1) = 2 * gould k := by
  rw [gould, show (2 * k + 1) + 1 = 2 * k + 2 by omega, sum_range_two_mul_add_two, gould,
    mul_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [choose_mul_two_add_one_even_mod_two, choose_mul_two_add_one_odd_mod_two, two_mul]

/-- Glaisher's theorem: `gould k` equals `2` raised to the binary digit sum (popcount) of `k`. -/
theorem gould_eq_two_pow_sum_digits (k : ℕ) :
    gould k = 2 ^ (_root_.Nat.digits 2 k).sum := by
  induction k using _root_.Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · rw [_root_.Nat.digits_def' (by omega : 1 < 2) (_root_.Nat.pos_of_ne_zero hn),
        List.sum_cons, pow_add]
      rcases _root_.Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
      · have hm : m < 2 * m := by omega
        have hmod : 2 * m % 2 = 0 := by omega
        have hdiv : 2 * m / 2 = m := by omega
        rw [hmod, hdiv, pow_zero, one_mul, gould_mul_two, ih m hm]
      · have hm : m < 2 * m + 1 := by omega
        have hmod : (2 * m + 1) % 2 = 1 := by omega
        have hdiv : (2 * m + 1) / 2 = m := by omega
        rw [hmod, hdiv, pow_one, gould_mul_two_add_one, ih m hm]

/-- Every value of Gould's sequence is strictly positive. -/
theorem gould_pos (k : ℕ) : 0 < gould k := by
  rw [gould_eq_two_pow_sum_digits]
  positivity

private lemma sum_digits_two_le (k : ℕ) : (_root_.Nat.digits 2 k).sum ≤ k := by
  induction k using _root_.Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · rw [_root_.Nat.digits_def' (by omega : 1 < 2) (_root_.Nat.pos_of_ne_zero hn), List.sum_cons]
      have h1 := ih (n / 2) (_root_.Nat.div_lt_self (_root_.Nat.pos_of_ne_zero hn) (by omega))
      omega

private lemma factorial_mul_two (k : ℕ) :
    ∃ u : ℕ, Odd u ∧ (2 * k).factorial = u * 2 ^ k * k.factorial := by
  induction k with
  | zero => exact ⟨1, odd_one, by simp⟩
  | succ m ih =>
    rcases ih with ⟨u, hu, hfac⟩
    refine ⟨u * (2 * m + 1), hu.mul ⟨m, rfl⟩, ?_⟩
    have hstep : (2 * (m + 1)).factorial =
        (2 * m + 2) * ((2 * m + 1) * (2 * m).factorial) := by
      rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, _root_.Nat.factorial_succ,
        _root_.Nat.factorial_succ]
    rw [hstep, hfac, _root_.Nat.factorial_succ, pow_succ]
    ring

private lemma factorial_odd_mul_two_pow (k : ℕ) :
    ∃ u : ℕ, Odd u ∧ k.factorial = u * 2 ^ (k - (_root_.Nat.digits 2 k).sum) := by
  induction k using _root_.Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_ne n 0 with rfl | hn
    · exact ⟨1, odd_one, by simp⟩
    · have hdig : (_root_.Nat.digits 2 n).sum =
          n % 2 + (_root_.Nat.digits 2 (n / 2)).sum := by
        rw [_root_.Nat.digits_def' (by omega : 1 < 2) (_root_.Nat.pos_of_ne_zero hn),
          List.sum_cons]
      rcases _root_.Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
      · have hm : m < 2 * m := by omega
        rcases ih m hm with ⟨v, hv, hvfac⟩
        rcases factorial_mul_two m with ⟨u, hu, hufac⟩
        have hle := sum_digits_two_le m
        have hexp : 2 * m - (_root_.Nat.digits 2 (2 * m)).sum =
            m + (m - (_root_.Nat.digits 2 m).sum) := by
          have hmod : 2 * m % 2 = 0 := by omega
          have hdiv : 2 * m / 2 = m := by omega
          rw [hmod, hdiv] at hdig
          omega
        refine ⟨u * v, hu.mul hv, ?_⟩
        rw [hufac, hvfac, hexp, pow_add]
        ring
      · rcases eq_or_ne m 0 with rfl | hm0
        · exact ⟨1, odd_one, by simp⟩
        · have hm : m < 2 * m + 1 := by omega
          rcases ih m hm with ⟨v, hv, hvfac⟩
          rcases factorial_mul_two m with ⟨u, hu, hufac⟩
          have hle := sum_digits_two_le m
          have hexp : (2 * m + 1) - (_root_.Nat.digits 2 (2 * m + 1)).sum =
              m + (m - (_root_.Nat.digits 2 m).sum) := by
            have hmod : (2 * m + 1) % 2 = 1 := by omega
            have hdiv : (2 * m + 1) / 2 = m := by omega
            rw [hmod, hdiv] at hdig
            omega
          refine ⟨(2 * m + 1) * (u * v), Odd.mul ⟨m, rfl⟩ (hu.mul hv), ?_⟩
          rw [_root_.Nat.factorial_succ, hufac, hvfac, hexp, pow_add]
          ring

/-- Exact gcd-of-two-power formula for `k!`: `gcd(2^k, k!) = 2^(k - s_2(k))`. -/
theorem gcd_two_pow_factorial (k : ℕ) :
    _root_.Nat.gcd (2 ^ k) k.factorial = 2 ^ (k - (_root_.Nat.digits 2 k).sum) := by
  rcases factorial_odd_mul_two_pow k with ⟨u, hu, hfac⟩
  set s := (_root_.Nat.digits 2 k).sum
  have hs : s ≤ k := sum_digits_two_le k
  have hk : 2 ^ k = 2 ^ s * 2 ^ (k - s) := by
    rw [← pow_add, _root_.Nat.add_sub_of_le hs]
  rw [hfac, hk, _root_.Nat.gcd_mul_right]
  have hcop : _root_.Nat.Coprime (2 ^ s) u :=
    (_root_.Nat.coprime_two_left.mpr hu).pow_left s
  rw [hcop.gcd_eq_one, one_mul]

/-- Factorial-gcd representation of Gould's sequence:
`gould k = 2 ^ k / Nat.gcd (2 ^ k) k.factorial`. -/
theorem gould_eq_two_pow_div_gcd (k : ℕ) :
    gould k = 2 ^ k / _root_.Nat.gcd (2 ^ k) k.factorial := by
  rw [gcd_two_pow_factorial, gould_eq_two_pow_sum_digits]
  set s := (_root_.Nat.digits 2 k).sum
  have hs : s ≤ k := sum_digits_two_le k
  have hk : 2 ^ k = 2 ^ s * 2 ^ (k - s) := by
    rw [← pow_add, _root_.Nat.add_sub_of_le hs]
  rw [hk, _root_.Nat.mul_div_cancel _ (by positivity)]

/-- Every odd factorial denominator `oddFactorialDenom k` is strictly positive. -/
theorem oddFactorialDenom_pos (k : ℕ) : 0 < oddFactorialDenom k := by
  rw [oddFactorialDenom]
  exact _root_.Nat.div_pos (_root_.Nat.le_of_dvd (_root_.Nat.factorial_pos k)
    (_root_.Nat.gcd_dvd_right _ _)) (_root_.Nat.gcd_pos_of_pos_left _ (by positivity))

/-- The quotient `gould k / oddFactorialDenom k` simplifies to `2 ^ k / k!`. -/
theorem gould_div_oddFactorialDenom (k : ℕ) :
    (gould k : ℝ) / (oddFactorialDenom k : ℝ) = (2 : ℝ) ^ k / (k.factorial : ℝ) := by
  set d := _root_.Nat.gcd (2 ^ k) k.factorial
  have : (0 : ℝ) < (d : ℝ) := by
    exact_mod_cast _root_.Nat.gcd_pos_of_pos_left k.factorial (by positivity : 0 < 2 ^ k)
  have hg : (gould k : ℝ) * (d : ℝ) = (2 : ℝ) ^ k := by
    exact_mod_cast (show gould k * d = 2 ^ k by
      rw [gould_eq_two_pow_div_gcd]
      exact _root_.Nat.div_mul_cancel (_root_.Nat.gcd_dvd_left _ _))
  have hm : (oddFactorialDenom k : ℝ) * (d : ℝ) = (k.factorial : ℝ) := by
    exact_mod_cast (show oddFactorialDenom k * d = k.factorial by
      rw [oddFactorialDenom]
      exact _root_.Nat.div_mul_cancel (_root_.Nat.gcd_dvd_right _ _))
  have hmo : (oddFactorialDenom k : ℝ) ≠ 0 := by
    exact_mod_cast (oddFactorialDenom_pos k).ne'
  have hfo : (k.factorial : ℝ) ≠ 0 := by
    exact_mod_cast (_root_.Nat.factorial_pos k).ne'
  rw [div_eq_div_iff hmo hfo, ← hm, ← hg]
  ring

@[simp]
theorem signedStirlingFirst_zero_zero : signedStirlingFirst 0 0 = 1 := by
  simp [signedStirlingFirst]

@[simp]
theorem signedStirlingFirst_succ_zero (d : ℕ) : signedStirlingFirst (d + 1) 0 = 0 := by
  simp [signedStirlingFirst]

theorem signedStirlingFirst_eq_zero_of_lt {d i : ℕ} (h : d < i) :
    signedStirlingFirst d i = 0 := by
  simp [signedStirlingFirst, _root_.Nat.stirlingFirst_eq_zero_of_lt h]

/-- Recurrence for signed Stirling numbers of the first kind:
`s(d + 1, i + 1) = s(d, i) - d * s(d, i + 1)`. -/
theorem signedStirlingFirst_succ_succ (d i : ℕ) :
    signedStirlingFirst (d + 1) (i + 1) =
      signedStirlingFirst d i - (d : ℤ) * signedStirlingFirst d (i + 1) := by
  by_cases h : i < d
  · simp only [signedStirlingFirst, _root_.Nat.add_sub_add_right,
      _root_.Nat.stirlingFirst_succ_succ]
    have hsub : d - i = (d - (i + 1)) + 1 := by omega
    rw [hsub, pow_succ]
    push_cast
    ring
  · have hle : d ≤ i := by omega
    rcases eq_or_lt_of_le hle with rfl | hlt
    · simp [signedStirlingFirst, _root_.Nat.stirlingFirst_self,
        _root_.Nat.stirlingFirst_eq_zero_of_lt (by omega : d < d + 1)]
    · simp [signedStirlingFirst, _root_.Nat.stirlingFirst_eq_zero_of_lt hlt,
        _root_.Nat.stirlingFirst_eq_zero_of_lt (by omega : d < i + 1),
        _root_.Nat.stirlingFirst_eq_zero_of_lt (by omega : d + 1 < i + 1)]

/-- Generating identity of the signed Stirling numbers of the first kind: the descending factorial
`n.descFactorial d` expands as `∑ i ∈ Finset.range (d + 1), n^i * s(d, i)`. -/
theorem descFactorial_eq_sum_pow_mul_signedStirlingFirst (n d : ℕ) :
    (n.descFactorial d : ℤ) =
      ∑ i ∈ range (d + 1), (n : ℤ) ^ i * signedStirlingFirst d i := by
  induction d with
  | zero => simp
  | succ m ih =>
    have hdesc : (n.descFactorial (m + 1) : ℤ) = ((n : ℤ) - m) * (n.descFactorial m : ℤ) := by
      rw [_root_.Nat.descFactorial_succ]
      by_cases hle : m ≤ n
      · push_cast [hle]
        rfl
      · have hzero : n.descFactorial m = 0 :=
          _root_.Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
        simp [hzero]
    rw [hdesc, ih, sum_range_succ' _ (m + 1), signedStirlingFirst_succ_zero, mul_zero, add_zero]
    simp_rw [signedStirlingFirst_succ_succ, mul_sub]
    rw [sum_sub_distrib]
    have h1 : ∑ k ∈ range (m + 1), (n : ℤ) ^ (k + 1) * signedStirlingFirst m k =
        (n : ℤ) * ∑ i ∈ range (m + 1), (n : ℤ) ^ i * signedStirlingFirst m i := by
      rw [mul_sum]
      refine sum_congr rfl fun k _ ↦ by rw [pow_succ]; ring
    have h2 : ∑ k ∈ range (m + 1),
          (n : ℤ) ^ (k + 1) * ((m : ℤ) * signedStirlingFirst m (k + 1)) =
        (m : ℤ) * ∑ i ∈ range (m + 1), (n : ℤ) ^ i * signedStirlingFirst m i := by
      rcases m with _ | m'
      · simp
      · have hshift : ∑ i ∈ range (m' + 2), (n : ℤ) ^ i * signedStirlingFirst (m' + 1) i =
            ∑ k ∈ range (m' + 1), (n : ℤ) ^ (k + 1) * signedStirlingFirst (m' + 1) (k + 1) := by
          rw [sum_range_succ' _ (m' + 1), signedStirlingFirst_succ_zero, mul_zero, add_zero]
        rw [hshift, sum_range_succ,
          signedStirlingFirst_eq_zero_of_lt (by omega : m' + 1 < m' + 2),
          mul_zero, mul_zero, add_zero, mul_sum]
        refine sum_congr rfl fun k _ ↦ by ring
    rw [h1, h2]
    ring

/-- Real-valued signed Stirling expansion combined with Gould's sequence ratio:
`(gould d / oddFactorialDenom d) * ∑_{i=0}^d n^i * s(d, i) = 2^d * n.choose d`. -/
theorem gould_div_oddFactorialDenom_mul_stirling_sum (n d : ℕ) :
    ((gould d : ℝ) / (oddFactorialDenom d : ℝ)) *
        (∑ i ∈ range (d + 1), (n : ℝ) ^ i * (signedStirlingFirst d i : ℝ)) =
      (2 : ℝ) ^ d * (n.choose d : ℝ) := by
  have hsum : (∑ i ∈ range (d + 1), (n : ℝ) ^ i * (signedStirlingFirst d i : ℝ)) =
      (n.descFactorial d : ℝ) := by
    have hz := congrArg (fun z : ℤ ↦ (z : ℝ))
      (descFactorial_eq_sum_pow_mul_signedStirlingFirst n d)
    simpa using hz.symm
  have hchoose : (n.descFactorial d : ℝ) = (n.choose d : ℝ) * (d.factorial : ℝ) := by
    exact_mod_cast (_root_.Nat.descFactorial_eq_factorial_mul_choose n d).trans (mul_comm _ _)
  have hfo : (d.factorial : ℝ) ≠ 0 := by exact_mod_cast (_root_.Nat.factorial_pos d).ne'
  rw [gould_div_oddFactorialDenom, hsum, hchoose]
  field_simp

example : gould 5 = 4 ∧ oddFactorialDenom 5 = 15 := by decide

end PaperLib.Nat
