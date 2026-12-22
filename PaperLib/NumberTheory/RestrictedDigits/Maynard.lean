module

public import PaperLib.Meta.Megatheorem
public import PaperLib.NumberTheory.RestrictedDigits.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs

import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.Cofinite

/-!
# Maynard's Theorem on Primes with Restricted Decimal Digits

This module states Maynard's restricted decimal digits theorem
(`Nat.maynard_infinite_primes_omitting_decimal_digit`; J. Maynard, *Primes with restricted digits*,
Invent. Math. 217 (2019), no. 1, 127–218, Theorem 1.1) as a canonical `PaperLib` `megatheorem`
on `Nat.Prime` and `Nat.digits`, and derives its `@[megatheorem_corollary]` consequences:
* **Unrestricted-digit infinitude (`Nat.infinite_primes_omitsDigit_ten`,
  `Nat.infinite_primes_notMem_digits_ten`)**: combining Maynard's theorem for `d < 10` with the
  trivial-digit theorem `Nat.infinite_primes_omitsDigit_of_base_le` for `10 ≤ d` shows that for
  *every* `d : ℕ`, infinitely many primes omit `d` in base `10`;
* **Cofinal / `Filter.atTop` forms (`Nat.frequently_prime_and_notMem_digits_ten`,
  `Nat.frequently_prime_and_omitsDigit_ten`, `Nat.exists_prime_ge_notMem_digits_ten`,
  `Nat.exists_prime_gt_notMem_digits_ten`)**: arbitrarily large primes omit any prescribed `d` in
  base `10`;
* **Concrete decimal benchmarks (`Nat.infinite_primes_notMem_digits_ten_seven`,
  `Nat.infinite_primes_notMem_digits_ten_zero`)**: infinitude of primes omitting `7` (or `0`) in
  their canonical decimal expansion.

Unconditional base cases (`2 ≤ b ≤ d` and coprime decimal integers) and congruence/exhaustion
obstructions (`b = 2, d = 1`; `b = 3, d = 1`; and omitting `{1, 3, 7, 9}` in base `10`) proved in
standard Lean axioms live in `PaperLib.NumberTheory.RestrictedDigits.Basic`.

## Main declarations

* `Nat.maynard_infinite_primes_omitting_decimal_digit`: canonical Maynard (2019) restricted decimal
  digits `megatheorem`.
* `Nat.infinite_primes_omitsDigit_ten`, `Nat.infinite_primes_notMem_digits_ten`: infinitude of
  primes omitting an arbitrary `d : ℕ` in base `10`.
* `Nat.frequently_prime_and_notMem_digits_ten`, `Nat.frequently_prime_and_omitsDigit_ten`:
  `Filter.atTop` frequency formulations.
* `Nat.exists_prime_ge_notMem_digits_ten`, `Nat.exists_prime_gt_notMem_digits_ten`: existence of
  arbitrarily large primes omitting `d` in base `10`.
* `Nat.infinite_primes_notMem_digits_ten_seven`, `Nat.infinite_primes_notMem_digits_ten_zero`:
  specializations to digits `7` and `0`.

## References

* Kannan Soundararajan, *The work of James Maynard*, arXiv:2207.03463 (2022) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

namespace Nat

/-- **Maynard's Restricted Decimal Digits Theorem** (J. Maynard, *Primes with restricted digits*,
Invent. Math. 217 (2019), no. 1, 127–218): for every decimal digit `d < 10`, there are infinitely
many prime numbers `p` whose base-`10` expansion `Nat.digits 10 p` omits `d`. -/
megatheorem maynard_infinite_primes_omitting_decimal_digit {d : ℕ} (hd : d < 10) :
    {p : ℕ | p.Prime ∧ d ∉ Nat.digits 10 p}.Infinite

/-- For every `d : ℕ` (both `d < 10` via Maynard's theorem and `10 ≤ d` trivially), infinitely many
primes satisfy `Nat.OmitsDigit 10 d p`. -/
@[megatheorem_corollary]
theorem infinite_primes_omitsDigit_ten (d : ℕ) :
    {p : ℕ | p.Prime ∧ OmitsDigit 10 d p}.Infinite := by
  rcases lt_or_ge d 10 with hd | hd
  · simpa only [omitsDigit_iff] using maynard_infinite_primes_omitting_decimal_digit hd
  · exact infinite_primes_omitsDigit_of_base_le (by decide) hd

/-- Unrestricted-digit `Nat.digits` form of Maynard's theorem: for every `d : ℕ`, infinitely many
primes `p` satisfy `d ∉ Nat.digits 10 p`. -/
@[megatheorem_corollary]
theorem infinite_primes_notMem_digits_ten (d : ℕ) :
    {p : ℕ | p.Prime ∧ d ∉ Nat.digits 10 p}.Infinite := by
  simpa only [omitsDigit_iff] using infinite_primes_omitsDigit_ten d

/-- `Filter.atTop` formulation: for every `d : ℕ`, `p.Prime ∧ d ∉ Nat.digits 10 p` holds for
infinitely many `p` along `Filter.atTop`. -/
@[megatheorem_corollary]
theorem frequently_prime_and_notMem_digits_ten (d : ℕ) :
    ∃ᶠ p in Filter.atTop, p.Prime ∧ d ∉ Nat.digits 10 p :=
  Nat.frequently_atTop_iff_infinite.mpr (infinite_primes_notMem_digits_ten d)

/-- `Filter.atTop` formulation in terms of `Nat.OmitsDigit`: for every `d : ℕ`,
`p.Prime ∧ OmitsDigit 10 d p` holds frequently along `Filter.atTop`. -/
@[megatheorem_corollary]
theorem frequently_prime_and_omitsDigit_ten (d : ℕ) :
    ∃ᶠ p in Filter.atTop, p.Prime ∧ OmitsDigit 10 d p :=
  Nat.frequently_atTop_iff_infinite.mpr (infinite_primes_omitsDigit_ten d)

/-- Cofinal lower-bound formulation: for every `d : ℕ` and every threshold `N : ℕ`, there exists a
prime `p ≥ N` whose base-`10` expansion omits `d`. -/
@[megatheorem_corollary]
theorem exists_prime_ge_notMem_digits_ten (d N : ℕ) :
    ∃ p : ℕ, N ≤ p ∧ p.Prime ∧ d ∉ Nat.digits 10 p := by
  simpa only [and_assoc] using
    Filter.frequently_atTop.mp (frequently_prime_and_notMem_digits_ten d) N

/-- Strict upper-threshold formulation: for every `d : ℕ` and every threshold `N : ℕ`, there exists
a prime `p > N` whose base-`10` expansion omits `d`. -/
@[megatheorem_corollary]
theorem exists_prime_gt_notMem_digits_ten (d N : ℕ) :
    ∃ p : ℕ, N < p ∧ p.Prime ∧ d ∉ Nat.digits 10 p := by
  obtain ⟨p, hpN, hp, hmem⟩ := exists_prime_ge_notMem_digits_ten d (N + 1)
  exact ⟨p, hpN, hp, hmem⟩

/-- Concrete specialization: there are infinitely many primes whose decimal expansion omits the
digit `7`. -/
@[megatheorem_corollary]
theorem infinite_primes_notMem_digits_ten_seven :
    {p : ℕ | p.Prime ∧ 7 ∉ Nat.digits 10 p}.Infinite :=
  infinite_primes_notMem_digits_ten 7

/-- Concrete specialization: there are infinitely many primes whose canonical decimal expansion
omits the digit `0`. -/
@[megatheorem_corollary]
theorem infinite_primes_notMem_digits_ten_zero :
    {p : ℕ | p.Prime ∧ 0 ∉ Nat.digits 10 p}.Infinite :=
  infinite_primes_notMem_digits_ten 0

end Nat
