/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.LinearRecurrence.Horadam

/-!
# Bi-Periodic Generalized Fibonacci Sequences

This module develops the algebraic and analytic theory of bi-periodic generalized Fibonacci
sequences `LinearRecurrence.biPeriodicFib a b c` over a semiring `R`, defined recursively by
`q 0 = 0`, `q 1 = 1`, and `q (n + 2) = (if Even n then a else b) * q (n + 1) + c * q n`.

Following Edson and Yayenie's reduction to a constant-coefficient recurrence, we establish:
* basic recurrence unfolding equations, small-index evaluations, functoriality under semiring
  homomorphisms, and specializations to Horadam sequences (`a = b`) and `Nat.fib`;
* nonnegativity and strict positivity over ordered and strictly ordered semirings;
* the division-free Horadam intertwining identities over any commutative semiring `R`:
  `(a * b) ^ (k / 2) * biPeriodicFib a b c k =`
  `a ^ (1 - k % 2) * horadam 0 1 (a * b) (a * b * c) k` and
  `a ^ (k % 2) * (a * b) ^ (k / 2) * biPeriodicFib a b c k =`
  `a * horadam 0 1 (a * b) (a * b * c) k`;
* the real hyperbolic Binet formula over `ℝ` whenever `a * b ≠ 0` and
  `0 < (a * b) ^ 2 + 4 * (a * b * c)` (and in particular for `0 < a`, `0 < b`, `0 < c`), deduced
  via `LinearRecurrence.horadam_real_hyperbolic_zero_one`, together with an explicit rational
  evaluation.

## Main definitions

* `LinearRecurrence.biPeriodicFib`: the bi-periodic generalized Fibonacci sequence with parameters
  `a, b, c : R`.

## Main results

* `LinearRecurrence.biPeriodicFib_def`, `LinearRecurrence.biPeriodicFib_zero`,
  `LinearRecurrence.biPeriodicFib_one`, `LinearRecurrence.biPeriodicFib_add_two`,
  `LinearRecurrence.biPeriodicFib_add_two_of_even`,
  `LinearRecurrence.biPeriodicFib_add_two_of_odd`, `LinearRecurrence.biPeriodicFib_two`,
  `LinearRecurrence.biPeriodicFib_three`, `LinearRecurrence.biPeriodicFib_four`: recurrence and
  small-index evaluations.
* `LinearRecurrence.biPeriodicFib_map`, `LinearRecurrence.biPeriodicFib_eq_horadam_self`,
  `LinearRecurrence.biPeriodicFib_one_one_one_eq_fib`: functoriality and constant-step
  specializations.
* `LinearRecurrence.biPeriodicFib_nonneg`, `LinearRecurrence.biPeriodicFib_pos`: nonnegativity and
  strict positivity over ordered semirings.
* `LinearRecurrence.pow_div_two_mul_biPeriodicFib_eq_horadam`,
  `LinearRecurrence.pow_mod_two_mul_pow_div_two_mul_biPeriodicFib_eq_horadam`: division-free
  Horadam intertwining identities.
* `LinearRecurrence.biPeriodicFib_eq_binet_of_ne_zero`, `LinearRecurrence.biPeriodicFib_eq_binet`,
  `LinearRecurrence.biPeriodicFib_sample_four`: real hyperbolic Binet formulas and explicit
  rational evaluation.

## References

* Marcia Edson and Omer Yayenie, *A New Generalization of Fibonacci Sequence & Extended Binet's
  Formula*, Integers **9** (2009), `doi:10.1515/integ.2009.051`.
* Elif Tan and Ho-Hon Leung, *Some basic properties of the generalized bi-periodic Fibonacci and
  Lucas sequences*, Advances in Difference Equations (2020), `doi:10.1186/s13662-020-2507-4`.
* A. F. Horadam, *Basic Properties of a Certain Generalized Sequence of Numbers*, The Fibonacci
  Quarterly **3** (1965), `doi:10.1080/00150517.1965.12431416`.
* Thomas Koshy, *Fibonacci and Lucas Numbers with Applications*, Wiley, 2001,
  `doi:10.1002/9781118033067`.
* Graham Everest, Alf van der Poorten, Igor Shparlinski, and Thomas Ward, *Recurrence Sequences*,
  Mathematical Surveys and Monographs **104**, American Mathematical Society, 2003,
  `doi:10.1090/surv/104`.
* N. A. Rather, Suhail Gulzar, *On annulus containing all the zeros of a polynomial*,
  arXiv:1312.0135 (2013) (source licensed under CC-PDDC).

## Tags

bi-periodic Fibonacci, generalized Fibonacci sequence, Horadam sequence, Binet formula,
linear recurrence
-/

public section

namespace LinearRecurrence

/-! ### Definition, basic recurrence, and functoriality -/

section Semiring

variable {R : Type*} [Semiring R]

/-- The bi-periodic generalized Fibonacci sequence `biPeriodicFib a b c : ℕ → R` over a semiring
`R`, defined by `q 0 = 0`, `q 1 = 1`, and
`q (n + 2) = (if Even n then a else b) * q (n + 1) + c * q n`. -/
@[expose] def biPeriodicFib (a b c : R) : ℕ → R
  | 0 => 0
  | 1 => 1
  | n + 2 => (if Even n then a else b) * biPeriodicFib a b c (n + 1) + c * biPeriodicFib a b c n

/-- Recursive unfolding equation for `LinearRecurrence.biPeriodicFib`. -/
theorem biPeriodicFib_def (a b c : R) (n : ℕ) :
    biPeriodicFib a b c n = match n with
      | 0 => 0
      | 1 => 1
      | n + 2 =>
        (if Even n then a else b) * biPeriodicFib a b c (n + 1) + c * biPeriodicFib a b c n := by
  cases n with
  | zero => rfl
  | succ n => cases n <;> rfl

/-- The initial value `biPeriodicFib a b c 0` is `0`. -/
@[simp, grind =]
theorem biPeriodicFib_zero (a b c : R) : biPeriodicFib a b c 0 = 0 := by
  rfl

/-- The initial value `biPeriodicFib a b c 1` is `1`. -/
@[simp, grind =]
theorem biPeriodicFib_one (a b c : R) : biPeriodicFib a b c 1 = 1 := by
  rfl

/-- General two-step recurrence relation for `LinearRecurrence.biPeriodicFib`. -/
theorem biPeriodicFib_add_two (a b c : R) (n : ℕ) :
    biPeriodicFib a b c (n + 2) =
      (if Even n then a else b) * biPeriodicFib a b c (n + 1) + c * biPeriodicFib a b c n := by
  rfl

/-- Recurrence step for `LinearRecurrence.biPeriodicFib` at an even predecessor index `n`. -/
theorem biPeriodicFib_add_two_of_even (a b c : R) {n : ℕ} (hn : Even n) :
    biPeriodicFib a b c (n + 2) =
      a * biPeriodicFib a b c (n + 1) + c * biPeriodicFib a b c n := by
  rw [biPeriodicFib_add_two, ite_eq_left_iff.mpr fun h ↦ absurd hn h]

/-- Recurrence step for `LinearRecurrence.biPeriodicFib` at an odd predecessor index `n`. -/
theorem biPeriodicFib_add_two_of_odd (a b c : R) {n : ℕ} (hn : Odd n) :
    biPeriodicFib a b c (n + 2) =
      b * biPeriodicFib a b c (n + 1) + c * biPeriodicFib a b c n := by
  rw [biPeriodicFib_add_two, ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.not_even_iff_odd.mpr hn)]

/-- Evaluation of `LinearRecurrence.biPeriodicFib` at index `2`. -/
theorem biPeriodicFib_two (a b c : R) : biPeriodicFib a b c 2 = a := by
  rw [biPeriodicFib_add_two_of_even a b c Even.zero, biPeriodicFib_one, biPeriodicFib_zero,
    mul_one, mul_zero, add_zero]

/-- Evaluation of `LinearRecurrence.biPeriodicFib` at index `3`. -/
theorem biPeriodicFib_three (a b c : R) : biPeriodicFib a b c 3 = b * a + c := by
  rw [biPeriodicFib_add_two_of_odd a b c odd_one, biPeriodicFib_two, biPeriodicFib_one, mul_one]

/-- Evaluation of `LinearRecurrence.biPeriodicFib` at index `4`. -/
theorem biPeriodicFib_four (a b c : R) :
    biPeriodicFib a b c 4 = a * (b * a + c) + c * a := by
  rw [biPeriodicFib_add_two_of_even a b c (by decide), biPeriodicFib_three, biPeriodicFib_two]

/-- Functoriality of `LinearRecurrence.biPeriodicFib` under semiring homomorphisms. -/
theorem biPeriodicFib_map {S : Type*} [Semiring S] (f : R →+* S) (a b c : R) (n : ℕ) :
    f (biPeriodicFib a b c n) = biPeriodicFib (f a) (f b) (f c) n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih0 ih1 =>
    rw [biPeriodicFib_add_two, biPeriodicFib_add_two, map_add, map_mul, map_mul, ih0, ih1,
      apply_ite f]

/-- When `a = b`, `biPeriodicFib a a c` reduces to the Horadam sequence `horadam 0 1 a c`. -/
theorem biPeriodicFib_eq_horadam_self (a c : R) (n : ℕ) :
    biPeriodicFib a a c n = horadam 0 1 a c n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih0 ih1 =>
    rw [biPeriodicFib_add_two, horadam_add_two, ite_self, ih0, ih1]

/-- At `(a, b, c) = (1, 1, 1)`, `biPeriodicFib` recovers the classical Fibonacci numbers. -/
theorem biPeriodicFib_one_one_one_eq_fib (n : ℕ) :
    biPeriodicFib (1 : R) 1 1 n = (Nat.fib n : R) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih0 ih1 =>
    rw [biPeriodicFib_add_two, Nat.fib_add_two, ite_self, one_mul, one_mul, ih0, ih1,
      Nat.cast_add, add_comm]

end Semiring

/-! ### Nonnegativity and positivity over ordered semirings -/

section OrderedSemiring

variable {R : Type*} [Semiring R] [PartialOrder R] [IsOrderedRing R]

/-- Nonnegativity of `LinearRecurrence.biPeriodicFib` for nonnegative parameters over an ordered
semiring. -/
theorem biPeriodicFib_nonneg {a b c : R} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (n : ℕ) :
    0 ≤ biPeriodicFib a b c n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih0 ih1 =>
    rw [biPeriodicFib_add_two]
    have hcoeff : 0 ≤ if Even n then a else b := by
      split_ifs
      · exact ha
      · exact hb
    exact add_nonneg (mul_nonneg hcoeff ih1) (mul_nonneg hc ih0)

end OrderedSemiring

section StrictOrderedSemiring

variable {R : Type*} [Semiring R] [PartialOrder R] [IsStrictOrderedRing R]

/-- Strict positivity of `LinearRecurrence.biPeriodicFib` at positive indices when `0 < a`,
`0 < b`, and `0 ≤ c` over a strictly ordered semiring. -/
theorem biPeriodicFib_pos {a b c : R} (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c) {n : ℕ}
    (hn : 0 < n) : 0 < biPeriodicFib a b c n := by
  induction n using Nat.twoStepInduction with
  | zero => exact absurd hn (lt_irrefl 0)
  | one =>
    rw [biPeriodicFib_one]
    exact zero_lt_one
  | more n _ ih1 =>
    rw [biPeriodicFib_add_two]
    have hcoeff : 0 < if Even n then a else b := by
      split_ifs
      · exact ha
      · exact hb
    have hih1 : 0 < biPeriodicFib a b c (n + 1) := ih1 (Nat.succ_pos n)
    have hnn : 0 ≤ biPeriodicFib a b c n := biPeriodicFib_nonneg ha.le hb.le hc n
    exact add_pos_of_pos_of_nonneg (mul_pos hcoeff hih1) (mul_nonneg hc hnn)

end StrictOrderedSemiring

/-! ### Reduction to Horadam sequences and real Binet formula -/

section CommSemiring

variable {R : Type*} [CommSemiring R]

/-- **Division-free Horadam reduction for `LinearRecurrence.biPeriodicFib`.** Over any
commutative semiring `R`,
`(a * b) ^ (k / 2) * biPeriodicFib a b c k = a ^ (1 - k % 2) * horadam 0 1 (a * b) (a * b * c) k`.
-/
theorem pow_div_two_mul_biPeriodicFib_eq_horadam (a b c : R) (k : ℕ) :
    (a * b) ^ (k / 2) * biPeriodicFib a b c k =
      a ^ (1 - k % 2) * horadam 0 1 (a * b) (a * b * c) k := by
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih0 ih1 =>
    rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · -- Step 1: Even predecessor `n = 2 * m`; step uses `a`.
      have h0d : (2 * m) / 2 = m := by omega
      have h0m : 1 - (2 * m) % 2 = 1 := by omega
      have h1d : (2 * m + 1) / 2 = m := by omega
      have h1m : 1 - (2 * m + 1) % 2 = 0 := by omega
      have h2d : (2 * m + 2) / 2 = m + 1 := by omega
      have h2m : 1 - (2 * m + 2) % 2 = 1 := by omega
      rw [h0d, h0m, pow_one] at ih0
      rw [h1d, h1m, pow_zero, one_mul] at ih1
      rw [h2d, h2m, pow_one, biPeriodicFib_add_two_of_even a b c (even_two_mul m), horadam_add_two]
      calc
        (a * b) ^ (m + 1) *
            (a * biPeriodicFib a b c (2 * m + 1) + c * biPeriodicFib a b c (2 * m))
          = a * (a * b) * ((a * b) ^ m * biPeriodicFib a b c (2 * m + 1)) +
              (a * b * c) * ((a * b) ^ m * biPeriodicFib a b c (2 * m)) := by ring
        _ = a * (a * b) * horadam 0 1 (a * b) (a * b * c) (2 * m + 1) +
              (a * b * c) * (a * horadam 0 1 (a * b) (a * b * c) (2 * m)) := by rw [ih0, ih1]
        _ = a * ((a * b) * horadam 0 1 (a * b) (a * b * c) (2 * m + 1) +
              (a * b * c) * horadam 0 1 (a * b) (a * b * c) (2 * m)) := by ring
    · -- Step 2: Odd predecessor `n = 2 * m + 1`; step uses `b`.
      have h0d : (2 * m + 1) / 2 = m := by omega
      have h0m : 1 - (2 * m + 1) % 2 = 0 := by omega
      have h1d : (2 * m + 1 + 1) / 2 = m + 1 := by omega
      have h1m : 1 - (2 * m + 1 + 1) % 2 = 1 := by omega
      have h2d : (2 * m + 1 + 2) / 2 = m + 1 := by omega
      have h2m : 1 - (2 * m + 1 + 2) % 2 = 0 := by omega
      rw [h0d, h0m, pow_zero, one_mul] at ih0
      rw [h1d, h1m, pow_one] at ih1
      rw [h2d, h2m, pow_zero, one_mul, biPeriodicFib_add_two_of_odd a b c ⟨m, rfl⟩,
        horadam_add_two]
      calc
        (a * b) ^ (m + 1) *
            (b * biPeriodicFib a b c (2 * m + 1 + 1) + c * biPeriodicFib a b c (2 * m + 1))
          = b * ((a * b) ^ (m + 1) * biPeriodicFib a b c (2 * m + 1 + 1)) +
              (a * b * c) * ((a * b) ^ m * biPeriodicFib a b c (2 * m + 1)) := by ring
        _ = b * (a * horadam 0 1 (a * b) (a * b * c) (2 * m + 1 + 1)) +
              (a * b * c) * horadam 0 1 (a * b) (a * b * c) (2 * m + 1) := by rw [ih0, ih1]
        _ = (a * b) * horadam 0 1 (a * b) (a * b * c) (2 * m + 1 + 1) +
              (a * b * c) * horadam 0 1 (a * b) (a * b * c) (2 * m + 1) := by ring

/-- **Symmetric division-free Horadam reduction.** Over any commutative semiring `R`,
`a ^ (k % 2) * (a * b) ^ (k / 2) * biPeriodicFib a b c k = a * horadam 0 1 (a * b) (a * b * c) k`.
-/
theorem pow_mod_two_mul_pow_div_two_mul_biPeriodicFib_eq_horadam (a b c : R) (k : ℕ) :
    a ^ (k % 2) * (a * b) ^ (k / 2) * biPeriodicFib a b c k =
      a * horadam 0 1 (a * b) (a * b * c) k := by
  have hexp : k % 2 + (1 - k % 2) = 1 := by omega
  calc
    a ^ (k % 2) * (a * b) ^ (k / 2) * biPeriodicFib a b c k
      = a ^ (k % 2) * ((a * b) ^ (k / 2) * biPeriodicFib a b c k) := by ring
    _ = a ^ (k % 2) * (a ^ (1 - k % 2) * horadam 0 1 (a * b) (a * b * c) k) := by
      rw [pow_div_two_mul_biPeriodicFib_eq_horadam]
    _ = a ^ (k % 2 + (1 - k % 2)) * horadam 0 1 (a * b) (a * b * c) k := by
      rw [← mul_assoc, ← pow_add]
    _ = a * horadam 0 1 (a * b) (a * b * c) k := by rw [hexp, pow_one]

end CommSemiring

section RealBinet

/-- **Real hyperbolic Binet formula for `LinearRecurrence.biPeriodicFib` (general form).**
Whenever `a * b ≠ 0` and `0 < (a * b) ^ 2 + 4 * (a * b * c)`, `biPeriodicFib a b c k` is expressed
in terms of the hyperbolic Horadam roots `LinearRecurrence.horadamRootPlus` and
`LinearRecurrence.horadamRootMinus` at `s = a * b` and `t = a * b * c`. -/
theorem biPeriodicFib_eq_binet_of_ne_zero {a b c : ℝ} (hab : a * b ≠ 0)
    (hΔ : 0 < (a * b) ^ 2 + 4 * (a * b * c)) (k : ℕ) :
    biPeriodicFib a b c k =
      (a ^ (1 - k % 2) / (a * b) ^ (k / 2)) *
        ((horadamRootPlus (a * b) (a * b * c) ^ k -
          horadamRootMinus (a * b) (a * b * c) ^ k) /
         (horadamRootPlus (a * b) (a * b * c) -
          horadamRootMinus (a * b) (a * b * c))) := by
  have hden : (a * b) ^ (k / 2) ≠ 0 := pow_ne_zero (k / 2) hab
  have hred := pow_div_two_mul_biPeriodicFib_eq_horadam a b c k
  rw [horadam_real_hyperbolic_zero_one hΔ k] at hred
  calc
    biPeriodicFib a b c k
      = ((a * b) ^ (k / 2) * biPeriodicFib a b c k) / (a * b) ^ (k / 2) := by
        rw [mul_div_cancel_left₀ _ hden]
    _ = (a ^ (1 - k % 2) *
          ((horadamRootPlus (a * b) (a * b * c) ^ k -
            horadamRootMinus (a * b) (a * b * c) ^ k) /
           (horadamRootPlus (a * b) (a * b * c) -
            horadamRootMinus (a * b) (a * b * c)))) / (a * b) ^ (k / 2) := by
        rw [hred]
    _ = (a ^ (1 - k % 2) / (a * b) ^ (k / 2)) *
          ((horadamRootPlus (a * b) (a * b * c) ^ k -
            horadamRootMinus (a * b) (a * b * c) ^ k) /
           (horadamRootPlus (a * b) (a * b * c) -
            horadamRootMinus (a * b) (a * b * c))) := by ring

/-- **Real hyperbolic Binet formula for `LinearRecurrence.biPeriodicFib`.** For `0 < a`,
`0 < b`, and `0 < c`, `biPeriodicFib a b c k` is expressed in terms of the hyperbolic Horadam roots
`LinearRecurrence.horadamRootPlus` and `LinearRecurrence.horadamRootMinus` at `s = a * b` and
`t = a * b * c`. -/
theorem biPeriodicFib_eq_binet {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (k : ℕ) :
    biPeriodicFib a b c k =
      (a ^ (1 - k % 2) / (a * b) ^ (k / 2)) *
        ((horadamRootPlus (a * b) (a * b * c) ^ k -
          horadamRootMinus (a * b) (a * b * c) ^ k) /
         (horadamRootPlus (a * b) (a * b * c) -
          horadamRootMinus (a * b) (a * b * c))) := by
  have hab : a * b ≠ 0 := (mul_pos ha hb).ne'
  have hΔ : 0 < (a * b) ^ 2 + 4 * (a * b * c) := by positivity
  exact biPeriodicFib_eq_binet_of_ne_zero hab hΔ k

/-- Explicit rational evaluation checking `biPeriodicFib (1 / 2 : ℝ) 1 (3 / 8) 4 = 5 / 8`. -/
theorem biPeriodicFib_sample_four : biPeriodicFib (1 / 2 : ℝ) 1 (3 / 8) 4 = 5 / 8 := by
  rw [biPeriodicFib_four]
  norm_num

end RealBinet

end LinearRecurrence
