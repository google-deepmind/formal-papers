/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Ring.Int.Defs
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic

import Mathlib.Algebra.Group.Int.Units
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Qualitative Hardy–Littlewood Conjecture F for Quadratic Polynomials

This module defines the admissibility predicate
`PaperLib.NumberTheory.Analytic.IsHardyLittlewoodFAdmissible` and the
open-conjecture `Prop` predicates
`PaperLib.NumberTheory.Analytic.HardyLittlewoodConjectureFQualitativeFor` and
`PaperLib.NumberTheory.Analytic.HardyLittlewoodConjectureFQualitative` for the infinitude clause of
Hardy and Littlewood's
Conjecture F:
every quadratic polynomial $a m^2 + b m + c \in \mathbb{Z}[m]$ with $a > 0$,
$\gcd(a, b, c) = 1$, $a + b$ or $c$ odd, and non-square discriminant $b^2 - 4 a c$ takes prime
values for infinitely many positive integers $m$. The original Conjecture F (§5.43, p. 48)
also predicts an asymptotic count of prime values below a bound with an explicit constant;
that quantitative prediction is not formalized here.

It also establishes concrete admissibility witnesses, unconditional sharpness counterexamples
demonstrating the necessity of each admissibility condition, and conditional consequences for
primes of the form $s^2 + 4$. All results are proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.NumberTheory.Analytic.IsHardyLittlewoodFAdmissible`: admissibility conditions on integer
  quadratic coefficients
  `(a, b, c)` in Hardy–Littlewood Conjecture F.
* `PaperLib.NumberTheory.Analytic.HardyLittlewoodConjectureFQualitativeFor`: predicate that `a * m ^
  2 + b * m + c`
  is a positive prime for infinitely many positive integers `m`.
* `PaperLib.NumberTheory.Analytic.HardyLittlewoodConjectureFQualitative`: the infinitude clause of
  Conjecture F over all
  admissible triples `(a, b, c)`.

## Main results

* `PaperLib.NumberTheory.Analytic.isHardyLittlewoodFAdmissible_def`,
  `PaperLib.NumberTheory.Analytic.isHardyLittlewoodFAdmissible_iff`,
  `PaperLib.NumberTheory.Analytic.IsHardyLittlewoodFAdmissible.pos`,
  `PaperLib.NumberTheory.Analytic.IsHardyLittlewoodFAdmissible.gcd_eq_one`,
  `PaperLib.NumberTheory.Analytic.IsHardyLittlewoodFAdmissible.odd_add_or_odd`,
  `PaperLib.NumberTheory.Analytic.IsHardyLittlewoodFAdmissible.not_isSquare_disc`: unfolding,
  equivalence, and projection
  API for `PaperLib.NumberTheory.Analytic.IsHardyLittlewoodFAdmissible`.
* `PaperLib.NumberTheory.Analytic.hardyLittlewoodConjectureFQualitativeFor_def`,
  `PaperLib.NumberTheory.Analytic.hardyLittlewoodConjectureFQualitativeFor_iff`,
  `PaperLib.NumberTheory.Analytic.hardyLittlewoodConjectureFQualitativeFor_iff_frequently`,
  `PaperLib.NumberTheory.Analytic.hardyLittlewoodConjectureFQualitative_def`,
  `PaperLib.NumberTheory.Analytic.hardyLittlewoodConjectureFQualitative_iff`:
  characterizations and `Filter.Frequently` reformulation for the infinitude clause of Conjecture F.
* `PaperLib.NumberTheory.Analytic.isHardyLittlewoodFAdmissible_one_zero_one`,
  `PaperLib.NumberTheory.Analytic.isHardyLittlewoodFAdmissible_one_zero_four`,
  `PaperLib.NumberTheory.Analytic.isHardyLittlewoodFAdmissible_four_four_five`: admissibility of `m
  ^ 2 + 1`, `m ^ 2 + 4`,
  and `4 * m ^ 2 + 4 * m + 5 = (2 * m + 1) ^ 2 + 4`.
* `PaperLib.NumberTheory.Analytic.not_hardyLittlewoodConjectureFQualitativeFor_neg_one_zero_two`,
  `PaperLib.NumberTheory.Analytic.not_hardyLittlewoodConjectureFQualitativeFor_two_zero_two`,
  `PaperLib.NumberTheory.Analytic.not_hardyLittlewoodConjectureFQualitativeFor_one_one_two`,
  `PaperLib.NumberTheory.Analytic.not_hardyLittlewoodConjectureFQualitativeFor_one_zero_neg_one`:
  unconditional sharpness
  results showing that dropping any of the four admissibility hypotheses fails the conclusion.
* `PaperLib.NumberTheory.Analytic.HardyLittlewoodConjectureFQualitative.infinite_prime_sq_add_four`,
  and `HardyLittlewoodConjectureFQualitative.infinite_odd_prime_sq_add_four` in the same namespace:
  consequences of
  `PaperLib.NumberTheory.Analytic.HardyLittlewoodConjectureFQualitative` for primes of the form `s ^
  2 + 4`.

## References

* G. H. Hardy and J. E. Littlewood, *Some problems of 'Partitio numerorum'; III: On the
  expression of a number as a sum of primes*, Acta Math. **44** (1923), 1–70, §5.43, p. 48,
  `doi:10.1007/bf02403921`.
* P. T. Bateman and R. A. Horn, *A Heuristic Asymptotic Formula Concerning the Distribution of
  Prime Numbers*, Math. Comp. **16** (1962), 363–367, `doi:10.1090/s0025-5718-1962-0148632-7`.
* H. L. Montgomery and R. C. Vaughan, *Multiplicative Number Theory I*, Cambridge University
  Press, 2006, `doi:10.1017/cbo9780511618314`.
* R. K. Guy, *Unsolved Problems in Number Theory*, 3rd ed., Section A1, Springer, 2004.
* Shohei Satake, *On cyclotomic nearly-doubly-regular tournaments*, arXiv:2502.12090 (2025)
  (source licensed under CC BY 4.0).

## Tags

Hardy-Littlewood Conjecture F, quadratic polynomials, primes, analytic number theory
-/

public section

open Filter

namespace PaperLib.NumberTheory.Analytic

/-! ### Admissibility Conditions for Quadratic Polynomials -/

/-- A triple of integer coefficients `(a, b, c)` is admissible for Hardy–Littlewood Conjecture F
if `a > 0`, `gcd(a, gcd(b, c)) = 1`, either `a + b` or `c` is odd, and the discriminant
`b ^ 2 - 4 * a * c` is not a square in `ℤ`. -/
@[expose]
def IsHardyLittlewoodFAdmissible (a b c : ℤ) : Prop :=
  0 < a ∧ Int.gcd a (Int.gcd b c : ℤ) = 1 ∧ (Odd (a + b) ∨ Odd c) ∧
    ¬ IsSquare (b ^ 2 - 4 * a * c)

/-- Unfolding identity for `PaperLib.NumberTheory.Analytic.IsHardyLittlewoodFAdmissible`. -/
lemma isHardyLittlewoodFAdmissible_def (a b c : ℤ) :
    IsHardyLittlewoodFAdmissible a b c =
      (0 < a ∧ Int.gcd a (Int.gcd b c : ℤ) = 1 ∧ (Odd (a + b) ∨ Odd c) ∧
        ¬ IsSquare (b ^ 2 - 4 * a * c)) :=
  rfl

/-- Characterization of `PaperLib.NumberTheory.Analytic.IsHardyLittlewoodFAdmissible`. -/
@[grind =]
theorem isHardyLittlewoodFAdmissible_iff {a b c : ℤ} :
    IsHardyLittlewoodFAdmissible a b c ↔
      0 < a ∧ Int.gcd a (Int.gcd b c : ℤ) = 1 ∧ (Odd (a + b) ∨ Odd c) ∧
        ¬ IsSquare (b ^ 2 - 4 * a * c) :=
  Iff.rfl

/-- The leading coefficient `a` of an admissible triple `(a, b, c)` is positive. -/
theorem IsHardyLittlewoodFAdmissible.pos {a b c : ℤ}
    (h : IsHardyLittlewoodFAdmissible a b c) : 0 < a :=
  h.1

/-- The coefficients of an admissible triple `(a, b, c)` are coprime (`gcd(a, b, c) = 1`). -/
theorem IsHardyLittlewoodFAdmissible.gcd_eq_one {a b c : ℤ}
    (h : IsHardyLittlewoodFAdmissible a b c) : Int.gcd a (Int.gcd b c : ℤ) = 1 :=
  h.2.1

/-- An admissible triple `(a, b, c)` satisfies `Odd (a + b) ∨ Odd c`. -/
theorem IsHardyLittlewoodFAdmissible.odd_add_or_odd {a b c : ℤ}
    (h : IsHardyLittlewoodFAdmissible a b c) : Odd (a + b) ∨ Odd c :=
  h.2.2.1

/-- The discriminant `b ^ 2 - 4 * a * c` of an admissible triple `(a, b, c)` is not a square. -/
theorem IsHardyLittlewoodFAdmissible.not_isSquare_disc {a b c : ℤ}
    (h : IsHardyLittlewoodFAdmissible a b c) : ¬ IsSquare (b ^ 2 - 4 * a * c) :=
  h.2.2.2

private lemma not_isSquare_of_neg {d : ℤ} (hd : d < 0) : ¬ IsSquare d := by
  rintro ⟨r, rfl⟩
  have hnonneg : 0 ≤ r * r := mul_self_nonneg r
  linarith

/-- The quadratic polynomial `m ^ 2 + 1` (`(a, b, c) = (1, 0, 1)`) is admissible for
Hardy–Littlewood Conjecture F. -/
theorem isHardyLittlewoodFAdmissible_one_zero_one :
    IsHardyLittlewoodFAdmissible 1 0 1 := by
  refine ⟨by norm_num, by decide, Or.inl ⟨0, by ring⟩, ?_⟩
  exact not_isSquare_of_neg (by norm_num)

/-- The quadratic polynomial `m ^ 2 + 4` (`(a, b, c) = (1, 0, 4)`) is admissible for
Hardy–Littlewood Conjecture F. -/
theorem isHardyLittlewoodFAdmissible_one_zero_four :
    IsHardyLittlewoodFAdmissible 1 0 4 := by
  refine ⟨by norm_num, by decide, Or.inl ⟨0, by ring⟩, ?_⟩
  exact not_isSquare_of_neg (by norm_num)

/-- The quadratic polynomial `4 * m ^ 2 + 4 * m + 5 = (2 * m + 1) ^ 2 + 4`
(`(a, b, c) = (4, 4, 5)`) is admissible for Hardy–Littlewood Conjecture F. -/
theorem isHardyLittlewoodFAdmissible_four_four_five :
    IsHardyLittlewoodFAdmissible 4 4 5 := by
  refine ⟨by norm_num, by decide, Or.inr ⟨2, by ring⟩, ?_⟩
  exact not_isSquare_of_neg (by norm_num)

/-! ### Infinitude Predicates -/

/-- **The infinitude clause of Conjecture F for `(a, b, c)`**: there exist infinitely many positive
integers `m : ℕ` (`0 < m`) such that `a * m ^ 2 + b * m + c` is a positive prime in `ℤ`
(equivalently, `(a * m ^ 2 + b * m + c).toNat.Prime`). -/
@[expose]
def HardyLittlewoodConjectureFQualitativeFor (a b c : ℤ) : Prop :=
  {m : ℕ | 0 < m ∧ 0 < a * (m : ℤ) ^ 2 + b * (m : ℤ) + c ∧
    Prime (a * (m : ℤ) ^ 2 + b * (m : ℤ) + c)}.Infinite

/-- Unfolding identity for
`PaperLib.NumberTheory.Analytic.HardyLittlewoodConjectureFQualitativeFor`. -/
lemma hardyLittlewoodConjectureFQualitativeFor_def (a b c : ℤ) :
    HardyLittlewoodConjectureFQualitativeFor a b c =
      {m : ℕ | 0 < m ∧ 0 < a * (m : ℤ) ^ 2 + b * (m : ℤ) + c ∧
        Prime (a * (m : ℤ) ^ 2 + b * (m : ℤ) + c)}.Infinite :=
  rfl

/-- Characterization of `PaperLib.NumberTheory.Analytic.HardyLittlewoodConjectureFQualitativeFor`.
-/
@[grind =]
theorem hardyLittlewoodConjectureFQualitativeFor_iff {a b c : ℤ} :
    HardyLittlewoodConjectureFQualitativeFor a b c ↔
      {m : ℕ | 0 < m ∧ 0 < a * (m : ℤ) ^ 2 + b * (m : ℤ) + c ∧
        Prime (a * (m : ℤ) ^ 2 + b * (m : ℤ) + c)}.Infinite :=
  Iff.rfl

/-- Filter-frequent reformulation of
`PaperLib.NumberTheory.Analytic.HardyLittlewoodConjectureFQualitativeFor`. -/
theorem hardyLittlewoodConjectureFQualitativeFor_iff_frequently {a b c : ℤ} :
    HardyLittlewoodConjectureFQualitativeFor a b c ↔
      ∃ᶠ m : ℕ in atTop,
        0 < a * (m : ℤ) ^ 2 + b * (m : ℤ) + c ∧
          Prime (a * (m : ℤ) ^ 2 + b * (m : ℤ) + c) := by
  rw [hardyLittlewoodConjectureFQualitativeFor_iff, Set.infinite_iff_exists_gt,
    Filter.frequently_atTop]
  constructor
  · intro h N
    obtain ⟨m, hm, hgt⟩ := h N
    exact ⟨m, hgt.le, hm.2.1, hm.2.2⟩
  · intro h N
    obtain ⟨m, hge, hpos, hp⟩ := h (N + 1)
    exact ⟨m, ⟨by omega, hpos, hp⟩, by omega⟩

/-- **The infinitude clause of Hardy–Littlewood Conjecture F** (Hardy and Littlewood,
*Acta Math.* 44 (1923), §5.43, p. 48):
for every integer triple `(a, b, c)` satisfying `IsHardyLittlewoodFAdmissible a b c`
(`a > 0`, `gcd(a, b, c) = 1`, `Odd (a + b) ∨ Odd c`, and `¬ IsSquare (b ^ 2 - 4 * a * c)`),
there exist infinitely many positive integers `m` such that `a * m ^ 2 + b * m + c` is a
positive prime. -/
@[expose]
def HardyLittlewoodConjectureFQualitative : Prop :=
  ∀ a b c : ℤ, IsHardyLittlewoodFAdmissible a b c → HardyLittlewoodConjectureFQualitativeFor a b c

/-- Unfolding identity for `PaperLib.NumberTheory.Analytic.HardyLittlewoodConjectureFQualitative`.
-/
lemma hardyLittlewoodConjectureFQualitative_def :
    HardyLittlewoodConjectureFQualitative =
      (∀ a b c : ℤ, IsHardyLittlewoodFAdmissible a b c →
        HardyLittlewoodConjectureFQualitativeFor a b c) :=
  rfl

/-- Characterization of `PaperLib.NumberTheory.Analytic.HardyLittlewoodConjectureFQualitative`. -/
@[grind =]
theorem hardyLittlewoodConjectureFQualitative_iff :
    HardyLittlewoodConjectureFQualitative ↔
      ∀ a b c : ℤ, IsHardyLittlewoodFAdmissible a b c →
        HardyLittlewoodConjectureFQualitativeFor a b c :=
  Iff.rfl

/-! ### Sharpness of the Admissibility Conditions and Consequences -/

private lemma not_prime_mul_of_ge_two {x y : ℤ} (hx : 2 ≤ x) (hy : 2 ≤ y) :
    ¬ Prime (x * y) := by
  intro hprime
  have hnu_x : ¬ IsUnit x := by rw [Int.isUnit_iff]; omega
  have hnu_y : ¬ IsUnit y := by rw [Int.isUnit_iff]; omega
  rcases hprime.irreducible.isUnit_or_isUnit rfl with h1 | h2
  · exact hnu_x h1
  · exact hnu_y h2

private lemma not_hardyLittlewoodConjectureFQualitativeFor_of_not_prime {a b c : ℤ}
    (h : ∀ m : ℕ, 0 < m → 0 < a * (m : ℤ) ^ 2 + b * (m : ℤ) + c →
      ¬ Prime (a * (m : ℤ) ^ 2 + b * (m : ℤ) + c)) :
    ¬ HardyLittlewoodConjectureFQualitativeFor a b c := by
  rw [hardyLittlewoodConjectureFQualitativeFor_iff]
  have hemp :
      {m : ℕ | 0 < m ∧ 0 < a * (m : ℤ) ^ 2 + b * (m : ℤ) + c ∧
        Prime (a * (m : ℤ) ^ 2 + b * (m : ℤ) + c)} = ∅ := by
    ext m
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    exact h m
  rw [hemp]
  exact Set.finite_empty.not_infinite

/-- Dropping `0 < a` fails the infinitude conclusion: for `(a, b, c) = (-1, 0, 2)`,
`-m ^ 2 + 2 ≤ 1` for all `m ≥ 1`, so there are no positive prime values for `m ≥ 1`. -/
theorem not_hardyLittlewoodConjectureFQualitativeFor_neg_one_zero_two :
    ¬ HardyLittlewoodConjectureFQualitativeFor (-1) 0 2 := by
  refine not_hardyLittlewoodConjectureFQualitativeFor_of_not_prime fun m hm hpos hprime ↦ ?_
  have hm1 : (1 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
  have hsq : (1 : ℤ) ≤ (m : ℤ) ^ 2 := by nlinarith [hm1]
  have hval : (-1 : ℤ) * (m : ℤ) ^ 2 + 0 * (m : ℤ) + 2 = 1 := by linarith
  rw [hval] at hprime
  exact hprime.not_isUnit isUnit_one

/-- Dropping `gcd(a, b, c) = 1` fails the infinitude conclusion: for `(a, b, c) = (2, 0, 2)`,
`2 * m ^ 2 + 2 = 2 * (m ^ 2 + 1)` is never prime for `m ≥ 1`. -/
theorem not_hardyLittlewoodConjectureFQualitativeFor_two_zero_two :
    ¬ HardyLittlewoodConjectureFQualitativeFor 2 0 2 := by
  refine not_hardyLittlewoodConjectureFQualitativeFor_of_not_prime fun m hm _ hprime ↦ ?_
  have hm1 : (1 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
  have hfac : (2 : ℤ) * (m : ℤ) ^ 2 + 0 * (m : ℤ) + 2 = 2 * ((m : ℤ) ^ 2 + 1) := by ring
  rw [hfac] at hprime
  exact not_prime_mul_of_ge_two le_rfl (by nlinarith [hm1]) hprime

/-- Dropping `Odd (a + b) ∨ Odd c` fails the infinitude conclusion: for `(a, b, c) = (1, 1, 2)`,
`m ^ 2 + m + 2` is always even and `≥ 4` for `m ≥ 1`, hence never prime. -/
theorem not_hardyLittlewoodConjectureFQualitativeFor_one_one_two :
    ¬ HardyLittlewoodConjectureFQualitativeFor 1 1 2 := by
  refine not_hardyLittlewoodConjectureFQualitativeFor_of_not_prime fun m hm _ hprime ↦ ?_
  have heven : Even ((m : ℤ) * ((m : ℤ) + 1)) := by
    rcases Int.even_or_odd (m : ℤ) with h | h
    · exact h.mul_right _
    · exact (h.add_odd odd_one).mul_left _
  rcases heven with ⟨k, hk⟩
  have hfac : (1 : ℤ) * (m : ℤ) ^ 2 + 1 * (m : ℤ) + 2 = 2 * (k + 1) := by
    calc
      (1 : ℤ) * (m : ℤ) ^ 2 + 1 * (m : ℤ) + 2 = (m : ℤ) * ((m : ℤ) + 1) + 2 := by ring
      _ = (k + k) + 2 := by rw [hk]
      _ = 2 * (k + 1) := by ring
  rw [hfac] at hprime
  have hm1 : (1 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
  have hk1 : (1 : ℤ) ≤ k := by nlinarith [hm1, hk]
  exact not_prime_mul_of_ge_two le_rfl (by omega) hprime

/-- Dropping `¬ IsSquare (b ^ 2 - 4 * a * c)` fails the infinitude conclusion:
for `(a, b, c) = (1, 0, -1)` (where `b ^ 2 - 4 * a * c = 4 = 2 ^ 2`),
`m ^ 2 - 1 = (m - 1) * (m + 1)` is prime only for `m = 2`. -/
theorem not_hardyLittlewoodConjectureFQualitativeFor_one_zero_neg_one :
    ¬ HardyLittlewoodConjectureFQualitativeFor 1 0 (-1) := by
  rw [hardyLittlewoodConjectureFQualitativeFor_iff]
  have hsub :
      {m : ℕ | 0 < m ∧ 0 < (1 : ℤ) * (m : ℤ) ^ 2 + 0 * (m : ℤ) + (-1) ∧
        Prime ((1 : ℤ) * (m : ℤ) ^ 2 + 0 * (m : ℤ) + (-1))} ⊆ {1, 2} := by
    intro m ⟨_, _, hprime⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    by_contra! hne
    have hm3 : (3 : ℤ) ≤ (m : ℤ) := by omega
    have hfac :
        (1 : ℤ) * (m : ℤ) ^ 2 + 0 * (m : ℤ) + (-1) = ((m : ℤ) - 1) * ((m : ℤ) + 1) := by
      ring
    rw [hfac] at hprime
    exact not_prime_mul_of_ge_two (by omega) (by omega) hprime
  exact ((Set.finite_singleton 2).insert 1 |>.subset hsub).not_infinite

/-- Under `HardyLittlewoodConjectureFQualitative`, there exist infinitely many positive
integers `s : ℕ` such that `s ^ 2 + 4` is prime. -/
theorem HardyLittlewoodConjectureFQualitative.infinite_prime_sq_add_four
    (hHL : HardyLittlewoodConjectureFQualitative) :
    {s : ℕ | 0 < s ∧ (s ^ 2 + 4).Prime}.Infinite := by
  have h := hHL 1 0 4 isHardyLittlewoodFAdmissible_one_zero_four
  rw [hardyLittlewoodConjectureFQualitativeFor_iff] at h
  refine h.mono ?_
  rintro s ⟨hs, -, hprime⟩
  refine ⟨hs, ?_⟩
  have hcast : ((s ^ 2 + 4 : ℕ) : ℤ) = (1 : ℤ) * (s : ℤ) ^ 2 + 0 * (s : ℤ) + 4 := by
    push_cast; ring
  have hp' : Prime ((s ^ 2 + 4 : ℕ) : ℤ) := hcast ▸ hprime
  exact Nat.prime_iff_prime_int.mpr hp'

/-- Under `HardyLittlewoodConjectureFQualitative`, there exist infinitely many positive odd
integers `s : ℕ` such that `s ^ 2 + 4` is prime (and hence `(s ^ 2 + 4) % 8 = 5`). -/
theorem HardyLittlewoodConjectureFQualitative.infinite_odd_prime_sq_add_four
    (hHL : HardyLittlewoodConjectureFQualitative) :
    {s : ℕ | Odd s ∧ (s ^ 2 + 4).Prime ∧ (s ^ 2 + 4) % 8 = 5}.Infinite := by
  refine (hHL.infinite_prime_sq_add_four).mono ?_
  rintro s ⟨_, hprime⟩
  have hodd : Odd s := by
    by_contra heven
    rw [Nat.not_odd_iff_even] at heven
    rcases heven with ⟨k, rfl⟩
    have hdvd : 2 ∣ (k + k) ^ 2 + 4 := ⟨2 * k ^ 2 + 2, by ring⟩
    have hgt2 : (k + k) ^ 2 + 4 ≠ 2 :=
      Nat.ne_of_gt (Nat.lt_of_lt_of_le (by norm_num) (Nat.le_add_left 4 _))
    have hmod1 : ((k + k) ^ 2 + 4) % 2 = 1 :=
      (Nat.Prime.eq_two_or_odd hprime).resolve_left hgt2
    rw [Nat.dvd_iff_mod_eq_zero.mp hdvd] at hmod1
    omega
  refine ⟨hodd, hprime, ?_⟩
  rcases hodd with ⟨k, rfl⟩
  rcases Nat.even_mul_succ_self k with ⟨m, hm⟩
  have h8 : (2 * k + 1) ^ 2 + 4 = 8 * m + 5 := by
    calc
      (2 * k + 1) ^ 2 + 4 = 4 * (k * (k + 1)) + 5 := by ring
      _ = 4 * (m + m) + 5 := by rw [hm]
      _ = 8 * m + 5 := by ring
  rw [h8]
  omega

end PaperLib.NumberTheory.Analytic
