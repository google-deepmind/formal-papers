/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Data.Int.Lucas
public import Mathlib.Algebra.Ring.NegOnePow
public import Mathlib.NumberTheory.Real.GoldenRatio

import PaperLib.NumberTheory.LucasLehmer.LucasNumber

/-!
# Binet Formulas, Golden-Power Identities, and Koshy–Vajda Laws for Bilateral Lucas Numbers

Extending the bilateral companion Lucas sequence `Int.lucas : ℤ → ℤ` from
`PaperLib.Data.Int.Lucas` and the natural Binet identity `PaperLib.Real.coe_lucas_eq` from
`PaperLib.NumberTheory.LucasLehmer.LucasNumber`, this module establishes supplementary small values,
positivity, signed reflection, Cassini's Lucas identity, and period-`3` parity; the bilateral
real Binet formula `(Int.lucas n : ℝ) = φ ^ n + ψ ^ n`, de Moivre–Lucas power decompositions,
quadratic golden-power factorizations, and Koshy–Hoggatt mixed Fibonacci–Lucas golden shift
identities; and the two-parameter Koshy–Vajda Fibonacci–Lucas product, shift-sum, product-to-sum
linearization, and bilinear addition identities over `ℝ`, `ℤ`, `ℕ`, and arbitrary division rings.

All public declarations live under `namespace PaperLib` (`PaperLib.Nat`, `PaperLib.Int`,
`PaperLib.Real`), and all results are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main results

* `PaperLib.Real.coe_intLucas_eq`,
  `PaperLib.Real.goldenRatio_zpow_eq_intLucas_add_intFib_mul_sqrt_five_div_two`,
  `PaperLib.Real.goldenConj_zpow_eq_intLucas_sub_intFib_mul_sqrt_five_div_two`: bilateral Binet
  formula for `Int.lucas` and de Moivre–Lucas golden-power decompositions.
* `PaperLib.Real.goldenRatio_zpow_two_mul_add_neg_one_zpow_succ`,
  `PaperLib.Real.goldenRatio_zpow_two_mul_add_neg_one_zpow`,
  `PaperLib.Real.goldenConj_zpow_two_mul_add_neg_one_zpow_succ`,
  `PaperLib.Real.goldenConj_zpow_two_mul_add_neg_one_zpow` (with `ℕ`-exponent specializations):
  quadratic golden-power factorizations in terms of `Int.fib` and `Int.lucas`.
* `PaperLib.Real.intFib_mul_goldenRatio_zpow_sub_intFib_add`,
  `PaperLib.Real.intFib_add_sub_goldenConj_zpow_mul_intFib`,
  `PaperLib.Real.intLucas_add_sub_mul_goldenRatio_zpow`,
  `PaperLib.Real.intLucas_add_sub_mul_goldenConj_zpow`,
  `PaperLib.Real.intFib_add_sub_mul_goldenRatio_zpow`,
  `PaperLib.Real.intFib_add_sub_mul_goldenConj_zpow` (with `ℕ`-indexed specializations):
  Koshy–Hoggatt mixed Fibonacci–Lucas golden shift identities.
* `PaperLib.Int.fib_sq_add_neg_one_pow_natAbs_mul_fib_sq`,
  `PaperLib.Int.coe_fib_sq_add_neg_one_zpow_mul_fib_sq`,
  `PaperLib.Int.fib_add_add_neg_one_pow_mul_fib_sub`,
  `PaperLib.Int.fib_add_add_neg_one_pow_succ_mul_fib_sub`,
  `PaperLib.Int.fib_add_add_negOnePow_mul_fib_sub`,
  `PaperLib.Int.fib_add_sub_negOnePow_mul_fib_sub`,
  `PaperLib.Int.lucas_mul_fib_add_fib_mul_lucas`,
  `PaperLib.Int.lucas_add_add_neg_one_pow_mul_lucas_sub`,
  `PaperLib.Int.lucas_add_add_neg_one_pow_succ_mul_lucas_sub`,
  `PaperLib.Int.lucas_add_add_negOnePow_mul_lucas_sub`,
  `PaperLib.Int.lucas_add_sub_negOnePow_mul_lucas_sub`,
  `PaperLib.Int.five_mul_fib_add_mul_fib_add`,
  `PaperLib.Int.lucas_add_mul_fib_add`,
  `PaperLib.Int.lucas_add_mul_lucas_add`,
  `PaperLib.Int.lucas_mul_lucas_add_five_mul_fib_mul_fib` (with `ℝ`, `ℤ`-parity,
  `[DivisionRing R]`, and `ℕ` specializations): Koshy–Vajda two-parameter Fibonacci–Lucas
  identities.
* `PaperLib.Int.lucas_add_one_mul_lucas_sub_one_sub_lucas_sq`,
  `PaperLib.Int.even_lucas_iff_three_dvd`, `PaperLib.Int.coe_negOnePow_zpow`,
  `PaperLib.Int.fib_neg_eq_neg_negOnePow_mul`, `PaperLib.Int.lucas_neg_eq_neg_one_pow_mul`,
  `PaperLib.Int.lucas_neg_eq_negOnePow_mul`, `PaperLib.Int.coe_fib_neg_zpow`,
  `PaperLib.Int.coe_lucas_neg`: bilateral Cassini identity, period-`3` parity, and signed
  reflection laws.

## References

* T. Koshy, *Fibonacci and Lucas Numbers with Applications* (2001), John Wiley & Sons,
  `doi:10.1002/9781118033067`.
* S. Vajda, *Fibonacci and Lucas Numbers, and the Golden Section: Theory and Applications* (1989),
  Ellis Horwood, Chichester.
* R. L. Graham, D. E. Knuth, and O. Patashnik, *Concrete Mathematics: A Foundation for Computer
  Science* (1994), 2nd ed., Addison-Wesley, ISBN 978-0-201-55802-9.
* É. Lucas, *Théorie des fonctions numériques simplement périodiques* (1878), Amer. J. Math. 1,
  184–240, 289–321.
* Kunle Adegoke, Robert Frontczak, Taras Goy, *On some series involving the binomial
  coefficients $\binom{3n}{n}$*, arXiv:2306.16889 (2023) (source licensed under CC BY 4.0).

## Tags

Lucas numbers, Fibonacci numbers, Binet formula, golden ratio, Koshy identities, Vajda identities,
Cassini identity
-/

public section

namespace PaperLib

namespace Nat

/-- Small value `Nat.lucas 3 = 4`. -/
@[grind =]
theorem lucas_three : Nat.lucas 3 = 4 := by
  rw [show (3 : ℕ) = 1 + 2 from rfl, Nat.lucas_add_two, Nat.lucas_one, Nat.lucas_two]

/-- Small value `Nat.lucas 4 = 7`. -/
@[grind =]
theorem lucas_four : Nat.lucas 4 = 7 := by
  rw [show (4 : ℕ) = 2 + 2 from rfl, Nat.lucas_add_two, Nat.lucas_two, lucas_three]

end Nat

namespace Int

/-! ### Small values, positivity, sharpness, and signed reflection -/

/-- Small value `Int.lucas 3 = 4`. -/
@[simp, grind =]
theorem lucas_three : Int.lucas 3 = 4 := by
  simpa [PaperLib.Nat.lucas_three] using Int.lucas_natCast 3

/-- Small value `Int.lucas 4 = 7`. -/
@[simp, grind =]
theorem lucas_four : Int.lucas 4 = 7 := by
  simpa [PaperLib.Nat.lucas_four] using Int.lucas_natCast 4

/-- Negative-index value `Int.lucas (-3) = -4`. -/
@[simp, grind =]
theorem lucas_neg_three : Int.lucas (-3) = -4 := by
  rw [show (-3 : ℤ) = -(3 : ℕ) from rfl, Int.lucas_neg_natCast, PaperLib.Nat.lucas_three]
  norm_num

/-- Negative-index value `Int.lucas (-4) = 7`. -/
@[simp, grind =]
theorem lucas_neg_four : Int.lucas (-4) = 7 := by
  rw [show (-4 : ℤ) = -(4 : ℕ) from rfl, Int.lucas_neg_natCast, PaperLib.Nat.lucas_four]
  norm_num

/-- Even-indexed Lucas identity `Int.lucas (2 * n) = Nat.lucas (2 * n).natAbs`. -/
theorem lucas_two_mul_eq_natLucas_natAbs (n : ℤ) :
    Int.lucas (2 * n) = Nat.lucas (2 * n).natAbs :=
  Int.lucas_of_even (even_two_mul n)

/-- On nonnegative integers `0 ≤ n`, `1 ≤ Int.lucas n`. -/
theorem one_le_lucas_of_nonneg {n : ℤ} (hn : 0 ≤ n) : 1 ≤ Int.lucas n := by
  rw [Int.lucas_of_nonneg hn]
  exact_mod_cast Nat.one_le_lucas n.toNat

/-- On nonnegative integers `0 ≤ n`, `Int.lucas n` is strictly positive. -/
theorem lucas_pos_of_nonneg {n : ℤ} (hn : 0 ≤ n) : 0 < Int.lucas n :=
  lt_of_lt_of_le zero_lt_one (one_le_lucas_of_nonneg hn)

/-- Sharpness separation between `Int.fib` and `Int.lucas`: `Int.fib` vanishes at `0`, whereas
`Int.lucas n ≠ 0` for every integer `n : ℤ`. -/
theorem fib_zero_and_forall_lucas_ne_zero : Int.fib 0 = 0 ∧ ∀ n : ℤ, Int.lucas n ≠ 0 :=
  ⟨Int.fib_zero, Int.lucas_ne_zero⟩

/-- Negativity witness showing that `0 ≤ n` in `PaperLib.Int.lucas_pos_of_nonneg` cannot be
omitted: `Int.lucas (-1) = -1 < 0`. -/
theorem exists_lucas_neg : ∃ n : ℤ, Int.lucas n < 0 :=
  ⟨-1, by rw [Int.lucas_neg_one]; norm_num⟩

/-- Signed reflection law `Int.lucas (-n) = (-1) ^ n.natAbs * Int.lucas n` for all `n : ℤ`. -/
theorem lucas_neg_eq_neg_one_pow_mul (n : ℤ) :
    Int.lucas (-n) = (-1 : ℤ) ^ n.natAbs * Int.lucas n := by
  rw [Int.lucas_neg]
  rcases n.natAbs.even_or_odd with he | ho
  · have hez : Even n := Int.natAbs_even.mp he
    simp [hez, he.neg_one_pow]
  · have hnez : ¬ Even n := fun h ↦ Nat.not_even_iff_odd.mpr ho (Int.natAbs_even.mpr h)
    simp [hnez, ho.neg_one_pow]

private lemma neg_one_zpow_eq_pow_natAbs {R : Type*} [DivisionRing R] (k : ℤ) :
    (-1 : R) ^ k = (-1 : R) ^ k.natAbs := by
  obtain ⟨m, rfl | rfl⟩ := k.eq_nat_or_neg
  · simp
  · rw [zpow_neg, zpow_natCast, ← inv_pow, inv_neg, inv_one, Int.natAbs_neg, Int.natAbs_natCast]

/-- Over any division ring `R`, casting `(n.negOnePow : ℤ)` to `R` equals `(-1 : R) ^ n` for
every integer `n : ℤ`. -/
theorem coe_negOnePow_zpow {R : Type*} [DivisionRing R] (n : ℤ) :
    ((n.negOnePow : ℤ) : R) = (-1 : R) ^ n := by
  have hcoe : (n.negOnePow : ℤ) = (-1 : ℤ) ^ n.natAbs := Int.coe_negOnePow ℤ n
  rw [hcoe]
  push_cast
  exact (neg_one_zpow_eq_pow_natAbs n).symm

/-- Reflection symmetry for `Int.fib` expressed with `Int.negOnePow`:
`Int.fib (-n) = -(n.negOnePow : ℤ) * Int.fib n` for all `n : ℤ`. -/
theorem fib_neg_eq_neg_negOnePow_mul (n : ℤ) :
    Int.fib (-n) = -(n.negOnePow : ℤ) * Int.fib n := by
  rcases Int.even_or_odd n with hn | hn
  · rw [Int.fib_neg, ite_eq_left hn, Int.negOnePow_even _ hn, Units.val_one, neg_mul, one_mul]
  · have hnot : ¬ Even n := Int.not_even_iff_odd.mpr hn
    rw [Int.fib_neg, ite_eq_right hnot, Int.negOnePow_odd _ hn, Units.val_neg, Units.val_one,
      neg_neg, one_mul]

/-- Reflection symmetry for `Int.lucas` expressed with `Int.negOnePow`:
`Int.lucas (-n) = (n.negOnePow : ℤ) * Int.lucas n` for all `n : ℤ`. -/
theorem lucas_neg_eq_negOnePow_mul (n : ℤ) :
    Int.lucas (-n) = (n.negOnePow : ℤ) * Int.lucas n := by
  have hcoe : (n.negOnePow : ℤ) = (-1 : ℤ) ^ n.natAbs := Int.coe_negOnePow ℤ n
  rw [lucas_neg_eq_neg_one_pow_mul, hcoe]

/-- Over any division ring `R`, `(Int.fib (-n) : R) = (-1 : R) ^ (n - 1) * (Int.fib n : R)`
for every integer `n : ℤ`. -/
theorem coe_fib_neg_zpow {R : Type*} [DivisionRing R] (n : ℤ) :
    (Int.fib (-n) : R) = (-1 : R) ^ (n - 1) * (Int.fib n : R) := by
  have hne : (-1 : R) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  rw [fib_neg_eq_neg_negOnePow_mul, Int.cast_mul, Int.cast_neg, coe_negOnePow_zpow,
    zpow_sub₀ hne, zpow_one, div_neg, div_one, neg_mul]

/-- Over any division ring `R`, `(Int.lucas (-n) : R) = (-1 : R) ^ n * Int.lucas n`. -/
theorem coe_lucas_neg {R : Type*} [DivisionRing R] (n : ℤ) :
    (Int.lucas (-n) : R) = (-1 : R) ^ n * Int.lucas n := by
  rw [lucas_neg_eq_neg_one_pow_mul]
  push_cast
  rw [← neg_one_zpow_eq_pow_natAbs]

end Int

namespace Real

open scoped goldenRatio

/-! ### Two-sided Binet formula, golden-power identities, and mixed Fibonacci–golden laws -/

/-- **Binet's formula** for integer-indexed companion Lucas numbers:
`(Int.lucas n : ℝ) = φ ^ n + ψ ^ n` for all `n : ℤ`. -/
theorem coe_intLucas_eq (n : ℤ) : (Int.lucas n : ℝ) = φ ^ n + ψ ^ n := by
  obtain ⟨k, rfl | rfl⟩ := n.eq_nat_or_neg
  · simpa using Real.coe_lucas_eq k
  · rw [Int.lucas_neg_natCast, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
      Int.cast_natCast, Real.coe_lucas_eq, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast,
      ← inv_pow, ← inv_pow, Real.inv_goldenRatio, Real.inv_goldenConj,
      show (-ψ) ^ k = (-1 : ℝ) ^ k * ψ ^ k by rw [← neg_one_mul, mul_pow],
      show (-φ) ^ k = (-1 : ℝ) ^ k * φ ^ k by rw [← neg_one_mul, mul_pow]]
    ring

private lemma sub_zpow_golden_eq_intFib_mul_sqrt_five (n : ℤ) :
    φ ^ n - ψ ^ n = (Int.fib n : ℝ) * √5 := by
  have h5 : (√5 : ℝ) ≠ 0 := by positivity
  rw [Real.coe_intFib_eq, div_mul_cancel₀ _ h5]

private lemma goldenRatio_zpow_mul_goldenConj_zpow (n : ℤ) :
    φ ^ n * ψ ^ n = (-1 : ℝ) ^ n := by
  rw [← mul_zpow, Real.goldenRatio_mul_goldenConj]

private lemma neg_one_zpow_sub_one (k : ℤ) :
    (-1 : ℝ) ^ (k - 1) = -((-1 : ℝ) ^ k) := by
  have h : (-1 : ℝ) ^ k = (-1 : ℝ) ^ (k - 1) * (-1 : ℝ) := by
    rw [← zpow_add_one₀ (by norm_num), sub_add_cancel]
  linarith

private lemma neg_one_zpow_add_eq_sub (n m : ℤ) :
    (-1 : ℝ) ^ (n + m) = (-1 : ℝ) ^ (n - m) := by
  have h : n + m = (n - m) + 2 * m := by ring
  rw [h, zpow_add₀ (by norm_num), zpow_mul, show (-1 : ℝ) ^ (2 : ℤ) = 1 by norm_num,
    one_zpow, mul_one]

/-- De Moivre–Lucas power decomposition `φ ^ n = (Int.lucas n + Int.fib n * √5) / 2` for all
`n : ℤ`. -/
theorem goldenRatio_zpow_eq_intLucas_add_intFib_mul_sqrt_five_div_two (n : ℤ) :
    φ ^ n = ((Int.lucas n : ℝ) + Int.fib n * √5) / 2 := by
  rw [coe_intLucas_eq, ← sub_zpow_golden_eq_intFib_mul_sqrt_five]; ring

/-- De Moivre–Lucas conjugate power decomposition `ψ ^ n = (Int.lucas n - Int.fib n * √5) / 2` for
all `n : ℤ`. -/
theorem goldenConj_zpow_eq_intLucas_sub_intFib_mul_sqrt_five_div_two (n : ℤ) :
    ψ ^ n = ((Int.lucas n : ℝ) - Int.fib n * √5) / 2 := by
  rw [coe_intLucas_eq, ← sub_zpow_golden_eq_intFib_mul_sqrt_five]; ring

/-- Quadratic golden-power identity `φ ^ (2 * r) + (-1) ^ (r + 1) = φ ^ r * Int.fib r * √5` for
all `r : ℤ`. -/
theorem goldenRatio_zpow_two_mul_add_neg_one_zpow_succ (r : ℤ) :
    φ ^ (2 * r) + (-1 : ℝ) ^ (r + 1) = φ ^ r * Int.fib r * √5 := by
  have h2r : φ ^ (2 * r) = φ ^ r * φ ^ r := by rw [two_mul, zpow_add₀ Real.goldenRatio_ne_zero]
  have hsign : (-1 : ℝ) ^ (r + 1) = -(φ ^ r * ψ ^ r) := by
    rw [zpow_add_one₀ (by norm_num), ← goldenRatio_zpow_mul_goldenConj_zpow]; ring
  rw [h2r, hsign, mul_assoc, ← sub_zpow_golden_eq_intFib_mul_sqrt_five]; ring

/-- Quadratic golden-power identity `φ ^ (2 * r) + (-1) ^ r = φ ^ r * Int.lucas r` for all
`r : ℤ`. -/
theorem goldenRatio_zpow_two_mul_add_neg_one_zpow (r : ℤ) :
    φ ^ (2 * r) + (-1 : ℝ) ^ r = φ ^ r * Int.lucas r := by
  have h2r : φ ^ (2 * r) = φ ^ r * φ ^ r := by rw [two_mul, zpow_add₀ Real.goldenRatio_ne_zero]
  rw [h2r, ← goldenRatio_zpow_mul_goldenConj_zpow, coe_intLucas_eq]; ring

/-- Quadratic conjugate golden-power identity
`ψ ^ (2 * r) + (-1) ^ (r + 1) = -(ψ ^ r * Int.fib r * √5)` for all `r : ℤ`. -/
theorem goldenConj_zpow_two_mul_add_neg_one_zpow_succ (r : ℤ) :
    ψ ^ (2 * r) + (-1 : ℝ) ^ (r + 1) = -(ψ ^ r * Int.fib r * √5) := by
  have h2r : ψ ^ (2 * r) = ψ ^ r * ψ ^ r := by rw [two_mul, zpow_add₀ Real.goldenConj_ne_zero]
  have hsign : (-1 : ℝ) ^ (r + 1) = -(φ ^ r * ψ ^ r) := by
    rw [zpow_add_one₀ (by norm_num), ← goldenRatio_zpow_mul_goldenConj_zpow]; ring
  rw [h2r, hsign, mul_assoc, ← sub_zpow_golden_eq_intFib_mul_sqrt_five]; ring

/-- Quadratic conjugate golden-power identity `ψ ^ (2 * r) + (-1) ^ r = ψ ^ r * Int.lucas r` for
all `r : ℤ`. -/
theorem goldenConj_zpow_two_mul_add_neg_one_zpow (r : ℤ) :
    ψ ^ (2 * r) + (-1 : ℝ) ^ r = ψ ^ r * Int.lucas r := by
  have h2r : ψ ^ (2 * r) = ψ ^ r * ψ ^ r := by rw [two_mul, zpow_add₀ Real.goldenConj_ne_zero]
  rw [h2r, ← goldenRatio_zpow_mul_goldenConj_zpow, coe_intLucas_eq]; ring

/-- Natural-exponent quadratic golden-power identity
`φ ^ (2 * r) + (-1) ^ (r + 1) = φ ^ r * Nat.fib r * √5`. -/
theorem goldenRatio_pow_two_mul_add_neg_one_pow_succ (r : ℕ) :
    φ ^ (2 * r) + (-1 : ℝ) ^ (r + 1) = φ ^ r * Nat.fib r * √5 := by
  simpa [← zpow_natCast] using goldenRatio_zpow_two_mul_add_neg_one_zpow_succ r

/-- Natural-exponent quadratic golden-power identity
`φ ^ (2 * r) + (-1) ^ r = φ ^ r * Nat.lucas r`. -/
theorem goldenRatio_pow_two_mul_add_neg_one_pow (r : ℕ) :
    φ ^ (2 * r) + (-1 : ℝ) ^ r = φ ^ r * Nat.lucas r := by
  simpa [← zpow_natCast] using goldenRatio_zpow_two_mul_add_neg_one_zpow r

/-- Natural-exponent quadratic conjugate golden-power identity
`ψ ^ (2 * r) + (-1) ^ (r + 1) = -(ψ ^ r * Nat.fib r * √5)`. -/
theorem goldenConj_pow_two_mul_add_neg_one_pow_succ (r : ℕ) :
    ψ ^ (2 * r) + (-1 : ℝ) ^ (r + 1) = -(ψ ^ r * Nat.fib r * √5) := by
  simpa [← zpow_natCast] using goldenConj_zpow_two_mul_add_neg_one_zpow_succ r

/-- Natural-exponent quadratic conjugate golden-power identity
`ψ ^ (2 * r) + (-1) ^ r = ψ ^ r * Nat.lucas r`. -/
theorem goldenConj_pow_two_mul_add_neg_one_pow (r : ℕ) :
    ψ ^ (2 * r) + (-1 : ℝ) ^ r = ψ ^ r * Nat.lucas r := by
  simpa [← zpow_natCast] using goldenConj_zpow_two_mul_add_neg_one_zpow r

/-- **Koshy's mixed Fibonacci–golden identity** (`φ`-form): for all `p, q : ℤ`,
`(Int.fib p : ℝ) * φ ^ q - Int.fib (p + q) = -(ψ ^ p * Int.fib q)`. -/
theorem intFib_mul_goldenRatio_zpow_sub_intFib_add (p q : ℤ) :
    (Int.fib p : ℝ) * φ ^ q - Int.fib (p + q) = -(ψ ^ p * Int.fib q) := by
  have h5 : (√5 : ℝ) ≠ 0 := by positivity
  apply mul_right_cancel₀ h5
  calc
    ((Int.fib p : ℝ) * φ ^ q - Int.fib (p + q)) * √5
      = ((Int.fib p : ℝ) * √5) * φ ^ q - (Int.fib (p + q) : ℝ) * √5 := by ring
    _ = (φ ^ p - ψ ^ p) * φ ^ q - (φ ^ (p + q) - ψ ^ (p + q)) := by
        rw [← sub_zpow_golden_eq_intFib_mul_sqrt_five, ← sub_zpow_golden_eq_intFib_mul_sqrt_five]
    _ = (φ ^ p - ψ ^ p) * φ ^ q - (φ ^ p * φ ^ q - ψ ^ p * ψ ^ q) := by
        rw [zpow_add₀ Real.goldenRatio_ne_zero, zpow_add₀ Real.goldenConj_ne_zero]
    _ = -(ψ ^ p * (φ ^ q - ψ ^ q)) := by ring
    _ = -(ψ ^ p * Int.fib q) * √5 := by
        rw [sub_zpow_golden_eq_intFib_mul_sqrt_five]
        ring

/-- **Koshy's mixed Fibonacci–golden identity** (`ψ`-form): for all `p, q : ℤ`,
`(Int.fib (p + q) : ℝ) - ψ ^ q * Int.fib p = φ ^ p * Int.fib q`. -/
theorem intFib_add_sub_goldenConj_zpow_mul_intFib (p q : ℤ) :
    (Int.fib (p + q) : ℝ) - ψ ^ q * Int.fib p = φ ^ p * Int.fib q := by
  have h5 : (√5 : ℝ) ≠ 0 := by positivity
  apply mul_right_cancel₀ h5
  calc
    ((Int.fib (p + q) : ℝ) - ψ ^ q * Int.fib p) * √5
      = (Int.fib (p + q) : ℝ) * √5 - ψ ^ q * ((Int.fib p : ℝ) * √5) := by ring
    _ = (φ ^ (p + q) - ψ ^ (p + q)) - ψ ^ q * (φ ^ p - ψ ^ p) := by
        rw [← sub_zpow_golden_eq_intFib_mul_sqrt_five, ← sub_zpow_golden_eq_intFib_mul_sqrt_five]
    _ = (φ ^ p * φ ^ q - ψ ^ p * ψ ^ q) - ψ ^ q * (φ ^ p - ψ ^ p) := by
        rw [zpow_add₀ Real.goldenRatio_ne_zero, zpow_add₀ Real.goldenConj_ne_zero]
    _ = φ ^ p * (φ ^ q - ψ ^ q) := by ring
    _ = (φ ^ p * Int.fib q) * √5 := by
        rw [sub_zpow_golden_eq_intFib_mul_sqrt_five]
        ring

/-- Natural-indexed specialization of Koshy's mixed Fibonacci–golden identity (`φ`-form):
`(Nat.fib p : ℝ) * φ ^ q - Nat.fib (p + q) = -(ψ ^ p * Nat.fib q)`. -/
theorem fib_mul_goldenRatio_pow_sub_fib_add (p q : ℕ) :
    (Nat.fib p : ℝ) * φ ^ q - Nat.fib (p + q) = -(ψ ^ p * Nat.fib q) := by
  have h := intFib_mul_goldenRatio_zpow_sub_intFib_add p q
  rwa [show ((p : ℤ) + q) = ((p + q : ℕ) : ℤ) from rfl, zpow_natCast, zpow_natCast,
    Int.fib_natCast, Int.fib_natCast, Int.fib_natCast, Int.cast_natCast, Int.cast_natCast,
    Int.cast_natCast] at h

/-- Natural-indexed specialization of Koshy's mixed Fibonacci–golden identity (`ψ`-form):
`(Nat.fib (p + q) : ℝ) - ψ ^ q * Nat.fib p = φ ^ p * Nat.fib q`. -/
theorem fib_add_sub_goldenConj_pow_mul_fib (p q : ℕ) :
    (Nat.fib (p + q) : ℝ) - ψ ^ q * Nat.fib p = φ ^ p * Nat.fib q := by
  have h := intFib_add_sub_goldenConj_zpow_mul_intFib p q
  rwa [show ((p : ℤ) + q) = ((p + q : ℕ) : ℤ) from rfl, zpow_natCast, zpow_natCast,
    Int.fib_natCast, Int.fib_natCast, Int.fib_natCast, Int.cast_natCast, Int.cast_natCast,
    Int.cast_natCast] at h

/-- **Hoggatt shift identity** for `Int.lucas` and `φ`: for all `p, q : ℤ`,
`(Int.lucas (p + q) : ℝ) - (Int.lucas p : ℝ) * φ ^ q = -√5 * ψ ^ p * (Int.fib q : ℝ)`. -/
theorem intLucas_add_sub_mul_goldenRatio_zpow (p q : ℤ) :
    (Int.lucas (p + q) : ℝ) - (Int.lucas p : ℝ) * φ ^ q =
      -√5 * ψ ^ p * (Int.fib q : ℝ) := by
  rw [coe_intLucas_eq (p + q), coe_intLucas_eq p,
    zpow_add₀ Real.goldenRatio_ne_zero, zpow_add₀ Real.goldenConj_ne_zero]
  calc
    (φ ^ p * φ ^ q + ψ ^ p * ψ ^ q) - (φ ^ p + ψ ^ p) * φ ^ q
      = -ψ ^ p * (φ ^ q - ψ ^ q) := by ring
    _ = -√5 * ψ ^ p * (Int.fib q : ℝ) := by
        rw [sub_zpow_golden_eq_intFib_mul_sqrt_five]
        ring

/-- **Hoggatt shift identity** for `Int.lucas` and `ψ`: for all `p, q : ℤ`,
`(Int.lucas (p + q) : ℝ) - (Int.lucas p : ℝ) * ψ ^ q = √5 * φ ^ p * (Int.fib q : ℝ)`. -/
theorem intLucas_add_sub_mul_goldenConj_zpow (p q : ℤ) :
    (Int.lucas (p + q) : ℝ) - (Int.lucas p : ℝ) * ψ ^ q =
      √5 * φ ^ p * (Int.fib q : ℝ) := by
  rw [coe_intLucas_eq (p + q), coe_intLucas_eq p,
    zpow_add₀ Real.goldenRatio_ne_zero, zpow_add₀ Real.goldenConj_ne_zero]
  calc
    (φ ^ p * φ ^ q + ψ ^ p * ψ ^ q) - (φ ^ p + ψ ^ p) * ψ ^ q
      = φ ^ p * (φ ^ q - ψ ^ q) := by ring
    _ = √5 * φ ^ p * (Int.fib q : ℝ) := by
        rw [sub_zpow_golden_eq_intFib_mul_sqrt_five]
        ring

/-- **Hoggatt shift identity** for `Int.fib` and `φ`: for all `p, q : ℤ`,
`(Int.fib (p + q) : ℝ) - (Int.fib p : ℝ) * φ ^ q = ψ ^ p * (Int.fib q : ℝ)`. -/
theorem intFib_add_sub_mul_goldenRatio_zpow (p q : ℤ) :
    (Int.fib (p + q) : ℝ) - (Int.fib p : ℝ) * φ ^ q = ψ ^ p * (Int.fib q : ℝ) := by
  linarith [intFib_mul_goldenRatio_zpow_sub_intFib_add p q]

/-- **Hoggatt shift identity** for `Int.fib` and `ψ`: for all `p, q : ℤ`,
`(Int.fib (p + q) : ℝ) - (Int.fib p : ℝ) * ψ ^ q = φ ^ p * (Int.fib q : ℝ)`. -/
theorem intFib_add_sub_mul_goldenConj_zpow (p q : ℤ) :
    (Int.fib (p + q) : ℝ) - (Int.fib p : ℝ) * ψ ^ q = φ ^ p * (Int.fib q : ℝ) := by
  simpa [mul_comm] using intFib_add_sub_goldenConj_zpow_mul_intFib p q

/-! ### Two-parameter Koshy–Vajda identities over `ℝ` -/

private lemma zpow_shift_pair (n m : ℤ) :
    φ ^ n = φ ^ (n - m) * φ ^ m ∧ ψ ^ n = ψ ^ (n - m) * ψ ^ m ∧
      φ ^ (n + m) = φ ^ (n - m) * (φ ^ m) ^ 2 ∧
      ψ ^ (n + m) = ψ ^ (n - m) * (ψ ^ m) ^ 2 := by
  have hn : n = (n - m) + m := by ring
  have hnm : n + m = ((n - m) + m) + m := by ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · conv_lhs => rw [hn, zpow_add₀ Real.goldenRatio_ne_zero]
  · conv_lhs => rw [hn, zpow_add₀ Real.goldenConj_ne_zero]
  · conv_lhs => rw [hnm, zpow_add₀ Real.goldenRatio_ne_zero, zpow_add₀ Real.goldenRatio_ne_zero]
    ring
  · conv_lhs => rw [hnm, zpow_add₀ Real.goldenConj_ne_zero, zpow_add₀ Real.goldenConj_ne_zero]
    ring

/-- **Vajda–Koshy squared Fibonacci product identity** over `ℝ`: for all `n, m : ℤ`,
`(Int.fib n : ℝ) ^ 2 + (-1 : ℝ) ^ (n + m - 1) * (Int.fib m : ℝ) ^ 2 =`
`(Int.fib (n - m) : ℝ) * Int.fib (n + m)`. -/
theorem intFib_sq_add_neg_one_zpow_mul_intFib_sq (n m : ℤ) :
    (Int.fib n : ℝ) ^ 2 + (-1 : ℝ) ^ (n + m - 1) * (Int.fib m : ℝ) ^ 2 =
      (Int.fib (n - m) : ℝ) * Int.fib (n + m) := by
  obtain ⟨hφn, hψn, hφnm, hψnm⟩ := zpow_shift_pair n m
  have h5sq : (√5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hsign : (-1 : ℝ) ^ (n + m - 1) = -(φ ^ (n - m) * ψ ^ (n - m)) := by
    rw [neg_one_zpow_sub_one, neg_one_zpow_add_eq_sub, goldenRatio_zpow_mul_goldenConj_zpow]
  apply mul_right_cancel₀ (show (5 : ℝ) ≠ 0 by norm_num)
  calc
    ((Int.fib n : ℝ) ^ 2 + (-1 : ℝ) ^ (n + m - 1) * (Int.fib m : ℝ) ^ 2) * 5
      = ((Int.fib n : ℝ) * √5) ^ 2 +
          (-1 : ℝ) ^ (n + m - 1) * ((Int.fib m : ℝ) * √5) ^ 2 := by
        rw [mul_pow, mul_pow, h5sq]
        ring
    _ = (φ ^ n - ψ ^ n) ^ 2 +
          (-(φ ^ (n - m) * ψ ^ (n - m))) * (φ ^ m - ψ ^ m) ^ 2 := by
        rw [← sub_zpow_golden_eq_intFib_mul_sqrt_five,
          ← sub_zpow_golden_eq_intFib_mul_sqrt_five, hsign]
    _ = (φ ^ (n - m) - ψ ^ (n - m)) * (φ ^ (n + m) - ψ ^ (n + m)) := by
        rw [hφn, hψn, hφnm, hψnm]
        ring
    _ = ((Int.fib (n - m) : ℝ) * √5) * ((Int.fib (n + m) : ℝ) * √5) := by
        rw [sub_zpow_golden_eq_intFib_mul_sqrt_five, sub_zpow_golden_eq_intFib_mul_sqrt_five]
    _ = (Int.fib (n - m) : ℝ) * Int.fib (n + m) * √5 ^ 2 := by ring
    _ = (Int.fib (n - m) : ℝ) * Int.fib (n + m) * 5 := by rw [h5sq]

/-- **Koshy symmetric Fibonacci shift sum** over `ℝ`: for all `n, m : ℤ`,
`(Int.fib (n + m) : ℝ) + (-1 : ℝ) ^ m * Int.fib (n - m) = Int.lucas m * Int.fib n`. -/
theorem intFib_add_add_neg_one_zpow_mul_intFib_sub (n m : ℤ) :
    (Int.fib (n + m) : ℝ) + (-1 : ℝ) ^ m * Int.fib (n - m) = Int.lucas m * Int.fib n := by
  obtain ⟨hφn, hψn, hφnm, hψnm⟩ := zpow_shift_pair n m
  have h5 : (√5 : ℝ) ≠ 0 := by positivity
  apply mul_right_cancel₀ h5
  calc
    ((Int.fib (n + m) : ℝ) + (-1 : ℝ) ^ m * Int.fib (n - m)) * √5
      = (Int.fib (n + m) : ℝ) * √5 +
          (-1 : ℝ) ^ m * ((Int.fib (n - m) : ℝ) * √5) := by ring
    _ = (φ ^ (n + m) - ψ ^ (n + m)) +
          (φ ^ m * ψ ^ m) * (φ ^ (n - m) - ψ ^ (n - m)) := by
        rw [← sub_zpow_golden_eq_intFib_mul_sqrt_five,
          ← sub_zpow_golden_eq_intFib_mul_sqrt_five, ← goldenRatio_zpow_mul_goldenConj_zpow]
    _ = (φ ^ m + ψ ^ m) * (φ ^ n - ψ ^ n) := by
        rw [hφn, hψn, hφnm, hψnm]
        ring
    _ = (Int.lucas m : ℝ) * Int.fib n * √5 := by
        rw [← coe_intLucas_eq, sub_zpow_golden_eq_intFib_mul_sqrt_five, mul_assoc]

/-- **Koshy antisymmetric Fibonacci shift sum** over `ℝ`: for all `n, m : ℤ`,
`(Int.fib (n + m) : ℝ) + (-1 : ℝ) ^ (m - 1) * Int.fib (n - m) = Int.fib m * Int.lucas n`. -/
theorem intFib_add_add_neg_one_zpow_sub_one_mul_intFib_sub (n m : ℤ) :
    (Int.fib (n + m) : ℝ) + (-1 : ℝ) ^ (m - 1) * Int.fib (n - m) =
      Int.fib m * Int.lucas n := by
  obtain ⟨hφn, hψn, hφnm, hψnm⟩ := zpow_shift_pair n m
  have h5 : (√5 : ℝ) ≠ 0 := by positivity
  apply mul_right_cancel₀ h5
  calc
    ((Int.fib (n + m) : ℝ) + (-1 : ℝ) ^ (m - 1) * Int.fib (n - m)) * √5
      = (Int.fib (n + m) : ℝ) * √5 +
          (-1 : ℝ) ^ (m - 1) * ((Int.fib (n - m) : ℝ) * √5) := by ring
    _ = (φ ^ (n + m) - ψ ^ (n + m)) -
          (φ ^ m * ψ ^ m) * (φ ^ (n - m) - ψ ^ (n - m)) := by
        rw [← sub_zpow_golden_eq_intFib_mul_sqrt_five,
          ← sub_zpow_golden_eq_intFib_mul_sqrt_five, neg_one_zpow_sub_one,
          ← goldenRatio_zpow_mul_goldenConj_zpow]
        ring
    _ = (φ ^ m - ψ ^ m) * (φ ^ n + ψ ^ n) := by
        rw [hφn, hψn, hφnm, hψnm]
        ring
    _ = (Int.fib m : ℝ) * Int.lucas n * √5 := by
        rw [sub_zpow_golden_eq_intFib_mul_sqrt_five, ← coe_intLucas_eq]
        ring

/-- **Koshy symmetric Lucas shift sum** over `ℝ`: for all `n, m : ℤ`,
`(Int.lucas (n + m) : ℝ) + (-1 : ℝ) ^ m * Int.lucas (n - m) = Int.lucas m * Int.lucas n`. -/
theorem intLucas_add_add_neg_one_zpow_mul_intLucas_sub (n m : ℤ) :
    (Int.lucas (n + m) : ℝ) + (-1 : ℝ) ^ m * Int.lucas (n - m) =
      Int.lucas m * Int.lucas n := by
  obtain ⟨hφn, hψn, hφnm, hψnm⟩ := zpow_shift_pair n m
  rw [coe_intLucas_eq, coe_intLucas_eq, coe_intLucas_eq, coe_intLucas_eq,
    ← goldenRatio_zpow_mul_goldenConj_zpow, hφn, hψn, hφnm, hψnm]
  ring

/-- **Koshy antisymmetric Lucas shift sum** over `ℝ`: for all `n, m : ℤ`,
`(Int.lucas (n + m) : ℝ) + (-1 : ℝ) ^ (m - 1) * Int.lucas (n - m) =`
`5 * Int.fib m * Int.fib n`. -/
theorem intLucas_add_add_neg_one_zpow_sub_one_mul_intLucas_sub (n m : ℤ) :
    (Int.lucas (n + m) : ℝ) + (-1 : ℝ) ^ (m - 1) * Int.lucas (n - m) =
      5 * Int.fib m * Int.fib n := by
  obtain ⟨hφn, hψn, hφnm, hψnm⟩ := zpow_shift_pair n m
  have h5sq : (√5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  calc
    (Int.lucas (n + m) : ℝ) + (-1 : ℝ) ^ (m - 1) * Int.lucas (n - m)
      = (φ ^ (n + m) + ψ ^ (n + m)) - (φ ^ m * ψ ^ m) * (φ ^ (n - m) + ψ ^ (n - m)) := by
        rw [coe_intLucas_eq, coe_intLucas_eq, neg_one_zpow_sub_one,
          ← goldenRatio_zpow_mul_goldenConj_zpow]
        ring
    _ = (φ ^ m - ψ ^ m) * (φ ^ n - ψ ^ n) := by
        rw [hφn, hψn, hφnm, hψnm]
        ring
    _ = ((Int.fib m : ℝ) * √5) * ((Int.fib n : ℝ) * √5) := by
        rw [sub_zpow_golden_eq_intFib_mul_sqrt_five, sub_zpow_golden_eq_intFib_mul_sqrt_five]
    _ = √5 ^ 2 * Int.fib m * Int.fib n := by ring
    _ = 5 * Int.fib m * Int.fib n := by rw [h5sq]

end Real

namespace Int

/-! ### Two-sided Koshy–Vajda identities, Cassini's law, and parity over `ℤ` -/

private lemma neg_one_pow_natAbs_sub_one_natCast (m : ℕ) :
    (-1 : ℤ) ^ ((m : ℤ) - 1).natAbs = (-1 : ℤ) ^ (m + 1) := by
  cases m with
  | zero => decide
  | succ k =>
    have h : ((k + 1 : ℕ) : ℤ) - 1 = k := by omega
    rw [h, Int.natAbs_natCast, show k + 1 + 1 = k + 2 from rfl, pow_add]
    ring

private lemma neg_one_pow_natAbs_sub_one (n : ℤ) :
    (-1 : ℤ) ^ (n - 1).natAbs = -((-1 : ℤ) ^ n.natAbs) := by
  apply Int.cast_injective (α := ℝ)
  push_cast
  rw [← neg_one_zpow_eq_pow_natAbs (R := ℝ), ← neg_one_zpow_eq_pow_natAbs (R := ℝ),
    Real.neg_one_zpow_sub_one]

/-- **Vajda–Koshy squared Fibonacci product identity** in `ℤ`: for all `n, m : ℤ`,
`Int.fib n ^ 2 + (-1) ^ (n + m - 1).natAbs * Int.fib m ^ 2 = Int.fib (n - m) * Int.fib (n + m)`. -/
theorem fib_sq_add_neg_one_pow_natAbs_mul_fib_sq (n m : ℤ) :
    Int.fib n ^ 2 + (-1 : ℤ) ^ (n + m - 1).natAbs * Int.fib m ^ 2 =
      Int.fib (n - m) * Int.fib (n + m) := by
  apply Int.cast_injective (α := ℝ); push_cast
  rw [← neg_one_zpow_eq_pow_natAbs (R := ℝ)]
  exact Real.intFib_sq_add_neg_one_zpow_mul_intFib_sq n m

/-- **Vajda–Koshy squared Fibonacci product identity** over any division ring `R`:
`(Int.fib n : R) ^ 2 + (-1 : R) ^ (n + m - 1) * (Int.fib m : R) ^ 2 =`
`(Int.fib (n - m) : R) * Int.fib (n + m)`. -/
theorem coe_fib_sq_add_neg_one_zpow_mul_fib_sq {R : Type*} [DivisionRing R] (n m : ℤ) :
    (Int.fib n : R) ^ 2 + (-1 : R) ^ (n + m - 1) * (Int.fib m : R) ^ 2 =
      (Int.fib (n - m) : R) * Int.fib (n + m) := by
  have h := congrArg (Int.cast (R := R)) (fib_sq_add_neg_one_pow_natAbs_mul_fib_sq n m)
  push_cast at h; rwa [← neg_one_zpow_eq_pow_natAbs (R := R)] at h

/-- **Koshy symmetric Fibonacci shift sum** in `ℤ` for all `n, m : ℤ`:
`Int.fib (n + m) + (-1) ^ m.natAbs * Int.fib (n - m) = Int.lucas m * Int.fib n`. -/
theorem fib_add_add_neg_one_pow_natAbs_mul_fib_sub (n m : ℤ) :
    Int.fib (n + m) + (-1 : ℤ) ^ m.natAbs * Int.fib (n - m) = Int.lucas m * Int.fib n := by
  apply Int.cast_injective (α := ℝ); push_cast
  rw [← neg_one_zpow_eq_pow_natAbs (R := ℝ)]
  exact Real.intFib_add_add_neg_one_zpow_mul_intFib_sub n m

/-- **Koshy symmetric Fibonacci shift sum** in `ℤ` for `n : ℤ` and `m : ℕ`:
`Int.fib (n + m) + (-1) ^ m * Int.fib (n - m) = Int.lucas m * Int.fib n`. -/
theorem fib_add_add_neg_one_pow_mul_fib_sub (n : ℤ) (m : ℕ) :
    Int.fib (n + m) + (-1 : ℤ) ^ m * Int.fib (n - m) = Int.lucas m * Int.fib n := by
  simpa using fib_add_add_neg_one_pow_natAbs_mul_fib_sub n m

/-- **Koshy symmetric Fibonacci shift sum** over any division ring `R`:
`(Int.fib (n + m) : R) + (-1 : R) ^ m * Int.fib (n - m) = Int.lucas m * Int.fib n`. -/
theorem coe_fib_add_add_neg_one_zpow_mul_fib_sub {R : Type*} [DivisionRing R] (n m : ℤ) :
    (Int.fib (n + m) : R) + (-1 : R) ^ m * Int.fib (n - m) = Int.lucas m * Int.fib n := by
  have h := congrArg (Int.cast (R := R)) (fib_add_add_neg_one_pow_natAbs_mul_fib_sub n m)
  push_cast at h; rwa [← neg_one_zpow_eq_pow_natAbs (R := R)] at h

/-- **Vajda addition identity** for Fibonacci numbers with `Int.negOnePow`:
`Int.fib (r + s) + (s.negOnePow : ℤ) * Int.fib (r - s) = Int.lucas s * Int.fib r` for all
`r, s : ℤ`. -/
theorem fib_add_add_negOnePow_mul_fib_sub (r s : ℤ) :
    Int.fib (r + s) + (s.negOnePow : ℤ) * Int.fib (r - s) = Int.lucas s * Int.fib r := by
  have hcoe : (s.negOnePow : ℤ) = (-1 : ℤ) ^ s.natAbs := Int.coe_negOnePow ℤ s
  simpa [hcoe] using fib_add_add_neg_one_pow_natAbs_mul_fib_sub r s

/-- **Koshy antisymmetric Fibonacci shift sum** in `ℤ` for all `n, m : ℤ`:
`Int.fib (n + m) + (-1) ^ (m - 1).natAbs * Int.fib (n - m) = Int.fib m * Int.lucas n`. -/
theorem fib_add_add_neg_one_pow_natAbs_sub_one_mul_fib_sub (n m : ℤ) :
    Int.fib (n + m) + (-1 : ℤ) ^ (m - 1).natAbs * Int.fib (n - m) = Int.fib m * Int.lucas n := by
  apply Int.cast_injective (α := ℝ); push_cast
  rw [← neg_one_zpow_eq_pow_natAbs (R := ℝ)]
  exact Real.intFib_add_add_neg_one_zpow_sub_one_mul_intFib_sub n m

/-- **Koshy antisymmetric Fibonacci shift sum** in `ℤ` for `n : ℤ` and `m : ℕ`:
`Int.fib (n + m) + (-1) ^ (m + 1) * Int.fib (n - m) = Int.fib m * Int.lucas n`. -/
theorem fib_add_add_neg_one_pow_succ_mul_fib_sub (n : ℤ) (m : ℕ) :
    Int.fib (n + m) + (-1 : ℤ) ^ (m + 1) * Int.fib (n - m) = Int.fib m * Int.lucas n := by
  have h := fib_add_add_neg_one_pow_natAbs_sub_one_mul_fib_sub n m
  rwa [neg_one_pow_natAbs_sub_one_natCast] at h

/-- **Koshy antisymmetric Fibonacci shift sum** in `ℤ` with exponent `m - 1` (`1 ≤ m`):
`Int.fib (n + m) + (-1) ^ (m - 1) * Int.fib (n - m) = Int.fib m * Int.lucas n`. -/
theorem fib_add_add_neg_one_pow_pred_mul_fib_sub (n : ℤ) {m : ℕ} (hm : 1 ≤ m) :
    Int.fib (n + m) + (-1 : ℤ) ^ (m - 1) * Int.fib (n - m) = Int.fib m * Int.lucas n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  simpa [show k + 1 + 1 = k + 2 from rfl, pow_add] using
    fib_add_add_neg_one_pow_succ_mul_fib_sub n (k + 1)

/-- **Koshy antisymmetric Fibonacci shift sum** over any division ring `R`:
`(Int.fib (n + m) : R) + (-1 : R) ^ (m - 1) * Int.fib (n - m) = Int.fib m * Int.lucas n`. -/
theorem coe_fib_add_add_neg_one_zpow_sub_one_mul_fib_sub {R : Type*} [DivisionRing R]
    (n m : ℤ) :
    (Int.fib (n + m) : R) + (-1 : R) ^ (m - 1) * Int.fib (n - m) = Int.fib m * Int.lucas n := by
  have h := congrArg (Int.cast (R := R)) (fib_add_add_neg_one_pow_natAbs_sub_one_mul_fib_sub n m)
  push_cast at h; rwa [← neg_one_zpow_eq_pow_natAbs (R := R)] at h

/-- **Vajda subtraction identity** for Fibonacci numbers with `Int.negOnePow`:
`Int.fib (r + s) - (s.negOnePow : ℤ) * Int.fib (r - s) = Int.fib s * Int.lucas r` for all
`r, s : ℤ`. -/
theorem fib_add_sub_negOnePow_mul_fib_sub (r s : ℤ) :
    Int.fib (r + s) - (s.negOnePow : ℤ) * Int.fib (r - s) = Int.fib s * Int.lucas r := by
  have h := fib_add_add_neg_one_pow_natAbs_sub_one_mul_fib_sub r s
  have hcoe : (s.negOnePow : ℤ) = (-1 : ℤ) ^ s.natAbs := Int.coe_negOnePow ℤ s
  rw [neg_one_pow_natAbs_sub_one, ← hcoe] at h
  linarith

/-- **Koshy–Vajda bilinear Fibonacci addition law** in `ℤ`: for all `n, m : ℤ`,
`Int.lucas n * Int.fib m + Int.fib n * Int.lucas m = 2 * Int.fib (n + m)`. -/
theorem lucas_mul_fib_add_fib_mul_lucas (n m : ℤ) :
    Int.lucas n * Int.fib m + Int.fib n * Int.lucas m = 2 * Int.fib (n + m) := by
  rw [Int.two_mul_fib_add n m]; ring

/-- **Koshy symmetric Lucas shift sum** in `ℤ` for all `n, m : ℤ`:
`Int.lucas (n + m) + (-1) ^ m.natAbs * Int.lucas (n - m) = Int.lucas m * Int.lucas n`. -/
theorem lucas_add_add_neg_one_pow_natAbs_mul_lucas_sub (n m : ℤ) :
    Int.lucas (n + m) + (-1 : ℤ) ^ m.natAbs * Int.lucas (n - m) = Int.lucas m * Int.lucas n := by
  apply Int.cast_injective (α := ℝ); push_cast
  rw [← neg_one_zpow_eq_pow_natAbs (R := ℝ)]
  exact Real.intLucas_add_add_neg_one_zpow_mul_intLucas_sub n m

/-- **Koshy symmetric Lucas shift sum** in `ℤ` for `n : ℤ` and `m : ℕ`:
`Int.lucas (n + m) + (-1) ^ m * Int.lucas (n - m) = Int.lucas m * Int.lucas n`. -/
theorem lucas_add_add_neg_one_pow_mul_lucas_sub (n : ℤ) (m : ℕ) :
    Int.lucas (n + m) + (-1 : ℤ) ^ m * Int.lucas (n - m) = Int.lucas m * Int.lucas n := by
  simpa using lucas_add_add_neg_one_pow_natAbs_mul_lucas_sub n m

/-- **Koshy symmetric Lucas shift sum** over any division ring `R`:
`(Int.lucas (n + m) : R) + (-1 : R) ^ m * Int.lucas (n - m) = Int.lucas m * Int.lucas n`. -/
theorem coe_lucas_add_add_neg_one_zpow_mul_lucas_sub {R : Type*} [DivisionRing R] (n m : ℤ) :
    (Int.lucas (n + m) : R) + (-1 : R) ^ m * Int.lucas (n - m) = Int.lucas m * Int.lucas n := by
  have h := congrArg (Int.cast (R := R)) (lucas_add_add_neg_one_pow_natAbs_mul_lucas_sub n m)
  push_cast at h; rwa [← neg_one_zpow_eq_pow_natAbs (R := R)] at h

/-- **Vajda addition identity** for Lucas numbers with `Int.negOnePow`:
`Int.lucas (r + s) + (s.negOnePow : ℤ) * Int.lucas (r - s) = Int.lucas s * Int.lucas r` for all
`r, s : ℤ`. -/
theorem lucas_add_add_negOnePow_mul_lucas_sub (r s : ℤ) :
    Int.lucas (r + s) + (s.negOnePow : ℤ) * Int.lucas (r - s) = Int.lucas s * Int.lucas r := by
  have hcoe : (s.negOnePow : ℤ) = (-1 : ℤ) ^ s.natAbs := Int.coe_negOnePow ℤ s
  simpa [hcoe] using lucas_add_add_neg_one_pow_natAbs_mul_lucas_sub r s

/-- **Koshy antisymmetric Lucas shift sum** in `ℤ` for all `n, m : ℤ`:
`Int.lucas (n + m) + (-1) ^ (m - 1).natAbs * Int.lucas (n - m) = 5 * Int.fib m * Int.fib n`. -/
theorem lucas_add_add_neg_one_pow_natAbs_sub_one_mul_lucas_sub (n m : ℤ) :
    Int.lucas (n + m) + (-1 : ℤ) ^ (m - 1).natAbs * Int.lucas (n - m) =
      5 * Int.fib m * Int.fib n := by
  apply Int.cast_injective (α := ℝ); push_cast
  rw [← neg_one_zpow_eq_pow_natAbs (R := ℝ)]
  exact Real.intLucas_add_add_neg_one_zpow_sub_one_mul_intLucas_sub n m

/-- **Koshy antisymmetric Lucas shift sum** in `ℤ` for `n : ℤ` and `m : ℕ`:
`Int.lucas (n + m) + (-1) ^ (m + 1) * Int.lucas (n - m) = 5 * Int.fib m * Int.fib n`. -/
theorem lucas_add_add_neg_one_pow_succ_mul_lucas_sub (n : ℤ) (m : ℕ) :
    Int.lucas (n + m) + (-1 : ℤ) ^ (m + 1) * Int.lucas (n - m) = 5 * Int.fib m * Int.fib n := by
  have h := lucas_add_add_neg_one_pow_natAbs_sub_one_mul_lucas_sub n m
  rwa [neg_one_pow_natAbs_sub_one_natCast] at h

/-- **Koshy antisymmetric Lucas shift sum** in `ℤ` with exponent `m - 1` (`1 ≤ m`):
`Int.lucas (n + m) + (-1) ^ (m - 1) * Int.lucas (n - m) = 5 * Int.fib m * Int.fib n`. -/
theorem lucas_add_add_neg_one_pow_pred_mul_lucas_sub (n : ℤ) {m : ℕ} (hm : 1 ≤ m) :
    Int.lucas (n + m) + (-1 : ℤ) ^ (m - 1) * Int.lucas (n - m) = 5 * Int.fib m * Int.fib n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  simpa [show k + 1 + 1 = k + 2 from rfl, pow_add] using
    lucas_add_add_neg_one_pow_succ_mul_lucas_sub n (k + 1)

/-- **Koshy antisymmetric Lucas shift sum** over any division ring `R`:
`(Int.lucas (n + m) : R) + (-1 : R) ^ (m - 1) * Int.lucas (n - m) = 5 * Int.fib m * Int.fib n`. -/
theorem coe_lucas_add_add_neg_one_zpow_sub_one_mul_lucas_sub {R : Type*} [DivisionRing R]
    (n m : ℤ) :
    (Int.lucas (n + m) : R) + (-1 : R) ^ (m - 1) * Int.lucas (n - m) =
      5 * Int.fib m * Int.fib n := by
  have h :=
    congrArg (Int.cast (R := R)) (lucas_add_add_neg_one_pow_natAbs_sub_one_mul_lucas_sub n m)
  push_cast at h; rwa [← neg_one_zpow_eq_pow_natAbs (R := R)] at h

/-- **Vajda subtraction identity** for Lucas numbers with `Int.negOnePow`:
`Int.lucas (r + s) - (s.negOnePow : ℤ) * Int.lucas (r - s) = 5 * Int.fib s * Int.fib r` for all
`r, s : ℤ`. -/
theorem lucas_add_sub_negOnePow_mul_lucas_sub (r s : ℤ) :
    Int.lucas (r + s) - (s.negOnePow : ℤ) * Int.lucas (r - s) = 5 * Int.fib s * Int.fib r := by
  have h := lucas_add_add_neg_one_pow_natAbs_sub_one_mul_lucas_sub r s
  have hcoe : (s.negOnePow : ℤ) = (-1 : ℤ) ^ s.natAbs := Int.coe_negOnePow ℤ s
  rw [neg_one_pow_natAbs_sub_one, ← hcoe] at h
  linarith

/-- **Vajda quadratic product-to-sum linearization** for Fibonacci pairs:
`5 * Int.fib (k + r) * Int.fib (k + s) =`
`Int.lucas (2 * k + r + s) - ((k + s).negOnePow : ℤ) * Int.lucas (r - s)` for all `k, r, s : ℤ`. -/
theorem five_mul_fib_add_mul_fib_add (k r s : ℤ) :
    5 * Int.fib (k + r) * Int.fib (k + s) =
      Int.lucas (2 * k + r + s) - ((k + s).negOnePow : ℤ) * Int.lucas (r - s) := by
  rw [mul_right_comm, ← lucas_add_sub_negOnePow_mul_lucas_sub (k + r) (k + s),
    show (k + r) + (k + s) = 2 * k + r + s by ring, show (k + r) - (k + s) = r - s by ring]

/-- **Vajda quadratic product-to-sum linearization** for mixed Lucas–Fibonacci pairs:
`Int.lucas (k + r) * Int.fib (k + s) =`
`Int.fib (2 * k + r + s) - ((k + s).negOnePow : ℤ) * Int.fib (r - s)` for all `k, r, s : ℤ`. -/
theorem lucas_add_mul_fib_add (k r s : ℤ) :
    Int.lucas (k + r) * Int.fib (k + s) =
      Int.fib (2 * k + r + s) - ((k + s).negOnePow : ℤ) * Int.fib (r - s) := by
  rw [mul_comm (Int.lucas (k + r)), ← fib_add_sub_negOnePow_mul_fib_sub (k + r) (k + s),
    show (k + r) + (k + s) = 2 * k + r + s by ring, show (k + r) - (k + s) = r - s by ring]

/-- **Vajda quadratic product-to-sum linearization** for Lucas pairs:
`Int.lucas (k + r) * Int.lucas (k + s) =`
`Int.lucas (2 * k + r + s) + ((k + s).negOnePow : ℤ) * Int.lucas (r - s)` for all
`k, r, s : ℤ`. -/
theorem lucas_add_mul_lucas_add (k r s : ℤ) :
    Int.lucas (k + r) * Int.lucas (k + s) =
      Int.lucas (2 * k + r + s) + ((k + s).negOnePow : ℤ) * Int.lucas (r - s) := by
  rw [mul_comm (Int.lucas (k + r)), ← lucas_add_add_negOnePow_mul_lucas_sub (k + r) (k + s),
    show (k + r) + (k + s) = 2 * k + r + s by ring, show (k + r) - (k + s) = r - s by ring]

/-- **Bilinear Lucas addition law** in `ℤ`: for all `n, m : ℤ`,
`Int.lucas n * Int.lucas m + 5 * Int.fib n * Int.fib m = 2 * Int.lucas (n + m)`. -/
theorem lucas_mul_lucas_add_five_mul_fib_mul_fib (n m : ℤ) :
    Int.lucas n * Int.lucas m + 5 * Int.fib n * Int.fib m = 2 * Int.lucas (n + m) := by
  rw [Int.two_mul_lucas_add n m]; ring

/-- **Cassini's identity for Lucas numbers** in `ℤ`:
`Int.lucas (n + 1) * Int.lucas (n - 1) - Int.lucas n ^ 2 = 5 * (-1) ^ (n + 1).natAbs`. -/
theorem lucas_add_one_mul_lucas_sub_one_sub_lucas_sq (n : ℤ) :
    Int.lucas (n + 1) * Int.lucas (n - 1) - Int.lucas n ^ 2 = 5 * (-1 : ℤ) ^ (n + 1).natAbs := by
  have h7 := lucas_add_add_neg_one_pow_natAbs_mul_lucas_sub (n + 1) (n - 1)
  have h2n := Int.lucas_two_mul n
  have hadd : (n + 1) + (n - 1) = 2 * n := by ring
  have hsub : (n + 1) - (n - 1) = 2 := by ring
  have hpar1 := neg_one_pow_natAbs_sub_one n
  have hpar2 := neg_one_pow_natAbs_sub_one (n + 1)
  rw [add_sub_cancel_right] at hpar2
  rw [hadd, hsub, Int.lucas_two, h2n, hpar1] at h7
  linarith

/-- Period-`3` parity characterization: `Even (Int.lucas n)` holds if and only if
`(3 : ℤ) ∣ n`. -/
theorem even_lucas_iff_three_dvd (n : ℤ) : Even (Int.lucas n) ↔ (3 : ℤ) ∣ n := by
  have hlin : 2 * Nat.fib (n.natAbs + 1) = Nat.fib n.natAbs + Nat.lucas n.natAbs :=
    Nat.two_mul_fib_succ n.natAbs
  have hgcd := Nat.gcd_fib_lucas n.natAbs
  have hdvd3 : (3 : ℤ) ∣ n ↔ 3 ∣ n.natAbs := Int.natCast_dvd
  have hdvd2 : Even (Int.lucas n) ↔ 2 ∣ Nat.lucas n.natAbs := by
    rw [even_iff_two_dvd, ← Int.natAbs_lucas]
    exact Int.natCast_dvd
  rw [hdvd2, hdvd3]
  constructor
  · intro h2l
    obtain ⟨t, ht⟩ := h2l
    have h2f : 2 ∣ Nat.fib n.natAbs := ⟨Nat.fib (n.natAbs + 1) - t, by omega⟩
    have h2g : 2 ∣ Nat.gcd (Nat.fib n.natAbs) (Nat.lucas n.natAbs) := Nat.dvd_gcd h2f ⟨t, ht⟩
    by_contra h3
    rw [ite_eq_right h3] at hgcd
    rw [hgcd] at h2g
    omega
  · intro h3
    rw [ite_eq_left h3] at hgcd
    exact hgcd ▸ Nat.gcd_dvd_right _ _

end Int

namespace Nat

/-! ### Two-parameter Koshy–Vajda specializations on `ℕ` -/

/-- **Vajda–Koshy squared Fibonacci product identity** for `n, m : ℕ` with `m ≤ n`:
`(Nat.fib n : ℤ) ^ 2 + (-1) ^ (n + m + 1) * (Nat.fib m : ℤ) ^ 2 =`
`(Nat.fib (n - m) : ℤ) * Nat.fib (n + m)`. -/
theorem fib_sq_add_neg_one_pow_mul_fib_sq {n m : ℕ} (hmn : m ≤ n) :
    (Nat.fib n : ℤ) ^ 2 + (-1 : ℤ) ^ (n + m + 1) * (Nat.fib m : ℤ) ^ 2 =
      (Nat.fib (n - m) : ℤ) * Nat.fib (n + m) := by
  have h := PaperLib.Int.fib_sq_add_neg_one_pow_natAbs_mul_fib_sq n m
  have hsub : ((n : ℤ) - m) = ((n - m : ℕ) : ℤ) := (Int.ofNat_sub hmn).symm
  have hadd : ((n : ℤ) + m) = ((n + m : ℕ) : ℤ) := rfl
  have hpar : (-1 : ℤ) ^ (((n + m : ℕ) : ℤ) - 1).natAbs = (-1 : ℤ) ^ (n + m + 1) :=
    PaperLib.Int.neg_one_pow_natAbs_sub_one_natCast (n + m)
  rwa [hadd, hpar, hsub, Int.fib_natCast, Int.fib_natCast, Int.fib_natCast,
    Int.fib_natCast] at h

/-- **Vajda–Koshy squared Fibonacci product identity** with exponent `n + m - 1` when
`m ≤ n` and `1 ≤ n + m`. -/
theorem fib_sq_add_neg_one_pow_sub_one_mul_fib_sq {n m : ℕ} (hmn : m ≤ n) (hpos : 1 ≤ n + m) :
    (Nat.fib n : ℤ) ^ 2 + (-1 : ℤ) ^ (n + m - 1) * (Nat.fib m : ℤ) ^ 2 =
      (Nat.fib (n - m) : ℤ) * Nat.fib (n + m) := by
  have h := fib_sq_add_neg_one_pow_mul_fib_sq hmn
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hpos
  have hexp : (-1 : ℤ) ^ (n + m + 1) = (-1 : ℤ) ^ (n + m - 1) := by
    rw [hk, show k + 1 + 1 = k + 2 from rfl, Nat.add_sub_cancel, pow_add]
    ring
  rwa [← hexp]

/-- **Koshy symmetric Fibonacci shift sum** for `n, m : ℕ` with `m ≤ n`:
`(Nat.fib (n + m) : ℤ) + (-1) ^ m * Nat.fib (n - m) = Nat.lucas m * Nat.fib n`. -/
theorem fib_add_add_neg_one_pow_mul_fib_sub {n m : ℕ} (hmn : m ≤ n) :
    (Nat.fib (n + m) : ℤ) + (-1 : ℤ) ^ m * Nat.fib (n - m) = Nat.lucas m * Nat.fib n := by
  have h := PaperLib.Int.fib_add_add_neg_one_pow_mul_fib_sub n m
  have hsub : ((n : ℤ) - m) = ((n - m : ℕ) : ℤ) := (Int.ofNat_sub hmn).symm
  rwa [hsub, show ((n : ℤ) + m) = ((n + m : ℕ) : ℤ) from rfl, Int.fib_natCast,
    Int.fib_natCast, Int.fib_natCast, Int.lucas_natCast] at h

/-- **Koshy antisymmetric Fibonacci shift sum** for `n, m : ℕ` with `m ≤ n`:
`(Nat.fib (n + m) : ℤ) + (-1) ^ (m + 1) * Nat.fib (n - m) = Nat.fib m * Nat.lucas n`. -/
theorem fib_add_add_neg_one_pow_succ_mul_fib_sub {n m : ℕ} (hmn : m ≤ n) :
    (Nat.fib (n + m) : ℤ) + (-1 : ℤ) ^ (m + 1) * Nat.fib (n - m) = Nat.fib m * Nat.lucas n := by
  have h := PaperLib.Int.fib_add_add_neg_one_pow_succ_mul_fib_sub n m
  have hsub : ((n : ℤ) - m) = ((n - m : ℕ) : ℤ) := (Int.ofNat_sub hmn).symm
  rwa [hsub, show ((n : ℤ) + m) = ((n + m : ℕ) : ℤ) from rfl, Int.fib_natCast,
    Int.fib_natCast, Int.fib_natCast, Int.lucas_natCast] at h

/-- **Koshy–Vajda bilinear Fibonacci addition law** in `ℕ`: for all `n, m : ℕ`,
`Nat.lucas n * Nat.fib m + Nat.fib n * Nat.lucas m = 2 * Nat.fib (n + m)`. -/
theorem lucas_mul_fib_add_fib_mul_lucas (n m : ℕ) :
    Nat.lucas n * Nat.fib m + Nat.fib n * Nat.lucas m = 2 * Nat.fib (n + m) := by
  have h := PaperLib.Int.lucas_mul_fib_add_fib_mul_lucas n m
  rw [show ((n : ℤ) + m) = ((n + m : ℕ) : ℤ) from rfl, Int.lucas_natCast, Int.lucas_natCast,
    Int.fib_natCast, Int.fib_natCast, Int.fib_natCast] at h
  exact_mod_cast h

/-- **Koshy symmetric Lucas shift sum** for `n, m : ℕ` with `m ≤ n`:
`(Nat.lucas (n + m) : ℤ) + (-1) ^ m * Nat.lucas (n - m) = Nat.lucas m * Nat.lucas n`. -/
theorem lucas_add_add_neg_one_pow_mul_lucas_sub {n m : ℕ} (hmn : m ≤ n) :
    (Nat.lucas (n + m) : ℤ) + (-1 : ℤ) ^ m * Nat.lucas (n - m) = Nat.lucas m * Nat.lucas n := by
  have h := PaperLib.Int.lucas_add_add_neg_one_pow_mul_lucas_sub n m
  have hsub : ((n : ℤ) - m) = ((n - m : ℕ) : ℤ) := (Int.ofNat_sub hmn).symm
  rwa [hsub, show ((n : ℤ) + m) = ((n + m : ℕ) : ℤ) from rfl, Int.lucas_natCast,
    Int.lucas_natCast, Int.lucas_natCast, Int.lucas_natCast] at h

/-- **Koshy antisymmetric Lucas shift sum** for `n, m : ℕ` with `m ≤ n`:
`(Nat.lucas (n + m) : ℤ) + (-1) ^ (m + 1) * Nat.lucas (n - m) =`
`5 * Nat.fib m * Nat.fib n`. -/
theorem lucas_add_add_neg_one_pow_succ_mul_lucas_sub {n m : ℕ} (hmn : m ≤ n) :
    (Nat.lucas (n + m) : ℤ) + (-1 : ℤ) ^ (m + 1) * Nat.lucas (n - m) =
      5 * Nat.fib m * Nat.fib n := by
  have h := PaperLib.Int.lucas_add_add_neg_one_pow_succ_mul_lucas_sub n m
  have hsub : ((n : ℤ) - m) = ((n - m : ℕ) : ℤ) := (Int.ofNat_sub hmn).symm
  rwa [hsub, show ((n : ℤ) + m) = ((n + m : ℕ) : ℤ) from rfl, Int.lucas_natCast,
    Int.lucas_natCast, Int.fib_natCast, Int.fib_natCast] at h

/-- **Bilinear Lucas addition law** in `ℕ`: for all `n, m : ℕ`,
`Nat.lucas n * Nat.lucas m + 5 * Nat.fib n * Nat.fib m = 2 * Nat.lucas (n + m)`. -/
theorem lucas_mul_lucas_add_five_mul_fib_mul_fib (n m : ℕ) :
    Nat.lucas n * Nat.lucas m + 5 * Nat.fib n * Nat.fib m = 2 * Nat.lucas (n + m) := by
  have h := PaperLib.Int.lucas_mul_lucas_add_five_mul_fib_mul_fib n m
  rw [show ((n : ℤ) + m) = ((n + m : ℕ) : ℤ) from rfl, Int.lucas_natCast, Int.lucas_natCast,
    Int.lucas_natCast, Int.fib_natCast, Int.fib_natCast] at h
  exact_mod_cast h

end Nat

end PaperLib
