/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Data.Int.Lucas
public import Mathlib.Algebra.Ring.NegOnePow
public import Mathlib.NumberTheory.Real.GoldenRatio

import PaperLib.Data.Int.LucasBinet

/-!
# Binet, Reflection, Vajda, and Hoggatt Identities for Bilateral Lucas Numbers

This compatibility module re-exports the division-ring sign-power reflection identities for
`Int.fib` and `Int.lucas`, the bilateral Binet formula for `Int.lucas`, Vajda's four signed
addition–subtraction identities and three quadratic product-to-sum linearization formulas over `ℤ`,
and Hoggatt's four mixed Fibonacci–Lucas golden-ratio power-shift identities over `ℝ` from
`PaperLib.Data.Int.LucasBinet` under their historical `Int.*` and `Real.*` names. All results
hold unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

* `Int.coe_negOnePow_zpow`: evaluation of `((n.negOnePow : ℤ) : R)` as `(-1 : R) ^ n` over any
  division ring `R`.
* `Int.fib_neg_eq_neg_negOnePow_mul`, `Int.lucas_neg_eq_negOnePow_mul`, `Int.coe_fib_neg_zpow`,
  `Int.coe_lucas_neg_zpow`: signed reflection identities for `Int.fib` and `Int.lucas` over `ℤ`
  and over any division ring `R`.
* `Int.fib_add_add_negOnePow_mul_fib_sub`, `Int.fib_add_sub_negOnePow_mul_fib_sub`,
  `Int.lucas_add_add_negOnePow_mul_lucas_sub`, `Int.lucas_add_sub_negOnePow_mul_lucas_sub`:
  Vajda's four signed addition–subtraction identities over `ℤ`.
* `Int.five_mul_fib_add_mul_fib_add`, `Int.lucas_add_mul_fib_add`,
  `Int.lucas_add_mul_lucas_add`: Vajda's three quadratic product-to-sum linearization formulas.
* `Real.coe_intLucas_eq'`: bilateral Binet formula `(Int.lucas n : ℝ) = φ ^ n + ψ ^ n`.
* `Real.intLucas_add_sub_mul_goldenRatio_zpow`, `Real.intLucas_add_sub_mul_goldenConj_zpow`,
  `Real.intFib_add_sub_mul_goldenRatio_zpow`, `Real.intFib_add_sub_mul_goldenConj_zpow`:
  Hoggatt's four mixed golden-ratio shift identities over `ℝ`.

## References

* É. Lucas, *Théorie des fonctions numériques simplement périodiques* (1878), Amer. J. Math. 1,
  184–240, 289–321.
* S. Vajda, *Fibonacci & Lucas Numbers, and the Golden Section: Theory and Applications* (1989),
  Ellis Horwood, Chichester.
* R. L. Graham, D. E. Knuth, and O. Patashnik, *Concrete Mathematics: A Foundation for Computer
  Science* (1994), 2nd ed., Addison-Wesley, Chapter 6, ISBN 978-0-201-55802-9.
* [G. H. Hardy, E. M. Wright, D. R. Heath-Brown, and J. H. Silverman, *An Introduction to the
  Theory of Numbers*][hardy2008introduction] (2008), 6th ed., Oxford University Press,
  ISBN 978-0-19-921986-5.
* Kunle Adegoke, Robert Frontczak, Taras Goy, *New binomial Fibonacci sums*, arXiv:2210.12159
  (2022) (source licensed under CC BY 4.0).

## Tags

Lucas numbers, Fibonacci numbers, Binet formula, golden ratio, Vajda identities, Hoggatt identities
-/

public section

namespace Int

/-! ### Division-ring sign powers and bilateral reflection identities -/

/-- Over any division ring `R`, casting `(n.negOnePow : ℤ)` to `R` equals `(-1 : R) ^ n` for every
integer `n : ℤ`. -/
theorem coe_negOnePow_zpow {R : Type*} [DivisionRing R] (n : ℤ) :
    ((n.negOnePow : ℤ) : R) = (-1 : R) ^ n :=
  PaperLib.Int.coe_negOnePow_zpow n

/-- Reflection symmetry for `Int.fib` expressed with `Int.negOnePow`:
`fib (-n) = -(n.negOnePow : ℤ) * fib n` for all `n : ℤ`. -/
theorem fib_neg_eq_neg_negOnePow_mul (n : ℤ) :
    fib (-n) = -(n.negOnePow : ℤ) * fib n :=
  PaperLib.Int.fib_neg_eq_neg_negOnePow_mul n

/-- Reflection symmetry for `Int.lucas` expressed with `Int.negOnePow`:
`lucas (-n) = (n.negOnePow : ℤ) * lucas n` for all `n : ℤ`. -/
theorem lucas_neg_eq_negOnePow_mul (n : ℤ) :
    lucas (-n) = (n.negOnePow : ℤ) * lucas n :=
  PaperLib.Int.lucas_neg_eq_negOnePow_mul n

/-- Over any division ring `R`, `(Int.fib (-n) : R) = (-1 : R) ^ (n - 1) * (Int.fib n : R)`
for every integer `n : ℤ`. -/
theorem coe_fib_neg_zpow {R : Type*} [DivisionRing R] (n : ℤ) :
    (fib (-n) : R) = (-1 : R) ^ (n - 1) * (fib n : R) :=
  PaperLib.Int.coe_fib_neg_zpow n

/-- Over any division ring `R`, `(Int.lucas (-n) : R) = (-1 : R) ^ n * (Int.lucas n : R)`
for every integer `n : ℤ`. -/
theorem coe_lucas_neg_zpow {R : Type*} [DivisionRing R] (n : ℤ) :
    (lucas (-n) : R) = (-1 : R) ^ n * (lucas n : R) :=
  PaperLib.Int.coe_lucas_neg n

/-! ### Vajda's signed addition–subtraction and quadratic product-to-sum identities -/

/-- Vajda addition identity for Fibonacci numbers:
`fib (r + s) + (s.negOnePow : ℤ) * fib (r - s) = lucas s * fib r` for all `r s : ℤ`. -/
theorem fib_add_add_negOnePow_mul_fib_sub (r s : ℤ) :
    fib (r + s) + (s.negOnePow : ℤ) * fib (r - s) = lucas s * fib r :=
  PaperLib.Int.fib_add_add_negOnePow_mul_fib_sub r s

/-- Vajda subtraction identity for Fibonacci numbers:
`fib (r + s) - (s.negOnePow : ℤ) * fib (r - s) = fib s * lucas r` for all `r s : ℤ`. -/
theorem fib_add_sub_negOnePow_mul_fib_sub (r s : ℤ) :
    fib (r + s) - (s.negOnePow : ℤ) * fib (r - s) = fib s * lucas r :=
  PaperLib.Int.fib_add_sub_negOnePow_mul_fib_sub r s

/-- Vajda addition identity for Lucas numbers:
`lucas (r + s) + (s.negOnePow : ℤ) * lucas (r - s) = lucas s * lucas r` for all `r s : ℤ`. -/
theorem lucas_add_add_negOnePow_mul_lucas_sub (r s : ℤ) :
    lucas (r + s) + (s.negOnePow : ℤ) * lucas (r - s) = lucas s * lucas r :=
  PaperLib.Int.lucas_add_add_negOnePow_mul_lucas_sub r s

/-- Vajda subtraction identity for Lucas numbers:
`lucas (r + s) - (s.negOnePow : ℤ) * lucas (r - s) = 5 * fib s * fib r` for all `r s : ℤ`. -/
theorem lucas_add_sub_negOnePow_mul_lucas_sub (r s : ℤ) :
    lucas (r + s) - (s.negOnePow : ℤ) * lucas (r - s) = 5 * fib s * fib r :=
  PaperLib.Int.lucas_add_sub_negOnePow_mul_lucas_sub r s

/-- Vajda quadratic product-to-sum linearization for Fibonacci pairs:
`5 * fib (k + r) * fib (k + s) = lucas (2 * k + r + s) - ((k + s).negOnePow : ℤ) * lucas (r - s)`
for all `k r s : ℤ`. -/
theorem five_mul_fib_add_mul_fib_add (k r s : ℤ) :
    5 * fib (k + r) * fib (k + s) =
      lucas (2 * k + r + s) - ((k + s).negOnePow : ℤ) * lucas (r - s) :=
  PaperLib.Int.five_mul_fib_add_mul_fib_add k r s

/-- Vajda quadratic product-to-sum linearization for mixed Lucas–Fibonacci pairs:
`lucas (k + r) * fib (k + s) = fib (2 * k + r + s) - ((k + s).negOnePow : ℤ) * fib (r - s)` for
all `k r s : ℤ`. -/
theorem lucas_add_mul_fib_add (k r s : ℤ) :
    lucas (k + r) * fib (k + s) =
      fib (2 * k + r + s) - ((k + s).negOnePow : ℤ) * fib (r - s) :=
  PaperLib.Int.lucas_add_mul_fib_add k r s

/-- Vajda quadratic product-to-sum linearization for Lucas pairs:
`lucas (k + r) * lucas (k + s) = lucas (2 * k + r + s) + ((k + s).negOnePow : ℤ) * lucas (r - s)`
for all `k r s : ℤ`. -/
theorem lucas_add_mul_lucas_add (k r s : ℤ) :
    lucas (k + r) * lucas (k + s) =
      lucas (2 * k + r + s) + ((k + s).negOnePow : ℤ) * lucas (r - s) :=
  PaperLib.Int.lucas_add_mul_lucas_add k r s

end Int

namespace Real

section GoldenRatio

open scoped goldenRatio

/-! ### Bilateral Binet formula for Lucas numbers and Hoggatt shift identities -/

/-- **Binet's formula for bilateral integer Lucas numbers**: for every integer `n : ℤ`,
`(Int.lucas n : ℝ) = φ ^ n + ψ ^ n`. -/
theorem coe_intLucas_eq' (n : ℤ) : (Int.lucas n : ℝ) = φ ^ n + ψ ^ n :=
  PaperLib.Real.coe_intLucas_eq n

/-- Hoggatt shift identity for `Int.lucas` and `φ`: for all integers `p` and `q`,
`(Int.lucas (p + q) : ℝ) - (Int.lucas p : ℝ) * φ ^ q = -√5 * ψ ^ p * (Int.fib q : ℝ)`. -/
theorem intLucas_add_sub_mul_goldenRatio_zpow (p q : ℤ) :
    (Int.lucas (p + q) : ℝ) - (Int.lucas p : ℝ) * φ ^ q =
      -√5 * ψ ^ p * (Int.fib q : ℝ) :=
  PaperLib.Real.intLucas_add_sub_mul_goldenRatio_zpow p q

/-- Hoggatt shift identity for `Int.lucas` and `ψ`: for all integers `p` and `q`,
`(Int.lucas (p + q) : ℝ) - (Int.lucas p : ℝ) * ψ ^ q = √5 * φ ^ p * (Int.fib q : ℝ)`. -/
theorem intLucas_add_sub_mul_goldenConj_zpow (p q : ℤ) :
    (Int.lucas (p + q) : ℝ) - (Int.lucas p : ℝ) * ψ ^ q =
      √5 * φ ^ p * (Int.fib q : ℝ) :=
  PaperLib.Real.intLucas_add_sub_mul_goldenConj_zpow p q

/-- Hoggatt shift identity for `Int.fib` and `φ`: for all integers `p` and `q`,
`(Int.fib (p + q) : ℝ) - (Int.fib p : ℝ) * φ ^ q = ψ ^ p * (Int.fib q : ℝ)`. -/
theorem intFib_add_sub_mul_goldenRatio_zpow (p q : ℤ) :
    (Int.fib (p + q) : ℝ) - (Int.fib p : ℝ) * φ ^ q = ψ ^ p * (Int.fib q : ℝ) :=
  PaperLib.Real.intFib_add_sub_mul_goldenRatio_zpow p q

/-- Hoggatt shift identity for `Int.fib` and `ψ`: for all integers `p` and `q`,
`(Int.fib (p + q) : ℝ) - (Int.fib p : ℝ) * ψ ^ q = φ ^ p * (Int.fib q : ℝ)`. -/
theorem intFib_add_sub_mul_goldenConj_zpow (p q : ℤ) :
    (Int.fib (p + q) : ℝ) - (Int.fib p : ℝ) * ψ ^ q = φ ^ p * (Int.fib q : ℝ) :=
  PaperLib.Real.intFib_add_sub_mul_goldenConj_zpow p q

end GoldenRatio

end Real
