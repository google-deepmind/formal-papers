module

public import PaperLib.Meta.Megatheorem
public import PaperLib.NumberTheory.QuadraticOrder.ConductorLattice.Discriminant
public import TauCeti.NumberTheory.BinaryQuadraticForm.Ideal.ClassNumber

import Mathlib.NumberTheory.NumberField.QuadraticField.Basic
import Mathlib.Tactic.NormNum.Prime
import TauCeti.NumberTheory.NumberField.Quadratic.Model

/-!
# Imaginary Quadratic Fields of Class Number Two and Three

This module formalizes the complete classification of imaginary quadratic fields of class number
two (Baker 1971; Stark 1975) and class number three (Oesterlé 1985; Arno–Robinson–Wheeler 1998) in
`PaperLib`, together with soundness certificates, radicand-discriminant bridges, and
hypothesis-sharpness counterexamples proved under standard Lean axioms:

1. **Foundations (under standard Lean axioms), soundness witnesses, and sharpness counterexamples**
   (proved under standard Lean axioms, unmarked):
   - The eighteen fundamental absolute discriminants
     `PaperLib.NumberTheory.ClassFieldHecke.SmallClassNumber.classNumberTwoDiscriminants` and
     corresponding squarefree radicands
     `PaperLib.NumberTheory.ClassFieldHecke.SmallClassNumber.classNumberTwoRadicands` of imaginary
     quadratic fields of class number two.
   - The sixteen fundamental absolute discriminants
     `PaperLib.NumberTheory.ClassFieldHecke.SmallClassNumber.classNumberThreeDiscriminants` and
     identical squarefree prime radicands
     `PaperLib.NumberTheory.ClassFieldHecke.SmallClassNumber.classNumberThreeRadicands` of
     imaginary quadratic fields of class number three.
   - Positivity and squarefreeness of all listed radicands, fundamentality of all listed negative
     discriminants, and exact reduced-form cardinality certificates
     `#(TauCeti.primitiveReducedForms n) = 2` (for all 18 discriminants) and
     `#(TauCeti.primitiveReducedForms n) = 3` (for all 16 discriminants), yielding
     `NumberField.classNumber (QuadraticAlgebra ℚ ((-d : ℤ) : ℚ) 0) = 2` and `= 3` across all
     listed radicands.
   - Exact radicand-to-discriminant membership bridges
     `imagQuad_absDiscr_mem_classNumberTwoDiscriminants_iff` and
     `imagQuad_absDiscr_mem_classNumberThreeDiscriminants_iff` (in
     `PaperLib.NumberTheory.ClassFieldHecke.SmallClassNumber`).
   - Three hypothesis-sharpness counterexamples:
     - `Δ = 32` (non-fundamental quadratic discriminant `-32 = 2² · (-8)` with `h(-32) = 2` and
       `32 ∉ classNumberTwoDiscriminants`),
     - `Δ = 44` (non-fundamental quadratic discriminant `-44 = 2² · (-11)` with `h(-44) = 3` and
       `44 ∉ classNumberThreeDiscriminants`),
     - `Δ = 56` (fundamental discriminant `-56` outside both lists with `h(-56) = 4`).
2. **Canonical missing-pillar megatheorem** (`imagQuad_classNumber_two_and_three_complete` in
   `PaperLib.NumberTheory.ClassFieldHecke.SmallClassNumber`):
   completeness of
   `PaperLib.NumberTheory.ClassFieldHecke.SmallClassNumber.classNumberTwoDiscriminants` for negative
   fundamental discriminants of class number two (Baker 1971; Stark 1975) and of
   `PaperLib.NumberTheory.ClassFieldHecke.SmallClassNumber.classNumberThreeDiscriminants` for
   negative fundamental discriminants of class number three
   (Oesterlé 1985; Arno–Robinson–Wheeler 1998).
3. **`@[megatheorem_corollary]` equivalences**:
   - Biconditional characterizations of `#(primitiveReducedForms Δ) = 2` and `= 3` for negative
     fundamental discriminants `-Δ`.
   - Biconditional characterizations of
     `NumberField.classNumber (QuadraticAlgebra ℚ ((-d : ℤ) : ℚ) 0) = 2` and `= 3` for positive
     squarefree radicands `d`.
   - Universe-polymorphic characterizations of `NumberField.classNumber K = 2` and `= 3` for
     arbitrary totally complex quadratic number fields `K : Type u`.

## Main definitions

- `PaperLib.NumberTheory.ClassFieldHecke.SmallClassNumber.classNumberTwoDiscriminants`:
  the eighteen fundamental absolute discriminants of imaginary quadratic fields of class number 2.
- `PaperLib.NumberTheory.ClassFieldHecke.SmallClassNumber.classNumberTwoRadicands`:
  the eighteen positive squarefree radicands of imaginary quadratic fields of class number 2.
- `PaperLib.NumberTheory.ClassFieldHecke.SmallClassNumber.classNumberThreeDiscriminants`:
  the sixteen fundamental absolute discriminants of imaginary quadratic fields of class number 3.
- `PaperLib.NumberTheory.ClassFieldHecke.SmallClassNumber.classNumberThreeRadicands`:
  the sixteen positive squarefree prime radicands of imaginary quadratic fields of class number 3.

## Main results

All declarations below reside in `namespace PaperLib.NumberTheory.ClassFieldHecke.SmallClassNumber`.

- Foundations, soundness certificates, bridges, and sharpness counterexamples (unmarked, standard
  Lean axioms):
  - `classNumberTwoDiscriminants_def`, `mem_classNumberTwoDiscriminants`,
    `card_classNumberTwoDiscriminants`
  - `classNumberTwoRadicands_def`, `mem_classNumberTwoRadicands`,
    `card_classNumberTwoRadicands`
  - `classNumberThreeDiscriminants_def`, `mem_classNumberThreeDiscriminants`,
    `card_classNumberThreeDiscriminants`
  - `classNumberThreeRadicands_def`, `mem_classNumberThreeRadicands`,
    `card_classNumberThreeRadicands`
  - `squarefree_of_mem_classNumberTwoRadicands`, `pos_of_mem_classNumberTwoRadicands`,
    `squarefree_of_mem_classNumberThreeRadicands`, `pos_of_mem_classNumberThreeRadicands`
  - `isFundamentalDiscr_neg_of_mem_classNumberTwoDiscriminants`,
    `isFundamentalDiscr_neg_of_mem_classNumberThreeDiscriminants`
  - `card_primitiveReducedForms_eq_two_of_mem_classNumberTwoDiscriminants`,
    `card_primitiveReducedForms_eq_three_of_mem_classNumberThreeDiscriminants`
  - `classNumber_eq_two_of_mem_classNumberTwoRadicands`,
    `classNumber_eq_three_of_mem_classNumberThreeRadicands`
  - `imagQuad_absDiscr_mem_classNumberTwoDiscriminants_iff`,
    `imagQuad_absDiscr_mem_classNumberThreeDiscriminants_iff`
  - `sharpness_classNumberTwo_thirty_two`, `sharpness_classNumberThree_forty_four`,
    `sharpness_classNumberTwo_three_fifty_six`
- Canonical missing-pillar megatheorem:
  - `imagQuad_classNumber_two_and_three_complete`
- `@[megatheorem_corollary]` consequences:
  - `card_primitiveReducedForms_eq_two_iff_of_isFundamentalDiscr`,
    `card_primitiveReducedForms_eq_three_iff_of_isFundamentalDiscr`
  - `classNumber_imagQuad_eq_two_iff`, `classNumber_imagQuad_eq_three_iff`
  - `NumberField.classNumber_eq_two_iff_of_isTotallyComplex`,
    `NumberField.classNumber_eq_three_iff_of_isTotallyComplex`

## References

- A. Baker, *Imaginary quadratic fields with class number 2*, Ann. of Math. (2) **94** (1971),
  139–152, `doi:10.2307/1970739`.
- H. M. Stark, *On complex quadratic fields with class-number two*, Math. Comp. **29** (1975),
  289–302, `doi:10.2307/2005481`.
- J. Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki
  1983/84, Exp. 631, Astérisque **121–122** (1985), 309–323, MR0768967.
- S. Arno, M. L. Robinson, and F. S. Wheeler, *Imaginary quadratic fields with small odd class
  number*, Acta Arith. **83** (1998), 295–330, `doi:10.4064/aa-83-4-295-330`.
- D. Goldfeld, *Gauss' class number problem for imaginary quadratic fields*, Bull. Amer. Math. Soc.
  (N.S.) **13** (1985), 23–37, `doi:10.1090/S0273-0979-1985-15352-2`.
- H. Cohen, *A Course in Computational Algebraic Number Theory*, Graduate Texts in Mathematics
  **138**, Springer, Berlin, 1993, `doi:10.1007/978-3-662-02945-9`.
- D. A. Cox, *Primes of the Form $x^2 + n y^2$*, 2nd ed., John Wiley & Sons, Hoboken, NJ, 2013,
  `doi:10.1002/9781118400722`.
- K. Ireland and M. Rosen, *A Classical Introduction to Modern Number Theory*, 2nd ed., Graduate
  Texts in Mathematics **84**, Springer-Verlag, New York, 1990,
  `doi:10.1007/978-1-4757-2103-4`.
* Jingbo Liu, *$g$-invariant on unary Hermitian lattices over imaginary quadratic fields with
  class number $2$ or $3$*, arXiv:2111.10825 (2021) (source licensed under CC BY 4.0).
-/

public section

open Finset
open scoped NumberField

namespace PaperLib.NumberTheory.ClassFieldHecke.SmallClassNumber

open TauCeti

/-! ### Part 1: Unmarked Foundations, Soundness Witnesses, and Sharpness Counterexamples -/

section StandardAxiomsFoundations

/-- The eighteen absolute values of fundamental discriminants `-Δ` of imaginary quadratic fields of
class number two (Baker 1971; Stark 1975). -/
def classNumberTwoDiscriminants : Finset ℕ :=
  {15, 20, 24, 35, 40, 51, 52, 88, 91, 115, 123, 148, 187, 232, 235, 267, 403, 427}

/-- Definitional unfolding of
`PaperLib.NumberTheory.ClassFieldHecke.SmallClassNumber.classNumberTwoDiscriminants`. -/
theorem classNumberTwoDiscriminants_def :
    classNumberTwoDiscriminants =
      {15, 20, 24, 35, 40, 51, 52, 88, 91, 115, 123, 148, 187, 232, 235, 267, 403, 427} := by
  rfl

/-- Membership characterization of
`PaperLib.NumberTheory.ClassFieldHecke.SmallClassNumber.classNumberTwoDiscriminants`. -/
@[simp, grind =]
theorem mem_classNumberTwoDiscriminants {n : ℕ} :
    n ∈ classNumberTwoDiscriminants ↔
      n = 15 ∨ n = 20 ∨ n = 24 ∨ n = 35 ∨ n = 40 ∨ n = 51 ∨ n = 52 ∨ n = 88 ∨ n = 91 ∨
        n = 115 ∨ n = 123 ∨ n = 148 ∨ n = 187 ∨ n = 232 ∨ n = 235 ∨ n = 267 ∨ n = 403 ∨
        n = 427 := by
  simp [classNumberTwoDiscriminants]

/-- `PaperLib.NumberTheory.ClassFieldHecke.SmallClassNumber.classNumberTwoDiscriminants` has
cardinality `18`. -/
@[simp]
theorem card_classNumberTwoDiscriminants : #classNumberTwoDiscriminants = 18 := by
  decide

/-- The eighteen positive squarefree radicands `d` for which the imaginary quadratic field
`ℚ(√(-d))` has class number two (Baker 1971; Stark 1975). -/
def classNumberTwoRadicands : Finset ℕ :=
  {5, 6, 10, 13, 15, 22, 35, 37, 51, 58, 91, 115, 123, 187, 235, 267, 403, 427}

/-- Definitional unfolding of
`PaperLib.NumberTheory.ClassFieldHecke.SmallClassNumber.classNumberTwoRadicands`. -/
theorem classNumberTwoRadicands_def :
    classNumberTwoRadicands =
      {5, 6, 10, 13, 15, 22, 35, 37, 51, 58, 91, 115, 123, 187, 235, 267, 403, 427} := by
  rfl

/-- Membership characterization of
`PaperLib.NumberTheory.ClassFieldHecke.SmallClassNumber.classNumberTwoRadicands`. -/
@[simp, grind =]
theorem mem_classNumberTwoRadicands {d : ℕ} :
    d ∈ classNumberTwoRadicands ↔
      d = 5 ∨ d = 6 ∨ d = 10 ∨ d = 13 ∨ d = 15 ∨ d = 22 ∨ d = 35 ∨ d = 37 ∨ d = 51 ∨
        d = 58 ∨ d = 91 ∨ d = 115 ∨ d = 123 ∨ d = 187 ∨ d = 235 ∨ d = 267 ∨ d = 403 ∨
        d = 427 := by
  simp [classNumberTwoRadicands]

/-- `PaperLib.NumberTheory.ClassFieldHecke.SmallClassNumber.classNumberTwoRadicands` has
cardinality `18`. -/
@[simp]
theorem card_classNumberTwoRadicands : #classNumberTwoRadicands = 18 := by
  decide

/-- The sixteen absolute values of fundamental discriminants `-Δ` of imaginary quadratic fields of
class number three (Oesterlé 1985; Arno–Robinson–Wheeler 1998). -/
def classNumberThreeDiscriminants : Finset ℕ :=
  {23, 31, 59, 83, 107, 139, 211, 283, 307, 331, 379, 499, 547, 643, 883, 907}

/-- Definitional unfolding of
`PaperLib.NumberTheory.ClassFieldHecke.SmallClassNumber.classNumberThreeDiscriminants`. -/
theorem classNumberThreeDiscriminants_def :
    classNumberThreeDiscriminants =
      {23, 31, 59, 83, 107, 139, 211, 283, 307, 331, 379, 499, 547, 643, 883, 907} := by
  rfl

/-- Membership characterization of
`PaperLib.NumberTheory.ClassFieldHecke.SmallClassNumber.classNumberThreeDiscriminants`. -/
@[simp, grind =]
theorem mem_classNumberThreeDiscriminants {n : ℕ} :
    n ∈ classNumberThreeDiscriminants ↔
      n = 23 ∨ n = 31 ∨ n = 59 ∨ n = 83 ∨ n = 107 ∨ n = 139 ∨ n = 211 ∨ n = 283 ∨ n = 307 ∨
        n = 331 ∨ n = 379 ∨ n = 499 ∨ n = 547 ∨ n = 643 ∨ n = 883 ∨ n = 907 := by
  simp [classNumberThreeDiscriminants]

/-- `PaperLib.NumberTheory.ClassFieldHecke.SmallClassNumber.classNumberThreeDiscriminants` has
cardinality `16`. -/
@[simp]
theorem card_classNumberThreeDiscriminants : #classNumberThreeDiscriminants = 16 := by
  decide

/-- The sixteen positive squarefree radicands `d` for which the imaginary quadratic field
`ℚ(√(-d))` has class number three (Oesterlé 1985; Arno–Robinson–Wheeler 1998). Every such radicand
is a prime congruent to `3 (mod 4)`, so this set coincides with `classNumberThreeDiscriminants`. -/
def classNumberThreeRadicands : Finset ℕ :=
  {23, 31, 59, 83, 107, 139, 211, 283, 307, 331, 379, 499, 547, 643, 883, 907}

/-- Definitional unfolding of
`PaperLib.NumberTheory.ClassFieldHecke.SmallClassNumber.classNumberThreeRadicands`. -/
theorem classNumberThreeRadicands_def :
    classNumberThreeRadicands =
      {23, 31, 59, 83, 107, 139, 211, 283, 307, 331, 379, 499, 547, 643, 883, 907} := by
  rfl

/-- Membership characterization of
`PaperLib.NumberTheory.ClassFieldHecke.SmallClassNumber.classNumberThreeRadicands`. -/
@[simp, grind =]
theorem mem_classNumberThreeRadicands {d : ℕ} :
    d ∈ classNumberThreeRadicands ↔
      d = 23 ∨ d = 31 ∨ d = 59 ∨ d = 83 ∨ d = 107 ∨ d = 139 ∨ d = 211 ∨ d = 283 ∨ d = 307 ∨
        d = 331 ∨ d = 379 ∨ d = 499 ∨ d = 547 ∨ d = 643 ∨ d = 883 ∨ d = 907 := by
  simp [classNumberThreeRadicands]

/-- `PaperLib.NumberTheory.ClassFieldHecke.SmallClassNumber.classNumberThreeRadicands` has
cardinality `16`. -/
@[simp]
theorem card_classNumberThreeRadicands : #classNumberThreeRadicands = 16 := by
  decide

private lemma squarefree_mul_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    Squarefree (p * q) :=
  Nat.squarefree_mul_iff.mpr ⟨(Nat.coprime_primes hp hq).mpr hne, hp.squarefree, hq.squarefree⟩

/-- Every radicand in
`PaperLib.NumberTheory.ClassFieldHecke.SmallClassNumber.classNumberTwoRadicands` is squarefree. -/
theorem squarefree_of_mem_classNumberTwoRadicands {d : ℕ} (hd : d ∈ classNumberTwoRadicands) :
    Squarefree d := by
  rw [mem_classNumberTwoRadicands] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 5).squarefree
  · exact squarefree_mul_primes (p := 2) (q := 3) (by norm_num) (by norm_num) (by decide)
  · exact squarefree_mul_primes (p := 2) (q := 5) (by norm_num) (by norm_num) (by decide)
  · exact (by norm_num : Nat.Prime 13).squarefree
  · exact squarefree_mul_primes (p := 3) (q := 5) (by norm_num) (by norm_num) (by decide)
  · exact squarefree_mul_primes (p := 2) (q := 11) (by norm_num) (by norm_num) (by decide)
  · exact squarefree_mul_primes (p := 5) (q := 7) (by norm_num) (by norm_num) (by decide)
  · exact (by norm_num : Nat.Prime 37).squarefree
  · exact squarefree_mul_primes (p := 3) (q := 17) (by norm_num) (by norm_num) (by decide)
  · exact squarefree_mul_primes (p := 2) (q := 29) (by norm_num) (by norm_num) (by decide)
  · exact squarefree_mul_primes (p := 7) (q := 13) (by norm_num) (by norm_num) (by decide)
  · exact squarefree_mul_primes (p := 5) (q := 23) (by norm_num) (by norm_num) (by decide)
  · exact squarefree_mul_primes (p := 3) (q := 41) (by norm_num) (by norm_num) (by decide)
  · exact squarefree_mul_primes (p := 11) (q := 17) (by norm_num) (by norm_num) (by decide)
  · exact squarefree_mul_primes (p := 5) (q := 47) (by norm_num) (by norm_num) (by decide)
  · exact squarefree_mul_primes (p := 3) (q := 89) (by norm_num) (by norm_num) (by decide)
  · exact squarefree_mul_primes (p := 13) (q := 31) (by norm_num) (by norm_num) (by decide)
  · exact squarefree_mul_primes (p := 7) (q := 61) (by norm_num) (by norm_num) (by decide)

/-- Every radicand in
`PaperLib.NumberTheory.ClassFieldHecke.SmallClassNumber.classNumberTwoRadicands` is strictly
positive. -/
theorem pos_of_mem_classNumberTwoRadicands {d : ℕ} (hd : d ∈ classNumberTwoRadicands) : 0 < d := by
  rw [mem_classNumberTwoRadicands] at hd
  omega

/-- Every radicand in
`PaperLib.NumberTheory.ClassFieldHecke.SmallClassNumber.classNumberThreeRadicands` is prime, hence
squarefree. -/
theorem squarefree_of_mem_classNumberThreeRadicands {d : ℕ}
    (hd : d ∈ classNumberThreeRadicands) : Squarefree d := by
  rw [mem_classNumberThreeRadicands] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl <;> exact (by norm_num : Nat.Prime _).squarefree

/-- Every radicand in
`PaperLib.NumberTheory.ClassFieldHecke.SmallClassNumber.classNumberThreeRadicands` is strictly
positive. -/
theorem pos_of_mem_classNumberThreeRadicands {d : ℕ}
    (hd : d ∈ classNumberThreeRadicands) : 0 < d := by
  rw [mem_classNumberThreeRadicands] at hd
  omega

private lemma isFundamentalDiscr_neg_imagQuad_absDiscr {d : ℕ} (hsf : Squarefree d) :
    Int.IsFundamentalDiscr (-((if d % 4 = 3 then d else 4 * d : ℕ) : ℤ)) := by
  have hsfZ : Squarefree (-(d : ℤ)) := Int.squarefree_natAbs.mp (by simpa using hsf)
  split_ifs with h4
  · exact Int.isFundamentalDiscr_iff_squarefree.mpr (Or.inl ⟨by omega, hsfZ⟩)
  · rw [show (-((4 * d : ℕ) : ℤ)) = 4 * (-(d : ℤ)) by push_cast; ring,
      Int.isFundamentalDiscr_four_mul]
    exact ⟨hsfZ, TauCeti.Int.emod_four_eq_two_or_three_of_squarefree hsfZ (by omega)⟩

/-- For every natural number `d`, the candidate absolute discriminant
`if d % 4 = 3 then d else 4 * d` (which equals `|(NumberField.discr (ℚ(√(-d))))|` when `d > 0`
is squarefree) lies in
`PaperLib.NumberTheory.ClassFieldHecke.SmallClassNumber.classNumberTwoDiscriminants` if and only if
`d` lies in `PaperLib.NumberTheory.ClassFieldHecke.SmallClassNumber.classNumberTwoRadicands`. -/
theorem imagQuad_absDiscr_mem_classNumberTwoDiscriminants_iff {d : ℕ} :
    (if d % 4 = 3 then d else 4 * d) ∈ classNumberTwoDiscriminants ↔
      d ∈ classNumberTwoRadicands := by
  constructor
  · intro h
    split_ifs at h with h4
    · rw [mem_classNumberTwoDiscriminants] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl <;> simp_all
    · have hd : d = 5 ∨ d = 6 ∨ d = 10 ∨ d = 13 ∨ d = 22 ∨ d = 37 ∨ d = 58 := by
        rw [mem_classNumberTwoDiscriminants] at h
        rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
          omega
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · intro h
    rw [mem_classNumberTwoRadicands] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl <;> simp

/-- For every natural number `d`, the candidate absolute discriminant
`if d % 4 = 3 then d else 4 * d` (which equals `|(NumberField.discr (ℚ(√(-d))))|` when `d > 0`
is squarefree) lies in
`PaperLib.NumberTheory.ClassFieldHecke.SmallClassNumber.classNumberThreeDiscriminants` if and only
if `d` lies in
`PaperLib.NumberTheory.ClassFieldHecke.SmallClassNumber.classNumberThreeRadicands`. -/
theorem imagQuad_absDiscr_mem_classNumberThreeDiscriminants_iff {d : ℕ} :
    (if d % 4 = 3 then d else 4 * d) ∈ classNumberThreeDiscriminants ↔
      d ∈ classNumberThreeRadicands := by
  constructor
  · intro h
    split_ifs at h with h4
    · simpa only [mem_classNumberThreeDiscriminants, mem_classNumberThreeRadicands] using h
    · rw [mem_classNumberThreeDiscriminants] at h
      rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  · intro h
    rw [mem_classNumberThreeRadicands] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl <;> simp

/-- Every `n` in
`PaperLib.NumberTheory.ClassFieldHecke.SmallClassNumber.classNumberTwoDiscriminants` yields a
negative fundamental discriminant `-n`. -/
theorem isFundamentalDiscr_neg_of_mem_classNumberTwoDiscriminants {n : ℕ}
    (hn : n ∈ classNumberTwoDiscriminants) : Int.IsFundamentalDiscr (-(n : ℤ)) := by
  let d : ℕ := if n % 4 = 3 then n else n / 4
  have hn_eq : n = if d % 4 = 3 then d else 4 * d := by
    simp only [d]
    rw [mem_classNumberTwoDiscriminants] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl <;> decide
  have hd_mem : d ∈ classNumberTwoRadicands := by
    rw [← imagQuad_absDiscr_mem_classNumberTwoDiscriminants_iff, ← hn_eq]
    exact hn
  rw [hn_eq]
  exact isFundamentalDiscr_neg_imagQuad_absDiscr (squarefree_of_mem_classNumberTwoRadicands hd_mem)

/-- Every `n` in
`PaperLib.NumberTheory.ClassFieldHecke.SmallClassNumber.classNumberThreeDiscriminants` yields a
negative fundamental discriminant `-n`. -/
theorem isFundamentalDiscr_neg_of_mem_classNumberThreeDiscriminants {n : ℕ}
    (hn : n ∈ classNumberThreeDiscriminants) : Int.IsFundamentalDiscr (-(n : ℤ)) := by
  have h4 : n % 4 = 3 := by
    rw [mem_classNumberThreeDiscriminants] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl <;> decide
  have hd_mem : n ∈ classNumberThreeRadicands := by
    rw [← imagQuad_absDiscr_mem_classNumberThreeDiscriminants_iff]
    simpa only [h4, ↓reduceIte] using hn
  have hfund :=
    isFundamentalDiscr_neg_imagQuad_absDiscr (squarefree_of_mem_classNumberThreeRadicands hd_mem)
  simpa only [h4, ↓reduceIte] using hfund

/-- Fast 2D enumeration of coefficient triples `(a, b, c) : ℕ × ℤ × ℕ` of primitive reduced forms
of discriminant `-D`, iterating only over `1 ≤ a ≤ M` (for any `M` with `D < 3 * (M + 1) ^ 2`)
and nonnegative `|b| ≤ a` of the same parity as `D`, deriving `c = (b² + D) / (4 a)`. Returning
`ℕ × ℤ × ℕ` keeps equality kernel-reducible under `module`. -/
private def primRedTriples (D M : ℕ) : List (ℕ × ℤ × ℕ) :=
  let p := D % 2
  (List.range' 1 M).flatMap fun a ↦
    (List.range ((a + 2 - p) / 2)).flatMap fun k ↦
      let b : ℕ := 2 * k + p
      if (b ^ 2 + D) % (4 * a) = 0 then
        let c : ℕ := (b ^ 2 + D) / (4 * a)
        if a ≤ c ∧ Nat.gcd a (Nat.gcd b c) = 1 then
          if b = 0 ∨ b = a ∨ a = c then
            [(a, (b : ℤ), c)]
          else
            [(a, -(b : ℤ), c), (a, (b : ℤ), c)]
        else []
      else []

private def tripleToForm (t : ℕ × ℤ × ℕ) : BinaryQuadraticForm ℤ :=
  ⟨(t.1 : ℤ), t.2.1, (t.2.2 : ℤ)⟩

private lemma tripleToForm_injective : Function.Injective tripleToForm := by
  rintro ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩ h
  simp only [tripleToForm, BinaryQuadraticForm.mk.injEq, Int.ofNat_inj] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  rfl

private lemma mem_primitiveReducedForms_of_params {D a b c : ℕ} (hD : D ≠ 0)
    (hba : b ≤ a) (hac : a ≤ c) (h4 : 4 * a * c = b ^ 2 + D)
    (hgcd : Nat.gcd a (Nat.gcd b c) = 1) {s : ℤ}
    (hs : s = (b : ℤ) ∨ (s = -(b : ℤ) ∧ ¬ (b = 0 ∨ b = a ∨ a = c))) :
    (⟨(a : ℤ), s, (c : ℤ)⟩ : BinaryQuadraticForm ℤ) ∈ primitiveReducedForms D := by
  have habs : |s| = (b : ℤ) := by
    rcases hs with rfl | ⟨rfl, -⟩
    · exact abs_of_nonneg (Nat.cast_nonneg b)
    · rw [abs_neg, abs_of_nonneg (Nat.cast_nonneg b)]
  have hsq : s ^ 2 = (b : ℤ) ^ 2 := by
    rcases hs with rfl | ⟨rfl, -⟩
    · rfl
    · ring
  have hdisc : (⟨(a : ℤ), s, (c : ℤ)⟩ : BinaryQuadraticForm ℤ).discrim = -(D : ℤ) := by
    rw [BinaryQuadraticForm.discrim_def, discrim, hsq]
    linarith [show 4 * (a : ℤ) * (c : ℤ) = (b : ℤ) ^ 2 + (D : ℤ) from by exact_mod_cast h4]
  have hred : IsReducedForm (⟨(a : ℤ), s, (c : ℤ)⟩ : BinaryQuadraticForm ℤ) := by
    rw [isReducedForm_iff]
    refine ⟨?_, ?_, fun hbd ↦ ?_⟩
    · dsimp only
      rw [habs]
      exact Nat.cast_le.mpr hba
    · exact Nat.cast_le.mpr hac
    · dsimp only at hbd ⊢
      rcases hs with rfl | ⟨rfl, hne⟩
      · exact Nat.cast_nonneg b
      · exfalso
        rw [abs_neg, abs_of_nonneg (Nat.cast_nonneg b)] at hbd
        exact hne (Or.inr (by exact_mod_cast hbd))
  have hprim : (⟨(a : ℤ), s, (c : ℤ)⟩ : BinaryQuadraticForm ℤ).IsPrimitive := by
    rw [BinaryQuadraticForm.isPrimitive_iff, BinaryQuadraticForm.content_def]
    dsimp only
    rcases hs with rfl | ⟨rfl, -⟩
    · simpa only [Int.gcd_natCast_natCast] using hgcd
    · simpa only [Int.gcd_eq_natAbs_gcd_natAbs, Int.natAbs_neg, Int.natAbs_natCast] using hgcd
  exact (mem_primitiveReducedForms hD).mpr ⟨hdisc, hred, hprim⟩

private lemma mem_primitiveReducedForms_iff_mem_map_primRedTriples {D M : ℕ} (hD : D ≠ 0)
    (hM : D < 3 * (M + 1) ^ 2) (f : BinaryQuadraticForm ℤ) :
    f ∈ primitiveReducedForms D ↔ f ∈ (primRedTriples D M).map tripleToForm := by
  constructor
  · intro hf
    have ha_pos : 0 < f.a :=
      a_pos_of_mem_reducedForms (primitiveReducedForms_subset_reducedForms D hf)
    obtain ⟨hdisc, hred, hprim⟩ := (mem_primitiveReducedForms hD).mp hf
    rw [BinaryQuadraticForm.discrim_def, discrim] at hdisc
    rw [isReducedForm_iff] at hred
    obtain ⟨hbaZ, hacZ, hbdZ⟩ := hred
    rw [BinaryQuadraticForm.isPrimitive_iff, BinaryQuadraticForm.content_def] at hprim
    set a : ℕ := f.a.toNat
    set b : ℕ := f.b.natAbs
    set c : ℕ := f.c.toNat
    have hfa : f.a = (a : ℤ) := (Int.toNat_of_nonneg ha_pos.le).symm
    have hfc : f.c = (c : ℤ) := (Int.toNat_of_nonneg (ha_pos.le.trans hacZ)).symm
    have hfb_abs : |f.b| = (b : ℤ) := Int.abs_eq_natAbs f.b
    have hfb_sq : f.b ^ 2 = (b : ℤ) ^ 2 := by
      rw [← sq_abs, hfb_abs]
    have h4Z : 4 * (a : ℤ) * (c : ℤ) = (b : ℤ) ^ 2 + (D : ℤ) := by
      rw [← hfa, ← hfc, ← hfb_sq]
      linarith
    have h4 : 4 * a * c = b ^ 2 + D := by exact_mod_cast h4Z
    have hba : b ≤ a := by
      rw [← Int.ofNat_le, ← hfa, ← hfb_abs]
      exact hbaZ
    have hac : a ≤ c := by
      rw [← Int.ofNat_le, ← hfa, ← hfc]
      exact hacZ
    have ha1 : 1 ≤ a := by omega
    have haM : a ≤ M := by
      have hbb : b ^ 2 ≤ a ^ 2 := Nat.pow_le_pow_left hba 2
      have haa : a ^ 2 ≤ a * c := by
        rw [sq]
        exact Nat.mul_le_mul_left a hac
      nlinarith [show 3 * a ^ 2 ≤ D from by nlinarith]
    have ha_range : a ∈ List.range' 1 M := by
      rw [List.mem_range']
      exact ⟨a - 1, (Nat.sub_lt ha1 Nat.one_pos).trans_le haM, by omega⟩
    have hb_mod : b % 2 = D % 2 := by
      have heven : (b ^ 2 + D) % 2 = 0 := by
        rw [← h4, show 4 * a * c = 2 * (2 * a * c) by ring, Nat.mul_mod_right]
      have hsq2 : (b ^ 2) % 2 = b % 2 := by
        rw [sq, Nat.mul_mod]
        rcases Nat.mod_two_eq_zero_or_one b with h | h <;> simp [h]
      omega
    have hk_range : b / 2 ∈ List.range ((a + 2 - D % 2) / 2) := by
      rw [List.mem_range]
      omega
    have hb_eq : 2 * (b / 2) + D % 2 = b := by omega
    have hmod : (b ^ 2 + D) % (4 * a) = 0 := by
      rw [← h4]
      exact Nat.mul_mod_right (4 * a) c
    have hdiv : (b ^ 2 + D) / (4 * a) = c := by
      rw [← h4]
      exact Nat.mul_div_right c (by omega)
    have hgcd : Nat.gcd a (Nat.gcd b c) = 1 := by
      have h1 : Int.gcd f.a (Int.gcd f.b f.c) = Nat.gcd a (Nat.gcd b c) := by
        rw [hfa, hfc, Int.gcd_eq_natAbs_gcd_natAbs, Int.gcd_eq_natAbs_gcd_natAbs,
          Int.natAbs_natCast, Int.natAbs_natCast, Int.natAbs_natCast]
      omega
    rw [List.mem_map]
    refine ⟨(a, f.b, c), ?_, BinaryQuadraticForm.ext hfa.symm rfl hfc.symm⟩
    unfold primRedTriples
    rw [List.mem_flatMap]
    refine ⟨a, ha_range, ?_⟩
    rw [List.mem_flatMap]
    refine ⟨b / 2, hk_range, ?_⟩
    simp only [hb_eq, hmod, ↓reduceIte, hdiv, hac, hgcd, and_self]
    by_cases hbd : b = 0 ∨ b = a ∨ a = c
    · simp only [hbd, ↓reduceIte, List.mem_singleton, Prod.mk.injEq, true_and, and_true]
      have hfb_nonneg : 0 ≤ f.b := by
        rcases hbd with hb0 | hba' | hac'
        · have : f.b = 0 := Int.natAbs_eq_zero.mp hb0
          omega
        · exact hbdZ (Or.inl (by rw [hfb_abs, hfa, hba']))
        · exact hbdZ (Or.inr (by rw [hfa, hfc, hac']))
      rw [← hfb_abs, abs_of_nonneg hfb_nonneg]
    · simp only [hbd, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
        true_and, and_true]
      rcases Int.natAbs_eq f.b with hpos | hneg
      · exact Or.inr hpos
      · exact Or.inl hneg
  · intro hf
    rw [List.mem_map] at hf
    obtain ⟨t, ht, rfl⟩ := hf
    unfold primRedTriples at ht
    rw [List.mem_flatMap] at ht
    obtain ⟨a, ha_range, ht⟩ := ht
    rw [List.mem_flatMap] at ht
    obtain ⟨k, hk_range, ht⟩ := ht
    rw [List.mem_range'] at ha_range
    obtain ⟨i, -, rfl⟩ := ha_range
    rw [List.mem_range] at hk_range
    dsimp only at ht
    set a' : ℕ := 1 + 1 * i
    set b : ℕ := 2 * k + D % 2
    have hba : b ≤ a' := by omega
    split_ifs at ht with hmod hcond hbd
    · obtain ⟨hac, hgcd⟩ := hcond
      have h4 : 4 * a' * ((b ^ 2 + D) / (4 * a')) = b ^ 2 + D :=
        Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hmod)
      simp only [List.mem_singleton] at ht
      subst ht
      exact mem_primitiveReducedForms_of_params hD hba hac h4 hgcd (Or.inl rfl)
    · obtain ⟨hac, hgcd⟩ := hcond
      have h4 : 4 * a' * ((b ^ 2 + D) / (4 * a')) = b ^ 2 + D :=
        Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hmod)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · exact mem_primitiveReducedForms_of_params hD hba hac h4 hgcd (Or.inr ⟨rfl, hbd⟩)
      · exact mem_primitiveReducedForms_of_params hD hba hac h4 hgcd (Or.inl rfl)
    · simp at ht
    · simp at ht

private lemma card_primitiveReducedForms_eq_of_triples {D M k : ℕ} (hD : D ≠ 0)
    (hM : D < 3 * (M + 1) ^ 2)
    (h : (primRedTriples D M).Nodup ∧ (primRedTriples D M).length = k) :
    #(primitiveReducedForms D) = k := by
  have hset : primitiveReducedForms D = ((primRedTriples D M).map tripleToForm).toFinset := by
    ext f
    rw [List.mem_toFinset, mem_primitiveReducedForms_iff_mem_map_primRedTriples hD hM]
  rw [hset, List.toFinset_card_of_nodup (h.1.map tripleToForm_injective), List.length_map, h.2]

/-- **Soundness of the eighteen class-number-two discriminants**: every `n` in
`PaperLib.NumberTheory.ClassFieldHecke.SmallClassNumber.classNumberTwoDiscriminants` has exactly
`2` primitive reduced binary quadratic forms of discriminant `-n`. -/
theorem card_primitiveReducedForms_eq_two_of_mem_classNumberTwoDiscriminants {n : ℕ}
    (hn : n ∈ classNumberTwoDiscriminants) : #(primitiveReducedForms n) = 2 := by
  rw [mem_classNumberTwoDiscriminants] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl <;>
    exact card_primitiveReducedForms_eq_of_triples (M := 12) (by decide) (by decide)
      (by decide +kernel)

/-- **Soundness of the sixteen class-number-three discriminants**: every `n` in
`PaperLib.NumberTheory.ClassFieldHecke.SmallClassNumber.classNumberThreeDiscriminants` has exactly
`3` primitive reduced binary quadratic forms of discriminant `-n`. -/
theorem card_primitiveReducedForms_eq_three_of_mem_classNumberThreeDiscriminants {n : ℕ}
    (hn : n ∈ classNumberThreeDiscriminants) : #(primitiveReducedForms n) = 3 := by
  rw [mem_classNumberThreeDiscriminants] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl <;>
    exact card_primitiveReducedForms_eq_of_triples (M := 17) (by decide) (by decide)
      (by decide +kernel)

private lemma classNumber_imagQuad_eq_card_primitiveReducedForms {d : ℕ} [NeZero d]
    (hsf : Squarefree d) :
    NumberField.classNumber (QuadraticAlgebra ℚ ((-d : ℤ) : ℚ) 0) =
      #(primitiveReducedForms (if d % 4 = 3 then d else 4 * d)) := by
  have hK : Module.finrank ℚ (QuadraticAlgebra ℚ ((-d : ℤ) : ℚ) 0) = 2 :=
    QuadraticAlgebra.finrank_eq_two _ _
  have hsfZ : Squarefree (-d : ℤ) := Int.squarefree_natAbs.mp (by simpa using hsf)
  split_ifs with h4
  · have hdiscr : NumberField.discr (QuadraticAlgebra ℚ ((-d : ℤ) : ℚ) 0) = (-d : ℤ) :=
      QuadraticAlgebra.discr_eq_of_mod_four_eq_one hsfZ (by omega)
    exact BinaryQuadraticForm.classNumber_eq_card_primitiveReducedForms_of_discr_eq hK hdiscr
  · have hdiscr : NumberField.discr (QuadraticAlgebra ℚ ((-d : ℤ) : ℚ) 0) =
        -((4 * d : ℕ) : ℤ) := by
      rw [QuadraticAlgebra.discr_eq_four_mul_of_mod_four_ne_one hsfZ (by omega)]
      push_cast
      ring
    exact BinaryQuadraticForm.classNumber_eq_card_primitiveReducedForms_of_discr_eq hK hdiscr

/-- **Soundness for the eighteen class-number-two radicands**: for every `d` in
`PaperLib.NumberTheory.ClassFieldHecke.SmallClassNumber.classNumberTwoRadicands`, the imaginary
quadratic field `ℚ(√(-d))` has class number `2`. -/
theorem classNumber_eq_two_of_mem_classNumberTwoRadicands {d : ℕ} [NeZero d]
    (hd : d ∈ classNumberTwoRadicands) :
    NumberField.classNumber (QuadraticAlgebra ℚ ((-d : ℤ) : ℚ) 0) = 2 := by
  rw [classNumber_imagQuad_eq_card_primitiveReducedForms
    (squarefree_of_mem_classNumberTwoRadicands hd)]
  exact card_primitiveReducedForms_eq_two_of_mem_classNumberTwoDiscriminants
    (imagQuad_absDiscr_mem_classNumberTwoDiscriminants_iff.mpr hd)

/-- **Soundness for the sixteen class-number-three radicands**: for every `d` in
`PaperLib.NumberTheory.ClassFieldHecke.SmallClassNumber.classNumberThreeRadicands`, the imaginary
quadratic field `ℚ(√(-d))` has class number `3`. -/
theorem classNumber_eq_three_of_mem_classNumberThreeRadicands {d : ℕ} [NeZero d]
    (hd : d ∈ classNumberThreeRadicands) :
    NumberField.classNumber (QuadraticAlgebra ℚ ((-d : ℤ) : ℚ) 0) = 3 := by
  rw [classNumber_imagQuad_eq_card_primitiveReducedForms
    (squarefree_of_mem_classNumberThreeRadicands hd)]
  exact card_primitiveReducedForms_eq_three_of_mem_classNumberThreeDiscriminants
    (imagQuad_absDiscr_mem_classNumberThreeDiscriminants_iff.mpr hd)

/-- **Hypothesis-sharpness counterexample for class number two (`Δ = 32`)**: `-32 = 2² · (-8)` is
a non-fundamental quadratic discriminant with `#(primitiveReducedForms 32) = 2` yet
`32 ∉ classNumberTwoDiscriminants`, showing that `Int.IsFundamentalDiscr (-Δ)` cannot be weakened
to `Int.IsQuadraticDiscr (-Δ)`. -/
theorem sharpness_classNumberTwo_thirty_two :
    Int.IsQuadraticDiscr (-(32 : ℕ) : ℤ) ∧
      ¬ Int.IsFundamentalDiscr (-(32 : ℕ) : ℤ) ∧
      #(primitiveReducedForms 32) = 2 ∧
      32 ∉ classNumberTwoDiscriminants :=
  ⟨Or.inl rfl, fun h ↦ (h.2.1 (-8) (by norm_num)).1 ⟨-2, by norm_num⟩,
    card_primitiveReducedForms_eq_of_triples (M := 4) (by decide) (by decide) (by decide +kernel),
    by simp⟩

/-- **Hypothesis-sharpness counterexample for class number three (`Δ = 44`)**: `-44 = 2² · (-11)`
is a non-fundamental quadratic discriminant with `#(primitiveReducedForms 44) = 3` yet
`44 ∉ classNumberThreeDiscriminants`, showing that `Int.IsFundamentalDiscr (-Δ)` cannot be
weakened to `Int.IsQuadraticDiscr (-Δ)`. -/
theorem sharpness_classNumberThree_forty_four :
    Int.IsQuadraticDiscr (-(44 : ℕ) : ℤ) ∧
      ¬ Int.IsFundamentalDiscr (-(44 : ℕ) : ℤ) ∧
      #(primitiveReducedForms 44) = 3 ∧
      44 ∉ classNumberThreeDiscriminants :=
  ⟨Or.inl rfl, fun h ↦ (h.2.1 (-11) (by norm_num)).2 (by norm_num),
    card_primitiveReducedForms_eq_of_triples (M := 4) (by decide) (by decide) (by decide +kernel),
    by simp⟩

/-- **Outside-list fundamental witness (`Δ = 56`)**: `-56 = 4 · (-14)` is a negative fundamental
discriminant outside both `classNumberTwoDiscriminants` and `classNumberThreeDiscriminants` with
`#(primitiveReducedForms 56) = 4`. -/
theorem sharpness_classNumberTwo_three_fifty_six :
    Int.IsFundamentalDiscr (-(56 : ℕ) : ℤ) ∧
      56 ∉ classNumberTwoDiscriminants ∧
      56 ∉ classNumberThreeDiscriminants ∧
      #(primitiveReducedForms 56) = 4 := by
  have hsf14 : Squarefree (14 : ℕ) :=
    squarefree_mul_primes (p := 2) (q := 7) (by norm_num) (by norm_num) (by decide)
  have hfund56 : Int.IsFundamentalDiscr (-(56 : ℕ) : ℤ) := by
    simpa using isFundamentalDiscr_neg_imagQuad_absDiscr hsf14
  exact ⟨hfund56, by simp, by simp,
    card_primitiveReducedForms_eq_of_triples (M := 4) (by decide) (by decide) (by decide +kernel)⟩

end StandardAxiomsFoundations

/-! ### Part 2: Canonical Missing-Pillar Megatheorem -/

section Megatheorems

/-- **Complete classification of imaginary quadratic fields of class number two and three**
(A. Baker, *Imaginary quadratic fields with class number 2*, Ann. of Math. **94** (1971), 139–152;
H. M. Stark, *On complex quadratic fields with class-number two*, Math. Comp. **29** (1975),
289–302; J. Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki
1983/84, Exp. 631, Astérisque **121–122** (1985), 309–323; S. Arno, M. L. Robinson, and
F. S. Wheeler, *Imaginary quadratic fields with small odd class number*, Acta Arith. **83** (1998),
295–330):
1. Every negative fundamental discriminant `-Δ` with `#(TauCeti.primitiveReducedForms Δ) = 2`
   satisfies `Δ` in
   `PaperLib.NumberTheory.ClassFieldHecke.SmallClassNumber.classNumberTwoDiscriminants`.
2. Every negative fundamental discriminant `-Δ` with `#(TauCeti.primitiveReducedForms Δ) = 3`
   satisfies `Δ` in
   `PaperLib.NumberTheory.ClassFieldHecke.SmallClassNumber.classNumberThreeDiscriminants`. -/
public megatheorem imagQuad_classNumber_two_and_three_complete :
  (∀ {Δ : ℕ}, Int.IsFundamentalDiscr (-(Δ : ℤ)) →
    #(TauCeti.primitiveReducedForms Δ) = 2 → Δ ∈ classNumberTwoDiscriminants) ∧
  (∀ {Δ : ℕ}, Int.IsFundamentalDiscr (-(Δ : ℤ)) →
    #(TauCeti.primitiveReducedForms Δ) = 3 → Δ ∈ classNumberThreeDiscriminants)

end Megatheorems

/-! ### Part 3: Corollaries of the Class Number Two and Three Classification -/

section Corollaries

/-- A negative fundamental discriminant `-Δ` has class number `2` if and only if `Δ` lies in
`PaperLib.NumberTheory.ClassFieldHecke.SmallClassNumber.classNumberTwoDiscriminants`. -/
@[megatheorem_corollary]
theorem card_primitiveReducedForms_eq_two_iff_of_isFundamentalDiscr {Δ : ℕ}
    (hfund : Int.IsFundamentalDiscr (-(Δ : ℤ))) :
    #(primitiveReducedForms Δ) = 2 ↔ Δ ∈ classNumberTwoDiscriminants :=
  ⟨imagQuad_classNumber_two_and_three_complete.1 hfund,
    card_primitiveReducedForms_eq_two_of_mem_classNumberTwoDiscriminants⟩

/-- A negative fundamental discriminant `-Δ` has class number `3` if and only if `Δ` lies in
`PaperLib.NumberTheory.ClassFieldHecke.SmallClassNumber.classNumberThreeDiscriminants`. -/
@[megatheorem_corollary]
theorem card_primitiveReducedForms_eq_three_iff_of_isFundamentalDiscr {Δ : ℕ}
    (hfund : Int.IsFundamentalDiscr (-(Δ : ℤ))) :
    #(primitiveReducedForms Δ) = 3 ↔ Δ ∈ classNumberThreeDiscriminants :=
  ⟨imagQuad_classNumber_two_and_three_complete.2 hfund,
    card_primitiveReducedForms_eq_three_of_mem_classNumberThreeDiscriminants⟩

/-- For a positive squarefree integer `d`, the imaginary quadratic field `ℚ(√(-d))` has class
number `2` if and only if `d` lies in
`PaperLib.NumberTheory.ClassFieldHecke.SmallClassNumber.classNumberTwoRadicands`. -/
@[megatheorem_corollary]
theorem classNumber_imagQuad_eq_two_iff {d : ℕ} [NeZero d] (hsf : Squarefree d) :
    NumberField.classNumber (QuadraticAlgebra ℚ ((-d : ℤ) : ℚ) 0) = 2 ↔
      d ∈ classNumberTwoRadicands := by
  rw [classNumber_imagQuad_eq_card_primitiveReducedForms hsf,
    card_primitiveReducedForms_eq_two_iff_of_isFundamentalDiscr
      (isFundamentalDiscr_neg_imagQuad_absDiscr hsf),
    imagQuad_absDiscr_mem_classNumberTwoDiscriminants_iff]

/-- For a positive squarefree integer `d`, the imaginary quadratic field `ℚ(√(-d))` has class
number `3` if and only if `d` lies in
`PaperLib.NumberTheory.ClassFieldHecke.SmallClassNumber.classNumberThreeRadicands`. -/
@[megatheorem_corollary]
theorem classNumber_imagQuad_eq_three_iff {d : ℕ} [NeZero d] (hsf : Squarefree d) :
    NumberField.classNumber (QuadraticAlgebra ℚ ((-d : ℤ) : ℚ) 0) = 3 ↔
      d ∈ classNumberThreeRadicands := by
  rw [classNumber_imagQuad_eq_card_primitiveReducedForms hsf,
    card_primitiveReducedForms_eq_three_iff_of_isFundamentalDiscr
      (isFundamentalDiscr_neg_imagQuad_absDiscr hsf),
    imagQuad_absDiscr_mem_classNumberThreeDiscriminants_iff]

private lemma classNumber_eq_card_primitiveReducedForms_and_isFundamentalDiscr.{u}
    (K : Type u) [Field K] [NumberField K] [NumberField.IsTotallyComplex K]
    (hK : Module.finrank ℚ K = 2) :
    NumberField.classNumber K = #(primitiveReducedForms (NumberField.discr K).natAbs) ∧
      Int.IsFundamentalDiscr (-((NumberField.discr K).natAbs : ℤ)) := by
  have hcmplx := NumberField.InfinitePlace.nrComplexPlaces_eq_one_of_finrank_eq_two hK
  have hnotpos : ¬ 0 < NumberField.discr K := by
    rw [← NumberField.InfinitePlace.even_nrComplexPlaces_iff_zero_lt_discr, hcmplx]
    decide
  have hneg : NumberField.discr K < 0 :=
    lt_of_le_of_ne (not_lt.mp hnotpos) (NumberField.discr_ne_zero K)
  have hdiscr : NumberField.discr K = -((NumberField.discr K).natAbs : ℤ) := by
    have := Int.abs_eq_natAbs (NumberField.discr K)
    have habs : |NumberField.discr K| = -NumberField.discr K := abs_of_neg hneg
    omega
  have : Algebra.IsQuadraticExtension ℚ K := ⟨hK⟩
  exact ⟨BinaryQuadraticForm.classNumber_eq_card_primitiveReducedForms_of_discr_eq hK hdiscr,
    hdiscr ▸ NumberField.QuadraticField.isFundamentalDiscr_discr K⟩

/-- An arbitrary imaginary quadratic number field `K` has class number `2` if and only if
`(NumberField.discr K).natAbs` lies in
`PaperLib.NumberTheory.ClassFieldHecke.SmallClassNumber.classNumberTwoDiscriminants`. -/
@[megatheorem_corollary]
theorem NumberField.classNumber_eq_two_iff_of_isTotallyComplex.{u}
    (K : Type u) [Field K] [NumberField K] [NumberField.IsTotallyComplex K]
    (hK : Module.finrank ℚ K = 2) :
    NumberField.classNumber K = 2 ↔
      (NumberField.discr K).natAbs ∈ classNumberTwoDiscriminants := by
  obtain ⟨hcl, hfund⟩ := classNumber_eq_card_primitiveReducedForms_and_isFundamentalDiscr K hK
  rw [hcl, card_primitiveReducedForms_eq_two_iff_of_isFundamentalDiscr hfund]

/-- An arbitrary imaginary quadratic number field `K` has class number `3` if and only if
`(NumberField.discr K).natAbs` lies in
`PaperLib.NumberTheory.ClassFieldHecke.SmallClassNumber.classNumberThreeDiscriminants`. -/
@[megatheorem_corollary]
theorem NumberField.classNumber_eq_three_iff_of_isTotallyComplex.{u}
    (K : Type u) [Field K] [NumberField K] [NumberField.IsTotallyComplex K]
    (hK : Module.finrank ℚ K = 2) :
    NumberField.classNumber K = 3 ↔
      (NumberField.discr K).natAbs ∈ classNumberThreeDiscriminants := by
  obtain ⟨hcl, hfund⟩ := classNumber_eq_card_primitiveReducedForms_and_isFundamentalDiscr K hK
  rw [hcl, card_primitiveReducedForms_eq_three_iff_of_isFundamentalDiscr hfund]

end Corollaries

end PaperLib.NumberTheory.ClassFieldHecke.SmallClassNumber
