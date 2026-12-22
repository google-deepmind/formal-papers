module

public import PaperLib.Combinatorics.HadamardMatrix.GoethalsSeidel
public import PaperLib.Combinatorics.HadamardMatrix.Paley
public import Mathlib.Algebra.Field.ZMod

import Mathlib.Tactic.IntervalCases
import TauCeti.FieldTheory.Finite.EulerCriterion

/-!
# Supplementary Difference Sets, Szekeres Hadamard Matrices, and Quartic Cyclotomy

This module develops Type-$1$ incidence matrices of finite group subsets, the Wallis–Whiteman /
Szekeres supplementary difference set (SDS) bordered Hadamard construction on `Bool × OnePoint G`,
quartic cyclotomic cosets in finite fields of order $q \equiv 5 \pmod{8}$, and Szekeres's (1969)
$2$-$\{q;\, (q-1)/2;\, (q-3)/2\}$ supplementary difference family theorem yielding Hadamard
matrices of order $2(q + 1)$ under standard Lean axioms:

1. **Type-$1$ incidence matrices (`Finset.typeOneMatrix`)**: the $(1, -1)$ incidence matrix
   `typeOneMatrix D i j = if j - i ∈ D then 1 else -1`, its negation relation
   `typeOneMatrix D = -gsIncidenceMatrix D`, `±1` entry property, commutativity over finite
   abelian groups, and autocorrelation identities `typeOneMatrix_mul_transpose_apply` and
   `typeOneMatrix_mul_transpose_eq_ite`.
2. **SDS Hadamard construction (`Matrix.sdsHadamardMatrix`)**: the bordered block matrix on
   `Bool × OnePoint G`, full entrywise `@[simp, grind =]` API, pair-difference-family bridge
   `Finset.isSuppDifferenceFamily_pair_iff`, and Hadamard theorems
   `Matrix.isHadamard_sdsHadamardMatrix` and
   `Finset.IsSuppDifferenceFamily.isHadamard_sdsHadamardMatrix` for `2 * (2 * m + 2)` (including
   $m = 0$).
3. **Quartic cyclotomic cosets and Szekeres (1969) SDS theorem (`FiniteField.quarticCoset`)**:
   partition of $F^\times$ into four cosets of size $(q - 1)/4$ when $q \equiv 5 \pmod{8}$,
   multiplicative coset action, negation shift $-C_i = C_{i+2}$, Euler's quartic criterion, square
   characterization `C_0 ∪ C_2`, Szekeres's SDS theorem
   `FiniteField.isSuppDifferenceFamily_quarticCoset_union`, and the resulting Hadamard matrix
   `FiniteField.isHadamard_sdsHadamardMatrix_quarticCoset`.
4. **Base-case and sharpness witnesses**: order-$4$ empty witness on `ZMod 1` ($m = 0$),
   order-$12$ Szekeres witness on `ZMod 5` with `ω = 2`, and a negative sharpness witness on
   `ZMod 5` where blocks of size $2$ violate the SDS condition and fail `Matrix.IsHadamard`.

## Main declarations

- `Finset.typeOneMatrix`, `Finset.typeOneMatrix_def`, `Finset.typeOneMatrix_apply`,
  `Finset.typeOneMatrix_eq_neg_gsIncidenceMatrix`, `Finset.isPmOne_typeOneMatrix`,
  `Finset.typeOneMatrix_commute`, `Finset.typeOneMatrix_mul_transpose_apply`,
  `Finset.typeOneMatrix_mul_transpose_eq_ite`, `Finset.isSuppDifferenceFamily_pair_iff`: Type-$1$
  group-developed incidence matrices and pair SDS bridge.
- `Matrix.sdsHadamardMatrix`, `Matrix.sdsHadamardMatrix_def`, `Matrix.isPmOne_sdsHadamardMatrix`,
  `Matrix.isHadamard_sdsHadamardMatrix`,
  `Finset.IsSuppDifferenceFamily.isHadamard_sdsHadamardMatrix`:
  the Szekeres/SDS bordered Hadamard construction and sufficiency theorem.
- `FiniteField.quarticCoset`, `FiniteField.quarticCoset_def`, `FiniteField.mem_quarticCoset_iff`,
  `FiniteField.zero_notMem_quarticCoset`, `FiniteField.card_quarticCoset`,
  `FiniteField.disjoint_quarticCoset`, `FiniteField.biUnion_quarticCoset`,
  `FiniteField.mul_quarticCoset_eq`, `FiniteField.neg_one_mem_quarticCoset_two`,
  `FiniteField.neg_mem_quarticCoset_iff`, `FiniteField.mem_quarticCoset_iff_pow_eq_one`,
  `FiniteField.quarticCoset_zero_eq_filter_pow`, `FiniteField.quarticCoset_two_eq_filter_pow`,
  `FiniteField.isSquare_iff_mem_quarticCoset_zero_or_two`,
  `FiniteField.isSuppDifferenceFamily_quarticCoset_union`,
  `FiniteField.isHadamard_sdsHadamardMatrix_quarticCoset`: quartic cyclotomic cosets and
  Szekeres's (1969) SDS and Hadamard construction for $q \equiv 5 \pmod{8}$.
- `Matrix.isHadamard_sdsHadamardMatrix_empty_zmod_one`,
  `FiniteField.isHadamard_sdsHadamardMatrix_zmod_five`,
  `Matrix.not_isHadamard_sdsHadamardMatrix_non_sds`: order-$4$, order-$12$, and negative sharpness
  witnesses.

## References

* Makoto Araya, Masaaki Harada, Koji Momihara, *Hadamard matrices related to a certain series of
  ternary self-dual codes*, arXiv:2205.15498 (2022) (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators Matrix OnePoint

/-! ### 1. Type-1 Incidence Matrices and Pairwise Difference Families -/

namespace Finset

section TypeOneMatrix

variable {G : Type*} [AddGroup G] [DecidableEq G]

/-- The Type-$1$ `(1, -1)` group-developed incidence matrix of `D : Finset G`, with entry
`(i, j)` equal to `1` if `j - i ∈ D` and `-1` otherwise. -/
@[expose]
def typeOneMatrix (D : Finset G) : Matrix G G ℤ :=
  Matrix.of fun i j ↦ if j - i ∈ D then (1 : ℤ) else -1

/-- Definitional unfolding of `Finset.typeOneMatrix`. -/
theorem typeOneMatrix_def (D : Finset G) :
    typeOneMatrix D = Matrix.of fun i j ↦ if j - i ∈ D then (1 : ℤ) else -1 := rfl

/-- Entrywise evaluation of `Finset.typeOneMatrix`. -/
@[simp, grind =]
theorem typeOneMatrix_apply (D : Finset G) (i j : G) :
    typeOneMatrix D i j = if j - i ∈ D then 1 else -1 := rfl

/-- `Finset.typeOneMatrix D` is the entrywise negation of `Finset.gsIncidenceMatrix D`. -/
theorem typeOneMatrix_eq_neg_gsIncidenceMatrix (D : Finset G) :
    typeOneMatrix D = -gsIncidenceMatrix D := by
  ext i j
  simp only [typeOneMatrix_apply, Matrix.neg_apply, gsIncidenceMatrix_apply]
  split_ifs <;> ring

/-- Every `Finset.typeOneMatrix D` is a `±1`-matrix. -/
theorem isPmOne_typeOneMatrix (D : Finset G) : (typeOneMatrix D).IsPmOne := by
  rw [typeOneMatrix_eq_neg_gsIncidenceMatrix]
  exact (isPmOne_gsIncidenceMatrix D).neg

end TypeOneMatrix

section TypeOneAbelian

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- Over a finite abelian group `G`, Type-$1$ incidence matrices pairwise commute. -/
theorem typeOneMatrix_commute (D₁ D₂ : Finset G) :
    Commute (typeOneMatrix D₁) (typeOneMatrix D₂) := by
  rw [typeOneMatrix_eq_neg_gsIncidenceMatrix, typeOneMatrix_eq_neg_gsIncidenceMatrix]
  exact (gsIncidenceMatrix_commute D₁ D₂).neg_left.neg_right

/-- Autocorrelation identity for `Finset.typeOneMatrix D`:
`(typeOneMatrix D * (typeOneMatrix D)ᵀ) x y = card G - 4 * #D + 4 * addDiffCount D D (y - x)`. -/
theorem typeOneMatrix_mul_transpose_apply (D : Finset G) (x y : G) :
    (typeOneMatrix D * (typeOneMatrix D)ᵀ) x y =
      (Fintype.card G : ℤ) - 4 * (#D : ℤ) + 4 * (addDiffCount D D (y - x) : ℤ) := by
  rw [typeOneMatrix_eq_neg_gsIncidenceMatrix, Matrix.transpose_neg, neg_mul_neg]
  exact gsIncidenceMatrix_mul_transpose_apply D x y

/-- Entrywise split form of the autocorrelation identity for `Finset.typeOneMatrix D`. -/
theorem typeOneMatrix_mul_transpose_eq_ite (D : Finset G) (x y : G) :
    (typeOneMatrix D * (typeOneMatrix D)ᵀ) x y =
      if x = y then (Fintype.card G : ℤ)
      else (Fintype.card G : ℤ) - 4 * (#D : ℤ) + 4 * (addDiffCount D D (y - x) : ℤ) := by
  rw [typeOneMatrix_eq_neg_gsIncidenceMatrix, Matrix.transpose_neg, neg_mul_neg]
  exact gsIncidenceMatrix_mul_transpose_eq_ite D x y

private lemma sum_typeOneMatrix_row (D : Finset G) (x : G) :
    ∑ y : G, typeOneMatrix D x y = 2 * (#D : ℤ) - (Fintype.card G : ℤ) := by
  have hind : ∀ y : G, typeOneMatrix D x y = 2 * (if y - x ∈ D then (1 : ℤ) else 0) - 1 := by
    intro y
    rw [typeOneMatrix_apply]
    split_ifs <;> ring
  simp_rw [hind, sum_sub_distrib, ← mul_sum, sum_boole, sum_const, card_univ, nsmul_one]
  have hbij : #((univ : Finset G).filter fun y ↦ y - x ∈ D) = #D := by
    refine card_bij (fun y _ ↦ y - x) ?_ ?_ ?_
    · intro y hy
      exact (mem_filter.mp hy).2
    · intro y₁ _ y₂ _ h
      exact sub_left_inj.mp h
    · intro d hd
      exact ⟨d + x, mem_filter.mpr ⟨mem_univ _, by simpa using hd⟩, add_sub_cancel_right d x⟩
  rw [hbij]

private lemma sum_typeOneMatrix_col (D : Finset G) (y : G) :
    ∑ x : G, typeOneMatrix D x y = 2 * (#D : ℤ) - (Fintype.card G : ℤ) := by
  have hind : ∀ x : G, typeOneMatrix D x y = 2 * (if y - x ∈ D then (1 : ℤ) else 0) - 1 := by
    intro x
    rw [typeOneMatrix_apply]
    split_ifs <;> ring
  simp_rw [hind, sum_sub_distrib, ← mul_sum, sum_boole, sum_const, card_univ, nsmul_one]
  have hbij : #((univ : Finset G).filter fun x ↦ y - x ∈ D) = #D := by
    refine card_bij (fun x _ ↦ y - x) ?_ ?_ ?_
    · intro x hx
      exact (mem_filter.mp hx).2
    · intro x₁ _ x₂ _ h
      exact sub_right_inj.mp h
    · intro d hd
      refine ⟨y - d, mem_filter.mpr ⟨mem_univ _, ?_⟩, sub_sub_cancel y d⟩
      simpa [sub_sub_cancel] using hd
  rw [hbij]

private lemma typeOneMatrix_transpose_mul_eq_mul_transpose (D : Finset G) :
    (typeOneMatrix D)ᵀ * typeOneMatrix D = typeOneMatrix D * (typeOneMatrix D)ᵀ := by
  ext x y
  simp only [Matrix.mul_apply, Matrix.transpose_apply, typeOneMatrix_apply]
  refine Fintype.sum_equiv (Equiv.subLeft (x + y)) _ _ fun z ↦ ?_
  simp only [Equiv.subLeft_apply]
  rw [show x + y - z - x = y - z by abel, show x + y - z - y = x - z by abel, mul_comm]

end TypeOneAbelian

/-- Characterization of a two-block supplementary difference family on `Fin 2`. -/
theorem isSuppDifferenceFamily_pair_iff {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G]
    {v k lam : ℕ} {D₁ D₂ : Finset G} :
    IsSuppDifferenceFamily v (fun _ : Fin 2 ↦ k) lam ![D₁, D₂] ↔
      Fintype.card G = v ∧ #D₁ = k ∧ #D₂ = k ∧
        ∀ g : G, g ≠ 0 → addDiffCount D₁ D₁ g + addDiffCount D₂ D₂ g = lam := by
  simp only [isSuppDifferenceFamily_iff, Fin.forall_fin_two, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  tauto

end Finset

/-! ### 2. The Supplementary Difference Set Hadamard Construction -/

namespace Matrix

section SDSMatrix

variable {G : Type*} [AddGroup G] [DecidableEq G]

/-- The Wallis–Whiteman / Szekeres bordered `±1`-matrix on `Bool × OnePoint G` built from
subsets `D₁, D₂ : Finset G` via `M₁ = Finset.typeOneMatrix D₁` and `M₂ = Finset.typeOneMatrix D₂`:
```
( 1    1    1_v  -1_v )
(-1    1   -1_v  -1_v )
(-1^T  1^T -M₁   -M₂  )
( 1^T  1^T  M₂ᵀ  -M₁ᵀ )
```
where `(false, ∞)` and `(true, ∞)` index the two border rows/columns and `(false, x)`, `(true, x)`
for `x : G` index the two group blocks. -/
@[expose]
def sdsHadamardMatrix (D₁ D₂ : Finset G) :
    Matrix (Bool × OnePoint G) (Bool × OnePoint G) ℤ :=
  Matrix.of fun (b₁, p) (b₂, q) ↦
    match b₁, p, b₂, q with
    | false, ∞, false, ∞ => 1
    | false, ∞, true, ∞ => 1
    | true, ∞, false, ∞ => -1
    | true, ∞, true, ∞ => 1
    | false, ∞, false, (_ : G) => 1
    | false, ∞, true, (_ : G) => -1
    | true, ∞, false, (_ : G) => -1
    | true, ∞, true, (_ : G) => -1
    | false, (_ : G), false, ∞ => -1
    | false, (_ : G), true, ∞ => 1
    | true, (_ : G), false, ∞ => 1
    | true, (_ : G), true, ∞ => 1
    | false, (x : G), false, (y : G) => -Finset.typeOneMatrix D₁ x y
    | false, (x : G), true, (y : G) => -Finset.typeOneMatrix D₂ x y
    | true, (x : G), false, (y : G) => (Finset.typeOneMatrix D₂)ᵀ x y
    | true, (x : G), true, (y : G) => -(Finset.typeOneMatrix D₁)ᵀ x y

/-- Definitional unfolding of `Matrix.sdsHadamardMatrix`. -/
theorem sdsHadamardMatrix_def (D₁ D₂ : Finset G) :
    sdsHadamardMatrix D₁ D₂ = Matrix.of fun (b₁, p) (b₂, q) ↦
      match b₁, p, b₂, q with
      | false, ∞, false, ∞ => 1
      | false, ∞, true, ∞ => 1
      | true, ∞, false, ∞ => -1
      | true, ∞, true, ∞ => 1
      | false, ∞, false, (_ : G) => 1
      | false, ∞, true, (_ : G) => -1
      | true, ∞, false, (_ : G) => -1
      | true, ∞, true, (_ : G) => -1
      | false, (_ : G), false, ∞ => -1
      | false, (_ : G), true, ∞ => 1
      | true, (_ : G), false, ∞ => 1
      | true, (_ : G), true, ∞ => 1
      | false, (x : G), false, (y : G) => -Finset.typeOneMatrix D₁ x y
      | false, (x : G), true, (y : G) => -Finset.typeOneMatrix D₂ x y
      | true, (x : G), false, (y : G) => (Finset.typeOneMatrix D₂)ᵀ x y
      | true, (x : G), true, (y : G) => -(Finset.typeOneMatrix D₁)ᵀ x y := rfl

@[simp, grind =]
theorem sdsHadamardMatrix_false_infty_false_infty (D₁ D₂ : Finset G) :
    sdsHadamardMatrix D₁ D₂ (false, ∞) (false, ∞) = 1 := rfl

@[simp, grind =]
theorem sdsHadamardMatrix_false_infty_true_infty (D₁ D₂ : Finset G) :
    sdsHadamardMatrix D₁ D₂ (false, ∞) (true, ∞) = 1 := rfl

@[simp, grind =]
theorem sdsHadamardMatrix_true_infty_false_infty (D₁ D₂ : Finset G) :
    sdsHadamardMatrix D₁ D₂ (true, ∞) (false, ∞) = -1 := rfl

@[simp, grind =]
theorem sdsHadamardMatrix_true_infty_true_infty (D₁ D₂ : Finset G) :
    sdsHadamardMatrix D₁ D₂ (true, ∞) (true, ∞) = 1 := rfl

@[simp, grind =]
theorem sdsHadamardMatrix_false_infty_false_coe (D₁ D₂ : Finset G) (y : G) :
    sdsHadamardMatrix D₁ D₂ (false, ∞) (false, (y : OnePoint G)) = 1 := rfl

@[simp, grind =]
theorem sdsHadamardMatrix_false_infty_true_coe (D₁ D₂ : Finset G) (y : G) :
    sdsHadamardMatrix D₁ D₂ (false, ∞) (true, (y : OnePoint G)) = -1 := rfl

@[simp, grind =]
theorem sdsHadamardMatrix_true_infty_false_coe (D₁ D₂ : Finset G) (y : G) :
    sdsHadamardMatrix D₁ D₂ (true, ∞) (false, (y : OnePoint G)) = -1 := rfl

@[simp, grind =]
theorem sdsHadamardMatrix_true_infty_true_coe (D₁ D₂ : Finset G) (y : G) :
    sdsHadamardMatrix D₁ D₂ (true, ∞) (true, (y : OnePoint G)) = -1 := rfl

@[simp, grind =]
theorem sdsHadamardMatrix_false_coe_false_infty (D₁ D₂ : Finset G) (x : G) :
    sdsHadamardMatrix D₁ D₂ (false, (x : OnePoint G)) (false, ∞) = -1 := rfl

@[simp, grind =]
theorem sdsHadamardMatrix_false_coe_true_infty (D₁ D₂ : Finset G) (x : G) :
    sdsHadamardMatrix D₁ D₂ (false, (x : OnePoint G)) (true, ∞) = 1 := rfl

@[simp, grind =]
theorem sdsHadamardMatrix_true_coe_false_infty (D₁ D₂ : Finset G) (x : G) :
    sdsHadamardMatrix D₁ D₂ (true, (x : OnePoint G)) (false, ∞) = 1 := rfl

@[simp, grind =]
theorem sdsHadamardMatrix_true_coe_true_infty (D₁ D₂ : Finset G) (x : G) :
    sdsHadamardMatrix D₁ D₂ (true, (x : OnePoint G)) (true, ∞) = 1 := rfl

@[simp, grind =]
theorem sdsHadamardMatrix_false_coe_false_coe (D₁ D₂ : Finset G) (x y : G) :
    sdsHadamardMatrix D₁ D₂ (false, (x : OnePoint G)) (false, (y : OnePoint G)) =
      -Finset.typeOneMatrix D₁ x y := rfl

@[simp, grind =]
theorem sdsHadamardMatrix_false_coe_true_coe (D₁ D₂ : Finset G) (x y : G) :
    sdsHadamardMatrix D₁ D₂ (false, (x : OnePoint G)) (true, (y : OnePoint G)) =
      -Finset.typeOneMatrix D₂ x y := rfl

@[simp, grind =]
theorem sdsHadamardMatrix_true_coe_false_coe (D₁ D₂ : Finset G) (x y : G) :
    sdsHadamardMatrix D₁ D₂ (true, (x : OnePoint G)) (false, (y : OnePoint G)) =
      (Finset.typeOneMatrix D₂)ᵀ x y := rfl

@[simp, grind =]
theorem sdsHadamardMatrix_true_coe_true_coe (D₁ D₂ : Finset G) (x y : G) :
    sdsHadamardMatrix D₁ D₂ (true, (x : OnePoint G)) (true, (y : OnePoint G)) =
      -(Finset.typeOneMatrix D₁)ᵀ x y := rfl

/-- Every entry of `Matrix.sdsHadamardMatrix D₁ D₂` is `1` or `-1`. -/
theorem isPmOne_sdsHadamardMatrix (D₁ D₂ : Finset G) :
    (sdsHadamardMatrix D₁ D₂).IsPmOne := by
  rintro ⟨b₁, p⟩ ⟨b₂, q⟩
  cases p using OnePoint.rec <;> cases q using OnePoint.rec <;> cases b₁ <;> cases b₂
  all_goals
    first
    | (simp; done)
    | (rw [sdsHadamardMatrix_false_coe_false_coe];
        exact (Finset.isPmOne_typeOneMatrix D₁).neg _ _)
    | (rw [sdsHadamardMatrix_false_coe_true_coe];
        exact (Finset.isPmOne_typeOneMatrix D₂).neg _ _)
    | (rw [sdsHadamardMatrix_true_coe_false_coe, Matrix.transpose_apply];
        exact Finset.isPmOne_typeOneMatrix D₂ _ _)
    | (rw [sdsHadamardMatrix_true_coe_true_coe, Matrix.transpose_apply];
        exact (Finset.isPmOne_typeOneMatrix D₁).neg _ _)

end SDSMatrix

private lemma sdsHadamardMatrix_mul_transpose_false_coe_false_coe {G : Type*} [AddGroup G]
    [Fintype G] [DecidableEq G] (D₁ D₂ : Finset G) (x y : G) :
    (sdsHadamardMatrix D₁ D₂ * (sdsHadamardMatrix D₁ D₂)ᵀ)
        (false, (x : OnePoint G)) (false, (y : OnePoint G)) =
      2 + (Finset.typeOneMatrix D₁ * (Finset.typeOneMatrix D₁)ᵀ) x y +
        (Finset.typeOneMatrix D₂ * (Finset.typeOneMatrix D₂)ᵀ) x y := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [Matrix.transpose_apply, OnePoint.sum_onePoint,
    sdsHadamardMatrix_false_coe_false_infty, sdsHadamardMatrix_false_coe_true_infty,
    sdsHadamardMatrix_false_coe_false_coe, sdsHadamardMatrix_false_coe_true_coe,
    neg_mul_neg, mul_one]
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  ring

private lemma sdsHadamardMatrix_mul_transpose_false_coe_true_coe {G : Type*} [AddCommGroup G]
    [Fintype G] [DecidableEq G] (D₁ D₂ : Finset G) (x y : G) :
    (sdsHadamardMatrix D₁ D₂ * (sdsHadamardMatrix D₁ D₂)ᵀ)
        (false, (x : OnePoint G)) (true, (y : OnePoint G)) = 0 := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [Matrix.transpose_apply, OnePoint.sum_onePoint,
    sdsHadamardMatrix_false_coe_false_infty, sdsHadamardMatrix_true_coe_false_infty,
    sdsHadamardMatrix_false_coe_true_infty, sdsHadamardMatrix_true_coe_true_infty,
    sdsHadamardMatrix_false_coe_false_coe, sdsHadamardMatrix_true_coe_false_coe,
    sdsHadamardMatrix_false_coe_true_coe, sdsHadamardMatrix_true_coe_true_coe,
    neg_mul_neg]
  simp only [neg_mul, Finset.sum_neg_distrib]
  have hcomm : (Finset.typeOneMatrix D₂ * Finset.typeOneMatrix D₁) x y =
      (Finset.typeOneMatrix D₁ * Finset.typeOneMatrix D₂) x y := by
    rw [(Finset.typeOneMatrix_commute D₁ D₂).eq]
  simp only [Matrix.mul_apply] at hcomm
  rw [hcomm]
  ring

/-- **SDS Hadamard Theorem**: if `G` is a finite abelian group of odd order `2 * m + 1` and
`D₁, D₂ ⊆ G` each have cardinality `m` with `addDiffCount D₁ D₁ g + addDiffCount D₂ D₂ g = m - 1`
for every nonzero `g ∈ G`, then `Matrix.sdsHadamardMatrix D₁ D₂` is a Hadamard matrix of order
`2 * (2 * m + 2)`. -/
theorem isHadamard_sdsHadamardMatrix {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {m : ℕ} {D₁ D₂ : Finset G} (hG : Fintype.card G = 2 * m + 1) (hD₁ : D₁.card = m)
    (hD₂ : D₂.card = m)
    (hdiff : ∀ g : G, g ≠ 0 →
      Finset.addDiffCount D₁ D₁ g + Finset.addDiffCount D₂ D₂ g = m - 1) :
    (sdsHadamardMatrix D₁ D₂).IsHadamard := by
  rw [isHadamard_int_iff_isPmOne]
  refine ⟨isPmOne_sdsHadamardMatrix D₁ D₂, ?_⟩
  have hrow1 : ∀ x : G, ∑ z : G, Finset.typeOneMatrix D₁ x z = -1 := fun x ↦ by
    rw [Finset.sum_typeOneMatrix_row, hD₁, hG]; omega
  have hrow2 : ∀ x : G, ∑ z : G, Finset.typeOneMatrix D₂ x z = -1 := fun x ↦ by
    rw [Finset.sum_typeOneMatrix_row, hD₂, hG]; omega
  have hcol1 : ∀ y : G, ∑ z : G, Finset.typeOneMatrix D₁ z y = -1 := fun y ↦ by
    rw [Finset.sum_typeOneMatrix_col, hD₁, hG]; omega
  have hcol2 : ∀ y : G, ∑ z : G, Finset.typeOneMatrix D₂ z y = -1 := fun y ↦ by
    rw [Finset.sum_typeOneMatrix_col, hD₂, hG]; omega
  have hgram : ∀ x y : G,
      (Finset.typeOneMatrix D₁ * (Finset.typeOneMatrix D₁)ᵀ) x y +
        (Finset.typeOneMatrix D₂ * (Finset.typeOneMatrix D₂)ᵀ) x y =
      if x = y then 4 * (m : ℤ) + 2 else -2 := by
    intro x y
    rw [Finset.typeOneMatrix_mul_transpose_eq_ite, Finset.typeOneMatrix_mul_transpose_eq_ite]
    split_ifs with hxy
    · rw [hG]; omega
    · have hmpos : 1 ≤ m := by
        by_contra hm0
        have hm' : m = 0 := by omega
        rw [hm'] at hG
        have hsub : Subsingleton G := Fintype.card_le_one_iff_subsingleton.mp (by omega)
        exact hxy (Subsingleton.elim x y)
      have hd : (Finset.addDiffCount D₁ D₁ (y - x) : ℤ) +
          (Finset.addDiffCount D₂ D₂ (y - x) : ℤ) = (m : ℤ) - 1 := by
        have := hdiff (y - x) (sub_ne_zero.mpr (Ne.symm hxy))
        omega
      rw [hG, hD₁, hD₂]
      omega
  have hsymm : ∀ u v : Bool × OnePoint G,
      (sdsHadamardMatrix D₁ D₂ * (sdsHadamardMatrix D₁ D₂)ᵀ) u v =
        (sdsHadamardMatrix D₁ D₂ * (sdsHadamardMatrix D₁ D₂)ᵀ) v u := by
    intro u v
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    exact Finset.sum_congr rfl fun r _ ↦ mul_comm _ _
  have hcard : (Fintype.card (Bool × OnePoint G) : ℤ) = 4 * (m : ℤ) + 4 := by
    rw [Fintype.card_prod, Fintype.card_bool, OnePoint.card_onePoint, hG]; omega
  have hinfty_coe : ∀ (b₁ b₂ : Bool) (y : G),
      (sdsHadamardMatrix D₁ D₂ * (sdsHadamardMatrix D₁ D₂)ᵀ) (b₁, ∞) (b₂, (y : OnePoint G)) =
        0 := by
    intro b₁ b₂ y
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [Matrix.transpose_apply, OnePoint.sum_onePoint]
    cases b₁ <;> cases b₂
    · simp only [sdsHadamardMatrix_false_infty_false_infty,
        sdsHadamardMatrix_false_coe_false_infty, sdsHadamardMatrix_false_infty_false_coe,
        sdsHadamardMatrix_false_coe_false_coe, sdsHadamardMatrix_false_infty_true_infty,
        sdsHadamardMatrix_false_coe_true_infty, sdsHadamardMatrix_false_infty_true_coe,
        sdsHadamardMatrix_false_coe_true_coe, neg_mul_neg, one_mul, Finset.sum_neg_distrib,
        hrow1 y, hrow2 y]
      ring
    · simp only [sdsHadamardMatrix_false_infty_false_infty,
        sdsHadamardMatrix_true_coe_false_infty, sdsHadamardMatrix_false_infty_false_coe,
        sdsHadamardMatrix_true_coe_false_coe, sdsHadamardMatrix_false_infty_true_infty,
        sdsHadamardMatrix_true_coe_true_infty, sdsHadamardMatrix_false_infty_true_coe,
        sdsHadamardMatrix_true_coe_true_coe, Matrix.transpose_apply, neg_mul_neg, one_mul,
        hcol1 y, hcol2 y]
      ring
    · simp only [sdsHadamardMatrix_true_infty_false_infty,
        sdsHadamardMatrix_false_coe_false_infty, sdsHadamardMatrix_true_infty_false_coe,
        sdsHadamardMatrix_false_coe_false_coe, sdsHadamardMatrix_true_infty_true_infty,
        sdsHadamardMatrix_false_coe_true_infty, sdsHadamardMatrix_true_infty_true_coe,
        sdsHadamardMatrix_false_coe_true_coe, neg_mul_neg, one_mul, hrow1 y, hrow2 y]
      ring
    · simp only [sdsHadamardMatrix_true_infty_false_infty,
        sdsHadamardMatrix_true_coe_false_infty, sdsHadamardMatrix_true_infty_false_coe,
        sdsHadamardMatrix_true_coe_false_coe, sdsHadamardMatrix_true_infty_true_infty,
        sdsHadamardMatrix_true_coe_true_infty, sdsHadamardMatrix_true_infty_true_coe,
        sdsHadamardMatrix_true_coe_true_coe, Matrix.transpose_apply, neg_mul,
        one_mul, Finset.sum_neg_distrib, hcol1 y, hcol2 y]
      ring
  ext ⟨b₁, p⟩ ⟨b₂, q⟩
  cases p using OnePoint.rec <;> cases q using OnePoint.rec
  · rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [Matrix.transpose_apply, OnePoint.sum_onePoint, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, hcard]
    cases b₁ <;> cases b₂ <;> simp [hG] <;> omega
  · rename_i y
    simp [hinfty_coe, Matrix.smul_apply]
  · rename_i x
    rw [hsymm, hinfty_coe]
    simp [Matrix.smul_apply]
  · rename_i x y
    simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, hcard, Prod.mk.injEq,
      OnePoint.coe_eq_coe]
    cases b₁ <;> cases b₂
    · rw [sdsHadamardMatrix_mul_transpose_false_coe_false_coe, add_assoc, hgram x y]
      simp only [true_and]
      split_ifs <;> omega
    · simp only [Bool.false_eq_true, false_and, ↓reduceIte, mul_zero,
        sdsHadamardMatrix_mul_transpose_false_coe_true_coe]
    · simp only [Bool.true_eq_false, false_and, ↓reduceIte, mul_zero]
      rw [hsymm, sdsHadamardMatrix_mul_transpose_false_coe_true_coe]
    · rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_bool]
      simp only [Matrix.transpose_apply, OnePoint.sum_onePoint,
        sdsHadamardMatrix_true_coe_false_infty, sdsHadamardMatrix_true_coe_true_infty,
        sdsHadamardMatrix_true_coe_false_coe, sdsHadamardMatrix_true_coe_true_coe,
        neg_mul_neg, mul_one]
      have ht1 := congr_fun₂ (Finset.typeOneMatrix_transpose_mul_eq_mul_transpose D₁) x y
      have ht2 := congr_fun₂ (Finset.typeOneMatrix_transpose_mul_eq_mul_transpose D₂) x y
      simp only [Matrix.mul_apply, Matrix.transpose_apply] at ht1 ht2
      have htotal : (1 + ∑ z : G, Finset.typeOneMatrix D₁ z x * Finset.typeOneMatrix D₁ z y) +
          (1 + ∑ z : G, Finset.typeOneMatrix D₂ z x * Finset.typeOneMatrix D₂ z y) =
          2 + ((Finset.typeOneMatrix D₁ * (Finset.typeOneMatrix D₁)ᵀ) x y +
            (Finset.typeOneMatrix D₂ * (Finset.typeOneMatrix D₂)ᵀ) x y) := by
        simp only [Matrix.mul_apply, Matrix.transpose_apply]
        linarith
      rw [htotal, hgram x y]
      simp only [true_and]
      split_ifs <;> omega

end Matrix

namespace Finset

/-- A supplementary `(2 * m + 1; m, m; m - 1)` difference family `![D₁, D₂]` over a finite abelian
group `G` yields an integer Hadamard matrix `Matrix.sdsHadamardMatrix D₁ D₂`. -/
theorem IsSuppDifferenceFamily.isHadamard_sdsHadamardMatrix {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {m : ℕ} {D₁ D₂ : Finset G}
    (hX : IsSuppDifferenceFamily (2 * m + 1) (fun _ : Fin 2 ↦ m) (m - 1) ![D₁, D₂]) :
    (Matrix.sdsHadamardMatrix D₁ D₂).IsHadamard := by
  obtain ⟨hG, hD₁, hD₂, hdiff⟩ := isSuppDifferenceFamily_pair_iff.mp hX
  exact Matrix.isHadamard_sdsHadamardMatrix hG hD₁ hD₂ hdiff

end Finset

/-! ### 3. Quartic Cyclotomic Cosets and Szekeres's (1969) SDS Theorem -/

namespace FiniteField

section QuarticFieldHelpers

variable {F : Type*} [Field F] [Fintype F]

private lemma ne_zero_of_isPrimitiveRoot {ω : F}
    (hω : IsPrimitiveRoot ω (Fintype.card F - 1)) : ω ≠ 0 := by
  have hcard : 1 < Fintype.card F := Fintype.one_lt_card
  exact hω.ne_zero (by omega)

private lemma ringChar_ne_two_of_card_mod_eight_eq_five
    (hF : Fintype.card F % 8 = 5) : ringChar F ≠ 2 := by
  intro hchar
  have heven := FiniteField.even_card_of_char_two hchar
  omega

private lemma pow_card_sub_one_div_two_eq_neg_one {ω : F}
    (hF : Fintype.card F % 8 = 5) (hω : IsPrimitiveRoot ω (Fintype.card F - 1)) :
    ω ^ ((Fintype.card F - 1) / 2) = -1 := by
  have hsq : (ω ^ ((Fintype.card F - 1) / 2)) ^ 2 = 1 := by
    rw [← pow_mul, show ((Fintype.card F - 1) / 2) * 2 = Fintype.card F - 1 by omega]
    exact hω.pow_eq_one
  have hne : ω ^ ((Fintype.card F - 1) / 2) ≠ 1 :=
    hω.pow_ne_one_of_pos_of_lt (by omega) (by omega)
  exact (sq_eq_one_iff.mp hsq).resolve_left hne

private lemma not_isSquare_of_isPrimitiveRoot {ω : F} (hF : Fintype.card F % 8 = 5)
    (hω : IsPrimitiveRoot ω (Fintype.card F - 1)) : ¬ IsSquare ω := by
  have hchar := ringChar_ne_two_of_card_mod_eight_eq_five hF
  have hω0 : ω ≠ 0 := ne_zero_of_isPrimitiveRoot hω
  intro hsq
  have h1 := (FiniteField.isSquare_iff hchar hω0).mp hsq
  have h2 := pow_card_sub_one_div_two_eq_neg_one hF hω
  rw [show Fintype.card F / 2 = (Fintype.card F - 1) / 2 by omega] at h1
  have hneg1 : (-1 : F) = 1 := h2.symm.trans h1
  have htwo : (2 : F) = 0 := by
    calc (2 : F) = 1 + 1 := one_add_one_eq_two.symm
      _ = -1 + 1 := by rw [hneg1]
      _ = 0 := neg_add_cancel 1
  have hdvd : ringChar F ∣ 2 := by
    rw [← CharP.cast_eq_zero_iff F (ringChar F) 2]
    simpa using htwo
  have hprime : Nat.Prime (ringChar F) :=
    (CharP.char_is_prime_or_zero F (ringChar F)).resolve_right
      (CharP.ringChar_ne_zero_of_finite F)
  rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h1 | h2
  · exact hprime.ne_one h1
  · exact hchar h2

private lemma isSquare_inv_quartic_pow_iff {ω : F} (hF : Fintype.card F % 8 = 5)
    (hω : IsPrimitiveRoot ω (Fintype.card F - 1)) (i : ZMod 4) {d : F} (hd : d ≠ 0) :
    IsSquare ((ω ^ i.val)⁻¹ * d) ↔ ¬ IsSquare ((ω ^ (i + 1).val)⁻¹ * d) := by
  have hω0 : ω ≠ 0 := ne_zero_of_isPrimitiveRoot hω
  have hchar := ringChar_ne_two_of_card_mod_eight_eq_five hF
  have hnsqω : ¬ IsSquare ω := not_isSquare_of_isPrimitiveRoot hF hω
  set x₁ := (ω ^ i.val)⁻¹ * d
  set x₂ := (ω ^ (i + 1).val)⁻¹ * d
  have hx₂ : x₂ ≠ 0 := mul_ne_zero (inv_ne_zero (pow_ne_zero _ hω0)) hd
  have hratio : ∃ t : F, t ≠ 0 ∧ x₁ = ω * t ^ 2 * x₂ := by
    have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 :=
      (by decide : ∀ k : ZMod 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) i
    rcases hi with rfl | rfl | rfl | rfl
    · refine ⟨1, one_ne_zero, ?_⟩
      dsimp [x₁, x₂]
      rw [show (0 : ZMod 4).val = 0 by decide, show ((0 : ZMod 4) + 1).val = 1 by decide]
      field_simp [hω0]
    · refine ⟨1, one_ne_zero, ?_⟩
      dsimp [x₁, x₂]
      rw [show (1 : ZMod 4).val = 1 by decide, show ((1 : ZMod 4) + 1).val = 2 by decide]
      field_simp [hω0]
    · refine ⟨1, one_ne_zero, ?_⟩
      dsimp [x₁, x₂]
      rw [show (2 : ZMod 4).val = 2 by decide, show ((2 : ZMod 4) + 1).val = 3 by decide]
      field_simp [hω0]
    · refine ⟨ω⁻¹ ^ 2, pow_ne_zero _ (inv_ne_zero hω0), ?_⟩
      dsimp [x₁, x₂]
      rw [show (3 : ZMod 4).val = 3 by decide, show ((3 : ZMod 4) + 1).val = 0 by decide]
      field_simp [hω0]
  rcases hratio with ⟨t, ht0, hxt⟩
  rw [hxt]
  have hmul_sq : IsSquare (ω * t ^ 2 * x₂) ↔ IsSquare (ω * x₂) := by
    rw [mul_comm (ω * t ^ 2) x₂, ← mul_assoc, mul_comm x₂ ω]
    exact ⟨fun h ↦ by
        have := h.mul (IsSquare.sq t⁻¹)
        rwa [mul_assoc, ← mul_pow, mul_inv_cancel₀ ht0, one_pow, mul_one] at this,
      fun h ↦ h.mul (IsSquare.sq t)⟩
  rw [hmul_sq]
  by_cases hx2sq : IsSquare x₂
  · simp only [hx2sq, not_true_eq_false, iff_false]
    intro hwx
    exact hnsqω (by simpa [mul_assoc, mul_inv_cancel₀ hx₂] using hwx.mul hx2sq.inv)
  · simp only [hx2sq, not_false_eq_true, iff_true]
    exact isSquare_mul_of_not_isSquare hchar hnsqω hx2sq

end QuarticFieldHelpers

private lemma addDiffCount_neg {G : Type*} [AddGroup G] [DecidableEq G]
    (A : Finset G) (d : G) :
    Finset.addDiffCount A A (-d) = Finset.addDiffCount A A d := by
  simp only [Finset.addDiffCount_def]
  refine Finset.card_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_
  · rintro ⟨a, b⟩ hp
    rw [Finset.mem_filter, Finset.mem_product] at hp ⊢
    refine ⟨⟨hp.1.2, hp.1.1⟩, ?_⟩
    simpa [neg_add_rev] using congrArg (-·) hp.2
  · rintro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h
    injection h with h1 h2; exact Prod.ext h2 h1
  · rintro ⟨a, b⟩ hp
    rw [Finset.mem_filter, Finset.mem_product] at hp
    refine ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp.1.2, hp.1.1⟩, ?_⟩, rfl⟩
    simpa [neg_add_rev] using congrArg (-·) hp.2

private lemma addDiffCount_image_mul {F : Type*} [Field F] [DecidableEq F]
    (A B : Finset F) {u : F} (hu : u ≠ 0) (d : F) :
    Finset.addDiffCount (A.image (u * ·)) (B.image (u * ·)) (u * d) =
      Finset.addDiffCount A B d := by
  simp only [Finset.addDiffCount_def]
  refine Finset.card_bij (fun p _ ↦ (u⁻¹ * p.1, u⁻¹ * p.2)) ?_ ?_ ?_
  · rintro ⟨a', b'⟩ hp
    rw [Finset.mem_filter, Finset.mem_product] at hp ⊢
    rcases Finset.mem_image.mp hp.1.1 with ⟨a, ha, rfl⟩
    rcases Finset.mem_image.mp hp.1.2 with ⟨b, hb, rfl⟩
    refine ⟨⟨by simpa [inv_mul_cancel_left₀ hu] using ha,
      by simpa [inv_mul_cancel_left₀ hu] using hb⟩, ?_⟩
    calc u⁻¹ * (u * a) + -(u⁻¹ * (u * b)) = u⁻¹ * (u * a + -(u * b)) := by ring
      _ = u⁻¹ * (u * d) := by rw [hp.2]
      _ = d := inv_mul_cancel_left₀ hu d
  · rintro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ heq
    injection heq with ha hb
    exact Prod.ext (mul_left_cancel₀ (inv_ne_zero hu) ha) (mul_left_cancel₀ (inv_ne_zero hu) hb)
  · rintro ⟨a, b⟩ hp
    rw [Finset.mem_filter, Finset.mem_product] at hp
    refine ⟨(u * a, u * b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_image_of_mem _ hp.1.1, Finset.mem_image_of_mem _ hp.1.2⟩, ?_⟩,
      by ext <;> exact inv_mul_cancel_left₀ hu _⟩
    dsimp; rw [← mul_neg, ← mul_add, hp.2]

section QuarticCosets

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- The `i`-th quartic cyclotomic coset `C_i = {ω ^ i.val * y ^ 4 | y ∈ Fˣ}` in a finite field `F`
relative to `ω : F` and `i : ZMod 4`. -/
@[expose]
def quarticCoset (ω : F) (i : ZMod 4) : Finset F :=
  (Finset.univ.erase (0 : F)).image fun y : F ↦ ω ^ i.val * y ^ 4

/-- Definitional unfolding of `FiniteField.quarticCoset`. -/
theorem quarticCoset_def (ω : F) (i : ZMod 4) :
    quarticCoset ω i = (Finset.univ.erase (0 : F)).image fun y : F ↦ ω ^ i.val * y ^ 4 := rfl

/-- Membership characterization for `FiniteField.quarticCoset`. -/
@[simp, grind =]
theorem mem_quarticCoset_iff {ω : F} {i : ZMod 4} {x : F} :
    x ∈ quarticCoset ω i ↔ ∃ y : F, y ≠ 0 ∧ x = ω ^ i.val * y ^ 4 := by
  simp only [quarticCoset, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
  exact ⟨fun ⟨y, hy, h⟩ ↦ ⟨y, hy, h.symm⟩, fun ⟨y, hy, h⟩ ↦ ⟨y, hy, h.symm⟩⟩

/-- Zero never belongs to `FiniteField.quarticCoset ω i` when `ω` is a primitive `(q - 1)`-st root
of unity. -/
theorem zero_notMem_quarticCoset {ω : F} (hω : IsPrimitiveRoot ω (Fintype.card F - 1))
    (i : ZMod 4) : (0 : F) ∉ quarticCoset ω i := by
  rw [mem_quarticCoset_iff]
  rintro ⟨y, hy, h0⟩
  exact mul_ne_zero (pow_ne_zero _ (ne_zero_of_isPrimitiveRoot hω)) (pow_ne_zero _ hy) h0.symm

/-- Multiplicative coset translation: multiplying `quarticCoset ω i` on the left by any element
`y ∈ quarticCoset ω j` yields `quarticCoset ω (i + j)`. -/
theorem mul_quarticCoset_eq {ω : F} (hω : IsPrimitiveRoot ω (Fintype.card F - 1))
    {i j : ZMod 4} {y : F} (hy : y ∈ quarticCoset ω j) :
    (quarticCoset ω i).image (y * ·) = quarticCoset ω (i + j) := by
  have hω0 : ω ≠ 0 := ne_zero_of_isPrimitiveRoot hω
  rcases mem_quarticCoset_iff.mp hy with ⟨b, hb0, rfl⟩
  have hmod : i.val + j.val = (i + j).val + 4 * ((i.val + j.val) / 4) := by
    rw [ZMod.val_add]
    exact (Nat.mod_add_div (i.val + j.val) 4).symm
  ext z
  rw [Finset.mem_image, mem_quarticCoset_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rcases mem_quarticCoset_iff.mp hx with ⟨a, ha0, rfl⟩
    refine ⟨ω ^ ((i.val + j.val) / 4) * a * b,
      mul_ne_zero (mul_ne_zero (pow_ne_zero _ hω0) ha0) hb0, ?_⟩
    calc ω ^ j.val * b ^ 4 * (ω ^ i.val * a ^ 4)
        = ω ^ (i.val + j.val) * (a * b) ^ 4 := by rw [pow_add]; ring
      _ = ω ^ ((i + j).val + 4 * ((i.val + j.val) / 4)) * (a * b) ^ 4 := by nth_rw 1 [hmod]
      _ = ω ^ (i + j).val * (ω ^ ((i.val + j.val) / 4) * a * b) ^ 4 := by
          rw [pow_add, pow_mul]; ring
  · rintro ⟨c, hc0, rfl⟩
    have hc0' : c * b⁻¹ * ω⁻¹ ^ ((i.val + j.val) / 4) ≠ 0 :=
      mul_ne_zero (mul_ne_zero hc0 (inv_ne_zero hb0)) (pow_ne_zero _ (inv_ne_zero hω0))
    have hcancel : (ω ^ ((i.val + j.val) / 4)) ^ 4 * (ω⁻¹ ^ ((i.val + j.val) / 4)) ^ 4 = 1 := by
      rw [← mul_pow, ← mul_pow, mul_inv_cancel₀ hω0, one_pow, one_pow]
    have hbase : b * (c * b⁻¹ * ω⁻¹ ^ ((i.val + j.val) / 4)) =
        c * ω⁻¹ ^ ((i.val + j.val) / 4) := by
      calc b * (c * b⁻¹ * ω⁻¹ ^ ((i.val + j.val) / 4))
          = (b * b⁻¹) * (c * ω⁻¹ ^ ((i.val + j.val) / 4)) := by ring
        _ = c * ω⁻¹ ^ ((i.val + j.val) / 4) := by rw [mul_inv_cancel₀ hb0, one_mul]
    refine ⟨ω ^ i.val * (c * b⁻¹ * ω⁻¹ ^ ((i.val + j.val) / 4)) ^ 4,
      mem_quarticCoset_iff.mpr ⟨_, hc0', rfl⟩, ?_⟩
    calc ω ^ j.val * b ^ 4 * (ω ^ i.val * (c * b⁻¹ * ω⁻¹ ^ ((i.val + j.val) / 4)) ^ 4)
        = ω ^ (i.val + j.val) * (b * (c * b⁻¹ * ω⁻¹ ^ ((i.val + j.val) / 4))) ^ 4 := by
          rw [pow_add]; ring
      _ = ω ^ ((i + j).val + 4 * ((i.val + j.val) / 4)) *
            (c * ω⁻¹ ^ ((i.val + j.val) / 4)) ^ 4 := by
          nth_rw 1 [hmod]
          rw [hbase]
      _ = ω ^ (i + j).val * c ^ 4 *
            ((ω ^ ((i.val + j.val) / 4)) ^ 4 * (ω⁻¹ ^ ((i.val + j.val) / 4)) ^ 4) := by
          rw [pow_add, mul_comm 4 _, pow_mul, mul_pow]; ring
      _ = ω ^ (i + j).val * c ^ 4 := by rw [hcancel, mul_one]

/-- Euler's quartic criterion for `FiniteField.quarticCoset`: when `Fintype.card F % 8 = 5`,
`x ∈ quarticCoset ω i` if and only if `x ≠ 0` and `(x * ω⁻¹ ^ i.val) ^ ((card F - 1) / 4) = 1`. -/
theorem mem_quarticCoset_iff_pow_eq_one {ω : F} (hF : Fintype.card F % 8 = 5)
    (hω : IsPrimitiveRoot ω (Fintype.card F - 1)) {i : ZMod 4} {x : F} :
    x ∈ quarticCoset ω i ↔ x ≠ 0 ∧ (x * ω⁻¹ ^ i.val) ^ ((Fintype.card F - 1) / 4) = 1 := by
  have hω0 : ω ≠ 0 := ne_zero_of_isPrimitiveRoot hω
  have h4 : 4 ∣ Nat.card F - 1 := by
    rw [Nat.card_eq_fintype_card]; omega
  rw [mem_quarticCoset_iff]
  constructor
  · rintro ⟨y, hy0, rfl⟩
    have hx0 : ω ^ i.val * y ^ 4 ≠ 0 := mul_ne_zero (pow_ne_zero _ hω0) (pow_ne_zero _ hy0)
    refine ⟨hx0, ?_⟩
    have heq : (ω ^ i.val * y ^ 4) * ω⁻¹ ^ i.val = y ^ 4 := by
      rw [mul_comm (ω ^ i.val) (y ^ 4), mul_assoc, ← mul_pow, mul_inv_cancel₀ hω0, one_pow,
        mul_one]
    rw [heq, ← Nat.card_eq_fintype_card]
    exact (TauCeti.FiniteField.exists_pow_eq_iff_pow_card_sub_one_div_eq_one h4
      (by rw [← heq]; exact mul_ne_zero hx0 (pow_ne_zero _ (inv_ne_zero hω0)))).mp ⟨y, rfl⟩
  · rintro ⟨hx0, hpow⟩
    have hz0 : x * ω⁻¹ ^ i.val ≠ 0 := mul_ne_zero hx0 (pow_ne_zero _ (inv_ne_zero hω0))
    rw [← Nat.card_eq_fintype_card] at hpow
    obtain ⟨y, hy⟩ :=
      (TauCeti.FiniteField.exists_pow_eq_iff_pow_card_sub_one_div_eq_one h4 hz0).mpr hpow
    have hy0 : y ≠ 0 := by
      rintro rfl
      rw [zero_pow (by decide)] at hy
      exact hz0 hy.symm
    refine ⟨y, hy0, ?_⟩
    calc x = (x * ω⁻¹ ^ i.val) * ω ^ i.val := by
          rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ hω0, one_pow, mul_one]
      _ = y ^ 4 * ω ^ i.val := by rw [hy]
      _ = ω ^ i.val * y ^ 4 := mul_comm _ _

/-- Distinct quartic cyclotomic cosets are disjoint when `Fintype.card F % 8 = 5`. -/
theorem disjoint_quarticCoset {ω : F} (hF : Fintype.card F % 8 = 5)
    (hω : IsPrimitiveRoot ω (Fintype.card F - 1)) {i j : ZMod 4} (hij : i ≠ j) :
    Disjoint (quarticCoset ω i) (quarticCoset ω j) := by
  rw [Finset.disjoint_left]
  intro x hxi hxj
  rw [mem_quarticCoset_iff_pow_eq_one hF hω] at hxi hxj
  have hω0 : ω ≠ 0 := ne_zero_of_isPrimitiveRoot hω
  set n : ℕ := (Fintype.card F - 1) / 4
  have hi_eq : x ^ n = ω ^ (i.val * n) := by
    have h1 := hxi.2
    rw [mul_pow, ← pow_mul, inv_pow] at h1
    calc x ^ n = (x ^ n * (ω ^ (i.val * n))⁻¹) * ω ^ (i.val * n) := by
          rw [mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hω0), mul_one]
      _ = 1 * ω ^ (i.val * n) := by rw [h1]
      _ = ω ^ (i.val * n) := one_mul _
  have hj_eq : x ^ n = ω ^ (j.val * n) := by
    have h1 := hxj.2
    rw [mul_pow, ← pow_mul, inv_pow] at h1
    calc x ^ n = (x ^ n * (ω ^ (j.val * n))⁻¹) * ω ^ (j.val * n) := by
          rw [mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hω0), mul_one]
      _ = 1 * ω ^ (j.val * n) := by rw [h1]
      _ = ω ^ (j.val * n) := one_mul _
  have hn0 : 0 < n := by omega
  have hin : i.val * n < Fintype.card F - 1 := by
    have hi4 : i.val < 4 := ZMod.val_lt i
    have hn : 4 * n = Fintype.card F - 1 := by omega
    nlinarith
  have hjn : j.val * n < Fintype.card F - 1 := by
    have hj4 : j.val < 4 := ZMod.val_lt j
    have hn : 4 * n = Fintype.card F - 1 := by omega
    nlinarith
  have hval : i.val * n = j.val * n := hω.pow_inj hin hjn (hi_eq.symm.trans hj_eq)
  have hival : i.val = j.val := Nat.eq_of_mul_eq_mul_right hn0 hval
  exact hij (ZMod.val_injective 4 hival)

/-- The four quartic cyclotomic cosets cover all nonzero elements of `F`. -/
theorem biUnion_quarticCoset {ω : F} (hω : IsPrimitiveRoot ω (Fintype.card F - 1)) :
    Finset.univ.biUnion (quarticCoset ω) = Finset.univ.erase (0 : F) := by
  have hω0 : ω ≠ 0 := ne_zero_of_isPrimitiveRoot hω
  have hcard : 1 < Fintype.card F := Fintype.one_lt_card
  have : NeZero (Fintype.card F - 1) := ⟨by omega⟩
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_erase, Finset.mem_univ, and_true]
  constructor
  · rintro ⟨i, _, hxi⟩ rfl
    exact zero_notMem_quarticCoset hω i hxi
  · intro hx0
    obtain ⟨k, _, hkx⟩ := hω.eq_pow_of_pow_eq_one (FiniteField.pow_card_sub_one_eq_one x hx0)
    refine ⟨(k : ZMod 4), trivial, mem_quarticCoset_iff.mpr
      ⟨ω ^ (k / 4), pow_ne_zero _ hω0, ?_⟩⟩
    rw [ZMod.val_natCast]
    calc x = ω ^ k := hkx.symm
      _ = ω ^ (k % 4 + 4 * (k / 4)) := by rw [Nat.mod_add_div]
      _ = ω ^ (k % 4) * (ω ^ (k / 4)) ^ 4 := by rw [pow_add, pow_mul]; ring

/-- Every quartic cyclotomic coset has cardinality `(Fintype.card F - 1) / 4` when
`Fintype.card F % 8 = 5`. -/
theorem card_quarticCoset {ω : F} (hF : Fintype.card F % 8 = 5)
    (hω : IsPrimitiveRoot ω (Fintype.card F - 1)) (i : ZMod 4) :
    (quarticCoset ω i).card = (Fintype.card F - 1) / 4 := by
  have hω0 : ω ≠ 0 := ne_zero_of_isPrimitiveRoot hω
  have hcard_eq : ∀ j : ZMod 4, (quarticCoset ω j).card = (quarticCoset ω 0).card := by
    intro j
    have hj : ω ^ j.val ∈ quarticCoset ω j :=
      mem_quarticCoset_iff.mpr ⟨1, one_ne_zero, by simp⟩
    have himg : (quarticCoset ω 0).image (ω ^ j.val * ·) = quarticCoset ω j := by
      simpa using mul_quarticCoset_eq (i := 0) hω hj
    rw [← himg, Finset.card_image_of_injective _ (mul_right_injective₀ (pow_ne_zero _ hω0))]
  have hsum : ∑ j : ZMod 4, (quarticCoset ω j).card = Fintype.card F - 1 := by
    rw [← Finset.card_biUnion (fun j _ k _ hjk ↦ disjoint_quarticCoset hF hω hjk),
      biUnion_quarticCoset hω, Finset.card_erase_of_mem (Finset.mem_univ (0 : F)),
      Finset.card_univ]
  have hsum' : ∑ _j : ZMod 4, (quarticCoset ω 0).card = Fintype.card F - 1 := by
    calc ∑ _j : ZMod 4, (quarticCoset ω 0).card
        = ∑ j : ZMod 4, (quarticCoset ω j).card :=
          Finset.sum_congr rfl fun j _ ↦ (hcard_eq j).symm
      _ = Fintype.card F - 1 := hsum
  simp only [Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul] at hsum'
  rw [hcard_eq i]
  omega

/-- When `Fintype.card F % 8 = 5`, `-1` lies in the second quartic coset `quarticCoset ω 2`. -/
theorem neg_one_mem_quarticCoset_two {ω : F} (hF : Fintype.card F % 8 = 5)
    (hω : IsPrimitiveRoot ω (Fintype.card F - 1)) :
    (-1 : F) ∈ quarticCoset ω 2 := by
  have hω0 : ω ≠ 0 := ne_zero_of_isPrimitiveRoot hω
  set k : ℕ := (Fintype.card F - 1) / 8
  have hdiv2 : (Fintype.card F - 1) / 2 = 2 + 4 * k := by omega
  have hneg := pow_card_sub_one_div_two_eq_neg_one hF hω
  rw [hdiv2, pow_add, pow_mul] at hneg
  refine mem_quarticCoset_iff.mpr ⟨ω ^ k, pow_ne_zero _ hω0, ?_⟩
  rw [show (2 : ZMod 4).val = 2 by decide, ← hneg]
  ring

/-- Negation shifts quartic cyclotomic cosets by `2` modulo `4` when `Fintype.card F % 8 = 5`:
`-x ∈ quarticCoset ω (i + 2) ↔ x ∈ quarticCoset ω i`. -/
theorem neg_mem_quarticCoset_iff {ω : F} (hF : Fintype.card F % 8 = 5)
    (hω : IsPrimitiveRoot ω (Fintype.card F - 1)) (i : ZMod 4) (x : F) :
    -x ∈ quarticCoset ω (i + 2) ↔ x ∈ quarticCoset ω i := by
  have himg : ∀ (j : ZMod 4) (y : F), y ∈ quarticCoset ω j → -y ∈ quarticCoset ω (j + 2) := by
    intro j y hy
    have heq := mul_quarticCoset_eq hω (i := j) (neg_one_mem_quarticCoset_two hF hω)
    rw [← heq, Finset.mem_image]
    exact ⟨y, hy, neg_one_mul y⟩
  refine ⟨fun hx ↦ ?_, fun hx ↦ himg i x hx⟩
  have h2 : (i + 2) + 2 = i := by
    rw [add_assoc, show (2 : ZMod 4) + 2 = 0 by decide, add_zero]
  have := himg (i + 2) (-x) hx
  rwa [neg_neg, h2] at this

/-- Explicit filter characterization of the zeroth quartic coset `quarticCoset ω 0`. -/
theorem quarticCoset_zero_eq_filter_pow {ω : F} (hF : Fintype.card F % 8 = 5)
    (hω : IsPrimitiveRoot ω (Fintype.card F - 1)) :
    quarticCoset ω 0 =
      Finset.univ.filter fun x : F ↦ x ≠ 0 ∧ x ^ ((Fintype.card F - 1) / 4) = 1 := by
  ext x
  simp [mem_quarticCoset_iff_pow_eq_one hF hω]

/-- Explicit filter characterization of the second quartic coset `quarticCoset ω 2`. -/
theorem quarticCoset_two_eq_filter_pow {ω : F} (hF : Fintype.card F % 8 = 5)
    (hω : IsPrimitiveRoot ω (Fintype.card F - 1)) :
    quarticCoset ω 2 =
      Finset.univ.filter fun x : F ↦ x ≠ 0 ∧ x ^ ((Fintype.card F - 1) / 4) = -1 := by
  ext x
  simp only [mem_quarticCoset_iff_pow_eq_one hF hω, Finset.mem_filter, Finset.mem_univ, true_and]
  have hneg : (ω⁻¹ ^ (2 : ZMod 4).val) ^ ((Fintype.card F - 1) / 4) = -1 := by
    rw [show (2 : ZMod 4).val = 2 by decide, inv_pow, inv_pow, ← pow_mul,
      show 2 * ((Fintype.card F - 1) / 4) = (Fintype.card F - 1) / 2 by omega,
      pow_card_sub_one_div_two_eq_neg_one hF hω, inv_neg, inv_one]
  rw [mul_pow, hneg, mul_neg_one, neg_eq_iff_eq_neg]

/-- A nonzero element of `F` (`card F % 8 = 5`) is a square if and only if it belongs to
`quarticCoset ω 0` or `quarticCoset ω 2`. -/
theorem isSquare_iff_mem_quarticCoset_zero_or_two {ω : F} (hF : Fintype.card F % 8 = 5)
    (hω : IsPrimitiveRoot ω (Fintype.card F - 1)) {x : F} (hx : x ≠ 0) :
    IsSquare x ↔ x ∈ quarticCoset ω 0 ∨ x ∈ quarticCoset ω 2 := by
  have hchar := ringChar_ne_two_of_card_mod_eight_eq_five hF
  rw [FiniteField.isSquare_iff hchar hx,
    show Fintype.card F / 2 = ((Fintype.card F - 1) / 4) * 2 by omega,
    pow_mul, sq_eq_one_iff, quarticCoset_zero_eq_filter_pow hF hω,
    quarticCoset_two_eq_filter_pow hF hω]
  simp [hx]

private lemma addDiffCount_quarticUnion_mul_c0 {ω : F}
    (hω : IsPrimitiveRoot ω (Fintype.card F - 1)) {c : F} (hc : c ∈ quarticCoset ω 0) (d : F) :
    Finset.addDiffCount (quarticCoset ω 0 ∪ quarticCoset ω 1)
        (quarticCoset ω 0 ∪ quarticCoset ω 1) (c * d) =
      Finset.addDiffCount (quarticCoset ω 0 ∪ quarticCoset ω 1)
        (quarticCoset ω 0 ∪ quarticCoset ω 1) d := by
  have hc0 : c ≠ 0 := by rintro rfl; exact zero_notMem_quarticCoset hω 0 hc
  have hS_mul : (quarticCoset ω 0 ∪ quarticCoset ω 1).image (c * ·) =
      quarticCoset ω 0 ∪ quarticCoset ω 1 := by
    rw [Finset.image_union, mul_quarticCoset_eq hω hc, mul_quarticCoset_eq hω hc, zero_add,
      add_zero]
  calc Finset.addDiffCount (quarticCoset ω 0 ∪ quarticCoset ω 1)
        (quarticCoset ω 0 ∪ quarticCoset ω 1) (c * d)
      = Finset.addDiffCount ((quarticCoset ω 0 ∪ quarticCoset ω 1).image (c * ·))
          ((quarticCoset ω 0 ∪ quarticCoset ω 1).image (c * ·)) (c * d) := by rw [hS_mul]
    _ = Finset.addDiffCount (quarticCoset ω 0 ∪ quarticCoset ω 1)
          (quarticCoset ω 0 ∪ quarticCoset ω 1) d :=
        addDiffCount_image_mul _ _ hc0 d

private lemma addDiffCount_quarticUnion_of_isSquare {ω : F} (hF : Fintype.card F % 8 = 5)
    (hω : IsPrimitiveRoot ω (Fintype.card F - 1)) {d : F} (hd : d ≠ 0) (hsq : IsSquare d) :
    Finset.addDiffCount (quarticCoset ω 0 ∪ quarticCoset ω 1)
        (quarticCoset ω 0 ∪ quarticCoset ω 1) d =
      Finset.addDiffCount (quarticCoset ω 0 ∪ quarticCoset ω 1)
        (quarticCoset ω 0 ∪ quarticCoset ω 1) 1 := by
  rcases (isSquare_iff_mem_quarticCoset_zero_or_two hF hω hd).mp hsq with hd0 | hd2
  · simpa using addDiffCount_quarticUnion_mul_c0 hω hd0 1
  · have hnd0 : -d ∈ quarticCoset ω 0 := by
      have h22 : (2 : ZMod 4) + 2 = 0 := by decide
      have := (neg_mem_quarticCoset_iff hF hω 2 d).mpr hd2
      rwa [h22] at this
    rw [← addDiffCount_neg]
    simpa using addDiffCount_quarticUnion_mul_c0 hω hnd0 1

private lemma addDiffCount_quarticUnion_of_not_isSquare {ω : F} (hF : Fintype.card F % 8 = 5)
    (hω : IsPrimitiveRoot ω (Fintype.card F - 1)) {d : F} (hd : d ≠ 0) (hnsq : ¬ IsSquare d) :
    Finset.addDiffCount (quarticCoset ω 0 ∪ quarticCoset ω 1)
        (quarticCoset ω 0 ∪ quarticCoset ω 1) d =
      Finset.addDiffCount (quarticCoset ω 0 ∪ quarticCoset ω 1)
        (quarticCoset ω 0 ∪ quarticCoset ω 1) ω := by
  have hd_mem : d ∈ Finset.univ.biUnion (quarticCoset ω) := by
    rw [biUnion_quarticCoset hω]; exact Finset.mem_erase.mpr ⟨hd, Finset.mem_univ _⟩
  obtain ⟨j, _, hdj⟩ := Finset.mem_biUnion.mp hd_mem
  have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 :=
    (by decide : ∀ k : ZMod 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) j
  rcases hj with rfl | rfl | rfl | rfl
  · exact absurd ((isSquare_iff_mem_quarticCoset_zero_or_two hF hω hd).mpr (Or.inl hdj)) hnsq
  · rcases mem_quarticCoset_iff.mp hdj with ⟨y, hy0, rfl⟩
    have hc0 : y ^ 4 ∈ quarticCoset ω 0 := mem_quarticCoset_iff.mpr ⟨y, hy0, by simp⟩
    rw [show (1 : ZMod 4).val = 1 by decide, pow_one, mul_comm ω (y ^ 4)]
    exact addDiffCount_quarticUnion_mul_c0 hω hc0 ω
  · exact absurd ((isSquare_iff_mem_quarticCoset_zero_or_two hF hω hd).mpr (Or.inr hdj)) hnsq
  · have hnd1 : -d ∈ quarticCoset ω 1 := by
      have h32 : (3 : ZMod 4) + 2 = 1 := by decide
      have := (neg_mem_quarticCoset_iff hF hω 3 d).mpr hdj
      rwa [h32] at this
    rcases mem_quarticCoset_iff.mp hnd1 with ⟨y, hy0, hy⟩
    have hc0 : y ^ 4 ∈ quarticCoset ω 0 := mem_quarticCoset_iff.mpr ⟨y, hy0, by simp⟩
    rw [← addDiffCount_neg, hy, show (1 : ZMod 4).val = 1 by decide, pow_one, mul_comm ω (y ^ 4)]
    exact addDiffCount_quarticUnion_mul_c0 hω hc0 ω

/-- **Szekeres's (1969) Supplementary Difference Set Theorem**: over a finite field `F` with
`Fintype.card F % 8 = 5` and primitive root `ω` of order `card F - 1`, for every `i : ZMod 4`, the
pair `![C_i ∪ C_{i+1}, C_{i+1} ∪ C_{i+2}]` of unions of consecutive quartic cosets is a
`(q; (q - 1) / 2, (q - 1) / 2; (q - 3) / 2)` supplementary difference family in `F`. -/
theorem isSuppDifferenceFamily_quarticCoset_union {ω : F} (hF : Fintype.card F % 8 = 5)
    (hω : IsPrimitiveRoot ω (Fintype.card F - 1)) (i : ZMod 4) :
    Finset.IsSuppDifferenceFamily (Fintype.card F) (fun _ : Fin 2 ↦ (Fintype.card F - 1) / 2)
      ((Fintype.card F - 3) / 2)
      ![quarticCoset ω i ∪ quarticCoset ω (i + 1),
        quarticCoset ω (i + 1) ∪ quarticCoset ω (i + 2)] := by
  have hω0 : ω ≠ 0 := ne_zero_of_isPrimitiveRoot hω
  let S : Finset F := quarticCoset ω 0 ∪ quarticCoset ω 1
  let D₁ : Finset F := quarticCoset ω i ∪ quarticCoset ω (i + 1)
  let D₂ : Finset F := quarticCoset ω (i + 1) ∪ quarticCoset ω (i + 2)
  have hD₁_img : D₁ = S.image (ω ^ i.val * ·) := by
    have hci : ω ^ i.val ∈ quarticCoset ω i :=
      mem_quarticCoset_iff.mpr ⟨1, one_ne_zero, by simp⟩
    dsimp [D₁, S]
    rw [Finset.image_union, mul_quarticCoset_eq hω hci, mul_quarticCoset_eq hω hci, zero_add,
      add_comm 1 i]
  have hD₂_img : D₂ = S.image (ω ^ (i + 1).val * ·) := by
    have hci1 : ω ^ (i + 1).val ∈ quarticCoset ω (i + 1) :=
      mem_quarticCoset_iff.mpr ⟨1, one_ne_zero, by simp⟩
    dsimp [D₂, S]
    rw [Finset.image_union, mul_quarticCoset_eq hω hci1, mul_quarticCoset_eq hω hci1, zero_add,
      add_comm 1 (i + 1), add_assoc, show (1 : ZMod 4) + 1 = 2 by decide]
  have hcard1 : D₁.card = (Fintype.card F - 1) / 2 := by
    have hne : i ≠ i + 1 := by
      intro h; exact (by decide : (0 : ZMod 4) ≠ 1) (by simpa using congrArg (· - i) h)
    rw [Finset.card_union_of_disjoint (disjoint_quarticCoset hF hω hne),
      card_quarticCoset hF hω, card_quarticCoset hF hω]; omega
  have hcard2 : D₂.card = (Fintype.card F - 1) / 2 := by
    have hne : i + 1 ≠ i + 2 := by
      intro h; exact (by decide : (1 : ZMod 4) ≠ 2) (by simpa using congrArg (· - i) h)
    rw [Finset.card_union_of_disjoint (disjoint_quarticCoset hF hω hne),
      card_quarticCoset hF hω, card_quarticCoset hF hω]; omega
  have hconst : ∀ d : F, d ≠ 0 →
      Finset.addDiffCount D₁ D₁ d + Finset.addDiffCount D₂ D₂ d =
        Finset.addDiffCount S S 1 + Finset.addDiffCount S S ω := by
    intro d hd
    set u₁ := ω ^ i.val
    set u₂ := ω ^ (i + 1).val
    have hu₁ : u₁ ≠ 0 := pow_ne_zero _ hω0
    have hu₂ : u₂ ≠ 0 := pow_ne_zero _ hω0
    have hd1 : Finset.addDiffCount D₁ D₁ d = Finset.addDiffCount S S (u₁⁻¹ * d) := by
      rw [hD₁_img, ← mul_inv_cancel_left₀ hu₁ d, addDiffCount_image_mul S S hu₁,
        mul_inv_cancel_left₀ hu₁ d]
    have hd2 : Finset.addDiffCount D₂ D₂ d = Finset.addDiffCount S S (u₂⁻¹ * d) := by
      rw [hD₂_img, ← mul_inv_cancel_left₀ hu₂ d, addDiffCount_image_mul S S hu₂,
        mul_inv_cancel_left₀ hu₂ d]
    rw [hd1, hd2]
    set x₁ := u₁⁻¹ * d
    set x₂ := u₂⁻¹ * d
    have hx₁ : x₁ ≠ 0 := mul_ne_zero (inv_ne_zero hu₁) hd
    have hx₂ : x₂ ≠ 0 := mul_ne_zero (inv_ne_zero hu₂) hd
    have hsq_opp : IsSquare x₁ ↔ ¬ IsSquare x₂ := isSquare_inv_quartic_pow_iff hF hω i hd
    by_cases hx2 : IsSquare x₂
    · have hx1 : ¬ IsSquare x₁ := hsq_opp.not.mpr (not_not.mpr hx2)
      rw [addDiffCount_quarticUnion_of_not_isSquare hF hω hx₁ hx1,
        addDiffCount_quarticUnion_of_isSquare hF hω hx₂ hx2, add_comm]
    · have hx1 : IsSquare x₁ := hsq_opp.mpr hx2
      rw [addDiffCount_quarticUnion_of_isSquare hF hω hx₁ hx1,
        addDiffCount_quarticUnion_of_not_isSquare hF hω hx₂ hx2]
  have hsum :
      (Fintype.card F - 1) * (Finset.addDiffCount S S 1 + Finset.addDiffCount S S ω) =
        (Fintype.card F - 1) * ((Fintype.card F - 3) / 2) := by
    have hL : ∑ d ∈ (Finset.univ : Finset F).erase 0,
        (Finset.addDiffCount D₁ D₁ d + Finset.addDiffCount D₂ D₂ d) =
        (Fintype.card F - 1) * (Finset.addDiffCount S S 1 + Finset.addDiffCount S S ω) := by
      calc ∑ d ∈ (Finset.univ : Finset F).erase 0,
            (Finset.addDiffCount D₁ D₁ d + Finset.addDiffCount D₂ D₂ d)
          = ∑ _d ∈ (Finset.univ : Finset F).erase 0,
              (Finset.addDiffCount S S 1 + Finset.addDiffCount S S ω) :=
            Finset.sum_congr rfl fun d hd ↦ hconst d (Finset.mem_erase.mp hd).1
        _ = (Fintype.card F - 1) * (Finset.addDiffCount S S 1 + Finset.addDiffCount S S ω) := by
            rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ (0 : F)),
              Finset.card_univ, smul_eq_mul]
    have hR : ∑ d ∈ (Finset.univ : Finset F).erase 0,
        (Finset.addDiffCount D₁ D₁ d + Finset.addDiffCount D₂ D₂ d) =
        (Fintype.card F - 1) * ((Fintype.card F - 3) / 2) := by
      rw [Finset.sum_add_distrib, Finset.sum_addDiffCount_erase_zero,
        Finset.sum_addDiffCount_erase_zero, hcard1, hcard2]
      set k := (Fintype.card F - 1) / 8
      have hq : Fintype.card F = 8 * k + 5 := by omega
      rw [show (Fintype.card F - 1) / 2 = 4 * k + 2 by omega,
        show 4 * k + 2 - 1 = 4 * k + 1 by omega,
        show (Fintype.card F - 3) / 2 = 4 * k + 1 by omega,
        show Fintype.card F - 1 = 8 * k + 4 by omega]
      ring
    exact hL.symm.trans hR
  have hval : Finset.addDiffCount S S 1 + Finset.addDiffCount S S ω =
      (Fintype.card F - 3) / 2 :=
    Nat.eq_of_mul_eq_mul_left (by omega : 0 < Fintype.card F - 1) hsum
  exact Finset.isSuppDifferenceFamily_pair_iff.mpr
    ⟨rfl, hcard1, hcard2, fun d hd ↦ (hconst d hd).trans hval⟩

/-- **Szekeres (1969) Hadamard Construction**: for any finite field `F` with
`Fintype.card F % 8 = 5`, primitive root `ω` of order `card F - 1`, and `i : ZMod 4`, the
bordered SDS matrix built from `quarticCoset ω i ∪ quarticCoset ω (i + 1)` and
`quarticCoset ω (i + 1) ∪ quarticCoset ω (i + 2)` is a Hadamard matrix of order
`2 * (card F + 1)`. -/
theorem isHadamard_sdsHadamardMatrix_quarticCoset {ω : F} (hF : Fintype.card F % 8 = 5)
    (hω : IsPrimitiveRoot ω (Fintype.card F - 1)) (i : ZMod 4) :
    (Matrix.sdsHadamardMatrix
      (quarticCoset ω i ∪ quarticCoset ω (i + 1))
      (quarticCoset ω (i + 1) ∪ quarticCoset ω (i + 2))).IsHadamard := by
  have hdf := isSuppDifferenceFamily_quarticCoset_union hF hω i
  have hq : Fintype.card F = 2 * ((Fintype.card F - 1) / 2) + 1 := by omega
  have hlam : (Fintype.card F - 3) / 2 = (Fintype.card F - 1) / 2 - 1 := by omega
  rw [hlam] at hdf
  nth_rw 1 [hq] at hdf
  exact hdf.isHadamard_sdsHadamardMatrix

end QuarticCosets

end FiniteField

/-! ### 4. Base-Case and Sharpness Witnesses -/

namespace Matrix

/-- Base-case `m = 0` Hadamard witness on `ZMod 1` (`order = 4`): `sdsHadamardMatrix ∅ ∅` is
Hadamard. -/
theorem isHadamard_sdsHadamardMatrix_empty_zmod_one :
    (sdsHadamardMatrix (∅ : Finset (ZMod 1)) (∅ : Finset (ZMod 1))).IsHadamard :=
  isHadamard_sdsHadamardMatrix (G := ZMod 1) (m := 0) (by simp) rfl rfl
    fun g hg ↦ absurd (Subsingleton.elim g 0) hg

end Matrix

namespace FiniteField

private lemma isPrimitiveRoot_two_zmod_five : IsPrimitiveRoot (2 : ZMod 5) 4 := by
  rw [IsPrimitiveRoot.iff_def]
  refine ⟨by decide, fun l hl ↦ ?_⟩
  rw [← Nat.div_add_mod l 4, pow_add, pow_mul, show (2 : ZMod 5) ^ 4 = 1 by decide,
    one_pow, one_mul] at hl
  have hmod : l % 4 < 4 := Nat.mod_lt l (by decide)
  interval_cases hr : l % 4
  · exact Nat.dvd_of_mod_eq_zero hr
  · exfalso; revert hl; decide
  · exfalso; revert hl; decide
  · exfalso; revert hl; decide

/-- Concrete order-`12` Szekeres Hadamard witness on `ZMod 5` with primitive root `ω = 2`. -/
theorem isHadamard_sdsHadamardMatrix_zmod_five :
    have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    (Matrix.sdsHadamardMatrix
      (quarticCoset (2 : ZMod 5) 0 ∪ quarticCoset (2 : ZMod 5) 1)
      (quarticCoset (2 : ZMod 5) 1 ∪ quarticCoset (2 : ZMod 5) 2)).IsHadamard := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have hω : IsPrimitiveRoot (2 : ZMod 5) (Fintype.card (ZMod 5) - 1) := by
    simpa [ZMod.card 5] using isPrimitiveRoot_two_zmod_five
  exact isHadamard_sdsHadamardMatrix_quarticCoset (by simp) hω 0

end FiniteField

namespace Matrix

/-- Negative sharpness witness on `ZMod 5`: taking `D₁ = D₂ = {0, 1}` gives `D₁.card = 2` and
`D₂.card = 2`, violating the SDS condition and failing `Matrix.IsHadamard`. -/
theorem not_isHadamard_sdsHadamardMatrix_non_sds :
    ¬ (sdsHadamardMatrix ({0, 1} : Finset (ZMod 5)) ({0, 1} : Finset (ZMod 5))).IsHadamard := by
  intro hH
  have hmul := (isHadamard_int_iff_isPmOne.mp hH).2
  have hne : ((false, ((0 : ZMod 5) : OnePoint (ZMod 5))) : Bool × OnePoint (ZMod 5)) ≠
      (false, ((1 : ZMod 5) : OnePoint (ZMod 5))) := by decide
  have h01 : (sdsHadamardMatrix ({0, 1} : Finset (ZMod 5)) ({0, 1} : Finset (ZMod 5)) *
      (sdsHadamardMatrix ({0, 1} : Finset (ZMod 5)) ({0, 1} : Finset (ZMod 5)))ᵀ)
      (false, ((0 : ZMod 5) : OnePoint (ZMod 5)))
      (false, ((1 : ZMod 5) : OnePoint (ZMod 5))) = 0 := by
    simpa only [Matrix.smul_apply, Matrix.one_apply_ne hne, smul_zero] using
      congr_fun₂ hmul (false, ((0 : ZMod 5) : OnePoint (ZMod 5)))
        (false, ((1 : ZMod 5) : OnePoint (ZMod 5)))
  have hcard01 : ({0, 1} : Finset (ZMod 5)).card = 2 := by decide
  have hdiff01 : Finset.addDiffCount ({0, 1} : Finset (ZMod 5)) {0, 1} (1 - 0) = 1 := by decide
  rw [sdsHadamardMatrix_mul_transpose_false_coe_false_coe,
    Finset.typeOneMatrix_mul_transpose_apply, ZMod.card 5, hcard01, hdiff01] at h01
  omega

end Matrix
