/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.LinearAlgebra.Matrix.Hessenberg.Defs
public import PaperLib.Combinatorics.Enumerative.WeakComposition

import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.CharP.Algebra

/-!
# Toeplitz-Hessenberg Matrices, Trudi's Formula, and Brioschi's Formula

This module develops the reusable determinantal theory of `n × n` upper and lower
Toeplitz-Hessenberg matrices over arbitrary commutative rings and `ℚ`-algebra fields, together
with Trudi's formula (in ordered-composition, length-stratified, and partition-multiplicity
multinomial forms), Brioschi's unit-subdiagonal specialization, and the characteristic-zero
factorial expansion. All results are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

For a sequence `a : ℕ → R` (`[Zero R]`), the upper Toeplitz-Hessenberg matrix
`Matrix.toeplitzHessenberg n a` has `(i, j)`-entry `a (j.val + 1 - i.val)` when `i.val ≤ j.val + 1`
and `0` otherwise: `a 0` along the first subdiagonal (`i.val = j.val + 1`), `a 1` along the main
diagonal, and `a (k + 1)` along the `k`-th superdiagonal. Its transpose is
`Matrix.lowerToeplitzHessenberg n a`.

Expanding along row `0` splits the `(i, k)`-cofactor into an upper-triangular `k × k` block with
diagonal `a 0` and a complementary `(n - k) × (n - k)` Toeplitz-Hessenberg block, yielding the
Laplace recurrence `Matrix.det_toeplitzHessenberg_succ` and, by strong induction and head-splitting
of `Combinatorics.posCompositions`, Trudi's and Brioschi's formulas. Equating coefficients in the
formal power series `(∑ i : Fin n, C (a (i.val + 1)) * X ^ (i.val + 1)) ^ l` converts length-`l`
composition sums into multinomial sums over `Matrix.partitionMultiplicitiesOfSum l n`.

## Main definitions

- `Matrix.toeplitzHessenberg`, `Matrix.lowerToeplitzHessenberg`: `n × n` upper and lower
  Toeplitz-Hessenberg matrices.
- `Matrix.partitionMultiplicities`, `Matrix.partitionMultiplicitiesOfSum`: integer-partition
  multiplicity vectors of weight `n` (and exact total part count `l`).

## Main results

- `Matrix.toeplitzHessenberg_def`, `Matrix.toeplitzHessenberg_apply`,
  `Matrix.toeplitzHessenberg_apply_le`, `Matrix.toeplitzHessenberg_apply_gt`,
  `Matrix.toeplitzHessenberg_apply_subdiag`, `Matrix.toeplitzHessenberg_apply_diag`,
  `Matrix.isUpperHessenberg_toeplitzHessenberg`, `Matrix.toeplitzHessenberg_zero`,
  `Matrix.toeplitzHessenberg_one`, `Matrix.toeplitzHessenberg_two`,
  `Matrix.submatrix_castLE_toeplitzHessenberg`, `Matrix.submatrix_natAdd_toeplitzHessenberg`,
  `Matrix.toeplitzHessenberg_const_zero`, `Matrix.toeplitzHessenberg_map`,
  `Matrix.lowerToeplitzHessenberg_def`, `Matrix.lowerToeplitzHessenberg_apply`,
  `Matrix.transpose_toeplitzHessenberg`, `Matrix.transpose_lowerToeplitzHessenberg`,
  `Matrix.lowerToeplitzHessenberg_zero`, `Matrix.lowerToeplitzHessenberg_one`,
  `Matrix.lowerToeplitzHessenberg_two`, `Matrix.lowerToeplitzHessenberg_map`,
  `Matrix.toeplitzHessenberg_add`, `Matrix.toeplitzHessenberg_neg`, `Matrix.toeplitzHessenberg_sub`,
  `Matrix.toeplitzHessenberg_smul`, `Matrix.det_lowerToeplitzHessenberg`: structural, algebraic,
  and transpose properties of upper and lower Toeplitz-Hessenberg matrices.
- `Matrix.det_toeplitzHessenberg_zero`, `Matrix.det_toeplitzHessenberg_one`,
  `Matrix.det_toeplitzHessenberg_two`, `Matrix.det_toeplitzHessenberg_succ`,
  `Matrix.det_lowerToeplitzHessenberg_succ`, `Matrix.det_toeplitzHessenberg_three`,
  `Matrix.det_toeplitzHessenberg_subdiag_zero`: low-order determinants, Laplace expansion recurrence
  along row `0`, and vanishing-subdiagonal specialization.
- `Matrix.det_toeplitzHessenberg_eq_sum_posCompositions`,
  `Matrix.det_toeplitzHessenberg_eq_sum_posCompositionsOfLength`: Trudi's determinant formula in
  positive-composition and length-stratified composition forms.
- `Matrix.det_toeplitzHessenberg_one_left`,
  `Matrix.det_toeplitzHessenberg_one_left_eq_sum_posCompositionsOfLength`,
  `Matrix.det_toeplitzHessenberg_neg_one_left`: Brioschi's `a 0 = 1` specialization and the
  unsigned `a 0 = -1` specialization.
- `Matrix.mem_partitionMultiplicities_iff`, `Matrix.mem_partitionMultiplicitiesOfSum_iff`,
  `Matrix.sum_le_of_mem_partitionMultiplicities`,
  `Matrix.sum_posCompositionsOfLength_eq_sum_partitionMultiplicitiesOfSum`: partition-multiplicity
  characterization and composition-to-multinomial conversion.
- `Matrix.det_toeplitzHessenberg_eq_sum_partitionMultiplicities`,
  `Matrix.det_toeplitzHessenberg_eq_sum_partitionMultiplicitiesOfSum`,
  `Matrix.det_toeplitzHessenberg_one_left_eq_sum_partitionMultiplicities`,
  `Matrix.det_toeplitzHessenberg_eq_sum_factorial`,
  `Matrix.det_toeplitzHessenberg_one_left_eq_sum_factorial`: Trudi's and Brioschi's multinomial
  formulas over commutative rings and factorial forms over `ℚ`-algebra fields.
- `Matrix.det_toeplitzHessenberg_fin_two_int_witness`,
  `Matrix.det_toeplitzHessenberg_fin_three_int_witness`,
  `Matrix.det_toeplitzHessenberg_one_left_fin_three_int_witness`,
  `Matrix.det_toeplitzHessenberg_fin_three_rat_factorial_witness`,
  `Matrix.det_toeplitzHessenberg_zero_ne_sum_Icc`: nontrivial evaluations over `ℤ` and `ℚ` and
  sharpness checks.

## References

- A. Inselberg, *On determinants of Toeplitz-Hessenberg matrices arising in power series*,
  J. Math. Anal. Appl. (1978), `doi:10.1016/0022-247x(78)90080-x`.
- R. Vein and P. Dale, *Determinants and Their Applications in Mathematical Physics*, Springer,
  1999, `doi:10.1007/b98968`.
- R. A. Horn and C. R. Johnson, *Matrix Analysis*, Cambridge University Press, 2012,
  `doi:10.1017/cbo9781139020411`.
- M. Merca, *A note on the determinant of a Toeplitz-Hessenberg matrix*, Spec. Matrices (2013),
  `doi:10.2478/spma-2013-0003`.
* Said Zriaa, Mohammed Mouçouf, *Explicit, recurrent, determinantal expressions of the $k$th
  power of formal power series and applications to the generalized Bernoulli numbers*,
  arXiv:2305.06072 (2023) (source licensed under CC BY 4.0).

## Tags

Toeplitz-Hessenberg matrix, Trudi formula, Brioschi formula, determinant, partition multiplicities
-/

public section

namespace Matrix

/-! ### 1. Upper and lower Toeplitz-Hessenberg matrices -/

section Basic

variable {R : Type*} [Zero R]

/-- The `n × n` upper Toeplitz-Hessenberg matrix associated with `a : ℕ → R`, having `a 0` on the
first subdiagonal (`i.val = j.val + 1`), `a 1` on the main diagonal, `a (k + 1)` on the `k`-th
superdiagonal, and `0` below the first subdiagonal. -/
@[expose]
def toeplitzHessenberg (n : ℕ) (a : ℕ → R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ if i.val ≤ j.val + 1 then a (j.val + 1 - i.val) else 0

/-- Definitional expansion of `Matrix.toeplitzHessenberg`. -/
theorem toeplitzHessenberg_def (n : ℕ) (a : ℕ → R) :
    toeplitzHessenberg n a =
      Matrix.of fun i j ↦ if i.val ≤ j.val + 1 then a (j.val + 1 - i.val) else 0 :=
  rfl

/-- Entrywise evaluation of `Matrix.toeplitzHessenberg`. -/
@[simp, grind =]
theorem toeplitzHessenberg_apply {n : ℕ} (a : ℕ → R) (i j : Fin n) :
    toeplitzHessenberg n a i j = if i.val ≤ j.val + 1 then a (j.val + 1 - i.val) else 0 :=
  rfl

/-- Entry of `Matrix.toeplitzHessenberg` on or above the first subdiagonal (`i.val ≤ j.val + 1`). -/
theorem toeplitzHessenberg_apply_le {n : ℕ} (a : ℕ → R) {i j : Fin n} (h : i.val ≤ j.val + 1) :
    toeplitzHessenberg n a i j = a (j.val + 1 - i.val) := by
  simp [h]

/-- Entry of `Matrix.toeplitzHessenberg` strictly below the first subdiagonal
(`j.val + 1 < i.val`). -/
theorem toeplitzHessenberg_apply_gt {n : ℕ} (a : ℕ → R) {i j : Fin n} (h : j.val + 1 < i.val) :
    toeplitzHessenberg n a i j = 0 := by
  simp [Nat.not_le_of_lt h]

/-- Subdiagonal entry (`i.val = j.val + 1`) of `Matrix.toeplitzHessenberg`, equal to `a 0`. -/
theorem toeplitzHessenberg_apply_subdiag {n : ℕ} (a : ℕ → R) {i j : Fin n}
    (h : i.val = j.val + 1) : toeplitzHessenberg n a i j = a 0 := by
  simp [h]

/-- Main diagonal entry of `Matrix.toeplitzHessenberg`, equal to `a 1`. -/
theorem toeplitzHessenberg_apply_diag {n : ℕ} (a : ℕ → R) (i : Fin n) :
    toeplitzHessenberg n a i i = a 1 := by
  simp

/-- Every `Matrix.toeplitzHessenberg` is upper Hessenberg. -/
@[simp]
theorem isUpperHessenberg_toeplitzHessenberg (n : ℕ) (a : ℕ → R) :
    (toeplitzHessenberg n a).IsUpperHessenberg :=
  isUpperHessenberg_fin_iff.mpr fun _ _ hij ↦ toeplitzHessenberg_apply_gt a hij

/-- The `0 × 0` Toeplitz-Hessenberg matrix is `0`. -/
@[simp, grind =]
theorem toeplitzHessenberg_zero (a : ℕ → R) : toeplitzHessenberg 0 a = 0 :=
  Subsingleton.elim _ _

/-- Explicit `1 × 1` presentation of `Matrix.toeplitzHessenberg`. -/
@[simp, grind =]
theorem toeplitzHessenberg_one (a : ℕ → R) :
    toeplitzHessenberg 1 a = Matrix.of ![![a 1]] := by
  ext i j
  fin_cases i
  fin_cases j
  simp

/-- Explicit `2 × 2` presentation of `Matrix.toeplitzHessenberg`. -/
@[simp, grind =]
theorem toeplitzHessenberg_two (a : ℕ → R) :
    toeplitzHessenberg 2 a = Matrix.of ![![a 1, a 2], ![a 0, a 1]] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Leading principal `k × k` submatrix stability for `Matrix.toeplitzHessenberg`. -/
@[simp, grind =]
theorem submatrix_castLE_toeplitzHessenberg (a : ℕ → R) {k n : ℕ} (h : k ≤ n) :
    (toeplitzHessenberg n a).submatrix (Fin.castLE h) (Fin.castLE h) = toeplitzHessenberg k a := by
  ext i j
  simp

/-- Trailing principal `k × k` submatrix stability (Toeplitz shift invariance) for
`Matrix.toeplitzHessenberg`. -/
@[simp, grind =]
theorem submatrix_natAdd_toeplitzHessenberg (a : ℕ → R) (m k : ℕ) :
    (toeplitzHessenberg (m + k) a).submatrix (Fin.natAdd m) (Fin.natAdd m) =
      toeplitzHessenberg k a := by
  ext i j
  simp [show m + i.val ≤ m + j.val + 1 ↔ i.val ≤ j.val + 1 by omega,
    show m + j.val + 1 - (m + i.val) = j.val + 1 - i.val by omega]

/-- The Toeplitz-Hessenberg matrix of the zero sequence is the zero matrix. -/
@[simp, grind =]
theorem toeplitzHessenberg_const_zero (n : ℕ) : toeplitzHessenberg n (0 : ℕ → R) = 0 := by
  ext i j
  simp

/-- Any zero-preserving map commutes entrywise with `Matrix.toeplitzHessenberg`. -/
@[simp, grind =]
theorem toeplitzHessenberg_map {S : Type*} [Zero S] {f : R → S} (hf : f 0 = 0) (n : ℕ)
    (a : ℕ → R) :
    (toeplitzHessenberg n a).map f = toeplitzHessenberg n (f ∘ a) := by
  ext i j
  simp only [Matrix.map_apply, toeplitzHessenberg_apply, Function.comp_apply]
  split_ifs <;> simp [hf]

/-- The `n × n` lower Toeplitz-Hessenberg matrix, defined as the transpose
`(toeplitzHessenberg n a)ᵀ`. -/
@[expose]
def lowerToeplitzHessenberg (n : ℕ) (a : ℕ → R) : Matrix (Fin n) (Fin n) R :=
  (toeplitzHessenberg n a)ᵀ

/-- Definitional expansion of `Matrix.lowerToeplitzHessenberg`. -/
theorem lowerToeplitzHessenberg_def (n : ℕ) (a : ℕ → R) :
    lowerToeplitzHessenberg n a = (toeplitzHessenberg n a)ᵀ :=
  rfl

/-- Entrywise evaluation of `Matrix.lowerToeplitzHessenberg`. -/
@[simp, grind =]
theorem lowerToeplitzHessenberg_apply {n : ℕ} (a : ℕ → R) (i j : Fin n) :
    lowerToeplitzHessenberg n a i j = if j.val ≤ i.val + 1 then a (i.val + 1 - j.val) else 0 :=
  rfl

/-- Transposing `Matrix.toeplitzHessenberg` gives `Matrix.lowerToeplitzHessenberg`. -/
@[simp, grind =]
theorem transpose_toeplitzHessenberg (n : ℕ) (a : ℕ → R) :
    (toeplitzHessenberg n a)ᵀ = lowerToeplitzHessenberg n a :=
  rfl

/-- Transposing `Matrix.lowerToeplitzHessenberg` recovers `Matrix.toeplitzHessenberg`. -/
@[simp, grind =]
theorem transpose_lowerToeplitzHessenberg (n : ℕ) (a : ℕ → R) :
    (lowerToeplitzHessenberg n a)ᵀ = toeplitzHessenberg n a :=
  rfl

/-- The `0 × 0` lower Toeplitz-Hessenberg matrix is `0`. -/
@[simp, grind =]
theorem lowerToeplitzHessenberg_zero (a : ℕ → R) : lowerToeplitzHessenberg 0 a = 0 :=
  Subsingleton.elim _ _

/-- Explicit `1 × 1` presentation of `Matrix.lowerToeplitzHessenberg`. -/
@[simp, grind =]
theorem lowerToeplitzHessenberg_one (a : ℕ → R) :
    lowerToeplitzHessenberg 1 a = Matrix.of ![![a 1]] := by
  ext i j
  fin_cases i
  fin_cases j
  simp

/-- Explicit `2 × 2` presentation of `Matrix.lowerToeplitzHessenberg`. -/
@[simp, grind =]
theorem lowerToeplitzHessenberg_two (a : ℕ → R) :
    lowerToeplitzHessenberg 2 a = Matrix.of ![![a 1, a 0], ![a 2, a 1]] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Any zero-preserving map commutes entrywise with `Matrix.lowerToeplitzHessenberg`. -/
@[simp, grind =]
theorem lowerToeplitzHessenberg_map {S : Type*} [Zero S] {f : R → S} (hf : f 0 = 0) (n : ℕ)
    (a : ℕ → R) :
    (lowerToeplitzHessenberg n a).map f = lowerToeplitzHessenberg n (f ∘ a) := by
  ext i j
  simp only [Matrix.map_apply, lowerToeplitzHessenberg_apply, Function.comp_apply]
  split_ifs <;> simp [hf]

end Basic

section Additive

variable {R : Type*}

/-- Pointwise addition of sequences corresponds to matrix addition of Toeplitz-Hessenberg
matrices. -/
theorem toeplitzHessenberg_add [AddMonoid R] (n : ℕ) (a b : ℕ → R) :
    toeplitzHessenberg n a + toeplitzHessenberg n b = toeplitzHessenberg n (a + b) := by
  ext i j
  simp only [Matrix.add_apply, toeplitzHessenberg_apply, Pi.add_apply]
  split_ifs <;> simp

/-- Pointwise negation of sequences corresponds to matrix negation of Toeplitz-Hessenberg
matrices. -/
theorem toeplitzHessenberg_neg [AddGroup R] (n : ℕ) (a : ℕ → R) :
    -toeplitzHessenberg n a = toeplitzHessenberg n (-a) := by
  ext i j
  simp only [Matrix.neg_apply, toeplitzHessenberg_apply, Pi.neg_apply]
  split_ifs <;> simp

/-- Pointwise subtraction of sequences corresponds to matrix subtraction of Toeplitz-Hessenberg
matrices. -/
theorem toeplitzHessenberg_sub [AddGroup R] (n : ℕ) (a b : ℕ → R) :
    toeplitzHessenberg n a - toeplitzHessenberg n b = toeplitzHessenberg n (a - b) := by
  ext i j
  simp only [Matrix.sub_apply, toeplitzHessenberg_apply, Pi.sub_apply]
  split_ifs <;> simp

/-- Pointwise scalar multiplication of sequences corresponds to scalar multiplication of
Toeplitz-Hessenberg matrices. -/
theorem toeplitzHessenberg_smul {M : Type*} [Zero R] [SMulZeroClass M R] (c : M) (n : ℕ)
    (a : ℕ → R) :
    c • toeplitzHessenberg n a = toeplitzHessenberg n (c • a) := by
  ext i j
  simp only [Matrix.smul_apply, toeplitzHessenberg_apply, Pi.smul_apply]
  split_ifs <;> simp

end Additive

/-! ### 2. Determinant basics and Laplace expansion recurrence -/

section LaplaceRecurrence

variable {R : Type*} [CommRing R]

/-- The determinant of `Matrix.lowerToeplitzHessenberg n a` equals the determinant of
`Matrix.toeplitzHessenberg n a`. -/
@[simp, grind =]
theorem det_lowerToeplitzHessenberg (n : ℕ) (a : ℕ → R) :
    (lowerToeplitzHessenberg n a).det = (toeplitzHessenberg n a).det := by
  rw [lowerToeplitzHessenberg_def, det_transpose]

/-- Determinant of the `0 × 0` Toeplitz-Hessenberg matrix. -/
theorem det_toeplitzHessenberg_zero (a : ℕ → R) : (toeplitzHessenberg 0 a).det = 1 :=
  det_isEmpty

/-- Determinant of the `1 × 1` Toeplitz-Hessenberg matrix. -/
theorem det_toeplitzHessenberg_one (a : ℕ → R) : (toeplitzHessenberg 1 a).det = a 1 := by
  rw [det_fin_one, toeplitzHessenberg_apply]
  simp

/-- Determinant of the `2 × 2` Toeplitz-Hessenberg matrix. -/
theorem det_toeplitzHessenberg_two (a : ℕ → R) :
    (toeplitzHessenberg 2 a).det = a 1 ^ 2 - a 0 * a 2 := by
  rw [toeplitzHessenberg_two, det_fin_two_of]
  ring

private lemma det_submatrix_succ_succAbove_toeplitzHessenberg (n : ℕ) (a : ℕ → R)
    (k : Fin (n + 1)) :
    ((toeplitzHessenberg (n + 1) a).submatrix Fin.succ k.succAbove).det =
      a 0 ^ k.val * (toeplitzHessenberg (n - k.val) a).det := by
  -- Step 1: Partition `Fin n` into `Fin k ⊕ Fin (n - k)` and identify `k.succAbove ∘ e`.
  let B : Matrix (Fin n) (Fin n) R :=
    (toeplitzHessenberg (n + 1) a).submatrix Fin.succ k.succAbove
  have hk : k.val + (n - k.val) = n := by omega
  let e : Fin k.val ⊕ Fin (n - k.val) ≃ Fin n := finSumFinEquiv.trans (finCongr hk)
  let U : Matrix (Fin k.val) (Fin k.val) R :=
    Matrix.of fun p q ↦ B (e (.inl p)) (e (.inl q))
  let V : Matrix (Fin k.val) (Fin (n - k.val)) R :=
    Matrix.of fun p q ↦ B (e (.inl p)) (e (.inr q))
  have he_inl : ∀ p : Fin k.val, (e (.inl p)).val = p.val := fun p ↦ by simp [e]
  have he_inr : ∀ q : Fin (n - k.val), (e (.inr q)).val = k.val + q.val := fun q ↦ by simp [e]
  have hsuccAbove_inl : ∀ q : Fin k.val, (k.succAbove (e (.inl q))).val = q.val := fun q ↦ by
    have hlt : (e (.inl q)).castSucc < k := by
      rw [Fin.lt_def, Fin.val_castSucc, he_inl]
      exact q.isLt
    rw [Fin.succAbove_of_castSucc_lt _ _ hlt, Fin.val_castSucc, he_inl]
  have hsuccAbove_inr : ∀ q : Fin (n - k.val),
      (k.succAbove (e (.inr q))).val = k.val + q.val + 1 := fun q ↦ by
    have hle : k ≤ (e (.inr q)).castSucc := by
      rw [Fin.le_def, Fin.val_castSucc, he_inr]
      omega
    rw [Fin.succAbove_of_le_castSucc _ _ hle, Fin.val_succ, he_inr]
  -- Step 2: Show `B.submatrix e e = fromBlocks U V 0 (toeplitzHessenberg (n - k) a)`.
  have hB_eq : B.submatrix e e = fromBlocks U V 0 (toeplitzHessenberg (n - k.val) a) := by
    ext (p | p) (q | q)
    · rfl
    · rfl
    · simp only [submatrix_apply, fromBlocks_apply₂₁, Matrix.zero_apply, B,
        toeplitzHessenberg_apply, Fin.val_succ, he_inr, hsuccAbove_inl]
      exact ite_eq_right (by have := q.isLt; omega)
    · simp only [submatrix_apply, fromBlocks_apply₂₂, B, toeplitzHessenberg_apply,
        Fin.val_succ, he_inr, hsuccAbove_inr]
      have hiff : k.val + p.val + 1 ≤ k.val + q.val + 1 + 1 ↔ p.val ≤ q.val + 1 := by omega
      have hsub : k.val + q.val + 1 + 1 - (k.val + p.val + 1) = q.val + 1 - p.val := by omega
      simp [hiff, hsub]
  -- Step 3: `U` is upper triangular with constant diagonal `a 0`, so `det U = a 0 ^ k`.
  have hU_tri : U.IsUpperTriangular := by
    intro p q hpq
    simp only [U, Matrix.of_apply, B, submatrix_apply, toeplitzHessenberg_apply,
      Fin.val_succ, he_inl, hsuccAbove_inl]
    exact ite_eq_right (by have : q.val < p.val := hpq; omega)
  have hU_diag : ∀ p : Fin k.val, U p p = a 0 := fun p ↦ by
    simp [U, B, he_inl, hsuccAbove_inl]
  have hU_det : U.det = a 0 ^ k.val := by
    rw [Matrix.det_of_isUpperTriangular hU_tri]
    simp [hU_diag]
  calc
    B.det = (B.submatrix e e).det := (det_submatrix_equiv_self e B).symm
    _ = (fromBlocks U V 0 (toeplitzHessenberg (n - k.val) a)).det := by rw [hB_eq]
    _ = U.det * (toeplitzHessenberg (n - k.val) a).det := det_fromBlocks_zero₂₁ _ _ _
    _ = a 0 ^ k.val * (toeplitzHessenberg (n - k.val) a).det := by rw [hU_det]

/-- **Laplace expansion recurrence for Toeplitz-Hessenberg determinants**: expanding along row `0`
yields
`det H_{n+1} = ∑ i ∈ Icc 1 (n + 1), (-1) ^ (i - 1) * a 0 ^ (i - 1) * a i * det H_{n+1-i}`. -/
theorem det_toeplitzHessenberg_succ (n : ℕ) (a : ℕ → R) :
    (toeplitzHessenberg (n + 1) a).det =
      ∑ i ∈ Finset.Icc 1 (n + 1),
        (-1 : R) ^ (i - 1) * a 0 ^ (i - 1) * a i * (toeplitzHessenberg (n + 1 - i) a).det := by
  rw [Matrix.det_succ_row_zero]
  have hrow0 : ∀ k : Fin (n + 1), toeplitzHessenberg (n + 1) a 0 k = a (k.val + 1) := fun k ↦ by
    simp [toeplitzHessenberg_apply]
  have hsum_fin :
      (∑ k : Fin (n + 1),
          (-1 : R) ^ k.val * toeplitzHessenberg (n + 1) a 0 k *
            ((toeplitzHessenberg (n + 1) a).submatrix Fin.succ k.succAbove).det) =
        ∑ k : Fin (n + 1),
          (-1 : R) ^ k.val * a 0 ^ k.val * a (k.val + 1) *
            (toeplitzHessenberg (n - k.val) a).det := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hrow0 k, det_submatrix_succ_succAbove_toeplitzHessenberg]
    ring
  rw [hsum_fin]
  refine Finset.sum_bij (fun k _ ↦ k.val + 1) ?_ ?_ ?_ ?_
  · intro k _
    rw [Finset.mem_Icc]
    exact ⟨Nat.succ_pos k.val, k.isLt⟩
  · intro k₁ _ k₂ _ h
    exact Fin.ext (Nat.succ.inj h)
  · intro i hi
    rw [Finset.mem_Icc] at hi
    refine ⟨⟨i - 1, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩
  · intro k _
    rw [Nat.add_sub_cancel, show n + 1 - (k.val + 1) = n - k.val by omega]

/-- **Laplace expansion recurrence for lower Toeplitz-Hessenberg determinants**. -/
theorem det_lowerToeplitzHessenberg_succ (n : ℕ) (a : ℕ → R) :
    (lowerToeplitzHessenberg (n + 1) a).det =
      ∑ i ∈ Finset.Icc 1 (n + 1),
        (-1 : R) ^ (i - 1) * a 0 ^ (i - 1) * a i *
          (lowerToeplitzHessenberg (n + 1 - i) a).det := by
  simp_rw [det_lowerToeplitzHessenberg]
  exact det_toeplitzHessenberg_succ n a

/-- Explicit `3 × 3` Toeplitz-Hessenberg determinant formula. -/
theorem det_toeplitzHessenberg_three (a : ℕ → R) :
    (toeplitzHessenberg 3 a).det = a 1 ^ 3 - 2 * a 0 * a 1 * a 2 + a 0 ^ 2 * a 3 := by
  rw [det_toeplitzHessenberg_succ 2 a, show Finset.Icc 1 (2 + 1) = {1, 2, 3} by decide]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  rw [show (2 + 1 - 1 : ℕ) = 2 by rfl, show (2 + 1 - 2 : ℕ) = 1 by rfl,
    show (2 + 1 - 3 : ℕ) = 0 by rfl, det_toeplitzHessenberg_two, det_toeplitzHessenberg_one,
    det_toeplitzHessenberg_zero]
  ring

/-- When the subdiagonal parameter `a 0` vanishes, `toeplitzHessenberg n a` is upper triangular
with constant diagonal `a 1`, so its determinant is `a 1 ^ n`. -/
theorem det_toeplitzHessenberg_subdiag_zero (n : ℕ) {a : ℕ → R} (ha0 : a 0 = 0) :
    (toeplitzHessenberg n a).det = a 1 ^ n := by
  have hut : (toeplitzHessenberg n a).IsUpperTriangular := by
    intro i j hij
    have hij' : j.val < i.val := hij
    by_cases hsub : i.val = j.val + 1
    · rw [toeplitzHessenberg_apply_subdiag a hsub, ha0]
    · exact toeplitzHessenberg_apply_gt a (by omega)
  rw [Matrix.det_of_isUpperTriangular hut]
  simp

end LaplaceRecurrence

/-! ### 3. Trudi's formula (composition forms) and Brioschi's formula -/

section TrudiComposition

variable {R : Type*} [CommRing R]

/-- **Trudi's determinant formula (positive-composition form)**: over any commutative ring `R` and
for every `n : ℕ`,
`det H_n = ∑ K ∈ Combinatorics.posCompositions n, (-a 0) ^ (n - K.length) * (K.map a).prod`. -/
theorem det_toeplitzHessenberg_eq_sum_posCompositions (n : ℕ) (a : ℕ → R) :
    (toeplitzHessenberg n a).det =
      ∑ K ∈ Combinatorics.posCompositions n, (-a 0) ^ (n - K.length) * (K.map a).prod := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      simp
    | succ m =>
      rw [det_toeplitzHessenberg_succ,
        Combinatorics.sum_posCompositions_cons (Nat.succ_pos m)]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_Icc] at hi
      have hsub_lt : m + 1 - i < m + 1 := by omega
      rw [ih (m + 1 - i) hsub_lt, Finset.mul_sum]
      refine Finset.sum_congr rfl fun L hL ↦ ?_
      have hL_len : L.length ≤ m + 1 - i :=
        Combinatorics.length_le_of_mem_posCompositions hL
      have hexp : m + 1 - (i :: L).length = (i - 1) + (m + 1 - i - L.length) := by
        simp only [List.length_cons]
        omega
      rw [hexp, pow_add, List.map_cons, List.prod_cons, show (-a 0) ^ (i - 1) =
          (-1 : R) ^ (i - 1) * a 0 ^ (i - 1) by rw [← mul_pow, neg_one_mul]]
      ring

/-- **Trudi's determinant formula (length-stratified composition form)**: for every `1 ≤ n`,
`det H_n = ∑ k ∈ Icc 1 n, (-a 0) ^ (n - k) * ∑ K ∈ posCompositionsOfLength k n, (K.map a).prod`.
-/
theorem det_toeplitzHessenberg_eq_sum_posCompositionsOfLength {n : ℕ} (hn : 1 ≤ n) (a : ℕ → R) :
    (toeplitzHessenberg n a).det =
      ∑ k ∈ Finset.Icc 1 n,
        (-a 0) ^ (n - k) *
          ∑ K ∈ Combinatorics.posCompositionsOfLength k n, (K.map a).prod := by
  rw [det_toeplitzHessenberg_eq_sum_posCompositions,
    Combinatorics.sum_posCompositions_eq_sum_posCompositionsOfLength]
  have hrange : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
    ext k
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [hrange, Finset.sum_insert (by simp),
    Combinatorics.posCompositionsOfLength_zero_left, ite_eq_right (by omega), Finset.sum_empty,
    zero_add]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun K hK ↦ ?_
  rw [(Combinatorics.mem_posCompositionsOfLength_iff.mp hK).1]

/-- **Brioschi's determinant formula** (`a 0 = 1` specialization of Trudi's formula):
`det H_n = ∑ K ∈ Combinatorics.posCompositions n, (-1) ^ (n - K.length) * (K.map a).prod`. -/
theorem det_toeplitzHessenberg_one_left {a : ℕ → R} (ha0 : a 0 = 1) (n : ℕ) :
    (toeplitzHessenberg n a).det =
      ∑ K ∈ Combinatorics.posCompositions n, (-1 : R) ^ (n - K.length) * (K.map a).prod := by
  rw [det_toeplitzHessenberg_eq_sum_posCompositions, ha0]

/-- **Brioschi's determinant formula (length-stratified composition form)** for `1 ≤ n`. -/
theorem det_toeplitzHessenberg_one_left_eq_sum_posCompositionsOfLength {a : ℕ → R}
    (ha0 : a 0 = 1) {n : ℕ} (hn : 1 ≤ n) :
    (toeplitzHessenberg n a).det =
      ∑ k ∈ Finset.Icc 1 n,
        (-1 : R) ^ (n - k) *
          ∑ K ∈ Combinatorics.posCompositionsOfLength k n, (K.map a).prod := by
  rw [det_toeplitzHessenberg_eq_sum_posCompositionsOfLength hn a, ha0]

/-- Unsigned (`a 0 = -1`) specialization of Trudi's formula:
`det H_n = ∑ K ∈ Combinatorics.posCompositions n, (K.map a).prod`. -/
theorem det_toeplitzHessenberg_neg_one_left {a : ℕ → R} (ha0 : a 0 = -1) (n : ℕ) :
    (toeplitzHessenberg n a).det =
      ∑ K ∈ Combinatorics.posCompositions n, (K.map a).prod := by
  rw [det_toeplitzHessenberg_eq_sum_posCompositions, ha0, neg_neg]
  simp

end TrudiComposition

/-! ### 4. Partition multiplicity vectors and Trudi's multinomial/factorial forms -/

section PartitionMultiplicities

/-- The finite set of integer-partition multiplicity vectors `k : Fin n → ℕ` of weight `n`,
satisfying `∑ i : Fin n, (i.val + 1) * k i = n` (where `k i` records the multiplicity of part
`i.val + 1`). -/
@[expose]
def partitionMultiplicities (n : ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset fun _ : Fin n ↦ Finset.range (n + 1)).filter
    fun k ↦ ∑ i : Fin n, (i.val + 1) * k i = n

/-- Definitional expansion of `Matrix.partitionMultiplicities`. -/
theorem partitionMultiplicities_def (n : ℕ) :
    partitionMultiplicities n =
      (Fintype.piFinset fun _ : Fin n ↦ Finset.range (n + 1)).filter
        fun k ↦ ∑ i : Fin n, (i.val + 1) * k i = n :=
  rfl

/-- Membership characterization for `Matrix.partitionMultiplicities n`. -/
@[simp, grind =]
theorem mem_partitionMultiplicities_iff {n : ℕ} {k : Fin n → ℕ} :
    k ∈ partitionMultiplicities n ↔ ∑ i : Fin n, (i.val + 1) * k i = n := by
  simp only [partitionMultiplicities, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
  refine ⟨fun h ↦ h.2, fun hw ↦ ⟨fun i ↦ ?_, hw⟩⟩
  have hle : k i ≤ ∑ j : Fin n, (j.val + 1) * k j := by
    calc k i ≤ (i.val + 1) * k i := Nat.le_mul_of_pos_left (k i) (Nat.succ_pos i.val)
      _ ≤ ∑ j : Fin n, (j.val + 1) * k j :=
          Finset.single_le_sum (f := fun j : Fin n ↦ (j.val + 1) * k j)
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  omega

/-- The finite set of integer-partition multiplicity vectors `k : Fin n → ℕ` of weight `n` and
exact total part count `∑ i : Fin n, k i = l`. -/
@[expose]
def partitionMultiplicitiesOfSum (l n : ℕ) : Finset (Fin n → ℕ) :=
  (partitionMultiplicities n).filter fun k ↦ ∑ i : Fin n, k i = l

/-- Definitional expansion of `Matrix.partitionMultiplicitiesOfSum`. -/
theorem partitionMultiplicitiesOfSum_def (l n : ℕ) :
    partitionMultiplicitiesOfSum l n =
      (partitionMultiplicities n).filter fun k ↦ ∑ i : Fin n, k i = l :=
  rfl

/-- Membership characterization for `Matrix.partitionMultiplicitiesOfSum l n`. -/
@[simp, grind =]
theorem mem_partitionMultiplicitiesOfSum_iff {l n : ℕ} {k : Fin n → ℕ} :
    k ∈ partitionMultiplicitiesOfSum l n ↔
      ∑ i : Fin n, (i.val + 1) * k i = n ∧ ∑ i : Fin n, k i = l := by
  simp only [partitionMultiplicitiesOfSum, Finset.mem_filter, mem_partitionMultiplicities_iff]

/-- Every multiplicity vector `k ∈ partitionMultiplicities n` has total part count at most `n`. -/
theorem sum_le_of_mem_partitionMultiplicities {n : ℕ} {k : Fin n → ℕ}
    (hk : k ∈ partitionMultiplicities n) : ∑ i : Fin n, k i ≤ n := by
  rw [mem_partitionMultiplicities_iff] at hk
  calc ∑ i : Fin n, k i ≤ ∑ i : Fin n, (i.val + 1) * k i :=
        Finset.sum_le_sum fun i _ ↦ Nat.le_mul_of_pos_left (k i) (Nat.succ_pos i.val)
    _ = n := hk

/-- There is a unique partition multiplicity vector of `0`, namely the empty vector `0`. -/
@[simp]
theorem partitionMultiplicities_zero : partitionMultiplicities 0 = {0} := by
  ext k
  simp [Subsingleton.elim k 0]

/-- For `1 ≤ n`, there are no partition multiplicity vectors of weight `n` with `0` parts. -/
theorem partitionMultiplicitiesOfSum_zero_left {n : ℕ} (hn : 1 ≤ n) :
    partitionMultiplicitiesOfSum 0 n = ∅ := by
  ext k
  simp only [mem_partitionMultiplicitiesOfSum_iff, Finset.notMem_empty, iff_false]
  rintro ⟨hw, hl⟩
  rw [Finset.sum_eq_zero_iff] at hl
  have hw0 : ∑ i : Fin n, (i.val + 1) * k i = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by rw [hl i hi, mul_zero]
  omega

/-- The partition multiplicity vectors of `0` with `l` parts are `{0}` if `l = 0` and empty
otherwise. -/
@[simp]
theorem partitionMultiplicitiesOfSum_zero_right (l : ℕ) :
    partitionMultiplicitiesOfSum l 0 = if l = 0 then {0} else ∅ := by
  ext k
  split_ifs with hl
  · subst hl
    simp [Subsingleton.elim k 0]
  · simp only [mem_partitionMultiplicitiesOfSum_iff, Finset.notMem_empty, iff_false]
    rintro ⟨_, heq⟩
    exact hl heq.symm

/-- Grouping positive compositions of `n` of length `l` by part multiplicities equates the
composition product sum with the multinomial sum over `partitionMultiplicitiesOfSum l n`. -/
theorem sum_posCompositionsOfLength_eq_sum_partitionMultiplicitiesOfSum {R : Type*}
    [CommSemiring R] (l n : ℕ) (a : ℕ → R) :
    ∑ K ∈ Combinatorics.posCompositionsOfLength l n, (K.map a).prod =
      ∑ k ∈ partitionMultiplicitiesOfSum l n,
        (Nat.multinomial Finset.univ k : R) * ∏ i : Fin n, a (i.val + 1) ^ k i := by
  -- Step 1: Define the truncated generating polynomial `F = ∑_{i < n} a_{i+1} X^{i+1}`.
  let F : PowerSeries R :=
    ∑ i : Fin n, PowerSeries.C (a (i.val + 1)) * PowerSeries.X ^ (i.val + 1)
  have hF0 : PowerSeries.constantCoeff F = 0 := by
    simp [F]
  have hF_coeff : ∀ r : ℕ, 1 ≤ r → r ≤ n → PowerSeries.coeff r F = a r := by
    intro r hr1 hrn
    simp only [F, map_sum, PowerSeries.coeff_C_mul_X_pow]
    have hidx : ⟨r - 1, by omega⟩ ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ _
    rw [Finset.sum_eq_single ⟨r - 1, by omega⟩]
    · simp [show r - 1 + 1 = r by omega]
    · intro i _ hi
      rw [ite_eq_right]
      intro heq
      exact hi (Fin.ext (by dsimp; omega))
    · intro hmem
      exact absurd hidx hmem
  -- Step 2: Expand `coeff n (F ^ l)` over length-`l` positive compositions of `n`.
  have hLHS : PowerSeries.coeff n (F ^ l) =
      ∑ K ∈ Combinatorics.posCompositionsOfLength l n, (K.map a).prod := by
    rw [Combinatorics.coeff_pow_powerSeries_eq_sum_posCompositionsOfLength hF0 l n]
    refine Finset.sum_congr rfl fun K hK ↦ ?_
    congr 1
    refine List.map_congr_left fun r hr ↦ ?_
    have hmem := Combinatorics.mem_posCompositionsOfLength_iff.mp hK
    have hr1 : 1 ≤ r := hmem.2.1 r hr
    have hrn : r ≤ n := hmem.2.2 ▸ List.le_sum_of_mem hr
    exact hF_coeff r hr1 hrn
  -- Step 3: Expand `coeff n (F ^ l)` by the multinomial theorem and match `X^n` terms.
  have hRHS : PowerSeries.coeff n (F ^ l) =
      ∑ k ∈ partitionMultiplicitiesOfSum l n,
        (Nat.multinomial Finset.univ k : R) * ∏ i : Fin n, a (i.val + 1) ^ k i := by
    rw [show F ^ l =
        ∑ k ∈ Finset.piAntidiag (Finset.univ : Finset (Fin n)) l,
          (Nat.multinomial Finset.univ k : PowerSeries R) *
            ∏ i : Fin n, (PowerSeries.C (a (i.val + 1)) * PowerSeries.X ^ (i.val + 1)) ^ k i from
        Finset.sum_pow_eq_sum_piAntidiag Finset.univ
          (fun i : Fin n ↦ PowerSeries.C (a (i.val + 1)) * PowerSeries.X ^ (i.val + 1)) l]
    rw [map_sum]
    have hterm : ∀ k : Fin n → ℕ,
        PowerSeries.coeff n
            ((Nat.multinomial Finset.univ k : PowerSeries R) *
              ∏ i : Fin n,
                (PowerSeries.C (a (i.val + 1)) * PowerSeries.X ^ (i.val + 1)) ^ k i) =
          if ∑ i : Fin n, (i.val + 1) * k i = n then
            (Nat.multinomial Finset.univ k : R) * ∏ i : Fin n, a (i.val + 1) ^ k i
          else 0 := by
      intro k
      have hprod_term :
          (Nat.multinomial Finset.univ k : PowerSeries R) *
              ∏ i : Fin n,
                (PowerSeries.C (a (i.val + 1)) * PowerSeries.X ^ (i.val + 1)) ^ k i =
            PowerSeries.C ((Nat.multinomial Finset.univ k : R) *
                ∏ i : Fin n, a (i.val + 1) ^ k i) *
              PowerSeries.X ^ (∑ i : Fin n, (i.val + 1) * k i) := by
        simp_rw [mul_pow, Finset.prod_mul_distrib, ← map_pow, ← map_prod, ← pow_mul,
          Finset.prod_pow_eq_pow_sum]
        rw [← map_natCast PowerSeries.C, ← mul_assoc, ← map_mul]
      rw [hprod_term, PowerSeries.coeff_C_mul_X_pow]
      by_cases hw : ∑ i : Fin n, (i.val + 1) * k i = n
      · rw [ite_eq_left hw.symm, ite_eq_left hw]
      · rw [ite_eq_right (Ne.symm hw), ite_eq_right hw]
    simp_rw [hterm, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext k
    simp only [Finset.mem_filter, Finset.mem_piAntidiag, Finset.mem_univ, implies_true, and_true,
      mem_partitionMultiplicitiesOfSum_iff]
    tauto
  exact hLHS.symm.trans hRHS

section CommRing

variable {R : Type*} [CommRing R]

/-- **Trudi's determinant formula (multinomial form)**: over any commutative ring `R` and for
every `n : ℕ`,
`det H_n = ∑ k ∈ partitionMultiplicities n,
  (-a 0) ^ (n - ∑ i, k i) * (Nat.multinomial Finset.univ k : R) * ∏ i, a (i.val + 1) ^ k i`. -/
theorem det_toeplitzHessenberg_eq_sum_partitionMultiplicities (n : ℕ) (a : ℕ → R) :
    (toeplitzHessenberg n a).det =
      ∑ k ∈ partitionMultiplicities n,
        (-a 0) ^ (n - ∑ i : Fin n, k i) * (Nat.multinomial Finset.univ k : R) *
          ∏ i : Fin n, a (i.val + 1) ^ k i := by
  -- Step 1: Stratify the composition form of Trudi's formula by length `l ∈ {0, ..., n}`.
  rw [det_toeplitzHessenberg_eq_sum_posCompositions,
    Combinatorics.sum_posCompositions_eq_sum_posCompositionsOfLength]
  have hstrat : ∀ l ∈ Finset.range (n + 1),
      (∑ K ∈ Combinatorics.posCompositionsOfLength l n,
          (-a 0) ^ (n - K.length) * (K.map a).prod) =
        ∑ k ∈ partitionMultiplicitiesOfSum l n,
          (-a 0) ^ (n - ∑ i : Fin n, k i) * (Nat.multinomial Finset.univ k : R) *
            ∏ i : Fin n, a (i.val + 1) ^ k i := by
    intro l _
    calc
      ∑ K ∈ Combinatorics.posCompositionsOfLength l n,
          (-a 0) ^ (n - K.length) * (K.map a).prod
        = ∑ K ∈ Combinatorics.posCompositionsOfLength l n,
            (-a 0) ^ (n - l) * (K.map a).prod := by
            refine Finset.sum_congr rfl fun K hK ↦ ?_
            rw [(Combinatorics.mem_posCompositionsOfLength_iff.mp hK).1]
      _ = (-a 0) ^ (n - l) *
            ∑ K ∈ Combinatorics.posCompositionsOfLength l n, (K.map a).prod := by
            rw [Finset.mul_sum]
      _ = (-a 0) ^ (n - l) *
            ∑ k ∈ partitionMultiplicitiesOfSum l n,
              (Nat.multinomial Finset.univ k : R) * ∏ i : Fin n, a (i.val + 1) ^ k i := by
            rw [sum_posCompositionsOfLength_eq_sum_partitionMultiplicitiesOfSum]
      _ = ∑ k ∈ partitionMultiplicitiesOfSum l n,
            (-a 0) ^ (n - ∑ i : Fin n, k i) * (Nat.multinomial Finset.univ k : R) *
              ∏ i : Fin n, a (i.val + 1) ^ k i := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            rw [(mem_partitionMultiplicitiesOfSum_iff.mp hk).2, mul_assoc]
  -- Step 2: Reassemble the disjoint fibers `partitionMultiplicitiesOfSum l n` into
  -- `partitionMultiplicities n`.
  rw [Finset.sum_congr rfl hstrat, ← Finset.sum_biUnion]
  · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext k
    simp only [Finset.mem_biUnion, Finset.mem_range, mem_partitionMultiplicitiesOfSum_iff,
      mem_partitionMultiplicities_iff]
    refine ⟨fun ⟨_, _, hw, _⟩ ↦ hw, fun hw ↦ ?_⟩
    have hle : ∑ i : Fin n, k i ≤ n :=
      sum_le_of_mem_partitionMultiplicities (mem_partitionMultiplicities_iff.mpr hw)
    exact ⟨∑ i : Fin n, k i, by omega, hw, rfl⟩
  · intro l₁ _ l₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro k h₁ h₂
    rw [mem_partitionMultiplicitiesOfSum_iff] at h₁ h₂
    exact hne (h₁.2.symm.trans h₂.2)

/-- **Trudi's determinant formula (length-stratified multinomial form)** for `1 ≤ n`. -/
theorem det_toeplitzHessenberg_eq_sum_partitionMultiplicitiesOfSum {n : ℕ} (hn : 1 ≤ n)
    (a : ℕ → R) :
    (toeplitzHessenberg n a).det =
      ∑ l ∈ Finset.Icc 1 n,
        (-a 0) ^ (n - l) *
          ∑ k ∈ partitionMultiplicitiesOfSum l n,
            (Nat.multinomial Finset.univ k : R) * ∏ i : Fin n, a (i.val + 1) ^ k i := by
  rw [det_toeplitzHessenberg_eq_sum_posCompositionsOfLength hn a]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [sum_posCompositionsOfLength_eq_sum_partitionMultiplicitiesOfSum]

/-- **Brioschi's determinant formula (multinomial form)** (`a 0 = 1` specialization). -/
theorem det_toeplitzHessenberg_one_left_eq_sum_partitionMultiplicities {a : ℕ → R}
    (ha0 : a 0 = 1) (n : ℕ) :
    (toeplitzHessenberg n a).det =
      ∑ k ∈ partitionMultiplicities n,
        (-1 : R) ^ (n - ∑ i : Fin n, k i) * (Nat.multinomial Finset.univ k : R) *
          ∏ i : Fin n, a (i.val + 1) ^ k i := by
  rw [det_toeplitzHessenberg_eq_sum_partitionMultiplicities, ha0]

end CommRing

section QAlgebraFactorial

/-- **Trudi's determinant formula (factorial form)** over any field `R` carrying `[Algebra ℚ R]`:
each multinomial coefficient expands as `(∑ i, k i)! / ∏ i, (k i)!`. -/
theorem det_toeplitzHessenberg_eq_sum_factorial {R : Type*} [Field R] [Algebra ℚ R] (n : ℕ)
    (a : ℕ → R) :
    (toeplitzHessenberg n a).det =
      ∑ k ∈ partitionMultiplicities n,
        (-a 0) ^ (n - ∑ i : Fin n, k i) *
          (((∑ i : Fin n, k i).factorial : R) * (∏ i : Fin n, a (i.val + 1) ^ k i) /
            (∏ i : Fin n, ((k i).factorial : R))) := by
  have hcz : CharZero R := algebraRat.charZero R
  rw [det_toeplitzHessenberg_eq_sum_partitionMultiplicities]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hdenom_ne : (∏ i : Fin n, ((k i).factorial : R)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro i _
    exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k i))
  have hspec :
      (∏ i : Fin n, ((k i).factorial : R)) * (Nat.multinomial Finset.univ k : R) =
        ((∑ i : Fin n, k i).factorial : R) := by
    exact_mod_cast Nat.multinomial_spec Finset.univ k
  have hmult :
      (Nat.multinomial Finset.univ k : R) =
        ((∑ i : Fin n, k i).factorial : R) / (∏ i : Fin n, ((k i).factorial : R)) :=
    eq_div_of_mul_eq hdenom_ne (by rw [mul_comm, hspec])
  rw [hmult, mul_assoc]
  congr 1
  exact div_mul_eq_mul_div _ _ _

/-- **Brioschi's determinant formula (factorial form)** (`a 0 = 1` specialization) over any field
`R` carrying `[Algebra ℚ R]`. -/
theorem det_toeplitzHessenberg_one_left_eq_sum_factorial {R : Type*} [Field R] [Algebra ℚ R]
    {a : ℕ → R} (ha0 : a 0 = 1) (n : ℕ) :
    (toeplitzHessenberg n a).det =
      ∑ k ∈ partitionMultiplicities n,
        (-1 : R) ^ (n - ∑ i : Fin n, k i) *
          (((∑ i : Fin n, k i).factorial : R) * (∏ i : Fin n, a (i.val + 1) ^ k i) /
            (∏ i : Fin n, ((k i).factorial : R))) := by
  rw [det_toeplitzHessenberg_eq_sum_factorial, ha0]

end QAlgebraFactorial

end PartitionMultiplicities

/-! ### 5. Concrete non-vacuity and sharpness witnesses over `ℤ` and `ℚ` -/

section Witnesses

/-- Nontrivial `2 × 2` integer witness with `a 0 = 2`, `a 1 = 3`, `a 2 = 5`:
`det H_2 = 3^2 - 2 * 5 = -1`, matching `lowerToeplitzHessenberg`, Trudi's composition sum, and
Trudi's multinomial sum. -/
theorem det_toeplitzHessenberg_fin_two_int_witness :
    let a : ℕ → ℤ := fun
      | 0 => 2
      | 1 => 3
      | 2 => 5
      | _ => 0
    (toeplitzHessenberg 2 a).det = -1 ∧
      (lowerToeplitzHessenberg 2 a).det = -1 ∧
      (∑ K ∈ Combinatorics.posCompositions 2, (-a 0) ^ (2 - K.length) * (K.map a).prod) = -1 ∧
      (∑ k ∈ partitionMultiplicities 2,
        (-a 0) ^ (2 - ∑ i : Fin 2, k i) * (Nat.multinomial Finset.univ k : ℤ) *
          ∏ i : Fin 2, a (i.val + 1) ^ k i) = -1 := by
  intro a
  have hdet : (toeplitzHessenberg 2 a).det = -1 := by
    rw [det_toeplitzHessenberg_two]
    norm_num [a]
  refine ⟨hdet, ?_, ?_, ?_⟩
  · rwa [det_lowerToeplitzHessenberg]
  · rw [← det_toeplitzHessenberg_eq_sum_posCompositions, hdet]
  · rw [← det_toeplitzHessenberg_eq_sum_partitionMultiplicities, hdet]

/-- Nontrivial `3 × 3` integer witness with `a 0 = 2`, `a 1 = 3`, `a 2 = 1`, `a 3 = 5`:
`det H_3 = 35 ≠ 0`, matching `lowerToeplitzHessenberg`, Trudi's composition sum, and Trudi's
multinomial sum, and strictly separating Trudi's formula (`35`) from the unit-subdiagonal Brioschi
sum (`26`) when `a 0 ≠ 1`. -/
theorem det_toeplitzHessenberg_fin_three_int_witness :
    let a : ℕ → ℤ := fun
      | 0 => 2
      | 1 => 3
      | 2 => 1
      | 3 => 5
      | _ => 0
    (toeplitzHessenberg 3 a).det = 35 ∧
      (lowerToeplitzHessenberg 3 a).det = 35 ∧
      (∑ K ∈ Combinatorics.posCompositions 3, (-a 0) ^ (3 - K.length) * (K.map a).prod) = 35 ∧
      (∑ k ∈ partitionMultiplicities 3,
        (-a 0) ^ (3 - ∑ i : Fin 3, k i) * (Nat.multinomial Finset.univ k : ℤ) *
          ∏ i : Fin 3, a (i.val + 1) ^ k i) = 35 ∧
      (∑ K ∈ Combinatorics.posCompositions 3, (-1 : ℤ) ^ (3 - K.length) * (K.map a).prod) = 26 := by
  intro a
  have hdet : (toeplitzHessenberg 3 a).det = 35 := by
    rw [det_toeplitzHessenberg_three]
    norm_num [a]
  refine ⟨hdet, ?_, ?_, ?_, ?_⟩
  · rwa [det_lowerToeplitzHessenberg]
  · rw [← det_toeplitzHessenberg_eq_sum_posCompositions, hdet]
  · rw [← det_toeplitzHessenberg_eq_sum_partitionMultiplicities, hdet]
  · rw [Combinatorics.posCompositions_three, Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    norm_num [a]

/-- Concrete `3 × 3` integer witness for Brioschi's formula with `a 0 = 1`, `a 1 = 3`, `a 2 = 1`,
`a 3 = 5`, evaluating to `26`. -/
theorem det_toeplitzHessenberg_one_left_fin_three_int_witness :
    let a : ℕ → ℤ := fun
      | 0 => 1
      | 1 => 3
      | 2 => 1
      | 3 => 5
      | _ => 0
    (toeplitzHessenberg 3 a).det = 26 ∧
      (∑ K ∈ Combinatorics.posCompositions 3, (-1 : ℤ) ^ (3 - K.length) * (K.map a).prod) = 26 := by
  intro a
  have hdet : (toeplitzHessenberg 3 a).det = 26 := by
    rw [det_toeplitzHessenberg_three]
    norm_num [a]
  refine ⟨hdet, ?_⟩
  rw [← det_toeplitzHessenberg_one_left (show a 0 = 1 by rfl), hdet]

/-- Concrete `3 × 3` rational witness for `det_toeplitzHessenberg_eq_sum_factorial` with
`a 0 = 2`, `a 1 = 1 / 2`, `a 2 = 3 / 4`, `a 3 = 5 / 8`: `det H_3 = 9 / 8`. -/
theorem det_toeplitzHessenberg_fin_three_rat_factorial_witness :
    let a : ℕ → ℚ := fun
      | 0 => 2
      | 1 => 1 / 2
      | 2 => 3 / 4
      | 3 => 5 / 8
      | _ => 0
    (toeplitzHessenberg 3 a).det = 9 / 8 ∧
      (∑ k ∈ partitionMultiplicities 3,
        (-a 0) ^ (3 - ∑ i : Fin 3, k i) *
          (((∑ i : Fin 3, k i).factorial : ℚ) * (∏ i : Fin 3, a (i.val + 1) ^ k i) /
            (∏ i : Fin 3, ((k i).factorial : ℚ)))) = 9 / 8 := by
  intro a
  have hdet : (toeplitzHessenberg 3 a).det = 9 / 8 := by
    rw [det_toeplitzHessenberg_three]
    norm_num [a]
  refine ⟨hdet, ?_⟩
  rw [← det_toeplitzHessenberg_eq_sum_factorial, hdet]

/-- Sharpness of `1 ≤ n` in `det_toeplitzHessenberg_eq_sum_posCompositionsOfLength` and
`det_toeplitzHessenberg_eq_sum_partitionMultiplicitiesOfSum`: at `n = 0`, the `0 × 0` determinant is
`1` whereas the empty sum over `Finset.Icc 1 0` is `0`. -/
theorem det_toeplitzHessenberg_zero_ne_sum_Icc (a : ℕ → ℤ) :
    (toeplitzHessenberg 0 a).det ≠
      ∑ k ∈ Finset.Icc 1 0,
        (-a 0) ^ (0 - k) * ∑ K ∈ Combinatorics.posCompositionsOfLength k 0, (K.map a).prod := by
  rw [det_toeplitzHessenberg_zero]
  simp

end Witnesses

end Matrix
