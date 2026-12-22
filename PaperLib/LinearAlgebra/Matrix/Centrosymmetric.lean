/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.LinearAlgebra.Matrix.ShiftMatrix.Basic
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.UnitaryGroup

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Block

/-!
# Centrosymmetric Matrices, Even/Odd Block Characterizations, and Aitken Determinant Factorization

This module develops reusable theory for centrosymmetric square matrices `Matrix.IsCentrosymmetric`
on `Fin n`, building on `PaperLib.Matrix.reversal` from
`PaperLib.LinearAlgebra.Matrix.ShiftMatrix.Basic`, row/column block partitions from
`Mathlib.Data.Matrix.ColumnRowPartitioned`, and block unitary group lemmas from
`TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Block`:

1. **Centrosymmetry and reversal involution algebra**:
   `Matrix.IsCentrosymmetric` (`∀ i j, M i j = M i.rev j.rev`), closure under `0`, `1`, `+`, `-`,
   `sub`, `•`, `ᵀ`, `ᴴ`, `*`, and `PaperLib.Matrix.reversal`; submatrix and
   `PaperLib.Matrix.reversal` commutation characterizations
   (`Matrix.isCentrosymmetric_iff_submatrix_rev`, `Matrix.isCentrosymmetric_iff_mul_reversal`,
   `Matrix.isCentrosymmetric_iff_reversal_mul_reversal`) and unit/unitarity/determinant identities
   for `PaperLib.Matrix.reversal` (`Matrix.isUnit_reversal`, `Matrix.reversal_mem_unitaryGroup`,
   `Matrix.reversal_mem_unitary`, `Matrix.det_reversal_mul_det_reversal`,
   `Matrix.det_reversal_mul_mul_reversal`).
2. **Even and odd block splits and block characterizations**:
   canonical index equivalences `Matrix.evenBlockEquiv` and `Matrix.oddBlockEquiv` interacting
   cleanly with `Fin.rev`, block matrix constructors `Matrix.evenBlockMatrix` and
   `Matrix.oddBlockMatrix` with full evaluation, multiplication, determinant, conjugate-transpose,
   unit, unitarity, and `toBlocks` recovery APIs, and sharp block characterizations of
   centrosymmetry in even (`2 * m`) and odd (`2 * m + 1`) dimensions
   (`Matrix.isCentrosymmetric_evenBlockMatrix_iff`, `Matrix.isCentrosymmetric_even_iff`,
   `Matrix.isCentrosymmetric_oddBlockMatrix_iff`, `Matrix.isCentrosymmetric_odd_iff`).
3. **Characteristic-free Aitken determinant factorization**:
   explicit unitriangular block shear reductions using `±PaperLib.Matrix.reversal` proving
   `Matrix.det_evenBlockMatrix_of_isCentrosymmetric` and
   `Matrix.det_oddBlockMatrix_of_isCentrosymmetric` over arbitrary commutative rings `[CommRing R]`
   (without assuming `IsUnit (2 : R)` or field structure).

## Main declarations

* `Matrix.IsCentrosymmetric`, `Matrix.isCentrosymmetric_iff_submatrix_rev`,
  `Matrix.isCentrosymmetric_iff_mul_reversal`, `Matrix.isCentrosymmetric_iff_reversal_mul_reversal`:
  centrosymmetry predicate and its submatrix / commutation characterizations.
* `Matrix.isUnit_reversal`, `Matrix.reversal_mem_unitaryGroup`, `Matrix.reversal_mem_unitary`,
  `Matrix.det_reversal_mul_det_reversal`, `Matrix.det_reversal_mul_mul_reversal`:
  invertibility, unitarity, and determinant conjugation laws for `PaperLib.Matrix.reversal`.
* `Matrix.evenBlockEquiv`, `Matrix.evenBlockMatrix`, `Matrix.evenBlockMatrix_toBlocks`,
  `Matrix.isCentrosymmetric_evenBlockMatrix_iff`, `Matrix.isCentrosymmetric_even_iff`:
  even-dimension block decomposition and characterization of centrosymmetric matrices.
* `Matrix.oddBlockEquiv`, `Matrix.oddBlockMatrix`, `Matrix.oddBlockMatrix_toBlocks`,
  `Matrix.isCentrosymmetric_oddBlockMatrix_iff`, `Matrix.isCentrosymmetric_odd_iff`:
  odd-dimension block decomposition and characterization of centrosymmetric matrices.
* `Matrix.det_evenBlockMatrix_of_isCentrosymmetric`,
  `Matrix.det_oddBlockMatrix_of_isCentrosymmetric`:
  characteristic-free Aitken determinant factorizations over any commutative ring.

## References

* Benjamín A. Itzá-Ortiz, Rubén A. Martínez-Avendaño, *Matrices similar to centrosymmetric
  matrices*, arXiv:2210.04594 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace Matrix

open PaperLib.Matrix (reversal reversal_apply reversal_transpose reversal_mul_apply
  mul_reversal_apply reversal_mul_mul_reversal reversal_mul_self)

/-! ### 1. Centrosymmetric matrices and reversal involution algebra -/

section IsCentrosymmetricBasic

variable {n : ℕ} {α : Type*}

/-- A square matrix `M : Matrix (Fin n) (Fin n) α` is centrosymmetric if it is invariant under
simultaneous reversal of rows and columns: `M i j = M i.rev j.rev` for all `i, j : Fin n`. -/
@[expose] def IsCentrosymmetric (M : Matrix (Fin n) (Fin n) α) : Prop :=
  ∀ i j : Fin n, M i j = M i.rev j.rev

/-- Definitional expansion of `Matrix.IsCentrosymmetric`. -/
theorem isCentrosymmetric_def (M : Matrix (Fin n) (Fin n) α) :
    M.IsCentrosymmetric ↔ ∀ i j : Fin n, M i j = M i.rev j.rev :=
  Iff.rfl

/-- Entrywise application of `Matrix.IsCentrosymmetric`. -/
theorem IsCentrosymmetric.apply {M : Matrix (Fin n) (Fin n) α} (hM : M.IsCentrosymmetric)
    (i j : Fin n) : M i j = M i.rev j.rev :=
  hM i j

/-- A matrix is centrosymmetric iff reversing both row and column indices leaves it unchanged. -/
theorem isCentrosymmetric_iff_submatrix_rev (M : Matrix (Fin n) (Fin n) α) :
    M.IsCentrosymmetric ↔ M.submatrix Fin.rev Fin.rev = M := by
  constructor
  · intro hM
    ext i j
    rw [submatrix_apply]
    exact (hM i j).symm
  · intro hM i j
    have hij := congrFun (congrFun hM i) j
    rw [submatrix_apply] at hij
    exact hij.symm

/-- The zero matrix is centrosymmetric. -/
@[simp]
theorem isCentrosymmetric_zero [Zero α] :
    (0 : Matrix (Fin n) (Fin n) α).IsCentrosymmetric := fun _ _ ↦ rfl

/-- The identity matrix is centrosymmetric. -/
@[simp]
theorem isCentrosymmetric_one [Zero α] [One α] :
    (1 : Matrix (Fin n) (Fin n) α).IsCentrosymmetric := by
  intro i j
  simp only [Matrix.one_apply, Fin.rev_inj]

/-- Sum of two centrosymmetric matrices is centrosymmetric. -/
theorem IsCentrosymmetric.add [Add α] {M N : Matrix (Fin n) (Fin n) α}
    (hM : M.IsCentrosymmetric) (hN : N.IsCentrosymmetric) : (M + N).IsCentrosymmetric :=
  fun i j ↦ by simp only [Matrix.add_apply, hM i j, hN i j]

/-- Negation of a centrosymmetric matrix is centrosymmetric. -/
theorem IsCentrosymmetric.neg [Neg α] {M : Matrix (Fin n) (Fin n) α}
    (hM : M.IsCentrosymmetric) : (-M).IsCentrosymmetric :=
  fun i j ↦ by simp only [Matrix.neg_apply, hM i j]

/-- Difference of two centrosymmetric matrices is centrosymmetric. -/
theorem IsCentrosymmetric.sub [Sub α] {M N : Matrix (Fin n) (Fin n) α}
    (hM : M.IsCentrosymmetric) (hN : N.IsCentrosymmetric) : (M - N).IsCentrosymmetric :=
  fun i j ↦ by simp only [Matrix.sub_apply, hM i j, hN i j]

/-- Scalar multiple of a centrosymmetric matrix is centrosymmetric. -/
theorem IsCentrosymmetric.smul {R : Type*} [SMul R α] (c : R) {M : Matrix (Fin n) (Fin n) α}
    (hM : M.IsCentrosymmetric) : (c • M).IsCentrosymmetric :=
  fun i j ↦ by simp only [Matrix.smul_apply, hM i j]

/-- Transpose of a centrosymmetric matrix is centrosymmetric. -/
theorem IsCentrosymmetric.transpose {M : Matrix (Fin n) (Fin n) α} (hM : M.IsCentrosymmetric) :
    Mᵀ.IsCentrosymmetric :=
  fun i j ↦ hM j i

/-- Conjugate transpose of a centrosymmetric matrix is centrosymmetric. -/
theorem IsCentrosymmetric.conjTranspose [Star α] {M : Matrix (Fin n) (Fin n) α}
    (hM : M.IsCentrosymmetric) : Mᴴ.IsCentrosymmetric :=
  fun i j ↦ by simp only [Matrix.conjTranspose_apply, hM j i]

/-- Product of two centrosymmetric matrices over a semiring is centrosymmetric. -/
theorem IsCentrosymmetric.mul {R : Type*} [Semiring R] {M N : Matrix (Fin n) (Fin n) R}
    (hM : M.IsCentrosymmetric) (hN : N.IsCentrosymmetric) : (M * N).IsCentrosymmetric := by
  intro i j
  simp only [Matrix.mul_apply]
  symm
  refine (Equiv.sum_comp Fin.revPerm fun k ↦ M i.rev k * N k j.rev).symm.trans ?_
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Fin.revPerm_apply, ← hM i k, ← hN k j]

/-- The anti-diagonal reversal matrix `PaperLib.Matrix.reversal n α` is centrosymmetric. -/
@[simp]
theorem isCentrosymmetric_reversal [Zero α] [One α] :
    (reversal n α).IsCentrosymmetric := by
  intro i j
  rw [reversal_apply, reversal_apply, Fin.rev_rev]
  by_cases hij : i.rev = j
  · have hij' : i = j.rev := Fin.rev_eq_iff.mp hij
    rw [ite_eq_left hij, ite_eq_left hij']
  · have hij' : i ≠ j.rev := fun h ↦ hij (Fin.rev_eq_iff.mpr h)
    rw [ite_eq_right hij, ite_eq_right hij']

end IsCentrosymmetricBasic

section ReversalCharacterization

variable {n : ℕ} {R : Type*}

/-- Over any semiring, a square matrix is centrosymmetric iff it commutes with
`PaperLib.Matrix.reversal`. -/
theorem isCentrosymmetric_iff_mul_reversal [Semiring R] (M : Matrix (Fin n) (Fin n) R) :
    M.IsCentrosymmetric ↔ M * reversal n R = reversal n R * M := by
  constructor
  · intro hM
    ext i j
    rw [mul_reversal_apply, reversal_mul_apply, hM i j.rev, Fin.rev_rev]
  · intro h i j
    have hij := congrFun (congrFun h i) j.rev
    rw [mul_reversal_apply, reversal_mul_apply, Fin.rev_rev] at hij
    exact hij

/-- Over any semiring, a square matrix `M` is centrosymmetric iff `J * M * J = M`. -/
theorem isCentrosymmetric_iff_reversal_mul_reversal [Semiring R] (M : Matrix (Fin n) (Fin n) R) :
    M.IsCentrosymmetric ↔ reversal n R * M * reversal n R = M := by
  rw [isCentrosymmetric_iff_submatrix_rev, reversal_mul_mul_reversal]

/-- Over any semiring, `PaperLib.Matrix.reversal n R` is a unit (with inverse
`PaperLib.Matrix.reversal n R`). -/
theorem isUnit_reversal [Semiring R] : IsUnit (reversal n R) :=
  ⟨⟨reversal n R, reversal n R, reversal_mul_self n R, reversal_mul_self n R⟩, rfl⟩

/-- Over any star ring, `PaperLib.Matrix.reversal n R` belongs to
`unitary (Matrix (Fin n) (Fin n) R)`. -/
theorem reversal_mem_unitary [Ring R] [StarRing R] :
    reversal n R ∈ unitary (Matrix (Fin n) (Fin n) R) := by
  have hstar : star (reversal n R) = reversal n R := by
    ext i j
    rw [star_eq_conjTranspose, conjTranspose_apply, reversal_apply, reversal_apply]
    by_cases hij : i.rev = j
    · have hij' : j.rev = i := Fin.rev_eq_iff.mpr hij.symm
      simp [hij, hij', star_one]
    · have hij' : j.rev ≠ i := fun h ↦ hij (Fin.rev_eq_iff.mp h).symm
      simp [hij, hij', star_zero]
  rw [Unitary.mem_iff, hstar, reversal_mul_self, and_self]

/-- Over any commutative star ring, `PaperLib.Matrix.reversal n R` belongs to
`Matrix.unitaryGroup`. -/
theorem reversal_mem_unitaryGroup [CommRing R] [StarRing R] :
    reversal n R ∈ Matrix.unitaryGroup (Fin n) R :=
  reversal_mem_unitary

/-- Over any commutative ring, `(reversal n R).det * (reversal n R).det = 1`. -/
theorem det_reversal_mul_det_reversal [CommRing R] :
    (reversal n R).det * (reversal n R).det = 1 := by
  rw [← det_mul, reversal_mul_self, det_one]

/-- Conjugating a square matrix by `PaperLib.Matrix.reversal` preserves its determinant over any
commutative ring. -/
theorem det_reversal_mul_mul_reversal [CommRing R] (A : Matrix (Fin n) (Fin n) R) :
    (reversal n R * A * reversal n R).det = A.det := by
  rw [det_mul, det_mul, mul_comm _ A.det, mul_assoc, det_reversal_mul_det_reversal, mul_one]

end ReversalCharacterization

/-! ### 2. Even block equivalence, block matrices, and characterization -/

section EvenBlocks

/-- Canonical equivalence `Fin m ⊕ Fin m ≃ Fin (2 * m)` placing the first `m` indices in the
left summand and the last `m` indices in the right summand. -/
@[expose] def evenBlockEquiv (m : ℕ) : Fin m ⊕ Fin m ≃ Fin (2 * m) :=
  finSumFinEquiv.trans (finCongr (by omega))

/-- Definitional expansion of `Matrix.evenBlockEquiv`. -/
theorem evenBlockEquiv_def (m : ℕ) :
    evenBlockEquiv m = finSumFinEquiv.trans (finCongr (by omega)) :=
  rfl

/-- Underlying natural-number value of `Matrix.evenBlockEquiv m (Sum.inl i)`. -/
@[simp]
theorem evenBlockEquiv_inl_val (m : ℕ) (i : Fin m) :
    (evenBlockEquiv m (Sum.inl i) : ℕ) = i :=
  rfl

/-- Underlying natural-number value of `Matrix.evenBlockEquiv m (Sum.inr i)`. -/
@[simp]
theorem evenBlockEquiv_inr_val (m : ℕ) (i : Fin m) :
    (evenBlockEquiv m (Sum.inr i) : ℕ) = m + i :=
  rfl

/-- Reversal swaps the two halves of `Matrix.evenBlockEquiv`: `rev (inl i) = inr (rev i)`. -/
@[simp]
theorem rev_evenBlockEquiv_inl (m : ℕ) (i : Fin m) :
    (evenBlockEquiv m (Sum.inl i)).rev = evenBlockEquiv m (Sum.inr i.rev) := by
  ext
  simp only [Fin.val_rev, evenBlockEquiv_inl_val, evenBlockEquiv_inr_val]
  have hi : (i : ℕ) < m := i.isLt
  omega

/-- Reversal swaps the two halves of `Matrix.evenBlockEquiv`: `rev (inr i) = inl (rev i)`. -/
@[simp]
theorem rev_evenBlockEquiv_inr (m : ℕ) (i : Fin m) :
    (evenBlockEquiv m (Sum.inr i)).rev = evenBlockEquiv m (Sum.inl i.rev) := by
  ext
  simp only [Fin.val_rev, evenBlockEquiv_inr_val, evenBlockEquiv_inl_val]
  have hi : (i : ℕ) < m := i.isLt
  omega

/-- Assemble four `m × m` blocks `(A, B; C, D)` into a `2m × 2m` matrix via `evenBlockEquiv`. -/
@[expose] def evenBlockMatrix {m : ℕ} {α : Type*} (A B C D : Matrix (Fin m) (Fin m) α) :
    Matrix (Fin (2 * m)) (Fin (2 * m)) α :=
  (Matrix.fromBlocks A B C D).reindex (evenBlockEquiv m) (evenBlockEquiv m)

/-- Definitional expansion of `Matrix.evenBlockMatrix`. -/
theorem evenBlockMatrix_def {m : ℕ} {α : Type*} (A B C D : Matrix (Fin m) (Fin m) α) :
    evenBlockMatrix A B C D =
      (Matrix.fromBlocks A B C D).reindex (evenBlockEquiv m) (evenBlockEquiv m) :=
  rfl

/-- Restricting `evenBlockMatrix A B C D` along `evenBlockEquiv m` recovers `fromBlocks A B C D`. -/
@[simp]
theorem evenBlockMatrix_submatrix_evenBlockEquiv {m : ℕ} {α : Type*}
    (A B C D : Matrix (Fin m) (Fin m) α) :
    (evenBlockMatrix A B C D).submatrix (evenBlockEquiv m) (evenBlockEquiv m) =
      Matrix.fromBlocks A B C D := by
  ext (i | i) (j | j) <;> simp [evenBlockMatrix, reindex_apply]

/-- Upper-left block evaluation for `Matrix.evenBlockMatrix`. -/
@[simp]
theorem evenBlockMatrix_apply_inl_inl {m : ℕ} {α : Type*}
    (A B C D : Matrix (Fin m) (Fin m) α) (i j : Fin m) :
    evenBlockMatrix A B C D (evenBlockEquiv m (Sum.inl i)) (evenBlockEquiv m (Sum.inl j)) =
      A i j := by
  simp [evenBlockMatrix, reindex_apply]

/-- Upper-right block evaluation for `Matrix.evenBlockMatrix`. -/
@[simp]
theorem evenBlockMatrix_apply_inl_inr {m : ℕ} {α : Type*}
    (A B C D : Matrix (Fin m) (Fin m) α) (i j : Fin m) :
    evenBlockMatrix A B C D (evenBlockEquiv m (Sum.inl i)) (evenBlockEquiv m (Sum.inr j)) =
      B i j := by
  simp [evenBlockMatrix, reindex_apply]

/-- Lower-left block evaluation for `Matrix.evenBlockMatrix`. -/
@[simp]
theorem evenBlockMatrix_apply_inr_inl {m : ℕ} {α : Type*}
    (A B C D : Matrix (Fin m) (Fin m) α) (i j : Fin m) :
    evenBlockMatrix A B C D (evenBlockEquiv m (Sum.inr i)) (evenBlockEquiv m (Sum.inl j)) =
      C i j := by
  simp [evenBlockMatrix, reindex_apply]

/-- Lower-right block evaluation for `Matrix.evenBlockMatrix`. -/
@[simp]
theorem evenBlockMatrix_apply_inr_inr {m : ℕ} {α : Type*}
    (A B C D : Matrix (Fin m) (Fin m) α) (i j : Fin m) :
    evenBlockMatrix A B C D (evenBlockEquiv m (Sum.inr i)) (evenBlockEquiv m (Sum.inr j)) =
      D i j := by
  simp [evenBlockMatrix, reindex_apply]

/-- Block multiplication law for `Matrix.evenBlockMatrix`. -/
theorem evenBlockMatrix_mul {m : ℕ} {R : Type*} [Semiring R]
    (A B C D A' B' C' D' : Matrix (Fin m) (Fin m) R) :
    evenBlockMatrix A B C D * evenBlockMatrix A' B' C' D' =
      evenBlockMatrix (A * A' + B * C') (A * B' + B * D')
        (C * A' + D * C') (C * B' + D * D') := by
  simp only [evenBlockMatrix, reindex_apply, submatrix_mul_equiv, fromBlocks_multiply]

/-- The `2m × 2m` identity matrix is `evenBlockMatrix 1 0 0 1`. -/
@[simp]
theorem evenBlockMatrix_one {m : ℕ} {α : Type*} [Zero α] [One α] :
    evenBlockMatrix (1 : Matrix (Fin m) (Fin m) α) 0 0 1 = 1 := by
  simp [evenBlockMatrix, fromBlocks_one, reindex_apply]

/-- Determinant of `Matrix.evenBlockMatrix` equals the determinant of `fromBlocks A B C D`. -/
theorem evenBlockMatrix_det {m : ℕ} {R : Type*} [CommRing R]
    (A B C D : Matrix (Fin m) (Fin m) R) :
    (evenBlockMatrix A B C D).det = (Matrix.fromBlocks A B C D).det := by
  rw [evenBlockMatrix, det_reindex_self]

/-- Conjugate transpose of `Matrix.evenBlockMatrix`. -/
@[simp]
theorem evenBlockMatrix_conjTranspose {m : ℕ} {α : Type*} [Star α]
    (A B C D : Matrix (Fin m) (Fin m) α) :
    (evenBlockMatrix A B C D)ᴴ = evenBlockMatrix Aᴴ Cᴴ Bᴴ Dᴴ := by
  rw [evenBlockMatrix, evenBlockMatrix, reindex_apply, reindex_apply, conjTranspose_submatrix,
    fromBlocks_conjTranspose]

/-- Block-diagonal `evenBlockMatrix A 0 0 D` is in `Matrix.unitaryGroup` iff `A` and `D` are. -/
theorem evenBlockMatrix_diag_mem_unitaryGroup_iff {m : ℕ} {R : Type*} [CommRing R] [StarRing R]
    (A D : Matrix (Fin m) (Fin m) R) :
    evenBlockMatrix A 0 0 D ∈ Matrix.unitaryGroup (Fin (2 * m)) R ↔
      A ∈ Matrix.unitaryGroup (Fin m) R ∧ D ∈ Matrix.unitaryGroup (Fin m) R :=
  reindex_fromBlocks_zero_zero_mem_unitary_iff (evenBlockEquiv m)

/-- Block-diagonal `evenBlockMatrix A 0 0 D` is a unit over a commutative ring iff `A` and `D`
are units. -/
theorem isUnit_evenBlockMatrix_diag {m : ℕ} {R : Type*} [CommRing R]
    (A D : Matrix (Fin m) (Fin m) R) :
    IsUnit (evenBlockMatrix A 0 0 D) ↔ IsUnit A ∧ IsUnit D := by
  simp only [isUnit_iff_isUnit_det, evenBlockMatrix_det, det_fromBlocks_zero₂₁,
    IsUnit.mul_iff]

/-- Every `2m × 2m` matrix is `evenBlockMatrix` of its four `m × m` blocks extracted along
`Matrix.evenBlockEquiv`. -/
theorem evenBlockMatrix_toBlocks {m : ℕ} {α : Type*} (M : Matrix (Fin (2 * m)) (Fin (2 * m)) α) :
    let N := M.submatrix (evenBlockEquiv m) (evenBlockEquiv m)
    M = evenBlockMatrix N.toBlocks₁₁ N.toBlocks₁₂ N.toBlocks₂₁ N.toBlocks₂₂ := by
  intro N
  rw [evenBlockMatrix, fromBlocks_toBlocks]
  ext i j
  change M i j = M ((evenBlockEquiv m) ((evenBlockEquiv m).symm i))
    ((evenBlockEquiv m) ((evenBlockEquiv m).symm j))
  simp only [Equiv.apply_symm_apply]

/-- **Even block characterization (forward)**: `evenBlockMatrix A B C D` is centrosymmetric iff
`reversal m R * A = D * reversal m R` and `C = reversal m R * B * reversal m R`. -/
theorem isCentrosymmetric_evenBlockMatrix_iff {m : ℕ} {R : Type*} [Semiring R]
    (A B C D : Matrix (Fin m) (Fin m) R) :
    (evenBlockMatrix A B C D).IsCentrosymmetric ↔
      reversal m R * A = D * reversal m R ∧ C = reversal m R * B * reversal m R := by
  have hiff : (evenBlockMatrix A B C D).IsCentrosymmetric ↔
      (∀ i j : Fin m, A i j = D i.rev j.rev) ∧
      (∀ i j : Fin m, B i j = C i.rev j.rev) ∧
      (∀ i j : Fin m, C i j = B i.rev j.rev) ∧
      (∀ i j : Fin m, D i j = A i.rev j.rev) := by
    rw [isCentrosymmetric_def]
    constructor
    · intro h
      refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_⟩
      · simpa using h (evenBlockEquiv m (Sum.inl i)) (evenBlockEquiv m (Sum.inl j))
      · simpa using h (evenBlockEquiv m (Sum.inl i)) (evenBlockEquiv m (Sum.inr j))
      · simpa using h (evenBlockEquiv m (Sum.inr i)) (evenBlockEquiv m (Sum.inl j))
      · simpa using h (evenBlockEquiv m (Sum.inr i)) (evenBlockEquiv m (Sum.inr j))
    · rintro ⟨hAA, hBB, hCC, hDD⟩ i j
      obtain ⟨si, rfl⟩ := (evenBlockEquiv m).surjective i
      obtain ⟨sj, rfl⟩ := (evenBlockEquiv m).surjective j
      rcases si with i | i <;> rcases sj with j | j
      · simpa using hAA i j
      · simpa using hBB i j
      · simpa using hCC i j
      · simpa using hDD i j
  rw [hiff]
  constructor
  · rintro ⟨hAD, -, hCB, -⟩
    constructor
    · ext i j
      rw [reversal_mul_apply, mul_reversal_apply, hAD i.rev j, Fin.rev_rev]
    · ext i j
      rw [mul_reversal_apply, reversal_mul_apply, hCB i j]
  · rintro ⟨hAD, hCB⟩
    have hAD' : ∀ i j : Fin m, A i j = D i.rev j.rev := by
      intro i j
      have h := congrFun (congrFun hAD i.rev) j
      simpa [reversal_mul_apply, mul_reversal_apply] using h
    have hCB' : ∀ i j : Fin m, C i j = B i.rev j.rev := by
      intro i j
      have h := congrFun (congrFun hCB i) j
      simpa [mul_reversal_apply, reversal_mul_apply] using h
    refine ⟨hAD', fun i j ↦ ?_, hCB', fun i j ↦ ?_⟩
    · simpa using (hCB' i.rev j.rev).symm
    · simpa using (hAD' i.rev j.rev).symm

/-- **Even block characterization**: a `2m × 2m` matrix is centrosymmetric iff it splits via
`evenBlockMatrix A B C D` with `reversal m R * A = D * reversal m R` and
`C = reversal m R * B * reversal m R`. -/
theorem isCentrosymmetric_even_iff {m : ℕ} {R : Type*} [Semiring R]
    (M : Matrix (Fin (2 * m)) (Fin (2 * m)) R) :
    M.IsCentrosymmetric ↔
      ∃ A B C D : Matrix (Fin m) (Fin m) R,
        M = evenBlockMatrix A B C D ∧
          reversal m R * A = D * reversal m R ∧ C = reversal m R * B * reversal m R := by
  constructor
  · intro hM
    let N := M.submatrix (evenBlockEquiv m) (evenBlockEquiv m)
    have hMeq : M = evenBlockMatrix N.toBlocks₁₁ N.toBlocks₁₂ N.toBlocks₂₁ N.toBlocks₂₂ :=
      evenBlockMatrix_toBlocks M
    have hN :
        (evenBlockMatrix N.toBlocks₁₁ N.toBlocks₁₂ N.toBlocks₂₁ N.toBlocks₂₂).IsCentrosymmetric :=
      hMeq ▸ hM
    obtain ⟨h1, h2⟩ := (isCentrosymmetric_evenBlockMatrix_iff _ _ _ _).mp hN
    exact ⟨N.toBlocks₁₁, N.toBlocks₁₂, N.toBlocks₂₁, N.toBlocks₂₂, hMeq, h1, h2⟩
  · rintro ⟨A, B, C, D, rfl, h1, h2⟩
    exact (isCentrosymmetric_evenBlockMatrix_iff A B C D).mpr ⟨h1, h2⟩

end EvenBlocks

/-! ### 3. Odd block equivalence, block matrices, and characterization -/

section OddBlocks

/-- Canonical equivalence `(Fin m ⊕ Fin 1) ⊕ Fin m ≃ Fin (2 * m + 1)` placing the top `m`
indices at `0..m-1`, the middle index at `m`, and the bottom `m` indices at `m+1..2m`. -/
@[expose] def oddBlockEquiv (m : ℕ) : (Fin m ⊕ Fin 1) ⊕ Fin m ≃ Fin (2 * m + 1) :=
  ((finSumFinEquiv.sumCongr (Equiv.refl (Fin m))).trans finSumFinEquiv).trans (finCongr (by omega))

/-- Definitional expansion of `Matrix.oddBlockEquiv`. -/
theorem oddBlockEquiv_def (m : ℕ) :
    oddBlockEquiv m =
      ((finSumFinEquiv.sumCongr (Equiv.refl (Fin m))).trans finSumFinEquiv).trans
        (finCongr (by omega)) :=
  rfl

/-- Underlying natural-number value of `Matrix.oddBlockEquiv m (Sum.inl (Sum.inl i))`. -/
@[simp]
theorem oddBlockEquiv_inl_inl_val (m : ℕ) (i : Fin m) :
    (oddBlockEquiv m (Sum.inl (Sum.inl i)) : ℕ) = i :=
  rfl

/-- Underlying natural-number value of `Matrix.oddBlockEquiv m (Sum.inl (Sum.inr j))`. -/
@[simp]
theorem oddBlockEquiv_inl_inr_val (m : ℕ) (j : Fin 1) :
    (oddBlockEquiv m (Sum.inl (Sum.inr j)) : ℕ) = m := by
  have hj : j = 0 := Subsingleton.elim j 0
  subst hj
  simp [oddBlockEquiv]

/-- Underlying natural-number value of `Matrix.oddBlockEquiv m (Sum.inr i)`. -/
@[simp]
theorem oddBlockEquiv_inr_val (m : ℕ) (i : Fin m) :
    (oddBlockEquiv m (Sum.inr i) : ℕ) = m + 1 + i :=
  rfl

/-- Reversal swaps the outer blocks of `Matrix.oddBlockEquiv`:
`rev (inl (inl i)) = inr (rev i)`. -/
@[simp]
theorem rev_oddBlockEquiv_inl_inl (m : ℕ) (i : Fin m) :
    (oddBlockEquiv m (Sum.inl (Sum.inl i))).rev = oddBlockEquiv m (Sum.inr i.rev) := by
  ext
  simp only [Fin.val_rev, oddBlockEquiv_inl_inl_val, oddBlockEquiv_inr_val]
  have hi : (i : ℕ) < m := i.isLt
  omega

/-- Reversal fixes the center coordinate of `Matrix.oddBlockEquiv`. -/
@[simp]
theorem rev_oddBlockEquiv_inl_inr (m : ℕ) (j : Fin 1) :
    (oddBlockEquiv m (Sum.inl (Sum.inr j))).rev = oddBlockEquiv m (Sum.inl (Sum.inr j)) := by
  ext
  simp only [Fin.val_rev, oddBlockEquiv_inl_inr_val]
  omega

/-- Reversal swaps the outer blocks of `Matrix.oddBlockEquiv`:
`rev (inr i) = inl (inl (rev i))`. -/
@[simp]
theorem rev_oddBlockEquiv_inr (m : ℕ) (i : Fin m) :
    (oddBlockEquiv m (Sum.inr i)).rev = oddBlockEquiv m (Sum.inl (Sum.inl i.rev)) := by
  ext
  simp only [Fin.val_rev, oddBlockEquiv_inr_val, oddBlockEquiv_inl_inl_val]
  have hi : (i : ℕ) < m := i.isLt
  omega

/-- Assemble a `(2m + 1) × (2m + 1)` matrix from `m × m` blocks `(A, B, C, D)`,
`m × 1` columns `(x, w)`, `1 × m` rows `(y, z)`, and center scalar `μ`. -/
@[expose] def oddBlockMatrix {m : ℕ} {α : Type*} (A B C D : Matrix (Fin m) (Fin m) α)
    (x w : Matrix (Fin m) (Fin 1) α) (y z : Matrix (Fin 1) (Fin m) α) (μ : α) :
    Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) α :=
  (Matrix.fromBlocks (Matrix.fromBlocks A x y (Matrix.of fun _ _ ↦ μ)) (Matrix.fromRows B z)
      (Matrix.fromCols C w) D).reindex
    (oddBlockEquiv m) (oddBlockEquiv m)

/-- Definitional expansion of `Matrix.oddBlockMatrix`. -/
theorem oddBlockMatrix_def {m : ℕ} {α : Type*} (A B C D : Matrix (Fin m) (Fin m) α)
    (x w : Matrix (Fin m) (Fin 1) α) (y z : Matrix (Fin 1) (Fin m) α) (μ : α) :
    oddBlockMatrix A B C D x w y z μ =
      (Matrix.fromBlocks (Matrix.fromBlocks A x y (Matrix.of fun _ _ ↦ μ)) (Matrix.fromRows B z)
          (Matrix.fromCols C w) D).reindex
        (oddBlockEquiv m) (oddBlockEquiv m) :=
  rfl

/-- Restricting `oddBlockMatrix` along `oddBlockEquiv m` recovers the nested `fromBlocks`
matrix. -/
@[simp]
theorem oddBlockMatrix_submatrix_oddBlockEquiv {m : ℕ} {α : Type*}
    (A B C D : Matrix (Fin m) (Fin m) α) (x w : Matrix (Fin m) (Fin 1) α)
    (y z : Matrix (Fin 1) (Fin m) α) (μ : α) :
    (oddBlockMatrix A B C D x w y z μ).submatrix (oddBlockEquiv m) (oddBlockEquiv m) =
      Matrix.fromBlocks (Matrix.fromBlocks A x y (Matrix.of fun _ _ ↦ μ)) (Matrix.fromRows B z)
        (Matrix.fromCols C w) D := by
  ext ((i | i) | i) ((j | j) | j) <;> simp [oddBlockMatrix, reindex_apply]

/-- Evaluation of `Matrix.oddBlockMatrix` on the top-left `m × m` block `A`. -/
@[simp]
theorem oddBlockMatrix_apply_inl_inl_inl_inl {m : ℕ} {α : Type*}
    (A B C D : Matrix (Fin m) (Fin m) α) (x w : Matrix (Fin m) (Fin 1) α)
    (y z : Matrix (Fin 1) (Fin m) α) (μ : α) (i j : Fin m) :
    oddBlockMatrix A B C D x w y z μ
        (oddBlockEquiv m (Sum.inl (Sum.inl i))) (oddBlockEquiv m (Sum.inl (Sum.inl j))) =
      A i j := by
  simp [oddBlockMatrix, reindex_apply]

/-- Evaluation of `Matrix.oddBlockMatrix` on the upper-center column `x`. -/
@[simp]
theorem oddBlockMatrix_apply_inl_inl_inl_inr {m : ℕ} {α : Type*}
    (A B C D : Matrix (Fin m) (Fin m) α) (x w : Matrix (Fin m) (Fin 1) α)
    (y z : Matrix (Fin 1) (Fin m) α) (μ : α) (i : Fin m) (j : Fin 1) :
    oddBlockMatrix A B C D x w y z μ
        (oddBlockEquiv m (Sum.inl (Sum.inl i))) (oddBlockEquiv m (Sum.inl (Sum.inr j))) =
      x i j := by
  simp [oddBlockMatrix, reindex_apply]

/-- Evaluation of `Matrix.oddBlockMatrix` on the top-right `m × m` block `B`. -/
@[simp]
theorem oddBlockMatrix_apply_inl_inl_inr {m : ℕ} {α : Type*}
    (A B C D : Matrix (Fin m) (Fin m) α) (x w : Matrix (Fin m) (Fin 1) α)
    (y z : Matrix (Fin 1) (Fin m) α) (μ : α) (i j : Fin m) :
    oddBlockMatrix A B C D x w y z μ
        (oddBlockEquiv m (Sum.inl (Sum.inl i))) (oddBlockEquiv m (Sum.inr j)) =
      B i j := by
  simp [oddBlockMatrix, reindex_apply]

/-- Evaluation of `Matrix.oddBlockMatrix` on the left-center row `y`. -/
@[simp]
theorem oddBlockMatrix_apply_inl_inr_inl_inl {m : ℕ} {α : Type*}
    (A B C D : Matrix (Fin m) (Fin m) α) (x w : Matrix (Fin m) (Fin 1) α)
    (y z : Matrix (Fin 1) (Fin m) α) (μ : α) (i : Fin 1) (j : Fin m) :
    oddBlockMatrix A B C D x w y z μ
        (oddBlockEquiv m (Sum.inl (Sum.inr i))) (oddBlockEquiv m (Sum.inl (Sum.inl j))) =
      y i j := by
  simp [oddBlockMatrix, reindex_apply]

/-- Evaluation of `Matrix.oddBlockMatrix` on the center scalar `μ`. -/
@[simp]
theorem oddBlockMatrix_apply_inl_inr_inl_inr {m : ℕ} {α : Type*}
    (A B C D : Matrix (Fin m) (Fin m) α) (x w : Matrix (Fin m) (Fin 1) α)
    (y z : Matrix (Fin 1) (Fin m) α) (μ : α) (i j : Fin 1) :
    oddBlockMatrix A B C D x w y z μ
        (oddBlockEquiv m (Sum.inl (Sum.inr i))) (oddBlockEquiv m (Sum.inl (Sum.inr j))) =
      μ := by
  simp [oddBlockMatrix, reindex_apply]

/-- Evaluation of `Matrix.oddBlockMatrix` on the right-center row `z`. -/
@[simp]
theorem oddBlockMatrix_apply_inl_inr_inr {m : ℕ} {α : Type*}
    (A B C D : Matrix (Fin m) (Fin m) α) (x w : Matrix (Fin m) (Fin 1) α)
    (y z : Matrix (Fin 1) (Fin m) α) (μ : α) (i : Fin 1) (j : Fin m) :
    oddBlockMatrix A B C D x w y z μ
        (oddBlockEquiv m (Sum.inl (Sum.inr i))) (oddBlockEquiv m (Sum.inr j)) =
      z i j := by
  simp [oddBlockMatrix, reindex_apply]

/-- Evaluation of `Matrix.oddBlockMatrix` on the bottom-left `m × m` block `C`. -/
@[simp]
theorem oddBlockMatrix_apply_inr_inl_inl {m : ℕ} {α : Type*}
    (A B C D : Matrix (Fin m) (Fin m) α) (x w : Matrix (Fin m) (Fin 1) α)
    (y z : Matrix (Fin 1) (Fin m) α) (μ : α) (i j : Fin m) :
    oddBlockMatrix A B C D x w y z μ
        (oddBlockEquiv m (Sum.inr i)) (oddBlockEquiv m (Sum.inl (Sum.inl j))) =
      C i j := by
  simp [oddBlockMatrix, reindex_apply]

/-- Evaluation of `Matrix.oddBlockMatrix` on the lower-center column `w`. -/
@[simp]
theorem oddBlockMatrix_apply_inr_inl_inr {m : ℕ} {α : Type*}
    (A B C D : Matrix (Fin m) (Fin m) α) (x w : Matrix (Fin m) (Fin 1) α)
    (y z : Matrix (Fin 1) (Fin m) α) (μ : α) (i : Fin m) (j : Fin 1) :
    oddBlockMatrix A B C D x w y z μ
        (oddBlockEquiv m (Sum.inr i)) (oddBlockEquiv m (Sum.inl (Sum.inr j))) =
      w i j := by
  simp [oddBlockMatrix, reindex_apply]

/-- Evaluation of `Matrix.oddBlockMatrix` on the bottom-right `m × m` block `D`. -/
@[simp]
theorem oddBlockMatrix_apply_inr_inr {m : ℕ} {α : Type*}
    (A B C D : Matrix (Fin m) (Fin m) α) (x w : Matrix (Fin m) (Fin 1) α)
    (y z : Matrix (Fin 1) (Fin m) α) (μ : α) (i j : Fin m) :
    oddBlockMatrix A B C D x w y z μ
        (oddBlockEquiv m (Sum.inr i)) (oddBlockEquiv m (Sum.inr j)) =
      D i j := by
  simp [oddBlockMatrix, reindex_apply]

private lemma oddBlockMatrix_topLeft_one (m : ℕ) (α : Type*) [Zero α] [One α] :
    Matrix.fromBlocks (1 : Matrix (Fin m) (Fin m) α) 0 0
      (Matrix.of fun _ _ : Fin 1 ↦ (1 : α)) = 1 := by
  have h00 : (Matrix.of fun _ _ : Fin 1 ↦ (1 : α)) = 1 := by
    ext i j
    have hi : i = 0 := Subsingleton.elim i 0
    have hj : j = 0 := Subsingleton.elim j 0
    subst hi; subst hj
    simp
  rw [h00, fromBlocks_one]

private lemma oddBlockMatrix_fromRows_zero (m : ℕ) (α : Type*) [Zero α] :
    Matrix.fromRows (0 : Matrix (Fin m) (Fin m) α) (0 : Matrix (Fin 1) (Fin m) α) = 0 := by
  ext (_ | _) _ <;> rfl

private lemma oddBlockMatrix_fromCols_zero (m : ℕ) (α : Type*) [Zero α] :
    Matrix.fromCols (0 : Matrix (Fin m) (Fin m) α) (0 : Matrix (Fin m) (Fin 1) α) = 0 := by
  ext _ (_ | _) <;> rfl

/-- The `(2m + 1) × (2m + 1)` identity matrix as an `oddBlockMatrix`. -/
@[simp]
theorem oddBlockMatrix_one {m : ℕ} {α : Type*} [Zero α] [One α] :
    oddBlockMatrix (1 : Matrix (Fin m) (Fin m) α) 0 0 1 0 0 0 0 (1 : α) = 1 := by
  rw [oddBlockMatrix, oddBlockMatrix_topLeft_one, oddBlockMatrix_fromRows_zero,
    oddBlockMatrix_fromCols_zero, fromBlocks_one, reindex_apply, submatrix_one_equiv]

/-- Determinant of `Matrix.oddBlockMatrix` equals the determinant of its nested `fromBlocks`
form. -/
theorem oddBlockMatrix_det {m : ℕ} {R : Type*} [CommRing R]
    (A B C D : Matrix (Fin m) (Fin m) R) (x w : Matrix (Fin m) (Fin 1) R)
    (y z : Matrix (Fin 1) (Fin m) R) (μ : R) :
    (oddBlockMatrix A B C D x w y z μ).det =
      (Matrix.fromBlocks (Matrix.fromBlocks A x y (Matrix.of fun _ _ ↦ μ)) (Matrix.fromRows B z)
        (Matrix.fromCols C w) D).det := by
  rw [oddBlockMatrix, det_reindex_self]

/-- Every `(2m + 1) × (2m + 1)` matrix is `oddBlockMatrix` of its canonical blocks along
`Matrix.oddBlockEquiv`. -/
theorem oddBlockMatrix_toBlocks {m : ℕ} {α : Type*}
    (M : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) α) :
    let N := M.submatrix (oddBlockEquiv m) (oddBlockEquiv m)
    M = oddBlockMatrix N.toBlocks₁₁.toBlocks₁₁ N.toBlocks₁₂.toRows₁
      N.toBlocks₂₁.toCols₁ N.toBlocks₂₂ N.toBlocks₁₁.toBlocks₁₂ N.toBlocks₂₁.toCols₂
      N.toBlocks₁₁.toBlocks₂₁ N.toBlocks₁₂.toRows₂ (N.toBlocks₁₁.toBlocks₂₂ 0 0) := by
  intro N
  have hconst :
      N.toBlocks₁₁.toBlocks₂₂ = Matrix.of fun _ _ : Fin 1 ↦ N.toBlocks₁₁.toBlocks₂₂ 0 0 := by
    ext i j
    have hi : i = 0 := Subsingleton.elim i 0
    have hj : j = 0 := Subsingleton.elim j 0
    subst hi; subst hj
    rfl
  rw [oddBlockMatrix]
  rw [← hconst, fromBlocks_toBlocks, fromRows_toRows, fromCols_toCols, fromBlocks_toBlocks]
  ext i j
  change M i j = M ((oddBlockEquiv m) ((oddBlockEquiv m).symm i))
    ((oddBlockEquiv m) ((oddBlockEquiv m).symm j))
  simp only [Equiv.apply_symm_apply]

/-- Block-diagonal matrix `diag(I_m, 1, P)` of size `2m + 1` in `oddBlockMatrix` coordinates. -/
@[expose] def oddBlockDiag {m : ℕ} {R : Type*} [Zero R] [One R] (P : Matrix (Fin m) (Fin m) R) :
    Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) R :=
  oddBlockMatrix 1 0 0 P 0 0 0 0 1

/-- Definitional expansion of `Matrix.oddBlockDiag`. -/
theorem oddBlockDiag_def {m : ℕ} {R : Type*} [Zero R] [One R] (P : Matrix (Fin m) (Fin m) R) :
    oddBlockDiag P = oddBlockMatrix 1 0 0 P 0 0 0 0 1 :=
  rfl

/-- `Matrix.oddBlockDiag 1` is the identity matrix. -/
@[simp]
theorem oddBlockDiag_one {m : ℕ} {R : Type*} [Zero R] [One R] :
    oddBlockDiag (1 : Matrix (Fin m) (Fin m) R) = 1 :=
  oddBlockMatrix_one

/-- Left multiplication of `Matrix.oddBlockMatrix` by `Matrix.oddBlockDiag P`. -/
theorem oddBlockDiag_mul_oddBlockMatrix {m : ℕ} {R : Type*} [Semiring R]
    (P A B C D : Matrix (Fin m) (Fin m) R) (x w : Matrix (Fin m) (Fin 1) R)
    (y z : Matrix (Fin 1) (Fin m) R) (μ : R) :
    oddBlockDiag P * oddBlockMatrix A B C D x w y z μ =
      oddBlockMatrix A B (P * C) (P * D) x (P * w) y z μ := by
  rw [oddBlockDiag_def, oddBlockMatrix, oddBlockMatrix, oddBlockMatrix, reindex_apply,
    reindex_apply, reindex_apply, submatrix_mul_equiv, oddBlockMatrix_topLeft_one,
    oddBlockMatrix_fromRows_zero, oddBlockMatrix_fromCols_zero, fromBlocks_multiply,
    Matrix.one_mul, Matrix.one_mul, Matrix.zero_mul, Matrix.zero_mul, add_zero, add_zero,
    Matrix.zero_mul, Matrix.zero_mul, zero_add, zero_add, Matrix.mul_fromCols]

/-- Right multiplication of `Matrix.oddBlockMatrix` by `Matrix.oddBlockDiag P`. -/
theorem oddBlockMatrix_mul_oddBlockDiag {m : ℕ} {R : Type*} [Semiring R]
    (A B C D P : Matrix (Fin m) (Fin m) R) (x w : Matrix (Fin m) (Fin 1) R)
    (y z : Matrix (Fin 1) (Fin m) R) (μ : R) :
    oddBlockMatrix A B C D x w y z μ * oddBlockDiag P =
      oddBlockMatrix A (B * P) C (D * P) x w y (z * P) μ := by
  rw [oddBlockDiag_def, oddBlockMatrix, oddBlockMatrix, oddBlockMatrix, reindex_apply,
    reindex_apply, reindex_apply, submatrix_mul_equiv, oddBlockMatrix_topLeft_one,
    oddBlockMatrix_fromRows_zero, oddBlockMatrix_fromCols_zero, fromBlocks_multiply,
    Matrix.mul_one, Matrix.mul_one, Matrix.mul_zero, Matrix.mul_zero, zero_add, add_zero,
    Matrix.mul_zero, Matrix.mul_zero, add_zero, zero_add, Matrix.fromRows_mul]

/-- Multiplicativity of `Matrix.oddBlockDiag`. -/
theorem oddBlockDiag_mul {m : ℕ} {R : Type*} [Semiring R] (P Q : Matrix (Fin m) (Fin m) R) :
    oddBlockDiag P * oddBlockDiag Q = oddBlockDiag (P * Q) := by
  change oddBlockDiag P * oddBlockMatrix 1 0 0 Q 0 0 0 0 1 = oddBlockDiag (P * Q)
  rw [oddBlockDiag_mul_oddBlockMatrix, Matrix.mul_zero, Matrix.mul_zero]
  rfl

/-- Conjugate transpose of `Matrix.oddBlockDiag P` equals `Matrix.oddBlockDiag Pᴴ`. -/
@[simp]
theorem oddBlockDiag_conjTranspose {m : ℕ} {R : Type*} [Semiring R] [StarRing R]
    (P : Matrix (Fin m) (Fin m) R) :
    (oddBlockDiag P)ᴴ = oddBlockDiag Pᴴ := by
  have h00 : (Matrix.of fun _ _ : Fin 1 ↦ (1 : R))ᴴ = Matrix.of fun _ _ : Fin 1 ↦ (1 : R) := by
    ext i j
    simp [star_one]
  have hcr :
      (Matrix.fromCols (0 : Matrix (Fin m) (Fin m) R) (0 : Matrix (Fin m) (Fin 1) R))ᴴ = 0 := by
    rw [oddBlockMatrix_fromCols_zero, conjTranspose_zero]
  have hrc :
      (Matrix.fromRows (0 : Matrix (Fin m) (Fin m) R) (0 : Matrix (Fin 1) (Fin m) R))ᴴ = 0 := by
    rw [oddBlockMatrix_fromRows_zero, conjTranspose_zero]
  rw [oddBlockDiag_def, oddBlockDiag_def, oddBlockMatrix, oddBlockMatrix, reindex_apply,
    reindex_apply, conjTranspose_submatrix, fromBlocks_conjTranspose, hcr, hrc,
    fromBlocks_conjTranspose, conjTranspose_one, conjTranspose_zero, conjTranspose_zero, h00,
    oddBlockMatrix_fromRows_zero, oddBlockMatrix_fromCols_zero]

/-- `Matrix.oddBlockDiag P` lies in `Matrix.unitaryGroup` iff `P` does. -/
theorem oddBlockDiag_mem_unitaryGroup_iff {m : ℕ} {R : Type*} [CommRing R] [StarRing R]
    (P : Matrix (Fin m) (Fin m) R) :
    oddBlockDiag P ∈ Matrix.unitaryGroup (Fin (2 * m + 1)) R ↔
      P ∈ Matrix.unitaryGroup (Fin m) R := by
  rw [oddBlockDiag_def, oddBlockMatrix_def, oddBlockMatrix_topLeft_one,
    oddBlockMatrix_fromRows_zero, oddBlockMatrix_fromCols_zero,
    reindex_fromBlocks_zero_zero_mem_unitary_iff, and_iff_right (one_mem _)]

/-- `Matrix.oddBlockDiag P` is a unit over a commutative ring iff `P` is a unit. -/
theorem isUnit_oddBlockDiag {m : ℕ} {R : Type*} [CommRing R] (P : Matrix (Fin m) (Fin m) R) :
    IsUnit (oddBlockDiag P) ↔ IsUnit P := by
  rw [isUnit_iff_isUnit_det, oddBlockDiag_def, oddBlockMatrix_det, oddBlockMatrix_topLeft_one,
    oddBlockMatrix_fromRows_zero, oddBlockMatrix_fromCols_zero, det_fromBlocks_zero₂₁, det_one,
    one_mul, isUnit_iff_isUnit_det]

/-- **Odd block characterization (forward)**: `oddBlockMatrix A B C D x w y z μ` is
centrosymmetric iff `reversal m R * A = D * reversal m R`, `C = reversal m R * B * reversal m R`,
`w = reversal m R * x`, and `y = z * reversal m R`. -/
theorem isCentrosymmetric_oddBlockMatrix_iff {m : ℕ} {R : Type*} [Semiring R]
    (A B C D : Matrix (Fin m) (Fin m) R) (x w : Matrix (Fin m) (Fin 1) R)
    (y z : Matrix (Fin 1) (Fin m) R) (μ : R) :
    (oddBlockMatrix A B C D x w y z μ).IsCentrosymmetric ↔
      reversal m R * A = D * reversal m R ∧
        C = reversal m R * B * reversal m R ∧
        w = reversal m R * x ∧
        y = z * reversal m R := by
  have hiff : (oddBlockMatrix A B C D x w y z μ).IsCentrosymmetric ↔
      (∀ i j : Fin m, A i j = D i.rev j.rev) ∧
      (∀ i : Fin m, ∀ j : Fin 1, x i j = w i.rev j) ∧
      (∀ i j : Fin m, B i j = C i.rev j.rev) ∧
      (∀ i : Fin 1, ∀ j : Fin m, y i j = z i j.rev) ∧
      (∀ i : Fin 1, ∀ j : Fin m, z i j = y i j.rev) ∧
      (∀ i j : Fin m, C i j = B i.rev j.rev) ∧
      (∀ i : Fin m, ∀ j : Fin 1, w i j = x i.rev j) ∧
      (∀ i j : Fin m, D i j = A i.rev j.rev) := by
    rw [isCentrosymmetric_def]
    constructor
    · intro h
      refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_,
        fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_⟩
      · simpa using h (oddBlockEquiv m (Sum.inl (Sum.inl i)))
          (oddBlockEquiv m (Sum.inl (Sum.inl j)))
      · simpa using h (oddBlockEquiv m (Sum.inl (Sum.inl i)))
          (oddBlockEquiv m (Sum.inl (Sum.inr j)))
      · simpa using h (oddBlockEquiv m (Sum.inl (Sum.inl i))) (oddBlockEquiv m (Sum.inr j))
      · simpa using h (oddBlockEquiv m (Sum.inl (Sum.inr i)))
          (oddBlockEquiv m (Sum.inl (Sum.inl j)))
      · simpa using h (oddBlockEquiv m (Sum.inl (Sum.inr i))) (oddBlockEquiv m (Sum.inr j))
      · simpa using h (oddBlockEquiv m (Sum.inr i)) (oddBlockEquiv m (Sum.inl (Sum.inl j)))
      · simpa using h (oddBlockEquiv m (Sum.inr i)) (oddBlockEquiv m (Sum.inl (Sum.inr j)))
      · simpa using h (oddBlockEquiv m (Sum.inr i)) (oddBlockEquiv m (Sum.inr j))
    · rintro ⟨hAA, hxw, hBC, hyz, hzy, hCB, hwx, hDD⟩ i j
      obtain ⟨si, rfl⟩ := (oddBlockEquiv m).surjective i
      obtain ⟨sj, rfl⟩ := (oddBlockEquiv m).surjective j
      rcases si with (i | i) | i <;> rcases sj with (j | j) | j
      · simpa using hAA i j
      · simpa using hxw i j
      · simpa using hBC i j
      · simpa using hyz i j
      · simp
      · simpa using hzy i j
      · simpa using hCB i j
      · simpa using hwx i j
      · simpa using hDD i j
  rw [hiff]
  constructor
  · rintro ⟨hAD, -, -, hyz, -, hCB, hwx, -⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · ext i j
      rw [reversal_mul_apply, mul_reversal_apply, hAD i.rev j, Fin.rev_rev]
    · ext i j
      rw [mul_reversal_apply, reversal_mul_apply, hCB i j]
    · ext i j
      rw [reversal_mul_apply, hwx i j]
    · ext i j
      rw [mul_reversal_apply, hyz i j]
  · rintro ⟨hAD, hCB, hwx, hyz⟩
    have hAD' : ∀ i j : Fin m, A i j = D i.rev j.rev := by
      intro i j
      have h := congrFun (congrFun hAD i.rev) j
      simpa [reversal_mul_apply, mul_reversal_apply] using h
    have hCB' : ∀ i j : Fin m, C i j = B i.rev j.rev := by
      intro i j
      have h := congrFun (congrFun hCB i) j
      simpa [mul_reversal_apply, reversal_mul_apply] using h
    have hwx' : ∀ i : Fin m, ∀ j : Fin 1, w i j = x i.rev j := by
      intro i j
      have h := congrFun (congrFun hwx i) j
      simpa [reversal_mul_apply] using h
    have hyz' : ∀ i : Fin 1, ∀ j : Fin m, y i j = z i j.rev := by
      intro i j
      have h := congrFun (congrFun hyz i) j
      simpa [mul_reversal_apply] using h
    refine ⟨hAD', fun i j ↦ ?_, fun i j ↦ ?_, hyz', fun i j ↦ ?_, hCB', hwx', fun i j ↦ ?_⟩
    · simpa using (hwx' i.rev j).symm
    · simpa using (hCB' i.rev j.rev).symm
    · simpa using (hyz' i j.rev).symm
    · simpa using (hAD' i.rev j.rev).symm

/-- **Odd block characterization**: a `(2m + 1) × (2m + 1)` matrix is centrosymmetric iff it
splits via `oddBlockMatrix A B C D x w y z μ` with `reversal m R * A = D * reversal m R`,
`C = reversal m R * B * reversal m R`, `w = reversal m R * x`, and `y = z * reversal m R`. -/
theorem isCentrosymmetric_odd_iff {m : ℕ} {R : Type*} [Semiring R]
    (M : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) R) :
    M.IsCentrosymmetric ↔
      ∃ (A B C D : Matrix (Fin m) (Fin m) R) (x w : Matrix (Fin m) (Fin 1) R)
        (y z : Matrix (Fin 1) (Fin m) R) (μ : R),
        M = oddBlockMatrix A B C D x w y z μ ∧
          reversal m R * A = D * reversal m R ∧
          C = reversal m R * B * reversal m R ∧
          w = reversal m R * x ∧
          y = z * reversal m R := by
  constructor
  · intro hM
    let N := M.submatrix (oddBlockEquiv m) (oddBlockEquiv m)
    have hMeq :
        M = oddBlockMatrix N.toBlocks₁₁.toBlocks₁₁ N.toBlocks₁₂.toRows₁
          N.toBlocks₂₁.toCols₁ N.toBlocks₂₂ N.toBlocks₁₁.toBlocks₁₂ N.toBlocks₂₁.toCols₂
          N.toBlocks₁₁.toBlocks₂₁ N.toBlocks₁₂.toRows₂ (N.toBlocks₁₁.toBlocks₂₂ 0 0) :=
      oddBlockMatrix_toBlocks M
    have hN :
        (oddBlockMatrix N.toBlocks₁₁.toBlocks₁₁ N.toBlocks₁₂.toRows₁
          N.toBlocks₂₁.toCols₁ N.toBlocks₂₂ N.toBlocks₁₁.toBlocks₁₂ N.toBlocks₂₁.toCols₂
          N.toBlocks₁₁.toBlocks₂₁ N.toBlocks₁₂.toRows₂
          (N.toBlocks₁₁.toBlocks₂₂ 0 0)).IsCentrosymmetric :=
      hMeq ▸ hM
    obtain ⟨h1, h2, h3, h4⟩ := (isCentrosymmetric_oddBlockMatrix_iff _ _ _ _ _ _ _ _ _).mp hN
    exact ⟨N.toBlocks₁₁.toBlocks₁₁, N.toBlocks₁₂.toRows₁, N.toBlocks₂₁.toCols₁, N.toBlocks₂₂,
      N.toBlocks₁₁.toBlocks₁₂, N.toBlocks₂₁.toCols₂, N.toBlocks₁₁.toBlocks₂₁, N.toBlocks₁₂.toRows₂,
      N.toBlocks₁₁.toBlocks₂₂ 0 0, hMeq, h1, h2, h3, h4⟩
  · rintro ⟨A, B, C, D, x, w, y, z, μ, rfl, h1, h2, h3, h4⟩
    exact (isCentrosymmetric_oddBlockMatrix_iff A B C D x w y z μ).mpr ⟨h1, h2, h3, h4⟩

end OddBlocks

/-! ### 4. Aitken's determinant factorization over arbitrary commutative rings -/

section AitkenDeterminant

variable {m : ℕ} {R : Type*} [CommRing R]

private lemma reversal_mul_eq_mul_reversal_elim {A D : Matrix (Fin m) (Fin m) R}
    (hAD : reversal m R * A = D * reversal m R) :
    reversal m R * A * reversal m R = D := by
  rw [hAD, Matrix.mul_assoc, reversal_mul_self, Matrix.mul_one]

/-- **Aitken's even-dimension determinant factorization**: over any commutative ring `R`, any
centrosymmetric block matrix `evenBlockMatrix A B C D` satisfies
`det (evenBlockMatrix A B C D) = det (A + B * J_m) * det (A - B * J_m)`. -/
theorem det_evenBlockMatrix_of_isCentrosymmetric {A B C D : Matrix (Fin m) (Fin m) R}
    (hM : (evenBlockMatrix A B C D).IsCentrosymmetric) :
    (evenBlockMatrix A B C D).det = (A + B * reversal m R).det * (A - B * reversal m R).det := by
  obtain ⟨hAD, rfl⟩ := (isCentrosymmetric_evenBlockMatrix_iff A B C D).mp hM
  let J : Matrix (Fin m) (Fin m) R := reversal m R
  have hJ : J * J = 1 := reversal_mul_self m R
  have hD : J * A * J = D := reversal_mul_eq_mul_reversal_elim hAD
  let L : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) R := Matrix.fromBlocks 1 0 J 1
  let U : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) R := Matrix.fromBlocks 1 0 (-J) 1
  have hL : L.det = 1 := by simp [L]
  have hU : U.det = 1 := by simp [U]
  have hprod :
      L * Matrix.fromBlocks A B (J * B * J) D * U =
        Matrix.fromBlocks (A - B * J) B 0 (J * A * J + J * B) := by
    simp only [L, U, fromBlocks_multiply, Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul,
      Matrix.mul_zero, add_zero, zero_add]
    congr 1
    · rw [Matrix.mul_neg, sub_eq_add_neg]
    · rw [Matrix.add_mul, Matrix.mul_neg, Matrix.mul_neg, ← hAD]
      abel
    · rw [← hD]
      have h1 : J * B + J * A * J = J * A * J + J * B := add_comm _ _
      exact h1
  have hdet_lhs :
      (L * Matrix.fromBlocks A B (J * B * J) D * U).det =
        (evenBlockMatrix A B (J * B * J) D).det := by
    rw [det_mul, det_mul, hL, hU, one_mul, mul_one, evenBlockMatrix_det]
  have hdet_rhs :
      (Matrix.fromBlocks (A - B * J) B 0 (J * A * J + J * B)).det =
        (A + B * J).det * (A - B * J).det := by
    rw [det_fromBlocks_zero₂₁, mul_comm (A - B * J).det]
    congr 1
    have hconj : J * (A + B * J) * J = J * A * J + J * B := by
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc J (B * J) J,
        Matrix.mul_assoc B J J, hJ, Matrix.mul_one]
    rw [← hconj, det_reversal_mul_mul_reversal]
  exact hdet_lhs.symm.trans ((congrArg Matrix.det hprod).trans hdet_rhs)

/-- **Aitken's odd-dimension determinant factorization**: over any commutative ring `R`, any
centrosymmetric block matrix `oddBlockMatrix A B C D x w y z μ` satisfies
`det (oddBlockMatrix A B C D x w y z μ) =`
`det (fromBlocks (A + B * J_m) x (2 • y) μ) * det (A - B * J_m)`. -/
theorem det_oddBlockMatrix_of_isCentrosymmetric {A B C D : Matrix (Fin m) (Fin m) R}
    {x w : Matrix (Fin m) (Fin 1) R} {y z : Matrix (Fin 1) (Fin m) R} {μ : R}
    (hM : (oddBlockMatrix A B C D x w y z μ).IsCentrosymmetric) :
    (oddBlockMatrix A B C D x w y z μ).det =
      (Matrix.fromBlocks (A + B * reversal m R) x ((2 : R) • y) (Matrix.of fun _ _ ↦ μ)).det *
        (A - B * reversal m R).det := by
  obtain ⟨hAD, rfl, rfl, rfl⟩ := (isCentrosymmetric_oddBlockMatrix_iff A B C D x w y z μ).mp hM
  let J : Matrix (Fin m) (Fin m) R := reversal m R
  have hJ : J * J = 1 := reversal_mul_self m R
  have hD : J * A * J = D := reversal_mul_eq_mul_reversal_elim hAD
  let μM : Matrix (Fin 1) (Fin 1) R := Matrix.of fun _ _ ↦ μ
  let M₁₁ : Matrix (Fin m ⊕ Fin 1) (Fin m ⊕ Fin 1) R := Matrix.fromBlocks A x (z * J) μM
  let M₁₂ : Matrix (Fin m ⊕ Fin 1) (Fin m) R := Matrix.fromRows B z
  let M₂₁ : Matrix (Fin m) (Fin m ⊕ Fin 1) R := Matrix.fromCols (J * B * J) (J * x)
  let S_R : Matrix (Fin m) (Fin m ⊕ Fin 1) R := Matrix.fromCols J 0
  let S_L : Matrix (Fin m) (Fin m ⊕ Fin 1) R := Matrix.fromCols (-J) 0
  let L : Matrix ((Fin m ⊕ Fin 1) ⊕ Fin m) ((Fin m ⊕ Fin 1) ⊕ Fin m) R :=
    Matrix.fromBlocks 1 0 S_L 1
  let U : Matrix ((Fin m ⊕ Fin 1) ⊕ Fin m) ((Fin m ⊕ Fin 1) ⊕ Fin m) R :=
    Matrix.fromBlocks 1 0 S_R 1
  have hL : L.det = 1 := by simp [L]
  have hU : U.det = 1 := by simp [U]
  have hM₁₂_S_R : M₁₂ * S_R = Matrix.fromBlocks (B * J) 0 (z * J) 0 := by
    ext (i | i) (j | j) <;> simp [M₁₂, S_R, Matrix.mul_apply]
  have hM₁₁_add :
      M₁₁ + M₁₂ * S_R = Matrix.fromBlocks (A + B * J) x ((2 : R) • (z * J)) μM := by
    rw [hM₁₂_S_R, show M₁₁ = Matrix.fromBlocks A x (z * J) μM from rfl, fromBlocks_add]
    congr 1
    · exact add_zero x
    · rw [two_smul]
    · exact add_zero μM
  have hD_S_R : D * S_R = Matrix.fromCols (J * A) 0 := by
    rw [show S_R = Matrix.fromCols J 0 from rfl, Matrix.mul_fromCols, Matrix.mul_zero, hAD]
  have hM₂₁_add : M₂₁ + D * S_R = Matrix.fromCols (J * (A + B * J)) (J * x) := by
    rw [hD_S_R]
    ext i (j | j)
    · simp [M₂₁, Matrix.mul_add, Matrix.mul_assoc, add_comm]
    · simp [M₂₁]
  have hS_L_M₁₁_add :
      S_L * (M₁₁ + M₁₂ * S_R) = Matrix.fromCols (-(J * (A + B * J))) (-(J * x)) := by
    rw [hM₁₁_add]
    simp [S_L, fromCols_mul_fromBlocks, Matrix.neg_mul]
  have hS_L_M₁₂ : S_L * M₁₂ = -(J * B) := by
    simp [S_L, M₁₂, fromCols_mul_fromRows]
  have h21 : S_L * (M₁₁ + M₁₂ * S_R) + (M₂₁ + D * S_R) = 0 := by
    rw [hS_L_M₁₁_add, hM₂₁_add]
    ext i (j | j) <;> simp
  have h22 : S_L * M₁₂ + D = D - J * B := by
    rw [hS_L_M₁₂, sub_eq_add_neg, add_comm]
  have hprod :
      L * Matrix.fromBlocks M₁₁ M₁₂ M₂₁ D * U =
        Matrix.fromBlocks (Matrix.fromBlocks (A + B * J) x ((2 : R) • (z * J)) μM) M₁₂ 0
          (D - J * B) := by
    rw [Matrix.mul_assoc]
    have hMU :
        Matrix.fromBlocks M₁₁ M₁₂ M₂₁ D * U =
          Matrix.fromBlocks (M₁₁ + M₁₂ * S_R) M₁₂ (M₂₁ + D * S_R) D := by
      simp [U, fromBlocks_multiply]
    rw [hMU]
    simp only [L, fromBlocks_multiply, Matrix.one_mul, Matrix.zero_mul, add_zero]
    rw [← hM₁₁_add]
    rw [h21, h22, hM₁₁_add]
  have hdet_lhs :
      (L * Matrix.fromBlocks M₁₁ M₁₂ M₂₁ D * U).det =
        (oddBlockMatrix A B (J * B * J) D x (J * x) (z * J) z μ).det := by
    rw [det_mul, det_mul, hL, hU, one_mul, mul_one, oddBlockMatrix_det]
  have hdet_rhs :
      (Matrix.fromBlocks (Matrix.fromBlocks (A + B * J) x ((2 : R) • (z * J)) μM) M₁₂ 0
          (D - J * B)).det =
        (Matrix.fromBlocks (A + B * J) x ((2 : R) • (z * J)) μM).det * (A - B * J).det := by
    rw [det_fromBlocks_zero₂₁]
    congr 1
    have hconj : J * (A - B * J) * J = D - J * B := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc J (B * J) J,
        Matrix.mul_assoc B J J, hJ, Matrix.mul_one, hD]
    rw [← hconj, det_reversal_mul_mul_reversal]
  exact hdet_lhs.symm.trans ((congrArg Matrix.det hprod).trans hdet_rhs)

end AitkenDeterminant

/-! ### 5. Concrete non-vacuity and sharpness witnesses -/

section Witnesses

/-- Concrete `2 × 2` nontrivial centrosymmetric matrix witness over `ℤ` verifying
`Matrix.IsCentrosymmetric` and Aitken's even-dimension determinant factorization. -/
private theorem isCentrosymmetric_fin_two_int_witness :
    let A : Matrix (Fin 1) (Fin 1) ℤ := Matrix.of fun _ _ ↦ 3
    let B : Matrix (Fin 1) (Fin 1) ℤ := Matrix.of fun _ _ ↦ 5
    let M : Matrix (Fin 2) (Fin 2) ℤ := evenBlockMatrix A B B A
    M.IsCentrosymmetric ∧
      M.det = -16 ∧
      (A + B * reversal 1 ℤ).det * (A - B * reversal 1 ℤ).det = -16 := by
  intro A B M
  have hM : M.IsCentrosymmetric := by
    rw [isCentrosymmetric_evenBlockMatrix_iff]
    constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [A, B, reversal_mul_apply, mul_reversal_apply]
  have hdet : M.det = -16 := by
    have hMeq : M = Matrix.of ![![3, 5], ![5, 3]] := by
      ext i j
      fin_cases i
      · fin_cases j
        · exact evenBlockMatrix_apply_inl_inl A B B A 0 0
        · exact evenBlockMatrix_apply_inl_inr A B B A 0 0
      · fin_cases j
        · exact evenBlockMatrix_apply_inr_inl A B B A 0 0
        · exact evenBlockMatrix_apply_inr_inr A B B A 0 0
    rw [hMeq, det_fin_two]
    norm_num
  refine ⟨hM, hdet, ?_⟩
  rw [← det_evenBlockMatrix_of_isCentrosymmetric hM, hdet]

/-- Concrete `3 × 3` nontrivial centrosymmetric matrix witness over `ℤ` verifying
`Matrix.IsCentrosymmetric` and Aitken's odd-dimension determinant factorization. -/
private theorem isCentrosymmetric_fin_three_int_witness :
    let A : Matrix (Fin 1) (Fin 1) ℤ := Matrix.of fun _ _ ↦ 2
    let B : Matrix (Fin 1) (Fin 1) ℤ := Matrix.of fun _ _ ↦ 1
    let x : Matrix (Fin 1) (Fin 1) ℤ := Matrix.of fun _ _ ↦ 3
    let y : Matrix (Fin 1) (Fin 1) ℤ := Matrix.of fun _ _ ↦ 4
    let M : Matrix (Fin 3) (Fin 3) ℤ := oddBlockMatrix A B B A x x y y 5
    M.IsCentrosymmetric ∧
      M.det = -9 ∧
      (Matrix.fromBlocks (A + B * reversal 1 ℤ) x ((2 : ℤ) • y)
          (Matrix.of fun _ _ ↦ (5 : ℤ))).det *
        (A - B * reversal 1 ℤ).det = -9 := by
  intro A B x y M
  have hM : M.IsCentrosymmetric := by
    rw [isCentrosymmetric_oddBlockMatrix_iff]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [A, B, x, y, reversal_mul_apply, mul_reversal_apply]
  have hfac :
      (Matrix.fromBlocks (A + B * reversal 1 ℤ) x ((2 : ℤ) • y)
          (Matrix.of fun _ _ ↦ (5 : ℤ))).det *
        (A - B * reversal 1 ℤ).det = -9 := by
    have h1 : A + B * reversal 1 ℤ = Matrix.of fun _ _ ↦ 3 := by
      ext i j; fin_cases i; fin_cases j; simp [A, B, mul_reversal_apply]
    have h2 : A - B * reversal 1 ℤ = Matrix.of fun _ _ ↦ 1 := by
      ext i j; fin_cases i; fin_cases j; simp [A, B, mul_reversal_apply]
    have h3 : (Matrix.fromBlocks (A + B * reversal 1 ℤ) x ((2 : ℤ) • y)
        (Matrix.of fun _ _ ↦ (5 : ℤ))).det = -9 := by
      rw [h1, ← det_reindex_self finSumFinEquiv]
      have hre : (Matrix.fromBlocks (Matrix.of fun _ _ : Fin 1 ↦ (3 : ℤ)) x ((2 : ℤ) • y)
          (Matrix.of fun _ _ : Fin 1 ↦ (5 : ℤ))).reindex finSumFinEquiv finSumFinEquiv =
          Matrix.of ![![(3 : ℤ), 3], ![8, 5]] := by
        ext i j
        fin_cases i <;> fin_cases j
        · exact fromBlocks_apply₁₁ (Matrix.of fun _ _ : Fin 1 ↦ (3 : ℤ)) x ((2 : ℤ) • y)
            (Matrix.of fun _ _ : Fin 1 ↦ (5 : ℤ)) 0 0
        · exact fromBlocks_apply₁₂ (Matrix.of fun _ _ : Fin 1 ↦ (3 : ℤ)) x ((2 : ℤ) • y)
            (Matrix.of fun _ _ : Fin 1 ↦ (5 : ℤ)) 0 0
        · change ((2 : ℤ) • y) 0 0 = 8
          simp [y]
        · exact fromBlocks_apply₂₂ (Matrix.of fun _ _ : Fin 1 ↦ (3 : ℤ)) x ((2 : ℤ) • y)
            (Matrix.of fun _ _ : Fin 1 ↦ (5 : ℤ)) 0 0
      rw [hre, det_fin_two]
      norm_num
    rw [h3, h2, det_unique]
    simp
  refine ⟨hM, ?_, hfac⟩
  rw [det_oddBlockMatrix_of_isCentrosymmetric hM, hfac]

/-- Explicit `2 × 2` non-centrosymmetric matrix over `ℤ` separating centrosymmetry from arbitrary
square matrices. -/
private theorem not_isCentrosymmetric_fin_two_int_witness :
    ¬ (Matrix.of ![![(1 : ℤ), 2], ![3, 4]]).IsCentrosymmetric := by
  intro h
  have h00 := h.apply 0 0
  simp at h00

end Witnesses

end Matrix
