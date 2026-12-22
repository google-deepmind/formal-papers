/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Design.ComplementarySequence.Basic
public import PaperLib.LinearAlgebra.Matrix.CirculantSpectral
public import Mathlib.LinearAlgebra.Matrix.HadamardMatrix

import PaperLib.Analysis.Fourier.CyclicDecimation

/-!
# Williamson Matrices, Periodic Autocorrelation, Power Spectral Density, and Compression

This module develops the algebraic and Fourier-analytic theory of Williamson matrices and
Williamson sequences:
- **Williamson block matrices and Hadamard construction**: the 4×4 Williamson block array
  `Matrix.williamsonBlockMatrix` and its `Fin (4 * n)` reindexing
  `Matrix.williamsonBlockMatrixFin`, the matrix quadruple predicate `Matrix.IsWilliamsonQuadruple`,
  Williamson's Hadamard matrix theorem
  (`Matrix.IsWilliamsonQuadruple.isHadamard_williamsonBlockMatrix`
  and `Matrix.IsWilliamsonQuadruple.isHadamard_williamsonBlockMatrixFin`), and the circulant
  specialization `Matrix.IsWilliamsonCirculant`.
- **Symmetric sequences and periodic autocorrelation**: `Matrix.IsSymmSeq`, its equivalence with
  row-circulant symmetry (`Matrix.isSymm_rowCirculant_iff_isSymmSeq`), the periodic
  autocorrelation function `Matrix.periodicAutocorrelation`, Williamson sequences
  `Matrix.IsWilliamsonSeq`, the exact bridge to circulant Williamson quadruples
  (`Matrix.isWilliamsonSeq_iff_isWilliamsonQuadruple_rowCirculant`), and 8-Williamson sequences
  `Matrix.IsEightWilliamsonSeq`.
- **Discrete Fourier transform, power spectral density, and compression**: `Matrix.seqDFT`,
  `Matrix.seqPSD`, the Wiener–Khinchin identity `Matrix.seqPSD_eq_dft_periodicAutocorrelation`,
  the PSD characterization of Williamson sequences (`Matrix.isWilliamsonSeq_iff_sum_seqPSD_eq`),
  PSD filtering criteria (`Matrix.not_isWilliamsonSeq_of_seqPSD_gt`,
  `Matrix.not_isWilliamsonSeq_of_seqPSD_add_gt`,
  `Matrix.not_isWilliamsonSeq_of_seqPSD_add_add_gt`), sequence compression `Matrix.seqCompress`,
  the Williamson compression theorem (`Matrix.IsWilliamsonSeq.sum_seqPSD_seqCompress` and
  `Matrix.IsWilliamsonSeq.sum_periodicAutocorrelation_seqCompress`), and the rowsum four-squares
  identity (`Matrix.IsWilliamsonSeq.rowsum_sq_add`).
- **Even Williamson conjecture and concrete witnesses**: the canonical open conjecture
  `Matrix.EvenWilliamsonConjecture`, its conditional Hadamard consequence, and concrete positive
  and negative witnesses at orders `2` and `3`.

## Main declarations

- `Matrix.williamsonBlockMatrix`, `Matrix.williamsonBlockMatrixFin`,
  `Matrix.IsWilliamsonQuadruple`, `Matrix.IsWilliamsonCirculant`: Williamson block arrays and
  Williamson matrix quadruples.
- `Matrix.IsWilliamsonQuadruple.isHadamard_williamsonBlockMatrix`,
  `Matrix.IsWilliamsonQuadruple.isHadamard_williamsonBlockMatrixFin`: Williamson's Hadamard
  matrix construction.
- `Matrix.IsSymmSeq`, `Matrix.isSymm_rowCirculant_iff_isSymmSeq`,
  `Matrix.periodicAutocorrelation`, `Matrix.rowCirculant_mul_transpose_apply`,
  `Matrix.IsWilliamsonSeq`, `Matrix.isWilliamsonSeq_iff_isWilliamsonQuadruple_rowCirculant`,
  `Matrix.IsEightWilliamsonSeq`: symmetric sequences, periodic autocorrelation, Williamson
  sequences, and 8-Williamson sequences.
- `Matrix.seqDFT`, `Matrix.seqPSD`, `Matrix.seqPSD_eq_dft_periodicAutocorrelation`,
  `Matrix.isWilliamsonSeq_iff_sum_seqPSD_eq`, `Matrix.isWilliamsonSeq_iff_forall_sum_seqPSD_eq`,
  `Matrix.not_isWilliamsonSeq_of_seqPSD_gt`, `Matrix.not_isWilliamsonSeq_of_seqPSD_add_gt`,
  `Matrix.not_isWilliamsonSeq_of_seqPSD_add_add_gt`: DFT, PSD, Wiener–Khinchin identity, and PSD
  filtering tests.
- `Matrix.seqCompress`, `Matrix.seqDFT_seqCompress`, `Matrix.seqPSD_seqCompress`,
  `Matrix.IsWilliamsonSeq.sum_seqPSD_seqCompress`,
  `Matrix.IsWilliamsonSeq.sum_periodicAutocorrelation_seqCompress`, `Matrix.seqRowSum`,
  `Matrix.IsWilliamsonSeq.rowsum_sq_add`: sequence compression, compression theorem, and rowsum
  identity.
- `Matrix.EvenWilliamsonConjecture`,
  `Matrix.evenWilliamsonConjecture_iff_exists_isWilliamsonCirculant`,
  `Matrix.exists_isHadamard_eight_mul_of_evenWilliamsonConjecture`,
  `Matrix.not_isWilliamsonSeq_const_one_orderTwo`: even Williamson conjecture and concrete
  obstruction witness.

## References

* Curtis Bright, Ilias Kotsireas, Vijay Ganesh, *Applying Computer Algebra Systems with SAT
  Solvers to the Williamson Conjecture*, arXiv:1804.01172 (2018) (source licensed under CC BY
  4.0).
-/

public section

open scoped BigOperators Matrix

namespace Matrix

/-! ### Williamson Block Matrices and Hadamard Theorem -/

section WilliamsonMatrix

/-- The `4 × 4` block Williamson array
`[[A, B, C, D], [-B, A, -D, C], [-C, D, A, -B], [-D, -C, B, A]]` indexed by `Fin 4 × Fin n`. -/
def williamsonBlockMatrix {n : ℕ} {R : Type*} [Neg R]
    (A B C D : Matrix (Fin n) (Fin n) R) : Matrix (Fin 4 × Fin n) (Fin 4 × Fin n) R :=
  Matrix.of fun ⟨p, i⟩ ⟨q, j⟩ ↦
    match p, q with
    | ⟨0, _⟩, ⟨0, _⟩ => A i j
    | ⟨0, _⟩, ⟨1, _⟩ => B i j
    | ⟨0, _⟩, ⟨2, _⟩ => C i j
    | ⟨0, _⟩, ⟨3, _⟩ => D i j
    | ⟨1, _⟩, ⟨0, _⟩ => -B i j
    | ⟨1, _⟩, ⟨1, _⟩ => A i j
    | ⟨1, _⟩, ⟨2, _⟩ => -D i j
    | ⟨1, _⟩, ⟨3, _⟩ => C i j
    | ⟨2, _⟩, ⟨0, _⟩ => -C i j
    | ⟨2, _⟩, ⟨1, _⟩ => D i j
    | ⟨2, _⟩, ⟨2, _⟩ => A i j
    | ⟨2, _⟩, ⟨3, _⟩ => -B i j
    | ⟨3, _⟩, ⟨0, _⟩ => -D i j
    | ⟨3, _⟩, ⟨1, _⟩ => -C i j
    | ⟨3, _⟩, ⟨2, _⟩ => B i j
    | ⟨3, _⟩, ⟨3, _⟩ => A i j

/-- Definitional unfolding of `Matrix.williamsonBlockMatrix`. -/
theorem williamsonBlockMatrix_def {n : ℕ} {R : Type*} [Neg R]
    (A B C D : Matrix (Fin n) (Fin n) R) :
    williamsonBlockMatrix A B C D =
      Matrix.of fun ⟨p, i⟩ ⟨q, j⟩ ↦
        match p, q with
        | ⟨0, _⟩, ⟨0, _⟩ => A i j
        | ⟨0, _⟩, ⟨1, _⟩ => B i j
        | ⟨0, _⟩, ⟨2, _⟩ => C i j
        | ⟨0, _⟩, ⟨3, _⟩ => D i j
        | ⟨1, _⟩, ⟨0, _⟩ => -B i j
        | ⟨1, _⟩, ⟨1, _⟩ => A i j
        | ⟨1, _⟩, ⟨2, _⟩ => -D i j
        | ⟨1, _⟩, ⟨3, _⟩ => C i j
        | ⟨2, _⟩, ⟨0, _⟩ => -C i j
        | ⟨2, _⟩, ⟨1, _⟩ => D i j
        | ⟨2, _⟩, ⟨2, _⟩ => A i j
        | ⟨2, _⟩, ⟨3, _⟩ => -B i j
        | ⟨3, _⟩, ⟨0, _⟩ => -D i j
        | ⟨3, _⟩, ⟨1, _⟩ => -C i j
        | ⟨3, _⟩, ⟨2, _⟩ => B i j
        | ⟨3, _⟩, ⟨3, _⟩ => A i j := by rfl

/-- Entrywise evaluation of `Matrix.williamsonBlockMatrix`. -/
@[simp, grind =]
theorem williamsonBlockMatrix_apply {n : ℕ} {R : Type*} [Neg R]
    (A B C D : Matrix (Fin n) (Fin n) R) (p q : Fin 4) (i j : Fin n) :
    williamsonBlockMatrix A B C D (p, i) (q, j) =
      match p, q with
      | ⟨0, _⟩, ⟨0, _⟩ => A i j
      | ⟨0, _⟩, ⟨1, _⟩ => B i j
      | ⟨0, _⟩, ⟨2, _⟩ => C i j
      | ⟨0, _⟩, ⟨3, _⟩ => D i j
      | ⟨1, _⟩, ⟨0, _⟩ => -B i j
      | ⟨1, _⟩, ⟨1, _⟩ => A i j
      | ⟨1, _⟩, ⟨2, _⟩ => -D i j
      | ⟨1, _⟩, ⟨3, _⟩ => C i j
      | ⟨2, _⟩, ⟨0, _⟩ => -C i j
      | ⟨2, _⟩, ⟨1, _⟩ => D i j
      | ⟨2, _⟩, ⟨2, _⟩ => A i j
      | ⟨2, _⟩, ⟨3, _⟩ => -B i j
      | ⟨3, _⟩, ⟨0, _⟩ => -D i j
      | ⟨3, _⟩, ⟨1, _⟩ => -C i j
      | ⟨3, _⟩, ⟨2, _⟩ => B i j
      | ⟨3, _⟩, ⟨3, _⟩ => A i j := by rfl

/-- The `4n × 4n` Williamson block matrix indexed by `Fin (4 * n)` via `finProdFinEquiv`. -/
def williamsonBlockMatrixFin {n : ℕ} {R : Type*} [Neg R]
    (A B C D : Matrix (Fin n) (Fin n) R) : Matrix (Fin (4 * n)) (Fin (4 * n)) R :=
  reindex finProdFinEquiv finProdFinEquiv (williamsonBlockMatrix A B C D)

/-- Definitional unfolding of `Matrix.williamsonBlockMatrixFin`. -/
theorem williamsonBlockMatrixFin_def {n : ℕ} {R : Type*} [Neg R]
    (A B C D : Matrix (Fin n) (Fin n) R) :
    williamsonBlockMatrixFin A B C D =
      reindex finProdFinEquiv finProdFinEquiv (williamsonBlockMatrix A B C D) := by rfl

/-- Entrywise evaluation of `Matrix.williamsonBlockMatrixFin`. -/
@[simp, grind =]
theorem williamsonBlockMatrixFin_apply {n : ℕ} {R : Type*} [Neg R]
    (A B C D : Matrix (Fin n) (Fin n) R) (r s : Fin (4 * n)) :
    williamsonBlockMatrixFin A B C D r s =
      williamsonBlockMatrix A B C D (finProdFinEquiv.symm r) (finProdFinEquiv.symm s) := by rfl

/-- A quadruple of `n × n` integer matrices `(A, B, C, D)` is a Williamson quadruple if all entries
are `±1`, each matrix is symmetric, all pairs commute, and `A^2 + B^2 + C^2 + D^2 = (4n) • 1`. -/
def IsWilliamsonQuadruple {n : ℕ} (A B C D : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  (∀ i j, A i j = 1 ∨ A i j = -1) ∧
  (∀ i j, B i j = 1 ∨ B i j = -1) ∧
  (∀ i j, C i j = 1 ∨ C i j = -1) ∧
  (∀ i j, D i j = 1 ∨ D i j = -1) ∧
  A.IsSymm ∧ B.IsSymm ∧ C.IsSymm ∧ D.IsSymm ∧
  Commute A B ∧ Commute A C ∧ Commute A D ∧
  Commute B C ∧ Commute B D ∧ Commute C D ∧
  A ^ 2 + B ^ 2 + C ^ 2 + D ^ 2 = (4 * n : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ)

/-- Definitional equality unfolding `Matrix.IsWilliamsonQuadruple`. -/
theorem isWilliamsonQuadruple_def {n : ℕ} (A B C D : Matrix (Fin n) (Fin n) ℤ) :
    IsWilliamsonQuadruple A B C D =
      ((∀ i j, A i j = 1 ∨ A i j = -1) ∧
      (∀ i j, B i j = 1 ∨ B i j = -1) ∧
      (∀ i j, C i j = 1 ∨ C i j = -1) ∧
      (∀ i j, D i j = 1 ∨ D i j = -1) ∧
      A.IsSymm ∧ B.IsSymm ∧ C.IsSymm ∧ D.IsSymm ∧
      Commute A B ∧ Commute A C ∧ Commute A D ∧
      Commute B C ∧ Commute B D ∧ Commute C D ∧
      A ^ 2 + B ^ 2 + C ^ 2 + D ^ 2 = (4 * n : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ)) := by rfl

/-- Characterization of `Matrix.IsWilliamsonQuadruple` by `±1` entries, symmetry, pairwise
commutativity, and the sum-of-squares identity. -/
@[grind =]
theorem isWilliamsonQuadruple_iff {n : ℕ} (A B C D : Matrix (Fin n) (Fin n) ℤ) :
    IsWilliamsonQuadruple A B C D ↔
      (∀ i j, A i j = 1 ∨ A i j = -1) ∧
      (∀ i j, B i j = 1 ∨ B i j = -1) ∧
      (∀ i j, C i j = 1 ∨ C i j = -1) ∧
      (∀ i j, D i j = 1 ∨ D i j = -1) ∧
      A.IsSymm ∧ B.IsSymm ∧ C.IsSymm ∧ D.IsSymm ∧
      Commute A B ∧ Commute A C ∧ Commute A D ∧
      Commute B C ∧ Commute B D ∧ Commute C D ∧
      A ^ 2 + B ^ 2 + C ^ 2 + D ^ 2 = (4 * n : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ) := by rfl

private lemma mem_unitary_int_of_pm_one {x : ℤ} (hx : x = 1 ∨ x = -1) : x ∈ unitary ℤ :=
  Unitary.mem_iff_eq_one_or_eq_neg_one.mpr hx

private lemma mem_unitary_int_neg_of_pm_one {x : ℤ} (hx : x = 1 ∨ x = -1) : -x ∈ unitary ℤ := by
  refine Unitary.mem_iff_eq_one_or_eq_neg_one.mpr ?_
  rcases hx with rfl | rfl
  · exact Or.inr rfl
  · exact Or.inl rfl

private lemma sum_row_mul_row_of_isSymm {n : ℕ} {X Y : Matrix (Fin n) (Fin n) ℤ}
    (hY : Y.IsSymm) (i j : Fin n) :
    ∑ x : Fin n, X i x * Y j x = (X * Y) i j := by
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [hY.apply x j]

private lemma sum_col_mul_col_of_isSymm {n : ℕ} {X Y : Matrix (Fin n) (Fin n) ℤ}
    (hX : X.IsSymm) (i j : Fin n) :
    ∑ x : Fin n, X x i * Y x j = (X * Y) i j := by
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [hX.apply i x]

private lemma williamson_block_mul_eq {n : ℕ} {A B C D : Matrix (Fin n) (Fin n) ℤ}
    (hA : A.IsSymm) (hB : B.IsSymm) (hC : C.IsSymm) (hD : D.IsSymm)
    (hAB : Commute A B) (hAC : Commute A C) (hAD : Commute A D)
    (hBC : Commute B C) (hBD : Commute B D) (hCD : Commute C D)
    (hsq : A ^ 2 + B ^ 2 + C ^ 2 + D ^ 2 = (4 * n : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ)) :
    williamsonBlockMatrix A B C D * (williamsonBlockMatrix A B C D)ᴴ =
        (Fintype.card (Fin 4 × Fin n) : ℤ) • 1 ∧
      (williamsonBlockMatrix A B C D)ᴴ * williamsonBlockMatrix A B C D =
        (Fintype.card (Fin 4 × Fin n) : ℤ) • 1 := by
  have hdiag : ∀ i j : Fin n,
      (A * A) i j + (B * B) i j + (C * C) i j + (D * D) i j =
        (4 * n : ℤ) * (if i = j then 1 else 0) := fun i j ↦ by
    have h := congrFun (congrFun hsq i) j
    simpa [pow_two, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] using h
  have hcard : (Fintype.card (Fin 4 × Fin n) : ℤ) = (4 * n : ℤ) := by
    simp [Fintype.card_prod]
  constructor
  · refine Matrix.ext fun ⟨p, i⟩ ⟨q, j⟩ ↦ ?_
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_four]
    simp only [conjTranspose_apply, star_trivial, williamsonBlockMatrix_apply, hcard,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    fin_cases p <;> fin_cases q <;>
      simp only [Prod.mk.injEq, true_and, mul_neg, neg_mul, neg_neg,
        Finset.sum_neg_distrib, sum_row_mul_row_of_isSymm hA, sum_row_mul_row_of_isSymm hB,
        sum_row_mul_row_of_isSymm hC, sum_row_mul_row_of_isSymm hD]
    all_goals try simp only [Fin.mk.injEq, Nat.reduceEqDiff, false_and, ↓reduceIte, mul_zero]
    · exact hdiag i j
    · rw [hAB.eq, hCD.eq]; ring
    · rw [hAC.eq, hBD.eq]; ring
    · rw [hAD.eq, hBC.eq]; ring
    · rw [hAB.eq, hCD.eq]; ring
    · linarith [hdiag i j]
    · rw [hBC.eq, hAD.eq]; ring
    · rw [hBD.eq, hAC.eq]; ring
    · rw [hAC.eq, hBD.eq]; ring
    · rw [hBC.eq, hAD.eq]; ring
    · linarith [hdiag i j]
    · rw [hCD.eq, hAB.eq]; ring
    · rw [hAD.eq, hBC.eq]; ring
    · rw [hBD.eq, hAC.eq]; ring
    · rw [hCD.eq, hAB.eq]; ring
    · linarith [hdiag i j]
  · refine Matrix.ext fun ⟨p, i⟩ ⟨q, j⟩ ↦ ?_
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_four]
    simp only [conjTranspose_apply, star_trivial, williamsonBlockMatrix_apply, hcard,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    fin_cases p <;> fin_cases q <;>
      simp only [Prod.mk.injEq, true_and, mul_neg, neg_mul, neg_neg,
        Finset.sum_neg_distrib, sum_col_mul_col_of_isSymm hA, sum_col_mul_col_of_isSymm hB,
        sum_col_mul_col_of_isSymm hC, sum_col_mul_col_of_isSymm hD]
    all_goals try simp only [Fin.mk.injEq, Nat.reduceEqDiff, false_and, ↓reduceIte, mul_zero]
    · exact hdiag i j
    · rw [hAB.eq, hCD.eq]; ring
    · rw [hAC.eq, hBD.eq]; ring
    · rw [hAD.eq, hBC.eq]; ring
    · rw [hAB.eq, hCD.eq]; ring
    · linarith [hdiag i j]
    · rw [hBC.eq, hAD.eq]; ring
    · rw [hBD.eq, hAC.eq]; ring
    · rw [hAC.eq, hBD.eq]; ring
    · rw [hBC.eq, hAD.eq]; ring
    · linarith [hdiag i j]
    · rw [hCD.eq, hAB.eq]; ring
    · rw [hAD.eq, hBC.eq]; ring
    · rw [hBD.eq, hAC.eq]; ring
    · rw [hCD.eq, hAB.eq]; ring
    · linarith [hdiag i j]

/-- **Williamson's Hadamard matrix theorem** (block-indexed form): for any Williamson quadruple
`(A, B, C, D)` of order `n`, `williamsonBlockMatrix A B C D` is a Hadamard matrix of order `4n`. -/
theorem IsWilliamsonQuadruple.isHadamard_williamsonBlockMatrix {n : ℕ}
    {A B C D : Matrix (Fin n) (Fin n) ℤ} (h : IsWilliamsonQuadruple A B C D) :
    (williamsonBlockMatrix A B C D).IsHadamard := by
  rcases h with ⟨hA1, hB1, hC1, hD1, hAs, hBs, hCs, hDs, hAB, hAC, hAD, hBC, hBD, hCD, hsq⟩
  have hmul := williamson_block_mul_eq hAs hBs hCs hDs hAB hAC hAD hBC hBD hCD hsq
  refine ⟨fun ⟨p, i⟩ ⟨q, j⟩ ↦ ?_, hmul.1, hmul.2⟩
  fin_cases p <;> fin_cases q <;>
    simp only [williamsonBlockMatrix_apply]
  · exact mem_unitary_int_of_pm_one (hA1 i j)
  · exact mem_unitary_int_of_pm_one (hB1 i j)
  · exact mem_unitary_int_of_pm_one (hC1 i j)
  · exact mem_unitary_int_of_pm_one (hD1 i j)
  · exact mem_unitary_int_neg_of_pm_one (hB1 i j)
  · exact mem_unitary_int_of_pm_one (hA1 i j)
  · exact mem_unitary_int_neg_of_pm_one (hD1 i j)
  · exact mem_unitary_int_of_pm_one (hC1 i j)
  · exact mem_unitary_int_neg_of_pm_one (hC1 i j)
  · exact mem_unitary_int_of_pm_one (hD1 i j)
  · exact mem_unitary_int_of_pm_one (hA1 i j)
  · exact mem_unitary_int_neg_of_pm_one (hB1 i j)
  · exact mem_unitary_int_neg_of_pm_one (hD1 i j)
  · exact mem_unitary_int_neg_of_pm_one (hC1 i j)
  · exact mem_unitary_int_of_pm_one (hB1 i j)
  · exact mem_unitary_int_of_pm_one (hA1 i j)

/-- **Williamson's Hadamard matrix theorem** (`Fin (4 * n)` form): for any Williamson quadruple
`(A, B, C, D)` of order `n`, `williamsonBlockMatrixFin A B C D` is a Hadamard matrix of order
`4n`. -/
theorem IsWilliamsonQuadruple.isHadamard_williamsonBlockMatrixFin {n : ℕ}
    {A B C D : Matrix (Fin n) (Fin n) ℤ} (h : IsWilliamsonQuadruple A B C D) :
    (williamsonBlockMatrixFin A B C D).IsHadamard :=
  h.isHadamard_williamsonBlockMatrix.reindex finProdFinEquiv finProdFinEquiv

/-- A quadruple `(A, B, C, D)` of `n × n` integer matrices is a circulant Williamson quadruple if it
is a Williamson quadruple and each matrix is row-circulant. -/
def IsWilliamsonCirculant {n : ℕ} (A B C D : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  IsWilliamsonQuadruple A B C D ∧
  ∃ a b c d : Fin n → ℤ,
    A = rowCirculant a ∧ B = rowCirculant b ∧ C = rowCirculant c ∧ D = rowCirculant d

/-- Definitional equality unfolding `Matrix.IsWilliamsonCirculant`. -/
theorem isWilliamsonCirculant_def {n : ℕ} (A B C D : Matrix (Fin n) (Fin n) ℤ) :
    IsWilliamsonCirculant A B C D =
      (IsWilliamsonQuadruple A B C D ∧
      ∃ a b c d : Fin n → ℤ,
        A = rowCirculant a ∧ B = rowCirculant b ∧ C = rowCirculant c ∧ D = rowCirculant d) := by
  rfl

/-- Characterization of `Matrix.IsWilliamsonCirculant`. -/
@[grind =]
theorem isWilliamsonCirculant_iff {n : ℕ} (A B C D : Matrix (Fin n) (Fin n) ℤ) :
    IsWilliamsonCirculant A B C D ↔
      IsWilliamsonQuadruple A B C D ∧
      ∃ a b c d : Fin n → ℤ,
        A = rowCirculant a ∧ B = rowCirculant b ∧ C = rowCirculant c ∧ D = rowCirculant d := by
  rfl

end WilliamsonMatrix

/-! ### Symmetric Sequences, Periodic Autocorrelation, and Williamson Sequences -/

section SequencesAndPAF

/-- A sequence `a : Fin n → α` is symmetric if `a (-i) = a i` for all `i : Fin n` (with additive
negation modulo `n`). -/
def IsSymmSeq {n : ℕ} {α : Type*} (a : Fin n → α) : Prop :=
  ∀ i : Fin n, a (-i) = a i

/-- Definitional equality unfolding `Matrix.IsSymmSeq`. -/
theorem isSymmSeq_def {n : ℕ} {α : Type*} (a : Fin n → α) :
    IsSymmSeq a = ∀ i : Fin n, a (-i) = a i := by rfl

/-- Characterization of `Matrix.IsSymmSeq`. -/
@[grind =]
theorem isSymmSeq_iff {n : ℕ} {α : Type*} (a : Fin n → α) :
    IsSymmSeq a ↔ ∀ i : Fin n, a (-i) = a i := by rfl

/-- Coordinate-value characterization of `Matrix.IsSymmSeq`: `a i = a (n - i)` for all
`1 ≤ i < n`. -/
theorem isSymmSeq_iff_val {n : ℕ} {α : Type*} (a : Fin n → α) :
    IsSymmSeq a ↔
      ∀ i : ℕ, (hi1 : 1 ≤ i) → (hi : i < n) → a ⟨i, hi⟩ = a ⟨n - i, by omega⟩ := by
  constructor
  · intro h i hi1 hin
    have hneg : -(⟨i, hin⟩ : Fin n) = ⟨n - i, by omega⟩ := by
      apply Fin.ext
      rw [Fin.val_neg']
      change (n - i) % n = n - i
      exact Nat.mod_eq_of_lt (by omega)
    exact (h ⟨i, hin⟩).symm.trans (congrArg a hneg)
  · intro h i
    by_cases hi0 : i.val = 0
    · have hneg : -i = i := by
        apply Fin.ext
        rw [Fin.val_neg', hi0, Nat.sub_zero, Nat.mod_self]
      rw [hneg]
    · have hpos : 1 ≤ i.val := Nat.one_le_iff_ne_zero.mpr hi0
      have hi_lt : i.val < n := i.isLt
      have hneg : -i = ⟨n - i.val, by omega⟩ := by
        apply Fin.ext
        rw [Fin.val_neg']
        exact Nat.mod_eq_of_lt (by omega)
      rw [hneg, ← h i.val hpos hi_lt]

/-- A row-circulant matrix `rowCirculant a` is symmetric if and only if its first row `a` is a
symmetric sequence. -/
theorem isSymm_rowCirculant_iff_isSymmSeq {n : ℕ} {α : Type*} (a : Fin n → α) :
    (rowCirculant a).IsSymm ↔ IsSymmSeq a := by
  rw [Matrix.IsSymm, transpose_rowCirculant, rowCirculant_eq_circulant_neg, Fin.circulant_inj]
  constructor
  · intro h i
    exact (congrFun h i).symm
  · intro h
    ext i
    exact (h i).symm

/-- The periodic autocorrelation function (PAF) of `a : Fin n → R` at cyclic shift `s : Fin n`:
`∑ k : Fin n, a k * a (k + s)`. -/
def periodicAutocorrelation {n : ℕ} {R : Type*} [CommSemiring R] (a : Fin n → R) (s : Fin n) :
    R :=
  match n with
  | 0 => Fin.elim0 s
  | m + 1 =>
    PaperLib.ZMod.paf (fun x : ZMod (m + 1) ↦ a ((ZMod.finEquiv (m + 1)).symm x))
      (ZMod.finEquiv (m + 1) s)

/-- Pointwise evaluation formula for `Matrix.periodicAutocorrelation`. -/
@[simp, grind =]
theorem periodicAutocorrelation_apply {n : ℕ} {R : Type*} [CommSemiring R]
    (a : Fin n → R) (s : Fin n) :
    periodicAutocorrelation a s = ∑ k : Fin n, a k * a (k + s) := by
  cases n with
  | zero => exact Fin.elim0 s
  | succ m => exact PaperLib.ZMod.paf_comp_finEquiv_symm a s

/-- Definitional equality unfolding `Matrix.periodicAutocorrelation`. -/
theorem periodicAutocorrelation_def {n : ℕ} {R : Type*} [CommSemiring R] (a : Fin n → R) :
    periodicAutocorrelation a = fun s ↦ ∑ k : Fin n, a k * a (k + s) :=
  funext fun s ↦ periodicAutocorrelation_apply a s

/-- For any `±1` sequence `a : Fin n → ℤ` with `[NeZero n]`, the zero-shift periodic
autocorrelation equals `n`. -/
theorem periodicAutocorrelation_zero_of_pm_one {n : ℕ} [NeZero n] {a : Fin n → ℤ}
    (ha : ∀ i, a i = 1 ∨ a i = -1) :
    periodicAutocorrelation a 0 = (n : ℤ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  change PaperLib.ZMod.paf (fun x : ZMod (m + 1) ↦ a ((ZMod.finEquiv (m + 1)).symm x))
    (ZMod.finEquiv (m + 1) 0) = ((m + 1 : ℕ) : ℤ)
  rw [map_zero]
  exact PaperLib.ZMod.paf_zero_pmOne fun x ↦ ha _

/-- Evenness of periodic autocorrelation: `PAF a (-s) = PAF a s`. -/
theorem periodicAutocorrelation_neg {n : ℕ} {R : Type*} [CommSemiring R]
    (a : Fin n → R) (s : Fin n) :
    periodicAutocorrelation a (-s) = periodicAutocorrelation a s := by
  cases n with
  | zero => exact Fin.elim0 s
  | succ m =>
    change PaperLib.ZMod.paf (fun x : ZMod (m + 1) ↦ a ((ZMod.finEquiv (m + 1)).symm x))
        (ZMod.finEquiv (m + 1) (-s)) =
      PaperLib.ZMod.paf (fun x : ZMod (m + 1) ↦ a ((ZMod.finEquiv (m + 1)).symm x))
        (ZMod.finEquiv (m + 1) s)
    rw [map_neg, PaperLib.ZMod.paf_neg]

/-- Sign invariance of periodic autocorrelation: `PAF (-a) s = PAF a s`. -/
theorem periodicAutocorrelation_neg_seq {n : ℕ} {R : Type*} [CommRing R]
    (a : Fin n → R) (s : Fin n) :
    periodicAutocorrelation (-a) s = periodicAutocorrelation a s := by
  cases n with
  | zero => exact Fin.elim0 s
  | succ m =>
    change PaperLib.ZMod.paf (-(fun x : ZMod (m + 1) ↦ a ((ZMod.finEquiv (m + 1)).symm x)))
        (ZMod.finEquiv (m + 1) s) =
      PaperLib.ZMod.paf (fun x : ZMod (m + 1) ↦ a ((ZMod.finEquiv (m + 1)).symm x))
        (ZMod.finEquiv (m + 1) s)
    exact PaperLib.ZMod.paf_neg_seq _ _

/-- Cyclic shift invariance of periodic autocorrelation: `PAF (fun k ↦ a (k + c)) s = PAF a s`. -/
theorem periodicAutocorrelation_shift {n : ℕ} {R : Type*} [CommSemiring R]
    (a : Fin n → R) (c s : Fin n) :
    periodicAutocorrelation (fun k ↦ a (k + c)) s = periodicAutocorrelation a s := by
  cases n with
  | zero => exact Fin.elim0 s
  | succ m =>
    change PaperLib.ZMod.paf
        (fun x : ZMod (m + 1) ↦ a ((ZMod.finEquiv (m + 1)).symm x + c))
        (ZMod.finEquiv (m + 1) s) =
      PaperLib.ZMod.paf (fun x : ZMod (m + 1) ↦ a ((ZMod.finEquiv (m + 1)).symm x))
        (ZMod.finEquiv (m + 1) s)
    have hfn :
        (fun x : ZMod (m + 1) ↦ a ((ZMod.finEquiv (m + 1)).symm x + c)) =
          ZMod.cyclicTranslate (-(ZMod.finEquiv (m + 1) c))
            (fun x : ZMod (m + 1) ↦ a ((ZMod.finEquiv (m + 1)).symm x)) := by
      ext x
      rw [ZMod.cyclicTranslate_apply, sub_neg_eq_add, map_add, RingEquiv.symm_apply_apply]
    rw [hfn, PaperLib.ZMod.paf_cyclicTranslate]

/-- Entrywise formula for `rowCirculant a * (rowCirculant a)ᵀ`: its `(i, j)` entry is
`periodicAutocorrelation a (i - j)`. -/
theorem rowCirculant_mul_transpose_apply {n : ℕ} {R : Type*} [CommSemiring R]
    (a : Fin n → R) (i j : Fin n) :
    (rowCirculant a * (rowCirculant a)ᵀ) i j = periodicAutocorrelation a (i - j) := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ m =>
    rw [Matrix.mul_apply, periodicAutocorrelation_apply]
    refine Fintype.sum_equiv (Equiv.subRight i) _ _ fun k ↦ ?_
    simp only [rowCirculant_apply, transpose_apply, Equiv.subRight_apply]
    congr 2
    abel

private lemma rowCirculant_sq_apply {n : ℕ} {R : Type*} [CommSemiring R] {a : Fin n → R}
    (hsa : IsSymmSeq a) (i j : Fin n) :
    (rowCirculant a ^ 2) i j = periodicAutocorrelation a (i - j) := by
  have hsymm : (rowCirculant a)ᵀ = rowCirculant a := (isSymm_rowCirculant_iff_isSymmSeq a).mpr hsa
  calc (rowCirculant a ^ 2) i j
      = (rowCirculant a * rowCirculant a) i j := by rw [pow_two]
    _ = (rowCirculant a * (rowCirculant a)ᵀ) i j := by rw [hsymm]
    _ = periodicAutocorrelation a (i - j) := rowCirculant_mul_transpose_apply a i j

/-- Four `±1` sequences `a, b, c, d : Fin n → ℤ` form a Williamson sequence quadruple if each is
symmetric and their periodic autocorrelations sum to `0` at every shift `1 ≤ s ≤ ⌊n / 2⌋`. -/
def IsWilliamsonSeq {n : ℕ} (a b c d : Fin n → ℤ) : Prop :=
  (∀ i, a i = 1 ∨ a i = -1) ∧
  (∀ i, b i = 1 ∨ b i = -1) ∧
  (∀ i, c i = 1 ∨ c i = -1) ∧
  (∀ i, d i = 1 ∨ d i = -1) ∧
  IsSymmSeq a ∧ IsSymmSeq b ∧ IsSymmSeq c ∧ IsSymmSeq d ∧
  ∀ s : Fin n, 1 ≤ s.val → s.val ≤ n / 2 →
    periodicAutocorrelation a s + periodicAutocorrelation b s +
      periodicAutocorrelation c s + periodicAutocorrelation d s = 0

/-- Definitional equality unfolding `Matrix.IsWilliamsonSeq`. -/
theorem isWilliamsonSeq_def {n : ℕ} (a b c d : Fin n → ℤ) :
    IsWilliamsonSeq a b c d =
      ((∀ i, a i = 1 ∨ a i = -1) ∧
      (∀ i, b i = 1 ∨ b i = -1) ∧
      (∀ i, c i = 1 ∨ c i = -1) ∧
      (∀ i, d i = 1 ∨ d i = -1) ∧
      IsSymmSeq a ∧ IsSymmSeq b ∧ IsSymmSeq c ∧ IsSymmSeq d ∧
      ∀ s : Fin n, 1 ≤ s.val → s.val ≤ n / 2 →
        periodicAutocorrelation a s + periodicAutocorrelation b s +
          periodicAutocorrelation c s + periodicAutocorrelation d s = 0) := by rfl

/-- Characterization of `Matrix.IsWilliamsonSeq`. -/
@[grind =]
theorem isWilliamsonSeq_iff {n : ℕ} (a b c d : Fin n → ℤ) :
    IsWilliamsonSeq a b c d ↔
      (∀ i, a i = 1 ∨ a i = -1) ∧
      (∀ i, b i = 1 ∨ b i = -1) ∧
      (∀ i, c i = 1 ∨ c i = -1) ∧
      (∀ i, d i = 1 ∨ d i = -1) ∧
      IsSymmSeq a ∧ IsSymmSeq b ∧ IsSymmSeq c ∧ IsSymmSeq d ∧
      ∀ s : Fin n, 1 ≤ s.val → s.val ≤ n / 2 →
        periodicAutocorrelation a s + periodicAutocorrelation b s +
          periodicAutocorrelation c s + periodicAutocorrelation d s = 0 := by rfl

private lemma fin_neg_val_le_half {n : ℕ} {s : Fin n} (_hs0 : s.val ≠ 0) (hs : ¬ s.val ≤ n / 2) :
    1 ≤ (-s).val ∧ (-s).val ≤ n / 2 := by
  have hlt : s.val < n := s.isLt
  have hval : (-s).val = n - s.val := by
    rw [Fin.val_neg']
    exact Nat.mod_eq_of_lt (by omega)
  rw [hval]
  omega

/-- For a Williamson sequence quadruple, the periodic autocorrelations sum to `0` at every nonzero
shift `s`. -/
theorem IsWilliamsonSeq.sum_periodicAutocorrelation_eq_zero {n : ℕ} {a b c d : Fin n → ℤ}
    (h : IsWilliamsonSeq a b c d) {s : Fin n} (hs : s.val ≠ 0) :
    periodicAutocorrelation a s + periodicAutocorrelation b s +
      periodicAutocorrelation c s + periodicAutocorrelation d s = 0 := by
  have hhalf := h.2.2.2.2.2.2.2.2
  by_cases hle : s.val ≤ n / 2
  · exact hhalf s (Nat.one_le_iff_ne_zero.mpr hs) hle
  · obtain ⟨h1, h2⟩ := fin_neg_val_le_half hs hle
    have hneg := hhalf (-s) h1 h2
    rwa [periodicAutocorrelation_neg, periodicAutocorrelation_neg,
      periodicAutocorrelation_neg, periodicAutocorrelation_neg] at hneg

/-- For a Williamson sequence quadruple with `[NeZero n]`, the zero-shift periodic autocorrelations
sum to `4 * n`. -/
theorem IsWilliamsonSeq.sum_periodicAutocorrelation_zero {n : ℕ} [NeZero n] {a b c d : Fin n → ℤ}
    (h : IsWilliamsonSeq a b c d) :
    periodicAutocorrelation a 0 + periodicAutocorrelation b 0 +
      periodicAutocorrelation c 0 + periodicAutocorrelation d 0 = 4 * (n : ℤ) := by
  rcases h with ⟨ha, hb, hc, hd, -⟩
  rw [periodicAutocorrelation_zero_of_pm_one ha, periodicAutocorrelation_zero_of_pm_one hb,
    periodicAutocorrelation_zero_of_pm_one hc, periodicAutocorrelation_zero_of_pm_one hd]
  ring

/-- Four sequences `a, b, c, d : Fin n → ℤ` form a Williamson sequence quadruple if and only if
their row-circulant matrices form a Williamson matrix quadruple. -/
theorem isWilliamsonSeq_iff_isWilliamsonQuadruple_rowCirculant {n : ℕ} (a b c d : Fin n → ℤ) :
    IsWilliamsonSeq a b c d ↔
      IsWilliamsonQuadruple (rowCirculant a) (rowCirculant b)
        (rowCirculant c) (rowCirculant d) := by
  constructor
  · intro h
    rcases h with ⟨ha, hb, hc, hd, hsa, hsb, hsc, hsd, hhalf⟩
    have hW : IsWilliamsonSeq a b c d := ⟨ha, hb, hc, hd, hsa, hsb, hsc, hsd, hhalf⟩
    have hAs : (rowCirculant a).IsSymm := (isSymm_rowCirculant_iff_isSymmSeq a).mpr hsa
    have hBs : (rowCirculant b).IsSymm := (isSymm_rowCirculant_iff_isSymmSeq b).mpr hsb
    have hCs : (rowCirculant c).IsSymm := (isSymm_rowCirculant_iff_isSymmSeq c).mpr hsc
    have hDs : (rowCirculant d).IsSymm := (isSymm_rowCirculant_iff_isSymmSeq d).mpr hsd
    refine ⟨fun i j ↦ ha (j - i), fun i j ↦ hb (j - i), fun i j ↦ hc (j - i),
      fun i j ↦ hd (j - i), hAs, hBs, hCs, hDs,
      rowCirculant_mul_comm a b, rowCirculant_mul_comm a c, rowCirculant_mul_comm a d,
      rowCirculant_mul_comm b c, rowCirculant_mul_comm b d, rowCirculant_mul_comm c d, ?_⟩
    cases n with
    | zero =>
      exact Matrix.ext fun i ↦ Fin.elim0 i
    | succ m =>
      refine Matrix.ext fun i j ↦ ?_
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        rowCirculant_sq_apply hsa, rowCirculant_sq_apply hsb, rowCirculant_sq_apply hsc,
        rowCirculant_sq_apply hsd]
      by_cases hij : i = j
      · subst hij
        simpa using hW.sum_periodicAutocorrelation_zero
      · have hs : (i - j).val ≠ 0 := fun h0 ↦ hij (sub_eq_zero.mp (Fin.ext h0))
        simpa [hij] using hW.sum_periodicAutocorrelation_eq_zero hs
  · intro h
    rcases h with ⟨hA1, hB1, hC1, hD1, hAs, hBs, hCs, hDs, -, -, -, -, -, -, hsq⟩
    have hsa : IsSymmSeq a := (isSymm_rowCirculant_iff_isSymmSeq a).mp hAs
    have hsb : IsSymmSeq b := (isSymm_rowCirculant_iff_isSymmSeq b).mp hBs
    have hsc : IsSymmSeq c := (isSymm_rowCirculant_iff_isSymmSeq c).mp hCs
    have hsd : IsSymmSeq d := (isSymm_rowCirculant_iff_isSymmSeq d).mp hDs
    cases n with
    | zero =>
      refine ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i,
        fun i ↦ Fin.elim0 i, hsa, hsb, hsc, hsd, fun s ↦ Fin.elim0 s⟩
    | succ m =>
      refine ⟨fun i ↦ by simpa [rowCirculant_apply] using hA1 0 i,
        fun i ↦ by simpa [rowCirculant_apply] using hB1 0 i,
        fun i ↦ by simpa [rowCirculant_apply] using hC1 0 i,
        fun i ↦ by simpa [rowCirculant_apply] using hD1 0 i,
        hsa, hsb, hsc, hsd, fun s hs1 _ ↦ ?_⟩
      have hsne : s ≠ 0 := by
        rintro rfl
        simp at hs1
      have hentry := congrFun (congrFun hsq s) 0
      simpa only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        hsne, ↓reduceIte, mul_zero, rowCirculant_sq_apply hsa, rowCirculant_sq_apply hsb,
        rowCirculant_sq_apply hsc, rowCirculant_sq_apply hsd, sub_zero] using hentry

/-- Existence of a circulant Williamson matrix quadruple of order `n` is equivalent to existence of
a Williamson sequence quadruple of order `n`. -/
theorem exists_isWilliamsonCirculant_iff_exists_isWilliamsonSeq (n : ℕ) :
    (∃ A B C D : Matrix (Fin n) (Fin n) ℤ, IsWilliamsonCirculant A B C D) ↔
      ∃ a b c d : Fin n → ℤ, IsWilliamsonSeq a b c d := by
  constructor
  · rintro ⟨A, B, C, D, hQ, a, b, c, d, rfl, rfl, rfl, rfl⟩
    exact ⟨a, b, c, d, (isWilliamsonSeq_iff_isWilliamsonQuadruple_rowCirculant a b c d).mpr hQ⟩
  · rintro ⟨a, b, c, d, hW⟩
    exact ⟨rowCirculant a, rowCirculant b, rowCirculant c, rowCirculant d,
      (isWilliamsonSeq_iff_isWilliamsonQuadruple_rowCirculant a b c d).mp hW,
      a, b, c, d, rfl, rfl, rfl, rfl⟩

/-- Every Williamson sequence quadruple of order `n` yields a Hadamard matrix of order `4n` via
the Williamson block array of its row-circulant matrices. -/
theorem IsWilliamsonSeq.isHadamard_williamsonBlockMatrixFin {n : ℕ} {a b c d : Fin n → ℤ}
    (h : IsWilliamsonSeq a b c d) :
    (williamsonBlockMatrixFin (rowCirculant a) (rowCirculant b)
      (rowCirculant c) (rowCirculant d)).IsHadamard :=
  ((isWilliamsonSeq_iff_isWilliamsonQuadruple_rowCirculant a b c d).mp
    h).isHadamard_williamsonBlockMatrixFin

/-- An `8`-tuple of `±1` sequences `X : Fin 8 → Fin n → ℤ` is an `8`-Williamson sequence family
if each sequence is symmetric and the sum of their periodic autocorrelations vanishes at every
nonzero shift `s`. -/
def IsEightWilliamsonSeq {n : ℕ} (X : Fin 8 → Fin n → ℤ) : Prop :=
  (∀ j i, X j i = 1 ∨ X j i = -1) ∧
  (∀ j, IsSymmSeq (X j)) ∧
  ∀ s : Fin n, 1 ≤ s.val → ∑ j : Fin 8, periodicAutocorrelation (X j) s = 0

/-- Definitional equality unfolding `Matrix.IsEightWilliamsonSeq`. -/
theorem isEightWilliamsonSeq_def {n : ℕ} (X : Fin 8 → Fin n → ℤ) :
    IsEightWilliamsonSeq X =
      ((∀ j i, X j i = 1 ∨ X j i = -1) ∧
      (∀ j, IsSymmSeq (X j)) ∧
      ∀ s : Fin n, 1 ≤ s.val → ∑ j : Fin 8, periodicAutocorrelation (X j) s = 0) := by rfl

/-- Characterization of `Matrix.IsEightWilliamsonSeq`. -/
@[grind =]
theorem isEightWilliamsonSeq_iff {n : ℕ} (X : Fin 8 → Fin n → ℤ) :
    IsEightWilliamsonSeq X ↔
      (∀ j i, X j i = 1 ∨ X j i = -1) ∧
      (∀ j, IsSymmSeq (X j)) ∧
      ∀ s : Fin n, 1 ≤ s.val → ∑ j : Fin 8, periodicAutocorrelation (X j) s = 0 := by rfl

/-- Half-range characterization of `Matrix.IsEightWilliamsonSeq`: by evenness of `PAF`, it suffices
to check the vanishing condition on `1 ≤ s ≤ ⌊n / 2⌋`. -/
theorem isEightWilliamsonSeq_iff_half {n : ℕ} (X : Fin 8 → Fin n → ℤ) :
    IsEightWilliamsonSeq X ↔
      (∀ j i, X j i = 1 ∨ X j i = -1) ∧
      (∀ j, IsSymmSeq (X j)) ∧
      ∀ s : Fin n, 1 ≤ s.val → s.val ≤ n / 2 →
        ∑ j : Fin 8, periodicAutocorrelation (X j) s = 0 := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, fun s hs1 _ ↦ h3 s hs1⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, fun s hs1 ↦ ?_⟩
    by_cases hle : s.val ≤ n / 2
    · exact h3 s hs1 hle
    · obtain ⟨hneg1, hneg2⟩ := fin_neg_val_le_half (by omega) hle
      have hneg := h3 (-s) hneg1 hneg2
      simpa only [periodicAutocorrelation_neg] using hneg

end SequencesAndPAF

/-! ### Discrete Fourier Transform, Power Spectral Density, and Compression -/

section DFTAndPSD

/-- The discrete Fourier transform (DFT) of an integer sequence `a : Fin n → ℤ` at frequency
`s : Fin n`, using the positive-exponent convention `∑ k, a k * exp (2π i k s / n)`. -/
noncomputable def seqDFT {n : ℕ} (a : Fin n → ℤ) (s : Fin n) : ℂ :=
  match n with
  | 0 => Fin.elim0 s
  | m + 1 =>
    ZMod.dft (fun x : ZMod (m + 1) ↦ (a ((ZMod.finEquiv (m + 1)).symm x) : ℂ))
      (-(ZMod.finEquiv (m + 1) s))

/-- Pointwise evaluation formula for `Matrix.seqDFT`. -/
@[simp, grind =]
theorem seqDFT_apply {n : ℕ} (a : Fin n → ℤ) (s : Fin n) :
    seqDFT a s =
      ∑ k : Fin n,
        (a k : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * ((k.val : ℂ) * (s.val : ℂ)) / (n : ℂ)) := by
  cases n with
  | zero => exact Fin.elim0 s
  | succ m => exact PaperLib.ZMod.dft_comp_finEquiv_symm_neg (fun k ↦ (a k : ℂ)) s

/-- Definitional equality unfolding `Matrix.seqDFT`. -/
theorem seqDFT_def {n : ℕ} (a : Fin n → ℤ) :
    seqDFT a = fun s ↦
      ∑ k : Fin n,
        (a k : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * ((k.val : ℂ) * (s.val : ℂ)) / (n : ℂ)) :=
  funext fun s ↦ seqDFT_apply a s

/-- The power spectral density (PSD) of an integer sequence `a : Fin n → ℤ` at frequency
`s : Fin n`: `‖seqDFT a s‖ ^ 2`. -/
noncomputable def seqPSD {n : ℕ} (a : Fin n → ℤ) (s : Fin n) : ℝ :=
  match n with
  | 0 => Fin.elim0 s
  | m + 1 =>
    PaperLib.ZMod.psd (fun x : ZMod (m + 1) ↦ (a ((ZMod.finEquiv (m + 1)).symm x) : ℂ))
      (-(ZMod.finEquiv (m + 1) s))

/-- Pointwise evaluation formula for `Matrix.seqPSD`. -/
@[simp, grind =]
theorem seqPSD_apply {n : ℕ} (a : Fin n → ℤ) (s : Fin n) :
    seqPSD a s = ‖seqDFT a s‖ ^ 2 := by
  cases n with
  | zero => exact Fin.elim0 s
  | succ m => exact PaperLib.ZMod.psd_apply _ _

/-- Definitional equality unfolding `Matrix.seqPSD`. -/
theorem seqPSD_def {n : ℕ} (a : Fin n → ℤ) :
    seqPSD a = fun s ↦ ‖seqDFT a s‖ ^ 2 :=
  funext fun s ↦ seqPSD_apply a s

/-- Power spectral density is always nonnegative. -/
theorem seqPSD_nonneg {n : ℕ} (a : Fin n → ℤ) (s : Fin n) : 0 ≤ seqPSD a s := by
  cases n with
  | zero => exact Fin.elim0 s
  | succ m => exact PaperLib.ZMod.psd_nonneg _ _

/-- Zero-frequency evaluation of `Matrix.seqDFT`: `seqDFT a 0 = ∑ k, a k`. -/
theorem seqDFT_zero_apply {n : ℕ} [NeZero n] (a : Fin n → ℤ) :
    seqDFT a 0 = (∑ k : Fin n, a k : ℂ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  change ZMod.dft (fun x : ZMod (m + 1) ↦ (a ((ZMod.finEquiv (m + 1)).symm x) : ℂ))
    (-(ZMod.finEquiv (m + 1) 0)) = _
  rw [map_zero, neg_zero, ZMod.dft_apply_zero]
  exact Fintype.sum_equiv (ZMod.finEquiv (m + 1)).symm.toEquiv _ _ fun _ ↦ rfl

/-- Zero-frequency evaluation of `Matrix.seqPSD`: `seqPSD a 0 = (∑ k, a k) ^ 2`. -/
theorem seqPSD_zero_apply {n : ℕ} [NeZero n] (a : Fin n → ℤ) :
    seqPSD a 0 = ((∑ k : Fin n, a k : ℝ)) ^ 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  change PaperLib.ZMod.psd
    (fun x : ZMod (m + 1) ↦ ((a ((ZMod.finEquiv (m + 1)).symm x) : ℤ) : ℂ))
    (-(ZMod.finEquiv (m + 1) 0)) = _
  rw [map_zero, neg_zero, PaperLib.ZMod.psd_intCast_zero]
  congr 1
  norm_cast

private lemma star_seqDFT {n : ℕ} (a : Fin n → ℤ) (s : Fin n) :
    star (seqDFT a s) = seqDFT a (-s) := by
  cases n with
  | zero => exact Fin.elim0 s
  | succ m =>
    change star (ZMod.dft (fun x : ZMod (m + 1) ↦ (a ((ZMod.finEquiv (m + 1)).symm x) : ℂ))
        (-(ZMod.finEquiv (m + 1) s))) =
      ZMod.dft (fun x : ZMod (m + 1) ↦ (a ((ZMod.finEquiv (m + 1)).symm x) : ℂ))
        (-(ZMod.finEquiv (m + 1) (-s)))
    rw [← ZMod.dft_intCast_neg, map_neg, neg_neg]

/-- For a symmetric integer sequence `a : Fin n → ℤ`, its discrete Fourier transform is
self-conjugate at every frequency (`star (seqDFT a s) = seqDFT a s`). -/
theorem star_seqDFT_of_isSymmSeq {n : ℕ} {a : Fin n → ℤ} (ha : IsSymmSeq a) (s : Fin n) :
    star (seqDFT a s) = seqDFT a s := by
  cases n with
  | zero => exact Fin.elim0 s
  | succ m =>
    rw [star_seqDFT]
    change ZMod.dft (fun x : ZMod (m + 1) ↦ (a ((ZMod.finEquiv (m + 1)).symm x) : ℂ))
        (-(ZMod.finEquiv (m + 1) (-s))) =
      ZMod.dft (fun x : ZMod (m + 1) ↦ (a ((ZMod.finEquiv (m + 1)).symm x) : ℂ))
        (-(ZMod.finEquiv (m + 1) s))
    have hneg :
        (fun x : ZMod (m + 1) ↦ (a ((ZMod.finEquiv (m + 1)).symm (-x)) : ℂ)) =
          fun x : ZMod (m + 1) ↦ (a ((ZMod.finEquiv (m + 1)).symm x) : ℂ) := by
      ext x
      rw [map_neg, ha]
    have hd := congrFun (ZMod.dft_comp_neg
      (fun x : ZMod (m + 1) ↦ (a ((ZMod.finEquiv (m + 1)).symm x) : ℂ)))
      (-(ZMod.finEquiv (m + 1) s))
    rw [hneg] at hd
    rw [map_neg]
    exact hd.symm

/-- Evenness of power spectral density: `seqPSD a (-s) = seqPSD a s`. -/
theorem seqPSD_neg {n : ℕ} (a : Fin n → ℤ) (s : Fin n) :
    seqPSD a (-s) = seqPSD a s := by
  rw [seqPSD_apply, seqPSD_apply, ← star_seqDFT, norm_star]

/-- **Parseval's identity for `±1` sequences**: the sum of `seqPSD a s` over all frequencies
`s : Fin n` equals `n ^ 2`. -/
theorem sum_seqPSD_eq_of_pm_one {n : ℕ} {a : Fin n → ℤ}
    (ha : ∀ i, a i = 1 ∨ a i = -1) :
    ∑ s : Fin n, seqPSD a s = (n : ℝ) ^ 2 := by
  cases n with
  | zero => simp
  | succ m =>
    let g : ZMod (m + 1) → ℂ := fun x ↦ (a ((ZMod.finEquiv (m + 1)).symm x) : ℂ)
    have hsum :
        ∑ s : Fin (m + 1), seqPSD a s = ∑ y : ZMod (m + 1), PaperLib.ZMod.psd g y := by
      refine Fintype.sum_equiv ((ZMod.finEquiv (m + 1)).toEquiv.trans (Equiv.neg (ZMod (m + 1))))
        _ _ fun s ↦ rfl
    rw [hsum, PaperLib.ZMod.sum_psd]
    have hunit : ∀ x : ZMod (m + 1), ‖g x‖ ^ 2 = 1 := fun x ↦ by
      rcases ha ((ZMod.finEquiv (m + 1)).symm x) with h1 | h1 <;> simp [g, h1]
    simp_rw [hunit]
    simp [sq]

/-- **Wiener–Khinchin identity**: the power spectral density of `a` equals the discrete Fourier
transform of its periodic autocorrelation function. -/
theorem seqPSD_eq_dft_periodicAutocorrelation {n : ℕ} (a : Fin n → ℤ) (s : Fin n) :
    (seqPSD a s : ℂ) = seqDFT (periodicAutocorrelation a) s := by
  cases n with
  | zero => exact Fin.elim0 s
  | succ m =>
    change ((PaperLib.ZMod.psd
        (fun x : ZMod (m + 1) ↦ ((a ((ZMod.finEquiv (m + 1)).symm x) : ℤ) : ℂ))
        (-(ZMod.finEquiv (m + 1) s)) : ℝ) : ℂ) =
      ZMod.dft
        (fun x : ZMod (m + 1) ↦
          ((periodicAutocorrelation a ((ZMod.finEquiv (m + 1)).symm x) : ℤ) : ℂ))
        (-(ZMod.finEquiv (m + 1) s))
    rw [PaperLib.ZMod.ofReal_psd_intCast_eq_sum_paf_stdAddChar_neg, ZMod.dft_apply]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [smul_eq_mul, mul_comm (ZMod.stdAddChar _)]
    rfl

private lemma seqDFT_eq_const_iff {n : ℕ} [NeZero n] (f : Fin n → ℤ) (c : ℤ) :
    (∀ s : Fin n, seqDFT f s = (c : ℂ)) ↔
      (f 0 = c ∧ ∀ k : Fin n, k.val ≠ 0 → f k = 0) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  constructor
  · intro h
    let g : ZMod (m + 1) → ℂ := fun x ↦ (f ((ZMod.finEquiv (m + 1)).symm x) : ℂ)
    let δ : ZMod (m + 1) → ℂ := Pi.single 0 (c : ℂ)
    have hdft : ZMod.dft g = ZMod.dft δ := by
      ext y
      let s : Fin (m + 1) := (ZMod.finEquiv (m + 1)).symm (-y)
      have hsy : -(ZMod.finEquiv (m + 1) s) = y := by simp [s]
      have hs : ZMod.dft g y = seqDFT f s := by
        change ZMod.dft g y = ZMod.dft g (-(ZMod.finEquiv (m + 1) s))
        rw [hsy]
      rw [hs, h s]
      have hδ : δ = (c : ℂ) • Pi.single (0 : ZMod (m + 1)) (1 : ℂ) := by
        ext x
        by_cases hx : x = 0 <;> simp [δ, hx]
      rw [hδ, ZMod.dft.map_smul, Pi.smul_apply, smul_eq_mul, ZMod.dft_delta]
      simp
    have hfg : g = δ := ZMod.dft.injective hdft
    constructor
    · have h0 := congrFun hfg 0
      simpa [g, δ] using h0
    · intro k hk
      have hne : ZMod.finEquiv (m + 1) k ≠ 0 := fun h0 ↦
        hk (congrArg Fin.val ((RingEquiv.map_eq_zero_iff (ZMod.finEquiv (m + 1))).mp h0))
      have hk' := congrFun hfg (ZMod.finEquiv (m + 1) k)
      rw [show g (ZMod.finEquiv (m + 1) k) = (f k : ℂ) by simp [g]] at hk'
      simpa only [δ, Pi.single_eq_of_ne hne, Int.cast_eq_zero] using hk'
  · rintro ⟨h0, hne⟩ s
    rw [seqDFT_apply, Finset.sum_eq_single (0 : Fin (m + 1))]
    · simp [h0]
    · intro k _ hk
      have hkval : k.val ≠ 0 := fun hv ↦ hk (Fin.ext hv)
      simp [hne k hkval]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem

/-- **PSD characterization of Williamson sequences** (full-range form): under `±1` entries and
sequence symmetry, `(a, b, c, d)` is a Williamson sequence quadruple if and only if
`PSD_a(s) + PSD_b(s) + PSD_c(s) + PSD_d(s) = 4n` for every frequency `s : Fin n`. -/
theorem isWilliamsonSeq_iff_forall_sum_seqPSD_eq {n : ℕ} {a b c d : Fin n → ℤ}
    (ha : ∀ i, a i = 1 ∨ a i = -1) (hb : ∀ i, b i = 1 ∨ b i = -1)
    (hc : ∀ i, c i = 1 ∨ c i = -1) (hd : ∀ i, d i = 1 ∨ d i = -1)
    (hsa : IsSymmSeq a) (hsb : IsSymmSeq b) (hsc : IsSymmSeq c) (hsd : IsSymmSeq d) :
    IsWilliamsonSeq a b c d ↔
      ∀ s : Fin n, seqPSD a s + seqPSD b s + seqPSD c s + seqPSD d s = 4 * (n : ℝ) := by
  cases n with
  | zero =>
    constructor
    · intro _ s; exact Fin.elim0 s
    · intro _
      exact ⟨ha, hb, hc, hd, hsa, hsb, hsc, hsd, fun s ↦ Fin.elim0 s⟩
  | succ m =>
    let f : Fin (m + 1) → ℤ := fun s ↦
      periodicAutocorrelation a s + periodicAutocorrelation b s +
        periodicAutocorrelation c s + periodicAutocorrelation d s
    have hdft_f : ∀ s : Fin (m + 1),
        seqDFT f s = ((seqPSD a s + seqPSD b s + seqPSD c s + seqPSD d s : ℝ) : ℂ) := by
      intro s
      simp only [Complex.ofReal_add, seqPSD_eq_dft_periodicAutocorrelation, seqDFT_apply, f,
        Int.cast_add, add_mul, Finset.sum_add_distrib]
    have hconst := seqDFT_eq_const_iff f (4 * ((m + 1 : ℕ) : ℤ))
    constructor
    · intro hW s
      have hf0 : f 0 = 4 * ((m + 1 : ℕ) : ℤ) := hW.sum_periodicAutocorrelation_zero
      have hfne : ∀ k : Fin (m + 1), k.val ≠ 0 → f k = 0 :=
        fun k hk ↦ hW.sum_periodicAutocorrelation_eq_zero hk
      have hds := hconst.mpr ⟨hf0, hfne⟩ s
      rw [hdft_f s] at hds
      exact_mod_cast hds
    · intro hpsd
      have hds : ∀ s : Fin (m + 1), seqDFT f s = ((4 * ((m + 1 : ℕ) : ℤ) : ℤ) : ℂ) := by
        intro s
        rw [hdft_f s, hpsd s]
        push_cast
        rfl
      have hne := (hconst.mp hds).2
      refine ⟨ha, hb, hc, hd, hsa, hsb, hsc, hsd, fun s hs1 _ ↦ hne s (by omega)⟩

/-- **PSD characterization of Williamson sequences** (half-range form): under `±1` entries and
sequence symmetry, `(a, b, c, d)` is a Williamson sequence quadruple if and only if
`PSD_a(s) + PSD_b(s) + PSD_c(s) + PSD_d(s) = 4n` for all `0 ≤ s ≤ ⌊n / 2⌋`. -/
theorem isWilliamsonSeq_iff_sum_seqPSD_eq {n : ℕ} {a b c d : Fin n → ℤ}
    (ha : ∀ i, a i = 1 ∨ a i = -1) (hb : ∀ i, b i = 1 ∨ b i = -1)
    (hc : ∀ i, c i = 1 ∨ c i = -1) (hd : ∀ i, d i = 1 ∨ d i = -1)
    (hsa : IsSymmSeq a) (hsb : IsSymmSeq b) (hsc : IsSymmSeq c) (hsd : IsSymmSeq d) :
    IsWilliamsonSeq a b c d ↔
      ∀ s : Fin n, s.val ≤ n / 2 →
        seqPSD a s + seqPSD b s + seqPSD c s + seqPSD d s = 4 * (n : ℝ) := by
  rw [isWilliamsonSeq_iff_forall_sum_seqPSD_eq ha hb hc hd hsa hsb hsc hsd]
  constructor
  · intro h s _; exact h s
  · intro h s
    by_cases hle : s.val ≤ n / 2
    · exact h s hle
    · have hs0 : s.val ≠ 0 := fun h0 ↦ hle (by omega)
      obtain ⟨_, hneg2⟩ := fin_neg_val_le_half hs0 hle
      have hneg := h (-s) hneg2
      rwa [seqPSD_neg, seqPSD_neg, seqPSD_neg, seqPSD_neg] at hneg

/-- Single-sequence PSD filtering criterion: if `seqPSD a s > 4n` for some frequency `s`, then `a`
cannot be part of any Williamson sequence quadruple `(a, b, c, d)`. -/
theorem not_isWilliamsonSeq_of_seqPSD_gt {n : ℕ} {a b c d : Fin n → ℤ} {s : Fin n}
    (hgt : 4 * (n : ℝ) < seqPSD a s) : ¬ IsWilliamsonSeq a b c d := by
  intro hW
  rcases hW with ⟨ha, hb, hc, hd, hsa, hsb, hsc, hsd, hhalf⟩
  have hsum := (isWilliamsonSeq_iff_forall_sum_seqPSD_eq ha hb hc hd hsa hsb hsc hsd).mp
    ⟨ha, hb, hc, hd, hsa, hsb, hsc, hsd, hhalf⟩ s
  linarith [seqPSD_nonneg b s, seqPSD_nonneg c s, seqPSD_nonneg d s]

/-- Two-sequence PSD filtering criterion: if `seqPSD a s + seqPSD b s > 4n` for some frequency `s`,
then `(a, b)` cannot extend to any Williamson sequence quadruple `(a, b, c, d)`. -/
theorem not_isWilliamsonSeq_of_seqPSD_add_gt {n : ℕ} {a b c d : Fin n → ℤ} {s : Fin n}
    (hgt : 4 * (n : ℝ) < seqPSD a s + seqPSD b s) : ¬ IsWilliamsonSeq a b c d := by
  intro hW
  rcases hW with ⟨ha, hb, hc, hd, hsa, hsb, hsc, hsd, hhalf⟩
  have hsum := (isWilliamsonSeq_iff_forall_sum_seqPSD_eq ha hb hc hd hsa hsb hsc hsd).mp
    ⟨ha, hb, hc, hd, hsa, hsb, hsc, hsd, hhalf⟩ s
  linarith [seqPSD_nonneg c s, seqPSD_nonneg d s]

/-- Three-sequence PSD filtering criterion: if `seqPSD a s + seqPSD b s + seqPSD c s > 4n` for
some frequency `s`, then `(a, b, c)` cannot extend to any Williamson sequence quadruple. -/
theorem not_isWilliamsonSeq_of_seqPSD_add_add_gt {n : ℕ} {a b c d : Fin n → ℤ} {s : Fin n}
    (hgt : 4 * (n : ℝ) < seqPSD a s + seqPSD b s + seqPSD c s) : ¬ IsWilliamsonSeq a b c d := by
  intro hW
  rcases hW with ⟨ha, hb, hc, hd, hsa, hsb, hsc, hsd, hhalf⟩
  have hsum := (isWilliamsonSeq_iff_forall_sum_seqPSD_eq ha hb hc hd hsa hsb hsc hsd).mp
    ⟨ha, hb, hc, hd, hsa, hsb, hsc, hsd, hhalf⟩ s
  linarith [seqPSD_nonneg d s]

end DFTAndPSD

/-! ### Sequence Compression, Compression Theorem, and Rowsum Identity -/

section Compression

/-- Index bound `j + t * d < d * m` for `j : Fin d` and `t : Fin m`. -/
lemma compressIndex_lt {d m : ℕ} (j : Fin d) (t : Fin m) :
    j.val + t.val * d < d * m := by
  have h1 : (t.val + 1) * d ≤ m * d := Nat.mul_le_mul_right d t.isLt
  have h2 : j.val < d := j.isLt
  rw [Nat.mul_comm d m]
  linarith

/-- The `m`-fold compression of a sequence `a : Fin (d * m) → ℤ` to length `d`:
`seqCompress a j = ∑ t : Fin m, a (j + t * d)`. -/
def seqCompress {d m : ℕ} (a : Fin (d * m) → ℤ) (j : Fin d) : ℤ :=
  ∑ t : Fin m, a ⟨j.val + t.val * d, compressIndex_lt j t⟩

/-- Definitional equality unfolding `Matrix.seqCompress`. -/
theorem seqCompress_def {d m : ℕ} (a : Fin (d * m) → ℤ) :
    seqCompress a = fun j ↦ ∑ t : Fin m, a ⟨j.val + t.val * d, compressIndex_lt j t⟩ := by rfl

/-- Pointwise evaluation formula for `Matrix.seqCompress`. -/
@[simp, grind =]
theorem seqCompress_apply {d m : ℕ} (a : Fin (d * m) → ℤ) (j : Fin d) :
    seqCompress a j = ∑ t : Fin m, a ⟨j.val + t.val * d, compressIndex_lt j t⟩ := by rfl

/-- Compressing to length `1` sums all entries of the sequence. -/
theorem seqCompress_one_left {m : ℕ} (a : Fin (1 * m) → ℤ) (j : Fin 1) :
    seqCompress a j = ∑ k : Fin (1 * m), a k := by
  rw [seqCompress_apply]
  refine Fintype.sum_equiv (finCongr (one_mul m).symm) _ _ fun t ↦ ?_
  congr 1
  apply Fin.ext
  simp

/-- Compression preserves sequence symmetry: if `a : Fin (d * m) → ℤ` is symmetric, then
`seqCompress a : Fin d → ℤ` is symmetric. -/
theorem IsSymmSeq.seqCompress {d m : ℕ} {a : Fin (d * m) → ℤ} (ha : IsSymmSeq a) :
    IsSymmSeq (Matrix.seqCompress a) := by
  intro j
  by_cases hm : m = 0
  · subst hm
    simp [seqCompress_apply]
  · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
    by_cases hj0 : j.val = 0
    · have hnegj : -j = j := by
        apply Fin.ext
        rw [Fin.val_neg', hj0, Nat.sub_zero, Nat.mod_self]
      rw [hnegj]
    · rw [seqCompress_apply, seqCompress_apply]
      have hnegj_val : (-j).val = d - j.val := by
        rw [Fin.val_neg']
        exact Nat.mod_eq_of_lt (by omega)
      let rev : Fin m ≃ Fin m :=
        { toFun := fun t ↦ ⟨m - 1 - t.val, by omega⟩
          invFun := fun t ↦ ⟨m - 1 - t.val, by omega⟩
          left_inv := fun t ↦ by apply Fin.ext; dsimp only; omega
          right_inv := fun t ↦ by apply Fin.ext; dsimp only; omega }
      refine Fintype.sum_equiv rev _ _ fun t ↦ ?_
      have hidx :
          (⟨(-j).val + t.val * d, compressIndex_lt (-j) t⟩ : Fin (d * m)) =
            -(⟨j.val + (rev t).val * d, compressIndex_lt j (rev t)⟩ : Fin (d * m)) := by
        apply Fin.ext
        change (-j).val + t.val * d =
          (-(⟨j.val + (rev t).val * d, compressIndex_lt j (rev t)⟩ : Fin (d * m))).val
        rw [hnegj_val, Fin.val_neg']
        have hpos : 0 < j.val + (m - 1 - t.val) * d := by omega
        have hlt_dm : j.val + (m - 1 - t.val) * d < d * m := compressIndex_lt j (rev t)
        change d - j.val + t.val * d = (d * m - (j.val + (m - 1 - t.val) * d)) % (d * m)
        rw [Nat.mod_eq_of_lt (by omega)]
        have hmul : (m - 1 - t.val) * d + t.val * d + d = d * m := by
          calc (m - 1 - t.val) * d + t.val * d + d
              = ((m - 1 - t.val) + t.val + 1) * d := by ring
            _ = m * d := by congr 1; omega
            _ = d * m := Nat.mul_comm m d
        omega
      rw [hidx, ha]

private def compressFinEquiv (d m : ℕ) : Fin d × Fin m ≃ Fin (d * m) where
  toFun p := ⟨p.1.val + p.2.val * d, compressIndex_lt p.1 p.2⟩
  invFun k :=
    have hd : 0 < d :=
      Nat.pos_of_ne_zero fun h0 ↦ by
        have hlt : k.val < d * m := k.isLt
        simp [h0] at hlt
    (⟨k.val % d, Nat.mod_lt _ hd⟩,
      ⟨k.val / d, (Nat.div_lt_iff_lt_mul hd).mpr (Nat.mul_comm d m ▸ k.isLt)⟩)
  left_inv p := by
    rcases p with ⟨j, t⟩
    have hd : 0 < d := Nat.zero_lt_of_lt j.isLt
    apply Prod.ext <;> apply Fin.ext <;> dsimp only
    · rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.isLt]
    · rw [Nat.add_mul_div_right _ _ hd, Nat.div_eq_of_lt j.isLt, zero_add]
  right_inv k := by
    apply Fin.ext
    dsimp only
    rw [mul_comm (k.val / d) d, Nat.mod_add_div]

/-- Frequency-scaling bound `s * m < d * m` for `s : Fin d` and `0 < m`. -/
lemma mul_compress_freq_lt {d m : ℕ} (s : Fin d) (hm : 0 < m) : s.val * m < d * m :=
  Nat.mul_lt_mul_of_pos_right s.isLt hm

/-- Frequency-decimation identity for `Matrix.seqDFT`: the DFT of `seqCompress a` at frequency
`s : Fin d` equals the DFT of `a` at frequency `s * m : Fin (d * m)`. -/
theorem seqDFT_seqCompress {d m : ℕ} (a : Fin (d * m) → ℤ) (s : Fin d)
    (hm : 0 < m) :
    seqDFT (seqCompress a) s = seqDFT a ⟨s.val * m, mul_compress_freq_lt s hm⟩ := by
  have hd : 0 < d := Nat.zero_lt_of_lt s.isLt
  have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd)
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
  rw [seqDFT_apply, seqDFT_apply, ← Equiv.sum_comp (compressFinEquiv d m), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [seqCompress_apply, Int.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  dsimp only [compressFinEquiv, Equiv.coe_fn_mk]
  congr 1
  have hexp :
      2 * Real.pi * Complex.I * (((j.val + t.val * d : ℕ) : ℂ) * ((s.val * m : ℕ) : ℂ)) /
          ((d * m : ℕ) : ℂ) =
        2 * Real.pi * Complex.I * ((j.val : ℂ) * (s.val : ℂ)) / (d : ℂ) +
          ((t.val * s.val : ℕ) : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    field_simp
  rw [hexp, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]

/-- PSD decimation identity for `Matrix.seqCompress`: the PSD of `seqCompress a` at frequency
`s : Fin d` equals the PSD of `a` at frequency `s * m : Fin (d * m)`. -/
theorem seqPSD_seqCompress {d m : ℕ} (a : Fin (d * m) → ℤ) (s : Fin d)
    (hm : 0 < m) :
    seqPSD (seqCompress a) s = seqPSD a ⟨s.val * m, mul_compress_freq_lt s hm⟩ := by
  rw [seqPSD_apply, seqPSD_apply, seqDFT_seqCompress a s hm]

/-- **Williamson compression theorem** (PSD form): compressing a Williamson sequence quadruple of
length `d * m` to length `d` preserves the constant PSD sum `4 * d * m`. -/
theorem IsWilliamsonSeq.sum_seqPSD_seqCompress {d m : ℕ} {a b c d' : Fin (d * m) → ℤ}
    (h : IsWilliamsonSeq a b c d') (s : Fin d) :
    seqPSD (seqCompress a) s + seqPSD (seqCompress b) s +
      seqPSD (seqCompress c) s + seqPSD (seqCompress d') s = 4 * ((d * m : ℕ) : ℝ) := by
  by_cases hm : m = 0
  · subst hm
    simp [seqPSD_apply, seqDFT_apply, seqCompress_apply]
  · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
    rcases h with ⟨ha, hb, hc, hd, hsa, hsb, hsc, hsd, hhalf⟩
    have hW : IsWilliamsonSeq a b c d' := ⟨ha, hb, hc, hd, hsa, hsb, hsc, hsd, hhalf⟩
    rw [seqPSD_seqCompress a s hm_pos, seqPSD_seqCompress b s hm_pos,
      seqPSD_seqCompress c s hm_pos, seqPSD_seqCompress d' s hm_pos]
    exact (isWilliamsonSeq_iff_forall_sum_seqPSD_eq ha hb hc hd hsa hsb hsc hsd).mp hW _

/-- **Williamson compression theorem** (PAF form): the periodic autocorrelations of the `m`-fold
compressions of a Williamson sequence quadruple of length `d * m` sum to `4 * d * m` at shift `0`
and to `0` at every nonzero shift `s : Fin d`. -/
theorem IsWilliamsonSeq.sum_periodicAutocorrelation_seqCompress {d m : ℕ}
    {a b c d' : Fin (d * m) → ℤ} (h : IsWilliamsonSeq a b c d') (s : Fin d) :
    periodicAutocorrelation (seqCompress a) s + periodicAutocorrelation (seqCompress b) s +
      periodicAutocorrelation (seqCompress c) s + periodicAutocorrelation (seqCompress d') s =
      if s.val = 0 then 4 * ((d * m : ℕ) : ℤ) else 0 := by
  have : NeZero d := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt s.isLt)⟩
  let f : Fin d → ℤ := fun k ↦
    periodicAutocorrelation (seqCompress a) k + periodicAutocorrelation (seqCompress b) k +
      periodicAutocorrelation (seqCompress c) k + periodicAutocorrelation (seqCompress d') k
  have hdft : ∀ t : Fin d, seqDFT f t = ((4 * ((d * m : ℕ) : ℤ) : ℤ) : ℂ) := by
    intro t
    have hsum :
        seqDFT f t =
          ((seqPSD (seqCompress a) t + seqPSD (seqCompress b) t +
            seqPSD (seqCompress c) t + seqPSD (seqCompress d') t : ℝ) : ℂ) := by
      simp only [Complex.ofReal_add, seqPSD_eq_dft_periodicAutocorrelation, seqDFT_apply, f,
        Int.cast_add, add_mul, Finset.sum_add_distrib]
    rw [hsum, h.sum_seqPSD_seqCompress t]
    push_cast
    rfl
  obtain ⟨h0, hne⟩ := (seqDFT_eq_const_iff f (4 * ((d * m : ℕ) : ℤ))).mp hdft
  split_ifs with hs
  · have hs0 : s = 0 := Fin.ext hs
    rw [hs0]
    exact h0
  · exact hne s hs

/-- The row sum (sum of all entries) of an integer sequence `a : Fin n → ℤ`. -/
def seqRowSum {n : ℕ} (a : Fin n → ℤ) : ℤ :=
  ∑ k : Fin n, a k

/-- Definitional equality unfolding `Matrix.seqRowSum`. -/
theorem seqRowSum_def {n : ℕ} (a : Fin n → ℤ) :
    seqRowSum a = ∑ k : Fin n, a k := by rfl

/-- Evaluation formula for `Matrix.seqRowSum`. -/
@[simp, grind =]
theorem seqRowSum_apply {n : ℕ} (a : Fin n → ℤ) :
    seqRowSum a = ∑ k : Fin n, a k := by rfl

/-- **Williamson rowsum four-squares identity**: for any Williamson sequence quadruple of length
`n`, the squares of the four row sums add up to `4 * n`. -/
theorem IsWilliamsonSeq.rowsum_sq_add {n : ℕ} {a b c d : Fin n → ℤ}
    (h : IsWilliamsonSeq a b c d) :
    seqRowSum a ^ 2 + seqRowSum b ^ 2 + seqRowSum c ^ 2 + seqRowSum d ^ 2 = 4 * (n : ℤ) := by
  cases n with
  | zero =>
    simp [seqRowSum_apply]
  | succ m =>
    rcases h with ⟨ha, hb, hc, hd, hsa, hsb, hsc, hsd, hhalf⟩
    have hW : IsWilliamsonSeq a b c d := ⟨ha, hb, hc, hd, hsa, hsb, hsc, hsd, hhalf⟩
    have hpsd :=
      (isWilliamsonSeq_iff_forall_sum_seqPSD_eq ha hb hc hd hsa hsb hsc hsd).mp hW 0
    rw [seqPSD_zero_apply, seqPSD_zero_apply, seqPSD_zero_apply, seqPSD_zero_apply] at hpsd
    have hreal :
        (((seqRowSum a ^ 2 + seqRowSum b ^ 2 + seqRowSum c ^ 2 + seqRowSum d ^ 2 : ℤ) : ℝ)) =
          ((4 * ((m + 1 : ℕ) : ℤ) : ℤ) : ℝ) := by
      simpa [seqRowSum_apply] using hpsd
    exact_mod_cast hreal

end Compression

/-! ### Even Williamson Conjecture and Concrete Witnesses -/

section ConjectureAndWitnesses

/-- **Even Williamson Conjecture** (Bright, Kotsireas, and Ganesh, *J. Symbolic Comput.* 100
(2020), 187–209; cf. Turyn (1972) and Đoković (1993)): for every positive even integer `n`, there
exists a Williamson sequence quadruple `(a, b, c, d)` of order `n`. -/
def EvenWilliamsonConjecture : Prop :=
  ∀ n : ℕ, Even n → 0 < n → ∃ a b c d : Fin n → ℤ, IsWilliamsonSeq a b c d

/-- Definitional equality unfolding `Matrix.EvenWilliamsonConjecture`. -/
theorem evenWilliamsonConjecture_def :
    EvenWilliamsonConjecture =
      ∀ n : ℕ, Even n → 0 < n → ∃ a b c d : Fin n → ℤ, IsWilliamsonSeq a b c d := by rfl

/-- Characterization of `Matrix.EvenWilliamsonConjecture`. -/
@[grind =]
theorem evenWilliamsonConjecture_iff :
    EvenWilliamsonConjecture ↔
      ∀ n : ℕ, Even n → 0 < n → ∃ a b c d : Fin n → ℤ, IsWilliamsonSeq a b c d := by rfl

/-- The Even Williamson Conjecture holds if and only if circulant Williamson quadruples exist for
all positive even orders `n`. -/
theorem evenWilliamsonConjecture_iff_exists_isWilliamsonCirculant :
    EvenWilliamsonConjecture ↔
      ∀ n : ℕ, Even n → 0 < n →
        ∃ A B C D : Matrix (Fin n) (Fin n) ℤ, IsWilliamsonCirculant A B C D := by
  simp only [EvenWilliamsonConjecture, exists_isWilliamsonCirculant_iff_exists_isWilliamsonSeq]

/-- Conditional consequence of `Matrix.EvenWilliamsonConjecture`: for every positive integer `k`,
there exists an integer Hadamard matrix of order `8 * k`. -/
theorem exists_isHadamard_eight_mul_of_evenWilliamsonConjecture
    (hconj : EvenWilliamsonConjecture) {k : ℕ} (hk : 0 < k) :
    ∃ H : Matrix (Fin (8 * k)) (Fin (8 * k)) ℤ, H.IsHadamard := by
  obtain ⟨a, b, c, d, hW⟩ := hconj (2 * k) (even_two_mul k) (by omega)
  have hH := hW.isHadamard_williamsonBlockMatrixFin
  have hmul : 4 * (2 * k) = 8 * k := by ring
  exact ⟨reindex (finCongr hmul) (finCongr hmul)
      (williamsonBlockMatrixFin (rowCirculant a) (rowCirculant b)
        (rowCirculant c) (rowCirculant d)),
    hH.reindex (finCongr hmul) (finCongr hmul)⟩

/-- Positive order-`2` Williamson sequence witness: `[1, -1], [1, -1], [1, 1], [1, 1]`. -/
private theorem isWilliamsonSeq_orderTwo_witness :
    IsWilliamsonSeq
      (![1, -1] : Fin 2 → ℤ)
      (![1, -1] : Fin 2 → ℤ)
      (![1, 1] : Fin 2 → ℤ)
      (![1, 1] : Fin 2 → ℤ) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> decide
  · intro s hs1 hs2
    fin_cases s
    · simp at hs1
    · simp only [periodicAutocorrelation_apply]
      decide

/-- Positive order-`3` Williamson sequence witness:
`[1, 1, 1], [1, -1, -1], [1, -1, -1], [1, -1, -1]`. -/
private theorem isWilliamsonSeq_orderThree_witness :
    IsWilliamsonSeq
      (![1, 1, 1] : Fin 3 → ℤ)
      (![1, -1, -1] : Fin 3 → ℤ)
      (![1, -1, -1] : Fin 3 → ℤ)
      (![1, -1, -1] : Fin 3 → ℤ) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> decide
  · intro s hs1 hs2
    fin_cases s
    · simp at hs1
    · simp only [periodicAutocorrelation_apply]
      decide
    · simp at hs2

/-- Negative order-`2` witness: four all-ones sequences fail to form a Williamson sequence
quadruple (their shift-`1` periodic autocorrelations sum to `8 ≠ 0`). -/
theorem not_isWilliamsonSeq_const_one_orderTwo :
    ¬ IsWilliamsonSeq
      (fun _ : Fin 2 ↦ (1 : ℤ))
      (fun _ : Fin 2 ↦ (1 : ℤ))
      (fun _ : Fin 2 ↦ (1 : ℤ))
      (fun _ : Fin 2 ↦ (1 : ℤ)) := by
  intro hW
  have h1 := hW.2.2.2.2.2.2.2.2 1 (by decide) (by decide)
  norm_num [periodicAutocorrelation_apply, Fin.sum_univ_two] at h1

end ConjectureAndWitnesses

end Matrix
