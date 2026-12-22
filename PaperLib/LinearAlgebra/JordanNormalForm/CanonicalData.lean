/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.LinearAlgebra.JordanNormalForm.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Rank

import PaperLib.LinearAlgebra.JordanNormalForm.Decomposition
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.LinearAlgebra.Eigenspace.Matrix
import TauCeti.LinearAlgebra.End.JordanChain.Partition
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Conjugation
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Canonical Jordan Normal Form Data and Shifted-Power Rank Classification

This module builds canonical Jordan form data (`Matrix.JordanForm`) and matrix-level similarity
classification on top of `PaperLib.LinearAlgebra.JordanNormalForm.{Basic,Decomposition}`:

1. **Upper-block matrix calculus (`Matrix.upperJordanBlock`)**: `μ • 1 + N_k` bridge,
   low-dimensional (`1 × 1`, `2 × 2`, `3 × 3`) evaluations, trace, characteristic polynomial,
   shifted-power invertibility off the eigenvalue, and exact shifted-power rank formulas
   `((J_k(μ) - ν • 1) ^ d).rank` derived from `Matrix.finrank_ker_upperJordanBlock_sub_pow`.
2. **Canonical Jordan normal form data (`Matrix.JordanForm`)**: pairwise distinct eigenvalue tuples,
   positive antitone block-size profiles summing to `n`, lexicographic flattened index equivalence
   `JordanForm.idxEquiv : J.BlockIdx ≃ Fin n`, block-indexed and `Fin n`-indexed Jordan matrices
   `JordanForm.toBlockMatrix` and `JordanForm.toMatrix`, eigenvalue replacement
   `JordanForm.replaceEigenval`, closed formulas for `trace`, `det`, `charpoly`, and
   `((J.toMatrix - ν • 1) ^ d).rank`, and concrete benchmarks (`JordanForm.singleBlock`,
   `JordanForm.scalarTwo`).
3. **Existence, uniqueness, and rank similarity criterion**: bridge
   `isSimilar_iff_exists_units_conj` between `Matrix.IsSimilar` and `GL` conjugation, reduction of
   every matrix with split characteristic polynomial (and every matrix over `[IsAlgClosed K]`) to
   `J.toMatrix`, uniqueness up to eigenvalue permutation (`exists_conj_toMatrix_iff`), and the rank
   similarity criterion `exists_units_conj_eq_iff_rank_sub_smul_pow_eq{_of_splits}`.

## Main declarations

* `Matrix.upperJordanBlock_eq_smul_one_add`, `Matrix.upperJordanBlock_zero_left`,
  `Matrix.upperJordanBlock_one_apply`, `Matrix.upperJordanBlock_two_apply`,
  `Matrix.upperJordanBlock_three_apply`, `Matrix.trace_upperJordanBlock`,
  `Matrix.charpoly_upperJordanBlock`,
  `Matrix.rank_superdiagonalShift_pow`, `Matrix.rank_pow_superdiagonalShift`,
  `Matrix.isUnit_upperJordanBlock_sub_smul_of_ne`, `Matrix.rank_upperJordanBlock_sub_smul_pow`.
* `Matrix.JordanForm`, `Matrix.JordanForm.BlockIdx`, `Matrix.JordanForm.BlockPair`,
  `Matrix.JordanForm.pairEquiv`, `Matrix.JordanForm.idxEquiv`, `Matrix.JordanForm.replaceEigenval`,
  `Matrix.JordanForm.toBlockMatrix`, `Matrix.JordanForm.toMatrix`,
  `Matrix.JordanForm.isUpperTriangular_toMatrix`, `Matrix.JordanForm.trace_toMatrix`,
  `Matrix.JordanForm.det_toMatrix`, `Matrix.JordanForm.charpoly_toMatrix`,
  `Matrix.JordanForm.splits_charpoly_toMatrix`, `Matrix.JordanForm.rank_toMatrix_sub_smul_pow`,
  `Matrix.JordanForm.singleBlock`, `Matrix.JordanForm.scalarTwo`.
* `Matrix.isSimilar_iff_exists_units_conj`, `Matrix.conj_sub_smul_pow`,
  `Matrix.rank_conj_sub_smul_pow`, `Matrix.exists_units_conj_jordanForm_of_splits`,
  `Matrix.exists_units_conj_jordanForm`, `Matrix.exists_conj_toMatrix_iff`,
  `Matrix.exists_units_conj_eq_iff_rank_sub_smul_pow_eq_of_splits`,
  `Matrix.exists_units_conj_eq_iff_rank_sub_smul_pow_eq`.

## References

* Andrii Dmytryshyn, *Versal deformations: A tool of linear algebra*, arXiv:2312.14910 (2023)
  (source licensed under CC BY 4.0).
-/

public section

open Finset Polynomial
open scoped DirectSum Matrix

namespace Matrix

/-! ### 1. Upper-Block Matrix Calculus and Shifted-Power Ranks -/

section JordanBlockSemiring

variable {R : Type*} [Semiring R]

/-- Over any semiring, `Matrix.upperJordanBlock k μ` equals `μ • 1 + TauCeti.superdiagonalShift k`.
-/
theorem upperJordanBlock_eq_smul_one_add (k : ℕ) (μ : R) :
    upperJordanBlock k μ = μ • 1 + TauCeti.superdiagonalShift k := by
  ext i j
  rw [upperJordanBlock_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
    TauCeti.superdiagonalShift_apply, smul_eq_mul]
  by_cases hij : i = j <;> [subst hij; skip] <;> simp [*]

/-- The `0 × 0` upper Jordan block equals `0`. -/
theorem upperJordanBlock_zero_left (μ : R) : upperJordanBlock 0 μ = 0 := Subsingleton.elim _ _

/-- Every entry of the `1 × 1` Jordan block `J_1(μ)` equals `μ`. -/
theorem upperJordanBlock_one_apply (μ : R) (i j : Fin 1) :
    upperJordanBlock 1 μ i j = μ := by
  rw [Subsingleton.elim i j]; simp

/-- Entrywise evaluation of the `2 × 2` Jordan block `J_2(μ)`. -/
theorem upperJordanBlock_two_apply (μ : R) (i j : Fin 2) :
    upperJordanBlock 2 μ i j =
      match i, j with | 0, 0 => μ | 0, 1 => 1 | 1, 0 => 0 | 1, 1 => μ := by
  fin_cases i <;> fin_cases j <;> simp

/-- Entrywise evaluation of the `3 × 3` Jordan block `J_3(μ)`. -/
theorem upperJordanBlock_three_apply (μ : R) (i j : Fin 3) :
    upperJordanBlock 3 μ i j = match i, j with
      | 0, 0 => μ | 0, 1 => 1 | 1, 1 => μ | 1, 2 => 1 | 2, 2 => μ | _, _ => 0 := by
  fin_cases i <;> fin_cases j <;> simp

/-- The trace of `J_k(μ)` is `k • μ`. -/
@[simp]
theorem trace_upperJordanBlock (k : ℕ) (μ : R) : (upperJordanBlock k μ).trace = k • μ := by
  simp [Matrix.trace]

end JordanBlockSemiring

section JordanBlockRing

variable {R : Type*} [Ring R]

/-- Subtracting `ν • 1` from `J_k(μ)` shifts the diagonal to `μ - ν`. -/
theorem upperJordanBlock_sub_smul (k : ℕ) (μ ν : R) :
    upperJordanBlock k μ - ν • 1 = (μ - ν) • 1 + TauCeti.superdiagonalShift k := by
  rw [upperJordanBlock_eq_smul_one_add, sub_smul]; abel

/-- Subtracting `μ • 1` from `J_k(μ)` leaves `TauCeti.superdiagonalShift k`. -/
@[simp]
theorem upperJordanBlock_sub_smul_self (k : ℕ) (μ : R) :
    upperJordanBlock k μ - μ • 1 = TauCeti.superdiagonalShift k := by
  rw [upperJordanBlock_eq_smul_one_add]; exact add_sub_cancel_left _ _

end JordanBlockRing

section JordanBlockCommRing

variable {R : Type*} [CommRing R]

/-- The characteristic polynomial of `J_k(μ)` over a commutative ring is `(X - C μ) ^ k`. -/
@[simp]
theorem charpoly_upperJordanBlock' (k : ℕ) (μ : R) :
    (upperJordanBlock k μ).charpoly = (X - C μ) ^ k := by
  rw [charpoly_of_isUpperTriangular _ (upperJordanBlock_isUpperTriangular k μ)]; simp

end JordanBlockCommRing

section JordanBlockField

variable {K : Type*} [Field K]

/-- Over a field `K`, the `d`-th power of the `k × k` superdiagonal shift matrix has rank
`k - min k d`. -/
theorem rank_superdiagonalShift_pow (k d : ℕ) :
    ((TauCeti.superdiagonalShift k : Matrix (Fin k) (Fin k) K) ^ d).rank = k - min k d := by
  classical
  let N : Matrix (Fin k) (Fin k) K := (TauCeti.superdiagonalShift k) ^ d
  have hker := finrank_ker_upperJordanBlock_sub_pow (K := K) k 0 0 d
  rw [upperJordanBlock_sub_algebraMap, ite_eq_left_iff.mpr fun h ↦ absurd rfl h] at hker
  have hrr := N.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_fin_fun, Matrix.finrank_range_mulVecLin] at hrr
  dsimp only [N] at hrr
  rw [hker] at hrr
  omega

/-- Over a field `K`, the `d`-th power of the `k × k` superdiagonal shift matrix has rank
`k - d`. -/
@[simp]
theorem rank_pow_superdiagonalShift (k d : ℕ) :
    ((TauCeti.superdiagonalShift k : Matrix (Fin k) (Fin k) K) ^ d).rank = k - d := by
  rw [rank_superdiagonalShift_pow]; omega

/-- Over a field `K`, `J_k(μ) - ν • 1` is invertible whenever `ν ≠ μ`. -/
theorem isUnit_upperJordanBlock_sub_smul_of_ne {μ ν : K} (h : ν ≠ μ) (k : ℕ) :
    IsUnit (upperJordanBlock k μ - ν • (1 : Matrix (Fin k) (Fin k) K)) := by
  rw [← Algebra.algebraMap_eq_smul_one]
  exact isUnit_upperJordanBlock_sub_of_ne k h.symm

/-- At `ν = μ`, `(J_k(μ) - μ • 1) ^ d` has rank `k - d`. -/
theorem rank_upperJordanBlock_sub_smul_self_pow (k d : ℕ) (μ : K) :
    ((upperJordanBlock k μ - μ • (1 : Matrix (Fin k) (Fin k) K)) ^ d).rank = k - d := by
  rw [upperJordanBlock_sub_smul_self, rank_pow_superdiagonalShift]

/-- For `ν ≠ μ`, `(J_k(μ) - ν • 1) ^ d` is invertible and hence has full rank `k`. -/
theorem rank_upperJordanBlock_sub_smul_pow_of_ne {μ ν : K} (h : ν ≠ μ) (k d : ℕ) :
    ((upperJordanBlock k μ - ν • (1 : Matrix (Fin k) (Fin k) K)) ^ d).rank = k := by
  have hu := (isUnit_upperJordanBlock_sub_smul_of_ne h k).pow d
  simpa using (rank_eq_card_iff_mulVec_injective _).mpr (mulVec_injective_iff_isUnit.mpr hu)

/-- Exact rank of `(J_k(μ) - ν • 1) ^ d` over a field: `k - d` when `ν = μ` and `k` when
`ν ≠ μ`. -/
theorem rank_upperJordanBlock_sub_smul_pow [DecidableEq K] (k d : ℕ) (μ ν : K) :
    ((upperJordanBlock k μ - ν • (1 : Matrix (Fin k) (Fin k) K)) ^ d).rank =
      if ν = μ then k - d else k := by
  split_ifs with h
  · subst h; exact rank_upperJordanBlock_sub_smul_self_pow k d ν
  · exact rank_upperJordanBlock_sub_smul_pow_of_ne h k d

end JordanBlockField

/-! ### 2. Canonical Jordan Normal Form Data and Matrix Realizations -/

/-- Canonical Jordan normal form data of size `n` over `K`, consisting of `r` pairwise distinct
eigenvalues `eigenval i`, each equipped with `numBlocks i > 0` Jordan blocks whose positive sizes
`blockSize i j` are ordered non-increasingly (`Antitone`) and sum to `n`. -/
structure JordanForm (K : Type*) (n : ℕ) where
  /-- Number of distinct eigenvalues. -/
  r : ℕ
  /-- Distinct eigenvalues of the Jordan form. -/
  eigenval : Fin r → K
  /-- Pairwise distinctness of `eigenval`. -/
  injective_eigenval : Function.Injective eigenval
  /-- Number of Jordan blocks attached to each eigenvalue. -/
  numBlocks : Fin r → ℕ
  /-- Every eigenvalue in the list has at least one Jordan block. -/
  numBlocks_pos : ∀ i, 0 < numBlocks i
  /-- Block sizes attached to each eigenvalue. -/
  blockSize : (i : Fin r) → Fin (numBlocks i) → ℕ
  /-- Every Jordan block has positive size. -/
  blockSize_pos : ∀ i j, 0 < blockSize i j
  /-- Block sizes within each eigenvalue are ordered non-increasingly (`Antitone`). -/
  antitone_blockSize : ∀ i, Antitone (blockSize i)
  /-- All Jordan block sizes sum to `n`. -/
  sum_blockSize : (∑ i : Fin r, ∑ j : Fin (numBlocks i), blockSize i j) = n

namespace JordanForm

section Indexing

variable {K : Type*} {n : ℕ}

/-- Flattened 3-level index type `(i, j, a)` for the rows and columns of `J : JordanForm K n`. -/
abbrev BlockIdx (J : JordanForm K n) : Type :=
  Σ i : Fin J.r, Σ j : Fin (J.numBlocks i), Fin (J.blockSize i j)

/-- 2-level index type `(i, j)` of Jordan blocks of `J : JordanForm K n`. -/
abbrev BlockPair (J : JordanForm K n) : Type := Σ i : Fin J.r, Fin (J.numBlocks i)

/-- Associativity bijection between `J.BlockIdx` and `Σ b : J.BlockPair, Fin (J.blockSize b.1 b.2)`.
-/
def pairEquiv (J : JordanForm K n) :
    J.BlockIdx ≃ Σ b : J.BlockPair, Fin (J.blockSize b.1 b.2) :=
  (Equiv.sigmaAssoc fun i j ↦ Fin (J.blockSize i j)).symm

@[simp, grind =]
theorem pairEquiv_apply (J : JordanForm K n) (i : Fin J.r) (j : Fin (J.numBlocks i))
    (a : Fin (J.blockSize i j)) : J.pairEquiv ⟨i, j, a⟩ = ⟨⟨i, j⟩, a⟩ := by rfl

@[simp, grind =]
theorem pairEquiv_symm_apply (J : JordanForm K n) (b : J.BlockPair)
    (a : Fin (J.blockSize b.1 b.2)) : J.pairEquiv.symm ⟨b, a⟩ = ⟨b.1, b.2, a⟩ := by rfl

/-- Canonical lexicographic-order-preserving bijection `J.BlockIdx ≃ Fin n`. -/
def idxEquiv (J : JordanForm K n) : J.BlockIdx ≃ Fin n :=
  ((Equiv.sigmaCongrRight fun _ ↦ finSigmaFinEquiv).trans finSigmaFinEquiv).trans
    (finCongr J.sum_blockSize)

/-- Definitional expansion of `JordanForm.idxEquiv`. -/
theorem idxEquiv_def (J : JordanForm K n) :
    J.idxEquiv = ((Equiv.sigmaCongrRight fun _ ↦ finSigmaFinEquiv).trans finSigmaFinEquiv).trans
      (finCongr J.sum_blockSize) := by rfl

/-- Within any fixed Jordan block `(i, j)`, `a ↦ J.idxEquiv ⟨i, j, a⟩` is strictly monotone. -/
theorem strictMono_idxEquiv_block (J : JordanForm K n) (i : Fin J.r) (j : Fin (J.numBlocks i)) :
    StrictMono (fun a : Fin (J.blockSize i j) ↦ J.idxEquiv ⟨i, j, a⟩) := fun a₁ a₂ ha ↦ by
  simp only [idxEquiv_def, Equiv.trans_apply, Equiv.sigmaCongrRight_apply, Fin.lt_def,
    finCongr_apply, Fin.val_cast, finSigmaFinEquiv_apply]
  have hlt : (a₁ : ℕ) < (a₂ : ℕ) := ha; omega

/-- Replace the eigenvalue tuple of `J : JordanForm K n` with a new injective tuple `μ`. -/
@[expose]
def replaceEigenval {L : Type*} (J : JordanForm K n) (μ : Fin J.r → L)
    (hμ : Function.Injective μ) : JordanForm L n where
  r := J.r
  eigenval := μ
  injective_eigenval := hμ
  numBlocks := J.numBlocks
  numBlocks_pos := J.numBlocks_pos
  blockSize := J.blockSize
  blockSize_pos := J.blockSize_pos
  antitone_blockSize := J.antitone_blockSize
  sum_blockSize := J.sum_blockSize

@[simp] theorem replaceEigenval_r {L : Type*} (J : JordanForm K n) (μ : Fin J.r → L)
    (hμ : Function.Injective μ) : (J.replaceEigenval μ hμ).r = J.r := rfl

@[simp] theorem replaceEigenval_eigenval {L : Type*} (J : JordanForm K n) (μ : Fin J.r → L)
    (hμ : Function.Injective μ) (i : Fin J.r) : (J.replaceEigenval μ hμ).eigenval i = μ i := rfl

@[simp] theorem replaceEigenval_numBlocks {L : Type*} (J : JordanForm K n) (μ : Fin J.r → L)
    (hμ : Function.Injective μ) (i : Fin J.r) :
    (J.replaceEigenval μ hμ).numBlocks i = J.numBlocks i := rfl

@[simp] theorem replaceEigenval_blockSize {L : Type*} (J : JordanForm K n) (μ : Fin J.r → L)
    (hμ : Function.Injective μ) (i : Fin J.r) (j : Fin (J.numBlocks i)) :
    (J.replaceEigenval μ hμ).blockSize i j = J.blockSize i j := rfl

/-- Block sizes agree across equal eigenvalue and block-number coordinates. -/
theorem blockSize_eq_of_fst_snd_eq (J : JordanForm K n) {p q : J.BlockIdx}
    (h : p.1 = q.1 ∧ (p.2.1 : ℕ) = (q.2.1 : ℕ)) :
    J.blockSize q.1 q.2.1 = J.blockSize p.1 p.2.1 := by
  rcases p with ⟨i₁, j₁, a₁⟩; rcases q with ⟨i₂, j₂, a₂⟩
  dsimp only at h ⊢; obtain ⟨rfl, h₂⟩ := h; congr 1; exact Fin.ext h₂.symm

end Indexing

section Semiring

variable {K : Type*} {n : ℕ} [Semiring K]

/-- The block-indexed Jordan matrix on `J.BlockIdx`, equal to `upperJordanBlock` on each diagonal
block `(i, j)` and `0` off-block. -/
def toBlockMatrix (J : JordanForm K n) : Matrix J.BlockIdx J.BlockIdx K :=
  of fun p q ↦ if h : p.1 = q.1 ∧ (p.2.1 : ℕ) = (q.2.1 : ℕ) then
    upperJordanBlock (J.blockSize p.1 p.2.1) (J.eigenval p.1) p.2.2
      (Fin.cast (blockSize_eq_of_fst_snd_eq J h) q.2.2) else 0

/-- Definitional expansion of `JordanForm.toBlockMatrix`. -/
theorem toBlockMatrix_def (J : JordanForm K n) :
    J.toBlockMatrix = of fun p q ↦ if h : p.1 = q.1 ∧ (p.2.1 : ℕ) = (q.2.1 : ℕ) then
      upperJordanBlock (J.blockSize p.1 p.2.1) (J.eigenval p.1) p.2.2
        (Fin.cast (blockSize_eq_of_fst_snd_eq J h) q.2.2) else 0 := by rfl

@[simp, grind =]
theorem toBlockMatrix_apply_same (J : JordanForm K n) (i : Fin J.r) (j : Fin (J.numBlocks i))
    (a b : Fin (J.blockSize i j)) : J.toBlockMatrix ⟨i, j, a⟩ ⟨i, j, b⟩ =
      upperJordanBlock (J.blockSize i j) (J.eigenval i) a b := by simp [toBlockMatrix_def]

/-- Off-block entries of `J.toBlockMatrix` vanish. -/
theorem toBlockMatrix_apply_of_ne (J : JordanForm K n) {p q : J.BlockIdx}
    (h : ¬ (p.1 = q.1 ∧ (p.2.1 : ℕ) = (q.2.1 : ℕ))) : J.toBlockMatrix p q = 0 := by
  simp [toBlockMatrix_def, h]

/-- `J.toBlockMatrix` is obtained by reindexing `Matrix.blockDiagonal'` along `J.pairEquiv`. -/
theorem toBlockMatrix_eq_submatrix_blockDiagonal' (J : JordanForm K n) :
    J.toBlockMatrix = (blockDiagonal' fun b : J.BlockPair ↦
      upperJordanBlock (J.blockSize b.1 b.2) (J.eigenval b.1)).submatrix
        J.pairEquiv J.pairEquiv := by
  ext ⟨i₁, j₁, a₁⟩ ⟨i₂, j₂, a₂⟩
  by_cases h : i₁ = i₂ ∧ (j₁ : ℕ) = (j₂ : ℕ)
  · obtain ⟨rfl, hj⟩ := h; obtain rfl : j₁ = j₂ := Fin.ext hj; simp
  · rw [toBlockMatrix_apply_of_ne J h, submatrix_apply, pairEquiv_apply, pairEquiv_apply,
      blockDiagonal'_apply_ne]
    rintro ⟨⟩; exact h ⟨rfl, rfl⟩

/-- Contiguous block-diagonal `n × n` Jordan canonical matrix on `Fin n`. -/
def toMatrix (J : JordanForm K n) : Matrix (Fin n) (Fin n) K :=
  J.toBlockMatrix.submatrix J.idxEquiv.symm J.idxEquiv.symm

/-- Definitional expansion of `JordanForm.toMatrix`. -/
theorem toMatrix_def (J : JordanForm K n) :
    J.toMatrix = J.toBlockMatrix.submatrix J.idxEquiv.symm J.idxEquiv.symm := by rfl

@[simp, grind =]
theorem toMatrix_idxEquiv_apply (J : JordanForm K n) (p q : J.BlockIdx) :
    J.toMatrix (J.idxEquiv p) (J.idxEquiv q) = J.toBlockMatrix p q := by simp [toMatrix_def]

/-- `J.toMatrix` is upper triangular (`BlockTriangular id`). -/
theorem isUpperTriangular_toMatrix (J : JordanForm K n) : J.toMatrix.IsUpperTriangular := by
  intro x y hyx
  obtain ⟨⟨i₁, j₁, a₁⟩, rfl⟩ := J.idxEquiv.surjective x
  obtain ⟨⟨i₂, j₂, a₂⟩, rfl⟩ := J.idxEquiv.surjective y
  rw [toMatrix_idxEquiv_apply]
  by_cases h : i₁ = i₂ ∧ (j₁ : ℕ) = (j₂ : ℕ)
  · obtain ⟨rfl, hj⟩ := h; obtain rfl : j₁ = j₂ := Fin.ext hj
    rw [toBlockMatrix_apply_same]
    refine upperJordanBlock_isUpperTriangular _ _ (by
      by_contra! hle; rcases hle.eq_or_lt with rfl | hlt
      · exact lt_irrefl _ hyx
      · exact lt_asymm hyx (J.strictMono_idxEquiv_block i₁ j₁ hlt))
  · exact J.toBlockMatrix_apply_of_ne h

/-- Diagonal entries of `J.toMatrix` along Jordan block `(i, j)` equal `J.eigenval i`. -/
theorem toMatrix_idxEquiv_diag (J : JordanForm K n) (i : Fin J.r) (j : Fin (J.numBlocks i))
    (a : Fin (J.blockSize i j)) :
    J.toMatrix (J.idxEquiv ⟨i, j, a⟩) (J.idxEquiv ⟨i, j, a⟩) = J.eigenval i := by simp

/-- The trace of `J.toMatrix` is `∑ i, ∑ j, J.blockSize i j • J.eigenval i`. -/
@[simp] theorem trace_toMatrix (J : JordanForm K n) :
    J.toMatrix.trace =
      ∑ i : Fin J.r, ∑ j : Fin (J.numBlocks i), J.blockSize i j • J.eigenval i := by
  simp only [Matrix.trace, diag_apply, ← J.idxEquiv.sum_comp (fun x ↦ J.toMatrix x x)]
  simp [Fintype.sum_sigma]

end Semiring

section CommRing

variable {K : Type*} {n : ℕ} [CommRing K]

/-- The determinant of `J.toMatrix` is `∏ i, ∏ j, J.eigenval i ^ J.blockSize i j`. -/
@[simp] theorem det_toMatrix (J : JordanForm K n) :
    J.toMatrix.det = ∏ i : Fin J.r, ∏ j : Fin (J.numBlocks i), J.eigenval i ^ J.blockSize i j := by
  rw [det_of_isUpperTriangular J.isUpperTriangular_toMatrix,
    ← J.idxEquiv.prod_comp (fun x ↦ J.toMatrix x x)]
  simp [Fintype.prod_sigma]

/-- The characteristic polynomial of `J.toMatrix` is
`∏ i, ∏ j, (X - C (J.eigenval i)) ^ J.blockSize i j`. -/
@[simp] theorem charpoly_toMatrix (J : JordanForm K n) :
    J.toMatrix.charpoly =
      ∏ i : Fin J.r, ∏ j : Fin (J.numBlocks i), (X - C (J.eigenval i)) ^ J.blockSize i j := by
  rw [charpoly_of_isUpperTriangular _ J.isUpperTriangular_toMatrix,
    ← J.idxEquiv.prod_comp (fun x ↦ X - C (J.toMatrix x x))]
  simp [Fintype.prod_sigma]

/-- The characteristic polynomial of `J.toMatrix` splits into linear factors. -/
theorem splits_charpoly_toMatrix (J : JordanForm K n) : J.toMatrix.charpoly.Splits := by
  rw [charpoly_toMatrix]
  exact Splits.prod fun i _ ↦ Splits.prod fun _ _ ↦ (Splits.X_sub_C (J.eigenval i)).pow _

end CommRing

section Field

variable {K : Type*} {n : ℕ} [Field K]

private lemma rank_blockDiagonal'_fin {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    (M : ∀ b : ι, Matrix (Fin (m b)) (Fin (m b)) K) :
    (blockDiagonal' M).rank = ∑ b : ι, (M b).rank := by
  let e : ((Σ b : ι, Fin (m b)) → K) ≃ₗ[K] (∀ b : ι, Fin (m b) → K) :=
    LinearEquiv.piCurry K (fun _ _ ↦ K)
  let φ : (∀ b : ι, Fin (m b) → K) →ₗ[K] (∀ b : ι, Fin (m b) → K) :=
    LinearMap.pi fun b ↦ (M b).mulVecLin ∘ₗ LinearMap.proj b
  have hcomp : e.toLinearMap ∘ₗ (blockDiagonal' M).mulVecLin = φ ∘ₗ e.toLinearMap := by
    refine LinearMap.ext fun x ↦ funext fun b' ↦ funext fun a' ↦ ?_
    change (blockDiagonal' M *ᵥ x) ⟨b', a'⟩ = (M b' *ᵥ fun c ↦ x ⟨b', c⟩) a'
    simp only [mulVec, dotProduct, Fintype.sum_sigma]
    rw [Finset.sum_eq_single b']
    · simp
    · exact fun b _ hb ↦ Finset.sum_eq_zero fun _ _ ↦ by
        rw [blockDiagonal'_apply_ne _ _ _ hb.symm, zero_mul]
    · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ b'))
  have hrange : LinearMap.range (e.toLinearMap ∘ₗ (blockDiagonal' M).mulVecLin) =
      Submodule.pi Set.univ fun b ↦ LinearMap.range (M b).mulVecLin := by
    rw [hcomp, LinearMap.range_comp_of_range_eq_top _ e.range]
    ext y; simp only [LinearMap.mem_range, Submodule.mem_pi, Set.mem_univ, forall_true_left, φ]
    exact ⟨fun ⟨x, hx⟩ b ↦ ⟨x b, congrFun hx b⟩,
      fun h ↦ by choose x hx using h; exact ⟨x, funext hx⟩⟩
  let epi : (Submodule.pi Set.univ fun b ↦ LinearMap.range (M b).mulVecLin) ≃ₗ[K]
      ∀ b : ι, LinearMap.range (M b).mulVecLin :=
    { toFun y b := ⟨y.val b, y.property b trivial⟩, invFun z :=
        ⟨fun b ↦ (z b).val, fun b _ ↦ (z b).property⟩,
      left_inv _ := rfl, right_inv _ := rfl, map_add' _ _ := rfl, map_smul' _ _ := rfl }
  rw [← Matrix.finrank_range_mulVecLin, ← e.finrank_map_eq, ← LinearMap.range_comp, hrange,
    epi.finrank_eq, Module.finrank_pi_fintype]
  simp_rw [Matrix.finrank_range_mulVecLin]

/-- Exact rank of `(J.toMatrix - ν • 1) ^ d` over a field. -/
@[simp]
theorem rank_toMatrix_sub_smul_pow [DecidableEq K] (J : JordanForm K n) (ν : K) (d : ℕ) :
    ((J.toMatrix - ν • (1 : Matrix (Fin n) (Fin n) K)) ^ d).rank =
      ∑ i : Fin J.r, ∑ j : Fin (J.numBlocks i),
        if ν = J.eigenval i then J.blockSize i j - d else J.blockSize i j := by
  classical
  let τ : Fin n ≃ Σ b : J.BlockPair, Fin (J.blockSize b.1 b.2) := J.idxEquiv.symm.trans J.pairEquiv
  let φ := reindexAlgEquiv K K τ.symm
  have hJ : J.toMatrix = φ (blockDiagonal' fun b : J.BlockPair ↦
      upperJordanBlock (J.blockSize b.1 b.2) (J.eigenval b.1)) := by
    rw [toMatrix_def, toBlockMatrix_eq_submatrix_blockDiagonal', submatrix_submatrix]; rfl
  have hblk : (blockDiagonal' (fun b : J.BlockPair ↦
        upperJordanBlock (J.blockSize b.1 b.2) (J.eigenval b.1)) - ν • 1) ^ d =
      blockDiagonal' fun b : J.BlockPair ↦
        (upperJordanBlock (J.blockSize b.1 b.2) (J.eigenval b.1) - ν • 1) ^ d := by
    rw [← blockDiagonal'_one, ← blockDiagonal'_smul, ← blockDiagonal'_sub, ← blockDiagonal'_pow]
    rfl
  have hpow : (J.toMatrix - ν • (1 : Matrix (Fin n) (Fin n) K)) ^ d =
      reindex τ.symm τ.symm (blockDiagonal' fun b : J.BlockPair ↦
        (upperJordanBlock (J.blockSize b.1 b.2) (J.eigenval b.1) - ν • 1) ^ d) := by
    rw [hJ, ← map_one φ, ← map_smul φ, ← map_sub φ, ← map_pow φ, hblk]; rfl
  rw [hpow, rank_reindex, rank_blockDiagonal'_fin, Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    rank_upperJordanBlock_sub_smul_pow (J.blockSize i j) d (J.eigenval i) ν

/-- At an eigenvalue `J.eigenval i`, `n - ((J.toMatrix - J.eigenval i • 1) ^ d).rank` equals
`∑ j, min d (J.blockSize i j)`. -/
theorem sub_rank_toMatrix_sub_smul_pow_eigenval (J : JordanForm K n) (i : Fin J.r) (d : ℕ) :
    n - ((J.toMatrix - J.eigenval i • (1 : Matrix (Fin n) (Fin n) K)) ^ d).rank =
      ∑ j : Fin (J.numBlocks i), min d (J.blockSize i j) := by
  classical
  rw [J.rank_toMatrix_sub_smul_pow]
  have hsum := J.sum_blockSize
  have hsplit : (∑ i' : Fin J.r, ∑ j : Fin (J.numBlocks i'),
        if J.eigenval i = J.eigenval i' then J.blockSize i' j - d else J.blockSize i' j) +
      ∑ j : Fin (J.numBlocks i), min d (J.blockSize i j) =
      ∑ i' : Fin J.r, ∑ j : Fin (J.numBlocks i'), J.blockSize i' j := by
    have hite : ∑ j : Fin (J.numBlocks i), min d (J.blockSize i j) =
        ∑ i' : Fin J.r, ∑ j : Fin (J.numBlocks i'),
          if i = i' then min d (J.blockSize i' j) else 0 := by simp [Finset.sum_ite_eq]
    rw [hite, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i' _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hii : i = i'
    · subst hii; simp only [↓reduceIte]; omega
    · simp [hii, J.injective_eigenval.ne hii]
  omega

/-- Away from the eigenvalues of `J`, `(J.toMatrix - ν • 1) ^ d` has full rank `n`. -/
theorem rank_toMatrix_sub_smul_pow_of_notMem_range (J : JordanForm K n) {ν : K}
    (hν : ν ∉ Set.range J.eigenval) (d : ℕ) :
    ((J.toMatrix - ν • (1 : Matrix (Fin n) (Fin n) K)) ^ d).rank = n := by
  classical
  rw [J.rank_toMatrix_sub_smul_pow]
  have h : ∑ i : Fin J.r, ∑ j : Fin (J.numBlocks i),
      (if ν = J.eigenval i then J.blockSize i j - d else J.blockSize i j) =
      ∑ i : Fin J.r, ∑ j : Fin (J.numBlocks i), J.blockSize i j :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      simp [show ν ≠ J.eigenval i from fun heq ↦ hν ⟨i, heq.symm⟩]
  rw [h, J.sum_blockSize]

/-- A scalar `μ : K` belongs to `Set.range J.eigenval` iff `(J.toMatrix - μ • 1) ^ 1` has rank
strictly less than `n`. -/
theorem mem_range_eigenval_iff_rank_lt (J : JordanForm K n) (μ : K) :
    μ ∈ Set.range J.eigenval ↔
      ((J.toMatrix - μ • (1 : Matrix (Fin n) (Fin n) K)) ^ 1).rank < n := by
  constructor
  · rintro ⟨i, rfl⟩
    have hsub := J.sub_rank_toMatrix_sub_smul_pow_eigenval i 1
    have hmin : ∑ j : Fin (J.numBlocks i), min 1 (J.blockSize i j) = J.numBlocks i := by
      simp [fun j ↦ show min 1 (J.blockSize i j) = 1 by have := J.blockSize_pos i j; omega]
    have hpos := J.numBlocks_pos i
    have hle : ((J.toMatrix - J.eigenval i • (1 : Matrix (Fin n) (Fin n) K)) ^ 1).rank ≤ n := by
      have hw := rank_le_card_width
        ((J.toMatrix - J.eigenval i • (1 : Matrix (Fin n) (Fin n) K)) ^ 1)
      rwa [Fintype.card_fin] at hw
    omega
  · intro hlt; by_contra hnot
    rw [J.rank_toMatrix_sub_smul_pow_of_notMem_range hnot 1] at hlt
    exact lt_irrefl n hlt

end Field

section Benchmarks

/-- Single-block `JordanForm` of positive size `k + 1` and eigenvalue `μ`. -/
@[expose]
def singleBlock {K : Type*} (k : ℕ) (μ : K) : JordanForm K (k + 1) where
  r := 1
  eigenval := fun _ ↦ μ
  injective_eigenval := Function.injective_of_subsingleton _
  numBlocks := fun _ ↦ 1
  numBlocks_pos := fun _ ↦ Nat.zero_lt_one
  blockSize := fun _ _ ↦ k + 1
  blockSize_pos := fun _ _ ↦ Nat.succ_pos k
  antitone_blockSize := fun _ _ _ _ ↦ le_rfl
  sum_blockSize := by simp

theorem singleBlock_r {K : Type*} (k : ℕ) (μ : K) : (singleBlock k μ).r = 1 := rfl

theorem singleBlock_numBlocks {K : Type*} (k : ℕ) (μ : K) (i : Fin (singleBlock k μ).r) :
    (singleBlock k μ).numBlocks i = 1 := rfl

@[simp]
theorem toMatrix_singleBlock {K : Type*} [Semiring K] (k : ℕ) (μ : K) :
    (singleBlock k μ).toMatrix = upperJordanBlock (k + 1) μ := by
  ext x y
  obtain ⟨⟨i, j, a⟩, rfl⟩ := (singleBlock k μ).idxEquiv.surjective x
  obtain ⟨⟨i', j', b⟩, rfl⟩ := (singleBlock k μ).idxEquiv.surjective y
  obtain rfl : i = i' := Fin.ext (by
    have := i.isLt; have := i'.isLt; dsimp [singleBlock] at *; omega)
  obtain rfl : j = j' := Fin.ext (by
    have := j.isLt; have := j'.isLt; dsimp [singleBlock] at *; omega)
  have hval (c : Fin (k + 1)) :
      ((singleBlock k μ).idxEquiv ⟨i, j, c⟩ : Fin (k + 1)) = c := by
    apply Fin.ext
    have hi0 : (i : ℕ) = 0 := by have := i.isLt; dsimp [singleBlock] at this; omega
    have hj0 : (j : ℕ) = 0 := by have := j.isLt; dsimp [singleBlock] at this; omega
    simp [idxEquiv_def, finSigmaFinEquiv_apply, hi0, hj0]
  rw [toMatrix_idxEquiv_apply, toBlockMatrix_apply_same, hval a, hval b]; rfl

/-- Scalar `2 × 2` `JordanForm` `J_1(μ) ⊕ J_1(μ)`. -/
@[expose]
def scalarTwo {K : Type*} (μ : K) : JordanForm K 2 where
  r := 1
  eigenval := fun _ ↦ μ
  injective_eigenval := Function.injective_of_subsingleton _
  numBlocks := fun _ ↦ 2
  numBlocks_pos := fun _ ↦ by decide
  blockSize := fun _ _ ↦ 1
  blockSize_pos := fun _ _ ↦ Nat.zero_lt_one
  antitone_blockSize := fun _ _ _ _ ↦ le_rfl
  sum_blockSize := by simp

theorem scalarTwo_r {K : Type*} (μ : K) : (scalarTwo μ).r = 1 := rfl

theorem scalarTwo_numBlocks {K : Type*} (μ : K) (i : Fin (scalarTwo μ).r) :
    (scalarTwo μ).numBlocks i = 2 := rfl

@[simp]
theorem toMatrix_scalarTwo_zero {K : Type*} [Semiring K] :
    (scalarTwo (0 : K)).toMatrix = 0 := by
  ext x y
  obtain ⟨⟨i, j, a⟩, rfl⟩ := (scalarTwo (0 : K)).idxEquiv.surjective x
  obtain ⟨⟨i', j', b⟩, rfl⟩ := (scalarTwo (0 : K)).idxEquiv.surjective y
  obtain rfl : i = i' := Fin.ext (by
    have := i.isLt; have := i'.isLt; dsimp [scalarTwo] at *; omega)
  by_cases hj : (j : ℕ) = (j' : ℕ)
  · obtain rfl : j = j' := Fin.ext hj
    rw [toMatrix_idxEquiv_apply, toBlockMatrix_apply_same, Matrix.zero_apply]
    exact upperJordanBlock_one_apply (0 : K) a b
  · rw [toMatrix_idxEquiv_apply,
      (scalarTwo (0 : K)).toBlockMatrix_apply_of_ne (fun h ↦ hj h.2), Matrix.zero_apply]

end Benchmarks

end JordanForm

/-! ### 3. Existence, Uniqueness, and Shifted-Power Rank Classification -/

section SimilarityBridge

/-- `Matrix.IsSimilar A B` is equivalent to `GL ι R` conjugation
`(S⁻¹ : GL ι R) * A * (S : Matrix ι ι R) = B`. -/
theorem isSimilar_iff_exists_units_conj {ι R : Type*} [Fintype ι] [DecidableEq ι] [Semiring R]
    (A B : Matrix ι ι R) :
    IsSimilar A B ↔
      ∃ S : GL ι R, (S⁻¹ : GL ι R) * A * (S : Matrix ι ι R) = B := by
  refine ⟨fun ⟨P, hP⟩ ↦ ⟨P⁻¹, by simpa using hP⟩, fun ⟨S, hS⟩ ↦ ⟨S⁻¹, by simpa using hS⟩⟩

end SimilarityBridge

section CommRingInvariance

variable {K : Type*} [CommRing K] {n : ℕ}

/-- Conjugation by `S ∈ GL (Fin n) K` commutes with shifting by `μ • 1` and taking powers. -/
theorem conj_sub_smul_pow (S : GL (Fin n) K) (A : Matrix (Fin n) (Fin n) K) (μ : K) (d : ℕ) :
    ((S⁻¹ : GL (Fin n) K) * A * (S : Matrix (Fin n) (Fin n) K) - μ • 1) ^ d =
      (S⁻¹ : GL (Fin n) K) * ((A - μ • 1) ^ d) * (S : Matrix (Fin n) (Fin n) K) := by
  have h1 : (S⁻¹ : GL (Fin n) K) * A * (S : Matrix (Fin n) (Fin n) K) - μ • 1 =
      (S⁻¹ : GL (Fin n) K) * (A - μ • 1) * (S : Matrix (Fin n) (Fin n) K) := by
    simp [mul_sub, sub_mul, Matrix.mul_assoc]
  rw [h1]
  induction d with
  | zero => simp
  | succ d ih => rw [pow_succ, ih, pow_succ]; simp [Matrix.mul_assoc]

/-- Similarity conjugation preserves the rank of every shifted power `(A - μ • 1) ^ d`. -/
theorem rank_conj_sub_smul_pow (S : GL (Fin n) K) (A : Matrix (Fin n) (Fin n) K) (μ : K)
    (d : ℕ) :
    (((S⁻¹ : GL (Fin n) K) * A * (S : Matrix (Fin n) (Fin n) K) - μ • 1) ^ d).rank =
      ((A - μ • 1) ^ d).rank := by
  rw [conj_sub_smul_pow]
  simpa only [ConjAct.units_smul_def, ConjAct.ofConjAct_toConjAct, inv_inv] using
    rank_conjAct_smul (ConjAct.toConjAct (S⁻¹ : GL (Fin n) K)) ((A - μ • 1) ^ d)

end CommRingInvariance

section FieldJCF

variable {K : Type*} [Field K] {n : ℕ}

private lemma exists_units_conj_of_linearEquiv_conj {A B : Matrix (Fin n) (Fin n) K}
    (e : (Fin n → K) ≃ₗ[K] (Fin n → K)) (he : e.conj A.toLin' = B.toLin') :
    ∃ S : GL (Fin n) K, (S⁻¹ : GL (Fin n) K) * A * (S : Matrix (Fin n) (Fin n) K) = B := by
  obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp
    (mem_orbit_conjAct_iff_exists_linearEquiv_conj.mpr ⟨e, he⟩)
  exact ⟨(ConjAct.ofConjAct g)⁻¹, by simpa [ConjAct.units_smul_def] using hg⟩

private lemma exists_units_conj_of_toMatrix_eq {A B : Matrix (Fin n) (Fin n) K}
    (b : Module.Basis (Fin n) K (Fin n → K)) (hb : LinearMap.toMatrix b b A.toLin' = B) :
    ∃ S : GL (Fin n) K, (S⁻¹ : GL (Fin n) K) * A * (S : Matrix (Fin n) (Fin n) K) = B := by
  refine exists_units_conj_of_linearEquiv_conj b.equivFun (LinearMap.ext fun v ↦ ?_)
  obtain ⟨x, rfl⟩ := b.equivFun.surjective v
  rw [LinearEquiv.conj_apply_apply, b.equivFun.symm_apply_apply]
  have hcoord : LinearMap.toMatrix b b A.toLin' *ᵥ b.equivFun x = b.equivFun (A.toLin' x) := by
    simpa using LinearMap.toMatrix_mulVec_repr b b A.toLin' x
  rw [hb] at hcoord; exact hcoord.symm

private lemma exists_primary_decomposition_of_splits (A : Matrix (Fin n) (Fin n) K)
    (hA : A.charpoly.Splits) :
    ∃ (r : ℕ) (eigenval : Fin r → K) (_ : Function.Injective eigenval),
      let W : Fin r → Submodule K (Fin n → K) :=
        fun i ↦ Module.End.maxGenEigenspace A.toLin' (eigenval i)
      (∀ i, 0 < Module.finrank K (W i)) ∧ (∑ i, Module.finrank K (W i) = n) ∧
        ∀ [DecidableEq (Fin r)], DirectSum.IsInternal W := by
  classical
  let S_eig : Finset K := A.charpoly.roots.toFinset
  let r : ℕ := Fintype.card S_eig
  let eS : Fin r ≃ S_eig := (Fintype.equivFin S_eig).symm
  let eigenval : Fin r → K := fun i ↦ (eS i).val
  have hinj : Function.Injective eigenval := Subtype.val_injective.comp eS.injective
  let W : Fin r → Submodule K (Fin n → K) :=
    fun i ↦ Module.End.maxGenEigenspace A.toLin' (eigenval i)
  have hW_dim (i : Fin r) : Module.finrank K (W i) = A.charpoly.rootMultiplicity (eigenval i) := by
    rw [LinearMap.finrank_maxGenEigenspace_eq, A.toLin'_apply', A.charpoly_mulVecLin]
  have hW_pos (i : Fin r) : 0 < Module.finrank K (W i) := by
    rw [hW_dim]
    exact (rootMultiplicity_pos A.charpoly_monic.ne_zero).mpr
      ((mem_roots A.charpoly_monic.ne_zero).mp (Multiset.mem_toFinset.mp (eS i).property))
  have hW_sum : ∑ i : Fin r, Module.finrank K (W i) = n := by
    calc ∑ i : Fin r, Module.finrank K (W i)
        = ∑ x : S_eig, A.charpoly.rootMultiplicity x.val := by
          rw [← eS.sum_comp]; exact Finset.sum_congr rfl fun i _ ↦ hW_dim i
      _ = ∑ μ ∈ S_eig, A.charpoly.roots.count μ := by
          rw [S_eig.sum_coe_sort (fun μ ↦ A.charpoly.rootMultiplicity μ)]
          exact Finset.sum_congr rfl fun μ _ ↦ (count_roots A.charpoly).symm
      _ = n := by
          rw [Multiset.toFinset_sum_count_eq, ← hA.natDegree_eq_card_roots,
            A.charpoly_natDegree_eq_dim, Fintype.card_fin]
  refine ⟨r, eigenval, hinj, hW_pos, hW_sum, fun {_} ↦ ?_⟩
  have hco_inj : Function.Injective (DirectSum.coeLinearMap W) :=
    ((Module.End.independent_maxGenEigenspace A.toLin').comp hinj).dfinsupp_lsum_injective
  let eFun := DirectSum.linearEquivFunOnFintype K (Fin r) (fun i ↦ W i)
  let ψ := (DirectSum.coeLinearMap W).comp eFun.symm.toLinearMap
  have hψ_inj : Function.Injective ψ := hco_inj.comp eFun.symm.injective
  have hrr := ψ.finrank_range_add_finrank_ker
  rw [LinearMap.ker_eq_bot.mpr hψ_inj, finrank_bot, add_zero, Module.finrank_pi_fintype,
    hW_sum] at hrr
  have hsurj_ψ : Function.Surjective ψ := LinearMap.range_eq_top.mp
    (Submodule.eq_top_of_finrank_eq (hrr.trans (Module.finrank_fin_fun K).symm))
  exact ⟨hco_inj, fun v ↦ let ⟨u, hu⟩ := hsurj_ψ v; ⟨eFun.symm u, hu⟩⟩

private lemma exists_upperJordanBasis_maxGenEigenspace (f : Module.End K (Fin n → K)) (μ : K)
    (hpos : 0 < Module.finrank K (f.maxGenEigenspace μ)) :
    ∃ (t : ℕ) (_ : 0 < t) (bs : Fin t → ℕ) (_ : ∀ j, 0 < bs j) (_ : Antitone bs)
      (_ : ∑ j, bs j = Module.finrank K (f.maxGenEigenspace μ))
      (B : Module.Basis (Σ j : Fin t, Fin (bs j)) K (f.maxGenEigenspace μ)),
      ∀ (j : Fin t) (a : Fin (bs j)), f (B ⟨j, a⟩ : Fin n → K) =
        μ • (B ⟨j, a⟩ : Fin n → K) +
          if ha : 0 < (a : ℕ) then (B ⟨j, ⟨(a : ℕ) - 1, by omega⟩⟩ : Fin n → K) else 0 := by
  let W := f.maxGenEigenspace μ
  have hmaps : ∀ x ∈ W, (f - algebraMap K (Module.End K (Fin n → K)) μ) x ∈ W := fun _ hx ↦
    Module.End.mapsTo_maxGenEigenspace_of_comm (Algebra.mul_sub_algebraMap_commutes f μ) μ hx
  let N : Module.End K W := (f - algebraMap K (Module.End K (Fin n → K)) μ).restrict hmaps
  obtain ⟨ι, instFin, ⟨c⟩⟩ := Module.End.exists_jordanChainBasis
    (f.isNilpotent_restrict_maxGenEigenspace_sub_algebraMap μ hmaps)
  let _ : Fintype ι := instFin
  let t : ℕ := Fintype.card ι
  have ht_pos : 0 < t := by
    by_contra! h0; have hdim := c.finrank_eq_sum_len
    have : IsEmpty ι := Fintype.card_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h0)
    rw [Finset.sum_of_isEmpty] at hdim; exact hpos.ne' hdim
  let e0 : Fin t ≃ ι := (Fintype.equivFin ι).symm
  let idx : Fin t ≃ ι := (Tuple.sortDesc (c.len ∘ e0)).trans e0
  let bs (j : Fin t) : ℕ := c.len (idx j)
  let B : Module.Basis (Σ j : Fin t, Fin (bs j)) K W :=
    c.basis.reindex (Equiv.sigmaCongr idx fun _ ↦ Fin.revPerm).symm
  refine ⟨t, ht_pos, bs, fun j ↦ c.len_pos (idx j), Tuple.antitone_sortDesc (c.len ∘ e0),
    by rw [c.finrank_eq_sum_len]; exact idx.sum_comp c.len, B, fun j a ↦ ?_⟩
  have hB (b : Fin (bs j)) : B ⟨j, b⟩ = c.basis ⟨idx j, Fin.rev b⟩ := by
    rw [Module.Basis.reindex_apply, Equiv.symm_symm]; rfl
  have hN : (N (c.basis ⟨idx j, Fin.rev a⟩) : Fin n → K) =
      f (B ⟨j, a⟩ : Fin n → K) - μ • (B ⟨j, a⟩ : Fin n → K) := by rw [hB a]; rfl
  have hshift : N (c.basis ⟨idx j, Fin.rev a⟩) =
      if ha : 0 < (a : ℕ) then B ⟨j, ⟨(a : ℕ) - 1, by omega⟩⟩ else 0 := by
    rw [c.apply_basis]
    have hbp : 0 < bs j := c.len_pos (idx j)
    have hrev : ((Fin.rev a : Fin (bs j)) : ℕ) = bs j - ((a : ℕ) + 1) := Fin.val_rev a
    have hlen : c.len (idx j) = bs j := rfl
    by_cases ha : 0 < (a : ℕ)
    · have hlt : (Fin.rev a : ℕ) + 1 < c.len (idx j) := by rw [hlen, hrev]; omega
      simp only [hlt, ha, ↓reduceDIte, hB]
      refine congrArg c.basis (congrArg (Sigma.mk (idx j)) (Fin.ext ?_))
      change (Fin.rev a : ℕ) + 1 = (Fin.rev (⟨(a : ℕ) - 1, by omega⟩ : Fin (bs j)) : ℕ)
      rw [hrev, Fin.val_rev]; dsimp only; omega
    · have hge : ¬ ((Fin.rev a : ℕ) + 1 < c.len (idx j)) := by rw [hlen, hrev]; omega
      simp only [hge, ha, ↓reduceDIte]
  have hN_coe : (N (c.basis ⟨idx j, Fin.rev a⟩) : Fin n → K) =
      if ha : 0 < (a : ℕ) then (B ⟨j, ⟨(a : ℕ) - 1, by omega⟩⟩ : Fin n → K) else 0 := by
    rw [hshift]; split_ifs <;> rfl
  rw [hN_coe] at hN; exact eq_add_of_sub_eq' hN.symm

/-- **Jordan Canonical Form (split characteristic polynomial).** Every `n × n` matrix `A`
over a field `K` whose characteristic polynomial splits over `K` is conjugate under
`GL (Fin n) K` to `J.toMatrix` for some `J : JordanForm K n`. -/
theorem exists_units_conj_jordanForm_of_splits (A : Matrix (Fin n) (Fin n) K)
    (hA : A.charpoly.Splits) :
    ∃ (J : JordanForm K n) (S : GL (Fin n) K),
      (S⁻¹ : GL (Fin n) K) * A * (S : Matrix (Fin n) (Fin n) K) = J.toMatrix := by
  obtain ⟨r, eigenval, hinj, hW_pos, hW_sum, hInt_fn⟩ :=
    exists_primary_decomposition_of_splits A hA
  let f : Module.End K (Fin n → K) := A.toLin'
  have hInt : DirectSum.IsInternal (fun i ↦ f.maxGenEigenspace (eigenval i)) := hInt_fn
  choose numBlocks hnb_pos blockSize hbs_pos hbs_anti hbs_sum B_sub hB_sub using
    fun i : Fin r ↦ exists_upperJordanBasis_maxGenEigenspace f (eigenval i) (hW_pos i)
  let J : JordanForm K n :=
    { r := r, eigenval := eigenval, injective_eigenval := hinj,
      numBlocks := numBlocks, numBlocks_pos := hnb_pos, blockSize := blockSize,
      blockSize_pos := hbs_pos, antitone_blockSize := hbs_anti,
      sum_blockSize := (Finset.sum_congr rfl fun i _ ↦ hbs_sum i).trans hW_sum }
  let B_tot : Module.Basis J.BlockIdx K (Fin n → K) := hInt.collectedBasis B_sub
  have hcoe (i : Fin J.r) (j : Fin (J.numBlocks i)) (a : Fin (J.blockSize i j)) :
      B_tot ⟨i, j, a⟩ = (B_sub i ⟨j, a⟩ : Fin n → K) :=
    congrFun (hInt.collectedBasis_coe B_sub) ⟨i, j, a⟩
  have hf_B (i : Fin J.r) (j : Fin (J.numBlocks i)) (a : Fin (J.blockSize i j)) :
      f (B_tot ⟨i, j, a⟩) = J.eigenval i • B_tot ⟨i, j, a⟩ +
        if ha : 0 < (a : ℕ) then B_tot ⟨i, j, ⟨(a : ℕ) - 1, by omega⟩⟩ else 0 := by
    rw [hcoe, hB_sub i j a]; have ha_lt : (a : ℕ) - 1 < blockSize i j := Nat.sub_lt_of_lt a.isLt
    congr 1; split_ifs with ha <;> [exact (hcoe i j ⟨(a : ℕ) - 1, ha_lt⟩).symm; rfl]
  have hrepr (p q : J.BlockIdx) : B_tot.repr (B_tot q) p = if q = p then 1 else 0 := by
    simp only [B_tot.repr_self, Finsupp.single_apply, eq_comm]
  have hmat_block : LinearMap.toMatrix B_tot B_tot f = J.toBlockMatrix := by
    ext ⟨i₁, j₁, a₁⟩ ⟨i₂, j₂, a₂⟩
    rw [LinearMap.toMatrix_apply, hf_B i₂ j₂ a₂, map_add, map_smul, add_apply,
      smul_apply, hrepr, smul_eq_mul]
    have hsr : B_tot.repr (if ha : 0 < (a₂ : ℕ) then B_tot ⟨i₂, j₂, ⟨(a₂ : ℕ) - 1, by omega⟩⟩
        else 0) ⟨i₁, j₁, a₁⟩ = if ha : 0 < (a₂ : ℕ) then
          (if (⟨i₂, j₂, ⟨(a₂ : ℕ) - 1, by omega⟩⟩ : J.BlockIdx) = ⟨i₁, j₁, a₁⟩ then 1 else 0)
        else 0 := by by_cases ha : 0 < (a₂ : ℕ) <;> [simp only [ha, ↓reduceDIte, hrepr]; simp [ha]]
    rw [hsr]
    by_cases hsame : i₁ = i₂ ∧ (j₁ : ℕ) = (j₂ : ℕ)
    · obtain ⟨rfl, hj⟩ := hsame; obtain rfl : j₁ = j₂ := Fin.ext hj
      rw [J.toBlockMatrix_apply_same, upperJordanBlock_apply]
      by_cases ha_eq : a₁ = a₂
      · subst ha_eq; simp only [↓reduceIte, mul_one, add_eq_left]
        by_cases ha0 : 0 < (a₁ : ℕ)
        · simp only [ha0, ↓reduceDIte, ite_eq_right_iff]
          intro h2; have := congrArg (fun p : J.BlockIdx ↦ (p.2.2 : ℕ)) h2; dsimp at this; omega
        · simp [ha0]
      · have hne1 : (⟨i₁, j₁, a₂⟩ : J.BlockIdx) ≠ ⟨i₁, j₁, a₁⟩ := fun h ↦
          ha_eq (Fin.ext (congrArg (fun p : J.BlockIdx ↦ (p.2.2 : ℕ)) h).symm)
        simp only [hne1, ha_eq, ↓reduceIte, mul_zero, zero_add]
        by_cases hsucc : (a₂ : ℕ) = (a₁ : ℕ) + 1
        · have ha0 : 0 < (a₂ : ℕ) := by omega
          have heq_pred : (⟨i₁, j₁, ⟨(a₂ : ℕ) - 1, by omega⟩⟩ : J.BlockIdx) = ⟨i₁, j₁, a₁⟩ :=
            congrArg (Sigma.mk i₁) (congrArg (Sigma.mk j₁) (Fin.ext (by dsimp; omega)))
          rw [dite_eq_left_of_eq_true (eq_true ha0), heq_pred]; simp [hsucc]
        · simp only [hsucc, ↓reduceIte]
          by_cases ha0 : 0 < (a₂ : ℕ)
          · simp only [ha0, ↓reduceDIte, ite_eq_right_iff]; intro heq_pred
            have := congrArg (fun p : J.BlockIdx ↦ (p.2.2 : ℕ)) heq_pred; dsimp at this; omega
          · simp [ha0]
    · rw [J.toBlockMatrix_apply_of_ne hsame]
      have hne1 : (⟨i₂, j₂, a₂⟩ : J.BlockIdx) ≠ ⟨i₁, j₁, a₁⟩ := by
        rintro ⟨⟩; exact hsame ⟨rfl, rfl⟩
      simp only [hne1, ↓reduceIte, mul_zero, zero_add]
      by_cases ha0 : 0 < (a₂ : ℕ)
      · simp only [ha0, ↓reduceDIte, ite_eq_right_iff]
        rintro ⟨⟩; exact False.elim (hsame ⟨rfl, rfl⟩)
      · simp [ha0]
  let B_fin : Module.Basis (Fin n) K (Fin n → K) := B_tot.reindex J.idxEquiv
  have hmat_fin : LinearMap.toMatrix B_fin B_fin f = J.toMatrix := by
    ext x y; simp [B_fin, LinearMap.toMatrix_apply, J.toMatrix_def, ← hmat_block]
  exact ⟨J, exists_units_conj_of_toMatrix_eq B_fin hmat_fin⟩

/-- **Jordan Canonical Form (algebraically closed field).** Over an algebraically closed field `K`,
every `n × n` matrix `A` is conjugate under `GL (Fin n) K` to `J.toMatrix` for some
`J : JordanForm K n`. -/
theorem exists_units_conj_jordanForm [IsAlgClosed K] (A : Matrix (Fin n) (Fin n) K) :
    ∃ (J : JordanForm K n) (S : GL (Fin n) K),
      (S⁻¹ : GL (Fin n) K) * A * (S : Matrix (Fin n) (Fin n) K) = J.toMatrix :=
  exists_units_conj_jordanForm_of_splits A (IsAlgClosed.splits A.charpoly)

private lemma eq_of_antitone_of_sum_min_eq {m : ℕ} {u v : Fin m → ℕ}
    (hu : Antitone u) (hv : Antitone v)
    (hsum : ∀ d : ℕ, ∑ j : Fin m, min d (u j) = ∑ j : Fin m, min d (v j)) : u = v := by
  have hstep (w : Fin m → ℕ) (d : ℕ) :
      ∑ j : Fin m, min (d + 1) (w j) = ∑ j : Fin m, min d (w j) + #{j : Fin m | d < w j} := by
    rw [Finset.card_filter, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> omega
  have hcard (d : ℕ) : #{j : Fin m | d < u j} = #{j : Fin m | d < v j} := by
    have h₁ := hstep u d; have h₂ := hstep v d; have h₃ := hsum d; have h₄ := hsum (d + 1); omega
  funext j
  have hlt_iff (d : ℕ) : d < u j ↔ d < v j := by
    rw [← Tuple.lt_card_gt_iff_apply_gt_of_antitone hu, hcard d,
      Tuple.lt_card_gt_iff_apply_gt_of_antitone hv]
  exact le_antisymm (not_lt.mp fun h ↦ (lt_irrefl (v j)) ((hlt_iff (v j)).mp h))
    (not_lt.mp fun h ↦ (lt_irrefl (u j)) ((hlt_iff (u j)).mpr h))

private lemma exists_equiv_of_rank_toMatrix_eq {J₁ J₂ : JordanForm K n}
    (hrank : ∀ (μ : K) (d : ℕ),
      ((J₁.toMatrix - μ • (1 : Matrix (Fin n) (Fin n) K)) ^ d).rank =
        ((J₂.toMatrix - μ • (1 : Matrix (Fin n) (Fin n) K)) ^ d).rank) :
    ∃ (σ : Fin J₁.r ≃ Fin J₂.r) (hnb : ∀ i, J₂.numBlocks (σ i) = J₁.numBlocks i),
      (∀ i, J₂.eigenval (σ i) = J₁.eigenval i) ∧
        ∀ i j, J₂.blockSize (σ i) (Fin.cast (hnb i).symm j) = J₁.blockSize i j := by
  have hrange : Set.range J₁.eigenval = Set.range J₂.eigenval := by
    ext μ; rw [J₁.mem_range_eigenval_iff_rank_lt, J₂.mem_range_eigenval_iff_rank_lt, hrank μ 1]
  let e₁ := Equiv.ofInjective J₁.eigenval J₁.injective_eigenval
  let e₂ := Equiv.ofInjective J₂.eigenval J₂.injective_eigenval
  let ec : Set.range J₁.eigenval ≃ Set.range J₂.eigenval :=
    Equiv.subtypeEquivRight fun μ ↦ by rw [hrange]
  let σ : Fin J₁.r ≃ Fin J₂.r := (e₁.trans ec).trans e₂.symm
  have heig (i : Fin J₁.r) : J₂.eigenval (σ i) = J₁.eigenval i := by
    change (e₂ (e₂.symm (ec (e₁ i)))).val = (e₁ i).val; rw [Equiv.apply_symm_apply]; rfl
  have hsum_eq (i : Fin J₁.r) (d : ℕ) :
      ∑ j : Fin (J₁.numBlocks i), min d (J₁.blockSize i j) =
        ∑ j : Fin (J₂.numBlocks (σ i)), min d (J₂.blockSize (σ i) j) := by
    rw [← J₁.sub_rank_toMatrix_sub_smul_pow_eigenval i d,
      ← J₂.sub_rank_toMatrix_sub_smul_pow_eigenval (σ i) d, heig i, hrank]
  have hnb (i : Fin J₁.r) : J₂.numBlocks (σ i) = J₁.numBlocks i := by
    have h1 := hsum_eq i 1
    simpa [fun j ↦ show min 1 (J₁.blockSize i j) = 1 by have := J₁.blockSize_pos i j; omega,
      fun j ↦ show min 1 (J₂.blockSize (σ i) j) = 1 by have := J₂.blockSize_pos (σ i) j; omega]
      using h1.symm
  refine ⟨σ, hnb, heig, fun i ↦ ?_⟩
  let v : Fin (J₁.numBlocks i) → ℕ := fun j ↦ J₂.blockSize (σ i) (Fin.cast (hnb i).symm j)
  have hv_anti : Antitone v :=
    (J₂.antitone_blockSize (σ i)).comp_monotone (Fin.castOrderIso (hnb i).symm).monotone
  have h_uv : v = J₁.blockSize i :=
    eq_of_antitone_of_sum_min_eq hv_anti (J₁.antitone_blockSize i) fun d ↦ by
      dsimp only [v]; rw [hsum_eq i d]
      exact (finCongr (hnb i).symm).sum_comp (fun j ↦ min d (J₂.blockSize (σ i) j))
  exact fun j ↦ congrFun h_uv j

/-- Block-permutation similarity for canonical Jordan forms with matching eigenvalues, block
counts, and block sizes. -/
theorem JordanForm.exists_units_conj_of_equiv {J₁ J₂ : JordanForm K n}
    (σ : Fin J₁.r ≃ Fin J₂.r) (hnb : ∀ i, J₂.numBlocks (σ i) = J₁.numBlocks i)
    (heig : ∀ i, J₂.eigenval (σ i) = J₁.eigenval i)
    (hbs : ∀ i j, J₂.blockSize (σ i) (Fin.cast (hnb i).symm j) = J₁.blockSize i j) :
    ∃ S : GL (Fin n) K,
      (S⁻¹ : GL (Fin n) K) * J₁.toMatrix * (S : Matrix (Fin n) (Fin n) K) = J₂.toMatrix := by
  let τ : J₁.BlockIdx ≃ J₂.BlockIdx := Equiv.sigmaCongr σ fun i ↦
    Equiv.sigmaCongr (finCongr (hnb i).symm) fun j ↦ finCongr (hbs i j).symm
  have hblk (p q : J₁.BlockIdx) : J₂.toBlockMatrix (τ p) (τ q) = J₁.toBlockMatrix p q := by
    rcases p with ⟨i₁, j₁, a₁⟩; rcases q with ⟨i₂, j₂, a₂⟩
    by_cases h : i₁ = i₂ ∧ (j₁ : ℕ) = (j₂ : ℕ)
    · obtain ⟨rfl, hj⟩ := h; obtain rfl : j₁ = j₂ := Fin.ext hj
      change J₂.toBlockMatrix ⟨σ i₁, Fin.cast (hnb i₁).symm j₁, Fin.cast (hbs i₁ j₁).symm a₁⟩
        ⟨σ i₁, Fin.cast (hnb i₁).symm j₁, Fin.cast (hbs i₁ j₁).symm a₂⟩ = _
      rw [J₂.toBlockMatrix_apply_same, J₁.toBlockMatrix_apply_same, heig i₁,
        upperJordanBlock_apply, upperJordanBlock_apply]; simp [Fin.ext_iff]
    · have h' : ¬ ((τ ⟨i₁, j₁, a₁⟩).1 = (τ ⟨i₂, j₂, a₂⟩).1 ∧
          ((τ ⟨i₁, j₁, a₁⟩).2.1 : ℕ) = ((τ ⟨i₂, j₂, a₂⟩).2.1 : ℕ)) := by
        rintro ⟨h1, h2⟩; exact h ⟨σ.injective h1, h2⟩
      rw [J₂.toBlockMatrix_apply_of_ne h', J₁.toBlockMatrix_apply_of_ne h]
  let π : Equiv.Perm (Fin n) := (J₁.idxEquiv.symm.trans τ).trans J₂.idxEquiv
  have hsub : J₁.toMatrix = J₂.toMatrix.submatrix π π := by
    ext x y
    obtain ⟨p, rfl⟩ := J₁.idxEquiv.surjective x; obtain ⟨q, rfl⟩ := J₁.idxEquiv.surjective y
    simp [π, hblk]
  let e : (Fin n → K) ≃ₗ[K] (Fin n → K) := LinearEquiv.funCongrLeft K K π.symm
  refine exists_units_conj_of_linearEquiv_conj e (LinearMap.ext fun v ↦ funext fun x ↦ ?_)
  have he_symm : ∀ w : Fin n → K, e.symm w = w ∘ π := fun _ ↦ rfl
  have he_fun : ∀ w : Fin n → K, e w = w ∘ π.symm := fun _ ↦ rfl
  rw [LinearEquiv.conj_apply_apply, he_fun, he_symm, Function.comp_apply, toLin'_apply',
    toLin'_apply', mulVecLin_apply, mulVecLin_apply, mulVec, mulVec, dotProduct, dotProduct, hsub]
  simp only [submatrix_apply, Function.comp_apply, Equiv.apply_symm_apply]
  exact Equiv.sum_comp π (fun y ↦ J₂.toMatrix x y * v y)

/-- **Uniqueness of Jordan Canonical Form up to eigenvalue permutation.** Over a field `K`, two
Jordan forms `J₁, J₂ : JordanForm K n` have similar matrices iff there exists a bijection
`σ : Fin J₁.r ≃ Fin J₂.r` matching eigenvalues, block counts, and ordered block sizes. -/
theorem exists_conj_toMatrix_iff (J₁ J₂ : JordanForm K n) :
    (∃ S : GL (Fin n) K,
        (S⁻¹ : GL (Fin n) K) * J₁.toMatrix * (S : Matrix (Fin n) (Fin n) K) = J₂.toMatrix) ↔
      ∃ (σ : Fin J₁.r ≃ Fin J₂.r) (hnb : ∀ i, J₂.numBlocks (σ i) = J₁.numBlocks i),
        (∀ i, J₂.eigenval (σ i) = J₁.eigenval i) ∧
          ∀ i j, J₂.blockSize (σ i) (Fin.cast (hnb i).symm j) = J₁.blockSize i j := by
  refine ⟨fun ⟨S, hS⟩ ↦ exists_equiv_of_rank_toMatrix_eq fun μ d ↦ ?_,
    fun ⟨σ, hnb, heig, hbs⟩ ↦ JordanForm.exists_units_conj_of_equiv σ hnb heig hbs⟩
  rw [← hS, rank_conj_sub_smul_pow]

/-- **Rank similarity criterion (split characteristic polynomials).** Over a field `K`, two
`n × n` matrices `A` and `B` with split characteristic polynomials are similar iff
`((A - μ • 1) ^ d).rank = ((B - μ • 1) ^ d).rank` for all `μ : K` and `d : ℕ`. -/
theorem exists_units_conj_eq_iff_rank_sub_smul_pow_eq_of_splits {A B : Matrix (Fin n) (Fin n) K}
    (hA : A.charpoly.Splits) (hB : B.charpoly.Splits) :
    (∃ S : GL (Fin n) K,
        (S⁻¹ : GL (Fin n) K) * A * (S : Matrix (Fin n) (Fin n) K) = B) ↔
      ∀ (μ : K) (d : ℕ), ((A - μ • 1) ^ d).rank = ((B - μ • 1) ^ d).rank := by
  refine ⟨fun ⟨S, hS⟩ μ d ↦ by rw [← hS, rank_conj_sub_smul_pow], fun hrank ↦ ?_⟩
  obtain ⟨J₁, S₁, hS₁⟩ := exists_units_conj_jordanForm_of_splits A hA
  obtain ⟨J₂, S₂, hS₂⟩ := exists_units_conj_jordanForm_of_splits B hB
  have hJ (μ : K) (d : ℕ) :
      ((J₁.toMatrix - μ • 1) ^ d).rank = ((J₂.toMatrix - μ • 1) ^ d).rank := by
    rw [← hS₁, ← hS₂, rank_conj_sub_smul_pow, rank_conj_sub_smul_pow, hrank μ d]
  obtain ⟨σ, hnb, heig, hbs⟩ := exists_equiv_of_rank_toMatrix_eq hJ
  obtain ⟨T, hT⟩ := JordanForm.exists_units_conj_of_equiv σ hnb heig hbs
  refine ⟨S₁ * T * S₂⁻¹, ?_⟩
  have h1 : ((S₁ * T * S₂⁻¹)⁻¹ : GL (Fin n) K) = S₂ * T⁻¹ * S₁⁻¹ := by group
  rw [h1]
  calc ((S₂ * T⁻¹ * S₁⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) * A *
        ((S₁ * T * S₂⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)
      = (S₂ : Matrix (Fin n) (Fin n) K) *
          ((T⁻¹ : GL (Fin n) K) * ((S₁⁻¹ : GL (Fin n) K) * A * S₁) * T) *
          (S₂⁻¹ : GL (Fin n) K) := by simp [Matrix.mul_assoc]
    _ = (S₂ : Matrix (Fin n) (Fin n) K) * J₂.toMatrix * (S₂⁻¹ : GL (Fin n) K) := by rw [hS₁, hT]
    _ = B := by rw [← hS₂]; simp [Matrix.mul_assoc]

/-- **Rank similarity criterion (algebraically closed field).** Over an algebraically closed
field `K`, two `n × n` matrices `A` and `B` are similar iff
`((A - μ • 1) ^ d).rank = ((B - μ • 1) ^ d).rank` for all `μ : K` and `d : ℕ`. -/
theorem exists_units_conj_eq_iff_rank_sub_smul_pow_eq [IsAlgClosed K]
    (A B : Matrix (Fin n) (Fin n) K) :
    (∃ S : GL (Fin n) K,
        (S⁻¹ : GL (Fin n) K) * A * (S : Matrix (Fin n) (Fin n) K) = B) ↔
      ∀ (μ : K) (d : ℕ), ((A - μ • 1) ^ d).rank = ((B - μ • 1) ^ d).rank :=
  exists_units_conj_eq_iff_rank_sub_smul_pow_eq_of_splits (IsAlgClosed.splits _)
    (IsAlgClosed.splits _)

end FieldJCF

/-- Over any field `K`, the `2 × 2` single-block nilpotent matrix `(JordanForm.singleBlock 1 0)`
(`J_2(0)`) and the zero matrix `(JordanForm.scalarTwo 0)` (`0`) have equal characteristic
polynomial `X ^ 2`, trace `0`, and determinant `0`, yet are not conjugate under `GL (Fin 2) K`. -/
theorem not_exists_conj_singleBlock_two_scalarTwo_zero (K : Type*) [Field K] :
    (JordanForm.singleBlock 1 (0 : K)).toMatrix.charpoly =
        (JordanForm.scalarTwo (0 : K)).toMatrix.charpoly ∧
      (JordanForm.singleBlock 1 (0 : K)).toMatrix.trace =
        (JordanForm.scalarTwo (0 : K)).toMatrix.trace ∧
      (JordanForm.singleBlock 1 (0 : K)).toMatrix.det =
        (JordanForm.scalarTwo (0 : K)).toMatrix.det ∧
      ¬ ∃ S : GL (Fin 2) K,
        (S⁻¹ : GL (Fin 2) K) * (JordanForm.singleBlock 1 (0 : K)).toMatrix *
          (S : Matrix (Fin 2) (Fin 2) K) = (JordanForm.scalarTwo (0 : K)).toMatrix := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [JordanForm.singleBlock, JordanForm.scalarTwo]
  · simp [JordanForm.singleBlock, JordanForm.scalarTwo]
  · simp [JordanForm.singleBlock, JordanForm.scalarTwo]
  · rw [exists_conj_toMatrix_iff]
    rintro ⟨σ, hnb, _⟩
    have h := hnb ⟨0, Nat.zero_lt_one⟩
    simp [JordanForm.singleBlock, JordanForm.scalarTwo] at h

end Matrix
