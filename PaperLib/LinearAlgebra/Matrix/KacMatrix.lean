/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import PaperLib.LinearAlgebra.Determinant.UpperHessenberg

import Mathlib.LinearAlgebra.Charpoly.ToMatrix


/-!
# Kac–Clement–Sylvester Tridiagonal Matrices, Differential Realization, and Exact Spectrum

This module develops the algebraic and spectral theory of the `(n + 1) × (n + 1)` Kac–Clement–
Sylvester zero-diagonal tridiagonal matrices (`Matrix.kacMatrix`, `Matrix.kacMatrixTranspose`),
their principal submatrices (`Matrix.leadingKacSubmatrix`, `Matrix.trailingKacSubmatrix`,
`Matrix.interiorKacSubmatrix`), and Mark Kac's polynomial differential operator realization
(`Polynomial.kacDerivOp`, `Polynomial.kacEigenPoly`), all verified under standard Lean axioms:

1. **Kac–Clement–Sylvester matrix family and principal submatrices**: `Matrix.kacMatrix` ($K^T$,
   superdiagonal $1, 2, \dots, n$ and subdiagonal $n, n - 1, \dots, 1$), `Matrix.kacMatrixTranspose`
   ($K$, subdiagonal $1, 2, \dots, n$ and superdiagonal $n, n - 1, \dots, 1$), leading $k \times k$
   principal submatrices `Matrix.leadingKacSubmatrix` ($L_k$), trailing $n \times n$ principal
   submatrix `Matrix.trailingKacSubmatrix` ($L$), and $(n - 1) \times (n - 1)$ interior core
   `Matrix.interiorKacSubmatrix` ($M$), bridged to `Matrix.interiorCore`.
2. **Centrosymmetry, reversal similarity, and Laplace three-term recurrences**: centrosymmetry of
   $K$ and $K^T$ under `Fin.rev`, permutation similarity
   `Matrix.reindex Fin.revPerm Fin.revPerm (leadingKacSubmatrix R n n) = trailingKacSubmatrix R n`,
   equality of determinants and characteristic polynomials of $L$ and $L_n$, and the three-term
   Laplace characteristic-polynomial recurrence for general tridiagonal matrices and
   `Matrix.leadingKacSubmatrix`.
3. **Kac differential operator, eigenpolynomials, and universal characteristic polynomial**:
   action of $D_n(p) = n X p + (1 - X^2) p'$ on monomials and `Polynomial.degreeLE R n`, matrix
   representation in `Polynomial.monomialBasisDegreeLE` equal to `Matrix.kacMatrix R n`,
   eigenpolynomial identity $D_n(P_m) = (n - 2m) P_m$ for $P_m(X) = (1 - X)^m (1 + X)^{n - m}$
   (`m ≤ n`) with three-term coefficient recurrence, eigenbasis `Polynomial.kacEigenBasis` over
   characteristic-zero fields (in particular `ℝ`), universal factorization of `(kacMatrix R n)` and
   `(kacMatrixTranspose R n)` characteristic polynomials over every commutative ring `R`, and
   positive (`n = 2`) and sharpness (`n = 0, m = 1`) witnesses.

## Main definitions

* `Matrix.kacMatrix`, `Matrix.kacMatrixTranspose`: the `(n + 1) × (n + 1)` Kac–Clement–Sylvester
  tridiagonal matrix $K^T$ and its transpose $K$ over any semiring `R`.
* `Matrix.leadingKacSubmatrix`, `Matrix.trailingKacSubmatrix`, `Matrix.interiorKacSubmatrix`:
  leading $k \times k$, trailing $n \times n$, and interior $(n - 1) \times (n - 1)$ principal
  submatrices of `Matrix.kacMatrixTranspose`.
* `Polynomial.monomialBasisDegreeLE`: the standard monomial basis `{1, X, …, X^n}` of
  `Polynomial.degreeLE R n`.
* `Polynomial.kacDerivOp`, `Polynomial.kacDerivEnd`: Mark Kac's differential operator
  $D_n(p) = n X p + (1 - X^2) p'$ on `R[X]` and its restriction to `Polynomial.degreeLE R n`.
* `Polynomial.kacEigenPoly`, `Polynomial.kacEigenBasis`: the Kac eigenpolynomials
  $P_m(X) = (1 - X)^m (1 + X)^{n - m}$ and the resulting eigenbasis of `Polynomial.degreeLE K n`
  over any characteristic-zero field `K`.

## Main results

* `Matrix.kacMatrixTranspose_rev`, `Matrix.kacMatrix_rev`,
  `Matrix.reindex_revPerm_leadingKacSubmatrix`, `Matrix.det_trailingKacSubmatrix_eq_leading`,
  `Matrix.charpoly_trailingKacSubmatrix`: centrosymmetry and reversal similarity between leading
  and trailing $n \times n$ submatrices.
* `Matrix.charpoly_tridiagonalMatrix_add_two`, `Matrix.charpoly_leadingKacSubmatrix_add_two`:
  Laplace three-term characteristic-polynomial recurrences.
* `Polynomial.kacDerivOp_X_pow`, `Polynomial.kacDerivOp_mem_degreeLE`,
  `Polynomial.toMatrix_kacDerivEnd_monomialBasisDegreeLE`: monomial action, `degreeLE` invariance,
  and matrix realization of `kacDerivEnd` as `Matrix.kacMatrix`.
* `Polynomial.kacDerivOp_kacEigenPoly`, `Polynomial.coeff_kacEigenPoly_rec`,
  `Polynomial.linearIndependent_kacEigenPoly`, `Polynomial.toMatrix_kacDerivEnd_kacEigenBasis`:
  eigenvalue identity, three-term coefficient recurrence, and diagonalization over
  characteristic-zero fields.
* `Matrix.charpoly_kacMatrix`, `Matrix.charpoly_kacMatrixTranspose`: universal factorization
  $\prod_{m=0}^n (X - (n - 2m))$ over every commutative ring `R`.

## References

* J. J. Sylvester, *Théorème sur les déterminants*, Nouvelles Annales de Mathématiques **13**
  (1854), 305.
* M. Kac, *Random Walk and the Theory of Brownian Motion*, Amer. Math. Monthly **54** (1947),
  369–391. DOI: `10.1080/00029890.1947.11990189`.
* P. A. Clement, *A Class of Triple-Diagonal Matrices for Test Purposes*, SIAM Rev. **1** (1959),
  50–52. DOI: `10.1137/1001006`.
* O. Taussky and J. Todd, *Another look at a matrix of Mark Kac*, Linear Algebra Appl. **150**
  (1991), 341–360. DOI: `10.1016/0024-3795(91)90179-z`.
* R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2013.
  ISBN `978-0-521-54823-6`, DOI: `10.1017/cbo9781139020411`.
* Jang Soo Kim, Victor Reiner, Laura Schoenzeit, *Note on adjacency spectra for twice punctured
  hypercubes*, arXiv:2608.27887 (2026) (source licensed under CC BY 4.0).
-/

public section

open Finset

namespace Matrix

/-! ### 1. Kac–Clement–Sylvester matrices and principal submatrices -/

section Definitions

/-- The `(n + 1) × (n + 1)` Kac–Clement–Sylvester matrix $K^T$ over a semiring `R`, with zero main
diagonal, superdiagonal entries `1, 2, …, n` at `(i, i + 1)`, and subdiagonal entries
`n, n - 1, …, 1` at `(j + 1, j)`. -/
@[expose] def kacMatrix (R : Type*) [Semiring R] (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  tridiagonalMatrix (fun j ↦ ((n - j : ℕ) : R)) (fun _ ↦ 0) (fun i ↦ ((i + 1 : ℕ) : R)) (n + 1)

/-- Definitional equation for `Matrix.kacMatrix`. -/
theorem kacMatrix_def (R : Type*) [Semiring R] (n : ℕ) :
    kacMatrix R n =
      tridiagonalMatrix (fun j ↦ ((n - j : ℕ) : R)) (fun _ ↦ 0)
        (fun i ↦ ((i + 1 : ℕ) : R)) (n + 1) := rfl

@[simp, grind =]
theorem kacMatrix_apply {R : Type*} [Semiring R] {n : ℕ} (i j : Fin (n + 1)) :
    kacMatrix R n i j =
      if (i : ℕ) + 1 = j then (((i : ℕ) + 1 : ℕ) : R)
      else if (i : ℕ) = (j : ℕ) + 1 then ((n - (j : ℕ) : ℕ) : R)
      else 0 := by
  rw [kacMatrix_def, tridiagonalMatrix_apply]; split_ifs <;> first | rfl | omega

/-- The `(n + 1) × (n + 1)` transposed Kac–Clement–Sylvester matrix $K$ over a semiring `R`, with
zero main diagonal, subdiagonal entries `1, 2, …, n` at `(j + 1, j)`, and superdiagonal entries
`n, n - 1, …, 1` at `(i, i + 1)`. -/
@[expose] def kacMatrixTranspose (R : Type*) [Semiring R] (n : ℕ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  tridiagonalMatrix (fun j ↦ ((j + 1 : ℕ) : R)) (fun _ ↦ 0) (fun i ↦ ((n - i : ℕ) : R)) (n + 1)

/-- Definitional equation for `Matrix.kacMatrixTranspose`. -/
theorem kacMatrixTranspose_def (R : Type*) [Semiring R] (n : ℕ) :
    kacMatrixTranspose R n =
      tridiagonalMatrix (fun j ↦ ((j + 1 : ℕ) : R)) (fun _ ↦ 0)
        (fun i ↦ ((n - i : ℕ) : R)) (n + 1) := rfl

@[simp, grind =]
theorem kacMatrixTranspose_apply {R : Type*} [Semiring R] {n : ℕ} (i j : Fin (n + 1)) :
    kacMatrixTranspose R n i j =
      if (i : ℕ) + 1 = j then ((n - (i : ℕ) : ℕ) : R)
      else if (i : ℕ) = (j : ℕ) + 1 then (((j : ℕ) + 1 : ℕ) : R)
      else 0 := by
  rw [kacMatrixTranspose_def, tridiagonalMatrix_apply]; split_ifs <;> first | rfl | omega

/-- Transposing `Matrix.kacMatrix` yields `Matrix.kacMatrixTranspose`. -/
@[simp, grind =]
theorem transpose_kacMatrix {R : Type*} [Semiring R] (n : ℕ) :
    (kacMatrix R n)ᵀ = kacMatrixTranspose R n := by
  rw [kacMatrix_def, kacMatrixTranspose_def, tridiagonalMatrix_transpose]

/-- Transposing `Matrix.kacMatrixTranspose` yields `Matrix.kacMatrix`. -/
@[simp, grind =]
theorem transpose_kacMatrixTranspose {R : Type*} [Semiring R] (n : ℕ) :
    (kacMatrixTranspose R n)ᵀ = kacMatrix R n := by
  rw [kacMatrixTranspose_def, kacMatrix_def, tridiagonalMatrix_transpose]

/-- The `k × k` leading Kac tridiagonal matrix $L_k$ with parameter `n`, zero main diagonal,
subdiagonal `j + 1` at `(j + 1, j)`, and superdiagonal `n - i` at `(i, i + 1)`. -/
@[expose] def leadingKacSubmatrix (R : Type*) [Semiring R] (n k : ℕ) : Matrix (Fin k) (Fin k) R :=
  tridiagonalMatrix (fun j ↦ ((j + 1 : ℕ) : R)) (fun _ ↦ 0) (fun i ↦ ((n - i : ℕ) : R)) k

/-- Definitional equation for `Matrix.leadingKacSubmatrix`. -/
theorem leadingKacSubmatrix_def (R : Type*) [Semiring R] (n k : ℕ) :
    leadingKacSubmatrix R n k =
      tridiagonalMatrix (fun j ↦ ((j + 1 : ℕ) : R)) (fun _ ↦ 0) (fun i ↦ ((n - i : ℕ) : R)) k :=
  rfl

@[simp, grind =]
theorem leadingKacSubmatrix_apply {R : Type*} [Semiring R] {n k : ℕ} (i j : Fin k) :
    leadingKacSubmatrix R n k i j =
      if (i : ℕ) + 1 = j then ((n - (i : ℕ) : ℕ) : R)
      else if (i : ℕ) = (j : ℕ) + 1 then (((j : ℕ) + 1 : ℕ) : R)
      else 0 := by
  rw [leadingKacSubmatrix_def, tridiagonalMatrix_apply]; split_ifs <;> first | rfl | omega

/-- At full size `k = n + 1`, `leadingKacSubmatrix R n (n + 1)` coincides with
`kacMatrixTranspose R n`. -/
@[simp]
theorem leadingKacSubmatrix_succ_self {R : Type*} [Semiring R] (n : ℕ) :
    leadingKacSubmatrix R n (n + 1) = kacMatrixTranspose R n := rfl

/-- Restricting `kacMatrixTranspose R n` to its first `k` rows and columns (`k ≤ n + 1`) gives
`leadingKacSubmatrix R n k`. -/
@[simp, grind =]
theorem submatrix_castLE_kacMatrixTranspose {R : Type*} [Semiring R] {n k : ℕ} (h : k ≤ n + 1) :
    (kacMatrixTranspose R n).submatrix (Fin.castLE h) (Fin.castLE h) =
      leadingKacSubmatrix R n k := by
  rw [kacMatrixTranspose_def, leadingKacSubmatrix_def, submatrix_castLE_tridiagonalMatrix]

/-- Restricting `leadingKacSubmatrix R n k` to its first `l` rows and columns (`l ≤ k`) gives
`leadingKacSubmatrix R n l`. -/
@[simp, grind =]
theorem submatrix_castLE_leadingKacSubmatrix {R : Type*} [Semiring R] {n l k : ℕ} (h : l ≤ k) :
    (leadingKacSubmatrix R n k).submatrix (Fin.castLE h) (Fin.castLE h) =
      leadingKacSubmatrix R n l := by
  rw [leadingKacSubmatrix_def, leadingKacSubmatrix_def, submatrix_castLE_tridiagonalMatrix]

/-- The `n × n` trailing principal submatrix $L$ of `kacMatrixTranspose R n`, obtained by deleting
the first row and column (`0`). -/
@[expose] def trailingKacSubmatrix (R : Type*) [Semiring R] (n : ℕ) : Matrix (Fin n) (Fin n) R :=
  (kacMatrixTranspose R n).submatrix Fin.succ Fin.succ

/-- Definitional equation for `Matrix.trailingKacSubmatrix`. -/
theorem trailingKacSubmatrix_def (R : Type*) [Semiring R] (n : ℕ) :
    trailingKacSubmatrix R n = (kacMatrixTranspose R n).submatrix Fin.succ Fin.succ := rfl

@[simp, grind =]
theorem trailingKacSubmatrix_apply {R : Type*} [Semiring R] {n : ℕ} (i j : Fin n) :
    trailingKacSubmatrix R n i j =
      if (i : ℕ) + 1 = j then ((n - ((i : ℕ) + 1) : ℕ) : R)
      else if (i : ℕ) = (j : ℕ) + 1 then (((j : ℕ) + 2 : ℕ) : R)
      else 0 := by
  rw [trailingKacSubmatrix_def, submatrix_apply, kacMatrixTranspose_apply]
  simp only [Fin.val_succ]; split_ifs <;> first | rfl | omega

/-- Presentation of `Matrix.trailingKacSubmatrix` as a `Matrix.tridiagonalMatrix`. -/
theorem trailingKacSubmatrix_eq_tridiagonalMatrix (R : Type*) [Semiring R] (n : ℕ) :
    trailingKacSubmatrix R n =
      tridiagonalMatrix (fun j ↦ ((j + 2 : ℕ) : R)) (fun _ ↦ 0)
        (fun i ↦ ((n - (i + 1) : ℕ) : R)) n := by
  ext i j; rw [trailingKacSubmatrix_apply, tridiagonalMatrix_apply]
  split_ifs <;> first | rfl | omega

/-- The `(n - 1) × (n - 1)` interior principal submatrix $M$ of `kacMatrixTranspose R n`, obtained
for `1 ≤ n` by deleting both the first (`0`) and last (`n`) row and column. -/
@[expose] def interiorKacSubmatrix (R : Type*) [Semiring R] (n : ℕ) :
    Matrix (Fin (n - 1)) (Fin (n - 1)) R :=
  (kacMatrixTranspose R n).submatrix (fun i : Fin (n - 1) ↦ ⟨i.val + 1, by omega⟩)
    (fun i : Fin (n - 1) ↦ ⟨i.val + 1, by omega⟩)

/-- Definitional equation for `Matrix.interiorKacSubmatrix`. -/
theorem interiorKacSubmatrix_def (R : Type*) [Semiring R] (n : ℕ) :
    interiorKacSubmatrix R n =
      (kacMatrixTranspose R n).submatrix (fun i : Fin (n - 1) ↦ ⟨i.val + 1, by omega⟩)
        (fun i : Fin (n - 1) ↦ ⟨i.val + 1, by omega⟩) := rfl

@[simp, grind =]
theorem interiorKacSubmatrix_apply {R : Type*} [Semiring R] {n : ℕ} (i j : Fin (n - 1)) :
    interiorKacSubmatrix R n i j =
      if (i : ℕ) + 1 = j then ((n - ((i : ℕ) + 1) : ℕ) : R)
      else if (i : ℕ) = (j : ℕ) + 1 then (((j : ℕ) + 2 : ℕ) : R)
      else 0 := by
  rw [interiorKacSubmatrix_def, submatrix_apply, kacMatrixTranspose_apply]
  simp only; split_ifs <;> first | rfl | omega

/-- Presentation of `Matrix.interiorKacSubmatrix` as a `Matrix.tridiagonalMatrix`. -/
theorem interiorKacSubmatrix_eq_tridiagonalMatrix (R : Type*) [Semiring R] (n : ℕ) :
    interiorKacSubmatrix R n =
      tridiagonalMatrix (fun j ↦ ((j + 2 : ℕ) : R)) (fun _ ↦ 0)
        (fun i ↦ ((n - (i + 1) : ℕ) : R)) (n - 1) := by
  ext i j; rw [interiorKacSubmatrix_apply, tridiagonalMatrix_apply]
  split_ifs <;> first | rfl | omega

/-- Deleting the last row and column of `trailingKacSubmatrix R n` via `Fin.castLE (Nat.sub_le n 1)`
produces `interiorKacSubmatrix R n`. -/
@[simp, grind =]
theorem submatrix_castLE_trailingKacSubmatrix {R : Type*} [Semiring R] (n : ℕ) :
    (trailingKacSubmatrix R n).submatrix (Fin.castLE (Nat.sub_le n 1))
        (Fin.castLE (Nat.sub_le n 1)) =
      interiorKacSubmatrix R n := by ext i j; simp

/-- Deleting the last row and column of `trailingKacSubmatrix R (m + 1)` via `Fin.castSucc` yields
`interiorKacSubmatrix R (m + 1)`. -/
@[simp, grind =]
theorem submatrix_castSucc_trailingKacSubmatrix {R : Type*} [Semiring R] (m : ℕ) :
    (trailingKacSubmatrix R (m + 1)).submatrix Fin.castSucc Fin.castSucc =
      interiorKacSubmatrix R (m + 1) := by ext i j; simp [Fin.val_castSucc]

/-- Bridge between `Matrix.interiorCore` and `Matrix.interiorKacSubmatrix` at `n = m + 1`: the
interior core of `kacMatrixTranspose R (m + 1)` equals `interiorKacSubmatrix R (m + 1)`. -/
@[simp, grind =]
theorem interiorCore_kacMatrixTranspose {R : Type*} [Semiring R] (m : ℕ) :
    interiorCore (kacMatrixTranspose R (m + 1)) = interiorKacSubmatrix R (m + 1) := rfl

@[simp] theorem isTridiagonal_kacMatrix {R : Type*} [Semiring R] (n : ℕ) :
    (kacMatrix R n).IsTridiagonal := by
  rw [kacMatrix_def]; exact isTridiagonal_tridiagonalMatrix _ _ _ _

@[simp] theorem isUpperHessenberg_kacMatrix {R : Type*} [Semiring R] (n : ℕ) :
    (kacMatrix R n).IsUpperHessenberg := (isTridiagonal_kacMatrix n).isUpperHessenberg

@[simp] theorem isTridiagonal_kacMatrixTranspose {R : Type*} [Semiring R] (n : ℕ) :
    (kacMatrixTranspose R n).IsTridiagonal := by
  rw [kacMatrixTranspose_def]; exact isTridiagonal_tridiagonalMatrix _ _ _ _

@[simp] theorem isUpperHessenberg_kacMatrixTranspose {R : Type*} [Semiring R] (n : ℕ) :
    (kacMatrixTranspose R n).IsUpperHessenberg :=
  (isTridiagonal_kacMatrixTranspose n).isUpperHessenberg

@[simp] theorem isTridiagonal_leadingKacSubmatrix {R : Type*} [Semiring R] (n k : ℕ) :
    (leadingKacSubmatrix R n k).IsTridiagonal := by
  rw [leadingKacSubmatrix_def]; exact isTridiagonal_tridiagonalMatrix _ _ _ _

@[simp] theorem isUpperHessenberg_leadingKacSubmatrix {R : Type*} [Semiring R] (n k : ℕ) :
    (leadingKacSubmatrix R n k).IsUpperHessenberg :=
  (isTridiagonal_leadingKacSubmatrix n k).isUpperHessenberg

@[simp] theorem isTridiagonal_trailingKacSubmatrix {R : Type*} [Semiring R] (n : ℕ) :
    (trailingKacSubmatrix R n).IsTridiagonal := by
  rw [trailingKacSubmatrix_eq_tridiagonalMatrix]; exact isTridiagonal_tridiagonalMatrix _ _ _ _

@[simp] theorem isTridiagonal_interiorKacSubmatrix {R : Type*} [Semiring R] (n : ℕ) :
    (interiorKacSubmatrix R n).IsTridiagonal := by
  rw [interiorKacSubmatrix_eq_tridiagonalMatrix]; exact isTridiagonal_tridiagonalMatrix _ _ _ _

@[simp, grind =] theorem map_kacMatrix {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S)
    (n : ℕ) : (kacMatrix R n).map f = kacMatrix S n := by
  rw [kacMatrix_def, kacMatrix_def, map_tridiagonalMatrix]; simp

@[simp, grind =] theorem map_kacMatrixTranspose {R S : Type*} [Semiring R] [Semiring S]
    (f : R →+* S) (n : ℕ) : (kacMatrixTranspose R n).map f = kacMatrixTranspose S n := by
  rw [kacMatrixTranspose_def, kacMatrixTranspose_def, map_tridiagonalMatrix]; simp

@[simp, grind =] theorem map_leadingKacSubmatrix {R S : Type*} [Semiring R] [Semiring S]
    (f : R →+* S) (n k : ℕ) : (leadingKacSubmatrix R n k).map f = leadingKacSubmatrix S n k := by
  rw [leadingKacSubmatrix_def, leadingKacSubmatrix_def, map_tridiagonalMatrix]; simp

@[simp, grind =] theorem map_trailingKacSubmatrix {R S : Type*} [Semiring R] [Semiring S]
    (f : R →+* S) (n : ℕ) : (trailingKacSubmatrix R n).map f = trailingKacSubmatrix S n := by
  rw [trailingKacSubmatrix_def, trailingKacSubmatrix_def, ← submatrix_map, map_kacMatrixTranspose]

@[simp, grind =] theorem map_interiorKacSubmatrix {R S : Type*} [Semiring R] [Semiring S]
    (f : R →+* S) (n : ℕ) : (interiorKacSubmatrix R n).map f = interiorKacSubmatrix S n := by
  rw [interiorKacSubmatrix_def, interiorKacSubmatrix_def, ← submatrix_map, map_kacMatrixTranspose]

end Definitions

/-! ### 2. Centrosymmetry and reversal similarity of trailing and leading submatrices -/

section Centrosymmetry

/-- **Centrosymmetry of $K$.** Reversing both row and column indices via `Fin.rev` leaves
`kacMatrixTranspose R n` invariant. -/
@[grind =]
theorem kacMatrixTranspose_rev {R : Type*} [Semiring R] {n : ℕ} (i j : Fin (n + 1)) :
    kacMatrixTranspose R n i.rev j.rev = kacMatrixTranspose R n i j := by
  have hi : (i : ℕ) ≤ n := Nat.le_of_lt_succ i.isLt
  have hj : (j : ℕ) ≤ n := Nat.le_of_lt_succ j.isLt
  rw [kacMatrixTranspose_apply, kacMatrixTranspose_apply]
  simp only [Fin.val_rev]
  split_ifs <;> first | rfl | (exfalso; omega) | (congr 1; omega)

/-- **Centrosymmetry of $K^T$.** Reversing both row and column indices via `Fin.rev` leaves
`kacMatrix R n` invariant. -/
@[grind =]
theorem kacMatrix_rev {R : Type*} [Semiring R] {n : ℕ} (i j : Fin (n + 1)) :
    kacMatrix R n i.rev j.rev = kacMatrix R n i j := by
  rw [← transpose_kacMatrixTranspose, transpose_apply, transpose_apply, kacMatrixTranspose_rev]

/-- **Reversal permutation similarity between $L_n$ and $L$.** Conjugating
`leadingKacSubmatrix R n n` by the order-reversing permutation `Fin.revPerm` yields
`trailingKacSubmatrix R n`. -/
theorem reindex_revPerm_leadingKacSubmatrix {R : Type*} [Semiring R] (n : ℕ) :
    Matrix.reindex Fin.revPerm Fin.revPerm (leadingKacSubmatrix R n n) =
      trailingKacSubmatrix R n := by
  ext i j
  rw [reindex_apply, submatrix_apply, Fin.revPerm_symm, Fin.revPerm_apply,
    ← submatrix_castLE_kacMatrixTranspose (Nat.le_succ n), submatrix_apply,
    trailingKacSubmatrix_def, submatrix_apply, ← kacMatrixTranspose_rev i.succ j.succ]
  congr 1 <;> ext <;> simp [Fin.val_rev, Fin.val_succ]

/-- Over any commutative ring `R`, the trailing `n × n` principal submatrix $L$ and the leading
`n × n` principal submatrix $L_n$ of $K$ have equal determinants. -/
theorem det_trailingKacSubmatrix_eq_leading {R : Type*} [CommRing R] (n : ℕ) :
    (trailingKacSubmatrix R n).det = (leadingKacSubmatrix R n n).det := by
  rw [← reindex_revPerm_leadingKacSubmatrix, det_reindex_self]

/-- Over any commutative ring `R`, the trailing `n × n` principal submatrix $L$ and the leading
`n × n` principal submatrix $L_n$ of $K$ have equal characteristic polynomials. -/
@[simp]
theorem charpoly_trailingKacSubmatrix {R : Type*} [CommRing R] (n : ℕ) :
    (trailingKacSubmatrix R n).charpoly = (leadingKacSubmatrix R n n).charpoly := by
  rw [← reindex_revPerm_leadingKacSubmatrix, charpoly_reindex]

end Centrosymmetry

/-! ### 3. Laplace three-term characteristic-polynomial recurrences -/

section CharpolyRecurrence

open Polynomial

variable {R : Type*} [CommRing R]

/-- Characteristic polynomial of a `0 × 0` tridiagonal matrix. -/
theorem charpoly_tridiagonalMatrix_zero (a b c : ℕ → R) :
    (tridiagonalMatrix a b c 0).charpoly = 1 := charpoly_isEmpty

/-- Characteristic polynomial of a `1 × 1` tridiagonal matrix. -/
theorem charpoly_tridiagonalMatrix_one (a b c : ℕ → R) :
    (tridiagonalMatrix a b c 1).charpoly = X - C (b 0) := by
  rw [charpoly, det_fin_one, charmatrix_apply_eq, tridiagonalMatrix_apply]; simp

/-- **Three-term recurrence for tridiagonal characteristic polynomials.** Over any commutative ring
`R`, `(tridiagonalMatrix a b c (k + 2)).charpoly` equals
`(X - C (b (k + 1))) * (tridiagonalMatrix a b c (k + 1)).charpoly -
  C (a k * c k) * (tridiagonalMatrix a b c k).charpoly`. -/
theorem charpoly_tridiagonalMatrix_add_two (a b c : ℕ → R) (k : ℕ) :
    (tridiagonalMatrix a b c (k + 2)).charpoly =
      (X - C (b (k + 1))) * (tridiagonalMatrix a b c (k + 1)).charpoly -
        C (a k * c k) * (tridiagonalMatrix a b c k).charpoly := by
  have hcm : ∀ m, (tridiagonalMatrix a b c m).charmatrix =
      tridiagonalMatrix (fun i ↦ -C (a i)) (fun i ↦ X - C (b i)) (fun i ↦ -C (c i)) m := by
    intro m; ext i j : 1
    by_cases hij : i = j
    · subst hij; simp [Matrix.charmatrix, tridiagonalMatrix_apply]
    · have hval : (i : ℕ) ≠ (j : ℕ) := Fin.val_ne_of_ne hij
      rw [Matrix.charmatrix_apply_ne _ _ _ hij, tridiagonalMatrix_apply, tridiagonalMatrix_apply]
      split_ifs <;> simp_all
  simp only [Matrix.charpoly, hcm, det_tridiagonalMatrix_add_two, map_mul, neg_mul_neg]

/-- Base case `k = 0` for the characteristic polynomial of `Matrix.leadingKacSubmatrix`. -/
theorem charpoly_leadingKacSubmatrix_zero (n : ℕ) :
    (leadingKacSubmatrix R n 0).charpoly = 1 := charpoly_isEmpty

/-- Base case `k = 1` for the characteristic polynomial of `Matrix.leadingKacSubmatrix`. -/
@[simp]
theorem charpoly_leadingKacSubmatrix_one (n : ℕ) :
    (leadingKacSubmatrix R n 1).charpoly = X := by
  rw [leadingKacSubmatrix_def, charpoly_tridiagonalMatrix_one, map_zero, sub_zero]

/-- **Laplace three-term characteristic-polynomial recurrence for `Matrix.leadingKacSubmatrix`.** -/
theorem charpoly_leadingKacSubmatrix_add_two {n : ℕ} (k : ℕ) :
    (leadingKacSubmatrix R n (k + 2)).charpoly =
      X * (leadingKacSubmatrix R n (k + 1)).charpoly -
        C (((k + 1 : ℕ) : R) * ((n - k : ℕ) : R)) * (leadingKacSubmatrix R n k).charpoly := by
  rw [leadingKacSubmatrix_def, charpoly_tridiagonalMatrix_add_two, map_zero, sub_zero,
    ← leadingKacSubmatrix_def, ← leadingKacSubmatrix_def]

end CharpolyRecurrence

end Matrix

namespace Polynomial

/-! ### 4. Monomial basis of `Polynomial.degreeLE R n` -/

section MonomialBasis

/-- The standard monomial basis `{1, X, …, X^n}` of `Polynomial.degreeLE R n`, indexed by
`Fin (n + 1)` over any semiring `R`. -/
@[expose] noncomputable def monomialBasisDegreeLE (R : Type*) [Semiring R] (n : ℕ) :
    Module.Basis (Fin (n + 1)) R (Polynomial.degreeLE R n) :=
  Module.Basis.ofRepr
    (((LinearEquiv.ofEq _ _ degreeLT_succ_eq_degreeLE.symm).trans (degreeLTEquiv R (n + 1))).trans
      (Finsupp.linearEquivFunOnFinite R R (Fin (n + 1))).symm)

/-- Definitional equation for `Polynomial.monomialBasisDegreeLE`. -/
theorem monomialBasisDegreeLE_def (R : Type*) [Semiring R] (n : ℕ) :
    monomialBasisDegreeLE R n =
      Module.Basis.ofRepr
        (((LinearEquiv.ofEq _ _ degreeLT_succ_eq_degreeLE.symm).trans
            (degreeLTEquiv R (n + 1))).trans
          (Finsupp.linearEquivFunOnFinite R R (Fin (n + 1))).symm) := rfl

@[simp, grind =]
theorem monomialBasisDegreeLE_repr_apply {R : Type*} [Semiring R] {n : ℕ}
    (p : Polynomial.degreeLE R n) (i : Fin (n + 1)) :
    (monomialBasisDegreeLE R n).repr p i = (p : R[X]).coeff i := rfl

@[simp, grind =]
theorem coe_monomialBasisDegreeLE_apply {R : Type*} [Semiring R] {n : ℕ} (j : Fin (n + 1)) :
    ((monomialBasisDegreeLE R n j : Polynomial.degreeLE R n) : R[X]) = X ^ (j : ℕ) := by
  ext k
  by_cases hk : k < n + 1
  · let ik : Fin (n + 1) := ⟨k, hk⟩
    have hrepr := monomialBasisDegreeLE_repr_apply (monomialBasisDegreeLE R n j) ik
    rw [Module.Basis.repr_self, Finsupp.single_apply] at hrepr
    change ((monomialBasisDegreeLE R n j : Polynomial.degreeLE R n) : R[X]).coeff ik = _
    rw [← hrepr, coeff_X_pow]; simp [ik, Fin.ext_iff, eq_comm]
  · have hdeg := mem_degreeLE.mp (monomialBasisDegreeLE R n j).property
    have hlt : (n : WithBot ℕ) < (k : WithBot ℕ) := Nat.cast_lt.mpr (by omega)
    have hcoeff0 : ((monomialBasisDegreeLE R n j : Polynomial.degreeLE R n) : R[X]).coeff k = 0 :=
      coeff_eq_zero_of_degree_lt (lt_of_le_of_lt hdeg hlt)
    have hne : k ≠ (j : ℕ) := by omega
    rw [hcoeff0, coeff_X_pow]; simp [hne]

end MonomialBasis

/-! ### 5. Kac differential operator, `degreeLE` invariance, and matrix representation -/

section KacDerivOp

/-- Mark Kac's first-order linear differential operator $D_n : R[X] \to_R R[X]$ defined by
$D_n(p) = n X p + (1 - X^2) p'$. -/
@[expose] noncomputable def kacDerivOp (R : Type*) [CommRing R] (n : ℕ) : R[X] →ₗ[R] R[X] where
  toFun p := C (n : R) * X * p + (1 - X ^ 2) * p.derivative
  map_add' p q := by rw [derivative_add]; ring
  map_smul' r p := by simp only [RingHom.id_apply, smul_eq_C_mul, derivative_C_mul]; ring

/-- Definitional equation for `Polynomial.kacDerivOp`. -/
theorem kacDerivOp_def (R : Type*) [CommRing R] (n : ℕ) :
    ⇑(kacDerivOp R n) = fun p : R[X] ↦ C (n : R) * X * p + (1 - X ^ 2) * p.derivative := rfl

@[simp, grind =]
theorem kacDerivOp_apply {R : Type*} [CommRing R] {n : ℕ} (p : R[X]) :
    kacDerivOp R n p = C (n : R) * X * p + (1 - X ^ 2) * p.derivative := rfl

/-- **Monomial action of `Polynomial.kacDerivOp`.** For every `k : ℕ`,
`kacDerivOp R n (X ^ k) = (if k = 0 then 0 else C (k : R) * X ^ (k - 1)) +
  C ((n : R) - (k : R)) * X ^ (k + 1)`. -/
theorem kacDerivOp_X_pow {R : Type*} [CommRing R] {n : ℕ} (k : ℕ) :
    kacDerivOp R n (X ^ k) =
      (if k = 0 then 0 else C (k : R) * X ^ (k - 1)) + C ((n : R) - (k : R)) * X ^ (k + 1) := by
  cases k with
  | zero => simp [kacDerivOp_apply]
  | succ m =>
    rw [kacDerivOp_apply, derivative_X_pow]
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one,
      map_sub, map_add, map_one]
    ring

private theorem C_mul_X_pow_mem_degreeLE {R : Type*} [Semiring R] {n k : ℕ} (a : R) (hk : k ≤ n) :
    C a * X ^ k ∈ Polynomial.degreeLE R n := by
  rw [C_mul_X_pow_eq_monomial, mem_degreeLE]
  exact (degree_monomial_le k a).trans (WithBot.coe_le_coe.mpr hk)

/-- **Invariance of `Polynomial.degreeLE R n` under `Polynomial.kacDerivOp`.** -/
theorem kacDerivOp_mem_degreeLE {R : Type*} [CommRing R] {n : ℕ} {p : R[X]}
    (hp : p ∈ Polynomial.degreeLE R n) : kacDerivOp R n p ∈ Polynomial.degreeLE R n := by
  have hp' : p ∈ degreeLT R (n + 1) := by rwa [degreeLT_succ_eq_degreeLE]
  have hsum : (∑ i : Fin (n + 1), C (p.coeff i) * X ^ (i : ℕ)) = p := by
    simpa [C_mul_X_pow_eq_monomial] using p.sum_fin (monomial ·) (by simp) (mem_degreeLT.mp hp')
  rw [← hsum, map_sum]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  rw [← smul_eq_C_mul (p.coeff i), map_smul]
  refine Submodule.smul_mem _ _ ?_
  rw [kacDerivOp_X_pow]
  refine Submodule.add_mem _ ?_ ?_
  · split_ifs
    · exact Submodule.zero_mem _
    · exact C_mul_X_pow_mem_degreeLE _ (by omega)
  · by_cases hin : (i : ℕ) = n
    · simp [hin]
    · exact C_mul_X_pow_mem_degreeLE _ (by omega)

/-- The restriction of `Polynomial.kacDerivOp R n` to an `R`-linear endomorphism of
`Polynomial.degreeLE R n`. -/
@[expose] noncomputable def kacDerivEnd (R : Type*) [CommRing R] (n : ℕ) :
    Module.End R (Polynomial.degreeLE R n) :=
  (kacDerivOp R n).restrict fun _ hp ↦ kacDerivOp_mem_degreeLE hp

/-- Definitional equation for `Polynomial.kacDerivEnd`. -/
theorem kacDerivEnd_def (R : Type*) [CommRing R] (n : ℕ) :
    kacDerivEnd R n = (kacDerivOp R n).restrict fun _ hp ↦ kacDerivOp_mem_degreeLE hp := rfl

@[simp, grind =]
theorem coe_kacDerivEnd_apply {R : Type*} [CommRing R] {n : ℕ} (p : Polynomial.degreeLE R n) :
    ((kacDerivEnd R n p : Polynomial.degreeLE R n) : R[X]) = kacDerivOp R n p := rfl

/-- **Matrix representation of `Polynomial.kacDerivEnd`.** Over any commutative ring `R`, the matrix
of `kacDerivEnd R n` in `monomialBasisDegreeLE R n` equals `Matrix.kacMatrix R n`. -/
theorem toMatrix_kacDerivEnd_monomialBasisDegreeLE (R : Type*) [CommRing R] (n : ℕ) :
    LinearMap.toMatrix (monomialBasisDegreeLE R n) (monomialBasisDegreeLE R n) (kacDerivEnd R n) =
      Matrix.kacMatrix R n := by
  ext i j
  rw [LinearMap.toMatrix_apply, monomialBasisDegreeLE_repr_apply, coe_kacDerivEnd_apply,
    coe_monomialBasisDegreeLE_apply, kacDerivOp_X_pow, coeff_add, Matrix.kacMatrix_apply]
  have hjle : (j : ℕ) ≤ n := Nat.le_of_lt_succ j.isLt
  have h1 : (if (j : ℕ) = 0 then (0 : R[X]) else C ((j : ℕ) : R) * X ^ ((j : ℕ) - 1)).coeff i =
      if (i : ℕ) + 1 = j then (((i : ℕ) + 1 : ℕ) : R) else 0 := by
    by_cases hj0 : (j : ℕ) = 0
    · simp [hj0]
    · simp only [hj0, ↓reduceIte, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
      split_ifs <;> first | rfl | (exfalso; omega) | (congr 1; omega)
  have h2 : (C ((n : R) - ((j : ℕ) : R)) * X ^ ((j : ℕ) + 1)).coeff i =
      if (i : ℕ) = (j : ℕ) + 1 then ((n - (j : ℕ) : ℕ) : R) else 0 := by
    rw [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero, Nat.cast_sub hjle]
  rw [h1, h2]; split_ifs <;> first | omega | simp

end KacDerivOp

/-! ### 6. Kac eigenpolynomials, eigenvalue equation, and three-term coefficient recurrence -/

section KacEigenPoly

/-- The `m`-th Kac eigenpolynomial $P_m(X) = (1 - X)^m (1 + X)^{n - m}$ over a commutative ring `R`.
-/
@[expose] noncomputable def kacEigenPoly (R : Type*) [CommRing R] (n m : ℕ) : R[X] :=
  (1 - X) ^ m * (1 + X) ^ (n - m)

/-- Definitional equation for `Polynomial.kacEigenPoly`. -/
theorem kacEigenPoly_def (R : Type*) [CommRing R] (n m : ℕ) :
    kacEigenPoly R n m = (1 - X) ^ m * (1 + X) ^ (n - m) := rfl

/-- Ring-homomorphism naturality of `Polynomial.kacEigenPoly` under `Polynomial.map`. -/
@[simp, grind =]
theorem map_kacEigenPoly {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (n m : ℕ) :
    (kacEigenPoly R n m).map f = kacEigenPoly S n m := by simp [kacEigenPoly_def]

/-- Whenever `m ≤ n`, `kacEigenPoly R n m` lies in `Polynomial.degreeLE R n`. -/
theorem kacEigenPoly_mem_degreeLE {R : Type*} [CommRing R] {n m : ℕ} (hm : m ≤ n) :
    kacEigenPoly R n m ∈ Polynomial.degreeLE R n := by
  rw [mem_degreeLE, kacEigenPoly_def]
  have hd1 : (1 - X : R[X]).degree ≤ 1 :=
    (degree_sub_le 1 X).trans (max_le (degree_one_le.trans (by decide)) degree_X_le)
  have hd2 : (1 + X : R[X]).degree ≤ 1 :=
    (degree_add_le 1 X).trans (max_le (degree_one_le.trans (by decide)) degree_X_le)
  have hp1 : ((1 - X : R[X]) ^ m).degree ≤ m :=
    (degree_pow_le _ m).trans (by simpa using nsmul_le_nsmul_right hd1 m)
  have hp2 : ((1 + X : R[X]) ^ (n - m)).degree ≤ (n - m : ℕ) :=
    (degree_pow_le _ (n - m)).trans (by simpa using nsmul_le_nsmul_right hd2 (n - m))
  refine (degree_mul_le _ _).trans ((add_le_add hp1 hp2).trans ?_)
  exact_mod_cast (Nat.add_sub_of_le hm).le

private theorem one_sub_X_mul_derivative_pow {R : Type*} [CommRing R] (m : ℕ) :
    (1 - X : R[X]) * ((1 - X : R[X]) ^ m).derivative = -C (m : R) * (1 - X) ^ m := by
  cases m with
  | zero => simp
  | succ k =>
    rw [derivative_pow, Nat.add_sub_cancel, derivative_sub, derivative_one, derivative_X, zero_sub]
    simp only [Nat.cast_add, Nat.cast_one, pow_succ]; ring

private theorem one_add_X_mul_derivative_pow {R : Type*} [CommRing R] (r : ℕ) :
    (1 + X : R[X]) * ((1 + X : R[X]) ^ r).derivative = C (r : R) * (1 + X) ^ r := by
  cases r with
  | zero => simp
  | succ k =>
    rw [derivative_pow, Nat.add_sub_cancel, derivative_add, derivative_one, derivative_X, zero_add]
    simp only [Nat.cast_add, Nat.cast_one, pow_succ]; ring

/-- **Eigenpolynomial identity for `Polynomial.kacDerivOp`.** For `m ≤ n`,
`kacDerivOp R n (kacEigenPoly R n m) = ((n : R) - 2 * (m : R)) • kacEigenPoly R n m`. -/
theorem kacDerivOp_kacEigenPoly {R : Type*} [CommRing R] {n m : ℕ} (hm : m ≤ n) :
    kacDerivOp R n (kacEigenPoly R n m) = ((n : R) - 2 * (m : R)) • kacEigenPoly R n m := by
  rw [kacDerivOp_apply, kacEigenPoly_def, derivative_mul, smul_eq_C_mul]
  set u : R[X] := 1 - X
  set v : R[X] := 1 + X
  have h1X2 : (1 - X ^ 2 : R[X]) = u * v := by simp [u, v]; ring
  have hderiv : (1 - X ^ 2 : R[X]) *
      ((u ^ m).derivative * v ^ (n - m) + u ^ m * (v ^ (n - m)).derivative) =
      (-C (m : R) * v + C ((n - m : ℕ) : R) * u) * (u ^ m * v ^ (n - m)) := by
    calc
      (1 - X ^ 2 : R[X]) * ((u ^ m).derivative * v ^ (n - m) + u ^ m * (v ^ (n - m)).derivative)
        = (u * (u ^ m).derivative) * (v * v ^ (n - m)) +
            (u * u ^ m) * (v * (v ^ (n - m)).derivative) := by rw [h1X2]; ring
      _ = (-C (m : R) * u ^ m) * (v * v ^ (n - m)) +
            (u * u ^ m) * (C ((n - m : ℕ) : R) * v ^ (n - m)) := by
          rw [one_sub_X_mul_derivative_pow, one_add_X_mul_derivative_pow]
      _ = (-C (m : R) * v + C ((n - m : ℕ) : R) * u) * (u ^ m * v ^ (n - m)) := by ring
  simp only [hderiv, Nat.cast_sub hm, map_sub, map_mul, map_ofNat, u, v]
  ring

/-- Restricted eigenvector equation for `kacDerivEnd R n` on `Polynomial.degreeLE R n`. -/
theorem kacDerivEnd_kacEigenPoly {R : Type*} [CommRing R] {n m : ℕ} (hm : m ≤ n) :
    kacDerivEnd R n ⟨kacEigenPoly R n m, kacEigenPoly_mem_degreeLE hm⟩ =
      ((n : R) - 2 * (m : R)) • ⟨kacEigenPoly R n m, kacEigenPoly_mem_degreeLE hm⟩ :=
  Subtype.ext (kacDerivOp_kacEigenPoly hm)

/-- **Three-term recurrence for coefficients of `Polynomial.kacEigenPoly`.** Whenever `k ≤ n` and
`m ≤ n`, `(k + 1) c_{k + 1} + (n - k + 1) c_{k - 1} = (n - 2 m) c_k` (with the `c_{k - 1}` term
omitted at `k = 0`). -/
theorem coeff_kacEigenPoly_rec {R : Type*} [CommRing R] {n m k : ℕ} (hk : k ≤ n) (hm : m ≤ n) :
    ((k + 1 : R) * (kacEigenPoly R n m).coeff (k + 1)) +
        (if k = 0 then 0 else ((n - k + 1 : ℕ) : R) * (kacEigenPoly R n m).coeff (k - 1)) =
      ((n : R) - 2 * (m : R)) * (kacEigenPoly R n m).coeff k := by
  have heq := congrArg (fun p : R[X] ↦ p.coeff k) (kacDerivOp_kacEigenPoly (R := R) hm)
  rw [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul] at heq
  rw [← heq, kacDerivOp_apply]
  set p := kacEigenPoly R n m
  have hsplit : C (n : R) * X * p + (1 - X ^ 2) * p.derivative =
      p.derivative + (C (n : R) * (X * p) - X ^ 2 * p.derivative) := by ring
  rw [hsplit, coeff_add, coeff_derivative, mul_comm (p.coeff (k + 1))]
  congr 1
  cases k with
  | zero => simp [pow_two, mul_assoc]
  | succ j =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, coeff_sub, coeff_C_mul,
      coeff_X_mul]
    cases j with
    | zero =>
      have hn : n - 1 + 1 = n := Nat.sub_add_cancel hk
      have hX2 : (X ^ 2 * p.derivative).coeff 1 = 0 := by
        rw [pow_two, mul_assoc, coeff_X_mul, coeff_X_mul_zero]
      rw [hX2, sub_zero, hn]
    | succ l =>
      have hsub1 : n - (l + 2) + 1 = n - (l + 1) := by omega
      have hle : l + 1 ≤ n := by omega
      have hX2 : (X ^ 2 * p.derivative).coeff (l + 2) = (((l + 1 : ℕ) : R) * p.coeff (l + 1)) := by
        rw [pow_two, mul_assoc, coeff_X_mul, coeff_X_mul, coeff_derivative, Nat.cast_add,
          Nat.cast_one, mul_comm]
      rw [hX2, hsub1, Nat.cast_sub hle]; ring

/-- Constant coefficient `(kacEigenPoly R n m).coeff 0 = 1`. -/
@[simp, grind =]
theorem coeff_kacEigenPoly_zero {R : Type*} [CommRing R] (n m : ℕ) :
    (kacEigenPoly R n m).coeff 0 = 1 := by
  rw [coeff_zero_eq_eval_zero, kacEigenPoly_def]; simp

/-- Linear coefficient `(kacEigenPoly R n m).coeff 1 = (n : R) - 2 * (m : R)` for `m ≤ n`. -/
theorem coeff_kacEigenPoly_one {R : Type*} [CommRing R] {n m : ℕ} (hm : m ≤ n) :
    (kacEigenPoly R n m).coeff 1 = (n : R) - 2 * (m : R) := by
  simpa using coeff_kacEigenPoly_rec (R := R) (k := 0) (Nat.zero_le n) hm

/-- Top coefficient `(kacEigenPoly R n m).coeff n = (-1 : R) ^ m` for `m ≤ n`. -/
theorem coeff_kacEigenPoly_self {R : Type*} [CommRing R] {n m : ℕ} (hm : m ≤ n) :
    (kacEigenPoly R n m).coeff n = (-1 : R) ^ m := by
  nontriviality R
  have h1 : (1 - X : R[X]) ^ m = C ((-1 : R) ^ m) * (X - C 1) ^ m := by
    rw [map_pow, map_neg, map_one, ← mul_pow]; congr 1; ring
  have h2 : (1 + X : R[X]) = X + C 1 := by simp [add_comm]
  set q : R[X] := (X - C (1 : R)) ^ m * (X + C 1) ^ (n - m)
  have hmon1 : ((X - C (1 : R)) ^ m).Monic := (monic_X_sub_C 1).pow m
  have hmon2 : ((X + C (1 : R)) ^ (n - m)).Monic := (monic_X_add_C 1).pow (n - m)
  have hmon : q.Monic := hmon1.mul hmon2
  have hdeg : q.natDegree = n := by
    rw [hmon1.natDegree_mul hmon2, (monic_X_sub_C 1).natDegree_pow,
      (monic_X_add_C 1).natDegree_pow, natDegree_X_sub_C, natDegree_X_add_C,
      mul_one, mul_one, Nat.add_sub_of_le hm]
  have hlead : q.coeff n = 1 := by rw [← hdeg, coeff_natDegree, hmon.leadingCoeff]
  rw [kacEigenPoly_def, h1, h2, mul_assoc, coeff_C_mul, hlead, mul_one]

end KacEigenPoly

/-! ### 7. Characteristic-zero and real eigenbasis of `Polynomial.degreeLE` -/

section Eigenbasis

/-- Over any nontrivial commutative ring `R`, `⟨kacEigenPoly R n m, _⟩` (`m ≤ n`) is an eigenvector
of `kacDerivEnd R n` with eigenvalue `(n : R) - 2 * (m : R)`. -/
theorem hasEigenvector_kacDerivEnd {R : Type*} [CommRing R] [Nontrivial R] {n m : ℕ}
    (hm : m ≤ n) :
    (kacDerivEnd R n).HasEigenvector ((n : R) - 2 * (m : R))
      ⟨kacEigenPoly R n m, kacEigenPoly_mem_degreeLE hm⟩ := by
  refine ⟨Module.End.mem_eigenspace_iff.mpr (kacDerivEnd_kacEigenPoly hm), fun hzero ↦ ?_⟩
  have hc0 : (kacEigenPoly R n m).coeff 0 = 0 := by
    simpa using congrArg (fun q : Polynomial.degreeLE R n ↦ (q : R[X]).coeff 0) hzero
  rw [coeff_kacEigenPoly_zero] at hc0
  exact one_ne_zero hc0

/-- Over any characteristic-zero field `K`, `{⟨kacEigenPoly K n m, _⟩}_{m : Fin (n + 1)}` is
`K`-linearly independent in `Polynomial.degreeLE K n`. -/
theorem linearIndependent_kacEigenPoly (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    LinearIndependent K
      (fun m : Fin (n + 1) ↦
        (⟨kacEigenPoly K n m, kacEigenPoly_mem_degreeLE (Nat.le_of_lt_succ m.isLt)⟩ :
          Polynomial.degreeLE K n)) := by
  refine (kacDerivEnd K n).eigenvectors_linearIndependent'
    (fun m : Fin (n + 1) ↦ (n : K) - 2 * (m : K)) (fun m₁ m₂ heq ↦ ?_) _
    (fun m ↦ hasEigenvector_kacDerivEnd (Nat.le_of_lt_succ m.isLt))
  have h2 : (2 : K) * (m₁ : K) = (2 : K) * (m₂ : K) := sub_right_inj.mp heq
  exact Fin.ext (Nat.cast_injective (mul_left_cancel₀ two_ne_zero h2))

/-- Over any characteristic-zero field `K`, `{⟨kacEigenPoly K n m, _⟩}_{m : Fin (n + 1)}` spans
`Polynomial.degreeLE K n`. -/
theorem span_kacEigenPoly_eq_top (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    Submodule.span K
      (Set.range fun m : Fin (n + 1) ↦
        (⟨kacEigenPoly K n m, kacEigenPoly_mem_degreeLE (Nat.le_of_lt_succ m.isLt)⟩ :
          Polynomial.degreeLE K n)) = ⊤ := by
  have : FiniteDimensional K (Polynomial.degreeLE K n) :=
    Module.Finite.of_basis (monomialBasisDegreeLE K n)
  have hcard : Fintype.card (Fin (n + 1)) = Module.finrank K (Polynomial.degreeLE K n) := by
    rw [Module.finrank_eq_card_basis (monomialBasisDegreeLE K n)]
  exact (linearIndependent_kacEigenPoly K n).span_eq_top_of_card_eq_finrank hcard

/-- The eigenbasis `{⟨kacEigenPoly K n m, _⟩}_{m : Fin (n + 1)}` of `Polynomial.degreeLE K n` over
any characteristic-zero field `K` (in particular `K = ℝ`). -/
@[expose] noncomputable def kacEigenBasis (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    Module.Basis (Fin (n + 1)) K (Polynomial.degreeLE K n) :=
  Module.Basis.mk (linearIndependent_kacEigenPoly K n) (span_kacEigenPoly_eq_top K n).ge

/-- Definitional equation for `Polynomial.kacEigenBasis`. -/
theorem kacEigenBasis_def (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    kacEigenBasis K n =
      Module.Basis.mk (linearIndependent_kacEigenPoly K n) (span_kacEigenPoly_eq_top K n).ge := rfl

@[simp, grind =]
theorem coe_kacEigenBasis_apply {K : Type*} [Field K] [CharZero K] {n : ℕ} (m : Fin (n + 1)) :
    ((kacEigenBasis K n m : Polynomial.degreeLE K n) : K[X]) = kacEigenPoly K n m := by
  rw [kacEigenBasis_def, Module.Basis.coe_mk]

/-- Every element of `kacEigenBasis K n` is an eigenvector of `kacDerivEnd K n` with eigenvalue
`(n : K) - 2 * (m : K)`. -/
theorem hasEigenvector_kacEigenBasis {K : Type*} [Field K] [CharZero K] {n : ℕ}
    (m : Fin (n + 1)) :
    (kacDerivEnd K n).HasEigenvector ((n : K) - 2 * (m : K)) (kacEigenBasis K n m) := by
  rw [kacEigenBasis_def, Module.Basis.coe_mk]
  exact hasEigenvector_kacDerivEnd (Nat.le_of_lt_succ m.isLt)

/-- Over `ℝ`, `{kacEigenBasis ℝ n m}_{m : Fin (n + 1)}` is a `Module.Basis` of
`Polynomial.degreeLE ℝ n` consisting of eigenvectors of `kacDerivEnd ℝ n` with eigenvalues
`(n : ℝ) - 2 * (m : ℝ)`. -/
theorem hasEigenvector_kacEigenBasis_real {n : ℕ} (m : Fin (n + 1)) :
    (kacDerivEnd ℝ n).HasEigenvector ((n : ℝ) - 2 * (m : ℝ)) (kacEigenBasis ℝ n m) :=
  hasEigenvector_kacEigenBasis m

/-- In `kacEigenBasis K n`, `kacDerivEnd K n` has matrix `diag(n, n - 2, …, -n)`. -/
theorem toMatrix_kacDerivEnd_kacEigenBasis (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    LinearMap.toMatrix (kacEigenBasis K n) (kacEigenBasis K n) (kacDerivEnd K n) =
      Matrix.diagonal (fun m : Fin (n + 1) ↦ (n : K) - 2 * (m : K)) := by
  ext i j
  rw [LinearMap.toMatrix_apply,
    Module.End.mem_eigenspace_iff.mp (hasEigenvector_kacEigenBasis j).1]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

/-- Over `ℝ`, the matrix of `kacDerivEnd ℝ n` in `kacEigenBasis ℝ n` is
`Matrix.diagonal (fun m : Fin (n + 1) ↦ (n : ℝ) - 2 * (m : ℝ))`. -/
theorem toMatrix_kacDerivEnd_kacEigenBasis_real (n : ℕ) :
    LinearMap.toMatrix (kacEigenBasis ℝ n) (kacEigenBasis ℝ n) (kacDerivEnd ℝ n) =
      Matrix.diagonal (fun m : Fin (n + 1) ↦ (n : ℝ) - 2 * (m : ℝ)) :=
  toMatrix_kacDerivEnd_kacEigenBasis ℝ n

end Eigenbasis

end Polynomial

namespace Matrix

/-! ### 8. Universal characteristic polynomial of `kacMatrix` and witnesses -/

section CharpolyAndWitnesses

open Polynomial

private theorem charpoly_kacMatrix_real (n : ℕ) :
    (kacMatrix ℝ n).charpoly = ∏ m : Fin (n + 1), (X - C ((n : ℝ) - 2 * (m : ℝ))) := by
  have : Module.Free ℝ (Polynomial.degreeLE ℝ n) :=
    Module.Free.of_basis (Polynomial.monomialBasisDegreeLE ℝ n)
  have : Module.Finite ℝ (Polynomial.degreeLE ℝ n) :=
    Module.Finite.of_basis (Polynomial.monomialBasisDegreeLE ℝ n)
  rw [← Polynomial.toMatrix_kacDerivEnd_monomialBasisDegreeLE ℝ n, LinearMap.charpoly_toMatrix,
    ← LinearMap.charpoly_toMatrix (Polynomial.kacDerivEnd ℝ n) (Polynomial.kacEigenBasis ℝ n),
    Polynomial.toMatrix_kacDerivEnd_kacEigenBasis_real, Matrix.charpoly_diagonal]

private theorem charpoly_kacMatrix_int (n : ℕ) :
    (kacMatrix ℤ n).charpoly = ∏ m : Fin (n + 1), (X - C ((n : ℤ) - 2 * (m : ℤ))) := by
  refine Polynomial.map_injective (Int.castRingHom ℝ) Int.cast_injective ?_
  rw [← Matrix.charpoly_map, map_kacMatrix, charpoly_kacMatrix_real, Polynomial.map_prod]
  refine Finset.prod_congr rfl fun m _ ↦ ?_
  rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
  congr 2; simp

/-- **Universal characteristic polynomial of `Matrix.kacMatrix`.** Over every commutative ring `R`,
`(kacMatrix R n).charpoly = ∏ m : Fin (n + 1), (X - C ((n : R) - 2 * (m : R)))`. -/
theorem charpoly_kacMatrix {R : Type*} [CommRing R] (n : ℕ) :
    (kacMatrix R n).charpoly = ∏ m : Fin (n + 1), (X - C ((n : R) - 2 * (m : R))) := by
  rw [← map_kacMatrix (Int.castRingHom R) n, Matrix.charpoly_map, charpoly_kacMatrix_int,
    Polynomial.map_prod]
  refine Finset.prod_congr rfl fun m _ ↦ ?_
  rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
  congr 2; simp

/-- **Universal characteristic polynomial of `Matrix.kacMatrixTranspose`.** Over every commutative
ring `R`,
`(kacMatrixTranspose R n).charpoly = ∏ m : Fin (n + 1), (X - C ((n : R) - 2 * (m : R)))`. -/
theorem charpoly_kacMatrixTranspose {R : Type*} [CommRing R] (n : ℕ) :
    (kacMatrixTranspose R n).charpoly = ∏ m : Fin (n + 1), (X - C ((n : R) - 2 * (m : R))) := by
  rw [← transpose_kacMatrix, charpoly_transpose, charpoly_kacMatrix]

/-- **Positive integer witness (`n = 2`).** For `n = 2` over `ℤ`, the `3 × 3` Kac matrix has
characteristic polynomial `X ^ 3 - 4 * X`, trailing and leading `2 × 2` determinants equal to `-2`,
and explicit eigenpolynomial `kacEigenPoly ℤ 2 1 = 1 - X ^ 2` in the kernel of `kacDerivOp ℤ 2`. -/
theorem kacMatrix_two_int_witness :
    (kacMatrix ℤ 2).charpoly = X ^ 3 - 4 * X ∧
      (trailingKacSubmatrix ℤ 2).det = -2 ∧
      (leadingKacSubmatrix ℤ 2 2).det = -2 ∧
      kacDerivOp ℤ 2 (kacEigenPoly ℤ 2 1) = 0 := by
  have hchar : (kacMatrix ℤ 2).charpoly = X ^ 3 - 4 * X := by
    rw [charpoly_kacMatrix, Fin.prod_univ_three]
    simp only [Nat.cast_ofNat, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero,
      Nat.cast_one, map_sub, map_mul, map_ofNat, map_zero, map_one]
    ring
  have hlead : (leadingKacSubmatrix ℤ 2 2).det = -2 := by
    rw [leadingKacSubmatrix_def, det_tridiagonalMatrix_add_two, det_tridiagonalMatrix_one,
      det_tridiagonalMatrix_zero]
    norm_num
  refine ⟨hchar, ?_, hlead, ?_⟩
  · rw [det_trailingKacSubmatrix_eq_leading, hlead]
  · simpa using kacDerivOp_kacEigenPoly (R := ℤ) (n := 2) (m := 1) (by decide)

/-- **Sharpness of `m ≤ n` in `Polynomial.kacDerivOp_kacEigenPoly` and
`Polynomial.coeff_kacEigenPoly_self`.** At `n = 0, m = 1` over `ℤ`, `kacEigenPoly ℤ 0 1 = 1 - X`
lies outside `Polynomial.degreeLE ℤ 0`, fails the eigenvalue identity
`kacDerivOp ℤ 0 (kacEigenPoly ℤ 0 1) = ((0 : ℤ) - 2 * (1 : ℤ)) • kacEigenPoly ℤ 0 1`, and has
`0`-th coefficient `1 ≠ (-1 : ℤ) ^ 1`. -/
theorem kacDerivOp_kacEigenPoly_zero_one_ne :
    kacEigenPoly ℤ 0 1 ∉ Polynomial.degreeLE ℤ 0 ∧
      kacDerivOp ℤ 0 (kacEigenPoly ℤ 0 1) ≠
        ((0 : ℤ) - 2 * (1 : ℤ)) • kacEigenPoly ℤ 0 1 ∧
      (kacEigenPoly ℤ 0 1).coeff 0 ≠ (-1 : ℤ) ^ 1 := by
  refine ⟨fun hmem ↦ ?_, fun heq ↦ ?_, ?_⟩
  · have hc1 : (kacEigenPoly ℤ 0 1).coeff 1 = 0 :=
      coeff_eq_zero_of_degree_lt (lt_of_le_of_lt (mem_degreeLE.mp hmem) (by decide))
    rw [kacEigenPoly_def] at hc1; simp [coeff_one] at hc1
  · have hc0 := congrArg (fun p : ℤ[X] ↦ p.coeff 0) heq
    rw [kacDerivOp_apply, kacEigenPoly_def] at hc0; simp at hc0
  · rw [coeff_kacEigenPoly_zero]; decide

end CharpolyAndWitnesses

end Matrix
