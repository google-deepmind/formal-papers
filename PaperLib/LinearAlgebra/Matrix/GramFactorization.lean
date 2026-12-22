/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LinearAlgebra.Matrix.DiagDominant
public import Mathlib.LinearAlgebra.UnitaryGroup

import Mathlib.Analysis.Matrix.Order
import TauCeti.Analysis.Matrix.GramFactorization.Uniqueness

/-!
# Gram Unitary Equivalence, Positive-Semidefinite Square-Root Rigidity, and Diagonal Dominance

This module develops uniqueness and equivalence results for matrix Gram factorizations
$A A^{\mathrm{H}}$ and $A^{\mathrm{H}} A$ over `RCLike` fields (`ℝ` and `ℂ`), culminating in unique
recovery of diagonally dominant Hermitian and real symmetric matrices from their Gramians:

1. **Row and column Gram unitary/orthogonal equivalence**: two rectangular matrices
   $A, B \in M_{m \times n}(\mathbb{k})$ satisfy $A A^{\mathrm{H}} = B B^{\mathrm{H}}$ if and only
   if $B = A U$ for a unitary matrix $U \in \mathrm{U}(n, \mathbb{k})$
   (`Matrix.mul_conjTranspose_self_eq_iff_exists_mul_unitary`), with real orthogonal counterparts
   `Matrix.mul_transpose_self_eq_iff_exists_mul_orthogonal` and
   `Matrix.transpose_mul_self_eq_iff_exists_orthogonal_mul`.
2. **Positive-semidefinite square-root rigidity**: two positive-semidefinite matrices with equal
   squares ($A^2 = B^2$, or $A A = B B$), equal row Gramians
   ($A A^{\mathrm{H}} = B B^{\mathrm{H}}$), or equal column Gramians
   ($A^{\mathrm{H}} A = B^{\mathrm{H}} B$) are equal, via the continuous functional calculus
   (`Matrix.PosSemidef.eq_of_mul_self_eq`, `Matrix.PosSemidef.eq_of_sq_eq`,
   `Matrix.PosSemidef.eq_of_mul_conjTranspose_self_eq`, and real transpose forms).
3. **Diagonally dominant Hermitian and symmetric Gram rigidity**: any two weakly row diagonally
   dominant Hermitian matrices with nonnegative diagonal real parts and equal row (or column)
   Gramians are equal (`Matrix.eq_of_isRowDiagDominant_of_mul_conjTranspose_eq`), with real
   symmetric, entrywise nonnegative, and strict diagonal-dominance specializations.
4. **Sharpness witnesses on `Fin 2`**: explicit $2 \times 2$ real counterexamples showing that none
   of the symmetry, diagonal-nonnegativity, or diagonal-dominance hypotheses can be dropped.

## Main declarations

- `Matrix.mul_conjTranspose_self_eq_iff_exists_mul_unitary`,
  `Matrix.mul_transpose_self_eq_iff_exists_mul_orthogonal`,
  `Matrix.transpose_mul_self_eq_iff_exists_orthogonal_mul`.
- `Matrix.PosSemidef.eq_of_mul_self_eq`, `Matrix.PosSemidef.eq_of_sq_eq`,
  `Matrix.PosSemidef.eq_of_mul_conjTranspose_self_eq`,
  `Matrix.PosSemidef.eq_of_conjTranspose_mul_self_eq`,
  `Matrix.PosSemidef.eq_of_mul_transpose_self_eq`,
  `Matrix.PosSemidef.eq_of_transpose_mul_self_eq`.
- `Matrix.eq_of_isRowDiagDominant_of_mul_conjTranspose_eq`,
  `Matrix.eq_of_isRowDiagDominant_of_conjTranspose_mul_eq`,
  `Matrix.eq_of_isRowDiagDominant_of_isSymm_of_mul_transpose_eq`,
  `Matrix.eq_of_isStrictlyRowDiagDominant_of_isSymm_of_mul_transpose_eq`,
  `Matrix.eq_of_isRowDiagDominant_of_nonneg_of_mul_transpose_eq`,
  `Matrix.eq_of_isStrictlyRowDiagDominant_of_nonneg_of_mul_transpose_eq`.
- `Matrix.gramNonSymmWitnessAFinTwo`, `Matrix.gramNonSymmWitnessBFinTwo`,
  `Matrix.gramNonDiagDomWitnessAFinTwo`, `Matrix.gramNonDiagDomWitnessBFinTwo`,
  `Matrix.gram_rigidity_necessity_witnesses_fin_two`.

## References

* Jesse Friedbaum, Sudarshan Adiga, Ravi Tandon, *Fine-Grained Uncertainty Quantification via
  Collisions*, arXiv:2411.12127 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace Matrix

/-! ### Unitary and orthogonal equivalence of rectangular Gramians -/

section UnitaryEquiv

/-- **Row Gramian unitary equivalence**: two matrices `A B : Matrix m n 𝕜` over `[RCLike 𝕜]` have
equal row Gramians `A * Aᴴ = B * Bᴴ` if and only if `B = A * U` for some unitary matrix
`U : Matrix.unitaryGroup n 𝕜`. The row index type `m` need not be finite. -/
theorem mul_conjTranspose_self_eq_iff_exists_mul_unitary {𝕜 m n : Type*} [RCLike 𝕜] [Fintype n]
    [DecidableEq n] {A B : Matrix m n 𝕜} :
    A * Aᴴ = B * Bᴴ ↔ ∃ U : unitaryGroup n 𝕜, B = A * (U : Matrix n n 𝕜) := by
  have hconj : A * Aᴴ = B * Bᴴ ↔ (Aᴴ)ᴴ * Aᴴ = (Bᴴ)ᴴ * Bᴴ := by
    simp only [conjTranspose_conjTranspose]
  rw [hconj, TauCeti.conjTranspose_mul_self_eq_iff_exists_unitary_mul]
  constructor
  · rintro ⟨U, hU⟩
    refine ⟨U⁻¹, ?_⟩
    calc
      B = (Bᴴ)ᴴ := (conjTranspose_conjTranspose B).symm
      _ = ((U : Matrix n n 𝕜) * Aᴴ)ᴴ := by rw [hU]
      _ = A * ((U⁻¹ : unitaryGroup n 𝕜) : Matrix n n 𝕜) := by
        simp [conjTranspose_mul, star_eq_conjTranspose]
  · rintro ⟨U, rfl⟩
    refine ⟨U⁻¹, ?_⟩
    simp [conjTranspose_mul, star_eq_conjTranspose]

/-- **Row Gramian orthogonal equivalence**: two real matrices `A B : Matrix m n ℝ` have equal row
Gramians `A * Aᵀ = B * Bᵀ` if and only if `B = A * Q` for some orthogonal matrix
`Q : Matrix.orthogonalGroup n ℝ`. The row index type `m` need not be finite. -/
theorem mul_transpose_self_eq_iff_exists_mul_orthogonal {m n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix m n ℝ} :
    A * Aᵀ = B * Bᵀ ↔ ∃ Q : orthogonalGroup n ℝ, B = A * (Q : Matrix n n ℝ) := by
  have hreal : A * Aᵀ = B * Bᵀ ↔ A * Aᴴ = B * Bᴴ := by
    simp only [conjTranspose_eq_transpose_of_trivial]
  rw [hreal, mul_conjTranspose_self_eq_iff_exists_mul_unitary]

/-- **Column Gramian orthogonal equivalence**: two real matrices `A B : Matrix m n ℝ` have equal
column Gramians `Aᵀ * A = Bᵀ * B` if and only if `B = Q * A` for some orthogonal matrix
`Q : Matrix.orthogonalGroup m ℝ`. The column index type `n` need not be finite. -/
theorem transpose_mul_self_eq_iff_exists_orthogonal_mul {m n : Type*} [Fintype m] [DecidableEq m]
    {A B : Matrix m n ℝ} :
    Aᵀ * A = Bᵀ * B ↔ ∃ Q : orthogonalGroup m ℝ, B = (Q : Matrix m m ℝ) * A := by
  have hreal : Aᵀ * A = Bᵀ * B ↔ Aᴴ * A = Bᴴ * B := by
    simp only [conjTranspose_eq_transpose_of_trivial]
  rw [hreal, TauCeti.conjTranspose_mul_self_eq_iff_exists_unitary_mul]

end UnitaryEquiv

/-! ### Positive-semidefinite square-root rigidity -/

section PosSemidefRigidity

open scoped MatrixOrder ComplexOrder

/-- **Positive-semidefinite square-root uniqueness (product form)**: two positive-semidefinite
matrices `A, B : Matrix n n 𝕜` over `[RCLike 𝕜]` satisfying `A * A = B * B` are equal. -/
theorem PosSemidef.eq_of_mul_self_eq {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] {A B : Matrix n n 𝕜}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (h : A * A = B * B) : A = B := by
  classical
  exact (CFC.mul_self_eq_mul_self_iff A B hA.nonneg hB.nonneg).mp h

/-- **Positive-semidefinite square-root uniqueness (`sq` form)**: two positive-semidefinite
matrices `A, B : Matrix n n 𝕜` over `[RCLike 𝕜]` satisfying `A ^ 2 = B ^ 2` are equal. -/
theorem PosSemidef.eq_of_sq_eq {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {A B : Matrix n n 𝕜} (hA : A.PosSemidef) (hB : B.PosSemidef) (h : A ^ 2 = B ^ 2) : A = B := by
  simp only [sq] at h
  exact hA.eq_of_mul_self_eq hB h

/-- **Positive-semidefinite row-Gramian rigidity**: two positive-semidefinite matrices
`A, B : Matrix n n 𝕜` over `[RCLike 𝕜]` with `A * Aᴴ = B * Bᴴ` are equal. -/
theorem PosSemidef.eq_of_mul_conjTranspose_self_eq {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]
    {A B : Matrix n n 𝕜} (hA : A.PosSemidef) (hB : B.PosSemidef) (h : A * Aᴴ = B * Bᴴ) :
    A = B := by
  rw [hA.isHermitian.eq, hB.isHermitian.eq] at h
  exact hA.eq_of_mul_self_eq hB h

/-- **Positive-semidefinite column-Gramian rigidity**: two positive-semidefinite matrices
`A, B : Matrix n n 𝕜` over `[RCLike 𝕜]` with `Aᴴ * A = Bᴴ * B` are equal. -/
theorem PosSemidef.eq_of_conjTranspose_mul_self_eq {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]
    {A B : Matrix n n 𝕜} (hA : A.PosSemidef) (hB : B.PosSemidef) (h : Aᴴ * A = Bᴴ * B) :
    A = B := by
  rw [hA.isHermitian.eq, hB.isHermitian.eq] at h
  exact hA.eq_of_mul_self_eq hB h

/-- **Real positive-semidefinite row-Gramian rigidity**: two real positive-semidefinite matrices
`A, B : Matrix n n ℝ` with `A * Aᵀ = B * Bᵀ` are equal. -/
theorem PosSemidef.eq_of_mul_transpose_self_eq {n : Type*} [Fintype n] {A B : Matrix n n ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (h : A * Aᵀ = B * Bᵀ) : A = B := by
  have h' : A * Aᴴ = B * Bᴴ := by simpa only [conjTranspose_eq_transpose_of_trivial] using h
  exact hA.eq_of_mul_conjTranspose_self_eq hB h'

/-- **Real positive-semidefinite column-Gramian rigidity**: two real positive-semidefinite matrices
`A, B : Matrix n n ℝ` with `Aᵀ * A = Bᵀ * B` are equal. -/
theorem PosSemidef.eq_of_transpose_mul_self_eq {n : Type*} [Fintype n] {A B : Matrix n n ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (h : Aᵀ * A = Bᵀ * B) : A = B := by
  have h' : Aᴴ * A = Bᴴ * B := by simpa only [conjTranspose_eq_transpose_of_trivial] using h
  exact hA.eq_of_conjTranspose_mul_self_eq hB h'

end PosSemidefRigidity

/-! ### Diagonally dominant Hermitian and real symmetric Gram rigidity -/

section DiagDomRigidity

open scoped ComplexOrder

/-- **Diagonally dominant Hermitian row-Gramian rigidity**: any two weakly row diagonally dominant
Hermitian matrices over `[RCLike 𝕜]` with nonnegative diagonal real parts and equal row Gramians
`A * Aᴴ = B * Bᴴ` are equal. -/
theorem eq_of_isRowDiagDominant_of_mul_conjTranspose_eq {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]
    [DecidableEq n] {A B : Matrix n n 𝕜} (hA_herm : A.IsHermitian) (hB_herm : B.IsHermitian)
    (hA_diag : ∀ i, 0 ≤ RCLike.re (A i i)) (hB_diag : ∀ i, 0 ≤ RCLike.re (B i i))
    (hA_dom : A.IsRowDiagDominant) (hB_dom : B.IsRowDiagDominant) (hgram : A * Aᴴ = B * Bᴴ) :
    A = B :=
  (hA_herm.posSemidef_of_isRowDiagDominant hA_diag hA_dom).eq_of_mul_conjTranspose_self_eq
    (hB_herm.posSemidef_of_isRowDiagDominant hB_diag hB_dom) hgram

/-- **Diagonally dominant Hermitian column-Gramian rigidity**: any two weakly row diagonally
dominant Hermitian matrices over `[RCLike 𝕜]` with nonnegative diagonal real parts and equal column
Gramians `Aᴴ * A = Bᴴ * B` are equal. -/
theorem eq_of_isRowDiagDominant_of_conjTranspose_mul_eq {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]
    [DecidableEq n] {A B : Matrix n n 𝕜} (hA_herm : A.IsHermitian) (hB_herm : B.IsHermitian)
    (hA_diag : ∀ i, 0 ≤ RCLike.re (A i i)) (hB_diag : ∀ i, 0 ≤ RCLike.re (B i i))
    (hA_dom : A.IsRowDiagDominant) (hB_dom : B.IsRowDiagDominant) (hgram : Aᴴ * A = Bᴴ * B) :
    A = B :=
  (hA_herm.posSemidef_of_isRowDiagDominant hA_diag hA_dom).eq_of_conjTranspose_mul_self_eq
    (hB_herm.posSemidef_of_isRowDiagDominant hB_diag hB_dom) hgram

/-- **Diagonally dominant real symmetric row-Gramian rigidity (weak form)**: any two weakly row
diagonally dominant real symmetric matrices with nonnegative diagonal entries and equal row Gramians
`A * Aᵀ = B * Bᵀ` are equal. -/
theorem eq_of_isRowDiagDominant_of_isSymm_of_mul_transpose_eq {n : Type*} [Fintype n]
    [DecidableEq n] {A B : Matrix n n ℝ} (hA_symm : A.IsSymm) (hB_symm : B.IsSymm)
    (hA_diag : ∀ i, 0 ≤ A i i) (hB_diag : ∀ i, 0 ≤ B i i) (hA_dom : A.IsRowDiagDominant)
    (hB_dom : B.IsRowDiagDominant) (hgram : A * Aᵀ = B * Bᵀ) : A = B :=
  eq_of_isRowDiagDominant_of_mul_conjTranspose_eq
    (show A.IsHermitian by rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]; exact hA_symm)
    (show B.IsHermitian by rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]; exact hB_symm)
    (fun i ↦ by simpa using hA_diag i) (fun i ↦ by simpa using hB_diag i) hA_dom hB_dom
    (by simpa only [conjTranspose_eq_transpose_of_trivial] using hgram)

/-- **Diagonally dominant real symmetric row-Gramian rigidity (mixed strict/weak form)**: if `A`
is strictly row diagonally dominant and `B` is weakly row diagonally dominant, both are real
symmetric with nonnegative diagonal entries, and `A * Aᵀ = B * Bᵀ`, then `A = B`. -/
theorem eq_of_isStrictlyRowDiagDominant_of_isSymm_of_mul_transpose_eq {n : Type*} [Fintype n]
    [DecidableEq n] {A B : Matrix n n ℝ} (hA_symm : A.IsSymm) (hB_symm : B.IsSymm)
    (hA_diag : ∀ i, 0 ≤ A i i) (hB_diag : ∀ i, 0 ≤ B i i) (hA_dom : A.IsStrictlyRowDiagDominant)
    (hB_dom : B.IsRowDiagDominant) (hgram : A * Aᵀ = B * Bᵀ) : A = B :=
  eq_of_isRowDiagDominant_of_isSymm_of_mul_transpose_eq hA_symm hB_symm hA_diag hB_diag
    hA_dom.isRowDiagDominant hB_dom hgram

/-- **Nonnegative symmetric diagonally dominant row-Gramian rigidity (weak form)**: any two
entrywise nonnegative, symmetric, weakly row diagonally dominant real matrices with
`A * Aᵀ = B * Bᵀ` are equal. -/
theorem eq_of_isRowDiagDominant_of_nonneg_of_mul_transpose_eq {n : Type*} [Fintype n]
    [DecidableEq n] {A B : Matrix n n ℝ} (hA_symm : A.IsSymm) (hB_symm : B.IsSymm)
    (hA_nn : ∀ i j, 0 ≤ A i j) (hB_nn : ∀ i j, 0 ≤ B i j) (hA_dom : A.IsRowDiagDominant)
    (hB_dom : B.IsRowDiagDominant) (hgram : A * Aᵀ = B * Bᵀ) : A = B :=
  eq_of_isRowDiagDominant_of_isSymm_of_mul_transpose_eq hA_symm hB_symm
    (fun i ↦ hA_nn i i) (fun i ↦ hB_nn i i) hA_dom hB_dom hgram

/-- **Nonnegative symmetric diagonally dominant row-Gramian rigidity (strict/weak form)**: if `A`
is entrywise nonnegative, symmetric, and strictly row diagonally dominant, and `B` is entrywise
nonnegative, symmetric, and weakly row diagonally dominant with `A * Aᵀ = B * Bᵀ`, then `A = B`. -/
theorem eq_of_isStrictlyRowDiagDominant_of_nonneg_of_mul_transpose_eq {n : Type*} [Fintype n]
    [DecidableEq n] {A B : Matrix n n ℝ} (hA_symm : A.IsSymm) (hB_symm : B.IsSymm)
    (hA_nn : ∀ i j, 0 ≤ A i j) (hB_nn : ∀ i j, 0 ≤ B i j) (hA_dom : A.IsStrictlyRowDiagDominant)
    (hB_dom : B.IsRowDiagDominant) (hgram : A * Aᵀ = B * Bᵀ) : A = B :=
  eq_of_isRowDiagDominant_of_nonneg_of_mul_transpose_eq hA_symm hB_symm hA_nn hB_nn
    hA_dom.isRowDiagDominant hB_dom hgram

end DiagDomRigidity

/-! ### Non-vacuity and hypothesis-necessity witnesses on `Fin 2` -/

section Witnesses

/-- Symmetric, entrywise positive, strictly row diagonally dominant witness `![![8, 4], ![4, 10]]`
on `Fin 2`. -/
def gramNonSymmWitnessAFinTwo : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 8
    | 0, 1 => 4
    | 1, 0 => 4
    | 1, 1 => 10

theorem gramNonSymmWitnessAFinTwo_def :
    gramNonSymmWitnessAFinTwo =
      Matrix.of fun i j ↦ match i, j with
        | 0, 0 => 8
        | 0, 1 => 4
        | 1, 0 => 4
        | 1, 1 => 10 := by rfl

@[simp, grind =] theorem gramNonSymmWitnessAFinTwo_apply (i j : Fin 2) :
    gramNonSymmWitnessAFinTwo i j =
      (match i, j with | 0, 0 => 8 | 0, 1 => 4 | 1, 0 => 4 | 1, 1 => 10) := by rfl

/-- Non-symmetric, entrywise positive, strictly row diagonally dominant orthogonal rotation
`(1 / 13) * ![![116, 8], ![98, 100]]` of `gramNonSymmWitnessAFinTwo` sharing the same row
Gramian. -/
noncomputable def gramNonSymmWitnessBFinTwo : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 116 / 13
    | 0, 1 => 8 / 13
    | 1, 0 => 98 / 13
    | 1, 1 => 100 / 13

theorem gramNonSymmWitnessBFinTwo_def :
    gramNonSymmWitnessBFinTwo =
      Matrix.of fun i j ↦ match i, j with
        | 0, 0 => 116 / 13
        | 0, 1 => 8 / 13
        | 1, 0 => 98 / 13
        | 1, 1 => 100 / 13 := by rfl

@[simp, grind =] theorem gramNonSymmWitnessBFinTwo_apply (i j : Fin 2) :
    gramNonSymmWitnessBFinTwo i j =
      (match i, j with
        | 0, 0 => 116 / 13
        | 0, 1 => 8 / 13
        | 1, 0 => 98 / 13
        | 1, 1 => 100 / 13) := by rfl

/-- Symmetric, entrywise positive, strictly row diagonally dominant witness `![![2, 1], ![1, 2]]`
on `Fin 2`. -/
def gramNonDiagDomWitnessAFinTwo : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 2
    | 0, 1 => 1
    | 1, 0 => 1
    | 1, 1 => 2

theorem gramNonDiagDomWitnessAFinTwo_def :
    gramNonDiagDomWitnessAFinTwo =
      Matrix.of fun i j ↦ match i, j with
        | 0, 0 => 2
        | 0, 1 => 1
        | 1, 0 => 1
        | 1, 1 => 2 := by rfl

@[simp, grind =] theorem gramNonDiagDomWitnessAFinTwo_apply (i j : Fin 2) :
    gramNonDiagDomWitnessAFinTwo i j =
      (match i, j with | 0, 0 => 2 | 0, 1 => 1 | 1, 0 => 1 | 1, 1 => 2) := by rfl

/-- Symmetric, entrywise positive, non-diagonally-dominant witness `![![1, 2], ![2, 1]]` sharing
the same row Gramian as `gramNonDiagDomWitnessAFinTwo`. -/
def gramNonDiagDomWitnessBFinTwo : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1
    | 0, 1 => 2
    | 1, 0 => 2
    | 1, 1 => 1

theorem gramNonDiagDomWitnessBFinTwo_def :
    gramNonDiagDomWitnessBFinTwo =
      Matrix.of fun i j ↦ match i, j with
        | 0, 0 => 1
        | 0, 1 => 2
        | 1, 0 => 2
        | 1, 1 => 1 := by rfl

@[simp, grind =] theorem gramNonDiagDomWitnessBFinTwo_apply (i j : Fin 2) :
    gramNonDiagDomWitnessBFinTwo i j =
      (match i, j with | 0, 0 => 1 | 0, 1 => 2 | 1, 0 => 2 | 1, 1 => 1) := by rfl

/-- **Hypothesis-necessity witnesses on `Fin 2`**:
1. Dropping symmetry of the second factor fails: `gramNonSymmWitnessAFinTwo` (symmetric) and
   `gramNonSymmWitnessBFinTwo` (non-symmetric) are both entrywise nonnegative and strictly row
   diagonally dominant with equal row Gramians, yet are distinct.
2. Dropping diagonal nonnegativity fails: `1` and `-1` are both symmetric and strictly row
   diagonally dominant with equal row Gramians, yet are distinct.
3. Dropping diagonal dominance fails: `gramNonDiagDomWitnessAFinTwo` (strictly diagonally
   dominant) and `gramNonDiagDomWitnessBFinTwo` (not weakly diagonally dominant) are both symmetric
   and entrywise nonnegative with equal row Gramians, yet are distinct. -/
theorem gram_rigidity_necessity_witnesses_fin_two :
    (gramNonSymmWitnessAFinTwo.IsSymm ∧ (∀ i j, 0 ≤ gramNonSymmWitnessAFinTwo i j) ∧
        gramNonSymmWitnessAFinTwo.IsStrictlyRowDiagDominant ∧
        ¬ gramNonSymmWitnessBFinTwo.IsSymm ∧ (∀ i j, 0 ≤ gramNonSymmWitnessBFinTwo i j) ∧
        gramNonSymmWitnessBFinTwo.IsStrictlyRowDiagDominant ∧
        gramNonSymmWitnessAFinTwo * gramNonSymmWitnessAFinTwoᵀ =
          gramNonSymmWitnessBFinTwo * gramNonSymmWitnessBFinTwoᵀ ∧
        gramNonSymmWitnessAFinTwo ≠ gramNonSymmWitnessBFinTwo) ∧
      ((1 : Matrix (Fin 2) (Fin 2) ℝ).IsSymm ∧
        (1 : Matrix (Fin 2) (Fin 2) ℝ).IsStrictlyRowDiagDominant ∧
        (-1 : Matrix (Fin 2) (Fin 2) ℝ).IsSymm ∧
        (-1 : Matrix (Fin 2) (Fin 2) ℝ).IsStrictlyRowDiagDominant ∧
        (1 : Matrix (Fin 2) (Fin 2) ℝ) * (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ =
          (-1 : Matrix (Fin 2) (Fin 2) ℝ) * (-1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ ∧
        (1 : Matrix (Fin 2) (Fin 2) ℝ) ≠ -1) ∧
      (gramNonDiagDomWitnessAFinTwo.IsSymm ∧ (∀ i j, 0 ≤ gramNonDiagDomWitnessAFinTwo i j) ∧
        gramNonDiagDomWitnessAFinTwo.IsStrictlyRowDiagDominant ∧
        gramNonDiagDomWitnessBFinTwo.IsSymm ∧ (∀ i j, 0 ≤ gramNonDiagDomWitnessBFinTwo i j) ∧
        ¬ gramNonDiagDomWitnessBFinTwo.IsRowDiagDominant ∧
        gramNonDiagDomWitnessAFinTwo * gramNonDiagDomWitnessAFinTwoᵀ =
          gramNonDiagDomWitnessBFinTwo * gramNonDiagDomWitnessBFinTwoᵀ ∧
        gramNonDiagDomWitnessAFinTwo ≠ gramNonDiagDomWitnessBFinTwo) := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · ext i j; fin_cases i <;> fin_cases j <;> rfl
  · intro i j; fin_cases i <;> fin_cases j <;> norm_num
  · intro i; fin_cases i <;>
      simp [offDiagRowSum_def, Fin.sum_univ_two, Finset.erase_eq] <;> norm_num
  · intro h
    have h01 := congr_fun (congr_fun h 0) 1
    simp at h01
  · intro i j; fin_cases i <;> fin_cases j <;> norm_num
  · intro i; fin_cases i <;>
      simp [offDiagRowSum_def, Fin.sum_univ_two, Finset.erase_eq] <;> norm_num
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  · intro h; have h00 := congr_fun (congr_fun h 0) 0; simp at h00; norm_num at h00
  · exact isSymm_one
  · intro i; fin_cases i <;> simp [offDiagRowSum_def, Fin.sum_univ_two, Finset.erase_eq]
  · simp [IsSymm]
  · intro i; fin_cases i <;> simp [offDiagRowSum_def, Fin.sum_univ_two, Finset.erase_eq]
  · simp
  · intro h; have h00 := congr_fun (congr_fun h 0) 0; norm_num at h00
  · ext i j; fin_cases i <;> fin_cases j <;> rfl
  · intro i j; fin_cases i <;> fin_cases j <;> norm_num
  · intro i; fin_cases i <;>
      simp [offDiagRowSum_def, Fin.sum_univ_two, Finset.erase_eq]
  · ext i j; fin_cases i <;> fin_cases j <;> rfl
  · intro i j; fin_cases i <;> fin_cases j <;> norm_num
  · intro h
    have h0 := h 0
    simp [offDiagRowSum_def, Fin.sum_univ_two, Finset.erase_eq] at h0
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  · intro h; have h00 := congr_fun (congr_fun h 0) 0; simp at h00

end Witnesses

end Matrix
