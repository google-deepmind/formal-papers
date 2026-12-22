/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LinearAlgebra.JordanNormalForm.Basic
public import PaperLib.LinearAlgebra.Matrix.FundamentalSubspaces
public import PaperLib.LinearAlgebra.Matrix.NonnegCyclic
public import PaperLib.LinearAlgebra.Matrix.RealCayley
public import Mathlib.Algebra.Group.Idempotent
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.SesquilinearForm
public import Mathlib.Logic.Equiv.Fin.Rotate

import Mathlib.Tactic.TFAE

/-!
# Structural Matrix Predicates, Orthogonal Equivalence, and Nonsingularity

Universe-polymorphic algebraic and structural matrix predicates extending the canonical `Mathlib`
and `PaperLib` matrix libraries inside `namespace Matrix`, proved unconditionally under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Selection matrices** (`Matrix.IsSelectionMatrix`): diagonal `0`-`1` matrices, closure
   under transposition and idempotence, and row/column selection formulas under matrix
   multiplication.
2. **Skew-symmetric matrix extensions** (`Matrix.IsSkewSymm` from
   `PaperLib.LinearAlgebra.Matrix.RealCayley`): equivalence with `Matrix.IsSkewAdjoint 1 A`,
   characteristic-free diagonal and quadratic identities (`A i i + A i i = 0`,
   `2 * (x ⬝ᵥ A *ᵥ x) = 0`), and `Invertible (2 : R)` vanishing consequences.
3. **Projection and orthogonal projection matrices** (`Matrix.IsProjMatrix`,
   `Matrix.IsOrthProjMatrix`): idempotent and symmetric-idempotent matrices, idempotence of
   `1 - P`, and positive semidefiniteness of real orthogonal projections.
4. **One-sided inverses** (`Matrix.IsLeftInverseMatrix`, `Matrix.IsRightInverseMatrix`):
   injectivity/surjectivity of `Matrix.mulVec` and identification with `A⁻¹` for invertible
   square matrices.
5. **Orthogonal similarity and equivalence** (`Matrix.IsOrthogonallySimilar`,
   `Matrix.IsOrthogonallyEquivalent`): equivalence relation properties over `ℝ`, bridge to
   `Matrix.IsSimilar`, and preservation of determinant, trace, and characteristic polynomial.
6. **Permutation matrix extensions**: `{0, 1}` row/column-sum characterization over ordered
   rings, row/column slice formulas via `Matrix.submatrix`, and the `1`-based index sum identity.
7. **Core algebraic nonsingularity TFAE** (`Matrix.nonsingular_algebraic_tfae`): eleven-way
   equivalence over any field `K`.
8. **Concrete `Fin 2` and `Fin 3` witnesses and separations**.

## Main definitions

* `Matrix.IsSelectionMatrix`: diagonal `{0, 1}` selection matrix predicate.
* `Matrix.IsProjMatrix`, `Matrix.IsOrthProjMatrix`: idempotent and symmetric-idempotent
  projection matrix predicates.
* `Matrix.IsLeftInverseMatrix`, `Matrix.IsRightInverseMatrix`: one-sided matrix inverse
  predicates.
* `Matrix.IsOrthogonallySimilar`, `Matrix.IsOrthogonallyEquivalent`: orthogonal similarity and
  orthogonal equivalence over `ℝ`.
* `Matrix.nonSymmProjFinTwo`, `Matrix.skewFinTwo`, `Matrix.selectionFinThree`,
  `Matrix.orthProjFinTwo`: concrete `Fin 2` and `Fin 3` real matrix witnesses.

## Main results

* `Matrix.isSelectionMatrix_zero`, `Matrix.isSelectionMatrix_one`,
  `Matrix.isSelectionMatrix_transpose_iff`, `Matrix.IsSelectionMatrix.transpose`,
  `Matrix.IsSelectionMatrix.idempotent`, `Matrix.IsSelectionMatrix.isIdempotentElem`,
  `Matrix.diagonal_selection_mul`, `Matrix.mul_diagonal_selection`,
  `Matrix.IsSelectionMatrix.mul_apply`, `Matrix.IsSelectionMatrix.apply_mul`: basic API,
  idempotence, and row/column filtering for selection matrices.
* `Matrix.isSkewSymm_iff_isSkewAdjoint`, `Matrix.IsSkewSymm.diag_add_diag`,
  `Matrix.IsSkewSymm.diag_eq_zero_of_invertible`,
  `Matrix.IsSkewSymm.two_mul_dotProduct_mulVec_self`,
  `Matrix.IsSkewSymm.dotProduct_mulVec_self_of_invertible`: skew-adjointness and
  characteristic-free / `2`-invertible skew-symmetric identities.
* `Matrix.isProjMatrix_iff_isIdempotentElem`, `Matrix.IsProjMatrix.one_sub`,
  `Matrix.IsOrthProjMatrix.isProjMatrix`, `Matrix.IsOrthProjMatrix.one_sub`,
  `Matrix.IsOrthProjMatrix.posSemidef`: complement closure and real positive semidefiniteness
  of projections.
* `Matrix.IsLeftInverseMatrix.mulVec_injective`, `Matrix.IsLeftInverseMatrix.eq_inv_of_isUnit`,
  `Matrix.IsRightInverseMatrix.mulVec_surjective`, `Matrix.IsRightInverseMatrix.eq_inv_of_isUnit`:
  injectivity/surjectivity and uniqueness of one-sided inverses.
* `Matrix.IsOrthogonallySimilar.refl`, `Matrix.IsOrthogonallySimilar.symm`,
  `Matrix.IsOrthogonallySimilar.trans`, `Matrix.IsOrthogonallySimilar.isSimilar`,
  `Matrix.IsOrthogonallySimilar.det_eq`, `Matrix.IsOrthogonallySimilar.trace_eq`,
  `Matrix.IsOrthogonallySimilar.charpoly_eq`, `Matrix.IsOrthogonallyEquivalent.refl`,
  `Matrix.IsOrthogonallyEquivalent.symm`, `Matrix.IsOrthogonallyEquivalent.trans`: equivalence
  properties and similarity invariants.
* `Matrix.isPermutationMatrix_iff_binary_row_col_sum`, `Matrix.permMatrix_eq_rowSlice_one`,
  `Matrix.permMatrix_eq_colSlice_one`, `Matrix.permMatrix_mul_eq_rowSlice`,
  `Matrix.mul_permMatrix_eq_colSlice`, `Matrix.sum_perm_one_based`: binary row/column-sum
  characterization, submatrix slice identities, and `1`-based permutation index sum.
* `Matrix.nonsingular_algebraic_tfae`: eleven-way algebraic nonsingularity TFAE over a field.

## References

* R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2013,
  doi:10.1017/cbo9781139020411, ISBN 978-0-521-54823-6.
* G. H. Golub and C. F. Van Loan, *Matrix Computations*, 4th ed., Johns Hopkins University Press,
  2013, doi:10.56021/9781421407944.

## Tags

matrix, selection matrix, skew-symmetric, projection, orthogonal projection, orthogonal similarity,
permutation matrix, nonsingularity
-/

public section

open scoped Matrix

namespace Matrix

/-! ### 1. Selection matrices -/

section SelectionMatrix

variable {m n R : Type*}

/-- A square matrix `S : Matrix n n R` is a *selection matrix* if it is a diagonal matrix whose
diagonal entries each equal `0` or `1`. -/
def IsSelectionMatrix [Zero R] [One R] [DecidableEq n] (S : Matrix n n R) : Prop :=
  ∃ d : n → R, (∀ i, d i = 0 ∨ d i = 1) ∧ S = Matrix.diagonal d

/-- Definitional expansion of `Matrix.IsSelectionMatrix`. -/
theorem isSelectionMatrix_def [Zero R] [One R] [DecidableEq n] (S : Matrix n n R) :
    S.IsSelectionMatrix ↔ ∃ d : n → R, (∀ i, d i = 0 ∨ d i = 1) ∧ S = Matrix.diagonal d :=
  Iff.rfl

/-- Characterization of `Matrix.IsSelectionMatrix`. -/
theorem isSelectionMatrix_iff [Zero R] [One R] [DecidableEq n] {S : Matrix n n R} :
    S.IsSelectionMatrix ↔ ∃ d : n → R, (∀ i, d i = 0 ∨ d i = 1) ∧ S = Matrix.diagonal d :=
  Iff.rfl

/-- The zero matrix is a selection matrix. -/
theorem isSelectionMatrix_zero [Zero R] [One R] [DecidableEq n] :
    (0 : Matrix n n R).IsSelectionMatrix :=
  ⟨0, fun _ ↦ Or.inl rfl, diagonal_zero.symm⟩

/-- The identity matrix is a selection matrix. -/
theorem isSelectionMatrix_one [Zero R] [One R] [DecidableEq n] :
    (1 : Matrix n n R).IsSelectionMatrix :=
  ⟨fun _ ↦ 1, fun _ ↦ Or.inr rfl, diagonal_one.symm⟩

/-- Every selection matrix is symmetric, so transposition preserves `Matrix.IsSelectionMatrix`. -/
theorem IsSelectionMatrix.transpose [Zero R] [One R] [DecidableEq n] {S : Matrix n n R}
    (hS : S.IsSelectionMatrix) : Sᵀ.IsSelectionMatrix := by
  obtain ⟨d, hd, rfl⟩ := hS
  exact ⟨d, hd, diagonal_transpose d⟩

/-- A matrix is a selection matrix after transposition if and only if it is a selection matrix. -/
@[simp]
theorem isSelectionMatrix_transpose_iff [Zero R] [One R] [DecidableEq n] (S : Matrix n n R) :
    Sᵀ.IsSelectionMatrix ↔ S.IsSelectionMatrix :=
  ⟨fun h ↦ transpose_transpose S ▸ h.transpose, IsSelectionMatrix.transpose⟩

/-- Every selection matrix is idempotent (`S * S = S`). -/
theorem IsSelectionMatrix.idempotent [Fintype n] [DecidableEq n] [NonAssocSemiring R]
    {S : Matrix n n R} (hS : S.IsSelectionMatrix) : S * S = S := by
  obtain ⟨d, hd, rfl⟩ := hS
  rw [diagonal_mul_diagonal]
  congr 1
  funext i
  rcases hd i with h | h <;> simp [h]

/-- Every selection matrix is an idempotent element in the matrix semiring. -/
theorem IsSelectionMatrix.isIdempotentElem [Fintype n] [DecidableEq n] [NonAssocSemiring R]
    {S : Matrix n n R} (hS : S.IsSelectionMatrix) : IsIdempotentElem S :=
  hS.idempotent

/-- Left multiplication by a `{0, 1}`-diagonal matrix selects the rows where `d i = 1`. -/
theorem diagonal_selection_mul [Fintype m] [DecidableEq m] [NonAssocSemiring R] [DecidableEq R]
    {d : m → R} (hd : ∀ i, d i = 0 ∨ d i = 1) (A : Matrix m n R) (i : m) (j : n) :
    (diagonal d * A) i j = if d i = 1 then A i j else 0 := by
  rw [diagonal_mul]
  rcases hd i with h0 | h1
  · by_cases heq : (0 : R) = 1 <;> simp [h0, heq]
  · simp [h1]

/-- Right multiplication by a `{0, 1}`-diagonal matrix selects the columns where `d j = 1`. -/
theorem mul_diagonal_selection [Fintype n] [DecidableEq n] [NonAssocSemiring R] [DecidableEq R]
    (A : Matrix m n R) {d : n → R} (hd : ∀ j, d j = 0 ∨ d j = 1) (i : m) (j : n) :
    (A * diagonal d) i j = if d j = 1 then A i j else 0 := by
  rw [mul_diagonal]
  rcases hd j with h0 | h1
  · by_cases heq : (0 : R) = 1 <;> simp [h0, heq]
  · simp [h1]

/-- Left multiplication by a selection matrix `S` preserves rows with `S i i = 1` and zeroes all
other rows. -/
theorem IsSelectionMatrix.mul_apply [Fintype m] [DecidableEq m] [NonAssocSemiring R] [DecidableEq R]
    {S : Matrix m m R} (hS : S.IsSelectionMatrix) (A : Matrix m n R) (i : m) (j : n) :
    (S * A) i j = if S i i = 1 then A i j else 0 := by
  obtain ⟨d, hd, rfl⟩ := hS
  simpa using diagonal_selection_mul hd A i j

/-- Right multiplication by a selection matrix `S` preserves columns with `S j j = 1` and zeroes
all other columns. -/
theorem IsSelectionMatrix.apply_mul [Fintype n] [DecidableEq n] [NonAssocSemiring R] [DecidableEq R]
    {S : Matrix n n R} (hS : S.IsSelectionMatrix) (A : Matrix m n R) (i : m) (j : n) :
    (A * S) i j = if S j j = 1 then A i j else 0 := by
  obtain ⟨d, hd, rfl⟩ := hS
  simpa using mul_diagonal_selection A hd i j

end SelectionMatrix

/-! ### 2. Skew-symmetric matrix extensions -/

section SkewSymmetric

variable {n R : Type*}

/-- Over a commutative ring, skew-symmetry `Matrix.IsSkewSymm` coincides with
`Matrix.IsSkewAdjoint 1 A`. -/
theorem isSkewSymm_iff_isSkewAdjoint [Fintype n] [DecidableEq n] [CommRing R]
    (A : Matrix n n R) : A.IsSkewSymm ↔ Matrix.IsSkewAdjoint (1 : Matrix n n R) A := by
  rw [isSkewSymm_def, Matrix.IsSkewAdjoint, Matrix.IsAdjointPair, Matrix.mul_one, Matrix.one_mul]

/-- Diagonal entries of a skew-symmetric matrix satisfy `A i i + A i i = 0`. -/
theorem IsSkewSymm.diag_add_diag [AddCommGroup R] {A : Matrix n n R}
    (hA : A.IsSkewSymm) (i : n) : A i i + A i i = 0 :=
  eq_neg_iff_add_eq_zero.mp (hA.apply i i)

/-- Diagonal entries of a skew-symmetric matrix vanish when `2` is invertible. -/
theorem IsSkewSymm.diag_eq_zero_of_invertible [Ring R] [Invertible (2 : R)]
    {A : Matrix n n R} (hA : A.IsSkewSymm) (i : n) : A i i = 0 :=
  hA.diag_eq_zero ((isUnit_of_invertible (2 : R)).isSMulRegular R) i

/-- For any skew-symmetric matrix over a commutative ring, `2 * (x ⬝ᵥ A *ᵥ x) = 0`. -/
theorem IsSkewSymm.two_mul_dotProduct_mulVec_self [Fintype n] [CommRing R]
    {A : Matrix n n R} (hA : A.IsSkewSymm) (x : n → R) : 2 * (x ⬝ᵥ A *ᵥ x) = 0 := by
  have hself : x ⬝ᵥ A *ᵥ x = -(x ⬝ᵥ A *ᵥ x) := by
    calc
      x ⬝ᵥ A *ᵥ x = x ᵥ* A ⬝ᵥ x := dotProduct_mulVec x A x
      _ = Aᵀ *ᵥ x ⬝ᵥ x := by rw [← mulVec_transpose]
      _ = x ⬝ᵥ Aᵀ *ᵥ x := dotProduct_comm _ _
      _ = x ⬝ᵥ (-A) *ᵥ x := by rw [hA.transpose_eq]
      _ = -(x ⬝ᵥ A *ᵥ x) := by rw [neg_mulVec, dotProduct_neg]
  rw [two_mul]
  exact eq_neg_iff_add_eq_zero.mp hself

/-- When `2` is invertible in a commutative ring, the quadratic form of a skew-symmetric matrix
vanishes identically (`x ⬝ᵥ A *ᵥ x = 0`). -/
theorem IsSkewSymm.dotProduct_mulVec_self_of_invertible [Fintype n] [CommRing R]
    [Invertible (2 : R)] {A : Matrix n n R} (hA : A.IsSkewSymm) (x : n → R) :
    x ⬝ᵥ A *ᵥ x = 0 :=
  hA.dotProduct_mulVec_self ((isUnit_of_invertible (2 : R)).isSMulRegular R) x

end SkewSymmetric

/-! ### 3. Projection and orthogonal projection matrices -/

section ProjectionMatrix

variable {n R : Type*} [Fintype n]

/-- A square matrix `P` is a *projection matrix* if it is idempotent: `P * P = P`. -/
def IsProjMatrix [Mul R] [AddCommMonoid R] (P : Matrix n n R) : Prop :=
  P * P = P

/-- Definitional expansion of `Matrix.IsProjMatrix`. -/
theorem isProjMatrix_def [Mul R] [AddCommMonoid R] (P : Matrix n n R) :
    P.IsProjMatrix ↔ P * P = P :=
  Iff.rfl

/-- Characterization of `Matrix.IsProjMatrix` as `P * P = P`. -/
@[simp]
theorem isProjMatrix_iff [Mul R] [AddCommMonoid R] {P : Matrix n n R} :
    P.IsProjMatrix ↔ P * P = P :=
  Iff.rfl

/-- `P` is a projection matrix if and only if `IsIdempotentElem P`. -/
theorem isProjMatrix_iff_isIdempotentElem [Mul R] [AddCommMonoid R] {P : Matrix n n R} :
    P.IsProjMatrix ↔ IsIdempotentElem P :=
  Iff.rfl

/-- If `P` is a projection matrix, then its complement `1 - P` is also a projection matrix. -/
theorem IsProjMatrix.one_sub [DecidableEq n] [NonAssocRing R] {P : Matrix n n R}
    (hP : P.IsProjMatrix) : (1 - P).IsProjMatrix := by
  rw [isProjMatrix_iff, sub_mul, mul_sub, mul_sub, one_mul, one_mul, mul_one, hP, sub_self,
    sub_zero]

/-- A square matrix `P` is an *orthogonal projection matrix* if it is both idempotent (`P * P = P`)
and symmetric (`Pᵀ = P`). -/
def IsOrthProjMatrix [Mul R] [AddCommMonoid R] (P : Matrix n n R) : Prop :=
  P * P = P ∧ Pᵀ = P

/-- Definitional expansion of `Matrix.IsOrthProjMatrix`. -/
theorem isOrthProjMatrix_def [Mul R] [AddCommMonoid R] (P : Matrix n n R) :
    P.IsOrthProjMatrix ↔ P * P = P ∧ Pᵀ = P :=
  Iff.rfl

/-- Characterization of `Matrix.IsOrthProjMatrix`. -/
@[simp]
theorem isOrthProjMatrix_iff [Mul R] [AddCommMonoid R] {P : Matrix n n R} :
    P.IsOrthProjMatrix ↔ P * P = P ∧ Pᵀ = P :=
  Iff.rfl

/-- Every orthogonal projection matrix is a projection matrix. -/
theorem IsOrthProjMatrix.isProjMatrix [Mul R] [AddCommMonoid R] {P : Matrix n n R}
    (hP : P.IsOrthProjMatrix) : P.IsProjMatrix :=
  hP.1

/-- If `P` is an orthogonal projection matrix, then `1 - P` is also an orthogonal projection
matrix. -/
theorem IsOrthProjMatrix.one_sub [DecidableEq n] [NonAssocRing R] {P : Matrix n n R}
    (hP : P.IsOrthProjMatrix) : (1 - P).IsOrthProjMatrix :=
  ⟨hP.isProjMatrix.one_sub, by rw [transpose_sub, transpose_one, hP.2]⟩

/-- Every real orthogonal projection matrix is positive semidefinite
(since `Pᴴ * P = Pᵀ * P = P`). -/
theorem IsOrthProjMatrix.posSemidef {P : Matrix n n ℝ} (hP : P.IsOrthProjMatrix) :
    P.PosSemidef := by
  rw [posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x ↦ ?_⟩
  · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, hP.2]
  · have hquad : star x ⬝ᵥ P *ᵥ x = (P *ᵥ x) ⬝ᵥ (P *ᵥ x) := by
      calc
        star x ⬝ᵥ P *ᵥ x = x ⬝ᵥ (Pᵀ * P) *ᵥ x := by rw [star_trivial, hP.2, hP.1]
        _ = (x ᵥ* Pᵀ) ⬝ᵥ (P *ᵥ x) := by rw [← mulVec_mulVec, dotProduct_mulVec]
        _ = (P *ᵥ x) ⬝ᵥ (P *ᵥ x) := by rw [vecMul_transpose]
    rw [hquad]
    exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _

end ProjectionMatrix

/-! ### 4. One-sided matrix inverses -/

section OneSidedInverse

variable {m n R : Type*}

/-- `L : Matrix n m R` is a *left inverse matrix* of `A : Matrix m n R` if `L * A = 1`. -/
def IsLeftInverseMatrix [Fintype m] [DecidableEq n] [Zero R] [One R] [Mul R] [AddCommMonoid R]
    (L : Matrix n m R) (A : Matrix m n R) : Prop :=
  L * A = 1

/-- Definitional expansion of `Matrix.IsLeftInverseMatrix`. -/
theorem isLeftInverseMatrix_def [Fintype m] [DecidableEq n] [Zero R] [One R] [Mul R]
    [AddCommMonoid R] (L : Matrix n m R) (A : Matrix m n R) :
    L.IsLeftInverseMatrix A ↔ L * A = 1 :=
  Iff.rfl

/-- Characterization of `Matrix.IsLeftInverseMatrix`. -/
@[simp]
theorem isLeftInverseMatrix_iff [Fintype m] [DecidableEq n] [Zero R] [One R] [Mul R]
    [AddCommMonoid R] {L : Matrix n m R} {A : Matrix m n R} :
    L.IsLeftInverseMatrix A ↔ L * A = 1 :=
  Iff.rfl

/-- A matrix with a left inverse has injective `Matrix.mulVec`. -/
theorem IsLeftInverseMatrix.mulVec_injective [Fintype m] [Fintype n] [DecidableEq n] [Semiring R]
    {L : Matrix n m R} {A : Matrix m n R} (hL : L.IsLeftInverseMatrix A) :
    Function.Injective A.mulVec := by
  rw [isLeftInverseMatrix_iff] at hL
  intro x y hxy
  have h : (L * A) *ᵥ x = (L * A) *ᵥ y := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, hxy]
  rwa [hL, one_mulVec, one_mulVec] at h

/-- A left inverse of an invertible square matrix equals `A⁻¹`. -/
theorem IsLeftInverseMatrix.eq_inv_of_isUnit [Fintype n] [DecidableEq n] [CommRing R]
    {L A : Matrix n n R} (hL : L.IsLeftInverseMatrix A) (hA : IsUnit A) : L = A⁻¹ := by
  rw [isLeftInverseMatrix_iff] at hL
  have hdet : IsUnit A.det := (isUnit_iff_isUnit_det A).mp hA
  calc
    L = L * (A * A⁻¹) := by rw [mul_nonsing_inv A hdet, mul_one]
    _ = (L * A) * A⁻¹ := (Matrix.mul_assoc L A A⁻¹).symm
    _ = A⁻¹ := by rw [hL, one_mul]

/-- `R_mat : Matrix n m R` is a *right inverse matrix* of `A : Matrix m n R` if `A * R_mat = 1`. -/
def IsRightInverseMatrix [Fintype n] [DecidableEq m] [Zero R] [One R] [Mul R] [AddCommMonoid R]
    (A : Matrix m n R) (R_mat : Matrix n m R) : Prop :=
  A * R_mat = 1

/-- Definitional expansion of `Matrix.IsRightInverseMatrix`. -/
theorem isRightInverseMatrix_def [Fintype n] [DecidableEq m] [Zero R] [One R] [Mul R]
    [AddCommMonoid R] (A : Matrix m n R) (R_mat : Matrix n m R) :
    A.IsRightInverseMatrix R_mat ↔ A * R_mat = 1 :=
  Iff.rfl

/-- Characterization of `Matrix.IsRightInverseMatrix`. -/
@[simp]
theorem isRightInverseMatrix_iff [Fintype n] [DecidableEq m] [Zero R] [One R] [Mul R]
    [AddCommMonoid R] {A : Matrix m n R} {R_mat : Matrix n m R} :
    A.IsRightInverseMatrix R_mat ↔ A * R_mat = 1 :=
  Iff.rfl

/-- A matrix with a right inverse has surjective `Matrix.mulVec`. -/
theorem IsRightInverseMatrix.mulVec_surjective [Finite m] [Fintype n] [DecidableEq m] [Semiring R]
    {A : Matrix m n R} {R_mat : Matrix n m R} (hR : A.IsRightInverseMatrix R_mat) :
    Function.Surjective A.mulVec := by
  have : Fintype m := Fintype.ofFinite m
  rw [isRightInverseMatrix_iff] at hR
  intro y
  refine ⟨R_mat *ᵥ y, ?_⟩
  rw [mulVec_mulVec, hR, one_mulVec]

/-- A right inverse of an invertible square matrix equals `A⁻¹`. -/
theorem IsRightInverseMatrix.eq_inv_of_isUnit [Fintype n] [DecidableEq n] [CommRing R]
    {A R_mat : Matrix n n R} (hR : A.IsRightInverseMatrix R_mat) (hA : IsUnit A) :
    R_mat = A⁻¹ := by
  rw [isRightInverseMatrix_iff] at hR
  have hdet : IsUnit A.det := (isUnit_iff_isUnit_det A).mp hA
  calc
    R_mat = (A⁻¹ * A) * R_mat := by rw [nonsing_inv_mul A hdet, one_mul]
    _ = A⁻¹ * (A * R_mat) := Matrix.mul_assoc A⁻¹ A R_mat
    _ = A⁻¹ := by rw [hR, mul_one]

end OneSidedInverse

/-! ### 5. Orthogonal similarity and orthogonal equivalence over `ℝ` -/

section OrthogonalEquivalence

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- Two real square matrices `A` and `B` are *orthogonally similar* if there exists an orthogonal
matrix `Q ∈ Matrix.orthogonalGroup n ℝ` such that `B = Q * A * Qᵀ`. -/
def IsOrthogonallySimilar (A B : Matrix n n ℝ) : Prop :=
  ∃ Q ∈ Matrix.orthogonalGroup n ℝ, B = Q * A * Qᵀ

/-- Definitional expansion of `Matrix.IsOrthogonallySimilar`. -/
theorem isOrthogonallySimilar_def (A B : Matrix n n ℝ) :
    IsOrthogonallySimilar A B ↔ ∃ Q ∈ Matrix.orthogonalGroup n ℝ, B = Q * A * Qᵀ :=
  Iff.rfl

/-- Characterization of `Matrix.IsOrthogonallySimilar`. -/
@[simp] theorem isOrthogonallySimilar_iff {A B : Matrix n n ℝ} :
    IsOrthogonallySimilar A B ↔ ∃ Q ∈ Matrix.orthogonalGroup n ℝ, B = Q * A * Qᵀ :=
  Iff.rfl

/-- Orthogonal similarity is reflexive. -/
@[refl]
theorem IsOrthogonallySimilar.refl (A : Matrix n n ℝ) : IsOrthogonallySimilar A A :=
  ⟨1, one_mem _, by simp⟩

/-- Orthogonal similarity is symmetric. -/
@[symm]
theorem IsOrthogonallySimilar.symm {A B : Matrix n n ℝ} (h : IsOrthogonallySimilar A B) :
    IsOrthogonallySimilar B A := by
  obtain ⟨Q, hQ, rfl⟩ := h
  have hQ2 : Qᵀ * Q = 1 := (mem_orthogonalGroup_iff' n ℝ).mp hQ
  refine ⟨Qᵀ, (mem_orthogonalGroup_iff n ℝ).mpr (by rw [transpose_transpose]; exact hQ2), ?_⟩
  simp only [transpose_transpose]
  calc
    A = (Qᵀ * Q) * A * (Qᵀ * Q) := by rw [hQ2, one_mul, mul_one]
    _ = Qᵀ * (Q * A * Qᵀ) * Q := by simp only [Matrix.mul_assoc]

/-- Orthogonal similarity is transitive. -/
@[trans]
theorem IsOrthogonallySimilar.trans {A B C : Matrix n n ℝ}
    (hAB : IsOrthogonallySimilar A B) (hBC : IsOrthogonallySimilar B C) :
    IsOrthogonallySimilar A C := by
  obtain ⟨Q₁, hQ₁, rfl⟩ := hAB
  obtain ⟨Q₂, hQ₂, rfl⟩ := hBC
  refine ⟨Q₂ * Q₁, mul_mem hQ₂ hQ₁, ?_⟩
  simp only [transpose_mul, Matrix.mul_assoc]

/-- Orthogonal similarity implies matrix similarity (`Matrix.IsSimilar`). -/
theorem IsOrthogonallySimilar.isSimilar {A B : Matrix n n ℝ} (h : IsOrthogonallySimilar A B) :
    Matrix.IsSimilar A B := by
  obtain ⟨Q, hQ, rfl⟩ := h
  exact ⟨⟨Q, Qᵀ, (mem_orthogonalGroup_iff n ℝ).mp hQ, (mem_orthogonalGroup_iff' n ℝ).mp hQ⟩, rfl⟩

/-- Orthogonally similar matrices have equal determinants. -/
theorem IsOrthogonallySimilar.det_eq {A B : Matrix n n ℝ} (h : IsOrthogonallySimilar A B) :
    A.det = B.det :=
  h.isSimilar.det_eq

/-- Orthogonally similar matrices have equal traces. -/
theorem IsOrthogonallySimilar.trace_eq {A B : Matrix n n ℝ} (h : IsOrthogonallySimilar A B) :
    A.trace = B.trace :=
  h.isSimilar.trace_eq

/-- Orthogonally similar matrices have equal characteristic polynomials. -/
theorem IsOrthogonallySimilar.charpoly_eq {A B : Matrix n n ℝ} (h : IsOrthogonallySimilar A B) :
    A.charpoly = B.charpoly :=
  h.isSimilar.charpoly_eq

/-- Two real rectangular matrices `A` and `B` are *orthogonally equivalent* if there exist
orthogonal matrices `U ∈ Matrix.orthogonalGroup m ℝ` and `V ∈ Matrix.orthogonalGroup n ℝ` such
that `B = U * A * Vᵀ`. -/
def IsOrthogonallyEquivalent (A B : Matrix m n ℝ) : Prop :=
  ∃ U ∈ Matrix.orthogonalGroup m ℝ, ∃ V ∈ Matrix.orthogonalGroup n ℝ, B = U * A * Vᵀ

/-- Definitional expansion of `Matrix.IsOrthogonallyEquivalent`. -/
theorem isOrthogonallyEquivalent_def (A B : Matrix m n ℝ) :
    IsOrthogonallyEquivalent A B ↔
      ∃ U ∈ Matrix.orthogonalGroup m ℝ, ∃ V ∈ Matrix.orthogonalGroup n ℝ, B = U * A * Vᵀ :=
  Iff.rfl

/-- Characterization of `Matrix.IsOrthogonallyEquivalent`. -/
@[simp] theorem isOrthogonallyEquivalent_iff {A B : Matrix m n ℝ} :
    IsOrthogonallyEquivalent A B ↔
      ∃ U ∈ Matrix.orthogonalGroup m ℝ, ∃ V ∈ Matrix.orthogonalGroup n ℝ, B = U * A * Vᵀ :=
  Iff.rfl

/-- Orthogonal equivalence is reflexive. -/
@[refl]
theorem IsOrthogonallyEquivalent.refl (A : Matrix m n ℝ) : IsOrthogonallyEquivalent A A :=
  ⟨1, one_mem _, 1, one_mem _, by simp⟩

/-- Orthogonal equivalence is symmetric. -/
@[symm]
theorem IsOrthogonallyEquivalent.symm {A B : Matrix m n ℝ}
    (h : IsOrthogonallyEquivalent A B) : IsOrthogonallyEquivalent B A := by
  obtain ⟨U, hU, V, hV, rfl⟩ := h
  have hU2 : Uᵀ * U = 1 := (mem_orthogonalGroup_iff' m ℝ).mp hU
  have hV2 : Vᵀ * V = 1 := (mem_orthogonalGroup_iff' n ℝ).mp hV
  refine ⟨Uᵀ, (mem_orthogonalGroup_iff m ℝ).mpr (by rw [transpose_transpose]; exact hU2),
    Vᵀ, (mem_orthogonalGroup_iff n ℝ).mpr (by rw [transpose_transpose]; exact hV2), ?_⟩
  simp only [transpose_transpose]
  calc
    A = (Uᵀ * U) * A * (Vᵀ * V) := by rw [hU2, hV2, Matrix.one_mul, Matrix.mul_one]
    _ = Uᵀ * (U * A * Vᵀ) * V := by simp only [Matrix.mul_assoc]

/-- Orthogonal equivalence is transitive. -/
@[trans]
theorem IsOrthogonallyEquivalent.trans {A B C : Matrix m n ℝ}
    (hAB : IsOrthogonallyEquivalent A B) (hBC : IsOrthogonallyEquivalent B C) :
    IsOrthogonallyEquivalent A C := by
  obtain ⟨U₁, hU₁, V₁, hV₁, rfl⟩ := hAB
  obtain ⟨U₂, hU₂, V₂, hV₂, rfl⟩ := hBC
  refine ⟨U₂ * U₁, mul_mem hU₂ hU₁, V₂ * V₁, mul_mem hV₂ hV₁, ?_⟩
  simp only [transpose_mul, Matrix.mul_assoc]

end OrthogonalEquivalence

/-! ### 6. Permutation matrix extensions -/

section PermutationExtensions

private lemma exists_unique_one_of_binary_sum_eq_one {ι R : Type*} [Fintype ι]
    [Ring R] [LinearOrder R] [IsStrictOrderedRing R] {f : ι → R}
    (hf : ∀ i, f i = 0 ∨ f i = 1) (hsum : ∑ i : ι, f i = 1) :
    ∃ i : ι, f i = 1 ∧ ∀ k : ι, k ≠ i → f k = 0 := by
  classical
  have hnn : ∀ i, 0 ≤ f i := fun i ↦ by
    rcases hf i with h | h
    · rw [h]
    · rw [h]; exact zero_le_one
  have hex : ∃ i : ι, f i = 1 := by
    by_contra hno
    push Not at hno
    have h0 : ∀ i, f i = 0 := fun i ↦ (hf i).resolve_right (hno i)
    simp only [h0, Finset.sum_const_zero] at hsum
    exact zero_ne_one hsum
  obtain ⟨i₀, hi₀⟩ := hex
  refine ⟨i₀, hi₀, fun k hki ↦ (hf k).resolve_right fun hk1 ↦ ?_⟩
  have hle : f i₀ + f k ≤ ∑ x : ι, f x := by
    calc
      f i₀ + f k = ∑ x ∈ ({i₀, k} : Finset ι), f x := (Finset.sum_pair hki.symm).symm
      _ ≤ ∑ x ∈ Finset.univ, f x :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun x _ _ ↦ hnn x
  rw [hi₀, hk1, hsum] at hle
  have hlt : (1 : R) < 1 + 1 := lt_add_of_pos_right 1 zero_lt_one
  exact (lt_irrefl (1 : R)) (lt_of_lt_of_le hlt hle)

/-- Over any linearly ordered strict ordered ring `R`, a matrix `P : Matrix n n R` is a
permutation matrix if and only if its entries lie in `{0, 1}` and every row sum and column sum
equals `1`. -/
theorem isPermutationMatrix_iff_binary_row_col_sum {n R : Type*} [Fintype n] [DecidableEq n]
    [Ring R] [LinearOrder R] [IsStrictOrderedRing R] (P : Matrix n n R) :
    IsPermutationMatrix P ↔
      (∀ i j, P i j = 0 ∨ P i j = 1) ∧
      (∀ i, ∑ j : n, P i j = 1) ∧ (∀ j, ∑ i : n, P i j = 1) := by
  have : NeZero (1 : R) := ⟨one_ne_zero⟩
  rw [isPermutationMatrix_iff_unique_one]
  constructor
  · rintro ⟨hrow, hcol⟩
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
    · obtain ⟨j₀, hj₀, h0⟩ := hrow i
      by_cases hjj₀ : j = j₀
      · subst hjj₀; exact Or.inr hj₀
      · exact Or.inl (h0 j hjj₀)
    · obtain ⟨j₀, hj₀, h0⟩ := hrow i
      rw [Finset.sum_eq_single j₀ (fun k _ hk ↦ h0 k hk) fun h ↦ absurd (Finset.mem_univ j₀) h]
      exact hj₀
    · obtain ⟨i₀, hi₀, h0⟩ := hcol j
      rw [Finset.sum_eq_single i₀ (fun k _ hk ↦ h0 k hk) fun h ↦ absurd (Finset.mem_univ i₀) h]
      exact hi₀
  · rintro ⟨h01, hrow, hcol⟩
    exact ⟨fun i ↦ exists_unique_one_of_binary_sum_eq_one (h01 i) (hrow i),
      fun j ↦ exists_unique_one_of_binary_sum_eq_one (fun i ↦ h01 i j) (hcol j)⟩

/-- Row-selection formula for `σ.permMatrix R`: it equals `(1 : Matrix n n R).submatrix σ id`. -/
theorem permMatrix_eq_rowSlice_one {n R : Type*} [DecidableEq n] [Zero R] [One R]
    (σ : Equiv.Perm n) :
    σ.permMatrix R = (1 : Matrix n n R).submatrix σ id := by
  ext i j
  simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Matrix.one_apply]

/-- Column-selection formula for `σ.permMatrix R`: it equals
`(1 : Matrix n n R).submatrix id σ.symm`. -/
theorem permMatrix_eq_colSlice_one {n R : Type*} [DecidableEq n] [Zero R] [One R]
    (σ : Equiv.Perm n) :
    σ.permMatrix R = (1 : Matrix n n R).submatrix id σ.symm := by
  ext i j
  simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Matrix.one_apply, Equiv.eq_symm_apply]

/-- Left multiplication by `σ.permMatrix R` permutes the rows of `A` via `A.submatrix σ id`. -/
theorem permMatrix_mul_eq_rowSlice {m n R : Type*} [Fintype m] [DecidableEq m]
    [NonAssocSemiring R] (σ : Equiv.Perm m) (A : Matrix m n R) :
    σ.permMatrix R * A = A.submatrix σ id := by
  ext i j
  rw [Matrix.mul_apply, submatrix_apply, id_eq, Finset.sum_eq_single (σ i)]
  · simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]
  · intro k _ hk
    simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, hk.symm]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Right multiplication by `σ.permMatrix R` permutes the columns of `A` via
`A.submatrix id σ.symm`. -/
theorem mul_permMatrix_eq_colSlice {m n R : Type*} [Fintype n] [DecidableEq n]
    [NonAssocSemiring R] (A : Matrix m n R) (σ : Equiv.Perm n) :
    A * σ.permMatrix R = A.submatrix id σ.symm := by
  ext i j
  rw [Matrix.mul_apply, submatrix_apply, id_eq, Finset.sum_eq_single (σ.symm j)]
  · simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]
  · intro k _ hk
    have hne : σ k ≠ j := fun h ↦ hk (σ.eq_symm_apply.mpr h)
    simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, hne]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Sum of `1`-based permuted indices: `2 * ∑ i : Fin n, ((σ i : ℕ) + 1) = n ^ 2 + n`. -/
theorem sum_perm_one_based (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    2 * ∑ i : Fin n, ((σ i : ℕ) + 1) = n ^ 2 + n := by
  rw [Equiv.sum_comp σ fun i : Fin n ↦ (i : ℕ) + 1]
  clear σ
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc, mul_add]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    ring

end PermutationExtensions

/-! ### 7. Eleven-way algebraic nonsingularity TFAE over any field -/

section NonsingularAlgebraicTFAE

/-- Eleven-way algebraic nonsingularity characterization for a square matrix `A : Matrix n n K`
over any field `K`. -/
theorem nonsingular_algebraic_tfae {n K : Type*} [Fintype n] [DecidableEq n] [Field K]
    (A : Matrix n n K) :
    List.TFAE
      [ IsUnit A
      , A * A⁻¹ = 1 ∧ A⁻¹ * A = 1
      , ∀ b : n → K, (∃! x : n → K, A *ᵥ x = b) ∧ ∀ x : n → K, A *ᵥ x = b → x = A⁻¹ *ᵥ b
      , ∀ x : n → K, A *ᵥ x = 0 → x = 0
      , LinearIndependent K A.col
      , LinearIndependent K A.row
      , A.det ≠ 0
      , Module.finrank K A.nullSpace = 0
      , A.nullSpace = ⊥
      , A.colSpace = ⊤ ∧ A.rowSpace = ⊤
      , A.rank = Fintype.card n ] := by
  -- Step 1: Invertibility ↔ two-sided inverse, linear-system solvability, and kernel triviality.
  tfae_have 1 ↔ 2 := by
    constructor
    · intro h
      have hd : IsUnit A.det := (isUnit_iff_isUnit_det A).mp h
      exact ⟨mul_nonsing_inv A hd, nonsing_inv_mul A hd⟩
    · rintro ⟨hr, hl⟩
      exact ⟨⟨A, A⁻¹, hr, hl⟩, rfl⟩
  tfae_have 1 ↔ 3 := by
    constructor
    · intro h b
      have hd : IsUnit A.det := (isUnit_iff_isUnit_det A).mp h
      have hsol : A *ᵥ (A⁻¹ *ᵥ b) = b := by
        rw [mulVec_mulVec, mul_nonsing_inv A hd, one_mulVec]
      have huniq : ∀ x : n → K, A *ᵥ x = b → x = A⁻¹ *ᵥ b := fun x hx ↦ by
        have h' := congrArg (A⁻¹ *ᵥ ·) hx
        rwa [mulVec_mulVec, nonsing_inv_mul A hd, one_mulVec] at h'
      exact ⟨⟨A⁻¹ *ᵥ b, hsol, huniq⟩, huniq⟩
    · intro h
      refine mulVec_injective_iff_isUnit.mp fun x₁ x₂ hx ↦ ?_
      have hb := (h (A *ᵥ x₁)).2
      exact (hb x₁ rfl).trans (hb x₂ hx.symm).symm
  tfae_have 1 ↔ 4 := by
    rw [← mulVec_injective_iff_isUnit]
    exact injective_iff_map_eq_zero A.mulVecLin
  tfae_have 4 ↔ 9 := by
    rw [Submodule.eq_bot_iff]
    exact forall_congr' fun x ↦ by rw [mem_nullSpace_iff]
  -- Step 2: Column/row linear independence and non-vanishing determinant ↔ full rank / unit.
  tfae_have 5 ↔ 11 := by
    rw [← finrank_span_range_col, linearIndependent_iff_card_eq_finrank_span, Set.finrank,
      eq_comm]
  tfae_have 6 ↔ 11 := by
    rw [← finrank_span_range_row, linearIndependent_iff_card_eq_finrank_span, Set.finrank,
      eq_comm]
  tfae_have 1 ↔ 7 := by
    rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  -- Step 3: Rank-nullity and full column/row space ↔ full rank.
  tfae_have 11 ↔ 8 := by
    have hrn := A.finrank_add_rank_nullSpace
    omega
  tfae_have 8 ↔ 9 := Submodule.finrank_eq_zero
  tfae_have 11 ↔ 10 := by
    have hc : A.colSpace = ⊤ ↔ A.rank = Fintype.card n := by
      refine ⟨fun h ↦ ?_, fun h ↦ Submodule.eq_top_of_finrank_eq ?_⟩
      · rw [← A.finrank_colSpace, h, finrank_top, Module.finrank_fintype_fun_eq_card]
      · rw [A.finrank_colSpace, h, Module.finrank_fintype_fun_eq_card]
    have hr : A.rowSpace = ⊤ ↔ A.rank = Fintype.card n := by
      refine ⟨fun h ↦ ?_, fun h ↦ Submodule.eq_top_of_finrank_eq ?_⟩
      · rw [← A.finrank_rowSpace, h, finrank_top, Module.finrank_fintype_fun_eq_card]
      · rw [A.finrank_rowSpace, h, Module.finrank_fintype_fun_eq_card]
    exact ⟨fun h ↦ ⟨hc.mpr h, hr.mpr h⟩, fun h ↦ hc.mp h.1⟩
  tfae_finish

end NonsingularAlgebraicTFAE

/-! ### 8. Concrete `Fin 2` and `Fin 3` witnesses -/

section ConcreteWitnesses

/-- A non-symmetric `2 × 2` idempotent real matrix separating `IsProjMatrix` from
`IsOrthProjMatrix`. -/
def nonSymmProjFinTwo : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![1, 1], ![0, 0]]

/-- Definitional equality for `Matrix.nonSymmProjFinTwo`. -/
theorem nonSymmProjFinTwo_def :
    nonSymmProjFinTwo = (Matrix.of ![![1, 1], ![0, 0]] : Matrix (Fin 2) (Fin 2) ℝ) := by
  rfl

/-- `Matrix.nonSymmProjFinTwo` is a projection matrix (`P * P = P`). -/
theorem isProjMatrix_nonSymmProjFinTwo : nonSymmProjFinTwo.IsProjMatrix := by
  rw [isProjMatrix_iff]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [nonSymmProjFinTwo, Matrix.mul_apply, Fin.sum_univ_two]

/-- `Matrix.nonSymmProjFinTwo` is not an orthogonal projection matrix (`Pᵀ ≠ P`). -/
theorem not_isOrthProjMatrix_nonSymmProjFinTwo : ¬ nonSymmProjFinTwo.IsOrthProjMatrix := by
  intro h
  have h01 := congrFun (congrFun h.2 0) 1
  simp [nonSymmProjFinTwo] at h01

/-- The standard `2 × 2` real skew-symmetric rotation-generator matrix `![![0, 1], ![-1, 0]]`. -/
def skewFinTwo : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![0, 1], ![-1, 0]]

/-- Definitional equality for `Matrix.skewFinTwo`. -/
theorem skewFinTwo_def :
    skewFinTwo = (Matrix.of ![![0, 1], ![-1, 0]] : Matrix (Fin 2) (Fin 2) ℝ) := by
  rfl

/-- `Matrix.skewFinTwo` is skew-symmetric (`Aᵀ = -A`). -/
theorem isSkewSymm_skewFinTwo : skewFinTwo.IsSkewSymm := by
  rw [isSkewSymm_def]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [skewFinTwo]

/-- A `3 × 3` diagonal `{0, 1}` selection matrix selecting indices `0` and `2`. -/
def selectionFinThree : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![1, 0, 0], ![0, 0, 0], ![0, 0, 1]]

/-- Definitional equality for `Matrix.selectionFinThree`. -/
theorem selectionFinThree_def :
    selectionFinThree =
      (Matrix.of ![![1, 0, 0], ![0, 0, 0], ![0, 0, 1]] : Matrix (Fin 3) (Fin 3) ℝ) := by
  rfl

/-- `Matrix.selectionFinThree` satisfies `Matrix.IsSelectionMatrix`. -/
theorem isSelectionMatrix_selectionFinThree : selectionFinThree.IsSelectionMatrix := by
  refine ⟨![1, 0, 1], fun i ↦ by fin_cases i <;> simp, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [selectionFinThree]

/-- The permutation matrix associated with `finRotate 3` satisfies
`Matrix.IsPermutationMatrix`. -/
theorem isPermutationMatrix_finRotate_three :
    ((finRotate 3).permMatrix ℝ).IsPermutationMatrix :=
  ⟨finRotate 3, rfl⟩

/-- The `2 × 2` coordinate orthogonal projection `diag(1, 0)` over `ℝ`. -/
def orthProjFinTwo : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![1, 0], ![0, 0]]

/-- Definitional equality for `Matrix.orthProjFinTwo`. -/
theorem orthProjFinTwo_def :
    orthProjFinTwo = (Matrix.of ![![1, 0], ![0, 0]] : Matrix (Fin 2) (Fin 2) ℝ) := by
  rfl

/-- `Matrix.orthProjFinTwo` satisfies `Matrix.IsOrthProjMatrix`. -/
theorem isOrthProjMatrix_orthProjFinTwo : orthProjFinTwo.IsOrthProjMatrix := by
  rw [isOrthProjMatrix_iff]
  constructor <;> (ext i j; fin_cases i <;> fin_cases j <;>
    simp [orthProjFinTwo, Matrix.mul_apply, Fin.sum_univ_two])

/-- Non-square `2 × 3` / `3 × 2` witness for `Matrix.IsLeftInverseMatrix`. -/
theorem isLeftInverseMatrix_rect_witness :
    let L : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of ![![1, 0, 0], ![0, 1, 0]]
    let A : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 1], ![0, 0]]
    L.IsLeftInverseMatrix A := by
  dsimp only
  rw [isLeftInverseMatrix_iff]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]

/-- Non-square `2 × 3` / `3 × 2` witness for `Matrix.IsRightInverseMatrix`. -/
theorem isRightInverseMatrix_rect_witness :
    let A : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of ![![1, 0, 0], ![0, 1, 0]]
    let R_mat : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 1], ![0, 0]]
    A.IsRightInverseMatrix R_mat := by
  dsimp only
  rw [isRightInverseMatrix_iff]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]

/-- Nontrivial `2 × 2` witness for `Matrix.IsOrthogonallySimilar` using the swap orthogonal
matrix `Q ≠ 1` conjugating `diag(1, 2)` to `diag(2, 1)`. -/
theorem isOrthogonallySimilar_swap_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 2]]
    let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 0], ![0, 1]]
    IsOrthogonallySimilar A B ∧ A ≠ B := by
  dsimp only
  refine ⟨?_, ?_⟩
  · rw [isOrthogonallySimilar_iff]
    refine ⟨Matrix.of ![![0, 1], ![1, 0]], ?_, ?_⟩
    · rw [Matrix.mem_orthogonalGroup_iff]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · intro h
    have h00 := congrFun (congrFun h 0) 0
    norm_num at h00

/-- Non-square `2 × 3` witness for `Matrix.IsOrthogonallyEquivalent` exchanging columns `0` and
`2` via a `3 × 3` orthogonal permutation matrix. -/
theorem isOrthogonallyEquivalent_rect_witness :
    let A : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of ![![1, 2, 3], ![4, 5, 6]]
    let B : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of ![![3, 2, 1], ![6, 5, 4]]
    IsOrthogonallyEquivalent A B ∧ A ≠ B := by
  dsimp only
  refine ⟨?_, ?_⟩
  · rw [isOrthogonallyEquivalent_iff]
    refine ⟨1, one_mem _, Matrix.of ![![0, 0, 1], ![0, 1, 0], ![1, 0, 0]], ?_, ?_⟩
    · rw [Matrix.mem_orthogonalGroup_iff]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
  · intro h
    have h00 := congrFun (congrFun h 0) 0
    norm_num at h00

end ConcreteWitnesses

end Matrix
