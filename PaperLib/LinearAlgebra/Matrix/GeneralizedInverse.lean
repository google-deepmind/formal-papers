module

public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.Rank

import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Generalized Inverses and the Moore–Penrose Pseudoinverse of Matrices

This module develops the algebraic and rank-theoretic calculus of Penrose generalized inverses of
rectangular matrices, Frobenius's and Sylvester's rank inequalities, Rohde's rank characterization
of reflexive generalized inverses, uniqueness and universal existence of the Moore–Penrose
pseudoinverse over star-ordered fields (including `ℚ`, `ℝ`, and `ℂ`) via full-rank factorizations
(`TauCeti.LinearAlgebra.Matrix.Rank`), and concrete `2 × 2` separation witnesses distinguishing the
Penrose conditions.

## Main declarations

- `Matrix.IsInnerInverse`: Penrose `{1}`-inverse (`A * G * A = A`).
- `Matrix.IsOuterInverse`: Penrose `{2}`-inverse (`G * A * G = G`).
- `Matrix.IsReflexiveInverse`: Penrose `{1,2}`-inverse (`A * G * A = A ∧ G * A * G = G`).
- `Matrix.IsLeastSquaresInverse`: Penrose `{1,3}`-inverse (`A * G * A = A ∧ (A * G).IsHermitian`).
- `Matrix.IsMinNormInverse`: Penrose `{1,4}`-inverse (`A * G * A = A ∧ (G * A).IsHermitian`).
- `Matrix.IsMoorePenroseInverse`: Penrose `{1,2,3,4}`-inverse.
- `Matrix.rank_mul_add_rank_mul_le`: Frobenius's rank inequality
  `(A * B).rank + (B * C).rank ≤ B.rank + (A * B * C).rank`.
- `Matrix.rank_add_rank_le_card_add_rank_mul`: Sylvester's rank inequality
  `A.rank + B.rank ≤ Fintype.card m + (A * B).rank`.
- `Matrix.IsInnerInverse.rank_eq_iff_isReflexiveInverse`: Rohde's rank theorem characterizing
  reflexive `{1,2}`-inverses among inner `{1}`-inverses by `G.rank = A.rank`.
- `Matrix.isMoorePenroseInverse_of_full_rank_mul`: MacDuffee's closed-form Moore–Penrose inverse
  formula `R₀ᴴ * (R₀ * R₀ᴴ)⁻¹ * (Lᴴ * L)⁻¹ * Lᴴ` for any full-rank factorization `A = L * R₀`.
- `Matrix.pinv`: canonical Moore–Penrose pseudoinverse of any rectangular matrix over a
  star-ordered field, together with full-column-rank, full-row-rank, nonsingular, involution,
  conjugate-transpose, rank, and normal-equation identities.
-/

@[expose] public section

namespace Matrix

/-! ### Penrose generalized inverse predicates -/

section SemiringDefs

variable {m n R : Type*} [Semiring R] [Fintype m] [Fintype n]

/-- Over a semiring `R`, `G : Matrix n m R` is an *inner inverse* (Penrose `{1}`-inverse) of
`A : Matrix m n R` if `A * G * A = A`. -/
def IsInnerInverse (A : Matrix m n R) (G : Matrix n m R) : Prop :=
  A * G * A = A

/-- Definitional equivalence for `Matrix.IsInnerInverse`: `A * G * A = A`. -/
theorem isInnerInverse_def (A : Matrix m n R) (G : Matrix n m R) :
    IsInnerInverse A G ↔ A * G * A = A := Iff.rfl

/-- Characterization of `Matrix.IsInnerInverse A G` as `A * G * A = A`. -/
@[simp, grind =] theorem isInnerInverse_iff {A : Matrix m n R} {G : Matrix n m R} :
    IsInnerInverse A G ↔ A * G * A = A := Iff.rfl

/-- Unpacks `IsInnerInverse A G` as the matrix equation `A * G * A = A`. -/
theorem IsInnerInverse.mul_mul_eq_self {A : Matrix m n R} {G : Matrix n m R}
    (h : IsInnerInverse A G) : A * G * A = A := h

/-- Right-associated form `A * (G * A) = A` of `IsInnerInverse A G`. -/
theorem IsInnerInverse.mul_mul_assoc {A : Matrix m n R} {G : Matrix n m R}
    (h : IsInnerInverse A G) : A * (G * A) = A := by
  rw [← Matrix.mul_assoc, h.mul_mul_eq_self]

/-- Over a semiring `R`, `G : Matrix n m R` is an *outer inverse* (Penrose `{2}`-inverse) of
`A : Matrix m n R` if `G * A * G = G`. -/
def IsOuterInverse (A : Matrix m n R) (G : Matrix n m R) : Prop :=
  G * A * G = G

/-- Definitional equivalence for `Matrix.IsOuterInverse`: `G * A * G = G`. -/
theorem isOuterInverse_def (A : Matrix m n R) (G : Matrix n m R) :
    IsOuterInverse A G ↔ G * A * G = G := Iff.rfl

/-- Characterization of `Matrix.IsOuterInverse A G` as `G * A * G = G`. -/
@[simp, grind =] theorem isOuterInverse_iff {A : Matrix m n R} {G : Matrix n m R} :
    IsOuterInverse A G ↔ G * A * G = G := Iff.rfl

/-- `G` is an outer `{2}`-inverse of `A` if and only if `A` is an inner `{1}`-inverse of `G`. -/
theorem isOuterInverse_iff_isInnerInverse {A : Matrix m n R} {G : Matrix n m R} :
    IsOuterInverse A G ↔ IsInnerInverse G A := Iff.rfl

/-- Unpacks `IsOuterInverse A G` as the matrix equation `G * A * G = G`. -/
theorem IsOuterInverse.mul_mul_eq_right {A : Matrix m n R} {G : Matrix n m R}
    (h : IsOuterInverse A G) : G * A * G = G := h

/-- Views an outer `{2}`-inverse `G` of `A` as an inner `{1}`-inverse `A` of `G`. -/
theorem IsOuterInverse.isInnerInverse_symm {A : Matrix m n R} {G : Matrix n m R}
    (h : IsOuterInverse A G) : IsInnerInverse G A := h

/-- Views an inner `{1}`-inverse `G` of `A` as an outer `{2}`-inverse `A` of `G`. -/
theorem IsInnerInverse.isOuterInverse_symm {A : Matrix m n R} {G : Matrix n m R}
    (h : IsInnerInverse A G) : IsOuterInverse G A := h

/-- Over a semiring `R`, `G : Matrix n m R` is a *reflexive generalized inverse*
(Penrose `{1,2}`-inverse) of `A : Matrix m n R` if `A * G * A = A` and `G * A * G = G`. -/
def IsReflexiveInverse (A : Matrix m n R) (G : Matrix n m R) : Prop :=
  A * G * A = A ∧ G * A * G = G

/-- Definitional equivalence for `Matrix.IsReflexiveInverse`. -/
theorem isReflexiveInverse_def (A : Matrix m n R) (G : Matrix n m R) :
    IsReflexiveInverse A G ↔ A * G * A = A ∧ G * A * G = G := Iff.rfl

/-- Characterization of `Matrix.IsReflexiveInverse A G` as `A * G * A = A ∧ G * A * G = G`. -/
@[grind =] theorem isReflexiveInverse_iff {A : Matrix m n R} {G : Matrix n m R} :
    IsReflexiveInverse A G ↔ A * G * A = A ∧ G * A * G = G := Iff.rfl

/-- `G` is a reflexive `{1,2}`-inverse of `A` if and only if `G` is both an inner `{1}`-inverse
and an outer `{2}`-inverse of `A`. -/
theorem isReflexiveInverse_iff_inner_and_outer {A : Matrix m n R} {G : Matrix n m R} :
    IsReflexiveInverse A G ↔ IsInnerInverse A G ∧ IsOuterInverse A G := Iff.rfl

/-- Projects a reflexive `{1,2}`-inverse to an inner `{1}`-inverse. -/
theorem IsReflexiveInverse.isInnerInverse {A : Matrix m n R} {G : Matrix n m R}
    (h : IsReflexiveInverse A G) : IsInnerInverse A G := h.1

/-- Projects a reflexive `{1,2}`-inverse to an outer `{2}`-inverse. -/
theorem IsReflexiveInverse.isOuterInverse {A : Matrix m n R} {G : Matrix n m R}
    (h : IsReflexiveInverse A G) : IsOuterInverse A G := h.2

end SemiringDefs

section StarRingDefs

variable {m n R : Type*} [Semiring R] [StarRing R] [Fintype m] [Fintype n]

/-- Over a star-semiring `R`, `G : Matrix n m R` is a *least-squares generalized inverse*
(Penrose `{1,3}`-inverse) of `A : Matrix m n R` if `A * G * A = A` and `(A * G).IsHermitian`. -/
def IsLeastSquaresInverse (A : Matrix m n R) (G : Matrix n m R) : Prop :=
  A * G * A = A ∧ (A * G).IsHermitian

/-- Definitional equivalence for `Matrix.IsLeastSquaresInverse`. -/
theorem isLeastSquaresInverse_def (A : Matrix m n R) (G : Matrix n m R) :
    IsLeastSquaresInverse A G ↔ A * G * A = A ∧ (A * G).IsHermitian := Iff.rfl

/-- Characterization of `Matrix.IsLeastSquaresInverse A G` as
`A * G * A = A ∧ (A * G).IsHermitian`. -/
@[grind =] theorem isLeastSquaresInverse_iff {A : Matrix m n R} {G : Matrix n m R} :
    IsLeastSquaresInverse A G ↔ A * G * A = A ∧ (A * G).IsHermitian := Iff.rfl

/-- `G` is a least-squares `{1,3}`-inverse of `A` if and only if `G` is an inner `{1}`-inverse of
`A` and `A * G` is Hermitian. -/
theorem isLeastSquaresInverse_iff_inner_and_isHermitian {A : Matrix m n R} {G : Matrix n m R} :
    IsLeastSquaresInverse A G ↔ IsInnerInverse A G ∧ (A * G).IsHermitian := Iff.rfl

/-- Projects a least-squares `{1,3}`-inverse to an inner `{1}`-inverse. -/
theorem IsLeastSquaresInverse.isInnerInverse {A : Matrix m n R} {G : Matrix n m R}
    (h : IsLeastSquaresInverse A G) : IsInnerInverse A G := h.1

/-- For a least-squares `{1,3}`-inverse `G` of `A`, the range projector `A * G` is Hermitian. -/
theorem IsLeastSquaresInverse.isHermitian_mul_left {A : Matrix m n R} {G : Matrix n m R}
    (h : IsLeastSquaresInverse A G) : (A * G).IsHermitian := h.2

/-- Over a star-semiring `R`, `G : Matrix n m R` is a *minimum-norm generalized inverse*
(Penrose `{1,4}`-inverse) of `A : Matrix m n R` if `A * G * A = A` and `(G * A).IsHermitian`. -/
def IsMinNormInverse (A : Matrix m n R) (G : Matrix n m R) : Prop :=
  A * G * A = A ∧ (G * A).IsHermitian

/-- Definitional equivalence for `Matrix.IsMinNormInverse`. -/
theorem isMinNormInverse_def (A : Matrix m n R) (G : Matrix n m R) :
    IsMinNormInverse A G ↔ A * G * A = A ∧ (G * A).IsHermitian := Iff.rfl

/-- Characterization of `Matrix.IsMinNormInverse A G` as `A * G * A = A ∧ (G * A).IsHermitian`. -/
@[grind =] theorem isMinNormInverse_iff {A : Matrix m n R} {G : Matrix n m R} :
    IsMinNormInverse A G ↔ A * G * A = A ∧ (G * A).IsHermitian := Iff.rfl

/-- `G` is a minimum-norm `{1,4}`-inverse of `A` if and only if `G` is an inner `{1}`-inverse of
`A` and `G * A` is Hermitian. -/
theorem isMinNormInverse_iff_inner_and_isHermitian {A : Matrix m n R} {G : Matrix n m R} :
    IsMinNormInverse A G ↔ IsInnerInverse A G ∧ (G * A).IsHermitian := Iff.rfl

/-- Projects a minimum-norm `{1,4}`-inverse to an inner `{1}`-inverse. -/
theorem IsMinNormInverse.isInnerInverse {A : Matrix m n R} {G : Matrix n m R}
    (h : IsMinNormInverse A G) : IsInnerInverse A G := h.1

/-- For a minimum-norm `{1,4}`-inverse `G` of `A`, the row-space projector `G * A` is Hermitian. -/
theorem IsMinNormInverse.isHermitian_mul_right {A : Matrix m n R} {G : Matrix n m R}
    (h : IsMinNormInverse A G) : (G * A).IsHermitian := h.2

/-- Over a star-semiring `R`, `G : Matrix n m R` is a *Moore–Penrose inverse*
(Penrose `{1,2,3,4}`-inverse) of `A : Matrix m n R` if `A * G * A = A`, `G * A * G = G`,
`(A * G).IsHermitian`, and `(G * A).IsHermitian`. -/
def IsMoorePenroseInverse (A : Matrix m n R) (G : Matrix n m R) : Prop :=
  A * G * A = A ∧ G * A * G = G ∧ (A * G).IsHermitian ∧ (G * A).IsHermitian

/-- Definitional equivalence for `Matrix.IsMoorePenroseInverse`. -/
theorem isMoorePenroseInverse_def (A : Matrix m n R) (G : Matrix n m R) :
    IsMoorePenroseInverse A G ↔
      A * G * A = A ∧ G * A * G = G ∧ (A * G).IsHermitian ∧ (G * A).IsHermitian := Iff.rfl

/-- Characterization of `Matrix.IsMoorePenroseInverse A G` by the four Penrose equations. -/
@[grind =] theorem isMoorePenroseInverse_iff {A : Matrix m n R} {G : Matrix n m R} :
    IsMoorePenroseInverse A G ↔
      A * G * A = A ∧ G * A * G = G ∧ (A * G).IsHermitian ∧ (G * A).IsHermitian := Iff.rfl

/-- Projects a Moore–Penrose `{1,2,3,4}`-inverse to an inner `{1}`-inverse. -/
theorem IsMoorePenroseInverse.isInnerInverse {A : Matrix m n R} {G : Matrix n m R}
    (h : IsMoorePenroseInverse A G) : IsInnerInverse A G := h.1

/-- Projects a Moore–Penrose `{1,2,3,4}`-inverse to an outer `{2}`-inverse. -/
theorem IsMoorePenroseInverse.isOuterInverse {A : Matrix m n R} {G : Matrix n m R}
    (h : IsMoorePenroseInverse A G) : IsOuterInverse A G := h.2.1

/-- Projects a Moore–Penrose `{1,2,3,4}`-inverse to a reflexive `{1,2}`-inverse. -/
theorem IsMoorePenroseInverse.isReflexiveInverse {A : Matrix m n R} {G : Matrix n m R}
    (h : IsMoorePenroseInverse A G) : IsReflexiveInverse A G := ⟨h.1, h.2.1⟩

/-- Projects a Moore–Penrose `{1,2,3,4}`-inverse to a least-squares `{1,3}`-inverse. -/
theorem IsMoorePenroseInverse.isLeastSquaresInverse {A : Matrix m n R} {G : Matrix n m R}
    (h : IsMoorePenroseInverse A G) : IsLeastSquaresInverse A G := ⟨h.1, h.2.2.1⟩

/-- Projects a Moore–Penrose `{1,2,3,4}`-inverse to a minimum-norm `{1,4}`-inverse. -/
theorem IsMoorePenroseInverse.isMinNormInverse {A : Matrix m n R} {G : Matrix n m R}
    (h : IsMoorePenroseInverse A G) : IsMinNormInverse A G := ⟨h.1, h.2.2.2⟩

/-- For a Moore–Penrose inverse `G` of `A`, `A * G` is Hermitian. -/
theorem IsMoorePenroseInverse.isHermitian_mul_left {A : Matrix m n R} {G : Matrix n m R}
    (h : IsMoorePenroseInverse A G) : (A * G).IsHermitian := h.2.2.1

/-- For a Moore–Penrose inverse `G` of `A`, `G * A` is Hermitian. -/
theorem IsMoorePenroseInverse.isHermitian_mul_right {A : Matrix m n R} {G : Matrix n m R}
    (h : IsMoorePenroseInverse A G) : (G * A).IsHermitian := h.2.2.2

/-- A matrix `G` is a Moore–Penrose `{1,2,3,4}`-inverse of `A` if and only if it is simultaneously
a reflexive `{1,2}`-inverse, a least-squares `{1,3}`-inverse, and a minimum-norm `{1,4}`-inverse
of `A`. -/
theorem isMoorePenroseInverse_iff_reflexive_leastSquares_minNorm
    {A : Matrix m n R} {G : Matrix n m R} :
    IsMoorePenroseInverse A G ↔
      IsReflexiveInverse A G ∧ IsLeastSquaresInverse A G ∧ IsMinNormInverse A G :=
  ⟨fun h ↦ ⟨h.isReflexiveInverse, h.isLeastSquaresInverse, h.isMinNormInverse⟩,
    fun ⟨hr, hl, hm⟩ ↦ ⟨hr.1, hr.2, hl.2, hm.2⟩⟩

end StarRingDefs

/-! ### Algebraic calculus of Penrose inverses -/

section SemiringAlgebra

variable {m n R : Type*} [Semiring R] [Fintype m] [Fintype n]

/-- Every matrix `G : Matrix n m R` is an inner `{1}`-inverse of `0 : Matrix m n R`. -/
theorem isInnerInverse_zero (G : Matrix n m R) : IsInnerInverse (0 : Matrix m n R) G := by simp

/-- The zero matrix `0 : Matrix n m R` is an outer `{2}`-inverse of every `A : Matrix m n R`. -/
theorem isOuterInverse_zero (A : Matrix m n R) : IsOuterInverse A (0 : Matrix n m R) := by simp

/-- The zero matrix `0 : Matrix n m R` is a reflexive `{1,2}`-inverse of `0 : Matrix m n R`. -/
theorem isReflexiveInverse_zero : IsReflexiveInverse (0 : Matrix m n R) (0 : Matrix n m R) :=
  ⟨isInnerInverse_zero 0, isOuterInverse_zero 0⟩

/-- If `G` is an inner `{1}`-inverse of `A`, then `A * G` is an idempotent matrix. -/
theorem IsInnerInverse.isIdempotentElem_mul_left {A : Matrix m n R} {G : Matrix n m R}
    (h : IsInnerInverse A G) : IsIdempotentElem (A * G) := by
  rw [IsIdempotentElem, ← Matrix.mul_assoc, h.mul_mul_eq_self]

/-- If `G` is an inner `{1}`-inverse of `A`, then `G * A` is an idempotent matrix. -/
theorem IsInnerInverse.isIdempotentElem_mul_right {A : Matrix m n R} {G : Matrix n m R}
    (h : IsInnerInverse A G) : IsIdempotentElem (G * A) := by
  rw [IsIdempotentElem, Matrix.mul_assoc G A (G * A), ← Matrix.mul_assoc A G A,
    h.mul_mul_eq_self]

/-- If `G` is an outer `{2}`-inverse of `A`, then `A * G` is an idempotent matrix. -/
theorem IsOuterInverse.isIdempotentElem_mul_left {A : Matrix m n R} {G : Matrix n m R}
    (h : IsOuterInverse A G) : IsIdempotentElem (A * G) :=
  h.isInnerInverse_symm.isIdempotentElem_mul_right

/-- If `G` is an outer `{2}`-inverse of `A`, then `G * A` is an idempotent matrix. -/
theorem IsOuterInverse.isIdempotentElem_mul_right {A : Matrix m n R} {G : Matrix n m R}
    (h : IsOuterInverse A G) : IsIdempotentElem (G * A) :=
  h.isInnerInverse_symm.isIdempotentElem_mul_left

/-- Sandwiching `A` by any inner `{1}`-inverse `G` yields a reflexive `{1,2}`-inverse `G * A * G`
of `A`. -/
theorem IsInnerInverse.isReflexiveInverse_mul_mul {A : Matrix m n R} {G : Matrix n m R}
    (h : IsInnerInverse A G) : IsReflexiveInverse A (G * A * G) := by
  refine ⟨?_, ?_⟩
  · calc A * (G * A * G) * A
        = (A * G * A) * G * A := by simp only [Matrix.mul_assoc]
      _ = A := by rw [h.mul_mul_eq_self, h.mul_mul_eq_self]
  · calc (G * A * G) * A * (G * A * G)
        = G * (A * G * A) * (G * A * G) := by simp only [Matrix.mul_assoc]
      _ = G * A * (G * A * G) := by rw [h.mul_mul_eq_self]
      _ = G * (A * G * A) * G := by simp only [Matrix.mul_assoc]
      _ = G * A * G := by rw [h.mul_mul_eq_self]

/-- Symmetry of reflexive `{1,2}`-inverses: if `G` is a reflexive inverse of `A`, then `A` is a
reflexive inverse of `G`. -/
theorem IsReflexiveInverse.symm {A : Matrix m n R} {G : Matrix n m R}
    (h : IsReflexiveInverse A G) : IsReflexiveInverse G A := ⟨h.2, h.1⟩

/-- The reflexive `{1,2}`-inverse relation is symmetric. -/
theorem isReflexiveInverse_comm {A : Matrix m n R} {G : Matrix n m R} :
    IsReflexiveInverse A G ↔ IsReflexiveInverse G A :=
  ⟨IsReflexiveInverse.symm, IsReflexiveInverse.symm⟩

/-- Consistency criterion for linear systems via an inner `{1}`-inverse: over a semiring `R`, if
`G` is an inner inverse of `A`, then `A *ᵥ x = b` is solvable if and only if `x = G *ᵥ b` is a
solution. -/
theorem IsInnerInverse.exists_mulVec_eq_iff {A : Matrix m n R} {G : Matrix n m R}
    (h : IsInnerInverse A G) {b : m → R} :
    (∃ x : n → R, A *ᵥ x = b) ↔ A *ᵥ (G *ᵥ b) = b := by
  refine ⟨?_, fun hb ↦ ⟨G *ᵥ b, hb⟩⟩
  rintro ⟨x, rfl⟩
  simp only [mulVec_mulVec, ← Matrix.mul_assoc, h.mul_mul_eq_self]

end SemiringAlgebra

section SemiringOneAlgebra

variable {n R : Type*} [Semiring R] [Fintype n] [DecidableEq n]

/-- Over a semiring `R`, `1 : Matrix n n R` is an inner `{1}`-inverse of itself. -/
theorem isInnerInverse_one : IsInnerInverse (1 : Matrix n n R) (1 : Matrix n n R) := by simp

/-- Over a semiring `R`, `1 : Matrix n n R` is an outer `{2}`-inverse of itself. -/
theorem isOuterInverse_one : IsOuterInverse (1 : Matrix n n R) (1 : Matrix n n R) := by simp

/-- Over a semiring `R`, `1 : Matrix n n R` is a reflexive `{1,2}`-inverse of itself. -/
theorem isReflexiveInverse_one : IsReflexiveInverse (1 : Matrix n n R) (1 : Matrix n n R) :=
  ⟨isInnerInverse_one, isOuterInverse_one⟩

end SemiringOneAlgebra

section RingAlgebra

variable {m n R : Type*} [Ring R] [Fintype m] [Fintype n]

/-- Affine parametrization of the solution set of a consistent linear system `A *ᵥ x = b` over a
ring `R` using an inner `{1}`-inverse `G` of `A`. -/
theorem IsInnerInverse.mulVec_eq_iff_exists {A : Matrix m n R} {G : Matrix n m R}
    (h : IsInnerInverse A G) {b : m → R} (hb : A *ᵥ (G *ᵥ b) = b) {x : n → R} :
    A *ᵥ x = b ↔ ∃ z : n → R, x = G *ᵥ b + (z - G *ᵥ (A *ᵥ z)) := by
  refine ⟨fun hx ↦ ⟨x, ?_⟩, ?_⟩
  · rw [hx, add_comm (G *ᵥ b), sub_add_cancel]
  · rintro ⟨z, rfl⟩
    rw [mulVec_add, hb, mulVec_sub, mulVec_mulVec, mulVec_mulVec, h.mul_mul_eq_self, sub_self,
      add_zero]

end RingAlgebra

section CommSemiringTranspose

variable {m n R : Type*} [CommSemiring R] [Fintype m] [Fintype n]

/-- Over a commutative semiring `R`, transposing preserves `IsInnerInverse`. -/
theorem IsInnerInverse.transpose {A : Matrix m n R} {G : Matrix n m R}
    (h : IsInnerInverse A G) : IsInnerInverse Aᵀ Gᵀ := by
  rw [isInnerInverse_iff, ← transpose_mul, ← transpose_mul, ← Matrix.mul_assoc,
    h.mul_mul_eq_self]

/-- Over a commutative semiring `R`, `Gᵀ` is an inner `{1}`-inverse of `Aᵀ` if and only if `G` is
an inner `{1}`-inverse of `A`. -/
theorem isInnerInverse_transpose_iff {A : Matrix m n R} {G : Matrix n m R} :
    IsInnerInverse Aᵀ Gᵀ ↔ IsInnerInverse A G :=
  ⟨fun h ↦ by simpa only [transpose_transpose] using h.transpose, IsInnerInverse.transpose⟩

/-- Over a commutative semiring `R`, `Gᵀ` is an outer `{2}`-inverse of `Aᵀ` if and only if `G` is
an outer `{2}`-inverse of `A`. -/
theorem isOuterInverse_transpose_iff {A : Matrix m n R} {G : Matrix n m R} :
    IsOuterInverse Aᵀ Gᵀ ↔ IsOuterInverse A G := by
  rw [isOuterInverse_iff_isInnerInverse, isInnerInverse_transpose_iff,
    ← isOuterInverse_iff_isInnerInverse]

/-- Over a commutative semiring `R`, `Gᵀ` is a reflexive `{1,2}`-inverse of `Aᵀ` if and only if
`G` is a reflexive `{1,2}`-inverse of `A`. -/
theorem isReflexiveInverse_transpose_iff {A : Matrix m n R} {G : Matrix n m R} :
    IsReflexiveInverse Aᵀ Gᵀ ↔ IsReflexiveInverse A G := by
  rw [isReflexiveInverse_iff_inner_and_outer, isInnerInverse_transpose_iff,
    isOuterInverse_transpose_iff, ← isReflexiveInverse_iff_inner_and_outer]

end CommSemiringTranspose

section StarRingAlgebra

variable {m n R : Type*} [Semiring R] [StarRing R] [Fintype m] [Fintype n]

/-- The zero matrix `0 : Matrix n m R` is the Moore–Penrose inverse of `0 : Matrix m n R`. -/
theorem isMoorePenroseInverse_zero :
    IsMoorePenroseInverse (0 : Matrix m n R) (0 : Matrix n m R) := by
  rw [isMoorePenroseInverse_iff]
  simp

/-- Symmetry of the Moore–Penrose `{1,2,3,4}`-inverse relation. -/
theorem IsMoorePenroseInverse.symm {A : Matrix m n R} {G : Matrix n m R}
    (h : IsMoorePenroseInverse A G) : IsMoorePenroseInverse G A := ⟨h.2.1, h.1, h.2.2.2, h.2.2.1⟩

/-- `G` is a Moore–Penrose inverse of `A` if and only if `A` is a Moore–Penrose inverse of `G`. -/
theorem isMoorePenroseInverse_comm {A : Matrix m n R} {G : Matrix n m R} :
    IsMoorePenroseInverse A G ↔ IsMoorePenroseInverse G A :=
  ⟨IsMoorePenroseInverse.symm, IsMoorePenroseInverse.symm⟩

/-- Over a star-semiring `R`, conjugate transposition preserves `IsInnerInverse`. -/
theorem IsInnerInverse.conjTranspose {A : Matrix m n R} {G : Matrix n m R}
    (h : IsInnerInverse A G) : IsInnerInverse Aᴴ Gᴴ := by
  rw [isInnerInverse_iff, ← conjTranspose_mul, ← conjTranspose_mul, ← Matrix.mul_assoc,
    h.mul_mul_eq_self]

/-- `Gᴴ` is an inner `{1}`-inverse of `Aᴴ` if and only if `G` is an inner `{1}`-inverse of `A`. -/
theorem isInnerInverse_conjTranspose_iff {A : Matrix m n R} {G : Matrix n m R} :
    IsInnerInverse Aᴴ Gᴴ ↔ IsInnerInverse A G :=
  ⟨fun h ↦ by simpa only [conjTranspose_conjTranspose] using h.conjTranspose,
    IsInnerInverse.conjTranspose⟩

/-- `Gᴴ` is an outer `{2}`-inverse of `Aᴴ` if and only if `G` is an outer `{2}`-inverse of `A`. -/
theorem isOuterInverse_conjTranspose_iff {A : Matrix m n R} {G : Matrix n m R} :
    IsOuterInverse Aᴴ Gᴴ ↔ IsOuterInverse A G := by
  rw [isOuterInverse_iff_isInnerInverse, isInnerInverse_conjTranspose_iff,
    ← isOuterInverse_iff_isInnerInverse]

/-- `Gᴴ` is a reflexive `{1,2}`-inverse of `Aᴴ` if and only if `G` is a reflexive `{1,2}`-inverse
of `A`. -/
theorem isReflexiveInverse_conjTranspose_iff {A : Matrix m n R} {G : Matrix n m R} :
    IsReflexiveInverse Aᴴ Gᴴ ↔ IsReflexiveInverse A G := by
  rw [isReflexiveInverse_iff_inner_and_outer, isInnerInverse_conjTranspose_iff,
    isOuterInverse_conjTranspose_iff, ← isReflexiveInverse_iff_inner_and_outer]

/-- Conjugate-transpose duality exchanges least-squares `{1,3}`-inverses and minimum-norm
`{1,4}`-inverses: `Gᴴ` is a `{1,3}`-inverse of `Aᴴ` if and only if `G` is a `{1,4}`-inverse of
`A`. -/
theorem isLeastSquaresInverse_conjTranspose_iff {A : Matrix m n R} {G : Matrix n m R} :
    IsLeastSquaresInverse Aᴴ Gᴴ ↔ IsMinNormInverse A G := by
  rw [isLeastSquaresInverse_iff_inner_and_isHermitian, isInnerInverse_conjTranspose_iff,
    ← conjTranspose_mul, isHermitian_conjTranspose_iff,
    ← isMinNormInverse_iff_inner_and_isHermitian]

/-- Conjugate-transpose duality exchanges minimum-norm `{1,4}`-inverses and least-squares
`{1,3}`-inverses: `Gᴴ` is a `{1,4}`-inverse of `Aᴴ` if and only if `G` is a `{1,3}`-inverse of
`A`. -/
theorem isMinNormInverse_conjTranspose_iff {A : Matrix m n R} {G : Matrix n m R} :
    IsMinNormInverse Aᴴ Gᴴ ↔ IsLeastSquaresInverse A G := by
  rw [isMinNormInverse_iff_inner_and_isHermitian, isInnerInverse_conjTranspose_iff,
    ← conjTranspose_mul, isHermitian_conjTranspose_iff,
    ← isLeastSquaresInverse_iff_inner_and_isHermitian]

/-- `Gᴴ` is a Moore–Penrose `{1,2,3,4}`-inverse of `Aᴴ` if and only if `G` is a Moore–Penrose
`{1,2,3,4}`-inverse of `A`. -/
theorem isMoorePenroseInverse_conjTranspose_iff {A : Matrix m n R} {G : Matrix n m R} :
    IsMoorePenroseInverse Aᴴ Gᴴ ↔ IsMoorePenroseInverse A G := by
  rw [isMoorePenroseInverse_iff_reflexive_leastSquares_minNorm,
    isReflexiveInverse_conjTranspose_iff, isLeastSquaresInverse_conjTranspose_iff,
    isMinNormInverse_conjTranspose_iff,
    isMoorePenroseInverse_iff_reflexive_leastSquares_minNorm]
  exact and_congr_right' and_comm

/-- Every least-squares `{1,3}`-inverse `G` of `A` satisfies the normal-equation matrix identity
`Aᴴ * A * G = Aᴴ`. -/
theorem IsLeastSquaresInverse.conjTranspose_mul_self_mul {A : Matrix m n R} {G : Matrix n m R}
    (h : IsLeastSquaresInverse A G) : Aᴴ * A * G = Aᴴ :=
  calc Aᴴ * A * G
      = Aᴴ * (A * G) := Matrix.mul_assoc Aᴴ A G
    _ = Aᴴ * (A * G)ᴴ := congrArg (Aᴴ * ·) h.isHermitian_mul_left.eq.symm
    _ = (A * G * A)ᴴ := (conjTranspose_mul (A * G) A).symm
    _ = Aᴴ := congrArg conjTranspose h.isInnerInverse.mul_mul_eq_self

end StarRingAlgebra

section StarRingOneAlgebra

variable {n R : Type*} [Semiring R] [StarRing R] [Fintype n] [DecidableEq n]

/-- The identity matrix `1 : Matrix n n R` is its own Moore–Penrose inverse. -/
theorem isMoorePenroseInverse_one :
    IsMoorePenroseInverse (1 : Matrix n n R) (1 : Matrix n n R) := by
  rw [isMoorePenroseInverse_iff]
  simp

end StarRingOneAlgebra

section NonsingularUnit

variable {n R : Type*} [CommRing R] [Fintype n] [DecidableEq n]

/-- For an invertible square matrix `A : Matrix n n R` over a commutative ring `R`, its unique
inner `{1}`-inverse is its nonsingular inverse `A⁻¹`. -/
theorem isInnerInverse_iff_eq_inv {A G : Matrix n n R} (hA : IsUnit A) :
    IsInnerInverse A G ↔ G = A⁻¹ := by
  have hdet : IsUnit A.det := (isUnit_iff_isUnit_det A).mp hA
  refine ⟨fun h ↦ ?_, ?_⟩
  · calc G = 1 * G * 1 := by rw [Matrix.one_mul, Matrix.mul_one]
      _ = (A⁻¹ * A) * G * (A * A⁻¹) := by rw [A.nonsing_inv_mul hdet, A.mul_nonsing_inv hdet]
      _ = A⁻¹ * (A * G * A) * A⁻¹ := by simp only [Matrix.mul_assoc]
      _ = A⁻¹ * A * A⁻¹ := by rw [h.mul_mul_eq_self]
      _ = A⁻¹ := by rw [A.nonsing_inv_mul hdet, Matrix.one_mul]
  · rintro rfl
    rw [isInnerInverse_iff, A.mul_nonsing_inv hdet, Matrix.one_mul]

/-- For an invertible square matrix `A : Matrix n n R` over a commutative star-ring `R`, the
nonsingular inverse `A⁻¹` is a Moore–Penrose `{1,2,3,4}`-inverse of `A`. -/
theorem IsUnit.isMoorePenroseInverse_inv [StarRing R] {A : Matrix n n R} (hA : IsUnit A) :
    IsMoorePenroseInverse A A⁻¹ := by
  have hdet : IsUnit A.det := (isUnit_iff_isUnit_det A).mp hA
  rw [isMoorePenroseInverse_iff, A.mul_nonsing_inv hdet, A.nonsing_inv_mul hdet,
    Matrix.one_mul, Matrix.one_mul]
  exact ⟨rfl, rfl, isHermitian_one, isHermitian_one⟩

end NonsingularUnit

/-! ### Frobenius, Sylvester, and Rohde rank theorems -/

section RankInequalities

private lemma range_domRestrict_mulVecLin {K l m q : Type*} [Field K] [Fintype m] [Fintype q]
    (M₁ : Matrix l m K) (M₂ : Matrix m q K) :
    LinearMap.range (M₁.mulVecLin.domRestrict (LinearMap.range M₂.mulVecLin)) =
      LinearMap.range (M₁ * M₂).mulVecLin := by
  ext y
  simp only [LinearMap.mem_range, LinearMap.domRestrict_apply, Subtype.exists, mulVecLin_apply]
  refine ⟨fun ⟨_, ⟨v, rfl⟩, hv⟩ ↦ ⟨v, by rwa [← mulVec_mulVec]⟩,
    fun ⟨v, hv⟩ ↦ ⟨M₂ *ᵥ v, ⟨v, rfl⟩, by rwa [mulVec_mulVec]⟩⟩

/-- **Frobenius's rank inequality.** Over a field `K`, for composable matrices `A : Matrix l m K`,
`B : Matrix m n K`, and `C : Matrix n p K`, one has
`(A * B).rank + (B * C).rank ≤ B.rank + (A * B * C).rank`. -/
theorem rank_mul_add_rank_mul_le {K l m n p : Type*} [Field K] [Fintype m] [Fintype n]
    [Finite p] (A : Matrix l m K) (B : Matrix m n K) (C : Matrix n p K) :
    (A * B).rank + (B * C).rank ≤ B.rank + (A * B * C).rank := by
  have := Fintype.ofFinite p
  let f : (m → K) →ₗ[K] (l → K) := A.mulVecLin
  let U : Submodule K (m → K) := LinearMap.range B.mulVecLin
  let W : Submodule K (m → K) := LinearMap.range (B * C).mulVecLin
  have hWU : W ≤ U := by
    change LinearMap.range (B * C).mulVecLin ≤ LinearMap.range B.mulVecLin
    rw [mulVecLin_mul]
    exact LinearMap.range_comp_le_range C.mulVecLin B.mulVecLin
  have hrU : Module.finrank K (LinearMap.range (f.domRestrict U)) = (A * B).rank := by
    rw [range_domRestrict_mulVecLin A B, finrank_range_mulVecLin]
  have hrW : Module.finrank K (LinearMap.range (f.domRestrict W)) = (A * B * C).rank := by
    rw [range_domRestrict_mulVecLin A (B * C), ← Matrix.mul_assoc, finrank_range_mulVecLin]
  have hU := (f.domRestrict U).finrank_range_add_finrank_ker
  have hW := (f.domRestrict W).finrank_range_add_finrank_ker
  have hker : Module.finrank K (LinearMap.ker (f.domRestrict W)) ≤
      Module.finrank K (LinearMap.ker (f.domRestrict U)) := by
    rw [← Submodule.finrank_map_subtype_eq W (LinearMap.ker (f.domRestrict W)),
      ← Submodule.finrank_map_subtype_eq U (LinearMap.ker (f.domRestrict U))]
    refine Submodule.finrank_mono ?_
    rintro _ ⟨⟨x, hxW⟩, hxker, rfl⟩
    refine ⟨⟨x, hWU hxW⟩, ?_, rfl⟩
    simpa only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.domRestrict_apply] using hxker
  have hUrank : Module.finrank K U = B.rank := finrank_range_mulVecLin B
  have hWrank : Module.finrank K W = (B * C).rank := finrank_range_mulVecLin (B * C)
  rw [hrU, hUrank] at hU
  rw [hrW, hWrank] at hW
  omega

/-- **Sylvester's rank inequality.** Over a field `K`, for `A : Matrix l m K` and
`B : Matrix m n K`, one has `A.rank + B.rank ≤ Fintype.card m + (A * B).rank`. -/
theorem rank_add_rank_le_card_add_rank_mul {K l m n : Type*} [Field K] [Fintype m] [Finite n]
    (A : Matrix l m K) (B : Matrix m n K) :
    A.rank + B.rank ≤ Fintype.card m + (A * B).rank := by
  classical
  simpa only [Matrix.mul_one, Matrix.one_mul, Matrix.rank_one] using
    rank_mul_add_rank_mul_le A (1 : Matrix m m K) B

end RankInequalities

section RohdeRank

variable {m n R : Type*} [CommSemiring R] [StrongRankCondition R] [Fintype m] [Fintype n]

/-- If `G` is an inner `{1}`-inverse of `A`, then `(A * G).rank = A.rank`. -/
theorem IsInnerInverse.rank_mul_left {A : Matrix m n R} {G : Matrix n m R}
    (h : IsInnerInverse A G) : (A * G).rank = A.rank :=
  le_antisymm (rank_mul_le_left A G) <| by
    simpa only [h.mul_mul_eq_self] using rank_mul_le_left (A * G) A

/-- If `G` is an inner `{1}`-inverse of `A`, then `(G * A).rank = A.rank`. -/
theorem IsInnerInverse.rank_mul_right {A : Matrix m n R} {G : Matrix n m R}
    (h : IsInnerInverse A G) : (G * A).rank = A.rank :=
  le_antisymm (rank_mul_le_right G A) <| by
    simpa only [← Matrix.mul_assoc, h.mul_mul_eq_self] using rank_mul_le_right A (G * A)

/-- If `G` is an inner `{1}`-inverse of `A`, then `A.rank ≤ G.rank`. -/
theorem IsInnerInverse.rank_le {A : Matrix m n R} {G : Matrix n m R}
    (h : IsInnerInverse A G) : A.rank ≤ G.rank :=
  h.rank_mul_left ▸ rank_mul_le_right A G

/-- If `G` is an outer `{2}`-inverse of `A`, then `G.rank ≤ A.rank`. -/
theorem IsOuterInverse.rank_le {A : Matrix m n R} {G : Matrix n m R}
    (h : IsOuterInverse A G) : G.rank ≤ A.rank :=
  h.isInnerInverse_symm.rank_le

/-- Every reflexive `{1,2}`-inverse `G` of `A` has the same rank as `A`. -/
theorem IsReflexiveInverse.rank_eq {A : Matrix m n R} {G : Matrix n m R}
    (h : IsReflexiveInverse A G) : G.rank = A.rank :=
  le_antisymm h.isOuterInverse.rank_le h.isInnerInverse.rank_le

end RohdeRank

section RohdeField

variable {K m n : Type*} [Field K] [Fintype m] [Fintype n]

/-- **Rohde's rank theorem.** Over a field `K`, an inner `{1}`-inverse `G` of `A` has rank equal
to `A.rank` if and only if `G` is a reflexive `{1,2}`-inverse of `A`. -/
theorem IsInnerInverse.rank_eq_iff_isReflexiveInverse {A : Matrix m n K} {G : Matrix n m K}
    (h : IsInnerInverse A G) :
    G.rank = A.rank ↔ IsReflexiveInverse A G := by
  refine ⟨fun hrank ↦ ⟨h, ?_⟩, IsReflexiveInverse.rank_eq⟩
  let U : Submodule K (n → K) := LinearMap.range G.mulVecLin
  let f : U →ₗ[K] (m → K) := A.mulVecLin.domRestrict U
  have hrf : Module.finrank K (LinearMap.range f) = A.rank := by
    rw [range_domRestrict_mulVecLin A G, finrank_range_mulVecLin, h.rank_mul_left]
  have hUf : Module.finrank K U = A.rank := by
    rwa [finrank_range_mulVecLin]
  have hsum := f.finrank_range_add_finrank_ker
  rw [hrf, hUf] at hsum
  have hker0 : Module.finrank K (LinearMap.ker f) = 0 := by omega
  have hker : LinearMap.ker f = ⊥ := Submodule.finrank_eq_zero.mp hker0
  classical
  refine Matrix.mulVecLin_injective (LinearMap.ext fun x ↦ ?_)
  simp only [Matrix.mulVecLin_apply]
  have hvU : (G * A * G) *ᵥ x - G *ᵥ x ∈ U := by
    refine ⟨(A * G) *ᵥ x - x, ?_⟩
    rw [mulVecLin_apply, mulVec_sub, mulVec_mulVec, ← Matrix.mul_assoc]
  have hvker : (⟨(G * A * G) *ᵥ x - G *ᵥ x, hvU⟩ : U) ∈ LinearMap.ker f := by
    rw [LinearMap.mem_ker, LinearMap.domRestrict_apply, mulVecLin_apply, mulVec_sub,
      mulVec_mulVec, mulVec_mulVec, ← Matrix.mul_assoc A (G * A) G, ← Matrix.mul_assoc A G A,
      h.mul_mul_eq_self, sub_self]
  rw [hker, Submodule.mem_bot] at hvker
  exact sub_eq_zero.mp (congrArg Subtype.val hvker)

end RohdeField

/-! ### Uniqueness, full-rank factorization, and canonical `pinv` over star-ordered fields -/

section StarOrderedField

variable {R m n : Type*} [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R]
  [Fintype m] [Fintype n]

/-- **Range-projector uniqueness.** Over a star-ordered field `R`, any two least-squares
`{1,3}`-inverses `G₁` and `G₂` of `A` induce the same Hermitian range projector
`A * G₁ = A * G₂`. -/
theorem IsLeastSquaresInverse.mul_eq {A : Matrix m n R} {G₁ G₂ : Matrix n m R}
    (h₁ : IsLeastSquaresInverse A G₁) (h₂ : IsLeastSquaresInverse A G₂) :
    A * G₁ = A * G₂ := by
  let D : Matrix m m R := A * G₁ - A * G₂
  have hDH : D.IsHermitian := h₁.isHermitian_mul_left.sub h₂.isHermitian_mul_left
  have hDA : D * A = 0 := by
    rw [Matrix.sub_mul, h₁.isInnerInverse.mul_mul_eq_self, h₂.isInnerInverse.mul_mul_eq_self,
      sub_self]
  have hAD : Aᴴ * D = 0 := by
    simpa only [conjTranspose_mul, hDH.eq, conjTranspose_zero] using congrArg conjTranspose hDA
  have hDD : Dᴴ * D = 0 := by
    calc Dᴴ * D
        = (G₁ᴴ * Aᴴ - G₂ᴴ * Aᴴ) * D := by
            rw [conjTranspose_sub, conjTranspose_mul, conjTranspose_mul]
      _ = G₁ᴴ * (Aᴴ * D) - G₂ᴴ * (Aᴴ * D) := by
            rw [Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_assoc]
      _ = 0 := by rw [hAD, Matrix.mul_zero, Matrix.mul_zero, sub_self]
  exact sub_eq_zero.mp (conjTranspose_mul_self_eq_zero.mp hDD)

/-- **Row-space-projector uniqueness.** Over a star-ordered field `R`, any two minimum-norm
`{1,4}`-inverses `G₁` and `G₂` of `A` induce the same Hermitian row-space projector
`G₁ * A = G₂ * A`. -/
theorem IsMinNormInverse.mul_eq {A : Matrix m n R} {G₁ G₂ : Matrix n m R}
    (h₁ : IsMinNormInverse A G₁) (h₂ : IsMinNormInverse A G₂) :
    G₁ * A = G₂ * A := by
  have h := (isLeastSquaresInverse_conjTranspose_iff.mpr h₁).mul_eq
    (isLeastSquaresInverse_conjTranspose_iff.mpr h₂)
  simpa only [conjTranspose_mul, conjTranspose_conjTranspose] using congrArg conjTranspose h

/-- **Uniqueness of the Moore–Penrose inverse.** Over a star-ordered field `R`, every matrix
`A : Matrix m n R` admits at most one Moore–Penrose `{1,2,3,4}`-inverse. -/
theorem IsMoorePenroseInverse.eq {A : Matrix m n R} {G₁ G₂ : Matrix n m R}
    (h₁ : IsMoorePenroseInverse A G₁) (h₂ : IsMoorePenroseInverse A G₂) :
    G₁ = G₂ :=
  calc G₁ = G₁ * A * G₁ := h₁.isOuterInverse.mul_mul_eq_right.symm
    _ = G₂ * A * G₁ := by rw [h₁.isMinNormInverse.mul_eq h₂.isMinNormInverse]
    _ = G₂ * (A * G₁) := by rw [Matrix.mul_assoc]
    _ = G₂ * (A * G₂) := by rw [h₁.isLeastSquaresInverse.mul_eq h₂.isLeastSquaresInverse]
    _ = G₂ * A * G₂ := by rw [← Matrix.mul_assoc]
    _ = G₂ := h₂.isOuterInverse.mul_mul_eq_right

/-- Over a star-ordered field `R`, the Gram matrix `Lᴴ * L` is a unit if and only if `L.mulVec` is
injective. -/
theorem isUnit_conjTranspose_mul_self_iff_mulVec_injective [DecidableEq n] (L : Matrix m n R) :
    IsUnit (Lᴴ * L) ↔ Function.Injective L.mulVec := by
  rw [← mulVec_injective_iff_isUnit, ← rank_eq_card_iff_mulVec_injective,
    ← rank_eq_card_iff_mulVec_injective, rank_conjTranspose_mul_self]

/-- Over a star-ordered field `R`, the Gram matrix `Lᴴ * L` is a unit if and only if `L` has full
column rank `L.rank = Fintype.card n`. -/
theorem isUnit_conjTranspose_mul_self_iff_rank_eq_card [DecidableEq n] (L : Matrix m n R) :
    IsUnit (Lᴴ * L) ↔ L.rank = Fintype.card n := by
  rw [isUnit_conjTranspose_mul_self_iff_mulVec_injective, rank_eq_card_iff_mulVec_injective]

/-- Over a star-ordered field `R`, the dual Gram matrix `R₀ * R₀ᴴ` is a unit if and only if `R₀`
has full row rank `R₀.rank = Fintype.card m`. -/
theorem isUnit_self_mul_conjTranspose_iff_rank_eq_card [DecidableEq m] (R₀ : Matrix m n R) :
    IsUnit (R₀ * R₀ᴴ) ↔ R₀.rank = Fintype.card m := by
  simpa only [conjTranspose_conjTranspose, rank_conjTranspose] using
    isUnit_conjTranspose_mul_self_iff_rank_eq_card R₀ᴴ

/-- Over a star-ordered field `R`, the dual Gram matrix `R₀ * R₀ᴴ` is a unit if and only if
`R₀.vecMul` is injective. -/
theorem isUnit_self_mul_conjTranspose_iff_vecMul_injective [DecidableEq m] (R₀ : Matrix m n R) :
    IsUnit (R₀ * R₀ᴴ) ↔ Function.Injective R₀.vecMul := by
  rw [isUnit_self_mul_conjTranspose_iff_rank_eq_card, rank_eq_card_iff_vecMul_injective]

/-- **MacDuffee's full-rank factorization formula.** Over a star-ordered field `R`, if
`A = L * R₀` where `L : Matrix m k R` has full column rank `Fintype.card k` and
`R₀ : Matrix k n R` has full row rank `Fintype.card k`, then both `Lᴴ * L` and `R₀ * R₀ᴴ` are
invertible and `R₀ᴴ * (R₀ * R₀ᴴ)⁻¹ * (Lᴴ * L)⁻¹ * Lᴴ` is the Moore–Penrose inverse of `A`. -/
theorem isMoorePenroseInverse_of_full_rank_mul {k : Type*} [Fintype k] [DecidableEq k]
    {A : Matrix m n R} {L : Matrix m k R} {R₀ : Matrix k n R}
    (hA : A = L * R₀) (hL : L.rank = Fintype.card k) (hR₀ : R₀.rank = Fintype.card k) :
    IsMoorePenroseInverse A (R₀ᴴ * (R₀ * R₀ᴴ)⁻¹ * (Lᴴ * L)⁻¹ * Lᴴ) := by
  subst hA
  have hP : IsUnit (Lᴴ * L).det :=
    (isUnit_iff_isUnit_det _).mp ((isUnit_conjTranspose_mul_self_iff_rank_eq_card L).mpr hL)
  have hQ : IsUnit (R₀ * R₀ᴴ).det :=
    (isUnit_iff_isUnit_det _).mp ((isUnit_self_mul_conjTranspose_iff_rank_eq_card R₀).mpr hR₀)
  have hPP : (Lᴴ * L) * (Lᴴ * L)⁻¹ = 1 := (Lᴴ * L).mul_nonsing_inv hP
  have hP'P : (Lᴴ * L)⁻¹ * (Lᴴ * L) = 1 := (Lᴴ * L).nonsing_inv_mul hP
  have hQQ : (R₀ * R₀ᴴ) * (R₀ * R₀ᴴ)⁻¹ = 1 := (R₀ * R₀ᴴ).mul_nonsing_inv hQ
  have hQ'Q : (R₀ * R₀ᴴ)⁻¹ * (R₀ * R₀ᴴ) = 1 := (R₀ * R₀ᴴ).nonsing_inv_mul hQ
  have hAG : (L * R₀) * (R₀ᴴ * (R₀ * R₀ᴴ)⁻¹ * (Lᴴ * L)⁻¹ * Lᴴ) = L * (Lᴴ * L)⁻¹ * Lᴴ := by
    calc (L * R₀) * (R₀ᴴ * (R₀ * R₀ᴴ)⁻¹ * (Lᴴ * L)⁻¹ * Lᴴ)
        = L * ((R₀ * R₀ᴴ) * (R₀ * R₀ᴴ)⁻¹) * (Lᴴ * L)⁻¹ * Lᴴ := by simp only [Matrix.mul_assoc]
      _ = L * (Lᴴ * L)⁻¹ * Lᴴ := by rw [hQQ, Matrix.mul_one]
  have hGA : (R₀ᴴ * (R₀ * R₀ᴴ)⁻¹ * (Lᴴ * L)⁻¹ * Lᴴ) * (L * R₀) = R₀ᴴ * (R₀ * R₀ᴴ)⁻¹ * R₀ := by
    calc (R₀ᴴ * (R₀ * R₀ᴴ)⁻¹ * (Lᴴ * L)⁻¹ * Lᴴ) * (L * R₀)
        = R₀ᴴ * (R₀ * R₀ᴴ)⁻¹ * ((Lᴴ * L)⁻¹ * (Lᴴ * L)) * R₀ := by simp only [Matrix.mul_assoc]
      _ = R₀ᴴ * (R₀ * R₀ᴴ)⁻¹ * R₀ := by rw [hP'P, Matrix.mul_one]
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc (L * R₀) * (R₀ᴴ * (R₀ * R₀ᴴ)⁻¹ * (Lᴴ * L)⁻¹ * Lᴴ) * (L * R₀)
        = (L * (Lᴴ * L)⁻¹ * Lᴴ) * (L * R₀) := by rw [hAG]
      _ = L * ((Lᴴ * L)⁻¹ * (Lᴴ * L)) * R₀ := by simp only [Matrix.mul_assoc]
      _ = L * R₀ := by rw [hP'P, Matrix.mul_one]
  · calc (R₀ᴴ * (R₀ * R₀ᴴ)⁻¹ * (Lᴴ * L)⁻¹ * Lᴴ) * (L * R₀) *
          (R₀ᴴ * (R₀ * R₀ᴴ)⁻¹ * (Lᴴ * L)⁻¹ * Lᴴ)
        = (R₀ᴴ * (R₀ * R₀ᴴ)⁻¹ * R₀) * (R₀ᴴ * (R₀ * R₀ᴴ)⁻¹ * (Lᴴ * L)⁻¹ * Lᴴ) := by rw [hGA]
      _ = R₀ᴴ * ((R₀ * R₀ᴴ)⁻¹ * (R₀ * R₀ᴴ)) * (R₀ * R₀ᴴ)⁻¹ * (Lᴴ * L)⁻¹ * Lᴴ := by
          simp only [Matrix.mul_assoc]
      _ = R₀ᴴ * (R₀ * R₀ᴴ)⁻¹ * (Lᴴ * L)⁻¹ * Lᴴ := by rw [hQ'Q, Matrix.mul_one]
  · rw [hAG]
    exact isHermitian_mul_mul_conjTranspose L (isHermitian_conjTranspose_mul_self L).inv
  · rw [hGA]
    exact isHermitian_conjTranspose_mul_mul R₀ (isHermitian_mul_conjTranspose_self R₀).inv

/-- **Universal existence of the Moore–Penrose inverse.** Over a star-ordered field `R`, every
matrix `A : Matrix m n R` admits a Moore–Penrose `{1,2,3,4}`-inverse. -/
theorem exists_isMoorePenroseInverse (A : Matrix m n R) :
    ∃ G : Matrix n m R, IsMoorePenroseInverse A G := by
  obtain ⟨L, R₀, hA⟩ := A.exists_eq_mul_fin_rank
  have hcard : A.rank = Fintype.card (Fin A.rank) := (Fintype.card_fin A.rank).symm
  have hL : L.rank = Fintype.card (Fin A.rank) := rank_left_factor_eq hcard hA
  have hR₀ : R₀.rank = Fintype.card (Fin A.rank) := by
    refine le_antisymm R₀.rank_le_card_height ?_
    calc Fintype.card (Fin A.rank) = A.rank := Fintype.card_fin A.rank
      _ = (L * R₀).rank := congrArg Matrix.rank hA
      _ ≤ R₀.rank := rank_mul_le_right L R₀
  exact ⟨R₀ᴴ * (R₀ * R₀ᴴ)⁻¹ * (Lᴴ * L)⁻¹ * Lᴴ,
    isMoorePenroseInverse_of_full_rank_mul hA hL hR₀⟩

/-- Over a star-ordered field `R`, every matrix `A : Matrix m n R` admits a unique Moore–Penrose
`{1,2,3,4}`-inverse. -/
theorem existsUnique_isMoorePenroseInverse (A : Matrix m n R) :
    ∃! G : Matrix n m R, IsMoorePenroseInverse A G := by
  obtain ⟨G, hG⟩ := exists_isMoorePenroseInverse A
  exact ⟨G, hG, fun _ hG' ↦ hG'.eq hG⟩

/-- The canonical **Moore–Penrose pseudoinverse** `A.pinv : Matrix n m R` of a rectangular matrix
`A : Matrix m n R` over a star-ordered field `R`. -/
noncomputable def pinv (A : Matrix m n R) : Matrix n m R :=
  (exists_isMoorePenroseInverse A).choose

/-- Definitional unfolding of `Matrix.pinv` via `Matrix.exists_isMoorePenroseInverse`. -/
theorem pinv_def (A : Matrix m n R) : A.pinv = (exists_isMoorePenroseInverse A).choose := rfl

/-- `A.pinv` satisfies all four Moore–Penrose equations for `A`. -/
theorem isMoorePenroseInverse_pinv (A : Matrix m n R) : IsMoorePenroseInverse A A.pinv :=
  (exists_isMoorePenroseInverse A).choose_spec

/-- Any Moore–Penrose `{1,2,3,4}`-inverse of `A` is equal to `A.pinv`. -/
theorem IsMoorePenroseInverse.eq_pinv {A : Matrix m n R} {G : Matrix n m R}
    (h : IsMoorePenroseInverse A G) : G = A.pinv :=
  h.eq (isMoorePenroseInverse_pinv A)

/-- Characterization of `A.pinv` as the unique Moore–Penrose `{1,2,3,4}`-inverse of `A`. -/
theorem eq_pinv_iff_isMoorePenroseInverse {A : Matrix m n R} {G : Matrix n m R} :
    G = A.pinv ↔ IsMoorePenroseInverse A G :=
  ⟨fun h ↦ h ▸ isMoorePenroseInverse_pinv A, IsMoorePenroseInverse.eq_pinv⟩

/-- Symmetric equality characterization `A.pinv = G ↔ IsMoorePenroseInverse A G`. -/
theorem pinv_eq_iff_isMoorePenroseInverse {A : Matrix m n R} {G : Matrix n m R} :
    A.pinv = G ↔ IsMoorePenroseInverse A G := by
  rw [eq_comm, eq_pinv_iff_isMoorePenroseInverse]

/-- First Penrose equation for the Moore–Penrose pseudoinverse: `A * A.pinv * A = A`. -/
@[simp, grind =] theorem mul_pinv_mul_self (A : Matrix m n R) : A * A.pinv * A = A :=
  (isMoorePenroseInverse_pinv A).1

/-- Second Penrose equation for the Moore–Penrose pseudoinverse: `A.pinv * A * A.pinv = A.pinv`. -/
@[simp, grind =] theorem pinv_mul_self_mul_pinv (A : Matrix m n R) : A.pinv * A * A.pinv = A.pinv :=
  (isMoorePenroseInverse_pinv A).2.1

/-- Third Penrose equation for the Moore–Penrose pseudoinverse: `A * A.pinv` is Hermitian. -/
@[simp] theorem isHermitian_mul_pinv (A : Matrix m n R) : (A * A.pinv).IsHermitian :=
  (isMoorePenroseInverse_pinv A).2.2.1

/-- Fourth Penrose equation for the Moore–Penrose pseudoinverse: `A.pinv * A` is Hermitian. -/
@[simp] theorem isHermitian_pinv_mul (A : Matrix m n R) : (A.pinv * A).IsHermitian :=
  (isMoorePenroseInverse_pinv A).2.2.2

/-- `A.pinv` is a reflexive `{1,2}`-inverse of `A`. -/
theorem isReflexiveInverse_pinv (A : Matrix m n R) : IsReflexiveInverse A A.pinv :=
  (isMoorePenroseInverse_pinv A).isReflexiveInverse

/-- `A.pinv` is a least-squares `{1,3}`-inverse of `A`. -/
theorem isLeastSquaresInverse_pinv (A : Matrix m n R) : IsLeastSquaresInverse A A.pinv :=
  (isMoorePenroseInverse_pinv A).isLeastSquaresInverse

/-- `A.pinv` is a minimum-norm `{1,4}`-inverse of `A`. -/
theorem isMinNormInverse_pinv (A : Matrix m n R) : IsMinNormInverse A A.pinv :=
  (isMoorePenroseInverse_pinv A).isMinNormInverse

/-- The Moore–Penrose pseudoinverse of `0 : Matrix m n R` is `0 : Matrix n m R`. -/
@[simp, grind =] theorem pinv_zero : (0 : Matrix m n R).pinv = 0 :=
  pinv_eq_iff_isMoorePenroseInverse.mpr isMoorePenroseInverse_zero

/-- Involution law `(A.pinv).pinv = A` for the Moore–Penrose pseudoinverse. -/
@[simp, grind =] theorem pinv_pinv (A : Matrix m n R) : A.pinv.pinv = A :=
  pinv_eq_iff_isMoorePenroseInverse.mpr (isMoorePenroseInverse_pinv A).symm

/-- Conjugate transposition commutes with the Moore–Penrose pseudoinverse: `Aᴴ.pinv = A.pinvᴴ`. -/
@[simp, grind =] theorem pinv_conjTranspose (A : Matrix m n R) : Aᴴ.pinv = A.pinvᴴ :=
  pinv_eq_iff_isMoorePenroseInverse.mpr
    (isMoorePenroseInverse_conjTranspose_iff.mpr (isMoorePenroseInverse_pinv A))

/-- The Moore–Penrose pseudoinverse has the same rank as the original matrix. -/
@[simp, grind =] theorem rank_pinv (A : Matrix m n R) : A.pinv.rank = A.rank :=
  (isReflexiveInverse_pinv A).rank_eq

/-- **Full-column-rank pseudoinverse formula.** If `A.mulVec` is injective, then
`A.pinv = (Aᴴ * A)⁻¹ * Aᴴ`. -/
theorem pinv_eq_of_mulVec_injective [DecidableEq n] {A : Matrix m n R}
    (hA : Function.Injective A.mulVec) :
    A.pinv = (Aᴴ * A)⁻¹ * Aᴴ := by
  refine pinv_eq_iff_isMoorePenroseInverse.mpr ?_
  have hL : A.rank = Fintype.card n := A.rank_eq_card_iff_mulVec_injective.mpr hA
  have hMP := isMoorePenroseInverse_of_full_rank_mul (Matrix.mul_one A).symm hL
    (Matrix.rank_one (R := R) (n := n))
  simpa only [conjTranspose_one, Matrix.mul_one, inv_one, Matrix.one_mul] using hMP

/-- **Full-row-rank pseudoinverse formula.** If `A.vecMul` is injective, then
`A.pinv = Aᴴ * (A * Aᴴ)⁻¹`. -/
theorem pinv_eq_of_vecMul_injective [DecidableEq m] {A : Matrix m n R}
    (hA : Function.Injective A.vecMul) :
    A.pinv = Aᴴ * (A * Aᴴ)⁻¹ := by
  refine pinv_eq_iff_isMoorePenroseInverse.mpr ?_
  have hR₀ : A.rank = Fintype.card m := A.rank_eq_card_iff_vecMul_injective.mpr hA
  have hMP := isMoorePenroseInverse_of_full_rank_mul (Matrix.one_mul A).symm
    (Matrix.rank_one (R := R) (n := m)) hR₀
  simpa only [conjTranspose_one, Matrix.mul_one, inv_one] using hMP

/-- Normal-equation matrix identity `Aᴴ * A * A.pinv = Aᴴ`. -/
@[simp] theorem conjTranspose_mul_self_mul_pinv (A : Matrix m n R) : Aᴴ * A * A.pinv = Aᴴ :=
  (isLeastSquaresInverse_pinv A).conjTranspose_mul_self_mul

/-- **Normal equation for the Moore–Penrose pseudoinverse**: for every right-hand vector
`b : m → R`, `x = A.pinv *ᵥ b` solves `(Aᴴ * A) *ᵥ x = Aᴴ *ᵥ b`. -/
theorem conjTranspose_mul_self_mulVec_pinv (A : Matrix m n R) (b : m → R) :
    (Aᴴ * A) *ᵥ (A.pinv *ᵥ b) = Aᴴ *ᵥ b := by
  rw [mulVec_mulVec, conjTranspose_mul_self_mul_pinv]

end StarOrderedField

section StarOrderedFieldSquare

variable {R n : Type*} [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R]
  [Fintype n] [DecidableEq n]

/-- Over a star-ordered field `R`, the Moore–Penrose pseudoinverse of `1 : Matrix n n R` is `1`. -/
@[simp, grind =] theorem pinv_one : (1 : Matrix n n R).pinv = 1 :=
  pinv_eq_iff_isMoorePenroseInverse.mpr isMoorePenroseInverse_one

/-- For an invertible square matrix `A : Matrix n n R` over a star-ordered field `R`, the
Moore–Penrose pseudoinverse coincides with the nonsingular inverse `A⁻¹`. -/
theorem IsUnit.pinv_eq_inv {A : Matrix n n R} (hA : IsUnit A) : A.pinv = A⁻¹ :=
  pinv_eq_iff_isMoorePenroseInverse.mpr (IsUnit.isMoorePenroseInverse_inv hA)

end StarOrderedFieldSquare

/-! ### Concrete `2 × 2` separation witnesses -/

section Witnesses

private lemma finTwoProj_mul_self {R : Type*} [Semiring R] :
    Matrix.of ![![(1 : R), 0], ![0, 0]] * Matrix.of ![![(1 : R), 0], ![0, 0]] =
      Matrix.of ![![(1 : R), 0], ![0, 0]] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma finTwoProj_mul_lower {R : Type*} [Semiring R] :
    Matrix.of ![![(1 : R), 0], ![0, 0]] * Matrix.of ![![(1 : R), 0], ![1, 0]] =
      Matrix.of ![![(1 : R), 0], ![0, 0]] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma finTwoLower_mul_proj {R : Type*} [Semiring R] :
    Matrix.of ![![(1 : R), 0], ![1, 0]] * Matrix.of ![![(1 : R), 0], ![0, 0]] =
      Matrix.of ![![(1 : R), 0], ![1, 0]] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma isHermitian_finTwoProj {R : Type*} [Semiring R] [StarRing R] :
    (Matrix.of ![![(1 : R), 0], ![0, 0]]).IsHermitian := by
  refine IsHermitian.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> simp

private lemma not_isHermitian_finTwoLower {R : Type*} [Semiring R] [StarRing R] [Nontrivial R] :
    ¬ (Matrix.of ![![(1 : R), 0], ![1, 0]]).IsHermitian := by
  intro h
  have h01 := h.apply 0 1
  simp at h01

/-- Over any nontrivial semiring `R`, `(P, 1)` with `P = Matrix.of ![![1, 0], ![0, 0]]` is an inner
`{1}`-inverse pair that fails to be an outer `{2}`-inverse pair. -/
theorem isInnerInverse_and_not_isOuterInverse_fin_two_proj
    {R : Type*} [Semiring R] [Nontrivial R] :
    IsInnerInverse (Matrix.of ![![(1 : R), 0], ![0, 0]]) 1 ∧
      ¬ IsOuterInverse (Matrix.of ![![(1 : R), 0], ![0, 0]]) 1 := by
  refine ⟨?_, ?_⟩
  · rw [isInnerInverse_iff, Matrix.mul_one]
    exact finTwoProj_mul_self
  · rw [isOuterInverse_iff, Matrix.one_mul, Matrix.mul_one]
    intro h
    have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) R ↦ M 1 1) h
    simp at h11

/-- Over any nontrivial semiring `R`, there exist `2 × 2` matrices `A` and `G` such that `G` is an
inner `{1}`-inverse of `A` but not an outer `{2}`-inverse of `A`. -/
theorem exists_isInnerInverse_and_not_isOuterInverse_fin_two
    {R : Type*} [Semiring R] [Nontrivial R] :
    ∃ A G : Matrix (Fin 2) (Fin 2) R, IsInnerInverse A G ∧ ¬ IsOuterInverse A G :=
  ⟨_, _, isInnerInverse_and_not_isOuterInverse_fin_two_proj⟩

/-- Over any nontrivial semiring `R`, `(1, 0)` on `Fin 2` is an outer `{2}`-inverse pair that fails
to be an inner `{1}`-inverse pair. -/
theorem isOuterInverse_and_not_isInnerInverse_fin_two_zero
    {R : Type*} [Semiring R] [Nontrivial R] :
    IsOuterInverse (1 : Matrix (Fin 2) (Fin 2) R) 0 ∧
      ¬ IsInnerInverse (1 : Matrix (Fin 2) (Fin 2) R) 0 := by
  refine ⟨isOuterInverse_zero 1, ?_⟩
  rw [isInnerInverse_iff, Matrix.mul_zero, Matrix.zero_mul]
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) R ↦ M 0 0) h
  simp at h00

/-- Over any nontrivial semiring `R`, there exist `2 × 2` matrices `A` and `G` such that `G` is an
outer `{2}`-inverse of `A` but not an inner `{1}`-inverse of `A`. -/
theorem exists_isOuterInverse_and_not_isInnerInverse_fin_two
    {R : Type*} [Semiring R] [Nontrivial R] :
    ∃ A G : Matrix (Fin 2) (Fin 2) R, IsOuterInverse A G ∧ ¬ IsInnerInverse A G :=
  ⟨_, _, isOuterInverse_and_not_isInnerInverse_fin_two_zero⟩

/-- Over any nontrivial star-semiring `R`, `L = Matrix.of ![![1, 0], ![1, 0]]` is both a
least-squares `{1,3}`-inverse and a reflexive `{1,2}`-inverse of `P = Matrix.of ![![1, 0], ![0, 0]]`
yet fails to be a minimum-norm `{1,4}`-inverse of `P`. -/
theorem isLeastSquares_and_isReflexive_not_isMinNorm_fin_two
    {R : Type*} [Semiring R] [StarRing R] [Nontrivial R] :
    let P := Matrix.of ![![(1 : R), 0], ![0, 0]]
    let L := Matrix.of ![![(1 : R), 0], ![1, 0]]
    IsLeastSquaresInverse P L ∧ IsReflexiveInverse P L ∧ ¬ IsMinNormInverse P L := by
  intro P L
  have hPL : P * L = P := finTwoProj_mul_lower
  have hLP : L * P = L := finTwoLower_mul_proj
  have hIn : IsInnerInverse P L := isInnerInverse_iff.mpr (hPL.symm ▸ finTwoProj_mul_self)
  have hOut : IsOuterInverse P L := by rw [isOuterInverse_iff, Matrix.mul_assoc, hPL, hLP]
  refine ⟨⟨hIn, hPL.symm ▸ isHermitian_finTwoProj⟩, ⟨hIn, hOut⟩, ?_⟩
  rw [isMinNormInverse_iff, hLP]
  exact fun h ↦ not_isHermitian_finTwoLower h.2

/-- Over any nontrivial star-semiring `R`, there exist `2 × 2` matrices `A` and `G` such that `G`
is a least-squares `{1,3}`-inverse and reflexive `{1,2}`-inverse of `A` but not a minimum-norm
`{1,4}`-inverse of `A`. -/
theorem exists_isLeastSquares_and_isReflexive_not_isMinNorm_fin_two
    {R : Type*} [Semiring R] [StarRing R] [Nontrivial R] :
    ∃ A G : Matrix (Fin 2) (Fin 2) R,
      IsLeastSquaresInverse A G ∧ IsReflexiveInverse A G ∧ ¬ IsMinNormInverse A G :=
  ⟨_, _, isLeastSquares_and_isReflexive_not_isMinNorm_fin_two⟩

/-- Over any nontrivial star-semiring `R`, `Lᴴ` with `L = Matrix.of ![![1, 0], ![1, 0]]` is both a
minimum-norm `{1,4}`-inverse and a reflexive `{1,2}`-inverse of `P = Matrix.of ![![1, 0], ![0, 0]]`
yet fails to be a least-squares `{1,3}`-inverse of `P`. -/
theorem isMinNorm_and_isReflexive_not_isLeastSquares_fin_two
    {R : Type*} [Semiring R] [StarRing R] [Nontrivial R] :
    let P := Matrix.of ![![(1 : R), 0], ![0, 0]]
    let L := Matrix.of ![![(1 : R), 0], ![1, 0]]
    IsMinNormInverse P Lᴴ ∧ IsReflexiveInverse P Lᴴ ∧ ¬ IsLeastSquaresInverse P Lᴴ := by
  intro P L
  obtain ⟨hLS, hRefl, hNotMN⟩ := isLeastSquares_and_isReflexive_not_isMinNorm_fin_two (R := R)
  have hP : Pᴴ = P := isHermitian_finTwoProj.eq
  exact ⟨hP ▸ isMinNormInverse_conjTranspose_iff.mpr hLS,
    hP ▸ isReflexiveInverse_conjTranspose_iff.mpr hRefl,
    fun h ↦ hNotMN (isLeastSquaresInverse_conjTranspose_iff.mp (hP.symm ▸ h))⟩

/-- Over any nontrivial star-semiring `R`, there exist `2 × 2` matrices `A` and `G` such that `G`
is a minimum-norm `{1,4}`-inverse and reflexive `{1,2}`-inverse of `A` but not a least-squares
`{1,3}`-inverse of `A`. -/
theorem exists_isMinNorm_and_isReflexive_not_isLeastSquares_fin_two
    {R : Type*} [Semiring R] [StarRing R] [Nontrivial R] :
    ∃ A G : Matrix (Fin 2) (Fin 2) R,
      IsMinNormInverse A G ∧ IsReflexiveInverse A G ∧ ¬ IsLeastSquaresInverse A G :=
  ⟨_, _, isMinNorm_and_isReflexive_not_isLeastSquares_fin_two⟩

/-- Over any star-ordered field `R`, the `2 × 2` Hermitian projection `diag(1, 0)` equals its own
Moore–Penrose pseudoinverse. -/
theorem pinv_fin_two_proj {R : Type*} [Field R] [PartialOrder R] [StarRing R]
    [StarOrderedRing R] :
    (Matrix.of ![![(1 : R), 0], ![0, 0]]).pinv = Matrix.of ![![(1 : R), 0], ![0, 0]] := by
  refine pinv_eq_iff_isMoorePenroseInverse.mpr ?_
  rw [isMoorePenroseInverse_iff, finTwoProj_mul_self, finTwoProj_mul_self]
  exact ⟨rfl, rfl, isHermitian_finTwoProj, isHermitian_finTwoProj⟩

/-- Over any star-ordered field `R`, `L = Matrix.of ![![1, 0], ![1, 0]]` is both a least-squares
`{1,3}`-inverse and a reflexive `{1,2}`-inverse of `P = Matrix.of ![![1, 0], ![0, 0]]`, yet
`L ≠ P.pinv`. -/
theorem isReflexiveInverse_ne_pinv_fin_two {R : Type*} [Field R] [PartialOrder R]
    [StarRing R] [StarOrderedRing R] :
    let P := Matrix.of ![![(1 : R), 0], ![0, 0]]
    let L := Matrix.of ![![(1 : R), 0], ![1, 0]]
    IsLeastSquaresInverse P L ∧ IsReflexiveInverse P L ∧ L ≠ P.pinv := by
  intro P L
  obtain ⟨hLS, hRefl, hNotMN⟩ := isLeastSquares_and_isReflexive_not_isMinNorm_fin_two (R := R)
  refine ⟨hLS, hRefl, fun h ↦ hNotMN ?_⟩
  change IsMinNormInverse P L
  exact h.symm ▸ isMinNormInverse_pinv P

/-- Over any star-ordered field `R`, there exist `2 × 2` matrices `A` and `G` such that `G` is
both a least-squares `{1,3}`-inverse and a reflexive `{1,2}`-inverse of `A` yet `G ≠ A.pinv`. -/
theorem exists_isReflexiveInverse_ne_pinv_fin_two {R : Type*} [Field R] [PartialOrder R]
    [StarRing R] [StarOrderedRing R] :
    ∃ A G : Matrix (Fin 2) (Fin 2) R,
      IsLeastSquaresInverse A G ∧ IsReflexiveInverse A G ∧ G ≠ A.pinv :=
  ⟨_, _, isReflexiveInverse_ne_pinv_fin_two⟩

/-- Over any nontrivial semiring `R`, the `2 × 2` identity matrix `1` is not a reflexive
`{1,2}`-inverse of the projection `Matrix.of ![![1, 0], ![0, 0]]`. -/
theorem not_isReflexiveInverse_fin_two_proj {R : Type*} [Semiring R] [Nontrivial R] :
    ¬ IsReflexiveInverse (Matrix.of ![![(1 : R), 0], ![0, 0]]) 1 :=
  fun h ↦ isInnerInverse_and_not_isOuterInverse_fin_two_proj.2 h.isOuterInverse

/-- Over any star-ordered field `R`, `Matrix.of ![![1, 0], ![1, 0]]` is not a Moore–Penrose
inverse of `Matrix.of ![![1, 0], ![0, 0]]`. -/
theorem not_isMoorePenroseInverse_fin_two {R : Type*} [Field R] [PartialOrder R] [StarRing R]
    [StarOrderedRing R] :
    ¬ IsMoorePenroseInverse (Matrix.of ![![(1 : R), 0], ![0, 0]])
        (Matrix.of ![![(1 : R), 0], ![1, 0]]) :=
  fun h ↦ isReflexiveInverse_ne_pinv_fin_two.2.2 (eq_pinv_iff_isMoorePenroseInverse.mpr h)

end Witnesses

end Matrix
