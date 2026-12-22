/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Matrix.PosDef
public import TauCeti.Analysis.Matrix.Frobenius

import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Orthogonal Kernel Projections via the Moore–Penrose Pseudoinverse

This module develops the orthogonal kernel projection `A.kernelProj = 1 - A.pinv * A` onto
`ker(A)` for any matrix `A : Matrix p m R` over a star-ordered field `R`, together with its
algebraic, spectral, rank-theoretic, Frobenius inner product, and constrained maximization
properties inside `namespace Matrix`:

1. **Definition and projection calculus**: `Matrix.kernelProj`, zero/identity/full-row-rank
   evaluations, Hermiticity, idempotence, unconditional kernel annihilation (`A * A.kernelProj = 0`,
   `A.kernelProj * Aᴴ = 0`, `A.kernelProj * A.pinv = 0`), characterization of `ker(A)` as the
   fixed-point space and range of `A.kernelProj`, and the orthogonal decomposition
   `(A.pinv * A) *ᵥ v + A.kernelProj *ᵥ v = v`.
2. **Commutation and subspace invariance**: characterization of Hermitian matrices commuting with
   `A.kernelProj` via `∃ C, A * M = C * A`, preservation under right-invariant Hermitian operators
   `A * D = A`, commutation of Hermitian idempotents `D` with `(B * D).kernelProj`, and kernel
   annihilation of `A * M`.
3. **Rank-nullity, non-vanishing, and row-vector specialization**:
   `A.rank + A.kernelProj.rank = |m|`, sufficient rank and dimension bounds for `A.kernelProj ≠ 0`,
   and explicit rank-1 row-vector projection formulas `1 - (v ⬝ᵥ v)⁻¹ • vecMulVec v v`.
4. **Positive semidefiniteness, Frobenius inner products, and constrained maximization**:
   positive semidefiniteness of `A.kernelProj` over any star-ordered field, quadratic-form
   identities over `ℝ`, Frobenius self-adjointness and nonnegativity, and Cauchy–Schwarz
   maximization of `⟪Δ, G⟫_ℝ` (resp. `δ ⬝ᵥ g`) over the unit kernel ball.
5. **Concrete `Fin 2` and `Fin 3` witnesses**: explicit non-trivial `1 × 3` rank-1 kernel
   projection evaluation, `2 × 2` idempotent diagonal commutation with `(B * D).kernelProj`, and
   sharpness counterexample showing failure of commutation when `A * D ≠ A`.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `Matrix.kernelProj`: the orthogonal projection `1 - A.pinv * A` onto `ker(A)` for a matrix
  `A : Matrix p m R` over a star-ordered field `R`.

## Main results

* `Matrix.kernelProj_def`, `Matrix.kernelProj_apply`, `Matrix.pinv_mul_add_kernelProj`,
  `Matrix.kernelProj_add_pinv_mul`, `Matrix.kernelProj_zero`, `Matrix.kernelProj_one`,
  `Matrix.IsUnit.kernelProj_eq_zero`, `Matrix.kernelProj_eq_one_sub_conjTranspose_mul_inv`,
  `Matrix.kernelProj_eq_one_sub_transpose_mul_inv`: definitional, boundary, and full-row-rank
  evaluations of `Matrix.kernelProj`.
* `Matrix.isHermitian_kernelProj`, `Matrix.conjTranspose_kernelProj`,
  `Matrix.transpose_kernelProj`, `Matrix.kernelProj_mul_self`, `Matrix.isIdempotentElem_kernelProj`:
  Hermiticity, symmetry under trivial star involution, and idempotence.
* `Matrix.mul_kernelProj`, `Matrix.kernelProj_mul_conjTranspose`, `Matrix.kernelProj_mul_transpose`,
  `Matrix.kernelProj_mul_pinv`, `Matrix.mulVec_kernelProj`,
  `Matrix.kernelProj_mulVec_eq_self_iff_mulVec_eq_zero`,
  `Matrix.kernelProj_mul_eq_self_iff_mul_eq_zero`,
  `Matrix.mem_ker_mulVecLin_iff_kernelProj_mulVec`, `Matrix.range_mulVecLin_kernelProj_eq_ker`,
  `Matrix.kernelProj_mulVec_eq_zero_iff`, `Matrix.pinv_mul_mulVec_add_kernelProj_mulVec`:
  unconditional kernel annihilation, fixed-point characterization, and orthogonal decomposition.
* `Matrix.pinv_mul_mul_of_mul_eq`, `Matrix.mul_pinv_mul_of_mul_eq`,
  `Matrix.commute_kernelProj_iff_exists_mul_eq`, `Matrix.commute_kernelProj_of_mul_eq`,
  `Matrix.commute_kernelProj_mul_right`, `Matrix.mul_mul_kernelProj_eq_zero_of_commute`,
  `Matrix.mul_mul_kernelProj_eq_zero_of_exists_mul_eq`: commutation criteria and subspace
  invariance.
* `Matrix.rank_add_rank_kernelProj`, `Matrix.rank_kernelProj`,
  `Matrix.kernelProj_ne_zero_of_rank_lt`, `Matrix.kernelProj_ne_zero_of_card_lt`,
  `Matrix.vecMul_injective_rowVec`, `Matrix.kernelProj_rowVec_eq_one_sub_star`,
  `Matrix.kernelProj_rowVec_eq_one_sub`, `Matrix.dotProduct_kernelProj_rowVec`,
  `Matrix.kernelProj_rowVec_mulVec_star`, `Matrix.kernelProj_rowVec_mulVec_self`:
  rank-nullity identities, non-vanishing criteria, and rank-1 row-vector specialization.
* `Matrix.posSemidef_kernelProj`, `Matrix.dotProduct_kernelProj_mulVec_nonneg`,
  `Matrix.dotProduct_kernelProj_mulVec_eq_self`,
  `Matrix.frobenius_inner_kernelProj_mul_left`,
  `Matrix.frobenius_inner_kernelProj_mul_self_eq_norm_sq`,
  `Matrix.frobenius_inner_kernelProj_mul_self_nonneg`,
  `Matrix.trace_transpose_mul_kernelProj_mul_nonneg`,
  `Matrix.frobenius_inner_le_norm_kernelProj_mul`,
  `Matrix.frobenius_inner_smul_inv_norm_kernelProj_mul`,
  `Matrix.isMaxOn_frobenius_inner_kernelProj_mul`,
  `Matrix.dotProduct_le_sqrt_kernelProj_mulVec`,
  `Matrix.isMaxOn_dotProduct_kernelProj_mulVec`: positive semidefiniteness, Frobenius
  self-adjointness, and constrained Cauchy–Schwarz maximization over the unit kernel ball.
* `Matrix.kernelProj_fin_one_three_witness`, `Matrix.commute_kernelProj_mul_right_fin_two_witness`,
  `Matrix.not_commute_kernelProj_fin_two_witness`: concrete `Fin 2` and `Fin 3` evaluation and
  sharpness witnesses.

## References

* A. Ben-Israel and T. N. E. Greville, *Generalized Inverses: Theory and Applications* (2003),
  Springer, Chapters 1 and 2, ISBN 978-0-387-00293-4.
* R. A. Horn and C. R. Johnson, *Matrix Analysis* (2013), Cambridge University Press, Chapters 0, 5,
  and 7 (§7.3), ISBN 978-0-521-54823-6.
* Lorenzo Fiaschi, Marco Cococcioni, *Informed deep hierarchical classification: a non-standard
  analysis inspired approach*, arXiv:2409.16956 (2024) (source licensed under CC BY 4.0).

## Tags

kernel projection, Moore-Penrose pseudoinverse, orthogonal projection, subspace invariance,
Frobenius norm
-/

public section

namespace Matrix

/-! ### 1. Definition and basic projection calculus -/

section ProjectionCalculus

variable {p m R : Type*} [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R]
  [Fintype p] [Fintype m] [DecidableEq m]

/-- The orthogonal projection `1 - A.pinv * A` onto `ker(A)` for a matrix `A : Matrix p m R`
over a star-ordered field `R`. -/
@[expose] noncomputable def kernelProj (A : Matrix p m R) : Matrix m m R :=
  1 - A.pinv * A

/-- Definitional expansion of `Matrix.kernelProj`. -/
theorem kernelProj_def (A : Matrix p m R) : A.kernelProj = 1 - A.pinv * A := rfl

/-- Entrywise formula for `Matrix.kernelProj`. -/
@[simp, grind =]
theorem kernelProj_apply (A : Matrix p m R) (i j : m) :
    A.kernelProj i j = (if i = j then 1 else 0) - (A.pinv * A) i j := by
  simp [kernelProj_def, Matrix.one_apply]

/-- Decomposition `A.pinv * A + A.kernelProj = 1` of the identity matrix into row-space and kernel
orthogonal projections. -/
theorem pinv_mul_add_kernelProj (A : Matrix p m R) : A.pinv * A + A.kernelProj = 1 := by
  rw [kernelProj_def, add_sub_cancel]

/-- Decomposition `A.kernelProj + A.pinv * A = 1` of the identity matrix. -/
theorem kernelProj_add_pinv_mul (A : Matrix p m R) : A.kernelProj + A.pinv * A = 1 := by
  rw [kernelProj_def, sub_add_cancel]

/-- The kernel projection of the zero matrix is the identity matrix. -/
@[simp, grind =]
theorem kernelProj_zero : (0 : Matrix p m R).kernelProj = 1 := by
  simp [kernelProj_def]

/-- Full-row-rank formula for the kernel projection: if `A.vecMul` is injective, then
`A.kernelProj = 1 - Aᴴ * (A * Aᴴ)⁻¹ * A`. -/
theorem kernelProj_eq_one_sub_conjTranspose_mul_inv [DecidableEq p] {A : Matrix p m R}
    (hA : Function.Injective A.vecMul) :
    A.kernelProj = 1 - Aᴴ * (A * Aᴴ)⁻¹ * A := by
  rw [kernelProj_def, pinv_eq_of_vecMul_injective hA]

/-- Real/trivial-star full-row-rank formula for the kernel projection: if `A.vecMul` is injective,
then `A.kernelProj = 1 - Aᵀ * (A * Aᵀ)⁻¹ * A`. -/
theorem kernelProj_eq_one_sub_transpose_mul_inv [TrivialStar R] [DecidableEq p] {A : Matrix p m R}
    (hA : Function.Injective A.vecMul) :
    A.kernelProj = 1 - Aᵀ * (A * Aᵀ)⁻¹ * A := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    kernelProj_eq_one_sub_conjTranspose_mul_inv hA

/-- The kernel projection `A.kernelProj` is Hermitian. -/
@[simp]
theorem isHermitian_kernelProj (A : Matrix p m R) : A.kernelProj.IsHermitian := by
  rw [kernelProj_def]
  exact isHermitian_one.sub (isHermitian_pinv_mul A)

/-- Conjugate transposition leaves `A.kernelProj` invariant. -/
@[simp, grind =]
theorem conjTranspose_kernelProj (A : Matrix p m R) : A.kernelProjᴴ = A.kernelProj :=
  (isHermitian_kernelProj A).eq

/-- Over a star-ordered field with trivial star involution, `A.kernelProj` is symmetric. -/
theorem transpose_kernelProj [TrivialStar R] (A : Matrix p m R) : A.kernelProjᵀ = A.kernelProj :=
  (isHermitian_kernelProj A).isSymm

/-- Idempotence of the kernel projection: `A.kernelProj * A.kernelProj = A.kernelProj`. -/
@[simp, grind =]
theorem kernelProj_mul_self (A : Matrix p m R) :
    A.kernelProj * A.kernelProj = A.kernelProj := by
  have hidem : (A.pinv * A) * (A.pinv * A) = A.pinv * A :=
    (isReflexiveInverse_pinv A).isInnerInverse.isIdempotentElem_mul_right
  rw [kernelProj_def, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one,
    hidem, sub_self, sub_zero]

/-- `A.kernelProj` is an idempotent element of `Matrix m m R`. -/
theorem isIdempotentElem_kernelProj (A : Matrix p m R) : IsIdempotentElem A.kernelProj :=
  kernelProj_mul_self A

/-- Unconditional kernel annihilation on the left: `A * A.kernelProj = 0`. -/
@[simp, grind =]
theorem mul_kernelProj (A : Matrix p m R) : A * A.kernelProj = 0 := by
  rw [kernelProj_def, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, mul_pinv_mul_self,
    sub_self]

/-- Unconditional kernel annihilation of `Aᴴ`: `A.kernelProj * Aᴴ = 0`. -/
@[simp, grind =]
theorem kernelProj_mul_conjTranspose (A : Matrix p m R) : A.kernelProj * Aᴴ = 0 := by
  rw [← conjTranspose_eq_zero, conjTranspose_mul, conjTranspose_conjTranspose,
    conjTranspose_kernelProj, mul_kernelProj]

/-- Over a star-ordered field with trivial star involution, `A.kernelProj * Aᵀ = 0`. -/
theorem kernelProj_mul_transpose [TrivialStar R] (A : Matrix p m R) : A.kernelProj * Aᵀ = 0 := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using kernelProj_mul_conjTranspose A

/-- Unconditional annihilation of the Moore–Penrose pseudoinverse: `A.kernelProj * A.pinv = 0`. -/
@[simp, grind =]
theorem kernelProj_mul_pinv (A : Matrix p m R) : A.kernelProj * A.pinv = 0 := by
  rw [kernelProj_def, Matrix.sub_mul, Matrix.one_mul, pinv_mul_self_mul_pinv, sub_self]

/-- Every vector in the image of `A.kernelProj` lies in the kernel of `A`:
`A *ᵥ (A.kernelProj *ᵥ x) = 0`. -/
theorem mulVec_kernelProj (A : Matrix p m R) (x : m → R) : A *ᵥ (A.kernelProj *ᵥ x) = 0 := by
  rw [mulVec_mulVec, mul_kernelProj, zero_mulVec]

/-- Fixed-point characterization of `ker(A)`: `A.kernelProj *ᵥ x = x ↔ A *ᵥ x = 0`. -/
theorem kernelProj_mulVec_eq_self_iff_mulVec_eq_zero (A : Matrix p m R) (x : m → R) :
    A.kernelProj *ᵥ x = x ↔ A *ᵥ x = 0 := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · rw [← hx, mulVec_kernelProj]
  · rw [kernelProj_def, sub_mulVec, one_mulVec, ← mulVec_mulVec, hx, mulVec_zero, sub_zero]

/-- Matrix fixed-point characterization of right-annihilation by `A`:
`A.kernelProj * X = X ↔ A * X = 0`. -/
theorem kernelProj_mul_eq_self_iff_mul_eq_zero {d : Type*} (A : Matrix p m R) (X : Matrix m d R) :
    A.kernelProj * X = X ↔ A * X = 0 := by
  refine ⟨fun hX ↦ ?_, fun hX ↦ ?_⟩
  · rw [← hX, ← Matrix.mul_assoc, mul_kernelProj, Matrix.zero_mul]
  · rw [kernelProj_def, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hX, Matrix.mul_zero,
      sub_zero]

/-- Membership in `LinearMap.ker A.mulVecLin` is equivalent to invariance under `A.kernelProj`. -/
theorem mem_ker_mulVecLin_iff_kernelProj_mulVec (A : Matrix p m R) (x : m → R) :
    x ∈ LinearMap.ker A.mulVecLin ↔ A.kernelProj *ᵥ x = x := by
  rw [LinearMap.mem_ker, mulVecLin_apply, kernelProj_mulVec_eq_self_iff_mulVec_eq_zero]

/-- The range of `A.kernelProj.mulVecLin` equals the kernel `LinearMap.ker A.mulVecLin`. -/
theorem range_mulVecLin_kernelProj_eq_ker (A : Matrix p m R) :
    LinearMap.range A.kernelProj.mulVecLin = LinearMap.ker A.mulVecLin := by
  ext x
  refine ⟨?_, fun hx ↦ ?_⟩
  · rintro ⟨y, rfl⟩
    rw [LinearMap.mem_ker, mulVecLin_apply, mulVecLin_apply, mulVec_kernelProj]
  · exact ⟨x, (mem_ker_mulVecLin_iff_kernelProj_mulVec A x).mp hx⟩

/-- Vanishing characterization of `A.kernelProj *ᵥ x`:
`A.kernelProj *ᵥ x = 0 ↔ A.pinv *ᵥ (A *ᵥ x) = x`. -/
theorem kernelProj_mulVec_eq_zero_iff (A : Matrix p m R) (x : m → R) :
    A.kernelProj *ᵥ x = 0 ↔ A.pinv *ᵥ (A *ᵥ x) = x := by
  rw [kernelProj_def, sub_mulVec, one_mulVec, mulVec_mulVec, sub_eq_zero, eq_comm]

/-- Orthogonal vector decomposition `(A.pinv * A) *ᵥ v + A.kernelProj *ᵥ v = v`. -/
theorem pinv_mul_mulVec_add_kernelProj_mulVec (A : Matrix p m R) (v : m → R) :
    (A.pinv * A) *ᵥ v + A.kernelProj *ᵥ v = v := by
  rw [← add_mulVec, pinv_mul_add_kernelProj, one_mulVec]

end ProjectionCalculus

section SquareProjectionCalculus

variable {m R : Type*} [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R]
  [Fintype m] [DecidableEq m]

/-- The kernel projection of the identity matrix is zero. -/
@[simp, grind =]
theorem kernelProj_one : (1 : Matrix m m R).kernelProj = 0 := by
  simp [kernelProj_def]

/-- The kernel projection of any invertible square matrix is zero. -/
theorem IsUnit.kernelProj_eq_zero {A : Matrix m m R} (hA : IsUnit A) : A.kernelProj = 0 := by
  have hdet : IsUnit A.det := (isUnit_iff_isUnit_det A).mp hA
  rw [kernelProj_def, IsUnit.pinv_eq_inv hA, A.nonsing_inv_mul hdet, sub_self]

end SquareProjectionCalculus

/-! ### 2. Commutation and subspace invariance -/

section CommutationNoDecidable

variable {p m R : Type*} [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R]
  [Fintype p] [Fintype m]

/-- If `A * D = A`, then `D` preserves `(A.pinv * A)` on the right: `(A.pinv * A) * D = A.pinv * A`.
-/
theorem pinv_mul_mul_of_mul_eq {A : Matrix p m R} {D : Matrix m m R} (hAD : A * D = A) :
    (A.pinv * A) * D = A.pinv * A := by
  rw [Matrix.mul_assoc, hAD]

/-- If `D` is Hermitian and `A * D = A`, then `D * (A.pinv * A) = A.pinv * A`. -/
theorem mul_pinv_mul_of_mul_eq {A : Matrix p m R} {D : Matrix m m R} (hD : D.IsHermitian)
    (hAD : A * D = A) :
    D * (A.pinv * A) = A.pinv * A := by
  simpa only [conjTranspose_mul, hD.eq, (isHermitian_pinv_mul A).eq] using
    congrArg conjTranspose (pinv_mul_mul_of_mul_eq hAD)

end CommutationNoDecidable

section CommutationInvariance

variable {p m R : Type*} [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R]
  [Fintype p] [Fintype m] [DecidableEq m]

/-- **Commutation criterion for kernel projections**: a Hermitian matrix `M : Matrix m m R`
commutes with `A.kernelProj` if and only if `∃ C : Matrix p p R, A * M = C * A` (equivalently,
`M` preserves `ker(A)`). -/
theorem commute_kernelProj_iff_exists_mul_eq (A : Matrix p m R) {M : Matrix m m R}
    (hM : M.IsHermitian) :
    Commute M A.kernelProj ↔ ∃ C : Matrix p p R, A * M = C * A := by
  constructor
  · intro hcomm
    refine ⟨A * M * A.pinv, ?_⟩
    have hkill : A * M * A.kernelProj = 0 := by
      rw [Matrix.mul_assoc, hcomm.eq, ← Matrix.mul_assoc, mul_kernelProj, Matrix.zero_mul]
    calc
      A * M = A * M * 1 := (Matrix.mul_one _).symm
      _ = A * M * (A.pinv * A + A.kernelProj) := by rw [pinv_mul_add_kernelProj]
      _ = A * M * (A.pinv * A) + A * M * A.kernelProj := Matrix.mul_add _ _ _
      _ = A * M * A.pinv * A := by simp only [hkill, add_zero, Matrix.mul_assoc]
  · rintro ⟨C, hC⟩
    have hzero : A * (M * A.kernelProj) = 0 := by
      rw [← Matrix.mul_assoc, hC, Matrix.mul_assoc, mul_kernelProj, Matrix.mul_zero]
    have hfix : A.kernelProj * (M * A.kernelProj) = M * A.kernelProj :=
      (kernelProj_mul_eq_self_iff_mul_eq_zero A (M * A.kernelProj)).mpr hzero
    have hadj : A.kernelProj * M = A.kernelProj * (M * A.kernelProj) := by
      simpa only [conjTranspose_mul, hM.eq, conjTranspose_kernelProj, Matrix.mul_assoc] using
        (congrArg conjTranspose hfix).symm
    exact (hadj.trans hfix).symm

/-- If `D` is Hermitian and `A * D = A`, then `D` commutes with `A.kernelProj`. -/
theorem commute_kernelProj_of_mul_eq {A : Matrix p m R} {D : Matrix m m R} (hD : D.IsHermitian)
    (hAD : A * D = A) :
    Commute D A.kernelProj := by
  rw [Commute, SemiconjBy, kernelProj_def, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
    Matrix.one_mul, mul_pinv_mul_of_mul_eq hD hAD, pinv_mul_mul_of_mul_eq hAD]

/-- Any Hermitian idempotent `D : Matrix m m R` commutes with `(B * D).kernelProj`. -/
theorem commute_kernelProj_mul_right (B : Matrix p m R) {D : Matrix m m R}
    (hD : D.IsHermitian) (hDidem : D * D = D) :
    Commute D (B * D).kernelProj :=
  commute_kernelProj_of_mul_eq hD (by rw [Matrix.mul_assoc, hDidem])

/-- If `M` commutes with `A.kernelProj`, then `A * M * A.kernelProj = 0`. -/
theorem mul_mul_kernelProj_eq_zero_of_commute {A : Matrix p m R} {M : Matrix m m R}
    (hcomm : Commute M A.kernelProj) :
    A * M * A.kernelProj = 0 := by
  rw [Matrix.mul_assoc, hcomm.eq, ← Matrix.mul_assoc, mul_kernelProj, Matrix.zero_mul]

/-- If `∃ C : Matrix p p R, A * M = C * A`, then `A * M * A.kernelProj = 0`. -/
theorem mul_mul_kernelProj_eq_zero_of_exists_mul_eq {A : Matrix p m R} {M : Matrix m m R}
    (hC : ∃ C : Matrix p p R, A * M = C * A) :
    A * M * A.kernelProj = 0 := by
  rcases hC with ⟨C, hC⟩
  rw [hC, Matrix.mul_assoc, mul_kernelProj, Matrix.mul_zero]

end CommutationInvariance

/-! ### 3. Rank-nullity, non-vanishing, and row-vector specialization -/

section RankAndRowVec

variable {p m R : Type*} [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R]
  [Fintype p] [Fintype m] [DecidableEq m]

/-- **Rank-nullity identity for kernel projections**:
`A.rank + A.kernelProj.rank = Fintype.card m`. -/
theorem rank_add_rank_kernelProj (A : Matrix p m R) :
    A.rank + A.kernelProj.rank = Fintype.card m := by
  have hkr : A.kernelProj.rank = Module.finrank R (LinearMap.ker A.mulVecLin) := by
    rw [← Matrix.finrank_range_mulVecLin, range_mulVecLin_kernelProj_eq_ker]
  rw [← Matrix.finrank_range_mulVecLin, hkr, LinearMap.finrank_range_add_finrank_ker,
    Module.finrank_fintype_fun_eq_card]

/-- Exact rank formula for the kernel projection: `A.kernelProj.rank = Fintype.card m - A.rank`. -/
theorem rank_kernelProj (A : Matrix p m R) :
    A.kernelProj.rank = Fintype.card m - A.rank := by
  have h := rank_add_rank_kernelProj A
  omega

/-- If `A` is column-rank-deficient (`A.rank < Fintype.card m`), then `A.kernelProj ≠ 0`. -/
theorem kernelProj_ne_zero_of_rank_lt {A : Matrix p m R} (h : A.rank < Fintype.card m) :
    A.kernelProj ≠ 0 := by
  intro hzero
  have hsum := rank_add_rank_kernelProj A
  rw [hzero, Matrix.rank_zero, add_zero] at hsum
  omega

/-- If `A` has strictly fewer rows than columns (`Fintype.card p < Fintype.card m`), then
`A.kernelProj ≠ 0`. -/
theorem kernelProj_ne_zero_of_card_lt (A : Matrix p m R) (h : Fintype.card p < Fintype.card m) :
    A.kernelProj ≠ 0 :=
  kernelProj_ne_zero_of_rank_lt (lt_of_le_of_lt A.rank_le_card_height h)

end RankAndRowVec

section RowVecInj

variable {m R : Type*} [Field R]

/-- A nonzero row vector `Matrix.of (fun _ : Fin 1 ↦ v)` has injective `vecMul`. -/
theorem vecMul_injective_rowVec {v : m → R} (hv : v ≠ 0) :
    Function.Injective (Matrix.of fun _ : Fin 1 ↦ v).vecMul := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hv
  intro c₁ c₂ hEq
  have hjEq := congrFun hEq j
  simp only [vecMul, dotProduct, Fin.sum_univ_one, Matrix.of_apply] at hjEq
  ext i
  have hi : i = 0 := Fin.eq_zero i
  subst hi
  exact mul_right_cancel₀ hj hjEq

end RowVecInj

section RowVecProj

variable {m R : Type*} [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R]
  [Fintype m] [DecidableEq m]

/-- General star-ordered field formula for the kernel projection of a nonzero row vector
`A = Matrix.of (fun _ : Fin 1 ↦ v)`:
`A.kernelProj = 1 - (v ⬝ᵥ star v)⁻¹ • Matrix.vecMulVec (star v) v`. -/
theorem kernelProj_rowVec_eq_one_sub_star {v : m → R} (hv : v ≠ 0) :
    (Matrix.of fun _ : Fin 1 ↦ v).kernelProj =
      1 - (v ⬝ᵥ star v)⁻¹ • Matrix.vecMulVec (star v) v := by
  let A : Matrix (Fin 1) m R := Matrix.of fun _ ↦ v
  have hvv : v ⬝ᵥ star v ≠ 0 := by simpa only [ne_eq, dotProduct_self_star_eq_zero] using hv
  have hAA : A * Aᴴ = Matrix.of fun _ _ : Fin 1 ↦ v ⬝ᵥ star v := by
    ext i j
    simp [A, Matrix.mul_apply, dotProduct]
  have hinv : (A * Aᴴ)⁻¹ = Matrix.of fun _ _ : Fin 1 ↦ (v ⬝ᵥ star v)⁻¹ := by
    refine inv_eq_right_inv ?_
    rw [hAA]
    ext i j
    have hi : i = 0 := Fin.eq_zero i
    have hj : j = 0 := Fin.eq_zero j
    subst hi hj
    simp [Matrix.mul_apply, mul_inv_cancel₀ hvv]
  rw [kernelProj_eq_one_sub_conjTranspose_mul_inv (vecMul_injective_rowVec hv), hinv]
  congr 1
  ext i j
  simp only [Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue,
    conjTranspose_apply, of_apply, Finset.sum_const, Finset.card_singleton, one_smul,
    Matrix.smul_apply, vecMulVec_apply, Pi.star_apply, smul_eq_mul]
  ring

/-- Rank-1 row-vector kernel projection formula over a trivial-star star-ordered field (such as
`ℝ`): for `v ≠ 0` and `A = Matrix.of (fun _ : Fin 1 ↦ v)`,
`A.kernelProj = 1 - (v ⬝ᵥ v)⁻¹ • Matrix.vecMulVec v v`. -/
theorem kernelProj_rowVec_eq_one_sub [TrivialStar R] {v : m → R} (hv : v ≠ 0) :
    (Matrix.of fun _ : Fin 1 ↦ v).kernelProj = 1 - (v ⬝ᵥ v)⁻¹ • Matrix.vecMulVec v v := by
  simpa only [star_trivial] using kernelProj_rowVec_eq_one_sub_star hv

/-- Orthogonality of a row vector `v` to the image of `(Matrix.of (fun _ : Fin 1 ↦ v)).kernelProj`:
`v ⬝ᵥ (A.kernelProj *ᵥ w) = 0`. -/
theorem dotProduct_kernelProj_rowVec (v w : m → R) :
    v ⬝ᵥ ((Matrix.of fun _ : Fin 1 ↦ v).kernelProj *ᵥ w) = 0 := by
  let A : Matrix (Fin 1) m R := Matrix.of fun _ ↦ v
  have h0 := congrFun (mulVec_kernelProj A w) 0
  simpa only [A, mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] using h0

/-- Conjugated row vector `star v` lies in the kernel of the row-vector projection. -/
theorem kernelProj_rowVec_mulVec_star (v : m → R) :
    (Matrix.of fun _ : Fin 1 ↦ v).kernelProj *ᵥ star v = 0 := by
  let A : Matrix (Fin 1) m R := Matrix.of fun _ ↦ v
  have hstar : star v = Aᴴ *ᵥ (fun _ : Fin 1 ↦ (1 : R)) := by
    ext i
    simp [A, mulVec, dotProduct]
  change A.kernelProj *ᵥ star v = 0
  rw [hstar, mulVec_mulVec, kernelProj_mul_conjTranspose, zero_mulVec]

/-- Over a trivial-star star-ordered field (such as `ℝ`), the row vector `v` itself is annihilated
by its kernel projection: `A.kernelProj *ᵥ v = 0`. -/
theorem kernelProj_rowVec_mulVec_self [TrivialStar R] (v : m → R) :
    (Matrix.of fun _ : Fin 1 ↦ v).kernelProj *ᵥ v = 0 := by
  simpa only [star_trivial] using kernelProj_rowVec_mulVec_star v

end RowVecProj

/-! ### 4. Positive semidefiniteness, Frobenius pairing, and constrained maximization -/

section PosSemidefAndFrobenius

variable {p m : Type*} [Fintype p] [Fintype m] [DecidableEq m]

/-- Over any star-ordered field `R` (including `ℝ` and `ℂ` under `ComplexOrder`), `A.kernelProj`
is positive semidefinite. -/
theorem posSemidef_kernelProj {R : Type*} [Field R] [PartialOrder R] [StarRing R]
    [StarOrderedRing R] (A : Matrix p m R) :
    A.kernelProj.PosSemidef := by
  have hfac : A.kernelProj = A.kernelProjᴴ * A.kernelProj := by
    rw [conjTranspose_kernelProj, kernelProj_mul_self]
  rw [hfac]
  exact posSemidef_conjTranspose_mul_self A.kernelProj

/-- Over `ℝ`, the quadratic form of `A.kernelProj` is nonnegative:
`0 ≤ u ⬝ᵥ (A.kernelProj *ᵥ u)`. -/
theorem dotProduct_kernelProj_mulVec_nonneg (A : Matrix p m ℝ) (u : m → ℝ) :
    0 ≤ u ⬝ᵥ (A.kernelProj *ᵥ u) := by
  simpa only [star_trivial] using (posSemidef_kernelProj A).dotProduct_mulVec_nonneg u

/-- Over `ℝ`, the quadratic form of `A.kernelProj` equals the squared norm of the projected
vector: `u ⬝ᵥ (A.kernelProj *ᵥ u) = (A.kernelProj *ᵥ u) ⬝ᵥ (A.kernelProj *ᵥ u)`. -/
theorem dotProduct_kernelProj_mulVec_eq_self (A : Matrix p m ℝ) (u : m → ℝ) :
    u ⬝ᵥ (A.kernelProj *ᵥ u) = (A.kernelProj *ᵥ u) ⬝ᵥ (A.kernelProj *ᵥ u) := by
  calc
    u ⬝ᵥ (A.kernelProj *ᵥ u)
        = u ⬝ᵥ ((A.kernelProj * A.kernelProj) *ᵥ u) := by rw [kernelProj_mul_self]
    _ = u ⬝ᵥ (A.kernelProj *ᵥ (A.kernelProj *ᵥ u)) := by rw [mulVec_mulVec]
    _ = (u ᵥ* A.kernelProj) ⬝ᵥ (A.kernelProj *ᵥ u) := by rw [dotProduct_mulVec]
    _ = (A.kernelProjᵀ *ᵥ u) ⬝ᵥ (A.kernelProj *ᵥ u) := by rw [← mulVec_transpose]
    _ = (A.kernelProj *ᵥ u) ⬝ᵥ (A.kernelProj *ᵥ u) := by rw [transpose_kernelProj]

section Frobenius

open scoped InnerProductSpace Matrix.Norms.Frobenius

variable {d : Type*} [Fintype d]

/-- Self-adjointness of `A.kernelProj` with respect to the real Frobenius inner product:
`⟪A.kernelProj * B, C⟫_ℝ = ⟪B, A.kernelProj * C⟫_ℝ`. -/
theorem frobenius_inner_kernelProj_mul_left (A : Matrix p m ℝ) (B C : Matrix m d ℝ) :
    ⟪A.kernelProj * B, C⟫_ℝ = ⟪B, A.kernelProj * C⟫_ℝ := by
  rw [frobenius_inner_eq_trace_conjTranspose_mul, frobenius_inner_eq_trace_conjTranspose_mul,
    conjTranspose_mul, conjTranspose_kernelProj, Matrix.mul_assoc]

/-- The real Frobenius inner product `⟪A.kernelProj * B, B⟫_ℝ` equals `‖A.kernelProj * B‖ ^ 2`. -/
theorem frobenius_inner_kernelProj_mul_self_eq_norm_sq (A : Matrix p m ℝ) (B : Matrix m d ℝ) :
    ⟪A.kernelProj * B, B⟫_ℝ = ‖A.kernelProj * B‖ ^ 2 := by
  calc
    ⟪A.kernelProj * B, B⟫_ℝ
        = ⟪(A.kernelProj * A.kernelProj) * B, B⟫_ℝ := by rw [kernelProj_mul_self]
    _ = ⟪A.kernelProj * (A.kernelProj * B), B⟫_ℝ := by rw [Matrix.mul_assoc]
    _ = ⟪A.kernelProj * B, A.kernelProj * B⟫_ℝ :=
          frobenius_inner_kernelProj_mul_left A (A.kernelProj * B) B
    _ = ‖A.kernelProj * B‖ ^ 2 := real_inner_self_eq_norm_sq _

/-- Nonnegativity of `⟪A.kernelProj * B, B⟫_ℝ`. -/
theorem frobenius_inner_kernelProj_mul_self_nonneg (A : Matrix p m ℝ) (B : Matrix m d ℝ) :
    0 ≤ ⟪A.kernelProj * B, B⟫_ℝ := by
  rw [frobenius_inner_kernelProj_mul_self_eq_norm_sq]
  positivity

/-- Trace nonnegativity `0 ≤ (Bᵀ * A.kernelProj * B).trace`. -/
theorem trace_transpose_mul_kernelProj_mul_nonneg (A : Matrix p m ℝ) (B : Matrix m d ℝ) :
    0 ≤ (Bᵀ * A.kernelProj * B).trace := by
  have htr : (Bᵀ * A.kernelProj * B).trace = ⟪B, A.kernelProj * B⟫_ℝ := by
    rw [Matrix.mul_assoc, ← conjTranspose_eq_transpose_of_trivial,
      frobenius_inner_eq_trace_conjTranspose_mul]
  rw [htr, real_inner_comm]
  exact frobenius_inner_kernelProj_mul_self_nonneg A B

/-- **Constrained Frobenius Cauchy–Schwarz bound**: if `A * Δ = 0` and `‖Δ‖ ≤ 1`, then
`⟪Δ, G⟫_ℝ ≤ ‖A.kernelProj * G‖`. -/
theorem frobenius_inner_le_norm_kernelProj_mul {A : Matrix p m ℝ} {Δ : Matrix m d ℝ}
    (G : Matrix m d ℝ) (hΔ : A * Δ = 0) (hnorm : ‖Δ‖ ≤ 1) :
    ⟪Δ, G⟫_ℝ ≤ ‖A.kernelProj * G‖ := by
  have hfix : A.kernelProj * Δ = Δ := (kernelProj_mul_eq_self_iff_mul_eq_zero A Δ).mpr hΔ
  calc
    ⟪Δ, G⟫_ℝ = ⟪A.kernelProj * Δ, G⟫_ℝ := by rw [hfix]
    _ = ⟪Δ, A.kernelProj * G⟫_ℝ := frobenius_inner_kernelProj_mul_left A Δ G
    _ ≤ |⟪Δ, A.kernelProj * G⟫_ℝ| := le_abs_self _
    _ ≤ ‖Δ‖ * ‖A.kernelProj * G‖ := abs_real_inner_le_norm Δ (A.kernelProj * G)
    _ ≤ 1 * ‖A.kernelProj * G‖ := mul_le_mul_of_nonneg_right hnorm (norm_nonneg _)
    _ = ‖A.kernelProj * G‖ := one_mul _

/-- Frobenius inner product of the normalized projected matrix `‖P‖⁻¹ • P` (`P := A.kernelProj * G`)
with `G` equals `‖A.kernelProj * G‖`. -/
theorem frobenius_inner_smul_inv_norm_kernelProj_mul (A : Matrix p m ℝ) (G : Matrix m d ℝ) :
    ⟪‖A.kernelProj * G‖⁻¹ • (A.kernelProj * G), G⟫_ℝ = ‖A.kernelProj * G‖ := by
  by_cases hP : A.kernelProj * G = 0
  · simp [hP]
  · have hpos : 0 < ‖A.kernelProj * G‖ := norm_pos_iff.mpr hP
    rw [frobenius_inner_smul_left, conj_trivial, frobenius_inner_kernelProj_mul_self_eq_norm_sq,
      sq, ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]

/-- **Constrained Frobenius maximization over the unit kernel ball**: whenever
`P := A.kernelProj * G ≠ 0`, `Δ₀ := ‖P‖⁻¹ • P` is a feasible unit-norm maximizer with strictly
positive value `⟪Δ₀, G⟫_ℝ > 0`. -/
theorem isMaxOn_frobenius_inner_kernelProj_mul (A : Matrix p m ℝ) (G : Matrix m d ℝ)
    (hP : A.kernelProj * G ≠ 0) :
    let P := A.kernelProj * G
    let Δ₀ := ‖P‖⁻¹ • P
    A * Δ₀ = 0 ∧ ‖Δ₀‖ = 1 ∧ 0 < ⟪Δ₀, G⟫_ℝ ∧
      IsMaxOn (fun Δ ↦ ⟪Δ, G⟫_ℝ) {Δ | A * Δ = 0 ∧ ‖Δ‖ ≤ 1} Δ₀ := by
  intro P Δ₀
  have hpos : 0 < ‖P‖ := norm_pos_iff.mpr hP
  have hker : A * Δ₀ = 0 := by
    change A * (‖P‖⁻¹ • (A.kernelProj * G)) = 0
    rw [Matrix.mul_smul, ← Matrix.mul_assoc, mul_kernelProj, Matrix.zero_mul, smul_zero]
  have hnorm : ‖Δ₀‖ = 1 := by
    change ‖‖P‖⁻¹ • P‖ = 1
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
  have hval : ⟪Δ₀, G⟫_ℝ = ‖P‖ := frobenius_inner_smul_inv_norm_kernelProj_mul A G
  refine ⟨hker, hnorm, hval ▸ hpos, fun Δ hΔ ↦ ?_⟩
  change ⟪Δ, G⟫_ℝ ≤ ⟪Δ₀, G⟫_ℝ
  rw [hval]
  exact frobenius_inner_le_norm_kernelProj_mul G hΔ.1 hΔ.2

omit [Fintype p] [DecidableEq m] in
private lemma frobenius_inner_replicateCol_fin_one (u v : m → ℝ) :
    ⟪replicateCol (Fin 1) u, replicateCol (Fin 1) v⟫_ℝ = u ⬝ᵥ v := by
  rw [frobenius_real_inner_eq_sum_mul]
  simp [dotProduct]

omit [Fintype p] [DecidableEq m] in
private lemma frobenius_norm_replicateCol_fin_one (u : m → ℝ) :
    ‖replicateCol (Fin 1) u‖ = Real.sqrt (u ⬝ᵥ u) := by
  have hsq : ‖replicateCol (Fin 1) u‖ ^ 2 = u ⬝ᵥ u := by
    rw [← real_inner_self_eq_norm_sq, frobenius_inner_replicateCol_fin_one]
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

omit [Fintype p] [DecidableEq m] in
private lemma mul_replicateCol_fin_one {l : Type*} (M : Matrix l m ℝ) (u : m → ℝ) :
    M * replicateCol (Fin 1) u = replicateCol (Fin 1) (M *ᵥ u) := by
  ext i j
  have hj : j = 0 := Fin.eq_zero j
  subst hj
  simp [Matrix.mul_apply, mulVec, dotProduct]

omit [Fintype p] [Fintype m] [DecidableEq m] in
private lemma eq_zero_of_replicateCol_fin_one {l : Type*} {u : l → ℝ}
    (h : replicateCol (Fin 1) u = 0) : u = 0 := by
  ext i
  simpa only [replicateCol_apply, Matrix.zero_apply, Pi.zero_apply] using
    congrFun (congrFun h i) 0

/-- **Constrained vector Cauchy–Schwarz bound**: if `A *ᵥ δ = 0` and `δ ⬝ᵥ δ ≤ 1`, then
`δ ⬝ᵥ g ≤ Real.sqrt ((A.kernelProj *ᵥ g) ⬝ᵥ (A.kernelProj *ᵥ g))`. -/
theorem dotProduct_le_sqrt_kernelProj_mulVec {A : Matrix p m ℝ} {δ : m → ℝ} (g : m → ℝ)
    (hδ : A *ᵥ δ = 0) (hnorm : δ ⬝ᵥ δ ≤ 1) :
    δ ⬝ᵥ g ≤ Real.sqrt ((A.kernelProj *ᵥ g) ⬝ᵥ (A.kernelProj *ᵥ g)) := by
  have hmul : A * replicateCol (Fin 1) δ = 0 := by
    rw [mul_replicateCol_fin_one, hδ, replicateCol_zero]
  have hfnorm : ‖replicateCol (Fin 1) δ‖ ≤ 1 := by
    rw [frobenius_norm_replicateCol_fin_one]
    exact Real.sqrt_le_one.mpr hnorm
  have hbound := frobenius_inner_le_norm_kernelProj_mul (replicateCol (Fin 1) g) hmul hfnorm
  rwa [frobenius_inner_replicateCol_fin_one, mul_replicateCol_fin_one,
    frobenius_norm_replicateCol_fin_one] at hbound

/-- **Constrained vector maximization over the Euclidean unit kernel ball**: whenever
`p₀ := A.kernelProj *ᵥ g ≠ 0`, `δ₀ := (Real.sqrt (p₀ ⬝ᵥ p₀))⁻¹ • p₀` is a unit-norm kernel
maximizer with `0 < δ₀ ⬝ᵥ g`. -/
theorem isMaxOn_dotProduct_kernelProj_mulVec (A : Matrix p m ℝ) (g : m → ℝ)
    (hp : A.kernelProj *ᵥ g ≠ 0) :
    let p₀ := A.kernelProj *ᵥ g
    let δ₀ := (Real.sqrt (p₀ ⬝ᵥ p₀))⁻¹ • p₀
    A *ᵥ δ₀ = 0 ∧ δ₀ ⬝ᵥ δ₀ = 1 ∧ 0 < δ₀ ⬝ᵥ g ∧
      IsMaxOn (fun δ ↦ δ ⬝ᵥ g) {v : m → ℝ | A *ᵥ v = 0 ∧ v ⬝ᵥ v ≤ 1} δ₀ := by
  intro p₀ δ₀
  -- Step 1: Embed `p₀ = A.kernelProj *ᵥ g` as a 1-column matrix and apply Frobenius maximization.
  let P : Matrix m (Fin 1) ℝ := A.kernelProj * replicateCol (Fin 1) g
  have hPeq : P = replicateCol (Fin 1) p₀ := mul_replicateCol_fin_one A.kernelProj g
  have hPne : P ≠ 0 := fun h0 ↦ hp (eq_zero_of_replicateCol_fin_one (hPeq.symm.trans h0))
  obtain ⟨hker, hnorm, hpos, hmax⟩ :=
    isMaxOn_frobenius_inner_kernelProj_mul A (replicateCol (Fin 1) g) hPne
  have hnormP : ‖P‖ = Real.sqrt (p₀ ⬝ᵥ p₀) := by
    rw [hPeq, frobenius_norm_replicateCol_fin_one]
  have hΔeq : ‖P‖⁻¹ • P = replicateCol (Fin 1) δ₀ := by
    rw [hnormP, hPeq]
    ext i j
    simp [δ₀]
  -- Step 2: Pull kernel membership, unit Euclidean norm, and positivity back to `δ₀`.
  have hker_v : A *ᵥ δ₀ = 0 :=
    eq_zero_of_replicateCol_fin_one (by rw [← mul_replicateCol_fin_one, ← hΔeq]; exact hker)
  have hnorm_v : δ₀ ⬝ᵥ δ₀ = 1 := by
    have h1 : Real.sqrt (δ₀ ⬝ᵥ δ₀) = 1 := by
      rw [← frobenius_norm_replicateCol_fin_one, ← hΔeq]
      exact hnorm
    have hnonneg : 0 ≤ δ₀ ⬝ᵥ δ₀ := by
      simpa only [star_trivial] using dotProduct_star_self_nonneg δ₀
    have hsq := congrArg (· ^ 2) h1
    simpa only [Real.sq_sqrt hnonneg, one_pow] using hsq
  have hpos_v : 0 < δ₀ ⬝ᵥ g := by
    rw [← frobenius_inner_replicateCol_fin_one, ← hΔeq]
    exact hpos
  -- Step 3: Transfer global optimality from the Frobenius unit kernel ball to `m → ℝ`.
  refine ⟨hker_v, hnorm_v, hpos_v, fun v hv ↦ ?_⟩
  have hvmul : A * replicateCol (Fin 1) v = 0 := by
    rw [mul_replicateCol_fin_one, hv.1, replicateCol_zero]
  have hvnorm : ‖replicateCol (Fin 1) v‖ ≤ 1 := by
    rw [frobenius_norm_replicateCol_fin_one]
    exact Real.sqrt_le_one.mpr hv.2
  have hle : ⟪replicateCol (Fin 1) v, replicateCol (Fin 1) g⟫_ℝ ≤
      ⟪‖P‖⁻¹ • P, replicateCol (Fin 1) g⟫_ℝ := hmax ⟨hvmul, hvnorm⟩
  change v ⬝ᵥ g ≤ δ₀ ⬝ᵥ g
  simpa only [frobenius_inner_replicateCol_fin_one, hΔeq] using hle

end Frobenius

end PosSemidefAndFrobenius

/-! ### 5. Concrete witnesses (`Fin 2`, `Fin 3` over `ℝ`) -/

section Witnesses

/-- Concrete `1 × 3` nonzero row-vector witness verifying explicit evaluation of `A.kernelProj`,
strict rank deficiency `A.rank < 3`, rank formula `A.kernelProj.rank = 2`, and `A.kernelProj ≠ 0`.
-/
theorem kernelProj_fin_one_three_witness :
    let v : Fin 3 → ℝ := fun j ↦ match j with | 0 => 1 | 1 => 1 | 2 => 0
    let A : Matrix (Fin 1) (Fin 3) ℝ := Matrix.of fun _ ↦ v
    A.rank = 1 ∧
      A.rank < Fintype.card (Fin 3) ∧
      A.kernelProj.rank = 2 ∧
      A.kernelProj ≠ 0 ∧
      A.kernelProj = Matrix.of fun i j ↦
        match i, j with
        | 0, 0 => (1 / 2 : ℝ)
        | 0, 1 => -(1 / 2 : ℝ)
        | 1, 0 => -(1 / 2 : ℝ)
        | 1, 1 => (1 / 2 : ℝ)
        | 2, 2 => 1
        | _, _ => 0 := by
  intro v A
  have hvne : v ≠ 0 := Function.ne_iff.mpr ⟨0, by norm_num [v]⟩
  have hvv : v ⬝ᵥ v = 2 := by
    norm_num [dotProduct, Fin.sum_univ_three, v]
  have hproj : A.kernelProj = Matrix.of fun i j ↦
      match i, j with
      | 0, 0 => (1 / 2 : ℝ)
      | 0, 1 => -(1 / 2 : ℝ)
      | 1, 0 => -(1 / 2 : ℝ)
      | 1, 1 => (1 / 2 : ℝ)
      | 2, 2 => 1
      | _, _ => 0 := by
    rw [show A = Matrix.of (fun _ : Fin 1 ↦ v) from rfl,
      kernelProj_rowVec_eq_one_sub hvne, hvv]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.sub_apply, Matrix.one_apply, vecMulVec_apply, v]
  have hArank : A.rank = 1 := by
    have hinj := vecMul_injective_rowVec hvne
    simpa [A] using (Matrix.rank_eq_card_iff_vecMul_injective A).mpr hinj
  have hlt : A.rank < Fintype.card (Fin 3) := by
    rw [hArank, Fintype.card_fin]
    omega
  have hkrank : A.kernelProj.rank = 2 := by
    rw [rank_kernelProj, hArank, Fintype.card_fin]
  exact ⟨hArank, hlt, hkrank, kernelProj_ne_zero_of_rank_lt hlt, hproj⟩

/-- Concrete `2 × 2` idempotent diagonal commutation witness for
`Matrix.commute_kernelProj_mul_right` with `B = [[2, 3]]` and `D = diag(1, 0)`. -/
theorem commute_kernelProj_mul_right_fin_two_witness :
    let B : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ match j with | 0 => 2 | 1 => 3
    let D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal fun i ↦ match i with | 0 => 1 | 1 => 0
    D.IsHermitian ∧
      D * D = D ∧
      Commute D (B * D).kernelProj ∧
      (B * D).kernelProj = Matrix.diagonal fun i ↦ match i with | 0 => 0 | 1 => 1 := by
  intro B D
  have hD : D.IsHermitian := isHermitian_diagonal _
  have hDidem : D * D = D := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [D, Matrix.mul_apply, Fin.sum_univ_two]
  have hcomm : Commute D (B * D).kernelProj := commute_kernelProj_mul_right B hD hDidem
  let u : Fin 2 → ℝ := fun j ↦ match j with | 0 => 2 | 1 => 0
  have hBD : B * D = Matrix.of fun _ : Fin 1 ↦ u := by
    ext i j
    fin_cases i
    fin_cases j <;> norm_num [B, D, u, Matrix.mul_apply, Fin.sum_univ_two]
  have hune : u ≠ 0 := Function.ne_iff.mpr ⟨0, by norm_num [u]⟩
  have huu : u ⬝ᵥ u = 4 := by
    norm_num [dotProduct, Fin.sum_univ_two, u]
  have hproj : (B * D).kernelProj =
      Matrix.diagonal fun i ↦ match i with | 0 => 0 | 1 => 1 := by
    rw [hBD, kernelProj_rowVec_eq_one_sub hune, huu]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.sub_apply, Matrix.one_apply, vecMulVec_apply, Matrix.diagonal_apply, u]
  exact ⟨hD, hDidem, hcomm, hproj⟩

/-- Concrete `2 × 2` sharpness witness showing that when `A = [[1, 1]]` and `D = diag(1, 2)`,
`D` is Hermitian (`IsHermitian`), `A * D ≠ A`, and `D` does not commute with `A.kernelProj`. -/
theorem not_commute_kernelProj_fin_two_witness :
    let A : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ _ ↦ (1 : ℝ)
    let D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal fun i ↦ match i with | 0 => 1 | 1 => 2
    D.IsHermitian ∧ A * D ≠ A ∧ ¬ Commute D A.kernelProj := by
  intro A D
  have hD : D.IsHermitian := isHermitian_diagonal _
  have hADne : A * D ≠ A := by
    intro h
    have h01 := congrArg (fun M : Matrix (Fin 1) (Fin 2) ℝ ↦ M 0 1) h
    norm_num [A, D, Matrix.mul_apply, Fin.sum_univ_two] at h01
  let v : Fin 2 → ℝ := fun _ ↦ 1
  have hvne : v ≠ 0 := Function.ne_iff.mpr ⟨0, by norm_num [v]⟩
  have hvv : v ⬝ᵥ v = 2 := by
    norm_num [dotProduct, Fin.sum_univ_two, v]
  have hproj : A.kernelProj = Matrix.of fun i j ↦
      match i, j with
      | 0, 0 => (1 / 2 : ℝ)
      | 0, 1 => -(1 / 2 : ℝ)
      | 1, 0 => -(1 / 2 : ℝ)
      | 1, 1 => (1 / 2 : ℝ) := by
    rw [show A = Matrix.of (fun _ : Fin 1 ↦ v) from rfl,
      kernelProj_rowVec_eq_one_sub hvne, hvv]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.sub_apply, Matrix.one_apply, vecMulVec_apply, v]
  refine ⟨hD, hADne, fun hcomm ↦ ?_⟩
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1) hcomm.eq
  rw [hproj] at h01
  norm_num [D, Matrix.mul_apply, Fin.sum_univ_two] at h01

end Witnesses

end Matrix
