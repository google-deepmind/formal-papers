module

public import PaperLib.Analysis.Matrix.SpectralSet
public import PaperLib.LinearAlgebra.Matrix.RealCayley
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Algebra.Star.SelfAdjoint
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.Matrix.Trace
public import TauCeti.Analysis.Matrix.Cayley

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-!
# Skew-Symmetric and Skew-Hermitian Matrices, Decompositions, and Unitary Cayley Transform

This module develops foundational theory for skew-symmetric and skew-Hermitian matrices,
Cartesian symmetric/skew-symmetric and Hermitian/skew-Hermitian decompositions with Frobenius
orthogonality, and the complex unitary Cayley transform, all under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Extended `Matrix.IsSkewSymm` API**: characteristic-zero diagonal, quadratic form, and trace
   vanishing, congruence and Lie-bracket closure, symmetry and negative semidefiniteness of `A ^ 2`,
   determinant parity and odd-order determinant vanishing, triviality of simultaneously symmetric
   and skew-symmetric matrices, and `det (realCayley A) = 1` for real skew-symmetric `A`.
2. **Canonical `Matrix.IsSkewHermitian` API**: entrywise characterization, equivalence with
   `skewAdjoint (Matrix n n R)` and with `Matrix.IsSkewSymm` under `[TrivialStar R]`, closure
   under algebraic operations, congruence, and Lie brackets, positive semidefiniteness of
   `-(A ^ 2)`, purely imaginary diagonal, trace, quadratic form, and eigenvalues, and the
   `I`-scaling correspondence with `Matrix.IsHermitian`.
3. **Symmetric / skew-symmetric decomposition**: `Matrix.symmetricPart` and
   `Matrix.skewSymmetricPart`, uniqueness of `A = S + K`, and Frobenius orthogonality and
   Pythagorean trace identity.
4. **Bridge to `Matrix.hermitianPart` and `Matrix.skewHermitianPart`**: characterization of the
   skew-Hermitian component `I • A.skewHermitianPart`, uniqueness, Frobenius orthogonality and
   Pythagorean trace identity, and real-to-complex compatibility.
5. **Complex unitary Cayley transform**: identification `realCayley A = cayley (I • A)`,
   nonsingularity of `1 ± A`, unitarity `realCayley A ∈ unitaryGroup n ℂ`, involutivity
   `realCayley (realCayley A) = A`, and the converse on unitary matrices with `IsUnit (1 + U).det`.
6. **Non-degenerate witnesses**: explicit `Fin 2` and `Fin 3` real skew-symmetric examples and a
   `Fin 2` complex skew-Hermitian example with nonzero imaginary diagonal.

## Main declarations

* `Matrix.IsSkewSymm.diag_eq_zero_of_charZero`,
  `Matrix.IsSkewSymm.dotProduct_mulVec_self_of_charZero`,
  `Matrix.IsSkewSymm.trace_eq_zero`, `Matrix.IsSkewSymm.transpose_mul_mul`,
  `Matrix.IsSkewSymm.lie_bracket`, `Matrix.IsSkewSymm.neg_sq_posSemidef`,
  `Matrix.IsSkewSymm.det_eq_zero_of_odd`, `Matrix.IsSkewSymm.det_realCayley_eq_one`
* `Matrix.IsSkewHermitian`, `Matrix.isSkewHermitian_def`,
  `Matrix.isSkewHermitian_iff_mem_skewAdjoint`, `Matrix.isSkewSymm_iff_isSkewHermitian`,
  `Matrix.IsSkewHermitian.neg_sq_posSemidef`, `Matrix.IsSkewHermitian.re_eigenvalue_eq_zero`,
  `Matrix.isSkewHermitian_iff_isHermitian_I_smul`
* `Matrix.symmetricPart`, `Matrix.skewSymmetricPart`,
  `Matrix.symmetricPart_add_skewSymmetricPart`,
  `Matrix.eq_symmetricPart_and_skewSymmetricPart_of_add`,
  `Matrix.IsSymm.trace_transpose_mul_eq_zero_of_isSkewSymm`,
  `Matrix.trace_transpose_mul_self_eq_symmetricPart_add_skewSymmetricPart`
* `Matrix.isSkewHermitian_I_smul_skewHermitianPart`,
  `Matrix.eq_hermitianPart_and_I_smul_skewHermitianPart_of_add`,
  `Matrix.IsHermitian.re_trace_conjTranspose_mul_eq_zero_of_isSkewHermitian`,
  `Matrix.trace_conjTranspose_mul_self_eq_hermitianPart_add_skewHermitianPart`
* `Matrix.realCayley_eq_cayley_I_smul`,
  `Matrix.IsSkewHermitian.realCayley_mem_unitaryGroup`,
  `Matrix.IsSkewHermitian.realCayley_realCayley`,
  `Matrix.isSkewHermitian_realCayley_of_mem_unitaryGroup`

## References

* Yingxi Miao, Changjian Xie, *Efficient Hermitian and skew-Hermitian splitting methods for
  linear systems in micromagnetic simulations*, arXiv:2608.24576 (2026) (source licensed under
  CC BY 4.0).
-/

public section

namespace Matrix

/-! ### Section 1: Extended `Matrix.IsSkewSymm` API -/

section ExtendedSkewSymm

private lemma isSMulRegular_two_of_charZero {R : Type*} [Ring R] [NoZeroDivisors R] [CharZero R] :
    IsSMulRegular R (2 : R) :=
  fun _ _ h ↦ mul_left_cancel₀ two_ne_zero h

/-- Diagonal entries of a skew-symmetric matrix vanish in characteristic zero without zero
divisors. -/
theorem IsSkewSymm.diag_eq_zero_of_charZero {n R : Type*} [Ring R] [NoZeroDivisors R]
    [CharZero R] {A : Matrix n n R} (hA : A.IsSkewSymm) (i : n) : A i i = 0 :=
  hA.diag_eq_zero isSMulRegular_two_of_charZero i

/-- The quadratic form `x ⬝ᵥ (A *ᵥ x)` of a skew-symmetric matrix vanishes in characteristic
zero without zero divisors. -/
theorem IsSkewSymm.dotProduct_mulVec_self_of_charZero {n R : Type*} [Fintype n] [CommRing R]
    [NoZeroDivisors R] [CharZero R] {A : Matrix n n R} (hA : A.IsSkewSymm) (x : n → R) :
    x ⬝ᵥ (A *ᵥ x) = 0 :=
  hA.dotProduct_mulVec_self isSMulRegular_two_of_charZero x

/-- The trace of a skew-symmetric matrix vanishes when multiplication by `2` is regular. -/
theorem IsSkewSymm.trace_eq_zero {n R : Type*} [Fintype n] [Ring R]
    (h2 : IsSMulRegular R (2 : R)) {A : Matrix n n R} (hA : A.IsSkewSymm) :
    A.trace = 0 := by
  simp [Matrix.trace, Matrix.diag, hA.diag_eq_zero h2]

/-- The trace of a skew-symmetric matrix vanishes in characteristic zero without zero divisors. -/
theorem IsSkewSymm.trace_eq_zero_of_charZero {n R : Type*} [Fintype n] [Ring R]
    [NoZeroDivisors R] [CharZero R] {A : Matrix n n R} (hA : A.IsSkewSymm) :
    A.trace = 0 :=
  hA.trace_eq_zero isSMulRegular_two_of_charZero

/-- Principal submatrices of a skew-symmetric matrix are skew-symmetric. -/
theorem IsSkewSymm.submatrix {m n R : Type*} [Neg R] {A : Matrix n n R}
    (hA : A.IsSkewSymm) (f : m → n) : (A.submatrix f f).IsSkewSymm :=
  IsSkewSymm.ext fun i j ↦ hA.apply (f i) (f j)

/-- Congruence `Pᵀ * A * P` preserves skew-symmetry over a commutative ring. -/
theorem IsSkewSymm.transpose_mul_mul {m n R : Type*} [Fintype n] [CommRing R]
    {A : Matrix n n R} (hA : A.IsSkewSymm) (P : Matrix n m R) :
    (Pᵀ * A * P).IsSkewSymm := by
  rw [isSkewSymm_def, transpose_mul, transpose_mul, transpose_transpose, hA.transpose_eq,
    Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]

/-- Congruence `P * A * Pᵀ` preserves skew-symmetry over a commutative ring. -/
theorem IsSkewSymm.mul_mul_transpose {m n R : Type*} [Fintype n] [CommRing R]
    {A : Matrix n n R} (hA : A.IsSkewSymm) (P : Matrix m n R) :
    (P * A * Pᵀ).IsSkewSymm := by
  simpa [transpose_transpose] using hA.transpose_mul_mul Pᵀ

/-- The commutator `A * B - B * A` of two skew-symmetric matrices is skew-symmetric. -/
theorem IsSkewSymm.lie_bracket {n R : Type*} [Fintype n] [CommRing R]
    {A B : Matrix n n R} (hA : A.IsSkewSymm) (hB : B.IsSkewSymm) :
    (A * B - B * A).IsSkewSymm := by
  rw [isSkewSymm_def, transpose_sub, transpose_mul, transpose_mul, hA.transpose_eq,
    hB.transpose_eq, neg_mul_neg, neg_mul_neg, neg_sub]

/-- The Lie bracket `⁅A, B⁆` of two skew-symmetric matrices is skew-symmetric. -/
theorem IsSkewSymm.lie {n R : Type*} [Fintype n] [CommRing R]
    {A B : Matrix n n R} (hA : A.IsSkewSymm) (hB : B.IsSkewSymm) :
    ⁅A, B⁆.IsSkewSymm :=
  hA.lie_bracket hB

/-- The product `A * A` of a skew-symmetric matrix with itself is symmetric. -/
theorem IsSkewSymm.mul_self_isSymm {n R : Type*} [Fintype n] [CommRing R]
    {A : Matrix n n R} (hA : A.IsSkewSymm) : (A * A).IsSymm := by
  rw [IsSymm, transpose_mul, hA.transpose_eq, neg_mul_neg]

/-- The square `A ^ 2` of a skew-symmetric matrix is symmetric. -/
theorem IsSkewSymm.sq_isSymm {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    {A : Matrix n n R} (hA : A.IsSkewSymm) : (A ^ 2).IsSymm := by
  rw [sq]
  exact hA.mul_self_isSymm

/-- For a real skew-symmetric matrix `A`, `-(A ^ 2)` is positive semidefinite. -/
theorem IsSkewSymm.neg_sq_posSemidef {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsSkewSymm) : (-(A ^ 2)).PosSemidef := by
  have heq : -(A ^ 2) = Aᴴ * A := by
    rw [sq, conjTranspose_eq_transpose_of_trivial, hA.transpose_eq, neg_mul]
  rw [heq]
  exact posSemidef_conjTranspose_mul_self A

/-- For a real skew-symmetric matrix `A`, `x ⬝ᵥ (A ^ 2 *ᵥ x) ≤ 0` for every vector `x`. -/
theorem IsSkewSymm.dotProduct_mulVec_sq_nonpos {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsSkewSymm) (x : n → ℝ) :
    x ⬝ᵥ (A ^ 2 *ᵥ x) ≤ 0 := by
  have h0 : 0 ≤ star x ⬝ᵥ (-(A ^ 2) *ᵥ x) := hA.neg_sq_posSemidef.dotProduct_mulVec_nonneg x
  rw [star_trivial, neg_mulVec, dotProduct_neg] at h0
  linarith

/-- Determinant parity identity `A.det = (-1) ^ |n| * A.det` for a skew-symmetric matrix. -/
theorem IsSkewSymm.det_eq_neg_one_pow_mul_det {n R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] {A : Matrix n n R} (hA : A.IsSkewSymm) :
    A.det = (-1 : R) ^ Fintype.card n * A.det := by
  calc A.det = Aᵀ.det := (det_transpose A).symm
    _ = (-A).det := by rw [hA.transpose_eq]
    _ = (-1 : R) ^ Fintype.card n * A.det := det_neg A

/-- A skew-symmetric matrix of odd order has determinant `0` when multiplication by `2` is
regular. -/
theorem IsSkewSymm.det_eq_zero_of_odd {n R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] (h2 : IsSMulRegular R (2 : R)) (hn : Odd (Fintype.card n))
    {A : Matrix n n R} (hA : A.IsSkewSymm) : A.det = 0 := by
  have h1 : A.det = -A.det := by
    have h := hA.det_eq_neg_one_pow_mul_det
    rw [hn.neg_one_pow, neg_one_mul] at h
    exact h
  apply h2
  change (2 : R) * A.det = (2 : R) * 0
  rw [mul_zero, two_mul]
  nth_rw 2 [h1]
  exact add_neg_cancel A.det

/-- A skew-symmetric matrix of odd order over a characteristic-zero domain has determinant `0`. -/
theorem IsSkewSymm.det_eq_zero_of_odd_charZero {n R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] [NoZeroDivisors R] [CharZero R] (hn : Odd (Fintype.card n))
    {A : Matrix n n R} (hA : A.IsSkewSymm) : A.det = 0 :=
  hA.det_eq_zero_of_odd isSMulRegular_two_of_charZero hn

/-- When multiplication by `2` is regular, a skew-symmetric matrix is symmetric if and only if
it is zero. -/
theorem IsSkewSymm.isSymm_iff_eq_zero {n R : Type*} [Ring R]
    (h2 : IsSMulRegular R (2 : R)) {A : Matrix n n R} (hA : A.IsSkewSymm) :
    A.IsSymm ↔ A = 0 := by
  refine ⟨fun hS ↦ ?_, fun h0 ↦ h0 ▸ isSymm_zero⟩
  ext i j
  have h : A i j = -A i j := by
    calc A i j = Aᵀ i j := (congrFun (congrFun hS.eq i) j).symm
      _ = (-A) i j := congrFun (congrFun hA.transpose_eq i) j
      _ = -A i j := rfl
  apply h2
  change (2 : R) * A i j = (2 : R) * 0
  rw [mul_zero, two_mul]
  nth_rw 2 [h]
  exact add_neg_cancel (A i j)

/-- The real Cayley transform of a real skew-symmetric matrix has determinant `1`, and thus lies
in the special orthogonal group. -/
theorem IsSkewSymm.det_realCayley_eq_one {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsSkewSymm) : (realCayley A).det = 1 := by
  have htr : (1 + A)ᵀ = 1 - A := by
    rw [transpose_add, transpose_one, hA.transpose_eq, sub_eq_add_neg]
  have hmul : (realCayley A).det * (1 + A).det = 1 * (1 + A).det := by
    rw [← det_mul, hA.realCayley_mul_one_add, ← htr, det_transpose, one_mul]
  exact mul_right_cancel₀ hA.isUnit_det_one_add.ne_zero hmul

end ExtendedSkewSymm

/-! ### Section 2: Canonical `Matrix.IsSkewHermitian` API -/

section SkewHermitian

/-- A square matrix `A` is skew-Hermitian if `Aᴴ = -A`. -/
def IsSkewHermitian {n R : Type*} [Star R] [Neg R] (A : Matrix n n R) : Prop :=
  Aᴴ = -A

/-- Unfolding of `Matrix.IsSkewHermitian`. -/
theorem isSkewHermitian_def {n R : Type*} [Star R] [Neg R] (A : Matrix n n R) :
    A.IsSkewHermitian ↔ Aᴴ = -A :=
  Iff.rfl

/-- Entrywise characterization of `Matrix.IsSkewHermitian`. -/
theorem IsSkewHermitian.ext_iff {n R : Type*} [Star R] [Neg R] {A : Matrix n n R} :
    A.IsSkewHermitian ↔ ∀ i j, star (A j i) = -A i j :=
  ⟨fun h i j ↦ congrFun (congrFun h i) j, fun h ↦ Matrix.ext fun i j ↦ h i j⟩

/-- Entrywise constructor for `Matrix.IsSkewHermitian`. -/
theorem IsSkewHermitian.ext {n R : Type*} [Star R] [Neg R] {A : Matrix n n R}
    (h : ∀ i j, star (A j i) = -A i j) : A.IsSkewHermitian :=
  Matrix.ext h

/-- Entrywise conjugate-transposition identity for a skew-Hermitian matrix. -/
theorem IsSkewHermitian.apply {n R : Type*} [Star R] [Neg R] {A : Matrix n n R}
    (hA : A.IsSkewHermitian) (i j : n) : star (A j i) = -A i j :=
  IsSkewHermitian.ext_iff.1 hA i j

/-- Conjugate-transpose identity `Aᴴ = -A` for a skew-Hermitian matrix. -/
theorem IsSkewHermitian.conjTranspose_eq {n R : Type*} [Star R] [Neg R] {A : Matrix n n R}
    (hA : A.IsSkewHermitian) : Aᴴ = -A :=
  hA

/-- `Matrix.IsSkewHermitian` coincides with membership in `skewAdjoint (Matrix n n R)`. -/
theorem isSkewHermitian_iff_mem_skewAdjoint {n R : Type*} [AddCommGroup R] [StarAddMonoid R]
    {A : Matrix n n R} : A.IsSkewHermitian ↔ A ∈ skewAdjoint (Matrix n n R) := by
  rw [isSkewHermitian_def, skewAdjoint.mem_iff, star_eq_conjTranspose]

/-- Under a trivial star operation, skew-symmetry and skew-Hermiticity coincide. -/
theorem isSkewSymm_iff_isSkewHermitian {n R : Type*} [Star R] [TrivialStar R] [Neg R]
    {A : Matrix n n R} : A.IsSkewSymm ↔ A.IsSkewHermitian := by
  rw [isSkewSymm_def, isSkewHermitian_def, conjTranspose_eq_transpose_of_trivial]

/-- Under a trivial star operation, skew-symmetry coincides with membership in `skewAdjoint`. -/
theorem isSkewSymm_iff_mem_skewAdjoint {n R : Type*} [AddCommGroup R] [StarAddMonoid R]
    [TrivialStar R] {A : Matrix n n R} :
    A.IsSkewSymm ↔ A ∈ skewAdjoint (Matrix n n R) :=
  isSkewSymm_iff_isSkewHermitian.trans isSkewHermitian_iff_mem_skewAdjoint

@[simp]
theorem isSkewHermitian_zero {n R : Type*} [AddGroup R] [StarAddMonoid R] :
    (0 : Matrix n n R).IsSkewHermitian := by
  rw [isSkewHermitian_def, conjTranspose_zero, neg_zero]

@[simp]
theorem IsSkewHermitian.neg {n R : Type*} [AddGroup R] [StarAddMonoid R] {A : Matrix n n R}
    (hA : A.IsSkewHermitian) : (-A).IsSkewHermitian := by
  rw [isSkewHermitian_def, conjTranspose_neg, hA.conjTranspose_eq]

@[simp]
theorem isSkewHermitian_neg_iff {n R : Type*} [AddGroup R] [StarAddMonoid R] (A : Matrix n n R) :
    (-A).IsSkewHermitian ↔ A.IsSkewHermitian := by
  refine ⟨fun h ↦ ?_, IsSkewHermitian.neg⟩
  rw [← neg_neg A]
  exact h.neg

@[simp]
theorem IsSkewHermitian.add {n R : Type*} [AddCommGroup R] [StarAddMonoid R]
    {A B : Matrix n n R} (hA : A.IsSkewHermitian) (hB : B.IsSkewHermitian) :
    (A + B).IsSkewHermitian := by
  rw [isSkewHermitian_def, conjTranspose_add, hA.conjTranspose_eq, hB.conjTranspose_eq, neg_add]

@[simp]
theorem IsSkewHermitian.sub {n R : Type*} [AddCommGroup R] [StarAddMonoid R]
    {A B : Matrix n n R} (hA : A.IsSkewHermitian) (hB : B.IsSkewHermitian) :
    (A - B).IsSkewHermitian := by
  rw [sub_eq_add_neg]
  exact hA.add hB.neg

/-- Scaling a skew-Hermitian matrix by a self-adjoint scalar preserves skew-Hermiticity. -/
theorem IsSkewHermitian.smul_selfAdjoint {n R M : Type*} [Monoid R] [Star R] [AddCommGroup M]
    [StarAddMonoid M] [DistribMulAction R M] [StarModule R M]
    {c : R} (hc : IsSelfAdjoint c) {A : Matrix n n M} (hA : A.IsSkewHermitian) :
    (c • A).IsSkewHermitian := by
  rw [isSkewHermitian_def, conjTranspose_smul, hc.star_eq, hA.conjTranspose_eq, smul_neg]

/-- Scaling a skew-Hermitian matrix over an `RCLike` field by a real scalar preserves
skew-Hermiticity. -/
theorem IsSkewHermitian.smul_real {n 𝕜 : Type*} [RCLike 𝕜] {c : ℝ} {A : Matrix n n 𝕜}
    (hA : A.IsSkewHermitian) : (c • A).IsSkewHermitian :=
  hA.smul_selfAdjoint (IsSelfAdjoint.all c)

/-- Principal submatrices of a skew-Hermitian matrix are skew-Hermitian. -/
theorem IsSkewHermitian.submatrix {m n R : Type*} [Star R] [Neg R] {A : Matrix n n R}
    (hA : A.IsSkewHermitian) (f : m → n) : (A.submatrix f f).IsSkewHermitian :=
  IsSkewHermitian.ext fun i j ↦ hA.apply (f i) (f j)

/-- Star-congruence `Pᴴ * A * P` preserves skew-Hermiticity. -/
theorem IsSkewHermitian.conjTranspose_mul_mul {m n R : Type*} [Fintype n] [Ring R] [StarRing R]
    {A : Matrix n n R} (hA : A.IsSkewHermitian) (P : Matrix n m R) :
    (Pᴴ * A * P).IsSkewHermitian := by
  rw [isSkewHermitian_def, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
    hA.conjTranspose_eq, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]

/-- Star-congruence `P * A * Pᴴ` preserves skew-Hermiticity. -/
theorem IsSkewHermitian.mul_mul_conjTranspose {m n R : Type*} [Fintype n] [Ring R] [StarRing R]
    {A : Matrix n n R} (hA : A.IsSkewHermitian) (P : Matrix m n R) :
    (P * A * Pᴴ).IsSkewHermitian := by
  simpa [conjTranspose_conjTranspose] using hA.conjTranspose_mul_mul Pᴴ

/-- The commutator `A * B - B * A` of two skew-Hermitian matrices is skew-Hermitian. -/
theorem IsSkewHermitian.lie_bracket {n R : Type*} [Fintype n] [Ring R] [StarRing R]
    {A B : Matrix n n R} (hA : A.IsSkewHermitian) (hB : B.IsSkewHermitian) :
    (A * B - B * A).IsSkewHermitian := by
  rw [isSkewHermitian_def, conjTranspose_sub, conjTranspose_mul, conjTranspose_mul,
    hA.conjTranspose_eq, hB.conjTranspose_eq, neg_mul_neg, neg_mul_neg, neg_sub]

/-- The product `A * A` of a skew-Hermitian matrix with itself is Hermitian. -/
theorem IsSkewHermitian.mul_self_isHermitian {n R : Type*} [Fintype n] [Ring R] [StarRing R]
    {A : Matrix n n R} (hA : A.IsSkewHermitian) : (A * A).IsHermitian := by
  rw [IsHermitian, conjTranspose_mul, hA.conjTranspose_eq, neg_mul_neg]

/-- The square `A ^ 2` of a skew-Hermitian matrix is Hermitian. -/
theorem IsSkewHermitian.sq_isHermitian {n R : Type*} [Fintype n] [DecidableEq n] [Ring R]
    [StarRing R] {A : Matrix n n R} (hA : A.IsSkewHermitian) : (A ^ 2).IsHermitian := by
  rw [sq]
  exact hA.mul_self_isHermitian

/-- For a skew-Hermitian matrix `A` over a star-ordered ring (in particular, `ℝ` or `ℂ` under
`ComplexOrder`), `-(A ^ 2)` is positive semidefinite. -/
theorem IsSkewHermitian.neg_sq_posSemidef {n R : Type*} [Fintype n] [DecidableEq n] [Ring R]
    [PartialOrder R] [StarRing R] [StarOrderedRing R]
    {A : Matrix n n R} (hA : A.IsSkewHermitian) : (-(A ^ 2)).PosSemidef := by
  have heq : -(A ^ 2) = Aᴴ * A := by
    rw [sq, hA.conjTranspose_eq, neg_mul]
  rw [heq]
  exact posSemidef_conjTranspose_mul_self A

/-- Each diagonal entry of a skew-Hermitian matrix satisfies `star (A i i) = -A i i`. -/
theorem IsSkewHermitian.star_diag {n R : Type*} [Star R] [Neg R] {A : Matrix n n R}
    (hA : A.IsSkewHermitian) (i : n) : star (A i i) = -A i i :=
  hA.apply i i

/-- Each diagonal entry of a skew-Hermitian matrix over an `RCLike` field has zero real part. -/
theorem IsSkewHermitian.re_diag_eq_zero {n 𝕜 : Type*} [RCLike 𝕜] {A : Matrix n n 𝕜}
    (hA : A.IsSkewHermitian) (i : n) : RCLike.re (A i i) = 0 := by
  have h := congrArg RCLike.re (hA.star_diag i)
  simp only [RCLike.star_def, RCLike.conj_re, map_neg] at h
  linarith

/-- The trace of a skew-Hermitian matrix over an `RCLike` field has zero real part. -/
theorem IsSkewHermitian.re_trace_eq_zero {n 𝕜 : Type*} [Fintype n] [RCLike 𝕜]
    {A : Matrix n n 𝕜} (hA : A.IsSkewHermitian) : RCLike.re A.trace = 0 := by
  simp [Matrix.trace, Matrix.diag, map_sum, hA.re_diag_eq_zero]

/-- The Hermitian quadratic form `star x ⬝ᵥ (A *ᵥ x)` of a skew-Hermitian matrix has zero real
part. -/
theorem IsSkewHermitian.re_dotProduct_mulVec_self {n 𝕜 : Type*} [Fintype n] [RCLike 𝕜]
    {A : Matrix n n 𝕜} (hA : A.IsSkewHermitian) (x : n → 𝕜) :
    RCLike.re (star x ⬝ᵥ (A *ᵥ x)) = 0 := by
  have hstar : star (star x ⬝ᵥ (A *ᵥ x)) = -(star x ⬝ᵥ (A *ᵥ x)) := by
    calc star (star x ⬝ᵥ (A *ᵥ x))
        = star (A *ᵥ x) ⬝ᵥ star (star x) := by
          simp only [dotProduct, star_sum, star_mul, mul_comm, Pi.star_apply]
      _ = (star x ᵥ* Aᴴ) ⬝ᵥ x := by rw [star_mulVec, star_star]
      _ = star x ⬝ᵥ (Aᴴ *ᵥ x) := by rw [dotProduct_mulVec]
      _ = -(star x ⬝ᵥ (A *ᵥ x)) := by rw [hA.conjTranspose_eq, neg_mulVec, dotProduct_neg]
  have hre := congrArg RCLike.re hstar
  simp only [RCLike.star_def, RCLike.conj_re, map_neg] at hre
  linarith

/-- A complex square matrix `A` is skew-Hermitian if and only if `I • A` is Hermitian. -/
theorem isSkewHermitian_iff_isHermitian_I_smul {n : Type*} {A : Matrix n n ℂ} :
    A.IsSkewHermitian ↔ (Complex.I • A).IsHermitian := by
  rw [isSkewHermitian_def, IsHermitian, conjTranspose_smul, Complex.star_def, Complex.conj_I,
    neg_smul]
  refine ⟨fun h ↦ by rw [h, smul_neg, neg_neg], fun h ↦ ?_⟩
  have h1 := congrArg (Complex.I • ·) h
  simp only [smul_neg, smul_smul, Complex.I_mul_I, neg_one_smul, neg_neg] at h1
  exact h1

/-- If `A` is a complex skew-Hermitian matrix, then `I • A` is Hermitian. -/
theorem IsSkewHermitian.isHermitian_I_smul {n : Type*} {A : Matrix n n ℂ}
    (hA : A.IsSkewHermitian) : (Complex.I • A).IsHermitian :=
  isSkewHermitian_iff_isHermitian_I_smul.1 hA

/-- If `A` is a complex Hermitian matrix, then `I • A` is skew-Hermitian. -/
theorem IsHermitian.isSkewHermitian_I_smul {n : Type*} {A : Matrix n n ℂ}
    (hA : A.IsHermitian) : (Complex.I • A).IsSkewHermitian := by
  rw [isSkewHermitian_iff_isHermitian_I_smul, smul_smul, Complex.I_mul_I, neg_one_smul]
  exact hA.neg

/-- Every eigenvalue of a complex skew-Hermitian matrix is purely imaginary. -/
theorem IsSkewHermitian.re_eigenvalue_eq_zero {n : Type*} [Fintype n]
    {A : Matrix n n ℂ} (hA : A.IsSkewHermitian) {v : n → ℂ} (hv : v ≠ 0) {μ : ℂ}
    (hAv : A *ᵥ v = μ • v) : μ.re = 0 := by
  have hre : (star v ⬝ᵥ (A *ᵥ v)).re = 0 := hA.re_dotProduct_mulVec_self v
  have hnorm : star v ⬝ᵥ v = ((∑ i : n, ‖v i‖ ^ 2 : ℝ) : ℂ) := by
    simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul',
      Complex.ofReal_sum, Complex.ofReal_pow]
  have hpos : 0 < ∑ i : n, ‖v i‖ ^ 2 := by
    have hex : ∃ i : n, v i ≠ 0 := by
      by_contra h
      push Not at h
      exact hv (funext h)
    obtain ⟨i₀, hi₀⟩ := hex
    exact Finset.sum_pos' (fun i _ ↦ sq_nonneg ‖v i‖)
      ⟨i₀, Finset.mem_univ i₀, sq_pos_of_pos (norm_pos_iff.2 hi₀)⟩
  rw [hAv, dotProduct_smul, smul_eq_mul, mul_comm, hnorm] at hre
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hre
  exact (mul_eq_zero.1 hre).resolve_left (ne_of_gt hpos)

end SkewHermitian

/-! ### Section 3: Symmetric / Skew-Symmetric Decomposition and Frobenius Orthogonality -/

section SymmetricDecomp

/-- The symmetric part `(2 : R)⁻¹ • (A + Aᵀ)` of a square matrix over a division ring. -/
def symmetricPart {n R : Type*} [DivisionRing R] (A : Matrix n n R) : Matrix n n R :=
  (2 : R)⁻¹ • (A + Aᵀ)

/-- The skew-symmetric part `(2 : R)⁻¹ • (A - Aᵀ)` of a square matrix over a division ring. -/
def skewSymmetricPart {n R : Type*} [DivisionRing R] (A : Matrix n n R) : Matrix n n R :=
  (2 : R)⁻¹ • (A - Aᵀ)

/-- Unfolding of `Matrix.symmetricPart`. -/
theorem symmetricPart_def {n R : Type*} [DivisionRing R] (A : Matrix n n R) :
    A.symmetricPart = (2 : R)⁻¹ • (A + Aᵀ) := by rfl

/-- Unfolding of `Matrix.skewSymmetricPart`. -/
theorem skewSymmetricPart_def {n R : Type*} [DivisionRing R] (A : Matrix n n R) :
    A.skewSymmetricPart = (2 : R)⁻¹ • (A - Aᵀ) := by rfl

@[simp, grind =]
theorem symmetricPart_apply {n R : Type*} [DivisionRing R] (A : Matrix n n R) (i j : n) :
    A.symmetricPart i j = (2 : R)⁻¹ * (A i j + A j i) := by
  simp [symmetricPart_def]

@[simp, grind =]
theorem skewSymmetricPart_apply {n R : Type*} [DivisionRing R] (A : Matrix n n R) (i j : n) :
    A.skewSymmetricPart i j = (2 : R)⁻¹ * (A i j - A j i) := by
  simp [skewSymmetricPart_def]

@[simp]
theorem symmetricPart_zero {n R : Type*} [DivisionRing R] :
    (0 : Matrix n n R).symmetricPart = 0 := by
  simp [symmetricPart_def]

@[simp]
theorem skewSymmetricPart_zero {n R : Type*} [DivisionRing R] :
    (0 : Matrix n n R).skewSymmetricPart = 0 := by
  simp [skewSymmetricPart_def]

theorem symmetricPart_add {n R : Type*} [DivisionRing R] (A B : Matrix n n R) :
    (A + B).symmetricPart = A.symmetricPart + B.symmetricPart := by
  ext i j
  simp only [symmetricPart_apply, Matrix.add_apply]
  rw [← mul_add]
  congr 1
  abel

theorem skewSymmetricPart_add {n R : Type*} [DivisionRing R] (A B : Matrix n n R) :
    (A + B).skewSymmetricPart = A.skewSymmetricPart + B.skewSymmetricPart := by
  ext i j
  simp only [skewSymmetricPart_apply, Matrix.add_apply]
  rw [← mul_add]
  congr 1
  abel

theorem symmetricPart_sub {n R : Type*} [DivisionRing R] (A B : Matrix n n R) :
    (A - B).symmetricPart = A.symmetricPart - B.symmetricPart := by
  ext i j
  simp only [symmetricPart_apply, Matrix.sub_apply]
  rw [← mul_sub]
  congr 1
  abel

theorem skewSymmetricPart_sub {n R : Type*} [DivisionRing R] (A B : Matrix n n R) :
    (A - B).skewSymmetricPart = A.skewSymmetricPart - B.skewSymmetricPart := by
  ext i j
  simp only [skewSymmetricPart_apply, Matrix.sub_apply]
  rw [← mul_sub]
  congr 1
  abel

@[simp]
theorem symmetricPart_neg {n R : Type*} [DivisionRing R] (A : Matrix n n R) :
    (-A).symmetricPart = -A.symmetricPart := by
  ext i j
  simp only [symmetricPart_apply, Matrix.neg_apply]
  rw [← mul_neg, neg_add]

@[simp]
theorem skewSymmetricPart_neg {n R : Type*} [DivisionRing R] (A : Matrix n n R) :
    (-A).skewSymmetricPart = -A.skewSymmetricPart := by
  ext i j
  simp only [skewSymmetricPart_apply, Matrix.neg_apply]
  rw [← mul_neg]
  congr 1
  abel

private lemma inv_two_mul_comm {R : Type*} [DivisionRing R] (c : R) :
    (2 : R)⁻¹ * c = c * (2 : R)⁻¹ := by
  have hcomm : Commute (2 : R) c := by
    rw [Commute, SemiconjBy, two_mul, mul_two]
  exact hcomm.inv_left₀.eq

theorem symmetricPart_smul {n R : Type*} [DivisionRing R] (c : R) (A : Matrix n n R) :
    (c • A).symmetricPart = c • A.symmetricPart := by
  ext i j
  simp only [symmetricPart_apply, Matrix.smul_apply, smul_eq_mul]
  rw [← mul_add, ← mul_assoc, inv_two_mul_comm, mul_assoc]

theorem skewSymmetricPart_smul {n R : Type*} [DivisionRing R] (c : R) (A : Matrix n n R) :
    (c • A).skewSymmetricPart = c • A.skewSymmetricPart := by
  ext i j
  simp only [skewSymmetricPart_apply, Matrix.smul_apply, smul_eq_mul]
  rw [← mul_sub, ← mul_assoc, inv_two_mul_comm, mul_assoc]

@[simp]
theorem symmetricPart_transpose {n R : Type*} [DivisionRing R] (A : Matrix n n R) :
    Aᵀ.symmetricPart = A.symmetricPart := by
  ext i j
  simp only [symmetricPart_apply, transpose_apply, add_comm]

@[simp]
theorem skewSymmetricPart_transpose {n R : Type*} [DivisionRing R] (A : Matrix n n R) :
    Aᵀ.skewSymmetricPart = -A.skewSymmetricPart := by
  ext i j
  simp only [skewSymmetricPart_apply, transpose_apply, Matrix.neg_apply, ← mul_neg, neg_sub]

/-- The symmetric part of any square matrix is symmetric. -/
theorem isSymm_symmetricPart {n R : Type*} [DivisionRing R] (A : Matrix n n R) :
    A.symmetricPart.IsSymm := by
  ext i j
  simp only [transpose_apply, symmetricPart_apply, add_comm]

/-- The skew-symmetric part of any square matrix is skew-symmetric. -/
theorem isSkewSymm_skewSymmetricPart {n R : Type*} [DivisionRing R] (A : Matrix n n R) :
    A.skewSymmetricPart.IsSkewSymm := by
  refine IsSkewSymm.ext fun i j ↦ ?_
  simp only [skewSymmetricPart_apply, ← mul_neg, neg_sub]

/-- Canonical decomposition `A.symmetricPart + A.skewSymmetricPart = A` when `2 ≠ 0`. -/
theorem symmetricPart_add_skewSymmetricPart {n R : Type*} [DivisionRing R]
    (h2 : (2 : R) ≠ 0) (A : Matrix n n R) :
    A.symmetricPart + A.skewSymmetricPart = A := by
  ext i j
  simp only [Matrix.add_apply, symmetricPart_apply, skewSymmetricPart_apply]
  rw [← mul_add, add_add_sub_cancel, ← two_mul, ← mul_assoc, inv_mul_cancel₀ h2, one_mul]

/-- A symmetric matrix equals its symmetric part when `2 ≠ 0`. -/
theorem IsSymm.symmetricPart_eq {n R : Type*} [DivisionRing R] (h2 : (2 : R) ≠ 0)
    {A : Matrix n n R} (hA : A.IsSymm) : A.symmetricPart = A := by
  ext i j
  simp only [symmetricPart_apply, hA.apply j i, ← two_mul, ← mul_assoc,
    inv_mul_cancel₀ h2, one_mul]

/-- The skew-symmetric part of a symmetric matrix is zero. -/
theorem IsSymm.skewSymmetricPart_eq_zero {n R : Type*} [DivisionRing R]
    {A : Matrix n n R} (hA : A.IsSymm) : A.skewSymmetricPart = 0 := by
  ext i j
  simp [skewSymmetricPart_apply, hA.apply j i]

/-- The symmetric part of a skew-symmetric matrix is zero. -/
theorem IsSkewSymm.symmetricPart_eq_zero {n R : Type*} [DivisionRing R]
    {A : Matrix n n R} (hA : A.IsSkewSymm) : A.symmetricPart = 0 := by
  ext i j
  simp [symmetricPart_apply, hA.apply i j]

/-- A skew-symmetric matrix equals its skew-symmetric part when `2 ≠ 0`. -/
theorem IsSkewSymm.skewSymmetricPart_eq {n R : Type*} [DivisionRing R] (h2 : (2 : R) ≠ 0)
    {A : Matrix n n R} (hA : A.IsSkewSymm) : A.skewSymmetricPart = A := by
  ext i j
  simp only [skewSymmetricPart_apply, hA.apply i j, sub_neg_eq_add, ← two_mul, ← mul_assoc,
    inv_mul_cancel₀ h2, one_mul]

/-- Uniqueness of the decomposition of a matrix into a symmetric and a skew-symmetric part. -/
theorem eq_symmetricPart_and_skewSymmetricPart_of_add {n R : Type*} [DivisionRing R]
    (h2 : (2 : R) ≠ 0) {A S K : Matrix n n R} (hadd : A = S + K)
    (hS : S.IsSymm) (hK : K.IsSkewSymm) :
    S = A.symmetricPart ∧ K = A.skewSymmetricPart := by
  rw [hadd, symmetricPart_add, skewSymmetricPart_add, hS.symmetricPart_eq h2,
    hK.symmetricPart_eq_zero, add_zero, hS.skewSymmetricPart_eq_zero,
    hK.skewSymmetricPart_eq h2, zero_add]
  exact ⟨rfl, rfl⟩

/-- The product of a symmetric matrix and a skew-symmetric matrix has zero trace when
multiplication by `2` is regular. -/
theorem IsSymm.trace_mul_eq_zero_of_isSkewSymm {n R : Type*} [Fintype n] [CommRing R]
    (h2 : IsSMulRegular R (2 : R)) {S K : Matrix n n R}
    (hS : S.IsSymm) (hK : K.IsSkewSymm) : (S * K).trace = 0 := by
  have h1 : (S * K).trace = -(S * K).trace := by
    calc (S * K).trace = (S * K)ᵀ.trace := (trace_transpose _).symm
      _ = (Kᵀ * Sᵀ).trace := by rw [transpose_mul]
      _ = ((-K) * S).trace := by rw [hK.transpose_eq, hS.eq]
      _ = -(K * S).trace := by rw [neg_mul, trace_neg]
      _ = -(S * K).trace := by rw [trace_mul_comm]
  apply h2
  change (2 : R) * (S * K).trace = (2 : R) * 0
  rw [mul_zero, two_mul]
  nth_rw 2 [h1]
  exact add_neg_cancel _

/-- Symmetric and skew-symmetric matrices are Frobenius-orthogonal when multiplication by `2` is
regular. -/
theorem IsSymm.trace_transpose_mul_eq_zero_of_isSkewSymm {n R : Type*} [Fintype n] [CommRing R]
    (h2 : IsSMulRegular R (2 : R)) {S K : Matrix n n R}
    (hS : S.IsSymm) (hK : K.IsSkewSymm) : (Sᵀ * K).trace = 0 := by
  rw [hS.eq]
  exact hS.trace_mul_eq_zero_of_isSkewSymm h2 hK

/-- The symmetric and skew-symmetric parts of any square matrix are Frobenius-orthogonal. -/
theorem trace_transpose_mul_symmetricPart_skewSymmetricPart {n R : Type*} [Fintype n] [Field R]
    (h2 : (2 : R) ≠ 0) (A : Matrix n n R) :
    (A.symmetricPartᵀ * A.skewSymmetricPart).trace = 0 :=
  A.isSymm_symmetricPart.trace_transpose_mul_eq_zero_of_isSkewSymm
    (fun _ _ h ↦ mul_left_cancel₀ h2 h) A.isSkewSymm_skewSymmetricPart

/-- Frobenius Pythagorean identity for the symmetric/skew-symmetric decomposition. -/
theorem trace_transpose_mul_self_eq_symmetricPart_add_skewSymmetricPart
    {n R : Type*} [Fintype n] [Field R] (h2 : (2 : R) ≠ 0) (A : Matrix n n R) :
    (Aᵀ * A).trace =
      (A.symmetricPartᵀ * A.symmetricPart).trace +
        (A.skewSymmetricPartᵀ * A.skewSymmetricPart).trace := by
  set S := A.symmetricPart
  set K := A.skewSymmetricPart
  have hA : A = S + K := (symmetricPart_add_skewSymmetricPart h2 A).symm
  have hSK : (Sᵀ * K).trace = 0 := trace_transpose_mul_symmetricPart_skewSymmetricPart h2 A
  have hKS : (Kᵀ * S).trace = 0 := by
    calc (Kᵀ * S).trace = (Kᵀ * S)ᵀ.trace := (trace_transpose _).symm
      _ = (Sᵀ * K).trace := by rw [transpose_mul, transpose_transpose]
      _ = 0 := hSK
  calc (Aᵀ * A).trace = ((S + K)ᵀ * (S + K)).trace := by rw [hA]
    _ = ((Sᵀ + Kᵀ) * (S + K)).trace := by rw [transpose_add]
    _ = (Sᵀ * S + Sᵀ * K + Kᵀ * S + Kᵀ * K).trace := by
      congr 1
      noncomm_ring
    _ = (Sᵀ * S).trace + (Sᵀ * K).trace + (Kᵀ * S).trace + (Kᵀ * K).trace := by
      simp only [trace_add]
    _ = (Sᵀ * S).trace + (Kᵀ * K).trace := by rw [hSK, hKS, add_zero, add_zero]

end SymmetricDecomp

/-! ### Section 4: Bridge to `Matrix.hermitianPart` and `Matrix.skewHermitianPart` -/

section HermitianPartBridge

/-- `I • A.skewHermitianPart` is skew-Hermitian for every complex matrix `A`. -/
theorem isSkewHermitian_I_smul_skewHermitianPart {n : Type*} (A : Matrix n n ℂ) :
    (Complex.I • A.skewHermitianPart).IsSkewHermitian :=
  A.isHermitian_skewHermitianPart.isSkewHermitian_I_smul

/-- Explicit formula `I • A.skewHermitianPart = (1 / 2) • (A - Aᴴ)`. -/
theorem I_smul_skewHermitianPart_eq {n : Type*} (A : Matrix n n ℂ) :
    Complex.I • A.skewHermitianPart = (1 / 2 : ℂ) • (A - Aᴴ) := by
  rw [skewHermitianPart_def, smul_smul]
  congr 1
  rw [mul_div_assoc', mul_neg, Complex.I_mul_I, neg_neg]

/-- The Hermitian part of a complex skew-Hermitian matrix vanishes. -/
theorem IsSkewHermitian.hermitianPart_eq_zero {n : Type*} {A : Matrix n n ℂ}
    (hA : A.IsSkewHermitian) : A.hermitianPart = 0 := by
  rw [hermitianPart_def, hA.conjTranspose_eq, add_neg_cancel, smul_zero]

/-- A complex skew-Hermitian matrix equals `I • A.skewHermitianPart`. -/
theorem IsSkewHermitian.I_smul_skewHermitianPart_eq {n : Type*} {A : Matrix n n ℂ}
    (hA : A.IsSkewHermitian) : Complex.I • A.skewHermitianPart = A := by
  have h := A.eq_hermitianPart_add_I_smul_skewHermitianPart
  rw [hA.hermitianPart_eq_zero, zero_add] at h
  exact h.symm

/-- Uniqueness of the Hermitian / skew-Hermitian Cartesian decomposition `A = H + K`. -/
theorem eq_hermitianPart_and_I_smul_skewHermitianPart_of_add {n : Type*}
    {A H K : Matrix n n ℂ} (hadd : A = H + K) (hH : H.IsHermitian) (hK : K.IsSkewHermitian) :
    H = A.hermitianPart ∧ K = Complex.I • A.skewHermitianPart := by
  rw [hadd, hermitianPart_add, skewHermitianPart_add, hH.hermitianPart_eq,
    hK.hermitianPart_eq_zero, add_zero, hH.skewHermitianPart_eq_zero, zero_add,
    hK.I_smul_skewHermitianPart_eq]
  exact ⟨rfl, rfl⟩

/-- Hermitian and skew-Hermitian matrices over an `RCLike` field are real-Frobenius orthogonal. -/
theorem IsHermitian.re_trace_conjTranspose_mul_eq_zero_of_isSkewHermitian
    {n 𝕜 : Type*} [Fintype n] [RCLike 𝕜] {H K : Matrix n n 𝕜}
    (hH : H.IsHermitian) (hK : K.IsSkewHermitian) :
    RCLike.re (Hᴴ * K).trace = 0 := by
  have hstar : star (Hᴴ * K).trace = -(Hᴴ * K).trace := by
    calc star (Hᴴ * K).trace = (Hᴴ * K)ᴴ.trace := (trace_conjTranspose _).symm
      _ = (Kᴴ * H).trace := by rw [conjTranspose_mul, conjTranspose_conjTranspose]
      _ = ((-K) * H).trace := by rw [hK.conjTranspose_eq]
      _ = -(K * H).trace := by rw [neg_mul, trace_neg]
      _ = -(H * K).trace := by rw [trace_mul_comm]
      _ = -(Hᴴ * K).trace := by rw [hH.eq]
  have hre := congrArg RCLike.re hstar
  simp only [RCLike.star_def, RCLike.conj_re, map_neg] at hre
  linarith

/-- The Hermitian and skew-Hermitian components of a complex matrix are real-Frobenius
orthogonal. -/
theorem re_trace_conjTranspose_mul_hermitianPart_I_smul_skewHermitianPart
    {n : Type*} [Fintype n] (A : Matrix n n ℂ) :
    ((A.hermitianPartᴴ * (Complex.I • A.skewHermitianPart)).trace).re = 0 :=
  A.isHermitian_hermitianPart.re_trace_conjTranspose_mul_eq_zero_of_isSkewHermitian
    A.isSkewHermitian_I_smul_skewHermitianPart

/-- Frobenius Pythagorean identity for the Hermitian/skew-Hermitian decomposition. -/
theorem trace_conjTranspose_mul_self_eq_hermitianPart_add_skewHermitianPart
    {n : Type*} [Fintype n] (A : Matrix n n ℂ) :
    (Aᴴ * A).trace =
      (A.hermitianPartᴴ * A.hermitianPart).trace +
        (A.skewHermitianPartᴴ * A.skewHermitianPart).trace := by
  set H := A.hermitianPart
  set S := A.skewHermitianPart
  have hH : Hᴴ = H := A.isHermitian_hermitianPart.eq
  have hS : Sᴴ = S := A.isHermitian_skewHermitianPart.eq
  have hA : A = H + Complex.I • S := A.eq_hermitianPart_add_I_smul_skewHermitianPart
  have hAH : Aᴴ = H - Complex.I • S := by
    rw [hA, conjTranspose_add, conjTranspose_smul, Complex.star_def, Complex.conj_I,
      neg_smul, hH, hS, sub_eq_add_neg]
  have hprod : Aᴴ * A = H * H + Complex.I • (H * S) - Complex.I • (S * H) + S * S := by
    rw [hAH, hA, sub_mul, mul_add, mul_add, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, Complex.I_mul_I, neg_one_smul, sub_add_eq_sub_sub,
      sub_neg_eq_add]
  rw [hprod, trace_add, trace_sub, trace_add, trace_smul, trace_smul, trace_mul_comm H S,
    add_sub_cancel_right, hH, hS]

/-- The Hermitian part of a real matrix embedded in `ℂ` is the embedded symmetric part. -/
theorem hermitianPart_map_ofReal {n : Type*} (A : Matrix n n ℝ) :
    (A.map Complex.ofReal).hermitianPart = A.symmetricPart.map Complex.ofReal := by
  ext i j
  simp [hermitianPart_apply, symmetricPart_apply]

/-- The skew-Hermitian component of a real matrix embedded in `ℂ` is the embedded skew-symmetric
part. -/
theorem I_smul_skewHermitianPart_map_ofReal {n : Type*} (A : Matrix n n ℝ) :
    Complex.I • (A.map Complex.ofReal).skewHermitianPart =
      A.skewSymmetricPart.map Complex.ofReal := by
  rw [I_smul_skewHermitianPart_eq]
  ext i j
  simp [skewSymmetricPart_apply]

end HermitianPartBridge

/-! ### Section 5: Complex Unitary Cayley Transform for Skew-Hermitian Matrices -/

section UnitaryCayley

/-- The real Cayley formula `realCayley A = (1 - A) * (1 + A)⁻¹` over `ℂ` agrees with
`cayley (I • A)`. -/
theorem realCayley_eq_cayley_I_smul {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) : realCayley A = cayley (Complex.I • A) := by
  rw [realCayley_def, cayley_def, smul_smul, Complex.I_mul_I, neg_one_smul, sub_eq_add_neg,
    sub_neg_eq_add]

/-- For a complex skew-Hermitian matrix `A`, `1 + A` has unit determinant. -/
theorem IsSkewHermitian.isUnit_det_one_add {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsSkewHermitian) : IsUnit (1 + A).det := by
  have h := hA.isHermitian_I_smul.isUnit_det_one_sub_I_smul
  rwa [smul_smul, Complex.I_mul_I, neg_one_smul, sub_neg_eq_add] at h

/-- For a complex skew-Hermitian matrix `A`, `1 - A` has unit determinant. -/
theorem IsSkewHermitian.isUnit_det_one_sub {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsSkewHermitian) : IsUnit (1 - A).det := by
  rw [sub_eq_add_neg]
  exact hA.neg.isUnit_det_one_add

/-- Right multiplication identity `realCayley A * (1 + A) = 1 - A` for skew-Hermitian `A`. -/
theorem IsSkewHermitian.realCayley_mul_one_add {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsSkewHermitian) :
    realCayley A * (1 + A) = 1 - A := by
  rw [realCayley_def, Matrix.mul_assoc, nonsing_inv_mul _ hA.isUnit_det_one_add, Matrix.mul_one]

/-- Left multiplication identity `(1 + A) * realCayley A = 1 - A` for skew-Hermitian `A`. -/
theorem IsSkewHermitian.one_add_mul_realCayley {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsSkewHermitian) :
    (1 + A) * realCayley A = 1 - A := by
  rw [realCayley_eq_inv_mul hA.isUnit_det_one_add, ← Matrix.mul_assoc,
    mul_nonsing_inv _ hA.isUnit_det_one_add, Matrix.one_mul]

/-- The Cayley transform of a complex skew-Hermitian matrix lies in the unitary group. -/
theorem IsSkewHermitian.realCayley_mem_unitaryGroup {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsSkewHermitian) :
    realCayley A ∈ unitaryGroup n ℂ := by
  rw [realCayley_eq_cayley_I_smul]
  exact hA.isHermitian_I_smul.cayley_mem_unitaryGroup

private lemma isUnit_det_one_add_realCayley_of_isUnit_complex {n : Type*} [Fintype n]
    [DecidableEq n] {M : Matrix n n ℂ} (hM1 : IsUnit (1 + M).det) :
    IsUnit (1 + realCayley M).det := by
  have hmul : (1 + realCayley M) * (1 + M) = (2 : ℂ) • (1 : Matrix n n ℂ) := by
    have hM : realCayley M * (1 + M) = 1 - M := by
      rw [realCayley_def, Matrix.mul_assoc, nonsing_inv_mul _ hM1, Matrix.mul_one]
    rw [add_mul, Matrix.one_mul, hM, add_add_sub_cancel]
    ext r c
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hdet : (1 + realCayley M).det * (1 + M).det = ((2 : ℂ) • (1 : Matrix n n ℂ)).det := by
    rw [← det_mul, hmul]
  have h2det : IsUnit ((2 : ℂ) • (1 : Matrix n n ℂ)).det := by
    rw [det_smul, det_one, mul_one]
    exact Ne.isUnit (pow_ne_zero _ two_ne_zero)
  rw [← hdet] at h2det
  exact isUnit_of_mul_isUnit_left h2det

private lemma realCayley_realCayley_of_isUnit_complex {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℂ} (hM1 : IsUnit (1 + M).det) :
    realCayley (realCayley M) = M := by
  have hM : realCayley M * (1 + M) = 1 - M := by
    rw [realCayley_def, Matrix.mul_assoc, nonsing_inv_mul _ hM1, Matrix.mul_one]
  have h1 : (1 + realCayley M) * (1 + M) = (2 : ℂ) • (1 : Matrix n n ℂ) := by
    rw [add_mul, Matrix.one_mul, hM, add_add_sub_cancel]
    ext r c
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have h2 : (1 - realCayley M) * (1 + M) = (2 : ℂ) • M := by
    rw [sub_mul, Matrix.one_mul, hM, add_sub_sub_cancel]
    ext r c
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have h3 : (1 - realCayley M) * (1 + M) = (M * (1 + realCayley M)) * (1 + M) := by
    rw [h2, Matrix.mul_assoc, h1, mul_smul_comm, Matrix.mul_one]
  have h4 : 1 - realCayley M = M * (1 + realCayley M) := by
    have hcancel := congrArg (· * (1 + M)⁻¹) h3
    rwa [mul_nonsing_inv_cancel_right (1 + M) (1 - realCayley M) hM1,
      mul_nonsing_inv_cancel_right (1 + M) (M * (1 + realCayley M)) hM1] at hcancel
  rw [realCayley_def, h4,
    mul_nonsing_inv_cancel_right (1 + realCayley M) M
      (isUnit_det_one_add_realCayley_of_isUnit_complex hM1)]

/-- For a complex skew-Hermitian matrix `A`, `1 + realCayley A` has unit determinant. -/
theorem IsSkewHermitian.isUnit_det_one_add_realCayley {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsSkewHermitian) :
    IsUnit (1 + realCayley A).det :=
  isUnit_det_one_add_realCayley_of_isUnit_complex hA.isUnit_det_one_add

/-- The Cayley transform is an involution on complex skew-Hermitian matrices. -/
theorem IsSkewHermitian.realCayley_realCayley {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsSkewHermitian) :
    realCayley (realCayley A) = A :=
  realCayley_realCayley_of_isUnit_complex hA.isUnit_det_one_add

/-- Converse unitary Cayley transform: if `U ∈ unitaryGroup n ℂ` satisfies `IsUnit (1 + U).det`,
then `realCayley U` is skew-Hermitian and `realCayley (realCayley U) = U`. -/
theorem isSkewHermitian_realCayley_of_mem_unitaryGroup {n : Type*} [Fintype n] [DecidableEq n]
    {U : Matrix n n ℂ} (hU : U ∈ unitaryGroup n ℂ) (hU1 : IsUnit (1 + U).det) :
    (realCayley U).IsSkewHermitian ∧ realCayley (realCayley U) = U := by
  have hUH : Uᴴ * U = 1 := by
    simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff'.1 hU
  have h1UH : IsUnit (1 + Uᴴ).det := by
    have hconj : (1 + U)ᴴ = 1 + Uᴴ := by rw [conjTranspose_add, conjTranspose_one]
    rw [← hconj, det_conjTranspose]
    exact hU1.map (starRingEnd ℂ)
  have hcross1 : (1 + Uᴴ) * (1 - U) = Uᴴ - U := by
    calc (1 + Uᴴ) * (1 - U) = 1 - U + Uᴴ - Uᴴ * U := by noncomm_ring
      _ = 1 - U + Uᴴ - 1 := by rw [hUH]
      _ = Uᴴ - U := by abel
  have hcross2 : (1 - Uᴴ) * (1 + U) = U - Uᴴ := by
    calc (1 - Uᴴ) * (1 + U) = 1 + U - Uᴴ - Uᴴ * U := by noncomm_ring
      _ = 1 + U - Uᴴ - 1 := by rw [hUH]
      _ = U - Uᴴ := by abel
  have hskew : (realCayley U).IsSkewHermitian := by
    rw [isSkewHermitian_def, realCayley_def, conjTranspose_mul, conjTranspose_nonsing_inv,
      conjTranspose_add, conjTranspose_sub, conjTranspose_one]
    have hLHS : (1 + Uᴴ) * ((1 + Uᴴ)⁻¹ * (1 - Uᴴ)) * (1 + U) = U - Uᴴ := by
      rw [← Matrix.mul_assoc (1 + Uᴴ), mul_nonsing_inv _ h1UH, Matrix.one_mul, hcross2]
    have hRHS : (1 + Uᴴ) * (-((1 - U) * (1 + U)⁻¹)) * (1 + U) = U - Uᴴ := by
      rw [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc (1 + Uᴴ),
        nonsing_inv_mul_cancel_right (1 + U) (1 - U) hU1, hcross1, neg_sub]
    have heq : (1 + Uᴴ) * ((1 + Uᴴ)⁻¹ * (1 - Uᴴ)) * (1 + U) =
        (1 + Uᴴ) * (-((1 - U) * (1 + U)⁻¹)) * (1 + U) :=
      hLHS.trans hRHS.symm
    have hcancelL := congrArg ((1 + Uᴴ)⁻¹ * ·) heq
    rw [← Matrix.mul_assoc (1 + Uᴴ)⁻¹, nonsing_inv_mul_cancel_left (1 + Uᴴ) _ h1UH,
      ← Matrix.mul_assoc (1 + Uᴴ)⁻¹, nonsing_inv_mul_cancel_left (1 + Uᴴ) _ h1UH] at hcancelL
    have hcancelR := congrArg (· * (1 + U)⁻¹) hcancelL
    rwa [mul_nonsing_inv_cancel_right (1 + U) _ hU1,
      mul_nonsing_inv_cancel_right (1 + U) _ hU1] at hcancelR
  exact ⟨hskew, realCayley_realCayley_of_isUnit_complex hU1⟩

end UnitaryCayley

/-! ### Section 6: Non-degenerate Witnesses -/

section Witnesses

/-- Non-degenerate `2 × 2` real skew-symmetric witness `J = [[0, -1], [1, 0]]`, verifying
`J ^ 2 = -1`, `realCayley J ∈ orthogonalGroup (Fin 2) ℝ`, and `(realCayley J).det = 1`. -/
theorem exists_fin_two_isSkewSymm_realCayley_witness :
    let J : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then -1 else if i = 1 ∧ j = 0 then 1 else 0
    J.IsSkewSymm ∧ J ^ 2 = -1 ∧
      realCayley J ∈ orthogonalGroup (Fin 2) ℝ ∧ (realCayley J).det = 1 := by
  intro J
  have hJ : J.IsSkewSymm := by
    refine IsSkewSymm.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;> simp [J]
  have hsq : J ^ 2 = -1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [J, sq, Matrix.mul_apply]
  exact ⟨hJ, hsq, hJ.realCayley_mem_orthogonalGroup, hJ.det_realCayley_eq_one⟩

/-- Non-degenerate `3 × 3` real nonzero skew-symmetric witness with determinant `0`. -/
theorem exists_fin_three_nonzero_isSkewSymm_det_zero :
    let K : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0
    K ≠ 0 ∧ K.IsSkewSymm ∧ K.det = 0 := by
  intro K
  have hne : K ≠ 0 := by
    intro h0
    have h01 := congrFun (congrFun h0 0) 1
    simp [K] at h01
  have hK : K.IsSkewSymm := by
    refine IsSkewSymm.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;> simp [K]
  have hdet : K.det = 0 := hK.det_eq_zero_of_odd_charZero ⟨1, by decide⟩
  exact ⟨hne, hK, hdet⟩

/-- Non-degenerate `2 × 2` complex skew-Hermitian witness with nonzero imaginary diagonal entry
`I`, verifying unitarity and involutivity of its Cayley transform. -/
theorem exists_fin_two_isSkewHermitian_realCayley_witness :
    let A : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of fun i j ↦
        if i = 0 ∧ j = 0 then Complex.I
        else if i = 0 ∧ j = 1 then 1
        else if i = 1 ∧ j = 0 then -1
        else 0
    A 0 0 = Complex.I ∧ A.IsSkewHermitian ∧
      realCayley A ∈ unitaryGroup (Fin 2) ℂ ∧ realCayley (realCayley A) = A := by
  intro A
  have hdiag : A 0 0 = Complex.I := by simp [A]
  have hA : A.IsSkewHermitian := by
    refine IsSkewHermitian.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;> simp [A]
  exact ⟨hdiag, hA, hA.realCayley_mem_unitaryGroup, hA.realCayley_realCayley⟩

end Witnesses

end Matrix
