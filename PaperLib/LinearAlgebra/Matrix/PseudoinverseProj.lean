module

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import Mathlib.MeasureTheory.Function.Holder
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Orthogonal Projectors Associated with the Moore–Penrose Pseudoinverse

This module develops the algebraic, rank-theoretic, trace, and expectation theory of the two
orthogonal projectors induced by the Moore–Penrose pseudoinverse `A.pinv` of a rectangular matrix
`A : Matrix m n R` over a star-ordered field `R`:

1. **Right and left pseudoinverse projectors** (`Matrix.pinvProjRight`, `Matrix.pinvProjLeft`):
   `A.pinvProjRight = A.pinv * A : Matrix n n R` (the orthogonal projector onto `range Aᴴ`) and
   `A.pinvProjLeft = A * A.pinv : Matrix m m R` (the orthogonal projector onto `range A`), with
   zero/identity evaluations, idempotence, Hermitian/symmetric structure, conjugate-transpose and
   transpose duality, absorption identities, and exact range and kernel equalities.
2. **Full-rank identity collapse**:
   injectivity of `A.mulVec` or full column rank `A.rank = Fintype.card n` collapses
   `A.pinvProjRight = 1` (and cancels `A.pinv * A` on both sides), while injectivity of `A.vecMul`
   or full row rank `A.rank = Fintype.card m` collapses `A.pinvProjLeft = 1` (and cancels
   `A * A.pinv` on both sides).
3. **Real Euclidean projection inner-product and trace-rank identities**:
   Pythagorean/self-adjoint inner-product identity
   `v ⬝ᵥ (A.pinvProjRight *ᵥ v) = (A.pinvProjRight *ᵥ v) ⬝ᵥ (A.pinvProjRight *ᵥ v)`,
   Frobenius trace identity
   `(F * A.pinvProjRight * Fᵀ).trace = ((F * A.pinvProjRight) * (F * A.pinvProjRight)ᵀ).trace`,
   and the unconditional trace-rank identities `A.pinvProjRight.trace = (A.rank : R)` and
   `A.pinvProjLeft.trace = (A.rank : R)` proved via full-rank factorization
   (`TauCeti.LinearAlgebra.Matrix.Rank`).
4. **Expected Frobenius trace under zero-mean uncorrelated unit-variance random matrices**:
   for an `L²(P)` random matrix `F : Ω → Matrix p n ℝ` on a probability space `(Ω, P)` with
   zero-mean, row-wise uncorrelated, unit-variance entries,
   `∫ ω, (F ω * A.pinvProjRight * (F ω)ᵀ).trace ∂P = (Fintype.card p : ℝ) * A.pinvProjRight.trace`
   and `= (Fintype.card p : ℝ) * (A.rank : ℝ)`.
5. **Non-vacuity and rank-deficient sharpness witnesses**:
   concrete `Fin 2 × Fin 3` full-row-rank and rank-deficient witnesses, `Fin 1 × Fin 2`
   witnesses, and a concrete finite probability-space witness for the expected trace theorem.

## Main declarations

* `Matrix.pinvProjRight`, `Matrix.pinvProjLeft`, `Matrix.pinvProjRight_def`,
  `Matrix.pinvProjLeft_def`, `Matrix.pinvProjRight_zero`, `Matrix.pinvProjLeft_zero`,
  `Matrix.pinvProjRight_one`, `Matrix.pinvProjLeft_one`.
* `Matrix.pinvProjRight_mul_self`, `Matrix.pinvProjLeft_mul_self`,
  `Matrix.isIdempotentElem_pinvProjRight`, `Matrix.isIdempotentElem_pinvProjLeft`,
  `Matrix.isHermitian_pinvProjRight`, `Matrix.isSymm_pinvProjRight`,
  `Matrix.isHermitian_pinvProjLeft`, `Matrix.isSymm_pinvProjLeft`,
  `Matrix.pinvProjRight_conjTranspose`, `Matrix.pinvProjLeft_conjTranspose`,
  `Matrix.pinvProjRight_transpose`, `Matrix.pinvProjLeft_transpose`,
  `Matrix.range_mulVecLin_pinvProjRight`, `Matrix.range_mulVecLin_pinvProjLeft`,
  `Matrix.ker_mulVecLin_pinvProjRight`, `Matrix.ker_mulVecLin_pinvProjLeft`.
* `Matrix.pinvProjRight_eq_one_of_mulVec_injective`,
  `Matrix.pinvProjRight_eq_one_of_rank_eq_card`, `Matrix.mul_pinv_mul_eq_of_rank_eq_card`,
  `Matrix.pinv_mul_mul_eq_of_rank_eq_card`,
  `Matrix.pinvProjLeft_eq_one_of_vecMul_injective`,
  `Matrix.pinvProjLeft_eq_one_of_rank_eq_card`, `Matrix.self_mul_pinv_mul_eq_of_rank_eq_card`,
  `Matrix.mul_self_mul_pinv_eq_of_rank_eq_card`.
* `Matrix.dotProduct_pinvProjRight_mulVec_eq_self`,
  `Matrix.dotProduct_pinvProjLeft_mulVec_eq_self`,
  `Matrix.trace_mul_pinvProjRight_mul_transpose_eq`,
  `Matrix.trace_pinvProjRight_of_rank_eq_card`,
  `Matrix.trace_pinvProjRight`, `Matrix.trace_pinvProjLeft`.
* `Matrix.integral_trace_mul_pinvProjRight_mul_transpose`,
  `Matrix.integral_trace_mul_pinvProjRight_mul_transpose_eq_card_mul_rank`,
  `Matrix.integral_trace_mul_pinvProjRight_mul_transpose_of_cov`.
* `Matrix.pinvProj_fin_two_three_witness`,
  `Matrix.pinvProj_fin_two_three_rank_deficient_witness`,
  `Matrix.pinvProj_fin_one_two_witness`, `Matrix.pinvProj_fin_one_two_zero_witness`,
  `Matrix.hadamardSixCols`, `Matrix.integral_trace_mul_pinvProjRight_mul_transpose_witness`.

## References

* Sugandha Sharma, Sarthak Chandra, Ila R. Fiete, *Content Addressable Memory Without
  Catastrophic Forgetting by Heteroassociation with a Fixed Scaffold*, arXiv:2202.00159 (2022)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory

namespace Matrix

/-! ### 1. Definitions and basic algebraic API -/

section BasicProjectors

variable {R m n : Type*} [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R]
  [Fintype m] [Fintype n]

/-- The right Moore–Penrose projector `A.pinv * A : Matrix n n R`, projecting orthogonally onto
`LinearMap.range Aᴴ.mulVecLin`. -/
noncomputable def pinvProjRight (A : Matrix m n R) : Matrix n n R :=
  A.pinv * A

/-- The left Moore–Penrose projector `A * A.pinv : Matrix m m R`, projecting orthogonally onto
`LinearMap.range A.mulVecLin`. -/
noncomputable def pinvProjLeft (A : Matrix m n R) : Matrix m m R :=
  A * A.pinv

/-- Definitional equation `A.pinvProjRight = A.pinv * A`. -/
theorem pinvProjRight_def (A : Matrix m n R) : A.pinvProjRight = A.pinv * A := rfl

/-- Definitional equation `A.pinvProjLeft = A * A.pinv`. -/
theorem pinvProjLeft_def (A : Matrix m n R) : A.pinvProjLeft = A * A.pinv := rfl

/-- The right Moore–Penrose projector of the zero matrix is `0`. -/
@[simp, grind =]
theorem pinvProjRight_zero : (0 : Matrix m n R).pinvProjRight = 0 := by
  rw [pinvProjRight_def, Matrix.mul_zero]

/-- The left Moore–Penrose projector of the zero matrix is `0`. -/
@[simp, grind =]
theorem pinvProjLeft_zero : (0 : Matrix m n R).pinvProjLeft = 0 := by
  rw [pinvProjLeft_def, Matrix.zero_mul]

/-- The right Moore–Penrose projector of the identity matrix is `1`. -/
@[simp, grind =]
theorem pinvProjRight_one [DecidableEq n] : (1 : Matrix n n R).pinvProjRight = 1 := by
  rw [pinvProjRight_def, pinv_one, Matrix.one_mul]

/-- The left Moore–Penrose projector of the identity matrix is `1`. -/
@[simp, grind =]
theorem pinvProjLeft_one [DecidableEq n] : (1 : Matrix n n R).pinvProjLeft = 1 := by
  rw [pinvProjLeft_def, pinv_one, Matrix.one_mul]

/-- Idempotence of the right Moore–Penrose projector:
`A.pinvProjRight * A.pinvProjRight = A.pinvProjRight`. -/
@[simp, grind =]
theorem pinvProjRight_mul_self (A : Matrix m n R) :
    A.pinvProjRight * A.pinvProjRight = A.pinvProjRight := by
  rw [pinvProjRight_def, ← Matrix.mul_assoc, pinv_mul_self_mul_pinv]

/-- Idempotence of the left Moore–Penrose projector:
`A.pinvProjLeft * A.pinvProjLeft = A.pinvProjLeft`. -/
@[simp, grind =]
theorem pinvProjLeft_mul_self (A : Matrix m n R) :
    A.pinvProjLeft * A.pinvProjLeft = A.pinvProjLeft := by
  rw [pinvProjLeft_def, ← Matrix.mul_assoc, mul_pinv_mul_self]

/-- `A.pinvProjRight` is an idempotent matrix element. -/
theorem isIdempotentElem_pinvProjRight (A : Matrix m n R) :
    IsIdempotentElem A.pinvProjRight :=
  pinvProjRight_mul_self A

/-- `A.pinvProjLeft` is an idempotent matrix element. -/
theorem isIdempotentElem_pinvProjLeft (A : Matrix m n R) :
    IsIdempotentElem A.pinvProjLeft :=
  pinvProjLeft_mul_self A

/-- `A.pinvProjRight` is Hermitian. -/
@[simp]
theorem isHermitian_pinvProjRight (A : Matrix m n R) : A.pinvProjRight.IsHermitian :=
  isHermitian_pinv_mul A

/-- `A.pinvProjLeft` is Hermitian. -/
@[simp]
theorem isHermitian_pinvProjLeft (A : Matrix m n R) : A.pinvProjLeft.IsHermitian :=
  isHermitian_mul_pinv A

/-- Over a trivial-star star-ordered field, `A.pinvProjRight` is symmetric. -/
@[simp]
theorem isSymm_pinvProjRight [TrivialStar R] (A : Matrix m n R) : A.pinvProjRight.IsSymm :=
  (isHermitian_pinvProjRight A).isSymm

/-- Over a trivial-star star-ordered field, `A.pinvProjLeft` is symmetric. -/
@[simp]
theorem isSymm_pinvProjLeft [TrivialStar R] (A : Matrix m n R) : A.pinvProjLeft.IsSymm :=
  (isHermitian_pinvProjLeft A).isSymm

/-- Conjugate-transpose duality: `Aᴴ.pinvProjRight = A.pinvProjLeft`. -/
@[simp, grind =]
theorem pinvProjRight_conjTranspose (A : Matrix m n R) :
    Aᴴ.pinvProjRight = A.pinvProjLeft := by
  rw [pinvProjRight_def, pinv_conjTranspose, ← conjTranspose_mul,
    (isHermitian_mul_pinv A).eq, pinvProjLeft_def]

/-- Conjugate-transpose duality: `Aᴴ.pinvProjLeft = A.pinvProjRight`. -/
@[simp, grind =]
theorem pinvProjLeft_conjTranspose (A : Matrix m n R) :
    Aᴴ.pinvProjLeft = A.pinvProjRight := by
  simpa only [conjTranspose_conjTranspose] using (pinvProjRight_conjTranspose Aᴴ).symm

/-- Over a trivial-star star-ordered field, transpose duality gives
`Aᵀ.pinvProjRight = A.pinvProjLeft`. -/
@[simp, grind =]
theorem pinvProjRight_transpose [TrivialStar R] (A : Matrix m n R) :
    Aᵀ.pinvProjRight = A.pinvProjLeft := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using pinvProjRight_conjTranspose A

/-- Over a trivial-star star-ordered field, transpose duality gives
`Aᵀ.pinvProjLeft = A.pinvProjRight`. -/
@[simp, grind =]
theorem pinvProjLeft_transpose [TrivialStar R] (A : Matrix m n R) :
    Aᵀ.pinvProjLeft = A.pinvProjRight := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using pinvProjLeft_conjTranspose A

/-- Conjugate transpose of `A.pinvProjRight`. -/
@[simp, grind =]
theorem conjTranspose_pinvProjRight (A : Matrix m n R) :
    A.pinvProjRightᴴ = A.pinvProjRight :=
  (isHermitian_pinvProjRight A).eq

/-- Conjugate transpose of `A.pinvProjLeft`. -/
@[simp, grind =]
theorem conjTranspose_pinvProjLeft (A : Matrix m n R) :
    A.pinvProjLeftᴴ = A.pinvProjLeft :=
  (isHermitian_pinvProjLeft A).eq

/-- Over a trivial-star star-ordered field, transpose of `A.pinvProjRight`. -/
@[simp, grind =]
theorem transpose_pinvProjRight [TrivialStar R] (A : Matrix m n R) :
    A.pinvProjRightᵀ = A.pinvProjRight :=
  (isSymm_pinvProjRight A).eq

/-- Over a trivial-star star-ordered field, transpose of `A.pinvProjLeft`. -/
@[simp, grind =]
theorem transpose_pinvProjLeft [TrivialStar R] (A : Matrix m n R) :
    A.pinvProjLeftᵀ = A.pinvProjLeft :=
  (isSymm_pinvProjLeft A).eq

/-- Right-multiplication absorption: `A * A.pinvProjRight = A`. -/
@[simp, grind =]
theorem mul_pinvProjRight (A : Matrix m n R) : A * A.pinvProjRight = A := by
  rw [pinvProjRight_def, ← Matrix.mul_assoc, mul_pinv_mul_self]

/-- Left-multiplication absorption: `A.pinvProjLeft * A = A`. -/
@[simp, grind =]
theorem pinvProjLeft_mul (A : Matrix m n R) : A.pinvProjLeft * A = A := by
  rw [pinvProjLeft_def, mul_pinv_mul_self]

/-- Pseudoinverse absorption on the left: `A.pinvProjRight * A.pinv = A.pinv`. -/
@[simp, grind =]
theorem pinvProjRight_mul_pinv (A : Matrix m n R) : A.pinvProjRight * A.pinv = A.pinv := by
  rw [pinvProjRight_def, pinv_mul_self_mul_pinv]

/-- Pseudoinverse absorption on the right: `A.pinv * A.pinvProjLeft = A.pinv`. -/
@[simp, grind =]
theorem pinv_mul_pinvProjLeft (A : Matrix m n R) : A.pinv * A.pinvProjLeft = A.pinv := by
  rw [pinvProjLeft_def, ← Matrix.mul_assoc, pinv_mul_self_mul_pinv]

/-- Conjugate-transpose absorption: `A.pinvProjRight * Aᴴ = Aᴴ`. -/
@[simp, grind =]
theorem pinvProjRight_mul_conjTranspose (A : Matrix m n R) : A.pinvProjRight * Aᴴ = Aᴴ := by
  simpa only [pinvProjLeft_conjTranspose] using pinvProjLeft_mul Aᴴ

/-- Conjugate-transpose absorption on the left: `Aᴴ * A.pinvProjLeft = Aᴴ`. -/
@[simp, grind =]
theorem conjTranspose_mul_pinvProjLeft (A : Matrix m n R) : Aᴴ * A.pinvProjLeft = Aᴴ := by
  simpa only [pinvProjRight_conjTranspose] using mul_pinvProjRight Aᴴ

/-- Right projector of the pseudoinverse: `A.pinv.pinvProjRight = A.pinvProjLeft`. -/
@[simp, grind =]
theorem pinvProjRight_pinv (A : Matrix m n R) : A.pinv.pinvProjRight = A.pinvProjLeft := by
  rw [pinvProjRight_def, pinv_pinv, pinvProjLeft_def]

/-- Left projector of the pseudoinverse: `A.pinv.pinvProjLeft = A.pinvProjRight`. -/
@[simp, grind =]
theorem pinvProjLeft_pinv (A : Matrix m n R) : A.pinv.pinvProjLeft = A.pinvProjRight := by
  rw [pinvProjLeft_def, pinv_pinv, pinvProjRight_def]

/-- Rank of `A.pinvProjRight` equals `A.rank`. -/
@[simp, grind =]
theorem rank_pinvProjRight (A : Matrix m n R) : A.pinvProjRight.rank = A.rank :=
  (isReflexiveInverse_pinv A).isInnerInverse.rank_mul_right

/-- Rank of `A.pinvProjLeft` equals `A.rank`. -/
@[simp, grind =]
theorem rank_pinvProjLeft (A : Matrix m n R) : A.pinvProjLeft.rank = A.rank :=
  (isReflexiveInverse_pinv A).isInnerInverse.rank_mul_left

/-- The column space of `A.pinvProjRight` equals `LinearMap.range Aᴴ.mulVecLin`. -/
theorem range_mulVecLin_pinvProjRight (A : Matrix m n R) :
    LinearMap.range A.pinvProjRight.mulVecLin = LinearMap.range Aᴴ.mulVecLin := by
  refine le_antisymm ?_ ?_
  · have hEq : A.pinvProjRight = Aᴴ * A.pinvᴴ := by
      rw [← conjTranspose_pinvProjRight, pinvProjRight_def, conjTranspose_mul]
    rw [hEq, mulVecLin_mul]
    exact LinearMap.range_comp_le_range _ _
  · rintro _ ⟨y, rfl⟩
    refine ⟨Aᴴ *ᵥ y, ?_⟩
    rw [mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, pinvProjRight_mul_conjTranspose]

/-- The column space of `A.pinvProjLeft` equals `LinearMap.range A.mulVecLin`. -/
theorem range_mulVecLin_pinvProjLeft (A : Matrix m n R) :
    LinearMap.range A.pinvProjLeft.mulVecLin = LinearMap.range A.mulVecLin := by
  refine le_antisymm ?_ ?_
  · rw [pinvProjLeft_def, mulVecLin_mul]
    exact LinearMap.range_comp_le_range _ _
  · rintro _ ⟨y, rfl⟩
    refine ⟨A *ᵥ y, ?_⟩
    rw [mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, pinvProjLeft_mul]

/-- The kernel of `A.pinvProjRight` equals `LinearMap.ker A.mulVecLin`. -/
theorem ker_mulVecLin_pinvProjRight (A : Matrix m n R) :
    LinearMap.ker A.pinvProjRight.mulVecLin = LinearMap.ker A.mulVecLin := by
  ext x
  simp only [LinearMap.mem_ker, mulVecLin_apply]
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · rw [← mul_pinvProjRight A, ← mulVec_mulVec, hx, mulVec_zero]
  · rw [pinvProjRight_def, ← mulVec_mulVec, hx, mulVec_zero]

/-- The kernel of `A.pinvProjLeft` equals `LinearMap.ker Aᴴ.mulVecLin`. -/
theorem ker_mulVecLin_pinvProjLeft (A : Matrix m n R) :
    LinearMap.ker A.pinvProjLeft.mulVecLin = LinearMap.ker Aᴴ.mulVecLin := by
  simpa only [pinvProjRight_conjTranspose] using ker_mulVecLin_pinvProjRight Aᴴ

end BasicProjectors

/-! ### 2. Full-rank identity collapse -/

section FullRankCollapse

variable {R m n : Type*} [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R]
  [Fintype m] [Fintype n]

/-- If `A.mulVec` is injective, then `A.pinvProjRight = 1`. -/
theorem pinvProjRight_eq_one_of_mulVec_injective [DecidableEq n] {A : Matrix m n R}
    (hA : Function.Injective A.mulVec) :
    A.pinvProjRight = 1 := by
  ext i j
  have hcol : A.pinvProjRight *ᵥ Pi.single j (1 : R) = (1 : Matrix n n R) *ᵥ Pi.single j 1 := by
    apply hA
    rw [mulVec_mulVec, mulVec_mulVec, mul_pinvProjRight, Matrix.mul_one]
  simpa only [mulVec_single, MulOpposite.op_one, one_smul, col_apply] using congrFun hcol i

/-- If `A` has full column rank `A.rank = Fintype.card n`, then `A.pinvProjRight = 1`. -/
theorem pinvProjRight_eq_one_of_rank_eq_card [DecidableEq n] {A : Matrix m n R}
    (hA : A.rank = Fintype.card n) :
    A.pinvProjRight = 1 :=
  pinvProjRight_eq_one_of_mulVec_injective ((rank_eq_card_iff_mulVec_injective A).mp hA)

/-- Right cancellation by `A.pinv * A` under full column rank `A.rank = Fintype.card n`:
`B * A.pinv * A = B`. -/
theorem mul_pinv_mul_eq_of_rank_eq_card {p : Type*}
    {A : Matrix m n R} (hA : A.rank = Fintype.card n) (B : Matrix p n R) :
    B * A.pinv * A = B := by
  classical
  rw [Matrix.mul_assoc, ← pinvProjRight_def, pinvProjRight_eq_one_of_rank_eq_card hA,
    Matrix.mul_one]

/-- Left cancellation by `A.pinv * A` under full column rank `A.rank = Fintype.card n`:
`A.pinv * A * B = B`. -/
theorem pinv_mul_mul_eq_of_rank_eq_card {p : Type*}
    {A : Matrix m n R} (hA : A.rank = Fintype.card n) (B : Matrix n p R) :
    A.pinv * A * B = B := by
  classical
  rw [← pinvProjRight_def, pinvProjRight_eq_one_of_rank_eq_card hA, Matrix.one_mul]

/-- Right multiplication absorption by `A.pinvProjRight` under full column rank. -/
theorem mul_pinvProjRight_eq_of_rank_eq_card {p : Type*}
    {A : Matrix m n R} (hA : A.rank = Fintype.card n) (B : Matrix p n R) :
    B * A.pinvProjRight = B := by
  rw [pinvProjRight_def, ← Matrix.mul_assoc, mul_pinv_mul_eq_of_rank_eq_card hA]

/-- Left multiplication absorption by `A.pinvProjRight` under full column rank. -/
theorem pinvProjRight_mul_eq_of_rank_eq_card {p : Type*}
    {A : Matrix m n R} (hA : A.rank = Fintype.card n) (B : Matrix n p R) :
    A.pinvProjRight * B = B := by
  rw [pinvProjRight_def, pinv_mul_mul_eq_of_rank_eq_card hA]

/-- If `A.vecMul` is injective, then `A.pinvProjLeft = 1`. -/
theorem pinvProjLeft_eq_one_of_vecMul_injective [DecidableEq m] {A : Matrix m n R}
    (hA : Function.Injective A.vecMul) :
    A.pinvProjLeft = 1 := by
  ext i j
  have hrow :
      Pi.single i (1 : R) ᵥ* A.pinvProjLeft = Pi.single i (1 : R) ᵥ* (1 : Matrix m m R) := by
    apply hA
    dsimp only
    rw [vecMul_vecMul, vecMul_vecMul, pinvProjLeft_mul, Matrix.one_mul]
  simpa only [single_vecMul, one_smul, row_apply] using congrFun hrow j

/-- If `A` has full row rank `A.rank = Fintype.card m`, then `A.pinvProjLeft = 1`. -/
theorem pinvProjLeft_eq_one_of_rank_eq_card [DecidableEq m] {A : Matrix m n R}
    (hA : A.rank = Fintype.card m) :
    A.pinvProjLeft = 1 :=
  pinvProjLeft_eq_one_of_vecMul_injective ((rank_eq_card_iff_vecMul_injective A).mp hA)

/-- Left cancellation by `A * A.pinv` under full row rank `A.rank = Fintype.card m`:
`A * A.pinv * B = B`. -/
theorem self_mul_pinv_mul_eq_of_rank_eq_card {p : Type*}
    {A : Matrix m n R} (hA : A.rank = Fintype.card m) (B : Matrix m p R) :
    A * A.pinv * B = B := by
  classical
  rw [← pinvProjLeft_def, pinvProjLeft_eq_one_of_rank_eq_card hA, Matrix.one_mul]

/-- Right cancellation by `A * A.pinv` under full row rank `A.rank = Fintype.card m`:
`B * A * A.pinv = B`. -/
theorem mul_self_mul_pinv_eq_of_rank_eq_card {p : Type*}
    {A : Matrix m n R} (hA : A.rank = Fintype.card m) (B : Matrix p m R) :
    B * A * A.pinv = B := by
  classical
  rw [Matrix.mul_assoc, ← pinvProjLeft_def, pinvProjLeft_eq_one_of_rank_eq_card hA, Matrix.mul_one]

/-- Left multiplication absorption by `A.pinvProjLeft` under full row rank. -/
theorem pinvProjLeft_mul_eq_of_rank_eq_card {p : Type*}
    {A : Matrix m n R} (hA : A.rank = Fintype.card m) (B : Matrix m p R) :
    A.pinvProjLeft * B = B := by
  rw [pinvProjLeft_def, self_mul_pinv_mul_eq_of_rank_eq_card hA]

/-- Right multiplication absorption by `A.pinvProjLeft` under full row rank. -/
theorem mul_pinvProjLeft_eq_of_rank_eq_card {p : Type*}
    {A : Matrix m n R} (hA : A.rank = Fintype.card m) (B : Matrix p m R) :
    B * A.pinvProjLeft = B := by
  rw [pinvProjLeft_def, ← Matrix.mul_assoc, mul_self_mul_pinv_eq_of_rank_eq_card hA]

/-- For an invertible square matrix `A`, `A.pinvProjRight = 1`. -/
theorem IsUnit.pinvProjRight_eq_one [DecidableEq n] {A : Matrix n n R} (hA : IsUnit A) :
    A.pinvProjRight = 1 :=
  pinvProjRight_eq_one_of_mulVec_injective ((Matrix.mulVec_injective_iff_isUnit (A := A)).mpr hA)

/-- For an invertible square matrix `A`, `A.pinvProjLeft = 1`. -/
theorem IsUnit.pinvProjLeft_eq_one [DecidableEq n] {A : Matrix n n R} (hA : IsUnit A) :
    A.pinvProjLeft = 1 := by
  rw [pinvProjLeft_def, Matrix.IsUnit.pinv_eq_inv hA,
    A.mul_nonsing_inv ((isUnit_iff_isUnit_det A).mp hA)]

end FullRankCollapse

/-! ### 3. Real Euclidean projection inner-product and trace-rank identities -/

section RealTraceAndInner

variable {m n p : Type*} [Fintype m] [Fintype n]

/-- Euclidean orthogonal projection inner-product identity for `A.pinvProjRight`:
`v ⬝ᵥ (A.pinvProjRight *ᵥ v) = (A.pinvProjRight *ᵥ v) ⬝ᵥ (A.pinvProjRight *ᵥ v)`. -/
theorem dotProduct_pinvProjRight_mulVec_eq_self (A : Matrix m n ℝ) (v : n → ℝ) :
    v ⬝ᵥ (A.pinvProjRight *ᵥ v) = (A.pinvProjRight *ᵥ v) ⬝ᵥ (A.pinvProjRight *ᵥ v) := by
  symm
  calc (A.pinvProjRight *ᵥ v) ⬝ᵥ (A.pinvProjRight *ᵥ v)
      = ((A.pinvProjRight *ᵥ v) ᵥ* A.pinvProjRight) ⬝ᵥ v :=
          dotProduct_mulVec (A.pinvProjRight *ᵥ v) A.pinvProjRight v
    _ = (A.pinvProjRightᵀ *ᵥ (A.pinvProjRight *ᵥ v)) ⬝ᵥ v := by
          rw [← mulVec_transpose]
    _ = (A.pinvProjRight *ᵥ (A.pinvProjRight *ᵥ v)) ⬝ᵥ v := by
          rw [transpose_pinvProjRight]
    _ = ((A.pinvProjRight * A.pinvProjRight) *ᵥ v) ⬝ᵥ v := by
          rw [mulVec_mulVec]
    _ = (A.pinvProjRight *ᵥ v) ⬝ᵥ v := by
          rw [pinvProjRight_mul_self]
    _ = v ⬝ᵥ (A.pinvProjRight *ᵥ v) := dotProduct_comm _ _

/-- Euclidean orthogonal projection inner-product identity for `A.pinvProjLeft`:
`w ⬝ᵥ (A.pinvProjLeft *ᵥ w) = (A.pinvProjLeft *ᵥ w) ⬝ᵥ (A.pinvProjLeft *ᵥ w)`. -/
theorem dotProduct_pinvProjLeft_mulVec_eq_self (A : Matrix m n ℝ) (w : m → ℝ) :
    w ⬝ᵥ (A.pinvProjLeft *ᵥ w) = (A.pinvProjLeft *ᵥ w) ⬝ᵥ (A.pinvProjLeft *ᵥ w) := by
  simpa only [pinvProjRight_transpose] using dotProduct_pinvProjRight_mulVec_eq_self Aᵀ w

/-- Quadratic projector factorization `F * A.pinvProjRight * Fᵀ = (F * A.pinvProjRight) *
(F * A.pinvProjRight)ᵀ` over `ℝ`. -/
theorem mul_pinvProjRight_mul_transpose_eq (F : Matrix p n ℝ) (A : Matrix m n ℝ) :
    F * A.pinvProjRight * Fᵀ = (F * A.pinvProjRight) * (F * A.pinvProjRight)ᵀ := by
  symm
  calc (F * A.pinvProjRight) * (F * A.pinvProjRight)ᵀ
      = F * A.pinvProjRight * (A.pinvProjRightᵀ * Fᵀ) := by rw [transpose_mul]
    _ = F * (A.pinvProjRight * A.pinvProjRight) * Fᵀ := by
          rw [transpose_pinvProjRight]
          simp only [Matrix.mul_assoc]
    _ = F * A.pinvProjRight * Fᵀ := by rw [pinvProjRight_mul_self]

/-- Trace factorization for right-projected matrices over `ℝ`:
`(F * A.pinvProjRight * Fᵀ).trace = ((F * A.pinvProjRight) * (F * A.pinvProjRight)ᵀ).trace`. -/
theorem trace_mul_pinvProjRight_mul_transpose_eq [Fintype p]
    (F : Matrix p n ℝ) (A : Matrix m n ℝ) :
    (F * A.pinvProjRight * Fᵀ).trace = ((F * A.pinvProjRight) * (F * A.pinvProjRight)ᵀ).trace :=
  congrArg Matrix.trace (mul_pinvProjRight_mul_transpose_eq F A)

/-- Trace of `A.pinvProjRight` for an arbitrary rectangular matrix over a star-ordered field `R`:
`A.pinvProjRight.trace = (A.rank : R)`, proved via exact-rank factorization
(`Matrix.exists_eq_mul_fin_rank`) and MacDuffee's Moore–Penrose formula. -/
theorem trace_pinvProjRight {R : Type*} [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R]
    (A : Matrix m n R) :
    A.pinvProjRight.trace = (A.rank : R) := by
  classical
  obtain ⟨L, R₀, hA⟩ := A.exists_eq_mul_fin_rank
  have hcard : A.rank = Fintype.card (Fin A.rank) := (Fintype.card_fin A.rank).symm
  have hL : L.rank = Fintype.card (Fin A.rank) := rank_left_factor_eq hcard hA
  have hR₀ : R₀.rank = Fintype.card (Fin A.rank) := by
    refine le_antisymm R₀.rank_le_card_height ?_
    calc Fintype.card (Fin A.rank) = A.rank := Fintype.card_fin A.rank
      _ = (L * R₀).rank := congrArg Matrix.rank hA
      _ ≤ R₀.rank := rank_mul_le_right L R₀
  have hP : IsUnit (Lᴴ * L).det :=
    (isUnit_iff_isUnit_det _).mp ((isUnit_conjTranspose_mul_self_iff_rank_eq_card L).mpr hL)
  have hQ : IsUnit (R₀ * R₀ᴴ).det :=
    (isUnit_iff_isUnit_det _).mp ((isUnit_self_mul_conjTranspose_iff_rank_eq_card R₀).mpr hR₀)
  have hP'P : (Lᴴ * L)⁻¹ * (Lᴴ * L) = 1 := (Lᴴ * L).nonsing_inv_mul hP
  have hQQ' : (R₀ * R₀ᴴ) * (R₀ * R₀ᴴ)⁻¹ = 1 := (R₀ * R₀ᴴ).mul_nonsing_inv hQ
  have hpinv : A.pinv = R₀ᴴ * (R₀ * R₀ᴴ)⁻¹ * (Lᴴ * L)⁻¹ * Lᴴ :=
    (isMoorePenroseInverse_of_full_rank_mul hA hL hR₀).eq_pinv.symm
  have hproj : A.pinvProjRight = R₀ᴴ * (R₀ * R₀ᴴ)⁻¹ * R₀ := by
    calc A.pinvProjRight
        = A.pinv * A := pinvProjRight_def A
      _ = (R₀ᴴ * (R₀ * R₀ᴴ)⁻¹ * (Lᴴ * L)⁻¹ * Lᴴ) * (L * R₀) := by
            conv_lhs => rw [hpinv]; rhs; rw [hA]
      _ = R₀ᴴ * (R₀ * R₀ᴴ)⁻¹ * ((Lᴴ * L)⁻¹ * (Lᴴ * L)) * R₀ := by simp only [Matrix.mul_assoc]
      _ = R₀ᴴ * (R₀ * R₀ᴴ)⁻¹ * R₀ := by rw [hP'P, Matrix.mul_one]
  calc A.pinvProjRight.trace
      = (R₀ᴴ * (R₀ * R₀ᴴ)⁻¹ * R₀).trace := by rw [hproj]
    _ = (R₀ * (R₀ᴴ * (R₀ * R₀ᴴ)⁻¹)).trace := trace_mul_comm _ R₀
    _ = ((R₀ * R₀ᴴ) * (R₀ * R₀ᴴ)⁻¹).trace := by simp only [Matrix.mul_assoc]
    _ = (1 : Matrix (Fin A.rank) (Fin A.rank) R).trace := by rw [hQQ']
    _ = (Fintype.card (Fin A.rank) : R) := trace_one
    _ = (A.rank : R) := by rw [Fintype.card_fin]

/-- Trace of `A.pinvProjLeft` for an arbitrary rectangular matrix over a star-ordered field `R`:
`A.pinvProjLeft.trace = (A.rank : R)`. -/
theorem trace_pinvProjLeft {R : Type*} [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R]
    (A : Matrix m n R) :
    A.pinvProjLeft.trace = (A.rank : R) := by
  simpa only [pinvProjRight_conjTranspose, rank_conjTranspose_of_field] using
    trace_pinvProjRight Aᴴ

/-- For a full-row-rank matrix `A : Matrix m n ℝ` (`A.rank = Fintype.card m`),
`A.pinvProjRight.trace = (Fintype.card m : ℝ)`. -/
theorem trace_pinvProjRight_of_rank_eq_card {A : Matrix m n ℝ} (hA : A.rank = Fintype.card m) :
    A.pinvProjRight.trace = (Fintype.card m : ℝ) := by
  rw [trace_pinvProjRight, hA]

end RealTraceAndInner

/-! ### 4. Expected Frobenius trace under uncorrelated unit-variance random matrices -/

section RandomMatrixExpectedTrace

/-- Entrywise expansion of `(M * Q * Mᵀ).trace` as a triple sum over `p × n × n`. -/
private lemma trace_mul_mul_transpose_eq_sum {p n : Type*} [Fintype p] [Fintype n]
    (M : Matrix p n ℝ) (Q : Matrix n n ℝ) :
    (M * Q * Mᵀ).trace = ∑ i : p, ∑ j : n, ∑ k : n, Q j k * (M i j * M i k) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Integrability of `(F ω * Q * (F ω)ᵀ).trace` when every entry `ω ↦ F ω i j` lies in `L²(P)`. -/
theorem integrable_trace_mul_mul_transpose {Ω n p : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [Fintype n] [Fintype p]
    (Q : Matrix n n ℝ) (F : Ω → Matrix p n ℝ)
    (hL2 : ∀ i j, MeasureTheory.MemLp (fun ω ↦ F ω i j) 2 P) :
    MeasureTheory.Integrable (fun ω ↦ (F ω * Q * (F ω)ᵀ).trace) P := by
  simp_rw [trace_mul_mul_transpose_eq_sum (F _) Q]
  refine integrable_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦
      integrable_finsetSum Finset.univ fun k _ ↦ ?_
  have hmul : Integrable (fun ω ↦ F ω i j * F ω i k) P :=
    memLp_one_iff_integrable.mp
      ((ContinuousLinearMap.mul ℝ ℝ).memLp_of_bilin 1 (hL2 i j) (hL2 i k))
  exact hmul.const_mul (Q j k)

/-- Non-zero-mean covariance expansion on a probability space `(Ω, P)`: if `F` has entry means
`μ i j` and row-wise covariance `if j = k then 1 else 0`, then
`∫ ω, (F ω * A.pinvProjRight * (F ω)ᵀ).trace ∂P =
  (Fintype.card p : ℝ) * (A.rank : ℝ) + ∑ i, ∑ j, ∑ k, A.pinvProjRight j k * (μ i j * μ i k)`. -/
theorem integral_trace_mul_pinvProjRight_mul_transpose_of_mean_cov
    {Ω m n p : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    [Fintype m] [Fintype n] [DecidableEq n] [Fintype p]
    (A : Matrix m n ℝ) (F : Ω → Matrix p n ℝ) (μ : p → n → ℝ)
    (hL2 : ∀ i j, MeasureTheory.MemLp (fun ω ↦ F ω i j) 2 P)
    (hmean : ∀ i j, ∫ ω, F ω i j ∂P = μ i j)
    (hcov : ∀ i j k,
      ∫ ω, (F ω i j - μ i j) * (F ω i k - μ i k) ∂P = if j = k then 1 else 0) :
    ∫ ω, (F ω * A.pinvProjRight * (F ω)ᵀ).trace ∂P =
      (Fintype.card p : ℝ) * (A.rank : ℝ) +
        ∑ i : p, ∑ j : n, ∑ k : n, A.pinvProjRight j k * (μ i j * μ i k) := by
  have hint₁ : ∀ i j, Integrable (fun ω ↦ F ω i j) P := fun i j ↦
    (hL2 i j).integrable one_le_two
  have hint₂ : ∀ i j k, Integrable (fun ω ↦ F ω i j * F ω i k) P := fun i j k ↦
    memLp_one_iff_integrable.mp
      ((ContinuousLinearMap.mul ℝ ℝ).memLp_of_bilin 1 (hL2 i j) (hL2 i k))
  have hsec : ∀ i j k,
      ∫ ω, F ω i j * F ω i k ∂P = (if j = k then 1 else 0) + μ i j * μ i k := by
    intro i j k
    have hexp : (fun ω ↦ (F ω i j - μ i j) * (F ω i k - μ i k)) =
        fun ω ↦ F ω i j * F ω i k - μ i j * F ω i k - F ω i j * μ i k + μ i j * μ i k := by
      ext ω; ring
    have hc := hcov i j k
    rw [hexp, integral_add, integral_sub, integral_sub] at hc
    · rw [integral_const_mul, integral_mul_const, hmean i j, hmean i k, integral_const] at hc
      simp only [measureReal_def, measure_univ, ENNReal.toReal_one, one_smul] at hc
      linarith
    · exact hint₂ i j k
    · exact (hint₁ i k).const_mul (μ i j)
    · exact ((hint₂ i j k).sub ((hint₁ i k).const_mul (μ i j)))
    · exact (hint₁ i j).mul_const (μ i k)
    · exact (((hint₂ i j k).sub ((hint₁ i k).const_mul (μ i j))).sub
        ((hint₁ i j).mul_const (μ i k)))
    · exact integrable_const _
  have hint : ∀ i j k,
      Integrable (fun ω ↦ A.pinvProjRight j k * (F ω i j * F ω i k)) P := fun i j k ↦
    (hint₂ i j k).const_mul _
  simp_rw [trace_mul_mul_transpose_eq_sum (F _) A.pinvProjRight]
  rw [integral_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦
      integrable_finsetSum Finset.univ fun k _ ↦ hint i j k]
  have hrow (i : p) :
      (∫ ω, ∑ j : n, ∑ k : n, A.pinvProjRight j k * (F ω i j * F ω i k) ∂P) =
        A.pinvProjRight.trace +
          ∑ j : n, ∑ k : n, A.pinvProjRight j k * (μ i j * μ i k) := by
    rw [integral_finsetSum Finset.univ fun j _ ↦
      integrable_finsetSum Finset.univ fun k _ ↦ hint i j k]
    have hinner (j : n) :
        (∫ ω, ∑ k : n, A.pinvProjRight j k * (F ω i j * F ω i k) ∂P) =
          A.pinvProjRight j j + ∑ k : n, A.pinvProjRight j k * (μ i j * μ i k) := by
      rw [integral_finsetSum Finset.univ fun k _ ↦ hint i j k]
      simp_rw [integral_const_mul, hsec i j, mul_add, Finset.sum_add_distrib,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ]
      simp only [↓reduceIte]
    simp_rw [hinner, Finset.sum_add_distrib]
    rfl
  simp_rw [hrow]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    trace_pinvProjRight]

/-- **Expected projected Frobenius trace** under zero-mean, row-wise uncorrelated, unit-variance
`L²(P)` random matrices: if `F : Ω → Matrix p n ℝ` satisfies `MemLp (fun ω ↦ F ω i j) 2 P`,
`∫ ω, F ω i j ∂P = 0`, and `∫ ω, F ω i j * F ω i k ∂P = if j = k then 1 else 0`, then
`∫ ω, (F ω * A.pinvProjRight * (F ω)ᵀ).trace ∂P = (Fintype.card p : ℝ) * A.pinvProjRight.trace`. -/
theorem integral_trace_mul_pinvProjRight_mul_transpose
    {Ω m n p : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    [Fintype m] [Fintype n] [DecidableEq n] [Fintype p]
    (A : Matrix m n ℝ) (F : Ω → Matrix p n ℝ)
    (hL2 : ∀ i j, MeasureTheory.MemLp (fun ω ↦ F ω i j) 2 P)
    (hmean : ∀ i j, ∫ ω, F ω i j ∂P = 0)
    (hcov : ∀ i j k, ∫ ω, F ω i j * F ω i k ∂P = if j = k then 1 else 0) :
    ∫ ω, (F ω * A.pinvProjRight * (F ω)ᵀ).trace ∂P =
      (Fintype.card p : ℝ) * A.pinvProjRight.trace := by
  have hcov₀ : ∀ i j k,
      ∫ ω, (F ω i j - (0 : ℝ)) * (F ω i k - 0) ∂P = if j = k then 1 else 0 := by
    intro i j k
    simpa only [sub_zero] using hcov i j k
  have hmain := integral_trace_mul_pinvProjRight_mul_transpose_of_mean_cov
    P A F 0 hL2 hmean hcov₀
  simpa [trace_pinvProjRight] using hmain

/-- **Expected projected Frobenius trace in terms of matrix rank:**
`∫ ω, (F ω * A.pinvProjRight * (F ω)ᵀ).trace ∂P = (Fintype.card p : ℝ) * (A.rank : ℝ)`. -/
theorem integral_trace_mul_pinvProjRight_mul_transpose_eq_card_mul_rank
    {Ω m n p : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    [Fintype m] [Fintype n] [DecidableEq n] [Fintype p]
    (A : Matrix m n ℝ) (F : Ω → Matrix p n ℝ)
    (hL2 : ∀ i j, MeasureTheory.MemLp (fun ω ↦ F ω i j) 2 P)
    (hmean : ∀ i j, ∫ ω, F ω i j ∂P = 0)
    (hcov : ∀ i j k, ∫ ω, F ω i j * F ω i k ∂P = if j = k then 1 else 0) :
    ∫ ω, (F ω * A.pinvProjRight * (F ω)ᵀ).trace ∂P =
      (Fintype.card p : ℝ) * (A.rank : ℝ) := by
  rw [integral_trace_mul_pinvProjRight_mul_transpose P A F hL2 hmean hcov, trace_pinvProjRight]

/-- Covariance-form variant of `integral_trace_mul_pinvProjRight_mul_transpose` where row-wise
uncorrelatedness and unit variance are stated via centered products
`(F ω i j - ∫ ω', F ω' i j ∂P) * (F ω i k - ∫ ω', F ω' i k ∂P)`. -/
theorem integral_trace_mul_pinvProjRight_mul_transpose_of_cov
    {Ω m n p : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    [Fintype m] [Fintype n] [DecidableEq n] [Fintype p]
    (A : Matrix m n ℝ) (F : Ω → Matrix p n ℝ)
    (hL2 : ∀ i j, MeasureTheory.MemLp (fun ω ↦ F ω i j) 2 P)
    (hmean : ∀ i j, ∫ ω, F ω i j ∂P = 0)
    (hcov : ∀ i j k,
      ∫ ω, (F ω i j - ∫ ω', F ω' i j ∂P) * (F ω i k - ∫ ω', F ω' i k ∂P) ∂P =
        if j = k then 1 else 0) :
    ∫ ω, (F ω * A.pinvProjRight * (F ω)ᵀ).trace ∂P =
      (Fintype.card p : ℝ) * (A.rank : ℝ) := by
  have hcov' : ∀ i j k, ∫ ω, F ω i j * F ω i k ∂P = if j = k then 1 else 0 := by
    intro i j k
    simpa only [hmean, sub_zero] using hcov i j k
  exact integral_trace_mul_pinvProjRight_mul_transpose_eq_card_mul_rank P A F hL2 hmean hcov'

end RandomMatrixExpectedTrace

/-! ### 5. Non-vacuity and rank-deficient sharpness witnesses -/

section Witnesses

/-- **Concrete `Fin 2 × Fin 3` full-row-rank witness:** for `A = [[1, 0, 1], [0, 1, 1]]` over `ℝ`,
`A.rank = 2 = Fintype.card (Fin 2)`, `A.pinvProjLeft = 1`, `A.pinvProjRight` is the nontrivial
symmetric idempotent matrix `(1/3) [[2, -1, 1], [-1, 2, 1], [1, 1, 2]] ≠ 1`, and
`A.pinvProjRight.trace = 2 = (A.rank : ℝ)`. -/
theorem pinvProj_fin_two_three_witness :
    Nontrivial (Fin 2) ∧ Nontrivial (Fin 3) ∧ Nontrivial ℝ ∧
      let A : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of ![![1, 0, 1], ![0, 1, 1]]
      A.rank = 2 ∧
        A.pinvProjLeft = 1 ∧
        A.pinvProjRight = Matrix.of
          ![![(2 / 3 : ℝ), -(1 / 3 : ℝ), (1 / 3 : ℝ)],
            ![-(1 / 3 : ℝ), (2 / 3 : ℝ), (1 / 3 : ℝ)],
            ![(1 / 3 : ℝ), (1 / 3 : ℝ), (2 / 3 : ℝ)]] ∧
        A.pinvProjRight ≠ 1 ∧
        A.pinvProjRight * A.pinvProjRight = A.pinvProjRight ∧
        A.pinvProjRight.IsSymm ∧
        A.pinvProjRight.trace = 2 ∧
        A.pinvProjLeft.trace = 2 := by
  refine ⟨⟨0, 1, by decide⟩, ⟨0, 1, by decide⟩, inferInstance, ?_⟩
  intro A
  let G : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of
    ![![(2 / 3 : ℝ), -(1 / 3 : ℝ)],
      ![-(1 / 3 : ℝ), (2 / 3 : ℝ)],
      ![(1 / 3 : ℝ), (1 / 3 : ℝ)]]
  have hAG : A * G = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, G, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  have hGA : G * A = Matrix.of
      ![![(2 / 3 : ℝ), -(1 / 3 : ℝ), (1 / 3 : ℝ)],
        ![-(1 / 3 : ℝ), (2 / 3 : ℝ), (1 / 3 : ℝ)],
        ![(1 / 3 : ℝ), (1 / 3 : ℝ), (2 / 3 : ℝ)]] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, G, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue] <;> norm_num
  have hMP : IsMoorePenroseInverse A G := by
    rw [isMoorePenroseInverse_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hAG, Matrix.one_mul]
    · rw [hGA]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [G, Matrix.mul_apply, Fin.sum_univ_three, Fin.isValue] <;> norm_num
    · rw [hAG]
      exact isHermitian_one
    · rw [hGA]
      refine IsHermitian.ext fun i j ↦ ?_
      fin_cases i <;> fin_cases j <;> simp
  have hpinv : A.pinv = G := hMP.eq_pinv.symm
  have hleft : A.pinvProjLeft = 1 := by
    rw [pinvProjLeft_def, hpinv, hAG]
  have hright : A.pinvProjRight = Matrix.of
      ![![(2 / 3 : ℝ), -(1 / 3 : ℝ), (1 / 3 : ℝ)],
        ![-(1 / 3 : ℝ), (2 / 3 : ℝ), (1 / 3 : ℝ)],
        ![(1 / 3 : ℝ), (1 / 3 : ℝ), (2 / 3 : ℝ)]] := by
    rw [pinvProjRight_def, hpinv, hGA]
  have hrank : A.rank = 2 := by
    change A.rank = Fintype.card (Fin 2)
    rw [← isUnit_self_mul_conjTranspose_iff_rank_eq_card,
      conjTranspose_eq_transpose_of_trivial]
    have hAAt : A * Aᵀ = Matrix.of ![![(2 : ℝ), 1], ![1, 2]] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [A, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
    rw [isUnit_iff_isUnit_det, hAAt, det_fin_two_of]
    norm_num
  have hne : A.pinvProjRight ≠ 1 := by
    intro h
    have h00 := congrFun (congrFun h 0) 0
    rw [hright] at h00
    norm_num at h00
  have htrR : A.pinvProjRight.trace = 2 := by
    rw [trace_pinvProjRight, hrank]
    norm_num
  have htrL : A.pinvProjLeft.trace = 2 := by
    rw [trace_pinvProjLeft, hrank]
    norm_num
  exact ⟨hrank, hleft, hright, hne, pinvProjRight_mul_self A, isSymm_pinvProjRight A,
    htrR, htrL⟩

/-- **Concrete `Fin 2 × Fin 3` rank-deficient sharpness witness:** for the rank-1 matrix
`A = [[1, 0, 1], [2, 0, 2]]` over `ℝ`, `A.rank = 1 < Fintype.card (Fin 2)`,
`A.pinvProjLeft = (1/5) [[1, 2], [2, 4]] ≠ 1`, `A.pinvProjRight = (1/2) [[1, 0, 1], [0, 0, 0],
[1, 0, 1]]`, `A.pinvProjRight.trace = 1 ≠ (Fintype.card (Fin 2) : ℝ)`, and yet
`A.pinvProjRight.trace = (A.rank : ℝ)` and `A.pinvProjLeft.trace = (A.rank : ℝ)`. -/
theorem pinvProj_fin_two_three_rank_deficient_witness :
    Nontrivial (Fin 2) ∧ Nontrivial (Fin 3) ∧ Nontrivial ℝ ∧
      let A : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of ![![1, 0, 1], ![2, 0, 2]]
      A.rank = 1 ∧ A.rank < Fintype.card (Fin 2) ∧
        A.pinvProjLeft = Matrix.of ![![(1 / 5 : ℝ), (2 / 5 : ℝ)], ![(2 / 5 : ℝ), (4 / 5 : ℝ)]] ∧
        A.pinvProjLeft ≠ 1 ∧
        A.pinvProjRight = Matrix.of
          ![![(1 / 2 : ℝ), 0, (1 / 2 : ℝ)],
            ![(0 : ℝ), 0, 0],
            ![(1 / 2 : ℝ), 0, (1 / 2 : ℝ)]] ∧
        A.pinvProjRight.trace = 1 ∧
        A.pinvProjRight.trace ≠ (Fintype.card (Fin 2) : ℝ) ∧
        A.pinvProjLeft.trace = 1 := by
  refine ⟨⟨0, 1, by decide⟩, ⟨0, 1, by decide⟩, inferInstance, ?_⟩
  intro A
  let G : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of
    ![![(1 / 10 : ℝ), (2 / 10 : ℝ)],
      ![(0 : ℝ), 0],
      ![(1 / 10 : ℝ), (2 / 10 : ℝ)]]
  have hAG : A * G = Matrix.of ![![(1 / 5 : ℝ), (2 / 5 : ℝ)], ![(2 / 5 : ℝ), (4 / 5 : ℝ)]] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, G, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  have hGA : G * A = Matrix.of
      ![![(1 / 2 : ℝ), 0, (1 / 2 : ℝ)],
        ![(0 : ℝ), 0, 0],
        ![(1 / 2 : ℝ), 0, (1 / 2 : ℝ)]] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, G, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue] <;> norm_num
  have hMP : IsMoorePenroseInverse A G := by
    rw [isMoorePenroseInverse_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hAG]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [A, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue] <;> norm_num
    · rw [hGA]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [G, Matrix.mul_apply, Fin.sum_univ_three, Fin.isValue] <;> norm_num
    · rw [hAG]
      refine IsHermitian.ext fun i j ↦ ?_
      fin_cases i <;> fin_cases j <;> simp
    · rw [hGA]
      refine IsHermitian.ext fun i j ↦ ?_
      fin_cases i <;> fin_cases j <;> simp
  have hpinv : A.pinv = G := hMP.eq_pinv.symm
  have hleft : A.pinvProjLeft =
      Matrix.of ![![(1 / 5 : ℝ), (2 / 5 : ℝ)], ![(2 / 5 : ℝ), (4 / 5 : ℝ)]] := by
    rw [pinvProjLeft_def, hpinv, hAG]
  have hright : A.pinvProjRight = Matrix.of
      ![![(1 / 2 : ℝ), 0, (1 / 2 : ℝ)],
        ![(0 : ℝ), 0, 0],
        ![(1 / 2 : ℝ), 0, (1 / 2 : ℝ)]] := by
    rw [pinvProjRight_def, hpinv, hGA]
  have hrank : A.rank = 1 := by
    have hfact : A = Matrix.of ![![(1 : ℝ)], ![2]] * Matrix.of ![![(1 : ℝ), 0, 1]] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply, Fin.isValue]
    refine le_antisymm ?_ ?_
    · rw [hfact]
      exact (rank_mul_le_left _ _).trans
        (by simpa using (Matrix.of ![![(1 : ℝ)], ![2]]).rank_le_card_width)
    · rw [Nat.one_le_iff_ne_zero]
      intro h0
      have hA0 : A = 0 := Matrix.rank_eq_zero_iff.mp h0
      have h00 := congrFun (congrFun hA0 0) 0
      simp [A] at h00
  have hleftNe : A.pinvProjLeft ≠ 1 := by
    intro h
    have h00 := congrFun (congrFun h 0) 0
    rw [hleft] at h00
    norm_num at h00
  have htrR : A.pinvProjRight.trace = 1 := by
    rw [trace_pinvProjRight, hrank]
    norm_num
  have htrNe : A.pinvProjRight.trace ≠ (Fintype.card (Fin 2) : ℝ) := by
    rw [htrR]
    norm_num
  have htrL : A.pinvProjLeft.trace = 1 := by
    rw [trace_pinvProjLeft, hrank]
    norm_num
  exact ⟨hrank, by simp [hrank], hleft, hleftNe, hright, htrR, htrNe, htrL⟩

/-- **Concrete `Fin 1 × Fin 2` witness and sharpness counterexample:** for
`A = !![(3 : ℝ), 4] : Matrix (Fin 1) (Fin 2) ℝ`, `A.rank = 1 = Fintype.card (Fin 1)`,
`A.pinvProjLeft = 1`, `A.pinvProjRight = (1/25) [[9, 12], [12, 16]] ≠ 1`,
`A.pinv * A * 1 ≠ 1` (showing full row rank `A.rank = Fintype.card m` does not imply right
cancellation `A.pinv * A * B = B`), and `A.pinvProjRight.trace = 1 = (A.rank : ℝ)`. -/
theorem pinvProj_fin_one_two_witness :
    Nontrivial (Fin 2) ∧ Nontrivial ℝ ∧
      let A : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![3, 4]]
      A.rank = 1 ∧ A.rank = Fintype.card (Fin 1) ∧ A.rank < Fintype.card (Fin 2) ∧
        A.pinvProjLeft = 1 ∧
        A.pinvProjRight = Matrix.of
          ![![(9 / 25 : ℝ), (12 / 25 : ℝ)], ![(12 / 25 : ℝ), (16 / 25 : ℝ)]] ∧
        A.pinvProjRight ≠ 1 ∧
        A.pinv * A * (1 : Matrix (Fin 2) (Fin 2) ℝ) ≠ 1 ∧
        A.pinvProjRight.trace = 1 ∧
        A.pinvProjLeft.trace = 1 := by
  refine ⟨⟨0, 1, by decide⟩, inferInstance, ?_⟩
  intro A
  let G : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![(3 / 25 : ℝ)], ![(4 / 25 : ℝ)]]
  have hAG : A * G = 1 := by
    ext i j
    fin_cases i; fin_cases j
    simp [A, G, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  have hGA : G * A = Matrix.of
      ![![(9 / 25 : ℝ), (12 / 25 : ℝ)], ![(12 / 25 : ℝ), (16 / 25 : ℝ)]] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, G, Matrix.mul_apply] <;> norm_num
  have hMP : IsMoorePenroseInverse A G := by
    rw [isMoorePenroseInverse_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hAG, Matrix.one_mul]
    · rw [hGA]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [G, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
    · rw [hAG]
      exact isHermitian_one
    · rw [hGA]
      refine IsHermitian.ext fun i j ↦ ?_
      fin_cases i <;> fin_cases j <;> simp
  have hpinv : A.pinv = G := hMP.eq_pinv.symm
  have hleft : A.pinvProjLeft = 1 := by
    rw [pinvProjLeft_def, hpinv, hAG]
  have hright : A.pinvProjRight = Matrix.of
      ![![(9 / 25 : ℝ), (12 / 25 : ℝ)], ![(12 / 25 : ℝ), (16 / 25 : ℝ)]] := by
    rw [pinvProjRight_def, hpinv, hGA]
  have hrank : A.rank = 1 := by
    change A.rank = Fintype.card (Fin 1)
    rw [← isUnit_self_mul_conjTranspose_iff_rank_eq_card,
      conjTranspose_eq_transpose_of_trivial]
    have hAAt : A * Aᵀ = Matrix.of ![![(25 : ℝ)]] := by
      ext i j
      fin_cases i; fin_cases j
      simp [A, Matrix.mul_apply, Fin.sum_univ_two]
      norm_num
    rw [isUnit_iff_isUnit_det, hAAt, det_fin_one]
    norm_num
  have hne : A.pinvProjRight ≠ 1 := by
    intro h
    have h00 := congrFun (congrFun h 0) 0
    rw [hright] at h00
    norm_num at h00
  have hmulNe : A.pinv * A * (1 : Matrix (Fin 2) (Fin 2) ℝ) ≠ 1 := by
    rw [Matrix.mul_one, ← pinvProjRight_def]
    exact hne
  have htrR : A.pinvProjRight.trace = 1 := by
    rw [trace_pinvProjRight, hrank]
    norm_num
  have htrL : A.pinvProjLeft.trace = 1 := by
    rw [trace_pinvProjLeft, hrank]
    norm_num
  exact ⟨hrank, by simp [hrank], by simp [hrank], hleft, hright, hne, hmulNe, htrR, htrL⟩

/-- **Concrete `Fin 1 × Fin 2` zero-matrix witness:** for `0 : Matrix (Fin 1) (Fin 2) ℝ`,
both projectors vanish and have trace `0 = rank 0`. -/
theorem pinvProj_fin_one_two_zero_witness :
    let Z : Matrix (Fin 1) (Fin 2) ℝ := 0
    Z.rank = 0 ∧ Z.pinvProjRight = 0 ∧ Z.pinvProjLeft = 0 ∧
      Z.pinvProjRight.trace = 0 ∧ Z.pinvProjLeft.trace = 0 := by
  intro Z
  refine ⟨rank_zero, pinvProjRight_zero, pinvProjLeft_zero, ?_, ?_⟩
  · rw [pinvProjRight_zero, trace_zero]
  · rw [pinvProjLeft_zero, trace_zero]

/-- Six orthogonal zero-mean `±1` entries on `Fin 8` (rows `1..6` of the `8 × 8`
Sylvester–Hadamard matrix). -/
def hadamardSixCols (ω : Fin 8) : Matrix (Fin 2) (Fin 3) ℝ :=
  Matrix.of
    ![![if ω.val % 2 = 0 then 1 else -1,
        if (ω.val / 2) % 2 = 0 then 1 else -1,
        if (ω.val / 4) % 2 = 0 then 1 else -1],
      ![if (ω.val + ω.val / 2) % 2 = 0 then 1 else -1,
        if (ω.val + ω.val / 4) % 2 = 0 then 1 else -1,
        if (ω.val / 2 + ω.val / 4) % 2 = 0 then 1 else -1]]

/-- Uniform probability mass function on `Fin 8`. -/
noncomputable def uniformFinEightPMF : PMF (Fin 8) :=
  PMF.ofFintype (fun _ ↦ (8 : ENNReal)⁻¹)
    (by simp [ENNReal.mul_inv_cancel])

/-- **Concrete finite probability-space witness for expected Frobenius trace:**
on `(Fin 8, uniformFinEightPMF.toMeasure)`, the `2 × 3` Rademacher/Hadamard ensemble
`hadamardSixCols` has `L²(P)` zero-mean, row-wise uncorrelated, unit-variance entries, and for
`A = !![1, 0, 1; 0, 1, 1]`,
`∫ ω, (F ω * A.pinvProjRight * (F ω)ᵀ).trace ∂P = 4 = 2 * 2`. -/
theorem integral_trace_mul_pinvProjRight_mul_transpose_witness :
    let P : Measure (Fin 8) := uniformFinEightPMF.toMeasure
    let A : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of ![![1, 0, 1], ![0, 1, 1]]
    IsProbabilityMeasure P ∧
      (∀ i j, MeasureTheory.MemLp (fun ω ↦ hadamardSixCols ω i j) 2 P) ∧
      (∀ i j, ∫ ω, hadamardSixCols ω i j ∂P = 0) ∧
      (∀ i j k, ∫ ω, hadamardSixCols ω i j * hadamardSixCols ω i k ∂P = if j = k then 1 else 0) ∧
      ∫ ω, (hadamardSixCols ω * A.pinvProjRight * (hadamardSixCols ω)ᵀ).trace ∂P = 4 := by
  let P : Measure (Fin 8) := uniformFinEightPMF.toMeasure
  let A : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of ![![1, 0, 1], ![0, 1, 1]]
  have hP : IsProbabilityMeasure P := PMF.toMeasure.isProbabilityMeasure uniformFinEightPMF
  have hL2 : ∀ i j, MeasureTheory.MemLp (fun ω ↦ hadamardSixCols ω i j) 2 P := by
    intro i j
    refine (memLp_top_of_bound (Measurable.aestronglyMeasurable .of_discrete) 1
      (Eventually.of_forall fun ω ↦ ?_)).mono_exponent (by norm_num)
    fin_cases i <;> fin_cases j <;> dsimp [hadamardSixCols] <;> split_ifs <;> norm_num
  have hmean : ∀ i j, ∫ ω, hadamardSixCols ω i j ∂P = 0 := by
    intro i j
    rw [PMF.integral_eq_sum]
    fin_cases i <;> fin_cases j <;>
      simp [hadamardSixCols, uniformFinEightPMF, Fin.sum_univ_eight]
  have hcov : ∀ i j k,
      ∫ ω, hadamardSixCols ω i j * hadamardSixCols ω i k ∂P = if j = k then 1 else 0 := by
    intro i j k
    rw [PMF.integral_eq_sum]
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp [hadamardSixCols, uniformFinEightPMF, Fin.sum_univ_eight] <;> norm_num
  have hint :
      ∫ ω, (hadamardSixCols ω * A.pinvProjRight * (hadamardSixCols ω)ᵀ).trace ∂P = 4 := by
    rw [integral_trace_mul_pinvProjRight_mul_transpose_eq_card_mul_rank P A hadamardSixCols
      hL2 hmean hcov]
    obtain ⟨_, _, _, hArank, _⟩ := pinvProj_fin_two_three_witness
    have hArank' : A.rank = 2 := hArank
    rw [hArank']
    norm_num
  exact ⟨hP, hL2, hmean, hcov, hint⟩

end Witnesses

end Matrix
