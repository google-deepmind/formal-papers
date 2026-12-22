module

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import PaperLib.LinearAlgebra.Matrix.MatrixSpectral
public import PaperLib.NumericalAnalysis.LinearAlgebra.RandomizedSketching
public import Mathlib.Data.Matrix.ColumnRowPartitioned

import PaperLib.Analysis.Matrix.RayleighBound
import PaperLib.Optimization.Conic.SymmFrobenius
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Pseudoinverse Spectral Identities, Frobenius Projections, and Matrix Norm Equivalence

For real matrices, this module develops the Moore–Penrose nullspace orthogonal projector,
Frobenius Pythagorean identities for ordinary least squares and minimum-norm right inverses,
exact spectral duality between the row-minimum singular value of a full-row-rank matrix and the
spectral norm of its pseudoinverse, symmetric spectral domination, row/column block-matrix spectral
bounds, positive-definite eigenvalue–trace bounds, and equivalence of any definite seminorm with the
Frobenius norm.

## Main definitions

- `PaperLib.Matrix.pinvNullProj`: the orthogonal projector `1 - A.pinv * A` onto the right
  nullspace of a real matrix `A`.

## Main results

- **Nullspace orthogonal projector & full-rank right/left inverses**:
  `PaperLib.Matrix.pinvNullProj_def`, `PaperLib.Matrix.isSymm_pinvNullProj`,
  `PaperLib.Matrix.isHermitian_pinvNullProj`, `PaperLib.Matrix.pinvNullProj_mul_self`,
  `PaperLib.Matrix.mul_pinvNullProj`, `PaperLib.Matrix.pinvNullProj_mul_pinv`,
  `PaperLib.Matrix.mul_pinv_eq_one_of_vecMul_injective`,
  `PaperLib.Matrix.pinv_mul_eq_one_of_mulVec_injective`,
  `PaperLib.Matrix.pinv_mul_eq_one_of_rank_eq_card`,
  `PaperLib.Matrix.pinvNullProj_eq_zero_iff_rank_eq_card`,
  `PaperLib.Matrix.eq_pinv_mul_add_pinvNullProj_mul`,
  `PaperLib.Matrix.eq_pinv_mul_of_mul_eq_of_pinvNullProj_mul_eq_zero`,
  `PaperLib.Matrix.mul_eq_and_pinvNullProj_mul_eq_zero_iff`.
- **Frobenius Pythagorean identities, OLS uniqueness, and minimum-norm right inverses**:
  `PaperLib.Matrix.frobNorm_sq_eq_trace_transpose_mul_self`,
  `PaperLib.Matrix.frobNorm_sq_eq_trace_mul_transpose`, `PaperLib.Matrix.frobNorm_sub_mul_sq_eq`,
  `PaperLib.Matrix.frobNorm_le_frobNorm_sub_mul`,
  `PaperLib.Matrix.isMinOn_frobNorm_sub_mul_iff`, `PaperLib.Matrix.frobNorm_sub_mul_eq_iff`,
  `PaperLib.Matrix.frobNorm_sq_eq_pinv_mul_add_pinvNullProj`,
  `PaperLib.Matrix.frobNorm_pinv_mul_le_of_mul_eq`,
  `PaperLib.Matrix.isMinOn_frobNorm_rightInv_iff`.
- **Row-minimum singular value & pseudoinverse spectral norm**:
  `PaperLib.Matrix.minSingularValue_transpose_eq_singularValues`,
  `PaperLib.Matrix.minSingularValue_transpose_pos_iff_rank_eq_card`,
  `PaperLib.Matrix.maxSingularValue_pinv_eq_inv_minSingularValue_transpose`.
- **Symmetric spectral bounds, block norms, PD trace bounds, and norm equivalence**:
  `PaperLib.Matrix.maxSingularValue_smul_one_sub_posSemidef_of_isSymm`,
  `PaperLib.Matrix.smul_one_sub_posSemidef_of_maxSingularValue_le`,
  `PaperLib.Matrix.maxSingularValue_fromRows_le`, `PaperLib.Matrix.maxSingularValue_fromCols_le`,
  `PaperLib.Matrix.maxSingularValue_mul_le`, `PaperLib.Matrix.maxSingularValue_add_le`,
  `PaperLib.Matrix.maxSingularValue_neg`, `PaperLib.Matrix.PosDef.eigenvalues₀_last_pos`,
  `PaperLib.Matrix.PosDef.eigenvalues₀_last_smul_one_le`,
  `PaperLib.Matrix.PosDef.eigenvalues₀_last_mul_trace_le_trace_mul`,
  `PaperLib.Matrix.trace_mul_le_trace_mul_of_one_sub`,
  `PaperLib.Matrix.exists_seminorm_le_mul_frobNorm`,
  `PaperLib.Matrix.exists_frobNorm_le_mul_seminorm`.

## References

- Stephen Boyd, Laurent El Ghaoui, Eric Feron, and Venkataramanan Balakrishnan,
  *Linear Matrix Inequalities in System and Control Theory*, SIAM, 1994,
  `doi:10.1137/1.9781611970777`.
- Roger A. Horn and Charles R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press,
  2012, `doi:10.1017/cbo9781139020411`.
- Stephen P. Boyd and Lieven Vandenberghe, *Convex Optimization*, Cambridge University Press,
  2004, `doi:10.1017/cbo9780511804441`.
- Jan C. Willems, "Dissipative dynamical systems part I: General theory" and "part II: Linear
  systems with quadratic supply rates", *Archive for Rational Mechanics and Analysis* **45**
  (1972), 321–351 and 352–393, `doi:10.1007/bf00276493`, `doi:10.1007/bf00276494`.
* Florian Dörfler, Pietro Tesi, Claudio De Persis, *On the Certainty-Equivalence Approach to
  Direct Data-Driven LQR Design*, arXiv:2109.06643 (2021) (source licensed under CC BY 4.0).

## Tags

Moore-Penrose pseudoinverse, nullspace projector, Frobenius norm, ordinary least squares,
singular values, spectral norm, positive definite matrix, norm equivalence
-/

public section

open _root_.Matrix
open scoped InnerProductSpace

namespace PaperLib.Matrix

/-! ### 1. Nullspace orthogonal projector and full-rank inverses -/

section FullRankInverse

variable {R m n : Type*} [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R]
  [Fintype m] [Fintype n]

/-- If `A.vecMul` is injective, then `A.pinv` is a right inverse of `A`: `A * A.pinv = 1`. -/
theorem mul_pinv_eq_one_of_vecMul_injective [DecidableEq m] {A : Matrix m n R}
    (hA : Function.Injective A.vecMul) : A * A.pinv = 1 := by
  have hu : IsUnit (A * Aᴴ).det :=
    (isUnit_iff_isUnit_det _).mp ((isUnit_self_mul_conjTranspose_iff_vecMul_injective A).mpr hA)
  rw [pinv_eq_of_vecMul_injective hA, ← Matrix.mul_assoc, mul_nonsing_inv _ hu]

private lemma mul_pinv_eq_one_of_rank_eq_card [DecidableEq m] {A : Matrix m n R}
    (hA : A.rank = Fintype.card m) : A * A.pinv = 1 :=
  mul_pinv_eq_one_of_vecMul_injective ((rank_eq_card_iff_vecMul_injective A).mp hA)

/-- If `A.mulVec` is injective, then `A.pinv` is a left inverse of `A`: `A.pinv * A = 1`. -/
theorem pinv_mul_eq_one_of_mulVec_injective [DecidableEq n] {A : Matrix m n R}
    (hA : Function.Injective A.mulVec) : A.pinv * A = 1 := by
  have hu : IsUnit (Aᴴ * A).det :=
    (isUnit_iff_isUnit_det _).mp ((isUnit_conjTranspose_mul_self_iff_mulVec_injective A).mpr hA)
  rw [pinv_eq_of_mulVec_injective hA, Matrix.mul_assoc, nonsing_inv_mul _ hu]

/-- If `A : Matrix m n R` has full column rank `A.rank = Fintype.card n`, then
`A.pinv * A = 1`. -/
theorem pinv_mul_eq_one_of_rank_eq_card [DecidableEq n] {A : Matrix m n R}
    (hA : A.rank = Fintype.card n) : A.pinv * A = 1 :=
  pinv_mul_eq_one_of_mulVec_injective ((rank_eq_card_iff_mulVec_injective A).mp hA)

end FullRankInverse

section NullProj

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- Orthogonal projector `1 - A.pinv * A` onto the right nullspace `ker A` of a real matrix
`A : Matrix m n ℝ`. -/
noncomputable def pinvNullProj (A : Matrix m n ℝ) : Matrix n n ℝ :=
  1 - A.pinv * A

/-- Definitional expansion of `PaperLib.Matrix.pinvNullProj`. -/
theorem pinvNullProj_def (A : Matrix m n ℝ) : pinvNullProj A = 1 - A.pinv * A := by rfl

/-- The nullspace projector `pinvNullProj A` is Hermitian. -/
theorem isHermitian_pinvNullProj (A : Matrix m n ℝ) : (pinvNullProj A).IsHermitian := by
  rw [pinvNullProj_def]
  exact isHermitian_one.sub (isHermitian_pinv_mul A)

/-- The nullspace projector `pinvNullProj A` is symmetric. -/
@[simp]
theorem isSymm_pinvNullProj (A : Matrix m n ℝ) : (pinvNullProj A).IsSymm :=
  isHermitian_iff_isSymm.mp (isHermitian_pinvNullProj A)

/-- The nullspace projector `pinvNullProj A` is idempotent:
`pinvNullProj A * pinvNullProj A = pinvNullProj A`. -/
@[simp, grind =]
theorem pinvNullProj_mul_self (A : Matrix m n ℝ) :
    pinvNullProj A * pinvNullProj A = pinvNullProj A := by
  rw [pinvNullProj_def]
  simp only [_root_.Matrix.mul_sub, _root_.Matrix.sub_mul, _root_.Matrix.mul_one,
    _root_.Matrix.one_mul]
  rw [_root_.Matrix.mul_assoc A.pinv A (A.pinv * A), ← _root_.Matrix.mul_assoc A A.pinv A,
    mul_pinv_mul_self]
  abel

/-- Right-multiplying `A` by `pinvNullProj A` yields `0`. -/
@[simp, grind =]
theorem mul_pinvNullProj (A : Matrix m n ℝ) : A * pinvNullProj A = 0 := by
  rw [pinvNullProj_def, _root_.Matrix.mul_sub, _root_.Matrix.mul_one, ← _root_.Matrix.mul_assoc,
    mul_pinv_mul_self, sub_self]

/-- Left-multiplying `A.pinv` by `pinvNullProj A` yields `0`. -/
@[simp, grind =]
theorem pinvNullProj_mul_pinv (A : Matrix m n ℝ) : pinvNullProj A * A.pinv = 0 := by
  rw [pinvNullProj_def, _root_.Matrix.sub_mul, _root_.Matrix.one_mul, pinv_mul_self_mul_pinv,
    sub_self]

/-- The nullspace projector `pinvNullProj A` vanishes if and only if `A` has full column rank
`A.rank = Fintype.card n`. -/
theorem pinvNullProj_eq_zero_iff_rank_eq_card (A : Matrix m n ℝ) :
    pinvNullProj A = 0 ↔ A.rank = Fintype.card n := by
  refine ⟨fun h0 ↦ ?_, fun hrank ↦ ?_⟩
  · have hPA : A.pinv * A = 1 := (sub_eq_zero.mp (pinvNullProj_def A ▸ h0)).symm
    refine le_antisymm A.rank_le_card_width ?_
    calc Fintype.card n = (1 : Matrix n n ℝ).rank := (_root_.Matrix.rank_one).symm
      _ = (A.pinv * A).rank := by rw [hPA]
      _ ≤ A.rank := rank_mul_le_right A.pinv A
  · rw [pinvNullProj_def, pinv_mul_eq_one_of_rank_eq_card hrank, sub_self]

/-- Canonical orthogonal decomposition `G = A.pinv * (A * G) + pinvNullProj A * G`. -/
theorem eq_pinv_mul_add_pinvNullProj_mul {p : Type*} (A : Matrix m n ℝ) (G : Matrix n p ℝ) :
    G = A.pinv * (A * G) + pinvNullProj A * G := by
  rw [pinvNullProj_def, _root_.Matrix.sub_mul, _root_.Matrix.one_mul, _root_.Matrix.mul_assoc]
  abel

/-- Any matrix `G` satisfying `A * G = K` and `pinvNullProj A * G = 0` equals `A.pinv * K`. -/
theorem eq_pinv_mul_of_mul_eq_of_pinvNullProj_mul_eq_zero {p : Type*} {A : Matrix m n ℝ}
    {G : Matrix n p ℝ} {K : Matrix m p ℝ} (hAG : A * G = K) (hnull : pinvNullProj A * G = 0) :
    G = A.pinv * K := by
  calc G = A.pinv * (A * G) + pinvNullProj A * G := eq_pinv_mul_add_pinvNullProj_mul A G
    _ = A.pinv * K := by rw [hAG, hnull, add_zero]

/-- When `A` has full row rank `A.rank = Fintype.card m`, `G = A.pinv * K` is characterized by
the linear system `A * G = K` together with nullspace orthogonality `pinvNullProj A * G = 0`. -/
theorem mul_eq_and_pinvNullProj_mul_eq_zero_iff {p : Type*} {A : Matrix m n ℝ}
    (hA : A.rank = Fintype.card m) (G : Matrix n p ℝ) (K : Matrix m p ℝ) :
    A * G = K ∧ pinvNullProj A * G = 0 ↔ G = A.pinv * K := by
  classical
  refine ⟨fun ⟨hAG, hnull⟩ ↦ eq_pinv_mul_of_mul_eq_of_pinvNullProj_mul_eq_zero hAG hnull, ?_⟩
  rintro rfl
  refine ⟨?_, ?_⟩
  · rw [← _root_.Matrix.mul_assoc, mul_pinv_eq_one_of_rank_eq_card hA, _root_.Matrix.one_mul]
  · rw [← _root_.Matrix.mul_assoc, pinvNullProj_mul_pinv, _root_.Matrix.zero_mul]

end NullProj

/-! ### 2. Frobenius Pythagorean identities, OLS uniqueness, and minimum-norm right inverse -/

section FrobeniusPythagorean

/-- The squared Frobenius norm of a real matrix `M` equals `(Mᵀ * M).trace`. -/
theorem frobNorm_sq_eq_trace_transpose_mul_self {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℝ) : frobNorm M ^ 2 = (Mᵀ * M).trace := by
  rw [frobNorm_sq_eq_sum_sq, Finset.sum_comm]
  simp [Matrix.trace, Matrix.mul_apply, sq]

/-- The squared Frobenius norm of a real matrix `M` equals `(M * Mᵀ).trace`. -/
theorem frobNorm_sq_eq_trace_mul_transpose {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℝ) : frobNorm M ^ 2 = (M * Mᵀ).trace := by
  rw [← frobNorm_transpose, frobNorm_sq_eq_trace_transpose_mul_self, transpose_transpose]

private lemma frobNorm_add_sq_of_mul_transpose_eq_zero {m n : Type*} [Fintype m] [Fintype n]
    {U V : Matrix m n ℝ} (h : U * Vᵀ = 0) :
    frobNorm (U + V) ^ 2 = frobNorm U ^ 2 + frobNorm V ^ 2 := by
  have hT : V * Uᵀ = 0 := by
    simpa only [transpose_mul, transpose_transpose, transpose_zero] using congrArg transpose h
  rw [frobNorm_sq_eq_trace_mul_transpose, frobNorm_sq_eq_trace_mul_transpose,
    frobNorm_sq_eq_trace_mul_transpose, transpose_add, Matrix.add_mul, Matrix.mul_add,
    Matrix.mul_add, h, hT, add_zero, zero_add, trace_add]

private lemma frobNorm_add_sq_of_transpose_mul_eq_zero {m n : Type*} [Fintype m] [Fintype n]
    {U V : Matrix m n ℝ} (h : Uᵀ * V = 0) :
    frobNorm (U + V) ^ 2 = frobNorm U ^ 2 + frobNorm V ^ 2 := by
  rw [← frobNorm_transpose (U + V), ← frobNorm_transpose U, ← frobNorm_transpose V, transpose_add]
  exact frobNorm_add_sq_of_mul_transpose_eq_zero (by rwa [transpose_transpose])

/-- **Frobenius Pythagorean identity for matrix least squares**: for arbitrary real matrices
`A : Matrix p T ℝ`, `X₁ : Matrix n T ℝ`, and `M : Matrix n p ℝ`,
`frobNorm (X₁ - M * A) ^ 2 = frobNorm (X₁ - X₁ * A.pinv * A) ^ 2 +`
`frobNorm ((X₁ * A.pinv - M) * A) ^ 2`. -/
theorem frobNorm_sub_mul_sq_eq {n p T : Type*} [Fintype n] [Fintype p] [Fintype T]
    (A : Matrix p T ℝ) (X₁ : Matrix n T ℝ) (M : Matrix n p ℝ) :
    frobNorm (X₁ - M * A) ^ 2 =
      frobNorm (X₁ - X₁ * A.pinv * A) ^ 2 + frobNorm ((X₁ * A.pinv - M) * A) ^ 2 := by
  classical
  have hsum : X₁ - M * A = (X₁ - X₁ * A.pinv * A) + (X₁ * A.pinv - M) * A := by
    rw [Matrix.sub_mul]
    abel
  have horth : (X₁ - X₁ * A.pinv * A) * ((X₁ * A.pinv - M) * A)ᵀ = 0 := by
    have hR : X₁ - X₁ * A.pinv * A = X₁ * pinvNullProj A := by
      rw [pinvNullProj_def, _root_.Matrix.mul_sub, _root_.Matrix.mul_one, _root_.Matrix.mul_assoc]
    have hPA : pinvNullProj A * Aᵀ = 0 := by
      rw [← (isSymm_pinvNullProj A).eq, ← transpose_mul, mul_pinvNullProj, transpose_zero]
    rw [hR, transpose_mul, _root_.Matrix.mul_assoc X₁,
      ← _root_.Matrix.mul_assoc (pinvNullProj A) Aᵀ,
      hPA, _root_.Matrix.zero_mul, _root_.Matrix.mul_zero]
  rw [hsum]
  exact frobNorm_add_sq_of_mul_transpose_eq_zero horth

/-- Global optimality of `X₁ * A.pinv` for the Frobenius least-squares residual
`M ↦ frobNorm (X₁ - M * A)`. -/
theorem frobNorm_le_frobNorm_sub_mul {n p T : Type*} [Fintype n] [Fintype p] [Fintype T]
    (A : Matrix p T ℝ) (X₁ : Matrix n T ℝ) (M : Matrix n p ℝ) :
    frobNorm (X₁ - X₁ * A.pinv * A) ≤ frobNorm (X₁ - M * A) := by
  have hsq : frobNorm (X₁ - X₁ * A.pinv * A) ^ 2 ≤ frobNorm (X₁ - M * A) ^ 2 := by
    conv_rhs => rw [frobNorm_sub_mul_sq_eq]
    exact le_add_of_nonneg_right (sq_nonneg _)
  exact (sq_le_sq₀ (frobNorm_nonneg _) (frobNorm_nonneg _)).mp hsq

/-- **Uniqueness of the Frobenius OLS minimizer under full row rank**: when
`A.rank = Fintype.card p`, `M` minimizes `M' ↦ frobNorm (X₁ - M' * A)` on `Set.univ` if and
only if `M = X₁ * A.pinv`. -/
theorem isMinOn_frobNorm_sub_mul_iff {n p T : Type*} [Fintype n] [Fintype p] [Fintype T]
    {A : Matrix p T ℝ} (hA : A.rank = Fintype.card p) (X₁ : Matrix n T ℝ) (M : Matrix n p ℝ) :
    IsMinOn (fun M' ↦ frobNorm (X₁ - M' * A)) Set.univ M ↔ M = X₁ * A.pinv := by
  classical
  refine ⟨fun hmin ↦ ?_, fun hM M' _ ↦ hM ▸ frobNorm_le_frobNorm_sub_mul A X₁ M'⟩
  have hle : frobNorm (X₁ - M * A) ≤ frobNorm (X₁ - X₁ * A.pinv * A) := hmin (Set.mem_univ _)
  have heq : frobNorm (X₁ - M * A) = frobNorm (X₁ - X₁ * A.pinv * A) :=
    le_antisymm hle (frobNorm_le_frobNorm_sub_mul A X₁ M)
  have hdiff_sq : frobNorm ((X₁ * A.pinv - M) * A) ^ 2 = 0 := by
    have hpyth := frobNorm_sub_mul_sq_eq A X₁ M
    rw [heq] at hpyth
    linarith
  have hdiff_mul : (X₁ * A.pinv - M) * A = 0 :=
    (frobNorm_eq_zero_iff _).mp (sq_eq_zero_iff.mp hdiff_sq)
  have hdiff : X₁ * A.pinv - M = 0 := by
    calc X₁ * A.pinv - M = (X₁ * A.pinv - M) * (A * A.pinv) := by
          rw [mul_pinv_eq_one_of_rank_eq_card hA, Matrix.mul_one]
      _ = ((X₁ * A.pinv - M) * A) * A.pinv := (Matrix.mul_assoc _ _ _).symm
      _ = 0 := by rw [hdiff_mul, Matrix.zero_mul]
  exact (sub_eq_zero.mp hdiff).symm

/-- Equality characterization for the Frobenius OLS residual under full row rank: when
`A.rank = Fintype.card p`, `frobNorm (X₁ - M * A) = frobNorm (X₁ - X₁ * A.pinv * A)` if and only
if `M = X₁ * A.pinv`. -/
theorem frobNorm_sub_mul_eq_iff {n p T : Type*} [Fintype n] [Fintype p] [Fintype T]
    {A : Matrix p T ℝ} (hA : A.rank = Fintype.card p) (X₁ : Matrix n T ℝ) (M : Matrix n p ℝ) :
    frobNorm (X₁ - M * A) = frobNorm (X₁ - X₁ * A.pinv * A) ↔ M = X₁ * A.pinv := by
  refine ⟨fun heq ↦ (isMinOn_frobNorm_sub_mul_iff hA X₁ M).mp fun M' _ ↦ ?_, fun hM ↦ by rw [hM]⟩
  change frobNorm (X₁ - M * A) ≤ frobNorm (X₁ - M' * A)
  rw [heq]
  exact frobNorm_le_frobNorm_sub_mul A X₁ M'

/-- **Frobenius Pythagorean identity for right-inverse decompositions**: if `A * G = K`, then
`frobNorm G ^ 2 = frobNorm (A.pinv * K) ^ 2 + frobNorm (pinvNullProj A * G) ^ 2`. -/
theorem frobNorm_sq_eq_pinv_mul_add_pinvNullProj {p T n : Type*} [Fintype p] [Fintype T]
    [Fintype n] [DecidableEq T] {A : Matrix p T ℝ} {K : Matrix p n ℝ} {G : Matrix T n ℝ}
    (hAG : A * G = K) :
    frobNorm G ^ 2 = frobNorm (A.pinv * K) ^ 2 + frobNorm (pinvNullProj A * G) ^ 2 := by
  have hsum : G = A.pinv * K + pinvNullProj A * G := by
    rw [← hAG]
    exact eq_pinv_mul_add_pinvNullProj_mul A G
  have horth : (A.pinv * K)ᵀ * (pinvNullProj A * G) = 0 := by
    have hPA : A.pinvᵀ * pinvNullProj A = 0 := by
      rw [← (isSymm_pinvNullProj A).eq, ← transpose_mul, pinvNullProj_mul_pinv, transpose_zero]
    rw [transpose_mul, _root_.Matrix.mul_assoc Kᵀ, ← _root_.Matrix.mul_assoc A.pinvᵀ
      (pinvNullProj A) G, hPA, _root_.Matrix.zero_mul, _root_.Matrix.mul_zero]
  conv_lhs => rw [hsum]
  exact frobNorm_add_sq_of_transpose_mul_eq_zero horth

/-- Every solution `G` to `A * G = K` satisfies `frobNorm (A.pinv * K) ≤ frobNorm G`. -/
theorem frobNorm_pinv_mul_le_of_mul_eq {p T n : Type*} [Fintype p] [Fintype T] [Fintype n]
    {A : Matrix p T ℝ} {K : Matrix p n ℝ} {G : Matrix T n ℝ} (hAG : A * G = K) :
    frobNorm (A.pinv * K) ≤ frobNorm G := by
  classical
  have hsq : frobNorm (A.pinv * K) ^ 2 ≤ frobNorm G ^ 2 := by
    rw [frobNorm_sq_eq_pinv_mul_add_pinvNullProj hAG]
    exact le_add_of_nonneg_right (sq_nonneg _)
  exact (sq_le_sq₀ (frobNorm_nonneg _) (frobNorm_nonneg _)).mp hsq

/-- **Uniqueness of the minimum-Frobenius-norm right-hand solution**: when
`A.rank = Fintype.card p` and `A * G = K`, `G` minimizes `frobNorm` on `{G' | A * G' = K}` if and
only if `G = A.pinv * K`. -/
theorem isMinOn_frobNorm_rightInv_iff {p T n : Type*} [Fintype p] [Fintype T] [Fintype n]
    {A : Matrix p T ℝ} (hA : A.rank = Fintype.card p) {K : Matrix p n ℝ} {G : Matrix T n ℝ}
    (hAG : A * G = K) :
    IsMinOn frobNorm {G' | A * G' = K} G ↔ G = A.pinv * K := by
  classical
  refine ⟨fun hmin ↦ ?_, fun hG G' hG' ↦ hG ▸ frobNorm_pinv_mul_le_of_mul_eq hG'⟩
  have hmem : A.pinv * K ∈ {G' | A * G' = K} := by
    change A * (A.pinv * K) = K
    rw [← _root_.Matrix.mul_assoc, mul_pinv_eq_one_of_rank_eq_card hA, _root_.Matrix.one_mul]
  have hle : frobNorm G ≤ frobNorm (A.pinv * K) := hmin hmem
  have heq : frobNorm G = frobNorm (A.pinv * K) :=
    le_antisymm hle (frobNorm_pinv_mul_le_of_mul_eq hAG)
  have hnull_sq : frobNorm (pinvNullProj A * G) ^ 2 = 0 := by
    have hpyth := frobNorm_sq_eq_pinv_mul_add_pinvNullProj hAG
    rw [heq] at hpyth
    linarith
  have hnull : pinvNullProj A * G = 0 :=
    (frobNorm_eq_zero_iff _).mp (sq_eq_zero_iff.mp hnull_sq)
  exact eq_pinv_mul_of_mul_eq_of_pinvNullProj_mul_eq_zero hAG hnull

end FrobeniusPythagorean

/-! ### 3. Row-minimum singular value and pseudoinverse spectral norm -/

section RowMinSingularAndPinvNorm

/-- The domain-minimum singular value of `W₀ᵀ` agrees with `W₀.toEuclideanLin.singularValues` at
index `Fintype.card p - 1`. -/
theorem minSingularValue_transpose_eq_singularValues {p T : Type*} [Fintype p] [Fintype T]
    [DecidableEq p] [DecidableEq T] (W₀ : Matrix p T ℝ) :
    (W₀ᵀ).minSingularValue = W₀.toEuclideanLin.singularValues (Fintype.card p - 1) := by
  have hconj : W₀ᵀ = W₀ᴴ := (conjTranspose_eq_transpose_of_trivial W₀).symm
  rw [minSingularValue_def, hconj, toEuclideanLin_conjTranspose_eq_adjoint,
    LinearMap.singularValues_adjoint]

private lemma injective_toEuclideanLin_iff_rank_eq_card {m n : Type*} [Fintype n]
    [DecidableEq n] (A : Matrix m n ℝ) :
    Function.Injective A.toEuclideanLin ↔ A.rank = Fintype.card n := by
  have hsum := LinearMap.finrank_range_add_finrank_ker A.toEuclideanLin
  rw [← A.rank_eq_finrank_range_toEuclideanLin, finrank_euclideanSpace] at hsum
  rw [← LinearMap.ker_eq_bot, ← Submodule.finrank_eq_zero]
  omega

/-- On a nonempty row index type `p`, `(W₀ᵀ).minSingularValue` is strictly positive if and only if
`W₀` has full row rank `W₀.rank = Fintype.card p`. -/
theorem minSingularValue_transpose_pos_iff_rank_eq_card {p T : Type*} [Fintype p] [Fintype T]
    [DecidableEq p] [Nonempty p] (W₀ : Matrix p T ℝ) :
    0 < (W₀ᵀ).minSingularValue ↔ W₀.rank = Fintype.card p := by
  rw [minSingularValue_pos_iff, injective_toEuclideanLin_iff_rank_eq_card, rank_transpose,
    and_iff_right ‹Nonempty p›]

private lemma norm_le_inv_mul_of_sq_le {σ nu nz ny : ℝ} (hσ : 0 < σ) (hnu : 0 ≤ nu)
    (hny : 0 ≤ ny) (h1 : nu ^ 2 ≤ nz * ny) (h2 : σ * nz ≤ nu) : nu ≤ σ⁻¹ * ny := by
  rcases eq_or_lt_of_le hnu with h0 | hnu_pos
  · rw [← h0]
    exact mul_nonneg (inv_nonneg.mpr hσ.le) hny
  · have hmul : σ * nu ^ 2 ≤ nu * ny := by
      calc σ * nu ^ 2 ≤ σ * (nz * ny) := mul_le_mul_of_nonneg_left h1 hσ.le
        _ = (σ * nz) * ny := by ring
        _ ≤ nu * ny := mul_le_mul_of_nonneg_right h2 hny
    have hσu : σ * nu ≤ ny := by nlinarith
    exact (le_inv_mul_iff₀ hσ).mpr (by simpa [mul_comm] using hσu)

private lemma inv_le_of_le_mul_sq {σ M : ℝ} (hσ : 0 < σ) (h : σ ≤ M * σ ^ 2) : σ⁻¹ ≤ M := by
  calc σ⁻¹ = σ * (σ⁻¹) ^ 2 := by field_simp [hσ.ne']
    _ ≤ (M * σ ^ 2) * (σ⁻¹) ^ 2 := mul_le_mul_of_nonneg_right h (sq_nonneg _)
    _ = M := by field_simp [hσ.ne']

/-- **Pseudoinverse spectral norm identity**: for a nonempty row index type `p`, if
`W₀ : Matrix p T ℝ` has full row rank `W₀.rank = Fintype.card p`, then
`maxSingularValue W₀.pinv = (W₀ᵀ.minSingularValue)⁻¹`. -/
theorem maxSingularValue_pinv_eq_inv_minSingularValue_transpose {p T : Type*} [Fintype p]
    [Fintype T] [DecidableEq p] [Nonempty p] {W₀ : Matrix p T ℝ}
    (hW : W₀.rank = Fintype.card p) :
    maxSingularValue W₀.pinv = (W₀ᵀ.minSingularValue)⁻¹ := by
  classical
  have hσ_pos : 0 < (W₀ᵀ).minSingularValue :=
    (minSingularValue_transpose_pos_iff_rank_eq_card W₀).mpr hW
  have hG_unit : IsUnit (W₀ * W₀ᵀ) := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      (isUnit_self_mul_conjTranspose_iff_rank_eq_card W₀).mpr hW
  have hG_det : IsUnit (W₀ * W₀ᵀ).det := (isUnit_iff_isUnit_det _).mp hG_unit
  have hW_vecMul : Function.Injective W₀.vecMul :=
    (rank_eq_card_iff_vecMul_injective W₀).mp hW
  have hpinv : W₀.pinv = W₀ᵀ * (W₀ * W₀ᵀ)⁻¹ := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using pinv_eq_of_vecMul_injective hW_vecMul
  have hWpinv : W₀ * W₀.pinv = 1 := mul_pinv_eq_one_of_rank_eq_card hW
  have hle : maxSingularValue W₀.pinv ≤ (W₀ᵀ.minSingularValue)⁻¹ := by
    rw [maxSingularValue_eq_opNorm]
    refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hσ_pos.le) fun y ↦ ?_
    let z : EuclideanSpace ℝ p := (W₀ * W₀ᵀ)⁻¹.toEuclideanLin y
    have hu_eq : W₀.pinv.toEuclideanLin y = (W₀ᵀ).toEuclideanLin z := by
      apply WithLp.ofLp_injective 2
      change W₀.pinv *ᵥ y.ofLp = W₀ᵀ *ᵥ ((W₀ * W₀ᵀ)⁻¹ *ᵥ y.ofLp)
      rw [mulVec_mulVec, ← hpinv]
    have hWu : W₀.toEuclideanLin (W₀.pinv.toEuclideanLin y) = y := by
      apply WithLp.ofLp_injective 2
      change W₀ *ᵥ (W₀.pinv *ᵥ y.ofLp) = y.ofLp
      rw [mulVec_mulVec, hWpinv, one_mulVec]
    have hinner : ‖W₀.pinv.toEuclideanLin y‖ ^ 2 ≤ ‖z‖ * ‖y‖ := by
      have hadj : ⟪(W₀ᵀ).toEuclideanLin z, W₀.pinv.toEuclideanLin y⟫_ℝ =
          ⟪z, W₀.toEuclideanLin (W₀.pinv.toEuclideanLin y)⟫_ℝ := by
        simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, toEuclideanLin,
          toLpLin_apply]
        change (W₀.pinv *ᵥ y.ofLp) ⬝ᵥ (W₀ᵀ *ᵥ z.ofLp) = (W₀ *ᵥ (W₀.pinv *ᵥ y.ofLp)) ⬝ᵥ z.ofLp
        rw [dotProduct_mulVec, vecMul_transpose]
      calc ‖W₀.pinv.toEuclideanLin y‖ ^ 2
          = ⟪W₀.pinv.toEuclideanLin y, W₀.pinv.toEuclideanLin y⟫_ℝ :=
            (real_inner_self_eq_norm_sq _).symm
        _ = ⟪(W₀ᵀ).toEuclideanLin z, W₀.pinv.toEuclideanLin y⟫_ℝ := by rw [hu_eq]
        _ = ⟪z, W₀.toEuclideanLin (W₀.pinv.toEuclideanLin y)⟫_ℝ := hadj
        _ = ⟪z, y⟫_ℝ := by rw [hWu]
        _ ≤ ‖z‖ * ‖y‖ := real_inner_le_norm z y
    have hmin : (W₀ᵀ).minSingularValue * ‖z‖ ≤ ‖W₀.pinv.toEuclideanLin y‖ :=
      hu_eq ▸ minSingularValue_mul_norm_le W₀ᵀ z
    exact norm_le_inv_mul_of_sq_le hσ_pos (norm_nonneg _) (norm_nonneg _) hinner hmin
  have hge : (W₀ᵀ.minSingularValue)⁻¹ ≤ maxSingularValue W₀.pinv := by
    have hfinrank : Module.finrank ℝ (EuclideanSpace ℝ p) = Fintype.card p := finrank_euclideanSpace
    let idx : Fin (Module.finrank ℝ (EuclideanSpace ℝ p)) :=
      ⟨Fintype.card p - 1, by rw [hfinrank]; exact Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
    let z : EuclideanSpace ℝ p := (W₀ᵀ).toEuclideanLin.rightSingularBasis idx
    have hz_norm : ‖z‖ = 1 := (W₀ᵀ).toEuclideanLin.rightSingularBasis.norm_eq_one idx
    have hsing : (W₀ᵀ).toEuclideanLin.singularValues (idx : ℕ) = (W₀ᵀ).minSingularValue := by
      rw [minSingularValue_def]
    have hWtz_norm : ‖(W₀ᵀ).toEuclideanLin z‖ = (W₀ᵀ).minSingularValue := by
      rw [LinearMap.norm_apply_rightSingularBasis, hsing]
    have heig : (LinearMap.adjoint (W₀ᵀ).toEuclideanLin ∘ₗ (W₀ᵀ).toEuclideanLin) z =
        ((W₀ᵀ).minSingularValue ^ 2) • z := by
      have h := (W₀ᵀ).toEuclideanLin.adjoint_comp_self_rightSingularBasis idx
      rw [RCLike.ofReal_real_eq_id, id_eq, hsing] at h
      exact h
    have hGz : (W₀ * W₀ᵀ).toEuclideanLin z = ((W₀ᵀ).minSingularValue ^ 2) • z := by
      have hcomp : (W₀ * W₀ᵀ).toEuclideanLin =
          LinearMap.adjoint (W₀ᵀ).toEuclideanLin ∘ₗ (W₀ᵀ).toEuclideanLin := by
        ext x i
        have hmul : (W₀ * W₀ᵀ).toEuclideanLin x =
            ((W₀ᵀ)ᴴ).toEuclideanLin ((W₀ᵀ).toEuclideanLin x) := by
          apply WithLp.ofLp_injective 2
          simp [Matrix.mulVec_mulVec]
        rw [hmul, toEuclideanLin_conjTranspose_eq_adjoint]
        rfl
      rw [hcomp, heig]
    have hpinvG : W₀.pinv * (W₀ * W₀ᵀ) = W₀ᵀ := by
      rw [hpinv, Matrix.mul_assoc, nonsing_inv_mul _ hG_det, Matrix.mul_one]
    have happ : W₀.pinv.toEuclideanLin ((W₀ * W₀ᵀ).toEuclideanLin z) = (W₀ᵀ).toEuclideanLin z := by
      apply WithLp.ofLp_injective 2
      change W₀.pinv *ᵥ ((W₀ * W₀ᵀ) *ᵥ z.ofLp) = W₀ᵀ *ᵥ z.ofLp
      rw [mulVec_mulVec, hpinvG]
    have hbound := norm_toEuclideanLin_le_maxSingularValue W₀.pinv ((W₀ * W₀ᵀ).toEuclideanLin z)
    rw [happ, hWtz_norm, hGz, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (sq_nonneg (W₀ᵀ).minSingularValue), hz_norm, mul_one] at hbound
    exact inv_le_of_le_mul_sq hσ_pos hbound
  exact le_antisymm hle hge

end RowMinSingularAndPinvNorm

/-! ### 4. Symmetric spectral bounds, block-matrix norms, PD trace bounds, and norm equivalence -/

section SymmSpectralAndBlockNorm

/-- For any real symmetric matrix `H : Matrix n n ℝ`, `maxSingularValue H • 1 - H` is positive
semidefinite. -/
theorem maxSingularValue_smul_one_sub_posSemidef_of_isSymm {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℝ} (hH : H.IsSymm) :
    (maxSingularValue H • (1 : Matrix n n ℝ) - H).PosSemidef := by
  have hHh : H.IsHermitian := isHermitian_iff_isSymm.mpr hH
  refine PosSemidef.of_dotProduct_mulVec_nonneg
    ((isHermitian_one.smul (star_trivial _)).sub hHh) fun x ↦ ?_
  let v : EuclideanSpace ℝ n := WithLp.toLp 2 x
  have hinner : star x ⬝ᵥ ((maxSingularValue H • (1 : Matrix n n ℝ) - H) *ᵥ x) =
      maxSingularValue H * ‖v‖ ^ 2 - ⟪v, H.toEuclideanLin v⟫_ℝ := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul, star_trivial, ← real_inner_self_eq_norm_sq, EuclideanSpace.inner_toLp_toLp]
    simp only [dotProduct, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      toEuclideanLin, toLpLin_apply]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [hinner, sub_nonneg]
  simpa [mul_assoc, sq] using inner_toEuclideanLin_le_maxSingularValue H v v

/-- If `H : Matrix n n ℝ` is symmetric and `maxSingularValue H ≤ α`, then `α • 1 - H` is positive
semidefinite. -/
theorem smul_one_sub_posSemidef_of_maxSingularValue_le {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℝ} {α : ℝ} (hH : H.IsSymm) (hα : maxSingularValue H ≤ α) :
    (α • (1 : Matrix n n ℝ) - H).PosSemidef := by
  have hdiff : 0 ≤ α - maxSingularValue H := sub_nonneg.mpr hα
  have hcomb : α • (1 : Matrix n n ℝ) - H =
      (α - maxSingularValue H) • (1 : Matrix n n ℝ) +
        (maxSingularValue H • (1 : Matrix n n ℝ) - H) := by
    rw [sub_smul]
    abel
  rw [hcomb]
  exact (PosSemidef.one.smul hdiff).add (maxSingularValue_smul_one_sub_posSemidef_of_isSymm hH)

/-- Spectral norm bound for row-stacked block matrices:
`maxSingularValue (fromRows A B) ≤ Real.sqrt (maxSingularValue A ^ 2 + maxSingularValue B ^ 2)`. -/
theorem maxSingularValue_fromRows_le {m₁ m₂ n : Type*} [Fintype m₁] [Fintype m₂] [Fintype n]
    [DecidableEq n] (A : Matrix m₁ n ℝ) (B : Matrix m₂ n ℝ) :
    maxSingularValue (fromRows A B) ≤
      Real.sqrt (maxSingularValue A ^ 2 + maxSingularValue B ^ 2) := by
  rw [maxSingularValue_eq_opNorm]
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun v ↦ ?_
  have hnorm_sq : ‖(fromRows A B).toEuclideanLin v‖ ^ 2 =
      ‖A.toEuclideanLin v‖ ^ 2 + ‖B.toEuclideanLin v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fintype.sum_sum_type]
    simp [toEuclideanLin, toLpLin_apply, Real.norm_eq_abs]
  have hA : ‖A.toEuclideanLin v‖ ≤ maxSingularValue A * ‖v‖ :=
    norm_toEuclideanLin_le_maxSingularValue A v
  have hB : ‖B.toEuclideanLin v‖ ≤ maxSingularValue B * ‖v‖ :=
    norm_toEuclideanLin_le_maxSingularValue B v
  have hbound_sq : ‖(fromRows A B).toEuclideanLin v‖ ^ 2 ≤
      (Real.sqrt (maxSingularValue A ^ 2 + maxSingularValue B ^ 2) * ‖v‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _)), hnorm_sq]
    have hAsq : ‖A.toEuclideanLin v‖ ^ 2 ≤ (maxSingularValue A * ‖v‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hA 2
    have hBsq : ‖B.toEuclideanLin v‖ ^ 2 ≤ (maxSingularValue B * ‖v‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hB 2
    linarith [show (maxSingularValue A * ‖v‖) ^ 2 + (maxSingularValue B * ‖v‖) ^ 2 =
      (maxSingularValue A ^ 2 + maxSingularValue B ^ 2) * ‖v‖ ^ 2 by ring]
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg v))).mp hbound_sq

/-- Spectral norm bound for column-stacked block matrices:
`maxSingularValue (fromCols A B) ≤ Real.sqrt (maxSingularValue A ^ 2 + maxSingularValue B ^ 2)`. -/
theorem maxSingularValue_fromCols_le {m n₁ n₂ : Type*} [Fintype m] [Fintype n₁] [Fintype n₂]
    [DecidableEq n₁] [DecidableEq n₂] (A : Matrix m n₁ ℝ) (B : Matrix m n₂ ℝ) :
    maxSingularValue (fromCols A B) ≤
      Real.sqrt (maxSingularValue A ^ 2 + maxSingularValue B ^ 2) := by
  classical
  rw [← maxSingularValue_transpose (fromCols A B), transpose_fromCols,
    ← maxSingularValue_transpose A, ← maxSingularValue_transpose B]
  exact maxSingularValue_fromRows_le Aᵀ Bᵀ

/-- Submultiplicativity of the spectral norm `maxSingularValue`:
`maxSingularValue (A * B) ≤ maxSingularValue A * maxSingularValue B`. -/
theorem maxSingularValue_mul_le {m k n : Type*} [Fintype m] [Fintype k] [Fintype n]
    [DecidableEq k] [DecidableEq n] (A : Matrix m k ℝ) (B : Matrix k n ℝ) :
    maxSingularValue (A * B) ≤ maxSingularValue A * maxSingularValue B := by
  rw [maxSingularValue_eq_opNorm, maxSingularValue_eq_opNorm, maxSingularValue_eq_opNorm]
  have hcomp : LinearMap.toContinuousLinearMap (A * B).toEuclideanLin =
      (LinearMap.toContinuousLinearMap A.toEuclideanLin).comp
        (LinearMap.toContinuousLinearMap B.toEuclideanLin) := by
    ext v i
    simp [toEuclideanLin, toLpLin_apply, Matrix.mulVec_mulVec]
  rw [hcomp]
  exact ContinuousLinearMap.opNorm_comp_le _ _

/-- Triangle inequality for the spectral norm `maxSingularValue`:
`maxSingularValue (A + B) ≤ maxSingularValue A + maxSingularValue B`. -/
theorem maxSingularValue_add_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A B : Matrix m n ℝ) :
    maxSingularValue (A + B) ≤ maxSingularValue A + maxSingularValue B := by
  rw [maxSingularValue_eq_opNorm, maxSingularValue_eq_opNorm, maxSingularValue_eq_opNorm]
  have hadd : LinearMap.toContinuousLinearMap (A + B).toEuclideanLin =
      LinearMap.toContinuousLinearMap A.toEuclideanLin +
        LinearMap.toContinuousLinearMap B.toEuclideanLin := by
    ext v i
    simp [toEuclideanLin, toLpLin_apply]
  rw [hadd]
  exact norm_add_le _ _

/-- Negation invariance of the spectral norm `maxSingularValue`. -/
theorem maxSingularValue_neg {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) : maxSingularValue (-A) = maxSingularValue A := by
  simpa using maxSingularValue_smul (-1) A

end SymmSpectralAndBlockNorm

section PosDefTraceBounds

/-- The smallest sorted eigenvalue of a positive-definite real matrix on a nonempty finite index
type is strictly positive. -/
theorem PosDef.eigenvalues₀_last_pos {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {Q : Matrix n n ℝ} (hQ : Q.PosDef) :
    0 < hQ.isHermitian.eigenvalues₀
      ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ :=
  hQ.isHermitian.posDef_iff_eigenvalues₀_pos.mp hQ _

/-- For a positive-definite real matrix `Q` on a nonempty finite index type,
`Q - λ_min(Q) • 1` is positive semidefinite. -/
theorem PosDef.eigenvalues₀_last_smul_one_le {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {Q : Matrix n n ℝ} (hQ : Q.PosDef) :
    (Q - hQ.isHermitian.eigenvalues₀
      ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ •
        (1 : Matrix n n ℝ)).PosSemidef := by
  let lam := hQ.isHermitian.eigenvalues₀
    ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  refine PosSemidef.of_dotProduct_mulVec_nonneg
    (hQ.isHermitian.sub (isHermitian_one.smul (star_trivial _))) fun x ↦ ?_
  let v : EuclideanSpace ℝ n := WithLp.toLp 2 x
  have hinner : star x ⬝ᵥ ((Q - lam • (1 : Matrix n n ℝ)) *ᵥ x) =
      ⟪v, Q.toEuclideanLin v⟫_ℝ - lam * ‖v‖ ^ 2 := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul, star_trivial, ← real_inner_self_eq_norm_sq, EuclideanSpace.inner_toLp_toLp]
    simp only [dotProduct, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      toEuclideanLin, toLpLin_apply]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [hinner, sub_nonneg]
  exact hQ.isHermitian.eigenvalues₀_last_mul_norm_sq_le_inner_toEuclideanLin v

/-- For a positive-definite real matrix `Q` and a positive-semidefinite matrix `P` on a nonempty
finite index type, `λ_min(Q) * P.trace ≤ (Q * P).trace`. -/
theorem PosDef.eigenvalues₀_last_mul_trace_le_trace_mul {n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] {Q P : Matrix n n ℝ} (hQ : Q.PosDef) (hP : P.PosSemidef) :
    hQ.isHermitian.eigenvalues₀
        ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ * P.trace ≤
      (Q * P).trace := by
  have hnonneg : 0 ≤
      ((Q - hQ.isHermitian.eigenvalues₀
        ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ •
          (1 : Matrix n n ℝ)) * P).trace :=
    (PosDef.eigenvalues₀_last_smul_one_le hQ).trace_mul_nonneg hP
  rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, trace_sub, trace_smul, smul_eq_mul]
    at hnonneg
  linarith

/-- If `(P - 1).PosSemidef` and `M.PosSemidef`, then `M.trace ≤ (M * P).trace`. -/
theorem trace_mul_le_trace_mul_of_one_sub {n : Type*} [Fintype n] [DecidableEq n]
    {P M : Matrix n n ℝ} (hP : (P - 1).PosSemidef) (hM : M.PosSemidef) :
    M.trace ≤ (M * P).trace := by
  have hnonneg : 0 ≤ (M * (P - 1)).trace := hM.trace_mul_nonneg hP
  rw [Matrix.mul_sub, Matrix.mul_one, trace_sub] at hnonneg
  linarith

end PosDefTraceBounds

section SeminormEquivalence

private lemma eq_sum_smul_single {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] (M : Matrix m n ℝ) :
    M = ∑ i : m, ∑ j : n, M i j • Matrix.single i j (1 : ℝ) := by
  ext a b
  rw [Matrix.sum_apply, Finset.sum_eq_single a]
  · rw [Matrix.sum_apply, Finset.sum_eq_single b]
    · simp
    · intro j _ hj; simp [hj]
    · intro hb; exact False.elim (hb (Finset.mem_univ b))
  · intro i _ hi
    rw [Matrix.sum_apply]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    simp [hi]
  · intro ha; exact False.elim (ha (Finset.mem_univ a))

private lemma seminorm_sum_le {ι E : Type*} [AddCommGroup E] [Module ℝ E]
    (s : Finset ι) (N : Seminorm ℝ E) (f : ι → E) :
    N (∑ i ∈ s, f i) ≤ ∑ i ∈ s, N (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (map_add_le_add N _ _).trans (add_le_add le_rfl ih)

private lemma abs_apply_le_frobNorm {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℝ) (i : m) (j : n) : |M i j| ≤ frobNorm M := by
  have hsq : M i j ^ 2 ≤ frobNorm M ^ 2 := by
    rw [frobNorm_sq_eq_sum_sq]
    have hrow : M i j ^ 2 ≤ ∑ j' : n, M i j' ^ 2 :=
      Finset.single_le_sum (fun j' _ ↦ sq_nonneg (M i j')) (Finset.mem_univ j)
    exact hrow.trans (Finset.single_le_sum (fun i' _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (Finset.mem_univ i))
  rw [← Real.sqrt_sq_eq_abs]
  calc Real.sqrt (M i j ^ 2) ≤ Real.sqrt (frobNorm M ^ 2) := Real.sqrt_le_sqrt hsq
    _ = frobNorm M := Real.sqrt_sq (frobNorm_nonneg M)

/-- Every real seminorm `N` on finite matrices `Matrix m n ℝ` is bounded above by a positive
multiple of `PaperLib.Matrix.frobNorm`. -/
theorem exists_seminorm_le_mul_frobNorm {m n : Type*} [Fintype m] [Fintype n]
    (N : Seminorm ℝ (Matrix m n ℝ)) :
    ∃ C > 0, ∀ M : Matrix m n ℝ, N M ≤ C * frobNorm M := by
  classical
  let C : ℝ := (∑ i : m, ∑ j : n, N (Matrix.single i j (1 : ℝ))) + 1
  have hsum_nn : 0 ≤ ∑ i : m, ∑ j : n, N (Matrix.single i j (1 : ℝ)) :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ apply_nonneg N _
  have hC_pos : 0 < C := by linarith
  refine ⟨C, hC_pos, fun M ↦ ?_⟩
  have hM : M = ∑ i : m, ∑ j : n, M i j • Matrix.single i j (1 : ℝ) := eq_sum_smul_single M
  calc N M
      = N (∑ i : m, ∑ j : n, M i j • Matrix.single i j (1 : ℝ)) := by conv_lhs => rw [hM]
    _ ≤ ∑ i : m, N (∑ j : n, M i j • Matrix.single i j (1 : ℝ)) :=
        seminorm_sum_le Finset.univ N _
    _ ≤ ∑ i : m, ∑ j : n, N (M i j • Matrix.single i j (1 : ℝ)) :=
        Finset.sum_le_sum fun i _ ↦ seminorm_sum_le Finset.univ N _
    _ = ∑ i : m, ∑ j : n, |M i j| * N (Matrix.single i j (1 : ℝ)) := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_smul_eq_mul, Real.norm_eq_abs]
    _ ≤ ∑ i : m, ∑ j : n, frobNorm M * N (Matrix.single i j (1 : ℝ)) :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_right (abs_apply_le_frobNorm M i j) (apply_nonneg N _)
    _ = (∑ i : m, ∑ j : n, N (Matrix.single i j (1 : ℝ))) * frobNorm M := by
        simp_rw [← Finset.mul_sum, mul_comm (frobNorm M)]
    _ ≤ C * frobNorm M := mul_le_mul_of_nonneg_right (by linarith) (frobNorm_nonneg M)

/-- **Finite-dimensional matrix norm equivalence**: every definite seminorm `N` on `Matrix m n ℝ`
dominates a positive multiple of `PaperLib.Matrix.frobNorm`, i.e.
`∃ c > 0, ∀ M, frobNorm M ≤ c * N M`. -/
theorem exists_frobNorm_le_mul_seminorm {m n : Type*} [Fintype m] [Fintype n]
    (N : Seminorm ℝ (Matrix m n ℝ)) (hdef : ∀ M, N M = 0 → M = 0) :
    ∃ c > 0, ∀ M : Matrix m n ℝ, frobNorm M ≤ c * N M := by
  classical
  by_cases hm : Nonempty m
  · by_cases hn : Nonempty n
    · open scoped Matrix.Norms.Frobenius in
      obtain ⟨C, hC_pos, hC⟩ := exists_seminorm_le_mul_frobNorm N
      have hcont : Continuous (N : Matrix m n ℝ → ℝ) := by
        refine Metric.continuous_iff.mpr fun A ε hε ↦ ⟨ε / C, div_pos hε hC_pos, fun {B} hdist ↦ ?_⟩
        have htri1 : N B - N A ≤ N (B - A) := by
          have h := map_add_le_add N (B - A) A
          rw [sub_add_cancel] at h
          linarith
        have htri2 : N A - N B ≤ N (B - A) := by
          have h := map_add_le_add N (-(B - A)) B
          rw [map_neg_eq_map, neg_sub, sub_add_cancel] at h
          linarith
        have habs : |N B - N A| ≤ C * frobNorm (B - A) :=
          (abs_sub_le_iff.mpr ⟨htri1, htri2⟩).trans (hC (B - A))
        rw [Real.dist_eq]
        calc |N B - N A| ≤ C * frobNorm (B - A) := habs
          _ = C * dist B A := by rw [dist_eq_norm, frobNorm_eq_frobenius_norm]
          _ < C * (ε / C) := mul_lt_mul_of_pos_left hdist hC_pos
          _ = ε := mul_div_cancel₀ ε hC_pos.ne'
      obtain ⟨i₀⟩ := hm
      obtain ⟨j₀⟩ := hn
      let E₀ : Matrix m n ℝ := Matrix.single i₀ j₀ (1 : ℝ)
      have hE₀_frob : frobNorm E₀ = 1 := by
        have hsum : ∑ i : m, ∑ j : n, (E₀ i j) ^ 2 = 1 := by
          rw [Finset.sum_eq_single i₀]
          · rw [Finset.sum_eq_single j₀]
            · simp [E₀]
            · intro j _ hj; simp [E₀, hj.symm]
            · intro hj; exact False.elim (hj (Finset.mem_univ j₀))
          · intro i _ hi
            refine Finset.sum_eq_zero fun j _ ↦ ?_
            simp [E₀, hi.symm]
          · intro hi; exact False.elim (hi (Finset.mem_univ i₀))
        rw [frobNorm_def, hsum, Real.sqrt_one]
      have hne : (Metric.sphere (0 : Matrix m n ℝ) 1).Nonempty := by
        refine ⟨E₀, ?_⟩
        rw [Metric.mem_sphere, dist_zero_right, ← frobNorm_eq_frobenius_norm, hE₀_frob]
      obtain ⟨U₀, hU₀_mem, hmin⟩ :=
        (isCompact_sphere (0 : Matrix m n ℝ) 1).exists_isMinOn hne hcont.continuousOn
      have hU₀_frob : frobNorm U₀ = 1 := by
        simpa [Metric.mem_sphere, dist_zero_right, frobNorm_eq_frobenius_norm] using hU₀_mem
      have hU₀_ne : U₀ ≠ 0 := fun h ↦ by simp [h] at hU₀_frob
      have hNU₀_pos : 0 < N U₀ :=
        lt_of_le_of_ne (apply_nonneg N U₀) fun h ↦ hU₀_ne (hdef U₀ h.symm)
      refine ⟨(N U₀)⁻¹, inv_pos.mpr hNU₀_pos, fun M ↦ ?_⟩
      by_cases hM : M = 0
      · subst hM; simp
      · have hMfrob_pos : 0 < frobNorm M := (frobNorm_pos_iff M).mpr hM
        have hscaled_mem : (frobNorm M)⁻¹ • M ∈ Metric.sphere (0 : Matrix m n ℝ) 1 := by
          rw [Metric.mem_sphere, dist_zero_right, ← frobNorm_eq_frobenius_norm, frobNorm_smul,
            abs_of_pos (inv_pos.mpr hMfrob_pos), inv_mul_cancel₀ hMfrob_pos.ne']
        have hle : N U₀ ≤ N ((frobNorm M)⁻¹ • M) := hmin hscaled_mem
        rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hMfrob_pos)] at hle
        have hmul : N U₀ * frobNorm M ≤ N M := by
          calc N U₀ * frobNorm M ≤ ((frobNorm M)⁻¹ * N M) * frobNorm M :=
                mul_le_mul_of_nonneg_right hle hMfrob_pos.le
            _ = N M := by field_simp [hMfrob_pos.ne']
        exact (le_inv_mul_iff₀ hNU₀_pos).mpr (by simpa [mul_comm] using hmul)
    · have : IsEmpty n := not_nonempty_iff.mp hn
      refine ⟨1, zero_lt_one, fun M ↦ ?_⟩
      have hM0 : M = 0 := by ext i j; exact isEmptyElim j
      simp [hM0]
  · have : IsEmpty m := not_nonempty_iff.mp hm
    refine ⟨1, zero_lt_one, fun M ↦ ?_⟩
    have hM0 : M = 0 := by ext i j; exact isEmptyElim i
    simp [hM0]

end SeminormEquivalence

/-! ### 5. Non-vacuity and sharpness witnesses on `Fin 2` -/

section Witnesses

/-- **Concrete full-row-rank `1 × 2` spectral & pseudoinverse witness**: for
`W = Matrix.of ![![3, 4]]`, `W.rank = 1`, `W * W.pinv = 1`, `Wᵀ.minSingularValue = 5`,
`maxSingularValue W.pinv = 1 / 5`, `pinvNullProj W ≠ 0`, and `pinvNullProj W * W.pinv = 0`. -/
private theorem pinv_spectral_fin_one_two_witness :
    let W : Matrix (Fin 1) (Fin 2) ℝ := _root_.Matrix.of ![![3, 4]]
    W.rank = 1 ∧
      W * W.pinv = 1 ∧
      Wᵀ.minSingularValue = 5 ∧
      maxSingularValue W.pinv = 1 / 5 ∧
      pinvNullProj W ≠ 0 ∧
      pinvNullProj W * W.pinv = 0 := by
  intro W
  have hWWt : W * Wᵀ = _root_.Matrix.of ![![(25 : ℝ)]] := by
    ext i j
    fin_cases i; fin_cases j
    simp [W, _root_.Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  have hWrank : W.rank = 1 := by
    change W.rank = Fintype.card (Fin 1)
    rw [← isUnit_self_mul_conjTranspose_iff_rank_eq_card, conjTranspose_eq_transpose_of_trivial,
      hWWt, isUnit_iff_isUnit_det]
    simp [_root_.Matrix.det_unique]
  have hWWpinv : W * W.pinv = 1 := mul_pinv_eq_one_of_rank_eq_card hWrank
  have hWWt_inv : (W * Wᵀ)⁻¹ = _root_.Matrix.of ![![(1 / 25 : ℝ)]] := by
    rw [hWWt]
    refine inv_eq_right_inv ?_
    ext i j; fin_cases i; fin_cases j
    simp [_root_.Matrix.mul_apply]
  have hWpinv : W.pinv = _root_.Matrix.of ![![(3 / 25 : ℝ)], ![(4 / 25 : ℝ)]] := by
    have hvec : Function.Injective W.vecMul := (rank_eq_card_iff_vecMul_injective W).mp hWrank
    rw [pinv_eq_of_vecMul_injective hvec, conjTranspose_eq_transpose_of_trivial, hWWt_inv]
    ext i j; fin_cases i <;> fin_cases j <;> simp [W, _root_.Matrix.mul_apply] <;> norm_num
  have hnull_ne : pinvNullProj W ≠ 0 := by
    intro h0
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h0
    rw [pinvNullProj_def, hWpinv] at h00
    simp [W] at h00
    norm_num at h00
  have hmin : Wᵀ.minSingularValue = 5 := by
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    have he₀ : ‖e₀‖ = 1 := by simp [e₀]
    have hE : Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1 := by
      rw [finrank_euclideanSpace, Fintype.card_fin]
    have hsing := (Wᵀ).toEuclideanLin.singularValues_eq_single_of_finrank_eq_one hE he₀
    have hval : (Wᵀ).minSingularValue = ‖(Wᵀ).toEuclideanLin e₀‖ := by
      rw [minSingularValue_def, Fintype.card_fin, Nat.sub_self, hsing, Finsupp.single_eq_same]
    have hnorm : ‖(Wᵀ).toEuclideanLin e₀‖ = 5 := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
      have hsq : ‖((Wᵀ).toEuclideanLin e₀).ofLp 0‖ ^ 2 +
          ‖((Wᵀ).toEuclideanLin e₀).ofLp 1‖ ^ 2 = 25 := by
        simp [W, e₀, toEuclideanLin, toLpLin_apply]
        norm_num
      rw [hsq, show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    exact hval.trans hnorm
  have hmax : maxSingularValue W.pinv = 1 / 5 := by
    rw [maxSingularValue_pinv_eq_inv_minSingularValue_transpose hWrank, hmin]
    norm_num
  exact ⟨hWrank, hWWpinv, hmin, hmax, hnull_ne, pinvNullProj_mul_pinv W⟩

/-- **Rank-deficient sharpness witness on `Fin 2`**: for
`A = Matrix.of ![![1, 0], ![0, 0]]`, `X₁ = 1`, and `M = 1`, we have
`A.rank < Fintype.card (Fin 2)`, `M` attains the minimum OLS Frobenius residual
`frobNorm (X₁ - M * A)` with `frobNorm (X₁ - M * A) = frobNorm (X₁ - X₁ * A.pinv * A)`, yet
`M ≠ X₁ * A.pinv` and `A * A.pinv ≠ 1`, demonstrating necessity of the full-rank hypothesis for OLS
uniqueness. -/
private theorem pinv_ols_rank_deficient_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := _root_.Matrix.of ![![1, 0], ![0, 0]]
    let X₁ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let M : Matrix (Fin 2) (Fin 2) ℝ := 1
    A.rank < Fintype.card (Fin 2) ∧
      IsMinOn (fun M' ↦ frobNorm (X₁ - M' * A)) Set.univ M ∧
      frobNorm (X₁ - M * A) = frobNorm (X₁ - X₁ * A.pinv * A) ∧
      M ≠ X₁ * A.pinv ∧
      A * A.pinv ≠ 1 := by
  intro A X₁ M
  have hApinv : A.pinv = A := pinv_fin_two_proj
  have hArank : A.rank < Fintype.card (Fin 2) := by
    have hfact : A = _root_.Matrix.of ![![(1 : ℝ)], ![0]] * _root_.Matrix.of ![![(1 : ℝ), 0]] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [A, _root_.Matrix.mul_apply]
    have hle : A.rank ≤ 1 := by
      rw [hfact]
      exact (rank_mul_le_left _ _).trans
        (by simpa using (_root_.Matrix.of ![![(1 : ℝ)], ![0]]).rank_le_card_width)
    simpa [Fintype.card_fin] using Nat.lt_succ_of_le hle
  have heq_mat : X₁ - M * A = X₁ - X₁ * A.pinv * A := by
    rw [hApinv]
    have hAA : A * A = A := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [A, _root_.Matrix.mul_apply, Fin.sum_univ_two]
    simp [X₁, M, hAA]
  have heq_norm : frobNorm (X₁ - M * A) = frobNorm (X₁ - X₁ * A.pinv * A) := by rw [heq_mat]
  have hmin : IsMinOn (fun M' ↦ frobNorm (X₁ - M' * A)) Set.univ M := fun M' _ ↦ by
    change frobNorm (X₁ - M * A) ≤ frobNorm (X₁ - M' * A)
    rw [heq_norm]
    exact frobNorm_le_frobNorm_sub_mul A X₁ M'
  have hM_ne : M ≠ X₁ * A.pinv := by
    intro h
    have h11 := congrArg (fun B : Matrix (Fin 2) (Fin 2) ℝ ↦ B 1 1) h
    rw [hApinv] at h11
    simp [M, X₁, A] at h11
  have hAApinv_ne : A * A.pinv ≠ 1 := by
    intro h
    have h11 := congrArg (fun B : Matrix (Fin 2) (Fin 2) ℝ ↦ B 1 1) h
    rw [hApinv] at h11
    simp [A, _root_.Matrix.mul_apply, Fin.sum_univ_two] at h11
  exact ⟨hArank, hmin, heq_norm, hM_ne, hAApinv_ne⟩

end Witnesses

end PaperLib.Matrix
