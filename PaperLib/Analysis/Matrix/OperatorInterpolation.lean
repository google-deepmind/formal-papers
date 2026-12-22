module

public import Mathlib.Analysis.Matrix.Order

import PaperLib.Analysis.InnerProductSpace.DouglasFactorization
import PaperLib.Analysis.Matrix.Cholesky
import TauCeti.Analysis.Matrix.GramFactorization

/-!
# Bounded-Norm Matrix Interpolation and PSD Gram Lifting

This module develops finite-dimensional bounded-norm linear operator interpolation (the matrix
form of Douglas's factorization theorem, as used in Bousselmi–Hendrickx–Glineur's performance
estimation framework) together with rank-at-most-one positive semidefinite (PSD) Gram lifting and
trace-quadratic lifting operators.

Given matrices `P : Matrix d₁ ι 𝕜` and `Q : Matrix d₂ ι 𝕜` over an `RCLike` scalar field `𝕜`
($\mathbb{R}$ or $\mathbb{C}$) and a real bound `L : ℝ`, the predicate
`Matrix.IsNormBoundedInterpolable L P Q` asserts the existence of a linear operator
`M : Matrix d₂ d₁ 𝕜` with Euclidean `ℓ₂` operator norm `‖M‖ ≤ L` satisfying `M * P = Q`
(equivalently, mapping each column `P.col k` to `Q.col k`). For `0 ≤ L`, we prove via
`PaperLib.Analysis.InnerProductSpace.DouglasFactorization` that bounded-norm interpolation is
equivalent to pointwise Euclidean norm domination
`∀ v : EuclideanSpace 𝕜 ι, ‖Q.toEuclideanLin v‖ ≤ L * ‖P.toEuclideanLin v‖` and to the
positive semidefinite Gram matrix inequality
`(((L ^ 2 : ℝ) : 𝕜) • (Pᴴ * P) - Qᴴ * Q).PosSemidef` (and its real transpose specialization).

In the second part, we specialize `TauCeti.Analysis.Matrix.GramFactorization` to rank at most `1`
to characterize `Z.PosSemidef ∧ Z.rank ≤ 1` by outer-product factorizations
`Z = Matrix.vecMulVec z (star z)` (over `𝕜`) and `Z = Matrix.vecMulVec z z` (over `ℝ`). We
establish trace-quadratic identities for products with `Matrix.vecMulVec`, define the linear
Gram-lifting operator `Matrix.gramLift H W Z` with entries `((H j)ᵀ * W * H i * Z).trace` and its
bundled linear map `Matrix.gramLiftLinearMap`, prove its symmetry, rank-one Gram evaluation, and
PSD preservation (`Matrix.posSemidef_gramLift`), and exhibit `Fin 2` non-vacuity and sharpness
witnesses.

## Main declarations

* `Matrix.IsNormBoundedInterpolable`, `Matrix.isNormBoundedInterpolable_def`,
  `Matrix.isNormBoundedInterpolable_iff`, `Matrix.isNormBoundedInterpolable_iff_forall_col`,
  `Matrix.isNormBoundedInterpolable_zero_right`, `Matrix.isNormBoundedInterpolable_mono`,
  `Matrix.not_isNormBoundedInterpolable_of_neg`: bounded-norm matrix interpolation predicate and
  basic API.
* `Matrix.isNormBoundedInterpolable_iff_forall_norm_le`,
  `Matrix.isNormBoundedInterpolable_iff_posSemidef`,
  `Matrix.isNormBoundedInterpolable_iff_posSemidef_real`: finite-dimensional Douglas
  interpolation equivalences with pointwise Euclidean norm domination and PSD Gram inequalities.
* `Matrix.posSemidef_and_rank_le_one_iff_exists_vecMulVec`,
  `Matrix.posSemidef_and_rank_le_one_iff_exists_vecMulVec_real`: rank-at-most-one PSD Gram
  characterization over `𝕜` and `ℝ`.
* `Matrix.trace_mul_vecMulVec`, `Matrix.trace_vecMulVec_mul`,
  `Matrix.trace_transpose_mul_mul_vecMulVec`, `Matrix.trace_transpose_mul_self_mul_vecMulVec`:
  trace-quadratic identities for outer-product matrices over a commutative semiring.
* `Matrix.gramLift`, `Matrix.gramLift_def`, `Matrix.gramLift_apply`, `Matrix.gramLift_zero`,
  `Matrix.gramLift_add`, `Matrix.gramLift_smul`, `Matrix.gramLift_sum`,
  `Matrix.gramLiftLinearMap`, `Matrix.gramLiftLinearMap_def`, `Matrix.gramLiftLinearMap_apply`,
  `Matrix.gramLift_apply_eq_swap`, `Matrix.isSymm_gramLift`, `Matrix.gramLift_vecMulVec`,
  `Matrix.gramLift_vecMulVec_of_isSymm`, `Matrix.gramLift_one_vecMulVec`,
  `Matrix.gramLift_transpose_mul_self_vecMulVec`, `Matrix.posSemidef_gramLift`: symmetric
  Gram-lifting linear operator, rank-one Gram evaluation, and real PSD preservation.
* `Matrix.isNormBoundedInterpolable_one_fin_two`,
  `Matrix.not_isNormBoundedInterpolable_one_fin_two`,
  `Matrix.posSemidef_and_not_isNormBoundedInterpolable_neg_one_fin_two`,
  `Matrix.posSemidef_and_rank_le_one_vecMulVec_fin_two`,
  `Matrix.posSemidef_and_not_rank_le_one_one_fin_two`: explicit `Fin 2` non-vacuity and
  hypothesis-sharpness witnesses.
-/

public section

open scoped ComplexOrder InnerProductSpace Matrix Matrix.Norms.L2Operator MatrixOrder

namespace Matrix

/-! ### Bounded-Norm Linear Operator Interpolation -/

section BoundedNormInterpolation

variable {d₁ d₂ ι : Type*} [Fintype d₁] [Fintype d₂] [DecidableEq d₁]

section RCLike

variable {𝕜 : Type*} [RCLike 𝕜]

/-- `Matrix.IsNormBoundedInterpolable L P Q` holds when there exists a linear operator
`M : Matrix d₂ d₁ 𝕜` with Euclidean `ℓ₂` operator norm `‖M‖ ≤ L` interpolating `M * P = Q`. -/
def IsNormBoundedInterpolable (L : ℝ) (P : Matrix d₁ ι 𝕜) (Q : Matrix d₂ ι 𝕜) : Prop :=
  ∃ M : Matrix d₂ d₁ 𝕜, ‖M‖ ≤ L ∧ M * P = Q

/-- Definitional unfolding of `Matrix.IsNormBoundedInterpolable`. -/
theorem isNormBoundedInterpolable_def (L : ℝ) (P : Matrix d₁ ι 𝕜) (Q : Matrix d₂ ι 𝕜) :
    IsNormBoundedInterpolable L P Q ↔ ∃ M : Matrix d₂ d₁ 𝕜, ‖M‖ ≤ L ∧ M * P = Q :=
  Iff.rfl

@[simp, grind =]
theorem isNormBoundedInterpolable_iff (L : ℝ) (P : Matrix d₁ ι 𝕜) (Q : Matrix d₂ ι 𝕜) :
    IsNormBoundedInterpolable L P Q ↔ ∃ M : Matrix d₂ d₁ 𝕜, ‖M‖ ≤ L ∧ M * P = Q :=
  Iff.rfl

/-- Columnwise characterization of bounded-norm interpolation: `M * P = Q` holds if and only if
`M *ᵥ P.col k = Q.col k` for every column index `k : ι`. -/
theorem isNormBoundedInterpolable_iff_forall_col (L : ℝ) (P : Matrix d₁ ι 𝕜)
    (Q : Matrix d₂ ι 𝕜) :
    IsNormBoundedInterpolable L P Q ↔
      ∃ M : Matrix d₂ d₁ 𝕜, ‖M‖ ≤ L ∧ ∀ k : ι, M *ᵥ P.col k = Q.col k := by
  refine exists_congr fun M ↦ and_congr_right fun _ ↦ ?_
  constructor
  · intro h k
    rw [← col_mul_eq_mulVec_col, h]
  · intro h
    ext i k
    have hk := congrFun (h k) i
    simpa only [← col_mul_eq_mulVec_col, col_apply] using hk

/-- For any nonnegative bound `L ≥ 0`, the zero target matrix is always interpolable by `0`. -/
theorem isNormBoundedInterpolable_zero_right {L : ℝ} (hL : 0 ≤ L) (P : Matrix d₁ ι 𝕜) :
    IsNormBoundedInterpolable L P (0 : Matrix d₂ ι 𝕜) :=
  ⟨0, by simpa using hL, Matrix.zero_mul P⟩

/-- Monotonicity of bounded-norm interpolation in the operator-norm bound `L`. -/
theorem isNormBoundedInterpolable_mono {L₁ L₂ : ℝ} (h : L₁ ≤ L₂) {P : Matrix d₁ ι 𝕜}
    {Q : Matrix d₂ ι 𝕜} (hP : IsNormBoundedInterpolable L₁ P Q) :
    IsNormBoundedInterpolable L₂ P Q :=
  let ⟨M, hM, hMP⟩ := hP
  ⟨M, hM.trans h, hMP⟩

/-- No matrices admit a bounded-norm interpolant with a strictly negative norm bound `L < 0`. -/
theorem not_isNormBoundedInterpolable_of_neg {L : ℝ} (hL : L < 0) (P : Matrix d₁ ι 𝕜)
    (Q : Matrix d₂ ι 𝕜) : ¬ IsNormBoundedInterpolable L P Q := by
  rintro ⟨M, hM, -⟩
  exact not_lt_of_ge ((norm_nonneg M).trans hM) hL

/-- For `0 ≤ L`, bounded-norm matrix interpolation `IsNormBoundedInterpolable L P Q` is equivalent
to pointwise Euclidean norm domination `‖Q.toEuclideanLin v‖ ≤ L * ‖P.toEuclideanLin v‖` for all
`v : EuclideanSpace 𝕜 ι`. -/
theorem isNormBoundedInterpolable_iff_forall_norm_le [Fintype ι] [DecidableEq ι]
    {L : ℝ} (hL : 0 ≤ L) (P : Matrix d₁ ι 𝕜) (Q : Matrix d₂ ι 𝕜) :
    IsNormBoundedInterpolable L P Q ↔
      ∀ v : EuclideanSpace 𝕜 ι, ‖Q.toEuclideanLin v‖ ≤ L * ‖P.toEuclideanLin v‖ := by
  let eP : EuclideanSpace 𝕜 ι →L[𝕜] EuclideanSpace 𝕜 d₁ :=
    (Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) P
  let eQ : EuclideanSpace 𝕜 ι →L[𝕜] EuclideanSpace 𝕜 d₂ :=
    (Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) Q
  let eM : Matrix d₂ d₁ 𝕜 ≃ₗ[𝕜] (EuclideanSpace 𝕜 d₁ →L[𝕜] EuclideanSpace 𝕜 d₂) :=
    Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap
  have hcomp : ∀ M : Matrix d₂ d₁ 𝕜, eM M ∘L eP = eQ ↔ M * P = Q := by
    intro M
    constructor
    · intro h
      apply Matrix.toEuclideanLin.injective
      refine LinearMap.ext fun v ↦ ?_
      have hv := DFunLike.congr_fun h v
      simpa only [ContinuousLinearMap.comp_apply, eM, eP, eQ, LinearEquiv.trans_apply,
        LinearMap.coe_toContinuousLinearMap', mul_toEuclideanLin_apply] using hv
    · intro h
      ext v
      simp only [ContinuousLinearMap.comp_apply, eM, eP, eQ, LinearEquiv.trans_apply,
        LinearMap.coe_toContinuousLinearMap', ← mul_toEuclideanLin_apply, h]
  have hdoug : (∀ v : EuclideanSpace 𝕜 ι, ‖eQ v‖ ≤ L * ‖eP v‖) ↔
      ∃ C : EuclideanSpace 𝕜 d₁ →L[𝕜] EuclideanSpace 𝕜 d₂, C ∘L eP = eQ ∧ ‖C‖ ≤ L :=
    ContinuousLinearMap.forall_norm_le_iff_exists_comp_eq eQ eP hL
  rw [show (∀ v : EuclideanSpace 𝕜 ι, ‖Q.toEuclideanLin v‖ ≤ L * ‖P.toEuclideanLin v‖) ↔
      (∀ v : EuclideanSpace 𝕜 ι, ‖eQ v‖ ≤ L * ‖eP v‖) from Iff.rfl, hdoug]
  constructor
  · rintro ⟨M, hM, hMP⟩
    exact ⟨eM M, (hcomp M).mpr hMP, by rwa [← l2_opNorm_def]⟩
  · rintro ⟨C, hC, hCnorm⟩
    refine ⟨eM.symm C, ?_, (hcomp (eM.symm C)).mp (by simpa using hC)⟩
    rw [l2_opNorm_def]
    exact (congrArg norm (eM.apply_symm_apply C)).trans_le hCnorm

/-- **Finite-Dimensional Bounded-Norm Operator Interpolation (Douglas's PSD Criterion).**
For `0 ≤ L` and matrices `P : Matrix d₁ ι 𝕜`, `Q : Matrix d₂ ι 𝕜` over an `RCLike` field `𝕜`,
there exists `M : Matrix d₂ d₁ 𝕜` with `‖M‖ ≤ L` and `M * P = Q` if and only if
`((L ^ 2 : ℝ) : 𝕜) • (Pᴴ * P) - Qᴴ * Q` is positive semidefinite. -/
theorem isNormBoundedInterpolable_iff_posSemidef [Finite ι]
    {L : ℝ} (hL : 0 ≤ L) (P : Matrix d₁ ι 𝕜) (Q : Matrix d₂ ι 𝕜) :
    IsNormBoundedInterpolable L P Q ↔
      (((L ^ 2 : ℝ) : 𝕜) • (Pᴴ * P) - Qᴴ * Q).PosSemidef := by
  classical
  have := Fintype.ofFinite ι
  rw [isNormBoundedInterpolable_iff_forall_norm_le hL]
  have hHerm : (((L ^ 2 : ℝ) : 𝕜) • (Pᴴ * P) - Qᴴ * Q).IsHermitian := by
    have hP : (((L ^ 2 : ℝ) : 𝕜) • (Pᴴ * P)).IsHermitian :=
      IsSelfAdjoint.smul (RCLike.conj_ofReal (L ^ 2)) (isHermitian_conjTranspose_mul_self P)
    exact hP.sub (isHermitian_conjTranspose_mul_self Q)
  rw [posSemidef_iff_dotProduct_mulVec, and_iff_right hHerm]
  have hquad : ∀ v : EuclideanSpace 𝕜 ι,
      star v.ofLp ⬝ᵥ ((((L ^ 2 : ℝ) : 𝕜) • (Pᴴ * P) - Qᴴ * Q) *ᵥ v.ofLp) =
        ((L ^ 2 * ‖P.toEuclideanLin v‖ ^ 2 - ‖Q.toEuclideanLin v‖ ^ 2 : ℝ) : 𝕜) := by
    intro v
    have hinner : star v.ofLp ⬝ᵥ ((((L ^ 2 : ℝ) : 𝕜) • (Pᴴ * P) - Qᴴ * Q) *ᵥ v.ofLp) =
        ⟪v, (((L ^ 2 : ℝ) : 𝕜) • (Pᴴ * P) - Qᴴ * Q).toEuclideanLin v⟫_𝕜 := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, dotProduct, mul_comm]
      rfl
    rw [hinner, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
      inner_sub_right, inner_smul_right,
      inner_conjTranspose_mul_self_toEuclideanLin P v,
      inner_conjTranspose_mul_self_toEuclideanLin Q v]
    push_cast
    rfl
  constructor
  · intro h x
    let v : EuclideanSpace 𝕜 ι := WithLp.toLp 2 x
    change 0 ≤ star v.ofLp ⬝ᵥ ((((L ^ 2 : ℝ) : 𝕜) • (Pᴴ * P) - Qᴴ * Q) *ᵥ v.ofLp)
    rw [hquad v, RCLike.ofReal_nonneg, sub_nonneg, ← mul_pow]
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hL (norm_nonneg _))).mpr (h v)
  · intro h v
    have hv := h v.ofLp
    rw [hquad v, RCLike.ofReal_nonneg, sub_nonneg, ← mul_pow] at hv
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hL (norm_nonneg _))).mp hv

end RCLike

/-- **Real Bounded-Norm Operator Interpolation.** For `0 ≤ L` and real matrices
`P : Matrix d₁ ι ℝ`, `Q : Matrix d₂ ι ℝ`, there exists `M : Matrix d₂ d₁ ℝ` with `‖M‖ ≤ L` and
`M * P = Q` if and only if `L ^ 2 • (Pᵀ * P) - Qᵀ * Q` is positive semidefinite. -/
theorem isNormBoundedInterpolable_iff_posSemidef_real [Finite ι]
    {L : ℝ} (hL : 0 ≤ L) (P : Matrix d₁ ι ℝ) (Q : Matrix d₂ ι ℝ) :
    IsNormBoundedInterpolable L P Q ↔ (L ^ 2 • (Pᵀ * P) - Qᵀ * Q).PosSemidef := by
  simpa only [conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id, id_eq] using
    isNormBoundedInterpolable_iff_posSemidef hL P Q

end BoundedNormInterpolation

/-! ### Rank-at-Most-One PSD Gram Lifting -/

section RankOnePosSemidef

/-- A square matrix `Z : Matrix n n 𝕜` over an `RCLike` field is positive semidefinite of rank at
most `1` if and only if it is an outer product `Z = vecMulVec z (star z)` for some `z : n → 𝕜`. -/
theorem posSemidef_and_rank_le_one_iff_exists_vecMulVec {𝕜 n : Type*} [RCLike 𝕜] [Finite n]
    {Z : Matrix n n 𝕜} :
    Z.PosSemidef ∧ Z.rank ≤ 1 ↔ ∃ z : n → 𝕜, Z = vecMulVec z (star z) := by
  have hgram : Z.PosSemidef ∧ Z.rank ≤ Fintype.card (Fin 1) ↔
      ∃ A : Matrix (Fin 1) n 𝕜, Z = Aᴴ * A :=
    posSemidef_and_rank_le_iff_eq_conjTranspose_mul_self
  rw [Fintype.card_fin] at hgram
  rw [hgram]
  constructor
  · rintro ⟨A, rfl⟩
    refine ⟨fun i ↦ star (A 0 i), ?_⟩
    ext i j
    simp [Matrix.mul_apply, vecMulVec_apply]
  · rintro ⟨z, rfl⟩
    refine ⟨Matrix.of fun _ j ↦ star (z j), ?_⟩
    ext i j
    simp [Matrix.mul_apply, vecMulVec_apply]

/-- Over `ℝ`, a square matrix `Z : Matrix n n ℝ` is positive semidefinite of rank at most `1` if
and only if `Z = vecMulVec z z` for some vector `z : n → ℝ`. -/
theorem posSemidef_and_rank_le_one_iff_exists_vecMulVec_real {n : Type*} [Finite n]
    {Z : Matrix n n ℝ} :
    Z.PosSemidef ∧ Z.rank ≤ 1 ↔ ∃ z : n → ℝ, Z = vecMulVec z z := by
  simpa only [star_trivial] using
    posSemidef_and_rank_le_one_iff_exists_vecMulVec (𝕜 := ℝ) (Z := Z)

end RankOnePosSemidef

/-! ### Trace-Quadratic Identities for Outer Products -/

section TraceVecMulVec

variable {R : Type*} [CommSemiring R]

/-- Trace-quadratic identity `(M * vecMulVec u v).trace = v ⬝ᵥ (M *ᵥ u)` over a commutative
semiring `R`. -/
theorem trace_mul_vecMulVec {n : Type*} [Fintype n]
    (M : Matrix n n R) (u v : n → R) :
    (M * vecMulVec u v).trace = v ⬝ᵥ (M *ᵥ u) := by
  rw [mul_vecMulVec, trace_vecMulVec, dotProduct_comm]

/-- Trace-quadratic identity `(vecMulVec u v * M).trace = v ⬝ᵥ (M *ᵥ u)` over a commutative
semiring `R`. -/
theorem trace_vecMulVec_mul {n : Type*} [Fintype n]
    (M : Matrix n n R) (u v : n → R) :
    (vecMulVec u v * M).trace = v ⬝ᵥ (M *ᵥ u) := by
  rw [trace_mul_comm, trace_mul_vecMulVec]

/-- Bilinear trace-quadratic identity
`((Bᵀ * W * A) * vecMulVec z z).trace = (B *ᵥ z) ⬝ᵥ (W *ᵥ (A *ᵥ z))`. -/
theorem trace_transpose_mul_mul_vecMulVec {p q n : Type*} [Fintype p] [Fintype q] [Fintype n]
    (A : Matrix p n R) (B : Matrix q n R) (W : Matrix q p R) (z : n → R) :
    ((Bᵀ * W * A) * vecMulVec z z).trace = (B *ᵥ z) ⬝ᵥ (W *ᵥ (A *ᵥ z)) := by
  rw [trace_mul_vecMulVec, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec,
    dotProduct_mulVec, vecMul_transpose]

/-- Squared-norm trace-quadratic identity
`((Aᵀ * A) * vecMulVec z z).trace = (A *ᵥ z) ⬝ᵥ (A *ᵥ z)`. -/
theorem trace_transpose_mul_self_mul_vecMulVec {p n : Type*} [Fintype p] [Fintype n]
    (A : Matrix p n R) (z : n → R) :
    ((Aᵀ * A) * vecMulVec z z).trace = (A *ᵥ z) ⬝ᵥ (A *ᵥ z) := by
  rw [trace_mul_vecMulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

end TraceVecMulVec

/-! ### Symmetric Gram-Lifting Linear Operator -/

section GramLift

section Semiring

variable {R ι p n : Type*} [Semiring R] [Fintype p] [Fintype n]

/-- The **Gram-lifting operator** `Matrix.gramLift H W Z` sends a matrix `Z : Matrix n n R` to the
`ι × ι` matrix with `(i, j)`-entry `((H j)ᵀ * W * H i * Z).trace`. When `Z = vecMulVec z z`, this
evaluates the weighted Gram matrix `((H j *ᵥ z) ⬝ᵥ (W *ᵥ (H i *ᵥ z)))`. -/
def gramLift (H : ι → Matrix p n R) (W : Matrix p p R) (Z : Matrix n n R) : Matrix ι ι R :=
  Matrix.of fun i j ↦ ((H j)ᵀ * W * H i * Z).trace

/-- Definitional formula for `Matrix.gramLift`. -/
theorem gramLift_def (H : ι → Matrix p n R) (W : Matrix p p R) (Z : Matrix n n R) :
    gramLift H W Z = Matrix.of fun i j ↦ ((H j)ᵀ * W * H i * Z).trace := by
  rfl

@[simp, grind =]
theorem gramLift_apply (H : ι → Matrix p n R) (W : Matrix p p R) (Z : Matrix n n R) (i j : ι) :
    gramLift H W Z i j = ((H j)ᵀ * W * H i * Z).trace := by
  rfl

@[simp]
theorem gramLift_zero (H : ι → Matrix p n R) (W : Matrix p p R) :
    gramLift H W 0 = 0 := by
  ext i j
  simp

@[simp]
theorem gramLift_add (H : ι → Matrix p n R) (W : Matrix p p R) (Z₁ Z₂ : Matrix n n R) :
    gramLift H W (Z₁ + Z₂) = gramLift H W Z₁ + gramLift H W Z₂ := by
  ext i j
  simp [mul_add]

@[simp]
theorem gramLift_sum {κ : Type*} (H : ι → Matrix p n R) (W : Matrix p p R)
    (s : Finset κ) (f : κ → Matrix n n R) :
    gramLift H W (∑ k ∈ s, f k) = ∑ k ∈ s, gramLift H W (f k) := by
  ext i j
  simp [Matrix.mul_sum, Matrix.sum_apply]

end Semiring

section CommSemiring

variable {R ι p n : Type*} [CommSemiring R] [Fintype p] [Fintype n]

@[simp]
theorem gramLift_smul (H : ι → Matrix p n R) (W : Matrix p p R) (c : R) (Z : Matrix n n R) :
    gramLift H W (c • Z) = c • gramLift H W Z := by
  ext i j
  simp [Matrix.mul_smul]

/-- `Matrix.gramLift H W` bundled as an `R`-linear map `Matrix n n R →ₗ[R] Matrix ι ι R`. -/
def gramLiftLinearMap (H : ι → Matrix p n R) (W : Matrix p p R) :
    Matrix n n R →ₗ[R] Matrix ι ι R where
  toFun := gramLift H W
  map_add' := gramLift_add H W
  map_smul' := gramLift_smul H W

/-- Definitional evaluation of `Matrix.gramLiftLinearMap`. -/
theorem gramLiftLinearMap_def (H : ι → Matrix p n R) (W : Matrix p p R) (Z : Matrix n n R) :
    gramLiftLinearMap H W Z = gramLift H W Z := by
  rfl

@[simp, grind =]
theorem gramLiftLinearMap_apply (H : ι → Matrix p n R) (W : Matrix p p R) (Z : Matrix n n R) :
    gramLiftLinearMap H W Z = gramLift H W Z := by
  rfl

/-- When both `W` and `Z` are symmetric, the `(i, j)`-entry of `gramLift H W Z` equals the swapped
trace `((H i)ᵀ * W * H j * Z).trace`. -/
theorem gramLift_apply_eq_swap {H : ι → Matrix p n R} {W : Matrix p p R} {Z : Matrix n n R}
    (hW : W.IsSymm) (hZ : Z.IsSymm) (i j : ι) :
    gramLift H W Z i j = ((H i)ᵀ * W * H j * Z).trace := by
  calc gramLift H W Z i j
      = (((H j)ᵀ * W * H i * Z)ᵀ).trace := (trace_transpose _).symm
    _ = (Zᵀ * ((H i)ᵀ * Wᵀ * H j)).trace := by
        simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
    _ = (Z * ((H i)ᵀ * W * H j)).trace := by rw [hW.eq, hZ.eq]
    _ = ((H i)ᵀ * W * H j * Z).trace := trace_mul_comm _ _

/-- If `W` and `Z` are symmetric, then `gramLift H W Z` is symmetric. -/
theorem isSymm_gramLift {H : ι → Matrix p n R} {W : Matrix p p R} {Z : Matrix n n R}
    (hW : W.IsSymm) (hZ : Z.IsSymm) : (gramLift H W Z).IsSymm := by
  ext i j
  rw [transpose_apply, gramLift_apply_eq_swap hW hZ, gramLift_apply]

/-- Rank-one evaluation of `gramLift`: at `Z = vecMulVec z z`, the `(i, j)`-entry equals the
weighted inner product `(H j *ᵥ z) ⬝ᵥ (W *ᵥ (H i *ᵥ z))`. -/
theorem gramLift_vecMulVec (H : ι → Matrix p n R) (W : Matrix p p R) (z : n → R) (i j : ι) :
    gramLift H W (vecMulVec z z) i j = (H j *ᵥ z) ⬝ᵥ (W *ᵥ (H i *ᵥ z)) := by
  rw [gramLift_apply, trace_transpose_mul_mul_vecMulVec]

/-- When `W` is symmetric, rank-one evaluation of `gramLift` writes symmetrically as
`(H i *ᵥ z) ⬝ᵥ (W *ᵥ (H j *ᵥ z))`. -/
theorem gramLift_vecMulVec_of_isSymm (H : ι → Matrix p n R) {W : Matrix p p R} (hW : W.IsSymm)
    (z : n → R) (i j : ι) :
    gramLift H W (vecMulVec z z) i j = (H i *ᵥ z) ⬝ᵥ (W *ᵥ (H j *ᵥ z)) := by
  calc gramLift H W (vecMulVec z z) i j
      = (H j *ᵥ z) ⬝ᵥ (W *ᵥ (H i *ᵥ z)) := gramLift_vecMulVec H W z i j
    _ = ((H j *ᵥ z) ᵥ* W) ⬝ᵥ (H i *ᵥ z) := dotProduct_mulVec _ _ _
    _ = ((H j *ᵥ z) ᵥ* Wᵀ) ⬝ᵥ (H i *ᵥ z) := by rw [hW.eq]
    _ = (W *ᵥ (H j *ᵥ z)) ⬝ᵥ (H i *ᵥ z) := by rw [vecMul_transpose]
    _ = (H i *ᵥ z) ⬝ᵥ (W *ᵥ (H j *ᵥ z)) := dotProduct_comm _ _

/-- For `W = 1`, `gramLift H 1 (vecMulVec z z)` is the unweighted Gram matrix `Xᵀ * X` whose `i`-th
column is `H i *ᵥ z`. -/
theorem gramLift_one_vecMulVec [DecidableEq p] (H : ι → Matrix p n R) (z : n → R) :
    gramLift H 1 (vecMulVec z z) =
      (Matrix.of fun a i ↦ (H i *ᵥ z) a)ᵀ * (Matrix.of fun a i ↦ (H i *ᵥ z) a) := by
  ext i j
  rw [gramLift_vecMulVec, one_mulVec, dotProduct_comm]
  simp [Matrix.mul_apply, dotProduct]

/-- For a factored weight `W = Kᵀ * K`, `gramLift H (Kᵀ * K) (vecMulVec z z)` equals the Gram
matrix `(K * X)ᵀ * (K * X)`, where the `i`-th column of `X` is `H i *ᵥ z`. -/
theorem gramLift_transpose_mul_self_vecMulVec {q : Type*} [Fintype q]
    (H : ι → Matrix p n R) (K : Matrix q p R) (z : n → R) :
    gramLift H (Kᵀ * K) (vecMulVec z z) =
      (K * Matrix.of fun a i ↦ (H i *ᵥ z) a)ᵀ * (K * Matrix.of fun a i ↦ (H i *ᵥ z) a) := by
  ext i j
  rw [gramLift_vecMulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
  simp only [Matrix.mul_apply, transpose_apply, Matrix.of_apply, dotProduct, mulVec]

end CommSemiring

section RealPosSemidef

private lemma posSemidef_transpose_mul_self_real {p ι : Type*} [Fintype p] (A : Matrix p ι ℝ) :
    (Aᵀ * A).PosSemidef := by
  refine ⟨by simpa only [conjTranspose_eq_transpose_of_trivial] using
      isHermitian_conjTranspose_mul_self A, fun x ↦ ?_⟩
  have hquad : (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * (Aᵀ * A) i j * xj) =
      ∑ a : p, (x.sum fun i xi ↦ A a i * xi) ^ 2 := by
    simp only [star_trivial, Matrix.mul_apply, transpose_apply, Finsupp.sum, Finset.mul_sum,
      Finset.sum_mul, sq]
    calc ∑ i ∈ x.support, ∑ j ∈ x.support, ∑ a : p, x i * (A a i * A a j) * x j
        = ∑ i ∈ x.support, ∑ a : p, ∑ j ∈ x.support, x i * (A a i * A a j) * x j :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ a : p, ∑ i ∈ x.support, ∑ j ∈ x.support, x i * (A a i * A a j) * x j :=
          Finset.sum_comm
      _ = ∑ a : p, ∑ j ∈ x.support, ∑ i ∈ x.support, A a i * x i * (A a j * x j) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm.trans <|
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hquad]
  exact Finset.sum_nonneg fun a _ ↦ sq_nonneg _

/-- Over `ℝ`, the Gram-lifting operator preserves positive semidefiniteness: if `W` and `Z` are
positive semidefinite, then so is `gramLift H W Z`. -/
theorem posSemidef_gramLift {ι p n : Type*} [Fintype p] [Fintype n]
    {H : ι → Matrix p n ℝ} {W : Matrix p p ℝ} {Z : Matrix n n ℝ}
    (hW : W.PosSemidef) (hZ : Z.PosSemidef) :
    (gramLift H W Z).PosSemidef := by
  obtain ⟨K, hK⟩ := posSemidef_iff_eq_conjTranspose_mul_self.mp hW
  obtain ⟨U, hU⟩ := posSemidef_iff_eq_conjTranspose_mul_self.mp hZ
  have hW' : W = Kᵀ * K := by simpa only [conjTranspose_eq_transpose_of_trivial] using hK
  have hZ' : Z = ∑ r : n, vecMulVec (U r) (U r) := by
    ext a b
    have hU' : Z = Uᵀ * U := by simpa only [conjTranspose_eq_transpose_of_trivial] using hU
    rw [hU']
    simp [Matrix.mul_apply, Matrix.sum_apply, vecMulVec_apply]
  rw [hW', hZ', gramLift_sum]
  refine posSemidef_sum Finset.univ fun r _ ↦ ?_
  rw [gramLift_transpose_mul_self_vecMulVec]
  exact posSemidef_transpose_mul_self_real (K * Matrix.of fun a i ↦ (H i *ᵥ U r) a)

end RealPosSemidef

end GramLift

/-! ### Non-Vacuity and Sharpness Witnesses on `Fin 2` -/

section Witnesses

/-- Positive non-vacuity witness on `Fin 2`: the identity pair `(1, 1)` is bounded-norm
interpolable with bound `L = 1` over any `RCLike` field `𝕜`. -/
theorem isNormBoundedInterpolable_one_fin_two {𝕜 : Type*} [RCLike 𝕜] :
    IsNormBoundedInterpolable (1 : ℝ)
      (1 : Matrix (Fin 2) (Fin 2) 𝕜) (1 : Matrix (Fin 2) (Fin 2) 𝕜) := by
  refine ⟨1, ?_, Matrix.one_mul 1⟩
  refine l2_opNorm_le_of_forall_norm_toEuclideanLin_le zero_le_one fun v ↦ ?_
  simp [Matrix.toEuclideanLin]

/-- Negative witness on `Fin 2`: the pair `(1, (2 : 𝕜) • 1)` is algebraically interpolable yet
fails `IsNormBoundedInterpolable 1`. -/
theorem not_isNormBoundedInterpolable_one_fin_two {𝕜 : Type*} [RCLike 𝕜] :
    ¬ IsNormBoundedInterpolable (1 : ℝ)
        (1 : Matrix (Fin 2) (Fin 2) 𝕜) ((2 : 𝕜) • (1 : Matrix (Fin 2) (Fin 2) 𝕜)) := by
  rintro ⟨M, hM, hMP⟩
  rw [Matrix.mul_one] at hMP
  subst hMP
  let e₀ : EuclideanSpace 𝕜 (Fin 2) := EuclideanSpace.single 0 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have hnorm : ‖((2 : 𝕜) • (1 : Matrix (Fin 2) (Fin 2) 𝕜)).toEuclideanLin e₀‖ ≤
      ‖(2 : 𝕜) • (1 : Matrix (Fin 2) (Fin 2) 𝕜)‖ * ‖e₀‖ :=
    norm_toEuclideanLin_le _ e₀
  have h2 : ‖((2 : 𝕜) • (1 : Matrix (Fin 2) (Fin 2) 𝕜)).toEuclideanLin e₀‖ = 2 := by
    simp only [map_smul, LinearMap.smul_apply, toEuclideanLin, toLpLin_one, LinearMap.id_apply,
      norm_smul, he₀, mul_one]
    norm_num
  rw [h2, he₀, mul_one] at hnorm
  linarith

/-- Sharpness witness for the nonnegativity hypothesis `0 ≤ L` in
`isNormBoundedInterpolable_iff_posSemidef_real`: at `L = -1`, `P = 1`, `Q = 1` on `Fin 2`,
`(-1) ^ 2 • (Pᵀ * P) - Qᵀ * Q = 0` is positive semidefinite, yet
`¬ IsNormBoundedInterpolable (-1) P Q`. -/
theorem posSemidef_and_not_isNormBoundedInterpolable_neg_one_fin_two :
    ((-1 : ℝ) ^ 2 • ((1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * 1) -
        (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * 1).PosSemidef ∧
      ¬ IsNormBoundedInterpolable (-1 : ℝ)
          (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  refine ⟨?_, not_isNormBoundedInterpolable_of_neg (by norm_num) 1 1⟩
  have h0 : (-1 : ℝ) ^ 2 • ((1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * 1) -
      (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * 1 = 0 := by
    norm_num
  rw [h0]
  exact PosSemidef.zero

/-- Nonzero rank-one positive semidefinite witness on `Fin 2`: `vecMulVec ![1, 2] ![1, 2]` is
positive semidefinite, has rank at most `1`, and is nonzero. -/
theorem posSemidef_and_rank_le_one_vecMulVec_fin_two :
    (vecMulVec ![1, 2] ![1, 2] : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef ∧
      (vecMulVec ![1, 2] ![1, 2] : Matrix (Fin 2) (Fin 2) ℝ).rank ≤ 1 ∧
      (vecMulVec ![1, 2] ![1, 2] : Matrix (Fin 2) (Fin 2) ℝ) ≠ 0 := by
  have h1 := posSemidef_and_rank_le_one_iff_exists_vecMulVec_real.mpr ⟨![1, 2], rfl⟩
  refine ⟨h1.1, h1.2, fun h0 ↦ ?_⟩
  have h00 := congrFun (congrFun h0 0) 0
  simp [vecMulVec_apply] at h00

/-- Rank-two positive semidefinite witness on `Fin 2`: the identity matrix `1` is positive
semidefinite, has rank `> 1`, and does not admit a rank-one outer-product factorization
`vecMulVec z z`. -/
theorem posSemidef_and_not_rank_le_one_one_fin_two :
    (1 : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef ∧
      ¬ (1 : Matrix (Fin 2) (Fin 2) ℝ).rank ≤ 1 ∧
      ¬ ∃ z : Fin 2 → ℝ, (1 : Matrix (Fin 2) (Fin 2) ℝ) = vecMulVec z z := by
  have hrank : ¬ (1 : Matrix (Fin 2) (Fin 2) ℝ).rank ≤ 1 := by
    rw [Matrix.rank_one, Fintype.card_fin]
    omega
  refine ⟨PosSemidef.one, hrank, fun h ↦ hrank
    (posSemidef_and_rank_le_one_iff_exists_vecMulVec_real.mpr h).2⟩

end Witnesses

end Matrix
