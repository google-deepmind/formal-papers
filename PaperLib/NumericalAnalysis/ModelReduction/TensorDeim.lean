module

public import PaperLib.LinearAlgebra.Matrix.KhatriRao
public import PaperLib.NumericalAnalysis.ModelReduction.Deim
public import PaperLib.NumericalAnalysis.ModelReduction.WeightedLowRank.Frobenius

import PaperLib.LinearAlgebra.Matrix.SchurComplement

/-!
# Tensor-Based Discrete Empirical Interpolation (TEIM / 2D-DEIM)

Reusable mathematical theory for two-dimensional Tensor Empirical Interpolation (TEIM) and
2D-DEIM on matrices, built on `PaperLib.LinearAlgebra.Matrix.KhatriRao`,
`PaperLib.NumericalAnalysis.ModelReduction.Deim`, and
`PaperLib.NumericalAnalysis.ModelReduction.WeightedLowRank.Frobenius`:

1. **Bilinear tensor mode operators and orthogonal tensor projection**:
   `Matrix.matFrobeniusInner`, `Matrix.tensorBilinearOp`, `Matrix.tensorSynthesisOp`,
   `Matrix.tensorOrthProj`, the exact bilinear contraction identity
   `T(X) = U₁ * V₁ᵀ * X * V₂ * U₂ᵀ`, Kronecker vectorization
   `(U₁ * X * U₂ᵀ).vec = (U₂ ⊗ₖ U₁) *ᵥ X.vec`, idempotence, and Frobenius Pythagorean and
   best-approximation optimality of `U₁ * (U₁ᵀ * A * U₂) * U₂ᵀ`.
2. **Matrix masking operators, Khatri–Rao / Kronecker reductions, and two-sided DEIM**:
   `Matrix.maskIndexEquiv`, `Matrix.matrixMask`, `Matrix.maskVec`, the Khatri–Rao mask identity
   `maskVec (matrixMask pts X) = (E₂ ⊙ₖᵣ E₁)ᵀ *ᵥ X.vec`, the operator identity
   `maskVec (matrixMask pts (U₁ * X * U₂ᵀ)) = ((E₂ᵀ * U₂)ᵀ ⊙ₖᵣ (E₁ᵀ * U₁)ᵀ)ᵀ *ᵥ X.vec`,
   the fast two-sided DEIM interpolant
   `Matrix.teimInterp U₁ U₂ E₃ E₄ A = U₁ * (E₃ᵀ * U₁)⁻¹ * (E₃ᵀ * A * E₄) * (U₂ * (E₄ᵀ * U₂)⁻¹)ᵀ`,
   exact coordinate interpolation, subspace reproduction, the a priori Frobenius error bound, and
   the four-block orthogonal remainder decomposition.

## Main declarations

* `Matrix.matFrobeniusInner`, `Matrix.tensorBilinearOp`, `Matrix.tensorBilinearOp_eq_mul`,
  `Matrix.tensorSynthesisOp`, `Matrix.tensorSynthesisOp_eq_sum`, `Matrix.vec_tensorSynthesisOp`,
  `Matrix.tensorOrthProj`, `Matrix.tensorOrthProj_eq_mul_proj`, `Matrix.vec_tensorOrthProj`,
  `Matrix.tensorOrthProj_idem`, `Matrix.weightedFrobeniusNormSq_sub_tensorSynthesisOp_eq`,
  `Matrix.weightedFrobeniusNorm_sub_tensorOrthProj_le`.
* `Matrix.maskIndexEquiv`, `Matrix.matrixMask`, `Matrix.maskVec`, `Matrix.maskVec_matrixMask`,
  `Matrix.maskVec_matrixMask_tensorSynthesisOp`, `Matrix.teimInterp`,
  `Matrix.teimInterp_eq_deimProj`, `Matrix.transpose_mul_teimInterp_mul`,
  `Matrix.teimInterp_tensorSynthesisOp`, `Matrix.vec_teimInterp`,
  `Matrix.weightedFrobeniusNorm_sub_teimInterp_le`, `Matrix.teimInterp_block_decomp`.

## References

* Brij Nandan Tripathi, Hanumant Singh Shekhawat, Seip Weiland, *Tensor-based empirical
  interpolation method and its application in model reduction*, arXiv:2410.21770 (2024) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Kronecker Matrix

namespace Matrix

/-! ### 1. Bilinear Tensor Mode Operators and Orthogonal Tensor Projection -/

section TensorModeOperators

variable {R l m₁ m₂ n₁ n₂ r₁ r₂ : Type*}

/-- Entrywise Frobenius inner product `∑ i, ∑ j, X i j * Y i j` on matrices. -/
def matFrobeniusInner [Mul R] [AddCommMonoid R] [Fintype m₁] [Fintype m₂]
    (X Y : Matrix m₁ m₂ R) : R :=
  ∑ i : m₁, ∑ j : m₂, X i j * Y i j

/-- Definitional expansion of `Matrix.matFrobeniusInner`. -/
theorem matFrobeniusInner_def [Mul R] [AddCommMonoid R] [Fintype m₁] [Fintype m₂]
    (X Y : Matrix m₁ m₂ R) :
    matFrobeniusInner X Y = ∑ i : m₁, ∑ j : m₂, X i j * Y i j := by rfl

/-- Entrywise sum formula for `Matrix.matFrobeniusInner`. -/
@[simp, grind =]
theorem matFrobeniusInner_apply [Mul R] [AddCommMonoid R] [Fintype m₁] [Fintype m₂]
    (X Y : Matrix m₁ m₂ R) :
    matFrobeniusInner X Y = ∑ i : m₁, ∑ j : m₂, X i j * Y i j := by rfl

/-- Trace formula `matFrobeniusInner X Y = (Xᵀ * Y).trace` over any commutative semiring. -/
theorem matFrobeniusInner_eq_trace [CommSemiring R] [Fintype m₁] [Fintype m₂]
    (X Y : Matrix m₁ m₂ R) :
    matFrobeniusInner X Y = (Xᵀ * Y).trace := by
  rw [matFrobeniusInner_def, Matrix.trace, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [diag_apply, Matrix.mul_apply, transpose_apply]

/-- Over `ℝ`, `Matrix.matFrobeniusInner` coincides with `Matrix.weightedFrobeniusInner 1 1`. -/
theorem matFrobeniusInner_eq_weightedFrobeniusInner_one [Fintype m₁] [Fintype m₂]
    [DecidableEq m₁] [DecidableEq m₂] (X Y : Matrix m₁ m₂ ℝ) :
    matFrobeniusInner X Y =
      weightedFrobeniusInner (1 : Matrix m₁ m₁ ℝ) (1 : Matrix m₂ m₂ ℝ) X Y := by
  simp [weightedFrobeniusInner_def]

/-- Two-mode bilinear tensor contraction operator
`X ↦ ∑ i, ∑ j, ⟨X, V₁ᵀ i ⊗ V₂ᵀ j⟩_F • (U₁ᵀ i ⊗ U₂ᵀ j)`. -/
def tensorBilinearOp [CommSemiring R] [Fintype m₁] [Fintype m₂] [Fintype r₁] [Fintype r₂]
    (U₁ : Matrix n₁ r₁ R) (V₁ : Matrix m₁ r₁ R) (U₂ : Matrix n₂ r₂ R) (V₂ : Matrix m₂ r₂ R)
    (X : Matrix m₁ m₂ R) : Matrix n₁ n₂ R :=
  ∑ i : r₁, ∑ j : r₂, matFrobeniusInner X (vecMulVec (V₁ᵀ i) (V₂ᵀ j)) •
    vecMulVec (U₁ᵀ i) (U₂ᵀ j)

/-- Definitional expansion of `Matrix.tensorBilinearOp`. -/
theorem tensorBilinearOp_def [CommSemiring R] [Fintype m₁] [Fintype m₂] [Fintype r₁] [Fintype r₂]
    (U₁ : Matrix n₁ r₁ R) (V₁ : Matrix m₁ r₁ R) (U₂ : Matrix n₂ r₂ R) (V₂ : Matrix m₂ r₂ R)
    (X : Matrix m₁ m₂ R) :
    tensorBilinearOp U₁ V₁ U₂ V₂ X =
      ∑ i : r₁, ∑ j : r₂, matFrobeniusInner X (vecMulVec (V₁ᵀ i) (V₂ᵀ j)) •
        vecMulVec (U₁ᵀ i) (U₂ᵀ j) := by rfl

/-- **Bilinear tensor contraction identity**:
`tensorBilinearOp U₁ V₁ U₂ V₂ X = U₁ * V₁ᵀ * X * V₂ * U₂ᵀ`. -/
theorem tensorBilinearOp_eq_mul [CommSemiring R] [Fintype m₁] [Fintype m₂]
    [Fintype r₁] [Fintype r₂]
    (U₁ : Matrix n₁ r₁ R) (V₁ : Matrix m₁ r₁ R) (U₂ : Matrix n₂ r₂ R) (V₂ : Matrix m₂ r₂ R)
    (X : Matrix m₁ m₂ R) :
    tensorBilinearOp U₁ V₁ U₂ V₂ X = U₁ * V₁ᵀ * X * V₂ * U₂ᵀ := by
  ext a b
  have hL : tensorBilinearOp U₁ V₁ U₂ V₂ X a b =
      ∑ i : r₁, ∑ j : r₂, (∑ p : m₁, ∑ q : m₂, X p q * (V₁ p i * V₂ q j)) *
        (U₁ a i * U₂ b j) := by
    simp only [tensorBilinearOp_def, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      matFrobeniusInner_apply, vecMulVec_apply, transpose_apply]
  have hR : (U₁ * V₁ᵀ * X * V₂ * U₂ᵀ) a b =
      ∑ x : r₂, ∑ y : m₂, ∑ z : m₁, ∑ w : r₁,
        (U₁ a w * V₁ z w) * X z y * V₂ y x * U₂ b x := by
    simp only [Matrix.mul_apply, transpose_apply, Finset.sum_mul]
  rw [hL, hR, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  have hswap : (∑ p : m₁, ∑ i : r₁, ∑ q : m₂,
      X p q * (V₁ p i * V₂ q j) * (U₁ a i * U₂ b j)) =
      ∑ q : m₂, ∑ p : m₁, ∑ i : r₁,
      X p q * (V₁ p i * V₂ q j) * (U₁ a i * U₂ b j) := by
    calc (∑ p : m₁, ∑ i : r₁, ∑ q : m₂,
          X p q * (V₁ p i * V₂ q j) * (U₁ a i * U₂ b j))
        = ∑ p : m₁, ∑ q : m₂, ∑ i : r₁,
          X p q * (V₁ p i * V₂ q j) * (U₁ a i * U₂ b j) :=
          Finset.sum_congr rfl fun p _ ↦ Finset.sum_comm
      _ = ∑ q : m₂, ∑ p : m₁, ∑ i : r₁,
          X p q * (V₁ p i * V₂ q j) * (U₁ a i * U₂ b j) := Finset.sum_comm
  rw [hswap]
  refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun p _ ↦
    Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Tensor-basis synthesis operator `X ↦ U₁ * X * U₂ᵀ`. -/
def tensorSynthesisOp [Mul R] [AddCommMonoid R] [Fintype m₁] [Fintype m₂]
    (U₁ : Matrix n₁ m₁ R) (U₂ : Matrix n₂ m₂ R) (X : Matrix m₁ m₂ R) : Matrix n₁ n₂ R :=
  U₁ * X * U₂ᵀ

/-- Definitional expansion of `Matrix.tensorSynthesisOp`. -/
theorem tensorSynthesisOp_def [Mul R] [AddCommMonoid R] [Fintype m₁] [Fintype m₂]
    (U₁ : Matrix n₁ m₁ R) (U₂ : Matrix n₂ m₂ R) (X : Matrix m₁ m₂ R) :
    tensorSynthesisOp U₁ U₂ X = U₁ * X * U₂ᵀ := by rfl

/-- Outer-product expansion of `Matrix.tensorSynthesisOp`:
`U₁ * X * U₂ᵀ = ∑ i, ∑ j, X i j • vecMulVec (U₁ᵀ i) (U₂ᵀ j)`. -/
theorem tensorSynthesisOp_eq_sum [CommSemiring R] [Fintype m₁] [Fintype m₂]
    (U₁ : Matrix n₁ m₁ R) (U₂ : Matrix n₂ m₂ R) (X : Matrix m₁ m₂ R) :
    tensorSynthesisOp U₁ U₂ X = ∑ i : m₁, ∑ j : m₂, X i j • vecMulVec (U₁ᵀ i) (U₂ᵀ j) := by
  classical
  have h := tensorBilinearOp_eq_mul U₁ (1 : Matrix m₁ m₁ R) U₂ (1 : Matrix m₂ m₂ R) X
  rw [transpose_one, Matrix.mul_one, Matrix.mul_one] at h
  rw [tensorSynthesisOp_def, ← h]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  simp only [matFrobeniusInner_apply, vecMulVec_apply, transpose_one, Matrix.one_apply]
  simp

/-- Kronecker vectorization of `Matrix.tensorSynthesisOp`:
`(U₁ * X * U₂ᵀ).vec = (U₂ ⊗ₖ U₁) *ᵥ X.vec`. -/
theorem vec_tensorSynthesisOp [CommSemiring R] [Fintype m₁] [Fintype m₂]
    (U₁ : Matrix n₁ m₁ R) (U₂ : Matrix n₂ m₂ R) (X : Matrix m₁ m₂ R) :
    (tensorSynthesisOp U₁ U₂ X).vec = (U₂ ⊗ₖ U₁) *ᵥ X.vec :=
  (kronecker_mulVec_vec U₁ X U₂).symm

/-- Two-mode tensor orthogonal projection operator `A ↦ U₁ * (U₁ᵀ * A * U₂) * U₂ᵀ`. -/
def tensorOrthProj [Mul R] [AddCommMonoid R] [Fintype m₁] [Fintype m₂] [Fintype n₁] [Fintype n₂]
    (U₁ : Matrix n₁ m₁ R) (U₂ : Matrix n₂ m₂ R) (A : Matrix n₁ n₂ R) : Matrix n₁ n₂ R :=
  U₁ * (U₁ᵀ * A * U₂) * U₂ᵀ

/-- Definitional expansion of `Matrix.tensorOrthProj`. -/
theorem tensorOrthProj_def [Mul R] [AddCommMonoid R] [Fintype m₁] [Fintype m₂]
    [Fintype n₁] [Fintype n₂] (U₁ : Matrix n₁ m₁ R) (U₂ : Matrix n₂ m₂ R) (A : Matrix n₁ n₂ R) :
    tensorOrthProj U₁ U₂ A = U₁ * (U₁ᵀ * A * U₂) * U₂ᵀ := by rfl

/-- Left-right projector factorization `tensorOrthProj U₁ U₂ A = (U₁ * U₁ᵀ) * A * (U₂ * U₂ᵀ)`. -/
theorem tensorOrthProj_eq_mul_proj [Semiring R] [Fintype m₁] [Fintype m₂]
    [Fintype n₁] [Fintype n₂] (U₁ : Matrix n₁ m₁ R) (U₂ : Matrix n₂ m₂ R) (A : Matrix n₁ n₂ R) :
    tensorOrthProj U₁ U₂ A = (U₁ * U₁ᵀ) * A * (U₂ * U₂ᵀ) := by
  simp only [tensorOrthProj_def, Matrix.mul_assoc]

/-- Kronecker vectorization of `Matrix.tensorOrthProj`:
`(tensorOrthProj U₁ U₂ A).vec = ((U₂ ⊗ₖ U₁) * (U₂ ⊗ₖ U₁)ᵀ) *ᵥ A.vec`. -/
theorem vec_tensorOrthProj [CommSemiring R] [Fintype m₁] [Fintype m₂] [Fintype n₁] [Fintype n₂]
    (U₁ : Matrix n₁ m₁ R) (U₂ : Matrix n₂ m₂ R) (A : Matrix n₁ n₂ R) :
    (tensorOrthProj U₁ U₂ A).vec = ((U₂ ⊗ₖ U₁) * (U₂ ⊗ₖ U₁)ᵀ) *ᵥ A.vec := by
  rw [tensorOrthProj_eq_mul_proj]
  conv_lhs => rw [← transpose_transpose (U₂ * U₂ᵀ)]
  rw [← kronecker_mulVec_vec, transpose_mul, transpose_transpose, transpose_kronecker,
    mul_kronecker_mul]

/-- Idempotence of `Matrix.tensorOrthProj` when `U₁ᵀ * U₁ = 1` and `U₂ᵀ * U₂ = 1`. -/
theorem tensorOrthProj_idem [Semiring R] [Fintype m₁] [Fintype m₂] [Fintype n₁] [Fintype n₂]
    [DecidableEq m₁] [DecidableEq m₂] {U₁ : Matrix n₁ m₁ R} {U₂ : Matrix n₂ m₂ R}
    (hU₁ : U₁ᵀ * U₁ = 1) (hU₂ : U₂ᵀ * U₂ = 1) (A : Matrix n₁ n₂ R) :
    tensorOrthProj U₁ U₂ (tensorOrthProj U₁ U₂ A) = tensorOrthProj U₁ U₂ A := by
  calc tensorOrthProj U₁ U₂ (tensorOrthProj U₁ U₂ A)
      = U₁ * ((U₁ᵀ * U₁) * (U₁ᵀ * A * U₂) * (U₂ᵀ * U₂)) * U₂ᵀ := by
        simp only [tensorOrthProj_def, Matrix.mul_assoc]
    _ = tensorOrthProj U₁ U₂ A := by
        rw [hU₁, hU₂, Matrix.one_mul, Matrix.mul_one, tensorOrthProj_def]

section RealOrthogonalProjection

variable [Fintype m₁] [Fintype m₂] [Fintype n₁] [Fintype n₂]
  [DecidableEq m₁] [DecidableEq m₂] [DecidableEq n₁] [DecidableEq n₂]

/-- Orthogonality of the tensor projection residual `A - tensorOrthProj U₁ U₂ A` against any
tensor synthesis `U₁ * C * U₂ᵀ` when `U₁` and `U₂` have orthonormal columns. -/
theorem weightedFrobeniusInner_one_one_sub_tensorOrthProj
    {U₁ : Matrix n₁ m₁ ℝ} {U₂ : Matrix n₂ m₂ ℝ}
    (hU₁ : IsQOrthonormal (1 : Matrix n₁ n₁ ℝ) U₁)
    (hU₂ : IsQOrthonormal (1 : Matrix n₂ n₂ ℝ) U₂)
    (A : Matrix n₁ n₂ ℝ) (C : Matrix m₁ m₂ ℝ) :
    weightedFrobeniusInner (1 : Matrix n₁ n₁ ℝ) (1 : Matrix n₂ n₂ ℝ)
      (A - tensorOrthProj U₁ U₂ A) (tensorSynthesisOp U₁ U₂ C) = 0 := by
  have h1 : U₁ᵀ * U₁ = 1 := by simpa only [isQOrthonormal_def, Matrix.mul_one] using hU₁
  have h2 : U₂ᵀ * U₂ = 1 := by simpa only [isQOrthonormal_def, Matrix.mul_one] using hU₂
  rw [weightedFrobeniusInner_eq_trace, Matrix.one_mul, Matrix.mul_one, tensorSynthesisOp_def,
    tensorOrthProj_def, transpose_sub, Matrix.sub_mul, trace_sub]
  have htr : ((U₁ * (U₁ᵀ * A * U₂) * U₂ᵀ)ᵀ * (U₁ * C * U₂ᵀ)).trace =
      (Aᵀ * (U₁ * C * U₂ᵀ)).trace := by
    rw [transpose_mul, transpose_mul, transpose_mul, transpose_mul,
      transpose_transpose, transpose_transpose, trace_mul_comm]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U₂ᵀ U₂, h2, Matrix.one_mul, trace_mul_comm U₁]
    simp only [Matrix.mul_assoc]
    rw [h1, Matrix.mul_one, trace_mul_comm C, Matrix.mul_assoc U₂ᵀ, trace_mul_comm U₂ᵀ]
    simp only [Matrix.mul_assoc]
  rw [htr, sub_self]

/-- **Pythagorean decomposition for two-mode tensor orthogonal projection**:
`‖A - U₁ * C * U₂ᵀ‖_F^2 = ‖A - U₁ * (U₁ᵀ * A * U₂) * U₂ᵀ‖_F^2 + ‖U₁ᵀ * A * U₂ - C‖_F^2`. -/
theorem weightedFrobeniusNormSq_sub_tensorSynthesisOp_eq
    {U₁ : Matrix n₁ m₁ ℝ} {U₂ : Matrix n₂ m₂ ℝ}
    (hU₁ : IsQOrthonormal (1 : Matrix n₁ n₁ ℝ) U₁)
    (hU₂ : IsQOrthonormal (1 : Matrix n₂ n₂ ℝ) U₂)
    (A : Matrix n₁ n₂ ℝ) (C : Matrix m₁ m₂ ℝ) :
    weightedFrobeniusNormSq (1 : Matrix n₁ n₁ ℝ) (1 : Matrix n₂ n₂ ℝ)
        (A - tensorSynthesisOp U₁ U₂ C) =
      weightedFrobeniusNormSq (1 : Matrix n₁ n₁ ℝ) (1 : Matrix n₂ n₂ ℝ)
        (A - tensorOrthProj U₁ U₂ A) +
      weightedFrobeniusNormSq (1 : Matrix m₁ m₁ ℝ) (1 : Matrix m₂ m₂ ℝ) (U₁ᵀ * A * U₂ - C) := by
  have h1 : U₁ᵀ * U₁ = 1 := by simpa only [isQOrthonormal_def, Matrix.mul_one] using hU₁
  have h2 : U₂ᵀ * U₂ = 1 := by simpa only [isQOrthonormal_def, Matrix.mul_one] using hU₂
  have hsplit : A - tensorSynthesisOp U₁ U₂ C =
      (A - tensorOrthProj U₁ U₂ A) + tensorSynthesisOp U₁ U₂ (U₁ᵀ * A * U₂ - C) := by
    simp only [tensorSynthesisOp_def, tensorOrthProj_def, Matrix.mul_sub, Matrix.sub_mul]
    abel
  rw [hsplit, weightedFrobeniusNormSq_add isSymm_one isSymm_one,
    weightedFrobeniusInner_one_one_sub_tensorOrthProj hU₁ hU₂ A (U₁ᵀ * A * U₂ - C),
    mul_zero, add_zero]
  congr 1
  rw [weightedFrobeniusNormSq_def, weightedFrobeniusNormSq_def, tensorSynthesisOp_def,
    ← matFrobeniusInner_eq_weightedFrobeniusInner_one, matFrobeniusInner_apply,
    ← weightedFrobeniusInner_eq_sum_of_transpose_mul_self h1 h2]

/-- **Best-approximation optimality of tensor orthogonal projection**: for any `C : Matrix m₁ m₂ ℝ`,
`‖A - U₁ * (U₁ᵀ * A * U₂) * U₂ᵀ‖_F ≤ ‖A - U₁ * C * U₂ᵀ‖_F`. -/
theorem weightedFrobeniusNorm_sub_tensorOrthProj_le
    {U₁ : Matrix n₁ m₁ ℝ} {U₂ : Matrix n₂ m₂ ℝ}
    (hU₁ : IsQOrthonormal (1 : Matrix n₁ n₁ ℝ) U₁)
    (hU₂ : IsQOrthonormal (1 : Matrix n₂ n₂ ℝ) U₂)
    (A : Matrix n₁ n₂ ℝ) (C : Matrix m₁ m₂ ℝ) :
    weightedFrobeniusNorm (1 : Matrix n₁ n₁ ℝ) (1 : Matrix n₂ n₂ ℝ) (A - tensorOrthProj U₁ U₂ A) ≤
      weightedFrobeniusNorm (1 : Matrix n₁ n₁ ℝ) (1 : Matrix n₂ n₂ ℝ)
        (A - tensorSynthesisOp U₁ U₂ C) := by
  rw [weightedFrobeniusNorm_def, weightedFrobeniusNorm_def,
    weightedFrobeniusNormSq_sub_tensorSynthesisOp_eq hU₁ hU₂ A C]
  refine Real.sqrt_le_sqrt (le_add_of_nonneg_right ?_)
  exact weightedFrobeniusInner_self_nonneg (PosDef.one (n := m₁) (R := ℝ)).posSemidef
    (PosDef.one (n := m₂) (R := ℝ)).posSemidef _

end RealOrthogonalProjection

end TensorModeOperators

/-! ### 2. Matrix Masking Operators, Khatri–Rao Reductions, and Two-Sided DEIM -/

section MatrixMaskAndTwoSidedDeim

section MaskNat

variable {R : Type*} {m₁ m₂ : ℕ} {n₁ n₂ : Type*}

/-- Canonical bijection identifying column-major entries `Fin m₂ × Fin m₁` of an `m₁ × m₂` mask
matrix with linear sample indices `Fin (m₁ * m₂)`. -/
def maskIndexEquiv (m₁ m₂ : ℕ) : Fin m₂ × Fin m₁ ≃ Fin (m₁ * m₂) :=
  finProdFinEquiv.trans (finCongr (mul_comm m₂ m₁))

/-- Definitional expansion of `Matrix.maskIndexEquiv`. -/
theorem maskIndexEquiv_def (m₁ m₂ : ℕ) :
    maskIndexEquiv m₁ m₂ = finProdFinEquiv.trans (finCongr (mul_comm m₂ m₁)) := by rfl

/-- Matrix masking operator `M(X) : Matrix (Fin m₁) (Fin m₂) R` packing the `m₁ * m₂` samples
`X (pts s).1 (pts s).2` column-by-column into an `m₁ × m₂` matrix. -/
def matrixMask (pts : Fin (m₁ * m₂) → n₁ × n₂) (X : Matrix n₁ n₂ R) :
    Matrix (Fin m₁) (Fin m₂) R :=
  Matrix.of fun a b ↦
    X (pts (maskIndexEquiv m₁ m₂ (b, a))).1 (pts (maskIndexEquiv m₁ m₂ (b, a))).2

/-- Definitional expansion of `Matrix.matrixMask`. -/
theorem matrixMask_def (pts : Fin (m₁ * m₂) → n₁ × n₂) (X : Matrix n₁ n₂ R) :
    matrixMask pts X = Matrix.of fun a b ↦
      X (pts (maskIndexEquiv m₁ m₂ (b, a))).1 (pts (maskIndexEquiv m₁ m₂ (b, a))).2 := by rfl

/-- Entrywise evaluation of `Matrix.matrixMask`. -/
@[simp, grind =]
theorem matrixMask_apply (pts : Fin (m₁ * m₂) → n₁ × n₂) (X : Matrix n₁ n₂ R)
    (a : Fin m₁) (b : Fin m₂) :
    matrixMask pts X a b =
      X (pts (maskIndexEquiv m₁ m₂ (b, a))).1 (pts (maskIndexEquiv m₁ m₂ (b, a))).2 := by rfl

/-- Reshaped vectorization of `M : Matrix (Fin m₁) (Fin m₂) R` into row-major iteration order
`Fin m₁ × Fin m₂ → R`. -/
def maskVec (M : Matrix (Fin m₁) (Fin m₂) R) : Fin m₁ × Fin m₂ → R :=
  M.vec ∘ (maskIndexEquiv m₁ m₂).symm ∘ finProdFinEquiv

/-- Definitional expansion of `Matrix.maskVec`. -/
theorem maskVec_def (M : Matrix (Fin m₁) (Fin m₂) R) :
    maskVec M = M.vec ∘ (maskIndexEquiv m₁ m₂).symm ∘ finProdFinEquiv := by rfl

/-- Evaluation of `Matrix.maskVec` on `Matrix.matrixMask pts X` at `(k, l) : Fin m₁ × Fin m₂`. -/
@[simp, grind =]
theorem maskVec_matrixMask_apply (pts : Fin (m₁ * m₂) → n₁ × n₂) (X : Matrix n₁ n₂ R)
    (kl : Fin m₁ × Fin m₂) :
    maskVec (matrixMask pts X) kl =
      X (pts (finProdFinEquiv kl)).1 (pts (finProdFinEquiv kl)).2 := by
  change (matrixMask pts X) ((maskIndexEquiv m₁ m₂).symm (finProdFinEquiv kl)).2
    ((maskIndexEquiv m₁ m₂).symm (finProdFinEquiv kl)).1 =
    X (pts (finProdFinEquiv kl)).1 (pts (finProdFinEquiv kl)).2
  rw [matrixMask_apply]
  simp

/-- **Khatri–Rao mask identity**: `maskVec (matrixMask pts X) = (E₂ ⊙ₖᵣ E₁)ᵀ *ᵥ X.vec` where `E₁`
and `E₂` select the row and column coordinates of `pts`. -/
theorem maskVec_matrixMask {n₁ n₂ : ℕ} (pts : Fin (m₁ * m₂) → Fin n₁ × Fin n₂)
    (X : Matrix (Fin n₁) (Fin n₂) ℝ) :
    let E₁ : Matrix (Fin n₁) (Fin m₁ × Fin m₂) ℝ :=
      deimSelectionMatrix fun kl ↦ (pts (finProdFinEquiv kl)).1
    let E₂ : Matrix (Fin n₂) (Fin m₁ × Fin m₂) ℝ :=
      deimSelectionMatrix fun kl ↦ (pts (finProdFinEquiv kl)).2
    maskVec (matrixMask pts X) = (E₂ ⊙ₖᵣ E₁)ᵀ *ᵥ X.vec := by
  dsimp only
  ext kl
  rw [maskVec_matrixMask_apply, mulVec, dotProduct, Fintype.sum_prod_type]
  simp [deimSelectionMatrix_apply]

/-- **Khatri–Rao action on tensor-basis synthesis**:
`maskVec (matrixMask pts (U₁ * X * U₂ᵀ)) = ((E₂ᵀ * U₂)ᵀ ⊙ₖᵣ (E₁ᵀ * U₁)ᵀ)ᵀ *ᵥ X.vec`. -/
theorem maskVec_matrixMask_tensorSynthesisOp {n₁ n₂ : ℕ}
    (pts : Fin (m₁ * m₂) → Fin n₁ × Fin n₂)
    (U₁ : Matrix (Fin n₁) (Fin m₁) ℝ) (U₂ : Matrix (Fin n₂) (Fin m₂) ℝ)
    (X : Matrix (Fin m₁) (Fin m₂) ℝ) :
    let E₁ : Matrix (Fin n₁) (Fin m₁ × Fin m₂) ℝ :=
      deimSelectionMatrix fun kl ↦ (pts (finProdFinEquiv kl)).1
    let E₂ : Matrix (Fin n₂) (Fin m₁ × Fin m₂) ℝ :=
      deimSelectionMatrix fun kl ↦ (pts (finProdFinEquiv kl)).2
    maskVec (matrixMask pts (tensorSynthesisOp U₁ U₂ X)) =
      ((E₂ᵀ * U₂)ᵀ ⊙ₖᵣ (E₁ᵀ * U₁)ᵀ)ᵀ *ᵥ X.vec := by
  dsimp only
  rw [maskVec_matrixMask, vec_tensorSynthesisOp, mulVec_mulVec]
  conv_lhs => rw [← transpose_transpose (U₂ ⊗ₖ U₁), transpose_kronecker]
  rw [← transpose_mul, mul_kronecker_mul_khatriRao]
  simp only [transpose_mul, transpose_transpose]

end MaskNat

section TwoSidedDeim

variable {m₁ m₂ n₁ n₂ k₁ k₂ : Type*}

/-- Fast two-sided DEIM / TEIM matrix interpolant
`U₁ * (E₁ᵀ * U₁)⁻¹ * (E₁ᵀ * A * E₂) * (U₂ * (E₂ᵀ * U₂)⁻¹)ᵀ`. -/
noncomputable def teimInterp [Fintype m₁] [Fintype m₂] [Fintype n₁] [Fintype n₂]
    [DecidableEq m₁] [DecidableEq m₂]
    (U₁ : Matrix n₁ m₁ ℝ) (U₂ : Matrix n₂ m₂ ℝ)
    (E₁ : Matrix n₁ m₁ ℝ) (E₂ : Matrix n₂ m₂ ℝ)
    (A : Matrix n₁ n₂ ℝ) : Matrix n₁ n₂ ℝ :=
  U₁ * (E₁ᵀ * U₁)⁻¹ * (E₁ᵀ * A * E₂) * (U₂ * (E₂ᵀ * U₂)⁻¹)ᵀ

/-- Definitional expansion of `Matrix.teimInterp`. -/
theorem teimInterp_def [Fintype m₁] [Fintype m₂] [Fintype n₁] [Fintype n₂]
    [DecidableEq m₁] [DecidableEq m₂]
    (U₁ : Matrix n₁ m₁ ℝ) (U₂ : Matrix n₂ m₂ ℝ)
    (E₁ : Matrix n₁ m₁ ℝ) (E₂ : Matrix n₂ m₂ ℝ)
    (A : Matrix n₁ n₂ ℝ) :
    teimInterp U₁ U₂ E₁ E₂ A = U₁ * (E₁ᵀ * U₁)⁻¹ * (E₁ᵀ * A * E₂) * (U₂ * (E₂ᵀ * U₂)⁻¹)ᵀ := by
  rfl

/-- Two-sided 1D DEIM projector factorization:
`teimInterp U₁ U₂ E₁ E₂ A = deimProj U₁ E₁ * A * (deimProj U₂ E₂)ᵀ`. -/
theorem teimInterp_eq_deimProj [Fintype m₁] [Fintype m₂] [Fintype n₁] [Fintype n₂]
    [DecidableEq m₁] [DecidableEq m₂]
    (U₁ : Matrix n₁ m₁ ℝ) (U₂ : Matrix n₂ m₂ ℝ)
    (E₁ : Matrix n₁ m₁ ℝ) (E₂ : Matrix n₂ m₂ ℝ)
    (A : Matrix n₁ n₂ ℝ) :
    teimInterp U₁ U₂ E₁ E₂ A = deimProj U₁ E₁ * A * (deimProj U₂ E₂)ᵀ := by
  simp only [teimInterp_def, deimProj_def, transpose_mul, transpose_transpose, Matrix.mul_assoc]

/-- Exact coordinate interpolation of `Matrix.teimInterp` on `E₁ᵀ * · * E₂` whenever `E₁ᵀ * U₁`
and `E₂ᵀ * U₂` are invertible. -/
theorem transpose_mul_teimInterp_mul [Fintype m₁] [Fintype m₂] [Fintype n₁] [Fintype n₂]
    [DecidableEq m₁] [DecidableEq m₂]
    {U₁ : Matrix n₁ m₁ ℝ} {U₂ : Matrix n₂ m₂ ℝ}
    {E₁ : Matrix n₁ m₁ ℝ} {E₂ : Matrix n₂ m₂ ℝ}
    (h₁ : IsUnit (E₁ᵀ * U₁)) (h₂ : IsUnit (E₂ᵀ * U₂)) (A : Matrix n₁ n₂ ℝ) :
    E₁ᵀ * teimInterp U₁ U₂ E₁ E₂ A * E₂ = E₁ᵀ * A * E₂ := by
  rw [teimInterp_eq_deimProj]
  calc E₁ᵀ * (deimProj U₁ E₁ * A * (deimProj U₂ E₂)ᵀ) * E₂
      = (E₁ᵀ * deimProj U₁ E₁) * A * (E₂ᵀ * deimProj U₂ E₂)ᵀ := by
        simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
    _ = E₁ᵀ * A * E₂ := by
        rw [transpose_mul_deimProj h₁, transpose_mul_deimProj h₂, transpose_transpose]

/-- Exact reproduction of `Matrix.teimInterp` on `tensorSynthesisOp U₁ U₂ C`. -/
theorem teimInterp_tensorSynthesisOp [Fintype m₁] [Fintype m₂] [Fintype n₁] [Fintype n₂]
    [DecidableEq m₁] [DecidableEq m₂]
    {U₁ : Matrix n₁ m₁ ℝ} {U₂ : Matrix n₂ m₂ ℝ}
    {E₁ : Matrix n₁ m₁ ℝ} {E₂ : Matrix n₂ m₂ ℝ}
    (h₁ : IsUnit (E₁ᵀ * U₁)) (h₂ : IsUnit (E₂ᵀ * U₂)) (C : Matrix m₁ m₂ ℝ) :
    teimInterp U₁ U₂ E₁ E₂ (tensorSynthesisOp U₁ U₂ C) = tensorSynthesisOp U₁ U₂ C := by
  rw [teimInterp_eq_deimProj, tensorSynthesisOp_def]
  calc deimProj U₁ E₁ * (U₁ * C * U₂ᵀ) * (deimProj U₂ E₂)ᵀ
      = (deimProj U₁ E₁ * U₁) * C * (deimProj U₂ E₂ * U₂)ᵀ := by
        simp only [transpose_mul, Matrix.mul_assoc]
    _ = U₁ * C * U₂ᵀ := by rw [deimProj_mul_left h₁, deimProj_mul_left h₂]

/-- Kronecker vectorization of `Matrix.teimInterp`:
`(teimInterp U₁ U₂ E₁ E₂ A).vec = (deimProj U₂ E₂ ⊗ₖ deimProj U₁ E₁) *ᵥ A.vec`. -/
theorem vec_teimInterp [Fintype m₁] [Fintype m₂] [Fintype n₁] [Fintype n₂]
    [DecidableEq m₁] [DecidableEq m₂]
    (U₁ : Matrix n₁ m₁ ℝ) (U₂ : Matrix n₂ m₂ ℝ)
    (E₁ : Matrix n₁ m₁ ℝ) (E₂ : Matrix n₂ m₂ ℝ)
    (A : Matrix n₁ n₂ ℝ) :
    (teimInterp U₁ U₂ E₁ E₂ A).vec = (deimProj U₂ E₂ ⊗ₖ deimProj U₁ E₁) *ᵥ A.vec := by
  rw [teimInterp_eq_deimProj, ← kronecker_mulVec_vec]

private lemma weightedFrobeniusNormSq_eq_sum_col {a b : Type*} [Fintype a] [Fintype b]
    [DecidableEq a] [DecidableEq b] (M : Matrix a b ℝ) :
    weightedFrobeniusNormSq (1 : Matrix a a ℝ) (1 : Matrix b b ℝ) M =
      ∑ j : b, dotProduct (fun i ↦ M i j) (fun i ↦ M i j) := by
  rw [weightedFrobeniusNormSq_def, weightedFrobeniusInner_def, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Matrix.one_mul, Matrix.mul_one, dotProduct]

private lemma weightedFrobeniusNorm_mul_le_qOpNorm {a b c : Type*} [Fintype a] [Fintype b]
    [Fintype c] [DecidableEq a] [DecidableEq b] [DecidableEq c]
    (P : Matrix a b ℝ) (M : Matrix b c ℝ) :
    weightedFrobeniusNorm (1 : Matrix a a ℝ) (1 : Matrix c c ℝ) (P * M) ≤
      qOpNormFromTo (1 : Matrix b b ℝ) (1 : Matrix a a ℝ) P *
        weightedFrobeniusNorm (1 : Matrix b b ℝ) (1 : Matrix c c ℝ) M := by
  have hP0 : 0 ≤ qOpNormFromTo (1 : Matrix b b ℝ) (1 : Matrix a a ℝ) P :=
    qOpNormFromTo_nonneg _ _ _
  rw [weightedFrobeniusNorm_def, weightedFrobeniusNorm_def, ← Real.sqrt_sq hP0,
    ← Real.sqrt_mul (sq_nonneg _)]
  refine Real.sqrt_le_sqrt ?_
  rw [weightedFrobeniusNormSq_eq_sum_col, weightedFrobeniusNormSq_eq_sum_col, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  let v : b → ℝ := fun k ↦ M k j
  have hcol : (fun i ↦ (P * M) i j) = P *ᵥ v := by
    ext i; simp [v, Matrix.mul_apply, mulVec, dotProduct]
  have hq := qNorm_mulVec_le_qOpNormFromTo (PosDef.one (n := b) (R := ℝ))
    (PosDef.one (n := a) (R := ℝ)).posSemidef P v
  have hnonneg : -(qOpNormFromTo (1 : Matrix b b ℝ) (1 : Matrix a a ℝ) P * qNorm 1 v) ≤
      qNorm (1 : Matrix a a ℝ) (P *ᵥ v) := by
    have h1 := qNorm_nonneg (1 : Matrix a a ℝ) (P *ᵥ v)
    have h2 := mul_nonneg hP0 (qNorm_nonneg (1 : Matrix b b ℝ) v)
    linarith
  have hsq : qNorm 1 (P *ᵥ v) ^ 2 ≤ (qOpNormFromTo 1 1 P * qNorm 1 v) ^ 2 :=
    sq_le_sq' hnonneg hq
  rw [qNorm_def, qNorm_def, mul_pow,
    Real.sq_sqrt (qNormSq_nonneg (PosDef.one (n := a) (R := ℝ)).posSemidef _),
    Real.sq_sqrt (qNormSq_nonneg (PosDef.one (n := b) (R := ℝ)).posSemidef _),
    qNormSq_one, qNormSq_one] at hsq
  simpa only [hcol] using hsq

private lemma weightedFrobeniusNorm_transpose {a b : Type*} [Fintype a] [Fintype b]
    [DecidableEq a] [DecidableEq b] (M : Matrix a b ℝ) :
    weightedFrobeniusNorm (1 : Matrix b b ℝ) (1 : Matrix a a ℝ) Mᵀ =
      weightedFrobeniusNorm (1 : Matrix a a ℝ) (1 : Matrix b b ℝ) M := by
  rw [weightedFrobeniusNorm_def, weightedFrobeniusNorm_def]
  congr 1
  simp only [weightedFrobeniusNormSq_def, weightedFrobeniusInner_def, Matrix.one_mul,
    Matrix.mul_one, transpose_apply]
  rw [Finset.sum_comm]

private lemma weightedFrobeniusNorm_add_le {a b : Type*} [Fintype a] [Fintype b]
    [DecidableEq a] [DecidableEq b] (X Y : Matrix a b ℝ) :
    weightedFrobeniusNorm (1 : Matrix a a ℝ) (1 : Matrix b b ℝ) (X + Y) ≤
      weightedFrobeniusNorm (1 : Matrix a a ℝ) (1 : Matrix b b ℝ) X +
        weightedFrobeniusNorm (1 : Matrix a a ℝ) (1 : Matrix b b ℝ) Y := by
  have hX0 : 0 ≤ weightedFrobeniusNormSq (1 : Matrix a a ℝ) (1 : Matrix b b ℝ) X :=
    weightedFrobeniusInner_self_nonneg (PosDef.one (n := a) (R := ℝ)).posSemidef
      (PosDef.one (n := b) (R := ℝ)).posSemidef X
  have hY0 : 0 ≤ weightedFrobeniusNormSq (1 : Matrix a a ℝ) (1 : Matrix b b ℝ) Y :=
    weightedFrobeniusInner_self_nonneg (PosDef.one (n := a) (R := ℝ)).posSemidef
      (PosDef.one (n := b) (R := ℝ)).posSemidef Y
  have hcs :
      weightedFrobeniusInner (1 : Matrix a a ℝ) (1 : Matrix b b ℝ) X Y ≤
        weightedFrobeniusNorm (1 : Matrix a a ℝ) (1 : Matrix b b ℝ) X *
          weightedFrobeniusNorm (1 : Matrix a a ℝ) (1 : Matrix b b ℝ) Y := by
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (a × b))
      (fun p ↦ X p.1 p.2) (fun p ↦ Y p.1 p.2)
    have hsqrt := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at hsqrt
    have hinner :
        (∑ p : a × b, X p.1 p.2 * Y p.1 p.2) =
          weightedFrobeniusInner (1 : Matrix a a ℝ) (1 : Matrix b b ℝ) X Y := by
      simp only [weightedFrobeniusInner_def, Matrix.one_mul, Matrix.mul_one, Fintype.sum_prod_type]
    have hnx :
        √(∑ p : a × b, X p.1 p.2 ^ 2) =
          weightedFrobeniusNorm (1 : Matrix a a ℝ) (1 : Matrix b b ℝ) X := by
      simp only [weightedFrobeniusNorm_def, weightedFrobeniusNormSq_def, weightedFrobeniusInner_def,
        Matrix.one_mul, Matrix.mul_one, Fintype.sum_prod_type, sq]
    have hny :
        √(∑ p : a × b, Y p.1 p.2 ^ 2) =
          weightedFrobeniusNorm (1 : Matrix a a ℝ) (1 : Matrix b b ℝ) Y := by
      simp only [weightedFrobeniusNorm_def, weightedFrobeniusNormSq_def, weightedFrobeniusInner_def,
        Matrix.one_mul, Matrix.mul_one, Fintype.sum_prod_type, sq]
    rw [hinner, hnx, hny] at hsqrt
    exact (le_abs_self _).trans hsqrt
  have hfold :
      weightedFrobeniusNormSq (1 : Matrix a a ℝ) (1 : Matrix b b ℝ) X +
          2 * (weightedFrobeniusNorm (1 : Matrix a a ℝ) (1 : Matrix b b ℝ) X *
            weightedFrobeniusNorm (1 : Matrix a a ℝ) (1 : Matrix b b ℝ) Y) +
          weightedFrobeniusNormSq (1 : Matrix a a ℝ) (1 : Matrix b b ℝ) Y =
        (weightedFrobeniusNorm (1 : Matrix a a ℝ) (1 : Matrix b b ℝ) X +
          weightedFrobeniusNorm (1 : Matrix a a ℝ) (1 : Matrix b b ℝ) Y) ^ 2 := by
    rw [add_sq, weightedFrobeniusNorm_def, weightedFrobeniusNorm_def,
      Real.sq_sqrt hX0, Real.sq_sqrt hY0]
    ring
  have hle :
      weightedFrobeniusNormSq (1 : Matrix a a ℝ) (1 : Matrix b b ℝ) X +
          2 * weightedFrobeniusInner (1 : Matrix a a ℝ) (1 : Matrix b b ℝ) X Y +
          weightedFrobeniusNormSq (1 : Matrix a a ℝ) (1 : Matrix b b ℝ) Y ≤
        (weightedFrobeniusNorm (1 : Matrix a a ℝ) (1 : Matrix b b ℝ) X +
          weightedFrobeniusNorm (1 : Matrix a a ℝ) (1 : Matrix b b ℝ) Y) ^ 2 := by
    rw [← hfold]
    linarith [hcs]
  rw [weightedFrobeniusNorm_def, weightedFrobeniusNormSq_add isSymm_one isSymm_one]
  exact (Real.sqrt_le_sqrt hle).trans_eq (Real.sqrt_sq (add_nonneg
    (weightedFrobeniusNorm_nonneg _ _ _) (weightedFrobeniusNorm_nonneg _ _ _)))

/-- **A priori Frobenius error bound for two-sided DEIM / TEIM**:
for orthonormal mode matrices `U₁, U₂` and injective sample maps `p₁, p₂`,
`‖A - teimInterp U₁ U₂ E₁ E₂ A‖_F ≤ ‖(E₁ᵀ * U₁)⁻¹‖_2 * ‖(1 - U₁ * U₁ᵀ) * A‖_F +
‖(E₁ᵀ * U₁)⁻¹‖_2 * ‖(E₂ᵀ * U₂)⁻¹‖_2 * ‖A * (1 - U₂ * U₂ᵀ)ᵀ‖_F`. -/
theorem weightedFrobeniusNorm_sub_teimInterp_le {m₁ m₂ n₁ n₂ : ℕ}
    [Nonempty (Fin m₁)] [Nonempty (Fin m₂)]
    {U₁ : Matrix (Fin n₁) (Fin m₁) ℝ} {U₂ : Matrix (Fin n₂) (Fin m₂) ℝ}
    (hU₁ : IsQOrthonormal (1 : Matrix (Fin n₁) (Fin n₁) ℝ) U₁)
    (hU₂ : IsQOrthonormal (1 : Matrix (Fin n₂) (Fin n₂) ℝ) U₂)
    {p₁ : Fin m₁ → Fin n₁} {p₂ : Fin m₂ → Fin n₂}
    (hp₁ : Function.Injective p₁) (hp₂ : Function.Injective p₂)
    (h₁ : IsUnit ((deimSelectionMatrix p₁)ᵀ * U₁))
    (h₂ : IsUnit ((deimSelectionMatrix p₂)ᵀ * U₂))
    (A : Matrix (Fin n₁) (Fin n₂) ℝ) :
    let E₁ := deimSelectionMatrix p₁
    let E₂ := deimSelectionMatrix p₂
    weightedFrobeniusNorm (1 : Matrix (Fin n₁) (Fin n₁) ℝ) (1 : Matrix (Fin n₂) (Fin n₂) ℝ)
        (A - teimInterp U₁ U₂ E₁ E₂ A) ≤
      qOpNorm (1 : Matrix (Fin m₁) (Fin m₁) ℝ) (E₁ᵀ * U₁)⁻¹ *
        weightedFrobeniusNorm (1 : Matrix (Fin n₁) (Fin n₁) ℝ) (1 : Matrix (Fin n₂) (Fin n₂) ℝ)
          ((1 - qOrthProj (1 : Matrix (Fin n₁) (Fin n₁) ℝ) U₁) * A) +
      qOpNorm (1 : Matrix (Fin m₁) (Fin m₁) ℝ) (E₁ᵀ * U₁)⁻¹ *
        qOpNorm (1 : Matrix (Fin m₂) (Fin m₂) ℝ) (E₂ᵀ * U₂)⁻¹ *
        weightedFrobeniusNorm (1 : Matrix (Fin n₁) (Fin n₁) ℝ) (1 : Matrix (Fin n₂) (Fin n₂) ℝ)
          (A * (1 - qOrthProj (1 : Matrix (Fin n₂) (Fin n₂) ℝ) U₂)ᵀ) := by
  dsimp only
  let E₁ := deimSelectionMatrix p₁
  let E₂ := deimSelectionMatrix p₂
  let P₁ := deimProj U₁ E₁
  let P₂ := deimProj U₂ E₂
  have hsplit : A - teimInterp U₁ U₂ E₁ E₂ A = (1 - P₁) * A + P₁ * ((1 - P₂) * Aᵀ)ᵀ := by
    rw [teimInterp_eq_deimProj]
    simp only [P₁, P₂, transpose_mul, transpose_sub, transpose_transpose,
      Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_assoc]
    abel
  rw [hsplit]
  refine (weightedFrobeniusNorm_add_le _ _).trans (add_le_add ?_ ?_)
  · have hfac :
        (1 - P₁) * A = (1 - P₁) * ((1 - qOrthProj (1 : Matrix (Fin n₁) (Fin n₁) ℝ) U₁) * A) := by
      rw [← Matrix.mul_assoc, one_sub_deimProj_mul_one_sub_qOrthProj _ h₁]
    rw [hfac]
    refine (weightedFrobeniusNorm_mul_le_qOpNorm _ _).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (weightedFrobeniusNorm_nonneg _ _ _)
    rw [← qOpNorm_def]
    exact (qOpNorm_one_sub_deimProj_le_qOpNorm_deimProj
      (PosDef.one (n := Fin n₁) (R := ℝ)) h₁).trans_eq
      (qOpNorm_deimProj_eq_qOpNorm_inv hU₁ hp₁)
  · have hfac : (1 - P₂) * Aᵀ =
        (1 - P₂) * ((1 - qOrthProj (1 : Matrix (Fin n₂) (Fin n₂) ℝ) U₂) * Aᵀ) := by
      rw [← Matrix.mul_assoc, one_sub_deimProj_mul_one_sub_qOrthProj _ h₂]
    refine (weightedFrobeniusNorm_mul_le_qOpNorm P₁ _).trans ?_
    rw [← qOpNorm_def, qOpNorm_deimProj_eq_qOpNorm_inv hU₁ hp₁,
      weightedFrobeniusNorm_transpose, hfac, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (qOpNorm_nonneg _ _)
    refine (weightedFrobeniusNorm_mul_le_qOpNorm _ _).trans ?_
    have htr :
        weightedFrobeniusNorm (1 : Matrix (Fin n₂) (Fin n₂) ℝ) (1 : Matrix (Fin n₁) (Fin n₁) ℝ)
            ((1 - qOrthProj (1 : Matrix (Fin n₂) (Fin n₂) ℝ) U₂) * Aᵀ) =
          weightedFrobeniusNorm (1 : Matrix (Fin n₁) (Fin n₁) ℝ) (1 : Matrix (Fin n₂) (Fin n₂) ℝ)
            (A * (1 - qOrthProj (1 : Matrix (Fin n₂) (Fin n₂) ℝ) U₂)ᵀ) := by
      rw [← weightedFrobeniusNorm_transpose, transpose_mul, transpose_transpose]
    rw [htr]
    refine mul_le_mul_of_nonneg_right ?_ (weightedFrobeniusNorm_nonneg _ _ _)
    rw [← qOpNorm_def]
    exact (qOpNorm_one_sub_deimProj_le_qOpNorm_deimProj
      (PosDef.one (n := Fin n₂) (R := ℝ)) h₂).trans_eq
      (qOpNorm_deimProj_eq_qOpNorm_inv hU₂ hp₂)

/-- **Four-block orthogonal decomposition of two-sided DEIM**: when `Z = [Z₁ | Z₂]` and
`V = [V₁ | V₂]` satisfy `Z₁ * Z₁ᵀ + Z₂ * Z₂ᵀ = 1` and `V₁ * V₁ᵀ + V₂ * V₂ᵀ = 1` and `E₁ᵀ * Z₁`,
`E₂ᵀ * V₁` are invertible, `teimInterp Z₁ V₁ E₁ E₂ A` decomposes into `Z₁ * (Z₁ᵀ * A * V₁) * V₁ᵀ`
plus three explicit oblique remainder blocks. -/
theorem teimInterp_block_decomp
    [Fintype m₁] [Fintype m₂] [Fintype n₁] [Fintype n₂] [Fintype k₁] [Fintype k₂]
    [DecidableEq m₁] [DecidableEq m₂] [DecidableEq n₁] [DecidableEq n₂]
    {Z₁ : Matrix n₁ m₁ ℝ} {Z₂ : Matrix n₁ k₁ ℝ}
    {V₁ : Matrix n₂ m₂ ℝ} {V₂ : Matrix n₂ k₂ ℝ}
    {E₁ : Matrix n₁ m₁ ℝ} {E₂ : Matrix n₂ m₂ ℝ}
    (hZ : Z₁ * Z₁ᵀ + Z₂ * Z₂ᵀ = 1) (hV : V₁ * V₁ᵀ + V₂ * V₂ᵀ = 1)
    (h₁ : IsUnit (E₁ᵀ * Z₁)) (h₂ : IsUnit (E₂ᵀ * V₁))
    (A : Matrix n₁ n₂ ℝ) :
    let W₁ := Z₁ * (E₁ᵀ * Z₁)⁻¹
    let W₂ := V₁ * (E₂ᵀ * V₁)⁻¹
    let C₁₁ := Z₁ᵀ * A * V₁
    let C₁₂ := Z₁ᵀ * A * V₂
    let C₂₁ := Z₂ᵀ * A * V₁
    let C₂₂ := Z₂ᵀ * A * V₂
    teimInterp Z₁ V₁ E₁ E₂ A =
      Z₁ * C₁₁ * V₁ᵀ +
      W₁ * (E₁ᵀ * Z₂) * C₂₁ * V₁ᵀ +
      Z₁ * C₁₂ * (W₂ * (E₂ᵀ * V₂))ᵀ +
      W₁ * (E₁ᵀ * Z₂) * C₂₂ * (W₂ * (E₂ᵀ * V₂))ᵀ := by
  dsimp only
  have hL : Z₁ * (E₁ᵀ * Z₁)⁻¹ * E₁ᵀ = Z₁ * Z₁ᵀ + Z₁ * (E₁ᵀ * Z₁)⁻¹ * (E₁ᵀ * Z₂) * Z₂ᵀ := by
    calc Z₁ * (E₁ᵀ * Z₁)⁻¹ * E₁ᵀ
        = Z₁ * (E₁ᵀ * Z₁)⁻¹ * E₁ᵀ * (Z₁ * Z₁ᵀ + Z₂ * Z₂ᵀ) := by rw [hZ, Matrix.mul_one]
      _ = Z₁ * ((E₁ᵀ * Z₁)⁻¹ * (E₁ᵀ * Z₁)) * Z₁ᵀ +
            Z₁ * (E₁ᵀ * Z₁)⁻¹ * (E₁ᵀ * Z₂) * Z₂ᵀ := by
          simp only [Matrix.mul_add, Matrix.mul_assoc]
      _ = Z₁ * Z₁ᵀ + Z₁ * (E₁ᵀ * Z₁)⁻¹ * (E₁ᵀ * Z₂) * Z₂ᵀ := by
          rw [nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp h₁), Matrix.mul_one]
  have hR : V₁ * (E₂ᵀ * V₁)⁻¹ * E₂ᵀ = V₁ * V₁ᵀ + V₁ * (E₂ᵀ * V₁)⁻¹ * (E₂ᵀ * V₂) * V₂ᵀ := by
    calc V₁ * (E₂ᵀ * V₁)⁻¹ * E₂ᵀ
        = V₁ * (E₂ᵀ * V₁)⁻¹ * E₂ᵀ * (V₁ * V₁ᵀ + V₂ * V₂ᵀ) := by rw [hV, Matrix.mul_one]
      _ = V₁ * ((E₂ᵀ * V₁)⁻¹ * (E₂ᵀ * V₁)) * V₁ᵀ +
            V₁ * (E₂ᵀ * V₁)⁻¹ * (E₂ᵀ * V₂) * V₂ᵀ := by
          simp only [Matrix.mul_add, Matrix.mul_assoc]
      _ = V₁ * V₁ᵀ + V₁ * (E₂ᵀ * V₁)⁻¹ * (E₂ᵀ * V₂) * V₂ᵀ := by
          rw [nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp h₂), Matrix.mul_one]
  rw [teimInterp_eq_deimProj, deimProj_def, deimProj_def, hL, hR]
  simp only [transpose_add, transpose_mul, transpose_transpose, Matrix.add_mul, Matrix.mul_add,
    Matrix.mul_assoc]
  abel

end TwoSidedDeim

end MatrixMaskAndTwoSidedDeim

end Matrix
