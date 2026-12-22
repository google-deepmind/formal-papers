module

public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
public import TauCeti.Analysis.Matrix.L2OpNorm

import TauCeti.Analysis.InnerProductSpace.GramSchmidt.Ortho
import TauCeti.Analysis.Matrix.GramFactorization
public import TauCeti.Analysis.Matrix.EuclideanLin.Transpose

/-!
# Semidefinite Cholesky Factorization and Euclidean Gram Norms

For matrices over an `RCLike` scalar field `𝕜` ($\mathbb{R}$ or $\mathbb{C}$), this module
develops the Euclidean adjoint, quadratic-expansion, and Gram-norm calculus of
`Matrix.toEuclideanLin` and `Matrix.Norms.L2Operator`, extracts a canonical unit norm-attaining
eigenvector `Matrix.l2OpNormMaximizer`, proves the finite Gram–Schmidt expansion on arbitrary
finite linear orders, establishes upper-triangular and lower-triangular semidefinite Cholesky
factorizations together with universal factor-level invariants and the canonical chosen factor
`Matrix.PosSemidef.choleskyLower`, and exhibits $2 \times 2$ singular non-uniqueness and
indefinite non-factorizability witnesses.

## Main declarations

- `Matrix.mul_toEuclideanLin_apply`, 
  `Matrix.inner_toEuclideanLin_comm_of_isSymm`,
  `Matrix.inner_sub_toEuclideanLin_sub`, `Matrix.inner_sub_toEuclideanLin_sub_of_isSymm`:
  Euclidean composition, adjointness, and quadratic difference expansions.
- `Matrix.inner_conjTranspose_mul_self_toEuclideanLin`,
  `Matrix.inner_transpose_mul_self_toEuclideanLin`,
  `Matrix.sqrt_inner_transpose_mul_self_toEuclideanLin`,
  `Matrix.l2_opNorm_conjTranspose_mul_self_sq`, `Matrix.l2_opNorm_transpose_mul_self`,
  `Matrix.norm_toEuclideanLin_le`, `Matrix.norm_toEuclideanLin_smul_inv_norm_le`,
  `Matrix.norm_toEuclideanLin_eq_of_conjTranspose_mul_self_eq`,
  `Matrix.l2_opNorm_eq_of_conjTranspose_mul_self_eq`: Gram quadratic identities, transpose
  isometry, normalized action bounds, and Gram invariance of Euclidean action and operator norm.
- `Matrix.l2OpNormMaximizer`: canonical unit eigenvector of $A^{\mathrm{H}} A$ attaining
  `‖A.toEuclideanLin A.l2OpNormMaximizer‖ = ‖A‖` and
  `‖Aᴴ.toEuclideanLin (A.toEuclideanLin A.l2OpNormMaximizer)‖ = ‖A‖ ^ 2`.
- `InnerProductSpace.gramSchmidt_sum_Iic_eq`, `InnerProductSpace.gramSchmidt_sum_univ_eq`:
  expansion of any indexed family along its normalized Gram–Schmidt vectors, including zero
  residuals.
- `Matrix.PosSemidef.exists_isUpperTriangular_conjTranspose_mul_self`,
  `Matrix.posSemidef_iff_exists_isUpperTriangular_conjTranspose_mul_self`,
  `Matrix.PosSemidef.exists_isLowerTriangular_conjTranspose_mul_self`,
  `Matrix.posSemidef_iff_exists_isLowerTriangular_conjTranspose_mul_self`,
  `Matrix.PosSemidef.exists_isLowerTriangular_transpose_mul_self`,
  `Matrix.posSemidef_iff_exists_isLowerTriangular_transpose_mul_self`,
  `Matrix.PosSemidef.exists_isLowerTriangular_mul_conjTranspose_self`,
  `Matrix.posSemidef_iff_exists_isLowerTriangular_mul_conjTranspose_self`: semidefinite Cholesky
  characterizations in upper-triangular Gram, lower-triangular Gram, and lower-triangular outer
  forms.
- `Matrix.rank_eq_of_eq_conjTranspose_mul_self`, `Matrix.rank_eq_of_eq_transpose_mul_self`,
  `Matrix.l2_opNorm_sq_eq_of_eq_conjTranspose_mul_self`,
  `Matrix.l2_opNorm_sq_eq_of_eq_transpose_mul_self`,
  `Matrix.l2_opNorm_eq_sqrt_of_eq_conjTranspose_mul_self`,
  `Matrix.l2_opNorm_eq_sqrt_of_eq_transpose_mul_self`,
  `Matrix.IsLowerTriangular.det_conjTranspose_mul_self_eq_prod_diag_sq`,
  `Matrix.IsLowerTriangular.det_transpose_mul_self_eq_prod_diag_sq`,
  `Matrix.IsLowerTriangular.det_eq_prod_diag_sq_of_eq_conjTranspose_mul_self`,
  `Matrix.IsLowerTriangular.det_eq_prod_diag_sq_of_eq_transpose_mul_self`: universal rank,
  Euclidean `ℓ₂` operator-norm, and squared diagonal-product determinant invariants for arbitrary
  Gram and lower-triangular factors.
- `Matrix.PosSemidef.choleskyLower`: canonical lower-triangular nonnegative-diagonal Gram factor
  satisfying `hM.choleskyLowerᴴ * hM.choleskyLower = M`, with rank, Euclidean operator norm, and
  squared diagonal-product determinant identities, alongside `Fin 2` non-uniqueness and indefinite
  obstruction witnesses.

## Source correspondence

- `Matrix.l2OpNormMaximizer`, `Matrix.l2OpNormMaximizer_def`,
  `Matrix.PosSemidef.choleskyLower`, `Matrix.PosSemidef.choleskyLower_def`.
- `Matrix.mul_toEuclideanLin_apply`,
  
  `Matrix.inner_toEuclideanLin_comm_of_isSymm`,
  `Matrix.inner_sub_toEuclideanLin_sub`, `Matrix.inner_sub_toEuclideanLin_sub_of_isSymm`,
  `Matrix.inner_conjTranspose_mul_self_toEuclideanLin`,
  `Matrix.inner_transpose_mul_self_toEuclideanLin`,
  `Matrix.sqrt_inner_transpose_mul_self_toEuclideanLin`,
  `Matrix.l2_opNorm_le_of_forall_norm_toEuclideanLin_le`, `Matrix.norm_toEuclideanLin_le`,
  `Matrix.norm_toEuclideanLin_smul_inv_norm_le`,
  `Matrix.l2_opNorm_conjTranspose_mul_self_sq`, `Matrix.l2_opNorm_transpose_mul_self`,
  `Matrix.norm_toEuclideanLin_eq_of_conjTranspose_mul_self_eq`,
  `Matrix.norm_toEuclideanLin_eq_of_transpose_mul_self_eq`,
  `Matrix.l2_opNorm_eq_of_conjTranspose_mul_self_eq`,
  `Matrix.l2_opNorm_eq_of_transpose_mul_self_eq`, `Matrix.norm_l2OpNormMaximizer`,
  `Matrix.conjTranspose_mul_self_toEuclideanLin_l2OpNormMaximizer`,
  `Matrix.transpose_mul_self_toEuclideanLin_l2OpNormMaximizer`,
  `Matrix.norm_toEuclideanLin_l2OpNormMaximizer`,
  `Matrix.norm_conjTranspose_toEuclideanLin_l2OpNormMaximizer`,
  `Matrix.norm_transpose_toEuclideanLin_l2OpNormMaximizer`.
- `InnerProductSpace.gramSchmidt_sum_Iic_eq`,
  `InnerProductSpace.gramSchmidt_sum_univ_eq`,
  `Matrix.PosSemidef.exists_isUpperTriangular_conjTranspose_mul_self`,
  `Matrix.posSemidef_iff_exists_isUpperTriangular_conjTranspose_mul_self`,
  `Matrix.PosSemidef.exists_isUpperTriangular_transpose_mul_self`,
  `Matrix.posSemidef_iff_exists_isUpperTriangular_transpose_mul_self`,
  `Matrix.PosSemidef.exists_isLowerTriangular_conjTranspose_mul_self`,
  `Matrix.posSemidef_iff_exists_isLowerTriangular_conjTranspose_mul_self`,
  `Matrix.PosSemidef.exists_isLowerTriangular_transpose_mul_self`,
  `Matrix.posSemidef_iff_exists_isLowerTriangular_transpose_mul_self`,
  `Matrix.PosSemidef.exists_isLowerTriangular_mul_conjTranspose_self`,
  `Matrix.posSemidef_iff_exists_isLowerTriangular_mul_conjTranspose_self`,
  `Matrix.PosSemidef.exists_isLowerTriangular_mul_transpose_self`,
  `Matrix.posSemidef_iff_exists_isLowerTriangular_mul_transpose_self`,
  `Matrix.rank_eq_of_eq_conjTranspose_mul_self`,
  `Matrix.rank_eq_of_eq_transpose_mul_self`,
  `Matrix.l2_opNorm_sq_eq_of_eq_conjTranspose_mul_self`,
  `Matrix.l2_opNorm_sq_eq_of_eq_transpose_mul_self`,
  `Matrix.l2_opNorm_eq_sqrt_of_eq_conjTranspose_mul_self`,
  `Matrix.l2_opNorm_eq_sqrt_of_eq_transpose_mul_self`,
  `Matrix.IsLowerTriangular.det_conjTranspose_mul_self_eq_prod_diag_sq`,
  `Matrix.IsLowerTriangular.det_transpose_mul_self_eq_prod_diag_sq`,
  `Matrix.IsLowerTriangular.det_eq_prod_diag_sq_of_eq_conjTranspose_mul_self`,
  `Matrix.IsLowerTriangular.det_eq_prod_diag_sq_of_eq_transpose_mul_self`,
  `Matrix.PosSemidef.isLowerTriangular_choleskyLower`,
  `Matrix.PosSemidef.choleskyLower_diag_nonneg`,
  `Matrix.PosSemidef.eq_conjTranspose_choleskyLower_mul_self`,
  `Matrix.PosSemidef.conjTranspose_choleskyLower_mul_self`,
  `Matrix.PosSemidef.eq_transpose_choleskyLower_mul_self`,
  `Matrix.PosSemidef.transpose_choleskyLower_mul_self`,
  `Matrix.PosSemidef.norm_choleskyLower_toEuclideanLin_sq`,
  `Matrix.PosSemidef.norm_choleskyLower_toEuclideanLin_real`,
  `Matrix.PosSemidef.rank_choleskyLower`, `Matrix.PosSemidef.l2_opNorm_choleskyLower_sq`,
  `Matrix.PosSemidef.l2_opNorm_choleskyLower`,
  `Matrix.PosSemidef.det_eq_prod_choleskyLower_diag_sq`,
  `Matrix.choleskyNonUniqueLeftFinTwo`, `Matrix.choleskyNonUniqueLeftFinTwo_def`,
  `Matrix.choleskyNonUniqueLeftFinTwo_apply`, `Matrix.choleskyNonUniqueRightFinTwo`,
  `Matrix.choleskyNonUniqueRightFinTwo_def`, `Matrix.choleskyNonUniqueRightFinTwo_apply`,
  `Matrix.exists_ne_isLowerTriangular_transpose_mul_self_eq_fin_two`,
  `Matrix.isSymm_and_not_posSemidef_diagonal_fin_two`.

## References

* Alexandre J. Chorin, Xuemin Tu, *Interpolation and Iteration for Nonlinear Filters*,
  arXiv:0910.3241 (2009) (source licensed under CC BY 3.0).
-/

public section

open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace ComplexOrder

/-! ### Euclidean Adjoint, Quadratic Expansion, and Gram-Norm Calculus -/

namespace Matrix

noncomputable section EuclideanCalculus

section CompositionAndAdjoint

/-- Matrix multiplication acts on `EuclideanSpace` by composition of `Matrix.toEuclideanLin`. -/
theorem mul_toEuclideanLin_apply {𝕜 l m n : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (A : Matrix l m 𝕜) (B : Matrix m n 𝕜) (x : EuclideanSpace 𝕜 n) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  simp only [toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply]

/-- A symmetric real matrix defines a symmetric bilinear pairing on `EuclideanSpace ℝ n`. -/
theorem inner_toEuclideanLin_comm_of_isSymm {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : M.IsSymm) (x y : EuclideanSpace ℝ n) :
    ⟪x, M.toEuclideanLin y⟫_ℝ = ⟪y, M.toEuclideanLin x⟫_ℝ := by
  rw [inner_toEuclideanLin_eq_inner_transpose, hM.eq, real_inner_comm]

/-- Bilinear difference expansion of the Euclidean pairing `⟪x₁ - x₂, M.toEuclideanLin (x₁ - x₂)⟫`
for a square matrix over `𝕜`. -/
theorem inner_sub_toEuclideanLin_sub {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (M : Matrix n n 𝕜) (x₁ x₂ : EuclideanSpace 𝕜 n) :
    ⟪x₁ - x₂, M.toEuclideanLin (x₁ - x₂)⟫_𝕜 =
      ⟪x₁, M.toEuclideanLin x₁⟫_𝕜 - ⟪x₁, M.toEuclideanLin x₂⟫_𝕜 -
        ⟪x₂, M.toEuclideanLin x₁⟫_𝕜 + ⟪x₂, M.toEuclideanLin x₂⟫_𝕜 := by
  rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right]
  ring

/-- Quadratic difference expansion of `⟪x₁ - x₂, M.toEuclideanLin (x₁ - x₂)⟫_ℝ` for a symmetric
real matrix `M`. -/
theorem inner_sub_toEuclideanLin_sub_of_isSymm {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : M.IsSymm) (x₁ x₂ : EuclideanSpace ℝ n) :
    ⟪x₁ - x₂, M.toEuclideanLin (x₁ - x₂)⟫_ℝ =
      ⟪x₁, M.toEuclideanLin x₁⟫_ℝ - 2 * ⟪x₁, M.toEuclideanLin x₂⟫_ℝ +
        ⟪x₂, M.toEuclideanLin x₂⟫_ℝ := by
  rw [inner_sub_toEuclideanLin_sub, inner_toEuclideanLin_comm_of_isSymm hM x₂ x₁]
  ring

end CompositionAndAdjoint

section GramNorm

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]

/-- The quadratic form of a Gram matrix `Lᴴ * L` on `EuclideanSpace 𝕜 n` equals the squared
Euclidean norm of `L.toEuclideanLin x`. -/
theorem inner_conjTranspose_mul_self_toEuclideanLin
    (L : Matrix m n 𝕜) (x : EuclideanSpace 𝕜 n) :
    ⟪x, (Lᴴ * L).toEuclideanLin x⟫_𝕜 = ((‖L.toEuclideanLin x‖ : ℝ) : 𝕜) ^ 2 := by
  classical
  have hpull : ⟪L.toEuclideanLin x, L.toEuclideanLin x⟫_𝕜 =
      ⟪x, (Lᴴ * L).toEuclideanLin x⟫_𝕜 := by
    simpa only [toEuclideanLin, toLpLin_one, LinearMap.id_apply, Matrix.mul_one] using
      L.inner_toEuclideanLin_toEuclideanLin 1 x
  rw [← hpull, inner_self_eq_norm_sq_to_K]

/-- Over `ℝ`, the quadratic form of `Lᵀ * L` on `EuclideanSpace ℝ n` equals
`‖L.toEuclideanLin x‖ ^ 2`. -/
theorem inner_transpose_mul_self_toEuclideanLin (L : Matrix m n ℝ)
    (x : EuclideanSpace ℝ n) : ⟪x, (Lᵀ * L).toEuclideanLin x⟫_ℝ = ‖L.toEuclideanLin x‖ ^ 2 := by
  simpa only [conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id, id_eq] using
    inner_conjTranspose_mul_self_toEuclideanLin L x

/-- Over `ℝ`, the square root of the Gram quadratic form `⟪x, (Lᵀ * L).toEuclideanLin x⟫_ℝ` is
`‖L.toEuclideanLin x‖`. -/
theorem sqrt_inner_transpose_mul_self_toEuclideanLin (L : Matrix m n ℝ)
    (x : EuclideanSpace ℝ n) : √⟪x, (Lᵀ * L).toEuclideanLin x⟫_ℝ = ‖L.toEuclideanLin x‖ := by
  rw [inner_transpose_mul_self_toEuclideanLin, Real.sqrt_sq (norm_nonneg _)]

/-- Upper bound criterion for the Euclidean `ℓ₂` operator norm `‖M‖` in terms of
`M.toEuclideanLin`. -/
theorem l2_opNorm_le_of_forall_norm_toEuclideanLin_le {M : Matrix m n 𝕜} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x : EuclideanSpace 𝕜 n, ‖M.toEuclideanLin x‖ ≤ c * ‖x‖) : ‖M‖ ≤ c :=
  l2_opNorm_def M ▸ ContinuousLinearMap.opNorm_le_bound _ hc h

/-- Submultiplicativity of the Euclidean action `M.toEuclideanLin` with respect to the `ℓ₂`
operator norm `‖M‖`. -/
theorem norm_toEuclideanLin_le (M : Matrix m n 𝕜) (x : EuclideanSpace 𝕜 n) :
    ‖M.toEuclideanLin x‖ ≤ ‖M‖ * ‖x‖ := M.l2_opNorm_mulVec x

/-- Applying `M.toEuclideanLin` to the normalized vector `‖x‖⁻¹ • x` has norm at most `‖M‖` for
every `x : EuclideanSpace 𝕜 n`, including `x = 0`. -/
theorem norm_toEuclideanLin_smul_inv_norm_le (M : Matrix m n 𝕜) (x : EuclideanSpace 𝕜 n) :
    ‖M.toEuclideanLin (‖x‖⁻¹ • x)‖ ≤ ‖M‖ := by
  by_cases hx : x = 0
  · simp [hx]
  · calc ‖M.toEuclideanLin (‖x‖⁻¹ • x)‖
        ≤ ‖M‖ * ‖‖x‖⁻¹ • x‖ := norm_toEuclideanLin_le M (‖x‖⁻¹ • x)
      _ = ‖M‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
            inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx), mul_one]

/-- Squared `C*`-identity `‖Lᴴ * L‖ = ‖L‖ ^ 2` for rectangular matrices in the `ℓ₂`
operator norm. -/
theorem l2_opNorm_conjTranspose_mul_self_sq (L : Matrix m n 𝕜) : ‖Lᴴ * L‖ = ‖L‖ ^ 2 := by
  rw [l2_opNorm_conjTranspose_mul_self, sq]

/-- Over `ℝ`, the Euclidean `ℓ₂` operator norm of `Lᵀ * L` equals `‖L‖ ^ 2`. -/
theorem l2_opNorm_transpose_mul_self (L : Matrix m n ℝ) : ‖Lᵀ * L‖ = ‖L‖ ^ 2 := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using l2_opNorm_conjTranspose_mul_self_sq L

end GramNorm

section GramInvariance

/-- Two matrices `L₁ : Matrix m₁ n 𝕜` and `L₂ : Matrix m₂ n 𝕜` with equal Gram matrices
`L₁ᴴ * L₁ = L₂ᴴ * L₂` have identical Euclidean action norms at every vector. -/
theorem norm_toEuclideanLin_eq_of_conjTranspose_mul_self_eq {𝕜 m₁ m₂ n : Type*} [RCLike 𝕜]
    [Fintype m₁] [Fintype m₂] [Fintype n] [DecidableEq n]
    {L₁ : Matrix m₁ n 𝕜} {L₂ : Matrix m₂ n 𝕜} (h : L₁ᴴ * L₁ = L₂ᴴ * L₂)
    (x : EuclideanSpace 𝕜 n) :
    ‖L₁.toEuclideanLin x‖ = ‖L₂.toEuclideanLin x‖ := by
  have hcast : ((‖L₁.toEuclideanLin x‖ ^ 2 : ℝ) : 𝕜) = ((‖L₂.toEuclideanLin x‖ ^ 2 : ℝ) : 𝕜) := by
    calc ((‖L₁.toEuclideanLin x‖ ^ 2 : ℝ) : 𝕜)
        = ((‖L₁.toEuclideanLin x‖ : ℝ) : 𝕜) ^ 2 := by push_cast; rfl
      _ = ⟪x, (L₁ᴴ * L₁).toEuclideanLin x⟫_𝕜 :=
          (inner_conjTranspose_mul_self_toEuclideanLin L₁ x).symm
      _ = ⟪x, (L₂ᴴ * L₂).toEuclideanLin x⟫_𝕜 := by rw [h]
      _ = ((‖L₂.toEuclideanLin x‖ : ℝ) : 𝕜) ^ 2 :=
          inner_conjTranspose_mul_self_toEuclideanLin L₂ x
      _ = ((‖L₂.toEuclideanLin x‖ ^ 2 : ℝ) : 𝕜) := by push_cast; rfl
  have hsq : ‖L₁.toEuclideanLin x‖ ^ 2 = ‖L₂.toEuclideanLin x‖ ^ 2 := by exact_mod_cast hcast
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Real specialization: if `L₁ᵀ * L₁ = L₂ᵀ * L₂`, then
`‖L₁.toEuclideanLin x‖ = ‖L₂.toEuclideanLin x‖`. -/
theorem norm_toEuclideanLin_eq_of_transpose_mul_self_eq {m₁ m₂ n : Type*}
    [Fintype m₁] [Fintype m₂] [Fintype n] [DecidableEq n]
    {L₁ : Matrix m₁ n ℝ} {L₂ : Matrix m₂ n ℝ} (h : L₁ᵀ * L₁ = L₂ᵀ * L₂)
    (x : EuclideanSpace ℝ n) :
    ‖L₁.toEuclideanLin x‖ = ‖L₂.toEuclideanLin x‖ := by
  apply norm_toEuclideanLin_eq_of_conjTranspose_mul_self_eq
  simpa only [conjTranspose_eq_transpose_of_trivial] using h

/-- Two matrices `L₁ : Matrix m₁ n 𝕜` and `L₂ : Matrix m₂ n 𝕜` with equal Gram matrices
`L₁ᴴ * L₁ = L₂ᴴ * L₂` have equal Euclidean `ℓ₂` operator norms. -/
theorem l2_opNorm_eq_of_conjTranspose_mul_self_eq {𝕜 m₁ m₂ n : Type*} [RCLike 𝕜]
    [Fintype m₁] [Fintype m₂] [Fintype n] [DecidableEq n]
    {L₁ : Matrix m₁ n 𝕜} {L₂ : Matrix m₂ n 𝕜} (h : L₁ᴴ * L₁ = L₂ᴴ * L₂) :
    ‖L₁‖ = ‖L₂‖ := by
  have hsq : ‖L₁‖ ^ 2 = ‖L₂‖ ^ 2 := by
    rw [← l2_opNorm_conjTranspose_mul_self_sq, h, l2_opNorm_conjTranspose_mul_self_sq]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Real specialization: if `L₁ᵀ * L₁ = L₂ᵀ * L₂`, then `‖L₁‖ = ‖L₂‖`. -/
theorem l2_opNorm_eq_of_transpose_mul_self_eq {m₁ m₂ n : Type*}
    [Fintype m₁] [Fintype m₂] [Fintype n] [DecidableEq n]
    {L₁ : Matrix m₁ n ℝ} {L₂ : Matrix m₂ n ℝ} (h : L₁ᵀ * L₁ = L₂ᵀ * L₂) :
    ‖L₁‖ = ‖L₂‖ := by
  apply l2_opNorm_eq_of_conjTranspose_mul_self_eq
  simpa only [conjTranspose_eq_transpose_of_trivial] using h

end GramInvariance

section NormMaximizer

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n] [Nonempty n]

/-- Canonical unit eigenvector of `Aᴴ * A` in `EuclideanSpace 𝕜 n` on which `A` attains its
Euclidean `ℓ₂` operator norm `‖A‖`. -/
def l2OpNormMaximizer (A : Matrix m n 𝕜) : EuclideanSpace 𝕜 n :=
  (A.exists_unit_eigenvector_conjTranspose_mul_self).choose

/-- Unfolded characterization of `Matrix.l2OpNormMaximizer` via `Classical.choose`. -/
theorem l2OpNormMaximizer_def (A : Matrix m n 𝕜) :
    A.l2OpNormMaximizer = (A.exists_unit_eigenvector_conjTranspose_mul_self).choose := by rfl

/-- The canonical operator-norm maximizer `A.l2OpNormMaximizer` has unit Euclidean norm. -/
@[simp, grind =]
theorem norm_l2OpNormMaximizer (A : Matrix m n 𝕜) : ‖A.l2OpNormMaximizer‖ = 1 :=
  (A.exists_unit_eigenvector_conjTranspose_mul_self).choose_spec.1

/-- `A.l2OpNormMaximizer` is an eigenvector of the Gram matrix `Aᴴ * A` with eigenvalue
`‖A‖ ^ 2`. -/
theorem conjTranspose_mul_self_toEuclideanLin_l2OpNormMaximizer (A : Matrix m n 𝕜) :
    (Aᴴ * A).toEuclideanLin A.l2OpNormMaximizer =
      ((‖A‖ ^ 2 : ℝ) : 𝕜) • A.l2OpNormMaximizer :=
  (A.exists_unit_eigenvector_conjTranspose_mul_self).choose_spec.2.1

/-- Real specialization:
`(Aᵀ * A).toEuclideanLin A.l2OpNormMaximizer = (‖A‖ ^ 2) • A.l2OpNormMaximizer`. -/
theorem transpose_mul_self_toEuclideanLin_l2OpNormMaximizer (A : Matrix m n ℝ) :
    (Aᵀ * A).toEuclideanLin A.l2OpNormMaximizer = (‖A‖ ^ 2) • A.l2OpNormMaximizer := by
  simpa only [conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id, id_eq] using
    conjTranspose_mul_self_toEuclideanLin_l2OpNormMaximizer A

/-- `A.toEuclideanLin` attains the Euclidean `ℓ₂` operator norm `‖A‖` at `A.l2OpNormMaximizer`. -/
@[simp, grind =]
theorem norm_toEuclideanLin_l2OpNormMaximizer (A : Matrix m n 𝕜) :
    ‖A.toEuclideanLin A.l2OpNormMaximizer‖ = ‖A‖ :=
  (A.exists_unit_eigenvector_conjTranspose_mul_self).choose_spec.2.2

/-- Applying `Aᴴ` after `A` to `A.l2OpNormMaximizer` yields a vector of Euclidean norm `‖A‖ ^ 2`. -/
theorem norm_conjTranspose_toEuclideanLin_l2OpNormMaximizer [DecidableEq m] (A : Matrix m n 𝕜) :
    ‖Aᴴ.toEuclideanLin (A.toEuclideanLin A.l2OpNormMaximizer)‖ = ‖A‖ ^ 2 := by
  rw [← mul_toEuclideanLin_apply, conjTranspose_mul_self_toEuclideanLin_l2OpNormMaximizer,
    norm_smul, RCLike.norm_ofReal, abs_of_nonneg (sq_nonneg _),
    norm_l2OpNormMaximizer, mul_one]

/-- Real specialization: `‖Aᵀ.toEuclideanLin (A.toEuclideanLin A.l2OpNormMaximizer)‖ = ‖A‖ ^ 2`. -/
theorem norm_transpose_toEuclideanLin_l2OpNormMaximizer [DecidableEq m] (A : Matrix m n ℝ) :
    ‖Aᵀ.toEuclideanLin (A.toEuclideanLin A.l2OpNormMaximizer)‖ = ‖A‖ ^ 2 := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    norm_conjTranspose_toEuclideanLin_l2OpNormMaximizer A

end NormMaximizer

end EuclideanCalculus

end Matrix

/-! ### Finite Gram–Schmidt Expansion -/

namespace InnerProductSpace

section GramSchmidtExpansion

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- Every vector `f j` in a family indexed by a locally finite linear order with bottom expands
over `Finset.Iic j` along `gramSchmidtNormed 𝕜 f`, including zero residuals when `f` is linearly
dependent. -/
theorem gramSchmidt_sum_Iic_eq [LinearOrder ι] [LocallyFiniteOrderBot ι] (f : ι → E) (j : ι) :
    ∑ i ∈ Finset.Iic j, ⟪gramSchmidtNormed 𝕜 f i, f j⟫_𝕜 • gramSchmidtNormed 𝕜 f i = f j := by
  have hterm_lt : ∀ i ∈ Finset.Iio j,
      ⟪gramSchmidtNormed 𝕜 f i, f j⟫_𝕜 • gramSchmidtNormed 𝕜 f i =
        (⟪gramSchmidt 𝕜 f i, f j⟫_𝕜 / (‖gramSchmidt 𝕜 f i‖ : 𝕜) ^ 2) • gramSchmidt 𝕜 f i := by
    intro i _
    by_cases hi : gramSchmidt 𝕜 f i = 0
    · simp [gramSchmidtNormed, hi]
    · simp only [gramSchmidtNormed, inner_smul_left, smul_smul, map_inv₀, RCLike.conj_ofReal]
      congr 1
      rw [div_eq_mul_inv, sq, mul_inv]
      ring
  have hterm_eq :
      ⟪gramSchmidtNormed 𝕜 f j, f j⟫_𝕜 • gramSchmidtNormed 𝕜 f j = gramSchmidt 𝕜 f j := by
    by_cases hj : gramSchmidt 𝕜 f j = 0
    · simp [gramSchmidtNormed, hj]
    · have hne : (‖gramSchmidt 𝕜 f j‖ : 𝕜) ≠ 0 :=
        RCLike.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hj)
      rw [gramSchmidtNormed, inner_smul_left, inner_gramSchmidt_eq_norm_sq, map_inv₀,
        RCLike.conj_ofReal, smul_smul]
      have h1 : (‖gramSchmidt 𝕜 f j‖ : 𝕜)⁻¹ * (‖gramSchmidt 𝕜 f j‖ : 𝕜) ^ 2 *
          (‖gramSchmidt 𝕜 f j‖ : 𝕜)⁻¹ = 1 := by
        field_simp [hne]
      rw [h1, one_smul]
  have hIic : insert j (Finset.Iio j) = Finset.Iic j := by ext x; simp [le_iff_eq_or_lt]
  rw [← hIic, Finset.sum_insert Finset.notMem_Iio_self, hterm_eq,
    Finset.sum_congr rfl hterm_lt, ← gramSchmidt_def'' 𝕜 f j]

/-- On a finite linear order, every vector `f j` expands over `Finset.univ` along its normalized
Gram–Schmidt family `gramSchmidtNormed 𝕜 f`, since pairing with indices `i > j` vanishes. -/
theorem gramSchmidt_sum_univ_eq [Fintype ι] [LinearOrder ι] [LocallyFiniteOrderBot ι]
    (f : ι → E) (j : ι) :
    ∑ i : ι, ⟪gramSchmidtNormed 𝕜 f i, f j⟫_𝕜 • gramSchmidtNormed 𝕜 f i = f j := by
  refine (Finset.sum_subset (Finset.subset_univ (Finset.Iic j)) fun i _ hi ↦ ?_).symm.trans
    (gramSchmidt_sum_Iic_eq f j)
  have hji : j < i := lt_of_not_ge (by simpa using hi)
  simp [gramSchmidtNormed, inner_smul_left, gramSchmidt_inv_triangular 𝕜 f hji]

end GramSchmidtExpansion

end InnerProductSpace

/-! ### Semidefinite Cholesky Factorization and Canonical Lower Factor -/

namespace Matrix

noncomputable section SemidefiniteCholesky

private theorem exists_isUpperTriangular_conjTranspose_mul_self_of_gram
    {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [LinearOrder n] (A : Matrix n n 𝕜) :
    ∃ R : Matrix n n 𝕜, R.IsUpperTriangular ∧ (∀ i, 0 ≤ R i i) ∧ Aᴴ * A = Rᴴ * R := by
  let : LocallyFiniteOrderBot n :=
    LocallyFiniteOrderBot.ofIic' n (fun a ↦ Finset.univ.filter (· ≤ a)) (by simp)
  let f : n → EuclideanSpace 𝕜 n := fun j ↦ WithLp.toLp 2 (fun k ↦ A k j)
  let u : n → EuclideanSpace 𝕜 n := InnerProductSpace.gramSchmidtNormed 𝕜 f
  let R : Matrix n n 𝕜 := Matrix.of fun i j ↦ ⟪u i, f j⟫_𝕜
  refine ⟨R, ?_, ?_, ?_⟩
  · intro i j hij
    have hji : j < i := hij
    simp only [R, Matrix.of_apply, u, InnerProductSpace.gramSchmidtNormed, inner_smul_left,
      InnerProductSpace.gramSchmidt_inv_triangular 𝕜 f hji, mul_zero]
  · intro i
    simp only [R, Matrix.of_apply, u, InnerProductSpace.inner_gramSchmidtNormed_eq_norm]
    exact RCLike.ofReal_nonneg.mpr (norm_nonneg _)
  · ext i j
    have hfi : (Aᴴ * A) i j = ⟪f i, f j⟫_𝕜 := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, PiLp.inner_apply, f,
        RCLike.inner_apply, RCLike.star_def, mul_comm]
    rw [hfi, ← InnerProductSpace.gramSchmidt_sum_univ_eq (𝕜 := 𝕜) f j, inner_sum,
      Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [inner_smul_right, ← inner_conj_symm (f i) (InnerProductSpace.gramSchmidtNormed 𝕜 f k)]
    simp only [Matrix.conjTranspose_apply, R, Matrix.of_apply, u, RCLike.star_def, mul_comm]

section Factorizations

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [LinearOrder n]

/-- **Upper-triangular semidefinite Cholesky factorization**: every positive semidefinite matrix
`M : Matrix n n 𝕜` factors as `M = Rᴴ * R` for an upper triangular matrix `R` with nonnegative
diagonal entries. -/
theorem PosSemidef.exists_isUpperTriangular_conjTranspose_mul_self
    {M : Matrix n n 𝕜} (hM : M.PosSemidef) :
    ∃ R : Matrix n n 𝕜, R.IsUpperTriangular ∧ (∀ i, 0 ≤ R i i) ∧ M = Rᴴ * R := by
  obtain ⟨A, rfl⟩ := posSemidef_iff_eq_conjTranspose_mul_self.mp hM
  exact exists_isUpperTriangular_conjTranspose_mul_self_of_gram A

/-- A square matrix over `𝕜` is positive semidefinite if and only if it admits an upper-triangular
Cholesky factorization `M = Rᴴ * R` with nonnegative diagonal entries. -/
theorem posSemidef_iff_exists_isUpperTriangular_conjTranspose_mul_self {M : Matrix n n 𝕜} :
    M.PosSemidef ↔
      ∃ R : Matrix n n 𝕜, R.IsUpperTriangular ∧ (∀ i, 0 ≤ R i i) ∧ M = Rᴴ * R :=
  ⟨PosSemidef.exists_isUpperTriangular_conjTranspose_mul_self,
    fun ⟨R, _, _, hM⟩ ↦ hM ▸ posSemidef_conjTranspose_mul_self R⟩

/-- Real specialization: every positive semidefinite real matrix factors as `M = Rᵀ * R` with `R`
upper triangular and nonnegative on the diagonal. -/
theorem PosSemidef.exists_isUpperTriangular_transpose_mul_self {M : Matrix n n ℝ}
    (hM : M.PosSemidef) :
    ∃ R : Matrix n n ℝ, R.IsUpperTriangular ∧ (∀ i, 0 ≤ R i i) ∧ M = Rᵀ * R := by
  obtain ⟨R, hR, hdiag, hM⟩ := hM.exists_isUpperTriangular_conjTranspose_mul_self
  exact ⟨R, hR, hdiag, by simpa only [conjTranspose_eq_transpose_of_trivial] using hM⟩

/-- Real specialization:
`M.PosSemidef ↔ ∃ R, R.IsUpperTriangular ∧ (∀ i, 0 ≤ R i i) ∧ M = Rᵀ * R`. -/
theorem posSemidef_iff_exists_isUpperTriangular_transpose_mul_self {M : Matrix n n ℝ} :
    M.PosSemidef ↔
      ∃ R : Matrix n n ℝ, R.IsUpperTriangular ∧ (∀ i, 0 ≤ R i i) ∧ M = Rᵀ * R :=
  ⟨PosSemidef.exists_isUpperTriangular_transpose_mul_self,
    fun ⟨R, _, _, hM⟩ ↦ by
      simpa [hM] using posSemidef_conjTranspose_mul_self R⟩

/-- **Lower-triangular Gram semidefinite Cholesky factorization**: every positive semidefinite
matrix `M : Matrix n n 𝕜` factors as `M = Lᴴ * L` for a lower triangular matrix `L` with
nonnegative diagonal entries, obtained by applying upper-triangular Cholesky on `OrderDual n`. -/
theorem PosSemidef.exists_isLowerTriangular_conjTranspose_mul_self
    {M : Matrix n n 𝕜} (hM : M.PosSemidef) :
    ∃ L : Matrix n n 𝕜, L.IsLowerTriangular ∧ (∀ i, 0 ≤ L i i) ∧ M = Lᴴ * L := by
  obtain ⟨A, rfl⟩ := posSemidef_iff_eq_conjTranspose_mul_self.mp hM
  let A' : Matrix nᵒᵈ nᵒᵈ 𝕜 := A.submatrix OrderDual.ofDual OrderDual.ofDual
  have hA' : (A'ᴴ * A').PosSemidef := posSemidef_conjTranspose_mul_self A'
  obtain ⟨R, hR, hdiag, heq⟩ := hA'.exists_isUpperTriangular_conjTranspose_mul_self
  refine ⟨R.submatrix OrderDual.toDual OrderDual.toDual, ?_,
    fun i ↦ hdiag (OrderDual.toDual i), ?_⟩
  · exact fun _ _ hij ↦ hR hij
  · have hsub : A'ᴴ * A' = (Aᴴ * A).submatrix OrderDual.ofDual OrderDual.ofDual := by
      rw [← submatrix_mul_equiv Aᴴ A OrderDual.ofDual OrderDual.ofDual.symm OrderDual.ofDual]
      rfl
    have hL : (R.submatrix OrderDual.toDual OrderDual.toDual)ᴴ *
        R.submatrix OrderDual.toDual OrderDual.toDual =
        (Rᴴ * R).submatrix OrderDual.toDual OrderDual.toDual := by
      rw [← submatrix_mul_equiv Rᴴ R OrderDual.toDual OrderDual.toDual.symm OrderDual.toDual]
      rfl
    have hM' : Rᴴ * R = (Aᴴ * A).submatrix OrderDual.ofDual OrderDual.ofDual :=
      heq.symm.trans hsub
    rw [hL, hM']
    ext i j; rfl

/-- A square matrix over `𝕜` is positive semidefinite if and only if it admits a lower-triangular
Gram Cholesky factorization `M = Lᴴ * L` with nonnegative diagonal entries. -/
theorem posSemidef_iff_exists_isLowerTriangular_conjTranspose_mul_self {M : Matrix n n 𝕜} :
    M.PosSemidef ↔
      ∃ L : Matrix n n 𝕜, L.IsLowerTriangular ∧ (∀ i, 0 ≤ L i i) ∧ M = Lᴴ * L :=
  ⟨PosSemidef.exists_isLowerTriangular_conjTranspose_mul_self,
    fun ⟨L, _, _, hM⟩ ↦ hM ▸ posSemidef_conjTranspose_mul_self L⟩

/-- Real specialization: every positive semidefinite real matrix factors as `M = Lᵀ * L` for a
lower triangular matrix `L` with nonnegative diagonal entries. -/
theorem PosSemidef.exists_isLowerTriangular_transpose_mul_self {M : Matrix n n ℝ}
    (hM : M.PosSemidef) :
    ∃ L : Matrix n n ℝ, L.IsLowerTriangular ∧ (∀ i, 0 ≤ L i i) ∧ M = Lᵀ * L := by
  obtain ⟨L, hL, hdiag, hM⟩ := hM.exists_isLowerTriangular_conjTranspose_mul_self
  exact ⟨L, hL, hdiag, by simpa only [conjTranspose_eq_transpose_of_trivial] using hM⟩

/-- Real specialization:
`M.PosSemidef ↔ ∃ L, L.IsLowerTriangular ∧ (∀ i, 0 ≤ L i i) ∧ M = Lᵀ * L`. -/
theorem posSemidef_iff_exists_isLowerTriangular_transpose_mul_self {M : Matrix n n ℝ} :
    M.PosSemidef ↔
      ∃ L : Matrix n n ℝ, L.IsLowerTriangular ∧ (∀ i, 0 ≤ L i i) ∧ M = Lᵀ * L :=
  ⟨PosSemidef.exists_isLowerTriangular_transpose_mul_self,
    fun ⟨L, _, _, hM⟩ ↦ by
      simpa [hM] using posSemidef_conjTranspose_mul_self L⟩

/-- **Lower-triangular outer semidefinite Cholesky factorization**: every positive semidefinite
matrix `M : Matrix n n 𝕜` factors as `M = L * Lᴴ` for a lower triangular matrix `L` with
nonnegative diagonal entries. -/
theorem PosSemidef.exists_isLowerTriangular_mul_conjTranspose_self
    {M : Matrix n n 𝕜} (hM : M.PosSemidef) :
    ∃ L : Matrix n n 𝕜, L.IsLowerTriangular ∧ (∀ i, 0 ≤ L i i) ∧ M = L * Lᴴ := by
  obtain ⟨R, hR, hdiag, hM⟩ := hM.exists_isUpperTriangular_conjTranspose_mul_self
  refine ⟨Rᴴ, ?_, ?_, ?_⟩
  · intro i j hij
    have h0 : R j i = 0 := hR hij
    simp [h0]
  · intro i
    have hstar : star (R i i) = R i i :=
      RCLike.conj_eq_iff_im.mpr (RCLike.nonneg_iff.mp (hdiag i)).2
    simpa only [conjTranspose_apply, hstar] using hdiag i
  · simpa only [conjTranspose_conjTranspose] using hM

/-- A square matrix over `𝕜` is positive semidefinite if and only if it admits a lower-triangular
outer Cholesky factorization `M = L * Lᴴ` with nonnegative diagonal entries. -/
theorem posSemidef_iff_exists_isLowerTriangular_mul_conjTranspose_self {M : Matrix n n 𝕜} :
    M.PosSemidef ↔
      ∃ L : Matrix n n 𝕜, L.IsLowerTriangular ∧ (∀ i, 0 ≤ L i i) ∧ M = L * Lᴴ :=
  ⟨PosSemidef.exists_isLowerTriangular_mul_conjTranspose_self,
    fun ⟨L, _, _, hM⟩ ↦ by
      have hLL : L * Lᴴ = Lᴴᴴ * Lᴴ := by rw [conjTranspose_conjTranspose]
      exact (hM.trans hLL) ▸ posSemidef_conjTranspose_mul_self Lᴴ⟩

/-- Real specialization: every positive semidefinite real matrix factors as `M = L * Lᵀ` with `L`
lower triangular and nonnegative on the diagonal. -/
theorem PosSemidef.exists_isLowerTriangular_mul_transpose_self {M : Matrix n n ℝ}
    (hM : M.PosSemidef) :
    ∃ L : Matrix n n ℝ, L.IsLowerTriangular ∧ (∀ i, 0 ≤ L i i) ∧ M = L * Lᵀ := by
  obtain ⟨L, hL, hdiag, hM⟩ := hM.exists_isLowerTriangular_mul_conjTranspose_self
  exact ⟨L, hL, hdiag, by simpa only [conjTranspose_eq_transpose_of_trivial] using hM⟩

/-- Real specialization:
`M.PosSemidef ↔ ∃ L, L.IsLowerTriangular ∧ (∀ i, 0 ≤ L i i) ∧ M = L * Lᵀ`. -/
theorem posSemidef_iff_exists_isLowerTriangular_mul_transpose_self {M : Matrix n n ℝ} :
    M.PosSemidef ↔
      ∃ L : Matrix n n ℝ, L.IsLowerTriangular ∧ (∀ i, 0 ≤ L i i) ∧ M = L * Lᵀ :=
  ⟨PosSemidef.exists_isLowerTriangular_mul_transpose_self,
    fun ⟨L, _, _, hM⟩ ↦ by
      have hLL : L * Lᵀ = Lᴴᴴ * Lᴴ := by simp
      exact (hM.trans hLL) ▸ posSemidef_conjTranspose_mul_self Lᴴ⟩

end Factorizations

/-! ### Universal Invariants of Gram and Lower-Triangular Factors -/

section FactorInvariants

/-- Any Gram factor `L : Matrix m n 𝕜` satisfying `M = Lᴴ * L` has the same rank as `M`. -/
theorem rank_eq_of_eq_conjTranspose_mul_self {𝕜 m n : Type*} [RCLike 𝕜]
    [Fintype m] [Finite n] {M : Matrix n n 𝕜} {L : Matrix m n 𝕜} (hM : M = Lᴴ * L) :
    L.rank = M.rank := by
  have := Fintype.ofFinite n
  rw [hM, rank_conjTranspose_mul_self]

/-- Real specialization: if `M = Lᵀ * L` over `ℝ`, then `L.rank = M.rank`. -/
theorem rank_eq_of_eq_transpose_mul_self {m n : Type*} [Fintype m] [Finite n]
    {M : Matrix n n ℝ} {L : Matrix m n ℝ} (hM : M = Lᵀ * L) :
    L.rank = M.rank :=
  rank_eq_of_eq_conjTranspose_mul_self
    (by simpa only [conjTranspose_eq_transpose_of_trivial] using hM)

/-- Any Gram factor `L : Matrix m n 𝕜` satisfying `M = Lᴴ * L` has squared Euclidean `ℓ₂`
operator norm `‖L‖ ^ 2 = ‖M‖`. -/
theorem l2_opNorm_sq_eq_of_eq_conjTranspose_mul_self {𝕜 m n : Type*} [RCLike 𝕜]
    [Fintype m] [Fintype n] [DecidableEq n] {M : Matrix n n 𝕜} {L : Matrix m n 𝕜}
    (hM : M = Lᴴ * L) : ‖L‖ ^ 2 = ‖M‖ := by
  rw [hM, l2_opNorm_conjTranspose_mul_self_sq]

/-- Real specialization: if `M = Lᵀ * L` over `ℝ`, then `‖L‖ ^ 2 = ‖M‖`. -/
theorem l2_opNorm_sq_eq_of_eq_transpose_mul_self {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq n] {M : Matrix n n ℝ} {L : Matrix m n ℝ}
    (hM : M = Lᵀ * L) : ‖L‖ ^ 2 = ‖M‖ :=
  l2_opNorm_sq_eq_of_eq_conjTranspose_mul_self
    (by simpa only [conjTranspose_eq_transpose_of_trivial] using hM)

/-- Any Gram factor `L : Matrix m n 𝕜` satisfying `M = Lᴴ * L` has Euclidean `ℓ₂` operator norm
`‖L‖ = √‖M‖`. -/
theorem l2_opNorm_eq_sqrt_of_eq_conjTranspose_mul_self {𝕜 m n : Type*} [RCLike 𝕜]
    [Fintype m] [Fintype n] [DecidableEq n] {M : Matrix n n 𝕜} {L : Matrix m n 𝕜}
    (hM : M = Lᴴ * L) : ‖L‖ = √‖M‖ := by
  rw [← l2_opNorm_sq_eq_of_eq_conjTranspose_mul_self hM, Real.sqrt_sq (norm_nonneg _)]

/-- Real specialization: if `M = Lᵀ * L` over `ℝ`, then `‖L‖ = √‖M‖`. -/
theorem l2_opNorm_eq_sqrt_of_eq_transpose_mul_self {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq n] {M : Matrix n n ℝ} {L : Matrix m n ℝ}
    (hM : M = Lᵀ * L) : ‖L‖ = √‖M‖ :=
  l2_opNorm_eq_sqrt_of_eq_conjTranspose_mul_self
    (by simpa only [conjTranspose_eq_transpose_of_trivial] using hM)

/-- For any lower triangular matrix `L` over `𝕜` with nonnegative diagonal entries,
`(Lᴴ * L).det` equals the squared product `(∏ i, L i i) ^ 2`. -/
theorem IsLowerTriangular.det_conjTranspose_mul_self_eq_prod_diag_sq
    {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [LinearOrder n] {L : Matrix n n 𝕜}
    (hL : L.IsLowerTriangular) (hdiag : ∀ i, 0 ≤ L i i) :
    (Lᴴ * L).det = (∏ i, L i i) ^ 2 := by
  have hstar : ∀ i, star (L i i) = L i i := fun i ↦
    RCLike.conj_eq_iff_im.mpr (RCLike.nonneg_iff.mp (hdiag i)).2
  rw [det_mul, det_conjTranspose, det_of_isLowerTriangular L hL, star_prod,
    Finset.prod_congr rfl fun i _ ↦ hstar i, sq]

/-- For any lower triangular matrix `L` over a commutative ring `R` (in particular over `ℝ`),
`(Lᵀ * L).det` equals the squared product `(∏ i, L i i) ^ 2`. -/
theorem IsLowerTriangular.det_transpose_mul_self_eq_prod_diag_sq
    {R n : Type*} [CommRing R] [Fintype n] [LinearOrder n] {L : Matrix n n R}
    (hL : L.IsLowerTriangular) : (Lᵀ * L).det = (∏ i, L i i) ^ 2 := by
  rw [det_mul, det_transpose, det_of_isLowerTriangular L hL, sq]

/-- If `M = Lᴴ * L` for a lower triangular matrix `L` over `𝕜` with nonnegative diagonal entries,
then `M.det = (∏ i, L i i) ^ 2`. -/
theorem IsLowerTriangular.det_eq_prod_diag_sq_of_eq_conjTranspose_mul_self
    {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [LinearOrder n] {M L : Matrix n n 𝕜}
    (hL : L.IsLowerTriangular) (hdiag : ∀ i, 0 ≤ L i i) (hM : M = Lᴴ * L) :
    M.det = (∏ i, L i i) ^ 2 :=
  hM.symm ▸ hL.det_conjTranspose_mul_self_eq_prod_diag_sq hdiag

/-- If `M = Lᵀ * L` for a lower triangular matrix `L` over a commutative ring `R` (in particular
over `ℝ`), then `M.det = (∏ i, L i i) ^ 2`. -/
theorem IsLowerTriangular.det_eq_prod_diag_sq_of_eq_transpose_mul_self
    {R n : Type*} [CommRing R] [Fintype n] [LinearOrder n] {M L : Matrix n n R}
    (hL : L.IsLowerTriangular) (hM : M = Lᵀ * L) : M.det = (∏ i, L i i) ^ 2 :=
  hM.symm ▸ hL.det_transpose_mul_self_eq_prod_diag_sq

end FactorInvariants

/-! ### Canonical Chosen Lower-Triangular Gram Cholesky Factor -/

namespace PosSemidef

section CholeskyLower

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [LinearOrder n]

/-- Canonical chosen lower-triangular Gram Cholesky factor of `hM : M.PosSemidef`, satisfying
`hM.choleskyLower.IsLowerTriangular`, `∀ i, 0 ≤ hM.choleskyLower i i`, and
`hM.choleskyLowerᴴ * hM.choleskyLower = M`. -/
def choleskyLower {M : Matrix n n 𝕜} (hM : M.PosSemidef) : Matrix n n 𝕜 :=
  hM.exists_isLowerTriangular_conjTranspose_mul_self.choose

/-- Unfolded `Classical.choose` definition of `Matrix.PosSemidef.choleskyLower`. -/
theorem choleskyLower_def {M : Matrix n n 𝕜} (hM : M.PosSemidef) :
    hM.choleskyLower = hM.exists_isLowerTriangular_conjTranspose_mul_self.choose := by rfl

/-- `hM.choleskyLower` is lower triangular. -/
theorem isLowerTriangular_choleskyLower {M : Matrix n n 𝕜} (hM : M.PosSemidef) :
    hM.choleskyLower.IsLowerTriangular :=
  hM.exists_isLowerTriangular_conjTranspose_mul_self.choose_spec.1

/-- Every diagonal entry of `hM.choleskyLower` is nonnegative. -/
theorem choleskyLower_diag_nonneg {M : Matrix n n 𝕜} (hM : M.PosSemidef) (i : n) :
    0 ≤ hM.choleskyLower i i :=
  hM.exists_isLowerTriangular_conjTranspose_mul_self.choose_spec.2.1 i

/-- Reconstruction identity `M = hM.choleskyLowerᴴ * hM.choleskyLower`. -/
theorem eq_conjTranspose_choleskyLower_mul_self {M : Matrix n n 𝕜} (hM : M.PosSemidef) :
    M = hM.choleskyLowerᴴ * hM.choleskyLower :=
  hM.exists_isLowerTriangular_conjTranspose_mul_self.choose_spec.2.2

/-- Left-to-right Gram simplification `hM.choleskyLowerᴴ * hM.choleskyLower = M`. -/
@[simp, grind =]
theorem conjTranspose_choleskyLower_mul_self {M : Matrix n n 𝕜} (hM : M.PosSemidef) :
    hM.choleskyLowerᴴ * hM.choleskyLower = M :=
  hM.eq_conjTranspose_choleskyLower_mul_self.symm

/-- Real reconstruction identity `M = hM.choleskyLowerᵀ * hM.choleskyLower`. -/
theorem eq_transpose_choleskyLower_mul_self {M : Matrix n n ℝ} (hM : M.PosSemidef) :
    M = hM.choleskyLowerᵀ * hM.choleskyLower := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    hM.eq_conjTranspose_choleskyLower_mul_self

/-- Over `ℝ`, left-to-right Gram simplification `hM.choleskyLowerᵀ * hM.choleskyLower = M`. -/
@[simp, grind =]
theorem transpose_choleskyLower_mul_self {M : Matrix n n ℝ} (hM : M.PosSemidef) :
    hM.choleskyLowerᵀ * hM.choleskyLower = M :=
  hM.eq_transpose_choleskyLower_mul_self.symm

/-- Quadratic-form norm identity for `hM.choleskyLower` on `EuclideanSpace 𝕜 n`. -/
theorem norm_choleskyLower_toEuclideanLin_sq {M : Matrix n n 𝕜}
    (hM : M.PosSemidef) (x : EuclideanSpace 𝕜 n) :
    ((‖hM.choleskyLower.toEuclideanLin x‖ : ℝ) : 𝕜) ^ 2 = ⟪x, M.toEuclideanLin x⟫_𝕜 := by
  rw [← inner_conjTranspose_mul_self_toEuclideanLin, conjTranspose_choleskyLower_mul_self]

/-- Over `ℝ`, `‖hM.choleskyLower.toEuclideanLin x‖ = √⟪x, M.toEuclideanLin x⟫_ℝ`. -/
theorem norm_choleskyLower_toEuclideanLin_real {M : Matrix n n ℝ}
    (hM : M.PosSemidef) (x : EuclideanSpace ℝ n) :
    ‖hM.choleskyLower.toEuclideanLin x‖ = √⟪x, M.toEuclideanLin x⟫_ℝ := by
  rw [← sqrt_inner_transpose_mul_self_toEuclideanLin, transpose_choleskyLower_mul_self]

/-- The canonical lower-triangular Cholesky factor `hM.choleskyLower` has the same rank as `M`. -/
@[simp, grind =]
theorem rank_choleskyLower {M : Matrix n n 𝕜} (hM : M.PosSemidef) :
    hM.choleskyLower.rank = M.rank :=
  rank_eq_of_eq_conjTranspose_mul_self hM.eq_conjTranspose_choleskyLower_mul_self

/-- The squared Euclidean `ℓ₂` operator norm of `hM.choleskyLower` equals `‖M‖`. -/
@[simp, grind =]
theorem l2_opNorm_choleskyLower_sq {M : Matrix n n 𝕜} (hM : M.PosSemidef) :
    ‖hM.choleskyLower‖ ^ 2 = ‖M‖ :=
  l2_opNorm_sq_eq_of_eq_conjTranspose_mul_self hM.eq_conjTranspose_choleskyLower_mul_self

/-- The Euclidean `ℓ₂` operator norm of `hM.choleskyLower` is `√‖M‖`. -/
theorem l2_opNorm_choleskyLower {M : Matrix n n 𝕜} (hM : M.PosSemidef) :
    ‖hM.choleskyLower‖ = √‖M‖ :=
  l2_opNorm_eq_sqrt_of_eq_conjTranspose_mul_self hM.eq_conjTranspose_choleskyLower_mul_self

/-- Determinant identity `M.det = (∏ i, hM.choleskyLower i i) ^ 2` over any `RCLike` field,
using that `hM.choleskyLower` is lower triangular with nonnegative diagonal entries. -/
theorem det_eq_prod_choleskyLower_diag_sq {M : Matrix n n 𝕜} (hM : M.PosSemidef) :
    M.det = (∏ i, hM.choleskyLower i i) ^ 2 :=
  hM.isLowerTriangular_choleskyLower.det_eq_prod_diag_sq_of_eq_conjTranspose_mul_self
    hM.choleskyLower_diag_nonneg hM.eq_conjTranspose_choleskyLower_mul_self

end CholeskyLower

end PosSemidef

/-! ### Non-Vacuity and Separation Witnesses on `Fin 2` -/

section Witnesses

/-- First singular lower-triangular Cholesky witness `Matrix.of ![![1, 0], ![0, 0]]` on `Fin 2`. -/
def choleskyNonUniqueLeftFinTwo : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 0]]

/-- Unfolded definition of `Matrix.choleskyNonUniqueLeftFinTwo`. -/
theorem choleskyNonUniqueLeftFinTwo_def :
    choleskyNonUniqueLeftFinTwo = Matrix.of ![![1, 0], ![0, 0]] := by rfl

/-- Entrywise evaluation of `Matrix.choleskyNonUniqueLeftFinTwo` on `Fin 2`. -/
@[simp, grind =]
theorem choleskyNonUniqueLeftFinTwo_apply (i j : Fin 2) :
    choleskyNonUniqueLeftFinTwo i j = ![![(1 : ℝ), 0], ![0, 0]] i j := by rfl

/-- Second singular lower-triangular Cholesky witness `Matrix.of ![![0, 0], ![1, 0]]` on `Fin 2`. -/
def choleskyNonUniqueRightFinTwo : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 0], ![1, 0]]

/-- Unfolded definition of `Matrix.choleskyNonUniqueRightFinTwo`. -/
theorem choleskyNonUniqueRightFinTwo_def :
    choleskyNonUniqueRightFinTwo = Matrix.of ![![0, 0], ![1, 0]] := by rfl

/-- Entrywise evaluation of `Matrix.choleskyNonUniqueRightFinTwo` on `Fin 2`. -/
@[simp, grind =]
theorem choleskyNonUniqueRightFinTwo_apply (i j : Fin 2) :
    choleskyNonUniqueRightFinTwo i j = ![![(0 : ℝ), 0], ![1, 0]] i j := by rfl

/-- Sharpness of positive-definiteness for Cholesky uniqueness: on `Fin 2` (`[Nontrivial (Fin 2)]`),
`choleskyNonUniqueLeftFinTwo = Matrix.of ![![1, 0], ![0, 0]]` and
`choleskyNonUniqueRightFinTwo = Matrix.of ![![0, 0], ![1, 0]]` are both lower triangular with
nonnegative diagonal entries, are distinct, and satisfy
`L₁ᵀ * L₁ = Matrix.of ![![1, 0], ![0, 0]] = L₂ᵀ * L₂`. -/
theorem exists_ne_isLowerTriangular_transpose_mul_self_eq_fin_two :
    choleskyNonUniqueLeftFinTwo.IsLowerTriangular ∧
      choleskyNonUniqueRightFinTwo.IsLowerTriangular ∧
      (∀ i, 0 ≤ choleskyNonUniqueLeftFinTwo i i) ∧
      (∀ i, 0 ≤ choleskyNonUniqueRightFinTwo i i) ∧
      choleskyNonUniqueLeftFinTwo ≠ choleskyNonUniqueRightFinTwo ∧
      choleskyNonUniqueLeftFinTwoᵀ * choleskyNonUniqueLeftFinTwo =
        Matrix.of ![![1, 0], ![0, 0]] ∧
      choleskyNonUniqueRightFinTwoᵀ * choleskyNonUniqueRightFinTwo =
        Matrix.of ![![1, 0], ![0, 0]] ∧
      choleskyNonUniqueLeftFinTwoᵀ * choleskyNonUniqueLeftFinTwo =
        choleskyNonUniqueRightFinTwoᵀ * choleskyNonUniqueRightFinTwo := by
  have hleft :
      choleskyNonUniqueLeftFinTwoᵀ * choleskyNonUniqueLeftFinTwo =
        Matrix.of ![![1, 0], ![0, 0]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hright :
      choleskyNonUniqueRightFinTwoᵀ * choleskyNonUniqueRightFinTwo =
        Matrix.of ![![1, 0], ![0, 0]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨?_, ?_, ?_, ?_, ?_, hleft, hright, hleft.trans hright.symm⟩
  · intro i j hij
    change i < j at hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
  · intro i j hij
    change i < j at hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
  · intro i; fin_cases i <;> simp
  · intro i; fin_cases i <;> simp
  · intro h
    have h00 := congrFun (congrFun h 0) 0
    simp at h00

/-- Indefinite Hermitian negative witness on `Fin 2`: `Matrix.diagonal ![1, (-1 : ℝ)]` is symmetric
and Hermitian, but not positive semidefinite and hence admits no `Lᵀ * L` factorization. -/
theorem isSymm_and_not_posSemidef_diagonal_fin_two :
    let D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, (-1 : ℝ)]
    D.IsSymm ∧ D.IsHermitian ∧ ¬ D.PosSemidef ∧
      ¬ ∃ L : Matrix (Fin 2) (Fin 2) ℝ, D = Lᵀ * L := by
  dsimp only
  refine ⟨isSymm_diagonal _, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp
  · intro hD
    have h1 : 0 ≤ (Matrix.diagonal ![1, (-1 : ℝ)] : Matrix (Fin 2) (Fin 2) ℝ) 1 1 :=
      hD.diag_nonneg
    norm_num at h1
  · rintro ⟨L, hL⟩
    have hpsd : (Matrix.diagonal ![1, (-1 : ℝ)] : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef := by
      rw [hL, ← conjTranspose_eq_transpose_of_trivial]
      exact posSemidef_conjTranspose_mul_self L
    have h1 : 0 ≤ (Matrix.diagonal ![1, (-1 : ℝ)] : Matrix (Fin 2) (Fin 2) ℝ) 1 1 :=
      hpsd.diag_nonneg
    norm_num at h1

end Witnesses

end SemidefiniteCholesky

end Matrix
