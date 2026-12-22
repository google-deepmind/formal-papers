module

public import PaperLib.Analysis.Matrix.MetricProjection
public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation

import Mathlib.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.SingularValues
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Grassmann Projectors, Rayleigh–Stiefel Maximization, and Low-Rank Stiefel Multipliers

General finite-dimensional Grassmann projector geometry, singular-value cross-projection
inequalities, quantitative Rayleigh–Stiefel maximization, and the low-rank off-diagonal Stiefel
multiplier operator on `Matrix.stiefelMatrixSet n p` over `ℝ`.

## Main declarations

* **Orthonormal projectors & Grassmann chordal distance**: `Matrix.orthonormalProjMat`,
  `Matrix.orthonormalComplProjMat`, `Matrix.grassmannProjDiff`, `Matrix.grassmannChordalDistSq`,
  `Matrix.grassmannChordalDist`, projector symmetry/idempotency/orthogonality API,
  `Matrix.grassmannChordalDistSq_eq_two_mul_card_sub`,
  `Matrix.grassmannChordalDist_le_sqrt_two_mul_norm_sub`,
  `Matrix.norm_orthonormalComplProjMat_mul_stiefel_sq`,
  `Matrix.norm_orthonormalComplProjMat_mul_stiefel`, and
  `Matrix.orthonormalProjMat_eq_iff_exists_mem_stiefelMatrixSet_mul`.
* **Singular-value cross-projection inequalities**: `Matrix.singularValue_transpose_mul_le_one`,
  `Matrix.grassmannChordalDistSq_eq_two_mul_sum_one_sub_singularValue_sq`,
  `Matrix.norm_orthonormalComplProjMat_mul_proj_mul_sq_eq_sum`,
  `Matrix.le_singularValue_transpose_mul_of_grassmannChordalDistSq_le`,
  `Matrix.half_sq_mul_grassmannChordalDistSq_le_norm_complProj_mul_proj_mul_sq`, and
  `Matrix.half_sq_mul_grassmannChordalDistSq_le_norm_complProj_mul_proj_mul_sq_of_dist_le`.
* **Rayleigh–Stiefel maximization**: `Matrix.IsRayleighStiefelMax`,
  `Matrix.exists_isRayleighStiefelMax_of_card_le`,
  `Matrix.norm_orthonormalComplProjMat_mul_sq_le_of_isRayleighStiefelMax`, and
  `Matrix.orthonormalComplProjMat_mul_mul_eq_zero_of_isRayleighStiefelMax`.
* **Low-rank Stiefel multiplier operator & Grassmann Lipschitz bound**:
  `Matrix.stiefelMultiplierOp`, `Matrix.isSymm_stiefelMultiplierOp`,
  `Matrix.stiefelMultiplierOp_mul_self`, `Matrix.add_stiefelMultiplierOp_eq_diag_blocks`,
  `Matrix.rank_stiefelMultiplierOp_le`, `Matrix.frobenius_norm_sq_eq_add_stiefelMultiplierOp`,
  `Matrix.frobenius_norm_stiefelMultiplierOp_le`, `Matrix.spectralNorm_stiefelMultiplierOp_le`,
  `Matrix.stiefelMultiplierOp_sub_eq`,
  `Matrix.spectralNorm_one_sub_orthonormalProjMat_sub_le_one`, and
  `Matrix.norm_stiefelMultiplierOp_sub_le`.
* **Witnesses**: `Matrix.exists_grassmannChordalDist_pos_fin_two`,
  `Matrix.exists_isRayleighStiefelMax_and_not_fin_two`, and
  `Matrix.exists_stiefelMultiplierOp_ne_zero_fin_two`.
-/

@[expose] public section

open scoped InnerProductSpace Matrix.Norms.Frobenius

namespace Matrix

/-! ### Private Frobenius, Spectral, and Rank Helpers -/

section PrivateHelpers

private lemma frobenius_real_inner_eq_trace_transpose_mul {m n : Type*} [Fintype m] [Fintype n]
    (A B : Matrix m n ℝ) : ⟪A, B⟫_ℝ = (Aᵀ * B).trace := by
  simpa [conjTranspose_eq_transpose_of_trivial] using
    frobenius_inner_eq_trace_conjTranspose_mul A B

private lemma frobenius_norm_sq_eq_trace_transpose_mul {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) : ‖A‖ ^ 2 = (Aᵀ * A).trace := by
  rw [trace_mul_comm]
  simpa [conjTranspose_eq_transpose_of_trivial] using Matrix.frobenius_norm_sq_eq_trace A

private lemma abs_trace_transpose_mul_mul_le {n p : Type*} [Fintype n] [Fintype p] [DecidableEq n]
    (M : Matrix n n ℝ) (Z : Matrix n p ℝ) :
    |(Zᵀ * M * Z).trace| ≤ spectralNorm M * ‖Z‖ ^ 2 := by
  rw [Matrix.mul_assoc, ← frobenius_real_inner_eq_trace_transpose_mul]
  exact (abs_real_inner_le_norm Z (M * Z)).trans <|
    (mul_le_mul_of_nonneg_left (frobenius_norm_mul_le_spectralNorm_mul M Z)
      (norm_nonneg Z)).trans_eq (by ring)

private lemma mul_toEuclideanLin_apply {l m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] (A : Matrix l m ℝ) (B : Matrix m n ℝ) (x : EuclideanSpace ℝ n) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  ext i; exact (congrFun (Matrix.mulVec_mulVec x.ofLp A B) i).symm

private lemma inner_toEuclideanLin_left {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] (A : Matrix m n ℝ) (x : EuclideanSpace ℝ n) (y : EuclideanSpace ℝ m) :
    ⟪A.toEuclideanLin x, y⟫_ℝ = ⟪x, Aᵀ.toEuclideanLin y⟫_ℝ := by
  rw [← conjTranspose_eq_transpose_of_trivial, Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    LinearMap.adjoint_inner_right]

private lemma orth_conj_diag_mul_three {p r : Type*} [Fintype p] [Fintype r] [DecidableEq r]
    {V : Matrix p r ℝ} (hVtV : Vᵀ * V = 1) (d₁ d₂ d₃ : r → ℝ) :
    (V * Matrix.diagonal d₁ * Vᵀ) * (V * Matrix.diagonal d₂ * Vᵀ) *
        (V * Matrix.diagonal d₃ * Vᵀ) =
      V * Matrix.diagonal (fun k ↦ d₁ k * d₂ k * d₃ k) * Vᵀ := by
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Vᵀ V, hVtV, Matrix.one_mul, ← Matrix.mul_assoc Vᵀ V, hVtV,
    Matrix.one_mul, ← Matrix.mul_assoc (Matrix.diagonal d₁), diagonal_mul_diagonal,
    ← Matrix.mul_assoc (Matrix.diagonal _), diagonal_mul_diagonal]

private lemma trace_orth_conj_diag {p r : Type*} [Fintype p] [Fintype r] [DecidableEq r]
    {V : Matrix p r ℝ} (hVtV : Vᵀ * V = 1) (d : r → ℝ) :
    (V * Matrix.diagonal d * Vᵀ).trace = ∑ k : r, d k := by
  rw [trace_mul_comm (V * Matrix.diagonal d) Vᵀ, ← Matrix.mul_assoc Vᵀ V, hVtV,
    Matrix.one_mul, trace_diagonal]

end PrivateHelpers

/-! ### 1. Orthonormal Projectors and Grassmann Chordal Distance -/

section GrassmannProjectors

variable {n p : Type*}

/-- The orthogonal projector matrix $P_X = X X^\top$ for $X \in \mathbb{R}^{n \times p}$.
When $X \in \mathcal{S}_{n, p}$, $P_X$ is the orthogonal projection onto $\mathrm{col}(X)$. -/
def orthonormalProjMat [Fintype p] (X : Matrix n p ℝ) : Matrix n n ℝ := X * Xᵀ

/-- Definitional expansion of `Matrix.orthonormalProjMat`. -/
theorem orthonormalProjMat_def [Fintype p] (X : Matrix n p ℝ) :
    orthonormalProjMat X = X * Xᵀ := rfl

/-- The complementary projector matrix $P_X^\perp = I_n - X X^\top$. -/
def orthonormalComplProjMat [Fintype p] [DecidableEq n] (X : Matrix n p ℝ) : Matrix n n ℝ :=
  1 - X * Xᵀ

/-- Definitional expansion of `Matrix.orthonormalComplProjMat`. -/
theorem orthonormalComplProjMat_def [Fintype p] [DecidableEq n] (X : Matrix n p ℝ) :
    orthonormalComplProjMat X = 1 - X * Xᵀ := rfl

/-- Relation between `Matrix.orthonormalComplProjMat` and `Matrix.orthonormalProjMat`. -/
theorem orthonormalComplProjMat_eq_one_sub [Fintype p] [DecidableEq n] (X : Matrix n p ℝ) :
    orthonormalComplProjMat X = 1 - orthonormalProjMat X := rfl

/-- The Grassmann projector difference $P_X - P_Y = X X^\top - Y Y^\top$. -/
def grassmannProjDiff [Fintype p] (X Y : Matrix n p ℝ) : Matrix n n ℝ := X * Xᵀ - Y * Yᵀ

/-- Definitional expansion of `Matrix.grassmannProjDiff`. -/
theorem grassmannProjDiff_def [Fintype p] (X Y : Matrix n p ℝ) :
    grassmannProjDiff X Y = X * Xᵀ - Y * Yᵀ := rfl

/-- `Matrix.grassmannProjDiff` as a difference of `Matrix.orthonormalProjMat`s. -/
theorem grassmannProjDiff_eq_sub [Fintype p] (X Y : Matrix n p ℝ) :
    grassmannProjDiff X Y = orthonormalProjMat X - orthonormalProjMat Y := rfl

/-- The squared Grassmann chordal distance $\|X X^\top - Y Y^\top\|_{\mathrm{F}}^2$. -/
noncomputable def grassmannChordalDistSq [Fintype n] [Fintype p] (X Y : Matrix n p ℝ) : ℝ :=
  ‖grassmannProjDiff X Y‖ ^ 2

/-- Definitional expansion of `Matrix.grassmannChordalDistSq`. -/
theorem grassmannChordalDistSq_def [Fintype n] [Fintype p] (X Y : Matrix n p ℝ) :
    grassmannChordalDistSq X Y = ‖grassmannProjDiff X Y‖ ^ 2 := rfl

/-- The Grassmann chordal distance $\|X X^\top - Y Y^\top\|_{\mathrm{F}}$. -/
noncomputable def grassmannChordalDist [Fintype n] [Fintype p] (X Y : Matrix n p ℝ) : ℝ :=
  ‖grassmannProjDiff X Y‖

/-- Definitional expansion of `Matrix.grassmannChordalDist`. -/
theorem grassmannChordalDist_def [Fintype n] [Fintype p] (X Y : Matrix n p ℝ) :
    grassmannChordalDist X Y = ‖grassmannProjDiff X Y‖ := rfl

section BasicAlgebra

variable [Fintype p]

@[simp] theorem orthonormalProjMat_transpose (X : Matrix n p ℝ) :
    (orthonormalProjMat X)ᵀ = orthonormalProjMat X := by
  simp [orthonormalProjMat_def, transpose_mul]

/-- `Matrix.orthonormalProjMat X` is symmetric for every matrix `X`. -/
theorem isSymm_orthonormalProjMat (X : Matrix n p ℝ) : (orthonormalProjMat X).IsSymm :=
  orthonormalProjMat_transpose X

@[simp] theorem orthonormalComplProjMat_transpose [DecidableEq n] (X : Matrix n p ℝ) :
    (orthonormalComplProjMat X)ᵀ = orthonormalComplProjMat X := by
  simp [orthonormalComplProjMat_def, transpose_sub, transpose_mul]

/-- `Matrix.orthonormalComplProjMat X` is symmetric for every matrix `X`. -/
theorem isSymm_orthonormalComplProjMat [DecidableEq n] (X : Matrix n p ℝ) :
    (orthonormalComplProjMat X).IsSymm := orthonormalComplProjMat_transpose X

@[simp] theorem grassmannProjDiff_transpose (X Y : Matrix n p ℝ) :
    (grassmannProjDiff X Y)ᵀ = grassmannProjDiff X Y := by
  simp [grassmannProjDiff_def, transpose_sub, transpose_mul]

/-- `Matrix.grassmannProjDiff X Y` is symmetric for all `X, Y`. -/
theorem isSymm_grassmannProjDiff (X Y : Matrix n p ℝ) : (grassmannProjDiff X Y).IsSymm :=
  grassmannProjDiff_transpose X Y

@[simp] theorem grassmannProjDiff_self (X : Matrix n p ℝ) : grassmannProjDiff X X = 0 := sub_self _

/-- Negating `Matrix.grassmannProjDiff X Y` swaps its arguments. -/
theorem grassmannProjDiff_neg (X Y : Matrix n p ℝ) :
    -grassmannProjDiff X Y = grassmannProjDiff Y X := neg_sub _ _

@[simp] theorem orthonormalProjMat_add_compl [DecidableEq n] (X : Matrix n p ℝ) :
    orthonormalProjMat X + orthonormalComplProjMat X = 1 := add_sub_cancel _ _

@[simp] theorem orthonormalComplProjMat_add_proj [DecidableEq n] (X : Matrix n p ℝ) :
    orthonormalComplProjMat X + orthonormalProjMat X = 1 := sub_add_cancel _ _

end BasicAlgebra

section StiefelAlgebra

variable [Fintype n] [Fintype p]

@[simp] theorem grassmannChordalDist_self (X : Matrix n p ℝ) :
    grassmannChordalDist X X = 0 := by simp [grassmannChordalDist_def]

@[simp] theorem grassmannChordalDistSq_self (X : Matrix n p ℝ) :
    grassmannChordalDistSq X X = 0 := by simp [grassmannChordalDistSq_def]

/-- Symmetry of `Matrix.grassmannChordalDist`. -/
theorem grassmannChordalDist_comm (X Y : Matrix n p ℝ) :
    grassmannChordalDist X Y = grassmannChordalDist Y X := by
  rw [grassmannChordalDist_def, grassmannChordalDist_def, ← grassmannProjDiff_neg, norm_neg]

/-- Symmetry of `Matrix.grassmannChordalDistSq`. -/
theorem grassmannChordalDistSq_comm (X Y : Matrix n p ℝ) :
    grassmannChordalDistSq X Y = grassmannChordalDistSq Y X := by
  rw [grassmannChordalDistSq_def, grassmannChordalDistSq_def, ← grassmannProjDiff_neg, norm_neg]

/-- Nonnegativity of `Matrix.grassmannChordalDist`. -/
theorem grassmannChordalDist_nonneg (X Y : Matrix n p ℝ) : 0 ≤ grassmannChordalDist X Y :=
  norm_nonneg _

/-- Nonnegativity of `Matrix.grassmannChordalDistSq`. -/
theorem grassmannChordalDistSq_nonneg (X Y : Matrix n p ℝ) : 0 ≤ grassmannChordalDistSq X Y :=
  sq_nonneg _

@[simp] theorem grassmannChordalDist_sq (X Y : Matrix n p ℝ) :
    grassmannChordalDist X Y ^ 2 = grassmannChordalDistSq X Y := rfl

/-- Square-root identity relating `Matrix.grassmannChordalDist` and
`Matrix.grassmannChordalDistSq`. -/
theorem grassmannChordalDist_eq_sqrt (X Y : Matrix n p ℝ) :
    grassmannChordalDist X Y = Real.sqrt (grassmannChordalDistSq X Y) := by
  rw [← grassmannChordalDist_sq, Real.sqrt_sq (grassmannChordalDist_nonneg X Y)]

@[simp] theorem grassmannChordalDist_eq_zero_iff (X Y : Matrix n p ℝ) :
    grassmannChordalDist X Y = 0 ↔ orthonormalProjMat X = orthonormalProjMat Y := by
  rw [grassmannChordalDist_def, norm_eq_zero, grassmannProjDiff_eq_sub, sub_eq_zero]

@[simp] theorem grassmannChordalDistSq_eq_zero_iff (X Y : Matrix n p ℝ) :
    grassmannChordalDistSq X Y = 0 ↔ orthonormalProjMat X = orthonormalProjMat Y := by
  rw [← grassmannChordalDist_sq, sq_eq_zero_iff, grassmannChordalDist_eq_zero_iff]

/-- Triangle inequality for `Matrix.grassmannChordalDist`. -/
theorem grassmannChordalDist_triangle (X Y Z : Matrix n p ℝ) :
    grassmannChordalDist X Z ≤ grassmannChordalDist X Y + grassmannChordalDist Y Z := by
  rw [grassmannChordalDist_def, grassmannChordalDist_def, grassmannChordalDist_def,
    show grassmannProjDiff X Z = grassmannProjDiff X Y + grassmannProjDiff Y Z by
      simp [grassmannProjDiff_def]]
  exact norm_add_le _ _

/-- On the Stiefel manifold, $P_X X = X$. -/
theorem orthonormalProjMat_mul_stiefel [DecidableEq p] {X : Matrix n p ℝ}
    (hX : X ∈ stiefelMatrixSet n p) : orthonormalProjMat X * X = X := by
  rw [orthonormalProjMat_def, Matrix.mul_assoc, isOrthonormalCols_iff.mp hX, Matrix.mul_one]

/-- On the Stiefel manifold, $X^\top P_X = X^\top$. -/
theorem transpose_stiefel_mul_orthonormalProjMat [DecidableEq p] {X : Matrix n p ℝ}
    (hX : X ∈ stiefelMatrixSet n p) : Xᵀ * orthonormalProjMat X = Xᵀ := by
  rw [orthonormalProjMat_def, ← Matrix.mul_assoc, isOrthonormalCols_iff.mp hX, Matrix.one_mul]

/-- On the Stiefel manifold, $P_X^2 = P_X$. -/
theorem orthonormalProjMat_mul_self [DecidableEq p] {X : Matrix n p ℝ}
    (hX : X ∈ stiefelMatrixSet n p) :
    orthonormalProjMat X * orthonormalProjMat X = orthonormalProjMat X := by
  rw [orthonormalProjMat_def, ← Matrix.mul_assoc, Matrix.mul_assoc X Xᵀ X,
    isOrthonormalCols_iff.mp hX, Matrix.mul_one]

/-- On the Stiefel manifold, $P_X^\perp X = 0$. -/
theorem orthonormalComplProjMat_mul_stiefel [DecidableEq n] [DecidableEq p] {X : Matrix n p ℝ}
    (hX : X ∈ stiefelMatrixSet n p) : orthonormalComplProjMat X * X = 0 := by
  rw [orthonormalComplProjMat_eq_one_sub, Matrix.sub_mul, Matrix.one_mul,
    orthonormalProjMat_mul_stiefel hX, sub_self]

/-- On the Stiefel manifold, $X^\top P_X^\perp = 0$. -/
theorem transpose_stiefel_mul_orthonormalComplProjMat [DecidableEq n] [DecidableEq p]
    {X : Matrix n p ℝ} (hX : X ∈ stiefelMatrixSet n p) : Xᵀ * orthonormalComplProjMat X = 0 := by
  rw [orthonormalComplProjMat_eq_one_sub, Matrix.mul_sub, Matrix.mul_one,
    transpose_stiefel_mul_orthonormalProjMat hX, sub_self]

/-- On the Stiefel manifold, $P_X P_X^\perp = 0$. -/
theorem orthonormalProjMat_mul_compl [DecidableEq n] [DecidableEq p] {X : Matrix n p ℝ}
    (hX : X ∈ stiefelMatrixSet n p) : orthonormalProjMat X * orthonormalComplProjMat X = 0 := by
  rw [orthonormalComplProjMat_eq_one_sub, Matrix.mul_sub, Matrix.mul_one,
    orthonormalProjMat_mul_self hX, sub_self]

/-- On the Stiefel manifold, $P_X^\perp P_X = 0$. -/
theorem orthonormalComplProjMat_mul_proj [DecidableEq n] [DecidableEq p] {X : Matrix n p ℝ}
    (hX : X ∈ stiefelMatrixSet n p) : orthonormalComplProjMat X * orthonormalProjMat X = 0 := by
  rw [orthonormalComplProjMat_eq_one_sub, Matrix.sub_mul, Matrix.one_mul,
    orthonormalProjMat_mul_self hX, sub_self]

/-- On the Stiefel manifold, $(P_X^\perp)^2 = P_X^\perp$. -/
theorem orthonormalComplProjMat_mul_self [DecidableEq n] [DecidableEq p] {X : Matrix n p ℝ}
    (hX : X ∈ stiefelMatrixSet n p) :
    orthonormalComplProjMat X * orthonormalComplProjMat X = orthonormalComplProjMat X :=
  calc orthonormalComplProjMat X * orthonormalComplProjMat X
      = orthonormalComplProjMat X * (1 - orthonormalProjMat X) := rfl
    _ = orthonormalComplProjMat X := by
        rw [Matrix.mul_sub, Matrix.mul_one, orthonormalComplProjMat_mul_proj hX, sub_zero]

/-- On the Stiefel manifold, $\mathrm{tr}(P_X) = |p|$. -/
theorem trace_orthonormalProjMat [DecidableEq p] {X : Matrix n p ℝ}
    (hX : X ∈ stiefelMatrixSet n p) : (orthonormalProjMat X).trace = Fintype.card p := by
  rw [orthonormalProjMat_def, trace_mul_comm, isOrthonormalCols_iff.mp hX, trace_one]

/-- On the Stiefel manifold, $\|P_X\|_{\mathrm{F}}^2 = |p|$. -/
theorem frobenius_norm_orthonormalProjMat_sq [DecidableEq p] {X : Matrix n p ℝ}
    (hX : X ∈ stiefelMatrixSet n p) : ‖orthonormalProjMat X‖ ^ 2 = Fintype.card p := by
  rw [frobenius_norm_sq_eq_trace_transpose_mul, orthonormalProjMat_transpose,
    orthonormalProjMat_mul_self hX, trace_orthonormalProjMat hX]

/-- On the Stiefel manifold, $\|P_X\|_{2 \to 2} \le 1$. -/
theorem spectralNorm_orthonormalProjMat_le_one [DecidableEq n] [DecidableEq p]
    {X : Matrix n p ℝ} (hX : X ∈ stiefelMatrixSet n p) :
    spectralNorm (orthonormalProjMat X) ≤ 1 := hX.spectralNorm_mul_transpose_self_le_one

/-- On the Stiefel manifold, $\|P_X^\perp\|_{2 \to 2} \le 1$. -/
theorem spectralNorm_orthonormalComplProjMat_le_one [DecidableEq n] [DecidableEq p]
    {X : Matrix n p ℝ} (hX : X ∈ stiefelMatrixSet n p) :
    spectralNorm (orthonormalComplProjMat X) ≤ 1 :=
  hX.spectralNorm_one_sub_mul_transpose_self_le_one

/-- Exact Gram formula for the squared Grassmann chordal distance on the Stiefel manifold:
$\|X X^\top - Y Y^\top\|_{\mathrm{F}}^2 = 2 |p| - 2 \|X^\top Y\|_{\mathrm{F}}^2$. -/
theorem grassmannChordalDistSq_eq_two_mul_card_sub [DecidableEq p] {X Y : Matrix n p ℝ}
    (hX : X ∈ stiefelMatrixSet n p) (hY : Y ∈ stiefelMatrixSet n p) :
    grassmannChordalDistSq X Y = 2 * (Fintype.card p : ℝ) - 2 * ‖Xᵀ * Y‖ ^ 2 := by
  rw [grassmannChordalDistSq_def, grassmannProjDiff_eq_sub, norm_sub_sq_real,
    frobenius_norm_orthonormalProjMat_sq hX, frobenius_norm_orthonormalProjMat_sq hY,
    frobenius_real_inner_eq_trace_transpose_mul, orthonormalProjMat_transpose]
  have hinner : (orthonormalProjMat X * orthonormalProjMat Y).trace = ‖Xᵀ * Y‖ ^ 2 := by
    rw [orthonormalProjMat_def, orthonormalProjMat_def, frobenius_norm_sq_eq_trace_transpose_mul,
      transpose_mul, transpose_transpose,
      show X * Xᵀ * (Y * Yᵀ) = (X * (Xᵀ * Y)) * Yᵀ by simp only [Matrix.mul_assoc],
      trace_mul_comm (X * (Xᵀ * Y)) Yᵀ]
    simp only [Matrix.mul_assoc]
  rw [hinner]; ring

/-- Upper bound $\|X X^\top - Y Y^\top\|_{\mathrm{F}}^2 \le 2 |p|$ on the Stiefel manifold. -/
theorem grassmannChordalDistSq_le_two_mul_card [DecidableEq p] {X Y : Matrix n p ℝ}
    (hX : X ∈ stiefelMatrixSet n p) (hY : Y ∈ stiefelMatrixSet n p) :
    grassmannChordalDistSq X Y ≤ 2 * (Fintype.card p : ℝ) := by
  rw [grassmannChordalDistSq_eq_two_mul_card_sub hX hY]; linarith [sq_nonneg ‖Xᵀ * Y‖]

/-- Sharp Lipschitz bound relating Grassmann chordal distance to ambient Frobenius distance on the
Stiefel manifold: $\|X X^\top - Y Y^\top\|_{\mathrm{F}} \le \sqrt{2}\, \|X - Y\|_{\mathrm{F}}$. -/
theorem grassmannChordalDist_le_sqrt_two_mul_norm_sub [DecidableEq p] {X Y : Matrix n p ℝ}
    (hX : X ∈ stiefelMatrixSet n p) (hY : Y ∈ stiefelMatrixSet n p) :
    grassmannChordalDist X Y ≤ Real.sqrt 2 * ‖X - Y‖ := by
  refine (sq_le_sq₀ (grassmannChordalDist_nonneg X Y) (by positivity)).mp ?_
  rw [grassmannChordalDist_sq, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
    grassmannChordalDistSq_eq_two_mul_card_sub hX hY,
    frobenius_dist_sq_eq_of_stiefelMatrixSet X hY,
    frobenius_norm_sq_of_mem_unitColNormSet (stiefelMatrixSet_subset_unitColNormSet n p hX)]
  have htr : (Yᵀ * X).trace = (Xᵀ * Y).trace := by
    rw [← trace_transpose (Yᵀ * X), transpose_mul, transpose_transpose]
  have h1 : 0 ≤ ‖(1 : Matrix p p ℝ) - Xᵀ * Y‖ ^ 2 := sq_nonneg _
  rw [norm_sub_sq_real, frobenius_norm_sq_eq_trace_transpose_mul, transpose_one, Matrix.one_mul,
    trace_one, frobenius_real_inner_eq_trace_transpose_mul, transpose_one, Matrix.one_mul] at h1
  linarith

/-- Exact identity $\|P_X^\perp Y\|_{\mathrm{F}}^2 =
\tfrac{1}{2} \|X X^\top - Y Y^\top\|_{\mathrm{F}}^2$ for $X, Y \in \mathcal{S}_{n, p}$. -/
theorem norm_orthonormalComplProjMat_mul_stiefel_sq [DecidableEq n] [DecidableEq p]
    {X Y : Matrix n p ℝ} (hX : X ∈ stiefelMatrixSet n p) (hY : Y ∈ stiefelMatrixSet n p) :
    ‖orthonormalComplProjMat X * Y‖ ^ 2 = (1 / 2 : ℝ) * grassmannChordalDistSq X Y := by
  have hnorm : (Yᵀ * (X * Xᵀ * Y)).trace = ‖Xᵀ * Y‖ ^ 2 := by
    rw [frobenius_norm_sq_eq_trace_transpose_mul, transpose_mul, transpose_transpose]
    simp only [Matrix.mul_assoc]
  rw [grassmannChordalDistSq_eq_two_mul_card_sub hX hY, frobenius_norm_sq_eq_trace_transpose_mul,
    transpose_mul, orthonormalComplProjMat_transpose, Matrix.mul_assoc,
    ← Matrix.mul_assoc (orthonormalComplProjMat X) (orthonormalComplProjMat X),
    orthonormalComplProjMat_mul_self hX, orthonormalComplProjMat_eq_one_sub, Matrix.sub_mul,
    Matrix.one_mul, Matrix.mul_sub, trace_sub, isOrthonormalCols_iff.mp hY, trace_one,
    orthonormalProjMat_def, hnorm]
  ring

/-- Square-root form $\|P_X^\perp Y\|_{\mathrm{F}} =
\tfrac{1}{\sqrt{2}} \|X X^\top - Y Y^\top\|_{\mathrm{F}}$ for $X, Y \in \mathcal{S}_{n, p}$. -/
theorem norm_orthonormalComplProjMat_mul_stiefel [DecidableEq n] [DecidableEq p]
    {X Y : Matrix n p ℝ} (hX : X ∈ stiefelMatrixSet n p) (hY : Y ∈ stiefelMatrixSet n p) :
    ‖orthonormalComplProjMat X * Y‖ = (1 / Real.sqrt 2) * grassmannChordalDist X Y := by
  refine (sq_eq_sq₀ (norm_nonneg _)
    (mul_nonneg (by positivity) (grassmannChordalDist_nonneg X Y))).mp ?_
  rw [norm_orthonormalComplProjMat_mul_stiefel_sq hX hY, mul_pow, div_pow, one_pow,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), grassmannChordalDist_sq]

/-- **Orthogonal alignment equivalence**: for any $X \in \mathbb{R}^{n \times p}$ and
$Y \in \mathcal{S}_{n, p}$, $X X^\top = Y Y^\top$ if and only if $Y = X Q$ for some
$Q \in \mathcal{S}_{p, p}$. -/
theorem orthonormalProjMat_eq_iff_exists_mem_stiefelMatrixSet_mul [DecidableEq p]
    {X Y : Matrix n p ℝ} (hY : Y ∈ stiefelMatrixSet n p) :
    orthonormalProjMat X = orthonormalProjMat Y ↔ ∃ Q ∈ stiefelMatrixSet p p, Y = X * Q := by
  refine ⟨fun hP ↦ ⟨Xᵀ * Y, ?_, ?_⟩, fun ⟨Q, hQ, hYQ⟩ ↦ ?_⟩
  · rw [mem_stiefelMatrixSet_iff, isOrthonormalCols_iff, transpose_mul, transpose_transpose,
      Matrix.mul_assoc, ← Matrix.mul_assoc X Xᵀ Y, ← orthonormalProjMat_def X, hP,
      orthonormalProjMat_mul_stiefel hY, isOrthonormalCols_iff.mp hY]
  · rw [← Matrix.mul_assoc, ← orthonormalProjMat_def X, hP, orthonormalProjMat_mul_stiefel hY]
  · have hQQt : Q * Qᵀ = 1 := mul_eq_one_comm.mp (isOrthonormalCols_iff.mp hQ)
    rw [orthonormalProjMat_def, orthonormalProjMat_def, hYQ, transpose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc Q Qᵀ Xᵀ, hQQt, Matrix.one_mul]

end StiefelAlgebra

end GrassmannProjectors

/-! ### 2. Singular-Value Cross-Projection Inequalities for Stiefel Pairs -/

section SingularValueCrossProjection

variable {n p : Type*} [Fintype n] [Fintype p] [DecidableEq p]

/-- Every singular value of the cross-Gram matrix $X^\top Y$ of a Stiefel pair is at most $1$. -/
theorem singularValue_transpose_mul_le_one {X Y : Matrix n p ℝ}
    (hX : X ∈ stiefelMatrixSet n p) (hY : Y ∈ stiefelMatrixSet n p) (k : ℕ) :
    (Xᵀ * Y).singularValue k ≤ 1 := by
  classical
  calc (Xᵀ * Y).singularValue k
      ≤ (Xᵀ * Y).singularValue 0 := singularValue_antitone (Xᵀ * Y) (Nat.zero_le k)
    _ = spectralNorm (Xᵀ * Y) := singularValue_zero_eq_spectralNorm (Xᵀ * Y)
    _ ≤ spectralNorm Xᵀ * spectralNorm Y := spectralNorm_mul_le Xᵀ Y
    _ = spectralNorm X * spectralNorm Y := by rw [spectralNorm_transpose]
    _ ≤ 1 * 1 := mul_le_mul hX.spectralNorm_le_one hY.spectralNorm_le_one
        (spectralNorm_nonneg Y) zero_le_one
    _ = 1 := one_mul 1

/-- Singular-value formula for the squared Grassmann chordal distance:
$\|X X^\top - Y Y^\top\|_{\mathrm{F}}^2 = 2 \sum_{k} \bigl(1 - \sigma_k(X^\top Y)^2\bigr)$. -/
theorem grassmannChordalDistSq_eq_two_mul_sum_one_sub_singularValue_sq {X Y : Matrix n p ℝ}
    (hX : X ∈ stiefelMatrixSet n p) (hY : Y ∈ stiefelMatrixSet n p) :
    grassmannChordalDistSq X Y =
      2 * ∑ k : Fin (Fintype.card p), (1 - (Xᵀ * Y).singularValue k ^ 2) := by
  rw [grassmannChordalDistSq_eq_two_mul_card_sub hX hY,
    frobenius_norm_sq_eq_sum_sq_singularValues (Xᵀ * Y), min_self,
    ← Fin.sum_univ_eq_sum_range (fun k ↦ (Xᵀ * Y).toEuclideanLin.singularValues k ^ 2),
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one]
  simp only [singularValue_def]
  ring

/-- A Grassmann chordal distance bound
$\|X X^\top - Y Y^\top\|_{\mathrm{F}}^2 \le 2(1 - \sigma_{\mathrm{low}}^2)$ forces every singular
value of $X^\top Y$ to be at least $\sigma_{\mathrm{low}}$. -/
theorem le_singularValue_transpose_mul_of_grassmannChordalDistSq_le {X Y : Matrix n p ℝ}
    (hX : X ∈ stiefelMatrixSet n p) (hY : Y ∈ stiefelMatrixSet n p) {σLow : ℝ}
    (hσ : 0 ≤ σLow) (hdist : grassmannChordalDistSq X Y ≤ 2 * (1 - σLow ^ 2))
    (k : Fin (Fintype.card p)) : σLow ≤ (Xᵀ * Y).singularValue k := by
  have hterm : ∀ j : Fin (Fintype.card p), 0 ≤ 1 - (Xᵀ * Y).singularValue j ^ 2 := fun j ↦ by
    nlinarith [singularValue_transpose_mul_le_one hX hY j, singularValue_nonneg (Xᵀ * Y) j]
  have hsingle := Finset.single_le_sum (fun j _ ↦ hterm j) (Finset.mem_univ k)
  rw [grassmannChordalDistSq_eq_two_mul_sum_one_sub_singularValue_sq hX hY] at hdist
  exact (sq_le_sq₀ hσ (singularValue_nonneg (Xᵀ * Y) k)).mp (by linarith)

/-- Exact singular-value sum identity for the cross-projected residual:
$\|P_X^\perp P_Y X\|_{\mathrm{F}}^2 =
\sum_k \sigma_k(X^\top Y)^2 \bigl(1 - \sigma_k(X^\top Y)^2\bigr)$. -/
theorem norm_orthonormalComplProjMat_mul_proj_mul_sq_eq_sum [DecidableEq n] {X Y : Matrix n p ℝ}
    (hX : X ∈ stiefelMatrixSet n p) (hY : Y ∈ stiefelMatrixSet n p) :
    ‖orthonormalComplProjMat X * orthonormalProjMat Y * X‖ ^ 2 =
      ∑ k : Fin (Fintype.card p),
        (Xᵀ * Y).singularValue k ^ 2 * (1 - (Xᵀ * Y).singularValue k ^ 2) := by
  let A : Matrix p p ℝ := Xᵀ * Y
  let σ : Fin (Fintype.card p) → ℝ := fun k ↦ A.singularValue k
  obtain ⟨U, V, hU, hV, hVVt, hA, _⟩ := exists_thinSVD_of_card_le (le_refl (Fintype.card p)) A
  change A = U * Matrix.diagonal σ * Vᵀ at hA
  have hgram : (orthonormalComplProjMat X * orthonormalProjMat Y * X)ᵀ *
      (orthonormalComplProjMat X * orthonormalProjMat Y * X) = A * (1 - Aᵀ * A) * Aᵀ := by
    have hAt : Aᵀ = Yᵀ * X := by simp [A, transpose_mul]
    have hcompl : orthonormalComplProjMat X *
        (orthonormalComplProjMat X * (orthonormalProjMat Y * X)) =
        orthonormalComplProjMat X * (orthonormalProjMat Y * X) := by
      rw [← Matrix.mul_assoc, orthonormalComplProjMat_mul_self hX]
    simp only [transpose_mul, orthonormalComplProjMat_transpose, orthonormalProjMat_transpose,
      Matrix.mul_assoc]
    rw [hcompl, orthonormalProjMat_def Y, orthonormalComplProjMat_eq_one_sub,
      orthonormalProjMat_def X]
    calc Xᵀ * (Y * Yᵀ * ((1 - X * Xᵀ) * (Y * Yᵀ * X)))
        = (Xᵀ * Y) * (Yᵀ * Y - (Yᵀ * X) * (Xᵀ * Y)) * (Yᵀ * X) := by
          simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_assoc]
      _ = A * ((1 - Aᵀ * A) * Aᵀ) := by rw [isOrthonormalCols_iff.mp hY, ← hAt, Matrix.mul_assoc]
  have hAtA : Aᵀ * A = V * Matrix.diagonal (fun k ↦ σ k ^ 2) * Vᵀ := by
    rw [hA, transpose_mul, transpose_mul, transpose_transpose, diagonal_transpose]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᵀ U, isOrthonormalCols_iff.mp hU, Matrix.one_mul,
      ← Matrix.mul_assoc (Matrix.diagonal σ), diagonal_mul_diagonal]
    congr 2; congr 1; ext k; exact (sq (σ k)).symm
  have honeSub : (1 : Matrix p p ℝ) - Aᵀ * A =
      V * Matrix.diagonal (fun k ↦ 1 - σ k ^ 2) * Vᵀ := by
    rw [hAtA, ← hVVt,
      show V * Vᵀ - V * Matrix.diagonal (fun k ↦ σ k ^ 2) * Vᵀ =
          V * (1 - Matrix.diagonal (fun k ↦ σ k ^ 2)) * Vᵀ by
        simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one],
      ← diagonal_one, ← diagonal_sub]
  have hprod : A * (1 - Aᵀ * A) * Aᵀ =
      U * Matrix.diagonal (fun k ↦ σ k ^ 2 * (1 - σ k ^ 2)) * Uᵀ := by
    rw [honeSub, hA, transpose_mul, transpose_mul, transpose_transpose, diagonal_transpose]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Vᵀ V, isOrthonormalCols_iff.mp hV, Matrix.one_mul,
      ← Matrix.mul_assoc Vᵀ V, isOrthonormalCols_iff.mp hV, Matrix.one_mul,
      ← Matrix.mul_assoc (Matrix.diagonal σ), diagonal_mul_diagonal,
      ← Matrix.mul_assoc (Matrix.diagonal _), diagonal_mul_diagonal]
    congr 2; congr 1; ext k; ring
  rw [frobenius_norm_sq_eq_trace_transpose_mul, hgram, hprod,
    trace_orth_conj_diag (isOrthonormalCols_iff.mp hU)]

/-- Lower bound on the cross-projected residual from a uniform singular-value floor on $X^\top Y$:
$\tfrac{1}{2} \sigma_{\mathrm{low}}^2 \|X X^\top - Y Y^\top\|_{\mathrm{F}}^2 \le
\|P_X^\perp P_Y X\|_{\mathrm{F}}^2$. -/
theorem half_sq_mul_grassmannChordalDistSq_le_norm_complProj_mul_proj_mul_sq [DecidableEq n]
    {X Y : Matrix n p ℝ} (hX : X ∈ stiefelMatrixSet n p) (hY : Y ∈ stiefelMatrixSet n p)
    {σLow : ℝ} (hσ : 0 ≤ σLow)
    (hmin : ∀ k : Fin (Fintype.card p), σLow ≤ (Xᵀ * Y).singularValue k) :
    (1 / 2 : ℝ) * σLow ^ 2 * grassmannChordalDistSq X Y ≤
      ‖orthonormalComplProjMat X * orthonormalProjMat Y * X‖ ^ 2 := by
  rw [grassmannChordalDistSq_eq_two_mul_sum_one_sub_singularValue_sq hX hY,
    norm_orthonormalComplProjMat_mul_proj_mul_sq_eq_sum hX hY,
    show (1 / 2 : ℝ) * σLow ^ 2 *
        (2 * ∑ k : Fin (Fintype.card p), (1 - (Xᵀ * Y).singularValue k ^ 2)) =
        ∑ k : Fin (Fintype.card p), σLow ^ 2 * (1 - (Xᵀ * Y).singularValue k ^ 2) by
      rw [← Finset.mul_sum]; ring]
  refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hσ (hmin k) 2) ?_
  nlinarith [singularValue_transpose_mul_le_one hX hY k, singularValue_nonneg (Xᵀ * Y) k]

/-- Lower bound on the cross-projected residual directly from the Grassmann chordal distance
threshold $\|X X^\top - Y Y^\top\|_{\mathrm{F}}^2 \le 2(1 - \sigma_{\mathrm{low}}^2)$. -/
theorem half_sq_mul_grassmannChordalDistSq_le_norm_complProj_mul_proj_mul_sq_of_dist_le
    [DecidableEq n] {X Y : Matrix n p ℝ} (hX : X ∈ stiefelMatrixSet n p)
    (hY : Y ∈ stiefelMatrixSet n p) {σLow : ℝ} (hσ : 0 ≤ σLow)
    (hdist : grassmannChordalDistSq X Y ≤ 2 * (1 - σLow ^ 2)) :
    (1 / 2 : ℝ) * σLow ^ 2 * grassmannChordalDistSq X Y ≤
      ‖orthonormalComplProjMat X * orthonormalProjMat Y * X‖ ^ 2 :=
  half_sq_mul_grassmannChordalDistSq_le_norm_complProj_mul_proj_mul_sq hX hY hσ
    (le_singularValue_transpose_mul_of_grassmannChordalDistSq_le hX hY hσ hdist)

end SingularValueCrossProjection

/-! ### 3. Rayleigh–Stiefel Maximization -/

section RayleighStiefel

variable {n p : Type*} [Fintype n] [Fintype p] [DecidableEq p]

/-- A matrix $X \in \mathcal{S}_{n, p}$ is a *Rayleigh–Stiefel maximizer* of
$H \in \mathbb{R}^{n \times n}$ if it globally maximizes $U \mapsto \mathrm{tr}(U^\top H U)$
over $\mathcal{S}_{n, p}$. -/
def IsRayleighStiefelMax (H : Matrix n n ℝ) (X : Matrix n p ℝ) : Prop :=
  X ∈ stiefelMatrixSet n p ∧
    IsMaxOn (fun U : Matrix n p ℝ ↦ (Uᵀ * H * U).trace) (stiefelMatrixSet n p) X

/-- Definitional expansion of `Matrix.IsRayleighStiefelMax`. -/
@[simp, grind =]
theorem isRayleighStiefelMax_iff (H : Matrix n n ℝ) (X : Matrix n p ℝ) :
    IsRayleighStiefelMax H X ↔
      X ∈ stiefelMatrixSet n p ∧
        IsMaxOn (fun U : Matrix n p ℝ ↦ (Uᵀ * H * U).trace) (stiefelMatrixSet n p) X := Iff.rfl

/-- Definitional expansion of `Matrix.IsRayleighStiefelMax`. -/
theorem isRayleighStiefelMax_def (H : Matrix n n ℝ) (X : Matrix n p ℝ) :
    IsRayleighStiefelMax H X ↔
      X ∈ stiefelMatrixSet n p ∧
        IsMaxOn (fun U : Matrix n p ℝ ↦ (Uᵀ * H * U).trace) (stiefelMatrixSet n p) X := Iff.rfl

/-- Every Rayleigh–Stiefel maximizer lies in `Matrix.stiefelMatrixSet`. -/
theorem IsRayleighStiefelMax.mem_stiefelMatrixSet {H : Matrix n n ℝ} {X : Matrix n p ℝ}
    (h : IsRayleighStiefelMax H X) : X ∈ stiefelMatrixSet n p := h.1

/-- Optimality inequality for a Rayleigh–Stiefel maximizer on `Matrix.stiefelMatrixSet`. -/
theorem IsRayleighStiefelMax.trace_le {H : Matrix n n ℝ} {X U : Matrix n p ℝ}
    (h : IsRayleighStiefelMax H X) (hU : U ∈ stiefelMatrixSet n p) :
    (Uᵀ * H * U).trace ≤ (Xᵀ * H * X).trace := h.2 hU

/-- Whenever $|p| \le |n|$, every $H \in \mathbb{R}^{n \times n}$ admits a Rayleigh–Stiefel
maximizer on $\mathcal{S}_{n, p}$. -/
theorem exists_isRayleighStiefelMax_of_card_le (hcard : Fintype.card p ≤ Fintype.card n)
    (H : Matrix n n ℝ) : ∃ X : Matrix n p ℝ, IsRayleighStiefelMax H X := by
  have hcont : Continuous (fun U : Matrix n p ℝ ↦ (Uᵀ * H * U).trace) :=
    ((continuous_id.matrix_transpose.matrix_mul continuous_const).matrix_mul
      continuous_id).matrix_trace
  obtain ⟨X, hX, hmax⟩ := (isCompact_stiefelMatrixSet n p).exists_isMaxOn
    ((stiefelMatrixSet_nonempty_iff n p).mpr hcard) hcont.continuousOn
  exact ⟨X, hX, hmax⟩

private lemma exists_polar_retraction_step {X G : Matrix n p ℝ}
    (hX : X ∈ stiefelMatrixSet n p) (hXG : Xᵀ * G = 0) {L : ℝ} (hL : 0 < L)
    (hG_spec : spectralNorm G ≤ L) :
    ∃ S : Matrix p p ℝ, Sᵀ = S ∧
      (X + (1 / (2 * L)) • G) * S ∈ stiefelMatrixSet n p ∧
      ‖((1 / (2 * L)) • G) * S‖ ^ 2 = (1 / (2 * L)) ^ 2 * (S * (Gᵀ * G) * S).trace ∧
      (4 / 5 : ℝ) * (1 / (2 * L)) ^ 2 * ‖G‖ ^ 2 ≤ ‖((1 / (2 * L)) • G) * S‖ ^ 2 := by
  classical
  let α : ℝ := 1 / (2 * L); let A : Matrix p p ℝ := Gᵀ * G
  have hA_herm : A.IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]; simp [A, transpose_mul]
  let lam : p → ℝ := hA_herm.eigenvalues
  have hlam_nonneg : ∀ k : p, 0 ≤ lam k := fun k ↦ by
    have h1 := hA_herm.eigenvalues_eq k; rw [RCLike.re_to_real] at h1
    have hsq : lam k = ‖G.toEuclideanLin (hA_herm.eigenvectorBasis k)‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, inner_toEuclideanLin_left, ← mul_toEuclideanLin_apply]
      simpa only [lam, A, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct,
        Pi.star_apply, star_trivial, toEuclideanLin, toLpLin_apply, mul_comm] using h1
    rw [hsq]; exact sq_nonneg _
  have hlam_le : ∀ k : p, lam k ≤ L ^ 2 := fun k ↦ by
    have hnorm_eq : spectralNorm A = ‖lam‖ := by
      simpa only [spectralNorm_eq_l2OpNorm] using hA_herm.l2_opNorm_eq_norm_eigenvalues
    have h1 : lam k ≤ ‖lam‖ := by
      rw [← Real.norm_of_nonneg (hlam_nonneg k)]; exact norm_le_pi_norm lam k
    have h2 : spectralNorm A ≤ L ^ 2 := by
      rw [show A = Gᵀ * G from rfl, spectralNorm_transpose_mul_self]
      exact pow_le_pow_left₀ (spectralNorm_nonneg G) hG_spec 2
    linarith
  let V : Matrix p p ℝ := (hA_herm.eigenvectorUnitary : Matrix p p ℝ)
  have hVtV : Vᵀ * V = 1 := by
    simpa only [V, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      mem_unitaryGroup_iff'.mp hA_herm.eigenvectorUnitary.property
  have hVVt : V * Vᵀ = 1 := by
    simpa only [V, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      mem_unitaryGroup_iff.mp hA_herm.eigenvectorUnitary.property
  have hA_spec : A = V * Matrix.diagonal lam * Vᵀ := by
    simpa only [V, lam, Unitary.conjStarAlgAut_apply, Unitary.coe_star, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id, Function.id_comp] using
      hA_herm.spectral_theorem
  let s : p → ℝ := fun k ↦ (Real.sqrt (1 + α ^ 2 * lam k))⁻¹
  let S : Matrix p p ℝ := V * Matrix.diagonal s * Vᵀ
  have hS_symm : Sᵀ = S := by
    simp only [S, transpose_mul, transpose_transpose, diagonal_transpose, Matrix.mul_assoc]
  have hGX : Gᵀ * X = 0 := by
    rw [← transpose_transpose X, ← transpose_mul, hXG, transpose_zero]
  have hGramXD : (X + α • G)ᵀ * (X + α • G) =
      V * Matrix.diagonal (fun k ↦ 1 + α ^ 2 * lam k) * Vᵀ := by
    have h1 : (X + α • G)ᵀ * (X + α • G) = (1 : Matrix p p ℝ) + α ^ 2 • A := by
      calc (X + α • G)ᵀ * (X + α • G)
          = Xᵀ * X + α • (Xᵀ * G) + α • (Gᵀ * X) + (α * α) • (Gᵀ * G) := by
            simp only [transpose_add, transpose_smul, Matrix.add_mul, Matrix.mul_add,
              Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_smul]; abel
        _ = 1 + α ^ 2 • A := by
            rw [isOrthonormalCols_iff.mp hX, hXG, hGX, smul_zero, add_zero, add_zero, sq]
    rw [h1, hA_spec, ← hVVt,
      show V * Vᵀ + α ^ 2 • (V * Matrix.diagonal lam * Vᵀ) =
          V * (1 + α ^ 2 • Matrix.diagonal lam) * Vᵀ by
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.mul_smul,
          Matrix.smul_mul],
      ← diagonal_one, ← diagonal_smul, ← diagonal_add]; rfl
  have hU_stiefel : (X + α • G) * S ∈ stiefelMatrixSet n p := by
    rw [mem_stiefelMatrixSet_iff, isOrthonormalCols_iff,
      show ((X + α • G) * S)ᵀ * ((X + α • G) * S) = S * ((X + α • G)ᵀ * (X + α • G)) * S by
        simp only [transpose_mul, hS_symm, Matrix.mul_assoc],
      hGramXD, orth_conj_diag_mul_three hVtV]
    have hdiag : (fun k ↦ s k * (1 + α ^ 2 * lam k) * s k) = fun _ ↦ (1 : ℝ) := funext fun k ↦ by
      have hpos : 0 < 1 + α ^ 2 * lam k := by nlinarith [hlam_nonneg k, sq_nonneg α]
      have hsq : Real.sqrt (1 + α ^ 2 * lam k) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
      simp only [s]; field_simp [hsq]; exact (Real.sq_sqrt hpos.le).symm
    rw [hdiag, diagonal_one, Matrix.mul_one, hVVt]
  have hSAS_trace : (S * A * S).trace = ∑ k : p, lam k / (1 + α ^ 2 * lam k) := by
    rw [hA_spec, orth_conj_diag_mul_three hVtV, trace_orth_conj_diag hVtV]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hpos : 0 ≤ 1 + α ^ 2 * lam k := by nlinarith [hlam_nonneg k, sq_nonneg α]
    calc s k * lam k * s k = lam k * (s k * s k) := by ring
      _ = lam k / (1 + α ^ 2 * lam k) := by
        simp only [s, ← mul_inv, Real.mul_self_sqrt hpos, div_eq_mul_inv]
  have hG_norm_eq : ‖G‖ ^ 2 = ∑ k : p, lam k := by
    rw [frobenius_norm_sq_eq_trace_transpose_mul, show Gᵀ * G = A from rfl, hA_spec,
      trace_orth_conj_diag hVtV]
  have hW_norm_eq : ‖(α • G) * S‖ ^ 2 = α ^ 2 * (S * A * S).trace := by
    rw [frobenius_norm_sq_eq_trace_transpose_mul]
    simp only [Matrix.smul_mul, transpose_smul, transpose_mul, hS_symm, Matrix.mul_smul,
      smul_smul, trace_smul, smul_eq_mul, sq, A, Matrix.mul_assoc]
  have hsum : (4 / 5 : ℝ) * ∑ k : p, lam k ≤ ∑ k : p, lam k / (1 + α ^ 2 * lam k) := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k _ ↦ ?_
    have hα2 : α ^ 2 * lam k ≤ 1 / 4 := by
      have h1 : α ^ 2 * L ^ 2 = 1 / 4 := by dsimp [α]; field_simp [hL.ne']; ring
      nlinarith [hlam_le k, sq_nonneg α]
    have hden_pos : 0 < 1 + α ^ 2 * lam k := by nlinarith [hlam_nonneg k, sq_nonneg α]
    rw [le_div_iff₀ hden_pos]; nlinarith [hlam_nonneg k]
  refine ⟨S, hS_symm, hU_stiefel, hW_norm_eq, ?_⟩
  calc (4 / 5 : ℝ) * α ^ 2 * ‖G‖ ^ 2
      = α ^ 2 * ((4 / 5 : ℝ) * ∑ k : p, lam k) := by rw [hG_norm_eq]; ring
    _ ≤ α ^ 2 * ∑ k : p, lam k / (1 + α ^ 2 * lam k) :=
        mul_le_mul_of_nonneg_left hsum (sq_nonneg α)
    _ = ‖(α • G) * S‖ ^ 2 := by rw [hW_norm_eq, hSAS_trace]

/-- **Quantitative Rayleigh–Stiefel sufficient-decrease bound**: for symmetric
$H \in \mathbb{R}^{n \times n}$ with $\|H\|_{2 \to 2} \le L$ ($L > 0$), any
$X \in \mathcal{S}_{n, p}$, and any Rayleigh–Stiefel maximizer $X'$ of $H$,
$$\|P_X^\perp H X\|_{\mathrm{F}}^2 \le
  \frac{5}{2}\, L \bigl(\mathrm{tr}(X'^\top H X') - \mathrm{tr}(X^\top H X)\bigr).$$ -/
theorem norm_orthonormalComplProjMat_mul_sq_le_of_isRayleighStiefelMax [DecidableEq n]
    {H : Matrix n n ℝ} (hH : H.IsSymm) {X X' : Matrix n p ℝ}
    (hX : X ∈ stiefelMatrixSet n p) (hmax : IsRayleighStiefelMax H X')
    {L : ℝ} (hL : 0 < L) (hH_le : spectralNorm H ≤ L) :
    ‖orthonormalComplProjMat X * H * X‖ ^ 2 ≤
      (5 / 2 : ℝ) * L * ((X'ᵀ * H * X').trace - (Xᵀ * H * X).trace) := by
  let G : Matrix n p ℝ := orthonormalComplProjMat X * H * X
  let α : ℝ := 1 / (2 * L)
  have hα : 0 < α := by positivity
  have hXG : Xᵀ * G = 0 := by
    simp only [G, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Xᵀ (orthonormalComplProjMat X),
      transpose_stiefel_mul_orthonormalComplProjMat hX, Matrix.zero_mul]
  have hG_spec : spectralNorm G ≤ L := by
    calc spectralNorm G
        ≤ spectralNorm (orthonormalComplProjMat X * H) * spectralNorm X := spectralNorm_mul_le _ _
      _ ≤ (spectralNorm (orthonormalComplProjMat X) * spectralNorm H) * spectralNorm X :=
          mul_le_mul_of_nonneg_right (spectralNorm_mul_le _ _) (spectralNorm_nonneg _)
      _ ≤ (1 * L) * 1 :=
          mul_le_mul (mul_le_mul (spectralNorm_orthonormalComplProjMat_le_one hX) hH_le
            (spectralNorm_nonneg H) zero_le_one) hX.spectralNorm_le_one (spectralNorm_nonneg X)
            (by positivity)
      _ = L := by ring
  obtain ⟨S, hS_symm, hU_stiefel, hW_norm, hW_lower⟩ :=
    exists_polar_retraction_step hX hXG hL hG_spec
  let W : Matrix n p ℝ := (α • G) * S; let U : Matrix n p ℝ := (X + α • G) * S
  have hU_split : U = X * S + W := Matrix.add_mul X (α • G) S
  have hXW : Xᵀ * W = 0 := by simp [W, ← Matrix.mul_assoc, Matrix.mul_smul, hXG]
  have hWX : Wᵀ * X = 0 := by
    rw [← transpose_transpose X, ← transpose_mul, hXW, transpose_zero]
  have hSS_sub : S * S = 1 - Wᵀ * W := by
    have hexp : Uᵀ * U = S * S + Wᵀ * W := by
      rw [hU_split, transpose_add, transpose_mul, hS_symm]
      calc (S * Xᵀ + Wᵀ) * (X * S + W)
          = S * (Xᵀ * X) * S + S * (Xᵀ * W) + (Wᵀ * X) * S + Wᵀ * W := by
            simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]; abel
        _ = S * S + Wᵀ * W := by
            rw [isOrthonormalCols_iff.mp hX, Matrix.mul_one, hXW, hWX, Matrix.mul_zero,
              Matrix.zero_mul, add_zero, add_zero]
    exact eq_sub_of_add_eq (hexp ▸ isOrthonormalCols_iff.mp hU_stiefel)
  have hcross : (Wᵀ * H * (X * S)).trace = (1 / α) * ‖W‖ ^ 2 := by
    have hGHX : Gᵀ * H * X = Gᵀ * G := by
      simp only [G, transpose_mul, orthonormalComplProjMat_transpose, hH.eq, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (orthonormalComplProjMat X) (orthonormalComplProjMat X),
        orthonormalComplProjMat_mul_self hX]
    have hW_lhs : (Wᵀ * H * (X * S)).trace = α * (S * (Gᵀ * G) * S).trace := by
      simp only [W, Matrix.smul_mul, transpose_smul, transpose_mul, hS_symm, trace_smul,
        smul_eq_mul]
      rw [show S * Gᵀ * H * (X * S) = S * (Gᵀ * H * X) * S by simp only [Matrix.mul_assoc], hGHX]
    change ‖W‖ ^ 2 = α ^ 2 * (S * (Gᵀ * G) * S).trace at hW_norm
    rw [hW_lhs, hW_norm]; field_simp [hα.ne']
  have hcross_symm : ((X * S)ᵀ * H * W).trace = (Wᵀ * H * (X * S)).trace := by
    rw [← trace_transpose ((X * S)ᵀ * H * W)]
    simp only [transpose_mul, transpose_transpose, hH.eq, Matrix.mul_assoc]
  have hquad1 : ((X * S)ᵀ * H * (X * S)).trace - (Xᵀ * H * X).trace =
      -((X * Wᵀ)ᵀ * H * (X * Wᵀ)).trace := by
    have h1 : ((X * S)ᵀ * H * (X * S)).trace = (Xᵀ * H * X * (S * S)).trace := by
      simp only [transpose_mul, hS_symm, Matrix.mul_assoc]
      rw [trace_mul_comm S]; simp only [Matrix.mul_assoc]
    have h2 : (Xᵀ * H * X * (Wᵀ * W)).trace = ((X * Wᵀ)ᵀ * H * (X * Wᵀ)).trace := by
      rw [← Matrix.mul_assoc (Xᵀ * H * X) Wᵀ W, trace_mul_comm _ W]
      simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
    rw [h1, ← trace_sub,
      show Xᵀ * H * X * (S * S) - Xᵀ * H * X = Xᵀ * H * X * (S * S - 1) by
        rw [Matrix.mul_sub, Matrix.mul_one],
      hSS_sub, sub_sub_cancel_left, Matrix.mul_neg, trace_neg, h2]
  have htr_diff : (Uᵀ * H * U).trace - (Xᵀ * H * X).trace =
      -((X * Wᵀ)ᵀ * H * (X * Wᵀ)).trace + 4 * L * ‖W‖ ^ 2 + (Wᵀ * H * W).trace := by
    have hexp : (Uᵀ * H * U).trace = ((X * S)ᵀ * H * (X * S)).trace +
        ((X * S)ᵀ * H * W).trace + (Wᵀ * H * (X * S)).trace + (Wᵀ * H * W).trace := by
      rw [hU_split]; simp only [transpose_add, Matrix.add_mul, Matrix.mul_add, trace_add]; ring
    have h2 : (1 / α) * ‖W‖ ^ 2 + (1 / α) * ‖W‖ ^ 2 = 4 * L * ‖W‖ ^ 2 := by
      dsimp [α]; field_simp [hL.ne']; ring
    rw [hexp, hcross_symm, hcross]; linarith [hquad1, h2]
  have hb_quad1 : -L * ‖W‖ ^ 2 ≤ -((X * Wᵀ)ᵀ * H * (X * Wᵀ)).trace := by
    have h1 := (abs_le.mp (abs_trace_transpose_mul_mul_le H (X * Wᵀ))).2
    rw [hX.frobenius_norm_mul_left_eq, frobenius_norm_transpose] at h1; nlinarith [sq_nonneg ‖W‖]
  have hb_quad2 : -L * ‖W‖ ^ 2 ≤ (Wᵀ * H * W).trace := by
    nlinarith [(abs_le.mp (abs_trace_transpose_mul_mul_le H W)).1, sq_nonneg ‖W‖]
  have hopt : 2 * L * ‖W‖ ^ 2 ≤ (X'ᵀ * H * X').trace - (Xᵀ * H * X).trace := by
    linarith [hmax.trace_le hU_stiefel, htr_diff, hb_quad1, hb_quad2]
  have hcoeff : 2 * L * ((4 / 5 : ℝ) * α ^ 2 * ‖G‖ ^ 2) = (2 / (5 * L)) * ‖G‖ ^ 2 := by
    dsimp [α]; field_simp [hL.ne']; ring
  have hmain : (2 / (5 * L)) * ‖G‖ ^ 2 ≤ (X'ᵀ * H * X').trace - (Xᵀ * H * X).trace := by
    nlinarith [mul_le_mul_of_nonneg_left hW_lower (by positivity : 0 ≤ 2 * L)]
  have hmul := mul_le_mul_of_nonneg_left hmain (by positivity : 0 ≤ (5 / 2 : ℝ) * L)
  have hcancel : (5 / 2 : ℝ) * L * ((2 / (5 * L)) * ‖G‖ ^ 2) = ‖G‖ ^ 2 := by field_simp [hL.ne']
  linarith

/-- **First-order Riemannian stationarity for Rayleigh–Stiefel maximizers**: for symmetric $H$,
every global maximizer $X$ satisfies $P_X^\perp H X = 0$. -/
theorem orthonormalComplProjMat_mul_mul_eq_zero_of_isRayleighStiefelMax [DecidableEq n]
    {H : Matrix n n ℝ} (hH : H.IsSymm) {X : Matrix n p ℝ} (hmax : IsRayleighStiefelMax H X) :
    orthonormalComplProjMat X * H * X = 0 := by
  have hL : 0 < spectralNorm H + 1 := by linarith [spectralNorm_nonneg H]
  have hbound := norm_orthonormalComplProjMat_mul_sq_le_of_isRayleighStiefelMax hH hmax.1 hmax hL
    (by linarith)
  rw [sub_self, mul_zero] at hbound
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hbound (sq_nonneg _)))

end RayleighStiefel

/-! ### 4. Low-Rank Stiefel Multiplier Operator and Grassmann Lipschitz Bound -/

section StiefelMultiplier

variable {n p : Type*} [Fintype n] [Fintype p] [DecidableEq n]

/-- The low-rank off-diagonal Stiefel multiplier operator
$$\Lambda(M, X) = -(X X^\top) M (I_n - X X^\top) - (I_n - X X^\top) M (X X^\top).$$ -/
def stiefelMultiplierOp (M : Matrix n n ℝ) (X : Matrix n p ℝ) : Matrix n n ℝ :=
  -(X * Xᵀ) * M * (1 - X * Xᵀ) - (1 - X * Xᵀ) * M * (X * Xᵀ)

/-- Definitional expansion of `Matrix.stiefelMultiplierOp`. -/
theorem stiefelMultiplierOp_def (M : Matrix n n ℝ) (X : Matrix n p ℝ) :
    stiefelMultiplierOp M X = -(X * Xᵀ) * M * (1 - X * Xᵀ) - (1 - X * Xᵀ) * M * (X * Xᵀ) := rfl

/-- Expression of `Matrix.stiefelMultiplierOp` via `orthonormalProjMat` and
`orthonormalComplProjMat`. -/
theorem stiefelMultiplierOp_eq_proj (M : Matrix n n ℝ) (X : Matrix n p ℝ) :
    stiefelMultiplierOp M X =
      -(orthonormalProjMat X) * M * orthonormalComplProjMat X -
        orthonormalComplProjMat X * M * orthonormalProjMat X := rfl

@[simp] theorem stiefelMultiplierOp_zero_left (X : Matrix n p ℝ) :
    stiefelMultiplierOp (0 : Matrix n n ℝ) X = 0 := by simp [stiefelMultiplierOp_def]

/-- Additivity of `Matrix.stiefelMultiplierOp` in its matrix argument. -/
theorem stiefelMultiplierOp_add_left (M₁ M₂ : Matrix n n ℝ) (X : Matrix n p ℝ) :
    stiefelMultiplierOp (M₁ + M₂) X = stiefelMultiplierOp M₁ X + stiefelMultiplierOp M₂ X := by
  simp only [stiefelMultiplierOp_def, Matrix.mul_add, Matrix.add_mul]; abel

/-- Subtractivity of `Matrix.stiefelMultiplierOp` in its matrix argument. -/
theorem stiefelMultiplierOp_sub_left (M₁ M₂ : Matrix n n ℝ) (X : Matrix n p ℝ) :
    stiefelMultiplierOp (M₁ - M₂) X = stiefelMultiplierOp M₁ X - stiefelMultiplierOp M₂ X := by
  simp only [stiefelMultiplierOp_def, Matrix.mul_sub, Matrix.sub_mul]; abel

/-- Scalar homogeneity of `Matrix.stiefelMultiplierOp` in its matrix argument. -/
theorem stiefelMultiplierOp_smul_left (c : ℝ) (M : Matrix n n ℝ) (X : Matrix n p ℝ) :
    stiefelMultiplierOp (c • M) X = c • stiefelMultiplierOp M X := by
  simp only [stiefelMultiplierOp_def, Matrix.mul_smul, Matrix.smul_mul, smul_sub]

/-- Transpose equivariance of `Matrix.stiefelMultiplierOp`. -/
theorem stiefelMultiplierOp_transpose (M : Matrix n n ℝ) (X : Matrix n p ℝ) :
    (stiefelMultiplierOp M X)ᵀ = stiefelMultiplierOp Mᵀ X := by
  simp only [stiefelMultiplierOp_eq_proj, transpose_sub, transpose_mul, transpose_neg,
    orthonormalProjMat_transpose, orthonormalComplProjMat_transpose, Matrix.mul_assoc]
  simp only [Matrix.neg_mul, Matrix.mul_neg, sub_eq_add_neg, add_comm]

/-- `Matrix.stiefelMultiplierOp M X` is symmetric whenever `M` is symmetric. -/
theorem isSymm_stiefelMultiplierOp {M : Matrix n n ℝ} (hM : M.IsSymm) (X : Matrix n p ℝ) :
    (stiefelMultiplierOp M X).IsSymm := by rw [IsSymm, stiefelMultiplierOp_transpose, hM.eq]

/-- On the Stiefel manifold, $\Lambda(M, X) X = -P_X^\perp (M X)$. -/
theorem stiefelMultiplierOp_mul_self [DecidableEq p] (M : Matrix n n ℝ) {X : Matrix n p ℝ}
    (hX : X ∈ stiefelMatrixSet n p) :
    stiefelMultiplierOp M X * X = -orthonormalComplProjMat X * (M * X) := by
  rw [stiefelMultiplierOp_eq_proj, Matrix.sub_mul, Matrix.mul_assoc (-(orthonormalProjMat X) * M),
    orthonormalComplProjMat_mul_stiefel hX, Matrix.mul_zero, zero_sub,
    Matrix.mul_assoc (orthonormalComplProjMat X * M), orthonormalProjMat_mul_stiefel hX,
    Matrix.neg_mul, Matrix.mul_assoc]

/-- Adding $\Lambda(M, X)$ block-diagonalizes $M$ with respect to $(P_X, P_X^\perp)$:
$M + \Lambda(M, X) = P_X M P_X + P_X^\perp M P_X^\perp$. -/
theorem add_stiefelMultiplierOp_eq_diag_blocks (M : Matrix n n ℝ) (X : Matrix n p ℝ) :
    M + stiefelMultiplierOp M X =
      orthonormalProjMat X * M * orthonormalProjMat X +
        orthonormalComplProjMat X * M * orthonormalComplProjMat X := by
  have h1 : M = (orthonormalProjMat X + orthonormalComplProjMat X) * M *
      (orthonormalProjMat X + orthonormalComplProjMat X) := by
    rw [orthonormalProjMat_add_compl, Matrix.one_mul, Matrix.mul_one]
  conv_lhs => enter [1]; rw [h1]
  rw [stiefelMultiplierOp_eq_proj]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.neg_mul]; abel

/-- The Stiefel multiplier operator has rank at most $2 |p|$. -/
theorem rank_stiefelMultiplierOp_le (M : Matrix n n ℝ) (X : Matrix n p ℝ) :
    (stiefelMultiplierOp M X).rank ≤ 2 * Fintype.card p := by
  have hsplit : stiefelMultiplierOp M X =
      X * (-(Xᵀ * M * orthonormalComplProjMat X)) +
        (-(orthonormalComplProjMat X * M * X)) * Xᵀ := by
    rw [stiefelMultiplierOp_eq_proj, orthonormalProjMat_def]
    simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc, sub_eq_add_neg]
  rw [hsplit]
  have h1 := (rank_mul_le_left X (-(Xᵀ * M * orthonormalComplProjMat X))).trans
    (rank_le_card_width X)
  have h2 := (rank_mul_le_right (-(orthonormalComplProjMat X * M * X)) Xᵀ).trans
    (rank_le_card_height Xᵀ)
  exact (rank_add_le _ _).trans (by omega)

/-- Exact Pythagorean Frobenius decomposition
$\|M\|_{\mathrm{F}}^2 = \|M + \Lambda(M, X)\|_{\mathrm{F}}^2 + \|\Lambda(M, X)\|_{\mathrm{F}}^2$
for $X \in \mathcal{S}_{n, p}$. -/
theorem frobenius_norm_sq_eq_add_stiefelMultiplierOp [DecidableEq p] (M : Matrix n n ℝ)
    {X : Matrix n p ℝ} (hX : X ∈ stiefelMatrixSet n p) :
    ‖M‖ ^ 2 = ‖M + stiefelMultiplierOp M X‖ ^ 2 + ‖stiefelMultiplierOp M X‖ ^ 2 := by
  let D := M + stiefelMultiplierOp M X; let O := stiefelMultiplierOp M X
  let P := orthonormalProjMat X; let Q := orthonormalComplProjMat X
  have horth : ⟪D, O⟫_ℝ = 0 := by
    rw [frobenius_real_inner_eq_trace_transpose_mul]
    have hD : Dᵀ = P * Mᵀ * P + Q * Mᵀ * Q := by
      simp only [D, P, Q, add_stiefelMultiplierOp_eq_diag_blocks, transpose_add, transpose_mul,
        orthonormalProjMat_transpose, orthonormalComplProjMat_transpose, Matrix.mul_assoc]
    have hprod : Dᵀ * O = -(P * Mᵀ * P * M * Q) - Q * Mᵀ * Q * M * P := by
      rw [hD, show O = -(P) * M * Q - Q * M * P from stiefelMultiplierOp_eq_proj M X]
      simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc P Q, orthonormalProjMat_mul_compl hX, Matrix.zero_mul,
        Matrix.mul_zero, Matrix.mul_zero, ← Matrix.mul_assoc Q P,
        orthonormalComplProjMat_mul_proj hX, Matrix.zero_mul, Matrix.mul_zero, Matrix.mul_zero,
        ← Matrix.mul_assoc P P, orthonormalProjMat_mul_self hX,
        ← Matrix.mul_assoc Q Q, orthonormalComplProjMat_mul_self hX]
      abel
    have ht1 : (P * Mᵀ * P * M * Q).trace = 0 := by
      rw [trace_mul_comm _ Q]; simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Q P, orthonormalComplProjMat_mul_proj hX, Matrix.zero_mul, trace_zero]
    have ht2 : (Q * Mᵀ * Q * M * P).trace = 0 := by
      rw [trace_mul_comm _ P]; simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc P Q, orthonormalProjMat_mul_compl hX, Matrix.zero_mul, trace_zero]
    rw [hprod, trace_sub, trace_neg, ht1, ht2]; ring
  conv_lhs => rw [show M = D - O by simp [D, O]]
  rw [norm_sub_sq_real, horth]; ring

/-- Sharp Frobenius contraction bound $\|\Lambda(M, X)\|_{\mathrm{F}} \le \|M\|_{\mathrm{F}}$
for $X \in \mathcal{S}_{n, p}$. -/
theorem frobenius_norm_stiefelMultiplierOp_le [DecidableEq p] (M : Matrix n n ℝ)
    {X : Matrix n p ℝ} (hX : X ∈ stiefelMatrixSet n p) : ‖stiefelMultiplierOp M X‖ ≤ ‖M‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [frobenius_norm_sq_eq_add_stiefelMultiplierOp M hX]
  linarith [sq_nonneg ‖M + stiefelMultiplierOp M X‖]

/-- Sharp spectral contraction bound $\|\Lambda(M, X)\|_{2 \to 2} \le \|M\|_{2 \to 2}$
for $X \in \mathcal{S}_{n, p}$. -/
theorem spectralNorm_stiefelMultiplierOp_le [DecidableEq p] (M : Matrix n n ℝ)
    {X : Matrix n p ℝ} (hX : X ∈ stiefelMatrixSet n p) :
    spectralNorm (stiefelMultiplierOp M X) ≤ spectralNorm M := by
  refine (spectralNorm_le_iff (spectralNorm_nonneg M)).mpr fun v ↦ ?_
  let P := orthonormalProjMat X; let Q := orthonormalComplProjMat X
  have horth_vec : ∀ a b : EuclideanSpace ℝ n,
      ⟪P.toEuclideanLin a, Q.toEuclideanLin b⟫_ℝ = 0 := fun a b ↦ by
    rw [inner_toEuclideanLin_left, orthonormalProjMat_transpose, ← mul_toEuclideanLin_apply,
      orthonormalProjMat_mul_compl hX, map_zero, LinearMap.zero_apply, inner_zero_right]
  let v₁ := P.toEuclideanLin v; let v₂ := Q.toEuclideanLin v
  have hv_sq : ‖v₁‖ ^ 2 + ‖v₂‖ ^ 2 = ‖v‖ ^ 2 := by
    have hv_sum : v₁ + v₂ = v := by
      have h1 : (P + Q).toEuclideanLin v = v := by
        rw [orthonormalProjMat_add_compl]; ext i; exact congrFun (Matrix.one_mulVec v.ofLp) i
      simpa only [v₁, v₂, map_add, LinearMap.add_apply] using h1
    rw [← hv_sum, norm_add_sq_real, horth_vec v v]; ring
  have happly : (stiefelMultiplierOp M X).toEuclideanLin v =
      -(P.toEuclideanLin (M.toEuclideanLin v₂)) + -(Q.toEuclideanLin (M.toEuclideanLin v₁)) := by
    rw [stiefelMultiplierOp_eq_proj, map_sub, LinearMap.sub_apply,
      show -(P) * M * Q = -(P * M * Q) by simp, map_neg, LinearMap.neg_apply,
      mul_toEuclideanLin_apply, mul_toEuclideanLin_apply, mul_toEuclideanLin_apply,
      mul_toEuclideanLin_apply, sub_eq_add_neg]
  have h1 : ‖P.toEuclideanLin (M.toEuclideanLin v₂)‖ ≤ spectralNorm M * ‖v₂‖ :=
    (norm_toEuclideanLin_le_spectralNorm P _).trans <|
      (mul_le_mul_of_nonneg_right (spectralNorm_orthonormalProjMat_le_one hX) (norm_nonneg _)).trans
        (by rw [one_mul]; exact norm_toEuclideanLin_le_spectralNorm M v₂)
  have h2 : ‖Q.toEuclideanLin (M.toEuclideanLin v₁)‖ ≤ spectralNorm M * ‖v₁‖ :=
    (norm_toEuclideanLin_le_spectralNorm Q _).trans <|
      (mul_le_mul_of_nonneg_right (spectralNorm_orthonormalComplProjMat_le_one hX)
        (norm_nonneg _)).trans (by rw [one_mul]; exact norm_toEuclideanLin_le_spectralNorm M v₁)
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (spectralNorm_nonneg M) (norm_nonneg v))).mp ?_
  rw [happly, norm_add_sq_real, norm_neg, norm_neg, inner_neg_left, inner_neg_right, neg_neg,
    horth_vec, mul_zero, add_zero]
  have hp1 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  have hp2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
  have hsum : (spectralNorm M * ‖v₂‖) ^ 2 + (spectralNorm M * ‖v₁‖) ^ 2 =
      (spectralNorm M * ‖v‖) ^ 2 := by
    calc (spectralNorm M * ‖v₂‖) ^ 2 + (spectralNorm M * ‖v₁‖) ^ 2
        = spectralNorm M ^ 2 * (‖v₁‖ ^ 2 + ‖v₂‖ ^ 2) := by ring
      _ = (spectralNorm M * ‖v‖) ^ 2 := by rw [hv_sq]; ring
  linarith

/-- Exact algebraic difference factorization for `Matrix.stiefelMultiplierOp`, valid for all
$M \in \mathbb{R}^{n \times n}$ and $X, Y \in \mathbb{R}^{n \times p}$:
$$\Lambda(M, X) - \Lambda(M, Y) =
  -\bigl((P_X - P_Y) M (I_n - P_X - P_Y) + (I_n - P_X - P_Y) M (P_X - P_Y)\bigr).$$ -/
theorem stiefelMultiplierOp_sub_eq (M : Matrix n n ℝ) (X Y : Matrix n p ℝ) :
    stiefelMultiplierOp M X - stiefelMultiplierOp M Y =
      -(grassmannProjDiff X Y * M * (1 - orthonormalProjMat X - orthonormalProjMat Y) +
        (1 - orthonormalProjMat X - orthonormalProjMat Y) * M * grassmannProjDiff X Y) := by
  simp only [stiefelMultiplierOp_eq_proj, orthonormalComplProjMat_eq_one_sub,
    grassmannProjDiff_eq_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
    Matrix.neg_mul]
  abel

/-- For any two Stiefel matrices $X, Y \in \mathcal{S}_{n, p}$, the symmetric operator
$I_n - P_X - P_Y$ has spectral norm at most $1$. -/
theorem spectralNorm_one_sub_orthonormalProjMat_sub_le_one [DecidableEq p] {X Y : Matrix n p ℝ}
    (hX : X ∈ stiefelMatrixSet n p) (hY : Y ∈ stiefelMatrixSet n p) :
    spectralNorm (1 - orthonormalProjMat X - orthonormalProjMat Y) ≤ 1 := by
  let B : Matrix n n ℝ := 1 - orthonormalProjMat X - orthonormalProjMat Y
  have hB : B.IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]; simp [B, transpose_sub]
  rw [show spectralNorm B = ‖hB.eigenvalues‖ by
    simpa only [spectralNorm_eq_l2OpNorm] using hB.l2_opNorm_eq_norm_eigenvalues]
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_
  let v : EuclideanSpace ℝ n := hB.eigenvectorBasis i
  have hv : ‖v‖ = 1 := hB.eigenvectorBasis.norm_eq_one i
  have heig : hB.eigenvalues i = ⟪v, B.toEuclideanLin v⟫_ℝ := by
    have h1 := hB.eigenvalues_eq i; rw [RCLike.re_to_real] at h1
    simpa only [v, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct, Pi.star_apply,
      star_trivial, toEuclideanLin, toLpLin_apply, mul_comm] using h1
  have hquad : ⟪v, B.toEuclideanLin v⟫_ℝ =
      ‖v‖ ^ 2 - ‖Xᵀ.toEuclideanLin v‖ ^ 2 - ‖Yᵀ.toEuclideanLin v‖ ^ 2 := by
    have hP : ∀ Z : Matrix n p ℝ,
        ⟪v, (orthonormalProjMat Z).toEuclideanLin v⟫_ℝ = ‖Zᵀ.toEuclideanLin v‖ ^ 2 := fun Z ↦ by
      rw [orthonormalProjMat_def, mul_toEuclideanLin_apply, real_inner_comm,
        inner_toEuclideanLin_left, real_inner_self_eq_norm_sq]
    have h1v : (1 : Matrix n n ℝ).toEuclideanLin v = v := by
      ext j; exact congrFun (Matrix.one_mulVec v.ofLp) j
    simp only [B, map_sub, LinearMap.sub_apply, h1v, inner_sub_right,
      real_inner_self_eq_norm_sq, hP]
  have hle : ∀ {Z : Matrix n p ℝ}, Z ∈ stiefelMatrixSet n p → ‖Zᵀ.toEuclideanLin v‖ ^ 2 ≤ 1 :=
    fun {Z} hZ ↦ by
      have h1 : ‖Zᵀ.toEuclideanLin v‖ ≤ 1 := (norm_toEuclideanLin_le_spectralNorm Zᵀ v).trans (by
        rw [spectralNorm_transpose, hv, mul_one]; exact hZ.spectralNorm_le_one)
      nlinarith [norm_nonneg (Zᵀ.toEuclideanLin v)]
  rw [Real.norm_eq_abs, heig, hquad, hv, one_pow, abs_le]
  constructor <;> nlinarith [hle hX, hle hY, sq_nonneg ‖Xᵀ.toEuclideanLin v‖,
    sq_nonneg ‖Yᵀ.toEuclideanLin v‖]

/-- **Sharp Grassmann Lipschitz bound for `Matrix.stiefelMultiplierOp`**: for any
$M \in \mathbb{R}^{n \times n}$ and any Stiefel pair $X, Y \in \mathcal{S}_{n, p}$,
$$\|\Lambda(M, X) - \Lambda(M, Y)\|_{\mathrm{F}} \le
  2 \|M\|_{2 \to 2}\, \|X X^\top - Y Y^\top\|_{\mathrm{F}}.$$ -/
theorem norm_stiefelMultiplierOp_sub_le [DecidableEq p] (M : Matrix n n ℝ) {X Y : Matrix n p ℝ}
    (hX : X ∈ stiefelMatrixSet n p) (hY : Y ∈ stiefelMatrixSet n p) :
    ‖stiefelMultiplierOp M X - stiefelMultiplierOp M Y‖ ≤
      2 * spectralNorm M * grassmannChordalDist X Y := by
  let S := (1 : Matrix n n ℝ) - orthonormalProjMat X - orthonormalProjMat Y
  have hS : spectralNorm S ≤ 1 := spectralNorm_one_sub_orthonormalProjMat_sub_le_one hX hY
  have hMS : spectralNorm (M * S) ≤ spectralNorm M :=
    (spectralNorm_mul_le M S).trans <| by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hS (spectralNorm_nonneg M)
  have hSM : spectralNorm (S * M) ≤ spectralNorm M :=
    (spectralNorm_mul_le S M).trans <| by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hS (spectralNorm_nonneg M)
  have h1 : ‖grassmannProjDiff X Y * M * S‖ ≤ spectralNorm M * grassmannChordalDist X Y := by
    rw [Matrix.mul_assoc]
    exact (frobenius_norm_mul_le_mul_spectralNorm _ _).trans <|
      (mul_le_mul_of_nonneg_left hMS (grassmannChordalDist_nonneg X Y)).trans_eq (mul_comm _ _)
  have h2 : ‖S * M * grassmannProjDiff X Y‖ ≤ spectralNorm M * grassmannChordalDist X Y :=
    (frobenius_norm_mul_le_spectralNorm_mul _ _).trans
      (mul_le_mul_of_nonneg_right hSM (grassmannChordalDist_nonneg X Y))
  rw [stiefelMultiplierOp_sub_eq M X Y, norm_neg]
  linarith [norm_add_le (grassmannProjDiff X Y * M * S) (S * M * grassmannProjDiff X Y)]

end StiefelMultiplier

/-! ### 5. Non-Vacuity and Sharpness Witnesses on `Fin 2 × Fin 1` -/

section Witnesses

private def basisColZero : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ if i = 0 then 1 else 0

private def basisColOne : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ if i = 0 then 0 else 1

private lemma basisColZero_mem_stiefel : basisColZero ∈ stiefelMatrixSet (Fin 2) (Fin 1) := by
  rw [mem_stiefelMatrixSet_iff, isOrthonormalCols_iff]
  ext i j; fin_cases i; fin_cases j; simp [basisColZero, Matrix.mul_apply]

private lemma basisColOne_mem_stiefel : basisColOne ∈ stiefelMatrixSet (Fin 2) (Fin 1) := by
  rw [mem_stiefelMatrixSet_iff, isOrthonormalCols_iff]
  ext i j; fin_cases i; fin_cases j; simp [basisColOne, Matrix.mul_apply]

/-- Positive Grassmann-distance witness on `Fin 2 × Fin 1`: the two coordinate basis vectors lie in
`stiefelMatrixSet (Fin 2) (Fin 1)` with `grassmannChordalDistSq X Y = 2` and positive distance. -/
theorem exists_grassmannChordalDist_pos_fin_two :
    ∃ X Y : Matrix (Fin 2) (Fin 1) ℝ,
      X ∈ stiefelMatrixSet (Fin 2) (Fin 1) ∧ Y ∈ stiefelMatrixSet (Fin 2) (Fin 1) ∧
        grassmannChordalDistSq X Y = 2 ∧ 0 < grassmannChordalDist X Y := by
  have hzero : basisColZeroᵀ * basisColOne = 0 := by
    ext i j; fin_cases i; fin_cases j
    simp [basisColZero, basisColOne, Matrix.mul_apply, Fin.sum_univ_two]
  have hsq : grassmannChordalDistSq basisColZero basisColOne = 2 := by
    rw [grassmannChordalDistSq_eq_two_mul_card_sub basisColZero_mem_stiefel basisColOne_mem_stiefel,
      hzero, norm_zero]; norm_num
  refine ⟨basisColZero, basisColOne, basisColZero_mem_stiefel, basisColOne_mem_stiefel, hsq, ?_⟩
  rw [grassmannChordalDist_eq_sqrt, hsq]; positivity

/-- Positive and negative Rayleigh–Stiefel maximization witnesses on `Fin 2 × Fin 1` for the
symmetric diagonal matrix $\mathrm{diag}(2, 1)$. -/
theorem exists_isRayleighStiefelMax_and_not_fin_two :
    ∃ (H : Matrix (Fin 2) (Fin 2) ℝ) (X Y : Matrix (Fin 2) (Fin 1) ℝ),
      H.IsSymm ∧ Y ∈ stiefelMatrixSet (Fin 2) (Fin 1) ∧
        IsRayleighStiefelMax H X ∧ ¬ IsRayleighStiefelMax H Y := by
  let H : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = j then (if i = 0 then 2 else 1) else 0
  have hH_symm : H.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [H]
  have htrX : (basisColZeroᵀ * H * basisColZero).trace = 2 := by
    simp [H, basisColZero, Matrix.trace, Matrix.mul_apply]
  have htrY : (basisColOneᵀ * H * basisColOne).trace = 1 := by
    simp [H, basisColOne, Matrix.trace, Matrix.mul_apply]
  have hmaxX : IsRayleighStiefelMax H basisColZero := by
    refine ⟨basisColZero_mem_stiefel, fun U hU ↦ ?_⟩
    have hunit : U 0 0 ^ 2 + U 1 0 ^ 2 = 1 := by
      have h00 := congr_fun (congr_fun (isOrthonormalCols_iff.mp hU) 0) 0
      simpa [Matrix.mul_apply, Fin.sum_univ_two, sq] using h00
    have htrU : (Uᵀ * H * U).trace = 2 * U 0 0 ^ 2 + U 1 0 ^ 2 := by
      have h00 : H 0 0 = 2 := by simp [H]
      have h01 : H 0 1 = 0 := by simp [H]
      have h10 : H 1 0 = 0 := by simp [H]
      have h11 : H 1 1 = 1 := by simp [H]
      simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_one, Matrix.mul_apply,
        Matrix.transpose_apply, Fin.sum_univ_two, Fin.isValue, h00, h01, h10, h11]
      ring
    change (Uᵀ * H * U).trace ≤ (basisColZeroᵀ * H * basisColZero).trace
    rw [htrU, htrX]; nlinarith [sq_nonneg (U 1 0)]
  have hnotY : ¬ IsRayleighStiefelMax H basisColOne := fun hY ↦ by
    linarith [hY.trace_le basisColZero_mem_stiefel]
  exact ⟨H, basisColZero, basisColOne, hH_symm, basisColOne_mem_stiefel, hmaxX, hnotY⟩

/-- Non-vanishing witness for `Matrix.stiefelMultiplierOp` on `Fin 2 × Fin 1`: for the swap matrix
$M = \bigl(\begin{smallmatrix} 0 & 1 \\ 1 & 0 \end{smallmatrix}\bigr)$ and $X = e_1$,
$\Lambda(M, X) = -M \ne 0$. -/
theorem exists_stiefelMultiplierOp_ne_zero_fin_two :
    ∃ (M : Matrix (Fin 2) (Fin 2) ℝ) (X : Matrix (Fin 2) (Fin 1) ℝ),
      M.IsSymm ∧ X ∈ stiefelMatrixSet (Fin 2) (Fin 1) ∧ stiefelMultiplierOp M X ≠ 0 := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 0 else 1
  have hM_symm : M.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [M]
  refine ⟨M, basisColZero, hM_symm, basisColZero_mem_stiefel, fun hzero ↦ ?_⟩
  have h01 := congr_fun (congr_fun hzero 0) 1
  simp [stiefelMultiplierOp_def, M, basisColZero, Matrix.mul_apply, Fin.sum_univ_two] at h01

end Witnesses

end Matrix
