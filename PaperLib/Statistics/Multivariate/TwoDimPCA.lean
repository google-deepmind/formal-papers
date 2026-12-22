/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.CalculusOfVariations.RankOneConvex
public import PaperLib.Probability.RandomMatrix.RandomRoundingNet
public import PaperLib.Statistics.Clustering.Standardization
public import PaperLib.Statistics.Whitening.PCAOptimality

import TauCeti.Analysis.Matrix.OrthogonalRows

/-!
# Rectangular PCA and Two-Directional Two-Dimensional PCA (`(2D)²PCA`)

Foundational theory for rectangular Principal Component Analysis (PCA) via Ky Fan prefix-sum
majorization and two-directional two-dimensional PCA (`(2D)²PCA`, Zhang–Zhou 2005) for finite
families of real matrices inside `namespace PaperLib.Matrix`:

1. **Orthonormal $k$-frames and Frobenius projection calculus**: reuses
   `Matrix.IsOrthonormalFrame` from `PaperLib.Probability.RandomMatrix.RandomRoundingNet` and
   `Matrix.frobInner` from `PaperLib.Analysis.CalculusOfVariations.RankOneConvex`, establishing
   column-orthonormality equivalences, leading orthogonal spectral frames
   `PaperLib.Matrix.topEigFrame`, trace formulas
   `frobInner A A = (Aᵀ * A).trace = (A * Aᵀ).trace`, exact left/right/bilateral Pythagorean
   residual identities, and Frobenius contraction bounds under orthonormal frames.
2. **Rectangular Ky Fan PCA variance optimality**: defines column centering
   `PaperLib.Matrix.centerCols` (reusing `ProbabilityTheory.centerVec`) and sample scatter
   `PaperLib.Matrix.sampleScatterMatrix`, proves that
   `PaperLib.Matrix.IsSortedEigenDecomp.trace_frame_le_sum_top_eigenvalues` bounds
   `(Vᵀ * S * V).trace` by the sum of the top `k` eigenvalues with equality at
   `PaperLib.Matrix.topEigFrame U hk`, and derives the guarded
   `PaperLib.Matrix.explainedVarianceRatio` API.
3. **Two-directional 2D PCA (`(2D)²PCA`)**: defines `PaperLib.Matrix.meanMatrix`,
   `PaperLib.Matrix.centeredMatrices`, `PaperLib.Matrix.colScatter`, `PaperLib.Matrix.rowScatter`,
   block stackings `PaperLib.Matrix.blockStackRows` and `PaperLib.Matrix.blockStackCols`, bilinear
   projection `PaperLib.Matrix.twoDimPCAProj`, combined Ky Fan upper bounds, exact bilinear
   reconstruction, and the vectorization linear isometry equivalence
   `PaperLib.Matrix.matrixToEuclideanVec`.
4. **Concrete `[Nontrivial]` separation**: an asymmetric rank-1 `Fin 2 × Fin 2` separation theorem
   where `colScatter` selects $e_0$ on the left and `rowScatter` selects $e_1$ on the right while
   swapping annihilates the projection, alongside private non-degenerate rectangular PCA and
   `(2D)²PCA` variance witnesses.

## Main declarations

- `PaperLib.Matrix.isOrthonormalFrame_iff_orthonormal_cols`, `PaperLib.Matrix.topEigFrame`,
  `PaperLib.Matrix.isOrthonormalFrame_topEigFrame`,
  `PaperLib.Matrix.frobInner_self_eq_trace_transpose_mul`,
  `PaperLib.Matrix.frobInner_self_eq_trace_mul_transpose`,
  `PaperLib.Matrix.frobInner_self_eq_add_sub_mul_transpose_of_isOrthonormalFrame`,
  `PaperLib.Matrix.frobInner_self_eq_add_sub_transpose_mul_of_isOrthonormalFrame`,
  `PaperLib.Matrix.frobInner_bilateral_le_right_of_isOrthonormalFrame`,
  `PaperLib.Matrix.frobInner_bilateral_le_left_of_isOrthonormalFrame`: orthonormal frames, spectral
  frame extraction, Frobenius trace identities, Pythagorean decomposition, and frame contractions.
- `PaperLib.Matrix.centerCols`, `PaperLib.Matrix.sampleScatterMatrix`,
  `PaperLib.Matrix.isHermitian_sampleScatterMatrix`,
  `PaperLib.Matrix.posSemidef_sampleScatterMatrix`,
  `PaperLib.Matrix.IsSortedEigenDecomp.trace_frame_le_sum_top_eigenvalues`,
  `PaperLib.Matrix.IsSortedEigenDecomp.trace_topEigFrame_eq_sum_top_eigenvalues`,
  `PaperLib.Matrix.explainedVarianceRatio`,
  `PaperLib.Matrix.IsSortedEigenDecomp.explainedVarianceRatio_mem_Icc`,
  `PaperLib.Matrix.IsSortedEigenDecomp.explainedVarianceRatio_monotone`,
  `PaperLib.Matrix.IsSortedEigenDecomp.explainedVarianceRatio_self`: column centering, scatter
  matrix, rectangular Ky Fan optimality, and explained variance ratio.
- `PaperLib.Matrix.meanMatrix`, `PaperLib.Matrix.centeredMatrices`, `PaperLib.Matrix.colScatter`,
  `PaperLib.Matrix.rowScatter`, `PaperLib.Matrix.blockStackRows`, `PaperLib.Matrix.blockStackCols`,
  `PaperLib.Matrix.transpose_blockStackRows_mul_self`,
  `PaperLib.Matrix.transpose_blockStackCols_mul_self`, `PaperLib.Matrix.twoDimPCAProj`,
  `PaperLib.Matrix.sum_frobInner_twoDimPCAProj_le_trace_colScatter`,
  `PaperLib.Matrix.sum_frobInner_twoDimPCAProj_le_trace_rowScatter`,
  `PaperLib.Matrix.sum_frobInner_twoDimPCAProj_le_sum_top_eigenvalues`,
  `PaperLib.Matrix.twoDimPCAProj_reconstruct`, `PaperLib.Matrix.matrixToEuclideanVec`,
  `PaperLib.Matrix.norm_matrixToEuclideanVec_sq`: `(2D)²PCA` scatter matrices, block stackings,
  projected scatter bounds, Ky Fan optimality, reconstruction, and vectorization isometry.
- `PaperLib.Matrix.exists_nontrivial_twoDimPCA_asymmetric_rankOne_separation`: asymmetric rank-1
  `Fin 2 × Fin 2` separation theorem.

## References

* Evans Kiptoo Korir, Zsolt Vizi, *Clusters of African countries based on the social contacts
  and associated socioeconomic indicators relevant to the spread of the epidemic*,
  arXiv:2303.17332 (2023) (source licensed under CC BY 4.0).
-/

public section

open scoped Matrix MatrixOrder

namespace PaperLib.Matrix

open _root_.Matrix

/-! ### 1. Orthonormal $k$-frames and Frobenius projection calculus -/

section OrthonormalFramesAndFrobenius

/-- Column-orthonormality characterization of `Matrix.IsOrthonormalFrame` on
`Matrix (Fin m) (Fin k) ℝ` in `EuclideanSpace ℝ (Fin m)`. -/
theorem isOrthonormalFrame_iff_orthonormal_cols {m k : ℕ} {U : Matrix (Fin m) (Fin k) ℝ} :
    U.IsOrthonormalFrame ↔
      Orthonormal ℝ (fun j : Fin k ↦ (WithLp.toLp 2 fun i : Fin m ↦ U i j :
        EuclideanSpace ℝ (Fin m))) :=
  isOrthonormalFrame_iff_orthonormal_col

/-- Leading `k`-column submatrix extracted from a `p × p` matrix `U` for `k ≤ p`. -/
@[expose] def topEigFrame {p k : ℕ} (U : Matrix (Fin p) (Fin p) ℝ) (hk : k ≤ p) :
    Matrix (Fin p) (Fin k) ℝ :=
  Matrix.of fun i j ↦ U i ⟨j.val, lt_of_lt_of_le j.isLt hk⟩

/-- Definitional expansion of `Matrix.topEigFrame`. -/
theorem topEigFrame_def {p k : ℕ} (U : Matrix (Fin p) (Fin p) ℝ) (hk : k ≤ p) :
    topEigFrame U hk = Matrix.of fun i j ↦ U i ⟨j.val, lt_of_lt_of_le j.isLt hk⟩ :=
  rfl

/-- Entrywise evaluation of `Matrix.topEigFrame`. -/
@[simp, grind =]
theorem topEigFrame_apply {p k : ℕ} (U : Matrix (Fin p) (Fin p) ℝ) (hk : k ≤ p)
    (i : Fin p) (j : Fin k) :
    topEigFrame U hk i j = U i ⟨j.val, lt_of_lt_of_le j.isLt hk⟩ :=
  rfl

/-- At `k = p`, `Matrix.topEigFrame U le_rfl` equals `U`. -/
@[simp, grind =]
theorem topEigFrame_self {p : ℕ} (U : Matrix (Fin p) (Fin p) ℝ) :
    topEigFrame U le_rfl = U := by
  ext i j
  rfl

/-- The leading `k` columns of any orthogonal matrix `U ∈ orthogonalGroup (Fin p) ℝ` form an
orthonormal frame. -/
theorem isOrthonormalFrame_topEigFrame {p k : ℕ} {U : Matrix (Fin p) (Fin p) ℝ}
    (hU : U ∈ orthogonalGroup (Fin p) ℝ) (hk : k ≤ p) :
    (topEigFrame U hk).IsOrthonormalFrame := by
  rw [isOrthonormalFrame_iff]
  have hUtU : Uᵀ * U = 1 := by rwa [mem_orthogonalGroup_iff'] at hU
  ext a b
  have hentry := congrArg
    (fun M : Matrix (Fin p) (Fin p) ℝ ↦
      M ⟨a.val, lt_of_lt_of_le a.isLt hk⟩ ⟨b.val, lt_of_lt_of_le b.isLt hk⟩)
    hUtU
  simpa [Matrix.mul_apply, transpose_apply, topEigFrame_apply, Matrix.one_apply, Fin.ext_iff]
    using hentry

section FrobeniusTraceAndContractions

variable {m n d₁ d₂ : Type*} [Fintype m] [Fintype n]

/-- Bilinear trace formula `frobInner A B = (Aᵀ * B).trace`. -/
theorem frobInner_eq_trace_transpose_mul (A B : Matrix m n ℝ) :
    frobInner A B = (Aᵀ * B).trace := by
  rw [frobInner_eq_sum, Finset.sum_comm]
  simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]

/-- Self Frobenius inner product as the trace of the column Gram matrix `Aᵀ * A`. -/
theorem frobInner_self_eq_trace_transpose_mul (A : Matrix m n ℝ) :
    frobInner A A = (Aᵀ * A).trace :=
  frobInner_eq_trace_transpose_mul A A

/-- Self Frobenius inner product as the trace of the row Gram matrix `A * Aᵀ`. -/
theorem frobInner_self_eq_trace_mul_transpose (A : Matrix m n ℝ) :
    frobInner A A = (A * Aᵀ).trace :=
  frobInner_def A A

/-- Left-multiplication adjointness for `Matrix.frobInner`:
`frobInner (P * A) B = frobInner A (Pᵀ * B)`. -/
theorem frobInner_mul_left [Fintype d₁] (P : Matrix d₁ m ℝ) (A : Matrix m n ℝ)
    (B : Matrix d₁ n ℝ) :
    frobInner (P * A) B = frobInner A (Pᵀ * B) := by
  rw [frobInner_eq_trace_transpose_mul, frobInner_eq_trace_transpose_mul, transpose_mul,
    Matrix.mul_assoc]

/-- Right-multiplication adjointness for `Matrix.frobInner`:
`frobInner (A * Q) B = frobInner A (B * Qᵀ)`. -/
theorem frobInner_mul_right [Fintype d₂] (A : Matrix m d₂ ℝ) (Q : Matrix d₂ n ℝ)
    (B : Matrix m n ℝ) :
    frobInner (A * Q) B = frobInner A (B * Qᵀ) := by
  rw [frobInner_def, frobInner_def, Matrix.mul_assoc A Q Bᵀ]
  congr 2
  rw [transpose_mul, transpose_transpose]

/-- Frobenius norm preservation under right multiplication by `Yᵀ` for an orthonormal frame
`Y`. -/
theorem frobInner_mul_transpose_self [Fintype d₂] [DecidableEq d₂]
    (C : Matrix m d₂ ℝ) {Y : Matrix n d₂ ℝ} (hY : Y.IsOrthonormalFrame) :
    frobInner (C * Yᵀ) (C * Yᵀ) = frobInner C C := by
  rw [frobInner_def, transpose_mul, Matrix.mul_assoc C Yᵀ, ← Matrix.mul_assoc (Yᵀ) (Yᵀ)ᵀ,
    transpose_transpose, hY.transpose_mul_self, Matrix.one_mul, ← frobInner_def]

/-- Frobenius norm preservation under left multiplication by `Z` for an orthonormal frame `Z`. -/
theorem frobInner_self_mul_left [Fintype d₁] [DecidableEq d₁]
    (C : Matrix d₁ n ℝ) {Z : Matrix m d₁ ℝ} (hZ : Z.IsOrthonormalFrame) :
    frobInner (Z * C) (Z * C) = frobInner C C := by
  rw [frobInner_eq_trace_transpose_mul, transpose_mul, Matrix.mul_assoc Cᵀ Zᵀ,
    ← Matrix.mul_assoc Zᵀ Z C, hZ.transpose_mul_self, Matrix.one_mul,
    ← frobInner_eq_trace_transpose_mul]

/-- Frobenius norm preservation when projecting on the right by `Y * Yᵀ` for an orthonormal frame
`Y`. -/
theorem frobInner_mul_transpose_mul_self_eq_frobInner [Fintype d₂] [DecidableEq d₂]
    (A : Matrix m n ℝ) {Y : Matrix n d₂ ℝ} (hY : Y.IsOrthonormalFrame) :
    frobInner (A * Y * Yᵀ) (A * Y * Yᵀ) = frobInner (A * Y) (A * Y) :=
  frobInner_mul_transpose_self (A * Y) hY

/-- Frobenius orthogonality between the right-projected matrix `A * Y * Yᵀ` and its residual
`A - A * Y * Yᵀ` when `Y` is an orthonormal frame. -/
theorem frobInner_mul_transpose_sub_eq_zero [Fintype d₂] [DecidableEq d₂]
    (A : Matrix m n ℝ) {Y : Matrix n d₂ ℝ} (hY : Y.IsOrthonormalFrame) :
    frobInner (A * Y * Yᵀ) (A - A * Y * Yᵀ) = 0 := by
  rw [frobInner_mul_right, transpose_transpose, Matrix.sub_mul, Matrix.mul_assoc (A * Y) Yᵀ Y,
    hY.transpose_mul_self, Matrix.mul_one, sub_self, frobInner_zero_right]

/-- Exact right-sided Pythagorean residual identity: for any orthonormal frame `Y`,
`frobInner A A = frobInner (A * Y) (A * Y) + frobInner (A - A * Y * Yᵀ) (A - A * Y * Yᵀ)`. -/
theorem frobInner_self_eq_add_sub_mul_transpose_of_isOrthonormalFrame [Fintype d₂]
    [DecidableEq d₂] (A : Matrix m n ℝ) {Y : Matrix n d₂ ℝ} (hY : Y.IsOrthonormalFrame) :
    frobInner A A = frobInner (A * Y) (A * Y) + frobInner (A - A * Y * Yᵀ) (A - A * Y * Yᵀ) := by
  have hsplit : A = A * Y * Yᵀ + (A - A * Y * Yᵀ) := (add_sub_cancel _ _).symm
  conv_lhs => rw [hsplit]
  rw [frobInner_add_self, frobInner_mul_transpose_sub_eq_zero A hY,
    frobInner_mul_transpose_mul_self_eq_frobInner A hY]
  ring

/-- Contraction bound under right multiplication by an orthonormal frame `Y`:
`frobInner (A * Y) (A * Y) ≤ frobInner A A`. -/
theorem frobInner_mul_right_le_of_isOrthonormalFrame [Fintype d₂] [DecidableEq d₂]
    (A : Matrix m n ℝ) {Y : Matrix n d₂ ℝ} (hY : Y.IsOrthonormalFrame) :
    frobInner (A * Y) (A * Y) ≤ frobInner A A := by
  rw [frobInner_self_eq_add_sub_mul_transpose_of_isOrthonormalFrame A hY]
  linarith [frobInner_self_nonneg (A - A * Y * Yᵀ)]

/-- Frobenius norm preservation when projecting on the left by `Z * Zᵀ` for an orthonormal frame
`Z`. -/
theorem frobInner_transpose_mul_self_eq_frobInner [Fintype d₁] [DecidableEq d₁]
    (A : Matrix m n ℝ) {Z : Matrix m d₁ ℝ} (hZ : Z.IsOrthonormalFrame) :
    frobInner (Z * Zᵀ * A) (Z * Zᵀ * A) = frobInner (Zᵀ * A) (Zᵀ * A) := by
  rw [Matrix.mul_assoc Z Zᵀ A]
  exact frobInner_self_mul_left (Zᵀ * A) hZ

/-- Frobenius orthogonality between the left-projected matrix `Z * Zᵀ * A` and its residual
`A - Z * Zᵀ * A` when `Z` is an orthonormal frame. -/
theorem frobInner_transpose_mul_sub_eq_zero [Fintype d₁] [DecidableEq d₁]
    (A : Matrix m n ℝ) {Z : Matrix m d₁ ℝ} (hZ : Z.IsOrthonormalFrame) :
    frobInner (Z * Zᵀ * A) (A - Z * Zᵀ * A) = 0 := by
  rw [Matrix.mul_assoc Z Zᵀ A, frobInner_mul_left, Matrix.mul_sub,
    ← Matrix.mul_assoc Zᵀ Z (Zᵀ * A), hZ.transpose_mul_self, Matrix.one_mul, sub_self,
    frobInner_zero_right]

/-- Exact left-sided Pythagorean residual identity: for any orthonormal frame `Z`,
`frobInner A A = frobInner (Zᵀ * A) (Zᵀ * A) + frobInner (A - Z * Zᵀ * A) (A - Z * Zᵀ * A)`. -/
theorem frobInner_self_eq_add_sub_transpose_mul_of_isOrthonormalFrame [Fintype d₁]
    [DecidableEq d₁] (A : Matrix m n ℝ) {Z : Matrix m d₁ ℝ} (hZ : Z.IsOrthonormalFrame) :
    frobInner A A = frobInner (Zᵀ * A) (Zᵀ * A) + frobInner (A - Z * Zᵀ * A) (A - Z * Zᵀ * A) := by
  have hsplit : A = Z * Zᵀ * A + (A - Z * Zᵀ * A) := (add_sub_cancel _ _).symm
  conv_lhs => rw [hsplit]
  rw [frobInner_add_self, frobInner_transpose_mul_sub_eq_zero A hZ,
    frobInner_transpose_mul_self_eq_frobInner A hZ]
  ring

/-- Contraction bound under left multiplication by `Zᵀ` for an orthonormal frame `Z`:
`frobInner (Zᵀ * A) (Zᵀ * A) ≤ frobInner A A`. -/
theorem frobInner_transpose_mul_left_le_of_isOrthonormalFrame [Fintype d₁] [DecidableEq d₁]
    (A : Matrix m n ℝ) {Z : Matrix m d₁ ℝ} (hZ : Z.IsOrthonormalFrame) :
    frobInner (Zᵀ * A) (Zᵀ * A) ≤ frobInner A A := by
  rw [frobInner_self_eq_add_sub_transpose_mul_of_isOrthonormalFrame A hZ]
  linarith [frobInner_self_nonneg (A - Z * Zᵀ * A)]

/-- Exact bilateral Pythagorean residual identity for orthonormal frames `Z` and `Y`:
`frobInner A A` splits as `frobInner (Zᵀ * A * Y) (Zᵀ * A * Y)` plus the squared Frobenius
residual `frobInner (A - Z * (Zᵀ * A * Y) * Yᵀ) (A - Z * (Zᵀ * A * Y) * Yᵀ)`. -/
theorem frobInner_self_eq_add_sub_bilateral_of_isOrthonormalFrame [Fintype d₁] [DecidableEq d₁]
    [Fintype d₂] [DecidableEq d₂] (A : Matrix m n ℝ) {Z : Matrix m d₁ ℝ}
    (hZ : Z.IsOrthonormalFrame) {Y : Matrix n d₂ ℝ} (hY : Y.IsOrthonormalFrame) :
    frobInner A A =
      frobInner (Zᵀ * A * Y) (Zᵀ * A * Y) +
        frobInner (A - Z * (Zᵀ * A * Y) * Yᵀ) (A - Z * (Zᵀ * A * Y) * Yᵀ) := by
  let P : Matrix m n ℝ := Z * (Zᵀ * A * Y) * Yᵀ
  have hP_norm : frobInner P P = frobInner (Zᵀ * A * Y) (Zᵀ * A * Y) := by
    dsimp only [P]
    rw [frobInner_mul_transpose_self (Z * (Zᵀ * A * Y)) hY,
      frobInner_self_mul_left (Zᵀ * A * Y) hZ]
  have hP_orth : frobInner P (A - P) = 0 := by
    dsimp only [P]
    rw [frobInner_mul_right, transpose_transpose, Matrix.mul_assoc Z (Zᵀ * A * Y),
      frobInner_mul_left, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc Zᵀ A Y]
    have hcancel : Zᵀ * (Z * (Zᵀ * (A * Y) * Yᵀ) * Y) = Zᵀ * (A * Y) := by
      calc Zᵀ * (Z * (Zᵀ * (A * Y) * Yᵀ) * Y)
        _ = (Zᵀ * Z) * (Zᵀ * (A * Y)) * (Yᵀ * Y) := by simp [Matrix.mul_assoc]
        _ = Zᵀ * (A * Y) := by
          rw [hZ.transpose_mul_self, hY.transpose_mul_self, Matrix.one_mul, Matrix.mul_one]
    rw [← Matrix.mul_assoc Zᵀ A Y, Matrix.mul_assoc Zᵀ A Y, hcancel, sub_self,
      frobInner_zero_right]
  have hsplit : A = P + (A - P) := (add_sub_cancel P A).symm
  conv_lhs => rw [hsplit]
  rw [frobInner_add_self, hP_orth, hP_norm]
  ring

/-- Right-chained bilateral contraction under orthonormal frames `Z` and `Y`:
`frobInner (Zᵀ * A * Y) (Zᵀ * A * Y) ≤ frobInner (A * Y) (A * Y) ≤ frobInner A A`. -/
theorem frobInner_bilateral_le_right_of_isOrthonormalFrame [Fintype d₁] [DecidableEq d₁]
    [Fintype d₂] [DecidableEq d₂] (A : Matrix m n ℝ) {Z : Matrix m d₁ ℝ}
    (hZ : Z.IsOrthonormalFrame) {Y : Matrix n d₂ ℝ} (hY : Y.IsOrthonormalFrame) :
    frobInner (Zᵀ * A * Y) (Zᵀ * A * Y) ≤ frobInner (A * Y) (A * Y) ∧
      frobInner (A * Y) (A * Y) ≤ frobInner A A := by
  refine ⟨?_, frobInner_mul_right_le_of_isOrthonormalFrame A hY⟩
  rw [Matrix.mul_assoc Zᵀ A Y]
  exact frobInner_transpose_mul_left_le_of_isOrthonormalFrame (A * Y) hZ

/-- Left-chained bilateral contraction under orthonormal frames `Z` and `Y`:
`frobInner (Zᵀ * A * Y) (Zᵀ * A * Y) ≤ frobInner (Zᵀ * A) (Zᵀ * A) ≤ frobInner A A`. -/
theorem frobInner_bilateral_le_left_of_isOrthonormalFrame [Fintype d₁] [DecidableEq d₁]
    [Fintype d₂] [DecidableEq d₂] (A : Matrix m n ℝ) {Z : Matrix m d₁ ℝ}
    (hZ : Z.IsOrthonormalFrame) {Y : Matrix n d₂ ℝ} (hY : Y.IsOrthonormalFrame) :
    frobInner (Zᵀ * A * Y) (Zᵀ * A * Y) ≤ frobInner (Zᵀ * A) (Zᵀ * A) ∧
      frobInner (Zᵀ * A) (Zᵀ * A) ≤ frobInner A A :=
  ⟨frobInner_mul_right_le_of_isOrthonormalFrame (Zᵀ * A) hY,
    frobInner_transpose_mul_left_le_of_isOrthonormalFrame A hZ⟩

end FrobeniusTraceAndContractions

end OrthonormalFramesAndFrobenius

/-! ### 2. Rectangular Ky Fan PCA variance optimality and explained variance ratio -/

section RectangularPCA

/-- Column-centered data matrix whose `j`-th column is `ProbabilityTheory.centerVec` of the
`j`-th column of `X`. -/
@[expose] noncomputable def centerCols {ι κ : Type*} [Fintype ι] (X : Matrix ι κ ℝ) :
    Matrix ι κ ℝ :=
  Matrix.of fun i j ↦ ProbabilityTheory.centerVec (fun r ↦ X r j) i

/-- Definitional expansion of `PaperLib.Matrix.centerCols`. -/
theorem centerCols_def {ι κ : Type*} [Fintype ι] (X : Matrix ι κ ℝ) :
    centerCols X = Matrix.of fun i j ↦ ProbabilityTheory.centerVec (fun r ↦ X r j) i :=
  rfl

/-- Entrywise evaluation of `PaperLib.Matrix.centerCols`. -/
@[simp, grind =]
theorem centerCols_apply {ι κ : Type*} [Fintype ι] (X : Matrix ι κ ℝ) (i : ι) (j : κ) :
    centerCols X i j = ProbabilityTheory.centerVec (fun r ↦ X r j) i :=
  rfl

/-- Every column of `PaperLib.Matrix.centerCols X` sums to zero. -/
theorem sum_centerCols_col {ι κ : Type*} [Fintype ι] (X : Matrix ι κ ℝ) (j : κ) :
    ∑ i, centerCols X i j = 0 :=
  ProbabilityTheory.sum_centerVec fun r ↦ X r j

/-- Every column of `PaperLib.Matrix.centerCols X` has sample mean zero. -/
theorem sampleMean_centerCols_col {ι κ : Type*} [Fintype ι] (X : Matrix ι κ ℝ) (j : κ) :
    ProbabilityTheory.sampleMean (fun i ↦ centerCols X i j) = 0 :=
  ProbabilityTheory.sampleMean_centerVec fun r ↦ X r j

/-- Unnormalized sample scatter matrix `(centerCols X)ᵀ * centerCols X` of a data matrix `X`. -/
@[expose] noncomputable def sampleScatterMatrix {ι κ : Type*} [Fintype ι] (X : Matrix ι κ ℝ) :
    Matrix κ κ ℝ :=
  (centerCols X)ᵀ * centerCols X

/-- Definitional expansion of `PaperLib.Matrix.sampleScatterMatrix`. -/
theorem sampleScatterMatrix_def {ι κ : Type*} [Fintype ι] (X : Matrix ι κ ℝ) :
    sampleScatterMatrix X = (centerCols X)ᵀ * centerCols X :=
  rfl

/-- Entrywise evaluation of `PaperLib.Matrix.sampleScatterMatrix`. -/
@[simp, grind =]
theorem sampleScatterMatrix_apply {ι κ : Type*} [Fintype ι] (X : Matrix ι κ ℝ) (j₁ j₂ : κ) :
    sampleScatterMatrix X j₁ j₂ = ∑ i, centerCols X i j₁ * centerCols X i j₂ :=
  Matrix.mul_apply

/-- The sample scatter matrix `PaperLib.Matrix.sampleScatterMatrix X` is Hermitian (symmetric). -/
theorem isHermitian_sampleScatterMatrix {ι κ : Type*} [Fintype ι] (X : Matrix ι κ ℝ) :
    (sampleScatterMatrix X).IsHermitian := by
  rw [sampleScatterMatrix_def]
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    isHermitian_conjTranspose_mul_self (centerCols X)

/-- The sample scatter matrix `PaperLib.Matrix.sampleScatterMatrix X` is positive semidefinite. -/
theorem posSemidef_sampleScatterMatrix {ι κ : Type*} [Fintype ι] (X : Matrix ι κ ℝ) :
    (sampleScatterMatrix X).PosSemidef := by
  rw [sampleScatterMatrix_def]
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    posSemidef_conjTranspose_mul_self (centerCols X)

/-- Total trace of `PaperLib.Matrix.sampleScatterMatrix X` equals the self Frobenius inner product
of `PaperLib.Matrix.centerCols X`. -/
theorem trace_sampleScatterMatrix {ι κ : Type*} [Fintype ι] [Fintype κ] (X : Matrix ι κ ℝ) :
    (sampleScatterMatrix X).trace = frobInner (centerCols X) (centerCols X) := by
  rw [sampleScatterMatrix_def, frobInner_self_eq_trace_transpose_mul]

/-- Total projected squared Frobenius norm `(centerCols X * V)` equals the scatter trace
`(Vᵀ * sampleScatterMatrix X * V).trace`. -/
theorem frobInner_centerCols_mul_eq_trace {ι κ α : Type*} [Fintype ι] [Fintype κ] [Fintype α]
    (X : Matrix ι κ ℝ) (V : Matrix κ α ℝ) :
    frobInner (centerCols X * V) (centerCols X * V) = (Vᵀ * sampleScatterMatrix X * V).trace := by
  rw [frobInner_self_eq_trace_transpose_mul, transpose_mul, sampleScatterMatrix_def,
    Matrix.mul_assoc Vᵀ, ← Matrix.mul_assoc (centerCols X)ᵀ (centerCols X) V, Matrix.mul_assoc Vᵀ]

private lemma sum_filter_lt_eq_sum_fin {p k : ℕ} (hk : k ≤ p) (f : Fin p → ℝ) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin p ↦ j.val < k), f j =
      ∑ j : Fin k, f ⟨j.val, lt_of_lt_of_le j.isLt hk⟩ := by
  refine Finset.sum_bij (fun j hj ↦ ⟨j.val, (Finset.mem_filter.mp hj).2⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun a _ b _ hab ↦ Fin.ext (congrArg (Fin.val : Fin k → ℕ) hab))
    (fun b _ ↦ ⟨⟨b.val, lt_of_lt_of_le b.isLt hk⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.isLt⟩, Fin.ext rfl⟩)
    (fun _ _ ↦ rfl)

/-- For any sorted eigendecomposition `IsSortedEigenDecomp S lam U`, the trace of `S` equals the
sum of all eigenvalues `∑ i, lam i`. -/
theorem IsSortedEigenDecomp.trace_eq_sum {p : ℕ} {S U : Matrix (Fin p) (Fin p) ℝ}
    {lam : Fin p → ℝ} (heig : IsSortedEigenDecomp S lam U) :
    S.trace = ∑ i : Fin p, lam i := by
  have hU : U ∈ orthogonalGroup (Fin p) ℝ := (isSortedEigenDecomp_iff.mp heig).1
  have hUtU : Uᵀ * U = 1 := by rwa [mem_orthogonalGroup_iff'] at hU
  calc S.trace
    _ = (U * Matrix.diagonal lam * Uᵀ).trace := by rw [(isSortedEigenDecomp_iff.mp heig).2.2]
    _ = (Uᵀ * (U * Matrix.diagonal lam)).trace := Matrix.trace_mul_comm (U * Matrix.diagonal lam) Uᵀ
    _ = ((Uᵀ * U) * Matrix.diagonal lam).trace := by rw [← Matrix.mul_assoc]
    _ = (Matrix.diagonal lam).trace := by rw [hUtU, Matrix.one_mul]
    _ = ∑ i : Fin p, lam i := Matrix.trace_diagonal lam

/-- Every eigenvalue in a sorted eigendecomposition of a positive-semidefinite matrix is
nonnegative. -/
theorem IsSortedEigenDecomp.eigenvalues_nonneg_of_posSemidef {p : ℕ}
    {S U : Matrix (Fin p) (Fin p) ℝ} {lam : Fin p → ℝ}
    (heig : IsSortedEigenDecomp S lam U) (hS : S.PosSemidef) (i : Fin p) :
    0 ≤ lam i := by
  have hU : U ∈ orthogonalGroup (Fin p) ℝ := (isSortedEigenDecomp_iff.mp heig).1
  have hUtU : Uᵀ * U = 1 := by rwa [mem_orthogonalGroup_iff'] at hU
  have hdiag : Uᵀ * S * U = Matrix.diagonal lam := by
    rw [(isSortedEigenDecomp_iff.mp heig).2.2]
    calc Uᵀ * (U * Matrix.diagonal lam * Uᵀ) * U
      _ = (Uᵀ * U) * Matrix.diagonal lam * (Uᵀ * U) := by simp [Matrix.mul_assoc]
      _ = Matrix.diagonal lam := by rw [hUtU, Matrix.one_mul, Matrix.mul_one]
  have hpsd : (Matrix.diagonal lam).PosSemidef := by
    rw [← hdiag]
    simpa only [conjTranspose_eq_transpose_of_trivial] using hS.conjTranspose_mul_mul_same U
  simpa using hpsd.diag_nonneg (i := i)

/-- **Rectangular Ky Fan PCA Variance Optimality**: for any sorted eigendecomposition
`IsSortedEigenDecomp S lam U` on `Fin p`, `k ≤ p`, and any orthonormal `k`-frame
`V : Matrix (Fin p) (Fin k) ℝ`, the projected trace `(Vᵀ * S * V).trace` is bounded above by the
sum of the top `k` eigenvalues of `S`. -/
theorem IsSortedEigenDecomp.trace_frame_le_sum_top_eigenvalues {p k : ℕ}
    {S U : Matrix (Fin p) (Fin p) ℝ} {lam : Fin p → ℝ}
    (heig : IsSortedEigenDecomp S lam U) {V : Matrix (Fin p) (Fin k) ℝ}
    (hV : V.IsOrthonormalFrame) (hk : k ≤ p) :
    (Vᵀ * S * V).trace ≤ ∑ j : Fin k, lam ⟨j.val, lt_of_lt_of_le j.isLt hk⟩ := by
  have hVV : Vᵀ * (Vᵀ)ᴴ = 1 := by
    simpa only [conjTranspose_eq_transpose_of_trivial, transpose_transpose] using
      hV.transpose_mul_self
  obtain ⟨Q, hQ_orth, hQ_sub⟩ :=
    exists_mul_conjTranspose_eq_one_and_submatrix_eq Vᵀ (Fin.castLE_injective hk) hVV
  have hQ : Q ∈ orthogonalGroup (Fin p) ℝ := by
    rw [mem_orthogonalGroup_iff]
    simpa only [conjTranspose_eq_transpose_of_trivial] using hQ_orth
  have hrow : ∀ (j : Fin k) (r : Fin p), Q ⟨j.val, lt_of_lt_of_le j.isLt hk⟩ r = V r j :=
      fun j r ↦ by
    simpa [submatrix_apply, Fin.castLE] using congrFun (congrFun hQ_sub j) r
  have htrace : (Vᵀ * S * V).trace =
      ∑ i ∈ Finset.univ.filter (fun i : Fin p ↦ i.val < k), pcaCompVec S Q i := by
    rw [sum_filter_lt_eq_sum_fin hk]
    simp only [Matrix.trace, Matrix.diag_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [pcaCompVec_apply, Matrix.mul_apply, transpose_apply, hrow]
  rw [htrace, ← sum_filter_lt_eq_sum_fin hk lam]
  exact heig.pcaCompVec_prefix_sum_le hQ hk

/-- Equality in `PaperLib.Matrix.IsSortedEigenDecomp.trace_frame_le_sum_top_eigenvalues` is
attained by `V = PaperLib.Matrix.topEigFrame U hk`. -/
theorem IsSortedEigenDecomp.trace_topEigFrame_eq_sum_top_eigenvalues {p k : ℕ}
    {S U : Matrix (Fin p) (Fin p) ℝ} {lam : Fin p → ℝ}
    (heig : IsSortedEigenDecomp S lam U) (hk : k ≤ p) :
    ((topEigFrame U hk)ᵀ * S * topEigFrame U hk).trace =
      ∑ j : Fin k, lam ⟨j.val, lt_of_lt_of_le j.isLt hk⟩ := by
  have hU : U ∈ orthogonalGroup (Fin p) ℝ := (isSortedEigenDecomp_iff.mp heig).1
  have hUtU : Uᵀ * U = 1 := by rwa [mem_orthogonalGroup_iff'] at hU
  have hdiag : (topEigFrame U hk)ᵀ * S * topEigFrame U hk =
      Matrix.diagonal (fun j : Fin k ↦ lam ⟨j.val, lt_of_lt_of_le j.isLt hk⟩) := by
    have hleft : (topEigFrame U hk)ᵀ * U =
        Matrix.of fun (j : Fin k) (r : Fin p) ↦ if (⟨j.val, lt_of_lt_of_le j.isLt hk⟩ : Fin p) = r
          then 1 else 0 := by
      ext j r
      have h := congrArg
        (fun M : Matrix (Fin p) (Fin p) ℝ ↦ M ⟨j.val, lt_of_lt_of_le j.isLt hk⟩ r) hUtU
      simpa [Matrix.mul_apply, transpose_apply, topEigFrame_apply, Matrix.one_apply] using h
    have hright : Uᵀ * topEigFrame U hk =
        Matrix.of fun (r : Fin p) (j : Fin k) ↦ if r = (⟨j.val, lt_of_lt_of_le j.isLt hk⟩ : Fin p)
          then 1 else 0 := by
      ext r j
      have h := congrArg
        (fun M : Matrix (Fin p) (Fin p) ℝ ↦ M r ⟨j.val, lt_of_lt_of_le j.isLt hk⟩) hUtU
      simpa [Matrix.mul_apply, transpose_apply, topEigFrame_apply, Matrix.one_apply] using h
    rw [(isSortedEigenDecomp_iff.mp heig).2.2]
    calc (topEigFrame U hk)ᵀ * (U * Matrix.diagonal lam * Uᵀ) * topEigFrame U hk
      _ = ((topEigFrame U hk)ᵀ * U) * Matrix.diagonal lam * (Uᵀ * topEigFrame U hk) := by
        simp [Matrix.mul_assoc]
      _ = Matrix.diagonal (fun j : Fin k ↦ lam ⟨j.val, lt_of_lt_of_le j.isLt hk⟩) := by
        rw [hleft, hright]
        ext i j
        simp only [Matrix.mul_apply, of_apply, Matrix.diagonal_apply, ite_mul, one_mul, zero_mul,
          Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        by_cases hij : i = j
        · simp [hij]
        · have hne : (⟨i.val, lt_of_lt_of_le i.isLt hk⟩ : Fin p) ≠ ⟨j.val, lt_of_lt_of_le j.isLt
            hk⟩ :=
            fun h ↦ hij (Fin.ext (congrArg (Fin.val : Fin p → ℕ) h))
          simp [hij, hne]
  rw [hdiag, Matrix.trace_diagonal]

/-- Upper bound on the projected Frobenius energy of `PaperLib.Matrix.centerCols X` under any
orthonormal `k`-frame `V`. -/
theorem IsSortedEigenDecomp.frobInner_centerCols_mul_le {N p k : ℕ}
    {X : Matrix (Fin N) (Fin p) ℝ} {lam : Fin p → ℝ} {U : Matrix (Fin p) (Fin p) ℝ}
    (heig : IsSortedEigenDecomp (sampleScatterMatrix X) lam U)
    {V : Matrix (Fin p) (Fin k) ℝ} (hV : V.IsOrthonormalFrame) (hk : k ≤ p) :
    frobInner (centerCols X * V) (centerCols X * V) ≤
      ∑ j : Fin k, lam ⟨j.val, lt_of_lt_of_le j.isLt hk⟩ := by
  rw [frobInner_centerCols_mul_eq_trace]
  exact IsSortedEigenDecomp.trace_frame_le_sum_top_eigenvalues heig hV hk

/-- Attainment of the top-`k` eigenvalue sum by `PaperLib.Matrix.topEigFrame U hk` on
`PaperLib.Matrix.centerCols X`. -/
theorem IsSortedEigenDecomp.frobInner_centerCols_mul_topEigFrame {N p k : ℕ}
    {X : Matrix (Fin N) (Fin p) ℝ} {lam : Fin p → ℝ} {U : Matrix (Fin p) (Fin p) ℝ}
    (heig : IsSortedEigenDecomp (sampleScatterMatrix X) lam U) (hk : k ≤ p) :
    frobInner (centerCols X * topEigFrame U hk) (centerCols X * topEigFrame U hk) =
      ∑ j : Fin k, lam ⟨j.val, lt_of_lt_of_le j.isLt hk⟩ := by
  rw [frobInner_centerCols_mul_eq_trace]
  exact IsSortedEigenDecomp.trace_topEigFrame_eq_sum_top_eigenvalues heig hk

/-- Rectangular PCA minimum reconstruction error optimality: the leading spectral frame
`PaperLib.Matrix.topEigFrame U hk` minimizes the Frobenius reconstruction error
`frobInner (centerCols X - centerCols X * V * Vᵀ) (centerCols X - centerCols X * V * Vᵀ)` among
all orthonormal `k`-frames `V`. -/
theorem IsSortedEigenDecomp.frobInner_centerCols_sub_proj_le {N p k : ℕ}
    {X : Matrix (Fin N) (Fin p) ℝ} {lam : Fin p → ℝ} {U : Matrix (Fin p) (Fin p) ℝ}
    (heig : IsSortedEigenDecomp (sampleScatterMatrix X) lam U)
    {V : Matrix (Fin p) (Fin k) ℝ} (hV : V.IsOrthonormalFrame) (hk : k ≤ p) :
    frobInner (centerCols X - centerCols X * topEigFrame U hk * (topEigFrame U hk)ᵀ)
        (centerCols X - centerCols X * topEigFrame U hk * (topEigFrame U hk)ᵀ) ≤
      frobInner (centerCols X - centerCols X * V * Vᵀ) (centerCols X - centerCols X * V * Vᵀ) := by
  have htop := isOrthonormalFrame_topEigFrame (isSortedEigenDecomp_iff.mp heig).1 hk
  have hpyth_top :=
    frobInner_self_eq_add_sub_mul_transpose_of_isOrthonormalFrame (centerCols X) htop
  have hpyth_V := frobInner_self_eq_add_sub_mul_transpose_of_isOrthonormalFrame (centerCols X) hV
  have hle := IsSortedEigenDecomp.frobInner_centerCols_mul_le heig hV hk
  rw [IsSortedEigenDecomp.frobInner_centerCols_mul_topEigFrame heig hk] at hpyth_top
  linarith

/-- Explained variance ratio of the top `k` eigenvalues relative to `S.trace`, explicitly guarded
to `0` when `S.trace = 0`. -/
@[expose] noncomputable def explainedVarianceRatio {p : ℕ} (S : Matrix (Fin p) (Fin p) ℝ)
    (lam : Fin p → ℝ) (k : ℕ) : ℝ :=
  if S.trace = 0 then 0
  else (∑ j ∈ Finset.univ.filter (fun j : Fin p ↦ j.val < k), lam j) / S.trace

/-- Definitional expansion of `PaperLib.Matrix.explainedVarianceRatio`. -/
theorem explainedVarianceRatio_def {p : ℕ} (S : Matrix (Fin p) (Fin p) ℝ)
    (lam : Fin p → ℝ) (k : ℕ) :
    explainedVarianceRatio S lam k =
      if S.trace = 0 then 0
      else (∑ j ∈ Finset.univ.filter (fun j : Fin p ↦ j.val < k), lam j) / S.trace :=
  rfl

/-- Ratio representation of `PaperLib.Matrix.explainedVarianceRatio` under totalized division. -/
theorem explainedVarianceRatio_eq_div {p : ℕ} (S : Matrix (Fin p) (Fin p) ℝ)
    (lam : Fin p → ℝ) (k : ℕ) :
    explainedVarianceRatio S lam k =
      (∑ j ∈ Finset.univ.filter (fun j : Fin p ↦ j.val < k), lam j) / S.trace := by
  by_cases h0 : S.trace = 0
  · simp [explainedVarianceRatio_def, h0]
  · simp [explainedVarianceRatio_def, h0]

/-- When `S.trace = 0`, `PaperLib.Matrix.explainedVarianceRatio` evaluates to `0`. -/
@[simp, grind =]
theorem explainedVarianceRatio_of_trace_eq_zero {p : ℕ} {S : Matrix (Fin p) (Fin p) ℝ}
    (h0 : S.trace = 0) (lam : Fin p → ℝ) (k : ℕ) :
    explainedVarianceRatio S lam k = 0 := by
  simp [explainedVarianceRatio_def, h0]

/-- For a positive-semidefinite matrix `S` with sorted eigendecomposition
`IsSortedEigenDecomp S lam U`, the explained variance ratio lies in `[0, 1]`. -/
theorem IsSortedEigenDecomp.explainedVarianceRatio_mem_Icc {p : ℕ}
    {S U : Matrix (Fin p) (Fin p) ℝ} {lam : Fin p → ℝ}
    (heig : IsSortedEigenDecomp S lam U) (hS : S.PosSemidef) (k : ℕ) :
    explainedVarianceRatio S lam k ∈ Set.Icc 0 1 := by
  by_cases h0 : S.trace = 0
  · simp [explainedVarianceRatio_of_trace_eq_zero h0]
  · have htr_pos : 0 < S.trace := lt_of_le_of_ne hS.trace_nonneg (Ne.symm h0)
    have hnn : ∀ j : Fin p, 0 ≤ lam j :=
      IsSortedEigenDecomp.eigenvalues_nonneg_of_posSemidef heig hS
    have hnum_nn : 0 ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin p ↦ j.val < k), lam j :=
      Finset.sum_nonneg fun j _ ↦ hnn j
    have hnum_le : ∑ j ∈ Finset.univ.filter (fun j : Fin p ↦ j.val < k), lam j ≤ S.trace := by
      rw [IsSortedEigenDecomp.trace_eq_sum heig]
      exact Finset.sum_le_univ_sum_of_nonneg hnn
    rw [explainedVarianceRatio_eq_div]
    exact ⟨div_nonneg hnum_nn htr_pos.le, (div_le_one htr_pos).mpr hnum_le⟩

/-- Monotonicity of `PaperLib.Matrix.explainedVarianceRatio S lam` in the retained rank `k` when
`S.PosSemidef`. -/
theorem IsSortedEigenDecomp.explainedVarianceRatio_monotone {p : ℕ}
    {S U : Matrix (Fin p) (Fin p) ℝ} {lam : Fin p → ℝ}
    (heig : IsSortedEigenDecomp S lam U) (hS : S.PosSemidef) :
    Monotone (explainedVarianceRatio S lam) := by
  intro k₁ k₂ hk
  by_cases h0 : S.trace = 0
  · simp [explainedVarianceRatio_of_trace_eq_zero h0]
  · have htr_pos : 0 < S.trace := lt_of_le_of_ne hS.trace_nonneg (Ne.symm h0)
    have hnn : ∀ j : Fin p, 0 ≤ lam j :=
      IsSortedEigenDecomp.eigenvalues_nonneg_of_posSemidef heig hS
    have hsub : Finset.univ.filter (fun j : Fin p ↦ j.val < k₁) ⊆
        Finset.univ.filter (fun j : Fin p ↦ j.val < k₂) := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact lt_of_lt_of_le hj hk
    rw [explainedVarianceRatio_eq_div, explainedVarianceRatio_eq_div]
    exact div_le_div_of_nonneg_right
      (Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ ↦ hnn j) htr_pos.le

/-- At full dimension `k = p`, `PaperLib.Matrix.explainedVarianceRatio S lam p` equals `1` whenever
`S.trace ≠ 0`. -/
theorem IsSortedEigenDecomp.explainedVarianceRatio_self {p : ℕ}
    {S U : Matrix (Fin p) (Fin p) ℝ} {lam : Fin p → ℝ}
    (heig : IsSortedEigenDecomp S lam U) (h0 : S.trace ≠ 0) :
    explainedVarianceRatio S lam p = 1 := by
  have hall : Finset.univ.filter (fun j : Fin p ↦ j.val < p) = Finset.univ := by
    ext j; simp
  rw [explainedVarianceRatio_eq_div, hall, ← IsSortedEigenDecomp.trace_eq_sum heig, div_self h0]

/-- Ratio bound: for positive-semidefinite `S` with `S.trace ≠ 0`, any orthonormal `k`-frame `V`
(`k ≤ p`) captures at most `explainedVarianceRatio S lam k` of the total trace. -/
theorem IsSortedEigenDecomp.trace_frame_div_trace_le_explainedVarianceRatio {p k : ℕ}
    {S U : Matrix (Fin p) (Fin p) ℝ} {lam : Fin p → ℝ}
    (heig : IsSortedEigenDecomp S lam U) (hS : S.PosSemidef) (h0 : S.trace ≠ 0)
    {V : Matrix (Fin p) (Fin k) ℝ} (hV : V.IsOrthonormalFrame) (hk : k ≤ p) :
    (Vᵀ * S * V).trace / S.trace ≤ explainedVarianceRatio S lam k := by
  have htr_pos : 0 < S.trace := lt_of_le_of_ne hS.trace_nonneg (Ne.symm h0)
  rw [explainedVarianceRatio_eq_div, sum_filter_lt_eq_sum_fin hk]
  exact div_le_div_of_nonneg_right
    (IsSortedEigenDecomp.trace_frame_le_sum_top_eigenvalues heig hV hk) htr_pos.le

end RectangularPCA

/-! ### 3. Two-Directional 2D PCA (`(2D)²PCA`, Zhang–Zhou 2005) -/

section TwoDirectional2DPCA

/-- Sample mean matrix `(N : ℝ)⁻¹ • ∑ c, A c` of a finite family of `m × n` matrices. -/
@[expose] noncomputable def meanMatrix {N m n : ℕ} (A : Fin N → Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin m) (Fin n) ℝ :=
  (N : ℝ)⁻¹ • ∑ c, A c

/-- Definitional expansion of `PaperLib.Matrix.meanMatrix`. -/
theorem meanMatrix_def {N m n : ℕ} (A : Fin N → Matrix (Fin m) (Fin n) ℝ) :
    meanMatrix A = (N : ℝ)⁻¹ • ∑ c, A c :=
  rfl

/-- Entrywise evaluation of `PaperLib.Matrix.meanMatrix`. -/
@[simp, grind =]
theorem meanMatrix_apply {N m n : ℕ} (A : Fin N → Matrix (Fin m) (Fin n) ℝ)
    (i : Fin m) (j : Fin n) :
    meanMatrix A i j = (N : ℝ)⁻¹ * ∑ c, A c i j := by
  simp [meanMatrix_def, Matrix.sum_apply]

/-- Entrywise identification of `PaperLib.Matrix.meanMatrix A` with
`ProbabilityTheory.sampleMean`. -/
theorem meanMatrix_apply_eq_sampleMean {N m n : ℕ} (A : Fin N → Matrix (Fin m) (Fin n) ℝ)
    (i : Fin m) (j : Fin n) :
    meanMatrix A i j = ProbabilityTheory.sampleMean (fun c ↦ A c i j) := by
  simp only [meanMatrix_apply, ProbabilityTheory.sampleMean_apply, Fintype.card_fin]
  ring

/-- Centered matrix family `c ↦ A c - meanMatrix A`. -/
@[expose] noncomputable def centeredMatrices {N m n : ℕ} (A : Fin N → Matrix (Fin m) (Fin n) ℝ)
    (c : Fin N) : Matrix (Fin m) (Fin n) ℝ :=
  A c - meanMatrix A

/-- Definitional expansion of `PaperLib.Matrix.centeredMatrices`. -/
theorem centeredMatrices_def {N m n : ℕ} (A : Fin N → Matrix (Fin m) (Fin n) ℝ) (c : Fin N) :
    centeredMatrices A c = A c - meanMatrix A :=
  rfl

/-- Entrywise evaluation of `PaperLib.Matrix.centeredMatrices`. -/
@[simp, grind =]
theorem centeredMatrices_apply {N m n : ℕ} (A : Fin N → Matrix (Fin m) (Fin n) ℝ)
    (c : Fin N) (i : Fin m) (j : Fin n) :
    centeredMatrices A c i j = A c i j - meanMatrix A i j :=
  rfl

/-- Entrywise identification of `PaperLib.Matrix.centeredMatrices` with
`ProbabilityTheory.centerVec`. -/
theorem centeredMatrices_apply_eq_centerVec {N m n : ℕ} (A : Fin N → Matrix (Fin m) (Fin n) ℝ)
    (c : Fin N) (i : Fin m) (j : Fin n) :
    centeredMatrices A c i j = ProbabilityTheory.centerVec (fun r ↦ A r i j) c := by
  rw [centeredMatrices_apply, ProbabilityTheory.centerVec_apply, meanMatrix_apply_eq_sampleMean]

/-- The centered matrices sum to the zero matrix. -/
theorem sum_centeredMatrices {N m n : ℕ} (A : Fin N → Matrix (Fin m) (Fin n) ℝ) :
    ∑ c, centeredMatrices A c = 0 := by
  ext i j
  simp only [Matrix.sum_apply, Matrix.zero_apply, centeredMatrices_apply_eq_centerVec]
  exact ProbabilityTheory.sum_centerVec fun r ↦ A r i j

/-- The sample mean of the centered matrix family vanishes identically. -/
@[simp, grind =]
theorem meanMatrix_centeredMatrices {N m n : ℕ} (A : Fin N → Matrix (Fin m) (Fin n) ℝ) :
    meanMatrix (centeredMatrices A) = 0 := by
  rw [meanMatrix_def, sum_centeredMatrices, smul_zero]

/-- Column-direction (row-space) scatter matrix `∑ c, (A c - Ā) * (A c - Ā)ᵀ` (`m × m`). -/
@[expose] noncomputable def colScatter {N m n : ℕ} (A : Fin N → Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  ∑ c, centeredMatrices A c * (centeredMatrices A c)ᵀ

/-- Definitional expansion of `PaperLib.Matrix.colScatter`. -/
theorem colScatter_def {N m n : ℕ} (A : Fin N → Matrix (Fin m) (Fin n) ℝ) :
    colScatter A = ∑ c, centeredMatrices A c * (centeredMatrices A c)ᵀ :=
  rfl

/-- Row-direction (column-space) scatter matrix `∑ c, (A c - Ā)ᵀ * (A c - Ā)` (`n × n`). -/
@[expose] noncomputable def rowScatter {N m n : ℕ} (A : Fin N → Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  ∑ c, (centeredMatrices A c)ᵀ * centeredMatrices A c

/-- Definitional expansion of `PaperLib.Matrix.rowScatter`. -/
theorem rowScatter_def {N m n : ℕ} (A : Fin N → Matrix (Fin m) (Fin n) ℝ) :
    rowScatter A = ∑ c, (centeredMatrices A c)ᵀ * centeredMatrices A c :=
  rfl

/-- `PaperLib.Matrix.colScatter A` is positive semidefinite. -/
theorem posSemidef_colScatter {N m n : ℕ} (A : Fin N → Matrix (Fin m) (Fin n) ℝ) :
    (colScatter A).PosSemidef := by
  rw [colScatter_def]
  exact posSemidef_sum Finset.univ fun c _ ↦ by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      posSemidef_self_mul_conjTranspose (centeredMatrices A c)

/-- `PaperLib.Matrix.colScatter A` is Hermitian (symmetric). -/
theorem isHermitian_colScatter {N m n : ℕ} (A : Fin N → Matrix (Fin m) (Fin n) ℝ) :
    (colScatter A).IsHermitian :=
  (posSemidef_colScatter A).isHermitian

/-- `PaperLib.Matrix.rowScatter A` is positive semidefinite. -/
theorem posSemidef_rowScatter {N m n : ℕ} (A : Fin N → Matrix (Fin m) (Fin n) ℝ) :
    (rowScatter A).PosSemidef := by
  rw [rowScatter_def]
  exact posSemidef_sum Finset.univ fun c _ ↦ by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      posSemidef_conjTranspose_mul_self (centeredMatrices A c)

/-- `PaperLib.Matrix.rowScatter A` is Hermitian (symmetric). -/
theorem isHermitian_rowScatter {N m n : ℕ} (A : Fin N → Matrix (Fin m) (Fin n) ℝ) :
    (rowScatter A).IsHermitian :=
  (posSemidef_rowScatter A).isHermitian

/-- Total trace of `PaperLib.Matrix.colScatter A` equals the sum of squared Frobenius norms of the
centered matrices. -/
theorem trace_colScatter {N m n : ℕ} (A : Fin N → Matrix (Fin m) (Fin n) ℝ) :
    (colScatter A).trace = ∑ c, frobInner (centeredMatrices A c) (centeredMatrices A c) := by
  rw [colScatter_def, trace_sum]
  exact Finset.sum_congr rfl fun c _ ↦ (frobInner_self_eq_trace_mul_transpose _).symm

/-- Total trace of `PaperLib.Matrix.rowScatter A` equals the sum of squared Frobenius norms of the
centered matrices. -/
theorem trace_rowScatter {N m n : ℕ} (A : Fin N → Matrix (Fin m) (Fin n) ℝ) :
    (rowScatter A).trace = ∑ c, frobInner (centeredMatrices A c) (centeredMatrices A c) := by
  rw [rowScatter_def, trace_sum]
  exact Finset.sum_congr rfl fun c _ ↦ (frobInner_self_eq_trace_transpose_mul _).symm

/-- Conservation of total scatter trace between the two directions:
`(colScatter A).trace = (rowScatter A).trace`. -/
theorem trace_colScatter_eq_trace_rowScatter {N m n : ℕ} (A : Fin N → Matrix (Fin m) (Fin n) ℝ) :
    (colScatter A).trace = (rowScatter A).trace := by
  rw [trace_colScatter, trace_rowScatter]

/-- Transposing the matrix family interchanges `PaperLib.Matrix.colScatter` and
`PaperLib.Matrix.rowScatter`. -/
theorem colScatter_transpose_eq_rowScatter {N m n : ℕ} (A : Fin N → Matrix (Fin m) (Fin n) ℝ) :
    colScatter (fun c ↦ (A c)ᵀ) = rowScatter A := by
  have hmean : meanMatrix (fun c ↦ (A c)ᵀ) = (meanMatrix A)ᵀ := by
    ext i j
    simp [meanMatrix_apply]
  have hcent : ∀ c, centeredMatrices (fun c ↦ (A c)ᵀ) c = (centeredMatrices A c)ᵀ := fun c ↦ by
    ext i j
    simp [centeredMatrices_apply]
  simp only [colScatter_def, rowScatter_def, hcent, transpose_transpose]

/-- Vertical row-wise block stacking of a family `B : Fin N → Matrix (Fin m) (Fin n) ℝ` into an
`(N · m) × n` matrix. -/
@[expose] def blockStackRows {N m n : ℕ} (B : Fin N → Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin N × Fin m) (Fin n) ℝ :=
  Matrix.of fun p j ↦ B p.1 p.2 j

/-- Definitional expansion of `PaperLib.Matrix.blockStackRows`. -/
theorem blockStackRows_def {N m n : ℕ} (B : Fin N → Matrix (Fin m) (Fin n) ℝ) :
    blockStackRows B = Matrix.of fun p j ↦ B p.1 p.2 j :=
  rfl

/-- Entrywise evaluation of `PaperLib.Matrix.blockStackRows`. -/
@[simp, grind =]
theorem blockStackRows_apply {N m n : ℕ} (B : Fin N → Matrix (Fin m) (Fin n) ℝ)
    (p : Fin N × Fin m) (j : Fin n) :
    blockStackRows B p j = B p.1 p.2 j :=
  rfl

/-- Vertical column-wise block stacking of a family `B : Fin N → Matrix (Fin m) (Fin n) ℝ` into
an `(N · n) × m` matrix via `blockStackRows (fun c ↦ (B c)ᵀ)`. -/
@[expose] def blockStackCols {N m n : ℕ} (B : Fin N → Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin N × Fin n) (Fin m) ℝ :=
  blockStackRows fun c ↦ (B c)ᵀ

/-- Definitional expansion of `PaperLib.Matrix.blockStackCols`. -/
theorem blockStackCols_def {N m n : ℕ} (B : Fin N → Matrix (Fin m) (Fin n) ℝ) :
    blockStackCols B = blockStackRows fun c ↦ (B c)ᵀ :=
  rfl

/-- Entrywise evaluation of `PaperLib.Matrix.blockStackCols`. -/
@[simp, grind =]
theorem blockStackCols_apply {N m n : ℕ} (B : Fin N → Matrix (Fin m) (Fin n) ℝ)
    (p : Fin N × Fin n) (i : Fin m) :
    blockStackCols B p i = B p.1 i p.2 :=
  rfl

/-- Gram identity for vertical row-wise block stacking:
`(blockStackRows B)ᵀ * blockStackRows B = ∑ c, (B c)ᵀ * B c`. -/
theorem transpose_blockStackRows_mul_self {N m n : ℕ} (B : Fin N → Matrix (Fin m) (Fin n) ℝ) :
    (blockStackRows B)ᵀ * blockStackRows B = ∑ c, (B c)ᵀ * B c := by
  ext i j
  simp only [Matrix.mul_apply, transpose_apply, blockStackRows_apply, Matrix.sum_apply,
    Fintype.sum_prod_type]

/-- Gram identity for vertical column-wise block stacking:
`(blockStackCols B)ᵀ * blockStackCols B = ∑ c, B c * (B c)ᵀ`. -/
theorem transpose_blockStackCols_mul_self {N m n : ℕ} (B : Fin N → Matrix (Fin m) (Fin n) ℝ) :
    (blockStackCols B)ᵀ * blockStackCols B = ∑ c, B c * (B c)ᵀ := by
  rw [blockStackCols_def, transpose_blockStackRows_mul_self]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [transpose_transpose]

/-- Block-stacking characterization of `PaperLib.Matrix.rowScatter A`. -/
theorem transpose_blockStackRows_centeredMatrices_mul_self {N m n : ℕ}
    (A : Fin N → Matrix (Fin m) (Fin n) ℝ) :
    (blockStackRows (centeredMatrices A))ᵀ * blockStackRows (centeredMatrices A) = rowScatter A :=
  (transpose_blockStackRows_mul_self (centeredMatrices A)).trans (rowScatter_def A).symm

/-- Block-stacking characterization of `PaperLib.Matrix.colScatter A`. -/
theorem transpose_blockStackCols_centeredMatrices_mul_self {N m n : ℕ}
    (A : Fin N → Matrix (Fin m) (Fin n) ℝ) :
    (blockStackCols (centeredMatrices A))ᵀ * blockStackCols (centeredMatrices A) = colScatter A :=
  (transpose_blockStackCols_mul_self (centeredMatrices A)).trans (colScatter_def A).symm

/-- Bilinear `(2D)²PCA` projection `Zᵀ * M * Y` of an `m × n` matrix `M` along left frame `Z` and
right frame `Y`. -/
@[expose] def twoDimPCAProj {m n d₁ d₂ : Type*} [Fintype m] [Fintype n]
    (Z : Matrix m d₁ ℝ) (Y : Matrix n d₂ ℝ) (M : Matrix m n ℝ) : Matrix d₁ d₂ ℝ :=
  Zᵀ * M * Y

/-- Definitional expansion of `PaperLib.Matrix.twoDimPCAProj`. -/
theorem twoDimPCAProj_def {m n d₁ d₂ : Type*} [Fintype m] [Fintype n]
    (Z : Matrix m d₁ ℝ) (Y : Matrix n d₂ ℝ) (M : Matrix m n ℝ) :
    twoDimPCAProj Z Y M = Zᵀ * M * Y :=
  rfl

/-- Entrywise evaluation of `PaperLib.Matrix.twoDimPCAProj`. -/
@[simp, grind =]
theorem twoDimPCAProj_apply {m n d₁ d₂ : Type*} [Fintype m] [Fintype n]
    (Z : Matrix m d₁ ℝ) (Y : Matrix n d₂ ℝ) (M : Matrix m n ℝ) (a : d₁) (b : d₂) :
    twoDimPCAProj Z Y M a b = ∑ i, ∑ j, Z i a * M i j * Y j b := by
  rw [twoDimPCAProj_def]
  simp only [Matrix.mul_apply, transpose_apply, Finset.sum_mul]
  exact Finset.sum_comm

/-- `PaperLib.Matrix.twoDimPCAProj Z Y` maps `0` to `0`. -/
@[simp, grind =]
theorem twoDimPCAProj_zero {m n d₁ d₂ : Type*} [Fintype m] [Fintype n]
    (Z : Matrix m d₁ ℝ) (Y : Matrix n d₂ ℝ) :
    twoDimPCAProj Z Y 0 = 0 := by
  simp [twoDimPCAProj_def]

/-- Additivity of `PaperLib.Matrix.twoDimPCAProj Z Y`. -/
theorem twoDimPCAProj_add {m n d₁ d₂ : Type*} [Fintype m] [Fintype n]
    (Z : Matrix m d₁ ℝ) (Y : Matrix n d₂ ℝ) (M₁ M₂ : Matrix m n ℝ) :
    twoDimPCAProj Z Y (M₁ + M₂) = twoDimPCAProj Z Y M₁ + twoDimPCAProj Z Y M₂ := by
  simp [twoDimPCAProj_def, Matrix.mul_add, Matrix.add_mul]

/-- Scalar homogeneity of `PaperLib.Matrix.twoDimPCAProj Z Y`. -/
theorem twoDimPCAProj_smul {m n d₁ d₂ : Type*} [Fintype m] [Fintype n]
    (Z : Matrix m d₁ ℝ) (Y : Matrix n d₂ ℝ) (r : ℝ) (M : Matrix m n ℝ) :
    twoDimPCAProj Z Y (r • M) = r • twoDimPCAProj Z Y M := by
  simp [twoDimPCAProj_def, Matrix.mul_smul, Matrix.smul_mul]

/-- Total left-projected scatter trace identity relating `Zᵀ * centeredMatrices A c` to
`(Zᵀ * colScatter A * Z).trace`. -/
theorem sum_frobInner_transpose_mul_centeredMatrices {N m n d₁ : ℕ}
    (A : Fin N → Matrix (Fin m) (Fin n) ℝ) (Z : Matrix (Fin m) (Fin d₁) ℝ) :
    ∑ c, frobInner (Zᵀ * centeredMatrices A c) (Zᵀ * centeredMatrices A c) =
      (Zᵀ * colScatter A * Z).trace := by
  have hterm : ∀ c, frobInner (Zᵀ * centeredMatrices A c) (Zᵀ * centeredMatrices A c) =
      (Zᵀ * (centeredMatrices A c * (centeredMatrices A c)ᵀ) * Z).trace := fun c ↦ by
    rw [frobInner_self_eq_trace_mul_transpose, transpose_mul, transpose_transpose,
      Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
  simp_rw [hterm, colScatter_def, Matrix.mul_sum, Matrix.sum_mul, trace_sum]

/-- Total right-projected scatter trace identity relating `centeredMatrices A c * Y` to
`(Yᵀ * rowScatter A * Y).trace`. -/
theorem sum_frobInner_centeredMatrices_mul {N m n d₂ : ℕ}
    (A : Fin N → Matrix (Fin m) (Fin n) ℝ) (Y : Matrix (Fin n) (Fin d₂) ℝ) :
    ∑ c, frobInner (centeredMatrices A c * Y) (centeredMatrices A c * Y) =
      (Yᵀ * rowScatter A * Y).trace := by
  have hterm : ∀ c, frobInner (centeredMatrices A c * Y) (centeredMatrices A c * Y) =
      (Yᵀ * ((centeredMatrices A c)ᵀ * centeredMatrices A c) * Y).trace := fun c ↦ by
    rw [frobInner_self_eq_trace_transpose_mul, transpose_mul, Matrix.mul_assoc, Matrix.mul_assoc,
      Matrix.mul_assoc]
  simp_rw [hterm, rowScatter_def, Matrix.mul_sum, Matrix.sum_mul, trace_sum]

/-- Upper bound on total bilinear `(2D)²PCA` projected scatter via the column-direction scatter
trace `(Zᵀ * colScatter A * Z).trace`. -/
theorem sum_frobInner_twoDimPCAProj_le_trace_colScatter {N m n d₁ d₂ : ℕ}
    (A : Fin N → Matrix (Fin m) (Fin n) ℝ) {Z : Matrix (Fin m) (Fin d₁) ℝ}
    (hZ : Z.IsOrthonormalFrame) {Y : Matrix (Fin n) (Fin d₂) ℝ} (hY : Y.IsOrthonormalFrame) :
    ∑ c, frobInner (twoDimPCAProj Z Y (centeredMatrices A c))
        (twoDimPCAProj Z Y (centeredMatrices A c)) ≤
      (Zᵀ * colScatter A * Z).trace := by
  calc ∑ c, frobInner (twoDimPCAProj Z Y (centeredMatrices A c))
        (twoDimPCAProj Z Y (centeredMatrices A c))
    _ ≤ ∑ c, frobInner (Zᵀ * centeredMatrices A c) (Zᵀ * centeredMatrices A c) := by
      refine Finset.sum_le_sum fun c _ ↦ ?_
      rw [twoDimPCAProj_def]
      exact (frobInner_bilateral_le_left_of_isOrthonormalFrame (centeredMatrices A c) hZ hY).1
    _ = (Zᵀ * colScatter A * Z).trace := sum_frobInner_transpose_mul_centeredMatrices A Z

/-- Upper bound on total bilinear `(2D)²PCA` projected scatter via the row-direction scatter trace
`(Yᵀ * rowScatter A * Y).trace`. -/
theorem sum_frobInner_twoDimPCAProj_le_trace_rowScatter {N m n d₁ d₂ : ℕ}
    (A : Fin N → Matrix (Fin m) (Fin n) ℝ) {Z : Matrix (Fin m) (Fin d₁) ℝ}
    (hZ : Z.IsOrthonormalFrame) {Y : Matrix (Fin n) (Fin d₂) ℝ} (hY : Y.IsOrthonormalFrame) :
    ∑ c, frobInner (twoDimPCAProj Z Y (centeredMatrices A c))
        (twoDimPCAProj Z Y (centeredMatrices A c)) ≤
      (Yᵀ * rowScatter A * Y).trace := by
  calc ∑ c, frobInner (twoDimPCAProj Z Y (centeredMatrices A c))
        (twoDimPCAProj Z Y (centeredMatrices A c))
    _ ≤ ∑ c, frobInner (centeredMatrices A c * Y) (centeredMatrices A c * Y) := by
      refine Finset.sum_le_sum fun c _ ↦ ?_
      rw [twoDimPCAProj_def]
      exact (frobInner_bilateral_le_right_of_isOrthonormalFrame (centeredMatrices A c) hZ hY).1
    _ = (Yᵀ * rowScatter A * Y).trace := sum_frobInner_centeredMatrices_mul A Y

/-- **Combined `(2D)²PCA` Ky Fan Bound**: for any orthonormal frames `Z` and `Y` and sorted
eigendecompositions of `colScatter A` and `rowScatter A`, the total projected scatter is bounded
above simultaneously by the top-`d₁` eigenvalue sum of `colScatter A` and the top-`d₂` eigenvalue
sum of `rowScatter A`. -/
theorem sum_frobInner_twoDimPCAProj_le_sum_top_eigenvalues {N m n d₁ d₂ : ℕ}
    (A : Fin N → Matrix (Fin m) (Fin n) ℝ)
    {lamCol : Fin m → ℝ} {UCol : Matrix (Fin m) (Fin m) ℝ}
    (heigCol : IsSortedEigenDecomp (colScatter A) lamCol UCol)
    {lamRow : Fin n → ℝ} {URow : Matrix (Fin n) (Fin n) ℝ}
    (heigRow : IsSortedEigenDecomp (rowScatter A) lamRow URow)
    {Z : Matrix (Fin m) (Fin d₁) ℝ} (hZ : Z.IsOrthonormalFrame) (hd₁ : d₁ ≤ m)
    {Y : Matrix (Fin n) (Fin d₂) ℝ} (hY : Y.IsOrthonormalFrame) (hd₂ : d₂ ≤ n) :
    ∑ c, frobInner (twoDimPCAProj Z Y (centeredMatrices A c))
        (twoDimPCAProj Z Y (centeredMatrices A c)) ≤
      ∑ i : Fin d₁, lamCol ⟨i.val, lt_of_lt_of_le i.isLt hd₁⟩ ∧
    ∑ c, frobInner (twoDimPCAProj Z Y (centeredMatrices A c))
        (twoDimPCAProj Z Y (centeredMatrices A c)) ≤
      ∑ j : Fin d₂, lamRow ⟨j.val, lt_of_lt_of_le j.isLt hd₂⟩ := by
  exact ⟨(sum_frobInner_twoDimPCAProj_le_trace_colScatter A hZ hY).trans
      (IsSortedEigenDecomp.trace_frame_le_sum_top_eigenvalues heigCol hZ hd₁),
    (sum_frobInner_twoDimPCAProj_le_trace_rowScatter A hZ hY).trans
      (IsSortedEigenDecomp.trace_frame_le_sum_top_eigenvalues heigRow hY hd₂)⟩

/-- Total bilateral Pythagorean scatter decomposition: total variance equals total projected
scatter plus total bilateral reconstruction error. -/
theorem sum_frobInner_centeredMatrices_eq_add_sub_bilateral {N m n d₁ d₂ : ℕ}
    (A : Fin N → Matrix (Fin m) (Fin n) ℝ) {Z : Matrix (Fin m) (Fin d₁) ℝ}
    (hZ : Z.IsOrthonormalFrame) {Y : Matrix (Fin n) (Fin d₂) ℝ} (hY : Y.IsOrthonormalFrame) :
    (colScatter A).trace =
      ∑ c, frobInner (twoDimPCAProj Z Y (centeredMatrices A c))
          (twoDimPCAProj Z Y (centeredMatrices A c)) +
        ∑ c, frobInner (centeredMatrices A c - Z * twoDimPCAProj Z Y (centeredMatrices A c) * Yᵀ)
          (centeredMatrices A c - Z * twoDimPCAProj Z Y (centeredMatrices A c) * Yᵀ) := by
  rw [trace_colScatter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [twoDimPCAProj_def]
  exact frobInner_self_eq_add_sub_bilateral_of_isOrthonormalFrame (centeredMatrices A c) hZ hY

/-- Exact bilinear reconstruction identity: `Z * (Zᵀ * M * Y) * Yᵀ = M` whenever `Z * Zᵀ * M = M`
and `M * Y * Yᵀ = M`. -/
theorem twoDimPCAProj_reconstruct {m n d₁ d₂ : Type*} [Fintype m] [Fintype n]
    [Fintype d₁] [Fintype d₂] {Z : Matrix m d₁ ℝ} {Y : Matrix n d₂ ℝ} {M : Matrix m n ℝ}
    (hZ : Z * Zᵀ * M = M) (hY : M * Y * Yᵀ = M) :
    Z * twoDimPCAProj Z Y M * Yᵀ = M := by
  rw [twoDimPCAProj_def]
  calc Z * (Zᵀ * M * Y) * Yᵀ
    _ = (Z * Zᵀ * M) * Y * Yᵀ := by simp [Matrix.mul_assoc]
    _ = M * Y * Yᵀ := by rw [hZ]
    _ = M := hY

/-- Full orthogonal reconstruction: when `Z ∈ orthogonalGroup (Fin m) ℝ` and
`Y ∈ orthogonalGroup (Fin n) ℝ`, `Z * (Zᵀ * M * Y) * Yᵀ = M` holds for every `M`. -/
theorem twoDimPCAProj_reconstruct_of_orthogonalGroup {m n : ℕ}
    {Z : Matrix (Fin m) (Fin m) ℝ} (hZ : Z ∈ orthogonalGroup (Fin m) ℝ)
    {Y : Matrix (Fin n) (Fin n) ℝ} (hY : Y ∈ orthogonalGroup (Fin n) ℝ)
    (M : Matrix (Fin m) (Fin n) ℝ) :
    Z * twoDimPCAProj Z Y M * Yᵀ = M := by
  have hZZt : Z * Zᵀ = 1 := by rwa [mem_orthogonalGroup_iff] at hZ
  have hYYt : Y * Yᵀ = 1 := by rwa [mem_orthogonalGroup_iff] at hY
  exact twoDimPCAProj_reconstruct (by rw [hZZt, Matrix.one_mul])
    (by rw [Matrix.mul_assoc, hYYt, Matrix.mul_one])

section Vectorization

open scoped InnerProductSpace Matrix.Norms.Frobenius

/-- Canonical vectorization linear isometry equivalence
`Matrix (Fin d₁) (Fin d₂) ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d₁ * d₂))` under the Frobenius norm. -/
@[expose] noncomputable def matrixToEuclideanVec (d₁ d₂ : ℕ) :
    Matrix (Fin d₁) (Fin d₂) ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d₁ * d₂)) where
  toLinearEquiv :=
    { toFun := fun M ↦
        WithLp.toLp 2 fun k ↦ M (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
      invFun := fun v ↦ Matrix.of fun i j ↦ v (finProdFinEquiv (i, j))
      left_inv := fun M ↦ by ext i j; simp
      right_inv := fun v ↦ by
        ext k
        exact congrArg v (finProdFinEquiv.apply_symm_apply k)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  norm_map' M := by
    rw [EuclideanSpace.norm_eq, Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
    congr 1
    have hsum :
        (∑ k : Fin (d₁ * d₂),
          ‖M (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2‖ ^ 2) =
          ∑ p : Fin d₁ × Fin d₂, ‖M p.1 p.2‖ ^ 2 :=
      Equiv.sum_comp finProdFinEquiv.symm (fun p : Fin d₁ × Fin d₂ ↦ ‖M p.1 p.2‖ ^ 2)
    change
      (∑ k : Fin (d₁ * d₂),
        ‖M (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2‖ ^ 2) =
        ∑ i, ∑ j, ‖M i j‖ ^ (2 : ℝ)
    rw [hsum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    exact (Real.rpow_natCast ‖M i j‖ 2).symm

/-- Definitional expansion of `PaperLib.Matrix.matrixToEuclideanVec`. -/
theorem matrixToEuclideanVec_def (d₁ d₂ : ℕ) (M : Matrix (Fin d₁) (Fin d₂) ℝ) :
    matrixToEuclideanVec d₁ d₂ M =
      WithLp.toLp 2 fun k ↦ M (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 :=
  rfl

/-- Coordinate evaluation of `PaperLib.Matrix.matrixToEuclideanVec` at
`finProdFinEquiv (i, j)`. -/
@[simp, grind =]
theorem matrixToEuclideanVec_apply (d₁ d₂ : ℕ) (M : Matrix (Fin d₁) (Fin d₂) ℝ)
    (i : Fin d₁) (j : Fin d₂) :
    matrixToEuclideanVec d₁ d₂ M (finProdFinEquiv (i, j)) = M i j := by
  rw [matrixToEuclideanVec_def, PiLp.toLp_apply, finProdFinEquiv.symm_apply_apply]

/-- Inverse entrywise evaluation of `(PaperLib.Matrix.matrixToEuclideanVec d₁ d₂).symm`. -/
@[simp, grind =]
theorem matrixToEuclideanVec_symm_apply (d₁ d₂ : ℕ) (v : EuclideanSpace ℝ (Fin (d₁ * d₂)))
    (i : Fin d₁) (j : Fin d₂) :
    (matrixToEuclideanVec d₁ d₂).symm v i j = v (finProdFinEquiv (i, j)) :=
  rfl

/-- Inner product preservation under `PaperLib.Matrix.matrixToEuclideanVec`:
`⟪matrixToEuclideanVec d₁ d₂ M, matrixToEuclideanVec d₁ d₂ N⟫_ℝ = frobInner M N`. -/
theorem inner_matrixToEuclideanVec (d₁ d₂ : ℕ) (M N : Matrix (Fin d₁) (Fin d₂) ℝ) :
    ⟪matrixToEuclideanVec d₁ d₂ M, matrixToEuclideanVec d₁ d₂ N⟫_ℝ = frobInner M N := by
  rw [PiLp.inner_apply, frobInner_eq_sum]
  have hsum : (∑ k : Fin (d₁ * d₂),
      ⟪(matrixToEuclideanVec d₁ d₂ M).ofLp k, (matrixToEuclideanVec d₁ d₂ N).ofLp k⟫_ℝ) =
      ∑ p : Fin d₁ × Fin d₂, N p.1 p.2 * M p.1 p.2 := by
    have h1 : (∑ k : Fin (d₁ * d₂),
        ⟪(matrixToEuclideanVec d₁ d₂ M).ofLp k, (matrixToEuclideanVec d₁ d₂ N).ofLp k⟫_ℝ) =
        ∑ k : Fin (d₁ * d₂), N (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 *
          M (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [matrixToEuclideanVec_def]
    rw [h1]
    exact Equiv.sum_comp finProdFinEquiv.symm
      fun p : Fin d₁ × Fin d₂ ↦ N p.1 p.2 * M p.1 p.2
  rw [hsum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- Squared Euclidean norm identity for `PaperLib.Matrix.matrixToEuclideanVec`:
`‖matrixToEuclideanVec d₁ d₂ M‖ ^ 2 = frobInner M M`. -/
theorem norm_matrixToEuclideanVec_sq (d₁ d₂ : ℕ) (M : Matrix (Fin d₁) (Fin d₂) ℝ) :
    ‖matrixToEuclideanVec d₁ d₂ M‖ ^ 2 = frobInner M M := by
  rw [← real_inner_self_eq_norm_sq, inner_matrixToEuclideanVec]

end Vectorization

end TwoDirectional2DPCA

/-! ### 4. Concrete `[Nontrivial]` witnesses -/

section Witnesses

/-- Asymmetric rank-1 `Fin 2 × Fin 2` witness separating `PaperLib.Matrix.colScatter` and
`PaperLib.Matrix.rowScatter`: `colScatter A` uniquely selects `e₀` on the left while `rowScatter A`
uniquely selects `e₁` on the right (attaining projected scatter `2` and exact reconstruction),
whereas swapping them or reusing either eigenvector on both sides annihilates `Zᵀ * M * Y = 0`. -/
theorem exists_nontrivial_twoDimPCA_asymmetric_rankOne_separation :
    ∃ (A : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ)
      (UCol URow : Matrix (Fin 2) (Fin 2) ℝ) (lamCol lamRow : Fin 2 → ℝ),
      colScatter A ≠ rowScatter A ∧
      IsSortedEigenDecomp (colScatter A) lamCol UCol ∧
      IsSortedEigenDecomp (rowScatter A) lamRow URow ∧
      let Zopt := topEigFrame UCol (by norm_num : 1 ≤ 2)
      let Yopt := topEigFrame URow (by norm_num : 1 ≤ 2)
      Zopt.IsOrthonormalFrame ∧ Yopt.IsOrthonormalFrame ∧
      ∑ c, frobInner (twoDimPCAProj Zopt Yopt (centeredMatrices A c))
        (twoDimPCAProj Zopt Yopt (centeredMatrices A c)) = 2 ∧
      (∀ c, Zopt * twoDimPCAProj Zopt Yopt (centeredMatrices A c) * Yoptᵀ =
        centeredMatrices A c) ∧
      (∀ c, twoDimPCAProj Yopt Zopt (centeredMatrices A c) = 0) ∧
      (∀ c, twoDimPCAProj Zopt Zopt (centeredMatrices A c) = 0) ∧
      (∀ c, twoDimPCAProj Yopt Yopt (centeredMatrices A c) = 0) := by
  let A : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun c ↦
    Matrix.of fun i j ↦
      if c = 0 then (if i = 0 ∧ j = 1 then 2 else 1)
      else (if i = 0 ∧ j = 1 then 0 else 1)
  let UCol : Matrix (Fin 2) (Fin 2) ℝ := 1
  let URow : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 0 else 1
  let lamCol : Fin 2 → ℝ := ![2, 0]
  let lamRow : Fin 2 → ℝ := ![2, 0]
  have hmean : meanMatrix A = Matrix.of fun _ _ ↦ (1 : ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, meanMatrix_apply]
  have hcent0 : centeredMatrices A 0 = Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, centeredMatrices_apply]; norm_num
  have hcent1 : centeredMatrices A 1 = Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then -1 else 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, centeredMatrices_apply]
  have hcol : colScatter A = Matrix.diagonal ![2, 0] := by
    rw [colScatter_def, Fin.sum_univ_two, hcent0, hcent1]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply]; norm_num
  have hrow : rowScatter A = Matrix.diagonal ![0, 2] := by
    rw [rowScatter_def, Fin.sum_univ_two, hcent0, hcent1]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Function.swap]; norm_num
  have hne : colScatter A ≠ rowScatter A := by
    intro h
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h
    rw [hcol, hrow] at h00
    norm_num at h00
  have hUCol : UCol ∈ orthogonalGroup (Fin 2) ℝ := by simp [UCol]
  have hURow : URow ∈ orthogonalGroup (Fin 2) ℝ := by
    rw [mem_orthogonalGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [URow, Matrix.mul_apply, Fin.sum_univ_two]
  have hanti : Antitone lamCol := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [lamCol]
  have heigCol : IsSortedEigenDecomp (colScatter A) lamCol UCol := by
    rw [isSortedEigenDecomp_iff]
    refine ⟨hUCol, hanti, ?_⟩
    rw [hcol]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [UCol, lamCol]
  have heigRow : IsSortedEigenDecomp (rowScatter A) lamRow URow := by
    rw [isSortedEigenDecomp_iff]
    refine ⟨hURow, hanti, ?_⟩
    rw [hrow]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [URow, lamRow, Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨A, UCol, URow, lamCol, lamRow, hne, heigCol, heigRow, ?_⟩
  dsimp only
  refine ⟨isOrthonormalFrame_topEigFrame hUCol _, isOrthonormalFrame_topEigFrame hURow _, ?_, ?_,
    ?_, ?_, ?_⟩
  · simp only [Fin.sum_univ_two, frobInner_eq_sum, twoDimPCAProj_apply, topEigFrame_apply,
      Fin.sum_univ_one]
    rw [hcent0, hcent1]
    simp [UCol, URow]
    norm_num
  · intro c
    obtain rfl | rfl : c = 0 ∨ c = 1 := by fin_cases c <;> simp
    · rw [hcent0]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [twoDimPCAProj_apply, topEigFrame_apply, UCol, URow, Matrix.mul_apply,
          Matrix.one_apply, Fin.sum_univ_two]
    · rw [hcent1]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [twoDimPCAProj_apply, topEigFrame_apply, UCol, URow, Matrix.mul_apply,
          Matrix.one_apply, Fin.sum_univ_two]
  · intro c
    obtain rfl | rfl : c = 0 ∨ c = 1 := by fin_cases c <;> simp
    · rw [hcent0]; ext i j; fin_cases i; fin_cases j;
        simp [twoDimPCAProj_apply, topEigFrame_apply, UCol, URow, Fin.sum_univ_two]
    · rw [hcent1]; ext i j; fin_cases i; fin_cases j;
        simp [twoDimPCAProj_apply, topEigFrame_apply, UCol, URow, Fin.sum_univ_two]
  · intro c
    obtain rfl | rfl : c = 0 ∨ c = 1 := by fin_cases c <;> simp
    · rw [hcent0]; ext i j; fin_cases i; fin_cases j;
        simp [twoDimPCAProj_apply, topEigFrame_apply, UCol, Fin.sum_univ_two]
    · rw [hcent1]; ext i j; fin_cases i; fin_cases j;
        simp [twoDimPCAProj_apply, topEigFrame_apply, UCol, Fin.sum_univ_two]
  · intro c
    obtain rfl | rfl : c = 0 ∨ c = 1 := by fin_cases c <;> simp
    · rw [hcent0]; ext i j; fin_cases i; fin_cases j;
        simp [twoDimPCAProj_apply, topEigFrame_apply, URow, Fin.sum_univ_two]
    · rw [hcent1]; ext i j; fin_cases i; fin_cases j;
        simp [twoDimPCAProj_apply, topEigFrame_apply, URow, Fin.sum_univ_two]

/-- Non-degenerate `Fin 4 × Fin 2` rectangular PCA variance witness with full-rank correlated
scatter matrix `[[104, 72], [72, 146]]`, strictly decreasing positive eigenvalues `[200, 50]`,
strict explained variance ratio `4/5` at `k = 1`, and strict suboptimality of coordinate frames. -/
private theorem exists_nontrivial_rectPCA_variance_witness :
    ∃ (X : Matrix (Fin 4) (Fin 2) ℝ) (U : Matrix (Fin 2) (Fin 2) ℝ) (lam : Fin 2 → ℝ),
      (sampleScatterMatrix X).PosSemidef ∧
      sampleScatterMatrix X 0 1 ≠ 0 ∧
      IsSortedEigenDecomp (sampleScatterMatrix X) lam U ∧
      StrictAnti lam ∧
      explainedVarianceRatio (sampleScatterMatrix X) lam 1 = (4 : ℝ) / 5 ∧
      explainedVarianceRatio (sampleScatterMatrix X) lam 2 = 1 ∧
      let Vopt := topEigFrame U (by norm_num : 1 ≤ 2)
      let Vstd : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
      Vopt.IsOrthonormalFrame ∧ Vstd.IsOrthonormalFrame ∧
      (Vstdᵀ * sampleScatterMatrix X * Vstd).trace <
        (Voptᵀ * sampleScatterMatrix X * Vopt).trace := by
  let X : Matrix (Fin 4) (Fin 2) ℝ := Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 => 7 | 0, 1 => 10
    | 1, 0 => -5 | 1, 1 => -6
    | 2, 0 => -3 | 2, 1 => 5
    | _, 0 => 5 | _, _ => -1
  let U : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then (3 : ℝ) / 5 else -((4 : ℝ) / 5))
    else (if j = 0 then (4 : ℝ) / 5 else (3 : ℝ) / 5)
  let lam : Fin 2 → ℝ := ![200, 50]
  have hS : sampleScatterMatrix X = Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then (104 : ℝ) else 72)
      else (if j = 0 then 72 else 146) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [X, sampleScatterMatrix_apply, centerCols_apply, ProbabilityTheory.centerVec_apply,
        ProbabilityTheory.sampleMean_apply, Fin.sum_univ_four] <;> norm_num
  have hU : U ∈ orthogonalGroup (Fin 2) ℝ := by
    rw [mem_orthogonalGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [U, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hanti : Antitone lam := by
    intro i j hij
    fin_cases i
    · fin_cases j <;> norm_num [lam]
    · fin_cases j
      · exact absurd hij (by decide)
      · norm_num [lam]
  have hstrict : StrictAnti lam := by
    intro i j hij
    fin_cases i
    · fin_cases j
      · exact absurd hij (by decide)
      · norm_num [lam]
    · fin_cases j <;> exact absurd hij (by decide)
  have hdecomp : sampleScatterMatrix X = U * Matrix.diagonal lam * Uᵀ := by
    rw [hS]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [U, lam, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have heig : IsSortedEigenDecomp (sampleScatterMatrix X) lam U :=
    isSortedEigenDecomp_iff.mpr ⟨hU, hanti, hdecomp⟩
  have htr : (sampleScatterMatrix X).trace = 250 := by
    rw [hS]
    simp [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]
    norm_num
  refine ⟨X, U, lam, posSemidef_sampleScatterMatrix X, by rw [hS]; norm_num, heig, hstrict, ?_, ?_,
    ?_⟩
  · rw [explainedVarianceRatio_eq_div, htr]
    have hfilt : Finset.univ.filter (fun j : Fin 2 ↦ j.val < 1) = {0} := by
      ext j; fin_cases j <;> simp
    rw [hfilt, Finset.sum_singleton]
    simp [lam]; norm_num
  · exact IsSortedEigenDecomp.explainedVarianceRatio_self heig (by rw [htr]; norm_num)
  · dsimp only
    have hVstd :
        (Matrix.of (fun (i : Fin 2) (_ : Fin 1) ↦
          if i = 0 then (1 : ℝ) else 0)).IsOrthonormalFrame := by
      rw [isOrthonormalFrame_iff]
      ext i j
      fin_cases i; fin_cases j; simp [Matrix.mul_apply]
    refine ⟨isOrthonormalFrame_topEigFrame hU _, hVstd, ?_⟩
    rw [IsSortedEigenDecomp.trace_topEigFrame_eq_sum_top_eigenvalues heig (by norm_num : 1 ≤ 2)]
    rw [hS]
    simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two, lam]; norm_num

/-- Non-degenerate full-rank `(2D)²PCA` variance witness on `Fin 2 → Matrix (Fin 2) (Fin 2) ℝ`:
distinct positive-definite scatter matrices `colScatter A ≠ rowScatter A` with shared sorted
eigenvalues `[8, 2]`, where the optimal `(1, 1)` frames attain the Ky Fan bound `8` out of total
scatter `10` while any misaligned frame pair falls strictly short. -/
private theorem exists_nontrivial_twoDimPCA_variance_witness :
    ∃ (A : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ)
      (UCol URow : Matrix (Fin 2) (Fin 2) ℝ) (lamCol lamRow : Fin 2 → ℝ),
      colScatter A ≠ rowScatter A ∧
      (colScatter A).PosDef ∧ (rowScatter A).PosDef ∧
      IsSortedEigenDecomp (colScatter A) lamCol UCol ∧
      IsSortedEigenDecomp (rowScatter A) lamRow URow ∧
      StrictAnti lamCol ∧ StrictAnti lamRow ∧
      let Zopt := topEigFrame UCol (by norm_num : 1 ≤ 2)
      let Yopt := topEigFrame URow (by norm_num : 1 ≤ 2)
      let Zalt := Matrix.of fun (i : Fin 2) (_ : Fin 1) ↦ if i = 0 then -((4 : ℝ) / 5) else 3 / 5
      Zopt.IsOrthonormalFrame ∧ Yopt.IsOrthonormalFrame ∧ Zalt.IsOrthonormalFrame ∧
      ∑ c, frobInner (twoDimPCAProj Zopt Yopt (centeredMatrices A c))
        (twoDimPCAProj Zopt Yopt (centeredMatrices A c)) = 8 ∧
      (colScatter A).trace = 10 ∧
      ∑ c, frobInner (twoDimPCAProj Zalt Yopt (centeredMatrices A c))
        (twoDimPCAProj Zalt Yopt (centeredMatrices A c)) <
      ∑ c, frobInner (twoDimPCAProj Zopt Yopt (centeredMatrices A c))
        (twoDimPCAProj Zopt Yopt (centeredMatrices A c)) := by
  let UCol : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then (3 : ℝ) / 5 else -((4 : ℝ) / 5))
    else (if j = 0 then (4 : ℝ) / 5 else (3 : ℝ) / 5)
  let C0 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then (6 : ℝ) / 5 else -((4 : ℝ) / 5))
    else (if j = 0 then (8 : ℝ) / 5 else (3 : ℝ) / 5)
  let A : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun c ↦
    if c = 0 then C0 else -C0
  let URow : Matrix (Fin 2) (Fin 2) ℝ := 1
  let lam : Fin 2 → ℝ := ![8, 2]
  have hmean : meanMatrix A = 0 := by
    ext i j
    simp [A, meanMatrix_apply, Fin.sum_univ_two]
  have hcent0 : centeredMatrices A 0 = C0 := by
    ext i j
    simp [A, centeredMatrices_apply]
  have hcent1 : centeredMatrices A 1 = -C0 := by
    ext i j
    simp [A, centeredMatrices_apply]
  have hcol : colScatter A = UCol * Matrix.diagonal lam * UColᵀ := by
    rw [colScatter_def, Fin.sum_univ_two, hcent0, hcent1]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [C0, UCol, lam, Matrix.mul_apply, Function.swap] <;> norm_num
  have hrow : rowScatter A = Matrix.diagonal lam := by
    rw [rowScatter_def, Fin.sum_univ_two, hcent0, hcent1]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [C0, lam, Matrix.mul_apply, Function.swap] <;> norm_num
  have hne : colScatter A ≠ rowScatter A := by
    intro h
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1) h
    rw [hcol, hrow] at h01
    simp [UCol, lam, Matrix.mul_apply, Fin.sum_univ_two] at h01
    norm_num at h01
  have hUCol : UCol ∈ orthogonalGroup (Fin 2) ℝ := by
    rw [mem_orthogonalGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [UCol, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hURow : URow ∈ orthogonalGroup (Fin 2) ℝ := by simp [URow]
  have hcol_pd : (colScatter A).PosDef := by
    rw [hcol]
    have hd : (Matrix.diagonal lam).PosDef :=
      PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num [lam]
    have hu : IsUnit UCol := by
      rw [isUnit_iff_isUnit_det]
      have hdet : UCol.det = 1 := by simp [UCol, Matrix.det_fin_two]; norm_num
      rw [hdet]; exact isUnit_one
    simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      (Matrix.IsUnit.posDef_star_right_conjugate_iff hu (x := Matrix.diagonal lam)).mpr hd
  have hrow_pd : (rowScatter A).PosDef := by
    rw [hrow]
    exact PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num [lam]
  have hanti : Antitone lam := by
    intro i j hij
    fin_cases i
    · fin_cases j <;> norm_num [lam]
    · fin_cases j
      · exact absurd hij (by decide)
      · norm_num [lam]
  have hstrict : StrictAnti lam := by
    intro i j hij
    fin_cases i
    · fin_cases j
      · exact absurd hij (by decide)
      · norm_num [lam]
    · fin_cases j <;> exact absurd hij (by decide)
  have heigCol : IsSortedEigenDecomp (colScatter A) lam UCol :=
    isSortedEigenDecomp_iff.mpr ⟨hUCol, hanti, hcol⟩
  have heigRow : IsSortedEigenDecomp (rowScatter A) lam URow :=
    isSortedEigenDecomp_iff.mpr ⟨hURow, hanti, by rw [hrow]; simp [URow]⟩
  refine ⟨A, UCol, URow, lam, lam, hne, hcol_pd, hrow_pd, heigCol, heigRow, hstrict, hstrict, ?_⟩
  dsimp only
  have hZalt : (Matrix.of fun (i : Fin 2) (_ : Fin 1) ↦
      if i = 0 then -((4 : ℝ) / 5) else 3 / 5).IsOrthonormalFrame := by
    rw [isOrthonormalFrame_iff]
    ext i j
    fin_cases i; fin_cases j; simp [Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  refine ⟨isOrthonormalFrame_topEigFrame hUCol _, isOrthonormalFrame_topEigFrame hURow _, hZalt,
    ?_, ?_, ?_⟩
  · simp only [Fin.sum_univ_two, frobInner_eq_sum, twoDimPCAProj_apply, topEigFrame_apply,
      Fin.sum_univ_one]
    rw [hcent0, hcent1]
    simp [UCol, URow, C0]
    norm_num
  · rw [IsSortedEigenDecomp.trace_eq_sum heigCol, Fin.sum_univ_two]
    norm_num [lam]
  · simp only [Fin.sum_univ_two, frobInner_eq_sum, twoDimPCAProj_apply, topEigFrame_apply,
      Fin.sum_univ_one]
    rw [hcent0, hcent1]
    simp [UCol, URow, C0]
    norm_num

end Witnesses

end PaperLib.Matrix
