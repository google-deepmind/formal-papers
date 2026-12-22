module

public import PaperLib.LinearAlgebra.Matrix.BlockBorder
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Data.Matrix.ColumnRowPartitioned

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Matrix.Mul
import TauCeti.LinearAlgebra.Matrix.PosSemidef

/-!
# Bordered Gram Matrices, Orthogonal Projections, and Collinearity

Linear-algebraic and Schur-complement inflation calculus for bordering a real design matrix
`H : Matrix m n ℝ` by an additional column `c : m → ℝ` via `fromCols H (replicateCol Unit c)`:

1. **Gram and bordered Gram matrices (`Matrix.colGram`, `Matrix.borderedGram`)**:
   identification `borderedGram H c = blockBorder (colGram H) (Hᵀ *ᵥ c) (c ⬝ᵥ c)`, symmetry,
   positive semidefiniteness, and sharp positive-definiteness characterizations via column linear
   independence and positivity of the scalar Schur complement
   `S = c ⬝ᵥ c - (Hᵀ *ᵥ c) ⬝ᵥ ((colGram H)⁻¹ *ᵥ (Hᵀ *ᵥ c))`.
2. **Least-squares coefficients and orthogonal projectors (`Matrix.lsCoeffs`,
   `Matrix.colProjMatrix`, `Matrix.orthProjMatrix`)**:
   explicit projector matrices `P = H * (colGram H)⁻¹ * Hᵀ` and `Q = 1 - P`, idempotence,
   symmetry, Pythagorean orthogonality between `H *ᵥ lsCoeffs H c` and `c - H *ᵥ lsCoeffs H c`,
   exact norm identities, and collapse when `c` lies in the column space of `H`.
3. **Covariance inflation, trace dilution, and collinearity (`Matrix.collinearityCoeff`)**:
   rank-1 outer-product formula, Loewner positive-semidefiniteness on arbitrary coordinate
   subblocks, exact trace inflation `(‖ξ‖² + 1) / (d * (1 - ζ²))`, collinearity bounds
   `0 ≤ ζ² ≤ 1`, added-parameter variance lower bound `1 / S ≥ 1 / d`, single-column squared
   correlation upper bound `r_j² ≤ ζ²`, and the `ζ² < 1 / 2` proxy bound.
4. **Non-vacuity and sharpness witnesses**: explicit full-rank and collinear witnesses over `ℝ`.

## Main declarations

* `Matrix.colGram`, `Matrix.borderedGram`, `Matrix.borderedGram_eq_blockBorder`,
  `Matrix.colGram_posDef_iff_linearIndependent`, `Matrix.borderedGram_posDef_iff`.
* `Matrix.lsCoeffs`, `Matrix.colProjMatrix`, `Matrix.orthProjMatrix`,
  `Matrix.dotProduct_colProj_orthProj_eq_zero`, `Matrix.dotProduct_orthProj_self`,
  `Matrix.dotProduct_orthProjMatrix_mulVec_self`, `Matrix.schurComplement_colGram_eq_zero_iff`.
* `Matrix.toBlocks₁₁_inv_borderedGram_sub`, `Matrix.toBlocks₁₁_inv_borderedGram_sub_posSemidef`,
  `Matrix.submatrix_toBlocks₁₁_inv_borderedGram_sub_posSemidef`,
  `Matrix.trace_inv_borderedGram_sub`, `Matrix.trace_inv_colGram_lt_trace_inv_borderedGram`,
  `Matrix.sqrt_trace_inv_colGram_lt`, `Matrix.collinearityCoeff`,
  `Matrix.collinearityCoeff_nonneg`, `Matrix.collinearityCoeff_le_one`,
  `Matrix.schurComplement_eq_mul_one_sub_collinearityCoeff`,
  `Matrix.trace_inv_borderedGram_sub_eq_collinearityCoeff`,
  `Matrix.collinearityCoeff_pos_of_transpose_mulVec_ne_zero`,
  `Matrix.collinearityCoeff_smul_col_eq_one`, `Matrix.inv_borderedGram_last_ge_inv_dotProduct`,
  `Matrix.sq_dotProduct_col_le_collinearityCoeff`,
  `Matrix.trace_inv_borderedGram_sub_lt_of_collinearityCoeff_lt_half`,
  `Matrix.exists_borderedGram_witnesses`.

## References

* Carlos Caravaca Gallego, Pini Gurfil, Hector Rotstein, *Geometric Analysis of Doppler-Based
  Navigation with Low Earth Orbit Satellites*, arXiv:2609.11296 (2026) (source licensed under CC
  BY 4.0).
-/

public section

noncomputable section

open scoped Matrix

namespace Matrix

private theorem dotProduct_self_nonneg {m : Type*} [Fintype m] (v : m → ℝ) :
    0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v i)

private theorem dotProduct_self_eq_zero_iff {m : Type*} [Fintype m] (v : m → ℝ) :
    v ⬝ᵥ v = 0 ↔ v = 0 := by
  rw [dotProduct, Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ mul_self_nonneg (v i))]
  simp [funext_iff]

private theorem dotProduct_self_pos_iff {m : Type*} [Fintype m] (v : m → ℝ) :
    0 < v ⬝ᵥ v ↔ v ≠ 0 :=
  ⟨fun h h0 ↦ by simp [h0] at h,
    fun h ↦ lt_of_le_of_ne (dotProduct_self_nonneg v)
      fun h0 ↦ h ((dotProduct_self_eq_zero_iff v).mp h0.symm)⟩

private theorem dotProduct_sq_le_mul_self {m : Type*} [Fintype m] (u v : m → ℝ) :
    (u ⬝ᵥ v) ^ 2 ≤ (u ⬝ᵥ u) * (v ⬝ᵥ v) := by
  have hquad : 0 ≤ ((v ⬝ᵥ v) • u - (u ⬝ᵥ v) • v) ⬝ᵥ ((v ⬝ᵥ v) • u - (u ⬝ᵥ v) • v) :=
    dotProduct_self_nonneg _
  have hexp :
      ((v ⬝ᵥ v) • u - (u ⬝ᵥ v) • v) ⬝ᵥ ((v ⬝ᵥ v) • u - (u ⬝ᵥ v) • v) =
        (v ⬝ᵥ v) * ((u ⬝ᵥ u) * (v ⬝ᵥ v) - (u ⬝ᵥ v) ^ 2) := by
    simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      dotProduct_comm v u]
    ring
  rcases eq_or_lt_of_le (dotProduct_self_nonneg v) with hv0 | hvpos
  · have hvz : v = 0 := (dotProduct_self_eq_zero_iff v).mp hv0.symm
    simp [hvz]
  · nlinarith

private theorem mulVec_dotProduct_eq_transpose {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (x : n → ℝ) (y : m → ℝ) :
    (A *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (Aᵀ *ᵥ y) := by
  simp only [dotProduct, mulVec, transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  ring

private theorem mulVec_assoc_pair {m n p : Type*} [Fintype n] [Fintype p]
    (A : Matrix m n ℝ) (B : Matrix n p ℝ) (x : p → ℝ) :
    A *ᵥ (B *ᵥ x) = (A * B) *ᵥ x := by
  rw [mulVec_mulVec]

/-! ### 1. Gram and bordered Gram matrices -/

section GramDefinitions

variable {m n : Type*} [Fintype m]

/-- The real Gram matrix `Hᵀ * H` of a design matrix `H : Matrix m n ℝ`. -/
def colGram (H : Matrix m n ℝ) : Matrix n n ℝ :=
  Hᵀ * H

/-- Definitional equation for `Matrix.colGram`. -/
theorem colGram_def (H : Matrix m n ℝ) : colGram H = Hᵀ * H := by rfl

@[simp, grind =]
theorem colGram_apply (H : Matrix m n ℝ) (i j : n) :
    colGram H i j = (fun r ↦ H r i) ⬝ᵥ (fun r ↦ H r j) := by rfl

/-- The Gram matrix `colGram H` is symmetric. -/
theorem isSymm_colGram (H : Matrix m n ℝ) : (colGram H).IsSymm := by
  rw [IsSymm, colGram_def, transpose_mul, transpose_transpose]

/-- The Gram matrix `colGram H` is Hermitian over `ℝ`. -/
theorem isHermitian_colGram (H : Matrix m n ℝ) : (colGram H).IsHermitian :=
  isHermitian_iff_isSymm.mpr (isSymm_colGram H)

/-- Quadratic form identity `x ⬝ᵥ (colGram H *ᵥ x) = (H *ᵥ x) ⬝ᵥ (H *ᵥ x)`. -/
theorem dotProduct_colGram_mulVec [Fintype n] (H : Matrix m n ℝ) (x : n → ℝ) :
    x ⬝ᵥ (colGram H *ᵥ x) = (H *ᵥ x) ⬝ᵥ (H *ᵥ x) := by
  rw [colGram_def, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

/-- The Gram matrix `colGram H` is always positive semidefinite. -/
theorem colGram_posSemidef [Finite n] (H : Matrix m n ℝ) : (colGram H).PosSemidef := by
  cases nonempty_fintype n
  refine PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_colGram H) fun x ↦ ?_
  rw [star_trivial, dotProduct_colGram_mulVec]
  exact dotProduct_self_nonneg (H *ᵥ x)

/-- Submatrix congruence for `colGram` along a column equivalence `e : n' ≃ n`. -/
theorem colGram_submatrix_equiv {n' : Type*} (H : Matrix m n ℝ) (e : n' ≃ n) :
    colGram (H.submatrix id e) = (colGram H).submatrix e e := by
  ext i j
  rfl

/-- The bordered Gram matrix
`(fromCols H (replicateCol Unit c))ᵀ * fromCols H (replicateCol Unit c)` obtained by appending a
single column `c` to `H`. -/
def borderedGram (H : Matrix m n ℝ) (c : m → ℝ) : Matrix (n ⊕ Unit) (n ⊕ Unit) ℝ :=
  (fromCols H (replicateCol Unit c))ᵀ * fromCols H (replicateCol Unit c)

/-- Definitional equation for `Matrix.borderedGram`. -/
theorem borderedGram_def (H : Matrix m n ℝ) (c : m → ℝ) :
    borderedGram H c = (fromCols H (replicateCol Unit c))ᵀ * fromCols H (replicateCol Unit c) := by
  rfl

/-- Block-bordered decomposition of `borderedGram H c`: its `(1,1)` block is `colGram H`, its
border vector is `Hᵀ *ᵥ c`, and its `(2,2)` scalar entry is `c ⬝ᵥ c`. -/
theorem borderedGram_eq_blockBorder [Finite n] (H : Matrix m n ℝ) (c : m → ℝ) :
    borderedGram H c = blockBorder (colGram H) (Hᵀ *ᵥ c) (c ⬝ᵥ c) := by
  cases nonempty_fintype n
  ext (i | i) (j | j)
  · simp [borderedGram_def, colGram_def, Matrix.mul_apply]
  · simp [borderedGram_def, mulVec, dotProduct, Matrix.mul_apply]
  · simp [borderedGram_def, mulVec, dotProduct, Matrix.mul_apply, mul_comm]
  · simp [borderedGram_def, dotProduct, Matrix.mul_apply]

/-- The bordered Gram matrix `borderedGram H c` is always positive semidefinite. -/
theorem borderedGram_posSemidef [Finite n] (H : Matrix m n ℝ) (c : m → ℝ) :
    (borderedGram H c).PosSemidef := by
  cases nonempty_fintype n
  have h : borderedGram H c = colGram (fromCols H (replicateCol Unit c)) := by rfl
  rw [h]
  exact colGram_posSemidef (fromCols H (replicateCol Unit c))

/-- `colGram H` is positive definite if and only if the columns of `H` are linearly independent.
-/
theorem colGram_posDef_iff_linearIndependent [Finite n] (H : Matrix m n ℝ) :
    (colGram H).PosDef ↔ LinearIndependent ℝ (fun j : n ↦ (fun i : m ↦ H i j)) := by
  cases nonempty_fintype n
  rw [Fintype.linearIndependent_iff]
  refine ⟨fun h a ha i ↦ by_contra fun hai ↦ ?_, fun h ↦ ?_⟩
  · have ha0 : a ≠ 0 := fun h0 ↦ hai (congrFun h0 i)
    have hpos := h.dotProduct_mulVec_pos ha0
    rw [star_trivial, dotProduct_colGram_mulVec] at hpos
    have hmul : H *ᵥ a = 0 := by
      ext r
      simpa [mulVec, dotProduct, mul_comm] using congrFun ha r
    rw [hmul, dotProduct_zero] at hpos
    exact lt_irrefl 0 hpos
  · refine PosDef.of_dotProduct_mulVec_pos (isHermitian_colGram H) fun a ha ↦ ?_
    rw [star_trivial, dotProduct_colGram_mulVec]
    refine (dotProduct_self_pos_iff (H *ᵥ a)).mpr fun hmul ↦ ha (funext (h a ?_))
    ext r
    simpa [mulVec, dotProduct, mul_comm] using congrFun hmul r

end GramDefinitions

/-! ### 2. Least-squares projection and Schur complement -/

section LeastSquaresAndProjection

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- Least-squares coefficient vector `(colGram H)⁻¹ *ᵥ (Hᵀ *ᵥ c)` minimizing `‖c - H *ᵥ x‖²`.
-/
def lsCoeffs (H : Matrix m n ℝ) (c : m → ℝ) : n → ℝ :=
  (colGram H)⁻¹ *ᵥ (Hᵀ *ᵥ c)

/-- Definitional equation for `Matrix.lsCoeffs`. -/
theorem lsCoeffs_def (H : Matrix m n ℝ) (c : m → ℝ) :
    lsCoeffs H c = (colGram H)⁻¹ *ᵥ (Hᵀ *ᵥ c) := by rfl

/-- The orthogonal projection matrix `H * (colGram H)⁻¹ * Hᵀ` onto the column space of `H`. -/
def colProjMatrix (H : Matrix m n ℝ) : Matrix m m ℝ :=
  H * (colGram H)⁻¹ * Hᵀ

/-- Definitional equation for `Matrix.colProjMatrix`. -/
theorem colProjMatrix_def (H : Matrix m n ℝ) :
    colProjMatrix H = H * (colGram H)⁻¹ * Hᵀ := by rfl

/-- The complementary orthogonal projector `1 - H * (colGram H)⁻¹ * Hᵀ` onto `col(H)ᗮ`. -/
def orthProjMatrix [DecidableEq m] (H : Matrix m n ℝ) : Matrix m m ℝ :=
  1 - colProjMatrix H

/-- Definitional equation for `Matrix.orthProjMatrix`. -/
theorem orthProjMatrix_def [DecidableEq m] (H : Matrix m n ℝ) :
    orthProjMatrix H = 1 - colProjMatrix H := by rfl

/-- Normal equations `colGram H *ᵥ lsCoeffs H c = Hᵀ *ᵥ c` when `colGram H` is positive
definite. -/
theorem colGram_mulVec_lsCoeffs {H : Matrix m n ℝ} (hH : (colGram H).PosDef) (c : m → ℝ) :
    colGram H *ᵥ lsCoeffs H c = Hᵀ *ᵥ c := by
  have hdet : IsUnit (colGram H).det := (isUnit_iff_isUnit_det _).mp hH.isUnit
  rw [lsCoeffs_def, mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec]

/-- Normal-equation orthogonality `Hᵀ *ᵥ (c - H *ᵥ lsCoeffs H c) = 0`. -/
theorem transpose_mulVec_sub_mulVec_lsCoeffs {H : Matrix m n ℝ} (hH : (colGram H).PosDef)
    (c : m → ℝ) :
    Hᵀ *ᵥ (c - H *ᵥ lsCoeffs H c) = 0 := by
  rw [mulVec_sub, mulVec_mulVec, ← colGram_def, colGram_mulVec_lsCoeffs hH c, sub_self]

/-- Multiplying `colProjMatrix H` on the right by `H` recovers `H` when `(colGram H).PosDef`.
-/
theorem colProjMatrix_mul {H : Matrix m n ℝ} (hH : (colGram H).PosDef) :
    colProjMatrix H * H = H := by
  have hdet : IsUnit (colGram H).det := (isUnit_iff_isUnit_det _).mp hH.isUnit
  rw [colProjMatrix_def, Matrix.mul_assoc (H * (colGram H)⁻¹) Hᵀ H, ← colGram_def,
    Matrix.mul_assoc H (colGram H)⁻¹ (colGram H), nonsing_inv_mul _ hdet, Matrix.mul_one]

/-- `colProjMatrix H` is symmetric. -/
theorem transpose_colProjMatrix (H : Matrix m n ℝ) :
    (colProjMatrix H)ᵀ = colProjMatrix H := by
  rw [colProjMatrix_def, transpose_mul, transpose_mul, transpose_transpose,
    transpose_nonsing_inv, (isSymm_colGram H).eq, Matrix.mul_assoc]

/-- `colProjMatrix H` is idempotent when `(colGram H).PosDef`. -/
theorem colProjMatrix_mul_self {H : Matrix m n ℝ} (hH : (colGram H).PosDef) :
    colProjMatrix H * colProjMatrix H = colProjMatrix H := by
  calc
    colProjMatrix H * colProjMatrix H
      = (colProjMatrix H * H) * (colGram H)⁻¹ * Hᵀ := by
          simp only [colProjMatrix_def, Matrix.mul_assoc]
    _ = colProjMatrix H := by
          rw [colProjMatrix_mul hH, colProjMatrix_def]

/-- Applying `colProjMatrix H` to `c` produces `H *ᵥ lsCoeffs H c`. -/
theorem colProjMatrix_mulVec_eq (H : Matrix m n ℝ) (c : m → ℝ) :
    colProjMatrix H *ᵥ c = H *ᵥ lsCoeffs H c := by
  rw [colProjMatrix_def, lsCoeffs_def, ← mulVec_mulVec, ← mulVec_mulVec]

/-- Applying `orthProjMatrix H` to `c` produces the residual `c - H *ᵥ lsCoeffs H c`. -/
theorem orthProjMatrix_mulVec_eq [DecidableEq m] (H : Matrix m n ℝ) (c : m → ℝ) :
    orthProjMatrix H *ᵥ c = c - H *ᵥ lsCoeffs H c := by
  rw [orthProjMatrix_def, sub_mulVec, one_mulVec, colProjMatrix_mulVec_eq]

/-- `orthProjMatrix H` is symmetric. -/
theorem transpose_orthProjMatrix [DecidableEq m] (H : Matrix m n ℝ) :
    (orthProjMatrix H)ᵀ = orthProjMatrix H := by
  rw [orthProjMatrix_def, transpose_sub, transpose_one, transpose_colProjMatrix]

/-- `orthProjMatrix H` is idempotent when `(colGram H).PosDef`. -/
theorem orthProjMatrix_mul_self [DecidableEq m] {H : Matrix m n ℝ} (hH : (colGram H).PosDef) :
    orthProjMatrix H * orthProjMatrix H = orthProjMatrix H := by
  rw [orthProjMatrix_def, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, Matrix.one_mul,
    Matrix.mul_one, Matrix.one_mul, colProjMatrix_mul_self hH]
  abel

/-- Every vector in the column space of `H` is orthogonal to the residual `c - H *ᵥ lsCoeffs H c`.
-/
theorem dotProduct_mulVec_sub_mulVec_lsCoeffs {H : Matrix m n ℝ} (hH : (colGram H).PosDef)
    (x : n → ℝ) (c : m → ℝ) :
    (H *ᵥ x) ⬝ᵥ (c - H *ᵥ lsCoeffs H c) = 0 := by
  rw [mulVec_dotProduct_eq_transpose, transpose_mulVec_sub_mulVec_lsCoeffs hH c, dotProduct_zero]

/-- Pythagorean orthogonality between the projection `H *ᵥ lsCoeffs H c` and residual
`c - H *ᵥ lsCoeffs H c`. -/
theorem dotProduct_colProj_orthProj_eq_zero {H : Matrix m n ℝ} (hH : (colGram H).PosDef)
    (c : m → ℝ) :
    (H *ᵥ lsCoeffs H c) ⬝ᵥ (c - H *ᵥ lsCoeffs H c) = 0 :=
  dotProduct_mulVec_sub_mulVec_lsCoeffs hH (lsCoeffs H c) c

/-- Squared Euclidean norm of `H *ᵥ lsCoeffs H c` equals `(Hᵀ *ᵥ c) ⬝ᵥ lsCoeffs H c`. -/
theorem dotProduct_colProj_self {H : Matrix m n ℝ} (hH : (colGram H).PosDef) (c : m → ℝ) :
    (H *ᵥ lsCoeffs H c) ⬝ᵥ (H *ᵥ lsCoeffs H c) = (Hᵀ *ᵥ c) ⬝ᵥ lsCoeffs H c := by
  rw [mulVec_dotProduct_eq_transpose, mulVec_mulVec, ← colGram_def,
    colGram_mulVec_lsCoeffs hH c, dotProduct_comm]

/-- Pythagorean decomposition of `c ⬝ᵥ c` into column-space projection and orthogonal residual. -/
theorem dotProduct_self_eq_colProj_add_orthProj {H : Matrix m n ℝ} (hH : (colGram H).PosDef)
    (c : m → ℝ) :
    c ⬝ᵥ c = (H *ᵥ lsCoeffs H c) ⬝ᵥ (H *ᵥ lsCoeffs H c) +
      (c - H *ᵥ lsCoeffs H c) ⬝ᵥ (c - H *ᵥ lsCoeffs H c) := by
  have hdecomp : c = H *ᵥ lsCoeffs H c + (c - H *ᵥ lsCoeffs H c) := (add_sub_cancel _ _).symm
  nth_rw 1 2 [hdecomp]
  rw [add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_colProj_orthProj_eq_zero hH c,
    dotProduct_comm (c - H *ᵥ lsCoeffs H c) (H *ᵥ lsCoeffs H c),
    dotProduct_colProj_orthProj_eq_zero hH c]
  ring

/-- The scalar Schur complement equals the squared norm
`(c - H *ᵥ lsCoeffs H c) ⬝ᵥ (c - H *ᵥ lsCoeffs H c)` of the orthogonal residual. -/
theorem dotProduct_orthProj_self {H : Matrix m n ℝ} (hH : (colGram H).PosDef) (c : m → ℝ) :
    (c - H *ᵥ lsCoeffs H c) ⬝ᵥ (c - H *ᵥ lsCoeffs H c) =
      schurComplementScalar (colGram H) (Hᵀ *ᵥ c) (c ⬝ᵥ c) := by
  have hpyth := dotProduct_self_eq_colProj_add_orthProj hH c
  have hcol := dotProduct_colProj_self hH c
  rw [schurComplementScalar_def, ← lsCoeffs_def]
  linarith

/-- The scalar Schur complement equals `(orthProjMatrix H *ᵥ c) ⬝ᵥ (orthProjMatrix H *ᵥ c)`. -/
theorem dotProduct_orthProjMatrix_mulVec_self [DecidableEq m] {H : Matrix m n ℝ}
    (hH : (colGram H).PosDef) (c : m → ℝ) :
    (orthProjMatrix H *ᵥ c) ⬝ᵥ (orthProjMatrix H *ᵥ c) =
      schurComplementScalar (colGram H) (Hᵀ *ᵥ c) (c ⬝ᵥ c) := by
  rw [orthProjMatrix_mulVec_eq, dotProduct_orthProj_self hH c]

/-- Nonnegativity of the scalar Schur complement when `(colGram H).PosDef`. -/
theorem schurComplement_colGram_nonneg {H : Matrix m n ℝ} (hH : (colGram H).PosDef)
    (c : m → ℝ) :
    0 ≤ schurComplementScalar (colGram H) (Hᵀ *ᵥ c) (c ⬝ᵥ c) := by
  rw [← dotProduct_orthProj_self hH c]
  exact dotProduct_self_nonneg _

/-- Upper bound `schurComplementScalar (colGram H) (Hᵀ *ᵥ c) (c ⬝ᵥ c) ≤ c ⬝ᵥ c`. -/
theorem schurComplement_colGram_le_dotProduct {H : Matrix m n ℝ} (hH : (colGram H).PosDef)
    (c : m → ℝ) :
    schurComplementScalar (colGram H) (Hᵀ *ᵥ c) (c ⬝ᵥ c) ≤ c ⬝ᵥ c := by
  have hcol : 0 ≤ (Hᵀ *ᵥ c) ⬝ᵥ lsCoeffs H c := by
    rw [← dotProduct_colProj_self hH c]
    exact dotProduct_self_nonneg _
  rw [schurComplementScalar_def, ← lsCoeffs_def]
  linarith

/-- `borderedGram H c` is positive definite if and only if `(colGram H).PosDef` and the scalar
Schur complement is strictly positive. -/
theorem borderedGram_posDef_iff (H : Matrix m n ℝ) (c : m → ℝ) :
    (borderedGram H c).PosDef ↔
      (colGram H).PosDef ∧ 0 < schurComplementScalar (colGram H) (Hᵀ *ᵥ c) (c ⬝ᵥ c) := by
  rw [borderedGram_eq_blockBorder, posDef_blockBorder_iff]

/-- Strict positivity of the scalar Schur complement when `(borderedGram H c).PosDef`. -/
theorem schurComplement_colGram_pos_of_posDef {H : Matrix m n ℝ} {c : m → ℝ}
    (hM : (borderedGram H c).PosDef) :
    0 < schurComplementScalar (colGram H) (Hᵀ *ᵥ c) (c ⬝ᵥ c) :=
  ((borderedGram_posDef_iff H c).mp hM).2

/-- The scalar Schur complement vanishes if and only if `c` lies in the column space of `H`
(`c = H *ᵥ lsCoeffs H c`). -/
theorem schurComplement_colGram_eq_zero_iff {H : Matrix m n ℝ} (hH : (colGram H).PosDef)
    (c : m → ℝ) :
    schurComplementScalar (colGram H) (Hᵀ *ᵥ c) (c ⬝ᵥ c) = 0 ↔ c = H *ᵥ lsCoeffs H c := by
  rw [← dotProduct_orthProj_self hH c, dotProduct_self_eq_zero_iff, sub_eq_zero]

/-- If `c = H *ᵥ x` lies in the column space of `H`, its scalar Schur complement is zero. -/
theorem schurComplement_colGram_mulVec_eq_zero {H : Matrix m n ℝ} (hH : (colGram H).PosDef)
    (x : n → ℝ) :
    schurComplementScalar (colGram H) (Hᵀ *ᵥ (H *ᵥ x)) ((H *ᵥ x) ⬝ᵥ (H *ᵥ x)) = 0 := by
  have hls : lsCoeffs H (H *ᵥ x) = x := by
    have hdet : IsUnit (colGram H).det := (isUnit_iff_isUnit_det _).mp hH.isUnit
    rw [lsCoeffs_def, mulVec_assoc_pair Hᵀ H x, ← colGram_def,
      mulVec_assoc_pair (colGram H)⁻¹ (colGram H) x, nonsing_inv_mul _ hdet, one_mulVec]
  rw [schurComplement_colGram_eq_zero_iff hH, hls]

/-- Appending any column `j` of `H` yields zero scalar Schur complement. -/
theorem schurComplement_colGram_col_eq_zero {H : Matrix m n ℝ} (hH : (colGram H).PosDef)
    (j : n) :
    schurComplementScalar (colGram H) (Hᵀ *ᵥ fun i ↦ H i j)
      ((fun i ↦ H i j) ⬝ᵥ fun i ↦ H i j) = 0 := by
  have hcol : (fun i ↦ H i j) = H *ᵥ (Pi.single j (1 : ℝ)) := by
    ext i
    simp only [mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [hcol]
  exact schurComplement_colGram_mulVec_eq_zero hH (Pi.single j (1 : ℝ))

end LeastSquaresAndProjection

/-! ### 3. Block inverse, covariance inflation, trace dilution, and collinearity -/

section InflationAndCollinearity

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- Exact block inverse of `borderedGram H c` when `(borderedGram H c).PosDef`. -/
theorem inv_borderedGram_eq {H : Matrix m n ℝ} {c : m → ℝ}
    (hM : (borderedGram H c).PosDef) :
    (borderedGram H c)⁻¹ =
      blockBorder
        ((colGram H)⁻¹ + (schurComplementScalar (colGram H) (Hᵀ *ᵥ c) (c ⬝ᵥ c))⁻¹ •
          vecMulVec (lsCoeffs H c) (lsCoeffs H c))
        (-((schurComplementScalar (colGram H) (Hᵀ *ᵥ c) (c ⬝ᵥ c))⁻¹ • lsCoeffs H c))
        (schurComplementScalar (colGram H) (Hᵀ *ᵥ c) (c ⬝ᵥ c))⁻¹ := by
  obtain ⟨hH, hS⟩ := (borderedGram_posDef_iff H c).mp hM
  have hdet : IsUnit (colGram H).det := (isUnit_iff_isUnit_det _).mp hH.isUnit
  rw [borderedGram_eq_blockBorder]
  exact inv_blockBorder_of_isSymm (isSymm_colGram H) hdet (Hᵀ *ᵥ c) hS.ne'

/-- The leading `n × n` covariance block of `(borderedGram H c)⁻¹` equals
`(colGram H)⁻¹ + S⁻¹ • vecMulVec (lsCoeffs H c) (lsCoeffs H c)`. -/
theorem toBlocks₁₁_inv_borderedGram_eq {H : Matrix m n ℝ} {c : m → ℝ}
    (hM : (borderedGram H c).PosDef) :
    (borderedGram H c)⁻¹.toBlocks₁₁ =
      (colGram H)⁻¹ + (schurComplementScalar (colGram H) (Hᵀ *ᵥ c) (c ⬝ᵥ c))⁻¹ •
        vecMulVec (lsCoeffs H c) (lsCoeffs H c) := by
  rw [inv_borderedGram_eq hM, toBlocks₁₁_blockBorder]

/-- Exact rank-1 covariance inflation identity `(borderedGram H c)⁻¹.toBlocks₁₁ - (colGram H)⁻¹ =
S⁻¹ • vecMulVec (lsCoeffs H c) (lsCoeffs H c)`. -/
theorem toBlocks₁₁_inv_borderedGram_sub {H : Matrix m n ℝ} {c : m → ℝ}
    (hM : (borderedGram H c).PosDef) :
    (borderedGram H c)⁻¹.toBlocks₁₁ - (colGram H)⁻¹ =
      (schurComplementScalar (colGram H) (Hᵀ *ᵥ c) (c ⬝ᵥ c))⁻¹ •
        vecMulVec (lsCoeffs H c) (lsCoeffs H c) := by
  rw [toBlocks₁₁_inv_borderedGram_eq hM, add_sub_cancel_left]

/-- Extra-state monotonicity in Loewner order: `(borderedGram H c)⁻¹.toBlocks₁₁ - (colGram H)⁻¹`
is positive semidefinite. -/
theorem toBlocks₁₁_inv_borderedGram_sub_posSemidef {H : Matrix m n ℝ} {c : m → ℝ}
    (hM : (borderedGram H c).PosDef) :
    ((borderedGram H c)⁻¹.toBlocks₁₁ - (colGram H)⁻¹).PosSemidef := by
  rw [toBlocks₁₁_inv_borderedGram_sub hM]
  have hS : 0 ≤ (schurComplementScalar (colGram H) (Hᵀ *ᵥ c) (c ⬝ᵥ c))⁻¹ :=
    inv_nonneg.mpr (schurComplement_colGram_pos_of_posDef hM).le
  have houter : (vecMulVec (lsCoeffs H c) (lsCoeffs H c)).PosSemidef := by
    have hspec : vecMulVec (lsCoeffs H c) (lsCoeffs H c) =
        (replicateRow Unit (lsCoeffs H c))ᵀ * replicateRow Unit (lsCoeffs H c) := by
      ext i j
      simp [vecMulVec_apply, Matrix.mul_apply]
    rw [hspec]
    exact colGram_posSemidef (replicateRow Unit (lsCoeffs H c))
  exact houter.smul hS

/-- Extra-state monotonicity on any coordinate subblock `f : ι → n`:
`submatrix ((borderedGram H c)⁻¹.toBlocks₁₁) f f - submatrix (colGram H)⁻¹ f f` is positive
semidefinite and equals `S⁻¹ • vecMulVec (lsCoeffs H c ∘ f) (lsCoeffs H c ∘ f)`. -/
theorem submatrix_toBlocks₁₁_inv_borderedGram_sub_eq {ι : Type*} {H : Matrix m n ℝ}
    {c : m → ℝ} (hM : (borderedGram H c).PosDef) (f : ι → n) :
    (borderedGram H c)⁻¹.toBlocks₁₁.submatrix f f - (colGram H)⁻¹.submatrix f f =
      (schurComplementScalar (colGram H) (Hᵀ *ᵥ c) (c ⬝ᵥ c))⁻¹ •
        vecMulVec (lsCoeffs H c ∘ f) (lsCoeffs H c ∘ f) := by
  ext i j
  have h := congrArg (fun M : Matrix n n ℝ ↦ M (f i) (f j)) (toBlocks₁₁_inv_borderedGram_sub hM)
  simpa [vecMulVec_apply, Pi.smul_apply, smul_eq_mul] using h

/-- Positive semidefiniteness of covariance inflation on any coordinate subblock `f : ι → n`. -/
theorem submatrix_toBlocks₁₁_inv_borderedGram_sub_posSemidef {ι : Type*}
    {H : Matrix m n ℝ} {c : m → ℝ} (hM : (borderedGram H c).PosDef) (f : ι → n) :
    ((borderedGram H c)⁻¹.toBlocks₁₁.submatrix f f -
      (colGram H)⁻¹.submatrix f f).PosSemidef := by
  have hsub :
      (borderedGram H c)⁻¹.toBlocks₁₁.submatrix f f - (colGram H)⁻¹.submatrix f f =
        ((borderedGram H c)⁻¹.toBlocks₁₁ - (colGram H)⁻¹).submatrix f f := rfl
  rw [hsub]
  exact (toBlocks₁₁_inv_borderedGram_sub_posSemidef hM).submatrix f

/-- Coordinatewise variance monotonicity
`(colGram H)⁻¹ j j ≤ (borderedGram H c)⁻¹ (Sum.inl j) (Sum.inl j)` for every state index
`j : n`. -/
theorem inv_colGram_diag_le_inv_borderedGram {H : Matrix m n ℝ} {c : m → ℝ}
    (hM : (borderedGram H c).PosDef) (j : n) :
    (colGram H)⁻¹ j j ≤ (borderedGram H c)⁻¹ (Sum.inl j) (Sum.inl j) := by
  have hdiag := (toBlocks₁₁_inv_borderedGram_sub_posSemidef hM).diag_nonneg (i := j)
  exact sub_nonneg.mp hdiag

/-- Exact trace inflation identity
`Tr((borderedGram H c)⁻¹) - Tr((colGram H)⁻¹) = (lsCoeffs H c ⬝ᵥ lsCoeffs H c + 1) / S`. -/
theorem trace_inv_borderedGram_sub {H : Matrix m n ℝ} {c : m → ℝ}
    (hM : (borderedGram H c).PosDef) :
    (borderedGram H c)⁻¹.trace - (colGram H)⁻¹.trace =
      (lsCoeffs H c ⬝ᵥ lsCoeffs H c + 1) /
        schurComplementScalar (colGram H) (Hᵀ *ᵥ c) (c ⬝ᵥ c) := by
  set S : ℝ := schurComplementScalar (colGram H) (Hᵀ *ᵥ c) (c ⬝ᵥ c)
  rw [inv_borderedGram_eq hM, trace_blockBorder, trace_add, trace_smul, trace_vecMulVec,
    smul_eq_mul]
  ring

/-- Strict trace inflation `Tr((colGram H)⁻¹) < Tr((borderedGram H c)⁻¹)` whenever
`(borderedGram H c).PosDef`. -/
theorem trace_inv_colGram_lt_trace_inv_borderedGram {H : Matrix m n ℝ} {c : m → ℝ}
    (hM : (borderedGram H c).PosDef) :
    (colGram H)⁻¹.trace < (borderedGram H c)⁻¹.trace := by
  have hS : 0 < schurComplementScalar (colGram H) (Hᵀ *ᵥ c) (c ⬝ᵥ c) :=
    schurComplement_colGram_pos_of_posDef hM
  have hnum : 0 < lsCoeffs H c ⬝ᵥ lsCoeffs H c + 1 := by
    linarith [dotProduct_self_nonneg (lsCoeffs H c)]
  have hpos : 0 < (borderedGram H c)⁻¹.trace - (colGram H)⁻¹.trace := by
    rw [trace_inv_borderedGram_sub hM]
    exact div_pos hnum hS
  linarith

/-- Strict GDOP inflation `√(Tr((colGram H)⁻¹)) < √(Tr((borderedGram H c)⁻¹))` whenever
`(borderedGram H c).PosDef`. -/
theorem sqrt_trace_inv_colGram_lt {H : Matrix m n ℝ} {c : m → ℝ}
    (hM : (borderedGram H c).PosDef) :
    Real.sqrt (colGram H)⁻¹.trace < Real.sqrt (borderedGram H c)⁻¹.trace := by
  have hinv_pd : (colGram H)⁻¹.PosDef := ((borderedGram_posDef_iff H c).mp hM).1.inv
  have hdiag : ∀ j : n, 0 ≤ (colGram H)⁻¹ j j := fun j ↦ by
    have hej : (Pi.single j (1 : ℝ) : n → ℝ) ≠ 0 := by simp
    have hpos := hinv_pd.dotProduct_mulVec_pos hej
    rw [star_trivial] at hpos
    simp only [dotProduct, mulVec, Pi.single_apply, ite_mul, zero_mul, one_mul,
      mul_ite, mul_zero, mul_one, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hpos
    exact hpos.le
  have htr_nonneg : 0 ≤ (colGram H)⁻¹.trace :=
    Finset.sum_nonneg fun j _ ↦ hdiag j
  exact Real.sqrt_lt_sqrt htr_nonneg (trace_inv_colGram_lt_trace_inv_borderedGram hM)

/-- The collinearity coefficient `ζ² = ((Hᵀ *ᵥ c) ⬝ᵥ lsCoeffs H c) / (c ⬝ᵥ c) ∈ [0, 1]` measuring
the squared fraction of `c` lying in `col(H)`. -/
def collinearityCoeff (H : Matrix m n ℝ) (c : m → ℝ) : ℝ :=
  ((Hᵀ *ᵥ c) ⬝ᵥ lsCoeffs H c) / (c ⬝ᵥ c)

/-- Definitional equation for `Matrix.collinearityCoeff`. -/
theorem collinearityCoeff_def (H : Matrix m n ℝ) (c : m → ℝ) :
    collinearityCoeff H c = ((Hᵀ *ᵥ c) ⬝ᵥ lsCoeffs H c) / (c ⬝ᵥ c) := by rfl

/-- Nonnegativity `0 ≤ collinearityCoeff H c` whenever `(colGram H).PosDef`. -/
theorem collinearityCoeff_nonneg {H : Matrix m n ℝ} (hH : (colGram H).PosDef) (c : m → ℝ) :
    0 ≤ collinearityCoeff H c := by
  rw [collinearityCoeff_def, ← dotProduct_colProj_self hH c]
  exact div_nonneg (dotProduct_self_nonneg _) (dotProduct_self_nonneg _)

/-- Upper bound `collinearityCoeff H c ≤ 1` whenever `(colGram H).PosDef`. -/
theorem collinearityCoeff_le_one {H : Matrix m n ℝ} (hH : (colGram H).PosDef) (c : m → ℝ) :
    collinearityCoeff H c ≤ 1 := by
  rw [collinearityCoeff_def, ← dotProduct_colProj_self hH c]
  have hle : (H *ᵥ lsCoeffs H c) ⬝ᵥ (H *ᵥ lsCoeffs H c) ≤ c ⬝ᵥ c := by
    linarith [dotProduct_self_eq_colProj_add_orthProj hH c,
      dotProduct_self_nonneg (c - H *ᵥ lsCoeffs H c)]
  rcases eq_or_lt_of_le (dotProduct_self_nonneg c) with h0 | hpos
  · have hcol0 : (H *ᵥ lsCoeffs H c) ⬝ᵥ (H *ᵥ lsCoeffs H c) = 0 :=
      le_antisymm (hle.trans_eq h0.symm) (dotProduct_self_nonneg _)
    simp [h0.symm, hcol0]
  · exact (div_le_one hpos).mpr hle

/-- Schur complement factorization `S = (c ⬝ᵥ c) * (1 - collinearityCoeff H c)` whenever
`c ⬝ᵥ c ≠ 0`. -/
theorem schurComplement_eq_mul_one_sub_collinearityCoeff (H : Matrix m n ℝ) {c : m → ℝ}
    (hc : c ⬝ᵥ c ≠ 0) :
    schurComplementScalar (colGram H) (Hᵀ *ᵥ c) (c ⬝ᵥ c) =
      (c ⬝ᵥ c) * (1 - collinearityCoeff H c) := by
  rw [schurComplementScalar_def, ← lsCoeffs_def, collinearityCoeff_def]
  field_simp [hc]

/-- Trace inflation expressed in terms of `c ⬝ᵥ c` and `collinearityCoeff H c`. -/
theorem trace_inv_borderedGram_sub_eq_collinearityCoeff {H : Matrix m n ℝ} {c : m → ℝ}
    (hM : (borderedGram H c).PosDef) :
    (borderedGram H c)⁻¹.trace - (colGram H)⁻¹.trace =
      (lsCoeffs H c ⬝ᵥ lsCoeffs H c + 1) / ((c ⬝ᵥ c) * (1 - collinearityCoeff H c)) := by
  have hS : 0 < schurComplementScalar (colGram H) (Hᵀ *ᵥ c) (c ⬝ᵥ c) :=
    schurComplement_colGram_pos_of_posDef hM
  have hc : c ⬝ᵥ c ≠ 0 := by
    intro h0
    have hle :=
      schurComplement_colGram_le_dotProduct ((borderedGram_posDef_iff H c).mp hM).1 c
    linarith
  rw [trace_inv_borderedGram_sub hM, schurComplement_eq_mul_one_sub_collinearityCoeff H hc]

/-- If `Hᵀ *ᵥ c ≠ 0` and `(colGram H).PosDef`, then `c ⬝ᵥ c > 0` and `0 < collinearityCoeff H c`.
-/
theorem collinearityCoeff_pos_of_transpose_mulVec_ne_zero {H : Matrix m n ℝ}
    (hH : (colGram H).PosDef) {c : m → ℝ} (hb : Hᵀ *ᵥ c ≠ 0) :
    0 < collinearityCoeff H c := by
  have hnum : 0 < (Hᵀ *ᵥ c) ⬝ᵥ lsCoeffs H c := by
    rw [lsCoeffs_def]
    simpa [star_trivial] using hH.inv.dotProduct_mulVec_pos hb
  have hc0 : c ≠ 0 := fun h ↦ hb (by simp [h])
  have hc : 0 < c ⬝ᵥ c := (dotProduct_self_pos_iff c).mpr hc0
  exact div_pos hnum hc

/-- When `c = α • (fun i ↦ H i j)` is a nonzero scalar multiple of a nonzero column `j` of `H`,
`collinearityCoeff H c = 1` and the scalar Schur complement vanishes. -/
theorem collinearityCoeff_smul_col_eq_one {H : Matrix m n ℝ} (hH : (colGram H).PosDef) (j : n)
    {α : ℝ} (hα : α ≠ 0) :
    collinearityCoeff H (α • (fun i ↦ H i j)) = 1 := by
  have hcol : (fun i ↦ H i j) = H *ᵥ (Pi.single j (1 : ℝ)) := by
    ext i
    simp only [mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hc : α • (fun i ↦ H i j) = H *ᵥ (α • Pi.single j (1 : ℝ)) := by
    rw [hcol, mulVec_smul]
  have hcolne : (fun i : m ↦ H i j) ≠ 0 := by
    intro h0
    have hej : (Pi.single j (1 : ℝ) : n → ℝ) ≠ 0 := by simp
    have hmul : H *ᵥ (Pi.single j (1 : ℝ)) = 0 := by
      ext i
      rw [← hcol]
      exact congrFun h0 i
    have hquad := hH.dotProduct_mulVec_pos hej
    rw [star_trivial, dotProduct_colGram_mulVec, hmul, dotProduct_zero] at hquad
    exact lt_irrefl 0 hquad
  have hcdot : (α • (fun i ↦ H i j)) ⬝ᵥ (α • (fun i ↦ H i j)) ≠ 0 :=
    ((dotProduct_self_pos_iff _).mpr (smul_ne_zero hα hcolne)).ne'
  have hS : schurComplementScalar (colGram H) (Hᵀ *ᵥ (α • (fun i ↦ H i j)))
      ((α • (fun i ↦ H i j)) ⬝ᵥ (α • (fun i ↦ H i j))) = 0 := by
    have h0 := schurComplement_colGram_mulVec_eq_zero hH (α • Pi.single j (1 : ℝ))
    rwa [← hc] at h0
  have hS_eq := schurComplement_eq_mul_one_sub_collinearityCoeff H hcdot
  rw [hS] at hS_eq
  rcases mul_eq_zero.mp hS_eq.symm with h1 | h2
  · exact absurd h1 hcdot
  · linarith

/-- Added-variable variance lower bound `(borderedGram H c)⁻¹ (Sum.inr ()) (Sum.inr ()) ≥
(c ⬝ᵥ c)⁻¹` when `(borderedGram H c).PosDef`. -/
theorem inv_borderedGram_last_ge_inv_dotProduct {H : Matrix m n ℝ} {c : m → ℝ}
    (hM : (borderedGram H c).PosDef) :
    (c ⬝ᵥ c)⁻¹ ≤ (borderedGram H c)⁻¹ (Sum.inr ()) (Sum.inr ()) := by
  have hS : 0 < schurComplementScalar (colGram H) (Hᵀ *ᵥ c) (c ⬝ᵥ c) :=
    schurComplement_colGram_pos_of_posDef hM
  have hle : schurComplementScalar (colGram H) (Hᵀ *ᵥ c) (c ⬝ᵥ c) ≤ c ⬝ᵥ c :=
    schurComplement_colGram_le_dotProduct ((borderedGram_posDef_iff H c).mp hM).1 c
  rw [inv_borderedGram_eq hM, blockBorder_apply_inr_inr]
  exact inv_anti₀ hS hle

/-- Single-column correlation bound: for every column `j : n` of `H`, the squared inner product
`((fun i ↦ H i j) ⬝ᵥ c) ^ 2` satisfies
`((fun i ↦ H i j) ⬝ᵥ c) ^ 2 / (((fun i ↦ H i j) ⬝ᵥ (fun i ↦ H i j)) * (c ⬝ᵥ c)) ≤
collinearityCoeff H c`. -/
theorem sq_dotProduct_col_le_collinearityCoeff {H : Matrix m n ℝ} (hH : (colGram H).PosDef)
    (j : n) (c : m → ℝ) :
    ((fun i ↦ H i j) ⬝ᵥ c) ^ 2 /
        (((fun i ↦ H i j) ⬝ᵥ (fun i ↦ H i j)) * (c ⬝ᵥ c)) ≤
      collinearityCoeff H c := by
  set h_j : m → ℝ := fun i ↦ H i j
  set p : m → ℝ := H *ᵥ lsCoeffs H c
  have hp : h_j ⬝ᵥ c = h_j ⬝ᵥ p := by
    have hperp : h_j ⬝ᵥ (c - p) = 0 := by
      have hhj : h_j = H *ᵥ Pi.single j (1 : ℝ) := by
        ext i
        simp only [h_j, mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [hhj]
      exact dotProduct_mulVec_sub_mulVec_lsCoeffs hH (Pi.single j (1 : ℝ)) c
    linarith [dotProduct_sub h_j c p]
  have hcs : (h_j ⬝ᵥ p) ^ 2 ≤ (h_j ⬝ᵥ h_j) * (p ⬝ᵥ p) :=
    dotProduct_sq_le_mul_self h_j p
  rw [collinearityCoeff_def, ← dotProduct_colProj_self hH c]
  rcases eq_or_lt_of_le (dotProduct_self_nonneg h_j) with hh0 | hhpos
  · change _ ≤ (p ⬝ᵥ p) / (c ⬝ᵥ c)
    rw [← hh0]
    simp only [zero_mul, div_zero]
    exact div_nonneg (dotProduct_self_nonneg p) (dotProduct_self_nonneg c)
  · rcases eq_or_lt_of_le (dotProduct_self_nonneg c) with hc0 | hcpos
    · have hp0 : p ⬝ᵥ p = 0 := by
        have hle := dotProduct_self_eq_colProj_add_orthProj hH c
        linarith [dotProduct_self_nonneg (c - p), dotProduct_self_nonneg p]
      change _ ≤ (p ⬝ᵥ p) / (c ⬝ᵥ c)
      rw [← hc0]
      simp [hp0]
    · rw [hp]
      rw [div_le_div_iff₀ (mul_pos hhpos hcpos) hcpos]
      nlinarith [hcs, hcpos.le]

/-- Sufficient condition for the `n`-state proxy: when `(borderedGram H c).PosDef` and
`collinearityCoeff H c < 1 / 2`, the trace inflation is bounded by
`2 * (lsCoeffs H c ⬝ᵥ lsCoeffs H c + 1) / (c ⬝ᵥ c)`. -/
theorem trace_inv_borderedGram_sub_lt_of_collinearityCoeff_lt_half {H : Matrix m n ℝ}
    {c : m → ℝ} (hM : (borderedGram H c).PosDef) (hζ : collinearityCoeff H c < 1 / 2) :
    (borderedGram H c)⁻¹.trace - (colGram H)⁻¹.trace <
      2 * (lsCoeffs H c ⬝ᵥ lsCoeffs H c + 1) / (c ⬝ᵥ c) := by
  have hS : 0 < schurComplementScalar (colGram H) (Hᵀ *ᵥ c) (c ⬝ᵥ c) :=
    schurComplement_colGram_pos_of_posDef hM
  have hc : 0 < c ⬝ᵥ c :=
    lt_of_lt_of_le hS
      (schurComplement_colGram_le_dotProduct ((borderedGram_posDef_iff H c).mp hM).1 c)
  have hS_gt : (c ⬝ᵥ c) / 2 < schurComplementScalar (colGram H) (Hᵀ *ᵥ c) (c ⬝ᵥ c) := by
    rw [schurComplement_eq_mul_one_sub_collinearityCoeff H hc.ne']
    nlinarith
  have hnum : 0 < lsCoeffs H c ⬝ᵥ lsCoeffs H c + 1 := by
    linarith [dotProduct_self_nonneg (lsCoeffs H c)]
  rw [trace_inv_borderedGram_sub hM]
  have hhalf : 0 < (c ⬝ᵥ c) / 2 := half_pos hc
  calc
    (lsCoeffs H c ⬝ᵥ lsCoeffs H c + 1) / schurComplementScalar (colGram H) (Hᵀ *ᵥ c) (c ⬝ᵥ c)
      < (lsCoeffs H c ⬝ᵥ lsCoeffs H c + 1) / ((c ⬝ᵥ c) / 2) :=
        div_lt_div_of_pos_left hnum hhalf hS_gt
    _ = 2 * (lsCoeffs H c ⬝ᵥ lsCoeffs H c + 1) / (c ⬝ᵥ c) := by
        field_simp [hc.ne']

end InflationAndCollinearity

/-! ### 4. Non-vacuity and sharpness witnesses -/

section Witnesses

private def sampleDesignMatrix : Matrix (Fin 3) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if (i : ℕ) = (j : ℕ) then 1 else 0

private def sampleBorderVec : Fin 3 → ℝ := ![1, 1, 1]

private def sampleColVec : Fin 3 → ℝ := ![1, 0, 0]

/-- Non-vacuity and sharpness witnesses for `Matrix.borderedGram` and `Matrix.collinearityCoeff` on
`ℝ^(3 × 2)`:
1. For the standard `3 × 2` coordinate inclusion `H` and `c = ![1, 1, 1]`, `borderedGram H c` is
   positive definite, `0 < collinearityCoeff H c < 1` (`collinearityCoeff H c = 2 / 3`), and
   `Tr((colGram H)⁻¹) < Tr((borderedGram H c)⁻¹)`.
2. For the column-space vector `c' = ![1, 0, 0]`, `collinearityCoeff H c' = 1` and the scalar
   Schur complement vanishes, so `borderedGram H c'` fails positive definiteness. -/
theorem exists_borderedGram_witnesses :
    ∃ (H : Matrix (Fin 3) (Fin 2) ℝ) (c c' : Fin 3 → ℝ),
      (colGram H).PosDef ∧
      (borderedGram H c).PosDef ∧
      0 < collinearityCoeff H c ∧
      collinearityCoeff H c < 1 ∧
      (colGram H)⁻¹.trace < (borderedGram H c)⁻¹.trace ∧
      collinearityCoeff H c' = 1 ∧
      ¬ (borderedGram H c').PosDef := by
  have hH_eq : colGram sampleDesignMatrix = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    rw [colGram_def, Matrix.mul_apply, Fin.sum_univ_three, transpose_apply, transpose_apply,
      transpose_apply]
    fin_cases i <;> fin_cases j <;>
      simp [sampleDesignMatrix]
  have hH : (colGram sampleDesignMatrix).PosDef := by
    rw [hH_eq]
    exact PosDef.one
  have hc_dot : sampleBorderVec ⬝ᵥ sampleBorderVec = 3 := by
    rw [dotProduct, Fin.sum_univ_three]
    simp only [sampleBorderVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num
  have hHc : sampleDesignMatrixᵀ *ᵥ sampleBorderVec = ![1, 1] := by
    ext i
    rw [mulVec, dotProduct, Fin.sum_univ_three, transpose_apply, transpose_apply, transpose_apply]
    fin_cases i <;>
      simp [sampleDesignMatrix, sampleBorderVec]
  have hls : lsCoeffs sampleDesignMatrix sampleBorderVec = ![1, 1] := by
    rw [lsCoeffs_def, hH_eq, inv_one, one_mulVec, hHc]
  have hS : schurComplementScalar (colGram sampleDesignMatrix)
      (sampleDesignMatrixᵀ *ᵥ sampleBorderVec) (sampleBorderVec ⬝ᵥ sampleBorderVec) = 1 := by
    rw [schurComplementScalar_def, hHc, hH_eq, inv_one, one_mulVec, hc_dot,
      dotProduct, Fin.sum_univ_two]
    norm_num
  have hM : (borderedGram sampleDesignMatrix sampleBorderVec).PosDef :=
    (borderedGram_posDef_iff sampleDesignMatrix sampleBorderVec).mpr ⟨hH, by linarith⟩
  have hζ : collinearityCoeff sampleDesignMatrix sampleBorderVec = 2 / 3 := by
    rw [collinearityCoeff_def, hHc, hls, hc_dot, dotProduct, Fin.sum_univ_two]
    norm_num
  have htr : (colGram sampleDesignMatrix)⁻¹.trace <
      (borderedGram sampleDesignMatrix sampleBorderVec)⁻¹.trace :=
    trace_inv_colGram_lt_trace_inv_borderedGram hM
  have hc' : sampleColVec = (fun i : Fin 3 ↦ sampleDesignMatrix i 0) := by
    ext i
    fin_cases i <;> simp [sampleColVec, sampleDesignMatrix]
  have hζ' : collinearityCoeff sampleDesignMatrix sampleColVec = 1 := by
    have hsmul : sampleColVec = (1 : ℝ) • (fun i : Fin 3 ↦ sampleDesignMatrix i 0) := by
      rw [hc', one_smul]
    rw [hsmul]
    exact collinearityCoeff_smul_col_eq_one hH 0 one_ne_zero
  have hM' : ¬ (borderedGram sampleDesignMatrix sampleColVec).PosDef := by
    intro hbad
    have hSpos := schurComplement_colGram_pos_of_posDef hbad
    have hS0 : schurComplementScalar (colGram sampleDesignMatrix)
        (sampleDesignMatrixᵀ *ᵥ sampleColVec) (sampleColVec ⬝ᵥ sampleColVec) = 0 := by
      rw [hc']
      exact schurComplement_colGram_col_eq_zero hH 0
    linarith
  exact ⟨sampleDesignMatrix, sampleBorderVec, sampleColVec, hH, hM,
    by linarith, by linarith, htr, hζ', hM'⟩

end Witnesses

end Matrix
