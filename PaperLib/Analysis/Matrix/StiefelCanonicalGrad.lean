module

public import PaperLib.Analysis.Matrix.StiefelTangent
public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Canonical Stiefel Gradients and Retraction Descent Bounds

This module develops the canonical Riemannian gradient map on the real Stiefel manifold
`Matrix.stiefelMatrixSet n r`, its orthogonal decomposition, exact inner-product identity,
sharp Frobenius norm bounds, equivalence with the Euclidean tangent projection
`Matrix.stiefelTangentProj`, first- and second-order retraction bounds
(`Matrix.IsStiefelRetraction`, `Matrix.HasStiefelRetractionBounds`), existence of global
retraction bounds for any Stiefel retraction that is `C^2` along the zero section, verification
for the polar retraction, and smoothness–retraction one-step descent inequalities inside
`namespace Matrix`.

## Main declarations

* `Matrix.stiefelCanonicalGrad`: canonical Stiefel Riemannian gradient map `G - X * Gᵀ * X`,
  together with `Matrix.stiefelCanonicalGrad_def`, algebraic `@[simp]` API, and tangent membership
  `Matrix.stiefelCanonicalGrad_mem_stiefelTangentSubspace`.
* Orthogonal decomposition, inner-product identity, and norm bounds:
  `Matrix.stiefelCanonicalGrad_eq_complProj_add`, `Matrix.norm_stiefelCanonicalGrad_sq_eq`,
  `Matrix.two_mul_inner_stiefelCanonicalGrad_sub_norm_sq`,
  `Matrix.norm_stiefelCanonicalGrad_sq_le_two_inner`,
  `Matrix.norm_transpose_mul_le_of_mem_stiefelMatrixSet`,
  `Matrix.norm_mul_right_le_of_mem_stiefelMatrixSet`,
  `Matrix.norm_stiefelCanonicalGrad_le_two_mul`,
  `Matrix.norm_stiefelCanonicalGrad_sq_le_four_mul`,
  `Matrix.norm_stiefelCanonicalGrad_sub_le_two_mul`,
  `Matrix.norm_stiefelCanonicalGrad_sub_sq_le_four_mul`.
* Stiefel norm and diameter bounds:
  `Matrix.frobenius_norm_sq_of_mem_stiefelMatrixSet`,
  `Matrix.frobenius_norm_of_mem_stiefelMatrixSet`,
  `Matrix.frobenius_norm_sub_le_two_sqrt_card`,
  `Matrix.frobenius_norm_sub_sq_le_four_mul_card`.
* Equivalence with `Matrix.stiefelTangentProj` and `Matrix.stiefelNormalSubspace`:
  `Matrix.norm_stiefelTangentProj_le_norm_stiefelCanonicalGrad`,
  `Matrix.norm_stiefelCanonicalGrad_le_two_mul_norm_stiefelTangentProj`,
  `Matrix.stiefelCanonicalGrad_eq_zero_iff_stiefelTangentProj_eq_zero`,
  `Matrix.stiefelCanonicalGrad_eq_zero_iff_mem_stiefelNormalSubspace`.
* Stiefel retractions and Boumal-type bounds:
  `Matrix.IsStiefelRetraction`, `Matrix.HasStiefelRetractionBounds`,
  `Matrix.HasStiefelRetractionBounds.isStiefelRetraction`,
  `Matrix.IsStiefelRetraction.exists_hasStiefelRetractionBounds_of_contDiffAt`,
  `Matrix.IsStiefelRetraction.exists_hasStiefelRetractionBounds_of_contDiff`,
  `Matrix.hasStiefelRetractionBounds_polar`, `Matrix.isStiefelRetraction_polar`.
* Smoothness–retraction descent inequalities:
  `Matrix.sub_le_of_hasLipschitzGrad_retraction`,
  `Matrix.inner_neg_smul_stiefelCanonicalGrad_le`,
  `Matrix.sub_le_of_canonicalGrad_retraction_step`.
* Nontrivial positive, negative, and sharpness witnesses:
  `Matrix.not_isStiefelRetraction_zero`, `Matrix.not_hasStiefelRetractionBounds_zero`,
  `Matrix.stiefelCanonicalGrad_witness_fin2_fin1`,
  `Matrix.stiefelCanonicalGrad_sharp_witness_fin2_fin2`.

## References

* Ganzhao Yuan, *A Block Coordinate Descent Method for Nonsmooth Composite Optimization under
  Orthogonality Constraints*, arXiv:2304.03641 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Matrix.Norms.Frobenius RealInnerProductSpace

namespace Matrix

/-! ### 1. Canonical Stiefel Riemannian gradient map -/

section CanonicalGrad

private lemma real_frobenius_inner_eq_trace {n r : Type*} [Fintype n] [Fintype r]
    (A B : Matrix n r ℝ) : ⟪A, B⟫ = (Aᵀ * B).trace := by
  simpa [conjTranspose_eq_transpose_of_trivial] using
    frobenius_inner_eq_trace_conjTranspose_mul A B

private lemma inner_complProj_mul_left_mul_eq_zero {n r p : Type*} [Fintype n] [Fintype r]
    [Fintype p] [DecidableEq n] [DecidableEq r] {X : Matrix n r ℝ}
    (hX : X ∈ stiefelMatrixSet n r) (A : Matrix n p ℝ) (B : Matrix r p ℝ) :
    ⟪((1 : Matrix n n ℝ) - X * Xᵀ) * A, X * B⟫ = 0 := by
  have hXtX : Xᵀ * X = 1 := isOrthonormalCols_iff.mp (mem_stiefelMatrixSet_iff.mp hX)
  rw [real_frobenius_inner_eq_trace, transpose_mul, transpose_sub, transpose_one, transpose_mul,
    transpose_transpose, Matrix.mul_assoc Aᵀ, ← Matrix.mul_assoc ((1 : Matrix n n ℝ) - X * Xᵀ) X B,
    Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc X Xᵀ X, hXtX, Matrix.mul_one, sub_self,
    Matrix.zero_mul, Matrix.mul_zero, trace_zero]

/-- The canonical Stiefel Riemannian gradient map at `X : Matrix n r ℝ` applied to an ambient
Euclidean matrix `G : Matrix n r ℝ`: `G - X * Gᵀ * X`. -/
def stiefelCanonicalGrad {n r : Type*} [Fintype n] [Fintype r] (X G : Matrix n r ℝ) :
    Matrix n r ℝ :=
  G - X * Gᵀ * X

/-- Definitional expansion of `Matrix.stiefelCanonicalGrad`. -/
theorem stiefelCanonicalGrad_def {n r : Type*} [Fintype n] [Fintype r] (X G : Matrix n r ℝ) :
    stiefelCanonicalGrad X G = G - X * Gᵀ * X := rfl

@[simp]
theorem stiefelCanonicalGrad_zero_right {n r : Type*} [Fintype n] [Fintype r]
    (X : Matrix n r ℝ) : stiefelCanonicalGrad X 0 = 0 := by
  simp [stiefelCanonicalGrad_def]

@[simp]
theorem stiefelCanonicalGrad_zero_left {n r : Type*} [Fintype n] [Fintype r]
    (G : Matrix n r ℝ) : stiefelCanonicalGrad 0 G = G := by
  simp [stiefelCanonicalGrad_def]

@[simp]
theorem stiefelCanonicalGrad_neg_right {n r : Type*} [Fintype n] [Fintype r]
    (X G : Matrix n r ℝ) : stiefelCanonicalGrad X (-G) = -stiefelCanonicalGrad X G := by
  rw [stiefelCanonicalGrad_def, stiefelCanonicalGrad_def, transpose_neg, Matrix.mul_neg,
    Matrix.neg_mul, neg_sub]
  abel

@[simp]
theorem stiefelCanonicalGrad_add_right {n r : Type*} [Fintype n] [Fintype r]
    (X G₁ G₂ : Matrix n r ℝ) :
    stiefelCanonicalGrad X (G₁ + G₂) = stiefelCanonicalGrad X G₁ + stiefelCanonicalGrad X G₂ := by
  rw [stiefelCanonicalGrad_def, stiefelCanonicalGrad_def, stiefelCanonicalGrad_def,
    transpose_add, Matrix.mul_add, Matrix.add_mul]
  abel

@[simp]
theorem stiefelCanonicalGrad_sub_right {n r : Type*} [Fintype n] [Fintype r]
    (X G₁ G₂ : Matrix n r ℝ) :
    stiefelCanonicalGrad X (G₁ - G₂) = stiefelCanonicalGrad X G₁ - stiefelCanonicalGrad X G₂ := by
  rw [sub_eq_add_neg, stiefelCanonicalGrad_add_right, stiefelCanonicalGrad_neg_right,
    ← sub_eq_add_neg]

@[simp]
theorem stiefelCanonicalGrad_smul_right {n r : Type*} [Fintype n] [Fintype r]
    (X : Matrix n r ℝ) (c : ℝ) (G : Matrix n r ℝ) :
    stiefelCanonicalGrad X (c • G) = c • stiefelCanonicalGrad X G := by
  rw [stiefelCanonicalGrad_def, stiefelCanonicalGrad_def, transpose_smul, Matrix.mul_smul,
    Matrix.smul_mul, smul_sub]

/-- For `X ∈ stiefelMatrixSet n r`, `stiefelCanonicalGrad X G` belongs to the Stiefel tangent
subspace `stiefelTangentSubspace X`. -/
theorem stiefelCanonicalGrad_mem_stiefelTangentSubspace {n r : Type*} [Fintype n] [Fintype r]
    [DecidableEq r] {X : Matrix n r ℝ} (hX : X ∈ stiefelMatrixSet n r) (G : Matrix n r ℝ) :
    stiefelCanonicalGrad X G ∈ stiefelTangentSubspace X := by
  have hXtX : Xᵀ * X = 1 := isOrthonormalCols_iff.mp (mem_stiefelMatrixSet_iff.mp hX)
  rw [mem_stiefelTangentSubspace_iff, stiefelCanonicalGrad_def, transpose_sub, transpose_mul,
    transpose_mul, transpose_transpose, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.mul_assoc Xᵀ (G * Xᵀ) X, Matrix.mul_assoc G Xᵀ X, hXtX, Matrix.mul_one,
    ← Matrix.mul_assoc Xᵀ (X * Gᵀ) X, ← Matrix.mul_assoc Xᵀ X Gᵀ, hXtX, Matrix.one_mul]
  abel

/-- Horizontal–vertical algebraic decomposition of `Matrix.stiefelCanonicalGrad`, valid for all
matrices `X, G : Matrix n r ℝ`:
`stiefelCanonicalGrad X G = (1 - X * Xᵀ) * G + X * (Xᵀ * G - Gᵀ * X)`. -/
theorem stiefelCanonicalGrad_eq_complProj_add {n r : Type*} [Fintype n] [Fintype r]
    [DecidableEq n] (X G : Matrix n r ℝ) :
    stiefelCanonicalGrad X G = (1 - X * Xᵀ) * G + X * (Xᵀ * G - Gᵀ * X) := by
  rw [stiefelCanonicalGrad_def, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub,
    Matrix.mul_assoc X Xᵀ G, Matrix.mul_assoc X Gᵀ X]
  abel

/-- **Pythagorean norm decomposition** of `Matrix.stiefelCanonicalGrad` at
`X ∈ stiefelMatrixSet n r`:
`‖stiefelCanonicalGrad X G‖ ^ 2 = ‖(1 - X * Xᵀ) * G‖ ^ 2 + ‖Xᵀ * G - Gᵀ * X‖ ^ 2`. -/
theorem norm_stiefelCanonicalGrad_sq_eq {n r : Type*} [Fintype n] [Fintype r] [DecidableEq n]
    [DecidableEq r] {X : Matrix n r ℝ} (hX : X ∈ stiefelMatrixSet n r) (G : Matrix n r ℝ) :
    ‖stiefelCanonicalGrad X G‖ ^ 2 =
      ‖(1 - X * Xᵀ) * G‖ ^ 2 + ‖Xᵀ * G - Gᵀ * X‖ ^ 2 := by
  rw [stiefelCanonicalGrad_eq_complProj_add, norm_add_sq_real,
    inner_complProj_mul_left_mul_eq_zero hX G (Xᵀ * G - Gᵀ * X), mul_zero, add_zero,
    (mem_stiefelMatrixSet_iff.mp hX).frobenius_norm_mul_left_eq]

/-- **Pythagorean column-space norm decomposition** for `X ∈ stiefelMatrixSet n r` and any
`G : Matrix n p ℝ`: `‖G‖ ^ 2 = ‖(1 - X * Xᵀ) * G‖ ^ 2 + ‖Xᵀ * G‖ ^ 2`. -/
theorem norm_sq_eq_norm_complProj_mul_sq_add_norm_transpose_mul_sq {n r p : Type*} [Fintype n]
    [Fintype r] [Fintype p] [DecidableEq n] [DecidableEq r] {X : Matrix n r ℝ}
    (hX : X ∈ stiefelMatrixSet n r) (G : Matrix n p ℝ) :
    ‖G‖ ^ 2 = ‖(1 - X * Xᵀ) * G‖ ^ 2 + ‖Xᵀ * G‖ ^ 2 := by
  have hsplit : G = ((1 : Matrix n n ℝ) - X * Xᵀ) * G + X * (Xᵀ * G) := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]; abel
  conv_lhs => rw [hsplit]
  rw [norm_add_sq_real, inner_complProj_mul_left_mul_eq_zero hX G (Xᵀ * G), mul_zero, add_zero,
    (mem_stiefelMatrixSet_iff.mp hX).frobenius_norm_mul_left_eq]

/-- Exact inner-product defect identity for `Matrix.stiefelCanonicalGrad` at
`X ∈ stiefelMatrixSet n r`:
`2 * ⟪G, stiefelCanonicalGrad X G⟫ - ‖stiefelCanonicalGrad X G‖ ^ 2 = ‖(1 - X * Xᵀ) * G‖ ^ 2`. -/
theorem two_mul_inner_stiefelCanonicalGrad_sub_norm_sq {n r : Type*} [Fintype n] [Fintype r]
    [DecidableEq n] [DecidableEq r] {X : Matrix n r ℝ} (hX : X ∈ stiefelMatrixSet n r)
    (G : Matrix n r ℝ) :
    2 * ⟪G, stiefelCanonicalGrad X G⟫ - ‖stiefelCanonicalGrad X G‖ ^ 2 =
      ‖(1 - X * Xᵀ) * G‖ ^ 2 := by
  have hinner : ⟪G, stiefelCanonicalGrad X G⟫ = ‖G‖ ^ 2 - (Gᵀ * X * (Gᵀ * X)).trace := by
    rw [stiefelCanonicalGrad_def, inner_sub_right, real_inner_self_eq_norm_sq,
      real_frobenius_inner_eq_trace]
    simp only [Matrix.mul_assoc]
  have hskew_sq : ‖Xᵀ * G - Gᵀ * X‖ ^ 2 =
      2 * ‖Xᵀ * G‖ ^ 2 - 2 * (Gᵀ * X * (Gᵀ * X)).trace := by
    have htr_sym : ((Xᵀ * G)ᵀ * (Gᵀ * X)).trace = (Gᵀ * X * (Gᵀ * X)).trace := by
      rw [transpose_mul, transpose_transpose]
    have hnorm_trans : ‖Gᵀ * X‖ = ‖Xᵀ * G‖ := by
      rw [← Matrix.frobenius_norm_transpose (Gᵀ * X), transpose_mul, transpose_transpose]
    rw [norm_sub_sq_real, hnorm_trans, real_frobenius_inner_eq_trace, htr_sym]
    ring
  have hpyth := norm_sq_eq_norm_complProj_mul_sq_add_norm_transpose_mul_sq hX G
  rw [hinner, norm_stiefelCanonicalGrad_sq_eq hX G, hskew_sq]
  linarith

/-- **Canonical Stiefel gradient inner-product bound**: for `X ∈ stiefelMatrixSet n r` and any
`G : Matrix n r ℝ`, `‖stiefelCanonicalGrad X G‖ ^ 2 ≤ 2 * ⟪G, stiefelCanonicalGrad X G⟫`. -/
theorem norm_stiefelCanonicalGrad_sq_le_two_inner {n r : Type*} [Fintype n] [Fintype r]
    [DecidableEq r] {X : Matrix n r ℝ} (hX : X ∈ stiefelMatrixSet n r) (G : Matrix n r ℝ) :
    ‖stiefelCanonicalGrad X G‖ ^ 2 ≤ 2 * ⟪G, stiefelCanonicalGrad X G⟫ := by
  classical
  linarith [two_mul_inner_stiefelCanonicalGrad_sub_norm_sq hX G,
    sq_nonneg ‖((1 : Matrix n n ℝ) - X * Xᵀ) * G‖]

/-- Left multiplication by `Xᵀ` (`X ∈ stiefelMatrixSet n r`) is a Frobenius contraction:
`‖Xᵀ * G‖ ≤ ‖G‖`. -/
theorem norm_transpose_mul_le_of_mem_stiefelMatrixSet {n r p : Type*} [Fintype n] [Fintype r]
    [Fintype p] [DecidableEq r] {X : Matrix n r ℝ} (hX : X ∈ stiefelMatrixSet n r)
    (G : Matrix n p ℝ) : ‖Xᵀ * G‖ ≤ ‖G‖ := by
  classical
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  linarith [norm_sq_eq_norm_complProj_mul_sq_add_norm_transpose_mul_sq hX G,
    sq_nonneg ‖((1 : Matrix n n ℝ) - X * Xᵀ) * G‖]

/-- Right multiplication by `X` (`X ∈ stiefelMatrixSet n r`) is a Frobenius contraction:
`‖A * X‖ ≤ ‖A‖`. -/
theorem norm_mul_right_le_of_mem_stiefelMatrixSet {n r p : Type*} [Fintype n] [Fintype r]
    [Fintype p] [DecidableEq r] {X : Matrix n r ℝ} (hX : X ∈ stiefelMatrixSet n r)
    (A : Matrix p n ℝ) : ‖A * X‖ ≤ ‖A‖ := by
  rw [← Matrix.frobenius_norm_transpose (A * X), transpose_mul, ← Matrix.frobenius_norm_transpose A]
  exact norm_transpose_mul_le_of_mem_stiefelMatrixSet hX Aᵀ

/-- Frobenius norm bound for `Matrix.stiefelCanonicalGrad`:
`‖stiefelCanonicalGrad X G‖ ≤ 2 * ‖G‖` for `X ∈ stiefelMatrixSet n r`. -/
theorem norm_stiefelCanonicalGrad_le_two_mul {n r : Type*} [Fintype n] [Fintype r]
    [DecidableEq r] {X : Matrix n r ℝ} (hX : X ∈ stiefelMatrixSet n r) (G : Matrix n r ℝ) :
    ‖stiefelCanonicalGrad X G‖ ≤ 2 * ‖G‖ := by
  rw [stiefelCanonicalGrad_def]
  have hterm : ‖X * Gᵀ * X‖ ≤ ‖G‖ := by
    rw [Matrix.mul_assoc, (mem_stiefelMatrixSet_iff.mp hX).frobenius_norm_mul_left_eq]
    simpa only [Matrix.frobenius_norm_transpose] using
      norm_mul_right_le_of_mem_stiefelMatrixSet hX Gᵀ
  linarith [norm_sub_le G (X * Gᵀ * X)]

/-- Squared Frobenius norm bound for `Matrix.stiefelCanonicalGrad`:
`‖stiefelCanonicalGrad X G‖ ^ 2 ≤ 4 * ‖G‖ ^ 2` for `X ∈ stiefelMatrixSet n r`. -/
theorem norm_stiefelCanonicalGrad_sq_le_four_mul {n r : Type*} [Fintype n] [Fintype r]
    [DecidableEq r] {X : Matrix n r ℝ} (hX : X ∈ stiefelMatrixSet n r) (G : Matrix n r ℝ) :
    ‖stiefelCanonicalGrad X G‖ ^ 2 ≤ 4 * ‖G‖ ^ 2 := by
  have h := norm_stiefelCanonicalGrad_le_two_mul hX G
  nlinarith [norm_nonneg (stiefelCanonicalGrad X G), norm_nonneg G]

/-- Lipschitz norm bound for `Matrix.stiefelCanonicalGrad` in its second argument at
`X ∈ stiefelMatrixSet n r`:
`‖stiefelCanonicalGrad X G₁ - stiefelCanonicalGrad X G₂‖ ≤ 2 * ‖G₁ - G₂‖`. -/
theorem norm_stiefelCanonicalGrad_sub_le_two_mul {n r : Type*} [Fintype n] [Fintype r]
    [DecidableEq r] {X : Matrix n r ℝ} (hX : X ∈ stiefelMatrixSet n r) (G₁ G₂ : Matrix n r ℝ) :
    ‖stiefelCanonicalGrad X G₁ - stiefelCanonicalGrad X G₂‖ ≤ 2 * ‖G₁ - G₂‖ := by
  rw [← stiefelCanonicalGrad_sub_right]
  exact norm_stiefelCanonicalGrad_le_two_mul hX (G₁ - G₂)

/-- Squared Lipschitz norm bound for `Matrix.stiefelCanonicalGrad` in its second argument at
`X ∈ stiefelMatrixSet n r`:
`‖stiefelCanonicalGrad X G₁ - stiefelCanonicalGrad X G₂‖ ^ 2 ≤ 4 * ‖G₁ - G₂‖ ^ 2`. -/
theorem norm_stiefelCanonicalGrad_sub_sq_le_four_mul {n r : Type*} [Fintype n] [Fintype r]
    [DecidableEq r] {X : Matrix n r ℝ} (hX : X ∈ stiefelMatrixSet n r) (G₁ G₂ : Matrix n r ℝ) :
    ‖stiefelCanonicalGrad X G₁ - stiefelCanonicalGrad X G₂‖ ^ 2 ≤ 4 * ‖G₁ - G₂‖ ^ 2 := by
  rw [← stiefelCanonicalGrad_sub_right]
  exact norm_stiefelCanonicalGrad_sq_le_four_mul hX (G₁ - G₂)

/-- Every matrix in `Matrix.stiefelMatrixSet n r` has squared Frobenius norm `Fintype.card r`. -/
theorem frobenius_norm_sq_of_mem_stiefelMatrixSet {n r : Type*} [Fintype n] [Fintype r]
    [DecidableEq r] {X : Matrix n r ℝ} (hX : X ∈ stiefelMatrixSet n r) :
    ‖X‖ ^ 2 = Fintype.card r :=
  frobenius_norm_sq_of_mem_unitColNormSet (stiefelMatrixSet_subset_unitColNormSet n r hX)

/-- Every matrix in `Matrix.stiefelMatrixSet n r` has Frobenius norm
`Real.sqrt (Fintype.card r)`. -/
theorem frobenius_norm_of_mem_stiefelMatrixSet {n r : Type*} [Fintype n] [Fintype r]
    [DecidableEq r] {X : Matrix n r ℝ} (hX : X ∈ stiefelMatrixSet n r) :
    ‖X‖ = Real.sqrt (Fintype.card r) := by
  rw [← Real.sqrt_sq (norm_nonneg X), frobenius_norm_sq_of_mem_stiefelMatrixSet hX]

/-- Frobenius diameter bound on `Matrix.stiefelMatrixSet n r`:
`‖X - Y‖ ≤ 2 * Real.sqrt (Fintype.card r)` for all `X, Y ∈ stiefelMatrixSet n r`. -/
theorem frobenius_norm_sub_le_two_sqrt_card {n r : Type*} [Fintype n] [Fintype r]
    [DecidableEq r] {X Y : Matrix n r ℝ} (hX : X ∈ stiefelMatrixSet n r)
    (hY : Y ∈ stiefelMatrixSet n r) :
    ‖X - Y‖ ≤ 2 * Real.sqrt (Fintype.card r) := by
  calc ‖X - Y‖ ≤ ‖X‖ + ‖Y‖ := norm_sub_le X Y
    _ = Real.sqrt (Fintype.card r) + Real.sqrt (Fintype.card r) := by
        rw [frobenius_norm_of_mem_stiefelMatrixSet hX, frobenius_norm_of_mem_stiefelMatrixSet hY]
    _ = 2 * Real.sqrt (Fintype.card r) := by ring

/-- Squared Frobenius diameter bound on `Matrix.stiefelMatrixSet n r`:
`‖X - Y‖ ^ 2 ≤ 4 * Fintype.card r` for all `X, Y ∈ stiefelMatrixSet n r`. -/
theorem frobenius_norm_sub_sq_le_four_mul_card {n r : Type*} [Fintype n] [Fintype r]
    [DecidableEq r] {X Y : Matrix n r ℝ} (hX : X ∈ stiefelMatrixSet n r)
    (hY : Y ∈ stiefelMatrixSet n r) :
    ‖X - Y‖ ^ 2 ≤ 4 * (Fintype.card r : ℝ) := by
  have h := frobenius_norm_sub_le_two_sqrt_card hX hY
  have hsq : (2 * Real.sqrt (Fintype.card r)) ^ 2 = 4 * (Fintype.card r : ℝ) := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    ring
  nlinarith [norm_nonneg (X - Y), Real.sqrt_nonneg (Fintype.card r)]

/-- Lower norm comparison with the Euclidean tangent projection at `X ∈ stiefelMatrixSet n r`:
`‖stiefelTangentProj X G‖ ≤ ‖stiefelCanonicalGrad X G‖`. -/
theorem norm_stiefelTangentProj_le_norm_stiefelCanonicalGrad {n r : Type*} [Fintype n] [Fintype r]
    [DecidableEq n] [DecidableEq r] {X : Matrix n r ℝ} (hX : X ∈ stiefelMatrixSet n r)
    (G : Matrix n r ℝ) :
    ‖stiefelTangentProj X G‖ ≤ ‖stiefelCanonicalGrad X G‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_stiefelTangentProj_sq hX G, norm_stiefelCanonicalGrad_sq_eq hX G]
  linarith [sq_nonneg ‖Xᵀ * G - Gᵀ * X‖]

/-- Upper norm comparison with the Euclidean tangent projection at `X ∈ stiefelMatrixSet n r`:
`‖stiefelCanonicalGrad X G‖ ≤ 2 * ‖stiefelTangentProj X G‖`. -/
theorem norm_stiefelCanonicalGrad_le_two_mul_norm_stiefelTangentProj {n r : Type*} [Fintype n]
    [Fintype r] [DecidableEq n] [DecidableEq r] {X : Matrix n r ℝ}
    (hX : X ∈ stiefelMatrixSet n r) (G : Matrix n r ℝ) :
    ‖stiefelCanonicalGrad X G‖ ≤ 2 * ‖stiefelTangentProj X G‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [mul_pow, norm_stiefelTangentProj_sq hX G, norm_stiefelCanonicalGrad_sq_eq hX G]
  linarith [sq_nonneg ‖((1 : Matrix n n ℝ) - X * Xᵀ) * G‖]

/-- For `X ∈ stiefelMatrixSet n r`, `stiefelCanonicalGrad X G = 0` if and only if
`stiefelTangentProj X G = 0`. -/
theorem stiefelCanonicalGrad_eq_zero_iff_stiefelTangentProj_eq_zero {n r : Type*} [Fintype n]
    [Fintype r] [DecidableEq n] [DecidableEq r] {X : Matrix n r ℝ}
    (hX : X ∈ stiefelMatrixSet n r) (G : Matrix n r ℝ) :
    stiefelCanonicalGrad X G = 0 ↔ stiefelTangentProj X G = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hle := norm_stiefelTangentProj_le_norm_stiefelCanonicalGrad hX G
    rw [h, norm_zero] at hle
    exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))
  · have hle := norm_stiefelCanonicalGrad_le_two_mul_norm_stiefelTangentProj hX G
    rw [h, norm_zero, mul_zero] at hle
    exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))

/-- For `X ∈ stiefelMatrixSet n r`, `stiefelCanonicalGrad X G = 0` if and only if
`G ∈ stiefelNormalSubspace X`. -/
theorem stiefelCanonicalGrad_eq_zero_iff_mem_stiefelNormalSubspace {n r : Type*} [Fintype n]
    [Fintype r] [DecidableEq r] {X : Matrix n r ℝ} (hX : X ∈ stiefelMatrixSet n r)
    (G : Matrix n r ℝ) :
    stiefelCanonicalGrad X G = 0 ↔ G ∈ stiefelNormalSubspace X := by
  classical
  exact (stiefelCanonicalGrad_eq_zero_iff_stiefelTangentProj_eq_zero hX G).trans
    (stiefelTangentProj_eq_zero_iff_mem_stiefelNormalSubspace hX G)

end CanonicalGrad

/-! ### 2. Stiefel retractions, Boumal bounds, and descent inequalities -/

section RetractionBounds

/-- A map `R : Matrix n r ℝ → Matrix n r ℝ → Matrix n r ℝ` is a Stiefel retraction if at every
`X ∈ stiefelMatrixSet n r` it maps `stiefelTangentSubspace X` into `stiefelMatrixSet n r`, fixes
`X` at `Δ = 0`, and satisfies the first-order tangency condition
`‖R X Δ - X - Δ‖ / ‖Δ‖ → 0` as `Δ → 0` in `stiefelTangentSubspace X \ {0}`. -/
def IsStiefelRetraction {n r : Type*} [Fintype n] [Fintype r] [DecidableEq r]
    (R : Matrix n r ℝ → Matrix n r ℝ → Matrix n r ℝ) : Prop :=
  (∀ X ∈ stiefelMatrixSet n r, ∀ Δ ∈ stiefelTangentSubspace X, R X Δ ∈ stiefelMatrixSet n r) ∧
    (∀ X ∈ stiefelMatrixSet n r, R X 0 = X) ∧
    (∀ X ∈ stiefelMatrixSet n r,
      Filter.Tendsto
        (fun Δ : stiefelTangentSubspace X ↦
          ‖R X (Δ : Matrix n r ℝ) - X - (Δ : Matrix n r ℝ)‖ / ‖(Δ : Matrix n r ℝ)‖)
        (nhdsWithin 0 {(0 : stiefelTangentSubspace X)}ᶜ) (nhds 0))

/-- Definitional expansion of `Matrix.IsStiefelRetraction`. -/
theorem isStiefelRetraction_def {n r : Type*} [Fintype n] [Fintype r] [DecidableEq r]
    (R : Matrix n r ℝ → Matrix n r ℝ → Matrix n r ℝ) :
    IsStiefelRetraction R =
      ((∀ X ∈ stiefelMatrixSet n r, ∀ Δ ∈ stiefelTangentSubspace X, R X Δ ∈ stiefelMatrixSet n r) ∧
        (∀ X ∈ stiefelMatrixSet n r, R X 0 = X) ∧
        (∀ X ∈ stiefelMatrixSet n r,
          Filter.Tendsto
            (fun Δ : stiefelTangentSubspace X ↦
              ‖R X (Δ : Matrix n r ℝ) - X - (Δ : Matrix n r ℝ)‖ / ‖(Δ : Matrix n r ℝ)‖)
            (nhdsWithin 0 {(0 : stiefelTangentSubspace X)}ᶜ) (nhds 0))) := rfl

@[simp, grind =]
theorem isStiefelRetraction_iff {n r : Type*} [Fintype n] [Fintype r] [DecidableEq r]
    {R : Matrix n r ℝ → Matrix n r ℝ → Matrix n r ℝ} :
    IsStiefelRetraction R ↔
      (∀ X ∈ stiefelMatrixSet n r, ∀ Δ ∈ stiefelTangentSubspace X, R X Δ ∈ stiefelMatrixSet n r) ∧
        (∀ X ∈ stiefelMatrixSet n r, R X 0 = X) ∧
        (∀ X ∈ stiefelMatrixSet n r,
          Filter.Tendsto
            (fun Δ : stiefelTangentSubspace X ↦
              ‖R X (Δ : Matrix n r ℝ) - X - (Δ : Matrix n r ℝ)‖ / ‖(Δ : Matrix n r ℝ)‖)
            (nhdsWithin 0 {(0 : stiefelTangentSubspace X)}ᶜ) (nhds 0)) := Iff.rfl

/-- Feasibility projection of `Matrix.IsStiefelRetraction`. -/
theorem IsStiefelRetraction.mem_stiefelMatrixSet {n r : Type*} [Fintype n] [Fintype r]
    [DecidableEq r] {R : Matrix n r ℝ → Matrix n r ℝ → Matrix n r ℝ}
    (hR : IsStiefelRetraction R) {X Δ : Matrix n r ℝ} (hX : X ∈ stiefelMatrixSet n r)
    (hΔ : Δ ∈ stiefelTangentSubspace X) : R X Δ ∈ stiefelMatrixSet n r :=
  hR.1 X hX Δ hΔ

/-- Zero-displacement identity of `Matrix.IsStiefelRetraction`. -/
theorem IsStiefelRetraction.apply_zero {n r : Type*} [Fintype n] [Fintype r] [DecidableEq r]
    {R : Matrix n r ℝ → Matrix n r ℝ → Matrix n r ℝ} (hR : IsStiefelRetraction R)
    {X : Matrix n r ℝ} (hX : X ∈ stiefelMatrixSet n r) : R X 0 = X :=
  hR.2.1 X hX

/-- First-order tangency limit of `Matrix.IsStiefelRetraction`. -/
theorem IsStiefelRetraction.tendsto_firstOrder {n r : Type*} [Fintype n] [Fintype r]
    [DecidableEq r] {R : Matrix n r ℝ → Matrix n r ℝ → Matrix n r ℝ}
    (hR : IsStiefelRetraction R) {X : Matrix n r ℝ} (hX : X ∈ stiefelMatrixSet n r) :
    Filter.Tendsto
      (fun Δ : stiefelTangentSubspace X ↦
        ‖R X (Δ : Matrix n r ℝ) - X - (Δ : Matrix n r ℝ)‖ / ‖(Δ : Matrix n r ℝ)‖)
      (nhdsWithin 0 {(0 : stiefelTangentSubspace X)}ᶜ) (nhds 0) :=
  hR.2.2 X hX

/-- Global Boumal-type first- and second-order Stiefel retraction bounds with positive constants
`k₁, k₂ > 0`: for every `X ∈ stiefelMatrixSet n r` and `Δ ∈ stiefelTangentSubspace X`,
`R X Δ ∈ stiefelMatrixSet n r`, `‖R X Δ - X‖ ≤ k₁ * ‖Δ‖`, and
`‖R X Δ - X - Δ‖ ≤ (1 / 2) * k₂ * ‖Δ‖ ^ 2`. -/
def HasStiefelRetractionBounds {n r : Type*} [Fintype n] [Fintype r] [DecidableEq r]
    (R : Matrix n r ℝ → Matrix n r ℝ → Matrix n r ℝ) (k₁ k₂ : ℝ) : Prop :=
  0 < k₁ ∧ 0 < k₂ ∧
    (∀ X ∈ stiefelMatrixSet n r, ∀ Δ ∈ stiefelTangentSubspace X, R X Δ ∈ stiefelMatrixSet n r) ∧
    (∀ X ∈ stiefelMatrixSet n r, ∀ Δ ∈ stiefelTangentSubspace X, ‖R X Δ - X‖ ≤ k₁ * ‖Δ‖) ∧
    (∀ X ∈ stiefelMatrixSet n r, ∀ Δ ∈ stiefelTangentSubspace X,
      ‖R X Δ - X - Δ‖ ≤ (1 / 2 : ℝ) * k₂ * ‖Δ‖ ^ 2)

/-- Definitional expansion of `Matrix.HasStiefelRetractionBounds`. -/
theorem hasStiefelRetractionBounds_def {n r : Type*} [Fintype n] [Fintype r] [DecidableEq r]
    (R : Matrix n r ℝ → Matrix n r ℝ → Matrix n r ℝ) (k₁ k₂ : ℝ) :
    HasStiefelRetractionBounds R k₁ k₂ =
      (0 < k₁ ∧ 0 < k₂ ∧
        (∀ X ∈ stiefelMatrixSet n r, ∀ Δ ∈ stiefelTangentSubspace X,
          R X Δ ∈ stiefelMatrixSet n r) ∧
        (∀ X ∈ stiefelMatrixSet n r, ∀ Δ ∈ stiefelTangentSubspace X, ‖R X Δ - X‖ ≤ k₁ * ‖Δ‖) ∧
        (∀ X ∈ stiefelMatrixSet n r, ∀ Δ ∈ stiefelTangentSubspace X,
          ‖R X Δ - X - Δ‖ ≤ (1 / 2 : ℝ) * k₂ * ‖Δ‖ ^ 2)) := rfl

@[simp, grind =]
theorem hasStiefelRetractionBounds_iff {n r : Type*} [Fintype n] [Fintype r] [DecidableEq r]
    {R : Matrix n r ℝ → Matrix n r ℝ → Matrix n r ℝ} {k₁ k₂ : ℝ} :
    HasStiefelRetractionBounds R k₁ k₂ ↔
      0 < k₁ ∧ 0 < k₂ ∧
        (∀ X ∈ stiefelMatrixSet n r, ∀ Δ ∈ stiefelTangentSubspace X,
          R X Δ ∈ stiefelMatrixSet n r) ∧
        (∀ X ∈ stiefelMatrixSet n r, ∀ Δ ∈ stiefelTangentSubspace X, ‖R X Δ - X‖ ≤ k₁ * ‖Δ‖) ∧
        (∀ X ∈ stiefelMatrixSet n r, ∀ Δ ∈ stiefelTangentSubspace X,
          ‖R X Δ - X - Δ‖ ≤ (1 / 2 : ℝ) * k₂ * ‖Δ‖ ^ 2) := Iff.rfl

/-- Positivity of the first-order retraction constant `k₁`. -/
theorem HasStiefelRetractionBounds.k₁_pos {n r : Type*} [Fintype n] [Fintype r] [DecidableEq r]
    {R : Matrix n r ℝ → Matrix n r ℝ → Matrix n r ℝ} {k₁ k₂ : ℝ}
    (hR : HasStiefelRetractionBounds R k₁ k₂) : 0 < k₁ := hR.1

/-- Positivity of the second-order retraction constant `k₂`. -/
theorem HasStiefelRetractionBounds.k₂_pos {n r : Type*} [Fintype n] [Fintype r] [DecidableEq r]
    {R : Matrix n r ℝ → Matrix n r ℝ → Matrix n r ℝ} {k₁ k₂ : ℝ}
    (hR : HasStiefelRetractionBounds R k₁ k₂) : 0 < k₂ := hR.2.1

/-- Feasibility projection of `Matrix.HasStiefelRetractionBounds`. -/
theorem HasStiefelRetractionBounds.mem_stiefelMatrixSet {n r : Type*} [Fintype n] [Fintype r]
    [DecidableEq r] {R : Matrix n r ℝ → Matrix n r ℝ → Matrix n r ℝ} {k₁ k₂ : ℝ}
    (hR : HasStiefelRetractionBounds R k₁ k₂) {X Δ : Matrix n r ℝ} (hX : X ∈ stiefelMatrixSet n r)
    (hΔ : Δ ∈ stiefelTangentSubspace X) : R X Δ ∈ stiefelMatrixSet n r :=
  hR.2.2.1 X hX Δ hΔ

/-- First-order displacement bound `‖R X Δ - X‖ ≤ k₁ * ‖Δ‖`. -/
theorem HasStiefelRetractionBounds.norm_sub_le {n r : Type*} [Fintype n] [Fintype r]
    [DecidableEq r] {R : Matrix n r ℝ → Matrix n r ℝ → Matrix n r ℝ} {k₁ k₂ : ℝ}
    (hR : HasStiefelRetractionBounds R k₁ k₂) {X Δ : Matrix n r ℝ} (hX : X ∈ stiefelMatrixSet n r)
    (hΔ : Δ ∈ stiefelTangentSubspace X) : ‖R X Δ - X‖ ≤ k₁ * ‖Δ‖ :=
  hR.2.2.2.1 X hX Δ hΔ

/-- Second-order deviation bound `‖R X Δ - X - Δ‖ ≤ (1 / 2) * k₂ * ‖Δ‖ ^ 2`. -/
theorem HasStiefelRetractionBounds.norm_sub_sub_le {n r : Type*} [Fintype n] [Fintype r]
    [DecidableEq r] {R : Matrix n r ℝ → Matrix n r ℝ → Matrix n r ℝ} {k₁ k₂ : ℝ}
    (hR : HasStiefelRetractionBounds R k₁ k₂) {X Δ : Matrix n r ℝ} (hX : X ∈ stiefelMatrixSet n r)
    (hΔ : Δ ∈ stiefelTangentSubspace X) : ‖R X Δ - X - Δ‖ ≤ (1 / 2 : ℝ) * k₂ * ‖Δ‖ ^ 2 :=
  hR.2.2.2.2 X hX Δ hΔ

/-- Monotonicity of `Matrix.HasStiefelRetractionBounds` in the constants `k₁ ≤ k₁'`, `k₂ ≤ k₂'`. -/
theorem HasStiefelRetractionBounds.mono {n r : Type*} [Fintype n] [Fintype r] [DecidableEq r]
    {R : Matrix n r ℝ → Matrix n r ℝ → Matrix n r ℝ} {k₁ k₂ k₁' k₂' : ℝ}
    (hR : HasStiefelRetractionBounds R k₁ k₂) (hk₁ : k₁ ≤ k₁') (hk₂ : k₂ ≤ k₂') :
    HasStiefelRetractionBounds R k₁' k₂' :=
  ⟨hR.k₁_pos.trans_le hk₁, hR.k₂_pos.trans_le hk₂, hR.2.2.1,
    fun X hX Δ hΔ ↦ (hR.norm_sub_le hX hΔ).trans
      (mul_le_mul_of_nonneg_right hk₁ (norm_nonneg Δ)),
    fun X hX Δ hΔ ↦ (hR.norm_sub_sub_le hX hΔ).trans (by
      have hnonneg : 0 ≤ (1 / 2 : ℝ) * ‖Δ‖ ^ 2 := by positivity
      nlinarith)⟩

/-- Any map satisfying `Matrix.HasStiefelRetractionBounds` fixes `X` at `Δ = 0`. -/
theorem HasStiefelRetractionBounds.apply_zero {n r : Type*} [Fintype n] [Fintype r]
    [DecidableEq r] {R : Matrix n r ℝ → Matrix n r ℝ → Matrix n r ℝ} {k₁ k₂ : ℝ}
    (hR : HasStiefelRetractionBounds R k₁ k₂) {X : Matrix n r ℝ}
    (hX : X ∈ stiefelMatrixSet n r) : R X 0 = X := by
  have hle := hR.norm_sub_le hX (Submodule.zero_mem (stiefelTangentSubspace X))
  rw [norm_zero, mul_zero] at hle
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hle (norm_nonneg _)))

/-- Any map satisfying `Matrix.HasStiefelRetractionBounds` is a Stiefel retraction
(`Matrix.IsStiefelRetraction`). -/
theorem HasStiefelRetractionBounds.isStiefelRetraction {n r : Type*} [Fintype n] [Fintype r]
    [DecidableEq r] {R : Matrix n r ℝ → Matrix n r ℝ → Matrix n r ℝ} {k₁ k₂ : ℝ}
    (hR : HasStiefelRetractionBounds R k₁ k₂) : IsStiefelRetraction R := by
  refine ⟨hR.2.2.1, fun X hX ↦ hR.apply_zero hX, fun X hX ↦ ?_⟩
  have hlim : Filter.Tendsto
      (fun Δ : stiefelTangentSubspace X ↦ (1 / 2 : ℝ) * k₂ * ‖(Δ : Matrix n r ℝ)‖)
      (nhdsWithin 0 {(0 : stiefelTangentSubspace X)}ᶜ) (nhds 0) := by
    have hcont : Continuous
        (fun Δ : stiefelTangentSubspace X ↦ (1 / 2 : ℝ) * k₂ * ‖(Δ : Matrix n r ℝ)‖) :=
      continuous_const.mul (continuous_norm.comp continuous_subtypeVal)
    simpa using (hcont.continuousWithinAt
      (s := {(0 : stiefelTangentSubspace X)}ᶜ) (x := 0)).tendsto
  refine squeeze_zero' (Filter.Eventually.of_forall fun Δ ↦ div_nonneg (norm_nonneg _)
    (norm_nonneg _)) ?_ hlim
  filter_upwards [self_mem_nhdsWithin] with Δ hΔ_ne
  have hΔ_coe_ne : (Δ : Matrix n r ℝ) ≠ 0 := fun h0 ↦ hΔ_ne (Subtype.ext h0)
  have hpos : 0 < ‖(Δ : Matrix n r ℝ)‖ := norm_pos_iff.mpr hΔ_coe_ne
  have h2 := hR.norm_sub_sub_le hX Δ.property
  rw [div_le_iff₀ hpos]
  calc ‖R X (Δ : Matrix n r ℝ) - X - (Δ : Matrix n r ℝ)‖
      ≤ (1 / 2 : ℝ) * k₂ * ‖(Δ : Matrix n r ℝ)‖ ^ 2 := h2
    _ = (1 / 2 : ℝ) * k₂ * ‖(Δ : Matrix n r ℝ)‖ * ‖(Δ : Matrix n r ℝ)‖ := by ring

private noncomputable def matrixFrobEquiv (n r : Type*) [Fintype n] [Fintype r] :
    Matrix n r ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (n × r) where
  toLinearEquiv :=
    { toFun := fun A ↦ (EuclideanSpace.equiv (n × r) ℝ).symm (fun p ↦ A p.1 p.2)
      invFun := fun v ↦ Matrix.of fun i j ↦ v (i, j)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  norm_map' A := by
    rw [EuclideanSpace.norm_eq, Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
    congr 1
    change (∑ p : n × r, ‖A p.1 p.2‖ ^ 2) = ∑ i, ∑ j, ‖A i j‖ ^ (2 : ℝ)
    rw [Fintype.sum_prod_type]
    refine Fintype.sum_congr _ _ fun i ↦ Fintype.sum_congr _ _ fun j ↦ ?_
    exact (Real.rpow_natCast ‖A i j‖ 2).symm

private lemma continuous_matrixFrobEquiv {n r : Type*} [Fintype n] [Fintype r] :
    Continuous (matrixFrobEquiv n r) :=
  (EuclideanSpace.equiv (n × r) ℝ).symm.continuous.comp
    (continuous_pi fun p ↦ (continuous_apply p.2).comp (continuous_apply p.1))

private lemma continuous_matrixFrobEquiv_symm {n r : Type*} [Fintype n] [Fintype r] :
    Continuous (matrixFrobEquiv n r).symm :=
  continuous_pi fun i ↦ continuous_pi fun j ↦
    (continuous_apply (i, j)).comp (EuclideanSpace.equiv (n × r) ℝ).continuous

private lemma fderiv_retraction_eq_self_ray {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : E → E → E} {X Δ : E} (h0 : R X 0 = X)
    (hray : Δ ≠ 0 →
      Filter.Tendsto (fun t : ℝ ↦ ‖R X (t • Δ) - X - t • Δ‖ / ‖t • Δ‖)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0))
    (hdiff : DifferentiableAt ℝ (R X) 0) :
    fderiv ℝ (R X) 0 Δ = Δ := by
  by_cases hΔ0 : Δ = 0
  · simp [hΔ0]
  · have hpos : 0 < ‖Δ‖ := norm_pos_iff.mpr hΔ0
    have hlim_pos := hray hΔ0
    have hid : HasDerivAt (fun t : ℝ ↦ t • Δ) Δ 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const Δ
    have hdiff0 : HasFDerivAt (R X) (fderiv ℝ (R X) 0) ((0 : ℝ) • Δ) := by
      rw [zero_smul]; exact hdiff.hasFDerivAt
    have hderiv : HasDerivAt (fun t : ℝ ↦ R X (t • Δ)) (fderiv ℝ (R X) 0 Δ) 0 :=
      HasFDerivAt.comp_hasDerivAt (0 : ℝ) hdiff0 hid
    have hslope : Filter.Tendsto (fun t : ℝ ↦ t⁻¹ • (R X (t • Δ) - X))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (fderiv ℝ (R X) 0 Δ)) := by
      simpa only [zero_add, zero_smul, h0] using hderiv.tendsto_slope_zero_right
    have hnorm_lim : Filter.Tendsto (fun t : ℝ ↦ ‖t⁻¹ • (R X (t • Δ) - X) - Δ‖)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds ‖fderiv ℝ (R X) 0 Δ - Δ‖) :=
      continuous_norm.continuousAt.tendsto.comp (hslope.sub (tendsto_const_nhds (x := Δ)))
    have hzero_lim : Filter.Tendsto (fun t : ℝ ↦ ‖t⁻¹ • (R X (t • Δ) - X) - Δ‖)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have hmul := hlim_pos.mul_const ‖Δ‖
      rw [zero_mul] at hmul
      refine hmul.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      have ht_ne : t ≠ 0 := ht.ne'
      have h1 : t⁻¹ • (R X (t • Δ) - X) - Δ = t⁻¹ • (R X (t • Δ) - X - t • Δ) := by
        rw [smul_sub (t⁻¹) (R X (t • Δ) - X) (t • Δ), inv_smul_smul₀ ht_ne]
      rw [h1, norm_smul, norm_smul, Real.norm_of_nonneg ht.le,
        Real.norm_of_nonneg (inv_nonneg.mpr ht.le)]
      field_simp [ht_ne, hpos.ne']
    exact sub_eq_zero.mp (norm_eq_zero.mp (tendsto_nhds_unique hnorm_lim hzero_lim))

private lemma tendsto_ray_of_stiefel {n r : Type*} [Fintype n] [Fintype r]
    {R : Matrix n r ℝ → Matrix n r ℝ → Matrix n r ℝ} {X Δ : Matrix n r ℝ}
    (hΔ : Δ ∈ stiefelTangentSubspace X)
    (ht : Filter.Tendsto
      (fun v : stiefelTangentSubspace X ↦
        ‖R X (v : Matrix n r ℝ) - X - (v : Matrix n r ℝ)‖ / ‖(v : Matrix n r ℝ)‖)
      (nhdsWithin 0 {(0 : stiefelTangentSubspace X)}ᶜ) (nhds 0))
    (hΔ0 : Δ ≠ 0) :
    let e := matrixFrobEquiv n r
    let R' : EuclideanSpace ℝ (n × r) → EuclideanSpace ℝ (n × r) → EuclideanSpace ℝ (n × r) :=
      fun x d ↦ e (R (e.symm x) (e.symm d))
    Filter.Tendsto (fun t : ℝ ↦ ‖R' (e X) (t • e Δ) - e X - t • e Δ‖ / ‖t • e Δ‖)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  intro e R'
  have hsm_mem : ∀ t : ℝ, e.symm (t • e Δ) ∈ stiefelTangentSubspace X := fun t ↦ by
    rw [mem_stiefelTangentSubspace_iff] at hΔ ⊢
    ext i j
    have hij : ∑ k, Δ k i * X k j + ∑ k, X k i * Δ k j = 0 := congr_fun (congr_fun hΔ i) j
    change ∑ k, (t * Δ k i) * X k j + ∑ k, X k i * (t * Δ k j) = 0
    calc ∑ k, (t * Δ k i) * X k j + ∑ k, X k i * (t * Δ k j)
        = t * (∑ k, Δ k i * X k j + ∑ k, X k i * Δ k j) := by
            rw [mul_add, Finset.mul_sum, Finset.mul_sum]
            congr 1 <;> refine Finset.sum_congr rfl fun k _ ↦ by ring
      _ = t * 0 := by rw [hij]
      _ = 0 := mul_zero t
  let γ : ℝ → stiefelTangentSubspace X := fun t ↦ ⟨e.symm (t • e Δ), hsm_mem t⟩
  have hγ_cont : Continuous γ :=
    Continuous.subtype_mk
      (continuous_matrixFrobEquiv_symm.comp (continuous_id.smul continuous_const)) _
  have hγ_nhds : Filter.Tendsto γ (nhdsWithin 0 (Set.Ioi 0))
      (nhdsWithin 0 {(0 : stiefelTangentSubspace X)}ᶜ) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have h0 : γ 0 = 0 := Subtype.ext (by simp [γ])
      simpa [h0] using (hγ_cont.continuousWithinAt (s := Set.Ioi (0 : ℝ)) (x := 0)).tendsto
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t) hγt
      have h1 : e.symm (t • e Δ) = 0 := congr_arg Subtype.val hγt
      have h2 : t • e Δ = 0 := by simpa using congr_arg e h1
      have heΔ0 : e Δ ≠ 0 := fun h ↦ hΔ0 (by simpa using congr_arg e.symm h)
      exact ht.ne' ((smul_eq_zero.mp h2).resolve_right heΔ0)
  refine (ht.comp hγ_nhds).congr fun t ↦ ?_
  dsimp only [Function.comp_apply, R', γ]
  have hnum : R X (e.symm (t • e Δ)) - X - e.symm (t • e Δ) =
      e.symm (e (R (e.symm (e X)) (e.symm (t • e Δ))) - e X - t • e Δ) := by
    simp [map_sub]
  rw [hnum, e.symm.norm_map, e.symm.norm_map]

private lemma norm_sub_fderiv_le_of_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → E} {x₀ : E} {ρ M : ℝ} (hρ : 0 < ρ)
    (hcd : ∀ z ∈ Metric.ball x₀ ρ, ContDiffAt ℝ 2 g z)
    (hM : ∀ z ∈ Metric.ball x₀ ρ, ‖fderiv ℝ (fderiv ℝ g) z‖ ≤ M)
    {y : E} (hy : y ∈ Metric.ball x₀ ρ) :
    ‖g y - g x₀ - fderiv ℝ g x₀ (y - x₀)‖ ≤ M * ‖y - x₀‖ ^ 2 := by
  have hx₀ : x₀ ∈ Metric.ball x₀ ρ := Metric.mem_ball_self hρ
  set r : ℝ := ‖y - x₀‖
  have hr_lt : r < ρ := by simpa [r, dist_eq_norm] using hy
  have hsub_ball : Metric.closedBall x₀ r ⊆ Metric.ball x₀ ρ :=
    Metric.closedBall_subset_ball hr_lt
  have hconv : Convex ℝ (Metric.closedBall x₀ r) := convex_closedBall x₀ r
  have hx₀_cb : x₀ ∈ Metric.closedBall x₀ r := Metric.mem_closedBall_self (norm_nonneg _)
  have hy_cb : y ∈ Metric.closedBall x₀ r := by rw [Metric.mem_closedBall, dist_eq_norm]
  have hdf_diff : ∀ z ∈ Metric.closedBall x₀ r, DifferentiableAt ℝ (fderiv ℝ g) z :=
    fun z hz ↦ ((hcd z (hsub_ball hz)).fderiv_right (m := 1) (by decide)).differentiableAt
      one_ne_zero
  have hdf_lip : ∀ z ∈ Metric.closedBall x₀ r, ‖fderiv ℝ g z - fderiv ℝ g x₀‖ ≤ M * r := by
    intro z hz
    have hstep := hconv.norm_image_sub_le_of_norm_fderiv_le hdf_diff
      (fun w hw ↦ hM w (hsub_ball hw)) hx₀_cb hz
    have hzx : ‖z - x₀‖ ≤ r := by simpa [dist_eq_norm] using hz
    exact hstep.trans (mul_le_mul_of_nonneg_left hzx ((norm_nonneg _).trans (hM x₀ hx₀)))
  have hg_diff : ∀ z ∈ Metric.closedBall x₀ r, DifferentiableAt ℝ g z :=
    fun z hz ↦ (hcd z (hsub_ball hz)).differentiableAt (by decide)
  exact (hconv.norm_image_sub_le_of_norm_fderiv_le' hg_diff hdf_lip hx₀_cb hy_cb).trans_eq
    (by dsimp only [r]; ring)

private lemma norm_fderiv_slice_second_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : E → E → E} {x y : E} {M : ℝ} (hM_nn : 0 ≤ M)
    (hcd : ContDiffAt ℝ 2 (Function.uncurry R) (x, y))
    (hbnd : ‖iteratedFDeriv ℝ 2 (Function.uncurry R) (x, y)‖ ≤ M) :
    ‖fderiv ℝ (fderiv ℝ (R x)) y‖ ≤ M := by
  let ι : E →L[ℝ] E × E := ContinuousLinearMap.inr ℝ E E
  have haff_at : ∀ z : E, HasFDerivAt (fun w : E ↦ (x, w)) ι z := fun z ↦
    (hasFDerivAt_const x z).prodMk (hasFDerivAt_id z)
  have hnhds : ∀ᶠ z in nhds y, DifferentiableAt ℝ (Function.uncurry R) (x, z) := by
    have hcont : Continuous (fun z : E ↦ (x, z)) := continuous_const.prodMk continuous_id
    have hopen := (hcd.eventually (by simp)).mono fun p hp ↦ hp.differentiableAt (by decide)
    exact hcont.continuousAt.eventually hopen
  have hf1_eq : fderiv ℝ (R x) =ᶠ[nhds y]
      fun z ↦ (fderiv ℝ (Function.uncurry R) (x, z)).comp ι :=
    hnhds.mono fun z hz ↦ (hz.hasFDerivAt.comp z (haff_at z)).fderiv
  have hf2_eq : fderiv ℝ (fderiv ℝ (R x)) y =
      ((ContinuousLinearMap.compL ℝ E (E × E) E).flip ι).comp
        ((fderiv ℝ (fderiv ℝ (Function.uncurry R)) (x, y)).comp ι) := by
    rw [hf1_eq.fderiv_eq]
    have hfd_diff : DifferentiableAt ℝ (fderiv ℝ (Function.uncurry R)) (x, y) :=
      (hcd.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero
    have hstep1 : HasFDerivAt (fun z ↦ fderiv ℝ (Function.uncurry R) (x, z))
        ((fderiv ℝ (fderiv ℝ (Function.uncurry R)) (x, y)).comp ι) y :=
      hfd_diff.hasFDerivAt.comp y (haff_at y)
    exact (((ContinuousLinearMap.compL ℝ E (E × E) E).flip ι).hasFDerivAt.comp y hstep1).fderiv
  rw [hf2_eq]
  refine ContinuousLinearMap.opNorm_le_bound _ hM_nn fun u ↦ ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hM_nn (norm_nonneg u)) fun v ↦ ?_
  have happly : (((ContinuousLinearMap.compL ℝ E (E × E) E).flip ι).comp
      ((fderiv ℝ (fderiv ℝ (Function.uncurry R)) (x, y)).comp ι)) u v =
      iteratedFDeriv ℝ 2 (Function.uncurry R) (x, y) ![ι u, ι v] := by
    rw [iteratedFDeriv_two_apply]; rfl
  rw [happly]
  have hle := (iteratedFDeriv ℝ 2 (Function.uncurry R) (x, y)).le_opNorm ![ι u, ι v]
  rw [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_zero] at hle
  have hnu : ‖ι u‖ = ‖u‖ := by simp [ι, Prod.norm_def]
  have hnv : ‖ι v‖ = ‖v‖ := by simp [ι, Prod.norm_def]
  rw [hnu, hnv] at hle
  calc ‖iteratedFDeriv ℝ 2 (Function.uncurry R) (x, y) ![ι u, ι v]‖
      ≤ ‖iteratedFDeriv ℝ 2 (Function.uncurry R) (x, y)‖ * (‖u‖ * ‖v‖) := hle
    _ ≤ M * (‖u‖ * ‖v‖) :=
        mul_le_mul_of_nonneg_right hbnd (mul_nonneg (norm_nonneg u) (norm_nonneg v))
    _ = M * ‖u‖ * ‖v‖ := by ring

private lemma exists_thickening_hessian_bound {P E : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] [ProperSpace P] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K₀ : Set P} (hK₀ : IsCompact K₀) {F : P → E}
    (hcd : ∀ p ∈ K₀, ContDiffAt ℝ 2 F p) :
    ∃ δ > 0, ∃ M ≥ 0, ∀ p ∈ Metric.thickening (δ / 2) K₀,
      ContDiffAt ℝ 2 F p ∧ ‖iteratedFDeriv ℝ 2 F p‖ ≤ M := by
  let U : Set P := {p | ContDiffAt ℝ 2 F p}
  have hU_open : IsOpen U := isOpen_iff_mem_nhds.mpr fun p hp ↦ hp.eventually (by simp)
  obtain ⟨δ, hδ_pos, hthick⟩ := hK₀.exists_thickening_subset_open hU_open hcd
  have hKc : IsCompact (Metric.cthickening (δ / 2) K₀) := hK₀.cthickening
  have hsub_U : Metric.cthickening (δ / 2) K₀ ⊆ U :=
    (Metric.cthickening_subset_thickening' hδ_pos (half_lt_self hδ_pos) K₀).trans hthick
  have hcd_on : ContDiffOn ℝ 2 F U := fun p hp ↦ hp.contDiffWithinAt
  have hcont_U : ContinuousOn (fun p : P ↦ ‖iteratedFDeriv ℝ 2 F p‖) U :=
    (ContinuousOn.continuousOn_iteratedFDeriv hcd_on hU_open (k := 2) (by decide)).norm
  obtain ⟨M₀, hM₀⟩ := hKc.exists_bound_of_continuousOn (hcont_U.mono hsub_U)
  refine ⟨δ, hδ_pos, max M₀ 0, le_max_right _ _, fun p hp ↦ ?_⟩
  have hpc : p ∈ Metric.cthickening (δ / 2) K₀ := Metric.thickening_subset_cthickening _ _ hp
  refine ⟨hsub_U hpc, ?_⟩
  have h1 := hM₀ p hpc
  rw [Real.norm_eq_abs] at h1
  exact (le_abs_self _).trans (h1.trans (le_max_left _ _))

private lemma bounds_of_local_quad {E : Type*} [NormedAddCommGroup E]
    {R : E → E → E} {S : Set E} {T : E → Set E} {ρ M D : ℝ}
    (hρ : 0 < ρ) (hM : 0 ≤ M) (hD : 0 ≤ D)
    (hdiam : ∀ X ∈ S, ∀ Δ ∈ T X, ‖R X Δ - X‖ ≤ D)
    (hquad : ∀ X ∈ S, ∀ Δ ∈ T X, ‖Δ‖ < ρ → ‖R X Δ - X - Δ‖ ≤ M * ‖Δ‖ ^ 2) :
    let k₁ : ℝ := max (1 + M * ρ) (D / ρ)
    let k₂ : ℝ := max 1 (max (2 * M) (2 * (D + ρ) / ρ ^ 2))
    0 < k₁ ∧ 0 < k₂ ∧
      (∀ X ∈ S, ∀ Δ ∈ T X, ‖R X Δ - X‖ ≤ k₁ * ‖Δ‖) ∧
      (∀ X ∈ S, ∀ Δ ∈ T X, ‖R X Δ - X - Δ‖ ≤ (1 / 2 : ℝ) * k₂ * ‖Δ‖ ^ 2) := by
  intro k₁ k₂
  have hk₁_pos : 0 < k₁ := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hk₂_pos : 0 < k₂ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨hk₁_pos, hk₂_pos, fun X hX Δ hΔ ↦ ?_, fun X hX Δ hΔ ↦ ?_⟩
  · by_cases hlt : ‖Δ‖ < ρ
    · have hq := hquad X hX Δ hΔ hlt
      have htri : ‖R X Δ - X‖ ≤ ‖R X Δ - X - Δ‖ + ‖Δ‖ := by
        simpa only [sub_add_cancel] using norm_add_le (R X Δ - X - Δ) Δ
      have hle1 : 1 + M * ρ ≤ k₁ := le_max_left _ _
      have hmul : M * ‖Δ‖ ^ 2 ≤ M * ρ * ‖Δ‖ := by
        calc M * ‖Δ‖ ^ 2 = M * ‖Δ‖ * ‖Δ‖ := by ring
          _ ≤ M * ρ * ‖Δ‖ := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hlt.le hM) (norm_nonneg Δ)
      calc ‖R X Δ - X‖ ≤ M * ρ * ‖Δ‖ + ‖Δ‖ := by linarith
        _ = (1 + M * ρ) * ‖Δ‖ := by ring
        _ ≤ k₁ * ‖Δ‖ := mul_le_mul_of_nonneg_right hle1 (norm_nonneg Δ)
    · have hge : ρ ≤ ‖Δ‖ := le_of_not_gt hlt
      have hle2 : D / ρ ≤ k₁ := le_max_right _ _
      calc ‖R X Δ - X‖ ≤ D := hdiam X hX Δ hΔ
        _ = (D / ρ) * ρ := by field_simp [hρ.ne']
        _ ≤ (D / ρ) * ‖Δ‖ := mul_le_mul_of_nonneg_left hge (div_nonneg hD hρ.le)
        _ ≤ k₁ * ‖Δ‖ := mul_le_mul_of_nonneg_right hle2 (norm_nonneg Δ)
  · by_cases hlt : ‖Δ‖ < ρ
    · have hq := hquad X hX Δ hΔ hlt
      have h2M : 2 * M ≤ k₂ := (le_max_left _ _).trans (le_max_right _ _)
      calc ‖R X Δ - X - Δ‖ ≤ M * ‖Δ‖ ^ 2 := hq
        _ = (1 / 2 : ℝ) * (2 * M) * ‖Δ‖ ^ 2 := by ring
        _ ≤ (1 / 2 : ℝ) * k₂ * ‖Δ‖ ^ 2 := by nlinarith [sq_nonneg ‖Δ‖]
    · have hge : ρ ≤ ‖Δ‖ := le_of_not_gt hlt
      have hfar_le : 2 * (D + ρ) / ρ ^ 2 ≤ k₂ :=
        (le_max_right _ _).trans (le_max_right _ _)
      have hρ_sq_pos : 0 < ρ ^ 2 := sq_pos_of_pos hρ
      have h1 : ‖R X Δ - X - Δ‖ ≤ D + ‖Δ‖ :=
        (norm_sub_le (R X Δ - X) Δ).trans (add_le_add (hdiam X hX Δ hΔ) le_rfl)
      have hsq_ge : ρ ^ 2 ≤ ‖Δ‖ ^ 2 := pow_le_pow_left₀ hρ.le hge 2
      have h2 : D + ‖Δ‖ ≤ (D + ρ) * ‖Δ‖ ^ 2 / ρ ^ 2 := by
        rw [le_div_iff₀ hρ_sq_pos]
        have hident : (D + ρ) * ‖Δ‖ ^ 2 - (D + ‖Δ‖) * ρ ^ 2 =
            D * (‖Δ‖ ^ 2 - ρ ^ 2) + ρ * ‖Δ‖ * (‖Δ‖ - ρ) := by ring
        have hp1 : 0 ≤ D * (‖Δ‖ ^ 2 - ρ ^ 2) := mul_nonneg hD (sub_nonneg.mpr hsq_ge)
        have hp2 : 0 ≤ ρ * ‖Δ‖ * (‖Δ‖ - ρ) :=
          mul_nonneg (mul_nonneg hρ.le (norm_nonneg Δ)) (sub_nonneg.mpr hge)
        linarith
      calc ‖R X Δ - X - Δ‖ ≤ (D + ρ) * ‖Δ‖ ^ 2 / ρ ^ 2 := h1.trans h2
        _ = (1 / 2 : ℝ) * (2 * (D + ρ) / ρ ^ 2) * ‖Δ‖ ^ 2 := by ring
        _ ≤ (1 / 2 : ℝ) * k₂ * ‖Δ‖ ^ 2 := by nlinarith [sq_nonneg ‖Δ‖]

/-- **Existence of global Boumal-type bounds for `C^2` Stiefel retractions**:
every Stiefel retraction `R` whose uncurried ambient map `(X, Δ) ↦ R X Δ` is `C^2` at `(X, 0)` for
every `X ∈ stiefelMatrixSet n r` satisfies `Matrix.HasStiefelRetractionBounds R k₁ k₂` for some
global constants `k₁, k₂ > 0`. -/
theorem IsStiefelRetraction.exists_hasStiefelRetractionBounds_of_contDiffAt
    {n r : Type*} [Fintype n] [Fintype r] [DecidableEq r]
    {R : Matrix n r ℝ → Matrix n r ℝ → Matrix n r ℝ}
    (hR : IsStiefelRetraction R)
    (hcd : ∀ X ∈ stiefelMatrixSet n r, ContDiffAt ℝ 2 (Function.uncurry R) (X, 0)) :
    ∃ k₁ k₂ : ℝ, HasStiefelRetractionBounds R k₁ k₂ := by
  let e := matrixFrobEquiv n r
  let S' : Set (EuclideanSpace ℝ (n × r)) := e '' stiefelMatrixSet n r
  let R' : EuclideanSpace ℝ (n × r) → EuclideanSpace ℝ (n × r) → EuclideanSpace ℝ (n × r) :=
    fun x d ↦ e (R (e.symm x) (e.symm d))
  have hS'_compact : IsCompact S' :=
    (isCompact_stiefelMatrixSet n r).image continuous_matrixFrobEquiv
  have hK0 : IsCompact (S' ×ˢ ({0} : Set (EuclideanSpace ℝ (n × r)))) :=
    hS'_compact.prod isCompact_singleton
  let π : EuclideanSpace ℝ (n × r) × EuclideanSpace ℝ (n × r) → Matrix n r ℝ × Matrix n r ℝ :=
    fun p ↦ (e.symm p.1, e.symm p.2)
  have hπ : ContDiff ℝ 2 π :=
    (e.symm.contDiff.comp contDiff_fst).prodMk (e.symm.contDiff.comp contDiff_snd)
  have hcd_K0 : ∀ p ∈ S' ×ˢ ({0} : Set (EuclideanSpace ℝ (n × r))),
      ContDiffAt ℝ 2 (Function.uncurry R') p := fun p hp ↦ by
    rcases p with ⟨x, y⟩
    rcases hp.1 with ⟨X, hX, rfl⟩
    have hy : y = 0 := Set.mem_singleton_iff.mp hp.2
    subst hy
    have hcd0 : ContDiffAt ℝ 2 (Function.uncurry R) (π (e X, 0)) := by simpa [π] using hcd X hX
    have h1 : ContDiffAt ℝ 2 (Function.uncurry R ∘ π) (e X, 0) :=
      ContDiffAt.comp (e X, 0) hcd0 hπ.contDiffAt
    have h2 : ContDiffAt ℝ 2 (e ∘ (Function.uncurry R ∘ π)) (e X, 0) :=
      ContDiffAt.comp (e X, 0) e.contDiff.contDiffAt h1
    exact h2
  obtain ⟨δ, hδ_pos, M, hM_nn, hthick⟩ := exists_thickening_hessian_bound hK0 hcd_K0
  set ρ : ℝ := δ / 2
  have hρ_pos : 0 < ρ := half_pos hδ_pos
  have hball : ∀ X ∈ stiefelMatrixSet n r, ∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (n × r)) ρ,
      ContDiffAt ℝ 2 (Function.uncurry R') (e X, z) ∧
        ‖iteratedFDeriv ℝ 2 (Function.uncurry R') (e X, z)‖ ≤ M := fun X hX z hz ↦ by
    apply hthick
    rw [Metric.mem_thickening_iff]
    refine ⟨(e X, 0), ⟨⟨X, hX, rfl⟩, Set.mem_singleton 0⟩, ?_⟩
    simpa [Prod.dist_eq, ρ] using Metric.mem_ball.mp hz
  have hD_nn : 0 ≤ 2 * Real.sqrt (Fintype.card r) := by positivity
  have hdiam : ∀ X ∈ stiefelMatrixSet n r, ∀ Δ ∈ stiefelTangentSubspace X,
      ‖R X Δ - X‖ ≤ 2 * Real.sqrt (Fintype.card r) :=
    fun X hX Δ hΔ ↦ frobenius_norm_sub_le_two_sqrt_card (hR.mem_stiefelMatrixSet hX hΔ) hX
  have hquad : ∀ X ∈ stiefelMatrixSet n r, ∀ Δ ∈ stiefelTangentSubspace X, ‖Δ‖ < ρ →
      ‖R X Δ - X - Δ‖ ≤ M * ‖Δ‖ ^ 2 := by
    intro X hX Δ hΔ hlt
    have hy : e Δ ∈ Metric.ball (0 : EuclideanSpace ℝ (n × r)) ρ := by
      simpa [dist_eq_norm, e.norm_map] using hlt
    have hslice_cd : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (n × r)) ρ,
        ContDiffAt ℝ 2 (R' (e X)) z :=
      fun z hz ↦ (hball X hX z hz).1.comp z (contDiff_const.prodMk contDiff_id).contDiffAt
    have hslice_M : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (n × r)) ρ,
        ‖fderiv ℝ (fderiv ℝ (R' (e X))) z‖ ≤ M :=
      fun z hz ↦ norm_fderiv_slice_second_le hM_nn (hball X hX z hz).1 (hball X hX z hz).2
    have h0_mem : (0 : EuclideanSpace ℝ (n × r)) ∈
        Metric.ball (0 : EuclideanSpace ℝ (n × r)) ρ := Metric.mem_ball_self hρ_pos
    have hR'0 : R' (e X) 0 = e X := by simp [R', hR.apply_zero hX]
    have hray : e Δ ≠ 0 →
        Filter.Tendsto (fun t : ℝ ↦ ‖R' (e X) (t • e Δ) - e X - t • e Δ‖ / ‖t • e Δ‖)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := fun heΔ0 ↦
      tendsto_ray_of_stiefel hΔ (hR.tendsto_firstOrder hX)
        (fun hΔ0 ↦ heΔ0 (by simp [hΔ0]))
    have hf0 : fderiv ℝ (R' (e X)) 0 (e Δ) = e Δ :=
      fderiv_retraction_eq_self_ray hR'0 hray ((hslice_cd 0 h0_mem).differentiableAt (by decide))
    have htaylor := norm_sub_fderiv_le_of_ball hρ_pos hslice_cd hslice_M hy
    rw [hR'0, sub_zero, hf0] at htaylor
    have hmap : R' (e X) (e Δ) - e X - e Δ = e (R X Δ - X - Δ) := by simp [R', map_sub]
    rw [hmap, e.norm_map, e.norm_map] at htaylor
    exact htaylor
  have hb := bounds_of_local_quad (T := fun X ↦ (stiefelTangentSubspace X : Set (Matrix n r ℝ)))
    hρ_pos hM_nn hD_nn hdiam hquad
  exact ⟨_, _, hb.1, hb.2.1, hR.1, hb.2.2.1, hb.2.2.2⟩

/-- Every globally `C^2` Stiefel retraction satisfies `Matrix.HasStiefelRetractionBounds` for some
constants `k₁, k₂ > 0`. -/
theorem IsStiefelRetraction.exists_hasStiefelRetractionBounds_of_contDiff
    {n r : Type*} [Fintype n] [Fintype r] [DecidableEq r]
    {R : Matrix n r ℝ → Matrix n r ℝ → Matrix n r ℝ}
    (hR : IsStiefelRetraction R) (hcd : ContDiff ℝ 2 (Function.uncurry R)) :
    ∃ k₁ k₂ : ℝ, HasStiefelRetractionBounds R k₁ k₂ :=
  hR.exists_hasStiefelRetractionBounds_of_contDiffAt fun _ _ ↦ hcd.contDiffAt

/-- The polar retraction `fun X Δ ↦ stiefelPolarFactor (X + Δ)` satisfies
`Matrix.HasStiefelRetractionBounds` with optimal constants `k₁ = 1` and `k₂ = 1`. -/
theorem hasStiefelRetractionBounds_polar {n r : Type*} [Fintype n] [Fintype r] [DecidableEq r] :
    HasStiefelRetractionBounds (fun X Δ : Matrix n r ℝ ↦ stiefelPolarFactor (X + Δ)) 1 1 := by
  refine ⟨one_pos, one_pos,
    fun X hX Δ hΔ ↦ stiefelPolarFactor_add_mem_stiefelMatrixSet hX hΔ,
    fun X hX Δ hΔ ↦ ?_,
    fun X hX Δ hΔ ↦ ?_⟩
  · simpa only [one_mul] using norm_stiefelPolarFactor_add_sub_le hX hΔ
  · simpa only [sub_sub, mul_one] using norm_stiefelPolarFactor_add_sub_add_le hX hΔ

/-- The polar retraction `fun X Δ ↦ stiefelPolarFactor (X + Δ)` is a Stiefel retraction. -/
theorem isStiefelRetraction_polar {n r : Type*} [Fintype n] [Fintype r] [DecidableEq r] :
    IsStiefelRetraction (fun X Δ : Matrix n r ℝ ↦ stiefelPolarFactor (X + Δ)) :=
  hasStiefelRetractionBounds_polar.isStiefelRetraction

/-- **Smoothness–retraction descent inequality on the Stiefel manifold**: if `f` has
`L`-Lipschitz gradient `grad`, `‖grad X‖ ≤ C_f`, and `R` satisfies
`HasStiefelRetractionBounds R k₁ k₂`, then for every `X ∈ stiefelMatrixSet n r` and
`Δ ∈ stiefelTangentSubspace X`,
`f (R X Δ) - f X ≤ ((C_f * k₂ + k₁ ^ 2 * L) / 2) * ‖Δ‖ ^ 2 + ⟪Δ, grad X⟫`. -/
theorem sub_le_of_hasLipschitzGrad_retraction {n r : Type*} [Fintype n] [Fintype r]
    [DecidableEq r] {L C_f k₁ k₂ : ℝ} {f : Matrix n r ℝ → ℝ}
    {grad : Matrix n r ℝ → Matrix n r ℝ}
    {R : Matrix n r ℝ → Matrix n r ℝ → Matrix n r ℝ}
    {X Δ : Matrix n r ℝ}
    (hf : TauCeti.HasLipschitzGrad L f grad)
    (hgrad : ‖grad X‖ ≤ C_f)
    (hR : HasStiefelRetractionBounds R k₁ k₂)
    (hX : X ∈ stiefelMatrixSet n r)
    (hΔ : Δ ∈ stiefelTangentSubspace X) :
    f (R X Δ) - f X ≤ ((C_f * k₂ + k₁ ^ 2 * L) / 2) * ‖Δ‖ ^ 2 + ⟪Δ, grad X⟫ := by
  have hsmooth := hf.apply_le_add_inner_add_div_norm_sq X (R X Δ)
  have hsplit : ⟪grad X, R X Δ - X⟫ = ⟪grad X, R X Δ - X - Δ⟫ + ⟪Δ, grad X⟫ := by
    have hvec : R X Δ - X = (R X Δ - X - Δ) + Δ := by abel
    conv_lhs => rw [hvec]
    rw [inner_add_right, real_inner_comm (grad X) Δ]
  have hcs : ⟪grad X, R X Δ - X - Δ⟫ ≤ C_f * ((1 / 2 : ℝ) * k₂ * ‖Δ‖ ^ 2) := by
    have h1 := real_inner_le_norm (grad X) (R X Δ - X - Δ)
    have h2 := hR.norm_sub_sub_le hX hΔ
    have hCf_nonneg : 0 ≤ C_f := (norm_nonneg (grad X)).trans hgrad
    exact h1.trans (mul_le_mul hgrad h2 (norm_nonneg _) hCf_nonneg)
  have hquad : L / 2 * ‖R X Δ - X‖ ^ 2 ≤ L / 2 * (k₁ ^ 2 * ‖Δ‖ ^ 2) := by
    have h1 := hR.norm_sub_le hX hΔ
    have hsq : ‖R X Δ - X‖ ^ 2 ≤ k₁ ^ 2 * ‖Δ‖ ^ 2 := by
      have hk1 : 0 ≤ k₁ * ‖Δ‖ := mul_nonneg hR.k₁_pos.le (norm_nonneg Δ)
      calc ‖R X Δ - X‖ ^ 2 ≤ (k₁ * ‖Δ‖) ^ 2 :=
            (sq_le_sq₀ (norm_nonneg _) hk1).mpr h1
        _ = k₁ ^ 2 * ‖Δ‖ ^ 2 := by ring
    exact mul_le_mul_of_nonneg_left hsq (by linarith [hf.nonneg])
  linarith

/-- **Canonical gradient inner-product descent estimate**: for `X ∈ stiefelMatrixSet n r`,
any estimator `G : Matrix n r ℝ`, any reference matrix `g : Matrix n r ℝ`, and `0 ≤ α`,
`⟪-(α • stiefelCanonicalGrad X G), g⟫ ≤ -(α / 4) * ‖stiefelCanonicalGrad X G‖ ^ 2 +`
`α * ‖G - g‖ ^ 2`. -/
theorem inner_neg_smul_stiefelCanonicalGrad_le {n r : Type*} [Fintype n] [Fintype r]
    [DecidableEq r] {X : Matrix n r ℝ} (hX : X ∈ stiefelMatrixSet n r)
    (G g : Matrix n r ℝ) {α : ℝ} (hα : 0 ≤ α) :
    ⟪-(α • stiefelCanonicalGrad X G), g⟫ ≤
      -(α / 4) * ‖stiefelCanonicalGrad X G‖ ^ 2 + α * ‖G - g‖ ^ 2 := by
  set Q := stiefelCanonicalGrad X G
  have hinner : ⟪-(α • Q), g⟫ = α * (-⟪G, Q⟫ + ⟪Q, G - g⟫) := by
    rw [inner_neg_left, frobenius_inner_smul_left, RCLike.conj_to_real, inner_sub_right,
      real_inner_comm Q G]
    ring
  have hQ_bound : ‖Q‖ ^ 2 ≤ 2 * ⟪G, Q⟫ := norm_stiefelCanonicalGrad_sq_le_two_inner hX G
  have hcs : ⟪Q, G - g⟫ ≤ ‖Q‖ * ‖G - g‖ := real_inner_le_norm Q (G - g)
  have hyoung : ‖Q‖ * ‖G - g‖ ≤ (1 / 4 : ℝ) * ‖Q‖ ^ 2 + ‖G - g‖ ^ 2 := by
    nlinarith [sq_nonneg (‖Q‖ / 2 - ‖G - g‖)]
  have hcore : -⟪G, Q⟫ + ⟪Q, G - g⟫ ≤ -(1 / 4 : ℝ) * ‖Q‖ ^ 2 + ‖G - g‖ ^ 2 := by linarith
  rw [hinner]
  calc α * (-⟪G, Q⟫ + ⟪Q, G - g⟫)
      ≤ α * (-(1 / 4 : ℝ) * ‖Q‖ ^ 2 + ‖G - g‖ ^ 2) := mul_le_mul_of_nonneg_left hcore hα
    _ = -(α / 4) * ‖Q‖ ^ 2 + α * ‖G - g‖ ^ 2 := by ring

/-- **Canonical gradient retraction step descent inequality**: for an `L`-smooth function `f` with
gradient `grad` satisfying `‖grad X‖ ≤ C_f`, a retraction `R` with
`HasStiefelRetractionBounds R k₁ k₂`, `X ∈ stiefelMatrixSet n r`, any estimator `G`, and `0 ≤ α`,
letting `Q = stiefelCanonicalGrad X G`,
`f (R X (-(α • Q))) - f X ≤ ((C_f * k₂ + k₁ ^ 2 * L) / 2) * α ^ 2 * ‖Q‖ ^ 2 -`
`(α / 4) * ‖Q‖ ^ 2 + α * ‖G - grad X‖ ^ 2`. -/
theorem sub_le_of_canonicalGrad_retraction_step {n r : Type*} [Fintype n] [Fintype r]
    [DecidableEq r] {L C_f k₁ k₂ α : ℝ} {f : Matrix n r ℝ → ℝ}
    {grad : Matrix n r ℝ → Matrix n r ℝ}
    {R : Matrix n r ℝ → Matrix n r ℝ → Matrix n r ℝ}
    {X : Matrix n r ℝ}
    (hf : TauCeti.HasLipschitzGrad L f grad)
    (hgrad : ‖grad X‖ ≤ C_f)
    (hR : HasStiefelRetractionBounds R k₁ k₂)
    (hX : X ∈ stiefelMatrixSet n r) (G : Matrix n r ℝ) (hα : 0 ≤ α) :
    f (R X (-(α • stiefelCanonicalGrad X G))) - f X ≤
      ((C_f * k₂ + k₁ ^ 2 * L) / 2) * α ^ 2 * ‖stiefelCanonicalGrad X G‖ ^ 2 -
        (α / 4) * ‖stiefelCanonicalGrad X G‖ ^ 2 + α * ‖G - grad X‖ ^ 2 := by
  set Q := stiefelCanonicalGrad X G
  have hΔ : -(α • Q) ∈ stiefelTangentSubspace X := by
    have heq : -(α • Q) = stiefelCanonicalGrad X (-(α • G)) := by
      simp [Q]
    rw [heq]
    exact stiefelCanonicalGrad_mem_stiefelTangentSubspace hX (-(α • G))
  have hstep := sub_le_of_hasLipschitzGrad_retraction hf hgrad hR hX hΔ
  have hnorm : ‖-(α • Q)‖ ^ 2 = α ^ 2 * ‖Q‖ ^ 2 := by
    rw [norm_neg, norm_smul, Real.norm_of_nonneg hα, mul_pow]
  have hinner := inner_neg_smul_stiefelCanonicalGrad_le hX G (grad X) hα
  rw [hnorm] at hstep
  linarith

end RetractionBounds

/-! ### 3. Nontrivial positive, negative, and sharpness witnesses -/

section Witnesses

/-- Negative retraction witness: whenever `1 ≤ Fintype.card r ≤ Fintype.card n` (`[Nonempty r]`),
the constant zero map fails `Matrix.IsStiefelRetraction`. -/
theorem not_isStiefelRetraction_zero {n r : Type*} [Fintype n] [Fintype r] [DecidableEq r]
    [Nonempty r] (hcard : Fintype.card r ≤ Fintype.card n) :
    ¬ IsStiefelRetraction (fun (_ _ : Matrix n r ℝ) ↦ (0 : Matrix n r ℝ)) := by
  intro hR
  obtain ⟨X, hX⟩ := (stiefelMatrixSet_nonempty_iff n r).mpr hcard
  have h0_mem : (0 : Matrix n r ℝ) ∈ stiefelMatrixSet n r :=
    hR.mem_stiefelMatrixSet hX (Submodule.zero_mem _)
  have h01 : (0 : Matrix r r ℝ) = 1 := by
    simpa only [transpose_zero, Matrix.zero_mul] using
      isOrthonormalCols_iff.mp (mem_stiefelMatrixSet_iff.mp h0_mem)
  obtain ⟨j₀⟩ := ‹Nonempty r›
  have hcontra := congr_fun (congr_fun h01 j₀) j₀
  simp at hcontra

/-- Negative bounded-retraction witness: whenever `1 ≤ Fintype.card r ≤ Fintype.card n`,
the constant zero map fails `Matrix.HasStiefelRetractionBounds` for all `k₁, k₂ : ℝ`. -/
theorem not_hasStiefelRetractionBounds_zero {n r : Type*} [Fintype n] [Fintype r] [DecidableEq r]
    [Nonempty r] (hcard : Fintype.card r ≤ Fintype.card n) (k₁ k₂ : ℝ) :
    ¬ HasStiefelRetractionBounds (fun (_ _ : Matrix n r ℝ) ↦ (0 : Matrix n r ℝ)) k₁ k₂ :=
  fun hR ↦ not_isStiefelRetraction_zero hcard hR.isStiefelRetraction

/-- Concrete witness on `Matrix (Fin 2) (Fin 1) ℝ`: for `X = (1, 0)ᵀ` and `G = (0, 1)ᵀ`, we have
`X ∈ stiefelMatrixSet (Fin 2) (Fin 1)`, `stiefelCanonicalGrad X G = G ≠ 0`, strict inequality
`‖stiefelCanonicalGrad X G‖ ^ 2 < 2 * ⟪G, stiefelCanonicalGrad X G⟫` (`1 < 2`), equality in the
lower comparison `‖stiefelTangentProj X G‖ = ‖stiefelCanonicalGrad X G‖`, the polar retraction
satisfies `HasStiefelRetractionBounds _ 1 1` and `IsStiefelRetraction`, and the zero map fails
`IsStiefelRetraction`. -/
theorem stiefelCanonicalGrad_witness_fin2_fin1 :
    let X : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
    let G : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 1 then 1 else 0
    X ∈ stiefelMatrixSet (Fin 2) (Fin 1) ∧
      stiefelCanonicalGrad X G = G ∧
      stiefelCanonicalGrad X G ≠ 0 ∧
      ‖stiefelCanonicalGrad X G‖ ^ 2 < 2 * ⟪G, stiefelCanonicalGrad X G⟫ ∧
      ‖stiefelTangentProj X G‖ = ‖stiefelCanonicalGrad X G‖ ∧
      HasStiefelRetractionBounds (fun A Δ : Matrix (Fin 2) (Fin 1) ℝ ↦
        stiefelPolarFactor (A + Δ)) 1 1 ∧
      IsStiefelRetraction (fun A Δ : Matrix (Fin 2) (Fin 1) ℝ ↦
        stiefelPolarFactor (A + Δ)) ∧
      ¬ IsStiefelRetraction (fun (_ _ : Matrix (Fin 2) (Fin 1) ℝ) ↦ 0) := by
  intro X G
  have hX : X ∈ stiefelMatrixSet (Fin 2) (Fin 1) := by
    rw [mem_stiefelMatrixSet_iff, isOrthonormalCols_iff]
    ext i j
    fin_cases i; fin_cases j
    simp [X, Matrix.mul_apply]
  have hGtX : Gᵀ * X = 0 := by
    ext i j
    fin_cases i; fin_cases j
    simp [X, G, Matrix.mul_apply]
  have hQ : stiefelCanonicalGrad X G = G := by
    rw [stiefelCanonicalGrad_def, Matrix.mul_assoc, hGtX, Matrix.mul_zero, sub_zero]
  have hQ_ne : stiefelCanonicalGrad X G ≠ 0 := by
    rw [hQ]
    intro h0
    have h10 := congr_fun (congr_fun h0 1) 0
    simp [G] at h10
  have hG_sq : ‖G‖ ^ 2 = 1 := by
    have htr := Matrix.frobenius_norm_sq_eq_trace G
    rw [RCLike.ofReal_real_eq_id, id_eq, conjTranspose_eq_transpose_of_trivial,
      Matrix.trace_mul_comm] at htr
    have hGtG : Gᵀ * G = 1 := by
      ext i j
      fin_cases i; fin_cases j
      simp [G, Matrix.mul_apply]
    simp [htr, hGtG]
  have hstrict : ‖stiefelCanonicalGrad X G‖ ^ 2 < 2 * ⟪G, stiefelCanonicalGrad X G⟫ := by
    rw [hQ, real_inner_self_eq_norm_sq, hG_sq]
    norm_num
  have hG_tan : G ∈ stiefelTangentSubspace X := by
    rw [mem_stiefelTangentSubspace_iff]
    ext i j
    fin_cases i; fin_cases j
    simp [X, G, Matrix.mul_apply, Function.swap]
  have hproj_eq : ‖stiefelTangentProj X G‖ = ‖stiefelCanonicalGrad X G‖ := by
    rw [stiefelTangentProj_eq_self_of_mem hG_tan, hQ]
  exact ⟨hX, hQ, hQ_ne, hstrict, hproj_eq, hasStiefelRetractionBounds_polar,
    isStiefelRetraction_polar, not_isStiefelRetraction_zero (by decide)⟩

/-- Sharpness witness on `Matrix (Fin 2) (Fin 2) ℝ`: at `X = 1` with the skew-symmetric matrix
`G = [[0, 1], [-1, 0]]`, `stiefelCanonicalGrad X G = (2 : ℝ) • G ≠ 0`, simultaneously attaining
exact equality in `‖stiefelCanonicalGrad X G‖ ^ 2 = 2 * ⟪G, stiefelCanonicalGrad X G⟫`,
`‖stiefelCanonicalGrad X G‖ ^ 2 = 4 * ‖G‖ ^ 2`, and
`‖stiefelCanonicalGrad X G‖ = 2 * ‖stiefelTangentProj X G‖`. -/
theorem stiefelCanonicalGrad_sharp_witness_fin2_fin2 :
    let X : Matrix (Fin 2) (Fin 2) ℝ := 1
    let G : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
      if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0
    X ∈ stiefelMatrixSet (Fin 2) (Fin 2) ∧
      stiefelCanonicalGrad X G = (2 : ℝ) • G ∧
      stiefelCanonicalGrad X G ≠ 0 ∧
      ‖stiefelCanonicalGrad X G‖ ^ 2 = 2 * ⟪G, stiefelCanonicalGrad X G⟫ ∧
      ‖stiefelCanonicalGrad X G‖ ^ 2 = 4 * ‖G‖ ^ 2 ∧
      ‖stiefelCanonicalGrad X G‖ = 2 * ‖stiefelTangentProj X G‖ := by
  intro X G
  have hX : X ∈ stiefelMatrixSet (Fin 2) (Fin 2) := isOrthonormalCols_one
  have hGt : Gᵀ = -G := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [G]
  have hQ : stiefelCanonicalGrad X G = (2 : ℝ) • G := by
    rw [stiefelCanonicalGrad_def, hGt]
    change G - (1 : Matrix (Fin 2) (Fin 2) ℝ) * (-G) * 1 = (2 : ℝ) • G
    rw [Matrix.one_mul, Matrix.mul_one, sub_neg_eq_add, two_smul]
  have hQ_ne : stiefelCanonicalGrad X G ≠ 0 := by
    rw [hQ]
    intro h0
    have h01 := congr_fun (congr_fun h0 0) 1
    simp [G] at h01
  have hnorm_Q : ‖stiefelCanonicalGrad X G‖ = 2 * ‖G‖ := by
    rw [hQ, norm_smul, Real.norm_of_nonneg (by positivity)]
  have hinner_eq : ‖stiefelCanonicalGrad X G‖ ^ 2 = 2 * ⟪G, stiefelCanonicalGrad X G⟫ := by
    rw [hQ, norm_smul, Real.norm_of_nonneg (by positivity), real_inner_comm ((2 : ℝ) • G) G,
      frobenius_inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
    ring
  have hfour_eq : ‖stiefelCanonicalGrad X G‖ ^ 2 = 4 * ‖G‖ ^ 2 := by
    rw [hnorm_Q]
    ring
  have hG_tan : G ∈ stiefelTangentSubspace X := by
    rw [mem_stiefelTangentSubspace_iff, hGt]
    change (-G) * 1 + (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * G = 0
    simp
  have hproj_eq : ‖stiefelCanonicalGrad X G‖ = 2 * ‖stiefelTangentProj X G‖ := by
    rw [stiefelTangentProj_eq_self_of_mem hG_tan, hnorm_Q]
  exact ⟨hX, hQ, hQ_ne, hinner_eq, hfour_eq, hproj_eq⟩

end Witnesses

end Matrix
