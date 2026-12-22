module

public import PaperLib.Statistics.LinearModel.MultipleOLS
public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.Matrix.ColumnRowPartitioned

import Mathlib.Tactic.NormNum

/-!
# Partitioned Ordinary Least Squares and the Frisch--Waugh--Lovell Theorem

Finite-dimensional partitioned ordinary least squares (OLS), orthogonal projection and
residual-maker matrices, nested residual sum-of-squares dominance, Schur-complement inverse-Gram
blocks, and partial-orthogonality subvector invariance over arbitrary finite index types
`[Fintype ι]`, `[Fintype κ₀]`, `[Fintype κ₁]`, and `[Fintype κ_star]`, extending
`PaperLib.Statistics.LinearModel.MultipleOLS` in `ProbabilityTheory`.

## Main declarations

- `ProbabilityTheory.olsHatMatrix`, `ProbabilityTheory.residualMaker`,
  `ProbabilityTheory.olsHatMatrix_mulVec`, `ProbabilityTheory.residualMaker_mulVec`,
  `ProbabilityTheory.gramMatrix_residualMaker_mul`: totalized OLS projection and residual-maker
  matrices, symmetry, fitted/residual vector identities, and full-rank projection calculus.
- `ProbabilityTheory.olsObjective_fromCols_multipleOlsEstimate_le`,
  `ProbabilityTheory.sum_sq_multipleOlsResidual_fromCols_le`,
  `ProbabilityTheory.isUnit_det_gramMatrix_fromCols_left`,
  `ProbabilityTheory.isUnit_det_gramMatrix_fromCols_right`,
  `ProbabilityTheory.isUnit_det_gramMatrix_fromCols_residualMaker_iff`: nested RSS dominance and
  partitioned full-column-rank equivalence.
- `ProbabilityTheory.multipleOlsEstimate_fromCols_inl_residualMaker`,
  `ProbabilityTheory.multipleOlsEstimate_fromCols_inr_residualMaker`,
  `ProbabilityTheory.multipleOlsEstimate_fromCols_inl_eq_inv_transpose_mul`,
  `ProbabilityTheory.multipleOlsEstimate_residualMaker_mul_mulVec`,
  `ProbabilityTheory.multipleOlsResidual_fromCols_residualMaker`,
  `ProbabilityTheory.olsHatMatrix_fromCols`,
  `ProbabilityTheory.residualMaker_fromCols`,
  `ProbabilityTheory.gramMatrix_inv_fromCols_toBlocks₁₁`,
  `ProbabilityTheory.gramMatrix_inv_fromCols_toBlocks₂₂`: Frisch--Waugh--Lovell estimator, residual,
  orthogonal-projection, and Schur-complement inverse-Gram block identities.
- `ProbabilityTheory.multipleOlsEstimate_fromCols_orthog_inl`,
  `ProbabilityTheory.gramMatrix_inv_fromCols_orthog_toBlocks₁₁`,
  `ProbabilityTheory.residualMaker_fromCols_mul_eq_of_partialOrthog`,
  `ProbabilityTheory.multipleOlsEstimate_fromCols_partialOrthog_inl`,
  `ProbabilityTheory.gramMatrix_inv_fromCols_partialOrthog_toBlocks₁₁`,
  `ProbabilityTheory.frischWaughLovell_fin_three_non_orthog_shift`: orthogonal and partial
  orthogonality ($X_{\star}^{\mathsf{T}} M(X_0) X_1 = 0$) invariance and concrete witnesses.

## References

* Daniel R. Kowal, *Facilitating heterogeneous effect estimation via statistically efficient
  categorical modifiers*, arXiv:2408.00618 (2024) (source licensed under CC BY 4.0).
-/

public section

open scoped Matrix

namespace ProbabilityTheory

/-! ### Hat Matrix and Residual-Maker (Annihilator) Matrix -/

section HatMatrix

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- The ordinary least-squares hat (projection) matrix
$H(X) = X (X^{\mathsf{T}} X)^{-1} X^{\mathsf{T}} \in \mathbb{R}^{\iota \times \iota}$ of a design
matrix `X : Matrix ι κ ℝ`, totalized via the nonsingular inverse `(gramMatrix X)⁻¹`. -/
noncomputable def olsHatMatrix (X : Matrix ι κ ℝ) : Matrix ι ι ℝ := X * (gramMatrix X)⁻¹ * Xᵀ

/-- Definitional unfolding of `ProbabilityTheory.olsHatMatrix`. -/
lemma olsHatMatrix_def (X : Matrix ι κ ℝ) :
    olsHatMatrix X = X * (gramMatrix X)⁻¹ * Xᵀ := by
  rfl

/-- Entrywise characterization of `ProbabilityTheory.olsHatMatrix`. -/
@[simp, grind =]
lemma olsHatMatrix_apply (X : Matrix ι κ ℝ) (i i' : ι) :
    olsHatMatrix X i i' = (X * (gramMatrix X)⁻¹ * Xᵀ) i i' := by rfl

/-- The hat matrix `olsHatMatrix X` is unconditionally symmetric. -/
theorem olsHatMatrix_isSymm (X : Matrix ι κ ℝ) : (olsHatMatrix X).IsSymm := by
  rw [Matrix.IsSymm, olsHatMatrix_def, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.transpose_nonsing_inv, gramMatrix_transpose,
    Matrix.mul_assoc]

/-- Transpose invariance of `ProbabilityTheory.olsHatMatrix`. -/
@[simp, grind =]
lemma olsHatMatrix_transpose (X : Matrix ι κ ℝ) : (olsHatMatrix X)ᵀ = olsHatMatrix X :=
  olsHatMatrix_isSymm X

/-- Multiplying `y` by `olsHatMatrix X` yields the OLS fitted vector
`X *ᵥ multipleOlsEstimate X y`. -/
theorem olsHatMatrix_mulVec (X : Matrix ι κ ℝ) (y : ι → ℝ) :
    olsHatMatrix X *ᵥ y = X *ᵥ multipleOlsEstimate X y := by
  rw [olsHatMatrix_def, multipleOlsEstimate_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec]

/-- Under invertible Gram determinant, `olsHatMatrix X * X = X`. -/
theorem olsHatMatrix_mul_left {X : Matrix ι κ ℝ} (hX : IsUnit (gramMatrix X).det) :
    olsHatMatrix X * X = X := by
  rw [olsHatMatrix_def, Matrix.mul_assoc, Matrix.mul_assoc X, ← gramMatrix_def,
    Matrix.nonsing_inv_mul _ hX, Matrix.mul_one]

/-- Under invertible Gram determinant, `Xᵀ * olsHatMatrix X = Xᵀ`. -/
theorem transpose_mul_olsHatMatrix {X : Matrix ι κ ℝ} (hX : IsUnit (gramMatrix X).det) :
    Xᵀ * olsHatMatrix X = Xᵀ := by
  rw [olsHatMatrix_def, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← gramMatrix_def,
    Matrix.mul_nonsing_inv _ hX, Matrix.one_mul]

/-- Under invertible Gram determinant, `olsHatMatrix X` is idempotent. -/
theorem olsHatMatrix_mul_self {X : Matrix ι κ ℝ} (hX : IsUnit (gramMatrix X).det) :
    olsHatMatrix X * olsHatMatrix X = olsHatMatrix X := by
  conv_lhs => arg 2; rw [olsHatMatrix_def]
  rw [← Matrix.mul_assoc (olsHatMatrix X), ← Matrix.mul_assoc (olsHatMatrix X),
    olsHatMatrix_mul_left hX, ← olsHatMatrix_def]

end HatMatrix

section ResidualMaker

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The residual-maker (annihilator) matrix $M(X) = I_{\iota} - H(X)$ of `X : Matrix ι κ ℝ`. -/
noncomputable def residualMaker (X : Matrix ι κ ℝ) : Matrix ι ι ℝ := 1 - olsHatMatrix X

/-- Definitional unfolding of `ProbabilityTheory.residualMaker`. -/
lemma residualMaker_def (X : Matrix ι κ ℝ) : residualMaker X = 1 - olsHatMatrix X := by rfl

/-- Entrywise characterization of `ProbabilityTheory.residualMaker`. -/
@[simp, grind =]
lemma residualMaker_apply (X : Matrix ι κ ℝ) (i i' : ι) :
    residualMaker X i i' = (1 : Matrix ι ι ℝ) i i' - (X * (gramMatrix X)⁻¹ * Xᵀ) i i' := by
  rfl

/-- The residual-maker matrix `residualMaker X` is unconditionally symmetric. -/
theorem residualMaker_isSymm (X : Matrix ι κ ℝ) : (residualMaker X).IsSymm := by
  rw [Matrix.IsSymm, residualMaker_def, Matrix.transpose_sub, Matrix.transpose_one,
    olsHatMatrix_transpose]

/-- Transpose invariance of `ProbabilityTheory.residualMaker`. -/
@[simp, grind =]
lemma residualMaker_transpose (X : Matrix ι κ ℝ) : (residualMaker X)ᵀ = residualMaker X :=
  residualMaker_isSymm X

/-- Multiplying `y` by `residualMaker X` yields `multipleOlsResidual X y`. -/
theorem residualMaker_mulVec (X : Matrix ι κ ℝ) (y : ι → ℝ) :
    residualMaker X *ᵥ y = multipleOlsResidual X y := by
  ext i
  rw [residualMaker_def, Matrix.sub_mulVec, Matrix.one_mulVec, olsHatMatrix_mulVec, Pi.sub_apply,
    multipleOlsResidual_apply]

/-- Under invertible Gram determinant, `residualMaker X * X = 0`. -/
theorem residualMaker_mul_left {X : Matrix ι κ ℝ} (hX : IsUnit (gramMatrix X).det) :
    residualMaker X * X = 0 := by
  rw [residualMaker_def, Matrix.sub_mul, Matrix.one_mul, olsHatMatrix_mul_left hX, sub_self]

/-- Under invertible Gram determinant, `Xᵀ * residualMaker X = 0`. -/
theorem transpose_mul_residualMaker {X : Matrix ι κ ℝ} (hX : IsUnit (gramMatrix X).det) :
    Xᵀ * residualMaker X = 0 := by
  rw [residualMaker_def, Matrix.mul_sub, Matrix.mul_one, transpose_mul_olsHatMatrix hX, sub_self]

/-- Under invertible Gram determinant, `residualMaker X` is idempotent. -/
theorem residualMaker_mul_self {X : Matrix ι κ ℝ} (hX : IsUnit (gramMatrix X).det) :
    residualMaker X * residualMaker X = residualMaker X := by
  rw [residualMaker_def, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one,
    olsHatMatrix_mul_self hX, sub_self, sub_zero]

/-- Symmetry and idempotency of `residualMaker X` collapse `gramMatrix (residualMaker X * Z)` to
`Zᵀ * (residualMaker X * Z)`. -/
theorem gramMatrix_residualMaker_mul {κ' : Type*} {X : Matrix ι κ ℝ}
    (hX : IsUnit (gramMatrix X).det) (Z : Matrix ι κ' ℝ) :
    gramMatrix (residualMaker X * Z) = Zᵀ * (residualMaker X * Z) := by
  rw [gramMatrix_def, Matrix.transpose_mul, residualMaker_transpose, ← Matrix.mul_assoc,
    Matrix.mul_assoc Zᵀ (residualMaker X) (residualMaker X), residualMaker_mul_self hX,
    Matrix.mul_assoc]

end ResidualMaker

/-! ### Nested-Model RSS Dominance and Full-Rank Partition Characterization -/

section NestedModelAndRank

variable {ι κ₀ κ₁ : Type*} [Fintype ι] [Fintype κ₀] [DecidableEq κ₀]
  [Fintype κ₁] [DecidableEq κ₁]

/-- Adding columns `X₁` to a design matrix `X₀` cannot increase the minimum sum of squared
residuals: for every parameter vector `β₀ : κ₀ → ℝ`, the full-model OLS objective at
`multipleOlsEstimate (Matrix.fromCols X₀ X₁) y` is at most `olsObjective X₀ y β₀`. -/
theorem olsObjective_fromCols_multipleOlsEstimate_le {X₀ : Matrix ι κ₀ ℝ} {X₁ : Matrix ι κ₁ ℝ}
    (hX : IsUnit (gramMatrix (Matrix.fromCols X₀ X₁)).det) (y : ι → ℝ) (β₀ : κ₀ → ℝ) :
    olsObjective (Matrix.fromCols X₀ X₁) y (multipleOlsEstimate (Matrix.fromCols X₀ X₁) y) ≤
      olsObjective X₀ y β₀ := by
  have hext : olsObjective X₀ y β₀ =
      olsObjective (Matrix.fromCols X₀ X₁) y (Sum.elim β₀ 0) := by
    rw [olsObjective_def, olsObjective_def, Matrix.fromCols_mulVec_sumElim, Matrix.mulVec_zero,
      add_zero]
  rw [hext]
  exact olsObjective_multipleOlsEstimate_le hX y (Sum.elim β₀ 0)

/-- Nested residual sum-of-squares dominance: under full column rank of `Matrix.fromCols X₀ X₁`,
the squared Euclidean norm of `multipleOlsResidual (Matrix.fromCols X₀ X₁) y` is at most that of
`multipleOlsResidual X₀ y`. -/
theorem sum_sq_multipleOlsResidual_fromCols_le {X₀ : Matrix ι κ₀ ℝ} {X₁ : Matrix ι κ₁ ℝ}
    (hX : IsUnit (gramMatrix (Matrix.fromCols X₀ X₁)).det) (y : ι → ℝ) :
    (∑ i : ι, multipleOlsResidual (Matrix.fromCols X₀ X₁) y i ^ 2) ≤
      ∑ i : ι, multipleOlsResidual X₀ y i ^ 2 := by
  rw [← olsObjective_multipleOlsEstimate, ← olsObjective_multipleOlsEstimate]
  exact olsObjective_fromCols_multipleOlsEstimate_le hX y (multipleOlsEstimate X₀ y)

/-- Full column rank of a column-partitioned design `Matrix.fromCols X₀ X₁` implies full column
rank of its left block `X₀`. -/
theorem isUnit_det_gramMatrix_fromCols_left {X₀ : Matrix ι κ₀ ℝ} {X₁ : Matrix ι κ₁ ℝ}
    (hX : IsUnit (gramMatrix (Matrix.fromCols X₀ X₁)).det) :
    IsUnit (gramMatrix X₀).det := by
  rw [isUnit_det_gramMatrix_iff_injective] at hX ⊢
  intro u v huv
  have hsum : Matrix.fromCols X₀ X₁ *ᵥ Sum.elim u 0 =
      Matrix.fromCols X₀ X₁ *ᵥ Sum.elim v 0 := by
    rw [Matrix.fromCols_mulVec_sumElim, Matrix.fromCols_mulVec_sumElim, huv]
  have heq := hX hsum
  ext j
  simpa using congrFun heq (Sum.inl j)

/-- Full column rank of a column-partitioned design `Matrix.fromCols X₀ X₁` implies full column
rank of its right block `X₁`. -/
theorem isUnit_det_gramMatrix_fromCols_right {X₀ : Matrix ι κ₀ ℝ} {X₁ : Matrix ι κ₁ ℝ}
    (hX : IsUnit (gramMatrix (Matrix.fromCols X₀ X₁)).det) :
    IsUnit (gramMatrix X₁).det := by
  rw [isUnit_det_gramMatrix_iff_injective] at hX ⊢
  intro u v huv
  have hsum : Matrix.fromCols X₀ X₁ *ᵥ Sum.elim 0 u =
      Matrix.fromCols X₀ X₁ *ᵥ Sum.elim 0 v := by
    rw [Matrix.fromCols_mulVec_sumElim, Matrix.fromCols_mulVec_sumElim, huv]
  have heq := hX hsum
  ext j
  simpa using congrFun heq (Sum.inr j)

end NestedModelAndRank

section FromColsSwapHelpers

private lemma fromCols_mulVec_swap {ι κ₀ κ₁ : Type*} [Fintype κ₀] [Fintype κ₁]
    (X₀ : Matrix ι κ₀ ℝ) (X₁ : Matrix ι κ₁ ℝ) (z : κ₁ ⊕ κ₀ → ℝ) :
    Matrix.fromCols X₁ X₀ *ᵥ z = Matrix.fromCols X₀ X₁ *ᵥ (z ∘ Sum.swap) := by
  rw [Matrix.fromCols_mulVec, Matrix.fromCols_mulVec, add_comm]
  rfl

private lemma fromCols_mulVec_comp_swap {ι κ₀ κ₁ : Type*} [Fintype κ₀] [Fintype κ₁]
    (X₀ : Matrix ι κ₀ ℝ) (X₁ : Matrix ι κ₁ ℝ) (w : κ₀ ⊕ κ₁ → ℝ) :
    Matrix.fromCols X₁ X₀ *ᵥ (w ∘ Sum.swap) = Matrix.fromCols X₀ X₁ *ᵥ w := by
  rw [Matrix.fromCols_mulVec, Matrix.fromCols_mulVec, add_comm]
  rfl

end FromColsSwapHelpers

section PartitionedFullRankEquiv

variable {ι κ₀ κ₁ : Type*} [Fintype ι] [Fintype κ₀] [DecidableEq κ₀]
  [Fintype κ₁] [DecidableEq κ₁]

/-- Column-swapped design `[X₁  X₀]` preserves full column rank of `[X₀  X₁]`. -/
private lemma isUnit_det_gramMatrix_fromCols_swap {X₀ : Matrix ι κ₀ ℝ} {X₁ : Matrix ι κ₁ ℝ}
    (hX : IsUnit (gramMatrix (Matrix.fromCols X₀ X₁)).det) :
    IsUnit (gramMatrix (Matrix.fromCols X₁ X₀)).det := by
  rw [isUnit_det_gramMatrix_iff_injective] at hX ⊢
  intro u v huv
  have hswap_eq : Matrix.fromCols X₀ X₁ *ᵥ (u ∘ Sum.swap) =
      Matrix.fromCols X₀ X₁ *ᵥ (v ∘ Sum.swap) := by
    rw [← fromCols_mulVec_swap, ← fromCols_mulVec_swap, huv]
  have heq := hX hswap_eq
  ext (j | j)
  · exact congrFun heq (Sum.inr j)
  · exact congrFun heq (Sum.inl j)

/-- Partitioned full-rank equivalence: `Matrix.fromCols X₀ X₁` has invertible Gram determinant if
and only if `X₁` has invertible Gram determinant and the residualized block
`residualMaker X₁ * X₀` has invertible Gram determinant. -/
theorem isUnit_det_gramMatrix_fromCols_residualMaker_iff [DecidableEq ι]
    (X₀ : Matrix ι κ₀ ℝ) (X₁ : Matrix ι κ₁ ℝ) :
    IsUnit (gramMatrix (Matrix.fromCols X₀ X₁)).det ↔
      IsUnit (gramMatrix X₁).det ∧ IsUnit (gramMatrix (residualMaker X₁ * X₀)).det := by
  refine ⟨fun hX ↦ ⟨isUnit_det_gramMatrix_fromCols_right hX, ?_⟩, fun ⟨hX₁, hM⟩ ↦ ?_⟩
  · rw [isUnit_det_gramMatrix_iff_injective] at hX ⊢
    intro u v huv
    set b₀ : κ₀ → ℝ := u - v
    set c₁ : κ₁ → ℝ := multipleOlsEstimate X₁ (X₀ *ᵥ b₀)
    have hb₀ : (residualMaker X₁ * X₀) *ᵥ b₀ = 0 := by rw [Matrix.mulVec_sub, huv, sub_self]
    have hproj : X₀ *ᵥ b₀ = X₁ *ᵥ c₁ := by
      rw [← Matrix.mulVec_mulVec, residualMaker_def, Matrix.sub_mulVec, Matrix.one_mulVec,
        olsHatMatrix_mulVec] at hb₀
      exact sub_eq_zero.mp hb₀
    have hcomb : Matrix.fromCols X₀ X₁ *ᵥ Sum.elim b₀ (-c₁) = Matrix.fromCols X₀ X₁ *ᵥ 0 := by
      rw [Matrix.fromCols_mulVec_sumElim, Matrix.mulVec_neg, hproj, add_neg_cancel,
        Matrix.mulVec_zero]
    have hzero := hX hcomb
    have hb₀_zero : b₀ = 0 := funext fun j ↦ by simpa using congrFun hzero (Sum.inl j)
    exact sub_eq_zero.mp hb₀_zero
  · rw [isUnit_det_gramMatrix_iff_injective] at hX₁ hM ⊢
    intro u v huv
    set w : κ₀ ⊕ κ₁ → ℝ := u - v
    have hw : Matrix.fromCols X₀ X₁ *ᵥ w = 0 := by rw [Matrix.mulVec_sub, huv, sub_self]
    rw [Matrix.fromCols_mulVec] at hw
    have hann : (residualMaker X₁ * X₀) *ᵥ (w ∘ Sum.inl) = 0 := by
      have hmul := congrArg (residualMaker X₁).mulVec hw
      have hX₁_unit : IsUnit (gramMatrix X₁).det :=
        (isUnit_det_gramMatrix_iff_injective X₁).mpr hX₁
      rwa [Matrix.mulVec_zero, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
        residualMaker_mul_left hX₁_unit, Matrix.zero_mulVec, add_zero] at hmul
    have hw₀ : w ∘ Sum.inl = 0 := hM (by rw [hann, Matrix.mulVec_zero])
    have hw₁ : w ∘ Sum.inr = 0 := by
      rw [hw₀, Matrix.mulVec_zero, zero_add] at hw
      exact hX₁ (by rw [hw, Matrix.mulVec_zero])
    have hw_zero : w = 0 :=
      funext fun | Sum.inl j => congrFun hw₀ j | Sum.inr j => congrFun hw₁ j
    exact sub_eq_zero.mp hw_zero

end PartitionedFullRankEquiv

/-! ### Frisch--Waugh--Lovell Estimator, Residual, and Inverse-Gram Block Identities -/

section BlockNormalElim

variable {ι κ₀ κ₁ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ₀]
  [Fintype κ₁] [DecidableEq κ₁]

/-- Block Gaussian elimination on `gramMatrix (Matrix.fromCols X₀ X₁) *ᵥ w = Sum.elim r₀ r₁`:
eliminating the `Sum.inr` block using invertibility of `gramMatrix X₁` expresses both the
combined fitted vector and the Schur-complement equation for `w ∘ Sum.inl`. -/
private lemma fromCols_normalEq_elim {X₀ : Matrix ι κ₀ ℝ} {X₁ : Matrix ι κ₁ ℝ}
    (hX₁ : IsUnit (gramMatrix X₁).det) {w : κ₀ ⊕ κ₁ → ℝ} {r₀ : κ₀ → ℝ} {r₁ : κ₁ → ℝ}
    (hw : gramMatrix (Matrix.fromCols X₀ X₁) *ᵥ w = Sum.elim r₀ r₁) :
    (X₀ *ᵥ (w ∘ Sum.inl) + X₁ *ᵥ (w ∘ Sum.inr) =
        (residualMaker X₁ * X₀) *ᵥ (w ∘ Sum.inl) + X₁ *ᵥ ((gramMatrix X₁)⁻¹ *ᵥ r₁)) ∧
      gramMatrix (residualMaker X₁ * X₀) *ᵥ (w ∘ Sum.inl) =
        r₀ - X₀ᵀ *ᵥ (X₁ *ᵥ ((gramMatrix X₁)⁻¹ *ᵥ r₁)) := by
  have hblocks : Sum.elim (X₀ᵀ *ᵥ (X₀ *ᵥ (w ∘ Sum.inl) + X₁ *ᵥ (w ∘ Sum.inr)))
      (X₁ᵀ *ᵥ (X₀ *ᵥ (w ∘ Sum.inl) + X₁ *ᵥ (w ∘ Sum.inr))) = Sum.elim r₀ r₁ := by
    rwa [gramMatrix_def, ← Matrix.mulVec_mulVec, Matrix.transpose_fromCols,
      Matrix.fromRows_mulVec, Matrix.fromCols_mulVec] at hw
  have hinl : X₀ᵀ *ᵥ (X₀ *ᵥ (w ∘ Sum.inl) + X₁ *ᵥ (w ∘ Sum.inr)) = r₀ :=
    funext fun j ↦ by simpa using congrFun hblocks (Sum.inl j)
  have hinr : X₁ᵀ *ᵥ (X₀ *ᵥ (w ∘ Sum.inl)) + gramMatrix X₁ *ᵥ (w ∘ Sum.inr) = r₁ :=
    funext fun j ↦ by
      simpa [Matrix.mulVec_add, Matrix.mulVec_mulVec, gramMatrix_def] using
        congrFun hblocks (Sum.inr j)
  have hw₁ : w ∘ Sum.inr =
      (gramMatrix X₁)⁻¹ *ᵥ r₁ - multipleOlsEstimate X₁ (X₀ *ᵥ (w ∘ Sum.inl)) := by
    have hinv := congrArg (gramMatrix X₁)⁻¹.mulVec (eq_sub_of_add_eq' hinr)
    rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hX₁, Matrix.one_mulVec,
      Matrix.mulVec_sub, ← multipleOlsEstimate_def] at hinv
  have hfit : X₀ *ᵥ (w ∘ Sum.inl) + X₁ *ᵥ (w ∘ Sum.inr) =
      (residualMaker X₁ * X₀) *ᵥ (w ∘ Sum.inl) + X₁ *ᵥ ((gramMatrix X₁)⁻¹ *ᵥ r₁) := by
    rw [hw₁, Matrix.mulVec_sub, ← olsHatMatrix_mulVec, ← Matrix.mulVec_mulVec, residualMaker_def,
      Matrix.sub_mulVec, Matrix.one_mulVec]
    abel
  refine ⟨hfit, ?_⟩
  rw [hfit, Matrix.mulVec_add, Matrix.mulVec_mulVec, ← gramMatrix_residualMaker_mul hX₁ X₀] at hinl
  exact eq_sub_of_add_eq hinl

end BlockNormalElim

section FrischWaughLovellTheorem

variable {ι κ₀ κ₁ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ₀] [DecidableEq κ₀]
  [Fintype κ₁] [DecidableEq κ₁]

/-- Idempotency and symmetry of `residualMaker X₁` make double residualization in OLS identical to
residualizing only the regressors `X₀`:
`multipleOlsEstimate (residualMaker X₁ * X₀) (residualMaker X₁ *ᵥ y) =
  multipleOlsEstimate (residualMaker X₁ * X₀) y`. -/
theorem multipleOlsEstimate_residualMaker_mul_mulVec {X₀ : Matrix ι κ₀ ℝ} {X₁ : Matrix ι κ₁ ℝ}
    (hX₁ : IsUnit (gramMatrix X₁).det) (y : ι → ℝ) :
    multipleOlsEstimate (residualMaker X₁ * X₀) (residualMaker X₁ *ᵥ y) =
      multipleOlsEstimate (residualMaker X₁ * X₀) y := by
  rw [multipleOlsEstimate_def, multipleOlsEstimate_def]
  congr 1
  rw [Matrix.transpose_mul, residualMaker_transpose, ← Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec y (residualMaker X₁) (residualMaker X₁), residualMaker_mul_self hX₁,
    Matrix.mulVec_mulVec]

/-- **Frisch--Waugh--Lovell theorem (left subvector)**: under invertible Gram determinant of
`Matrix.fromCols X₀ X₁`, the `κ₀`-subvector of the full OLS estimator equals the OLS estimator of
`y` on the residualized design `residualMaker X₁ * X₀`. -/
theorem multipleOlsEstimate_fromCols_inl_residualMaker {X₀ : Matrix ι κ₀ ℝ} {X₁ : Matrix ι κ₁ ℝ}
    (hX : IsUnit (gramMatrix (Matrix.fromCols X₀ X₁)).det) (y : ι → ℝ) :
    multipleOlsEstimate (Matrix.fromCols X₀ X₁) y ∘ Sum.inl =
      multipleOlsEstimate (residualMaker X₁ * X₀) y := by
  obtain ⟨hX₁, hM⟩ := (isUnit_det_gramMatrix_fromCols_residualMaker_iff X₀ X₁).mp hX
  have hnorm : gramMatrix (Matrix.fromCols X₀ X₁) *ᵥ
      multipleOlsEstimate (Matrix.fromCols X₀ X₁) y = Sum.elim (X₀ᵀ *ᵥ y) (X₁ᵀ *ᵥ y) := by
    simpa [Matrix.transpose_fromCols, Matrix.fromRows_mulVec] using
      gramMatrix_mulVec_multipleOlsEstimate hX y
  have hschur := (fromCols_normalEq_elim hX₁ hnorm).2
  have hrhs : X₀ᵀ *ᵥ y - X₀ᵀ *ᵥ (X₁ *ᵥ ((gramMatrix X₁)⁻¹ *ᵥ (X₁ᵀ *ᵥ y))) =
      (residualMaker X₁ * X₀)ᵀ *ᵥ y := by
    rw [← multipleOlsEstimate_def, ← olsHatMatrix_mulVec, ← Matrix.mulVec_sub,
      Matrix.transpose_mul, residualMaker_transpose, ← Matrix.mulVec_mulVec, residualMaker_def,
      Matrix.sub_mulVec, Matrix.one_mulVec]
  rw [hrhs] at hschur
  have hinv := congrArg (gramMatrix (residualMaker X₁ * X₀))⁻¹.mulVec hschur
  rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hM, Matrix.one_mulVec,
    ← multipleOlsEstimate_def] at hinv

/-- **Frisch--Waugh--Lovell theorem (right subvector)**: under invertible Gram determinant of
`Matrix.fromCols X₀ X₁`, the `κ₁`-subvector of the full OLS estimator equals the OLS estimator of
`y` on `residualMaker X₀ * X₁`. -/
theorem multipleOlsEstimate_fromCols_inr_residualMaker {X₀ : Matrix ι κ₀ ℝ} {X₁ : Matrix ι κ₁ ℝ}
    (hX : IsUnit (gramMatrix (Matrix.fromCols X₀ X₁)).det) (y : ι → ℝ) :
    multipleOlsEstimate (Matrix.fromCols X₀ X₁) y ∘ Sum.inr =
      multipleOlsEstimate (residualMaker X₀ * X₁) y := by
  have hX_swap := isUnit_det_gramMatrix_fromCols_swap hX
  set βhat := multipleOlsEstimate (Matrix.fromCols X₀ X₁) y
  have hmin : IsMinOn (olsObjective (Matrix.fromCols X₁ X₀) y) Set.univ (βhat ∘ Sum.swap) := by
    intro v _
    change olsObjective (Matrix.fromCols X₁ X₀) y (βhat ∘ Sum.swap) ≤
      olsObjective (Matrix.fromCols X₁ X₀) y v
    rw [olsObjective_def, olsObjective_def, fromCols_mulVec_comp_swap X₀ X₁ βhat,
      fromCols_mulVec_swap X₀ X₁ v, ← olsObjective_def, ← olsObjective_def]
    exact olsObjective_multipleOlsEstimate_le hX y (v ∘ Sum.swap)
  have heq : βhat ∘ Sum.swap = multipleOlsEstimate (Matrix.fromCols X₁ X₀) y :=
    (isMinOn_olsObjective_iff_eq_multipleOlsEstimate hX_swap y (βhat ∘ Sum.swap)).mp hmin
  calc
    βhat ∘ Sum.inr = (βhat ∘ Sum.swap) ∘ Sum.inl := rfl
    _ = multipleOlsEstimate (Matrix.fromCols X₁ X₀) y ∘ Sum.inl := by rw [heq]
    _ = multipleOlsEstimate (residualMaker X₀ * X₁) y :=
      multipleOlsEstimate_fromCols_inl_residualMaker hX_swap y

/-- Closed-form asymmetrically projected Frisch--Waugh--Lovell formula
$\hat{\beta}_0 = (X_0^{\mathsf{T}} M(X_1) X_0)^{-1} (M(X_1) X_0)^{\mathsf{T}} y$. -/
theorem multipleOlsEstimate_fromCols_inl_eq_inv_transpose_mul
    {X₀ : Matrix ι κ₀ ℝ} {X₁ : Matrix ι κ₁ ℝ}
    (hX : IsUnit (gramMatrix (Matrix.fromCols X₀ X₁)).det) (y : ι → ℝ) :
    multipleOlsEstimate (Matrix.fromCols X₀ X₁) y ∘ Sum.inl =
      (X₀ᵀ * (residualMaker X₁ * X₀))⁻¹ *ᵥ ((residualMaker X₁ * X₀)ᵀ *ᵥ y) := by
  rw [multipleOlsEstimate_fromCols_inl_residualMaker hX y, multipleOlsEstimate_def,
    gramMatrix_residualMaker_mul (isUnit_det_gramMatrix_fromCols_right hX) X₀]

/-- **Frisch--Waugh--Lovell residual coincidence**: under invertible Gram determinant of
`Matrix.fromCols X₀ X₁`, the full-model residual vector equals the residual vector from regressing
`residualMaker X₁ *ᵥ y` on `residualMaker X₁ * X₀`. -/
theorem multipleOlsResidual_fromCols_residualMaker {X₀ : Matrix ι κ₀ ℝ} {X₁ : Matrix ι κ₁ ℝ}
    (hX : IsUnit (gramMatrix (Matrix.fromCols X₀ X₁)).det) (y : ι → ℝ) :
    multipleOlsResidual (Matrix.fromCols X₀ X₁) y =
      multipleOlsResidual (residualMaker X₁ * X₀) (residualMaker X₁ *ᵥ y) := by
  have hX₁ := isUnit_det_gramMatrix_fromCols_right hX
  have hnorm : gramMatrix (Matrix.fromCols X₀ X₁) *ᵥ
      multipleOlsEstimate (Matrix.fromCols X₀ X₁) y = Sum.elim (X₀ᵀ *ᵥ y) (X₁ᵀ *ᵥ y) := by
    simpa [Matrix.transpose_fromCols, Matrix.fromRows_mulVec] using
      gramMatrix_mulVec_multipleOlsEstimate hX y
  have hfit' : Matrix.fromCols X₀ X₁ *ᵥ multipleOlsEstimate (Matrix.fromCols X₀ X₁) y =
      (residualMaker X₁ * X₀) *ᵥ
        multipleOlsEstimate (residualMaker X₁ * X₀) (residualMaker X₁ *ᵥ y) +
        olsHatMatrix X₁ *ᵥ y := by
    rw [Matrix.fromCols_mulVec, (fromCols_normalEq_elim hX₁ hnorm).1, ← multipleOlsEstimate_def,
      ← olsHatMatrix_mulVec, multipleOlsEstimate_fromCols_inl_residualMaker hX y,
      ← multipleOlsEstimate_residualMaker_mul_mulVec hX₁ y]
  ext i
  rw [multipleOlsResidual_apply, hfit', multipleOlsResidual_apply, residualMaker_def,
    Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, Pi.add_apply]
  ring

private lemma eq_of_mulVec_eq {m n : Type*} [Fintype n]
    {A B : Matrix m n ℝ} (h : ∀ v : n → ℝ, A *ᵥ v = B *ᵥ v) : A = B := by
  classical
  ext i j
  simpa [Matrix.mulVec_single_one] using congrFun (h (Pi.single j 1)) i

/-- Orthogonal projection decomposition for a full-rank partitioned design:
`residualMaker (Matrix.fromCols X₀ X₁) = residualMaker X₀ - olsHatMatrix (residualMaker X₀ * X₁)`.
-/
theorem residualMaker_fromCols {X₀ : Matrix ι κ₀ ℝ} {X₁ : Matrix ι κ₁ ℝ}
    (hX : IsUnit (gramMatrix (Matrix.fromCols X₀ X₁)).det) :
    residualMaker (Matrix.fromCols X₀ X₁) =
      residualMaker X₀ - olsHatMatrix (residualMaker X₀ * X₁) := by
  have hX₀ := isUnit_det_gramMatrix_fromCols_left hX
  have hX_swap := isUnit_det_gramMatrix_fromCols_swap hX
  refine eq_of_mulVec_eq fun y ↦ ?_
  have hswap_res : multipleOlsResidual (Matrix.fromCols X₀ X₁) y =
      multipleOlsResidual (Matrix.fromCols X₁ X₀) y := by
    ext i
    rw [multipleOlsResidual_apply, multipleOlsResidual_apply, Matrix.fromCols_mulVec,
      Matrix.fromCols_mulVec, multipleOlsEstimate_fromCols_inl_residualMaker hX y,
      multipleOlsEstimate_fromCols_inr_residualMaker hX y,
      multipleOlsEstimate_fromCols_inl_residualMaker hX_swap y,
      multipleOlsEstimate_fromCols_inr_residualMaker hX_swap y, add_comm]
  have hhat_absorb : olsHatMatrix (residualMaker X₀ * X₁) * residualMaker X₀ =
      olsHatMatrix (residualMaker X₀ * X₁) := by
    rw [olsHatMatrix_def, Matrix.transpose_mul, residualMaker_transpose, Matrix.mul_assoc,
      Matrix.mul_assoc X₁ᵀ (residualMaker X₀) (residualMaker X₀), residualMaker_mul_self hX₀]
  rw [residualMaker_mulVec, hswap_res, multipleOlsResidual_fromCols_residualMaker hX_swap y,
    ← residualMaker_mulVec, residualMaker_def (residualMaker X₀ * X₁), Matrix.sub_mulVec,
    Matrix.one_mulVec, Matrix.mulVec_mulVec, hhat_absorb, ← Matrix.sub_mulVec]

/-- Hat-matrix orthogonal direct-sum decomposition for a full-rank partitioned design:
`olsHatMatrix (Matrix.fromCols X₀ X₁) = olsHatMatrix X₀ + olsHatMatrix (residualMaker X₀ * X₁)`. -/
theorem olsHatMatrix_fromCols {X₀ : Matrix ι κ₀ ℝ} {X₁ : Matrix ι κ₁ ℝ}
    (hX : IsUnit (gramMatrix (Matrix.fromCols X₀ X₁)).det) :
    olsHatMatrix (Matrix.fromCols X₀ X₁) =
      olsHatMatrix X₀ + olsHatMatrix (residualMaker X₀ * X₁) := by
  calc
    olsHatMatrix (Matrix.fromCols X₀ X₁) = 1 - residualMaker (Matrix.fromCols X₀ X₁) := by
      rw [residualMaker_def, sub_sub_cancel]
    _ = 1 - (residualMaker X₀ - olsHatMatrix (residualMaker X₀ * X₁)) := by
      rw [residualMaker_fromCols hX]
    _ = (1 - residualMaker X₀) + olsHatMatrix (residualMaker X₀ * X₁) := by abel
    _ = olsHatMatrix X₀ + olsHatMatrix (residualMaker X₀ * X₁) := by
      rw [residualMaker_def X₀, sub_sub_cancel]

/-- **Schur-complement top-left inverse-Gram block**: under invertible Gram determinant of
`Matrix.fromCols X₀ X₁`, the `(1, 1)` block of `(gramMatrix (Matrix.fromCols X₀ X₁))⁻¹` equals
`(gramMatrix (residualMaker X₁ * X₀))⁻¹`. -/
theorem gramMatrix_inv_fromCols_toBlocks₁₁ {X₀ : Matrix ι κ₀ ℝ} {X₁ : Matrix ι κ₁ ℝ}
    (hX : IsUnit (gramMatrix (Matrix.fromCols X₀ X₁)).det) :
    ((gramMatrix (Matrix.fromCols X₀ X₁))⁻¹).toBlocks₁₁ =
      (gramMatrix (residualMaker X₁ * X₀))⁻¹ := by
  obtain ⟨hX₁, hM⟩ := (isUnit_det_gramMatrix_fromCols_residualMaker_iff X₀ X₁).mp hX
  refine eq_of_mulVec_eq fun v ↦ ?_
  set w : κ₀ ⊕ κ₁ → ℝ := (gramMatrix (Matrix.fromCols X₀ X₁))⁻¹ *ᵥ Sum.elim v (0 : κ₁ → ℝ)
  have hw : gramMatrix (Matrix.fromCols X₀ X₁) *ᵥ w = Sum.elim v (0 : κ₁ → ℝ) := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hX, Matrix.one_mulVec]
  have hschur := (fromCols_normalEq_elim hX₁ hw).2
  rw [Matrix.mulVec_zero, Matrix.mulVec_zero, Matrix.mulVec_zero, sub_zero] at hschur
  have hw₀ : w ∘ Sum.inl = (gramMatrix (residualMaker X₁ * X₀))⁻¹ *ᵥ v := by
    have hinv := congrArg (gramMatrix (residualMaker X₁ * X₀))⁻¹.mulVec hschur
    rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hM, Matrix.one_mulVec] at hinv
  have hblock : ((gramMatrix (Matrix.fromCols X₀ X₁))⁻¹).toBlocks₁₁ *ᵥ v = w ∘ Sum.inl := by
    ext j
    simp [w, Matrix.toBlocks₁₁, Matrix.mulVec, dotProduct]
  rw [hblock, hw₀]

/-- **Schur-complement bottom-right inverse-Gram block**: under invertible Gram determinant of
`Matrix.fromCols X₀ X₁`, the `(2, 2)` block of `(gramMatrix (Matrix.fromCols X₀ X₁))⁻¹` equals
`(gramMatrix (residualMaker X₀ * X₁))⁻¹`. -/
theorem gramMatrix_inv_fromCols_toBlocks₂₂ {X₀ : Matrix ι κ₀ ℝ} {X₁ : Matrix ι κ₁ ℝ}
    (hX : IsUnit (gramMatrix (Matrix.fromCols X₀ X₁)).det) :
    ((gramMatrix (Matrix.fromCols X₀ X₁))⁻¹).toBlocks₂₂ =
      (gramMatrix (residualMaker X₀ * X₁))⁻¹ := by
  have hX_swap := isUnit_det_gramMatrix_fromCols_swap hX
  obtain ⟨hX₀, hM⟩ := (isUnit_det_gramMatrix_fromCols_residualMaker_iff X₁ X₀).mp hX_swap
  refine eq_of_mulVec_eq fun v ↦ ?_
  set w : κ₀ ⊕ κ₁ → ℝ := (gramMatrix (Matrix.fromCols X₀ X₁))⁻¹ *ᵥ Sum.elim (0 : κ₀ → ℝ) v
  have hw : gramMatrix (Matrix.fromCols X₀ X₁) *ᵥ w = Sum.elim (0 : κ₀ → ℝ) v := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hX, Matrix.one_mulVec]
  have hw_swap : gramMatrix (Matrix.fromCols X₁ X₀) *ᵥ (w ∘ Sum.swap) =
      Sum.elim v (0 : κ₀ → ℝ) := by
    rw [gramMatrix_def, ← Matrix.mulVec_mulVec, fromCols_mulVec_comp_swap,
      Matrix.transpose_fromCols, Matrix.fromRows_mulVec]
    rw [gramMatrix_def, ← Matrix.mulVec_mulVec, Matrix.transpose_fromCols,
      Matrix.fromRows_mulVec] at hw
    exact funext fun
      | Sum.inl j => by simpa using congrFun hw (Sum.inr j)
      | Sum.inr j => by simpa using congrFun hw (Sum.inl j)
  have hschur := (fromCols_normalEq_elim hX₀ hw_swap).2
  rw [Matrix.mulVec_zero, Matrix.mulVec_zero, Matrix.mulVec_zero, sub_zero] at hschur
  have hw₁ : w ∘ Sum.inr = (gramMatrix (residualMaker X₀ * X₁))⁻¹ *ᵥ v := by
    have hinv := congrArg (gramMatrix (residualMaker X₀ * X₁))⁻¹.mulVec hschur
    rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hM, Matrix.one_mulVec] at hinv
  have hblock : ((gramMatrix (Matrix.fromCols X₀ X₁))⁻¹).toBlocks₂₂ *ᵥ v = w ∘ Sum.inr := by
    ext j
    simp [w, Matrix.toBlocks₂₂, Matrix.mulVec, dotProduct]
  rw [hblock, hw₁]

end FrischWaughLovellTheorem

/-! ### Orthogonal and Three-Block Partial-Orthogonality Invariance -/

section TwoBlockOrthogonality

private lemma residualMaker_mul_eq_self_of_transpose_mul_eq_zero
    {ι κ₀ κ₁ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ₁] [DecidableEq κ₁]
    {X₀ : Matrix ι κ₀ ℝ} {X₁ : Matrix ι κ₁ ℝ} (horth : X₀ᵀ * X₁ = 0) :
    residualMaker X₁ * X₀ = X₀ := by
  have horth' : X₁ᵀ * X₀ = 0 := by
    rw [← Matrix.transpose_transpose X₀, ← Matrix.transpose_mul, horth, Matrix.transpose_zero]
  rw [residualMaker_def, Matrix.sub_mul, Matrix.one_mul, olsHatMatrix_def, Matrix.mul_assoc,
    Matrix.mul_assoc X₁, horth', Matrix.mul_zero, Matrix.mul_zero, sub_zero]

variable {ι κ₀ κ₁ : Type*} [Fintype ι] [Fintype κ₀] [DecidableEq κ₀]
  [Fintype κ₁] [DecidableEq κ₁]

/-- Two-block orthogonal invariance of the OLS estimator: when `X₀ᵀ * X₁ = 0` and
`Matrix.fromCols X₀ X₁` has full column rank, including `X₁` leaves the `X₀` coefficient estimate
unchanged (`multipleOlsEstimate (Matrix.fromCols X₀ X₁) y ∘ Sum.inl = multipleOlsEstimate X₀ y`). -/
theorem multipleOlsEstimate_fromCols_orthog_inl {X₀ : Matrix ι κ₀ ℝ} {X₁ : Matrix ι κ₁ ℝ}
    (hX : IsUnit (gramMatrix (Matrix.fromCols X₀ X₁)).det) (horth : X₀ᵀ * X₁ = 0) (y : ι → ℝ) :
    multipleOlsEstimate (Matrix.fromCols X₀ X₁) y ∘ Sum.inl = multipleOlsEstimate X₀ y := by
  classical
  rw [multipleOlsEstimate_fromCols_inl_residualMaker hX y,
    residualMaker_mul_eq_self_of_transpose_mul_eq_zero horth]

/-- Two-block orthogonal invariance of the inverse-Gram block: when `X₀ᵀ * X₁ = 0` and
`Matrix.fromCols X₀ X₁` has full column rank,
`((gramMatrix (Matrix.fromCols X₀ X₁))⁻¹).toBlocks₁₁ = (gramMatrix X₀)⁻¹`. -/
theorem gramMatrix_inv_fromCols_orthog_toBlocks₁₁ {X₀ : Matrix ι κ₀ ℝ} {X₁ : Matrix ι κ₁ ℝ}
    (hX : IsUnit (gramMatrix (Matrix.fromCols X₀ X₁)).det) (horth : X₀ᵀ * X₁ = 0) :
    ((gramMatrix (Matrix.fromCols X₀ X₁))⁻¹).toBlocks₁₁ = (gramMatrix X₀)⁻¹ := by
  classical
  rw [gramMatrix_inv_fromCols_toBlocks₁₁ hX,
    residualMaker_mul_eq_self_of_transpose_mul_eq_zero horth]

end TwoBlockOrthogonality

section ThreeBlockPartialOrthogonality

variable {ι κ_star κ₀ κ₁ : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype κ₀] [DecidableEq κ₀] [Fintype κ₁] [DecidableEq κ₁]

/-- Partial-orthogonality residualization identity: if `Matrix.fromCols X₀ X₁` has full column
rank and `X_star` is orthogonal to `X₁` after partialling out `X₀`
(`X_starᵀ * (residualMaker X₀ * X₁) = 0`), then partialling out `Matrix.fromCols X₀ X₁` from
`X_star` coincides with partialling out `X₀` alone. -/
theorem residualMaker_fromCols_mul_eq_of_partialOrthog
    {X_star : Matrix ι κ_star ℝ} {X₀ : Matrix ι κ₀ ℝ} {X₁ : Matrix ι κ₁ ℝ}
    (hX₀₁ : IsUnit (gramMatrix (Matrix.fromCols X₀ X₁)).det)
    (horth : X_starᵀ * (residualMaker X₀ * X₁) = 0) :
    residualMaker (Matrix.fromCols X₀ X₁) * X_star = residualMaker X₀ * X_star := by
  have horth' : (residualMaker X₀ * X₁)ᵀ * X_star = 0 := by
    rw [← Matrix.transpose_transpose X_star, ← Matrix.transpose_mul, horth,
      Matrix.transpose_zero]
  rw [residualMaker_fromCols hX₀₁, Matrix.sub_mul, olsHatMatrix_def, Matrix.mul_assoc,
    Matrix.mul_assoc (residualMaker X₀ * X₁), horth', Matrix.mul_zero, Matrix.mul_zero, sub_zero]

section FullRankThreeBlock

variable [Fintype κ_star] [DecidableEq κ_star]

/-- **Three-block partial-orthogonality estimator invariance**: under full column rank of
`Matrix.fromCols X_star (Matrix.fromCols X₀ X₁)` and partial orthogonality
`X_starᵀ * (residualMaker X₀ * X₁) = 0`, adding `X₁` to `Matrix.fromCols X_star X₀` leaves the
`X_star` OLS subvector unchanged. -/
theorem multipleOlsEstimate_fromCols_partialOrthog_inl
    {X_star : Matrix ι κ_star ℝ} {X₀ : Matrix ι κ₀ ℝ} {X₁ : Matrix ι κ₁ ℝ}
    (hX : IsUnit (gramMatrix (Matrix.fromCols X_star (Matrix.fromCols X₀ X₁))).det)
    (horth : X_starᵀ * (residualMaker X₀ * X₁) = 0) (y : ι → ℝ) :
    multipleOlsEstimate (Matrix.fromCols X_star (Matrix.fromCols X₀ X₁)) y ∘ Sum.inl =
      multipleOlsEstimate (Matrix.fromCols X_star X₀) y ∘ Sum.inl := by
  obtain ⟨hX₀₁, hM_full⟩ :=
    (isUnit_det_gramMatrix_fromCols_residualMaker_iff X_star (Matrix.fromCols X₀ X₁)).mp hX
  have hM_eq := residualMaker_fromCols_mul_eq_of_partialOrthog hX₀₁ horth
  have hX_red : IsUnit (gramMatrix (Matrix.fromCols X_star X₀)).det :=
    (isUnit_det_gramMatrix_fromCols_residualMaker_iff X_star X₀).mpr
      ⟨isUnit_det_gramMatrix_fromCols_left hX₀₁, hM_eq ▸ hM_full⟩
  rw [multipleOlsEstimate_fromCols_inl_residualMaker hX y, hM_eq,
    ← multipleOlsEstimate_fromCols_inl_residualMaker hX_red y]

/-- **Three-block partial-orthogonality inverse-Gram block invariance**: under full column rank of
`Matrix.fromCols X_star (Matrix.fromCols X₀ X₁)` and partial orthogonality
`X_starᵀ * (residualMaker X₀ * X₁) = 0`, the `κ_star × κ_star` top-left inverse-Gram block is
invariant to the inclusion of `X₁`. -/
theorem gramMatrix_inv_fromCols_partialOrthog_toBlocks₁₁
    {X_star : Matrix ι κ_star ℝ} {X₀ : Matrix ι κ₀ ℝ} {X₁ : Matrix ι κ₁ ℝ}
    (hX : IsUnit (gramMatrix (Matrix.fromCols X_star (Matrix.fromCols X₀ X₁))).det)
    (horth : X_starᵀ * (residualMaker X₀ * X₁) = 0) :
    ((gramMatrix (Matrix.fromCols X_star (Matrix.fromCols X₀ X₁)))⁻¹).toBlocks₁₁ =
      ((gramMatrix (Matrix.fromCols X_star X₀))⁻¹).toBlocks₁₁ := by
  obtain ⟨hX₀₁, hM_full⟩ :=
    (isUnit_det_gramMatrix_fromCols_residualMaker_iff X_star (Matrix.fromCols X₀ X₁)).mp hX
  have hM_eq := residualMaker_fromCols_mul_eq_of_partialOrthog hX₀₁ horth
  have hX_red : IsUnit (gramMatrix (Matrix.fromCols X_star X₀)).det :=
    (isUnit_det_gramMatrix_fromCols_residualMaker_iff X_star X₀).mpr
      ⟨isUnit_det_gramMatrix_fromCols_left hX₀₁, hM_eq ▸ hM_full⟩
  rw [gramMatrix_inv_fromCols_toBlocks₁₁ hX, hM_eq,
    ← gramMatrix_inv_fromCols_toBlocks₁₁ hX_red]

end FullRankThreeBlock

end ThreeBlockPartialOrthogonality

/-! ### Concrete Non-Degenerate Witnesses -/

section FrischWaughLovellWitnesses

/-- Concrete `Fin 4` full-rank three-block witness (`X_star = [1, 1, 0, 0]ᵀ`,
`X₀ = [1, 1, 1, 1]ᵀ`, `X₁ = [1, 0, 1, 0]ᵀ`) where `X_starᵀ * X₁ ≠ 0` (non-orthogonal raw columns)
yet `X_starᵀ * (residualMaker X₀ * X₁) = 0` (exact partial orthogonality after demeaning by `X₀`),
verifying subvector estimator and inverse-Gram block invariance for every response `y`. -/
example :
    let X_star : Matrix (Fin 4) (Fin 1) ℝ := Matrix.of fun i _ ↦ ![1, 1, 0, 0] i
    let X₀ : Matrix (Fin 4) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
    let X₁ : Matrix (Fin 4) (Fin 1) ℝ := Matrix.of fun i _ ↦ ![1, 0, 1, 0] i
    IsUnit (gramMatrix (Matrix.fromCols X_star (Matrix.fromCols X₀ X₁))).det ∧
      X_starᵀ * X₁ ≠ 0 ∧
      X_starᵀ * (residualMaker X₀ * X₁) = 0 ∧
      (∀ y : Fin 4 → ℝ,
        multipleOlsEstimate (Matrix.fromCols X_star (Matrix.fromCols X₀ X₁)) y ∘ Sum.inl =
          multipleOlsEstimate (Matrix.fromCols X_star X₀) y ∘ Sum.inl) ∧
      ((gramMatrix (Matrix.fromCols X_star (Matrix.fromCols X₀ X₁)))⁻¹).toBlocks₁₁ =
        ((gramMatrix (Matrix.fromCols X_star X₀))⁻¹).toBlocks₁₁ := by
  intro X_star X₀ X₁
  have hfull : IsUnit (gramMatrix (Matrix.fromCols X_star (Matrix.fromCols X₀ X₁))).det := by
    rw [isUnit_det_gramMatrix_iff_injective]
    intro u v huv
    have hdiff : Matrix.fromCols X_star (Matrix.fromCols X₀ X₁) *ᵥ (u - v) = 0 := by
      rw [Matrix.mulVec_sub, huv, sub_self]
    rw [Matrix.fromCols_mulVec, Matrix.fromCols_mulVec] at hdiff
    have h1 := congrFun hdiff 1
    have h2 := congrFun hdiff 2
    have h3 := congrFun hdiff 3
    simp [Matrix.mulVec, dotProduct, X_star, X₀, X₁] at h1 h2 h3
    ext x
    rcases x with j | j | j <;> rw [Subsingleton.elim j 0] <;> linarith
  have hX₀ : IsUnit (gramMatrix X₀).det :=
    isUnit_det_gramMatrix_fromCols_left (isUnit_det_gramMatrix_fromCols_right hfull)
  have hraw : X_starᵀ * X₁ ≠ 0 := by
    intro hzero
    have h00 := congrFun (congrFun hzero 0) 0
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four, Matrix.of_apply,
      Matrix.zero_apply, X_star, X₁] at h00
    norm_num at h00
  have hporth : X_starᵀ * (residualMaker X₀ * X₁) = 0 := by
    let r₁ : Matrix (Fin 4) (Fin 1) ℝ := Matrix.of fun i _ ↦ ![1 / 2, -(1 / 2), 1 / 2, -(1 / 2)] i
    have hX₁_decomp : X₁ = (1 / 2 : ℝ) • X₀ + r₁ := by
      ext i j
      fin_cases i <;> simp [X₁, X₀, r₁] <;> norm_num
    have hr₁_X₀ : r₁ᵀ * X₀ = 0 := by
      ext j k
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four, Matrix.of_apply,
        Matrix.zero_apply, X₀, r₁]
      norm_num
    have hM_X₁ : residualMaker X₀ * X₁ = r₁ := by
      rw [hX₁_decomp, Matrix.mul_add, Matrix.mul_smul, residualMaker_mul_left hX₀, smul_zero,
        zero_add, residualMaker_mul_eq_self_of_transpose_mul_eq_zero hr₁_X₀]
    rw [hM_X₁]
    ext j k
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four, Matrix.of_apply,
      Matrix.zero_apply, X_star, r₁]
    norm_num
  exact ⟨hfull, hraw, hporth,
    fun y ↦ multipleOlsEstimate_fromCols_partialOrthog_inl hfull hporth y,
    gramMatrix_inv_fromCols_partialOrthog_toBlocks₁₁ hfull hporth⟩

/-- Concrete `Fin 3` full-rank sharpness witness (`X₀ = [1, 1, 0]ᵀ`, `X₁ = [1, 0, 1]ᵀ`,
`y = [1, 0, 1]ᵀ`) where `X₀ᵀ * X₁ ≠ 0` and omitting `X₁` shifts the `X₀` OLS estimate away from
its partitioned value (`0 ≠ 1 / 2`). -/
theorem frischWaughLovell_fin_three_non_orthog_shift :
    let X₀ : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of fun i _ ↦ ![1, 1, 0] i
    let X₁ : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of fun i _ ↦ ![1, 0, 1] i
    let y : Fin 3 → ℝ := ![1, 0, 1]
    IsUnit (gramMatrix (Matrix.fromCols X₀ X₁)).det ∧
      X₀ᵀ * X₁ ≠ 0 ∧
      multipleOlsEstimate (Matrix.fromCols X₀ X₁) y ∘ Sum.inl ≠ multipleOlsEstimate X₀ y := by
  intro X₀ X₁ y
  have hfull : IsUnit (gramMatrix (Matrix.fromCols X₀ X₁)).det := by
    rw [isUnit_det_gramMatrix_iff_injective]
    intro u v huv
    have hdiff : Matrix.fromCols X₀ X₁ *ᵥ (u - v) = 0 := by
      rw [Matrix.mulVec_sub, huv, sub_self]
    rw [Matrix.fromCols_mulVec] at hdiff
    have h1 := congrFun hdiff 1
    have h2 := congrFun hdiff 2
    simp [Matrix.mulVec, dotProduct, X₀, X₁] at h1 h2
    ext x
    rcases x with j | j <;> rw [Subsingleton.elim j 0] <;> linarith
  have hX₀ : IsUnit (gramMatrix X₀).det := isUnit_det_gramMatrix_fromCols_left hfull
  have hnonorth : X₀ᵀ * X₁ ≠ 0 := by
    intro hzero
    have h00 := congrFun (congrFun hzero 0) 0
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, Matrix.of_apply,
      Matrix.zero_apply, X₀, X₁] at h00
    norm_num at h00
  refine ⟨hfull, hnonorth, fun heq ↦ ?_⟩
  have hy_eq : y = Matrix.fromCols X₀ X₁ *ᵥ Sum.elim (0 : Fin 1 → ℝ) (fun _ ↦ 1) := by
    ext i
    fin_cases i <;> simp [y, X₀, X₁, Matrix.mulVec, dotProduct]
  have hinl_zero : multipleOlsEstimate (Matrix.fromCols X₀ X₁) y ∘ Sum.inl = 0 := by
    rw [hy_eq, multipleOlsEstimate_mulVec hfull]
    rfl
  have hnorm₀ := gramMatrix_mulVec_multipleOlsEstimate hX₀ y
  rw [heq.symm.trans hinl_zero, Matrix.mulVec_zero] at hnorm₀
  have h0 := congrFun hnorm₀ 0
  simp only [Pi.zero_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.transpose_apply,
    Matrix.of_apply, X₀, y] at h0
  norm_num at h0

end FrischWaughLovellWitnesses

end ProbabilityTheory
