/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Optimization.FirstOrder.PullbackNaturalGradient.Euclidean
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Matrix.Sqrt

import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Matrix.PosDef

/-!
# Rank-Deficient Coordinate Pullback Natural Gradient and Metric Orthogonal Projection

This module extends `PaperLib.Optimization.FirstOrder.PullbackNaturalGradient.Euclidean` from
full-column-rank Jacobians to arbitrary (possibly rank-deficient) Jacobian matrices
`J : Matrix (Fin n) (Fin m) ℝ` over a symmetric positive-definite ambient metric
`G_Y : Matrix (Fin n) (Fin n) ℝ`:

* **Square-root-conjugated orthogonal projection**: defines
  `rangeOrthProjMatrix J G_Y = S⁻¹ * P₀ * S`, where `S = CFC.sqrt G_Y` and `P₀` is the Euclidean
  orthogonal projection onto `range (S * J)` in `EuclideanSpace ℝ (Fin n)`. Proves idempotence,
  column-range invariance (`P * J = J`), `G_Y`-self-adjointness (`G_Y * P = Pᵀ * G_Y`),
  `G_Y`-orthogonality (`Pᵀ * G_Y * (1 - P) = 0`), invariance under range-preserving
  reparameterizations (`range J₁ = range J₂ → P(J₁, G_Y) = P(J₂, G_Y)`), and agreement with
  `metricOrthProjMatrix J G_Y` whenever `J.mulVecLin` is injective.
* **Minimum-norm pullback natural gradient solver**: defines `pinvPullbackNgdDir J G_Y g_Lbar` as
  the unique minimum-Euclidean-norm solution in `(ker (CFC.sqrt G_Y * J))ᗮ` to the normal
  equation `(Jᵀ * G_Y * J) *ᵥ dx = -(Jᵀ *ᵥ g_Lbar)`, proves that every normal-equation solution
  pushes forward under `J` to `-rangeOrthProjMatrix J G_Y *ᵥ (G_Y⁻¹ *ᵥ g_Lbar)`, and establishes
  strict descent `(Jᵀ *ᵥ g_Lbar) ⬝ᵥ dx < 0` whenever `Jᵀ *ᵥ g_Lbar ≠ 0`.
* **Metric quadratic norm & target-direction alignment**: defines
  `metricQuadNormSq G_Y w = w ⬝ᵥ (G_Y *ᵥ w)`, proves the `G_Y`-Pythagorean decomposition for
  projected directions, the three-term `G_Y`-norm error bound relative to an ambient target
  direction `y_fxmin - y`, and exact recovery when the ambient natural gradient lies in
  `range J` and `y_fxmin = y_min`.
* **Concrete `Fin 2` rank-deficient witness**: exhibits a singular `2 × 2` pullback metric
  matrix with rank-1 Jacobian where `pinvPullbackNgdDir` solves the degenerate normal system and
  achieves strict descent.

## Main declarations

* `Optimization.NaturalGradient.rangeOrthProjMatrix`,
  `Optimization.NaturalGradient.rangeOrthProjMatrix_def`,
  `Optimization.NaturalGradient.rangeOrthProjMatrix_mul_self`,
  `Optimization.NaturalGradient.rangeOrthProjMatrix_mul_right`,
  `Optimization.NaturalGradient.rangeOrthProjMatrix_selfAdjoint`,
  `Optimization.NaturalGradient.rangeOrthProjMatrix_orth`,
  `Optimization.NaturalGradient.rangeOrthProjMatrix_mulVec_eq_self`,
  `Optimization.NaturalGradient.dotProduct_rangeOrthProjMatrix_mulVec_eq_zero`,
  `Optimization.NaturalGradient.eq_rangeOrthProjMatrix_of_mem_range_of_orth`,
  `Optimization.NaturalGradient.rangeOrthProjMatrix_eq_metricOrthProjMatrix`,
  `Optimization.NaturalGradient.rangeOrthProjMatrix_eq_of_same_range`.
* `Optimization.NaturalGradient.pinvPullbackNgdDir`,
  `Optimization.NaturalGradient.pinvPullbackNgdDir_def`,
  `Optimization.NaturalGradient.pinvPullbackNgdDir_orth_ker`,
  `Optimization.NaturalGradient.pullbackMetricMatrix_mulVec_pinvPullbackNgdDir`,
  `Optimization.NaturalGradient.mulVec_eq_neg_rangeOrthProjMatrix_of_pullbackMetricMatrix`,
  `Optimization.NaturalGradient.dotProduct_neg_pullbackNgd_lt_zero`,
  `Optimization.NaturalGradient.rangeRestriction_posDef_of_posDef`.
* `Optimization.NaturalGradient.metricQuadNormSq`,
  `Optimization.NaturalGradient.metricQuadNormSq_def`,
  `Optimization.NaturalGradient.metricQuadNormSq_nonneg`,
  `Optimization.NaturalGradient.metricQuadNormSq_pos_iff`,
  `Optimization.NaturalGradient.pullbackNgd_target_pythagoras`,
  `Optimization.NaturalGradient.pullbackNgd_target_error_bound`,
  `Optimization.NaturalGradient.pullbackNgd_target_exact_of_aligned`.
* `Optimization.NaturalGradient.witnessRankDeficientPullback_fin_two`.

## Source notes

None.

## References

* Shaojun Dong, Fengyu Le, Meng Zhang, Si-Jing Tao, Chao Wang, et al., *Generalization to the
  Natural Gradient Descent*, arXiv:2210.02764 (2022) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open scoped InnerProductSpace Matrix MatrixOrder

namespace Optimization.NaturalGradient

/-! ### 1. Square-Root-Conjugated Metric Orthogonal Projection -/

section RangeOrthProj

variable {n m : ℕ}

private lemma inner_toLp_toLp (u v : Fin n → ℝ) :
    ⟪WithLp.toLp 2 u, WithLp.toLp 2 v⟫_ℝ = u ⬝ᵥ v := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]

private lemma mulVec_dotProduct_eq (A : Matrix (Fin n) (Fin m) ℝ) (u : Fin m → ℝ) (v : Fin n → ℝ) :
    (A *ᵥ u) ⬝ᵥ v = u ⬝ᵥ (Aᵀ *ᵥ v) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  ring

private lemma dotProduct_mulVec_eq (A : Matrix (Fin n) (Fin m) ℝ) (u : Fin n → ℝ) (v : Fin m → ℝ) :
    u ⬝ᵥ (A *ᵥ v) = (Aᵀ *ᵥ u) ⬝ᵥ v := by
  rw [dotProduct_comm, mulVec_dotProduct_eq, dotProduct_comm]

private lemma dotProduct_mulVec_symm {G : Matrix (Fin n) (Fin n) ℝ} (hG : Gᵀ = G)
    (u v : Fin n → ℝ) :
    u ⬝ᵥ (G *ᵥ v) = v ⬝ᵥ (G *ᵥ u) := by
  rw [dotProduct_mulVec_eq, hG, dotProduct_comm]

private lemma single_dotProduct_eq (i : Fin n) (x : Fin n → ℝ) :
    Pi.single i (1 : ℝ) ⬝ᵥ x = x i := by
  simp [dotProduct, Pi.single_apply]

private lemma dotProduct_single_eq (x : Fin n → ℝ) (i : Fin n) :
    x ⬝ᵥ Pi.single i (1 : ℝ) = x i := by
  simp [dotProduct, Pi.single_apply]

private lemma matrix_eq_of_mulVec_eq {A B : Matrix (Fin n) (Fin m) ℝ}
    (h : ∀ v : Fin m → ℝ, A *ᵥ v = B *ᵥ v) : A = B := by
  ext i j
  have hij := congrFun (h (Pi.single j 1)) i
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using hij

private lemma sqrt_mul_self_of_posDef {G_Y : Matrix (Fin n) (Fin n) ℝ} (hG : G_Y.PosDef) :
    CFC.sqrt G_Y * CFC.sqrt G_Y = G_Y :=
  CFC.sqrt_mul_sqrt_self G_Y hG.posSemidef.nonneg

private lemma transpose_sqrt_of_posDef (G_Y : Matrix (Fin n) (Fin n) ℝ) :
    (CFC.sqrt G_Y)ᵀ = CFC.sqrt G_Y := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
    (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg G_Y)).isHermitian.eq]

private lemma isUnit_sqrt_of_posDef {G_Y : Matrix (Fin n) (Fin n) ℝ} (hG : G_Y.PosDef) :
    IsUnit (CFC.sqrt G_Y) :=
  hG.isStrictlyPositive.isUnit_cfcSqrt G_Y

private lemma sqrt_mul_inv_of_posDef {G_Y : Matrix (Fin n) (Fin n) ℝ} (hG : G_Y.PosDef) :
    CFC.sqrt G_Y * (CFC.sqrt G_Y)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 (isUnit_sqrt_of_posDef hG))

private lemma inv_sqrt_mul_of_posDef {G_Y : Matrix (Fin n) (Fin n) ℝ} (hG : G_Y.PosDef) :
    (CFC.sqrt G_Y)⁻¹ * CFC.sqrt G_Y = 1 :=
  Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 (isUnit_sqrt_of_posDef hG))

private lemma transpose_inv_sqrt_of_posDef (G_Y : Matrix (Fin n) (Fin n) ℝ) :
    ((CFC.sqrt G_Y)⁻¹)ᵀ = (CFC.sqrt G_Y)⁻¹ := by
  rw [Matrix.transpose_nonsing_inv, transpose_sqrt_of_posDef]

private def sqrtRangeSubspace (J : Matrix (Fin n) (Fin m) ℝ) (G_Y : Matrix (Fin n) (Fin n) ℝ) :
    Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
  (LinearMap.range (CFC.sqrt G_Y * J).mulVecLin).map
    (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toLinearMap

private def euclidRangeProjMatrix (J : Matrix (Fin n) (Fin m) ℝ) (G_Y : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  LinearMap.toMatrix'
    ((WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).toLinearMap ∘ₗ
      (sqrtRangeSubspace J G_Y).starProjection.toLinearMap ∘ₗ
      (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toLinearMap)

private lemma euclidRangeProjMatrix_mulVec (J : Matrix (Fin n) (Fin m) ℝ)
    (G_Y : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    euclidRangeProjMatrix J G_Y *ᵥ x =
      ((sqrtRangeSubspace J G_Y).starProjection (WithLp.toLp 2 x)).ofLp := by
  rw [euclidRangeProjMatrix, LinearMap.toMatrix'_mulVec]
  rfl

private lemma euclidRangeProjMatrix_mul_self (J : Matrix (Fin n) (Fin m) ℝ)
    (G_Y : Matrix (Fin n) (Fin n) ℝ) :
    euclidRangeProjMatrix J G_Y * euclidRangeProjMatrix J G_Y = euclidRangeProjMatrix J G_Y := by
  refine matrix_eq_of_mulVec_eq fun x ↦ ?_
  rw [← Matrix.mulVec_mulVec, euclidRangeProjMatrix_mulVec, euclidRangeProjMatrix_mulVec]
  have hidem : (sqrtRangeSubspace J G_Y).starProjection
      ((sqrtRangeSubspace J G_Y).starProjection (WithLp.toLp 2 x)) =
      (sqrtRangeSubspace J G_Y).starProjection (WithLp.toLp 2 x) :=
    DFunLike.congr_fun (sqrtRangeSubspace J G_Y).isIdempotentElem_starProjection.eq _
  rw [hidem]

private lemma isSymm_euclidRangeProjMatrix (J : Matrix (Fin n) (Fin m) ℝ)
    (G_Y : Matrix (Fin n) (Fin n) ℝ) :
    (euclidRangeProjMatrix J G_Y).IsSymm := by
  ext i j
  calc
    (euclidRangeProjMatrix J G_Y)ᵀ i j
      = Pi.single j (1 : ℝ) ⬝ᵥ (euclidRangeProjMatrix J G_Y *ᵥ Pi.single i 1) := by
          rw [single_dotProduct_eq]
          simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    _ = ⟪WithLp.toLp 2 (Pi.single j 1),
          (sqrtRangeSubspace J G_Y).starProjection (WithLp.toLp 2 (Pi.single i 1))⟫_ℝ := by
          rw [euclidRangeProjMatrix_mulVec, inner_toLp_toLp]
    _ = ⟪(sqrtRangeSubspace J G_Y).starProjection (WithLp.toLp 2 (Pi.single j 1)),
          WithLp.toLp 2 (Pi.single i 1)⟫_ℝ :=
          ((sqrtRangeSubspace J G_Y).inner_starProjection_left_eq_right
            (WithLp.toLp 2 (Pi.single j 1)) (WithLp.toLp 2 (Pi.single i 1))).symm
    _ = (euclidRangeProjMatrix J G_Y *ᵥ Pi.single j 1) ⬝ᵥ Pi.single i (1 : ℝ) := by
          rw [euclidRangeProjMatrix_mulVec, inner_toLp_toLp]
    _ = euclidRangeProjMatrix J G_Y i j := by
          rw [dotProduct_single_eq]
          simp [Matrix.mulVec, dotProduct, Pi.single_apply]

private lemma euclidRangeProjMatrix_mul_sqrt_mul (J : Matrix (Fin n) (Fin m) ℝ)
    (G_Y : Matrix (Fin n) (Fin n) ℝ) :
    euclidRangeProjMatrix J G_Y * (CFC.sqrt G_Y * J) = CFC.sqrt G_Y * J := by
  refine matrix_eq_of_mulVec_eq fun v ↦ ?_
  rw [← Matrix.mulVec_mulVec, euclidRangeProjMatrix_mulVec]
  have hmem : WithLp.toLp 2 ((CFC.sqrt G_Y * J) *ᵥ v) ∈ sqrtRangeSubspace J G_Y :=
    ⟨(CFC.sqrt G_Y * J) *ᵥ v, ⟨v, rfl⟩, rfl⟩
  rw [(sqrtRangeSubspace J G_Y).starProjection_eq_self_iff.2 hmem]

/-- The `G_Y`-orthogonal projection matrix onto the column space `LinearMap.range J.mulVecLin`
for an arbitrary (possibly rank-deficient) Jacobian matrix `J : Matrix (Fin n) (Fin m) ℝ`,
defined by `S⁻¹ * P₀ * S` where `S = CFC.sqrt G_Y` and `P₀` is the Euclidean orthogonal
projection onto `LinearMap.range (S * J).mulVecLin` in `EuclideanSpace ℝ (Fin n)`. -/
def rangeOrthProjMatrix (J : Matrix (Fin n) (Fin m) ℝ) (G_Y : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  let S := CFC.sqrt G_Y
  let K : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
    (LinearMap.range (S * J).mulVecLin).map
      (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toLinearMap
  let P₀ := LinearMap.toMatrix'
    ((WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).toLinearMap ∘ₗ
      K.starProjection.toLinearMap ∘ₗ
      (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toLinearMap)
  S⁻¹ * P₀ * S

/-- Definitional unfolding of `rangeOrthProjMatrix`. -/
theorem rangeOrthProjMatrix_def (J : Matrix (Fin n) (Fin m) ℝ) (G_Y : Matrix (Fin n) (Fin n) ℝ) :
    rangeOrthProjMatrix J G_Y =
      let S := CFC.sqrt G_Y
      let K : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
        (LinearMap.range (S * J).mulVecLin).map
          (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toLinearMap
      let P₀ := LinearMap.toMatrix'
        ((WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).toLinearMap ∘ₗ
          K.starProjection.toLinearMap ∘ₗ
          (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toLinearMap)
      S⁻¹ * P₀ * S := by
  rw [rangeOrthProjMatrix]

private lemma rangeOrthProjMatrix_eq_conj (J : Matrix (Fin n) (Fin m) ℝ)
    (G_Y : Matrix (Fin n) (Fin n) ℝ) :
    rangeOrthProjMatrix J G_Y =
      (CFC.sqrt G_Y)⁻¹ * euclidRangeProjMatrix J G_Y * CFC.sqrt G_Y :=
  rangeOrthProjMatrix_def J G_Y

/-- For the zero Jacobian `J = 0`, `rangeOrthProjMatrix 0 G_Y = 0`. -/
@[simp]
theorem rangeOrthProjMatrix_zero (G_Y : Matrix (Fin n) (Fin n) ℝ) :
    rangeOrthProjMatrix (0 : Matrix (Fin n) (Fin m) ℝ) G_Y = 0 := by
  rw [rangeOrthProjMatrix_eq_conj]
  have hsub : sqrtRangeSubspace (0 : Matrix (Fin n) (Fin m) ℝ) G_Y = ⊥ := by
    rw [eq_bot_iff]
    rintro y ⟨_, ⟨v, rfl⟩, rfl⟩
    simp [Matrix.mul_zero]
  have hP0 : euclidRangeProjMatrix (0 : Matrix (Fin n) (Fin m) ℝ) G_Y = 0 := by
    refine matrix_eq_of_mulVec_eq fun x ↦ ?_
    rw [euclidRangeProjMatrix_mulVec, hsub]
    simp
  rw [hP0, Matrix.mul_zero, Matrix.zero_mul]

/-- Idempotence `P * P = P` of `P = rangeOrthProjMatrix J G_Y` when `G_Y` is positive definite,
with no rank assumption on `J`. -/
theorem rangeOrthProjMatrix_mul_self (J : Matrix (Fin n) (Fin m) ℝ)
    {G_Y : Matrix (Fin n) (Fin n) ℝ} (hG : G_Y.PosDef) :
    rangeOrthProjMatrix J G_Y * rangeOrthProjMatrix J G_Y = rangeOrthProjMatrix J G_Y := by
  rw [rangeOrthProjMatrix_eq_conj]
  calc
    ((CFC.sqrt G_Y)⁻¹ * euclidRangeProjMatrix J G_Y * CFC.sqrt G_Y) *
        ((CFC.sqrt G_Y)⁻¹ * euclidRangeProjMatrix J G_Y * CFC.sqrt G_Y)
      = (CFC.sqrt G_Y)⁻¹ * euclidRangeProjMatrix J G_Y *
          (CFC.sqrt G_Y * (CFC.sqrt G_Y)⁻¹) * euclidRangeProjMatrix J G_Y * CFC.sqrt G_Y := by
          simp only [Matrix.mul_assoc]
    _ = (CFC.sqrt G_Y)⁻¹ *
          ((euclidRangeProjMatrix J G_Y * euclidRangeProjMatrix J G_Y) * CFC.sqrt G_Y) := by
          rw [sqrt_mul_inv_of_posDef hG, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
    _ = (CFC.sqrt G_Y)⁻¹ * euclidRangeProjMatrix J G_Y * CFC.sqrt G_Y := by
          rw [euclidRangeProjMatrix_mul_self, Matrix.mul_assoc]

/-- Column-range invariance `P * J = J` of `P = rangeOrthProjMatrix J G_Y` when `G_Y` is
positive definite, with no rank assumption on `J`. -/
theorem rangeOrthProjMatrix_mul_right (J : Matrix (Fin n) (Fin m) ℝ)
    {G_Y : Matrix (Fin n) (Fin n) ℝ} (hG : G_Y.PosDef) :
    rangeOrthProjMatrix J G_Y * J = J := by
  rw [rangeOrthProjMatrix_eq_conj]
  calc
    ((CFC.sqrt G_Y)⁻¹ * euclidRangeProjMatrix J G_Y * CFC.sqrt G_Y) * J
      = (CFC.sqrt G_Y)⁻¹ * (euclidRangeProjMatrix J G_Y * (CFC.sqrt G_Y * J)) := by
          simp only [Matrix.mul_assoc]
    _ = (CFC.sqrt G_Y)⁻¹ * (CFC.sqrt G_Y * J) := by
          rw [euclidRangeProjMatrix_mul_sqrt_mul]
    _ = ((CFC.sqrt G_Y)⁻¹ * CFC.sqrt G_Y) * J := by
          simp only [Matrix.mul_assoc]
    _ = J := by
          rw [inv_sqrt_mul_of_posDef hG, Matrix.one_mul]

/-- `G_Y`-self-adjointness `G_Y * P = Pᵀ * G_Y` of `P = rangeOrthProjMatrix J G_Y` when `G_Y` is
positive definite. -/
theorem rangeOrthProjMatrix_selfAdjoint (J : Matrix (Fin n) (Fin m) ℝ)
    {G_Y : Matrix (Fin n) (Fin n) ℝ} (hG : G_Y.PosDef) :
    G_Y * rangeOrthProjMatrix J G_Y = (rangeOrthProjMatrix J G_Y)ᵀ * G_Y := by
  rw [rangeOrthProjMatrix_eq_conj]
  have h1 : (CFC.sqrt G_Y * CFC.sqrt G_Y) *
      ((CFC.sqrt G_Y)⁻¹ * euclidRangeProjMatrix J G_Y * CFC.sqrt G_Y) =
      CFC.sqrt G_Y * euclidRangeProjMatrix J G_Y * CFC.sqrt G_Y := by
    calc
      (CFC.sqrt G_Y * CFC.sqrt G_Y) *
          ((CFC.sqrt G_Y)⁻¹ * euclidRangeProjMatrix J G_Y * CFC.sqrt G_Y)
        = CFC.sqrt G_Y * (CFC.sqrt G_Y * (CFC.sqrt G_Y)⁻¹) *
            euclidRangeProjMatrix J G_Y * CFC.sqrt G_Y := by
            simp only [Matrix.mul_assoc]
      _ = CFC.sqrt G_Y * euclidRangeProjMatrix J G_Y * CFC.sqrt G_Y := by
            rw [sqrt_mul_inv_of_posDef hG, Matrix.mul_one]
  have h2 : ((CFC.sqrt G_Y)⁻¹ * euclidRangeProjMatrix J G_Y * CFC.sqrt G_Y)ᵀ *
      (CFC.sqrt G_Y * CFC.sqrt G_Y) =
      CFC.sqrt G_Y * euclidRangeProjMatrix J G_Y * CFC.sqrt G_Y := by
    calc
      ((CFC.sqrt G_Y)⁻¹ * euclidRangeProjMatrix J G_Y * CFC.sqrt G_Y)ᵀ *
          (CFC.sqrt G_Y * CFC.sqrt G_Y)
        = (CFC.sqrt G_Y)ᵀ * (euclidRangeProjMatrix J G_Y)ᵀ * ((CFC.sqrt G_Y)⁻¹)ᵀ *
            (CFC.sqrt G_Y * CFC.sqrt G_Y) := by
            simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = CFC.sqrt G_Y * euclidRangeProjMatrix J G_Y *
            ((CFC.sqrt G_Y)⁻¹ * CFC.sqrt G_Y) * CFC.sqrt G_Y := by
            rw [transpose_sqrt_of_posDef, (isSymm_euclidRangeProjMatrix J G_Y).eq,
              transpose_inv_sqrt_of_posDef]
            simp only [Matrix.mul_assoc]
      _ = CFC.sqrt G_Y * euclidRangeProjMatrix J G_Y * CFC.sqrt G_Y := by
            rw [inv_sqrt_mul_of_posDef hG, Matrix.mul_one]
  calc
    G_Y * ((CFC.sqrt G_Y)⁻¹ * euclidRangeProjMatrix J G_Y * CFC.sqrt G_Y)
      = (CFC.sqrt G_Y * CFC.sqrt G_Y) *
          ((CFC.sqrt G_Y)⁻¹ * euclidRangeProjMatrix J G_Y * CFC.sqrt G_Y) := by
          rw [sqrt_mul_self_of_posDef hG]
    _ = CFC.sqrt G_Y * euclidRangeProjMatrix J G_Y * CFC.sqrt G_Y := h1
    _ = ((CFC.sqrt G_Y)⁻¹ * euclidRangeProjMatrix J G_Y * CFC.sqrt G_Y)ᵀ *
          (CFC.sqrt G_Y * CFC.sqrt G_Y) := h2.symm
    _ = ((CFC.sqrt G_Y)⁻¹ * euclidRangeProjMatrix J G_Y * CFC.sqrt G_Y)ᵀ * G_Y := by
          rw [sqrt_mul_self_of_posDef hG]

/-- `G_Y`-orthogonality `Pᵀ * G_Y * (1 - P) = 0` of `P = rangeOrthProjMatrix J G_Y` when `G_Y` is
positive definite. -/
theorem rangeOrthProjMatrix_orth (J : Matrix (Fin n) (Fin m) ℝ)
    {G_Y : Matrix (Fin n) (Fin n) ℝ} (hG : G_Y.PosDef) :
    (rangeOrthProjMatrix J G_Y)ᵀ * G_Y * (1 - rangeOrthProjMatrix J G_Y) = 0 := by
  let P := rangeOrthProjMatrix J G_Y
  calc
    Pᵀ * G_Y * (1 - P) = (G_Y * P) * (1 - P) := by rw [rangeOrthProjMatrix_selfAdjoint J hG]
    _ = G_Y * (P * (1 - P)) := by rw [Matrix.mul_assoc]
    _ = G_Y * (P - P * P) := by rw [Matrix.mul_sub, Matrix.mul_one]
    _ = G_Y * (P - P) := by rw [rangeOrthProjMatrix_mul_self J hG]
    _ = 0 := by rw [sub_self, Matrix.mul_zero]

/-- Any vector `w` in the column range `LinearMap.range J.mulVecLin` is fixed by
`rangeOrthProjMatrix J G_Y` when `G_Y` is positive definite. -/
theorem rangeOrthProjMatrix_mulVec_eq_self {J : Matrix (Fin n) (Fin m) ℝ}
    {G_Y : Matrix (Fin n) (Fin n) ℝ} (hG : G_Y.PosDef) {w : Fin n → ℝ}
    (hw : w ∈ LinearMap.range J.mulVecLin) :
    rangeOrthProjMatrix J G_Y *ᵥ w = w := by
  rcases hw with ⟨v, rfl⟩
  rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, rangeOrthProjMatrix_mul_right J hG]

/-- Every vector `u ∈ LinearMap.range J.mulVecLin` is `G_Y`-orthogonal to the residual
`(1 - rangeOrthProjMatrix J G_Y) *ᵥ w` for any `w : Fin n → ℝ`. -/
theorem dotProduct_rangeOrthProjMatrix_mulVec_eq_zero {J : Matrix (Fin n) (Fin m) ℝ}
    {G_Y : Matrix (Fin n) (Fin n) ℝ} (hG : G_Y.PosDef) {u : Fin n → ℝ}
    (hu : u ∈ LinearMap.range J.mulVecLin) (w : Fin n → ℝ) :
    u ⬝ᵥ (G_Y *ᵥ ((1 - rangeOrthProjMatrix J G_Y) *ᵥ w)) = 0 := by
  rw [← rangeOrthProjMatrix_mulVec_eq_self hG hu, mulVec_dotProduct_eq,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    rangeOrthProjMatrix_orth J hG, Matrix.zero_mulVec, dotProduct_zero]

private lemma rangeOrthProjMatrix_mulVec_mem_range {J : Matrix (Fin n) (Fin m) ℝ}
    {G_Y : Matrix (Fin n) (Fin n) ℝ} (hG : G_Y.PosDef) (w : Fin n → ℝ) :
    rangeOrthProjMatrix J G_Y *ᵥ w ∈ LinearMap.range J.mulVecLin := by
  rw [rangeOrthProjMatrix_eq_conj, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    euclidRangeProjMatrix_mulVec]
  have hmem := (sqrtRangeSubspace J G_Y).starProjection_apply_mem
    (WithLp.toLp 2 (CFC.sqrt G_Y *ᵥ w))
  rcases hmem with ⟨y, ⟨v, hv⟩, hy⟩
  refine ⟨v, ?_⟩
  have hy' : ((sqrtRangeSubspace J G_Y).starProjection (WithLp.toLp 2 (CFC.sqrt G_Y *ᵥ w))).ofLp =
      y := by
    rw [← hy]
    rfl
  rw [Matrix.mulVecLin_apply, hy', ← hv, Matrix.mulVecLin_apply,
    Matrix.mulVec_mulVec, ← Matrix.mul_assoc, inv_sqrt_mul_of_posDef hG, Matrix.one_mul]

/-- Uniqueness characterization of `rangeOrthProjMatrix J G_Y`: any matrix `Q` whose column
vectors lie in `LinearMap.range J.mulVecLin` and whose residuals `(1 - Q) *ᵥ w` are
`G_Y`-orthogonal to `LinearMap.range J.mulVecLin` coincides with `rangeOrthProjMatrix J G_Y`. -/
theorem eq_rangeOrthProjMatrix_of_mem_range_of_orth {J : Matrix (Fin n) (Fin m) ℝ}
    {G_Y : Matrix (Fin n) (Fin n) ℝ} (hG : G_Y.PosDef) {Q : Matrix (Fin n) (Fin n) ℝ}
    (hrange : ∀ w : Fin n → ℝ, Q *ᵥ w ∈ LinearMap.range J.mulVecLin)
    (horth : ∀ u ∈ LinearMap.range J.mulVecLin, ∀ w : Fin n → ℝ,
      u ⬝ᵥ (G_Y *ᵥ ((1 - Q) *ᵥ w)) = 0) :
    Q = rangeOrthProjMatrix J G_Y := by
  let P := rangeOrthProjMatrix J G_Y
  refine matrix_eq_of_mulVec_eq fun w ↦ ?_
  have hd_mem : Q *ᵥ w - P *ᵥ w ∈ LinearMap.range J.mulVecLin :=
    Submodule.sub_mem _ (hrange w) (rangeOrthProjMatrix_mulVec_mem_range hG w)
  have hd_orth : (Q *ᵥ w - P *ᵥ w) ⬝ᵥ (G_Y *ᵥ (Q *ᵥ w - P *ᵥ w)) = 0 := by
    have h1 := horth (Q *ᵥ w - P *ᵥ w) hd_mem w
    have h2 := dotProduct_rangeOrthProjMatrix_mulVec_eq_zero hG hd_mem w
    have hdiff : ((1 - P) *ᵥ w) - ((1 - Q) *ᵥ w) = Q *ᵥ w - P *ᵥ w := by
      simp only [Matrix.sub_mulVec, Matrix.one_mulVec]
      abel
    calc
      (Q *ᵥ w - P *ᵥ w) ⬝ᵥ (G_Y *ᵥ (Q *ᵥ w - P *ᵥ w))
        = (Q *ᵥ w - P *ᵥ w) ⬝ᵥ (G_Y *ᵥ (((1 - P) *ᵥ w) - ((1 - Q) *ᵥ w))) := by rw [hdiff]
      _ = (Q *ᵥ w - P *ᵥ w) ⬝ᵥ (G_Y *ᵥ ((1 - P) *ᵥ w)) -
            (Q *ᵥ w - P *ᵥ w) ⬝ᵥ (G_Y *ᵥ ((1 - Q) *ᵥ w)) := by
            rw [Matrix.mulVec_sub, dotProduct_sub]
      _ = 0 := by rw [h2, h1, sub_zero]
  by_contra hne
  have hsub_ne : Q *ᵥ w - P *ᵥ w ≠ 0 := sub_ne_zero.2 hne
  have hpos := hG.dotProduct_mulVec_pos hsub_ne
  change 0 < (Q *ᵥ w - P *ᵥ w) ⬝ᵥ (G_Y *ᵥ (Q *ᵥ w - P *ᵥ w)) at hpos
  linarith

/-- When `G_Y` is positive definite and `J.mulVecLin` is injective, `rangeOrthProjMatrix J G_Y`
agrees identically with `metricOrthProjMatrix J G_Y`. -/
theorem rangeOrthProjMatrix_eq_metricOrthProjMatrix {J : Matrix (Fin n) (Fin m) ℝ}
    {G_Y : Matrix (Fin n) (Fin n) ℝ} (hG : G_Y.PosDef) (hJ : Function.Injective J.mulVecLin) :
    rangeOrthProjMatrix J G_Y = metricOrthProjMatrix J G_Y := by
  symm
  refine eq_rangeOrthProjMatrix_of_mem_range_of_orth hG (fun w ↦ ?_) (fun u hu w ↦ ?_)
  · rw [metricOrthProjMatrix_def]
    refine ⟨((pullbackMetricMatrix J G_Y)⁻¹ * Jᵀ * G_Y) *ᵥ w, ?_⟩
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec]
    simp only [Matrix.mul_assoc]
  · rcases hu with ⟨v, rfl⟩
    rw [Matrix.mulVecLin_apply]
    have hPJ : metricOrthProjMatrix J G_Y *ᵥ (J *ᵥ v) = J *ᵥ v := by
      rw [Matrix.mulVec_mulVec, metricOrthProjMatrix_mul_right hG hJ]
    rw [← hPJ, mulVec_dotProduct_eq, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      metricOrthProjMatrix_orth hG hJ, Matrix.zero_mulVec, dotProduct_zero]

/-- Range invariance: if two Jacobian matrices `J₁` and `J₂` have the same column space
`LinearMap.range J₁.mulVecLin = LinearMap.range J₂.mulVecLin`, then their `G_Y`-orthogonal
projection matrices coincide. -/
theorem rangeOrthProjMatrix_eq_of_same_range {m₁ m₂ : ℕ}
    {J₁ : Matrix (Fin n) (Fin m₁) ℝ} {J₂ : Matrix (Fin n) (Fin m₂) ℝ}
    {G_Y : Matrix (Fin n) (Fin n) ℝ} (hG : G_Y.PosDef)
    (hrange : LinearMap.range J₁.mulVecLin = LinearMap.range J₂.mulVecLin) :
    rangeOrthProjMatrix J₁ G_Y = rangeOrthProjMatrix J₂ G_Y := by
  symm
  refine eq_rangeOrthProjMatrix_of_mem_range_of_orth hG (fun w ↦ ?_) (fun u hu w ↦ ?_)
  · rw [hrange]
    exact rangeOrthProjMatrix_mulVec_mem_range hG w
  · rw [hrange] at hu
    exact dotProduct_rangeOrthProjMatrix_mulVec_eq_zero hG hu w

end RangeOrthProj

/-! ### 2. Rank-Deficient Normal-Equation Solver and Pushforward Projection -/

section PinvSolver

variable {n m : ℕ}

private def sqrtMulLin (J : Matrix (Fin n) (Fin m) ℝ) (G_Y : Matrix (Fin n) (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
  (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toLinearMap ∘ₗ
    (CFC.sqrt G_Y * J).mulVecLin ∘ₗ
    (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).toLinearMap

private lemma range_sqrtMulLin_eq (J : Matrix (Fin n) (Fin m) ℝ)
    (G_Y : Matrix (Fin n) (Fin n) ℝ) :
    LinearMap.range (sqrtMulLin J G_Y) = sqrtRangeSubspace J G_Y := by
  ext y
  simp only [sqrtMulLin, sqrtRangeSubspace, LinearMap.mem_range, Submodule.mem_map,
    LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨(CFC.sqrt G_Y * J) *ᵥ x.ofLp, ⟨x.ofLp, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨v, rfl⟩, rfl⟩
    exact ⟨WithLp.toLp 2 v, rfl⟩

private def sqrtMulRes (J : Matrix (Fin n) (Fin m) ℝ) (G_Y : Matrix (Fin n) (Fin n) ℝ) :
    (LinearMap.ker (sqrtMulLin J G_Y))ᗮ →ₗ[ℝ] LinearMap.range (sqrtMulLin J G_Y) :=
  LinearMap.codRestrict (LinearMap.range (sqrtMulLin J G_Y))
    ((sqrtMulLin J G_Y).domRestrict (LinearMap.ker (sqrtMulLin J G_Y))ᗮ) fun u ↦ ⟨u.val, rfl⟩

private lemma bijective_sqrtMulRes (J : Matrix (Fin n) (Fin m) ℝ)
    (G_Y : Matrix (Fin n) (Fin n) ℝ) :
    Function.Bijective (sqrtMulRes J G_Y) := by
  let T := sqrtMulLin J G_Y
  refine ⟨fun u v huv ↦ ?_, fun ⟨y, x, hx⟩ ↦ ?_⟩
  · have hker : u.val - v.val ∈ LinearMap.ker T := by
      rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
      exact congrArg Subtype.val huv
    have horth : u.val - v.val ∈ (LinearMap.ker T)ᗮ :=
        (LinearMap.ker T)ᗮ.sub_mem u.property v.property
    have hzero : u.val - v.val ∈ LinearMap.ker T ⊓ (LinearMap.ker T)ᗮ := ⟨hker, horth⟩
    rw [Submodule.inf_orthogonal_eq_bot, Submodule.mem_bot] at hzero
    exact Subtype.ext (sub_eq_zero.1 hzero)
  · rcases Submodule.exists_add_mem_mem_orthogonal (K := LinearMap.ker T) x with
      ⟨xN, hxN, xP, hxP, rfl⟩
    refine ⟨⟨xP, hxP⟩, Subtype.ext ?_⟩
    change T xP = y
    rw [← hx, map_add, LinearMap.mem_ker.1 hxN, zero_add]

/-- The canonical minimum-norm pullback natural gradient update `dx : Fin m → ℝ` in
`(LinearMap.ker (CFC.sqrt G_Y * J).mulVecLin)ᗮ`, computed by orthogonally projecting
`-(CFC.sqrt G_Y *ᵥ (G_Y⁻¹ *ᵥ g_Lbar))` onto `LinearMap.range (CFC.sqrt G_Y * J).mulVecLin` and
inverting `CFC.sqrt G_Y * J` on the orthogonal complement of its kernel. -/
def pinvPullbackNgdDir (J : Matrix (Fin n) (Fin m) ℝ) (G_Y : Matrix (Fin n) (Fin n) ℝ)
    (g_Lbar : Fin n → ℝ) : Fin m → ℝ :=
  let T : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toLinearMap ∘ₗ
      (CFC.sqrt G_Y * J).mulVecLin ∘ₗ (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).toLinearMap
  let b := WithLp.toLp 2 (-(CFC.sqrt G_Y *ᵥ (G_Y⁻¹ *ᵥ g_Lbar)))
  (Function.invFun
    (LinearMap.codRestrict (LinearMap.range T) (T.domRestrict (LinearMap.ker T)ᗮ)
      fun u ↦ ⟨u.val, rfl⟩)
    ((LinearMap.range T).orthogonalProjectionOnto b)).val.ofLp

/-- Definitional unfolding of `pinvPullbackNgdDir`. -/
theorem pinvPullbackNgdDir_def (J : Matrix (Fin n) (Fin m) ℝ) (G_Y : Matrix (Fin n) (Fin n) ℝ)
    (g_Lbar : Fin n → ℝ) :
    pinvPullbackNgdDir J G_Y g_Lbar =
      let T : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
        (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toLinearMap ∘ₗ
          (CFC.sqrt G_Y * J).mulVecLin ∘ₗ (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).toLinearMap
      let b := WithLp.toLp 2 (-(CFC.sqrt G_Y *ᵥ (G_Y⁻¹ *ᵥ g_Lbar)))
      (Function.invFun
        (LinearMap.codRestrict (LinearMap.range T) (T.domRestrict (LinearMap.ker T)ᗮ)
          fun u ↦ ⟨u.val, rfl⟩)
        ((LinearMap.range T).orthogonalProjectionOnto b)).val.ofLp := by
  rw [pinvPullbackNgdDir]

private lemma pinvPullbackNgdDir_eq_symm (J : Matrix (Fin n) (Fin m) ℝ)
    (G_Y : Matrix (Fin n) (Fin n) ℝ) (g_Lbar : Fin n → ℝ) :
    let b := WithLp.toLp 2 (-(CFC.sqrt G_Y *ᵥ (G_Y⁻¹ *ᵥ g_Lbar)))
    pinvPullbackNgdDir J G_Y g_Lbar =
      ((LinearEquiv.ofBijective (sqrtMulRes J G_Y) (bijective_sqrtMulRes J G_Y)).symm
        ((LinearMap.range (sqrtMulLin J G_Y)).orthogonalProjectionOnto b)).val.ofLp := by
  intro b
  let e := LinearEquiv.ofBijective (sqrtMulRes J G_Y) (bijective_sqrtMulRes J G_Y)
  let y := (LinearMap.range (sqrtMulLin J G_Y)).orthogonalProjectionOnto b
  have hinv : Function.invFun (sqrtMulRes J G_Y) y = e.symm y := by
    apply (bijective_sqrtMulRes J G_Y).injective
    change sqrtMulRes J G_Y (Function.invFun (sqrtMulRes J G_Y) y) = e (e.symm y)
    rw [e.apply_symm_apply]
    exact Function.invFun_eq ⟨e.symm y, e.apply_symm_apply y⟩
  change (Function.invFun (sqrtMulRes J G_Y) y).val.ofLp = (e.symm y).val.ofLp
  rw [hinv]

/-- For zero reference gradient `g_Lbar = 0`, `pinvPullbackNgdDir J G_Y 0 = 0`. -/
@[simp]
theorem pinvPullbackNgdDir_zero (J : Matrix (Fin n) (Fin m) ℝ) (G_Y : Matrix (Fin n) (Fin n) ℝ) :
    pinvPullbackNgdDir J G_Y 0 = 0 := by
  rw [pinvPullbackNgdDir_eq_symm]
  simp

/-- `pinvPullbackNgdDir J G_Y g_Lbar` is Euclidean-orthogonal to every vector in
`LinearMap.ker (CFC.sqrt G_Y * J).mulVecLin`. -/
theorem pinvPullbackNgdDir_orth_ker (J : Matrix (Fin n) (Fin m) ℝ)
    (G_Y : Matrix (Fin n) (Fin n) ℝ) (g_Lbar : Fin n → ℝ) {v : Fin m → ℝ}
    (hv : v ∈ LinearMap.ker (CFC.sqrt G_Y * J).mulVecLin) :
    v ⬝ᵥ pinvPullbackNgdDir J G_Y g_Lbar = 0 := by
  rw [pinvPullbackNgdDir_eq_symm]
  let b := WithLp.toLp 2 (-(CFC.sqrt G_Y *ᵥ (G_Y⁻¹ *ᵥ g_Lbar)))
  let u := (LinearEquiv.ofBijective (sqrtMulRes J G_Y) (bijective_sqrtMulRes J G_Y)).symm
    ((LinearMap.range (sqrtMulLin J G_Y)).orthogonalProjectionOnto b)
  have hv_ker : WithLp.toLp 2 v ∈ LinearMap.ker (sqrtMulLin J G_Y) := by
    rw [LinearMap.mem_ker] at hv ⊢
    change (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm ((CFC.sqrt G_Y * J).mulVecLin v) = 0
    rw [hv, map_zero]
  have hinner := (Submodule.mem_orthogonal (LinearMap.ker
      (sqrtMulLin J G_Y)) u.val).1 u.property _ hv_ker
  rw [inner_toLp_toLp] at hinner
  exact hinner

private lemma sqrt_mul_J_mulVec_pinvPullbackNgdDir (J : Matrix (Fin n) (Fin m) ℝ)
    (G_Y : Matrix (Fin n) (Fin n) ℝ) (g_Lbar : Fin n → ℝ) :
    (CFC.sqrt G_Y * J) *ᵥ pinvPullbackNgdDir J G_Y g_Lbar =
      euclidRangeProjMatrix J G_Y *ᵥ (-(CFC.sqrt G_Y *ᵥ (G_Y⁻¹ *ᵥ g_Lbar))) := by
  rw [pinvPullbackNgdDir_eq_symm, euclidRangeProjMatrix_mulVec]
  let T := sqrtMulLin J G_Y
  let b := WithLp.toLp 2 (-(CFC.sqrt G_Y *ᵥ (G_Y⁻¹ *ᵥ g_Lbar)))
  let e := LinearEquiv.ofBijective (sqrtMulRes J G_Y) (bijective_sqrtMulRes J G_Y)
  have happly := congrArg Subtype.val
    (e.apply_symm_apply ((LinearMap.range T).orthogonalProjectionOnto b))
  have hlhs : (e (e.symm ((LinearMap.range T).orthogonalProjectionOnto b))).val =
      WithLp.toLp 2 ((CFC.sqrt G_Y * J) *ᵥ
        (e.symm ((LinearMap.range T).orthogonalProjectionOnto b)).val.ofLp) := rfl
  rw [hlhs, Submodule.coe_orthogonalProjectionOnto_apply] at happly
  have hrange_eq : LinearMap.range T = sqrtRangeSubspace J G_Y := range_sqrtMulLin_eq J G_Y
  have hproj_eq : (LinearMap.range T).starProjection b =
      (sqrtRangeSubspace J G_Y).starProjection b := by
    symm
    refine Submodule.eq_starProjection_of_mem_orthogonal ?_ ?_
    · rw [← hrange_eq]
      exact (LinearMap.range T).starProjection_apply_mem b
    · rw [← hrange_eq]
      exact (LinearMap.range T).sub_starProjection_mem_orthogonal b
  rw [hproj_eq] at happly
  exact congrArg WithLp.ofLp happly

/-- For any positive-definite ambient metric `G_Y` and arbitrary Jacobian `J` (without
injectivity), `pinvPullbackNgdDir J G_Y g_Lbar` solves the pullback natural gradient normal
equation `pullbackMetricMatrix J G_Y *ᵥ dx = -(Jᵀ *ᵥ g_Lbar)`. -/
theorem pullbackMetricMatrix_mulVec_pinvPullbackNgdDir (J : Matrix (Fin n) (Fin m) ℝ)
    {G_Y : Matrix (Fin n) (Fin n) ℝ} (hG : G_Y.PosDef) (g_Lbar : Fin n → ℝ) :
    pullbackMetricMatrix J G_Y *ᵥ pinvPullbackNgdDir J G_Y g_Lbar = -(Jᵀ *ᵥ g_Lbar) := by
  have hG_inv : G_Y * G_Y⁻¹ = 1 :=
    Matrix.mul_nonsing_inv G_Y ((Matrix.isUnit_iff_isUnit_det G_Y).1 hG.isUnit)
  let b := -(CFC.sqrt G_Y *ᵥ (G_Y⁻¹ *ᵥ g_Lbar))
  have h_orth : (CFC.sqrt G_Y * J)ᵀ *ᵥ (euclidRangeProjMatrix J G_Y *ᵥ b) =
      (CFC.sqrt G_Y * J)ᵀ *ᵥ b := by
    ext i
    have hi : Pi.single i (1 : ℝ) ⬝ᵥ ((CFC.sqrt G_Y * J)ᵀ *ᵥ
        (euclidRangeProjMatrix J G_Y *ᵥ b - b)) = 0 := by
      rw [dotProduct_mulVec_eq, Matrix.transpose_transpose, euclidRangeProjMatrix_mulVec,
        ← inner_toLp_toLp, WithLp.toLp_sub]
      have hmem : WithLp.toLp 2 ((CFC.sqrt G_Y * J) *ᵥ Pi.single i 1) ∈ sqrtRangeSubspace J G_Y :=
        ⟨(CFC.sqrt G_Y * J) *ᵥ Pi.single i 1, ⟨Pi.single i 1, rfl⟩, rfl⟩
      have hsub := (sqrtRangeSubspace J G_Y).starProjection_inner_eq_zero
        (WithLp.toLp 2 b) (WithLp.toLp 2 ((CFC.sqrt G_Y * J) *ᵥ Pi.single i 1)) hmem
      rw [real_inner_comm] at hsub
      have hneg : WithLp.toLp 2
          ((sqrtRangeSubspace J G_Y).starProjection (WithLp.toLp 2 b)).ofLp - WithLp.toLp 2 b =
          -(WithLp.toLp 2 b - (sqrtRangeSubspace J G_Y).starProjection (WithLp.toLp 2 b)) := by
        abel
      rw [hneg, inner_neg_right, hsub, neg_zero]
    rw [Matrix.mulVec_sub, dotProduct_sub, sub_eq_zero, single_dotProduct_eq,
      single_dotProduct_eq] at hi
    exact hi
  have h_rhs : (CFC.sqrt G_Y * J)ᵀ *ᵥ b = -(Jᵀ *ᵥ g_Lbar) := by
    dsimp only [b]
    rw [Matrix.transpose_mul, transpose_sqrt_of_posDef, Matrix.mulVec_neg,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    have hmat : Jᵀ * CFC.sqrt G_Y * CFC.sqrt G_Y * G_Y⁻¹ = Jᵀ := by
      calc
        Jᵀ * CFC.sqrt G_Y * CFC.sqrt G_Y * G_Y⁻¹
          = Jᵀ * (CFC.sqrt G_Y * CFC.sqrt G_Y) * G_Y⁻¹ := by simp only [Matrix.mul_assoc]
        _ = Jᵀ * (G_Y * G_Y⁻¹) := by rw [sqrt_mul_self_of_posDef hG, Matrix.mul_assoc]
        _ = Jᵀ := by rw [hG_inv, Matrix.mul_one]
    rw [hmat]
  calc
    pullbackMetricMatrix J G_Y *ᵥ pinvPullbackNgdDir J G_Y g_Lbar
      = (Jᵀ * G_Y * J) *ᵥ pinvPullbackNgdDir J G_Y g_Lbar := by
          rw [pullbackMetricMatrix_def]
    _ = (Jᵀ * (CFC.sqrt G_Y * CFC.sqrt G_Y) * J) *ᵥ pinvPullbackNgdDir J G_Y g_Lbar := by
          rw [sqrt_mul_self_of_posDef hG]
    _ = (CFC.sqrt G_Y * J)ᵀ *ᵥ ((CFC.sqrt G_Y * J) *ᵥ pinvPullbackNgdDir J G_Y g_Lbar) := by
          rw [Matrix.transpose_mul, transpose_sqrt_of_posDef]
          simp only [Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
    _ = (CFC.sqrt G_Y * J)ᵀ *ᵥ (euclidRangeProjMatrix J G_Y *ᵥ b) := by
          rw [sqrt_mul_J_mulVec_pinvPullbackNgdDir]
    _ = (CFC.sqrt G_Y * J)ᵀ *ᵥ b := h_orth
    _ = -(Jᵀ *ᵥ g_Lbar) := h_rhs

/-- Every solution `dx : Fin m → ℝ` to the normal equation
`pullbackMetricMatrix J G_Y *ᵥ dx = -(Jᵀ *ᵥ g_Lbar)` pushes forward under `J` to the
`G_Y`-orthogonal projection `-rangeOrthProjMatrix J G_Y *ᵥ (G_Y⁻¹ *ᵥ g_Lbar)`, without requiring
`J` to have full column rank. -/
theorem mulVec_eq_neg_rangeOrthProjMatrix_of_pullbackMetricMatrix
    {J : Matrix (Fin n) (Fin m) ℝ} {G_Y : Matrix (Fin n) (Fin n) ℝ} (hG : G_Y.PosDef)
    (g_Lbar : Fin n → ℝ) (dx : Fin m → ℝ)
    (hdx : pullbackMetricMatrix J G_Y *ᵥ dx = -(Jᵀ *ᵥ g_Lbar)) :
    J *ᵥ dx = -rangeOrthProjMatrix J G_Y *ᵥ (G_Y⁻¹ *ᵥ g_Lbar) := by
  have hG_inv : G_Y * G_Y⁻¹ = 1 :=
    Matrix.mul_nonsing_inv G_Y ((Matrix.isUnit_iff_isUnit_det G_Y).1 hG.isUnit)
  let b := -(CFC.sqrt G_Y *ᵥ (G_Y⁻¹ *ᵥ g_Lbar))
  have hnormal : (CFC.sqrt G_Y * J)ᵀ *ᵥ ((CFC.sqrt G_Y * J) *ᵥ dx - b) = 0 := by
    rw [Matrix.mulVec_sub, sub_eq_zero]
    have h1 : (CFC.sqrt G_Y * J)ᵀ *ᵥ ((CFC.sqrt G_Y * J) *ᵥ dx) =
        pullbackMetricMatrix J G_Y *ᵥ dx := by
      rw [pullbackMetricMatrix_def, Matrix.transpose_mul, transpose_sqrt_of_posDef]
      conv_rhs => rw [← sqrt_mul_self_of_posDef hG]
      simp only [Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
    have h2 : (CFC.sqrt G_Y * J)ᵀ *ᵥ b = -(Jᵀ *ᵥ g_Lbar) := by
      dsimp only [b]
      rw [Matrix.transpose_mul, transpose_sqrt_of_posDef, Matrix.mulVec_neg,
        Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      have hmat : Jᵀ * CFC.sqrt G_Y * CFC.sqrt G_Y * G_Y⁻¹ = Jᵀ := by
        calc
          Jᵀ * CFC.sqrt G_Y * CFC.sqrt G_Y * G_Y⁻¹
            = Jᵀ * (CFC.sqrt G_Y * CFC.sqrt G_Y) * G_Y⁻¹ := by simp only [Matrix.mul_assoc]
          _ = Jᵀ * (G_Y * G_Y⁻¹) := by rw [sqrt_mul_self_of_posDef hG, Matrix.mul_assoc]
          _ = Jᵀ := by rw [hG_inv, Matrix.mul_one]
      rw [hmat]
    rw [h1, h2, hdx]
  have hproj : euclidRangeProjMatrix J G_Y *ᵥ b = (CFC.sqrt G_Y * J) *ᵥ dx := by
    rw [euclidRangeProjMatrix_mulVec]
    have hmem : WithLp.toLp 2 ((CFC.sqrt G_Y * J) *ᵥ dx) ∈ sqrtRangeSubspace J G_Y :=
      ⟨(CFC.sqrt G_Y * J) *ᵥ dx, ⟨dx, rfl⟩, rfl⟩
    have horth : WithLp.toLp 2 b - WithLp.toLp 2 ((CFC.sqrt G_Y * J) *ᵥ dx) ∈
        (sqrtRangeSubspace J G_Y)ᗮ := by
      rw [Submodule.mem_orthogonal]
      rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
      change ⟪WithLp.toLp 2 ((CFC.sqrt G_Y * J) *ᵥ v),
        WithLp.toLp 2 (b - (CFC.sqrt G_Y * J) *ᵥ dx)⟫_ℝ = 0
      rw [inner_toLp_toLp, mulVec_dotProduct_eq]
      have hsub : b - (CFC.sqrt G_Y * J) *ᵥ dx = -((CFC.sqrt G_Y * J) *ᵥ dx - b) := by abel
      rw [hsub, Matrix.mulVec_neg, hnormal, neg_zero, dotProduct_zero]
    rw [Submodule.eq_starProjection_of_mem_orthogonal hmem horth]
  calc
    J *ᵥ dx = ((CFC.sqrt G_Y)⁻¹ * CFC.sqrt G_Y * J) *ᵥ dx := by
          rw [inv_sqrt_mul_of_posDef hG, Matrix.one_mul]
    _ = (CFC.sqrt G_Y)⁻¹ *ᵥ ((CFC.sqrt G_Y * J) *ᵥ dx) := by
          simp only [Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
    _ = (CFC.sqrt G_Y)⁻¹ *ᵥ (euclidRangeProjMatrix J G_Y *ᵥ b) := by rw [hproj]
    _ = -(((CFC.sqrt G_Y)⁻¹ * euclidRangeProjMatrix J G_Y * CFC.sqrt G_Y) *ᵥ
          (G_Y⁻¹ *ᵥ g_Lbar)) := by
          dsimp only [b]
          rw [Matrix.mulVec_neg, Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    _ = -rangeOrthProjMatrix J G_Y *ᵥ (G_Y⁻¹ *ᵥ g_Lbar) := by
          rw [rangeOrthProjMatrix_eq_conj, Matrix.neg_mulVec]

/-- Strict descent along the pulled-back gradient: whenever `G_Y` is positive definite and
`Jᵀ *ᵥ g_Lbar ≠ 0`, any solution `dx` to `pullbackMetricMatrix J G_Y *ᵥ dx = -(Jᵀ *ᵥ g_Lbar)`
satisfies `(Jᵀ *ᵥ g_Lbar) ⬝ᵥ dx < 0`. -/
theorem dotProduct_neg_pullbackNgd_lt_zero {J : Matrix (Fin n) (Fin m) ℝ}
    {G_Y : Matrix (Fin n) (Fin n) ℝ} (hG : G_Y.PosDef) {g_Lbar : Fin n → ℝ}
    (hg : Jᵀ *ᵥ g_Lbar ≠ 0) (dx : Fin m → ℝ)
    (hdx : pullbackMetricMatrix J G_Y *ᵥ dx = -(Jᵀ *ᵥ g_Lbar)) :
    (Jᵀ *ᵥ g_Lbar) ⬝ᵥ dx < 0 := by
  have hJdx_ne : J *ᵥ dx ≠ 0 := by
    intro hzero
    apply hg
    have h1 : -(Jᵀ *ᵥ g_Lbar) = 0 := by
      rw [← hdx, pullbackMetricMatrix_def, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        hzero, Matrix.mulVec_zero, Matrix.mulVec_zero]
    exact neg_eq_zero.1 h1
  have hpos : 0 < (J *ᵥ dx) ⬝ᵥ (G_Y *ᵥ (J *ᵥ dx)) := hG.dotProduct_mulVec_pos hJdx_ne
  have heq : (J *ᵥ dx) ⬝ᵥ (G_Y *ᵥ (J *ᵥ dx)) = -((Jᵀ *ᵥ g_Lbar) ⬝ᵥ dx) := by
    calc
      (J *ᵥ dx) ⬝ᵥ (G_Y *ᵥ (J *ᵥ dx))
        = dx ⬝ᵥ (pullbackMetricMatrix J G_Y *ᵥ dx) := by
            rw [pullbackMetricMatrix_def, mulVec_dotProduct_eq, Matrix.mulVec_mulVec,
              Matrix.mulVec_mulVec]
      _ = dx ⬝ᵥ (-(Jᵀ *ᵥ g_Lbar)) := by rw [hdx]
      _ = -((Jᵀ *ᵥ g_Lbar) ⬝ᵥ dx) := by rw [dotProduct_neg, dotProduct_comm]
  linarith

/-- Restriction of a positive-definite ambient metric `G_Y` to the column range of `J`
is strictly positive on every nonzero pushforward `J *ᵥ v`. -/
theorem rangeRestriction_posDef_of_posDef (J : Matrix (Fin n) (Fin m) ℝ)
    {G_Y : Matrix (Fin n) (Fin n) ℝ} (hG : G_Y.PosDef) {v : Fin m → ℝ}
    (hv : J *ᵥ v ≠ 0) :
    0 < (J *ᵥ v) ⬝ᵥ (G_Y *ᵥ (J *ᵥ v)) :=
  hG.dotProduct_mulVec_pos hv

end PinvSolver

/-! ### 3. Metric Quadratic Norm and Target-Direction Alignment Bounds -/

section TargetAlignment

variable {n m : ℕ}

/-- The squared `G_Y`-metric quadratic norm `w ⬝ᵥ (G_Y *ᵥ w)` of a vector `w : Fin n → ℝ`. -/
def metricQuadNormSq (G_Y : Matrix (Fin n) (Fin n) ℝ) (w : Fin n → ℝ) : ℝ :=
  w ⬝ᵥ (G_Y *ᵥ w)

/-- Definitional unfolding of `metricQuadNormSq`. -/
theorem metricQuadNormSq_def (G_Y : Matrix (Fin n) (Fin n) ℝ) (w : Fin n → ℝ) :
    metricQuadNormSq G_Y w = w ⬝ᵥ (G_Y *ᵥ w) := by
  rw [metricQuadNormSq]

/-- The `G_Y`-metric quadratic norm of `0` is `0`. -/
@[simp]
theorem metricQuadNormSq_zero (G_Y : Matrix (Fin n) (Fin n) ℝ) :
    metricQuadNormSq G_Y 0 = 0 := by
  simp [metricQuadNormSq_def]

/-- Nonnegativity of `metricQuadNormSq G_Y w` when `G_Y` is positive semidefinite. -/
theorem metricQuadNormSq_nonneg {G_Y : Matrix (Fin n) (Fin n) ℝ} (hG : G_Y.PosSemidef)
    (w : Fin n → ℝ) :
    0 ≤ metricQuadNormSq G_Y w := by
  rw [metricQuadNormSq_def]
  exact hG.re_dotProduct_nonneg w

/-- Strict positivity of `metricQuadNormSq G_Y w` when `G_Y` is positive definite is equivalent
to `w ≠ 0`. -/
theorem metricQuadNormSq_pos_iff {G_Y : Matrix (Fin n) (Fin n) ℝ} (hG : G_Y.PosDef)
    (w : Fin n → ℝ) :
    0 < metricQuadNormSq G_Y w ↔ w ≠ 0 := by
  rw [metricQuadNormSq_def]
  refine ⟨fun hpos hw ↦ ?_, fun hw ↦ hG.dotProduct_mulVec_pos hw⟩
  rw [hw, Matrix.mulVec_zero, dotProduct_zero] at hpos
  exact lt_irrefl 0 hpos

private lemma metricQuadNormSq_eq_norm_sq_sqrt {G_Y : Matrix (Fin n) (Fin n) ℝ} (hG : G_Y.PosDef)
    (w : Fin n → ℝ) :
    metricQuadNormSq G_Y w = ‖WithLp.toLp 2 (CFC.sqrt G_Y *ᵥ w)‖ ^ 2 := by
  rw [metricQuadNormSq_def]
  conv_lhs => rw [← sqrt_mul_self_of_posDef hG]
  rw [← Matrix.mulVec_mulVec, dotProduct_mulVec_eq, transpose_sqrt_of_posDef,
    ← real_inner_self_eq_norm_sq, inner_toLp_toLp]

private lemma sqrt_metricQuadNormSq_eq_norm {G_Y : Matrix (Fin n) (Fin n) ℝ} (hG : G_Y.PosDef)
    (w : Fin n → ℝ) :
    Real.sqrt (metricQuadNormSq G_Y w) = ‖WithLp.toLp 2 (CFC.sqrt G_Y *ᵥ w)‖ := by
  rw [metricQuadNormSq_eq_norm_sq_sqrt hG, Real.sqrt_sq (norm_nonneg _)]

private lemma sqrt_metricQuadNormSq_add_le {G_Y : Matrix (Fin n) (Fin n) ℝ} (hG : G_Y.PosDef)
    (u v : Fin n → ℝ) :
    Real.sqrt (metricQuadNormSq G_Y (u + v)) ≤
      Real.sqrt (metricQuadNormSq G_Y u) + Real.sqrt (metricQuadNormSq G_Y v) := by
  rw [sqrt_metricQuadNormSq_eq_norm hG, sqrt_metricQuadNormSq_eq_norm hG,
    sqrt_metricQuadNormSq_eq_norm hG, Matrix.mulVec_add]
  exact norm_add_le (WithLp.toLp 2 (CFC.sqrt G_Y *ᵥ u)) (WithLp.toLp 2 (CFC.sqrt G_Y *ᵥ v))

/-- `G_Y`-Pythagorean decomposition for any projected update `dy = P *ᵥ dy_nat` where
`P = rangeOrthProjMatrix J G_Y`: the squared `G_Y`-error `metricQuadNormSq G_Y (dy - target)`
splits orthogonally into the unrepresented normal component
`metricQuadNormSq G_Y ((1 - P) *ᵥ target)` and the in-range tangential component
`metricQuadNormSq G_Y (dy - P *ᵥ target)`. -/
theorem pullbackNgd_target_pythagoras (J : Matrix (Fin n) (Fin m) ℝ)
    {G_Y : Matrix (Fin n) (Fin n) ℝ} (hG : G_Y.PosDef) (dy dy_nat target : Fin n → ℝ)
    (hdy : dy = rangeOrthProjMatrix J G_Y *ᵥ dy_nat) :
    let P := rangeOrthProjMatrix J G_Y
    metricQuadNormSq G_Y (dy - target) =
      metricQuadNormSq G_Y ((1 - P) *ᵥ target) + metricQuadNormSq G_Y (dy - P *ᵥ target) := by
  intro P
  let u := dy - P *ᵥ target
  let v := (1 - P) *ᵥ target
  have hG_symm : G_Yᵀ = G_Y := hG.isHermitian
  have hdecomp : dy - target = u - v := by
    dsimp only [u, v]
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]
    abel
  have hu_mem : u ∈ LinearMap.range J.mulVecLin := by
    dsimp only [u]
    rw [hdy]
    exact Submodule.sub_mem _
      (rangeOrthProjMatrix_mulVec_mem_range hG dy_nat)
      (rangeOrthProjMatrix_mulVec_mem_range hG target)
  have huv : u ⬝ᵥ (G_Y *ᵥ v) = 0 :=
    dotProduct_rangeOrthProjMatrix_mulVec_eq_zero hG hu_mem target
  have hvu : v ⬝ᵥ (G_Y *ᵥ u) = 0 := by
    rw [dotProduct_mulVec_symm hG_symm, huv]
  rw [hdecomp, metricQuadNormSq_def, metricQuadNormSq_def, metricQuadNormSq_def]
  rw [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, huv, hvu]
  ring

/-- Three-term `G_Y`-metric target-direction error bound for any projected update
`dy = rangeOrthProjMatrix J G_Y *ᵥ dy_nat`: the distance to `y_fxmin - y` is bounded by the sum
of the ambient natural-gradient alignment error `dy_nat - (y_min - y)`, the projection residual
`(1 - rangeOrthProjMatrix J G_Y) *ᵥ dy_nat`, and the minimizer discrepancy `y_fxmin - y_min`. -/
theorem pullbackNgd_target_error_bound (J : Matrix (Fin n) (Fin m) ℝ)
    {G_Y : Matrix (Fin n) (Fin n) ℝ} (hG : G_Y.PosDef)
    (dy dy_nat y y_min y_fxmin : Fin n → ℝ)
    (hdy : dy = rangeOrthProjMatrix J G_Y *ᵥ dy_nat) :
    Real.sqrt (metricQuadNormSq G_Y (dy - (y_fxmin - y))) ≤
      Real.sqrt (metricQuadNormSq G_Y (dy_nat - (y_min - y))) +
        Real.sqrt (metricQuadNormSq G_Y ((1 - rangeOrthProjMatrix J G_Y) *ᵥ dy_nat)) +
        Real.sqrt (metricQuadNormSq G_Y (y_fxmin - y_min)) := by
  let P := rangeOrthProjMatrix J G_Y
  have hdecomp : dy - (y_fxmin - y) =
      (dy_nat - (y_min - y)) + (-((1 - P) *ᵥ dy_nat)) + (-(y_fxmin - y_min)) := by
    rw [hdy, Matrix.sub_mulVec, Matrix.one_mulVec]
    abel
  have hneg1 : metricQuadNormSq G_Y (-((1 - P) *ᵥ dy_nat)) =
      metricQuadNormSq G_Y ((1 - P) *ᵥ dy_nat) := by
    rw [metricQuadNormSq_def, metricQuadNormSq_def, Matrix.mulVec_neg, dotProduct_neg,
      neg_dotProduct, neg_neg]
  have hneg2 : metricQuadNormSq G_Y (-(y_fxmin - y_min)) =
      metricQuadNormSq G_Y (y_fxmin - y_min) := by
    rw [metricQuadNormSq_def, metricQuadNormSq_def, Matrix.mulVec_neg, dotProduct_neg,
      neg_dotProduct, neg_neg]
  rw [hdecomp]
  calc
    Real.sqrt (metricQuadNormSq G_Y
        ((dy_nat - (y_min - y)) + (-((1 - P) *ᵥ dy_nat)) + (-(y_fxmin - y_min))))
      ≤ Real.sqrt (metricQuadNormSq G_Y ((dy_nat - (y_min - y)) + (-((1 - P) *ᵥ dy_nat)))) +
          Real.sqrt (metricQuadNormSq G_Y (-(y_fxmin - y_min))) :=
          sqrt_metricQuadNormSq_add_le hG _ _
    _ ≤ Real.sqrt (metricQuadNormSq G_Y (dy_nat - (y_min - y))) +
          Real.sqrt (metricQuadNormSq G_Y (-((1 - P) *ᵥ dy_nat))) +
          Real.sqrt (metricQuadNormSq G_Y (-(y_fxmin - y_min))) := by
          gcongr
          exact sqrt_metricQuadNormSq_add_le hG _ _
    _ = Real.sqrt (metricQuadNormSq G_Y (dy_nat - (y_min - y))) +
          Real.sqrt (metricQuadNormSq G_Y ((1 - P) *ᵥ dy_nat)) +
          Real.sqrt (metricQuadNormSq G_Y (y_fxmin - y_min)) := by
          rw [hneg1, hneg2]

/-- Exact target-direction recovery: if `dy = rangeOrthProjMatrix J G_Y *ᵥ dy_nat`,
`dy_nat = y_min - y`, `y_min - y ∈ LinearMap.range J.mulVecLin`, and `y_fxmin = y_min`, then
`dy = y_fxmin - y`. -/
theorem pullbackNgd_target_exact_of_aligned (J : Matrix (Fin n) (Fin m) ℝ)
    {G_Y : Matrix (Fin n) (Fin n) ℝ} (hG : G_Y.PosDef)
    (dy dy_nat y y_min y_fxmin : Fin n → ℝ)
    (hdy : dy = rangeOrthProjMatrix J G_Y *ᵥ dy_nat)
    (hnat : dy_nat = y_min - y)
    (hrange : y_min - y ∈ LinearMap.range J.mulVecLin)
    (hmin : y_fxmin = y_min) :
    dy = y_fxmin - y := by
  rw [hdy, hnat, hmin, rangeOrthProjMatrix_mulVec_eq_self hG hrange]

end TargetAlignment

/-! ### 4. Concrete Two-Dimensional Rank-Deficient Witness -/

section Witness

/-- Concrete `Fin 2` rank-deficient witness: with `G_Y = witnessMetric2 = [[2, 1], [1, 2]]`
and rank-1 Jacobian `J = [[1, 1], [0, 0]]`, the `2 × 2` pullback metric matrix
`pullbackMetricMatrix J witnessMetric2` has determinant `0` (hence is singular and not positive
definite), yet `rangeOrthProjMatrix J witnessMetric2 = [[1, 1/2], [0, 0]]`, `pinvPullbackNgdDir`
solves the singular normal equation `pullbackMetricMatrix J witnessMetric2 *ᵥ dx = -(Jᵀ *ᵥ g_Lbar)`,
pushes forward to `-rangeOrthProjMatrix J witnessMetric2 *ᵥ (witnessMetric2⁻¹ *ᵥ g_Lbar)`, and
achieves strict descent `(Jᵀ *ᵥ ![2, 0]) ⬝ᵥ pinvPullbackNgdDir J witnessMetric2 ![2, 0] < 0`. -/
theorem witnessRankDeficientPullback_fin_two (g_Lbar : Fin 2 → ℝ) :
    let J : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun α _ ↦ if α = 0 then 1 else 0
    let P : Matrix (Fin 2) (Fin 2) ℝ := rangeOrthProjMatrix J witnessMetric2
    let dx := pinvPullbackNgdDir J witnessMetric2 g_Lbar
    (pullbackMetricMatrix J witnessMetric2).det = 0 ∧
      ¬ (pullbackMetricMatrix J witnessMetric2).PosDef ∧
      P = Matrix.of (fun i j ↦ if i = 0 then (if j = 0 then 1 else 1 / 2) else 0) ∧
      pullbackMetricMatrix J witnessMetric2 *ᵥ dx = -(Jᵀ *ᵥ g_Lbar) ∧
      J *ᵥ dx = -P *ᵥ (witnessMetric2⁻¹ *ᵥ g_Lbar) ∧
      (Jᵀ *ᵥ (![2, 0] : Fin 2 → ℝ)) ⬝ᵥ
        pinvPullbackNgdDir J witnessMetric2 (![2, 0] : Fin 2 → ℝ) < 0 := by
  intro J P dx
  let J₁ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun α _ ↦ if α = 0 then 1 else 0
  have hJ₁_inj : Function.Injective J₁.mulVecLin := by
    refine (injective_iff_map_eq_zero J₁.mulVecLin).2 fun v hv ↦ ?_
    ext i
    fin_cases i
    have h0 := congrFun hv 0
    simpa [J₁, Matrix.mulVec, dotProduct] using h0
  have hcol : ∀ i : Fin 2,
      pullbackMetricMatrix J witnessMetric2 i 0 = pullbackMetricMatrix J witnessMetric2 i 1 := by
    intro i
    simp [pullbackMetricMatrix_apply, J]
  have hdet : (pullbackMetricMatrix J witnessMetric2).det = 0 := by
    rw [Matrix.det_fin_two, hcol 0, hcol 1]
    ring
  have hnot_pos : ¬ (pullbackMetricMatrix J witnessMetric2).PosDef := by
    intro hpos
    have hpos_det := hpos.det_pos
    linarith
  have hrange : LinearMap.range J.mulVecLin = LinearMap.range J₁.mulVecLin := by
    ext y
    simp only [LinearMap.mem_range, Matrix.mulVecLin_apply]
    constructor
    · rintro ⟨v, rfl⟩
      refine ⟨![v 0 + v 1], ?_⟩
      ext α
      fin_cases α <;> simp [J, J₁, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · rintro ⟨w, rfl⟩
      refine ⟨![w 0, 0], ?_⟩
      ext α
      fin_cases α <;> simp [J, J₁, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hP_eq : P = Matrix.of (fun i j ↦ if i = 0 then (if j = 0 then 1 else 1 / 2) else 0) := by
    have h1 := rangeOrthProjMatrix_eq_of_same_range posDef_witnessMetric2 hrange
    have h2 := rangeOrthProjMatrix_eq_metricOrthProjMatrix posDef_witnessMetric2 hJ₁_inj
    have h3 := (witnessProj_fin_two g_Lbar).2.1
    dsimp only [P]
    rw [h1, h2]
    exact h3
  have hgrad_ne : Jᵀ *ᵥ (![2, 0] : Fin 2 → ℝ) ≠ 0 := by
    intro hzero
    have h0 := congrFun hzero 0
    simp [J, Matrix.mulVec, dotProduct] at h0
  exact ⟨hdet, hnot_pos, hP_eq,
    pullbackMetricMatrix_mulVec_pinvPullbackNgdDir J posDef_witnessMetric2 g_Lbar,
    mulVec_eq_neg_rangeOrthProjMatrix_of_pullbackMetricMatrix posDef_witnessMetric2 g_Lbar dx
      (pullbackMetricMatrix_mulVec_pinvPullbackNgdDir J posDef_witnessMetric2 g_Lbar),
    dotProduct_neg_pullbackNgd_lt_zero posDef_witnessMetric2 hgrad_ne _
      (pullbackMetricMatrix_mulVec_pinvPullbackNgdDir J posDef_witnessMetric2 _)⟩

end Witness

end Optimization.NaturalGradient
