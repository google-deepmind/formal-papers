/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.MatrixMetric
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Analysis.Matrix.PosDef

/-!
# Coordinate Pullback Natural Gradient and Regularized Hessian Metrics on Euclidean Space

This module develops the finite-dimensional Euclidean coordinate theory of pullback natural
gradient descent and regularized Hessian metrics:

* **Coordinate pullback metric matrix**: for a Jacobian matrix `J : Matrix (Fin n) (Fin m) ℝ`
  and ambient metric matrix `G_Y : Matrix (Fin n) (Fin n) ℝ`, defines
  `pullbackMetricMatrix J G_Y = Jᵀ * G_Y * J`, establishes symmetry, positive
  semidefiniteness, and characterizes positive definiteness via injectivity of `J.mulVecLin`
  when `G_Y.PosDef`.
* **Metric orthogonal projection matrix**: defines
  `metricOrthProjMatrix J G_Y = J * (pullbackMetricMatrix J G_Y)⁻¹ * Jᵀ * G_Y` and proves
  idempotence (`P * P = P`), range preservation (`P * J = J`), `G_Y`-self-adjointness
  (`G_Y * P = Pᵀ * G_Y`), `G_Y`-orthogonality (`Pᵀ * G_Y * (1 - P) = 0`), and the pullback
  natural gradient identity
  `J *ᵥ (- (Jᵀ * G_Y * J)⁻¹ *ᵥ (Jᵀ *ᵥ g_Lbar)) = - P *ᵥ (G_Y⁻¹ *ᵥ g_Lbar)`.
* **Regularized Hessian reference metric**: defines `regHessianMatrix H ε = H + ε • 1` and
  proves positive definiteness under both Rayleigh lower bounds (`-lamMin < ε` and
  `ε = |lamMin| + c` with `0 < c`) and spectral eigenvalue lower bounds
  (`-(Matrix.IsHermitian.eigenvalues hH i) < ε`).
* **Riemannian manifold bridge & `Fin 2` witnesses**: defines `coordJacobianMatrix f x`,
  relates `fderiv ℝ f x` to `coordJacobianMatrix f x *ᵥ v.ofLp`, identifies the fiber inner
  product of `(matrixRiemannianMetric G_Y hG_smooth hG_pos).pullback f hf hinj` with
  `matrixRiemannianMetric (fun z ↦ pullbackMetricMatrix (coordJacobianMatrix f z) (G_Y (f z)))`,
  and provides non-diagonal `Fin 2` witnesses and sharpness counterexamples.

## Main declarations

* `Optimization.NaturalGradient.pullbackMetricMatrix`,
  `Optimization.NaturalGradient.pullbackMetricMatrix_def`,
  `Optimization.NaturalGradient.pullbackMetricMatrix_apply`,
  `Optimization.NaturalGradient.pullbackMetricMatrix_one_left`,
  `Optimization.NaturalGradient.pullbackMetricMatrix_one_right`,
  `Optimization.NaturalGradient.pullbackMetricMatrix_mul`,
  `Optimization.NaturalGradient.isSymm_pullbackMetricMatrix`,
  `Optimization.NaturalGradient.posSemidef_pullbackMetricMatrix`,
  `Optimization.NaturalGradient.posDef_pullbackMetricMatrix_iff`,
  `Optimization.NaturalGradient.posDef_pullbackMetricMatrix`.
* `Optimization.NaturalGradient.metricOrthProjMatrix`,
  `Optimization.NaturalGradient.metricOrthProjMatrix_def`,
  `Optimization.NaturalGradient.metricOrthProjMatrix_mul_self`,
  `Optimization.NaturalGradient.metricOrthProjMatrix_mul_right`,
  `Optimization.NaturalGradient.metricOrthProjMatrix_selfAdjoint`,
  `Optimization.NaturalGradient.metricOrthProjMatrix_orth`,
  `Optimization.NaturalGradient.mulVec_neg_inv_pullbackMetricMatrix`.
* `Optimization.NaturalGradient.regHessianMatrix`,
  `Optimization.NaturalGradient.regHessianMatrix_def`,
  `Optimization.NaturalGradient.regHessianMatrix_apply`,
  `Optimization.NaturalGradient.regHessianMatrix_zero`,
  `Optimization.NaturalGradient.isSymm_regHessianMatrix`,
  `Optimization.NaturalGradient.posDef_regHessianMatrix_of_lower_bound`,
  `Optimization.NaturalGradient.posDef_regHessianMatrix_abs_add_pos`,
  `Optimization.NaturalGradient.dotProduct_mulVec_ge_of_forall_eigenvalues_ge`,
  `Optimization.NaturalGradient.posDef_regHessianMatrix_iff_eigenvalues`,
  `Optimization.NaturalGradient.posDef_regHessianMatrix_of_eigenvalues`.
* `Optimization.NaturalGradient.coordJacobianMatrix`,
  `Optimization.NaturalGradient.coordJacobianMatrix_def`,
  `Optimization.NaturalGradient.coordJacobianMatrix_apply`,
  `Optimization.NaturalGradient.coordJacobianMatrix_id`,
  `Optimization.NaturalGradient.fderiv_apply_eq_coordJacobianMatrix_mulVec`,
  `Optimization.NaturalGradient.coordJacobianMatrix_comp`,
  `Optimization.NaturalGradient.contDiff_pullbackMetricMatrix`,
  `Optimization.NaturalGradient.posDef_pullbackMetricMatrix_of_mfderiv_injective`,
  `Optimization.NaturalGradient.pullback_matrixRiemannianMetric_eq`,
  `Optimization.NaturalGradient.pullback_matrixRiemannianMetric_inner`,
  `Optimization.NaturalGradient.withMetric_pullback_matrixRiemannianMetric_inner`.
* `Optimization.NaturalGradient.witnessMetric2`,
  `Optimization.NaturalGradient.posDef_witnessMetric2`,
  `Optimization.NaturalGradient.witnessProj_fin_two`,
  `Optimization.NaturalGradient.witnessRegHessian_fin_two`,
  `Optimization.NaturalGradient.not_posDef_regHessian_threshold_fin_two`,
  `Optimization.NaturalGradient.witnessImmersionPullback_fin_two`.

## References

* Shaojun Dong, Fengyu Le, Meng Zhang, Si-Jing Tao, Chao Wang, et al., *Generalization to the
  Natural Gradient Descent*, arXiv:2210.02764 (2022) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Bundle Filter Function Manifold Set TauCeti TauCeti.Manifold
open scoped ContDiff ENNReal Manifold Matrix Topology

namespace Optimization.NaturalGradient

/-! ### 1. Coordinate Pullback Metric Matrix and Metric Orthogonal Projection -/

section PullbackAndProjection

variable {n m : ℕ}

/-- The coordinate pullback metric matrix `Jᵀ * G_Y * J` associated with a Jacobian matrix
`J : Matrix (Fin n) (Fin m) ℝ` and ambient metric matrix `G_Y : Matrix (Fin n) (Fin n) ℝ`. -/
def pullbackMetricMatrix (J : Matrix (Fin n) (Fin m) ℝ) (G_Y : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  Jᵀ * G_Y * J

/-- Definitional unfolding of `pullbackMetricMatrix`. -/
theorem pullbackMetricMatrix_def (J : Matrix (Fin n) (Fin m) ℝ) (G_Y : Matrix (Fin n) (Fin n) ℝ) :
    pullbackMetricMatrix J G_Y = Jᵀ * G_Y * J := by
  rw [pullbackMetricMatrix]

/-- Entrywise coordinate formula for `pullbackMetricMatrix J G_Y`. -/
@[simp, grind =]
theorem pullbackMetricMatrix_apply (J : Matrix (Fin n) (Fin m) ℝ)
    (G_Y : Matrix (Fin n) (Fin n) ℝ) (i j : Fin m) :
    pullbackMetricMatrix J G_Y i j = ∑ α : Fin n, ∑ β : Fin n, J α i * G_Y α β * J β j := by
  rw [pullbackMetricMatrix_def]
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [Finset.sum_mul]

/-- Pulling back a matrix `G_Y` along the identity matrix returns `G_Y`. -/
@[simp, grind =]
theorem pullbackMetricMatrix_one_left (G_Y : Matrix (Fin n) (Fin n) ℝ) :
    pullbackMetricMatrix (1 : Matrix (Fin n) (Fin n) ℝ) G_Y = G_Y := by
  rw [pullbackMetricMatrix_def, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]

/-- Pulling back the identity matrix along `J` gives the Gram matrix `Jᵀ * J`. -/
@[simp, grind =]
theorem pullbackMetricMatrix_one_right (J : Matrix (Fin n) (Fin m) ℝ) :
    pullbackMetricMatrix J (1 : Matrix (Fin n) (Fin n) ℝ) = Jᵀ * J := by
  rw [pullbackMetricMatrix_def, Matrix.mul_one]

/-- Functoriality of `pullbackMetricMatrix` under matrix multiplication: pulling back `G_Y`
along `A * B` equals pulling back `pullbackMetricMatrix A G_Y` along `B`. -/
theorem pullbackMetricMatrix_mul {k : ℕ} (A : Matrix (Fin k) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (G_Y : Matrix (Fin k) (Fin k) ℝ) :
    pullbackMetricMatrix (A * B) G_Y = pullbackMetricMatrix B (pullbackMetricMatrix A G_Y) := by
  simp only [pullbackMetricMatrix_def, Matrix.transpose_mul, Matrix.mul_assoc]

private lemma dotProduct_mulVec_pullbackMetricMatrix (J : Matrix (Fin n) (Fin m) ℝ)
    (G_Y : Matrix (Fin n) (Fin n) ℝ) (v : Fin m → ℝ) :
    v ⬝ᵥ (pullbackMetricMatrix J G_Y *ᵥ v) = (J *ᵥ v) ⬝ᵥ (G_Y *ᵥ (J *ᵥ v)) := by
  rw [pullbackMetricMatrix_def, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

/-- Symmetry of `pullbackMetricMatrix J G_Y` when `G_Y` is symmetric. -/
theorem isSymm_pullbackMetricMatrix (J : Matrix (Fin n) (Fin m) ℝ)
    {G_Y : Matrix (Fin n) (Fin n) ℝ} (hG : G_Y.IsSymm) :
    (pullbackMetricMatrix J G_Y).IsSymm := by
  rw [pullbackMetricMatrix_def]
  exact Matrix.isHermitian_conjTranspose_mul_mul J hG

/-- Positive semidefiniteness of `pullbackMetricMatrix J G_Y` when `G_Y` is positive
semidefinite. -/
theorem posSemidef_pullbackMetricMatrix (J : Matrix (Fin n) (Fin m) ℝ)
    {G_Y : Matrix (Fin n) (Fin n) ℝ} (hG : G_Y.PosSemidef) :
    (pullbackMetricMatrix J G_Y).PosSemidef := by
  rw [pullbackMetricMatrix_def]
  exact hG.conjTranspose_mul_mul_same J

/-- When `G_Y` is positive definite, `pullbackMetricMatrix J G_Y` is positive definite if and only
if `J.mulVecLin` is injective. -/
theorem posDef_pullbackMetricMatrix_iff {J : Matrix (Fin n) (Fin m) ℝ}
    {G_Y : Matrix (Fin n) (Fin n) ℝ} (hG : G_Y.PosDef) :
    (pullbackMetricMatrix J G_Y).PosDef ↔ Function.Injective J.mulVecLin := by
  refine ⟨fun hpos ↦ (injective_iff_map_eq_zero J.mulVecLin).2 fun v hv ↦ ?_,
    fun hJ ↦ ?_⟩
  · by_contra hv0
    have hlt : 0 < star v ⬝ᵥ (pullbackMetricMatrix J G_Y *ᵥ v) := hpos.dotProduct_mulVec_pos hv0
    have hv' : J *ᵥ v = 0 := hv
    have hzero : star v ⬝ᵥ (pullbackMetricMatrix J G_Y *ᵥ v) = 0 := by
      change v ⬝ᵥ (pullbackMetricMatrix J G_Y *ᵥ v) = 0
      rw [dotProduct_mulVec_pullbackMetricMatrix, hv', Matrix.mulVec_zero, dotProduct_zero]
    linarith
  · rw [pullbackMetricMatrix_def]
    exact hG.conjTranspose_mul_mul_same hJ

/-- Positive definiteness of `pullbackMetricMatrix J G_Y` when `G_Y` is positive definite and
`J.mulVecLin` is injective. -/
theorem posDef_pullbackMetricMatrix {J : Matrix (Fin n) (Fin m) ℝ}
    {G_Y : Matrix (Fin n) (Fin n) ℝ} (hG : G_Y.PosDef) (hJ : Function.Injective J.mulVecLin) :
    (pullbackMetricMatrix J G_Y).PosDef :=
  (posDef_pullbackMetricMatrix_iff hG).2 hJ

/-- The `G_Y`-orthogonal projection matrix `J * (Jᵀ * G_Y * J)⁻¹ * Jᵀ * G_Y` onto the column
range of `J`. -/
def metricOrthProjMatrix (J : Matrix (Fin n) (Fin m) ℝ) (G_Y : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  J * (pullbackMetricMatrix J G_Y)⁻¹ * Jᵀ * G_Y

/-- Definitional unfolding of `metricOrthProjMatrix`. -/
theorem metricOrthProjMatrix_def (J : Matrix (Fin n) (Fin m) ℝ) (G_Y : Matrix (Fin n) (Fin n) ℝ) :
    metricOrthProjMatrix J G_Y = J * (pullbackMetricMatrix J G_Y)⁻¹ * Jᵀ * G_Y := by
  rw [metricOrthProjMatrix]

private lemma inv_mul_pullbackMetricMatrix {J : Matrix (Fin n) (Fin m) ℝ}
    {G_Y : Matrix (Fin n) (Fin n) ℝ} (hG : G_Y.PosDef) (hJ : Function.Injective J.mulVecLin) :
    (pullbackMetricMatrix J G_Y)⁻¹ * pullbackMetricMatrix J G_Y = 1 :=
  Matrix.nonsing_inv_mul _
    ((Matrix.isUnit_iff_isUnit_det _).1 (posDef_pullbackMetricMatrix hG hJ).isUnit)

/-- Idempotence `P * P = P` of the `G_Y`-orthogonal projection matrix
`P = metricOrthProjMatrix J G_Y` when `G_Y` is positive definite and `J.mulVecLin` is
injective. -/
theorem metricOrthProjMatrix_mul_self {J : Matrix (Fin n) (Fin m) ℝ}
    {G_Y : Matrix (Fin n) (Fin n) ℝ} (hG : G_Y.PosDef) (hJ : Function.Injective J.mulVecLin) :
    metricOrthProjMatrix J G_Y * metricOrthProjMatrix J G_Y = metricOrthProjMatrix J G_Y := by
  let A := pullbackMetricMatrix J G_Y
  have hinv : A⁻¹ * A = 1 := inv_mul_pullbackMetricMatrix hG hJ
  rw [metricOrthProjMatrix_def]
  calc
    (J * A⁻¹ * Jᵀ * G_Y) * (J * A⁻¹ * Jᵀ * G_Y)
      = J * (A⁻¹ * (Jᵀ * G_Y * J)) * A⁻¹ * Jᵀ * G_Y := by simp only [Matrix.mul_assoc]
    _ = J * (A⁻¹ * A) * A⁻¹ * Jᵀ * G_Y := by rw [← pullbackMetricMatrix_def]
    _ = J * A⁻¹ * Jᵀ * G_Y := by rw [hinv, Matrix.mul_one]

/-- Column-range invariance `P * J = J` of `P = metricOrthProjMatrix J G_Y` when `G_Y` is
positive definite and `J.mulVecLin` is injective. -/
theorem metricOrthProjMatrix_mul_right {J : Matrix (Fin n) (Fin m) ℝ}
    {G_Y : Matrix (Fin n) (Fin n) ℝ} (hG : G_Y.PosDef) (hJ : Function.Injective J.mulVecLin) :
    metricOrthProjMatrix J G_Y * J = J := by
  let A := pullbackMetricMatrix J G_Y
  have hinv : A⁻¹ * A = 1 := inv_mul_pullbackMetricMatrix hG hJ
  rw [metricOrthProjMatrix_def]
  calc
    (J * A⁻¹ * Jᵀ * G_Y) * J = J * (A⁻¹ * (Jᵀ * G_Y * J)) := by simp only [Matrix.mul_assoc]
    _ = J * (A⁻¹ * A) := by rw [← pullbackMetricMatrix_def]
    _ = J := by rw [hinv, Matrix.mul_one]

/-- `G_Y`-self-adjointness `G_Y * P = Pᵀ * G_Y` of `P = metricOrthProjMatrix J G_Y` when `G_Y` is
positive definite and `J.mulVecLin` is injective. -/
theorem metricOrthProjMatrix_selfAdjoint {J : Matrix (Fin n) (Fin m) ℝ}
    {G_Y : Matrix (Fin n) (Fin n) ℝ} (hG : G_Y.PosDef) (hJ : Function.Injective J.mulVecLin) :
    G_Y * metricOrthProjMatrix J G_Y = (metricOrthProjMatrix J G_Y)ᵀ * G_Y := by
  let A := pullbackMetricMatrix J G_Y
  have hG_symm : G_Yᵀ = G_Y := hG.isHermitian
  have hA_inv_symm : (A⁻¹)ᵀ = A⁻¹ := (posDef_pullbackMetricMatrix hG hJ).inv.isHermitian
  rw [metricOrthProjMatrix_def]
  calc
    G_Y * (J * A⁻¹ * Jᵀ * G_Y)
      = G_Y * J * A⁻¹ * Jᵀ * G_Y := by simp only [Matrix.mul_assoc]
    _ = G_Yᵀ * (Jᵀ)ᵀ * (A⁻¹)ᵀ * Jᵀ * G_Y := by
        rw [hG_symm, Matrix.transpose_transpose, hA_inv_symm]
    _ = (J * A⁻¹ * Jᵀ * G_Y)ᵀ * G_Y := by
        simp only [Matrix.transpose_mul, Matrix.mul_assoc]

/-- `G_Y`-orthogonality `Pᵀ * G_Y * (1 - P) = 0` of `P = metricOrthProjMatrix J G_Y` when `G_Y` is
positive definite and `J.mulVecLin` is injective. -/
theorem metricOrthProjMatrix_orth {J : Matrix (Fin n) (Fin m) ℝ}
    {G_Y : Matrix (Fin n) (Fin n) ℝ} (hG : G_Y.PosDef) (hJ : Function.Injective J.mulVecLin) :
    (metricOrthProjMatrix J G_Y)ᵀ * G_Y * (1 - metricOrthProjMatrix J G_Y) = 0 := by
  let P := metricOrthProjMatrix J G_Y
  calc
    Pᵀ * G_Y * (1 - P) = (G_Y * P) * (1 - P) := by rw [metricOrthProjMatrix_selfAdjoint hG hJ]
    _ = G_Y * (P * (1 - P)) := by rw [Matrix.mul_assoc]
    _ = G_Y * (P - P * P) := by rw [Matrix.mul_sub, Matrix.mul_one]
    _ = G_Y * (P - P) := by rw [metricOrthProjMatrix_mul_self hG hJ]
    _ = 0 := by rw [sub_self, Matrix.mul_zero]

/-- Pullback natural gradient projection identity in coordinates:
`J *ᵥ (- (Jᵀ * G_Y * J)⁻¹ *ᵥ (Jᵀ *ᵥ g_Lbar)) = - P *ᵥ (G_Y⁻¹ *ᵥ g_Lbar)`. -/
theorem mulVec_neg_inv_pullbackMetricMatrix {J : Matrix (Fin n) (Fin m) ℝ}
    {G_Y : Matrix (Fin n) (Fin n) ℝ} (hG : G_Y.PosDef) (hJ : Function.Injective J.mulVecLin)
    (g_Lbar : Fin n → ℝ) :
    J *ᵥ (- (pullbackMetricMatrix J G_Y)⁻¹ *ᵥ (Jᵀ *ᵥ g_Lbar)) =
      - (metricOrthProjMatrix J G_Y) *ᵥ (G_Y⁻¹ *ᵥ g_Lbar) := by
  have hG_inv : G_Y * G_Y⁻¹ = 1 :=
    Matrix.mul_nonsing_inv G_Y ((Matrix.isUnit_iff_isUnit_det G_Y).1 hG.isUnit)
  have hPJ : metricOrthProjMatrix J G_Y * J = J := metricOrthProjMatrix_mul_right hG hJ
  have hPP : metricOrthProjMatrix J G_Y * metricOrthProjMatrix J G_Y = metricOrthProjMatrix J G_Y :=
    metricOrthProjMatrix_mul_self hG hJ
  have hmat : J * (pullbackMetricMatrix J G_Y)⁻¹ * Jᵀ = metricOrthProjMatrix J G_Y * G_Y⁻¹ := by
    rw [metricOrthProjMatrix_def]
    calc
      J * (pullbackMetricMatrix J G_Y)⁻¹ * Jᵀ
        = J * (pullbackMetricMatrix J G_Y)⁻¹ * Jᵀ * 1 := by rw [Matrix.mul_one]
      _ = J * (pullbackMetricMatrix J G_Y)⁻¹ * Jᵀ * (G_Y * G_Y⁻¹) := by rw [hG_inv]
      _ = (J * (pullbackMetricMatrix J G_Y)⁻¹ * Jᵀ * G_Y) * G_Y⁻¹ := by
          simp only [Matrix.mul_assoc]
  calc
    J *ᵥ (- (pullbackMetricMatrix J G_Y)⁻¹ *ᵥ (Jᵀ *ᵥ g_Lbar))
      = - (J *ᵥ ((pullbackMetricMatrix J G_Y)⁻¹ *ᵥ (Jᵀ *ᵥ g_Lbar))) := by
          rw [Matrix.neg_mulVec, Matrix.mulVec_neg]
    _ = - ((J * (pullbackMetricMatrix J G_Y)⁻¹ * Jᵀ) *ᵥ g_Lbar) := by
          rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    _ = - (((metricOrthProjMatrix J G_Y * J) *
          (pullbackMetricMatrix J G_Y)⁻¹ * Jᵀ) *ᵥ g_Lbar) := by
          rw [hPJ]
    _ = - ((metricOrthProjMatrix J G_Y *
          (J * (pullbackMetricMatrix J G_Y)⁻¹ * Jᵀ)) *ᵥ g_Lbar) := by
          simp only [Matrix.mul_assoc]
    _ = - ((metricOrthProjMatrix J G_Y * G_Y⁻¹) *ᵥ g_Lbar) := by
          rw [hmat, ← Matrix.mul_assoc, hPP]
    _ = - (metricOrthProjMatrix J G_Y) *ᵥ (G_Y⁻¹ *ᵥ g_Lbar) := by
          rw [← Matrix.mulVec_mulVec, ← Matrix.neg_mulVec]

end PullbackAndProjection

/-! ### 2. Regularized Hessian Reference Metric and Spectral Lower Bound -/

section RegularizedHessian

variable {n : ℕ}

/-- The regularized Hessian matrix `H + ε • 1` for a symmetric matrix `H : Matrix (Fin n) (Fin n) ℝ`
and scalar shift `ε : ℝ`. -/
def regHessianMatrix (H : Matrix (Fin n) (Fin n) ℝ) (ε : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  H + ε • 1

/-- Definitional unfolding of `regHessianMatrix`. -/
theorem regHessianMatrix_def (H : Matrix (Fin n) (Fin n) ℝ) (ε : ℝ) :
    regHessianMatrix H ε = H + ε • 1 := by
  rw [regHessianMatrix]

/-- Entrywise coordinate formula for `regHessianMatrix H ε`. -/
@[simp, grind =]
theorem regHessianMatrix_apply (H : Matrix (Fin n) (Fin n) ℝ) (ε : ℝ) (i j : Fin n) :
    regHessianMatrix H ε i j = H i j + if i = j then ε else 0 := by
  rw [regHessianMatrix_def, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    mul_ite, mul_one, mul_zero]

/-- Regularizing with shift `ε = 0` leaves `H` unchanged. -/
@[simp, grind =]
theorem regHessianMatrix_zero (H : Matrix (Fin n) (Fin n) ℝ) :
    regHessianMatrix H 0 = H := by
  rw [regHessianMatrix_def, zero_smul, add_zero]

/-- Symmetry of `regHessianMatrix H ε` when `H` is symmetric. -/
theorem isSymm_regHessianMatrix {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsSymm) (ε : ℝ) :
    (regHessianMatrix H ε).IsSymm := by
  rw [regHessianMatrix_def, Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_smul,
    Matrix.transpose_one, hH]

private lemma dotProduct_self_pos_of_ne_zero {v : Fin n → ℝ} (hv : v ≠ 0) :
    0 < v ⬝ᵥ v := by
  obtain ⟨i, hi⟩ : ∃ i : Fin n, v i ≠ 0 := by
    by_contra! h
    exact hv (funext h)
  refine Finset.sum_pos' (fun j _ ↦ mul_self_nonneg (v j))
    ⟨i, Finset.mem_univ i, mul_self_pos.2 hi⟩

/-- Positive definiteness of `regHessianMatrix H ε` when `H` is symmetric,
`lamMin * (v ⬝ᵥ v) ≤ v ⬝ᵥ (H *ᵥ v)` for all `v`, and `-lamMin < ε`. -/
theorem posDef_regHessianMatrix_of_lower_bound {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsSymm)
    {lamMin ε : ℝ} (hlow : ∀ v : Fin n → ℝ, lamMin * (v ⬝ᵥ v) ≤ v ⬝ᵥ (H *ᵥ v))
    (hε : -lamMin < ε) :
    (regHessianMatrix H ε).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨isSymm_regHessianMatrix hH ε, fun v hv ↦ ?_⟩
  change 0 < v ⬝ᵥ (regHessianMatrix H ε *ᵥ v)
  rw [regHessianMatrix_def, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_add, dotProduct_smul, smul_eq_mul]
  have hv_pos : 0 < v ⬝ᵥ v := dotProduct_self_pos_of_ne_zero hv
  have hsum_pos : 0 < lamMin + ε := by linarith
  calc
    0 < (lamMin + ε) * (v ⬝ᵥ v) := mul_pos hsum_pos hv_pos
    _ = lamMin * (v ⬝ᵥ v) + ε * (v ⬝ᵥ v) := by ring
    _ ≤ v ⬝ᵥ (H *ᵥ v) + ε * (v ⬝ᵥ v) := add_le_add_left (hlow v) _

/-- Positive definiteness of `regHessianMatrix H (|lamMin| + c)` when `H` is symmetric,
`lamMin * (v ⬝ᵥ v) ≤ v ⬝ᵥ (H *ᵥ v)` for all `v`, and `0 < c`. -/
theorem posDef_regHessianMatrix_abs_add_pos {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsSymm)
    {lamMin c : ℝ} (hlow : ∀ v : Fin n → ℝ, lamMin * (v ⬝ᵥ v) ≤ v ⬝ᵥ (H *ᵥ v))
    (hc : 0 < c) :
    (regHessianMatrix H (|lamMin| + c)).PosDef :=
  posDef_regHessianMatrix_of_lower_bound hH hlow (by linarith [neg_le_abs lamMin])

private lemma regHessianMatrix_eq_conj_diagonal {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.IsHermitian) (ε : ℝ) :
    let U : Matrix (Fin n) (Fin n) ℝ := Matrix.IsHermitian.eigenvectorUnitary hH
    regHessianMatrix H ε =
      U * Matrix.diagonal (fun i ↦ Matrix.IsHermitian.eigenvalues hH i + ε) * star U := by
  intro U
  have hspec : H = U * Matrix.diagonal (Matrix.IsHermitian.eigenvalues hH) * star U := by
    simpa [U, Unitary.conjStarAlgAut_apply] using Matrix.IsHermitian.spectral_theorem hH
  have hU_mul : U * star U = 1 := by simp [U]
  have hdiag : Matrix.diagonal (fun i ↦ Matrix.IsHermitian.eigenvalues hH i + ε) =
      Matrix.diagonal (Matrix.IsHermitian.eigenvalues hH) +
        ε • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  rw [regHessianMatrix_def]
  conv_lhs => rw [hspec]
  rw [hdiag, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
    hU_mul]

/-- Spectral characterization of positive definiteness for `regHessianMatrix H ε`: for a
symmetric matrix `H`, `H + ε • 1` is positive definite if and only if
`-(Matrix.IsHermitian.eigenvalues (hH : H.IsHermitian) i) < ε` for every index `i`. -/
theorem posDef_regHessianMatrix_iff_eigenvalues {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.IsSymm) (ε : ℝ) :
    (regHessianMatrix H ε).PosDef ↔
      ∀ i : Fin n, -(Matrix.IsHermitian.eigenvalues (hH : H.IsHermitian) i) < ε := by
  have hunit :
      IsUnit ((Matrix.IsHermitian.eigenvectorUnitary (hH : H.IsHermitian) :
        Matrix (Fin n) (Fin n) ℝ)) :=
    Unitary.isUnit_coe
  rw [regHessianMatrix_eq_conj_diagonal (hH : H.IsHermitian) ε,
    Matrix.IsUnit.posDef_star_right_conjugate_iff hunit, Matrix.posDef_diagonal_iff]
  exact forall_congr' fun i ↦ neg_lt_iff_pos_add'.symm

/-- Spectral lower bound criterion: if `H` is symmetric and
`-(Matrix.IsHermitian.eigenvalues (hH : H.IsHermitian) i) < ε` for every `i`, then
`regHessianMatrix H ε` is positive definite. -/
theorem posDef_regHessianMatrix_of_eigenvalues {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.IsSymm) {ε : ℝ}
    (hε : ∀ i : Fin n, -(Matrix.IsHermitian.eigenvalues (hH : H.IsHermitian) i) < ε) :
    (regHessianMatrix H ε).PosDef :=
  (posDef_regHessianMatrix_iff_eigenvalues hH ε).2 hε

/-- Rayleigh lower bound from eigenvalues: if `H` is symmetric and every eigenvalue of
`(hH : H.IsHermitian)` is at least `lamMin`, then `lamMin * (v ⬝ᵥ v) ≤ v ⬝ᵥ (H *ᵥ v)`
for all `v : Fin n → ℝ`. -/
theorem dotProduct_mulVec_ge_of_forall_eigenvalues_ge {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.IsSymm) {lamMin : ℝ}
    (hlow : ∀ i : Fin n, lamMin ≤ Matrix.IsHermitian.eigenvalues (hH : H.IsHermitian) i)
    (v : Fin n → ℝ) :
    lamMin * (v ⬝ᵥ v) ≤ v ⬝ᵥ (H *ᵥ v) := by
  let hHerm : H.IsHermitian := hH
  let U : Matrix (Fin n) (Fin n) ℝ := Matrix.IsHermitian.eigenvectorUnitary hHerm
  let y : Fin n → ℝ := star U *ᵥ v
  have hspec : H = U * Matrix.diagonal (Matrix.IsHermitian.eigenvalues hHerm) * star U := by
    simpa [U, Unitary.conjStarAlgAut_apply] using Matrix.IsHermitian.spectral_theorem hHerm
  have hU_mul : U * star U = 1 := by simp [U]
  have hy_norm : y ⬝ᵥ y = v ⬝ᵥ v := by
    calc
      y ⬝ᵥ y = ((star U *ᵥ v) ᵥ* star U) ⬝ᵥ v := Matrix.dotProduct_mulVec _ _ _
      _ = ((v ᵥ* (star U)ᵀ) ᵥ* star U) ⬝ᵥ v := by rw [← Matrix.vecMul_transpose (star U) v]
      _ = (v ᵥ* ((star U)ᵀ * star U)) ⬝ᵥ v := by rw [Matrix.vecMul_vecMul]
      _ = (v ᵥ* (U * star U)) ⬝ᵥ v := by
          have hstar : (star U)ᵀ = U := by
            ext i j
            simp [Matrix.star_apply]
          rw [hstar]
      _ = (v ᵥ* (1 : Matrix (Fin n) (Fin n) ℝ)) ⬝ᵥ v := by rw [hU_mul]
      _ = v ⬝ᵥ v := by rw [Matrix.vecMul_one]
  have hquad :
      v ⬝ᵥ (H *ᵥ v) = ∑ i : Fin n, Matrix.IsHermitian.eigenvalues hHerm i * (y i * y i) := by
    calc
      v ⬝ᵥ (H *ᵥ v) =
          v ⬝ᵥ ((U * Matrix.diagonal (Matrix.IsHermitian.eigenvalues hHerm) * star U) *ᵥ v) := by
          congr 2
      _ = v ⬝ᵥ (U *ᵥ (Matrix.diagonal (Matrix.IsHermitian.eigenvalues hHerm) *ᵥ y)) := by
          simp only [y, ← Matrix.mulVec_mulVec]
      _ = y ⬝ᵥ (Matrix.diagonal (Matrix.IsHermitian.eigenvalues hHerm) *ᵥ y) := by
          rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
          have hUt : Uᵀ = star U := by
            ext i j
            simp [Matrix.star_apply]
          rw [hUt]
      _ = ∑ i : Fin n, Matrix.IsHermitian.eigenvalues hHerm i * (y i * y i) := by
          simp only [dotProduct, Matrix.mulVec_diagonal]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [← hy_norm, hquad, dotProduct, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hlow i) (mul_self_nonneg (y i))

end RegularizedHessian

/-! ### 3. Bridge to `TauCeti.Manifold.matrixRiemannianMetric` and `WithMetric` -/

section ManifoldBridge

variable {m n : ℕ}

/-- Coordinate Jacobian matrix of a map
`f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)` at `x`, with `(α, i)` entry given
by the partial derivative `fderiv ℝ (fun z ↦ f z α) x (EuclideanSpace.single i 1)`. -/
def coordJacobianMatrix (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin m)) : Matrix (Fin n) (Fin m) ℝ :=
  Matrix.of fun α i ↦ fderiv ℝ (fun z ↦ f z α) x (EuclideanSpace.single i 1)

/-- Definitional unfolding of `coordJacobianMatrix`. -/
theorem coordJacobianMatrix_def (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin m)) :
    coordJacobianMatrix f x =
      Matrix.of fun α i ↦ fderiv ℝ (fun z ↦ f z α) x (EuclideanSpace.single i 1) := by
  rw [coordJacobianMatrix]

/-- Entrywise evaluation of `coordJacobianMatrix`. -/
@[simp, grind =]
theorem coordJacobianMatrix_apply (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin m)) (α : Fin n) (i : Fin m) :
    coordJacobianMatrix f x α i = fderiv ℝ (fun z ↦ f z α) x (EuclideanSpace.single i 1) := by
  rw [coordJacobianMatrix_def, Matrix.of_apply]

/-- The coordinate Jacobian matrix of the identity map is the identity matrix. -/
@[simp, grind =]
theorem coordJacobianMatrix_id (x : EuclideanSpace ℝ (Fin n)) :
    coordJacobianMatrix (id : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x = 1 := by
  ext α i
  have hproj : (fun z : EuclideanSpace ℝ (Fin n) ↦ (id z) α) =
      (EuclideanSpace.proj α : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) := rfl
  rw [coordJacobianMatrix_apply, hproj, ContinuousLinearMap.fderiv]
  simp [EuclideanSpace.single, Matrix.one_apply]

private lemma euclideanSpace_eq_sum_single (v : EuclideanSpace ℝ (Fin m)) :
    v = ∑ i : Fin m, v i • EuclideanSpace.single i (1 : ℝ) := by
  ext k
  simp [EuclideanSpace.single, Pi.single_apply]

/-- Coordinate matrix-vector multiplication representation of `fderiv ℝ f x v` in terms of
`coordJacobianMatrix f x`. -/
theorem fderiv_apply_eq_coordJacobianMatrix_mulVec
    {f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin m)}
    (hf : DifferentiableAt ℝ f x) (v : EuclideanSpace ℝ (Fin m)) (α : Fin n) :
    (fderiv ℝ f x v) α = (coordJacobianMatrix f x *ᵥ v.ofLp) α := by
  have hproj : HasFDerivAt (fun z ↦ f z α)
      ((EuclideanSpace.proj α : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).comp (fderiv ℝ f x)) x :=
    (EuclideanSpace.proj α : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).hasFDerivAt.comp x hf.hasFDerivAt
  rw [show (fderiv ℝ f x v) α = fderiv ℝ (fun z ↦ f z α) x v from hproj.fderiv.symm ▸ rfl]
  conv_lhs => rw [euclideanSpace_eq_sum_single v]
  rw [map_sum]
  simp only [map_smul, smul_eq_mul, Matrix.mulVec, dotProduct, coordJacobianMatrix_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Chain rule for coordinate Jacobian matrices:
`coordJacobianMatrix (g ∘ f) x = coordJacobianMatrix g (f x) * coordJacobianMatrix f x`
whenever `f` is differentiable at `x` and `g` is differentiable at `f x`. -/
theorem coordJacobianMatrix_comp {k : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k)}
    {f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin m)} (hg : DifferentiableAt ℝ g (f x)) (hf : DifferentiableAt ℝ f x) :
    coordJacobianMatrix (g ∘ f) x = coordJacobianMatrix g (f x) * coordJacobianMatrix f x := by
  ext γ i
  rw [coordJacobianMatrix_apply, Matrix.mul_apply]
  have hproj : HasFDerivAt (fun z ↦ g (f z) γ)
      ((EuclideanSpace.proj γ : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ).comp
        (fderiv ℝ (g ∘ f) x)) x :=
    (EuclideanSpace.proj γ : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ).hasFDerivAt.comp x
      (hg.comp x hf).hasFDerivAt
  rw [show fderiv ℝ (fun z ↦ (g ∘ f) z γ) x (EuclideanSpace.single i 1) =
      (fderiv ℝ (g ∘ f) x (EuclideanSpace.single i 1)) γ from hproj.fderiv.symm ▸ rfl]
  rw [fderiv_comp x hg hf, ContinuousLinearMap.comp_apply,
    fderiv_apply_eq_coordJacobianMatrix_mulVec hg]
  simp only [Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [fderiv_apply_eq_coordJacobianMatrix_mulVec hf (EuclideanSpace.single i 1) α]
  simp [Matrix.mulVec, dotProduct, EuclideanSpace.single]

/-- Smoothness (`C^∞`) of the coordinate pullback metric matrix field
`z ↦ pullbackMetricMatrix (coordJacobianMatrix f z) (G_Y (f z))` when `f` and `G_Y` are `C^∞`. -/
theorem contDiff_pullbackMetricMatrix
    {f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    (hf : ContDiff ℝ ∞ f)
    {G_Y : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    (hG_smooth : ∀ α β, ContDiff ℝ ∞ (fun y ↦ G_Y y α β)) (i j : Fin m) :
    ContDiff ℝ ∞ (fun z ↦ pullbackMetricMatrix (coordJacobianMatrix f z) (G_Y (f z)) i j) := by
  simp only [pullbackMetricMatrix_apply, coordJacobianMatrix_apply]
  refine ContDiff.sum fun α _ ↦ ContDiff.sum fun β _ ↦ ?_
  have hJα : ContDiff ℝ ∞ (fun z ↦ fderiv ℝ (fun y ↦ f y α) z (EuclideanSpace.single i 1)) := by
    have hcoord : ContDiff ℝ ((∞ : ℕ∞ω) + 1) (fun y ↦ f y α) :=
      ((EuclideanSpace.proj α : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).contDiff.comp hf).of_le
        (by simp)
    exact (hcoord.fderiv_right (m := (∞ : ℕ∞ω)) (by simp)).clm_apply contDiff_const
  have hJβ : ContDiff ℝ ∞ (fun z ↦ fderiv ℝ (fun y ↦ f y β) z (EuclideanSpace.single j 1)) := by
    have hcoord : ContDiff ℝ ((∞ : ℕ∞ω) + 1) (fun y ↦ f y β) :=
      ((EuclideanSpace.proj β : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).contDiff.comp hf).of_le
        (by simp)
    exact (hcoord.fderiv_right (m := (∞ : ℕ∞ω)) (by simp)).clm_apply contDiff_const
  exact (hJα.mul ((hG_smooth α β).comp hf)).mul hJβ

/-- Pointwise positive definiteness of `pullbackMetricMatrix (coordJacobianMatrix f z) (G_Y (f z))`
when `G_Y` is everywhere positive definite and `mfderiv` of `f` is everywhere injective. -/
theorem posDef_pullbackMetricMatrix_of_mfderiv_injective
    {f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    (hf : ContDiff ℝ ∞ f)
    {G_Y : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    (hG_pos : ∀ y, (G_Y y).PosDef)
    (hinj : ∀ z, Function.Injective
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) f z))
    (z : EuclideanSpace ℝ (Fin m)) :
    (pullbackMetricMatrix (coordJacobianMatrix f z) (G_Y (f z))).PosDef := by
  refine posDef_pullbackMetricMatrix (hG_pos (f z)) ?_
  refine (injective_iff_map_eq_zero (coordJacobianMatrix f z).mulVecLin).2 fun u hu ↦ ?_
  let v : EuclideanSpace ℝ (Fin m) := (WithLp.equiv 2 (Fin m → ℝ)).symm u
  have hv_fderiv : fderiv ℝ f z v = 0 := by
    ext α
    rw [fderiv_apply_eq_coordJacobianMatrix_mulVec (hf.differentiable (by simp) z) v α]
    exact congrFun hu α
  have hv_mfderiv :
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) f z v = 0 := by
    rw [mfderiv_eq_fderiv]
    exact hv_fderiv
  have hv0 : v = 0 := (hinj z) (hv_mfderiv.trans (map_zero _).symm)
  exact funext fun i ↦ congrArg (fun w : EuclideanSpace ℝ (Fin m) ↦ w i) hv0

private lemma sum_sum_comm_right {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (g : α → β → γ → ℝ) :
    (∑ a : α, ∑ b : β, ∑ c : γ, g a b c) = ∑ c : γ, ∑ a : α, ∑ b : β, g a b c := by
  calc
    (∑ a : α, ∑ b : β, ∑ c : γ, g a b c)
      = ∑ b : β, ∑ a : α, ∑ c : γ, g a b c := Finset.sum_comm
    _ = ∑ b : β, ∑ c : γ, ∑ a : α, g a b c :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ c : γ, ∑ b : β, ∑ a : α, g a b c := Finset.sum_comm
    _ = ∑ c : γ, ∑ a : α, ∑ b : β, g a b c :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

/-- Fiber inner product of the pullback Riemannian metric
`(matrixRiemannianMetric G_Y hG_smooth hG_pos).pullback f hf hinj` coincides at every point `x`
with `matrixRiemannianMetric` of `z ↦ pullbackMetricMatrix (coordJacobianMatrix f z) (G_Y (f z))`.
-/
theorem pullback_matrixRiemannianMetric_inner
    {f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    (hf : ContDiff ℝ ∞ f)
    (hinj : ∀ x, Function.Injective
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) f x))
    {G_Y : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    (hG_smooth : ∀ α β, ContDiff ℝ ∞ (fun y ↦ G_Y y α β))
    (hG_pos : ∀ y, (G_Y y).PosDef)
    (h_smooth : ∀ i j, ContDiff ℝ ∞
      (fun z ↦ pullbackMetricMatrix (coordJacobianMatrix f z) (G_Y (f z)) i j) :=
      contDiff_pullbackMetricMatrix hf hG_smooth)
    (h_pos : ∀ z, (pullbackMetricMatrix (coordJacobianMatrix f z) (G_Y (f z))).PosDef :=
      posDef_pullbackMetricMatrix_of_mfderiv_injective hf hG_pos hinj)
    (x : EuclideanSpace ℝ (Fin m))
    (v w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) x) :
    ((matrixRiemannianMetric G_Y hG_smooth hG_pos).pullback f
        (hf.contMDiff.of_le (by simp)) hinj).inner x v w =
      (matrixRiemannianMetric
        (fun z ↦ pullbackMetricMatrix (coordJacobianMatrix f z) (G_Y (f z)))
        h_smooth h_pos).inner x v w := by
  rw [ContMDiffRiemannianMetric.pullback_inner, matrixRiemannianMetric_inner,
    matrixRiemannianMetric_inner]
  let vE : EuclideanSpace ℝ (Fin m) := NormedSpace.fromTangentSpace x v
  let wE : EuclideanSpace ℝ (Fin m) := NormedSpace.fromTangentSpace x w
  have hf_diff : DifferentiableAt ℝ f x := hf.differentiable (by simp) x
  have hmf_v :
      (NormedSpace.fromTangentSpace (f x)
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) f x v)) =
      fderiv ℝ f x vE := by
    rw [mfderiv_eq_fderiv]; rfl
  have hmf_w :
      (NormedSpace.fromTangentSpace (f x)
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) f x w)) =
      fderiv ℝ f x wE := by
    rw [mfderiv_eq_fderiv]; rfl
  rw [hmf_v, hmf_w]
  simp_rw [fderiv_apply_eq_coordJacobianMatrix_mulVec hf_diff vE,
    fderiv_apply_eq_coordJacobianMatrix_mulVec hf_diff wE,
    Matrix.mulVec, dotProduct, pullbackMetricMatrix_apply]
  have hterm : ∀ α β : Fin n,
      G_Y (f x) α β * (∑ i : Fin m, coordJacobianMatrix f x α i * vE.ofLp i) *
        (∑ j : Fin m, coordJacobianMatrix f x β j * wE.ofLp j) =
      ∑ i : Fin m, ∑ j : Fin m,
        coordJacobianMatrix f x α i * G_Y (f x) α β * coordJacobianMatrix f x β j *
          vE.ofLp i * wE.ofLp j := fun α β ↦ by
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  calc
    ∑ α : Fin n, ∑ β : Fin n,
        G_Y (f x) α β * (∑ i : Fin m, coordJacobianMatrix f x α i * vE.ofLp i) *
          (∑ j : Fin m, coordJacobianMatrix f x β j * wE.ofLp j)
      = ∑ α : Fin n, ∑ β : Fin n, ∑ i : Fin m, ∑ j : Fin m,
          coordJacobianMatrix f x α i * G_Y (f x) α β * coordJacobianMatrix f x β j *
            vE.ofLp i * wE.ofLp j :=
          Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ hterm α β
    _ = ∑ i : Fin m, ∑ α : Fin n, ∑ β : Fin n, ∑ j : Fin m,
          coordJacobianMatrix f x α i * G_Y (f x) α β * coordJacobianMatrix f x β j *
            vE.ofLp i * wE.ofLp j :=
          sum_sum_comm_right _
    _ = ∑ i : Fin m, ∑ j : Fin m, ∑ α : Fin n, ∑ β : Fin n,
          coordJacobianMatrix f x α i * G_Y (f x) α β * coordJacobianMatrix f x β j *
            vE.ofLp i * wE.ofLp j :=
          Finset.sum_congr rfl fun i _ ↦ sum_sum_comm_right _
    _ = ∑ i : Fin m, ∑ j : Fin m,
          (∑ α : Fin n, ∑ β : Fin n,
            coordJacobianMatrix f x α i * G_Y (f x) α β * coordJacobianMatrix f x β j) *
            (NormedSpace.fromTangentSpace x v) i * (NormedSpace.fromTangentSpace x w) j := by
          simp_rw [Finset.sum_mul]
          rfl

/-- Equality of the pullback `ContMDiffRiemannianMetric`
`(matrixRiemannianMetric G_Y hG_smooth hG_pos).pullback f hf hinj` and
`matrixRiemannianMetric (fun z ↦ pullbackMetricMatrix (coordJacobianMatrix f z) (G_Y (f z)))`. -/
theorem pullback_matrixRiemannianMetric_eq
    {f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    (hf : ContDiff ℝ ∞ f)
    (hinj : ∀ x, Function.Injective
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) f x))
    {G_Y : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    (hG_smooth : ∀ α β, ContDiff ℝ ∞ (fun y ↦ G_Y y α β))
    (hG_pos : ∀ y, (G_Y y).PosDef)
    (h_smooth : ∀ i j, ContDiff ℝ ∞
      (fun z ↦ pullbackMetricMatrix (coordJacobianMatrix f z) (G_Y (f z)) i j) :=
      contDiff_pullbackMetricMatrix hf hG_smooth)
    (h_pos : ∀ z, (pullbackMetricMatrix (coordJacobianMatrix f z) (G_Y (f z))).PosDef :=
      posDef_pullbackMetricMatrix_of_mfderiv_injective hf hG_pos hinj) :
    (matrixRiemannianMetric G_Y hG_smooth hG_pos).pullback f
        (hf.contMDiff.of_le (by simp)) hinj =
      matrixRiemannianMetric
        (fun z ↦ pullbackMetricMatrix (coordJacobianMatrix f z) (G_Y (f z)))
        h_smooth h_pos := by
  ext x v w
  exact pullback_matrixRiemannianMetric_inner hf hinj hG_smooth hG_pos h_smooth h_pos x v w

/-- Fiberwise Riemannian inner product on `WithMetric` for the pullback of a matrix Riemannian
metric along `f`, expressed via `pullbackMetricMatrix (coordJacobianMatrix f x) (G_Y (f x))`. -/
theorem withMetric_pullback_matrixRiemannianMetric_inner
    {f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    (hf : ContDiff ℝ ∞ f)
    (hinj : ∀ x, Function.Injective
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) f x))
    {G_Y : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    (hG_smooth : ∀ α β, ContDiff ℝ ∞ (fun y ↦ G_Y y α β))
    (hG_pos : ∀ y, (G_Y y).PosDef)
    (p : WithMetric ((matrixRiemannianMetric G_Y hG_smooth hG_pos).pullback f
      (hf.contMDiff.of_le (by simp)) hinj))
    (v w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) p) :
    inner ℝ v w =
      ∑ i : Fin m, ∑ j : Fin m,
        pullbackMetricMatrix (coordJacobianMatrix f p.ofWithMetric) (G_Y (f p.ofWithMetric)) i j *
          (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) p v) i *
          (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) p w) j := by
  rw [WithMetric.inner_def,
    pullback_matrixRiemannianMetric_inner hf hinj hG_smooth hG_pos
      (contDiff_pullbackMetricMatrix hf hG_smooth)
      (posDef_pullbackMetricMatrix_of_mfderiv_injective hf hG_pos hinj),
    matrixRiemannianMetric_inner]
  simp only [WithMetric.mfderiv_ofWithMetric_apply]
  rfl

end ManifoldBridge

/-! ### 4. Concrete `Fin 2` Witnesses and Sharpness Counterexamples -/

section Witnesses

/-- Non-diagonal `2 × 2` symmetric positive-definite metric matrix
`[[2, 1], [1, 2]]` on `ℝ²`. -/
def witnessMetric2 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then 2 else 1

/-- `witnessMetric2` is symmetric and positive definite. -/
theorem posDef_witnessMetric2 : witnessMetric2.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v hv ↦ ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [witnessMetric2]
  · change 0 < v ⬝ᵥ (witnessMetric2 *ᵥ v)
    have hquad : v ⬝ᵥ (witnessMetric2 *ᵥ v) = (v 0 + v 1) ^ 2 + v 0 ^ 2 + v 1 ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, witnessMetric2, Matrix.of_apply, Fin.sum_univ_two]
      norm_num
      ring
    have hne : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
      by_contra! h
      exact hv (funext fun i ↦ by fin_cases i <;> simp [h])
    rw [hquad]
    rcases hne with h0 | h1
    · positivity
    · positivity

/-- Concrete `Fin 2` witness for non-diagonal `G_Y = witnessMetric2` and column immersion
`J = [1; 0]`: `pullbackMetricMatrix J G_Y = [[2]]` is positive definite, the `G_Y`-orthogonal
projection is `[[1, 1/2], [0, 0]]` (distinct from the Euclidean projection `[[1, 0], [0, 0]]`),
and `P * P = P`, `P * J = J`, `G_Y * P = Pᵀ * G_Y`, `Pᵀ * G_Y * (1 - P) = 0`, and
`J *ᵥ (-(Jᵀ * G_Y * J)⁻¹ *ᵥ (Jᵀ *ᵥ g)) = -P *ᵥ (G_Y⁻¹ *ᵥ g)` all hold. -/
theorem witnessProj_fin_two (g_Lbar : Fin 2 → ℝ) :
    let J : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun α _ ↦ if α = 0 then 1 else 0
    let P : Matrix (Fin 2) (Fin 2) ℝ := metricOrthProjMatrix J witnessMetric2
    (pullbackMetricMatrix J witnessMetric2).PosDef ∧
      P = Matrix.of (fun i j ↦ if i = 0 then (if j = 0 then 1 else 1 / 2) else 0) ∧
      P * P = P ∧
      P * J = J ∧
      witnessMetric2 * P = Pᵀ * witnessMetric2 ∧
      Pᵀ * witnessMetric2 * (1 - P) = 0 ∧
      J *ᵥ (- (pullbackMetricMatrix J witnessMetric2)⁻¹ *ᵥ (Jᵀ *ᵥ g_Lbar)) =
        - P *ᵥ (witnessMetric2⁻¹ *ᵥ g_Lbar) := by
  intro J P
  have hJ : Function.Injective J.mulVecLin := by
    refine (injective_iff_map_eq_zero J.mulVecLin).2 fun v hv ↦ ?_
    ext i
    fin_cases i
    have h0 := congrFun hv 0
    simpa [J, Matrix.mulVec, dotProduct] using h0
  have hG_pos : (pullbackMetricMatrix J witnessMetric2).PosDef :=
    posDef_pullbackMetricMatrix posDef_witnessMetric2 hJ
  have hP_eq : P = Matrix.of (fun i j ↦ if i = 0 then (if j = 0 then 1 else 1 / 2) else 0) := by
    have hinv_entry : (pullbackMetricMatrix J witnessMetric2)⁻¹ 0 0 = (2 : ℝ)⁻¹ := by
      have hmul := Matrix.mul_nonsing_inv (pullbackMetricMatrix J witnessMetric2)
        ((Matrix.isUnit_iff_isUnit_det _).1 hG_pos.isUnit)
      have h00 := congrFun (congrFun hmul 0) 0
      have hA00 : pullbackMetricMatrix J witnessMetric2 0 0 = 2 := by
        simp [pullbackMetricMatrix_apply, J, witnessMetric2, Fin.sum_univ_two]
      simp only [Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue,
        Finset.sum_singleton, Matrix.one_apply_eq, hA00] at h00
      linarith
    ext i j
    dsimp only [P]
    rw [metricOrthProjMatrix_def]
    fin_cases i <;> fin_cases j <;>
    · simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.univ_unique, Fin.default_eq_zero,
        Fin.isValue, Finset.sum_singleton, Fin.sum_univ_two]
      rw [hinv_entry]
      simp [J, witnessMetric2]
  exact ⟨hG_pos, hP_eq,
    metricOrthProjMatrix_mul_self posDef_witnessMetric2 hJ,
    metricOrthProjMatrix_mul_right posDef_witnessMetric2 hJ,
    metricOrthProjMatrix_selfAdjoint posDef_witnessMetric2 hJ,
    metricOrthProjMatrix_orth posDef_witnessMetric2 hJ,
    mulVec_neg_inv_pullbackMetricMatrix posDef_witnessMetric2 hJ g_Lbar⟩

/-- Concrete `Fin 2` witness for indefinite symmetric Hessian regularization:
for the indefinite symmetric matrix `H = [[0, 1], [1, 0]]` with Rayleigh lower bound `-1`,
`regHessianMatrix H ε` is positive definite for all `1 < ε`, and `regHessianMatrix H (|-1| + 1)`
equals the positive-definite metric `witnessMetric2`. -/
theorem witnessRegHessian_fin_two {ε : ℝ} (hε : 1 < ε) :
    let H : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 0 else 1
    H.IsSymm ∧
      ¬ H.PosDef ∧
      (regHessianMatrix H ε).PosDef ∧
      regHessianMatrix H (|(-1 : ℝ)| + 1) = witnessMetric2 := by
  intro H
  have hH_symm : H.IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [H]
  have hnot : ¬ H.PosDef := by
    intro hpos
    let v : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else -1
    have hv : v ≠ 0 := fun h0 ↦ by
      have := congrFun h0 0
      simp [v] at this
    have hlt := hpos.dotProduct_mulVec_pos hv
    change 0 < v ⬝ᵥ (H *ᵥ v) at hlt
    simp only [dotProduct, Matrix.mulVec, H, v, Matrix.of_apply, Fin.sum_univ_two] at hlt
    norm_num at hlt
  have hlow : ∀ v : Fin 2 → ℝ, (-1 : ℝ) * (v ⬝ᵥ v) ≤ v ⬝ᵥ (H *ᵥ v) := fun v ↦ by
    simp only [dotProduct, Matrix.mulVec, H, Matrix.of_apply, Fin.sum_univ_two]
    norm_num
    nlinarith [sq_nonneg (v 0 + v 1)]
  have hreg : (regHessianMatrix H ε).PosDef :=
    posDef_regHessianMatrix_of_lower_bound hH_symm hlow (by linarith)
  have heq : regHessianMatrix H (|(-1 : ℝ)| + 1) = witnessMetric2 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [regHessianMatrix_apply, H, witnessMetric2] <;> norm_num
  exact ⟨hH_symm, hnot, hreg, heq⟩

/-- Sharpness counterexample on `Fin 2`: at the threshold `ε = 1 = -(-1)`,
`regHessianMatrix [[0, 1], [1, 0]] 1` fails positive definiteness. -/
theorem not_posDef_regHessian_threshold_fin_two :
    let H : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 0 else 1
    ¬ (regHessianMatrix H 1).PosDef := by
  intro H hpos
  let v : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else -1
  have hv : v ≠ 0 := fun h0 ↦ by
    have := congrFun h0 0
    simp [v] at this
  have hlt := hpos.dotProduct_mulVec_pos hv
  change 0 < v ⬝ᵥ (regHessianMatrix H 1 *ᵥ v) at hlt
  simp only [dotProduct, Matrix.mulVec, regHessianMatrix_apply, H, v, Matrix.of_apply,
    Fin.sum_univ_two] at hlt
  norm_num at hlt

/-- Concrete `Fin 1 → Fin 2` immersion witness: pulling back the constant non-diagonal metric
`witnessMetric2 = [[2, 1], [1, 2]]` along the diagonal embedding `f(t) = (t, t)` produces the
pullback metric matrix `[[6]]` and scales the tangent inner product on `WithMetric` by `6`. -/
theorem witnessImmersionPullback_fin_two :
    let L₀ : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
      { toFun := fun t ↦ (WithLp.equiv 2 (Fin 2 → ℝ)).symm fun _ ↦ t 0
        map_add' := fun x y ↦ by ext i; fin_cases i <;> simp
        map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp }
    let L : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 2) := L₀.toContinuousLinearMap
    let G_Y : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ witnessMetric2
    let hG_smooth : ∀ α β, ContDiff ℝ ∞ (fun y ↦ G_Y y α β) := fun _ _ ↦ contDiff_const
    let hG_pos : ∀ y, (G_Y y).PosDef := fun _ ↦ posDef_witnessMetric2
    let hinj : ∀ x, Function.Injective
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) L x) := by
      intro x u v huv
      rw [mfderiv_eq_fderiv, L.fderiv] at huv
      refine PiLp.ext fun i ↦ ?_
      fin_cases i
      exact congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) huv
    ∀ (x : EuclideanSpace ℝ (Fin 1)) (v w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) x),
      ((matrixRiemannianMetric G_Y hG_smooth hG_pos).pullback L
          ((L.contDiff (n := (∞ : ℕ∞ω))).contMDiff.of_le (by simp)) hinj).inner x v w =
        6 * (NormedSpace.fromTangentSpace x v) 0 * (NormedSpace.fromTangentSpace x w) 0 := by
  intro L₀ L G_Y hG_smooth hG_pos hinj x v w
  rw [pullback_matrixRiemannianMetric_inner (f := ⇑L) L.contDiff hinj hG_smooth hG_pos,
    matrixRiemannianMetric_inner]
  have hJ : ∀ α i, coordJacobianMatrix L x α i = 1 := fun α i ↦ by
    have hL_coord : ∀ β : Fin 2, (fun z : EuclideanSpace ℝ (Fin 1) ↦ L z β) =
        (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) := fun β ↦ by
      ext z
      fin_cases β <;> rfl
    fin_cases i
    rw [coordJacobianMatrix_apply, hL_coord α, ContinuousLinearMap.fderiv]
    simp [EuclideanSpace.single]
  have hpull : pullbackMetricMatrix (coordJacobianMatrix L x) (G_Y (L x)) 0 0 = 6 := by
    simp only [pullbackMetricMatrix_apply, hJ, G_Y, witnessMetric2, Matrix.of_apply,
      Fin.sum_univ_two]
    norm_num
  simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton, hpull]

end Witnesses

end Optimization.NaturalGradient

end

end
