/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import PaperLib.Analysis.PositiveDefinite.StrictPosDef
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Analysis.Bochner.CharFun.PositiveDefinite
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Gaussian Radial Basis Function and Scale-Mixture Kernel Matrices

This file develops finite nodal Gram matrices for anisotropic Gaussian radial basis function
(RBF) kernels, isotropic Gaussian kernels and cross-covariance matrices, and continuous uniform
scale-mixture (multi-Gaussian) kernels on `EuclideanSpace ℝ (Fin d)`.

## Main declarations

* `Matrix.gaussianRbfMatrix`, `Matrix.isSymm_gaussianRbfMatrix`,
  `Matrix.posSemidef_gaussianRbfMatrix`, `Matrix.posDef_gaussianRbfMatrix`: anisotropic Gaussian
  RBF nodal matrix $K_{ij} = \exp(-\tfrac{1}{2}(y_i - y_j)^\top S_w (y_i - y_j))$, symmetry without
  symmetry assumptions on $S_w$, positive semidefiniteness for $S_w \succeq 0$, and positive
  definiteness for $S_w \succ 0$ on pairwise distinct points via centered multivariate Gaussian
  characteristic functions and Bochner's open-support criterion.
* `Matrix.isotropicGaussianMatrix`, `Matrix.isotropicGaussianCrossMatrix`,
  `Matrix.gaussianRbfMatrix_smul_one`, `Matrix.posSemidef_isotropicGaussianMatrix`,
  `Matrix.posDef_isotropicGaussianMatrix`, `Matrix.isotropicGaussianMatrix_eq_cross`: isotropic
  Gaussian Gram and cross-kernel matrices, specialization from $S_w = \sigma_w^2 I_d$, and positive
  definiteness for $\sigma_w \neq 0$ on pairwise distinct points.
* `Matrix.multiGaussianMatrix`, `Matrix.isSymm_multiGaussianMatrix`,
  `Matrix.multiGaussianMatrix_add_const`, `Matrix.continuous_multiGaussianMatrix`,
  `Matrix.posSemidef_multiGaussianMatrix`, `Matrix.posDef_multiGaussianMatrix`: continuous
  uniform scale-mixture kernel matrix on $[a, b)$, translation invariance, continuity in the
  evaluation nodes, positive semidefiniteness for $a \le b$, and positive definiteness for $a < b$
  on pairwise distinct points.
* `Matrix.posDef_gaussianRbfMatrix_finTwo_witness`,
  `Matrix.not_posDef_gaussianRbfMatrix_finTwo_repeated_witness`,
  `Matrix.posDef_isotropicGaussianMatrix_finTwo_witness`,
  `Matrix.not_posDef_isotropicGaussianMatrix_finTwo_repeated_witness`,
  `Matrix.posDef_multiGaussianMatrix_finTwo_witness`,
  `Matrix.not_posDef_multiGaussianMatrix_finTwo_repeated_witness`: non-degenerate positive and
  negative $2 \times 2$ nodal witnesses.

## References

* Dimitrios G. Patsatzis, Alessandro Della Pia, Lucia Russo, Constantinos Siettos, *RANDSMAPs:
  Random-Feature/multi-Scale Neural Decoders with Mass Preservation*, arXiv:2601.14794 (2026)
  (source licensed under CC BY 4.0).
-/

public section

namespace Matrix

open Filter MeasureTheory ProbabilityTheory
open scoped MatrixOrder Topology InnerProductSpace ENNReal

/-! ### Anisotropic Gaussian RBF kernel matrices -/

section Anisotropic

/-- Anisotropic Gaussian radial basis function (RBF) nodal kernel matrix with precision matrix
`Sw : Matrix (Fin d) (Fin d) ℝ` evaluated at points `y : Fin n → EuclideanSpace ℝ (Fin d)`:
entry `(i, j)` is `Real.exp (-(1 / 2 : ℝ) * ((y i - y j).ofLp ⬝ᵥ Sw *ᵥ (y i - y j).ofLp))`. -/
@[expose]
noncomputable def gaussianRbfMatrix {d n : ℕ} (Sw : Matrix (Fin d) (Fin d) ℝ)
    (y : Fin n → EuclideanSpace ℝ (Fin d)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ Real.exp (-(1 / 2 : ℝ) * ((y i - y j).ofLp ⬝ᵥ Sw *ᵥ (y i - y j).ofLp))

/-- Definitional unfolding of `Matrix.gaussianRbfMatrix`. -/
theorem gaussianRbfMatrix_def {d n : ℕ} (Sw : Matrix (Fin d) (Fin d) ℝ)
    (y : Fin n → EuclideanSpace ℝ (Fin d)) :
    gaussianRbfMatrix Sw y =
      Matrix.of fun i j ↦ Real.exp (-(1 / 2 : ℝ) * ((y i - y j).ofLp ⬝ᵥ Sw *ᵥ (y i - y j).ofLp)) :=
  rfl

/-- Entrywise evaluation of `Matrix.gaussianRbfMatrix`. -/
@[simp, grind =]
theorem gaussianRbfMatrix_apply {d n : ℕ} (Sw : Matrix (Fin d) (Fin d) ℝ)
    (y : Fin n → EuclideanSpace ℝ (Fin d)) (i j : Fin n) :
    gaussianRbfMatrix Sw y i j =
      Real.exp (-(1 / 2 : ℝ) * ((y i - y j).ofLp ⬝ᵥ Sw *ᵥ (y i - y j).ofLp)) :=
  rfl

private theorem quadForm_neg_sub {d : ℕ} (Sw : Matrix (Fin d) (Fin d) ℝ)
    (u v : EuclideanSpace ℝ (Fin d)) :
    (v - u).ofLp ⬝ᵥ Sw *ᵥ (v - u).ofLp = (u - v).ofLp ⬝ᵥ Sw *ᵥ (u - v).ofLp := by
  have hsub : (v - u).ofLp = -(u - v).ofLp := by
    rw [← neg_sub u v, WithLp.ofLp_neg]
  rw [hsub, mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg]

/-- The anisotropic Gaussian RBF kernel matrix is symmetric for every matrix `Sw` (without
requiring `Sw.IsSymm`, because `v ↦ v ⬝ᵥ Sw *ᵥ v` is even). -/
theorem isSymm_gaussianRbfMatrix {d n : ℕ} (Sw : Matrix (Fin d) (Fin d) ℝ)
    (y : Fin n → EuclideanSpace ℝ (Fin d)) :
    (gaussianRbfMatrix Sw y).IsSymm := by
  ext i j
  simp only [transpose_apply, gaussianRbfMatrix_apply, quadForm_neg_sub]

/-- The anisotropic Gaussian RBF kernel matrix is Hermitian for every matrix `Sw`. -/
theorem isHermitian_gaussianRbfMatrix {d n : ℕ} (Sw : Matrix (Fin d) (Fin d) ℝ)
    (y : Fin n → EuclideanSpace ℝ (Fin d)) :
    (gaussianRbfMatrix Sw y).IsHermitian := by
  rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
  exact isSymm_gaussianRbfMatrix Sw y

/-- Translating all evaluation nodes by a constant vector leaves `Matrix.gaussianRbfMatrix`
invariant. -/
theorem gaussianRbfMatrix_add_const {d n : ℕ} (Sw : Matrix (Fin d) (Fin d) ℝ)
    (y : Fin n → EuclideanSpace ℝ (Fin d)) (c : EuclideanSpace ℝ (Fin d)) :
    gaussianRbfMatrix Sw (fun i ↦ y i + c) = gaussianRbfMatrix Sw y := by
  ext i j
  simp [add_sub_add_right_eq_sub]

private theorem re_charFun_multivariateGaussian_zero {d : ℕ} {Sw : Matrix (Fin d) (Fin d) ℝ}
    (hSw : Sw.PosSemidef) (v : EuclideanSpace ℝ (Fin d)) :
    (MeasureTheory.charFun (multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) Sw) v).re =
      Real.exp (-(1 / 2 : ℝ) * (v.ofLp ⬝ᵥ Sw *ᵥ v.ofLp)) := by
  rw [charFun_multivariateGaussian hSw v]
  simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub]
  have harg : -(((v.ofLp ⬝ᵥ Sw *ᵥ v.ofLp : ℝ) : ℂ) / 2) =
      ((-(1 / 2 : ℝ) * (v.ofLp ⬝ᵥ Sw *ᵥ v.ofLp) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [harg, ← Complex.ofReal_exp, Complex.ofReal_re]

private theorem isOpenPosMeasure_multivariateGaussian_zero {d : ℕ}
    {Sw : Matrix (Fin d) (Fin d) ℝ} (hSw : Sw.PosDef) :
    (multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) Sw).IsOpenPosMeasure := by
  rw [TauCeti.Probability.multivariateGaussian_eq_withDensity hSw 0]
  refine ⟨fun U hU hUne hzero ↦ ?_⟩
  have hmeas : Measurable (TauCeti.Probability.multivariateGaussianPDF
      (0 : EuclideanSpace ℝ (Fin d)) Sw) :=
    TauCeti.Probability.measurable_multivariateGaussianPDF 0 Sw
  rw [withDensity_apply _ hU.measurableSet, lintegral_eq_zero_iff hmeas] at hzero
  have hvol : volume U ≠ 0 := hU.measure_ne_zero volume hUne
  have hae : ∃ x ∈ U, TauCeti.Probability.multivariateGaussianPDF
      (0 : EuclideanSpace ℝ (Fin d)) Sw x = 0 := by
    by_contra! hall
    have hvol0 : volume U = 0 := by
      calc
        volume U = volume (U ∩ {x | TauCeti.Probability.multivariateGaussianPDF
            (0 : EuclideanSpace ℝ (Fin d)) Sw x ≠ 0}) := by
          congr 1
          ext x
          exact ⟨fun hx ↦ ⟨hx, hall x hx⟩, fun hx ↦ hx.1⟩
        _ = volume.restrict U {x | TauCeti.Probability.multivariateGaussianPDF
            (0 : EuclideanSpace ℝ (Fin d)) Sw x ≠ 0} := by
          rw [Measure.restrict_apply' hU.measurableSet, Set.inter_comm]
        _ = 0 := hzero
    exact hvol hvol0
  rcases hae with ⟨x, _, hx0⟩
  exact (TauCeti.Probability.multivariateGaussianPDF_pos hSw.det_pos 0 x).ne' hx0

/-- If `Sw : Matrix (Fin d) (Fin d) ℝ` is positive semidefinite, then `gaussianRbfMatrix Sw y` is
positive semidefinite for every family of nodes `y : Fin n → EuclideanSpace ℝ (Fin d)`. -/
theorem posSemidef_gaussianRbfMatrix {d n : ℕ} {Sw : Matrix (Fin d) (Fin d) ℝ}
    (hSw : Sw.PosSemidef) (y : Fin n → EuclideanSpace ℝ (Fin d)) :
    (gaussianRbfMatrix Sw y).PosSemidef := by
  let ν := multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) Sw
  have hcf : TauCeti.IsPositiveDefiniteSub (MeasureTheory.charFun ν) :=
    TauCeti.isPositiveDefiniteSub_charFun
  have hre : Matrix.PosSemidef fun a b : EuclideanSpace ℝ (Fin d) ↦
      (MeasureTheory.charFun ν (a - b)).re :=
    Matrix.PosSemidef.re (TauCeti.isPositiveDefiniteSub_iff_posSemidef.mp hcf)
  have hsub :
      (Matrix.of fun i j : Fin n ↦ (MeasureTheory.charFun ν (y i - y j)).re).PosSemidef :=
    hre.submatrix y
  have heq : (Matrix.of fun i j : Fin n ↦ (MeasureTheory.charFun ν (y i - y j)).re) =
      gaussianRbfMatrix Sw y := by
    ext i j
    exact re_charFun_multivariateGaussian_zero hSw (y i - y j)
  exact heq ▸ hsub

/-- If `Sw : Matrix (Fin d) (Fin d) ℝ` is positive definite and
`y : Fin n → EuclideanSpace ℝ (Fin d)` is injective (pairwise distinct nodes), then
`gaussianRbfMatrix Sw y` is positive definite. -/
theorem posDef_gaussianRbfMatrix {d n : ℕ} {Sw : Matrix (Fin d) (Fin d) ℝ}
    (hSw : Sw.PosDef) {y : Fin n → EuclideanSpace ℝ (Fin d)} (hy : Function.Injective y) :
    (gaussianRbfMatrix Sw y).PosDef := by
  let ν := multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) Sw
  have : ν.IsOpenPosMeasure := isOpenPosMeasure_multivariateGaussian_zero hSw
  have hcf : TauCeti.IsStrictlyPositiveDefiniteSub (MeasureTheory.charFun ν) :=
    TauCeti.isStrictlyPositiveDefiniteSub_charFun ν
  have hre : Matrix.IsStrictlyPosDef fun a b : EuclideanSpace ℝ (Fin d) ↦
      (MeasureTheory.charFun ν (a - b)).re :=
    Matrix.IsStrictlyPosDef.re (TauCeti.isStrictlyPositiveDefiniteSub_iff.mp hcf)
  have hsub : (Matrix.of fun i j : Fin n ↦ (MeasureTheory.charFun ν (y i - y j)).re).PosDef :=
    hre.posDef_submatrix hy
  have heq : (Matrix.of fun i j : Fin n ↦ (MeasureTheory.charFun ν (y i - y j)).re) =
      gaussianRbfMatrix Sw y := by
    ext i j
    exact re_charFun_multivariateGaussian_zero hSw.posSemidef (y i - y j)
  exact heq ▸ hsub

end Anisotropic

/-! ### Isotropic Gaussian kernel and cross-kernel matrices -/

section Isotropic

/-- Isotropic Gaussian nodal kernel matrix with scale parameter `σ_w : ℝ` evaluated at points
`y : Fin n → EuclideanSpace ℝ (Fin d)`: entry `(i, j)` is
`Real.exp (-(1 / 2 : ℝ) * σ_w ^ 2 * ‖y i - y j‖ ^ 2)`. -/
@[expose]
noncomputable def isotropicGaussianMatrix {d n : ℕ} (σ_w : ℝ)
    (y : Fin n → EuclideanSpace ℝ (Fin d)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ Real.exp (-(1 / 2 : ℝ) * σ_w ^ 2 * ‖y i - y j‖ ^ 2)

/-- Definitional unfolding of `Matrix.isotropicGaussianMatrix`. -/
theorem isotropicGaussianMatrix_def {d n : ℕ} (σ_w : ℝ)
    (y : Fin n → EuclideanSpace ℝ (Fin d)) :
    isotropicGaussianMatrix σ_w y =
      Matrix.of fun i j ↦ Real.exp (-(1 / 2 : ℝ) * σ_w ^ 2 * ‖y i - y j‖ ^ 2) :=
  rfl

/-- Entrywise evaluation of `Matrix.isotropicGaussianMatrix`. -/
@[simp, grind =]
theorem isotropicGaussianMatrix_apply {d n : ℕ} (σ_w : ℝ)
    (y : Fin n → EuclideanSpace ℝ (Fin d)) (i j : Fin n) :
    isotropicGaussianMatrix σ_w y i j =
      Real.exp (-(1 / 2 : ℝ) * σ_w ^ 2 * ‖y i - y j‖ ^ 2) :=
  rfl

/-- Isotropic Gaussian cross-kernel matrix between target points
`yStar : Fin L → EuclideanSpace ℝ (Fin d)` and training points
`y : Fin n → EuclideanSpace ℝ (Fin d)`: entry `(i, j)` is
`Real.exp (-(1 / 2 : ℝ) * σ_w ^ 2 * ‖yStar i - y j‖ ^ 2)`. -/
@[expose]
noncomputable def isotropicGaussianCrossMatrix {d L n : ℕ} (σ_w : ℝ)
    (yStar : Fin L → EuclideanSpace ℝ (Fin d))
    (y : Fin n → EuclideanSpace ℝ (Fin d)) : Matrix (Fin L) (Fin n) ℝ :=
  Matrix.of fun i j ↦ Real.exp (-(1 / 2 : ℝ) * σ_w ^ 2 * ‖yStar i - y j‖ ^ 2)

/-- Definitional unfolding of `Matrix.isotropicGaussianCrossMatrix`. -/
theorem isotropicGaussianCrossMatrix_def {d L n : ℕ} (σ_w : ℝ)
    (yStar : Fin L → EuclideanSpace ℝ (Fin d))
    (y : Fin n → EuclideanSpace ℝ (Fin d)) :
    isotropicGaussianCrossMatrix σ_w yStar y =
      Matrix.of fun i j ↦ Real.exp (-(1 / 2 : ℝ) * σ_w ^ 2 * ‖yStar i - y j‖ ^ 2) :=
  rfl

/-- Entrywise evaluation of `Matrix.isotropicGaussianCrossMatrix`. -/
@[simp, grind =]
theorem isotropicGaussianCrossMatrix_apply {d L n : ℕ} (σ_w : ℝ)
    (yStar : Fin L → EuclideanSpace ℝ (Fin d))
    (y : Fin n → EuclideanSpace ℝ (Fin d)) (i : Fin L) (j : Fin n) :
    isotropicGaussianCrossMatrix σ_w yStar y i j =
      Real.exp (-(1 / 2 : ℝ) * σ_w ^ 2 * ‖yStar i - y j‖ ^ 2) :=
  rfl

private theorem ofLp_dotProduct_self_eq_norm_sq {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    v.ofLp ⬝ᵥ v.ofLp = ‖v‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, dotProduct]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [RCLike.inner_apply, conj_trivial, mul_comm]

/-- Specializing `Matrix.gaussianRbfMatrix` to `Sw = (σ_w ^ 2) • 1` yields
`Matrix.isotropicGaussianMatrix σ_w y`. -/
theorem gaussianRbfMatrix_smul_one {d n : ℕ} (σ_w : ℝ)
    (y : Fin n → EuclideanSpace ℝ (Fin d)) :
    gaussianRbfMatrix ((σ_w ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)) y =
      isotropicGaussianMatrix σ_w y := by
  ext i j
  simp only [gaussianRbfMatrix_apply, isotropicGaussianMatrix_apply, smul_mulVec, one_mulVec,
    dotProduct_smul, smul_eq_mul, ofLp_dotProduct_self_eq_norm_sq]
  ring_nf

/-- The isotropic Gaussian kernel matrix is symmetric for every `σ_w : ℝ`. -/
theorem isSymm_isotropicGaussianMatrix {d n : ℕ} (σ_w : ℝ)
    (y : Fin n → EuclideanSpace ℝ (Fin d)) :
    (isotropicGaussianMatrix σ_w y).IsSymm := by
  rw [← gaussianRbfMatrix_smul_one]
  exact isSymm_gaussianRbfMatrix _ y

/-- Translating all evaluation nodes by a constant vector leaves `Matrix.isotropicGaussianMatrix`
invariant. -/
theorem isotropicGaussianMatrix_add_const {d n : ℕ} (σ_w : ℝ)
    (y : Fin n → EuclideanSpace ℝ (Fin d)) (c : EuclideanSpace ℝ (Fin d)) :
    isotropicGaussianMatrix σ_w (fun i ↦ y i + c) = isotropicGaussianMatrix σ_w y := by
  ext i j
  simp [add_sub_add_right_eq_sub]

/-- `Matrix.isotropicGaussianMatrix σ_w y` is positive semidefinite for every scale `σ_w : ℝ` and
every family of nodes `y`. -/
theorem posSemidef_isotropicGaussianMatrix {d n : ℕ} (σ_w : ℝ)
    (y : Fin n → EuclideanSpace ℝ (Fin d)) :
    (isotropicGaussianMatrix σ_w y).PosSemidef := by
  rw [← gaussianRbfMatrix_smul_one]
  exact posSemidef_gaussianRbfMatrix (Matrix.PosSemidef.one.smul (sq_nonneg σ_w)) y

/-- If `σ_w ≠ 0` and `y : Fin n → EuclideanSpace ℝ (Fin d)` is injective (pairwise distinct nodes),
then `Matrix.isotropicGaussianMatrix σ_w y` is positive definite. -/
theorem posDef_isotropicGaussianMatrix {d n : ℕ} {σ_w : ℝ} (hσ : σ_w ≠ 0)
    {y : Fin n → EuclideanSpace ℝ (Fin d)} (hy : Function.Injective y) :
    (isotropicGaussianMatrix σ_w y).PosDef := by
  rw [← gaussianRbfMatrix_smul_one]
  exact posDef_gaussianRbfMatrix (Matrix.PosDef.one.smul (sq_pos_of_ne_zero hσ)) hy

/-- The square isotropic Gaussian Gram matrix coincides with the self cross-kernel matrix. -/
theorem isotropicGaussianMatrix_eq_cross {d n : ℕ} (σ_w : ℝ)
    (y : Fin n → EuclideanSpace ℝ (Fin d)) :
    isotropicGaussianMatrix σ_w y = isotropicGaussianCrossMatrix σ_w y y :=
  rfl

end Isotropic

/-! ### Continuous multi-Gaussian scale-mixture kernel matrices -/

section MultiGaussian

/-- Continuous uniform scale-mixture (multi-Gaussian) nodal kernel matrix on `[a, b)` evaluated at
points `y : Fin n → EuclideanSpace ℝ (Fin d)`: entry `(i, j)` is
`(b - a)⁻¹ * ∫ σ in a..b, Real.exp (-(1 / 2 : ℝ) * σ ^ 2 * ‖y i - y j‖ ^ 2)`. -/
@[expose]
noncomputable def multiGaussianMatrix {d n : ℕ} (a b : ℝ)
    (y : Fin n → EuclideanSpace ℝ (Fin d)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    (b - a)⁻¹ * ∫ σ in a..b, Real.exp (-(1 / 2 : ℝ) * σ ^ 2 * ‖y i - y j‖ ^ 2)

/-- Definitional unfolding of `Matrix.multiGaussianMatrix`. -/
theorem multiGaussianMatrix_def {d n : ℕ} (a b : ℝ)
    (y : Fin n → EuclideanSpace ℝ (Fin d)) :
    multiGaussianMatrix a b y =
      Matrix.of fun i j ↦
        (b - a)⁻¹ * ∫ σ in a..b, Real.exp (-(1 / 2 : ℝ) * σ ^ 2 * ‖y i - y j‖ ^ 2) :=
  rfl

/-- Entrywise evaluation of `Matrix.multiGaussianMatrix`. -/
@[simp, grind =]
theorem multiGaussianMatrix_apply {d n : ℕ} (a b : ℝ)
    (y : Fin n → EuclideanSpace ℝ (Fin d)) (i j : Fin n) :
    multiGaussianMatrix a b y i j =
      (b - a)⁻¹ * ∫ σ in a..b, Real.exp (-(1 / 2 : ℝ) * σ ^ 2 * ‖y i - y j‖ ^ 2) :=
  rfl

/-- The continuous multi-Gaussian kernel matrix is symmetric for all `a b : ℝ`. -/
theorem isSymm_multiGaussianMatrix {d n : ℕ} (a b : ℝ)
    (y : Fin n → EuclideanSpace ℝ (Fin d)) :
    (multiGaussianMatrix a b y).IsSymm := by
  ext i j
  simp only [transpose_apply, multiGaussianMatrix_apply, norm_sub_rev]

/-- Translating all evaluation nodes by a constant vector leaves `Matrix.multiGaussianMatrix`
invariant. -/
theorem multiGaussianMatrix_add_const {d n : ℕ} (a b : ℝ)
    (y : Fin n → EuclideanSpace ℝ (Fin d)) (c : EuclideanSpace ℝ (Fin d)) :
    multiGaussianMatrix a b (fun i ↦ y i + c) = multiGaussianMatrix a b y := by
  ext i j
  simp [add_sub_add_right_eq_sub]

/-- For fixed scale endpoints `a b : ℝ`, the nodal multi-Gaussian kernel matrix depends
continuously on the tuple of evaluation points `y : Fin n → EuclideanSpace ℝ (Fin d)`. -/
theorem continuous_multiGaussianMatrix {d n : ℕ} (a b : ℝ) :
    Continuous (multiGaussianMatrix (d := d) (n := n) a b) := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  simp only [multiGaussianMatrix_apply]
  refine continuous_const.mul ?_
  have hcont : Continuous (fun p : (Fin n → EuclideanSpace ℝ (Fin d)) × ℝ ↦
      Real.exp (-(1 / 2 : ℝ) * p.2 ^ 2 * ‖p.1 i - p.1 j‖ ^ 2)) := by
    fun_prop
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcont a b

private theorem intervalIntegrable_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun σ ↦ ∑ i ∈ s, f i σ) volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s hk ih =>
    simp only [Finset.sum_insert hk]
    exact (hf k (Finset.mem_insert_self k s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem intervalIntegral_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ σ in a..b, ∑ i ∈ s, f i σ = ∑ i ∈ s, ∫ σ in a..b, f i σ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s hk ih =>
    have hsum_int := intervalIntegrable_finset_sum s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp only [Finset.sum_insert hk]
    rw [intervalIntegral.integral_add (hf k (Finset.mem_insert_self k s)) hsum_int,
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private theorem multiGaussianMatrix_quadForm_eq_integral {d n : ℕ} (a b : ℝ)
    (y : Fin n → EuclideanSpace ℝ (Fin d)) (x : Fin n → ℝ) :
    x ⬝ᵥ (multiGaussianMatrix a b y *ᵥ x) =
      (b - a)⁻¹ * ∫ σ in a..b, x ⬝ᵥ (isotropicGaussianMatrix σ y *ᵥ x) := by
  have hint : ∀ i j : Fin n, IntervalIntegrable
      (fun σ : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * σ ^ 2 * ‖y i - y j‖ ^ 2)) volume a b := by
    intro i j
    exact Continuous.intervalIntegrable (by fun_prop) a b
  have hmul : ∀ i j : Fin n, IntervalIntegrable
      (fun σ : ℝ ↦ x i * Real.exp (-(1 / 2 : ℝ) * σ ^ 2 * ‖y i - y j‖ ^ 2) * x j) volume a b := by
    intro i j
    exact ((hint i j).const_mul (x i)).mul_const (x j)
  calc
    x ⬝ᵥ (multiGaussianMatrix a b y *ᵥ x)
      = ∑ i : Fin n, x i * ∑ j : Fin n, multiGaussianMatrix a b y i j * x j := rfl
    _ = ∑ i : Fin n, ∑ j : Fin n,
          (b - a)⁻¹ * (x i * (∫ σ in a..b,
            Real.exp (-(1 / 2 : ℝ) * σ ^ 2 * ‖y i - y j‖ ^ 2)) * x j) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [multiGaussianMatrix_apply]
        ring
    _ = (b - a)⁻¹ * ∑ i : Fin n, ∑ j : Fin n,
          ∫ σ in a..b, x i * Real.exp (-(1 / 2 : ℝ) * σ ^ 2 * ‖y i - y j‖ ^ 2) * x j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_mul_const]
    _ = (b - a)⁻¹ * ∑ i : Fin n,
          ∫ σ in a..b, ∑ j : Fin n,
            x i * Real.exp (-(1 / 2 : ℝ) * σ ^ 2 * ‖y i - y j‖ ^ 2) * x j := by
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [intervalIntegral_finset_sum Finset.univ fun j _ ↦ hmul i j]
    _ = (b - a)⁻¹ * ∫ σ in a..b, ∑ i : Fin n, ∑ j : Fin n,
          x i * Real.exp (-(1 / 2 : ℝ) * σ ^ 2 * ‖y i - y j‖ ^ 2) * x j := by
        congr 1
        rw [intervalIntegral_finset_sum Finset.univ fun i _ ↦ ?_]
        have hrow : ∀ i : Fin n, IntervalIntegrable
            (fun σ ↦ ∑ j : Fin n, x i * Real.exp (-(1 / 2 : ℝ) * σ ^ 2 * ‖y i - y j‖ ^ 2) * x j)
            volume a b := fun i ↦ by
          refine Continuous.intervalIntegrable ?_ a b
          fun_prop
        exact hrow i
    _ = (b - a)⁻¹ * ∫ σ in a..b, x ⬝ᵥ (isotropicGaussianMatrix σ y *ᵥ x) := by
        congr 2
        ext σ
        simp only [dotProduct, mulVec, isotropicGaussianMatrix_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        ring

/-- For `a ≤ b`, the continuous multi-Gaussian kernel matrix `multiGaussianMatrix a b y` is
positive semidefinite. -/
theorem posSemidef_multiGaussianMatrix {d n : ℕ} {a b : ℝ} (hab : a ≤ b)
    (y : Fin n → EuclideanSpace ℝ (Fin d)) :
    (multiGaussianMatrix a b y).PosSemidef := by
  have hherm : (multiGaussianMatrix a b y).IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
    exact isSymm_multiGaussianMatrix a b y
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hherm fun x ↦ ?_
  simp only [star_trivial, multiGaussianMatrix_quadForm_eq_integral]
  refine mul_nonneg (inv_nonneg.mpr (sub_nonneg.mpr hab)) ?_
  refine intervalIntegral.integral_nonneg hab fun σ _ ↦ ?_
  simpa using (posSemidef_isotropicGaussianMatrix σ y).dotProduct_mulVec_nonneg x

/-- For `a < b` and an injective family of nodes `y : Fin n → EuclideanSpace ℝ (Fin d)`, the
continuous multi-Gaussian kernel matrix `multiGaussianMatrix a b y` is positive definite. -/
theorem posDef_multiGaussianMatrix {d n : ℕ} {a b : ℝ} (hab : a < b)
    {y : Fin n → EuclideanSpace ℝ (Fin d)} (hy : Function.Injective y) :
    (multiGaussianMatrix a b y).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  have hherm : (multiGaussianMatrix a b y).IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
    exact isSymm_multiGaussianMatrix a b y
  refine ⟨hherm, fun x hx ↦ ?_⟩
  simp only [star_trivial, multiGaussianMatrix_quadForm_eq_integral]
  refine mul_pos (inv_pos.mpr (sub_pos.mpr hab)) ?_
  let g : ℝ → ℝ := fun σ ↦ x ⬝ᵥ (isotropicGaussianMatrix σ y *ᵥ x)
  have hg_cont : Continuous g := by
    dsimp [g, dotProduct, mulVec, isotropicGaussianMatrix]
    fun_prop
  have hg_nonneg : ∀ σ ∈ Set.Ioc a b, 0 ≤ g σ := fun σ _ ↦ by
    simpa [g] using (posSemidef_isotropicGaussianMatrix σ y).dotProduct_mulVec_nonneg x
  have hex : ∃ σ ∈ Set.Icc a b, 0 < g σ := by
    by_cases ha : a = 0
    · refine ⟨b, Set.right_mem_Icc.mpr hab.le, ?_⟩
      have hb : b ≠ 0 := by linarith
      simpa [g] using (posDef_isotropicGaussianMatrix hb hy).dotProduct_mulVec_pos hx
    · refine ⟨a, Set.left_mem_Icc.mpr hab.le, ?_⟩
      simpa [g] using (posDef_isotropicGaussianMatrix ha hy).dotProduct_mulVec_pos hx
  exact intervalIntegral.integral_pos hab hg_cont.continuousOn hg_nonneg hex

end MultiGaussian

/-! ### Non-degenerate `Fin 2` witnesses -/

section Witnesses

private theorem injective_finTwoBasis :
    Function.Injective
      (fun i : Fin 2 ↦ WithLp.toLp 2 fun j : Fin 2 ↦ if i = j then (1 : ℝ) else 0) := by
  intro i j hij
  have hval := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp i) hij
  fin_cases i <;> fin_cases j <;> simp at hval ⊢

private theorem not_posDef_of_constant_nodes {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hconst : ∀ i j : Fin 2, M i j = M 0 0) : ¬ M.PosDef := by
  intro hM
  let x : Fin 2 → ℝ := ![1, -1]
  have hx : x ≠ 0 := by
    intro h0
    have h00 := congrFun h0 0
    simp [x] at h00
  have hpos := hM.dotProduct_mulVec_pos hx
  simp only [dotProduct, mulVec, Fin.sum_univ_two, hconst, star_trivial] at hpos
  have hx0 : x 0 = 1 := rfl
  have hx1 : x 1 = -1 := rfl
  rw [hx0, hx1] at hpos
  linarith

/-- Non-degenerate positive `Fin 2` witness: `gaussianRbfMatrix` with identity precision on the
standard basis vectors of `ℝ²` is positive definite. -/
theorem posDef_gaussianRbfMatrix_finTwo_witness :
    (gaussianRbfMatrix (1 : Matrix (Fin 2) (Fin 2) ℝ)
      (fun i : Fin 2 ↦ WithLp.toLp 2 fun j : Fin 2 ↦ if i = j then (1 : ℝ) else 0)).PosDef :=
  posDef_gaussianRbfMatrix Matrix.PosDef.one injective_finTwoBasis

/-- Non-degenerate negative `Fin 2` witness: `gaussianRbfMatrix` on repeated points in `ℝ²` is not
positive definite. -/
theorem not_posDef_gaussianRbfMatrix_finTwo_repeated_witness :
    ¬ (gaussianRbfMatrix (1 : Matrix (Fin 2) (Fin 2) ℝ)
      (fun _ : Fin 2 ↦ WithLp.toLp 2 ![1, 2])).PosDef :=
  not_posDef_of_constant_nodes fun i j ↦ by simp

/-- Non-degenerate positive `Fin 2` witness: `isotropicGaussianMatrix` with unit scale on the
standard basis vectors of `ℝ²` is positive definite. -/
theorem posDef_isotropicGaussianMatrix_finTwo_witness :
    (isotropicGaussianMatrix (1 : ℝ)
      (fun i : Fin 2 ↦ WithLp.toLp 2 fun j : Fin 2 ↦ if i = j then (1 : ℝ) else 0)).PosDef :=
  posDef_isotropicGaussianMatrix one_ne_zero injective_finTwoBasis

/-- Non-degenerate negative `Fin 2` witness: `isotropicGaussianMatrix` on repeated points in `ℝ²`
is not positive definite. -/
theorem not_posDef_isotropicGaussianMatrix_finTwo_repeated_witness :
    ¬ (isotropicGaussianMatrix (1 : ℝ)
      (fun _ : Fin 2 ↦ WithLp.toLp 2 ![1, 2])).PosDef :=
  not_posDef_of_constant_nodes fun i j ↦ by simp

/-- Non-degenerate positive `Fin 2` witness: `multiGaussianMatrix` on `[0, 1)` evaluated at the
standard basis vectors of `ℝ²` is positive definite. -/
theorem posDef_multiGaussianMatrix_finTwo_witness :
    (multiGaussianMatrix (0 : ℝ) 1
      (fun i : Fin 2 ↦ WithLp.toLp 2 fun j : Fin 2 ↦ if i = j then (1 : ℝ) else 0)).PosDef :=
  posDef_multiGaussianMatrix zero_lt_one injective_finTwoBasis

/-- Non-degenerate negative `Fin 2` witness: `multiGaussianMatrix` on `[0, 1)` evaluated at
repeated points in `ℝ²` is not positive definite. -/
theorem not_posDef_multiGaussianMatrix_finTwo_repeated_witness :
    ¬ (multiGaussianMatrix (0 : ℝ) 1
      (fun _ : Fin 2 ↦ WithLp.toLp 2 ![1, 2])).PosDef :=
  not_posDef_of_constant_nodes fun i j ↦ by simp

end Witnesses

end Matrix
