/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Fourier.RandomFourier
public import PaperLib.Analysis.PositiveDefinite.GaussianRbfMatrix
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Independence.Basic

import PaperLib.Probability.Concentration.MatrixBernstein.Expectation
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Topology.Instances.Matrix

/-!
# Random Fourier Feature Kernels and Hierarchical Multi-Scale Spectral Measures

This module develops normalized cosine random Fourier feature (RFF) empirical Gram and
cross-kernel matrices on `EuclideanSpace ℝ (Fin d)` built on the canonical phase-shifted cosine
RFF carrier (`ProbabilityTheory.rffCosFeatureMap`, `ProbabilityTheory.rffCosKernel`, and
`ProbabilityTheory.cosKernelOfMeasure`) in `PaperLib.Analysis.Fourier.RandomFourier`, together
with Bochner unbiasedness for anisotropic, isotropic, and continuous uniform scale-mixture
Gaussian RBF kernel matrices, Tropp Matrix Bernstein spectral-norm concentration bounds, and
hierarchical multi-scale Gaussian spectral densities and probability measures. All results are
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Matrix.cosRffFeature`, `Matrix.cosRffFeatureMatrix`, `Matrix.cosRffCrossKernelMatrix`,
  `Matrix.cosRffKernelMatrix`, `Matrix.cosRffCrossKernelMatrix_apply_eq_rffCosKernel`,
  `Matrix.cosRffKernelMatrix_apply_eq_rffCosKernel`, `Matrix.isSymm_cosRffKernelMatrix`,
  `Matrix.posSemidef_cosRffKernelMatrix`: normalized cosine random Fourier features
  $\phi(y; (w, b)) = \sqrt{2/P}\cos(\langle w, y\rangle + b)$, empirical feature matrices, cross
  and Gram kernel matrices factored onto `ProbabilityTheory.rffCosFeatureMap` and
  `ProbabilityTheory.rffCosKernel`, symmetry, and positive semidefiniteness.
* `Matrix.integrable_cosRffCrossKernelMatrix`,
  `Matrix.integral_cosRffKernelMatrix_eq_gaussianRbf_apply`,
  `Matrix.integral_cosRffKernelMatrix_eq_gaussianRbf`,
  `Matrix.integral_cosRffKernelMatrix_eq_isotropic`,
  `Matrix.integral_cosRffCrossKernelMatrix_eq_isotropic`: Bochner unbiasedness of cosine RFF
  Gram and cross-kernel matrices under centered multivariate Gaussian frequency draws and
  uniform phase draws on $[0, 2\pi)$.
* `Matrix.integral_l2_opNorm_cosRffKernelMatrix_sub_gaussianRbf_le`,
  `Matrix.integral_l2_opNorm_cosRffKernelMatrix_sub_isotropic_le`,
  `Matrix.tendsto_integral_l2_opNorm_cosRffKernelMatrix_sub_gaussianRbf`,
  `Matrix.tendsto_integral_l2_opNorm_cosRffKernelMatrix_sub_isotropic`: non-asymptotic Matrix
  Bernstein expected operator-norm concentration bounds and asymptotic convergence to $0$ as
  $P \to \infty$.
* `Matrix.multiScaleGaussianPDF`, `Matrix.multiScaleGaussianPDF_nonneg`,
  `Matrix.continuous_multiScaleGaussianPDF`, `Matrix.multiScaleGaussianMeasure`,
  `Matrix.isProbabilityMeasure_multiScaleGaussianMeasure`,
  `Matrix.multiScaleGaussianMeasure_eq_withDensity`, `Matrix.integral_multiScaleGaussianPDF_eq_one`,
  `Matrix.integral_cosRffKernelMatrix_multiScale_eq_apply`,
  `Matrix.integral_cosRffKernelMatrix_multiScale_eq`,
  `Matrix.integral_cos_mul_multiScaleGaussianPDF`: hierarchical uniform-scale Gaussian mixture
  measure, explicit radial Lebesgue density, normalization, and Bochner representation of
  `Matrix.multiGaussianMatrix`.
* `Matrix.multiScaleCosRffKernelMatrix`, `Matrix.multiScaleExpectedGaussianMatrix`,
  `Matrix.integral_multiScaleCosRffKernelMatrix_eq`,
  `Matrix.integral_l2_opNorm_multiScaleCosRff_sub_le`: stratified multi-scale RFF Gram matrix,
  finite-scale expected Gaussian mixture matrix, unbiasedness, and Matrix Bernstein operator-norm
  concentration bound.
* `Matrix.exists_cosRffKernelMatrix_ne_isotropic_finTwo`: two-node non-degeneracy witness.

## References

* A. Rahimi and B. Recht, *Random Features for Large-Scale Kernel Machines*, Advances in Neural
  Information Processing Systems **20** (2007), 1177–1184.
* J. A. Tropp, *An Introduction to Matrix Concentration Inequalities*, Found. Trends Mach. Learn.
  **8** (2015), 1–230 (`doi:10.1561/2200000048`).
* F. Liu, X. Huang, Y. Chen, and J. A. K. Suykens, *Random Features for Kernel Approximation: A
  Survey on Algorithms, Theory, and Beyond*, IEEE Trans. Pattern Anal. Mach. Intell. **44** (2022),
  7128–7148 (`doi:10.1109/tpami.2021.3097011`).
* S. Mei and A. Montanari, *The Generalization Error of Random Features Regression: Precise
  Asymptotics and the Double Descent Curve*, Comm. Pure Appl. Math. **75** (2022), 667–766
  (`doi:10.1002/cpa.22008`).
* Dimitrios G. Patsatzis, Alessandro Della Pia, Lucia Russo, Constantinos Siettos, *RANDSMAPs:
  Random-Feature/multi-Scale Neural Decoders with Mass Preservation*, arXiv:2601.14794 (2026)
  (source licensed under CC BY 4.0).
-/

public section

namespace Matrix

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace Matrix Matrix.Norms.L2Operator MatrixOrder Topology

/-! ### 1. Cosine Random Fourier Features and Empirical Kernel Matrices -/

section CosineRffKernels

/-- Normalized cosine random Fourier feature `√(2 / P) * cos (⟪w, y⟫ + b)`. -/
@[expose]
noncomputable def cosRffFeature {d : ℕ} (P : ℕ) (w : EuclideanSpace ℝ (Fin d)) (b : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.sqrt (2 / (P : ℝ)) * Real.cos (⟪w, y⟫_ℝ + b)

/-- Definitional formula for `Matrix.cosRffFeature`. -/
theorem cosRffFeature_def {d : ℕ} (P : ℕ) (w : EuclideanSpace ℝ (Fin d)) (b : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) :
    cosRffFeature P w b y = Real.sqrt (2 / (P : ℝ)) * Real.cos (⟪w, y⟫_ℝ + b) :=
  rfl

/-- Random Fourier feature matrix whose `i`-th row is the canonical phase-shifted cosine feature
vector `ProbabilityTheory.rffCosFeatureMap w b (y i)`, with `(i, k)` entry
`cosRffFeature P (w k) (b k) (y i)`. -/
@[expose]
noncomputable def cosRffFeatureMatrix {d n P : ℕ} (w : Fin P → EuclideanSpace ℝ (Fin d))
    (b : Fin P → ℝ) (y : Fin n → EuclideanSpace ℝ (Fin d)) : Matrix (Fin n) (Fin P) ℝ :=
  Matrix.of fun i k ↦ ProbabilityTheory.rffCosFeatureMap w b (y i) k

/-- Definitional formula for `Matrix.cosRffFeatureMatrix`. -/
theorem cosRffFeatureMatrix_def {d n P : ℕ} (w : Fin P → EuclideanSpace ℝ (Fin d))
    (b : Fin P → ℝ) (y : Fin n → EuclideanSpace ℝ (Fin d)) :
    cosRffFeatureMatrix w b y = Matrix.of fun i k ↦ cosRffFeature P (w k) (b k) (y i) :=
  rfl

/-- Entrywise evaluation of `Matrix.cosRffFeatureMatrix`. -/
@[simp, grind =]
theorem cosRffFeatureMatrix_apply {d n P : ℕ} (w : Fin P → EuclideanSpace ℝ (Fin d))
    (b : Fin P → ℝ) (y : Fin n → EuclideanSpace ℝ (Fin d)) (i : Fin n) (k : Fin P) :
    cosRffFeatureMatrix w b y i k = cosRffFeature P (w k) (b k) (y i) :=
  rfl

/-- Empirical cosine RFF cross-kernel matrix `Φ(yStar) * Φ(y)ᵀ`. -/
@[expose]
noncomputable def cosRffCrossKernelMatrix {d n L : ℕ} (P : ℕ)
    (w : Fin P → EuclideanSpace ℝ (Fin d)) (b : Fin P → ℝ)
    (yStar : Fin L → EuclideanSpace ℝ (Fin d))
    (y : Fin n → EuclideanSpace ℝ (Fin d)) : Matrix (Fin L) (Fin n) ℝ :=
  cosRffFeatureMatrix w b yStar * (cosRffFeatureMatrix w b y)ᵀ

/-- Definitional formula for `Matrix.cosRffCrossKernelMatrix`. -/
theorem cosRffCrossKernelMatrix_def {d n L : ℕ} (P : ℕ)
    (w : Fin P → EuclideanSpace ℝ (Fin d)) (b : Fin P → ℝ)
    (yStar : Fin L → EuclideanSpace ℝ (Fin d))
    (y : Fin n → EuclideanSpace ℝ (Fin d)) :
    cosRffCrossKernelMatrix P w b yStar y =
      cosRffFeatureMatrix w b yStar * (cosRffFeatureMatrix w b y)ᵀ :=
  rfl

/-- Entrywise identification of `Matrix.cosRffCrossKernelMatrix` with the canonical phase-shifted
cosine RFF kernel `ProbabilityTheory.rffCosKernel`. -/
theorem cosRffCrossKernelMatrix_apply_eq_rffCosKernel {d n L : ℕ} (P : ℕ)
    (w : Fin P → EuclideanSpace ℝ (Fin d)) (b : Fin P → ℝ)
    (yStar : Fin L → EuclideanSpace ℝ (Fin d))
    (y : Fin n → EuclideanSpace ℝ (Fin d)) (i : Fin L) (j : Fin n) :
    cosRffCrossKernelMatrix P w b yStar y i j =
      ProbabilityTheory.rffCosKernel w b (yStar i) (y j) := by
  rw [cosRffCrossKernelMatrix_def, Matrix.mul_apply, ProbabilityTheory.rffCosKernel,
    PiLp.inner_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Matrix.transpose_apply, cosRffFeatureMatrix, Matrix.of_apply,
    RCLike.inner_apply, conj_trivial]
  exact mul_comm _ _

/-- Entrywise sum expansion of `Matrix.cosRffCrossKernelMatrix`. -/
theorem cosRffCrossKernelMatrix_apply {d n L : ℕ} (P : ℕ)
    (w : Fin P → EuclideanSpace ℝ (Fin d)) (b : Fin P → ℝ)
    (yStar : Fin L → EuclideanSpace ℝ (Fin d))
    (y : Fin n → EuclideanSpace ℝ (Fin d)) (i : Fin L) (j : Fin n) :
    cosRffCrossKernelMatrix P w b yStar y i j =
      (P : ℝ)⁻¹ * ∑ k : Fin P,
        2 * Real.cos (⟪w k, yStar i⟫_ℝ + b k) * Real.cos (⟪w k, y j⟫_ℝ + b k) := by
  rw [cosRffCrossKernelMatrix_apply_eq_rffCosKernel, ProbabilityTheory.rffCosKernel_def,
    div_eq_mul_inv, mul_comm (2 : ℝ) (P : ℝ)⁻¹, mul_assoc, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Empirical cosine RFF Gram kernel matrix `Φ(y) * Φ(y)ᵀ`. -/
@[expose]
noncomputable def cosRffKernelMatrix {d n : ℕ} (P : ℕ)
    (w : Fin P → EuclideanSpace ℝ (Fin d)) (b : Fin P → ℝ)
    (y : Fin n → EuclideanSpace ℝ (Fin d)) : Matrix (Fin n) (Fin n) ℝ :=
  cosRffFeatureMatrix w b y * (cosRffFeatureMatrix w b y)ᵀ

/-- Definitional formula for `Matrix.cosRffKernelMatrix`. -/
theorem cosRffKernelMatrix_def {d n : ℕ} (P : ℕ)
    (w : Fin P → EuclideanSpace ℝ (Fin d)) (b : Fin P → ℝ)
    (y : Fin n → EuclideanSpace ℝ (Fin d)) :
    cosRffKernelMatrix P w b y = cosRffFeatureMatrix w b y * (cosRffFeatureMatrix w b y)ᵀ :=
  rfl

/-- Entrywise identification of `Matrix.cosRffKernelMatrix` with the canonical phase-shifted
cosine RFF kernel `ProbabilityTheory.rffCosKernel`. -/
theorem cosRffKernelMatrix_apply_eq_rffCosKernel {d n : ℕ} (P : ℕ)
    (w : Fin P → EuclideanSpace ℝ (Fin d)) (b : Fin P → ℝ)
    (y : Fin n → EuclideanSpace ℝ (Fin d)) (i j : Fin n) :
    cosRffKernelMatrix P w b y i j = ProbabilityTheory.rffCosKernel w b (y i) (y j) :=
  cosRffCrossKernelMatrix_apply_eq_rffCosKernel P w b y y i j

/-- Entrywise sum expansion of `Matrix.cosRffKernelMatrix`. -/
theorem cosRffKernelMatrix_apply {d n : ℕ} (P : ℕ)
    (w : Fin P → EuclideanSpace ℝ (Fin d)) (b : Fin P → ℝ)
    (y : Fin n → EuclideanSpace ℝ (Fin d)) (i j : Fin n) :
    cosRffKernelMatrix P w b y i j =
      (P : ℝ)⁻¹ * ∑ k : Fin P,
        2 * Real.cos (⟪w k, y i⟫_ℝ + b k) * Real.cos (⟪w k, y j⟫_ℝ + b k) :=
  cosRffCrossKernelMatrix_apply P w b y y i j

/-- Every empirical cosine RFF Gram matrix is symmetric. -/
theorem isSymm_cosRffKernelMatrix {d n : ℕ} (P : ℕ)
    (w : Fin P → EuclideanSpace ℝ (Fin d)) (b : Fin P → ℝ)
    (y : Fin n → EuclideanSpace ℝ (Fin d)) :
    (cosRffKernelMatrix P w b y).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, cosRffKernelMatrix_apply_eq_rffCosKernel]
  exact ProbabilityTheory.rffCosKernel_symm w b (y j) (y i)

/-- Every empirical cosine RFF Gram matrix is positive semidefinite. -/
theorem posSemidef_cosRffKernelMatrix {d n : ℕ} (P : ℕ)
    (w : Fin P → EuclideanSpace ℝ (Fin d)) (b : Fin P → ℝ)
    (y : Fin n → EuclideanSpace ℝ (Fin d)) :
    (cosRffKernelMatrix P w b y).PosSemidef := by
  rw [cosRffKernelMatrix_def, ← conjTranspose_eq_transpose_of_trivial]
  exact posSemidef_self_mul_conjTranspose _

end CosineRffKernels

/-! ### 2. Bochner Unbiasedness and Tropp Matrix Bernstein Bounds -/

section BochnerAndBernstein

private lemma integral_cos_inner_multivariateGaussian {d : ℕ}
    {Sw : Matrix (Fin d) (Fin d) ℝ} (hSw : Sw.PosSemidef) (δ : EuclideanSpace ℝ (Fin d)) :
    ∫ w : EuclideanSpace ℝ (Fin d), Real.cos ⟪w, δ⟫_ℝ ∂multivariateGaussian 0 Sw =
      Real.exp (-(1 / 2 : ℝ) * (δ ⬝ᵥ Sw *ᵥ δ)) := by
  rw [MeasureTheory.integral_cos_inner_eq_re_charFun, charFun_multivariateGaussian hSw δ,
    inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub,
    show (-(↑(δ ⬝ᵥ Sw *ᵥ δ) / 2) : ℂ) = ((-(1 / 2 : ℝ) * (δ ⬝ᵥ Sw *ᵥ δ) : ℝ) : ℂ) by
      push_cast; ring,
    Complex.exp_ofReal_re]

private lemma continuous_rff_atom_fn {d : ℕ} (a b : EuclideanSpace ℝ (Fin d)) :
    Continuous (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
      2 * Real.cos (⟪p.1, a⟫_ℝ + p.2) * Real.cos (⟪p.1, b⟫_ℝ + p.2)) :=
  (continuous_const.mul (Real.continuous_cos.comp
    ((continuous_fst.inner continuous_const).add continuous_snd))).mul
    (Real.continuous_cos.comp ((continuous_fst.inner continuous_const).add continuous_snd))

private lemma norm_rff_atom_fn_le {d : ℕ} (a b p1 : EuclideanSpace ℝ (Fin d)) (p2 : ℝ) :
    ‖2 * Real.cos (⟪p1, a⟫_ℝ + p2) * Real.cos (⟪p1, b⟫_ℝ + p2)‖ ≤ 2 := by
  rw [Real.norm_eq_abs, mul_assoc, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  nlinarith [Real.abs_cos_le_one (⟪p1, a⟫_ℝ + p2), Real.abs_cos_le_one (⟪p1, b⟫_ℝ + p2),
    abs_nonneg (Real.cos (⟪p1, a⟫_ℝ + p2)), abs_nonneg (Real.cos (⟪p1, b⟫_ℝ + p2)),
    abs_mul (Real.cos (⟪p1, a⟫_ℝ + p2)) (Real.cos (⟪p1, b⟫_ℝ + p2))]

private lemma integral_rff_atom_prod {d : ℕ} (νw : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure νw] (a b : EuclideanSpace ℝ (Fin d)) :
    ∫ p : EuclideanSpace ℝ (Fin d) × ℝ,
        2 * Real.cos (⟪p.1, a⟫_ℝ + p.2) * Real.cos (⟪p.1, b⟫_ℝ + p.2)
        ∂(νw.prod (TauCeti.Probability.uniformMeasure 0 (2 * Real.pi))) =
      ∫ w : EuclideanSpace ℝ (Fin d), Real.cos ⟪w, a - b⟫_ℝ ∂νw := by
  have hprob : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure 0 (2 * Real.pi)) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by positivity)
  have h := ProbabilityTheory.integral_rffCosKernel_eq_cosKernelOfMeasure (D := 1)
    Nat.one_pos νw (W := fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ fun _ ↦ p.1)
    (b := fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ fun _ ↦ p.2)
    (fun _ ↦ ⟨aemeasurable_id, Measure.map_id⟩) a b
  simpa [ProbabilityTheory.rffCosKernel_def, ProbabilityTheory.cosKernelOfMeasure_def,
    mul_assoc] using h

private lemma l2_opNorm_le_sqrt_sum_sq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    ‖A‖ ≤ Real.sqrt (∑ i : Fin m, ∑ j : Fin n, A i j ^ 2) := by
  refine (Matrix.l2_opNorm_le_frobenius_norm A).trans_eq ?_
  rw [Matrix.frobenius_norm_def, Real.sqrt_eq_rpow]
  simp [Real.norm_eq_abs, sq_abs]

private noncomputable def matrix_evalCLM (m n : ℕ) (i : Fin m) (j : Fin n) :
    Matrix (Fin m) (Fin n) ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ M i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

private noncomputable def rffCrossAtom {d L n : ℕ} (yStar : Fin L → EuclideanSpace ℝ (Fin d))
    (y : Fin n → EuclideanSpace ℝ (Fin d)) (p : EuclideanSpace ℝ (Fin d) × ℝ) :
    Matrix (Fin L) (Fin n) ℝ :=
  Matrix.of fun i j ↦ 2 * Real.cos (⟪p.1, yStar i⟫_ℝ + p.2) * Real.cos (⟪p.1, y j⟫_ℝ + p.2)

private lemma continuous_rffCrossAtom {d L n : ℕ}
    (yStar : Fin L → EuclideanSpace ℝ (Fin d)) (y : Fin n → EuclideanSpace ℝ (Fin d)) :
    Continuous (rffCrossAtom yStar y) :=
  continuous_matrix fun i j ↦ continuous_rff_atom_fn (yStar i) (y j)

private lemma norm_rffCrossAtom_le {d L n : ℕ} (yStar : Fin L → EuclideanSpace ℝ (Fin d))
    (y : Fin n → EuclideanSpace ℝ (Fin d)) (p : EuclideanSpace ℝ (Fin d) × ℝ) :
    ‖rffCrossAtom yStar y p‖ ≤ 2 * Real.sqrt ((L : ℝ) * (n : ℝ)) := by
  refine (l2_opNorm_le_sqrt_sum_sq _).trans ?_
  have hsum : ∑ i : Fin L, ∑ j : Fin n, (rffCrossAtom yStar y p i j) ^ 2 ≤
      4 * ((L : ℝ) * (n : ℝ)) := by
    calc ∑ i : Fin L, ∑ j : Fin n, (rffCrossAtom yStar y p i j) ^ 2
        ≤ ∑ _i : Fin L, ∑ _j : Fin n, (4 : ℝ) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
            have h := norm_rff_atom_fn_le (yStar i) (y j) p.1 p.2
            rw [Real.norm_eq_abs] at h
            change (2 * Real.cos (⟪p.1, yStar i⟫_ℝ + p.2) * Real.cos (⟪p.1, y j⟫_ℝ + p.2)) ^ 2 ≤ 4
            rw [← sq_abs]
            nlinarith [abs_nonneg (2 * Real.cos (⟪p.1, yStar i⟫_ℝ + p.2) *
              Real.cos (⟪p.1, y j⟫_ℝ + p.2))]
      _ = 4 * ((L : ℝ) * (n : ℝ)) := by simp; ring
  calc Real.sqrt (∑ i : Fin L, ∑ j : Fin n, (rffCrossAtom yStar y p i j) ^ 2)
      ≤ Real.sqrt (4 * ((L : ℝ) * (n : ℝ))) := Real.sqrt_le_sqrt hsum
    _ = 2 * Real.sqrt ((L : ℝ) * (n : ℝ)) := by
          rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
            rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; norm_num]

private lemma ofLp_dotProduct_self {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) :
    u.ofLp ⬝ᵥ u.ofLp = ‖u‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]

/-- Bochner integrability of `cosRffCrossKernelMatrix` under any probability measure for which
all feature pairs `(w ω k, b ω k)` are almost everywhere measurable. -/
theorem integrable_cosRffCrossKernelMatrix {d n L P : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {w : Ω → Fin P → EuclideanSpace ℝ (Fin d)} {b : Ω → Fin P → ℝ}
    (hw_meas : ∀ k, AEMeasurable (fun ω ↦ (w ω k, b ω k)) μ)
    (yStar : Fin L → EuclideanSpace ℝ (Fin d)) (y : Fin n → EuclideanSpace ℝ (Fin d)) :
    Integrable (fun ω ↦ cosRffCrossKernelMatrix P (w ω) (b ω) yStar y) μ := by
  have heq : (fun ω ↦ cosRffCrossKernelMatrix P (w ω) (b ω) yStar y) =
      fun ω ↦ (P : ℝ)⁻¹ • ∑ k : Fin P, rffCrossAtom yStar y (w ω k, b ω k) := by
    ext ω i j
    simp only [cosRffCrossKernelMatrix_apply, rffCrossAtom, Matrix.smul_apply, Matrix.sum_apply,
      Matrix.of_apply, smul_eq_mul]
  rw [heq]
  exact (integrable_finsetSum Finset.univ fun k _ ↦
    Integrable.of_bound ((continuous_rffCrossAtom yStar y).measurable.comp_aemeasurable
      (hw_meas k)).aestronglyMeasurable (2 * Real.sqrt ((L : ℝ) * (n : ℝ)))
      (ae_of_all _ fun ω ↦ norm_rffCrossAtom_le yStar y (w ω k, b ω k))).smul (P : ℝ)⁻¹

/-- Entrywise Bochner unbiasedness: for `0 < P`, `Sw.PosSemidef`, and feature draws `(w ω k, b ω k)`
with marginal law `N(0, Sw) × U[0, 2π)`, the expected `(i, j)` entry of `cosRffKernelMatrix` equals
`gaussianRbfMatrix Sw y i j`. -/
theorem integral_cosRffKernelMatrix_eq_gaussianRbf_apply {d n P : ℕ} (hP : 0 < P)
    {Sw : Matrix (Fin d) (Fin d) ℝ} (hSw : Sw.PosSemidef)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {w : Ω → Fin P → EuclideanSpace ℝ (Fin d)} {b : Ω → Fin P → ℝ}
    (h_law : ∀ k : Fin P, HasLaw (fun ω ↦ (w ω k, b ω k))
      ((multivariateGaussian 0 Sw).prod
        (TauCeti.Probability.uniformMeasure 0 (2 * Real.pi))) μ)
    (y : Fin n → EuclideanSpace ℝ (Fin d)) (i j : Fin n) :
    ∫ ω, cosRffKernelMatrix P (w ω) (b ω) y i j ∂μ = gaussianRbfMatrix Sw y i j := by
  simp_rw [cosRffKernelMatrix_apply_eq_rffCosKernel]
  rw [ProbabilityTheory.integral_rffCosKernel_eq_cosKernelOfMeasure hP
      (multivariateGaussian 0 Sw) h_law (y i) (y j),
    ProbabilityTheory.cosKernelOfMeasure_def, integral_cos_inner_multivariateGaussian hSw]
  simp only [gaussianRbfMatrix_apply, WithLp.ofLp_sub]

/-- Matrix-valued Bochner unbiasedness: for `0 < P`, `Sw.PosSemidef`, and feature draws
`(w ω k, b ω k)` with marginal law `N(0, Sw) × U[0, 2π)`,
`∫ ω, cosRffKernelMatrix P (w ω) (b ω) y ∂μ = gaussianRbfMatrix Sw y`. -/
theorem integral_cosRffKernelMatrix_eq_gaussianRbf {d n P : ℕ} (hP : 0 < P)
    {Sw : Matrix (Fin d) (Fin d) ℝ} (hSw : Sw.PosSemidef)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {w : Ω → Fin P → EuclideanSpace ℝ (Fin d)} {b : Ω → Fin P → ℝ}
    (h_law : ∀ k : Fin P, HasLaw (fun ω ↦ (w ω k, b ω k))
      ((multivariateGaussian 0 Sw).prod
        (TauCeti.Probability.uniformMeasure 0 (2 * Real.pi))) μ)
    (y : Fin n → EuclideanSpace ℝ (Fin d)) :
    ∫ ω, cosRffKernelMatrix P (w ω) (b ω) y ∂μ = gaussianRbfMatrix Sw y := by
  have hint : Integrable (fun ω ↦ cosRffKernelMatrix P (w ω) (b ω) y) μ :=
    integrable_cosRffCrossKernelMatrix (fun k ↦ (h_law k).aemeasurable) y y
  ext i j
  change matrix_evalCLM n n i j (∫ ω, cosRffKernelMatrix P (w ω) (b ω) y ∂μ) = _
  rw [← (matrix_evalCLM n n i j).integral_comp_comm hint]
  exact integral_cosRffKernelMatrix_eq_gaussianRbf_apply hP hSw h_law y i j

/-- Isotropic Bochner unbiasedness for Gram matrices: for `0 < P` and feature draws with marginal
law `N(0, σ_w^2 • 1) × U[0, 2π)`, `∫ ω, cosRffKernelMatrix P (w ω) (b ω) y ∂μ` equals
`isotropicGaussianMatrix σ_w y`. -/
theorem integral_cosRffKernelMatrix_eq_isotropic {d n P : ℕ} (hP : 0 < P) (σ_w : ℝ)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {w : Ω → Fin P → EuclideanSpace ℝ (Fin d)} {b : Ω → Fin P → ℝ}
    (h_law : ∀ k : Fin P, HasLaw (fun ω ↦ (w ω k, b ω k))
      ((multivariateGaussian 0 (σ_w ^ 2 • 1)).prod
        (TauCeti.Probability.uniformMeasure 0 (2 * Real.pi))) μ)
    (y : Fin n → EuclideanSpace ℝ (Fin d)) :
    ∫ ω, cosRffKernelMatrix P (w ω) (b ω) y ∂μ = isotropicGaussianMatrix σ_w y := by
  rw [integral_cosRffKernelMatrix_eq_gaussianRbf hP (PosDef.one.posSemidef.smul (sq_nonneg σ_w))
    h_law y, gaussianRbfMatrix_smul_one]

/-- Isotropic Bochner unbiasedness for cross-kernel matrices: for `0 < P` and feature draws with
marginal law `N(0, σ_w^2 • 1) × U[0, 2π)`, `∫ ω, cosRffCrossKernelMatrix P (w ω) (b ω) yStar y ∂μ`
equals `isotropicGaussianCrossMatrix σ_w yStar y`. -/
theorem integral_cosRffCrossKernelMatrix_eq_isotropic {d n L P : ℕ} (hP : 0 < P) (σ_w : ℝ)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {w : Ω → Fin P → EuclideanSpace ℝ (Fin d)} {b : Ω → Fin P → ℝ}
    (h_law : ∀ k : Fin P, HasLaw (fun ω ↦ (w ω k, b ω k))
      ((multivariateGaussian 0 (σ_w ^ 2 • 1)).prod
        (TauCeti.Probability.uniformMeasure 0 (2 * Real.pi))) μ)
    (yStar : Fin L → EuclideanSpace ℝ (Fin d)) (y : Fin n → EuclideanSpace ℝ (Fin d)) :
    ∫ ω, cosRffCrossKernelMatrix P (w ω) (b ω) yStar y ∂μ =
      isotropicGaussianCrossMatrix σ_w yStar y := by
  have hint : Integrable (fun ω ↦ cosRffCrossKernelMatrix P (w ω) (b ω) yStar y) μ :=
    integrable_cosRffCrossKernelMatrix (fun k ↦ (h_law k).aemeasurable) yStar y
  ext i j
  change matrix_evalCLM L n i j (∫ ω, cosRffCrossKernelMatrix P (w ω) (b ω) yStar y ∂μ) = _
  rw [← (matrix_evalCLM L n i j).integral_comp_comm hint]
  change ∫ ω, cosRffCrossKernelMatrix P (w ω) (b ω) yStar y i j ∂μ = _
  simp_rw [cosRffCrossKernelMatrix_apply_eq_rffCosKernel]
  rw [ProbabilityTheory.integral_rffCosKernel_eq_cosKernelOfMeasure hP
      (multivariateGaussian 0 (σ_w ^ 2 • 1)) h_law (yStar i) (y j),
    ProbabilityTheory.cosKernelOfMeasure_def,
    integral_cos_inner_multivariateGaussian (PosDef.one.posSemidef.smul (sq_nonneg σ_w))]
  simp only [isotropicGaussianCrossMatrix_apply, smul_mulVec, one_mulVec, dotProduct_smul,
    smul_eq_mul]
  rw [ofLp_dotProduct_self (yStar i - y j)]
  ring_nf

private lemma rff_atom_psd_and_le {d n : ℕ} (y : Fin n → EuclideanSpace ℝ (Fin d))
    (p : EuclideanSpace ℝ (Fin d) × ℝ) :
    let M : Matrix (Fin n) (Fin n) ℝ := rffCrossAtom y y p
    0 ≤ M ∧ M ≤ (2 * (n : ℝ)) • 1 ∧ M ^ 2 ≤ (2 * (n : ℝ)) • M := by
  let v : Fin n → ℝ := fun i ↦ Real.sqrt 2 * Real.cos (⟪p.1, y i⟫_ℝ + p.2)
  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hM_eq : rffCrossAtom y y p = vecMulVec v v := by
    ext i j
    simp only [rffCrossAtom, of_apply, vecMulVec_apply, v]
    rw [mul_mul_mul_comm, hsq2]
    ring
  rw [hM_eq]
  have hM_psd : (vecMulVec v v).PosSemidef := posSemidef_vecMulVec_self_star v
  have hv_sq : v ⬝ᵥ v ≤ 2 * (n : ℝ) := by
    calc v ⬝ᵥ v = ∑ i : Fin n, 2 * Real.cos (⟪p.1, y i⟫_ℝ + p.2) ^ 2 :=
          Finset.sum_congr rfl fun i _ ↦ by
            simp only [v]; nlinarith [sq_nonneg (Real.cos (⟪p.1, y i⟫_ℝ + p.2))]
      _ ≤ ∑ _i : Fin n, (2 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
          nlinarith [Real.cos_sq_le_one (⟪p.1, y i⟫_ℝ + p.2)]
      _ = 2 * (n : ℝ) := by simp [mul_comm]
  have hM_le : vecMulVec v v ≤ (2 * (n : ℝ)) • 1 := by
    rw [Matrix.le_iff]
    refine posSemidef_iff_dotProduct_mulVec.mpr
      ⟨((isHermitian_one (n := Fin n) (α := ℝ)).smul (isSelfAdjoint_iff.mpr rfl)).sub
        hM_psd.isHermitian, fun x ↦ ?_⟩
    rw [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul, sub_nonneg]
    have hquad : x ⬝ᵥ vecMulVec v v *ᵥ x = (x ⬝ᵥ v) ^ 2 := by
      simp only [dotProduct, mulVec, vecMulVec_apply, sq, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hquad]
    have hcs : (x ⬝ᵥ v) ^ 2 ≤ (x ⬝ᵥ x) * (v ⬝ᵥ v) := by
      simpa only [dotProduct, sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x v
    exact hcs.trans ((mul_le_mul_of_nonneg_left hv_sq
      (by simpa [star_trivial] using dotProduct_self_star_nonneg x)).trans_eq (mul_comm _ _))
  have hM_sq : (vecMulVec v v) ^ 2 ≤ (2 * (n : ℝ)) • vecMulVec v v := by
    have hsq_eq : (vecMulVec v v) ^ 2 = (v ⬝ᵥ v) • vecMulVec v v := by
      ext i j
      rw [sq, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
      simp only [vecMulVec_apply, dotProduct, Finset.sum_mul]
      exact Finset.sum_congr rfl fun l _ ↦ by ring
    rw [Matrix.le_iff, hsq_eq, ← sub_smul]
    exact hM_psd.smul (sub_nonneg.mpr hv_sq)
  exact ⟨Matrix.nonneg_iff_posSemidef.mpr hM_psd, hM_le, hM_sq⟩

private lemma isSymm_rffCrossAtom {d n : ℕ} (y : Fin n → EuclideanSpace ℝ (Fin d))
    (p : EuclideanSpace ℝ (Fin d) × ℝ) : (rffCrossAtom y y p).IsSymm := by
  ext i j
  simp [rffCrossAtom]
  ring

private lemma posSemidef_integral_of_ae {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {F : Ω → Matrix (Fin n) (Fin n) ℝ} (hF_int : Integrable F μ)
    (hF_symm : ∀ᵐ ω ∂μ, (F ω).IsSymm) (hF_psd : ∀ᵐ ω ∂μ, (F ω).PosSemidef) :
    (∫ ω, F ω ∂μ).PosSemidef := by
  let htCLM : Matrix (Fin n) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := Matrix.transpose, map_add' := transpose_add,
        map_smul' := fun _ _ ↦ transpose_smul _ _ }
  have hsymm : (∫ ω, F ω ∂μ).IsHermitian := by
    rw [isHermitian_iff_isSymm]
    change htCLM (∫ ω, F ω ∂μ) = ∫ ω, F ω ∂μ
    rw [← htCLM.integral_comp_comm hF_int]
    exact integral_congr_ae (hF_symm.mono fun _ hω ↦ hω.eq)
  refine posSemidef_iff_dotProduct_mulVec.mpr ⟨hsymm, fun x ↦ ?_⟩
  let qCLM : Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M ↦ x ⬝ᵥ M *ᵥ x
        map_add' := fun A B ↦ by simp [add_mulVec, dotProduct_add]
        map_smul' := fun r A ↦ by simp [smul_mulVec, dotProduct_smul] }
  rw [star_trivial]
  change 0 ≤ qCLM (∫ ω, F ω ∂μ)
  rw [← qCLM.integral_comp_comm hF_int]
  exact integral_nonneg_of_ae
    (hF_psd.mono fun _ hω ↦ by simpa [qCLM] using hω.dotProduct_mulVec_nonneg x)

private lemma rff_atom_variance_le {d n : ℕ} (hn : 0 < n) {Sw : Matrix (Fin d) (Fin d) ℝ}
    (hSw : Sw.PosSemidef) (y : Fin n → EuclideanSpace ℝ (Fin d)) :
    let νp : Measure (EuclideanSpace ℝ (Fin d) × ℝ) :=
      (multivariateGaussian 0 Sw).prod (TauCeti.Probability.uniformMeasure 0 (2 * Real.pi))
    let K_bar : Matrix (Fin n) (Fin n) ℝ := gaussianRbfMatrix Sw y
    ∫ p, (rffCrossAtom y y p - K_bar) ^ 2 ∂νp ≤ (2 * (n : ℝ)) • K_bar := by
  intro νp K_bar
  have _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have _ : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure 0 (2 * Real.pi)) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by positivity)
  let M_atom : EuclideanSpace ℝ (Fin d) × ℝ → Matrix (Fin n) (Fin n) ℝ := rffCrossAtom y y
  have hM_cont : Continuous M_atom := continuous_rffCrossAtom y y
  have hM_bdd : ∀ p, ‖M_atom p‖ ≤ 2 * (n : ℝ) := fun p ↦ by
    have ⟨h0, hle, _⟩ := rff_atom_psd_and_le y p
    have hs := isSymm_rffCrossAtom y p
    rw [hs.norm_le_iff_lambdaMax_le, hs.lambdaMax_le_iff_le_smul_one,
      hs.neg.lambdaMax_le_iff_le_smul_one]
    refine ⟨hle, ?_⟩
    rw [Matrix.le_iff, sub_neg_eq_add]
    exact ((PosDef.one (n := Fin n) (R := ℝ)).posSemidef.smul
      (by positivity : (0 : ℝ) ≤ 2 * n)).add (Matrix.nonneg_iff_posSemidef.mp h0)
  have hM_int : Integrable M_atom νp :=
    Integrable.of_bound hM_cont.aestronglyMeasurable (2 * (n : ℝ)) (ae_of_all _ hM_bdd)
  have hEM : ∫ p, M_atom p ∂νp = K_bar := by
    ext i j
    change matrix_evalCLM n n i j (∫ p, M_atom p ∂νp) = _
    rw [← (matrix_evalCLM n n i j).integral_comp_comm hM_int]
    change ∫ p, M_atom p i j ∂νp = _
    refine (integral_rff_atom_prod (multivariateGaussian 0 Sw) (y i) (y j)).trans ?_
    rw [integral_cos_inner_multivariateGaussian hSw]
    simp only [K_bar, gaussianRbfMatrix_apply, WithLp.ofLp_sub]
  have hMsq_int : Integrable (fun p ↦ M_atom p ^ 2) νp :=
    Integrable.of_bound (hM_cont.pow 2).aestronglyMeasurable ((2 * (n : ℝ)) ^ 2)
      (ae_of_all _ fun p ↦ by
        rw [sq]
        exact (l2_opNorm_mul _ _).trans <|
          (mul_le_mul (hM_bdd p) (hM_bdd p) (norm_nonneg _) (by positivity)).trans_eq
            (sq (2 * (n : ℝ))).symm)
  have hMK_int : Integrable (fun p ↦ M_atom p * K_bar) νp := hM_int.mul_const K_bar
  have hKM_int : Integrable (fun p ↦ K_bar * M_atom p) νp := hM_int.const_mul K_bar
  have h_var_eq : (∫ p, (M_atom p - K_bar) ^ 2 ∂νp) = (∫ p, M_atom p ^ 2 ∂νp) - K_bar ^ 2 := by
    have h_expand : (fun p ↦ (M_atom p - K_bar) ^ 2) =
        fun p ↦ M_atom p ^ 2 - M_atom p * K_bar - K_bar * M_atom p + K_bar ^ 2 := by
      ext p
      simp only [sq, mul_sub, sub_mul, sub_add, sub_sub_eq_add_sub, add_sub_assoc]
      abel_nf
    let mulR : Matrix (Fin n) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
      LinearMap.toContinuousLinearMap
        { toFun := fun A ↦ A * K_bar
          map_add' := fun A B ↦ add_mul A B K_bar
          map_smul' := fun r A ↦ smul_mul_assoc r A K_bar }
    let mulL : Matrix (Fin n) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
      LinearMap.toContinuousLinearMap
        { toFun := fun A ↦ K_bar * A
          map_add' := fun A B ↦ mul_add K_bar A B
          map_smul' := fun r A ↦ mul_smul_comm r K_bar A }
    have h_mr : ∫ p, M_atom p * K_bar ∂νp = K_bar ^ 2 := by
      change ∫ p, mulR (M_atom p) ∂νp = _
      rw [mulR.integral_comp_comm hM_int]
      change (∫ p, M_atom p ∂νp) * K_bar = K_bar ^ 2
      rw [hEM, sq]
    have h_ml : ∫ p, K_bar * M_atom p ∂νp = K_bar ^ 2 := by
      change ∫ p, mulL (M_atom p) ∂νp = _
      rw [mulL.integral_comp_comm hM_int]
      change K_bar * (∫ p, M_atom p ∂νp) = K_bar ^ 2
      rw [hEM, sq]
    have h_lin : (∫ p, M_atom p ^ 2 - M_atom p * K_bar - K_bar * M_atom p + K_bar ^ 2 ∂νp) =
        (∫ p, M_atom p ^ 2 ∂νp) - ∫ p, M_atom p * K_bar ∂νp -
          ∫ p, K_bar * M_atom p ∂νp + ∫ _, K_bar ^ 2 ∂νp :=
      (integral_add ((hMsq_int.sub hMK_int).sub hKM_int) (integrable_const _)).trans
        (congrArg (· + ∫ _, K_bar ^ 2 ∂νp)
          ((integral_sub (hMsq_int.sub hMK_int) hKM_int).trans
            (congrArg (· - ∫ p, K_bar * M_atom p ∂νp) (integral_sub hMsq_int hMK_int))))
    rw [h_expand, h_lin, h_mr, h_ml, integral_const, probReal_univ, one_smul]
    abel
  rw [h_var_eq, Matrix.le_iff,
    show (2 * (n : ℝ)) • K_bar - ((∫ p, M_atom p ^ 2 ∂νp) - K_bar ^ 2) =
      ((2 * (n : ℝ)) • K_bar - ∫ p, M_atom p ^ 2 ∂νp) + K_bar ^ 2 by abel]
  have hK_symm : K_bar.IsSymm := isSymm_gaussianRbfMatrix Sw y
  have hKsq_psd : (K_bar ^ 2).PosSemidef := by
    rw [sq]
    nth_rw 2 [← hK_symm.eq]
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact posSemidef_self_mul_conjTranspose K_bar
  have hV_sub_int : (2 * (n : ℝ)) • K_bar - (∫ p, M_atom p ^ 2 ∂νp) =
      ∫ p, ((2 * (n : ℝ)) • M_atom p - M_atom p ^ 2) ∂νp := by
    have hs : ∫ p, (2 * (n : ℝ)) • M_atom p - M_atom p ^ 2 ∂νp =
        (∫ p, (2 * (n : ℝ)) • M_atom p ∂νp) - ∫ p, M_atom p ^ 2 ∂νp :=
      integral_sub (hM_int.smul (2 * (n : ℝ))) hMsq_int
    rw [hs, integral_smul, hEM]
  refine (hV_sub_int ▸ posSemidef_integral_of_ae ((hM_int.smul (2 * (n : ℝ))).sub hMsq_int)
    (ae_of_all _ fun p ↦ ((isSymm_rffCrossAtom y p).smul (2 * (n : ℝ))).sub
      (by dsimp only; rw [sq, IsSymm, transpose_mul, (isSymm_rffCrossAtom y p).eq]))
    (ae_of_all _ fun p ↦ Matrix.le_iff.mp (rff_atom_psd_and_le y p).2.2)).add hKsq_psd

/-- **Tropp Matrix Bernstein spectral-norm expectation bound (anisotropic)**: for `0 < P`,
`0 < n`, `Sw.PosSemidef`, and i.i.d. `(w ω k, b ω k)` with marginal law `N(0, Sw) × U[0, 2π)`,
`∫ ω, ‖cosRffKernelMatrix P (w ω) (b ω) y - gaussianRbfMatrix Sw y‖ ∂μ ≤`
`2 * √(n * ‖gaussianRbfMatrix Sw y‖ * log (2 * n) / P) + 4 * n * log (2 * n) / (3 * P)`. -/
theorem integral_l2_opNorm_cosRffKernelMatrix_sub_gaussianRbf_le {d n P : ℕ} (hP : 0 < P)
    (hn : 0 < n) {Sw : Matrix (Fin d) (Fin d) ℝ} (hSw : Sw.PosSemidef)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {w : Ω → Fin P → EuclideanSpace ℝ (Fin d)} {b : Ω → Fin P → ℝ}
    (h_ind : iIndepFun (fun k ω ↦ (w ω k, b ω k)) μ)
    (h_law : ∀ k : Fin P, HasLaw (fun ω ↦ (w ω k, b ω k))
      ((multivariateGaussian 0 Sw).prod
        (TauCeti.Probability.uniformMeasure 0 (2 * Real.pi))) μ)
    (y : Fin n → EuclideanSpace ℝ (Fin d)) :
    ∫ ω, ‖cosRffKernelMatrix P (w ω) (b ω) y - gaussianRbfMatrix Sw y‖ ∂μ ≤
      2 * Real.sqrt (n * ‖gaussianRbfMatrix Sw y‖ * Real.log (2 * n) / P) +
        4 * n * Real.log (2 * n) / (3 * P) := by
  have _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  let νp : Measure (EuclideanSpace ℝ (Fin d) × ℝ) :=
    (multivariateGaussian 0 Sw).prod (TauCeti.Probability.uniformMeasure 0 (2 * Real.pi))
  have _ : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure 0 (2 * Real.pi)) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by positivity)
  let M_atom : EuclideanSpace ℝ (Fin d) × ℝ → Matrix (Fin n) (Fin n) ℝ := rffCrossAtom y y
  have hM_cont : Continuous M_atom := continuous_rffCrossAtom y y
  let K_bar : Matrix (Fin n) (Fin n) ℝ := gaussianRbfMatrix Sw y
  have hK_symm : K_bar.IsSymm := isSymm_gaussianRbfMatrix Sw y
  have hK_psd : K_bar.PosSemidef := posSemidef_gaussianRbfMatrix hSw y
  have hM_bdd : ∀ p, ‖M_atom p‖ ≤ 2 * (n : ℝ) := fun p ↦ by
    have ⟨h0, hle, _⟩ := rff_atom_psd_and_le y p
    have hs := isSymm_rffCrossAtom y p
    rw [hs.norm_le_iff_lambdaMax_le, hs.lambdaMax_le_iff_le_smul_one,
      hs.neg.lambdaMax_le_iff_le_smul_one]
    refine ⟨hle, ?_⟩
    rw [Matrix.le_iff, sub_neg_eq_add]
    exact ((PosDef.one (n := Fin n) (R := ℝ)).posSemidef.smul
      (by positivity : (0 : ℝ) ≤ 2 * n)).add (Matrix.nonneg_iff_posSemidef.mp h0)
  have hM_int : Integrable M_atom νp :=
    Integrable.of_bound hM_cont.aestronglyMeasurable (2 * (n : ℝ)) (ae_of_all _ hM_bdd)
  have hEM : ∫ p, M_atom p ∂νp = K_bar := by
    ext i j
    change matrix_evalCLM n n i j (∫ p, M_atom p ∂νp) = _
    rw [← (matrix_evalCLM n n i j).integral_comp_comm hM_int]
    change ∫ p, M_atom p i j ∂νp = _
    refine (integral_rff_atom_prod (multivariateGaussian 0 Sw) (y i) (y j)).trans ?_
    rw [integral_cos_inner_multivariateGaussian hSw]
    simp only [K_bar, gaussianRbfMatrix_apply, WithLp.ofLp_sub]
  have hK_le : K_bar ≤ (2 * (n : ℝ)) • 1 := by
    rw [Matrix.le_iff]
    have hdiff : (2 * (n : ℝ)) • (1 : Matrix (Fin n) (Fin n) ℝ) - K_bar =
        ∫ p, ((2 * (n : ℝ)) • (1 : Matrix (Fin n) (Fin n) ℝ) - M_atom p) ∂νp := by
      rw [integral_sub (integrable_const _) hM_int, integral_const, probReal_univ, one_smul, hEM]
    rw [hdiff]
    exact posSemidef_integral_of_ae ((integrable_const _).sub hM_int)
      (ae_of_all _ fun p ↦ ((isSymm_one (n := Fin n) (α := ℝ)).smul (2 * (n : ℝ))).sub
        (isSymm_rffCrossAtom y p))
      (ae_of_all _ fun p ↦ Matrix.le_iff.mp (rff_atom_psd_and_le y p).2.1)
  let Z : Fin P → Ω → Matrix (Fin n) (Fin n) ℝ := fun k ω ↦ M_atom (w ω k, b ω k) - K_bar
  have hZ_ind : iIndepFun Z μ :=
    h_ind.comp (fun _ p ↦ M_atom p - K_bar) (fun _ ↦ (hM_cont.sub continuous_const).measurable)
  have hZ_meas (k : Fin P) : AEMeasurable (Z k) μ :=
    (hM_cont.sub continuous_const).measurable.comp_aemeasurable (h_law k).aemeasurable
  have hZ_symm (k : Fin P) : ∀ᵐ ω ∂μ, (Z k ω).IsSymm :=
    ae_of_all _ fun ω ↦ (isSymm_rffCrossAtom y (w ω k, b ω k)).sub hK_symm
  have hZ_mean (k : Fin P) : ∫ ω, Z k ω ∂μ = 0 := by
    have hc := (h_law k).integral_comp (f := fun p ↦ M_atom p - K_bar)
      (hM_cont.sub continuous_const).aestronglyMeasurable
    change ∫ ω, (M_atom (w ω k, b ω k) - K_bar) ∂μ = 0
    rw [show (fun ω ↦ M_atom (w ω k, b ω k) - K_bar) = (fun p ↦ M_atom p - K_bar) ∘
        fun ω ↦ (w ω k, b ω k) from rfl, hc, integral_sub hM_int (integrable_const _),
      integral_const, probReal_univ, one_smul, hEM, sub_self]
  have hZ_bdd (k : Fin P) : ∀ᵐ ω ∂μ, ‖Z k ω‖ ≤ 2 * (n : ℝ) :=
    ae_of_all _ fun ω ↦ by
      have hs := (isSymm_rffCrossAtom y (w ω k, b ω k)).sub hK_symm
      have ⟨h0M, hleM, _⟩ := rff_atom_psd_and_le y (w ω k, b ω k)
      have h0K : (0 : Matrix (Fin n) (Fin n) ℝ) ≤ K_bar := Matrix.nonneg_iff_posSemidef.mpr hK_psd
      rw [hs.norm_le_iff_lambdaMax_le, hs.lambdaMax_le_iff_le_smul_one,
        hs.neg.lambdaMax_le_iff_le_smul_one]
      refine ⟨(sub_le_sub_left h0K _).trans (by simpa using hleM), ?_⟩
      change -(M_atom (w ω k, b ω k) - K_bar) ≤ (2 * (n : ℝ)) • 1
      rw [neg_sub]
      exact (sub_le_sub_left h0M _).trans (by simpa using hK_le)
  let V : Matrix (Fin n) (Fin n) ℝ := (2 * (n : ℝ)) • K_bar
  have hV_le (k : Fin P) : ∫ ω, (Z k ω) ^ 2 ∂μ ≤ V := by
    have hc := (h_law k).integral_comp (f := fun p ↦ (M_atom p - K_bar) ^ 2)
      ((hM_cont.sub continuous_const).pow 2).aestronglyMeasurable
    change ∫ ω, (M_atom (w ω k, b ω k) - K_bar) ^ 2 ∂μ ≤ V
    rw [show (fun ω ↦ (M_atom (w ω k, b ω k) - K_bar) ^ 2) =
        (fun p ↦ (M_atom p - K_bar) ^ 2) ∘ fun ω ↦ (w ω k, b ω k) from rfl, hc]
    exact rff_atom_variance_le hn hSw y
  have hbern := Matrix.integral_l2_opNorm_inv_card_sum_le_of_sq_le hP hZ_ind hZ_meas
    (by positivity) hZ_symm hZ_mean hZ_bdd (hK_psd.smul (by positivity)) hV_le
  have hsum_eq (ω : Ω) : (P : ℝ)⁻¹ • ∑ k : Fin P, Z k ω =
      cosRffKernelMatrix P (w ω) (b ω) y - K_bar := by
    ext i j
    have hPne : (P : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hP.ne'
    have hconst : (∑ _k : Fin P, K_bar) i j = (P : ℝ) * K_bar i j := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
        Matrix.smul_apply, smul_eq_mul]
    simp only [Z, Matrix.smul_apply, Matrix.sum_apply, Matrix.sub_apply, smul_eq_mul,
      Finset.sum_sub_distrib, hconst, cosRffKernelMatrix_apply, M_atom, rffCrossAtom, of_apply]
    change (P : ℝ)⁻¹ * ((∑ k : Fin P, 2 * Real.cos (⟪w ω k, y i⟫_ℝ + b ω k) *
        Real.cos (⟪w ω k, y j⟫_ℝ + b ω k)) - (P : ℝ) * K_bar i j) =
      (P : ℝ)⁻¹ * (∑ k : Fin P, 2 * Real.cos (⟪w ω k, y i⟫_ℝ + b ω k) *
        Real.cos (⟪w ω k, y j⟫_ℝ + b ω k)) - K_bar i j
    field_simp [hPne]
  simp_rw [hsum_eq] at hbern
  refine hbern.trans ?_
  have hVnorm : ‖V‖ = 2 * (n : ℝ) * ‖K_bar‖ := by
    simp [V, norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * (n : ℝ))]
  have hsqrt_eq : Real.sqrt (2 * ‖V‖ * Real.log (2 * Fintype.card (Fin n)) / P) =
      2 * Real.sqrt (n * ‖K_bar‖ * Real.log (2 * n) / P) := by
    rw [hVnorm, Fintype.card_fin,
      show 2 * (2 * (n : ℝ) * ‖K_bar‖) * Real.log (2 * n) / P =
        4 * ((n : ℝ) * ‖K_bar‖ * Real.log (2 * n) / P) by ring,
      Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; norm_num]
  have hlog_nn : 0 ≤ Real.log (2 * (n : ℝ)) :=
    Real.log_nonneg (by have : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn; linarith)
  rw [hsqrt_eq, Fintype.card_fin]
  have htail : (1 / 3 : ℝ) * (2 * (n : ℝ) / P) * Real.log (2 * n) ≤
      4 * n * Real.log (2 * n) / (3 * P) := by
    have hp : 0 ≤ 2 * (n : ℝ) * Real.log (2 * n) / (3 * P) := by positivity
    linarith [show (1 / 3 : ℝ) * (2 * (n : ℝ) / P) * Real.log (2 * n) =
        2 * (n : ℝ) * Real.log (2 * n) / (3 * P) by ring,
      show 4 * (n : ℝ) * Real.log (2 * n) / (3 * P) =
        2 * (2 * (n : ℝ) * Real.log (2 * n) / (3 * P)) by ring]
  linarith

/-- **Tropp Matrix Bernstein spectral-norm expectation bound (isotropic)**: for `0 < P`, `0 < n`,
`σ_w : ℝ`, and i.i.d. `(w ω k, b ω k)` with marginal law `N(0, σ_w^2 • 1) × U[0, 2π)`,
`∫ ω, ‖cosRffKernelMatrix P (w ω) (b ω) y - isotropicGaussianMatrix σ_w y‖ ∂μ ≤`
`2 * √(n * ‖isotropicGaussianMatrix σ_w y‖ * log (2 * n) / P) + 4 * n * log (2 * n) / (3 * P)`. -/
theorem integral_l2_opNorm_cosRffKernelMatrix_sub_isotropic_le {d n P : ℕ} (hP : 0 < P)
    (hn : 0 < n) (σ_w : ℝ) {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {w : Ω → Fin P → EuclideanSpace ℝ (Fin d)} {b : Ω → Fin P → ℝ}
    (h_ind : iIndepFun (fun k ω ↦ (w ω k, b ω k)) μ)
    (h_law : ∀ k : Fin P, HasLaw (fun ω ↦ (w ω k, b ω k))
      ((multivariateGaussian 0 (σ_w ^ 2 • 1)).prod
        (TauCeti.Probability.uniformMeasure 0 (2 * Real.pi))) μ)
    (y : Fin n → EuclideanSpace ℝ (Fin d)) :
    ∫ ω, ‖cosRffKernelMatrix P (w ω) (b ω) y - isotropicGaussianMatrix σ_w y‖ ∂μ ≤
      2 * Real.sqrt (n * ‖isotropicGaussianMatrix σ_w y‖ * Real.log (2 * n) / P) +
        4 * n * Real.log (2 * n) / (3 * P) := by
  simpa only [gaussianRbfMatrix_smul_one] using
    integral_l2_opNorm_cosRffKernelMatrix_sub_gaussianRbf_le hP hn
      (PosDef.one.posSemidef.smul (sq_nonneg σ_w)) h_ind h_law y

/-- **Asymptotic spectral convergence (anisotropic)**: for any `Sw.PosSemidef`, as `P → ∞`,
`∫ ω, ‖cosRffKernelMatrix P (w P ω) (b P ω) y - gaussianRbfMatrix Sw y‖ ∂(μ P) → 0`. -/
theorem tendsto_integral_l2_opNorm_cosRffKernelMatrix_sub_gaussianRbf {d n : ℕ}
    {Sw : Matrix (Fin d) (Fin d) ℝ} (hSw : Sw.PosSemidef)
    (y : Fin n → EuclideanSpace ℝ (Fin d)) {Ω : ℕ → Type*}
    [∀ P, MeasurableSpace (Ω P)] {μ : ∀ P, Measure (Ω P)} [∀ P, IsProbabilityMeasure (μ P)]
    {w : ∀ P, Ω P → Fin P → EuclideanSpace ℝ (Fin d)} {b : ∀ P, Ω P → Fin P → ℝ}
    (h_ind : ∀ P, iIndepFun (fun k ω ↦ (w P ω k, b P ω k)) (μ P))
    (h_law : ∀ P (k : Fin P), HasLaw (fun ω ↦ (w P ω k, b P ω k))
      ((multivariateGaussian 0 Sw).prod
        (TauCeti.Probability.uniformMeasure 0 (2 * Real.pi))) (μ P)) :
    Tendsto (fun P ↦
      ∫ ω, ‖cosRffKernelMatrix P (w P ω) (b P ω) y - gaussianRbfMatrix Sw y‖ ∂(μ P))
      atTop (𝓝 0) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Subsingleton.elim (cosRffKernelMatrix _ _ _ _) 0,
      Subsingleton.elim (gaussianRbfMatrix _ _) 0, sub_zero, norm_zero, integral_zero,
      tendsto_const_nhds]
  · set K_bar := gaussianRbfMatrix Sw y
    set c1 : ℝ := n * ‖K_bar‖ * Real.log (2 * n)
    set c2 : ℝ := 4 * n * Real.log (2 * n) / 3
    have hbound : ∀ᶠ P in atTop,
        ∫ ω, ‖cosRffKernelMatrix P (w P ω) (b P ω) y - K_bar‖ ∂(μ P) ≤
          2 * Real.sqrt (c1 / P) + c2 / P := by
      refine eventually_atTop.mpr ⟨1, fun P hP ↦ ?_⟩
      refine (integral_l2_opNorm_cosRffKernelMatrix_sub_gaussianRbf_le hP hn hSw
        (h_ind P) (h_law P) y).trans_eq ?_
      simp only [c1, c2, K_bar]
      rw [show (n : ℝ) * ‖gaussianRbfMatrix Sw y‖ * Real.log (2 * n) / P =
          (n * ‖gaussianRbfMatrix Sw y‖ * Real.log (2 * n)) / P by ring,
        show 4 * (n : ℝ) * Real.log (2 * n) / (3 * P) =
          (4 * n * Real.log (2 * n) / 3) / P by ring]
    have hdiv1 : Tendsto (fun P : ℕ ↦ c1 / (P : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have h1 : Tendsto (fun P : ℕ ↦ 2 * Real.sqrt (c1 / (P : ℝ))) atTop (𝓝 0) := by
      simpa using (Real.continuous_sqrt.continuousAt.tendsto.comp hdiv1).const_mul 2
    have h2 : Tendsto (fun P : ℕ ↦ c2 / (P : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hlim : Tendsto (fun P : ℕ ↦ 2 * Real.sqrt (c1 / (P : ℝ)) + c2 / (P : ℝ)) atTop (𝓝 0) := by
      simpa using h1.add h2
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun P ↦ integral_nonneg fun _ ↦ norm_nonneg _) hbound

/-- **Asymptotic spectral convergence (isotropic)**: as `P → ∞`,
`∫ ω, ‖cosRffKernelMatrix P (w P ω) (b P ω) y - isotropicGaussianMatrix σ_w y‖ ∂(μ P) → 0`. -/
theorem tendsto_integral_l2_opNorm_cosRffKernelMatrix_sub_isotropic {d n : ℕ} (σ_w : ℝ)
    (y : Fin n → EuclideanSpace ℝ (Fin d)) {Ω : ℕ → Type*}
    [∀ P, MeasurableSpace (Ω P)] {μ : ∀ P, Measure (Ω P)} [∀ P, IsProbabilityMeasure (μ P)]
    {w : ∀ P, Ω P → Fin P → EuclideanSpace ℝ (Fin d)} {b : ∀ P, Ω P → Fin P → ℝ}
    (h_ind : ∀ P, iIndepFun (fun k ω ↦ (w P ω k, b P ω k)) (μ P))
    (h_law : ∀ P (k : Fin P), HasLaw (fun ω ↦ (w P ω k, b P ω k))
      ((multivariateGaussian 0 (σ_w ^ 2 • 1)).prod
        (TauCeti.Probability.uniformMeasure 0 (2 * Real.pi))) (μ P)) :
    Tendsto (fun P ↦
      ∫ ω, ‖cosRffKernelMatrix P (w P ω) (b P ω) y - isotropicGaussianMatrix σ_w y‖ ∂(μ P))
      atTop (𝓝 0) := by
  simpa only [gaussianRbfMatrix_smul_one] using
    tendsto_integral_l2_opNorm_cosRffKernelMatrix_sub_gaussianRbf
      (PosDef.one.posSemidef.smul (sq_nonneg σ_w)) y h_ind h_law

end BochnerAndBernstein

/-! ### 3. Hierarchical Multi-Scale Gaussian Mixture Measure and Concentration -/

section MultiScaleRff

/-- Marginal spectral density on `EuclideanSpace ℝ (Fin d)` obtained by mixing centered isotropic
Gaussians `N(0, σ^2 • 1)` with uniform scale parameter `σ ~ U[a, b)`. -/
@[expose]
noncomputable def multiScaleGaussianPDF (d : ℕ) (a b : ℝ) (w : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (2 * Real.pi) ^ (-(d : ℝ) / 2) / (b - a) *
    ∫ σ in a..b, σ ^ (-(d : ℝ)) * Real.exp (-‖w‖ ^ 2 / (2 * σ ^ 2))

/-- Definitional formula for `Matrix.multiScaleGaussianPDF`. -/
theorem multiScaleGaussianPDF_def (d : ℕ) (a b : ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    multiScaleGaussianPDF d a b w = (2 * Real.pi) ^ (-(d : ℝ) / 2) / (b - a) *
      ∫ σ in a..b, σ ^ (-(d : ℝ)) * Real.exp (-‖w‖ ^ 2 / (2 * σ ^ 2)) :=
  rfl

/-- Whenever `0 < a` and `a ≤ b`, `multiScaleGaussianPDF d a b w ≥ 0` everywhere. -/
theorem multiScaleGaussianPDF_nonneg (d : ℕ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (w : EuclideanSpace ℝ (Fin d)) : 0 ≤ multiScaleGaussianPDF d a b w := by
  rw [multiScaleGaussianPDF_def]
  refine mul_nonneg (div_nonneg (Real.rpow_nonneg (by positivity) _) (sub_nonneg.mpr hab)) ?_
  exact intervalIntegral.integral_nonneg hab fun σ hσ ↦
    mul_nonneg (Real.rpow_nonneg (ha.le.trans hσ.1) _) (Real.exp_nonneg _)

/-- Whenever `0 < a` and `a ≤ b`, `multiScaleGaussianPDF d a b` is continuous. -/
theorem continuous_multiScaleGaussianPDF (d : ℕ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    Continuous (multiScaleGaussianPDF d a b) := by
  let f_ext : EuclideanSpace ℝ (Fin d) → ℝ → ℝ := fun w σ ↦
    (max σ a) ^ (-(d : ℝ)) * Real.exp (-‖w‖ ^ 2 / (2 * (max σ a) ^ 2))
  have hf_cont : Continuous (Function.uncurry f_ext) := by
    have hmax : Continuous (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ max p.2 a) :=
      continuous_snd.max continuous_const
    have hmax_ne : ∀ p : EuclideanSpace ℝ (Fin d) × ℝ, max p.2 a ≠ 0 := fun p ↦
      (lt_of_lt_of_le ha (le_max_right p.2 a)).ne'
    exact (hmax.rpow continuous_const fun p ↦ Or.inl (hmax_ne p)).mul
      (Real.continuous_exp.comp (((continuous_fst.norm.pow 2).neg).div
        (continuous_const.mul (hmax.pow 2)) fun p ↦ mul_ne_zero (by norm_num)
          (pow_ne_zero 2 (hmax_ne p))))
  have heq (w : EuclideanSpace ℝ (Fin d)) : multiScaleGaussianPDF d a b w =
      (2 * Real.pi) ^ (-(d : ℝ) / 2) / (b - a) * ∫ σ in a..b, f_ext w σ := by
    rw [multiScaleGaussianPDF_def]
    congr 1
    exact intervalIntegral.integral_congr fun σ hσ ↦ by
      rw [Set.uIcc_of_le hab] at hσ
      simp [f_ext, max_eq_left hσ.1]
  rw [funext heq]
  exact continuous_const.mul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    hf_cont a b)

/-- Hierarchical multi-scale Gaussian frequency measure on `EuclideanSpace ℝ (Fin d)` formed by
drawing `σ ~ U[a, b)` and `w ∣ σ ~ N(0, σ^2 • 1)`. -/
@[expose]
noncomputable def multiScaleGaussianMeasure (d : ℕ) (a b : ℝ) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  (TauCeti.Probability.uniformMeasure a b).bind fun σ ↦
    ProbabilityTheory.multivariateGaussian 0 (σ ^ 2 • 1)

/-- Definitional formula for `Matrix.multiScaleGaussianMeasure`. -/
theorem multiScaleGaussianMeasure_def (d : ℕ) (a b : ℝ) :
    multiScaleGaussianMeasure d a b = (TauCeti.Probability.uniformMeasure a b).bind fun σ ↦
      ProbabilityTheory.multivariateGaussian 0 (σ ^ 2 • 1) :=
  rfl

private lemma measurable_gaussianScale (d : ℕ) :
    Measurable fun σ : ℝ ↦
      ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) (σ ^ 2 • 1) :=
  ProbabilityTheory.measurable_multivariateGaussian.comp
    (measurable_const.prodMk ((measurable_id.pow_const 2).smul_const 1))

/-- Whenever `a < b`, `multiScaleGaussianMeasure d a b` is a probability measure. -/
theorem isProbabilityMeasure_multiScaleGaussianMeasure (d : ℕ) {a b : ℝ} (hab : a < b) :
    IsProbabilityMeasure (multiScaleGaussianMeasure d a b) := by
  have _ : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure a b) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure hab
  rw [multiScaleGaussianMeasure_def]
  exact MeasureTheory.isProbabilityMeasure_bind (measurable_gaussianScale d).aemeasurable
    (ae_of_all _ fun _ ↦ inferInstance)

private lemma multivariateGaussianPDFReal_smul_one {d : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (w : EuclideanSpace ℝ (Fin d)) :
    TauCeti.Probability.multivariateGaussianPDFReal (0 : EuclideanSpace ℝ (Fin d))
        (σ ^ 2 • 1) w =
      (2 * Real.pi) ^ (-(d : ℝ) / 2) * σ ^ (-(d : ℝ)) *
        Real.exp (-‖w‖ ^ 2 / (2 * σ ^ 2)) := by
  have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ.ne'
  have hdet : (σ ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ)).det = σ ^ (2 * d) := by
    rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one, ← pow_mul]
  have hrpow : (σ ^ (2 * d)) ^ (-(1 : ℝ) / 2) = σ ^ (-(d : ℝ)) := by
    rw [← Real.rpow_natCast σ (2 * d), ← Real.rpow_mul hσ.le]
    congr 1
    push_cast
    ring
  have hinv : (σ ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ = (σ ^ 2)⁻¹ • 1 := by
    refine inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ hσ2, one_smul]
  have hinner : ⟪w - 0, ((σ ^ 2)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ)).toEuclideanLin (w - 0)⟫_ℝ =
      ‖w‖ ^ 2 / σ ^ 2 := by
    rw [sub_zero, map_smul, LinearMap.smul_apply, toEuclideanLin, toLpLin_one, LinearMap.id_apply,
      real_inner_smul_right, real_inner_self_eq_norm_sq, div_eq_inv_mul]
  rw [congrFun (TauCeti.Probability.multivariateGaussianPDFReal_def _ _) w, Fintype.card_fin, hdet,
    hrpow, hinv, hinner]
  ring_nf

/-- For `0 < a < b`, `multiScaleGaussianMeasure d a b` coincides with the Lebesgue measure
weighted by `ENNReal.ofReal ∘ multiScaleGaussianPDF d a b`. -/
theorem multiScaleGaussianMeasure_eq_withDensity (d : ℕ) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    multiScaleGaussianMeasure d a b =
      volume.withDensity (fun w ↦ ENNReal.ofReal (multiScaleGaussianPDF d a b w)) := by
  have _ : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure a b) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure hab
  let integrand : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun σ w ↦
    if σ ∈ Set.Ioc a b then
      (2 * Real.pi) ^ (-(d : ℝ) / 2) * σ ^ (-(d : ℝ)) * Real.exp (-‖w‖ ^ 2 / (2 * σ ^ 2))
    else 0
  have hint_meas : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      ENNReal.ofReal (integrand p.1 p.2)) := by
    have h1 : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
        (2 * Real.pi) ^ (-(d : ℝ) / 2) * p.1 ^ (-(d : ℝ)) *
          Real.exp (-‖p.2‖ ^ 2 / (2 * p.1 ^ 2))) :=
      (measurable_const.mul (measurable_fst.pow_const _)).mul
        (Real.measurable_exp.comp (((measurable_snd.norm.pow_const 2).neg).div
          (measurable_const.mul (measurable_fst.pow_const 2))))
    exact (Measurable.ite (measurableSet_Ioc.preimage measurable_fst)
      h1 measurable_const).ennreal_ofReal
  ext s hs
  rw [multiScaleGaussianMeasure_def,
    Measure.bind_apply hs (measurable_gaussianScale d).aemeasurable,
    withDensity_apply _ hs]
  have hinner1 :
      ∫⁻ σ, (multivariateGaussian 0 (σ ^ 2 • 1)) s ∂TauCeti.Probability.uniformMeasure a b =
      ∫⁻ σ, ∫⁻ w in s, ENNReal.ofReal (integrand σ w) ∂volume
        ∂TauCeti.Probability.uniformMeasure a b := by
    refine lintegral_congr_ae ?_
    filter_upwards [TauCeti.Probability.ae_mem_Ioc_uniformMeasure] with σ hσ
    have hσpos : 0 < σ := ha.trans hσ.1
    have hS : (σ ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef :=
      PosDef.one.smul (sq_pos_of_ne_zero hσpos.ne')
    rw [TauCeti.Probability.multivariateGaussian_eq_withDensity hS 0, withDensity_apply _ hs]
    refine setLIntegral_congr_fun hs fun w _ ↦ ?_
    simp only [integrand, hσ, ↓reduceIte, TauCeti.Probability.multivariateGaussianPDF_def,
      multivariateGaussianPDFReal_smul_one hσpos w]
  rw [hinner1, lintegral_lintegral_swap (f := fun σ w ↦ ENNReal.ofReal (integrand σ w))
    hint_meas.aemeasurable]
  refine setLIntegral_congr_fun hs fun w _ ↦ ?_
  have hcont_w : Continuous (fun σ : ℝ ↦
      (2 * Real.pi) ^ (-(d : ℝ) / 2) * (max σ a) ^ (-(d : ℝ)) *
        Real.exp (-‖w‖ ^ 2 / (2 * (max σ a) ^ 2))) := by
    have hmax : Continuous (fun σ : ℝ ↦ max σ a) := continuous_id.max continuous_const
    have hmax_ne : ∀ σ : ℝ, max σ a ≠ 0 := fun σ ↦ (lt_of_lt_of_le ha (le_max_right σ a)).ne'
    exact (continuous_const.mul (hmax.rpow continuous_const fun σ ↦ Or.inl (hmax_ne σ))).mul
      (Real.continuous_exp.comp (continuous_const.div (continuous_const.mul (hmax.pow 2))
        fun σ ↦ mul_ne_zero (by norm_num) (pow_ne_zero 2 (hmax_ne σ))))
  have hintOn : IntegrableOn (fun σ : ℝ ↦
      (2 * Real.pi) ^ (-(d : ℝ) / 2) * σ ^ (-(d : ℝ)) * Real.exp (-‖w‖ ^ 2 / (2 * σ ^ 2)))
      (Set.Ioc a b) :=
    (hcont_w.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).congr_fun
      (fun σ hσ ↦ by simp [max_eq_left hσ.1.le]) measurableSet_Ioc
  have h_unif_int : Integrable (fun σ ↦ integrand σ w) (TauCeti.Probability.uniformMeasure a b) :=
    TauCeti.Probability.integrable_uniformMeasure (hintOn.congr_fun
      (fun σ hσ ↦ by simp only [integrand, hσ, ↓reduceIte]) measurableSet_Ioc)
  have h_nn : 0 ≤ᵐ[TauCeti.Probability.uniformMeasure a b] fun σ ↦ integrand σ w :=
    ae_of_all _ fun σ ↦ by
      dsimp only [integrand]
      split_ifs with hσ
      · exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _)
          (Real.rpow_nonneg (ha.le.trans hσ.1.le) _)) (Real.exp_nonneg _)
      · rfl
  rw [← ofReal_integral_eq_lintegral_ofReal h_unif_int h_nn]
  congr 1
  rw [TauCeti.Probability.integral_uniformMeasure hab.le, smul_eq_mul,
    intervalIntegral.integral_of_le hab.le]
  have heq_set : ∫ σ in Set.Ioc a b, integrand σ w =
      ∫ σ in Set.Ioc a b, (2 * Real.pi) ^ (-(d : ℝ) / 2) * σ ^ (-(d : ℝ)) *
        Real.exp (-‖w‖ ^ 2 / (2 * σ ^ 2)) :=
    setIntegral_congr_fun measurableSet_Ioc fun σ hσ ↦ by simp only [integrand, hσ, ↓reduceIte]
  rw [heq_set, ← intervalIntegral.integral_of_le hab.le, multiScaleGaussianPDF_def]
  simp only [mul_assoc, intervalIntegral.integral_const_mul]
  ring

/-- Normalization of the marginal multi-scale Gaussian spectral density: for `0 < a < b`,
`∫ w, multiScaleGaussianPDF d a b w = 1`. -/
theorem integral_multiScaleGaussianPDF_eq_one (d : ℕ) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∫ w : EuclideanSpace ℝ (Fin d), multiScaleGaussianPDF d a b w = 1 := by
  have _ : IsProbabilityMeasure (multiScaleGaussianMeasure d a b) :=
    isProbabilityMeasure_multiScaleGaussianMeasure d hab
  have hint := TauCeti.MeasureTheory.integral_withDensity_ofReal
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (continuous_multiScaleGaussianPDF d ha hab.le).measurable.aemeasurable
    (ae_of_all _ fun w ↦ multiScaleGaussianPDF_nonneg d ha hab.le w) (fun _ ↦ (1 : ℝ))
  simp only [smul_eq_mul, mul_one, ← multiScaleGaussianMeasure_eq_withDensity d ha hab,
    integral_const, probReal_univ] at hint
  exact hint.symm

/-- Entrywise multi-scale Bochner unbiasedness: for `0 < P`, `a < b`, and feature draws with
marginal law `multiScaleGaussianMeasure d a b × U[0, 2π)`, the expected `(i, j)` entry of
`cosRffKernelMatrix` equals `multiGaussianMatrix a b y i j`. -/
theorem integral_cosRffKernelMatrix_multiScale_eq_apply {d n P : ℕ} (hP : 0 < P)
    {a b : ℝ} (hab : a < b)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {w : Ω → Fin P → EuclideanSpace ℝ (Fin d)} {bPhase : Ω → Fin P → ℝ}
    (h_law : ∀ k : Fin P, HasLaw (fun ω ↦ (w ω k, bPhase ω k))
      ((multiScaleGaussianMeasure d a b).prod
        (TauCeti.Probability.uniformMeasure 0 (2 * Real.pi))) μ)
    (y : Fin n → EuclideanSpace ℝ (Fin d)) (i j : Fin n) :
    ∫ ω, cosRffKernelMatrix P (w ω) (bPhase ω) y i j ∂μ =
      multiGaussianMatrix a b y i j := by
  have hms : IsProbabilityMeasure (multiScaleGaussianMeasure d a b) :=
    isProbabilityMeasure_multiScaleGaussianMeasure d hab
  have hunif : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure a b) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure hab
  have hint_bind : Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦ Real.cos ⟪u, y i - y j⟫_ℝ)
      (multiScaleGaussianMeasure d a b) :=
    Integrable.of_bound (Real.continuous_cos.comp
      (continuous_id.inner continuous_const)).aestronglyMeasurable 1
      (ae_of_all _ fun u ↦ by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
  simp_rw [cosRffKernelMatrix_apply_eq_rffCosKernel]
  rw [ProbabilityTheory.integral_rffCosKernel_eq_cosKernelOfMeasure hP
      (multiScaleGaussianMeasure d a b) h_law (y i) (y j),
    ProbabilityTheory.cosKernelOfMeasure_def, multiScaleGaussianMeasure_def]
  rw [Measure.integral_bind (measurable_gaussianScale d).aemeasurable hint_bind]
  have hinner (σ : ℝ) : ∫ u : EuclideanSpace ℝ (Fin d), Real.cos ⟪u, y i - y j⟫_ℝ
      ∂multivariateGaussian 0 (σ ^ 2 • 1) = Real.exp (-(1 / 2 : ℝ) * σ ^ 2 * ‖y i - y j‖ ^ 2) := by
    rw [integral_cos_inner_multivariateGaussian (PosDef.one.posSemidef.smul (sq_nonneg σ))]
    simp only [smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]
    rw [ofLp_dotProduct_self (y i - y j)]
    ring_nf
  simp_rw [hinner, TauCeti.Probability.integral_uniformMeasure hab.le, smul_eq_mul,
    multiGaussianMatrix_apply]

/-- Matrix-valued multi-scale Bochner unbiasedness: for `0 < P`, `a < b`, and feature draws with
marginal law `multiScaleGaussianMeasure d a b × U[0, 2π)`,
`∫ ω, cosRffKernelMatrix P (w ω) (bPhase ω) y ∂μ = multiGaussianMatrix a b y`. -/
theorem integral_cosRffKernelMatrix_multiScale_eq {d n P : ℕ} (hP : 0 < P) {a b : ℝ} (hab : a < b)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {w : Ω → Fin P → EuclideanSpace ℝ (Fin d)} {bPhase : Ω → Fin P → ℝ}
    (h_law : ∀ k : Fin P, HasLaw (fun ω ↦ (w ω k, bPhase ω k))
      ((multiScaleGaussianMeasure d a b).prod
        (TauCeti.Probability.uniformMeasure 0 (2 * Real.pi))) μ)
    (y : Fin n → EuclideanSpace ℝ (Fin d)) :
    ∫ ω, cosRffKernelMatrix P (w ω) (bPhase ω) y ∂μ = multiGaussianMatrix a b y := by
  have hint : Integrable (fun ω ↦ cosRffKernelMatrix P (w ω) (bPhase ω) y) μ :=
    integrable_cosRffCrossKernelMatrix (fun k ↦ (h_law k).aemeasurable) y y
  ext i j
  change matrix_evalCLM n n i j (∫ ω, cosRffKernelMatrix P (w ω) (bPhase ω) y ∂μ) = _
  rw [← (matrix_evalCLM n n i j).integral_comp_comm hint]
  exact integral_cosRffKernelMatrix_multiScale_eq_apply hP hab h_law y i j

/-- Bochner integral representation of `multiGaussianMatrix` against `multiScaleGaussianPDF`. -/
theorem integral_cos_mul_multiScaleGaussianPDF {d n : ℕ} {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (y : Fin n → EuclideanSpace ℝ (Fin d)) (i j : Fin n) :
    ∫ w : EuclideanSpace ℝ (Fin d), Real.cos ⟪w, y i - y j⟫_ℝ * multiScaleGaussianPDF d a b w =
      multiGaussianMatrix a b y i j := by
  have _ : IsProbabilityMeasure (multiScaleGaussianMeasure d a b) :=
    isProbabilityMeasure_multiScaleGaussianMeasure d hab
  have _ : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure 0 (2 * Real.pi)) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by positivity)
  have h1 := integral_cosRffKernelMatrix_multiScale_eq_apply (P := 1) Nat.one_pos hab
    (w := fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ fun _ ↦ p.1)
    (bPhase := fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ fun _ ↦ p.2)
    (fun _ ↦ ⟨aemeasurable_id, Measure.map_id⟩) y i j
  change ∫ p : EuclideanSpace ℝ (Fin d) × ℝ,
      cosRffCrossKernelMatrix 1 (fun _ ↦ p.1) (fun _ ↦ p.2) y y i j
      ∂((multiScaleGaussianMeasure d a b).prod
        (TauCeti.Probability.uniformMeasure 0 (2 * Real.pi))) =
      multiGaussianMatrix a b y i j at h1
  simp_rw [cosRffCrossKernelMatrix_apply, Nat.cast_one, inv_one, one_mul, Finset.univ_unique,
    Fin.default_eq_zero, Finset.sum_singleton] at h1
  rw [integral_rff_atom_prod, multiScaleGaussianMeasure_eq_withDensity d ha hab,
    TauCeti.MeasureTheory.integral_withDensity_ofReal
      (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))
      (continuous_multiScaleGaussianPDF d ha hab.le).measurable.aemeasurable
      (ae_of_all _ fun w ↦ multiScaleGaussianPDF_nonneg d ha hab.le w)] at h1
  simpa only [smul_eq_mul, mul_comm] using h1

/-- Stratified multi-scale empirical cosine RFF kernel matrix averaging `Q` scale-specific
empirical Gram matrices, each built from `L` random Fourier features. -/
@[expose]
noncomputable def multiScaleCosRffKernelMatrix {d n : ℕ} (Q L : ℕ)
    (w : Fin Q → Fin L → EuclideanSpace ℝ (Fin d)) (b : Fin Q → Fin L → ℝ)
    (y : Fin n → EuclideanSpace ℝ (Fin d)) : Matrix (Fin n) (Fin n) ℝ :=
  (Q : ℝ)⁻¹ • ∑ q : Fin Q, cosRffKernelMatrix L (w q) (b q) y

/-- Definitional formula for `Matrix.multiScaleCosRffKernelMatrix`. -/
theorem multiScaleCosRffKernelMatrix_def {d n : ℕ} (Q L : ℕ)
    (w : Fin Q → Fin L → EuclideanSpace ℝ (Fin d)) (b : Fin Q → Fin L → ℝ)
    (y : Fin n → EuclideanSpace ℝ (Fin d)) :
    multiScaleCosRffKernelMatrix Q L w b y =
      (Q : ℝ)⁻¹ • ∑ q : Fin Q, cosRffKernelMatrix L (w q) (b q) y :=
  rfl

/-- Entrywise double-sum expansion of `Matrix.multiScaleCosRffKernelMatrix`. -/
theorem multiScaleCosRffKernelMatrix_apply {d n : ℕ} (Q L : ℕ)
    (w : Fin Q → Fin L → EuclideanSpace ℝ (Fin d)) (b : Fin Q → Fin L → ℝ)
    (y : Fin n → EuclideanSpace ℝ (Fin d)) (i j : Fin n) :
    multiScaleCosRffKernelMatrix Q L w b y i j =
      (Q : ℝ)⁻¹ * ∑ q : Fin Q, (L : ℝ)⁻¹ * ∑ l : Fin L,
        2 * Real.cos (⟪w q l, y i⟫_ℝ + b q l) * Real.cos (⟪w q l, y j⟫_ℝ + b q l) := by
  simp only [multiScaleCosRffKernelMatrix_def, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
    cosRffKernelMatrix_apply]

/-- Expected finite-scale Gaussian mixture matrix `(Q : ℝ)⁻¹ • ∑ q, isotropicGaussianMatrix (σ q) y`
associated with a discrete scale vector `σ : Fin Q → ℝ`. -/
@[expose]
noncomputable def multiScaleExpectedGaussianMatrix {d n Q : ℕ} (σ : Fin Q → ℝ)
    (y : Fin n → EuclideanSpace ℝ (Fin d)) : Matrix (Fin n) (Fin n) ℝ :=
  (Q : ℝ)⁻¹ • ∑ q : Fin Q, isotropicGaussianMatrix (σ q) y

/-- Definitional formula for `Matrix.multiScaleExpectedGaussianMatrix`. -/
theorem multiScaleExpectedGaussianMatrix_def {d n Q : ℕ} (σ : Fin Q → ℝ)
    (y : Fin n → EuclideanSpace ℝ (Fin d)) :
    multiScaleExpectedGaussianMatrix σ y =
      (Q : ℝ)⁻¹ • ∑ q : Fin Q, isotropicGaussianMatrix (σ q) y :=
  rfl

/-- Entrywise expansion of `Matrix.multiScaleExpectedGaussianMatrix`. -/
theorem multiScaleExpectedGaussianMatrix_apply {d n Q : ℕ} (σ : Fin Q → ℝ)
    (y : Fin n → EuclideanSpace ℝ (Fin d)) (i j : Fin n) :
    multiScaleExpectedGaussianMatrix σ y i j =
      (Q : ℝ)⁻¹ * ∑ q : Fin Q, Real.exp (-(1 / 2 : ℝ) * σ q ^ 2 * ‖y i - y j‖ ^ 2) := by
  simp only [multiScaleExpectedGaussianMatrix_def, Matrix.smul_apply, Matrix.sum_apply,
    smul_eq_mul, isotropicGaussianMatrix_apply]

/-- Unbiasedness of `multiScaleCosRffKernelMatrix` for `multiScaleExpectedGaussianMatrix`: for
`0 < L` and per-scale draws `(w ω q l, b ω q l)` with marginal law
`N(0, (σ q)^2 • 1) × U[0, 2π)`,
`∫ ω, multiScaleCosRffKernelMatrix Q L (w ω) (b ω) y ∂μ = multiScaleExpectedGaussianMatrix σ y`. -/
theorem integral_multiScaleCosRffKernelMatrix_eq {d n Q L : ℕ} (hL : 0 < L)
    (σ : Fin Q → ℝ) {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {w : Ω → Fin Q → Fin L → EuclideanSpace ℝ (Fin d)} {b : Ω → Fin Q → Fin L → ℝ}
    (h_law : ∀ (q : Fin Q) (l : Fin L), HasLaw (fun ω ↦ (w ω q l, b ω q l))
      ((multivariateGaussian 0 ((σ q) ^ 2 • 1)).prod
        (TauCeti.Probability.uniformMeasure 0 (2 * Real.pi))) μ)
    (y : Fin n → EuclideanSpace ℝ (Fin d)) :
    ∫ ω, multiScaleCosRffKernelMatrix Q L (w ω) (b ω) y ∂μ =
      multiScaleExpectedGaussianMatrix σ y := by
  have hint_q (q : Fin Q) : Integrable (fun ω ↦ cosRffKernelMatrix L (w ω q) (b ω q) y) μ :=
    integrable_cosRffCrossKernelMatrix (fun l ↦ (h_law q l).aemeasurable) y y
  simp_rw [multiScaleCosRffKernelMatrix_def]
  rw [integral_smul, integral_finsetSum Finset.univ fun q _ ↦ hint_q q,
    multiScaleExpectedGaussianMatrix_def]
  congr 1
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  exact integral_cosRffKernelMatrix_eq_isotropic hL (σ q) (h_law q) y

/-- **Stratified multi-scale Matrix Bernstein spectral-norm bound**: for `0 < Q`, `0 < L`,
`P = Q * L`, `0 < n`, uniform spectral-norm upper bound
`∀ q, ‖isotropicGaussianMatrix (σ q) y‖ ≤ c`, and per-scale i.i.d. draws
`(w ω q l, b ω q l) ~ N(0, (σ q)^2 • 1) × U[0, 2π)`, the expected spectral error is bounded by
`2 * √(n * c * Q * log (2 * n) / P) + 4 * n * Q * log (2 * n) / (3 * P)`. -/
theorem integral_l2_opNorm_multiScaleCosRff_sub_le {d n Q L P : ℕ} (hQ : 0 < Q) (hL : 0 < L)
    (hP : P = Q * L) (hn : 0 < n) {c : ℝ} (σ : Fin Q → ℝ)
    (y : Fin n → EuclideanSpace ℝ (Fin d))
    (hc : ∀ q : Fin Q, ‖isotropicGaussianMatrix (σ q) y‖ ≤ c)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {w : Ω → Fin Q → Fin L → EuclideanSpace ℝ (Fin d)} {b : Ω → Fin Q → Fin L → ℝ}
    (h_ind : ∀ q : Fin Q, iIndepFun (fun l ω ↦ (w ω q l, b ω q l)) μ)
    (h_law : ∀ (q : Fin Q) (l : Fin L), HasLaw (fun ω ↦ (w ω q l, b ω q l))
      ((multivariateGaussian 0 ((σ q) ^ 2 • 1)).prod
        (TauCeti.Probability.uniformMeasure 0 (2 * Real.pi))) μ) :
    ∫ ω, ‖multiScaleCosRffKernelMatrix Q L (w ω) (b ω) y -
        multiScaleExpectedGaussianMatrix σ y‖ ∂μ ≤
      2 * Real.sqrt (n * c * Q * Real.log (2 * n) / P) +
        4 * n * Q * Real.log (2 * n) / (3 * P) := by
  have hc_nn : 0 ≤ c := (norm_nonneg _).trans (hc ⟨0, hQ⟩)
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hdiff_eq (ω : Ω) :
      multiScaleCosRffKernelMatrix Q L (w ω) (b ω) y - multiScaleExpectedGaussianMatrix σ y =
        (Q : ℝ)⁻¹ • ∑ q : Fin Q,
          (cosRffKernelMatrix L (w ω q) (b ω q) y - isotropicGaussianMatrix (σ q) y) := by
    rw [multiScaleCosRffKernelMatrix_def, multiScaleExpectedGaussianMatrix_def, ← smul_sub,
      ← Finset.sum_sub_distrib]
  have hpt (ω : Ω) :
      ‖multiScaleCosRffKernelMatrix Q L (w ω) (b ω) y - multiScaleExpectedGaussianMatrix σ y‖ ≤
        (Q : ℝ)⁻¹ * ∑ q : Fin Q,
          ‖cosRffKernelMatrix L (w ω q) (b ω q) y - isotropicGaussianMatrix (σ q) y‖ := by
    rw [hdiff_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hQ_pos.le)]
    exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hQ_pos.le)
  have hint_q (q : Fin Q) : Integrable (fun ω ↦
      ‖cosRffKernelMatrix L (w ω q) (b ω q) y - isotropicGaussianMatrix (σ q) y‖) μ :=
    ((integrable_cosRffCrossKernelMatrix (fun l ↦ (h_law q l).aemeasurable) y y).sub
      (integrable_const _)).norm
  have hint_lhs : Integrable (fun ω ↦ ‖multiScaleCosRffKernelMatrix Q L (w ω) (b ω) y -
      multiScaleExpectedGaussianMatrix σ y‖) μ := by
    have hint_diff : Integrable (fun ω ↦ multiScaleCosRffKernelMatrix Q L (w ω) (b ω) y -
        multiScaleExpectedGaussianMatrix σ y) μ := by
      simp_rw [hdiff_eq]
      exact (integrable_finsetSum Finset.univ fun q _ ↦
        (integrable_cosRffCrossKernelMatrix (fun l ↦ (h_law q l).aemeasurable) y y).sub
          (integrable_const _)).smul (Q : ℝ)⁻¹
    exact hint_diff.norm
  have hint_rhs : Integrable (fun ω ↦ (Q : ℝ)⁻¹ * ∑ q : Fin Q,
      ‖cosRffKernelMatrix L (w ω q) (b ω q) y - isotropicGaussianMatrix (σ q) y‖) μ :=
    (integrable_finsetSum Finset.univ fun q _ ↦ hint_q q).const_mul (Q : ℝ)⁻¹
  have hlog_nn : 0 ≤ Real.log (2 * (n : ℝ)) :=
    Real.log_nonneg (by have : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn; linarith)
  have hP_cast : (P : ℝ) = (Q : ℝ) * (L : ℝ) := by exact_mod_cast hP
  have h_res := calc ∫ ω, ‖multiScaleCosRffKernelMatrix Q L (w ω) (b ω) y -
          multiScaleExpectedGaussianMatrix σ y‖ ∂μ
      ≤ ∫ ω, (Q : ℝ)⁻¹ * ∑ q : Fin Q,
          ‖cosRffKernelMatrix L (w ω q) (b ω q) y - isotropicGaussianMatrix (σ q) y‖ ∂μ :=
          integral_mono hint_lhs hint_rhs hpt
    _ = (Q : ℝ)⁻¹ * ∑ q : Fin Q,
          ∫ ω, ‖cosRffKernelMatrix L (w ω q) (b ω q) y -
            isotropicGaussianMatrix (σ q) y‖ ∂μ := by
          rw [integral_const_mul, integral_finsetSum Finset.univ fun q _ ↦ hint_q q]
    _ ≤ (Q : ℝ)⁻¹ * ∑ q : Fin Q,
          (2 * Real.sqrt (n * ‖isotropicGaussianMatrix (σ q) y‖ * Real.log (2 * n) / L) +
            4 * n * Real.log (2 * n) / (3 * L)) := by
          gcongr with q
          exact integral_l2_opNorm_cosRffKernelMatrix_sub_isotropic_le hL hn (σ q)
            (h_ind q) (h_law q) y
    _ ≤ (Q : ℝ)⁻¹ * ∑ _q : Fin Q,
          (2 * Real.sqrt (n * c * Real.log (2 * n) / L) + 4 * n * Real.log (2 * n) / (3 * L)) := by
          gcongr with q
          exact hc q
    _ = 2 * Real.sqrt (n * c * Real.log (2 * n) / L) + 4 * n * Real.log (2 * n) / (3 * L) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
            inv_mul_cancel₀ hQ_pos.ne', one_mul]
  have hr1 : (n : ℝ) * c * Real.log (2 * n) / L =
      n * c * Q * Real.log (2 * n) / P := by
    rw [hP_cast]
    field_simp [hQ_pos.ne', hL_pos.ne']
  have hr2 : 4 * (n : ℝ) * Real.log (2 * n) / (3 * L) =
      4 * n * Q * Real.log (2 * n) / (3 * P) := by
    rw [hP_cast]
    field_simp [hQ_pos.ne', hL_pos.ne']
  rwa [hr1, hr2] at h_res

end MultiScaleRff

/-! ### 4. Non-Degenerate Instantiation and Sharpness Witnesses -/

section Witnesses

/-- Canonical product-measure instantiation witness for the stratified multi-scale Matrix
Bernstein bound: on `Measure.pi`, the per-scale Gaussian matrices satisfy `‖K_q‖ ≤ n` and the
expected operator-norm deviation satisfies the explicit `O(√(n² Q log(2n) / (QL)))` bound. -/
example {d n Q L : ℕ} (hQ : 0 < Q) (hL : 0 < L)
    (hn : 0 < n) (σ : Fin Q → ℝ) (y : Fin n → EuclideanSpace ℝ (Fin d)) :
    let ν : Fin Q → Measure (EuclideanSpace ℝ (Fin d) × ℝ) := fun q ↦
      (multivariateGaussian 0 ((σ q) ^ 2 • 1)).prod
        (TauCeti.Probability.uniformMeasure 0 (2 * Real.pi))
    let Ω := Fin Q × Fin L → EuclideanSpace ℝ (Fin d) × ℝ
    let μ : Measure Ω := Measure.pi fun p ↦ ν p.1
    let w : Ω → Fin Q → Fin L → EuclideanSpace ℝ (Fin d) := fun ω q l ↦ (ω (q, l)).1
    let b : Ω → Fin Q → Fin L → ℝ := fun ω q l ↦ (ω (q, l)).2
    IsProbabilityMeasure μ ∧
      (∀ q : Fin Q, ‖isotropicGaussianMatrix (σ q) y‖ ≤ (n : ℝ)) ∧
      ∫ ω, ‖multiScaleCosRffKernelMatrix Q L (w ω) (b ω) y -
          multiScaleExpectedGaussianMatrix σ y‖ ∂μ ≤
        2 * Real.sqrt (n * (n : ℝ) * Q * Real.log (2 * n) / (Q * L)) +
          4 * n * Q * Real.log (2 * n) / (3 * (Q * L)) := by
  intro ν Ω μ w b
  have hunif : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure 0 (2 * Real.pi)) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by positivity)
  have hν (q : Fin Q) : IsProbabilityMeasure (ν q) := inferInstance
  have h_mu_prob : IsProbabilityMeasure μ := inferInstance
  have h_norm (q : Fin Q) : ‖isotropicGaussianMatrix (σ q) y‖ ≤ (n : ℝ) := by
    refine (l2_opNorm_le_sqrt_sum_sq _).trans ?_
    have hsum : ∑ i : Fin n, ∑ j : Fin n,
        (isotropicGaussianMatrix (σ q) y i j) ^ 2 ≤ (n : ℝ) ^ 2 := by
      calc ∑ i : Fin n, ∑ j : Fin n, (isotropicGaussianMatrix (σ q) y i j) ^ 2
          ≤ ∑ _i : Fin n, ∑ _j : Fin n, (1 : ℝ) :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
              rw [isotropicGaussianMatrix_apply]
              have hle1 : Real.exp (-(1 / 2 : ℝ) * σ q ^ 2 * ‖y i - y j‖ ^ 2) ≤ 1 :=
                Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (σ q), sq_nonneg ‖y i - y j‖])
              nlinarith [Real.exp_pos (-(1 / 2 : ℝ) * σ q ^ 2 * ‖y i - y j‖ ^ 2)]
        _ = (n : ℝ) ^ 2 := by simp [sq]
    exact (Real.sqrt_le_sqrt hsum).trans_eq (Real.sqrt_sq (Nat.cast_nonneg n))
  have h_all_ind : iIndepFun (fun (p : Fin Q × Fin L) (ω : Ω) ↦ ω p) μ :=
    iIndepFun_pi (X := fun _ ↦ (id : EuclideanSpace ℝ (Fin d) × ℝ → _)) fun _ ↦ aemeasurable_id
  have h_ind (q : Fin Q) : iIndepFun (fun l ω ↦ (w ω q l, b ω q l)) μ := by
    have hinj : Function.Injective (fun l : Fin L ↦ (q, l)) := fun _ _ h ↦ (Prod.ext_iff.mp h).2
    simpa only [w, b, Prod.mk.eta] using h_all_ind.precomp hinj
  have h_law (q : Fin Q) (l : Fin L) : HasLaw (fun ω ↦ (w ω q l, b ω q l)) (ν q) μ := by
    simpa only [w, b, Prod.mk.eta] using
      (measurePreserving_eval (fun p : Fin Q × Fin L ↦ ν p.1) (q, l)).hasLaw
  refine ⟨h_mu_prob, h_norm, ?_⟩
  simpa only [Nat.cast_mul] using
    integral_l2_opNorm_multiScaleCosRff_sub_le hQ hL rfl hn σ y h_norm h_ind h_law

/-- Non-degenerate `Fin 2` separation witness: for distinct standard basis nodes in `ℝ²`, a
single-feature (`P = 1`) empirical cosine RFF Gram matrix does not equal the exact isotropic
Gaussian kernel matrix `isotropicGaussianMatrix 1 y`. -/
theorem exists_cosRffKernelMatrix_ne_isotropic_finTwo :
    ∃ (y : Fin 2 → EuclideanSpace ℝ (Fin 2)) (w : Fin 1 → EuclideanSpace ℝ (Fin 2))
      (b : Fin 1 → ℝ),
      Function.Injective y ∧ cosRffKernelMatrix 1 w b y ≠ isotropicGaussianMatrix 1 y := by
  let y : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
    fun i ↦ WithLp.toLp 2 fun j : Fin 2 ↦ if i = j then (1 : ℝ) else 0
  let w : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
  let b : Fin 1 → ℝ := fun _ ↦ 0
  refine ⟨y, w, b, ?_, ?_⟩
  · intro i j hij
    have hval := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp i) hij
    fin_cases i <;> fin_cases j <;> simp [y] at hval ⊢
  · intro heq
    have h01 := congrFun (congrFun heq 0) 1
    rw [cosRffKernelMatrix_apply, isotropicGaussianMatrix_apply] at h01
    simp only [w, b, inner_zero_left, add_zero, Real.cos_zero, mul_one, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, Nat.cast_one, inv_one, one_mul] at h01
    have hle : Real.exp (-(1 / 2 : ℝ) * 1 ^ 2 * ‖y 0 - y 1‖ ^ 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖y 0 - y 1‖])
    linarith

end Witnesses

end Matrix
