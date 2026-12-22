module

public import PaperLib.InformationTheory.FisherInformation.HyvarinenScore
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Isotropic Gaussian Densities, Fisher Divergence, and the Hyvärinen Score

This module develops the isotropic multivariate Gaussian density and probability measure on
`EuclideanSpace ℝ (Fin m)`, proves coordinate-product factorization into univariate Gaussian PDFs,
computes centered moments, evaluates the Euclidean log-density gradient, Laplacian, Hyvärinen
score, and closed-form Fisher divergence between isotropic Gaussians, verifies
`HasHyvarinenRegularity`, and proves strict properness of the measure-indexed Hyvärinen scoring
rule over the isotropic Gaussian family.

## Main declarations

- `InformationTheory.isotropicGaussianDensity`,
  `InformationTheory.isotropicGaussianDensity_eq_prod_gaussianPDFReal`,
  `InformationTheory.contDiff_isotropicGaussianDensity`,
  `InformationTheory.integrable_isotropicGaussianDensity`,
  `InformationTheory.integral_isotropicGaussianDensity`: isotropic Gaussian density, smoothness,
  integrability, and unit normalization.
- `InformationTheory.integral_coord_sub_mul_isotropicGaussianDensity`,
  `InformationTheory.integral_sq_coord_sub_mul_isotropicGaussianDensity`,
  `InformationTheory.integral_norm_sub_sq_mul_isotropicGaussianDensity`: centered first and second
  moments.
- `InformationTheory.gradLogDensity_isotropicGaussianDensity`,
  `InformationTheory.laplacianLogDensity_isotropicGaussianDensity`,
  `InformationTheory.hyvarinenScore_isotropicGaussianDensity`: Stein score, Laplacian, and
  Hyvärinen score of an isotropic Gaussian density.
- `InformationTheory.hasHyvarinenRegularity_isotropicGaussianDensity`,
  `InformationTheory.fisherDivergence_isotropicGaussianDensity`,
  `InformationTheory.fisherDivergence_isotropicGaussianDensity_same_scale`,
  `InformationTheory.fisherDivergence_isotropicGaussianDensity_pos_iff`: Hyvärinen regularity and
  closed-form Fisher divergence.
- `InformationTheory.isotropicGaussianMeasure`,
  `InformationTheory.isProbabilityMeasure_isotropicGaussianMeasure`,
  `InformationTheory.integral_isotropicGaussianMeasure`,
  `InformationTheory.isotropicGaussianMeasure_eq_iff`, `InformationTheory.isotropicGaussianFamily`,
  `InformationTheory.hyvarinenScoringRule`,
  `InformationTheory.isStrictlyProperScoringRule_hyvarinen_isotropicGaussian`: isotropic Gaussian
  measures, parameter identifiability, measure-indexed Hyvärinen scoring rule, and strict
  properness.

## References

* Wuxia Chen, Sean Moushegian, Vahid Tarokh, Taposh Banerjee, *Score-Based Quickest Change
  Detection and Fault Identification for Multi-Stream Signals*, arXiv:2511.03967 (2025) (source
  licensed under CC BY 4.0).
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal NNReal InnerProductSpace Topology

namespace InformationTheory

section IsotropicGaussianDensity

variable {m : ℕ}

/-- The Lebesgue probability density function of the isotropic multivariate Gaussian distribution
with mean `μ : EuclideanSpace ℝ (Fin m)` and scale `σ : ℝ`:
`p(x) = (√(2π) σ)^{-m} exp(-‖x - μ‖² / (2 σ²))`. -/
noncomputable def isotropicGaussianDensity (μ : EuclideanSpace ℝ (Fin m)) (σ : ℝ)
    (x : EuclideanSpace ℝ (Fin m)) : ℝ :=
  (Real.sqrt (2 * Real.pi) * σ) ^ (-(m : ℤ)) * Real.exp (-‖x - μ‖ ^ 2 / (2 * σ ^ 2))

/-- Definitional unfolding of `isotropicGaussianDensity`. -/
lemma isotropicGaussianDensity_def (μ : EuclideanSpace ℝ (Fin m)) (σ : ℝ)
    (x : EuclideanSpace ℝ (Fin m)) :
    isotropicGaussianDensity μ σ x =
      (Real.sqrt (2 * Real.pi) * σ) ^ (-(m : ℤ)) * Real.exp (-‖x - μ‖ ^ 2 / (2 * σ ^ 2)) := by
  rfl

/-- Strict positivity of `isotropicGaussianDensity μ σ` when `0 < σ`. -/
theorem isotropicGaussianDensity_pos {σ : ℝ} (hσ : 0 < σ) (μ x : EuclideanSpace ℝ (Fin m)) :
    0 < isotropicGaussianDensity μ σ x := by rw [isotropicGaussianDensity_def]; positivity

/-- Nonnegativity of `isotropicGaussianDensity μ σ` when `0 < σ`. -/
theorem isotropicGaussianDensity_nonneg {σ : ℝ} (hσ : 0 < σ) (μ x : EuclideanSpace ℝ (Fin m)) :
    0 ≤ isotropicGaussianDensity μ σ x := (isotropicGaussianDensity_pos hσ μ x).le

private lemma norm_sq_eq_sum_sq (u : EuclideanSpace ℝ (Fin m)) :
    ‖u‖ ^ 2 = ∑ k : Fin m, (u k) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun k _ ↦ by simp [sq]

private lemma isotropicGaussianDensity_eq_prod_toNNReal {σ : ℝ} (hσ : 0 < σ)
    (μ x : EuclideanSpace ℝ (Fin m)) :
    isotropicGaussianDensity μ σ x =
      ∏ k : Fin m, gaussianPDFReal (μ k) (Real.toNNReal (σ ^ 2)) (x k) := by
  have hcoe : ((Real.toNNReal (σ ^ 2) : ℝ≥0) : ℝ) = σ ^ 2 := Real.coe_toNNReal _ (sq_nonneg σ)
  have hsqrt : Real.sqrt (2 * Real.pi * σ ^ 2) = Real.sqrt (2 * Real.pi) * σ := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hσ.le]
  have hpow : ((Real.sqrt (2 * Real.pi) * σ)⁻¹) ^ m =
      (Real.sqrt (2 * Real.pi) * σ) ^ (-(m : ℤ)) := by rw [inv_pow, zpow_neg, zpow_natCast]
  have hterm : ∀ k : Fin m, gaussianPDFReal (μ k) (Real.toNNReal (σ ^ 2)) (x k) =
      (Real.sqrt (2 * Real.pi) * σ)⁻¹ * Real.exp (-(x k - μ k) ^ 2 / (2 * σ ^ 2)) := by
    intro k; rw [gaussianPDFReal_def, hcoe, hsqrt]
  simp_rw [hterm]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hpow,
    ← Real.exp_sum, isotropicGaussianDensity_def]
  congr 2
  rw [norm_sq_eq_sum_sq (x - μ), neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by simp [neg_div]

/-- Coordinate factorization of `isotropicGaussianDensity μ σ` into univariate Gaussian PDFs. -/
theorem isotropicGaussianDensity_eq_prod_gaussianPDFReal {σ : ℝ} (hσ : 0 < σ)
    (μ x : EuclideanSpace ℝ (Fin m)) :
    isotropicGaussianDensity μ σ x =
      ∏ k : Fin m, gaussianPDFReal (μ k) ⟨σ ^ 2, sq_nonneg σ⟩ (x k) := by
  have h := isotropicGaussianDensity_eq_prod_toNNReal hσ μ x
  rwa [Real.toNNReal_of_nonneg (sq_nonneg σ)] at h

/-- Smoothness (`C^n` for any `n`) of `isotropicGaussianDensity μ σ` when `0 < σ`. -/
theorem contDiff_isotropicGaussianDensity {σ : ℝ} (hσ : 0 < σ)
    (μ : EuclideanSpace ℝ (Fin m)) {n : WithTop ℕ∞} :
    ContDiff ℝ n (isotropicGaussianDensity μ σ) :=
  contDiff_const.mul (Real.contDiff_exp.comp
    (((contDiff_id.sub contDiff_const).norm_sq ℝ).neg.div contDiff_const fun _ ↦ by positivity))

private lemma integrable_prod_coord (f : Fin m → ℝ → ℝ)
    (hf : ∀ k : Fin m, Integrable (f k) volume) :
    Integrable (fun x : EuclideanSpace ℝ (Fin m) ↦ ∏ k : Fin m, f k (x k)) volume := by
  let e : EuclideanSpace ℝ (Fin m) ≃ᵐ (Fin m → ℝ) := (MeasurableEquiv.toLp 2 (Fin m → ℝ)).symm
  have he := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin m)
  rw [← he.symm.integrable_comp_emb e.symm.measurableEmbedding, MeasureTheory.volume_pi]
  exact MeasureTheory.Integrable.fintype_prod hf

private lemma integral_prod_coord (f : Fin m → ℝ → ℝ) :
    ∫ x : EuclideanSpace ℝ (Fin m), ∏ k : Fin m, f k (x k) = ∏ k : Fin m, ∫ t : ℝ, f k t := by
  rw [← (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin m)).symm.integral_comp']
  exact MeasureTheory.integral_fintype_prod_volume_eq_prod f

/-- Integrability of `isotropicGaussianDensity μ σ` on `EuclideanSpace ℝ (Fin m)` for `0 < σ`. -/
theorem integrable_isotropicGaussianDensity {σ : ℝ} (hσ : 0 < σ) (μ : EuclideanSpace ℝ (Fin m)) :
    Integrable (isotropicGaussianDensity μ σ) := by
  rw [funext (isotropicGaussianDensity_eq_prod_toNNReal hσ μ)]
  exact integrable_prod_coord _ fun k ↦ integrable_gaussianPDFReal (μ k) (Real.toNNReal (σ ^ 2))

/-- The isotropic Gaussian density integrates to `1` over `EuclideanSpace ℝ (Fin m)`. -/
theorem integral_isotropicGaussianDensity {σ : ℝ} (hσ : 0 < σ) (μ : EuclideanSpace ℝ (Fin m)) :
    ∫ x, isotropicGaussianDensity μ σ x = 1 := by
  have hv : Real.toNNReal (σ ^ 2) ≠ 0 := by simp [hσ.ne']
  simp_rw [isotropicGaussianDensity_eq_prod_toNNReal hσ μ]
  rw [integral_prod_coord]; simp [integral_gaussianPDFReal_eq_one _ hv]

private lemma coord_mul_eq_prod {σ : ℝ} (hσ : 0 < σ) (μ : EuclideanSpace ℝ (Fin m)) (k : Fin m)
    (g : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    g (x k) * isotropicGaussianDensity μ σ x = ∏ j : Fin m,
      (if j = k then g (x j) else 1) * gaussianPDFReal (μ j) (Real.toNNReal (σ ^ 2)) (x j) := by
  rw [Finset.prod_mul_distrib, ← isotropicGaussianDensity_eq_prod_toNNReal hσ μ x]; simp

private lemma integrable_coord_mul {σ : ℝ} (hσ : 0 < σ) (μ : EuclideanSpace ℝ (Fin m)) (k : Fin m)
    (g : ℝ → ℝ) (hg : Integrable g (gaussianReal (μ k) (Real.toNNReal (σ ^ 2)))) :
    Integrable (fun x ↦ g (x k) * isotropicGaussianDensity μ σ x) := by
  have hv : Real.toNNReal (σ ^ 2) ≠ 0 := by simp [hσ.ne']
  rw [funext (coord_mul_eq_prod hσ μ k g)]
  refine integrable_prod_coord
    (fun j t ↦ (if j = k then g t else 1) * gaussianPDFReal (μ j) (Real.toNNReal (σ ^ 2)) t)
    fun j ↦ ?_
  by_cases hjk : j = k
  · subst hjk
    rw [gaussianReal_of_var_ne_zero (μ j) hv,
      integrable_withDensity_iff (measurable_gaussianPDF _ _)
        (ae_of_all _ fun _ ↦ gaussianPDF_lt_top)] at hg
    simpa [toReal_gaussianPDF] using hg
  · simpa [hjk] using integrable_gaussianPDFReal (μ j) (Real.toNNReal (σ ^ 2))

private lemma integral_coord_mul {σ : ℝ} (hσ : 0 < σ) (μ : EuclideanSpace ℝ (Fin m)) (k : Fin m)
    (g : ℝ → ℝ) : ∫ x, g (x k) * isotropicGaussianDensity μ σ x =
      ∫ t, g t ∂(gaussianReal (μ k) (Real.toNNReal (σ ^ 2))) := by
  have hv : Real.toNNReal (σ ^ 2) ≠ 0 := by simp [hσ.ne']
  simp_rw [coord_mul_eq_prod hσ μ k g]
  rw [integral_prod_coord (fun j t ↦
      (if j = k then g t else 1) * gaussianPDFReal (μ j) (Real.toNNReal (σ ^ 2)) t),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
  have herase : ∏ j ∈ Finset.univ.erase k, (∫ t : ℝ, (if j = k then g t else 1) *
      gaussianPDFReal (μ j) (Real.toNNReal (σ ^ 2)) t) = 1 :=
    Finset.prod_eq_one fun j hj ↦ by
      simp [Finset.ne_of_mem_erase hj, integral_gaussianPDFReal_eq_one _ hv]
  rw [herase, mul_one, integral_gaussianReal_eq_integral_smul hv]
  exact integral_congr_ae (ae_of_all _ fun t ↦ by simp [smul_eq_mul, mul_comm])

private lemma integrable_sub_coord {σ : ℝ} (hσ : 0 < σ) (μ : EuclideanSpace ℝ (Fin m)) (c : ℝ)
    (k : Fin m) : Integrable (fun x ↦ (x k - c) * isotropicGaussianDensity μ σ x) :=
  integrable_coord_mul hσ μ k (fun t ↦ t - c)
    (((memLp_id_gaussianReal 1).integrable le_rfl).sub (integrable_const c))

private lemma integrable_sq_sub_coord {σ : ℝ} (hσ : 0 < σ) (μ : EuclideanSpace ℝ (Fin m)) (c : ℝ)
    (k : Fin m) : Integrable (fun x ↦ (x k - c) ^ 2 * isotropicGaussianDensity μ σ x) :=
  integrable_coord_mul hσ μ k (fun t ↦ (t - c) ^ 2)
    (((memLp_id_gaussianReal 2).sub (memLp_const c)).integrable_sq)

private lemma integrable_norm_sub_sq {σ : ℝ} (hσ : 0 < σ) (μ c : EuclideanSpace ℝ (Fin m)) :
    Integrable (fun x ↦ ‖x - c‖ ^ 2 * isotropicGaussianDensity μ σ x) := by
  have heq : (fun x ↦ ‖x - c‖ ^ 2 * isotropicGaussianDensity μ σ x) =
      fun x ↦ ∑ k : Fin m, (x k - c k) ^ 2 * isotropicGaussianDensity μ σ x := by
    ext x; rw [norm_sq_eq_sum_sq (x - c), Finset.sum_mul]; rfl
  rw [heq]; exact integrable_finsetSum Finset.univ fun k _ ↦ integrable_sq_sub_coord hσ μ (c k) k

/-- Centered coordinate first moment of an isotropic Gaussian vanishes. -/
theorem integral_coord_sub_mul_isotropicGaussianDensity {σ : ℝ} (hσ : 0 < σ)
    (μ : EuclideanSpace ℝ (Fin m)) (k : Fin m) :
    ∫ x, (x k - μ k) * isotropicGaussianDensity μ σ x = 0 := by
  rw [integral_coord_mul hσ μ k (fun t ↦ t - μ k)]
  have hid : Integrable (fun t : ℝ ↦ t) (gaussianReal (μ k) (Real.toNNReal (σ ^ 2))) :=
    (memLp_id_gaussianReal 1).integrable le_rfl
  rw [integral_sub hid (integrable_const (μ k))]; simp

/-- Centered coordinate second moment of an isotropic Gaussian equals `σ²`. -/
theorem integral_sq_coord_sub_mul_isotropicGaussianDensity {σ : ℝ} (hσ : 0 < σ)
    (μ : EuclideanSpace ℝ (Fin m)) (k : Fin m) :
    ∫ x, (x k - μ k) ^ 2 * isotropicGaussianDensity μ σ x = σ ^ 2 := by
  rw [integral_coord_mul hσ μ k (fun t ↦ (t - μ k) ^ 2)]
  have hvar := variance_fun_id_gaussianReal (μ := μ k) (v := Real.toNNReal (σ ^ 2))
  rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal] at hvar
  simpa [Real.coe_toNNReal _ (sq_nonneg σ)] using hvar

/-- Expected squared Euclidean distance from the mean under an isotropic Gaussian equals
`m * σ²`. -/
theorem integral_norm_sub_sq_mul_isotropicGaussianDensity {σ : ℝ} (hσ : 0 < σ)
    (μ : EuclideanSpace ℝ (Fin m)) :
    ∫ x, ‖x - μ‖ ^ 2 * isotropicGaussianDensity μ σ x = (m : ℝ) * σ ^ 2 := by
  have heq : (fun x ↦ ‖x - μ‖ ^ 2 * isotropicGaussianDensity μ σ x) =
      fun x ↦ ∑ k : Fin m, (x k - μ k) ^ 2 * isotropicGaussianDensity μ σ x := by
    ext x; rw [norm_sq_eq_sum_sq (x - μ), Finset.sum_mul]; rfl
  rw [heq, integral_finsetSum Finset.univ (fun k _ ↦ integrable_sq_sub_coord hσ μ (μ k) k)]
  simp [integral_sq_coord_sub_mul_isotropicGaussianDensity hσ μ]

end IsotropicGaussianDensity

section DifferentialOperators

variable {m : ℕ}

private lemma hasFDerivAt_log_isotropicGaussianDensity {σ : ℝ} (hσ : 0 < σ)
    (μ x : EuclideanSpace ℝ (Fin m)) :
    HasFDerivAt (fun y ↦ Real.log (isotropicGaussianDensity μ σ y))
      (-(σ ^ 2)⁻¹ • innerSL ℝ (x - μ)) x := by
  let c₀ : ℝ := Real.log ((Real.sqrt (2 * Real.pi) * σ) ^ (-(m : ℤ)))
  have hlog_eq : (fun y ↦ Real.log (isotropicGaussianDensity μ σ y)) =
      fun y ↦ c₀ + (-(2 * σ ^ 2)⁻¹) * ‖y - μ‖ ^ 2 := by
    ext y
    have hc : (Real.sqrt (2 * Real.pi) * σ) ^ (-(m : ℤ)) ≠ 0 := by positivity
    rw [isotropicGaussianDensity_def, Real.log_mul hc (Real.exp_ne_zero _), Real.log_exp]; ring
  rw [hlog_eq]
  have hsub : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin m) ↦ y - μ)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m))) x := (hasFDerivAt_id x).sub_const μ
  refine ((hsub.norm_sq.const_mul (-(2 * σ ^ 2)⁻¹)).const_add c₀).congr_fderiv ?_
  ext v
  simp only [ContinuousLinearMap.comp_id, smul_apply, innerSL_apply_apply, nsmul_eq_mul,
    Nat.cast_ofNat, smul_eq_mul]
  field_simp [hσ.ne']

/-- Score function (log-density gradient) of an isotropic Gaussian:
`∇ₓ log p(x) = -(σ²)⁻¹ • (x - μ)`. -/
theorem gradLogDensity_isotropicGaussianDensity {σ : ℝ} (hσ : 0 < σ)
    (μ x : EuclideanSpace ℝ (Fin m)) :
    gradLogDensity (isotropicGaussianDensity μ σ) x = -(σ ^ 2)⁻¹ • (x - μ) := by
  ext k
  rw [gradLogDensity_apply, (hasFDerivAt_log_isotropicGaussianDensity hσ μ x).fderiv]
  simp [innerSL_apply_apply]

/-- Log-density Laplacian of an isotropic Gaussian: `Δₓ log p(x) = -m / σ²`. -/
theorem laplacianLogDensity_isotropicGaussianDensity {σ : ℝ} (hσ : 0 < σ)
    (μ x : EuclideanSpace ℝ (Fin m)) :
    laplacianLogDensity (isotropicGaussianDensity μ σ) x = -(m : ℝ) / σ ^ 2 := by
  rw [laplacianLogDensity_def]
  have hterm : ∀ k : Fin m, fderiv ℝ (fun y ↦
      fderiv ℝ (fun z ↦ Real.log (isotropicGaussianDensity μ σ z)) y (coordVec k)) x (coordVec k) =
        -(σ ^ 2)⁻¹ := by
    intro k
    let projk : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ := EuclideanSpace.proj k
    have hfn : (fun y ↦
        fderiv ℝ (fun z ↦ Real.log (isotropicGaussianDensity μ σ z)) y (coordVec k)) =
        fun y ↦ -(σ ^ 2)⁻¹ * (projk y - μ k) := by
      ext y; rw [(hasFDerivAt_log_isotropicGaussianDensity hσ μ y).fderiv]
      simp [projk, innerSL_apply_apply]
    rw [hfn, ((projk.hasFDerivAt.sub_const (μ k)).const_mul (-(σ ^ 2)⁻¹)).fderiv]; simp [projk]
  simp_rw [hterm]; simp [div_eq_mul_inv]

/-- Closed-form Hyvärinen score of an isotropic Gaussian density:
`S_H(x, p) = ‖x - μ‖² / (2 σ⁴) - m / σ²`. -/
theorem hyvarinenScore_isotropicGaussianDensity {σ : ℝ} (hσ : 0 < σ)
    (μ x : EuclideanSpace ℝ (Fin m)) :
    hyvarinenScore (isotropicGaussianDensity μ σ) x =
      ‖x - μ‖ ^ 2 / (2 * σ ^ 4) - (m : ℝ) / σ ^ 2 := by
  rw [hyvarinenScore_def, gradLogDensity_isotropicGaussianDensity hσ μ x,
    laplacianLogDensity_isotropicGaussianDensity hσ μ x, norm_smul, Real.norm_eq_abs,
    abs_neg, abs_of_pos (inv_pos.mpr (sq_pos_of_pos hσ))]
  field_simp [hσ.ne']; ring

end DifferentialOperators

section FisherDivergence

variable {m : ℕ}

private lemma hasFDerivAt_isotropicGaussianDensity {σ : ℝ} (hσ : 0 < σ)
    (μ x : EuclideanSpace ℝ (Fin m)) :
    HasFDerivAt (isotropicGaussianDensity μ σ)
      ((-(σ ^ 2)⁻¹ * isotropicGaussianDensity μ σ x) • innerSL ℝ (x - μ)) x := by
  have hsub : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin m) ↦ y - μ)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m))) x := (hasFDerivAt_id x).sub_const μ
  have hquad := (hsub.norm_sq.const_mul (-(2 * σ ^ 2)⁻¹)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y : EuclideanSpace ℝ (Fin m) ↦ by
      change -‖y - μ‖ ^ 2 / (2 * σ ^ 2) = -(2 * σ ^ 2)⁻¹ * ‖y - μ‖ ^ 2; ring)
  have hexp := (Real.hasDerivAt_exp (-‖x - μ‖ ^ 2 / (2 * σ ^ 2))).comp_hasFDerivAt x hquad
  refine (hexp.const_mul ((Real.sqrt (2 * Real.pi) * σ) ^ (-(m : ℤ)))).congr_fderiv ?_
  ext v
  simp only [ContinuousLinearMap.comp_id, smul_apply, innerSL_apply_apply, nsmul_eq_mul,
    Nat.cast_ofNat, smul_eq_mul, isotropicGaussianDensity_def]
  field_simp [hσ.ne']

private lemma tendsto_gaussian_boundaryFlux {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (μ₁ μ₂ : EuclideanSpace ℝ (Fin m)) :
    Tendsto (fun x ↦ isotropicGaussianDensity μ₁ σ₁ x •
      gradLogDensity (isotropicGaussianDensity μ₂ σ₂) x)
      (cocompact (EuclideanSpace ℝ (Fin m))) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  let c₁ : ℝ := (Real.sqrt (2 * Real.pi) * σ₁) ^ (-(m : ℤ))
  let u : EuclideanSpace ℝ (Fin m) → ℝ := fun x ↦ ‖x - μ₁‖ ^ 2 / (2 * σ₁ ^ 2)
  have hr_top : Tendsto (fun x : EuclideanSpace ℝ (Fin m) ↦ ‖x - μ₁‖)
      (cocompact (EuclideanSpace ℝ (Fin m))) atTop :=
    tendsto_atTop_mono (fun x ↦ norm_sub_norm_le x μ₁)
      (tendsto_norm_cocompact_atTop.atTop_add tendsto_const_nhds)
  have hu_top : Tendsto u (cocompact (EuclideanSpace ℝ (Fin m))) atTop := by
    simpa [u, sq, div_eq_inv_mul] using Tendsto.const_mul_atTop
      (inv_pos.mpr (by positivity : 0 < 2 * σ₁ ^ 2)) (hr_top.atTop_mul_atTop₀ hr_top)
  let B : EuclideanSpace ℝ (Fin m) → ℝ := fun x ↦ c₁ * (σ₂ ^ 2)⁻¹ *
    ((2 * σ₁ ^ 2) * (u x ^ (1 : ℕ) * Real.exp (-u x)) +
      (1 + ‖μ₁ - μ₂‖) * (u x ^ (0 : ℕ) * Real.exp (-u x)))
  have hB_zero : Tendsto B (cocompact (EuclideanSpace ℝ (Fin m))) (𝓝 0) := by
    have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hu_top
    have h0 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0).comp hu_top
    simpa [B] using ((h1.const_mul (2 * σ₁ ^ 2)).add
      (h0.const_mul (1 + ‖μ₁ - μ₂‖))).const_mul (c₁ * (σ₂ ^ 2)⁻¹)
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun x ↦ ?_) hB_zero
  rw [gradLogDensity_isotropicGaussianDensity hσ₂ μ₂ x, norm_smul, norm_smul,
    Real.norm_of_nonneg (isotropicGaussianDensity_nonneg hσ₁ μ₁ x), Real.norm_eq_abs,
    abs_neg, abs_of_pos (inv_pos.mpr (sq_pos_of_pos hσ₂)), isotropicGaussianDensity_def]
  have htri : ‖x - μ₂‖ ≤ ‖x - μ₁‖ + ‖μ₁ - μ₂‖ := by simpa using norm_add_le (x - μ₁) (μ₁ - μ₂)
  have hr_le : ‖x - μ₁‖ ≤ (2 * σ₁ ^ 2) * u x + 1 := by
    have hu_eq : (2 * σ₁ ^ 2) * u x = ‖x - μ₁‖ ^ 2 := by dsimp [u]; field_simp [hσ₁.ne']
    nlinarith
  have hexp_eq : Real.exp (-‖x - μ₁‖ ^ 2 / (2 * σ₁ ^ 2)) = Real.exp (-u x) := by
    dsimp [u]; rw [neg_div]
  calc c₁ * Real.exp (-‖x - μ₁‖ ^ 2 / (2 * σ₁ ^ 2)) * ((σ₂ ^ 2)⁻¹ * ‖x - μ₂‖)
      = c₁ * (σ₂ ^ 2)⁻¹ * (‖x - μ₂‖ * Real.exp (-u x)) := by rw [hexp_eq]; ring
    _ ≤ c₁ * (σ₂ ^ 2)⁻¹ * (((2 * σ₁ ^ 2) * u x + 1 + ‖μ₁ - μ₂‖) * Real.exp (-u x)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_nonneg _)) (by positivity)
    _ = B x := by dsimp [B]; ring

/-- Any pair of non-degenerate isotropic Gaussian densities satisfies `HasHyvarinenRegularity`. -/
theorem hasHyvarinenRegularity_isotropicGaussianDensity {σ₁ σ₂ : ℝ}
    (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (μ₁ μ₂ : EuclideanSpace ℝ (Fin m)) :
    HasHyvarinenRegularity (isotropicGaussianDensity μ₁ σ₁) (isotropicGaussianDensity μ₂ σ₂) where
  pos_p := isotropicGaussianDensity_pos hσ₁ μ₁
  pos_q := isotropicGaussianDensity_pos hσ₂ μ₂
  contDiff_p := contDiff_isotropicGaussianDensity hσ₁ μ₁
  differentiable_q := fun _ ↦
    (contDiff_isotropicGaussianDensity hσ₂ μ₂ (n := 1)).contDiffAt.differentiableAt one_ne_zero
  differentiable_gradLog_q := by
    rw [funext (gradLogDensity_isotropicGaussianDensity hσ₂ μ₂)]
    exact (differentiable_id.sub (differentiable_const μ₂)).const_smul (-(σ₂ ^ 2)⁻¹)
  integrable_sqNorm_gradLog_p := by
    have heq : (fun x ↦ ‖gradLogDensity (isotropicGaussianDensity μ₁ σ₁) x‖ ^ 2 *
        isotropicGaussianDensity μ₁ σ₁ x) =
        fun x ↦ (σ₁ ^ 4)⁻¹ * (‖x - μ₁‖ ^ 2 * isotropicGaussianDensity μ₁ σ₁ x) := by
      ext x; rw [gradLogDensity_isotropicGaussianDensity hσ₁ μ₁ x, norm_smul, Real.norm_eq_abs,
        abs_neg, abs_of_pos (inv_pos.mpr (sq_pos_of_pos hσ₁))]; ring
    rw [heq]; exact (integrable_norm_sub_sq hσ₁ μ₁ μ₁).const_mul _
  integrable_sqNorm_gradLog_q := by
    have heq : (fun x ↦ ‖gradLogDensity (isotropicGaussianDensity μ₂ σ₂) x‖ ^ 2 *
        isotropicGaussianDensity μ₁ σ₁ x) =
        fun x ↦ (σ₂ ^ 4)⁻¹ * (‖x - μ₂‖ ^ 2 * isotropicGaussianDensity μ₁ σ₁ x) := by
      ext x; rw [gradLogDensity_isotropicGaussianDensity hσ₂ μ₂ x, norm_smul, Real.norm_eq_abs,
        abs_neg, abs_of_pos (inv_pos.mpr (sq_pos_of_pos hσ₂))]; ring
    rw [heq]; exact (integrable_norm_sub_sq hσ₁ μ₁ μ₂).const_mul _
  integrable_laplacianLog_q := by
    have heq : (fun x ↦ laplacianLogDensity (isotropicGaussianDensity μ₂ σ₂) x *
        isotropicGaussianDensity μ₁ σ₁ x) =
        fun x ↦ (-(m : ℝ) / σ₂ ^ 2) * isotropicGaussianDensity μ₁ σ₁ x := by
      ext x; rw [laplacianLogDensity_isotropicGaussianDensity hσ₂ μ₂ x]
    rw [heq]; exact (integrable_isotropicGaussianDensity hσ₁ μ₁).const_mul _
  integrable_fluxDeriv k := by
    let projk : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ := EuclideanSpace.proj k
    have hfn : (fun x ↦ fderiv ℝ (fun y ↦ isotropicGaussianDensity μ₁ σ₁ y *
        fderiv ℝ (fun z ↦ Real.log (isotropicGaussianDensity μ₂ σ₂ z)) y (coordVec k))
        x (coordVec k)) = fun x ↦ -(σ₂ ^ 2)⁻¹ * isotropicGaussianDensity μ₁ σ₁ x +
          (σ₁ ^ 2 * σ₂ ^ 2)⁻¹ * ((x k - μ₁ k) ^ 2 * isotropicGaussianDensity μ₁ σ₁ x +
            (μ₁ k - μ₂ k) * ((x k - μ₁ k) * isotropicGaussianDensity μ₁ σ₁ x)) := by
      ext x
      have hinner : (fun y ↦ isotropicGaussianDensity μ₁ σ₁ y *
          fderiv ℝ (fun z ↦ Real.log (isotropicGaussianDensity μ₂ σ₂ z)) y (coordVec k)) =
          fun y ↦ isotropicGaussianDensity μ₁ σ₁ y * (-(σ₂ ^ 2)⁻¹ * (projk y - μ₂ k)) := by
        ext y; rw [(hasFDerivAt_log_isotropicGaussianDensity hσ₂ μ₂ y).fderiv]
        simp [projk, innerSL_apply_apply]
      rw [hinner, ((hasFDerivAt_isotropicGaussianDensity hσ₁ μ₁ x).fun_mul
        ((projk.hasFDerivAt.sub_const (μ₂ k)).const_mul (-(σ₂ ^ 2)⁻¹))).fderiv]
      simp only [projk, add_apply, FunLike.coe_smul, Pi.smul_apply, PiLp.proj_apply,
        PiLp.sub_apply, coordVec_apply, ↓reduceIte, innerSL_apply_apply, inner_coordVec_right,
        smul_eq_mul]
      ring
    rw [hfn]
    exact ((integrable_isotropicGaussianDensity hσ₁ μ₁).const_mul _).add
      (((integrable_sq_sub_coord hσ₁ μ₁ (μ₁ k) k).add
        ((integrable_sub_coord hσ₁ μ₁ (μ₁ k) k).const_mul _)).const_mul _)
  tendsto_boundaryFlux := tendsto_gaussian_boundaryFlux hσ₁ hσ₂ μ₁ μ₂

/-- **Closed-form Fisher divergence between two isotropic Gaussian densities**:
`D_F(𝓝(μ₁, σ₁² I_m) ‖ 𝓝(μ₂, σ₂² I_m)) = ‖μ₁ - μ₂‖² / (2 σ₂⁴) + m σ₁² ((σ₂²)⁻¹ - (σ₁²)⁻¹)² / 2`. -/
theorem fisherDivergence_isotropicGaussianDensity {σ₁ σ₂ : ℝ}
    (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (μ₁ μ₂ : EuclideanSpace ℝ (Fin m)) :
    fisherDivergence (isotropicGaussianDensity μ₁ σ₁) (isotropicGaussianDensity μ₂ σ₂) =
      ‖μ₁ - μ₂‖ ^ 2 / (2 * σ₂ ^ 4) +
        (m : ℝ) * σ₁ ^ 2 * ((σ₂ ^ 2)⁻¹ - (σ₁ ^ 2)⁻¹) ^ 2 / 2 := by
  let p := isotropicGaussianDensity μ₁ σ₁
  let α : ℝ := (σ₂ ^ 2)⁻¹ - (σ₁ ^ 2)⁻¹
  let w : EuclideanSpace ℝ (Fin m) := (σ₂ ^ 2)⁻¹ • (μ₁ - μ₂)
  let f₁ : EuclideanSpace ℝ (Fin m) → ℝ := fun x ↦ (1 / 2 : ℝ) * α ^ 2 * (‖x - μ₁‖ ^ 2 * p x)
  let f₂ : EuclideanSpace ℝ (Fin m) → ℝ := fun x ↦ α * ∑ k : Fin m, w k * ((x k - μ₁ k) * p x)
  let f₃ : EuclideanSpace ℝ (Fin m) → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2 * p x
  have hpt : (fun x ↦ (1 / 2 : ℝ) *
      ‖gradLogDensity p x - gradLogDensity (isotropicGaussianDensity μ₂ σ₂) x‖ ^ 2 * p x) =
      fun x ↦ (f₁ x + f₂ x) + f₃ x := by
    ext x
    have hdiff : gradLogDensity p x - gradLogDensity (isotropicGaussianDensity μ₂ σ₂) x =
        α • (x - μ₁) + w := by
      dsimp [p, α, w]
      rw [gradLogDensity_isotropicGaussianDensity hσ₁ μ₁ x,
        gradLogDensity_isotropicGaussianDensity hσ₂ μ₂ x]
      ext k; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have hinner : ⟪α • (x - μ₁), w⟫_ℝ = α * ∑ k : Fin m, w k * (x k - μ₁ k) := by
      rw [real_inner_smul_left, PiLp.inner_apply]
      exact congrArg (α * ·) (Finset.sum_congr rfl fun k _ ↦ by simp)
    rw [hdiff, norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hinner,
      Finset.mul_sum]
    have hsum : (∑ k : Fin m, α * (w k * (x k - μ₁ k))) * p x =
        α * ∑ k : Fin m, w k * ((x k - μ₁ k) * p x) := by
      rw [Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    dsimp [f₁, f₂, f₃]; linarith [hsum]
  have hint1 : Integrable f₁ := (integrable_norm_sub_sq hσ₁ μ₁ μ₁).const_mul _
  have hint2 : Integrable f₂ := (integrable_finsetSum Finset.univ fun k _ ↦
    (integrable_sub_coord hσ₁ μ₁ (μ₁ k) k).const_mul (w k)).const_mul α
  have hint3 : Integrable f₃ := (integrable_isotropicGaussianDensity hσ₁ μ₁).const_mul _
  have hint12 : Integrable (fun x ↦ f₁ x + f₂ x) := hint1.add hint2
  rw [fisherDivergence_def]
  change ∫ x, (1 / 2 : ℝ) *
    ‖gradLogDensity p x - gradLogDensity (isotropicGaussianDensity μ₂ σ₂) x‖ ^ 2 * p x = _
  rw [hpt, integral_add hint12 hint3, integral_add hint1 hint2]
  have hi1 : ∫ x, f₁ x = (1 / 2 : ℝ) * α ^ 2 * ((m : ℝ) * σ₁ ^ 2) := by
    dsimp [f₁]; rw [integral_const_mul, integral_norm_sub_sq_mul_isotropicGaussianDensity hσ₁ μ₁]
  have hi2 : ∫ x, f₂ x = 0 := by
    dsimp only [f₂]; rw [integral_const_mul, integral_finsetSum Finset.univ
      (fun k _ ↦ (integrable_sub_coord hσ₁ μ₁ (μ₁ k) k).const_mul (w k))]
    exact mul_eq_zero_of_right α (Finset.sum_eq_zero fun k _ ↦ by
      rw [integral_const_mul, integral_coord_sub_mul_isotropicGaussianDensity hσ₁ μ₁ k, mul_zero])
  have hi3 : ∫ x, f₃ x = ‖μ₁ - μ₂‖ ^ 2 / (2 * σ₂ ^ 4) := by
    dsimp [f₃, w]
    rw [integral_const_mul, integral_isotropicGaussianDensity hσ₁ μ₁, mul_one, norm_smul,
      Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (sq_pos_of_pos hσ₂))]
    field_simp [hσ₂.ne']
  rw [hi1, hi2, hi3]; dsimp [α]; ring

/-- Equal-scale specialization of Fisher divergence between isotropic Gaussians. -/
@[simp]
theorem fisherDivergence_isotropicGaussianDensity_same_scale {σ : ℝ} (hσ : 0 < σ)
    (μ₁ μ₂ : EuclideanSpace ℝ (Fin m)) :
    fisherDivergence (isotropicGaussianDensity μ₁ σ) (isotropicGaussianDensity μ₂ σ) =
      ‖μ₁ - μ₂‖ ^ 2 / (2 * σ ^ 4) := by
  rw [fisherDivergence_isotropicGaussianDensity hσ hσ μ₁ μ₂]; simp

/-- For `0 < m`, Fisher divergence between two isotropic Gaussians is positive iff parameters
differ. -/
theorem fisherDivergence_isotropicGaussianDensity_pos_iff (hm : 0 < m) {σ₁ σ₂ : ℝ}
    (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (μ₁ μ₂ : EuclideanSpace ℝ (Fin m)) :
    0 < fisherDivergence (isotropicGaussianDensity μ₁ σ₁) (isotropicGaussianDensity μ₂ σ₂) ↔
      μ₁ ≠ μ₂ ∨ σ₁ ≠ σ₂ := by
  rw [fisherDivergence_isotropicGaussianDensity hσ₁ hσ₂ μ₁ μ₂]
  refine ⟨fun hpos ↦ ?_, fun hne ↦ ?_⟩
  · by_contra hnot; push Not at hnot; rcases hnot with ⟨rfl, rfl⟩; simp at hpos
  · have ht1 : 0 ≤ ‖μ₁ - μ₂‖ ^ 2 / (2 * σ₂ ^ 4) := by positivity
    have ht2 : 0 ≤ (m : ℝ) * σ₁ ^ 2 * ((σ₂ ^ 2)⁻¹ - (σ₁ ^ 2)⁻¹) ^ 2 / 2 := by positivity
    rcases hne with hμ | hσ
    · have hnorm : 0 < ‖μ₁ - μ₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hμ)
      have ht1_pos : 0 < ‖μ₁ - μ₂‖ ^ 2 / (2 * σ₂ ^ 4) := by positivity
      linarith
    · have hsq_ne : σ₁ ^ 2 ≠ σ₂ ^ 2 := fun hsq ↦ hσ ((sq_eq_sq₀ hσ₁.le hσ₂.le).mp hsq)
      have hinv_ne : (σ₂ ^ 2)⁻¹ - (σ₁ ^ 2)⁻¹ ≠ 0 :=
        sub_ne_zero.mpr fun hinv ↦ hsq_ne.symm (inv_inj.mp hinv)
      have hdiff_pos : 0 < ((σ₂ ^ 2)⁻¹ - (σ₁ ^ 2)⁻¹) ^ 2 := sq_pos_of_ne_zero hinv_ne
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
      have ht2_pos : 0 < (m : ℝ) * σ₁ ^ 2 * ((σ₂ ^ 2)⁻¹ - (σ₁ ^ 2)⁻¹) ^ 2 / 2 := by positivity
      linarith

end FisherDivergence

section MeasureProperness

variable {m : ℕ}

/-- The isotropic Gaussian probability measure `𝓝(μ, σ² I_m)` on `EuclideanSpace ℝ (Fin m)`
with Lebesgue density `isotropicGaussianDensity μ σ`. -/
noncomputable def isotropicGaussianMeasure (μ : EuclideanSpace ℝ (Fin m)) (σ : ℝ) :
    Measure (EuclideanSpace ℝ (Fin m)) :=
  volume.withDensity (fun x ↦ ENNReal.ofReal (isotropicGaussianDensity μ σ x))

/-- Definitional unfolding of `isotropicGaussianMeasure`. -/
lemma isotropicGaussianMeasure_def (μ : EuclideanSpace ℝ (Fin m)) (σ : ℝ) :
    isotropicGaussianMeasure μ σ =
      volume.withDensity (fun x ↦ ENNReal.ofReal (isotropicGaussianDensity μ σ x)) := by rfl

/-- For `0 < σ`, `isotropicGaussianMeasure μ σ` is a probability measure. -/
theorem isProbabilityMeasure_isotropicGaussianMeasure {σ : ℝ} (hσ : 0 < σ)
    (μ : EuclideanSpace ℝ (Fin m)) : IsProbabilityMeasure (isotropicGaussianMeasure μ σ) := by
  refine ⟨?_⟩
  rw [isotropicGaussianMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_isotropicGaussianDensity hσ μ)
      (ae_of_all _ (isotropicGaussianDensity_nonneg hσ μ)),
    integral_isotropicGaussianDensity hσ μ, ENNReal.ofReal_one]

/-- Bochner expectation under `isotropicGaussianMeasure μ σ` against `isotropicGaussianDensity`. -/
theorem integral_isotropicGaussianMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {σ : ℝ} (hσ : 0 < σ) (μ : EuclideanSpace ℝ (Fin m)) (g : EuclideanSpace ℝ (Fin m) → E) :
    ∫ x, g x ∂(isotropicGaussianMeasure μ σ) = ∫ x, isotropicGaussianDensity μ σ x • g x := by
  have hmeas : Measurable (fun x ↦ ENNReal.ofReal (isotropicGaussianDensity μ σ x)) :=
    (contDiff_isotropicGaussianDensity hσ μ (n := 0)).continuous.measurable.ennreal_ofReal
  rw [isotropicGaussianMeasure_def,
    integral_withDensity_eq_integral_toReal_smul hmeas (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only; rw [ENNReal.toReal_ofReal (isotropicGaussianDensity_nonneg hσ μ x)]

/-- Parameter identifiability of `isotropicGaussianMeasure` in positive dimension `0 < m`. -/
theorem isotropicGaussianMeasure_eq_iff (hm : 0 < m) {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (μ₁ μ₂ : EuclideanSpace ℝ (Fin m)) :
    isotropicGaussianMeasure μ₁ σ₁ = isotropicGaussianMeasure μ₂ σ₂ ↔ μ₁ = μ₂ ∧ σ₁ = σ₂ := by
  refine ⟨fun hP ↦ ?_, by rintro ⟨rfl, rfl⟩; rfl⟩
  have hcoord : ∀ {σ : ℝ}, 0 < σ → ∀ (μ : EuclideanSpace ℝ (Fin m)) (k : Fin m),
      ∫ x, x k ∂(isotropicGaussianMeasure μ σ) = μ k := fun {σ} hσ μ k ↦ by
    rw [integral_isotropicGaussianMeasure hσ μ]
    have hsplit : (fun x : EuclideanSpace ℝ (Fin m) ↦ isotropicGaussianDensity μ σ x • x k) =
        fun x ↦ (x k - μ k) * isotropicGaussianDensity μ σ x +
          μ k * isotropicGaussianDensity μ σ x := by ext x; simp [smul_eq_mul]; ring
    rw [hsplit, integral_add (integrable_sub_coord hσ μ (μ k) k)
      ((integrable_isotropicGaussianDensity hσ μ).const_mul (μ k)),
      integral_coord_sub_mul_isotropicGaussianDensity hσ μ k, integral_const_mul,
      integral_isotropicGaussianDensity hσ μ]; ring
  have hμ : μ₁ = μ₂ := by ext k; rw [← hcoord hσ₁ μ₁ k, ← hcoord hσ₂ μ₂ k, hP]
  subst hμ
  have hvar : ∀ {σ : ℝ}, 0 < σ →
      ∫ x, ‖x - μ₁‖ ^ 2 ∂(isotropicGaussianMeasure μ₁ σ) = (m : ℝ) * σ ^ 2 := fun hσ ↦ by
    rw [integral_isotropicGaussianMeasure hσ μ₁]
    simpa [smul_eq_mul, mul_comm] using integral_norm_sub_sq_mul_isotropicGaussianDensity hσ μ₁
  have hsq_eq : (m : ℝ) * σ₁ ^ 2 = (m : ℝ) * σ₂ ^ 2 := by rw [← hvar hσ₁, ← hvar hσ₂, hP]
  exact ⟨rfl, (sq_eq_sq₀ hσ₁.le hσ₂.le).mp (mul_left_cancel₀ (Nat.cast_ne_zero.mpr hm.ne') hsq_eq)⟩

/-- The family `{𝓝(μ, σ² I_m) : μ ∈ ℝ^m, σ > 0}` of non-degenerate isotropic Gaussian measures. -/
def isotropicGaussianFamily (m : ℕ) : Set (Measure (EuclideanSpace ℝ (Fin m))) :=
  {P | ∃ (μ : EuclideanSpace ℝ (Fin m)) (σ : ℝ), 0 < σ ∧ P = isotropicGaussianMeasure μ σ}

/-- Definitional unfolding of `isotropicGaussianFamily`. -/
lemma isotropicGaussianFamily_def (m : ℕ) : isotropicGaussianFamily m =
    {P | ∃ (μ : EuclideanSpace ℝ (Fin m)) (σ : ℝ), 0 < σ ∧ P = isotropicGaussianMeasure μ σ} := by
  rfl

@[simp]
theorem mem_isotropicGaussianFamily_iff {P : Measure (EuclideanSpace ℝ (Fin m))} :
    P ∈ isotropicGaussianFamily m ↔
      ∃ (μ : EuclideanSpace ℝ (Fin m)) (σ : ℝ), 0 < σ ∧ P = isotropicGaussianMeasure μ σ := by rfl

/-- Every `isotropicGaussianMeasure μ σ` with `0 < σ` belongs to `isotropicGaussianFamily m`. -/
theorem isotropicGaussianMeasure_mem_isotropicGaussianFamily {σ : ℝ} (hσ : 0 < σ)
    (μ : EuclideanSpace ℝ (Fin m)) : isotropicGaussianMeasure μ σ ∈ isotropicGaussianFamily m :=
  ⟨μ, σ, hσ, rfl⟩

/-- The measure-indexed Hyvärinen scoring rule on `EuclideanSpace ℝ (Fin m)`, evaluating
`hyvarinenScore q x` whenever `Q` admits a continuous strictly positive Lebesgue density `q`. -/
noncomputable def hyvarinenScoringRule (x : EuclideanSpace ℝ (Fin m))
    (Q : Measure (EuclideanSpace ℝ (Fin m))) : ℝ :=
  @dite ℝ
    (∃ q : EuclideanSpace ℝ (Fin m) → ℝ,
      Continuous q ∧ (∀ y, 0 < q y) ∧ Q = volume.withDensity (fun y ↦ ENNReal.ofReal (q y)))
    (Classical.propDecidable _) (fun h ↦ hyvarinenScore h.choose x) (fun _ ↦ 0)

/-- Definitional unfolding of `hyvarinenScoringRule`. -/
lemma hyvarinenScoringRule_def (x : EuclideanSpace ℝ (Fin m))
    (Q : Measure (EuclideanSpace ℝ (Fin m))) :
    hyvarinenScoringRule x Q = @dite ℝ
      (∃ q : EuclideanSpace ℝ (Fin m) → ℝ,
        Continuous q ∧ (∀ y, 0 < q y) ∧ Q = volume.withDensity (fun y ↦ ENNReal.ofReal (q y)))
      (Classical.propDecidable _) (fun h ↦ hyvarinenScore h.choose x) (fun _ ↦ 0) := by rfl

private lemma eq_of_continuous_pos_withDensity_eq {q₁ q₂ : EuclideanSpace ℝ (Fin m) → ℝ}
    (hq₁_cont : Continuous q₁) (hq₂_cont : Continuous q₂)
    (hq₁_pos : ∀ y, 0 < q₁ y) (hq₂_pos : ∀ y, 0 < q₂ y)
    (heq : volume.withDensity (fun y ↦ ENNReal.ofReal (q₁ y)) =
      volume.withDensity (fun y ↦ ENNReal.ofReal (q₂ y))) : q₁ = q₂ := by
  have hae : (fun y ↦ ENNReal.ofReal (q₁ y)) =ᵐ[volume] fun y ↦ ENNReal.ofReal (q₂ y) :=
    (withDensity_eq_iff_of_sigmaFinite hq₁_cont.measurable.ennreal_ofReal.aemeasurable
      hq₂_cont.measurable.ennreal_ofReal.aemeasurable).mp heq
  have hae_real : q₁ =ᵐ[volume] q₂ := by
    filter_upwards [hae] with y hy
    have hto := congrArg ENNReal.toReal hy
    rwa [ENNReal.toReal_ofReal (hq₁_pos y).le, ENNReal.toReal_ofReal (hq₂_pos y).le] at hto
  exact (hq₁_cont.ae_eq_iff_eq volume hq₂_cont).mp hae_real

/-- On any measure generated by a continuous strictly positive density `q`, `hyvarinenScoringRule`
evaluates to `hyvarinenScore q x`. -/
theorem hyvarinenScoringRule_withDensity_ofReal {q : EuclideanSpace ℝ (Fin m) → ℝ}
    (hq_cont : Continuous q) (hq_pos : ∀ y, 0 < q y) (x : EuclideanSpace ℝ (Fin m)) :
    hyvarinenScoringRule x (volume.withDensity (fun y ↦ ENNReal.ofReal (q y))) =
      hyvarinenScore q x := by
  have hex : ∃ q' : EuclideanSpace ℝ (Fin m) → ℝ, Continuous q' ∧ (∀ y, 0 < q' y) ∧
      volume.withDensity (fun y ↦ ENNReal.ofReal (q y)) =
        volume.withDensity (fun y ↦ ENNReal.ofReal (q' y)) := ⟨q, hq_cont, hq_pos, rfl⟩
  rw [hyvarinenScoringRule_def, dite_eq_left_of_eq_true (eq_true hex)]
  rcases hex.choose_spec with ⟨hc_cont, hc_pos, hc_eq⟩
  rw [eq_of_continuous_pos_withDensity_eq hc_cont hq_cont hc_pos hq_pos hc_eq.symm]

/-- Evaluation of `hyvarinenScoringRule` on `isotropicGaussianMeasure μ σ` (`0 < σ`). -/
@[simp]
theorem hyvarinenScoringRule_isotropicGaussianMeasure {σ : ℝ} (hσ : 0 < σ)
    (μ x : EuclideanSpace ℝ (Fin m)) :
    hyvarinenScoringRule x (isotropicGaussianMeasure μ σ) =
      hyvarinenScore (isotropicGaussianDensity μ σ) x :=
  hyvarinenScoringRule_withDensity_ofReal
    (contDiff_isotropicGaussianDensity hσ μ (n := 0)).continuous
    (isotropicGaussianDensity_pos hσ μ) x

/-- **Strict properness of the Hyvärinen scoring rule on the isotropic Gaussian family**. -/
theorem isStrictlyProperScoringRule_hyvarinen_isotropicGaussian :
    IsStrictlyProperMeasureScoringRule (hyvarinenScoringRule (m := m))
      (isotropicGaussianFamily m) := by
  rw [isStrictlyProperMeasureScoringRule_iff]
  refine ⟨fun P hP Q hQ ↦ ?_, fun P hP Q hQ hPQ ↦ ?_⟩
  · rcases hP with ⟨μ₁, σ₁, hσ₁, rfl⟩; rcases hQ with ⟨μ₂, σ₂, hσ₂, rfl⟩
    simp_rw [integral_isotropicGaussianMeasure hσ₁ μ₁,
      hyvarinenScoringRule_isotropicGaussianMeasure hσ₁ μ₁,
      hyvarinenScoringRule_isotropicGaussianMeasure hσ₂ μ₂, smul_eq_mul, mul_comm]
    exact (hasHyvarinenRegularity_isotropicGaussianDensity hσ₁ hσ₁ μ₁ μ₁).integral_hyvarinenScore_le
      (hasHyvarinenRegularity_isotropicGaussianDensity hσ₁ hσ₂ μ₁ μ₂)
  · rcases hP with ⟨μ₁, σ₁, hσ₁, rfl⟩; rcases hQ with ⟨μ₂, σ₂, hσ₂, rfl⟩
    have hm : 0 < m := by
      refine Nat.pos_of_ne_zero fun hm0 ↦ hPQ ?_
      subst hm0; simp only [isotropicGaussianMeasure_def]; congr 1; ext x
      simp [isotropicGaussianDensity_def, Subsingleton.elim (x - μ₁) 0,
        Subsingleton.elim (x - μ₂) 0]
    have hparam_ne : μ₁ ≠ μ₂ ∨ σ₁ ≠ σ₂ := by
      by_contra hnot; push Not at hnot; rcases hnot with ⟨rfl, rfl⟩; exact hPQ rfl
    have hDF_pos := (fisherDivergence_isotropicGaussianDensity_pos_iff hm hσ₁ hσ₂ μ₁ μ₂).mpr
      hparam_ne
    simp_rw [integral_isotropicGaussianMeasure hσ₁ μ₁,
      hyvarinenScoringRule_isotropicGaussianMeasure hσ₁ μ₁,
      hyvarinenScoringRule_isotropicGaussianMeasure hσ₂ μ₂, smul_eq_mul, mul_comm]
    exact (hasHyvarinenRegularity_isotropicGaussianDensity hσ₁ hσ₁ μ₁ μ₁).integral_hyvarinenScore_lt
      (hasHyvarinenRegularity_isotropicGaussianDensity hσ₁ hσ₂ μ₁ μ₂) hDF_pos

end MeasureProperness

end InformationTheory
