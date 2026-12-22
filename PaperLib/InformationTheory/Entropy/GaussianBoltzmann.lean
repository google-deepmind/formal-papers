/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
public import TauCeti.Probability.Distributions.Gaussian.Density

import PaperLib.InformationTheory.KullbackLeibler.Gaussian
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.Matrix.PosSemidef.Determinant
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Analysis.SpecialFunctions.Log.MulLog
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Density
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity

/-!
# Multivariate Gaussian Boltzmann Entropy and Covariance Blending

Covariance nondegeneracy and density moments on `EuclideanSpace ℝ ι`, isotropic covariance
blending `Matrix.isotropicBlend` with sharp spectral bounds down to `-(d - 1)⁻¹`, scaled
multivariate Gaussian moment conservation, closed-form Gaussian Boltzmann entropy and Yun's
determinant-ratio identity, the ALPP H-ordering and Kullback–Leibler–Boltzmann bridges, the
supporting-line entropy production bound with a compact-support sharpness counterexample, a
Gaussian lower-bound integrability criterion, and a strict anisotropic bimodal witness on
`EuclideanSpace ℝ (Fin 3)`.

## Main declarations

- `MeasureTheory.posDef_covMatrix_of_absolutelyContinuous`, `TauCeti.Probability.densityMean`,
  `TauCeti.Probability.integrable_id_of_density_moments`, `TauCeti.Probability.densityCovMatrix`,
  `TauCeti.Probability.densityMean_def`, `TauCeti.Probability.densityMean_apply`,
  `TauCeti.Probability.densityMean_eq_integral_withDensity`,
  `TauCeti.Probability.densityCovMatrix_def`, `TauCeti.Probability.densityCovMatrix_apply`,
  `TauCeti.Probability.isHermitian_densityCovMatrix`,
  `TauCeti.Probability.densityCovMatrix_eq_covMatrix_withDensity`,
  `TauCeti.Probability.posSemidef_densityCovMatrix`, `TauCeti.Probability.posDef_densityCovMatrix`,
  `TauCeti.Probability.trace_densityCovMatrix_eq_integral_norm_sub_sq`.
- `Matrix.isotropicBlend`, `Matrix.isotropicBlend_def`, `Matrix.isotropicBlend_apply`,
  `Matrix.isotropicBlend_zero`, `Matrix.isotropicBlend_one`, `Matrix.isHermitian_isotropicBlend`,
  `Matrix.trace_isotropicBlend`, `Matrix.isotropicBlend_eq_conjStarAlgAut_diagonal`,
  `Matrix.det_isotropicBlend`, `Matrix.PosDef.isotropicBlend_eigenvalues_pos`,
  `Matrix.PosDef.isotropicBlend`.
- `InformationTheory.integrable_mul_multivariateGaussianPDFReal`,
  `InformationTheory.integral_mul_multivariateGaussianPDFReal`,
  `InformationTheory.integrable_mul_id_multivariateGaussianPDFReal`,
  `InformationTheory.integral_mul_id_multivariateGaussianPDFReal`,
  `InformationTheory.integral_inner_toEuclideanLin_sub_mul_multivariateGaussianPDFReal`,
  `InformationTheory.integral_norm_sub_sq_mul_multivariateGaussianPDFReal`,
  `InformationTheory.integrable_norm_sq_mul_multivariateGaussianPDFReal`,
  `InformationTheory.integral_norm_sq_mul_multivariateGaussianPDFReal`,
  `InformationTheory.integral_sub_multivariateGaussianPDFReal_eq_zero`.
- `InformationTheory.integrable_multivariateGaussianPDFReal_mul_log`,
  `InformationTheory.integral_multivariateGaussianPDFReal_mul_log`,
  `InformationTheory.integrable_smul_multivariateGaussianPDFReal_mul_log`,
  `InformationTheory.integral_smul_multivariateGaussianPDFReal_mul_log`,
  `InformationTheory.integral_smul_mul_log_multivariateGaussian_sub`.
- `InformationTheory.integral_smul_multivariateGaussian_iso_le`,
  `InformationTheory.integrable_mul_log_div_multivariateGaussianPDFReal`,
  `InformationTheory.integral_mul_log_div_multivariateGaussianPDFReal_eq_klDiv`,
  `InformationTheory.integral_mul_log_div_multivariateGaussianPDFReal_nonneg`,
  `InformationTheory.integral_mul_log_div_multivariateGaussianPDFReal_eq_sub_of_trace_inv_mul`,
  `InformationTheory.integral_mul_log_div_multivariateGaussianPDFReal_eq_sub_cov`,
  `InformationTheory.integral_mul_log_div_multivariateGaussianPDFReal_eq_sub_iso`,
  `InformationTheory.integral_smul_multivariateGaussian_cov_le_integral_mul_log`.
- `InformationTheory.integral_sub_mul_log_le`,
  `InformationTheory.exists_integral_sub_mul_log_gt_of_compact_support`,
  `InformationTheory.integrable_kinetic_moments_of_gaussian_lower_bound`,
  `InformationTheory.exists_anisotropic_bimodal_alpp_strict`.

## References

* Doheon Kim, Myeong-Su Lee, Seok-Bae Yun, *Entropy production estimate for the ES-BGK model
  with the correct Prandtl number*, arXiv:2104.14328 (2021) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal MatrixOrder RealInnerProductSpace

noncomputable section

namespace MeasureTheory

open TauCeti in
/-- The covariance matrix of an absolutely continuous Borel probability measure on a
finite-dimensional Euclidean space `EuclideanSpace ℝ ι` with finite second moment is positive
definite. -/
theorem posDef_covMatrix_of_absolutelyContinuous {ι : Type*} [Fintype ι]
    {P : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure P] (hP : MemLp id 2 P)
    (hac : P ≪ volume) :
    (covMatrix P).PosDef := by
  classical
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (isHermitian_covMatrix P) fun c hc ↦ ?_
  let v : EuclideanSpace ℝ ι := WithLp.toLp 2 c
  let m : EuclideanSpace ℝ ι := ∫ y, y ∂P
  have hv : v ≠ 0 := fun h ↦ hc (congrArg WithLp.ofLp h)
  refine lt_of_le_of_ne ((posSemidef_covMatrix P hP).dotProduct_mulVec_nonneg c) fun heq ↦ ?_
  simp only [star_trivial] at heq
  have hquad : ∫ z, ⟪v, z - m⟫ ^ 2 ∂P = 0 := by
    have hbilin := covarianceBilin_eq_covMatrix P hP v v
    have hinner : c ⬝ᵥ (covMatrix P).mulVec c = ⟪v, (covMatrix P).toEuclideanLin v⟫ := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
        Matrix.mulVec, dotProduct, v]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    rw [covarianceBilin_apply hP v v] at hbilin; simp only [← sq, id_eq] at hbilin
    rw [heq, hinner, ← hbilin]
  have hae : (fun z ↦ ⟪v, z - m⟫ ^ 2) =ᵐ[P] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _)
      ((innerSL ℝ v).comp_memLp' (hP.sub (memLp_const m))).integrable_sq).mp hquad
  let p : Submodule ℝ (EuclideanSpace ℝ ι) :=
    LinearMap.ker ((innerSL ℝ v : EuclideanSpace ℝ ι →L[ℝ] ℝ) : EuclideanSpace ℝ ι →ₗ[ℝ] ℝ)
  let A : AffineSubspace ℝ (EuclideanSpace ℝ ι) := AffineSubspace.mk' m p
  have hAtop : A ≠ ⊤ := fun h ↦ hv <| by
    have hd := congrArg AffineSubspace.direction h
    rw [AffineSubspace.direction_mk' m p, AffineSubspace.direction_top] at hd
    have hvtop : v ∈ (⊤ : Submodule ℝ (EuclideanSpace ℝ ι)) := Submodule.mem_top
    rw [← hd] at hvtop
    have hvv : ⟪v, v⟫ = 0 := by simpa [p] using hvtop
    exact inner_self_eq_zero.mp hvv
  have hP0 : P (A : Set (EuclideanSpace ℝ ι)) = 0 :=
    hac (Measure.addHaar_affineSubspace volume A hAtop)
  have hPc0 : P (A : Set (EuclideanSpace ℝ ι))ᶜ = 0 := ae_iff.mp <| by
    filter_upwards [hae.mono fun z hz ↦ sq_eq_zero_iff.mp hz] with z hz
    simpa [A, p, AffineSubspace.mem_mk', vsub_eq_sub] using hz
  have huniv : P Set.univ ≤ 0 := by
    have hle := measure_union_le (μ := P) (A : Set (EuclideanSpace ℝ ι)) (A : Set _)ᶜ
    rw [Set.union_compl_self, hP0, hPc0, add_zero] at hle; exact hle
  exact one_ne_zero (measure_univ.symm.trans (nonpos_iff_eq_zero.mp huniv))
end MeasureTheory

namespace TauCeti.Probability

section DensityMoments

variable {ι : Type*} [Fintype ι]

/-- The mean vector `(∫ v, f v)⁻¹ • ∫ v, f v • v` of a density `f : EuclideanSpace ℝ ι → ℝ`. -/
@[expose]
def densityMean (f : EuclideanSpace ℝ ι → ℝ) : EuclideanSpace ℝ ι :=
  (∫ v, f v)⁻¹ • ∫ v, f v • v

/-- Definitional unfolding of `TauCeti.Probability.densityMean`. -/
theorem densityMean_def (f : EuclideanSpace ℝ ι → ℝ) :
    densityMean f = (∫ v, f v)⁻¹ • ∫ v, f v • v := rfl

/-- Coordinate evaluation of `TauCeti.Probability.densityMean`. -/
@[simp, grind =]
theorem densityMean_apply (f : EuclideanSpace ℝ ι → ℝ) (i : ι) :
    densityMean f i = (∫ v, f v)⁻¹ * (∫ v, f v • v) i := rfl

/-- The covariance matrix of a density `f : EuclideanSpace ℝ ι → ℝ`, with `(i, j)` entry
`(∫ v, f v)⁻¹ * ∫ v, (v i - densityMean f i) * (v j - densityMean f j) * f v`. -/
@[expose]
def densityCovMatrix (f : EuclideanSpace ℝ ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ (∫ v, f v)⁻¹ * ∫ v, (v i - densityMean f i) * (v j - densityMean f j) * f v

/-- Definitional unfolding of `TauCeti.Probability.densityCovMatrix`. -/
theorem densityCovMatrix_def (f : EuclideanSpace ℝ ι → ℝ) :
    densityCovMatrix f =
      Matrix.of fun i j ↦
        (∫ v, f v)⁻¹ * ∫ v, (v i - densityMean f i) * (v j - densityMean f j) * f v := rfl

/-- Entry evaluation of `TauCeti.Probability.densityCovMatrix`. -/
theorem densityCovMatrix_apply (f : EuclideanSpace ℝ ι → ℝ) (i j : ι) :
    densityCovMatrix f i j =
      (∫ v, f v)⁻¹ * ∫ v, (v i - densityMean f i) * (v j - densityMean f j) * f v := rfl

/-- Every `densityCovMatrix` is Hermitian (symmetric over `ℝ`). -/
theorem isHermitian_densityCovMatrix (f : EuclideanSpace ℝ ι → ℝ) :
    (densityCovMatrix f).IsHermitian := by
  ext i j; simp only [Matrix.conjTranspose_apply, star_trivial, densityCovMatrix_apply]
  congr 2; ext v; ring

private lemma normalizedWithDensity_eq {f : EuclideanSpace ℝ ι → ℝ} (hpos : 0 < ∫ v, f v) :
    (ENNReal.ofReal (∫ v, f v))⁻¹ • (volume.withDensity fun v ↦ ENNReal.ofReal (f v)) =
      volume.withDensity fun v ↦ ENNReal.ofReal ((∫ w, f w)⁻¹ * f v) := by
  rw [← withDensity_smul' _ _ (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hpos).ne')]
  exact withDensity_congr_ae (.of_forall fun _ ↦ by
    simp [ENNReal.ofReal_inv_of_pos hpos, ENNReal.ofReal_mul (inv_nonneg.mpr hpos.le)])

private lemma ac_normalizedWithDensity_volume {f : EuclideanSpace ℝ ι → ℝ} (hpos : 0 < ∫ v, f v) :
    ((ENNReal.ofReal (∫ w, f w))⁻¹ • (volume.withDensity fun v ↦ ENNReal.ofReal (f v))) ≪
      volume :=
  (normalizedWithDensity_eq hpos) ▸ withDensity_absolutelyContinuous _ _

private lemma isProbabilityMeasure_normalizedWithDensity {f : EuclideanSpace ℝ ι → ℝ}
    (hnn : ∀ᵐ v, 0 ≤ f v) (hf : Integrable f) (hpos : 0 < ∫ v, f v) :
    IsProbabilityMeasure
      ((ENNReal.ofReal (∫ v, f v))⁻¹ • (volume.withDensity fun v ↦ ENNReal.ofReal (f v))) :=
  ⟨by rw [smul_apply, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal hf hnn, smul_eq_mul,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hpos).ne' ENNReal.ofReal_ne_top]⟩

private lemma integrable_normalizedWithDensity_iff {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : EuclideanSpace ℝ ι → ℝ} (hnn : ∀ᵐ v, 0 ≤ f v) (hf : Integrable f)
    (hpos : 0 < ∫ v, f v) (g : EuclideanSpace ℝ ι → F) :
    Integrable g ((ENNReal.ofReal (∫ w, f w))⁻¹ •
        (volume.withDensity fun v ↦ ENNReal.ofReal (f v))) ↔
      Integrable (fun v ↦ f v • g v) := by
  rw [normalizedWithDensity_eq hpos,
    TauCeti.MeasureTheory.integrable_withDensity_ofReal_iff (hf.aemeasurable.const_mul _)
      (hnn.mono fun _ hv ↦ mul_nonneg (inv_nonneg.mpr hpos.le) hv)]
  simp_rw [mul_smul]
  rw [integrable_fun_smul_iff (inv_ne_zero hpos.ne')]

private lemma integral_normalizedWithDensity {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : EuclideanSpace ℝ ι → ℝ} (hnn : ∀ᵐ v, 0 ≤ f v) (hf : Integrable f)
    (hpos : 0 < ∫ v, f v) (g : EuclideanSpace ℝ ι → F) :
    ∫ v, g v ∂((ENNReal.ofReal (∫ w, f w))⁻¹ •
        (volume.withDensity fun v ↦ ENNReal.ofReal (f v))) =
      (∫ w, f w)⁻¹ • ∫ v, f v • g v := by
  rw [normalizedWithDensity_eq hpos,
    TauCeti.MeasureTheory.integral_withDensity_ofReal (hf.aemeasurable.const_mul _)
      (hnn.mono fun _ hv ↦ mul_nonneg (inv_nonneg.mpr hpos.le) hv)]
  simp_rw [mul_smul]; rw [integral_smul]

private lemma memLp_id_normalizedWithDensity {f : EuclideanSpace ℝ ι → ℝ}
    (hnn : ∀ᵐ v, 0 ≤ f v) (hf : Integrable f) (h2 : Integrable (fun v ↦ ‖v‖ ^ 2 * f v))
    (hpos : 0 < ∫ v, f v) :
    MemLp id 2
      ((ENNReal.ofReal (∫ v, f v))⁻¹ • (volume.withDensity fun v ↦ ENNReal.ofReal (f v))) := by
  rw [memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id,
    integrable_normalizedWithDensity_iff hnn hf hpos]
  simpa only [id_eq, smul_eq_mul, mul_comm (f _)] using h2

/-- For a nonnegative density `f` with finite second moment and positive total mass,
`v ↦ f v • v` is Bochner integrable. -/
theorem integrable_id_of_density_moments {f : EuclideanSpace ℝ ι → ℝ}
    (hnn : ∀ᵐ v, 0 ≤ f v) (hf : Integrable f) (h2 : Integrable (fun v ↦ ‖v‖ ^ 2 * f v))
    (hpos : 0 < ∫ v, f v) : Integrable (fun v ↦ f v • v) := by
  let _ := isProbabilityMeasure_normalizedWithDensity hnn hf hpos
  exact (integrable_normalizedWithDensity_iff hnn hf hpos id).mp
    ((memLp_id_normalizedWithDensity hnn hf h2 hpos).integrable one_le_two)

/-- `densityMean f` equals the Bochner mean of the normalized density probability measure
`P_f = (ENNReal.ofReal (∫ v, f v))⁻¹ • (volume.withDensity fun v ↦ ENNReal.ofReal (f v))`. -/
theorem densityMean_eq_integral_withDensity {f : EuclideanSpace ℝ ι → ℝ}
    (hnn : ∀ᵐ v, 0 ≤ f v) (hf : Integrable f) (hpos : 0 < ∫ v, f v) :
    densityMean f =
      ∫ v, v ∂((ENNReal.ofReal (∫ w, f w))⁻¹ •
        (volume.withDensity fun v ↦ ENNReal.ofReal (f v))) :=
  (integral_normalizedWithDensity hnn hf hpos id).symm

/-- `densityCovMatrix f` equals `TauCeti.covMatrix P_f` for the normalized density probability
measure `P_f`. -/
theorem densityCovMatrix_eq_covMatrix_withDensity {f : EuclideanSpace ℝ ι → ℝ}
    (hnn : ∀ᵐ v, 0 ≤ f v) (hf : Integrable f) (h2 : Integrable (fun v ↦ ‖v‖ ^ 2 * f v))
    (hpos : 0 < ∫ v, f v) :
    densityCovMatrix f =
      covMatrix ((ENNReal.ofReal (∫ w, f w))⁻¹ •
        (volume.withDensity fun v ↦ ENNReal.ofReal (f v))) := by
  set P := (ENNReal.ofReal (∫ w, f w))⁻¹ • (volume.withDensity fun v ↦ ENNReal.ofReal (f v))
  let _ : IsProbabilityMeasure P := isProbabilityMeasure_normalizedWithDensity hnn hf hpos
  have hP2 : MemLp id 2 P := memLp_id_normalizedWithDensity hnn hf h2 hpos
  have hmean : ∀ k : ι, ∫ v, v k ∂P = densityMean f k := fun k ↦ by
    have hcoord : ∀ j : ι, Integrable (fun v : EuclideanSpace ℝ ι ↦ v j) P := fun j ↦ by
      simpa only [id_eq, EuclideanSpace.coe_proj] using
        (hP2.continuousLinearMap_comp (EuclideanSpace.proj (𝕜 := ℝ) j)).integrable one_le_two
    rw [← eval_integral_piLp hcoord k, ← densityMean_eq_integral_withDensity hnn hf hpos]
  ext i j
  rw [covMatrix_apply, covariance, densityCovMatrix_apply, hmean i, hmean j,
    integral_normalizedWithDensity hnn hf hpos, smul_eq_mul]
  congr 2; ext v; simp only [smul_eq_mul]; ring

/-- The covariance matrix of a nonnegative density with finite second moment and positive total
mass is positive semidefinite. -/
theorem posSemidef_densityCovMatrix {f : EuclideanSpace ℝ ι → ℝ}
    (hnn : ∀ᵐ v, 0 ≤ f v) (hf : Integrable f) (h2 : Integrable (fun v ↦ ‖v‖ ^ 2 * f v))
    (hpos : 0 < ∫ v, f v) : (densityCovMatrix f).PosSemidef := by
  let _ := isProbabilityMeasure_normalizedWithDensity hnn hf hpos
  rw [densityCovMatrix_eq_covMatrix_withDensity hnn hf h2 hpos]
  exact posSemidef_covMatrix _ (memLp_id_normalizedWithDensity hnn hf h2 hpos)

/-- On a finite-dimensional Euclidean space `EuclideanSpace ℝ ι`, the covariance matrix
of a nonnegative density with finite second moment and positive total mass is positive definite. -/
theorem posDef_densityCovMatrix {f : EuclideanSpace ℝ ι → ℝ}
    (hnn : ∀ᵐ v, 0 ≤ f v) (hf : Integrable f) (h2 : Integrable (fun v ↦ ‖v‖ ^ 2 * f v))
    (hpos : 0 < ∫ v, f v) : (densityCovMatrix f).PosDef := by
  let _ := isProbabilityMeasure_normalizedWithDensity hnn hf hpos
  rw [densityCovMatrix_eq_covMatrix_withDensity hnn hf h2 hpos]
  exact posDef_covMatrix_of_absolutelyContinuous (memLp_id_normalizedWithDensity hnn hf h2 hpos)
    (ac_normalizedWithDensity_volume hpos)

/-- The trace of `densityCovMatrix f` equals `(∫ v, f v)⁻¹ * ∫ v, ‖v - densityMean f‖ ^ 2 * f v`. -/
theorem trace_densityCovMatrix_eq_integral_norm_sub_sq {f : EuclideanSpace ℝ ι → ℝ}
    (hnn : ∀ᵐ v, 0 ≤ f v) (hf : Integrable f) (h2 : Integrable (fun v ↦ ‖v‖ ^ 2 * f v))
    (hpos : 0 < ∫ v, f v) :
    (densityCovMatrix f).trace = (∫ v, f v)⁻¹ * ∫ v, ‖v - densityMean f‖ ^ 2 * f v := by
  set P := (ENNReal.ofReal (∫ w, f w))⁻¹ • (volume.withDensity fun v ↦ ENNReal.ofReal (f v))
  let _ : IsProbabilityMeasure P := isProbabilityMeasure_normalizedWithDensity hnn hf hpos
  have htr := integral_norm_sub_sq_eq_norm_integral_sub_sq_add_trace_covMatrix
    P (memLp_id_normalizedWithDensity hnn hf h2 hpos) (densityMean f)
  rw [← densityMean_eq_integral_withDensity hnn hf hpos, sub_self, norm_zero, zero_pow two_ne_zero,
    zero_add, ← densityCovMatrix_eq_covMatrix_withDensity hnn hf h2 hpos] at htr
  simpa only [P, smul_eq_mul, mul_comm (f _)] using
    htr.symm.trans (integral_normalizedWithDensity hnn hf hpos (fun v ↦ ‖v - densityMean f‖ ^ 2))
end DensityMoments
end TauCeti.Probability

namespace Matrix

section IsotropicBlend

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Isotropic covariance blend `(1 - ν) * (S.trace / Fintype.card ι) • 1 + ν • S`, interpolating
between the isotropic trace-matched scalar matrix at `ν = 0` and `S` itself at `ν = 1`. -/
@[expose]
def isotropicBlend (ν : ℝ) (S : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  ((1 - ν) * (S.trace / Fintype.card ι)) • 1 + ν • S

/-- Definitional unfolding of `Matrix.isotropicBlend`. -/
theorem isotropicBlend_def (ν : ℝ) (S : Matrix ι ι ℝ) :
    isotropicBlend ν S = ((1 - ν) * (S.trace / Fintype.card ι)) • 1 + ν • S := rfl

/-- Entry evaluation of `Matrix.isotropicBlend`. -/
@[simp, grind =]
theorem isotropicBlend_apply (ν : ℝ) (S : Matrix ι ι ℝ) (i j : ι) :
    isotropicBlend ν S i j =
      if i = j then (1 - ν) * (S.trace / Fintype.card ι) + ν * S i j else ν * S i j := by
  by_cases h : i = j <;> simp [isotropicBlend_def, h]

/-- At `ν = 0`, `isotropicBlend 0 S` reduces to the isotropic matrix `(S.trace / card ι) • 1`. -/
@[simp, grind =]
theorem isotropicBlend_zero (S : Matrix ι ι ℝ) :
    isotropicBlend 0 S = (S.trace / Fintype.card ι) • 1 := by simp [isotropicBlend_def]

/-- At `ν = 1`, `isotropicBlend 1 S` recovers `S`. -/
@[simp, grind =]
theorem isotropicBlend_one (S : Matrix ι ι ℝ) :
    isotropicBlend 1 S = S := by simp [isotropicBlend_def]

/-- `isotropicBlend ν S` is Hermitian whenever `S` is Hermitian. -/
theorem isHermitian_isotropicBlend {S : Matrix ι ι ℝ} (hS : S.IsHermitian) (ν : ℝ) :
    (isotropicBlend ν S).IsHermitian :=
  (Matrix.isHermitian_one.smul (star_trivial _)).add (hS.smul (star_trivial _))

/-- Isotropic covariance blending preserves the trace: `(isotropicBlend ν S).trace = S.trace`. -/
theorem trace_isotropicBlend (ν : ℝ) (S : Matrix ι ι ℝ) : (isotropicBlend ν S).trace = S.trace := by
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with hc | hc
  · let _ : IsEmpty ι := Fintype.card_eq_zero_iff.mp hc; simp [Matrix.trace]
  · have hne : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hc.ne'
    rw [isotropicBlend_def, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
      Matrix.trace_one, smul_eq_mul, smul_eq_mul, mul_assoc, div_mul_cancel₀ _ hne]; ring

/-- Unitary diagonalization of `isotropicBlend ν S` in the eigenbasis of a Hermitian matrix `S`. -/
theorem isotropicBlend_eq_conjStarAlgAut_diagonal {S : Matrix ι ι ℝ} (hS : S.IsHermitian) (ν : ℝ) :
    isotropicBlend ν S =
      Unitary.conjStarAlgAut ℝ (Matrix ι ι ℝ) hS.eigenvectorUnitary
        (diagonal fun j ↦ (1 - ν) * (S.trace / Fintype.card ι) + ν * hS.eigenvalues j) := by
  have hdiag : (diagonal fun j ↦ (1 - ν) * (S.trace / Fintype.card ι) + ν * hS.eigenvalues j) =
      ((1 - ν) * (S.trace / Fintype.card ι)) • (1 : Matrix ι ι ℝ) +
        ν • diagonal hS.eigenvalues := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  have hspec : S = Unitary.conjStarAlgAut ℝ (Matrix ι ι ℝ) hS.eigenvectorUnitary
      (diagonal hS.eigenvalues) := by
    simpa only [RCLike.ofReal_real_eq_id, Function.id_comp] using hS.spectral_theorem
  rw [hdiag, map_add, map_smul, map_smul, map_one, ← hspec, isotropicBlend_def]

/-- Exact eigenvalue product formula for `(isotropicBlend ν S).det` when `S` is Hermitian. -/
theorem det_isotropicBlend {S : Matrix ι ι ℝ} (hS : S.IsHermitian) (ν : ℝ) :
    (isotropicBlend ν S).det =
      ∏ j, ((1 - ν) * (S.trace / Fintype.card ι) + ν * hS.eigenvalues j) := by
  rw [isotropicBlend_eq_conjStarAlgAut_diagonal hS ν, Unitary.conjStarAlgAut_apply,
    det_mul, det_mul, mul_right_comm, ← det_mul,
    Unitary.mul_star_self_of_mem hS.eigenvectorUnitary.property, det_one, one_mul, det_diagonal]

/-- Positivity of all eigenvalues of `isotropicBlend ν S` for positive-definite `S` across the
full ES-BGK range `-(d - 1)⁻¹ ≤ ν ≤ 1` (or arbitrary `ν ≤ 1` when `d = 1`), including the
critical endpoint `ν = -(d - 1)⁻¹`. -/
theorem PosDef.isotropicBlend_eigenvalues_pos [Nonempty ι] {S : Matrix ι ι ℝ} (hS : S.PosDef)
    {ν : ℝ} (hdim : Fintype.card ι = 1 ∨ -(Fintype.card ι - 1 : ℝ)⁻¹ ≤ ν) (hν1 : ν ≤ 1)
    (j : ι) :
    0 < (1 - ν) * (S.trace / Fintype.card ι) + ν * hS.1.eigenvalues j := by
  rcases eq_or_ne (Fintype.card ι) 1 with h1 | hne1
  · let _ : Unique ι := (Fintype.card_eq_one_iff_nonempty_unique.mp h1).some
    have htr : S.trace = hS.1.eigenvalues j := by
      simpa [Unique.eq_default j] using hS.isHermitian.trace_eq_sum_eigenvalues
    rw [h1, Nat.cast_one, div_one, htr]; simpa [sub_mul] using hS.eigenvalues_pos j
  · have hlow := hdim.resolve_left hne1
    rcases eq_or_lt_of_le hν1 with rfl | hν_lt
    · simpa using hS.eigenvalues_pos j
    have hcard_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
    have hsub_pos : (0 : ℝ) < (Fintype.card ι : ℝ) - 1 := by
      have : (2 : ℝ) ≤ Fintype.card ι := by
        exact_mod_cast (by have := Fintype.card_pos (α := ι); omega : 2 ≤ Fintype.card ι)
      linarith
    have htr_sum : S.trace =
        (∑ i ∈ Finset.univ.erase j, hS.1.eigenvalues i) + hS.1.eigenvalues j := by
      rw [hS.isHermitian.trace_eq_sum_eigenvalues, add_comm]
      exact (Finset.add_sum_erase Finset.univ hS.1.eigenvalues (Finset.mem_univ j)).symm
    have hrest_pos : 0 < ∑ i ∈ Finset.univ.erase j, hS.1.eigenvalues i :=
      Finset.sum_pos (fun i _ ↦ hS.eigenvalues_pos i) (by
        rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ]
        have := Fintype.card_pos (α := ι); omega)
    have hcoeff2 : 0 ≤ (1 - ν) / Fintype.card ι + ν := by
      rw [div_add' _ _ _ hcard_pos.ne']; refine div_nonneg ?_ hcard_pos.le
      have hmul := mul_le_mul_of_nonneg_left hlow hsub_pos.le
      rw [mul_neg, mul_inv_cancel₀ hsub_pos.ne'] at hmul; linarith
    rw [show (1 - ν) * (S.trace / Fintype.card ι) + ν * hS.1.eigenvalues j =
        ((1 - ν) / Fintype.card ι) * (∑ i ∈ Finset.univ.erase j, hS.1.eigenvalues i) +
          ((1 - ν) / Fintype.card ι + ν) * hS.1.eigenvalues j by rw [htr_sum]; ring]
    exact add_pos_of_pos_of_nonneg (mul_pos (div_pos (sub_pos.mpr hν_lt) hcard_pos) hrest_pos)
      (mul_nonneg hcoeff2 (hS.eigenvalues_pos j).le)

/-- `isotropicBlend ν S` is positive definite for positive-definite `S` across the full ES-BGK
range `-(d - 1)⁻¹ ≤ ν ≤ 1` (or `ν ≤ 1` when `d = 1`), including the critical endpoint
`ν = -(d - 1)⁻¹` and `ν = 1`. -/
theorem PosDef.isotropicBlend [Nonempty ι] {S : Matrix ι ι ℝ} (hS : S.PosDef) {ν : ℝ}
    (hdim : Fintype.card ι = 1 ∨ -(Fintype.card ι - 1 : ℝ)⁻¹ ≤ ν) (hν1 : ν ≤ 1) :
    (isotropicBlend ν S).PosDef := by
  rw [isotropicBlend_eq_conjStarAlgAut_diagonal hS.1 ν, Unitary.conjStarAlgAut_apply,
    IsUnit.posDef_star_right_conjugate_iff Unitary.isUnit_coe, posDef_diagonal_iff]
  exact hS.isotropicBlend_eigenvalues_pos hdim hν1
end IsotropicBlend
end Matrix

namespace InformationTheory

private lemma inner_toEuclideanLin_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosSemidef) (x : EuclideanSpace ℝ ι) :
    0 ≤ ⟪x, A.toEuclideanLin x⟫ := by
  have h : 0 ≤ x.ofLp ⬝ᵥ A.mulVec x.ofLp := by
    simpa [star_trivial] using hA.dotProduct_mulVec_nonneg x.ofLp
  have heq : x.ofLp ⬝ᵥ A.mulVec x.ofLp = ⟪x, A.toEuclideanLin x⟫ := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  exact heq ▸ h

section ScaledGaussianMoments

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma integrable_withDensity_multivariateGaussian_iff {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ}
    (hS : S.PosDef) (g : EuclideanSpace ℝ ι → F) :
    Integrable g (multivariateGaussian m S) ↔
      Integrable (fun v ↦ multivariateGaussianPDFReal m S v • g v) := by
  rw [multivariateGaussian_eq_withDensity hS m, multivariateGaussianPDF_def,
    TauCeti.MeasureTheory.integrable_withDensity_ofReal_iff
      (measurable_multivariateGaussianPDFReal m S).aemeasurable
      (.of_forall (multivariateGaussianPDFReal_nonneg m S))]

private lemma integral_withDensity_multivariateGaussian {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ}
    (hS : S.PosDef) (g : EuclideanSpace ℝ ι → F) :
    ∫ v, g v ∂(multivariateGaussian m S) = ∫ v, multivariateGaussianPDFReal m S v • g v := by
  rw [multivariateGaussian_eq_withDensity hS m, multivariateGaussianPDF_def,
    TauCeti.MeasureTheory.integral_withDensity_ofReal
      (measurable_multivariateGaussianPDFReal m S).aemeasurable
      (.of_forall (multivariateGaussianPDFReal_nonneg m S))]

/-- Any scalar multiple `ρ * multivariateGaussianPDFReal m S` of a nondegenerate multivariate
Gaussian density is Lebesgue integrable. -/
theorem integrable_mul_multivariateGaussianPDFReal (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ}
    (hS : S.PosDef) (ρ : ℝ) :
    Integrable (fun v ↦ ρ * multivariateGaussianPDFReal m S v) := by
  have h1 := (integrable_withDensity_multivariateGaussian_iff m hS
    (fun _ ↦ (1 : ℝ))).mp (integrable_const 1)
  simpa only [smul_eq_mul, mul_one] using h1.const_mul ρ

/-- Total mass of a scaled nondegenerate multivariate Gaussian density:
`∫ v, ρ * multivariateGaussianPDFReal m S v = ρ`. -/
theorem integral_mul_multivariateGaussianPDFReal (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ}
    (hS : S.PosDef) (ρ : ℝ) :
    ∫ v, ρ * multivariateGaussianPDFReal m S v = ρ := by
  have h1 : ∫ v, multivariateGaussianPDFReal m S v = 1 := by
    have hprob := integral_withDensity_multivariateGaussian m hS (fun _ ↦ (1 : ℝ))
    simp only [integral_const, probReal_univ, smul_eq_mul, mul_one] at hprob; exact hprob.symm
  rw [integral_const_mul, h1, mul_one]

/-- Integrability of the first-moment integrand `(ρ * multivariateGaussianPDFReal m S v) • v`. -/
theorem integrable_mul_id_multivariateGaussianPDFReal (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ}
    (hS : S.PosDef) (ρ : ℝ) :
    Integrable (fun v ↦ (ρ * multivariateGaussianPDFReal m S v) • v) := by
  have hid : Integrable (fun v : EuclideanSpace ℝ ι ↦ multivariateGaussianPDFReal m S v • v) :=
    (integrable_withDensity_multivariateGaussian_iff m hS (fun v ↦ v)).mp IsGaussian.integrable_id
  exact (hid.smul ρ).congr (.of_forall fun v ↦ by simp [mul_smul, smul_comm ρ])

/-- Scaled Gaussian first moment: `∫ v, (ρ * multivariateGaussianPDFReal m S v) • v = ρ • m`. -/
theorem integral_mul_id_multivariateGaussianPDFReal (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ}
    (hS : S.PosDef) (ρ : ℝ) :
    ∫ v, (ρ * multivariateGaussianPDFReal m S v) • v = ρ • m := by
  have hid : ∫ v, multivariateGaussianPDFReal m S v • v = m :=
    (integral_withDensity_multivariateGaussian m hS (fun v ↦ v)).symm.trans
      integral_id_multivariateGaussian
  simp_rw [mul_smul]; rw [integral_smul, hid]

/-- Scaled Gaussian centered quadratic-form moment: for any matrix `B : Matrix ι ι ℝ`,
`∫ v, ⟪v - m, B.toEuclideanLin (v - m)⟫ * (ρ * p_{m, S} v) = ρ * (B * S).trace`. -/
theorem integral_inner_toEuclideanLin_sub_mul_multivariateGaussianPDFReal
    (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef) (B : Matrix ι ι ℝ) (ρ : ℝ) :
    ∫ v, ⟪v - m, B.toEuclideanLin (v - m)⟫ * (ρ * multivariateGaussianPDFReal m S v) =
      ρ * (B * S).trace := by
  have hq := TauCeti.integral_inner_toEuclideanLin_sub_integral_eq_trace_mul_covMatrix
    (multivariateGaussian m S) IsGaussian.memLp_two_id B
  rw [integral_id_multivariateGaussian, covMatrix_multivariateGaussian m hS.posSemidef,
    integral_withDensity_multivariateGaussian m hS] at hq
  rw [show (fun v ↦ ⟪v - m, B.toEuclideanLin (v - m)⟫ * (ρ * multivariateGaussianPDFReal m S v)) =
      fun v ↦ ρ * (multivariateGaussianPDFReal m S v • ⟪B.toEuclideanLin (v - m), v - m⟫) from
      funext fun v ↦ by rw [smul_eq_mul, real_inner_comm]; ring,
    integral_const_mul, hq]

/-- Scaled Gaussian centered second moment:
`∫ v, ‖v - m‖ ^ 2 * (ρ * multivariateGaussianPDFReal m S v) = ρ * S.trace`. -/
theorem integral_norm_sub_sq_mul_multivariateGaussianPDFReal (m : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosDef) (ρ : ℝ) :
    ∫ v, ‖v - m‖ ^ 2 * (ρ * multivariateGaussianPDFReal m S v) = ρ * S.trace := by
  simpa only [Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_coe, id_eq,
    real_inner_self_eq_norm_sq, Matrix.one_mul] using
    integral_inner_toEuclideanLin_sub_mul_multivariateGaussianPDFReal m hS
      (1 : Matrix ι ι ℝ) ρ

/-- Integrability of `v ↦ ‖v‖ ^ 2 * (ρ * multivariateGaussianPDFReal m S v)`. -/
theorem integrable_norm_sq_mul_multivariateGaussianPDFReal (m : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosDef) (ρ : ℝ) :
    Integrable (fun v ↦ ‖v‖ ^ 2 * (ρ * multivariateGaussianPDFReal m S v)) := by
  have h2 : Integrable (fun v : EuclideanSpace ℝ ι ↦ ‖v‖ ^ 2) (multivariateGaussian m S) :=
    (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).mp IsGaussian.memLp_two_id
  rw [integrable_withDensity_multivariateGaussian_iff m hS] at h2
  rw [show (fun v ↦ ‖v‖ ^ 2 * (ρ * multivariateGaussianPDFReal m S v)) =
      fun v ↦ ρ * (multivariateGaussianPDFReal m S v • ‖v‖ ^ 2) from
      funext fun v ↦ by simp only [smul_eq_mul]; ring]
  exact h2.const_mul ρ

/-- Scaled Gaussian raw second moment:
`∫ v, ‖v‖ ^ 2 * (ρ * multivariateGaussianPDFReal m S v) = ρ * (‖m‖ ^ 2 + S.trace)`. -/
theorem integral_norm_sq_mul_multivariateGaussianPDFReal (m : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosDef) (ρ : ℝ) :
    ∫ v, ‖v‖ ^ 2 * (ρ * multivariateGaussianPDFReal m S v) = ρ * (‖m‖ ^ 2 + S.trace) := by
  have h2 := TauCeti.integral_norm_sub_sq_eq_norm_integral_sub_sq_add_trace_covMatrix
    (multivariateGaussian m S) IsGaussian.memLp_two_id 0
  rw [integral_id_multivariateGaussian, covMatrix_multivariateGaussian m hS.posSemidef, sub_zero,
    integral_withDensity_multivariateGaussian m hS] at h2
  rw [show (fun v ↦ ‖v‖ ^ 2 * (ρ * multivariateGaussianPDFReal m S v)) =
      fun v ↦ ρ * (multivariateGaussianPDFReal m S v • ‖v - 0‖ ^ 2) from
      funext fun v ↦ by simp only [sub_zero, smul_eq_mul]; ring,
    integral_const_mul, h2]

/-- **Moment conservation** between a nonnegative kinetic density `f` and any positive-definite
Gaussian Maxwellian `ρ * multivariateGaussianPDFReal m S'` matching its mass `ρ = ∫ w, f w`, mean
`m = densityMean f`, and trace `S'.trace = (densityCovMatrix f).trace`: their differences integrate
to zero against `1`, `v`, and `‖v‖ ^ 2`. -/
theorem integral_sub_multivariateGaussianPDFReal_eq_zero {f : EuclideanSpace ℝ ι → ℝ}
    (hnn : ∀ᵐ v, 0 ≤ f v) (hf : Integrable f) (h2 : Integrable (fun v ↦ ‖v‖ ^ 2 * f v))
    {ρ : ℝ} (hρ_eq : ∫ w, f w = ρ) (hρ : 0 < ρ) {m : EuclideanSpace ℝ ι}
    (hm : densityMean f = m) {S' : Matrix ι ι ℝ} (hS' : S'.PosDef)
    (htr : S'.trace = (densityCovMatrix f).trace) :
    (∫ v, (f v - ρ * multivariateGaussianPDFReal m S' v) = 0) ∧
    (∫ v, (f v - ρ * multivariateGaussianPDFReal m S' v) • v = 0) ∧
    (∫ v, ‖v‖ ^ 2 * (f v - ρ * multivariateGaussianPDFReal m S' v) = 0) := by
  have hpos : 0 < ∫ w, f w := hρ_eq.symm ▸ hρ
  have hm_int : ∫ v, f v • v = ρ • m := by
    rw [← hm, ← hρ_eq, densityMean_def, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
  have h2_f : ∫ v, ‖v‖ ^ 2 * f v = ρ * (‖m‖ ^ 2 + (densityCovMatrix f).trace) := by
    let _ := TauCeti.Probability.isProbabilityMeasure_normalizedWithDensity hnn hf hpos
    have hcov := TauCeti.integral_norm_sub_sq_eq_norm_integral_sub_sq_add_trace_covMatrix
      _ (TauCeti.Probability.memLp_id_normalizedWithDensity hnn hf h2 hpos) 0
    rw [← TauCeti.Probability.densityMean_eq_integral_withDensity hnn hf hpos, hm, sub_zero,
      ← TauCeti.Probability.densityCovMatrix_eq_covMatrix_withDensity hnn hf h2 hpos,
      TauCeti.Probability.integral_normalizedWithDensity hnn hf hpos] at hcov
    simp only [sub_zero, smul_eq_mul, mul_comm (f _), hρ_eq] at hcov
    have hmul := congrArg (ρ * ·) hcov
    rwa [← mul_assoc, mul_inv_cancel₀ hρ.ne', one_mul] at hmul
  refine ⟨?_, ?_, ?_⟩
  · rw [integral_sub hf (integrable_mul_multivariateGaussianPDFReal m hS' ρ),
      integral_mul_multivariateGaussianPDFReal m hS' ρ, hρ_eq, sub_self]
  · simp_rw [sub_smul]
    rw [integral_sub (TauCeti.Probability.integrable_id_of_density_moments hnn hf h2 hpos)
        (integrable_mul_id_multivariateGaussianPDFReal m hS' ρ),
      integral_mul_id_multivariateGaussianPDFReal m hS' ρ, hm_int, sub_self]
  · simp_rw [mul_sub]
    rw [integral_sub h2 (integrable_norm_sq_mul_multivariateGaussianPDFReal m hS' ρ),
      integral_norm_sq_mul_multivariateGaussianPDFReal m hS' ρ, h2_f, htr, sub_self]
end ScaledGaussianMoments

section GaussianBoltzmannEntropy

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma log_multivariateGaussianPDFReal (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ}
    (hS : S.PosDef) (v : EuclideanSpace ℝ ι) :
    Real.log (multivariateGaussianPDFReal m S v) =
      -2⁻¹ * ((Fintype.card ι : ℝ) * Real.log (2 * π) + Real.log S.det +
        ⟪v - m, S⁻¹.toEuclideanLin (v - m)⟫) := by
  have hdet := hS.det_pos
  rw [multivariateGaussianPDFReal_def]; dsimp only
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',
    Real.log_mul (by positivity) (Real.rpow_pos_of_pos hdet _).ne',
    Real.log_rpow (by positivity), Real.log_rpow hdet, Real.log_exp]; ring

private lemma integrable_inner_inv_mul_multivariateGaussianPDFReal (m : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    Integrable
      (fun v ↦ multivariateGaussianPDFReal m S v * ⟪v - m, S⁻¹.toEuclideanLin (v - m)⟫) := by
  have hint := integrable_inner_toEuclideanLin_sub_of_memLp_two
    (IsGaussian.memLp_two_id (μ := multivariateGaussian m S)) S⁻¹ m
  rw [integrable_withDensity_multivariateGaussian_iff m hS] at hint
  simpa only [smul_eq_mul] using hint

private lemma multivariateGaussianPDFReal_mul_log_eq (m : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    (fun v ↦ multivariateGaussianPDFReal m S v * Real.log (multivariateGaussianPDFReal m S v)) =
      fun v ↦ (-2⁻¹ * ((Fintype.card ι : ℝ) * Real.log (2 * π) + Real.log S.det)) *
        multivariateGaussianPDFReal m S v +
        (-2⁻¹) * (multivariateGaussianPDFReal m S v * ⟪v - m, S⁻¹.toEuclideanLin (v - m)⟫) :=
  funext fun v ↦ by rw [log_multivariateGaussianPDFReal m hS v]; ring

/-- For `S.PosDef`, `v ↦ p_{m, S}(v) * log p_{m, S}(v)` is Lebesgue integrable on
`EuclideanSpace ℝ ι`. -/
theorem integrable_multivariateGaussianPDFReal_mul_log (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ}
    (hS : S.PosDef) :
    Integrable (fun v ↦
      multivariateGaussianPDFReal m S v * Real.log (multivariateGaussianPDFReal m S v)) := by
  rw [multivariateGaussianPDFReal_mul_log_eq m hS]
  exact (integrable_mul_multivariateGaussianPDFReal m hS _).add
    ((integrable_inner_inv_mul_multivariateGaussianPDFReal m hS).const_mul _)

/-- Closed-form Boltzmann entropy of a unit-mass nondegenerate multivariate Gaussian density:
`∫ v, p_{m, S}(v) * log p_{m, S}(v) = -2⁻¹ * (card ι * log (2 * π * exp 1) + log S.det)`. -/
theorem integral_multivariateGaussianPDFReal_mul_log (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ}
    (hS : S.PosDef) :
    ∫ v, multivariateGaussianPDFReal m S v * Real.log (multivariateGaussianPDFReal m S v) =
      -2⁻¹ * ((Fintype.card ι : ℝ) * Real.log (2 * π * Real.exp 1) + Real.log S.det) := by
  have hq : ∫ v, multivariateGaussianPDFReal m S v * ⟪v - m, S⁻¹.toEuclideanLin (v - m)⟫ =
      (Fintype.card ι : ℝ) := by
    have hq1 := integral_inner_toEuclideanLin_sub_mul_multivariateGaussianPDFReal m hS S⁻¹ 1
    rw [Matrix.nonsing_inv_mul S (isUnit_iff_ne_zero.mpr hS.det_pos.ne'),
      Matrix.trace_one, one_mul] at hq1
    simpa only [one_mul, mul_comm (multivariateGaussianPDFReal m S _)] using hq1
  rw [multivariateGaussianPDFReal_mul_log_eq m hS,
    integral_add (integrable_mul_multivariateGaussianPDFReal m hS _)
      ((integrable_inner_inv_mul_multivariateGaussianPDFReal m hS).const_mul _),
    integral_mul_multivariateGaussianPDFReal m hS _, integral_const_mul, hq,
    Real.log_mul (by positivity : (2 * π : ℝ) ≠ 0) (Real.exp_pos 1).ne', Real.log_exp]; ring

private lemma smul_multivariateGaussianPDFReal_mul_log_eq {ρ : ℝ} (hρ : ρ ≠ 0)
    (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    (fun v ↦ (ρ * multivariateGaussianPDFReal m S v) *
      Real.log (ρ * multivariateGaussianPDFReal m S v)) =
      fun v ↦ (ρ * Real.log ρ) * multivariateGaussianPDFReal m S v +
        ρ * (multivariateGaussianPDFReal m S v * Real.log (multivariateGaussianPDFReal m S v)) :=
  funext fun v ↦ by
    rw [Real.log_mul hρ (multivariateGaussianPDFReal_pos hS.det_pos m v).ne']; ring

/-- Integrability of `(ρ * p_{m, S}) * log (ρ * p_{m, S})` for any real `ρ` and `S.PosDef`. -/
theorem integrable_smul_multivariateGaussianPDFReal_mul_log (ρ : ℝ) (m : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    Integrable (fun v ↦
      (ρ * multivariateGaussianPDFReal m S v) *
        Real.log (ρ * multivariateGaussianPDFReal m S v)) := by
  by_cases hρ : ρ = 0
  · subst hρ; simp
  rw [smul_multivariateGaussianPDFReal_mul_log_eq hρ m hS]
  exact (integrable_mul_multivariateGaussianPDFReal m hS (ρ * Real.log ρ)).add
    ((integrable_multivariateGaussianPDFReal_mul_log m hS).const_mul ρ)

/-- Closed-form Boltzmann entropy of a scaled nondegenerate multivariate Gaussian density
`ρ * p_{m, S}` for `0 ≤ ρ`:
`∫ v, (ρ * p_{m, S} v) * log (ρ * p_{m, S} v) =`
`ρ * log ρ - (ρ / 2) * (card ι * log (2πe) + log det S)`. -/
theorem integral_smul_multivariateGaussianPDFReal_mul_log {ρ : ℝ} (hρ : 0 ≤ ρ)
    (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    ∫ v, (ρ * multivariateGaussianPDFReal m S v) *
        Real.log (ρ * multivariateGaussianPDFReal m S v) =
      ρ * Real.log ρ -
        (ρ / 2) * ((Fintype.card ι : ℝ) * Real.log (2 * π * Real.exp 1) + Real.log S.det) := by
  rcases hρ.eq_or_lt with rfl | hρ_pos
  · simp
  rw [smul_multivariateGaussianPDFReal_mul_log_eq hρ_pos.ne' m hS,
    integral_add (integrable_mul_multivariateGaussianPDFReal m hS _)
      ((integrable_multivariateGaussianPDFReal_mul_log m hS).const_mul ρ),
    integral_mul_multivariateGaussianPDFReal m hS _, integral_const_mul,
    integral_multivariateGaussianPDFReal_mul_log m hS]; ring

/-- **Yun's determinant-ratio entropy identity**: difference of Boltzmann entropies of two
nondegenerate scaled multivariate Gaussian densities with equal mass `ρ ≥ 0` depends only on the
determinant ratio: `H(ρ p_{m₁, S₁}) - H(ρ p_{m₂, S₂}) = (ρ / 2) * log (S₂.det / S₁.det)`. -/
theorem integral_smul_mul_log_multivariateGaussian_sub {ρ : ℝ} (hρ : 0 ≤ ρ)
    (m₁ m₂ : EuclideanSpace ℝ ι) {S₁ S₂ : Matrix ι ι ℝ} (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) :
    (∫ v, (ρ * multivariateGaussianPDFReal m₁ S₁ v) *
        Real.log (ρ * multivariateGaussianPDFReal m₁ S₁ v)) -
      (∫ v, (ρ * multivariateGaussianPDFReal m₂ S₂ v) *
        Real.log (ρ * multivariateGaussianPDFReal m₂ S₂ v)) =
      (ρ / 2) * Real.log (S₂.det / S₁.det) := by
  rw [integral_smul_multivariateGaussianPDFReal_mul_log hρ m₁ hS₁,
    integral_smul_multivariateGaussianPDFReal_mul_log hρ m₂ hS₂,
    Real.log_div hS₂.det_pos.ne' hS₁.det_pos.ne']; ring
end GaussianBoltzmannEntropy

section ALPPAndKLBridge

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma posDef_isotropicBlend_zero [Nonempty ι] {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    (Matrix.isotropicBlend 0 S).PosDef :=
  hS.isotropicBlend (Or.inr <| neg_nonpos.mpr <| inv_nonneg.mpr <| sub_nonneg.mpr <| by
    exact_mod_cast (Fintype.card_pos (α := ι))) (by norm_num)

/-- **ALPP isotropic-vs-anisotropic H-ordering**: for a nonnegative density `f` with finite
second moment and positive mass `ρ = ∫ v, f v`, the Boltzmann entropy of the isotropic Maxwellian
`M₀` does not exceed that of the ellipsoidal Maxwellian `M₁` with covariance
`densityCovMatrix f`. -/
theorem integral_smul_multivariateGaussian_iso_le [Nonempty ι] {f : EuclideanSpace ℝ ι → ℝ}
    (hnn : ∀ᵐ v, 0 ≤ f v) (hf : Integrable f) (h2 : Integrable (fun v ↦ ‖v‖ ^ 2 * f v))
    (hpos : 0 < ∫ v, f v) :
    (∫ v, ((∫ w, f w) *
        multivariateGaussianPDFReal (densityMean f)
          (Matrix.isotropicBlend 0 (densityCovMatrix f)) v) *
        Real.log ((∫ w, f w) *
          multivariateGaussianPDFReal (densityMean f)
            (Matrix.isotropicBlend 0 (densityCovMatrix f)) v)) ≤
      ∫ v, ((∫ w, f w) *
          multivariateGaussianPDFReal (densityMean f) (densityCovMatrix f) v) *
        Real.log ((∫ w, f w) *
          multivariateGaussianPDFReal (densityMean f) (densityCovMatrix f) v) := by
  have hΘ := posDef_densityCovMatrix hnn hf h2 hpos
  have hS₀ := posDef_isotropicBlend_zero hΘ
  have hle : (densityCovMatrix f).det ≤ (Matrix.isotropicBlend 0 (densityCovMatrix f)).det := by
    rw [Matrix.isotropicBlend_zero, Matrix.det_smul, Matrix.det_one, mul_one]
    exact (posSemidef_densityCovMatrix hnn hf h2 hpos).det_le_trace_div_card_pow
  linarith [integral_smul_mul_log_multivariateGaussian_sub hpos.le (densityMean f)
      (densityMean f) hS₀ hΘ,
    mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ (∫ w, f w) / 2)
      (Real.log_nonpos (div_pos hΘ.det_pos hS₀.det_pos).le ((div_le_one hS₀.det_pos).mpr hle))]

private lemma ae_mul_log_div_eq_sub {f : EuclideanSpace ℝ ι → ℝ}
    (hnn : ∀ᵐ v, 0 ≤ f v) (hpos : 0 < ∫ v, f v) (m₀ : EuclideanSpace ℝ ι) {S₀ : Matrix ι ι ℝ}
    (hS₀ : S₀.PosDef) :
    (fun v ↦ f v * Real.log (f v / ((∫ w, f w) * multivariateGaussianPDFReal m₀ S₀ v))) =ᵐ[volume]
      fun v ↦ f v * Real.log (f v) -
        f v * Real.log ((∫ w, f w) * multivariateGaussianPDFReal m₀ S₀ v) := by
  filter_upwards [hnn] with v hv
  rcases hv.eq_or_lt with h0 | hfv
  · simp [← h0]
  · rw [Real.log_div hfv.ne' (mul_pos hpos (multivariateGaussianPDFReal_pos hS₀.det_pos m₀ v)).ne',
      mul_sub]

private lemma mul_log_mul_gaussian_eq {f : EuclideanSpace ℝ ι → ℝ} (hpos : 0 < ∫ v, f v)
    (m₀ : EuclideanSpace ℝ ι) {S₀ : Matrix ι ι ℝ} (hS₀ : S₀.PosDef) :
    (fun v ↦ f v * Real.log ((∫ w, f w) * multivariateGaussianPDFReal m₀ S₀ v)) =
      fun v ↦ (Real.log (∫ w, f w) -
          2⁻¹ * ((Fintype.card ι : ℝ) * Real.log (2 * π) + Real.log S₀.det)) * f v +
        (-2⁻¹) * (f v * ⟪v - m₀, S₀⁻¹.toEuclideanLin (v - m₀)⟫) := funext fun v ↦ by
  rw [Real.log_mul hpos.ne' (multivariateGaussianPDFReal_pos hS₀.det_pos m₀ v).ne',
    log_multivariateGaussianPDFReal m₀ hS₀ v]; ring

private lemma integrable_mul_inner_inv_of_density_moments {f : EuclideanSpace ℝ ι → ℝ}
    (hnn : ∀ᵐ v, 0 ≤ f v) (hf : Integrable f) (h2 : Integrable (fun v ↦ ‖v‖ ^ 2 * f v))
    (hpos : 0 < ∫ v, f v) (m₀ : EuclideanSpace ℝ ι) (S₀ : Matrix ι ι ℝ) :
    Integrable (fun v ↦ f v * ⟪v - m₀, S₀⁻¹.toEuclideanLin (v - m₀)⟫) := by
  let _ := TauCeti.Probability.isProbabilityMeasure_normalizedWithDensity hnn hf hpos
  simpa only [smul_eq_mul] using
    (TauCeti.Probability.integrable_normalizedWithDensity_iff hnn hf hpos _).mp
      (integrable_inner_toEuclideanLin_sub_of_memLp_two
        (TauCeti.Probability.memLp_id_normalizedWithDensity hnn hf h2 hpos) S₀⁻¹ m₀)

private lemma integrable_mul_log_multivariateGaussianPDFReal {f : EuclideanSpace ℝ ι → ℝ}
    (hnn : ∀ᵐ v, 0 ≤ f v) (hf : Integrable f) (h2 : Integrable (fun v ↦ ‖v‖ ^ 2 * f v))
    (hpos : 0 < ∫ v, f v) (m₀ : EuclideanSpace ℝ ι) {S₀ : Matrix ι ι ℝ} (hS₀ : S₀.PosDef) :
    Integrable (fun v ↦ f v * Real.log ((∫ w, f w) * multivariateGaussianPDFReal m₀ S₀ v)) := by
  rw [mul_log_mul_gaussian_eq hpos m₀ hS₀]
  exact (hf.const_mul _).add
    ((integrable_mul_inner_inv_of_density_moments hnn hf h2 hpos m₀ S₀).const_mul _)

/-- Integrability of the Kullback–Leibler integrand `v ↦ f v * log (f v / (ρ * p_{m₀, S₀} v))`. -/
theorem integrable_mul_log_div_multivariateGaussianPDFReal {f : EuclideanSpace ℝ ι → ℝ}
    (hnn : ∀ᵐ v, 0 ≤ f v) (hf : Integrable f) (h2 : Integrable (fun v ↦ ‖v‖ ^ 2 * f v))
    (hflog : Integrable (fun v ↦ f v * Real.log (f v))) (hpos : 0 < ∫ v, f v)
    (m₀ : EuclideanSpace ℝ ι) {S₀ : Matrix ι ι ℝ} (hS₀ : S₀.PosDef) :
    Integrable
      (fun v ↦ f v * Real.log (f v / ((∫ w, f w) * multivariateGaussianPDFReal m₀ S₀ v))) :=
  (integrable_congr (ae_mul_log_div_eq_sub hnn hpos m₀ hS₀)).mpr
    (hflog.sub (integrable_mul_log_multivariateGaussianPDFReal hnn hf h2 hpos m₀ hS₀))

private lemma llr_normalizedWithDensity_multivariateGaussian {f : EuclideanSpace ℝ ι → ℝ}
    (hnn : ∀ᵐ v, 0 ≤ f v) (hf : Integrable f) (hpos : 0 < ∫ v, f v)
    (m₀ : EuclideanSpace ℝ ι) {S₀ : Matrix ι ι ℝ} (hS₀ : S₀.PosDef) :
    llr ((ENNReal.ofReal (∫ w, f w))⁻¹ • (volume.withDensity fun v ↦ ENNReal.ofReal (f v)))
        (multivariateGaussian m₀ S₀) =ᵐ[volume]
      fun v ↦ Real.log (f v / ((∫ w, f w) * multivariateGaussianPDFReal m₀ S₀ v)) := by
  let _ := TauCeti.Probability.isProbabilityMeasure_normalizedWithDensity hnn hf hpos
  have hrn_P : ((ENNReal.ofReal (∫ w, f w))⁻¹ •
        (volume.withDensity fun v ↦ ENNReal.ofReal (f v))).rnDeriv volume =ᵐ[volume]
      fun v ↦ ENNReal.ofReal ((∫ w, f w)⁻¹ * f v) := by
    rw [TauCeti.Probability.normalizedWithDensity_eq hpos]
    exact Measure.rnDeriv_withDensity₀ volume (hf.aemeasurable.const_mul _).ennreal_ofReal
  have hdiv := (volume_absolutelyContinuous_multivariateGaussian m₀ hS₀).ae_le
    (Measure.rnDeriv_eq_div (TauCeti.Probability.ac_normalizedWithDensity_volume hpos)
      (multivariateGaussian_absolutelyContinuous_volume m₀ hS₀))
  filter_upwards [hdiv, hrn_P, rnDeriv_multivariateGaussian hS₀ m₀, hnn] with v hx h1 h2 hv
  have hp := multivariateGaussianPDFReal_pos hS₀.det_pos m₀ v
  rw [llr, hx, h1, h2, ENNReal.toReal_div,
    ENNReal.toReal_ofReal (mul_nonneg (inv_nonneg.mpr hpos.le) hv), toReal_multivariateGaussianPDF]
  congr 1; field_simp [hpos.ne', hp.ne']

private lemma integrable_llr_normalizedWithDensity {f : EuclideanSpace ℝ ι → ℝ}
    (hnn : ∀ᵐ v, 0 ≤ f v) (hf : Integrable f) (h2 : Integrable (fun v ↦ ‖v‖ ^ 2 * f v))
    (hflog : Integrable (fun v ↦ f v * Real.log (f v))) (hpos : 0 < ∫ v, f v)
    (m₀ : EuclideanSpace ℝ ι) {S₀ : Matrix ι ι ℝ} (hS₀ : S₀.PosDef) :
    Integrable
      (llr ((ENNReal.ofReal (∫ w, f w))⁻¹ • (volume.withDensity fun v ↦ ENNReal.ofReal (f v)))
        (multivariateGaussian m₀ S₀))
      ((ENNReal.ofReal (∫ w, f w))⁻¹ • (volume.withDensity fun v ↦ ENNReal.ofReal (f v))) := by
  let _ := TauCeti.Probability.isProbabilityMeasure_normalizedWithDensity hnn hf hpos
  rw [integrable_congr ((TauCeti.Probability.ac_normalizedWithDensity_volume hpos).ae_le
      (llr_normalizedWithDensity_multivariateGaussian hnn hf hpos m₀ hS₀)),
    TauCeti.Probability.integrable_normalizedWithDensity_iff hnn hf hpos]
  simpa only [smul_eq_mul] using
    integrable_mul_log_div_multivariateGaussianPDFReal hnn hf h2 hflog hpos m₀ hS₀

private lemma klDiv_normalizedWithDensity_multivariateGaussian_ne_top {f : EuclideanSpace ℝ ι → ℝ}
    (hnn : ∀ᵐ v, 0 ≤ f v) (hf : Integrable f) (h2 : Integrable (fun v ↦ ‖v‖ ^ 2 * f v))
    (hflog : Integrable (fun v ↦ f v * Real.log (f v))) (hpos : 0 < ∫ v, f v)
    (m₀ : EuclideanSpace ℝ ι) {S₀ : Matrix ι ι ℝ} (hS₀ : S₀.PosDef) :
    klDiv ((ENNReal.ofReal (∫ w, f w))⁻¹ • (volume.withDensity fun v ↦ ENNReal.ofReal (f v)))
        (multivariateGaussian m₀ S₀) ≠ ∞ := by
  let _ := TauCeti.Probability.isProbabilityMeasure_normalizedWithDensity hnn hf hpos
  exact klDiv_ne_top ((TauCeti.Probability.ac_normalizedWithDensity_volume hpos).trans
      (volume_absolutelyContinuous_multivariateGaussian m₀ hS₀))
    (integrable_llr_normalizedWithDensity hnn hf h2 hflog hpos m₀ hS₀)

/-- Exact bridge relating the relative entropy integral `∫ f * log (f / (ρ * p_{m₀, S₀}))` to
`ρ * (klDiv P_f (multivariateGaussian m₀ S₀)).toReal` for the normalized law `P_f`. -/
theorem integral_mul_log_div_multivariateGaussianPDFReal_eq_klDiv {f : EuclideanSpace ℝ ι → ℝ}
    (hnn : ∀ᵐ v, 0 ≤ f v) (hf : Integrable f) (h2 : Integrable (fun v ↦ ‖v‖ ^ 2 * f v))
    (hflog : Integrable (fun v ↦ f v * Real.log (f v))) (hpos : 0 < ∫ v, f v)
    (m₀ : EuclideanSpace ℝ ι) {S₀ : Matrix ι ι ℝ} (hS₀ : S₀.PosDef) :
    ∫ v, f v * Real.log (f v / ((∫ w, f w) * multivariateGaussianPDFReal m₀ S₀ v)) =
      (∫ w, f w) *
        (klDiv ((ENNReal.ofReal (∫ w, f w))⁻¹ •
            (volume.withDensity fun v ↦ ENNReal.ofReal (f v)))
          (multivariateGaussian m₀ S₀)).toReal := by
  let _ := TauCeti.Probability.isProbabilityMeasure_normalizedWithDensity hnn hf hpos
  have hac_vol := TauCeti.Probability.ac_normalizedWithDensity_volume hpos
  rw [toReal_klDiv (hac_vol.trans (volume_absolutelyContinuous_multivariateGaussian m₀ hS₀))
      (integrable_llr_normalizedWithDensity hnn hf h2 hflog hpos m₀ hS₀),
    probReal_univ, probReal_univ, add_sub_cancel_right,
    integral_congr_ae (hac_vol.ae_le
      (llr_normalizedWithDensity_multivariateGaussian hnn hf hpos m₀ hS₀)),
    TauCeti.Probability.integral_normalizedWithDensity hnn hf hpos]
  simp only [smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]

/-- Nonnegativity of `∫ f * log (f / (ρ * p_{m₀, S₀}))` against any nondegenerate scaled
Gaussian `ρ * p_{m₀, S₀}`. -/
theorem integral_mul_log_div_multivariateGaussianPDFReal_nonneg {f : EuclideanSpace ℝ ι → ℝ}
    (hnn : ∀ᵐ v, 0 ≤ f v) (hf : Integrable f) (h2 : Integrable (fun v ↦ ‖v‖ ^ 2 * f v))
    (hflog : Integrable (fun v ↦ f v * Real.log (f v))) (hpos : 0 < ∫ v, f v)
    (m₀ : EuclideanSpace ℝ ι) {S₀ : Matrix ι ι ℝ} (hS₀ : S₀.PosDef) :
    0 ≤ ∫ v, f v * Real.log (f v / ((∫ w, f w) * multivariateGaussianPDFReal m₀ S₀ v)) := by
  rw [integral_mul_log_div_multivariateGaussianPDFReal_eq_klDiv hnn hf h2 hflog hpos m₀ hS₀]
  exact mul_nonneg hpos.le ENNReal.toReal_nonneg

/-- Exact relative-entropy difference identity relative to any scaled nondegenerate Gaussian
with mean `densityMean f` and covariance `S'` satisfying
`(S'⁻¹ * densityCovMatrix f).trace = Fintype.card ι`:
`∫ f * log (f / M_{m_f, S'}) = ∫ f * log f - ∫ M_{m_f, S'} * log M_{m_f, S'}`. -/
theorem integral_mul_log_div_multivariateGaussianPDFReal_eq_sub_of_trace_inv_mul
    {f : EuclideanSpace ℝ ι → ℝ} (hnn : ∀ᵐ v, 0 ≤ f v) (hf : Integrable f)
    (h2 : Integrable (fun v ↦ ‖v‖ ^ 2 * f v))
    (hflog : Integrable (fun v ↦ f v * Real.log (f v))) (hpos : 0 < ∫ v, f v)
    {S' : Matrix ι ι ℝ} (hS' : S'.PosDef)
    (htr : (S'⁻¹ * densityCovMatrix f).trace = Fintype.card ι) :
    ∫ v, f v * Real.log (f v / ((∫ w, f w) *
        multivariateGaussianPDFReal (densityMean f) S' v)) =
      (∫ v, f v * Real.log (f v)) -
        ∫ v, ((∫ w, f w) * multivariateGaussianPDFReal (densityMean f) S' v) *
          Real.log ((∫ w, f w) * multivariateGaussianPDFReal (densityMean f) S' v) := by
  let _ := TauCeti.Probability.isProbabilityMeasure_normalizedWithDensity hnn hf hpos
  have hq : ∫ v, f v * ⟪v - densityMean f, S'⁻¹.toEuclideanLin (v - densityMean f)⟫ =
      (∫ w, f w) * (Fintype.card ι : ℝ) := by
    have hid := integral_inner_toEuclideanLin_sub_eq_trace_add
      (TauCeti.Probability.memLp_id_normalizedWithDensity hnn hf h2 hpos) hS'.inv.isHermitian
      (densityMean f)
    rw [← TauCeti.Probability.densityMean_eq_integral_withDensity hnn hf hpos,
      ← TauCeti.Probability.densityCovMatrix_eq_covMatrix_withDensity hnn hf h2 hpos,
      sub_self, map_zero, inner_zero_right, add_zero, htr,
      TauCeti.Probability.integral_normalizedWithDensity hnn hf hpos] at hid
    simpa only [smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul] using
      congrArg ((∫ w, f w) * ·) hid
  have hlog : ∫ v, f v * Real.log ((∫ w, f w) *
        multivariateGaussianPDFReal (densityMean f) S' v) =
      ∫ v, ((∫ w, f w) * multivariateGaussianPDFReal (densityMean f) S' v) *
        Real.log ((∫ w, f w) * multivariateGaussianPDFReal (densityMean f) S' v) := by
    rw [mul_log_mul_gaussian_eq hpos (densityMean f) hS',
      integral_add (hf.const_mul _)
        ((integrable_mul_inner_inv_of_density_moments hnn hf h2 hpos (densityMean f) S').const_mul
          _),
      integral_const_mul, integral_const_mul, hq,
      integral_smul_multivariateGaussianPDFReal_mul_log hpos.le (densityMean f) hS',
      Real.log_mul (by positivity : (2 * π : ℝ) ≠ 0) (Real.exp_pos 1).ne', Real.log_exp]; ring
  rw [integral_congr_ae (ae_mul_log_div_eq_sub hnn hpos (densityMean f) hS'),
    integral_sub hflog (integrable_mul_log_multivariateGaussianPDFReal hnn hf h2 hpos
      (densityMean f) hS'), hlog]

/-- Exact relative-entropy identity relative to the ellipsoidal Maxwellian `M₁`:
`∫ f * log (f / M₁) = ∫ f * log f - ∫ M₁ * log M₁`. -/
theorem integral_mul_log_div_multivariateGaussianPDFReal_eq_sub_cov
    {f : EuclideanSpace ℝ ι → ℝ} (hnn : ∀ᵐ v, 0 ≤ f v) (hf : Integrable f)
    (h2 : Integrable (fun v ↦ ‖v‖ ^ 2 * f v))
    (hflog : Integrable (fun v ↦ f v * Real.log (f v))) (hpos : 0 < ∫ v, f v) :
    ∫ v, f v * Real.log (f v / ((∫ w, f w) *
        multivariateGaussianPDFReal (densityMean f) (densityCovMatrix f) v)) =
      (∫ v, f v * Real.log (f v)) -
        ∫ v, ((∫ w, f w) *
            multivariateGaussianPDFReal (densityMean f) (densityCovMatrix f) v) *
          Real.log ((∫ w, f w) *
            multivariateGaussianPDFReal (densityMean f) (densityCovMatrix f) v) := by
  have hΘ := posDef_densityCovMatrix hnn hf h2 hpos
  exact integral_mul_log_div_multivariateGaussianPDFReal_eq_sub_of_trace_inv_mul
    hnn hf h2 hflog hpos hΘ
    (by rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hΘ.det_pos.ne'), Matrix.trace_one])

/-- Exact relative-entropy identity relative to the isotropic Maxwellian `M₀`:
`∫ f * log (f / M₀) = ∫ f * log f - ∫ M₀ * log M₀`. -/
theorem integral_mul_log_div_multivariateGaussianPDFReal_eq_sub_iso [Nonempty ι]
    {f : EuclideanSpace ℝ ι → ℝ} (hnn : ∀ᵐ v, 0 ≤ f v) (hf : Integrable f)
    (h2 : Integrable (fun v ↦ ‖v‖ ^ 2 * f v))
    (hflog : Integrable (fun v ↦ f v * Real.log (f v))) (hpos : 0 < ∫ v, f v) :
    ∫ v, f v * Real.log (f v / ((∫ w, f w) *
        multivariateGaussianPDFReal (densityMean f)
          (Matrix.isotropicBlend 0 (densityCovMatrix f)) v)) =
      (∫ v, f v * Real.log (f v)) -
        ∫ v, ((∫ w, f w) *
            multivariateGaussianPDFReal (densityMean f)
              (Matrix.isotropicBlend 0 (densityCovMatrix f)) v) *
          Real.log ((∫ w, f w) *
            multivariateGaussianPDFReal (densityMean f)
              (Matrix.isotropicBlend 0 (densityCovMatrix f)) v) := by
  have hΘ := posDef_densityCovMatrix hnn hf h2 hpos
  have hc_pos : 0 < (densityCovMatrix f).trace / Fintype.card ι :=
    div_pos hΘ.trace_pos (Nat.cast_pos.mpr Fintype.card_pos)
  have hinv : (Matrix.isotropicBlend 0 (densityCovMatrix f))⁻¹ =
      ((densityCovMatrix f).trace / Fintype.card ι)⁻¹ • (1 : Matrix ι ι ℝ) := by
    rw [Matrix.isotropicBlend_zero]
    exact Matrix.inv_eq_right_inv (by rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      smul_smul, mul_inv_cancel₀ hc_pos.ne', one_smul])
  refine integral_mul_log_div_multivariateGaussianPDFReal_eq_sub_of_trace_inv_mul
    hnn hf h2 hflog hpos (posDef_isotropicBlend_zero hΘ) ?_
  rw [hinv, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul]
  field_simp [hΘ.trace_pos.ne']

/-- **ALPP moment-matched Gaussian H-ordering**: `H(M₁) ≤ H(f)`. -/
theorem integral_smul_multivariateGaussian_cov_le_integral_mul_log
    {f : EuclideanSpace ℝ ι → ℝ} (hnn : ∀ᵐ v, 0 ≤ f v) (hf : Integrable f)
    (h2 : Integrable (fun v ↦ ‖v‖ ^ 2 * f v))
    (hflog : Integrable (fun v ↦ f v * Real.log (f v))) (hpos : 0 < ∫ v, f v) :
    (∫ v, ((∫ w, f w) *
          multivariateGaussianPDFReal (densityMean f) (densityCovMatrix f) v) *
        Real.log ((∫ w, f w) *
          multivariateGaussianPDFReal (densityMean f) (densityCovMatrix f) v)) ≤
      ∫ v, f v * Real.log (f v) := by
  have hnonneg := integral_mul_log_div_multivariateGaussianPDFReal_nonneg hnn hf h2 hflog hpos
    (densityMean f) (posDef_densityCovMatrix hnn hf h2 hpos)
  rw [integral_mul_log_div_multivariateGaussianPDFReal_eq_sub_cov hnn hf h2 hflog hpos] at hnonneg
  linarith
end ALPPAndKLBridge

section EntropyProduction

/-- **Supporting-line entropy production bound**: for a.e. positive `f` and a.e. nonnegative `M`
with equal mass `∫ M = ∫ f`, `∫ (M - f) * log f ≤ ∫ M * log M - ∫ f * log f`. -/
theorem integral_sub_mul_log_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {M f : α → ℝ} (hM_nn : ∀ᵐ v ∂μ, 0 ≤ M v) (hf_pos : ∀ᵐ v ∂μ, 0 < f v)
    (hM : Integrable M μ) (hf : Integrable f μ)
    (hM_log : Integrable (fun v ↦ M v * Real.log (M v)) μ)
    (hf_log : Integrable (fun v ↦ f v * Real.log (f v)) μ)
    (hprod : Integrable (fun v ↦ (M v - f v) * Real.log (f v)) μ)
    (hmass : ∫ v, M v ∂μ = ∫ v, f v ∂μ) :
    ∫ v, (M v - f v) * Real.log (f v) ∂μ ≤
      (∫ v, M v * Real.log (M v) ∂μ) - (∫ v, f v * Real.log (f v) ∂μ) := by
  have hint : (∫ v, (M v - f v) * Real.log (f v) + (M - f) v ∂μ) ≤
      ∫ v, M v * Real.log (M v) - f v * Real.log (f v) ∂μ :=
    integral_mono_ae (hprod.add (hM.sub hf)) (hM_log.sub hf_log) <| by
      filter_upwards [hf_pos, hM_nn] with v hfv hMv
      change (M v - f v) * Real.log (f v) + (M v - f v) ≤ _
      linarith [Real.mul_log_sub_mul_log_ge hfv hMv]
  rw [integral_add hprod (hM.sub hf)] at hint
  simp only [Pi.sub_apply] at hint
  rwa [integral_sub hM hf, hmass, sub_self, add_zero, integral_sub hM_log hf_log] at hint

/-- Sharpness counterexample showing that the strict positivity hypothesis `∀ᵐ v ∂μ, 0 < f v` in
`integral_sub_mul_log_le` cannot be weakened to nonnegativity `0 ≤ f` under Mathlib's totalized
`Real.log 0 = 0`: compactly supported uniform densities on `[0, 4]` and `[0, 8]` satisfy every
integrability, nonnegativity, and equal-mass hypothesis while strictly reversing the inequality. -/
theorem exists_integral_sub_mul_log_gt_of_compact_support :
    ∃ f M : ℝ → ℝ,
      (∀ v, 0 ≤ f v) ∧ (∀ v, 0 ≤ M v) ∧
      Integrable f ∧ Integrable M ∧
      Integrable (fun v ↦ M v * Real.log (M v)) ∧
      Integrable (fun v ↦ f v * Real.log (f v)) ∧
      Integrable (fun v ↦ (M v - f v) * Real.log (f v)) ∧
      (∫ v, M v = ∫ v, f v) ∧
      ((∫ v, M v * Real.log (M v)) - (∫ v, f v * Real.log (f v)) <
        ∫ v, (M v - f v) * Real.log (f v)) := by
  let f : ℝ → ℝ := (Icc (0 : ℝ) 4).indicator fun _ ↦ (4 : ℝ)⁻¹
  let M : ℝ → ℝ := (Icc (0 : ℝ) 8).indicator fun _ ↦ (8 : ℝ)⁻¹
  have hind_int : ∀ {b c : ℝ}, Integrable ((Icc (0 : ℝ) b).indicator fun _ ↦ c) := fun {b c} ↦
    (integrableOn_const (C := c) (hs := measure_Icc_lt_top.ne)).integrable_indicator
      measurableSet_Icc
  have hind_val : ∀ {b c : ℝ}, 0 ≤ b →
      ∫ v, (Icc (0 : ℝ) b).indicator (fun _ ↦ c) v = b * c := fun {b c} hb ↦ by
    rw [integral_indicator_const _ measurableSet_Icc, Real.volume_real_Icc_of_le hb]
    simp [smul_eq_mul]
  have hf_log_eq : (fun v ↦ f v * Real.log (f v)) =
      (Icc (0 : ℝ) 4).indicator fun _ ↦ (4 : ℝ)⁻¹ * Real.log ((4 : ℝ)⁻¹) :=
    funext fun v ↦ by by_cases hv : v ∈ Icc (0 : ℝ) 4 <;> simp [f, hv]
  have hM_log_eq : (fun v ↦ M v * Real.log (M v)) =
      (Icc (0 : ℝ) 8).indicator fun _ ↦ (8 : ℝ)⁻¹ * Real.log ((8 : ℝ)⁻¹) :=
    funext fun v ↦ by by_cases hv : v ∈ Icc (0 : ℝ) 8 <;> simp [M, hv]
  have hprod_eq : (fun v ↦ (M v - f v) * Real.log (f v)) =
      (Icc (0 : ℝ) 4).indicator fun _ ↦ -((8 : ℝ)⁻¹ * Real.log ((4 : ℝ)⁻¹)) := funext fun v ↦ by
    by_cases hv : v ∈ Icc (0 : ℝ) 4
    · have hv8 : v ∈ Icc (0 : ℝ) 8 := ⟨hv.1, hv.2.trans (by norm_num)⟩
      simp [f, M, hv, hv8]; ring
    · simp [f, hv]
  refine ⟨f, M, fun v ↦ indicator_nonneg (fun _ _ ↦ by norm_num) v,
    fun v ↦ indicator_nonneg (fun _ _ ↦ by norm_num) v, hind_int, hind_int,
    hM_log_eq ▸ hind_int, hf_log_eq ▸ hind_int, hprod_eq ▸ hind_int, ?_, ?_⟩
  · change ∫ v, (Icc (0 : ℝ) 8).indicator (fun _ ↦ (8 : ℝ)⁻¹) v =
      ∫ v, (Icc (0 : ℝ) 4).indicator (fun _ ↦ (4 : ℝ)⁻¹) v
    rw [hind_val (by norm_num), hind_val (by norm_num)]; norm_num
  · have hM_H : ∫ v, M v * Real.log (M v) = -3 * Real.log 2 := by
      rw [hM_log_eq, hind_val (by norm_num), Real.log_inv, show (8 : ℝ) = 2 ^ 3 by norm_num,
        Real.log_pow]; push_cast; ring
    have hf_H : ∫ v, f v * Real.log (f v) = -2 * Real.log 2 := by
      rw [hf_log_eq, hind_val (by norm_num), Real.log_inv, show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.log_pow]; push_cast; ring
    have hprod_val : ∫ v, (M v - f v) * Real.log (f v) = Real.log 2 := by
      rw [hprod_eq, hind_val (by norm_num), Real.log_inv, show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.log_pow]; push_cast; ring
    rw [hM_H, hf_H, hprod_val]; linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
end EntropyProduction

section GaussianLowerBound

private lemma strictMonoOn_kineticEnvelope {r : ℝ} (hr : 0 ≤ r) :
    StrictMonoOn (fun y : ℝ ↦ y * (1 + r + |Real.log y|)) (Ioi 0) := by
  have hle1 : ∀ ⦃y₁ y₂ : ℝ⦄, 0 < y₁ → y₁ < y₂ → y₂ ≤ 1 →
      y₁ * (1 + r + |Real.log y₁|) < y₂ * (1 + r + |Real.log y₂|) := fun y₁ y₂ hy₁ hy₁₂ hy₂1 ↦ by
    rw [abs_of_nonpos (Real.log_nonpos hy₁.le (hy₁₂.le.trans hy₂1)),
      abs_of_nonpos (Real.log_nonpos (hy₁.trans hy₁₂).le hy₂1)]
    have hlog := Real.log_lt_sub_one_of_pos (div_pos (hy₁.trans hy₁₂) hy₁)
      (ne_of_gt ((one_lt_div hy₁).mpr hy₁₂))
    rw [Real.log_div (hy₁.trans hy₁₂).ne' hy₁.ne'] at hlog
    have hmul : y₁ * (Real.log y₂ - Real.log y₁) < y₂ - y₁ := by
      have h1 := mul_lt_mul_of_pos_left hlog hy₁
      rw [mul_sub, mul_sub, mul_div_cancel₀ _ hy₁.ne', mul_one] at h1; linarith
    have hpos1 : 0 ≤ (y₂ - y₁) * (r - Real.log y₂) :=
      mul_nonneg (sub_pos.mpr hy₁₂).le (by linarith [Real.log_nonpos (hy₁.trans hy₁₂).le hy₂1])
    nlinarith
  have hge1 : ∀ ⦃y₁ y₂ : ℝ⦄, 1 ≤ y₁ → y₁ < y₂ →
      y₁ * (1 + r + |Real.log y₁|) < y₂ * (1 + r + |Real.log y₂|) := fun y₁ y₂ hy₁ hy₁₂ ↦ by
    have hl1 := Real.log_nonneg hy₁
    rw [abs_of_nonneg hl1, abs_of_nonneg (Real.log_nonneg (hy₁.trans hy₁₂.le))]
    exact mul_lt_mul' hy₁₂.le (by linarith [Real.log_lt_log (by linarith) hy₁₂])
      (by positivity) (by linarith)
  intro y₁ hy₁ y₂ hy₂ hy₁₂
  rcases le_or_gt y₂ 1 with hy₂1 | hy₂1
  · exact hle1 hy₁ hy₁₂ hy₂1
  · rcases le_or_gt 1 y₁ with hy₁1 | hy₁1
    · exact hge1 hy₁1 hy₁₂
    · exact (hle1 hy₁ hy₁1 le_rfl).trans (hge1 le_rfl hy₂1)

private lemma aestronglyMeasurable_of_gaussian_lower_bound {ι : Type*} [Fintype ι]
    {f : EuclideanSpace ℝ ι → ℝ} (hf_pos : ∀ v, 0 < f v)
    (hint : Integrable (fun v ↦ f v * (1 + ‖v‖ ^ 2 + |Real.log (f v)|))) :
    AEStronglyMeasurable f := by
  let H : EuclideanSpace ℝ ι → ℝ := fun v ↦ f v * (1 + ‖v‖ ^ 2 + |Real.log (f v)|)
  let H' : EuclideanSpace ℝ ι → ℝ := hint.aestronglyMeasurable.aemeasurable.mk H
  let F : {q : ℚ // 0 < q} → EuclideanSpace ℝ ι → ℝ≥0∞ := fun q v ↦
    if H' v ≤ (q.val : ℝ) * (1 + ‖v‖ ^ 2 + |Real.log (q.val : ℝ)|)
    then ENNReal.ofReal (q.val : ℝ) else ⊤
  have hF_meas : ∀ q, Measurable (F q) := fun q ↦ Measurable.ite
    (measurableSet_le hint.aestronglyMeasurable.aemeasurable.measurable_mk (by fun_prop))
    measurable_const measurable_const
  refine ⟨fun v ↦ (⨅ q, F q v).toReal,
    (Measurable.iInf hF_meas).ennreal_toReal.stronglyMeasurable, ?_⟩
  filter_upwards [hint.aestronglyMeasurable.aemeasurable.ae_eq_mk] with v hv
  change f v * (1 + ‖v‖ ^ 2 + |Real.log (f v)|) = H' v at hv
  have hmono := strictMonoOn_kineticEnvelope (sq_nonneg ‖v‖)
  have hle_q : ∀ {q : ℚ}, f v < q → (⨅ r, F r v) ≤ ENNReal.ofReal (q : ℝ) := fun {q} hfq ↦ by
    have hqp : 0 < q := by exact_mod_cast (hf_pos v).trans hfq
    have hcond : H' v ≤ (q : ℝ) * (1 + ‖v‖ ^ 2 + |Real.log (q : ℝ)|) := by
      rw [← hv]; exact (hmono (hf_pos v) (Set.mem_Ioi.mpr (by exact_mod_cast hqp)) hfq).le
    exact (iInf_le (fun r ↦ F r v) ⟨q, hqp⟩).trans (by simp [F, hcond])
  have hge : ENNReal.ofReal (f v) ≤ ⨅ q, F q v := le_iInf fun q ↦ by
    by_cases hcond : H' v ≤ (q.val : ℝ) * (1 + ‖v‖ ^ 2 + |Real.log (q.val : ℝ)|)
    · simp only [F, ite_eq_left hcond]
      refine ENNReal.ofReal_le_ofReal (not_lt.mp fun hlt ↦ ?_)
      rw [← hv] at hcond
      exact not_lt_of_ge hcond (hmono (Set.mem_Ioi.mpr (by exact_mod_cast q.property))
          (hf_pos v) hlt)
    · simp only [F, ite_eq_right hcond, le_top]
  have hle : ⨅ q, F q v ≤ ENNReal.ofReal (f v) := by
    by_contra hlt; push Not at hlt
    obtain ⟨q₀, hq₀, _⟩ := exists_rat_btwn (lt_add_one (f v))
    have htop : (⨅ q, F q v) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hle_q hq₀)
    have hy_gt : f v < (⨅ q, F q v).toReal := (ENNReal.ofReal_lt_ofReal_iff
      (ENNReal.toReal_pos (lt_of_le_of_lt bot_le hlt).ne' htop)).mp
      (by simpa [ENNReal.ofReal_toReal htop] using hlt)
    obtain ⟨q, hq1, _⟩ := exists_rat_btwn hy_gt
    have h1 := (ENNReal.ofReal_toReal htop).symm ▸ hle_q hq1
    linarith [(ENNReal.ofReal_le_ofReal_iff (by exact_mod_cast (hf_pos v).trans hq1 |>.le)).mp h1]
  simp [le_antisymm hle hge, (hf_pos v).le]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Kinetic Gaussian lower-bound integrability criterion**: if `f(v) ≥ a * exp (-b * ‖v‖ ^ 2)`
for `a, b > 0` and `f * (1 + ‖v‖ ^ 2 + |log f|)` is integrable on `EuclideanSpace ℝ ι`, then `f`
is everywhere positive with positive integral, all kinetic moments (`f`, `‖v‖ ^ 2 * f`, `f • v`,
`f * log f`) are integrable, and both the entropy-production integrand `(M - f) * log f` and the
KL integrand `f * log (f / M)` are integrable for any positive-definite scaled Gaussian `M`. -/
theorem integrable_kinetic_moments_of_gaussian_lower_bound {f : EuclideanSpace ℝ ι → ℝ}
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hlow : ∀ v, a * Real.exp (-b * ‖v‖ ^ 2) ≤ f v)
    (hint : Integrable (fun v ↦ f v * (1 + ‖v‖ ^ 2 + |Real.log (f v)|))) :
    (∀ v, 0 < f v) ∧ (0 < ∫ v, f v) ∧ Integrable f ∧ Integrable (fun v ↦ ‖v‖ ^ 2 * f v) ∧
    Integrable (fun v ↦ f v • v) ∧ Integrable (fun v ↦ f v * Real.log (f v)) ∧
    (∀ (m : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ), S.PosDef →
      Integrable (fun v ↦ ((∫ w, f w) * multivariateGaussianPDFReal m S v - f v) *
        Real.log (f v))) ∧
    (∀ (m : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ), S.PosDef →
      Integrable (fun v ↦ f v *
        Real.log (f v / ((∫ w, f w) * multivariateGaussianPDFReal m S v)))) := by
  have hf_pos : ∀ v, 0 < f v := fun v ↦ lt_of_lt_of_le (by positivity) (hlow v)
  have hf_asm := aestronglyMeasurable_of_gaussian_lower_bound hf_pos hint
  have hf_int : Integrable f := hint.mono' hf_asm (.of_forall fun v ↦ by
    rw [Real.norm_of_nonneg (hf_pos v).le]
    nlinarith [hf_pos v, sq_nonneg ‖v‖, abs_nonneg (Real.log (f v))])
  have h2_int : Integrable (fun v ↦ ‖v‖ ^ 2 * f v) :=
    hint.mono' ((continuous_norm.pow 2).aestronglyMeasurable.mul hf_asm) (.of_forall fun v ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hf_pos v).le)]
      nlinarith [hf_pos v, abs_nonneg (Real.log (f v))])
  have hflog_int : Integrable (fun v ↦ f v * Real.log (f v)) :=
    hint.mono' (hf_asm.mul hf_asm.aemeasurable.log.aestronglyMeasurable) (.of_forall fun v ↦ by
      rw [norm_mul, Real.norm_of_nonneg (hf_pos v).le, Real.norm_eq_abs]
      nlinarith [hf_pos v, sq_nonneg ‖v‖])
  have hpos : 0 < ∫ v, f v := by
    set S₀ : Matrix ι ι ℝ := (2 * b)⁻¹ • (1 : Matrix ι ι ℝ)
    have hS₀ : S₀.PosDef := Matrix.PosDef.one.smul (by positivity)
    set c : ℝ := a * ((2 * π) ^ ((Fintype.card ι : ℝ) / 2) * S₀.det ^ ((1 : ℝ) / 2))
    have hc : 0 < c := by have := hS₀.det_pos; positivity
    have hinv₀ : S₀⁻¹ = (2 * b) • (1 : Matrix ι ι ℝ) := Matrix.inv_eq_right_inv (by
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
        inv_mul_cancel₀ (by positivity), one_smul])
    have hlin : ∀ v : EuclideanSpace ℝ ι, S₀⁻¹.toEuclideanLin v = (2 * b) • v := fun v ↦ by
      rw [hinv₀]; ext i; simp [Matrix.toEuclideanLin]
    have hgauss : ∀ v : EuclideanSpace ℝ ι,
        c * multivariateGaussianPDFReal 0 S₀ v = a * Real.exp (-b * ‖v‖ ^ 2) := fun v ↦ by
      have hexp : Real.exp (-⟪v - 0, S₀⁻¹.toEuclideanLin (v - 0)⟫ / 2) =
          Real.exp (-b * ‖v‖ ^ 2) := by
        rw [sub_zero, hlin, real_inner_smul_right, real_inner_self_eq_norm_sq]; congr 1; ring
      rw [multivariateGaussianPDFReal_def]; dsimp only [c]
      rw [hexp, neg_div, Real.rpow_neg (by positivity), neg_div, Real.rpow_neg hS₀.det_pos.le]
      field_simp [(Real.rpow_pos_of_pos hS₀.det_pos _).ne']
    have hc_int := integral_mul_multivariateGaussianPDFReal 0 hS₀ c
    have hmono := integral_mono (integrable_mul_multivariateGaussianPDFReal 0 hS₀ c) hf_int
      fun v ↦ (hgauss v).le.trans (hlow v)
    linarith
  have hid_int := TauCeti.Probability.integrable_id_of_density_moments
    (.of_forall fun v ↦ (hf_pos v).le) hf_int h2_int hpos
  have hprod_int : ∀ (m : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ), S.PosDef →
      Integrable (fun v ↦ ((∫ w, f w) * multivariateGaussianPDFReal m S v - f v) *
        Real.log (f v)) := fun m S hS ↦ by
    set C₀ : ℝ := (2 * π) ^ (-(Fintype.card ι : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2)
    have hC₀ : 0 ≤ C₀ := by have := hS.det_pos; positivity
    have hp_le : ∀ v, multivariateGaussianPDFReal m S v ≤ C₀ := fun v ↦ by
      rw [multivariateGaussianPDFReal_def]; dsimp only
      exact mul_le_of_le_one_right hC₀ (Real.exp_le_one_iff.mpr
        (by linarith [inner_toEuclideanLin_nonneg hS.inv.posSemidef (v - m)]))
    have hp_log : Integrable (fun v ↦ multivariateGaussianPDFReal m S v * Real.log (f v)) := by
      have hdom : Integrable (fun v ↦ C₀ * (f v * (1 + ‖v‖ ^ 2 + |Real.log (f v)|)) +
          (|Real.log a| * multivariateGaussianPDFReal m S v +
            b * (‖v‖ ^ 2 * (1 * multivariateGaussianPDFReal m S v)))) :=
        (hint.const_mul C₀).add ((integrable_mul_multivariateGaussianPDFReal m hS _).add
          ((integrable_norm_sq_mul_multivariateGaussianPDFReal m hS 1).const_mul b))
      refine hdom.mono' ((measurable_multivariateGaussianPDFReal m S).aestronglyMeasurable.mul
        hf_asm.aemeasurable.log.aestronglyMeasurable) (.of_forall fun v ↦ ?_)
      have hp_nn := multivariateGaussianPDFReal_nonneg m S v
      rw [norm_mul, Real.norm_of_nonneg hp_nn, Real.norm_eq_abs]
      rcases le_or_gt 1 (f v) with hfv1 | hfv1
      · have hlog_nn := Real.log_nonneg hfv1; rw [abs_of_nonneg hlog_nn]
        have h1 := mul_le_mul (hp_le v)
          (show Real.log (f v) ≤ f v * (1 + ‖v‖ ^ 2 + Real.log (f v)) by nlinarith [sq_nonneg ‖v‖])
          hlog_nn hC₀
        nlinarith [show 0 ≤ |Real.log a| * multivariateGaussianPDFReal m S v +
          b * (‖v‖ ^ 2 * (1 * multivariateGaussianPDFReal m S v)) by positivity]
      · have hlog_low : Real.log a - b * ‖v‖ ^ 2 ≤ Real.log (f v) := by
          simpa [Real.log_mul ha.ne' (Real.exp_pos _).ne'] using
            Real.log_le_log (by positivity) (hlow v)
        have habs : |Real.log (f v)| ≤ |Real.log a| + b * ‖v‖ ^ 2 := by
          rw [abs_of_neg (Real.log_neg (hf_pos v) hfv1)]; linarith [neg_le_abs (Real.log a)]
        nlinarith [hp_nn, mul_nonneg hC₀ (mul_nonneg (hf_pos v).le (by positivity :
          0 ≤ 1 + ‖v‖ ^ 2 + |Real.log (f v)|))]
    rw [show (fun v ↦ ((∫ w, f w) * multivariateGaussianPDFReal m S v - f v) * Real.log (f v)) =
        fun v ↦ (∫ w, f w) * (multivariateGaussianPDFReal m S v * Real.log (f v)) -
          f v * Real.log (f v) from funext fun v ↦ by ring]
    exact (hp_log.const_mul _).sub hflog_int
  exact ⟨hf_pos, hpos, hf_int, h2_int, hid_int, hflog_int, hprod_int, fun m S hS ↦
    integrable_mul_log_div_multivariateGaussianPDFReal
      (.of_forall fun v ↦ (hf_pos v).le) hf_int h2_int hflog_int hpos m hS⟩
end GaussianLowerBound

section BimodalWitness

private noncomputable def bimodalE0 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1

private noncomputable def bimodalMix (v : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  2⁻¹ * multivariateGaussianPDFReal bimodalE0 1 v +
    2⁻¹ * multivariateGaussianPDFReal (-bimodalE0) 1 v

private noncomputable def bimodalCovTarget : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal fun i : Fin 3 ↦ if i = 0 then (2 : ℝ) else 1

private noncomputable def bimodalMixMeas : Measure (EuclideanSpace ℝ (Fin 3)) :=
  (ENNReal.ofReal (∫ w, bimodalMix w))⁻¹ •
    (volume.withDensity fun v ↦ ENNReal.ofReal (bimodalMix v))

private lemma bimodalMix_pos (v : EuclideanSpace ℝ (Fin 3)) : 0 < bimodalMix v :=
  add_pos (mul_pos (by norm_num) (multivariateGaussianPDFReal_pos (by norm_num) bimodalE0 v))
    (mul_pos (by norm_num) (multivariateGaussianPDFReal_pos (by norm_num) (-bimodalE0) v))

private lemma bimodalCovTarget_posDef : bimodalCovTarget.PosDef :=
  Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num

private lemma bimodalMix_integrable : Integrable bimodalMix :=
  (integrable_mul_multivariateGaussianPDFReal bimodalE0 Matrix.PosDef.one 2⁻¹).add
    (integrable_mul_multivariateGaussianPDFReal (-bimodalE0) Matrix.PosDef.one 2⁻¹)

private lemma bimodalMix_sq_integrable : Integrable (fun v ↦ ‖v‖ ^ 2 * bimodalMix v) := by
  simpa only [bimodalMix, mul_add, Pi.add_def] using
    (integrable_norm_sq_mul_multivariateGaussianPDFReal bimodalE0 Matrix.PosDef.one 2⁻¹).add
      (integrable_norm_sq_mul_multivariateGaussianPDFReal (-bimodalE0) Matrix.PosDef.one 2⁻¹)

private lemma bimodalMix_mul_log_integrable :
    Integrable (fun v ↦ bimodalMix v * Real.log (bimodalMix v)) := by
  let c₀ : ℝ := (2 * π) ^ (-(3 : ℝ) / 2)
  have hc₀ : 0 < c₀ := by positivity
  have hp_le : ∀ m v : EuclideanSpace ℝ (Fin 3), multivariateGaussianPDFReal m 1 v ≤ c₀ :=
    fun m v ↦ by
      rw [multivariateGaussianPDFReal_def]; dsimp only
      simp only [Fintype.card_fin, Nat.cast_ofNat, Matrix.det_one, Real.one_rpow, mul_one]
      exact mul_le_of_le_one_right hc₀.le (Real.exp_le_one_iff.mpr (by
        linarith [inner_toEuclideanLin_nonneg
          (Matrix.PosDef.one : (1 : Matrix (Fin 3) (Fin 3) ℝ).PosDef).inv.posSemidef (v - m)]))
  have hf_le : ∀ v, bimodalMix v ≤ c₀ := fun v ↦ by
    dsimp only [bimodalMix]; linarith [hp_le bimodalE0 v, hp_le (-bimodalE0) v]
  have hf_low : ∀ v, 2⁻¹ * c₀ * Real.exp (-‖v - bimodalE0‖ ^ 2 / 2) ≤ bimodalMix v := fun v ↦ by
    have hp1 : 2⁻¹ * multivariateGaussianPDFReal bimodalE0 1 v =
        2⁻¹ * c₀ * Real.exp (-‖v - bimodalE0‖ ^ 2 / 2) := by
      rw [multivariateGaussianPDFReal_def, (inv_one : (1 : Matrix (Fin 3) (Fin 3) ℝ)⁻¹ = 1)]
      simp [c₀, Matrix.toEuclideanLin, Matrix.toLpLin_one]; ring
    exact hp1 ▸ le_add_of_nonneg_right
      (mul_nonneg (by norm_num) (multivariateGaussianPDFReal_nonneg _ _ _))
  have hK : ∀ v, |Real.log (bimodalMix v)| ≤
      |Real.log c₀| + |Real.log (2⁻¹ * c₀)| + ‖v‖ ^ 2 + ‖bimodalE0‖ ^ 2 := fun v ↦ by
    have hup := Real.log_le_log (bimodalMix_pos v) (hf_le v)
    have hdn : Real.log (2⁻¹ * c₀) + -‖v - bimodalE0‖ ^ 2 / 2 ≤ Real.log (bimodalMix v) := by
      have h := Real.log_le_log (by positivity) (hf_low v)
      rwa [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp] at h
    have htri : ‖v - bimodalE0‖ ^ 2 ≤ 2 * ‖v‖ ^ 2 + 2 * ‖bimodalE0‖ ^ 2 := by
      have := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le v bimodalE0) 2
      nlinarith [sq_nonneg (‖v‖ - ‖bimodalE0‖)]
    rw [abs_le]
    exact ⟨by linarith [neg_le_abs (Real.log (2⁻¹ * c₀)), abs_nonneg (Real.log c₀)],
      by linarith [le_abs_self (Real.log c₀), abs_nonneg (Real.log (2⁻¹ * c₀)),
        sq_nonneg ‖v‖, sq_nonneg ‖bimodalE0‖]⟩
  have hf_meas : AEStronglyMeasurable bimodalMix := bimodalMix_integrable.aestronglyMeasurable
  refine ((bimodalMix_integrable.const_mul
      (|Real.log c₀| + |Real.log (2⁻¹ * c₀)| + ‖bimodalE0‖ ^ 2)).add
    bimodalMix_sq_integrable).mono'
    (hf_meas.mul hf_meas.aemeasurable.log.aestronglyMeasurable) (.of_forall fun v ↦ ?_)
  rw [norm_mul, Real.norm_of_nonneg (bimodalMix_pos v).le, Real.norm_eq_abs]
  dsimp only [Pi.add_apply]; nlinarith [bimodalMix_pos v, hK v]

private lemma bimodalMix_mass_and_measure :
    (∫ v, bimodalMix v = 1) ∧ densityMean bimodalMix = 0 ∧
      bimodalMixMeas = (2⁻¹ : ℝ≥0) • multivariateGaussian bimodalE0 1 +
        (2⁻¹ : ℝ≥0) • multivariateGaussian (-bimodalE0) 1 := by
  have hf_nn : ∀ᵐ v, 0 ≤ bimodalMix v := .of_forall fun v ↦ (bimodalMix_pos v).le
  have hf_mass : ∫ v, bimodalMix v = 1 := by
    have h1 := integrable_mul_multivariateGaussianPDFReal bimodalE0 Matrix.PosDef.one 2⁻¹
    have h2 := integrable_mul_multivariateGaussianPDFReal (-bimodalE0) Matrix.PosDef.one 2⁻¹
    rw [show bimodalMix = fun v ↦ 2⁻¹ * multivariateGaussianPDFReal bimodalE0 1 v +
        2⁻¹ * multivariateGaussianPDFReal (-bimodalE0) 1 v from rfl, integral_add h1 h2,
      integral_mul_multivariateGaussianPDFReal bimodalE0 Matrix.PosDef.one,
      integral_mul_multivariateGaussianPDFReal (-bimodalE0) Matrix.PosDef.one]; norm_num
  have hP_eq : bimodalMixMeas = (2⁻¹ : ℝ≥0) • multivariateGaussian bimodalE0 1 +
      (2⁻¹ : ℝ≥0) • multivariateGaussian (-bimodalE0) 1 := by
    have hhalf : ENNReal.ofReal (2⁻¹ : ℝ) = ((2⁻¹ : ℝ≥0) : ℝ≥0∞) := by
      simp [ENNReal.ofReal_inv_of_pos]
    rw [show bimodalMixMeas = volume.withDensity fun v ↦ ENNReal.ofReal (bimodalMix v) by
        simp [bimodalMixMeas, hf_mass],
      show (fun v ↦ ENNReal.ofReal (bimodalMix v)) =
          (fun v ↦ ENNReal.ofReal (2⁻¹ * multivariateGaussianPDFReal bimodalE0 1 v)) +
          (fun v ↦ ENNReal.ofReal (2⁻¹ * multivariateGaussianPDFReal (-bimodalE0) 1 v)) from
        funext fun v ↦ ENNReal.ofReal_add
          (mul_nonneg (by norm_num) (multivariateGaussianPDFReal_nonneg _ _ _))
          (mul_nonneg (by norm_num) (multivariateGaussianPDFReal_nonneg _ _ _)),
      withDensity_add_left (Measurable.ennreal_ofReal (by fun_prop)),
      multivariateGaussian_eq_withDensity Matrix.PosDef.one bimodalE0,
      multivariateGaussian_eq_withDensity Matrix.PosDef.one (-bimodalE0), ← Measure.coe_nnreal_smul,
      ← Measure.coe_nnreal_smul, ← withDensity_smul' _ _ ENNReal.coe_ne_top,
      ← withDensity_smul' _ _ ENNReal.coe_ne_top]
    congr 1 <;> refine withDensity_congr_ae (.of_forall fun v ↦ ?_) <;>
      simp [Pi.smul_apply, smul_eq_mul, ← hhalf, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2⁻¹),
        multivariateGaussianPDF_def]
  have hmean : densityMean bimodalMix = 0 := by
    have hid : ∀ m, Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦ x) (multivariateGaussian m 1) :=
      fun _ ↦ IsGaussian.integrable_id
    rw [TauCeti.Probability.densityMean_eq_integral_withDensity hf_nn bimodalMix_integrable
      (by linarith)]
    change ∫ v, v ∂bimodalMixMeas = 0
    rw [hP_eq, integral_add_measure (hid bimodalE0).smul_measure_nnreal
        (hid (-bimodalE0)).smul_measure_nnreal, integral_smul_nnreal_measure,
      integral_smul_nnreal_measure, integral_id_multivariateGaussian,
      integral_id_multivariateGaussian]
    simp [NNReal.smul_def]
  exact ⟨hf_mass, hmean, hP_eq⟩

private lemma bimodalMixMeas_isProb : IsProbabilityMeasure bimodalMixMeas := by
  dsimp [bimodalMixMeas]
  exact TauCeti.Probability.isProbabilityMeasure_normalizedWithDensity
    (.of_forall fun v ↦ (bimodalMix_pos v).le) bimodalMix_integrable
    (by linarith [bimodalMix_mass_and_measure.1])

private lemma bimodalMix_cov : densityCovMatrix bimodalMix = bimodalCovTarget := by
  obtain ⟨hf_mass, hmean, hP_eq⟩ := bimodalMix_mass_and_measure
  have hf_nn : ∀ᵐ v, 0 ≤ bimodalMix v := .of_forall fun v ↦ (bimodalMix_pos v).le
  have hf_pos : 0 < ∫ v, bimodalMix v := by linarith
  rw [TauCeti.Probability.densityCovMatrix_eq_covMatrix_withDensity hf_nn bimodalMix_integrable
    bimodalMix_sq_integrable hf_pos]
  change TauCeti.covMatrix bimodalMixMeas = bimodalCovTarget
  let _ := bimodalMixMeas_isProb
  have hP_mem2 : MemLp id 2 bimodalMixMeas := TauCeti.Probability.memLp_id_normalizedWithDensity
    hf_nn bimodalMix_integrable bimodalMix_sq_integrable hf_pos
  ext i j
  have hcoord : ∀ (μ : Measure (EuclideanSpace ℝ (Fin 3))), MemLp id 2 μ → ∀ k : Fin 3,
      MemLp (fun x : EuclideanSpace ℝ (Fin 3) ↦ x k) 2 μ := fun μ hμ k ↦ by
    simpa only [id_eq, EuclideanSpace.coe_proj] using
      hμ.continuousLinearMap_comp (𝕜 := ℝ) (EuclideanSpace.proj k)
  have hprod : ∀ m, Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦ x i * x j)
      (multivariateGaussian m 1) := fun m ↦
    (hcoord _ IsGaussian.memLp_two_id i).integrable_mul (hcoord _ IsGaussian.memLp_two_id j)
  have hmean_k : ∀ k : Fin 3, ∫ x, x k ∂bimodalMixMeas = 0 := fun k ↦ by
    have hid0 : ∫ x, x ∂bimodalMixMeas = 0 :=
      (TauCeti.Probability.densityMean_eq_integral_withDensity hf_nn
        bimodalMix_integrable hf_pos).symm.trans hmean
    simpa [hid0] using (eval_integral_piLp (q := 2) (μ := bimodalMixMeas)
      (fun r ↦ (hcoord bimodalMixMeas hP_mem2 r).integrable one_le_two) k).symm
  have hcov_comp : ∀ m : EuclideanSpace ℝ (Fin 3),
      ∫ x, x i * x j ∂multivariateGaussian m 1 = (1 : Matrix (Fin 3) (Fin 3) ℝ) i j + m i * m j :=
    fun m ↦ by
      have h1 := covariance_eval_multivariateGaussian (μ := m) Matrix.PosDef.one.posSemidef i j
      rw [covariance_eq_sub (hcoord _ IsGaussian.memLp_two_id i)
        (hcoord _ IsGaussian.memLp_two_id j), integral_eval_multivariateGaussian,
        integral_eval_multivariateGaussian] at h1
      simp only [Pi.mul_apply] at h1; linarith
  rw [TauCeti.covMatrix_apply, covariance_eq_sub (hcoord _ hP_mem2 i) (hcoord _ hP_mem2 j),
    hmean_k i, hmean_k j, mul_zero, sub_zero]
  simp only [Pi.mul_apply]
  rw [hP_eq, integral_add_measure (hprod _).smul_measure_nnreal (hprod _).smul_measure_nnreal,
    integral_smul_nnreal_measure, integral_smul_nnreal_measure, hcov_comp, hcov_comp]
  simp only [NNReal.smul_def, NNReal.coe_inv, NNReal.coe_ofNat, smul_eq_mul,
    PiLp.neg_apply, Matrix.diagonal_apply, bimodalCovTarget, bimodalE0]
  fin_cases i <;> fin_cases j <;> simp <;> norm_num

private lemma bimodalMix_iso_lt_cov :
    (∫ v, ((∫ w, bimodalMix w) * multivariateGaussianPDFReal (densityMean bimodalMix)
          (Matrix.isotropicBlend 0 (densityCovMatrix bimodalMix)) v) *
        Real.log ((∫ w, bimodalMix w) * multivariateGaussianPDFReal (densityMean bimodalMix)
          (Matrix.isotropicBlend 0 (densityCovMatrix bimodalMix)) v)) <
      ∫ v, ((∫ w, bimodalMix w) * multivariateGaussianPDFReal (densityMean bimodalMix)
            (densityCovMatrix bimodalMix) v) *
        Real.log ((∫ w, bimodalMix w) * multivariateGaussianPDFReal (densityMean bimodalMix)
            (densityCovMatrix bimodalMix) v) := by
  obtain ⟨hf_mass, hmean, -⟩ := bimodalMix_mass_and_measure
  rw [hf_mass, hmean, bimodalMix_cov]
  have hsub := integral_smul_mul_log_multivariateGaussian_sub (ρ := 1) (by norm_num) 0 0
    (posDef_isotropicBlend_zero bimodalCovTarget_posDef) bimodalCovTarget_posDef
  have hdet1 : bimodalCovTarget.det = 2 := by
    rw [bimodalCovTarget, Matrix.det_diagonal, Fin.prod_univ_three]; norm_num
  have htr1 : bimodalCovTarget.trace = 4 := by
    rw [bimodalCovTarget, Matrix.trace_diagonal, Fin.sum_univ_three]; norm_num
  have hdet0 : (Matrix.isotropicBlend 0 bimodalCovTarget).det = 64 / 27 := by
    rw [Matrix.isotropicBlend_zero, htr1, Matrix.det_smul, Fintype.card_fin, Matrix.det_one]
    norm_num
  linarith [Real.log_neg (by rw [hdet1, hdet0]; norm_num :
    0 < bimodalCovTarget.det / (Matrix.isotropicBlend 0 bimodalCovTarget).det)
    (by rw [hdet1, hdet0]; norm_num)]

private lemma bimodalMix_cov_lt_entropy :
    (∫ v, ((∫ w, bimodalMix w) *
          multivariateGaussianPDFReal (densityMean bimodalMix) (densityCovMatrix bimodalMix) v) *
        Real.log ((∫ w, bimodalMix w) *
          multivariateGaussianPDFReal (densityMean bimodalMix) (densityCovMatrix bimodalMix) v)) <
      ∫ v, bimodalMix v * Real.log (bimodalMix v) := by
  obtain ⟨hf_mass, hmean, hP_eq⟩ := bimodalMix_mass_and_measure
  have hf_nn : ∀ᵐ v, 0 ≤ bimodalMix v := .of_forall fun v ↦ (bimodalMix_pos v).le
  have hf_pos : 0 < ∫ v, bimodalMix v := by linarith
  refine lt_of_le_of_ne (integral_smul_multivariateGaussian_cov_le_integral_mul_log
    hf_nn bimodalMix_integrable bimodalMix_sq_integrable bimodalMix_mul_log_integrable hf_pos)
    fun heq ↦ ?_
  have hkl0 : (klDiv bimodalMixMeas (multivariateGaussian 0 bimodalCovTarget)).toReal = 0 := by
    have h1 := integral_mul_log_div_multivariateGaussianPDFReal_eq_sub_cov
      hf_nn bimodalMix_integrable bimodalMix_sq_integrable bimodalMix_mul_log_integrable hf_pos
    have h2 := integral_mul_log_div_multivariateGaussianPDFReal_eq_klDiv hf_nn bimodalMix_integrable
      bimodalMix_sq_integrable bimodalMix_mul_log_integrable hf_pos 0 bimodalCovTarget_posDef
    rw [← heq, sub_self, hmean, bimodalMix_cov] at h1; rw [h1] at h2
    have hmul : (∫ w, bimodalMix w) *
        (klDiv bimodalMixMeas (multivariateGaussian 0 bimodalCovTarget)).toReal = 0 := by
      simpa only [bimodalMixMeas] using h2.symm
    rwa [hf_mass, one_mul] at hmul
  have hkl_ne : klDiv bimodalMixMeas (multivariateGaussian 0 bimodalCovTarget) ≠ ∞ := by
    simpa only [bimodalMixMeas] using klDiv_normalizedWithDensity_multivariateGaussian_ne_top
      hf_nn bimodalMix_integrable bimodalMix_sq_integrable bimodalMix_mul_log_integrable
      hf_pos 0 bimodalCovTarget_posDef
  let _ := bimodalMixMeas_isProb
  have hP_G : bimodalMixMeas = multivariateGaussian 0 bimodalCovTarget := klDiv_eq_zero_iff.mp
    ((ENNReal.toReal_eq_zero_iff _).mp hkl0 |>.resolve_right hkl_ne)
  have hmeas : Measurable (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0) := by fun_prop
  have hmap_g : ∀ m : EuclideanSpace ℝ (Fin 3),
      (multivariateGaussian m 1).map (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0) =
        gaussianReal (m 0) 1 := fun m ↦ by
    simpa using (measurePreserving_eval_multivariateGaussian (μ := m)
      (S := (1 : Matrix (Fin 3) (Fin 3) ℝ)) Matrix.PosDef.one.posSemidef (i := 0)).map_eq
  have hleft : bimodalMixMeas.map (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0) =
      symmetricGaussianMixture := by
    rw [hP_eq, Measure.map_add _ _ hmeas, Measure.map_smul _ hmeas.aemeasurable,
      Measure.map_smul _ hmeas.aemeasurable, hmap_g bimodalE0, hmap_g (-bimodalE0),
      show bimodalE0 0 = 1 by simp [bimodalE0], show (-bimodalE0) 0 = -1 by simp [bimodalE0],
      add_comm, ← symmetricGaussianMixture_def]
  have hright : (multivariateGaussian 0 bimodalCovTarget).map
      (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0) = gaussianReal 0 2 := by
    simpa [bimodalCovTarget] using (measurePreserving_eval_multivariateGaussian
      (μ := (0 : EuclideanSpace ℝ (Fin 3))) bimodalCovTarget_posDef.posSemidef (i := 0)).map_eq
  exact symmetricGaussianMixture_ne_gaussianReal
    (hleft.symm.trans ((congrArg (Measure.map fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0) hP_G).trans
      hright))

/-- Explicit non-Gaussian anisotropic bimodal density on `EuclideanSpace ℝ (Fin 3)` witnessing
strict inequalities `H(M₀) < H(M₁) < H(f)` in the ALPP entropy hierarchy. -/
theorem exists_anisotropic_bimodal_alpp_strict :
    ∃ f : EuclideanSpace ℝ (Fin 3) → ℝ, (∀ v, 0 < f v) ∧ Integrable f ∧
      Integrable (fun v ↦ ‖v‖ ^ 2 * f v) ∧ Integrable (fun v ↦ f v * Real.log (f v)) ∧
      (∫ v, f v = 1) ∧ densityMean f = 0 ∧
      densityCovMatrix f = Matrix.diagonal (fun i : Fin 3 ↦ if i = 0 then (2 : ℝ) else 1) ∧
      ((∫ v, ((∫ w, f w) * multivariateGaussianPDFReal (densityMean f)
            (Matrix.isotropicBlend 0 (densityCovMatrix f)) v) *
          Real.log ((∫ w, f w) * multivariateGaussianPDFReal (densityMean f)
            (Matrix.isotropicBlend 0 (densityCovMatrix f)) v)) <
        ∫ v, ((∫ w, f w) *
            multivariateGaussianPDFReal (densityMean f) (densityCovMatrix f) v) *
          Real.log ((∫ w, f w) *
            multivariateGaussianPDFReal (densityMean f) (densityCovMatrix f) v)) ∧
      ((∫ v, ((∫ w, f w) *
            multivariateGaussianPDFReal (densityMean f) (densityCovMatrix f) v) *
          Real.log ((∫ w, f w) *
            multivariateGaussianPDFReal (densityMean f) (densityCovMatrix f) v)) <
        ∫ v, f v * Real.log (f v)) :=
  ⟨bimodalMix, bimodalMix_pos, bimodalMix_integrable, bimodalMix_sq_integrable,
    bimodalMix_mul_log_integrable, bimodalMix_mass_and_measure.1, bimodalMix_mass_and_measure.2.1,
    bimodalMix_cov, bimodalMix_iso_lt_cov, bimodalMix_cov_lt_entropy⟩
end BimodalWitness
end InformationTheory
