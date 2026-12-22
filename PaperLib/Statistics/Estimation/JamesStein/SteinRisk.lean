module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Probability.Moments.Covariance.Basic
public import TauCeti.Probability.Moments.Covariance.InfiniteMeasure

import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.ChiSquared
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts.Basic
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts.Linear
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts.Multivariate
import TauCeti.Probability.Distributions.Gaussian.Symmetry

/-!
# James–Stein Shrinkage Estimator, Stein's Risk Identity, and Dominance

This module (`PaperLib.Statistics.Estimation.JamesStein.SteinRisk`) formalizes the James–Stein
shrinkage estimator on `EuclideanSpace ℝ ι`, coordinatewise Gaussian integration by parts for
`multivariateGaussian μ 1`, integrability of `‖y‖⁻²` in dimension `3 ≤ Fintype.card ι`, Stein's
exact risk identity, strict MSE dominance of James–Stein over the maximum-likelihood estimator `y`,
exact risk/mean/covariance evaluation at the origin `μ = 0`, and internal concrete witnesses on
`Fin 3` and `Fin 14`.

## Main definitions

* `PaperLib.ProbabilityTheory.jamesSteinEstimator`: the James–Stein shrinkage estimator on
  `EuclideanSpace ℝ ι`.

## Main results

* `PaperLib.ProbabilityTheory.jamesSteinEstimator_def`,
  `PaperLib.ProbabilityTheory.jamesSteinEstimator_apply`,
  `PaperLib.ProbabilityTheory.jamesSteinEstimator_zero`,
  `PaperLib.ProbabilityTheory.jamesSteinEstimator_ne_zero_iff`,
  `PaperLib.ProbabilityTheory.jamesSteinEstimator_ne_zero`,
  `PaperLib.ProbabilityTheory.jamesSteinEstimator_neg`,
  `PaperLib.ProbabilityTheory.jamesSteinEstimator_linearIsometryEquiv`,
  `PaperLib.ProbabilityTheory.measurable_jamesSteinEstimator`,
  `PaperLib.ProbabilityTheory.jamesSteinEstimator_eq_sub`,
  `PaperLib.ProbabilityTheory.inner_jamesSteinEstimator_self`: algebraic, symmetry,
  equivariance, and measurability API for `jamesSteinEstimator`.
* `PaperLib.ProbabilityTheory.multivariateGaussian_one_eq_map_pi`,
  `PaperLib.ProbabilityTheory.integral_sub_mul_eq_integral_fderiv_multivariateGaussian`,
  `PaperLib.ProbabilityTheory.integral_sub_mul_eq_integral_fderiv_multivariateGaussian_of_bound`:
  product-measure identification and coordinatewise Gaussian integration by parts on
  `multivariateGaussian μ 1`.
* `PaperLib.ProbabilityTheory.integrable_inv_norm_sq_multivariateGaussian`,
  `PaperLib.ProbabilityTheory.memLp_two_jamesSteinEstimator_multivariateGaussian`,
  `PaperLib.ProbabilityTheory.stein_risk_identity_jamesStein`,
  `PaperLib.ProbabilityTheory.jamesStein_mse_lt_ml`: integrability of `‖y‖⁻²` for
  `3 ≤ Fintype.card ι`, `L²`-membership of the James–Stein estimator, Stein's exact risk identity,
  and strict MSE dominance over the MLE.
* `PaperLib.ProbabilityTheory.integral_inv_norm_sq_multivariateGaussian_zero`,
  `PaperLib.ProbabilityTheory.integral_norm_sq_jamesSteinEstimator_zero`,
  `PaperLib.ProbabilityTheory.integral_jamesSteinEstimator_zero`,
  `PaperLib.ProbabilityTheory.covMatrix_map_jamesSteinEstimator_zero`,
  `PaperLib.ProbabilityTheory.cov_jamesSteinEstimator_coord_zero`: exact evaluation at `μ = 0`,
  isotropic covariance via `TauCeti.covarianceBilin_eq_smul_innerSL`, and cross-covariance with the
  observation coordinates.

## References

* W. James and C. Stein, "Estimation with quadratic loss," in *Proceedings of the Fourth Berkeley
  Symposium on Mathematical Statistics and Probability, Volume 1*, University of California Press,
  1961, Zbl `1281.62026`.
* C. M. Stein, "Estimation of the Mean of a Multivariate Normal Distribution," *The Annals of
  Statistics*, 1981, DOI `10.1214/aos/1176345632`.
* E. L. Lehmann and G. Casella, *Theory of Point Estimation*, 2nd ed., Springer, 1998,
  DOI `10.1007/b98854`.
* A. W. van der Vaart, *Asymptotic Statistics*, Cambridge University Press, 1998,
  DOI `10.1017/cbo9780511802256`.
* Paul W. Vos, *Rethinking Mean Square Error: Information, Generalized Estimation, and the
  James-Stein Paradox*, arXiv:2412.08475 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real TauCeti TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. James–Stein Shrinkage Estimator -/

section JamesSteinEstimator

variable {ι : Type*} [Fintype ι]

/-- The **James–Stein shrinkage estimator** on `EuclideanSpace ℝ ι`, defined by
`(1 - ((Fintype.card ι : ℝ) - 2) / ‖y‖ ^ 2) • y` (totalized to `0` at `y = 0`). -/
@[expose]
def jamesSteinEstimator (y : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  (1 - ((Fintype.card ι : ℝ) - 2) / ‖y‖ ^ 2) • y

/-- Unfolding formula for `jamesSteinEstimator`. -/
theorem jamesSteinEstimator_def (y : EuclideanSpace ℝ ι) :
    jamesSteinEstimator y = (1 - ((Fintype.card ι : ℝ) - 2) / ‖y‖ ^ 2) • y := rfl

/-- Coordinatewise evaluation of `jamesSteinEstimator`. -/
@[simp, grind =]
theorem jamesSteinEstimator_apply (y : EuclideanSpace ℝ ι) (i : ι) :
    jamesSteinEstimator y i = (1 - ((Fintype.card ι : ℝ) - 2) / ‖y‖ ^ 2) * y i := rfl

/-- At the origin `y = 0`, `jamesSteinEstimator` vanishes. -/
@[simp, grind =]
theorem jamesSteinEstimator_zero : jamesSteinEstimator (0 : EuclideanSpace ℝ ι) = 0 := by
  simp [jamesSteinEstimator]

/-- Characterization of when `jamesSteinEstimator y` is nonzero: `y ≠ 0` and
`‖y‖ ^ 2 ≠ (Fintype.card ι : ℝ) - 2`. -/
@[grind =]
theorem jamesSteinEstimator_ne_zero_iff {y : EuclideanSpace ℝ ι} :
    jamesSteinEstimator y ≠ 0 ↔ y ≠ 0 ∧ ‖y‖ ^ 2 ≠ (Fintype.card ι : ℝ) - 2 := by
  rw [jamesSteinEstimator_def, ne_eq, smul_eq_zero, not_or]
  constructor
  · rintro ⟨hs, hy⟩; refine ⟨hy, fun hnorm ↦ hs ?_⟩
    rw [← hnorm, div_self (pow_ne_zero 2 (norm_ne_zero_iff.mpr hy)), sub_self]
  · rintro ⟨hy, hnorm⟩; refine ⟨fun hs ↦ hnorm ?_, hy⟩
    have hdiv : ((Fintype.card ι : ℝ) - 2) / ‖y‖ ^ 2 = 1 := by linarith
    exact ((div_eq_one_iff_eq (pow_ne_zero 2 (norm_ne_zero_iff.mpr hy))).mp hdiv).symm

/-- For `y ≠ 0` with `‖y‖ ^ 2 ≠ (Fintype.card ι : ℝ) - 2`, `jamesSteinEstimator y` is nonzero. -/
theorem jamesSteinEstimator_ne_zero {y : EuclideanSpace ℝ ι} (hy : y ≠ 0)
    (hnorm : ‖y‖ ^ 2 ≠ (Fintype.card ι : ℝ) - 2) : jamesSteinEstimator y ≠ 0 :=
  jamesSteinEstimator_ne_zero_iff.mpr ⟨hy, hnorm⟩

/-- The James–Stein shrinkage estimator is odd:
`jamesSteinEstimator (-y) = -jamesSteinEstimator y`. -/
@[simp, grind =]
theorem jamesSteinEstimator_neg (y : EuclideanSpace ℝ ι) :
    jamesSteinEstimator (-y) = -jamesSteinEstimator y := by simp [jamesSteinEstimator_def]

/-- The James–Stein shrinkage estimator is equivariant under every linear isometry equivalence of
`EuclideanSpace ℝ ι`. -/
theorem jamesSteinEstimator_linearIsometryEquiv
    (f : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι) (y : EuclideanSpace ℝ ι) :
    f (jamesSteinEstimator y) = jamesSteinEstimator (f y) := by
  simp [jamesSteinEstimator_def, map_smul, f.norm_map]

/-- The James–Stein shrinkage estimator is Borel measurable. -/
@[fun_prop]
theorem measurable_jamesSteinEstimator :
    Measurable (jamesSteinEstimator : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) := by
  unfold jamesSteinEstimator; fun_prop

/-- Difference-from-observation representation of `jamesSteinEstimator`. -/
theorem jamesSteinEstimator_eq_sub (y : EuclideanSpace ℝ ι) :
    jamesSteinEstimator y = y - (((Fintype.card ι : ℝ) - 2) / ‖y‖ ^ 2) • y := by
  rw [jamesSteinEstimator_def, sub_smul, one_smul]

/-- Inner product of `jamesSteinEstimator y` with `y` away from the origin. -/
theorem inner_jamesSteinEstimator_self {y : EuclideanSpace ℝ ι} (hy : y ≠ 0) :
    ⟪jamesSteinEstimator y, y⟫ = ‖y‖ ^ 2 - ((Fintype.card ι : ℝ) - 2) := by
  have hn2 : ‖y‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hy)
  rw [jamesSteinEstimator_def, real_inner_smul_left, real_inner_self_eq_norm_sq]
  field_simp [hn2]

end JamesSteinEstimator

/-! ### 2. Coordinatewise Gaussian Integration by Parts -/

section GaussianIBP

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- An identity-covariance multivariate Gaussian `multivariateGaussian μ 1` on
`EuclideanSpace ℝ ι` is the pushforward along `WithLp.toLp 2` of the product of independent
unit-variance real Gaussian laws `gaussianReal (μ i) 1`. -/
theorem multivariateGaussian_one_eq_map_pi (μ : EuclideanSpace ℝ ι) :
    multivariateGaussian μ (1 : Matrix ι ι ℝ) =
      (Measure.pi fun i ↦ gaussianReal (μ i) 1).map (WithLp.toLp 2) :=
  TauCeti.Probability.multivariateGaussian_one_eq_map_pi μ

/-- **Coordinatewise Gaussian integration by parts** on `multivariateGaussian μ 1`: for any
globally differentiable `f : EuclideanSpace ℝ ι → ℝ` whose centered coordinate product and partial
derivative in direction `EuclideanSpace.single i 1` are integrable, the centered coordinate
moment equals the expected directional derivative. -/
theorem integral_sub_mul_eq_integral_fderiv_multivariateGaussian
    (μ : EuclideanSpace ℝ ι) (f : EuclideanSpace ℝ ι → ℝ) (i : ι)
    (hf : Differentiable ℝ f)
    (hxf : Integrable (fun y ↦ (y i - μ i) * f y) (multivariateGaussian μ 1))
    (hdf : Integrable (fun y ↦ fderiv ℝ f y (EuclideanSpace.single i 1))
      (multivariateGaussian μ 1)) :
    ∫ y, (y i - μ i) * f y ∂(multivariateGaussian μ 1) =
      ∫ y, fderiv ℝ f y (EuclideanSpace.single i 1) ∂(multivariateGaussian μ 1) := by
  let ν : ι → Measure ℝ := fun j ↦ gaussianReal (μ j) 1
  have hpi : multivariateGaussian μ (1 : Matrix ι ι ℝ) = (Measure.pi ν).map (WithLp.toLp 2) :=
    multivariateGaussian_one_eq_map_pi μ
  have hmLp : Measurable (WithLp.toLp 2 : (ι → ℝ) → EuclideanSpace ℝ ι) := by fun_prop
  have hderiv_arg (x : ι → ℝ) (t : ℝ) :
      HasDerivAt (fun s : ℝ ↦ WithLp.toLp 2 (Function.update x i s))
        (EuclideanSpace.single i (1 : ℝ)) t := by
    have hline : (fun s : ℝ ↦ WithLp.toLp 2 (Function.update x i s)) =
        fun s : ℝ ↦ WithLp.toLp 2 (Function.update x i 0) + s • EuclideanSpace.single i 1 := by
      funext s; ext j
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply,
        Function.update_apply]
      split_ifs <;> simp
    rw [hline]
    simpa using ((hasDerivAt_id t).smul_const (EuclideanSpace.single i (1 : ℝ))).const_add
      (WithLp.toLp 2 (Function.update x i 0))
  have hslice_deriv (x : ι → ℝ) (t : ℝ) :
      HasDerivAt (fun s : ℝ ↦ f (WithLp.toLp 2 (Function.update x i s)))
        (fderiv ℝ f (WithLp.toLp 2 (Function.update x i t)) (EuclideanSpace.single i 1)) t :=
    (hf _).hasFDerivAt.comp_hasDerivAt t (hderiv_arg x t)
  have hxf_pi : Integrable (fun x : ι → ℝ ↦ (x i - μ i) * f (WithLp.toLp 2 x)) (Measure.pi ν) := by
    rw [hpi] at hxf
    simpa [Function.comp_def] using
      (integrable_map_measure hxf.aestronglyMeasurable hmLp.aemeasurable).mp hxf
  have hdf_pi : Integrable
      (fun x : ι → ℝ ↦ fderiv ℝ f (WithLp.toLp 2 x) (EuclideanSpace.single i 1))
      (Measure.pi ν) := by
    rw [hpi] at hdf
    simpa [Function.comp_def] using
      (integrable_map_measure hdf.aestronglyMeasurable hmLp.aemeasurable).mp hdf
  have hslice_x : ∀ᵐ x ∂(Measure.pi ν),
      Integrable (fun t : ℝ ↦ (t - μ i) * f (WithLp.toLp 2 (Function.update x i t))) (ν i) := by
    filter_upwards [TauCeti.ae_memLp_pi_update ν i ((memLp_one_iff_integrable).mpr hxf_pi)] with
      x hx
    simpa [Function.update_self] using (memLp_one_iff_integrable).mp hx
  have hslice_d : ∀ᵐ x ∂(Measure.pi ν),
      Integrable (fun t : ℝ ↦
        deriv (fun s : ℝ ↦ f (WithLp.toLp 2 (Function.update x i s))) t) (ν i) := by
    filter_upwards [TauCeti.ae_memLp_pi_update ν i ((memLp_one_iff_integrable).mpr hdf_pi)] with
      x hx
    rw [show (fun t : ℝ ↦ deriv (fun s : ℝ ↦ f (WithLp.toLp 2 (Function.update x i s))) t) =
        fun t ↦ fderiv ℝ f (WithLp.toLp 2 (Function.update x i t)) (EuclideanSpace.single i 1)
      from funext fun t ↦ (hslice_deriv x t).deriv]
    exact (memLp_one_iff_integrable).mp hx
  have hslice_ibp : ∀ᵐ x ∂(Measure.pi ν),
      ∫ t : ℝ, (t - μ i) * f (WithLp.toLp 2 (Function.update x i t)) ∂(ν i) =
        ∫ t : ℝ, fderiv ℝ f (WithLp.toLp 2 (Function.update x i t))
          (EuclideanSpace.single i 1) ∂(ν i) := by
    filter_upwards [hslice_x, hslice_d] with x hx hd
    have hibp := TauCeti.Probability.integral_sub_mul_eq_mul_integral_deriv_gaussianReal (μ i) 1
      (fun s : ℝ ↦ f (WithLp.toLp 2 (Function.update x i s)))
      (fun t ↦ (hslice_deriv x t).differentiableAt) hx hd
    simp only [NNReal.coe_one, one_mul] at hibp
    exact hibp.trans (integral_congr_ae (ae_of_all _ fun t ↦ (hslice_deriv x t).deriv))
  rw [show ∫ y, (y i - μ i) * f y ∂(multivariateGaussian μ 1) =
        ∫ x, ∫ t : ℝ, (t - μ i) * f (WithLp.toLp 2 (Function.update x i t)) ∂(ν i) ∂(Measure.pi ν)
      by rw [hpi, integral_map hmLp.aemeasurable (by rw [← hpi]; exact hxf.aestronglyMeasurable)]
         simpa [Function.update_self] using (TauCeti.integral_integral_update_pi ν i hxf_pi).symm,
    show ∫ y, fderiv ℝ f y (EuclideanSpace.single i 1) ∂(multivariateGaussian μ 1) =
        ∫ x, ∫ t : ℝ, fderiv ℝ f (WithLp.toLp 2 (Function.update x i t))
            (EuclideanSpace.single i 1) ∂(ν i) ∂(Measure.pi ν)
      by rw [hpi, integral_map hmLp.aemeasurable (by rw [← hpi]; exact hdf.aestronglyMeasurable)]
         exact (TauCeti.integral_integral_update_pi ν i hdf_pi).symm]
  exact integral_congr_ae hslice_ibp

/-- Bounded-function, bounded-derivative specialization of coordinatewise Gaussian integration by
parts on `multivariateGaussian μ 1`. -/
theorem integral_sub_mul_eq_integral_fderiv_multivariateGaussian_of_bound
    (μ : EuclideanSpace ℝ ι) (f : EuclideanSpace ℝ ι → ℝ) (i : ι)
    (hf : Differentiable ℝ f) {A B : ℝ} (hA : ∀ y, |f y| ≤ A)
    (hB : ∀ y, |fderiv ℝ f y (EuclideanSpace.single i 1)| ≤ B) :
    ∫ y, (y i - μ i) * f y ∂(multivariateGaussian μ 1) =
      ∫ y, fderiv ℝ f y (EuclideanSpace.single i 1) ∂(multivariateGaussian μ 1) := by
  have hxf : Integrable (fun y ↦ (y i - μ i) * f y) (multivariateGaussian μ 1) := by
    have hcoord : Integrable (fun y : EuclideanSpace ℝ ι ↦ |y i - μ i|)
        (multivariateGaussian μ 1) :=
      (((EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp IsGaussian.integrable_id).sub
        (integrable_const (μ i))).abs
    refine (hcoord.mul_const A).mono'
      ((((by fun_prop : Continuous fun y : EuclideanSpace ℝ ι ↦ y i - μ i).mul
        hf.continuous)).aestronglyMeasurable) (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (hA y) (abs_nonneg _)
  exact integral_sub_mul_eq_integral_fderiv_multivariateGaussian μ f i hf hxf
    (Integrable.of_bound
      (measurable_fderiv_apply_const ℝ f (EuclideanSpace.single i 1)).aestronglyMeasurable B
      (ae_of_all _ fun y ↦ by simpa [Real.norm_eq_abs] using hB y))

end GaussianIBP

/-! ### 3. Integrability of `‖y‖⁻²` and Stein's Exact Risk Identity -/

section SteinRiskIdentity

variable {ι : Type*} [Fintype ι]

private lemma integrable_abs_rpow_neg_two_thirds_gaussianReal (m : ℝ) :
    Integrable (fun x : ℝ ↦ |x| ^ (-2 / 3 : ℝ)) (gaussianReal m 1) := by
  rw [TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul one_ne_zero]
  simp only [smul_eq_mul]
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ gaussianPDFReal m 1 x * |x| ^ (-2 / 3 : ℝ))
      volume := ((measurable_gaussianPDFReal m 1).mul (by fun_prop)).aestronglyMeasurable
  have hball : IntegrableOn (fun x : ℝ ↦ gaussianPDFReal m 1 x * |x| ^ (-2 / 3 : ℝ))
      (Metric.ball 0 1) volume := by
    refine ((TauCeti.integrableOn_norm_rpow_ball (s := (-2 / 3 : ℝ)) (E := ℝ) (mu := volume)
      (by norm_num) (R := 1)).const_mul (√(2 * π))⁻¹).mono' hmeas.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with x _
    have hpdf : gaussianPDFReal m 1 x ≤ (√(2 * π))⁻¹ := by
      rw [gaussianPDFReal_def]; simp only [NNReal.coe_one, mul_one]
      exact mul_le_of_le_one_right (by positivity)
        (Real.exp_le_one_iff.mpr (by linarith [sq_nonneg (x - m)]))
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg m 1 x),
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg x) _), Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hpdf (Real.rpow_nonneg (abs_nonneg x) _)
  have hcompl : IntegrableOn (fun x : ℝ ↦ gaussianPDFReal m 1 x * |x| ^ (-2 / 3 : ℝ))
      (Metric.ball 0 1)ᶜ volume := by
    have hpdf_int : Integrable (gaussianPDFReal m 1) volume := by
      have h1 : Integrable (fun _ : ℝ ↦ (1 : ℝ)) (gaussianReal m 1) := integrable_const 1
      rw [TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
        one_ne_zero] at h1
      simpa [smul_eq_mul] using h1
    refine hpdf_int.integrableOn.mono' hmeas.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_ball.compl] with x hx
    have hx1 : 1 ≤ |x| := by
      simpa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, not_lt] using hx
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg m 1 x),
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg x) _)]
    exact mul_le_of_le_one_right (gaussianPDFReal_nonneg m 1 x)
      (Real.rpow_le_one_of_one_le_of_nonpos hx1 (by norm_num))
  rw [← integrableOn_univ, ← Set.union_compl_self (Metric.ball (0 : ℝ) 1), integrableOn_union]
  exact ⟨hball, hcompl⟩

private lemma ae_coord_ne_zero_pi_gaussianReal (μ : EuclideanSpace ℝ ι) :
    ∀ᵐ x ∂(Measure.pi fun i ↦ gaussianReal (μ i) 1), ∀ i : ι, x i ≠ 0 := by
  rw [Filter.eventually_all]
  intro i
  have hsing : gaussianReal (μ i) 1 {0} = 0 := by
    let _ : NullSingletonClass (gaussianReal (μ i) 1) :=
      nullSingletonClass_gaussianReal one_ne_zero
    exact measure_singleton 0
  exact (Measure.tendsto_eval_ae_ae (μ := fun j ↦ gaussianReal (μ j) 1)).eventually
    (compl_mem_ae_iff.mpr hsing)

private lemma abs_coord_div_norm_sq_add_le (i : ι) {ε : ℝ} (hε : 0 < ε)
    (y : EuclideanSpace ℝ ι) : |y i / (‖y‖ ^ 2 + ε)| ≤ max ε⁻¹ 1 := by
  rw [abs_div, abs_of_pos (by positivity : 0 < ‖y‖ ^ 2 + ε)]
  rcases le_or_gt ‖y‖ 1 with hy1 | hy1
  · have hyi : |y i| ≤ 1 := (PiLp.norm_apply_le y i).trans hy1
    have h1 : 1 ≤ ε⁻¹ * (‖y‖ ^ 2 + ε) := by
      have h0 : ε⁻¹ * ε = 1 := inv_mul_cancel₀ hε.ne'
      nlinarith [sq_nonneg ‖y‖, inv_pos.mpr hε]
    exact ((div_le_div_of_nonneg_right hyi (by positivity)).trans
      ((div_le_iff₀ (by positivity)).mpr h1)).trans (le_max_left _ _)
  · have hyi : |y i| ≤ ‖y‖ ^ 2 + ε :=
      (PiLp.norm_apply_le y i).trans ((le_mul_of_one_le_right (norm_nonneg _) hy1.le).trans_eq
        (sq ‖y‖).symm |>.trans (le_add_of_nonneg_right hε.le))
    exact ((div_le_one (by positivity : 0 < ‖y‖ ^ 2 + ε)).mpr hyi).trans (le_max_right _ _)

private lemma abs_fderiv_coord_div_norm_sq_add_le (i : ι) {ε : ℝ} (hε : 0 < ε)
    (y : EuclideanSpace ℝ ι) : |((‖y‖ ^ 2 + ε) - 2 * y i ^ 2) / (‖y‖ ^ 2 + ε) ^ 2| ≤ 3 * ε⁻¹ := by
  rw [abs_div, abs_of_pos (by positivity : 0 < (‖y‖ ^ 2 + ε) ^ 2)]
  have hyi2 : y i ^ 2 ≤ ‖y‖ ^ 2 := by
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg (y i)) (PiLp.norm_apply_le y i) 2
  have hnum : |(‖y‖ ^ 2 + ε) - 2 * y i ^ 2| ≤ 3 * (‖y‖ ^ 2 + ε) :=
    (abs_sub _ _).trans (by
      rw [abs_of_pos (by positivity), abs_of_nonneg (by positivity)]; linarith)
  calc |(‖y‖ ^ 2 + ε) - 2 * y i ^ 2| / (‖y‖ ^ 2 + ε) ^ 2
      ≤ (3 * (‖y‖ ^ 2 + ε)) / (‖y‖ ^ 2 + ε) ^ 2 := div_le_div_of_nonneg_right hnum (by positivity)
    _ = 3 * (‖y‖ ^ 2 + ε)⁻¹ := by
        have hd_ne : ‖y‖ ^ 2 + ε ≠ 0 := by positivity;
        field_simp [hd_ne]
    _ ≤ 3 * ε⁻¹ := mul_le_mul_of_nonneg_left
        (inv_anti₀ hε (le_add_of_nonneg_left (sq_nonneg _))) (by norm_num)

private lemma sum_sub_mul_div_eq_inner_div (μ y : EuclideanSpace ℝ ι) (ε : ℝ) :
    ∑ i : ι, (y i - μ i) * (y i / (‖y‖ ^ 2 + ε)) = ⟪y - μ, y⟫ / (‖y‖ ^ 2 + ε) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, PiLp.sub_apply, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; ring

private lemma abs_sum_sub_mul_div_norm_sq_add_le (μ y : EuclideanSpace ℝ ι) {ε : ℝ}
    (hε : 0 ≤ ε) :
    |∑ i : ι, (y i - μ i) * (y i / (‖y‖ ^ 2 + ε))| ≤ 1 + ‖μ‖ * ((1 + (‖y‖ ^ 2)⁻¹) / 2) := by
  by_cases hy : y = 0
  · simp only [hy, PiLp.zero_apply, zero_div, mul_zero, Finset.sum_const_zero, abs_zero]
    positivity
  · have hnorm_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
    have hnorm2_pos : 0 < ‖y‖ ^ 2 := pow_pos hnorm_pos 2
    have hden_pos : 0 < ‖y‖ ^ 2 + ε := by linarith
    rw [sum_sub_mul_div_eq_inner_div, abs_div, abs_of_pos hden_pos]
    have hstep1 : |⟪y - μ, y⟫| / (‖y‖ ^ 2 + ε) ≤ (‖y - μ‖ * ‖y‖) / ‖y‖ ^ 2 :=
      (div_le_div_of_nonneg_right (abs_real_inner_le_norm (y - μ) y) hden_pos.le).trans
        (div_le_div_of_nonneg_left (by positivity) hnorm2_pos (le_add_of_nonneg_right hε))
    have hstep2 : (‖y - μ‖ * ‖y‖) / ‖y‖ ^ 2 ≤ 1 + ‖μ‖ * ‖y‖⁻¹ := by
      have hn0 : ‖y‖ ≠ 0 := hnorm_pos.ne'
      calc (‖y - μ‖ * ‖y‖) / ‖y‖ ^ 2 = ‖y - μ‖ / ‖y‖ := by field_simp [hn0]
        _ ≤ (‖y‖ + ‖μ‖) / ‖y‖ := div_le_div_of_nonneg_right (norm_sub_le y μ) hnorm_pos.le
        _ = 1 + ‖μ‖ * ‖y‖⁻¹ := by field_simp [hn0]
    have hstep3 : ‖y‖⁻¹ ≤ (1 + (‖y‖ ^ 2)⁻¹) / 2 := by
      have hinv2 : (‖y‖⁻¹) ^ 2 = (‖y‖ ^ 2)⁻¹ := inv_pow ‖y‖ 2
      nlinarith [sq_nonneg (1 - ‖y‖⁻¹)]
    exact hstep1.trans (hstep2.trans (add_le_add_right
      (mul_le_mul_of_nonneg_left hstep3 (norm_nonneg μ)) 1))

private lemma hasFDerivAt_coord_div_norm_sq_add (i : ι) {ε : ℝ} (hε : 0 < ε)
    (y : EuclideanSpace ℝ ι) :
    HasFDerivAt (fun z : EuclideanSpace ℝ ι ↦ z i / (‖z‖ ^ 2 + ε))
      (EuclideanSpace.proj (𝕜 := ℝ) i y • (-((‖y‖ ^ 2 + ε) ^ 2)⁻¹ • (2 • innerSL ℝ y)) +
        (‖y‖ ^ 2 + ε)⁻¹ • EuclideanSpace.proj (𝕜 := ℝ) i) y := by
  have hd_pos : 0 < ‖y‖ ^ 2 + ε := by positivity
  have hinv : HasFDerivAt (fun z : EuclideanSpace ℝ ι ↦ (‖z‖ ^ 2 + ε)⁻¹)
      (-((‖y‖ ^ 2 + ε) ^ 2)⁻¹ • (2 • innerSL ℝ y)) y :=
    (hasDerivAt_inv hd_pos.ne').comp_hasFDerivAt y
      ((hasStrictFDerivAt_norm_sq y).hasFDerivAt.add_const ε)
  rw [show (fun z : EuclideanSpace ℝ ι ↦ z i / (‖z‖ ^ 2 + ε)) =
      fun z ↦ EuclideanSpace.proj (𝕜 := ℝ) i z * (‖z‖ ^ 2 + ε)⁻¹ from
    funext fun z ↦ by simp [div_eq_mul_inv]]
  exact (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.mul hinv

variable [DecidableEq ι]

private lemma fderiv_coord_div_norm_sq_add_single (i : ι) {ε : ℝ} (hε : 0 < ε)
    (y : EuclideanSpace ℝ ι) :
    fderiv ℝ (fun z : EuclideanSpace ℝ ι ↦ z i / (‖z‖ ^ 2 + ε)) y (EuclideanSpace.single i 1) =
      ((‖y‖ ^ 2 + ε) - 2 * y i ^ 2) / (‖y‖ ^ 2 + ε) ^ 2 := by
  have hd_ne : ‖y‖ ^ 2 + ε ≠ 0 := by positivity
  rw [(hasFDerivAt_coord_div_norm_sq_add i hε y).fderiv]
  simp only [add_apply, smul_apply, EuclideanSpace.coe_proj, PiLp.single_apply, ↓reduceIte,
    innerSL_apply_apply, EuclideanSpace.inner_single_right, conj_trivial, mul_one, smul_eq_mul,
    nsmul_eq_mul, Nat.cast_ofNat]
  field_simp [hd_ne]; ring

private lemma ae_ne_zero_multivariateGaussian_one [Nonempty ι] (μ : EuclideanSpace ℝ ι) :
    ∀ᵐ y ∂(multivariateGaussian μ 1), y ≠ 0 := by
  rw [multivariateGaussian_one_eq_map_pi μ]
  have hmLp : AEMeasurable (WithLp.toLp 2 : (ι → ℝ) → EuclideanSpace ℝ ι)
      (Measure.pi fun i ↦ gaussianReal (μ i) 1) := by fun_prop
  rw [ae_iff, show {a : EuclideanSpace ℝ ι | ¬a ≠ 0} = ({0} : Set (EuclideanSpace ℝ ι)) by
    ext a; simp, Measure.map_apply_of_aemeasurable hmLp (measurableSet_singleton 0)]
  have hpre : (WithLp.toLp 2 : (ι → ℝ) → EuclideanSpace ℝ ι) ⁻¹' {0} = {0} := by
    ext x; simp [WithLp.toLp_eq_zero]
  rw [hpre]
  have hsub : ({0} : Set (ι → ℝ)) ⊆ {x : ι → ℝ | ¬∀ i : ι, x i ≠ 0} := by
    intro x hx hne; inhabit ι; exact hne default (by simp [Set.mem_singleton_iff.mp hx])
  exact measure_mono_null hsub (ae_iff.mp (ae_coord_ne_zero_pi_gaussianReal μ))

/-- **Inverse squared-norm integrability**: whenever `3 ≤ Fintype.card ι`, `y ↦ (‖y‖ ^ 2)⁻¹`
is integrable under `multivariateGaussian μ 1` for every mean `μ : EuclideanSpace ℝ ι`. -/
theorem integrable_inv_norm_sq_multivariateGaussian (hcard : 3 ≤ Fintype.card ι)
    (μ : EuclideanSpace ℝ ι) :
    Integrable (fun y : EuclideanSpace ℝ ι ↦ (‖y‖ ^ 2)⁻¹) (multivariateGaussian μ 1) := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let i₀ : ι := e ⟨0, by omega⟩; let i₁ : ι := e ⟨1, by omega⟩; let i₂ : ι := e ⟨2, by omega⟩
  have hne_idx {a b : Fin (Fintype.card ι)} (hab : a ≠ b) : e a ≠ e b := fun h ↦ hab (e.injective h)
  have h01 : i₀ ≠ i₁ := hne_idx (by simp [Fin.ext_iff])
  have h02 : i₀ ≠ i₂ := hne_idx (by simp [Fin.ext_iff])
  have h12 : i₁ ≠ i₂ := hne_idx (by simp [Fin.ext_iff])
  let f : ι → ℝ → ℝ := fun i t ↦ if i = i₀ ∨ i = i₁ ∨ i = i₂ then |t| ^ (-2 / 3 : ℝ) else 1
  have hf_int : ∀ i, Integrable (f i) (gaussianReal (μ i) 1) := fun i ↦ by
    dsimp [f]; split_ifs
    · exact integrable_abs_rpow_neg_two_thirds_gaussianReal (μ i)
    · exact integrable_const 1
  have hprod_pi : Integrable (fun x : ι → ℝ ↦ 3⁻¹ * ∏ i : ι, f i (x i))
      (Measure.pi fun i ↦ gaussianReal (μ i) 1) :=
    (Integrable.fintype_prod hf_int).const_mul 3⁻¹
  have hprod_eq (x : ι → ℝ) :
      ∏ i : ι, f i (x i) =
        |x i₀| ^ (-2 / 3 : ℝ) * |x i₁| ^ (-2 / 3 : ℝ) * |x i₂| ^ (-2 / 3 : ℝ) := by
    rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ f i (x i)) (Finset.mem_univ i₀),
      ← Finset.mul_prod_erase (Finset.univ.erase i₀) (fun i ↦ f i (x i))
        (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ _⟩),
      ← Finset.mul_prod_erase ((Finset.univ.erase i₀).erase i₁) (fun i ↦ f i (x i))
        (Finset.mem_erase.mpr ⟨h12.symm, Finset.mem_erase.mpr ⟨h02.symm, Finset.mem_univ _⟩⟩)]
    have hrest : ∏ i ∈ (((Finset.univ.erase i₀).erase i₁).erase i₂), f i (x i) = 1 := by
      refine Finset.prod_eq_one fun j hj ↦ ?_
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hj
      simp [f, hj.2.2, hj.2.1, hj.1]
    rw [hrest, mul_one]; simp only [f, true_or, or_true, ↓reduceIte, mul_assoc]
  have hmLp : Measurable (WithLp.toLp 2 : (ι → ℝ) → EuclideanSpace ℝ ι) := by fun_prop
  rw [multivariateGaussian_one_eq_map_pi μ,
    integrable_map_measure (by fun_prop) hmLp.aemeasurable]
  refine hprod_pi.mono' (by fun_prop) ?_
  filter_upwards [ae_coord_ne_zero_pi_gaussianReal μ] with x hx
  simp only [Function.comp_apply, Real.norm_eq_abs, hprod_eq]
  rw [abs_of_nonneg (inv_nonneg.mpr (sq_nonneg _))]
  have hsum3 : x i₀ ^ 2 + x i₁ ^ 2 + x i₂ ^ 2 ≤ ∑ i : ι, x i ^ 2 := by
    have hle := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ ({i₀, i₁, i₂} : Finset ι)) (fun i _ _ ↦ sq_nonneg (x i))
    rw [Finset.sum_insert (by simp [h01, h02]), Finset.sum_insert (by simp [h12]),
      Finset.sum_singleton] at hle
    linarith
  have hamgm := Real.geom_mean_le_arith_mean3_weighted
    (w₁ := (1 / 3 : ℝ)) (w₂ := (1 / 3 : ℝ)) (w₃ := (1 / 3 : ℝ))
    (p₁ := x i₀ ^ 2) (p₂ := x i₁ ^ 2) (p₃ := x i₂ ^ 2)
    (by norm_num) (by norm_num) (by norm_num) (sq_nonneg _) (sq_nonneg _) (sq_nonneg _)
    (by norm_num)
  have hpow (t : ℝ) : (t ^ 2) ^ (1 / 3 : ℝ) = |t| ^ (2 / 3 : ℝ) := by
    rw [← sq_abs t, ← Real.rpow_natCast |t| 2, ← Real.rpow_mul (abs_nonneg t)]; norm_num
  rw [hpow, hpow, hpow] at hamgm
  have h3le : 3 * (|x i₀| ^ (2 / 3 : ℝ) * |x i₁| ^ (2 / 3 : ℝ) * |x i₂| ^ (2 / 3 : ℝ)) ≤
      ‖WithLp.toLp 2 x‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 x)]; linarith
  have hpos_lhs : 0 < 3 * (|x i₀| ^ (2 / 3 : ℝ) * |x i₁| ^ (2 / 3 : ℝ) * |x i₂| ^ (2 / 3 : ℝ)) :=
    mul_pos (by norm_num) (mul_pos (mul_pos (Real.rpow_pos_of_pos (abs_pos.mpr (hx i₀)) _)
      (Real.rpow_pos_of_pos (abs_pos.mpr (hx i₁)) _))
      (Real.rpow_pos_of_pos (abs_pos.mpr (hx i₂)) _))
  have hexp : -(2 / 3 : ℝ) = -2 / 3 := by norm_num
  refine (inv_anti₀ hpos_lhs h3le).trans_eq ?_
  rw [mul_inv, mul_inv, mul_inv, ← Real.rpow_neg (abs_nonneg _),
    ← Real.rpow_neg (abs_nonneg _), ← Real.rpow_neg (abs_nonneg _), hexp]

/-- For `3 ≤ Fintype.card ι` and any mean `μ`, `jamesSteinEstimator` belongs to
`L²(multivariateGaussian μ 1)`. -/
theorem memLp_two_jamesSteinEstimator_multivariateGaussian (hcard : 3 ≤ Fintype.card ι)
    (μ : EuclideanSpace ℝ ι) :
    MemLp (jamesSteinEstimator : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) 2
      (multivariateGaussian μ 1) := by
  rw [memLp_two_iff_integrable_sq_norm measurable_jamesSteinEstimator.aestronglyMeasurable]
  let c : ℝ := (Fintype.card ι : ℝ) - 2
  have hdom : Integrable (fun y : EuclideanSpace ℝ ι ↦ 2 * ‖y‖ ^ 2 + 2 * c ^ 2 * (‖y‖ ^ 2)⁻¹)
      (multivariateGaussian μ 1) :=
    (((memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).1
      IsGaussian.memLp_two_id).const_mul 2).add
      ((integrable_inv_norm_sq_multivariateGaussian hcard μ).const_mul (2 * c ^ 2))
  refine hdom.mono' (by fun_prop) (ae_of_all _ fun y ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  by_cases hy : y = 0
  · simp [hy]
  · have hn : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
    have hnorm_js : ‖jamesSteinEstimator y‖ ≤ ‖y‖ + |c| * ‖y‖⁻¹ := by
      rw [jamesSteinEstimator_def, norm_smul, Real.norm_eq_abs]
      calc |1 - c / ‖y‖ ^ 2| * ‖y‖
          ≤ (1 + |c / ‖y‖ ^ 2|) * ‖y‖ :=
            mul_le_mul_of_nonneg_right (by simpa using abs_sub (1 : ℝ) (c / ‖y‖ ^ 2))
              (norm_nonneg _)
        _ = ‖y‖ + |c| * ‖y‖⁻¹ := by
          rw [abs_div, abs_of_nonneg (sq_nonneg ‖y‖)]; field_simp [hn]
    have hsq : ‖jamesSteinEstimator y‖ ^ 2 ≤ (‖y‖ + |c| * ‖y‖⁻¹) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm_js 2
    nlinarith [sq_nonneg (‖y‖ - |c| * ‖y‖⁻¹), sq_abs c, inv_pow ‖y‖ 2, hsq]

private lemma integral_cross_jamesStein_eq (hcard : 3 ≤ Fintype.card ι) (μ : EuclideanSpace ℝ ι) :
    ∫ y : EuclideanSpace ℝ ι, ∑ i : ι, (y i - μ i) * (y i / ‖y‖ ^ 2)
        ∂(multivariateGaussian μ 1) =
      ((Fintype.card ι : ℝ) - 2) *
        ∫ y : EuclideanSpace ℝ ι, (‖y‖ ^ 2)⁻¹ ∂(multivariateGaussian μ 1) := by
  have hne : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  let γμ : Measure (EuclideanSpace ℝ ι) := multivariateGaussian μ 1
  let d : ℝ := (Fintype.card ι : ℝ)
  have hd3 : (3 : ℝ) ≤ d := show (3 : ℝ) ≤ (Fintype.card ι : ℝ) from by exact_mod_cast hcard
  let F : ℕ → EuclideanSpace ℝ ι → ℝ := fun n y ↦
    ∑ i : ι, (y i - μ i) * (y i / (‖y‖ ^ 2 + ((n : ℝ) + 1)⁻¹))
  let G : ℕ → EuclideanSpace ℝ ι → ℝ := fun n y ↦
    (d * (‖y‖ ^ 2 + ((n : ℝ) + 1)⁻¹) - 2 * ‖y‖ ^ 2) / (‖y‖ ^ 2 + ((n : ℝ) + 1)⁻¹) ^ 2
  have heq_n (n : ℕ) : ∫ y, F n y ∂γμ = ∫ y, G n y ∂γμ := by
    let ε : ℝ := ((n : ℝ) + 1)⁻¹; have hε : 0 < ε := by positivity
    have hterm (i : ι) :
        ∫ y : EuclideanSpace ℝ ι, (y i - μ i) * (y i / (‖y‖ ^ 2 + ε)) ∂γμ =
          ∫ y : EuclideanSpace ℝ ι, ((‖y‖ ^ 2 + ε) - 2 * y i ^ 2) / (‖y‖ ^ 2 + ε) ^ 2 ∂γμ :=
      (integral_sub_mul_eq_integral_fderiv_multivariateGaussian_of_bound μ
        (fun z ↦ z i / (‖z‖ ^ 2 + ε)) i
        (fun y ↦ (hasFDerivAt_coord_div_norm_sq_add i hε y).differentiableAt) (B := 3 * ε⁻¹)
        (abs_coord_div_norm_sq_add_le i hε) fun y ↦ by
          rw [fderiv_coord_div_norm_sq_add_single i hε y]
          exact abs_fderiv_coord_div_norm_sq_add_le i hε y).trans
        (integral_congr_ae (ae_of_all _ fun y ↦ fderiv_coord_div_norm_sq_add_single i hε y))
    have hFi (i : ι) :
        Integrable (fun y : EuclideanSpace ℝ ι ↦ (y i - μ i) * (y i / (‖y‖ ^ 2 + ε))) γμ := by
      have hcoord : Integrable (fun y : EuclideanSpace ℝ ι ↦ |y i - μ i|) γμ :=
        (((EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp IsGaussian.integrable_id).sub
          (integrable_const (μ i))).abs
      refine (hcoord.mul_const (max ε⁻¹ 1)).mono'
        ((by fun_prop (disch := intro _; positivity) : Continuous _).aestronglyMeasurable)
        (ae_of_all _ fun y ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_coord_div_norm_sq_add_le i hε y) (abs_nonneg _)
    have hGi (i : ι) :
        Integrable (fun y : EuclideanSpace ℝ ι ↦ ((‖y‖ ^ 2 + ε) - 2 * y i ^ 2) / (‖y‖ ^ 2 + ε) ^ 2)
          γμ :=
      Integrable.of_bound
        ((by fun_prop (disch := intro _; positivity) : Continuous _).aestronglyMeasurable)
        (3 * ε⁻¹) (ae_of_all _ fun y ↦ by
          rw [Real.norm_eq_abs]; exact abs_fderiv_coord_div_norm_sq_add_le i hε y)
    calc ∫ y, F n y ∂γμ
        = ∑ i : ι, ∫ y, (y i - μ i) * (y i / (‖y‖ ^ 2 + ε)) ∂γμ := by
          simpa [F] using integral_finsetSum Finset.univ (fun i _ ↦ hFi i)
      _ = ∑ i : ι, ∫ y, ((‖y‖ ^ 2 + ε) - 2 * y i ^ 2) / (‖y‖ ^ 2 + ε) ^ 2 ∂γμ :=
          Finset.sum_congr rfl fun i _ ↦ hterm i
      _ = ∫ y, ∑ i : ι, ((‖y‖ ^ 2 + ε) - 2 * y i ^ 2) / (‖y‖ ^ 2 + ε) ^ 2 ∂γμ :=
          (integral_finsetSum Finset.univ (fun i _ ↦ hGi i)).symm
      _ = ∫ y, G n y ∂γμ := integral_congr_ae (ae_of_all _ fun y ↦ by
          dsimp only [G, d]
          simp only [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const,
            Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, ← EuclideanSpace.real_norm_sq_eq y]
          rfl)
  have hinv_int : Integrable (fun y : EuclideanSpace ℝ ι ↦ (‖y‖ ^ 2)⁻¹) γμ :=
    integrable_inv_norm_sq_multivariateGaussian hcard μ
  have hboundF_int : Integrable (fun y : EuclideanSpace ℝ ι ↦ 1 + ‖μ‖ * ((1 + (‖y‖ ^ 2)⁻¹) / 2))
      γμ :=
    (integrable_const 1).add (((integrable_const 1).add hinv_int).div_const 2 |>.const_mul ‖μ‖)
  have heps : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have htendF : Tendsto (fun n ↦ ∫ y, F n y ∂γμ) atTop
      (𝓝 (∫ y, ∑ i : ι, (y i - μ i) * (y i / ‖y‖ ^ 2) ∂γμ)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun y ↦ 1 + ‖μ‖ * ((1 + (‖y‖ ^ 2)⁻¹) / 2))
      (fun n ↦ (by dsimp [F]; fun_prop (disch := intro _; positivity) : Continuous (F n)
        ).aestronglyMeasurable) hboundF_int
      (fun n ↦ ae_of_all _ fun y ↦ by
        rw [Real.norm_eq_abs]; exact abs_sum_sub_mul_div_norm_sq_add_le μ y (by positivity))
      (ae_of_all _ fun y ↦ ?_)
    by_cases hy : y = 0
    · simp [F, hy]
    · have hnorm2_pos : 0 < ‖y‖ ^ 2 := pow_pos (norm_pos_iff.mpr hy) 2
      have hFeq (n : ℕ) : F n y = ⟪y - μ, y⟫ / (‖y‖ ^ 2 + ((n : ℝ) + 1)⁻¹) :=
        sum_sub_mul_div_eq_inner_div μ y _
      have hleq : ∑ i : ι, (y i - μ i) * (y i / ‖y‖ ^ 2) = ⟪y - μ, y⟫ / ‖y‖ ^ 2 := by
        simpa using sum_sub_mul_div_eq_inner_div μ y 0
      simp_rw [hFeq, hleq]
      have hden : Tendsto (fun n : ℕ ↦ ‖y‖ ^ 2 + ((n : ℝ) + 1)⁻¹) atTop (𝓝 (‖y‖ ^ 2)) := by
        simpa using tendsto_const_nhds.add heps
      exact tendsto_const_nhds.div hden hnorm2_pos.ne'
  have htendG : Tendsto (fun n ↦ ∫ y, G n y ∂γμ) atTop (𝓝 (∫ y, (d - 2) * (‖y‖ ^ 2)⁻¹ ∂γμ)) := by
    refine tendsto_integral_of_dominated_convergence (fun y ↦ d * (‖y‖ ^ 2)⁻¹)
      (fun n ↦ (by dsimp [G]; fun_prop (disch := intro _; positivity) : Continuous (G n)
        ).aestronglyMeasurable) (hinv_int.const_mul d) ?_ ?_
    · intro n
      filter_upwards [ae_ne_zero_multivariateGaussian_one μ] with y hy
      have hnorm2_pos : 0 < ‖y‖ ^ 2 := pow_pos (norm_pos_iff.mpr hy) 2
      have hε : 0 < ((n : ℝ) + 1)⁻¹ := by positivity
      have hnum_nn : 0 ≤ d * (‖y‖ ^ 2 + ((n : ℝ) + 1)⁻¹) - 2 * ‖y‖ ^ 2 := by nlinarith
      have hnum_le : d * (‖y‖ ^ 2 + ((n : ℝ) + 1)⁻¹) - 2 * ‖y‖ ^ 2 ≤
          d * (‖y‖ ^ 2 + ((n : ℝ) + 1)⁻¹) := by nlinarith
      rw [Real.norm_eq_abs, abs_div, abs_of_nonneg hnum_nn,
        abs_of_pos (by positivity : 0 < (‖y‖ ^ 2 + ((n : ℝ) + 1)⁻¹) ^ 2)]
      refine (div_le_div_of_nonneg_right hnum_le (by positivity)).trans ?_
      rw [show (d * (‖y‖ ^ 2 + ((n : ℝ) + 1)⁻¹)) / (‖y‖ ^ 2 + ((n : ℝ) + 1)⁻¹) ^ 2 =
          d * (‖y‖ ^ 2 + ((n : ℝ) + 1)⁻¹)⁻¹ from by
        have hd_ne : ‖y‖ ^ 2 + ((n : ℝ) + 1)⁻¹ ≠ 0 := by positivity
        field_simp [hd_ne]]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ hnorm2_pos (le_add_of_nonneg_right hε.le))
        (by linarith)
    · filter_upwards [ae_ne_zero_multivariateGaussian_one μ] with y hy
      have hnorm2_pos : 0 < ‖y‖ ^ 2 := pow_pos (norm_pos_iff.mpr hy) 2
      have hden : Tendsto (fun n : ℕ ↦ ‖y‖ ^ 2 + ((n : ℝ) + 1)⁻¹) atTop (𝓝 (‖y‖ ^ 2)) := by
        simpa using tendsto_const_nhds.add heps
      have hnum : Tendsto (fun n : ℕ ↦ d * (‖y‖ ^ 2 + ((n : ℝ) + 1)⁻¹) - 2 * ‖y‖ ^ 2) atTop
          (𝓝 ((d - 2) * ‖y‖ ^ 2)) := by
        convert (hden.const_mul d).sub_const (2 * ‖y‖ ^ 2) using 2; ring
      convert hnum.div (hden.pow 2) (pow_ne_zero 2 hnorm2_pos.ne') using 2
      field_simp [hnorm2_pos.ne']
  exact (tendsto_nhds_unique htendF (htendG.congr fun n ↦ (heq_n n).symm)).trans
    (integral_const_mul (d - 2) _)

/-- **Stein's exact risk identity** for the James–Stein shrinkage estimator in dimension
`3 ≤ Fintype.card ι`: for every mean `μ : EuclideanSpace ℝ ι`, the MSE equals
`(Fintype.card ι : ℝ) - ((Fintype.card ι : ℝ) - 2) ^ 2 *
∫ y, (‖y‖ ^ 2)⁻¹ ∂(multivariateGaussian μ 1)`. -/
theorem stein_risk_identity_jamesStein (hcard : 3 ≤ Fintype.card ι) (μ : EuclideanSpace ℝ ι) :
    ∫ y : EuclideanSpace ℝ ι, ‖jamesSteinEstimator y - μ‖ ^ 2 ∂(multivariateGaussian μ 1) =
      (Fintype.card ι : ℝ) -
        ((Fintype.card ι : ℝ) - 2) ^ 2 *
          ∫ y : EuclideanSpace ℝ ι, (‖y‖ ^ 2)⁻¹ ∂(multivariateGaussian μ 1) := by
  let γμ : Measure (EuclideanSpace ℝ ι) := multivariateGaussian μ 1
  let c : ℝ := (Fintype.card ι : ℝ) - 2
  have hexpand (y : EuclideanSpace ℝ ι) :
      ‖jamesSteinEstimator y - μ‖ ^ 2 =
        ‖y - μ‖ ^ 2 - 2 * c * (∑ i : ι, (y i - μ i) * (y i / ‖y‖ ^ 2)) +
          c ^ 2 * (‖y‖ ^ 2)⁻¹ := by
    rw [jamesSteinEstimator_eq_sub, sub_right_comm, norm_sub_sq_real]
    have hinner : ⟪y - μ, (c / ‖y‖ ^ 2) • y⟫ =
        c * ∑ i : ι, (y i - μ i) * (y i / ‖y‖ ^ 2) := by
      rw [real_inner_smul_right, PiLp.inner_apply]
      simp only [RCLike.inner_apply, conj_trivial, PiLp.sub_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
    have hsq : ‖(c / ‖y‖ ^ 2) • y‖ ^ 2 = c ^ 2 * (‖y‖ ^ 2)⁻¹ := by
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, div_pow]
      by_cases hy : y = 0
      · simp [hy]
      · have hn2 : ‖y‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hy); field_simp [hn2]
    rw [hinner, hsq]; ring
  have hml_int : Integrable (fun y : EuclideanSpace ℝ ι ↦ ‖y - μ‖ ^ 2) γμ :=
    (memLp_two_iff_integrable_sq_norm
      (IsGaussian.memLp_two_id.sub (memLp_const μ)).aestronglyMeasurable).1
      (IsGaussian.memLp_two_id.sub (memLp_const μ))
  have hinv_int : Integrable (fun y : EuclideanSpace ℝ ι ↦ (‖y‖ ^ 2)⁻¹) γμ :=
    integrable_inv_norm_sq_multivariateGaussian hcard μ
  have hcross_int :
      Integrable (fun y : EuclideanSpace ℝ ι ↦ ∑ i : ι, (y i - μ i) * (y i / ‖y‖ ^ 2)) γμ := by
    refine ((integrable_const 1).add (((integrable_const 1).add hinv_int).div_const 2 |>.const_mul
      ‖μ‖)).mono' (by fun_prop) (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_eq_abs]; simpa using abs_sum_sub_mul_div_norm_sq_add_le μ y le_rfl
  have hml_val : ∫ y : EuclideanSpace ℝ ι, ‖y - μ‖ ^ 2 ∂γμ = (Fintype.card ι : ℝ) := by
    have hcov := TauCeti.integral_norm_sub_sq_eq_norm_integral_sub_sq_add_trace_covMatrix
      γμ IsGaussian.memLp_two_id μ
    rw [integral_id_multivariateGaussian, sub_self, norm_zero, zero_pow two_ne_zero, zero_add,
      covMatrix_multivariateGaussian μ Matrix.PosSemidef.one, Matrix.trace_one] at hcov
    exact hcov
  simp_rw [hexpand]
  rw [integral_add (f := fun y ↦ ‖y - μ‖ ^ 2 - 2 * c * ∑ i, (y i - μ i) * (y i / ‖y‖ ^ 2))
      (g := fun y ↦ c ^ 2 * (‖y‖ ^ 2)⁻¹)
      (hml_int.sub (hcross_int.const_mul (2 * c))) (hinv_int.const_mul (c ^ 2)),
    integral_sub (f := fun y ↦ ‖y - μ‖ ^ 2)
      (g := fun y ↦ 2 * c * ∑ i, (y i - μ i) * (y i / ‖y‖ ^ 2))
      hml_int (hcross_int.const_mul (2 * c)),
    integral_const_mul, integral_const_mul, hml_val, integral_cross_jamesStein_eq hcard μ]
  ring

/-- **James–Stein strict MSE dominance**: for `3 ≤ Fintype.card ι` and every mean
`μ : EuclideanSpace ℝ ι`, the mean-squared error of the James–Stein estimator is strictly less
than that of the maximum-likelihood estimator `y` (`(Fintype.card ι : ℝ)`). -/
theorem jamesStein_mse_lt_ml (hcard : 3 ≤ Fintype.card ι) (μ : EuclideanSpace ℝ ι) :
    ∫ y : EuclideanSpace ℝ ι, ‖jamesSteinEstimator y - μ‖ ^ 2 ∂(multivariateGaussian μ 1) <
      (Fintype.card ι : ℝ) := by
  have hne : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  rw [stein_risk_identity_jamesStein hcard μ]
  have hinv_pos : 0 < ∫ y : EuclideanSpace ℝ ι, (‖y‖ ^ 2)⁻¹ ∂(multivariateGaussian μ 1) := by
    rw [integral_pos_iff_support_of_nonneg (fun y ↦ inv_nonneg.mpr (sq_nonneg _))
      (integrable_inv_norm_sq_multivariateGaussian hcard μ),
      measure_congr (show Function.support (fun y : EuclideanSpace ℝ ι ↦ (‖y‖ ^ 2)⁻¹) =ᵐ[
          multivariateGaussian μ 1] Set.univ from by
        filter_upwards [ae_ne_zero_multivariateGaussian_one μ] with y hy; simp [hy]),
      measure_univ]
    exact zero_lt_one
  have hc2_pos : 0 < ((Fintype.card ι : ℝ) - 2) ^ 2 := by
    have hd3 : (3 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast hcard
    exact pow_pos (by linarith) 2
  linarith [mul_pos hc2_pos hinv_pos]

end SteinRiskIdentity

/-! ### 4. Exact Origin Evaluation, Isotropic Covariance, and Concrete Witnesses -/

section OriginEvaluation

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- At `μ = 0` in dimension `3 ≤ Fintype.card ι`, the inverse squared norm has expectation
`((Fintype.card ι : ℝ) - 2)⁻¹`. -/
theorem integral_inv_norm_sq_multivariateGaussian_zero (hcard : 3 ≤ Fintype.card ι) :
    ∫ y : EuclideanSpace ℝ ι, (‖y‖ ^ 2)⁻¹ ∂(multivariateGaussian 0 (1 : Matrix ι ι ℝ)) =
      ((Fintype.card ι : ℝ) - 2)⁻¹ := by
  have hmap_norm :
      (multivariateGaussian (0 : EuclideanSpace ℝ ι) (1 : Matrix ι ι ℝ)).map
          (fun y : EuclideanSpace ℝ ι ↦ ‖y‖ ^ 2) = chiSquaredMeasure (Fintype.card ι) := by
    rw [multivariateGaussian_one_eq_map_pi, Measure.map_map (by fun_prop) (by fun_prop),
      show (fun y : EuclideanSpace ℝ ι ↦ ‖y‖ ^ 2) ∘ (WithLp.toLp 2 : (ι → ℝ) → _) =
        fun x : ι → ℝ ↦ ∑ i, x i ^ 2 from
      funext fun x ↦ EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 x)]
    simpa [PiLp.zero_apply] using TauCeti.Probability.map_sum_sq_pi_gaussianReal (ι := ι) 1
  rw [← integral_map (by fun_prop : AEMeasurable (fun y : EuclideanSpace ℝ ι ↦ ‖y‖ ^ 2) _)
    (by fun_prop : AEStronglyMeasurable (fun x : ℝ ↦ x⁻¹) _), hmap_norm]
  have hd3 : (3 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast hcard
  have hrpow := TauCeti.Probability.integral_rpow_chiSquaredMeasure (by linarith)
    (show -((Fintype.card ι : ℝ) / 2) < (-1 : ℝ) by linarith)
  rw [show (fun x : ℝ ↦ x⁻¹) = fun x : ℝ ↦ x ^ (-1 : ℝ) from
    funext fun x ↦ (Real.rpow_neg_one x).symm, hrpow]
  have hs_pos : (0 : ℝ) < (Fintype.card ι : ℝ) / 2 - 1 := by linarith
  have hgamma := Real.Gamma_add_one hs_pos.ne'
  have hdiv2 : (Fintype.card ι : ℝ) / 2 - 1 = ((Fintype.card ι : ℝ) - 2) / 2 := by ring
  rw [show ((Fintype.card ι : ℝ) / 2 - 1) + 1 = (Fintype.card ι : ℝ) / 2 by ring] at hgamma
  rw [show (Fintype.card ι : ℝ) / 2 + (-1 : ℝ) = (Fintype.card ι : ℝ) / 2 - 1 by ring, hgamma,
    Real.rpow_neg_one, hdiv2]
  have hg_pos : 0 < Real.Gamma (((Fintype.card ι : ℝ) - 2) / 2) :=
    Real.Gamma_pos_of_pos (hdiv2 ▸ hs_pos)
  field_simp [hg_pos.ne', hs_pos.ne']

/-- At `μ = 0` in dimension `3 ≤ Fintype.card ι`, the mean-squared error of the James–Stein
estimator equals `2` independently of the dimension. -/
theorem integral_norm_sq_jamesSteinEstimator_zero (hcard : 3 ≤ Fintype.card ι) :
    ∫ y : EuclideanSpace ℝ ι, ‖jamesSteinEstimator y‖ ^ 2
        ∂(multivariateGaussian 0 (1 : Matrix ι ι ℝ)) = 2 := by
  have hstein := stein_risk_identity_jamesStein hcard (0 : EuclideanSpace ℝ ι)
  simp only [sub_zero] at hstein
  rw [hstein, integral_inv_norm_sq_multivariateGaussian_zero hcard]
  have hd2 : (Fintype.card ι : ℝ) - 2 ≠ 0 := by
    have : (3 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast hcard
    linarith
  field_simp [hd2]; ring

/-- At `μ = 0` in dimension `3 ≤ Fintype.card ι`, the James–Stein estimator is integrable and has
mean zero by odd symmetry. -/
theorem integral_jamesSteinEstimator_zero (hcard : 3 ≤ Fintype.card ι) :
    ∫ y : EuclideanSpace ℝ ι, jamesSteinEstimator y
        ∂(multivariateGaussian 0 (1 : Matrix ι ι ℝ)) = 0 := by
  have : Integrable jamesSteinEstimator (multivariateGaussian 0 (1 : Matrix ι ι ℝ)) :=
    (memLp_two_jamesSteinEstimator_multivariateGaussian hcard 0).integrable (by norm_num)
  have _ : (multivariateGaussian (0 : EuclideanSpace ℝ ι) (1 : Matrix ι ι ℝ)).IsNegInvariant :=
    ⟨IsGaussian.map_neg_eq_self _ (by simp)⟩
  exact MeasureTheory.integral_eq_zero_of_odd (Filter.Eventually.of_forall jamesSteinEstimator_neg)

private lemma covMatrix_map_of_linearIsometryEquiv
    (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (hg_meas : Measurable g)
    (hg_mem : MemLp g 2 (multivariateGaussian 0 (1 : Matrix ι ι ℝ)))
    (hg_iso : ∀ f : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι, ∀ y, f (g y) = g (f y)) :
    TauCeti.covMatrix ((multivariateGaussian 0 (1 : Matrix ι ι ℝ)).map g) =
      ((∫ y, ‖g y‖ ^ 2 ∂(multivariateGaussian 0 (1 : Matrix ι ι ℝ))) /
        (Fintype.card ι : ℝ)) • (1 : Matrix ι ι ℝ) := by
  let μ₀ : Measure (EuclideanSpace ℝ ι) := multivariateGaussian 0 (1 : Matrix ι ι ℝ)
  let ν : Measure (EuclideanSpace ℝ ι) := μ₀.map g
  have _ : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hg_meas.aemeasurable).mpr inferInstance
  have hν_mem : MemLp id 2 ν :=
    (memLp_map_measure_iff aestronglyMeasurable_id hg_meas.aemeasurable).2 hg_mem
  have hν_iso (f : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι) : ν.map f = ν := by
    calc ν.map f = μ₀.map (f ∘ g) := Measure.map_map (by fun_prop) hg_meas
      _ = μ₀.map (g ∘ f) := by congr 1; funext y; exact hg_iso f y
      _ = (μ₀.map f).map g := (Measure.map_map hg_meas (by fun_prop)).symm
      _ = ν := by rw [show μ₀.map f = μ₀ by simpa [μ₀] using stdGaussian_map f]
  have hbilin := TauCeti.covarianceBilin_eq_smul_innerSL hν_iso
  have hnorm_sq : ∫ x : EuclideanSpace ℝ ι, ‖x‖ ^ 2 ∂ν = ∫ y, ‖g y‖ ^ 2 ∂μ₀ :=
    integral_map hg_meas.aemeasurable (by fun_prop)
  have hdim : (Module.finrank ℝ (EuclideanSpace ℝ ι) : ℝ) = (Fintype.card ι : ℝ) := by
    simp [finrank_euclideanSpace]
  ext a i
  have hleft : covarianceBilin ν (EuclideanSpace.single a (1 : ℝ))
      (EuclideanSpace.single i (1 : ℝ)) = TauCeti.covMatrix ν a i := by
    rw [TauCeti.covarianceBilin_eq_covMatrix ν hν_mem]
    simp [PiLp.inner_apply, Matrix.toLpLin_apply, PiLp.single_apply]
  have hright : (((∫ x, ‖x‖ ^ 2 ∂ν) / Module.finrank ℝ (EuclideanSpace ℝ ι)) •
      innerSL ℝ) (EuclideanSpace.single a (1 : ℝ)) (EuclideanSpace.single i (1 : ℝ)) =
      (((∫ y, ‖g y‖ ^ 2 ∂μ₀) / (Fintype.card ι : ℝ)) • (1 : Matrix ι ι ℝ)) a i := by
    simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, hnorm_sq, hdim,
      EuclideanSpace.inner_single_left, conj_trivial, PiLp.single_apply, Matrix.smul_apply,
      Matrix.one_apply]
    split_ifs <;> simp
  rw [← hleft, hbilin, hright]

/-- At `μ = 0` in dimension `3 ≤ Fintype.card ι`, the pushforward of `multivariateGaussian 0 1`
under `jamesSteinEstimator` has isotropic covariance matrix `(2 / Fintype.card ι) • 1`. -/
theorem covMatrix_map_jamesSteinEstimator_zero (hcard : 3 ≤ Fintype.card ι) :
    TauCeti.covMatrix ((multivariateGaussian 0 (1 : Matrix ι ι ℝ)).map jamesSteinEstimator) =
      (2 / (Fintype.card ι : ℝ)) • (1 : Matrix ι ι ℝ) := by
  have h := covMatrix_map_of_linearIsometryEquiv jamesSteinEstimator measurable_jamesSteinEstimator
    (memLp_two_jamesSteinEstimator_multivariateGaussian hcard 0)
    jamesSteinEstimator_linearIsometryEquiv
  rwa [integral_norm_sq_jamesSteinEstimator_zero hcard] at h

private def swapCoordIsometry (a i : ι) : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι where
  toFun y := WithLp.toLp 2 (fun k ↦ y (Equiv.swap a i k))
  invFun y := WithLp.toLp 2 (fun k ↦ y (Equiv.swap a i k))
  left_inv y := by ext k; simp
  right_inv y := by ext k; simp
  map_add' x y := by ext k; simp
  map_smul' c x := by ext k; simp
  norm_map' y := by
    change ‖WithLp.toLp 2 (fun k ↦ y (Equiv.swap a i k))‖ = ‖y‖
    have hsq : ‖WithLp.toLp 2 (fun k ↦ y (Equiv.swap a i k))‖ ^ 2 = ‖y‖ ^ 2 := by
      simp only [EuclideanSpace.real_norm_sq_eq]
      exact Equiv.sum_comp (Equiv.swap a i) (fun k ↦ y k ^ 2)
    nlinarith [norm_nonneg (WithLp.toLp 2 (fun k ↦ y (Equiv.swap a i k))), norm_nonneg y]

/-- At `μ = 0` in dimension `3 ≤ Fintype.card ι`, the cross-covariance between the `a`-th
coordinate of `jamesSteinEstimator y` and the `i`-th observation coordinate `y i` equals
`(2 / Fintype.card ι) * (1 : Matrix ι ι ℝ) a i`. -/
theorem cov_jamesSteinEstimator_coord_zero (hcard : 3 ≤ Fintype.card ι) (a i : ι) :
    cov[fun y : EuclideanSpace ℝ ι ↦ jamesSteinEstimator y a, fun y ↦ y i;
        multivariateGaussian 0 (1 : Matrix ι ι ℝ)] =
      (2 / (Fintype.card ι : ℝ)) * (1 : Matrix ι ι ℝ) a i := by
  let μ₀ : Measure (EuclideanSpace ℝ ι) := multivariateGaussian 0 (1 : Matrix ι ι ℝ)
  let gPlus : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι := fun y ↦ jamesSteinEstimator y + y
  let gMinus : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι := fun y ↦ jamesSteinEstimator y - y
  have hgPlus_meas : Measurable gPlus := measurable_jamesSteinEstimator.add measurable_id
  have hgMinus_meas : Measurable gMinus := measurable_jamesSteinEstimator.sub measurable_id
  have hjs_mem := memLp_two_jamesSteinEstimator_multivariateGaussian hcard (0 : EuclideanSpace ℝ ι)
  have hid_mem : MemLp (fun y : EuclideanSpace ℝ ι ↦ y) 2 μ₀ := IsGaussian.memLp_two_id
  have hgPlus_cov : TauCeti.covMatrix (μ₀.map gPlus) =
      ((∫ y, ‖gPlus y‖ ^ 2 ∂μ₀) / (Fintype.card ι : ℝ)) • (1 : Matrix ι ι ℝ) :=
    covMatrix_map_of_linearIsometryEquiv gPlus hgPlus_meas (hjs_mem.add hid_mem)
      (fun f y ↦ by simp [gPlus, map_add, jamesSteinEstimator_linearIsometryEquiv])
  have hgMinus_cov : TauCeti.covMatrix (μ₀.map gMinus) =
      ((∫ y, ‖gMinus y‖ ^ 2 ∂μ₀) / (Fintype.card ι : ℝ)) • (1 : Matrix ι ι ℝ) :=
    covMatrix_map_of_linearIsometryEquiv gMinus hgMinus_meas (hjs_mem.sub hid_mem)
      (fun f y ↦ by simp [gMinus, map_sub, jamesSteinEstimator_linearIsometryEquiv])
  have hinner_val : ∫ y : EuclideanSpace ℝ ι, ⟪jamesSteinEstimator y, y⟫ ∂μ₀ = 2 := by
    have hne : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
    have hae : (fun y : EuclideanSpace ℝ ι ↦ ⟪jamesSteinEstimator y, y⟫) =ᵐ[μ₀]
        fun y ↦ ‖y‖ ^ 2 - ((Fintype.card ι : ℝ) - 2) := by
      filter_upwards [ae_ne_zero_multivariateGaussian_one (0 : EuclideanSpace ℝ ι)] with y hy
      exact inner_jamesSteinEstimator_self hy
    have hnorm2_int : Integrable (fun y : EuclideanSpace ℝ ι ↦ ‖y‖ ^ 2) μ₀ :=
      (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).1 hid_mem
    have hnorm2_val : ∫ y : EuclideanSpace ℝ ι, ‖y‖ ^ 2 ∂μ₀ = (Fintype.card ι : ℝ) := by
      have hcov := TauCeti.integral_norm_sub_sq_eq_norm_integral_sub_sq_add_trace_covMatrix
        μ₀ hid_mem 0
      rw [integral_id_multivariateGaussian, sub_zero, norm_zero, zero_pow two_ne_zero, zero_add,
        covMatrix_multivariateGaussian 0 Matrix.PosSemidef.one, Matrix.trace_one] at hcov
      simpa using hcov
    rw [integral_congr_ae hae, integral_sub hnorm2_int (integrable_const _), hnorm2_val,
      integral_const, probReal_univ, one_smul]
    ring
  have hdiff_int : ∫ y, ‖gPlus y‖ ^ 2 ∂μ₀ - ∫ y, ‖gMinus y‖ ^ 2 ∂μ₀ = 8 := by
    have hplus_int : Integrable (fun y : EuclideanSpace ℝ ι ↦ ‖gPlus y‖ ^ 2) μ₀ :=
      (memLp_two_iff_integrable_sq_norm (hjs_mem.add hid_mem).aestronglyMeasurable).1
        (hjs_mem.add hid_mem)
    have hminus_int : Integrable (fun y : EuclideanSpace ℝ ι ↦ ‖gMinus y‖ ^ 2) μ₀ :=
      (memLp_two_iff_integrable_sq_norm (hjs_mem.sub hid_mem).aestronglyMeasurable).1
        (hjs_mem.sub hid_mem)
    rw [← integral_sub hplus_int hminus_int]
    simp_rw [show ∀ y, ‖gPlus y‖ ^ 2 - ‖gMinus y‖ ^ 2 = 4 * ⟪jamesSteinEstimator y, y⟫ from
      fun y ↦ by simp only [gPlus, gMinus, norm_add_sq_real, norm_sub_sq_real]; ring,
      integral_const_mul, hinner_val]
    norm_num
  have hmat_diff :
      TauCeti.covMatrix (μ₀.map gPlus) a i - TauCeti.covMatrix (μ₀.map gMinus) a i =
        (8 / (Fintype.card ι : ℝ)) * (1 : Matrix ι ι ℝ) a i := by
    rw [hgPlus_cov, hgMinus_cov]; simp only [Matrix.smul_apply, smul_eq_mul]
    rw [← sub_mul, ← sub_div, hdiff_int]
  have hjs_a : MemLp (fun y ↦ jamesSteinEstimator y a) 2 μ₀ :=
    (EuclideanSpace.proj (𝕜 := ℝ) a).comp_memLp' hjs_mem
  have hjs_i : MemLp (fun y ↦ jamesSteinEstimator y i) 2 μ₀ :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' hjs_mem
  have hy_a : MemLp (fun y ↦ y a) 2 μ₀ := (EuclideanSpace.proj (𝕜 := ℝ) a).comp_memLp' hid_mem
  have hy_i : MemLp (fun y ↦ y i) 2 μ₀ := (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' hid_mem
  have hplus_expand :
      TauCeti.covMatrix (μ₀.map gPlus) a i =
        cov[fun y ↦ jamesSteinEstimator y a, fun y ↦ jamesSteinEstimator y i; μ₀] +
          cov[fun y ↦ jamesSteinEstimator y a, fun y ↦ y i; μ₀] +
          cov[fun y ↦ y a, fun y ↦ jamesSteinEstimator y i; μ₀] +
          cov[fun y ↦ y a, fun y ↦ y i; μ₀] := by
    rw [TauCeti.covMatrix_apply]
    change cov[EuclideanSpace.proj (𝕜 := ℝ) a, EuclideanSpace.proj (𝕜 := ℝ) i; μ₀.map gPlus] = _
    rw [covariance_map (EuclideanSpace.proj (𝕜 := ℝ) a).continuous.aestronglyMeasurable
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.aestronglyMeasurable hgPlus_meas.aemeasurable]
    change cov[(fun y ↦ jamesSteinEstimator y a) + (fun y ↦ y a),
      (fun y ↦ jamesSteinEstimator y i) + (fun y ↦ y i); μ₀] = _
    rw [covariance_add_left hjs_a hy_a (hjs_i.add hy_i),
      covariance_add_right hjs_a hjs_i hy_i, covariance_add_right hy_a hjs_i hy_i]; ring
  have hminus_expand :
      TauCeti.covMatrix (μ₀.map gMinus) a i =
        cov[fun y ↦ jamesSteinEstimator y a, fun y ↦ jamesSteinEstimator y i; μ₀] -
          cov[fun y ↦ jamesSteinEstimator y a, fun y ↦ y i; μ₀] -
          cov[fun y ↦ y a, fun y ↦ jamesSteinEstimator y i; μ₀] +
          cov[fun y ↦ y a, fun y ↦ y i; μ₀] := by
    rw [TauCeti.covMatrix_apply]
    change cov[EuclideanSpace.proj (𝕜 := ℝ) a, EuclideanSpace.proj (𝕜 := ℝ) i; μ₀.map gMinus] = _
    rw [covariance_map (EuclideanSpace.proj (𝕜 := ℝ) a).continuous.aestronglyMeasurable
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.aestronglyMeasurable hgMinus_meas.aemeasurable]
    exact covariance_fun_sub_fun_sub hjs_a hy_a hjs_i hy_i
  have hswap : cov[fun y : EuclideanSpace ℝ ι ↦ y a, fun y ↦ jamesSteinEstimator y i; μ₀] =
      cov[fun y : EuclideanSpace ℝ ι ↦ jamesSteinEstimator y a, fun y ↦ y i; μ₀] := by
    let f := swapCoordIsometry a i
    calc cov[fun y : EuclideanSpace ℝ ι ↦ y a, fun y ↦ jamesSteinEstimator y i; μ₀]
        = cov[fun y ↦ jamesSteinEstimator y i, fun y ↦ y a; μ₀] := covariance_comm _ _
      _ = cov[fun y ↦ jamesSteinEstimator y i, fun y ↦ y a; μ₀.map f] := by
          rw [show μ₀.map f = μ₀ by simpa [μ₀] using stdGaussian_map f]
      _ = cov[fun y ↦ jamesSteinEstimator (f y) i, fun y ↦ (f y) a; μ₀] := by
          rw [covariance_map (by fun_prop) (by fun_prop) (by fun_prop)]; rfl
      _ = cov[fun y ↦ jamesSteinEstimator y a, fun y ↦ y i; μ₀] := by
          congr 1 <;> funext y
          · rw [← jamesSteinEstimator_linearIsometryEquiv f y]
            change (swapCoordIsometry a i (jamesSteinEstimator y)) i = jamesSteinEstimator y a
            simp [swapCoordIsometry]
          · change (swapCoordIsometry a i y) a = y i; simp [swapCoordIsometry]
  rw [hplus_expand, hminus_expand, hswap] at hmat_diff
  have h4 : 4 * cov[fun y : EuclideanSpace ℝ ι ↦ jamesSteinEstimator y a, fun y ↦ y i; μ₀] =
      8 / (Fintype.card ι : ℝ) * (1 : Matrix ι ι ℝ) a i := by linarith
  have h8 : (8 : ℝ) / (Fintype.card ι : ℝ) * (1 : Matrix ι ι ℝ) a i =
      4 * ((2 / (Fintype.card ι : ℝ)) * (1 : Matrix ι ι ℝ) a i) := by ring
  exact show cov[fun y : EuclideanSpace ℝ ι ↦ jamesSteinEstimator y a, fun y ↦ y i; μ₀] =
      (2 / (Fintype.card ι : ℝ)) * (1 : Matrix ι ι ℝ) a i by linarith [h4, h8]

/-- Concrete `[Nontrivial]` witnesses on `Fin 3` (minimal dimension for dominance) and `Fin 14`
at `μ = 0`: verifies exact MSE `2 < 3` and `2 < 14`, inverse squared-norm expectation `1` on
`Fin 3`, isotropic covariance `(2 / 3) • 1` on `Fin 3` and `(1 / 7) • 1` (`2 / 14 = 1 / 7`) on
`Fin 14`, and a nonzero vector `y` where `jamesSteinEstimator y ≠ 0` and
`jamesSteinEstimator y ≠ y`. -/
private theorem exists_fin3_and_fin14_jamesStein_witness :
    Nontrivial (EuclideanSpace ℝ (Fin 3)) ∧
    Nontrivial (EuclideanSpace ℝ (Fin 14)) ∧
      (∫ y : EuclideanSpace ℝ (Fin 3), (‖y‖ ^ 2)⁻¹
          ∂(multivariateGaussian 0 (1 : Matrix (Fin 3) (Fin 3) ℝ)) = 1) ∧
      (∫ y : EuclideanSpace ℝ (Fin 3), ‖jamesSteinEstimator y - 0‖ ^ 2
          ∂(multivariateGaussian 0 (1 : Matrix (Fin 3) (Fin 3) ℝ)) = 2) ∧
      (∫ y : EuclideanSpace ℝ (Fin 3), ‖jamesSteinEstimator y - 0‖ ^ 2
          ∂(multivariateGaussian 0 (1 : Matrix (Fin 3) (Fin 3) ℝ)) < 3) ∧
      (TauCeti.covMatrix ((multivariateGaussian (0 : EuclideanSpace ℝ (Fin 3)) 1).map
          jamesSteinEstimator) = (2 / 3 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) ∧
      (∫ y : EuclideanSpace ℝ (Fin 14), ‖jamesSteinEstimator y - 0‖ ^ 2
          ∂(multivariateGaussian 0 (1 : Matrix (Fin 14) (Fin 14) ℝ)) = 2) ∧
      (∫ y : EuclideanSpace ℝ (Fin 14), ‖jamesSteinEstimator y - 0‖ ^ 2
          ∂(multivariateGaussian 0 (1 : Matrix (Fin 14) (Fin 14) ℝ)) < 14) ∧
      (TauCeti.covMatrix ((multivariateGaussian (0 : EuclideanSpace ℝ (Fin 14)) 1).map
          jamesSteinEstimator) = (1 / 7 : ℝ) • (1 : Matrix (Fin 14) (Fin 14) ℝ)) ∧
      (cov[fun y : EuclideanSpace ℝ (Fin 14) ↦ jamesSteinEstimator y 0, fun y ↦ y 0;
          multivariateGaussian 0 (1 : Matrix (Fin 14) (Fin 14) ℝ)] = 1 / 7) ∧
      (∃ y : EuclideanSpace ℝ (Fin 3), y ≠ 0 ∧ jamesSteinEstimator y ≠ 0 ∧
        jamesSteinEstimator y ≠ y) := by
  have h3_inv := integral_inv_norm_sq_multivariateGaussian_zero (ι := Fin 3) (by simp)
  have h3_lt := jamesStein_mse_lt_ml (ι := Fin 3) (by simp) 0
  have h3_cov := covMatrix_map_jamesSteinEstimator_zero (ι := Fin 3) (by simp)
  have h14_lt := jamesStein_mse_lt_ml (ι := Fin 14) (by simp) 0
  have h14_cov := covMatrix_map_jamesSteinEstimator_zero (ι := Fin 14) (by simp)
  have h14_cross := cov_jamesSteinEstimator_coord_zero (ι := Fin 14) (by simp) 0 0
  simp only [Fintype.card_fin, Nat.cast_ofNat] at h3_inv h3_lt h3_cov h14_lt h14_cov h14_cross
  rw [show ((3 : ℝ) - 2)⁻¹ = 1 by norm_num] at h3_inv
  rw [show (2 : ℝ) / 14 = 1 / 7 by norm_num] at h14_cov h14_cross
  simp only [Matrix.one_apply_eq, mul_one] at h14_cross
  let y : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![2, 0, 0]
  have hy_norm : ‖y‖ ^ 2 = 4 := by
    rw [EuclideanSpace.real_norm_sq_eq]; simp [y, Fin.sum_univ_three]; norm_num
  have hy0 : y ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h; norm_num [y] at h0
  refine ⟨inferInstance, inferInstance, h3_inv,
    by simpa [sub_zero] using integral_norm_sq_jamesSteinEstimator_zero (ι := Fin 3) (by simp),
    h3_lt, h3_cov,
    by simpa [sub_zero] using integral_norm_sq_jamesSteinEstimator_zero (ι := Fin 14) (by simp),
    h14_lt, h14_cov, h14_cross,
    ⟨y, hy0, jamesSteinEstimator_ne_zero hy0 (by rw [hy_norm]; norm_num), fun h ↦ by
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h
      simp only [jamesSteinEstimator_apply, Fintype.card_fin, Nat.cast_ofNat, hy_norm] at h0
      norm_num [y] at h0⟩⟩

end OriginEvaluation

end PaperLib.ProbabilityTheory

end
