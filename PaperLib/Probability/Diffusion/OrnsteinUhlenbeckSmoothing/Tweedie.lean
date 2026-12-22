/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.Diffusion.OrnsteinUhlenbeckSmoothing.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Probability.Distributions.Cauchy

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Distributions.Cauchy.Basic
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Multivariate Tweedie Formula and Gaussian Smoothing Witness

This module proves differentiability under the integral sign for the Ornstein--Uhlenbeck smoothed
density `PaperLib.ProbabilityTheory.ouSmoothedPDF` and derives the multivariate Tweedie score
identity expressing `∇ (fun y ↦ Real.log (ouSmoothedPDF P σ y)) u` in terms of the reverse kernel
`PaperLib.ProbabilityTheory.ouReverseKernel P σ u` and `condDistrib`. It also provides exact
verification on `stdGaussian E` and a Cauchy sharpness witness for the quadratic tilt parameter `s >
0`.

## Main declarations

- `PaperLib.ProbabilityTheory.hasGradientAt_ouKernelPDF_left`,
`PaperLib.ProbabilityTheory.norm_ouKernelPDF_gradient_le`: pointwise spatial gradient of
`ouKernelPDF` and its uniform global bound.
- `PaperLib.ProbabilityTheory.hasGradientAt_ouSmoothedPDF`,
`PaperLib.ProbabilityTheory.hasGradientAt_log_ouSmoothedPDF`: Fréchet differentiability and gradient
of `ouSmoothedPDF P σ` and `log ∘ ouSmoothedPDF P σ` for every finite Borel measure `P` and `σ > 0`.
- `PaperLib.ProbabilityTheory.gradient_log_ouSmoothedPDF_sigma_one`: exact score `-u` at `σ = 1`.
- `PaperLib.ProbabilityTheory.gradient_log_ouSmoothedPDF_eq_ouReverseKernel`,
`PaperLib.ProbabilityTheory.gradient_log_ouSmoothedPDF_eq_condDistrib`: multivariate Tweedie formula
relating the score to the conditional expectation under `ouReverseKernel` and `condDistrib`.
- `PaperLib.ProbabilityTheory.ouLaw_stdGaussian`,
  `PaperLib.ProbabilityTheory.ouSmoothedPDF_stdGaussian`,
  `PaperLib.ProbabilityTheory.gradient_log_ouSmoothedPDF_stdGaussian`,
  `PaperLib.ProbabilityTheory.integral_id_ouReverseKernel_stdGaussian`: standard Gaussian
  fixed-point identities.
- `PaperLib.ProbabilityTheory.integrable_id_expQuadLinearTilt_cauchy`,
`PaperLib.ProbabilityTheory.not_integrable_id_expQuadLinearTilt_cauchy_zero`: sharpness of `s > 0`
for moment existence on `cauchyMeasure`.

## References

* Curtis McDonald, *Technical Note on Relating Scores of Tilted Distributions*, arXiv:2604.27196
  (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real InnerProductSpace
open scoped ENNReal NNReal Gradient RealInnerProductSpace

namespace PaperLib.ProbabilityTheory

section KernelGradient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Pointwise spatial gradient of `y ↦ ouKernelPDF σ y x` on a complete inner product space `E`
for `σ > 0`. -/
theorem hasGradientAt_ouKernelPDF_left [CompleteSpace E] {σ : ℝ} (hσ : 0 < σ) (u x : E) :
    HasGradientAt (fun y ↦ ouKernelPDF σ y x)
      (ouKernelPDF σ u x • (-(σ ^ 2)⁻¹ • (u - √(1 - σ ^ 2) • x))) u := by
  let c : ℝ := (2 * π * σ ^ 2) ^ (-(Module.finrank ℝ E : ℝ) / 2)
  let q : E → ℝ := fun y ↦ -(2 * σ ^ 2)⁻¹ * ‖y - √(1 - σ ^ 2) • x‖ ^ 2
  have hnorm := TauCeti.hasGradientAt_norm_sq_sub (√(1 - σ ^ 2) • x) u
  have hq : HasGradientAt q (-(σ ^ 2)⁻¹ • (u - √(1 - σ ^ 2) • x)) u := by
    rw [hasGradientAt_iff_hasFDerivAt] at hnorm ⊢
    refine (hnorm.const_mul (-(2 * σ ^ 2)⁻¹)).congr_fderiv ?_
    ext z
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      toDual_apply_apply, real_inner_smul_left]
    field_simp [hσ.ne']
  have hexp : HasGradientAt (fun y ↦ exp (q y))
      (exp (q u) • (-(σ ^ 2)⁻¹ • (u - √(1 - σ ^ 2) • x))) u :=
    (Real.hasDerivAt_exp (q u)).comp_hasGradientAt hq
  have hscaled : HasGradientAt (fun y ↦ c * exp (q y))
      (ouKernelPDF σ u x • (-(σ ^ 2)⁻¹ • (u - √(1 - σ ^ 2) • x))) u := by
    rw [hasGradientAt_iff_hasFDerivAt] at hexp ⊢
    refine (hexp.const_mul c).congr_fderiv ?_
    ext z
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      toDual_apply_apply, real_inner_smul_left, ouKernelPDF_of_pos hσ, q, c, neg_mul,
      ← div_eq_inv_mul, neg_div]
    ring
  have hfun : (fun y ↦ ouKernelPDF σ y x) = fun y ↦ c * exp (q y) := by
    ext y
    rw [ouKernelPDF_of_pos hσ]
    simp only [c, q, neg_mul, ← div_eq_inv_mul, neg_div]
  rw [hfun]
  exact hscaled

/-- Uniform global norm bound on the spatial gradient of `ouKernelPDF σ · x` for `σ > 0`. -/
theorem norm_ouKernelPDF_gradient_le {σ : ℝ} (hσ : 0 < σ) (y x : E) :
    ‖ouKernelPDF σ y x • (-(σ ^ 2)⁻¹ • (y - √(1 - σ ^ 2) • x))‖ ≤
      (2 * π * σ ^ 2) ^ (-(Module.finrank ℝ E : ℝ) / 2) * σ⁻¹ := by
  let r : ℝ := ‖y - √(1 - σ ^ 2) • x‖ / σ
  have hr_exp : r * exp (-r ^ 2 / 2) ≤ 1 := by
    have hpoly : r ≤ 1 + r ^ 2 / 2 := by nlinarith [sq_nonneg (r - 1)]
    have hpow : 1 + r ^ 2 / 2 ≤ exp (r ^ 2 / 2) := by
      linarith [Real.add_one_le_exp (r ^ 2 / 2)]
    calc r * exp (-r ^ 2 / 2)
        ≤ exp (r ^ 2 / 2) * exp (-r ^ 2 / 2) :=
          mul_le_mul_of_nonneg_right (hpoly.trans hpow) (exp_pos _).le
      _ = 1 := by
          rw [← exp_add, show r ^ 2 / 2 + -r ^ 2 / 2 = 0 by ring, exp_zero]
  have hnorm :
      ‖ouKernelPDF σ y x • (-(σ ^ 2)⁻¹ • (y - √(1 - σ ^ 2) • x))‖ =
        (2 * π * σ ^ 2) ^ (-(Module.finrank ℝ E : ℝ) / 2) * σ⁻¹ * (r * exp (-r ^ 2 / 2)) := by
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (ouKernelPDF_nonneg σ y x), norm_neg,
      Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg σ)), ouKernelPDF_of_pos hσ]
    have hexp : -‖y - √(1 - σ ^ 2) • x‖ ^ 2 / (2 * σ ^ 2) = -r ^ 2 / 2 := by
      simp only [r, div_pow]
      field_simp [hσ.ne']
    rw [hexp]
    simp only [r]
    field_simp [hσ.ne']
  rw [hnorm]
  exact mul_le_of_le_one_right (by positivity) hr_exp

end KernelGradient

section TweedieFormula

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Differentiability under the integral sign for `PaperLib.ProbabilityTheory.ouSmoothedPDF P σ` (`σ
> 0`), holding for every finite Borel measure `P` with no moment hypotheses. -/
theorem hasGradientAt_ouSmoothedPDF (P : Measure E) [IsFiniteMeasure P] {σ : ℝ} (hσ : 0 < σ)
    (u : E) :
    HasGradientAt (ouSmoothedPDF P σ)
      (∫ x, ouKernelPDF σ u x • (-(σ ^ 2)⁻¹ • (u - √(1 - σ ^ 2) • x)) ∂P) u := by
  let L : E →L[ℝ] StrongDual ℝ E := (toDual ℝ E).toContinuousLinearEquiv.toContinuousLinearMap
  let v : E → E → E := fun y x ↦ ouKernelPDF σ y x • (-(σ ^ 2)⁻¹ • (y - √(1 - σ ^ 2) • x))
  let C : ℝ := (2 * π * σ ^ 2) ^ (-(Module.finrank ℝ E : ℝ) / 2) * σ⁻¹
  have hv_int : Integrable (fun x ↦ v u x) P := by
    have hcont : Continuous (fun x ↦ v u x) := by
      unfold v
      fun_prop
    refine (integrable_const C).mono' hcont.aestronglyMeasurable ?_
    exact ae_of_all P fun x ↦ norm_ouKernelPDF_gradient_le hσ u x
  have hf_bound : ∀ᵐ x ∂P, ∀ y ∈ (Set.univ : Set E), ‖L (v y x)‖ ≤ C :=
    ae_of_all P fun x y _ ↦ by
      change ‖(toDual ℝ E) (v y x)‖ ≤ C
      rw [LinearIsometryEquiv.norm_map]
      exact norm_ouKernelPDF_gradient_le hσ y x
  have hF_meas : ∀ᶠ y in nhds u, AEStronglyMeasurable (fun x ↦ ouKernelPDF σ y x) P :=
    Filter.Eventually.of_forall fun y ↦
      (continuous_ouKernelPDF_right σ y).aestronglyMeasurable
  have hF_int : Integrable (fun x ↦ ouKernelPDF σ u x) P := by
    let B : ℝ := (2 * π * σ ^ 2) ^ (-(Module.finrank ℝ E : ℝ) / 2)
    refine (integrable_const B).mono'
      (continuous_ouKernelPDF_right σ u).aestronglyMeasurable ?_
    exact ae_of_all P fun x ↦ by
      rw [Real.norm_of_nonneg (ouKernelPDF_nonneg σ u x)]
      exact ouKernelPDF_le hσ u x
  have hF'_meas : AEStronglyMeasurable (fun x ↦ L (v u x)) P :=
    (L.continuous.comp (by
      unfold v
      fun_prop)).aestronglyMeasurable
  have hdiff : ∀ᵐ x ∂P, ∀ y ∈ (Set.univ : Set E),
      HasFDerivAt (fun z ↦ ouKernelPDF σ z x) (L (v y x)) y :=
    ae_of_all P fun x y _ ↦ by
      have hg := hasGradientAt_ouKernelPDF_left hσ y x
      rw [hasGradientAt_iff_hasFDerivAt] at hg
      exact hg
  have hfderiv := hasFDerivAt_integral_of_dominated_of_fderiv_le Filter.univ_mem hF_meas hF_int
    hF'_meas hf_bound (integrable_const C) hdiff
  rw [hasGradientAt_iff_hasFDerivAt]
  have hcomp : (toDual ℝ E) (∫ x, v u x ∂P) = ∫ x, L (v u x) ∂P :=
    (L.integral_comp_comm hv_int).symm
  rw [show (toDual ℝ E) (∫ x, ouKernelPDF σ u x • (-(σ ^ 2)⁻¹ • (u - √(1 - σ ^ 2) • x)) ∂P) =
      ∫ x, L (v u x) ∂P from hcomp]
  simpa only [show ouSmoothedPDF P σ = fun x ↦ ∫ a, ouKernelPDF σ x a ∂P from
    funext (ouSmoothedPDF_def P σ)] using hfderiv

/-- Log-density differentiability for `PaperLib.ProbabilityTheory.ouSmoothedPDF P σ` at every `u :
E` for `σ > 0` and any finite nonzero Borel measure `P`. -/
theorem hasGradientAt_log_ouSmoothedPDF (P : Measure E) [IsFiniteMeasure P] [NeZero P]
    {σ : ℝ} (hσ : 0 < σ) (u : E) :
    HasGradientAt (fun y ↦ Real.log (ouSmoothedPDF P σ y))
      ((ouSmoothedPDF P σ u)⁻¹ •
        ∫ x, ouKernelPDF σ u x • (-(σ ^ 2)⁻¹ • (u - √(1 - σ ^ 2) • x)) ∂P) u :=
  (Real.hasDerivAt_log (ouSmoothedPDF_pos P hσ u).ne').comp_hasGradientAt
    (hasGradientAt_ouSmoothedPDF P hσ u)

/-- Score of `PaperLib.ProbabilityTheory.ouSmoothedPDF P 1` at `σ = 1` equals `-u` identically for
any finite nonzero Borel measure `P`. -/
@[simp]
theorem gradient_log_ouSmoothedPDF_sigma_one (P : Measure E) [IsFiniteMeasure P] [NeZero P]
    (u : E) :
    ∇ (fun y ↦ Real.log (ouSmoothedPDF P 1 y)) u = -u := by
  have hg := (hasGradientAt_log_ouSmoothedPDF P zero_lt_one u).gradient
  rw [hg]
  have hpt : ∀ x,
      ouKernelPDF 1 u x • (-((1 : ℝ) ^ 2)⁻¹ • (u - √(1 - (1 : ℝ) ^ 2) • x)) =
        ouKernelPDF 1 u x • (-u) := fun x ↦ by simp
  have hnum :
      (∫ x, ouKernelPDF 1 u x • (-((1 : ℝ) ^ 2)⁻¹ • (u - √(1 - (1 : ℝ) ^ 2) • x)) ∂P) =
        ouSmoothedPDF P 1 u • (-u) := by
    simp_rw [hpt, integral_smul_const, ← ouSmoothedPDF_def]
  rw [hnum, smul_smul, inv_mul_cancel₀ (ouSmoothedPDF_pos P zero_lt_one u).ne', one_smul]

end TweedieFormula

section TweedieReverseKernel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Tweedie score identity in terms of the reverse Markov kernel `ouReverseKernel P σ u` for
`0 < σ ≤ 1` and any finite nonzero Borel measure `P`:
`∇ (fun y ↦ log (ouSmoothedPDF P σ y)) u =
-(σ ^ 2)⁻¹ • u + (√(1 - σ ^ 2) / σ ^ 2) • ∫ x, x ∂(ouReverseKernel P σ u)`. -/
theorem gradient_log_ouSmoothedPDF_eq_ouReverseKernel (P : Measure E) [IsFiniteMeasure P]
    [NeZero P] {σ : ℝ} (hσ₀ : 0 < σ) (hσ₁ : σ ≤ 1) (u : E) :
    ∇ (fun y ↦ Real.log (ouSmoothedPDF P σ y)) u =
      -(σ ^ 2)⁻¹ • u + (√(1 - σ ^ 2) / σ ^ 2) • ∫ x, x ∂(ouReverseKernel P σ u) := by
  rcases hσ₁.eq_or_lt with rfl | hlt
  · simp
  · have hg := (hasGradientAt_log_ouSmoothedPDF P hσ₀ u).gradient
    have hs : 0 < (1 - σ ^ 2) / σ ^ 2 := div_pos (by nlinarith) (sq_pos_of_pos hσ₀)
    have hprob : IsProbabilityMeasure (ouReverseKernel P σ u) := by
      rw [ouReverseKernel_apply_of_mem_Ioc P hσ₀ hlt.le u]
      exact isProbabilityMeasure_expQuadLinearTilt P _ hs
    have hint : Integrable (fun x : E ↦ x) (ouReverseKernel P σ u) :=
      integrable_id_ouReverseKernel P hσ₀ hlt u
    have hrew : (ouSmoothedPDF P σ u)⁻¹ •
        ∫ x, ouKernelPDF σ u x • (-(σ ^ 2)⁻¹ • (u - √(1 - σ ^ 2) • x)) ∂P =
        ∫ x, (-(σ ^ 2)⁻¹ • u + (√(1 - σ ^ 2) / σ ^ 2) • x) ∂(ouReverseKernel P σ u) := by
      rw [← integral_ouReverseKernel_eq_div P hσ₀ hlt.le u]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only
      rw [smul_sub, smul_smul, sub_eq_add_neg, ← neg_smul]
      congr 2
      ring
    have hconst_int : Integrable (fun _ : E ↦ -(σ ^ 2)⁻¹ • u) (ouReverseKernel P σ u) :=
      integrable_const _
    have hlin_int : Integrable (fun x : E ↦ (√(1 - σ ^ 2) / σ ^ 2) • x)
        (ouReverseKernel P σ u) := hint.smul _
    rw [hg, hrew, integral_add hconst_int hlin_int, integral_const, integral_smul,
      probReal_univ, one_smul]

/-- Almost-everywhere Tweedie score formula in terms of Mathlib's `condDistrib` under
`ouLaw P σ` for `0 < σ ≤ 1` and any probability measure `P`. -/
theorem gradient_log_ouSmoothedPDF_eq_condDistrib (P : Measure E) [IsProbabilityMeasure P]
    {σ : ℝ} (hσ₀ : 0 < σ) (hσ₁ : σ ≤ 1) :
    (fun u ↦ ∇ (fun y ↦ Real.log (ouSmoothedPDF P σ y)) u) =ᵐ[ouLaw P σ]
      fun u ↦ -(σ ^ 2)⁻¹ • u +
        (√(1 - σ ^ 2) / σ ^ 2) •
          ∫ x, x ∂(condDistrib Prod.fst (ouPerturb σ) (P.prod (stdGaussian E)) u) := by
  filter_upwards [condDistrib_fst_ouPerturb_ae_eq P hσ₀.le hσ₁] with u hu
  rw [hu, gradient_log_ouSmoothedPDF_eq_ouReverseKernel P hσ₀ hσ₁ u]

section GaussianAndCauchyWitnesses

/-- Fixed-point invariance of `stdGaussian E` under forward OU smoothing for `0 ≤ σ ≤ 1`. -/
theorem ouLaw_stdGaussian {σ : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1) :
    ouLaw (stdGaussian E) σ = stdGaussian E := by
  let T : E × E →L[ℝ] E :=
    √(1 - σ ^ 2) • ContinuousLinearMap.fst ℝ E E + σ • ContinuousLinearMap.snd ℝ E E
  have hT_fun : (T : E × E → E) = ouPerturb σ := by
    ext ⟨x, z⟩
    simp [T, ouPerturb_def]
  have h1s : 0 ≤ 1 - σ ^ 2 := by nlinarith
  have hsq : √(1 - σ ^ 2) ^ 2 + σ ^ 2 = 1 := by
    rw [sq_sqrt h1s]
    ring
  refine Measure.ext_of_charFunDual (funext fun L ↦ ?_)
  rw [ouLaw_def, ← hT_fun, charFunDual_map, charFunDual_prod]
  have hL1 : (L.comp T).comp (.inl ℝ E E) = √(1 - σ ^ 2) • L := by
    ext x
    simp [T]
  have hL2 : (L.comp T).comp (.inr ℝ E E) = σ • L := by
    ext z
    simp [T]
  rw [hL1, hL2, charFunDual_stdGaussian, charFunDual_stdGaussian, charFunDual_stdGaussian,
    ← Complex.exp_add]
  congr 1
  simp only [norm_smul, Real.norm_of_nonneg (sqrt_nonneg _), Real.norm_of_nonneg hσ₀]
  norm_cast
  linear_combination -(‖L‖ ^ 2 / 2) * hsq

/-- Closed-form smoothed density of `stdGaussian E` for `0 < σ ≤ 1`. -/
@[simp]
theorem ouSmoothedPDF_stdGaussian {σ : ℝ} (hσ₀ : 0 < σ) (hσ₁ : σ ≤ 1) (u : E) :
    ouSmoothedPDF (stdGaussian E) σ u =
      (2 * π) ^ (-(Module.finrank ℝ E : ℝ) / 2) * exp (-‖u‖ ^ 2 / 2) := by
  let g : E → ℝ := fun y ↦ (2 * π) ^ (-(Module.finrank ℝ E : ℝ) / 2) * exp (-‖y‖ ^ 2 / 2)
  have hmeas : volume.withDensity (fun y ↦ ENNReal.ofReal (ouSmoothedPDF (stdGaussian E) σ y)) =
      volume.withDensity (fun y ↦ ENNReal.ofReal (g y)) := by
    calc volume.withDensity (fun y ↦ ENNReal.ofReal (ouSmoothedPDF (stdGaussian E) σ y))
        = ouLaw (stdGaussian E) σ := (ouLaw_eq_withDensity (stdGaussian E) hσ₀).symm
      _ = stdGaussian E := ouLaw_stdGaussian hσ₀.le hσ₁
      _ = volume.withDensity (fun y ↦ ENNReal.ofReal (g y)) :=
          TauCeti.Probability.stdGaussian_eq_withDensity_norm E
  have hcont_g : Continuous g := by unfold g; fun_prop
  have heq := MeasureTheory.continuous_eq_of_withDensity_ofReal_eq
    (continuous_ouSmoothedPDF (stdGaussian E) σ) hcont_g
    (ouSmoothedPDF_nonneg (stdGaussian E) σ) (fun y ↦ by positivity) hmeas
  exact congrFun heq u

/-- Score of `ouSmoothedPDF (stdGaussian E) σ` equals `-u` for all `0 < σ ≤ 1` and `u : E`. -/
theorem gradient_log_ouSmoothedPDF_stdGaussian {σ : ℝ} (hσ₀ : 0 < σ) (hσ₁ : σ ≤ 1) (u : E) :
    ∇ (fun y ↦ Real.log (ouSmoothedPDF (stdGaussian E) σ y)) u = -u := by
  let c : ℝ := Real.log ((2 * π) ^ (-(Module.finrank ℝ E : ℝ) / 2))
  have hfun : (fun y ↦ Real.log (ouSmoothedPDF (stdGaussian E) σ y)) =
      fun y ↦ (-1 : ℝ) / 2 * ‖y‖ ^ 2 + c := by
    ext y
    rw [ouSmoothedPDF_stdGaussian hσ₀ hσ₁ y, Real.log_mul (by positivity) (exp_pos _).ne',
      Real.log_exp]
    simp only [c]
    ring
  rw [hfun, TauCeti.gradient_mul_norm_sq_add (-1) c u, neg_one_smul]

/-- Posterior mean under `ouReverseKernel (stdGaussian E) σ u` equals `√(1 - σ ^ 2) • u` for all
`0 < σ ≤ 1`. -/
theorem integral_id_ouReverseKernel_stdGaussian {σ : ℝ} (hσ₀ : 0 < σ) (hσ₁ : σ ≤ 1) (u : E) :
    ∫ x, x ∂(ouReverseKernel (stdGaussian E) σ u) = √(1 - σ ^ 2) • u := by
  rcases hσ₁.eq_or_lt with rfl | hlt
  · simp
  · have hscore := gradient_log_ouSmoothedPDF_stdGaussian hσ₀ hlt.le u
    rw [gradient_log_ouSmoothedPDF_eq_ouReverseKernel (stdGaussian E) hσ₀ hlt.le u] at hscore
    have hsqrt_pos : 0 < √(1 - σ ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
    have hcoeff_ne : √(1 - σ ^ 2) / σ ^ 2 ≠ 0 := by positivity
    have hsub_coeff : ((1 - σ ^ 2) / σ ^ 2) = (-1 : ℝ) + (σ ^ 2)⁻¹ := by
      field_simp [hσ₀.ne']
      ring
    have hid1 : ((1 - σ ^ 2) / σ ^ 2) • u =
        (√(1 - σ ^ 2) / σ ^ 2) • ∫ x, x ∂(ouReverseKernel (stdGaussian E) σ u) := by
      calc ((1 - σ ^ 2) / σ ^ 2) • u
          = (-1 : ℝ) • u + (σ ^ 2)⁻¹ • u := by rw [hsub_coeff, add_smul]
        _ = -u + (σ ^ 2)⁻¹ • u := by rw [neg_one_smul]
        _ = (-(σ ^ 2)⁻¹ • u +
              (√(1 - σ ^ 2) / σ ^ 2) • ∫ x, x ∂(ouReverseKernel (stdGaussian E) σ u)) +
            (σ ^ 2)⁻¹ • u := by rw [hscore]
        _ = (√(1 - σ ^ 2) / σ ^ 2) • ∫ x, x ∂(ouReverseKernel (stdGaussian E) σ u) := by
            rw [neg_smul, neg_add_cancel_comm]
    have hsq : √(1 - σ ^ 2) * √(1 - σ ^ 2) = 1 - σ ^ 2 := Real.mul_self_sqrt (by nlinarith)
    have hnum : (√(1 - σ ^ 2) / σ ^ 2)⁻¹ * ((1 - σ ^ 2) / σ ^ 2) = √(1 - σ ^ 2) := by
      have hdiv : (σ ^ 2 * (√(1 - σ ^ 2) * √(1 - σ ^ 2))) / (√(1 - σ ^ 2) * σ ^ 2) =
          √(1 - σ ^ 2) := by
        field_simp [hσ₀.ne', hsqrt_pos.ne']
      rw [inv_div]
      calc (σ ^ 2 / √(1 - σ ^ 2)) * ((1 - σ ^ 2) / σ ^ 2)
          = (σ ^ 2 * (1 - σ ^ 2)) / (√(1 - σ ^ 2) * σ ^ 2) := by ring
        _ = (σ ^ 2 * (√(1 - σ ^ 2) * √(1 - σ ^ 2))) / (√(1 - σ ^ 2) * σ ^ 2) := by
            congr 2
            exact hsq.symm
        _ = √(1 - σ ^ 2) := hdiv
    have hslhs : (√(1 - σ ^ 2) / σ ^ 2)⁻¹ • (((1 - σ ^ 2) / σ ^ 2) • u) =
        √(1 - σ ^ 2) • u := by
      rw [smul_smul, hnum]
    have hsrhs : (√(1 - σ ^ 2) / σ ^ 2)⁻¹ •
        ((√(1 - σ ^ 2) / σ ^ 2) • ∫ x, x ∂(ouReverseKernel (stdGaussian E) σ u)) =
        ∫ x, x ∂(ouReverseKernel (stdGaussian E) σ u) := by
      rw [smul_smul, inv_mul_cancel₀ hcoeff_ne, one_smul]
    calc ∫ x, x ∂(ouReverseKernel (stdGaussian E) σ u)
        = (√(1 - σ ^ 2) / σ ^ 2)⁻¹ •
            ((√(1 - σ ^ 2) / σ ^ 2) • ∫ x, x ∂(ouReverseKernel (stdGaussian E) σ u)) :=
          hsrhs.symm
      _ = (√(1 - σ ^ 2) / σ ^ 2)⁻¹ • (((1 - σ ^ 2) / σ ^ 2) • u) := by rw [← hid1]
      _ = √(1 - σ ^ 2) • u := hslhs

end GaussianAndCauchyWitnesses

section CauchySharpness

/-- Every exponential-quadratic-linear tilt `expQuadLinearTilt (cauchyMeasure x₀ γ) v s` with
`s > 0` admits a finite first moment, even though `cauchyMeasure x₀ γ` (`γ ≠ 0`) does not. -/
theorem integrable_id_expQuadLinearTilt_cauchy (x₀ : ℝ) (γ : ℝ≥0) (v : ℝ) {s : ℝ} (hs : 0 < s) :
    Integrable (fun x : ℝ ↦ x) (expQuadLinearTilt (cauchyMeasure x₀ γ) v s) :=
  integrable_id_expQuadLinearTilt (cauchyMeasure x₀ γ) v hs

/-- At `(v, s) = (0, 0)`, tilting a nondegenerate `cauchyMeasure x₀ γ` (`γ ≠ 0`) does not yield
an integrable identity function, demonstrating the sharpness of `s > 0`. -/
theorem not_integrable_id_expQuadLinearTilt_cauchy_zero (x₀ : ℝ) {γ : ℝ≥0} (hγ : γ ≠ 0) :
    ¬ Integrable (fun x : ℝ ↦ x) (expQuadLinearTilt (cauchyMeasure x₀ γ) 0 0) := by
  rw [expQuadLinearTilt_zero_zero]
  exact TauCeti.Probability.not_integrable_id_cauchyMeasure x₀ hγ

end CauchySharpness

end TweedieReverseKernel

end PaperLib.ProbabilityTheory
