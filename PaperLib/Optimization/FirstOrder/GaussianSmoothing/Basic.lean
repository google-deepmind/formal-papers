/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Isotropic Gaussian Smoothing, Pathwise and Scale Calculus, and Stein Score-Kernel Differentiation

On a finite-dimensional real inner product space `E`, averaging a function `h : E → ℝ` over the
standard Gaussian probability measure `ProbabilityTheory.stdGaussian E` produces the isotropic
Gaussian-smoothed surrogate `gaussianSmooth σ h μ = ∫ ε, h (μ + σ • ε) ∂stdGaussian E`, with
companion smoothed vector field `gaussianSmoothGrad σ g μ = ∫ ε, g (μ + σ • ε) ∂stdGaussian E`.

This module develops the measure and Lebesgue-density bridges to
`ProbabilityTheory.multivariateGaussian`, univariate and Euclidean norm moments of standard
Gaussian laws, preservation of global Lipschitz continuity, convexity, and `L`-Lipschitz gradients
(`TauCeti.HasLipschitzGrad`), pathwise Fréchet and scale differentiation under bounded gradients
(proving Borel measurability of any Fréchet gradient field automatically), Stein score-kernel
differentiation on `EuclideanSpace ℝ ι` without differentiability of `h`, the dimension-free
`√2 / (√π * σ)` score-kernel tail bound outside any Euclidean ball, and closed-form quadratic
witnesses.

## Main declarations

* `PaperLib.Optimization.gaussianSmooth`, `PaperLib.Optimization.gaussianSmoothGrad`: isotropic
  Gaussian smoothing of scalar objectives and vector fields on `E`, with zero-scale recovery
  (`PaperLib.Optimization.gaussianSmooth_zero`, `PaperLib.Optimization.gaussianSmoothGrad_zero`),
  constant evaluation (`PaperLib.Optimization.gaussianSmooth_const`,
  `PaperLib.Optimization.gaussianSmoothGrad_const`), order/positivity/norm bounds
  (`PaperLib.Optimization.gaussianSmooth_le_of_forall_le`,
  `PaperLib.Optimization.le_gaussianSmooth_of_forall_ge`,
  `PaperLib.Optimization.gaussianSmooth_pos_of_forall_pos`,
  `PaperLib.Optimization.abs_gaussianSmooth_le`,
  `PaperLib.Optimization.norm_gaussianSmoothGrad_le`), and integrability criteria
  (`PaperLib.Optimization.integrable_comp_add_smul_stdGaussian`,
  `PaperLib.Optimization.integrable_comp_add_smul_stdGaussian_of_measurable`,
  `PaperLib.Optimization.integrable_comp_add_smul_stdGaussian_of_lipschitz`).
* `PaperLib.Optimization.map_add_smul_stdGaussian_eq_multivariateGaussian`,
  `PaperLib.Optimization.gaussianSmooth_eq_integral_multivariateGaussian`,
  `PaperLib.Optimization.gaussianSmoothGrad_eq_integral_multivariateGaussian`,
  `PaperLib.Optimization.map_add_smul_stdGaussian_eq_withDensity_norm`,
  `PaperLib.Optimization.map_add_smul_stdGaussian_eq_withDensity`,
  `PaperLib.Optimization.gaussianSmooth_eq_integral_volume`,
  `PaperLib.Optimization.gaussianSmoothGrad_eq_integral_volume`: equivalence with
  `ProbabilityTheory.multivariateGaussian μ ((σ ^ 2) • 1)` and explicit Lebesgue density
  representations for `0 < σ`.
* `PaperLib.Optimization.integral_abs_gaussianReal_zero_one`,
  `PaperLib.Optimization.integral_abs_gaussianReal_zero_one_eq_div`,
  `PaperLib.Optimization.integrable_norm_stdGaussian`,
  `PaperLib.Optimization.integrable_norm_sq_stdGaussian`,
  `PaperLib.Optimization.integral_norm_sq_stdGaussian`,
  `PaperLib.Optimization.integral_norm_stdGaussian_le_sqrt_finrank`,
  `PaperLib.Optimization.integral_norm_stdGaussian_le_sqrt_two_mul_finrank`: univariate absolute
  Gaussian moment and Euclidean norm moments under `stdGaussian E`.
* `PaperLib.Optimization.abs_gaussianSmooth_sub_le_of_lipschitz`,
  `PaperLib.Optimization.abs_gaussianSmooth_sub_scale_le_of_lipschitz`,
  `PaperLib.Optimization.convexOn_gaussianSmooth`,
  `PaperLib.Optimization.measurable_grad_of_hasFDerivAt`,
  `PaperLib.Optimization.hasFDerivAt_gaussianSmooth_of_bounded_grad`,
  `PaperLib.Optimization.hasDerivAt_gaussianSmooth_scale`,
  `PaperLib.Optimization.hasLipschitzGrad_gaussianSmooth`: location and scale Lipschitz bounds,
  convexity preservation, automatic gradient measurability, pathwise and scale differentiation,
  and preservation of `HasLipschitzGrad`.
* `PaperLib.Optimization.hasFDerivAt_gaussianSmooth_stein`,
  `PaperLib.Optimization.hasDerivAt_gaussianSmooth_single_stein`,
  `PaperLib.Optimization.gaussianSmoothGrad_eq_stein_integral`,
  `PaperLib.Optimization.gaussianSmoothGrad_apply_eq_stein_integral`,
  `PaperLib.Optimization.abs_stein_integral_compl_ball_le`: Stein score-kernel Fréchet and
  coordinate derivatives without differentiability of `h`, identity with `gaussianSmoothGrad`,
  and ball-complement tail bound.
* `PaperLib.Optimization.gaussianSmoothGrad_id`,
  `PaperLib.Optimization.gaussianSmooth_half_norm_sq`,
  `PaperLib.Optimization.lt_gaussianSmooth_half_norm_sq`: closed-form quadratic evaluation and
  positive-scale strict smoothing bias witness.

## References

* Chen Xu, *Progressive Power Homotopy for Non-convex Optimization*, arXiv:2601.15915 (2026)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Module ProbabilityTheory Set Topology
open TauCeti (HasLipschitzGrad)
open scoped ENNReal NNReal RealInnerProductSpace

namespace PaperLib.Optimization

/-! ### Univariate and Euclidean Gaussian moments -/

section UnivariateMoments

/-- Expected absolute value of a standard normal variable `N(0, 1)`:
`∫ z, |z| ∂(gaussianReal 0 1) = √(2 / π)`. -/
theorem integral_abs_gaussianReal_zero_one :
    ∫ z, |z| ∂(gaussianReal 0 1) = Real.sqrt (2 / Real.pi) := by
  simpa using TauCeti.Probability.integral_abs_gaussianReal 1

/-- Ratio-of-square-roots form of the standard normal absolute first moment:
`∫ z, |z| ∂(gaussianReal 0 1) = √2 / √π`. -/
theorem integral_abs_gaussianReal_zero_one_eq_div :
    ∫ z, |z| ∂(gaussianReal 0 1) = Real.sqrt 2 / Real.sqrt Real.pi := by
  rw [integral_abs_gaussianReal_zero_one, Real.sqrt_div zero_le_two]

private lemma sqrt_nat_le_sqrt_two_mul (n : ℕ) :
    Real.sqrt n ≤ Real.sqrt 2 * (n : ℝ) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn
    have hsq : Real.sqrt n ≤ (n : ℝ) := by
      calc Real.sqrt n ≤ Real.sqrt ((n : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
        _ = (n : ℝ) := Real.sqrt_sq (by positivity)
    have h12 : (1 : ℝ) ≤ Real.sqrt 2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt one_le_two
    nlinarith
end UnivariateMoments

section NormMoments

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The Euclidean norm `ε ↦ ‖ε‖` is integrable under `ProbabilityTheory.stdGaussian E`. -/
theorem integrable_norm_stdGaussian :
    Integrable (fun ε : E ↦ ‖ε‖) (stdGaussian E) :=
  (IsGaussian.integrable_id (μ := stdGaussian E)).norm

/-- The squared Euclidean norm `ε ↦ ‖ε‖ ^ 2` is integrable under
`ProbabilityTheory.stdGaussian E`. -/
theorem integrable_norm_sq_stdGaussian :
    Integrable (fun ε : E ↦ ‖ε‖ ^ 2) (stdGaussian E) := by
  have hmem : MemLp (id : E → E) 2 (stdGaussian E) := IsGaussian.memLp_two_id
  simpa using hmem.integrable_norm_pow two_ne_zero

/-- The expected squared Euclidean norm under `stdGaussian E` equals `Module.finrank ℝ E`. -/
theorem integral_norm_sq_stdGaussian :
    ∫ ε : E, ‖ε‖ ^ 2 ∂(stdGaussian E) = (finrank ℝ E : ℝ) := by
  let e : EuclideanSpace ℝ (Fin (finrank ℝ E)) ≃ₗᵢ[ℝ] E := (stdOrthonormalBasis ℝ E).repr.symm
  let μG : Measure (Fin (finrank ℝ E) → ℝ) := Measure.pi fun _ ↦ gaussianReal 0 1
  have htoLp_meas : Measurable (WithLp.toLp 2 : (Fin (finrank ℝ E) → ℝ) →
      EuclideanSpace ℝ (Fin (finrank ℝ E))) := (MeasurableEquiv.toLp 2 _).measurable
  have hmap : stdGaussian E = μG.map (e ∘ WithLp.toLp 2) := by
    rw [← stdGaussian_map e, ← map_pi_eq_stdGaussian,
      Measure.map_map e.continuous.measurable htoLp_meas]
  rw [hmap, integral_map (e.continuous.measurable.comp htoLp_meas).aemeasurable (by fun_prop)]
  have hnorm : (fun x : Fin (finrank ℝ E) → ℝ ↦ ‖(e ∘ WithLp.toLp 2) x‖ ^ 2) =
      fun x ↦ ∑ i, (x i) ^ 2 := by
    ext x; simp [Function.comp_apply, EuclideanSpace.real_norm_sq_eq]
  rw [hnorm, integral_finsetSum]
  · have hcoord : ∀ i : Fin (finrank ℝ E), ∫ x, (x i) ^ 2 ∂μG = 1 := fun i ↦ by
      have hmp := measurePreserving_eval (fun _ : Fin (finrank ℝ E) ↦ gaussianReal 0 1) i
      have hsq_meas : AEStronglyMeasurable (fun z : ℝ ↦ z ^ 2) (gaussianReal 0 1) :=
        (continuous_pow 2).aestronglyMeasurable
      calc ∫ x, (x i) ^ 2 ∂μG
          = ∫ z : ℝ, z ^ 2 ∂(μG.map (Function.eval i)) :=
            (integral_map hmp.measurable.aemeasurable (hmp.map_eq.symm ▸ hsq_meas)).symm
        _ = ∫ z : ℝ, z ^ 2 ∂(gaussianReal 0 1) := by rw [hmp.map_eq]
        _ = 1 := by simpa using TauCeti.Probability.integral_sq_gaussianReal 0 1
    simp [hcoord]
  · intro i _
    have hmp := measurePreserving_eval (fun _ : Fin (finrank ℝ E) ↦ gaussianReal 0 1) i
    have hmem : MemLp (id : ℝ → ℝ) 2 (gaussianReal 0 1) := IsGaussian.memLp_two_id
    exact hmp.integrable_comp_of_integrable (by simpa using hmem.integrable_norm_pow two_ne_zero)

/-- Jensen / Cauchy--Schwarz upper bound on the expected Euclidean norm under `stdGaussian E`:
`∫ ε, ‖ε‖ ∂(stdGaussian E) ≤ √(Module.finrank ℝ E)`. -/
theorem integral_norm_stdGaussian_le_sqrt_finrank :
    ∫ ε : E, ‖ε‖ ∂(stdGaussian E) ≤ Real.sqrt (finrank ℝ E) := by
  set m := ∫ ε : E, ‖ε‖ ∂(stdGaussian E)
  have hm_nn : 0 ≤ m := integral_nonneg fun ε ↦ norm_nonneg ε
  have hint1 : Integrable (fun ε : E ↦ 2 * m * ‖ε‖) (stdGaussian E) :=
    integrable_norm_stdGaussian.const_mul (2 * m)
  have hint_sub : Integrable (fun ε : E ↦ ‖ε‖ ^ 2 - 2 * m * ‖ε‖) (stdGaussian E) :=
    integrable_norm_sq_stdGaussian.sub hint1
  have hvar_nn : 0 ≤ ∫ ε : E, (‖ε‖ - m) ^ 2 ∂(stdGaussian E) :=
    integral_nonneg fun ε ↦ sq_nonneg _
  have hexp : (fun ε : E ↦ (‖ε‖ - m) ^ 2) = fun ε : E ↦ (‖ε‖ ^ 2 - 2 * m * ‖ε‖) + m ^ 2 := by
    ext ε; ring
  rw [hexp, integral_add hint_sub (integrable_const (m ^ 2)),
    integral_sub integrable_norm_sq_stdGaussian hint1, integral_const_mul,
    integral_norm_sq_stdGaussian, integral_const, probReal_univ, one_smul] at hvar_nn
  have hsq : m ^ 2 ≤ (finrank ℝ E : ℝ) := by nlinarith
  calc m = Real.sqrt (m ^ 2) := (Real.sqrt_sq hm_nn).symm
    _ ≤ Real.sqrt (finrank ℝ E) := Real.sqrt_le_sqrt hsq

/-- Linear-in-dimension upper bound `∫ ε, ‖ε‖ ∂(stdGaussian E) ≤ √2 * finrank ℝ E`. -/
theorem integral_norm_stdGaussian_le_sqrt_two_mul_finrank :
    ∫ ε : E, ‖ε‖ ∂(stdGaussian E) ≤ Real.sqrt 2 * (finrank ℝ E : ℝ) :=
  integral_norm_stdGaussian_le_sqrt_finrank.trans (sqrt_nat_le_sqrt_two_mul (finrank ℝ E))
end NormMoments

/-! ### Gaussian smoothing definitions, order bounds, and density representations -/

section GaussianSmoothRaw

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E]

/-- Isotropic Gaussian smoothing `S_σ h(μ) = ∫ ε, h (μ + σ • ε) ∂(stdGaussian E)`. -/
@[expose]
def gaussianSmooth (σ : ℝ) (h : E → ℝ) (μ : E) : ℝ :=
  ∫ ε, h (μ + σ • ε) ∂(stdGaussian E)

/-- Gaussian-smoothed vector field `S_σ^vec g(μ) = ∫ ε, g (μ + σ • ε) ∂(stdGaussian E)`. -/
@[expose]
def gaussianSmoothGrad (σ : ℝ) (g : E → E) (μ : E) : E :=
  ∫ ε, g (μ + σ • ε) ∂(stdGaussian E)

/-- Defining formula for `PaperLib.Optimization.gaussianSmooth`. -/
theorem gaussianSmooth_def (σ : ℝ) (h : E → ℝ) (μ : E) :
    gaussianSmooth σ h μ = ∫ ε, h (μ + σ • ε) ∂(stdGaussian E) := rfl

/-- Defining formula for `PaperLib.Optimization.gaussianSmoothGrad`. -/
theorem gaussianSmoothGrad_def (σ : ℝ) (g : E → E) (μ : E) :
    gaussianSmoothGrad σ g μ = ∫ ε, g (μ + σ • ε) ∂(stdGaussian E) := rfl

private lemma isProbabilityMeasure_stdGaussian_raw : IsProbabilityMeasure (stdGaussian E) := by
  rw [stdGaussian]
  infer_instance

/-- Gaussian smoothing of the zero function vanishes. -/
@[simp, grind =]
theorem gaussianSmooth_zero_fun (σ : ℝ) (μ : E) : gaussianSmooth σ 0 μ = 0 := by
  simp [gaussianSmooth_def]

/-- Gaussian smoothing of the zero vector field vanishes. -/
@[simp, grind =]
theorem gaussianSmoothGrad_zero_fun (σ : ℝ) (μ : E) : gaussianSmoothGrad σ 0 μ = 0 := by
  simp [gaussianSmoothGrad_def]

/-- Gaussian smoothing commutes with negation. -/
theorem gaussianSmooth_neg (σ : ℝ) (h : E → ℝ) (μ : E) :
    gaussianSmooth σ (-h) μ = -gaussianSmooth σ h μ := by
  simp [gaussianSmooth_def, integral_neg]

/-- Gaussian smoothing of a vector field commutes with negation. -/
theorem gaussianSmoothGrad_neg (σ : ℝ) (g : E → E) (μ : E) :
    gaussianSmoothGrad σ (-g) μ = -gaussianSmoothGrad σ g μ := by
  simp [gaussianSmoothGrad_def, integral_neg]

/-- Gaussian smoothing commutes with left scalar multiplication. -/
theorem gaussianSmooth_const_mul (σ c : ℝ) (h : E → ℝ) (μ : E) :
    gaussianSmooth σ (fun w ↦ c * h w) μ = c * gaussianSmooth σ h μ := by
  simp [gaussianSmooth_def, integral_const_mul]

/-- Gaussian smoothing commutes with right scalar multiplication. -/
theorem gaussianSmooth_mul_const (σ c : ℝ) (h : E → ℝ) (μ : E) :
    gaussianSmooth σ (fun w ↦ h w * c) μ = gaussianSmooth σ h μ * c := by
  simp [gaussianSmooth_def, integral_mul_const]

/-- Linearity of `gaussianSmooth` over addition of integrable functions. -/
theorem gaussianSmooth_add {σ : ℝ} {h₁ h₂ : E → ℝ} {μ : E}
    (h₁_int : Integrable (fun ε ↦ h₁ (μ + σ • ε)) (stdGaussian E))
    (h₂_int : Integrable (fun ε ↦ h₂ (μ + σ • ε)) (stdGaussian E)) :
    gaussianSmooth σ (fun w ↦ h₁ w + h₂ w) μ =
      gaussianSmooth σ h₁ μ + gaussianSmooth σ h₂ μ := by
  rw [gaussianSmooth_def, gaussianSmooth_def, gaussianSmooth_def, ← integral_add h₁_int h₂_int]

/-- Linearity of `gaussianSmooth` over subtraction of integrable functions. -/
theorem gaussianSmooth_sub {σ : ℝ} {h₁ h₂ : E → ℝ} {μ : E}
    (h₁_int : Integrable (fun ε ↦ h₁ (μ + σ • ε)) (stdGaussian E))
    (h₂_int : Integrable (fun ε ↦ h₂ (μ + σ • ε)) (stdGaussian E)) :
    gaussianSmooth σ (fun w ↦ h₁ w - h₂ w) μ =
      gaussianSmooth σ h₁ μ - gaussianSmooth σ h₂ μ := by
  rw [gaussianSmooth_def, gaussianSmooth_def, gaussianSmooth_def, ← integral_sub h₁_int h₂_int]

/-- Pointwise monotonicity of `gaussianSmooth`. -/
theorem gaussianSmooth_mono {σ : ℝ} {h₁ h₂ : E → ℝ} {μ : E}
    (h₁_int : Integrable (fun ε ↦ h₁ (μ + σ • ε)) (stdGaussian E))
    (h₂_int : Integrable (fun ε ↦ h₂ (μ + σ • ε)) (stdGaussian E))
    (hle : ∀ w : E, h₁ w ≤ h₂ w) :
    gaussianSmooth σ h₁ μ ≤ gaussianSmooth σ h₂ μ :=
  integral_mono h₁_int h₂_int fun ε ↦ hle (μ + σ • ε)

/-- Nonnegativity of `gaussianSmooth` for globally nonnegative objectives. -/
theorem gaussianSmooth_nonneg_of_forall_nonneg (σ : ℝ) {h : E → ℝ} (hnn : ∀ w : E, 0 ≤ h w)
    (μ : E) : 0 ≤ gaussianSmooth σ h μ :=
  integral_nonneg fun ε ↦ hnn (μ + σ • ε)

/-- Modulus inequality `|gaussianSmooth σ h μ| ≤ gaussianSmooth σ |h| μ`. -/
theorem abs_gaussianSmooth_le_gaussianSmooth_abs (σ : ℝ) (h : E → ℝ) (μ : E) :
    |gaussianSmooth σ h μ| ≤ gaussianSmooth σ (fun w ↦ |h w|) μ :=
  abs_integral_le_integral_abs

/-- Gaussian smoothing preserves global convexity on `E` whenever all shifted integrands are
integrable under `stdGaussian E`. -/
theorem convexOn_gaussianSmooth (σ : ℝ) {h : E → ℝ} (hconv : ConvexOn ℝ univ h)
    (hint : ∀ μ : E, Integrable (fun ε ↦ h (μ + σ • ε)) (stdGaussian E)) :
    ConvexOn ℝ univ (gaussianSmooth σ h) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hpt : ∀ ε : E, h ((a • x + b • y) + σ • ε) ≤
      a * h (x + σ • ε) + b * h (y + σ • ε) := fun ε ↦ by
    have hcomb : (a • x + b • y) + σ • ε = a • (x + σ • ε) + b • (y + σ • ε) := by
      have hsmul : a • (σ • ε) + b • (σ • ε) = σ • ε := by rw [← add_smul, hab, one_smul]
      calc (a • x + b • y) + σ • ε
          = (a • x + b • y) + (a • (σ • ε) + b • (σ • ε)) := by rw [hsmul]
        _ = a • (x + σ • ε) + b • (y + σ • ε) := by rw [smul_add, smul_add]; abel
    rw [hcomb]
    exact hconv.2 (mem_univ _) (mem_univ _) ha hb hab
  simp only [gaussianSmooth_def, smul_eq_mul]
  calc ∫ ε, h ((a • x + b • y) + σ • ε) ∂(stdGaussian E)
      ≤ ∫ ε, (a * h (x + σ • ε) + b * h (y + σ • ε)) ∂(stdGaussian E) :=
        integral_mono (hint _) (((hint x).const_mul a).add ((hint y).const_mul b)) hpt
    _ = a * gaussianSmooth σ h x + b * gaussianSmooth σ h y := by
        rw [integral_add ((hint x).const_mul a) ((hint y).const_mul b),
          integral_const_mul, integral_const_mul, gaussianSmooth_def, gaussianSmooth_def]

/-- Gaussian smoothing at scale `0` recovers `h` pointwise. -/
@[simp, grind =]
theorem gaussianSmooth_zero (h : E → ℝ) (μ : E) : gaussianSmooth 0 h μ = h μ := by
  have := isProbabilityMeasure_stdGaussian_raw (E := E)
  simp [gaussianSmooth_def]

/-- Gaussian smoothing of a vector field at scale `0` recovers `g` pointwise. -/
@[simp, grind =]
theorem gaussianSmoothGrad_zero (g : E → E) (μ : E) : gaussianSmoothGrad 0 g μ = g μ := by
  have := isProbabilityMeasure_stdGaussian_raw (E := E)
  simp [gaussianSmoothGrad_def]

/-- Gaussian smoothing of a constant function returns that constant. -/
@[simp]
theorem gaussianSmooth_const (σ c : ℝ) (μ : E) : gaussianSmooth σ (fun _ ↦ c) μ = c := by
  have := isProbabilityMeasure_stdGaussian_raw (E := E)
  simp [gaussianSmooth_def]

/-- Gaussian smoothing of a constant vector field returns that constant vector. -/
@[simp]
theorem gaussianSmoothGrad_const (σ : ℝ) (v μ : E) : gaussianSmoothGrad σ (fun _ ↦ v) μ = v := by
  have := isProbabilityMeasure_stdGaussian_raw (E := E)
  simp [gaussianSmoothGrad_def]

/-- Upper bound on `gaussianSmooth` from a global upper bound on `h`. -/
theorem gaussianSmooth_le_of_forall_le {σ c : ℝ} {h : E → ℝ} {μ : E}
    (hint : Integrable (fun ε ↦ h (μ + σ • ε)) (stdGaussian E))
    (hle : ∀ w : E, h w ≤ c) :
    gaussianSmooth σ h μ ≤ c := by
  have := isProbabilityMeasure_stdGaussian_raw (E := E)
  simpa only [gaussianSmooth_const] using gaussianSmooth_mono hint (integrable_const c) hle

/-- Lower bound on `gaussianSmooth` from a global lower bound on `h`. -/
theorem le_gaussianSmooth_of_forall_ge {σ c : ℝ} {h : E → ℝ} {μ : E}
    (hint : Integrable (fun ε ↦ h (μ + σ • ε)) (stdGaussian E))
    (hge : ∀ w : E, c ≤ h w) :
    c ≤ gaussianSmooth σ h μ := by
  have := isProbabilityMeasure_stdGaussian_raw (E := E)
  simpa only [gaussianSmooth_const] using gaussianSmooth_mono (integrable_const c) hint hge

/-- Strict positivity of `gaussianSmooth` for integrable strictly positive objectives. -/
theorem gaussianSmooth_pos_of_forall_pos {σ : ℝ} {h : E → ℝ} {μ : E}
    (hint : Integrable (fun ε ↦ h (μ + σ • ε)) (stdGaussian E))
    (hpos : ∀ w : E, 0 < h w) :
    0 < gaussianSmooth σ h μ := by
  have := isProbabilityMeasure_stdGaussian_raw (E := E)
  rw [gaussianSmooth_def, integral_pos_iff_support_of_nonneg (fun ε ↦ (hpos _).le) hint]
  have hsupp : Function.support (fun ε : E ↦ h (μ + σ • ε)) = univ :=
    eq_univ_of_forall fun ε ↦ (hpos _).ne'
  rw [hsupp, measure_univ]
  exact zero_lt_one

/-- Uniform bound `|gaussianSmooth σ h μ| ≤ B` whenever `∀ w, |h w| ≤ B`. -/
theorem abs_gaussianSmooth_le {σ B : ℝ} {h : E → ℝ} (hB : ∀ w : E, |h w| ≤ B) (μ : E) :
    |gaussianSmooth σ h μ| ≤ B := by
  have hB_nn : 0 ≤ B := (abs_nonneg (h 0)).trans (hB 0)
  by_cases hint : Integrable (fun ε ↦ h (μ + σ • ε)) (stdGaussian E)
  · exact (abs_gaussianSmooth_le_gaussianSmooth_abs σ h μ).trans
      (gaussianSmooth_le_of_forall_le hint.norm hB)
  · rw [gaussianSmooth_def, integral_undef hint, abs_zero]; exact hB_nn

/-- Uniform norm bound `‖gaussianSmoothGrad σ g μ‖ ≤ B` whenever `∀ w, ‖g w‖ ≤ B`. -/
theorem norm_gaussianSmoothGrad_le {σ B : ℝ} {g : E → E} (hB : ∀ w : E, ‖g w‖ ≤ B) (μ : E) :
    ‖gaussianSmoothGrad σ g μ‖ ≤ B := by
  have := isProbabilityMeasure_stdGaussian_raw (E := E)
  have hB_nn : 0 ≤ B := (norm_nonneg (g 0)).trans (hB 0)
  by_cases hint : Integrable (fun ε ↦ g (μ + σ • ε)) (stdGaussian E)
  · calc ‖gaussianSmoothGrad σ g μ‖
        ≤ ∫ ε, ‖g (μ + σ • ε)‖ ∂(stdGaussian E) := norm_integral_le_integral_norm _
      _ ≤ B := by
          simpa using integral_mono hint.norm (integrable_const B) fun ε ↦ hB (μ + σ • ε)
  · rw [gaussianSmoothGrad_def, integral_undef hint, norm_zero]; exact hB_nn
end GaussianSmoothRaw

section GaussianSmoothDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma stdGaussian_absolutelyContinuous_volume :
    stdGaussian E ≪ (volume : Measure E) := by
  rw [TauCeti.Probability.stdGaussian_eq_withDensity_norm E]
  exact withDensity_absolutelyContinuous _ _

private lemma quasiMeasurePreserving_add_smul_stdGaussian_volume (μ : E) {σ : ℝ} (hσ : σ ≠ 0) :
    QuasiMeasurePreserving (fun ε : E ↦ μ + σ • ε) (stdGaussian E) volume := by
  have hsmul : QuasiMeasurePreserving (fun ε : E ↦ σ • ε) volume volume := by
    refine ⟨by fun_prop, ?_⟩
    rw [Measure.map_addHaar_smul volume hσ]
    exact Measure.smul_absolutelyContinuous
  have hadd : QuasiMeasurePreserving (fun y : E ↦ μ + y) volume volume :=
    (measurePreserving_add_left volume μ).quasiMeasurePreserving
  have hvol : QuasiMeasurePreserving (fun ε : E ↦ μ + σ • ε) volume volume :=
    QuasiMeasurePreserving.comp hadd hsmul
  exact QuasiMeasurePreserving.mono_left hvol stdGaussian_absolutelyContinuous_volume

/-- Any bounded `volume`-a.e. measurable map `φ : E → F` pulls back along `ε ↦ μ + σ • ε` to an
integrable function under `stdGaussian E`, for every `σ : ℝ` and `μ : E`. -/
theorem integrable_comp_add_smul_stdGaussian {F : Type*} [NormedAddCommGroup F]
    [SecondCountableTopology F] [MeasurableSpace F] [BorelSpace F]
    {φ : E → F} {B : ℝ} (hφ : AEMeasurable φ volume) (hB : ∀ w : E, ‖φ w‖ ≤ B)
    (σ : ℝ) (μ : E) :
    Integrable (fun ε : E ↦ φ (μ + σ • ε)) (stdGaussian E) := by
  rcases eq_or_ne σ 0 with rfl | hσ
  · simp
  · have hmeas : AEMeasurable (fun ε : E ↦ φ (μ + σ • ε)) (stdGaussian E) :=
      hφ.comp_quasiMeasurePreserving (quasiMeasurePreserving_add_smul_stdGaussian_volume μ hσ)
    exact Integrable.of_bound hmeas.aestronglyMeasurable B (ae_of_all _ fun ε ↦ hB _)

/-- Any bounded Borel-measurable map `φ : E → F` pulls back along `ε ↦ μ + σ • ε` to an integrable
function under `stdGaussian E`, for every `σ : ℝ` and `μ : E`. -/
theorem integrable_comp_add_smul_stdGaussian_of_measurable {F : Type*} [NormedAddCommGroup F]
    [SecondCountableTopology F] [MeasurableSpace F] [BorelSpace F]
    {φ : E → F} {B : ℝ} (hφ : Measurable φ) (hB : ∀ w : E, ‖φ w‖ ≤ B) (σ : ℝ) (μ : E) :
    Integrable (fun ε : E ↦ φ (μ + σ • ε)) (stdGaussian E) :=
  integrable_comp_add_smul_stdGaussian hφ.aemeasurable hB σ μ

/-- Any globally Lipschitz map `φ : E → F` pulls back along `ε ↦ μ + σ • ε` to an integrable
function under `stdGaussian E`, for every `σ : ℝ` and `μ : E`. -/
theorem integrable_comp_add_smul_stdGaussian_of_lipschitz {F : Type*} [NormedAddCommGroup F]
    {φ : E → F} {L₀ : ℝ} (hlip : ∀ w₁ w₂ : E, ‖φ w₁ - φ w₂‖ ≤ L₀ * ‖w₁ - w₂‖)
    (σ : ℝ) (μ : E) :
    Integrable (fun ε : E ↦ φ (μ + σ • ε)) (stdGaussian E) := by
  have hcont : Continuous φ := by
    have hlip' : LipschitzWith (Real.toNNReal |L₀|) φ :=
      LipschitzWith.of_dist_le_mul fun x y ↦ by
        rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (abs_nonneg L₀)]
        exact (hlip x y).trans (mul_le_mul_of_nonneg_right (le_abs_self L₀) (norm_nonneg _))
    exact hlip'.continuous
  have hdom : Integrable (fun ε : E ↦ ‖φ μ‖ + |L₀| * |σ| * ‖ε‖) (stdGaussian E) :=
    (integrable_const ‖φ μ‖).add (integrable_norm_stdGaussian.const_mul (|L₀| * |σ|))
  refine hdom.mono' (hcont.comp (by fun_prop)).aestronglyMeasurable (ae_of_all _ fun ε ↦ ?_)
  calc ‖φ (μ + σ • ε)‖
      ≤ ‖φ μ‖ + ‖φ (μ + σ • ε) - φ μ‖ := norm_le_insert' _ _
    _ ≤ ‖φ μ‖ + L₀ * ‖(μ + σ • ε) - μ‖ := add_le_add_right (hlip _ _) (‖φ μ‖)
    _ ≤ ‖φ μ‖ + |L₀| * ‖σ • ε‖ := by
        rw [add_sub_cancel_left]
        exact add_le_add_right
          (mul_le_mul_of_nonneg_right (le_abs_self L₀) (norm_nonneg (σ • ε))) (‖φ μ‖)
    _ = ‖φ μ‖ + |L₀| * |σ| * ‖ε‖ := by rw [norm_smul, Real.norm_eq_abs, mul_assoc]

/-- For `0 < σ`, pushing `stdGaussian E` forward along `ε ↦ μ + σ • ε` produces Lebesgue measure
weighted by `(√(2π) * σ) ^ (-(finrank ℝ E : ℝ)) * exp (-‖w - μ‖ ^ 2 / (2 * σ ^ 2))`. -/
theorem map_add_smul_stdGaussian_eq_withDensity_norm {σ : ℝ} (hσ : 0 < σ) (μ : E) :
    (stdGaussian E).map (fun ε : E ↦ μ + σ • ε) =
      volume.withDensity fun w : E ↦
        ENNReal.ofReal ((Real.sqrt (2 * Real.pi) * σ) ^ (-(finrank ℝ E : ℝ)) *
          Real.exp (-‖w - μ‖ ^ 2 / (2 * σ ^ 2))) := by
  set d := finrank ℝ E
  let A : E ≃L[ℝ] E := (Units.mk0 σ hσ.ne') • ContinuousLinearEquiv.refl ℝ E
  have hA_symm : ∀ y : E, A.symm y = σ⁻¹ • y := fun _ ↦ rfl
  have hdet : LinearMap.det (A : E →ₗ[ℝ] E) = σ ^ d := by
    have hcoe : (A : E →ₗ[ℝ] E) = σ • LinearMap.id := by ext x; rfl
    rw [hcoe, LinearMap.det_smul, LinearMap.det_id, mul_one]
  rw [TauCeti.Probability.stdGaussian_eq_withDensity_norm E,
    show (fun ε : E ↦ μ + σ • ε) = fun ε : E ↦ μ + A ε from rfl,
    Measure.map_affine_withDensity volume A μ]
  refine withDensity_congr_ae (ae_of_all _ fun w ↦ ?_)
  dsimp only
  have hπ : 0 < 2 * Real.pi := by positivity
  have hconst : |(LinearMap.det (A : E →ₗ[ℝ] E))⁻¹| * (2 * Real.pi) ^ (-(d : ℝ) / 2) =
      (Real.sqrt (2 * Real.pi) * σ) ^ (-(d : ℝ)) := by
    rw [hdet, abs_of_pos (inv_pos.2 (pow_pos hσ d)), ← Real.rpow_natCast σ d,
      ← Real.rpow_neg hσ.le, Real.mul_rpow (Real.sqrt_nonneg _) hσ.le,
      Real.sqrt_eq_rpow, ← Real.rpow_mul hπ.le]
    ring_nf
  have hexp : -‖A.symm (w - μ)‖ ^ 2 / 2 = -‖w - μ‖ ^ 2 / (2 * σ ^ 2) := by
    rw [hA_symm, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hσ.le), mul_pow]
    field_simp
  rw [← ENNReal.ofReal_mul (abs_nonneg _), ← mul_assoc, hconst, hexp]

/-- Explicit Lebesgue density representation of `gaussianSmooth` on `E` for `0 < σ`. -/
theorem gaussianSmooth_eq_integral_volume_norm {σ : ℝ} (hσ : 0 < σ) (h : E → ℝ) (μ : E) :
    gaussianSmooth σ h μ =
      ∫ w : E, (Real.sqrt (2 * Real.pi) * σ) ^ (-(finrank ℝ E : ℝ)) *
        Real.exp (-‖w - μ‖ ^ 2 / (2 * σ ^ 2)) * h w ∂volume := by
  let e : E ≃ₜ E := (Homeomorph.smul (Units.mk0 σ hσ.ne')).trans (Homeomorph.addLeft μ)
  have hmap : ∫ w, h w ∂((stdGaussian E).map e) = gaussianSmooth σ h μ := by
    rw [e.measurableEmbedding.integral_map]; rfl
  rw [← hmap, show (e : E → E) = fun ε : E ↦ μ + σ • ε from rfl,
    map_add_smul_stdGaussian_eq_withDensity_norm hσ μ]
  let p : E → ℝ := fun w ↦ (Real.sqrt (2 * Real.pi) * σ) ^ (-(finrank ℝ E : ℝ)) *
    Real.exp (-‖w - μ‖ ^ 2 / (2 * σ ^ 2))
  have hp_nn : ∀ w : E, 0 ≤ p w := fun w ↦ by dsimp only [p]; positivity
  have hp_meas : Measurable (fun w : E ↦ ENNReal.ofReal (p w)) := by dsimp only [p]; fun_prop
  rw [integral_withDensity_eq_integral_toReal_smul hp_meas
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
  dsimp only; rw [ENNReal.toReal_ofReal (hp_nn w), smul_eq_mul]

/-- Explicit Lebesgue density representation of `gaussianSmoothGrad` on `E` for `0 < σ`. -/
theorem gaussianSmoothGrad_eq_integral_volume_norm {σ : ℝ} (hσ : 0 < σ) (g : E → E) (μ : E) :
    gaussianSmoothGrad σ g μ =
      ∫ w : E, ((Real.sqrt (2 * Real.pi) * σ) ^ (-(finrank ℝ E : ℝ)) *
        Real.exp (-‖w - μ‖ ^ 2 / (2 * σ ^ 2))) • g w ∂volume := by
  let e : E ≃ₜ E := (Homeomorph.smul (Units.mk0 σ hσ.ne')).trans (Homeomorph.addLeft μ)
  have hmap : ∫ w, g w ∂((stdGaussian E).map e) = gaussianSmoothGrad σ g μ := by
    rw [e.measurableEmbedding.integral_map]; rfl
  rw [← hmap, show (e : E → E) = fun ε : E ↦ μ + σ • ε from rfl,
    map_add_smul_stdGaussian_eq_withDensity_norm hσ μ]
  let p : E → ℝ := fun w ↦ (Real.sqrt (2 * Real.pi) * σ) ^ (-(finrank ℝ E : ℝ)) *
    Real.exp (-‖w - μ‖ ^ 2 / (2 * σ ^ 2))
  have hp_nn : ∀ w : E, 0 ≤ p w := fun w ↦ by dsimp only [p]; positivity
  have hp_meas : Measurable (fun w : E ↦ ENNReal.ofReal (p w)) := by dsimp only [p]; fun_prop
  rw [integral_withDensity_eq_integral_toReal_smul hp_meas
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
  dsimp only; rw [ENNReal.toReal_ofReal (hp_nn w)]
end GaussianSmoothDefs

/-! ### Euclidean Lebesgue density and `multivariateGaussian` bridges -/

section EuclideanDensity

variable {ι : Type*} [Fintype ι]

/-- On `EuclideanSpace ℝ ι`, for `0 < σ`, pushing `stdGaussian` forward along `ε ↦ μ + σ • ε`
produces Lebesgue measure weighted by the isotropic Gaussian density with scale `σ`. -/
theorem map_add_smul_stdGaussian_eq_withDensity {σ : ℝ} (hσ : 0 < σ)
    (μ : EuclideanSpace ℝ ι) :
    (stdGaussian (EuclideanSpace ℝ ι)).map (fun ε ↦ μ + σ • ε) =
      volume.withDensity fun w : EuclideanSpace ℝ ι ↦
        ENNReal.ofReal ((Real.sqrt (2 * Real.pi) * σ) ^ (-(Fintype.card ι : ℝ)) *
          Real.exp (-‖w - μ‖ ^ 2 / (2 * σ ^ 2))) := by
  simpa [finrank_euclideanSpace] using map_add_smul_stdGaussian_eq_withDensity_norm hσ μ

/-- Explicit Lebesgue density representation of `gaussianSmooth` on `EuclideanSpace ℝ ι` for
`0 < σ` (valid without `[DecidableEq ι]`). -/
theorem gaussianSmooth_eq_integral_volume {σ : ℝ} (hσ : 0 < σ)
    (h : EuclideanSpace ℝ ι → ℝ) (μ : EuclideanSpace ℝ ι) :
    gaussianSmooth σ h μ =
      ∫ w : EuclideanSpace ℝ ι, (Real.sqrt (2 * Real.pi) * σ) ^ (-(Fintype.card ι : ℝ)) *
        Real.exp (-‖w - μ‖ ^ 2 / (2 * σ ^ 2)) * h w ∂volume := by
  simpa [finrank_euclideanSpace] using gaussianSmooth_eq_integral_volume_norm hσ h μ

/-- Explicit Lebesgue density representation of `gaussianSmoothGrad` on `EuclideanSpace ℝ ι` for
`0 < σ` (valid without `[DecidableEq ι]`). -/
theorem gaussianSmoothGrad_eq_integral_volume {σ : ℝ} (hσ : 0 < σ)
    (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (μ : EuclideanSpace ℝ ι) :
    gaussianSmoothGrad σ g μ =
      ∫ w : EuclideanSpace ℝ ι, ((Real.sqrt (2 * Real.pi) * σ) ^ (-(Fintype.card ι : ℝ)) *
        Real.exp (-‖w - μ‖ ^ 2 / (2 * σ ^ 2))) • g w ∂volume := by
  simpa [finrank_euclideanSpace] using gaussianSmoothGrad_eq_integral_volume_norm hσ g μ
end EuclideanDensity

section MultivariateBridge

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Pushing `stdGaussian (EuclideanSpace ℝ ι)` forward by `ε ↦ μ + σ • ε` yields
`multivariateGaussian μ ((σ ^ 2) • 1)`. -/
theorem map_add_smul_stdGaussian_eq_multivariateGaussian (μ : EuclideanSpace ℝ ι) (σ : ℝ) :
    (stdGaussian (EuclideanSpace ℝ ι)).map (fun ε ↦ μ + σ • ε) =
      multivariateGaussian μ ((σ ^ 2) • (1 : Matrix ι ι ℝ)) := by
  simpa using TauCeti.Probability.map_add_smul_multivariateGaussian
    (0 : EuclideanSpace ℝ ι) Matrix.PosSemidef.one μ σ

/-- Representation of `gaussianSmooth` on `EuclideanSpace ℝ ι` as expectation under
`multivariateGaussian μ ((σ ^ 2) • 1)`. -/
theorem gaussianSmooth_eq_integral_multivariateGaussian (σ : ℝ)
    (h : EuclideanSpace ℝ ι → ℝ) (μ : EuclideanSpace ℝ ι) :
    gaussianSmooth σ h μ =
      ∫ w, h w ∂(multivariateGaussian μ ((σ ^ 2) • (1 : Matrix ι ι ℝ))) := by
  rcases eq_or_ne σ 0 with rfl | hσ
  · simp
  · let e : EuclideanSpace ℝ ι ≃ₜ EuclideanSpace ℝ ι :=
      (Homeomorph.smul (Units.mk0 σ hσ)).trans (Homeomorph.addLeft μ)
    rw [← map_add_smul_stdGaussian_eq_multivariateGaussian μ σ,
      show (fun ε : EuclideanSpace ℝ ι ↦ μ + σ • ε) = e from rfl,
      e.measurableEmbedding.integral_map]
    rfl

/-- Representation of `gaussianSmoothGrad` on `EuclideanSpace ℝ ι` as expectation under
`multivariateGaussian μ ((σ ^ 2) • 1)`. -/
theorem gaussianSmoothGrad_eq_integral_multivariateGaussian (σ : ℝ)
    (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (μ : EuclideanSpace ℝ ι) :
    gaussianSmoothGrad σ g μ =
      ∫ w, g w ∂(multivariateGaussian μ ((σ ^ 2) • (1 : Matrix ι ι ℝ))) := by
  rcases eq_or_ne σ 0 with rfl | hσ
  · simp
  · let e : EuclideanSpace ℝ ι ≃ₜ EuclideanSpace ℝ ι :=
      (Homeomorph.smul (Units.mk0 σ hσ)).trans (Homeomorph.addLeft μ)
    rw [← map_add_smul_stdGaussian_eq_multivariateGaussian μ σ,
      show (fun ε : EuclideanSpace ℝ ι ↦ μ + σ • ε) = e from rfl,
      e.measurableEmbedding.integral_map]
    rfl
end MultivariateBridge

/-! ### Regularity preservation and pathwise / scale calculus -/

section BoundedGradHelper

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma lipschitz_of_bounded_grad {h : E → ℝ} {g : E → E} {B : ℝ}
    (hh : ∀ w : E, HasFDerivAt h (innerSL ℝ (g w)) w) (hg : ∀ w : E, ‖g w‖ ≤ B) :
    ∀ w₁ w₂ : E, |h w₁ - h w₂| ≤ B * ‖w₁ - w₂‖ := fun w₁ w₂ ↦ by
  have hd : ∀ w ∈ (univ : Set E), HasFDerivWithinAt h (innerSL ℝ (g w)) univ w :=
    fun w _ ↦ (hh w).hasFDerivWithinAt
  have hbound : ∀ w ∈ (univ : Set E), ‖innerSL ℝ (g w)‖ ≤ B := fun w _ ↦ by
    rw [innerSL_apply_norm]; exact hg w
  simpa only [Real.norm_eq_abs] using
    convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le hd hbound (mem_univ w₂) (mem_univ w₁)
end BoundedGradHelper

section Calculus

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Gaussian smoothing preserves global `L₀`-Lipschitz continuity in location `μ`. -/
theorem abs_gaussianSmooth_sub_le_of_lipschitz {L₀ : ℝ} {h : E → ℝ}
    (hlip : ∀ w₁ w₂ : E, |h w₁ - h w₂| ≤ L₀ * ‖w₁ - w₂‖) (σ : ℝ) (μ₁ μ₂ : E) :
    |gaussianSmooth σ h μ₁ - gaussianSmooth σ h μ₂| ≤ L₀ * ‖μ₁ - μ₂‖ := by
  have hlip_norm : ∀ w₁ w₂ : E, ‖h w₁ - h w₂‖ ≤ L₀ * ‖w₁ - w₂‖ := fun w₁ w₂ ↦ by
    simpa only [Real.norm_eq_abs] using hlip w₁ w₂
  have hi₁ := integrable_comp_add_smul_stdGaussian_of_lipschitz hlip_norm σ μ₁
  have hi₂ := integrable_comp_add_smul_stdGaussian_of_lipschitz hlip_norm σ μ₂
  rw [gaussianSmooth_def, gaussianSmooth_def, ← integral_sub hi₁ hi₂]
  calc |∫ ε, (h (μ₁ + σ • ε) - h (μ₂ + σ • ε)) ∂(stdGaussian E)|
      ≤ ∫ ε, |h (μ₁ + σ • ε) - h (μ₂ + σ • ε)| ∂(stdGaussian E) :=
        abs_integral_le_integral_abs
    _ ≤ ∫ _ε, L₀ * ‖μ₁ - μ₂‖ ∂(stdGaussian E) := by
        refine integral_mono (hi₁.sub hi₂).norm (integrable_const _) fun ε ↦ ?_
        simpa [add_sub_add_right_eq_sub] using hlip (μ₁ + σ • ε) (μ₂ + σ • ε)
    _ = L₀ * ‖μ₁ - μ₂‖ := by simp

/-- Scale-Lipschitzness of `gaussianSmooth`: for globally `L₀`-Lipschitz `h`,
`|gaussianSmooth σ₁ h μ - gaussianSmooth σ₂ h μ| ≤ L₀ * √(finrank ℝ E) * |σ₁ - σ₂|`. -/
theorem abs_gaussianSmooth_sub_scale_le_of_lipschitz {L₀ : ℝ} {h : E → ℝ} (hL₀ : 0 ≤ L₀)
    (hlip : ∀ w₁ w₂ : E, |h w₁ - h w₂| ≤ L₀ * ‖w₁ - w₂‖) (σ₁ σ₂ : ℝ) (μ : E) :
    |gaussianSmooth σ₁ h μ - gaussianSmooth σ₂ h μ| ≤
      L₀ * Real.sqrt (finrank ℝ E) * |σ₁ - σ₂| := by
  have hlip_norm : ∀ w₁ w₂ : E, ‖h w₁ - h w₂‖ ≤ L₀ * ‖w₁ - w₂‖ := fun w₁ w₂ ↦ by
    simpa only [Real.norm_eq_abs] using hlip w₁ w₂
  have hi₁ := integrable_comp_add_smul_stdGaussian_of_lipschitz hlip_norm σ₁ μ
  have hi₂ := integrable_comp_add_smul_stdGaussian_of_lipschitz hlip_norm σ₂ μ
  rw [gaussianSmooth_def, gaussianSmooth_def, ← integral_sub hi₁ hi₂]
  calc |∫ ε, (h (μ + σ₁ • ε) - h (μ + σ₂ • ε)) ∂(stdGaussian E)|
      ≤ ∫ ε, |h (μ + σ₁ • ε) - h (μ + σ₂ • ε)| ∂(stdGaussian E) :=
        abs_integral_le_integral_abs
    _ ≤ ∫ ε, L₀ * |σ₁ - σ₂| * ‖ε‖ ∂(stdGaussian E) := by
        refine integral_mono (hi₁.sub hi₂).norm
          (integrable_norm_stdGaussian.const_mul (L₀ * |σ₁ - σ₂|)) fun ε ↦ ?_
        calc |h (μ + σ₁ • ε) - h (μ + σ₂ • ε)|
            ≤ L₀ * ‖(μ + σ₁ • ε) - (μ + σ₂ • ε)‖ := hlip _ _
          _ = L₀ * ‖(σ₁ - σ₂) • ε‖ := by rw [add_sub_add_left_eq_sub, ← sub_smul]
          _ = L₀ * |σ₁ - σ₂| * ‖ε‖ := by rw [norm_smul, Real.norm_eq_abs, mul_assoc]
    _ = L₀ * |σ₁ - σ₂| * ∫ ε, ‖ε‖ ∂(stdGaussian E) := integral_const_mul _ _
    _ ≤ L₀ * |σ₁ - σ₂| * Real.sqrt (finrank ℝ E) :=
        mul_le_mul_of_nonneg_left integral_norm_stdGaussian_le_sqrt_finrank
          (mul_nonneg hL₀ (abs_nonneg _))
    _ = L₀ * Real.sqrt (finrank ℝ E) * |σ₁ - σ₂| := by ring

/-- Scale-Lipschitzness bound with linear dimensional factor `√2 * finrank ℝ E`. -/
theorem abs_gaussianSmooth_sub_scale_le_sqrt_two_mul_finrank {L₀ : ℝ} {h : E → ℝ}
    (hL₀ : 0 ≤ L₀) (hlip : ∀ w₁ w₂ : E, |h w₁ - h w₂| ≤ L₀ * ‖w₁ - w₂‖)
    (σ₁ σ₂ : ℝ) (μ : E) :
    |gaussianSmooth σ₁ h μ - gaussianSmooth σ₂ h μ| ≤
      L₀ * (Real.sqrt 2 * (finrank ℝ E : ℝ)) * |σ₁ - σ₂| :=
  (abs_gaussianSmooth_sub_scale_le_of_lipschitz hL₀ hlip σ₁ σ₂ μ).trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (sqrt_nat_le_sqrt_two_mul (finrank ℝ E)) hL₀) (abs_nonneg _))

/-- Every everywhere Fréchet gradient field `g : E → E` on a finite-dimensional real inner product
space is automatically Borel measurable, as a pointwise limit of continuous difference quotients
along `stdOrthonormalBasis ℝ E`. -/
theorem measurable_grad_of_hasFDerivAt {h : E → ℝ} {g : E → E}
    (hh : ∀ w : E, HasFDerivAt h (innerSL ℝ (g w)) w) :
    Measurable g := by
  have hcont : Continuous h := continuous_iff_continuousAt.2 fun w ↦ (hh w).continuousAt
  let b := stdOrthonormalBasis ℝ E
  have hcoord : ∀ i : Fin (finrank ℝ E), Measurable fun w : E ↦ ⟪g w, b i⟫ := fun i ↦ by
    let q : ℕ → E → ℝ := fun n w ↦ ((n : ℝ) + 1) * (h (w + ((n : ℝ) + 1)⁻¹ • b i) - h w)
    have hq_meas : ∀ n : ℕ, Measurable (q n) := fun n ↦ by
      dsimp only [q]
      exact (continuous_const.mul ((hcont.comp (continuous_id.add continuous_const)).sub
        hcont)).measurable
    refine measurable_of_tendsto_metrizable hq_meas (tendsto_pi_nhds.2 fun w ↦ ?_)
    have hray : HasDerivAt (fun t : ℝ ↦ h (w + t • b i)) ⟪g w, b i⟫ 0 := by
      have haff : HasDerivAt (fun t : ℝ ↦ w + t • b i) (b i) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (b i)).const_add w
      have h0 : HasFDerivAt h (innerSL ℝ (g w)) (w + (0 : ℝ) • b i) := by simpa using hh w
      exact (h0.comp_hasDerivAt (0 : ℝ) haff).congr_deriv rfl
    have hslope := hray.tendsto_slope_zero_right
    have htend_inv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨tendsto_one_div_add_atTop_nhds_zero_nat.congr (fun n ↦ one_div _),
        Eventually.of_forall fun n ↦ mem_Ioi.2 (by positivity)⟩
    refine (hslope.comp htend_inv).congr fun n ↦ ?_
    simp [q, smul_eq_mul]
  have hsum : g = fun w : E ↦ ∑ i : Fin (finrank ℝ E), ⟪g w, b i⟫ • b i :=
    funext fun w ↦ by
      simpa only [real_inner_comm (b _) (g w)] using (b.sum_repr' (g w)).symm
  rw [hsum]
  exact Finset.measurable_sum Finset.univ fun i _ ↦ (hcoord i).smul_const (b i)

/-- Pathwise Fréchet derivative of `gaussianSmooth` under bounded gradient `‖g w‖ ≤ B`, valid for
every smoothing scale `σ : ℝ` without assuming `Measurable g` separately. -/
theorem hasFDerivAt_gaussianSmooth_of_bounded_grad {h : E → ℝ} {g : E → E} {B : ℝ}
    (hh : ∀ w : E, HasFDerivAt h (innerSL ℝ (g w)) w) (hg : ∀ w : E, ‖g w‖ ≤ B)
    (σ : ℝ) (μ₀ : E) :
    HasFDerivAt (gaussianSmooth σ h) (innerSL ℝ (gaussianSmoothGrad σ g μ₀)) μ₀ := by
  have hcont : Continuous h := continuous_iff_continuousAt.2 fun w ↦ (hh w).continuousAt
  have hg_meas : Measurable g := measurable_grad_of_hasFDerivAt hh
  have hlip := lipschitz_of_bounded_grad hh hg
  let F : E → E → ℝ := fun μ ε ↦ h (μ + σ • ε)
  let F' : E → E → E →L[ℝ] ℝ := fun μ ε ↦ innerSL ℝ (g (μ + σ • ε))
  have hF_meas : ∀ᶠ μ in 𝓝 μ₀, AEStronglyMeasurable (F μ) (stdGaussian E) :=
    Eventually.of_forall fun μ ↦ (hcont.comp (by fun_prop)).aestronglyMeasurable
  have hF_int : Integrable (F μ₀) (stdGaussian E) :=
    integrable_comp_add_smul_stdGaussian_of_lipschitz hlip σ μ₀
  have hg_comp_meas : Measurable (fun ε : E ↦ g (μ₀ + σ • ε)) := hg_meas.comp (by fun_prop)
  have hF'_meas : AEStronglyMeasurable (F' μ₀) (stdGaussian E) :=
    ((innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).measurable.comp hg_comp_meas).aestronglyMeasurable
  have h_bound : ∀ᵐ ε ∂(stdGaussian E), ∀ μ ∈ ball μ₀ 1, ‖F' μ ε‖ ≤ B :=
    ae_of_all _ fun ε μ _ ↦ by dsimp only [F']; rw [innerSL_apply_norm]; exact hg (μ + σ • ε)
  have h_diff : ∀ᵐ ε ∂(stdGaussian E), ∀ μ ∈ ball μ₀ 1, HasFDerivAt (F · ε) (F' μ ε) μ :=
    ae_of_all _ fun ε μ _ ↦ by
      have hcomp := (hh (μ + σ • ε)).comp μ ((hasFDerivAt_id μ).add_const (σ • ε))
      simpa [F, F', Function.comp_def] using hcomp
  have hderiv := hasFDerivAt_integral_of_dominated_of_fderiv_le (ball_mem_nhds μ₀ zero_lt_one)
    hF_meas hF_int hF'_meas h_bound (integrable_const B) h_diff
  have hg_int : Integrable (fun ε : E ↦ g (μ₀ + σ • ε)) (stdGaussian E) :=
    Integrable.of_bound hg_comp_meas.aestronglyMeasurable B (ae_of_all _ fun ε ↦ hg _)
  have hcomm : (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ) (gaussianSmoothGrad σ g μ₀) =
      ∫ ε, F' μ₀ ε ∂(stdGaussian E) := by
    rw [gaussianSmoothGrad_def]
    exact ((innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).integral_comp_comm hg_int).symm
  rwa [← hcomm] at hderiv

/-- Scale derivative of `gaussianSmooth`: under `∀ w, HasFDerivAt h (innerSL ℝ (g w)) w` and
`∀ w, ‖g w‖ ≤ B`, `τ ↦ gaussianSmooth τ h μ` has derivative `∫ ε, ⟪g (μ + σ • ε), ε⟫ ∂stdGaussian E`
at `σ`. -/
theorem hasDerivAt_gaussianSmooth_scale {h : E → ℝ} {g : E → E} {B : ℝ}
    (hh : ∀ w : E, HasFDerivAt h (innerSL ℝ (g w)) w) (hg : ∀ w : E, ‖g w‖ ≤ B)
    (σ : ℝ) (μ : E) :
    HasDerivAt (fun τ : ℝ ↦ gaussianSmooth τ h μ)
      (∫ ε : E, ⟪g (μ + σ • ε), ε⟫ ∂(stdGaussian E)) σ := by
  have hcont : Continuous h := continuous_iff_continuousAt.2 fun w ↦ (hh w).continuousAt
  have hg_meas : Measurable g := measurable_grad_of_hasFDerivAt hh
  have hlip := lipschitz_of_bounded_grad hh hg
  let F : ℝ → E → ℝ := fun τ ε ↦ h (μ + τ • ε)
  let F' : ℝ → E → ℝ := fun τ ε ↦ ⟪g (μ + τ • ε), ε⟫
  have hF_meas : ∀ᶠ τ in 𝓝 σ, AEStronglyMeasurable (F τ) (stdGaussian E) :=
    Eventually.of_forall fun τ ↦ (hcont.comp (by fun_prop)).aestronglyMeasurable
  have hF_int : Integrable (F σ) (stdGaussian E) :=
    integrable_comp_add_smul_stdGaussian_of_lipschitz hlip σ μ
  have hF'_meas : AEStronglyMeasurable (F' σ) (stdGaussian E) :=
    (continuous_inner.measurable.comp
      ((hg_meas.comp (by fun_prop)).prodMk measurable_id)).aestronglyMeasurable
  have h_bound : ∀ᵐ ε ∂(stdGaussian E), ∀ τ ∈ ball σ 1, ‖F' τ ε‖ ≤ B * ‖ε‖ :=
    ae_of_all _ fun ε τ _ ↦ by
      dsimp only [F']
      exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hg _) (norm_nonneg _))
  have h_diff : ∀ᵐ ε ∂(stdGaussian E), ∀ τ ∈ ball σ 1, HasDerivAt (F · ε) (F' τ ε) τ :=
    ae_of_all _ fun ε τ _ ↦ by
      have haff : HasDerivAt (fun s : ℝ ↦ μ + s • ε) ε τ := by
        simpa using ((hasDerivAt_id τ).smul_const ε).const_add μ
      exact ((hh (μ + τ • ε)).comp_hasDerivAt τ haff).congr_deriv rfl
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (ball_mem_nhds σ zero_lt_one)
    hF_meas hF_int hF'_meas h_bound (integrable_norm_stdGaussian.const_mul B) h_diff).2

private lemma integrable_comp_of_hasLipschitzGrad {L : ℝ} {h : E → ℝ} {g : E → E}
    (hs : HasLipschitzGrad L h g) (σ : ℝ) (μ : E) :
    Integrable (fun ε : E ↦ h (μ + σ • ε)) (stdGaussian E) := by
  have hdom : Integrable (fun ε : E ↦ |h μ| + ‖g μ‖ * |σ| * ‖ε‖ + L / 2 * σ ^ 2 * ‖ε‖ ^ 2)
      (stdGaussian E) :=
    ((integrable_const |h μ|).add (integrable_norm_stdGaussian.const_mul (‖g μ‖ * |σ|))).add
      (integrable_norm_sq_stdGaussian.const_mul (L / 2 * σ ^ 2))
  refine hdom.mono' (hs.continuous.comp (by fun_prop)).aestronglyMeasurable (ae_of_all _ fun ε ↦ ?_)
  have hsand := hs.abs_sub_sub_inner_le μ (μ + σ • ε)
  rw [add_sub_cancel_left] at hsand
  have hin : |⟪g μ, σ • ε⟫| ≤ ‖g μ‖ * |σ| * ‖ε‖ := by
    calc |⟪g μ, σ • ε⟫| = ‖⟪g μ, σ • ε⟫‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖g μ‖ * ‖σ • ε‖ := norm_inner_le_norm _ _
      _ = ‖g μ‖ * |σ| * ‖ε‖ := by rw [norm_smul, Real.norm_eq_abs, mul_assoc]
  have hsq : L / 2 * ‖σ • ε‖ ^ 2 = L / 2 * σ ^ 2 * ‖ε‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, ← mul_assoc]
  rw [hsq] at hsand
  rw [Real.norm_eq_abs]
  have heq : h (μ + σ • ε) = h μ + (⟪g μ, σ • ε⟫ + (h (μ + σ • ε) - h μ - ⟪g μ, σ • ε⟫)) := by ring
  have h1 := abs_add_le (h μ) (⟪g μ, σ • ε⟫ + (h (μ + σ • ε) - h μ - ⟪g μ, σ • ε⟫))
  have h2 := abs_add_le ⟪g μ, σ • ε⟫ (h (μ + σ • ε) - h μ - ⟪g μ, σ • ε⟫)
  rw [← heq] at h1
  linarith

/-- Differentiating `gaussianSmooth σ h` under `HasLipschitzGrad L h g` yields gradient
`gaussianSmoothGrad σ g`. -/
theorem hasFDerivAt_gaussianSmooth {L : ℝ} {h : E → ℝ} {g : E → E}
    (hs : HasLipschitzGrad L h g) (σ : ℝ) (μ₀ : E) :
    HasFDerivAt (gaussianSmooth σ h) (innerSL ℝ (gaussianSmoothGrad σ g μ₀)) μ₀ := by
  let F : E → E → ℝ := fun μ ε ↦ h (μ + σ • ε)
  let F' : E → E → E →L[ℝ] ℝ := fun μ ε ↦ innerSL ℝ (g (μ + σ • ε))
  have hF_meas : ∀ᶠ μ in 𝓝 μ₀, AEStronglyMeasurable (F μ) (stdGaussian E) :=
    Eventually.of_forall fun μ ↦ (hs.continuous.comp (by fun_prop)).aestronglyMeasurable
  have hF_int : Integrable (F μ₀) (stdGaussian E) := integrable_comp_of_hasLipschitzGrad hs σ μ₀
  have hF'_meas : AEStronglyMeasurable (F' μ₀) (stdGaussian E) :=
    ((innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).continuous.comp
      (hs.continuous_grad.comp (by fun_prop))).aestronglyMeasurable
  have hdom_int : Integrable (fun ε : E ↦ ‖g μ₀‖ + L * (1 + |σ| * ‖ε‖)) (stdGaussian E) :=
    (integrable_const ‖g μ₀‖).add
      (((integrable_const (1 : ℝ)).add (integrable_norm_stdGaussian.const_mul |σ|)).const_mul L)
  have h_bound : ∀ᵐ ε ∂(stdGaussian E), ∀ μ ∈ ball μ₀ 1,
      ‖F' μ ε‖ ≤ ‖g μ₀‖ + L * (1 + |σ| * ‖ε‖) :=
    ae_of_all _ fun ε μ hμ ↦ by
      rw [mem_ball, dist_eq_norm] at hμ
      dsimp only [F']; rw [innerSL_apply_norm]
      have hlip1 := hs.lipschitz (μ + σ • ε) μ₀
      have hdist : ‖(μ + σ • ε) - μ₀‖ ≤ 1 + |σ| * ‖ε‖ := by
        calc ‖(μ + σ • ε) - μ₀‖ = ‖(μ - μ₀) + σ • ε‖ := by congr 1; abel
          _ ≤ ‖μ - μ₀‖ + ‖σ • ε‖ := norm_add_le _ _
          _ ≤ 1 + |σ| * ‖ε‖ := by rw [norm_smul, Real.norm_eq_abs]; linarith
      linarith [norm_le_insert' (g (μ + σ • ε)) (g μ₀), mul_le_mul_of_nonneg_left hdist hs.nonneg]
  have h_diff : ∀ᵐ ε ∂(stdGaussian E), ∀ μ ∈ ball μ₀ 1, HasFDerivAt (F · ε) (F' μ ε) μ :=
    ae_of_all _ fun ε μ _ ↦ by
      have hcomp := (hs.hasFDerivAt (μ + σ • ε)).comp μ ((hasFDerivAt_id μ).add_const (σ • ε))
      simpa [F, F', Function.comp_def] using hcomp
  have hderiv := hasFDerivAt_integral_of_dominated_of_fderiv_le (ball_mem_nhds μ₀ zero_lt_one)
    hF_meas hF_int hF'_meas h_bound hdom_int h_diff
  have hg_int := integrable_comp_add_smul_stdGaussian_of_lipschitz hs.lipschitz σ μ₀
  have hcomm : (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ) (gaussianSmoothGrad σ g μ₀) =
      ∫ ε, F' μ₀ ε ∂(stdGaussian E) := by
    rw [gaussianSmoothGrad_def]
    exact ((innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).integral_comp_comm hg_int).symm
  rwa [← hcomm] at hderiv

/-- Gaussian smoothing preserves `L`-Lipschitz gradients (`TauCeti.HasLipschitzGrad`). -/
theorem hasLipschitzGrad_gaussianSmooth {L : ℝ} {h : E → ℝ} {g : E → E}
    (hs : HasLipschitzGrad L h g) (σ : ℝ) :
    HasLipschitzGrad L (gaussianSmooth σ h) (gaussianSmoothGrad σ g) := by
  refine ⟨hs.nonneg, hasFDerivAt_gaussianSmooth hs σ, fun x y ↦ ?_⟩
  have hix := integrable_comp_add_smul_stdGaussian_of_lipschitz hs.lipschitz σ x
  have hiy := integrable_comp_add_smul_stdGaussian_of_lipschitz hs.lipschitz σ y
  rw [gaussianSmoothGrad_def, gaussianSmoothGrad_def, ← integral_sub hix hiy]
  calc ‖∫ ε, (g (x + σ • ε) - g (y + σ • ε)) ∂(stdGaussian E)‖
      ≤ ∫ ε, ‖g (x + σ • ε) - g (y + σ • ε)‖ ∂(stdGaussian E) := norm_integral_le_integral_norm _
    _ ≤ ∫ _ε, L * ‖x - y‖ ∂(stdGaussian E) := by
        refine integral_mono (hix.sub hiy).norm (integrable_const _) fun ε ↦ ?_
        simpa [add_sub_add_right_eq_sub] using hs.lipschitz (x + σ • ε) (y + σ • ε)
    _ = L * ‖x - y‖ := by simp

private lemma integrable_inner_smul_stdGaussian (v : E) (σ : ℝ) :
    Integrable (fun ε : E ↦ ⟪v, σ • ε⟫) (stdGaussian E) := by
  have heq : (fun ε : E ↦ ⟪v, σ • ε⟫) = fun ε : E ↦ σ * (innerSL ℝ v ε) :=
    funext fun ε ↦ real_inner_smul_right _ _ _
  rw [heq]
  exact ((innerSL ℝ v).integrable_comp
    (IsGaussian.integrable_id (μ := stdGaussian E))).const_mul σ

private lemma integral_inner_smul_stdGaussian (v : E) (σ : ℝ) :
    ∫ ε : E, ⟪v, σ • ε⟫ ∂(stdGaussian E) = 0 := by
  have heq : (fun ε : E ↦ ⟪v, σ • ε⟫) = fun ε : E ↦ σ * (innerSL ℝ v ε) :=
    funext fun ε ↦ real_inner_smul_right _ _ _
  rw [heq, integral_const_mul, integral_strongDual_stdGaussian (innerSL ℝ v), mul_zero]

/-- Quadratic smoothing bias bound `|gaussianSmooth σ h μ - h μ| ≤ L * finrank ℝ E * σ ^ 2 / 2`
for `L`-smooth objectives. -/
theorem abs_gaussianSmooth_sub_self_le_of_hasLipschitzGrad {L : ℝ} {h : E → ℝ} {g : E → E}
    (hs : HasLipschitzGrad L h g) (σ : ℝ) (μ : E) :
    |gaussianSmooth σ h μ - h μ| ≤ L * (finrank ℝ E : ℝ) * σ ^ 2 / 2 := by
  have hint_h := integrable_comp_of_hasLipschitzGrad hs σ μ
  have hint_in := integrable_inner_smul_stdGaussian (g μ) σ
  have hsub_int : Integrable (fun ε : E ↦ h (μ + σ • ε) - h μ) (stdGaussian E) :=
    hint_h.sub (integrable_const (h μ))
  have hsub : gaussianSmooth σ h μ - h μ =
      ∫ ε : E, (h (μ + σ • ε) - h μ - ⟪g μ, σ • ε⟫) ∂(stdGaussian E) := by
    calc gaussianSmooth σ h μ - h μ
        = (∫ ε : E, h (μ + σ • ε) ∂(stdGaussian E)) - ∫ _ε : E, h μ ∂(stdGaussian E) := by
            rw [gaussianSmooth_def, integral_const, probReal_univ, one_smul]
      _ = (∫ ε : E, (h (μ + σ • ε) - h μ) ∂(stdGaussian E)) -
            ∫ ε : E, ⟪g μ, σ • ε⟫ ∂(stdGaussian E) := by
            rw [← integral_sub hint_h (integrable_const (h μ)),
              integral_inner_smul_stdGaussian, sub_zero]
      _ = ∫ ε : E, (h (μ + σ • ε) - h μ - ⟪g μ, σ • ε⟫) ∂(stdGaussian E) :=
            (integral_sub hsub_int hint_in).symm
  rw [hsub]
  calc |∫ ε : E, (h (μ + σ • ε) - h μ - ⟪g μ, σ • ε⟫) ∂(stdGaussian E)|
      ≤ ∫ ε : E, |h (μ + σ • ε) - h μ - ⟪g μ, σ • ε⟫| ∂(stdGaussian E) :=
        abs_integral_le_integral_abs
    _ ≤ ∫ ε : E, (L / 2 * σ ^ 2) * ‖ε‖ ^ 2 ∂(stdGaussian E) := by
        refine integral_mono (hsub_int.sub hint_in).norm
          (integrable_norm_sq_stdGaussian.const_mul _) fun ε ↦ ?_
        have hsand := hs.abs_sub_sub_inner_le μ (μ + σ • ε)
        rwa [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, ← mul_assoc]
          at hsand
    _ = L * (finrank ℝ E : ℝ) * σ ^ 2 / 2 := by
        rw [integral_const_mul, integral_norm_sq_stdGaussian]; ring

/-- For convex `L`-smooth `h`, `gaussianSmooth σ h` majorizes `h` pointwise. -/
theorem le_gaussianSmooth_of_convexOn {L : ℝ} {h : E → ℝ} {g : E → E}
    (hconv : ConvexOn ℝ univ h) (hs : HasLipschitzGrad L h g) (σ : ℝ) (μ : E) :
    h μ ≤ gaussianSmooth σ h μ := by
  have hint_in := integrable_inner_smul_stdGaussian (g μ) σ
  calc h μ
      = ∫ ε : E, (h μ + ⟪g μ, σ • ε⟫) ∂(stdGaussian E) := by
          rw [integral_add (integrable_const (h μ)) hint_in, integral_const, probReal_univ,
            one_smul, integral_inner_smul_stdGaussian, add_zero]
    _ ≤ gaussianSmooth σ h μ := by
        refine integral_mono ((integrable_const (h μ)).add hint_in)
          (integrable_comp_of_hasLipschitzGrad hs σ μ) fun ε ↦ ?_
        simpa only [add_sub_cancel_left] using
          hconv.add_inner_le_of_hasFDerivAt (hs.hasFDerivAt μ) (μ + σ • ε)
end Calculus

/-! ### Stein score-kernel differentiation and ball-complement tail bounds -/

section SteinScoreKernel

section NoDecidableEq

variable {ι : Type*} [Fintype ι]

private lemma integrable_norm_pow_mul_exp_volume {τ : ℝ} (hτ : 0 < τ)
    (μ₀ : EuclideanSpace ℝ ι) (k : ℕ) (hk : k ≤ 2) :
    Integrable (fun w : EuclideanSpace ℝ ι ↦
      ‖w - μ₀‖ ^ k * Real.exp (-‖w - μ₀‖ ^ 2 / (2 * τ ^ 2))) volume := by
  let e : EuclideanSpace ℝ ι ≃ₜ EuclideanSpace ℝ ι :=
    (Homeomorph.smul (Units.mk0 τ hτ.ne')).trans (Homeomorph.addLeft μ₀)
  have hek : Integrable (fun ε : EuclideanSpace ℝ ι ↦ ‖e ε - μ₀‖ ^ k)
      (stdGaussian (EuclideanSpace ℝ ι)) := by
    have hsimp : (fun ε : EuclideanSpace ℝ ι ↦ ‖e ε - μ₀‖ ^ k) =
        fun ε : EuclideanSpace ℝ ι ↦ τ ^ k * ‖ε‖ ^ k := by
      ext ε
      rw [show e ε - μ₀ = τ • ε from add_sub_cancel_left μ₀ (τ • ε),
        norm_smul, Real.norm_of_nonneg hτ.le, mul_pow]
    rw [hsimp]
    interval_cases k
    · simp
    · simpa using integrable_norm_stdGaussian.const_mul τ
    · exact integrable_norm_sq_stdGaussian.const_mul (τ ^ 2)
  have hmap : Integrable (fun w : EuclideanSpace ℝ ι ↦ ‖w - μ₀‖ ^ k)
      ((stdGaussian (EuclideanSpace ℝ ι)).map e) :=
    e.measurableEmbedding.integrable_map_iff.2 hek
  rw [show (e : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) = fun ε ↦ μ₀ + τ • ε from rfl,
    map_add_smul_stdGaussian_eq_withDensity hτ μ₀] at hmap
  set c := (Real.sqrt (2 * Real.pi) * τ) ^ (-(Fintype.card ι : ℝ))
  have hc_pos : 0 < c := by dsimp only [c]; positivity
  let p : EuclideanSpace ℝ ι → ℝ := fun w ↦ c * Real.exp (-‖w - μ₀‖ ^ 2 / (2 * τ ^ 2))
  have hp_meas : Measurable (fun w ↦ ENNReal.ofReal (p w)) := by dsimp only [p]; fun_prop
  rw [integrable_withDensity_iff hp_meas (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at hmap
  refine (hmap.const_mul c⁻¹).congr (ae_of_all _ fun w ↦ ?_)
  have hp_nn : 0 ≤ p w := by dsimp only [p]; positivity
  dsimp only
  rw [ENNReal.toReal_ofReal hp_nn]
  dsimp only [p]
  field_simp [hc_pos.ne']

private lemma hasFDerivAt_kernel_exp {σ : ℝ} (hσ : 0 < σ) (w μ : EuclideanSpace ℝ ι) :
    HasFDerivAt
      (fun ν : EuclideanSpace ℝ ι ↦
        (Real.sqrt (2 * Real.pi) * σ) ^ (-(Fintype.card ι : ℝ)) *
          Real.exp (-‖w - ν‖ ^ 2 / (2 * σ ^ 2)))
      (innerSL ℝ (((Real.sqrt (2 * Real.pi)) ^ (-(Fintype.card ι : ℝ)) *
        σ ^ (-((Fintype.card ι : ℝ) + 2)) *
        Real.exp (-‖w - μ‖ ^ 2 / (2 * σ ^ 2))) • (w - μ))) μ := by
  set d := (Fintype.card ι : ℝ)
  have hsq : HasFDerivAt (fun ν : EuclideanSpace ℝ ι ↦ ‖ν - w‖ ^ 2)
      ((2 : ℕ) • innerSL ℝ (μ - w)) μ := by
    have hcomp := ((hasStrictFDerivAt_norm_sq (μ - w)).hasFDerivAt).comp μ
      ((hasFDerivAt_id μ).sub_const w)
    simpa [Function.comp_def] using hcomp
  have hquad : HasFDerivAt (fun ν : EuclideanSpace ℝ ι ↦ -‖w - ν‖ ^ 2 / (2 * σ ^ 2))
      ((-(1 / (2 * σ ^ 2))) • ((2 : ℕ) • innerSL ℝ (μ - w))) μ := by
    refine (hsq.const_mul (-(1 / (2 * σ ^ 2)))).congr_of_eventuallyEq
      (Eventually.of_forall fun ν ↦ ?_)
    dsimp only; rw [norm_sub_rev]; ring
  have hscale := hquad.exp.const_mul ((Real.sqrt (2 * Real.pi) * σ) ^ (-d))
  have hconst : (Real.sqrt (2 * Real.pi) * σ) ^ (-d) * (1 / σ ^ 2) =
      (Real.sqrt (2 * Real.pi)) ^ (-d) * σ ^ (-(d + 2)) := by
    rw [Real.mul_rpow (Real.sqrt_nonneg _) hσ.le, one_div, ← Real.rpow_natCast σ 2,
      ← Real.rpow_neg hσ.le, mul_assoc, ← Real.rpow_add hσ]
    congr 2; ring
  refine hscale.congr_fderiv ?_
  ext v
  simp only [smul_apply, innerSL_apply_apply, nsmul_eq_mul, Nat.cast_ofNat,
    smul_eq_mul, inner_smul_left, inner_sub_left, RCLike.conj_to_real]
  calc (Real.sqrt (2 * Real.pi) * σ) ^ (-d) *
        (Real.exp (-‖w - μ‖ ^ 2 / (2 * σ ^ 2)) *
          (-(1 / (2 * σ ^ 2)) * (2 * (⟪μ, v⟫ - ⟪w, v⟫))))
      = ((Real.sqrt (2 * Real.pi) * σ) ^ (-d) * (1 / σ ^ 2)) *
          Real.exp (-‖w - μ‖ ^ 2 / (2 * σ ^ 2)) * (⟪w, v⟫ - ⟪μ, v⟫) := by
        have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ.ne'
        field_simp; ring
    _ = (Real.sqrt (2 * Real.pi)) ^ (-d) * σ ^ (-(d + 2)) *
          Real.exp (-‖w - μ‖ ^ 2 / (2 * σ ^ 2)) * (⟪w, v⟫ - ⟪μ, v⟫) := by rw [hconst]

private lemma hasFDerivAt_gaussianSmooth_stein_of_linear_growth {σ A C : ℝ}
    {h : EuclideanSpace ℝ ι → ℝ} (hσ : 0 < σ) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hh : Measurable h) (hgrowth : ∀ w : EuclideanSpace ℝ ι, |h w| ≤ A + C * ‖w‖)
    (μ₀ : EuclideanSpace ℝ ι) :
    Integrable (fun w : EuclideanSpace ℝ ι ↦
        (h w * Real.exp (-‖w - μ₀‖ ^ 2 / (2 * σ ^ 2))) • (w - μ₀)) volume ∧
      HasFDerivAt (gaussianSmooth σ h)
        (innerSL ℝ (((Real.sqrt (2 * Real.pi)) ^ (-(Fintype.card ι : ℝ)) *
          σ ^ (-((Fintype.card ι : ℝ) + 2))) •
          ∫ w : EuclideanSpace ℝ ι,
            (h w * Real.exp (-‖w - μ₀‖ ^ 2 / (2 * σ ^ 2))) • (w - μ₀) ∂volume)) μ₀ := by
  set d := (Fintype.card ι : ℝ)
  set c₀ := (Real.sqrt (2 * Real.pi) * σ) ^ (-d)
  set c₁ := (Real.sqrt (2 * Real.pi)) ^ (-d) * σ ^ (-(d + 2))
  have hc₀_nn : 0 ≤ c₀ := by dsimp only [c₀]; positivity
  have hc₁_pos : 0 < c₁ := by dsimp only [c₁]; positivity
  set τ := Real.sqrt 2 * σ
  have hτ : 0 < τ := by dsimp only [τ]; positivity
  have hτ_sq : 2 * τ ^ 2 = 4 * σ ^ 2 := by
    dsimp only [τ]; rw [mul_pow, Real.sq_sqrt zero_le_two]; ring
  set M₀ := A + C * ‖μ₀‖
  have hM₀_nn : 0 ≤ M₀ := by dsimp only [M₀]; positivity
  have hw_bound : ∀ w : EuclideanSpace ℝ ι, |h w| ≤ M₀ + C * ‖w - μ₀‖ := fun w ↦ by
    have htri : ‖w‖ ≤ ‖μ₀‖ + ‖w - μ₀‖ := by simpa [add_sub_cancel] using norm_add_le μ₀ (w - μ₀)
    linarith [hgrowth w, mul_le_mul_of_nonneg_left htri hC]
  let dom : EuclideanSpace ℝ ι → ℝ := fun w ↦
    c₁ * Real.exp (1 / 2) *
      ((σ * M₀) * Real.exp (-‖w - μ₀‖ ^ 2 / (2 * τ ^ 2)) +
        (M₀ + σ * C) * (‖w - μ₀‖ * Real.exp (-‖w - μ₀‖ ^ 2 / (2 * τ ^ 2))) +
        C * (‖w - μ₀‖ ^ 2 * Real.exp (-‖w - μ₀‖ ^ 2 / (2 * τ ^ 2))))
  have hdom_int : Integrable dom volume := by
    have hi0 := integrable_norm_pow_mul_exp_volume hτ μ₀ 0 (by omega)
    have hi1 := integrable_norm_pow_mul_exp_volume hτ μ₀ 1 (by omega)
    have hi2 := integrable_norm_pow_mul_exp_volume hτ μ₀ 2 (by omega)
    simp only [pow_zero, one_mul, pow_one] at hi0 hi1
    exact (((hi0.const_mul (σ * M₀)).add (hi1.const_mul (M₀ + σ * C))).add
      (hi2.const_mul C)).const_mul (c₁ * Real.exp (1 / 2))
  let F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → ℝ := fun μ w ↦
    c₀ * Real.exp (-‖w - μ‖ ^ 2 / (2 * σ ^ 2)) * h w
  let F' : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι →L[ℝ] ℝ := fun μ w ↦
    innerSL ℝ ((c₁ * h w * Real.exp (-‖w - μ‖ ^ 2 / (2 * σ ^ 2))) • (w - μ))
  have hF_eq : gaussianSmooth σ h = fun μ ↦ ∫ w, F μ w ∂volume :=
    funext fun μ ↦ gaussianSmooth_eq_integral_volume hσ h μ
  have hF_meas : ∀ᶠ μ in 𝓝 μ₀, AEStronglyMeasurable (F μ) volume :=
    Eventually.of_forall fun μ ↦ by
      dsimp only [F]; exact ((Measurable.const_mul (by fun_prop) c₀).mul hh).aestronglyMeasurable
  have hF_int : Integrable (F μ₀) volume := by
    have hi0 := integrable_norm_pow_mul_exp_volume hσ μ₀ 0 (by omega)
    have hi1 := integrable_norm_pow_mul_exp_volume hσ μ₀ 1 (by omega)
    simp only [pow_zero, one_mul, pow_one] at hi0 hi1
    refine (((hi0.const_mul M₀).add (hi1.const_mul C)).const_mul c₀).mono'
      ((Measurable.const_mul (by fun_prop) c₀).mul hh).aestronglyMeasurable
      (ae_of_all _ fun w ↦ ?_)
    dsimp only [F]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hc₀_nn, abs_of_pos (Real.exp_pos _)]
    calc c₀ * Real.exp (-‖w - μ₀‖ ^ 2 / (2 * σ ^ 2)) * |h w|
        ≤ c₀ * Real.exp (-‖w - μ₀‖ ^ 2 / (2 * σ ^ 2)) * (M₀ + C * ‖w - μ₀‖) :=
          mul_le_mul_of_nonneg_left (hw_bound w) (by positivity)
      _ = c₀ * (M₀ * Real.exp (-‖w - μ₀‖ ^ 2 / (2 * σ ^ 2)) +
            C * (‖w - μ₀‖ * Real.exp (-‖w - μ₀‖ ^ 2 / (2 * σ ^ 2)))) := by ring
  have hvec_meas : Measurable fun w : EuclideanSpace ℝ ι ↦
      (h w * Real.exp (-‖w - μ₀‖ ^ 2 / (2 * σ ^ 2))) • (w - μ₀) :=
    (hh.mul (by fun_prop)).smul (measurable_id.sub measurable_const)
  have hF'0_eq : F' μ₀ = fun w ↦ (innerSL ℝ : EuclideanSpace ℝ ι →L[ℝ] _)
      (c₁ • ((h w * Real.exp (-‖w - μ₀‖ ^ 2 / (2 * σ ^ 2))) • (w - μ₀))) := by
    ext w v; simp [F', smul_smul, mul_assoc]
  have hF'_meas : AEStronglyMeasurable (F' μ₀) volume := by
    rw [hF'0_eq]
    exact ((innerSL ℝ).measurable.comp (hvec_meas.const_smul c₁)).aestronglyMeasurable
  have h_pt : ∀ (w μ : EuclideanSpace ℝ ι), μ ∈ ball μ₀ σ → ‖F' μ w‖ ≤ dom w := fun w μ hμ ↦ by
    rw [mem_ball, dist_eq_norm] at hμ
    dsimp only [F']
    rw [innerSL_apply_norm, norm_smul, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_pos hc₁_pos, abs_of_pos (Real.exp_pos _)]
    have htri1 : ‖w - μ‖ ≤ ‖w - μ₀‖ + σ := by
      have h1 := norm_sub_le (w - μ₀) (μ - μ₀)
      rw [show (w - μ₀) - (μ - μ₀) = w - μ by abel] at h1; linarith
    have htri2 : ‖w - μ₀‖ ≤ ‖w - μ‖ + σ := by
      have h1 := norm_add_le (w - μ) (μ - μ₀)
      rw [show (w - μ) + (μ - μ₀) = w - μ₀ by abel] at h1; linarith
    have hexp_le : Real.exp (-‖w - μ‖ ^ 2 / (2 * σ ^ 2)) ≤
        Real.exp (1 / 2) * Real.exp (-‖w - μ₀‖ ^ 2 / (2 * τ ^ 2)) := by
      rw [← Real.exp_add, hτ_sq]
      refine Real.exp_le_exp.2 ?_
      have hsq2 : ‖w - μ₀‖ ^ 2 ≤ 2 * ‖w - μ‖ ^ 2 + 2 * σ ^ 2 := by
        have h1 := pow_le_pow_left₀ (norm_nonneg _) htri2 2
        nlinarith [sq_nonneg (‖w - μ‖ - σ)]
      have hdiv := div_le_div_of_nonneg_right hsq2 (by positivity : (0 : ℝ) ≤ 4 * σ ^ 2)
      have hsimp : (2 * ‖w - μ‖ ^ 2 + 2 * σ ^ 2) / (4 * σ ^ 2) =
          ‖w - μ‖ ^ 2 / (2 * σ ^ 2) + 1 / 2 := by
        have : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ.ne'
        field_simp; ring
      rw [neg_div, neg_div]; linarith
    calc c₁ * |h w| * Real.exp (-‖w - μ‖ ^ 2 / (2 * σ ^ 2)) * ‖w - μ‖
        ≤ c₁ * (M₀ + C * ‖w - μ₀‖) *
            (Real.exp (1 / 2) * Real.exp (-‖w - μ₀‖ ^ 2 / (2 * τ ^ 2))) *
            (‖w - μ₀‖ + σ) := by
          have h1 := mul_le_mul_of_nonneg_left (hw_bound w) hc₁_pos.le
          have h2 := mul_le_mul h1 hexp_le (Real.exp_nonneg _) (by positivity)
          exact mul_le_mul h2 htri1 (norm_nonneg _) (by positivity)
      _ = dom w := by dsimp only [dom]; ring
  have h_diff : ∀ᵐ w ∂volume, ∀ μ ∈ ball μ₀ σ, HasFDerivAt (F · w) (F' μ w) μ :=
    ae_of_all _ fun w μ _ ↦ by
      refine ((hasFDerivAt_kernel_exp hσ w μ).mul_const (h w)).congr_fderiv ?_
      ext v
      simp only [F', smul_apply, innerSL_apply_apply, smul_eq_mul,
        inner_smul_left, RCLike.conj_to_real, c₁, d]
      ring
  have hvec_int : Integrable (fun w : EuclideanSpace ℝ ι ↦
      (h w * Real.exp (-‖w - μ₀‖ ^ 2 / (2 * σ ^ 2))) • (w - μ₀)) volume := by
    refine (hdom_int.const_mul c₁⁻¹).mono' hvec_meas.aestronglyMeasurable (ae_of_all _ fun w ↦ ?_)
    have hpt := h_pt w μ₀ (mem_ball_self hσ)
    dsimp only [F'] at hpt
    rw [innerSL_apply_norm, show
      (c₁ * h w * Real.exp (-‖w - μ₀‖ ^ 2 / (2 * σ ^ 2))) • (w - μ₀) =
        c₁ • ((h w * Real.exp (-‖w - μ₀‖ ^ 2 / (2 * σ ^ 2))) • (w - μ₀)) by
        rw [smul_smul, mul_assoc], norm_smul, Real.norm_of_nonneg hc₁_pos.le] at hpt
    exact ((le_div_iff₀' hc₁_pos).2 hpt).trans_eq (inv_mul_eq_div c₁ (dom w)).symm
  have hderiv := hasFDerivAt_integral_of_dominated_of_fderiv_le (ball_mem_nhds μ₀ hσ)
    hF_meas hF_int hF'_meas (ae_of_all _ h_pt) hdom_int h_diff
  rw [← hF_eq] at hderiv
  have hcomm : innerSL ℝ (c₁ • ∫ w : EuclideanSpace ℝ ι,
        (h w * Real.exp (-‖w - μ₀‖ ^ 2 / (2 * σ ^ 2))) • (w - μ₀) ∂volume) =
      ∫ w, F' μ₀ w ∂volume := by
    rw [hF'0_eq, ← integral_smul]
    exact ((innerSL ℝ : EuclideanSpace ℝ ι →L[ℝ] _).integral_comp_comm
      (hvec_int.smul c₁)).symm
  exact ⟨hvec_int, hcomm ▸ hderiv⟩

/-- Integrability of the vector-valued Stein score integrand on `EuclideanSpace ℝ ι` for `0 < σ`
and bounded Borel-measurable `h`. -/
theorem integrable_score_smul_exp_volume {σ B : ℝ} {h : EuclideanSpace ℝ ι → ℝ}
    (hσ : 0 < σ) (hh : Measurable h) (hB : ∀ w : EuclideanSpace ℝ ι, |h w| ≤ B)
    (μ : EuclideanSpace ℝ ι) :
    Integrable (fun w : EuclideanSpace ℝ ι ↦
      (h w * Real.exp (-‖w - μ‖ ^ 2 / (2 * σ ^ 2))) • (w - μ)) volume :=
  (hasFDerivAt_gaussianSmooth_stein_of_linear_growth hσ (abs_nonneg B) le_rfl hh
    (fun w ↦ (hB w).trans (by simp [le_abs_self])) μ).1

/-- Integrability of the coordinate Stein score integrand on `EuclideanSpace ℝ ι` for `0 < σ`
and bounded Borel-measurable `h`. -/
theorem integrable_coord_sub_mul_exp_volume {σ B : ℝ} {h : EuclideanSpace ℝ ι → ℝ}
    (hσ : 0 < σ) (hh : Measurable h) (hB : ∀ w : EuclideanSpace ℝ ι, |h w| ≤ B)
    (μ : EuclideanSpace ℝ ι) (i : ι) :
    Integrable (fun w : EuclideanSpace ℝ ι ↦
      (w i - μ i) * h w * Real.exp (-‖w - μ‖ ^ 2 / (2 * σ ^ 2))) volume := by
  have hproj := (EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp
    (integrable_score_smul_exp_volume hσ hh hB μ)
  refine hproj.congr (ae_of_all _ fun w ↦ ?_)
  change (h w * Real.exp (-‖w - μ‖ ^ 2 / (2 * σ ^ 2))) * (w i - μ i) =
    (w i - μ i) * h w * Real.exp (-‖w - μ‖ ^ 2 / (2 * σ ^ 2))
  ring

/-- **Stein score-kernel Fréchet differentiation:** for `0 < σ` and any bounded Borel-measurable
`h : EuclideanSpace ℝ ι → ℝ` (without assuming `h` is differentiable), `gaussianSmooth σ h` is
Fréchet differentiable at every `μ` with gradient given by the score-weighted Lebesgue integral. -/
theorem hasFDerivAt_gaussianSmooth_stein {σ B : ℝ} {h : EuclideanSpace ℝ ι → ℝ}
    (hσ : 0 < σ) (hh : Measurable h) (hB : ∀ w : EuclideanSpace ℝ ι, |h w| ≤ B)
    (μ : EuclideanSpace ℝ ι) :
    HasFDerivAt (gaussianSmooth σ h)
      (innerSL ℝ (((Real.sqrt (2 * Real.pi)) ^ (-(Fintype.card ι : ℝ)) *
        σ ^ (-((Fintype.card ι : ℝ) + 2))) •
        ∫ w : EuclideanSpace ℝ ι,
          (h w * Real.exp (-‖w - μ‖ ^ 2 / (2 * σ ^ 2))) • (w - μ) ∂volume)) μ :=
  (hasFDerivAt_gaussianSmooth_stein_of_linear_growth hσ (abs_nonneg B) le_rfl hh
    (fun w ↦ (hB w).trans (by simp [le_abs_self])) μ).2

private lemma eval_integral_score_smul {σ : ℝ} {h : EuclideanSpace ℝ ι → ℝ}
    {μ : EuclideanSpace ℝ ι}
    (hint : Integrable (fun w : EuclideanSpace ℝ ι ↦
      (h w * Real.exp (-‖w - μ‖ ^ 2 / (2 * σ ^ 2))) • (w - μ)) volume) (i : ι) :
    (∫ w : EuclideanSpace ℝ ι,
        (h w * Real.exp (-‖w - μ‖ ^ 2 / (2 * σ ^ 2))) • (w - μ) ∂volume) i =
      ∫ w : EuclideanSpace ℝ ι,
        (w i - μ i) * h w * Real.exp (-‖w - μ‖ ^ 2 / (2 * σ ^ 2)) ∂volume := by
  set v_int := ∫ w : EuclideanSpace ℝ ι,
    (h w * Real.exp (-‖w - μ‖ ^ 2 / (2 * σ ^ 2))) • (w - μ) ∂volume
  have hcomm := (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm hint
  have hlhs : (EuclideanSpace.proj (𝕜 := ℝ) i) v_int = v_int i := rfl
  rw [hlhs] at hcomm
  rw [← hcomm]
  refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
  change (h w * Real.exp (-‖w - μ‖ ^ 2 / (2 * σ ^ 2))) * (w i - μ i) =
    (w i - μ i) * h w * Real.exp (-‖w - μ‖ ^ 2 / (2 * σ ^ 2))
  ring

private lemma linear_growth_of_bounded_grad {B₀ : ℝ}
    {h : EuclideanSpace ℝ ι → ℝ} {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hh : ∀ w : EuclideanSpace ℝ ι, HasFDerivAt h (innerSL ℝ (g w)) w)
    (hg : ∀ w : EuclideanSpace ℝ ι, ‖g w‖ ≤ B₀) :
    ∀ w : EuclideanSpace ℝ ι, |h w| ≤ |h 0| + B₀ * ‖w‖ := fun w ↦ by
  have h1 : |h w| ≤ |h 0| + |h w - h 0| := by
    have : h w = h 0 + (h w - h 0) := by ring
    exact (congrArg abs this).le.trans (abs_add_le _ _)
  have h2 := lipschitz_of_bounded_grad hh hg w 0
  rw [sub_zero] at h2
  linarith

/-- Vector-valued Stein identity equating `gaussianSmoothGrad σ g μ` with the score-weighted
Lebesgue integral of `h` whenever `h` has bounded Fréchet gradient `g` and `0 < σ`. -/
theorem gaussianSmoothGrad_eq_stein_integral {σ B₀ : ℝ}
    {h : EuclideanSpace ℝ ι → ℝ} {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hσ : 0 < σ) (hh : ∀ w : EuclideanSpace ℝ ι, HasFDerivAt h (innerSL ℝ (g w)) w)
    (hg : ∀ w : EuclideanSpace ℝ ι, ‖g w‖ ≤ B₀) (μ : EuclideanSpace ℝ ι) :
    gaussianSmoothGrad σ g μ =
      ((Real.sqrt (2 * Real.pi)) ^ (-(Fintype.card ι : ℝ)) *
        σ ^ (-((Fintype.card ι : ℝ) + 2))) •
        ∫ w : EuclideanSpace ℝ ι,
          (h w * Real.exp (-‖w - μ‖ ^ 2 / (2 * σ ^ 2))) • (w - μ) ∂volume := by
  have hB₀_nn : 0 ≤ B₀ := (norm_nonneg (g 0)).trans (hg 0)
  have hcont : Continuous h := continuous_iff_continuousAt.2 fun w ↦ (hh w).continuousAt
  have hd1 := hasFDerivAt_gaussianSmooth_of_bounded_grad hh hg σ μ
  have hd2 := (hasFDerivAt_gaussianSmooth_stein_of_linear_growth hσ (abs_nonneg (h 0)) hB₀_nn
    hcont.measurable (linear_growth_of_bounded_grad hh hg) μ).2
  have heq := hd1.unique hd2
  refine ext_inner_right ℝ fun v ↦ ?_
  simpa only [innerSL_apply_apply] using DFunLike.congr_fun heq v

/-- Coordinate Stein identity equating `(gaussianSmoothGrad σ g μ) i` with the `i`-th coordinate
score-weighted Lebesgue integral of `h` when `h` has bounded Fréchet gradient `g` and `0 < σ`. -/
theorem gaussianSmoothGrad_apply_eq_stein_integral {σ B₀ : ℝ}
    {h : EuclideanSpace ℝ ι → ℝ} {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hσ : 0 < σ) (hh : ∀ w : EuclideanSpace ℝ ι, HasFDerivAt h (innerSL ℝ (g w)) w)
    (hg : ∀ w : EuclideanSpace ℝ ι, ‖g w‖ ≤ B₀) (μ : EuclideanSpace ℝ ι) (i : ι) :
    (gaussianSmoothGrad σ g μ) i =
      (Real.sqrt (2 * Real.pi)) ^ (-(Fintype.card ι : ℝ)) *
        σ ^ (-((Fintype.card ι : ℝ) + 2)) *
        ∫ w : EuclideanSpace ℝ ι,
          (w i - μ i) * h w * Real.exp (-‖w - μ‖ ^ 2 / (2 * σ ^ 2)) ∂volume := by
  have hB₀_nn : 0 ≤ B₀ := (norm_nonneg (g 0)).trans (hg 0)
  have hcont : Continuous h := continuous_iff_continuousAt.2 fun w ↦ (hh w).continuousAt
  have hint := (hasFDerivAt_gaussianSmooth_stein_of_linear_growth hσ (abs_nonneg (h 0)) hB₀_nn
    hcont.measurable (linear_growth_of_bounded_grad hh hg) μ).1
  rw [gaussianSmoothGrad_eq_stein_integral hσ hh hg μ]
  simp only [PiLp.smul_apply, smul_eq_mul, eval_integral_score_smul hint i]

/-- Decomposition of the coordinate Stein score integral into a Euclidean ball `ball wStar δ` and
its complement `(ball wStar δ)ᶜ`. -/
theorem integral_coord_sub_mul_exp_eq_add_compl {σ B : ℝ} {h : EuclideanSpace ℝ ι → ℝ}
    (hσ : 0 < σ) (hh : Measurable h) (hB : ∀ w : EuclideanSpace ℝ ι, |h w| ≤ B)
    (wStar μ : EuclideanSpace ℝ ι) (δ : ℝ) (i : ι) :
    (∫ w : EuclideanSpace ℝ ι,
        (w i - μ i) * h w * Real.exp (-‖w - μ‖ ^ 2 / (2 * σ ^ 2)) ∂volume) =
      (∫ w in ball wStar δ,
          (w i - μ i) * h w * Real.exp (-‖w - μ‖ ^ 2 / (2 * σ ^ 2)) ∂volume) +
        ∫ w in (ball wStar δ)ᶜ,
          (w i - μ i) * h w * Real.exp (-‖w - μ‖ ^ 2 / (2 * σ ^ 2)) ∂volume :=
  (integral_add_compl measurableSet_ball
    (integrable_coord_sub_mul_exp_volume hσ hh hB μ i)).symm

/-- **Ball-complement score-kernel tail bound:** if `Measurable h`, `0 < σ`, `0 ≤ s`, and
`|h w| ≤ s` for all `w ∉ Metric.ball wStar δ`, then the `i`-th coordinate Stein score integral
over `(Metric.ball wStar δ)ᶜ` is bounded in absolute value by `(√2 / (√π * σ)) * s`. -/
theorem abs_stein_integral_compl_ball_le {σ s δ : ℝ} {h : EuclideanSpace ℝ ι → ℝ}
    {wStar : EuclideanSpace ℝ ι} (hσ : 0 < σ) (hs : 0 ≤ s) (hh : Measurable h)
    (hbound : ∀ w ∉ ball wStar δ, |h w| ≤ s) (μ : EuclideanSpace ℝ ι) (i : ι) :
    |(Real.sqrt (2 * Real.pi)) ^ (-(Fintype.card ι : ℝ)) *
        σ ^ (-((Fintype.card ι : ℝ) + 2)) *
        ∫ w in (ball wStar δ)ᶜ,
          (w i - μ i) * h w * Real.exp (-‖w - μ‖ ^ 2 / (2 * σ ^ 2)) ∂volume| ≤
      (Real.sqrt 2 / (Real.sqrt Real.pi * σ)) * s := by
  set d := (Fintype.card ι : ℝ)
  set c := (Real.sqrt (2 * Real.pi)) ^ (-d) * σ ^ (-(d + 2))
  have hc_pos : 0 < c := by dsimp only [c]; positivity
  set c₀ := (Real.sqrt (2 * Real.pi) * σ) ^ (-d)
  have hc_rel : c = (σ ^ 2)⁻¹ * c₀ := by
    dsimp only [c, c₀]
    rw [Real.mul_rpow (Real.sqrt_nonneg _) hσ.le, ← Real.rpow_natCast σ 2,
      ← Real.rpow_neg hσ.le]
    have hpow : σ ^ (-d) * σ ^ (-(2 : ℝ)) = σ ^ (-(d + 2)) := by
      rw [← Real.rpow_add hσ]; congr 1; ring
    calc (Real.sqrt (2 * Real.pi)) ^ (-d) * σ ^ (-(d + 2))
        = (Real.sqrt (2 * Real.pi)) ^ (-d) * (σ ^ (-d) * σ ^ (-(2 : ℝ))) := by rw [hpow]
      _ = σ ^ (-(2 : ℝ)) * ((Real.sqrt (2 * Real.pi)) ^ (-d) * σ ^ (-d)) := by ring
  have hcoord_int : ∫ ε : EuclideanSpace ℝ ι, |ε i| ∂(stdGaussian (EuclideanSpace ℝ ι)) =
      Real.sqrt 2 / Real.sqrt Real.pi := by
    have htoLp_meas : Measurable (WithLp.toLp 2 : (ι → ℝ) → EuclideanSpace ℝ ι) :=
      (MeasurableEquiv.toLp 2 (ι → ℝ)).measurable
    have habs_meas : Measurable (fun ε : EuclideanSpace ℝ ι ↦ |ε i|) := by fun_prop
    rw [← map_pi_eq_stdGaussian,
      integral_map htoLp_meas.aemeasurable habs_meas.aestronglyMeasurable]
    have hmp := measurePreserving_eval (fun _ : ι ↦ gaussianReal 0 1) i
    have hmeas_abs : AEStronglyMeasurable (fun z : ℝ ↦ |z|) (gaussianReal 0 1) :=
      continuous_abs.aestronglyMeasurable
    calc ∫ x : ι → ℝ, |(WithLp.toLp 2 x) i| ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1)
        = ∫ x : ι → ℝ, |x i| ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1) := rfl
      _ = ∫ z : ℝ, |z| ∂((Measure.pi fun _ : ι ↦ gaussianReal 0 1).map (Function.eval i)) :=
          (integral_map hmp.measurable.aemeasurable (hmp.map_eq.symm ▸ hmeas_abs)).symm
      _ = ∫ z : ℝ, |z| ∂(gaussianReal 0 1) := by rw [hmp.map_eq]
      _ = Real.sqrt 2 / Real.sqrt Real.pi := integral_abs_gaussianReal_zero_one_eq_div
  have hdom_eval : ∫ w : EuclideanSpace ℝ ι,
        c₀ * Real.exp (-‖w - μ‖ ^ 2 / (2 * σ ^ 2)) * |w i - μ i| ∂volume =
      σ * (Real.sqrt 2 / Real.sqrt Real.pi) := by
    rw [← gaussianSmooth_eq_integral_volume hσ (fun w ↦ |w i - μ i|) μ, gaussianSmooth_def]
    have hsimp : (fun ε : EuclideanSpace ℝ ι ↦ |(μ + σ • ε) i - μ i|) =
        fun ε : EuclideanSpace ℝ ι ↦ σ * |ε i| := by
      ext ε; simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hσ]
    rw [hsimp, integral_const_mul, hcoord_int]
  have hdom_int : Integrable (fun w : EuclideanSpace ℝ ι ↦
      |w i - μ i| * s * Real.exp (-‖w - μ‖ ^ 2 / (2 * σ ^ 2))) volume := by
    have hi1 := integrable_norm_pow_mul_exp_volume hσ μ 1 (by omega)
    simp only [pow_one] at hi1
    refine (hi1.const_mul s).mono' (by fun_prop) (ae_of_all _ fun w ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_abs, abs_of_nonneg hs, abs_of_pos (Real.exp_pos _)]
    have hproj : |w i - μ i| ≤ ‖w - μ‖ := PiLp.norm_apply_le (w - μ) i
    calc |w i - μ i| * s * Real.exp (-‖w - μ‖ ^ 2 / (2 * σ ^ 2))
        ≤ ‖w - μ‖ * s * Real.exp (-‖w - μ‖ ^ 2 / (2 * σ ^ 2)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hproj hs) (Real.exp_nonneg _)
      _ = s * (‖w - μ‖ * Real.exp (-‖w - μ‖ ^ 2 / (2 * σ ^ 2))) := by ring
  have hset_meas : Measurable fun w : EuclideanSpace ℝ ι ↦
      (w i - μ i) * h w * Real.exp (-‖w - μ‖ ^ 2 / (2 * σ ^ 2)) := by
    have hm1 : Measurable fun w : EuclideanSpace ℝ ι ↦ w i - μ i := by fun_prop
    have hm2 : Measurable fun w : EuclideanSpace ℝ ι ↦ Real.exp (-‖w - μ‖ ^ 2 / (2 * σ ^ 2)) := by
      fun_prop
    exact (hm1.mul hh).mul hm2
  have hset_int : IntegrableOn (fun w : EuclideanSpace ℝ ι ↦
      (w i - μ i) * h w * Real.exp (-‖w - μ‖ ^ 2 / (2 * σ ^ 2))) (ball wStar δ)ᶜ volume := by
    rw [IntegrableOn]
    refine hdom_int.restrict.mono' hset_meas.aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_ball.compl fun w hw ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hbound w hw) (abs_nonneg _)) (Real.exp_nonneg _)
  rw [abs_mul, abs_of_pos hc_pos]
  calc c * |∫ w in (ball wStar δ)ᶜ,
          (w i - μ i) * h w * Real.exp (-‖w - μ‖ ^ 2 / (2 * σ ^ 2)) ∂volume|
      ≤ c * ∫ w in (ball wStar δ)ᶜ,
          |(w i - μ i) * h w * Real.exp (-‖w - μ‖ ^ 2 / (2 * σ ^ 2))| ∂volume :=
        mul_le_mul_of_nonneg_left abs_integral_le_integral_abs hc_pos.le
    _ ≤ c * ∫ w in (ball wStar δ)ᶜ,
          |w i - μ i| * s * Real.exp (-‖w - μ‖ ^ 2 / (2 * σ ^ 2)) ∂volume := by
        refine mul_le_mul_of_nonneg_left (setIntegral_mono_on hset_int.norm hdom_int.integrableOn
          measurableSet_ball.compl fun w hw ↦ ?_) hc_pos.le
        rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hbound w hw) (abs_nonneg _)) (Real.exp_nonneg _)
    _ ≤ c * ∫ w : EuclideanSpace ℝ ι,
          |w i - μ i| * s * Real.exp (-‖w - μ‖ ^ 2 / (2 * σ ^ 2)) ∂volume :=
        mul_le_mul_of_nonneg_left
          (setIntegral_le_integral hdom_int (ae_of_all _ fun w ↦ by positivity)) hc_pos.le
    _ = (σ ^ 2)⁻¹ * s * ∫ w : EuclideanSpace ℝ ι,
          c₀ * Real.exp (-‖w - μ‖ ^ 2 / (2 * σ ^ 2)) * |w i - μ i| ∂volume := by
        rw [hc_rel, ← integral_const_mul, ← integral_const_mul]
        exact integral_congr_ae (ae_of_all _ fun w ↦ by ring)
    _ = (Real.sqrt 2 / (Real.sqrt Real.pi * σ)) * s := by
        rw [hdom_eval]
        have hσ_ne : σ ≠ 0 := hσ.ne'
        have hπ_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
        field_simp
end NoDecidableEq

section WithDecidableEq

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Coordinate directional Stein derivative:** for `0 < σ` and bounded Borel-measurable `h`
(without assuming `h` is differentiable),
`t ↦ gaussianSmooth σ h (μ + t • EuclideanSpace.single i 1)` is differentiable at `0` with
derivative given by the `i`-th coordinate score-kernel integral. -/
theorem hasDerivAt_gaussianSmooth_single_stein {σ B : ℝ} {h : EuclideanSpace ℝ ι → ℝ}
    (hσ : 0 < σ) (hh : Measurable h) (hB : ∀ w : EuclideanSpace ℝ ι, |h w| ≤ B)
    (μ : EuclideanSpace ℝ ι) (i : ι) :
    HasDerivAt (fun t : ℝ ↦ gaussianSmooth σ h (μ + t • EuclideanSpace.single i 1))
      ((Real.sqrt (2 * Real.pi)) ^ (-(Fintype.card ι : ℝ)) *
        σ ^ (-((Fintype.card ι : ℝ) + 2)) *
        ∫ w : EuclideanSpace ℝ ι,
          (w i - μ i) * h w * Real.exp (-‖w - μ‖ ^ 2 / (2 * σ ^ 2)) ∂volume) 0 := by
  let e_i : EuclideanSpace ℝ ι := EuclideanSpace.single i (1 : ℝ)
  have hfderiv := hasFDerivAt_gaussianSmooth_stein hσ hh hB μ
  have hpath : HasDerivAt (fun t : ℝ ↦ μ + t • e_i) e_i 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e_i).const_add μ
  have hf0 : HasFDerivAt (gaussianSmooth σ h)
      (innerSL ℝ (((Real.sqrt (2 * Real.pi)) ^ (-(Fintype.card ι : ℝ)) *
        σ ^ (-((Fintype.card ι : ℝ) + 2))) •
        ∫ w : EuclideanSpace ℝ ι,
          (h w * Real.exp (-‖w - μ‖ ^ 2 / (2 * σ ^ 2))) • (w - μ) ∂volume))
      (μ + (0 : ℝ) • e_i) := by
    rw [zero_smul, add_zero]
    exact hfderiv
  have hcomp := hf0.comp_hasDerivAt (0 : ℝ) hpath
  refine hcomp.congr_deriv ?_
  have hint := integrable_score_smul_exp_volume hσ hh hB μ
  rw [innerSL_apply_apply]
  dsimp only [e_i]
  rw [EuclideanSpace.inner_single_right, one_mul, RCLike.conj_to_real,
    PiLp.smul_apply, smul_eq_mul, eval_integral_score_smul hint i]
end WithDecidableEq
end SteinScoreKernel

/-! ### Quadratic closed-form witnesses and positive-scale sharpness -/

section Witnesses

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Gaussian smoothing of the identity vector field returns `id` at every scale `σ`. -/
@[simp, grind =]
theorem gaussianSmoothGrad_id (σ : ℝ) (μ : E) :
    gaussianSmoothGrad σ (id : E → E) μ = μ := by
  rw [gaussianSmoothGrad_def]
  have hint : Integrable (fun ε : E ↦ σ • ε) (stdGaussian E) :=
    (IsGaussian.integrable_id (μ := stdGaussian E)).smul σ
  simp only [id_eq]
  rw [integral_add (integrable_const μ) hint, integral_const, probReal_univ, one_smul,
    integral_smul, integral_id_stdGaussian, smul_zero, add_zero]

/-- Closed-form Gaussian smoothing of half the squared Euclidean norm:
`gaussianSmooth σ (fun x ↦ ‖x‖ ^ 2 / 2) μ = ‖μ‖ ^ 2 / 2 + finrank ℝ E * σ ^ 2 / 2`. -/
theorem gaussianSmooth_half_norm_sq (σ : ℝ) (μ : E) :
    gaussianSmooth σ (fun x : E ↦ ‖x‖ ^ 2 / 2) μ =
      ‖μ‖ ^ 2 / 2 + (finrank ℝ E : ℝ) * σ ^ 2 / 2 := by
  have hint_in : Integrable (fun ε : E ↦ σ * ⟪μ, ε⟫) (stdGaussian E) :=
    ((innerSL ℝ μ).integrable_comp (IsGaussian.integrable_id (μ := stdGaussian E))).const_mul σ
  have hin0 : ∫ ε : E, σ * ⟪μ, ε⟫ ∂(stdGaussian E) = 0 := by
    have heq : (fun ε : E ↦ ⟪μ, ε⟫) = innerSL ℝ μ := rfl
    rw [integral_const_mul, heq, integral_strongDual_stdGaussian (innerSL ℝ μ), mul_zero]
  have hexp : (fun ε : E ↦ ‖μ + σ • ε‖ ^ 2 / 2) =
      fun ε : E ↦ (‖μ‖ ^ 2 / 2 + σ * ⟪μ, ε⟫) + (σ ^ 2 / 2) * ‖ε‖ ^ 2 := by
    ext ε
    rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have hint_12 : Integrable (fun ε : E ↦ ‖μ‖ ^ 2 / 2 + σ * ⟪μ, ε⟫) (stdGaussian E) :=
    (integrable_const (‖μ‖ ^ 2 / 2)).add hint_in
  have hint_3 : Integrable (fun ε : E ↦ (σ ^ 2 / 2) * ‖ε‖ ^ 2) (stdGaussian E) :=
    integrable_norm_sq_stdGaussian.const_mul (σ ^ 2 / 2)
  rw [gaussianSmooth_def, hexp, integral_add hint_12 hint_3,
    integral_add (integrable_const (‖μ‖ ^ 2 / 2)) hint_in, integral_const, probReal_univ, one_smul,
    hin0, add_zero, integral_const_mul, integral_norm_sq_stdGaussian]
  ring

/-- Sharpness witness: on any nontrivial real inner product space and for any `σ ≠ 0`,
`gaussianSmooth σ (fun x ↦ ‖x‖ ^ 2 / 2) μ` strictly exceeds `‖μ‖ ^ 2 / 2`. -/
theorem lt_gaussianSmooth_half_norm_sq [Nontrivial E] {σ : ℝ} (hσ : σ ≠ 0) (μ : E) :
    ‖μ‖ ^ 2 / 2 < gaussianSmooth σ (fun x : E ↦ ‖x‖ ^ 2 / 2) μ := by
  rw [gaussianSmooth_half_norm_sq]
  have hd : (0 : ℝ) < (finrank ℝ E : ℝ) := Nat.cast_pos.2 finrank_pos
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ
  linarith [mul_pos hd hσ2]
end Witnesses
end PaperLib.Optimization
end
