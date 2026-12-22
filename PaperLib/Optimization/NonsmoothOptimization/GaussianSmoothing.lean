/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.NonsmoothOptimization.WeakConvexity
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.MeasureTheory.Measure.WithDensity

import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Chi.Gaussian
import TauCeti.Probability.Distributions.Chi.Moments
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Distributions.Gaussian.Symmetry

/-!
# Gaussian Smoothing and Zeroth-Order Gradient Estimators

Coordinate-free analytical and probabilistic theory of Nesterov--Spokoiny isotropic Gaussian
smoothing on finite-dimensional real inner product spaces `E`:

1. **Definitions & Lebesgue density bridge**: `stdGaussianDensity`, `gaussianSmoothedFun`,
   `gaussianOnePointEst`, `gaussianTwoPointEst`, and `integral_stdGaussian_eq_volume_integral`.
2. **Standard Gaussian norm moments**: integrability of `‖u‖ ^ k`, first-moment bound `≤ √d`,
   exact second moment `d`, exact fourth moment `d ^ 2 + 2 * d`, and shifted Lipschitz
   integrability.
3. **Regularity & approximation**: Lebesgue convolution formula for `0 < μ`, preservation of
   Lipschitz constants and `ρ`-weak convexity/concavity, and `|μ| * L * √d` uniform approximation.
4. **Differentiability & four gradient formulas**: `ContDiff ℝ 1` smoothness, four equivalent
   gradient representations (Lebesgue kernel integral, raw Stein expectation, one-point estimator,
   two-point estimator), and `(L / μ)`-Lipschitz gradient bound.
5. **Second-moment bounds & bivariate stochastic oracles**: `(d ^ 2 + 2 * d) * L ^ 2` second-moment
   bounds for deterministic estimators, plus unbiasedness and `(d ^ 2 + 2 * d) * M ^ 2`
   second-moment bounds for bivariate random integrands `F : E → Ξ → ℝ`.
6. **Separation witnesses**: on `[Nontrivial E]`, `(‖·‖)` is `1`-Lipschitz and not differentiable
   at `0`, whereas `gaussianSmoothedFun 1 (‖·‖)` is `C^1` everywhere, has zero gradient at `0`,
   and satisfies `0 < gaussianSmoothedFun 1 (‖·‖) 0`.

## Main declarations

* `NonsmoothOptimization.stdGaussianDensity`, `NonsmoothOptimization.gaussianSmoothedFun`,
  `NonsmoothOptimization.gaussianOnePointEst`, `NonsmoothOptimization.gaussianTwoPointEst`.
* `NonsmoothOptimization.integrable_pow_norm_stdGaussian`,
  `NonsmoothOptimization.integral_norm_stdGaussian_le`,
  `NonsmoothOptimization.integral_norm_sq_stdGaussian`,
  `NonsmoothOptimization.integral_norm_pow_four_stdGaussian`.
* `NonsmoothOptimization.gaussianSmoothedFun_eq_volume_integral`,
  `NonsmoothOptimization.lipschitzWith_gaussianSmoothedFun`,
  `NonsmoothOptimization.abs_gaussianSmoothedFun_sub_le`,
  `NonsmoothOptimization.IsWeaklyConvex.gaussianSmoothedFun`,
  `NonsmoothOptimization.IsWeaklyConcave.gaussianSmoothedFun`.
* `NonsmoothOptimization.hasGradientAt_gaussianSmoothedFun`,
  `NonsmoothOptimization.gradient_gaussianSmoothedFun`,
  `NonsmoothOptimization.gradient_gaussianSmoothedFun_eq_volume_integral`,
  `NonsmoothOptimization.gradient_gaussianSmoothedFun_eq_smul_integral`,
  `NonsmoothOptimization.gradient_gaussianSmoothedFun_eq_twoPoint`,
  `NonsmoothOptimization.lipschitzWith_gradient_gaussianSmoothedFun`,
  `NonsmoothOptimization.norm_gradient_gaussianSmoothedFun_le`,
  `NonsmoothOptimization.contDiff_gaussianSmoothedFun`.
* `NonsmoothOptimization.integral_norm_gaussianOnePointEst_sq_le`,
  `NonsmoothOptimization.integral_norm_gaussianTwoPointEst_sq_le`,
  `NonsmoothOptimization.integral_bivariate_onePointEst_eq_gradient_gaussianSmoothedFun`,
  `NonsmoothOptimization.integral_norm_bivariate_onePointEst_sq_le`.
* `NonsmoothOptimization.contDiff_gaussianSmoothedFun_one_norm`,
  `NonsmoothOptimization.gradient_gaussianSmoothedFun_one_norm_zero`,
  `NonsmoothOptimization.gaussianSmoothedFun_one_norm_zero_pos`,
  `NonsmoothOptimization.gaussianSmoothedFun_norm_witness`.

## References

* Spyridon Pougkakiotis, Dionysios S. Kalogerias, *A Zeroth-order Proximal Stochastic Gradient
  Method for Weakly Convex Stochastic Optimization*, arXiv:2205.01633 (2022) (source licensed
  under CC BY 4.0).
-/

public section
noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Module ProbabilityTheory Real Set
  TauCeti.Probability Topology
open scoped ContDiff ENNReal Gradient NNReal RealInnerProductSpace

namespace NonsmoothOptimization

/-! ### 1. Definitions and Basic Properties -/

section DensityDefs

/-- The standard isotropic Gaussian density
`(2 * π) ^ (-(finrank ℝ E : ℝ) / 2) * exp (-‖u‖ ^ 2 / 2)` on a real inner product space `E`.
When `E` is finite-dimensional, this is the Radon--Nikodym density of `stdGaussian E` with respect
to Lebesgue `volume` (and when `E` is zero-dimensional or infinite-dimensional, `finrank ℝ E = 0`).
-/
def stdGaussianDensity (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (u : E) : ℝ :=
  (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) * Real.exp (-‖u‖ ^ 2 / 2)

/-- Function-level unfolding of `stdGaussianDensity`. -/
theorem stdGaussianDensity_def (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    stdGaussianDensity E =
      fun u ↦ (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) * Real.exp (-‖u‖ ^ 2 / 2) := (rfl)

@[simp, grind =]
theorem stdGaussianDensity_apply (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u : E) :
    stdGaussianDensity E u =
      (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) * Real.exp (-‖u‖ ^ 2 / 2) := (rfl)

/-- `stdGaussianDensity E` is strictly positive everywhere. -/
theorem stdGaussianDensity_pos (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u : E) : 0 < stdGaussianDensity E u := by rw [stdGaussianDensity_apply]; positivity

/-- `stdGaussianDensity E` is nonnegative everywhere. -/
theorem stdGaussianDensity_nonneg (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u : E) : 0 ≤ stdGaussianDensity E u := (stdGaussianDensity_pos E u).le

/-- `stdGaussianDensity E` is an even function. -/
theorem stdGaussianDensity_neg (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u : E) : stdGaussianDensity E (-u) = stdGaussianDensity E u := by
  simp [stdGaussianDensity_apply]

/-- Continuity of `stdGaussianDensity E`. -/
@[fun_prop]
theorem continuous_stdGaussianDensity (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    Continuous (stdGaussianDensity E) := by rw [stdGaussianDensity_def]; fun_prop

/-- Measurability of `stdGaussianDensity E` on any topological Borel-compatible space. -/
@[fun_prop]
theorem measurable_stdGaussianDensity (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [OpensMeasurableSpace E] :
    Measurable (stdGaussianDensity E) := (continuous_stdGaussianDensity E).measurable

end DensityDefs

section EstimatorDefs

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- One-point Gaussian zeroth-order gradient estimator
`μ⁻¹ • (f (x + μ • u) - f x) • u` (evaluating to `0` at `μ = 0`). -/
def gaussianOnePointEst (f : E → ℝ) (μ : ℝ) (x u : E) : E :=
  μ⁻¹ • (f (x + μ • u) - f x) • u

/-- Unfolding formula for `gaussianOnePointEst`. -/
theorem gaussianOnePointEst_def (f : E → ℝ) (μ : ℝ) (x u : E) :
    gaussianOnePointEst f μ x u = μ⁻¹ • (f (x + μ • u) - f x) • u := (rfl)

@[simp, grind =]
theorem gaussianOnePointEst_apply (f : E → ℝ) (μ : ℝ) (x u : E) :
    gaussianOnePointEst f μ x u = μ⁻¹ • (f (x + μ • u) - f x) • u := (rfl)

/-- Symmetric two-point Gaussian zeroth-order gradient estimator
`(2 * μ)⁻¹ • (f (x + μ • u) - f (x - μ • u)) • u` (evaluating to `0` at `μ = 0`). -/
def gaussianTwoPointEst (f : E → ℝ) (μ : ℝ) (x u : E) : E :=
  (2 * μ)⁻¹ • (f (x + μ • u) - f (x - μ • u)) • u

/-- Unfolding formula for `gaussianTwoPointEst`. -/
theorem gaussianTwoPointEst_def (f : E → ℝ) (μ : ℝ) (x u : E) :
    gaussianTwoPointEst f μ x u = (2 * μ)⁻¹ • (f (x + μ • u) - f (x - μ • u)) • u := (rfl)

@[simp, grind =]
theorem gaussianTwoPointEst_apply (f : E → ℝ) (μ : ℝ) (x u : E) :
    gaussianTwoPointEst f μ x u = (2 * μ)⁻¹ • (f (x + μ • u) - f (x - μ • u)) • u := (rfl)

/-- The symmetric two-point Gaussian estimator is even in the direction `u`. -/
theorem gaussianTwoPointEst_neg_dir (f : E → ℝ) (μ : ℝ) (x u : E) :
    gaussianTwoPointEst f μ x (-u) = gaussianTwoPointEst f μ x u := by
  simp only [gaussianTwoPointEst_apply, smul_neg, ← sub_eq_add_neg, sub_neg_eq_add]
  rw [← smul_neg, ← neg_smul, neg_sub]

end EstimatorDefs

section SmoothingDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E]

/-- Isotropic Gaussian smoothing `gaussianSmoothedFun μ f x = ∫ u, f (x + μ • u) ∂stdGaussian E`. -/
def gaussianSmoothedFun (μ : ℝ) (f : E → ℝ) (x : E) : ℝ :=
  ∫ u, f (x + μ • u) ∂stdGaussian E

/-- Unfolding formula for `gaussianSmoothedFun`. -/
theorem gaussianSmoothedFun_def (μ : ℝ) (f : E → ℝ) (x : E) :
    gaussianSmoothedFun μ f x = ∫ u, f (x + μ • u) ∂stdGaussian E := (rfl)

@[simp, grind =]
theorem gaussianSmoothedFun_apply (μ : ℝ) (f : E → ℝ) (x : E) :
    gaussianSmoothedFun μ f x = ∫ u, f (x + μ • u) ∂stdGaussian E := (rfl)

/-- Gaussian smoothing at parameter `0` recovers `f` pointwise. -/
@[simp high]
theorem gaussianSmoothedFun_zero (f : E → ℝ) (x : E) :
    gaussianSmoothedFun 0 f x = f x := by simp

/-- Gaussian smoothing preserves constant functions. -/
@[simp high]
theorem gaussianSmoothedFun_const (μ c : ℝ) (x : E) :
    gaussianSmoothedFun μ (fun _ : E ↦ c) x = c := by simp

/-- Gaussian smoothing commutes with negation of the objective. -/
theorem gaussianSmoothedFun_neg_fun (μ : ℝ) (f : E → ℝ) (x : E) :
    gaussianSmoothedFun μ (-f) x = -gaussianSmoothedFun μ f x := by simp [integral_neg]

/-- Gaussian smoothing commutes with scalar multiplication of the objective. -/
theorem gaussianSmoothedFun_smul (μ c : ℝ) (f : E → ℝ) (x : E) :
    gaussianSmoothedFun μ (c • f) x = c * gaussianSmoothedFun μ f x := by simp [integral_const_mul]

/-- Linearity of `gaussianSmoothedFun` under addition of shifted-integrable functions. -/
theorem gaussianSmoothedFun_add {μ : ℝ} {f g : E → ℝ} {x : E}
    (hf : Integrable (fun u ↦ f (x + μ • u)) (stdGaussian E))
    (hg : Integrable (fun u ↦ g (x + μ • u)) (stdGaussian E)) :
    gaussianSmoothedFun μ (f + g) x = gaussianSmoothedFun μ f x + gaussianSmoothedFun μ g x :=
  integral_add hf hg

/-- Linearity of `gaussianSmoothedFun` under subtraction of shifted-integrable functions. -/
theorem gaussianSmoothedFun_sub {μ : ℝ} {f g : E → ℝ} {x : E}
    (hf : Integrable (fun u ↦ f (x + μ • u)) (stdGaussian E))
    (hg : Integrable (fun u ↦ g (x + μ • u)) (stdGaussian E)) :
    gaussianSmoothedFun μ (f - g) x = gaussianSmoothedFun μ f x - gaussianSmoothedFun μ g x :=
  integral_sub hf hg

variable [BorelSpace E]

private lemma integral_neg_stdGaussian {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (g : E → G) : ∫ u, g (-u) ∂stdGaussian E = ∫ u, g u ∂stdGaussian E := by
  let e : E ≃ᵐ E := (LinearIsometryEquiv.neg ℝ (E := E)).toHomeomorph.toMeasurableEquiv
  have hmap : (stdGaussian E).map e = stdGaussian E :=
    stdGaussian_map (LinearIsometryEquiv.neg ℝ (E := E))
  conv_rhs => rw [← hmap, integral_map_equiv]
  rfl

/-- `stdGaussian E` equals Lebesgue `volume` weighted by `stdGaussianDensity E`. -/
theorem stdGaussian_eq_withDensity_stdGaussianDensity :
    stdGaussian E = volume.withDensity fun u ↦ ENNReal.ofReal (stdGaussianDensity E u) :=
  stdGaussian_eq_withDensity_norm E

/-- Bochner expectation under `stdGaussian E` equals Lebesgue integration against
`stdGaussianDensity E`. -/
theorem integral_stdGaussian_eq_volume_integral {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (g : E → F) :
    ∫ u, g u ∂stdGaussian E = ∫ u, stdGaussianDensity E u • g u ∂volume := by
  rw [stdGaussian_eq_withDensity_stdGaussianDensity,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
  dsimp only; rw [ENNReal.toReal_ofReal (stdGaussianDensity_nonneg E u)]

/-- Gaussian smoothing is invariant under negating the smoothing scale `μ`. -/
theorem gaussianSmoothedFun_neg_param (μ : ℝ) (f : E → ℝ) :
    gaussianSmoothedFun (-μ) f = gaussianSmoothedFun μ f := by
  ext x
  rw [gaussianSmoothedFun_def, gaussianSmoothedFun_def,
    ← integral_neg_stdGaussian (fun u ↦ f (x + (-μ) • u))]
  congr 1 with u; rw [smul_neg, neg_smul, neg_neg]

end SmoothingDefs

/-! ### 2. Standard Gaussian Norm Moments and Lipschitz Integrability -/

section NormMoments

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Every natural power `u ↦ ‖u‖ ^ k` is integrable under `stdGaussian E`. -/
theorem integrable_pow_norm_stdGaussian (k : ℕ) :
    Integrable (fun u : E ↦ ‖u‖ ^ k) (stdGaussian E) := by
  have h := integrable_pow_chiMeasure (Module.finrank ℝ E) 1 k
  rwa [← stdGaussian_map_norm E, integrable_map_measure (by fun_prop) (by fun_prop)] at h

private lemma integrable_norm_stdGaussian : Integrable (fun u : E ↦ ‖u‖) (stdGaussian E) := by
  simpa using integrable_pow_norm_stdGaussian (E := E) 1

/-- The expected norm of a standard Gaussian vector is at most `√(finrank ℝ E)`. -/
theorem integral_norm_stdGaussian_le :
    ∫ u : E, ‖u‖ ∂stdGaussian E ≤ Real.sqrt (Module.finrank ℝ E) := by
  have h := integral_id_chiMeasure_le (k := (Module.finrank ℝ E : ℝ)) zero_le_one
  rw [← stdGaussian_map_norm E, integral_map (by fun_prop) (by fun_prop)] at h
  simpa using h

/-- The expected squared norm of a standard Gaussian vector equals `finrank ℝ E`. -/
theorem integral_norm_sq_stdGaussian :
    ∫ u : E, ‖u‖ ^ 2 ∂stdGaussian E = (Module.finrank ℝ E : ℝ) := by
  have h := integral_sq_chiMeasure (Nat.cast_nonneg (Module.finrank ℝ E)) zero_lt_one
  rw [← stdGaussian_map_norm E, integral_map (by fun_prop) (by fun_prop)] at h
  simp

/-- The expected fourth norm power of a standard Gaussian vector equals `d ^ 2 + 2 * d`,
including in dimension `d = 0`. -/
theorem integral_norm_pow_four_stdGaussian :
    ∫ u : E, ‖u‖ ^ 4 ∂stdGaussian E =
      (Module.finrank ℝ E : ℝ) ^ 2 + 2 * (Module.finrank ℝ E : ℝ) := by
  set d := Module.finrank ℝ E
  rw [show ∫ u : E, ‖u‖ ^ 4 ∂stdGaussian E = ∫ x : ℝ, x ^ 4 ∂chiMeasure (d : ℝ) 1 by
    rw [← stdGaussian_map_norm E, integral_map (by fun_prop) (by fun_prop)]]
  rcases Nat.eq_zero_or_pos d with hd | hd
  · simp [hd, chiMeasure_zero zero_lt_one]
  · have hk : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    rw [integral_pow_chiMeasure hk zero_lt_one 4]
    have h2pow : (2 : ℝ) ^ (((4 : ℕ) : ℝ) / 2) = 4 := by
      rw [show ((4 : ℕ) : ℝ) / 2 = (2 : ℝ) by norm_num]; norm_num
    have hshift : ((d : ℝ) + (4 : ℕ)) / 2 = ((d : ℝ) / 2 + 1) + 1 := by push_cast; ring
    have hG : Real.Gamma ((d : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (half_pos hk)).ne'
    rw [one_pow, one_mul, h2pow, hshift, Real.Gamma_add_one (by positivity),
      Real.Gamma_add_one (by positivity)]
    field_simp [hG]; ring

/-- Under `LipschitzWith L f`, the shifted observable `u ↦ f (x + μ • u)` is integrable under
`stdGaussian E`. -/
theorem integrable_comp_add_smul_stdGaussian {f : E → ℝ} {L : ℝ≥0}
    (hf : LipschitzWith L f) (μ : ℝ) (x : E) :
    Integrable (fun u : E ↦ f (x + μ • u)) (stdGaussian E) := by
  refine ((integrable_const |f x|).add
    (integrable_norm_stdGaussian.const_mul ((L : ℝ) * |μ|))).mono'
    (hf.continuous.comp (by fun_prop)).aestronglyMeasurable (Eventually.of_forall fun u ↦ ?_)
  rw [Real.norm_eq_abs]
  have hlip := hf.dist_le_mul (x + μ • u) x
  rw [Real.dist_eq, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs] at hlip
  calc |f (x + μ • u)| = |f x + (f (x + μ • u) - f x)| := by ring_nf
    _ ≤ |f x| + |f (x + μ • u) - f x| := abs_add_le _ _
    _ ≤ |f x| + (L : ℝ) * (|μ| * ‖u‖) := by gcongr
    _ = |f x| + (L : ℝ) * |μ| * ‖u‖ := by ring

/-- Under `LipschitzWith L f`, the vector observable `u ↦ f (x + μ • u) • u` is integrable under
`stdGaussian E`. -/
theorem integrable_comp_add_smul_smul_stdGaussian {f : E → ℝ} {L : ℝ≥0}
    (hf : LipschitzWith L f) (μ : ℝ) (x : E) :
    Integrable (fun u : E ↦ f (x + μ • u) • u) (stdGaussian E) := by
  refine ((integrable_norm_stdGaussian.const_mul |f x|).add
    ((integrable_pow_norm_stdGaussian (E := E) 2).const_mul ((L : ℝ) * |μ|))).mono'
    ((hf.continuous.comp (by fun_prop)).smul continuous_id).aestronglyMeasurable
    (Eventually.of_forall fun u ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs]
  have hlip := hf.dist_le_mul (x + μ • u) x
  rw [Real.dist_eq, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs] at hlip
  have habs : |f (x + μ • u)| ≤ |f x| + (L : ℝ) * (|μ| * ‖u‖) :=
    (by ring_nf : |f (x + μ • u)| = |f x + (f (x + μ • u) - f x)|).trans_le
      ((abs_add_le _ _).trans (by gcongr))
  calc |f (x + μ • u)| * ‖u‖
      ≤ (|f x| + (L : ℝ) * (|μ| * ‖u‖)) * ‖u‖ := mul_le_mul_of_nonneg_right habs (norm_nonneg u)
    _ = |f x| * ‖u‖ + (L : ℝ) * |μ| * ‖u‖ ^ 2 := by ring

end NormMoments

/-! ### 3. Change of Variables, Regularity Preservation, and Uniform Approximation -/

section SmulCLE

private def smulCLE (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (σ : ℝ) (hσ : σ ≠ 0) : E ≃L[ℝ] E :=
  ContinuousLinearEquiv.smulLeft (Units.mk0 σ hσ)

private lemma smulCLE_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (σ : ℝ) (hσ : σ ≠ 0) (u : E) : smulCLE E σ hσ u = σ • u := by
  simp [smulCLE, Units.smul_def]

private lemma smulCLE_symm_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (σ : ℝ) (hσ : σ ≠ 0) (v : E) : (smulCLE E σ hσ).symm v = σ⁻¹ • v := by
  apply (smulCLE E σ hσ).injective
  rw [ContinuousLinearEquiv.apply_symm_apply, smulCLE_apply, smul_inv_smul₀ hσ]

private lemma det_smulCLE (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    {σ : ℝ} (hσ : 0 < σ) :
    |(LinearMap.det (smulCLE E σ hσ.ne' : E →ₗ[ℝ] E))⁻¹| = σ ^ (-(Module.finrank ℝ E : ℝ)) := by
  have hlin : (smulCLE E σ hσ.ne' : E →ₗ[ℝ] E) = σ • LinearMap.id := by
    ext u; exact smulCLE_apply σ hσ.ne' u
  rw [hlin, LinearMap.det_smul, LinearMap.det_id, mul_one, abs_inv,
    abs_of_pos (pow_pos hσ _), ← Real.rpow_natCast, ← Real.rpow_neg hσ.le]

end SmulCLE

section Regularity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma map_add_smul_stdGaussian {σ : ℝ} (hσ : 0 < σ) (x : E) :
    (stdGaussian E).map (fun u ↦ x + σ • u) =
      volume.withDensity fun v ↦ ENNReal.ofReal
        (σ ^ (-(Module.finrank ℝ E : ℝ)) * stdGaussianDensity E (σ⁻¹ • (v - x))) := by
  have hfun : (fun u : E ↦ x + σ • u) = fun u ↦ x + smulCLE E σ hσ.ne' u := by
    ext u; rw [smulCLE_apply]
  rw [stdGaussian_eq_withDensity_stdGaussianDensity, hfun,
    Measure.map_affine_withDensity volume (smulCLE E σ hσ.ne') x]
  refine withDensity_congr_ae (Eventually.of_forall fun v ↦ ?_)
  dsimp only
  rw [det_smulCLE E hσ, smulCLE_symm_apply, ← ENNReal.ofReal_mul (by positivity)]

private lemma integral_add_smul_stdGaussian_eq_volume {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {σ : ℝ} (hσ : 0 < σ) (g : E → G) (x : E) :
    ∫ u, g (x + σ • u) ∂stdGaussian E =
      σ ^ (-(Module.finrank ℝ E : ℝ)) •
        ∫ v : E, stdGaussianDensity E (σ⁻¹ • (v - x)) • g v ∂volume := by
  let e : E ≃ᵐ E :=
    (smulCLE E σ hσ.ne').toHomeomorph.toMeasurableEquiv.trans (MeasurableEquiv.addLeft x)
  have he : (⇑e : E → E) = fun u ↦ x + σ • u := by ext u; simp [e, smulCLE_apply]
  have hmap : (stdGaussian E).map e =
      volume.withDensity fun v ↦ ENNReal.ofReal
        (σ ^ (-(Module.finrank ℝ E : ℝ)) * stdGaussianDensity E (σ⁻¹ • (v - x))) := by
    rw [he, map_add_smul_stdGaussian hσ x]
  calc ∫ u, g (x + σ • u) ∂stdGaussian E
      = ∫ u, g (e u) ∂stdGaussian E := by simp [he]
    _ = ∫ v, g v ∂(stdGaussian E).map e := (integral_map_equiv e g).symm
    _ = ∫ v, (σ ^ (-(Module.finrank ℝ E : ℝ)) * stdGaussianDensity E (σ⁻¹ • (v - x))) • g v
          ∂volume := by
        rw [hmap, integral_withDensity_eq_integral_toReal_smul (by fun_prop)
          (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
        refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
        dsimp only
        rw [ENNReal.toReal_ofReal (mul_nonneg (by positivity) (stdGaussianDensity_nonneg E _))]
    _ = σ ^ (-(Module.finrank ℝ E : ℝ)) •
          ∫ v, stdGaussianDensity E (σ⁻¹ • (v - x)) • g v ∂volume := by
        simp_rw [mul_smul]; exact integral_smul _ _

private lemma integrable_stdGaussianDensity_smul_volume_iff {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {σ : ℝ} (hσ : 0 < σ) {g : E → G} (x : E) :
    Integrable (fun v : E ↦ stdGaussianDensity E (σ⁻¹ • (v - x)) • g v) volume ↔
      Integrable (fun u : E ↦ g (x + σ • u)) (stdGaussian E) := by
  let e : E ≃ᵐ E :=
    (smulCLE E σ hσ.ne').toHomeomorph.toMeasurableEquiv.trans (MeasurableEquiv.addLeft x)
  have he : (⇑e : E → E) = fun u ↦ x + σ • u := by ext u; simp [e, smulCLE_apply]
  have hmap : (stdGaussian E).map e =
      volume.withDensity fun v ↦ ENNReal.ofReal
        (σ ^ (-(Module.finrank ℝ E : ℝ)) * stdGaussianDensity E (σ⁻¹ • (v - x))) := by
    rw [he, map_add_smul_stdGaussian hσ x]
  have hc : σ ^ (-(Module.finrank ℝ E : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hσ _).ne'
  rw [show (fun u : E ↦ g (x + σ • u)) = g ∘ e by ext u; simp [he],
    ← integrable_map_equiv e g, hmap,
    integrable_withDensity_iff_integrable_smul' (by fun_prop)
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  have hcongr : (fun v : E ↦ (ENNReal.ofReal
      (σ ^ (-(Module.finrank ℝ E : ℝ)) * stdGaussianDensity E (σ⁻¹ • (v - x)))).toReal • g v) =
      fun v : E ↦ σ ^ (-(Module.finrank ℝ E : ℝ)) •
        (stdGaussianDensity E (σ⁻¹ • (v - x)) • g v) := by
    ext v
    rw [ENNReal.toReal_ofReal (mul_nonneg (by positivity) (stdGaussianDensity_nonneg E _)),
      mul_smul]
  rw [hcongr, integrable_fun_smul_iff hc]

/-- **Lebesgue convolution representation of Gaussian smoothing** for `0 < μ` (including dimension
zero). -/
theorem gaussianSmoothedFun_eq_volume_integral {μ : ℝ} (hμ : 0 < μ) (f : E → ℝ) (x : E) :
    gaussianSmoothedFun μ f x =
      μ ^ (-(Module.finrank ℝ E : ℝ)) *
        ∫ v : E, stdGaussianDensity E (μ⁻¹ • (v - x)) * f v ∂volume := by
  simpa [gaussianSmoothedFun_def, smul_eq_mul] using
    integral_add_smul_stdGaussian_eq_volume hμ f x

/-- Gaussian smoothing preserves any global Lipschitz constant `L`. -/
theorem lipschitzWith_gaussianSmoothedFun {f : E → ℝ} {L : ℝ≥0}
    (hf : LipschitzWith L f) (μ : ℝ) :
    LipschitzWith L (gaussianSmoothedFun μ f) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.dist_eq, dist_eq_norm, gaussianSmoothedFun_def, gaussianSmoothedFun_def,
    ← integral_sub (integrable_comp_add_smul_stdGaussian hf μ x)
      (integrable_comp_add_smul_stdGaussian hf μ y), ← Real.norm_eq_abs]
  calc ‖∫ u, (f (x + μ • u) - f (y + μ • u)) ∂stdGaussian E‖
      ≤ ∫ u, ‖f (x + μ • u) - f (y + μ • u)‖ ∂stdGaussian E := norm_integral_le_integral_norm _
    _ ≤ ∫ _ : E, (L : ℝ) * ‖x - y‖ ∂stdGaussian E :=
        integral_mono
          ((integrable_comp_add_smul_stdGaussian hf μ x).sub
            (integrable_comp_add_smul_stdGaussian hf μ y)).norm
          (integrable_const _) fun u ↦ by
            simpa [Real.dist_eq, dist_eq_norm, add_sub_add_right_eq_sub] using
              hf.dist_le_mul (x + μ • u) (y + μ • u)
    _ = (L : ℝ) * ‖x - y‖ := by simp

/-- Uniform approximation bound `|gaussianSmoothedFun μ f x - f x| ≤ |μ| * L * √(finrank ℝ E)` for
`L`-Lipschitz `f`. -/
theorem abs_gaussianSmoothedFun_sub_le {f : E → ℝ} {L : ℝ≥0}
    (hf : LipschitzWith L f) (μ : ℝ) (x : E) :
    |gaussianSmoothedFun μ f x - f x| ≤ |μ| * (L : ℝ) * Real.sqrt (Module.finrank ℝ E) := by
  have hfx : f x = ∫ _ : E, f x ∂stdGaussian E := by simp
  rw [gaussianSmoothedFun_def]
  conv_lhs => rw [hfx]
  rw [← integral_sub (integrable_comp_add_smul_stdGaussian hf μ x) (integrable_const (f x)),
    ← Real.norm_eq_abs]
  calc ‖∫ u, (f (x + μ • u) - f x) ∂stdGaussian E‖
      ≤ ∫ u, ‖f (x + μ • u) - f x‖ ∂stdGaussian E := norm_integral_le_integral_norm _
    _ ≤ ∫ u : E, (|μ| * (L : ℝ)) * ‖u‖ ∂stdGaussian E := by
        refine integral_mono
          ((integrable_comp_add_smul_stdGaussian hf μ x).sub (integrable_const (f x))).norm
          (integrable_norm_stdGaussian.const_mul _) fun u ↦ ?_
        have h := hf.dist_le_mul (x + μ • u) x
        rw [Real.dist_eq, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs] at h
        rw [Real.norm_eq_abs]; linarith
    _ = |μ| * (L : ℝ) * ∫ u : E, ‖u‖ ∂stdGaussian E := integral_const_mul _ _
    _ ≤ |μ| * (L : ℝ) * Real.sqrt (Module.finrank ℝ E) :=
        mul_le_mul_of_nonneg_left integral_norm_stdGaussian_le (by positivity)

/-- Uniform approximation bound for nonnegative smoothing scale `0 ≤ μ`. -/
theorem abs_gaussianSmoothedFun_sub_le_of_nonneg {f : E → ℝ} {L : ℝ≥0}
    (hf : LipschitzWith L f) {μ : ℝ} (hμ : 0 ≤ μ) (x : E) :
    |gaussianSmoothedFun μ f x - f x| ≤ μ * (L : ℝ) * Real.sqrt (Module.finrank ℝ E) := by
  simpa [abs_of_nonneg hμ] using abs_gaussianSmoothedFun_sub_le hf μ x

/-- Gaussian smoothing preserves `ρ`-weak convexity for Lipschitz functions. -/
theorem IsWeaklyConvex.gaussianSmoothedFun {f : E → ℝ} {ρ : ℝ} {L : ℝ≥0}
    (hwc : IsWeaklyConvex ρ f) (hf : LipschitzWith L f) (μ : ℝ) :
    IsWeaklyConvex ρ (NonsmoothOptimization.gaussianSmoothedFun μ f) := by
  rw [isWeaklyConvex_iff_secant] at hwc ⊢
  intro x y a b ha hb hab
  have hpt : ∀ u : E, f ((a • x + b • y) + μ • u) ≤
      a * f (x + μ • u) + b * f (y + μ • u) + (ρ / 2) * a * b * ‖x - y‖ ^ 2 := fun u ↦ by
    have h := hwc (x + μ • u) (y + μ • u) ha hb hab
    have hcombo : a • (x + μ • u) + b • (y + μ • u) = (a • x + b • y) + μ • u := by
      rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hab, one_smul]
    rwa [hcombo, add_sub_add_right_eq_sub] at h
  have hint_x := integrable_comp_add_smul_stdGaussian hf μ x
  have hint_y := integrable_comp_add_smul_stdGaussian hf μ y
  have hint_xy := integrable_comp_add_smul_stdGaussian hf μ (a • x + b • y)
  have hint_ab : Integrable (fun u : E ↦ a * f (x + μ • u) + b * f (y + μ • u)) (stdGaussian E) :=
    (hint_x.const_mul a).fun_add (hint_y.const_mul b)
  have hint_le := integral_mono hint_xy (hint_ab.fun_add (integrable_const _)) hpt
  rw [integral_add hint_ab (integrable_const _),
    integral_add (hint_x.const_mul a) (hint_y.const_mul b),
    integral_const_mul, integral_const_mul, integral_const, probReal_univ, smul_eq_mul,
    one_mul] at hint_le
  simpa [gaussianSmoothedFun_def] using hint_le

/-- Gaussian smoothing preserves `ρ`-weak concavity for Lipschitz functions. -/
theorem IsWeaklyConcave.gaussianSmoothedFun {f : E → ℝ} {ρ : ℝ} {L : ℝ≥0}
    (hwcc : IsWeaklyConcave ρ f) (hf : LipschitzWith L f) (μ : ℝ) :
    IsWeaklyConcave ρ (NonsmoothOptimization.gaussianSmoothedFun μ f) := by
  rw [isWeaklyConcave_iff] at hwcc ⊢
  have h := hwcc.gaussianSmoothedFun hf.neg μ
  rwa [show NonsmoothOptimization.gaussianSmoothedFun μ (-f) =
    -NonsmoothOptimization.gaussianSmoothedFun μ f by
      ext x; exact gaussianSmoothedFun_neg_fun μ f x] at h

end Regularity

/-! ### 4. Differentiability, Four Gradient Characterizations, and Gradient Smoothness -/

section GradientCalculus

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [MeasurableSpace E] [BorelSpace E] in
private lemma hasFDerivAt_stdGaussianDensity_kernel (μ : ℝ) (f : E → ℝ) (v x : E) :
    HasFDerivAt (fun z : E ↦ stdGaussianDensity E (μ⁻¹ • (v - z)) * f v)
      (InnerProductSpace.toDual ℝ E
        ((μ ^ 2)⁻¹ • (f v * stdGaussianDensity E (μ⁻¹ • (v - x))) • (v - x))) x := by
  have h1 : HasFDerivAt (fun z : E ↦ μ⁻¹ • (v - z))
      (-(μ⁻¹ • ContinuousLinearMap.id ℝ E)) x := by
    convert ((hasFDerivAt_const (𝕜 := ℝ) v x).sub (hasFDerivAt_id (𝕜 := ℝ) x)).const_smul μ⁻¹
      using 1
    · ext z; simp
    · simp
  have h2 := h1.norm_sq.const_mul (-1 / 2 : ℝ)
  have h3 := (Real.hasDerivAt_exp (-1 / 2 * ‖μ⁻¹ • (v - x)‖ ^ 2)).comp_hasFDerivAt x h2
  have h4 := (h3.const_mul ((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2))).mul_const (f v)
  have h5 : HasFDerivAt (fun z : E ↦ stdGaussianDensity E (μ⁻¹ • (v - z)) * f v) _ x :=
    h4.congr_of_eventuallyEq (Eventually.of_forall fun z : E ↦ by
      simp only [stdGaussianDensity_apply, Function.comp_apply]
      rw [show -‖μ⁻¹ • (v - z)‖ ^ 2 / 2 = -1 / 2 * ‖μ⁻¹ • (v - z)‖ ^ 2 by ring])
  refine h5.congr_fderiv ?_
  ext w
  simp only [smul_apply, ContinuousLinearMap.comp_apply, neg_apply, ContinuousLinearMap.id_apply,
    toDual_apply_apply, innerSL_apply_apply, real_inner_smul_left, inner_neg_right,
    real_inner_smul_right, stdGaussianDensity_apply, smul_eq_mul]
  rw [show -1 / 2 * ‖μ⁻¹ • (v - x)‖ ^ 2 = -‖μ⁻¹ • (v - x)‖ ^ 2 / 2 by ring]
  ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma stdGaussianDensity_ball_le {μ : ℝ} (hμ : 0 < μ) {x₀ x : E}
    (hx : x ∈ Metric.ball x₀ 1) (v : E) :
    stdGaussianDensity E (μ⁻¹ • (v - x)) ≤
      Real.exp (1 / (2 * μ ^ 2)) *
        stdGaussianDensity E ((Real.sqrt 2 * μ)⁻¹ • (v - x₀)) := by
  have hx1 : ‖x - x₀‖ ≤ 1 := by simpa [dist_eq_norm] using (mem_ball.mp hx).le
  have htri : ‖v - x₀‖ ≤ ‖v - x‖ + ‖x - x₀‖ := by
    simpa [sub_add_sub_cancel] using norm_add_le (v - x) (x - x₀)
  have htri_sq : ‖v - x₀‖ ^ 2 ≤ (‖v - x‖ + ‖x - x₀‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hx_sq : ‖x - x₀‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (x - x₀)]
  have hsq : ‖v - x₀‖ ^ 2 ≤ 2 * ‖v - x‖ ^ 2 + 2 := by
    nlinarith [sq_nonneg (‖v - x‖ - ‖x - x₀‖)]
  have hexp_le : -‖μ⁻¹ • (v - x)‖ ^ 2 / 2 ≤
      1 / (2 * μ ^ 2) + (-‖(Real.sqrt 2 * μ)⁻¹ • (v - x₀)‖ ^ 2 / 2) := by
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow,
      sq_abs, sq_abs, inv_pow, inv_pow, mul_pow, Real.sq_sqrt (by norm_num)]
    have hμ2 : 0 < μ ^ 2 := sq_pos_of_pos hμ
    rw [show -((μ ^ 2)⁻¹ * ‖v - x‖ ^ 2) / 2 = -(‖v - x‖ ^ 2) / (2 * μ ^ 2) by field_simp,
      show -((2 * μ ^ 2)⁻¹ * ‖v - x₀‖ ^ 2) / 2 = -(‖v - x₀‖ ^ 2) / (4 * μ ^ 2) by
        field_simp; ring,
      show (1 : ℝ) / (2 * μ ^ 2) + -(‖v - x₀‖ ^ 2) / (4 * μ ^ 2) =
        (2 - ‖v - x₀‖ ^ 2) / (4 * μ ^ 2) by field_simp; ring,
      show -(‖v - x‖ ^ 2) / (2 * μ ^ 2) = (-2 * ‖v - x‖ ^ 2) / (4 * μ ^ 2) by field_simp; ring]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  rw [stdGaussianDensity_apply, stdGaussianDensity_apply]
  calc (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) * Real.exp (-‖μ⁻¹ • (v - x)‖ ^ 2 / 2)
      ≤ (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
          Real.exp (1 / (2 * μ ^ 2) + (-‖(Real.sqrt 2 * μ)⁻¹ • (v - x₀)‖ ^ 2 / 2)) := by gcongr
    _ = Real.exp (1 / (2 * μ ^ 2)) *
          ((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
            Real.exp (-‖(Real.sqrt 2 * μ)⁻¹ • (v - x₀)‖ ^ 2 / 2)) := by rw [Real.exp_add]; ring

private lemma hasGradientAt_gaussianSmoothedFun_volume {f : E → ℝ} {L : ℝ≥0}
    (hf : LipschitzWith L f) {μ : ℝ} (hμ : 0 < μ) (x₀ : E) :
    HasGradientAt (gaussianSmoothedFun μ f)
      (μ ^ (-((Module.finrank ℝ E : ℝ) + 2)) •
        ∫ v : E, (f v * stdGaussianDensity E (μ⁻¹ • (v - x₀))) • (v - x₀) ∂volume) x₀ := by
  let σ : ℝ := Real.sqrt 2 * μ
  have hσ : 0 < σ := by positivity
  let F : E → E → ℝ := fun x v ↦ stdGaussianDensity E (μ⁻¹ • (v - x)) * f v
  let G : E → E → E := fun x v ↦
    (μ ^ 2)⁻¹ • (f v * stdGaussianDensity E (μ⁻¹ • (v - x))) • (v - x)
  let F' : E → E → (E →L[ℝ] ℝ) := fun x v ↦ InnerProductSpace.toDual ℝ E (G x v)
  let hdom : E → ℝ := fun v ↦
    (μ ^ 2)⁻¹ * Real.exp (1 / (2 * μ ^ 2)) * (|f x₀| + (L : ℝ) * ‖v - x₀‖) * (‖v - x₀‖ + 1)
  let bound : E → ℝ := fun v ↦ stdGaussianDensity E (σ⁻¹ • (v - x₀)) * hdom v
  have hF_meas : ∀ᶠ x in 𝓝 x₀, AEStronglyMeasurable (F x) volume :=
    Eventually.of_forall fun x ↦
      (((continuous_stdGaussianDensity E).comp
        (by fun_prop)).mul hf.continuous).aestronglyMeasurable
  have hF_int : Integrable (F x₀) volume := by
    have h := (integrable_stdGaussianDensity_smul_volume_iff hμ (g := f) x₀).2
      (integrable_comp_add_smul_stdGaussian hf μ x₀)
    simpa [F, smul_eq_mul] using h
  have hG_cont : Continuous (G x₀) :=
    continuous_const.smul ((hf.continuous.mul ((continuous_stdGaussianDensity E).comp
      (by fun_prop))).smul (continuous_id.sub continuous_const))
  have hF'_meas : AEStronglyMeasurable (F' x₀) volume :=
    ((InnerProductSpace.toDual ℝ E).continuous.comp hG_cont).aestronglyMeasurable
  have h_bound_pt : ∀ v : E, ∀ x ∈ Metric.ball x₀ 1, ‖F' x v‖ ≤ bound v := fun v x hx ↦ by
    rw [(InnerProductSpace.toDual ℝ E).norm_map (G x v)]
    have hfv : |f v| ≤ |f x₀| + (L : ℝ) * ‖v - x₀‖ := by
      have hlip := hf.dist_le_mul v x₀
      rw [Real.dist_eq, dist_eq_norm] at hlip
      exact (by ring_nf : |f v| = |f x₀ + (f v - f x₀)|).trans_le
        ((abs_add_le _ _).trans (by gcongr))
    have hvx : ‖v - x‖ ≤ ‖v - x₀‖ + 1 := by
      have hx1 : ‖x₀ - x‖ ≤ 1 := by simpa [dist_eq_norm] using (mem_ball'.mp hx).le
      calc ‖v - x‖ = ‖(v - x₀) + (x₀ - x)‖ := by rw [sub_add_sub_cancel]
        _ ≤ ‖v - x₀‖ + ‖x₀ - x‖ := norm_add_le _ _
        _ ≤ ‖v - x₀‖ + 1 := by gcongr
    have hdens := stdGaussianDensity_ball_le hμ hx v
    have hG_norm : ‖G x v‖ =
        (μ ^ 2)⁻¹ * (|f v| * stdGaussianDensity E (μ⁻¹ • (v - x))) * ‖v - x‖ := by
      simp only [G, norm_smul, Real.norm_eq_abs, abs_inv, abs_pow, abs_of_pos hμ, abs_mul,
        abs_of_pos (stdGaussianDensity_pos E _)]; ring
    have hd1 : 0 ≤ stdGaussianDensity E (μ⁻¹ • (v - x)) := stdGaussianDensity_nonneg E _
    have hd2 : 0 ≤ stdGaussianDensity E (σ⁻¹ • (v - x₀)) := stdGaussianDensity_nonneg E _
    rw [hG_norm]
    calc (μ ^ 2)⁻¹ * (|f v| * stdGaussianDensity E (μ⁻¹ • (v - x))) * ‖v - x‖
        ≤ (μ ^ 2)⁻¹ * ((|f x₀| + (L : ℝ) * ‖v - x₀‖) *
            (Real.exp (1 / (2 * μ ^ 2)) * stdGaussianDensity E (σ⁻¹ • (v - x₀)))) *
            (‖v - x₀‖ + 1) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left
            (mul_le_mul hfv hdens hd1 (by positivity)) (by positivity)) hvx (norm_nonneg _)
            (by positivity)
      _ = bound v := by dsimp only [bound, hdom]; ring
  have hbound_int : Integrable bound volume := by
    rw [show bound = fun v ↦ stdGaussianDensity E (σ⁻¹ • (v - x₀)) • hdom v from rfl,
      integrable_stdGaussianDensity_smul_volume_iff hσ x₀]
    set c₀ := (μ ^ 2)⁻¹ * Real.exp (1 / (2 * μ ^ 2))
    rw [show (fun u : E ↦ hdom (x₀ + σ • u)) = fun u ↦
        (c₀ * |f x₀|) + (c₀ * (|f x₀| * σ + (L : ℝ) * σ)) * ‖u‖ +
          (c₀ * (L : ℝ) * σ ^ 2) * ‖u‖ ^ 2 by
      ext u; simp only [hdom, c₀, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos hσ]; ring]
    exact ((integrable_const _).fun_add (integrable_norm_stdGaussian.const_mul _)).fun_add
      ((integrable_pow_norm_stdGaussian (E := E) 2).const_mul _)
  have hparam := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (Metric.ball_mem_nhds x₀ zero_lt_one) hF_meas hF_int hF'_meas
    (Eventually.of_forall h_bound_pt) hbound_int
    (Eventually.of_forall fun v x _ ↦ hasFDerivAt_stdGaussianDensity_kernel μ f v x)
  have hG_int : Integrable (G x₀) volume :=
    hbound_int.mono' hG_cont.aestronglyMeasurable (Eventually.of_forall fun v ↦ by
      rw [← (InnerProductSpace.toDual ℝ E).norm_map (G x₀ v)]
      exact h_bound_pt v x₀ (Metric.mem_ball_self zero_lt_one))
  have hcomm : ∫ v, F' x₀ v ∂volume = InnerProductSpace.toDual ℝ E (∫ v, G x₀ v ∂volume) :=
    ContinuousLinearMap.integral_comp_comm
      (InnerProductSpace.toDual ℝ E).toLinearIsometry.toContinuousLinearMap hG_int
  have hfun_eq : gaussianSmoothedFun μ f =
      fun x ↦ μ ^ (-(Module.finrank ℝ E : ℝ)) * ∫ v : E, F x v ∂volume :=
    funext fun x ↦ gaussianSmoothedFun_eq_volume_integral hμ f x
  have hsmul := hparam.const_mul (μ ^ (-(Module.finrank ℝ E : ℝ)))
  rw [← hfun_eq, hcomm] at hsmul
  rw [hasGradientAt_iff_hasFDerivAt]
  refine hsmul.congr_fderiv ?_
  rw [← map_smul]; congr 1
  rw [show ∫ v : E, G x₀ v ∂volume =
      (μ ^ 2)⁻¹ • ∫ v : E, (f v * stdGaussianDensity E (μ⁻¹ • (v - x₀))) • (v - x₀) ∂volume from
    integral_smul _ _, smul_smul]
  congr 1
  rw [show (μ ^ 2)⁻¹ = μ ^ (-2 : ℝ) by
    rw [← Real.rpow_natCast μ 2, Nat.cast_ofNat, ← Real.rpow_neg hμ.le], ← Real.rpow_add hμ]
  congr 1; ring

private lemma volume_grad_eq_smul_integral {μ : ℝ} (hμ : 0 < μ) (f : E → ℝ) (x : E) :
    μ ^ (-((Module.finrank ℝ E : ℝ) + 2)) •
        ∫ v : E, (f v * stdGaussianDensity E (μ⁻¹ • (v - x))) • (v - x) ∂volume =
      μ⁻¹ • ∫ u : E, f (x + μ • u) • u ∂stdGaussian E := by
  have hcov := integral_add_smul_stdGaussian_eq_volume hμ
    (fun v : E ↦ f v • (μ⁻¹ • (v - x))) x
  have hlhs : (∫ u : E, f (x + μ • u) • (μ⁻¹ • ((x + μ • u) - x)) ∂stdGaussian E) =
      ∫ u : E, f (x + μ • u) • u ∂stdGaussian E := by
    congr 1 with u; rw [add_sub_cancel_left, inv_smul_smul₀ hμ.ne']
  have hrhs : (∫ v : E, stdGaussianDensity E (μ⁻¹ • (v - x)) • (f v • (μ⁻¹ • (v - x))) ∂volume) =
      μ⁻¹ • ∫ v : E, (f v * stdGaussianDensity E (μ⁻¹ • (v - x))) • (v - x) ∂volume := by
    rw [← integral_smul]; congr 1 with v; rw [smul_smul, smul_smul, smul_smul]; congr 1; ring
  rw [hlhs, hrhs, smul_smul] at hcov
  rw [hcov, smul_smul]; congr 1
  rw [← Real.rpow_neg_one μ, ← Real.rpow_add hμ, ← Real.rpow_add hμ]; congr 1; ring

private lemma onePoint_integral_eq_smul_integral {f : E → ℝ} {L : ℝ≥0}
    (hf : LipschitzWith L f) (μ : ℝ) (x : E) :
    ∫ u : E, gaussianOnePointEst f μ x u ∂stdGaussian E =
      μ⁻¹ • ∫ u : E, f (x + μ • u) • u ∂stdGaussian E := by
  have hrew : (fun u : E ↦ gaussianOnePointEst f μ x u) =
      fun u : E ↦ μ⁻¹ • (f (x + μ • u) • u - f x • u) := by
    ext u; rw [gaussianOnePointEst_apply, sub_smul]
  have hid_smul : Integrable (fun u : E ↦ f x • u) (stdGaussian E) :=
    (IsGaussian.integrable_id (μ := stdGaussian E)).smul (f x)
  rw [hrew, integral_smul,
    integral_sub (integrable_comp_add_smul_smul_stdGaussian hf μ x) hid_smul,
    integral_smul, integral_id_stdGaussian, smul_zero, sub_zero]

private lemma twoPoint_integral_eq_smul_integral {f : E → ℝ} {L : ℝ≥0}
    (hf : LipschitzWith L f) {μ : ℝ} (hμ : μ ≠ 0) (x : E) :
    ∫ u : E, gaussianTwoPointEst f μ x u ∂stdGaussian E =
      μ⁻¹ • ∫ u : E, f (x + μ • u) • u ∂stdGaussian E := by
  have hneg_int : ∫ u : E, f (x - μ • u) • u ∂stdGaussian E =
      -∫ u : E, f (x + μ • u) • u ∂stdGaussian E := by
    rw [← integral_neg_stdGaussian (fun u ↦ f (x - μ • u) • u)]
    simp only [smul_neg, sub_neg_eq_add, integral_neg]
  have hrew : (fun u : E ↦ gaussianTwoPointEst f μ x u) =
      fun u : E ↦ (2 * μ)⁻¹ • (f (x + μ • u) • u - f (x - μ • u) • u) := by
    ext u; rw [gaussianTwoPointEst_apply, sub_smul]
  have hint_minus : Integrable (fun u : E ↦ f (x - μ • u) • u) (stdGaussian E) := by
    simpa [sub_eq_add_neg, neg_smul] using integrable_comp_add_smul_smul_stdGaussian hf (-μ) x
  rw [hrew, integral_smul,
    integral_sub (integrable_comp_add_smul_smul_stdGaussian hf μ x) hint_minus,
    hneg_int, sub_neg_eq_add, ← two_smul ℝ, smul_smul]
  congr 1; field_simp [hμ]

/-- **HasGradientAt for Gaussian smoothing** via the centered one-point estimator. -/
theorem hasGradientAt_gaussianSmoothedFun {f : E → ℝ} {L : ℝ≥0}
    (hf : LipschitzWith L f) {μ : ℝ} (hμ : 0 < μ) (x : E) :
    HasGradientAt (gaussianSmoothedFun μ f)
      (∫ u : E, gaussianOnePointEst f μ x u ∂stdGaussian E) x := by
  rw [onePoint_integral_eq_smul_integral hf μ x, ← volume_grad_eq_smul_integral hμ f x]
  exact hasGradientAt_gaussianSmoothedFun_volume hf hμ x

/-- **Gradient Characterization 1 (Lebesgue kernel integral)** of `∇ (gaussianSmoothedFun μ f) x`
for `0 < μ` and `L`-Lipschitz `f`. -/
theorem gradient_gaussianSmoothedFun_eq_volume_integral {f : E → ℝ} {L : ℝ≥0}
    (hf : LipschitzWith L f) {μ : ℝ} (hμ : 0 < μ) (x : E) :
    ∇ (gaussianSmoothedFun μ f) x =
      μ ^ (-((Module.finrank ℝ E : ℝ) + 2)) •
        ∫ v : E, (f v * stdGaussianDensity E (μ⁻¹ • (v - x))) • (v - x) ∂volume :=
  (hasGradientAt_gaussianSmoothedFun_volume hf hμ x).gradient

/-- **Gradient Characterization 2 (raw Stein expectation)**:
`∇ (gaussianSmoothedFun μ f) x = μ⁻¹ • ∫ u, f (x + μ • u) • u ∂stdGaussian E`. -/
theorem gradient_gaussianSmoothedFun_eq_smul_integral {f : E → ℝ} {L : ℝ≥0}
    (hf : LipschitzWith L f) {μ : ℝ} (hμ : 0 < μ) (x : E) :
    ∇ (gaussianSmoothedFun μ f) x = μ⁻¹ • ∫ u : E, f (x + μ • u) • u ∂stdGaussian E := by
  rw [gradient_gaussianSmoothedFun_eq_volume_integral hf hμ x, volume_grad_eq_smul_integral hμ f x]

/-- **Gradient Characterization 3 (centered one-point estimator)**:
`∇ (gaussianSmoothedFun μ f) x = ∫ u, gaussianOnePointEst f μ x u ∂stdGaussian E`. -/
theorem gradient_gaussianSmoothedFun {f : E → ℝ} {L : ℝ≥0}
    (hf : LipschitzWith L f) {μ : ℝ} (hμ : 0 < μ) (x : E) :
    ∇ (gaussianSmoothedFun μ f) x = ∫ u : E, gaussianOnePointEst f μ x u ∂stdGaussian E :=
  (hasGradientAt_gaussianSmoothedFun hf hμ x).gradient

/-- **Gradient Characterization 4 (symmetric two-point estimator)**:
`∇ (gaussianSmoothedFun μ f) x = ∫ u, gaussianTwoPointEst f μ x u ∂stdGaussian E`. -/
theorem gradient_gaussianSmoothedFun_eq_twoPoint {f : E → ℝ} {L : ℝ≥0}
    (hf : LipschitzWith L f) {μ : ℝ} (hμ : 0 < μ) (x : E) :
    ∇ (gaussianSmoothedFun μ f) x = ∫ u : E, gaussianTwoPointEst f μ x u ∂stdGaussian E := by
  rw [gradient_gaussianSmoothedFun_eq_smul_integral hf hμ x,
    twoPoint_integral_eq_smul_integral hf hμ.ne' x]

private lemma integral_abs_inner_stdGaussian_le (w : E) :
    ∫ u : E, |⟪u, w⟫| ∂stdGaussian E ≤ ‖w‖ := by
  let ℓ : StrongDual ℝ E := InnerProductSpace.toDual ℝ E w
  have hℓ : MemLp ℓ 2 (stdGaussian E) := ℓ.comp_memLp' IsGaussian.memLp_two_id
  have hsq : ∫ u : E, ℓ u ^ 2 ∂stdGaussian E = ‖w‖ ^ 2 := by
    have hv := variance_dual_stdGaussian ℓ
    rw [variance_eq_sub hℓ, integral_strongDual_stdGaussian, zero_pow two_ne_zero, sub_zero,
      LinearIsometryEquiv.norm_map] at hv
    simpa only [Pi.pow_apply] using hv
  have hv_abs : 0 ≤ variance (|⇑ℓ|) (stdGaussian E) := variance_nonneg _ _
  rw [variance_eq_sub hℓ.abs] at hv_abs
  have habs_sq : ∫ u : E, |ℓ u| ^ 2 ∂stdGaussian E = ‖w‖ ^ 2 := by simpa only [sq_abs] using hsq
  have hle_sq : (∫ u : E, |ℓ u| ∂stdGaussian E) ^ 2 ≤ ‖w‖ ^ 2 := by
    have hsub : 0 ≤ (∫ u : E, |ℓ u| ^ 2 ∂stdGaussian E) - (∫ u : E, |ℓ u| ∂stdGaussian E) ^ 2 := by
      simpa only [Pi.pow_apply, Pi.abs_apply] using hv_abs
    linarith
  have hrew : (∫ u : E, |⟪u, w⟫| ∂stdGaussian E) = ∫ u : E, |ℓ u| ∂stdGaussian E := by
    congr 1 with u; simp [ℓ, real_inner_comm]
  rw [hrew, ← Real.sqrt_sq (integral_nonneg fun _ ↦ abs_nonneg _), ← Real.sqrt_sq (norm_nonneg w)]
  exact Real.sqrt_le_sqrt hle_sq

/-- **Gradient Lipschitz bound**: for `0 < μ` and `L`-Lipschitz `f`, the gradient
`∇ (gaussianSmoothedFun μ f)` is `(L / μ)`-Lipschitz. -/
theorem lipschitzWith_gradient_gaussianSmoothedFun {f : E → ℝ} {L : ℝ≥0}
    (hf : LipschitzWith L f) {μ : ℝ} (hμ : 0 < μ) :
    LipschitzWith (L / ⟨μ, hμ.le⟩) (∇ (gaussianSmoothedFun μ f)) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [dist_eq_norm, dist_eq_norm]
  set g := ∇ (gaussianSmoothedFun μ f) x - ∇ (gaussianSmoothedFun μ f) y
  have hg_repr : g = μ⁻¹ • ∫ u : E, (f (x + μ • u) - f (y + μ • u)) • u ∂stdGaussian E := by
    simp only [g, gradient_gaussianSmoothedFun_eq_smul_integral hf hμ, ← smul_sub,
      ← integral_sub (integrable_comp_add_smul_smul_stdGaussian hf μ x)
        (integrable_comp_add_smul_smul_stdGaussian hf μ y), sub_smul]
  have hpull' : ⟪∫ u : E, (f (x + μ • u) - f (y + μ • u)) • u ∂stdGaussian E, g⟫ =
      ∫ u : E, (f (x + μ • u) - f (y + μ • u)) * ⟪u, g⟫ ∂stdGaussian E := by
    have hdiff_int : Integrable (fun u : E ↦ (f (x + μ • u) - f (y + μ • u)) • u)
        (stdGaussian E) := by
      convert (integrable_comp_add_smul_smul_stdGaussian hf μ x).sub
        (integrable_comp_add_smul_smul_stdGaussian hf μ y) using 1
      ext u; exact sub_smul _ _ _
    have hpull := ContinuousLinearMap.integral_comp_comm (innerSL ℝ g) hdiff_int
    rw [real_inner_comm, ← innerSL_apply_apply ℝ g, ← hpull]
    congr 1 with u; simp [real_inner_comm]
  have hg_inner : ⟪g, g⟫ =
      μ⁻¹ * ∫ u : E, (f (x + μ • u) - f (y + μ • u)) * ⟪u, g⟫ ∂stdGaussian E := by
    calc ⟪g, g⟫ = ⟪μ⁻¹ • ∫ u : E, (f (x + μ • u) - f (y + μ • u)) • u ∂stdGaussian E, g⟫ := by
          rw [← hg_repr]
      _ = μ⁻¹ * ∫ u : E, (f (x + μ • u) - f (y + μ • u)) * ⟪u, g⟫ ∂stdGaussian E := by
          rw [real_inner_smul_left, hpull']
  have hint_dom : Integrable (fun u : E ↦ ((L : ℝ) * ‖x - y‖) * |⟪u, g⟫|) (stdGaussian E) := by
    refine (integrable_norm_stdGaussian.const_mul ((L : ℝ) * ‖x - y‖ * ‖g‖)).mono'
      (continuous_const.mul (continuous_id.inner continuous_const).abs).aestronglyMeasurable
      (Eventually.of_forall fun u ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc ((L : ℝ) * ‖x - y‖) * |⟪u, g⟫|
        ≤ ((L : ℝ) * ‖x - y‖) * (‖u‖ * ‖g‖) := by gcongr; exact abs_real_inner_le_norm u g
      _ = ((L : ℝ) * ‖x - y‖ * ‖g‖) * ‖u‖ := by ring
  have hint_lhs : Integrable (fun u : E ↦ |(f (x + μ • u) - f (y + μ • u)) * ⟪u, g⟫|)
      (stdGaussian E) := by
    refine hint_dom.mono'
      (((hf.continuous.comp (by fun_prop)).sub (hf.continuous.comp (by fun_prop))).mul
        (continuous_id.inner continuous_const)).abs.aestronglyMeasurable
      (Eventually.of_forall fun u ↦ ?_)
    rw [Real.norm_eq_abs, abs_abs, abs_mul]; gcongr
    simpa [Real.dist_eq, dist_eq_norm, add_sub_add_right_eq_sub] using
      hf.dist_le_mul (x + μ • u) (y + μ • u)
  have hinner : ‖g‖ ^ 2 ≤ ((L : ℝ) / μ * ‖x - y‖) * ‖g‖ := by
    calc ‖g‖ ^ 2 = ⟪g, g⟫ := (real_inner_self_eq_norm_sq g).symm
      _ ≤ |⟪g, g⟫| := le_abs_self _
      _ = μ⁻¹ * |∫ u : E, (f (x + μ • u) - f (y + μ • u)) * ⟪u, g⟫ ∂stdGaussian E| := by
          rw [hg_inner, abs_mul, abs_of_pos (inv_pos.mpr hμ)]
      _ ≤ μ⁻¹ * ∫ u : E, |(f (x + μ • u) - f (y + μ • u)) * ⟪u, g⟫| ∂stdGaussian E :=
          mul_le_mul_of_nonneg_left abs_integral_le_integral_abs (inv_nonneg.mpr hμ.le)
      _ ≤ μ⁻¹ * ∫ u : E, ((L : ℝ) * ‖x - y‖) * |⟪u, g⟫| ∂stdGaussian E :=
          mul_le_mul_of_nonneg_left (integral_mono hint_lhs hint_dom fun u ↦ by
            rw [abs_mul]; gcongr
            simpa [Real.dist_eq, dist_eq_norm, add_sub_add_right_eq_sub] using
              hf.dist_le_mul (x + μ • u) (y + μ • u)) (inv_nonneg.mpr hμ.le)
      _ = μ⁻¹ * (((L : ℝ) * ‖x - y‖) * ∫ u : E, |⟪u, g⟫| ∂stdGaussian E) := by
          rw [integral_const_mul]
      _ ≤ μ⁻¹ * (((L : ℝ) * ‖x - y‖) * ‖g‖) := by
          gcongr; exact integral_abs_inner_stdGaussian_le g
      _ = ((L : ℝ) / μ * ‖x - y‖) * ‖g‖ := by ring
  change ‖g‖ ≤ ((L : ℝ) / μ) * ‖x - y‖
  rcases eq_or_lt_of_le (norm_nonneg g) with hg0 | hg_pos
  · rw [← hg0]; positivity
  · nlinarith

/-- Uniform gradient norm bound `‖∇ (gaussianSmoothedFun μ f) x‖ ≤ L` for `L`-Lipschitz `f`. -/
theorem norm_gradient_gaussianSmoothedFun_le {f : E → ℝ} {L : ℝ≥0}
    (hf : LipschitzWith L f) (μ : ℝ) (x : E) :
    ‖∇ (gaussianSmoothedFun μ f) x‖ ≤ L := by
  rw [← (InnerProductSpace.toDual ℝ E).norm_map (∇ (gaussianSmoothedFun μ f) x), toDual_gradient]
  exact norm_fderiv_le_of_lipschitz ℝ (lipschitzWith_gaussianSmoothedFun hf μ)

/-- **Continuous Fréchet differentiability (`C^1`) of Gaussian smoothing** for `0 < μ` and
`L`-Lipschitz `f`. -/
theorem contDiff_gaussianSmoothedFun {f : E → ℝ} {L : ℝ≥0}
    (hf : LipschitzWith L f) {μ : ℝ} (hμ : 0 < μ) :
    ContDiff ℝ 1 (gaussianSmoothedFun μ f) := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun x ↦ (hasGradientAt_gaussianSmoothedFun hf hμ x).differentiableAt, ?_⟩
  rw [← toDual_comp_gradient]
  exact (InnerProductSpace.toDual ℝ E).continuous.comp
    (lipschitzWith_gradient_gaussianSmoothedFun hf hμ).continuous

end GradientCalculus

/-! ### 5. Second-Moment Bounds and Bivariate Stochastic Zeroth-Order Oracles -/

section SecondMoments

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma integral_norm_sq_le_of_norm_le_mul_norm_sq {g : E → E} {K : ℝ}
    (hg : Continuous g) (hpt : ∀ u : E, ‖g u‖ ≤ K * ‖u‖ ^ 2) :
    ∫ u : E, ‖g u‖ ^ 2 ∂stdGaussian E ≤
      ((Module.finrank ℝ E : ℝ) ^ 2 + 2 * (Module.finrank ℝ E : ℝ)) * K ^ 2 := by
  have hsq : ∀ u : E, ‖g u‖ ^ 2 ≤ K ^ 2 * ‖u‖ ^ 4 := fun u ↦
    (pow_le_pow_left₀ (norm_nonneg _) (hpt u) 2).trans_eq (by ring)
  have hint_dom : Integrable (fun u : E ↦ K ^ 2 * ‖u‖ ^ 4) (stdGaussian E) :=
    (integrable_pow_norm_stdGaussian (E := E) 4).const_mul _
  have hint_lhs : Integrable (fun u : E ↦ ‖g u‖ ^ 2) (stdGaussian E) :=
    hint_dom.mono' (hg.norm.pow 2).aestronglyMeasurable (Eventually.of_forall fun u ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hsq u)
  calc ∫ u : E, ‖g u‖ ^ 2 ∂stdGaussian E
      ≤ ∫ u : E, K ^ 2 * ‖u‖ ^ 4 ∂stdGaussian E := integral_mono hint_lhs hint_dom hsq
    _ = K ^ 2 * ∫ u : E, ‖u‖ ^ 4 ∂stdGaussian E := integral_const_mul _ _
    _ = ((Module.finrank ℝ E : ℝ) ^ 2 + 2 * (Module.finrank ℝ E : ℝ)) * K ^ 2 := by
        rw [integral_norm_pow_four_stdGaussian]; ring

/-- **Deterministic one-point Gaussian estimator second-moment bound**:
`∫ u, ‖gaussianOnePointEst f μ x u‖ ^ 2 ∂stdGaussian E ≤ (d ^ 2 + 2 * d) * L ^ 2`. -/
theorem integral_norm_gaussianOnePointEst_sq_le {f : E → ℝ} {L : ℝ≥0}
    (hf : LipschitzWith L f) {μ : ℝ} (hμ : 0 < μ) (x : E) :
    ∫ u : E, ‖gaussianOnePointEst f μ x u‖ ^ 2 ∂stdGaussian E ≤
      ((Module.finrank ℝ E : ℝ) ^ 2 + 2 * (Module.finrank ℝ E : ℝ)) * (L : ℝ) ^ 2 := by
  refine integral_norm_sq_le_of_norm_le_mul_norm_sq
    (continuous_const.smul (((hf.continuous.comp (by fun_prop)).sub continuous_const).smul
      continuous_id)) fun u ↦ ?_
  have hlip := hf.dist_le_mul (x + μ • u) x
  rw [Real.dist_eq, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
    abs_of_pos hμ] at hlip
  rw [gaussianOnePointEst_apply, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_inv, abs_of_pos hμ]
  calc μ⁻¹ * (|f (x + μ • u) - f x| * ‖u‖)
      ≤ μ⁻¹ * (((L : ℝ) * (μ * ‖u‖)) * ‖u‖) := by gcongr
    _ = (L : ℝ) * ‖u‖ ^ 2 := by field_simp [hμ.ne']

/-- **Deterministic two-point Gaussian estimator second-moment bound**:
`∫ u, ‖gaussianTwoPointEst f μ x u‖ ^ 2 ∂stdGaussian E ≤ (d ^ 2 + 2 * d) * L ^ 2`. -/
theorem integral_norm_gaussianTwoPointEst_sq_le {f : E → ℝ} {L : ℝ≥0}
    (hf : LipschitzWith L f) {μ : ℝ} (hμ : 0 < μ) (x : E) :
    ∫ u : E, ‖gaussianTwoPointEst f μ x u‖ ^ 2 ∂stdGaussian E ≤
      ((Module.finrank ℝ E : ℝ) ^ 2 + 2 * (Module.finrank ℝ E : ℝ)) * (L : ℝ) ^ 2 := by
  refine integral_norm_sq_le_of_norm_le_mul_norm_sq
    (continuous_const.smul (((hf.continuous.comp (by fun_prop)).sub
      (hf.continuous.comp (by fun_prop))).smul continuous_id)) fun u ↦ ?_
  have hlip := hf.dist_le_mul (x + μ • u) (x - μ • u)
  have hdiff : (x + μ • u) - (x - μ • u) = (2 * μ) • u := by rw [two_mul, add_smul]; abel
  rw [Real.dist_eq, dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by positivity : 0 < 2 * μ)] at hlip
  rw [gaussianTwoPointEst_apply, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_inv, abs_of_pos (by positivity : 0 < 2 * μ)]
  calc (2 * μ)⁻¹ * (|f (x + μ • u) - f (x - μ • u)| * ‖u‖)
      ≤ (2 * μ)⁻¹ * (((L : ℝ) * ((2 * μ) * ‖u‖)) * ‖u‖) := by gcongr
    _ = (L : ℝ) * ‖u‖ ^ 2 := by field_simp [hμ.ne']

end SecondMoments

/-! #### Bivariate Stochastic Zeroth-Order Oracle -/

section DenseLipModulus

variable {E Ξ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private def denseLipModulus (F : E → Ξ → ℝ) (z : Ξ) : ℝ :=
  (⨆ (i : ℕ) (j : ℕ),
    ENNReal.ofReal
      (|F (TopologicalSpace.denseSeq E i) z - F (TopologicalSpace.denseSeq E j) z| /
        ‖TopologicalSpace.denseSeq E i - TopologicalSpace.denseSeq E j‖)).toReal

private lemma denseLipModulus_nonneg (F : E → Ξ → ℝ) (z : Ξ) :
    0 ≤ denseLipModulus (E := E) F z := ENNReal.toReal_nonneg

private lemma measurable_denseLipModulus [MeasurableSpace E] [MeasurableSpace Ξ]
    {F : E → Ξ → ℝ} (hF : Measurable (Function.uncurry F)) :
    Measurable (denseLipModulus (E := E) F) := by
  unfold denseLipModulus
  refine Measurable.ennreal_toReal (Measurable.iSup fun i ↦ Measurable.iSup fun j ↦ ?_)
  have hm1 : Measurable (fun z : Ξ ↦ F (TopologicalSpace.denseSeq E i) z) :=
    hF.comp (measurable_const.prodMk measurable_id)
  have hm2 : Measurable (fun z : Ξ ↦ F (TopologicalSpace.denseSeq E j) z) :=
    hF.comp (measurable_const.prodMk measurable_id)
  fun_prop

private lemma denseLipModulus_spec {F : E → Ξ → ℝ} {z : Ξ} {c : ℝ}
    (hc : ∀ x₁ x₂ : E, |F x₁ z - F x₂ z| ≤ c * ‖x₁ - x₂‖) :
    denseLipModulus (E := E) F z ≤ |c| ∧
      ∀ x₁ x₂ : E, |F x₁ z - F x₂ z| ≤ denseLipModulus (E := E) F z * ‖x₁ - x₂‖ := by
  set s := TopologicalSpace.denseSeq E
  set K : ℝ≥0∞ := ⨆ (i : ℕ) (j : ℕ), ENNReal.ofReal (|F (s i) z - F (s j) z| / ‖s i - s j‖)
  have hK_le : K ≤ ENNReal.ofReal |c| := by
    refine iSup_le fun i ↦ iSup_le fun j ↦ ENNReal.ofReal_le_ofReal ?_
    by_cases h0 : ‖s i - s j‖ = 0
    · simp [h0]
    · have hpos : 0 < ‖s i - s j‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      rw [div_le_iff₀ hpos]
      exact (hc (s i) (s j)).trans (mul_le_mul_of_nonneg_right (le_abs_self c) hpos.le)
  have hK_lt : K < ⊤ := lt_of_le_of_lt hK_le ENNReal.ofReal_lt_top
  have htoReal_le : denseLipModulus (E := E) F z ≤ |c| := by
    change K.toReal ≤ |c|
    rw [← ENNReal.toReal_ofReal (abs_nonneg c)]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hK_le
  refine ⟨htoReal_le, fun x₁ x₂ ↦ ?_⟩
  by_cases hxy : x₁ = x₂
  · subst hxy; simp
  · have hpos_xy : 0 < ‖x₁ - x₂‖ := norm_sub_pos_iff.mpr hxy
    have hcont : Continuous (fun y : E ↦ F y z) := by
      refine (LipschitzWith.of_dist_le_mul (K := ⟨|c|, abs_nonneg c⟩) fun y₁ y₂ ↦ ?_).continuous
      rw [Real.dist_eq, dist_eq_norm]
      exact (hc y₁ y₂).trans (mul_le_mul_of_nonneg_right (le_abs_self c) (norm_nonneg _))
    have hd := TopologicalSpace.denseRange_denseSeq E
    obtain ⟨a, ha⟩ : ∃ a : ℕ → ℕ, Tendsto (fun n ↦ s (a n)) atTop (𝓝 x₁) := by
      obtain ⟨y, hy_mem, hy_lim⟩ := mem_closure_iff_seq_limit.mp (hd.closure_eq ▸ mem_univ x₁)
      choose a ha_eq using hy_mem
      exact ⟨a, (show (fun n ↦ s (a n)) = y from funext ha_eq) ▸ hy_lim⟩
    obtain ⟨b, hb⟩ : ∃ b : ℕ → ℕ, Tendsto (fun n ↦ s (b n)) atTop (𝓝 x₂) := by
      obtain ⟨y, hy_mem, hy_lim⟩ := mem_closure_iff_seq_limit.mp (hd.closure_eq ▸ mem_univ x₂)
      choose b hb_eq using hy_mem
      exact ⟨b, (show (fun n ↦ s (b n)) = y from funext hb_eq) ▸ hy_lim⟩
    have hnorm_lim : Tendsto (fun n ↦ ‖s (a n) - s (b n)‖) atTop (𝓝 ‖x₁ - x₂‖) :=
      (ha.sub hb).norm
    have hev_le : ∀ᶠ n in atTop,
        |F (s (a n)) z - F (s (b n)) z| ≤ K.toReal * ‖s (a n) - s (b n)‖ := by
      filter_upwards [hnorm_lim.eventually (Ioi_mem_nhds hpos_xy)] with n hn
      have hdiv_enn : ENNReal.ofReal (|F (s (a n)) z - F (s (b n)) z| / ‖s (a n) - s (b n)‖) ≤ K :=
        le_iSup_of_le (a n) (le_iSup_of_le (b n) le_rfl)
      have hdiv : |F (s (a n)) z - F (s (b n)) z| / ‖s (a n) - s (b n)‖ ≤ K.toReal := by
        rw [← ENNReal.toReal_ofReal (div_nonneg (abs_nonneg _) hn.le)]
        exact ENNReal.toReal_mono hK_lt.ne hdiv_enn
      exact (div_le_iff₀ hn).mp hdiv
    exact le_of_tendsto_of_tendsto
      (((hcont.tendsto x₁).comp ha |>.sub ((hcont.tendsto x₂).comp hb)).abs)
      (hnorm_lim.const_mul K.toReal) hev_le

end DenseLipModulus

section Bivariate

variable {E Ω Ξ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω}

omit [BorelSpace E] in
private lemma isProbabilityMeasure_of_hasLaw_stdGaussian {U : Ω → E}
    (hU : HasLaw U (stdGaussian E) P) : IsProbabilityMeasure P := by
  refine ⟨?_⟩
  have h1 : (P.map U) Set.univ = 1 := by rw [hU.map_eq]; exact measure_univ
  rwa [Measure.map_apply_of_aemeasurable hU.aemeasurable MeasurableSet.univ, preimage_univ] at h1

/-- **Unbiasedness of the bivariate stochastic Gaussian one-point estimator** for random integrands
`F : E → Ξ → ℝ` with an `L^2` pathwise Lipschitz modulus `C`. -/
theorem integral_bivariate_onePointEst_eq_gradient_gaussianSmoothedFun
    {F : E → Ξ → ℝ} (hF : Measurable (Function.uncurry F))
    {U : Ω → E} (hU : HasLaw U (stdGaussian E) P)
    {ξ : Ω → Ξ} (hξ : AEMeasurable ξ P) (hindep : IndepFun U ξ P)
    (hint : ∀ y : E, Integrable (fun s ↦ F y (ξ s)) P)
    {C : Ω → ℝ} (hC : MemLp C 2 P)
    (hlip : ∀ᵐ s ∂P, ∀ x₁ x₂ : E, |F x₁ (ξ s) - F x₂ (ξ s)| ≤ C s * ‖x₁ - x₂‖)
    {μ : ℝ} (hμ : 0 < μ) (x : E) :
    ∫ s, μ⁻¹ • (F (x + μ • U s) (ξ s) - F x (ξ s)) • U s ∂P =
      ∇ (gaussianSmoothedFun μ (fun y ↦ ∫ s, F y (ξ s) ∂P)) x := by
  have : IsProbabilityMeasure P := isProbabilityMeasure_of_hasLaw_stdGaussian hU
  have hC_int : Integrable (fun s ↦ |C s|) P := (hC.integrable one_le_two).norm
  set f : E → ℝ := fun y ↦ ∫ s, F y (ξ s) ∂P
  let Lf : ℝ≥0 := ⟨∫ s, |C s| ∂P, integral_nonneg fun _ ↦ abs_nonneg _⟩
  have hf_lip : LipschitzWith Lf f := by
    refine LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ ?_
    rw [Real.dist_eq, dist_eq_norm]
    change |∫ s, F x₁ (ξ s) ∂P - ∫ s, F x₂ (ξ s) ∂P| ≤ (∫ s, |C s| ∂P) * ‖x₁ - x₂‖
    rw [← integral_sub (hint x₁) (hint x₂), ← Real.norm_eq_abs]
    calc ‖∫ s, (F x₁ (ξ s) - F x₂ (ξ s)) ∂P‖
        ≤ ∫ s, ‖F x₁ (ξ s) - F x₂ (ξ s)‖ ∂P := norm_integral_le_integral_norm _
      _ ≤ ∫ s, |C s| * ‖x₁ - x₂‖ ∂P := by
          refine integral_mono_ae ((hint x₁).sub (hint x₂)).norm (hC_int.mul_const _) ?_
          filter_upwards [hlip] with s hs
          rw [Real.norm_eq_abs]
          exact (hs x₁ x₂).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _))
      _ = (∫ s, |C s| ∂P) * ‖x₁ - x₂‖ := integral_mul_const _ _
  let k : Ξ → ℝ := denseLipModulus (E := E) F
  have hk_meas : Measurable k := measurable_denseLipModulus hF
  have hk_ae : ∀ᵐ s ∂P, k (ξ s) ≤ |C s| ∧
      ∀ x₁ x₂ : E, |F x₁ (ξ s) - F x₂ (ξ s)| ≤ k (ξ s) * ‖x₁ - x₂‖ :=
    hlip.mono fun _ hs ↦ denseLipModulus_spec hs
  have hk_int_P : Integrable (fun s ↦ k (ξ s)) P := by
    refine hC_int.mono' (hk_meas.aestronglyMeasurable.comp_aemeasurable hξ) ?_
    filter_upwards [hk_ae] with s hs
    rw [Real.norm_eq_abs, abs_of_nonneg (denseLipModulus_nonneg F _)]; exact hs.1
  let Q : Measure Ξ := P.map ξ
  have : IsProbabilityMeasure Q :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hξ MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hk_int_Q : Integrable k Q :=
    (integrable_map_measure hk_meas.aestronglyMeasurable hξ).2 hk_int_P
  have hprod_map : P.map (fun s ↦ (U s, ξ s)) = (stdGaussian E).prod Q := by
    rw [hindep.map_prod_eq_prod_map_map hU.aemeasurable hξ, hU.map_eq]
  have hm_aff : Measurable (fun y : E ↦ x + μ • y) :=
    (continuous_const.add (continuous_const.smul continuous_id)).measurable
  have hmF1 : Measurable (fun p : E × Ξ ↦ F (x + μ • p.1) p.2) :=
    hF.comp ((hm_aff.comp measurable_fst).prodMk measurable_snd)
  have hmF2 : Measurable (fun p : E × Ξ ↦ F x p.2) :=
    hF.comp (measurable_const.prodMk measurable_snd)
  let H : E × Ξ → E := fun p ↦ μ⁻¹ • (F (x + μ • p.1) p.2 - F x p.2) • p.1
  have hH_asm : AEStronglyMeasurable H ((stdGaussian E).prod Q) := by
    have h1 : AEStronglyMeasurable (fun p : E × Ξ ↦ F (x + μ • p.1) p.2)
        ((stdGaussian E).prod Q) := hmF1.aestronglyMeasurable
    have h2 : AEStronglyMeasurable (fun p : E × Ξ ↦ F x p.2)
        ((stdGaussian E).prod Q) := hmF2.aestronglyMeasurable
    have h3 : AEStronglyMeasurable (fun p : E × Ξ ↦ p.1)
        ((stdGaussian E).prod Q) := measurable_fst.aestronglyMeasurable
    exact (((h1.sub h2).smul h3).const_smul μ⁻¹).congr (Eventually.of_forall fun p ↦ by
      simp only [H, Pi.smul_apply, Pi.smul_apply', Pi.sub_apply])
  let T : Set (E × Ξ) := {p : E × Ξ | |F (x + μ • p.1) p.2 - F x p.2| ≤ k p.2 * (μ * ‖p.1‖)}
  have hT_meas : MeasurableSet T := by
    have hm_lhs : Measurable (fun p : E × Ξ ↦ dist (F (x + μ • p.1) p.2) (F x p.2)) :=
      hmF1.dist hmF2
    have hm_rhs : Measurable (fun p : E × Ξ ↦ k p.2 * (μ * ‖p.1‖)) :=
      (hk_meas.comp measurable_snd).mul (measurable_const.mul measurable_fst.norm)
    have hTeq : T = {p : E × Ξ | dist (F (x + μ • p.1) p.2) (F x p.2) ≤ k p.2 * (μ * ‖p.1‖)} := by
      ext p; change |F (x + μ • p.1) p.2 - F x p.2| ≤ _ ↔ dist _ _ ≤ _; rw [Real.dist_eq]
    rw [hTeq]
    exact measurableSet_le hm_lhs hm_rhs
  have hT_ae_prod : ∀ᵐ p ∂(stdGaussian E).prod Q, p ∈ T := by
    rw [← hprod_map]
    refine (ae_map_iff (hU.aemeasurable.prodMk hξ) hT_meas).2 ?_
    filter_upwards [hk_ae] with s hs
    simpa [T, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hμ] using
      hs.2 (x + μ • U s) x
  have hH_int_prod : Integrable H ((stdGaussian E).prod Q) := by
    refine ((integrable_pow_norm_stdGaussian (E := E) 2).mul_prod hk_int_Q).mono' hH_asm ?_
    filter_upwards [hT_ae_prod] with p hp
    change ‖μ⁻¹ • (F (x + μ • p.1) p.2 - F x p.2) • p.1‖ ≤ ‖p.1‖ ^ 2 * k p.2
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_inv, abs_of_pos hμ]
    calc μ⁻¹ * (|F (x + μ • p.1) p.2 - F x p.2| * ‖p.1‖)
        ≤ μ⁻¹ * ((k p.2 * (μ * ‖p.1‖)) * ‖p.1‖) := by gcongr; exact hp
      _ = ‖p.1‖ ^ 2 * k p.2 := by field_simp [hμ.ne']
  have hpull_P : ∫ s, H (U s, ξ s) ∂P = ∫ p, H p ∂(stdGaussian E).prod Q := by
    rw [← hprod_map, integral_map (hU.aemeasurable.prodMk hξ)]
    rw [hprod_map]; exact hH_int_prod.aestronglyMeasurable
  rw [show (∫ s, μ⁻¹ • (F (x + μ • U s) (ξ s) - F x (ξ s)) • U s ∂P) =
      ∫ s, H (U s, ξ s) ∂P from rfl, hpull_P, integral_prod H hH_int_prod,
    gradient_gaussianSmoothedFun hf_lip hμ x]
  congr 1 with u
  have hHu_asm : AEStronglyMeasurable (fun z : Ξ ↦ H (u, z)) Q := by
    have hz1 : AEStronglyMeasurable (fun z : Ξ ↦ F (x + μ • u) z) Q :=
      (hF.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    have hz2 : AEStronglyMeasurable (fun z : Ξ ↦ F x z) Q :=
      (hF.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    exact (((hz1.sub hz2).smul (aestronglyMeasurable_const (b := u))).const_smul μ⁻¹).congr
      (Eventually.of_forall fun _ ↦ by simp only [H, Pi.smul_apply, Pi.smul_apply', Pi.sub_apply])
  rw [integral_map hξ hHu_asm]
  dsimp only [H, f]
  rw [integral_smul, integral_smul_const, integral_sub (hint (x + μ • u)) (hint x),
    gaussianOnePointEst_apply]

/-- **Second-moment bound for the bivariate stochastic Gaussian one-point estimator** under an
`L^2` random Lipschitz modulus `∫ s, C s ^ 2 ∂P ≤ M ^ 2`. -/
theorem integral_norm_bivariate_onePointEst_sq_le
    {F : E → Ξ → ℝ} (hF : Measurable (Function.uncurry F))
    {U : Ω → E} (hU : HasLaw U (stdGaussian E) P)
    {ξ : Ω → Ξ} (hξ : AEMeasurable ξ P) (hindep : IndepFun U ξ P)
    {C : Ω → ℝ} {M : ℝ} (hC : MemLp C 2 P) (hC_sq : ∫ s, C s ^ 2 ∂P ≤ M ^ 2)
    (hlip : ∀ᵐ s ∂P, ∀ x₁ x₂ : E, |F x₁ (ξ s) - F x₂ (ξ s)| ≤ C s * ‖x₁ - x₂‖)
    {μ : ℝ} (hμ : 0 < μ) (x : E) :
    ∫ s, ‖μ⁻¹ • (F (x + μ • U s) (ξ s) - F x (ξ s)) • U s‖ ^ 2 ∂P ≤
      ((Module.finrank ℝ E : ℝ) ^ 2 + 2 * (Module.finrank ℝ E : ℝ)) * M ^ 2 := by
  have : IsProbabilityMeasure P := isProbabilityMeasure_of_hasLaw_stdGaussian hU
  let k : Ξ → ℝ := denseLipModulus (E := E) F
  have hk_meas : Measurable k := measurable_denseLipModulus hF
  have hk_ae : ∀ᵐ s ∂P, k (ξ s) ≤ |C s| ∧
      ∀ x₁ x₂ : E, |F x₁ (ξ s) - F x₂ (ξ s)| ≤ k (ξ s) * ‖x₁ - x₂‖ :=
    hlip.mono fun _ hs ↦ denseLipModulus_spec hs
  have hk_sq_ae : ∀ᵐ s ∂P, k (ξ s) ^ 2 ≤ C s ^ 2 := by
    filter_upwards [hk_ae] with s hs
    exact (pow_le_pow_left₀ (denseLipModulus_nonneg F _) hs.1 2).trans_eq (sq_abs (C s))
  have hk_sq_int : Integrable (fun s ↦ k (ξ s) ^ 2) P := by
    refine hC.integrable_sq.mono'
      ((hk_meas.pow_const 2).aestronglyMeasurable.comp_aemeasurable hξ) ?_
    filter_upwards [hk_sq_ae] with s hs
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hs
  have hk_sq_le : ∫ s, k (ξ s) ^ 2 ∂P ≤ M ^ 2 :=
    (integral_mono_ae hk_sq_int hC.integrable_sq hk_sq_ae).trans hC_sq
  have hU4_int : Integrable (fun s ↦ ‖U s‖ ^ 4) P := by
    have h := integrable_pow_norm_stdGaussian (E := E) 4
    rwa [← hU.map_eq, integrable_map_measure (by fun_prop) hU.aemeasurable] at h
  have hU4_eq : ∫ s, ‖U s‖ ^ 4 ∂P =
      (Module.finrank ℝ E : ℝ) ^ 2 + 2 * (Module.finrank ℝ E : ℝ) := by
    rw [← integral_norm_pow_four_stdGaussian, ← hU.map_eq,
      integral_map hU.aemeasurable (by fun_prop)]
  have hind_prod : IndepFun (fun s ↦ ‖U s‖ ^ 4) (fun s ↦ k (ξ s) ^ 2) P :=
    hindep.comp (measurable_norm.pow_const 4) (hk_meas.pow_const 2)
  have hdom_int : Integrable (fun s ↦ ‖U s‖ ^ 4 * k (ξ s) ^ 2) P :=
    hind_prod.integrable_mul hU4_int hk_sq_int
  have hpt_ae : ∀ᵐ s ∂P,
      ‖μ⁻¹ • (F (x + μ • U s) (ξ s) - F x (ξ s)) • U s‖ ^ 2 ≤ ‖U s‖ ^ 4 * k (ξ s) ^ 2 := by
    filter_upwards [hk_ae] with s hs
    have hd := hs.2 (x + μ • U s) x
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hμ] at hd
    have hn : ‖μ⁻¹ • (F (x + μ • U s) (ξ s) - F x (ξ s)) • U s‖ ≤ k (ξ s) * ‖U s‖ ^ 2 := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_inv, abs_of_pos hμ]
      calc μ⁻¹ * (|F (x + μ • U s) (ξ s) - F x (ξ s)| * ‖U s‖)
          ≤ μ⁻¹ * ((k (ξ s) * (μ * ‖U s‖)) * ‖U s‖) := by gcongr
        _ = k (ξ s) * ‖U s‖ ^ 2 := by field_simp [hμ.ne']
    exact (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans_eq (by ring)
  have hlhs_asm : AEStronglyMeasurable
      (fun s ↦ ‖μ⁻¹ • (F (x + μ • U s) (ξ s) - F x (ξ s)) • U s‖ ^ 2) P := by
    have hm_aff : Measurable (fun y : E ↦ x + μ • y) :=
      (continuous_const.add (continuous_const.smul continuous_id)).measurable
    have ha1 : AEMeasurable (fun s : Ω ↦ F (x + μ • U s) (ξ s)) P :=
      hF.comp_aemeasurable ((hm_aff.comp_aemeasurable hU.aemeasurable).prodMk hξ)
    have ha2 : AEMeasurable (fun s : Ω ↦ F x (ξ s)) P :=
      hF.comp_aemeasurable (aemeasurable_const.prodMk hξ)
    have hv := (((ha1.aestronglyMeasurable.sub ha2.aestronglyMeasurable).smul
      hU.aemeasurable.aestronglyMeasurable).const_smul μ⁻¹).norm
    exact (hv.mul hv).congr (Eventually.of_forall fun s ↦ by
      simp only [Pi.mul_apply, Pi.smul_apply, Pi.smul_apply', Pi.sub_apply, sq])
  have hlhs_int : Integrable
      (fun s ↦ ‖μ⁻¹ • (F (x + μ • U s) (ξ s) - F x (ξ s)) • U s‖ ^ 2) P := by
    refine hdom_int.mono' hlhs_asm ?_
    filter_upwards [hpt_ae] with s hs
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hs
  calc ∫ s, ‖μ⁻¹ • (F (x + μ • U s) (ξ s) - F x (ξ s)) • U s‖ ^ 2 ∂P
      ≤ ∫ s, ‖U s‖ ^ 4 * k (ξ s) ^ 2 ∂P := integral_mono_ae hlhs_int hdom_int hpt_ae
    _ = (∫ s, ‖U s‖ ^ 4 ∂P) * ∫ s, k (ξ s) ^ 2 ∂P :=
        hind_prod.integral_fun_mul_eq_mul_integral hU4_int.aestronglyMeasurable
          hk_sq_int.aestronglyMeasurable
    _ ≤ ((Module.finrank ℝ E : ℝ) ^ 2 + 2 * (Module.finrank ℝ E : ℝ)) * M ^ 2 := by
        rw [hU4_eq]; exact mul_le_mul_of_nonneg_left hk_sq_le (by positivity)

end Bivariate

/-! ### 6. Separation Witnesses for Gaussian Smoothing -/

section Witnesses

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma lipschitzWith_one_norm : LipschitzWith 1 (fun x : E ↦ ‖x‖) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    simpa [Real.dist_eq, dist_eq_norm] using abs_norm_sub_norm_le x y

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma not_differentiableAt_norm_zero_aux [NormedSpace ℝ E] [Nontrivial E] :
    ¬ DifferentiableAt ℝ (fun x : E ↦ ‖x‖) 0 := by
  intro hd
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  let L := fderiv ℝ (fun x : E ↦ ‖x‖) 0
  have hray : ∀ w : E, L w = ‖w‖ := fun w ↦ by
    have hf0 : HasFDerivAt (fun x : E ↦ ‖x‖) L ((0 : ℝ) • w) := by
      simpa [L, zero_smul] using hd.hasFDerivAt
    have hline := hf0.comp_hasDerivAt (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).smul_const w)
    have hpos : HasDerivWithinAt ((fun x : E ↦ ‖x‖) ∘ fun y : ℝ ↦ id y • w) ‖w‖ (Set.Ioi 0) 0 := by
      have hid : HasDerivWithinAt (fun t : ℝ ↦ t * ‖w‖) (1 * ‖w‖) (Set.Ioi 0) 0 :=
        (hasDerivWithinAt_id (0 : ℝ) (Set.Ioi 0)).mul_const ‖w‖
      rw [one_mul] at hid
      refine hid.congr (fun t ht ↦ ?_) (by simp)
      dsimp only [Function.comp_apply, id_eq]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht]
    have heq := (uniqueDiffWithinAt_Ioi (0 : ℝ)).eq_deriv _ hline.hasDerivWithinAt hpos
    rwa [one_smul] at heq
  have h1 := hray v
  have h2 := hray (-v)
  rw [map_neg, norm_neg] at h2
  linarith [norm_pos_iff.mpr hv]

/-- The unit-scale Gaussian smoothing of `(‖·‖)` is `C^1` on `E`. -/
theorem contDiff_gaussianSmoothedFun_one_norm :
    ContDiff ℝ 1 (gaussianSmoothedFun 1 (fun x : E ↦ ‖x‖)) :=
  contDiff_gaussianSmoothedFun lipschitzWith_one_norm zero_lt_one

/-- At `0`, the gradient of the unit-scale Gaussian smoothing of `(‖·‖)` vanishes by symmetry. -/
theorem gradient_gaussianSmoothedFun_one_norm_zero :
    ∇ (gaussianSmoothedFun 1 (fun x : E ↦ ‖x‖)) 0 = 0 := by
  rw [gradient_gaussianSmoothedFun_eq_smul_integral lipschitzWith_one_norm zero_lt_one 0]
  simp only [inv_one, zero_add, one_smul]
  set I := ∫ u : E, ‖u‖ • u ∂stdGaussian E
  have hneg : I = -I := by
    dsimp only [I]
    conv_lhs => rw [← integral_neg_stdGaussian (fun u : E ↦ ‖u‖ • u)]
    simp [smul_neg, integral_neg]
  have h2 : (2 : ℝ) • I = 0 := by rw [two_smul]; nth_rw 1 [hneg]; exact neg_add_cancel I
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

/-- On any nontrivial finite-dimensional real inner product space `E`, the unit-scale Gaussian
smoothing of `(‖·‖)` is strictly positive at `0`. -/
theorem gaussianSmoothedFun_one_norm_zero_pos [Nontrivial E] :
    0 < gaussianSmoothedFun 1 (fun x : E ↦ ‖x‖) 0 := by
  rw [gaussianSmoothedFun_def]
  simp only [zero_add, one_smul]
  rw [← integral_map (f := fun r : ℝ ↦ r) (φ := fun u : E ↦ ‖u‖) (by fun_prop) (by fun_prop),
    stdGaussian_map_norm E]
  exact integral_id_chiMeasure_pos
    (Nat.cast_pos.mpr (Module.finrank_pos (R := ℝ) (M := E))) zero_lt_one

/-- **Separation witness**: on any nontrivial finite-dimensional real inner product space `E`,
`(‖·‖)` is `1`-Lipschitz and not differentiable at `0`, whereas `gaussianSmoothedFun 1 (‖·‖)` is
`C^1` everywhere, has zero gradient at `0`, and satisfies `0 < gaussianSmoothedFun 1 (‖·‖) 0`. -/
theorem gaussianSmoothedFun_norm_witness [Nontrivial E] :
    LipschitzWith 1 (fun x : E ↦ ‖x‖) ∧
      ¬ DifferentiableAt ℝ (fun x : E ↦ ‖x‖) 0 ∧
      ContDiff ℝ 1 (gaussianSmoothedFun 1 (fun x : E ↦ ‖x‖)) ∧
      ∇ (gaussianSmoothedFun 1 (fun x : E ↦ ‖x‖)) 0 = 0 ∧
      0 < gaussianSmoothedFun 1 (fun x : E ↦ ‖x‖) 0 :=
  ⟨lipschitzWith_one_norm, not_differentiableAt_norm_zero_aux,
    contDiff_gaussianSmoothedFun_one_norm, gradient_gaussianSmoothedFun_one_norm_zero,
    gaussianSmoothedFun_one_norm_zero_pos⟩

end Witnesses

end NonsmoothOptimization
