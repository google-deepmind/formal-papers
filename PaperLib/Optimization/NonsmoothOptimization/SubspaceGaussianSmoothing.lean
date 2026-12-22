/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Probability.Moments.GaussianMoments
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Chi.Gaussian

/-!
# Subspace and Full-Space Nesterov–Spokoiny Gaussian Smoothing

Nesterov–Spokoiny Gaussian convolution along a linear isometry `ι : F →ₗᵢ[ℝ] E` from a
finite-dimensional real inner product space `F` into a real inner product space (or Hilbert space)
`E`, together with its full-space specialization `fullGaussianSmooth`, regularity preservation,
approximation error bounds, and unbiasedness of the one-point residual-feedback gradient estimator.

## Main declarations

* `Optimization.subspaceGaussianSmooth`, `Optimization.subspaceGaussianSmoothGrad`,
  `Optimization.fullGaussianSmooth`, `Optimization.fullGaussianSmoothGrad`: subspace and full-space
  Nesterov–Spokoiny Gaussian smoothed objective and gradient field, with `_def` and `@[simp]`
  zero-radius identities on `Optimization` symbols and Lebesgue Gaussian density representation
  (`Optimization.subspaceGaussianSmooth_eq_lebesgue_density`).
* `Optimization.adjoint_isometry_apply_self`, `Optimization.norm_adjoint_isometry_le`: left-inverse
  and non-expansiveness properties of the Hilbert-space adjoint of a linear isometry.
* `Optimization.lipschitzWith_subspaceGaussianSmooth`,
  `Optimization.hasFDerivAt_subspaceGaussianSmooth`,
  `Optimization.hasLipschitzGrad_subspaceGaussianSmooth`: preservation of global Lipschitz
  continuity and coordinate-free `L₁`-smoothness under subspace Gaussian smoothing.
* `Optimization.abs_subspaceGaussianSmooth_sub_le`: uniform `O(μ² L₁ dim F)` function
  approximation bound `|subspaceGaussianSmooth ι f μ x - f x| ≤ μ ^ 2 / 2 * L₁ * finrank ℝ F`.
* `Optimization.adjoint_subspaceGaussianSmoothGrad_eq`,
  `Optimization.norm_adjoint_subspaceGaussianSmoothGrad_sub_le`,
  `Optimization.norm_adjoint_subspaceGaussianSmoothGrad_sub_le_sqrt`: finite-difference Stein
  identity for the projected smoothed gradient, Nesterov–Spokoiny cubic-moment bound
  `(μ / 2) * L₁ * (finrank ℝ F + 3) ^ (3 / 2)`, and first-moment square-root dimension bound
  `μ * L₁ * √(finrank ℝ F)`.
* `Optimization.integrable_residualFeedbackEst`, `Optimization.integral_residualFeedbackEst_eq`:
  Bochner integrability and exact projected-gradient unbiasedness of the one-point
  residual-feedback estimator `((f (x + μ • ι U) - Z) / μ) • ι U` for `U ~ stdGaussian F` and
  integrable `Z` independent of `U`.
* `Optimization.lipschitzWith_fullGaussianSmooth`,
  `Optimization.hasLipschitzGrad_fullGaussianSmooth`,
  `Optimization.abs_fullGaussianSmooth_sub_le`, `Optimization.fullGaussianSmoothGrad_eq`,
  `Optimization.norm_fullGaussianSmoothGrad_sub_le`,
  `Optimization.norm_fullGaussianSmoothGrad_sub_le_sqrt`,
  `Optimization.integral_fullGaussianResidualFeedbackEst_eq`: full-space specialization corollaries.
* `Optimization.subspaceGaussianSmooth_half_norm_sq`, `Optimization.subspaceGaussianSmoothGrad_id`,
  `Optimization.exists_euclidean_fin2_gaussianSmoothing_witness`: closed-form quadratic evaluation
  and concrete `EuclideanSpace ℝ (Fin 2)` non-vacuity witness.

## References

* Yi Shen, Yan Zhang, Scott Nivison, Zachary I. Bell, Michael M. Zavlanos, *Asynchronous
  Zeroth-Order Distributed Optimization with Residual Feedback*, arXiv:2109.13866 (2021) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Module ProbabilityTheory Set Topology
open scoped NNReal RealInnerProductSpace

namespace Optimization

/-! ### Definitions, basic API, and Lebesgue density bridge -/

section Definitions

section CoreDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F]

/-- Subspace Nesterov–Spokoiny Gaussian smoothing of `f : E → ℝ` along a linear isometry
`ι : F →ₗᵢ[ℝ] E` with smoothing radius `μ : ℝ`:
`subspaceGaussianSmooth ι f μ x = ∫ u : F, f (x + μ • ι u) ∂(stdGaussian F)`. -/
@[expose]
def subspaceGaussianSmooth (ι : F →ₗᵢ[ℝ] E) (f : E → ℝ) (μ : ℝ) (x : E) : ℝ :=
  ∫ u : F, f (x + μ • ι u) ∂(ProbabilityTheory.stdGaussian F)

/-- Subspace Gaussian-smoothed gradient field along a linear isometry `ι : F →ₗᵢ[ℝ] E`:
`subspaceGaussianSmoothGrad ι gradf μ x = ∫ u : F, gradf (x + μ • ι u) ∂(stdGaussian F)`. -/
@[expose]
def subspaceGaussianSmoothGrad (ι : F →ₗᵢ[ℝ] E) (gradf : E → E) (μ : ℝ) (x : E) : E :=
  ∫ u : F, gradf (x + μ • ι u) ∂(ProbabilityTheory.stdGaussian F)

/-- Full-space Nesterov–Spokoiny Gaussian smoothing of `f : F → ℝ`:
`fullGaussianSmooth f μ x = ∫ u : F, f (x + μ • u) ∂(stdGaussian F)`. -/
@[expose]
def fullGaussianSmooth (f : F → ℝ) (μ : ℝ) (x : F) : ℝ :=
  subspaceGaussianSmooth (LinearIsometry.id : F →ₗᵢ[ℝ] F) f μ x

/-- Full-space Gaussian-smoothed gradient field of `gradf : F → F`:
`fullGaussianSmoothGrad gradf μ x = ∫ u : F, gradf (x + μ • u) ∂(stdGaussian F)`. -/
@[expose]
def fullGaussianSmoothGrad (gradf : F → F) (μ : ℝ) (x : F) : F :=
  subspaceGaussianSmoothGrad (LinearIsometry.id : F →ₗᵢ[ℝ] F) gradf μ x

/-- Defining integral formula for `Optimization.subspaceGaussianSmooth`. -/
theorem subspaceGaussianSmooth_def (ι : F →ₗᵢ[ℝ] E) (f : E → ℝ) (μ : ℝ) (x : E) :
    subspaceGaussianSmooth ι f μ x =
      ∫ u : F, f (x + μ • ι u) ∂(ProbabilityTheory.stdGaussian F) := rfl

/-- Defining integral formula for `Optimization.subspaceGaussianSmoothGrad`. -/
theorem subspaceGaussianSmoothGrad_def (ι : F →ₗᵢ[ℝ] E) (gradf : E → E) (μ : ℝ) (x : E) :
    subspaceGaussianSmoothGrad ι gradf μ x =
      ∫ u : F, gradf (x + μ • ι u) ∂(ProbabilityTheory.stdGaussian F) := rfl

/-- Defining integral formula for `Optimization.fullGaussianSmooth`. -/
theorem fullGaussianSmooth_def (f : F → ℝ) (μ : ℝ) (x : F) :
    fullGaussianSmooth f μ x = ∫ u : F, f (x + μ • u) ∂(ProbabilityTheory.stdGaussian F) := rfl

/-- Defining integral formula for `Optimization.fullGaussianSmoothGrad`. -/
theorem fullGaussianSmoothGrad_def (gradf : F → F) (μ : ℝ) (x : F) :
    fullGaussianSmoothGrad gradf μ x =
      ∫ u : F, gradf (x + μ • u) ∂(ProbabilityTheory.stdGaussian F) := rfl

/-- Subspace Gaussian smoothing at radius `μ = 0` recovers `f` pointwise. -/
@[simp, grind =]
theorem subspaceGaussianSmooth_zero (ι : F →ₗᵢ[ℝ] E) (f : E → ℝ) (x : E) :
    subspaceGaussianSmooth ι f 0 x = f x := by
  simp [subspaceGaussianSmooth_def]

/-- Full-space Gaussian smoothing at radius `μ = 0` recovers `f` pointwise. -/
@[simp, grind =]
theorem fullGaussianSmooth_zero (f : F → ℝ) (x : F) : fullGaussianSmooth f 0 x = f x := by
  simp [fullGaussianSmooth]

/-- Subspace Gaussian smoothing of a constant function returns that constant. -/
@[simp]
theorem subspaceGaussianSmooth_const (ι : F →ₗᵢ[ℝ] E) (c μ : ℝ) (x : E) :
    subspaceGaussianSmooth ι (fun _ ↦ c) μ x = c := by
  simp [subspaceGaussianSmooth_def]

/-- Full-space Gaussian smoothing of a constant function returns that constant. -/
@[simp]
theorem fullGaussianSmooth_const (c μ : ℝ) (x : F) : fullGaussianSmooth (fun _ ↦ c) μ x = c := by
  simp [fullGaussianSmooth]

/-- Subspace Gaussian-smoothed gradient at radius `μ = 0` recovers `gradf` pointwise. -/
@[simp, grind =]
theorem subspaceGaussianSmoothGrad_zero [CompleteSpace E] (ι : F →ₗᵢ[ℝ] E) (gradf : E → E)
    (x : E) : subspaceGaussianSmoothGrad ι gradf 0 x = gradf x := by
  simp [subspaceGaussianSmoothGrad_def]

/-- Full-space Gaussian-smoothed gradient at radius `μ = 0` recovers `gradf` pointwise. -/
@[simp, grind =]
theorem fullGaussianSmoothGrad_zero (gradf : F → F) (x : F) :
    fullGaussianSmoothGrad gradf 0 x = gradf x := by
  simp [fullGaussianSmoothGrad]

/-- Subspace Gaussian-smoothed gradient of a constant vector field returns that vector. -/
@[simp]
theorem subspaceGaussianSmoothGrad_const [CompleteSpace E] (ι : F →ₗᵢ[ℝ] E) (v : E) (μ : ℝ)
    (x : E) : subspaceGaussianSmoothGrad ι (fun _ ↦ v) μ x = v := by
  simp [subspaceGaussianSmoothGrad_def]

/-- Full-space Gaussian-smoothed gradient of a constant vector field returns that vector. -/
@[simp]
theorem fullGaussianSmoothGrad_const (v : F) (μ : ℝ) (x : F) :
    fullGaussianSmoothGrad (fun _ ↦ v) μ x = v := by
  simp [fullGaussianSmoothGrad]

end CoreDefs

section InnerHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

private lemma abs_inner_smul_isometry_le (ι : F →ₗᵢ[ℝ] E) (μ : ℝ) (v : E) (u : F) :
    |⟪v, μ • ι u⟫| ≤ |μ| * ‖v‖ * ‖u‖ := by
  rw [real_inner_smul_right, abs_mul]
  have hcs := abs_real_inner_le_norm v (ι u)
  rw [ι.norm_map] at hcs
  calc |μ| * |⟪v, ι u⟫|
      ≤ |μ| * (‖v‖ * ‖u‖) := mul_le_mul_of_nonneg_left hcs (abs_nonneg μ)
    _ = |μ| * ‖v‖ * ‖u‖ := by ring

end InnerHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

private lemma integrable_id_stdGaussian :
    Integrable (fun u : F ↦ u) (ProbabilityTheory.stdGaussian F) := by
  have h1 : Integrable (fun u : F ↦ ‖u‖) (ProbabilityTheory.stdGaussian F) := by
    simpa using ProbabilityTheory.integrable_norm_pow_stdGaussian_of_inner F 1
  exact h1.mono' continuous_id.aestronglyMeasurable (Eventually.of_forall fun _ ↦ le_rfl)

private lemma integrable_inner_smul_isometry (ι : F →ₗᵢ[ℝ] E) (μ : ℝ) (v : E) :
    Integrable (fun u : F ↦ ⟪v, μ • ι u⟫) (ProbabilityTheory.stdGaussian F) := by
  have hcont : Continuous fun u : F ↦ ⟪v, μ • ι u⟫ :=
    continuous_const.inner (continuous_const.smul ι.continuous)
  have h1 : Integrable (fun u : F ↦ ‖u‖) (ProbabilityTheory.stdGaussian F) := by
    simpa using ProbabilityTheory.integrable_norm_pow_stdGaussian_of_inner F 1
  refine (h1.const_mul (|μ| * ‖v‖)).mono' hcont.aestronglyMeasurable
    (Eventually.of_forall fun u ↦ ?_)
  rw [Real.norm_eq_abs]
  exact abs_inner_smul_isometry_le ι μ v u

/-- Bochner integrability of `u ↦ f (x + μ • ι u)` under `stdGaussian F` for globally Lipschitz
`f`. -/
theorem integrable_subspaceGaussian_comp_of_lipschitzWith {K : ℝ≥0} {f : E → ℝ}
    (hf : LipschitzWith K f) (ι : F →ₗᵢ[ℝ] E) (μ : ℝ) (x : E) :
    Integrable (fun u : F ↦ f (x + μ • ι u)) (ProbabilityTheory.stdGaussian F) := by
  have hcont : Continuous fun u : F ↦ f (x + μ • ι u) :=
    hf.continuous.comp (continuous_const.add (continuous_const.smul ι.continuous))
  have h1 : Integrable (fun u : F ↦ ‖u‖) (ProbabilityTheory.stdGaussian F) := by
    simpa using ProbabilityTheory.integrable_norm_pow_stdGaussian_of_inner F 1
  have hbound : Integrable (fun u : F ↦ |f x| + (K : ℝ) * |μ| * ‖u‖)
      (ProbabilityTheory.stdGaussian F) :=
    (integrable_const _).add (h1.const_mul ((K : ℝ) * |μ|))
  refine hbound.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun u ↦ ?_)
  rw [Real.norm_eq_abs]
  have hlip : |f (x + μ • ι u) - f x| ≤ (K : ℝ) * |μ| * ‖u‖ := by
    have hd := hf.dist_le_mul (x + μ • ι u) x
    rw [Real.dist_eq, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      ι.norm_map] at hd
    linarith
  have htri := abs_add_le (f (x + μ • ι u) - f x) (f x)
  rw [sub_add_cancel] at htri
  linarith

/-- Bochner integrability of `u ↦ f (x + μ • ι u)` under `stdGaussian F` for `L₁`-smooth `f`. -/
theorem integrable_subspaceGaussian_comp {L₁ : ℝ} {f : E → ℝ} {gradf : E → E}
    (hf : TauCeti.HasLipschitzGrad L₁ f gradf) (ι : F →ₗᵢ[ℝ] E) (μ : ℝ) (x : E) :
    Integrable (fun u : F ↦ f (x + μ • ι u)) (ProbabilityTheory.stdGaussian F) := by
  have hcont : Continuous fun u : F ↦ f (x + μ • ι u) :=
    hf.continuous.comp (continuous_const.add (continuous_const.smul ι.continuous))
  have h1 : Integrable (fun u : F ↦ ‖u‖) (ProbabilityTheory.stdGaussian F) := by
    simpa using ProbabilityTheory.integrable_norm_pow_stdGaussian_of_inner F 1
  have h2 := ProbabilityTheory.integrable_norm_pow_stdGaussian_of_inner F 2
  have hbound : Integrable (fun u : F ↦ |f x| + |μ| * ‖gradf x‖ * ‖u‖ + L₁ / 2 * μ ^ 2 * ‖u‖ ^ 2)
      (ProbabilityTheory.stdGaussian F) :=
    ((integrable_const _).add (h1.const_mul (|μ| * ‖gradf x‖))).add
      (h2.const_mul (L₁ / 2 * μ ^ 2))
  refine hbound.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun u ↦ ?_)
  rw [Real.norm_eq_abs]
  have hsand := hf.abs_sub_sub_inner_le x (x + μ • ι u)
  rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, ι.norm_map, mul_pow, sq_abs] at hsand
  have hin := abs_inner_smul_isometry_le ι μ (gradf x) u
  have htri1 := abs_add_le (f (x + μ • ι u) - f x - ⟪gradf x, μ • ι u⟫)
    (f x + ⟪gradf x, μ • ι u⟫)
  have htri2 := abs_add_le (f x) ⟪gradf x, μ • ι u⟫
  rw [show (f (x + μ • ι u) - f x - ⟪gradf x, μ • ι u⟫) + (f x + ⟪gradf x, μ • ι u⟫) =
    f (x + μ • ι u) by ring] at htri1
  linarith

/-- Bochner integrability of `u ↦ gradf (x + μ • ι u)` under `stdGaussian F` for `L₁`-smooth `f`. -/
theorem integrable_subspaceGaussian_grad_comp {L₁ : ℝ} {f : E → ℝ} {gradf : E → E}
    (hf : TauCeti.HasLipschitzGrad L₁ f gradf) (ι : F →ₗᵢ[ℝ] E) (μ : ℝ) (x : E) :
    Integrable (fun u : F ↦ gradf (x + μ • ι u)) (ProbabilityTheory.stdGaussian F) := by
  have hcont : Continuous fun u : F ↦ gradf (x + μ • ι u) :=
    hf.continuous_grad.comp (continuous_const.add (continuous_const.smul ι.continuous))
  have h1 : Integrable (fun u : F ↦ ‖u‖) (ProbabilityTheory.stdGaussian F) := by
    simpa using ProbabilityTheory.integrable_norm_pow_stdGaussian_of_inner F 1
  have hbound : Integrable (fun u : F ↦ ‖gradf x‖ + L₁ * |μ| * ‖u‖)
      (ProbabilityTheory.stdGaussian F) :=
    (integrable_const _).add (h1.const_mul (L₁ * |μ|))
  refine hbound.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun u ↦ ?_)
  calc ‖gradf (x + μ • ι u)‖
      ≤ ‖gradf x‖ + ‖gradf (x + μ • ι u) - gradf x‖ := norm_le_insert' _ _
    _ ≤ ‖gradf x‖ + L₁ * ‖(x + μ • ι u) - x‖ := add_le_add_right (hf.lipschitz _ _) _
    _ = ‖gradf x‖ + L₁ * |μ| * ‖u‖ := by
        rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, ι.norm_map]
        ring

/-- Lebesgue Gaussian density representation of `subspaceGaussianSmooth` on
`EuclideanSpace ℝ (Fin d)` when `f` has `L₁`-Lipschitz gradient. -/
theorem subspaceGaussianSmooth_eq_lebesgue_density {d : ℕ} {L₁ : ℝ} {f : E → ℝ} {gradf : E → E}
    (hf : TauCeti.HasLipschitzGrad L₁ f gradf)
    (ι : EuclideanSpace ℝ (Fin d) →ₗᵢ[ℝ] E) (μ : ℝ) (x : E) :
    subspaceGaussianSmooth ι f μ x =
      (∫ u : EuclideanSpace ℝ (Fin d), Real.exp (-‖u‖ ^ 2 / 2))⁻¹ *
        ∫ u : EuclideanSpace ℝ (Fin d), Real.exp (-‖u‖ ^ 2 / 2) * f (x + μ • ι u) := by
  rw [subspaceGaussianSmooth_def,
    ProbabilityTheory.integral_stdGaussian_eq_lebesgue_density
      (integrable_subspaceGaussian_comp hf ι μ x)]
  simp only [smul_eq_mul]

/-- Lebesgue Gaussian density representation of `subspaceGaussianSmooth` on
`EuclideanSpace ℝ (Fin d)` when `f` is globally `K`-Lipschitz. -/
theorem subspaceGaussianSmooth_eq_lebesgue_density_of_lipschitzWith {d : ℕ} {K : ℝ≥0} {f : E → ℝ}
    (hf : LipschitzWith K f) (ι : EuclideanSpace ℝ (Fin d) →ₗᵢ[ℝ] E) (μ : ℝ) (x : E) :
    subspaceGaussianSmooth ι f μ x =
      (∫ u : EuclideanSpace ℝ (Fin d), Real.exp (-‖u‖ ^ 2 / 2))⁻¹ *
        ∫ u : EuclideanSpace ℝ (Fin d), Real.exp (-‖u‖ ^ 2 / 2) * f (x + μ • ι u) := by
  rw [subspaceGaussianSmooth_def,
    ProbabilityTheory.integral_stdGaussian_eq_lebesgue_density
      (integrable_subspaceGaussian_comp_of_lipschitzWith hf ι μ x)]
  simp only [smul_eq_mul]

end Definitions

/-! ### Regularity preservation and uniform function approximation -/

section RegularityAndApprox

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

/-- Subspace Gaussian smoothing preserves global `K`-Lipschitz continuity. -/
theorem lipschitzWith_subspaceGaussianSmooth {K : ℝ≥0} {f : E → ℝ} (hf : LipschitzWith K f)
    (ι : F →ₗᵢ[ℝ] E) (μ : ℝ) : LipschitzWith K (subspaceGaussianSmooth ι f μ) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  have hix := integrable_subspaceGaussian_comp_of_lipschitzWith hf ι μ x
  have hiy := integrable_subspaceGaussian_comp_of_lipschitzWith hf ι μ y
  rw [Real.dist_eq, subspaceGaussianSmooth_def, subspaceGaussianSmooth_def, ← integral_sub hix hiy]
  calc |∫ u : F, (f (x + μ • ι u) - f (y + μ • ι u)) ∂(ProbabilityTheory.stdGaussian F)|
      = ‖∫ u : F, (f (x + μ • ι u) - f (y + μ • ι u)) ∂(ProbabilityTheory.stdGaussian F)‖ :=
        (Real.norm_eq_abs _).symm
    _ ≤ ∫ u : F, ‖f (x + μ • ι u) - f (y + μ • ι u)‖ ∂(ProbabilityTheory.stdGaussian F) :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ _u : F, (K : ℝ) * dist x y ∂(ProbabilityTheory.stdGaussian F) := by
        refine integral_mono (hix.sub hiy).norm (integrable_const _) fun u ↦ ?_
        rw [Real.norm_eq_abs, ← Real.dist_eq]
        simpa [dist_add_right] using hf.dist_le_mul (x + μ • ι u) (y + μ • ι u)
    _ = (K : ℝ) * dist x y := by simp

private lemma integral_inner_smul_isometry_stdGaussian_eq (ι : F →ₗᵢ[ℝ] E) (μ : ℝ) (v : E) :
    ∫ u : F, ⟪v, μ • ι u⟫ ∂(ProbabilityTheory.stdGaussian F) = 0 := by
  let L : F →L[ℝ] ℝ := (innerSL ℝ v).comp (μ • ι.toContinuousLinearMap)
  have hpt : (fun u : F ↦ ⟪v, μ • ι u⟫) = L := by
    ext u
    simp [L, real_inner_smul_right]
  rw [hpt]
  change ∫ u : F, L u ∂(ProbabilityTheory.stdGaussian F) = 0
  rw [L.integral_comp_comm integrable_id_stdGaussian,
    ProbabilityTheory.integral_id_stdGaussian, map_zero]

/-- Uniform function approximation error for subspace Gaussian smoothing of an `L₁`-smooth
function: `|subspaceGaussianSmooth ι f μ x - f x| ≤ μ ^ 2 / 2 * L₁ * Module.finrank ℝ F`. -/
theorem abs_subspaceGaussianSmooth_sub_le {L₁ : ℝ} {f : E → ℝ} {gradf : E → E}
    (hf : TauCeti.HasLipschitzGrad L₁ f gradf) (ι : F →ₗᵢ[ℝ] E) (μ : ℝ) (x : E) :
    |subspaceGaussianSmooth ι f μ x - f x| ≤ μ ^ 2 / 2 * L₁ * (Module.finrank ℝ F : ℝ) := by
  have hix := integrable_subspaceGaussian_comp hf ι μ x
  have hin_int := integrable_inner_smul_isometry ι μ (gradf x)
  have hsub1 : ∫ u : F, (f (x + μ • ι u) - f x) ∂(ProbabilityTheory.stdGaussian F) =
      subspaceGaussianSmooth ι f μ x - f x := by
    rw [integral_sub hix (integrable_const (f x)), integral_const, probReal_univ, one_smul,
      subspaceGaussianSmooth_def]
  have hsub_int : Integrable (fun u : F ↦ f (x + μ • ι u) - f x)
      (ProbabilityTheory.stdGaussian F) :=
    hix.sub (integrable_const (f x))
  have hdiff_eq : ∫ u : F, (f (x + μ • ι u) - f x - ⟪gradf x, μ • ι u⟫)
        ∂(ProbabilityTheory.stdGaussian F) =
      subspaceGaussianSmooth ι f μ x - f x := by
    rw [integral_sub hsub_int hin_int, hsub1,
      integral_inner_smul_isometry_stdGaussian_eq, sub_zero]
  rw [← hdiff_eq, ← Real.norm_eq_abs]
  have hrem_int : Integrable (fun u : F ↦ f (x + μ • ι u) - f x - ⟪gradf x, μ • ι u⟫)
      (ProbabilityTheory.stdGaussian F) :=
    hsub_int.sub hin_int
  have h2 := ProbabilityTheory.integrable_norm_pow_stdGaussian_of_inner F 2
  calc ‖∫ u : F, (f (x + μ • ι u) - f x - ⟪gradf x, μ • ι u⟫)
          ∂(ProbabilityTheory.stdGaussian F)‖
      ≤ ∫ u : F, ‖f (x + μ • ι u) - f x - ⟪gradf x, μ • ι u⟫‖
          ∂(ProbabilityTheory.stdGaussian F) :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ u : F, (μ ^ 2 / 2 * L₁) * ‖u‖ ^ 2 ∂(ProbabilityTheory.stdGaussian F) := by
        refine integral_mono hrem_int.norm (h2.const_mul (μ ^ 2 / 2 * L₁)) fun u ↦ ?_
        have hsand := hf.abs_sub_sub_inner_le x (x + μ • ι u)
        rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, ι.norm_map, mul_pow, sq_abs] at hsand
        rw [Real.norm_eq_abs]
        linarith
    _ = (μ ^ 2 / 2 * L₁) * ∫ u : F, ‖u‖ ^ 2 ∂(ProbabilityTheory.stdGaussian F) :=
        integral_const_mul _ _
    _ = μ ^ 2 / 2 * L₁ * (Module.finrank ℝ F : ℝ) := by
        rw [TauCeti.Probability.integral_norm_sq_stdGaussian F]

section HilbertDifferentiability

variable [CompleteSpace E]

/-- Differentiating under the Gaussian integral: `subspaceGaussianSmooth ι f μ` is Fréchet
differentiable everywhere with gradient `subspaceGaussianSmoothGrad ι gradf μ` whenever
`TauCeti.HasLipschitzGrad L₁ f gradf`. -/
theorem hasFDerivAt_subspaceGaussianSmooth {L₁ : ℝ} {f : E → ℝ} {gradf : E → E}
    (hf : TauCeti.HasLipschitzGrad L₁ f gradf) (ι : F →ₗᵢ[ℝ] E) (μ : ℝ) (x₀ : E) :
    HasFDerivAt (subspaceGaussianSmooth ι f μ)
      (innerSL ℝ (subspaceGaussianSmoothGrad ι gradf μ x₀)) x₀ := by
  let γ := ProbabilityTheory.stdGaussian F
  let G : E → F → ℝ := fun x u ↦ f (x + μ • ι u)
  let G' : E → F → E →L[ℝ] ℝ := fun x u ↦ innerSL ℝ (gradf (x + μ • ι u))
  have hG_meas : ∀ᶠ x in 𝓝 x₀, AEStronglyMeasurable (G x) γ := Eventually.of_forall fun x ↦
    (hf.continuous.comp
      (continuous_const.add (continuous_const.smul ι.continuous))).aestronglyMeasurable
  have hG_int : Integrable (G x₀) γ := integrable_subspaceGaussian_comp hf ι μ x₀
  have hg_cont : Continuous fun u : F ↦ gradf (x₀ + μ • ι u) :=
    hf.continuous_grad.comp (continuous_const.add (continuous_const.smul ι.continuous))
  have hG'_meas : AEStronglyMeasurable (G' x₀) γ :=
    ((innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).continuous.comp hg_cont).aestronglyMeasurable
  have h_bound : ∀ᵐ u ∂γ, ∀ x ∈ ball x₀ 1, ‖G' x u‖ ≤ ‖gradf x₀‖ + L₁ * (1 + |μ| * ‖u‖) := by
    refine Eventually.of_forall fun u x hx ↦ ?_
    rw [mem_ball, dist_eq_norm] at hx
    have hnorm : ‖G' x u‖ = ‖gradf (x + μ • ι u)‖ := innerSL_apply_norm ℝ _
    rw [hnorm]
    calc ‖gradf (x + μ • ι u)‖
        ≤ ‖gradf x₀‖ + ‖gradf (x + μ • ι u) - gradf x₀‖ := norm_le_insert' _ _
      _ ≤ ‖gradf x₀‖ + L₁ * ‖(x + μ • ι u) - x₀‖ := add_le_add_right (hf.lipschitz _ _) _
      _ ≤ ‖gradf x₀‖ + L₁ * (1 + |μ| * ‖u‖) := by
          refine add_le_add_right (mul_le_mul_of_nonneg_left ?_ hf.nonneg) _
          calc ‖(x + μ • ι u) - x₀‖
              = ‖(x - x₀) + μ • ι u‖ := by congr 1; abel
            _ ≤ ‖x - x₀‖ + ‖μ • ι u‖ := norm_add_le _ _
            _ = ‖x - x₀‖ + |μ| * ‖u‖ := by rw [norm_smul, Real.norm_eq_abs, ι.norm_map]
            _ ≤ 1 + |μ| * ‖u‖ := add_le_add hx.le le_rfl
  have h1 : Integrable (fun u : F ↦ ‖u‖) γ := by
    simpa using ProbabilityTheory.integrable_norm_pow_stdGaussian_of_inner F 1
  have hbound_int : Integrable (fun u : F ↦ ‖gradf x₀‖ + L₁ * (1 + |μ| * ‖u‖)) γ := by
    have heq : (fun u : F ↦ ‖gradf x₀‖ + L₁ * (1 + |μ| * ‖u‖)) =
        fun u : F ↦ (‖gradf x₀‖ + L₁) + (L₁ * |μ|) * ‖u‖ := by
      ext u
      ring
    rw [heq]
    exact (integrable_const _).add (h1.const_mul (L₁ * |μ|))
  have h_diff : ∀ᵐ u ∂γ, ∀ x ∈ ball x₀ 1, HasFDerivAt (G · u) (G' x u) x :=
    Eventually.of_forall fun u x _ ↦ by
      have hcomp := (hf.hasFDerivAt (x + μ • ι u)).comp x ((hasFDerivAt_id x).add_const (μ • ι u))
      simpa [G, G', Function.comp_def] using hcomp
  have hderiv := hasFDerivAt_integral_of_dominated_of_fderiv_le (ball_mem_nhds x₀ zero_lt_one)
    hG_meas hG_int hG'_meas h_bound hbound_int h_diff
  have hg_int : Integrable (fun u : F ↦ gradf (x₀ + μ • ι u)) γ :=
    integrable_subspaceGaussian_grad_comp hf ι μ x₀
  have hcomm : (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ) (subspaceGaussianSmoothGrad ι gradf μ x₀) =
      ∫ u : F, G' x₀ u ∂γ := by
    rw [subspaceGaussianSmoothGrad_def]
    exact ((innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).integral_comp_comm hg_int).symm
  rwa [← hcomm] at hderiv

/-- Subspace Gaussian smoothing preserves coordinate-free `L₁`-smoothness (`HasLipschitzGrad`). -/
theorem hasLipschitzGrad_subspaceGaussianSmooth {L₁ : ℝ} {f : E → ℝ} {gradf : E → E}
    (hf : TauCeti.HasLipschitzGrad L₁ f gradf) (ι : F →ₗᵢ[ℝ] E) (μ : ℝ) :
    TauCeti.HasLipschitzGrad L₁ (subspaceGaussianSmooth ι f μ)
      (subspaceGaussianSmoothGrad ι gradf μ) := by
  refine ⟨hf.nonneg, hasFDerivAt_subspaceGaussianSmooth hf ι μ, fun x y ↦ ?_⟩
  have hix := integrable_subspaceGaussian_grad_comp hf ι μ x
  have hiy := integrable_subspaceGaussian_grad_comp hf ι μ y
  rw [subspaceGaussianSmoothGrad_def, subspaceGaussianSmoothGrad_def, ← integral_sub hix hiy]
  calc ‖∫ u : F, (gradf (x + μ • ι u) - gradf (y + μ • ι u))
          ∂(ProbabilityTheory.stdGaussian F)‖
      ≤ ∫ u : F, ‖gradf (x + μ • ι u) - gradf (y + μ • ι u)‖
          ∂(ProbabilityTheory.stdGaussian F) :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ _u : F, L₁ * ‖x - y‖ ∂(ProbabilityTheory.stdGaussian F) := by
        refine integral_mono (hix.sub hiy).norm (integrable_const _) fun u ↦ ?_
        simpa [add_sub_add_right_eq_sub] using hf.lipschitz (x + μ • ι u) (y + μ • ι u)
    _ = L₁ * ‖x - y‖ := by simp

end HilbertDifferentiability

end RegularityAndApprox

/-! ### Projected gradient Stein identity, error bounds, and residual-feedback unbiasedness -/

section ProjectedGradAndEstimator

section AdjointHelper

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- Left-inverse property `ι† (ι u) = u` for the Hilbert-space adjoint of a linear isometry
`ι : F →ₗᵢ[ℝ] E`. -/
theorem adjoint_isometry_apply_self (ι : F →ₗᵢ[ℝ] E) (u : F) :
    ι.toContinuousLinearMap.adjoint (ι u) = u := by
  change (ι.toContinuousLinearMap.adjoint ∘L ι.toContinuousLinearMap) u = u
  rw [ι.adjoint_comp_self, one_apply_eq_self]

/-- Non-expansiveness `‖ι† x‖ ≤ ‖x‖` of the Hilbert-space adjoint of a linear isometry
`ι : F →ₗᵢ[ℝ] E`. -/
theorem norm_adjoint_isometry_le (ι : F →ₗᵢ[ℝ] E) (x : E) :
    ‖ι.toContinuousLinearMap.adjoint x‖ ≤ ‖x‖ := by
  have hop : ‖ι.toContinuousLinearMap‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ by simp [ι.norm_map]
  calc ‖ι.toContinuousLinearMap.adjoint x‖
      ≤ ‖ι.toContinuousLinearMap.adjoint‖ * ‖x‖ :=
        ι.toContinuousLinearMap.adjoint.le_opNorm x
    _ = ‖ι.toContinuousLinearMap‖ * ‖x‖ := by
        rw [ContinuousLinearMap.adjoint.norm_map]
    _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right hop (norm_nonneg x)
    _ = ‖x‖ := one_mul _

private lemma hasLipschitzGrad_comp_isometry {L₁ : ℝ} {f : E → ℝ} {gradf : E → E}
    (hf : TauCeti.HasLipschitzGrad L₁ f gradf) (ι : F →ₗᵢ[ℝ] E) (x : E) :
    TauCeti.HasLipschitzGrad L₁ (fun u : F ↦ f (x + ι u))
      (fun u : F ↦ ι.toContinuousLinearMap.adjoint (gradf (x + ι u))) := by
  refine ⟨hf.nonneg, fun u ↦ ?_, fun u v ↦ ?_⟩
  · have haff : HasFDerivAt (fun w : F ↦ x + ι w) ι.toContinuousLinearMap u :=
      ι.toContinuousLinearMap.hasFDerivAt.const_add x
    have hcomp := (hf.hasFDerivAt (x + ι u)).comp u haff
    refine hcomp.congr_fderiv ?_
    ext w
    simp [ι.toContinuousLinearMap.adjoint_inner_left]
  · rw [← map_sub]
    calc ‖ι.toContinuousLinearMap.adjoint (gradf (x + ι u) - gradf (x + ι v))‖
        ≤ ‖gradf (x + ι u) - gradf (x + ι v)‖ := norm_adjoint_isometry_le ι _
      _ ≤ L₁ * ‖(x + ι u) - (x + ι v)‖ := hf.lipschitz _ _
      _ = L₁ * ‖u - v‖ := by rw [add_sub_add_left_eq_sub, ← ι.map_sub, ι.norm_map]

end AdjointHelper

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

/-- Difference-quotient Stein identity for the subspace-projected Gaussian-smoothed gradient:
for any `L₁`-smooth `f`, linear isometry `ι : F →ₗᵢ[ℝ] E`, and `μ ≠ 0`,
`ι† (subspaceGaussianSmoothGrad ι gradf μ x) = ∫ u : F, ((f (x + μ • ι u) - f x) / μ) • u ∂γ_F`. -/
theorem adjoint_subspaceGaussianSmoothGrad_eq {L₁ : ℝ} {f : E → ℝ} {gradf : E → E}
    (hf : TauCeti.HasLipschitzGrad L₁ f gradf) (ι : F →ₗᵢ[ℝ] E) {μ : ℝ} (hμ : μ ≠ 0) (x : E) :
    ι.toContinuousLinearMap.adjoint (subspaceGaussianSmoothGrad ι gradf μ x) =
      ∫ u : F, ((f (x + μ • ι u) - f x) / μ) • u ∂(ProbabilityTheory.stdGaussian F) := by
  have hcomp := ProbabilityTheory.integral_sub_div_smul_stdGaussian_eq F
    (hasLipschitzGrad_comp_isometry hf ι x) hμ (0 : F)
  simp only [zero_add, ι.map_zero, add_zero, ι.map_smul] at hcomp
  rw [hcomp, subspaceGaussianSmoothGrad_def]
  exact (ι.toContinuousLinearMap.adjoint.integral_comp_comm
    (integrable_subspaceGaussian_grad_comp hf ι μ x)).symm

private lemma integral_inner_smul_stdGaussian_eq (v : F) :
    ∫ u : F, ⟪v, u⟫ • u ∂(ProbabilityTheory.stdGaussian F) = v := by
  have hlin : TauCeti.HasLipschitzGrad 0 (fun u : F ↦ ⟪v, u⟫) (fun _ ↦ v) :=
    ⟨le_rfl, fun _ ↦ (innerSL ℝ v).hasFDerivAt, fun _ _ ↦ by simp⟩
  have hstein := ProbabilityTheory.integral_sub_div_smul_stdGaussian_eq F hlin one_ne_zero (0 : F)
  simpa using hstein

omit [CompleteSpace E] in
private lemma integrable_sub_div_smul_stdGaussian {L₁ : ℝ} {f : E → ℝ} {gradf : E → E}
    (hf : TauCeti.HasLipschitzGrad L₁ f gradf) (ι : F →ₗᵢ[ℝ] E) {μ : ℝ} (hμ : μ ≠ 0) (x : E) :
    Integrable (fun u : F ↦ ((f (x + μ • ι u) - f x) / μ) • u)
      (ProbabilityTheory.stdGaussian F) := by
  have hcont : Continuous fun u : F ↦ ((f (x + μ • ι u) - f x) / μ) • u :=
    ((hf.continuous.comp (continuous_const.add (continuous_const.smul ι.continuous))).sub
      continuous_const).div_const μ |>.smul continuous_id
  have h2 := ProbabilityTheory.integrable_norm_pow_stdGaussian_of_inner F 2
  have h3 := ProbabilityTheory.integrable_norm_pow_stdGaussian_of_inner F 3
  have hbound : Integrable (fun u : F ↦ ‖gradf x‖ * ‖u‖ ^ 2 + L₁ / 2 * |μ| * ‖u‖ ^ 3)
      (ProbabilityTheory.stdGaussian F) :=
    (h2.const_mul ‖gradf x‖).add (h3.const_mul (L₁ / 2 * |μ|))
  refine hbound.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun u ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs, abs_div]
  have hsand := hf.abs_sub_sub_inner_le x (x + μ • ι u)
  rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, ι.norm_map, mul_pow, sq_abs] at hsand
  have hin := abs_inner_smul_isometry_le ι μ (gradf x) u
  have htri := abs_add_le (f (x + μ • ι u) - f x - ⟪gradf x, μ • ι u⟫) ⟪gradf x, μ • ι u⟫
  rw [sub_add_cancel] at htri
  have hnum : |f (x + μ • ι u) - f x| ≤ |μ| * (‖gradf x‖ * ‖u‖ + L₁ / 2 * |μ| * ‖u‖ ^ 2) := by
    calc |f (x + μ • ι u) - f x|
        ≤ L₁ / 2 * (μ ^ 2 * ‖u‖ ^ 2) + |μ| * ‖gradf x‖ * ‖u‖ := by linarith
      _ = |μ| * (‖gradf x‖ * ‖u‖ + L₁ / 2 * |μ| * ‖u‖ ^ 2) := by
          rw [← sq_abs μ]
          ring
  have hμ_abs : 0 < |μ| := abs_pos.mpr hμ
  have hdiv : |f (x + μ • ι u) - f x| / |μ| ≤ ‖gradf x‖ * ‖u‖ + L₁ / 2 * |μ| * ‖u‖ ^ 2 := by
    rw [div_le_iff₀ hμ_abs]
    linarith
  calc (|f (x + μ • ι u) - f x| / |μ|) * ‖u‖
      ≤ (‖gradf x‖ * ‖u‖ + L₁ / 2 * |μ| * ‖u‖ ^ 2) * ‖u‖ :=
        mul_le_mul_of_nonneg_right hdiv (norm_nonneg u)
    _ = ‖gradf x‖ * ‖u‖ ^ 2 + L₁ / 2 * |μ| * ‖u‖ ^ 3 := by ring

/-- Nesterov–Spokoiny cubic-moment bound for the subspace-projected smoothed gradient error:
`‖ι† (subspaceGaussianSmoothGrad ι gradf μ x - gradf x)‖ ≤ μ / 2 * L₁ * (finrank ℝ F + 3) ^ (3 / 2)`
for all `0 ≤ μ`. -/
theorem norm_adjoint_subspaceGaussianSmoothGrad_sub_le {L₁ : ℝ} {f : E → ℝ} {gradf : E → E}
    (hf : TauCeti.HasLipschitzGrad L₁ f gradf) (ι : F →ₗᵢ[ℝ] E) {μ : ℝ} (hμ : 0 ≤ μ) (x : E) :
    ‖ι.toContinuousLinearMap.adjoint (subspaceGaussianSmoothGrad ι gradf μ x - gradf x)‖ ≤
      μ / 2 * L₁ * ((Module.finrank ℝ F : ℝ) + 3) ^ ((3 : ℝ) / 2) := by
  rcases hμ.eq_or_lt with rfl | hμpos
  · simp
  · have hμne : μ ≠ 0 := hμpos.ne'
    let v : F := ι.toContinuousLinearMap.adjoint (gradf x)
    have hint1 := integrable_sub_div_smul_stdGaussian hf ι hμne x
    have hint2 : Integrable (fun u : F ↦ ⟪v, u⟫ • u) (ProbabilityTheory.stdGaussian F) := by
      have hcont : Continuous fun u : F ↦ ⟪v, u⟫ • u :=
        (continuous_const.inner continuous_id).smul continuous_id
      have h2 := ProbabilityTheory.integrable_norm_pow_stdGaussian_of_inner F 2
      refine (h2.const_mul ‖v‖).mono' hcont.aestronglyMeasurable (Eventually.of_forall fun u ↦ ?_)
      rw [norm_smul, Real.norm_eq_abs]
      calc |⟪v, u⟫| * ‖u‖
          ≤ (‖v‖ * ‖u‖) * ‖u‖ := mul_le_mul_of_nonneg_right (abs_real_inner_le_norm v u)
            (norm_nonneg u)
        _ = ‖v‖ * ‖u‖ ^ 2 := by ring
    have hv_eq : ι.toContinuousLinearMap.adjoint (gradf x) =
        ∫ u : F, ⟪v, u⟫ • u ∂(ProbabilityTheory.stdGaussian F) :=
      (integral_inner_smul_stdGaussian_eq v).symm
    have heq : ι.toContinuousLinearMap.adjoint (subspaceGaussianSmoothGrad ι gradf μ x - gradf x) =
        ∫ u : F, ((f (x + μ • ι u) - f x - ⟪gradf x, μ • ι u⟫) / μ) • u
          ∂(ProbabilityTheory.stdGaussian F) := by
      rw [map_sub, adjoint_subspaceGaussianSmoothGrad_eq hf ι hμne x, hv_eq,
        ← integral_sub hint1 hint2]
      refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
      have hv_inner : ⟪v, u⟫ = ⟪gradf x, ι u⟫ :=
        ι.toContinuousLinearMap.adjoint_inner_left u (gradf x)
      dsimp only
      rw [← sub_smul, hv_inner, real_inner_smul_right]
      congr 1
      field_simp
    rw [heq]
    have h3 := ProbabilityTheory.integrable_norm_pow_stdGaussian_of_inner F 3
    calc ‖∫ u : F, ((f (x + μ • ι u) - f x - ⟪gradf x, μ • ι u⟫) / μ) • u
            ∂(ProbabilityTheory.stdGaussian F)‖
        ≤ ∫ u : F, ‖((f (x + μ • ι u) - f x - ⟪gradf x, μ • ι u⟫) / μ) • u‖
            ∂(ProbabilityTheory.stdGaussian F) :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ u : F, (μ / 2 * L₁) * ‖u‖ ^ 3 ∂(ProbabilityTheory.stdGaussian F) := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
            (h3.const_mul (μ / 2 * L₁)) (Eventually.of_forall fun u ↦ ?_)
          dsimp only
          rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hμpos]
          have hsand := hf.abs_sub_sub_inner_le x (x + μ • ι u)
          rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, ι.norm_map, abs_of_pos hμpos,
            mul_pow] at hsand
          have hdiv : |f (x + μ • ι u) - f x - ⟪gradf x, μ • ι u⟫| / μ ≤
              μ / 2 * L₁ * ‖u‖ ^ 2 := by
            rw [div_le_iff₀ hμpos]
            linarith
          calc (|f (x + μ • ι u) - f x - ⟪gradf x, μ • ι u⟫| / μ) * ‖u‖
              ≤ (μ / 2 * L₁ * ‖u‖ ^ 2) * ‖u‖ :=
                mul_le_mul_of_nonneg_right hdiv (norm_nonneg u)
            _ = (μ / 2 * L₁) * ‖u‖ ^ 3 := by ring
      _ = (μ / 2 * L₁) * ∫ u : F, ‖u‖ ^ 3 ∂(ProbabilityTheory.stdGaussian F) :=
          integral_const_mul _ _
      _ ≤ μ / 2 * L₁ * ((Module.finrank ℝ F : ℝ) + 3) ^ ((3 : ℝ) / 2) :=
          mul_le_mul_of_nonneg_left (ProbabilityTheory.integral_norm_pow_three_stdGaussian_le F)
            (mul_nonneg (div_nonneg hμ zero_le_two) hf.nonneg)

/-- Ambient smoothed gradient deviation bound:
`‖subspaceGaussianSmoothGrad ι gradf μ x - gradf x‖ ≤ μ * L₁ * Real.sqrt (Module.finrank ℝ F)`
for all `0 ≤ μ`. -/
theorem norm_subspaceGaussianSmoothGrad_sub_le {L₁ : ℝ} {f : E → ℝ} {gradf : E → E}
    (hf : TauCeti.HasLipschitzGrad L₁ f gradf) (ι : F →ₗᵢ[ℝ] E) {μ : ℝ} (hμ : 0 ≤ μ) (x : E) :
    ‖subspaceGaussianSmoothGrad ι gradf μ x - gradf x‖ ≤
      μ * L₁ * Real.sqrt (Module.finrank ℝ F) := by
  have hg_int := integrable_subspaceGaussian_grad_comp hf ι μ x
  have h1 : Integrable (fun u : F ↦ ‖u‖) (ProbabilityTheory.stdGaussian F) := by
    simpa using ProbabilityTheory.integrable_norm_pow_stdGaussian_of_inner F 1
  have hsub : ∫ u : F, (gradf (x + μ • ι u) - gradf x) ∂(ProbabilityTheory.stdGaussian F) =
      subspaceGaussianSmoothGrad ι gradf μ x - gradf x := by
    rw [integral_sub hg_int (integrable_const (gradf x)), integral_const, probReal_univ,
      one_smul, subspaceGaussianSmoothGrad_def]
  rw [← hsub]
  calc ‖∫ u : F, (gradf (x + μ • ι u) - gradf x) ∂(ProbabilityTheory.stdGaussian F)‖
      ≤ ∫ u : F, ‖gradf (x + μ • ι u) - gradf x‖ ∂(ProbabilityTheory.stdGaussian F) :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ u : F, (μ * L₁) * ‖u‖ ∂(ProbabilityTheory.stdGaussian F) := by
        refine integral_mono (hg_int.sub (integrable_const (gradf x))).norm
          (h1.const_mul (μ * L₁)) fun u ↦ ?_
        calc ‖gradf (x + μ • ι u) - gradf x‖
            ≤ L₁ * ‖(x + μ • ι u) - x‖ := hf.lipschitz _ _
          _ = (μ * L₁) * ‖u‖ := by
              rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hμ, ι.norm_map]
              ring
    _ = (μ * L₁) * ∫ u : F, ‖u‖ ∂(ProbabilityTheory.stdGaussian F) :=
        integral_const_mul _ _
    _ ≤ μ * L₁ * Real.sqrt (Module.finrank ℝ F) :=
        mul_le_mul_of_nonneg_left (ProbabilityTheory.integral_norm_stdGaussian_le_of_inner F)
          (mul_nonneg hμ hf.nonneg)

/-- First-moment square-root dimension bound for the subspace-projected smoothed gradient error:
`‖ι† (subspaceGaussianSmoothGrad ι gradf μ x - gradf x)‖ ≤ μ * L₁ * Real.sqrt (Module.finrank ℝ F)`
for all `0 ≤ μ`. -/
theorem norm_adjoint_subspaceGaussianSmoothGrad_sub_le_sqrt {L₁ : ℝ} {f : E → ℝ} {gradf : E → E}
    (hf : TauCeti.HasLipschitzGrad L₁ f gradf) (ι : F →ₗᵢ[ℝ] E) {μ : ℝ} (hμ : 0 ≤ μ) (x : E) :
    ‖ι.toContinuousLinearMap.adjoint (subspaceGaussianSmoothGrad ι gradf μ x - gradf x)‖ ≤
      μ * L₁ * Real.sqrt (Module.finrank ℝ F) :=
  (norm_adjoint_isometry_le ι _).trans (norm_subspaceGaussianSmoothGrad_sub_le hf ι hμ x)

omit [CompleteSpace E] in
private lemma residualFeedbackEst_decompose {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {L₁ : ℝ} {f : E → ℝ} {gradf : E → E} (hf : TauCeti.HasLipschitzGrad L₁ f gradf)
    (ι : F →ₗᵢ[ℝ] E) {μ : ℝ} (hμ : μ ≠ 0) (x : E) {U : Ω → F}
    (hU : ProbabilityTheory.HasLaw U (ProbabilityTheory.stdGaussian F) P)
    {Z : Ω → ℝ} (hZ : Integrable Z P) (hZU : ProbabilityTheory.IndepFun Z U P) :
    let φ : F → F := fun u ↦ ((f (x + μ • ι u) - f x) / μ) • u
    let Y : Ω → ℝ := fun ω ↦ (f x - Z ω) / μ
    Integrable φ (ProbabilityTheory.stdGaussian F) ∧
      Integrable (fun ω ↦ φ (U ω)) P ∧
      Integrable Y P ∧
      Integrable U P ∧
      ProbabilityTheory.IndepFun Y U P ∧
      Integrable (fun ω ↦ Y ω • U ω) P := by
  have hP : IsProbabilityMeasure P := hU.isProbabilityMeasure
  let φ : F → F := fun u ↦ ((f (x + μ • ι u) - f x) / μ) • u
  let Y : Ω → ℝ := fun ω ↦ (f x - Z ω) / μ
  have hφ_int : Integrable φ (ProbabilityTheory.stdGaussian F) :=
    integrable_sub_div_smul_stdGaussian hf ι hμ x
  have hφU_int : Integrable (fun ω ↦ φ (U ω)) P := hU.integrable_fun_comp hφ_int
  have hY_int : Integrable Y P := by
    have hY_eq : Y = fun ω ↦ μ⁻¹ * f x - μ⁻¹ * Z ω := by
      ext ω
      simp only [Y, div_eq_inv_mul]
      ring
    rw [hY_eq]
    exact (integrable_const (μ⁻¹ * f x)).sub (hZ.const_mul μ⁻¹)
  have hU_int : Integrable U P := hU.integrable integrable_id_stdGaussian
  have hYU_indep : ProbabilityTheory.IndepFun Y U P := by
    have hY_comp : Y = (fun z : ℝ ↦ (f x - z) / μ) ∘ Z := rfl
    have hU_comp : U = id ∘ U := rfl
    rw [hY_comp, hU_comp]
    exact hZU.comp (by fun_prop : Measurable fun z : ℝ ↦ (f x - z) / μ) measurable_id
  have hYU_int : Integrable (fun ω ↦ Y ω • U ω) P := hYU_indep.integrable_smul hY_int hU_int
  exact ⟨hφ_int, hφU_int, hY_int, hU_int, hYU_indep, hYU_int⟩

omit [CompleteSpace E] in
/-- Bochner integrability of the one-point residual-feedback gradient estimator
`ω ↦ ((f (x + μ • ι (U ω)) - Z ω) / μ) • ι (U ω)` when `U` has law `stdGaussian F` and `Z` is
integrable and independent of `U`. -/
theorem integrable_residualFeedbackEst {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {L₁ : ℝ} {f : E → ℝ} {gradf : E → E} (hf : TauCeti.HasLipschitzGrad L₁ f gradf)
    (ι : F →ₗᵢ[ℝ] E) {μ : ℝ} (hμ : μ ≠ 0) (x : E) {U : Ω → F}
    (hU : ProbabilityTheory.HasLaw U (ProbabilityTheory.stdGaussian F) P)
    {Z : Ω → ℝ} (hZ : Integrable Z P) (hZU : ProbabilityTheory.IndepFun Z U P) :
    Integrable (fun ω ↦ ((f (x + μ • ι (U ω)) - Z ω) / μ) • ι (U ω)) P := by
  let φ : F → F := fun u ↦ ((f (x + μ • ι u) - f x) / μ) • u
  let Y : Ω → ℝ := fun ω ↦ (f x - Z ω) / μ
  rcases residualFeedbackEst_decompose hf ι hμ x hU hZ hZU with
    ⟨_, hφU_int, _, _, _, hYU_int⟩
  have hιφU_int : Integrable (fun ω ↦ ι (φ (U ω))) P :=
    ι.toContinuousLinearMap.integrable_comp hφU_int
  have hιYU_int : Integrable (fun ω ↦ ι (Y ω • U ω)) P :=
    ι.toContinuousLinearMap.integrable_comp hYU_int
  have hsum_eq : (fun ω ↦ ((f (x + μ • ι (U ω)) - Z ω) / μ) • ι (U ω)) =
      fun ω ↦ ι (φ (U ω)) + ι (Y ω • U ω) := by
    ext ω
    simp only [φ, Y, ι.map_smul, ← add_smul]
    congr 1
    ring
  rw [hsum_eq]
  exact hιφU_int.add hιYU_int

/-- Unbiasedness of the one-point residual-feedback gradient estimator: for `L₁`-smooth `f`,
`μ ≠ 0`, `U` with law `stdGaussian F`, and integrable `Z` independent of `U`,
`∫ ω, ((f (x + μ • ι (U ω)) - Z ω) / μ) • ι (U ω) ∂P =`
`ι (ι† (subspaceGaussianSmoothGrad ι gradf μ x))`. -/
theorem integral_residualFeedbackEst_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {L₁ : ℝ} {f : E → ℝ} {gradf : E → E} (hf : TauCeti.HasLipschitzGrad L₁ f gradf)
    (ι : F →ₗᵢ[ℝ] E) {μ : ℝ} (hμ : μ ≠ 0) (x : E) {U : Ω → F}
    (hU : ProbabilityTheory.HasLaw U (ProbabilityTheory.stdGaussian F) P)
    {Z : Ω → ℝ} (hZ : Integrable Z P) (hZU : ProbabilityTheory.IndepFun Z U P) :
    ∫ ω, ((f (x + μ • ι (U ω)) - Z ω) / μ) • ι (U ω) ∂P =
      ι (ι.toContinuousLinearMap.adjoint (subspaceGaussianSmoothGrad ι gradf μ x)) := by
  let φ : F → F := fun u ↦ ((f (x + μ • ι u) - f x) / μ) • u
  let Y : Ω → ℝ := fun ω ↦ (f x - Z ω) / μ
  rcases residualFeedbackEst_decompose hf ι hμ x hU hZ hZU with
    ⟨hφ_int, hφU_int, hY_int, hU_int, hYU_indep, hYU_int⟩
  have hιφU_int : Integrable (fun ω ↦ ι (φ (U ω))) P :=
    ι.toContinuousLinearMap.integrable_comp hφU_int
  have hιYU_int : Integrable (fun ω ↦ ι (Y ω • U ω)) P :=
    ι.toContinuousLinearMap.integrable_comp hYU_int
  have hsum_eq : (fun ω ↦ ((f (x + μ • ι (U ω)) - Z ω) / μ) • ι (U ω)) =
      fun ω ↦ ι (φ (U ω)) + ι (Y ω • U ω) := by
    ext ω
    simp only [φ, Y, ι.map_smul, ← add_smul]
    congr 1
    ring
  rw [hsum_eq, integral_add hιφU_int hιYU_int]
  have hterm1 : ∫ ω, ι (φ (U ω)) ∂P =
      ι (ι.toContinuousLinearMap.adjoint (subspaceGaussianSmoothGrad ι gradf μ x)) := by
    change ∫ ω, ι.toContinuousLinearMap (φ (U ω)) ∂P = _
    rw [ι.toContinuousLinearMap.integral_comp_comm hφU_int]
    change ι (∫ ω, (φ ∘ U) ω ∂P) = _
    rw [hU.integral_comp hφ_int.aestronglyMeasurable,
      ← adjoint_subspaceGaussianSmoothGrad_eq hf ι hμ x]
  have hterm2 : ∫ ω, ι (Y ω • U ω) ∂P = 0 := by
    change ∫ ω, ι.toContinuousLinearMap (Y ω • U ω) ∂P = 0
    rw [ι.toContinuousLinearMap.integral_comp_comm hYU_int]
    change ι (∫ ω, Y ω • U ω ∂P) = 0
    rw [hYU_indep.integral_fun_smul_eq_smul_integral hY_int.aestronglyMeasurable
      hU_int.aestronglyMeasurable, hU.integral_eq, ProbabilityTheory.integral_id_stdGaussian,
      smul_zero, ι.map_zero]
  rw [hterm1, hterm2, add_zero]

end ProjectedGradAndEstimator

/-! ### Full-space Nesterov–Spokoiny Gaussian smoothing corollaries -/

section FullSpaceCorollaries

section IdAdjointHelper

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

private lemma id_toContinuousLinearMap_adjoint :
    (LinearIsometry.id : F →ₗᵢ[ℝ] F).toContinuousLinearMap.adjoint = 1 := by
  have hid : (LinearIsometry.id : F →ₗᵢ[ℝ] F).toContinuousLinearMap = 1 := by
    ext x
    rfl
  rw [hid, ContinuousLinearMap.adjoint_one]

end IdAdjointHelper

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

/-- Lebesgue Gaussian density representation of full-space `fullGaussianSmooth` on
`EuclideanSpace ℝ (Fin d)` when `f` has `L₁`-Lipschitz gradient. -/
theorem fullGaussianSmooth_eq_lebesgue_density {d : ℕ} {L₁ : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf : TauCeti.HasLipschitzGrad L₁ f gradf) (μ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    fullGaussianSmooth f μ x =
      (∫ u : EuclideanSpace ℝ (Fin d), Real.exp (-‖u‖ ^ 2 / 2))⁻¹ *
        ∫ u : EuclideanSpace ℝ (Fin d), Real.exp (-‖u‖ ^ 2 / 2) * f (x + μ • u) :=
  subspaceGaussianSmooth_eq_lebesgue_density hf LinearIsometry.id μ x

/-- Lebesgue Gaussian density representation of full-space `fullGaussianSmooth` on
`EuclideanSpace ℝ (Fin d)` when `f` is globally `K`-Lipschitz. -/
theorem fullGaussianSmooth_eq_lebesgue_density_of_lipschitzWith {d : ℕ} {K : ℝ≥0}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : LipschitzWith K f) (μ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    fullGaussianSmooth f μ x =
      (∫ u : EuclideanSpace ℝ (Fin d), Real.exp (-‖u‖ ^ 2 / 2))⁻¹ *
        ∫ u : EuclideanSpace ℝ (Fin d), Real.exp (-‖u‖ ^ 2 / 2) * f (x + μ • u) :=
  subspaceGaussianSmooth_eq_lebesgue_density_of_lipschitzWith hf LinearIsometry.id μ x

/-- Full-space Gaussian smoothing preserves global `K`-Lipschitz continuity. -/
theorem lipschitzWith_fullGaussianSmooth {K : ℝ≥0} {f : F → ℝ} (hf : LipschitzWith K f) (μ : ℝ) :
    LipschitzWith K (fullGaussianSmooth f μ) :=
  lipschitzWith_subspaceGaussianSmooth hf LinearIsometry.id μ

/-- Differentiating under the full-space Gaussian integral: `fullGaussianSmooth f μ` has gradient
`fullGaussianSmoothGrad gradf μ` whenever `TauCeti.HasLipschitzGrad L₁ f gradf`. -/
theorem hasFDerivAt_fullGaussianSmooth {L₁ : ℝ} {f : F → ℝ} {gradf : F → F}
    (hf : TauCeti.HasLipschitzGrad L₁ f gradf) (μ : ℝ) (x₀ : F) :
    HasFDerivAt (fullGaussianSmooth f μ) (innerSL ℝ (fullGaussianSmoothGrad gradf μ x₀)) x₀ :=
  hasFDerivAt_subspaceGaussianSmooth hf LinearIsometry.id μ x₀

/-- Full-space Gaussian smoothing preserves coordinate-free `L₁`-smoothness (`HasLipschitzGrad`). -/
theorem hasLipschitzGrad_fullGaussianSmooth {L₁ : ℝ} {f : F → ℝ} {gradf : F → F}
    (hf : TauCeti.HasLipschitzGrad L₁ f gradf) (μ : ℝ) :
    TauCeti.HasLipschitzGrad L₁ (fullGaussianSmooth f μ) (fullGaussianSmoothGrad gradf μ) :=
  hasLipschitzGrad_subspaceGaussianSmooth hf LinearIsometry.id μ

/-- Uniform function approximation bound for full-space Gaussian smoothing:
`|fullGaussianSmooth f μ x - f x| ≤ μ ^ 2 / 2 * L₁ * Module.finrank ℝ F`. -/
theorem abs_fullGaussianSmooth_sub_le {L₁ : ℝ} {f : F → ℝ} {gradf : F → F}
    (hf : TauCeti.HasLipschitzGrad L₁ f gradf) (μ : ℝ) (x : F) :
    |fullGaussianSmooth f μ x - f x| ≤ μ ^ 2 / 2 * L₁ * (Module.finrank ℝ F : ℝ) :=
  abs_subspaceGaussianSmooth_sub_le hf LinearIsometry.id μ x

/-- Difference-quotient Stein identity for the full-space Gaussian-smoothed gradient:
for `μ ≠ 0`, `fullGaussianSmoothGrad gradf μ x = ∫ u : F, ((f (x + μ • u) - f x) / μ) • u ∂γ_F`. -/
theorem fullGaussianSmoothGrad_eq {L₁ : ℝ} {f : F → ℝ} {gradf : F → F}
    (hf : TauCeti.HasLipschitzGrad L₁ f gradf) {μ : ℝ} (hμ : μ ≠ 0) (x : F) :
    fullGaussianSmoothGrad gradf μ x =
      ∫ u : F, ((f (x + μ • u) - f x) / μ) • u ∂(ProbabilityTheory.stdGaussian F) := by
  have h := adjoint_subspaceGaussianSmoothGrad_eq hf LinearIsometry.id hμ x
  rw [id_toContinuousLinearMap_adjoint, one_apply_eq_self] at h
  exact h

/-- Nesterov–Spokoiny cubic-moment bound for the full-space smoothed gradient error:
`‖fullGaussianSmoothGrad gradf μ x - gradf x‖ ≤ μ / 2 * L₁ * (Module.finrank ℝ F + 3) ^ (3 / 2)`
for all `0 ≤ μ`. -/
theorem norm_fullGaussianSmoothGrad_sub_le {L₁ : ℝ} {f : F → ℝ} {gradf : F → F}
    (hf : TauCeti.HasLipschitzGrad L₁ f gradf) {μ : ℝ} (hμ : 0 ≤ μ) (x : F) :
    ‖fullGaussianSmoothGrad gradf μ x - gradf x‖ ≤
      μ / 2 * L₁ * ((Module.finrank ℝ F : ℝ) + 3) ^ ((3 : ℝ) / 2) := by
  have h := norm_adjoint_subspaceGaussianSmoothGrad_sub_le hf LinearIsometry.id hμ x
  rw [id_toContinuousLinearMap_adjoint, one_apply_eq_self] at h
  exact h

/-- First-moment square-root dimension bound for the full-space smoothed gradient error:
`‖fullGaussianSmoothGrad gradf μ x - gradf x‖ ≤ μ * L₁ * Real.sqrt (Module.finrank ℝ F)`
for all `0 ≤ μ`. -/
theorem norm_fullGaussianSmoothGrad_sub_le_sqrt {L₁ : ℝ} {f : F → ℝ} {gradf : F → F}
    (hf : TauCeti.HasLipschitzGrad L₁ f gradf) {μ : ℝ} (hμ : 0 ≤ μ) (x : F) :
    ‖fullGaussianSmoothGrad gradf μ x - gradf x‖ ≤ μ * L₁ * Real.sqrt (Module.finrank ℝ F) :=
  norm_subspaceGaussianSmoothGrad_sub_le hf LinearIsometry.id hμ x

/-- Unbiasedness of the full-space one-point residual-feedback gradient estimator:
`∫ ω, ((f (x + μ • U ω) - Z ω) / μ) • U ω ∂P = fullGaussianSmoothGrad gradf μ x`. -/
theorem integral_fullGaussianResidualFeedbackEst_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {L₁ : ℝ} {f : F → ℝ} {gradf : F → F} (hf : TauCeti.HasLipschitzGrad L₁ f gradf)
    {μ : ℝ} (hμ : μ ≠ 0) (x : F) {U : Ω → F}
    (hU : ProbabilityTheory.HasLaw U (ProbabilityTheory.stdGaussian F) P)
    {Z : Ω → ℝ} (hZ : Integrable Z P) (hZU : ProbabilityTheory.IndepFun Z U P) :
    ∫ ω, ((f (x + μ • U ω) - Z ω) / μ) • U ω ∂P = fullGaussianSmoothGrad gradf μ x := by
  have h := integral_residualFeedbackEst_eq hf LinearIsometry.id hμ x hU hZ hZU
  rw [id_toContinuousLinearMap_adjoint, one_apply_eq_self] at h
  exact h

end FullSpaceCorollaries

/-! ### Closed-form quadratic evaluation and `EuclideanSpace ℝ (Fin 2)` witness -/

section Witnesses

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

/-- Exact closed-form evaluation of `subspaceGaussianSmooth` on `y ↦ ‖y‖ ^ 2 / 2`:
`subspaceGaussianSmooth ι (fun y ↦ ‖y‖ ^ 2 / 2) μ x = ‖x‖ ^ 2 / 2 + μ ^ 2 / 2 * finrank ℝ F`. -/
theorem subspaceGaussianSmooth_half_norm_sq (ι : F →ₗᵢ[ℝ] E) (μ : ℝ) (x : E) :
    subspaceGaussianSmooth ι (fun y : E ↦ ‖y‖ ^ 2 / 2) μ x =
      ‖x‖ ^ 2 / 2 + μ ^ 2 / 2 * (Module.finrank ℝ F : ℝ) := by
  have hexp : ∀ u : F, ‖x + μ • ι u‖ ^ 2 / 2 =
      ‖x‖ ^ 2 / 2 + ⟪x, μ • ι u⟫ + (μ ^ 2 / 2) * ‖u‖ ^ 2 := fun u ↦ by
    rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, ι.norm_map,
      mul_pow, sq_abs]
    ring
  have hin := integrable_inner_smul_isometry ι μ x
  have h2 := ProbabilityTheory.integrable_norm_pow_stdGaussian_of_inner F 2
  have hsq : Integrable (fun u : F ↦ (μ ^ 2 / 2) * ‖u‖ ^ 2) (ProbabilityTheory.stdGaussian F) :=
    h2.const_mul (μ ^ 2 / 2)
  have h1 : Integrable (fun u : F ↦ ‖x‖ ^ 2 / 2 + ⟪x, μ • ι u⟫)
      (ProbabilityTheory.stdGaussian F) :=
    (integrable_const (‖x‖ ^ 2 / 2)).add hin
  rw [subspaceGaussianSmooth_def]
  simp_rw [hexp]
  change ∫ u : F, (‖x‖ ^ 2 / 2 + ⟪x, μ • ι u⟫ + (μ ^ 2 / 2) * ‖u‖ ^ 2)
      ∂(ProbabilityTheory.stdGaussian F) = _
  rw [integral_add h1 hsq, integral_add (integrable_const (‖x‖ ^ 2 / 2)) hin,
    integral_const_mul, TauCeti.Probability.integral_norm_sq_stdGaussian F,
    integral_const, probReal_univ, one_smul,
    integral_inner_smul_isometry_stdGaussian_eq, add_zero]

/-- Subspace Gaussian smoothing leaves the identity gradient field invariant:
`subspaceGaussianSmoothGrad ι id μ x = x`. -/
theorem subspaceGaussianSmoothGrad_id [CompleteSpace E] (ι : F →ₗᵢ[ℝ] E) (μ : ℝ) (x : E) :
    subspaceGaussianSmoothGrad ι id μ x = x := by
  have hsmul : Integrable (fun u : F ↦ μ • ι u) (ProbabilityTheory.stdGaussian F) :=
    (ι.toContinuousLinearMap.integrable_comp integrable_id_stdGaussian).smul μ
  rw [subspaceGaussianSmoothGrad_def]
  simp_rw [id_eq]
  change ∫ u : F, (x + μ • ι u) ∂(ProbabilityTheory.stdGaussian F) = x
  rw [integral_add (integrable_const x) hsmul, integral_smul,
    integral_const, probReal_univ, one_smul,
    LinearIsometry.integral_comp_comm ι (fun u : F ↦ u),
    ProbabilityTheory.integral_id_stdGaussian, ι.map_zero, smul_zero, add_zero]

/-- Exact closed-form evaluation of `fullGaussianSmooth` on `y ↦ ‖y‖ ^ 2 / 2`:
`fullGaussianSmooth (fun y ↦ ‖y‖ ^ 2 / 2) μ x = ‖x‖ ^ 2 / 2 + μ ^ 2 / 2 * finrank ℝ F`. -/
theorem fullGaussianSmooth_half_norm_sq (μ : ℝ) (x : F) :
    fullGaussianSmooth (fun y : F ↦ ‖y‖ ^ 2 / 2) μ x =
      ‖x‖ ^ 2 / 2 + μ ^ 2 / 2 * (Module.finrank ℝ F : ℝ) :=
  subspaceGaussianSmooth_half_norm_sq LinearIsometry.id μ x

/-- Full-space Gaussian smoothing leaves the identity gradient field invariant:
`fullGaussianSmoothGrad id μ x = x`. -/
theorem fullGaussianSmoothGrad_id (μ : ℝ) (x : F) : fullGaussianSmoothGrad id μ x = x :=
  subspaceGaussianSmoothGrad_id LinearIsometry.id μ x

private noncomputable def coord1Isometry :
    EuclideanSpace ℝ (Fin 1) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toLinearMap :=
    { toFun := fun t ↦ WithLp.toLp 2 ![t 0, 0]
      map_add' := fun t s ↦ by
        ext i
        fin_cases i <;> simp
      map_smul' := fun c t ↦ by
        ext i
        fin_cases i <;> simp }
  norm_map' := fun t ↦ by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_one]
    simp

/-- Concrete non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` with proper 1-dimensional subspace
`EuclideanSpace ℝ (Fin 1)` and product probability space `ℝ × EuclideanSpace ℝ (Fin 1)`:
simultaneously verifies `TauCeti.HasLipschitzGrad`, exact quadratic evaluation of
`subspaceGaussianSmooth` and `fullGaussianSmooth` (attaining equality in
`abs_subspaceGaussianSmooth_sub_le`), gradient invariance, and unbiasedness of the one-point
residual-feedback estimator. -/
theorem exists_euclidean_fin2_gaussianSmoothing_witness :
    ∃ (x : EuclideanSpace ℝ (Fin 2)) (f : EuclideanSpace ℝ (Fin 2) → ℝ)
      (ι : EuclideanSpace ℝ (Fin 1) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)),
      x ≠ 0 ∧
      TauCeti.HasLipschitzGrad 1 f id ∧
      subspaceGaussianSmooth ι f 2 x = 29 / 2 ∧
      fullGaussianSmooth f 2 x = 33 / 2 ∧
      subspaceGaussianSmoothGrad ι id 2 x = x ∧
      fullGaussianSmoothGrad id 2 x = x ∧
      ∫ ω : ℝ × EuclideanSpace ℝ (Fin 1),
          ((f (x + (2 : ℝ) • ι ω.2) - ω.1) / 2) • ι ω.2
            ∂((Measure.dirac (7 : ℝ)).prod
              (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 1)))) =
        WithLp.toLp 2 (![3, 0] : Fin 2 → ℝ) := by
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3, 4]
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ ‖y‖ ^ 2 / 2
  have hx_sq : ‖x‖ ^ 2 = 25 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    norm_num [x]
  have hx_ne : x ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hx_sq; norm_num at hx_sq
  have hsub_val : subspaceGaussianSmooth coord1Isometry f 2 x = 29 / 2 := by
    rw [subspaceGaussianSmooth_half_norm_sq, hx_sq, finrank_euclideanSpace_fin]
    norm_num
  have hfull_val : fullGaussianSmooth f 2 x = 33 / 2 := by
    rw [fullGaussianSmooth_half_norm_sq, hx_sq, finrank_euclideanSpace_fin]
    norm_num
  let P : Measure (ℝ × EuclideanSpace ℝ (Fin 1)) :=
    (Measure.dirac (7 : ℝ)).prod (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 1)))
  have hU : ProbabilityTheory.HasLaw (Prod.snd : ℝ × EuclideanSpace ℝ (Fin 1) → _)
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 1))) P :=
    measurePreserving_snd.hasLaw
  have hZ : Integrable (Prod.fst : ℝ × EuclideanSpace ℝ (Fin 1) → ℝ) P :=
    measurePreserving_fst.hasLaw.integrable (integrable_dirac (by norm_num))
  have hZU : ProbabilityTheory.IndepFun (Prod.fst : ℝ × EuclideanSpace ℝ (Fin 1) → ℝ)
      (Prod.snd : ℝ × EuclideanSpace ℝ (Fin 1) → _) P :=
    ProbabilityTheory.indepFun_prod measurable_id measurable_id
  have hest : ∫ ω : ℝ × EuclideanSpace ℝ (Fin 1),
      ((f (x + (2 : ℝ) • coord1Isometry ω.2) - ω.1) / 2) • coord1Isometry ω.2 ∂P =
      WithLp.toLp 2 (![3, 0] : Fin 2 → ℝ) := by
    rw [integral_residualFeedbackEst_eq TauCeti.hasLipschitzGrad_half_norm_sq coord1Isometry
      two_ne_zero x hU hZ hZU, subspaceGaussianSmoothGrad_id]
    have hadj : coord1Isometry.toContinuousLinearMap.adjoint x =
        WithLp.toLp 2 (![3] : Fin 1 → ℝ) := by
      refine ext_inner_right ℝ fun u ↦ ?_
      rw [coord1Isometry.toContinuousLinearMap.adjoint_inner_left]
      change ⟪x, coord1Isometry u⟫ = ⟪WithLp.toLp 2 (![3] : Fin 1 → ℝ), u⟫
      rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct, Fin.sum_univ_two, x, coord1Isometry]
    rw [hadj]
    ext i
    fin_cases i <;> simp [coord1Isometry]
  exact ⟨x, f, coord1Isometry, hx_ne, TauCeti.hasLipschitzGrad_half_norm_sq, hsub_val, hfull_val,
    subspaceGaussianSmoothGrad_id coord1Isometry 2 x, fullGaussianSmoothGrad_id 2 x, hest⟩

end Witnesses

end Optimization

end
