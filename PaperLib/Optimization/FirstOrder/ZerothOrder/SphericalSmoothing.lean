/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import TauCeti.Probability.Distributions.Uniform.Ball.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.Probability.Distributions.Uniform.Sphere.Moments

/-!
# Spherical Ball Smoothing, Two-Point Finite Differences, and Isotropic Moments

Coordinate-free analytical and probabilistic foundations for zeroth-order optimization on real
Hilbert and finite-dimensional real inner product spaces: `PaperLib.Optimization.IsGradSmooth`,
`PaperLib.Optimization.sphericalSmooth`, `PaperLib.Optimization.twoPointDiff`, Leibniz
differentiation and smoothing bias bounds, Flaxman–Kalai–McMahan spherical gradient identities,
isotropic directional $L^p$ moment and tail bounds (`0 < p ≤ 2`), and planar benchmark and
lower-bound sharpness witnesses.

## Main declarations

* `PaperLib.Optimization.IsGradSmooth`, `PaperLib.Optimization.isGradSmooth_def`,
  `PaperLib.Optimization.isGradSmooth_iff`, `PaperLib.Optimization.IsGradSmooth.nonneg`,
  `PaperLib.Optimization.IsGradSmooth.differentiable`,
  `PaperLib.Optimization.IsGradSmooth.norm_gradient_sub_le`,
  `PaperLib.Optimization.IsGradSmooth.continuous_gradient`,
  `PaperLib.Optimization.IsGradSmooth.contDiff_one`, `PaperLib.Optimization.IsGradSmooth.mono`,
  `PaperLib.Optimization.IsGradSmooth.neg`,
  `PaperLib.Optimization.IsGradSmooth.abs_sub_sub_inner_gradient_le`,
  `PaperLib.Optimization.IsGradSmooth.le_add_inner_gradient_add_half_norm_sq`,
  `PaperLib.Optimization.IsGradSmooth.norm_gradient_sq_le_two_mul_sub`.
* `PaperLib.Optimization.twoPointDiff`, `PaperLib.Optimization.twoPointDiff_def`,
  `PaperLib.Optimization.twoPointDiff_neg_right`,
  `PaperLib.Optimization.IsGradSmooth.abs_twoPointDiff_sub_inner_gradient_le`,
  `PaperLib.Optimization.IsGradSmooth.abs_twoPointDiff_sub_inner_gradient_le_of_norm_eq_one`,
  `PaperLib.Optimization.abs_twoPointDiff_sub_twoPointDiff_sub_inner_le`,
  `PaperLib.Optimization.sphericalSmooth`, `PaperLib.Optimization.sphericalSmooth_def`,
  `PaperLib.Optimization.sphericalSmooth_zero`, `PaperLib.Optimization.sphericalSmooth_const`,
  `PaperLib.Optimization.uniformBallMeasure_zero_one_eq_cond_closedBall`,
  `PaperLib.Optimization.sphericalSmooth_eq_integral_cond_closedBall`,
  `PaperLib.Optimization.le_sphericalSmooth_of_forall_le`.
* `PaperLib.Optimization.hasGradientAt_sphericalSmooth`,
  `PaperLib.Optimization.differentiable_sphericalSmooth`,
  `PaperLib.Optimization.gradient_sphericalSmooth`,
  `PaperLib.Optimization.IsGradSmooth.sphericalSmooth`,
  `PaperLib.Optimization.IsGradSmooth.abs_sphericalSmooth_sub_le`,
  `PaperLib.Optimization.IsGradSmooth.norm_gradient_sphericalSmooth_sub_le`,
  `PaperLib.Optimization.integral_ball_inner_gradient_eq_integral_toSphere`,
  `PaperLib.Optimization.gradient_sphericalSmooth_eq_smul_integral_sphere`,
  `PaperLib.Optimization.gradient_sphericalSmooth_eq_smul_integral_twoPointDiff`,
  `PaperLib.Optimization.IsGradSmooth.gradient_sphericalSmooth_eq_smul_integral_sphere`,
  `PaperLib.Optimization.IsGradSmooth.gradient_sphericalSmooth_eq_smul_integral_twoPointDiff`.
* `PaperLib.Optimization.map_abs_inner_uniformSphereMeasure_eq`,
  `PaperLib.Optimization.integral_inner_sq_uniformSphereMeasure_eq`,
  `PaperLib.Optimization.integral_abs_inner_rpow_uniformSphereMeasure_le`,
  `PaperLib.Optimization.measureReal_abs_inner_uniformSphereMeasure_gt_le`,
  `PaperLib.Optimization.isGradSmooth_norm_sq_fin2`,
  `PaperLib.Optimization.sphericalSmooth_norm_sq_fin2`,
  `PaperLib.Optimization.exists_fin2_not_bddBelow_norm_gradient_sq_counterexample`.

## References

* Taha El Bakkali, El Mahdi Chayti, Qiuyi Zhang, Imane Rahali, Omar Saadi, *Stochastic
  Zeroth-Order Optimization Under Heavy-Tailed Noise*, arXiv:2605.17394 (2026) (source licensed
  under CC BY 4.0).
-/

public section
noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Module ProbabilityTheory Set TauCeti.Probability
  Topology
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

namespace PaperLib.Optimization

/-! ### 1. Gradient Smoothness (`IsGradSmooth`) and Deterministic Calculus Bounds -/

section GradSmooth

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Global `L`-Lipschitz Riesz gradient smoothness on a real Hilbert space `E`. -/
def IsGradSmooth (L : ℝ) (f : E → ℝ) : Prop :=
  0 ≤ L ∧ Differentiable ℝ f ∧ ∀ x y : E, ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖

/-- Defining proposition of `PaperLib.Optimization.IsGradSmooth`. -/
theorem isGradSmooth_def (L : ℝ) (f : E → ℝ) : IsGradSmooth L f =
    (0 ≤ L ∧ Differentiable ℝ f ∧ ∀ x y : E, ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖) := by rfl

/-- Unfolding equivalence for `PaperLib.Optimization.IsGradSmooth`. -/
@[grind =]
theorem isGradSmooth_iff {L : ℝ} {f : E → ℝ} : IsGradSmooth L f ↔
    0 ≤ L ∧ Differentiable ℝ f ∧ ∀ x y : E, ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖ := Iff.rfl

/-- Nonnegativity of the smoothness constant `L` for an `L`-gradient-smooth function. -/
theorem IsGradSmooth.nonneg {L : ℝ} {f : E → ℝ} (hf : IsGradSmooth L f) : 0 ≤ L := hf.1

/-- Global Fréchet differentiability of an `L`-gradient-smooth function. -/
theorem IsGradSmooth.differentiable {L : ℝ} {f : E → ℝ} (hf : IsGradSmooth L f) :
    Differentiable ℝ f := hf.2.1

/-- Global `L`-Lipschitz bound on `gradient f`. -/
theorem IsGradSmooth.norm_gradient_sub_le {L : ℝ} {f : E → ℝ} (hf : IsGradSmooth L f) (x y : E) :
    ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖ := hf.2.2 x y

/-- Continuity of `gradient f` for any `L`-gradient-smooth function `f`. -/
theorem IsGradSmooth.continuous_gradient {L : ℝ} {f : E → ℝ} (hf : IsGradSmooth L f) :
    Continuous (gradient f) :=
  (LipschitzWith.of_dist_le_mul (K := Real.toNNReal L) fun x y ↦ by
    simpa [dist_eq_norm, Real.coe_toNNReal L hf.nonneg] using
      hf.norm_gradient_sub_le x y).continuous

/-- Every `L`-gradient-smooth function on a real Hilbert space belongs to `ContDiff ℝ 1`. -/
theorem IsGradSmooth.contDiff_one {L : ℝ} {f : E → ℝ} (hf : IsGradSmooth L f) : ContDiff ℝ 1 f := by
  refine contDiff_one_iff_fderiv.2 ⟨hf.differentiable, ?_⟩
  rw [← toDual_comp_gradient]; exact (toDual ℝ E).continuous.comp hf.continuous_gradient

/-- Monotonicity of `IsGradSmooth` in `L ≤ L'`. -/
theorem IsGradSmooth.mono {L L' : ℝ} {f : E → ℝ} (hf : IsGradSmooth L f) (hLL' : L ≤ L') :
    IsGradSmooth L' f :=
  ⟨hf.nonneg.trans hLL', hf.differentiable, fun x y ↦
    (hf.norm_gradient_sub_le x y).trans (mul_le_mul_of_nonneg_right hLL' (norm_nonneg _))⟩

/-- Negating an `L`-gradient-smooth function preserves `IsGradSmooth L`. -/
theorem IsGradSmooth.neg {L : ℝ} {f : E → ℝ} (hf : IsGradSmooth L f) : IsGradSmooth L (-f) := by
  have hgrad : ∀ z : E, gradient (-f) z = -gradient f z := fun z ↦ by
    have h : HasGradientAt (-f) (-gradient f z) z := by
      rw [hasGradientAt_iff_hasFDerivAt, map_neg]
      exact (hf.differentiable z).hasGradientAt.hasFDerivAt.neg
    exact h.gradient
  refine ⟨hf.nonneg, hf.differentiable.neg, fun x y ↦ ?_⟩
  rw [hgrad x, hgrad y, neg_sub_neg, norm_sub_rev]; exact hf.norm_gradient_sub_le x y

/-- **Two-sided quadratic Taylor bound**:
`|f y - f x - ⟪gradient f x, y - x⟫_ℝ| ≤ L / 2 * ‖y - x‖ ^ 2`. -/
theorem IsGradSmooth.abs_sub_sub_inner_gradient_le {L : ℝ} {f : E → ℝ} (hf : IsGradSmooth L f)
    (x y : E) : |f y - f x - ⟪gradient f x, y - x⟫_ℝ| ≤ L / 2 * ‖y - x‖ ^ 2 := by
  let d := y - x; let φ : ℝ → ℝ := fun t ↦ f (x + t • d) - t * ⟪gradient f x, d⟫_ℝ
  let φ' : ℝ → ℝ := fun t ↦ ⟪gradient f (x + t • d) - gradient f x, d⟫_ℝ
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt φ (φ' t) t := fun t _ ↦ by
    have hpath : HasDerivAt (fun s : ℝ ↦ x + s • d) d t := by
      simpa using ((hasDerivAt_id t).smul_const d).const_add x
    have hf_comp : HasDerivAt (fun s : ℝ ↦ f (x + s • d)) ⟪gradient f (x + t • d), d⟫_ℝ t := by
      simpa [Function.comp_def] using
        (hf.differentiable (x + t • d)).hasGradientAt.hasFDerivAt.comp_hasDerivAt t hpath
    have hlin : HasDerivAt (fun s : ℝ ↦ s * ⟪gradient f x, d⟫_ℝ) ⟪gradient f x, d⟫_ℝ t := by
      simpa using (hasDerivAt_id t).mul_const ⟪gradient f x, d⟫_ℝ
    simpa only [Pi.sub_def, φ, φ', inner_sub_left] using hf_comp.sub hlin
  have hcont' : Continuous φ' :=
    ((hf.continuous_gradient.comp (by fun_prop : Continuous fun t : ℝ ↦ x + t • d)).sub
      continuous_const).inner continuous_const
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont'.intervalIntegrable 0 1)
  have hdiff : f y - f x - ⟪gradient f x, d⟫_ℝ = ∫ t in (0 : ℝ)..1, φ' t := by
    linarith [hftc, show φ 1 = f y - ⟪gradient f x, d⟫_ℝ by simp [φ, d], show φ 0 = f x by simp [φ]]
  rw [show y - x = d from rfl, hdiff, intervalIntegral.integral_of_le zero_le_one,
    ← Real.norm_eq_abs]
  calc ‖∫ t in Ioc (0 : ℝ) 1, φ' t‖
      ≤ ∫ t in Ioc (0 : ℝ) 1, ‖φ' t‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ t in Ioc (0 : ℝ) 1, L * ‖d‖ ^ 2 * t := by
        refine setIntegral_mono_on hcont'.norm.integrableOn_Ioc
          ((continuous_const.mul continuous_id).integrableOn_Ioc) measurableSet_Ioc fun t ht ↦ ?_
        rw [Real.norm_eq_abs]
        calc |⟪gradient f (x + t • d) - gradient f x, d⟫_ℝ|
            ≤ ‖gradient f (x + t • d) - gradient f x‖ * ‖d‖ := abs_real_inner_le_norm _ _
          _ ≤ (L * ‖(x + t • d) - x‖) * ‖d‖ :=
              mul_le_mul_of_nonneg_right (hf.norm_gradient_sub_le _ _) (norm_nonneg d)
          _ = L * ‖d‖ ^ 2 * t := by
              rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1.le]; ring
    _ = L / 2 * ‖d‖ ^ 2 := by
        rw [← intervalIntegral.integral_of_le zero_le_one,
          intervalIntegral.integral_const_mul, integral_id]; ring

/-- **Descent lemma**: `f y ≤ f x + ⟪gradient f x, y - x⟫_ℝ + L / 2 * ‖y - x‖ ^ 2`. -/
theorem IsGradSmooth.le_add_inner_gradient_add_half_norm_sq {L : ℝ} {f : E → ℝ}
    (hf : IsGradSmooth L f) (x y : E) :
    f y ≤ f x + ⟪gradient f x, y - x⟫_ℝ + L / 2 * ‖y - x‖ ^ 2 := by
  linarith [(abs_le.1 (hf.abs_sub_sub_inner_gradient_le x y)).2]

/-- **Self-bounding gradient inequality**: if `∀ y, f_star ≤ f y`, then
`‖gradient f x‖ ^ 2 ≤ 2 * L * (f x - f_star)` for all `x : E` and `L ≥ 0`. -/
theorem IsGradSmooth.norm_gradient_sq_le_two_mul_sub {L f_star : ℝ} {f : E → ℝ}
    (hf : IsGradSmooth L f) (hlow : ∀ y : E, f_star ≤ f y) (x : E) :
    ‖gradient f x‖ ^ 2 ≤ 2 * L * (f x - f_star) := by
  set g := gradient f x
  rcases hf.nonneg.eq_or_lt with hL0 | hLpos
  · subst hL0; by_cases hg : g = 0
    · simp [hg]
    · exfalso; have hgsq : 0 < ‖g‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hg)
      let t : ℝ := (f x - f_star + 1) / ‖g‖ ^ 2
      have hstep := hf.le_add_inner_gradient_add_half_norm_sq x (x - t • g)
      have hinner : ⟪g, (x - t • g) - x⟫_ℝ = -(f x - f_star + 1) := by
        rw [sub_sub_cancel_left, inner_neg_right, real_inner_smul_right,
          real_inner_self_eq_norm_sq, div_mul_cancel₀ _ hgsq.ne']
      rw [hinner, zero_div, zero_mul, add_zero] at hstep; linarith [hlow (x - t • g)]
  · have hstep := hf.le_add_inner_gradient_add_half_norm_sq x (x - L⁻¹ • g)
    have hinner : ⟪g, (x - L⁻¹ • g) - x⟫_ℝ = -(L⁻¹ * ‖g‖ ^ 2) := by
      rw [sub_sub_cancel_left, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    have hnorm : ‖(x - L⁻¹ • g) - x‖ ^ 2 = L⁻¹ ^ 2 * ‖g‖ ^ 2 := by
      rw [sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hLpos.le),
        mul_pow]
    rw [hinner, hnorm, show f x + -(L⁻¹ * ‖g‖ ^ 2) + L / 2 * (L⁻¹ ^ 2 * ‖g‖ ^ 2) =
      f x - ‖g‖ ^ 2 / (2 * L) by field_simp [hLpos.ne']; ring] at hstep
    have hdiv : ‖g‖ ^ 2 / (2 * L) ≤ f x - f_star := by linarith [hlow (x - L⁻¹ • g)]
    exact (div_le_iff₀' (by positivity : 0 < 2 * L)).1 hdiv

/-! ### 2. Symmetric Two-Point Finite Differences and Spherical Ball Smoothing -/

/-- Symmetric two-point finite difference `(f (x + μ • u) - f (x - μ • u)) / (2 * μ)`. -/
def twoPointDiff {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] (μ : ℝ) (f : G → ℝ)
    (x u : G) : ℝ := (f (x + μ • u) - f (x - μ • u)) / (2 * μ)

/-- Defining formula for `PaperLib.Optimization.twoPointDiff`. -/
theorem twoPointDiff_def {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] (μ : ℝ) (f : G → ℝ)
    (x u : G) : twoPointDiff μ f x u = (f (x + μ • u) - f (x - μ • u)) / (2 * μ) := by rfl

/-- Oddness of `twoPointDiff` in the direction argument `u`. -/
@[simp, grind =]
theorem twoPointDiff_neg_right {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] (μ : ℝ)
    (f : G → ℝ) (x u : G) : twoPointDiff μ f x (-u) = -twoPointDiff μ f x u := by
  simp only [twoPointDiff_def, smul_neg, sub_neg_eq_add, ← sub_eq_add_neg]; ring

/-- Directional approximation error of `twoPointDiff` for an `L`-gradient-smooth function. -/
theorem IsGradSmooth.abs_twoPointDiff_sub_inner_gradient_le {L μ : ℝ} {f : E → ℝ}
    (hf : IsGradSmooth L f) (hμ : 0 < μ) (x u : E) :
    |twoPointDiff μ f x u - ⟪gradient f x, u⟫_ℝ| ≤ (L * μ / 2) * ‖u‖ ^ 2 := by
  set rPlus := f (x + μ • u) - f x - ⟪gradient f x, (x + μ • u) - x⟫_ℝ
  set rMinus := f (x - μ • u) - f x - ⟪gradient f x, (x - μ • u) - x⟫_ℝ
  have hdecomp : twoPointDiff μ f x u - ⟪gradient f x, u⟫_ℝ = (rPlus - rMinus) / (2 * μ) := by
    simp only [twoPointDiff_def, rPlus, rMinus, add_sub_cancel_left, sub_sub_cancel_left,
      inner_neg_right, real_inner_smul_right]; field_simp [hμ.ne']; ring
  have hrPlus : |rPlus| ≤ L / 2 * (μ ^ 2 * ‖u‖ ^ 2) := by
    simpa [rPlus, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hμ.le, mul_pow] using
      hf.abs_sub_sub_inner_gradient_le x (x + μ • u)
  have hrMinus : |rMinus| ≤ L / 2 * (μ ^ 2 * ‖u‖ ^ 2) := by
    simpa [rMinus, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg hμ.le,
      mul_pow] using hf.abs_sub_sub_inner_gradient_le x (x - μ • u)
  rw [hdecomp, abs_div, abs_of_pos (by positivity : 0 < 2 * μ), div_le_iff₀ (by positivity)]
  linarith [abs_sub rPlus rMinus,
    show (L * μ / 2) * ‖u‖ ^ 2 * (2 * μ) = L * μ ^ 2 * ‖u‖ ^ 2 by ring,
    show L / 2 * (μ ^ 2 * ‖u‖ ^ 2) + L / 2 * (μ ^ 2 * ‖u‖ ^ 2) = L * μ ^ 2 * ‖u‖ ^ 2 by ring]

/-- Unit-direction error bound `|twoPointDiff μ f x u - ⟪gradient f x, u⟫_ℝ| ≤ L * μ / 2`. -/
theorem IsGradSmooth.abs_twoPointDiff_sub_inner_gradient_le_of_norm_eq_one {L μ : ℝ} {f : E → ℝ}
    (hf : IsGradSmooth L f) (hμ : 0 < μ) (x : E) {u : E} (hu : ‖u‖ = 1) :
    |twoPointDiff μ f x u - ⟪gradient f x, u⟫_ℝ| ≤ L * μ / 2 := by
  simpa [hu] using hf.abs_twoPointDiff_sub_inner_gradient_le hμ x u

/-- Difference-of-functions error bound `≤ L * μ` for `twoPointDiff` at `‖u‖ = 1`. -/
theorem abs_twoPointDiff_sub_twoPointDiff_sub_inner_le {L μ : ℝ} {g f : E → ℝ}
    (hg : IsGradSmooth L g) (hf : IsGradSmooth L f) (hμ : 0 < μ) (x : E) {u : E} (hu : ‖u‖ = 1) :
    |twoPointDiff μ g x u - twoPointDiff μ f x u - ⟪gradient g x - gradient f x, u⟫_ℝ| ≤ L * μ := by
  rw [show twoPointDiff μ g x u - twoPointDiff μ f x u - ⟪gradient g x - gradient f x, u⟫_ℝ =
    (twoPointDiff μ g x u - ⟪gradient g x, u⟫_ℝ) - (twoPointDiff μ f x u - ⟪gradient f x, u⟫_ℝ) by
      rw [inner_sub_left]; ring]
  exact (abs_sub _ _).trans <| by
    linarith [hg.abs_twoPointDiff_sub_inner_gradient_le_of_norm_eq_one hμ x hu,
      hf.abs_twoPointDiff_sub_inner_gradient_le_of_norm_eq_one hμ x hu]

end GradSmooth

section SphericalSmoothBasic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Spherical (unit-ball) smoothing `∫ v, f (x + μ • v) ∂(uniformBallMeasure (0 : E) 1)`. -/
def sphericalSmooth (μ : ℝ) (f : E → ℝ) (x : E) : ℝ :=
  ∫ v, f (x + μ • v) ∂(uniformBallMeasure (0 : E) 1)

/-- Defining formula for `PaperLib.Optimization.sphericalSmooth`. -/
theorem sphericalSmooth_def (μ : ℝ) (f : E → ℝ) (x : E) :
    sphericalSmooth μ f x = ∫ v, f (x + μ • v) ∂(uniformBallMeasure (0 : E) 1) := by rfl

/-- At smoothing radius `0`, `sphericalSmooth 0 f x` recovers `f x`. -/
@[simp, grind =]
theorem sphericalSmooth_zero (f : E → ℝ) (x : E) : sphericalSmooth 0 f x = f x := by
  have : IsProbabilityMeasure (uniformBallMeasure (0 : E) 1) :=
    isProbabilityMeasure_uniformBallMeasure zero_le_one
  simp [sphericalSmooth_def]

/-- Spherical smoothing of a constant function equals that constant. -/
@[simp]
theorem sphericalSmooth_const (μ c : ℝ) (x : E) : sphericalSmooth μ (fun _ ↦ c) x = c := by
  have : IsProbabilityMeasure (uniformBallMeasure (0 : E) 1) :=
    isProbabilityMeasure_uniformBallMeasure zero_le_one
  simp [sphericalSmooth_def]

private lemma integrable_shift_uniformBallMeasure {G : Type*} [NormedAddCommGroup G] {φ : E → G}
    (hφ : Continuous φ) (μ : ℝ) (x : E) :
    Integrable (fun v : E ↦ φ (x + μ • v)) (uniformBallMeasure (0 : E) 1) := by
  have hcomp : Continuous fun v : E ↦ φ (x + μ • v) := hφ.comp (by fun_prop)
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : E) 1).exists_bound_of_continuousOn hcomp.continuousOn
  refine Integrable.of_bound hcomp.aestronglyMeasurable C ?_
  filter_upwards [ae_mem_closedBall_uniformBallMeasure (0 : E) 1] with v hv; exact hC v hv

private lemma integrable_of_continuous_sphere {G : Type*} [NormedAddCommGroup G]
    {ν : Measure (sphere (0 : E) 1)} [IsFiniteMeasure ν] {φ : sphere (0 : E) 1 → G}
    (hφ : Continuous φ) : Integrable φ ν := by
  obtain ⟨C, hC⟩ := (isCompact_iff_isCompact_univ.1
    (isCompact_sphere (0 : E) 1)).exists_bound_of_continuousOn hφ.continuousOn
  exact Integrable.of_bound hφ.aestronglyMeasurable C (ae_of_all _ fun u ↦ hC u trivial)

private lemma integrableOn_ball_of_continuous {G : Type*} [NormedAddCommGroup G] {φ : E → G}
    (hφ : Continuous φ) : IntegrableOn φ (ball (0 : E) 1) volume := by
  have : IsFiniteMeasure ((volume : Measure E).restrict (ball (0 : E) 1)) :=
    ⟨by simp [measure_ball_lt_top]⟩
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : E) 1).exists_bound_of_continuousOn hφ.continuousOn
  refine Integrable.of_bound hφ.aestronglyMeasurable C ?_
  filter_upwards [ae_restrict_mem measurableSet_ball] with v hv
  exact hC v (ball_subset_closedBall hv)

private lemma integral_const_mul_inner_uniformBallMeasure (c : ℝ) (w : E) :
    ∫ v : E, c * ⟪w, v⟫_ℝ ∂(uniformBallMeasure (0 : E) 1) = 0 := by
  have hid : Integrable (fun v : E ↦ v) (uniformBallMeasure (0 : E) 1) :=
    (memLp_id_uniformBallMeasure (0 : E) 1 1).integrable le_rfl
  rw [integral_const_mul, integral_inner hid, integral_id_uniformBallMeasure (0 : E) zero_le_one,
    inner_zero_right, mul_zero]

/-- On nontrivial `E`, `uniformBallMeasure (0 : E) 1` equals `volume` conditioned on
`closedBall (0 : E) 1`. -/
theorem uniformBallMeasure_zero_one_eq_cond_closedBall [Nontrivial E] :
    uniformBallMeasure (0 : E) 1 = (volume : Measure E)[|closedBall (0 : E) 1] := by
  rw [uniformBallMeasure_of_ne_zero one_ne_zero]
  have hsphere : (volume : Measure E) (sphere (0 : E) 1) = 0 := Measure.addHaar_sphere volume 0 1
  have hinter : ∀ A : Set E, (volume : Measure E) (closedBall (0 : E) 1 ∩ A) =
      (volume : Measure E) (ball (0 : E) 1 ∩ A) := fun A ↦ by
    refine le_antisymm ?_ (measure_mono (inter_subset_inter_left A ball_subset_closedBall))
    calc (volume : Measure E) (closedBall (0 : E) 1 ∩ A)
        ≤ (volume : Measure E) ((ball (0 : E) 1 ∩ A) ∪ sphere (0 : E) 1) := measure_mono fun z hz ↦
            (ball_union_sphere.symm.subset hz.1).imp (fun hzb ↦ ⟨hzb, hz.2⟩) id
      _ ≤ (volume : Measure E) (ball (0 : E) 1 ∩ A) + (volume : Measure E) (sphere (0 : E) 1) :=
            measure_union_le _ _
      _ = (volume : Measure E) (ball (0 : E) 1 ∩ A) := by rw [hsphere, add_zero]
  ext s _; rw [cond_apply measurableSet_ball, cond_apply measurableSet_closedBall, hinter s]
  simpa using congrArg (·⁻¹ * (volume : Measure E) (ball (0 : E) 1 ∩ s)) (hinter univ).symm

/-- Closed-ball conditional integral formula for `sphericalSmooth μ f x`. -/
theorem sphericalSmooth_eq_integral_cond_closedBall [Nontrivial E] (μ : ℝ) (f : E → ℝ) (x : E) :
    sphericalSmooth μ f x = ∫ v, f (x + μ • v) ∂((volume : Measure E)[|closedBall (0 : E) 1]) := by
  rw [sphericalSmooth_def, uniformBallMeasure_zero_one_eq_cond_closedBall]

/-- Global lower bounds of continuous objectives are preserved by `sphericalSmooth`. -/
theorem le_sphericalSmooth_of_forall_le {f_star : ℝ} {f : E → ℝ} (hf : Continuous f)
    (hlow : ∀ y : E, f_star ≤ f y) (μ : ℝ) (x : E) : f_star ≤ sphericalSmooth μ f x := by
  have := isProbabilityMeasure_uniformBallMeasure (c := (0 : E)) zero_le_one
  calc f_star = ∫ _v : E, f_star ∂(uniformBallMeasure (0 : E) 1) := by simp
    _ ≤ sphericalSmooth μ f x := integral_mono (integrable_const f_star)
        (integrable_shift_uniformBallMeasure hf μ x) fun v ↦ hlow (x + μ • v)

/-! ### 3. Differentiation, `L`-Smoothness Preservation, and Bias of `sphericalSmooth` -/

/-- Leibniz rule for `sphericalSmooth` of a `ContDiff ℝ 1` function. -/
theorem hasGradientAt_sphericalSmooth {f : E → ℝ} (hf : ContDiff ℝ 1 f) (μ : ℝ) (x : E) :
    HasGradientAt (sphericalSmooth μ f)
      (∫ v, gradient f (x + μ • v) ∂(uniformBallMeasure (0 : E) 1)) x := by
  let m := uniformBallMeasure (0 : E) 1; let F : E → E → ℝ := fun y v ↦ f (y + μ • v)
  let F' : E → E → E →L[ℝ] ℝ := fun y v ↦ fderiv ℝ f (y + μ • v)
  have hf_diff : Differentiable ℝ f := hf.differentiable one_ne_zero
  have hf'_cont : Continuous (fderiv ℝ f) := hf.continuous_fderiv one_ne_zero
  obtain ⟨C, hC⟩ := (isCompact_closedBall x (1 + |μ|)).exists_bound_of_continuousOn
    hf'_cont.continuousOn
  have hF_meas : ∀ᶠ y in 𝓝 x, AEStronglyMeasurable (F y) m := Eventually.of_forall fun y ↦
    (hf.continuous.comp (by fun_prop : Continuous fun v : E ↦ y + μ • v)).aestronglyMeasurable
  have hF'_meas : AEStronglyMeasurable (F' x) m :=
    (hf'_cont.comp (by fun_prop : Continuous fun v : E ↦ x + μ • v)).aestronglyMeasurable
  have h_bound : ∀ᵐ v ∂m, ∀ y ∈ ball x 1, ‖F' y v‖ ≤ C := by
    filter_upwards [ae_mem_closedBall_uniformBallMeasure (0 : E) 1] with v hv y hy
    refine hC (y + μ • v) ?_
    rw [mem_closedBall_zero_iff] at hv; rw [mem_ball, dist_eq_norm] at hy
    rw [mem_closedBall, dist_eq_norm, show (y + μ • v) - x = (y - x) + μ • v by abel]
    calc ‖(y - x) + μ • v‖ ≤ ‖y - x‖ + ‖μ • v‖ := norm_add_le _ _
      _ = ‖y - x‖ + |μ| * ‖v‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ 1 + |μ| * 1 := add_le_add hy.le (mul_le_mul_of_nonneg_left hv (abs_nonneg μ))
      _ = 1 + |μ| := by ring
  have h_diff : ∀ᵐ v ∂m, ∀ y ∈ ball x 1, HasFDerivAt (F · v) (F' y v) y :=
    Eventually.of_forall fun v y _ ↦ by
      simpa [F, F', Function.comp_def] using
        (hf_diff (y + μ • v)).hasFDerivAt.comp y ((hasFDerivAt_id y).add_const (μ • v))
  have hfderiv := hasFDerivAt_integral_of_dominated_of_fderiv_le (ball_mem_nhds x zero_lt_one)
    hF_meas (integrable_shift_uniformBallMeasure hf.continuous μ x) hF'_meas h_bound
    (integrable_const C) h_diff
  rw [hasFDerivAt_iff_hasGradientAt] at hfderiv
  let L_symm : (E →L[ℝ] ℝ) →L[ℝ] E :=
    (toDual ℝ E).symm.toLinearEquiv.toContinuousLinearEquiv.toContinuousLinearMap
  have hcomm : (toDual ℝ E).symm (∫ v, F' x v ∂m) = ∫ v, gradient f (x + μ • v) ∂m := by
    simpa [L_symm, F', gradient] using
      (L_symm.integral_comp_comm (integrable_shift_uniformBallMeasure hf'_cont μ x)).symm
  rwa [hcomm] at hfderiv

/-- Global Fréchet differentiability of `sphericalSmooth μ f` when `ContDiff ℝ 1 f`. -/
theorem differentiable_sphericalSmooth {f : E → ℝ} (hf : ContDiff ℝ 1 f) (μ : ℝ) :
    Differentiable ℝ (sphericalSmooth μ f) := fun x ↦
  (hasGradientAt_sphericalSmooth hf μ x).differentiableAt

/-- Riesz gradient of `sphericalSmooth μ f` under `uniformBallMeasure (0 : E) 1`. -/
theorem gradient_sphericalSmooth {f : E → ℝ} (hf : ContDiff ℝ 1 f) (μ : ℝ) (x : E) :
    gradient (sphericalSmooth μ f) x =
      ∫ v, gradient f (x + μ • v) ∂(uniformBallMeasure (0 : E) 1) :=
  (hasGradientAt_sphericalSmooth hf μ x).gradient

/-- Spherical ball smoothing preserves `IsGradSmooth L` for every radius `μ : ℝ`. -/
theorem IsGradSmooth.sphericalSmooth {L : ℝ} {f : E → ℝ} (hf : IsGradSmooth L f) (μ : ℝ) :
    IsGradSmooth L (PaperLib.Optimization.sphericalSmooth μ f) := by
  let m := uniformBallMeasure (0 : E) 1
  have : IsProbabilityMeasure m := isProbabilityMeasure_uniformBallMeasure zero_le_one
  refine ⟨hf.nonneg, differentiable_sphericalSmooth hf.contDiff_one μ, fun x y ↦ ?_⟩
  have hix := integrable_shift_uniformBallMeasure hf.continuous_gradient μ x
  have hiy := integrable_shift_uniformBallMeasure hf.continuous_gradient μ y
  rw [gradient_sphericalSmooth hf.contDiff_one μ x, gradient_sphericalSmooth hf.contDiff_one μ y,
    ← integral_sub hix hiy]
  calc ‖∫ v, (gradient f (x + μ • v) - gradient f (y + μ • v)) ∂m‖
      ≤ ∫ v, ‖gradient f (x + μ • v) - gradient f (y + μ • v)‖ ∂m :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ _v, L * ‖x - y‖ ∂m := integral_mono (hix.sub hiy).norm (integrable_const _) fun v ↦ by
        simpa [add_sub_add_right_eq_sub] using hf.norm_gradient_sub_le (x + μ • v) (y + μ • v)
    _ = L * ‖x - y‖ := by simp [m]

/-- Value bias bound `|sphericalSmooth μ f x - f x| ≤ L * μ ^ 2 / 2` for `0 ≤ μ`. -/
theorem IsGradSmooth.abs_sphericalSmooth_sub_le {L μ : ℝ} {f : E → ℝ} (hf : IsGradSmooth L f)
    (hμ : 0 ≤ μ) (x : E) : |PaperLib.Optimization.sphericalSmooth μ f x - f x| ≤ L * μ ^ 2 / 2 := by
  let m := uniformBallMeasure (0 : E) 1
  have : IsProbabilityMeasure m := isProbabilityMeasure_uniformBallMeasure zero_le_one
  have hin : Integrable (fun v : E ↦ ⟪gradient f x, μ • v⟫_ℝ) m := by
    simpa only [zero_add, one_smul] using integrable_shift_uniformBallMeasure
      (by fun_prop : Continuous fun v : E ↦ ⟪gradient f x, μ • v⟫_ℝ) 1 0
  have hf_int := integrable_shift_uniformBallMeasure hf.contDiff_one.continuous μ x
  have hsub_int : Integrable (fun v : E ↦ f (x + μ • v) - f x) m := by
    simpa only [Pi.sub_def] using hf_int.sub (integrable_const (f x))
  have hrem_int : Integrable (fun v : E ↦ f (x + μ • v) - f x - ⟪gradient f x, μ • v⟫_ℝ) m := by
    simpa only [Pi.sub_def] using hsub_int.sub hin
  rw [show PaperLib.Optimization.sphericalSmooth μ f x - f x =
      ∫ v, (f (x + μ • v) - f x - ⟪gradient f x, μ • v⟫_ℝ) ∂m by
    rw [integral_sub hsub_int hin, show ∫ v : E, ⟪gradient f x, μ • v⟫_ℝ ∂m = 0 by
          simpa only [real_inner_smul_right, m] using
            integral_const_mul_inner_uniformBallMeasure μ (gradient f x), sub_zero,
      integral_sub hf_int (integrable_const (f x)), integral_const, probReal_univ, one_smul,
      sphericalSmooth_def], ← Real.norm_eq_abs]
  calc ‖∫ v, (f (x + μ • v) - f x - ⟪gradient f x, μ • v⟫_ℝ) ∂m‖
      ≤ ∫ v, ‖f (x + μ • v) - f x - ⟪gradient f x, μ • v⟫_ℝ‖ ∂m := norm_integral_le_integral_norm _
    _ ≤ ∫ _v, L * μ ^ 2 / 2 ∂m := by
        refine integral_mono_ae hrem_int.norm (integrable_const _) ?_
        filter_upwards [ae_mem_closedBall_uniformBallMeasure (0 : E) 1] with v hv
        rw [mem_closedBall_zero_iff] at hv; rw [Real.norm_eq_abs]
        have hquad := hf.abs_sub_sub_inner_gradient_le x (x + μ • v)
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hμ, mul_pow] at hquad
        linarith [mul_le_mul_of_nonneg_left (show ‖v‖ ^ 2 ≤ 1 by nlinarith [norm_nonneg v])
          (mul_nonneg (div_nonneg hf.nonneg zero_le_two) (sq_nonneg μ))]
    _ = L * μ ^ 2 / 2 := by simp [m]

/-- Gradient bias bound `‖gradient (sphericalSmooth μ f) x - gradient f x‖ ≤ L * μ` (`0 ≤ μ`). -/
theorem IsGradSmooth.norm_gradient_sphericalSmooth_sub_le {L μ : ℝ} {f : E → ℝ}
    (hf : IsGradSmooth L f) (hμ : 0 ≤ μ) (x : E) :
    ‖gradient (PaperLib.Optimization.sphericalSmooth μ f) x - gradient f x‖ ≤ L * μ := by
  let m := uniformBallMeasure (0 : E) 1
  have : IsProbabilityMeasure m := isProbabilityMeasure_uniformBallMeasure zero_le_one
  have hg_int := integrable_shift_uniformBallMeasure hf.continuous_gradient μ x
  have hsub_int : Integrable (fun v : E ↦ gradient f (x + μ • v) - gradient f x) m := by
    simpa only [Pi.sub_def] using hg_int.sub (integrable_const (gradient f x))
  rw [gradient_sphericalSmooth hf.contDiff_one μ x,
    show (∫ v, gradient f (x + μ • v) ∂m) - gradient f x =
      ∫ v, (gradient f (x + μ • v) - gradient f x) ∂m by
      rw [integral_sub hg_int (integrable_const _), integral_const, probReal_univ, one_smul]]
  calc ‖∫ v, (gradient f (x + μ • v) - gradient f x) ∂m‖
      ≤ ∫ v, ‖gradient f (x + μ • v) - gradient f x‖ ∂m := norm_integral_le_integral_norm _
    _ ≤ ∫ _v, L * μ ∂m := by
        refine integral_mono_ae hsub_int.norm (integrable_const _) ?_
        filter_upwards [ae_mem_closedBall_uniformBallMeasure (0 : E) 1] with v hv
        rw [mem_closedBall_zero_iff] at hv
        calc ‖gradient f (x + μ • v) - gradient f x‖
            ≤ L * ‖(x + μ • v) - x‖ := hf.norm_gradient_sub_le _ _
          _ = L * (μ * ‖v‖) := by rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hμ]
          _ ≤ L * (μ * 1) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv hμ) hf.nonneg
          _ = L * μ := by ring
    _ = L * μ := by simp [m]

/-! ### 4. Flaxman–Kalai–McMahan Spherical Smoothing Gradient Identities -/

private def shiftedBallExitRadius (w u : E) (s : ℝ) : ℝ :=
  s * ⟪u, w⟫_ℝ + Real.sqrt (1 - s ^ 2 * (1 - ⟪u, w⟫_ℝ ^ 2))

private def shiftedBallExitDeriv (w u : E) (s : ℝ) : ℝ :=
  ⟪u, w⟫_ℝ - s * (1 - ⟪u, w⟫_ℝ ^ 2) / Real.sqrt (1 - s ^ 2 * (1 - ⟪u, w⟫_ℝ ^ 2))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma shiftedBallExitRadius_bounds {w u : E} (hw : ‖w‖ = 1) (hu : ‖u‖ = 1) {s : ℝ}
    (hs : s ∈ ball (0 : ℝ) (1 / 2)) :
    3 / 4 < 1 - s ^ 2 * (1 - ⟪u, w⟫_ℝ ^ 2) ∧ 1 / 2 < Real.sqrt (1 - s ^ 2 * (1 - ⟪u, w⟫_ℝ ^ 2)) ∧
      0 < shiftedBallExitRadius w u s ∧ shiftedBallExitRadius w u s < 2 ∧
      |shiftedBallExitDeriv w u s| ≤ 2 := by
  have hs_abs : |s| < 1 / 2 := by simpa [Real.dist_eq] using hs
  have hs_sq : s ^ 2 < 1 / 4 := by nlinarith [abs_lt.1 hs_abs]
  have hc_abs : |⟪u, w⟫_ℝ| ≤ 1 := by simpa [hu, hw] using abs_real_inner_le_norm u w
  have hq0 : 0 ≤ 1 - ⟪u, w⟫_ℝ ^ 2 := by nlinarith [abs_le.1 hc_abs]
  have hdisc : 3 / 4 < 1 - s ^ 2 * (1 - ⟪u, w⟫_ℝ ^ 2) := by
    nlinarith [mul_le_mul_of_nonneg_left
      (show 1 - ⟪u, w⟫_ℝ ^ 2 ≤ 1 by linarith [sq_nonneg ⟪u, w⟫_ℝ]) (sq_nonneg s)]
  have hsqrt_gt : 1 / 2 < Real.sqrt (1 - s ^ 2 * (1 - ⟪u, w⟫_ℝ ^ 2)) :=
    (Real.lt_sqrt (by norm_num)).2 (by linarith)
  have hsqrt_le : Real.sqrt (1 - s ^ 2 * (1 - ⟪u, w⟫_ℝ ^ 2)) ≤ 1 := by
    simpa using Real.sqrt_le_sqrt (show 1 - s ^ 2 * (1 - ⟪u, w⟫_ℝ ^ 2) ≤ 1 by
      nlinarith [mul_nonneg (sq_nonneg s) hq0])
  have hsc_abs : |s * ⟪u, w⟫_ℝ| < 1 / 2 := by rw [abs_mul]; nlinarith [abs_nonneg s]
  refine ⟨hdisc, hsqrt_gt, ?_, ?_, ?_⟩
  · dsimp [shiftedBallExitRadius]; linarith [(abs_lt.1 hsc_abs).1]
  · dsimp [shiftedBallExitRadius]; linarith [(abs_lt.1 hsc_abs).2]
  · dsimp [shiftedBallExitDeriv]
    have hsqrt_pos : 0 < Real.sqrt (1 - s ^ 2 * (1 - ⟪u, w⟫_ℝ ^ 2)) := by linarith
    refine (abs_sub _ _).trans ?_; linarith [show |s * (1 - ⟪u, w⟫_ℝ ^ 2) /
      Real.sqrt (1 - s ^ 2 * (1 - ⟪u, w⟫_ℝ ^ 2))| ≤ 1 by
        rw [abs_div, abs_mul, abs_of_pos hsqrt_pos, abs_of_nonneg hq0, div_le_iff₀ hsqrt_pos]
        nlinarith [abs_nonneg s]]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma mem_shifted_ball_iff_lt_exitRadius {w u : E} (hw : ‖w‖ = 1) (hu : ‖u‖ = 1) {s : ℝ}
    (hs : s ∈ ball (0 : ℝ) (1 / 2)) {r : ℝ} (hr : 0 < r) :
    r • u ∈ ball (s • w) 1 ↔ r < shiftedBallExitRadius w u s := by
  obtain ⟨hdisc, hsqrt_gt, _, _, _⟩ := shiftedBallExitRadius_bounds hw hu hs
  have hs_abs : |s| < 1 / 2 := by simpa [Real.dist_eq] using hs
  have hc_abs : |⟪u, w⟫_ℝ| ≤ 1 := by simpa [hu, hw] using abs_real_inner_le_norm u w
  set a := s * ⟪u, w⟫_ℝ; set b := Real.sqrt (1 - s ^ 2 * (1 - ⟪u, w⟫_ℝ ^ 2))
  have ha_lt : a < 1 / 2 := by
    linarith [mul_le_mul_of_nonneg_left hc_abs (abs_nonneg s), le_abs_self a, abs_mul s ⟪u, w⟫_ℝ]
  have hb_sq : b ^ 2 = 1 - s ^ 2 * (1 - ⟪u, w⟫_ℝ ^ 2) := Real.sq_sqrt (by linarith)
  have hnorm_sq : ‖r • u - s • w‖ ^ 2 = r ^ 2 - 2 * a * r + s ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, norm_smul, hu, hw, mul_one, mul_one,
      Real.norm_of_nonneg hr.le, Real.norm_eq_abs, sq_abs, real_inner_smul_left,
      real_inner_smul_right]; dsimp [a]; ring
  rw [mem_ball, dist_eq_norm, show ‖r • u - s • w‖ < 1 ↔ ‖r • u - s • w‖ ^ 2 < 1 ^ 2 from
    (sq_lt_sq₀ (norm_nonneg _) zero_le_one).symm, one_pow, hnorm_sq,
    show r ^ 2 - 2 * a * r + s ^ 2 < 1 ↔ (r - a) ^ 2 < b ^ 2 by
      rw [hb_sq]; dsimp [a]; constructor <;> intro h <;> nlinarith]
  change (r - a) ^ 2 < b ^ 2 ↔ r < a + b
  have hfac : (r - a) ^ 2 - b ^ 2 = (r - a + b) * (r - (a + b)) := by ring
  constructor <;> intro h <;> nlinarith [hfac]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma hasDerivAt_shiftedBallExitRadius {w u : E} (hw : ‖w‖ = 1) (hu : ‖u‖ = 1) {s : ℝ}
    (hs : s ∈ ball (0 : ℝ) (1 / 2)) :
    HasDerivAt (shiftedBallExitRadius w u) (shiftedBallExitDeriv w u s) s := by
  obtain ⟨hdisc, _, _, _, _⟩ := shiftedBallExitRadius_bounds hw hu hs; set q := 1 - ⟪u, w⟫_ℝ ^ 2
  have hpoly : HasDerivAt (fun t : ℝ ↦ 1 - t ^ 2 * q) (-(2 * s * q)) s := by
    have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2 * q) (2 * s * q) s := by
      simpa [mul_assoc] using (hasDerivAt_pow 2 s).mul_const q
    simpa only [Pi.sub_def, zero_sub] using (hasDerivAt_const s (1 : ℝ)).sub hsq
  have hsqrt : HasDerivAt (fun t : ℝ ↦ Real.sqrt (1 - t ^ 2 * q))
      (1 / (2 * Real.sqrt (1 - s ^ 2 * q)) * -(2 * s * q)) s := by
    simpa only [Function.comp_def] using
      (Real.hasDerivAt_sqrt (by linarith : 1 - s ^ 2 * q ≠ 0)).comp s hpoly
  have hlin : HasDerivAt (fun t : ℝ ↦ t * ⟪u, w⟫_ℝ) ⟪u, w⟫_ℝ s := by
    simpa using (hasDerivAt_id s).mul_const ⟪u, w⟫_ℝ
  refine ((hlin.add hsqrt).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
  dsimp [shiftedBallExitDeriv, q]
  have hne : Real.sqrt (1 - s ^ 2 * (1 - ⟪u, w⟫_ℝ ^ 2)) ≠ 0 := (Real.sqrt_pos.2 (by linarith)).ne'
  field_simp [hne]; ring

/-- **Variational polar-coordinate divergence theorem on the unit ball**. -/
theorem integral_ball_inner_gradient_eq_integral_toSphere [Nontrivial E] {g : E → ℝ}
    (hg : ContDiff ℝ 1 g) (w : E) :
    ∫ v in ball (0 : E) 1, ⟪gradient g v, w⟫_ℝ ∂(volume : Measure E) =
      ∫ u : sphere (0 : E) 1, g (u : E) * ⟪(u : E), w⟫_ℝ ∂(volume : Measure E).toSphere := by
  rcases eq_or_ne w 0 with rfl | hw_ne
  · simp
  suffices hunit : ∀ w₀ : sphere (0 : E) 1,
      ∫ v in ball (0 : E) 1, ⟪gradient g v, (w₀ : E)⟫_ℝ ∂(volume : Measure E) =
        ∫ u : sphere (0 : E) 1, g (u : E) * ⟪(u : E), (w₀ : E)⟫_ℝ ∂(volume : Measure E).toSphere by
    let w₀ : sphere (0 : E) 1 :=
      ⟨‖w‖⁻¹ • w, mem_sphere_zero_iff_norm.2 (by simp [norm_smul, hw_ne])⟩
    rw [show w = ‖w‖ • (w₀ : E) by simp [w₀, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hw_ne)]]
    simp_rw [real_inner_smul_right, ← mul_assoc, mul_comm _ ‖w‖, mul_assoc, integral_const_mul]
    rw [hunit w₀]
  intro w₀; have hw₀ : ‖(w₀ : E)‖ = 1 := norm_eq_of_mem_sphere w₀
  have hg_diff : Differentiable ℝ g := hg.differentiable one_ne_zero
  have hgrad_cont : Continuous (gradient g) :=
    (toDual ℝ E).symm.continuous.comp (hg.continuous_fderiv one_ne_zero)
  have hball_two : ∀ {s : ℝ}, s ∈ ball (0 : ℝ) (1 / 2) → ∀ {v : E},
      v ∈ ball (0 : E) 1 → v + s • (w₀ : E) ∈ closedBall (0 : E) 2 := fun {s} hs {v} hv ↦ by
    have hv1 : ‖v‖ < 1 := by simpa using hv
    have hs1 : |s| < 1 / 2 := by simpa [Real.dist_eq] using hs
    rw [mem_closedBall_zero_iff]
    calc ‖v + s • (w₀ : E)‖ ≤ ‖v‖ + ‖s • (w₀ : E)‖ := norm_add_le _ _
      _ = ‖v‖ + |s| := by rw [norm_smul, hw₀, mul_one, Real.norm_eq_abs]
      _ ≤ 2 := by linarith
  let J : ℝ → ℝ := fun s ↦ ∫ y in ball (s • (w₀ : E)) 1, g y ∂(volume : Measure E)
  have hJ_shift : ∀ s : ℝ,
      J s = ∫ v in ball (0 : E) 1, g (v + s • (w₀ : E)) ∂(volume : Measure E) := fun s ↦ by
    simp only [J, ← integral_indicator measurableSet_ball]
    have hind : (ball (s • (w₀ : E)) 1).indicator g = fun y ↦
        (ball (0 : E) 1).indicator (fun v ↦ g (v + s • (w₀ : E))) (y - s • (w₀ : E)) := by
      ext y; by_cases hy : y ∈ ball (s • (w₀ : E)) 1 <;>
        simp [hy, show y - s • (w₀ : E) ∈ ball (0 : E) 1 ↔ y ∈ ball (s • (w₀ : E)) 1
          by simp [mem_ball, dist_eq_norm]]
    rw [hind, integral_sub_right_eq_self _ (s • (w₀ : E))]
  obtain ⟨C₁, hC₁⟩ :=
    (isCompact_closedBall (0 : E) 2).exists_bound_of_continuousOn hgrad_cont.continuousOn
  have hJ_deriv₁ : HasDerivAt J
      (∫ v in ball (0 : E) 1, ⟪gradient g v, (w₀ : E)⟫_ℝ ∂(volume : Measure E)) 0 := by
    let ν := (volume : Measure E).restrict (ball (0 : E) 1)
    have : IsFiniteMeasure ν := ⟨by simp [ν, measure_ball_lt_top]⟩
    have hF_meas : ∀ᶠ s : ℝ in 𝓝 0, AEStronglyMeasurable (fun v : E ↦ g (v + s • (w₀ : E))) ν :=
      Eventually.of_forall fun s ↦ (hg.continuous.comp
        (by fun_prop : Continuous fun v : E ↦ v + s • (w₀ : E))).aestronglyMeasurable
    have hF0_int : Integrable (fun v : E ↦ g (v + (0 : ℝ) • (w₀ : E))) ν :=
      integrableOn_ball_of_continuous (hg.continuous.comp (by fun_prop))
    have hF'0_meas : AEStronglyMeasurable
        (fun v : E ↦ ⟪gradient g (v + (0 : ℝ) • (w₀ : E)), (w₀ : E)⟫_ℝ) ν :=
      ((hgrad_cont.comp (by fun_prop : Continuous fun v : E ↦ v + (0 : ℝ) • (w₀ : E))).inner
        continuous_const).aestronglyMeasurable
    have hderiv_loc := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := ν)
      (F := fun s v ↦ g (v + s • (w₀ : E)))
      (F' := fun s v ↦ ⟪gradient g (v + s • (w₀ : E)), (w₀ : E)⟫_ℝ) (bound := fun _ ↦ C₁)
      (ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 2)) hF_meas hF0_int hF'0_meas ?_
      (integrable_const C₁) ?_
    · have hd := hderiv_loc.2; simp only [zero_smul, add_zero] at hd
      exact hd.congr_of_eventuallyEq (Eventually.of_forall hJ_shift)
    · filter_upwards [ae_restrict_mem measurableSet_ball] with v hv s hs; rw [Real.norm_eq_abs]
      exact (abs_real_inner_le_norm _ _).trans (by rw [hw₀, mul_one]; exact hC₁ _ (hball_two hs hv))
    · refine Eventually.of_forall fun v s _ ↦ ?_
      have hpath : HasDerivAt (fun t : ℝ ↦ v + t • (w₀ : E)) (w₀ : E) s := by
        simpa using ((hasDerivAt_id s).smul_const (w₀ : E)).const_add v
      simpa [Function.comp_def] using
        (hg_diff (v + s • (w₀ : E))).hasGradientAt.hasFDerivAt.comp_hasDerivAt s hpath
  set d := finrank ℝ E
  let h_rad : sphere (0 : E) 1 → ℝ → ℝ := fun u r ↦ r ^ (d - 1) * g (r • (u : E))
  let J_polar : ℝ → ℝ := fun s ↦ ∫ u : sphere (0 : E) 1,
    (∫ r in (0 : ℝ)..(shiftedBallExitRadius (w₀ : E) (u : E) s), h_rad u r)
    ∂(volume : Measure E).toSphere
  obtain ⟨C₀, hC₀⟩ :=
    (isCompact_closedBall (0 : E) 2).exists_bound_of_continuousOn hg.continuous.continuousOn
  have hC₀_nn : 0 ≤ C₀ := (norm_nonneg (g 0)).trans (hC₀ 0 (by simp))
  have hJ_eq_polar : ∀ s ∈ ball (0 : ℝ) (1 / 2), J s = J_polar s := fun s hs ↦ by
    have hball_sub : ball (s • (w₀ : E)) 1 ⊆ closedBall (0 : E) 2 := fun y hy ↦ by
      simpa using hball_two hs (show y - s • (w₀ : E) ∈ ball (0 : E) 1 by
        simpa [mem_ball, dist_eq_norm] using hy)
    have hint_ind : Integrable ((ball (s • (w₀ : E)) 1).indicator g) volume :=
      ((integrableOn_const (hs := measure_closedBall_lt_top.ne) (C := C₀)).mono_set hball_sub)
        |>.integrable_indicator measurableSet_ball |>.mono'
        (hg.continuous.measurable.indicator measurableSet_ball).aestronglyMeasurable
        (ae_of_all _ fun y ↦ by
          by_cases hy : y ∈ ball (s • (w₀ : E)) 1
          · simpa [hy] using hC₀ y (hball_sub hy)
          · simp [hy])
    simp only [J, ← integral_indicator measurableSet_ball]
    rw [TauCeti.integral_eq_integral_toSphere_integral_Ioi _ hint_ind]
    refine integral_congr_ae (ae_of_all _ fun u ↦ ?_); dsimp only
    have hu : ‖(u : E)‖ = 1 := norm_eq_of_mem_sphere u
    obtain ⟨_, _, hR_pos, _, _⟩ := shiftedBallExitRadius_bounds hw₀ hu hs
    have hray : ∀ r ∈ Ioi (0 : ℝ),
        r ^ (finrank ℝ E - 1) • (ball (s • (w₀ : E)) 1).indicator g (r • (u : E)) =
          (Iio (shiftedBallExitRadius (w₀ : E) (u : E) s)).indicator (h_rad u) r := fun r hr ↦ by
      have hiff := mem_shifted_ball_iff_lt_exitRadius hw₀ hu hs hr
      by_cases hrR : r < shiftedBallExitRadius (w₀ : E) (u : E) s
      · rw [indicator_of_mem (hiff.2 hrR), indicator_of_mem (mem_Iio.2 hrR), smul_eq_mul]
      · rw [indicator_of_notMem (mt hiff.1 hrR), indicator_of_notMem (by simpa using hrR),
          smul_zero]
    rw [setIntegral_congr_fun measurableSet_Ioi hray, setIntegral_indicator measurableSet_Iio,
      Ioi_inter_Iio, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hR_pos.le]
  have hJ_deriv₂ : HasDerivAt J_polar (∫ u : sphere (0 : E) 1, g (u : E) * ⟪(u : E), (w₀ : E)⟫_ℝ
      ∂(volume : Measure E).toSphere) 0 := by
    let σ := (volume : Measure E).toSphere
    let G : ℝ → sphere (0 : E) 1 → ℝ := fun s u ↦
      ∫ r in (0 : ℝ)..(shiftedBallExitRadius (w₀ : E) (u : E) s), h_rad u r
    let G' : ℝ → sphere (0 : E) 1 → ℝ := fun s u ↦
      h_rad u (shiftedBallExitRadius (w₀ : E) (u : E) s) * shiftedBallExitDeriv (w₀ : E) (u : E) s
    have hG'_zero : G' 0 = fun u : sphere (0 : E) 1 ↦ g (u : E) * ⟪(u : E), (w₀ : E)⟫_ℝ := by
      ext u; simp [G', h_rad, shiftedBallExitRadius, shiftedBallExitDeriv]
    have h_joint : Continuous fun p : sphere (0 : E) 1 × ℝ ↦ h_rad p.1 p.2 :=
      ((continuous_pow (d - 1)).comp continuous_snd).mul
        (hg.continuous.comp (continuous_snd.smul (continuous_subtypeVal.comp continuous_fst)))
    have hG_cont : ∀ s : ℝ, Continuous (G s) := fun s ↦
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous h_joint
        (by dsimp [shiftedBallExitRadius]; fun_prop)
    have hG'0_meas : AEStronglyMeasurable (G' 0) σ := hG'_zero ▸
      ((hg.continuous.comp continuous_subtypeVal).mul
        (continuous_subtypeVal.inner continuous_const)).aestronglyMeasurable
    have hderiv_polar := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := σ)
      (bound := fun _ ↦ 2 ^ d * C₀) (ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 2))
      (Eventually.of_forall fun s ↦ (hG_cont s).aestronglyMeasurable)
      (integrable_of_continuous_sphere (hG_cont 0)) hG'0_meas ?_ (integrable_const _) ?_
    · rw [← hG'_zero]; exact hderiv_polar.2
    · refine ae_of_all _ fun u s hs ↦ ?_
      have hu : ‖(u : E)‖ = 1 := norm_eq_of_mem_sphere u
      obtain ⟨_, _, hR_pos, hR_lt, hR'_le⟩ := shiftedBallExitRadius_bounds hw₀ hu hs
      have hpow_le : shiftedBallExitRadius (w₀ : E) (u : E) s ^ (d - 1) ≤ (2 : ℝ) ^ (d - 1) :=
        pow_le_pow_left₀ hR_pos.le hR_lt.le (d - 1)
      have hg_le : |g (shiftedBallExitRadius (w₀ : E) (u : E) s • (u : E))| ≤ C₀ := by
        simpa [Real.norm_eq_abs] using hC₀ _ (by
          rw [mem_closedBall_zero_iff, norm_smul, hu, mul_one, Real.norm_of_nonneg hR_pos.le]
          exact hR_lt.le)
      rw [Real.norm_eq_abs]; dsimp [G', h_rad]
      rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hR_pos.le _)]
      exact (mul_le_mul (mul_le_mul hpow_le hg_le (abs_nonneg _) (by positivity)) hR'_le
        (abs_nonneg _) (by positivity)).trans_eq
        (by rw [mul_right_comm, ← pow_succ, Nat.sub_add_cancel finrank_pos])
    · refine ae_of_all _ fun u s hs ↦ ?_
      have h_rad_cont : Continuous (h_rad u) :=
        (continuous_pow (d - 1)).mul (hg.continuous.comp (continuous_id.smul continuous_const))
      let R_s := shiftedBallExitRadius (w₀ : E) (u : E) s
      exact (intervalIntegral.integral_hasDerivAt_right (h_rad_cont.intervalIntegrable 0 R_s)
        (h_rad_cont.stronglyMeasurableAtFilter _ _) h_rad_cont.continuousAt).comp s
        (hasDerivAt_shiftedBallExitRadius hw₀ (norm_eq_of_mem_sphere u) hs)
  exact hJ_deriv₁.unique (hJ_deriv₂.congr_of_eventuallyEq
    (eventually_of_mem (ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 2)) hJ_eq_polar))

/-- **Flaxman–Kalai–McMahan one-point spherical gradient identity**. -/
theorem gradient_sphericalSmooth_eq_smul_integral_sphere [Nontrivial E] {μ : ℝ} {f : E → ℝ}
    (hf : ContDiff ℝ 1 f) (hμ : 0 < μ) (x : E) :
    gradient (sphericalSmooth μ f) x = ((finrank ℝ E : ℝ) / μ) •
      ∫ u : sphere (0 : E) 1, f (x + μ • (u : E)) • (u : E) ∂(uniformSphereMeasure E) := by
  set d : ℝ := (finrank ℝ E : ℝ); have hd_pos : 0 < d := Nat.cast_pos.2 finrank_pos
  have hV_pos : 0 < (volume : Measure E).real (ball (0 : E) 1) :=
    ENNReal.toReal_pos (measure_ball_pos volume (0 : E) zero_lt_one).ne' measure_ball_lt_top.ne
  let g : E → ℝ := fun v ↦ f (x + μ • v)
  have hg : ContDiff ℝ 1 g := hf.comp (contDiff_const.add (contDiff_const.smul contDiff_id))
  have hg_grad : ∀ v : E, gradient g v = μ • gradient f (x + μ • v) := fun v ↦ by
    have haff : HasFDerivAt (fun z : E ↦ x + μ • z) (μ • ContinuousLinearMap.id ℝ E) v := by
      simpa using ((hasFDerivAt_id v).const_smul μ).const_add x
    have hcomp := (hf.differentiable one_ne_zero (x + μ • v)).hasGradientAt.hasFDerivAt.comp v haff
    have hdual : (toDual ℝ E (gradient f (x + μ • v))).comp (μ • ContinuousLinearMap.id ℝ E) =
        toDual ℝ E (μ • gradient f (x + μ • v)) := by ext z; simp
    rw [hdual, ← hasGradientAt_iff_hasFDerivAt] at hcomp; exact hcomp.gradient
  have hgrad_cont : Continuous (gradient f) :=
    (toDual ℝ E).symm.continuous.comp (hf.continuous_fderiv one_ne_zero)
  have hsphere_int : Integrable (fun u : sphere (0 : E) 1 ↦ f (x + μ • (u : E)) • (u : E))
      (volume : Measure E).toSphere :=
    integrable_of_continuous_sphere ((hf.continuous.comp (by fun_prop)).smul continuous_subtypeVal)
  have hball_int : IntegrableOn (fun v : E ↦ gradient f (x + μ • v)) (ball (0 : E) 1) volume :=
    integrableOn_ball_of_continuous (hgrad_cont.comp (by fun_prop))
  refine ext_inner_right ℝ fun w ↦ ?_
  have hlhs : ⟪gradient (sphericalSmooth μ f) x, w⟫_ℝ =
      (μ * (volume : Measure E).real (ball (0 : E) 1))⁻¹ *
        ∫ u : sphere (0 : E) 1, g (u : E) * ⟪(u : E), w⟫_ℝ ∂(volume : Measure E).toSphere := by
    rw [gradient_sphericalSmooth hf μ x, uniformBallMeasure_of_ne_zero one_ne_zero,
      ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, ← measureReal_def,
      real_inner_smul_left, real_inner_comm w, ← integral_inner hball_int]
    have hrew : (fun v : E ↦ ⟪w, gradient f (x + μ • v)⟫_ℝ) = fun v ↦ μ⁻¹ * ⟪gradient g v, w⟫_ℝ :=
      funext fun v ↦ by rw [real_inner_comm _ w, hg_grad v, real_inner_smul_left,
        inv_mul_cancel_left₀ hμ.ne']
    rw [hrew, integral_const_mul, integral_ball_inner_gradient_eq_integral_toSphere hg w, mul_inv]
    ring
  have hrhs : ⟪(d / μ) • ∫ u : sphere (0 : E) 1, f (x + μ • (u : E)) • (u : E)
        ∂(uniformSphereMeasure E), w⟫_ℝ =
      (μ * (volume : Measure E).real (ball (0 : E) 1))⁻¹ *
        ∫ u : sphere (0 : E) 1, g (u : E) * ⟪(u : E), w⟫_ℝ ∂(volume : Measure E).toSphere := by
    rw [uniformSphereMeasure_def, integral_smul_measure, ENNReal.toReal_inv, ← measureReal_def,
      Measure.toSphere_real_apply_univ, smul_smul, real_inner_smul_left, real_inner_comm w,
      ← integral_inner hsphere_int]
    have hinner_eq : (fun u : sphere (0 : E) 1 ↦ ⟪w, f (x + μ • (u : E)) • (u : E)⟫_ℝ) =
        fun u : sphere (0 : E) 1 ↦ g (u : E) * ⟪(u : E), w⟫_ℝ :=
      funext fun u ↦ by rw [real_inner_comm _ w, real_inner_smul_left]
    rw [hinner_eq]; congr 1
    change d / μ * (d * (volume : Measure E).real (ball (0 : E) 1))⁻¹ = _
    field_simp [hd_pos.ne', hμ.ne', hV_pos.ne']
  exact hlhs.trans hrhs.symm

/-- **Flaxman–Kalai–McMahan two-point spherical gradient identity**. -/
theorem gradient_sphericalSmooth_eq_smul_integral_twoPointDiff [Nontrivial E] {μ : ℝ} {f : E → ℝ}
    (hf : ContDiff ℝ 1 f) (hμ : 0 < μ) (x : E) :
    gradient (sphericalSmooth μ f) x = (finrank ℝ E : ℝ) •
      ∫ u : sphere (0 : E) 1, twoPointDiff μ f x (u : E) • (u : E) ∂(uniformSphereMeasure E) := by
  rw [gradient_sphericalSmooth_eq_smul_integral_sphere hf hμ x]; let μS := uniformSphereMeasure E
  let hPlus : sphere (0 : E) 1 → E := fun u ↦ f (x + μ • (u : E)) • (u : E)
  let hMinus : sphere (0 : E) 1 → E := fun u ↦ f (x - μ • (u : E)) • (u : E)
  have hPlus_cont : Continuous hPlus :=
    (hf.continuous.comp (by fun_prop)).smul continuous_subtypeVal
  have hMinus_cont : Continuous hMinus :=
    (hf.continuous.comp (by fun_prop)).smul continuous_subtypeVal
  have hanti : ∫ u, hMinus u ∂μS = -∫ u, hPlus u ∂μS := by
    let negIso : E ≃ₗᵢ[ℝ] E := LinearIsometryEquiv.neg ℝ
    let ψ : sphere (0 : E) 1 → sphere (0 : E) 1 := Subtype.map negIso fun u hu ↦ by simpa using hu
    have hψ_meas : Measurable ψ := negIso.continuous.measurable.subtype_map _
    have hmap := integral_map (μ := μS) hψ_meas.aemeasurable hPlus_cont.aestronglyMeasurable
    rw [negIso.map_uniformSphereMeasure] at hmap
    simp_rw [show ∀ u : sphere (0 : E) 1, hPlus (ψ u) = -hMinus u from fun u ↦ by
      simp only [hPlus, hMinus, show (ψ u : E) = -(u : E) from rfl, smul_neg, ← sub_eq_add_neg],
      integral_neg] at hmap; rw [hmap, neg_neg]
  rw [show (fun u : sphere (0 : E) 1 ↦ twoPointDiff μ f x (u : E) • (u : E)) =
        fun u ↦ (2 * μ)⁻¹ • (hPlus u - hMinus u) by
        ext u; simp only [twoPointDiff_def, hPlus, hMinus, div_eq_inv_mul]; module,
    integral_smul, integral_sub (integrable_of_continuous_sphere hPlus_cont)
      (integrable_of_continuous_sphere hMinus_cont), hanti, sub_neg_eq_add, ← two_smul ℝ,
    smul_smul, smul_smul]; congr 1; field_simp [hμ.ne']

/-- One-point spherical gradient identity specialized to `IsGradSmooth L f`. -/
theorem IsGradSmooth.gradient_sphericalSmooth_eq_smul_integral_sphere [Nontrivial E] {L μ : ℝ}
    {f : E → ℝ} (hf : IsGradSmooth L f) (hμ : 0 < μ) (x : E) :
    gradient (PaperLib.Optimization.sphericalSmooth μ f) x = ((finrank ℝ E : ℝ) / μ) •
      ∫ u : sphere (0 : E) 1, f (x + μ • (u : E)) • (u : E) ∂(uniformSphereMeasure E) :=
  PaperLib.Optimization.gradient_sphericalSmooth_eq_smul_integral_sphere hf.contDiff_one hμ x

/-- Symmetric two-point spherical gradient identity specialized to `IsGradSmooth L f`. -/
theorem IsGradSmooth.gradient_sphericalSmooth_eq_smul_integral_twoPointDiff [Nontrivial E] {L μ : ℝ}
    {f : E → ℝ} (hf : IsGradSmooth L f) (hμ : 0 < μ) (x : E) :
    gradient (PaperLib.Optimization.sphericalSmooth μ f) x = (finrank ℝ E : ℝ) •
      ∫ u : sphere (0 : E) 1, twoPointDiff μ f x (u : E) • (u : E) ∂(uniformSphereMeasure E) :=
  PaperLib.Optimization.gradient_sphericalSmooth_eq_smul_integral_twoPointDiff hf.contDiff_one hμ x

/-! ### 5. Isotropic Directional Projection Law & `L^p` Moment Bounds -/

/-- **Isotropic directional projection law**: `u ↦ |⟪z, u⟫_ℝ|` and `u ↦ ‖z‖ * |⟪e, u⟫_ℝ|` have the
same distribution under `uniformSphereMeasure E` for any `e : sphere (0 : E) 1`. -/
theorem map_abs_inner_uniformSphereMeasure_eq (z : E) (e : sphere (0 : E) 1) :
    (uniformSphereMeasure E).map (fun u : sphere (0 : E) 1 ↦ |⟪z, (u : E)⟫_ℝ|) =
      (uniformSphereMeasure E).map (fun u : sphere (0 : E) 1 ↦ ‖z‖ * |⟪(e : E), (u : E)⟫_ℝ|) := by
  let w : E := ‖z‖ • (e : E); let R : E ≃ₗᵢ[ℝ] E := Submodule.reflection (ℝ ∙ (z - w))ᗮ
  have hRz : R z = w := Submodule.reflection_sub (by simp [w, norm_smul, norm_eq_of_mem_sphere e])
  let φ : sphere (0 : E) 1 → sphere (0 : E) 1 := Subtype.map R fun u hu ↦ by simpa using hu
  calc (uniformSphereMeasure E).map (fun u : sphere (0 : E) 1 ↦ |⟪z, (u : E)⟫_ℝ|)
      = ((uniformSphereMeasure E).map φ).map
          (fun u : sphere (0 : E) 1 ↦ ‖z‖ * |⟪(e : E), (u : E)⟫_ℝ|) := by
            rw [Measure.map_map (by fun_prop) (R.continuous.measurable.subtype_map _)]; congr 1
            ext u; rw [Function.comp_apply, show (φ u : E) = R (u : E) from rfl,
              ← R.inner_map_map z (u : E), hRz, real_inner_smul_left, abs_mul,
              abs_of_nonneg (norm_nonneg z)]
    _ = (uniformSphereMeasure E).map (fun u : sphere (0 : E) 1 ↦ ‖z‖ * |⟪(e : E), (u : E)⟫_ℝ|) := by
            rw [R.map_uniformSphereMeasure]

/-- Exact isotropic second moment `∫ u, ⟪z, u⟫_ℝ ^ 2 ∂(uniformSphereMeasure E) = ‖z‖ ^ 2 / d`. -/
theorem integral_inner_sq_uniformSphereMeasure_eq (z : E) :
    ∫ u : sphere (0 : E) 1, ⟪z, (u : E)⟫_ℝ ^ 2 ∂(uniformSphereMeasure E) =
      ‖z‖ ^ 2 / (finrank ℝ E : ℝ) := by
  simp only [sq, integral_inner_mul_inner_uniformSphereMeasure, real_inner_self_eq_norm_sq]

/-- **Fractional $L^p$ moment bound on the unit sphere** (`0 < p ≤ 2`). -/
theorem integral_abs_inner_rpow_uniformSphereMeasure_le [Nontrivial E] {p : ℝ} (hp0 : 0 < p)
    (hp2 : p ≤ 2) (z : E) :
    ∫ u : sphere (0 : E) 1, |⟪z, (u : E)⟫_ℝ| ^ p ∂(uniformSphereMeasure E) ≤
      (‖z‖ / Real.sqrt (finrank ℝ E)) ^ p := by
  let μS := uniformSphereMeasure E; set d : ℝ := (finrank ℝ E : ℝ)
  have hd_pos : 0 < d := Nat.cast_pos.2 finrank_pos
  let q : ℝ := 2 / p; have hq : 1 ≤ q := (one_le_div hp0).2 hp2
  let ψ : ℝ → ℝ := fun t ↦ t ^ q; let F : sphere (0 : E) 1 → ℝ := fun u ↦ |⟪z, (u : E)⟫_ℝ| ^ p
  have hF_cont : Continuous F :=
    ((continuous_const.inner continuous_subtypeVal).abs).rpow_const fun _ ↦ Or.inr hp0.le
  have hcomp_eq : ψ ∘ F = fun u : sphere (0 : E) 1 ↦ ⟪z, (u : E)⟫_ℝ ^ 2 := by
    ext u; dsimp [ψ, F, q]
    rw [← Real.rpow_mul (abs_nonneg _), mul_div_cancel₀ _ hp0.ne', Real.rpow_two, sq_abs]
  have hcomp_int : Integrable (ψ ∘ F) μS := hcomp_eq ▸
    integrable_of_continuous_sphere ((continuous_const.inner continuous_subtypeVal).pow 2)
  have hjensen := (convexOn_rpow hq).map_integral_le
    (continuousOn_id.rpow_const fun _ _ ↦ Or.inr (zero_le_one.trans hq)) isClosed_Ici
    (ae_of_all _ fun u ↦ Real.rpow_nonneg (abs_nonneg _) p)
    (integrable_of_continuous_sphere hF_cont) hcomp_int
  have hcomp_app : (fun u : sphere (0 : E) 1 ↦ ψ (F u)) =
      fun u : sphere (0 : E) 1 ↦ ⟪z, (u : E)⟫_ℝ ^ 2 := hcomp_eq
  rw [hcomp_app, integral_inner_sq_uniformSphereMeasure_eq z, show ‖z‖ ^ 2 / d =
    (‖z‖ / Real.sqrt d) ^ (2 : ℝ) by rw [Real.rpow_two, div_pow, Real.sq_sqrt hd_pos.le]] at hjensen
  have hint_nn : 0 ≤ ∫ u, F u ∂μS := integral_nonneg fun u ↦ Real.rpow_nonneg (abs_nonneg _) p
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hint_nn q) hjensen (by positivity : 0 ≤ p / 2)
  rw [show (ψ (∫ u, F u ∂μS)) ^ (p / 2) = ∫ u, F u ∂μS by
        dsimp [ψ, q]; rw [← Real.rpow_mul hint_nn, div_mul_div_cancel₀ hp0.ne',
          div_self two_ne_zero, Real.rpow_one],
      show ((‖z‖ / Real.sqrt d) ^ (2 : ℝ)) ^ (p / 2) = (‖z‖ / Real.sqrt d) ^ p by
        rw [← Real.rpow_mul (div_nonneg (norm_nonneg z) (Real.sqrt_nonneg d)),
          mul_div_cancel₀ _ two_ne_zero]] at hpow
  exact hpow

/-- **Power-law Markov tail bound on the unit sphere** (`0 < p ≤ 2`, `0 < r`). -/
theorem measureReal_abs_inner_uniformSphereMeasure_gt_le [Nontrivial E] {p r : ℝ}
    (hp0 : 0 < p) (hp2 : p ≤ 2) (hr : 0 < r) (z : E) :
    (uniformSphereMeasure E).real {u : sphere (0 : E) 1 | r < |⟪z, (u : E)⟫_ℝ|} ≤
      (‖z‖ / (r * Real.sqrt (finrank ℝ E))) ^ p := by
  let μS := uniformSphereMeasure E; let A : Set (sphere (0 : E) 1) := {u | r < |⟪z, (u : E)⟫_ℝ|}
  let F : sphere (0 : E) 1 → ℝ := fun u ↦ |⟪z, (u : E)⟫_ℝ| ^ p
  have hA_meas : MeasurableSet A :=
    (isOpen_lt continuous_const ((continuous_const.inner continuous_subtypeVal).abs)).measurableSet
  have hF_int : Integrable F μS := integrable_of_continuous_sphere
    (((continuous_const.inner continuous_subtypeVal).abs).rpow_const fun _ ↦ Or.inr hp0.le)
  have hmarkov : r ^ p * μS.real A ≤ (‖z‖ / Real.sqrt (finrank ℝ E)) ^ p := by
    calc r ^ p * μS.real A
        = ∫ _u in A, r ^ p ∂μS := by rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ u in A, F u ∂μS :=
          setIntegral_mono_on (integrableOn_const (measure_ne_top μS A)) hF_int.integrableOn hA_meas
            fun u hu ↦ Real.rpow_le_rpow hr.le (le_of_lt hu) hp0.le
      _ ≤ ∫ u, F u ∂μS :=
          setIntegral_le_integral hF_int (ae_of_all _ fun u ↦ Real.rpow_nonneg (abs_nonneg _) p)
      _ ≤ (‖z‖ / Real.sqrt (finrank ℝ E)) ^ p :=
          integral_abs_inner_rpow_uniformSphereMeasure_le hp0 hp2 z
  rw [← le_div_iff₀' (Real.rpow_pos_of_pos hr p)] at hmarkov
  exact hmarkov.trans_eq <| by
    rw [← Real.div_rpow (div_nonneg (norm_nonneg z) (Real.sqrt_nonneg _)) hr.le, div_div,
      mul_comm (Real.sqrt _) r]

end SphericalSmoothBasic

/-! ### 6. Concrete Benchmark & Sharpness Witnesses (`EuclideanSpace ℝ (Fin 2)`) -/

private lemma hasGradientAt_norm_sq_fin2 (x : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖z‖ ^ 2) ((2 : ℝ) • x) x :=
  hasGradientAt_iff_hasFDerivAt.2 <| (hasFDerivAt_id x).norm_sq.congr_fderiv (by ext v; simp)

/-- `x ↦ ‖x‖ ^ 2` on `EuclideanSpace ℝ (Fin 2)` is `2`-gradient-smooth with gradient `2 • x`. -/
theorem isGradSmooth_norm_sq_fin2 :
    IsGradSmooth 2 (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2) := by
  refine ⟨by norm_num, fun x ↦ (hasGradientAt_norm_sq_fin2 x).differentiableAt, fun x y ↦ ?_⟩
  rw [(hasGradientAt_norm_sq_fin2 x).gradient, (hasGradientAt_norm_sq_fin2 y).gradient, ← smul_sub,
    norm_smul, Real.norm_of_nonneg zero_le_two]

/-- Closed-form spherical smoothing `sphericalSmooth μ (‖·‖ ^ 2) x = ‖x‖ ^ 2 + μ ^ 2 / 2` on
`EuclideanSpace ℝ (Fin 2)` for `0 ≤ μ`. -/
theorem sphericalSmooth_norm_sq_fin2 {μ : ℝ} (hμ : 0 ≤ μ) (x : EuclideanSpace ℝ (Fin 2)) :
    sphericalSmooth μ (fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖z‖ ^ 2) x = ‖x‖ ^ 2 + μ ^ 2 / 2 := by
  let E₂ := EuclideanSpace ℝ (Fin 2); let m := uniformBallMeasure (0 : E₂) 1
  have : IsProbabilityMeasure m := isProbabilityMeasure_uniformBallMeasure zero_le_one
  have hsq : Integrable (fun v : E₂ ↦ ‖v‖ ^ 2) m := by
    simpa only [zero_add, one_smul] using integrable_shift_uniformBallMeasure
      (by fun_prop : Continuous fun v : E₂ ↦ ‖v‖ ^ 2) 1 0
  have hin : Integrable (fun v : E₂ ↦ 2 * μ * ⟪x, v⟫_ℝ) m := by
    simpa only [zero_add, one_smul] using integrable_shift_uniformBallMeasure
      (by fun_prop : Continuous fun v : E₂ ↦ 2 * μ * ⟪x, v⟫_ℝ) 1 0
  have hexp : (fun v : E₂ ↦ ‖x + μ • v‖ ^ 2) =
      fun v ↦ (‖x‖ ^ 2 + 2 * μ * ⟪x, v⟫_ℝ) + μ ^ 2 * ‖v‖ ^ 2 := funext fun v ↦ by
    rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg hμ, mul_pow]; ring
  have hmean : ∫ v : E₂, 2 * μ * ⟪x, v⟫_ℝ ∂m = 0 :=
    integral_const_mul_inner_uniformBallMeasure (2 * μ) x
  have hmom : ∫ v : E₂, ‖v‖ ^ 2 ∂m = 1 / 2 := by
    have h := integral_norm_sub_sq_uniformBallMeasure (0 : E₂) zero_le_one
    rw [show finrank ℝ E₂ = 2 by simp [E₂]] at h; simpa only [sub_zero, m] using
      (by linarith : ∫ v : E₂, ‖v - 0‖ ^ 2 ∂(uniformBallMeasure (0 : E₂) 1) = 1 / 2)
  have h1_int : Integrable (fun v : E₂ ↦ ‖x‖ ^ 2 + 2 * μ * ⟪x, v⟫_ℝ) m := by
    simpa only [Pi.add_def] using (integrable_const (‖x‖ ^ 2)).add hin
  rw [sphericalSmooth_def, hexp, integral_add h1_int (hsq.const_mul _),
    integral_add (integrable_const _) hin, integral_const, probReal_univ, one_smul, hmean,
    add_zero, integral_const_mul, hmom]; ring

/-- Non-vacuity benchmark witness on `EuclideanSpace ℝ (Fin 2)` at `EuclideanSpace.single 0 1`. -/
private theorem exists_fin2_sphericalSmooth_benchmark_witness :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ‖x‖ ^ 2
    let x₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    IsGradSmooth 2 f ∧ (∀ y, 0 ≤ f y) ∧ ‖gradient f x₀‖ ^ 2 = 2 * 2 * (f x₀ - 0) ∧
      ‖gradient f x₀‖ ^ 2 = 4 ∧ sphericalSmooth 1 f x₀ = 3 / 2 ∧
      gradient (sphericalSmooth 1 f) x₀ = (2 : ℝ) • x₀ ∧
      (2 : ℝ) • (∫ u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
          twoPointDiff 1 f x₀ (u : EuclideanSpace ℝ (Fin 2)) • (u : EuclideanSpace ℝ (Fin 2))
            ∂(uniformSphereMeasure (EuclideanSpace ℝ (Fin 2)))) = (2 : ℝ) • x₀ ∧
      (2 : ℝ) • x₀ ≠ 0 := by
  dsimp only
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ‖x‖ ^ 2
  let x₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have hx₀_norm : ‖x₀‖ = 1 := by simp [x₀]
  have hgrad_norm : ‖gradient f x₀‖ ^ 2 = 4 := by
    rw [(hasGradientAt_norm_sq_fin2 x₀).gradient, norm_smul, hx₀_norm]; norm_num
  have hsm_eq : sphericalSmooth 1 f = fun x ↦ f x + 1 / 2 :=
    funext fun x ↦ by simpa [f] using sphericalSmooth_norm_sq_fin2 zero_le_one x
  have hgrad_sm : gradient (sphericalSmooth 1 f) x₀ = (2 : ℝ) • x₀ := by
    rw [hsm_eq]
    have hadd : HasGradientAt (fun x ↦ f x + 1 / 2) ((2 : ℝ) • x₀ + 0) x₀ :=
      hasGradientAt_iff_hasFDerivAt.2 <| by
        rw [map_add, map_zero]
        exact (hasGradientAt_norm_sq_fin2 x₀).hasFDerivAt.add (hasFDerivAt_const (1 / 2 : ℝ) x₀)
    simpa using hadd.gradient
  have hfkm := isGradSmooth_norm_sq_fin2.gradient_sphericalSmooth_eq_smul_integral_twoPointDiff
    zero_lt_one x₀
  simp only [finrank_euclideanSpace, Fintype.card_fin, Nat.cast_ofNat] at hfkm
  refine ⟨isGradSmooth_norm_sq_fin2, fun y ↦ sq_nonneg ‖y‖, ?_, hgrad_norm, ?_, hgrad_sm,
    hfkm.symm.trans hgrad_sm, ?_⟩
  · rw [hgrad_norm]; change 4 = 2 * 2 * (‖x₀‖ ^ 2 - 0); rw [hx₀_norm]; norm_num
  · rw [sphericalSmooth_norm_sq_fin2 zero_le_one x₀, hx₀_norm]; norm_num
  · intro h0; have hnorm0 : ‖(2 : ℝ) • x₀‖ = 0 := by rw [h0, norm_zero]
    rw [norm_smul, hx₀_norm] at hnorm0; norm_num at hnorm0

/-- **Sharpness witness without `BddBelow`**: on `EuclideanSpace ℝ (Fin 2)`, an unbounded linear
objective satisfies `IsGradSmooth L` for every `L ≥ 0` yet violates
`‖gradient ℓ x‖ ^ 2 ≤ 2 * L * (ℓ x - f_star)` for every `L ≥ 0` and every `f_star : ℝ`. -/
theorem exists_fin2_not_bddBelow_norm_gradient_sq_counterexample :
    ∃ ℓ : EuclideanSpace ℝ (Fin 2) → ℝ,
      (∀ L : ℝ, 0 ≤ L → IsGradSmooth L ℓ) ∧ ¬ BddBelow (range ℓ) ∧
        ∀ (L f_star : ℝ), 0 ≤ L →
          ∃ x : EuclideanSpace ℝ (Fin 2), ¬ ‖gradient ℓ x‖ ^ 2 ≤ 2 * L * (ℓ x - f_star) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  let ℓ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ⟪e₀, x⟫_ℝ
  have hℓ_grad : ∀ x : EuclideanSpace ℝ (Fin 2), HasGradientAt ℓ e₀ x := fun x ↦
    hasGradientAt_iff_hasFDerivAt.2 (toDual ℝ (EuclideanSpace ℝ (Fin 2)) e₀).hasFDerivAt
  have hgrad_eq : ∀ x : EuclideanSpace ℝ (Fin 2), gradient ℓ x = e₀ := fun x ↦ (hℓ_grad x).gradient
  refine ⟨ℓ, ?_, ?_, ?_⟩
  · intro L hL; refine ⟨hL, fun x ↦ (hℓ_grad x).differentiableAt, fun x y ↦ ?_⟩
    rw [hgrad_eq x, hgrad_eq y, sub_self, norm_zero]; exact mul_nonneg hL (norm_nonneg _)
  · rintro ⟨b, hb⟩; linarith [hb (mem_range_self ((b - 1) • e₀)),
      show ℓ ((b - 1) • e₀) = b - 1 by simp [ℓ, real_inner_smul_right, he₀_norm]]
  · intro L f_star hL; refine ⟨(f_star - 1) • e₀, ?_⟩
    rw [hgrad_eq, he₀_norm, one_pow, show ℓ ((f_star - 1) • e₀) = f_star - 1 by
      simp [ℓ, real_inner_smul_right, he₀_norm], not_le]; nlinarith

end PaperLib.Optimization
