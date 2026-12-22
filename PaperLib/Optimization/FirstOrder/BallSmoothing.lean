/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.Smoothness
public import TauCeti.Probability.Distributions.Uniform.Ball.Basic

import TauCeti.Analysis.Calculus.FDeriv.Integral
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.Analysis.SpecialFunctions.SmoothTransition

/-!
# Unit-Ball Smoothing and Spherical Stokes Unbiasedness

On a finite-dimensional real inner product space `E`, averaging a function `f : E → ℝ` over the
uniform probability measure `TauCeti.Probability.uniformBallMeasure (0 : E) 1` on the unit ball
produces the smooth surrogate `ballSmooth μ f x = ∫ t, f (x + μ • t) ∂uniformBallMeasure 0 1`.
This module proves preservation of convexity and `L`-Lipschitz gradients, the uniform smoothing
sandwich `f x ≤ ballSmooth μ f x ≤ f x + L * μ ^ 2 / 2`, the coordinate-free unit-ball
divergence theorem `integral_ball_inner_grad_eq_toSphere`, and exact Stokes unbiasedness of the
two-point spherical zeroth-order estimator `zerothOrderOracle`.

## Main definitions

* `PaperLib.Optimization.ballSmooth`: unit-ball smoothed objective `f_μ(x)`.
* `PaperLib.Optimization.ballSmoothGrad`: unit-ball smoothed gradient field `g_μ(x)`.
* `PaperLib.Optimization.zerothOrderOracle`: two-point spherical zeroth-order gradient estimator
  on `Metric.sphere (0 : E) 1`.

## Main results

* `PaperLib.Optimization.convexOn_ballSmooth`: unit-ball smoothing preserves global convexity.
* `PaperLib.Optimization.hasFDerivAt_ballSmooth`,
  `PaperLib.Optimization.hasLipschitzGrad_ballSmooth`: differentiation under the unit-ball
  integral and preservation of `L`-Lipschitz gradients.
* `PaperLib.Optimization.le_ballSmooth_of_convexOn`,
  `PaperLib.Optimization.ballSmooth_le_add_of_hasLipschitzGrad`: uniform smoothing sandwich
  `f x ≤ ballSmooth μ f x ≤ f x + L * μ ^ 2 / 2`.
* `PaperLib.Optimization.integral_ball_inner_grad_eq_toSphere`: coordinate-free unit-ball
  divergence theorem relating `∫ u in ball 0 1, ⟪g u, v⟫ ∂volume` to
  `∫ s : sphere 0 1, ⟪(s : E), v⟫ * h s ∂volume.toSphere`.
* `PaperLib.Optimization.integral_zerothOrderOracle_eq_ballSmoothGrad`: exact spherical Stokes
  unbiasedness `∫ s, zerothOrderOracle μ f x s ∂uniformSphereMeasure E = ballSmoothGrad μ g x`.
* `PaperLib.Optimization.ballSmooth_half_norm_sq`, `PaperLib.Optimization.ballSmoothGrad_id`:
  closed-form quadratic evaluations.

## References

* Abraham D. Flaxman, Adam Tauman Kalai, and H. Brendan McMahan, *Online convex optimization in
  the bandit setting: gradient descent without a gradient*, Proc. 16th Annual ACM-SIAM Symposium
  on Discrete Algorithms (SODA), 2005, pp. 385–394.
* John C. Duchi, Peter L. Bartlett, and Martin J. Wainwright, *Randomized smoothing for
  (parallel) stochastic optimization*, 2012 IEEE 51st IEEE Conference on Decision and Control
  (CDC), 2012, pp. 5442–5444, DOI:10.1109/CDC.2012.6426698.
* Yurii Nesterov, *Lectures on Convex Optimization*, 2nd ed., Springer Optimization and Its
  Applications 137, Springer, 2018, DOI:10.1007/978-3-319-91578-4.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Module ProbabilityTheory Set Topology
open scoped ENNReal RealInnerProductSpace

namespace PaperLib.Optimization

open TauCeti

/-! ### Unit-ball smoothing and gradient smoothness preservation -/

section BallSmoothing

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Unit-ball smoothing `f_μ(x) = ∫ t, f (x + μ • t) ∂(uniformBallMeasure 0 1)`. -/
def ballSmooth (μ : ℝ) (f : E → ℝ) (x : E) : ℝ :=
  ∫ t, f (x + μ • t) ∂(TauCeti.Probability.uniformBallMeasure (0 : E) 1)

/-- Smoothed gradient field `g_μ(x) = ∫ t, g (x + μ • t) ∂(uniformBallMeasure 0 1)`. -/
def ballSmoothGrad (μ : ℝ) (g : E → E) (x : E) : E :=
  ∫ t, g (x + μ • t) ∂(TauCeti.Probability.uniformBallMeasure (0 : E) 1)

/-- Defining formula for `PaperLib.Optimization.ballSmooth`. -/
theorem ballSmooth_def (μ : ℝ) (f : E → ℝ) (x : E) :
    ballSmooth μ f x =
      ∫ t, f (x + μ • t) ∂(TauCeti.Probability.uniformBallMeasure (0 : E) 1) := by rfl

/-- Defining formula for `PaperLib.Optimization.ballSmoothGrad`. -/
theorem ballSmoothGrad_def (μ : ℝ) (g : E → E) (x : E) :
    ballSmoothGrad μ g x =
      ∫ t, g (x + μ • t) ∂(TauCeti.Probability.uniformBallMeasure (0 : E) 1) := by rfl

/-- Unit-ball smoothing with radius `0` recovers `f` pointwise. -/
@[simp, grind =]
theorem ballSmooth_zero (f : E → ℝ) (x : E) : ballSmooth 0 f x = f x := by
  have : IsProbabilityMeasure (TauCeti.Probability.uniformBallMeasure (0 : E) 1) :=
    TauCeti.Probability.isProbabilityMeasure_uniformBallMeasure zero_le_one
  simp [ballSmooth_def]

/-- Unit-ball smoothing of a constant function returns that constant. -/
@[simp]
theorem ballSmooth_const (μ c : ℝ) (x : E) : ballSmooth μ (fun _ ↦ c) x = c := by
  have : IsProbabilityMeasure (TauCeti.Probability.uniformBallMeasure (0 : E) 1) :=
    TauCeti.Probability.isProbabilityMeasure_uniformBallMeasure zero_le_one
  simp [ballSmooth_def]

/-- Unit-ball smoothing of the zero function is zero. -/
@[simp, grind =]
theorem ballSmooth_zero_fun (μ : ℝ) (x : E) : ballSmooth μ 0 x = 0 := by
  simp [ballSmooth_def]

/-- Unit-ball smoothing commutes with negation. -/
theorem ballSmooth_neg (μ : ℝ) (f : E → ℝ) (x : E) : ballSmooth μ (-f) x = -ballSmooth μ f x := by
  simp [ballSmooth_def, integral_neg]

/-- Unit-ball smoothing of a gradient field with radius `0` recovers `g` pointwise. -/
@[simp, grind =]
theorem ballSmoothGrad_zero (g : E → E) (x : E) : ballSmoothGrad 0 g x = g x := by
  have : IsProbabilityMeasure (TauCeti.Probability.uniformBallMeasure (0 : E) 1) :=
    TauCeti.Probability.isProbabilityMeasure_uniformBallMeasure zero_le_one
  simp [ballSmoothGrad_def]

/-- Unit-ball smoothing of a constant vector field returns that constant. -/
@[simp]
theorem ballSmoothGrad_const (μ : ℝ) (v x : E) : ballSmoothGrad μ (fun _ ↦ v) x = v := by
  have : IsProbabilityMeasure (TauCeti.Probability.uniformBallMeasure (0 : E) 1) :=
    TauCeti.Probability.isProbabilityMeasure_uniformBallMeasure zero_le_one
  simp [ballSmoothGrad_def]

/-- Unit-ball smoothing of the zero vector field is zero. -/
@[simp, grind =]
theorem ballSmoothGrad_zero_fun (μ : ℝ) (x : E) : ballSmoothGrad μ 0 x = 0 := by
  simp [ballSmoothGrad_def]

/-- Unit-ball smoothing of a gradient field commutes with negation. -/
theorem ballSmoothGrad_neg (μ : ℝ) (g : E → E) (x : E) :
    ballSmoothGrad μ (-g) x = -ballSmoothGrad μ g x := by
  simp [ballSmoothGrad_def, integral_neg]

private lemma integrable_comp_add_smul_uniformBallMeasure {F' : Type*} [NormedAddCommGroup F']
    {φ : E → F'} (hφ : Continuous φ) (μ : ℝ) (x : E) :
    Integrable (fun t : E ↦ φ (x + μ • t)) (TauCeti.Probability.uniformBallMeasure (0 : E) 1) := by
  have hcomp : Continuous fun t : E ↦ φ (x + μ • t) := by fun_prop
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : E) 1).exists_bound_of_continuousOn hcomp.continuousOn
  refine Integrable.of_bound hcomp.aestronglyMeasurable C ?_
  filter_upwards [TauCeti.Probability.ae_mem_closedBall_uniformBallMeasure (0 : E) 1] with t ht
  exact hC t ht

private lemma integrable_inner_smul_uniformBallMeasure (v : E) (μ : ℝ) :
    Integrable (fun t : E ↦ ⟪v, μ • t⟫) (TauCeti.Probability.uniformBallMeasure (0 : E) 1) := by
  have hcont : Continuous fun t : E ↦ ⟪v, μ • t⟫ := by fun_prop
  simpa only [zero_add, one_smul] using
    integrable_comp_add_smul_uniformBallMeasure hcont 1 0

private lemma integral_inner_smul_uniformBallMeasure (v : E) (μ : ℝ) :
    ∫ t : E, ⟪v, μ • t⟫ ∂(TauCeti.Probability.uniformBallMeasure (0 : E) 1) = 0 := by
  have hlin : (fun t : E ↦ ⟪v, μ • t⟫) = fun t ↦ μ * ⟪v, t⟫ :=
    funext fun t ↦ real_inner_smul_right _ _ _
  have hid : Integrable (fun t : E ↦ t) (TauCeti.Probability.uniformBallMeasure (0 : E) 1) := by
    simpa only [zero_add, one_smul, id_eq] using
      integrable_comp_add_smul_uniformBallMeasure (continuous_id : Continuous (id : E → E)) 1 0
  rw [hlin, integral_const_mul, integral_inner hid,
    TauCeti.Probability.integral_id_uniformBallMeasure (0 : E) zero_le_one, inner_zero_right,
    mul_zero]

/-- Unit-ball smoothing preserves global convexity of continuous functions. -/
theorem convexOn_ballSmooth (μ : ℝ) {f : E → ℝ} (hf : ConvexOn ℝ univ f) (hfc : Continuous f) :
    ConvexOn ℝ univ (ballSmooth μ f) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hix := integrable_comp_add_smul_uniformBallMeasure hfc μ x
  have hiy := integrable_comp_add_smul_uniformBallMeasure hfc μ y
  have hlin : ∀ t : E,
      f ((a • x + b • y) + μ • t) ≤ a * f (x + μ • t) + b * f (y + μ • t) := fun t ↦ by
    have hpt : (a • x + b • y) + μ • t = a • (x + μ • t) + b • (y + μ • t) := by
      have hsmul : a • (μ • t) + b • (μ • t) = μ • t := by
        rw [← add_smul, hab, one_smul]
      rw [smul_add, smul_add]
      calc (a • x + b • y) + μ • t
          = (a • x + b • y) + (a • (μ • t) + b • (μ • t)) := by rw [hsmul]
        _ = (a • x + a • (μ • t)) + (b • y + b • (μ • t)) := by abel
    rw [hpt]
    exact hf.2 (mem_univ _) (mem_univ _) ha hb hab
  simp only [ballSmooth_def, smul_eq_mul]
  calc ∫ t, f ((a • x + b • y) + μ • t) ∂(TauCeti.Probability.uniformBallMeasure (0 : E) 1)
      ≤ ∫ t, (a * f (x + μ • t) + b * f (y + μ • t))
          ∂(TauCeti.Probability.uniformBallMeasure (0 : E) 1) :=
        integral_mono (integrable_comp_add_smul_uniformBallMeasure hfc μ _)
          ((hix.const_mul a).add (hiy.const_mul b)) hlin
    _ = a * ballSmooth μ f x + b * ballSmooth μ f y := by
        rw [integral_add (hix.const_mul a) (hiy.const_mul b),
          integral_const_mul, integral_const_mul, ballSmooth_def, ballSmooth_def]

/-- Differentiating under the unit-ball integral: `ballSmooth μ f` has gradient
`ballSmoothGrad μ g` whenever `HasLipschitzGrad L f g`. -/
theorem hasFDerivAt_ballSmooth {L : ℝ} {f : E → ℝ} {g : E → E} (h : HasLipschitzGrad L f g)
    (μ : ℝ) (x₀ : E) : HasFDerivAt (ballSmooth μ f) (innerSL ℝ (ballSmoothGrad μ g x₀)) x₀ := by
  let m := TauCeti.Probability.uniformBallMeasure (0 : E) 1
  let F : E → E → ℝ := fun x t ↦ f (x + μ • t)
  let F' : E → E → E →L[ℝ] ℝ := fun x t ↦ innerSL ℝ (g (x + μ • t))
  have hF_meas : ∀ᶠ x in 𝓝 x₀, AEStronglyMeasurable (F x) m := Eventually.of_forall fun x ↦
    (h.continuous.comp (by fun_prop : Continuous fun t : E ↦ x + μ • t)).aestronglyMeasurable
  have hF_int : Integrable (F x₀) m :=
    integrable_comp_add_smul_uniformBallMeasure h.continuous μ x₀
  have hg_cont : Continuous fun t : E ↦ g (x₀ + μ • t) :=
    h.continuous_grad.comp (by fun_prop)
  have hF'_meas : AEStronglyMeasurable (F' x₀) m :=
    ((innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).continuous.comp hg_cont).aestronglyMeasurable
  have h_bound : ∀ᵐ t ∂m, ∀ x ∈ ball x₀ 1, ‖F' x t‖ ≤ ‖g x₀‖ + L * (1 + |μ|) := by
    filter_upwards [TauCeti.Probability.ae_mem_closedBall_uniformBallMeasure (0 : E) 1]
      with t ht x hx
    rw [mem_closedBall_zero_iff] at ht
    rw [mem_ball, dist_eq_norm] at hx
    have hnorm : ‖F' x t‖ = ‖g (x + μ • t)‖ := innerSL_apply_norm ℝ _
    rw [hnorm]
    calc ‖g (x + μ • t)‖
        ≤ ‖g x₀‖ + ‖g (x + μ • t) - g x₀‖ := norm_le_insert' _ _
      _ ≤ ‖g x₀‖ + L * ‖(x + μ • t) - x₀‖ := add_le_add_right (h.lipschitz _ _) _
      _ ≤ ‖g x₀‖ + L * (1 + |μ|) := by
          refine add_le_add_right (mul_le_mul_of_nonneg_left ?_ h.nonneg) _
          calc ‖(x + μ • t) - x₀‖ = ‖(x - x₀) + μ • t‖ := by congr 1; abel
            _ ≤ ‖x - x₀‖ + ‖μ • t‖ := norm_add_le _ _
            _ ≤ 1 + |μ| := add_le_add hx.le (by
                rw [norm_smul, Real.norm_eq_abs]
                exact mul_le_of_le_one_right (abs_nonneg μ) ht)
  have h_diff : ∀ᵐ t ∂m, ∀ x ∈ ball x₀ 1, HasFDerivAt (F · t) (F' x t) x :=
    Eventually.of_forall fun t x _ ↦ by
      have hcomp := (h.hasFDerivAt (x + μ • t)).comp x ((hasFDerivAt_id x).add_const (μ • t))
      simpa [F, F', Function.comp_def] using hcomp
  have hderiv := hasFDerivAt_integral_of_dominated_of_fderiv_le (ball_mem_nhds x₀ zero_lt_one)
    hF_meas hF_int hF'_meas h_bound (integrable_const _) h_diff
  have hg_int : Integrable (fun t : E ↦ g (x₀ + μ • t)) m :=
    integrable_comp_add_smul_uniformBallMeasure h.continuous_grad μ x₀
  have hcomm : (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ) (ballSmoothGrad μ g x₀) = ∫ t, F' x₀ t ∂m := by
    rw [ballSmoothGrad_def]
    exact ((innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).integral_comp_comm hg_int).symm
  rwa [← hcomm] at hderiv

/-- Unit-ball smoothing preserves `L`-Lipschitz gradients. -/
theorem hasLipschitzGrad_ballSmooth {L : ℝ} {f : E → ℝ} {g : E → E} (h : HasLipschitzGrad L f g)
    (μ : ℝ) : HasLipschitzGrad L (ballSmooth μ f) (ballSmoothGrad μ g) := by
  refine ⟨h.nonneg, hasFDerivAt_ballSmooth h μ, fun x y ↦ ?_⟩
  have : IsProbabilityMeasure (TauCeti.Probability.uniformBallMeasure (0 : E) 1) :=
    TauCeti.Probability.isProbabilityMeasure_uniformBallMeasure zero_le_one
  have hix := integrable_comp_add_smul_uniformBallMeasure h.continuous_grad μ x
  have hiy := integrable_comp_add_smul_uniformBallMeasure h.continuous_grad μ y
  rw [ballSmoothGrad_def, ballSmoothGrad_def, ← integral_sub hix hiy]
  calc ‖∫ t, (g (x + μ • t) - g (y + μ • t))
          ∂(TauCeti.Probability.uniformBallMeasure (0 : E) 1)‖
      ≤ ∫ t, ‖g (x + μ • t) - g (y + μ • t)‖
          ∂(TauCeti.Probability.uniformBallMeasure (0 : E) 1) :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ _t, L * ‖x - y‖ ∂(TauCeti.Probability.uniformBallMeasure (0 : E) 1) := by
        refine integral_mono (hix.sub hiy).norm (integrable_const _) fun t ↦ ?_
        simpa [add_sub_add_right_eq_sub] using h.lipschitz (x + μ • t) (y + μ • t)
    _ = L * ‖x - y‖ := by simp

/-- For convex `L`-smooth `f`, the unit-ball smoothing majorizes `f`: `f x ≤ ballSmooth μ f x`. -/
theorem le_ballSmooth_of_convexOn {L : ℝ} {f : E → ℝ} {g : E → E} (hconv : ConvexOn ℝ univ f)
    (h : HasLipschitzGrad L f g) (μ : ℝ) (x : E) : f x ≤ ballSmooth μ f x := by
  have : IsProbabilityMeasure (TauCeti.Probability.uniformBallMeasure (0 : E) 1) :=
    TauCeti.Probability.isProbabilityMeasure_uniformBallMeasure zero_le_one
  have hin : Integrable (fun t : E ↦ ⟪g x, μ • t⟫)
      (TauCeti.Probability.uniformBallMeasure (0 : E) 1) :=
    integrable_inner_smul_uniformBallMeasure (g x) μ
  have hsupp : ∀ t : E, f x + ⟪g x, μ • t⟫ ≤ f (x + μ • t) := fun t ↦ by
    simpa only [add_sub_cancel_left] using hconv.add_inner_le_of_hasFDerivAt (h.hasFDerivAt x)
      (x + μ • t)
  calc f x
      = ∫ t : E, (f x + ⟪g x, μ • t⟫) ∂(TauCeti.Probability.uniformBallMeasure (0 : E) 1) := by
          rw [integral_add (integrable_const (f x)) hin, integral_const, probReal_univ, one_smul,
            integral_inner_smul_uniformBallMeasure, add_zero]
    _ ≤ ballSmooth μ f x :=
        integral_mono ((integrable_const (f x)).add hin)
          (integrable_comp_add_smul_uniformBallMeasure h.continuous μ x) hsupp

/-- Uniform quadratic smoothing error bound `ballSmooth μ f x ≤ f x + L * μ ^ 2 / 2`. -/
theorem ballSmooth_le_add_of_hasLipschitzGrad {L : ℝ} {f : E → ℝ} {g : E → E}
    (h : HasLipschitzGrad L f g) (μ : ℝ) (x : E) : ballSmooth μ f x ≤ f x + L * μ ^ 2 / 2 := by
  have : IsProbabilityMeasure (TauCeti.Probability.uniformBallMeasure (0 : E) 1) :=
    TauCeti.Probability.isProbabilityMeasure_uniformBallMeasure zero_le_one
  let m := TauCeti.Probability.uniformBallMeasure (0 : E) 1
  have hin : Integrable (fun t : E ↦ ⟪g x, μ • t⟫) m :=
    integrable_inner_smul_uniformBallMeasure (g x) μ
  have hae : ∀ᵐ t ∂m, f (x + μ • t) ≤ f x + ⟪g x, μ • t⟫ + L * μ ^ 2 / 2 := by
    filter_upwards [TauCeti.Probability.ae_mem_closedBall_uniformBallMeasure (0 : E) 1] with t ht
    rw [mem_closedBall_zero_iff] at ht
    have hdesc := h.apply_le_add_inner_add_div_norm_sq x (x + μ • t)
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at hdesc
    have hsq : L / 2 * (μ ^ 2 * ‖t‖ ^ 2) ≤ L * μ ^ 2 / 2 := by
      have ht2 : ‖t‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg t]
      have hmul := mul_le_mul_of_nonneg_left ht2
        (mul_nonneg (div_nonneg h.nonneg zero_le_two) (sq_nonneg μ))
      linarith
    linarith
  have h1 : Integrable (fun t : E ↦ f x + ⟪g x, μ • t⟫) m :=
    (integrable_const (f x)).add hin
  calc ballSmooth μ f x
      ≤ ∫ t : E, (f x + ⟪g x, μ • t⟫ + L * μ ^ 2 / 2) ∂m :=
        integral_mono_ae (integrable_comp_add_smul_uniformBallMeasure h.continuous μ x)
          (h1.add (integrable_const _)) hae
    _ = f x + L * μ ^ 2 / 2 := by
        rw [integral_add h1 (integrable_const _),
          integral_add (integrable_const _) hin, integral_const, integral_const, probReal_univ,
          one_smul, one_smul, integral_inner_smul_uniformBallMeasure, add_zero]

end BallSmoothing

/-! ### Unit-ball divergence identity and Stokes unbiasedness of the spherical oracle -/

section OracleDef

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Two-point spherical zeroth-order gradient estimator
`(dim E / μ) • ((f (x + μ • s) - f x) • s)` on `s : Metric.sphere (0 : E) 1`. -/
def zerothOrderOracle (μ : ℝ) (f : E → ℝ) (x : E) (s : sphere (0 : E) 1) : E :=
  ((finrank ℝ E : ℝ) / μ) • ((f (x + μ • (s : E)) - f x) • (s : E))

/-- Defining formula for `PaperLib.Optimization.zerothOrderOracle`. -/
theorem zerothOrderOracle_def (μ : ℝ) (f : E → ℝ) (x : E) (s : sphere (0 : E) 1) :
    zerothOrderOracle μ f x s =
      ((finrank ℝ E : ℝ) / μ) • ((f (x + μ • (s : E)) - f x) • (s : E)) := by rfl

/-- The spherical zeroth-order oracle vanishes when the smoothing radius is `0`. -/
@[simp, grind =]
theorem zerothOrderOracle_zero_radius (f : E → ℝ) (x : E) (s : sphere (0 : E) 1) :
    zerothOrderOracle 0 f x s = 0 := by
  simp [zerothOrderOracle_def]

/-- The spherical zeroth-order oracle of a constant function vanishes. -/
@[simp]
theorem zerothOrderOracle_const (μ c : ℝ) (x : E) (s : sphere (0 : E) 1) :
    zerothOrderOracle μ (fun _ ↦ c) x s = 0 := by
  simp [zerothOrderOracle_def]

/-- The spherical zeroth-order oracle of the zero function vanishes. -/
@[simp, grind =]
theorem zerothOrderOracle_zero_fun (μ : ℝ) (x : E) (s : sphere (0 : E) 1) :
    zerothOrderOracle μ 0 x s = 0 := by
  simp [zerothOrderOracle_def]

/-- Adding a constant to the objective leaves the spherical zeroth-order oracle unchanged. -/
@[simp]
theorem zerothOrderOracle_add_const (μ c : ℝ) (f : E → ℝ) (x : E) (s : sphere (0 : E) 1) :
    zerothOrderOracle μ (fun y ↦ f y + c) x s = zerothOrderOracle μ f x s := by
  simp [zerothOrderOracle_def]

/-- The spherical zeroth-order oracle commutes with negation of the objective. -/
theorem zerothOrderOracle_neg (μ : ℝ) (f : E → ℝ) (x : E) (s : sphere (0 : E) 1) :
    zerothOrderOracle μ (-f) x s = -zerothOrderOracle μ f x s := by
  simp only [zerothOrderOracle_def, Pi.neg_apply]
  rw [← smul_neg, ← neg_smul]
  congr 2
  ring

end OracleDef

section StokesUnbiasedness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private def radCutoff (n : ℕ) (r : ℝ) : ℝ :=
  Real.smoothTransition (((n : ℝ) + 3) * (1 - r))

private def radKernel (n : ℕ) (r : ℝ) : ℝ :=
  ((n : ℝ) + 3) * deriv Real.smoothTransition (((n : ℝ) + 3) * (1 - r))

private lemma radCutoff_nonneg (n : ℕ) (r : ℝ) : 0 ≤ radCutoff n r :=
  Real.smoothTransition.nonneg _

private lemma radCutoff_le_one (n : ℕ) (r : ℝ) : radCutoff n r ≤ 1 :=
  Real.smoothTransition.le_one _

private lemma radCutoff_eq_one_of_le (n : ℕ) {r : ℝ} (hr : r ≤ 1 - ((n : ℝ) + 3)⁻¹) :
    radCutoff n r = 1 := by
  have hc : (0 : ℝ) < (n : ℝ) + 3 := by positivity
  have h1 : 1 ≤ ((n : ℝ) + 3) * (1 - r) := by
    calc (1 : ℝ) = ((n : ℝ) + 3) * ((n : ℝ) + 3)⁻¹ := (mul_inv_cancel₀ hc.ne').symm
      _ ≤ ((n : ℝ) + 3) * (1 - r) := mul_le_mul_of_nonneg_left (by linarith) hc.le
  exact Real.smoothTransition.one_of_one_le h1

private lemma radCutoff_eq_zero_of_one_le (n : ℕ) {r : ℝ} (hr : 1 ≤ r) : radCutoff n r = 0 := by
  have hc : (0 : ℝ) ≤ (n : ℝ) + 3 := by positivity
  exact Real.smoothTransition.zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hc (sub_nonpos.2 hr))

private lemma hasDerivAt_radCutoff (n : ℕ) (r : ℝ) :
    HasDerivAt (radCutoff n) (-radKernel n r) r := by
  have hlin : HasDerivAt (fun t : ℝ ↦ ((n : ℝ) + 3) * (1 - t)) (-((n : ℝ) + 3)) r := by
    have h1 := (hasDerivAt_const r (1 : ℝ)).sub (hasDerivAt_id r)
    simpa [sub_eq_add_neg] using h1.const_mul ((n : ℝ) + 3)
  have hcomp : HasDerivAt (fun y : ℝ ↦ Real.smoothTransition (((n : ℝ) + 3) * (1 - y)))
      (deriv Real.smoothTransition (((n : ℝ) + 3) * (1 - r)) * (-((n : ℝ) + 3))) r :=
    hlin.smoothTransition
  have heq : (fun y : ℝ ↦ Real.smoothTransition (((n : ℝ) + 3) * (1 - y))) = radCutoff n := rfl
  rw [heq] at hcomp
  convert hcomp using 1
  simp only [radKernel]
  ring

private lemma radKernel_nonneg (n : ℕ) (r : ℝ) : 0 ≤ radKernel n r :=
  mul_nonneg (by positivity) Real.smoothTransition.monotone.deriv_nonneg

private lemma radKernel_eq_zero_of_lt (n : ℕ) {r : ℝ} (hr : r < 1 - ((n : ℝ) + 3)⁻¹) :
    radKernel n r = 0 := by
  have hc : (0 : ℝ) < (n : ℝ) + 3 := by positivity
  have h1 : 1 < ((n : ℝ) + 3) * (1 - r) := by
    calc (1 : ℝ) = ((n : ℝ) + 3) * ((n : ℝ) + 3)⁻¹ := (mul_inv_cancel₀ hc.ne').symm
      _ < ((n : ℝ) + 3) * (1 - r) := mul_lt_mul_of_pos_left (by linarith) hc
  rw [radKernel, Real.smoothTransition.deriv_of_one_le h1.le, mul_zero]

private lemma radKernel_eq_zero_of_one_lt (n : ℕ) {r : ℝ} (hr : 1 < r) : radKernel n r = 0 := by
  have hc : (0 : ℝ) < (n : ℝ) + 3 := by positivity
  rw [radKernel, Real.smoothTransition.deriv_of_nonpos (mul_neg_of_pos_of_neg hc (sub_neg.2 hr)).le,
    mul_zero]

private lemma inv_add_three_lt_half (n : ℕ) : ((n : ℝ) + 3)⁻¹ < 1 / 2 := by
  rw [inv_eq_one_div]
  exact one_div_lt_one_div_of_lt zero_lt_two (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])

private lemma radKernel_eq_zero_of_le_half (n : ℕ) {r : ℝ} (hr : r ≤ 1 / 2) : radKernel n r = 0 :=
  radKernel_eq_zero_of_lt n (by linarith [inv_add_three_lt_half n])

private lemma continuous_radKernel (n : ℕ) : Continuous (radKernel n) :=
  continuous_const.mul (((Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl).comp
    (continuous_const.mul (continuous_const.sub continuous_id)))

private lemma setIntegral_Ioi_radKernel (n : ℕ) : ∫ r in Ioi (0 : ℝ), radKernel n r = 1 := by
  have hind : (Ioi (0 : ℝ)).indicator (radKernel n) = (Ioc (0 : ℝ) 1).indicator (radKernel n) := by
    ext r
    by_cases h0 : 0 < r
    · by_cases h1 : r ≤ 1
      · simp [h0, h1]
      · simp [h0, h1, radKernel_eq_zero_of_one_lt n (not_le.1 h1)]
    · simp [h0]
  rw [← integral_indicator measurableSet_Ioi, hind, integral_indicator measurableSet_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one]
  have hderiv : ∀ r ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun t ↦ -radCutoff n t) (radKernel n r) r :=
    fun r _ ↦ by
      have hneg := (hasDerivAt_radCutoff n r).neg
      simpa only [Pi.neg_def, neg_neg] using hneg
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((continuous_radKernel n).intervalIntegrable 0 1)]
  have h0 : radCutoff n 0 = 1 := radCutoff_eq_one_of_le n (by linarith [inv_add_three_lt_half n])
  have h1 : radCutoff n 1 = 0 := radCutoff_eq_zero_of_one_le n le_rfl
  rw [h0, h1]
  norm_num

/-- **Unit-ball divergence / Stokes theorem:** for any `C¹` function `h : E → ℝ` with continuous
gradient field `g : E → E` and any direction `v : E`,
`∫ u in ball 0 1, ⟪g u, v⟫ ∂volume = ∫ s : sphere 0 1, ⟪(s : E), v⟫ * h s ∂volume.toSphere`. -/
theorem integral_ball_inner_grad_eq_toSphere {h : E → ℝ} {g : E → E}
    (hh : ∀ u : E, HasFDerivAt h (innerSL ℝ (g u)) u) (hg : Continuous g) (v : E) :
    ∫ u in ball (0 : E) 1, ⟪g u, v⟫ ∂(volume : Measure E) =
      ∫ s : sphere (0 : E) 1, ⟪(s : E), v⟫ * h (s : E) ∂(volume : Measure E).toSphere := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · have hv0 : v = 0 := Subsingleton.elim v 0
    simp [hv0]
  have hcont : Continuous h := continuous_iff_continuousAt.2 fun u ↦ (hh u).continuousAt
  set d := finrank ℝ E
  let ψ : ℕ → E → ℝ := fun n u ↦ radCutoff n ‖u‖ * h u
  let D : ℕ → E → E →L[ℝ] ℝ := fun n u ↦
    radCutoff n ‖u‖ • innerSL ℝ (g u) + (h u * (-radKernel n ‖u‖) * ‖u‖⁻¹) • innerSL ℝ u
  have hψ_cont : ∀ n : ℕ, Continuous (ψ n) := fun n ↦
    ((Real.smoothTransition.contDiff (n := 1)).continuous.comp
      (continuous_const.mul (continuous_const.sub continuous_norm))).mul hcont
  have hψ_comp : ∀ n : ℕ, HasCompactSupport (ψ n) := fun n ↦
    HasCompactSupport.intro (isCompact_closedBall (0 : E) 1) fun u hu ↦ by
      rw [mem_closedBall_zero_iff, not_le] at hu
      simp [ψ, radCutoff_eq_zero_of_one_le n hu.le]
  have hψ_deriv : ∀ (n : ℕ) (u : E), HasFDerivAt (ψ n) (D n u) u := fun n u ↦ by
    rcases eq_or_ne u 0 with rfl | hu
    · have hc0 : radCutoff n 0 = 1 :=
        radCutoff_eq_one_of_le n (by linarith [inv_add_three_lt_half n])
      have hD0 : D n 0 = innerSL ℝ (g 0) := by
        simp [D, hc0]
      rw [hD0]
      refine (hh 0).congr_of_eventuallyEq ?_
      filter_upwards [ball_mem_nhds (0 : E) (by norm_num : (0 : ℝ) < 1 / 2)] with y hy
      rw [mem_ball_zero_iff] at hy
      have hcy : radCutoff n ‖y‖ = 1 :=
        radCutoff_eq_one_of_le n (by linarith [inv_add_three_lt_half n])
      simp [ψ, hcy]
    · have hcut : HasFDerivAt (fun y : E ↦ radCutoff n ‖y‖)
          ((-radKernel n ‖u‖ * ‖u‖⁻¹) • innerSL ℝ u) u := by
        have hcomp := (hasDerivAt_radCutoff n ‖u‖).comp_hasFDerivAt u
          (TauCeti.hasFDerivAt_norm_of_ne hu)
        simpa [smul_smul, Function.comp_def] using hcomp
      have hmul := hcut.mul (hh u)
      refine hmul.congr_fderiv ?_
      ext w
      simp [D]
      ring
  have hzero : ∀ n : ℕ, (∫ u, D n u v ∂(volume : Measure E)) = 0 := fun n ↦
    TauCeti.integral_apply_eq_zero_of_hasFDerivAt_off_countable (s := (∅ : Set E))
      countable_empty (hψ_cont n) (hψ_comp n) (fun u _ ↦ hψ_deriv n u) v
  have hLHS_int : ∀ n : ℕ, Integrable (fun u : E ↦ radCutoff n ‖u‖ * ⟪g u, v⟫) volume :=
    fun n ↦ by
      refine Continuous.integrable_of_hasCompactSupport ?_
        (HasCompactSupport.intro (isCompact_closedBall (0 : E) 1) fun u hu ↦ ?_)
      · exact ((Real.smoothTransition.contDiff (n := 1)).continuous.comp
          (continuous_const.mul (continuous_const.sub continuous_norm))).mul
          (hg.inner continuous_const)
      · rw [mem_closedBall_zero_iff, not_le] at hu
        simp [radCutoff_eq_zero_of_one_le n hu.le]
  have hRHS_int : ∀ n : ℕ,
      Integrable (fun u : E ↦ radKernel n ‖u‖ * h u * ‖u‖⁻¹ * ⟪u, v⟫) volume := fun n ↦ by
    refine Continuous.integrable_of_hasCompactSupport ?_
      (HasCompactSupport.intro (isCompact_closedBall (0 : E) 1) fun u hu ↦ ?_)
    · rw [continuous_iff_continuousAt]
      intro u
      rcases lt_or_ge ‖u‖ (1 / 2) with hu1 | hu1
      · have hev : (fun y : E ↦ radKernel n ‖y‖ * h y * ‖y‖⁻¹ * ⟪y, v⟫) =ᶠ[𝓝 u] fun _ ↦ 0 := by
          filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hu1] with y hy
          simp [radKernel_eq_zero_of_le_half n hy.le]
        exact continuousAt_const.congr hev.symm
      · have hu0 : ‖u‖ ≠ 0 := (by linarith : (0 : ℝ) < ‖u‖).ne'
        exact (((((continuous_radKernel n).comp continuous_norm).continuousAt.mul
          hcont.continuousAt).mul (continuous_norm.continuousAt.inv₀ hu0)).mul
          (continuous_id.inner continuous_const).continuousAt)
    · rw [mem_closedBall_zero_iff, not_le] at hu
      simp [radKernel_eq_zero_of_one_lt n hu]
  have heq_n : ∀ n : ℕ,
      (∫ u, radCutoff n ‖u‖ * ⟪g u, v⟫ ∂(volume : Measure E)) =
        ∫ u, radKernel n ‖u‖ * h u * ‖u‖⁻¹ * ⟪u, v⟫ ∂(volume : Measure E) := fun n ↦ by
    have hz := hzero n
    have hsplit : (fun u : E ↦ D n u v) =
        fun u ↦ radCutoff n ‖u‖ * ⟪g u, v⟫ - radKernel n ‖u‖ * h u * ‖u‖⁻¹ * ⟪u, v⟫ := by
      ext u
      simp [D]
      ring
    rw [hsplit, integral_sub (hLHS_int n) (hRHS_int n)] at hz
    exact sub_eq_zero.1 hz
  have hLHS_lim : Tendsto (fun n : ℕ ↦ ∫ u, radCutoff n ‖u‖ * ⟪g u, v⟫ ∂(volume : Measure E))
      atTop (𝓝 (∫ u in ball (0 : E) 1, ⟪g u, v⟫ ∂(volume : Measure E))) := by
    rw [← integral_indicator measurableSet_ball]
    have hgv_cont : Continuous fun u : E ↦ ⟪g u, v⟫ := hg.inner continuous_const
    obtain ⟨M₁, hM₁⟩ := (isCompact_closedBall (0 : E) 1).exists_bound_of_continuousOn
      hgv_cont.continuousOn
    refine tendsto_integral_of_dominated_convergence
      (fun u ↦ (closedBall (0 : E) 1).indicator (fun _ ↦ M₁) u)
      (fun n ↦ (hLHS_int n).aestronglyMeasurable)
      ((integrableOn_const (hs := measure_closedBall_lt_top.ne)).integrable_indicator
        measurableSet_closedBall)
      (fun n ↦ ae_of_all _ fun u ↦ ?_) (ae_of_all _ fun u ↦ ?_)
    · by_cases hu : u ∈ closedBall (0 : E) 1
      · rw [indicator_of_mem hu, norm_mul, Real.norm_of_nonneg (radCutoff_nonneg n _)]
        calc radCutoff n ‖u‖ * ‖⟪g u, v⟫‖
            ≤ 1 * M₁ := mul_le_mul (radCutoff_le_one n _) (hM₁ u hu) (norm_nonneg _) zero_le_one
          _ = M₁ := one_mul M₁
      · rw [indicator_of_notMem hu]
        rw [mem_closedBall_zero_iff, not_le] at hu
        simp [radCutoff_eq_zero_of_one_le n hu.le]
    · by_cases hu : u ∈ ball (0 : E) 1
      · rw [indicator_of_mem hu]
        rw [mem_ball_zero_iff] at hu
        obtain ⟨N, hN⟩ := exists_nat_one_div_lt (sub_pos.2 hu)
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop N] with n hn
        have hinv : ((n : ℝ) + 3)⁻¹ ≤ 1 - ‖u‖ := by
          have h1 : ((N : ℝ) + 1) ≤ (n : ℝ) + 3 := by
            have : (N : ℝ) ≤ n := Nat.cast_le.2 hn
            linarith
          rw [inv_eq_one_div]
          exact (one_div_le_one_div_of_le (by positivity) h1).trans hN.le
        rw [radCutoff_eq_one_of_le n (by linarith), one_mul]
      · rw [indicator_of_notMem hu]
        rw [mem_ball_zero_iff, not_lt] at hu
        exact tendsto_const_nhds.congr' (Eventually.of_forall fun n ↦ by
          simp [radCutoff_eq_zero_of_one_le n hu])
  let G : sphere (0 : E) 1 → ℝ → ℝ := fun s r ↦ r ^ (d - 1) * h (r • (s : E)) * ⟪(s : E), v⟫
  have hG_cont : Continuous fun p : sphere (0 : E) 1 × ℝ ↦ G p.1 p.2 :=
    ((continuous_pow _).comp continuous_snd).mul
      (hcont.comp (continuous_snd.smul (continuous_subtypeVal.comp continuous_fst))) |>.mul
      ((continuous_subtypeVal.comp continuous_fst).inner continuous_const)
  have hK_comp : IsCompact ((univ : Set (sphere (0 : E) 1)) ×ˢ Icc (1 / 2 : ℝ) 1) :=
    isCompact_univ.prod isCompact_Icc
  obtain ⟨M₂, hM₂⟩ := hK_comp.exists_bound_of_continuousOn hG_cont.continuousOn
  have hM₂_nn : 0 ≤ M₂ := by
    obtain ⟨w, hw⟩ := exists_norm_eq E zero_le_one
    exact (norm_nonneg _).trans
      (hM₂ (⟨w, mem_sphere_zero_iff_norm.2 hw⟩, 1) ⟨mem_univ _, right_mem_Icc.2 (by norm_num)⟩)
  have hRHS_polar : ∀ n : ℕ,
      (∫ u, radKernel n ‖u‖ * h u * ‖u‖⁻¹ * ⟪u, v⟫ ∂(volume : Measure E)) =
        ∫ s : sphere (0 : E) 1,
          (∫ r in Ioi (0 : ℝ), radKernel n r * G s r) ∂(volume : Measure E).toSphere := fun n ↦ by
    rw [TauCeti.integral_eq_integral_toSphere_integral_Ioi _ (hRHS_int n)]
    refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
    refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
    have hn : ‖r • (s : E)‖ = r := by
      rw [norm_smul, norm_eq_of_mem_sphere s, mul_one, Real.norm_of_nonneg hr.le]
    have hin : ⟪r • (s : E), v⟫ = r * ⟪(s : E), v⟫ := real_inner_smul_left _ _ _
    simp only [smul_eq_mul, hn, hin, G, d]
    have hr0 : r ≠ 0 := hr.ne'
    field_simp
  have hker_supp : ∀ {n : ℕ} {r : ℝ}, radKernel n r ≠ 0 → r ∈ Icc (1 / 2 : ℝ) 1 := by
    intro n r hr
    refine ⟨?_, ?_⟩
    · by_contra! hlt
      exact hr (radKernel_eq_zero_of_le_half n hlt.le)
    · by_contra! hgt
      exact hr (radKernel_eq_zero_of_one_lt n hgt)
  have hK_int : ∀ n : ℕ, IntegrableOn (radKernel n) (Ioi (0 : ℝ)) := fun n ↦
    ((continuous_radKernel n).integrable_of_hasCompactSupport
      (HasCompactSupport.intro isCompact_Icc fun r hr ↦ by
        by_contra h0; exact hr (hker_supp h0))).integrableOn
  have hbound : ∀ (n : ℕ) (s : sphere (0 : E) 1) (r : ℝ),
      ‖radKernel n r * G s r‖ ≤ radKernel n r * M₂ := fun n s r ↦ by
    by_cases hr : r ∈ Icc (1 / 2 : ℝ) 1
    · rw [norm_mul, Real.norm_of_nonneg (radKernel_nonneg n r)]
      exact mul_le_mul_of_nonneg_left (hM₂ (s, r) ⟨mem_univ _, hr⟩) (radKernel_nonneg n r)
    · have hk0 : radKernel n r = 0 := by
        by_contra h0; exact hr (hker_supp h0)
      simp [hk0]
  have hKG_int : ∀ (n : ℕ) (s : sphere (0 : E) 1),
      IntegrableOn (fun r ↦ radKernel n r * G s r) (Ioi (0 : ℝ)) := fun n s ↦ by
    refine ((hK_int n).mul_const M₂).mono'
      (((continuous_radKernel n).mul
        (hG_cont.comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable)
      (ae_of_all _ (hbound n s))
  have hRHS_lim : Tendsto
      (fun n : ℕ ↦ ∫ s : sphere (0 : E) 1,
        (∫ r in Ioi (0 : ℝ), radKernel n r * G s r) ∂(volume : Measure E).toSphere)
      atTop (𝓝 (∫ s : sphere (0 : E) 1, ⟪(s : E), v⟫ * h (s : E)
        ∂(volume : Measure E).toSphere)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ M₂) (fun n ↦ ?_)
      (integrable_const M₂) (fun n ↦ ae_of_all _ fun s ↦ ?_) (ae_of_all _ fun s ↦ ?_)
    · have hcont_s : Continuous fun s : sphere (0 : E) 1 ↦
          ∫ r in Ioi (0 : ℝ), radKernel n r * G s r :=
        continuous_of_dominated (bound := fun r ↦ radKernel n r * M₂)
          (fun s ↦ ((continuous_radKernel n).mul
            (hG_cont.comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable)
          (fun s ↦ ae_of_all _ (hbound n s)) ((hK_int n).mul_const M₂)
          (ae_of_all _ fun r ↦ continuous_const.mul
            (hG_cont.comp (continuous_id.prodMk continuous_const)))
      exact hcont_s.aestronglyMeasurable
    · calc ‖∫ r in Ioi (0 : ℝ), radKernel n r * G s r‖
          ≤ ∫ r in Ioi (0 : ℝ), ‖radKernel n r * G s r‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ r in Ioi (0 : ℝ), radKernel n r * M₂ :=
            integral_mono (hKG_int n s).norm ((hK_int n).mul_const M₂) (hbound n s)
        _ = M₂ := by rw [integral_mul_const, setIntegral_Ioi_radKernel, one_mul]
    · have hG1 : G s 1 = ⟪(s : E), v⟫ * h (s : E) := by simp [G, mul_comm]
      rw [← hG1, Metric.tendsto_atTop]
      intro ε hε
      have hGcont_r : ContinuousAt (fun r : ℝ ↦ G s r) 1 :=
        (hG_cont.comp (continuous_const.prodMk continuous_id)).continuousAt
      obtain ⟨δ, hδ, hδ_bound⟩ := Metric.continuousAt_iff.1 hGcont_r (ε / 2) (half_pos hε)
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
      refine ⟨N, fun n hn ↦ ?_⟩
      have hsub : (∫ r in Ioi (0 : ℝ), radKernel n r * G s r) - G s 1 =
          ∫ r in Ioi (0 : ℝ), radKernel n r * (G s r - G s 1) := by
        have hconst : ∫ r in Ioi (0 : ℝ), radKernel n r * G s 1 = G s 1 := by
          rw [integral_mul_const, setIntegral_Ioi_radKernel, one_mul]
        calc (∫ r in Ioi (0 : ℝ), radKernel n r * G s r) - G s 1
            = (∫ r in Ioi (0 : ℝ), radKernel n r * G s r) -
                ∫ r in Ioi (0 : ℝ), radKernel n r * G s 1 := by rw [hconst]
          _ = ∫ r in Ioi (0 : ℝ), (radKernel n r * G s r - radKernel n r * G s 1) :=
              (integral_sub (hKG_int n s) ((hK_int n).mul_const (G s 1))).symm
          _ = ∫ r in Ioi (0 : ℝ), radKernel n r * (G s r - G s 1) := by
              refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_; ring
      have hpt : ∀ r : ℝ, ‖radKernel n r * (G s r - G s 1)‖ ≤ radKernel n r * (ε / 2) := fun r ↦ by
        by_cases hkr : radKernel n r = 0
        · simp [hkr]
        · have hsupp := hker_supp hkr
          have hlow : 1 - ((n : ℝ) + 3)⁻¹ ≤ r := by
            by_contra! hlt
            exact hkr (radKernel_eq_zero_of_lt n hlt)
          have hinv : ((n : ℝ) + 3)⁻¹ < δ := by
            have hle : ((N : ℝ) + 1) ≤ (n : ℝ) + 3 := by
              have : (N : ℝ) ≤ n := Nat.cast_le.2 hn
              linarith
            rw [inv_eq_one_div]
            exact (one_div_le_one_div_of_le (by positivity) hle).trans_lt hN
          have hdist : dist r 1 < δ := by
            rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.2 hsupp.2)]
            linarith
          have hGdiff : ‖G s r - G s 1‖ ≤ ε / 2 := (hδ_bound hdist).le
          rw [norm_mul, Real.norm_of_nonneg (radKernel_nonneg n r)]
          exact mul_le_mul_of_nonneg_left hGdiff (radKernel_nonneg n r)
      have hdiff_int : IntegrableOn (fun r ↦ radKernel n r * (G s r - G s 1)) (Ioi (0 : ℝ)) := by
        have hsub_int := (hKG_int n s).sub ((hK_int n).mul_const (G s 1))
        refine hsub_int.congr (ae_of_all _ fun r ↦ ?_)
        change radKernel n r * G s r - radKernel n r * G s 1 = radKernel n r * (G s r - G s 1)
        ring
      have hdist_le : dist (∫ r in Ioi (0 : ℝ), radKernel n r * G s r) (G s 1) ≤ ε / 2 := by
        rw [Real.dist_eq, ← Real.norm_eq_abs, hsub]
        calc ‖∫ r in Ioi (0 : ℝ), radKernel n r * (G s r - G s 1)‖
            ≤ ∫ r in Ioi (0 : ℝ), ‖radKernel n r * (G s r - G s 1)‖ :=
              norm_integral_le_integral_norm _
          _ ≤ ∫ r in Ioi (0 : ℝ), radKernel n r * (ε / 2) :=
              integral_mono hdiff_int.norm ((hK_int n).mul_const _) hpt
          _ = ε / 2 := by rw [integral_mul_const, setIntegral_Ioi_radKernel, one_mul]
      linarith
  exact tendsto_nhds_unique (hLHS_lim.congr' (Eventually.of_forall fun n ↦ by
    rw [heq_n n, hRHS_polar n])) hRHS_lim

/-- **Spherical Stokes unbiasedness identity:** in positive dimension and for `0 < μ`, the
spherical zeroth-order estimator `zerothOrderOracle μ f x` has expectation `ballSmoothGrad μ g x`
under `TauCeti.Probability.uniformSphereMeasure E`. -/
theorem integral_zerothOrderOracle_eq_ballSmoothGrad [Nontrivial E] {L μ : ℝ} {f : E → ℝ}
    {g : E → E} (h : HasLipschitzGrad L f g) (hμ : 0 < μ) (x : E) :
    ∫ s : sphere (0 : E) 1, zerothOrderOracle μ f x s
        ∂TauCeti.Probability.uniformSphereMeasure E =
      ballSmoothGrad μ g x := by
  set d := finrank ℝ E
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.2 finrank_pos
  refine ext_inner_right ℝ fun v ↦ ?_
  have hcont_o : Continuous (zerothOrderOracle μ f x) := by
    refine continuous_const.smul ((Continuous.sub ?_ continuous_const).smul continuous_subtypeVal)
    exact h.continuous.comp (continuous_const.add (continuous_const.smul continuous_subtypeVal))
  have hint_o : Integrable (zerothOrderOracle μ f x) (TauCeti.Probability.uniformSphereMeasure E) :=
    hcont_o.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hLHS_inner : ⟪∫ s : sphere (0 : E) 1, zerothOrderOracle μ f x s
        ∂TauCeti.Probability.uniformSphereMeasure E, v⟫ =
      ∫ s : sphere (0 : E) 1, ⟪zerothOrderOracle μ f x s, v⟫
        ∂TauCeti.Probability.uniformSphereMeasure E := by
    rw [real_inner_comm, ← integral_inner hint_o]
    exact integral_congr_ae (ae_of_all _ fun s ↦ real_inner_comm _ _)
  rw [hLHS_inner]
  have hLHS_exp : ∫ s : sphere (0 : E) 1, ⟪zerothOrderOracle μ f x s, v⟫
        ∂TauCeti.Probability.uniformSphereMeasure E =
      ((d : ℝ) / μ) * ∫ s : sphere (0 : E) 1, ⟪(s : E), v⟫ * f (x + μ • (s : E))
        ∂TauCeti.Probability.uniformSphereMeasure E := by
    have hmean0 : ∫ s : sphere (0 : E) 1, ⟪(s : E), v⟫ * f x
          ∂TauCeti.Probability.uniformSphereMeasure E = 0 := by
      have hint_s : Integrable (fun s : sphere (0 : E) 1 ↦ (s : E))
          (TauCeti.Probability.uniformSphereMeasure E) :=
        continuous_subtypeVal.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hcomm : (fun s : sphere (0 : E) 1 ↦ ⟪(s : E), v⟫) =
          fun s : sphere (0 : E) 1 ↦ ⟪v, (s : E)⟫ :=
        funext fun s ↦ real_inner_comm _ _
      rw [integral_mul_const, hcomm, integral_inner hint_s,
        TauCeti.Probability.integral_coe_uniformSphereMeasure, inner_zero_right, zero_mul]
    have h1 : Integrable (fun s : sphere (0 : E) 1 ↦ ⟪(s : E), v⟫ * f (x + μ • (s : E)))
        (TauCeti.Probability.uniformSphereMeasure E) :=
      ((continuous_subtypeVal.inner continuous_const).mul
        (h.continuous.comp (continuous_const.add (continuous_const.smul continuous_subtypeVal))))
        |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have h2 : Integrable (fun s : sphere (0 : E) 1 ↦ ⟪(s : E), v⟫ * f x)
        (TauCeti.Probability.uniformSphereMeasure E) :=
      ((continuous_subtypeVal.inner continuous_const).mul_const _)
        |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hfun : (fun s : sphere (0 : E) 1 ↦ ⟪zerothOrderOracle μ f x s, v⟫) =
        fun s : sphere (0 : E) 1 ↦ ((d : ℝ) / μ) *
          (⟪(s : E), v⟫ * f (x + μ • (s : E)) - ⟪(s : E), v⟫ * f x) := by
      ext s
      simp only [zerothOrderOracle_def, real_inner_smul_left]
      ring
    rw [hfun, integral_const_mul, integral_sub h1 h2, hmean0, sub_zero]
  have htoSphere : ∫ s : sphere (0 : E) 1, ⟪(s : E), v⟫ * f (x + μ • (s : E))
        ∂TauCeti.Probability.uniformSphereMeasure E =
      ((volume : Measure E).toSphere.real univ)⁻¹ *
        ∫ s : sphere (0 : E) 1, ⟪(s : E), v⟫ * f (x + μ • (s : E))
          ∂(volume : Measure E).toSphere := by
    rw [TauCeti.Probability.uniformSphereMeasure_def, integral_smul_measure, smul_eq_mul,
      ENNReal.toReal_inv, measureReal_def]
  have hstokes : ∫ s : sphere (0 : E) 1, ⟪(s : E), v⟫ * f (x + μ • (s : E))
        ∂(volume : Measure E).toSphere =
      μ * ∫ u in ball (0 : E) 1, ⟪g (x + μ • u), v⟫ ∂(volume : Measure E) := by
    have hh : ∀ u : E, HasFDerivAt (fun w : E ↦ f (x + μ • w))
        (innerSL ℝ (μ • g (x + μ • u))) u := fun u ↦ by
      have haff : HasFDerivAt (fun w : E ↦ x + μ • w) (μ • ContinuousLinearMap.id ℝ E) u :=
        ((hasFDerivAt_id u).const_smul μ).const_add x
      have hcomp := (h.hasFDerivAt (x + μ • u)).comp u haff
      refine hcomp.congr_fderiv ?_
      ext w
      simp
    have hg : Continuous (fun u : E ↦ μ • g (x + μ • u)) :=
      continuous_const.smul (h.continuous_grad.comp (by fun_prop))
    have hdiv := integral_ball_inner_grad_eq_toSphere hh hg v
    rw [← hdiv]
    have hpull : (fun u : E ↦ ⟪μ • g (x + μ • u), v⟫) = fun u ↦ μ * ⟪g (x + μ • u), v⟫ :=
      funext fun u ↦ real_inner_smul_left _ _ _
    rw [hpull, integral_const_mul]
  have hvol_rel : (volume : Measure E).toSphere.real univ =
      (d : ℝ) * (volume : Measure E).real (ball (0 : E) 1) :=
    Measure.toSphere_real_apply_univ (volume : Measure E)
  have hball : ∫ u in ball (0 : E) 1, ⟪g (x + μ • u), v⟫ ∂(volume : Measure E) =
      (volume : Measure E).real (ball (0 : E) 1) * ⟪ballSmoothGrad μ g x, v⟫ := by
    have hg_int : Integrable (fun t : E ↦ g (x + μ • t))
        (TauCeti.Probability.uniformBallMeasure (0 : E) 1) :=
      integrable_comp_add_smul_uniformBallMeasure h.continuous_grad μ x
    have hcond : ∫ t : E, ⟪g (x + μ • t), v⟫ ∂(TauCeti.Probability.uniformBallMeasure (0 : E) 1) =
        ((volume : Measure E).real (ball (0 : E) 1))⁻¹ *
          ∫ u in ball (0 : E) 1, ⟪g (x + μ • u), v⟫ ∂(volume : Measure E) := by
      rw [TauCeti.Probability.uniformBallMeasure_of_ne_zero one_ne_zero, ProbabilityTheory.cond,
        integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv, measureReal_def]
    have hcomm : ⟪ballSmoothGrad μ g x, v⟫ =
        ∫ t : E, ⟪g (x + μ • t), v⟫ ∂(TauCeti.Probability.uniformBallMeasure (0 : E) 1) := by
      rw [ballSmoothGrad_def, real_inner_comm, ← integral_inner hg_int]
      exact integral_congr_ae (ae_of_all _ fun t ↦ real_inner_comm _ _)
    rw [hcomm, hcond]
    have hvol_pos : (volume : Measure E).real (ball (0 : E) 1) ≠ 0 :=
      (ENNReal.toReal_pos (measure_ball_pos volume (0 : E) zero_lt_one).ne'
        measure_ball_lt_top.ne).ne'
    field_simp
  rw [hLHS_exp, htoSphere, hstokes, hvol_rel, hball]
  have hvol_ne : (volume : Measure E).real (ball (0 : E) 1) ≠ 0 :=
    (ENNReal.toReal_pos (measure_ball_pos volume (0 : E) zero_lt_one).ne'
      measure_ball_lt_top.ne).ne'
  have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
  have hμ_ne : μ ≠ 0 := hμ.ne'
  field_simp

end StokesUnbiasedness

/-! ### Closed-form quadratic evaluation witnesses -/

section Witnesses

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Exact closed-form evaluation of `ballSmooth μ` on `x ↦ ‖x‖ ^ 2 / 2`:
`ballSmooth μ (fun y ↦ ‖y‖ ^ 2 / 2) x = ‖x‖ ^ 2 / 2 + d * μ ^ 2 / (2 * (d + 2))`. -/
theorem ballSmooth_half_norm_sq {μ : ℝ} (x : E) :
    ballSmooth μ (fun y : E ↦ ‖y‖ ^ 2 / 2) x =
      ‖x‖ ^ 2 / 2 + (finrank ℝ E : ℝ) * μ ^ 2 / (2 * ((finrank ℝ E : ℝ) + 2)) := by
  let m := TauCeti.Probability.uniformBallMeasure (0 : E) 1
  have : IsProbabilityMeasure m :=
    TauCeti.Probability.isProbabilityMeasure_uniformBallMeasure zero_le_one
  have hexp : ∀ t : E, ‖x + μ • t‖ ^ 2 / 2 =
      ‖x‖ ^ 2 / 2 + ⟪x, μ • t⟫ + (μ ^ 2 / 2) * ‖t‖ ^ 2 := fun t ↦ by
    rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have hin : Integrable (fun t : E ↦ ⟪x, μ • t⟫) m :=
    integrable_inner_smul_uniformBallMeasure x μ
  have hsq : Integrable (fun t : E ↦ (μ ^ 2 / 2) * ‖t‖ ^ 2) m := by
    have hcont : Continuous fun t : E ↦ (μ ^ 2 / 2) * ‖t‖ ^ 2 := by fun_prop
    simpa only [zero_add, one_smul] using
      integrable_comp_add_smul_uniformBallMeasure hcont 1 (0 : E)
  have hnorm_sq : ∫ t : E, ‖t‖ ^ 2 ∂m = (finrank ℝ E : ℝ) / ((finrank ℝ E : ℝ) + 2) := by
    simpa only [sub_zero, one_pow, mul_one] using
      TauCeti.Probability.integral_norm_sub_sq_uniformBallMeasure (0 : E)
        (zero_le_one : (0 : ℝ) ≤ 1)
  have h1 : Integrable (fun t : E ↦ ‖x‖ ^ 2 / 2 + ⟪x, μ • t⟫) m :=
    (integrable_const (‖x‖ ^ 2 / 2)).add hin
  rw [ballSmooth_def]
  simp_rw [hexp]
  change ∫ t : E, (‖x‖ ^ 2 / 2 + ⟪x, μ • t⟫ + (μ ^ 2 / 2) * ‖t‖ ^ 2) ∂m = _
  rw [integral_add h1 hsq, integral_add (integrable_const (‖x‖ ^ 2 / 2)) hin,
    integral_const_mul, hnorm_sq, integral_const, probReal_univ, one_smul,
    integral_inner_smul_uniformBallMeasure, add_zero]
  have hpos : (finrank ℝ E : ℝ) + 2 ≠ 0 := by positivity
  field_simp

/-- The smoothed gradient field of `id` is invariant under ball smoothing:
`ballSmoothGrad μ id x = x`. -/
theorem ballSmoothGrad_id (μ : ℝ) (x : E) : ballSmoothGrad μ id x = x := by
  let m := TauCeti.Probability.uniformBallMeasure (0 : E) 1
  have : IsProbabilityMeasure m :=
    TauCeti.Probability.isProbabilityMeasure_uniformBallMeasure zero_le_one
  have hid : Integrable (fun t : E ↦ t) m := by
    simpa only [zero_add, one_smul, id_eq] using
      integrable_comp_add_smul_uniformBallMeasure (continuous_id : Continuous (id : E → E)) 1 0
  have hsmul : Integrable (fun t : E ↦ μ • t) m := hid.smul μ
  rw [ballSmoothGrad_def]
  simp_rw [id_eq]
  change ∫ t : E, (x + μ • t) ∂m = x
  rw [integral_add (integrable_const x) hsmul, integral_smul,
    TauCeti.Probability.integral_id_uniformBallMeasure (0 : E) zero_le_one, smul_zero,
    integral_const, probReal_univ, one_smul, add_zero]

end Witnesses

end PaperLib.Optimization

end
