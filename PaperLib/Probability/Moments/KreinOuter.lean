module

public import PaperLib.Analysis.Complex.HalfPlaneHardy.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Order.Filter.AtTopBot.Group
import Mathlib.Tactic.Linarith
import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On.AbsolutelyContinuous
import TauCeti.Analysis.Contour.Curve.Rectangle
import TauCeti.Analysis.Contour.StarConvex
import TauCeti.Analysis.Contour.Winding.Number.Rectangle

/-!
# Upper-Half-Plane Outer Functions for Krein Weights

This module constructs the canonical upper-half-plane Hardy outer function associated with a
positive log-integrable weight `w : ℝ → ℝ` satisfying Krein's condition
`∫ t : ℝ, |Real.log (w t)| / (1 + t ^ 2) < ∞` together with sub-exponential decay
`w t ≤ min 1 (Real.exp (-Real.sqrt |t|))`, and proves holomorphicity, the Poisson kernel
representation, uniform sub-exponential decay, conjugate symmetry on the imaginary axis, and
horizontal contour moment and Cauchy integral identities.

## Main declarations

* `ProbabilityTheory.halfPlaneOuterExponent`, `ProbabilityTheory.halfPlaneOuterExponent_def`,
  `ProbabilityTheory.halfPlaneOuterExponent_apply`, `ProbabilityTheory.halfPlaneOuter`,
  `ProbabilityTheory.halfPlaneOuter_def`, `ProbabilityTheory.halfPlaneOuter_apply`,
  `ProbabilityTheory.halfPlaneOuter_ne_zero`, `ProbabilityTheory.norm_halfPlaneOuter`:
  the Schwarz-type upper-half-plane outer exponent and outer function on `ℂ`.
* `ProbabilityTheory.differentiableOn_halfPlaneOuterExponent`,
  `ProbabilityTheory.differentiableOn_halfPlaneOuter`,
  `ProbabilityTheory.integrable_poissonKernelRight_mul_log`,
  `ProbabilityTheory.halfPlaneOuterExponent_re_eq_integral_poissonKernelRight`:
  holomorphicity on `{z : ℂ | 0 < z.im}` and Poisson kernel representation of the real part.
* `ProbabilityTheory.norm_halfPlaneOuter_le_exp_neg_sqrt`,
  `ProbabilityTheory.exists_decay_halfPlaneOuter`:
  uniform sub-exponential decay in `|x| + y` across the upper half-plane.
* `ProbabilityTheory.halfPlaneOuter_neg_conj`,
  `ProbabilityTheory.halfPlaneOuter_pure_imag_pos`:
  conjugate symmetry and positivity on the imaginary axis for even weights.
* `ProbabilityTheory.integrable_abs_pow_mul_exp_neg_sqrt`,
  `ProbabilityTheory.integrable_pow_mul_halfPlaneOuter`,
  `ProbabilityTheory.integrable_halfPlaneOuter_div_add_I_mul`,
  `ProbabilityTheory.integral_pow_mul_halfPlaneOuter_eq_zero`,
  `ProbabilityTheory.integral_halfPlaneOuter_div_sub_I`,
  `ProbabilityTheory.integral_halfPlaneOuter_div_add_I_eq_zero`,
  `ProbabilityTheory.integral_halfPlaneOuter_div_sq_add_one`:
  sub-exponential integrability, vanishing horizontal moments, and Cauchy integral identities.

## References

* Martin Minchev, *On a moment determinacy conjecture of Bertoin and Yor*, arXiv:2607.00132
  (2026) (source licensed under CC BY 4.0).
-/

public section

open Complex Filter MeasureTheory Set
open scoped Topology

namespace ProbabilityTheory

section Definitions

/-- The Schwarz-Krein outer exponent on the upper half-plane associated with a weight
`w : ℝ → ℝ`, defined by
`(π * i)⁻¹ * ∫ t : ℝ, ((1 + t * z) / (t - z)) * (log (w t) / (1 + t ^ 2))`. -/
noncomputable def halfPlaneOuterExponent (w : ℝ → ℝ) (z : ℂ) : ℂ :=
  (Real.pi * Complex.I)⁻¹ *
    ∫ t : ℝ, ((1 + (t : ℂ) * z) / ((t : ℂ) - z)) *
      ((Real.log (w t) / (1 + t ^ 2) : ℝ) : ℂ)

/-- Definitional formula for `halfPlaneOuterExponent w`. -/
theorem halfPlaneOuterExponent_def (w : ℝ → ℝ) :
    halfPlaneOuterExponent w = fun z : ℂ ↦
      (Real.pi * Complex.I)⁻¹ *
        ∫ t : ℝ, ((1 + (t : ℂ) * z) / ((t : ℂ) - z)) *
          ((Real.log (w t) / (1 + t ^ 2) : ℝ) : ℂ) := by
  ext z; rw [halfPlaneOuterExponent]

/-- Pointwise evaluation formula for `halfPlaneOuterExponent w z`. -/
theorem halfPlaneOuterExponent_apply (w : ℝ → ℝ) (z : ℂ) :
    halfPlaneOuterExponent w z =
      (Real.pi * Complex.I)⁻¹ *
        ∫ t : ℝ, ((1 + (t : ℂ) * z) / ((t : ℂ) - z)) *
          ((Real.log (w t) / (1 + t ^ 2) : ℝ) : ℂ) := by
  rw [halfPlaneOuterExponent]

/-- The upper-half-plane outer function associated with `w : ℝ → ℝ`, given by
`Complex.exp (halfPlaneOuterExponent w z)`. -/
noncomputable def halfPlaneOuter (w : ℝ → ℝ) (z : ℂ) : ℂ :=
  Complex.exp (halfPlaneOuterExponent w z)

/-- Definitional formula for `halfPlaneOuter w`. -/
theorem halfPlaneOuter_def (w : ℝ → ℝ) :
    halfPlaneOuter w = fun z : ℂ ↦ Complex.exp (halfPlaneOuterExponent w z) := by
  ext z; rw [halfPlaneOuter]

/-- Pointwise evaluation formula for `halfPlaneOuter w z`. -/
theorem halfPlaneOuter_apply (w : ℝ → ℝ) (z : ℂ) :
    halfPlaneOuter w z = Complex.exp (halfPlaneOuterExponent w z) := by
  rw [halfPlaneOuter]

/-- `halfPlaneOuter w z` never vanishes on `ℂ`. -/
@[simp]
theorem halfPlaneOuter_ne_zero (w : ℝ → ℝ) (z : ℂ) : halfPlaneOuter w z ≠ 0 := by
  rw [halfPlaneOuter_apply]; exact Complex.exp_ne_zero _

/-- The modulus of `halfPlaneOuter w z` equals `Real.exp (halfPlaneOuterExponent w z).re`. -/
theorem norm_halfPlaneOuter (w : ℝ → ℝ) (z : ℂ) :
    ‖halfPlaneOuter w z‖ = Real.exp (halfPlaneOuterExponent w z).re := by
  rw [halfPlaneOuter_apply, Complex.norm_exp]

end Definitions

section AnalyticAndPoisson

private lemma upperHalf_sub_ne_zero (t : ℝ) {z : ℂ} (hz : 0 < z.im) : (t : ℂ) - z ≠ 0 :=
  fun h ↦ by have := congrArg Complex.im h; simp at this; linarith

private lemma kreinKernel_split (t : ℝ) {z : ℂ} (hz : (t : ℂ) - z ≠ 0) :
    (1 + (t : ℂ) * z) / ((t : ℂ) - z) = z + (1 + z ^ 2) / ((t : ℂ) - z) := by
  field_simp [hz]; ring

private lemma norm_kreinKernel_le (t : ℝ) {z : ℂ} (hz : 0 < z.im) :
    ‖(1 + (t : ℂ) * z) / ((t : ℂ) - z)‖ ≤ ‖z‖ + (1 + ‖z‖ ^ 2) / z.im := by
  rw [kreinKernel_split t (upperHalf_sub_ne_zero t hz)]
  refine (norm_add_le _ _).trans (add_le_add_right ?_ _)
  rw [norm_div]
  have hnum : ‖1 + z ^ 2‖ ≤ 1 + ‖z‖ ^ 2 :=
    (norm_add_le _ _).trans (add_le_add (by simp) (norm_pow_le z 2))
  have hden : z.im ≤ ‖(t : ℂ) - z‖ := by
    simpa [abs_of_pos hz] using Complex.abs_im_le_norm ((t : ℂ) - z)
  exact div_le_div₀ (by positivity) hnum hz hden

private lemma integrable_kreinIntegrand {w : ℝ → ℝ}
    (hw_log : Integrable (fun t : ℝ ↦ Real.log (w t) / (1 + t ^ 2)) volume)
    {z : ℂ} (hz : 0 < z.im) :
    Integrable (fun t : ℝ ↦ ((1 + (t : ℂ) * z) / ((t : ℂ) - z)) *
      ((Real.log (w t) / (1 + t ^ 2) : ℝ) : ℂ)) volume := by
  have hcont : Continuous (fun t : ℝ ↦ (1 + (t : ℂ) * z) / ((t : ℂ) - z)) :=
    Continuous.div (by fun_prop) (by fun_prop) (fun t ↦ upperHalf_sub_ne_zero t hz)
  refine (hw_log.norm.const_mul (‖z‖ + (1 + ‖z‖ ^ 2) / z.im)).mono'
    (hcont.aestronglyMeasurable.mul
      (Complex.continuous_ofReal.comp_aestronglyMeasurable hw_log.aestronglyMeasurable))
    (Filter.Eventually.of_forall fun t ↦ ?_)
  rw [norm_mul, Complex.norm_real]
  exact mul_le_mul_of_nonneg_right (norm_kreinKernel_le t hz) (norm_nonneg _)

/-- For any weight `w` with `t ↦ log (w t) / (1 + t ^ 2)` integrable on `ℝ`, the outer
exponent `halfPlaneOuterExponent w` is holomorphic on `{z : ℂ | 0 < z.im}`. -/
theorem differentiableOn_halfPlaneOuterExponent {w : ℝ → ℝ}
    (hw_log : Integrable (fun t : ℝ ↦ Real.log (w t) / (1 + t ^ 2)) volume) :
    DifferentiableOn ℂ (halfPlaneOuterExponent w) {z : ℂ | 0 < z.im} := by
  intro z₀ hz₀
  set y₀ : ℝ := z₀.im / 2
  have hy₀ : 0 < y₀ := half_pos hz₀
  set R : ℝ := ‖z₀‖ + y₀
  set C : ℝ := 2 + (1 + 2 * R ^ 2) / y₀ ^ 2
  let F : ℂ → ℝ → ℂ := fun z t ↦
    ((1 + (t : ℂ) * z) / ((t : ℂ) - z)) * ((Real.log (w t) / (1 + t ^ 2) : ℝ) : ℂ)
  let F' : ℂ → ℝ → ℂ := fun z t ↦
    (((1 + t ^ 2 : ℝ) : ℂ) / ((t : ℂ) - z) ^ 2) * ((Real.log (w t) / (1 + t ^ 2) : ℝ) : ℂ)
  have hball_im : ∀ z ∈ Metric.ball z₀ y₀, y₀ < z.im := fun z hz ↦ by
    have him := (Complex.abs_im_le_norm (z - z₀)).trans_lt
      (by simpa only [dist_eq_norm] using Metric.mem_ball.mp hz)
    rw [Complex.sub_im] at him
    linarith [(abs_lt.mp him).1, show z₀.im - y₀ = y₀ from by dsimp [y₀]; ring]
  have hF_meas : ∀ᶠ z in 𝓝 z₀, AEStronglyMeasurable (F z) volume := by
    filter_upwards [Metric.ball_mem_nhds z₀ hy₀] with z hz
    exact (integrable_kreinIntegrand hw_log (hy₀.trans (hball_im z hz))).aestronglyMeasurable
  have hF'_meas : AEStronglyMeasurable (F' z₀) volume :=
    ((Continuous.div (by fun_prop) (by fun_prop)
      (fun t ↦ pow_ne_zero 2 (upperHalf_sub_ne_zero t hz₀))).aestronglyMeasurable).mul
      (Complex.continuous_ofReal.comp_aestronglyMeasurable hw_log.aestronglyMeasurable)
  have hbound : ∀ᵐ t ∂volume, ∀ z ∈ Metric.ball z₀ y₀,
      ‖F' z t‖ ≤ C * ‖Real.log (w t) / (1 + t ^ 2)‖ := by
    refine Filter.Eventually.of_forall fun t z hz ↦ ?_
    have hzim : y₀ < z.im := hball_im z hz
    have hznorm : ‖z‖ ≤ R := by
      have := norm_le_norm_add_norm_sub' z z₀
      have hdist : ‖z - z₀‖ < y₀ := by simpa only [dist_eq_norm] using Metric.mem_ball.mp hz
      linarith
    have hzre_sq : z.re ^ 2 ≤ R ^ 2 := by
      rw [← sq_abs z.re]
      exact pow_le_pow_left₀ (abs_nonneg _) ((Complex.abs_re_le_norm z).trans hznorm) 2
    have hnsq : (t - z.re) ^ 2 + y₀ ^ 2 ≤ ‖(t : ℂ) - z‖ ^ 2 := by
      rw [Complex.sq_norm, show Complex.normSq ((t : ℂ) - z) = (t - z.re) ^ 2 + z.im ^ 2 from by
        simp [Complex.normSq_apply]; ring]
      nlinarith [hy₀, hzim]
    have hC2_nn : 0 ≤ C - 2 := by
      rw [show C - 2 = (1 + 2 * R ^ 2) / y₀ ^ 2 by dsimp [C]; ring]
      positivity
    have hC2_eq : 1 + 2 * R ^ 2 = (C - 2) * y₀ ^ 2 := by
      dsimp [C]; field_simp [hy₀.ne']; ring
    have h1 : 1 + t ^ 2 ≤ 2 * (t - z.re) ^ 2 + (1 + 2 * R ^ 2) := by
      nlinarith [sq_nonneg (t - 2 * z.re), hzre_sq]
    have h2 : 2 * (t - z.re) ^ 2 + (1 + 2 * R ^ 2) ≤ C * ((t - z.re) ^ 2 + y₀ ^ 2) := by
      rw [hC2_eq]; nlinarith [sq_nonneg (t - z.re), hC2_nn]
    have hnum_le : 1 + t ^ 2 ≤ C * ‖(t : ℂ) - z‖ ^ 2 :=
      h1.trans (h2.trans (mul_le_mul_of_nonneg_left hnsq (by dsimp [C]; positivity)))
    have hratio : ‖((1 + t ^ 2 : ℝ) : ℂ) / ((t : ℂ) - z) ^ 2‖ ≤ C := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (by positivity), norm_pow]
      exact (div_le_iff₀ (by nlinarith [hy₀, hnsq])).2 hnum_le
    dsimp only [F']; rw [norm_mul, Complex.norm_real]
    exact mul_le_mul_of_nonneg_right hratio (norm_nonneg _)
  have hderiv : ∀ᵐ t ∂volume, ∀ z ∈ Metric.ball z₀ y₀,
      HasDerivAt (fun w ↦ F w t) (F' z t) z := by
    refine Filter.Eventually.of_forall fun t z hz ↦ ?_
    have h1 : HasDerivAt (fun x : ℂ ↦ 1 + (t : ℂ) * x) (t : ℂ) z := by
      simpa using ((hasDerivAt_id z).const_mul (t : ℂ)).const_add 1
    have h2 : HasDerivAt (fun x : ℂ ↦ (t : ℂ) - x) (-1) z := by
      simpa using (hasDerivAt_id z).const_sub (t : ℂ)
    refine ((h1.div h2 (upperHalf_sub_ne_zero t (hy₀.trans (hball_im z hz)))).mul_const
      ((Real.log (w t) / (1 + t ^ 2) : ℝ) : ℂ)).congr_deriv ?_
    dsimp [F']; push_cast; ring
  have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z₀ hy₀)
    hF_meas (integrable_kreinIntegrand hw_log hz₀) hF'_meas hbound
    (hw_log.norm.const_mul C) hderiv
  exact ((hmain.2.const_mul (Real.pi * Complex.I)⁻¹).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun z ↦
      (halfPlaneOuterExponent_apply w z).symm)).differentiableAt.differentiableWithinAt

/-- For any weight `w` with `t ↦ log (w t) / (1 + t ^ 2)` integrable on `ℝ`, the outer function
`halfPlaneOuter w` is holomorphic on `{z : ℂ | 0 < z.im}`. -/
theorem differentiableOn_halfPlaneOuter {w : ℝ → ℝ}
    (hw_log : Integrable (fun t : ℝ ↦ Real.log (w t) / (1 + t ^ 2)) volume) :
    DifferentiableOn ℂ (halfPlaneOuter w) {z : ℂ | 0 < z.im} := fun z hz ↦ by
  rw [halfPlaneOuter_def]
  exact ((differentiableOn_halfPlaneOuterExponent hw_log z hz).differentiableAt
    ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds hz)).cexp.differentiableWithinAt

private lemma re_kreinIntegrand_eq_poissonKernelRight (w : ℝ → ℝ) (t x : ℝ)
    {y : ℝ} (hy : 0 < y) :
    ((Real.pi * Complex.I)⁻¹ * (((1 + (t : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I)) /
      ((t : ℂ) - ((x : ℂ) + (y : ℂ) * Complex.I))) *
        ((Real.log (w t) / (1 + t ^ 2) : ℝ) : ℂ))).re =
      Real.poissonKernelRight y (t - x) * Real.log (w t) := by
  let z : ℂ := (x : ℂ) + (y : ℂ) * Complex.I
  have hnsq : Complex.normSq ((t : ℂ) - z) = y ^ 2 + (t - x) ^ 2 := by
    simp [z, Complex.normSq_apply]; ring
  have hinv_u : ((t : ℂ) - z)⁻¹ =
      (((t - x : ℝ) : ℂ) + (y : ℂ) * Complex.I) *
        (((y ^ 2 + (t - x) ^ 2 : ℝ)⁻¹ : ℝ) : ℂ) := by
    rw [Complex.inv_def, hnsq]; congr 2; apply Complex.ext <;> simp [z]
  have hinv_piI : (Real.pi * Complex.I)⁻¹ = (((-Real.pi⁻¹ : ℝ) : ℂ)) * Complex.I := by
    rw [mul_inv, Complex.inv_I, ← Complex.ofReal_inv]; push_cast; ring
  rw [show (x : ℂ) + (y : ℂ) * Complex.I = z from rfl, div_eq_mul_inv, hinv_u, hinv_piI,
    Real.poissonKernelRight_apply]
  set P : ℂ := (1 + (t : ℂ) * z) * (((t - x : ℝ) : ℂ) + (y : ℂ) * Complex.I)
  have him : P.im = y * (1 + t ^ 2) := by simp [P, z]; ring
  have hassoc : (((-Real.pi⁻¹ : ℝ) : ℂ) * Complex.I) *
      ((P * (((y ^ 2 + (t - x) ^ 2 : ℝ)⁻¹ : ℝ) : ℂ)) *
        ((Real.log (w t) / (1 + t ^ 2) : ℝ) : ℂ)) =
      (((-Real.pi⁻¹ : ℝ) : ℂ) * Complex.I) * ((P.re + P.im * Complex.I) *
        ((((y ^ 2 + (t - x) ^ 2 : ℝ)⁻¹ * (Real.log (w t) / (1 + t ^ 2)) : ℝ) : ℂ))) := by
    rw [Complex.re_add_im]; push_cast; ring
  rw [← mul_assoc (1 + (t : ℂ) * z)]
  rw [show (1 + (t : ℂ) * z) * (((t - x : ℝ) : ℂ) + (y : ℂ) * Complex.I) = P from rfl]
  rw [hassoc, him]
  simp only [mul_re, mul_im, add_re, add_im, ofReal_re, ofReal_im, I_re, I_im, mul_zero,
    sub_zero, mul_one, zero_mul, add_zero, zero_add]
  have hden : y ^ 2 + (t - x) ^ 2 ≠ 0 := by positivity
  have ht2 : (1 + t ^ 2 : ℝ) ≠ 0 := by positivity
  field_simp [Real.pi_ne_zero, hden, ht2]; ring

/-- Integrability of the Poisson-kernel-weighted logarithm `t ↦ poissonKernelRight y (t - x) *
log (w t)` for `y > 0` whenever `t ↦ log (w t) / (1 + t ^ 2)` is integrable. -/
theorem integrable_poissonKernelRight_mul_log {w : ℝ → ℝ}
    (hw_log : Integrable (fun t : ℝ ↦ Real.log (w t) / (1 + t ^ 2)) volume)
    {x y : ℝ} (hy : 0 < y) :
    Integrable (fun t : ℝ ↦ Real.poissonKernelRight y (t - x) * Real.log (w t)) volume := by
  let z : ℂ := (x : ℂ) + (y : ℂ) * Complex.I
  have hz_im : 0 < z.im := by simp [z, hy]
  have hint := (integrable_kreinIntegrand hw_log hz_im).const_mul (Real.pi * Complex.I)⁻¹
  exact (Complex.reCLM.integrable_comp hint).congr
    (Filter.Eventually.of_forall fun t ↦ re_kreinIntegrand_eq_poissonKernelRight w t x hy)

/-- Poisson kernel representation for the real part of `halfPlaneOuterExponent w (x + y * I)`
when `y > 0`. -/
theorem halfPlaneOuterExponent_re_eq_integral_poissonKernelRight {w : ℝ → ℝ}
    (hw_log : Integrable (fun t : ℝ ↦ Real.log (w t) / (1 + t ^ 2)) volume)
    {x y : ℝ} (hy : 0 < y) :
    (halfPlaneOuterExponent w (x + y * Complex.I)).re =
      ∫ t : ℝ, Real.poissonKernelRight y (t - x) * Real.log (w t) := by
  let z : ℂ := (x : ℂ) + (y : ℂ) * Complex.I
  have hz_im : 0 < z.im := by simp [z, hy]
  have hint := (integrable_kreinIntegrand hw_log hz_im).const_mul (Real.pi * Complex.I)⁻¹
  rw [halfPlaneOuterExponent_apply, ← integral_const_mul]
  change Complex.reCLM (∫ t : ℝ, _) = _
  rw [← Complex.reCLM.integral_comp_comm hint]
  exact integral_congr_ae
    (Filter.Eventually.of_forall fun t ↦ re_kreinIntegrand_eq_poissonKernelRight w t x hy)

private lemma abs_ge_of_mem_decayInterval {x y t : ℝ} (hy : 0 < y)
    (ht : t ∈ (if 0 ≤ x then Set.Icc (x + y / 2) (x + y) else Set.Icc (x - y) (x - y / 2))) :
    (|x| + y) / 2 ≤ |t| ∧ (t - x) ^ 2 ≤ y ^ 2 := by
  by_cases hx : 0 ≤ x
  · simp only [hx, ↓reduceIte, Set.mem_Icc] at ht
    rw [abs_of_nonneg hx, abs_of_nonneg (by linarith)]
    exact ⟨by linarith, by nlinarith [ht.1, ht.2, hy]⟩
  · simp only [hx, ↓reduceIte, Set.mem_Icc] at ht
    rw [abs_of_neg (lt_of_not_ge hx), abs_of_nonpos (by linarith)]
    exact ⟨by linarith, by nlinarith [ht.1, ht.2, hy]⟩

/-- Explicit uniform sub-exponential decay estimate for `halfPlaneOuter w (x + y * I)` across
the open upper half-plane `{z : ℂ | 0 < z.im}` with exponent constant `(4 * √2 * π)⁻¹`. -/
theorem norm_halfPlaneOuter_le_exp_neg_sqrt {w : ℝ → ℝ}
    (hw_pos : ∀ t, 0 < w t)
    (hw_le : ∀ t, w t ≤ min 1 (Real.exp (-Real.sqrt |t|)))
    (hw_log : Integrable (fun t : ℝ ↦ Real.log (w t) / (1 + t ^ 2)) volume)
    {x y : ℝ} (hy : 0 < y) :
    ‖halfPlaneOuter w (x + y * Complex.I)‖ ≤
      Real.exp (-((4 * Real.sqrt 2 * Real.pi)⁻¹) * Real.sqrt (|x| + y)) := by
  rw [norm_halfPlaneOuter, halfPlaneOuterExponent_re_eq_integral_poissonKernelRight hw_log hy]
  refine Real.exp_le_exp.mpr ?_
  let f : ℝ → ℝ := fun t ↦ Real.poissonKernelRight y (t - x) * Real.log (w t)
  have hf_int : Integrable f volume := integrable_poissonKernelRight_mul_log hw_log hy
  have hf_nonpos : ∀ t, f t ≤ 0 := fun t ↦ mul_nonpos_of_nonneg_of_nonpos
    (Real.poissonKernelRight_nonneg hy.le _)
    (Real.log_nonpos (hw_pos t).le ((hw_le t).trans (min_le_left _ _)))
  let S : Set ℝ :=
    if 0 ≤ x then Set.Icc (x + y / 2) (x + y) else Set.Icc (x - y) (x - y / 2)
  have hS_meas : MeasurableSet S := by
    by_cases hx : 0 ≤ x <;> simp [S, hx, measurableSet_Icc]
  have hsplit := (integral_add_compl hS_meas hf_int).symm
  have hcompl : ∫ t in Sᶜ, f t ≤ 0 := setIntegral_nonpos hS_meas.compl (fun t _ ↦ hf_nonpos t)
  have hS_le : ∫ t in S, f t ≤ -((4 * Real.sqrt 2 * Real.pi)⁻¹ * Real.sqrt (|x| + y)) := by
    let M : ℝ := (2 * Real.pi * y)⁻¹ * (Real.sqrt (|x| + y) / Real.sqrt 2)
    have hpt : ∀ t ∈ S, f t ≤ -M := fun t ht ↦ by
      obtain ⟨habs, hsq⟩ := abs_ge_of_mem_decayInterval hy ht
      have hker : (2 * Real.pi * y)⁻¹ ≤ Real.poissonKernelRight y (t - x) := by
        rw [Real.poissonKernelRight_apply, ← one_div,
          div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [Real.pi_pos, hsq]
      have hsqrt : Real.sqrt (|x| + y) / Real.sqrt 2 ≤ Real.sqrt |t| := by
        rw [← Real.sqrt_div (by positivity)]; exact Real.sqrt_le_sqrt habs
      have hM_le : M ≤ Real.poissonKernelRight y (t - x) * Real.sqrt |t| :=
        mul_le_mul hker hsqrt (by positivity) (Real.poissonKernelRight_nonneg hy.le _)
      have hlog : Real.log (w t) ≤ -Real.sqrt |t| :=
        (Real.log_le_log (hw_pos t) ((hw_le t).trans (min_le_right _ _))).trans_eq
          (Real.log_exp _)
      have h1 := mul_le_mul_of_nonneg_left hlog (Real.poissonKernelRight_nonneg hy.le (t - x))
      linarith
    have hconst_int : IntegrableOn (fun _ : ℝ ↦ -M) S volume :=
      integrableOn_const (by by_cases hx : 0 ≤ x <;> simp [S, hx])
    have hint_le := setIntegral_mono_on hf_int.integrableOn hconst_int hS_meas hpt
    have hvol : volume.real S = y / 2 := by
      dsimp [S]
      split_ifs
      · rw [Real.volume_real_Icc, max_eq_left (by linarith)]; ring
      · rw [Real.volume_real_Icc, max_eq_left (by linarith)]; ring
    rw [setIntegral_const, hvol, smul_eq_mul] at hint_le
    refine hint_le.trans_eq ?_
    have hsq2 : Real.sqrt 2 ≠ 0 := by positivity
    dsimp [M]; field_simp [Real.pi_ne_zero, hy.ne', hsq2]; norm_num
  linarith

/-- Existential rapid decay bound for `halfPlaneOuter w (x + y * I)` across `0 < y`. -/
theorem exists_decay_halfPlaneOuter {w : ℝ → ℝ}
    (hw_pos : ∀ t, 0 < w t)
    (hw_le : ∀ t, w t ≤ min 1 (Real.exp (-Real.sqrt |t|)))
    (hw_log : Integrable (fun t : ℝ ↦ Real.log (w t) / (1 + t ^ 2)) volume) :
    ∃ c : ℝ, 0 < c ∧ ∀ (x y : ℝ), 0 < y →
      ‖halfPlaneOuter w (x + y * Complex.I)‖ ≤ Real.exp (-c * Real.sqrt (|x| + y)) :=
  ⟨(4 * Real.sqrt 2 * Real.pi)⁻¹, by positivity,
    fun x y hy ↦ norm_halfPlaneOuter_le_exp_neg_sqrt hw_pos hw_le hw_log hy⟩

private lemma halfPlaneOuterExponent_neg_conj {w : ℝ → ℝ} (hw_even : ∀ t, w (-t) = w t)
    (z : ℂ) :
    halfPlaneOuterExponent w (-starRingEnd ℂ z) =
      starRingEnd ℂ (halfPlaneOuterExponent w z) := by
  rw [halfPlaneOuterExponent_apply, halfPlaneOuterExponent_apply]
  let f : ℝ → ℂ := fun t ↦ ((1 + (t : ℂ) * (-starRingEnd ℂ z)) /
      ((t : ℂ) - (-starRingEnd ℂ z))) * ((Real.log (w t) / (1 + t ^ 2) : ℝ) : ℂ)
  let g : ℝ → ℂ := fun t ↦ ((1 + (t : ℂ) * z) / ((t : ℂ) - z)) *
    ((Real.log (w t) / (1 + t ^ 2) : ℝ) : ℂ)
  have hneg : ∫ t : ℝ, f t = ∫ t : ℝ, f ((-1 : ℝ) * t) := by
    have hcomp := Measure.integral_comp_mul_left f (-1 : ℝ)
    simpa only [inv_neg, inv_one, abs_neg, abs_one, one_smul] using hcomp.symm
  have hcov : ∫ t : ℝ, f t = -∫ t : ℝ, starRingEnd ℂ (g t) := by
    rw [hneg, ← integral_neg]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
    dsimp [f, g]
    rw [show (-1 : ℝ) * t = -t by ring, hw_even t]
    push_cast
    simp only [map_div₀, map_add, map_one, map_mul, map_pow, Complex.conj_ofReal, map_sub, neg_sq]
    rw [show -(t : ℂ) - -(starRingEnd ℂ) z = -((t : ℂ) - (starRingEnd ℂ) z) by ring, div_neg]
    ring
  change (Real.pi * Complex.I)⁻¹ * ∫ t : ℝ, f t =
    starRingEnd ℂ ((Real.pi * Complex.I)⁻¹ * ∫ t : ℝ, g t)
  rw [hcov, integral_conj, mul_neg, map_mul, map_inv₀, map_mul, Complex.conj_ofReal,
    Complex.conj_I]
  ring

/-- For an even weight `w`, the outer function satisfies `halfPlaneOuter w (-star z) =
star (halfPlaneOuter w z)` across `ℂ`. -/
theorem halfPlaneOuter_neg_conj {w : ℝ → ℝ} (hw_even : ∀ t, w (-t) = w t) (z : ℂ) :
    halfPlaneOuter w (-star z) = star (halfPlaneOuter w z) := by
  rw [halfPlaneOuter_apply, halfPlaneOuter_apply, ← starRingEnd_apply, ← starRingEnd_apply,
    ← Complex.exp_conj, halfPlaneOuterExponent_neg_conj hw_even z]

/-- For an even weight `w`, the outer function is strictly positive and real-valued on the
imaginary axis `y * I` (`y : ℝ`). -/
theorem halfPlaneOuter_pure_imag_pos {w : ℝ → ℝ} (hw_even : ∀ t, w (-t) = w t) (y : ℝ) :
    0 < (halfPlaneOuter w (y * Complex.I)).re ∧
      (halfPlaneOuter w (y * Complex.I)).im = 0 := by
  have hconj : starRingEnd ℂ (halfPlaneOuterExponent w (y * Complex.I)) =
      halfPlaneOuterExponent w (y * Complex.I) := by
    have hz : -starRingEnd ℂ ((y : ℂ) * Complex.I) = (y : ℂ) * Complex.I := by
      simp [map_mul, Complex.conj_ofReal, Complex.conj_I]
    rw [← halfPlaneOuterExponent_neg_conj hw_even, hz]
  have him0 : (halfPlaneOuterExponent w (y * Complex.I)).im = 0 :=
    Complex.conj_eq_iff_im.mp hconj
  have hsplit : halfPlaneOuterExponent w (y * Complex.I) =
      ((halfPlaneOuterExponent w (y * Complex.I)).re : ℂ) := by
    apply Complex.ext <;> simp [him0]
  have hexp : halfPlaneOuter w (y * Complex.I) =
      (Real.exp (halfPlaneOuterExponent w (y * Complex.I)).re : ℂ) := by
    conv_lhs => rw [halfPlaneOuter_apply, hsplit, ← Complex.ofReal_exp]
  rw [hexp]
  exact ⟨by rw [Complex.ofReal_re]; exact Real.exp_pos _, Complex.ofReal_im _⟩

end AnalyticAndPoisson

section ContourIdentities

private lemma pow_mul_exp_neg_sqrt_le {c x : ℝ} (hc : 0 < c) (hx : 0 ≤ x) (m : ℕ) :
    x ^ m * Real.exp (-c * Real.sqrt x) ≤ ((2 * m).factorial : ℝ) / c ^ (2 * m) := by
  have hpow := Real.pow_div_factorial_le_exp (c * Real.sqrt x) (by positivity) (2 * m)
  have hsqrt : (c * Real.sqrt x) ^ (2 * m) = c ^ (2 * m) * x ^ m := by
    rw [mul_pow]; congr 1
    calc (Real.sqrt x) ^ (2 * m) = ((Real.sqrt x) ^ 2) ^ m := by rw [← pow_mul]
      _ = x ^ m := by rw [Real.sq_sqrt hx]
  rw [hsqrt, div_le_iff₀ (by positivity)] at hpow
  rw [show -c * Real.sqrt x = -(c * Real.sqrt x) by ring, Real.exp_neg, ← div_eq_mul_inv,
    div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
  calc x ^ m * c ^ (2 * m) = c ^ (2 * m) * x ^ m := mul_comm _ _
    _ ≤ Real.exp (c * Real.sqrt x) * ((2 * m).factorial : ℝ) := hpow
    _ = ((2 * m).factorial : ℝ) * Real.exp (c * Real.sqrt x) := mul_comm _ _

/-- For any `c > 0` and `n : ℕ`, the sub-exponential function
`t ↦ |t| ^ n * Real.exp (-c * Real.sqrt |t|)` is integrable on `ℝ`. -/
theorem integrable_abs_pow_mul_exp_neg_sqrt {c : ℝ} (hc : 0 < c) (n : ℕ) :
    Integrable (fun t : ℝ ↦ |t| ^ n * Real.exp (-c * Real.sqrt |t|)) volume := by
  let M : ℝ := ((2 * (n + 2)).factorial : ℝ) / c ^ (2 * (n + 2))
  let C : ℝ := max 2 (2 * M)
  refine (integrable_inv_one_add_sq.const_mul C).mono'
    ((Continuous.mul (continuous_abs.pow n) (by fun_prop)).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun t ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity), ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  have hexp := pow_mul_exp_neg_sqrt_le hc (abs_nonneg t) (n + 2)
  by_cases ht : |t| ≤ 1
  · have h1 : |t| ^ n ≤ 1 := pow_le_one₀ (abs_nonneg t) ht
    have h2 : Real.exp (-c * Real.sqrt |t|) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [Real.sqrt_nonneg |t|])
    have h3 : 1 + t ^ 2 ≤ 2 := by rw [← sq_abs t]; nlinarith [abs_nonneg t]
    exact ((mul_le_mul (mul_le_mul h1 h2 (by positivity) zero_le_one) h3
      (by positivity) (by positivity)).trans_eq (by norm_num)).trans (le_max_left _ _)
  · have ht1 : 1 ≤ |t| := le_of_not_ge ht
    have h3 : 1 + t ^ 2 ≤ 2 * |t| ^ 2 := by rw [← sq_abs t]; nlinarith
    calc |t| ^ n * Real.exp (-c * Real.sqrt |t|) * (1 + t ^ 2)
        ≤ |t| ^ n * Real.exp (-c * Real.sqrt |t|) * (2 * |t| ^ 2) := by gcongr
      _ = 2 * (|t| ^ (n + 2) * Real.exp (-c * Real.sqrt |t|)) := by ring
      _ ≤ 2 * M := by gcongr
      _ ≤ C := le_max_right _ _

private lemma tendsto_pow_mul_exp_neg_sqrt_atTop {c : ℝ} (hc : 0 < c) (n : ℕ) :
    Tendsto (fun R : ℝ ↦ R ^ n * Real.exp (-c * Real.sqrt R)) atTop (𝓝 0) := by
  let M : ℝ := ((2 * (n + 1)).factorial : ℝ) / c ^ (2 * (n + 1))
  have hbound : ∀ᶠ R : ℝ in atTop, ‖R ^ n * Real.exp (-c * Real.sqrt R)‖ ≤ M * R⁻¹ := by
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with R hR
    have hRpos : 0 < R := by linarith
    rw [Real.norm_of_nonneg (by positivity)]
    have hexp := pow_mul_exp_neg_sqrt_le hc hRpos.le (n + 1)
    calc R ^ n * Real.exp (-c * Real.sqrt R)
        = (R ^ (n + 1) * Real.exp (-c * Real.sqrt R)) * R⁻¹ := by
            rw [pow_succ]; field_simp [hRpos.ne']
      _ ≤ M * R⁻¹ := mul_le_mul_of_nonneg_right hexp (by positivity)
  exact squeeze_zero_norm' hbound
    (by simpa using tendsto_inv_atTop_zero.const_mul M)

/-- Integrability of `t ↦ (t : ℂ) ^ n * halfPlaneOuter w (t + y * I)` along every horizontal line
`y > 0`. -/
theorem integrable_pow_mul_halfPlaneOuter {w : ℝ → ℝ}
    (hw_pos : ∀ t, 0 < w t)
    (hw_le : ∀ t, w t ≤ min 1 (Real.exp (-Real.sqrt |t|)))
    (hw_log : Integrable (fun t : ℝ ↦ Real.log (w t) / (1 + t ^ 2)) volume)
    (n : ℕ) {y : ℝ} (hy : 0 < y) :
    Integrable (fun t : ℝ ↦ (t : ℂ) ^ n * halfPlaneOuter w (t + y * Complex.I)) volume := by
  let c : ℝ := (4 * Real.sqrt 2 * Real.pi)⁻¹
  have hc : 0 < c := by positivity
  have hcont : Continuous (fun t : ℝ ↦ (t : ℂ) ^ n * halfPlaneOuter w (t + y * Complex.I)) :=
    (by fun_prop : Continuous fun t : ℝ ↦ (t : ℂ) ^ n).mul
      ((differentiableOn_halfPlaneOuter hw_log).continuousOn.comp_continuous (by fun_prop)
        fun t ↦ by simpa using hy)
  refine (integrable_abs_pow_mul_exp_neg_sqrt hc n).mono' hcont.aestronglyMeasurable
    (Filter.Eventually.of_forall fun t ↦ ?_)
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  have hdec := norm_halfPlaneOuter_le_exp_neg_sqrt hw_pos hw_le hw_log (x := t) hy
  have hexp : Real.exp (-c * Real.sqrt (|t| + y)) ≤ Real.exp (-c * Real.sqrt |t|) :=
    Real.exp_le_exp.mpr (by nlinarith [hc, Real.sqrt_le_sqrt (by linarith : |t| ≤ |t| + y)])
  exact mul_le_mul_of_nonneg_left (hdec.trans hexp) (by positivity)

private lemma rectangular_contour_outer_edges_tendsto_zero
    {F : ℂ → ℂ} {c : ℝ} (hc : 0 < c) {k : ℕ} {C y : ℝ} (hy : 0 < y)
    (hF_bound : ∀ᶠ R : ℝ in atTop, ∀ (x s : ℝ), y ≤ s → s ≤ R →
      ((s = R ∧ |x| ≤ R) ∨ (|x| = R)) →
        ‖F (x + s * Complex.I)‖ ≤ C * R ^ k * Real.exp (-c * Real.sqrt R)) :
    Tendsto (fun R : ℝ ↦
      -(∫ x : ℝ in (-R)..R, F (x + R * Complex.I)) +
        Complex.I • (∫ s : ℝ in y..R, F (R + s * Complex.I)) -
        Complex.I • (∫ s : ℝ in y..R, F (-R + s * Complex.I))) atTop (𝓝 0) := by
  have htop : Tendsto (fun R : ℝ ↦ ∫ x : ℝ in (-R)..R, F (x + R * Complex.I)) atTop (𝓝 0) := by
    have hnorm : ∀ᶠ R : ℝ in atTop,
        ‖∫ x : ℝ in (-R)..R, F (x + R * Complex.I)‖ ≤
          2 * C * R ^ (k + 1) * Real.exp (-c * Real.sqrt R) := by
      filter_upwards [hF_bound, Filter.eventually_ge_atTop (max y 1)] with R hbd hR
      have hyR : y ≤ R := (le_max_left _ _).trans hR
      have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := -R) (b := R)
        (C := C * R ^ k * Real.exp (-c * Real.sqrt R)) (f := fun x : ℝ ↦ F (x + R * Complex.I))
        fun x hx ↦ by
          rw [Set.uIoc_of_le (by linarith)] at hx
          exact hbd x R hyR le_rfl (Or.inl ⟨rfl, abs_le.mpr ⟨hx.1.le, hx.2⟩⟩)
      refine h.trans_eq ?_
      rw [abs_of_nonneg (by linarith : 0 ≤ R - -R)]; ring
    exact squeeze_zero_norm' hnorm (by
      simpa [mul_assoc] using (tendsto_pow_mul_exp_neg_sqrt_atTop hc (k + 1)).const_mul (2 * C))
  have hedge (sgn : ℝ) (hsgn : |sgn| = 1) :
      Tendsto (fun R : ℝ ↦ ∫ s : ℝ in y..R, F ((sgn * R : ℝ) + s * Complex.I)) atTop (𝓝 0) := by
    have hnorm : ∀ᶠ R : ℝ in atTop,
        ‖∫ s : ℝ in y..R, F ((sgn * R : ℝ) + s * Complex.I)‖ ≤
          |C| * R ^ (k + 1) * Real.exp (-c * Real.sqrt R) := by
      filter_upwards [hF_bound, Filter.eventually_ge_atTop (max y 1)] with R hbd hR
      have hyR : y ≤ R := (le_max_left _ _).trans hR
      have hR0 : 0 ≤ R := by linarith
      have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := y) (b := R)
        (C := C * R ^ k * Real.exp (-c * Real.sqrt R))
        (f := fun s : ℝ ↦ F ((sgn * R : ℝ) + s * Complex.I)) fun s hs ↦ by
          rw [Set.uIoc_of_le hyR] at hs
          exact hbd (sgn * R) s hs.1.le hs.2 (Or.inr (by simp [abs_mul, hsgn, abs_of_nonneg hR0]))
      refine h.trans ?_
      rw [abs_of_nonneg (sub_nonneg.mpr hyR)]
      have hC_nn : 0 ≤ C * R ^ k * Real.exp (-c * Real.sqrt R) := (norm_nonneg _).trans
        (hbd (sgn * R) R hyR le_rfl (Or.inr (by simp [abs_mul, hsgn, abs_of_nonneg hR0])))
      calc C * R ^ k * Real.exp (-c * Real.sqrt R) * (R - y)
          ≤ C * R ^ k * Real.exp (-c * Real.sqrt R) * R :=
            mul_le_mul_of_nonneg_left (by linarith) hC_nn
        _ ≤ |C| * R ^ k * Real.exp (-c * Real.sqrt R) * R := by gcongr; exact le_abs_self C
        _ = |C| * R ^ (k + 1) * Real.exp (-c * Real.sqrt R) := by ring
    exact squeeze_zero_norm' hnorm
      (by simpa [mul_assoc] using (tendsto_pow_mul_exp_neg_sqrt_atTop hc (k + 1)).const_mul |C|)
  have hright := (hedge 1 (by simp)).const_smul Complex.I
  have hleft := (hedge (-1) (by simp)).const_smul Complex.I
  simp only [one_mul, neg_mul, ofReal_neg, smul_zero] at hright hleft
  simpa using (htop.neg.add hright).sub hleft

private lemma integral_eq_zero_of_upperHalf_decay
    (F : ℂ → ℂ) {c : ℝ} (hc : 0 < c) {k : ℕ} {C y : ℝ} (hy : 0 < y)
    (hF_diff : DifferentiableOn ℂ F {z : ℂ | 0 < z.im})
    (hF_int : Integrable (fun t : ℝ ↦ F (t + y * Complex.I)) volume)
    (hF_bound : ∀ᶠ R : ℝ in atTop, ∀ (x s : ℝ), y ≤ s → s ≤ R →
      ((s = R ∧ |x| ≤ R) ∨ (|x| = R)) →
        ‖F (x + s * Complex.I)‖ ≤ C * R ^ k * Real.exp (-c * Real.sqrt R)) :
    ∫ t : ℝ, F (t + y * Complex.I) = 0 := by
  let Ω : Set ℂ := {z : ℂ | 0 < z.im}
  have hΩ_open : IsOpen Ω := isOpen_lt continuous_const Complex.continuous_im
  have hΩ_star : StarConvex ℝ Complex.I Ω := (convex_halfSpace_im_gt 0).starConvex (by simp)
  have hzero : ∀ᶠ R : ℝ in atTop,
      (∫ x : ℝ in (-R)..R, F (x + y * Complex.I)) +
        (-(∫ x : ℝ in (-R)..R, F (x + R * Complex.I)) +
          Complex.I • (∫ s : ℝ in y..R, F (R + s * Complex.I)) -
          Complex.I • (∫ s : ℝ in y..R, F (-R + s * Complex.I))) = 0 := by
    filter_upwards [Filter.eventually_gt_atTop (max y 1)] with R hR
    have hyR : y < R := (le_max_left _ _).trans_lt hR
    let z₀ : ℂ := ((-R : ℝ) : ℂ) + (y : ℂ) * Complex.I
    let w₀ : ℂ := (R : ℂ) + (R : ℂ) * Complex.I
    have hz₀_re : z₀.re = -R := by simp [z₀]
    have hz₀_im : z₀.im = y := by simp [z₀]
    have hw₀_re : w₀.re = R := by simp [w₀]
    have hw₀_im : w₀.im = R := by simp [w₀]
    have hrect_sub : Complex.Rectangle z₀ w₀ ⊆ Ω := fun p hp ↦ by
      rw [Complex.Rectangle, Complex.mem_reProdIm, hz₀_im, hw₀_im, Set.uIcc_of_le hyR.le] at hp
      exact lt_of_lt_of_le hy hp.2.1
    have hcauchy := TauCeti.Contour.cauchyTheorem_starConvex hΩ_star hΩ_open hF_diff
      (Complex.isPiecewiseC1On_rectBoundary z₀ w₀).absolutelyContinuousOnInterval
      (fun t _ ↦ hrect_sub (Complex.rectBoundary_mem_rectangle t))
      (by rw [Complex.rectBoundary_zero, Complex.rectBoundary_four])
    have hcont_fr : ContinuousOn F (frontier (Complex.Rectangle z₀ w₀)) :=
      hF_diff.continuousOn.mono
        ((Complex.isClosed_rectangle z₀ w₀).frontier_subset.trans hrect_sub)
    rw [Complex.integral_rectBoundary hcont_fr, hz₀_re, hw₀_re, hz₀_im, hw₀_im] at hcauchy
    simp only [Complex.ofReal_neg, smul_eq_mul] at hcauchy ⊢
    rw [← hcauchy]; ring
  have hlim_bot :=
    intervalIntegral_tendsto_integral hF_int Filter.tendsto_neg_atTop_atBot tendsto_id
  have hlim_sum := hlim_bot.add (rectangular_contour_outer_edges_tendsto_zero hc hy hF_bound)
  rw [add_zero] at hlim_sum
  exact tendsto_nhds_unique_of_eventuallyEq hlim_sum tendsto_const_nhds hzero

private lemma halfPlaneOuter_decay_on_rect {w : ℝ → ℝ}
    (hw_pos : ∀ t, 0 < w t)
    (hw_le : ∀ t, w t ≤ min 1 (Real.exp (-Real.sqrt |t|)))
    (hw_log : Integrable (fun t : ℝ ↦ Real.log (w t) / (1 + t ^ 2)) volume)
    {y R x s : ℝ} (hy : 0 < y) (hs1 : y ≤ s) (hedge : (s = R ∧ |x| ≤ R) ∨ (|x| = R)) :
    ‖halfPlaneOuter w (x + s * Complex.I)‖ ≤
      Real.exp (-((4 * Real.sqrt 2 * Real.pi)⁻¹) * Real.sqrt R) := by
  have hdec := norm_halfPlaneOuter_le_exp_neg_sqrt hw_pos hw_le hw_log (x := x)
    (lt_of_lt_of_le hy hs1)
  have hR_le : R ≤ |x| + s := by rcases hedge with ⟨rfl, _⟩ | hx <;> linarith [abs_nonneg x]
  have hc_nn : 0 ≤ (4 * Real.sqrt 2 * Real.pi)⁻¹ := by positivity
  exact hdec.trans (Real.exp_le_exp.mpr (by nlinarith [Real.sqrt_le_sqrt hR_le]))

private lemma integral_add_I_pow_mul_halfPlaneOuter_eq_zero {w : ℝ → ℝ}
    (hw_pos : ∀ t, 0 < w t)
    (hw_le : ∀ t, w t ≤ min 1 (Real.exp (-Real.sqrt |t|)))
    (hw_log : Integrable (fun t : ℝ ↦ Real.log (w t) / (1 + t ^ 2)) volume)
    (n : ℕ) {y : ℝ} (hy : 0 < y)
    (hint : Integrable (fun t : ℝ ↦ ((t : ℂ) + y * Complex.I) ^ n *
      halfPlaneOuter w (t + y * Complex.I)) volume) :
    ∫ t : ℝ, ((t : ℂ) + y * Complex.I) ^ n * halfPlaneOuter w (t + y * Complex.I) = 0 := by
  let c : ℝ := (4 * Real.sqrt 2 * Real.pi)⁻¹
  refine integral_eq_zero_of_upperHalf_decay (fun z ↦ z ^ n * halfPlaneOuter w z)
    (by positivity : 0 < c) (k := n) (C := (2 : ℝ) ^ n) hy
    ((differentiableOn_id.pow n).mul (differentiableOn_halfPlaneOuter hw_log)) hint ?_
  filter_upwards [Filter.eventually_ge_atTop (max y 1)] with R hR x s hs1 hs2 hedge
  have hR0 : 0 ≤ R := le_trans zero_le_one ((le_max_right y 1).trans hR)
  have hdec := halfPlaneOuter_decay_on_rect hw_pos hw_le hw_log hy hs1 hedge
  have hx_le : |x| ≤ R := by
    rcases hedge with ⟨_, hx⟩ | hx
    · exact hx
    · exact hx.le
  have hnorm_z : ‖(x : ℂ) + (s : ℂ) * Complex.I‖ ≤ 2 * R := by
    refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_real, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
      Real.norm_eq_abs, Real.norm_of_nonneg (by linarith : 0 ≤ s)]
    linarith
  rw [norm_mul, norm_pow]
  calc ‖(x : ℂ) + (s : ℂ) * Complex.I‖ ^ n * ‖halfPlaneOuter w (x + s * Complex.I)‖
      ≤ (2 * R) ^ n * Real.exp (-c * Real.sqrt R) :=
        mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hnorm_z n) hdec
          (norm_nonneg _) (by positivity)
    _ = (2 : ℝ) ^ n * R ^ n * Real.exp (-c * Real.sqrt R) := by rw [mul_pow]

/-- Every horizontal slice `t ↦ halfPlaneOuter w (t + y * I)` (`y > 0`) has vanishing
polynomial moments of all orders `n : ℕ`. -/
theorem integral_pow_mul_halfPlaneOuter_eq_zero {w : ℝ → ℝ}
    (hw_pos : ∀ t, 0 < w t)
    (hw_le : ∀ t, w t ≤ min 1 (Real.exp (-Real.sqrt |t|)))
    (hw_log : Integrable (fun t : ℝ ↦ Real.log (w t) / (1 + t ^ 2)) volume)
    (n : ℕ) {y : ℝ} (hy : 0 < y) :
    ∫ t : ℝ, (t : ℂ) ^ n * halfPlaneOuter w (t + y * Complex.I) = 0 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hdecomp : (fun t : ℝ ↦ ((t : ℂ) + y * Complex.I) ^ n *
        halfPlaneOuter w (t + y * Complex.I)) =
        fun t : ℝ ↦ (t : ℂ) ^ n * halfPlaneOuter w (t + y * Complex.I) +
          ∑ k ∈ Finset.range n, ((n.choose k : ℂ) * (y * Complex.I) ^ (n - k)) *
            ((t : ℂ) ^ k * halfPlaneOuter w (t + y * Complex.I)) := by
      funext t
      rw [add_pow, Finset.sum_range_succ, Nat.choose_self, Nat.sub_self, pow_zero]
      simp only [Nat.cast_one, mul_one, add_comm, add_mul, Finset.sum_mul]
      congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_; ring
    have hsum_int : Integrable (fun t : ℝ ↦ ∑ k ∈ Finset.range n,
        ((n.choose k : ℂ) * (y * Complex.I) ^ (n - k)) *
          ((t : ℂ) ^ k * halfPlaneOuter w (t + y * Complex.I))) volume :=
      integrable_finsetSum _ fun k _ ↦
        (integrable_pow_mul_halfPlaneOuter hw_pos hw_le hw_log k hy).const_mul _
    have hint : Integrable (fun t : ℝ ↦ ((t : ℂ) + y * Complex.I) ^ n *
        halfPlaneOuter w (t + y * Complex.I)) volume := by
      rw [hdecomp]
      exact (integrable_pow_mul_halfPlaneOuter hw_pos hw_le hw_log n hy).add hsum_int
    have hzero := integral_add_I_pow_mul_halfPlaneOuter_eq_zero hw_pos hw_le hw_log n hy hint
    rw [hdecomp, integral_add (integrable_pow_mul_halfPlaneOuter hw_pos hw_le hw_log n hy)
      hsum_int, integral_finsetSum _ fun k _ ↦
        (integrable_pow_mul_halfPlaneOuter hw_pos hw_le hw_log k hy).const_mul _] at hzero
    have hlow : ∑ k ∈ Finset.range n,
        ∫ t : ℝ, ((n.choose k : ℂ) * (y * Complex.I) ^ (n - k)) *
          ((t : ℂ) ^ k * halfPlaneOuter w (t + y * Complex.I)) = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        rw [integral_const_mul, ih k (Finset.mem_range.mp hk), mul_zero]
    rwa [hlow, add_zero] at hzero

/-- Integrability of `t ↦ halfPlaneOuter w (t + y * I) / (t + s * I)` along `ℝ` for `y > 0`
whenever `|s| ≥ δ > 0`. -/
theorem integrable_halfPlaneOuter_div_add_I_mul {w : ℝ → ℝ}
    (hw_pos : ∀ t, 0 < w t)
    (hw_le : ∀ t, w t ≤ min 1 (Real.exp (-Real.sqrt |t|)))
    (hw_log : Integrable (fun t : ℝ ↦ Real.log (w t) / (1 + t ^ 2)) volume)
    {y s δ : ℝ} (hy : 0 < y) (hδ : 0 < δ) (hs : δ ≤ |s|) :
    Integrable (fun t : ℝ ↦ halfPlaneOuter w (t + y * Complex.I) /
      ((t : ℂ) + s * Complex.I)) volume := by
  have hint0 := integrable_pow_mul_halfPlaneOuter hw_pos hw_le hw_log 0 hy
  simp only [pow_zero, one_mul] at hint0
  have hcont : Continuous (fun t : ℝ ↦ ((t : ℂ) + s * Complex.I)⁻¹) :=
    Continuous.inv₀ (by fun_prop) fun t heq ↦ by
      have him := congrArg Complex.im heq
      simp only [add_im, ofReal_im, mul_im, I_re, mul_zero, ofReal_re, I_im, mul_one,
        zero_add, add_zero, zero_im] at him
      have hs0 : s = 0 := him
      rw [hs0, abs_zero] at hs; linarith
  have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ halfPlaneOuter w (t + y * Complex.I) /
      ((t : ℂ) + s * Complex.I)) volume := by
    simp_rw [div_eq_mul_inv]
    exact hint0.aestronglyMeasurable.mul hcont.aestronglyMeasurable
  refine (hint0.norm.const_mul δ⁻¹).mono' hmeas (Filter.Eventually.of_forall fun t ↦ ?_)
  have him : δ ≤ ‖(t : ℂ) + s * Complex.I‖ := by
    have h1 := Complex.abs_im_le_norm ((t : ℂ) + s * Complex.I)
    have h2 : ((t : ℂ) + s * Complex.I).im = s := by simp
    linarith [h2 ▸ h1]
  rw [norm_div, div_le_iff₀ (by linarith)]
  calc ‖halfPlaneOuter w (t + y * Complex.I)‖
      = (δ⁻¹ * ‖halfPlaneOuter w (t + y * Complex.I)‖) * δ := by field_simp [hδ.ne']
    _ ≤ δ⁻¹ * ‖halfPlaneOuter w (t + y * Complex.I)‖ * ‖(t : ℂ) + s * Complex.I‖ :=
        mul_le_mul_of_nonneg_left him (mul_nonneg (inv_nonneg.mpr hδ.le) (norm_nonneg _))

/-- Cauchy integral formula along horizontal lines `y ∈ (0, 1 / 2)` for `halfPlaneOuter w`. -/
theorem integral_halfPlaneOuter_div_sub_I {w : ℝ → ℝ}
    (hw_pos : ∀ t, 0 < w t)
    (hw_le : ∀ t, w t ≤ min 1 (Real.exp (-Real.sqrt |t|)))
    (hw_log : Integrable (fun t : ℝ ↦ Real.log (w t) / (1 + t ^ 2)) volume)
    {y : ℝ} (hy : y ∈ Set.Ioo 0 (1 / 2)) :
    ∫ t : ℝ, halfPlaneOuter w (t + y * Complex.I) / ((t + y * Complex.I) - Complex.I) =
      2 * Real.pi * Complex.I * halfPlaneOuter w Complex.I := by
  let c : ℝ := (4 * Real.sqrt 2 * Real.pi)⁻¹
  let F : ℂ → ℂ := fun z ↦ halfPlaneOuter w z / (z - Complex.I)
  let Ω : Set ℂ := {z : ℂ | 0 < z.im}
  have hΩ_open : IsOpen Ω := isOpen_lt continuous_const Complex.continuous_im
  have hΩ_star : StarConvex ℝ Complex.I Ω := (convex_halfSpace_im_gt 0).starConvex (by simp)
  have hcif : ∀ᶠ R : ℝ in atTop,
      (∫ x : ℝ in (-R)..R, F (x + y * Complex.I)) +
        (-(∫ x : ℝ in (-R)..R, F (x + R * Complex.I)) +
          Complex.I • (∫ s : ℝ in y..R, F (R + s * Complex.I)) -
          Complex.I • (∫ s : ℝ in y..R, F (-R + s * Complex.I))) =
        2 * Real.pi * Complex.I * halfPlaneOuter w Complex.I := by
    filter_upwards [Filter.eventually_gt_atTop (2 : ℝ)] with R hR
    have hyR : y < R := by linarith [hy.2]
    let z₀ : ℂ := ((-R : ℝ) : ℂ) + (y : ℂ) * Complex.I
    let w₀ : ℂ := (R : ℂ) + (R : ℂ) * Complex.I
    have hz₀_re : z₀.re = -R := by simp [z₀]
    have hz₀_im : z₀.im = y := by simp [z₀]
    have hw₀_re : w₀.re = R := by simp [w₀]
    have hw₀_im : w₀.im = R := by simp [w₀]
    have hrect_sub : Complex.Rectangle z₀ w₀ ⊆ Ω := fun p hp ↦ by
      rw [Complex.Rectangle, Complex.mem_reProdIm, hz₀_im, hw₀_im, Set.uIcc_of_le hyR.le] at hp
      exact lt_of_lt_of_le hy.1 hp.2.1
    have hI_mem : Complex.I ∈ Set.Ioo z₀.re w₀.re ×ℂ Set.Ioo z₀.im w₀.im := by
      rw [Complex.mem_reProdIm, hz₀_re, hw₀_re, hz₀_im, hw₀_im]
      exact ⟨⟨by simp; linarith, by simp; linarith⟩,
        ⟨by simp; linarith [hy.2], by simp; linarith⟩⟩
    have hint : Complex.I ∈ interior (Complex.Rectangle z₀ w₀) := by
      rw [Complex.interior_rectangle (by rw [hz₀_re, hw₀_re]; linarith)
        (by rw [hz₀_im, hw₀_im]; linarith)]
      exact hI_mem
    have hI_off : ∀ t ∈ Set.uIcc (0 : ℝ) 4, Complex.rectBoundary z₀ w₀ t ≠ Complex.I :=
      fun t _ h ↦ disjoint_left.1 disjoint_interior_frontier hint
        (h ▸ Complex.rectBoundary_mem_frontier (z := z₀) (w := w₀) t)
    have hform := TauCeti.Contour.cauchyIntegralFormula_starConvex hΩ_star hΩ_open
      (differentiableOn_halfPlaneOuter hw_log)
      (Complex.isPiecewiseC1On_rectBoundary z₀ w₀).absolutelyContinuousOnInterval
      (fun t _ ↦ hrect_sub (Complex.rectBoundary_mem_rectangle t))
      (by rw [Complex.rectBoundary_zero, Complex.rectBoundary_four]) hI_off
    rw [TauCeti.Contour.windingNumber_rectBoundary_eq_one hI_mem, mul_one] at hform
    have hcont_fr : ContinuousOn F (frontier (Complex.Rectangle z₀ w₀)) :=
      ((differentiableOn_halfPlaneOuter hw_log).continuousOn.mono
        ((Complex.isClosed_rectangle z₀ w₀).frontier_subset.trans hrect_sub)).div
        (continuous_id.sub continuous_const).continuousOn fun p hp heq ↦
          disjoint_left.1 disjoint_interior_frontier hint (sub_eq_zero.mp heq ▸ hp)
    have hrect_eq := Complex.integral_rectBoundary hcont_fr
    rw [hz₀_re, hw₀_re, hz₀_im, hw₀_im] at hrect_eq
    change ∫ t in (0 : ℝ)..4, deriv (Complex.rectBoundary z₀ w₀) t •
        F (Complex.rectBoundary z₀ w₀ t) = _ at hform
    rw [hrect_eq] at hform
    simp only [Complex.ofReal_neg, smul_eq_mul] at hform ⊢
    rw [← hform]; ring
  have hF_int : Integrable (fun t : ℝ ↦ F (t + y * Complex.I)) volume := by
    have h := integrable_halfPlaneOuter_div_add_I_mul hw_pos hw_le hw_log hy.1
      (by norm_num : (0 : ℝ) < 1 / 2)
      (by rw [abs_of_neg (by linarith [hy.2] : y - 1 < 0)]; linarith [hy.2])
    refine h.congr (Filter.Eventually.of_forall fun t ↦ ?_)
    dsimp [F]; congr 1; push_cast; ring
  have hlim_bot :=
    intervalIntegral_tendsto_integral hF_int Filter.tendsto_neg_atTop_atBot tendsto_id
  have hF_bound : ∀ᶠ R : ℝ in atTop, ∀ (x s : ℝ), y ≤ s → s ≤ R →
      ((s = R ∧ |x| ≤ R) ∨ (|x| = R)) →
        ‖F (x + s * Complex.I)‖ ≤ 1 * R ^ 0 * Real.exp (-c * Real.sqrt R) := by
    filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with R hR x s hs1 hs2 hedge
    have hdec := halfPlaneOuter_decay_on_rect hw_pos hw_le hw_log hy.1 hs1 hedge
    have hden : (1 : ℝ) ≤ ‖(x : ℂ) + (s : ℂ) * Complex.I - Complex.I‖ := by
      rcases hedge with ⟨rfl, _⟩ | hx
      · have h1 := Complex.abs_im_le_norm ((x : ℂ) + (s : ℂ) * Complex.I - Complex.I)
        have h2 : ((x : ℂ) + (s : ℂ) * Complex.I - Complex.I).im = s - 1 := by simp
        rw [h2, abs_of_nonneg (by linarith)] at h1; linarith
      · have h1 := Complex.abs_re_le_norm ((x : ℂ) + (s : ℂ) * Complex.I - Complex.I)
        have h2 : ((x : ℂ) + (s : ℂ) * Complex.I - Complex.I).re = x := by simp
        linarith [h2 ▸ h1]
    simp only [F, norm_div, pow_zero, one_mul, mul_one]
    exact (div_le_self (norm_nonneg _) hden).trans hdec
  have hlim_sum := hlim_bot.add
    (rectangular_contour_outer_edges_tendsto_zero (by positivity : 0 < c) hy.1 hF_bound)
  rw [add_zero] at hlim_sum
  exact tendsto_nhds_unique_of_eventuallyEq hlim_sum tendsto_const_nhds hcif

/-- Vanishing of the horizontal integral `∫ t, halfPlaneOuter w (t + y * I) / (t + y * I + I)`
for `y > 0`. -/
theorem integral_halfPlaneOuter_div_add_I_eq_zero {w : ℝ → ℝ}
    (hw_pos : ∀ t, 0 < w t)
    (hw_le : ∀ t, w t ≤ min 1 (Real.exp (-Real.sqrt |t|)))
    (hw_log : Integrable (fun t : ℝ ↦ Real.log (w t) / (1 + t ^ 2)) volume)
    {y : ℝ} (hy : 0 < y) :
    ∫ t : ℝ, halfPlaneOuter w (t + y * Complex.I) / ((t + y * Complex.I) + Complex.I) = 0 := by
  let c : ℝ := (4 * Real.sqrt 2 * Real.pi)⁻¹
  have hint : Integrable (fun t : ℝ ↦ halfPlaneOuter w (t + y * Complex.I) /
      ((t : ℂ) + y * Complex.I + Complex.I)) volume := by
    have h := integrable_halfPlaneOuter_div_add_I_mul hw_pos hw_le hw_log hy one_pos
      (by rw [abs_of_pos (by linarith : 0 < y + 1)]; linarith)
    refine h.congr (Filter.Eventually.of_forall fun t ↦ ?_)
    push_cast; ring
  refine integral_eq_zero_of_upperHalf_decay (fun z ↦ halfPlaneOuter w z / (z + Complex.I))
    (by positivity : 0 < c) (k := 0) (C := 1) hy ?_ hint ?_
  · refine (differentiableOn_halfPlaneOuter hw_log).div (differentiableOn_id.add
      (differentiableOn_const _)) fun z hz heq ↦ ?_
    have him := congrArg Complex.im heq
    simp only [add_im, I_im, zero_im] at him
    have hzim : 0 < z.im := hz; linarith
  · filter_upwards [Filter.eventually_ge_atTop (max y 1)] with R hR x s hs1 hs2 hedge
    have hdec := halfPlaneOuter_decay_on_rect hw_pos hw_le hw_log hy hs1 hedge
    have hden : (1 : ℝ) ≤ ‖(x : ℂ) + (s : ℂ) * Complex.I + Complex.I‖ := by
      have h1 := Complex.abs_im_le_norm ((x : ℂ) + (s : ℂ) * Complex.I + Complex.I)
      have h2 : ((x : ℂ) + (s : ℂ) * Complex.I + Complex.I).im = s + 1 := by simp
      rw [h2, abs_of_pos (by linarith)] at h1; linarith
    simp only [norm_div, pow_zero, one_mul, mul_one]
    exact (div_le_self (norm_nonneg _) hden).trans hdec

/-- Horizontal Cauchy integral formula against `(z ^ 2 + 1)⁻¹` for `y ∈ (0, 1 / 2)`. -/
theorem integral_halfPlaneOuter_div_sq_add_one {w : ℝ → ℝ}
    (hw_pos : ∀ t, 0 < w t)
    (hw_le : ∀ t, w t ≤ min 1 (Real.exp (-Real.sqrt |t|)))
    (hw_log : Integrable (fun t : ℝ ↦ Real.log (w t) / (1 + t ^ 2)) volume)
    {y : ℝ} (hy : y ∈ Set.Ioo 0 (1 / 2)) :
    ∫ t : ℝ, halfPlaneOuter w (t + y * Complex.I) / ((t + y * Complex.I) ^ 2 + 1) =
      Real.pi * halfPlaneOuter w Complex.I := by
  have hint_sub : Integrable (fun t : ℝ ↦ halfPlaneOuter w (t + y * Complex.I) /
      ((t : ℂ) + y * Complex.I - Complex.I)) volume := by
    have h := integrable_halfPlaneOuter_div_add_I_mul hw_pos hw_le hw_log hy.1
      (by norm_num : (0 : ℝ) < 1 / 2)
      (by rw [abs_of_neg (by linarith [hy.2] : y - 1 < 0)]; linarith [hy.2])
    refine h.congr (Filter.Eventually.of_forall fun t ↦ ?_); push_cast; ring
  have hint_add : Integrable (fun t : ℝ ↦ halfPlaneOuter w (t + y * Complex.I) /
      ((t : ℂ) + y * Complex.I + Complex.I)) volume := by
    have h := integrable_halfPlaneOuter_div_add_I_mul hw_pos hw_le hw_log hy.1 one_pos
      (by rw [abs_of_pos (by linarith [hy.1] : 0 < y + 1)]; linarith [hy.1])
    refine h.congr (Filter.Eventually.of_forall fun t ↦ ?_); push_cast; ring
  have hdiff_id : ∀ t : ℝ,
      halfPlaneOuter w (t + y * Complex.I) / ((t + y * Complex.I) ^ 2 + 1) =
        (2 * Complex.I)⁻¹ * (halfPlaneOuter w (t + y * Complex.I) /
            ((t + y * Complex.I) - Complex.I) -
          halfPlaneOuter w (t + y * Complex.I) / ((t + y * Complex.I) + Complex.I)) := fun t ↦ by
    have hne1 : (t : ℂ) + y * Complex.I - Complex.I ≠ 0 := fun h ↦ by
      have him := congrArg Complex.im h; simp at him; linarith [hy.2]
    have hne2 : (t : ℂ) + y * Complex.I + Complex.I ≠ 0 := fun h ↦ by
      have him := congrArg Complex.im h; simp at him; linarith [hy.1]
    have hsq : ((t : ℂ) + y * Complex.I) ^ 2 + 1 =
        ((t : ℂ) + y * Complex.I - Complex.I) * ((t : ℂ) + y * Complex.I + Complex.I) := by
      calc ((t : ℂ) + y * Complex.I) ^ 2 + 1 = ((t : ℂ) + y * Complex.I) ^ 2 - Complex.I ^ 2 := by
            rw [Complex.I_sq]; ring
        _ = _ := by ring
    rw [hsq]; field_simp [hne1, hne2]; ring
  simp_rw [hdiff_id]
  rw [integral_const_mul, integral_sub hint_sub hint_add,
    integral_halfPlaneOuter_div_sub_I hw_pos hw_le hw_log hy,
    integral_halfPlaneOuter_div_add_I_eq_zero hw_pos hw_le hw_log hy.1, sub_zero]
  field_simp [Complex.I_ne_zero]

end ContourIdentities

end ProbabilityTheory
