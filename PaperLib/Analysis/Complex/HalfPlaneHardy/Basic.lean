module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.PosLog
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.Analysis.SpecialFunctions.Trigonometric.TanhSeries

/-!
# Cayley Transform, Poisson Kernel, and Logarithmic Variational Bounds on Right Half-Planes

This module develops the analytic and measure-theoretic foundation for Hardy analysis on open
right half-planes `{s : ℂ | σ₀ < s.re}`:

1. **Generalized right-half-plane Cayley transform & Poisson kernel**:
   `Complex.rightHalfPlaneCayley`, `Complex.rightHalfPlaneCayleyInv`, and
   `Real.poissonKernelRight`, together with the biholomorphic correspondence between
   `Metric.ball 0 1` and `{s : ℂ | σ₀ < s.re}`, boundary parametrization
   `θ ↦ -D * Real.tan (θ / 2)`, change-of-variables between normalized circle measure and
   `poissonKernelRight D`, and short-interval lower bounds.
2. **Stepwise Poisson--`L²` discretization via the hyperbolic tangent series**:
   `Complex.integrable_norm_sq_mul_poissonKernelRight_and_integral_le` (proved via
   `TauCeti.hasSum_pi_div_two_mul_tanh`), its `β = 1` specialization, and explicit numerical
   bounds `0.13 < (1 / 2) * Real.log (Real.tanh Real.pi + Real.pi⁻¹) < 0.14`.
3. **Guarded negative logarithm, concave half-log envelope, and dual variational inequality**:
   `Real.negLog`, `Real.halfPosLogEnvelope`, concavity and probability-measure Jensen inequality
   for `Real.posLog ‖F ω‖`, and the general & specialized dual variational bounds linking
   `∫ ω, Real.posLog (w ω) ∂μ`, `∫ ω, (w ω) ^ 2 ∂μ`, and `∫ ω, Real.log (w ω) ∂μ`.

## Main declarations

* `Complex.rightHalfPlaneCayley`, `Complex.rightHalfPlaneCayleyInv`, `Real.poissonKernelRight`,
  `Real.integral_poissonKernelRight`, `Real.integral_Ioo_neg_pi_pi_comp_tan`,
  `Real.intervalIntegral_le_poissonKernelRight`: Cayley transform and Poisson kernel calculus.
* `Complex.integrable_norm_sq_mul_poissonKernelRight_and_integral_le`,
  `Complex.integral_norm_sq_mul_poissonKernelRight_le_unit`,
  `Real.half_log_tanh_pi_add_pi_inv_gt`, `Real.half_log_tanh_pi_add_pi_inv_lt`:
  stepwise Poisson--`L²` discretization and numerical bounds.
* `Real.negLog`, `Real.halfPosLogEnvelope`, `Real.concaveOn_halfPosLogEnvelope`,
  `Real.integral_posLog_norm_le_halfPosLogEnvelope`,
  `Real.integral_posLog_le_dual_variational`, `Real.integral_posLog_le_half_log_add_one_twelfth`:
  guarded negative logarithm, concave majorant, and dual variational inequalities.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal Real

/-! ### Part 1: Generalized Right-Half-Plane Cayley Transform -/

namespace Complex

section RightHalfPlaneCayley

/-- The generalized right-half-plane Cayley map sending the open unit disk biholomorphically onto
the open right half-plane `{s : ℂ | σ₀ < s.re}` with `0 ↦ σ₀ + D` for `D > 0`. -/
def rightHalfPlaneCayley (σ₀ D : ℝ) (z : ℂ) : ℂ :=
  (σ₀ : ℂ) + (D : ℂ) * (1 - z) / (1 + z)

/-- The inverse of `Complex.rightHalfPlaneCayley`, sending `{s : ℂ | σ₀ < s.re}` onto
`Metric.ball 0 1` with `σ₀ + D ↦ 0` for `D > 0`. -/
def rightHalfPlaneCayleyInv (σ₀ D : ℝ) (s : ℂ) : ℂ :=
  ((D : ℂ) - (s - (σ₀ : ℂ))) / ((D : ℂ) + (s - (σ₀ : ℂ)))

/-- Definitional formula for `Complex.rightHalfPlaneCayley`. -/
theorem rightHalfPlaneCayley_def (σ₀ D : ℝ) :
    rightHalfPlaneCayley σ₀ D = fun z ↦ (σ₀ : ℂ) + (D : ℂ) * (1 - z) / (1 + z) := by
  ext z
  rw [rightHalfPlaneCayley]

/-- Pointwise evaluation formula for `Complex.rightHalfPlaneCayley`. -/
@[grind =]
theorem rightHalfPlaneCayley_apply (σ₀ D : ℝ) (z : ℂ) :
    rightHalfPlaneCayley σ₀ D z = (σ₀ : ℂ) + (D : ℂ) * (1 - z) / (1 + z) := by
  rw [rightHalfPlaneCayley]

/-- Definitional formula for `Complex.rightHalfPlaneCayleyInv`. -/
theorem rightHalfPlaneCayleyInv_def (σ₀ D : ℝ) :
    rightHalfPlaneCayleyInv σ₀ D =
      fun s ↦ ((D : ℂ) - (s - (σ₀ : ℂ))) / ((D : ℂ) + (s - (σ₀ : ℂ))) := by
  ext s
  rw [rightHalfPlaneCayleyInv]

/-- Pointwise evaluation formula for `Complex.rightHalfPlaneCayleyInv`. -/
@[grind =]
theorem rightHalfPlaneCayleyInv_apply (σ₀ D : ℝ) (s : ℂ) :
    rightHalfPlaneCayleyInv σ₀ D s =
      ((D : ℂ) - (s - (σ₀ : ℂ))) / ((D : ℂ) + (s - (σ₀ : ℂ))) := by
  rw [rightHalfPlaneCayleyInv]

/-- The Cayley map sends the origin `0` to `σ₀ + D`. -/
@[simp]
theorem rightHalfPlaneCayley_zero (σ₀ D : ℝ) :
    rightHalfPlaneCayley σ₀ D 0 = (σ₀ : ℂ) + (D : ℂ) := by
  simp [rightHalfPlaneCayley]

/-- The inverse Cayley map sends `σ₀ + D` to the origin `0`. -/
@[simp]
theorem rightHalfPlaneCayleyInv_add (σ₀ D : ℝ) :
    rightHalfPlaneCayleyInv σ₀ D ((σ₀ : ℂ) + (D : ℂ)) = 0 := by
  simp [rightHalfPlaneCayleyInv]

/-- For `1 + z ≠ 0`, the real part of `rightHalfPlaneCayley σ₀ D z` is
`σ₀ + D * (1 - ‖z‖ ^ 2) / ‖1 + z‖ ^ 2`. -/
theorem rightHalfPlaneCayley_re {σ₀ D : ℝ} {z : ℂ} (hz : 1 + z ≠ 0) :
    (rightHalfPlaneCayley σ₀ D z).re = σ₀ + D * (1 - ‖z‖ ^ 2) / ‖1 + z‖ ^ 2 := by
  have h1z : ‖1 + z‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hz)
  have hre : ((1 - z) / (1 + z)).re = (1 - ‖z‖ ^ 2) / ‖1 + z‖ ^ 2 := by
    rw [div_re, normSq_eq_norm_sq]
    simp only [sub_re, one_re, add_re, sub_im, one_im, zero_sub, add_im, zero_add]
    have hnsq : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      ring
    rw [hnsq]
    field_simp [h1z]
    ring
  rw [rightHalfPlaneCayley_apply, add_re, ofReal_re, mul_div_assoc, mul_re, ofReal_re, ofReal_im,
    zero_mul, sub_zero, hre, mul_div_assoc]

/-- For `z ∈ Metric.ball 0 1`, `1 + z ≠ 0`. -/
theorem one_add_ne_zero_of_mem_ball {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) : 1 + z ≠ 0 := by
  intro h
  have hz1 : z = -1 := by linear_combination h
  rw [Metric.mem_ball, dist_zero_right, hz1, norm_neg, norm_one] at hz
  exact lt_irrefl 1 hz

/-- For `D > 0`, the Cayley map sends the open unit disk into the open right half-plane
`{s : ℂ | σ₀ < s.re}`. -/
theorem re_rightHalfPlaneCayley_gt {σ₀ D : ℝ} (hD : 0 < D) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    σ₀ < (rightHalfPlaneCayley σ₀ D z).re := by
  have h1z : 1 + z ≠ 0 := one_add_ne_zero_of_mem_ball hz
  rw [rightHalfPlaneCayley_re h1z]
  have hnorm : ‖z‖ < 1 := by simpa [Metric.mem_ball] using hz
  have hnum : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have hden : 0 < ‖1 + z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr h1z)
  have hpos : 0 < D * (1 - ‖z‖ ^ 2) / ‖1 + z‖ ^ 2 := div_pos (mul_pos hD hnum) hden
  linarith

/-- For `D > 0` and `σ₀ < s.re`, the denominator `D + (s - σ₀)` of the inverse Cayley map is
nonzero. -/
theorem add_sub_ne_zero_of_re_gt {σ₀ D : ℝ} (hD : 0 < D) {s : ℂ} (hs : σ₀ < s.re) :
    (D : ℂ) + (s - (σ₀ : ℂ)) ≠ 0 := by
  intro h
  have hre := congrArg Complex.re h
  simp only [add_re, sub_re, ofReal_re, zero_re] at hre
  linarith

/-- For `D > 0` and `σ₀ < s.re`, the inverse Cayley map lands in the open unit disk. -/
theorem norm_rightHalfPlaneCayleyInv_lt_one {σ₀ D : ℝ} (hD : 0 < D) {s : ℂ} (hs : σ₀ < s.re) :
    ‖rightHalfPlaneCayleyInv σ₀ D s‖ < 1 := by
  have hden : (D : ℂ) + (s - (σ₀ : ℂ)) ≠ 0 := add_sub_ne_zero_of_re_gt hD hs
  rw [rightHalfPlaneCayleyInv_apply, norm_div, div_lt_one (norm_pos_iff.mpr hden)]
  have hsq : ‖(D : ℂ) - (s - (σ₀ : ℂ))‖ ^ 2 < ‖(D : ℂ) + (s - (σ₀ : ℂ))‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply, Complex.normSq_apply]
    simp only [sub_re, add_re, ofReal_re, sub_im, add_im, ofReal_im, zero_sub, zero_add]
    nlinarith
  nlinarith [norm_nonneg ((D : ℂ) - (s - (σ₀ : ℂ))), norm_nonneg ((D : ℂ) + (s - (σ₀ : ℂ)))]

/-- Left-inverse identity `rightHalfPlaneCayleyInv σ₀ D (rightHalfPlaneCayley σ₀ D z) = z`
whenever `D ≠ 0` and `1 + z ≠ 0`. -/
theorem rightHalfPlaneCayleyInv_rightHalfPlaneCayley {σ₀ D : ℝ} (hD : D ≠ 0) {z : ℂ}
    (hz : 1 + z ≠ 0) :
    rightHalfPlaneCayleyInv σ₀ D (rightHalfPlaneCayley σ₀ D z) = z := by
  have hDc : (D : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hD
  simp only [rightHalfPlaneCayleyInv_apply, rightHalfPlaneCayley_apply, add_sub_cancel_left]
  field_simp [hz, hDc]
  ring

/-- Right-inverse identity `rightHalfPlaneCayley σ₀ D (rightHalfPlaneCayleyInv σ₀ D s) = s`
whenever `D ≠ 0` and `D + (s - σ₀) ≠ 0`. -/
theorem rightHalfPlaneCayley_rightHalfPlaneCayleyInv {σ₀ D : ℝ} (hD : D ≠ 0) {s : ℂ}
    (hs : (D : ℂ) + (s - (σ₀ : ℂ)) ≠ 0) :
    rightHalfPlaneCayley σ₀ D (rightHalfPlaneCayleyInv σ₀ D s) = s := by
  have hDc : (D : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hD
  simp only [rightHalfPlaneCayley_apply, rightHalfPlaneCayleyInv_apply]
  have h1 : (1 : ℂ) + ((D : ℂ) - (s - (σ₀ : ℂ))) / ((D : ℂ) + (s - (σ₀ : ℂ))) =
      (2 * (D : ℂ)) / ((D : ℂ) + (s - (σ₀ : ℂ))) := by
    field_simp [hs]
    ring
  have h2 : (1 : ℂ) - ((D : ℂ) - (s - (σ₀ : ℂ))) / ((D : ℂ) + (s - (σ₀ : ℂ))) =
      (2 * (s - (σ₀ : ℂ))) / ((D : ℂ) + (s - (σ₀ : ℂ))) := by
    field_simp [hs]
    ring
  rw [h1, h2]
  field_simp [hs, hDc]
  ring

/-- `Complex.rightHalfPlaneCayley σ₀ D` is analytic on the open unit disk. -/
theorem analyticOnNhd_rightHalfPlaneCayley (σ₀ D : ℝ) :
    AnalyticOnNhd ℂ (rightHalfPlaneCayley σ₀ D) (Metric.ball 0 1) := by
  intro z hz
  have h1z : 1 + z ≠ 0 := one_add_ne_zero_of_mem_ball hz
  rw [rightHalfPlaneCayley_def]
  exact analyticAt_const.add
    ((analyticAt_const.mul (analyticAt_const.sub analyticAt_id)).div
      (analyticAt_const.add analyticAt_id) h1z)

/-- For `D > 0`, `Complex.rightHalfPlaneCayleyInv σ₀ D` is analytic on `{s : ℂ | σ₀ < s.re}`. -/
theorem analyticOnNhd_rightHalfPlaneCayleyInv {σ₀ D : ℝ} (hD : 0 < D) :
    AnalyticOnNhd ℂ (rightHalfPlaneCayleyInv σ₀ D) {s : ℂ | σ₀ < s.re} := by
  intro s hs
  have hden : (D : ℂ) + (s - (σ₀ : ℂ)) ≠ 0 := add_sub_ne_zero_of_re_gt hD hs
  rw [rightHalfPlaneCayleyInv_def]
  exact (analyticAt_const.sub (analyticAt_id.sub analyticAt_const)).div
    (analyticAt_const.add (analyticAt_id.sub analyticAt_const)) hden

/-- For `θ ∈ (-π, π)`, `1 + exp (θ * I) ≠ 0` and the Cayley map sends `exp (θ * I)` to the
boundary point `σ₀ + (-D * tan (θ / 2)) * I`. -/
theorem rightHalfPlaneCayley_exp_mul_I (σ₀ D : ℝ) {θ : ℝ} (hθ₁ : -π < θ) (hθ₂ : θ < π) :
    1 + Complex.exp ((θ : ℂ) * I) ≠ 0 ∧
      rightHalfPlaneCayley σ₀ D (Complex.exp ((θ : ℂ) * I)) =
        (σ₀ : ℂ) + ((-D * Real.tan (θ / 2) : ℝ) : ℂ) * I := by
  let u : ℂ := ((θ / 2 : ℝ) : ℂ) * I
  have hcos_pos : 0 < Real.cos (θ / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hcos_ne : (Real.cos (θ / 2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcos_pos.ne'
  have hexp_half : Complex.exp u * Complex.exp u = Complex.exp ((θ : ℂ) * I) := by
    rw [← Complex.exp_add]
    congr 1
    simp only [u]
    push_cast
    ring
  have hneg : Complex.exp (-u) * Complex.exp u = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  have hcos_eq : 2 * Complex.exp u * (Real.cos (θ / 2) : ℂ) =
      (1 : ℂ) + Complex.exp ((θ : ℂ) * I) := by
    rw [← hexp_half, Complex.ofReal_cos]
    have hcos_def : Complex.cos ((θ / 2 : ℝ) : ℂ) = (Complex.exp u + Complex.exp (-u)) / 2 := by
      simp only [Complex.cos, u, neg_mul]
    rw [hcos_def]
    linear_combination hneg
  have hsin_eq : -2 * I * Complex.exp u * (Real.sin (θ / 2) : ℂ) =
      (1 : ℂ) - Complex.exp ((θ : ℂ) * I) := by
    rw [← hexp_half, Complex.ofReal_sin]
    have hsin_def : Complex.sin ((θ / 2 : ℝ) : ℂ) =
        (Complex.exp (-u) - Complex.exp u) * I / 2 := by
      simp only [Complex.sin, u, neg_mul]
    rw [hsin_def]
    have hI : (-2 * I * Complex.exp u) * ((Complex.exp (-u) - Complex.exp u) * I / 2) =
        -(Complex.exp u * (Complex.exp (-u) - Complex.exp u)) * (I * I) := by ring
    rw [hI, Complex.I_mul_I]
    linear_combination hneg
  have h1ne : (1 : ℂ) + Complex.exp ((θ : ℂ) * I) ≠ 0 := by
    rw [← hcos_eq]
    exact mul_ne_zero (mul_ne_zero two_ne_zero (Complex.exp_ne_zero _)) hcos_ne
  refine ⟨h1ne, ?_⟩
  rw [rightHalfPlaneCayley_apply, ← hcos_eq, ← hsin_eq, Real.tan_eq_sin_div_cos]
  push_cast
  have hexp_ne : Complex.exp u ≠ 0 := Complex.exp_ne_zero _
  field_simp [hcos_ne, hexp_ne]

end RightHalfPlaneCayley

end Complex

/-! ### Part 2: Right-Half-Plane Poisson Kernel -/

namespace Real

section PoissonKernelRight

/-- The right-half-plane Cauchy--Poisson probability kernel `D / (π * (D ^ 2 + t ^ 2))`. -/
def poissonKernelRight (D t : ℝ) : ℝ :=
  D / (π * (D ^ 2 + t ^ 2))

/-- Definitional formula for `Real.poissonKernelRight`. -/
theorem poissonKernelRight_def (D : ℝ) :
    poissonKernelRight D = fun t ↦ D / (π * (D ^ 2 + t ^ 2)) := by
  ext t
  rw [poissonKernelRight]

/-- Pointwise evaluation formula for `Real.poissonKernelRight`. -/
@[grind =]
theorem poissonKernelRight_apply (D t : ℝ) :
    poissonKernelRight D t = D / (π * (D ^ 2 + t ^ 2)) := by
  rw [poissonKernelRight]

/-- For `D > 0`, the right-half-plane Poisson kernel is strictly positive. -/
theorem poissonKernelRight_pos {D : ℝ} (hD : 0 < D) (t : ℝ) :
    0 < poissonKernelRight D t := by
  rw [poissonKernelRight_apply]
  positivity

/-- For `0 ≤ D`, the right-half-plane Poisson kernel is nonnegative. -/
theorem poissonKernelRight_nonneg {D : ℝ} (hD : 0 ≤ D) (t : ℝ) :
    0 ≤ poissonKernelRight D t := by
  rw [poissonKernelRight_apply]
  positivity

/-- The right-half-plane Poisson kernel is an even function of `t`. -/
@[simp]
theorem poissonKernelRight_neg (D t : ℝ) :
    poissonKernelRight D (-t) = poissonKernelRight D t := by
  simp [poissonKernelRight]

/-- Pointwise upper bound `poissonKernelRight D t ≤ (π * D)⁻¹` for `D > 0`. -/
theorem poissonKernelRight_le_inv_pi_mul {D : ℝ} (hD : 0 < D) (t : ℝ) :
    poissonKernelRight D t ≤ (π * D)⁻¹ := by
  rw [poissonKernelRight_apply, ← one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [Real.pi_pos, sq_nonneg t]

/-- Continuity of `t ↦ poissonKernelRight D t` for `D ≠ 0`. -/
@[fun_prop]
theorem continuous_poissonKernelRight {D : ℝ} (hD : D ≠ 0) :
    Continuous (poissonKernelRight D) := by
  rw [poissonKernelRight_def]
  refine continuous_const.div (continuous_const.mul (continuous_const.add (continuous_pow 2))) ?_
  intro t
  have hD2 : 0 < D ^ 2 := sq_pos_of_ne_zero hD
  positivity

/-- The boundary angle parametrization `t ↦ -2 * arctan (t / D)` has derivative
`-2 * π * poissonKernelRight D t` and maps `ℝ` bijectively onto `(-π, π)`. -/
private lemma hasDerivAt_neg_two_mul_arctan_div {D : ℝ} (hD : 0 < D) (t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ -2 * Real.arctan (x / D)) (-(2 * π * poissonKernelRight D t)) t := by
  have h1 : HasDerivAt (fun x : ℝ ↦ x / D) (1 / D) t := (hasDerivAt_id t).div_const D
  have h2 : HasDerivAt (fun x : ℝ ↦ Real.arctan (x / D))
      (1 / (1 + (t / D) ^ 2) * (1 / D)) t := by
    simpa [Function.comp_def] using (Real.hasDerivAt_arctan (t / D)).comp t h1
  have h3 := h2.const_mul (-2 : ℝ)
  refine h3.congr_deriv ?_
  rw [poissonKernelRight_apply]
  have hpi : π ≠ 0 := Real.pi_ne_zero
  have hD0 : D ≠ 0 := hD.ne'
  have hden : D ^ 2 + t ^ 2 ≠ 0 := by positivity
  have hden' : 1 + (t / D) ^ 2 ≠ 0 := by positivity
  field_simp [hpi, hD0, hden, hden']

private lemma image_neg_two_mul_arctan_div {D : ℝ} (hD : 0 < D) :
    (fun t : ℝ ↦ -2 * Real.arctan (t / D)) '' Set.univ = Set.Ioo (-π) π := by
  ext θ
  simp only [Set.mem_image, Set.mem_univ, true_and, Set.mem_Ioo]
  constructor
  · rintro ⟨t, rfl⟩
    have h1 := Real.neg_pi_div_two_lt_arctan (t / D)
    have h2 := Real.arctan_lt_pi_div_two (t / D)
    constructor <;> linarith
  · rintro ⟨hθ₁, hθ₂⟩
    refine ⟨-D * Real.tan (θ / 2), ?_⟩
    have hdiv : (-D * Real.tan (θ / 2)) / D = -Real.tan (θ / 2) := by
      field_simp [hD.ne']
    rw [hdiv, Real.arctan_neg, Real.arctan_tan (by linarith) (by linarith)]
    ring

private lemma injOn_neg_two_mul_arctan_div {D : ℝ} (hD : 0 < D) :
    Set.InjOn (fun t : ℝ ↦ -2 * Real.arctan (t / D)) Set.univ := by
  intro x _ y _ hxy
  have h1 : Real.arctan (x / D) = Real.arctan (y / D) := by linarith
  have h2 : x / D = y / D := Real.arctan_injective h1
  exact (div_left_inj₀ hD.ne').mp h2

/-- Change-of-variables integrability equivalence between normalized circle measure on `(-π, π)`
and the right-half-plane Poisson kernel `poissonKernelRight D` on `ℝ`. -/
theorem integrable_poissonKernelRight_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : ℝ} (hD : 0 < D) (g : ℝ → E) :
    Integrable (fun t : ℝ ↦ poissonKernelRight D t • g t) volume ↔
      IntegrableOn (fun θ : ℝ ↦ g (-D * Real.tan (θ / 2))) (Set.Ioo (-π) π) volume := by
  let φ : ℝ → ℝ := fun t ↦ -2 * Real.arctan (t / D)
  have hcov := MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul
    (f := φ) (f' := fun t ↦ -(2 * π * poissonKernelRight D t)) MeasurableSet.univ
    (fun t _ ↦ (hasDerivAt_neg_two_mul_arctan_div hD t).hasDerivWithinAt)
    (injOn_neg_two_mul_arctan_div hD) (fun θ : ℝ ↦ g (-D * Real.tan (θ / 2)))
  rw [image_neg_two_mul_arctan_div hD, integrableOn_univ] at hcov
  have hsimpl : (fun t : ℝ ↦ |-(2 * π * poissonKernelRight D t)| •
      g (-D * Real.tan (φ t / 2))) =
      fun t : ℝ ↦ (2 * π) • (poissonKernelRight D t • g t) := by
    funext t
    have hpos : 0 ≤ 2 * π * poissonKernelRight D t := by
      have := poissonKernelRight_pos hD t
      positivity
    rw [abs_neg, abs_of_nonneg hpos, mul_smul]
    congr 2
    simp only [φ]
    have harg : -2 * Real.arctan (t / D) / 2 = -Real.arctan (t / D) := by ring
    rw [harg, Real.tan_neg, Real.tan_arctan]
    field_simp [hD.ne']
  rw [hsimpl] at hcov
  rw [hcov]
  exact (integrable_smul_iff (c := (2 * π : ℝ)) Real.two_pi_pos.ne' _).symm

/-- Change-of-variables integral identity between normalized circle measure on `(-π, π)` and
the right-half-plane Poisson kernel `poissonKernelRight D` on `ℝ`. -/
theorem integral_Ioo_neg_pi_pi_comp_tan {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : ℝ} (hD : 0 < D) (g : ℝ → E) :
    (2 * π)⁻¹ • ∫ θ in Set.Ioo (-π) π, g (-D * Real.tan (θ / 2)) =
      ∫ t : ℝ, poissonKernelRight D t • g t := by
  let φ : ℝ → ℝ := fun t ↦ -2 * Real.arctan (t / D)
  have hcov := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    (f := φ) (f' := fun t ↦ -(2 * π * poissonKernelRight D t)) MeasurableSet.univ
    (fun t _ ↦ (hasDerivAt_neg_two_mul_arctan_div hD t).hasDerivWithinAt)
    (injOn_neg_two_mul_arctan_div hD) (fun θ : ℝ ↦ g (-D * Real.tan (θ / 2)))
  rw [image_neg_two_mul_arctan_div hD, setIntegral_univ] at hcov
  have hsimpl : (fun t : ℝ ↦ |-(2 * π * poissonKernelRight D t)| •
      g (-D * Real.tan (φ t / 2))) =
      fun t : ℝ ↦ (2 * π) • (poissonKernelRight D t • g t) := by
    funext t
    have hpos : 0 ≤ 2 * π * poissonKernelRight D t := by
      have := poissonKernelRight_pos hD t
      positivity
    rw [abs_neg, abs_of_nonneg hpos, mul_smul]
    congr 2
    simp only [φ]
    have harg : -2 * Real.arctan (t / D) / 2 = -Real.arctan (t / D) := by ring
    rw [harg, Real.tan_neg, Real.tan_arctan]
    field_simp [hD.ne']
  rw [hcov, hsimpl, integral_smul, smul_smul, inv_mul_cancel₀ Real.two_pi_pos.ne', one_smul]

/-- For `D > 0`, `poissonKernelRight D` is integrable on `ℝ`. -/
theorem integrable_poissonKernelRight {D : ℝ} (hD : 0 < D) :
    Integrable (poissonKernelRight D) volume := by
  have h := (integrable_poissonKernelRight_iff hD (fun _ : ℝ ↦ (1 : ℝ))).mpr
    (integrableOn_const (by simp))
  simpa only [smul_eq_mul, mul_one] using h

/-- For `D > 0`, `poissonKernelRight D` is a probability density on `ℝ`. -/
@[simp]
theorem integral_poissonKernelRight {D : ℝ} (hD : 0 < D) :
    ∫ t : ℝ, poissonKernelRight D t = 1 := by
  have h := integral_Ioo_neg_pi_pi_comp_tan hD (fun _ : ℝ ↦ (1 : ℝ))
  simp only [smul_eq_mul, mul_one] at h
  rw [← h, setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le (by linarith [Real.pi_pos])]
  field_simp [Real.pi_ne_zero]
  ring

/-- Short-interval lower bound on the right-half-plane Poisson kernel: for `D > 0`, `δ ≥ 0`,
and any nonnegative `g : ℝ → ℝ` whose shifted Poisson-weighted product is integrable on `ℝ`,
`∫ t in 0..δ, g t ≤ π * (D + δ ^ 2 / (4 * D)) * ∫ t : ℝ, g (t + δ / 2) * poissonKernelRight D t`. -/
theorem intervalIntegral_le_poissonKernelRight {D δ : ℝ} (hD : 0 < D) (hδ : 0 ≤ δ)
    {g : ℝ → ℝ} (hg_nonneg : ∀ t, 0 ≤ g t)
    (hg_int : Integrable (fun t : ℝ ↦ g (t + δ / 2) * poissonKernelRight D t) volume) :
    ∫ t in (0 : ℝ)..δ, g t ≤
      π * (D + δ ^ 2 / (4 * D)) * ∫ t : ℝ, g (t + δ / 2) * poissonKernelRight D t := by
  have hshift : ∫ t in (0 : ℝ)..δ, g t = ∫ u in (-(δ / 2))..(δ / 2), g (u + δ / 2) := by
    rw [intervalIntegral.integral_comp_add_right (fun t ↦ g t) (δ / 2)]
    ring_nf
  rw [hshift, intervalIntegral.integral_of_le (by linarith)]
  have hC_pos : 0 < π * (D + δ ^ 2 / (4 * D)) := by positivity
  have hbound : ∀ u ∈ Set.Ioc (-(δ / 2)) (δ / 2),
      g (u + δ / 2) ≤ π * (D + δ ^ 2 / (4 * D)) * (g (u + δ / 2) * poissonKernelRight D u) := by
    intro u hu
    have hu2 : u ^ 2 ≤ δ ^ 2 / 4 := by
      have habs : |u| ≤ δ / 2 := abs_le.mpr ⟨hu.1.le, hu.2⟩
      have hsq : |u| ^ 2 ≤ (δ / 2) ^ 2 := by gcongr
      rw [sq_abs] at hsq
      linarith
    have h1 : 1 ≤ π * (D + δ ^ 2 / (4 * D)) * poissonKernelRight D u := by
      rw [poissonKernelRight_apply]
      have hden : 0 < π * (D ^ 2 + u ^ 2) := by positivity
      rw [mul_div_assoc', one_le_div hden]
      have hmul : π * (D + δ ^ 2 / (4 * D)) * D = π * (D ^ 2 + δ ^ 2 / 4) := by
        field_simp [hD.ne']
      rw [hmul]
      nlinarith [Real.pi_pos]
    calc g (u + δ / 2) = 1 * g (u + δ / 2) := (one_mul _).symm
      _ ≤ (π * (D + δ ^ 2 / (4 * D)) * poissonKernelRight D u) * g (u + δ / 2) :=
          mul_le_mul_of_nonneg_right h1 (hg_nonneg _)
      _ = π * (D + δ ^ 2 / (4 * D)) * (g (u + δ / 2) * poissonKernelRight D u) := by ring
  have hint_rhs : IntegrableOn
      (fun u : ℝ ↦ π * (D + δ ^ 2 / (4 * D)) * (g (u + δ / 2) * poissonKernelRight D u))
      (Set.Ioc (-(δ / 2)) (δ / 2)) volume :=
    (hg_int.const_mul _).integrableOn
  have hint_lhs : IntegrableOn (fun u : ℝ ↦ g (u + δ / 2))
      (Set.Ioc (-(δ / 2)) (δ / 2)) volume := by
    refine hint_rhs.mono' ?_ ?_
    · have hmeas_prod : AEStronglyMeasurable
          (fun u : ℝ ↦ g (u + δ / 2) * poissonKernelRight D u)
          (volume.restrict (Set.Ioc (-(δ / 2)) (δ / 2))) :=
        hg_int.aestronglyMeasurable.restrict
      have hinv : AEStronglyMeasurable (fun u : ℝ ↦ (poissonKernelRight D u)⁻¹)
          (volume.restrict (Set.Ioc (-(δ / 2)) (δ / 2))) :=
        ((continuous_poissonKernelRight hD.ne').inv₀
          (fun u ↦ (poissonKernelRight_pos hD u).ne')).aestronglyMeasurable.restrict
      refine (hmeas_prod.mul hinv).congr (.of_forall fun u ↦ ?_)
      have hne : poissonKernelRight D u ≠ 0 := (poissonKernelRight_pos hD u).ne'
      exact mul_inv_cancel_right₀ hne (g (u + δ / 2))
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      rw [Real.norm_of_nonneg (hg_nonneg _)]
      exact hbound u hu
  calc ∫ u in Set.Ioc (-(δ / 2)) (δ / 2), g (u + δ / 2)
      ≤ ∫ u in Set.Ioc (-(δ / 2)) (δ / 2),
          π * (D + δ ^ 2 / (4 * D)) * (g (u + δ / 2) * poissonKernelRight D u) :=
        setIntegral_mono_on hint_lhs hint_rhs measurableSet_Ioc hbound
    _ = π * (D + δ ^ 2 / (4 * D)) *
          ∫ u in Set.Ioc (-(δ / 2)) (δ / 2), g (u + δ / 2) * poissonKernelRight D u :=
        integral_const_mul _ _
    _ ≤ π * (D + δ ^ 2 / (4 * D)) *
          ∫ u : ℝ, g (u + δ / 2) * poissonKernelRight D u := by
        refine mul_le_mul_of_nonneg_left ?_ hC_pos.le
        exact setIntegral_le_integral hg_int (.of_forall fun u ↦
          mul_nonneg (hg_nonneg _) (poissonKernelRight_nonneg hD.le u))

end PoissonKernelRight

end Real

/-! ### Part 3: Stepwise Poisson--`L²` Discretization via the Hyperbolic Tangent Series -/

namespace Complex

section PoissonL2Discretization

/-- Partition of `ℝ` into unit-rescaled intervals `[((k : ℝ) - 1 / 2) * L, ((k : ℝ) + 1 / 2) * L)`
indexed by `k : ℤ` for step size `L > 0`. -/
private lemma iUnion_Ico_sub_half_mul {L : ℝ} (hL : 0 < L) :
    (⋃ k : ℤ, Set.Ico (((k : ℝ) - 1 / 2) * L) (((k : ℝ) + 1 / 2) * L)) = Set.univ := by
  ext t
  simp only [Set.mem_iUnion, Set.mem_Ico, Set.mem_univ, iff_true]
  let k : ℤ := ⌊t / L + 1 / 2⌋
  refine ⟨k, ?_, ?_⟩
  · have hk : (k : ℝ) ≤ t / L + 1 / 2 := Int.floor_le (t / L + 1 / 2)
    have hk' : (k : ℝ) - 1 / 2 ≤ t / L := by linarith
    exact (le_div_iff₀ hL).mp hk'
  · have hk : t / L + 1 / 2 < (k : ℝ) + 1 := Int.lt_floor_add_one (t / L + 1 / 2)
    have hk' : t / L < (k : ℝ) + 1 / 2 := by linarith
    exact (div_lt_iff₀ hL).mp hk'

private lemma pairwise_disjoint_Ico_sub_half_mul {L : ℝ} (hL : 0 < L) :
    Pairwise fun i j : ℤ ↦ Disjoint
      (Set.Ico (((i : ℝ) - 1 / 2) * L) (((i : ℝ) + 1 / 2) * L))
      (Set.Ico (((j : ℝ) - 1 / 2) * L) (((j : ℝ) + 1 / 2) * L)) := by
  intro i j hij
  rw [Set.disjoint_iff]
  rintro x ⟨hxi, hxj⟩
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have hij1 : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hlt
    have h1 : ((i : ℝ) + 1 / 2) * L ≤ ((j : ℝ) - 1 / 2) * L := by
      nlinarith
    linarith [hxi.2, hxj.1]
  · have hji1 : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hgt
    have h1 : ((j : ℝ) + 1 / 2) * L ≤ ((i : ℝ) - 1 / 2) * L := by
      nlinarith
    linarith [hxj.2, hxi.1]

/-- **Stepwise Poisson--`L²` discretization via the hyperbolic tangent series.**
For `D > 0`, `β > 0`, `B M : ℝ`, and any `g : ℝ → ℂ` whose squared norm is locally
integrable with `∫ t in a..(a + β * D), ‖g t‖ ^ 2 ≤ (β * D + B) * M` for all `a : ℝ`, the
Poisson-weighted function `t ↦ ‖g t‖ ^ 2 * Real.poissonKernelRight D t` is integrable on `ℝ` and
satisfies `∫ t : ℝ, ‖g t‖ ^ 2 * Real.poissonKernelRight D t ≤
  (tanh (π / β) + β / π) * (1 + B / (β * D)) * M`. -/
theorem integrable_norm_sq_mul_poissonKernelRight_and_integral_le
    {D β B M : ℝ} (hD : 0 < D) (hβ : 0 < β)
    {g : ℝ → ℂ}
    (hg_step : ∀ a : ℝ, IntegrableOn (fun t ↦ ‖g t‖ ^ 2) (Set.Icc a (a + β * D)) volume ∧
      ∫ t in a..(a + β * D), ‖g t‖ ^ 2 ≤ (β * D + B) * M) :
    Integrable (fun t : ℝ ↦ ‖g t‖ ^ 2 * Real.poissonKernelRight D t) volume ∧
      ∫ t : ℝ, ‖g t‖ ^ 2 * Real.poissonKernelRight D t ≤
        (Real.tanh (π / β) + β / π) * (1 + B / (β * D)) * M := by
  let L : ℝ := β * D
  have hL : 0 < L := mul_pos hβ hD
  let S : ℤ → Set ℝ := fun k ↦ Set.Ico (((k : ℝ) - 1 / 2) * L) (((k : ℝ) + 1 / 2) * L)
  let F : ℝ → ℝ := fun t ↦ ‖g t‖ ^ 2 * Real.poissonKernelRight D t
  have hF_nonneg : ∀ t, 0 ≤ F t := fun t ↦
    mul_nonneg (sq_nonneg _) (Real.poissonKernelRight_nonneg hD.le t)
  -- Kernel upper bound on each interval `S k`
  let K : ℤ → ℝ := fun k ↦
    if k = 0 then (π * D)⁻¹
    else D / (π * (D ^ 2 + ((|(k : ℝ)| - 1 / 2) * L) ^ 2))
  have hK_nonneg : ∀ k : ℤ, 0 ≤ K k := by
    intro k
    dsimp only [K]
    split_ifs <;> positivity
  have hK_bound : ∀ (k : ℤ), ∀ t ∈ S k, Real.poissonKernelRight D t ≤ K k := by
    intro k t ht
    dsimp only [K]
    split_ifs with hk0
    · exact Real.poissonKernelRight_le_inv_pi_mul hD t
    · rw [Real.poissonKernelRight_apply]
      refine div_le_div_of_nonneg_left hD.le (by positivity) ?_
      refine mul_le_mul_of_nonneg_left ?_ Real.pi_pos.le
      have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by
        rcases lt_or_gt_of_ne hk0 with hneg | hpos
        · have hk_le : k ≤ -1 := by omega
          have hkr : (k : ℝ) ≤ -1 := by exact_mod_cast hk_le
          rw [abs_of_neg (by linarith)]
          linarith
        · have hk_ge : 1 ≤ k := by omega
          have hkr : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge
          rw [abs_of_pos (by linarith)]
          exact hkr
      have ht_abs : (|(k : ℝ)| - 1 / 2) * L ≤ |t| := by
        rcases lt_or_gt_of_ne hk0 with hneg | hpos
        · have hk_le : k ≤ -1 := by omega
          have hkr : (k : ℝ) ≤ -1 := by exact_mod_cast hk_le
          have ht_hi : t < ((k : ℝ) + 1 / 2) * L := ht.2
          have ht_neg : t < 0 := by nlinarith
          rw [abs_of_neg (by linarith : (k : ℝ) < 0), abs_of_neg ht_neg]
          linarith
        · have hk_ge : 1 ≤ k := by omega
          have hkr : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge
          have ht_lo : ((k : ℝ) - 1 / 2) * L ≤ t := ht.1
          have ht_pos : 0 < t := by nlinarith
          rw [abs_of_pos (by linarith : (0 : ℝ) < (k : ℝ)), abs_of_pos ht_pos]
          exact ht_lo
      have hnonneg : 0 ≤ (|(k : ℝ)| - 1 / 2) * L := by nlinarith
      have hsq : ((|(k : ℝ)| - 1 / 2) * L) ^ 2 ≤ |t| ^ 2 := by gcongr
      rw [sq_abs] at hsq
      linarith
  -- Integrability and integral bound on each `S k`
  have hS_int : ∀ k : ℤ, IntegrableOn F (S k) volume ∧
      ∫ t in S k, F t ≤ K k * ((L + B) * M) := by
    intro k
    let a : ℝ := ((k : ℝ) - 1 / 2) * L
    have ha_end : ((k : ℝ) + 1 / 2) * L = a + L := by simp only [a]; ring
    have hstep := hg_step a
    have hg_Ico : IntegrableOn (fun t ↦ ‖g t‖ ^ 2) (S k) volume := by
      refine hstep.1.mono_set ?_
      dsimp only [S]
      rw [ha_end]
      exact Set.Ico_subset_Icc_self
    have hF_Ico : IntegrableOn F (S k) volume := by
      have hcont : ContinuousOn (Real.poissonKernelRight D) (Set.Icc a (a + L)) :=
        (Real.continuous_poissonKernelRight hD.ne').continuousOn
      have hprod_Icc : IntegrableOn F (Set.Icc a (a + L)) volume := by
        refine (hstep.1.const_mul ((π * D)⁻¹)).mono' ?_ ?_
        · exact hstep.1.aestronglyMeasurable.mul
            (hcont.aestronglyMeasurable measurableSet_Icc)
        · filter_upwards [ae_restrict_mem measurableSet_Icc] with t _
          rw [Real.norm_of_nonneg (hF_nonneg t)]
          dsimp only [F]
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_right (Real.poissonKernelRight_le_inv_pi_mul hD t)
            (sq_nonneg _)
      refine hprod_Icc.mono_set ?_
      dsimp only [S]
      rw [ha_end]
      exact Set.Ico_subset_Icc_self
    refine ⟨hF_Ico, ?_⟩
    have hmono : ∫ t in S k, F t ≤ ∫ t in S k, K k * ‖g t‖ ^ 2 := by
      refine setIntegral_mono_on hF_Ico (hg_Ico.const_mul (K k)) measurableSet_Ico fun t ht ↦ ?_
      dsimp only [F]
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (hK_bound k t ht) (sq_nonneg _)
    have heq_int : ∫ t in S k, ‖g t‖ ^ 2 = ∫ t in a..(a + L), ‖g t‖ ^ 2 := by
      dsimp only [S]
      rw [ha_end, intervalIntegral.integral_of_le (by linarith),
        Measure.restrict_congr_set Ico_ae_eq_Ioc]
    calc ∫ t in S k, F t ≤ ∫ t in S k, K k * ‖g t‖ ^ 2 := hmono
      _ = K k * ∫ t in S k, ‖g t‖ ^ 2 := integral_const_mul (K k) _
      _ = K k * ∫ t in a..(a + L), ‖g t‖ ^ 2 := by rw [heq_int]
      _ ≤ K k * ((L + B) * M) := mul_le_mul_of_nonneg_left hstep.2 (hK_nonneg k)
  -- Relate `K` for positive/negative `n + 1` to the `tanh` partial-fraction series at `y = 2 / β`
  let y : ℝ := 2 / β
  have hy : 0 < y := div_pos two_pos hβ
  have hK_pos_eq : ∀ n : ℕ,
      K ((n : ℤ) + 1) + K (-((n : ℤ) + 1)) =
        (2 / (π * L)) * (2 * y / (y ^ 2 + (2 * (n : ℝ) + 1) ^ 2)) := by
    intro n
    have hn_pos : ((n : ℤ) + 1 : ℤ) ≠ 0 := by omega
    have hn_neg : (-((n : ℤ) + 1) : ℤ) ≠ 0 := by omega
    have habs_pos : |(((n : ℤ) + 1 : ℤ) : ℝ)| = (n : ℝ) + 1 := by
      push_cast
      exact abs_of_pos (by positivity)
    have habs_neg : |((-((n : ℤ) + 1) : ℤ) : ℝ)| = (n : ℝ) + 1 := by
      push_cast
      rw [abs_neg]
      exact abs_of_pos (by positivity)
    dsimp only [K]
    rw [ite_eq_right_iff.mpr (fun h ↦ (hn_pos h).elim),
      ite_eq_right_iff.mpr (fun h ↦ (hn_neg h).elim), habs_pos, habs_neg]
    simp only [L, y]
    have hD0 : D ≠ 0 := hD.ne'
    have hβ0 : β ≠ 0 := hβ.ne'
    have hpi0 : π ≠ 0 := Real.pi_ne_zero
    have hd1 : D ^ 2 + ((n : ℝ) + 1 - 1 / 2) ^ 2 * (β * D) ^ 2 ≠ 0 := by positivity
    have hd2 : (2 / β) ^ 2 + (2 * (n : ℝ) + 1) ^ 2 ≠ 0 := by positivity
    field_simp [hD0, hβ0, hpi0, hd1, hd2]
    ring
  have htanh := TauCeti.hasSum_pi_div_two_mul_tanh y
  have hy_arg : π * y / 2 = π / β := by
    simp only [y]
    field_simp [hβ.ne']
  rw [hy_arg] at htanh
  -- Summability of `k ↦ K k` over `ℤ`
  have hK_hasSum : HasSum K ((Real.tanh (π / β) + β / π) / L) := by
    have hpair : HasSum (fun n : ℕ ↦ K ((n : ℤ) + 1) + K (-((n : ℤ) + 1)))
        (Real.tanh (π / β) / L) := by
      have hmul := htanh.mul_left (2 / (π * L))
      simp_rw [← hK_pos_eq] at hmul
      convert hmul using 1
      have hpi0 : π ≠ 0 := Real.pi_ne_zero
      field_simp [hpi0, hL.ne']
    have hpos_summable : Summable (fun n : ℕ ↦ K ((n : ℤ) + 1)) :=
      Summable.of_nonneg_of_le (fun _ ↦ hK_nonneg _)
        (fun _ ↦ le_add_of_nonneg_right (hK_nonneg _)) hpair.summable
    have hneg_summable : Summable (fun n : ℕ ↦ K (-((n : ℤ) + 1))) :=
      Summable.of_nonneg_of_le (fun _ ↦ hK_nonneg _)
        (fun _ ↦ le_add_of_nonneg_left (hK_nonneg _)) hpair.summable
    have hint := HasSum.of_add_one_of_neg_add_one hpos_summable.hasSum hneg_summable.hasSum
    convert hint using 1
    have hsum_eq : (∑' n : ℕ, K ((n : ℤ) + 1)) + (∑' n : ℕ, K (-((n : ℤ) + 1))) =
        Real.tanh (π / β) / L := by
      rw [← hpos_summable.tsum_add hneg_summable]
      exact hpair.tsum_eq
    have hK0 : K 0 = (β / π) / L := by
      dsimp only [K, L]
      rw [ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]
      have hpi0 : π ≠ 0 := Real.pi_ne_zero
      field_simp [hpi0, hβ.ne', hD.ne']
    rw [add_div]
    linarith
  -- Assemble integrability and integral bound over `⋃ k, S k = univ`
  have hnorm_summable : Summable (fun k : ℤ ↦ ∫ t in S k, ‖F t‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (hK_hasSum.summable.mul_right ((L + B) * M))
    have hnorm_eq : ∫ t in S k, ‖F t‖ = ∫ t in S k, F t :=
      setIntegral_congr_fun measurableSet_Ico fun t _ ↦ Real.norm_of_nonneg (hF_nonneg t)
    rw [hnorm_eq]
    exact (hS_int k).2
  have hF_int_union : IntegrableOn F (⋃ k : ℤ, S k) volume :=
    integrableOn_iUnion_of_summable_integral_norm (fun k ↦ (hS_int k).1) hnorm_summable
  have hF_int : Integrable F volume := by
    rwa [iUnion_Ico_sub_half_mul hL, integrableOn_univ] at hF_int_union
  refine ⟨hF_int, ?_⟩
  have hhasSum_F : HasSum (fun k : ℤ ↦ ∫ t in S k, F t) (∫ t : ℝ, F t) := by
    have h := hasSum_integral_iUnion (fun _ ↦ measurableSet_Ico)
      (pairwise_disjoint_Ico_sub_half_mul hL) hF_int_union
    rwa [iUnion_Ico_sub_half_mul hL, setIntegral_univ] at h
  have hhasSum_rhs : HasSum (fun k : ℤ ↦ K k * ((L + B) * M))
      (((Real.tanh (π / β) + β / π) / L) * ((L + B) * M)) :=
    hK_hasSum.mul_right ((L + B) * M)
  have hle := hasSum_le (fun k ↦ (hS_int k).2) hhasSum_F hhasSum_rhs
  refine hle.trans_eq ?_
  dsimp only [L]
  field_simp [hβ.ne', hD.ne']

/-- Unit-step (`β = 1`) specialization of
`integrable_norm_sq_mul_poissonKernelRight_and_integral_le`:
`∫ t : ℝ, ‖g t‖ ^ 2 * Real.poissonKernelRight D t ≤ (tanh π + π⁻¹) * (1 + B / D) * M`. -/
theorem integral_norm_sq_mul_poissonKernelRight_le_unit
    {D B M : ℝ} (hD : 0 < D)
    {g : ℝ → ℂ}
    (hg_step : ∀ a : ℝ, IntegrableOn (fun t ↦ ‖g t‖ ^ 2) (Set.Icc a (a + D)) volume ∧
      ∫ t in a..(a + D), ‖g t‖ ^ 2 ≤ (D + B) * M) :
    Integrable (fun t : ℝ ↦ ‖g t‖ ^ 2 * Real.poissonKernelRight D t) volume ∧
      ∫ t : ℝ, ‖g t‖ ^ 2 * Real.poissonKernelRight D t ≤
        (Real.tanh π + π⁻¹) * (1 + B / D) * M := by
  have h := integrable_norm_sq_mul_poissonKernelRight_and_integral_le hD one_pos
    (by simpa only [one_mul] using hg_step)
  simpa only [div_one, one_div, one_mul] using h

end PoissonL2Discretization

end Complex

namespace Real

section TanhPiBounds

/-- Lower numerical bound `0.13 < (1 / 2) * Real.log (Real.tanh π + π⁻¹)`. -/
theorem half_log_tanh_pi_add_pi_inv_gt :
    (0.13 : ℝ) < (1 / 2) * Real.log (Real.tanh π + π⁻¹) := by
  have hpi_gt : (3.1415 : ℝ) < π := Real.pi_gt_d4
  have hpi_lt : π < (3.1416 : ℝ) := Real.pi_lt_d4
  -- Lower bound on `exp (2 * π)` via `exp 1 > 2.718`
  have hexp1 : (2.718 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hexp6 : (400 : ℝ) < Real.exp 6 := by
    have hpow : (2.718 : ℝ) ^ 6 < (Real.exp 1) ^ 6 := by gcongr
    have h6 : (Real.exp 1) ^ 6 = Real.exp 6 := by
      rw [← exp_natCast_mul]
      norm_num
    linarith [(by norm_num : (400 : ℝ) < (2.718 : ℝ) ^ 6)]
  have hexp2pi : (400 : ℝ) < Real.exp (2 * π) :=
    hexp6.trans (Real.exp_lt_exp.mpr (by linarith))
  -- Lower bound on `tanh π`: `tanh π = (exp (2 * π) - 1) / (exp (2 * π) + 1) > 399 / 401`
  have htanh : (399 / 401 : ℝ) < Real.tanh π := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
    have he_pos : 0 < Real.exp π := Real.exp_pos π
    have he_sq : Real.exp π ^ 2 = Real.exp (2 * π) := by
      rw [sq, ← Real.exp_add, two_mul]
    have hident : (Real.exp π - Real.exp (-π)) / 2 / ((Real.exp π + Real.exp (-π)) / 2) =
        (Real.exp (2 * π) - 1) / (Real.exp (2 * π) + 1) := by
      rw [Real.exp_neg, ← he_sq]
      have hden1 : Real.exp π + (Real.exp π)⁻¹ ≠ 0 := by positivity
      have hden2 : Real.exp π ^ 2 + 1 ≠ 0 := by positivity
      field_simp [he_pos.ne', hden1, hden2]
    rw [hident, div_lt_div_iff₀ (by norm_num) (by positivity)]
    linarith
  have hpi_inv : (1 / 3.1416 : ℝ) < π⁻¹ := by
    rw [one_div]
    exact inv_strictAnti₀ (by positivity) hpi_lt
  have hsum_gt : (1.3133 : ℝ) < Real.tanh π + π⁻¹ := by
    have : (1.3133 : ℝ) < 399 / 401 + 1 / 3.1416 := by norm_num
    linarith
  -- Upper bound on `exp 0.26` via `exp (-0.065) ≥ 0.935`
  have hexp_neg : (0.935 : ℝ) ≤ Real.exp (-0.065) := by
    linarith [Real.add_one_le_exp (-0.065)]
  have hexp_quarter : Real.exp 0.065 ≤ 1 / 0.935 := by
    rw [Real.exp_neg] at hexp_neg
    have hpos : 0 < Real.exp 0.065 := Real.exp_pos _
    rw [le_div_iff₀ (by norm_num)]
    have hmul := mul_le_mul_of_nonneg_left hexp_neg hpos.le
    rw [mul_inv_cancel₀ hpos.ne'] at hmul
    linarith
  have hexp026 : Real.exp 0.26 < 1.3133 := by
    have hpow : (Real.exp 0.065) ^ 4 ≤ (1 / 0.935 : ℝ) ^ 4 := by gcongr
    have h4 : (Real.exp 0.065) ^ 4 = Real.exp 0.26 := by
      rw [← exp_natCast_mul]
      norm_num
    linarith [(by norm_num : (1 / 0.935 : ℝ) ^ 4 < 1.3133)]
  have hlog : (0.26 : ℝ) < Real.log (Real.tanh π + π⁻¹) := by
    rw [← Real.log_exp 0.26]
    exact Real.log_lt_log (Real.exp_pos _) (hexp026.trans hsum_gt)
  linarith

/-- Upper numerical bound `(1 / 2) * Real.log (Real.tanh π + π⁻¹) < 0.14`. -/
theorem half_log_tanh_pi_add_pi_inv_lt :
    (1 / 2) * Real.log (Real.tanh π + π⁻¹) < (0.14 : ℝ) := by
  have hpi_gt : (3.1415 : ℝ) < π := Real.pi_gt_d4
  have htanh_lt : Real.tanh π < 1 := by
    rw [Real.tanh_eq_sinh_div_cosh, div_lt_one (Real.cosh_pos π), Real.sinh_eq, Real.cosh_eq]
    linarith [Real.exp_pos (-π)]
  have hpi_inv : π⁻¹ < (1 / 3.1415 : ℝ) := by
    rw [one_div]
    exact inv_strictAnti₀ (by norm_num) hpi_gt
  have hsum_lt : Real.tanh π + π⁻¹ < (1.3184 : ℝ) := by
    have : (1 : ℝ) + 1 / 3.1415 < 1.3184 := by norm_num
    linarith
  have hsum_pos : 0 < Real.tanh π + π⁻¹ := by
    have htanh_nonneg : 0 ≤ Real.tanh π := by
      rw [Real.tanh_eq_sinh_div_cosh]
      have hsinh : 0 ≤ Real.sinh π := by
        rw [Real.sinh_eq]
        have h1 : Real.exp (-π) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [Real.pi_pos])
        have h2 : 1 ≤ Real.exp π := Real.one_le_exp Real.pi_pos.le
        linarith
      exact div_nonneg hsinh (Real.cosh_pos π).le
    have hinv_pos : 0 < π⁻¹ := inv_pos.mpr Real.pi_pos
    linarith
  -- Lower bound on `exp 0.28` via `(1 + 0.0175) ^ 16 ≤ exp 0.28`
  have hexp028 : (1.3184 : ℝ) < Real.exp 0.28 := by
    have h1 : (1.0175 : ℝ) ≤ Real.exp 0.0175 := by
      linarith [Real.add_one_le_exp 0.0175]
    have hpow : (1.0175 : ℝ) ^ 16 ≤ (Real.exp 0.0175) ^ 16 := by gcongr
    have h16 : (Real.exp 0.0175) ^ 16 = Real.exp 0.28 := by
      rw [← exp_natCast_mul]
      norm_num
    linarith [(by norm_num : (1.3184 : ℝ) < (1.0175 : ℝ) ^ 16)]
  have hlog : Real.log (Real.tanh π + π⁻¹) < (0.28 : ℝ) := by
    rw [← Real.log_exp 0.28]
    exact Real.log_lt_log hsum_pos (hsum_lt.trans hexp028)
  linarith

end TanhPiBounds

end Real

/-! ### Part 4: Guarded `Real.negLog`, Concave Half-Log Envelope, & Dual Variational Inequality -/

namespace Real

section NegLogAndEnvelope

/-- The negative part of the logarithm `log⁻ x := log⁺ x⁻¹`, guarded at `0` so `negLog 0 = 0`. -/
def negLog (x : ℝ) : ℝ :=
  posLog x⁻¹

/-- Definitional formula for `Real.negLog`. -/
theorem negLog_def : negLog = fun x ↦ posLog x⁻¹ := by
  ext x
  rw [negLog]

/-- Pointwise evaluation formula for `Real.negLog`. -/
@[grind =]
theorem negLog_apply (x : ℝ) : negLog x = posLog x⁻¹ := by
  rw [negLog]

/-- `Real.negLog` is everywhere nonnegative. -/
theorem negLog_nonneg (x : ℝ) : 0 ≤ negLog x := by
  rw [negLog_apply]
  exact posLog_nonneg

/-- `Real.negLog 0 = 0`. -/
@[simp]
theorem negLog_zero : negLog 0 = 0 := by
  simp [negLog]

/-- `Real.negLog 1 = 0`. -/
@[simp]
theorem negLog_one : negLog 1 = 0 := by
  simp [negLog]

/-- Involution `negLog x⁻¹ = posLog x`. -/
@[simp]
theorem negLog_inv (x : ℝ) : negLog x⁻¹ = posLog x := by
  rw [negLog_apply, inv_inv]

/-- `Real.negLog` is an even function. -/
@[simp]
theorem negLog_neg (x : ℝ) : negLog (-x) = negLog x := by
  rw [negLog_apply, negLog_apply, inv_neg, posLog_neg]

/-- `Real.negLog |x| = Real.negLog x`. -/
@[simp]
theorem negLog_abs (x : ℝ) : negLog |x| = negLog x := by
  rw [negLog_apply, negLog_apply, ← abs_inv, posLog_abs]

/-- Representation `negLog x = max 0 (-log x)` for every `x : ℝ`. -/
theorem negLog_eq_max_neg_log (x : ℝ) : negLog x = max 0 (-log x) := by
  rw [negLog_apply, posLog_apply, log_inv]

/-- For `x > 0`, `negLog x = -log (min 1 x)`. -/
theorem negLog_of_pos {x : ℝ} (hx : 0 < x) : negLog x = -log (min 1 x) := by
  rw [negLog_eq_max_neg_log]
  rcases le_or_gt x 1 with hx1 | hx1
  · rw [min_eq_right hx1, max_eq_right (neg_nonneg.mpr (log_nonpos hx.le hx1))]
  · rw [min_eq_left hx1.le, log_one, neg_zero,
      max_eq_left (neg_nonpos.mpr (log_nonneg hx1.le))]

/-- Characterization `negLog x = 0 ↔ x = 0 ∨ 1 ≤ |x|`. -/
theorem negLog_eq_zero_iff (x : ℝ) : negLog x = 0 ↔ x = 0 ∨ 1 ≤ |x| := by
  rw [negLog_apply, posLog_eq_zero_iff, abs_inv]
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · have hpos : 0 < |x| := abs_pos.mpr hx
    simp only [hx, false_or]
    exact inv_le_one₀ hpos

/-- Decomposition `log |x| = posLog x - negLog x` for every `x : ℝ`. -/
theorem log_abs_eq_posLog_sub_negLog (x : ℝ) :
    log |x| = posLog x - negLog x := by
  rw [negLog_apply, posLog_sub_posLog_inv, log_abs]

/-- Continuity of `Real.negLog` on `(0, ∞)` (or away from `0`). -/
theorem continuousAt_negLog {x : ℝ} (hx : x ≠ 0) : ContinuousAt negLog x := by
  rw [negLog_def]
  exact continuous_posLog.continuousAt.comp (continuousAt_inv₀ hx)

/-- Measurability of `Real.negLog`. -/
@[fun_prop]
theorem measurable_negLog : Measurable negLog := by
  rw [negLog_def]
  exact continuous_posLog.measurable.comp measurable_inv

/-- The least concave majorant of `u ↦ (1 / 2) * posLog u` on `[0, ∞)`:
`max 0 u / (2 * exp 1)` for `u ≤ exp 1` and `log u / 2` for `exp 1 < u`. -/
def halfPosLogEnvelope (u : ℝ) : ℝ :=
  if u ≤ exp 1 then max 0 u / (2 * exp 1) else log u / 2

/-- Definitional formula for `Real.halfPosLogEnvelope`. -/
theorem halfPosLogEnvelope_def :
    halfPosLogEnvelope = fun u ↦ if u ≤ exp 1 then max 0 u / (2 * exp 1) else log u / 2 := by
  ext u
  rw [halfPosLogEnvelope]

/-- Pointwise evaluation formula for `Real.halfPosLogEnvelope`. -/
@[grind =]
theorem halfPosLogEnvelope_apply (u : ℝ) :
    halfPosLogEnvelope u = if u ≤ exp 1 then max 0 u / (2 * exp 1) else log u / 2 := by
  rw [halfPosLogEnvelope]

/-- At `0`, `halfPosLogEnvelope 0 = 0`. -/
@[simp]
theorem halfPosLogEnvelope_zero : halfPosLogEnvelope 0 = 0 := by
  rw [halfPosLogEnvelope_apply, ite_eq_left_iff.mpr (fun h ↦ (h (exp_pos 1).le).elim)]
  simp

/-- For `u ≥ exp 1`, `halfPosLogEnvelope u = log u / 2`. -/
theorem halfPosLogEnvelope_of_exp_one_le {u : ℝ} (hu : exp 1 ≤ u) :
    halfPosLogEnvelope u = log u / 2 := by
  rw [halfPosLogEnvelope_apply]
  split_ifs with hle
  · have heq : u = exp 1 := le_antisymm hle hu
    subst heq
    rw [max_eq_right (exp_pos 1).le, log_exp]
    have he_ne : exp 1 ≠ 0 := (exp_pos 1).ne'
    field_simp [he_ne]
  · rfl

/-- `halfPosLogEnvelope` is nonnegative everywhere. -/
theorem halfPosLogEnvelope_nonneg (u : ℝ) : 0 ≤ halfPosLogEnvelope u := by
  rw [halfPosLogEnvelope_apply]
  split_ifs with hle
  · exact div_nonneg (le_max_left 0 u) (by positivity)
  · push Not at hle
    have hu1 : 1 ≤ u := (one_le_exp zero_le_one).trans hle.le
    exact div_nonneg (log_nonneg hu1) zero_le_two

/-- Supporting-tangent representation: for `u ≥ 0` and `v ≥ exp 1`,
`halfPosLogEnvelope u ≤ log v / 2 + (u - v) / (2 * v)`. -/
private lemma halfPosLogEnvelope_le_tangent {u v : ℝ} (hu : 0 ≤ u) (hv : exp 1 ≤ v) :
    halfPosLogEnvelope u ≤ log v / 2 + (u - v) / (2 * v) := by
  have hv_pos : 0 < v := (exp_pos 1).trans_le hv
  have he_pos : 0 < exp 1 := exp_pos 1
  rw [halfPosLogEnvelope_apply]
  split_ifs with hle
  · rw [max_eq_right hu]
    have hlog_ve : 1 - exp 1 / v ≤ log v - 1 := by
      have h1 : log (exp 1 / v) ≤ exp 1 / v - 1 := log_le_sub_one_of_pos (div_pos he_pos hv_pos)
      rw [log_div he_pos.ne' hv_pos.ne', log_exp] at h1
      linarith
    have hslope : 0 ≤ (exp 1)⁻¹ - v⁻¹ := sub_nonneg.mpr (inv_anti₀ he_pos hv)
    have hmul : ((exp 1)⁻¹ - v⁻¹) * u ≤ ((exp 1)⁻¹ - v⁻¹) * exp 1 :=
      mul_le_mul_of_nonneg_left hle hslope
    have hmul_eq : ((exp 1)⁻¹ - v⁻¹) * exp 1 = 1 - exp 1 / v := by
      field_simp [he_pos.ne', hv_pos.ne']
    have hkey : u / exp 1 - u / v ≤ log v - 1 := by
      have h2 : ((exp 1)⁻¹ - v⁻¹) * u = u / exp 1 - u / v := by ring
      linarith
    have hgoal : u / (2 * exp 1) - (log v / 2 + (u - v) / (2 * v)) =
        (u / exp 1 - u / v - (log v - 1)) / 2 := by
      field_simp [he_pos.ne', hv_pos.ne']
      ring
    linarith
  · push Not at hle
    have hu_pos : 0 < u := he_pos.trans hle
    have h1 : log (u / v) ≤ u / v - 1 := log_le_sub_one_of_pos (div_pos hu_pos hv_pos)
    rw [log_div hu_pos.ne' hv_pos.ne'] at h1
    have hgoal : log u / 2 - (log v / 2 + (u - v) / (2 * v)) =
        (log u - log v - (u / v - 1)) / 2 := by
      field_simp [hv_pos.ne']
      ring
    linarith

/-- For every `u ≥ 0`, `halfPosLogEnvelope u` attains equality in `halfPosLogEnvelope_le_tangent`
at `v = max (exp 1) u`. -/
private lemma halfPosLogEnvelope_eq_tangent {u : ℝ} (hu : 0 ≤ u) :
    ∃ v : ℝ, exp 1 ≤ v ∧ halfPosLogEnvelope u = log v / 2 + (u - v) / (2 * v) := by
  by_cases hle : u ≤ exp 1
  · refine ⟨exp 1, le_rfl, ?_⟩
    rw [halfPosLogEnvelope_apply, ite_eq_left_iff.mpr (fun h ↦ (h hle).elim),
      max_eq_right hu, log_exp]
    have he_ne : exp 1 ≠ 0 := (exp_pos 1).ne'
    field_simp [he_ne]
    ring
  · push Not at hle
    refine ⟨u, hle.le, ?_⟩
    rw [halfPosLogEnvelope_of_exp_one_le hle.le, sub_self, zero_div, add_zero]

/-- `Real.halfPosLogEnvelope` is concave on `[0, ∞)`. -/
theorem concaveOn_halfPosLogEnvelope : ConcaveOn ℝ (Set.Ici 0) halfPosLogEnvelope := by
  refine ⟨convex_Ici 0, ?_⟩
  intro x hx y hy a b ha hb hab
  have hcomb_nonneg : 0 ≤ a * x + b * y := add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)
  obtain ⟨v, hv, hveq⟩ := halfPosLogEnvelope_eq_tangent hcomb_nonneg
  have hv_pos : 0 < v := (exp_pos 1).trans_le hv
  have hx_le := halfPosLogEnvelope_le_tangent hx hv
  have hy_le := halfPosLogEnvelope_le_tangent hy hv
  calc a • halfPosLogEnvelope x + b • halfPosLogEnvelope y
      = a * halfPosLogEnvelope x + b * halfPosLogEnvelope y := by simp [smul_eq_mul]
    _ ≤ a * (log v / 2 + (x - v) / (2 * v)) + b * (log v / 2 + (y - v) / (2 * v)) :=
        add_le_add (mul_le_mul_of_nonneg_left hx_le ha) (mul_le_mul_of_nonneg_left hy_le hb)
    _ = log v / 2 + (a * x + b * y - v) / (2 * v) := by
        have hv2 : 2 * v ≠ 0 := by positivity
        field_simp [hv2]
        linear_combination (v * log v - v) * hab
    _ = halfPosLogEnvelope (a • x + b • y) := by
        simp only [smul_eq_mul, hveq]

/-- `Real.halfPosLogEnvelope` is monotone on `ℝ`. -/
theorem monotone_halfPosLogEnvelope : Monotone halfPosLogEnvelope := by
  intro x y hxy
  by_cases hy : y ≤ exp 1
  · have hx : x ≤ exp 1 := hxy.trans hy
    rw [halfPosLogEnvelope_apply, halfPosLogEnvelope_apply,
      ite_eq_left_iff.mpr (fun h ↦ (h hx).elim), ite_eq_left_iff.mpr (fun h ↦ (h hy).elim)]
    exact div_le_div_of_nonneg_right (max_le_max_left 0 hxy) (by positivity)
  · push Not at hy
    by_cases hx : x ≤ exp 1
    · calc halfPosLogEnvelope x ≤ halfPosLogEnvelope (exp 1) := by
            rw [halfPosLogEnvelope_apply, halfPosLogEnvelope_apply,
              ite_eq_left_iff.mpr (fun h ↦ (h hx).elim),
              ite_eq_left_iff.mpr (fun h ↦ (h le_rfl).elim)]
            exact div_le_div_of_nonneg_right (max_le_max_left 0 hx) (by positivity)
        _ = log (exp 1) / 2 := halfPosLogEnvelope_of_exp_one_le le_rfl
        _ ≤ log y / 2 := by
            refine div_le_div_of_nonneg_right ?_ zero_le_two
            exact log_le_log (exp_pos 1) hy.le
        _ = halfPosLogEnvelope y := (halfPosLogEnvelope_of_exp_one_le hy.le).symm
    · push Not at hx
      rw [halfPosLogEnvelope_of_exp_one_le hx.le, halfPosLogEnvelope_of_exp_one_le hy.le]
      refine div_le_div_of_nonneg_right ?_ zero_le_two
      exact log_le_log ((exp_pos 1).trans hx) hxy

/-- `Real.halfPosLogEnvelope` is continuous on `ℝ`. -/
@[fun_prop]
theorem continuous_halfPosLogEnvelope : Continuous halfPosLogEnvelope := by
  rw [halfPosLogEnvelope_def]
  refine continuous_if ?_ ((continuous_const.max continuous_id).div_const _).continuousOn ?_
  · intro u hu
    have hue : u = exp 1 := by
      have hfr : frontier {x : ℝ | x ≤ exp 1} = {exp 1} := frontier_Iic
      simpa [hfr] using hu
    subst hue
    rw [max_eq_right (exp_pos 1).le, log_exp]
    have he_ne : exp 1 ≠ 0 := (exp_pos 1).ne'
    field_simp [he_ne]
  · refine (continuousOn_log.mono ?_).div_const 2
    intro u hu
    have hset : {x : ℝ | ¬x ≤ exp 1} = Set.Ioi (exp 1) := by ext x; simp
    rw [hset, closure_Ioi] at hu
    exact ((exp_pos 1).trans_le hu).ne'

/-- Majorant property on `[0, ∞)`: `(1 / 2) * posLog u ≤ halfPosLogEnvelope u` for `u ≥ 0`. -/
theorem half_mul_posLog_le_halfPosLogEnvelope {u : ℝ} (hu : 0 ≤ u) :
    (1 / 2) * posLog u ≤ halfPosLogEnvelope u := by
  rcases le_or_gt u 1 with hu1 | hu1
  · have h0 : posLog u = 0 := (posLog_eq_zero_iff u).mpr (by rw [abs_of_nonneg hu]; exact hu1)
    rw [h0, mul_zero]
    exact halfPosLogEnvelope_nonneg u
  · have hu_pos : 0 < u := zero_lt_one.trans hu1
    have hlog : posLog u = log u := posLog_eq_log (by rw [abs_of_pos hu_pos]; exact hu1.le)
    rw [hlog, halfPosLogEnvelope_apply]
    split_ifs with hle
    · rw [max_eq_right hu]
      have h1 : log (u / exp 1) ≤ u / exp 1 - 1 :=
        log_le_sub_one_of_pos (div_pos hu_pos (exp_pos 1))
      rw [log_div hu_pos.ne' (exp_pos 1).ne', log_exp] at h1
      have hdiv : u / exp 1 / 2 = u / (2 * exp 1) := by ring
      linarith
    · ring_nf
      exact le_rfl

/-- Equivalent square-form majorant: `posLog w ≤ halfPosLogEnvelope (w ^ 2)` for every `w : ℝ`. -/
theorem posLog_le_halfPosLogEnvelope_sq (w : ℝ) :
    posLog w ≤ halfPosLogEnvelope (w ^ 2) := by
  have h := half_mul_posLog_le_halfPosLogEnvelope (sq_nonneg w)
  rw [posLog_pow 2 w] at h
  linarith

/-- Equivalent `sqrt`-form majorant: `posLog (sqrt u) ≤ halfPosLogEnvelope u` for `u ≥ 0`. -/
theorem posLog_sqrt_le_halfPosLogEnvelope {u : ℝ} (hu : 0 ≤ u) :
    posLog (sqrt u) ≤ halfPosLogEnvelope u := by
  have h := posLog_le_halfPosLogEnvelope_sq (sqrt u)
  rwa [sq_sqrt hu] at h

/-- Linear growth bound `halfPosLogEnvelope u ≤ u / (2 * exp 1)` for `u ≥ 0`. -/
theorem halfPosLogEnvelope_le_div_two_exp {u : ℝ} (hu : 0 ≤ u) :
    halfPosLogEnvelope u ≤ u / (2 * exp 1) := by
  have h := halfPosLogEnvelope_le_tangent hu (le_rfl : exp 1 ≤ exp 1)
  rw [log_exp] at h
  have hident : (1 : ℝ) / 2 + (u - exp 1) / (2 * exp 1) = u / (2 * exp 1) := by
    have he : exp 1 ≠ 0 := (exp_pos 1).ne'
    field_simp [he]
    ring
  linarith

/-- Additive bound `halfPosLogEnvelope u ≤ max 0 (log u / 2) + 1 / 2` for all `u ≥ 0`. -/
theorem halfPosLogEnvelope_le_max_add_half {u : ℝ} (hu : 0 ≤ u) :
    halfPosLogEnvelope u ≤ max 0 (log u / 2) + 1 / 2 := by
  rw [halfPosLogEnvelope_apply]
  split_ifs with hle
  · rw [max_eq_right hu]
    have h1 : u / (2 * exp 1) ≤ 1 / 2 := by
      have he : 0 < exp 1 := exp_pos 1
      rw [div_le_div_iff₀ (by positivity) two_pos]
      linarith
    linarith [le_max_left (0 : ℝ) (log u / 2)]
  · linarith [le_max_right (0 : ℝ) (log u / 2)]

/-- **Probability-measure Jensen inequality for `posLog ‖F ω‖`.**
For any probability measure `μ` and any `F : Ω → E` whose squared norm is `μ`-integrable,
`posLog ‖F ·‖` is `μ`-integrable and
`∫ ω, posLog ‖F ω‖ ∂μ ≤ halfPosLogEnvelope (∫ ω, ‖F ω‖ ^ 2 ∂μ)`. -/
theorem integral_posLog_norm_le_halfPosLogEnvelope {Ω E : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] [SeminormedAddCommGroup E]
    {F : Ω → E} (hF2 : Integrable (fun ω ↦ ‖F ω‖ ^ 2) μ) :
    Integrable (fun ω ↦ posLog ‖F ω‖) μ ∧
      ∫ ω, posLog ‖F ω‖ ∂μ ≤ halfPosLogEnvelope (∫ ω, ‖F ω‖ ^ 2 ∂μ) := by
  have hmeas_sq : AEStronglyMeasurable (fun ω ↦ ‖F ω‖ ^ 2) μ := hF2.aestronglyMeasurable
  have hmeas_norm : AEStronglyMeasurable (fun ω ↦ ‖F ω‖) μ := by
    have hsqrt := Real.continuous_sqrt.comp_aestronglyMeasurable hmeas_sq
    refine hsqrt.congr (.of_forall fun ω ↦ ?_)
    exact Real.sqrt_sq (norm_nonneg _)
  have hint_posLog : Integrable (fun ω ↦ posLog ‖F ω‖) μ := by
    refine (hF2.div_const (2 * exp 1)).mono'
      (continuous_posLog.comp_aestronglyMeasurable hmeas_norm) ?_
    filter_upwards with ω
    rw [Real.norm_of_nonneg posLog_nonneg]
    exact (posLog_le_halfPosLogEnvelope_sq ‖F ω‖).trans
      (halfPosLogEnvelope_le_div_two_exp (sq_nonneg _))
  have hint_env : Integrable (halfPosLogEnvelope ∘ fun ω ↦ ‖F ω‖ ^ 2) μ := by
    refine (hF2.div_const (2 * exp 1)).mono'
      (continuous_halfPosLogEnvelope.comp_aestronglyMeasurable hmeas_sq) ?_
    filter_upwards with ω
    rw [Function.comp_apply, Real.norm_of_nonneg (halfPosLogEnvelope_nonneg _)]
    exact halfPosLogEnvelope_le_div_two_exp (sq_nonneg _)
  refine ⟨hint_posLog, ?_⟩
  have hmono : ∫ ω, posLog ‖F ω‖ ∂μ ≤ ∫ ω, halfPosLogEnvelope (‖F ω‖ ^ 2) ∂μ :=
    integral_mono hint_posLog hint_env fun ω ↦ posLog_le_halfPosLogEnvelope_sq ‖F ω‖
  have hjensen := concaveOn_halfPosLogEnvelope.le_map_integral
    continuous_halfPosLogEnvelope.continuousOn isClosed_Ici
    (.of_forall fun ω ↦ sq_nonneg ‖F ω‖) hF2 hint_env
  exact hmono.trans hjensen

/-- Pointwise Legendre--Fenchel inequality
`a * u - b * exp (2 * u) ≤ (a / 2) * log (a / (2 * b)) - a / 2` for `a > 0`, `b > 0`, `u : ℝ`. -/
private lemma mul_sub_exp_two_mul_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (u : ℝ) :
    a * u - b * exp (2 * u) ≤ (a / 2) * log (a / (2 * b)) - a / 2 := by
  let t : ℝ := (2 * b / a) * exp (2 * u)
  have ht_pos : 0 < t := by positivity
  have hlog_t : log t ≤ t - 1 := log_le_sub_one_of_pos ht_pos
  have hlog_eq : log t = log (2 * b / a) + 2 * u := by
    dsimp only [t]
    rw [log_mul (by positivity) (exp_pos _).ne', log_exp]
  have hlog_inv : log (2 * b / a) = -log (a / (2 * b)) := by
    rw [← log_inv, inv_div]
  have ht_mul : (a / 2) * t = b * exp (2 * u) := by
    dsimp only [t]
    field_simp [ha.ne']
  have hmul := mul_le_mul_of_nonneg_left hlog_t (by positivity : 0 ≤ a / 2)
  rw [hlog_eq, hlog_inv, mul_sub, mul_one, ht_mul] at hmul
  linarith

/-- **General dual variational inequality for `posLog`.**
For any probability measure `μ`, any `w : Ω → ℝ` with `w ≥ 0`, `w ≠ᵐ[μ] 0`, `w ^ 2` and
`log ∘ w` integrable, and any `b > 0`, `c ≥ 0`,
`∫ ω, posLog (w ω) ∂μ ≤ max (((1 + c) / 2) * log ((1 + c) / (2 * b)) - (1 + c) / 2)
  ((c / 2) * log (c / (2 * b)) - c / 2) + b * ∫ ω, (w ω) ^ 2 ∂μ - c * ∫ ω, log (w ω) ∂μ`. -/
theorem integral_posLog_le_dual_variational {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {w : Ω → ℝ} (hw_nonneg : ∀ ω, 0 ≤ w ω) (hw_ne : ∀ᵐ ω ∂μ, w ω ≠ 0)
    (hw2 : Integrable (fun ω ↦ (w ω) ^ 2) μ)
    (hwlog : Integrable (fun ω ↦ log (w ω)) μ)
    {b c : ℝ} (hb : 0 < b) (hc : 0 ≤ c) :
    ∫ ω, posLog (w ω) ∂μ ≤
      max (((1 + c) / 2) * log ((1 + c) / (2 * b)) - (1 + c) / 2)
        ((c / 2) * log (c / (2 * b)) - c / 2) +
        b * ∫ ω, (w ω) ^ 2 ∂μ - c * ∫ ω, log (w ω) ∂μ := by
  let A : ℝ := max (((1 + c) / 2) * log ((1 + c) / (2 * b)) - (1 + c) / 2)
    ((c / 2) * log (c / (2 * b)) - c / 2)
  have hw2_norm : Integrable (fun ω ↦ ‖w ω‖ ^ 2) μ := by
    simpa only [Real.norm_eq_abs, sq_abs] using hw2
  have hint_pos : Integrable (fun ω ↦ posLog (w ω)) μ := by
    refine (integral_posLog_norm_le_halfPosLogEnvelope hw2_norm).1.congr (.of_forall fun ω ↦ ?_)
    dsimp only
    rw [Real.norm_eq_abs, posLog_abs]
  have hae : ∀ᵐ ω ∂μ, posLog (w ω) ≤ A + b * (w ω) ^ 2 - c * log (w ω) := by
    filter_upwards [hw_ne] with ω hne
    have hw_pos : 0 < w ω := lt_of_le_of_ne (hw_nonneg ω) hne.symm
    let u : ℝ := log (w ω)
    have hwu : w ω = exp u := (exp_log hw_pos).symm
    have hw2u : (w ω) ^ 2 = exp (2 * u) := by rw [hwu, sq, ← exp_add, two_mul]
    rcases le_or_gt 0 u with hu | hu
    · rw [posLog_apply, max_eq_right hu, hw2u]
      have h1 := mul_sub_exp_two_mul_le (by linarith : 0 < 1 + c) hb u
      linarith [le_max_left (((1 + c) / 2) * log ((1 + c) / (2 * b)) - (1 + c) / 2)
        ((c / 2) * log (c / (2 * b)) - c / 2)]
    · rw [posLog_apply, max_eq_left hu.le, hw2u]
      rcases eq_or_lt_of_le hc with rfl | hc_pos
      · have hleA : (0 : ℝ) ≤ A := by
          dsimp only [A]
          simp only [zero_div, zero_mul, sub_zero, le_max_iff, le_refl, or_true]
        have hexp_pos : 0 < b * exp (2 * u) := by positivity
        linarith
      · have h2 := mul_sub_exp_two_mul_le hc_pos hb u
        linarith [le_max_right (((1 + c) / 2) * log ((1 + c) / (2 * b)) - (1 + c) / 2)
          ((c / 2) * log (c / (2 * b)) - c / 2)]
  have hint_rhs : Integrable (fun ω ↦ A + b * (w ω) ^ 2 - c * log (w ω)) μ :=
    ((integrable_const A).add (hw2.const_mul b)).sub (hwlog.const_mul c)
  calc ∫ ω, posLog (w ω) ∂μ
      ≤ ∫ ω, (A + b * (w ω) ^ 2 - c * log (w ω)) ∂μ := integral_mono_ae hint_pos hint_rhs hae
    _ = ∫ ω, (A + b * (w ω) ^ 2) ∂μ - ∫ ω, c * log (w ω) ∂μ :=
        integral_sub ((integrable_const A).add (hw2.const_mul b)) (hwlog.const_mul c)
    _ = (∫ _ : Ω, A ∂μ + ∫ ω, b * (w ω) ^ 2 ∂μ) - c * ∫ ω, log (w ω) ∂μ := by
        rw [integral_add (integrable_const A) (hw2.const_mul b),
          integral_const_mul c (fun ω ↦ log (w ω))]
    _ = A + b * ∫ ω, (w ω) ^ 2 ∂μ - c * ∫ ω, log (w ω) ∂μ := by
        rw [integral_const, probReal_univ, one_smul, integral_const_mul]

/-- Compound-interest upper bound on `exp t`: if `t < n` and `(1 - t / n)⁻¹ ^ n ≤ y`, then
`t ≤ log y`. -/
private lemma le_log_of_inv_sub_pow_le {t y : ℝ} (n : ℕ) (hn : 0 < n)
    (htn : t < n) (hy : ((1 - t / n)⁻¹) ^ n ≤ y) :
    t ≤ log y := by
  have hsub_pos : 0 < 1 - t / n := by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    linarith [(div_lt_one hn_pos).mpr htn]
  have hexp_neg : 1 - t / n ≤ exp (-(t / n)) := by linarith [add_one_le_exp (-(t / n))]
  have hexp_step : exp (t / n) ≤ (1 - t / n)⁻¹ := by
    rw [exp_neg] at hexp_neg
    exact (le_inv_comm₀ (exp_pos _) hsub_pos).mpr hexp_neg
  have hpow : (exp (t / n)) ^ n ≤ ((1 - t / n)⁻¹) ^ n :=
    pow_le_pow_left₀ (exp_pos _).le hexp_step n
  have hexp_t : (exp (t / n)) ^ n = exp t := by
    rw [← exp_natCast_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne')]
  have hexp_le : exp t ≤ y := (hexp_t ▸ hpow).trans hy
  have := log_le_log (exp_pos t) hexp_le
  rwa [log_exp] at this

/-- Convexity helper: on `[a, b] ⊆ (0, ∞)`, `c * x - (1 / 2) * log x` is bounded by its endpoint
values. -/
private lemma mul_sub_half_log_le_max_endpoints {a b c x : ℝ}
    (ha : 0 < a) (hax : a ≤ x) (hxb : x ≤ b) :
    c * x - (1 / 2) * log x ≤ max (c * a - (1 / 2) * log a) (c * b - (1 / 2) * log b) := by
  rcases eq_or_lt_of_le (hax.trans hxb) with rfl | hab
  · obtain rfl : x = a := le_antisymm hxb hax
    exact le_max_left _ _
  · let t : ℝ := (b - x) / (b - a)
    let s : ℝ := (x - a) / (b - a)
    have hba : 0 < b - a := sub_pos.mpr hab
    have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hxb) hba.le
    have hs : 0 ≤ s := div_nonneg (sub_nonneg.mpr hax) hba.le
    have hts : t + s = 1 := by dsimp only [t, s]; field_simp [hba.ne']; ring
    have hx_comb : t * a + s * b = x := by dsimp only [t, s]; field_simp [hba.ne']; ring
    have hlog_conc : t * log a + s * log b ≤ log x := by
      simpa only [smul_eq_mul, hx_comb] using
        strictConcaveOn_log_Ioi.concaveOn.2 ha (ha.trans hab) ht hs hts
    let M := max (c * a - (1 / 2) * log a) (c * b - (1 / 2) * log b)
    calc c * x - (1 / 2) * log x
        ≤ c * (t * a + s * b) - (1 / 2) * (t * log a + s * log b) := by rw [hx_comb]; linarith
      _ = t * (c * a - (1 / 2) * log a) + s * (c * b - (1 / 2) * log b) := by ring
      _ ≤ t * M + s * M := add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ht)
          (mul_le_mul_of_nonneg_left (le_max_right _ _) hs)
      _ = M := by linear_combination M * hts

/-- **Explicit dual variational inequality for zero-normalized Hardy functions.**
For any probability measure `μ` and any `w : Ω → ℝ` with `w ≥ 0`, `w ≠ᵐ[μ] 0`, `w ^ 2` and
`log ∘ w` integrable, if `1 ≤ M₂`, `∫ ω, (w ω) ^ 2 ∂μ ≤ M₂`, and `m₀ ≤ ∫ ω, log (w ω) ∂μ` with
`m₀ ≤ 0`, then
`∫ ω, posLog (w ω) ∂μ ≤ (1 / 2) * log M₂ + 1 / 12 - (2 / 5) * m₀`. -/
theorem integral_posLog_le_half_log_add_one_twelfth {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {w : Ω → ℝ} (hw_nonneg : ∀ ω, 0 ≤ w ω) (hw_ne : ∀ᵐ ω ∂μ, w ω ≠ 0)
    (hw2 : Integrable (fun ω ↦ (w ω) ^ 2) μ)
    (hwlog : Integrable (fun ω ↦ log (w ω)) μ)
    {M₂ m₀ : ℝ} (hM₂_ge : 1 ≤ M₂) (hw2_le : ∫ ω, (w ω) ^ 2 ∂μ ≤ M₂)
    (hm₀_le : m₀ ≤ ∫ ω, log (w ω) ∂μ) (hm₀_nonpos : m₀ ≤ 0) :
    ∫ ω, posLog (w ω) ∂μ ≤ (1 / 2) * log M₂ + 1 / 12 - (2 / 5) * m₀ := by
  have hlog65 : (2 / 11 : ℝ) ≤ log (6 / 5) :=
    le_log_of_inv_sub_pow_le 64 (by norm_num) (by norm_num) (by norm_num)
  have hlog3625 : (4 / 11 : ℝ) ≤ log (36 / 25) := by
    have hsq : (36 / 25 : ℝ) = (6 / 5) ^ 2 := by norm_num
    rw [hsq, log_pow]
    push_cast
    linarith
  rcases le_or_gt (36 / 25 : ℝ) M₂ with hM_large | hM_small
  · have hw2_norm : Integrable (fun ω ↦ ‖w ω‖ ^ 2) μ := by
      simpa only [Real.norm_eq_abs, sq_abs] using hw2
    have henv := (integral_posLog_norm_le_halfPosLogEnvelope hw2_norm).2
    have hlhs_eq : ∫ ω, posLog (w ω) ∂μ = ∫ ω, posLog ‖w ω‖ ∂μ :=
      integral_congr_ae (.of_forall fun ω ↦ by dsimp only; rw [Real.norm_eq_abs, posLog_abs])
    have hint_eq : ∫ ω, ‖w ω‖ ^ 2 ∂μ = ∫ ω, (w ω) ^ 2 ∂μ :=
      integral_congr_ae (.of_forall fun ω ↦ by dsimp only; rw [Real.norm_eq_abs, sq_abs])
    rw [← hlhs_eq, hint_eq] at henv
    have hbase : ∫ ω, posLog (w ω) ∂μ ≤ halfPosLogEnvelope M₂ :=
      henv.trans (monotone_halfPosLogEnvelope hw2_le)
    suffices hgap : halfPosLogEnvelope M₂ ≤ (1 / 2) * log M₂ + 1 / 12 by linarith
    rcases le_or_gt M₂ (exp 1) with hMe | hMe
    · rw [halfPosLogEnvelope_apply, ite_eq_left_iff.mpr (fun h ↦ (h hMe).elim),
        max_eq_right (by linarith)]
      have hconv := mul_sub_half_log_le_max_endpoints (by norm_num : (0 : ℝ) < 36 / 25)
        hM_large hMe (c := (2 * exp 1)⁻¹)
      have hend1 : (2 * exp 1)⁻¹ * (36 / 25) - (1 / 2) * log (36 / 25) ≤ 1 / 12 := by
        have hinv : (2 * exp 1)⁻¹ < (2 * 2.71828 : ℝ)⁻¹ :=
          inv_strictAnti₀ (by norm_num) (by linarith [exp_one_gt_d9])
        have h1 : (2 * exp 1)⁻¹ * (36 / 25) < (2 * 2.71828 : ℝ)⁻¹ * (36 / 25) := by nlinarith
        linarith [(by norm_num : (2 * 2.71828 : ℝ)⁻¹ * (36 / 25) - (1 / 2) * (4 / 11) < 1 / 12)]
      have hend2 : (2 * exp 1)⁻¹ * exp 1 - (1 / 2) * log (exp 1) ≤ 1 / 12 := by
        rw [log_exp]
        have h2 : (2 * exp 1)⁻¹ * exp 1 = 1 / 2 := by field_simp [(exp_pos 1).ne']
        linarith
      have hmax := max_le hend1 hend2
      have hrew : M₂ / (2 * exp 1) = (2 * exp 1)⁻¹ * M₂ := by ring
      linarith
    · rw [halfPosLogEnvelope_of_exp_one_le hMe.le]
      linarith
  · have hdual := integral_posLog_le_dual_variational hw_nonneg hw_ne hw2 hwlog
      (b := 5 / 12) (c := 2 / 5) (by norm_num) (by norm_num)
    have hlog4225 : log (42 / 25) < (0.52 : ℝ) := by
      have hsum := sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.52) 5
      have hval : (42 / 25 : ℝ) < ∑ i ∈ Finset.range 5, (0.52 : ℝ) ^ i / ↑(Nat.factorial i) := by
        norm_num [Finset.sum_range_succ, Nat.factorial]
      rw [← log_exp 0.52]
      exact log_lt_log (by norm_num) (hval.trans_le hsum)
    have hlog1225 : log (12 / 25) ≤ -0.68 := by
      have h := le_log_of_inv_sub_pow_le 8 (t := 0.68) (y := 25 / 12)
        (by norm_num) (by norm_num) (by norm_num)
      have hinv : log (12 / 25 : ℝ) = -log (25 / 12 : ℝ) := by
        rw [(by norm_num : (12 / 25 : ℝ) = (25 / 12 : ℝ)⁻¹), log_inv]
      linarith
    have hA_le : max (((1 + (2 / 5 : ℝ)) / 2) * log ((1 + 2 / 5) / (2 * (5 / 12))) -
          (1 + 2 / 5) / 2)
        (((2 / 5 : ℝ) / 2) * log ((2 / 5) / (2 * (5 / 12))) - (2 / 5) / 2) ≤ -0.336 := by
      rw [(by norm_num : ((1 : ℝ) + 2 / 5) / (2 * (5 / 12)) = 42 / 25),
        (by norm_num : (2 / 5 : ℝ) / (2 * (5 / 12)) = 12 / 25)]
      exact max_le (by linarith) (by linarith)
    have hconv := mul_sub_half_log_le_max_endpoints zero_lt_one hM₂_ge hM_small.le (c := 5 / 12)
    have hend1 : (5 / 12 : ℝ) * 1 - (1 / 2) * log 1 ≤ 1 / 12 + 0.336 := by
      rw [log_one]; norm_num
    have hend2 : (5 / 12 : ℝ) * (36 / 25) - (1 / 2) * log (36 / 25) ≤ 1 / 12 + 0.336 := by
      linarith [(by norm_num : (5 / 12 : ℝ) * (36 / 25) - (1 / 2) * (4 / 11) ≤ 1 / 12 + 0.336)]
    have hmax := max_le hend1 hend2
    linarith

end NegLogAndEnvelope

end Real
