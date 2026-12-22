module

public import PaperLib.Probability.GaussianTail.MillsRatio
public import PaperLib.Probability.SteinMethod.NormalEquation.Basic

import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Normal Stein Indicator Solution and Non-Uniform Berry–Esseen Transfer Estimates

This module specializes Charles Stein's canonical normal solution
`ProbabilityTheory.normalSteinSol` to lower-half-line indicator test functions
`h_z := (Set.Iic z).indicator 1` and develops the pointwise calculus, Mills-ratio bounds, and
non-uniform `L²` / Markov / exponential-concentration transfer inequalities needed for
Malliavin–Stein Berry–Esseen estimates across Gaussian, Poisson, and Rademacher functionals:

1. **Indicator Stein solution and canonical derivative**: `ProbabilityTheory.steinIndicatorSol`
   and `ProbabilityTheory.steinIndicatorDeriv`, with closed-form Mills-ratio representations,
   reflection symmetry, continuity and strict positivity of `steinIndicatorSol`, exact
   differential-equation identity `steinIndicatorDeriv z w - w * steinIndicatorSol z w =
   (Set.Iic z).indicator 1 w - Φ(z)` at **every** real point `w : ℝ` (including the kink `w = z`),
   and strict non-differentiability at `w = z`.
2. **Global and half-line regularity bounds**: `|steinIndicatorDeriv z w| < 1`,
   `|w * steinIndicatorSol z w| < 1`, `steinIndicatorSol z w ≤ √(π / 2)`, and Chen–Shao's
   exponential half-line decay `|steinIndicatorDeriv z w| ≤ 2 * exp (-z ^ 2 / 4)` for `w ≤ z / 2`
   (when `z ≥ 0`) and `z / 2 ≤ w` (when `z ≤ 0`).
3. **Random-variable transfer inequalities**: unconditional Stein identity on any probability space,
   unified `L²` decay bounds for `steinIndicatorDeriv z ∘ F` and `steinIndicatorFactor z ∘ F`,
   moment-to-polynomial `(1 + |z|)⁻ᵏ` transfer lemmas under `∫ F ^ (2 * k) ∂P ≤ M`, and
   exponential-concentration transfer bounds.

## Main declarations

* `ProbabilityTheory.steinIndicatorSol`, `ProbabilityTheory.steinIndicatorSol_def`,
  `ProbabilityTheory.steinIndicatorSol_apply`,
  `ProbabilityTheory.steinIndicatorSol_eq_one_sub_cdf_mul_millsRatio`,
  `ProbabilityTheory.steinIndicatorSol_eq_cdf_mul_millsRatio`,
  `ProbabilityTheory.steinIndicatorSol_neg_neg`,
  `ProbabilityTheory.continuous_steinIndicatorSol`,
  `ProbabilityTheory.steinIndicatorSol_le_sqrt_pi_div_two`.
* `ProbabilityTheory.steinIndicatorDeriv`, `ProbabilityTheory.steinIndicatorDeriv_def`,
  `ProbabilityTheory.steinIndicatorDeriv_apply`,
  `ProbabilityTheory.steinIndicatorDeriv_sub_mul_steinIndicatorSol`,
  `ProbabilityTheory.hasDerivAt_steinIndicatorSol_of_lt`,
  `ProbabilityTheory.hasDerivAt_steinIndicatorSol_of_gt`,
  `ProbabilityTheory.not_differentiableAt_steinIndicatorSol_self`,
  `ProbabilityTheory.deriv_steinIndicatorSol_self`,
  `ProbabilityTheory.not_normalSteinOp_steinIndicatorSol_self`.
* `ProbabilityTheory.abs_steinIndicatorDeriv_lt_one`,
  `ProbabilityTheory.abs_mul_steinIndicatorSol_lt_one`,
  `ProbabilityTheory.abs_steinIndicatorDeriv_le_exp_of_nonneg_of_le_half`,
  `ProbabilityTheory.abs_steinIndicatorDeriv_le_exp_of_nonpos_of_half_le`.
* `ProbabilityTheory.steinIndicatorFactor`, `ProbabilityTheory.steinIndicatorDerivMomentConst`,
  `ProbabilityTheory.steinIndicatorFactorMomentConst`,
  `ProbabilityTheory.integral_steinIndicatorDeriv_sub_mul_steinIndicatorSol`,
  `ProbabilityTheory.integral_steinIndicatorDeriv_sq_le`,
  `ProbabilityTheory.integral_mul_steinIndicatorSol_sq_le_of_nonneg`,
  `ProbabilityTheory.integral_mul_steinIndicatorSol_sq_le`,
  `ProbabilityTheory.integral_abs_steinIndicatorDeriv_mul_le`,
  `ProbabilityTheory.integral_abs_steinIndicatorFactor_mul_le`,
  `ProbabilityTheory.integral_abs_mul_steinIndicatorSol_sub_indicator_Iic_mul_le`,
  `ProbabilityTheory.min_one_div_pow_le`, `ProbabilityTheory.exists_min_one_div_pow_le`,
  `ProbabilityTheory.sqrt_integral_steinIndicatorDeriv_sq_le_of_integral_pow_le`,
  `ProbabilityTheory.sqrt_measureReal_ge_half_le_of_integral_pow_le`,
  `ProbabilityTheory.sqrt_integral_mul_steinIndicatorSol_add_tail_le_of_integral_pow_le`,
  `ProbabilityTheory.integral_abs_steinIndicatorDeriv_mul_le_of_integral_pow_le`,
  `ProbabilityTheory.integral_abs_steinIndicatorFactor_mul_le_of_integral_pow_le`,
* `ProbabilityTheory.integral_abs_mul_steinIndicatorSol_sub_indicator_Iic_mul_le_of_integral_pow_le`
  and `ProbabilityTheory.integral_abs_mul_steinIndicatorSol_sub_indicator_Iic_mul_le_of_tail_le`,
  `ProbabilityTheory.integral_abs_steinIndicatorDeriv_mul_le_of_tail_le`,
  `ProbabilityTheory.integral_abs_steinIndicatorFactor_mul_le_of_tail_le`,
  `ProbabilityTheory.integral_abs_steinIndicatorDeriv_mul_le_of_nonneg_of_tail_le`,
  `ProbabilityTheory.integral_abs_steinIndicatorFactor_mul_le_of_nonneg_of_tail_le`,
  `ProbabilityTheory.exists_steinIndicator_gaussianReal_witness`.

## References

* Marius Butzek, Peter Eichelsbacher, *Non-uniform Berry--Esseen bounds for Gaussian, Poisson
  and Rademacher processes*, arXiv:2409.09439 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Real Set
open scoped Topology

namespace ProbabilityTheory

/-! ### 1. Canonical Indicator Stein Solution and Mills-Ratio Representations -/

section IndicatorSolution

/-- The canonical normal Stein solution associated with the half-line indicator
`(Set.Iic z).indicator (1 : ℝ → ℝ)`. -/
def steinIndicatorSol (z : ℝ) : ℝ → ℝ :=
  normalSteinSol ((Set.Iic z).indicator (1 : ℝ → ℝ))

/-- Definitional equation for `steinIndicatorSol`. -/
lemma steinIndicatorSol_def (z : ℝ) :
    steinIndicatorSol z = normalSteinSol ((Set.Iic z).indicator (1 : ℝ → ℝ)) := rfl

/-- Pointwise evaluation of `steinIndicatorSol z` at `w : ℝ`. -/
@[simp, grind =]
theorem steinIndicatorSol_apply (z w : ℝ) :
    steinIndicatorSol z w = normalSteinSol ((Set.Iic z).indicator (1 : ℝ → ℝ)) w := rfl

private lemma gaussianPDFReal_zero_one_ne_zero (w : ℝ) : gaussianPDFReal 0 1 w ≠ 0 :=
  (gaussianPDFReal_pos 0 1 w one_ne_zero).ne'

/-- Every half-line indicator `(Set.Iic z).indicator 1` is integrable under `gaussianReal 0 1`. -/
theorem integrable_indicator_Iic_one_gaussianReal (z : ℝ) :
    Integrable ((Set.Iic z).indicator (1 : ℝ → ℝ)) (gaussianReal 0 1) :=
  (integrable_const (1 : ℝ)).indicator measurableSet_Iic

/-- The standard-normal integral of `(Set.Iic z).indicator 1` equals the standard Gaussian
cumulative distribution function `cdf (gaussianReal 0 1) z`. -/
theorem integral_indicator_Iic_one_gaussianReal (z : ℝ) :
    ∫ u, (Set.Iic z).indicator (1 : ℝ → ℝ) u ∂gaussianReal 0 1 = cdf (gaussianReal 0 1) z := by
  rw [integral_indicator measurableSet_Iic, Pi.one_def, setIntegral_const, smul_eq_mul, mul_one,
    cdf_eq_real]

private lemma setIntegral_Iic_gaussianPDFReal_eq_cdf (w : ℝ) :
    ∫ u in Iic w, gaussianPDFReal 0 1 u = cdf (gaussianReal 0 1) w := by
  rw [TauCeti.Probability.integral_Iic_gaussianPDFReal 0 one_ne_zero w,
    TauCeti.Probability.cdf_gaussianReal_zero_one w]; simp

/-- Closed-form Mills-ratio formula for `steinIndicatorSol z w` when `w ≤ z`. -/
theorem steinIndicatorSol_eq_one_sub_cdf_mul_millsRatio {z w : ℝ} (hw : w ≤ z) :
    steinIndicatorSol z w = (1 - cdf (gaussianReal 0 1) z) * millsRatio (-w) := by
  rw [steinIndicatorSol_apply, normalSteinSol_eq_inv_gaussianPDFReal_mul_integral,
    integral_indicator_Iic_one_gaussianReal]
  have hcongr : ∫ u in Iic w, ((Set.Iic z).indicator (1 : ℝ → ℝ) u - cdf (gaussianReal 0 1) z) *
      gaussianPDFReal 0 1 u =
      ∫ u in Iic w, (1 - cdf (gaussianReal 0 1) z) * gaussianPDFReal 0 1 u := by
    refine setIntegral_congr_fun measurableSet_Iic fun u hu ↦ ?_
    rw [indicator_of_mem (mem_Iic.mpr ((mem_Iic.mp hu).trans hw)), Pi.one_apply]
  rw [hcongr, integral_const_mul, setIntegral_Iic_gaussianPDFReal_eq_cdf,
    millsRatio_def, gaussianQ_eq_cdf_neg, neg_neg, TauCeti.Probability.gaussianPDFReal_zero_neg]
  field_simp [gaussianPDFReal_zero_one_ne_zero w]

/-- Closed-form Mills-ratio formula for `steinIndicatorSol z w` when `z ≤ w`. -/
theorem steinIndicatorSol_eq_cdf_mul_millsRatio {z w : ℝ} (hw : z ≤ w) :
    steinIndicatorSol z w = cdf (gaussianReal 0 1) z * millsRatio w := by
  rw [steinIndicatorSol_apply, normalSteinSol_eq_inv_gaussianPDFReal_mul_integral,
    setIntegral_Iic_sub_integral_gaussianPDFReal_eq_neg_Ioi
      (integrable_indicator_Iic_one_gaussianReal z),
    integral_indicator_Iic_one_gaussianReal]
  have hcongr : ∫ u in Ioi w, ((Set.Iic z).indicator (1 : ℝ → ℝ) u - cdf (gaussianReal 0 1) z) *
      gaussianPDFReal 0 1 u =
      ∫ u in Ioi w, (-cdf (gaussianReal 0 1) z) * gaussianPDFReal 0 1 u := by
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
    have hnot : u ∉ Iic z := by simp only [mem_Iic, not_le]; exact hw.trans_lt (mem_Ioi.mp hu)
    rw [indicator_of_notMem hnot, zero_sub]
  rw [hcongr, integral_const_mul, ← gaussianQ_eq_integral_gaussianPDFReal, millsRatio_def]
  field_simp [gaussianPDFReal_zero_one_ne_zero w]

/-- Classical CDF-over-density formula for `steinIndicatorSol z w` when `w ≤ z`. -/
theorem steinIndicatorSol_eq_of_le {z w : ℝ} (hw : w ≤ z) :
    steinIndicatorSol z w =
      (1 - cdf (gaussianReal 0 1) z) * cdf (gaussianReal 0 1) w / gaussianPDFReal 0 1 w := by
  rw [steinIndicatorSol_eq_one_sub_cdf_mul_millsRatio hw, millsRatio_def, gaussianQ_eq_cdf_neg,
    neg_neg, TauCeti.Probability.gaussianPDFReal_zero_neg]
  ring

/-- Classical CDF-over-density formula for `steinIndicatorSol z w` when `z ≤ w`. -/
theorem steinIndicatorSol_eq_of_ge {z w : ℝ} (hw : z ≤ w) :
    steinIndicatorSol z w =
      cdf (gaussianReal 0 1) z * (1 - cdf (gaussianReal 0 1) w) / gaussianPDFReal 0 1 w := by
  rw [steinIndicatorSol_eq_cdf_mul_millsRatio hw, millsRatio_def, gaussianQ_eq_one_sub_cdf]
  ring

/-- `steinIndicatorSol z w` is strictly positive for all `z, w : ℝ`. -/
theorem steinIndicatorSol_pos (z w : ℝ) : 0 < steinIndicatorSol z w := by
  rcases le_or_gt w z with hw | hw
  · rw [steinIndicatorSol_eq_one_sub_cdf_mul_millsRatio hw]
    exact mul_pos (sub_pos.mpr (TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero z))
      (millsRatio_pos (-w))
  · rw [steinIndicatorSol_eq_cdf_mul_millsRatio hw.le]
    exact mul_pos (TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero z) (millsRatio_pos w)

/-- `steinIndicatorSol z w` is nonnegative for all `z, w : ℝ`. -/
theorem steinIndicatorSol_nonneg (z w : ℝ) : 0 ≤ steinIndicatorSol z w :=
  (steinIndicatorSol_pos z w).le

/-- Reflection symmetry of the indicator Stein solution: `f_{-z}(-w) = f_z(w)`. -/
theorem steinIndicatorSol_neg_neg (z w : ℝ) :
    steinIndicatorSol (-z) (-w) = steinIndicatorSol z w := by
  rcases le_or_gt w z with hw | hw
  · rw [steinIndicatorSol_eq_one_sub_cdf_mul_millsRatio hw,
      steinIndicatorSol_eq_cdf_mul_millsRatio (neg_le_neg hw),
      TauCeti.Probability.cdf_gaussianReal_zero_one_neg]
  · rw [steinIndicatorSol_eq_cdf_mul_millsRatio hw.le,
      steinIndicatorSol_eq_one_sub_cdf_mul_millsRatio (neg_le_neg hw.le),
      TauCeti.Probability.cdf_gaussianReal_zero_one_neg, sub_sub_cancel, neg_neg]

/-- `steinIndicatorSol z` is continuous on `ℝ` (including at `w = z`). -/
@[fun_prop]
theorem continuous_steinIndicatorSol (z : ℝ) : Continuous (steinIndicatorSol z) := by
  have h1' : ContinuousOn (steinIndicatorSol z) (Iic z) :=
    ((continuous_const.mul (continuous_millsRatio.comp continuous_neg)).continuousOn).congr
      fun _ hw ↦ steinIndicatorSol_eq_one_sub_cdf_mul_millsRatio hw
  have h2' : ContinuousOn (steinIndicatorSol z) (Ici z) :=
    ((continuous_const.mul continuous_millsRatio).continuousOn).congr
      fun _ hw ↦ steinIndicatorSol_eq_cdf_mul_millsRatio hw
  have hun : Iic z ∪ Ici z = univ := by ext w; simp
  rw [← continuousOn_univ, ← hun]
  exact h1'.union_of_isClosed h2' isClosed_Iic isClosed_Ici

/-- `steinIndicatorSol z` is measurable for every `z : ℝ`. -/
@[fun_prop]
theorem measurable_steinIndicatorSol (z : ℝ) : Measurable (steinIndicatorSol z) :=
  (continuous_steinIndicatorSol z).measurable

/-- Uniform upper bound `steinIndicatorSol z w ≤ √(π / 2)` for all `z, w : ℝ`. -/
theorem steinIndicatorSol_le_sqrt_pi_div_two (z w : ℝ) :
    steinIndicatorSol z w ≤ sqrt (π / 2) := by
  have h_le : ∀ a b, b ≤ a → steinIndicatorSol a b ≤ sqrt (π / 2) := by
    intro a b hab
    rw [steinIndicatorSol_eq_one_sub_cdf_mul_millsRatio hab]
    rcases le_or_gt b 0 with hb | hb
    · have hc1 : 1 - cdf (gaussianReal 0 1) a ≤ 1 := by
        linarith [TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero a]
      have hm : millsRatio (-b) ≤ sqrt (π / 2) := by
        simpa [millsRatio_zero] using antitone_millsRatio (neg_nonneg.mpr hb)
      exact (mul_le_mul hc1 hm (millsRatio_nonneg (-b)) zero_le_one).trans_eq (one_mul _)
    · have hsub : 1 - cdf (gaussianReal 0 1) a ≤ 1 - cdf (gaussianReal 0 1) b :=
        sub_le_sub_left
          ((TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).monotone hab) 1
      have hcross : (1 - cdf (gaussianReal 0 1) b) * millsRatio (-b) =
          cdf (gaussianReal 0 1) b * millsRatio b := by
        rw [← steinIndicatorSol_eq_one_sub_cdf_mul_millsRatio le_rfl,
          steinIndicatorSol_eq_cdf_mul_millsRatio le_rfl]
      refine (mul_le_mul_of_nonneg_right hsub (millsRatio_nonneg (-b))).trans ?_
      rw [hcross]
      have hc1 : cdf (gaussianReal 0 1) b ≤ 1 :=
        (TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero b).le
      have hm : millsRatio b ≤ sqrt (π / 2) := by
        simpa [millsRatio_zero] using antitone_millsRatio hb.le
      exact (mul_le_mul hc1 hm (millsRatio_nonneg b) zero_le_one).trans_eq (one_mul _)
  rcases le_or_gt w z with hw | hw
  · exact h_le z w hw
  · rw [← steinIndicatorSol_neg_neg]; exact h_le (-z) (-w) (neg_le_neg hw.le)

end IndicatorSolution

/-! ### 2. Canonical Derivative Multiplier, Exact ODE, and Kink Analysis -/

section IndicatorDerivative

/-- The canonical left-continuous Stein derivative multiplier `steinIndicatorDeriv z w`
associated with `steinIndicatorSol z`. It satisfies `steinIndicatorDeriv z w - w *
steinIndicatorSol z w = (Set.Iic z).indicator 1 w - Φ(z)` everywhere, and agrees with
`deriv (steinIndicatorSol z) w` for all `w ≠ z`. -/
def steinIndicatorDeriv (z w : ℝ) : ℝ :=
  if w ≤ z then (1 - cdf (gaussianReal 0 1) z) * (1 + w * millsRatio (-w))
  else cdf (gaussianReal 0 1) z * (w * millsRatio w - 1)

/-- Definitional equation for `steinIndicatorDeriv`. -/
lemma steinIndicatorDeriv_def (z w : ℝ) :
    steinIndicatorDeriv z w =
      if w ≤ z then (1 - cdf (gaussianReal 0 1) z) * (1 + w * millsRatio (-w))
      else cdf (gaussianReal 0 1) z * (w * millsRatio w - 1) := rfl

/-- Pointwise evaluation of `steinIndicatorDeriv z w`. -/
@[simp, grind =]
theorem steinIndicatorDeriv_apply (z w : ℝ) :
    steinIndicatorDeriv z w =
      if w ≤ z then (1 - cdf (gaussianReal 0 1) z) * (1 + w * millsRatio (-w))
      else cdf (gaussianReal 0 1) z * (w * millsRatio w - 1) := rfl

/-- Evaluation of `steinIndicatorDeriv z w` when `w ≤ z`. -/
theorem steinIndicatorDeriv_of_le {z w : ℝ} (hw : w ≤ z) :
    steinIndicatorDeriv z w = (1 - cdf (gaussianReal 0 1) z) * (1 + w * millsRatio (-w)) := by
  simp [steinIndicatorDeriv, hw]

/-- Evaluation of `steinIndicatorDeriv z w` when `z < w`. -/
theorem steinIndicatorDeriv_of_gt {z w : ℝ} (hw : z < w) :
    steinIndicatorDeriv z w = cdf (gaussianReal 0 1) z * (w * millsRatio w - 1) := by
  simp [steinIndicatorDeriv, not_le.mpr hw]

/-- Exact pointwise Stein ODE satisfied everywhere on `ℝ` (including at `w = z`) by
`(steinIndicatorSol z, steinIndicatorDeriv z)`. -/
theorem steinIndicatorDeriv_sub_mul_steinIndicatorSol (z w : ℝ) :
    steinIndicatorDeriv z w - w * steinIndicatorSol z w =
      (Set.Iic z).indicator (1 : ℝ → ℝ) w - cdf (gaussianReal 0 1) z := by
  by_cases hw : w ≤ z
  · rw [steinIndicatorDeriv_of_le hw, steinIndicatorSol_eq_one_sub_cdf_mul_millsRatio hw,
      indicator_of_mem (mem_Iic.mpr hw), Pi.one_apply]
    ring
  · have hlt : z < w := lt_of_not_ge hw
    rw [steinIndicatorDeriv_of_gt hlt, steinIndicatorSol_eq_cdf_mul_millsRatio hlt.le,
      indicator_of_notMem (by simp [hw]), zero_sub]
    ring

private lemma hasDerivAt_left_branch (z w : ℝ) :
    HasDerivAt (fun t ↦ (1 - cdf (gaussianReal 0 1) z) * millsRatio (-t))
      ((1 - cdf (gaussianReal 0 1) z) * (1 + w * millsRatio (-w))) w := by
  have hd_mills : HasDerivAt (fun t ↦ millsRatio (-t)) (1 + w * millsRatio (-w)) w := by
    have h := (hasDerivAt_millsRatio (-w)).comp w (hasDerivAt_id' w).neg
    simp only [Function.comp_def] at h
    refine h.congr_deriv ?_
    ring
  exact hd_mills.const_mul (1 - cdf (gaussianReal 0 1) z)

/-- `steinIndicatorSol z` is differentiable on `(-∞, z)` with derivative
`steinIndicatorDeriv z w`. -/
theorem hasDerivAt_steinIndicatorSol_of_lt {z w : ℝ} (hw : w < z) :
    HasDerivAt (steinIndicatorSol z) (steinIndicatorDeriv z w) w := by
  rw [steinIndicatorDeriv_of_le hw.le]
  refine (hasDerivAt_left_branch z w).congr_of_eventuallyEq ?_
  filter_upwards [Iio_mem_nhds hw] with t ht
  exact steinIndicatorSol_eq_one_sub_cdf_mul_millsRatio (le_of_lt ht)

/-- `steinIndicatorSol z` is differentiable on `(z, ∞)` with derivative
`steinIndicatorDeriv z w`. -/
theorem hasDerivAt_steinIndicatorSol_of_gt {z w : ℝ} (hw : z < w) :
    HasDerivAt (steinIndicatorSol z) (steinIndicatorDeriv z w) w := by
  rw [steinIndicatorDeriv_of_gt hw]
  refine ((hasDerivAt_millsRatio w).const_mul (cdf (gaussianReal 0 1) z)).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hw] with t ht
  exact steinIndicatorSol_eq_cdf_mul_millsRatio (le_of_lt ht)

/-- Left derivative of `steinIndicatorSol z` within `Set.Iic z` at `z` equals
`steinIndicatorDeriv z z`. -/
theorem hasDerivWithinAt_steinIndicatorSol_Iic (z : ℝ) :
    HasDerivWithinAt (steinIndicatorSol z) (steinIndicatorDeriv z z) (Iic z) z := by
  rw [steinIndicatorDeriv_of_le le_rfl]
  exact (hasDerivAt_left_branch z z).hasDerivWithinAt.congr
    (fun _ hw ↦ steinIndicatorSol_eq_one_sub_cdf_mul_millsRatio hw)
    (steinIndicatorSol_eq_one_sub_cdf_mul_millsRatio le_rfl)

/-- Right derivative of `steinIndicatorSol z` within `Set.Ici z` at `z` equals
`Φ(z) * (z * millsRatio z - 1)`. -/
theorem hasDerivWithinAt_steinIndicatorSol_Ici (z : ℝ) :
    HasDerivWithinAt (steinIndicatorSol z)
      (cdf (gaussianReal 0 1) z * (z * millsRatio z - 1)) (Ici z) z :=
  ((hasDerivAt_millsRatio z).const_mul (cdf (gaussianReal 0 1) z)).hasDerivWithinAt.congr
    (fun _ hw ↦ steinIndicatorSol_eq_cdf_mul_millsRatio hw)
    (steinIndicatorSol_eq_cdf_mul_millsRatio le_rfl)

private lemma indicator_left_sub_right_deriv (z : ℝ) :
    (1 - cdf (gaussianReal 0 1) z) * (1 + z * millsRatio (-z)) -
      cdf (gaussianReal 0 1) z * (z * millsRatio z - 1) = 1 := by
  have hcross : (1 - cdf (gaussianReal 0 1) z) * millsRatio (-z) =
      cdf (gaussianReal 0 1) z * millsRatio z := by
    rw [← steinIndicatorSol_eq_one_sub_cdf_mul_millsRatio le_rfl,
      steinIndicatorSol_eq_cdf_mul_millsRatio le_rfl]
  linear_combination z * hcross

/-- At the kink `w = z`, the left derivative exceeds the right derivative by `1`, so
`steinIndicatorSol z` is **not** differentiable at `z`. -/
theorem not_differentiableAt_steinIndicatorSol_self (z : ℝ) :
    ¬ DifferentiableAt ℝ (steinIndicatorSol z) z := by
  intro hd
  have hL := (hasDerivWithinAt_steinIndicatorSol_Iic z).derivWithin (uniqueDiffWithinAt_Iic z)
  have hL2 := hd.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic z)
  have hR := (hasDerivWithinAt_steinIndicatorSol_Ici z).derivWithin (uniqueDiffWithinAt_Ici z)
  have hR2 := hd.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici z)
  rw [steinIndicatorDeriv_of_le le_rfl] at hL
  linarith [indicator_left_sub_right_deriv z]

/-- Because `steinIndicatorSol z` is non-differentiable at `z`, Mathlib's totalized
`deriv (steinIndicatorSol z) z` evaluates to `0`. -/
@[simp]
theorem deriv_steinIndicatorSol_self (z : ℝ) : deriv (steinIndicatorSol z) z = 0 :=
  deriv_zero_of_not_differentiableAt (not_differentiableAt_steinIndicatorSol_self z)

/-- At `w = z`, the differential operator `normalSteinOp (steinIndicatorSol z) z` fails the
classical Stein equation for every `z : ℝ`. -/
theorem not_normalSteinOp_steinIndicatorSol_self (z : ℝ) :
    normalSteinOp (steinIndicatorSol z) z ≠
      (Set.Iic z).indicator (1 : ℝ → ℝ) z - cdf (gaussianReal 0 1) z := by
  rw [normalSteinOp_apply, deriv_steinIndicatorSol_self, indicator_of_mem (mem_Iic.mpr le_rfl),
    Pi.one_apply, zero_sub, steinIndicatorSol_eq_one_sub_cdf_mul_millsRatio le_rfl]
  intro heq
  have h1 : 0 < 1 - cdf (gaussianReal 0 1) z :=
    sub_pos.mpr (TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero z)
  have h2 : 0 < 1 + z * millsRatio (-z) := by linarith [mul_millsRatio_lt_one (-z)]
  have hprod : (1 - cdf (gaussianReal 0 1) z) * (1 + z * millsRatio (-z)) = 0 := by linarith
  exact (mul_pos h1 h2).ne' hprod

/-- `steinIndicatorDeriv z` is measurable for every `z : ℝ`. -/
@[fun_prop]
theorem measurable_steinIndicatorDeriv (z : ℝ) : Measurable (steinIndicatorDeriv z) := by
  have hm1 : Measurable (fun w ↦ (1 - cdf (gaussianReal 0 1) z) * (1 + w * millsRatio (-w))) :=
    measurable_const.mul (measurable_const.add
      (measurable_id.mul (continuous_millsRatio.measurable.comp measurable_neg)))
  have hm2 : Measurable (fun w ↦ cdf (gaussianReal 0 1) z * (w * millsRatio w - 1)) :=
    measurable_const.mul ((measurable_id.mul continuous_millsRatio.measurable).sub measurable_const)
  rw [show steinIndicatorDeriv z = _ from funext (steinIndicatorDeriv_apply z)]
  exact hm1.ite measurableSet_Iic hm2

/-- Anti-symmetry of `steinIndicatorDeriv` away from the kink `w = z`:
`steinIndicatorDeriv (-z) (-w) = -steinIndicatorDeriv z w` whenever `w ≠ z`. -/
theorem steinIndicatorDeriv_neg_neg_of_ne {z w : ℝ} (hw : w ≠ z) :
    steinIndicatorDeriv (-z) (-w) = -steinIndicatorDeriv z w := by
  rcases lt_or_gt_of_ne hw with hlt | hgt
  · rw [steinIndicatorDeriv_of_le hlt.le, steinIndicatorDeriv_of_gt (neg_lt_neg hlt),
      TauCeti.Probability.cdf_gaussianReal_zero_one_neg]
    ring
  · rw [steinIndicatorDeriv_of_gt hgt, steinIndicatorDeriv_of_le (neg_le_neg hgt.le),
      TauCeti.Probability.cdf_gaussianReal_zero_one_neg, sub_sub_cancel, neg_neg]
    ring

end IndicatorDerivative

/-! ### 3. Global Strict Bounds and Half-Line Exponential Decay Estimates -/

section IndicatorBounds

private lemma one_sub_cdf_mul_one_add_mul_millsRatio_self (w : ℝ) :
    (1 - cdf (gaussianReal 0 1) w) * (1 + w * millsRatio (-w)) =
      1 - cdf (gaussianReal 0 1) w * (1 - w * millsRatio w) := by
  have hcross : (1 - cdf (gaussianReal 0 1) w) * millsRatio (-w) =
      cdf (gaussianReal 0 1) w * millsRatio w := by
    rw [← steinIndicatorSol_eq_one_sub_cdf_mul_millsRatio le_rfl,
      steinIndicatorSol_eq_cdf_mul_millsRatio le_rfl]
  linear_combination w * hcross

/-- For `w ≤ z`, `steinIndicatorDeriv z w` is strictly positive. -/
theorem steinIndicatorDeriv_pos_of_le {z w : ℝ} (hw : w ≤ z) : 0 < steinIndicatorDeriv z w := by
  rw [steinIndicatorDeriv_of_le hw]
  exact mul_pos (sub_pos.mpr (TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero z))
    (by linarith [mul_millsRatio_lt_one (-w)])

/-- For `z < w`, `steinIndicatorDeriv z w` is strictly negative. -/
theorem steinIndicatorDeriv_neg_of_gt {z w : ℝ} (hw : z < w) : steinIndicatorDeriv z w < 0 := by
  rw [steinIndicatorDeriv_of_gt hw]
  exact mul_neg_of_pos_of_neg (TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero z)
    (sub_neg.mpr (mul_millsRatio_lt_one w))

/-- For `w ≤ z`, `steinIndicatorDeriv z w < 1`. -/
theorem steinIndicatorDeriv_lt_one_of_le {z w : ℝ} (hw : w ≤ z) :
    steinIndicatorDeriv z w < 1 := by
  rw [steinIndicatorDeriv_of_le hw]
  have h1 : 1 - cdf (gaussianReal 0 1) z ≤ 1 - cdf (gaussianReal 0 1) w :=
    sub_le_sub_left
      ((TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).monotone hw) 1
  have hpos : 0 < 1 + w * millsRatio (-w) := by linarith [mul_millsRatio_lt_one (-w)]
  refine (mul_le_mul_of_nonneg_right h1 hpos.le).trans_lt ?_
  rw [one_sub_cdf_mul_one_add_mul_millsRatio_self]
  have hp : 0 < cdf (gaussianReal 0 1) w * (1 - w * millsRatio w) :=
    mul_pos (TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero w)
      (sub_pos.mpr (mul_millsRatio_lt_one w))
  linarith

/-- For `z < w`, `-1 < steinIndicatorDeriv z w`. -/
theorem neg_one_lt_steinIndicatorDeriv_of_gt {z w : ℝ} (hw : z < w) :
    -1 < steinIndicatorDeriv z w := by
  rw [← neg_lt_neg_iff, neg_neg, steinIndicatorDeriv_of_gt hw]
  have h1 : cdf (gaussianReal 0 1) z ≤ cdf (gaussianReal 0 1) w :=
    (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).monotone hw.le
  have hpos : 0 < 1 - w * millsRatio w := sub_pos.mpr (mul_millsRatio_lt_one w)
  calc -(cdf (gaussianReal 0 1) z * (w * millsRatio w - 1))
      = cdf (gaussianReal 0 1) z * (1 - w * millsRatio w) := by ring
    _ ≤ cdf (gaussianReal 0 1) w * (1 - w * millsRatio w) := mul_le_mul_of_nonneg_right h1 hpos.le
    _ = 1 - (1 - cdf (gaussianReal 0 1) w) * (1 + w * millsRatio (-w)) := by
        linarith [one_sub_cdf_mul_one_add_mul_millsRatio_self w]
    _ < 1 := by
        have hpos2 : 0 < (1 - cdf (gaussianReal 0 1) w) * (1 + w * millsRatio (-w)) := by
          rw [← steinIndicatorDeriv_of_le (le_rfl (a := w))]
          exact steinIndicatorDeriv_pos_of_le le_rfl
        linarith

/-- Strict uniform derivative bound `|steinIndicatorDeriv z w| < 1` for all `z, w : ℝ`. -/
theorem abs_steinIndicatorDeriv_lt_one (z w : ℝ) : |steinIndicatorDeriv z w| < 1 := by
  by_cases hw : w ≤ z
  · rw [abs_of_pos (steinIndicatorDeriv_pos_of_le hw)]
    exact steinIndicatorDeriv_lt_one_of_le hw
  · have hlt : z < w := lt_of_not_ge hw
    rw [abs_of_neg (steinIndicatorDeriv_neg_of_gt hlt)]
    linarith [neg_one_lt_steinIndicatorDeriv_of_gt hlt]

/-- Non-strict uniform derivative bound `|steinIndicatorDeriv z w| ≤ 1` for all `z, w : ℝ`. -/
theorem abs_steinIndicatorDeriv_le_one (z w : ℝ) : |steinIndicatorDeriv z w| ≤ 1 :=
  (abs_steinIndicatorDeriv_lt_one z w).le

/-- Strict uniform bound `|w * steinIndicatorSol z w| < 1` for all `z, w : ℝ`. -/
theorem abs_mul_steinIndicatorSol_lt_one (z w : ℝ) : |w * steinIndicatorSol z w| < 1 := by
  have h_le : ∀ a b, b ≤ a → |b * steinIndicatorSol a b| < 1 := by
    intro a b hab
    rw [steinIndicatorSol_eq_one_sub_cdf_mul_millsRatio hab]
    have h1_pos : 0 < 1 - cdf (gaussianReal 0 1) a :=
      sub_pos.mpr (TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero a)
    rcases le_or_gt b 0 with hb | hb
    · have hnn : 0 ≤ (-b) * millsRatio (-b) :=
        mul_nonneg (neg_nonneg.mpr hb) (millsRatio_nonneg (-b))
      calc |b * ((1 - cdf (gaussianReal 0 1) a) * millsRatio (-b))|
          = (1 - cdf (gaussianReal 0 1) a) * ((-b) * millsRatio (-b)) := by
              rw [show b * ((1 - cdf (gaussianReal 0 1) a) * millsRatio (-b)) =
                -((1 - cdf (gaussianReal 0 1) a) * ((-b) * millsRatio (-b))) by ring, abs_neg,
                abs_of_nonneg (mul_nonneg h1_pos.le hnn)]
        _ ≤ 1 * ((-b) * millsRatio (-b)) := by
              have hlt1 : 1 - cdf (gaussianReal 0 1) a ≤ 1 := by
                linarith [TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero a]
              exact mul_le_mul_of_nonneg_right hlt1 hnn
        _ < 1 := by linarith [mul_millsRatio_lt_one (-b)]
    · have hcross : (1 - cdf (gaussianReal 0 1) b) * millsRatio (-b) =
          cdf (gaussianReal 0 1) b * millsRatio b := by
        rw [← steinIndicatorSol_eq_one_sub_cdf_mul_millsRatio le_rfl,
          steinIndicatorSol_eq_cdf_mul_millsRatio le_rfl]
      have hsub : 1 - cdf (gaussianReal 0 1) a ≤ 1 - cdf (gaussianReal 0 1) b :=
        sub_le_sub_left
          ((TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).monotone hab) 1
      calc |b * ((1 - cdf (gaussianReal 0 1) a) * millsRatio (-b))|
          = b * ((1 - cdf (gaussianReal 0 1) a) * millsRatio (-b)) :=
              abs_of_nonneg (mul_nonneg hb.le (mul_nonneg h1_pos.le (millsRatio_nonneg (-b))))
        _ ≤ b * ((1 - cdf (gaussianReal 0 1) b) * millsRatio (-b)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hsub (millsRatio_nonneg (-b))) hb.le
        _ = cdf (gaussianReal 0 1) b * (b * millsRatio b) := by rw [hcross]; ring
        _ ≤ 1 * (b * millsRatio b) :=
              mul_le_mul_of_nonneg_right
                (TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero b).le
                (mul_nonneg hb.le (millsRatio_nonneg b))
        _ < 1 := by linarith [mul_millsRatio_lt_one b]
  rcases le_or_gt w z with hw | hw
  · exact h_le z w hw
  · rw [show |w * steinIndicatorSol z w| = |(-w) * steinIndicatorSol (-z) (-w)| by
      rw [steinIndicatorSol_neg_neg, neg_mul, abs_neg]]
    exact h_le (-z) (-w) (neg_le_neg hw.le)

/-- Non-strict uniform bound `|w * steinIndicatorSol z w| ≤ 1` for all `z, w : ℝ`. -/
theorem abs_mul_steinIndicatorSol_le_one (z w : ℝ) : |w * steinIndicatorSol z w| ≤ 1 :=
  (abs_mul_steinIndicatorSol_lt_one z w).le

private lemma millsRatio_neg_le_sqrt_two_pi_mul_exp (w : ℝ) :
    millsRatio (-w) ≤ sqrt (2 * π) * exp (w ^ 2 / 2) := by
  rw [millsRatio_def, gaussianQ_eq_cdf_neg, neg_neg, TauCeti.Probability.gaussianPDFReal_zero_neg,
    TauCeti.Probability.gaussianPDFReal_zero_one]
  have hsp_pos : 0 < sqrt (2 * π) := sqrt_pos.mpr (by positivity)
  rw [div_le_iff₀ (mul_pos (inv_pos.mpr hsp_pos) (exp_pos _))]
  calc cdf (gaussianReal 0 1) w ≤ 1 :=
        (TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero w).le
    _ = sqrt (2 * π) * exp (w ^ 2 / 2) * ((sqrt (2 * π))⁻¹ * exp (-(w ^ 2 / 2))) := by
        rw [mul_mul_mul_comm, mul_inv_cancel₀ hsp_pos.ne', one_mul, ← exp_add, add_neg_cancel,
          exp_zero]

/-- Chen–Shao half-line exponential decay for `z ≥ 0` and `w ≤ z / 2`:
`0 < steinIndicatorDeriv z w ≤ 2 * exp (-z ^ 2 / 4)`. -/
theorem steinIndicatorDeriv_le_exp_of_nonneg_of_le_half {z w : ℝ} (hz : 0 ≤ z) (hw : w ≤ z / 2) :
    steinIndicatorDeriv z w ≤ 2 * exp (-z ^ 2 / 4) := by
  rw [steinIndicatorDeriv_of_le (hw.trans (by linarith))]
  have htail : 1 - cdf (gaussianReal 0 1) z ≤ (1 / 2) * exp (-z ^ 2 / 2) := by
    rw [← gaussianQ_eq_one_sub_cdf]; exact gaussianQ_le_half_mul_exp_neg_sq_div_two hz
  have htail_pos : 0 < 1 - cdf (gaussianReal 0 1) z :=
    sub_pos.mpr (TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero z)
  have hexp_half_le : exp (-z ^ 2 / 2) ≤ exp (-z ^ 2 / 4) :=
    exp_le_exp.mpr (by nlinarith [sq_nonneg z])
  rcases le_or_gt w 0 with hw0 | hw0
  · have hbr : 1 + w * millsRatio (-w) ≤ 1 := by
      linarith [mul_nonpos_of_nonpos_of_nonneg hw0 (millsRatio_nonneg (-w))]
    calc (1 - cdf (gaussianReal 0 1) z) * (1 + w * millsRatio (-w))
        ≤ (1 - cdf (gaussianReal 0 1) z) * 1 := mul_le_mul_of_nonneg_left hbr htail_pos.le
      _ ≤ 2 * exp (-z ^ 2 / 4) := by linarith
  · have hsp_lt : sqrt (2 * π) ≤ 3 := sqrt_le_iff.mpr ⟨by norm_num, by linarith [pi_lt_four]⟩
    have hw_exp : w ≤ exp (z ^ 2 / 8) := by
      have hpoly : w ≤ z ^ 2 / 8 + 1 := by linarith [sq_nonneg (z - 2)]
      exact hpoly.trans (add_one_le_exp (z ^ 2 / 8))
    have hpow_le : exp (w ^ 2 / 2) ≤ exp (z ^ 2 / 8) := exp_le_exp.mpr (by nlinarith)
    have hw_prod : w * millsRatio (-w) ≤ 3 * exp (z ^ 2 / 4) := by
      calc w * millsRatio (-w)
          ≤ w * (sqrt (2 * π) * exp (w ^ 2 / 2)) :=
              mul_le_mul_of_nonneg_left (millsRatio_neg_le_sqrt_two_pi_mul_exp w) hw0.le
        _ ≤ exp (z ^ 2 / 8) * (3 * exp (z ^ 2 / 8)) :=
              mul_le_mul hw_exp (mul_le_mul hsp_lt hpow_le (exp_pos _).le (by norm_num))
                (by positivity) (exp_pos _).le
        _ = 3 * exp (z ^ 2 / 4) := by
              rw [mul_left_comm, ← exp_add]; congr 2; ring
    have hexp_br : 1 + w * millsRatio (-w) ≤ 4 * exp (z ^ 2 / 4) := by
      linarith [one_le_exp (by positivity : (0 : ℝ) ≤ z ^ 2 / 4)]
    calc (1 - cdf (gaussianReal 0 1) z) * (1 + w * millsRatio (-w))
        ≤ ((1 / 2) * exp (-z ^ 2 / 2)) * (4 * exp (z ^ 2 / 4)) := by
            have hpos_br : 0 ≤ 1 + w * millsRatio (-w) := by
              linarith [mul_pos hw0 (millsRatio_pos (-w))]
            exact mul_le_mul htail hexp_br hpos_br (by positivity)
      _ = 2 * exp (-z ^ 2 / 4) := by
            rw [show (1 / 2 : ℝ) * exp (-z ^ 2 / 2) * (4 * exp (z ^ 2 / 4)) =
              2 * (exp (-z ^ 2 / 2) * exp (z ^ 2 / 4)) by ring, ← exp_add]
            congr 2; ring

/-- Absolute-value Chen–Shao half-line exponential decay for `z ≥ 0` and `w ≤ z / 2`:
`|steinIndicatorDeriv z w| ≤ 2 * exp (-z ^ 2 / 4)`. -/
theorem abs_steinIndicatorDeriv_le_exp_of_nonneg_of_le_half {z w : ℝ}
    (hz : 0 ≤ z) (hw : w ≤ z / 2) :
    |steinIndicatorDeriv z w| ≤ 2 * exp (-z ^ 2 / 4) := by
  rw [abs_of_pos (steinIndicatorDeriv_pos_of_le (hw.trans (by linarith)))]
  exact steinIndicatorDeriv_le_exp_of_nonneg_of_le_half hz hw

/-- Symmetric Chen–Shao half-line exponential decay for `z ≤ 0` and `z / 2 ≤ w`:
`|steinIndicatorDeriv z w| ≤ 2 * exp (-z ^ 2 / 4)`. -/
theorem abs_steinIndicatorDeriv_le_exp_of_nonpos_of_half_le {z w : ℝ}
    (hz : z ≤ 0) (hw : z / 2 ≤ w) :
    |steinIndicatorDeriv z w| ≤ 2 * exp (-z ^ 2 / 4) := by
  rcases eq_or_lt_of_le hz with rfl | hz_lt
  · simpa using (abs_steinIndicatorDeriv_le_one 0 w).trans one_le_two
  · rw [← neg_neg (steinIndicatorDeriv z w), abs_neg,
      ← steinIndicatorDeriv_neg_neg_of_ne (by linarith)]
    simpa only [neg_sq] using
      abs_steinIndicatorDeriv_le_exp_of_nonneg_of_le_half (neg_nonneg.mpr hz) (by linarith)

end IndicatorBounds

/-! ### 4. Universal Stein Transfer, Moment-Polynomial Decay, and Exponential Concentration -/

section SteinTransfer

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Sign-switched indicator factor matching `F * f_z(F) + 1_{F > z}` (for `z ≥ 0`) and
`F * f_z(F) + 1_{F ≤ z}` (for `z < 0`). -/
def steinIndicatorFactor (z w : ℝ) : ℝ :=
  w * steinIndicatorSol z w +
    if 0 ≤ z then (Set.Ioi z).indicator (1 : ℝ → ℝ) w else (Set.Iic z).indicator (1 : ℝ → ℝ) w

/-- Definitional equation for `steinIndicatorFactor`. -/
lemma steinIndicatorFactor_def (z w : ℝ) :
    steinIndicatorFactor z w = w * steinIndicatorSol z w +
      (if 0 ≤ z then (Set.Ioi z).indicator (1 : ℝ → ℝ) w
        else (Set.Iic z).indicator (1 : ℝ → ℝ) w) := rfl

/-- Pointwise evaluation of `steinIndicatorFactor z w`. -/
@[simp, grind =]
theorem steinIndicatorFactor_apply (z w : ℝ) :
    steinIndicatorFactor z w = w * steinIndicatorSol z w +
      (if 0 ≤ z then (Set.Ioi z).indicator (1 : ℝ → ℝ) w
        else (Set.Iic z).indicator (1 : ℝ → ℝ) w) := rfl

/-- For `z ≥ 0`, `steinIndicatorFactor z w = w * steinIndicatorSol z w + 1_{z < w}`. -/
theorem steinIndicatorFactor_of_nonneg {z : ℝ} (hz : 0 ≤ z) (w : ℝ) :
    steinIndicatorFactor z w = w * steinIndicatorSol z w + (Set.Ioi z).indicator (1 : ℝ → ℝ) w := by
  simp [steinIndicatorFactor, hz]

/-- For `z < 0`, `steinIndicatorFactor z w = w * steinIndicatorSol z w + 1_{w ≤ z}`. -/
theorem steinIndicatorFactor_of_neg {z : ℝ} (hz : z < 0) (w : ℝ) :
    steinIndicatorFactor z w = w * steinIndicatorSol z w + (Set.Iic z).indicator (1 : ℝ → ℝ) w := by
  simp [steinIndicatorFactor, not_le.mpr hz]

/-- Uniform bound `|steinIndicatorFactor z w| ≤ 2`. -/
theorem abs_steinIndicatorFactor_le_two (z w : ℝ) : |steinIndicatorFactor z w| ≤ 2 := by
  rw [steinIndicatorFactor_apply]
  refine (abs_add_le _ _).trans ?_
  have hind : |if 0 ≤ z then (Set.Ioi z).indicator (1 : ℝ → ℝ) w
      else (Set.Iic z).indicator (1 : ℝ → ℝ) w| ≤ 1 := by
    split_ifs <;>
      exact (abs_of_nonneg (indicator_nonneg (fun _ _ ↦ zero_le_one) _)).trans_le
        (indicator_le' (fun _ _ ↦ le_rfl) (fun _ _ ↦ zero_le_one) w)
  linarith [abs_mul_steinIndicatorSol_le_one z w]

/-- Measurability of `steinIndicatorFactor z`. -/
@[fun_prop]
theorem measurable_steinIndicatorFactor (z : ℝ) : Measurable (steinIndicatorFactor z) := by
  have hm1 := measurable_id.mul (measurable_steinIndicatorSol z)
  have hm2 : Measurable (fun w ↦ if 0 ≤ z then (Set.Ioi z).indicator (1 : ℝ → ℝ) w
      else (Set.Iic z).indicator (1 : ℝ → ℝ) w) := by
    by_cases hz : 0 ≤ z
    · simp only [hz, ↓reduceIte, Pi.one_def]
      exact measurable_const.indicator measurableSet_Ioi
    · simp only [hz, ↓reduceIte, Pi.one_def]
      exact measurable_const.indicator measurableSet_Iic
  exact hm1.add hm2

private lemma memLp_two_of_abs_le {g : Ω → ℝ} {C : ℝ} (hg : AEStronglyMeasurable g P)
    [IsFiniteMeasure P] (hC : ∀ ω, |g ω| ≤ C) : MemLp g 2 P :=
  MemLp.of_bound hg C (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact hC ω)

private lemma integrable_of_abs_le {g : Ω → ℝ} {C : ℝ} (hg : AEStronglyMeasurable g P)
    [IsFiniteMeasure P] (hC : ∀ ω, |g ω| ≤ C) : Integrable g P :=
  Integrable.of_bound hg C (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact hC ω)

private lemma memLp_two_abs {G : Ω → ℝ} (hG : MemLp G 2 P) : MemLp (fun ω ↦ |G ω|) 2 P := by
  simpa [Real.norm_eq_abs] using hG.norm

private lemma sqrt_add_le_sqrt_add (a b : ℝ) : √(a + b) ≤ √a + √b := by
  refine sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  rcases le_or_gt 0 a with ha | ha <;> rcases le_or_gt 0 b with hb | hb
  · nlinarith [sqrt_nonneg a, sqrt_nonneg b, sq_sqrt ha, sq_sqrt hb,
      mul_nonneg (sqrt_nonneg a) (sqrt_nonneg b)]
  · rw [sqrt_eq_zero'.mpr hb.le, add_zero, sq_sqrt ha]; linarith
  · rw [sqrt_eq_zero'.mpr ha.le, zero_add, sq_sqrt hb]; linarith
  · have hpos : 0 ≤ (√a + √b) ^ 2 := sq_nonneg _
    linarith

private lemma mul_exp_neg_sq_div_four_sq (c z : ℝ) :
    (c * exp (-z ^ 2 / 4)) ^ 2 = c ^ 2 * exp (-z ^ 2 / 2) := by
  rw [mul_pow, sq (exp (-z ^ 2 / 4)), ← exp_add, show -z ^ 2 / 4 + -z ^ 2 / 4 = -z ^ 2 / 2 by ring]

private lemma cs_integral_abs_mul {f g : Ω → ℝ} (hf : MemLp f 2 P) (hg : MemLp g 2 P)
    {B : ℝ} (hB : ∫ ω, f ω ^ 2 ∂P ≤ B) :
    ∫ ω, |f ω * g ω| ∂P ≤ √B * √(∫ ω, g ω ^ 2 ∂P) := by
  have hf_abs := memLp_two_abs hf
  have hg_abs := memLp_two_abs hg
  have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hf_abs hg_abs
  simp only [sq_abs] at hcs
  have hB0 : 0 ≤ B := (integral_nonneg fun _ ↦ sq_nonneg _).trans hB
  have hG2 : 0 ≤ ∫ ω, g ω ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
  have hprod_le : (∫ ω, |f ω| * |g ω| ∂P) ^ 2 ≤ (√B * √(∫ ω, g ω ^ 2 ∂P)) ^ 2 := by
    rw [mul_pow, sq_sqrt hB0, sq_sqrt hG2]
    exact hcs.trans (mul_le_mul_of_nonneg_right hB hG2)
  have hint_pos : 0 ≤ ∫ ω, |f ω * g ω| ∂P := integral_nonneg fun _ ↦ abs_nonneg _
  have hbound := (abs_le_of_sq_le_sq' hprod_le (by positivity)).2
  simpa only [abs_mul, abs_of_nonneg hint_pos] using hbound

variable [IsProbabilityMeasure P]

private lemma memLp_two_indicator_one {s : Set Ω} (hs : NullMeasurableSet s P) :
    MemLp (s.indicator (1 : Ω → ℝ)) 2 P :=
  memLp_two_of_abs_le (aestronglyMeasurable_const.indicator₀ hs) (C := 1) fun ω ↦ by
    by_cases hω : ω ∈ s <;> simp [hω]

private lemma integrable_indicator_one {s : Set Ω} (hs : NullMeasurableSet s P) :
    Integrable (s.indicator (1 : Ω → ℝ)) P :=
  (memLp_two_indicator_one hs).integrable one_le_two

/-- Universal indicator Stein representation on any probability space `(Ω, P)` for every
`AEMeasurable` real random variable `F : Ω → ℝ` (with no integrability assumption on `F`). -/
theorem integral_steinIndicatorDeriv_sub_mul_steinIndicatorSol {F : Ω → ℝ}
    (hF : AEMeasurable F P) (z : ℝ) :
    P.real {ω | F ω ≤ z} - cdf (gaussianReal 0 1) z =
      ∫ ω, steinIndicatorDeriv z (F ω) ∂P - ∫ ω, F ω * steinIndicatorSol z (F ω) ∂P := by
  have hd_int : Integrable (fun ω ↦ steinIndicatorDeriv z (F ω)) P :=
    integrable_of_abs_le
      ((measurable_steinIndicatorDeriv z).comp_aemeasurable hF).aestronglyMeasurable
      fun ω ↦ abs_steinIndicatorDeriv_le_one z (F ω)
  have hs_int : Integrable (fun ω ↦ F ω * steinIndicatorSol z (F ω)) P :=
    integrable_of_abs_le
      ((measurable_id.mul (measurable_steinIndicatorSol z)).comp_aemeasurable
        hF).aestronglyMeasurable
      fun ω ↦ abs_mul_steinIndicatorSol_le_one z (F ω)
  rw [← integral_sub hd_int hs_int]
  have hcongr : (fun ω ↦ steinIndicatorDeriv z (F ω) - F ω * steinIndicatorSol z (F ω)) =
      fun ω ↦ {u | F u ≤ z}.indicator (1 : Ω → ℝ) ω - cdf (gaussianReal 0 1) z := by
    ext ω
    rw [steinIndicatorDeriv_sub_mul_steinIndicatorSol]
    by_cases hω : F ω ≤ z <;> simp [hω]
  rw [hcongr]
  have hind_m : NullMeasurableSet {u | F u ≤ z} P :=
    hF.nullMeasurableSet_preimage measurableSet_Iic
  have hind_int : Integrable ({u | F u ≤ z}.indicator (1 : Ω → ℝ)) P :=
    integrable_indicator_one hind_m
  rw [integral_sub hind_int (integrable_const _), MeasureTheory.integral_indicator₀ hind_m,
    Pi.one_def, setIntegral_const, smul_eq_mul, mul_one, integral_const]
  simp

private lemma integral_steinIndicatorDeriv_sq_half_le {F : Ω → ℝ} (hF : AEMeasurable F P)
    (z : ℝ) (s : Set Ω) (hs : NullMeasurableSet s P)
    (hpt_not : ∀ ω ∉ s, |steinIndicatorDeriv z (F ω)| ≤ 2 * exp (-z ^ 2 / 4)) :
    ∫ ω, steinIndicatorDeriv z (F ω) ^ 2 ∂P ≤ 4 * exp (-z ^ 2 / 2) + P.real s := by
  have hint_lhs : Integrable (fun ω ↦ steinIndicatorDeriv z (F ω) ^ 2) P :=
    (memLp_two_of_abs_le
      ((measurable_steinIndicatorDeriv z).comp_aemeasurable hF).aestronglyMeasurable
      fun ω ↦ abs_steinIndicatorDeriv_le_one z (F ω)).integrable_sq
  have hf1 : Integrable (fun _ : Ω ↦ 4 * exp (-z ^ 2 / 2)) P := integrable_const _
  have hf2 : Integrable (s.indicator (1 : Ω → ℝ)) P := integrable_indicator_one hs
  have hint_rhs : Integrable (fun ω ↦ 4 * exp (-z ^ 2 / 2) + s.indicator (1 : Ω → ℝ) ω) P :=
    hf1.add hf2
  have hpt : ∀ ω, steinIndicatorDeriv z (F ω) ^ 2 ≤
      4 * exp (-z ^ 2 / 2) + s.indicator (1 : Ω → ℝ) ω := by
    intro ω
    by_cases hω : ω ∈ s
    · rw [indicator_of_mem hω, Pi.one_apply]
      nlinarith [sq_abs (steinIndicatorDeriv z (F ω)), abs_steinIndicatorDeriv_le_one z (F ω),
        abs_nonneg (steinIndicatorDeriv z (F ω)), exp_pos (-z ^ 2 / 2)]
    · rw [indicator_of_notMem hω, add_zero]
      have h1 := hpt_not ω hω
      have h2 : (2 * exp (-z ^ 2 / 4)) ^ 2 = 4 * exp (-z ^ 2 / 2) := by
        rw [mul_exp_neg_sq_div_four_sq]; norm_num
      nlinarith [sq_abs (steinIndicatorDeriv z (F ω)), abs_nonneg (steinIndicatorDeriv z (F ω))]
  refine (integral_mono hint_lhs hint_rhs hpt).trans_eq ?_
  have hi1 : ∫ _ : Ω, 4 * exp (-z ^ 2 / 2) ∂P = 4 * exp (-z ^ 2 / 2) := by simp
  have hi2 : ∫ ω, s.indicator (1 : Ω → ℝ) ω ∂P = P.real s := by
    rw [MeasureTheory.integral_indicator₀ hs, Pi.one_def, setIntegral_const, smul_eq_mul, mul_one]
  rw [integral_add hf1 hf2, hi1, hi2]

/-- Unified `L²` bound on `steinIndicatorDeriv z ∘ F` for `z ≥ 0` in terms of `exp (-z ^ 2 / 2)`
and the upper half-tail probability `P.real {ω | z / 2 < F ω}`. -/
theorem integral_steinIndicatorDeriv_sq_le_of_nonneg {F : Ω → ℝ} (hF : AEMeasurable F P)
    {z : ℝ} (hz : 0 ≤ z) :
    ∫ ω, steinIndicatorDeriv z (F ω) ^ 2 ∂P ≤
      4 * exp (-z ^ 2 / 2) + P.real {ω | z / 2 < F ω} :=
  integral_steinIndicatorDeriv_sq_half_le hF z {ω | z / 2 < F ω}
    (hF.nullMeasurableSet_preimage measurableSet_Ioi)
    fun _ hω ↦ abs_steinIndicatorDeriv_le_exp_of_nonneg_of_le_half hz (le_of_not_gt hω)

/-- Unified `L²` bound on `steinIndicatorDeriv z ∘ F` for `z ≤ 0` in terms of `exp (-z ^ 2 / 2)`
and the lower half-tail probability `P.real {ω | F ω ≤ z / 2}`. -/
theorem integral_steinIndicatorDeriv_sq_le_of_nonpos {F : Ω → ℝ} (hF : AEMeasurable F P)
    {z : ℝ} (hz : z ≤ 0) :
    ∫ ω, steinIndicatorDeriv z (F ω) ^ 2 ∂P ≤
      4 * exp (-z ^ 2 / 2) + P.real {ω | F ω ≤ z / 2} :=
  integral_steinIndicatorDeriv_sq_half_le hF z {ω | F ω ≤ z / 2}
    (hF.nullMeasurableSet_preimage measurableSet_Iic)
    fun _ hω ↦ abs_steinIndicatorDeriv_le_exp_of_nonpos_of_half_le hz (le_of_lt (lt_of_not_ge hω))

private lemma measureReal_gt_half_le_half_abs (F : Ω → ℝ) {z : ℝ} (hz : 0 ≤ z) :
    P.real {ω | z / 2 < F ω} ≤ P.real {ω | |z| / 2 ≤ |F ω|} := by
  refine measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top P _)
  rw [mem_ofPred_eq] at hω ⊢
  rw [abs_of_nonneg hz]
  exact (le_of_lt hω).trans (le_abs_self _)

/-- Two-sided unified `L²` bound on `steinIndicatorDeriv z ∘ F` across all `z : ℝ`. -/
theorem integral_steinIndicatorDeriv_sq_le {F : Ω → ℝ} (hF : AEMeasurable F P) (z : ℝ) :
    ∫ ω, steinIndicatorDeriv z (F ω) ^ 2 ∂P ≤
      4 * exp (-z ^ 2 / 2) + P.real {ω | |z| / 2 ≤ |F ω|} := by
  rcases le_or_gt 0 z with hz | hz
  · exact (integral_steinIndicatorDeriv_sq_le_of_nonneg hF hz).trans
      (add_le_add le_rfl (measureReal_gt_half_le_half_abs F hz))
  · have hsub : {ω | F ω ≤ z / 2} ⊆ {ω | |z| / 2 ≤ |F ω|} := by
      intro ω hω
      rw [mem_ofPred_eq] at hω ⊢
      rw [abs_of_neg hz]
      linarith [neg_le_abs (F ω)]
    exact (integral_steinIndicatorDeriv_sq_le_of_nonpos hF hz.le).trans
      (add_le_add le_rfl (measureReal_mono hsub (measure_ne_top P _)))

private lemma integral_mul_steinIndicatorSol_sq_half_le {F : Ω → ℝ} (hF : AEMeasurable F P)
    (z : ℝ) {st : Set Ω} (hst : NullMeasurableSet st P)
    (hderiv : ∫ ω, steinIndicatorDeriv z (F ω) ^ 2 ∂P ≤ 4 * exp (-z ^ 2 / 2) + P.real st)
    (hind : ∀ ω, ((Set.Iic z).indicator (1 : ℝ → ℝ) (F ω) - cdf (gaussianReal 0 1) z) ^ 2 ≤
      (1 / 4) * exp (-z ^ 2 / 2) + st.indicator (1 : Ω → ℝ) ω) :
    ∫ ω, (F ω * steinIndicatorSol z (F ω)) ^ 2 ∂P ≤ 9 * exp (-z ^ 2 / 2) + 4 * P.real st := by
  have hint_lhs : Integrable (fun ω ↦ (F ω * steinIndicatorSol z (F ω)) ^ 2) P :=
    (memLp_two_of_abs_le
      ((measurable_id.mul (measurable_steinIndicatorSol z)).comp_aemeasurable
        hF).aestronglyMeasurable
      fun ω ↦ abs_mul_steinIndicatorSol_le_one z (F ω)).integrable_sq
  have hderiv_sq : Integrable (fun ω ↦ steinIndicatorDeriv z (F ω) ^ 2) P :=
    (memLp_two_of_abs_le
      ((measurable_steinIndicatorDeriv z).comp_aemeasurable hF).aestronglyMeasurable
      fun ω ↦ abs_steinIndicatorDeriv_le_one z (F ω)).integrable_sq
  have hpt : ∀ ω, (F ω * steinIndicatorSol z (F ω)) ^ 2 ≤
      2 * steinIndicatorDeriv z (F ω) ^ 2 +
        (1 / 2) * exp (-z ^ 2 / 2) + 2 * st.indicator (1 : Ω → ℝ) ω := fun ω ↦ by
    have hode : F ω * steinIndicatorSol z (F ω) =
        steinIndicatorDeriv z (F ω) - ((Set.Iic z).indicator (1 : ℝ → ℝ) (F ω) -
          cdf (gaussianReal 0 1) z) := by
      linarith [steinIndicatorDeriv_sub_mul_steinIndicatorSol z (F ω)]
    have hsq_split : (F ω * steinIndicatorSol z (F ω)) ^ 2 ≤
        2 * steinIndicatorDeriv z (F ω) ^ 2 +
          2 * ((Set.Iic z).indicator (1 : ℝ → ℝ) (F ω) - cdf (gaussianReal 0 1) z) ^ 2 := by
      rw [hode]
      nlinarith [sq_nonneg (steinIndicatorDeriv z (F ω) +
        ((Set.Iic z).indicator (1 : ℝ → ℝ) (F ω) - cdf (gaussianReal 0 1) z))]
    linarith [hind ω]
  have hf1 : Integrable (fun ω ↦ 2 * steinIndicatorDeriv z (F ω) ^ 2) P := hderiv_sq.const_mul 2
  have hf2 : Integrable (fun _ : Ω ↦ (1 / 2) * exp (-z ^ 2 / 2)) P := integrable_const _
  have hf3 : Integrable (fun ω ↦ 2 * st.indicator (1 : Ω → ℝ) ω) P :=
    (integrable_indicator_one hst).const_mul 2
  have hf12 : Integrable (fun ω ↦
      2 * steinIndicatorDeriv z (F ω) ^ 2 + (1 / 2) * exp (-z ^ 2 / 2)) P := hf1.add hf2
  have hint_rhs : Integrable (fun ω ↦ 2 * steinIndicatorDeriv z (F ω) ^ 2 +
      (1 / 2) * exp (-z ^ 2 / 2) + 2 * st.indicator (1 : Ω → ℝ) ω) P := hf12.add hf3
  have hmono := integral_mono hint_lhs hint_rhs hpt
  have hi1 : ∫ ω, 2 * steinIndicatorDeriv z (F ω) ^ 2 ∂P =
      2 * ∫ ω, steinIndicatorDeriv z (F ω) ^ 2 ∂P := integral_const_mul _ _
  have hi2 : ∫ _ : Ω, (1 / 2) * exp (-z ^ 2 / 2) ∂P = (1 / 2) * exp (-z ^ 2 / 2) := by simp
  have hi3 : ∫ ω, 2 * st.indicator (1 : Ω → ℝ) ω ∂P = 2 * P.real st := by
    rw [integral_const_mul, MeasureTheory.integral_indicator₀ hst, Pi.one_def, setIntegral_const,
      smul_eq_mul, mul_one]
  rw [integral_add hf12 hf3, integral_add hf1 hf2, hi1, hi2, hi3] at hmono
  linarith [exp_pos (-z ^ 2 / 2)]

private lemma sq_le_quarter_exp_of_le {a z : ℝ} (ha0 : 0 ≤ a)
    (ha : a ≤ (1 / 2) * exp (-z ^ 2 / 2)) : a ^ 2 ≤ (1 / 4) * exp (-z ^ 2 / 2) := by
  have hexp_sq : exp (-z ^ 2) ≤ exp (-z ^ 2 / 2) := exp_le_exp.mpr (by nlinarith [sq_nonneg z])
  calc a ^ 2 ≤ ((1 / 2) * exp (-z ^ 2 / 2)) ^ 2 := pow_le_pow_left₀ ha0 ha 2
    _ = (1 / 4) * exp (-z ^ 2) := by rw [mul_pow, ← exp_natCast_mul]; norm_num; ring
    _ ≤ (1 / 4) * exp (-z ^ 2 / 2) := by linarith

/-- One-sided `L²` bound on `F * steinIndicatorSol z ∘ F` for `z ≥ 0` in terms of
`exp (-z ^ 2 / 2)` and the upper half-tail probability `P.real {ω | z / 2 < F ω}`. -/
theorem integral_mul_steinIndicatorSol_sq_le_of_nonneg {F : Ω → ℝ} (hF : AEMeasurable F P)
    {z : ℝ} (hz : 0 ≤ z) :
    ∫ ω, (F ω * steinIndicatorSol z (F ω)) ^ 2 ∂P ≤
      9 * exp (-z ^ 2 / 2) + 4 * P.real {ω | z / 2 < F ω} := by
  let st : Set Ω := {ω | z / 2 < F ω}
  refine integral_mul_steinIndicatorSol_sq_half_le hF z
    (hF.nullMeasurableSet_preimage measurableSet_Ioi)
    (integral_steinIndicatorDeriv_sq_le_of_nonneg hF hz) fun ω ↦ ?_
  have hnn_ind : 0 ≤ st.indicator (1 : Ω → ℝ) ω := indicator_nonneg (fun _ _ ↦ zero_le_one) ω
  have hcdf1 := (TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero z).le
  by_cases hω : F ω ≤ z
  · rw [indicator_of_mem (mem_Iic.mpr hω), Pi.one_apply]
    have hc := gaussianQ_le_half_mul_exp_neg_sq_div_two hz
    rw [gaussianQ_eq_one_sub_cdf] at hc
    linarith [sq_le_quarter_exp_of_le (by linarith) hc]
  · have hmem : ω ∈ st := lt_of_le_of_lt (half_le_self hz) (lt_of_not_ge hω)
    have hcdf0 := (TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero z).le
    rw [indicator_of_notMem (by simp [hω]), zero_sub, neg_sq, indicator_of_mem hmem, Pi.one_apply]
    nlinarith [exp_pos (-z ^ 2 / 2)]

/-- Unified `L²` bound on `F * steinIndicatorSol z ∘ F` across all `z : ℝ`, derived from the
exact Stein identity `w * f_z(w) = f'_z(w) - (1_{w ≤ z} - Φ(z))`. -/
theorem integral_mul_steinIndicatorSol_sq_le {F : Ω → ℝ} (hF : AEMeasurable F P) (z : ℝ) :
    ∫ ω, (F ω * steinIndicatorSol z (F ω)) ^ 2 ∂P ≤
      9 * exp (-z ^ 2 / 2) + 4 * P.real {ω | |z| / 2 ≤ |F ω|} := by
  rcases le_or_gt 0 z with hz | hz
  · exact (integral_mul_steinIndicatorSol_sq_le_of_nonneg hF hz).trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (measureReal_gt_half_le_half_abs F hz) (by norm_num)))
  · let st : Set Ω := {ω | |z| / 2 ≤ |F ω|}
    refine integral_mul_steinIndicatorSol_sq_half_le hF z
      (hF.norm.nullMeasurableSet_preimage measurableSet_Ici)
      (integral_steinIndicatorDeriv_sq_le hF z) fun ω ↦ ?_
    have hnn_ind : 0 ≤ st.indicator (1 : Ω → ℝ) ω := indicator_nonneg (fun _ _ ↦ zero_le_one) ω
    have hcdf0 := (TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero z).le
    have hcdf1 := (TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero z).le
    by_cases hω : F ω ≤ z
    · have hmem : ω ∈ st := by
        rw [mem_ofPred_eq, abs_of_neg hz]; linarith [neg_le_abs (F ω)]
      rw [indicator_of_mem (mem_Iic.mpr hω), Pi.one_apply, indicator_of_mem hmem, Pi.one_apply]
      nlinarith [exp_pos (-z ^ 2 / 2)]
    · rw [indicator_of_notMem (by simp [hω]), zero_sub, neg_sq]
      have hc : cdf (gaussianReal 0 1) z ≤ (1 / 2) * exp (-z ^ 2 / 2) := by
        have hq := gaussianQ_le_half_mul_exp_neg_sq_div_two (neg_nonneg.mpr hz.le)
        rwa [gaussianQ_eq_cdf_neg, neg_neg, neg_sq] at hq
      linarith [sq_le_quarter_exp_of_le hcdf0 hc]

/-- One-sided tail comparison when `0 ≤ z`: `{z < F} ⊆ {|z| / 2 ≤ |F|}`. -/
theorem measureReal_gt_le_half_abs (F : Ω → ℝ) {z : ℝ} (hz : 0 ≤ z) :
    P.real {ω | z < F ω} ≤ P.real {ω | |z| / 2 ≤ |F ω|} := by
  refine measureReal_mono fun ω hω ↦ ?_
  rw [mem_ofPred_eq, abs_of_nonneg hz]
  exact (half_le_self hz).trans ((le_of_lt hω).trans (le_abs_self _))

/-- One-sided tail comparison when `z ≤ 0`: `{F ≤ z} ⊆ {|z| / 2 ≤ |F|}`. -/
theorem measureReal_le_le_half_abs (F : Ω → ℝ) {z : ℝ} (hz : z ≤ 0) :
    P.real {ω | F ω ≤ z} ≤ P.real {ω | |z| / 2 ≤ |F ω|} := by
  refine measureReal_mono fun ω hω ↦ ?_
  rw [mem_ofPred_eq] at hω ⊢
  rcases eq_or_lt_of_le hz with rfl | hz_lt
  · simp [abs_nonneg]
  · rw [abs_of_neg hz_lt]; linarith [neg_le_abs (F ω)]

/-- Cauchy–Schwarz `L²` transfer for `∫ |steinIndicatorDeriv z (F ω) * G ω| ∂P`. -/
theorem integral_abs_steinIndicatorDeriv_mul_le {F G : Ω → ℝ}
    (hF : AEMeasurable F P) (hG : MemLp G 2 P) (z : ℝ) :
    ∫ ω, |steinIndicatorDeriv z (F ω) * G ω| ∂P ≤
      √(4 * exp (-z ^ 2 / 2) + P.real {ω | |z| / 2 ≤ |F ω|}) * √(∫ ω, G ω ^ 2 ∂P) :=
  cs_integral_abs_mul
    (memLp_two_of_abs_le
      ((measurable_steinIndicatorDeriv z).comp_aemeasurable hF).aestronglyMeasurable
      fun ω ↦ abs_steinIndicatorDeriv_le_one z (F ω))
    hG (integral_steinIndicatorDeriv_sq_le hF z)

private lemma integral_abs_sol_indicator_mul_le {F G : Ω → ℝ}
    (hF : AEMeasurable F P) (hG : MemLp G 2 P) (z : ℝ)
    {t : Set Ω} (ht_null : NullMeasurableSet t P) {A B : ℝ}
    (hsol_sq : ∫ ω, (F ω * steinIndicatorSol z (F ω)) ^ 2 ∂P ≤ A) (ht_le : P.real t ≤ B)
    {g : Ω → ℝ} (hg_meas : AEStronglyMeasurable g P)
    (hg_le : ∀ ω, |g ω| ≤ |F ω * steinIndicatorSol z (F ω)| + |t.indicator (1 : Ω → ℝ) ω|) :
    ∫ ω, |g ω * G ω| ∂P ≤ (√A + √B) * √(∫ ω, G ω ^ 2 ∂P) := by
  have hsol_mlp : MemLp (fun ω ↦ F ω * steinIndicatorSol z (F ω)) 2 P :=
    memLp_two_of_abs_le
      ((measurable_id.mul (measurable_steinIndicatorSol z)).comp_aemeasurable
        hF).aestronglyMeasurable
      fun ω ↦ abs_mul_steinIndicatorSol_le_one z (F ω)
  have ht_mlp : MemLp (t.indicator (1 : Ω → ℝ)) 2 P := memLp_two_indicator_one ht_null
  have hmul_int : ∀ {u : Ω → ℝ}, MemLp u 2 P → Integrable (fun ω ↦ |u ω * G ω|) P := fun hu ↦
    ((memLp_two_abs hu).integrable_mul (memLp_two_abs hG)).congr
      (ae_of_all _ fun _ ↦ (abs_mul _ _).symm)
  have hint_sol := hmul_int hsol_mlp
  have hint_ind := hmul_int ht_mlp
  have hg_mlp : MemLp g 2 P := memLp_two_of_abs_le hg_meas (C := 2) fun ω ↦ by
    have h1 := abs_mul_steinIndicatorSol_le_one z (F ω)
    have h2 : |t.indicator (1 : Ω → ℝ) ω| ≤ 1 := by by_cases hω : ω ∈ t <;> simp [hω]
    exact (hg_le ω).trans (by linarith)
  have hint_lhs := hmul_int hg_mlp
  have hpt : ∀ ω, |g ω * G ω| ≤
      |F ω * steinIndicatorSol z (F ω) * G ω| + |t.indicator (1 : Ω → ℝ) ω * G ω| := fun ω ↦ by
    rw [abs_mul, abs_mul (F ω * steinIndicatorSol z (F ω)) (G ω),
      abs_mul (t.indicator (1 : Ω → ℝ) ω) (G ω)]
    exact (mul_le_mul_of_nonneg_right (hg_le ω) (abs_nonneg _)).trans_eq (by ring)
  have hmono := (integral_mono hint_lhs (hint_sol.add hint_ind) hpt).trans_eq
    (integral_add hint_sol hint_ind)
  have hcs1 := cs_integral_abs_mul hsol_mlp hG hsol_sq
  have ht_sq : ∫ ω, t.indicator (1 : Ω → ℝ) ω ^ 2 ∂P ≤ B := by
    have hsq : (fun ω ↦ t.indicator (1 : Ω → ℝ) ω ^ 2) = t.indicator (1 : Ω → ℝ) := by
      ext ω; by_cases hω : ω ∈ t <;> simp [hω]
    rwa [hsq, MeasureTheory.integral_indicator₀ ht_null, Pi.one_def, setIntegral_const,
      smul_eq_mul, mul_one]
  have hcs2 := cs_integral_abs_mul ht_mlp hG ht_sq
  linarith

/-- Cauchy–Schwarz `L²` transfer for `∫ |steinIndicatorFactor z (F ω) * G ω| ∂P`. -/
theorem integral_abs_steinIndicatorFactor_mul_le {F G : Ω → ℝ}
    (hF : AEMeasurable F P) (hG : MemLp G 2 P) (z : ℝ) :
    ∫ ω, |steinIndicatorFactor z (F ω) * G ω| ∂P ≤
      (√(9 * exp (-z ^ 2 / 2) + 4 * P.real {ω | |z| / 2 ≤ |F ω|}) +
        √(P.real {ω | |z| / 2 ≤ |F ω|})) * √(∫ ω, G ω ^ 2 ∂P) := by
  let t : Set Ω := if 0 ≤ z then {ω | z < F ω} else {ω | F ω ≤ z}
  have ht_null : NullMeasurableSet t P := by
    by_cases hz : 0 ≤ z
    · simp only [t, hz, ↓reduceIte]; exact hF.nullMeasurableSet_preimage measurableSet_Ioi
    · simp only [t, hz, ↓reduceIte]; exact hF.nullMeasurableSet_preimage measurableSet_Iic
  have ht_le : P.real t ≤ P.real {ω | |z| / 2 ≤ |F ω|} := by
    by_cases hz : 0 ≤ z
    · simp only [t, hz, ↓reduceIte]; exact measureReal_gt_le_half_abs F hz
    · simp only [t, hz, ↓reduceIte]; exact measureReal_le_le_half_abs F (le_of_not_ge hz)
  refine integral_abs_sol_indicator_mul_le hF hG z ht_null
    (integral_mul_steinIndicatorSol_sq_le hF z) ht_le
    (g := fun ω ↦ steinIndicatorFactor z (F ω))
    ((measurable_steinIndicatorFactor z).comp_aemeasurable hF).aestronglyMeasurable fun ω ↦ ?_
  have hind_eq : (if 0 ≤ z then (Set.Ioi z).indicator (1 : ℝ → ℝ) (F ω)
      else (Set.Iic z).indicator (1 : ℝ → ℝ) (F ω)) = t.indicator (1 : Ω → ℝ) ω := by
    by_cases hz : 0 ≤ z
    · simp only [t, hz, ↓reduceIte]; by_cases hω : z < F ω <;> simp [hω]
    · simp only [t, hz, ↓reduceIte]; by_cases hω : F ω ≤ z <;> simp [hω]
  rw [steinIndicatorFactor_apply, hind_eq]
  exact abs_add_le _ _

/-- Sign-corrected minus-branch `L²` Cauchy–Schwarz transfer for `z ≤ 0`: bounds
`∫ |(F ω * steinIndicatorSol z (F ω) - (Set.Iic z).indicator 1 (F ω)) * G ω| ∂P`. -/
theorem integral_abs_mul_steinIndicatorSol_sub_indicator_Iic_mul_le {F G : Ω → ℝ}
    (hF : AEMeasurable F P) (hG : MemLp G 2 P) {z : ℝ} (hz : z ≤ 0) :
    ∫ ω, |(F ω * steinIndicatorSol z (F ω) -
        (Set.Iic z).indicator (1 : ℝ → ℝ) (F ω)) * G ω| ∂P ≤
      (√(9 * exp (-z ^ 2 / 2) + 4 * P.real {ω | |z| / 2 ≤ |F ω|}) +
        √(P.real {ω | |z| / 2 ≤ |F ω|})) * √(∫ ω, G ω ^ 2 ∂P) := by
  let t : Set Ω := {ω | F ω ≤ z}
  have hm : Measurable fun w ↦
      w * steinIndicatorSol z w - (Set.Iic z).indicator (1 : ℝ → ℝ) w :=
    (measurable_id.mul (measurable_steinIndicatorSol z)).sub
      (measurable_const.indicator measurableSet_Iic)
  refine integral_abs_sol_indicator_mul_le hF hG z
    (hF.nullMeasurableSet_preimage measurableSet_Iic)
    (integral_mul_steinIndicatorSol_sq_le hF z) (measureReal_le_le_half_abs F hz)
    (g := fun ω ↦ F ω * steinIndicatorSol z (F ω) - (Set.Iic z).indicator (1 : ℝ → ℝ) (F ω))
    (hm.comp_aemeasurable hF).aestronglyMeasurable fun ω ↦ ?_
  have hind_eq : (Set.Iic z).indicator (1 : ℝ → ℝ) (F ω) = t.indicator (1 : Ω → ℝ) ω := by
    by_cases hω : F ω ≤ z <;> simp [t, hω]
  rw [hind_eq]
  exact abs_sub _ _

end SteinTransfer

/-! ### 5. Moment-to-Polynomial Decay and Exponential Concentration Transfers -/

section MomentAndTailTransfers

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Explicit moment-to-polynomial constant paired with `steinIndicatorDeriv`:
`2 ^ k * √(max 1 (4 * (2 ^ k * k!) + 2 ^ (2 * k) * M))`. -/
def steinIndicatorDerivMomentConst (k : ℕ) (M : ℝ) : ℝ :=
  2 ^ k * √(max 1 (4 * ((2 : ℝ) ^ k * k.factorial) + 2 ^ (2 * k) * M))

/-- Definitional equation for `steinIndicatorDerivMomentConst`. -/
lemma steinIndicatorDerivMomentConst_def (k : ℕ) (M : ℝ) :
    steinIndicatorDerivMomentConst k M =
      2 ^ k * √(max 1 (4 * ((2 : ℝ) ^ k * k.factorial) + 2 ^ (2 * k) * M)) := rfl

/-- Explicit moment-to-polynomial constant paired with `steinIndicatorFactor`:
`2 ^ k * √(max 1 (9 * (2 ^ k * k!) + 4 * 2 ^ (2 * k) * M)) + 2 ^ k * √(max 1 (2 ^ (2 * k) * M))`.
-/
def steinIndicatorFactorMomentConst (k : ℕ) (M : ℝ) : ℝ :=
  2 ^ k * √(max 1 (9 * ((2 : ℝ) ^ k * k.factorial) + 4 * (2 ^ (2 * k) * M))) +
    2 ^ k * √(max 1 (2 ^ (2 * k) * M))

/-- Definitional equation for `steinIndicatorFactorMomentConst`. -/
lemma steinIndicatorFactorMomentConst_def (k : ℕ) (M : ℝ) :
    steinIndicatorFactorMomentConst k M =
      2 ^ k * √(max 1 (9 * ((2 : ℝ) ^ k * k.factorial) + 4 * (2 ^ (2 * k) * M))) +
        2 ^ k * √(max 1 (2 ^ (2 * k) * M)) := rfl

/-- `steinIndicatorDerivMomentConst k M` is nonnegative. -/
theorem steinIndicatorDerivMomentConst_nonneg (k : ℕ) (M : ℝ) :
    0 ≤ steinIndicatorDerivMomentConst k M := by
  rw [steinIndicatorDerivMomentConst_def]; positivity

/-- `steinIndicatorFactorMomentConst k M` is nonnegative. -/
theorem steinIndicatorFactorMomentConst_nonneg (k : ℕ) (M : ℝ) :
    0 ≤ steinIndicatorFactorMomentConst k M := by
  rw [steinIndicatorFactorMomentConst_def]; positivity

/-- Unconditional Chen–Shao / Butzek–Eichelsbacher cutoff-to-polynomial comparison inequality:
for any `M : ℝ`, `k : ℕ`, and `z : ℝ`,
`min 1 (M / |z| ^ (2 * k)) ≤ 2 ^ (2 * k) * max 1 M / (1 + |z|) ^ (2 * k)`. -/
theorem min_one_div_pow_le (M : ℝ) (k : ℕ) (z : ℝ) :
    min (1 : ℝ) (M / |z| ^ (2 * k)) ≤ (2 ^ (2 * k) * max 1 M) / (1 + |z|) ^ (2 * k) := by
  have h1z_pos : 0 < 1 + |z| := by linarith [abs_nonneg z]
  by_cases hz : |z| ≤ 1
  · refine (min_le_left _ _).trans ?_
    rw [le_div_iff₀ (pow_pos h1z_pos _), one_mul]
    have hp : (1 + |z|) ^ (2 * k) ≤ (2 : ℝ) ^ (2 * k) := pow_le_pow_left₀ h1z_pos.le (by linarith) _
    exact hp.trans (le_mul_of_one_le_right (by positivity) (le_max_left 1 M))
  · have hz_pos : 0 < |z| := zero_lt_one.trans (lt_of_not_ge hz)
    refine (min_le_right _ _).trans ?_
    rw [div_le_div_iff₀ (pow_pos hz_pos _) (pow_pos h1z_pos _)]
    have hp : (1 + |z|) ^ (2 * k) ≤ 2 ^ (2 * k) * |z| ^ (2 * k) := by
      simpa [mul_pow] using pow_le_pow_left₀ h1z_pos.le (by linarith : 1 + |z| ≤ 2 * |z|) (2 * k)
    calc M * (1 + |z|) ^ (2 * k)
        ≤ max 1 M * (1 + |z|) ^ (2 * k) :=
            mul_le_mul_of_nonneg_right (le_max_right 1 M) (pow_nonneg h1z_pos.le _)
      _ ≤ max 1 M * (2 ^ (2 * k) * |z| ^ (2 * k)) := mul_le_mul_of_nonneg_left hp (by positivity)
      _ = 2 ^ (2 * k) * max 1 M * |z| ^ (2 * k) := by ring

/-- Existential cutoff-to-polynomial comparison inequality: for any `k : ℕ` and `C₁ > 0`, there
exists `C₂ > 0` such that `min 1 (C₁ / |z| ^ (2 * k)) ≤ C₂ / (1 + |z|) ^ (2 * k)` for all
`z : ℝ`. -/
theorem exists_min_one_div_pow_le (k : ℕ) {C₁ : ℝ} (hC₁ : 0 < C₁) :
    ∃ C₂ > 0, ∀ z : ℝ, min (1 : ℝ) (C₁ / |z| ^ (2 * k)) ≤ C₂ / (1 + |z|) ^ (2 * k) :=
  ⟨2 ^ (2 * k) * max 1 C₁, mul_pos (by positivity) (lt_max_of_lt_right hC₁),
    fun z ↦ min_one_div_pow_le C₁ k z⟩

private lemma sqrt_two_pow_two_mul (k : ℕ) : √((2 : ℝ) ^ (2 * k)) = (2 : ℝ) ^ k := by
  rw [mul_comm 2 k, pow_mul, sqrt_sq (by positivity)]

/-- Square-root version of `min_one_div_pow_le`:
`√(min 1 (M / |z| ^ (2 * k))) ≤ 2 ^ k * √(max 1 M) / (1 + |z|) ^ k`. -/
theorem sqrt_min_one_div_pow_le (M : ℝ) (k : ℕ) (z : ℝ) :
    √(min (1 : ℝ) (M / |z| ^ (2 * k))) ≤ (2 ^ k * √(max 1 M)) / (1 + |z|) ^ k := by
  refine (sqrt_le_sqrt (min_one_div_pow_le M k z)).trans_eq ?_
  have h1z_nn : 0 ≤ 1 + |z| := by linarith [abs_nonneg z]
  rw [sqrt_div (by positivity), sqrt_mul (by positivity), sqrt_two_pow_two_mul,
    show (1 + |z|) ^ (2 * k) = ((1 + |z|) ^ k) ^ 2 by rw [← pow_mul, mul_comm 2 k],
    sqrt_sq (pow_nonneg h1z_nn k)]

/-- Elementary factorial decay bound `exp (-z ^ 2 / 2) ≤ 2 ^ k * k! / |z| ^ (2 * k)` for all
`z ≠ 0` and `k : ℕ`. -/
theorem exp_neg_sq_div_two_le_div_pow (k : ℕ) {z : ℝ} (hz : z ≠ 0) :
    exp (-z ^ 2 / 2) ≤ ((2 : ℝ) ^ k * k.factorial) / |z| ^ (2 * k) := by
  have hz_pos : 0 < |z| := abs_pos.mpr hz
  have h0 : 0 ≤ z ^ 2 / 2 := by positivity
  have htaylor := Real.pow_div_factorial_le_exp (z ^ 2 / 2) h0 k
  rw [show -z ^ 2 / 2 = -(z ^ 2 / 2) by ring, exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _),
    div_mul_eq_mul_div, one_le_div (pow_pos hz_pos _)]
  have hmul_pow : (z ^ 2 / 2) ^ k = |z| ^ (2 * k) / (2 : ℝ) ^ k := by
    rw [div_pow, ← sq_abs z, ← pow_mul]
  rw [hmul_pow] at htaylor
  have hfac_pos : (0 : ℝ) < k.factorial := Nat.cast_pos.mpr k.factorial_pos
  calc |z| ^ (2 * k)
      = (2 : ℝ) ^ k * k.factorial * (|z| ^ (2 * k) / (2 : ℝ) ^ k / k.factorial) := by
          field_simp [hfac_pos.ne']
    _ ≤ (2 : ℝ) ^ k * k.factorial * exp (z ^ 2 / 2) :=
          mul_le_mul_of_nonneg_left htaylor (by positivity)

private lemma integral_pow_two_mul_nonneg {F : Ω → ℝ} {k : ℕ} {M : ℝ}
    (hM : ∫ ω, F ω ^ (2 * k) ∂P ≤ M) : 0 ≤ M := by
  have hnn : 0 ≤ ∫ ω, F ω ^ (2 * k) ∂P := integral_nonneg fun ω ↦ by
    rw [mul_comm 2 k, pow_mul]; exact sq_nonneg _
  exact hnn.trans hM

variable [IsProbabilityMeasure P]

/-- Markov moment inequality for half-threshold tails: if `∫ ω, F ω ^ (2 * k) ∂P ≤ M`, then
for `z ≠ 0`, `P.real {ω | |z| / 2 ≤ |F ω|} ≤ 2 ^ (2 * k) * M / |z| ^ (2 * k)`. -/
theorem measureReal_ge_half_le_div_pow_of_integral_pow_le {F : Ω → ℝ} {k : ℕ} {M : ℝ}
    (hint : Integrable (fun ω ↦ F ω ^ (2 * k)) P)
    (hM : ∫ ω, F ω ^ (2 * k) ∂P ≤ M) {z : ℝ} (hz : z ≠ 0) :
    P.real {ω | |z| / 2 ≤ |F ω|} ≤ (2 ^ (2 * k) * M) / |z| ^ (2 * k) := by
  have hpow_nonneg : ∀ ω, 0 ≤ F ω ^ (2 * k) := fun ω ↦ by
    rw [mul_comm 2 k, pow_mul]; exact sq_nonneg _
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (ae_of_all P hpow_nonneg) hint
    ((|z| / 2) ^ (2 * k))
  have hsub : {ω | |z| / 2 ≤ |F ω|} ⊆ {ω | (|z| / 2) ^ (2 * k) ≤ F ω ^ (2 * k)} := by
    intro ω hω
    rw [mem_ofPred_eq] at hω ⊢
    calc (|z| / 2) ^ (2 * k)
        ≤ |F ω| ^ (2 * k) := pow_le_pow_left₀ (by positivity) hω _
      _ = F ω ^ (2 * k) := by rw [pow_mul, sq_abs, ← pow_mul]
  have hsub_le : (|z| / 2) ^ (2 * k) * P.real {ω | |z| / 2 ≤ |F ω|} ≤ M :=
    (mul_le_mul_of_nonneg_left (measureReal_mono hsub) (by positivity)).trans (hmarkov.trans hM)
  rw [div_pow] at hsub_le
  rw [le_div_iff₀ (pow_pos (abs_pos.mpr hz) _)]
  calc P.real {ω | |z| / 2 ≤ |F ω|} * |z| ^ (2 * k)
      = 2 ^ (2 * k) * ((|z| ^ (2 * k) / 2 ^ (2 * k)) * P.real {ω | |z| / 2 ≤ |F ω|}) := by
          field_simp
    _ ≤ 2 ^ (2 * k) * M := mul_le_mul_of_nonneg_left hsub_le (by positivity)

private lemma sqrt_mul_exp_add_mul_measureReal_le {F : Ω → ℝ} {k : ℕ} {M a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hint : Integrable (fun ω ↦ F ω ^ (2 * k)) P)
    (hM : ∫ ω, F ω ^ (2 * k) ∂P ≤ M)
    (hge : a + b ≤ a * ((2 : ℝ) ^ k * k.factorial) + b * (2 ^ (2 * k) * M)) (z : ℝ) :
    √(a * exp (-z ^ 2 / 2) + b * P.real {ω | |z| / 2 ≤ |F ω|}) ≤
      2 ^ k * √(max 1 (a * ((2 : ℝ) ^ k * k.factorial) + b * (2 ^ (2 * k) * M))) /
        (1 + |z|) ^ k := by
  let C0 : ℝ := a * ((2 : ℝ) ^ k * k.factorial) + b * (2 ^ (2 * k) * M)
  have h1z_pos : 0 < (1 + |z|) ^ k := pow_pos (by linarith [abs_nonneg z]) k
  have hab_bound : a * exp (-z ^ 2 / 2) + b * P.real {ω | |z| / 2 ≤ |F ω|} ≤ a + b := by
    have hexp1 : exp (-z ^ 2 / 2) ≤ 1 := exp_le_one_iff.mpr (by nlinarith [sq_nonneg z])
    have hp1 : P.real {ω | |z| / 2 ≤ |F ω|} ≤ 1 := measureReal_le_one
    nlinarith [mul_le_mul_of_nonneg_left hexp1 ha, mul_le_mul_of_nonneg_left hp1 hb]
  by_cases hz : |z| ≤ 1
  · have hp1z : (1 + |z|) ^ k ≤ 2 ^ k :=
      pow_le_pow_left₀ (by linarith [abs_nonneg z]) (by linarith) _
    calc √(a * exp (-z ^ 2 / 2) + b * P.real {ω | |z| / 2 ≤ |F ω|})
        ≤ √(max 1 C0) := sqrt_le_sqrt ((hab_bound.trans hge).trans (le_max_right 1 C0))
      _ ≤ (2 ^ k / (1 + |z|) ^ k) * √(max 1 C0) :=
          le_mul_of_one_le_left (sqrt_nonneg _) ((one_le_div h1z_pos).mpr hp1z)
      _ = 2 ^ k * √(max 1 C0) / (1 + |z|) ^ k := by ring
  · have hz_gt : 1 < |z| := lt_of_not_ge hz
    have hz_ne : z ≠ 0 := by rintro rfl; norm_num at hz_gt
    have hexp := exp_neg_sq_div_two_le_div_pow k hz_ne
    have hmark := measureReal_ge_half_le_div_pow_of_integral_pow_le hint hM hz_ne
    have hleC0 : a * exp (-z ^ 2 / 2) + b * P.real {ω | |z| / 2 ≤ |F ω|} ≤ C0 / |z| ^ (2 * k) := by
      calc a * exp (-z ^ 2 / 2) + b * P.real {ω | |z| / 2 ≤ |F ω|}
          ≤ a * (((2 : ℝ) ^ k * k.factorial) / |z| ^ (2 * k)) +
              b * ((2 ^ (2 * k) * M) / |z| ^ (2 * k)) :=
              add_le_add (mul_le_mul_of_nonneg_left hexp ha) (mul_le_mul_of_nonneg_left hmark hb)
        _ = C0 / |z| ^ (2 * k) := by dsimp only [C0]; ring
    have hp2k : (1 + |z|) ^ (2 * k) ≤ 2 ^ (2 * k) * |z| ^ (2 * k) := by
      simpa [mul_pow] using
        pow_le_pow_left₀ (by linarith [abs_nonneg z]) (by linarith : 1 + |z| ≤ 2 * |z|) (2 * k)
    have hdiv : C0 / |z| ^ (2 * k) ≤ 2 ^ (2 * k) * max 1 C0 / (1 + |z|) ^ (2 * k) := by
      rw [div_le_div_iff₀ (pow_pos (abs_pos.mpr hz_ne) _)
        (pow_pos (by linarith [abs_nonneg z]) _)]
      calc C0 * (1 + |z|) ^ (2 * k)
          ≤ max 1 C0 * (1 + |z|) ^ (2 * k) :=
              mul_le_mul_of_nonneg_right (le_max_right 1 C0) (by positivity)
        _ ≤ max 1 C0 * (2 ^ (2 * k) * |z| ^ (2 * k)) :=
              mul_le_mul_of_nonneg_left hp2k (by positivity)
        _ = 2 ^ (2 * k) * max 1 C0 * |z| ^ (2 * k) := by ring
    refine (sqrt_le_sqrt (hleC0.trans hdiv)).trans_eq ?_
    have h1z_nn : 0 ≤ 1 + |z| := by linarith [abs_nonneg z]
    rw [sqrt_div (by positivity), sqrt_mul (by positivity), sqrt_two_pow_two_mul,
      show (1 + |z|) ^ (2 * k) = ((1 + |z|) ^ k) ^ 2 by rw [← pow_mul, mul_comm 2 k],
      sqrt_sq (pow_nonneg h1z_nn k)]

private lemma one_le_M_of_zero {F : Ω → ℝ} {M : ℝ} (hM : ∫ ω, F ω ^ (2 * 0) ∂P ≤ M) :
    1 ≤ M := by
  calc (1 : ℝ) = ∫ _ : Ω, (1 : ℝ) ∂P := by simp
    _ = ∫ ω, F ω ^ (2 * 0) ∂P := by simp
    _ ≤ M := hM

/-- Moment-to-polynomial decay for the combined Stein derivative upper bound
`√(4 * exp (-z ^ 2 / 2) + P.real {ω | |z| / 2 ≤ |F ω|})` under `∫ ω, F ω ^ (2 * k) ∂P ≤ M`. -/
theorem sqrt_four_exp_add_measureReal_le_of_integral_pow_le {F : Ω → ℝ} {k : ℕ} {M : ℝ}
    (hint : Integrable (fun ω ↦ F ω ^ (2 * k)) P) (hM : ∫ ω, F ω ^ (2 * k) ∂P ≤ M) (z : ℝ) :
    √(4 * exp (-z ^ 2 / 2) + P.real {ω | |z| / 2 ≤ |F ω|}) ≤
      steinIndicatorDerivMomentConst k M / (1 + |z|) ^ k := by
  have hm0 := integral_pow_two_mul_nonneg hM
  have hge : (4 : ℝ) + 1 ≤ 4 * ((2 : ℝ) ^ k * k.factorial) + 1 * (2 ^ (2 * k) * M) := by
    rcases k.eq_zero_or_pos with rfl | hkpos
    · have := one_le_M_of_zero hM; simp; linarith
    · have h2k : (2 : ℝ) ≤ 2 ^ k := by simpa using pow_le_pow_right₀ one_le_two hkpos
      have hk1 : (1 : ℝ) ≤ k.factorial := by exact_mod_cast k.factorial_pos
      nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 2 ^ (2 * k)) hm0]
  simpa only [steinIndicatorDerivMomentConst_def, one_mul] using
    sqrt_mul_exp_add_mul_measureReal_le (by positivity) zero_le_one hint hM hge z

/-- Moment-to-polynomial `L²` bound on `steinIndicatorDeriv z ∘ F`: under
`∫ ω, F ω ^ (2 * k) ∂P ≤ M`, `√(∫ ω, steinIndicatorDeriv z (F ω) ^ 2 ∂P)` is bounded by
`steinIndicatorDerivMomentConst k M / (1 + |z|) ^ k`. -/
theorem sqrt_integral_steinIndicatorDeriv_sq_le_of_integral_pow_le {F : Ω → ℝ}
    (hF : AEMeasurable F P) {k : ℕ} {M : ℝ}
    (hint : Integrable (fun ω ↦ F ω ^ (2 * k)) P) (hM : ∫ ω, F ω ^ (2 * k) ∂P ≤ M) (z : ℝ) :
    √(∫ ω, steinIndicatorDeriv z (F ω) ^ 2 ∂P) ≤
      steinIndicatorDerivMomentConst k M / (1 + |z|) ^ k :=
  (sqrt_le_sqrt (integral_steinIndicatorDeriv_sq_le hF z)).trans
    (sqrt_four_exp_add_measureReal_le_of_integral_pow_le hint hM z)

/-- Moment-to-polynomial tail-probability bound: under `∫ ω, F ω ^ (2 * k) ∂P ≤ M`,
`√(P.real {ω | |z| / 2 ≤ |F ω|}) ≤ 2 ^ k * √(max 1 (2 ^ (2 * k) * M)) / (1 + |z|) ^ k`
for all `z : ℝ`. -/
theorem sqrt_measureReal_ge_half_le_of_integral_pow_le {F : Ω → ℝ} {k : ℕ} {M : ℝ}
    (hint : Integrable (fun ω ↦ F ω ^ (2 * k)) P) (hM : ∫ ω, F ω ^ (2 * k) ∂P ≤ M) (z : ℝ) :
    √(P.real {ω | |z| / 2 ≤ |F ω|}) ≤
      (2 ^ k * √(max 1 (2 ^ (2 * k) * M))) / (1 + |z|) ^ k := by
  by_cases hz : z = 0
  · subst hz
    have hp1 : √(P.real {ω | |(0 : ℝ)| / 2 ≤ |F ω|}) ≤ 1 :=
      (sqrt_le_sqrt measureReal_le_one).trans_eq sqrt_one
    have h1_le : 1 ≤ 2 ^ k * √(max 1 (2 ^ (2 * k) * M)) :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two)
        ((sqrt_one.symm.le).trans (sqrt_le_sqrt (le_max_left 1 _)))
    simpa using hp1.trans h1_le
  · have hmin : P.real {ω | |z| / 2 ≤ |F ω|} ≤
        min (1 : ℝ) ((2 ^ (2 * k) * M) / |z| ^ (2 * k)) :=
      le_min measureReal_le_one (measureReal_ge_half_le_div_pow_of_integral_pow_le hint hM hz)
    exact (sqrt_le_sqrt hmin).trans (sqrt_min_one_div_pow_le (2 ^ (2 * k) * M) k z)

/-- Moment-to-polynomial `L²` bound on `F * steinIndicatorSol z ∘ F` + half-tail indicator under
`∫ ω, F ω ^ (2 * k) ∂P ≤ M`. -/
theorem sqrt_integral_mul_steinIndicatorSol_add_tail_le_of_integral_pow_le {F : Ω → ℝ}
    {k : ℕ} {M : ℝ}
    (hint : Integrable (fun ω ↦ F ω ^ (2 * k)) P) (hM : ∫ ω, F ω ^ (2 * k) ∂P ≤ M) (z : ℝ) :
    √(9 * exp (-z ^ 2 / 2) + 4 * P.real {ω | |z| / 2 ≤ |F ω|}) +
        √(P.real {ω | |z| / 2 ≤ |F ω|}) ≤
      steinIndicatorFactorMomentConst k M / (1 + |z|) ^ k := by
  have hm0 := integral_pow_two_mul_nonneg hM
  have hge : (9 : ℝ) + 4 ≤ 9 * ((2 : ℝ) ^ k * k.factorial) + 4 * (2 ^ (2 * k) * M) := by
    rcases k.eq_zero_or_pos with rfl | hkpos
    · have := one_le_M_of_zero hM; simp; linarith
    · have h2k : (2 : ℝ) ≤ 2 ^ k := by simpa using pow_le_pow_right₀ one_le_two hkpos
      have hk1 : (1 : ℝ) ≤ k.factorial := by exact_mod_cast k.factorial_pos
      nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 2 ^ (2 * k)) hm0]
  have hpart1 := sqrt_mul_exp_add_mul_measureReal_le (by positivity) (by positivity) hint hM hge z
  have hpart2 := sqrt_measureReal_ge_half_le_of_integral_pow_le hint hM z
  refine (add_le_add hpart1 hpart2).trans_eq ?_
  rw [steinIndicatorFactorMomentConst_def]; ring

/-- Polynomial-moment Cauchy–Schwarz transfer for `∫ |steinIndicatorDeriv z (F ω) * G ω| ∂P`. -/
theorem integral_abs_steinIndicatorDeriv_mul_le_of_integral_pow_le {F G : Ω → ℝ}
    (hF : AEMeasurable F P) (hG : MemLp G 2 P) {k : ℕ} {M : ℝ}
    (hint : Integrable (fun ω ↦ F ω ^ (2 * k)) P) (hM : ∫ ω, F ω ^ (2 * k) ∂P ≤ M) (z : ℝ) :
    ∫ ω, |steinIndicatorDeriv z (F ω) * G ω| ∂P ≤
      (steinIndicatorDerivMomentConst k M / (1 + |z|) ^ k) * √(∫ ω, G ω ^ 2 ∂P) :=
  (integral_abs_steinIndicatorDeriv_mul_le hF hG z).trans
    (mul_le_mul_of_nonneg_right (sqrt_four_exp_add_measureReal_le_of_integral_pow_le hint hM z)
      (sqrt_nonneg _))

/-- Polynomial-moment Cauchy–Schwarz transfer for `∫ |steinIndicatorFactor z (F ω) * G ω| ∂P`. -/
theorem integral_abs_steinIndicatorFactor_mul_le_of_integral_pow_le {F G : Ω → ℝ}
    (hF : AEMeasurable F P) (hG : MemLp G 2 P) {k : ℕ} {M : ℝ}
    (hint : Integrable (fun ω ↦ F ω ^ (2 * k)) P) (hM : ∫ ω, F ω ^ (2 * k) ∂P ≤ M) (z : ℝ) :
    ∫ ω, |steinIndicatorFactor z (F ω) * G ω| ∂P ≤
      (steinIndicatorFactorMomentConst k M / (1 + |z|) ^ k) * √(∫ ω, G ω ^ 2 ∂P) :=
  (integral_abs_steinIndicatorFactor_mul_le hF hG z).trans
    (mul_le_mul_of_nonneg_right
      (sqrt_integral_mul_steinIndicatorSol_add_tail_le_of_integral_pow_le hint hM z)
      (sqrt_nonneg _))

/-- Polynomial-moment Cauchy–Schwarz transfer for the minus-branch `z ≤ 0` factor
`F * steinIndicatorSol z ∘ F - 1_{F ≤ z}`. -/
theorem integral_abs_mul_steinIndicatorSol_sub_indicator_Iic_mul_le_of_integral_pow_le
    {F G : Ω → ℝ} (hF : AEMeasurable F P) (hG : MemLp G 2 P) {k : ℕ} {M : ℝ}
    (hint : Integrable (fun ω ↦ F ω ^ (2 * k)) P) (hM : ∫ ω, F ω ^ (2 * k) ∂P ≤ M)
    {z : ℝ} (hz : z ≤ 0) :
    ∫ ω, |(F ω * steinIndicatorSol z (F ω) -
        (Set.Iic z).indicator (1 : ℝ → ℝ) (F ω)) * G ω| ∂P ≤
      (steinIndicatorFactorMomentConst k M / (1 + |z|) ^ k) * √(∫ ω, G ω ^ 2 ∂P) :=
  (integral_abs_mul_steinIndicatorSol_sub_indicator_Iic_mul_le hF hG hz).trans
    (mul_le_mul_of_nonneg_right
      (sqrt_integral_mul_steinIndicatorSol_add_tail_le_of_integral_pow_le hint hM z)
      (sqrt_nonneg _))

private lemma sqrt_four_exp_add_le_of_le (z : ℝ) {T B : ℝ} (hTB : T ≤ B) :
    √(4 * exp (-z ^ 2 / 2) + T) ≤ 2 * exp (-z ^ 2 / 4) + √B := by
  have h4eq : (2 * exp (-z ^ 2 / 4)) ^ 2 = 4 * exp (-z ^ 2 / 2) := by
    rw [mul_exp_neg_sq_div_four_sq]; norm_num
  have hsum := sqrt_add_le_sqrt_add ((2 * exp (-z ^ 2 / 4)) ^ 2) B
  rw [sqrt_sq (by positivity)] at hsum
  exact (sqrt_le_sqrt (by linarith)).trans hsum

private lemma sqrt_nine_exp_add_four_add_sqrt_le_of_le (z : ℝ) {T B : ℝ} (hTB : T ≤ B) :
    √(9 * exp (-z ^ 2 / 2) + 4 * T) + √T ≤ 3 * exp (-z ^ 2 / 4) + 3 * √B := by
  have h9eq : (3 * exp (-z ^ 2 / 4)) ^ 2 = 9 * exp (-z ^ 2 / 2) := by
    rw [mul_exp_neg_sq_div_four_sq]; norm_num
  have hsum := sqrt_add_le_sqrt_add ((3 * exp (-z ^ 2 / 4)) ^ 2) (4 * B)
  rw [sqrt_sq (by positivity),
    show √(4 * B) = 2 * √B by
      rw [sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq zero_le_two]] at hsum
  have hsq1 : √(9 * exp (-z ^ 2 / 2) + 4 * T) ≤ 3 * exp (-z ^ 2 / 4) + 2 * √B :=
    (sqrt_le_sqrt (by linarith)).trans hsum
  linarith [sqrt_le_sqrt hTB]

/-- Exponential-concentration square-root transfer for `steinIndicatorDeriv`: if
`P.real {ω | |z| / 2 ≤ |F ω|} ≤ B`, then
`∫ |steinIndicatorDeriv z (F ω) * G ω| ∂P ≤ (2 * exp (-z ^ 2 / 4) + √B) * √(∫ G ^ 2 ∂P)`. -/
theorem integral_abs_steinIndicatorDeriv_mul_le_of_tail_le {F G : Ω → ℝ}
    (hF : AEMeasurable F P) (hG : MemLp G 2 P) {B : ℝ} (z : ℝ)
    (htail : P.real {ω | |z| / 2 ≤ |F ω|} ≤ B) :
    ∫ ω, |steinIndicatorDeriv z (F ω) * G ω| ∂P ≤
      (2 * exp (-z ^ 2 / 4) + √B) * √(∫ ω, G ω ^ 2 ∂P) :=
  (integral_abs_steinIndicatorDeriv_mul_le hF hG z).trans
    (mul_le_mul_of_nonneg_right (sqrt_four_exp_add_le_of_le z htail) (sqrt_nonneg _))

/-- Exponential-concentration square-root transfer for `steinIndicatorFactor`: if
`P.real {ω | |z| / 2 ≤ |F ω|} ≤ B`, then
`∫ |steinIndicatorFactor z (F ω) * G ω| ∂P ≤ (3 * exp (-z ^ 2 / 4) + 3 * √B) * √(∫ G ^ 2 ∂P)`. -/
theorem integral_abs_steinIndicatorFactor_mul_le_of_tail_le {F G : Ω → ℝ}
    (hF : AEMeasurable F P) (hG : MemLp G 2 P) {B : ℝ} (z : ℝ)
    (htail : P.real {ω | |z| / 2 ≤ |F ω|} ≤ B) :
    ∫ ω, |steinIndicatorFactor z (F ω) * G ω| ∂P ≤
      (3 * exp (-z ^ 2 / 4) + 3 * √B) * √(∫ ω, G ω ^ 2 ∂P) :=
  (integral_abs_steinIndicatorFactor_mul_le hF hG z).trans
    (mul_le_mul_of_nonneg_right (sqrt_nine_exp_add_four_add_sqrt_le_of_le z htail)
      (sqrt_nonneg _))

/-- Exponential-concentration square-root transfer for the minus-branch `z ≤ 0` factor
`F * steinIndicatorSol z ∘ F - 1_{F ≤ z}` under `P.real {ω | |z| / 2 ≤ |F ω|} ≤ B`. -/
theorem integral_abs_mul_steinIndicatorSol_sub_indicator_Iic_mul_le_of_tail_le
    {F G : Ω → ℝ} (hF : AEMeasurable F P) (hG : MemLp G 2 P) {z : ℝ} (hz : z ≤ 0) {B : ℝ}
    (htail : P.real {ω | |z| / 2 ≤ |F ω|} ≤ B) :
    ∫ ω, |(F ω * steinIndicatorSol z (F ω) -
        (Set.Iic z).indicator (1 : ℝ → ℝ) (F ω)) * G ω| ∂P ≤
      (3 * exp (-z ^ 2 / 4) + 3 * √B) * √(∫ ω, G ω ^ 2 ∂P) :=
  (integral_abs_mul_steinIndicatorSol_sub_indicator_Iic_mul_le hF hG hz).trans
    (mul_le_mul_of_nonneg_right (sqrt_nine_exp_add_four_add_sqrt_le_of_le z htail)
      (sqrt_nonneg _))

/-- One-sided (`0 ≤ z`) exponential-concentration square-root transfer for `steinIndicatorDeriv`
under `P.real {ω | z / 2 < F ω} ≤ B`. -/
theorem integral_abs_steinIndicatorDeriv_mul_le_of_nonneg_of_tail_le {F G : Ω → ℝ}
    (hF : AEMeasurable F P) (hG : MemLp G 2 P) {z : ℝ} (hz : 0 ≤ z) {B : ℝ}
    (htail : P.real {ω | z / 2 < F ω} ≤ B) :
    ∫ ω, |steinIndicatorDeriv z (F ω) * G ω| ∂P ≤
      (2 * exp (-z ^ 2 / 4) + √B) * √(∫ ω, G ω ^ 2 ∂P) := by
  have hcs := cs_integral_abs_mul
    (memLp_two_of_abs_le
      ((measurable_steinIndicatorDeriv z).comp_aemeasurable hF).aestronglyMeasurable
      fun ω ↦ abs_steinIndicatorDeriv_le_one z (F ω))
    hG (integral_steinIndicatorDeriv_sq_le_of_nonneg hF hz)
  exact hcs.trans
    (mul_le_mul_of_nonneg_right (sqrt_four_exp_add_le_of_le z htail) (sqrt_nonneg _))

/-- One-sided (`0 ≤ z`) exponential-concentration square-root transfer for `steinIndicatorFactor`
under `P.real {ω | z / 2 < F ω} ≤ B`. -/
theorem integral_abs_steinIndicatorFactor_mul_le_of_nonneg_of_tail_le {F G : Ω → ℝ}
    (hF : AEMeasurable F P) (hG : MemLp G 2 P) {z : ℝ} (hz : 0 ≤ z) {B : ℝ}
    (htail : P.real {ω | z / 2 < F ω} ≤ B) :
    ∫ ω, |steinIndicatorFactor z (F ω) * G ω| ∂P ≤
      (3 * exp (-z ^ 2 / 4) + 3 * √B) * √(∫ ω, G ω ^ 2 ∂P) := by
  let t : Set Ω := {ω | z < F ω}
  have ht_le : P.real t ≤ P.real {ω | z / 2 < F ω} :=
    measureReal_mono (fun ω (hω : z < F ω) ↦ lt_of_le_of_lt (half_le_self hz) hω)
      (measure_ne_top P _)
  have hbase := integral_abs_sol_indicator_mul_le hF hG z
    (hF.nullMeasurableSet_preimage measurableSet_Ioi)
    (integral_mul_steinIndicatorSol_sq_le_of_nonneg hF hz) ht_le
    (g := fun ω ↦ steinIndicatorFactor z (F ω))
    ((measurable_steinIndicatorFactor z).comp_aemeasurable hF).aestronglyMeasurable
    fun ω ↦ by
      rw [steinIndicatorFactor_of_nonneg hz]
      have hind_eq : (Set.Ioi z).indicator (1 : ℝ → ℝ) (F ω) = t.indicator (1 : Ω → ℝ) ω := by
        by_cases hω : z < F ω <;> simp [t, hω]
      rw [hind_eq]
      exact abs_add_le _ _
  exact hbase.trans
    (mul_le_mul_of_nonneg_right (sqrt_nine_exp_add_four_add_sqrt_le_of_le z htail)
      (sqrt_nonneg _))

end MomentAndTailTransfers

/-! ### 6. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Concrete positive and negative non-vacuity witnesses for `steinIndicatorSol` and
`steinIndicatorDeriv` on `gaussianReal 0 1`. -/
theorem exists_steinIndicator_gaussianReal_witness :
    (∀ z : ℝ, (gaussianReal 0 1).real {x | x ≤ z} - cdf (gaussianReal 0 1) z = 0) ∧
      (0 < steinIndicatorSol 0 0 ∧ 0 < steinIndicatorDeriv 0 0 ∧
        normalSteinOp (steinIndicatorSol 0) 0 ≠
          (Set.Iic (0 : ℝ)).indicator (1 : ℝ → ℝ) 0 - cdf (gaussianReal 0 1) 0) := by
  refine ⟨fun z ↦ ?_, steinIndicatorSol_pos 0 0, steinIndicatorDeriv_pos_of_le le_rfl,
    not_normalSteinOp_steinIndicatorSol_self 0⟩
  rw [show {x : ℝ | x ≤ z} = Iic z from rfl, ← cdf_eq_real, sub_self]

end Witnesses

end ProbabilityTheory

end
