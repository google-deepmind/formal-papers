module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import TauCeti.Probability.Distributions.Rademacher.Basic

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Compactness.Compact

/-!
# Prawitz's Symmetric Smoothing Inequality

This module formalizes Prawitz's (1972) characteristic-function smoothing inequality for symmetric
real probability distributions via Vaaler's (1985) trigonometric formulation of Beurling's
minorant kernel under standard Lean axioms.

1. **Prawitz's smoothing kernel**: `ProbabilityTheory.prawitzKernel`, its boundary values at `0`
   and `1`, interior trigonometric formula on `(0, 1)`, joint continuity on `[0, 1] × ℝ × ℝ`,
   measurability, and interval integrability.
2. **Beurling minorant integrand and elementary minorant inequality**:
   `ProbabilityTheory.beurlingKernelIntegrand`, the exact cosine-averaging identity relating
   `prawitzKernel` to shifted `beurlingKernelIntegrand` evaluations, parametric continuity of its
   integral over `[0, 1]`, and Beurling's pointwise minorant inequality
   `1 / 2 - ∫ u in 0..1, beurlingKernelIntegrand u z ≤ if 0 < z then 1 else 0`, proved completely
   elementarily via Dirichlet-kernel telescoping, half-period Riemann–Lebesgue cancellation, and
   finite Fourier Bessel bounds.
3. **Prawitz's symmetric smoothing inequality**: real-part cosine representation of `charFun` and
   `ProbabilityTheory.le_measureReal_Ioi_of_isNegInvariant` bounding the open upper tail
   `μ.real (Set.Ioi x)` of any negation-invariant real probability measure `μ` from below, together
   with a positive Rademacher witness and a symmetry-sharpness counterexample on `dirac (-1)`.

## Main declarations

* `ProbabilityTheory.prawitzKernel`, `ProbabilityTheory.prawitzKernel_def`,
  `ProbabilityTheory.prawitzKernel_zero_left`, `ProbabilityTheory.prawitzKernel_one_left`,
  `ProbabilityTheory.prawitzKernel_of_mem_Ioo`, `ProbabilityTheory.prawitzKernel_zero_mid`,
  `ProbabilityTheory.prawitzKernel_zero_right`, `ProbabilityTheory.continuousOn_prawitzKernel`,
  `ProbabilityTheory.measurable_prawitzKernel`,
  `ProbabilityTheory.intervalIntegrable_prawitzKernel`.
* `ProbabilityTheory.beurlingKernelIntegrand`,
  `ProbabilityTheory.prawitzKernel_mul_cos_eq_beurlingKernelIntegrand`,
  `ProbabilityTheory.one_half_sub_integral_beurlingKernelIntegrand_le`.
* `ProbabilityTheory.charFun_re_eq_integral_cos`,
  `ProbabilityTheory.charFun_eq_integral_cos_of_isNegInvariant`,
  `ProbabilityTheory.le_measureReal_Ioi_of_isNegInvariant`.
* `ProbabilityTheory.prawitz_smoothing_rademacherMeasure_witness`,
  `ProbabilityTheory.not_prawitz_smoothing_dirac_neg_one`.

## Source correspondence

H. Prawitz, *Limits for a distribution, if the characteristic function is given in a finite
domain*, Scandinavian Actuarial Journal 1972(2):138–154, 1972; J. D. Vaaler, *Some extremal
functions in Fourier analysis*, Bull. Amer. Math. Soc. 12(2):183–216, 1985:
-:
  `ProbabilityTheory.prawitzKernel`, `ProbabilityTheory.continuousOn_prawitzKernel_uncurry`,
  `ProbabilityTheory.continuousOn_prawitzKernel`, `ProbabilityTheory.measurable_prawitzKernel`,
  `ProbabilityTheory.intervalIntegrable_prawitzKernel`.
-
:
  `ProbabilityTheory.beurlingKernelIntegrand`,
  `ProbabilityTheory.prawitzKernel_mul_cos_eq_beurlingKernelIntegrand`,
  `ProbabilityTheory.continuous_integral_beurlingKernelIntegrand`,
  `ProbabilityTheory.one_half_sub_integral_beurlingKernelIntegrand_le`.
-:
  `ProbabilityTheory.charFun_re_eq_integral_cos`,
  `ProbabilityTheory.charFun_eq_integral_cos_of_isNegInvariant`,
  `ProbabilityTheory.le_measureReal_Ioi_of_isNegInvariant`,
  `ProbabilityTheory.prawitz_smoothing_rademacherMeasure_witness`,
  `ProbabilityTheory.not_prawitz_smoothing_dirac_neg_one`.

## References

* Vojtěch Dvořák, Ohad Klein, *Probability Mass of Rademacher Sums Beyond One Standard
  Deviation*, arXiv:2104.10005 (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped Topology

namespace ProbabilityTheory

/-! ### 1. Prawitz's smoothing kernel -/

private lemma mul_sinc_eq_sin (y : ℝ) : y * Real.sinc y = Real.sin y := by
  rw [Real.sinc_apply]; split_ifs with hy <;> simp [hy, mul_div_cancel₀]

/-- Prawitz's smoothing kernel on `[0, 1]`, continuously extended by `1 + T * x / π` at `u = 0`
and `0` at `u = 1` (and `0` outside `[0, 1]`). -/
noncomputable def prawitzKernel (u x T : ℝ) : ℝ :=
  if u = 0 then 1 + T * x / Real.pi
  else if u ∈ Set.Ioo 0 1 then
    (1 - u) * Real.sin (Real.pi * u + T * u * x) / Real.sin (Real.pi * u) +
      Real.sin (T * u * x) / Real.pi
  else 0

/-- Unfolding equation for `prawitzKernel`. -/
theorem prawitzKernel_def (u x T : ℝ) :
    prawitzKernel u x T =
      if u = 0 then 1 + T * x / Real.pi
      else if u ∈ Set.Ioo 0 1 then
        (1 - u) * Real.sin (Real.pi * u + T * u * x) / Real.sin (Real.pi * u) +
          Real.sin (T * u * x) / Real.pi
      else 0 := by
  rfl

/-- Boundary value of `prawitzKernel` at `u = 0`. -/
@[simp]
theorem prawitzKernel_zero_left (x T : ℝ) : prawitzKernel 0 x T = 1 + T * x / Real.pi := by
  simp [prawitzKernel]

/-- Boundary value of `prawitzKernel` at `u = 1`. -/
@[simp]
theorem prawitzKernel_one_left (x T : ℝ) : prawitzKernel 1 x T = 0 := by
  simp [prawitzKernel]

/-- Interior trigonometric formula for `prawitzKernel` on `Set.Ioo 0 1`. -/
theorem prawitzKernel_of_mem_Ioo {u : ℝ} (hu : u ∈ Set.Ioo 0 1) (x T : ℝ) :
    prawitzKernel u x T =
      (1 - u) * Real.sin (Real.pi * u + T * u * x) / Real.sin (Real.pi * u) +
        Real.sin (T * u * x) / Real.pi := by
  simp [prawitzKernel, ne_of_gt hu.1, hu]

/-- Interior trigonometric formula for `prawitzKernel` under strict inequalities. -/
@[simp]
theorem prawitzKernel_of_pos_of_lt_one {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) (x T : ℝ) :
    prawitzKernel u x T =
      (1 - u) * Real.sin (Real.pi * u + T * u * x) / Real.sin (Real.pi * u) +
        Real.sin (T * u * x) / Real.pi :=
  prawitzKernel_of_mem_Ioo ⟨hu0, hu1⟩ x T

/-- `prawitzKernel` vanishes for `u < 0`. -/
theorem prawitzKernel_of_lt_zero {u : ℝ} (hu : u < 0) (x T : ℝ) : prawitzKernel u x T = 0 := by
  have hIoo : u ∉ Set.Ioo 0 1 := fun h ↦ not_lt_of_gt hu h.1
  simp [prawitzKernel, ne_of_lt hu, hIoo]

/-- `prawitzKernel` vanishes for `1 < u`. -/
theorem prawitzKernel_of_one_lt {u : ℝ} (hu : 1 < u) (x T : ℝ) : prawitzKernel u x T = 0 := by
  have hIoo : u ∉ Set.Ioo 0 1 := fun h ↦ not_lt_of_gt hu h.2
  simp [prawitzKernel, (by linarith : u ≠ 0), hIoo]

/-- At threshold `x = 0`, `prawitzKernel u 0 T` reduces to `1 - u` on `[0, 1]`. -/
theorem prawitzKernel_zero_mid {u : ℝ} (hu : u ∈ Set.Icc 0 1) (T : ℝ) :
    prawitzKernel u 0 T = 1 - u := by
  rcases eq_or_lt_of_le hu.1 with rfl | hu0
  · simp
  · rcases eq_or_lt_of_le hu.2 with rfl | hu1
    · simp
    · have hs : Real.sin (Real.pi * u) ≠ 0 :=
        (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hu0) (by nlinarith [Real.pi_pos])).ne'
      rw [prawitzKernel_of_mem_Ioo ⟨hu0, hu1⟩]; simp [mul_div_cancel_right₀ _ hs]

/-- At bandwidth `T = 0`, `prawitzKernel u x 0` reduces to `1 - u` on `[0, 1]`. -/
theorem prawitzKernel_zero_right {u : ℝ} (hu : u ∈ Set.Icc 0 1) (x : ℝ) :
    prawitzKernel u x 0 = 1 - u := by
  rcases eq_or_lt_of_le hu.1 with rfl | hu0
  · simp
  · rcases eq_or_lt_of_le hu.2 with rfl | hu1
    · simp
    · have hs : Real.sin (Real.pi * u) ≠ 0 :=
        (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hu0) (by nlinarith [Real.pi_pos])).ne'
      rw [prawitzKernel_of_mem_Ioo ⟨hu0, hu1⟩]; simp [mul_div_cancel_right₀ _ hs]

private lemma continuousOn_div_sin_pi {g g₀ : ℝ → ℝ} (hg : Continuous g) (hg₀ : Continuous g₀)
    (h_eq : ∀ u ∈ Set.Ioo (0 : ℝ) 1, u * g₀ u = g u) :
    ContinuousOn
      (fun u ↦ if u = 0 then g₀ 0 / Real.pi
        else if u ∈ Set.Ioo 0 1 then (1 - u) * g u / Real.sin (Real.pi * u)
        else g 1 / Real.pi) (Set.Icc 0 1) := by
  let H : ℝ → ℝ := fun u ↦ if u = 0 then g₀ 0 / Real.pi
    else if u ∈ Set.Ioo 0 1 then (1 - u) * g u / Real.sin (Real.pi * u) else g 1 / Real.pi
  change ContinuousOn H (Set.Icc 0 1)
  intro u₀ hu₀
  rcases lt_or_ge u₀ (3 / 4) with hu_lt | hu_ge
  · let f₀ : ℝ → ℝ := fun u ↦ (1 - u) * g₀ u / (Real.pi * Real.sinc (Real.pi * u))
    have hden : Real.pi * Real.sinc (Real.pi * u₀) ≠ 0 :=
      mul_ne_zero Real.pi_ne_zero (Real.sinc_pos <| by
        rw [abs_of_nonneg (mul_nonneg Real.pi_pos.le hu₀.1)]; nlinarith [Real.pi_pos, hu_lt]).ne'
    have hf₀ : ContinuousAt f₀ u₀ := by unfold f₀; fun_prop (disch := assumption)
    have hm : ∀ u ∈ Set.Icc (0 : ℝ) (3 / 4), H u = f₀ u := fun u hu ↦ by
      rcases eq_or_lt_of_le hu.1 with rfl | hu0
      · simp [f₀, H]
      · have hs : Real.sinc (Real.pi * u) ≠ 0 := (Real.sinc_pos <| by
          rw [abs_of_pos (mul_pos Real.pi_pos hu0)]; nlinarith [Real.pi_pos, hu.2]).ne'
        have hIoo : u ∈ Set.Ioo 0 1 := ⟨hu0, by linarith [hu.2]⟩
        simp only [f₀, H, ne_of_gt hu0, ↓reduceIte, hIoo]
        rw [← h_eq u hIoo, ← mul_sinc_eq_sin (Real.pi * u)]
        field_simp [ne_of_gt hu0, Real.pi_ne_zero, hs]
    exact hf₀.continuousWithinAt.congr_of_eventuallyEq (by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (isOpen_Iio.mem_nhds hu_lt)]
        with u h1 h2; exact hm u ⟨h1.1, h2.le⟩) (hm u₀ ⟨hu₀.1, hu_lt.le⟩)
  · have hu_gt : (1 / 4 : ℝ) < u₀ := by linarith
    let f₁ : ℝ → ℝ := fun u ↦ g u / (Real.pi * Real.sinc (Real.pi * (1 - u)))
    have hden : Real.pi * Real.sinc (Real.pi * (1 - u₀)) ≠ 0 :=
      mul_ne_zero Real.pi_ne_zero (Real.sinc_pos <| by
        rw [abs_of_nonneg (mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hu₀.2))]
        nlinarith [Real.pi_pos, hu_gt]).ne'
    have hf₁ : ContinuousAt f₁ u₀ := by unfold f₁; fun_prop (disch := assumption)
    have hm : ∀ u ∈ Set.Icc (1 / 4 : ℝ) 1, H u = f₁ u := fun u hu ↦ by
      rcases eq_or_lt_of_le hu.2 with rfl | hu1
      · simp [f₁, H]
      · have hu0 : 0 < u := by linarith [hu.1]
        have hs : Real.sinc (Real.pi * (1 - u)) ≠ 0 := (Real.sinc_pos <| by
          rw [abs_of_pos (mul_pos Real.pi_pos (sub_pos.mpr hu1))]
          nlinarith [Real.pi_pos, hu.1]).ne'
        have hsin : Real.sin (Real.pi * u) =
            Real.pi * (1 - u) * Real.sinc (Real.pi * (1 - u)) := by
          rw [show Real.sin (Real.pi * u) = Real.sin (Real.pi * (1 - u)) by
            rw [mul_sub, mul_one, Real.sin_pi_sub], ← mul_sinc_eq_sin]
        have hIoo : u ∈ Set.Ioo 0 1 := ⟨hu0, hu1⟩
        simp only [f₁, H, ne_of_gt hu0, ↓reduceIte, hIoo, hsin]
        field_simp [sub_ne_zero.mpr (ne_of_gt hu1), Real.pi_ne_zero, hs]
    exact hf₁.continuousWithinAt.congr_of_eventuallyEq (by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hu_gt)]
        with u h1 h2; exact hm u ⟨h2.le, h1.2⟩) (hm u₀ ⟨hu_gt.le, hu₀.2⟩)

/-- Prawitz's smoothing kernel is jointly continuous on `[0, 1] × ℝ × ℝ`. -/
theorem continuousOn_prawitzKernel_uncurry :
    ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ prawitzKernel p.1 p.2.1 p.2.2)
      (Set.Icc 0 1 ×ˢ Set.univ) := by
  intro p hp
  rcases lt_or_ge p.1 (3 / 4) with hp_lt | hp_ge
  · let f₀ : ℝ × ℝ × ℝ → ℝ := fun q ↦
      (1 - q.1) * Real.cos (q.2.2 * q.1 * q.2.1) +
        (1 - q.1) * Real.cos (Real.pi * q.1) * (q.2.2 * q.2.1) *
          Real.sinc (q.2.2 * q.1 * q.2.1) / (Real.pi * Real.sinc (Real.pi * q.1)) +
        Real.sin (q.2.2 * q.1 * q.2.1) / Real.pi
    have hden : Real.pi * Real.sinc (Real.pi * p.1) ≠ 0 := mul_ne_zero Real.pi_ne_zero
      (Real.sinc_pos <| by rw [abs_of_nonneg (mul_nonneg Real.pi_pos.le hp.1.1)]
                           nlinarith [Real.pi_pos, hp_lt]).ne'
    have hf₀ : ContinuousAt f₀ p := by unfold f₀; fun_prop (disch := assumption)
    have hm : ∀ q : ℝ × ℝ × ℝ, q.1 ∈ Set.Icc 0 (3 / 4) →
        prawitzKernel q.1 q.2.1 q.2.2 = f₀ q := fun q hq ↦ by
      rcases eq_or_lt_of_le hq.1 with hq0 | hq0
      · simp [f₀, ← hq0]
      · have hq1 : q.1 < 1 := by linarith [hq.2]
        have hs : Real.sinc (Real.pi * q.1) ≠ 0 := (Real.sinc_pos <| by
          rw [abs_of_pos (mul_pos Real.pi_pos hq0)]; nlinarith [Real.pi_pos, hq.2]).ne'
        have hs_ne : Real.sin (Real.pi * q.1) ≠ 0 := by
          rw [← mul_sinc_eq_sin]; exact mul_ne_zero (mul_ne_zero Real.pi_ne_zero hq0.ne') hs
        rw [prawitzKernel_of_mem_Ioo ⟨hq0, hq1⟩, Real.sin_add, mul_add, add_div,
          show (1 - q.1) * (Real.sin (Real.pi * q.1) * Real.cos (q.2.2 * q.1 * q.2.1)) /
            Real.sin (Real.pi * q.1) = (1 - q.1) * Real.cos (q.2.2 * q.1 * q.2.1) by
            rw [mul_comm (Real.sin (Real.pi * q.1)), ← mul_assoc, mul_div_cancel_right₀ _ hs_ne]]
        dsimp [f₀]; congr 2
        rw [← mul_sinc_eq_sin (Real.pi * q.1), ← mul_sinc_eq_sin (q.2.2 * q.1 * q.2.1)]
        calc (1 - q.1) * (Real.cos (Real.pi * q.1) * (q.2.2 * q.1 * q.2.1 *
              Real.sinc (q.2.2 * q.1 * q.2.1))) / (Real.pi * q.1 * Real.sinc (Real.pi * q.1))
            = (1 - q.1) * Real.cos (Real.pi * q.1) * (q.2.2 * q.2.1) *
                Real.sinc (q.2.2 * q.1 * q.2.1) * q.1 /
                (Real.pi * Real.sinc (Real.pi * q.1) * q.1) := by ring
          _ = _ := mul_div_mul_right _ _ hq0.ne'
    exact hf₀.continuousWithinAt.congr_of_eventuallyEq (by
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds ((isOpen_lt continuous_fst continuous_const).mem_nhds hp_lt)]
        with q h1 h2; exact hm q ⟨h1.1.1, h2.le⟩) (hm p ⟨hp.1.1, hp_lt.le⟩)
  · have hp_gt : (1 / 4 : ℝ) < p.1 := by linarith
    let f₁ : ℝ × ℝ × ℝ → ℝ := fun q ↦
      Real.sin (Real.pi * q.1 + q.2.2 * q.1 * q.2.1) /
        (Real.pi * Real.sinc (Real.pi * (1 - q.1))) + Real.sin (q.2.2 * q.1 * q.2.1) / Real.pi
    have hden : Real.pi * Real.sinc (Real.pi * (1 - p.1)) ≠ 0 := mul_ne_zero Real.pi_ne_zero
      (Real.sinc_pos <| by
        rw [abs_of_nonneg (mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hp.1.2))]
        nlinarith [Real.pi_pos, hp_gt]).ne'
    have hf₁ : ContinuousAt f₁ p := by unfold f₁; fun_prop (disch := assumption)
    have hm : ∀ q : ℝ × ℝ × ℝ, q.1 ∈ Set.Icc (1 / 4) 1 →
        prawitzKernel q.1 q.2.1 q.2.2 = f₁ q := fun q hq ↦ by
      rcases eq_or_lt_of_le hq.2 with hq1 | hq1
      · simp [f₁, hq1, show Real.sin (Real.pi + q.2.2 * q.2.1) = -Real.sin (q.2.2 * q.2.1) by
          rw [add_comm, Real.sin_add_pi]]; ring
      · have hq0 : 0 < q.1 := by linarith [hq.1]
        have hs : Real.sinc (Real.pi * (1 - q.1)) ≠ 0 := (Real.sinc_pos <| by
          rw [abs_of_pos (mul_pos Real.pi_pos (sub_pos.mpr hq1))]
          nlinarith [Real.pi_pos, hq.1]).ne'
        have hsin : Real.sin (Real.pi * q.1) =
            Real.pi * (1 - q.1) * Real.sinc (Real.pi * (1 - q.1)) := by
          rw [show Real.sin (Real.pi * q.1) = Real.sin (Real.pi * (1 - q.1)) by
            rw [mul_sub, mul_one, Real.sin_pi_sub], ← mul_sinc_eq_sin]
        rw [prawitzKernel_of_mem_Ioo ⟨hq0, hq1⟩, hsin]
        dsimp [f₁]; congr 1
        field_simp [sub_ne_zero.mpr hq1.ne', Real.pi_ne_zero, hs]
    exact hf₁.continuousWithinAt.congr_of_eventuallyEq (by
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds ((isOpen_lt continuous_const continuous_fst).mem_nhds hp_gt)]
        with q h1 h2; exact hm q ⟨h2.le, h1.1.2⟩) (hm p ⟨hp_gt.le, hp.1.2⟩)

/-- For fixed `x` and `T`, `u ↦ prawitzKernel u x T` is continuous on `[0, 1]`. -/
theorem continuousOn_prawitzKernel (x T : ℝ) :
    ContinuousOn (fun u ↦ prawitzKernel u x T) (Set.Icc 0 1) :=
  continuousOn_prawitzKernel_uncurry.comp
    (continuous_id.prodMk (continuous_const.prodMk continuous_const)).continuousOn
    (fun _ hu ↦ ⟨hu, trivial⟩)

/-- `prawitzKernel` is jointly Borel measurable on `ℝ × ℝ × ℝ`. -/
theorem measurable_prawitzKernel :
    Measurable fun p : ℝ × ℝ × ℝ ↦ prawitzKernel p.1 p.2.1 p.2.2 := by
  unfold prawitzKernel
  refine Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const) (by fun_prop) ?_
  refine Measurable.ite (measurableSet_Ioo.preimage measurable_fst) (by fun_prop) measurable_const

/-- `u ↦ prawitzKernel u x T` is interval integrable over any subinterval of `[0, 1]`. -/
theorem intervalIntegrable_prawitzKernel (x T : ℝ) {a b : ℝ}
    (ha : a ∈ Set.Icc 0 1) (hb : b ∈ Set.Icc 0 1) :
    IntervalIntegrable (fun u ↦ prawitzKernel u x T) volume a b :=
  ((continuousOn_prawitzKernel x T).mono (Set.uIcc_subset_Icc ha hb)).intervalIntegrable

/-! ### 2. Beurling's minorant integrand and elementary minorant inequality -/

/-- The interior integrand of Vaaler's trigonometric representation of Beurling's minorant of the
indicator of `(0, ∞)`. -/
noncomputable def beurlingKernelIntegrand (u z : ℝ) : ℝ :=
  if u ∈ Set.Ioo 0 1 then
    (1 - u) * Real.sin (Real.pi * u - z * u) / Real.sin (Real.pi * u) -
      Real.sin (z * u) / Real.pi
  else 0

/-- Unfolding equation for `beurlingKernelIntegrand`. -/
theorem beurlingKernelIntegrand_def (u z : ℝ) :
    beurlingKernelIntegrand u z =
      if u ∈ Set.Ioo 0 1 then
        (1 - u) * Real.sin (Real.pi * u - z * u) / Real.sin (Real.pi * u) -
          Real.sin (z * u) / Real.pi
      else 0 := by
  rfl

/-- Interior evaluation formula for `beurlingKernelIntegrand` under strict inequalities. -/
@[simp]
theorem beurlingKernelIntegrand_of_pos_of_lt_one {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) (z : ℝ) :
    beurlingKernelIntegrand u z =
      (1 - u) * Real.sin (Real.pi * u - z * u) / Real.sin (Real.pi * u) -
        Real.sin (z * u) / Real.pi := by
  simp [beurlingKernelIntegrand, hu0, hu1]

/-- Interior evaluation formula for `beurlingKernelIntegrand` on `Set.Ioo 0 1`. -/
theorem beurlingKernelIntegrand_of_mem_Ioo {u : ℝ} (hu : u ∈ Set.Ioo 0 1) (z : ℝ) :
    beurlingKernelIntegrand u z =
      (1 - u) * Real.sin (Real.pi * u - z * u) / Real.sin (Real.pi * u) -
        Real.sin (z * u) / Real.pi :=
  beurlingKernelIntegrand_of_pos_of_lt_one hu.1 hu.2 z

/-- `beurlingKernelIntegrand` vanishes outside `Set.Ioo 0 1`. -/
theorem beurlingKernelIntegrand_of_notMem_Ioo {u : ℝ} (hu : u ∉ Set.Ioo 0 1) (z : ℝ) :
    beurlingKernelIntegrand u z = 0 := by
  simp [beurlingKernelIntegrand, hu]

/-- On `(0, 1)`, `beurlingKernelIntegrand u z` coincides with `prawitzKernel u (-z) 1`. -/
theorem beurlingKernelIntegrand_eq_prawitzKernel {u : ℝ} (hu : u ∈ Set.Ioo 0 1) (z : ℝ) :
    beurlingKernelIntegrand u z = prawitzKernel u (-z) 1 := by
  rw [beurlingKernelIntegrand_of_mem_Ioo hu, prawitzKernel_of_mem_Ioo hu,
    show Real.pi * u + 1 * u * -z = Real.pi * u - z * u by ring,
    show 1 * u * -z = -(z * u) by ring, Real.sin_neg]
  ring

/-- Product-to-sum averaging identity expressing `prawitzKernel u x T * cos (T * u * y)` on
`u ∈ (0, 1)` as the arithmetic mean of two evaluations of `beurlingKernelIntegrand`. -/
theorem prawitzKernel_mul_cos_eq_beurlingKernelIntegrand {u : ℝ} (hu : u ∈ Set.Ioo 0 1)
    (x y T : ℝ) :
    prawitzKernel u x T * Real.cos (T * u * y) =
      (beurlingKernelIntegrand u (T * (y - x)) +
        beurlingKernelIntegrand u (T * (-y - x))) / 2 := by
  rw [prawitzKernel_of_mem_Ioo hu, beurlingKernelIntegrand_of_mem_Ioo hu,
    beurlingKernelIntegrand_of_mem_Ioo hu,
    show Real.pi * u - T * (y - x) * u = (Real.pi * u + T * u * x) - T * u * y by ring,
    show Real.pi * u - T * (-y - x) * u = (Real.pi * u + T * u * x) + T * u * y by ring,
    show T * (y - x) * u = T * u * y - T * u * x by ring,
    show T * (-y - x) * u = -(T * u * x + T * u * y) by ring,
    Real.sin_neg, Real.sin_sub (Real.pi * u + T * u * x), Real.sin_add (Real.pi * u + T * u * x),
    Real.sin_sub (T * u * y), Real.sin_add (T * u * x)]
  ring

private lemma ae_ne_one : ∀ᵐ u : ℝ ∂volume, u ≠ 1 := by simp [ae_iff]

/-- `u ↦ beurlingKernelIntegrand u z` is interval integrable on `[0, 1]`. -/
theorem intervalIntegrable_beurlingKernelIntegrand (z : ℝ) :
    IntervalIntegrable (fun u ↦ beurlingKernelIntegrand u z) volume 0 1 := by
  have h_int :=
    intervalIntegrable_prawitzKernel (-z) 1 ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
  rw [intervalIntegrable_iff] at h_int ⊢
  refine h_int.congr ?_
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
  filter_upwards [ae_ne_one] with u hu1 hu
  rw [Set.uIoc_of_le zero_le_one] at hu
  exact (beurlingKernelIntegrand_eq_prawitzKernel ⟨hu.1, lt_of_le_of_ne hu.2 hu1⟩ z).symm

/-- The integrated Beurling kernel `z ↦ ∫ u in 0..1, beurlingKernelIntegrand u z` is continuous on
all of `ℝ`. -/
theorem continuous_integral_beurlingKernelIntegrand :
    Continuous fun z : ℝ ↦ ∫ u in (0 : ℝ)..1, beurlingKernelIntegrand u z := by
  let F : ℝ → ℝ → ℝ := fun z u ↦ prawitzKernel (max 0 (min 1 u)) (-z) 1
  have hF : Continuous (Function.uncurry F) := by
    change Continuous ((fun p : ℝ × ℝ × ℝ ↦ prawitzKernel p.1 p.2.1 p.2.2) ∘
      fun p : ℝ × ℝ ↦ (max (0 : ℝ) (min 1 p.2), (-p.1, (1 : ℝ))))
    exact continuousOn_prawitzKernel_uncurry.comp_continuous (by fun_prop) fun p ↦
      ⟨⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩, trivial⟩
  have h_eq : (fun z : ℝ ↦ ∫ u in (0 : ℝ)..1, beurlingKernelIntegrand u z) =
      fun z : ℝ ↦ ∫ u in (0 : ℝ)..1, F z u := by
    ext z
    have h1 : (∫ u in (0 : ℝ)..1, beurlingKernelIntegrand u z) =
        ∫ u in (0 : ℝ)..1, prawitzKernel u (-z) 1 := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [ae_ne_one] with u hu1 hu
      rw [Set.uIoc_of_le zero_le_one] at hu
      exact beurlingKernelIntegrand_eq_prawitzKernel ⟨hu.1, lt_of_le_of_ne hu.2 hu1⟩ z
    rw [h1]
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at hu
    simp [F, min_eq_right hu.2, max_eq_right hu.1]
  rw [h_eq]
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hF 0 1

/-! #### Elementary proof of Beurling's minorant inequality -/

private lemma tendsto_integral_antiperiodic {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 1))
    {g : ℕ → ℝ → ℝ} (hg_cont : ∀ N, Continuous (g N)) (hg_bound : ∀ N u, |g N u| ≤ 1)
    (hg_shift : ∀ N u, g N (u + 1 / (2 * (N : ℝ) + 1)) = -g N u) :
    Tendsto (fun N : ℕ ↦ ∫ u in (0 : ℝ)..1, f u * g N u) atTop (𝓝 0) := by
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  let M : ℝ := max M₀ 0
  have hM : 0 ≤ M := le_max_right _ _
  have hf_le : ∀ u ∈ Set.Icc (0 : ℝ) 1, |f u| ≤ M := fun u hu ↦ (hM₀ u hu).trans (le_max_left _ _)
  have huc :=
    Metric.uniformContinuousOn_iff.mp (isCompact_Icc.uniformContinuousOn_of_continuous hf)
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨η, hη, huc_η⟩ := huc (ε / 2) (half_pos hε)
  have ht : Tendsto (fun N : ℕ ↦ (2 * (N : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    (Tendsto.atTop_add (Tendsto.const_mul_atTop zero_lt_two tendsto_natCast_atTop_atTop)
      tendsto_const_nhds).inv_tendsto_atTop
  have hev1 := ht.eventually (gt_mem_nhds (lt_min hη zero_lt_one))
  have hev2 := (show Tendsto (fun N : ℕ ↦ (M + 1) * (2 * (N : ℝ) + 1)⁻¹) atTop (𝓝 0) by
    simpa using tendsto_const_nhds.mul ht).eventually (gt_mem_nhds (half_pos hε))
  obtain ⟨N₀, hN₀⟩ := (hev1.and hev2).exists_forall_of_atTop
  refine ⟨N₀, fun N hN ↦ ?_⟩
  obtain ⟨hδ_min, hMδ⟩ := hN₀ N hN
  set δ : ℝ := (2 * (N : ℝ) + 1)⁻¹
  have hδ0 : 0 < δ := by positivity
  have hδη : δ < η := lt_of_lt_of_le hδ_min (min_le_left _ _)
  have hδ1 : δ < 1 := lt_of_lt_of_le hδ_min (min_le_right _ _)
  have hfg : ContinuousOn (fun u ↦ f u * g N u) (Set.Icc 0 1) := hf.mul (hg_cont N).continuousOn
  have hi : ∀ a b : ℝ, a ∈ Set.Icc (0 : ℝ) 1 → b ∈ Set.Icc (0 : ℝ) 1 →
      IntervalIntegrable (fun u ↦ f u * g N u) volume a b := fun a b ha hb ↦
    (hfg.mono (Set.uIcc_subset_Icc ha hb)).intervalIntegrable
  have h0m : (0 : ℝ) ∈ Set.Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  have h1m : (1 : ℝ) ∈ Set.Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  have hδm : δ ∈ Set.Icc 0 1 := ⟨hδ0.le, hδ1.le⟩
  have h1δm : 1 - δ ∈ Set.Icc 0 1 := ⟨by linarith, by linarith⟩
  have hs1 := (intervalIntegral.integral_add_adjacent_intervals
    (hi 0 (1 - δ) h0m h1δm) (hi (1 - δ) 1 h1δm h1m)).symm
  have hs2 := (intervalIntegral.integral_add_adjacent_intervals
    (hi 0 δ h0m hδm) (hi δ 1 hδm h1m)).symm
  have hsh : (∫ u in δ..1, f u * g N u) = -∫ u in (0 : ℝ)..(1 - δ), f (u + δ) * g N u := by
    have hc :=
      intervalIntegral.integral_comp_add_right (fun u ↦ f u * g N u) δ (a := 0) (b := 1 - δ)
    rw [zero_add, sub_add_cancel] at hc
    rw [← hc, show (fun u : ℝ ↦ f (u + δ) * g N (u + δ)) = fun u : ℝ ↦ -(f (u + δ) * g N u) by
      ext u; have hs := hg_shift N u; rw [one_div] at hs; rw [hs]; ring,
      intervalIntegral.integral_neg]
  have hsi : IntervalIntegrable (fun u ↦ f (u + δ) * g N u) volume 0 (1 - δ) := by
    have hc : ContinuousOn (fun u ↦ f (u + δ) * g N u) (Set.Icc 0 (1 - δ)) :=
      (hf.comp (continuousOn_id.add continuousOn_const) fun u hu ↦
        ⟨by dsimp; linarith [hu.1], by dsimp; linarith [hu.2]⟩).mul (hg_cont N).continuousOn
    exact (hc.mono (by rw [Set.uIcc_of_le (by linarith)])).intervalIntegrable
  have htwo : 2 * (∫ u in (0 : ℝ)..1, f u * g N u) =
      (∫ u in (0 : ℝ)..δ, f u * g N u) + (∫ u in (1 - δ)..1, f u * g N u) +
        ∫ u in (0 : ℝ)..(1 - δ), (f u - f (u + δ)) * g N u := by
    have hsub : (∫ u in (0 : ℝ)..(1 - δ), f u * g N u) -
        (∫ u in (0 : ℝ)..(1 - δ), f (u + δ) * g N u) =
        ∫ u in (0 : ℝ)..(1 - δ), (f u - f (u + δ)) * g N u := by
      rw [← intervalIntegral.integral_sub (hi 0 (1 - δ) h0m h1δm) hsi]; congr 1 with u; ring
    linarith [hs1, hs2, hsh, hsub]
  have hb1 : |∫ u in (0 : ℝ)..δ, f u * g N u| ≤ M * δ := by
    simpa [Real.norm_eq_abs, sub_zero, abs_of_pos hδ0] using
      intervalIntegral.norm_integral_le_of_norm_le_const (C := M) (a := 0) (b := δ)
        (f := fun u ↦ f u * g N u) fun u hu ↦ by
          rw [Set.uIoc_of_le hδ0.le] at hu; rw [Real.norm_eq_abs, abs_mul]
          exact (mul_le_mul_of_nonneg_right (hf_le u ⟨hu.1.le, hu.2.trans hδ1.le⟩)
            (abs_nonneg _)).trans (mul_le_of_le_one_right hM (hg_bound N u))
  have hb2 : |∫ u in (1 - δ)..1, f u * g N u| ≤ M * δ := by
    simpa [Real.norm_eq_abs, sub_sub_cancel, abs_of_pos hδ0] using
      intervalIntegral.norm_integral_le_of_norm_le_const (C := M) (a := 1 - δ) (b := 1)
        (f := fun u ↦ f u * g N u) fun u hu ↦ by
          rw [Set.uIoc_of_le (by linarith : 1 - δ ≤ 1)] at hu; rw [Real.norm_eq_abs, abs_mul]
          exact (mul_le_mul_of_nonneg_right (hf_le u ⟨by linarith [hu.1], hu.2⟩)
            (abs_nonneg _)).trans (mul_le_of_le_one_right hM (hg_bound N u))
  have hb3 : |∫ u in (0 : ℝ)..(1 - δ), (f u - f (u + δ)) * g N u| ≤ (ε / 2) * (1 - δ) := by
    simpa [Real.norm_eq_abs, sub_zero, abs_of_pos (by linarith : 0 < 1 - δ)] using
      intervalIntegral.norm_integral_le_of_norm_le_const (C := ε / 2) (a := 0) (b := 1 - δ)
        (f := fun u ↦ (f u - f (u + δ)) * g N u) fun u hu ↦ by
          rw [Set.uIoc_of_le (by linarith : 0 ≤ 1 - δ)] at hu; rw [Real.norm_eq_abs, abs_mul]
          have hd : |f u - f (u + δ)| ≤ ε / 2 := le_of_lt (by
            simpa [Real.dist_eq] using huc_η u ⟨hu.1.le, by linarith [hu.2]⟩
              (u + δ) ⟨by linarith [hu.1], by linarith [hu.2]⟩ (by
                rw [Real.dist_eq, show u - (u + δ) = -δ by ring, abs_neg, abs_of_pos hδ0]
                exact hδη))
          exact (mul_le_mul_of_nonneg_right hd (abs_nonneg _)).trans
            (mul_le_of_le_one_right (half_pos hε).le (hg_bound N u))
  have h2 : 2 * |∫ u in (0 : ℝ)..1, f u * g N u| ≤ 2 * (M * δ) + (ε / 2) * (1 - δ) := by
    have ht' : |2 * ∫ u in (0 : ℝ)..1, f u * g N u| ≤
        |∫ u in (0 : ℝ)..δ, f u * g N u| + |∫ u in (1 - δ)..1, f u * g N u| +
          |∫ u in (0 : ℝ)..(1 - δ), (f u - f (u + δ)) * g N u| := by
      rw [htwo]; exact (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
    rw [abs_mul, abs_of_pos zero_lt_two] at ht'; linarith
  rw [Real.dist_eq, sub_zero]
  have hMδ' : M * δ < ε / 2 := by nlinarith [hM, hδ0, hMδ]
  have hε' : (ε / 2) * (1 - δ) < ε / 2 := by nlinarith [hε, hδ0]
  linarith

private lemma integral_two_mul_one_sub_mul_cos {α : ℝ} (hα : α ≠ 0) :
    (∫ u in (0 : ℝ)..1, 2 * (1 - u) * Real.cos (α * u)) = 4 * Real.sin (α / 2) ^ 2 / α ^ 2 := by
  let G : ℝ → ℝ := fun u ↦ 2 * (1 - u) * Real.sin (α * u) / α - 2 * Real.cos (α * u) / α ^ 2
  have hd : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt G (2 * (1 - u) * Real.cos (α * u)) u := fun u _ ↦ by
    have hd1 : HasDerivAt (fun t ↦ 2 * (1 - t)) (-2) u := by
      simpa using ((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)).const_mul 2
    have hd2 : HasDerivAt (fun t ↦ Real.sin (α * t)) (Real.cos (α * u) * α) u :=
      (Real.hasDerivAt_sin (α * u)).comp u (by simpa using (hasDerivAt_id u).const_mul α)
    have hd3 : HasDerivAt (fun t ↦ Real.cos (α * t)) (-Real.sin (α * u) * α) u :=
      (Real.hasDerivAt_cos (α * u)).comp u (by simpa using (hasDerivAt_id u).const_mul α)
    convert ((hd1.mul hd2).div_const α).sub ((hd3.const_mul 2).div_const (α ^ 2)) using 1
    field_simp [hα]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous _).intervalIntegrable 0 1)]
  simp only [G, sub_self, mul_zero, zero_mul, Real.sin_zero, Real.cos_zero,
    zero_div, sub_zero, mul_one]
  have hc : 1 - Real.cos α = 2 * Real.sin (α / 2) ^ 2 := by
    conv_lhs => rw [show α = 2 * (α / 2) by ring, Real.cos_two_mul, Real.cos_sq']
    ring
  rw [show 0 - 2 * Real.cos α / α ^ 2 - (0 - 2 / α ^ 2) =
    2 * (1 - Real.cos α) / α ^ 2 by ring, hc]
  ring

private lemma sin_int_mul_pi_sub_sq (n : ℤ) (x : ℝ) :
    Real.sin ((n : ℝ) * Real.pi - x) ^ 2 = Real.sin x ^ 2 := by
  rw [Real.sin_int_mul_pi_sub, neg_sq, mul_pow,
    show ((-1 : ℝ) ^ n) ^ 2 = ((-1 : ℝ) ^ n) * ((-1 : ℝ) ^ n) by ring,
    ← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), show n + n = 2 * n by ring, zpow_mul,
    show ((-1 : ℝ) ^ (2 : ℤ)) = 1 by norm_num, one_zpow, one_mul]

private noncomputable def beurlingPartialSum (w : ℝ) (N : ℕ) : ℝ :=
  (Real.sin (Real.pi * w) / Real.pi) ^ 2 *
    (1 / w + ∑ k ∈ Finset.range N, 1 / (w - ((k : ℝ) + 1)) ^ 2)

private lemma tendsto_beurlingPartialSum {w : ℝ} (hw : ∀ k : ℤ, w ≠ k) :
    Tendsto (beurlingPartialSum w) atTop
      (𝓝 (1 / 2 - ∫ u in (0 : ℝ)..1, beurlingKernelIntegrand u (2 * Real.pi * w))) := by
  have hw0 : w ≠ 0 := by simpa using hw 0
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  let A : ℝ → ℝ := fun u ↦ if u = 0 then 0 else if u ∈ Set.Ioo 0 1 then
    (1 - u) * (2 * Real.sin (Real.pi * w * u) ^ 2) / Real.sin (Real.pi * u)
    else (2 * Real.sin (Real.pi * w * 1) ^ 2) / Real.pi
  let B : ℝ → ℝ := fun u ↦ if u = 0 then (2 * Real.pi * w * Real.sinc 0) / Real.pi
    else if u ∈ Set.Ioo 0 1 then (1 - u) * Real.sin (2 * Real.pi * w * u) / Real.sin (Real.pi * u)
    else Real.sin (2 * Real.pi * w * 1) / Real.pi
  have hA : ContinuousOn A (Set.Icc 0 1) := by
    have hc := continuousOn_div_sin_pi (g := fun u ↦ 2 * Real.sin (Real.pi * w * u) ^ 2)
      (g₀ := fun u ↦ 2 * (Real.pi * w) ^ 2 * u * Real.sinc (Real.pi * w * u) ^ 2)
      (by fun_prop) (by fun_prop) fun u _ ↦ by rw [← mul_sinc_eq_sin (Real.pi * w * u)]; ring
    simpa [A] using hc
  have hB : ContinuousOn B (Set.Icc 0 1) := by
    have hc := continuousOn_div_sin_pi (g := fun u ↦ Real.sin (2 * Real.pi * w * u))
      (g₀ := fun u ↦ 2 * Real.pi * w * Real.sinc (2 * Real.pi * w * u))
      (by fun_prop) (by fun_prop) fun u _ ↦ by rw [← mul_sinc_eq_sin (2 * Real.pi * w * u)]; ring
    simpa [B] using hc
  have hA_lim : Tendsto (fun N : ℕ ↦
      ∫ u in (0 : ℝ)..1, A u * Real.sin ((2 * (N : ℝ) + 1) * Real.pi * u)) atTop (𝓝 0) :=
    tendsto_integral_antiperiodic hA (fun N ↦ by fun_prop)
      (fun _ _ ↦ Real.abs_sin_le_one _) fun N u ↦ by
        have hM : (2 * (N : ℝ) + 1) ≠ 0 := by positivity
        rw [show (2 * (N : ℝ) + 1) * Real.pi * (u + 1 / (2 * (N : ℝ) + 1)) =
          (2 * (N : ℝ) + 1) * Real.pi * u + Real.pi by field_simp [hM], Real.sin_add_pi]
  have hB_lim : Tendsto (fun N : ℕ ↦
      ∫ u in (0 : ℝ)..1, B u * Real.cos ((2 * (N : ℝ) + 1) * Real.pi * u)) atTop (𝓝 0) :=
    tendsto_integral_antiperiodic hB (fun N ↦ by fun_prop)
      (fun _ _ ↦ Real.abs_cos_le_one _) fun N u ↦ by
        have hM : (2 * (N : ℝ) + 1) ≠ 0 := by positivity
        rw [show (2 * (N : ℝ) + 1) * Real.pi * (u + 1 / (2 * (N : ℝ) + 1)) =
          (2 * (N : ℝ) + 1) * Real.pi * u + Real.pi by field_simp [hM], Real.cos_add_pi]
  have h_ident : ∀ N : ℕ,
      (1 / 2 - ∫ u in (0 : ℝ)..1, beurlingKernelIntegrand u (2 * Real.pi * w)) -
        beurlingPartialSum w N =
      (∫ u in (0 : ℝ)..1, A u * Real.sin ((2 * (N : ℝ) + 1) * Real.pi * u)) +
        ∫ u in (0 : ℝ)..1, B u * Real.cos ((2 * (N : ℝ) + 1) * Real.pi * u) := by
    intro N
    have hsin0 : (∫ u in (0 : ℝ)..1, Real.sin (2 * Real.pi * w * u) / Real.pi) =
        (Real.sin (Real.pi * w) / Real.pi) ^ 2 * (1 / w) := by
      let F₀ : ℝ → ℝ := fun u ↦ -Real.cos (2 * Real.pi * w * u) / (2 * Real.pi ^ 2 * w)
      have hd : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt F₀ (Real.sin (2 * Real.pi * w * u) / Real.pi) u := fun u _ ↦ by
        have h1 : HasDerivAt (fun t ↦ Real.cos (2 * Real.pi * w * t))
            (-Real.sin (2 * Real.pi * w * u) * (2 * Real.pi * w)) u :=
          (Real.hasDerivAt_cos (2 * Real.pi * w * u)).comp u
            (by simpa using (hasDerivAt_id u).const_mul (2 * Real.pi * w))
        convert h1.neg.div_const (2 * Real.pi ^ 2 * w) using 1
        field_simp [hpi, hw0]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((by fun_prop : Continuous _).intervalIntegrable 0 1)]
      simp only [F₀, mul_one, mul_zero, Real.cos_zero]
      have hcos : 1 - Real.cos (2 * Real.pi * w) = 2 * Real.sin (Real.pi * w) ^ 2 := by
        rw [show 2 * Real.pi * w = 2 * (Real.pi * w) by ring, Real.cos_two_mul, Real.cos_sq']
        ring
      rw [show -Real.cos (2 * Real.pi * w) / (2 * Real.pi ^ 2 * w) - -1 / (2 * Real.pi ^ 2 * w) =
        (1 - Real.cos (2 * Real.pi * w)) / (2 * Real.pi ^ 2 * w) by ring, hcos]
      field_simp [hpi, hw0]
    have hcosw : ∀ k : ℕ,
        (∫ u in (0 : ℝ)..1, 2 * (1 - u) * Real.cos (2 * Real.pi * ((k : ℝ) + 1 - w) * u)) =
          (Real.sin (Real.pi * w) / Real.pi) ^ 2 * (1 / (w - ((k : ℝ) + 1)) ^ 2) := fun k ↦ by
      have hwn : w - ((k : ℝ) + 1) ≠ 0 := fun h ↦ hw ((k : ℤ) + 1) (by push_cast; linarith)
      have hkw : (k : ℝ) + 1 - w ≠ 0 := fun h ↦ hwn (by linarith)
      rw [integral_two_mul_one_sub_mul_cos (mul_ne_zero (mul_ne_zero two_ne_zero hpi) hkw),
        show 2 * Real.pi * ((k : ℝ) + 1 - w) / 2 =
          (((k : ℤ) + 1 : ℤ) : ℝ) * Real.pi - Real.pi * w by push_cast; ring,
        sin_int_mul_pi_sub_sq, show (2 * Real.pi * ((k : ℝ) + 1 - w)) ^ 2 =
          4 * Real.pi ^ 2 * (w - ((k : ℝ) + 1)) ^ 2 by ring]
      field_simp [hpi, hwn]
    have hcos0 : ∀ k : ℕ,
        (∫ u in (0 : ℝ)..1, 2 * (1 - u) * Real.cos (2 * Real.pi * ((k : ℝ) + 1) * u)) = 0 :=
      fun k ↦ by
        rw [integral_two_mul_one_sub_mul_cos
            (mul_ne_zero (mul_ne_zero two_ne_zero hpi) (by positivity)),
          show 2 * Real.pi * ((k : ℝ) + 1) / 2 = (((k : ℤ) + 1 : ℤ) : ℝ) * Real.pi by
            push_cast; ring, Real.sin_int_mul_pi]
        simp
    have h1u : (∫ u in (0 : ℝ)..1, (1 - u)) = 1 / 2 := by
      have hd : ∀ u ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun t : ℝ ↦ t - t ^ 2 / 2) (1 - u) u :=
        fun u _ ↦ (hasDerivAt_id u).sub (by simpa using (hasDerivAt_pow 2 u).div_const 2)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((by fun_prop : Continuous _).intervalIntegrable 0 1)]; norm_num
    let g_lhs : ℝ → ℝ := fun u ↦
      ((1 - u) + ∑ k ∈ Finset.range N, 2 * (1 - u) * Real.cos (2 * Real.pi * ((k : ℝ) + 1) * u)) -
        (beurlingKernelIntegrand u (2 * Real.pi * w) + Real.sin (2 * Real.pi * w * u) / Real.pi +
          ∑ k ∈ Finset.range N, 2 * (1 - u) * Real.cos (2 * Real.pi * ((k : ℝ) + 1 - w) * u))
    have hg_int : (∫ u in (0 : ℝ)..1, g_lhs u) =
        (1 / 2 - ∫ u in (0 : ℝ)..1, beurlingKernelIntegrand u (2 * Real.pi * w)) -
          beurlingPartialSum w N := by
      have hi1 : IntervalIntegrable (fun u : ℝ ↦ 1 - u) volume 0 1 :=
        (by fun_prop : Continuous _).intervalIntegrable 0 1
      have hi2 : IntervalIntegrable (fun u : ℝ ↦ ∑ k ∈ Finset.range N,
          2 * (1 - u) * Real.cos (2 * Real.pi * ((k : ℝ) + 1) * u)) volume 0 1 :=
        (by fun_prop : Continuous _).intervalIntegrable 0 1
      have hi3 := intervalIntegrable_beurlingKernelIntegrand (2 * Real.pi * w)
      have hi4 : IntervalIntegrable (fun u : ℝ ↦ Real.sin (2 * Real.pi * w * u) / Real.pi)
          volume 0 1 := (by fun_prop : Continuous _).intervalIntegrable 0 1
      have hi5 : IntervalIntegrable (fun u : ℝ ↦ ∑ k ∈ Finset.range N,
          2 * (1 - u) * Real.cos (2 * Real.pi * ((k : ℝ) + 1 - w) * u)) volume 0 1 :=
        (by fun_prop : Continuous _).intervalIntegrable 0 1
      unfold g_lhs
      rw [intervalIntegral.integral_sub (hi1.add hi2) ((hi3.add hi4).add hi5),
        intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_add (hi3.add hi4) hi5,
        intervalIntegral.integral_add hi3 hi4,
        intervalIntegral.integral_finsetSum
          (fun _ _ ↦ (by fun_prop : Continuous _).intervalIntegrable 0 1),
        intervalIntegral.integral_finsetSum
          (fun _ _ ↦ (by fun_prop : Continuous _).intervalIntegrable 0 1)]
      simp only [h1u, hcos0, Finset.sum_const_zero, add_zero, hsin0, hcosw]
      unfold beurlingPartialSum; rw [mul_add, Finset.mul_sum]; ring
    have hiA : IntervalIntegrable
        (fun u ↦ A u * Real.sin ((2 * (N : ℝ) + 1) * Real.pi * u)) volume 0 1 :=
      (hA.mul (by fun_prop : Continuous _).continuousOn).intervalIntegrable_of_Icc zero_le_one
    have hiB : IntervalIntegrable
        (fun u ↦ B u * Real.cos ((2 * (N : ℝ) + 1) * Real.pi * u)) volume 0 1 :=
      (hB.mul (by fun_prop : Continuous _).continuousOn).intervalIntegrable_of_Icc zero_le_one
    rw [← hg_int, ← intervalIntegral.integral_add hiA hiB]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [ae_ne_one] with u hu1 hm
    rw [Set.uIoc_of_le zero_le_one] at hm
    have hu : u ∈ Set.Ioo (0 : ℝ) 1 := ⟨hm.1, lt_of_le_of_ne hm.2 hu1⟩
    have hsp : Real.sin (Real.pi * u) ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi
      (mul_pos Real.pi_pos hu.1) (by nlinarith [Real.pi_pos, hu.2])).ne'
    have htele : ∀ θ : ℝ, Real.sin (Real.pi * u - θ) + ∑ k ∈ Finset.range N,
        2 * Real.sin (Real.pi * u) * Real.cos (2 * Real.pi * ((k : ℝ) + 1) * u - θ) =
        Real.sin ((2 * (N : ℝ) + 1) * Real.pi * u - θ) := fun θ ↦ by
      have hs : ∀ k : ℕ, 2 * Real.sin (Real.pi * u) *
          Real.cos (2 * Real.pi * ((k : ℝ) + 1) * u - θ) =
          Real.sin ((2 * ((k + 1 : ℕ) : ℝ) + 1) * Real.pi * u - θ) -
            Real.sin ((2 * (k : ℝ) + 1) * Real.pi * u - θ) := fun k ↦ by
        push_cast
        have h1 : (2 * ((k : ℝ) + 1) + 1) * Real.pi * u - θ =
            (2 * Real.pi * ((k : ℝ) + 1) * u - θ) + Real.pi * u := by ring
        have h2 : (2 * (k : ℝ) + 1) * Real.pi * u - θ =
            (2 * Real.pi * ((k : ℝ) + 1) * u - θ) - Real.pi * u := by ring
        rw [h1, h2, Real.sin_add (2 * Real.pi * ((k : ℝ) + 1) * u - θ),
          Real.sin_sub (2 * Real.pi * ((k : ℝ) + 1) * u - θ)]; ring
      simp_rw [hs]
      rw [Finset.sum_range_sub (fun k : ℕ ↦ Real.sin ((2 * (k : ℝ) + 1) * Real.pi * u - θ))]; simp
    have ht0 := htele 0; simp only [sub_zero] at ht0
    have htw := htele (2 * Real.pi * w * u)
    have hsum0 : (1 - u) + ∑ k ∈ Finset.range N,
        2 * (1 - u) * Real.cos (2 * Real.pi * ((k : ℝ) + 1) * u) =
        (1 - u) * Real.sin ((2 * (N : ℝ) + 1) * Real.pi * u) / Real.sin (Real.pi * u) := by
      have hfactor : (1 - u) + ∑ k ∈ Finset.range N,
          2 * (1 - u) * Real.cos (2 * Real.pi * ((k : ℝ) + 1) * u) =
          (1 - u) / Real.sin (Real.pi * u) * (Real.sin (Real.pi * u) + ∑ k ∈ Finset.range N,
            2 * Real.sin (Real.pi * u) * Real.cos (2 * Real.pi * ((k : ℝ) + 1) * u)) := by
        rw [mul_add, Finset.mul_sum]; congr 1
        · rw [div_mul_cancel₀ _ hsp]
        · refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [show (1 - u) / Real.sin (Real.pi * u) * (2 * Real.sin (Real.pi * u) *
              Real.cos (2 * Real.pi * ((k : ℝ) + 1) * u)) =
            2 * (1 - u) * Real.cos (2 * Real.pi * ((k : ℝ) + 1) * u) *
              (Real.sin (Real.pi * u) / Real.sin (Real.pi * u)) by ring,
            div_self hsp, mul_one]
      rw [hfactor, ht0]; ring
    have hsumw : beurlingKernelIntegrand u (2 * Real.pi * w) +
        Real.sin (2 * Real.pi * w * u) / Real.pi + ∑ k ∈ Finset.range N,
        2 * (1 - u) * Real.cos (2 * Real.pi * ((k : ℝ) + 1 - w) * u) =
        (1 - u) * Real.sin ((2 * (N : ℝ) + 1) * Real.pi * u - 2 * Real.pi * w * u) /
          Real.sin (Real.pi * u) := by
      rw [beurlingKernelIntegrand_of_mem_Ioo hu]
      simp_rw [show ∀ k : ℕ, 2 * Real.pi * ((k : ℝ) + 1 - w) * u =
        2 * Real.pi * ((k : ℝ) + 1) * u - 2 * Real.pi * w * u from fun _ ↦ by ring]
      have hfactor :
          (1 - u) * Real.sin (Real.pi * u - 2 * Real.pi * w * u) / Real.sin (Real.pi * u) -
          Real.sin (2 * Real.pi * w * u) / Real.pi + Real.sin (2 * Real.pi * w * u) / Real.pi +
          ∑ k ∈ Finset.range N, 2 * (1 - u) * Real.cos (2 * Real.pi * ((k : ℝ) + 1) * u -
            2 * Real.pi * w * u) =
          (1 - u) / Real.sin (Real.pi * u) * (Real.sin (Real.pi * u - 2 * Real.pi * w * u) +
            ∑ k ∈ Finset.range N, 2 * Real.sin (Real.pi * u) *
              Real.cos (2 * Real.pi * ((k : ℝ) + 1) * u - 2 * Real.pi * w * u)) := by
        rw [sub_add_cancel, mul_add, Finset.mul_sum]; congr 1
        · ring
        · refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [show (1 - u) / Real.sin (Real.pi * u) * (2 * Real.sin (Real.pi * u) *
              Real.cos (2 * Real.pi * ((k : ℝ) + 1) * u - 2 * Real.pi * w * u)) =
            2 * (1 - u) * Real.cos (2 * Real.pi * ((k : ℝ) + 1) * u - 2 * Real.pi * w * u) *
              (Real.sin (Real.pi * u) / Real.sin (Real.pi * u)) by ring,
            div_self hsp, mul_one]
      rw [hfactor, htw]; ring
    simp only [g_lhs, hsum0, hsumw, A, B, ne_of_gt hu.1, ↓reduceIte, hu]
    have hcsq : 1 - Real.cos (2 * Real.pi * w * u) = 2 * Real.sin (Real.pi * w * u) ^ 2 := by
      rw [show 2 * Real.pi * w * u = 2 * (Real.pi * w * u) by ring,
        Real.cos_two_mul, Real.cos_sq']
      ring
    rw [Real.sin_sub, ← hcsq]; field_simp [hsp]; ring
  have hdiff : Tendsto (fun N : ℕ ↦
      (1 / 2 - ∫ u in (0 : ℝ)..1, beurlingKernelIntegrand u (2 * Real.pi * w)) -
        beurlingPartialSum w N) atTop (𝓝 0) := by
    simp_rw [h_ident]; simpa using hA_lim.add hB_lim
  simpa using (tendsto_const_nhds (x := 1 / 2 -
    ∫ u in (0 : ℝ)..1, beurlingKernelIntegrand u (2 * Real.pi * w))).sub hdiff

/-! #### Bessel inequality in `L²([0, 1], ℂ)` for non-integer frequencies -/

private noncomputable def expMode (θ u : ℝ) : ℂ :=
  Complex.exp (((2 * Real.pi * θ * u : ℝ) : ℂ) * Complex.I)

private lemma integral_expMode_normSq {θ : ℝ} (hθ : θ ≠ 0) :
    Complex.normSq (∫ u in (0 : ℝ)..1, expMode θ u) =
      (Real.sin (Real.pi * θ) / (Real.pi * θ)) ^ 2 := by
  have hc : ((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr
      (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hθ)) Complex.I_ne_zero
  let F : ℝ → ℂ := fun u ↦ expMode θ u / (((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I)
  have hd : ∀ u ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F (expMode θ u) u := fun u _ ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ (2 * Real.pi * θ * t : ℝ)) (2 * Real.pi * θ) u := by
      simpa using (hasDerivAt_id u).const_mul (2 * Real.pi * θ)
    have hlin : HasDerivAt (fun t : ℝ ↦ (((2 * Real.pi * θ * t : ℝ) : ℂ) * Complex.I))
        (((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I) u :=
      h1.ofReal_comp.mul_const Complex.I
    have hdiv := hlin.cexp.div_const (((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I)
    rw [show (fun x ↦ Complex.exp (((2 * Real.pi * θ * x : ℝ) : ℂ) * Complex.I) /
        (((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I)) = F by rfl] at hdiv
    rwa [mul_div_cancel_right₀ _ hc] at hdiv
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by unfold expMode; fun_prop : Continuous _).intervalIntegrable 0 1),
    show F 1 - F 0 = (Complex.exp (((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I) - 1) /
      (((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I) by simp [F, expMode, sub_div], map_div₀]
  have hnum : Complex.normSq (Complex.exp (((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I) - 1) =
      4 * Real.sin (Real.pi * θ) ^ 2 := by
    rw [Complex.exp_mul_I, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.sub_re, Complex.cos_ofReal_re, Complex.mul_re,
      Complex.sin_ofReal_re, Complex.I_re, mul_zero, Complex.sin_ofReal_im, Complex.I_im,
      mul_one, sub_zero, add_zero, Complex.one_re, Complex.add_im, Complex.sub_im,
      Complex.cos_ofReal_im, Complex.mul_im, zero_add, Complex.one_im]
    have hsc := Real.sin_sq_add_cos_sq (2 * Real.pi * θ)
    have h2 : 1 - Real.cos (2 * Real.pi * θ) = 2 * Real.sin (Real.pi * θ) ^ 2 := by
      rw [show 2 * Real.pi * θ = 2 * (Real.pi * θ) by ring, Real.cos_two_mul, Real.cos_sq']; ring
    nlinarith
  rw [hnum, show Complex.normSq (((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I) =
      4 * (Real.pi * θ) ^ 2 by
    rw [map_mul, Complex.normSq_ofReal, Complex.normSq_I, mul_one]; ring]
  field_simp [Real.pi_ne_zero, hθ]

private lemma bessel_sum_sin_div_sq_le_one {w : ℝ} (hw : ∀ k : ℤ, w ≠ k) (s : Finset ℤ) :
    ∑ n ∈ s, (Real.sin (Real.pi * w) / (Real.pi * (w - (n : ℝ)))) ^ 2 ≤ 1 := by
  let c : ℤ → ℂ := fun n ↦ ∫ u in (0 : ℝ)..1, expMode (w - n) u
  have hc_norm : ∀ n : ℤ, Complex.normSq (c n) =
      (Real.sin (Real.pi * w) / (Real.pi * (w - (n : ℝ)))) ^ 2 := fun n ↦ by
    rw [integral_expMode_normSq (sub_ne_zero.mpr (hw n)), div_pow, div_pow,
      show Real.sin (Real.pi * (w - (n : ℝ))) ^ 2 = Real.sin (Real.pi * w) ^ 2 by
        rw [show Real.pi * (w - (n : ℝ)) = -((n : ℝ) * Real.pi - Real.pi * w) by ring,
          Real.sin_neg, neg_sq, sin_int_mul_pi_sub_sq]]
  have horth : ∀ m n : ℤ, m ≠ n → (∫ u in (0 : ℝ)..1, expMode ((m : ℝ) - (n : ℝ)) u) = 0 := by
    intro m n hmn
    have hsub : (m : ℝ) - (n : ℝ) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hmn
    have hsq := integral_expMode_normSq hsub
    rw [show Real.sin (Real.pi * ((m : ℝ) - (n : ℝ))) = 0 by
      rw [show Real.pi * ((m : ℝ) - (n : ℝ)) = (((m - n : ℤ) : ℝ) * Real.pi) by push_cast; ring]
      exact Real.sin_int_mul_pi (m - n), zero_div, sq, mul_zero] at hsq
    exact Complex.normSq_eq_zero.mp hsq
  have hmc : ∀ α β u : ℝ, expMode α u * starRingEnd ℂ (expMode β u) = expMode (α - β) u :=
    fun α β u ↦ by
      simp only [expMode, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
        mul_neg, ← Complex.exp_add]
      congr 1; push_cast; ring
  let Δ : ℝ → ℂ := fun u ↦ expMode w u - ∑ n ∈ s, c n * expMode (n : ℝ) u
  have hnn : 0 ≤ (∫ u in (0 : ℝ)..1, Δ u * starRingEnd ℂ (Δ u)).re := by
    have h0 : 0 ≤ ∫ u in (0 : ℝ)..1, Complex.normSq (Δ u) :=
      intervalIntegral.integral_nonneg zero_le_one fun u _ ↦ Complex.normSq_nonneg (Δ u)
    have hre : ∀ u : ℝ, Complex.normSq (Δ u) = (Δ u * starRingEnd ℂ (Δ u)).re := fun u ↦
      (congrArg Complex.re (Complex.mul_conj (Δ u))).symm
    simp_rw [hre] at h0
    have hΔ : Continuous fun u ↦ Δ u * starRingEnd ℂ (Δ u) := by
      change Continuous fun u ↦ (expMode w u - ∑ n ∈ s, c n * expMode (n : ℝ) u) *
        starRingEnd ℂ (expMode w u - ∑ n ∈ s, c n * expMode (n : ℝ) u)
      unfold expMode; fun_prop
    rwa [show (∫ u in (0 : ℝ)..1, (Δ u * starRingEnd ℂ (Δ u)).re) =
        (∫ u in (0 : ℝ)..1, Δ u * starRingEnd ℂ (Δ u)).re by
      simpa [RCLike.re] using
        intervalIntegral.intervalIntegral_re (hΔ.intervalIntegrable 0 1)] at h0
  have hexp : ∀ u : ℝ, Δ u * starRingEnd ℂ (Δ u) = (1 : ℂ) -
      (∑ n ∈ s, starRingEnd ℂ (c n) * expMode (w - n) u) -
      (∑ n ∈ s, c n * starRingEnd ℂ (expMode (w - n) u)) +
      ∑ m ∈ s, ∑ n ∈ s, c m * starRingEnd ℂ (c n) * expMode ((m : ℝ) - (n : ℝ)) u := fun u ↦ by
    have hww : expMode w u * starRingEnd ℂ (expMode w u) = 1 := by
      rw [hmc, sub_self]; simp [expMode]
    have ht1 : ∀ n : ℤ, expMode w u * (starRingEnd ℂ (c n) * starRingEnd ℂ (expMode (n : ℝ) u)) =
        starRingEnd ℂ (c n) * expMode (w - n) u := fun n ↦ by rw [mul_left_comm, hmc]
    have ht2 : ∀ n : ℤ, c n * expMode (n : ℝ) u * starRingEnd ℂ (expMode w u) =
        c n * starRingEnd ℂ (expMode (w - n) u) := fun n ↦ by
      rw [mul_assoc, hmc]; congr 1
      simp only [expMode, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
        mul_neg]
      congr 1; push_cast; ring
    have ht3 : ∀ m n : ℤ, c m * expMode (m : ℝ) u *
        (starRingEnd ℂ (c n) * starRingEnd ℂ (expMode (n : ℝ) u)) =
        c m * starRingEnd ℂ (c n) * expMode ((m : ℝ) - (n : ℝ)) u := fun m n ↦ by
      rw [show c m * expMode (m : ℝ) u *
          (starRingEnd ℂ (c n) * starRingEnd ℂ (expMode (n : ℝ) u)) =
        c m * starRingEnd ℂ (c n) * (expMode (m : ℝ) u * starRingEnd ℂ (expMode (n : ℝ) u)) by
          ring, hmc]
    simp only [Δ, sub_mul, Finset.sum_mul, mul_sub, map_sub, map_sum, map_mul, Finset.mul_sum,
      hww, ht1, ht2, ht3, Finset.sum_sub_distrib]
    rw [Finset.sum_comm (s := s) (t := s)]; abel
  simp_rw [hexp] at hnn
  have hiem : ∀ θ : ℝ, IntervalIntegrable (expMode θ) volume 0 1 := fun θ ↦
    (by unfold expMode; fun_prop : Continuous _).intervalIntegrable 0 1
  have hicj : ∀ θ : ℝ, IntervalIntegrable (fun u ↦ starRingEnd ℂ (expMode θ u)) volume 0 1 :=
    fun θ ↦ (by unfold expMode; fun_prop : Continuous _).intervalIntegrable 0 1
  have hisum : ∀ {α : Type} (t : Finset α) (g : α → ℝ → ℂ),
      (∀ a ∈ t, IntervalIntegrable (g a) volume 0 1) →
      IntervalIntegrable (fun u ↦ ∑ a ∈ t, g a u) volume 0 1 := by
    intro α t g hg
    induction t using Finset.cons_induction with
    | empty =>
      simp only [Finset.sum_empty]
      exact (by fun_prop : Continuous _).intervalIntegrable 0 1
    | cons a t ha ih =>
      simp_rw [Finset.sum_cons]
      exact (hg a (Finset.mem_cons_self a t)).add (ih fun b hb ↦ hg b (Finset.mem_cons_of_mem hb))
  have hi1 : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℂ)) volume 0 1 := intervalIntegrable_const
  have hi2 := hisum s (fun n u ↦ starRingEnd ℂ (c n) * expMode (w - n) u)
    fun n _ ↦ (hiem (w - n)).const_mul _
  have hi3 := hisum s (fun n u ↦ c n * starRingEnd ℂ (expMode (w - n) u))
    fun n _ ↦ (hicj (w - n)).const_mul _
  have hi4m : ∀ m : ℤ, IntervalIntegrable (fun u ↦ ∑ n ∈ s,
      c m * starRingEnd ℂ (c n) * expMode ((m : ℝ) - (n : ℝ)) u) volume 0 1 := fun m ↦
    hisum s (fun n u ↦ c m * starRingEnd ℂ (c n) * expMode ((m : ℝ) - (n : ℝ)) u)
      fun n _ ↦ (hiem ((m : ℝ) - (n : ℝ))).const_mul _
  have hi4 := hisum s (fun m u ↦ ∑ n ∈ s,
    c m * starRingEnd ℂ (c n) * expMode ((m : ℝ) - (n : ℝ)) u) fun m _ ↦ hi4m m
  rw [intervalIntegral.integral_add ((hi1.sub hi2).sub hi3) hi4,
    intervalIntegral.integral_sub (hi1.sub hi2) hi3, intervalIntegral.integral_sub hi1 hi2,
    intervalIntegral.integral_const, sub_zero, one_smul,
    intervalIntegral.integral_finsetSum (s := s)
      (f := fun n u ↦ starRingEnd ℂ (c n) * expMode (w - n) u)
      fun n _ ↦ (hiem (w - n)).const_mul _,
    intervalIntegral.integral_finsetSum (s := s)
      (f := fun n u ↦ c n * starRingEnd ℂ (expMode (w - n) u))
      fun n _ ↦ (hicj (w - n)).const_mul _,
    intervalIntegral.integral_finsetSum (s := s) (f := fun m u ↦ ∑ n ∈ s,
      c m * starRingEnd ℂ (c n) * expMode ((m : ℝ) - (n : ℝ)) u) fun m _ ↦ hi4m m] at hnn
  have ht1 : ∀ n ∈ s, (∫ u in (0 : ℝ)..1, starRingEnd ℂ (c n) * expMode (w - n) u) =
      (Complex.normSq (c n) : ℂ) := fun n _ ↦ by
    rw [intervalIntegral.integral_const_mul,
      show (∫ u in (0 : ℝ)..1, expMode (w - n) u) = c n from rfl,
      mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have ht2 : ∀ n ∈ s, (∫ u in (0 : ℝ)..1, c n * starRingEnd ℂ (expMode (w - n) u)) =
      (Complex.normSq (c n) : ℂ) := fun n _ ↦ by
    rw [intervalIntegral.integral_const_mul,
      show (∫ u in (0 : ℝ)..1, starRingEnd ℂ (expMode (w - n) u)) = starRingEnd ℂ (c n) by
        simpa [c] using intervalIntegral.intervalIntegral_conj (f := expMode (w - n)),
      Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have ht3 : ∀ m ∈ s, (∫ u in (0 : ℝ)..1, ∑ n ∈ s,
      c m * starRingEnd ℂ (c n) * expMode ((m : ℝ) - (n : ℝ)) u) =
      (Complex.normSq (c m) : ℂ) := fun m hm ↦ by
    rw [intervalIntegral.integral_finsetSum (s := s)
      (f := fun n u ↦ c m * starRingEnd ℂ (c n) * expMode ((m : ℝ) - (n : ℝ)) u)
      fun n _ ↦ (hiem ((m : ℝ) - (n : ℝ))).const_mul _]
    have htm : ∀ n ∈ s, (∫ u in (0 : ℝ)..1,
        c m * starRingEnd ℂ (c n) * expMode ((m : ℝ) - (n : ℝ)) u) =
        if n = m then (Complex.normSq (c m) : ℂ) else 0 := fun n _ ↦ by
      rw [intervalIntegral.integral_const_mul]
      by_cases hnm : n = m
      · subst hnm; simp [expMode, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      · rw [horth m n (Ne.symm hnm), mul_zero, ite_eq_right_iff.mpr fun h ↦ (hnm h).elim]
    rw [Finset.sum_congr rfl htm, Finset.sum_ite_eq' s m, ite_eq_left_iff.mpr fun h ↦ (h hm).elim]
  rw [Finset.sum_congr rfl ht1, Finset.sum_congr rfl ht2, Finset.sum_congr rfl ht3] at hnn
  simp only [Complex.add_re, Complex.sub_re, Complex.one_re, Complex.re_sum,
    Complex.ofReal_re, hc_norm] at hnn
  linarith

private lemma beurlingPartialSum_le_zero_of_neg {w : ℝ} (hw : w < 0) (N : ℕ) :
    beurlingPartialSum w N ≤ 0 := by
  unfold beurlingPartialSum
  apply mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _)
  have hstep : ∀ k : ℕ, 1 / (w - ((k : ℝ) + 1)) ^ 2 ≤
      1 / ((k : ℝ) - w) - 1 / (((k + 1 : ℕ) : ℝ) - w) := fun k ↦ by
    have hk0 : 0 < (k : ℝ) - w := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hk1 : 0 < ((k + 1 : ℕ) : ℝ) - w := by push_cast; linarith
    calc 1 / (w - ((k : ℝ) + 1)) ^ 2
        ≤ 1 / (((k : ℝ) - w) * (((k + 1 : ℕ) : ℝ) - w)) :=
          one_div_le_one_div_of_le (mul_pos hk0 hk1) (by push_cast; nlinarith)
      _ = _ := by field_simp [hk0.ne', hk1.ne']; push_cast; ring
  have hsum := (Finset.sum_le_sum fun k (_ : k ∈ Finset.range N) ↦ hstep k).trans_eq
    (Finset.sum_range_sub' (fun k : ℕ ↦ 1 / ((k : ℝ) - w)) N)
  have hNw : 0 ≤ 1 / ((N : ℝ) - w) :=
    div_nonneg zero_le_one (sub_nonneg.mpr (le_trans hw.le (Nat.cast_nonneg N)))
  simp only [CharP.cast_eq_zero, zero_sub] at hsum
  linarith [hsum, hNw, show 1 / w + 1 / -w = 0 by ring]

private lemma beurlingPartialSum_le_one_of_pos {w : ℝ} (hw_pos : 0 < w)
    (hw : ∀ k : ℤ, w ≠ k) (N : ℕ) : beurlingPartialSum w N ≤ 1 := by
  let M : ℕ := Nat.ceil (w ^ 2 * (w + 1))
  let posSet : Finset ℤ := (Finset.range N).image (fun k : ℕ ↦ ((k : ℤ) + 1))
  let negSet : Finset ℤ := (Finset.range M).image (fun m : ℕ ↦ -((m : ℤ) + 1))
  have h0_not : (0 : ℤ) ∉ posSet ∪ negSet := by
    simp only [Finset.mem_union, posSet, negSet, Finset.mem_image, Finset.mem_range]
    rintro (⟨k, _, hk⟩ | ⟨m, _, hm⟩) <;> omega
  have hdisj : Disjoint posSet negSet := by
    rw [Finset.disjoint_left]; intro z h1 h2
    simp only [posSet, negSet, Finset.mem_image, Finset.mem_range] at h1 h2
    rcases h1 with ⟨k, _, rfl⟩; rcases h2 with ⟨m, _, hm⟩; omega
  have hbessel := bessel_sum_sin_div_sq_le_one hw (insert (0 : ℤ) (posSet ∪ negSet))
  rw [Finset.sum_insert h0_not, Finset.sum_union hdisj,
    Finset.sum_image (fun _ _ _ _ h ↦ by omega),
    Finset.sum_image (fun _ _ _ _ h ↦ by omega)] at hbessel
  have hstep : ∀ m : ℕ, 1 / (w + (m : ℝ) + 1) - 1 / (w + (((m + 1 : ℕ) : ℝ)) + 1) ≤
      1 / (w + (m : ℝ) + 1) ^ 2 := fun m ↦ by
    have hm1 : 0 < w + (m : ℝ) + 1 := by positivity
    have hm2 : 0 < w + (((m + 1 : ℕ) : ℝ)) + 1 := by positivity
    calc 1 / (w + (m : ℝ) + 1) - 1 / (w + (((m + 1 : ℕ) : ℝ)) + 1)
        = 1 / ((w + (m : ℝ) + 1) * (w + (((m + 1 : ℕ) : ℝ)) + 1)) := by
          field_simp [hm1.ne', hm2.ne']; push_cast; ring
      _ ≤ _ := one_div_le_one_div_of_le (sq_pos_of_pos hm1) (by push_cast; nlinarith)
  have htail : 1 / (w + 1) - 1 / (w + (M : ℝ) + 1) ≤
      ∑ m ∈ Finset.range M, 1 / (w + (m : ℝ) + 1) ^ 2 := by
    rw [show 1 / (w + 1) - 1 / (w + (M : ℝ) + 1) =
        1 / (w + (((0 : ℕ) : ℝ)) + 1) - 1 / (w + (M : ℝ) + 1) by norm_num,
      ← Finset.sum_range_sub' (fun m : ℕ ↦ 1 / (w + (m : ℝ) + 1)) M]
    exact Finset.sum_le_sum fun m _ ↦ hstep m
  have hinv_M : 1 / (w + (M : ℝ) + 1) ≤ 1 / (w ^ 2 * (w + 1)) :=
    one_div_le_one_div_of_le (by positivity) (by have := Nat.le_ceil (w ^ 2 * (w + 1)); linarith)
  have halg : 1 / w ^ 2 + 1 / (w + 1) - 1 / (w ^ 2 * (w + 1)) = 1 / w := by
    field_simp [hw_pos.ne', (by positivity : w + 1 ≠ 0)]; ring
  have hcomp : 1 / w ≤ 1 / w ^ 2 + ∑ m ∈ Finset.range M, 1 / (w + (m : ℝ) + 1) ^ 2 := by
    linarith [htail, hinv_M, halg]
  have hsk : (Real.sin (Real.pi * w) / Real.pi) ^ 2 *
      (∑ k ∈ Finset.range N, 1 / (w - ((k : ℝ) + 1)) ^ 2) = ∑ k ∈ Finset.range N,
        (Real.sin (Real.pi * w) / (Real.pi * (w - (((k : ℤ) + 1 : ℤ) : ℝ)))) ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show (w - (((k : ℤ) + 1 : ℤ) : ℝ)) = w - ((k : ℝ) + 1) by push_cast; ring,
      ← one_div_pow, ← mul_pow, mul_one_div, div_div]
  have hsm : (Real.sin (Real.pi * w) / Real.pi) ^ 2 *
      (∑ m ∈ Finset.range M, 1 / (w + (m : ℝ) + 1) ^ 2) = ∑ m ∈ Finset.range M,
        (Real.sin (Real.pi * w) / (Real.pi * (w - ((-((m : ℤ) + 1) : ℤ) : ℝ)))) ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [show (w - ((-((m : ℤ) + 1) : ℤ) : ℝ)) = w + (m : ℝ) + 1 by push_cast; ring,
      ← one_div_pow, ← mul_pow, mul_one_div, div_div]
  have hbessel' : (Real.sin (Real.pi * w) / Real.pi) ^ 2 *
      (1 / w ^ 2 + (∑ k ∈ Finset.range N, 1 / (w - ((k : ℝ) + 1)) ^ 2) +
        ∑ m ∈ Finset.range M, 1 / (w + (m : ℝ) + 1) ^ 2) ≤ 1 := by
    rw [mul_add, mul_add, hsk, hsm, add_assoc,
      show (Real.sin (Real.pi * w) / Real.pi) ^ 2 * (1 / w ^ 2) =
        (Real.sin (Real.pi * w) / (Real.pi * (w - ((0 : ℤ) : ℝ)))) ^ 2 by
        simp only [Int.cast_zero, sub_zero]; ring]
    exact hbessel
  exact (mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)).trans hbessel'

/-- **Beurling's minorant inequality** (in Vaaler's finite-interval trigonometric form): for every
`z : ℝ`, `1 / 2 - ∫ u in 0..1, beurlingKernelIntegrand u z` is bounded above by the indicator of
`(0, ∞)` at `z`. -/
theorem one_half_sub_integral_beurlingKernelIntegrand_le (z : ℝ) :
    1 / 2 - (∫ u in (0 : ℝ)..1, beurlingKernelIntegrand u z) ≤ if 0 < z then 1 else 0 := by
  let Φ : ℝ → ℝ := fun t ↦ 1 / 2 - ∫ u in (0 : ℝ)..1, beurlingKernelIntegrand u t
  have hΦ : Continuous Φ := continuous_const.sub continuous_integral_beurlingKernelIntegrand
  change Φ z ≤ if 0 < z then 1 else 0
  have hn : ∀ w : ℝ, w < 0 → (∀ k : ℤ, w ≠ k) → Φ (2 * Real.pi * w) ≤ 0 := fun w hw hi ↦
    le_of_tendsto (tendsto_beurlingPartialSum hi)
      (Filter.Eventually.of_forall fun N ↦ beurlingPartialSum_le_zero_of_neg hw N)
  have hp : ∀ w : ℝ, 0 < w → (∀ k : ℤ, w ≠ k) → Φ (2 * Real.pi * w) ≤ 1 := fun w hw hi ↦
    le_of_tendsto (tendsto_beurlingPartialSum hi)
      (Filter.Eventually.of_forall fun N ↦ beurlingPartialSum_le_one_of_pos hw hi N)
  set w : ℝ := z / (2 * Real.pi)
  have hzw : z = 2 * Real.pi * w := by dsimp [w]; field_simp [Real.pi_ne_zero]
  have hit : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
    (Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds).inv_tendsto_atTop
  have hi1 : ∀ m : ℕ, ((m : ℝ) + 2)⁻¹ < 1 := fun m ↦
    (inv_lt_one_iff₀).mpr (Or.inr (by linarith [Nat.cast_nonneg (α := ℝ) m]))
  split_ifs with hz
  · have hwp : 0 < w := div_pos hz (mul_pos zero_lt_two Real.pi_pos)
    by_cases hwi : ∃ k : ℤ, w = k
    · rcases hwi with ⟨k, hwk⟩
      let ws : ℕ → ℝ := fun m ↦ (k : ℝ) + ((m : ℝ) + 2)⁻¹
      have hwn : ∀ m : ℕ, ∀ j : ℤ, ws m ≠ j := fun m j hmj ↦ by
        have h1 : 0 < ((m : ℝ) + 2)⁻¹ := by positivity
        have h2 := hi1 m
        have hk1 : k < j := Int.cast_lt.mp (by change (k : ℝ) < (j : ℝ); linarith [hmj])
        have hk2 : j < k + 1 := Int.cast_lt.mp
          (by change (j : ℝ) < ((k + 1 : ℤ) : ℝ); push_cast; linarith [hmj])
        omega
      have ht : Tendsto (fun m : ℕ ↦ 2 * Real.pi * ws m) atTop (𝓝 z) := by
        rw [hzw, hwk]; simpa [ws] using tendsto_const_nhds.mul (tendsto_const_nhds.add hit)
      exact le_of_tendsto ((hΦ.tendsto z).comp ht) (Filter.Eventually.of_forall fun m ↦
        hp (ws m) (by change 0 < (k : ℝ) + ((m : ℝ) + 2)⁻¹; rw [← hwk]
                      linarith [show 0 < ((m : ℝ) + 2)⁻¹ by positivity]) (hwn m))
    · push Not at hwi; rw [hzw]; exact hp w hwp hwi
  · have hwl : w ≤ 0 := div_nonpos_of_nonpos_of_nonneg (not_lt.mp hz) (by positivity)
    by_cases hwi : ∃ k : ℤ, w = k
    · rcases hwi with ⟨k, hwk⟩
      let ws : ℕ → ℝ := fun m ↦ (k : ℝ) - ((m : ℝ) + 2)⁻¹
      have hwn : ∀ m : ℕ, ∀ j : ℤ, ws m ≠ j := fun m j hmj ↦ by
        have h1 : 0 < ((m : ℝ) + 2)⁻¹ := by positivity
        have h2 := hi1 m
        have hk1 : k - 1 < j := Int.cast_lt.mp
          (by change ((k - 1 : ℤ) : ℝ) < (j : ℝ); push_cast; linarith [hmj])
        have hk2 : j < k := Int.cast_lt.mp (by change (j : ℝ) < (k : ℝ); linarith [hmj])
        omega
      have ht : Tendsto (fun m : ℕ ↦ 2 * Real.pi * ws m) atTop (𝓝 z) := by
        rw [hzw, hwk]; simpa [ws] using tendsto_const_nhds.mul (tendsto_const_nhds.sub hit)
      exact le_of_tendsto ((hΦ.tendsto z).comp ht) (Filter.Eventually.of_forall fun m ↦
        hn (ws m) (by change (k : ℝ) - ((m : ℝ) + 2)⁻¹ < 0; rw [← hwk]
                      linarith [show 0 < ((m : ℝ) + 2)⁻¹ by positivity]) (hwn m))
    · push Not at hwi; rw [hzw]; exact hn w (lt_of_le_of_ne hwl (by simpa using hwi 0)) hwi

/-! ### 3. Prawitz's smoothing inequality for symmetric real probability measures -/

/-- For any finite measure `μ` on `ℝ`, `(charFun μ t).re` equals `∫ y, cos (t * y) ∂μ`. -/
theorem charFun_re_eq_integral_cos (μ : Measure ℝ) [IsFiniteMeasure μ] (t : ℝ) :
    (charFun μ t).re = ∫ y, Real.cos (t * y) ∂μ := by
  rw [MeasureTheory.charFun_apply_real]
  have hint : Integrable (fun y : ℝ ↦ Complex.exp ((t : ℂ) * (y : ℂ) * Complex.I)) μ :=
    Integrable.of_bound (by fun_prop) 1 (Filter.Eventually.of_forall fun y ↦ by
      rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I])
  have hre := (Complex.reCLM.integral_comp_comm hint).symm
  rw [Complex.reCLM_apply] at hre
  rw [hre]
  simp [← Complex.ofReal_mul, Complex.exp_ofReal_mul_I_re]

/-- For a negation-invariant finite measure `μ` on `ℝ`, `charFun μ t` is the real integral
`∫ y, cos (t * y) ∂μ`. -/
theorem charFun_eq_integral_cos_of_isNegInvariant (μ : Measure ℝ) [IsFiniteMeasure μ]
    [μ.IsNegInvariant] (t : ℝ) :
    charFun μ t = ∫ y, Real.cos (t * y) ∂μ := by
  have heven : charFun μ (-t) = charFun μ t := by
    have hneg : μ.map Neg.neg = μ := by simp
    calc charFun μ (-t) = charFun μ (-1 * t) := by ring_nf
      _ = charFun (μ.map ((-1 : ℝ) * ·)) t := (MeasureTheory.charFun_map_mul (-1) t).symm
      _ = charFun (μ.map Neg.neg) t := by
          rw [show (fun y : ℝ ↦ (-1 : ℝ) * y) = Neg.neg by ext y; ring]
      _ = charFun μ t := by rw [hneg]
  have him : (charFun μ t).im = 0 :=
    Complex.conj_eq_iff_im.mp (by rw [← MeasureTheory.charFun_neg, heven])
  apply Complex.ext
  · simp [charFun_re_eq_integral_cos]
  · simp [him]

/-- **Prawitz's symmetric smoothing inequality**: for any negation-invariant probability measure
`μ` on `ℝ`, threshold `x : ℝ`, and bandwidth `T > 0`, the upper tail `μ.real (Set.Ioi x)` is
bounded below by `1 / 2 - ∫ u in 0..1, prawitzKernel u x T * (charFun μ (T * u)).re`. -/
theorem le_measureReal_Ioi_of_isNegInvariant (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [μ.IsNegInvariant] (x : ℝ) {T : ℝ} (hT : 0 < T) :
    1 / 2 - (∫ u in (0 : ℝ)..1, prawitzKernel u x T * (charFun μ (T * u)).re) ≤
      μ.real (Set.Ioi x) := by
  obtain ⟨C₀, hC₀⟩ := isCompact_Icc.exists_bound_of_continuousOn (continuousOn_prawitzKernel x T)
  let C : ℝ := max C₀ 0
  have hC_nonneg : 0 ≤ C := le_max_right _ _
  have hK_le : ∀ u ∈ Set.Icc (0 : ℝ) 1, |prawitzKernel u x T| ≤ C := fun u hu ↦
    (hC₀ u hu).trans (le_max_left _ _)
  let F : ℝ → ℝ → ℝ := fun u y ↦ prawitzKernel u x T * Real.cos (T * u * y)
  have hF_meas : Measurable (Function.uncurry F) :=
    (measurable_prawitzKernel.comp (measurable_fst.prodMk
      (measurable_const.prodMk measurable_const))).mul (by fun_prop)
  let ν : Measure ℝ := volume.restrict (Set.uIoc (0 : ℝ) 1)
  have hν_fin : IsFiniteMeasure ν :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_uIoc]; exact ENNReal.ofReal_lt_top⟩
  have hF_int : Integrable (Function.uncurry F) (ν.prod μ) := by
    refine Integrable.of_bound hF_meas.aestronglyMeasurable C ?_
    have h_ae_fst : ∀ᵐ u ∂ν, u ∈ Set.Icc (0 : ℝ) 1 := by
      rw [ae_restrict_iff' measurableSet_uIoc]
      filter_upwards with u hu; rw [Set.uIoc_of_le zero_le_one] at hu; exact ⟨hu.1.le, hu.2⟩
    have h_ae_prod : ∀ᵐ p : ℝ × ℝ ∂(ν.prod μ), p.1 ∈ Set.Icc (0 : ℝ) 1 := by
      rw [Measure.ae_prod_iff_ae_ae (measurableSet_Icc.preimage measurable_fst)]
      filter_upwards [h_ae_fst] with u hu
      exact Filter.Eventually.of_forall fun _ ↦ hu
    filter_upwards [h_ae_prod] with p hp
    simp only [Function.uncurry, F, Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul_of_nonneg_right (hK_le p.1 hp) (abs_nonneg _)).trans
      (mul_le_of_le_one_right hC_nonneg (Real.abs_cos_le_one _))
  have hswap : (∫ u in (0 : ℝ)..1, prawitzKernel u x T * (charFun μ (T * u)).re) =
      ∫ y, (∫ u in (0 : ℝ)..1, F u y) ∂μ := by
    simp_rw [show ∀ u : ℝ, prawitzKernel u x T * (charFun μ (T * u)).re = ∫ y, F u y ∂μ from
      fun u ↦ by rw [charFun_re_eq_integral_cos, ← integral_const_mul]]
    exact MeasureTheory.intervalIntegral_integral_swap hF_int
  rw [hswap]
  have h_inner_eq : ∀ y : ℝ, 1 / 2 - (∫ u in (0 : ℝ)..1, F u y) =
      ((1 / 2 - ∫ u in (0 : ℝ)..1, beurlingKernelIntegrand u (T * (y - x))) +
        (1 / 2 - ∫ u in (0 : ℝ)..1, beurlingKernelIntegrand u (T * (-y - x)))) / 2 := fun y ↦ by
    have hcongr : (∫ u in (0 : ℝ)..1, F u y) = ∫ u in (0 : ℝ)..1,
        (beurlingKernelIntegrand u (T * (y - x)) +
          beurlingKernelIntegrand u (T * (-y - x))) / 2 := by
      apply intervalIntegral.integral_congr_ae
      have hne : ∀ᵐ u ∂volume, u ≠ (1 : ℝ) := by simp [ae_iff]
      filter_upwards [hne] with u hu1 hu_mem
      rw [Set.uIoc_of_le zero_le_one] at hu_mem
      exact prawitzKernel_mul_cos_eq_beurlingKernelIntegrand
        ⟨hu_mem.1, lt_of_le_of_ne hu_mem.2 hu1⟩ x y T
    rw [hcongr, intervalIntegral.integral_div,
      intervalIntegral.integral_add (intervalIntegrable_beurlingKernelIntegrand _)
        (intervalIntegrable_beurlingKernelIntegrand _)]
    ring
  have h_ptwise : ∀ y : ℝ, 1 / 2 - (∫ u in (0 : ℝ)..1, F u y) ≤
      ((Set.Ioi x).indicator (fun _ ↦ (1 : ℝ)) y +
        (Set.Ioi x).indicator (fun _ ↦ (1 : ℝ)) (-y)) / 2 := fun y ↦ by
    rw [h_inner_eq y]
    have hb1 := one_half_sub_integral_beurlingKernelIntegrand_le (T * (y - x))
    have hb2 := one_half_sub_integral_beurlingKernelIntegrand_le (T * (-y - x))
    have hi1 : (if 0 < T * (y - x) then (1 : ℝ) else 0) =
        (Set.Ioi x).indicator (fun _ ↦ (1 : ℝ)) y := by
      simp [Set.indicator, Set.mem_Ioi,
        show 0 < T * (y - x) ↔ x < y from
          ⟨fun h ↦ sub_pos.mp (pos_of_mul_pos_right h hT.le), fun h ↦ mul_pos hT (sub_pos.mpr h)⟩]
    have hi2 : (if 0 < T * (-y - x) then (1 : ℝ) else 0) =
        (Set.Ioi x).indicator (fun _ ↦ (1 : ℝ)) (-y) := by
      simp [Set.indicator, Set.mem_Ioi,
        show 0 < T * (-y - x) ↔ x < -y from
          ⟨fun h ↦ sub_pos.mp (pos_of_mul_pos_right h hT.le), fun h ↦ mul_pos hT (sub_pos.mpr h)⟩]
    linarith
  have hint_Fy : Integrable (fun y : ℝ ↦ ∫ u in (0 : ℝ)..1, F u y) μ := by
    have hcont : Continuous fun y : ℝ ↦ ∫ u in (0 : ℝ)..1, F u y := by
      rw [show (fun y : ℝ ↦ ∫ u in (0 : ℝ)..1, F u y) = fun y : ℝ ↦ ((1 / 2 : ℝ) -
          ((1 / 2 - ∫ u in (0 : ℝ)..1, beurlingKernelIntegrand u (T * (y - x))) +
            (1 / 2 - ∫ u in (0 : ℝ)..1, beurlingKernelIntegrand u (T * (-y - x)))) / 2) by
        ext y; linarith [h_inner_eq y]]
      have hc1 : Continuous fun y : ℝ ↦
          ∫ u in (0 : ℝ)..1, beurlingKernelIntegrand u (T * (y - x)) :=
        continuous_integral_beurlingKernelIntegrand.comp
          (continuous_const.mul (continuous_id.sub continuous_const))
      have hc2 : Continuous fun y : ℝ ↦
          ∫ u in (0 : ℝ)..1, beurlingKernelIntegrand u (T * (-y - x)) :=
        continuous_integral_beurlingKernelIntegrand.comp
          (continuous_const.mul (continuous_neg.sub continuous_const))
      exact continuous_const.sub
        (((continuous_const.sub hc1).add (continuous_const.sub hc2)).div_const 2)
    refine Integrable.of_bound hcont.aestronglyMeasurable C
      (Filter.Eventually.of_forall fun y ↦ ?_)
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (C := C)
      (a := (0 : ℝ)) (b := (1 : ℝ)) (f := fun u ↦ F u y) fun u hu ↦ by
        rw [Set.uIoc_of_le zero_le_one] at hu; simp only [F, Real.norm_eq_abs, abs_mul]
        exact (mul_le_mul_of_nonneg_right (hK_le u ⟨hu.1.le, hu.2⟩) (abs_nonneg _)).trans
          (mul_le_of_le_one_right hC_nonneg (Real.abs_cos_le_one _))
    simpa [Real.norm_eq_abs, sub_zero] using hle
  have hint_ind1 : Integrable (fun y : ℝ ↦ (Set.Ioi x).indicator (fun _ ↦ (1 : ℝ)) y) μ :=
    (integrable_const (1 : ℝ)).indicator measurableSet_Ioi
  have hint_ind2 : Integrable (fun y : ℝ ↦ (Set.Ioi x).indicator (fun _ ↦ (1 : ℝ)) (-y)) μ :=
    (integrable_const (1 : ℝ)).indicator (measurableSet_Ioi.preimage measurable_neg)
  have hlhs_eq : 1 / 2 - (∫ y, (∫ u in (0 : ℝ)..1, F u y) ∂μ) =
      ∫ y, (1 / 2 - ∫ u in (0 : ℝ)..1, F u y) ∂μ := by
    rw [integral_sub (integrable_const _) hint_Fy, integral_const, MeasureTheory.measureReal_def,
      measure_univ, ENNReal.toReal_one, one_smul]
  have hrhs_eq : (∫ y, (((Set.Ioi x).indicator (fun _ ↦ (1 : ℝ)) y +
        (Set.Ioi x).indicator (fun _ ↦ (1 : ℝ)) (-y)) / 2) ∂μ) = μ.real (Set.Ioi x) := by
    rw [integral_div, integral_add hint_ind1 hint_ind2,
      integral_indicator measurableSet_Ioi, setIntegral_const, smul_eq_mul, mul_one]
    have hneg : μ.map Neg.neg = μ := by simp
    have hi2 : (∫ y, (Set.Ioi x).indicator (fun _ ↦ (1 : ℝ)) (-y) ∂μ) = μ.real (Set.Ioi x) := by
      rw [← integral_map measurable_neg.aemeasurable
        (hint_ind1.aestronglyMeasurable.mono_measure (by rw [hneg])),
        hneg, integral_indicator measurableSet_Ioi, setIntegral_const, smul_eq_mul, mul_one]
    rw [hi2]; ring
  rw [hlhs_eq, ← hrhs_eq]
  exact integral_mono ((integrable_const _).sub hint_Fy) ((hint_ind1.add hint_ind2).div_const 2)
    h_ptwise

/-! ### 4. Non-vacuity and symmetry-sharpness witnesses -/

/-- Non-degenerate positive witness on `TauCeti.Probability.rademacherMeasure` at threshold
`x = 0` and bandwidth `T = 2`: the Prawitz smoothing lower bound is strictly positive and bounded
above by the exact open upper tail `1 / 2`. -/
theorem prawitz_smoothing_rademacherMeasure_witness :
    0 < 1 / 2 - (∫ u in (0 : ℝ)..1, prawitzKernel u 0 2 *
        (charFun TauCeti.Probability.rademacherMeasure (2 * u)).re) ∧
      1 / 2 - (∫ u in (0 : ℝ)..1, prawitzKernel u 0 2 *
        (charFun TauCeti.Probability.rademacherMeasure (2 * u)).re) ≤
        TauCeti.Probability.rademacherMeasure.real (Set.Ioi 0) ∧
      TauCeti.Probability.rademacherMeasure.real (Set.Ioi 0) = 1 / 2 := by
  have hle :=
    le_measureReal_Ioi_of_isNegInvariant TauCeti.Probability.rademacherMeasure 0 zero_lt_two
  have hcongr : (∫ u in (0 : ℝ)..1, prawitzKernel u 0 2 *
      (charFun TauCeti.Probability.rademacherMeasure (2 * u)).re) =
      ∫ u in (0 : ℝ)..1, (1 - u) * Real.cos (2 * u) := by
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at hu
    rw [prawitzKernel_zero_mid hu 2, TauCeti.Probability.charFun_rademacherMeasure,
      Complex.ofReal_re]
  have hhalf : (1 / 2 : ℝ) = ∫ u in (0 : ℝ)..1, (1 - u) := by
    have hd : ∀ u ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun t : ℝ ↦ t - t ^ 2 / 2) (1 - u) u :=
      fun u _ ↦ (hasDerivAt_id u).sub (by simpa using (hasDerivAt_pow 2 u).div_const 2)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous _).intervalIntegrable 0 1)]; norm_num
  have hdiff : (0 : ℝ) < ∫ u in (0 : ℝ)..1, (1 - u) * (1 - Real.cos (2 * u)) := by
    have hc : ContinuousOn (fun u : ℝ ↦ (1 - u) * (1 - Real.cos (2 * u))) (Set.Icc 0 1) :=
      (by fun_prop : Continuous _).continuousOn
    have hnn : ∀ u ∈ Set.Ioc (0 : ℝ) 1, 0 ≤ (1 - u) * (1 - Real.cos (2 * u)) := fun u hu ↦
      mul_nonneg (sub_nonneg.mpr hu.2) (sub_nonneg.mpr (Real.cos_le_one (2 * u)))
    have hpos : ∃ u ∈ Set.Icc (0 : ℝ) 1, 0 < (1 - u) * (1 - Real.cos (2 * u)) := by
      refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, mul_pos (by norm_num) ?_⟩
      have hcos1 : Real.cos 1 < 1 := by
        have := Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
          ⟨by norm_num, by linarith [Real.pi_gt_three]⟩ zero_lt_one
        simpa using this
      linarith [show 2 * (1 / 2 : ℝ) = 1 by ring]
    exact intervalIntegral.integral_pos zero_lt_one hc hnn hpos
  have hint1 : IntervalIntegrable (fun u : ℝ ↦ (1 - u)) volume 0 1 :=
    (by fun_prop : Continuous _).intervalIntegrable 0 1
  have hint2 : IntervalIntegrable (fun u : ℝ ↦ (1 - u) * Real.cos (2 * u)) volume 0 1 :=
    (by fun_prop : Continuous _).intervalIntegrable 0 1
  have hsub : (∫ u in (0 : ℝ)..1, (1 - u) * (1 - Real.cos (2 * u))) =
      (∫ u in (0 : ℝ)..1, (1 - u)) - ∫ u in (0 : ℝ)..1, (1 - u) * Real.cos (2 * u) := by
    rw [← intervalIntegral.integral_sub hint1 hint2]
    congr 1 with u; ring
  have hpos : 0 < 1 / 2 - (∫ u in (0 : ℝ)..1, prawitzKernel u 0 2 *
      (charFun TauCeti.Probability.rademacherMeasure (2 * u)).re) := by
    rw [hcongr, hhalf]; linarith
  have htail : TauCeti.Probability.rademacherMeasure.real (Set.Ioi 0) = 1 / 2 := by
    rw [MeasureTheory.measureReal_def, TauCeti.Probability.rademacherMeasure_eq,
      add_apply, smul_apply, smul_apply,
      Measure.dirac_apply' _ measurableSet_Ioi, Measure.dirac_apply' _ measurableSet_Ioi]
    norm_num [ENNReal.toReal_mul]
  exact ⟨hpos, hle, htail⟩

/-- The symmetry hypothesis `[μ.IsNegInvariant]` in `le_measureReal_Ioi_of_isNegInvariant` is
necessary: `Measure.dirac (-1)` has `(dirac (-1)).real (Set.Ioi 0) = 0`, whereas its Prawitz
lower bound at `x = 0`, `T = 1` is strictly positive. -/
theorem not_prawitz_smoothing_dirac_neg_one :
    (Measure.dirac (-1 : ℝ)).real (Set.Ioi 0) <
      1 / 2 - ∫ u in (0 : ℝ)..1, prawitzKernel u 0 1 *
        (charFun (Measure.dirac (-1 : ℝ)) (1 * u)).re := by
  have hreal : (Measure.dirac (-1 : ℝ)).real (Set.Ioi 0) = 0 := by
    rw [MeasureTheory.measureReal_def, Measure.dirac_apply' _ measurableSet_Ioi]
    simp
  have hchar : ∀ u : ℝ, (charFun (Measure.dirac (-1 : ℝ)) (1 * u)).re = Real.cos u := fun u ↦ by
    rw [charFun_re_eq_integral_cos, integral_dirac]
    simp
  have hcongr : (∫ u in (0 : ℝ)..1, prawitzKernel u 0 1 *
      (charFun (Measure.dirac (-1 : ℝ)) (1 * u)).re) =
      ∫ u in (0 : ℝ)..1, (1 - u) * Real.cos u := by
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at hu
    rw [prawitzKernel_zero_mid hu 1, hchar u]
  have hhalf : (1 / 2 : ℝ) = ∫ u in (0 : ℝ)..1, (1 - u) := by
    have hd : ∀ u ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun t : ℝ ↦ t - t ^ 2 / 2) (1 - u) u :=
      fun u _ ↦ (hasDerivAt_id u).sub (by simpa using (hasDerivAt_pow 2 u).div_const 2)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous _).intervalIntegrable 0 1)]; norm_num
  have hdiff : (0 : ℝ) < ∫ u in (0 : ℝ)..1, (1 - u) * (1 - Real.cos u) := by
    have hc : ContinuousOn (fun u : ℝ ↦ (1 - u) * (1 - Real.cos u)) (Set.Icc 0 1) :=
      (by fun_prop : Continuous _).continuousOn
    have hnn : ∀ u ∈ Set.Ioc (0 : ℝ) 1, 0 ≤ (1 - u) * (1 - Real.cos u) := fun u hu ↦
      mul_nonneg (sub_nonneg.mpr hu.2) (sub_nonneg.mpr (Real.cos_le_one u))
    have hpos : ∃ u ∈ Set.Icc (0 : ℝ) 1, 0 < (1 - u) * (1 - Real.cos u) := by
      refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, mul_pos (by norm_num) ?_⟩
      have : Real.cos (1 / 2 : ℝ) < 1 := by
        have := Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
          ⟨by norm_num, by linarith [Real.pi_gt_three]⟩ (by norm_num : (0 : ℝ) < 1 / 2)
        simpa using this
      linarith
    exact intervalIntegral.integral_pos zero_lt_one hc hnn hpos
  have hint1 : IntervalIntegrable (fun u : ℝ ↦ (1 - u)) volume 0 1 :=
    (by fun_prop : Continuous _).intervalIntegrable 0 1
  have hint2 : IntervalIntegrable (fun u : ℝ ↦ (1 - u) * Real.cos u) volume 0 1 :=
    (by fun_prop : Continuous _).intervalIntegrable 0 1
  have hsub : (∫ u in (0 : ℝ)..1, (1 - u) * (1 - Real.cos u)) =
      (∫ u in (0 : ℝ)..1, (1 - u)) - ∫ u in (0 : ℝ)..1, (1 - u) * Real.cos u := by
    rw [← intervalIntegral.integral_sub hint1 hint2]
    congr 1 with u; ring
  rw [hreal, hcongr, hhalf]
  linarith

end ProbabilityTheory
