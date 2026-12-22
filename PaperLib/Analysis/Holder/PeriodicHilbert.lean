module

public import PaperLib.Analysis.Holder.Periodic
public import Mathlib.Algebra.Group.EvenFunction

import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Topology.MetricSpace.Holder

/-!
# Periodic Hilbert Transform and Privalov's Theorem

Constructs the periodic Hilbert transform (conjugate function operator) on the `2π`-periodic Hölder
spaces `PeriodicHolderSpace (2 * Real.pi) β ℝ` (`C_{2π}^{0,β}`) and
`PeriodicC1HolderSpace (2 * Real.pi) β ℝ` (`C_{2π}^{1,β}`) for `0 < β < 1`, and proves Privalov's
theorem, Fourier multiplier identities, inversion on zero-mean functions, shift/periodicity
preservation, reflection anti-equivariance (even ↔ odd), and commutation with differentiation.

## Main declarations

* `PeriodicHolderSpace.periodicHilbertFun`, `PeriodicHolderSpace.periodicHilbertL`:
  Privalov's theorem — boundedness of the periodic Hilbert transform on `C_{2π}^{0,β}(ℝ, ℝ)`
  for `0 < β < 1`.
* `PeriodicHolderSpace.periodicHilbertL_const`, `PeriodicHolderSpace.periodicHilbertL_constL`,
  `PeriodicHolderSpace.periodicHilbertL_cosModeL`, `PeriodicHolderSpace.periodicHilbertL_sinModeL`:
  explicit action on constants and trigonometric modes.
* `PeriodicHolderSpace.periodicHilbertL_phaseShiftL`,
  `PeriodicHolderSpace.periodic_periodicHilbertL_of_periodic`,
  `PeriodicHolderSpace.periodicHilbertL_eq_neg_comp_neg`,
  `PeriodicHolderSpace.periodicHilbertL_odd_of_even`,
  `PeriodicHolderSpace.periodicHilbertL_even_of_odd`:
  translation equivariance, preservation of finer periods `P` (e.g. `2π / K`), and reflection
  anti-equivariance (even ↔ odd).
* `PeriodicHolderSpace.integral_periodicHilbertL`,
  `PeriodicHolderSpace.fourierCoeffL_periodicHilbertL`,
  `PeriodicHolderSpace.periodicHilbertL_periodicHilbertL`,
  `PeriodicHolderSpace.periodicHilbertL_periodicHilbertL_of_integral_eq_zero`:
  zero mean, complex Fourier multiplier `-i · sign(k)`, and `H² = -Id` on zero-mean functions.
* `PeriodicC1HolderSpace.periodicHilbertC1L`, `PeriodicC1HolderSpace.derivL_periodicHilbertC1L`,
  `PeriodicC1HolderSpace.periodicHilbertC1L_periodicHilbertC1L`,
  `PeriodicC1HolderSpace.periodicHilbertC1L_phaseShiftL`,
  `PeriodicC1HolderSpace.periodic_periodicHilbertC1L_of_periodic`,
  `PeriodicC1HolderSpace.periodicHilbertC1L_odd_of_even`,
  `PeriodicC1HolderSpace.periodicHilbertC1L_even_of_odd`:
  the periodic Hilbert transform on `C_{2π}^{1,β}(ℝ, ℝ)` and its commutation with `derivL`.
* `periodicHilbert_positive_witness`, `periodicHilbert_negative_witness`:
  non-vacuity and zero-mean sharpness witnesses.

## References

* Jun Wang, Fei Xu, Yong Zhang, *On the annular overdetermined problems with linear and power
  nonlinearities in $\mathbb{R}^2$*, arXiv:2610.24397 (2026) (source licensed under CC BY 4.0).
-/

public section
noncomputable section
open Filter MeasureTheory Metric Set Topology
open scoped NNReal ENNReal BoundedContinuousFunction

namespace TauCeti

/-! ### 1. Cotangent Kernel and Power-Weight Integrability Estimates -/

section KernelEstimates
private theorem abs_sin_ge_of_le {x : ℝ} (hx : |x| ≤ 3 * Real.pi / 4) :
    |x| / (2 * Real.pi) ≤ |Real.sin x| := by
  have hpi := Real.pi_pos
  have hnn (y : ℝ) (hy0 : 0 ≤ y) (hy1 : y ≤ 3 * Real.pi / 4) :
      y / (2 * Real.pi) ≤ |Real.sin y| := by
    rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hy0 (by linarith))]
    by_cases hy2 : y ≤ Real.pi / 2
    · exact ((div_le_iff₀ (by positivity)).mpr (by
        have : 2 / Real.pi * y * (2 * Real.pi) = 4 * y := by field_simp [hpi.ne']; ring
        linarith)).trans (Real.mul_le_sin hy0 hy2)
    · push Not at hy2
      have h1 : 2 / Real.pi * (Real.pi - y) ≤ Real.sin y := by
        rw [← Real.sin_pi_sub]; exact Real.mul_le_sin (by linarith) (by linarith)
      have : 2 / Real.pi * (Real.pi / 4) = 1 / 2 := by field_simp [hpi.ne']; ring
      have h2 : (1 / 2 : ℝ) ≤ 2 / Real.pi * (Real.pi - y) := by nlinarith [div_pos two_pos hpi]
      exact ((div_le_iff₀ (by positivity)).mpr (by linarith)).trans (h2.trans h1)
  rcases le_total 0 x with hx0 | hx0
  · rw [abs_of_nonneg hx0] at hx ⊢; exact hnn x hx0 hx
  · rw [abs_of_nonpos hx0] at hx ⊢
    simpa [Real.sin_neg, abs_neg] using hnn (-x) (neg_nonneg.mpr hx0) hx

private theorem abs_sin_half_ge {t : ℝ} (ht : |t| ≤ Real.pi) :
    |t| / Real.pi ≤ |Real.sin (t / 2)| := by
  have hnn (y : ℝ) (hy0 : 0 ≤ y) (hy1 : y ≤ Real.pi) : y / Real.pi ≤ |Real.sin (y / 2)| := by
    rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))]
    have h := Real.mul_le_sin (x := y / 2) (by linarith) (by linarith)
    rwa [show 2 / Real.pi * (y / 2) = y / Real.pi by field_simp [Real.pi_pos.ne']] at h
  rcases le_total 0 t with ht0 | ht0
  · rw [abs_of_nonneg ht0] at ht ⊢; exact hnn t ht0 ht
  · rw [abs_of_nonpos ht0] at ht ⊢
    simpa [neg_div, Real.sin_neg, abs_neg] using hnn (-t) (neg_nonneg.mpr ht0) ht

private theorem abs_cot_half_le {t : ℝ} (ht : |t| ≤ Real.pi) :
    |Real.cot (t / 2)| ≤ Real.pi * |t|⁻¹ := by
  by_cases ht0 : t = 0
  · simp [ht0, Real.cot_eq_cos_div_sin]
  · have htabs : 0 < |t| := abs_pos.mpr ht0; rw [Real.cot_eq_cos_div_sin, abs_div]
    exact (div_le_div₀ zero_le_one (Real.abs_cos_le_one _)
      (div_pos htabs Real.pi_pos) (abs_sin_half_ge ht)).trans_eq
      (by field_simp [Real.pi_pos.ne', htabs.ne'])

private theorem cot_half_neg (t : ℝ) : Real.cot ((-t) / 2) = -Real.cot (t / 2) := by
  rw [Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin, neg_div, Real.cos_neg, Real.sin_neg,
    div_neg]

private theorem cot_half_add_two_pi (t : ℝ) :
    Real.cot ((t + 2 * Real.pi) / 2) = Real.cot (t / 2) := by
  rw [Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin,
    show (t + 2 * Real.pi) / 2 = t / 2 + Real.pi by ring,
    Real.cos_add_pi, Real.sin_add_pi, neg_div_neg_eq]

private theorem abs_cot_half_add_sub_le {t h : ℝ} (hh : |h| ≤ Real.pi / 4)
    (ht1 : 2 * |h| ≤ |t|) (ht2 : |t| ≤ Real.pi) :
    |Real.cot ((t + h) / 2) - Real.cot (t / 2)| ≤ 4 * Real.pi ^ 2 * |h| / t ^ 2 := by
  by_cases hh0 : h = 0
  · simp [hh0]
  · have hhpos : 0 < |h| := abs_pos.mpr hh0; have htpos : 0 < |t| := by linarith
    have hth_ge : |t| / 2 ≤ |t + h| := by
      have htri := abs_sub_abs_le_abs_sub t (-h); simp only [sub_neg_eq_add, abs_neg] at htri
      linarith
    have hsin1 : |t| / (8 * Real.pi) ≤ |Real.sin ((t + h) / 2)| := by
      have h1 := abs_sin_ge_of_le (x := (t + h) / 2) (by
        rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]; linarith [abs_add_le t h])
      rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2), div_div] at h1
      exact ((div_le_div_iff₀ (by positivity) (by positivity)).mpr
        (by nlinarith [Real.pi_pos])).trans h1
    have hsin2 := abs_sin_half_ge ht2
    have hne1 : Real.sin ((t + h) / 2) ≠ 0 := abs_pos.mp (lt_of_lt_of_le (by positivity) hsin1)
    have hne2 : Real.sin (t / 2) ≠ 0 := abs_pos.mp (lt_of_lt_of_le (by positivity) hsin2)
    have hsub : Real.cot ((t + h) / 2) - Real.cot (t / 2) =
        Real.sin (-(h / 2)) / (Real.sin ((t + h) / 2) * Real.sin (t / 2)) := by
      rw [Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin,
        show -(h / 2) = t / 2 - (t + h) / 2 by ring, Real.sin_sub]; field_simp [hne1, hne2]
    rw [hsub, abs_div, abs_mul, Real.sin_neg, abs_neg]
    have hnum : |Real.sin (h / 2)| ≤ |h| / 2 := by
      simpa [dist_eq_norm, Real.sin_zero, abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)] using
        Real.lipschitzWith_sin.dist_le_mul (h / 2) 0
    refine (div_le_div₀ (by positivity) hnum (by positivity)
      (mul_le_mul hsin1 hsin2 (by positivity) (abs_nonneg _))).trans_eq ?_
    have htne : t ≠ 0 := abs_pos.mp htpos; field_simp [Real.pi_pos.ne', htne]; rw [sq_abs]; ring

private theorem intervalIntegrable_abs_rpow_sub_one {β : ℝ≥0} (hβ0 : 0 < β) (a b : ℝ) :
    IntervalIntegrable (fun t : ℝ ↦ |t| ^ ((β : ℝ) - 1)) volume a b := by
  have hr : -1 < (β : ℝ) - 1 := by have : (0 : ℝ) < β := hβ0; linarith
  let M : ℝ := max |a| |b|; have hM0 : 0 ≤ M := le_trans (abs_nonneg a) (le_max_left _ _)
  have hpos : IntervalIntegrable (fun t : ℝ ↦ |t| ^ ((β : ℝ) - 1)) volume 0 M := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hM0]
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hM0).mp
      (intervalIntegral.intervalIntegrable_rpow' hr)).congr_fun
      (fun t ht ↦ by simp [abs_of_pos ht.1]) measurableSet_Ioc
  have hneg : IntervalIntegrable (fun t : ℝ ↦ |t| ^ ((β : ℝ) - 1)) volume (-M) 0 := by
    simpa only [abs_neg, neg_zero] using ((IntervalIntegrable.iff_comp_neg).mp hpos).symm
  refine (hneg.trans hpos).mono_set (Set.uIcc_subset_uIcc ?_ ?_)
  · rw [Set.uIcc_of_le (by linarith)]
    exact ⟨by linarith [neg_abs_le a, le_max_left |a| |b|],
      (le_abs_self a).trans (le_max_left _ _)⟩
  · rw [Set.uIcc_of_le (by linarith)]
    exact ⟨by linarith [neg_abs_le b, le_max_right |a| |b|],
      (le_abs_self b).trans (le_max_right _ _)⟩

private theorem integral_abs_rpow_sub_one {β : ℝ≥0} (hβ0 : 0 < β) {r : ℝ} (hr : 0 ≤ r) :
    ∫ t in (-r)..r, |t| ^ ((β : ℝ) - 1) = 2 * r ^ (β : ℝ) / (β : ℝ) := by
  have hβpos : (0 : ℝ) < (β : ℝ) := hβ0
  have h0r : ∫ t in (0 : ℝ)..r, |t| ^ ((β : ℝ) - 1) = r ^ (β : ℝ) / (β : ℝ) := by
    rw [intervalIntegral.integral_congr (g := fun t : ℝ ↦ t ^ ((β : ℝ) - 1)) fun t ht ↦ by
        rw [Set.uIcc_of_le hr] at ht; simp [abs_of_nonneg ht.1],
      integral_rpow (Or.inl (by linarith)), sub_add_cancel, Real.zero_rpow hβpos.ne', sub_zero]
  have hneg : ∫ t in (-r)..(0 : ℝ), |t| ^ ((β : ℝ) - 1) =
      ∫ t in (0 : ℝ)..r, |t| ^ ((β : ℝ) - 1) := by
    simpa [abs_neg, neg_neg, neg_zero] using
      intervalIntegral.integral_comp_neg (fun t : ℝ ↦ |t| ^ ((β : ℝ) - 1)) (a := -r) (b := 0)
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_abs_rpow_sub_one hβ0 (-r) 0)
    (intervalIntegrable_abs_rpow_sub_one hβ0 0 r), hneg, h0r]; ring

private theorem integral_rpow_sub_two_le {β : ℝ≥0} (hβ1 : β < 1) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ Real.pi) :
    ∫ t in δ..Real.pi, t ^ ((β : ℝ) - 2) ≤ δ ^ ((β : ℝ) - 1) / (1 - (β : ℝ)) := by
  have h1β : 0 < 1 - (β : ℝ) := sub_pos.mpr (by exact_mod_cast hβ1)
  have h0m : (0 : ℝ) ∉ Set.uIcc δ Real.pi := by rw [Set.uIcc_of_le hδ1]; rintro ⟨h1, _⟩; linarith
  rw [integral_rpow (Or.inr ⟨by linarith, h0m⟩), show (β : ℝ) - 2 + 1 = (β : ℝ) - 1 by ring,
    show (Real.pi ^ ((β : ℝ) - 1) - δ ^ ((β : ℝ) - 1)) / ((β : ℝ) - 1) =
      (δ ^ ((β : ℝ) - 1) - Real.pi ^ ((β : ℝ) - 1)) / (1 - (β : ℝ)) by
      rw [show (β : ℝ) - 1 = -(1 - (β : ℝ)) by ring, div_neg]; ring]
  exact div_le_div_of_nonneg_right (by linarith [Real.rpow_nonneg Real.pi_pos.le ((β : ℝ) - 1)])
    h1β.le

private theorem measurable_cot_half : Measurable (fun t : ℝ ↦ Real.cot (t / 2)) := by
  rw [show (fun t : ℝ ↦ Real.cot (t / 2)) = fun t : ℝ ↦ Real.cos (t / 2) / Real.sin (t / 2) from
    funext fun t ↦ Real.cot_eq_cos_div_sin (t / 2)]; fun_prop

private theorem continuousOn_cot_half_add {h a b : ℝ}
    (h1 : ∀ s ∈ Set.uIcc a b, 0 < |s + h| ∧ |s + h| < 2 * Real.pi) :
    ContinuousOn (fun s : ℝ ↦ Real.cot ((s + h) / 2)) (Set.uIcc a b) := by
  rw [show (fun s : ℝ ↦ Real.cot ((s + h) / 2)) =
      fun s : ℝ ↦ Real.cos ((s + h) / 2) / Real.sin ((s + h) / 2) from
    funext fun s ↦ Real.cot_eq_cos_div_sin ((s + h) / 2)]
  refine ContinuousOn.div (by fun_prop) (by fun_prop) fun s hs ↦ ?_
  have ⟨hpos, hlt⟩ := h1 s hs
  rcases lt_or_gt_of_ne (abs_pos.mp hpos) with hneg | hpos'
  · rw [abs_of_neg hneg] at hlt
    have := Real.sin_pos_of_pos_of_lt_pi (x := -((s + h) / 2)) (by linarith) (by linarith)
    rw [Real.sin_neg] at this; linarith
  · rw [abs_of_pos hpos'] at hlt
    exact (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'

private theorem mem_uIcc_add {s a b : ℝ} (h : ℝ) (hs : s ∈ Set.uIcc a b) :
    s + h ∈ Set.uIcc (a + h) (b + h) := by
  rcases le_total a b with hle | hle
  · rw [Set.uIcc_of_le hle] at hs; rw [Set.uIcc_of_le (by linarith)]
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  · rw [Set.uIcc_of_ge hle] at hs; rw [Set.uIcc_of_ge (by linarith)]
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩

private theorem uIcc_bounds {x a b : ℝ} (lo hi : ℝ) (hx : x ∈ Set.uIcc a b)
    (ha1 : lo ≤ a) (ha2 : a ≤ hi) (hb1 : lo ≤ b) (hb2 : b ≤ hi) : lo ≤ x ∧ x ≤ hi :=
  Set.uIcc_subset_Icc ⟨ha1, ha2⟩ ⟨hb1, hb2⟩ hx

end KernelEstimates

/-! ### 2. Periodic Hilbert Transform and Privalov's Theorem on `C_{2π}^{0,β}` -/

namespace PeriodicHolderSpace

/-- Pointwise formula for the periodic Hilbert transform on `C_{2π}^{0,β}(ℝ, ℝ)`:
`(periodicHilbertFun u) θ = (2π)⁻¹ ∫_{-π}^π (u(θ - t) - u(θ)) cot(t/2) dt`. -/
def periodicHilbertFun {β : ℝ≥0} (u : PeriodicHolderSpace (2 * Real.pi) β ℝ) (θ : ℝ) : ℝ :=
  (2 * Real.pi)⁻¹ * ∫ t in (-Real.pi)..Real.pi, (u (θ - t) - u θ) * Real.cot (t / 2)

private theorem hilbertKernel_norm_le {β : ℝ≥0} (u : PeriodicHolderSpace (2 * Real.pi) β ℝ)
    (θ : ℝ) {t : ℝ} (ht : |t| ≤ Real.pi) :
    ‖(u (θ - t) - u θ) * Real.cot (t / 2)‖ ≤
      Real.pi * (nnHolderNorm β (u : ℝ → ℝ) : ℝ) * |t| ^ ((β : ℝ) - 1) := by
  by_cases ht0 : t = 0
  · simp only [ht0, sub_zero, sub_self, zero_mul, norm_zero]; positivity
  · have htabs : 0 < |t| := abs_pos.mpr ht0
    have hH : |u (θ - t) - u θ| ≤ (nnHolderNorm β (u : ℝ → ℝ) : ℝ) * |t| ^ (β : ℝ) := by
      simpa [Real.dist_eq, show θ - t - θ = -t by ring, abs_neg] using
        u.holderWith.dist_le (θ - t) θ
    rw [Real.norm_eq_abs, abs_mul]
    calc _ ≤ ((nnHolderNorm β (u : ℝ → ℝ) : ℝ) * |t| ^ (β : ℝ)) * (Real.pi * |t|⁻¹) :=
          mul_le_mul hH (abs_cot_half_le ht) (abs_nonneg _) (by positivity)
      _ = Real.pi * (nnHolderNorm β (u : ℝ → ℝ) : ℝ) * (|t| ^ (β : ℝ) * |t| ^ (-1 : ℝ)) := by
          rw [Real.rpow_neg_one]; ring
      _ = _ := by rw [← Real.rpow_add htabs, sub_eq_add_neg]

private theorem intervalIntegrable_hilbertKernel {β : ℝ≥0} (hβ0 : 0 < β)
    (u : PeriodicHolderSpace (2 * Real.pi) β ℝ) (θ : ℝ) {a b : ℝ}
    (ha : -Real.pi ≤ a) (hb : b ≤ Real.pi) (hab : a ≤ b) :
    IntervalIntegrable (fun t : ℝ ↦ (u (θ - t) - u θ) * Real.cot (t / 2)) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  refine (((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp
    (intervalIntegrable_abs_rpow_sub_one hβ0 a b)).const_mul
    (Real.pi * (nnHolderNorm β (u : ℝ → ℝ) : ℝ))).mono'
    ((((u.continuous.comp (continuous_const.sub continuous_id)).sub continuous_const).measurable.mul
      measurable_cot_half).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact hilbertKernel_norm_le u θ (abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩)

private theorem abs_integral_hilbertKernel_le {β : ℝ≥0} (hβ0 : 0 < β)
    (u : PeriodicHolderSpace (2 * Real.pi) β ℝ) (θ : ℝ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ Real.pi) :
    |∫ t in (-r)..r, (u (θ - t) - u θ) * Real.cot (t / 2)| ≤
      2 * Real.pi / (β : ℝ) * (nnHolderNorm β (u : ℝ → ℝ) : ℝ) * r ^ (β : ℝ) := by
  have h1 := intervalIntegral.norm_integral_le_of_norm_le (by linarith)
    (f := fun t : ℝ ↦ (u (θ - t) - u θ) * Real.cot (t / 2))
    (g := fun t : ℝ ↦ Real.pi * (nnHolderNorm β (u : ℝ → ℝ) : ℝ) * |t| ^ ((β : ℝ) - 1))
    (by filter_upwards with t ht
        exact hilbertKernel_norm_le u θ (abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩))
    ((intervalIntegrable_abs_rpow_sub_one hβ0 (-r) r).const_mul _)
  rw [Real.norm_eq_abs, intervalIntegral.integral_const_mul,
    integral_abs_rpow_sub_one hβ0 hr0] at h1
  exact h1.trans_eq (by ring)

private theorem abs_periodicHilbertFun_le {β : ℝ≥0} (hβ0 : 0 < β)
    (u : PeriodicHolderSpace (2 * Real.pi) β ℝ) (θ : ℝ) :
    |periodicHilbertFun u θ| ≤
      Real.pi ^ (β : ℝ) / (β : ℝ) * (nnHolderNorm β (u : ℝ → ℝ) : ℝ) := by
  unfold periodicHilbertFun; rw [abs_mul, abs_of_pos (inv_pos.mpr Real.two_pi_pos)]
  exact (mul_le_mul_of_nonneg_left (abs_integral_hilbertKernel_le hβ0 u θ Real.pi_pos.le le_rfl)
    (by positivity)).trans_eq (by field_simp [Real.pi_pos.ne'])

private theorem periodic_periodicHilbertFun {β : ℝ≥0}
    (u : PeriodicHolderSpace (2 * Real.pi) β ℝ) :
    Function.Periodic (periodicHilbertFun u) (2 * Real.pi) := fun θ ↦ by
  unfold periodicHilbertFun; congr 1
  exact intervalIntegral.integral_congr fun t _ ↦ by
    rw [show θ + 2 * Real.pi - t = (θ - t) + 2 * Real.pi by ring, u.apply_add_period,
      u.apply_add_period]

private def privalovConst (β : ℝ≥0) : ℝ := 8 / (β : ℝ) + 3 + 4 * Real.pi / (1 - (β : ℝ))

private theorem privalovConst_nonneg {β : ℝ≥0} (hβ0 : 0 < β) (hβ1 : β < 1) :
    0 ≤ privalovConst β := by
  have h0 : (0 : ℝ) < β := hβ0; have h1 : 0 < 1 - (β : ℝ) := sub_pos.mpr (by exact_mod_cast hβ1)
  unfold privalovConst; positivity

private theorem privalov_shifted_integrable {β : ℝ≥0}
    (u : PeriodicHolderSpace (2 * Real.pi) β ℝ) (θ₁ h a b : ℝ)
    (hab : ∀ s ∈ Set.uIcc a b, 0 < |s + h| ∧ |s + h| < 2 * Real.pi) :
    IntervalIntegrable (fun s : ℝ ↦ (u (θ₁ - s) - u θ₁) * Real.cot ((s + h) / 2)) volume a b :=
  (((u.continuous.comp (continuous_const.sub continuous_id)).sub
    continuous_const).continuousOn.mul (continuousOn_cot_half_add hab)).intervalIntegrable

private theorem privalov_far_decomp {β : ℝ≥0} (hβ0 : 0 < β)
    (u : PeriodicHolderSpace (2 * Real.pi) β ℝ) {θ₁ θ₂ : ℝ}
    (hhpos : 0 < |θ₂ - θ₁|) (hh_lt : |θ₂ - θ₁| < Real.pi / 4) :
    let h := θ₂ - θ₁
    let δ := 2 * |h|
    let g₂ : ℝ → ℝ := fun t ↦ (u (θ₂ - t) - u θ₂) * Real.cot (t / 2)
    let f : ℝ → ℝ := fun s ↦ (u (θ₁ - s) - u θ₁) * Real.cot ((s + h) / 2)
    (∫ t in (-Real.pi)..(-δ), g₂ t) + (∫ t in δ..Real.pi, g₂ t) =
      ((∫ s in (-Real.pi)..(-δ), f s) + (∫ s in δ..Real.pi, f s)) +
        ((∫ s in (-δ)..(-δ - h), f s) + (∫ s in (δ - h)..δ, f s)) := by
  intro h δ g₂ f
  have hδlt : δ < Real.pi := by linarith [Real.pi_pos]
  have hcotI (a b : ℝ) (hab : ∀ s ∈ Set.uIcc a b, 0 < |s| ∧ |s| < 2 * Real.pi) :
      IntervalIntegrable (fun t : ℝ ↦ Real.cot (t / 2)) volume a b := by
    simpa using (continuousOn_cot_half_add (h := 0) (by simpa using hab)).intervalIntegrable
  have hcot_neg := hcotI (-Real.pi) (-δ) fun s hs ↦ by
    rw [Set.uIcc_of_le (by linarith)] at hs; rw [abs_of_neg (by linarith [hs.2])]
    exact ⟨by linarith [hs.2], by linarith [hs.1, Real.pi_pos]⟩
  have hcot_pos := hcotI δ Real.pi fun s hs ↦ by
    rw [Set.uIcc_of_le hδlt.le] at hs; rw [abs_of_pos (by linarith [hs.1])]
    exact ⟨by linarith [hs.1], by linarith [hs.2, Real.pi_pos]⟩
  have hcot_odd : (∫ t in (-Real.pi)..(-δ), Real.cot (t / 2)) +
      (∫ t in δ..Real.pi, Real.cot (t / 2)) = 0 := by
    have hc := intervalIntegral.integral_comp_neg (fun t : ℝ ↦ Real.cot (t / 2))
      (a := -Real.pi) (b := -δ)
    simp_rw [cot_half_neg, intervalIntegral.integral_neg, neg_neg] at hc; linarith
  have hfN (a b : ℝ) (h1 : -(3 * Real.pi / 2) ≤ a + h) (h2 : a + h ≤ -|h|)
      (h3 : -(3 * Real.pi / 2) ≤ b + h) (h4 : b + h ≤ -|h|) :=
    privalov_shifted_integrable u θ₁ h a b fun s hs ↦ by
      have ⟨_, _⟩ := uIcc_bounds (-(3 * Real.pi / 2)) (-|h|) (mem_uIcc_add h hs) h1 h2 h3 h4
      rw [abs_of_neg (by linarith)]; exact ⟨by linarith, by linarith [Real.pi_pos]⟩
  have hfP (a b : ℝ) (h1 : |h| ≤ a + h) (h2 : a + h ≤ 3 * Real.pi / 2)
      (h3 : |h| ≤ b + h) (h4 : b + h ≤ 3 * Real.pi / 2) :=
    privalov_shifted_integrable u θ₁ h a b fun s hs ↦ by
      have ⟨_, _⟩ := uIcc_bounds |h| (3 * Real.pi / 2) (mem_uIcc_add h hs) h1 h2 h3 h4
      rw [abs_of_pos (by linarith)]; exact ⟨by linarith, by linarith [Real.pi_pos]⟩
  have hI1 := hfN (-Real.pi - h) (-Real.pi) (by linarith) (by linarith)
    (by linarith [neg_abs_le h]) (by linarith [le_abs_self h])
  have hI2 := hfN (-Real.pi) (-δ) (by linarith [neg_abs_le h]) (by linarith [le_abs_self h])
    (by linarith [neg_abs_le h]) (by linarith [le_abs_self h])
  have hI3 := hfN (-δ) (-δ - h) (by linarith [neg_abs_le h]) (by linarith [le_abs_self h])
    (by linarith) (by linarith)
  have hI4 := hfP (δ - h) δ (by linarith) (by linarith)
    (by linarith [neg_abs_le h]) (by linarith [le_abs_self h])
  have hI5 := hfP δ Real.pi (by linarith [neg_abs_le h]) (by linarith [le_abs_self h])
    (by linarith [neg_abs_le h]) (by linarith [le_abs_self h])
  have hI6 := hfP Real.pi (Real.pi - h) (by linarith [neg_abs_le h])
    (by linarith [le_abs_self h]) (by linarith) (by linarith)
  have hrew (a b : ℝ) (hcI : IntervalIntegrable (fun t : ℝ ↦ Real.cot (t / 2)) volume a b)
      (hg2I : IntervalIntegrable g₂ volume a b) :
      ∫ t in a..b, g₂ t = (∫ s in (a - h)..(b - h), f s) +
        (u θ₁ - u θ₂) * ∫ t in a..b, Real.cot (t / 2) := by
    have hsub : IntervalIntegrable (fun t : ℝ ↦ (u (θ₂ - t) - u θ₁) * Real.cot (t / 2))
        volume a b := by
      rw [show (fun t : ℝ ↦ (u (θ₂ - t) - u θ₁) * Real.cot (t / 2)) =
        fun t : ℝ ↦ g₂ t - (u θ₁ - u θ₂) * Real.cot (t / 2) from
        funext fun t ↦ by simp only [g₂]; ring]; exact hg2I.sub (hcI.const_mul _)
    have hshift : ∫ t in a..b, (u (θ₂ - t) - u θ₁) * Real.cot (t / 2) =
        ∫ s in (a - h)..(b - h), f s := by
      simpa only [f, show ∀ t, t - h + h = t by intro t; ring,
        show ∀ t, θ₁ - (t - h) = θ₂ - t by intro t; linarith] using
        intervalIntegral.integral_comp_sub_right f h (a := a) (b := b)
    rw [← hshift, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add hsub (hcI.const_mul _)]
    exact intervalIntegral.integral_congr fun t _ ↦ by simp only [g₂]; ring
  have hcancel : (∫ s in (-Real.pi - h)..(-Real.pi), f s) +
      (∫ s in Real.pi..(Real.pi - h), f s) = 0 := by
    have hcomp := intervalIntegral.integral_comp_add_right f (2 * Real.pi)
      (a := -Real.pi - h) (b := -Real.pi)
    have hf_per : ∀ s, f (s + 2 * Real.pi) = f s := fun s ↦ by
      simp only [f]
      rw [show θ₁ - (s + 2 * Real.pi) = (θ₁ - s) - 2 * Real.pi by ring, u.apply_sub_period,
        show (s + 2 * Real.pi + h) / 2 = (s + h + 2 * Real.pi) / 2 by ring, cot_half_add_two_pi]
    simp_rw [hf_per, show -Real.pi - h + 2 * Real.pi = Real.pi - h by ring,
      show -Real.pi + 2 * Real.pi = Real.pi by ring] at hcomp
    rw [hcomp, intervalIntegral.integral_symm (Real.pi - h) Real.pi]; ring
  rw [hrew (-Real.pi) (-δ) hcot_neg
        (intervalIntegrable_hilbertKernel hβ0 u θ₂ le_rfl (by linarith) (by linarith)),
    hrew δ Real.pi hcot_pos
        (intervalIntegrable_hilbertKernel hβ0 u θ₂ (by linarith) le_rfl hδlt.le),
    ← intervalIntegral.integral_add_adjacent_intervals hI1 (hI2.trans hI3),
    ← intervalIntegral.integral_add_adjacent_intervals hI2 hI3,
    ← intervalIntegral.integral_add_adjacent_intervals hI4 (hI5.trans hI6),
    ← intervalIntegral.integral_add_adjacent_intervals hI5 hI6]
  linear_combination (u θ₁ - u θ₂) * hcot_odd + hcancel

private theorem privalov_bdry_bound {β : ℝ≥0} (hβ0 : 0 < β)
    (u : PeriodicHolderSpace (2 * Real.pi) β ℝ) (θ₁ h : ℝ)
    (hhpos : 0 < |h|) (hh_lt : |h| < Real.pi / 4) :
    let δ := 2 * |h|
    let f : ℝ → ℝ := fun s ↦ (u (θ₁ - s) - u θ₁) * Real.cot ((s + h) / 2)
    |(∫ s in (-δ)..(-δ - h), f s) + (∫ s in (δ - h)..δ, f s)| ≤
      2 * Real.pi * (3 : ℝ) ^ (β : ℝ) * (nnHolderNorm β (u : ℝ → ℝ) : ℝ) * |h| ^ (β : ℝ) := by
  intro δ f
  have hβpos : (0 : ℝ) < (β : ℝ) := hβ0
  set K : ℝ := (nnHolderNorm β (u : ℝ → ℝ) : ℝ); have hK0 : 0 ≤ K := NNReal.coe_nonneg _
  have hbdry (a b : ℝ) (hlen : |b - a| = |h|)
      (hs_le : ∀ s ∈ Set.uIcc a b, |s| ≤ 3 * |h|)
      (hsh : ∀ s ∈ Set.uIcc a b, |h| ≤ |s + h| ∧ |s + h| ≤ Real.pi) :
      |∫ s in a..b, f s| ≤ Real.pi * 3 ^ (β : ℝ) * K * |h| ^ (β : ℝ) := by
    have hint := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b) (f := f)
      (C := K * (3 * |h|) ^ (β : ℝ) * (Real.pi * |h|⁻¹)) fun s hs ↦ by
        have hsc := Set.uIoc_subset_uIcc hs
        have h1 : |u (θ₁ - s) - u θ₁| ≤ K * (3 * |h|) ^ (β : ℝ) := by
          have hd := u.holderWith.dist_le (θ₁ - s) θ₁
          rw [Real.dist_eq, Real.dist_eq, show θ₁ - s - θ₁ = -s by ring, abs_neg] at hd
          exact hd.trans (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (abs_nonneg s) (hs_le s hsc) hβpos.le) hK0)
        have h2 : |Real.cot ((s + h) / 2)| ≤ Real.pi * |h|⁻¹ :=
          (abs_cot_half_le (hsh s hsc).2).trans (mul_le_mul_of_nonneg_left
            ((inv_le_inv₀ (lt_of_lt_of_le hhpos (hsh s hsc).1) hhpos).mpr (hsh s hsc).1)
            Real.pi_pos.le)
        rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
    rw [Real.norm_eq_abs, hlen] at hint
    exact hint.trans_eq (by rw [Real.mul_rpow (by norm_num) (abs_nonneg h)]
                            field_simp [hhpos.ne'])
  have hB1 := hbdry (-δ) (-δ - h) (by rw [show -δ - h - -δ = -h by ring, abs_neg])
    (fun s hs ↦ abs_le.mpr (uIcc_bounds (-(3 * |h|)) (3 * |h|) hs (by linarith) (by linarith)
      (by linarith [le_abs_self h]) (by linarith [neg_abs_le h])))
    (fun s hs ↦ by
      have ⟨_, _⟩ := uIcc_bounds (-Real.pi) (-|h|) (mem_uIcc_add h hs)
        (by linarith [neg_abs_le h]) (by linarith [le_abs_self h]) (by linarith) (by linarith)
      rw [abs_of_neg (a := s + h) (by linarith)]; exact ⟨by linarith, by linarith⟩)
  have hB2 := hbdry (δ - h) δ (by rw [show δ - (δ - h) = h by ring])
    (fun s hs ↦ abs_le.mpr (uIcc_bounds (-(3 * |h|)) (3 * |h|) hs
      (by linarith [le_abs_self h]) (by linarith [neg_abs_le h]) (by linarith) (by linarith)))
    (fun s hs ↦ by
      have ⟨_, _⟩ := uIcc_bounds |h| Real.pi (mem_uIcc_add h hs)
        (by linarith) (by linarith) (by linarith [neg_abs_le h]) (by linarith [le_abs_self h])
      rw [abs_of_pos (a := s + h) (by linarith)]; exact ⟨by linarith, by linarith⟩)
  exact (abs_add_le _ _).trans (by linarith [hB1, hB2])

private theorem privalov_far_diff_bound {β : ℝ≥0} (hβ1 : β < 1)
    (u : PeriodicHolderSpace (2 * Real.pi) β ℝ) (θ₁ h : ℝ)
    (hhpos : 0 < |h|) (hh_lt : |h| < Real.pi / 4) :
    let δ := 2 * |h|
    let g₁ : ℝ → ℝ := fun t ↦ (u (θ₁ - t) - u θ₁) * Real.cot (t / 2)
    let f : ℝ → ℝ := fun s ↦ (u (θ₁ - s) - u θ₁) * Real.cot ((s + h) / 2)
    |(∫ s in (-Real.pi)..(-δ), (f s - g₁ s)) + (∫ s in δ..Real.pi, (f s - g₁ s))| ≤
      4 * Real.pi ^ 2 * (2 : ℝ) ^ (β : ℝ) / (1 - (β : ℝ)) *
        (nnHolderNorm β (u : ℝ → ℝ) : ℝ) * |h| ^ (β : ℝ) := by
  intro δ g₁ f
  have hδpos : 0 < δ := by positivity
  have hδlt : δ < Real.pi := by linarith [Real.pi_pos]
  set K : ℝ := (nnHolderNorm β (u : ℝ → ℝ) : ℝ)
  have hdiff_pt (s : ℝ) (hs1 : δ ≤ |s|) (hs2 : |s| ≤ Real.pi) :
      ‖f s - g₁ s‖ ≤ 4 * Real.pi ^ 2 * K * |h| * |s| ^ ((β : ℝ) - 2) := by
    have hspos : 0 < |s| := lt_of_lt_of_le hδpos hs1
    have h1 : |u (θ₁ - s) - u θ₁| ≤ K * |s| ^ (β : ℝ) := by
      simpa [Real.dist_eq, show θ₁ - s - θ₁ = -s by ring, abs_neg] using
        u.holderWith.dist_le (θ₁ - s) θ₁
    rw [show f s - g₁ s = (u (θ₁ - s) - u θ₁) * (Real.cot ((s + h) / 2) - Real.cot (s / 2)) by
      simp only [f, g₁]; ring, Real.norm_eq_abs, abs_mul]
    calc _ ≤ (K * |s| ^ (β : ℝ)) * (4 * Real.pi ^ 2 * |h| / s ^ 2) :=
          mul_le_mul h1 (abs_cot_half_add_sub_le hh_lt.le hs1 hs2) (abs_nonneg _) (by positivity)
      _ = 4 * Real.pi ^ 2 * K * |h| * (|s| ^ (β : ℝ) * |s| ^ (-2 : ℝ)) := by
          rw [Real.rpow_neg (abs_nonneg s), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
            Real.rpow_natCast, sq_abs]; ring
      _ = _ := by rw [← Real.rpow_add hspos, sub_eq_add_neg]
  have hint_rpow : IntervalIntegrable (fun s : ℝ ↦ s ^ ((β : ℝ) - 2)) volume δ Real.pi :=
    intervalIntegral.intervalIntegrable_rpow (Or.inr fun h0 ↦ by
      rw [Set.uIcc_of_le hδlt.le] at h0; linarith [h0.1])
  have hD_pos : |∫ s in δ..Real.pi, (f s - g₁ s)| ≤
      4 * Real.pi ^ 2 * K * |h| * (δ ^ ((β : ℝ) - 1) / (1 - (β : ℝ))) := by
    have h1 := intervalIntegral.norm_integral_le_of_norm_le hδlt.le (f := fun s ↦ f s - g₁ s)
      (g := fun s ↦ 4 * Real.pi ^ 2 * K * |h| * s ^ ((β : ℝ) - 2)) (by
        filter_upwards with s hs; have hsp : 0 < s := lt_trans hδpos hs.1
        simpa [abs_of_pos hsp] using hdiff_pt s (by rw [abs_of_pos hsp]; linarith [hs.1])
          (by rw [abs_of_pos hsp]; exact hs.2)) (hint_rpow.const_mul _)
    rw [Real.norm_eq_abs, intervalIntegral.integral_const_mul] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (integral_rpow_sub_two_le hβ1 hδpos hδlt.le)
      (by positivity))
  have hD_neg : |∫ s in (-Real.pi)..(-δ), (f s - g₁ s)| ≤
      4 * Real.pi ^ 2 * K * |h| * (δ ^ ((β : ℝ) - 1) / (1 - (β : ℝ))) := by
    have hint' : IntervalIntegrable (fun s : ℝ ↦ |s| ^ ((β : ℝ) - 2)) volume (-Real.pi) (-δ) := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
      exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mp
        ((IntervalIntegrable.iff_comp_neg).mp hint_rpow).symm).congr_fun
        (fun s hs ↦ by simp [abs_of_neg (lt_of_le_of_lt hs.2 (by linarith))]) measurableSet_Ioc
    have h1 := intervalIntegral.norm_integral_le_of_norm_le (by linarith)
      (f := fun s ↦ f s - g₁ s) (g := fun s ↦ 4 * Real.pi ^ 2 * K * |h| * |s| ^ ((β : ℝ) - 2))
      (by filter_upwards with s hs; have hsn : s < 0 := lt_of_le_of_lt hs.2 (by linarith)
          exact hdiff_pt s (by rw [abs_of_neg hsn]; linarith [hs.2])
            (by rw [abs_of_neg hsn]; linarith [hs.1])) (hint'.const_mul _)
    have hcomp : ∫ s in (-Real.pi)..(-δ), |s| ^ ((β : ℝ) - 2) =
        ∫ s in δ..Real.pi, s ^ ((β : ℝ) - 2) := by
      have hc := intervalIntegral.integral_comp_neg (fun s : ℝ ↦ |s| ^ ((β : ℝ) - 2))
        (a := -Real.pi) (b := -δ)
      simp only [abs_neg, neg_neg] at hc
      exact hc.trans (intervalIntegral.integral_congr fun s hs ↦ by
        rw [Set.uIcc_of_le hδlt.le] at hs; simp [abs_of_pos (lt_of_lt_of_le hδpos hs.1)])
    rw [Real.norm_eq_abs, intervalIntegral.integral_const_mul, hcomp] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (integral_rpow_sub_two_le hβ1 hδpos hδlt.le)
      (by positivity))
  have hδp' : |h| * δ ^ ((β : ℝ) - 1) = (2 : ℝ) ^ (β : ℝ) / 2 * |h| ^ (β : ℝ) := by
    rw [show δ ^ ((β : ℝ) - 1) = (2 : ℝ) ^ ((β : ℝ) - 1) * |h| ^ ((β : ℝ) - 1) from
        Real.mul_rpow (by norm_num) (abs_nonneg h),
      Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_one,
      Real.rpow_sub hhpos, Real.rpow_one]; field_simp [hhpos.ne']
  exact (abs_add_le _ _).trans ((add_le_add hD_neg hD_pos).trans_eq (by
    calc _ = 8 * Real.pi ^ 2 * K * (|h| * δ ^ ((β : ℝ) - 1)) / (1 - (β : ℝ)) := by ring
      _ = _ := by rw [hδp']; ring))

private theorem privalov_bound {β : ℝ≥0} (hβ0 : 0 < β) (hβ1 : β < 1)
    (u : PeriodicHolderSpace (2 * Real.pi) β ℝ) (θ₁ θ₂ : ℝ) :
    |periodicHilbertFun u θ₂ - periodicHilbertFun u θ₁| ≤
      privalovConst β * (nnHolderNorm β (u : ℝ → ℝ) : ℝ) * |θ₂ - θ₁| ^ (β : ℝ) := by
  have hβpos : (0 : ℝ) < (β : ℝ) := hβ0
  have hβlt : (β : ℝ) < 1 := by exact_mod_cast hβ1
  have h1β : 0 < 1 - (β : ℝ) := sub_pos.mpr hβlt
  set K : ℝ := (nnHolderNorm β (u : ℝ → ℝ) : ℝ); have hK0 : 0 ≤ K := NNReal.coe_nonneg _
  set h : ℝ := θ₂ - θ₁
  by_cases hh_big : Real.pi / 4 ≤ |h|
  · have hpi_pow : Real.pi ^ (β : ℝ) ≤ 4 * |h| ^ (β : ℝ) := by
      have h4 : (4 : ℝ) ^ (β : ℝ) ≤ 4 := by
        simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 4) hβlt.le
      rw [show Real.pi = 4 * (Real.pi / 4) by ring, Real.mul_rpow (by norm_num) (by positivity)]
      exact mul_le_mul h4 (Real.rpow_le_rpow (by positivity) hh_big hβpos.le)
        (Real.rpow_nonneg (by positivity) _) (by norm_num)
    have hC : 8 / (β : ℝ) ≤ privalovConst β := by
      unfold privalovConst; linarith [div_pos (mul_pos (by norm_num : (0 : ℝ) < 4) Real.pi_pos) h1β]
    calc |periodicHilbertFun u θ₂ - periodicHilbertFun u θ₁|
        ≤ 2 * (Real.pi ^ (β : ℝ) / (β : ℝ) * K) := (abs_sub _ _).trans
          (by linarith [abs_periodicHilbertFun_le hβ0 u θ₂, abs_periodicHilbertFun_le hβ0 u θ₁])
      _ = 2 / (β : ℝ) * K * Real.pi ^ (β : ℝ) := by ring
      _ ≤ 2 / (β : ℝ) * K * (4 * |h| ^ (β : ℝ)) := mul_le_mul_of_nonneg_left hpi_pow (by positivity)
      _ ≤ privalovConst β * K * |h| ^ (β : ℝ) := by
          rw [show 2 / (β : ℝ) * K * (4 * |h| ^ (β : ℝ)) = 8 / (β : ℝ) * K * |h| ^ (β : ℝ) by ring]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC hK0)
            (Real.rpow_nonneg (abs_nonneg h) _)
  · push Not at hh_big
    by_cases hh0 : h = 0
    · have : θ₂ = θ₁ := by linarith
      subst this; rw [sub_self, abs_zero]; have := privalovConst_nonneg hβ0 hβ1; positivity
    · have hhpos : 0 < |h| := abs_pos.mpr hh0
      set δ : ℝ := 2 * |h|; have hδpos : 0 < δ := by positivity
      have hδlt : δ < Real.pi := by linarith [Real.pi_pos]
      let g₁ (t : ℝ) : ℝ := (u (θ₁ - t) - u θ₁) * Real.cot (t / 2)
      let g₂ (t : ℝ) : ℝ := (u (θ₂ - t) - u θ₂) * Real.cot (t / 2)
      let f (s : ℝ) : ℝ := (u (θ₁ - s) - u θ₁) * Real.cot ((s + h) / 2)
      have hsplit (θ : ℝ) :
          ∫ t in (-Real.pi)..Real.pi, (u (θ - t) - u θ) * Real.cot (t / 2) =
            (∫ t in (-δ)..δ, (u (θ - t) - u θ) * Real.cot (t / 2)) +
              ((∫ t in (-Real.pi)..(-δ), (u (θ - t) - u θ) * Real.cot (t / 2)) +
                (∫ t in δ..Real.pi, (u (θ - t) - u θ) * Real.cot (t / 2))) := by
        have i1 := intervalIntegrable_hilbertKernel hβ0 u θ (a := -Real.pi) (b := -δ)
          le_rfl (by linarith) (by linarith)
        have i2 := intervalIntegrable_hilbertKernel hβ0 u θ (a := -δ) (b := δ)
          (by linarith) (by linarith) (by linarith)
        have i3 := intervalIntegrable_hilbertKernel hβ0 u θ (a := δ) (b := Real.pi)
          (by linarith) le_rfl (by linarith)
        rw [← intervalIntegral.integral_add_adjacent_intervals i1 (i2.trans i3),
          ← intervalIntegral.integral_add_adjacent_intervals i2 i3]; ring
      have hI2 : IntervalIntegrable f volume (-Real.pi) (-δ) :=
        privalov_shifted_integrable u θ₁ h (-Real.pi) (-δ) fun s hs ↦ by
          have ⟨_, _⟩ := uIcc_bounds (-(3 * Real.pi / 2)) (-|h|) (mem_uIcc_add h hs)
            (by linarith [neg_abs_le h]) (by linarith [le_abs_self h])
            (by linarith [neg_abs_le h]) (by linarith [le_abs_self h])
          rw [abs_of_neg (by linarith)]; exact ⟨by linarith, by linarith [Real.pi_pos]⟩
      have hI5 : IntervalIntegrable f volume δ Real.pi :=
        privalov_shifted_integrable u θ₁ h δ Real.pi fun s hs ↦ by
          have ⟨_, _⟩ := uIcc_bounds |h| (3 * Real.pi / 2) (mem_uIcc_add h hs)
            (by linarith [neg_abs_le h]) (by linarith [le_abs_self h])
            (by linarith [neg_abs_le h]) (by linarith [le_abs_self h])
          rw [abs_of_pos (by linarith)]; exact ⟨by linarith, by linarith [Real.pi_pos]⟩
      have hdiff_eq : periodicHilbertFun u θ₂ - periodicHilbertFun u θ₁ =
          (2 * Real.pi)⁻¹ * (((∫ t in (-δ)..δ, g₂ t) - (∫ t in (-δ)..δ, g₁ t)) +
            ((∫ s in (-Real.pi)..(-δ), (f s - g₁ s)) + (∫ s in δ..Real.pi, (f s - g₁ s))) +
            ((∫ s in (-δ)..(-δ - h), f s) + (∫ s in (δ - h)..δ, f s))) := by
        unfold periodicHilbertFun; rw [hsplit θ₂, hsplit θ₁]
        change (2 * Real.pi)⁻¹ * ((∫ t in (-δ)..δ, g₂ t) + ((∫ t in (-Real.pi)..(-δ), g₂ t) +
            (∫ t in δ..Real.pi, g₂ t))) - (2 * Real.pi)⁻¹ * ((∫ t in (-δ)..δ, g₁ t) +
            ((∫ t in (-Real.pi)..(-δ), g₁ t) + (∫ t in δ..Real.pi, g₁ t))) = _
        rw [privalov_far_decomp hβ0 u hhpos hh_big,
          intervalIntegral.integral_sub hI2
            (intervalIntegrable_hilbertKernel hβ0 u θ₁ le_rfl (by linarith) (by linarith)),
          intervalIntegral.integral_sub hI5
            (intervalIntegrable_hilbertKernel hβ0 u θ₁ (by linarith) le_rfl hδlt.le)]; ring
      have h2β : (2 : ℝ) ^ (β : ℝ) ≤ 2 := by
        simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hβlt.le
      have h3β : (3 : ℝ) ^ (β : ℝ) ≤ 3 := by
        simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3) hβlt.le
      have hδp : δ ^ (β : ℝ) = (2 : ℝ) ^ (β : ℝ) * |h| ^ (β : ℝ) :=
        Real.mul_rpow (by norm_num) (abs_nonneg h)
      have hN1 := abs_integral_hilbertKernel_le hβ0 u θ₁ hδpos.le hδlt.le
      have hN2 := abs_integral_hilbertKernel_le hβ0 u θ₂ hδpos.le hδlt.le
      rw [hδp] at hN1 hN2
      have t1 : |(∫ t in (-δ)..δ, g₂ t) - (∫ t in (-δ)..δ, g₁ t)| ≤
          4 * Real.pi / (β : ℝ) * (2 : ℝ) ^ (β : ℝ) * K * |h| ^ (β : ℝ) :=
        (abs_sub _ _).trans ((add_le_add hN2 hN1).trans_eq (by ring))
      have t2 := privalov_far_diff_bound hβ1 u θ₁ h hhpos hh_big
      have t3 := privalov_bdry_bound hβ0 u θ₁ h hhpos hh_big
      have hsum_le : |((∫ t in (-δ)..δ, g₂ t) - (∫ t in (-δ)..δ, g₁ t)) +
            ((∫ s in (-Real.pi)..(-δ), (f s - g₁ s)) + (∫ s in δ..Real.pi, (f s - g₁ s))) +
            ((∫ s in (-δ)..(-δ - h), f s) + (∫ s in (δ - h)..δ, f s))| ≤
          (4 * Real.pi / (β : ℝ) * (2 : ℝ) ^ (β : ℝ) + 2 * Real.pi * (3 : ℝ) ^ (β : ℝ) +
            4 * Real.pi ^ 2 * (2 : ℝ) ^ (β : ℝ) / (1 - (β : ℝ))) * K * |h| ^ (β : ℝ) := by
        linarith [abs_add_le ((∫ t in (-δ)..δ, g₂ t) - (∫ t in (-δ)..δ, g₁ t) +
            ((∫ s in (-Real.pi)..(-δ), (f s - g₁ s)) + (∫ s in δ..Real.pi, (f s - g₁ s))))
          ((∫ s in (-δ)..(-δ - h), f s) + (∫ s in (δ - h)..δ, f s)),
          abs_add_le ((∫ t in (-δ)..δ, g₂ t) - (∫ t in (-δ)..δ, g₁ t))
            ((∫ s in (-Real.pi)..(-δ), (f s - g₁ s)) + (∫ s in δ..Real.pi, (f s - g₁ s)))]
      rw [hdiff_eq, abs_mul, abs_of_pos (inv_pos.mpr Real.two_pi_pos)]
      calc (2 * Real.pi)⁻¹ * _
          ≤ (2 * Real.pi)⁻¹ * ((4 * Real.pi / (β : ℝ) * (2 : ℝ) ^ (β : ℝ) +
              2 * Real.pi * (3 : ℝ) ^ (β : ℝ) +
              4 * Real.pi ^ 2 * (2 : ℝ) ^ (β : ℝ) / (1 - (β : ℝ))) * K * |h| ^ (β : ℝ)) :=
            mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ = (2 * (2 : ℝ) ^ (β : ℝ) / (β : ℝ) + (3 : ℝ) ^ (β : ℝ) +
              2 * Real.pi * (2 : ℝ) ^ (β : ℝ) / (1 - (β : ℝ))) * K * |h| ^ (β : ℝ) := by
            field_simp [Real.pi_pos.ne']; ring
        _ ≤ privalovConst β * K * |h| ^ (β : ℝ) := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hK0)
              (Real.rpow_nonneg (abs_nonneg h) _)
            unfold privalovConst
            linarith [div_le_div_of_nonneg_right
                (by linarith : 2 * (2 : ℝ) ^ (β : ℝ) ≤ 8) hβpos.le,
              div_le_div_of_nonneg_right
                (by nlinarith [Real.pi_pos] :
                  2 * Real.pi * (2 : ℝ) ^ (β : ℝ) ≤ 4 * Real.pi) h1β.le]

private theorem holderWith_periodicHilbertFun {β : ℝ≥0} (hβ0 : 0 < β) (hβ1 : β < 1)
    (u : PeriodicHolderSpace (2 * Real.pi) β ℝ) :
    HolderWith (⟨privalovConst β * (nnHolderNorm β (u : ℝ → ℝ) : ℝ),
      mul_nonneg (privalovConst_nonneg hβ0 hβ1) (NNReal.coe_nonneg _)⟩ : ℝ≥0) β
      (periodicHilbertFun u) :=
  holderOnWith_univ.mp (HolderOnWith.of_dist_le fun x _ y _ ↦ by
    rw [Real.dist_eq, Real.dist_eq]
    exact privalov_bound hβ0 hβ1 u y x)

private def periodicHilbertHolder {β : ℝ≥0} (hβ0 : 0 < β) (hβ1 : β < 1)
    (u : PeriodicHolderSpace (2 * Real.pi) β ℝ) : PeriodicHolderSpace (2 * Real.pi) β ℝ :=
  let hH := holderWith_periodicHilbertFun hβ0 hβ1 u
  ofBoundedContinuousFunction
    (BoundedContinuousFunction.ofNormedAddCommGroup (periodicHilbertFun u) (hH.continuous hβ0)
      (Real.pi ^ (β : ℝ) / (β : ℝ) * (nnHolderNorm β (u : ℝ → ℝ) : ℝ)) fun θ ↦ by
        simpa [Real.norm_eq_abs] using abs_periodicHilbertFun_le hβ0 u θ)
    (by change MemHolder β (periodicHilbertFun u); exact hH.memHolder)
    (periodic_periodicHilbertFun u)

/-- **Privalov's theorem (periodic Hilbert transform CLM)**: for `0 < β < 1`, the conjugate function
operator is a bounded linear operator `C_{2π}^{0,β}(ℝ, ℝ) →L[ℝ] C_{2π}^{0,β}(ℝ, ℝ)`. -/
def periodicHilbertL {β : ℝ≥0} (hβ0 : 0 < β) (hβ1 : β < 1) :
    PeriodicHolderSpace (2 * Real.pi) β ℝ →L[ℝ] PeriodicHolderSpace (2 * Real.pi) β ℝ :=
  LinearMap.mkContinuous
    { toFun := periodicHilbertHolder hβ0 hβ1
      map_add' := fun u v ↦ ext fun θ ↦ by
        have hap (w : PeriodicHolderSpace (2 * Real.pi) β ℝ) :
            periodicHilbertHolder hβ0 hβ1 w θ = periodicHilbertFun w θ :=
          ofBoundedContinuousFunction_apply _ _ _ θ
        simp only [add_apply, hap, periodicHilbertFun]
        simp_rw [show ∀ t, (u (θ - t) + v (θ - t) - (u θ + v θ)) * Real.cot (t / 2) =
            (u (θ - t) - u θ) * Real.cot (t / 2) + (v (θ - t) - v θ) * Real.cot (t / 2) from
          fun t ↦ by ring]
        rw [intervalIntegral.integral_add
          (intervalIntegrable_hilbertKernel hβ0 u θ le_rfl le_rfl (by linarith [Real.pi_pos]))
          (intervalIntegrable_hilbertKernel hβ0 v θ le_rfl le_rfl (by linarith [Real.pi_pos])),
          mul_add]
      map_smul' := fun c u ↦ ext fun θ ↦ by
        have hap (w : PeriodicHolderSpace (2 * Real.pi) β ℝ) :
            periodicHilbertHolder hβ0 hβ1 w θ = periodicHilbertFun w θ :=
          ofBoundedContinuousFunction_apply _ _ _ θ
        simp only [smul_apply, smul_eq_mul, RingHom.id_apply, hap, periodicHilbertFun]
        simp_rw [show ∀ t, (c * u (θ - t) - c * u θ) * Real.cot (t / 2) =
            c * ((u (θ - t) - u θ) * Real.cot (t / 2)) from fun t ↦ by ring,
          intervalIntegral.integral_const_mul]; ring }
    (Real.pi ^ (β : ℝ) / (β : ℝ) + privalovConst β) fun u ↦ by
      have hcoe : (periodicHilbertHolder hβ0 hβ1 u : ℝ → ℝ) = periodicHilbertFun u :=
        funext fun θ ↦ ofBoundedContinuousFunction_apply _ _ _ θ
      have hle := norm_le_of_norm_le_of_holderWith (u := periodicHilbertHolder hβ0 hβ1 u)
        (M := Real.pi ^ (β : ℝ) / (β : ℝ) * (nnHolderNorm β (u : ℝ → ℝ) : ℝ))
        (by have : (0 : ℝ) < β := hβ0; positivity)
        (fun θ ↦ by rw [hcoe, Real.norm_eq_abs]; exact abs_periodicHilbertFun_le hβ0 u θ)
        (hcoe.symm ▸ holderWith_periodicHilbertFun hβ0 hβ1 u)
      have hC0 : 0 ≤ Real.pi ^ (β : ℝ) / (β : ℝ) + privalovConst β :=
        add_nonneg (by have : (0 : ℝ) < β := hβ0; positivity) (privalovConst_nonneg hβ0 hβ1)
      refine hle.trans ?_
      change Real.pi ^ (β : ℝ) / (β : ℝ) * (nnHolderNorm β (u : ℝ → ℝ) : ℝ) +
          privalovConst β * (nnHolderNorm β (u : ℝ → ℝ) : ℝ) ≤ _
      rw [← add_mul]; exact mul_le_mul_of_nonneg_left u.nnHolderNorm_le hC0

@[simp, grind =] theorem periodicHilbertL_apply {β : ℝ≥0} (hβ0 : 0 < β) (hβ1 : β < 1)
    (u : PeriodicHolderSpace (2 * Real.pi) β ℝ) (θ : ℝ) :
    periodicHilbertL hβ0 hβ1 u θ = periodicHilbertFun u θ :=
  ofBoundedContinuousFunction_apply _ _ _ θ

/-- `periodicHilbertL` annihilates constant functions. -/
@[simp] theorem periodicHilbertL_const {β : ℝ≥0} (hβ0 : 0 < β) (hβ1 : β < 1) (c : ℝ) :
    periodicHilbertL hβ0 hβ1 (const c) = 0 := by ext θ; simp [periodicHilbertFun]

/-- `periodicHilbertL` annihilates `constL c`. -/
theorem periodicHilbertL_constL {β : ℝ≥0} (hβ0 : 0 < β) (hβ1 : β < 1) (c : ℝ) :
    periodicHilbertL hβ0 hβ1 (constL c) = 0 := by
  simpa only [constL_apply] using periodicHilbertL_const hβ0 hβ1 c

/-- Translation (phase-shift) equivariance of `periodicHilbertL`. -/
@[simp] theorem periodicHilbertL_phaseShiftL {β : ℝ≥0} (hβ0 : 0 < β) (hβ1 : β < 1) (φ : ℝ)
    (u : PeriodicHolderSpace (2 * Real.pi) β ℝ) :
    periodicHilbertL hβ0 hβ1 (phaseShiftL φ u) = phaseShiftL φ (periodicHilbertL hβ0 hβ1 u) := by
  ext θ; simp only [periodicHilbertL_apply, phaseShiftL_apply, periodicHilbertFun]; congr 1
  exact intervalIntegral.integral_congr fun t _ ↦ by rw [show θ - t - φ = θ - φ - t by ring]

/-- `periodicHilbertL` preserves any finer period `P : ℝ` (for instance `P = 2π / K`). -/
theorem periodic_periodicHilbertL_of_periodic {β : ℝ≥0} (hβ0 : 0 < β) (hβ1 : β < 1)
    {u : PeriodicHolderSpace (2 * Real.pi) β ℝ} {P : ℝ} (hu : Function.Periodic u P) :
    Function.Periodic (periodicHilbertL hβ0 hβ1 u) P := fun θ ↦ by
  have hshift : phaseShiftL (-P) u = u := ext fun t ↦ by
    simp only [phaseShiftL_apply, sub_neg_eq_add]; exact hu t
  have h := DFunLike.congr_fun (periodicHilbertL_phaseShiftL hβ0 hβ1 (-P) u) θ
  simpa [hshift, phaseShiftL_apply, sub_neg_eq_add] using h.symm

/-- Anti-equivariance of `periodicHilbertFun` under reflection `t ↦ -t`. -/
theorem periodicHilbertFun_comp_neg {β : ℝ≥0}
    {u v : PeriodicHolderSpace (2 * Real.pi) β ℝ} (hvu : ∀ t : ℝ, v t = u (-t)) (θ : ℝ) :
    periodicHilbertFun v θ = -periodicHilbertFun u (-θ) := by
  simp only [periodicHilbertFun]; rw [← mul_neg]; congr 1
  have hcomp := intervalIntegral.integral_comp_neg
    (fun t : ℝ ↦ (u (-θ - t) - u (-θ)) * Real.cot (t / 2)) (a := -Real.pi) (b := Real.pi)
  simp only [neg_neg] at hcomp; rw [← hcomp, ← intervalIntegral.integral_neg]
  exact intervalIntegral.integral_congr fun t _ ↦ by
    rw [hvu (θ - t), hvu θ, cot_half_neg, show -(θ - t) = -θ - -t by ring]; ring

/-- Anti-equivariance of `periodicHilbertL` under reflection `t ↦ -t`. -/
theorem periodicHilbertL_eq_neg_comp_neg {β : ℝ≥0} (hβ0 : 0 < β) (hβ1 : β < 1)
    {u v : PeriodicHolderSpace (2 * Real.pi) β ℝ} (hvu : ∀ t : ℝ, v t = u (-t)) (θ : ℝ) :
    periodicHilbertL hβ0 hβ1 v θ = -(periodicHilbertL hβ0 hβ1 u (-θ)) := by
  simpa only [periodicHilbertL_apply] using periodicHilbertFun_comp_neg hvu θ

/-- `periodicHilbertL` maps even functions to odd functions. -/
theorem periodicHilbertL_odd_of_even {β : ℝ≥0} (hβ0 : 0 < β) (hβ1 : β < 1)
    {u : PeriodicHolderSpace (2 * Real.pi) β ℝ} (hu : Function.Even (u : ℝ → ℝ)) :
    Function.Odd (periodicHilbertL hβ0 hβ1 u : ℝ → ℝ) := fun θ ↦ by
  have h := periodicHilbertL_eq_neg_comp_neg hβ0 hβ1 (u := u) (v := u) (fun t ↦ (hu t).symm) (-θ)
  simpa only [neg_neg] using h

/-- `periodicHilbertL` maps odd functions to even functions. -/
theorem periodicHilbertL_even_of_odd {β : ℝ≥0} (hβ0 : 0 < β) (hβ1 : β < 1)
    {u : PeriodicHolderSpace (2 * Real.pi) β ℝ} (hu : Function.Odd (u : ℝ → ℝ)) :
    Function.Even (periodicHilbertL hβ0 hβ1 u : ℝ → ℝ) := fun θ ↦ by
  have h := periodicHilbertL_eq_neg_comp_neg hβ0 hβ1 (u := u) (v := -u)
    (fun t ↦ by rw [neg_apply, hu t]) (-θ)
  simp only [map_neg, neg_apply, neg_neg] at h
  linarith

/-! ### 3. Action on Trigonometric Modes, Fourier Multipliers, and Inversion -/
private theorem intervalIntegrable_cos_sub_one_cot (n : ℕ) :
    IntervalIntegrable (fun t : ℝ ↦ (Real.cos ((n : ℝ) * t) - 1) * Real.cot (t / 2))
      volume (-Real.pi) Real.pi := by
  simpa [cosMode_apply, mul_neg, Real.cos_neg, Real.cos_zero] using
    intervalIntegrable_hilbertKernel (by norm_num : (0 : ℝ≥0) < 1 / 2)
      (cosMode (by norm_num : (1 / 2 : ℝ≥0) ≤ 1) n) 0 le_rfl le_rfl (by linarith [Real.pi_pos])

private theorem intervalIntegrable_sin_cot (n : ℕ) :
    IntervalIntegrable (fun t : ℝ ↦ Real.sin ((n : ℝ) * t) * Real.cot (t / 2))
      volume (-Real.pi) Real.pi := by
  have h := (intervalIntegrable_hilbertKernel (by norm_num : (0 : ℝ≥0) < 1 / 2)
    (sinMode (by norm_num : (1 / 2 : ℝ≥0) ≤ 1) n) 0 le_rfl le_rfl (by linarith [Real.pi_pos])).neg
  rwa [show (-fun t : ℝ ↦ (sinMode (by norm_num : (1 / 2 : ℝ≥0) ≤ 1) n (0 - t) -
      sinMode (by norm_num : (1 / 2 : ℝ≥0) ≤ 1) n 0) * Real.cot (t / 2)) =
      fun t : ℝ ↦ Real.sin ((n : ℝ) * t) * Real.cot (t / 2) from funext fun t ↦ by
    simp [Pi.neg_apply, sinMode_apply, mul_neg, Real.sin_neg, Real.sin_zero]] at h

private theorem integral_cos_nat_neg_pi_pi {m : ℕ} (hm : 1 ≤ m) :
    ∫ t in (-Real.pi)..Real.pi, Real.cos ((m : ℝ) * t) = 0 := by
  rw [intervalIntegral.integral_comp_mul_left Real.cos (Nat.cast_ne_zero.mpr (by omega)),
    integral_cos]; simp [mul_neg, Real.sin_neg, Real.sin_nat_mul_pi]

private theorem integral_sin_mul_cot_half {n : ℕ} (hn : 1 ≤ n) :
    ∫ t in (-Real.pi)..Real.pi, Real.sin ((n : ℝ) * t) * Real.cot (t / 2) = 2 * Real.pi := by
  have hne : ∀ᵐ t ∂volume.restrict (Set.uIoc (-Real.pi) Real.pi), t ≠ 0 := by
    rw [ae_iff]; simp only [not_not]; exact measure_mono_null (fun _ hx ↦ hx) (by simp)
  induction n, hn using Nat.le_induction with
  | base =>
    have hcongr : (fun t : ℝ ↦ Real.sin ((1 : ℕ) * t) * Real.cot (t / 2)) =ᵐ[volume.restrict
        (Set.uIoc (-Real.pi) Real.pi)] fun t : ℝ ↦ 1 + Real.cos t := by
      filter_upwards [hne, ae_restrict_mem measurableSet_uIoc] with t ht0 ht
      rw [Set.uIoc_of_le (by linarith [Real.pi_pos])] at ht
      have hsin : Real.sin (t / 2) ≠ 0 := abs_pos.mp (lt_of_lt_of_le
        (div_pos (abs_pos.mpr ht0) Real.pi_pos)
        (abs_sin_half_ge (abs_le.mpr ⟨by linarith [ht.1], ht.2⟩)))
      have hs : Real.sin t = 2 * Real.sin (t / 2) * Real.cos (t / 2) := by
        simpa [mul_div_cancel₀ t (two_ne_zero : (2 : ℝ) ≠ 0)] using Real.sin_two_mul (t / 2)
      have hc : Real.cos t = 2 * Real.cos (t / 2) ^ 2 - 1 := by
        simpa [mul_div_cancel₀ t (two_ne_zero : (2 : ℝ) ≠ 0)] using Real.cos_two_mul (t / 2)
      rw [Nat.cast_one, one_mul, Real.cot_eq_cos_div_sin, hs, hc]; field_simp [hsin]; ring
    rw [intervalIntegral.integral_congr_ae_restrict hcongr,
      intervalIntegral.integral_add intervalIntegrable_const
        (Real.continuous_cos.intervalIntegrable _ _),
      intervalIntegral.integral_const, smul_eq_mul, mul_one, integral_cos]; simp; ring
  | succ k hk ih =>
    have hdiff : (fun t : ℝ ↦ (Real.sin (((k + 1 : ℕ) : ℝ) * t) - Real.sin ((k : ℝ) * t)) *
        Real.cot (t / 2)) =ᵐ[volume.restrict (Set.uIoc (-Real.pi) Real.pi)]
        fun t : ℝ ↦ Real.cos (((k + 1 : ℕ) : ℝ) * t) + Real.cos ((k : ℝ) * t) := by
      filter_upwards [hne, ae_restrict_mem measurableSet_uIoc] with t ht0 ht
      rw [Set.uIoc_of_le (by linarith [Real.pi_pos])] at ht
      have hsin : Real.sin (t / 2) ≠ 0 := abs_pos.mp (lt_of_lt_of_le
        (div_pos (abs_pos.mpr ht0) Real.pi_pos)
        (abs_sin_half_ge (abs_le.mpr ⟨by linarith [ht.1], ht.2⟩)))
      set a : ℝ := ((k : ℝ) + 1 / 2) * t
      rw [show ((k + 1 : ℕ) : ℝ) * t = a + t / 2 by push_cast; simp only [a]; ring,
        show (k : ℝ) * t = a - t / 2 by simp only [a]; ring,
        Real.sin_add, Real.sin_sub, Real.cos_add, Real.cos_sub, Real.cot_eq_cos_div_sin]
      field_simp [hsin]; ring
    have hc1 : Continuous (fun t : ℝ ↦ Real.cos (((k + 1 : ℕ) : ℝ) * t)) := by fun_prop
    have hc2 : Continuous (fun t : ℝ ↦ Real.cos ((k : ℝ) * t)) := by fun_prop
    have h0 : ∫ t in (-Real.pi)..Real.pi,
        (Real.sin (((k + 1 : ℕ) : ℝ) * t) - Real.sin ((k : ℝ) * t)) * Real.cot (t / 2) = 0 := by
      rw [intervalIntegral.integral_congr_ae_restrict hdiff,
        intervalIntegral.integral_add (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
        integral_cos_nat_neg_pi_pi (by omega), integral_cos_nat_neg_pi_pi hk, add_zero]
    have hsub : (∫ t in (-Real.pi)..Real.pi,
        Real.sin (((k + 1 : ℕ) : ℝ) * t) * Real.cot (t / 2)) -
        (∫ t in (-Real.pi)..Real.pi, Real.sin ((k : ℝ) * t) * Real.cot (t / 2)) = 0 := by
      rw [← intervalIntegral.integral_sub (intervalIntegrable_sin_cot (k + 1))
        (intervalIntegrable_sin_cot k)]; simpa [sub_mul] using h0
    linarith

private theorem integral_cos_sub_one_mul_cot_half (n : ℕ) :
    ∫ t in (-Real.pi)..Real.pi, (Real.cos ((n : ℝ) * t) - 1) * Real.cot (t / 2) = 0 := by
  have hcomp := intervalIntegral.integral_comp_neg
    (fun t : ℝ ↦ (Real.cos ((n : ℝ) * t) - 1) * Real.cot (t / 2)) (a := -Real.pi) (b := Real.pi)
  simp only [neg_neg, mul_neg, Real.cos_neg, cot_half_neg, intervalIntegral.integral_neg] at hcomp
  linarith

private theorem integral_trig_hilbert_comb (A B : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    (2 * Real.pi)⁻¹ * ∫ t in (-Real.pi)..Real.pi,
      (A * ((Real.cos ((n : ℝ) * t) - 1) * Real.cot (t / 2)) +
        B * (Real.sin ((n : ℝ) * t) * Real.cot (t / 2))) = B := by
  rw [intervalIntegral.integral_add ((intervalIntegrable_cos_sub_one_cot n).const_mul _)
      ((intervalIntegrable_sin_cot n).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_cos_sub_one_mul_cot_half n, integral_sin_mul_cot_half hn]
  field_simp [Real.pi_pos.ne']; ring

/-- Action on cosine modes: `periodicHilbertL (cosModeL _ n a) = sinModeL _ n a` for `n ≥ 1`. -/
theorem periodicHilbertL_cosModeL {β : ℝ≥0} (hβ0 : 0 < β) (hβ1 : β < 1) {n : ℕ} (hn : 1 ≤ n)
    (a : ℝ) : periodicHilbertL hβ0 hβ1 (cosModeL hβ1.le n a) = sinModeL hβ1.le n a := by
  ext θ
  simp only [periodicHilbertL_apply, cosModeL_apply, sinModeL_apply, smul_eq_mul,
    periodicHilbertFun]
  rw [show (∫ t in (-Real.pi)..Real.pi,
      (Real.cos ((n : ℝ) * (θ - t)) * a - Real.cos ((n : ℝ) * θ) * a) * Real.cot (t / 2)) =
      ∫ t in (-Real.pi)..Real.pi,
        ((Real.cos ((n : ℝ) * θ) * a) * ((Real.cos ((n : ℝ) * t) - 1) * Real.cot (t / 2)) +
          (Real.sin ((n : ℝ) * θ) * a) * (Real.sin ((n : ℝ) * t) * Real.cot (t / 2))) from
    intervalIntegral.integral_congr fun t _ ↦ by rw [mul_sub, Real.cos_sub]; ring]
  exact integral_trig_hilbert_comb _ _ hn

/-- Action on sine modes: `periodicHilbertL (sinModeL _ n a) = -(cosModeL _ n a)` for `n ≥ 1`. -/
theorem periodicHilbertL_sinModeL {β : ℝ≥0} (hβ0 : 0 < β) (hβ1 : β < 1) {n : ℕ} (hn : 1 ≤ n)
    (a : ℝ) : periodicHilbertL hβ0 hβ1 (sinModeL hβ1.le n a) = -(cosModeL hβ1.le n a) := by
  ext θ
  simp only [periodicHilbertL_apply, sinModeL_apply, neg_apply, cosModeL_apply, smul_eq_mul,
    periodicHilbertFun]
  rw [show (∫ t in (-Real.pi)..Real.pi,
      (Real.sin ((n : ℝ) * (θ - t)) * a - Real.sin ((n : ℝ) * θ) * a) * Real.cot (t / 2)) =
      ∫ t in (-Real.pi)..Real.pi,
        ((Real.sin ((n : ℝ) * θ) * a) * ((Real.cos ((n : ℝ) * t) - 1) * Real.cot (t / 2)) +
          (-(Real.cos ((n : ℝ) * θ) * a)) * (Real.sin ((n : ℝ) * t) * Real.cot (t / 2))) from
    intervalIntegral.integral_congr fun t _ ↦ by rw [mul_sub, Real.sin_sub]; ring]
  exact integral_trig_hilbert_comb _ _ hn

private theorem fubini_hilbert_weight {β : ℝ≥0} (hβ0 : 0 < β)
    (u : PeriodicHolderSpace (2 * Real.pi) β ℝ) (φ : ℝ → ℝ) (hφc : Continuous φ)
    (hφb : ∀ θ, |φ θ| ≤ 1) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), periodicHilbertFun u θ * φ θ =
      (2 * Real.pi)⁻¹ * ∫ t in (-Real.pi)..Real.pi,
        Real.cot (t / 2) * ∫ θ in (0 : ℝ)..(2 * Real.pi), (u (θ - t) - u θ) * φ θ := by
  have hle1 : (0 : ℝ) ≤ 2 * Real.pi := Real.two_pi_pos.le
  have hle2 : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  let F : ℝ → ℝ → ℝ := fun θ t ↦ (u (θ - t) - u θ) * Real.cot (t / 2) * φ θ
  have hF_int : Integrable (Function.uncurry F)
      ((volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))).prod
        (volume.restrict (Set.Ioc (-Real.pi) Real.pi))) := by
    have hmeas : AEStronglyMeasurable (Function.uncurry F)
        ((volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))).prod
          (volume.restrict (Set.Ioc (-Real.pi) Real.pi))) :=
      (((((u.continuous.comp (continuous_fst.sub continuous_snd)).sub
          (u.continuous.comp continuous_fst)).measurable).mul
        (measurable_cot_half.comp measurable_snd)).mul
        (hφc.measurable.comp measurable_fst)).aestronglyMeasurable
    have hdom2 := ((intervalIntegrable_iff_integrableOn_Ioc_of_le hle2).mp
      (intervalIntegrable_abs_rpow_sub_one hβ0 (-Real.pi) Real.pi)).const_mul
      (Real.pi * (nnHolderNorm β (u : ℝ → ℝ) : ℝ))
    refine ((integrableOn_const (C := (1 : ℝ)) (measure_Ioc_lt_top.ne)).mul_prod hdom2).mono'
      hmeas ?_
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with p hp
    simp only [Function.uncurry, F, one_mul]; rw [norm_mul, Real.norm_eq_abs (φ p.1)]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hφb p.1)).trans
      (hilbertKernel_norm_le u p.1 (abs_le.mpr ⟨by linarith [hp.2.1], hp.2.2⟩))
  have hswap := MeasureTheory.integral_integral_swap hF_int
  simp_rw [← intervalIntegral.integral_of_le hle1, ← intervalIntegral.integral_of_le hle2] at hswap
  have hL : ∫ θ in (0 : ℝ)..(2 * Real.pi), periodicHilbertFun u θ * φ θ =
      (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ t in (-Real.pi)..Real.pi, F θ t := by
    simp only [periodicHilbertFun, F]; rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun θ _ ↦ by
      rw [mul_assoc, ← intervalIntegral.integral_mul_const]
  rw [hL, hswap]; congr 1
  exact intervalIntegral.integral_congr fun t _ ↦ by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun θ _ ↦ by simp only [F]; ring

/-- The periodic Hilbert transform has zero integral (zero mean) over `[0, 2π]`. -/
theorem integral_periodicHilbertL {β : ℝ≥0} (hβ0 : 0 < β) (hβ1 : β < 1)
    (u : PeriodicHolderSpace (2 * Real.pi) β ℝ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), periodicHilbertL hβ0 hβ1 u θ = 0 := by
  rw [show ∫ θ in (0 : ℝ)..(2 * Real.pi), periodicHilbertL hβ0 hβ1 u θ =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), periodicHilbertFun u θ * 1 from
    intervalIntegral.integral_congr fun θ _ ↦ by simp,
    fubini_hilbert_weight hβ0 u (fun _ ↦ 1) continuous_const (fun _ ↦ by norm_num)]
  have hzero (t : ℝ) : ∫ θ in (0 : ℝ)..(2 * Real.pi), (u (θ - t) - u θ) * 1 = 0 := by
    simp only [mul_one]
    have hc1 : Continuous (fun θ : ℝ ↦ u (θ - t)) :=
      u.continuous.comp (continuous_id.sub continuous_const)
    rw [intervalIntegral.integral_sub (hc1.intervalIntegrable _ _)
      (u.continuous.intervalIntegrable _ _)]
    have hsub := intervalIntegral.integral_comp_sub_right (u : ℝ → ℝ) t (a := 0) (b := 2 * Real.pi)
    rw [show (0 : ℝ) - t = -t by ring, show 2 * Real.pi - t = -t + 2 * Real.pi by ring] at hsub
    rw [hsub, u.periodic.intervalIntegral_add_eq (-t) 0, zero_add, sub_self]
  simp_rw [hzero, mul_zero, intervalIntegral.integral_zero, mul_zero]

private theorem integral_hilbert_trig_aux {β : ℝ≥0} (hβ0 : 0 < β) (hβ1 : β < 1)
    {n : ℕ} (hn : 1 ≤ n) (u : PeriodicHolderSpace (2 * Real.pi) β ℝ)
    (φ ψ : ℝ → ℝ) (hφc : Continuous φ) (hψc : Continuous ψ)
    (hφb : ∀ θ, |φ θ| ≤ 1) (hφp : Function.Periodic φ (2 * Real.pi))
    (hadd : ∀ s t, φ (s + t) = Real.cos ((n : ℝ) * t) * φ s + Real.sin ((n : ℝ) * t) * ψ s) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), periodicHilbertL hβ0 hβ1 u θ * φ θ =
      ∫ s in (0 : ℝ)..(2 * Real.pi), u s * ψ s := by
  rw [show ∫ θ in (0 : ℝ)..(2 * Real.pi), periodicHilbertL hβ0 hβ1 u θ * φ θ =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), periodicHilbertFun u θ * φ θ from
    intervalIntegral.integral_congr fun θ _ ↦ by simp,
    fubini_hilbert_weight hβ0 u φ hφc hφb]
  have hinner (t : ℝ) : Real.cot (t / 2) * ∫ θ in (0 : ℝ)..(2 * Real.pi), (u (θ - t) - u θ) * φ θ =
      (∫ s in (0 : ℝ)..(2 * Real.pi), u s * φ s) *
        ((Real.cos ((n : ℝ) * t) - 1) * Real.cot (t / 2)) +
      (∫ s in (0 : ℝ)..(2 * Real.pi), u s * ψ s) *
        (Real.sin ((n : ℝ) * t) * Real.cot (t / 2)) := by
    have hper : Function.Periodic (fun s : ℝ ↦ u s * φ (s + t)) (2 * Real.pi) := fun s ↦ by
      dsimp only; rw [u.apply_add_period, show s + 2 * Real.pi + t = (s + t) + 2 * Real.pi by ring,
        hφp]
    have hsub := intervalIntegral.integral_comp_sub_right
      (fun s : ℝ ↦ u s * φ (s + t)) t (a := 0) (b := 2 * Real.pi)
    rw [show (0 : ℝ) - t = -t by ring, show 2 * Real.pi - t = -t + 2 * Real.pi by ring] at hsub
    have hperI : ∫ x in (-t)..(-t + 2 * Real.pi), u x * φ (x + t) =
        ∫ x in (0 : ℝ)..(2 * Real.pi), u x * φ (x + t) := by
      simpa only [zero_add] using hper.intervalIntegral_add_eq (-t) 0
    simp_rw [sub_mul, sub_add_cancel] at hsub ⊢
    have hc1 : Continuous (fun θ : ℝ ↦ u (θ - t) * φ θ) :=
      (u.continuous.comp (continuous_id.sub continuous_const)).mul hφc
    have hc2 : Continuous (fun θ : ℝ ↦ u θ * φ θ) := u.continuous.mul hφc
    have hc3 : Continuous (fun θ : ℝ ↦ u θ * ψ θ) := u.continuous.mul hψc
    rw [intervalIntegral.integral_sub (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
      hsub, hperI]
    simp_rw [show ∀ s, u s * φ (s + t) = Real.cos ((n : ℝ) * t) * (u s * φ s) +
      Real.sin ((n : ℝ) * t) * (u s * ψ s) from fun s ↦ by rw [hadd]; ring]
    rw [intervalIntegral.integral_add ((hc2.intervalIntegrable _ _).const_mul _)
        ((hc3.intervalIntegrable _ _).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]; ring
  simp_rw [hinner]; exact integral_trig_hilbert_comb _ _ hn

/-- Cosine Fourier pairing identity for `periodicHilbertL` (`n ≥ 1`). -/
theorem integral_periodicHilbertL_mul_cos {β : ℝ≥0} (hβ0 : 0 < β) (hβ1 : β < 1)
    {n : ℕ} (hn : 1 ≤ n) (u : PeriodicHolderSpace (2 * Real.pi) β ℝ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), periodicHilbertL hβ0 hβ1 u θ * Real.cos ((n : ℝ) * θ) =
      -(∫ s in (0 : ℝ)..(2 * Real.pi), u s * Real.sin ((n : ℝ) * s)) := by
  rw [integral_hilbert_trig_aux hβ0 hβ1 hn u (fun θ ↦ Real.cos ((n : ℝ) * θ))
    (fun θ ↦ -Real.sin ((n : ℝ) * θ)) (by fun_prop) (by fun_prop)
    (fun θ ↦ Real.abs_cos_le_one _)
    (fun θ ↦ by dsimp only; rw [mul_add]; exact Real.cos_add_nat_mul_two_pi _ n)
    (fun s t ↦ by rw [mul_add, Real.cos_add]; ring)]
  simp only [mul_neg, intervalIntegral.integral_neg]

/-- Sine Fourier pairing identity for `periodicHilbertL` (`n ≥ 1`). -/
theorem integral_periodicHilbertL_mul_sin {β : ℝ≥0} (hβ0 : 0 < β) (hβ1 : β < 1)
    {n : ℕ} (hn : 1 ≤ n) (u : PeriodicHolderSpace (2 * Real.pi) β ℝ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), periodicHilbertL hβ0 hβ1 u θ * Real.sin ((n : ℝ) * θ) =
      ∫ s in (0 : ℝ)..(2 * Real.pi), u s * Real.cos ((n : ℝ) * s) :=
  integral_hilbert_trig_aux hβ0 hβ1 hn u (fun θ ↦ Real.sin ((n : ℝ) * θ))
    (fun θ ↦ Real.cos ((n : ℝ) * θ)) (by fun_prop) (by fun_prop)
    (fun θ ↦ Real.abs_sin_le_one _)
    (fun θ ↦ by dsimp only; rw [mul_add]; exact Real.sin_add_nat_mul_two_pi _ n)
    (fun s t ↦ by rw [mul_add, Real.sin_add]; ring)

private theorem fourierCoeffL_ofReal_eq {β : ℝ≥0} (k : ℤ)
    (v : PeriodicHolderSpace (2 * Real.pi) β ℝ) :
    fourierCoeffL k (compLeftL Complex.ofRealCLM v) =
      (2 * Real.pi)⁻¹ •
        (((∫ t in (0 : ℝ)..(2 * Real.pi), v t * Real.cos ((k : ℝ) * t) : ℝ) : ℂ) -
          ((∫ t in (0 : ℝ)..(2 * Real.pi), v t * Real.sin ((k : ℝ) * t) : ℝ) : ℂ) * Complex.I) := by
  have hcexp (t : ℝ) : Complex.exp (-((k : ℂ) * (t : ℂ) * Complex.I)) * (v t : ℂ) =
      ((v t * Real.cos ((k : ℝ) * t) : ℝ) : ℂ) -
        ((v t * Real.sin ((k : ℝ) * t) : ℝ) : ℂ) * Complex.I := by
    rw [show -((k : ℂ) * (t : ℂ) * Complex.I) = (((-((k : ℝ) * t) : ℝ) : ℂ) * Complex.I) by
      push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg]; push_cast; ring
  have hc1 : Continuous (fun t : ℝ ↦ ((v t * Real.cos ((k : ℝ) * t) : ℝ) : ℂ)) := by
    exact Complex.continuous_ofReal.comp (v.continuous.mul (by fun_prop))
  have hc2 : Continuous (fun t : ℝ ↦ ((v t * Real.sin ((k : ℝ) * t) : ℝ) : ℂ) * Complex.I) := by
    exact (Complex.continuous_ofReal.comp (v.continuous.mul (by fun_prop))).mul continuous_const
  rw [fourierCoeffL_def]
  simp only [compLeftL_apply, Complex.ofRealCLM_apply, smul_eq_mul, hcexp]
  rw [intervalIntegral.integral_sub (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
    intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal,
    intervalIntegral.integral_ofReal]

/-- **Complex Fourier multiplier identity for `periodicHilbertL`**: for every `k : ℤ`,
`fourierCoeffL k (H u) = (-sign(k) * I) • fourierCoeffL k u`. -/
theorem fourierCoeffL_periodicHilbertL {β : ℝ≥0} (hβ0 : 0 < β) (hβ1 : β < 1) (k : ℤ)
    (u : PeriodicHolderSpace (2 * Real.pi) β ℝ) :
    fourierCoeffL k (compLeftL Complex.ofRealCLM (periodicHilbertL hβ0 hβ1 u)) =
      (-((Int.sign k : ℂ) * Complex.I)) • fourierCoeffL k (compLeftL Complex.ofRealCLM u) := by
  rw [fourierCoeffL_ofReal_eq, fourierCoeffL_ofReal_eq]
  cases k with
  | ofNat m =>
    rcases m with _ | m
    · have h0 := integral_periodicHilbertL hβ0 hβ1 u
      simp only [periodicHilbertL_apply] at h0
      simp [h0]
    · have hcast : ((Int.ofNat (m + 1) : ℤ) : ℝ) = ((m + 1 : ℕ) : ℝ) := by simp
      have hsign : Int.sign (Int.ofNat (m + 1)) = 1 :=
        Int.sign_eq_one_of_pos (Int.natCast_pos.mpr (Nat.succ_pos m))
      rw [hcast, hsign, integral_periodicHilbertL_mul_cos hβ0 hβ1 (Nat.succ_pos m),
        integral_periodicHilbertL_mul_sin hβ0 hβ1 (Nat.succ_pos m)]
      simp only [Int.cast_one, one_mul, Complex.real_smul, smul_eq_mul, Complex.ofReal_neg]
      set C : ℂ := (((2 * Real.pi : ℝ)⁻¹ : ℝ) : ℂ)
      set A : ℂ :=
        ((∫ s in (0 : ℝ)..(2 * Real.pi), u s * Real.cos (((m + 1 : ℕ) : ℝ) * s) : ℝ) : ℂ)
      set B : ℂ :=
        ((∫ s in (0 : ℝ)..(2 * Real.pi), u s * Real.sin (((m + 1 : ℕ) : ℝ) * s) : ℝ) : ℂ)
      linear_combination -(C * B) * Complex.I_sq
  | negSucc m =>
    have hcast : ((Int.negSucc m : ℤ) : ℝ) = -((m + 1 : ℕ) : ℝ) := by rw [Int.cast_negSucc]
    have hsign : Int.sign (Int.negSucc m) = -1 := Int.sign_negSucc m
    rw [hcast, hsign]
    simp only [neg_mul, Real.cos_neg, Real.sin_neg, mul_neg, intervalIntegral.integral_neg,
      integral_periodicHilbertL_mul_cos hβ0 hβ1 (Nat.succ_pos m),
      integral_periodicHilbertL_mul_sin hβ0 hβ1 (Nat.succ_pos m), Int.cast_neg, Int.cast_one,
      neg_neg, Complex.real_smul, smul_eq_mul, Complex.ofReal_neg]
    set C : ℂ := (((2 * Real.pi : ℝ)⁻¹ : ℝ) : ℂ)
    set A : ℂ :=
      ((∫ s in (0 : ℝ)..(2 * Real.pi), u s * Real.cos (((m + 1 : ℕ) : ℝ) * s) : ℝ) : ℂ)
    set B : ℂ :=
      ((∫ s in (0 : ℝ)..(2 * Real.pi), u s * Real.sin (((m + 1 : ℕ) : ℝ) * s) : ℝ) : ℂ)
    linear_combination -(C * B) * Complex.I_sq

/-- **General periodic Hilbert inversion identity**:
`H (H u) = -(u - const ((2π)⁻¹ * ∫_0^{2π} u))`. -/
theorem periodicHilbertL_periodicHilbertL {β : ℝ≥0} (hβ0 : 0 < β) (hβ1 : β < 1)
    (u : PeriodicHolderSpace (2 * Real.pi) β ℝ) :
    periodicHilbertL hβ0 hβ1 (periodicHilbertL hβ0 hβ1 u) =
      -(u - const ((2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi), u t)) := by
  set c : ℝ := (2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi), u t
  set d : PeriodicHolderSpace (2 * Real.pi) β ℝ :=
    periodicHilbertL hβ0 hβ1 (periodicHilbertL hβ0 hβ1 u) + (u - const c)
  have hconst_exp : compLeftL Complex.ofRealCLM (const (T := 2 * Real.pi) (β := β) c) =
      expModeL hβ1.le 0 (c : ℂ) := ext fun t ↦ by simp
  have hd0 : ∀ k : ℤ, fourierCoeffL k (compLeftL Complex.ofRealCLM d) = 0 := fun k ↦ by
    change fourierCoeffL k (compLeftL Complex.ofRealCLM
      (periodicHilbertL hβ0 hβ1 (periodicHilbertL hβ0 hβ1 u) + (u - const c))) = 0
    rw [map_add, map_sub, map_add, map_sub, hconst_exp, fourierCoeffL_expModeL,
      fourierCoeffL_periodicHilbertL hβ0 hβ1 k, fourierCoeffL_periodicHilbertL hβ0 hβ1 k]
    by_cases hk : k = 0
    · subst hk
      rw [fourierCoeffL_ofReal_eq 0 u]
      simp [c, Complex.real_smul]
    · have hsq : (-((Int.sign k : ℂ) * Complex.I)) * (-((Int.sign k : ℂ) * Complex.I)) = -1 := by
        rcases lt_or_gt_of_ne hk with hlt | hgt
        · rw [Int.sign_eq_neg_one_of_neg hlt]; simp
        · rw [Int.sign_eq_one_of_pos hgt]; simp
      simp only [hk, ↓reduceIte, sub_zero, smul_smul, hsq, neg_one_smul, neg_add_cancel]
  have hd : d = 0 := ext fun t ↦ Complex.ofReal_eq_zero.mp
    (by simpa [d] using DFunLike.congr_fun (eq_zero_of_forall_fourierCoeffL_eq_zero hd0) t)
  exact eq_neg_of_add_eq_zero_left hd

/-- **Inversion of `periodicHilbertL` on zero-mean functions**: if `∫_0^{2π} u = 0`, then
`H (H u) = -u`. -/
theorem periodicHilbertL_periodicHilbertL_of_integral_eq_zero {β : ℝ≥0} (hβ0 : 0 < β) (hβ1 : β < 1)
    {u : PeriodicHolderSpace (2 * Real.pi) β ℝ}
    (hu : ∫ t in (0 : ℝ)..(2 * Real.pi), u t = 0) :
    periodicHilbertL hβ0 hβ1 (periodicHilbertL hβ0 hβ1 u) = -u := by
  rw [periodicHilbertL_periodicHilbertL, hu, mul_zero, const_zero, sub_zero]

end PeriodicHolderSpace

/-! ### 4. Periodic Hilbert Transform on `C_{2π}^{1,β}` -/

namespace PeriodicC1HolderSpace
private theorem hasDerivAt_periodicHilbert {β : ℝ≥0} (hβ0 : 0 < β) (hβ1 : β < 1)
    (u : PeriodicC1HolderSpace (2 * Real.pi) β ℝ) (θ₀ : ℝ) :
    HasDerivAt (PeriodicHolderSpace.periodicHilbertL hβ0 hβ1 u.toHolder : ℝ → ℝ)
      (PeriodicHolderSpace.periodicHilbertL hβ0 hβ1 u.derivHolder θ₀) θ₀ := by
  have hle : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hmeas (w : PeriodicHolderSpace (2 * Real.pi) β ℝ) (θ : ℝ) :
      AEStronglyMeasurable (fun t ↦ (w (θ - t) - w θ) * Real.cot (t / 2))
        (volume.restrict (Set.uIoc (-Real.pi) Real.pi)) :=
    (((w.continuous.comp (continuous_const.sub continuous_id)).sub continuous_const).measurable.mul
      measurable_cot_half).aestronglyMeasurable
  have hmain := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (a := -Real.pi) (b := Real.pi) (s := Set.univ)
    (F := fun θ t ↦ (u (θ - t) - u θ) * Real.cot (t / 2))
    (F' := fun θ t ↦ (u.derivHolder (θ - t) - u.derivHolder θ) * Real.cot (t / 2))
    (bound := fun t ↦
      Real.pi * (nnHolderNorm β (u.derivHolder : ℝ → ℝ) : ℝ) * |t| ^ ((β : ℝ) - 1))
    Filter.univ_mem (Eventually.of_forall fun θ ↦ hmeas u.toHolder θ)
    (PeriodicHolderSpace.intervalIntegrable_hilbertKernel hβ0 u.toHolder θ₀ le_rfl le_rfl hle)
    (hmeas u.derivHolder θ₀)
    (Eventually.of_forall fun t ht θ _ ↦ by
      rw [Set.uIoc_of_le hle] at ht
      exact PeriodicHolderSpace.hilbertKernel_norm_le u.derivHolder θ
        (abs_le.mpr ⟨by linarith [ht.1], ht.2⟩))
    ((intervalIntegrable_abs_rpow_sub_one hβ0 (-Real.pi) Real.pi).const_mul _)
    (Eventually.of_forall fun t _ θ _ ↦ by
      have h1 : HasDerivAt (fun x : ℝ ↦ u (x - t)) (u.derivHolder (θ - t)) θ := by
        simpa [Function.comp_def] using
          (u.hasDerivAt (θ - t)).comp θ ((hasDerivAt_id θ).sub_const t)
      exact (h1.sub (u.hasDerivAt θ)).mul_const (Real.cot (t / 2)))
  convert hmain.2.const_mul (2 * Real.pi)⁻¹ using 1
  · funext θ; exact PeriodicHolderSpace.periodicHilbertL_apply hβ0 hβ1 u.toHolder θ
  · exact PeriodicHolderSpace.periodicHilbertL_apply hβ0 hβ1 u.derivHolder θ₀

/-- **Periodic Hilbert transform on `C_{2π}^{1,β}(ℝ, ℝ)`** (`0 < β < 1`). -/
def periodicHilbertC1L {β : ℝ≥0} (hβ0 : 0 < β) (hβ1 : β < 1) :
    PeriodicC1HolderSpace (2 * Real.pi) β ℝ →L[ℝ] PeriodicC1HolderSpace (2 * Real.pi) β ℝ :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ⟨PeriodicHolderSpace.periodicHilbertL hβ0 hβ1 u.toHolder,
        PeriodicHolderSpace.periodicHilbertL hβ0 hβ1 u.derivHolder,
        hasDerivAt_periodicHilbert hβ0 hβ1 u⟩
      map_add' := fun _ _ ↦ toHolder_injective (by simp [map_add])
      map_smul' := fun _ _ ↦ toHolder_injective (by simp [map_smul]) }
    ‖PeriodicHolderSpace.periodicHilbertL (β := β) hβ0 hβ1‖ fun u ↦ by
      change ‖PeriodicHolderSpace.periodicHilbertL hβ0 hβ1 u.toHolder‖ +
        ‖PeriodicHolderSpace.periodicHilbertL hβ0 hβ1 u.derivHolder‖ ≤ _
      rw [norm_def u, mul_add]
      exact add_le_add ((PeriodicHolderSpace.periodicHilbertL hβ0 hβ1).le_opNorm u.toHolder)
        ((PeriodicHolderSpace.periodicHilbertL hβ0 hβ1).le_opNorm u.derivHolder)

@[simp, grind =] theorem periodicHilbertC1L_apply {β : ℝ≥0} (hβ0 : 0 < β) (hβ1 : β < 1)
    (u : PeriodicC1HolderSpace (2 * Real.pi) β ℝ) (θ : ℝ) :
    periodicHilbertC1L hβ0 hβ1 u θ = PeriodicHolderSpace.periodicHilbertL hβ0 hβ1 u.toHolder θ := by
  rfl

@[simp] theorem toHolder_periodicHilbertC1L {β : ℝ≥0} (hβ0 : 0 < β) (hβ1 : β < 1)
    (u : PeriodicC1HolderSpace (2 * Real.pi) β ℝ) :
    (periodicHilbertC1L hβ0 hβ1 u).toHolder =
      PeriodicHolderSpace.periodicHilbertL hβ0 hβ1 u.toHolder := by rfl

/-- Differentiation commutes with the periodic Hilbert transform on `C_{2π}^{1,β}`. -/
theorem derivL_periodicHilbertC1L {β : ℝ≥0} (hβ0 : 0 < β) (hβ1 : β < 1)
    (u : PeriodicC1HolderSpace (2 * Real.pi) β ℝ) :
    derivL (periodicHilbertC1L hβ0 hβ1 u) =
      PeriodicHolderSpace.periodicHilbertL hβ0 hβ1 (derivL u) := by
  rw [derivL_apply, derivL_apply]; rfl

/-- `periodicHilbertC1L` annihilates constants. -/
@[simp] theorem periodicHilbertC1L_const {β : ℝ≥0} (hβ0 : 0 < β) (hβ1 : β < 1) (c : ℝ) :
    periodicHilbertC1L hβ0 hβ1 (const c) = 0 :=
  toHolder_injective (by simp)

/-- Action of `periodicHilbertC1L` on `cosModeC1L` (`n ≥ 1`). -/
theorem periodicHilbertC1L_cosModeC1L {β : ℝ≥0} (hβ0 : 0 < β) (hβ1 : β < 1) {n : ℕ}
    (hn : 1 ≤ n) (a : ℝ) :
    periodicHilbertC1L hβ0 hβ1 (cosModeC1L hβ1.le n a) = sinModeC1L hβ1.le n a :=
  toHolder_injective (by
    have hcos : (cosModeC1L hβ1.le n a).toHolder = PeriodicHolderSpace.cosModeL hβ1.le n a :=
      PeriodicHolderSpace.ext fun t ↦ by simp
    have hsin : (sinModeC1L hβ1.le n a).toHolder = PeriodicHolderSpace.sinModeL hβ1.le n a :=
      PeriodicHolderSpace.ext fun t ↦ by simp
    rw [toHolder_periodicHilbertC1L, hcos, hsin]
    exact PeriodicHolderSpace.periodicHilbertL_cosModeL hβ0 hβ1 hn a)

/-- Action of `periodicHilbertC1L` on `sinModeC1L` (`n ≥ 1`). -/
theorem periodicHilbertC1L_sinModeC1L {β : ℝ≥0} (hβ0 : 0 < β) (hβ1 : β < 1) {n : ℕ}
    (hn : 1 ≤ n) (a : ℝ) :
    periodicHilbertC1L hβ0 hβ1 (sinModeC1L hβ1.le n a) = -(cosModeC1L hβ1.le n a) :=
  toHolder_injective (by
    have hcos : (cosModeC1L hβ1.le n a).toHolder = PeriodicHolderSpace.cosModeL hβ1.le n a :=
      PeriodicHolderSpace.ext fun t ↦ by simp
    have hsin : (sinModeC1L hβ1.le n a).toHolder = PeriodicHolderSpace.sinModeL hβ1.le n a :=
      PeriodicHolderSpace.ext fun t ↦ by simp
    rw [toHolder_periodicHilbertC1L, toHolder_neg, hcos, hsin]
    exact PeriodicHolderSpace.periodicHilbertL_sinModeL hβ0 hβ1 hn a)

/-- Translation equivariance of `periodicHilbertC1L`. -/
@[simp] theorem periodicHilbertC1L_phaseShiftL {β : ℝ≥0} (hβ0 : 0 < β) (hβ1 : β < 1) (φ : ℝ)
    (u : PeriodicC1HolderSpace (2 * Real.pi) β ℝ) :
    periodicHilbertC1L hβ0 hβ1 (phaseShiftL φ u) =
      phaseShiftL φ (periodicHilbertC1L hβ0 hβ1 u) := toHolder_injective (by simp)

/-- `periodicHilbertC1L` preserves any finer period `P : ℝ`. -/
theorem periodic_periodicHilbertC1L_of_periodic {β : ℝ≥0} (hβ0 : 0 < β) (hβ1 : β < 1)
    {u : PeriodicC1HolderSpace (2 * Real.pi) β ℝ} {P : ℝ} (hu : Function.Periodic u P) :
    Function.Periodic (periodicHilbertC1L hβ0 hβ1 u) P :=
  PeriodicHolderSpace.periodic_periodicHilbertL_of_periodic hβ0 hβ1 (u := u.toHolder) hu

/-- `periodicHilbertC1L` maps even functions to odd functions. -/
theorem periodicHilbertC1L_odd_of_even {β : ℝ≥0} (hβ0 : 0 < β) (hβ1 : β < 1)
    {u : PeriodicC1HolderSpace (2 * Real.pi) β ℝ} (hu : Function.Even (u : ℝ → ℝ)) :
    Function.Odd (periodicHilbertC1L hβ0 hβ1 u : ℝ → ℝ) :=
  PeriodicHolderSpace.periodicHilbertL_odd_of_even hβ0 hβ1 (u := u.toHolder) hu

/-- `periodicHilbertC1L` maps odd functions to even functions. -/
theorem periodicHilbertC1L_even_of_odd {β : ℝ≥0} (hβ0 : 0 < β) (hβ1 : β < 1)
    {u : PeriodicC1HolderSpace (2 * Real.pi) β ℝ} (hu : Function.Odd (u : ℝ → ℝ)) :
    Function.Even (periodicHilbertC1L hβ0 hβ1 u : ℝ → ℝ) :=
  PeriodicHolderSpace.periodicHilbertL_even_of_odd hβ0 hβ1 (u := u.toHolder) hu

/-- General inversion identity for `periodicHilbertC1L`. -/
theorem periodicHilbertC1L_periodicHilbertC1L {β : ℝ≥0} (hβ0 : 0 < β) (hβ1 : β < 1)
    (u : PeriodicC1HolderSpace (2 * Real.pi) β ℝ) :
    periodicHilbertC1L hβ0 hβ1 (periodicHilbertC1L hβ0 hβ1 u) =
      -(u - const ((2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi), u t)) :=
  toHolder_injective (by
    simpa only [toHolder_periodicHilbertC1L, toHolder_neg, toHolder_sub, toHolder_const,
      toHolder_apply] using
        PeriodicHolderSpace.periodicHilbertL_periodicHilbertL hβ0 hβ1 u.toHolder)

/-- Inversion of `periodicHilbertC1L` on zero-mean functions in `C_{2π}^{1,β}(ℝ, ℝ)`. -/
theorem periodicHilbertC1L_periodicHilbertC1L_of_integral_eq_zero {β : ℝ≥0}
    (hβ0 : 0 < β) (hβ1 : β < 1) {u : PeriodicC1HolderSpace (2 * Real.pi) β ℝ}
    (hu : ∫ t in (0 : ℝ)..(2 * Real.pi), u t = 0) :
    periodicHilbertC1L hβ0 hβ1 (periodicHilbertC1L hβ0 hβ1 u) = -u :=
  toHolder_injective (by
    simpa using PeriodicHolderSpace.periodicHilbertL_periodicHilbertL_of_integral_eq_zero
      hβ0 hβ1 (u := u.toHolder) hu)

end PeriodicC1HolderSpace

/-! ### 5. Positive and Negative Witnesses -/

section Witnesses

/-- Positive witness: on `cosModeL hβ1.le 1 1`, the periodic Hilbert transform is nontrivial, maps
`cos` to `sin`, satisfies `H² = -Id`, and sends even `cos` to odd `sin`. -/
theorem periodicHilbert_positive_witness {β : ℝ≥0} (hβ0 : 0 < β) (hβ1 : β < 1) :
    let u := PeriodicHolderSpace.cosModeL hβ1.le 1 (1 : ℝ)
    u ≠ 0 ∧
      PeriodicHolderSpace.periodicHilbertL hβ0 hβ1 u =
        PeriodicHolderSpace.sinModeL hβ1.le 1 1 ∧
      PeriodicHolderSpace.periodicHilbertL hβ0 hβ1
        (PeriodicHolderSpace.periodicHilbertL hβ0 hβ1 u) = -u ∧
      Function.Odd (PeriodicHolderSpace.periodicHilbertL hβ0 hβ1 u : ℝ → ℝ) := by
  refine ⟨fun h ↦ ?_, PeriodicHolderSpace.periodicHilbertL_cosModeL hβ0 hβ1 le_rfl 1, ?_,
    PeriodicHolderSpace.periodicHilbertL_odd_of_even hβ0 hβ1
      (fun t ↦ by simp [PeriodicHolderSpace.cosModeL_apply, Real.cos_neg])⟩
  · have h0 := DFunLike.congr_fun h 0; simp at h0
  · rw [PeriodicHolderSpace.periodicHilbertL_cosModeL hβ0 hβ1 le_rfl 1,
      PeriodicHolderSpace.periodicHilbertL_sinModeL hβ0 hβ1 le_rfl 1]

/-- Negative / sharpness witness: `const 1` is nonzero and annihilated by `periodicHilbertL`,
showing the zero-mean hypothesis in `H² = -Id` cannot be dropped. -/
theorem periodicHilbert_negative_witness {β : ℝ≥0} (hβ0 : 0 < β) (hβ1 : β < 1) :
    let c := PeriodicHolderSpace.const (T := 2 * Real.pi) (β := β) (1 : ℝ)
    c ≠ 0 ∧
      PeriodicHolderSpace.periodicHilbertL hβ0 hβ1 c = 0 ∧
      PeriodicHolderSpace.periodicHilbertL hβ0 hβ1
        (PeriodicHolderSpace.periodicHilbertL hβ0 hβ1 c) ≠ -c := by
  refine ⟨fun h ↦ ?_, PeriodicHolderSpace.periodicHilbertL_const hβ0 hβ1 1, fun h ↦ ?_⟩
  · have h0 := DFunLike.congr_fun h 0; simp at h0
  · rw [PeriodicHolderSpace.periodicHilbertL_const, map_zero] at h
    have h0 := DFunLike.congr_fun h 0; simp at h0

end Witnesses
end TauCeti
