module

public import PaperLib.Probability.Moments.CarlemanWeakConvergence
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

import PaperLib.Analysis.Complex.HalfPlaneHardy.Basic
import PaperLib.Probability.Moments.KreinAnnihilator
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.MeasureTheory.Measure.Sub
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic.Linarith
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity

/-!
# Krein Moment-Indeterminacy Criteria on the Real Line and Positive Half-Line

This module proves Krein's sufficient criteria for indeterminacy of the Hamburger and Stieltjes
moment problems using the real and even moment-annihilating perturbations constructed in
`PaperLib.Probability.Moments.KreinAnnihilator`.

## Main declarations

* `ProbabilityTheory.exists_ne_probabilityMeasure_same_moments_of_krein`:
  full-line Krein indeterminacy theorem producing a distinct probability measure sharing all
  polynomial moments with any law whose Lebesgue-absolutely-continuous minorant has positive
  density `h` satisfying `∫⁻ x, ENNReal.ofReal (-Real.log (h x) / (1 + x ^ 2)) < ∞`.
* `ProbabilityTheory.not_isMomentDeterminate_of_krein`:
  moment indeterminacy formulation of the full-line Krein criterion.
* `ProbabilityTheory.exists_ne_probabilityMeasure_same_moments_of_krein_halfLine`:
  half-line `(0, ∞)` Krein indeterminacy theorem using a Tonelli shift `a ∈ (c ^ 2, c ^ 2 + 1)`
  and an even Hardy outer annihilator, preserving zero mass on `Set.Iic 0`.
* `ProbabilityTheory.not_isMomentDeterminate_of_krein_halfLine`:
  moment indeterminacy formulation of the half-line Krein criterion.
* `ProbabilityTheory.not_isMomentDeterminate_of_subdensity_halfLine`:
  variant of the half-line Krein criterion assuming `IntegrableOn` for the negative log-density.
* `ProbabilityTheory.not_isMomentDeterminate_exp_neg_sqrt`:
  base-case indeterminacy witness for `(4 : ℝ)⁻¹ * Real.exp (-Real.sqrt |x|)`.
* `ProbabilityTheory.isMomentDeterminate_dirac_one_witness`:
  sharpness witness `Measure.dirac (1 : ℝ)` showing strict positivity on an unbounded half-line
  cannot be omitted.

## References

* Martin Minchev, *On a moment determinacy conjecture of Bertoin and Yor*, arXiv:2607.00132
  (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace ProbabilityTheory

section Helpers

private lemma integrable_of_lintegral_ofReal_lt_top {μ : Measure ℝ} {f : ℝ → ℝ}
    (hf_meas : Measurable f) (hf_nn : ∀ x, 0 ≤ f x)
    (hf_fin : (∫⁻ x, ENNReal.ofReal (f x) ∂μ) < ∞) : Integrable f μ := by
  refine ⟨hf_meas.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  simpa only [Real.eNorm_eq_ofReal (hf_nn _)] using hf_fin

private lemma ofReal_max_zero_eq (r : ℝ) : ENNReal.ofReal (max 0 r) = ENNReal.ofReal r := by
  by_cases hr : 0 ≤ r <;> simp [hr, ENNReal.ofReal_of_nonpos]

private lemma integrable_sqrt_abs_div_one_add_sq :
    Integrable (fun x : ℝ ↦ Real.sqrt |x| / (1 + x ^ 2)) volume := by
  have hr : (Module.finrank ℝ ℝ : ℝ) < (3 / 2 : ℝ) := by
    rw [Module.finrank_self]; norm_num
  have hjp : Integrable (fun x : ℝ ↦ ((1 : ℝ) + ‖x‖ ^ 2) ^ (-(3 / 2 : ℝ) / 2)) volume :=
    integrable_rpow_neg_one_add_norm_sq (E := ℝ) hr
  have hmeas : Measurable (fun x : ℝ ↦ Real.sqrt |x| / (1 + x ^ 2)) :=
    (Real.continuous_sqrt.comp continuous_abs).measurable.div (by fun_prop)
  refine hjp.mono' hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ ?_)
  have hx1 : 0 < 1 + x ^ 2 := by positivity
  rw [Real.norm_of_nonneg (div_nonneg (Real.sqrt_nonneg _) hx1.le), Real.norm_eq_abs, sq_abs]
  have hpow4 : Real.sqrt |x| ^ 4 ≤ 1 + x ^ 2 := by
    have hsq : Real.sqrt |x| ^ 2 = |x| := Real.sq_sqrt (abs_nonneg x)
    calc Real.sqrt |x| ^ 4 = (Real.sqrt |x| ^ 2) ^ 2 := by ring
      _ = |x| ^ 2 := by rw [hsq]
      _ = x ^ 2 := sq_abs x
      _ ≤ 1 + x ^ 2 := by linarith
  have hle_rpow : Real.sqrt |x| ≤ (1 + x ^ 2) ^ ((1 : ℝ) / 4) := by
    calc Real.sqrt |x| = (Real.sqrt |x| ^ (4 : ℕ)) ^ ((1 : ℝ) / 4) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (Real.sqrt_nonneg _)]
          norm_num
      _ ≤ (1 + x ^ 2) ^ ((1 : ℝ) / 4) := Real.rpow_le_rpow (by positivity) hpow4 (by norm_num)
  calc Real.sqrt |x| / (1 + x ^ 2)
      ≤ (1 + x ^ 2) ^ ((1 : ℝ) / 4) / (1 + x ^ 2) :=
        div_le_div_of_nonneg_right hle_rpow hx1.le
    _ = (1 + x ^ 2) ^ ((1 : ℝ) / 4) * (1 + x ^ 2) ^ (-1 : ℝ) := by
        rw [div_eq_mul_inv, Real.rpow_neg_one]
    _ = (1 + x ^ 2) ^ ((1 : ℝ) / 4 + -1) := (Real.rpow_add hx1 _ _).symm
    _ = (1 + x ^ 2) ^ (-(3 / 2 : ℝ) / 2) := by norm_num

private lemma log_one_add_sq_le_four_sqrt_abs (t : ℝ) :
    Real.log (1 + t ^ 2) ≤ 4 * Real.sqrt |t| := by
  let s : ℝ := Real.sqrt (Real.sqrt (1 + t ^ 2))
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (by positivity))
  have hs_sq : s ^ 2 = Real.sqrt (1 + t ^ 2) := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hs_pow4 : s ^ 4 = 1 + t ^ 2 := by
    calc s ^ 4 = (s ^ 2) ^ 2 := by ring
      _ = (Real.sqrt (1 + t ^ 2)) ^ 2 := by rw [hs_sq]
      _ = 1 + t ^ 2 := Real.sq_sqrt (by positivity)
  have hsqrt1 : Real.sqrt (1 + t ^ 2) ≤ 1 + |t| := by
    rw [Real.sqrt_le_left (by positivity)]
    have hsq : |t| ^ 2 = t ^ 2 := sq_abs t
    nlinarith [abs_nonneg t]
  have hsqrt2 : s ≤ 1 + Real.sqrt |t| := by
    dsimp only [s]
    rw [Real.sqrt_le_left (by positivity)]
    have hsq : Real.sqrt |t| ^ 2 = |t| := Real.sq_sqrt (abs_nonneg t)
    nlinarith [Real.sqrt_nonneg |t|]
  calc Real.log (1 + t ^ 2) = Real.log (s ^ (4 : ℕ)) := by rw [hs_pow4]
    _ = (4 : ℝ) * Real.log s := by rw [Real.log_pow]; norm_num
    _ ≤ 4 * (s - 1) := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hs_pos) (by norm_num)
    _ ≤ 4 * Real.sqrt |t| := by linarith

private lemma integrable_log_div_of_pos {h : ℝ → ℝ} (hm : Measurable h)
    (hh_int : Integrable h volume) (hpos : ∀ x : ℝ, 0 < h x)
    (hlog : (∫⁻ x : ℝ, ENNReal.ofReal ((-Real.log (h x)) / (1 + x ^ 2))) < ∞) :
    Integrable (fun x : ℝ ↦ Real.log (h x) / (1 + x ^ 2)) volume ∧
      Integrable (fun x : ℝ ↦ |Real.log (h x)| / (1 + x ^ 2)) volume := by
  have hpos_part : Integrable (fun x : ℝ ↦ Real.posLog (h x) / (1 + x ^ 2)) volume := by
    have hmeas : Measurable (fun x : ℝ ↦ Real.posLog (h x) / (1 + x ^ 2)) := by
      simp_rw [Real.posLog_apply]
      exact (measurable_const.max (Real.measurable_log.comp hm)).div (by fun_prop)
    refine hh_int.mono' hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ ?_)
    have h1x : 1 ≤ 1 + x ^ 2 := by linarith [sq_nonneg x]
    have hnn : 0 ≤ Real.posLog (h x) / (1 + x ^ 2) :=
      div_nonneg Real.posLog_nonneg (by positivity)
    rw [Real.norm_of_nonneg hnn]
    calc Real.posLog (h x) / (1 + x ^ 2)
        ≤ Real.posLog (h x) := div_le_self Real.posLog_nonneg h1x
      _ ≤ |h x| := Real.posLog_le_abs (h x)
      _ = h x := abs_of_pos (hpos x)
  have hneg_part : Integrable (fun x : ℝ ↦ Real.negLog (h x) / (1 + x ^ 2)) volume := by
    have hmeas : Measurable (fun x : ℝ ↦ Real.negLog (h x) / (1 + x ^ 2)) :=
      (Real.measurable_negLog.comp hm).div (by fun_prop)
    refine integrable_of_lintegral_ofReal_lt_top hmeas
      (fun x ↦ div_nonneg (Real.negLog_nonneg _) (by positivity)) ?_
    have heq : (fun x : ℝ ↦ ENNReal.ofReal (Real.negLog (h x) / (1 + x ^ 2))) =
        fun x : ℝ ↦ ENNReal.ofReal ((-Real.log (h x)) / (1 + x ^ 2)) := by
      funext x
      rw [Real.negLog_eq_max_neg_log]
      by_cases hx : 0 ≤ -Real.log (h x)
      · rw [max_eq_right hx]
      · push Not at hx
        rw [max_eq_left hx.le, zero_div, ENNReal.ofReal_zero,
          ENNReal.ofReal_of_nonpos (div_nonpos_of_nonpos_of_nonneg hx.le (by positivity))]
    rwa [heq]
  have hmain : Integrable (fun x : ℝ ↦ Real.log (h x) / (1 + x ^ 2)) volume := by
    have heq : (fun x : ℝ ↦ Real.log (h x) / (1 + x ^ 2)) =
        fun x : ℝ ↦ Real.posLog (h x) / (1 + x ^ 2) - Real.negLog (h x) / (1 + x ^ 2) := by
      funext x
      have hlog_eq : Real.log (h x) = Real.posLog (h x) - Real.negLog (h x) := by
        have h1 := Real.log_abs_eq_posLog_sub_negLog (h x)
        rwa [abs_of_pos (hpos x)] at h1
      rw [hlog_eq, sub_div]
    rw [heq]
    exact hpos_part.sub hneg_part
  refine ⟨hmain, hmain.abs.congr (Filter.Eventually.of_forall fun x ↦ ?_)⟩
  dsimp only
  rw [abs_div, abs_of_pos (by positivity : 0 < 1 + x ^ 2)]

private lemma integral_eq_two_mul_integral_Ioi_of_even {f : ℝ → ℝ}
    (hf_int : Integrable f volume) (hf_even : ∀ t : ℝ, f (-t) = f t) :
    ∫ t : ℝ, f t = 2 * ∫ t in Set.Ioi (0 : ℝ), f t := by
  have hsplit := intervalIntegral.integral_Iic_add_Ioi (b := (0 : ℝ)) hf_int.integrableOn
    hf_int.integrableOn
  have hic : ∫ t in Set.Iic (0 : ℝ), f t = ∫ t in Set.Ioi (0 : ℝ), f t := by
    have heq : (fun t : ℝ ↦ f t) = fun t : ℝ ↦ f (-t) := funext fun t ↦ (hf_even t).symm
    conv_lhs => rw [heq]
    rw [integral_comp_neg_Iic (0 : ℝ) f, neg_zero]
  linarith

private lemma integral_Ioi_zero_eq_zero_of_even {f : ℝ → ℝ}
    (hf_int : Integrable f volume) (hf_even : ∀ t : ℝ, f (-t) = f t)
    (hf_zero : ∫ t : ℝ, f t = 0) :
    ∫ t in Set.Ioi (0 : ℝ), f t = 0 := by
  have h := integral_eq_two_mul_integral_Ioi_of_even hf_int hf_even
  linarith

private lemma image_sq_Ioi {c : ℝ} (hc : 0 ≤ c) :
    (fun x : ℝ ↦ x ^ 2) '' Set.Ioi c = Set.Ioi (c ^ 2) := by
  ext u
  simp only [Set.mem_image, Set.mem_Ioi]
  constructor
  · rintro ⟨x, hx, rfl⟩
    nlinarith
  · intro hu
    have hu0 : 0 < u := lt_of_le_of_lt (sq_nonneg c) hu
    refine ⟨Real.sqrt u, ?_, Real.sq_sqrt hu0.le⟩
    rw [← Real.sqrt_sq hc]
    exact Real.sqrt_lt_sqrt (sq_nonneg c) hu

private lemma injOn_sq_Ioi_zero : Set.InjOn (fun x : ℝ ↦ x ^ 2) (Set.Ioi (0 : ℝ)) := by
  intro x hx y hy hxy
  nlinarith [Set.mem_Ioi.mp hx, Set.mem_Ioi.mp hy]

private lemma halfLine_log_bounds {μ : ProbabilityMeasure ℝ} {h : ℝ → ℝ} (hm : Measurable h)
    (hnn : ∀ x, 0 ≤ h x)
    (hsub : (volume.restrict (Set.Ioi 0)).withDensity (fun x ↦ ENNReal.ofReal (h x)) ≤
      (μ : Measure ℝ))
    {c : ℝ} (hc : 0 < c) (hpos : ∀ x ∈ Set.Ioi (c ^ 2), 0 < h x)
    (hlog : (∫⁻ x in Set.Ioi c, ENNReal.ofReal ((-Real.log (h (x ^ 2))) / (1 + x ^ 2))) < ∞) :
    (∫⁻ x in Set.Ioi c, ENNReal.ofReal (|Real.log (h (x ^ 2))| / (1 + x ^ 2))) < ∞ ∧
      (∫⁻ u in Set.Ioc (c ^ 2) (c ^ 2 + 2), ENNReal.ofReal |Real.log (h u)|) < ∞ ∧
      (∫⁻ u in Set.Ioi (c ^ 2 + 2),
        ENNReal.ofReal (|Real.log (h u)| / (Real.sqrt u * (1 + u)))) < ∞ := by
  have hsub_tot : (∫⁻ u in Set.Ioi (0 : ℝ), ENNReal.ofReal (h u)) ≤ 1 := by
    have h1 := hsub Set.univ
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h1
    simpa only [measure_univ] using h1
  have hxh_int : (∫⁻ x in Set.Ioi c, ENNReal.ofReal (2 * x * h (x ^ 2))) ≤ 1 := by
    have hcov := lintegral_image_eq_lintegral_abs_deriv_mul (f := fun x : ℝ ↦ x ^ 2)
      (f' := fun x : ℝ ↦ 2 * x) measurableSet_Ioi
      (fun x _ ↦ by simpa using (hasDerivAt_pow 2 x).hasDerivWithinAt)
      (injOn_sq_Ioi_zero.mono (Set.Ioi_subset_Ioi hc.le))
      (fun u ↦ ENNReal.ofReal (h u))
    rw [image_sq_Ioi hc.le] at hcov
    have heq : (∫⁻ x in Set.Ioi c, ENNReal.ofReal (2 * x * h (x ^ 2))) =
        ∫⁻ x in Set.Ioi c, ENNReal.ofReal |2 * x| * ENNReal.ofReal (h (x ^ 2)) := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
      have hx0 : 0 < x := hc.trans hx
      rw [abs_of_pos (by positivity), ENNReal.ofReal_mul (by positivity)]
    rw [heq, ← hcov]
    exact (lintegral_mono_set (Set.Ioi_subset_Ioi (sq_nonneg c))).trans hsub_tot
  have hlog_abs :
      (∫⁻ x in Set.Ioi c, ENNReal.ofReal (|Real.log (h (x ^ 2))| / (1 + x ^ 2))) < ∞ := by
    have hpt : ∀ x ∈ Set.Ioi c,
        ENNReal.ofReal (|Real.log (h (x ^ 2))| / (1 + x ^ 2)) ≤
          ENNReal.ofReal (2 * c)⁻¹ * ENNReal.ofReal (2 * x * h (x ^ 2)) +
            ENNReal.ofReal ((-Real.log (h (x ^ 2))) / (1 + x ^ 2)) := by
      intro x hx
      have hx_sq : x ^ 2 ∈ Set.Ioi (c ^ 2) := by
        rw [Set.mem_Ioi]; nlinarith [Set.mem_Ioi.mp hx]
      have hpos_x : 0 < h (x ^ 2) := hpos (x ^ 2) hx_sq
      have hlog_le : Real.log (h (x ^ 2)) ≤ h (x ^ 2) :=
        (Real.log_le_sub_one_of_pos hpos_x).trans (by linarith)
      have hpos_part : max 0 (Real.log (h (x ^ 2))) / (1 + x ^ 2) ≤
          (2 * c)⁻¹ * (2 * x * h (x ^ 2)) := by
        have h1 : max 0 (Real.log (h (x ^ 2))) ≤ h (x ^ 2) := max_le (hnn _) hlog_le
        have h2 : h (x ^ 2) / (1 + x ^ 2) ≤ h (x ^ 2) :=
          div_le_self (hnn _) (by linarith [sq_nonneg x])
        have h3 : h (x ^ 2) ≤ (2 * c)⁻¹ * (2 * x * h (x ^ 2)) := by
          have hcx : 1 ≤ (2 * c)⁻¹ * (2 * x) := by
            rw [← div_eq_inv_mul, one_le_div (by positivity)]
            linarith [Set.mem_Ioi.mp hx]
          calc h (x ^ 2) = 1 * h (x ^ 2) := (one_mul _).symm
            _ ≤ ((2 * c)⁻¹ * (2 * x)) * h (x ^ 2) := mul_le_mul_of_nonneg_right hcx (hnn _)
            _ = (2 * c)⁻¹ * (2 * x * h (x ^ 2)) := by ring
        exact (div_le_div_of_nonneg_right h1 (by positivity)).trans (h2.trans h3)
      have hneg_part : max 0 (-Real.log (h (x ^ 2))) / (1 + x ^ 2) =
          max 0 ((-Real.log (h (x ^ 2))) / (1 + x ^ 2)) := by
        have hden : 0 < 1 + x ^ 2 := by positivity
        by_cases hneg : 0 ≤ -Real.log (h (x ^ 2))
        · rw [max_eq_right hneg, max_eq_right (div_nonneg hneg hden.le)]
        · push Not at hneg
          rw [max_eq_left hneg.le, zero_div,
            max_eq_left (div_nonpos_of_nonpos_of_nonneg hneg.le hden.le)]
      have habs_eq : |Real.log (h (x ^ 2))| / (1 + x ^ 2) ≤
          (2 * c)⁻¹ * (2 * x * h (x ^ 2)) +
            max 0 ((-Real.log (h (x ^ 2))) / (1 + x ^ 2)) := by
        have habs_le : |Real.log (h (x ^ 2))| ≤
            max 0 (Real.log (h (x ^ 2))) + max 0 (-Real.log (h (x ^ 2))) := by
          rcases le_total 0 (Real.log (h (x ^ 2))) with h0 | h0
          · rw [abs_of_nonneg h0, max_eq_right h0]
            linarith [le_max_left 0 (-Real.log (h (x ^ 2)))]
          · rw [abs_of_nonpos h0, max_eq_right (neg_nonneg.mpr h0)]
            linarith [le_max_left 0 (Real.log (h (x ^ 2)))]
        calc |Real.log (h (x ^ 2))| / (1 + x ^ 2)
            ≤ (max 0 (Real.log (h (x ^ 2))) + max 0 (-Real.log (h (x ^ 2)))) / (1 + x ^ 2) :=
              div_le_div_of_nonneg_right habs_le (by positivity)
          _ = max 0 (Real.log (h (x ^ 2))) / (1 + x ^ 2) +
                max 0 (-Real.log (h (x ^ 2))) / (1 + x ^ 2) := add_div _ _ _
          _ ≤ (2 * c)⁻¹ * (2 * x * h (x ^ 2)) +
                max 0 ((-Real.log (h (x ^ 2))) / (1 + x ^ 2)) := by
              rw [hneg_part]; exact add_le_add_left hpos_part _
      calc ENNReal.ofReal (|Real.log (h (x ^ 2))| / (1 + x ^ 2))
          ≤ ENNReal.ofReal ((2 * c)⁻¹ * (2 * x * h (x ^ 2)) +
              max 0 ((-Real.log (h (x ^ 2))) / (1 + x ^ 2))) := ENNReal.ofReal_le_ofReal habs_eq
        _ = ENNReal.ofReal ((2 * c)⁻¹ * (2 * x * h (x ^ 2))) +
              ENNReal.ofReal (max 0 ((-Real.log (h (x ^ 2))) / (1 + x ^ 2))) :=
            ENNReal.ofReal_add (mul_nonneg (inv_nonneg.mpr (by positivity))
              (mul_nonneg (mul_nonneg zero_le_two (hc.trans hx).le) (hnn _)))
              (le_max_left _ _)
        _ = ENNReal.ofReal (2 * c)⁻¹ * ENNReal.ofReal (2 * x * h (x ^ 2)) +
              ENNReal.ofReal ((-Real.log (h (x ^ 2))) / (1 + x ^ 2)) := by
            rw [ENNReal.ofReal_mul (inv_nonneg.mpr (by positivity)), ofReal_max_zero_eq]
    have hm_core : Measurable (fun x : ℝ ↦ ENNReal.ofReal (2 * x * h (x ^ 2))) :=
      ((measurable_id.const_mul (2 : ℝ)).mul
        (hm.comp (measurable_id.pow_const 2))).ennreal_ofReal
    have hm1 : Measurable (fun x : ℝ ↦
        ENNReal.ofReal (2 * c)⁻¹ * ENNReal.ofReal (2 * x * h (x ^ 2))) :=
      hm_core.const_mul (ENNReal.ofReal (2 * c)⁻¹)
    have hsum_le :
        (∫⁻ x in Set.Ioi c, ENNReal.ofReal (|Real.log (h (x ^ 2))| / (1 + x ^ 2))) ≤
          ENNReal.ofReal (2 * c)⁻¹ * (∫⁻ x in Set.Ioi c, ENNReal.ofReal (2 * x * h (x ^ 2))) +
            ∫⁻ x in Set.Ioi c, ENNReal.ofReal ((-Real.log (h (x ^ 2))) / (1 + x ^ 2)) := by
      calc (∫⁻ x in Set.Ioi c, ENNReal.ofReal (|Real.log (h (x ^ 2))| / (1 + x ^ 2)))
          ≤ ∫⁻ x in Set.Ioi c,
              (ENNReal.ofReal (2 * c)⁻¹ * ENNReal.ofReal (2 * x * h (x ^ 2)) +
                ENNReal.ofReal ((-Real.log (h (x ^ 2))) / (1 + x ^ 2))) :=
            lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Ioi hpt)
        _ = (∫⁻ x in Set.Ioi c, ENNReal.ofReal (2 * c)⁻¹ * ENNReal.ofReal (2 * x * h (x ^ 2))) +
              ∫⁻ x in Set.Ioi c, ENNReal.ofReal ((-Real.log (h (x ^ 2))) / (1 + x ^ 2)) :=
            lintegral_add_left hm1 _
        _ = ENNReal.ofReal (2 * c)⁻¹ * (∫⁻ x in Set.Ioi c, ENNReal.ofReal (2 * x * h (x ^ 2))) +
              ∫⁻ x in Set.Ioi c, ENNReal.ofReal ((-Real.log (h (x ^ 2))) / (1 + x ^ 2)) := by
            rw [lintegral_const_mul _ hm_core]
    exact hsum_le.trans_lt (ENNReal.add_lt_top.mpr
      ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hxh_int.trans_lt ENNReal.one_lt_top), hlog⟩)
  have hmid : (∫⁻ u in Set.Ioc (c ^ 2) (c ^ 2 + 2), ENNReal.ofReal |Real.log (h u)|) < ∞ := by
    let b : ℝ := Real.sqrt (c ^ 2 + 2)
    have hb_pos : 0 < b := Real.sqrt_pos.mpr (by positivity)
    have hb_sq : b ^ 2 = c ^ 2 + 2 := Real.sq_sqrt (by positivity)
    have himg : (fun x : ℝ ↦ x ^ 2) '' Set.Ioc c b = Set.Ioc (c ^ 2) (c ^ 2 + 2) := by
      ext u
      simp only [Set.mem_image, Set.mem_Ioc]
      constructor
      · rintro ⟨x, ⟨hx1, hx2⟩, rfl⟩
        have hx0 : 0 < x := hc.trans hx1
        exact ⟨by nlinarith, by nlinarith [hb_sq]⟩
      · rintro ⟨hu1, hu2⟩
        have hu0 : 0 < u := lt_of_le_of_lt (sq_nonneg c) hu1
        refine ⟨Real.sqrt u, ⟨?_, ?_⟩, Real.sq_sqrt hu0.le⟩
        · rw [← Real.sqrt_sq hc.le]; exact Real.sqrt_lt_sqrt (sq_nonneg c) hu1
        · exact Real.sqrt_le_sqrt hu2
    have hcov := lintegral_image_eq_lintegral_abs_deriv_mul (s := Set.Ioc c b)
      (f := fun x : ℝ ↦ x ^ 2) (f' := fun x : ℝ ↦ 2 * x) measurableSet_Ioc
      (fun x _ ↦ by simpa using (hasDerivAt_pow 2 x).hasDerivWithinAt)
      (injOn_sq_Ioi_zero.mono (Set.Ioc_subset_Ioi_self.trans (Set.Ioi_subset_Ioi hc.le)))
      (fun u ↦ ENNReal.ofReal |Real.log (h u)|)
    rw [himg] at hcov
    let M : ℝ := 2 * b * (c ^ 2 + 3)
    have hpt : ∀ x ∈ Set.Ioc c b,
        ENNReal.ofReal |2 * x| * ENNReal.ofReal |Real.log (h (x ^ 2))| ≤
          ENNReal.ofReal M * ENNReal.ofReal (|Real.log (h (x ^ 2))| / (1 + x ^ 2)) := by
      intro x hx
      have hx0 : 0 < x := hc.trans hx.1
      have hxb : x ≤ b := hx.2
      have h1x : 1 + x ^ 2 ≤ c ^ 2 + 3 := by nlinarith [hb_sq]
      rw [abs_of_pos (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hfac : 2 * x * (1 + x ^ 2) ≤ M := by
        dsimp only [M]; nlinarith [hb_pos, hx0, hxb, h1x]
      calc 2 * x * |Real.log (h (x ^ 2))|
          = (2 * x * (1 + x ^ 2)) * (|Real.log (h (x ^ 2))| / (1 + x ^ 2)) := by
              field_simp [(by positivity : 0 < 1 + x ^ 2).ne']
        _ ≤ M * (|Real.log (h (x ^ 2))| / (1 + x ^ 2)) :=
            mul_le_mul_of_nonneg_right hfac (div_nonneg (abs_nonneg _) (by positivity))
    have hm_int : Measurable
        (fun x : ℝ ↦ ENNReal.ofReal (|Real.log (h (x ^ 2))| / (1 + x ^ 2))) :=
      ((continuous_abs.measurable.comp
        (Real.measurable_log.comp (hm.comp (measurable_id.pow_const 2)))).div
        (by fun_prop)).ennreal_ofReal
    calc (∫⁻ u in Set.Ioc (c ^ 2) (c ^ 2 + 2), ENNReal.ofReal |Real.log (h u)|)
        = ∫⁻ x in Set.Ioc c b, ENNReal.ofReal |2 * x| * ENNReal.ofReal |Real.log (h (x ^ 2))| :=
          hcov
      _ ≤ ∫⁻ x in Set.Ioc c b,
            ENNReal.ofReal M * ENNReal.ofReal (|Real.log (h (x ^ 2))| / (1 + x ^ 2)) :=
          lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Ioc hpt)
      _ = ENNReal.ofReal M *
            ∫⁻ x in Set.Ioc c b, ENNReal.ofReal (|Real.log (h (x ^ 2))| / (1 + x ^ 2)) :=
          lintegral_const_mul _ hm_int
      _ ≤ ENNReal.ofReal M *
            ∫⁻ x in Set.Ioi c, ENNReal.ofReal (|Real.log (h (x ^ 2))| / (1 + x ^ 2)) :=
          mul_le_mul_of_nonneg_left (lintegral_mono_set Set.Ioc_subset_Ioi_self) (by positivity)
      _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hlog_abs
  have htail : (∫⁻ u in Set.Ioi (c ^ 2 + 2),
      ENNReal.ofReal (|Real.log (h u)| / (Real.sqrt u * (1 + u)))) < ∞ := by
    let b : ℝ := Real.sqrt (c ^ 2 + 2)
    have hb_pos : 0 < b := Real.sqrt_pos.mpr (by positivity)
    have hb_sq : b ^ 2 = c ^ 2 + 2 := Real.sq_sqrt (by positivity)
    have hcb : c ≤ b := by
      rw [← Real.sqrt_sq hc.le]; exact Real.sqrt_le_sqrt (by linarith)
    have himg : (fun x : ℝ ↦ x ^ 2) '' Set.Ioi b = Set.Ioi (c ^ 2 + 2) := by
      rw [image_sq_Ioi hb_pos.le, hb_sq]
    have hcov := lintegral_image_eq_lintegral_abs_deriv_mul (f := fun x : ℝ ↦ x ^ 2)
      (f' := fun x : ℝ ↦ 2 * x) measurableSet_Ioi
      (fun x _ ↦ by simpa using (hasDerivAt_pow 2 x).hasDerivWithinAt)
      (injOn_sq_Ioi_zero.mono (Set.Ioi_subset_Ioi hb_pos.le))
      (fun u ↦ ENNReal.ofReal (|Real.log (h u)| / (Real.sqrt u * (1 + u))))
    rw [himg] at hcov
    have hm_int : Measurable
        (fun x : ℝ ↦ ENNReal.ofReal (|Real.log (h (x ^ 2))| / (1 + x ^ 2))) :=
      ((continuous_abs.measurable.comp
        (Real.measurable_log.comp (hm.comp (measurable_id.pow_const 2)))).div
        (by fun_prop)).ennreal_ofReal
    have heq : ∫⁻ x in Set.Ioi b, ENNReal.ofReal |2 * x| *
          ENNReal.ofReal (|Real.log (h (x ^ 2))| / (Real.sqrt (x ^ 2) * (1 + x ^ 2))) =
        ENNReal.ofReal 2 *
          ∫⁻ x in Set.Ioi b, ENNReal.ofReal (|Real.log (h (x ^ 2))| / (1 + x ^ 2)) := by
      rw [← lintegral_const_mul _ hm_int]
      refine setLIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
      have hx0 : 0 < x := hb_pos.trans hx
      rw [abs_of_pos (by positivity), Real.sqrt_sq hx0.le, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      field_simp [hx0.ne']
    rw [hcov, heq]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      ((lintegral_mono_set (Set.Ioi_subset_Ioi hcb)).trans_lt hlog_abs)
  exact ⟨hlog_abs, hmid, htail⟩

private lemma exists_shift_log_integrable_of_krein_halfLine
    {μ : ProbabilityMeasure ℝ} {h : ℝ → ℝ} (hm : Measurable h) (hnn : ∀ x, 0 ≤ h x)
    (hsub : (volume.restrict (Set.Ioi 0)).withDensity (fun x ↦ ENNReal.ofReal (h x)) ≤
      (μ : Measure ℝ))
    {c : ℝ} (hc : 0 < c) (hpos : ∀ x ∈ Set.Ioi (c ^ 2), 0 < h x)
    (hlog : (∫⁻ x in Set.Ioi c, ENNReal.ofReal ((-Real.log (h (x ^ 2))) / (1 + x ^ 2))) < ∞) :
    ∃ a ∈ Set.Ioo (c ^ 2) (c ^ 2 + 1),
      Integrable (fun t : ℝ ↦ Real.log (h (a + t ^ 2)) / (1 + t ^ 2)) volume ∧
      Integrable (fun t : ℝ ↦ |Real.log (h (a + t ^ 2))| / (1 + t ^ 2)) volume := by
  obtain ⟨_, hmid, htail⟩ := halfLine_log_bounds hm hnn hsub hc hpos hlog
  let K : ℝ → ℝ≥0∞ := fun u ↦ ∫⁻ t in Set.Ioi (0 : ℝ),
    if c ^ 2 + t ^ 2 < u ∧ u < c ^ 2 + 1 + t ^ 2 then ENNReal.ofReal (1 + t ^ 2)⁻¹ else 0
  let C₁ : ℝ := Real.sqrt 2 * Real.sqrt ((c ^ 2 + 3) / 2) * ((c ^ 2 + 3) / 2)
  have hC₁_nn : 0 ≤ C₁ := by positivity
  have hK_mid : ∀ u ∈ Set.Ioc (c ^ 2) (c ^ 2 + 2), K u ≤ ENNReal.ofReal (Real.sqrt 2) := by
    intro u hu
    let T : Set ℝ := Set.Ioo 0 (Real.sqrt 2)
    have hpt : ∀ t ∈ Set.Ioi (0 : ℝ),
        (if c ^ 2 + t ^ 2 < u ∧ u < c ^ 2 + 1 + t ^ 2 then ENNReal.ofReal (1 + t ^ 2)⁻¹ else 0) ≤
          T.indicator (fun _ ↦ (1 : ℝ≥0∞)) t := by
      intro t ht
      split_ifs with hcond
      · have ht2 : t ^ 2 < 2 := by linarith [hu.2, hcond.1]
        have ht_mem : t ∈ T := ⟨ht, by
          rw [← Real.sqrt_sq (Set.mem_Ioi.mp ht).le]; exact Real.sqrt_lt_sqrt (sq_nonneg t) ht2⟩
        rw [Set.indicator_of_mem ht_mem]
        exact ENNReal.ofReal_le_one.mpr (inv_le_one_of_one_le₀ (by linarith [sq_nonneg t]))
      · exact by positivity
    calc K u ≤ ∫⁻ t in Set.Ioi (0 : ℝ), T.indicator (fun _ ↦ (1 : ℝ≥0∞)) t :=
          lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Ioi hpt)
      _ ≤ ∫⁻ t : ℝ, T.indicator (fun _ ↦ (1 : ℝ≥0∞)) t :=
          setLIntegral_le_lintegral (Set.Ioi (0 : ℝ)) _
      _ = volume T := by rw [lintegral_indicator measurableSet_Ioo, setLIntegral_one]
      _ = ENNReal.ofReal (Real.sqrt 2) := by rw [Real.volume_Ioo, sub_zero]
  have hK_tail : ∀ u ∈ Set.Ioi (c ^ 2 + 2),
      K u ≤ ENNReal.ofReal (C₁ / (Real.sqrt u * (1 + u))) := by
    intro u hu
    have hu_gt : c ^ 2 + 2 < u := hu
    let A : ℝ := u - c ^ 2 - 1
    let B : ℝ := u - c ^ 2
    have hA_gt : 1 < A := by dsimp [A]; linarith
    have hB_gt : 2 < B := by dsimp [B]; linarith
    let T : Set ℝ := Set.Ioo (Real.sqrt A) (Real.sqrt B)
    have hpt : ∀ t ∈ Set.Ioi (0 : ℝ),
        (if c ^ 2 + t ^ 2 < u ∧ u < c ^ 2 + 1 + t ^ 2 then ENNReal.ofReal (1 + t ^ 2)⁻¹ else 0) ≤
          T.indicator (fun _ ↦ ENNReal.ofReal B⁻¹) t := by
      intro t ht
      split_ifs with hcond
      · have ht_lo : Real.sqrt A < t := by
          rw [← Real.sqrt_sq (Set.mem_Ioi.mp ht).le]
          exact Real.sqrt_lt_sqrt (by positivity) (by dsimp [A]; linarith [hcond.2])
        have ht_hi : t < Real.sqrt B := by
          rw [← Real.sqrt_sq (Set.mem_Ioi.mp ht).le]
          exact Real.sqrt_lt_sqrt (sq_nonneg t) (by dsimp [B]; linarith [hcond.1])
        rw [Set.indicator_of_mem (show t ∈ T from ⟨ht_lo, ht_hi⟩)]
        refine ENNReal.ofReal_le_ofReal (inv_anti₀ (by positivity) ?_)
        dsimp [B]; linarith [hcond.2]
      · exact by positivity
    have hle1 : K u ≤ ENNReal.ofReal ((Real.sqrt B - Real.sqrt A) * B⁻¹) := by
      calc K u ≤ ∫⁻ t in Set.Ioi (0 : ℝ), T.indicator (fun _ ↦ ENNReal.ofReal B⁻¹) t :=
            lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Ioi hpt)
        _ ≤ ∫⁻ t : ℝ, T.indicator (fun _ ↦ ENNReal.ofReal B⁻¹) t :=
            setLIntegral_le_lintegral (Set.Ioi (0 : ℝ)) _
        _ = ENNReal.ofReal B⁻¹ * volume T := by
            rw [lintegral_indicator measurableSet_Ioo, setLIntegral_const]
        _ = ENNReal.ofReal B⁻¹ * ENNReal.ofReal (Real.sqrt B - Real.sqrt A) := by
            rw [Real.volume_Ioo]
        _ = ENNReal.ofReal ((Real.sqrt B - Real.sqrt A) * B⁻¹) := by
            rw [mul_comm, ← ENNReal.ofReal_mul (sub_nonneg.mpr
              (Real.sqrt_le_sqrt (by dsimp [A, B]; linarith)))]
    refine hle1.trans (ENNReal.ofReal_le_ofReal ?_)
    have hdiff : Real.sqrt B - Real.sqrt A ≤ Real.sqrt 2 / Real.sqrt B := by
      have hsq_diff : (Real.sqrt B - Real.sqrt A) * (Real.sqrt B + Real.sqrt A) = 1 := by
        calc (Real.sqrt B - Real.sqrt A) * (Real.sqrt B + Real.sqrt A)
            = Real.sqrt B ^ 2 - Real.sqrt A ^ 2 := by ring
          _ = B - A := by rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
          _ = 1 := by dsimp [A, B]; ring
      have h1 : Real.sqrt B - Real.sqrt A = (Real.sqrt B + Real.sqrt A)⁻¹ :=
        eq_inv_of_mul_eq_one_left hsq_diff
      have h2 : (Real.sqrt B + Real.sqrt A)⁻¹ ≤ (Real.sqrt A)⁻¹ :=
        inv_anti₀ (Real.sqrt_pos.mpr (by positivity)) (by linarith [Real.sqrt_nonneg B])
      have hBA : B / 2 ≤ A := by dsimp [A, B]; linarith
      have h3 : (Real.sqrt A)⁻¹ ≤ (Real.sqrt (B / 2))⁻¹ :=
        inv_anti₀ (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_le_sqrt hBA)
      have h4 : (Real.sqrt (B / 2))⁻¹ = Real.sqrt 2 / Real.sqrt B := by
        rw [Real.sqrt_div (by positivity), inv_div]
      exact h1 ▸ h2.trans (h3.trans_eq h4)
    have hB_cmp : 1 + u ≤ ((c ^ 2 + 3) / 2) * B := by
      have hid : ((c ^ 2 + 3) / 2) * B - (1 + u) = ((c ^ 2 + 1) / 2) * (u - (c ^ 2 + 2)) := by
        dsimp [B]; ring
      nlinarith [sq_nonneg c]
    have hu_cmp : u ≤ ((c ^ 2 + 3) / 2) * B := by linarith
    have hu0 : 0 < u := lt_of_le_of_lt (by positivity) hu_gt
    have hinv_B : B⁻¹ ≤ ((c ^ 2 + 3) / 2) * (1 + u)⁻¹ := by
      rw [inv_le_iff_one_le_mul₀ (by positivity)]
      calc 1 = (1 + u) * (1 + u)⁻¹ := (mul_inv_cancel₀ (by positivity)).symm
        _ ≤ (((c ^ 2 + 3) / 2) * B) * (1 + u)⁻¹ :=
            mul_le_mul_of_nonneg_right hB_cmp (by positivity)
        _ = ((c ^ 2 + 3) / 2) * (1 + u)⁻¹ * B := by ring
    have hinv_sqrt : (Real.sqrt B)⁻¹ ≤ Real.sqrt ((c ^ 2 + 3) / 2) * (Real.sqrt u)⁻¹ := by
      have hsq_u : Real.sqrt u ≤ Real.sqrt ((c ^ 2 + 3) / 2) * Real.sqrt B := by
        rw [← Real.sqrt_mul (by positivity)]
        exact Real.sqrt_le_sqrt hu_cmp
      rw [inv_le_iff_one_le_mul₀ (Real.sqrt_pos.mpr (by positivity))]
      calc 1 = Real.sqrt u * (Real.sqrt u)⁻¹ :=
            (mul_inv_cancel₀ (Real.sqrt_pos.mpr hu0).ne').symm
        _ ≤ (Real.sqrt ((c ^ 2 + 3) / 2) * Real.sqrt B) * (Real.sqrt u)⁻¹ :=
            mul_le_mul_of_nonneg_right hsq_u (by positivity)
        _ = Real.sqrt ((c ^ 2 + 3) / 2) * (Real.sqrt u)⁻¹ * Real.sqrt B := by ring
    calc (Real.sqrt B - Real.sqrt A) * B⁻¹
        ≤ (Real.sqrt 2 / Real.sqrt B) * B⁻¹ := mul_le_mul_of_nonneg_right hdiff (by positivity)
      _ = Real.sqrt 2 * (Real.sqrt B)⁻¹ * B⁻¹ := by ring
      _ ≤ Real.sqrt 2 * (Real.sqrt ((c ^ 2 + 3) / 2) * (Real.sqrt u)⁻¹) *
            (((c ^ 2 + 3) / 2) * (1 + u)⁻¹) := by gcongr
      _ = C₁ / (Real.sqrt u * (1 + u)) := by
          dsimp [C₁]
          simp only [div_eq_mul_inv, mul_inv_rev]
          ring
  have hu_tot : (∫⁻ u in Set.Ioi (c ^ 2), ENNReal.ofReal |Real.log (h u)| * K u) < ∞ := by
    have hunion : Set.Ioi (c ^ 2) = Set.Ioc (c ^ 2) (c ^ 2 + 2) ∪ Set.Ioi (c ^ 2 + 2) := by
      ext u; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
      constructor
      · intro h
        rcases le_or_gt u (c ^ 2 + 2) with hle | hgt
        · exact Or.inl ⟨h, hle⟩
        · exact Or.inr hgt
      · rintro (⟨h1, _⟩ | h2)
        · exact h1
        · linarith
    have hsplit : (∫⁻ u in Set.Ioi (c ^ 2), ENNReal.ofReal |Real.log (h u)| * K u) ≤
        (∫⁻ u in Set.Ioc (c ^ 2) (c ^ 2 + 2), ENNReal.ofReal |Real.log (h u)| * K u) +
          (∫⁻ u in Set.Ioi (c ^ 2 + 2), ENNReal.ofReal |Real.log (h u)| * K u) := by
      rw [hunion]
      exact lintegral_union_le _ _ _
    have h1 : (∫⁻ u in Set.Ioc (c ^ 2) (c ^ 2 + 2),
        ENNReal.ofReal |Real.log (h u)| * K u) < ∞ := by
      have hm_u : Measurable (fun u : ℝ ↦ ENNReal.ofReal |Real.log (h u)|) :=
        (continuous_abs.measurable.comp (Real.measurable_log.comp hm)).ennreal_ofReal
      calc (∫⁻ u in Set.Ioc (c ^ 2) (c ^ 2 + 2), ENNReal.ofReal |Real.log (h u)| * K u)
          ≤ ∫⁻ u in Set.Ioc (c ^ 2) (c ^ 2 + 2),
              ENNReal.ofReal |Real.log (h u)| * ENNReal.ofReal (Real.sqrt 2) :=
            lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Ioc
              fun u hu ↦ mul_le_mul_of_nonneg_left (hK_mid u hu) (by positivity))
        _ = ENNReal.ofReal (Real.sqrt 2) *
              ∫⁻ u in Set.Ioc (c ^ 2) (c ^ 2 + 2), ENNReal.ofReal |Real.log (h u)| := by
            simp_rw [mul_comm _ (ENNReal.ofReal (Real.sqrt 2))]
            exact lintegral_const_mul _ hm_u
        _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hmid
    have h2 : (∫⁻ u in Set.Ioi (c ^ 2 + 2), ENNReal.ofReal |Real.log (h u)| * K u) < ∞ := by
      have hm_u : Measurable
          (fun u : ℝ ↦ ENNReal.ofReal (|Real.log (h u)| / (Real.sqrt u * (1 + u)))) :=
        ((continuous_abs.measurable.comp (Real.measurable_log.comp hm)).div
          ((Real.continuous_sqrt.measurable).mul (by fun_prop))).ennreal_ofReal
      have hpt : ∀ u ∈ Set.Ioi (c ^ 2 + 2), ENNReal.ofReal |Real.log (h u)| * K u ≤
          ENNReal.ofReal C₁ *
            ENNReal.ofReal (|Real.log (h u)| / (Real.sqrt u * (1 + u))) := by
        intro u hu
        refine (mul_le_mul_of_nonneg_left (hK_tail u hu) (by positivity)).trans_eq ?_
        rw [← ENNReal.ofReal_mul (abs_nonneg _), ← ENNReal.ofReal_mul hC₁_nn]
        congr 1; ring
      calc (∫⁻ u in Set.Ioi (c ^ 2 + 2), ENNReal.ofReal |Real.log (h u)| * K u)
          ≤ ∫⁻ u in Set.Ioi (c ^ 2 + 2),
              ENNReal.ofReal C₁ *
                ENNReal.ofReal (|Real.log (h u)| / (Real.sqrt u * (1 + u))) :=
            lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Ioi hpt)
        _ = ENNReal.ofReal C₁ * ∫⁻ u in Set.Ioi (c ^ 2 + 2),
              ENNReal.ofReal (|Real.log (h u)| / (Real.sqrt u * (1 + u))) :=
            lintegral_const_mul _ hm_u
        _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top htail
    exact hsplit.trans_lt (ENNReal.add_lt_top.mpr ⟨h1, h2⟩)
  let F₁ : ℝ → ℝ → ℝ≥0∞ := fun a t ↦ ENNReal.ofReal (|Real.log (h (a + t ^ 2))| / (1 + t ^ 2))
  have hF₁_meas : Measurable (Function.uncurry F₁) :=
    ((continuous_abs.measurable.comp (Real.measurable_log.comp (hm.comp
      (measurable_fst.add (measurable_snd.pow_const 2))))).div (by fun_prop)).ennreal_ofReal
  let F₂ : ℝ → ℝ → ℝ≥0∞ := fun t u ↦
    if c ^ 2 + t ^ 2 < u ∧ u < c ^ 2 + 1 + t ^ 2 then
      ENNReal.ofReal (1 + t ^ 2)⁻¹ * ENNReal.ofReal |Real.log (h u)| else 0
  have hF₂_meas : Measurable (Function.uncurry F₂) := by
    have hset : MeasurableSet
        {p : ℝ × ℝ | c ^ 2 + p.1 ^ 2 < p.2 ∧ p.2 < c ^ 2 + 1 + p.1 ^ 2} :=
      (measurableSet_lt (measurable_const.add (measurable_fst.pow_const 2)) measurable_snd).inter
        (measurableSet_lt measurable_snd (measurable_const.add (measurable_fst.pow_const 2)))
    have hprod : Measurable (fun p : ℝ × ℝ ↦
        ENNReal.ofReal (1 + p.1 ^ 2)⁻¹ * ENNReal.ofReal |Real.log (h p.2)|) :=
      ((by fun_prop : Measurable fun p : ℝ × ℝ ↦ (1 + p.1 ^ 2)⁻¹).ennreal_ofReal).mul
        ((continuous_abs.measurable.comp (Real.measurable_log.comp
          (hm.comp measurable_snd))).ennreal_ofReal)
    exact Measurable.ite hset hprod measurable_const
  have hswap1 := lintegral_lintegral_swap (μ := volume.restrict (Set.Ioo (c ^ 2) (c ^ 2 + 1)))
    (ν := volume.restrict (Set.Ioi (0 : ℝ))) hF₁_meas.aemeasurable
  have hswap2 := lintegral_lintegral_swap (μ := volume.restrict (Set.Ioi (0 : ℝ)))
    (ν := volume.restrict (Set.Ioi (c ^ 2))) hF₂_meas.aemeasurable
  have hinner_t : ∀ t ∈ Set.Ioi (0 : ℝ),
      (∫⁻ a in Set.Ioo (c ^ 2) (c ^ 2 + 1), F₁ a t) = ∫⁻ u in Set.Ioi (c ^ 2), F₂ t u := by
    intro t _
    have hm_a : Measurable (fun a : ℝ ↦ ENNReal.ofReal |Real.log (h (a + t ^ 2))|) :=
      (continuous_abs.measurable.comp (Real.measurable_log.comp
        (hm.comp (measurable_id.add_const (t ^ 2))))).ennreal_ofReal
    have hpull : (∫⁻ a in Set.Ioo (c ^ 2) (c ^ 2 + 1), F₁ a t) =
        ENNReal.ofReal (1 + t ^ 2)⁻¹ *
          ∫⁻ a in Set.Ioo (c ^ 2) (c ^ 2 + 1), ENNReal.ofReal |Real.log (h (a + t ^ 2))| := by
      rw [← lintegral_const_mul _ hm_a]
      refine setLIntegral_congr_fun measurableSet_Ioo fun a _ ↦ ?_
      dsimp only [F₁]
      rw [div_eq_inv_mul, ENNReal.ofReal_mul (by positivity)]
    have himg : (fun a : ℝ ↦ a + t ^ 2) '' Set.Ioo (c ^ 2) (c ^ 2 + 1) =
        Set.Ioo (c ^ 2 + t ^ 2) (c ^ 2 + 1 + t ^ 2) := by
      ext u; simp only [Set.mem_image, Set.mem_Ioo]
      exact ⟨by rintro ⟨a, ⟨h1, h2⟩, rfl⟩; exact ⟨by linarith, by linarith⟩,
        fun ⟨h1, h2⟩ ↦ ⟨u - t ^ 2, ⟨by linarith, by linarith⟩, by ring⟩⟩
    have hcov := lintegral_image_eq_lintegral_abs_deriv_mul
      (s := Set.Ioo (c ^ 2) (c ^ 2 + 1)) (f := fun a : ℝ ↦ a + t ^ 2)
      (f' := fun _ ↦ (1 : ℝ)) measurableSet_Ioo
      (fun a _ ↦ ((hasDerivAt_id a).add_const (t ^ 2)).hasDerivWithinAt)
      (fun x _ y _ hxy ↦ by linarith)
      (fun u ↦ ENNReal.ofReal |Real.log (h u)|)
    rw [himg] at hcov
    have h1eq : (∫⁻ a in Set.Ioo (c ^ 2) (c ^ 2 + 1), ENNReal.ofReal |Real.log (h (a + t ^ 2))|) =
        ∫⁻ u in Set.Ioo (c ^ 2 + t ^ 2) (c ^ 2 + 1 + t ^ 2), ENNReal.ofReal |Real.log (h u)| := by
      rw [hcov]
      refine setLIntegral_congr_fun measurableSet_Ioo fun a _ ↦ ?_
      simp only [abs_one, ENNReal.ofReal_one, one_mul]
    have hsub_u : Set.Ioo (c ^ 2 + t ^ 2) (c ^ 2 + 1 + t ^ 2) ⊆ Set.Ioi (c ^ 2) := by
      intro u hu
      exact lt_of_le_of_lt (by linarith [sq_nonneg t]) hu.1
    have h2eq : (∫⁻ u in Set.Ioo (c ^ 2 + t ^ 2) (c ^ 2 + 1 + t ^ 2),
          ENNReal.ofReal |Real.log (h u)|) =
        ∫⁻ u in Set.Ioi (c ^ 2),
          (if c ^ 2 + t ^ 2 < u ∧ u < c ^ 2 + 1 + t ^ 2 then
            ENNReal.ofReal |Real.log (h u)| else 0) := by
      rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioi]
      refine lintegral_congr fun u ↦ ?_
      by_cases hu : u ∈ Set.Ioo (c ^ 2 + t ^ 2) (c ^ 2 + 1 + t ^ 2)
      · have hu2 : u ∈ Set.Ioi (c ^ 2) := hsub_u hu
        rw [Set.indicator_of_mem hu, Set.indicator_of_mem hu2]
        simp only [Set.mem_Ioo] at hu
        simp [hu]
      · rw [Set.indicator_of_notMem hu]
        by_cases hu2 : u ∈ Set.Ioi (c ^ 2)
        · rw [Set.indicator_of_mem hu2]
          simp only [Set.mem_Ioo] at hu
          simp [hu]
        · rw [Set.indicator_of_notMem hu2]
    have hm_u : Measurable (fun u : ℝ ↦ if c ^ 2 + t ^ 2 < u ∧ u < c ^ 2 + 1 + t ^ 2 then
        ENNReal.ofReal |Real.log (h u)| else 0) :=
      Measurable.ite
        ((measurableSet_lt measurable_const measurable_id).inter
          (measurableSet_lt measurable_id measurable_const))
        ((continuous_abs.measurable.comp (Real.measurable_log.comp hm)).ennreal_ofReal)
        measurable_const
    rw [hpull, h1eq, h2eq, ← lintegral_const_mul _ hm_u]
    refine setLIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    dsimp only [F₂]
    split_ifs <;> simp
  have hinner_u : ∀ u : ℝ,
      (∫⁻ t in Set.Ioi (0 : ℝ), F₂ t u) = ENNReal.ofReal |Real.log (h u)| * K u := by
    intro u
    have hm_t : Measurable (fun t : ℝ ↦
        if c ^ 2 + t ^ 2 < u ∧ u < c ^ 2 + 1 + t ^ 2 then
          ENNReal.ofReal (1 + t ^ 2)⁻¹ else 0) :=
      Measurable.ite
        ((measurableSet_lt (measurable_const.add (measurable_id.pow_const 2))
            measurable_const).inter
          (measurableSet_lt measurable_const
            (measurable_const.add (measurable_id.pow_const 2))))
        ((by fun_prop : Measurable fun t : ℝ ↦ (1 + t ^ 2)⁻¹).ennreal_ofReal) measurable_const
    dsimp only [K]
    rw [← lintegral_const_mul _ hm_t]
    refine setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    dsimp only [F₂]
    split_ifs with hc1 <;> [ring; simp]
  have hdouble :
      (∫⁻ a in Set.Ioo (c ^ 2) (c ^ 2 + 1), ∫⁻ t in Set.Ioi (0 : ℝ), F₁ a t) < ∞ := by
    rw [hswap1]
    have heq1 : (∫⁻ t in Set.Ioi (0 : ℝ), ∫⁻ a in Set.Ioo (c ^ 2) (c ^ 2 + 1), F₁ a t) =
        ∫⁻ t in Set.Ioi (0 : ℝ), ∫⁻ u in Set.Ioi (c ^ 2), F₂ t u :=
      setLIntegral_congr_fun measurableSet_Ioi hinner_t
    rw [heq1, hswap2]
    have heq2 : (∫⁻ u in Set.Ioi (c ^ 2), ∫⁻ t in Set.Ioi (0 : ℝ), F₂ t u) =
        ∫⁻ u in Set.Ioi (c ^ 2), ENNReal.ofReal |Real.log (h u)| * K u :=
      setLIntegral_congr_fun measurableSet_Ioi fun u _ ↦ hinner_u u
    rwa [heq2]
  have hae_fin : ∀ᵐ a ∂(volume.restrict (Set.Ioo (c ^ 2) (c ^ 2 + 1))),
      (∫⁻ t in Set.Ioi (0 : ℝ), F₁ a t) < ∞ :=
    ae_lt_top (hF₁_meas.lintegral_prod_right) hdouble.ne
  have : NeZero (volume.restrict (Set.Ioo (c ^ 2) (c ^ 2 + 1))) := ⟨by simp⟩
  obtain ⟨a, ha_mem, ha_fin⟩ := ((ae_restrict_mem measurableSet_Ioo).and hae_fin).exists
  have habs_meas : Measurable (fun t : ℝ ↦ |Real.log (h (a + t ^ 2))| / (1 + t ^ 2)) :=
    ((continuous_abs.measurable.comp (Real.measurable_log.comp
      (hm.comp (measurable_const.add (measurable_id.pow_const 2))))).div (by fun_prop))
  have h_meas : Measurable (fun t : ℝ ↦ Real.log (h (a + t ^ 2)) / (1 + t ^ 2)) :=
    (Real.measurable_log.comp (hm.comp (measurable_const.add
      (measurable_id.pow_const 2)))).div (by fun_prop)
  have habs_int_Ioi : IntegrableOn (fun t : ℝ ↦ |Real.log (h (a + t ^ 2))| / (1 + t ^ 2))
      (Set.Ioi (0 : ℝ)) volume := by
    refine integrable_of_lintegral_ofReal_lt_top habs_meas
      (fun t ↦ div_nonneg (abs_nonneg _) (by positivity)) ?_
    exact ha_fin.trans_eq' (setLIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ rfl)
  have habs_int_Iic : IntegrableOn (fun t : ℝ ↦ |Real.log (h (a + t ^ 2))| / (1 + t ^ 2))
      (Set.Iic (0 : ℝ)) volume := by
    have hIio : IntegrableOn (fun t : ℝ ↦ |Real.log (h (a + t ^ 2))| / (1 + t ^ 2))
        (Set.Iio (0 : ℝ)) volume := by
      have hcomp : IntegrableOn (fun t : ℝ ↦ |Real.log (h (a + (-t) ^ 2))| / (1 + (-t) ^ 2))
          (Set.Ioi (0 : ℝ)) volume := by
        simpa only [neg_sq] using habs_int_Ioi
      have hcov' := (integrableOn_image_iff_integrableOn_abs_deriv_smul (s := Set.Ioi (0 : ℝ))
        (f := fun t : ℝ ↦ -t) (f' := fun _ ↦ (-1 : ℝ)) measurableSet_Ioi
        (fun t _ ↦ (hasDerivAt_neg t).hasDerivWithinAt)
        (fun x _ y _ hxy ↦ by linarith)
        (fun t : ℝ ↦ |Real.log (h (a + t ^ 2))| / (1 + t ^ 2))).mpr
      rw [show (fun t : ℝ ↦ -t) '' Set.Ioi (0 : ℝ) = Set.Iio (0 : ℝ) from by
        ext t; simp only [Set.mem_image, Set.mem_Ioi, Set.mem_Iio]
        exact ⟨by rintro ⟨x, hx, rfl⟩; linarith, fun ht ↦ ⟨-t, by linarith, neg_neg t⟩⟩] at hcov'
      exact hcov' (by simpa only [abs_neg, abs_one, one_smul] using hcomp)
    exact hIio.congr_set_ae Iio_ae_eq_Iic.symm
  have habs_int : Integrable (fun t : ℝ ↦ |Real.log (h (a + t ^ 2))| / (1 + t ^ 2)) volume := by
    rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
    exact habs_int_Iic.union habs_int_Ioi
  have h_int : Integrable (fun t : ℝ ↦ Real.log (h (a + t ^ 2)) / (1 + t ^ 2)) volume := by
    refine habs_int.mono' h_meas.aestronglyMeasurable (Filter.Eventually.of_forall fun t ↦ ?_)
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < 1 + t ^ 2)]
  exact ⟨a, ha_mem, h_int, habs_int⟩

private lemma integral_quarter_exp_neg_sqrt_abs_eq_one :
    ∫ x : ℝ, (4 : ℝ)⁻¹ * Real.exp (-Real.sqrt |x|) = 1 := by
  have hint : Integrable (fun x : ℝ ↦ Real.exp (-Real.sqrt |x|)) volume := by
    simpa only [pow_zero, one_mul, neg_one_mul] using
      integrable_abs_pow_mul_exp_neg_sqrt one_pos 0
  have heven : ∀ x : ℝ, Real.exp (-Real.sqrt |-x|) = Real.exp (-Real.sqrt |x|) := fun x ↦ by
    rw [abs_neg]
  have htwo := integral_eq_two_mul_integral_Ioi_of_even hint heven
  have hcov := integral_image_eq_integral_abs_deriv_smul (f := fun t : ℝ ↦ t ^ 2)
    (f' := fun t : ℝ ↦ 2 * t) measurableSet_Ioi
    (fun t _ ↦ by simpa using (hasDerivAt_pow 2 t).hasDerivWithinAt)
    injOn_sq_Ioi_zero (fun x : ℝ ↦ Real.exp (-Real.sqrt |x|))
  rw [image_sq_Ioi le_rfl] at hcov
  have hIoi_eq : (∫ x in Set.Ioi (0 : ℝ), Real.exp (-Real.sqrt |x|)) =
      2 * ∫ t in Set.Ioi (0 : ℝ), t * Real.exp (-t) := by
    have hr : (∫ t in Set.Ioi (0 : ℝ), |2 * t| • Real.exp (-Real.sqrt |t ^ 2|)) =
        ∫ t in Set.Ioi (0 : ℝ), 2 * (t * Real.exp (-t)) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
      have ht0 : 0 < t := ht
      rw [abs_of_pos (by positivity), smul_eq_mul, abs_of_nonneg (sq_nonneg t),
        Real.sqrt_sq ht0.le]
      ring
    rw [show (0 : ℝ) ^ 2 = 0 by norm_num] at hcov
    rw [hcov, hr, integral_const_mul]
  have hF_deriv : ∀ t : ℝ,
      HasDerivAt (fun s : ℝ ↦ -(s + 1) * Real.exp (-s)) (t * Real.exp (-t)) t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ -(s + 1)) (-1) t :=
      ((hasDerivAt_id t).add_const 1).neg
    have h2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
      simpa using (hasDerivAt_neg t).exp
    refine (h1.mul h2).congr_deriv ?_
    ring
  have hF_tend : Tendsto (fun s : ℝ ↦ -(s + 1) * Real.exp (-s)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun s : ℝ ↦ s * Real.exp (-s)) atTop (𝓝 0) := by
      simpa only [pow_one] using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
    have h2 : Tendsto (fun s : ℝ ↦ Real.exp (-s)) atTop (𝓝 0) := by
      simpa only [pow_zero, one_mul] using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0
    have heq : (fun s : ℝ ↦ -(s + 1) * Real.exp (-s)) =
        fun s : ℝ ↦ -(s * Real.exp (-s) + Real.exp (-s)) := funext fun s ↦ by ring
    rw [heq]
    simpa only [add_zero, neg_zero] using (h1.add h2).neg
  have hte : ∫ t in Set.Ioi (0 : ℝ), t * Real.exp (-t) = 1 := by
    have h := integral_Ioi_of_hasDerivAt_of_nonneg' (a := (0 : ℝ))
      (fun t _ ↦ hF_deriv t) (fun t ht ↦ mul_nonneg (Set.mem_Ioi.mp ht).le (Real.exp_pos _).le)
      hF_tend
    simpa only [zero_add, neg_zero, Real.exp_zero, mul_one, sub_neg_eq_add] using h
  rw [integral_const_mul, htwo, hIoi_eq, hte]
  norm_num

end Helpers

section MainTheorems

/-- **Full-line Krein moment-indeterminacy criterion**: if a Borel probability measure `μ` on `ℝ`
with all finite moments dominates a nonzero Lebesgue-absolutely-continuous measure `h(x) dx` whose
density `h` is strictly positive everywhere and satisfies
`∫⁻ x, ENNReal.ofReal (-Real.log (h x) / (1 + x ^ 2)) < ∞`, then there exists a distinct Borel
probability measure `ν ≠ μ` on `ℝ` having identical moments of every order. -/
theorem exists_ne_probabilityMeasure_same_moments_of_krein
    (μ : ProbabilityMeasure ℝ) {h : ℝ → ℝ} (hm : Measurable h) (hnn : ∀ x, 0 ≤ h x)
    (hsub : volume.withDensity (fun x ↦ ENNReal.ofReal (h x)) ≤ (μ : Measure ℝ))
    (hmom : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) (μ : Measure ℝ))
    (hpos : ∀ x : ℝ, 0 < h x)
    (hlog : (∫⁻ x : ℝ, ENNReal.ofReal ((-Real.log (h x)) / (1 + x ^ 2))) < ∞) :
    ∃ ν : ProbabilityMeasure ℝ, ν ≠ μ ∧
      ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) (ν : Measure ℝ) ∧
        ∫ x : ℝ, x ^ k ∂(ν : Measure ℝ) = ∫ x : ℝ, x ^ k ∂(μ : Measure ℝ) := by
  let ν₀ : Measure ℝ := volume.withDensity (fun x ↦ ENNReal.ofReal (h x))
  have hν₀_fin : IsFiniteMeasure ν₀ := ⟨(hsub Set.univ).trans_lt (measure_lt_top _ _)⟩
  have hlint_h : (∫⁻ x : ℝ, ENNReal.ofReal (h x)) < ∞ := by
    have h1 := (hsub Set.univ).trans_lt (measure_lt_top (μ : Measure ℝ) Set.univ)
    rwa [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h1
  have hh_int : Integrable h volume := integrable_of_lintegral_ofReal_lt_top hm hnn hlint_h
  have hlog_abs := (integrable_log_div_of_pos hm hh_int hpos hlog).2
  let w : ℝ → ℝ := fun x ↦ min (h x) (min 1 (Real.exp (-Real.sqrt |x|)))
  have hw_meas : Measurable w :=
    hm.min (measurable_const.min (Real.continuous_exp.measurable.comp
      ((Real.continuous_sqrt.comp continuous_abs).measurable.neg)))
  have hw_pos : ∀ x : ℝ, 0 < w x := fun x ↦ lt_min (hpos x) (lt_min one_pos (Real.exp_pos _))
  have hw_le : ∀ x : ℝ, w x ≤ min 1 (Real.exp (-Real.sqrt |x|)) := fun _ ↦ min_le_right _ _
  have hw_log : Integrable (fun x : ℝ ↦ Real.log (w x) / (1 + x ^ 2)) volume := by
    have hmeas : Measurable (fun x : ℝ ↦ Real.log (w x) / (1 + x ^ 2)) :=
      (Real.measurable_log.comp hw_meas).div (by fun_prop)
    refine (hlog_abs.add integrable_sqrt_abs_div_one_add_sq).mono' hmeas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ ?_)
    have hexp_le : Real.exp (-Real.sqrt |x|) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Real.sqrt_nonneg _))
    have hw_eq : w x = min (h x) (Real.exp (-Real.sqrt |x|)) := by
      dsimp only [w]; rw [min_eq_right hexp_le]
    have hlog_bd : |Real.log (w x)| ≤ |Real.log (h x)| + Real.sqrt |x| := by
      rw [hw_eq]
      rcases le_total (h x) (Real.exp (-Real.sqrt |x|)) with hle | hle
      · rw [min_eq_left hle]; linarith [Real.sqrt_nonneg |x|]
      · rw [min_eq_right hle, Real.log_exp, abs_neg, abs_of_nonneg (Real.sqrt_nonneg _)]
        linarith [abs_nonneg (Real.log (h x))]
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < 1 + x ^ 2)]
    change _ ≤ |Real.log (h x)| / (1 + x ^ 2) + Real.sqrt |x| / (1 + x ^ 2)
    rw [← add_div]
    exact div_le_div_of_nonneg_right hlog_bd (by positivity)
  obtain ⟨g, hg_meas, hg_le, hg_mom, hg_sq_int, hg_sq_pos⟩ :=
    exists_real_annihilator_of_log_integrable hw_meas hw_pos hw_le hw_log
  have hg_le_h : ∀ x : ℝ, |g x| ≤ h x := fun x ↦ (hg_le x).trans (min_le_left _ _)
  have hg_nn : ∀ x : ℝ, 0 ≤ h x + g x := fun x ↦ by linarith [(abs_le.mp (hg_le_h x)).1]
  have hg_int : Integrable g volume := by simpa only [pow_zero, one_mul] using (hg_mom 0).1
  have hg_zero : ∫ x : ℝ, g x = 0 := by simpa only [pow_zero, one_mul] using (hg_mom 0).2
  have hhg_int : Integrable (fun x : ℝ ↦ h x + g x) volume := hh_int.add hg_int
  have hm_hg : Measurable (fun x : ℝ ↦ h x + g x) := hm.add hg_meas
  let μ₀ : Measure ℝ := (μ : Measure ℝ) - ν₀
  let ν₁ : Measure ℝ := volume.withDensity (fun x ↦ ENNReal.ofReal (h x + g x))
  let ν_meas : Measure ℝ := ν₁ + μ₀
  have hμ_decomp : μ₀ + ν₀ = (μ : Measure ℝ) := Measure.sub_add_cancel_of_le hsub
  have hν₁_univ : ν₁ Set.univ = ν₀ Set.univ := by
    rw [withDensity_apply _ MeasurableSet.univ, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hhg_int (Filter.Eventually.of_forall hg_nn),
      integral_add hh_int hg_int, hg_zero, add_zero,
      ofReal_integral_eq_lintegral_ofReal hh_int (Filter.Eventually.of_forall hnn)]
  have hν_prob : IsProbabilityMeasure ν_meas := isProbabilityMeasure_iff.mpr (by
    rw [FunLike.coe_add, Pi.add_apply, hν₁_univ, add_comm, ← Pi.add_apply, ← FunLike.coe_add,
      hμ_decomp, measure_univ])
  let ν : ProbabilityMeasure ℝ := ⟨ν_meas, hν_prob⟩
  refine ⟨ν, ?_, fun k ↦ ?_⟩
  · intro heq
    let E : Set ℝ := {x : ℝ | 0 < g x}
    have hE_meas : MeasurableSet E := measurableSet_lt measurable_const hg_meas
    have hE_eq : ν_meas E = (ν₀ + μ₀) E := by
      have hval : ν_meas = (μ : Measure ℝ) := congrArg Subtype.val heq
      rw [hval, ← hμ_decomp, add_comm]
    rw [FunLike.coe_add, FunLike.coe_add, Pi.add_apply, Pi.add_apply] at hE_eq
    have hμ₀_top : μ₀ E ≠ ∞ :=
      ((Measure.sub_le (s := E)).trans_lt (measure_lt_top (μ : Measure ℝ) E)).ne
    have hν₁_eq : ν₁ E = ν₀ E := (WithTop.add_right_inj hμ₀_top).mp hE_eq
    rw [withDensity_apply _ hE_meas, withDensity_apply _ hE_meas,
      ← ofReal_integral_eq_lintegral_ofReal hhg_int.integrableOn
        (ae_restrict_of_forall_mem hE_meas fun x _ ↦ hg_nn x),
      ← ofReal_integral_eq_lintegral_ofReal hh_int.integrableOn
        (ae_restrict_of_forall_mem hE_meas fun x _ ↦ hnn x)] at hν₁_eq
    have hint_eq : ∫ x in E, (h x + g x) = ∫ x in E, h x := by
      have h1 : 0 ≤ ∫ x in E, (h x + g x) := setIntegral_nonneg hE_meas fun x _ ↦ hg_nn x
      have h2 : 0 ≤ ∫ x in E, h x := setIntegral_nonneg hE_meas fun x _ ↦ hnn x
      have hr := congrArg ENNReal.toReal hν₁_eq
      rwa [ENNReal.toReal_ofReal h1, ENNReal.toReal_ofReal h2] at hr
    have hg_E_zero : ∫ x in E, g x = 0 := by
      rw [integral_add hh_int.integrableOn hg_int.integrableOn] at hint_eq
      linarith
    have hE_le : ∫ x in E, g x / (1 + x ^ 2) ≤ 0 := by
      calc ∫ x in E, g x / (1 + x ^ 2)
          ≤ ∫ x in E, g x := setIntegral_mono_on hg_sq_int.integrableOn hg_int.integrableOn
            hE_meas fun x hx ↦ div_le_self (le_of_lt hx) (by linarith [sq_nonneg x])
        _ = 0 := hg_E_zero
    have hEc_le : ∫ x in Eᶜ, g x / (1 + x ^ 2) ≤ 0 :=
      setIntegral_nonpos hE_meas.compl fun x hx ↦
        div_nonpos_of_nonpos_of_nonneg (not_lt.mp hx) (by positivity)
    have hsplit := integral_add_compl hE_meas hg_sq_int
    linarith
  · have hdecomp_k : Integrable (fun x : ℝ ↦ x ^ k) μ₀ ∧ Integrable (fun x : ℝ ↦ x ^ k) ν₀ := by
      have hk := hmom k
      rwa [← hμ_decomp, integrable_add_measure] at hk
    have hh_k_int : Integrable (fun x : ℝ ↦ h x * x ^ k) volume := by
      simpa only [smul_eq_mul] using
        (TauCeti.MeasureTheory.integrable_withDensity_ofReal_iff hm.aemeasurable
          (Filter.Eventually.of_forall hnn)).mp hdecomp_k.2
    have hhg_k_int : Integrable (fun x : ℝ ↦ (h x + g x) * x ^ k) volume := by
      have heq : (fun x : ℝ ↦ (h x + g x) * x ^ k) =
          fun x : ℝ ↦ h x * x ^ k + x ^ k * g x := funext fun x ↦ by ring
      rw [heq]
      exact hh_k_int.add (hg_mom k).1
    have hν₁_k_int : Integrable (fun x : ℝ ↦ x ^ k) ν₁ := by
      refine (TauCeti.MeasureTheory.integrable_withDensity_ofReal_iff hm_hg.aemeasurable
        (Filter.Eventually.of_forall hg_nn)).mpr ?_
      change Integrable (fun x : ℝ ↦ (h x + g x) • x ^ k) volume
      simpa only [smul_eq_mul] using hhg_k_int
    refine ⟨integrable_add_measure.mpr ⟨hν₁_k_int, hdecomp_k.1⟩, ?_⟩
    have hν₁_k_eq : ∫ x : ℝ, x ^ k ∂ν₁ = ∫ x : ℝ, x ^ k ∂ν₀ := by
      change ∫ x : ℝ, x ^ k ∂(volume.withDensity fun x ↦ ENNReal.ofReal (h x + g x)) =
        ∫ x : ℝ, x ^ k ∂(volume.withDensity fun x ↦ ENNReal.ofReal (h x))
      rw [TauCeti.MeasureTheory.integral_withDensity_ofReal hm_hg.aemeasurable
          (Filter.Eventually.of_forall hg_nn),
        TauCeti.MeasureTheory.integral_withDensity_ofReal hm.aemeasurable
          (Filter.Eventually.of_forall hnn)]
      simp only [smul_eq_mul]
      have heq : (fun x : ℝ ↦ (h x + g x) * x ^ k) =
          fun x : ℝ ↦ h x * x ^ k + x ^ k * g x := funext fun x ↦ by ring
      rw [heq, integral_add hh_k_int (hg_mom k).1, (hg_mom k).2, add_zero]
    change ∫ x : ℝ, x ^ k ∂(ν₁ + μ₀) = ∫ x : ℝ, x ^ k ∂(μ : Measure ℝ)
    rw [integral_add_measure hν₁_k_int hdecomp_k.1, hν₁_k_eq, add_comm,
      ← integral_add_measure hdecomp_k.1 hdecomp_k.2, hμ_decomp]

/-- **Full-line Krein criterion for moment indeterminacy**: under the hypotheses of
`exists_ne_probabilityMeasure_same_moments_of_krein`, `μ` is not moment-determinate. -/
theorem not_isMomentDeterminate_of_krein
    (μ : ProbabilityMeasure ℝ) {h : ℝ → ℝ} (hm : Measurable h) (hnn : ∀ x, 0 ≤ h x)
    (hsub : volume.withDensity (fun x ↦ ENNReal.ofReal (h x)) ≤ (μ : Measure ℝ))
    (hmom : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) (μ : Measure ℝ))
    (hpos : ∀ x : ℝ, 0 < h x)
    (hlog : (∫⁻ x : ℝ, ENNReal.ofReal ((-Real.log (h x)) / (1 + x ^ 2))) < ∞) :
    ¬ IsMomentDeterminate μ := by
  intro hdet
  obtain ⟨ν, hne, hν_mom⟩ :=
    exists_ne_probabilityMeasure_same_moments_of_krein μ hm hnn hsub hmom hpos hlog
  exact hne (hdet.eq_of_forall_integral_pow_eq hν_mom)

/-- **Half-line `(0, ∞)` Krein moment-indeterminacy criterion**: if a Borel probability measure
`μ` on `ℝ` with all finite moments dominates
`(volume.restrict (Set.Ioi 0)).withDensity (ENNReal.ofReal ∘ h)`
where `h` is strictly positive on `(c ^ 2, ∞)` for some `c > 0` and satisfies
`∫⁻ x in Set.Ioi c, ENNReal.ofReal (-Real.log (h (x ^ 2)) / (1 + x ^ 2)) < ∞`, then there
exists a distinct probability measure `ν ≠ μ` sharing all moments with `μ`, and preserving
`(μ : Measure ℝ) (Set.Iic 0) = 0 → (ν : Measure ℝ) (Set.Iic 0) = 0`. -/
theorem exists_ne_probabilityMeasure_same_moments_of_krein_halfLine
    (μ : ProbabilityMeasure ℝ) {h : ℝ → ℝ} (hm : Measurable h) (hnn : ∀ x, 0 ≤ h x)
    (hsub : (volume.restrict (Set.Ioi 0)).withDensity (fun x ↦ ENNReal.ofReal (h x)) ≤
      (μ : Measure ℝ))
    (hmom : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) (μ : Measure ℝ))
    {c : ℝ} (hc : 0 < c) (hpos : ∀ x ∈ Set.Ioi (c ^ 2), 0 < h x)
    (hlog : (∫⁻ x in Set.Ioi c, ENNReal.ofReal ((-Real.log (h (x ^ 2))) / (1 + x ^ 2))) < ∞) :
    ∃ ν : ProbabilityMeasure ℝ, ν ≠ μ ∧
      ((μ : Measure ℝ) (Set.Iic 0) = 0 → (ν : Measure ℝ) (Set.Iic 0) = 0) ∧
      ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) (ν : Measure ℝ) ∧
        ∫ x : ℝ, x ^ k ∂(ν : Measure ℝ) = ∫ x : ℝ, x ^ k ∂(μ : Measure ℝ) := by
  obtain ⟨a, ha_mem, ha_log_int, ha_abs_int⟩ :=
    exists_shift_log_integrable_of_krein_halfLine hm hnn hsub hc hpos hlog
  have ha_pos : 0 < a := lt_of_le_of_lt (sq_nonneg c) ha_mem.1
  let w : ℝ → ℝ := fun t ↦ min (min 1 (Real.exp (-Real.sqrt |t|))) (h (a + t ^ 2) / (1 + t ^ 2))
  have hw_meas : Measurable w :=
    (measurable_const.min (Real.continuous_exp.measurable.comp
      ((Real.continuous_sqrt.comp continuous_abs).measurable.neg))).min
      ((hm.comp (measurable_const.add (measurable_id.pow_const 2))).div (by fun_prop))
  have hw_pos : ∀ t : ℝ, 0 < w t := fun t ↦ by
    refine lt_min (lt_min one_pos (Real.exp_pos _)) (div_pos ?_ (by positivity))
    exact hpos (a + t ^ 2) (by rw [Set.mem_Ioi]; linarith [ha_mem.1, sq_nonneg t])
  have hw_le : ∀ t : ℝ, w t ≤ min 1 (Real.exp (-Real.sqrt |t|)) := fun _ ↦ min_le_left _ _
  have hw_even : ∀ t : ℝ, w (-t) = w t := fun t ↦ by
    dsimp only [w]; rw [abs_neg, neg_sq]
  have hw_log : Integrable (fun t : ℝ ↦ Real.log (w t) / (1 + t ^ 2)) volume := by
    have hmeas : Measurable (fun t : ℝ ↦ Real.log (w t) / (1 + t ^ 2)) :=
      (Real.measurable_log.comp hw_meas).div (by fun_prop)
    refine (ha_abs_int.add (integrable_sqrt_abs_div_one_add_sq.const_mul 5)).mono'
      hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun t ↦ ?_)
    have hexp_le : Real.exp (-Real.sqrt |t|) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Real.sqrt_nonneg _))
    have hw_eq : w t = min (Real.exp (-Real.sqrt |t|)) (h (a + t ^ 2) / (1 + t ^ 2)) := by
      dsimp only [w]; rw [min_eq_right hexp_le]
    have hpos_h : 0 < h (a + t ^ 2) :=
      hpos (a + t ^ 2) (by rw [Set.mem_Ioi]; linarith [ha_mem.1, sq_nonneg t])
    have hlog_bd : |Real.log (w t)| ≤ |Real.log (h (a + t ^ 2))| + 5 * Real.sqrt |t| := by
      rw [hw_eq]
      rcases le_total (Real.exp (-Real.sqrt |t|)) (h (a + t ^ 2) / (1 + t ^ 2)) with hle | hle
      · rw [min_eq_left hle, Real.log_exp, abs_neg, abs_of_nonneg (Real.sqrt_nonneg _)]
        linarith [abs_nonneg (Real.log (h (a + t ^ 2))), Real.sqrt_nonneg |t|]
      · rw [min_eq_right hle, Real.log_div hpos_h.ne' (by positivity : 1 + t ^ 2 ≠ 0)]
        have h1 : |Real.log (h (a + t ^ 2)) - Real.log (1 + t ^ 2)| ≤
            |Real.log (h (a + t ^ 2))| + |Real.log (1 + t ^ 2)| := abs_sub _ _
        have h2 : |Real.log (1 + t ^ 2)| = Real.log (1 + t ^ 2) :=
          abs_of_nonneg (Real.log_nonneg (by linarith [sq_nonneg t]))
        have h3 := log_one_add_sq_le_four_sqrt_abs t
        linarith [Real.sqrt_nonneg |t|]
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < 1 + t ^ 2)]
    calc |Real.log (w t)| / (1 + t ^ 2)
        ≤ (|Real.log (h (a + t ^ 2))| + 5 * Real.sqrt |t|) / (1 + t ^ 2) :=
          div_le_div_of_nonneg_right hlog_bd (by positivity)
      _ = |Real.log (h (a + t ^ 2))| / (1 + t ^ 2) + 5 * (Real.sqrt |t| / (1 + t ^ 2)) := by
          ring
  obtain ⟨g, hg_meas, hg_even, hg_le, hg_mom, hg_sq_int, hg_sq_pos⟩ :=
    exists_even_real_annihilator_of_even_weight hw_meas hw_pos hw_le hw_log hw_even
  let Δ : ℝ → ℝ := fun u ↦
    if a < u then (1 / 2 : ℝ) * Real.sqrt (u - a) * g (Real.sqrt (u - a)) else 0
  have hΔ_meas : Measurable Δ :=
    Measurable.ite (measurableSet_lt measurable_const measurable_id)
      ((measurable_const.mul (Real.continuous_sqrt.measurable.comp
        (measurable_id.sub_const a))).mul
        (hg_meas.comp (Real.continuous_sqrt.measurable.comp (measurable_id.sub_const a))))
      measurable_const
  have hΔ_le_h : ∀ u : ℝ, |Δ u| ≤ h u := fun u ↦ by
    dsimp only [Δ]
    split_ifs with hu
    · let t : ℝ := Real.sqrt (u - a)
      have ht_pos : 0 < t := Real.sqrt_pos.mpr (sub_pos.mpr hu)
      have hu_eq : a + t ^ 2 = u := by
        dsimp only [t]; rw [Real.sq_sqrt (sub_pos.mpr hu).le]; ring
      have hgt : |g t| ≤ h u / (1 + t ^ 2) := by
        simpa only [hu_eq] using (hg_le t).trans (min_le_right _ _)
      have h2t : 2 * t ≤ 1 + t ^ 2 := by nlinarith [sq_nonneg (t - 1)]
      have hratio : (1 / 2 : ℝ) * t / (1 + t ^ 2) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith
      rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2), abs_of_pos ht_pos]
      calc (1 / 2 : ℝ) * t * |g t|
          ≤ (1 / 2 : ℝ) * t * (h u / (1 + t ^ 2)) :=
            mul_le_mul_of_nonneg_left hgt (by positivity)
        _ = ((1 / 2 : ℝ) * t / (1 + t ^ 2)) * h u := by ring
        _ ≤ 1 * h u := mul_le_mul_of_nonneg_right hratio (hnn u)
        _ = h u := one_mul _
    · rw [abs_zero]; exact hnn u
  have hΔ_nn : ∀ u : ℝ, 0 ≤ h u + Δ u := fun u ↦ by linarith [(abs_le.mp (hΔ_le_h u)).1]
  let ν₀ : Measure ℝ :=
    (volume.restrict (Set.Ioi (0 : ℝ))).withDensity (fun u ↦ ENNReal.ofReal (h u))
  have hh_int_Ioi : IntegrableOn h (Set.Ioi (0 : ℝ)) volume := by
    have hlint : (∫⁻ u in Set.Ioi (0 : ℝ), ENNReal.ofReal (h u)) < ∞ := by
      have h1 := (hsub Set.univ).trans_lt (measure_lt_top (μ : Measure ℝ) Set.univ)
      rwa [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h1
    exact integrable_of_lintegral_ofReal_lt_top hm hnn hlint
  have hΔ_mom : ∀ k : ℕ,
      IntegrableOn (fun u : ℝ ↦ u ^ k * Δ u) (Set.Ioi (0 : ℝ)) volume ∧
        ∫ u in Set.Ioi (0 : ℝ), u ^ k * Δ u = 0 := fun k ↦ by
    have hμ_k : Integrable (fun u : ℝ ↦ u ^ k) ν₀ := (hmom k).mono_measure hsub
    have hhk_int : IntegrableOn (fun u : ℝ ↦ h u * u ^ k) (Set.Ioi (0 : ℝ)) volume := by
      change Integrable (fun u : ℝ ↦ h u * u ^ k) (volume.restrict (Set.Ioi (0 : ℝ)))
      simpa only [smul_eq_mul] using
        (TauCeti.MeasureTheory.integrable_withDensity_ofReal_iff hm.aemeasurable.restrict
          (Filter.Eventually.of_forall hnn)).mp hμ_k
    have hΔk_int : IntegrableOn (fun u : ℝ ↦ u ^ k * Δ u) (Set.Ioi (0 : ℝ)) volume := by
      refine hhk_int.mono' ((by fun_prop : Measurable fun u : ℝ ↦ u ^ k).mul
        hΔ_meas).aestronglyMeasurable.restrict ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hu0 : 0 ≤ u := (Set.mem_Ioi.mp hu).le
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hu0 k), mul_comm]
      exact mul_le_mul_of_nonneg_right (hΔ_le_h u) (pow_nonneg hu0 k)
    refine ⟨hΔk_int, ?_⟩
    have hrestr : ∫ u in Set.Ioi (0 : ℝ), u ^ k * Δ u = ∫ u in Set.Ioi a, u ^ k * Δ u := by
      rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
      refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
      by_cases hu : a < u
      · have hu0 : 0 < u := ha_pos.trans hu
        simp [Set.indicator_of_mem (show u ∈ Set.Ioi a from hu),
          Set.indicator_of_mem (show u ∈ Set.Ioi (0 : ℝ) from hu0)]
      · by_cases hu0 : 0 < u
        · simp [Set.indicator_of_mem (show u ∈ Set.Ioi (0 : ℝ) from hu0), Δ, hu]
        · simp [Set.indicator_of_notMem (show u ∉ Set.Ioi (0 : ℝ) from hu0),
            Set.indicator_of_notMem (show u ∉ Set.Ioi a from hu)]
    have himg : (fun t : ℝ ↦ a + t ^ 2) '' Set.Ioi (0 : ℝ) = Set.Ioi a := by
      ext u; simp only [Set.mem_image, Set.mem_Ioi]
      constructor
      · rintro ⟨t, ht, rfl⟩; nlinarith
      · intro hu
        refine ⟨Real.sqrt (u - a), Real.sqrt_pos.mpr (sub_pos.mpr hu), ?_⟩
        rw [Real.sq_sqrt (sub_pos.mpr hu).le]; ring
    have hcov := integral_image_eq_integral_abs_deriv_smul (s := Set.Ioi (0 : ℝ))
      (f := fun t : ℝ ↦ a + t ^ 2) (f' := fun t : ℝ ↦ 2 * t) measurableSet_Ioi
      (fun t _ ↦ by simpa using ((hasDerivAt_pow 2 t).const_add a).hasDerivWithinAt)
      (fun x hx y hy hxy ↦ by nlinarith [Set.mem_Ioi.mp hx, Set.mem_Ioi.mp hy])
      (fun u : ℝ ↦ u ^ k * Δ u)
    rw [himg] at hcov
    have hr : (∫ t in Set.Ioi (0 : ℝ), |2 * t| • ((a + t ^ 2) ^ k * Δ (a + t ^ 2))) =
        ∫ t in Set.Ioi (0 : ℝ),
          ∑ j ∈ Finset.range (k + 1),
            ((k.choose j : ℝ) * a ^ (k - j)) * (t ^ (2 * j + 2) * g t) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
      have ht0 : 0 < t := ht
      have hau : a < a + t ^ 2 := by nlinarith
      rw [abs_of_pos (by positivity), smul_eq_mul]
      dsimp only [Δ]
      split_ifs
      rw [show a + t ^ 2 - a = t ^ 2 by ring, Real.sqrt_sq ht0.le, add_comm a (t ^ 2),
        add_pow, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← pow_mul, mul_comm 2 j, pow_add]
      ring
    have hsum_int : ∀ j ∈ Finset.range (k + 1),
        IntegrableOn (fun t : ℝ ↦ ((k.choose j : ℝ) * a ^ (k - j)) * (t ^ (2 * j + 2) * g t))
          (Set.Ioi (0 : ℝ)) volume := fun j _ ↦
      ((hg_mom (2 * j + 2)).1.const_mul _).integrableOn
    rw [hrestr, hcov, hr, integral_finsetSum _ hsum_int]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [integral_const_mul]
    have heven_j : ∀ t : ℝ, (-t) ^ (2 * j + 2) * g (-t) = t ^ (2 * j + 2) * g t := fun t ↦ by
      rw [hg_even t, (show Even (2 * j + 2) from ⟨j + 1, by omega⟩).neg_pow]
    rw [integral_Ioi_zero_eq_zero_of_even (hg_mom (2 * j + 2)).1 heven_j (hg_mom (2 * j + 2)).2,
      mul_zero]
  have hΔ_int_Ioi : IntegrableOn Δ (Set.Ioi (0 : ℝ)) volume := by
    simpa only [pow_zero, one_mul] using (hΔ_mom 0).1
  have hΔ_zero_Ioi : ∫ u in Set.Ioi (0 : ℝ), Δ u = 0 := by
    simpa only [pow_zero, one_mul] using (hΔ_mom 0).2
  let μ₀ : Measure ℝ := (μ : Measure ℝ) - ν₀
  let ν₁ : Measure ℝ :=
    (volume.restrict (Set.Ioi (0 : ℝ))).withDensity (fun u ↦ ENNReal.ofReal (h u + Δ u))
  let ν_meas : Measure ℝ := ν₁ + μ₀
  have hν₀_fin : IsFiniteMeasure ν₀ := ⟨(hsub Set.univ).trans_lt (measure_lt_top _ _)⟩
  have hμ_decomp : μ₀ + ν₀ = (μ : Measure ℝ) := Measure.sub_add_cancel_of_le hsub
  have hhΔ_int_Ioi : IntegrableOn (fun u : ℝ ↦ h u + Δ u) (Set.Ioi (0 : ℝ)) volume :=
    hh_int_Ioi.add hΔ_int_Ioi
  have hν₁_univ : ν₁ Set.univ = ν₀ Set.univ := by
    rw [withDensity_apply _ MeasurableSet.univ, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hhΔ_int_Ioi
        (ae_restrict_of_forall_mem measurableSet_Ioi fun u _ ↦ hΔ_nn u),
      integral_add hh_int_Ioi hΔ_int_Ioi, hΔ_zero_Ioi, add_zero,
      ofReal_integral_eq_lintegral_ofReal hh_int_Ioi
        (ae_restrict_of_forall_mem measurableSet_Ioi fun u _ ↦ hnn u)]
  have hν_prob : IsProbabilityMeasure ν_meas := isProbabilityMeasure_iff.mpr (by
    rw [FunLike.coe_add, Pi.add_apply, hν₁_univ, add_comm, ← Pi.add_apply, ← FunLike.coe_add,
      hμ_decomp, measure_univ])
  let ν : ProbabilityMeasure ℝ := ⟨ν_meas, hν_prob⟩
  refine ⟨ν, ?_, ?_, fun k ↦ ?_⟩
  · intro heq
    let E : Set ℝ := {u : ℝ | a < u ∧ 0 < Δ u}
    have hE_meas : MeasurableSet E :=
      (measurableSet_lt measurable_const measurable_id).inter
        (measurableSet_lt measurable_const hΔ_meas)
    have hE_sub : E ⊆ Set.Ioi (0 : ℝ) := fun u hu ↦ ha_pos.trans hu.1
    have hE_eq : ν_meas E = (ν₀ + μ₀) E := by
      have hval : ν_meas = (μ : Measure ℝ) := congrArg Subtype.val heq
      rw [hval, ← hμ_decomp, add_comm]
    rw [FunLike.coe_add, FunLike.coe_add, Pi.add_apply, Pi.add_apply] at hE_eq
    have hμ₀_top : μ₀ E ≠ ∞ :=
      ((Measure.sub_le (s := E)).trans_lt (measure_lt_top (μ : Measure ℝ) E)).ne
    have hν₁_eq : ν₁ E = ν₀ E := (WithTop.add_right_inj hμ₀_top).mp hE_eq
    have hh_int_E : IntegrableOn h E volume := hh_int_Ioi.mono_set hE_sub
    have hΔ_int_E : IntegrableOn Δ E volume := hΔ_int_Ioi.mono_set hE_sub
    have hhΔ_int_E : IntegrableOn (fun u : ℝ ↦ h u + Δ u) E volume := hh_int_E.add hΔ_int_E
    rw [withDensity_apply _ hE_meas, withDensity_apply _ hE_meas,
      Measure.restrict_restrict hE_meas, Set.inter_eq_left.mpr hE_sub,
      ← ofReal_integral_eq_lintegral_ofReal hhΔ_int_E
        (ae_restrict_of_forall_mem hE_meas fun u _ ↦ hΔ_nn u),
      ← ofReal_integral_eq_lintegral_ofReal hh_int_E
        (ae_restrict_of_forall_mem hE_meas fun u _ ↦ hnn u)] at hν₁_eq
    have hint_eq : ∫ u in E, (h u + Δ u) = ∫ u in E, h u := by
      have h1 : 0 ≤ ∫ u in E, (h u + Δ u) := setIntegral_nonneg hE_meas fun u _ ↦ hΔ_nn u
      have h2 : 0 ≤ ∫ u in E, h u := setIntegral_nonneg hE_meas fun u _ ↦ hnn u
      have hr := congrArg ENNReal.toReal hν₁_eq
      rwa [ENNReal.toReal_ofReal h1, ENNReal.toReal_ofReal h2] at hr
    have hΔ_E_zero : ∫ u in E, Δ u = 0 := by
      rw [integral_add hh_int_E hΔ_int_E] at hint_eq
      linarith
    let S_pos : Set ℝ := {t : ℝ | 0 < t ∧ 0 < g t}
    have hS_meas : MeasurableSet S_pos :=
      (measurableSet_lt measurable_const measurable_id).inter
        (measurableSet_lt measurable_const hg_meas)
    have himg : (fun t : ℝ ↦ a + t ^ 2) '' S_pos = E := by
      ext u
      simp only [Set.mem_image, S_pos, Set.mem_ofPred_eq, E]
      constructor
      · rintro ⟨t, ⟨ht0, hgt⟩, rfl⟩
        have hau : a < a + t ^ 2 := by nlinarith
        refine ⟨hau, ?_⟩
        dsimp only [Δ]
        split_ifs
        rw [show a + t ^ 2 - a = t ^ 2 by ring, Real.sqrt_sq ht0.le]
        positivity
      · rintro ⟨hau, hΔu⟩
        let t : ℝ := Real.sqrt (u - a)
        have ht0 : 0 < t := Real.sqrt_pos.mpr (sub_pos.mpr hau)
        have hgt : 0 < g t := by
          dsimp only [Δ] at hΔu
          split_ifs at hΔu
          have : 0 < (1 / 2 : ℝ) * t := by positivity
          nlinarith
        refine ⟨t, ⟨ht0, hgt⟩, ?_⟩
        dsimp only [t]; rw [Real.sq_sqrt (sub_pos.mpr hau).le]; ring
    have hcov := integral_image_eq_integral_abs_deriv_smul (f := fun t : ℝ ↦ a + t ^ 2)
      (f' := fun t : ℝ ↦ 2 * t) hS_meas
      (fun t _ ↦ by simpa using ((hasDerivAt_pow 2 t).const_add a).hasDerivWithinAt)
      (fun x hx y hy hxy ↦ by nlinarith [hx.1, hy.1]) Δ
    rw [himg] at hcov
    have hS_int_eq : ∫ t in S_pos, t ^ 2 * g t = 0 := by
      have hr : ∫ t in S_pos, |2 * t| • Δ (a + t ^ 2) = ∫ t in S_pos, t ^ 2 * g t := by
        refine setIntegral_congr_fun hS_meas fun t ht ↦ ?_
        have ht0 : 0 < t := ht.1
        have hau : a < a + t ^ 2 := by nlinarith
        rw [abs_of_pos (by positivity), smul_eq_mul]
        dsimp only [Δ]
        split_ifs
        rw [show a + t ^ 2 - a = t ^ 2 by ring, Real.sqrt_sq ht0.le]
        ring
      rw [← hr, ← hcov, hΔ_E_zero]
    have hS_vol : volume S_pos = 0 := by
      have hnot : ¬ 0 < ∫ t in S_pos, t ^ 2 * g t := by rw [hS_int_eq]; exact lt_irrefl 0
      rw [setIntegral_pos_iff_support_of_nonneg_ae
        (ae_restrict_of_forall_mem hS_meas fun t ht ↦ mul_nonneg (sq_nonneg t) ht.2.le)
        ((hg_mom 2).1.integrableOn)] at hnot
      have hsupp : Function.support (fun t : ℝ ↦ t ^ 2 * g t) ∩ S_pos = S_pos :=
        Set.inter_eq_right.mpr fun t ht ↦ (mul_pos (sq_pos_of_pos ht.1) ht.2).ne'
      rw [hsupp] at hnot
      exact le_antisymm (not_lt.mp hnot) (by positivity)
    have hae_nonpos : ∀ᵐ t ∂(volume.restrict (Set.Ioi (0 : ℝ))), g t ≤ 0 := by
      rw [ae_restrict_iff' measurableSet_Ioi, ae_iff]
      convert hS_vol using 2
      ext t
      simp only [S_pos, Set.mem_ofPred_eq, Set.mem_Ioi, not_imp, not_le]
    have hIoi_le : ∫ t in Set.Ioi (0 : ℝ), g t / (1 + t ^ 2) ≤ 0 := by
      have hle := integral_mono_ae hg_sq_int.integrableOn
        (integrableOn_zero (μ := volume) (s := Set.Ioi (0 : ℝ)))
        (hae_nonpos.mono fun t ht ↦ div_nonpos_of_nonpos_of_nonneg ht (by positivity))
      simpa only [integral_zero] using hle
    have heven_sq : ∀ t : ℝ, g (-t) / (1 + (-t) ^ 2) = g t / (1 + t ^ 2) := fun t ↦ by
      rw [hg_even t, neg_sq]
    have hfull := integral_eq_two_mul_integral_Ioi_of_even hg_sq_int heven_sq
    linarith
  · intro hμ_Iic
    have hμ₀_Iic : μ₀ (Set.Iic 0) = 0 :=
      le_antisymm ((Measure.sub_le (s := Set.Iic 0)).trans hμ_Iic.le) (by positivity)
    have hν₁_Iic : ν₁ (Set.Iic 0) = 0 := by
      rw [withDensity_apply _ measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
        show Set.Iic (0 : ℝ) ∩ Set.Ioi 0 = ∅ from by ext x; simp,
        Measure.restrict_empty, lintegral_zero_measure]
    change (ν₁ + μ₀) (Set.Iic 0) = 0
    rw [FunLike.coe_add, Pi.add_apply, hν₁_Iic, hμ₀_Iic, add_zero]
  · have hdecomp_k : Integrable (fun u : ℝ ↦ u ^ k) μ₀ ∧ Integrable (fun u : ℝ ↦ u ^ k) ν₀ := by
      have hk := hmom k
      rwa [← hμ_decomp, integrable_add_measure] at hk
    have hh_k_int : IntegrableOn (fun u : ℝ ↦ h u * u ^ k) (Set.Ioi (0 : ℝ)) volume := by
      change Integrable (fun u : ℝ ↦ h u * u ^ k) (volume.restrict (Set.Ioi (0 : ℝ)))
      simpa only [smul_eq_mul] using
        (TauCeti.MeasureTheory.integrable_withDensity_ofReal_iff hm.aemeasurable.restrict
          (Filter.Eventually.of_forall hnn)).mp hdecomp_k.2
    have hhg_k_int : IntegrableOn (fun u : ℝ ↦ (h u + Δ u) * u ^ k) (Set.Ioi (0 : ℝ)) volume := by
      have heq : (fun u : ℝ ↦ (h u + Δ u) * u ^ k) =
          fun u : ℝ ↦ h u * u ^ k + u ^ k * Δ u := funext fun u ↦ by ring
      rw [heq]
      exact hh_k_int.add (hΔ_mom k).1
    have hm_hΔ : Measurable (fun u : ℝ ↦ h u + Δ u) := hm.add hΔ_meas
    have hν₁_k_int : Integrable (fun u : ℝ ↦ u ^ k) ν₁ := by
      refine (TauCeti.MeasureTheory.integrable_withDensity_ofReal_iff hm_hΔ.aemeasurable.restrict
        (Filter.Eventually.of_forall hΔ_nn)).mpr ?_
      change Integrable (fun u : ℝ ↦ (h u + Δ u) * u ^ k) (volume.restrict (Set.Ioi (0 : ℝ)))
      exact hhg_k_int
    refine ⟨integrable_add_measure.mpr ⟨hν₁_k_int, hdecomp_k.1⟩, ?_⟩
    have hν₁_k_eq : ∫ u : ℝ, u ^ k ∂ν₁ = ∫ u : ℝ, u ^ k ∂ν₀ := by
      change ∫ u : ℝ, u ^ k ∂((volume.restrict (Set.Ioi (0 : ℝ))).withDensity
          (fun u ↦ ENNReal.ofReal (h u + Δ u))) =
        ∫ u : ℝ, u ^ k ∂((volume.restrict (Set.Ioi (0 : ℝ))).withDensity
          (fun u ↦ ENNReal.ofReal (h u)))
      rw [TauCeti.MeasureTheory.integral_withDensity_ofReal
          hm_hΔ.aemeasurable.restrict (Filter.Eventually.of_forall hΔ_nn),
        TauCeti.MeasureTheory.integral_withDensity_ofReal
          hm.aemeasurable.restrict (Filter.Eventually.of_forall hnn)]
      simp only [smul_eq_mul]
      have heq : (fun u : ℝ ↦ (h u + Δ u) * u ^ k) =
          fun u : ℝ ↦ h u * u ^ k + u ^ k * Δ u := funext fun u ↦ by ring
      rw [heq, integral_add hh_k_int (hΔ_mom k).1, (hΔ_mom k).2, add_zero]
    change ∫ u : ℝ, u ^ k ∂(ν₁ + μ₀) = ∫ u : ℝ, u ^ k ∂(μ : Measure ℝ)
    rw [integral_add_measure hν₁_k_int hdecomp_k.1, hν₁_k_eq, add_comm,
      ← integral_add_measure hdecomp_k.1 hdecomp_k.2, hμ_decomp]

/-- **Half-line `(0, ∞)` Krein criterion for moment indeterminacy**: under the hypotheses of
`exists_ne_probabilityMeasure_same_moments_of_krein_halfLine`, `μ` is not moment-determinate. -/
theorem not_isMomentDeterminate_of_krein_halfLine
    (μ : ProbabilityMeasure ℝ) {h : ℝ → ℝ} (hm : Measurable h) (hnn : ∀ x, 0 ≤ h x)
    (hsub : (volume.restrict (Set.Ioi 0)).withDensity (fun x ↦ ENNReal.ofReal (h x)) ≤
      (μ : Measure ℝ))
    (hmom : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) (μ : Measure ℝ))
    {c : ℝ} (hc : 0 < c) (hpos : ∀ x ∈ Set.Ioi (c ^ 2), 0 < h x)
    (hlog : (∫⁻ x in Set.Ioi c, ENNReal.ofReal ((-Real.log (h (x ^ 2))) / (1 + x ^ 2))) < ∞) :
    ¬ IsMomentDeterminate μ := by
  intro hdet
  obtain ⟨ν, hne, _, hν_mom⟩ :=
    exists_ne_probabilityMeasure_same_moments_of_krein_halfLine μ hm hnn hsub hmom hc hpos hlog
  exact hne (hdet.eq_of_forall_integral_pow_eq hν_mom)

/-- **Half-line Krein indeterminacy criterion (integrable negative log-density form)**:
if `x ↦ (-Real.log (h (x ^ 2))) / (1 + x ^ 2)` is `IntegrableOn` `Set.Ioi c` under the
standing hypotheses of `not_isMomentDeterminate_of_krein_halfLine`, then `μ` is not
moment-determinate. -/
theorem not_isMomentDeterminate_of_subdensity_halfLine
    (μ : ProbabilityMeasure ℝ) {h : ℝ → ℝ} (hm : Measurable h) (hnn : ∀ x, 0 ≤ h x)
    (hsub : (volume.restrict (Set.Ioi 0)).withDensity (fun x ↦ ENNReal.ofReal (h x)) ≤
      (μ : Measure ℝ))
    (hmom : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) (μ : Measure ℝ))
    {c : ℝ} (hc : 0 < c) (hpos : ∀ x ∈ Set.Ioi (c ^ 2), 0 < h x)
    (hlog : IntegrableOn (fun x : ℝ ↦ (-Real.log (h (x ^ 2))) / (1 + x ^ 2))
      (Set.Ioi c) volume) :
    ¬ IsMomentDeterminate μ := by
  refine not_isMomentDeterminate_of_krein_halfLine μ hm hnn hsub hmom hc hpos ?_
  have hle : (∫⁻ x in Set.Ioi c, ENNReal.ofReal ((-Real.log (h (x ^ 2))) / (1 + x ^ 2))) ≤
      ∫⁻ x in Set.Ioi c, ‖(-Real.log (h (x ^ 2))) / (1 + x ^ 2)‖ₑ :=
    lintegral_mono_ae (Filter.Eventually.of_forall fun x ↦ Real.ofReal_le_eNorm _)
  exact hle.trans_lt hlog.2

/-- **Base-case witness for Krein's criterion**: the probability measure on `ℝ` with density
`(4 : ℝ)⁻¹ * Real.exp (-Real.sqrt |x|)` is not moment-determinate. -/
theorem not_isMomentDeterminate_exp_neg_sqrt :
    ∃ μ : ProbabilityMeasure ℝ,
      (μ : Measure ℝ) = volume.withDensity (fun x : ℝ ↦
        ENNReal.ofReal ((4 : ℝ)⁻¹ * Real.exp (-Real.sqrt |x|))) ∧
      ¬ IsMomentDeterminate μ := by
  let h : ℝ → ℝ := fun x ↦ (4 : ℝ)⁻¹ * Real.exp (-Real.sqrt |x|)
  have hm : Measurable h :=
    measurable_const.mul (Real.continuous_exp.measurable.comp
      ((Real.continuous_sqrt.comp continuous_abs).measurable.neg))
  have hnn : ∀ x : ℝ, 0 ≤ h x := fun x ↦ by dsimp [h]; positivity
  have hpos : ∀ x : ℝ, 0 < h x := fun x ↦ by dsimp [h]; positivity
  have hh_int : Integrable h volume := by
    simpa only [h, pow_zero, one_mul, neg_one_mul] using
      (integrable_abs_pow_mul_exp_neg_sqrt one_pos 0).const_mul (4 : ℝ)⁻¹
  let μ_meas : Measure ℝ := volume.withDensity (fun x ↦ ENNReal.ofReal (h x))
  have hμ_prob : IsProbabilityMeasure μ_meas := isProbabilityMeasure_iff.mpr (by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hh_int (Filter.Eventually.of_forall hnn),
      integral_quarter_exp_neg_sqrt_abs_eq_one, ENNReal.ofReal_one])
  let μ : ProbabilityMeasure ℝ := ⟨μ_meas, hμ_prob⟩
  refine ⟨μ, rfl, not_isMomentDeterminate_of_krein μ hm hnn le_rfl ?_ hpos ?_⟩
  · intro k
    refine (TauCeti.MeasureTheory.integrable_withDensity_ofReal_iff hm.aemeasurable
      (Filter.Eventually.of_forall hnn)).mpr ?_
    have hk_int : Integrable (fun x : ℝ ↦ |x| ^ k * Real.exp (-Real.sqrt |x|)) volume := by
      simpa only [neg_one_mul] using integrable_abs_pow_mul_exp_neg_sqrt one_pos k
    refine (hk_int.const_mul (4 : ℝ)⁻¹).mono' ?_ (Filter.Eventually.of_forall fun x ↦ ?_)
    · exact ((hm.smul (by fun_prop : Measurable fun x : ℝ ↦ x ^ k))).aestronglyMeasurable
    · rw [smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hnn x), abs_pow]
      dsimp only [h]; ring_nf; rfl
  · have hlog_int : Integrable (fun x : ℝ ↦ (-Real.log (h x)) / (1 + x ^ 2)) volume := by
      have heq : (fun x : ℝ ↦ (-Real.log (h x)) / (1 + x ^ 2)) =
          fun x : ℝ ↦ Real.log 4 * (1 + x ^ 2)⁻¹ + Real.sqrt |x| / (1 + x ^ 2) := by
        funext x
        dsimp only [h]
        rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_inv, Real.log_exp]
        ring
      rw [heq]
      exact (integrable_inv_one_add_sq.const_mul (Real.log 4)).add
        integrable_sqrt_abs_div_one_add_sq
    have hle : (∫⁻ x : ℝ, ENNReal.ofReal ((-Real.log (h x)) / (1 + x ^ 2))) ≤
        ∫⁻ x : ℝ, ‖(-Real.log (h x)) / (1 + x ^ 2)‖ₑ :=
      lintegral_mono_ae (Filter.Eventually.of_forall fun x ↦ Real.ofReal_le_eNorm _)
    exact hle.trans_lt hlog_int.2

/-- **Sharpness witness for the half-line Krein criterion**: the Dirac probability measure at `1`
is moment-determinate, demonstrating that strict positivity of the Lebesgue subdensity on an
unbounded half-line cannot be dropped. -/
theorem isMomentDeterminate_dirac_one_witness :
    IsMomentDeterminate (⟨Measure.dirac (1 : ℝ), Measure.dirac.isProbabilityMeasure⟩ :
      ProbabilityMeasure ℝ) :=
  isMomentDeterminate_of_isCompact_support (K := ({1} : Set ℝ)) isCompact_singleton (by simp)

end MainTheorems

end ProbabilityTheory
