module

public import PaperLib.Probability.SteinMethod.ExchangeablePair.ApproxLinearBound
public import PaperLib.Statistics.Nonparametric.EmpiricalCdf

import PaperLib.Probability.SteinMethod.ExchangeablePair.NormalBound
import PaperLib.Probability.SteinMethod.NormalEquation.Regularity
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Shao–Zhang Kolmogorov–Smirnov Normal Bounds for Exchangeable Pairs

Indicator Stein solution regularity, Mills-ratio bounds, and Shao–Zhang (2019) unbounded and
bounded-increment Kolmogorov–Smirnov normal approximation bounds for approximate-linear Stein
exchangeable pairs.

## Main declarations

* `ProbabilityTheory.IsApproxLinearSteinPair.kolmogorovSmirnovDist_map_gaussianReal_le` and
  `ProbabilityTheory.IsApproxLinearSteinPair.
    kolmogorovSmirnovDist_map_gaussianReal_le_of_abs_sub_le`
  provide the Shao–Zhang unbounded-increment and bounded-increment Kolmogorov–Smirnov normal
  approximation bounds.

## References

* Lê Vǎn Thành, Nguyen Ngoc Tu, *Error bounds in normal approximation for the squared-length of
  total spin in the mean field classical $N$-vector models*, arXiv:1903.02216 (2019) (source
  licensed under CC0 1.0).
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ContDiff ENNReal NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

/-! ### Indicator Stein Solution Regularity and Shao–Zhang Kolmogorov Bounds -/

section ShaoZhangKolmogorov

private lemma integrable_mul_of_bdd_left' {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {g h : Ω → ℝ} (hg : Measurable g) (hh : Integrable h P) {B : ℝ} (hB : ∀ x, |g x| ≤ B) :
    Integrable (fun x ↦ g x * h x) P :=
  (hh.norm.const_mul B).mono' (hg.aestronglyMeasurable.mul hh.1)
    (Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hB x) (abs_nonneg _))

private lemma integral_mul_eq_integral_mul_condExp'' {Ω : Type*} {m : MeasurableSpace Ω}
    [m₀ : MeasurableSpace Ω] (hm : m ≤ m₀) {P : Measure Ω} [IsFiniteMeasure P]
    {g Z : Ω → ℝ} (hg_meas : Measurable[m] g) (hg_bdd : ∃ B, ∀ x, |g x| ≤ B)
    (hZ_int : Integrable Z P) :
    ∫ x, g x * Z x ∂P = ∫ x, g x * (P[Z | m]) x ∂P := by
  obtain ⟨B, hB⟩ := hg_bdd
  have hgZ_int : Integrable (g * Z) P :=
    integrable_mul_of_bdd_left' (hg_meas.mono hm le_rfl) hZ_int hB
  calc ∫ x, g x * Z x ∂P
      = ∫ x, P[g * Z | m] x ∂P := (integral_condExp hm).symm
    _ = ∫ x, g x * (P[Z | m]) x ∂P :=
        integral_congr_ae
          (condExp_mul_of_stronglyMeasurable_left hg_meas.stronglyMeasurable hgZ_int hZ_int)

private noncomputable def indSteinSol (z : ℝ) : ℝ → ℝ :=
  normalSteinSol ((Set.Iic z).indicator (1 : ℝ → ℝ))

private noncomputable def indSteinDeriv (z w : ℝ) : ℝ :=
  w * indSteinSol z w + ((Set.Iic z).indicator (1 : ℝ → ℝ) w - cdf (gaussianReal 0 1) z)

private noncomputable def mulIndSteinDeriv (z t : ℝ) : ℝ :=
  if t < z then
    sqrt (2 * π) * (1 - cdf (gaussianReal 0 1) z) * exp (t ^ 2 / 2) *
      ((1 + t ^ 2) * cdf (gaussianReal 0 1) t + t * gaussianPDFReal 0 1 t)
  else if z < t then
    sqrt (2 * π) * cdf (gaussianReal 0 1) z * exp (t ^ 2 / 2) *
      ((1 + t ^ 2) * (1 - cdf (gaussianReal 0 1) t) - t * gaussianPDFReal 0 1 t)
  else 0

private lemma integrable_indicator_Iic_gaussianReal (z : ℝ) :
    Integrable ((Set.Iic z).indicator (1 : ℝ → ℝ)) (gaussianReal 0 1) :=
  (integrable_const (1 : ℝ)).indicator measurableSet_Iic

private lemma integral_indicator_Iic_gaussianReal (z : ℝ) :
    ∫ u, (Set.Iic z).indicator (1 : ℝ → ℝ) u ∂gaussianReal 0 1 = cdf (gaussianReal 0 1) z := by
  rw [integral_indicator_one measurableSet_Iic, cdf_eq_real]

private lemma integral_Ioi_exp_neg_half_sq (w : ℝ) :
    ∫ u in Ioi w, exp (-(u ^ 2 / 2)) = sqrt (2 * π) * (1 - cdf (gaussianReal 0 1) w) := by
  have hpi : 0 < 2 * π := mul_pos two_pos pi_pos
  have hc : sqrt (2 * π) ≠ 0 := (sqrt_pos.mpr hpi).ne'
  have hm := TauCeti.Probability.integral_Ioi_gaussianPDFReal_eq_cdf 0 one_ne_zero w
  simp only [zero_sub, NNReal.coe_one, sqrt_one, div_one,
    TauCeti.Probability.cdf_gaussianReal_zero_one_neg] at hm
  have hpdf : ∫ u in Ioi w, gaussianPDFReal 0 1 u =
      (sqrt (2 * π))⁻¹ * ∫ u in Ioi w, exp (-(u ^ 2 / 2)) := by
    simp_rw [TauCeti.Probability.gaussianPDFReal_zero_one, ← integral_const_mul]
  rw [hpdf] at hm
  calc ∫ u in Ioi w, exp (-(u ^ 2 / 2))
      = sqrt (2 * π) * ((sqrt (2 * π))⁻¹ * ∫ u in Ioi w, exp (-(u ^ 2 / 2))) := by
        field_simp [hc]
    _ = sqrt (2 * π) * (1 - cdf (gaussianReal 0 1) w) := by rw [hm]

private lemma indSteinSol_eq_of_le {z w : ℝ} (hw : w ≤ z) :
    indSteinSol z w =
      (1 - cdf (gaussianReal 0 1) z) * cdf (gaussianReal 0 1) w / gaussianPDFReal 0 1 w := by
  dsimp only [indSteinSol]
  rw [normalSteinSol_eq_inv_gaussianPDFReal_mul_integral, integral_indicator_Iic_gaussianReal]
  have hset : (∫ u in Iic w, ((Set.Iic z).indicator (1 : ℝ → ℝ) u - cdf (gaussianReal 0 1) z) *
      gaussianPDFReal 0 1 u) =
      (1 - cdf (gaussianReal 0 1) z) * ∫ u in Iic w, gaussianPDFReal 0 1 u := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Iic fun u (hu : u ≤ w) ↦ ?_
    rw [indicator_of_mem (mem_Iic.mpr (hu.trans hw)), Pi.one_apply]
  have hcdf_w : ∫ u in Iic w, gaussianPDFReal 0 1 u = cdf (gaussianReal 0 1) w := by
    rw [TauCeti.Probability.integral_Iic_gaussianPDFReal 0 one_ne_zero w,
      TauCeti.Probability.cdf_gaussianReal_zero_one]; simp
  rw [hset, hcdf_w, div_eq_inv_mul]

private lemma indSteinSol_eq_of_gt {z w : ℝ} (hw : z < w) :
    indSteinSol z w =
      cdf (gaussianReal 0 1) z * (1 - cdf (gaussianReal 0 1) w) / gaussianPDFReal 0 1 w := by
  dsimp only [indSteinSol]
  rw [normalSteinSol_eq_neg_exp_mul_setIntegral_Ioi (integrable_indicator_Iic_gaussianReal z),
    integral_indicator_Iic_gaussianReal]
  have hset : (∫ u in Ioi w, ((Set.Iic z).indicator (1 : ℝ → ℝ) u - cdf (gaussianReal 0 1) z) *
      exp (-(u ^ 2 / 2))) =
      (-cdf (gaussianReal 0 1) z) * ∫ u in Ioi w, exp (-(u ^ 2 / 2)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : w < u) ↦ ?_
    rw [indicator_of_notMem (notMem_Iic.mpr (hw.trans hu))]; ring
  rw [hset, integral_Ioi_exp_neg_half_sq, TauCeti.Probability.gaussianPDFReal_zero_one]
  have hc : sqrt (2 * π) ≠ 0 := (sqrt_pos.mpr (mul_pos two_pos pi_pos)).ne'
  have hexp : exp (w ^ 2 / 2) * exp (-(w ^ 2 / 2)) = 1 := by
    rw [← exp_add, add_neg_cancel, exp_zero]
  field_simp [hc]
  linear_combination cdf (gaussianReal 0 1) z * (1 - cdf (gaussianReal 0 1) w) * hexp

private lemma continuous_gaussianPDFReal_zero_one : Continuous (gaussianPDFReal 0 1) := by
  have heq : gaussianPDFReal 0 1 = fun w ↦ (sqrt (2 * π))⁻¹ * exp (-(w ^ 2 / 2)) :=
    funext TauCeti.Probability.gaussianPDFReal_zero_one
  rw [heq]; fun_prop

private lemma continuous_indSteinSol (z : ℝ) : Continuous (indSteinSol z) := by
  have hc_cdf : Continuous (cdf (gaussianReal 0 1)) := Differentiable.continuous fun w ↦
    (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero w).differentiableAt
  have hpdf_ne : ∀ w, gaussianPDFReal 0 1 w ≠ 0 := fun w ↦
    (gaussianPDFReal_pos 0 1 w one_ne_zero).ne'
  have heq : indSteinSol z = fun w ↦
      if w ≤ z then (1 - cdf (gaussianReal 0 1) z) * cdf (gaussianReal 0 1) w /
        gaussianPDFReal 0 1 w
      else cdf (gaussianReal 0 1) z * (1 - cdf (gaussianReal 0 1) w) / gaussianPDFReal 0 1 w :=
    funext fun w ↦ by
      split_ifs with hw
      · exact indSteinSol_eq_of_le hw
      · push Not at hw; exact indSteinSol_eq_of_gt hw
  rw [heq]
  exact Continuous.if_le
    ((continuous_const.mul hc_cdf).div continuous_gaussianPDFReal_zero_one hpdf_ne)
    ((continuous_const.mul (continuous_const.sub hc_cdf)).div
      continuous_gaussianPDFReal_zero_one hpdf_ne)
    continuous_id continuous_const fun w hw ↦ by rw [hw]; ring

private lemma indSteinSol_nonneg (z w : ℝ) : 0 ≤ indSteinSol z w := by
  have hφ_pos : 0 < gaussianPDFReal 0 1 w := gaussianPDFReal_pos 0 1 w one_ne_zero
  rcases le_or_gt w z with hw | hw
  · rw [indSteinSol_eq_of_le hw]
    exact div_nonneg (mul_nonneg
      (sub_nonneg.mpr (TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero z).le)
      (TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero w).le) hφ_pos.le
  · rw [indSteinSol_eq_of_gt hw]
    exact div_nonneg (mul_nonneg
      (TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero z).le
      (sub_nonneg.mpr (TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero w).le)) hφ_pos.le

private lemma mul_one_sub_cdf_div_gaussianPDFReal_le_one (w : ℝ) :
    w * (1 - cdf (gaussianReal 0 1) w) / gaussianPDFReal 0 1 w ≤ 1 := by
  have hφ_pos : 0 < gaussianPDFReal 0 1 w := gaussianPDFReal_pos 0 1 w one_ne_zero
  rw [div_le_one hφ_pos]
  rcases le_or_gt w 0 with hw | hw
  · exact (mul_nonpos_of_nonpos_of_nonneg hw
      (sub_nonneg.mpr (TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero w).le)).trans
      hφ_pos.le
  · have hpi : 0 < 2 * π := mul_pos two_pos pi_pos
    have hc : sqrt (2 * π) ≠ 0 := (sqrt_pos.mpr hpi).ne'
    have hint_u : Integrable (fun u : ℝ ↦ u * gaussianPDFReal 0 1 u) volume := by
      have h1 : Integrable (id : ℝ → ℝ) (gaussianReal 0 1) :=
        (memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl
      rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, integrable_withDensity_iff
        (measurable_gaussianPDF 0 1) (ae_of_all _ fun _ ↦ gaussianPDF_lt_top)] at h1
      refine h1.congr (Eventually.of_forall fun u ↦ ?_)
      simp [gaussianPDF, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 1 u)]
    have hdom : IntegrableOn (fun u ↦ (u / w) * exp (-(u ^ 2 / 2))) (Ioi w) := by
      refine ((hint_u.norm.const_mul (sqrt (2 * π) / w)).integrableOn).mono'
        (by fun_prop) (ae_restrict_mem measurableSet_Ioi |>.mono fun u (hu : w < u) ↦ ?_)
      rw [TauCeti.Probability.gaussianPDFReal_zero_one, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos (mul_pos (div_pos (hu.trans' hw) hw) (exp_pos _)),
        abs_of_pos (mul_pos (hu.trans' hw) (mul_pos (inv_pos.mpr (sqrt_pos.mpr hpi)) (exp_pos _)))]
      field_simp [hc, hw.ne']
      exact le_rfl
    have hftc : ∫ u in Ioi w, (u / w) * exp (-(u ^ 2 / 2)) = w⁻¹ * exp (-(w ^ 2 / 2)) := by
      have hd : ∀ u ∈ Ici w, HasDerivAt (fun s ↦ -(w⁻¹ * exp (-(s ^ 2 / 2))))
          ((u / w) * exp (-(u ^ 2 / 2))) u := fun u _ ↦ by
        have h1 : HasDerivAt (fun s : ℝ ↦ -(s ^ 2 / 2)) (-u) u :=
          (((hasDerivAt_pow 2 u).div_const 2).neg).congr_deriv (by ring)
        refine ((((Real.hasDerivAt_exp (-(u ^ 2 / 2))).comp u h1).const_mul w⁻¹).neg).congr_deriv ?_
        field_simp [hw.ne']
      have hlim : Tendsto (fun s : ℝ ↦ -(w⁻¹ * exp (-(s ^ 2 / 2)))) atTop (𝓝 0) := by
        have hsq : Tendsto (fun s : ℝ ↦ -(s ^ 2 / 2)) atTop atBot :=
          tendsto_neg_atTop_atBot.comp
            ((tendsto_pow_atTop (α := ℝ) two_ne_zero).atTop_div_const two_pos)
        simpa using ((Real.tendsto_exp_atBot.comp hsq).const_mul w⁻¹).neg
      simpa using integral_Ioi_of_hasDerivAt_of_tendsto' hd hdom hlim
    have hint_le : ∫ u in Ioi w, exp (-(u ^ 2 / 2)) ≤ w⁻¹ * exp (-(w ^ 2 / 2)) := by
      rw [← hftc]
      refine setIntegral_mono_on
        (((integrable_gaussianPDFReal 0 1).const_mul (sqrt (2 * π))).integrableOn.congr_fun
          (fun u _ ↦ by
            dsimp only
            rw [TauCeti.Probability.gaussianPDFReal_zero_one, ← mul_assoc,
              mul_inv_cancel₀ hc, one_mul]) measurableSet_Ioi)
        hdom measurableSet_Ioi fun u (hu : w < u) ↦ ?_
      have huw : 1 ≤ u / w := (one_le_div hw).mpr hu.le
      nlinarith [exp_pos (-(u ^ 2 / 2))]
    rw [← le_div_iff₀' hw]
    have h1sub : 1 - (cdf (gaussianReal 0 1) w : ℝ) =
        (sqrt (2 * π))⁻¹ * ∫ u in Ioi w, exp (-(u ^ 2 / 2)) := by
      rw [integral_Ioi_exp_neg_half_sq, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]
    rw [h1sub, TauCeti.Probability.gaussianPDFReal_zero_one, div_eq_inv_mul, ← mul_assoc]
    exact (mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr (sqrt_nonneg _))).trans_eq (by ring)

private lemma neg_mul_cdf_div_gaussianPDFReal_le_one (w : ℝ) :
    (-w) * cdf (gaussianReal 0 1) w / gaussianPDFReal 0 1 w ≤ 1 := by
  have h := mul_one_sub_cdf_div_gaussianPDFReal_le_one (-w)
  rwa [TauCeti.Probability.cdf_gaussianReal_zero_one_neg,
    TauCeti.Probability.gaussianPDFReal_zero_neg, sub_sub_cancel] at h

private lemma cdf_mul_one_sub_cdf_div_gaussianPDFReal_le_one (w : ℝ) :
    cdf (gaussianReal 0 1) w * (1 - cdf (gaussianReal 0 1) w) / gaussianPDFReal 0 1 w ≤ 1 := by
  wlog hw : 0 ≤ w generalizing w
  · push Not at hw
    have h := this (-w) (neg_nonneg.mpr hw.le)
    rwa [TauCeti.Probability.cdf_gaussianReal_zero_one_neg,
      TauCeti.Probability.gaussianPDFReal_zero_neg, sub_sub_cancel, mul_comm] at h
  have hpi : 0 < 2 * π := mul_pos two_pos pi_pos
  have hφ_pos : 0 < gaussianPDFReal 0 1 w := gaussianPDFReal_pos 0 1 w one_ne_zero
  rw [div_le_one hφ_pos]
  have hmills : w * (1 - cdf (gaussianReal 0 1) w) ≤ gaussianPDFReal 0 1 w :=
    (div_le_one hφ_pos).mp (mul_one_sub_cdf_div_gaussianPDFReal_le_one w)
  have h1sub_nn : 0 ≤ 1 - (cdf (gaussianReal 0 1) w : ℝ) :=
    sub_nonneg.mpr (TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero w).le
  by_cases hw1 : 1 ≤ w
  · have hcdf_le1 : (cdf (gaussianReal 0 1) w : ℝ) ≤ 1 := cdf_le_one _ w; nlinarith
  · push Not at hw1
    by_cases hw9 : 9 / 10 ≤ w
    · have hcdf1 : (cdf (gaussianReal 0 1) 1 : ℝ) ≤ 9 / 10 := by
        have hinc : (cdf (gaussianReal 0 1) 1 : ℝ) - cdf (gaussianReal 0 1) 0 =
            ∫ t in (0 : ℝ)..1, gaussianPDFReal 0 1 t :=
          (intervalIntegral.integral_eq_sub_of_hasDerivAt
            (fun t _ ↦ TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero t)
            (integrable_gaussianPDFReal 0 1).intervalIntegrable).symm
        have hle0 : ∫ t in (0 : ℝ)..1, gaussianPDFReal 0 1 t ≤ gaussianPDFReal 0 1 0 := by
          calc ∫ t in (0 : ℝ)..1, gaussianPDFReal 0 1 t
              ≤ ∫ _ in (0 : ℝ)..1, gaussianPDFReal 0 1 0 :=
                intervalIntegral.integral_mono_on zero_le_one
                  (integrable_gaussianPDFReal 0 1).intervalIntegrable
                  intervalIntegrable_const fun t _ ↦ by
                    rw [TauCeti.Probability.gaussianPDFReal_zero_one,
                      TauCeti.Probability.gaussianPDFReal_zero_one]
                    simp only [zero_pow two_ne_zero, zero_div, neg_zero, exp_zero, mul_one]
                    exact mul_le_of_le_one_right (by positivity)
                      (exp_le_one_iff.mpr (by nlinarith [sq_nonneg t]))
            _ = gaussianPDFReal 0 1 0 := by simp
        have hφ0 : gaussianPDFReal 0 1 0 ≤ 2 / 5 := by
          rw [TauCeti.Probability.gaussianPDFReal_zero_one]
          simp only [zero_pow two_ne_zero, zero_div, neg_zero, exp_zero, mul_one]
          rw [inv_le_comm₀ (sqrt_pos.mpr hpi) (by positivity)]
          exact le_sqrt_of_sq_le (by linarith [pi_gt_d4])
        have h0 : (cdf (gaussianReal 0 1) 0 : ℝ) = 1 / 2 :=
          TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero
        linarith
      have hcdfw : (cdf (gaussianReal 0 1) w : ℝ) ≤ 9 / 10 :=
        ((monotone_cdf (gaussianReal 0 1)) hw1.le).trans hcdf1
      nlinarith
    · push Not at hw9
      have hquad : (cdf (gaussianReal 0 1) w : ℝ) * (1 - cdf (gaussianReal 0 1) w) ≤ 1 / 4 := by
        nlinarith [sq_nonneg ((cdf (gaussianReal 0 1) w : ℝ) - 1 / 2)]
      have hφ_ge : (1 / 4 : ℝ) ≤ gaussianPDFReal 0 1 w := by
        rw [TauCeti.Probability.gaussianPDFReal_zero_one, exp_neg, ← mul_inv,
          le_inv_comm₀ (by positivity) (by positivity)]
        set u : ℝ := w ^ 2 / 2
        have hu_nn : 0 ≤ u := by positivity
        have hu_hi : u ≤ 81 / 200 := by dsimp only [u]; nlinarith
        have hderiv : ∀ s : ℝ, HasDerivAt (fun t ↦ 1 + t + t ^ 2 - exp t)
            (1 + 2 * s - exp s) s := fun s ↦ by
          convert (((hasDerivAt_id' s).const_add 1).add (hasDerivAt_pow 2 s)).sub
            (Real.hasDerivAt_exp s) using 1; ring
        have hm := monotoneOn_of_deriv_nonneg (convex_Icc (0 : ℝ) (1 / 2))
          (Differentiable.continuous fun s ↦ (hderiv s).differentiableAt).continuousOn
          (fun s _ ↦ (hderiv s).differentiableAt.differentiableWithinAt) fun s hs ↦ by
            rw [interior_Icc] at hs; rw [(hderiv s).deriv]
            have hprod : exp s * (1 - s) ≤ 1 := by
              calc exp s * (1 - s) ≤ exp s * exp (-s) :=
                    mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp (-s)]) (exp_pos _).le
                _ = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
            have hprod2 : exp s * (1 - s) ≤ (1 + 2 * s) * (1 - s) := by nlinarith [hs.1, hs.2]
            exact sub_nonneg.mpr (le_of_mul_le_mul_right hprod2 (by linarith [hs.2]))
        have h0 : (0 : ℝ) ≤ 1 + u + u ^ 2 - exp u := by
          simpa using hm ⟨le_rfl, by norm_num⟩ ⟨hu_nn, by linarith⟩ hu_nn
        have hsqrt : sqrt (2 * π) ≤ 251 / 100 :=
          sqrt_le_iff.mpr ⟨by positivity, by linarith [pi_lt_d4]⟩
        nlinarith [sqrt_nonneg (2 * π), exp_pos u]
      linarith

private lemma indSteinSol_le_one (z w : ℝ) : indSteinSol z w ≤ 1 := by
  have hφ_pos : 0 < gaussianPDFReal 0 1 w := gaussianPDFReal_pos 0 1 w one_ne_zero
  rcases le_or_gt w z with hw | hw
  · rw [indSteinSol_eq_of_le hw]
    have hnum : (1 - (cdf (gaussianReal 0 1) z : ℝ)) * cdf (gaussianReal 0 1) w ≤
        cdf (gaussianReal 0 1) w * (1 - cdf (gaussianReal 0 1) w) := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (sub_le_sub_left (monotone_cdf (gaussianReal 0 1) hw) 1)
        (TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero w).le
    exact (div_le_div_of_nonneg_right hnum hφ_pos.le).trans
      (cdf_mul_one_sub_cdf_div_gaussianPDFReal_le_one w)
  · rw [indSteinSol_eq_of_gt hw]
    have hnum : (cdf (gaussianReal 0 1) z : ℝ) * (1 - cdf (gaussianReal 0 1) w) ≤
        cdf (gaussianReal 0 1) w * (1 - cdf (gaussianReal 0 1) w) :=
      mul_le_mul_of_nonneg_right (monotone_cdf (gaussianReal 0 1) hw.le)
        (sub_nonneg.mpr (TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero w).le)
    exact (div_le_div_of_nonneg_right hnum hφ_pos.le).trans
      (cdf_mul_one_sub_cdf_div_gaussianPDFReal_le_one w)

private lemma abs_mul_indSteinSol_le_one (z u : ℝ) : |u * indSteinSol z u| ≤ 1 := by
  have hφ_pos : 0 < gaussianPDFReal 0 1 u := gaussianPDFReal_pos 0 1 u one_ne_zero
  rw [abs_mul, abs_of_nonneg (indSteinSol_nonneg z u)]
  rcases le_or_gt u z with huz | huz
  · rw [indSteinSol_eq_of_le huz, ← mul_div_assoc, div_le_one hφ_pos]
    rcases le_or_gt u 0 with hu0 | hu0
    · rw [abs_of_nonpos hu0]
      have hneg := (div_le_one hφ_pos).mp (neg_mul_cdf_div_gaussianPDFReal_le_one u)
      have h1z : 1 - (cdf (gaussianReal 0 1) z : ℝ) ≤ 1 :=
        sub_le_self 1 (TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero z).le
      nlinarith [TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero u,
        sub_nonneg.mpr (TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero z).le]
    · rw [abs_of_pos hu0]
      have hm := (div_le_one hφ_pos).mp (mul_one_sub_cdf_div_gaussianPDFReal_le_one u)
      have hmono : 1 - (cdf (gaussianReal 0 1) z : ℝ) ≤ 1 - cdf (gaussianReal 0 1) u :=
        sub_le_sub_left (monotone_cdf (gaussianReal 0 1) huz) 1
      have hcdf1 : (cdf (gaussianReal 0 1) u : ℝ) ≤ 1 := cdf_le_one _ u
      have hprod : (1 - (cdf (gaussianReal 0 1) z : ℝ)) * cdf (gaussianReal 0 1) u ≤
          1 - cdf (gaussianReal 0 1) u := by
        nlinarith [TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero u]
      nlinarith
  · rw [indSteinSol_eq_of_gt huz, ← mul_div_assoc, div_le_one hφ_pos]
    rcases le_or_gt 0 u with hu0 | hu0
    · rw [abs_of_nonneg hu0]
      have hm := (div_le_one hφ_pos).mp (mul_one_sub_cdf_div_gaussianPDFReal_le_one u)
      have hz1 : (cdf (gaussianReal 0 1) z : ℝ) ≤ 1 := cdf_le_one _ z
      nlinarith [TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero z,
        sub_nonneg.mpr (TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero u).le]
    · rw [abs_of_neg hu0]
      have hneg := (div_le_one hφ_pos).mp (neg_mul_cdf_div_gaussianPDFReal_le_one u)
      have hmono : (cdf (gaussianReal 0 1) z : ℝ) ≤ cdf (gaussianReal 0 1) u :=
        monotone_cdf (gaussianReal 0 1) huz.le
      have h1sub1 : 1 - (cdf (gaussianReal 0 1) u : ℝ) ≤ 1 :=
        sub_le_self 1 (TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero u).le
      have hprod : (cdf (gaussianReal 0 1) z : ℝ) * (1 - cdf (gaussianReal 0 1) u) ≤
          cdf (gaussianReal 0 1) u := by
        nlinarith [sub_nonneg.mpr (TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero u).le]
      nlinarith

private lemma hasDerivAt_indSteinSol {z w : ℝ} (hw : w ≠ z) :
    HasDerivAt (indSteinSol z) (indSteinDeriv z w) w := by
  have hφ_pos : 0 < gaussianPDFReal 0 1 w := gaussianPDFReal_pos 0 1 w one_ne_zero
  have hd_φ : HasDerivAt (gaussianPDFReal 0 1) (-w * gaussianPDFReal 0 1 w) w := by
    simpa only [sub_zero, NNReal.coe_one, div_one] using
      TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 w
  have hd_Φ : HasDerivAt (cdf (gaussianReal 0 1)) (gaussianPDFReal 0 1 w) w :=
    TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero w
  rcases lt_or_gt_of_ne hw with hlt | hgt
  · exact (((hd_Φ.const_mul (1 - cdf (gaussianReal 0 1) z)).div hd_φ
      hφ_pos.ne').congr_deriv (by
        dsimp only [indSteinDeriv]
        rw [indSteinSol_eq_of_le hlt.le, indicator_of_mem (mem_Iic.mpr hlt.le), Pi.one_apply]
        field_simp [hφ_pos.ne']; ring)).congr_of_eventuallyEq
      (Filter.mem_of_superset (Iio_mem_nhds hlt) fun t (ht : t < z) ↦ indSteinSol_eq_of_le ht.le)
  · exact ((((hd_Φ.const_sub 1).const_mul (cdf (gaussianReal 0 1) z)).div hd_φ
      hφ_pos.ne').congr_deriv (by
        dsimp only [indSteinDeriv]
        rw [indSteinSol_eq_of_gt hgt, indicator_of_notMem (notMem_Iic.mpr hgt)]
        field_simp [hφ_pos.ne']; ring)).congr_of_eventuallyEq
      (Filter.mem_of_superset (Ioi_mem_nhds hgt) fun t (ht : z < t) ↦ indSteinSol_eq_of_gt ht)

private lemma abs_indSteinDeriv_le_one (z w : ℝ) : |indSteinDeriv z w| ≤ 1 := by
  have hφ_pos : 0 < gaussianPDFReal 0 1 w := gaussianPDFReal_pos 0 1 w one_ne_zero
  rcases le_or_gt w z with hw | hw
  · have hform : indSteinDeriv z w =
        (1 - cdf (gaussianReal 0 1) z) *
          (1 + w * cdf (gaussianReal 0 1) w / gaussianPDFReal 0 1 w) := by
      dsimp only [indSteinDeriv]
      rw [indSteinSol_eq_of_le hw, indicator_of_mem (mem_Iic.mpr hw), Pi.one_apply]; ring
    have h1 : 0 ≤ 1 + w * cdf (gaussianReal 0 1) w / gaussianPDFReal 0 1 w := by
      have hneg := neg_mul_cdf_div_gaussianPDFReal_le_one w
      have heq : (-w) * cdf (gaussianReal 0 1) w / gaussianPDFReal 0 1 w =
          -(w * cdf (gaussianReal 0 1) w / gaussianPDFReal 0 1 w) := by ring
      linarith
    rw [hform, abs_of_nonneg (mul_nonneg
      (sub_nonneg.mpr (TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero z).le) h1)]
    rcases le_or_gt w 0 with hw0 | hw0
    · have hle0 : w * cdf (gaussianReal 0 1) w / gaussianPDFReal 0 1 w ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hw0
          (TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero w).le) hφ_pos.le
      have h1z : 0 ≤ 1 - (cdf (gaussianReal 0 1) z : ℝ) :=
        sub_nonneg.mpr (TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero z).le
      have h1z' : 1 - (cdf (gaussianReal 0 1) z : ℝ) ≤ 1 :=
        sub_le_self 1 (TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero z).le
      nlinarith
    · have hmono : 1 - (cdf (gaussianReal 0 1) z : ℝ) ≤ 1 - cdf (gaussianReal 0 1) w :=
        sub_le_sub_left (monotone_cdf (gaussianReal 0 1) hw) 1
      have hstep := mul_le_mul_of_nonneg_right hmono h1
      have hid : (1 - cdf (gaussianReal 0 1) w) *
          (1 + w * cdf (gaussianReal 0 1) w / gaussianPDFReal 0 1 w) =
          1 - cdf (gaussianReal 0 1) w *
            (1 - w * (1 - cdf (gaussianReal 0 1) w) / gaussianPDFReal 0 1 w) := by
        field_simp [hφ_pos.ne']; ring
      have htail : 0 ≤ cdf (gaussianReal 0 1) w *
          (1 - w * (1 - cdf (gaussianReal 0 1) w) / gaussianPDFReal 0 1 w) :=
        mul_nonneg (TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero w).le
          (sub_nonneg.mpr (mul_one_sub_cdf_div_gaussianPDFReal_le_one w))
      linarith
  · have hform : indSteinDeriv z w =
        -(cdf (gaussianReal 0 1) z *
          (1 - w * (1 - cdf (gaussianReal 0 1) w) / gaussianPDFReal 0 1 w)) := by
      dsimp only [indSteinDeriv]
      rw [indSteinSol_eq_of_gt hw, indicator_of_notMem (notMem_Iic.mpr hw)]; ring
    have h1 : 0 ≤ 1 - w * (1 - cdf (gaussianReal 0 1) w) / gaussianPDFReal 0 1 w :=
      sub_nonneg.mpr (mul_one_sub_cdf_div_gaussianPDFReal_le_one w)
    rw [hform, abs_neg, abs_of_nonneg (mul_nonneg
      (TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero z).le h1)]
    rcases le_or_gt 0 w with hw0 | hw0
    · have hge0 : 0 ≤ w * (1 - cdf (gaussianReal 0 1) w) / gaussianPDFReal 0 1 w :=
        div_nonneg (mul_nonneg hw0
          (sub_nonneg.mpr (TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero w).le))
          hφ_pos.le
      have hz_nn : 0 ≤ (cdf (gaussianReal 0 1) z : ℝ) :=
        (TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero z).le
      have hz_le1 : (cdf (gaussianReal 0 1) z : ℝ) ≤ 1 := cdf_le_one _ z
      nlinarith
    · have hstep := mul_le_mul_of_nonneg_right (monotone_cdf (gaussianReal 0 1) hw.le) h1
      have hid : cdf (gaussianReal 0 1) w *
          (1 - w * (1 - cdf (gaussianReal 0 1) w) / gaussianPDFReal 0 1 w) =
          1 - (1 - cdf (gaussianReal 0 1) w) *
            (1 + w * cdf (gaussianReal 0 1) w / gaussianPDFReal 0 1 w) := by
        field_simp [hφ_pos.ne']; ring
      have hneg := neg_mul_cdf_div_gaussianPDFReal_le_one w
      have heq : (-w) * cdf (gaussianReal 0 1) w / gaussianPDFReal 0 1 w =
          -(w * cdf (gaussianReal 0 1) w / gaussianPDFReal 0 1 w) := by ring
      have htail : 0 ≤ (1 - cdf (gaussianReal 0 1) w) *
          (1 + w * cdf (gaussianReal 0 1) w / gaussianPDFReal 0 1 w) :=
        mul_nonneg
          (sub_nonneg.mpr (TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero w).le)
          (by linarith)
      linarith

private lemma measurable_indSteinDeriv (z : ℝ) : Measurable (indSteinDeriv z) := by
  change Measurable fun w ↦
    w * indSteinSol z w + ((Set.Iic z).indicator (1 : ℝ → ℝ) w - cdf (gaussianReal 0 1) z)
  exact (measurable_id.mul (continuous_indSteinSol z).measurable).add
    ((measurable_const.indicator measurableSet_Iic).sub measurable_const)

private lemma intervalIntegrable_indSteinDeriv (z a b : ℝ) :
    IntervalIntegrable (indSteinDeriv z) volume a b :=
  (IntegrableOn.of_bound (by simp)
    (measurable_indSteinDeriv z).aestronglyMeasurable 1
    (ae_of_all _ fun w ↦ by
      rw [Real.norm_eq_abs]; exact abs_indSteinDeriv_le_one z w)).intervalIntegrable

private lemma sub_eq_intervalIntegral_of_hasDerivAt_ne {f df : ℝ → ℝ} {z : ℝ}
    (hcont : Continuous f) (hint : ∀ a b, IntervalIntegrable df volume a b)
    (hd : ∀ w ≠ z, HasDerivAt f (df w) w) (a b : ℝ) :
    f b - f a = ∫ t in a..b, df t := by
  wlog hab : a ≤ b generalizing a b
  · push Not at hab; rw [intervalIntegral.integral_symm, ← this b a hab.le, neg_sub]
  by_cases hza : z ≤ a
  · exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hcont.continuousOn
      (fun t ht ↦ hd t (by linarith [ht.1])) (hint a b)).symm
  · push Not at hza
    by_cases hbz : b ≤ z
    · exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hcont.continuousOn
        (fun t ht ↦ hd t (by linarith [ht.2])) (hint a b)).symm
    · push Not at hbz
      have h1 : f z - f a = ∫ t in a..z, df t :=
        (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hza.le hcont.continuousOn
          (fun t ht ↦ hd t (by linarith [ht.2])) (hint a z)).symm
      have h2 : f b - f z = ∫ t in z..b, df t :=
        (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hbz.le hcont.continuousOn
          (fun t ht ↦ hd t (by linarith [ht.1])) (hint z b)).symm
      rw [← intervalIntegral.integral_add_adjacent_intervals (hint a z) (hint z b), ← h1, ← h2]
      ring

private lemma indSteinSol_sub_eq_intervalIntegral (z a b : ℝ) :
    indSteinSol z b - indSteinSol z a = ∫ t in a..b, indSteinDeriv z t :=
  sub_eq_intervalIntegral_of_hasDerivAt_ne (continuous_indSteinSol z)
    (intervalIntegrable_indSteinDeriv z) (fun _ hw ↦ hasDerivAt_indSteinSol hw) a b

private lemma green_coeff_right_nonneg' (x : ℝ) :
    0 ≤ (1 + x ^ 2) * (1 - cdf (gaussianReal 0 1) x) - x * gaussianPDFReal 0 1 x := by
  have hpi : 0 < 2 * π := mul_pos two_pos pi_pos
  let f : ℝ → ℝ := fun t ↦ (1 + t ^ 2) * (1 - cdf (gaussianReal 0 1) t) - t * gaussianPDFReal 0 1 t
  have hfd : ∀ t, HasDerivAt f
      (2 * (t * (1 - cdf (gaussianReal 0 1) t) - gaussianPDFReal 0 1 t)) t := fun t ↦ by
    have hp := TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 t
    simp only [sub_zero, NNReal.coe_one, div_one] at hp
    convert (((hasDerivAt_pow 2 t).const_add 1).mul
      ((TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero t).const_sub 1)).sub
      ((hasDerivAt_id' t).mul hp) using 1; ring
  have hanti : Antitone f := antitone_of_deriv_nonpos (fun t ↦ (hfd t).differentiableAt)
    fun t ↦ by
      rw [(hfd t).deriv]
      have hm : t * (1 - cdf (gaussianReal 0 1) t) ≤ gaussianPDFReal 0 1 t :=
        (div_le_one (gaussianPDFReal_pos 0 1 t one_ne_zero)).mp
          (mul_one_sub_cdf_div_gaussianPDFReal_le_one t)
      linarith
  have hpdf1 : Tendsto (fun t : ℝ ↦ t * gaussianPDFReal 0 1 t) atTop (𝓝 0) := by
    have hsq : Tendsto (fun t : ℝ ↦ t ^ 2 / 2) atTop atTop :=
      (tendsto_pow_atTop (α := ℝ) two_ne_zero).atTop_div_const two_pos
    have h1 : Tendsto (fun t : ℝ ↦ (2 : ℝ) * (sqrt (2 * π))⁻¹ *
        ((t ^ 2 / 2) * exp (-(t ^ 2 / 2)))) atTop (𝓝 0) := by
      simpa [Function.comp_def] using ((tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
        hsq).const_mul ((2 : ℝ) * (sqrt (2 * π))⁻¹)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
      ((eventually_ge_atTop (1 : ℝ)).mono fun t ht ↦
        mul_nonneg (zero_le_one.trans ht) (gaussianPDFReal_nonneg 0 1 t))
      ((eventually_ge_atTop (1 : ℝ)).mono fun t ht ↦ ?_)
    rw [TauCeti.Probability.gaussianPDFReal_zero_one]
    exact (mul_le_mul_of_nonneg_right (by nlinarith : t ≤ 2 * (t ^ 2 / 2))
      (by positivity)).trans_eq (by ring)
  have htail : Tendsto (fun t : ℝ ↦ t ^ 2 * (1 - cdf (gaussianReal 0 1) t)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hpdf1
      ((eventually_ge_atTop (1 : ℝ)).mono fun t _ ↦ mul_nonneg (sq_nonneg t)
        (sub_nonneg.mpr (TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero t).le))
      ((eventually_ge_atTop (1 : ℝ)).mono fun t ht ↦ by
        have h2 : t * (1 - cdf (gaussianReal 0 1) t) ≤ gaussianPDFReal 0 1 t :=
          (div_le_one (gaussianPDFReal_pos 0 1 t one_ne_zero)).mp
            (mul_one_sub_cdf_div_gaussianPDFReal_le_one t)
        calc t ^ 2 * (1 - (cdf (gaussianReal 0 1) t : ℝ))
            = t * (t * (1 - cdf (gaussianReal 0 1) t)) := by ring
          _ ≤ t * gaussianPDFReal 0 1 t := mul_le_mul_of_nonneg_left h2 (zero_le_one.trans ht))
  have hcdf0 : Tendsto (fun t : ℝ ↦ 1 - (cdf (gaussianReal 0 1) t : ℝ)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_cdf_atTop (gaussianReal 0 1))
  have hlim : Tendsto f atTop (𝓝 0) := by
    simpa using ((hcdf0.add htail).sub hpdf1).congr fun t ↦ by dsimp only [f]; ring
  exact le_of_tendsto hlim (eventually_atTop.mpr ⟨x, fun s hs ↦ hanti hs⟩)

private lemma mulIndSteinDeriv_nonneg (z t : ℝ) : 0 ≤ mulIndSteinDeriv z t := by
  have hpi : 0 < 2 * π := mul_pos two_pos pi_pos
  dsimp only [mulIndSteinDeriv]
  split_ifs with hlt hgt
  · refine mul_nonneg
      (mul_nonneg (mul_nonneg (sqrt_nonneg _)
        (sub_nonneg.mpr (TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero z).le))
        (exp_nonneg _)) ?_
    have h := green_coeff_right_nonneg' (-t)
    rw [TauCeti.Probability.cdf_gaussianReal_zero_one_neg,
      TauCeti.Probability.gaussianPDFReal_zero_neg] at h; linarith
  · exact mul_nonneg
      (mul_nonneg (mul_nonneg (sqrt_nonneg _)
        (TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero z).le)
        (exp_nonneg _))
      (green_coeff_right_nonneg' t)
  · exact le_rfl

private lemma measurable_mulIndSteinDeriv (z : ℝ) : Measurable (mulIndSteinDeriv z) := by
  have hc_cdf : Continuous (cdf (gaussianReal 0 1)) := Differentiable.continuous fun w ↦
    (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero w).differentiableAt
  have hc_pdf := continuous_gaussianPDFReal_zero_one
  change Measurable fun t ↦
    if t < z then
      sqrt (2 * π) * (1 - cdf (gaussianReal 0 1) z) * exp (t ^ 2 / 2) *
        ((1 + t ^ 2) * cdf (gaussianReal 0 1) t + t * gaussianPDFReal 0 1 t)
    else if z < t then
      sqrt (2 * π) * cdf (gaussianReal 0 1) z * exp (t ^ 2 / 2) *
        ((1 + t ^ 2) * (1 - cdf (gaussianReal 0 1) t) - t * gaussianPDFReal 0 1 t)
    else 0
  exact Measurable.ite measurableSet_Iio (by fun_prop)
    (Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const)

private lemma hasDerivAt_mul_indSteinSol {z w : ℝ} (hw : w ≠ z) :
    HasDerivAt (fun t ↦ t * indSteinSol z t) (mulIndSteinDeriv z w) w := by
  have hpi : 0 < 2 * π := mul_pos two_pos pi_pos
  have hc : sqrt (2 * π) ≠ 0 := (sqrt_pos.mpr hpi).ne'
  have hinv_phi : (gaussianPDFReal 0 1 w)⁻¹ = sqrt (2 * π) * exp (w ^ 2 / 2) := by
    rw [TauCeti.Probability.gaussianPDFReal_zero_one, mul_inv, inv_inv, ← exp_neg, neg_neg]
  have hphi_exp : exp (w ^ 2 / 2) * gaussianPDFReal 0 1 w = (sqrt (2 * π))⁻¹ := by
    rw [TauCeti.Probability.gaussianPDFReal_zero_one, ← mul_assoc, mul_comm (exp _),
      mul_assoc, ← exp_add, add_neg_cancel, exp_zero, mul_one]
  refine ((hasDerivAt_id' w).mul (hasDerivAt_indSteinSol hw)).congr_deriv ?_
  dsimp only [indSteinDeriv, mulIndSteinDeriv]
  split_ifs with hlt hgt
  · rw [indSteinSol_eq_of_le hlt.le,
      indicator_of_mem (mem_Iic.mpr hlt.le), Pi.one_apply, div_eq_mul_inv, hinv_phi]
    have hkey : sqrt (2 * π) * (exp (w ^ 2 / 2) * gaussianPDFReal 0 1 w) = 1 := by
      rw [hphi_exp, mul_inv_cancel₀ hc]
    linear_combination -((1 - (cdf (gaussianReal 0 1) z : ℝ)) * w) * hkey
  · rw [indSteinSol_eq_of_gt hgt, indicator_of_notMem (notMem_Iic.mpr hgt),
      div_eq_mul_inv, hinv_phi]
    have hkey : sqrt (2 * π) * (exp (w ^ 2 / 2) * gaussianPDFReal 0 1 w) = 1 := by
      rw [hphi_exp, mul_inv_cancel₀ hc]
    linear_combination ((cdf (gaussianReal 0 1) z : ℝ) * w) * hkey
  · exfalso
    rcases lt_or_gt_of_ne hw with h1 | h2
    · exact hlt h1
    · exact hgt h2

private lemma intervalIntegrable_mulIndSteinDeriv (z a b : ℝ) :
    IntervalIntegrable (mulIndSteinDeriv z) volume a b := by
  have hc_cdf : Continuous (cdf (gaussianReal 0 1)) := Differentiable.continuous fun w ↦
    (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero w).differentiableAt
  have hc_pdf := continuous_gaussianPDFReal_zero_one
  let gL : ℝ → ℝ := fun t ↦ sqrt (2 * π) * (1 - cdf (gaussianReal 0 1) z) * exp (t ^ 2 / 2) *
    ((1 + t ^ 2) * cdf (gaussianReal 0 1) t + t * gaussianPDFReal 0 1 t)
  let gR : ℝ → ℝ := fun t ↦ sqrt (2 * π) * cdf (gaussianReal 0 1) z * exp (t ^ 2 / 2) *
    ((1 + t ^ 2) * (1 - cdf (gaussianReal 0 1) t) - t * gaussianPDFReal 0 1 t)
  have hcL : Continuous gL := by dsimp only [gL]; fun_prop
  have hcR : Continuous gR := by dsimp only [gR]; fun_prop
  refine (hcL.abs.add hcR.abs).intervalIntegrable a b |>.mono_fun'
    (measurable_mulIndSteinDeriv z).aestronglyMeasurable (ae_of_all _ fun t ↦ ?_)
  dsimp only [Pi.add_apply]
  rw [Real.norm_eq_abs, abs_of_nonneg (mulIndSteinDeriv_nonneg z t)]
  dsimp only [mulIndSteinDeriv]
  split_ifs
  · exact le_add_of_le_of_nonneg (le_abs_self _) (abs_nonneg _)
  · exact le_add_of_nonneg_of_le (abs_nonneg _) (le_abs_self _)
  · exact add_nonneg (abs_nonneg _) (abs_nonneg _)

private lemma mul_indSteinSol_sub_eq_intervalIntegral (z a b : ℝ) :
    b * indSteinSol z b - a * indSteinSol z a = ∫ t in a..b, mulIndSteinDeriv z t :=
  sub_eq_intervalIntegral_of_hasDerivAt_ne
    (continuous_id.mul (continuous_indSteinSol z))
    (intervalIntegrable_mulIndSteinDeriv z) (fun _ hw ↦ hasDerivAt_mul_indSteinSol hw) a b

private lemma monotone_mul_indSteinSol (z : ℝ) :
    Monotone (fun w : ℝ ↦ w * indSteinSol z w) := by
  intro a b hab
  rw [← sub_nonneg, mul_indSteinSol_sub_eq_intervalIntegral z a b]
  exact intervalIntegral.integral_nonneg hab fun t _ ↦ mulIndSteinDeriv_nonneg z t

private lemma lintegral_mulIndSteinDeriv_eq_one (z : ℝ) :
    ∫⁻ t, ENNReal.ofReal (mulIndSteinDeriv z t) = 1 := by
  have htend : Tendsto (fun t : ℝ ↦ t * (1 - cdf (gaussianReal 0 1) t) / gaussianPDFReal 0 1 t)
      atTop (𝓝 1) := by
    have hlo : Tendsto (fun t : ℝ ↦ t ^ 2 / (1 + t ^ 2)) atTop (𝓝 1) := by
      have hinv : Tendsto (fun t : ℝ ↦ (t ^ 2)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (α := ℝ) two_ne_zero)
      have hdiv : Tendsto (fun t : ℝ ↦ ((t ^ 2)⁻¹ + 1)⁻¹) atTop (𝓝 1) := by
        simpa using (hinv.add (tendsto_const_nhds (x := (1 : ℝ)))).inv₀ (by norm_num)
      refine hdiv.congr' ((eventually_ge_atTop (1 : ℝ)).mono fun t ht ↦ ?_)
      have ht0 : t ^ 2 ≠ 0 := by positivity
      field_simp [ht0]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds
      ((eventually_ge_atTop (1 : ℝ)).mono fun t ht ↦ ?_)
      (Eventually.of_forall mul_one_sub_cdf_div_gaussianPDFReal_le_one)
    rw [div_le_div_iff₀ (by positivity) (gaussianPDFReal_pos 0 1 t one_ne_zero)]
    have h := green_coeff_right_nonneg' t; nlinarith
  have htop : Tendsto (fun t : ℝ ↦ t * indSteinSol z t) atTop (𝓝 (cdf (gaussianReal 0 1) z)) := by
    have h1 := htend.const_mul (cdf (gaussianReal 0 1) z); rw [mul_one] at h1
    refine h1.congr' ((eventually_gt_atTop z).mono fun t (ht : z < t) ↦ ?_)
    dsimp only; rw [indSteinSol_eq_of_gt ht]; ring
  have hbot : Tendsto (fun t : ℝ ↦ t * indSteinSol z t) atBot
      (𝓝 (-(1 - cdf (gaussianReal 0 1) z))) := by
    have h1 := (htend.comp tendsto_neg_atBot_atTop).const_mul (-(1 - cdf (gaussianReal 0 1) z))
    rw [mul_one] at h1
    refine h1.congr' ((eventually_lt_atBot z).mono fun t (ht : t < z) ↦ ?_)
    simp only [Function.comp_apply]
    rw [indSteinSol_eq_of_le ht.le, TauCeti.Probability.cdf_gaussianReal_zero_one_neg,
      TauCeti.Probability.gaussianPDFReal_zero_neg, sub_sub_cancel]; ring
  let g_n (n : ℕ) (t : ℝ) : ℝ≥0∞ :=
    (Ioc (-(n : ℝ)) (n : ℝ)).indicator (fun s ↦ ENNReal.ofReal (mulIndSteinDeriv z s)) t
  have hg_mono : Monotone g_n := by
    intro m n hmn t
    dsimp only [g_n]
    exact indicator_le_indicator_of_subset
      (Ioc_subset_Ioc (neg_le_neg (Nat.cast_le.mpr hmn)) (Nat.cast_le.mpr hmn))
      (fun _ ↦ bot_le) t
  have hg_sup : (⨆ n : ℕ, g_n n) = fun t ↦ ENNReal.ofReal (mulIndSteinDeriv z t) := by
    ext t; apply le_antisymm
    · rw [iSup_apply]; exact iSup_le fun n ↦ indicator_le_self _ _ t
    · obtain ⟨n, hn⟩ := exists_nat_gt |t|
      have hmem : t ∈ Ioc (-(n : ℝ)) (n : ℝ) :=
        ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩
      rw [iSup_apply]
      calc ENNReal.ofReal (mulIndSteinDeriv z t) = g_n n t := by
            dsimp only [g_n]; rw [indicator_of_mem hmem]
        _ ≤ ⨆ k, g_n k t := le_iSup (fun k ↦ g_n k t) n
  have hlim_nat : Tendsto (fun n : ℕ ↦ ∫⁻ t, g_n n t) atTop (𝓝 1) := by
    have hreal : Tendsto (fun n : ℕ ↦
        (n : ℝ) * indSteinSol z (n : ℝ) - (-(n : ℝ)) * indSteinSol z (-(n : ℝ))) atTop (𝓝 1) := by
      simpa using (htop.comp tendsto_natCast_atTop_atTop).sub
        (hbot.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop))
    have hreal' : Tendsto (fun n : ℕ ↦ ∫⁻ t, g_n n t) atTop (𝓝 (ENNReal.ofReal 1)) := by
      refine ((ENNReal.continuous_ofReal.tendsto 1).comp hreal).congr fun n ↦ ?_
      have hnn : (-(n : ℝ)) ≤ (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
      simp only [Function.comp_apply, g_n]
      rw [mul_indSteinSol_sub_eq_intervalIntegral z (-(n : ℝ)) (n : ℝ),
        intervalIntegral.integral_of_le hnn,
        ofReal_integral_eq_lintegral_ofReal
          (intervalIntegrable_mulIndSteinDeriv z (-(n : ℝ)) (n : ℝ)).1
          (ae_of_all _ fun t ↦ mulIndSteinDeriv_nonneg z t),
        ← lintegral_indicator measurableSet_Ioc]
    simpa only [ENNReal.ofReal_one] using hreal'
  have hg_meas : ∀ n : ℕ, Measurable (g_n n) := fun n ↦
    (ENNReal.measurable_ofReal.comp (measurable_mulIndSteinDeriv z)).indicator measurableSet_Ioc
  have hsup_eq : ∫⁻ t, ENNReal.ofReal (mulIndSteinDeriv z t) = ∫⁻ t, ⨆ n, g_n n t := by
    congr with t
    rw [← iSup_apply]
    exact (congrFun hg_sup t).symm
  rw [hsup_eq, lintegral_iSup hg_meas hg_mono]
  exact tendsto_nhds_unique (tendsto_atTop_iSup fun m n hmn ↦ lintegral_mono (hg_mono hmn)) hlim_nat

private lemma shaoZhang_pointwise_bracket {z w w' d : ℝ} (hd : |w - w'| ≤ d) :
    -(max (w - w') 0 * d * ((Set.Iic z).indicator (1 : ℝ → ℝ) w' -
        (Set.Iic z).indicator (1 : ℝ → ℝ) w) +
      max (-(w - w')) 0 * d * (w' * indSteinSol z w' - w * indSteinSol z w)) ≤
      (w - w') * (indSteinSol z w' - indSteinSol z w + (w - w') * indSteinDeriv z w) ∧
    (w - w') * (indSteinSol z w' - indSteinSol z w + (w - w') * indSteinDeriv z w) ≤
      max (w - w') 0 * d * (w * indSteinSol z w - w' * indSteinSol z w') +
      max (-(w - w')) 0 * d * ((Set.Iic z).indicator (1 : ℝ → ℝ) w -
        (Set.Iic z).indicator (1 : ℝ → ℝ) w') := by
  let Δ := w - w'
  let E := indSteinSol z w' - indSteinSol z w + Δ * indSteinDeriv z w
  let g := fun t ↦ t * indSteinSol z t
  let h := (Set.Iic z).indicator (1 : ℝ → ℝ)
  change -(max Δ 0 * d * (h w' - h w) + max (-Δ) 0 * d * (g w' - g w)) ≤ Δ * E ∧
    Δ * E ≤ max Δ 0 * d * (g w - g w') + max (-Δ) 0 * d * (h w - h w')
  have hftc : E = ∫ u in w'..w, (indSteinDeriv z w - indSteinDeriv z u) := by
    dsimp only [E, Δ]
    have h2 : ∫ _ in w'..w, indSteinDeriv z w = (w - w') * indSteinDeriv z w := by simp
    rw [← h2, intervalIntegral.integral_sub intervalIntegrable_const
      (intervalIntegrable_indSteinDeriv z w' w), ← indSteinSol_sub_eq_intervalIntegral z w' w]
    ring
  have hanti_le {a b : ℝ} (hab : a ≤ b) : h b - h a ≤ 0 := by
    dsimp only [h]
    by_cases hbz : b ≤ z
    · rw [indicator_of_mem (mem_Iic.mpr hbz), indicator_of_mem (mem_Iic.mpr (hab.trans hbz))]; simp
    · rw [indicator_of_notMem hbz, zero_sub]
      exact neg_nonpos.mpr (indicator_nonneg (fun _ _ ↦ zero_le_one) _)
  rcases le_or_gt w' w with hww' | hw'w
  · have hΔ_nn : 0 ≤ Δ := sub_nonneg.mpr hww'
    have hΔ_le : Δ ≤ d := (le_abs_self Δ).trans hd
    simp only [max_eq_left hΔ_nn, max_eq_right (neg_nonpos.mpr hΔ_nn), zero_mul, add_zero]
    have hE_hi : E ≤ Δ * (g w - g w') := by
      rw [hftc]
      calc ∫ u in w'..w, (indSteinDeriv z w - indSteinDeriv z u)
          ≤ ∫ _ in w'..w, (g w - g w') :=
            intervalIntegral.integral_mono_on hww'
              (intervalIntegrable_const.sub (intervalIntegrable_indSteinDeriv z w' w))
              intervalIntegrable_const fun u hu ↦ by
                have hd' : indSteinDeriv z w - indSteinDeriv z u =
                    (g w - g u) + (h w - h u) := by dsimp only [indSteinDeriv, g, h]; ring
                linarith [sub_le_sub_left (monotone_mul_indSteinSol z hu.1) (g w), hanti_le hu.2]
        _ = Δ * (g w - g w') := by
            rw [intervalIntegral.integral_const, smul_eq_mul]
    have hE_lo : -(Δ * (h w' - h w)) ≤ E := by
      rw [hftc]
      calc -(Δ * (h w' - h w)) = ∫ _ in w'..w, (h w - h w') := by
            rw [intervalIntegral.integral_const, smul_eq_mul]; dsimp only [Δ]; ring
        _ ≤ ∫ u in w'..w, (indSteinDeriv z w - indSteinDeriv z u) :=
            intervalIntegral.integral_mono_on hww' intervalIntegrable_const
              (intervalIntegrable_const.sub (intervalIntegrable_indSteinDeriv z w' w))
              fun u hu ↦ by
                have hd' : indSteinDeriv z w - indSteinDeriv z u =
                    (g w - g u) + (h w - h u) := by dsimp only [indSteinDeriv, g, h]; ring
                linarith [sub_nonneg.mpr (monotone_mul_indSteinSol z hu.2),
                  sub_le_sub_left (by linarith [hanti_le hu.1] : h u ≤ h w') (h w)]
    refine ⟨?_, ?_⟩
    · calc -(Δ * d * (h w' - h w)) ≤ -(Δ * Δ * (h w' - h w)) :=
            neg_le_neg (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hΔ_le hΔ_nn) (by linarith [hanti_le hww']))
        _ = Δ * -(Δ * (h w' - h w)) := by ring
        _ ≤ Δ * E := mul_le_mul_of_nonneg_left hE_lo hΔ_nn
    · calc Δ * E ≤ Δ * (Δ * (g w - g w')) := mul_le_mul_of_nonneg_left hE_hi hΔ_nn
        _ ≤ Δ * (d * (g w - g w')) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hΔ_le
              (sub_nonneg.mpr (monotone_mul_indSteinSol z hww'))) hΔ_nn
        _ = Δ * d * (g w - g w') := by ring
  · have hΔ_neg : Δ < 0 := sub_neg.mpr hw'w
    have hδ_pos : 0 < -Δ := neg_pos.mpr hΔ_neg
    have hδ_le : -Δ ≤ d := by dsimp only [Δ]; linarith [neg_abs_le (w - w')]
    simp only [max_eq_right hΔ_neg.le, max_eq_left hδ_pos.le, zero_mul, zero_add]
    have hE_hi : E ≤ (-Δ) * (g w' - g w) := by
      rw [hftc, intervalIntegral.integral_symm]
      calc -(∫ u in w..w', (indSteinDeriv z w - indSteinDeriv z u))
          = ∫ u in w..w', (indSteinDeriv z u - indSteinDeriv z w) := by
            rw [← intervalIntegral.integral_neg]; congr with u; ring
        _ ≤ ∫ _ in w..w', (g w' - g w) :=
            intervalIntegral.integral_mono_on hw'w.le
              ((intervalIntegrable_indSteinDeriv z w w').sub intervalIntegrable_const)
              intervalIntegrable_const fun u hu ↦ by
                have hd' : indSteinDeriv z u - indSteinDeriv z w =
                    (g u - g w) + (h u - h w) := by dsimp only [indSteinDeriv, g, h]; ring
                linarith [sub_le_sub_right (monotone_mul_indSteinSol z hu.2) (g w), hanti_le hu.1]
        _ = (-Δ) * (g w' - g w) := by
            rw [intervalIntegral.integral_const, smul_eq_mul]; dsimp only [Δ]; ring
    have hE_lo : -((-Δ) * (h w - h w')) ≤ E := by
      rw [hftc, intervalIntegral.integral_symm]
      calc -((-Δ) * (h w - h w')) = ∫ _ in w..w', (h w' - h w) := by
            rw [intervalIntegral.integral_const, smul_eq_mul]; dsimp only [Δ]; ring
        _ ≤ ∫ u in w..w', (indSteinDeriv z u - indSteinDeriv z w) :=
            intervalIntegral.integral_mono_on hw'w.le intervalIntegrable_const
              ((intervalIntegrable_indSteinDeriv z w w').sub intervalIntegrable_const)
              fun u hu ↦ by
                have hd' : indSteinDeriv z u - indSteinDeriv z w =
                    (g u - g w) + (h u - h w) := by dsimp only [indSteinDeriv, g, h]; ring
                linarith [sub_nonneg.mpr (monotone_mul_indSteinSol z hu.1),
                  sub_le_sub_right (by linarith [hanti_le hu.2] : h w' ≤ h u) (h w)]
        _ = -(∫ u in w..w', (indSteinDeriv z w - indSteinDeriv z u)) := by
            rw [← intervalIntegral.integral_neg]; congr with u; ring
    have hneg_prod : Δ * E = (-Δ) * (-E) := by ring
    refine ⟨?_, ?_⟩
    · calc -((-Δ) * d * (g w' - g w)) ≤ -((-Δ) * (-Δ) * (g w' - g w)) :=
            neg_le_neg (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hδ_le hδ_pos.le)
              (sub_nonneg.mpr (monotone_mul_indSteinSol z hw'w.le)))
        _ = (-Δ) * (-((-Δ) * (g w' - g w))) := by ring
        _ ≤ (-Δ) * (-E) := mul_le_mul_of_nonneg_left (neg_le_neg hE_hi) hδ_pos.le
        _ = Δ * E := hneg_prod.symm
    · calc Δ * E = (-Δ) * (-E) := hneg_prod
        _ ≤ (-Δ) * ((-Δ) * (h w - h w')) :=
            mul_le_mul_of_nonneg_left (by linarith) hδ_pos.le
        _ = (-Δ) * (-Δ) * (h w - h w') := by ring
        _ ≤ (-Δ) * d * (h w - h w') :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hδ_le hδ_pos.le) (by linarith [hanti_le hw'w.le])

private lemma measurable_ind_Ico_right {Ω : Type*} [MeasurableSpace Ω]
    {W W' : Ω → ℝ} (hW : Measurable W) (hW' : Measurable W') (t : ℝ) :
    Measurable (fun x ↦ (Set.Ico (W' x) (W x)).indicator (1 : ℝ → ℝ) t) := by
  have hset : MeasurableSet {x | W' x ≤ t ∧ t < W x} :=
    (hW' measurableSet_Iic).inter (hW measurableSet_Ioi)
  have hrew : (fun x ↦ (Set.Ico (W' x) (W x)).indicator (1 : ℝ → ℝ) t) =
      {x | W' x ≤ t ∧ t < W x}.indicator (1 : Ω → ℝ) :=
    funext fun x ↦ by by_cases hx : W' x ≤ t ∧ t < W x <;> simp [hx]
  rw [hrew]; exact measurable_const.indicator hset

private lemma integrable_max_sub_mul_delta_mul_bdd {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {A B Δ_star H : Ω → ℝ} (hA : Measurable A) (hB : Measurable B)
    (hΔ_meas : Measurable Δ_star) (hH_meas : Measurable H) (hΔ2 : MemLp Δ_star 2 P)
    (hΔ_bound : ∀ x, |A x - B x| ≤ Δ_star x) (hH_bdd : ∀ x, |H x| ≤ 2) :
    Integrable (fun x ↦ max (A x - B x) 0 * Δ_star x * H x) P := by
  have hΔ_nn : ∀ x, 0 ≤ Δ_star x := fun x ↦ (abs_nonneg _).trans (hΔ_bound x)
  refine (hΔ2.integrable_sq.const_mul 2).mono'
    ((((hA.sub hB).max measurable_const).mul hΔ_meas).aestronglyMeasurable.mul
      hH_meas.aestronglyMeasurable) (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg (le_max_right _ _) (hΔ_nn x))]
  have hc_le : max (A x - B x) 0 * Δ_star x ≤ Δ_star x ^ 2 := by
    calc max (A x - B x) 0 * Δ_star x ≤ Δ_star x * Δ_star x :=
          mul_le_mul_of_nonneg_right
            (max_le ((le_abs_self _).trans (hΔ_bound x)) (hΔ_nn x)) (hΔ_nn x)
      _ = Δ_star x ^ 2 := by ring
  nlinarith [mul_nonneg (le_max_right (A x - B x) 0) (hΔ_nn x), hH_bdd x]

private lemma integral_triple_swap {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W W' Δ_star : Ω → ℝ} (hW : Measurable W) (hW' : Measurable W')
    (hΔ_meas : Measurable Δ_star)
    (hmap3 : P.map (fun x ↦ (W x, W' x, Δ_star x)) = P.map (fun x ↦ (W' x, W x, Δ_star x)))
    {Ψ : ℝ × ℝ × ℝ → ℝ} (hΨ_meas : Measurable Ψ) :
    ∫ x, Ψ (W x, W' x, Δ_star x) ∂P = ∫ x, Ψ (W' x, W x, Δ_star x) ∂P := by
  have h1 : ∫ x, Ψ (W x, W' x, Δ_star x) ∂P =
      ∫ q, Ψ q ∂P.map (fun x ↦ (W x, W' x, Δ_star x)) :=
    (integral_map (hW.prodMk (hW'.prodMk hΔ_meas)).aemeasurable hΨ_meas.aestronglyMeasurable).symm
  have h2 : ∫ q, Ψ q ∂P.map (fun x ↦ (W' x, W x, Δ_star x)) =
      ∫ x, Ψ (W' x, W x, Δ_star x) ∂P :=
    integral_map (hW'.prodMk (hW.prodMk hΔ_meas)).aemeasurable hΨ_meas.aestronglyMeasurable
  exact h1.trans ((congrArg (fun μ ↦ ∫ q, Ψ q ∂μ) hmap3).trans h2)

private lemma memLp_snd_of_triple_swap {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W W' Δ_star : Ω → ℝ} (hW : Measurable W) (hW' : Measurable W')
    (hΔ_meas : Measurable Δ_star) (hW2 : MemLp W 2 P)
    (hmap3 : P.map (fun x ↦ (W x, W' x, Δ_star x)) = P.map (fun x ↦ (W' x, W x, Δ_star x))) :
    MemLp W' 2 P := by
  have hmap2 : P.map (fun x ↦ (W x, W' x)) = P.map (fun x ↦ (W' x, W x)) := by
    have hp := congrArg (Measure.map fun q : ℝ × ℝ × ℝ ↦ (q.1, q.2.1)) hmap3
    rwa [Measure.map_map (by fun_prop) (hW.prodMk (hW'.prodMk hΔ_meas)),
      Measure.map_map (by fun_prop) (hW'.prodMk (hW.prodMk hΔ_meas))] at hp
  exact ((IsExchangeablePair.memLp_iff (isExchangeablePair_iff.mpr ⟨hW, hW', hmap2⟩) 2).mp hW2)

private lemma integral_max_sub_zero_mul_indicator_Ico_le {Ω : Type*}
    {m : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (hm : m ≤ m₀) {W W' Δ_star : Ω → ℝ} (hWm : Measurable[m] W) (hW' : Measurable W')
    (hΔ_meas : Measurable Δ_star) (hW2 : MemLp W 2 P) (hΔ2 : MemLp Δ_star 2 P)
    (hΔ_bound : ∀ x, |W x - W' x| ≤ Δ_star x)
    (hmap3 : P.map (fun x ↦ (W x, W' x, Δ_star x)) = P.map (fun x ↦ (W' x, W x, Δ_star x)))
    (t : ℝ) :
    ∫ x, max (W x - W' x) 0 * Δ_star x * (Set.Ico (W' x) (W x)).indicator (1 : ℝ → ℝ) t ∂P ≤
      ∫ x, |(P[fun y ↦ (W y - W' y) * Δ_star y | m]) x| ∂P := by
  have hW : Measurable W := hWm.mono hm le_rfl
  have hprod_int : Integrable (fun x ↦ (W x - W' x) * Δ_star x) P :=
    (hW2.sub (memLp_snd_of_triple_swap hW hW' hΔ_meas hW2 hmap3)).integrable_mul hΔ2
  have hΔ_nn : ∀ x, 0 ≤ Δ_star x := fun x ↦ (abs_nonneg _).trans (hΔ_bound x)
  let indT : ℝ → ℝ := (Set.Iic t).indicator (1 : ℝ → ℝ)
  have hindT_meas : Measurable indT := measurable_const.indicator measurableSet_Iic
  have hindT_bdd : ∀ u, |indT u| ≤ 1 := fun u ↦ by
    dsimp only [indT]; by_cases hu : u ≤ t <;> simp [hu]
  have hce_pull : ∫ x, indT (W x) * ((W x - W' x) * Δ_star x) ∂P =
      ∫ x, indT (W x) * (P[fun x ↦ (W x - W' x) * Δ_star x | m]) x ∂P :=
    integral_mul_eq_integral_mul_condExp'' hm (hindT_meas.comp hWm)
      ⟨1, fun x ↦ hindT_bdd (W x)⟩ hprod_int
  have hswap : ∫ x, indT (W x) * ((W x - W' x) * Δ_star x) ∂P =
      ∫ x, indT (W' x) * ((W' x - W x) * Δ_star x) ∂P :=
    integral_triple_swap hW hW' hΔ_meas hmap3
      ((hindT_meas.comp measurable_fst).mul
        ((measurable_fst.sub (measurable_fst.comp measurable_snd)).mul
          (measurable_snd.comp measurable_snd)))
  have ht1_int : Integrable (fun x ↦ indT (W x) * ((W x - W' x) * Δ_star x)) P :=
    hprod_int.norm.mono'
      ((hindT_meas.comp hW).aestronglyMeasurable.mul hprod_int.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
        exact mul_le_of_le_one_left (abs_nonneg _) (hindT_bdd (W x)))
  have ht2_int : Integrable (fun x ↦ indT (W' x) * ((W x - W' x) * Δ_star x)) P :=
    hprod_int.norm.mono'
      ((hindT_meas.comp hW').aestronglyMeasurable.mul hprod_int.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
        exact mul_le_of_le_one_left (abs_nonneg _) (hindT_bdd (W' x)))
  have havg : ∫ x, indT (W x) * ((W x - W' x) * Δ_star x) ∂P =
      (1 / 2 : ℝ) * ∫ x, (indT (W x) - indT (W' x)) * ((W x - W' x) * Δ_star x) ∂P := by
    have hneg_eq : ∫ x, indT (W' x) * ((W' x - W x) * Δ_star x) ∂P =
        -∫ x, indT (W' x) * ((W x - W' x) * Δ_star x) ∂P := by
      rw [← integral_neg]; congr with x; ring
    have hsub := integral_sub ht1_int ht2_int
    rw [show (fun x ↦ indT (W x) * ((W x - W' x) * Δ_star x) -
        indT (W' x) * ((W x - W' x) * Δ_star x)) =
        fun x ↦ (indT (W x) - indT (W' x)) * ((W x - W' x) * Δ_star x) from
      funext fun x ↦ by ring] at hsub
    linarith
  have hpt_id (x : Ω) :
      (indT (W x) - indT (W' x)) * ((W x - W' x) * Δ_star x) =
        -(max (W x - W' x) 0 * Δ_star x * (Set.Ico (W' x) (W x)).indicator (1 : ℝ → ℝ) t +
          max (W' x - W x) 0 * Δ_star x * (Set.Ico (W x) (W' x)).indicator (1 : ℝ → ℝ) t) := by
    dsimp only [indT]
    rcases lt_trichotomy (W x) (W' x) with hlt | heq | hgt
    · simp only [max_eq_right (sub_nonpos.mpr hlt.le), max_eq_left (sub_nonneg.mpr hlt.le),
        Ico_eq_empty (not_lt.mpr hlt.le), indicator_empty, zero_mul, zero_add]
      by_cases hWt : W x ≤ t
      · rw [indicator_of_mem (mem_Iic.mpr hWt)]
        by_cases hW't : W' x ≤ t
        · rw [indicator_of_mem (mem_Iic.mpr hW't), indicator_of_notMem (by simp [hW't])]; simp
        · rw [indicator_of_notMem hW't,
            indicator_of_mem (⟨hWt, not_le.mp hW't⟩ : t ∈ Set.Ico (W x) (W' x))]; simp; ring
      · rw [indicator_of_notMem hWt, indicator_of_notMem (fun hW't ↦ hWt (hlt.le.trans hW't)),
          indicator_of_notMem (fun (hmem : t ∈ Set.Ico (W x) (W' x)) ↦ hWt hmem.1)]; simp
    · simp [heq]
    · simp only [max_eq_left (sub_nonneg.mpr hgt.le), max_eq_right (sub_nonpos.mpr hgt.le),
        Ico_eq_empty (not_lt.mpr hgt.le), indicator_empty, zero_mul, add_zero]
      by_cases hW't : W' x ≤ t
      · rw [indicator_of_mem (mem_Iic.mpr hW't)]
        by_cases hWt : W x ≤ t
        · rw [indicator_of_mem (mem_Iic.mpr hWt), indicator_of_notMem (by simp [hWt])]; simp
        · rw [indicator_of_notMem hWt,
            indicator_of_mem (⟨hW't, not_le.mp hWt⟩ : t ∈ Set.Ico (W' x) (W x))]; simp
      · rw [indicator_of_notMem (notMem_Iic.mpr (not_le.mp hW't)),
          indicator_of_notMem (notMem_Iic.mpr (not_le.mp fun hWt ↦ hW't (hgt.le.trans hWt))),
          indicator_of_notMem (fun (hmem : t ∈ Set.Ico (W' x) (W x)) ↦ hW't hmem.1)]; simp
  let termA : Ω → ℝ := fun x ↦
    max (W x - W' x) 0 * Δ_star x * (Set.Ico (W' x) (W x)).indicator (1 : ℝ → ℝ) t
  let termB : Ω → ℝ := fun x ↦
    max (W' x - W x) 0 * Δ_star x * (Set.Ico (W x) (W' x)).indicator (1 : ℝ → ℝ) t
  have hA_int : Integrable termA P :=
    integrable_max_sub_mul_delta_mul_bdd hW hW' hΔ_meas (measurable_ind_Ico_right hW hW' t) hΔ2
      hΔ_bound fun x ↦ by by_cases hx : t ∈ Set.Ico (W' x) (W x) <;> simp [hx]
  have hB_int : Integrable termB P :=
    integrable_max_sub_mul_delta_mul_bdd hW' hW hΔ_meas (measurable_ind_Ico_right hW' hW t) hΔ2
      (fun x ↦ by rw [abs_sub_comm]; exact hΔ_bound x) fun x ↦ by
        by_cases hx : t ∈ Set.Ico (W x) (W' x) <;> simp [hx]
  have hAB_eq : ∫ x, termA x ∂P = ∫ x, termB x ∂P :=
    integral_triple_swap hW hW' hΔ_meas hmap3
      ((((measurable_fst.sub (measurable_fst.comp measurable_snd)).max measurable_const).mul
        (measurable_snd.comp measurable_snd)).mul
        (measurable_ind_Ico_right measurable_fst (measurable_fst.comp measurable_snd) t))
  have hneg_eq : ∫ x, indT (W x) * ((W x - W' x) * Δ_star x) ∂P = -∫ x, termA x ∂P := by
    rw [havg, integral_congr_ae (Eventually.of_forall hpt_id), integral_neg,
      integral_add hA_int hB_int, hAB_eq]; ring
  have hce_bound : |∫ x, indT (W x) * (P[fun y ↦ (W y - W' y) * Δ_star y | m]) x ∂P| ≤
      ∫ x, |(P[fun y ↦ (W y - W' y) * Δ_star y | m]) x| ∂P := by
    have hprod_ce_int : Integrable (fun x ↦ indT (W x) *
        (P[fun y ↦ (W y - W' y) * Δ_star y | m]) x) P :=
      integrable_condExp.norm.mono'
        ((hindT_meas.comp hW).aestronglyMeasurable.mul integrable_condExp.1)
        (Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
          exact mul_le_of_le_one_left (abs_nonneg _) (hindT_bdd (W x)))
    exact abs_integral_le_integral_abs.trans
      (integral_mono hprod_ce_int.abs integrable_condExp.abs fun x ↦ by
        dsimp only; rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (hindT_bdd (W x)))
  have hA_nn : 0 ≤ ∫ x, termA x ∂P := integral_nonneg fun x ↦ by
    dsimp only [termA]
    exact mul_nonneg (mul_nonneg (le_max_right _ _) (hΔ_nn x))
      (indicator_nonneg (fun _ _ ↦ zero_le_one) _)
  rw [← hce_pull, hneg_eq, abs_neg, abs_of_nonneg hA_nn] at hce_bound
  exact hce_bound

private lemma integral_max_sub_zero_mul_g_sub_le {Ω : Type*}
    {m : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (hm : m ≤ m₀) {W W' Δ_star : Ω → ℝ} (hWm : Measurable[m] W) (hW' : Measurable W')
    (hΔ_meas : Measurable Δ_star) (hW2 : MemLp W 2 P) (hΔ2 : MemLp Δ_star 2 P)
    (hΔ_bound : ∀ x, |W x - W' x| ≤ Δ_star x)
    (hmap3 : P.map (fun x ↦ (W x, W' x, Δ_star x)) = P.map (fun x ↦ (W' x, W x, Δ_star x)))
    (z : ℝ) :
    ∫ x, max (W x - W' x) 0 * Δ_star x *
        (W x * indSteinSol z (W x) - W' x * indSteinSol z (W' x)) ∂P ≤
      ∫ x, |(P[fun y ↦ (W y - W' y) * Δ_star y | m]) x| ∂P := by
  have hW : Measurable W := hWm.mono hm le_rfl
  have hΔ_nn : ∀ x, 0 ≤ Δ_star x := fun x ↦ (abs_nonneg _).trans (hΔ_bound x)
  have hIoc_Ico (a b : ℝ) : (Set.Ioc a b : Set ℝ) =ᵐ[volume] Set.Ico a b := by
    rw [ae_eq_set]
    constructor
    · refine measure_mono_null (fun t ht ↦ ?_) (Real.volume_singleton (a := b))
      simp only [Set.mem_sdiff, mem_Ioc, mem_Ico, not_and, not_lt] at ht ⊢
      exact le_antisymm ht.1.2 (ht.2 ht.1.1.le)
    · refine measure_mono_null (fun t ht ↦ ?_) (Real.volume_singleton (a := a))
      simp only [Set.mem_sdiff, mem_Ico, mem_Ioc] at ht ⊢
      by_cases hat : a < t
      · exfalso; exact ht.2 ⟨hat, ht.1.2.le⟩
      · exact le_antisymm (not_lt.mp hat) ht.1.1
  let g : ℝ → ℝ := fun t ↦ t * indSteinSol z t
  let coeff : Ω → ℝ := fun x ↦ max (W x - W' x) 0 * Δ_star x
  have hcoeff_nn : ∀ x, 0 ≤ coeff x := fun x ↦ mul_nonneg (le_max_right _ _) (hΔ_nn x)
  have hcoeff_meas : Measurable coeff := ((hW.sub hW').max measurable_const).mul hΔ_meas
  let F : Ω × ℝ → ℝ := fun p ↦
    coeff p.1 * (Set.Ico (W' p.1) (W p.1)).indicator (1 : ℝ → ℝ) p.2 * mulIndSteinDeriv z p.2
  have hF_meas : Measurable F := by
    have hset : MeasurableSet {p : Ω × ℝ | W' p.1 ≤ p.2 ∧ p.2 < W p.1} :=
      (measurableSet_le (hW'.comp measurable_fst) measurable_snd).inter
        (measurableSet_lt measurable_snd (hW.comp measurable_fst))
    have hrew : (fun p : Ω × ℝ ↦ (Set.Ico (W' p.1) (W p.1)).indicator (1 : ℝ → ℝ) p.2) =
        {p : Ω × ℝ | W' p.1 ≤ p.2 ∧ p.2 < W p.1}.indicator (1 : Ω × ℝ → ℝ) :=
      funext fun p ↦ by by_cases hp : W' p.1 ≤ p.2 ∧ p.2 < W p.1 <;> simp [hp]
    exact ((hcoeff_meas.comp measurable_fst).mul (by
      rw [hrew]; exact measurable_const.indicator hset)).mul
      ((measurable_mulIndSteinDeriv z).comp measurable_snd)
  have hF_nn : ∀ p, 0 ≤ F p := fun p ↦
    mul_nonneg (mul_nonneg (hcoeff_nn p.1) (indicator_nonneg (fun _ _ ↦ zero_le_one) _))
      (mulIndSteinDeriv_nonneg z p.2)
  have hpt_eq (x : Ω) : coeff x * (g (W x) - g (W' x)) = ∫ t, F (x, t) := by
    dsimp only [F]
    by_cases hww' : W' x ≤ W x
    · have h1 : g (W x) - g (W' x) = ∫ t in Set.Ico (W' x) (W x), mulIndSteinDeriv z t := by
        dsimp only [g]
        rw [mul_indSteinSol_sub_eq_intervalIntegral z (W' x) (W x),
          intervalIntegral.integral_of_le hww', setIntegral_congr_set (hIoc_Ico (W' x) (W x))]
      rw [h1, ← integral_const_mul, ← integral_indicator measurableSet_Ico]
      congr with t; by_cases ht : t ∈ Set.Ico (W' x) (W x) <;> simp [ht]
    · push Not at hww'
      have hc0 : coeff x = 0 := by
        dsimp only [coeff]; rw [max_eq_right (sub_nonpos.mpr hww'.le), zero_mul]
      simp [hc0]
  have hg_meas : Measurable g := measurable_id.mul (continuous_indSteinSol z).measurable
  have hlhs_int : Integrable (fun x ↦ coeff x * (g (W x) - g (W' x))) P :=
    integrable_max_sub_mul_delta_mul_bdd hW hW' hΔ_meas ((hg_meas.comp hW).sub (hg_meas.comp hW'))
      hΔ2 hΔ_bound fun x ↦ by
        linarith [abs_sub (g (W x)) (g (W' x)), abs_mul_indSteinSol_le_one z (W x),
          abs_mul_indSteinSol_le_one z (W' x)]
  have hinner_int (x : Ω) : Integrable (fun t ↦ F (x, t)) volume := by
    have hrew : (fun t ↦ F (x, t)) = (Set.Ico (W' x) (W x)).indicator
        (fun t ↦ coeff x * mulIndSteinDeriv z t) :=
      funext fun t ↦ by dsimp only [F]; by_cases ht : t ∈ Set.Ico (W' x) (W x) <;> simp [ht]
    rw [hrew, integrable_indicator_iff measurableSet_Ico]
    by_cases hww' : W' x ≤ W x
    · rw [integrableOn_congr_set_ae (hIoc_Ico (W' x) (W x)).symm]
      exact (intervalIntegrable_mulIndSteinDeriv z (W' x) (W x)).1.const_mul (coeff x)
    · push Not at hww'
      rw [Ico_eq_empty (not_lt.mpr hww'.le)]; exact integrableOn_empty
  set C : ℝ := ∫ x, |(P[fun y ↦ (W y - W' y) * Δ_star y | m]) x| ∂P
  have hF_aem : AEMeasurable (fun p : Ω × ℝ ↦ ENNReal.ofReal (F p)) (P.prod volume) :=
    (ENNReal.measurable_ofReal.comp hF_meas).aemeasurable
  have htonelli : ENNReal.ofReal (∫ x, coeff x * (g (W x) - g (W' x)) ∂P) ≤ ENNReal.ofReal C := by
    calc ENNReal.ofReal (∫ x, coeff x * (g (W x) - g (W' x)) ∂P)
        = ∫⁻ x, ENNReal.ofReal (coeff x * (g (W x) - g (W' x))) ∂P :=
          ofReal_integral_eq_lintegral_ofReal hlhs_int (Eventually.of_forall fun x ↦ by
            dsimp only; rw [hpt_eq x]; exact integral_nonneg fun t ↦ hF_nn (x, t))
      _ = ∫⁻ x, ∫⁻ t, ENNReal.ofReal (F (x, t)) ∂volume ∂P :=
          lintegral_congr_ae (Eventually.of_forall fun x ↦ by
            dsimp only
            rw [hpt_eq x, ofReal_integral_eq_lintegral_ofReal (hinner_int x)
              (Eventually.of_forall fun t ↦ by dsimp only; exact hF_nn (x, t))])
      _ = ∫⁻ p, ENNReal.ofReal (F p) ∂(P.prod volume) :=
          (lintegral_prod (fun p : Ω × ℝ ↦ ENNReal.ofReal (F p)) hF_aem).symm
      _ = ∫⁻ t, ∫⁻ x, ENNReal.ofReal (F (x, t)) ∂P ∂volume :=
          lintegral_prod_symm (fun p : Ω × ℝ ↦ ENNReal.ofReal (F p)) hF_aem
      _ ≤ ∫⁻ t, ENNReal.ofReal (mulIndSteinDeriv z t) * ENNReal.ofReal C ∂volume := by
          refine lintegral_mono fun t ↦ ?_
          have hsplit : (fun x ↦ ENNReal.ofReal (F (x, t))) = fun x ↦
              ENNReal.ofReal (mulIndSteinDeriv z t) *
                ENNReal.ofReal (coeff x * (Set.Ico (W' x) (W x)).indicator (1 : ℝ → ℝ) t) :=
            funext fun x ↦ by
              dsimp only [F]
              rw [mul_comm _ (mulIndSteinDeriv z t),
                ENNReal.ofReal_mul (mulIndSteinDeriv_nonneg z t)]
          have hslice_meas : Measurable
              (fun x ↦ coeff x * (Set.Ico (W' x) (W x)).indicator (1 : ℝ → ℝ) t) :=
            hcoeff_meas.mul (measurable_ind_Ico_right hW hW' t)
          have hslice_int : Integrable
              (fun x ↦ coeff x * (Set.Ico (W' x) (W x)).indicator (1 : ℝ → ℝ) t) P :=
            integrable_max_sub_mul_delta_mul_bdd hW hW' hΔ_meas (measurable_ind_Ico_right hW hW' t)
              hΔ2 hΔ_bound fun x ↦ by
                by_cases hx : t ∈ Set.Ico (W' x) (W x) <;> simp [hx]
          have hsm : Measurable (fun x ↦
              ENNReal.ofReal (coeff x * (Set.Ico (W' x) (W x)).indicator (1 : ℝ → ℝ) t)) :=
            ENNReal.measurable_ofReal.comp hslice_meas
          rw [hsplit, lintegral_const_mul _ hsm,
            ← ofReal_integral_eq_lintegral_ofReal hslice_int (Eventually.of_forall fun x ↦ by
              dsimp only
              exact mul_nonneg (hcoeff_nn x) (indicator_nonneg (fun _ _ ↦ zero_le_one) _))]
          exact mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal
            (integral_max_sub_zero_mul_indicator_Ico_le hm hWm hW' hΔ_meas hW2 hΔ2 hΔ_bound
              hmap3 t)) bot_le
      _ = ENNReal.ofReal C := by
          have hdm : Measurable (fun t ↦ ENNReal.ofReal (mulIndSteinDeriv z t)) :=
            ENNReal.measurable_ofReal.comp (measurable_mulIndSteinDeriv z)
          rw [lintegral_mul_const _ hdm, lintegral_mulIndSteinDeriv_eq_one z, one_mul]
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ ↦ abs_nonneg _)).mp htonelli

/-- **Shao–Zhang (2019, Theorem 2.1) Unbounded Exchangeable-Pair Kolmogorov–Smirnov Bound**:
for an approximate `lam`-linear Stein exchangeable pair `(W, W')` with remainder `R`,
`MemLp W 2 P`, and a symmetric dominating variable `Δ_star` (`|W - W'| ≤ Δ_star`,
`MemLp Δ_star 2 P`, and `(W, W', Δ_star)` having the same law as `(W', W, Δ_star)`),
`kolmogorovSmirnovDist (P.map W) (gaussianReal 0 1) ≤
  ∫ x, |1 - (1 / (2 * lam)) * (P[(W - W')^2 | m]) x| ∂P +
  (1 / lam) * ∫ x, |(P[(W - W') * Δ_star | m]) x| ∂P + ∫ x, |R x| ∂P`. -/
theorem IsApproxLinearSteinPair.kolmogorovSmirnovDist_map_gaussianReal_le {Ω : Type*}
    {m : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {lam : ℝ} {W W' R Δ_star : Ω → ℝ} (h : IsApproxLinearSteinPair m P lam W W' R)
    (hW2 : MemLp W 2 P) (hΔ_meas : Measurable Δ_star)
    (hΔ_bound : ∀ x, |W x - W' x| ≤ Δ_star x)
    (hmap3 : P.map (fun x ↦ (W x, W' x, Δ_star x)) = P.map (fun x ↦ (W' x, W x, Δ_star x)))
    (hΔ2 : MemLp Δ_star 2 P) :
    kolmogorovSmirnovDist (P.map W) (gaussianReal 0 1) ≤
      (∫ x, |1 - (1 / (2 * lam)) * (P[fun y ↦ (W y - W' y) ^ 2 | m]) x| ∂P) +
        (1 / lam) * (∫ x, |(P[fun y ↦ (W y - W' y) * Δ_star y | m]) x| ∂P) +
        ∫ x, |R x| ∂P := by
  have hW'2 : MemLp W' 2 P := h.memLp_snd hW2
  have hsq_int : Integrable (fun x ↦ (W x - W' x) ^ 2) P := h.integrable_sub_sq hW2
  obtain ⟨hm, hlam, hWm, -, -, hR_int, hexch, _⟩ := isApproxLinearSteinPair_iff.mp h
  obtain ⟨hW, hW', -⟩ := isExchangeablePair_iff.mp hexch
  rw [kolmogorovSmirnovDist_le_iff]
  intro z
  let f : ℝ → ℝ := indSteinSol z
  let df : ℝ → ℝ := indSteinDeriv z
  let g : ℝ → ℝ := fun t ↦ t * indSteinSol z t
  let hz : ℝ → ℝ := (Set.Iic z).indicator (1 : ℝ → ℝ)
  have hf_meas : Measurable f := (continuous_indSteinSol z).measurable
  have hdf_meas : Measurable df := measurable_indSteinDeriv z
  have hf_bdd : ∀ u, |f u| ≤ 1 := fun u ↦ by
    rw [abs_of_nonneg (indSteinSol_nonneg z u)]; exact indSteinSol_le_one z u
  have hdf_bdd : ∀ u, |df u| ≤ 1 := abs_indSteinDeriv_le_one z
  have hdfW_int : Integrable (fun x ↦ df (W x)) P :=
    Integrable.of_bound (hdf_meas.comp hW).aestronglyMeasurable 1
      (Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hdf_bdd (W x))
  have hcdf_eq : cdf (P.map W) z - cdf (gaussianReal 0 1) z =
      ∫ x, df (W x) ∂P - ∫ x, W x * f (W x) ∂P := by
    have hmap_cdf : cdf (P.map W) z = ∫ x, hz (W x) ∂P := by
      rw [Measure.cdf_map P W hW.aemeasurable z]
      have hrew : (fun x ↦ hz (W x)) = (W ⁻¹' Set.Iic z).indicator (1 : Ω → ℝ) :=
        funext fun x ↦ by dsimp only [hz]; by_cases hx : W x ≤ z <;> simp [hx]
      rw [hrew, integral_indicator_one (hW measurableSet_Iic)]
    have hhzW_int : Integrable (fun x ↦ hz (W x)) P :=
      Integrable.of_bound
        ((measurable_const.indicator measurableSet_Iic).comp hW).aestronglyMeasurable 1
        (Eventually.of_forall fun x ↦ by dsimp only [hz]; by_cases hx : W x ≤ z <;> simp [hx])
    have hWf_int : Integrable (fun x ↦ W x * f (W x)) P :=
      ((hW2.integrable one_le_two).norm.const_mul 1).mono'
        (hW.mul (hf_meas.comp hW)).aestronglyMeasurable
        (Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, one_mul]
          exact mul_le_of_le_one_right (abs_nonneg _) (hf_bdd (W x)))
    rw [hmap_cdf, ← integral_sub hdfW_int hWf_int]
    calc ∫ x, hz (W x) ∂P - cdf (gaussianReal 0 1) z
        = ∫ x, (hz (W x) - cdf (gaussianReal 0 1) z) ∂P := by
          rw [integral_sub hhzW_int (integrable_const _), integral_const]; simp [probReal_univ]
      _ = ∫ x, (df (W x) - W x * f (W x)) ∂P :=
          integral_congr_ae (Eventually.of_forall fun x ↦ by
            dsimp only [df, indSteinDeriv, f, hz]; ring)
  let V : Ω → ℝ := fun x ↦ (1 / (2 * lam)) * (P[fun y ↦ (W y - W' y) ^ 2 | m]) x
  have hV_int : Integrable V P := integrable_condExp.const_mul (1 / (2 * lam))
  have hdfV_int : Integrable (fun x ↦ df (W x) * (1 - V x)) P := by
    have h1V : Integrable (fun x ↦ 1 - V x) P := (integrable_const 1).sub hV_int
    exact (h1V.norm.const_mul 1).mono'
      ((hdf_meas.comp hW).aestronglyMeasurable.mul h1V.1)
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, one_mul]
        exact mul_le_of_le_one_left (abs_nonneg _) (hdf_bdd (W x)))
  have hpull_sq := integral_mul_eq_integral_mul_condExp'' hm (hdf_meas.comp hWm)
    ⟨1, fun x ↦ hdf_bdd (W x)⟩ hsq_int
  let rem : Ω → ℝ := fun x ↦ (W x - W' x) * (f (W' x) - f (W x) + (W x - W' x) * df (W x))
  have hrem_int : Integrable rem P := by
    have hdiff2 : MemLp (W - W') 2 P := hW2.sub hW'2
    have hb1 : MemLp (fun x ↦ f (W' x) - f (W x)) 2 P :=
      MemLp.of_bound (((hf_meas.comp hW').sub (hf_meas.comp hW)).aestronglyMeasurable) 2
        (Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs]
          linarith [abs_sub (f (W' x)) (f (W x)), hf_bdd (W' x), hf_bdd (W x)])
    have hb2 : MemLp (fun x ↦ (W x - W' x) * df (W x)) 2 P :=
      (hdiff2.norm.const_mul 1).mono' (((hW.sub hW').mul (hdf_meas.comp hW)).aestronglyMeasurable)
        (Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, one_mul]
          exact mul_le_of_le_one_right (abs_nonneg _) (hdf_bdd (W x)))
    exact hdiff2.integrable_mul (hb1.add hb2)
  have hsq_df_int : Integrable (fun x ↦ (W x - W' x) ^ 2 * df (W x)) P :=
    (hsq_int.const_mul 1).mono'
      (((hW.sub hW').pow_const 2).mul (hdf_meas.comp hW)).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _), one_mul]
        exact mul_le_of_le_one_right (sq_nonneg _) (hdf_bdd (W x)))
  have hdecomp : cdf (P.map W) z - cdf (gaussianReal 0 1) z =
      ((∫ x, df (W x) * (1 - V x) ∂P) +
        (1 / (2 * lam)) * ∫ x, rem x ∂P) +
        ∫ x, f (W x) * R x ∂P := by
    have hv_prod_int : Integrable (fun x ↦ df (W x) * V x) P :=
      (hdfW_int.sub hdfV_int).congr
        (Eventually.of_forall fun x ↦ by dsimp only [Pi.sub_apply]; ring)
    have h1 : ∫ x, df (W x) * (1 - V x) ∂P =
        ∫ x, df (W x) ∂P - (1 / (2 * lam)) * ∫ x, (W x - W' x) ^ 2 * df (W x) ∂P := by
      rw [show (fun x ↦ df (W x) * (1 - V x)) = fun x ↦ df (W x) - df (W x) * V x
          from funext fun x ↦ by ring, integral_sub hdfW_int hv_prod_int]
      congr 1; dsimp only [V]
      calc ∫ x, df (W x) * ((1 / (2 * lam)) * (P[fun y ↦ (W y - W' y) ^ 2 | m]) x) ∂P
          = (1 / (2 * lam)) * ∫ x, df (W x) * (P[fun y ↦ (W y - W' y) ^ 2 | m]) x ∂P := by
            rw [← integral_const_mul]
            exact integral_congr_ae (Eventually.of_forall fun x ↦ by ring)
        _ = (1 / (2 * lam)) * ∫ x, df (W x) * (W x - W' x) ^ 2 ∂P := by
            dsimp only [Function.comp_apply] at hpull_sq; rw [← hpull_sq]
        _ = (1 / (2 * lam)) * ∫ x, (W x - W' x) ^ 2 * df (W x) ∂P := by
            congr 1; exact integral_congr_ae (Eventually.of_forall fun x ↦ mul_comm _ _)
    have h2 : ∫ x, (W x - W' x) * (f (W x) - f (W' x)) ∂P =
        ∫ x, (W x - W' x) ^ 2 * df (W x) ∂P - ∫ x, rem x ∂P := by
      rw [← integral_sub hsq_df_int hrem_int]
      exact integral_congr_ae (Eventually.of_forall fun x ↦ by dsimp only [rem]; ring)
    rw [hcdf_eq, h.integral_mul_eq_of_bounded hf_meas ⟨1, hf_bdd⟩, h1, h2]; ring
  rw [hdecomp]
  have hb1 : |∫ x, df (W x) * (1 - V x) ∂P| ≤ ∫ x, |1 - V x| ∂P :=
    abs_integral_le_integral_abs.trans
      (integral_mono hdfV_int.abs ((integrable_const 1).sub hV_int).abs fun x ↦ by
        dsimp only; rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (hdf_bdd (W x)))
  have hfR_int : Integrable (fun x ↦ f (W x) * R x) P :=
    hR_int.norm.mono' ((hf_meas.comp hW).aestronglyMeasurable.mul hR_int.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
        exact mul_le_of_le_one_left (abs_nonneg _) (hf_bdd (W x)))
  have hb3 : |∫ x, f (W x) * R x ∂P| ≤ ∫ x, |R x| ∂P :=
    abs_integral_le_integral_abs.trans (integral_mono hfR_int.abs hR_int.abs fun x ↦ by
      dsimp only; rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (hf_bdd (W x)))
  set C : ℝ := ∫ x, |(P[fun y ↦ (W y - W' y) * Δ_star y | m]) x| ∂P
  have hb2 : |(1 / (2 * lam)) * ∫ x, rem x ∂P| ≤ (1 / lam) * C := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / (2 * lam))]
    have hrem_abs : |∫ x, rem x ∂P| ≤ 2 * C := by
      let U1 : Ω → ℝ := fun x ↦ max (W x - W' x) 0 * Δ_star x * (g (W x) - g (W' x))
      let U2 : Ω → ℝ := fun x ↦ max (W' x - W x) 0 * Δ_star x * (hz (W x) - hz (W' x))
      let U2' : Ω → ℝ := fun x ↦ max (W x - W' x) 0 * Δ_star x * (hz (W' x) - hz (W x))
      let L2 : Ω → ℝ := fun x ↦ max (W' x - W x) 0 * Δ_star x * (g (W' x) - g (W x))
      have hg_meas : Measurable g := measurable_id.mul (continuous_indSteinSol z).measurable
      have hhz_meas : Measurable hz := measurable_const.indicator measurableSet_Iic
      have hU1_int : Integrable U1 P :=
        integrable_max_sub_mul_delta_mul_bdd hW hW' hΔ_meas
          ((hg_meas.comp hW).sub (hg_meas.comp hW')) hΔ2 hΔ_bound fun x ↦ by
            linarith [abs_sub (g (W x)) (g (W' x)), abs_mul_indSteinSol_le_one z (W x),
              abs_mul_indSteinSol_le_one z (W' x)]
      have hL2_int : Integrable L2 P :=
        integrable_max_sub_mul_delta_mul_bdd hW' hW hΔ_meas
          ((hg_meas.comp hW').sub (hg_meas.comp hW)) hΔ2
          (fun x ↦ by rw [abs_sub_comm]; exact hΔ_bound x) fun x ↦ by
            linarith [abs_sub (g (W' x)) (g (W x)), abs_mul_indSteinSol_le_one z (W' x),
              abs_mul_indSteinSol_le_one z (W x)]
      have hU2_int : Integrable U2 P :=
        integrable_max_sub_mul_delta_mul_bdd hW' hW hΔ_meas
          ((hhz_meas.comp hW).sub (hhz_meas.comp hW')) hΔ2
          (fun x ↦ by rw [abs_sub_comm]; exact hΔ_bound x) fun x ↦ by
            have h1 (u : ℝ) : |hz u| ≤ 1 := by dsimp only [hz]; by_cases hu : u ≤ z <;> simp [hu]
            linarith [abs_sub (hz (W x)) (hz (W' x)), h1 (W x), h1 (W' x)]
      have hU2'_int : Integrable U2' P :=
        integrable_max_sub_mul_delta_mul_bdd hW hW' hΔ_meas
          ((hhz_meas.comp hW').sub (hhz_meas.comp hW)) hΔ2 hΔ_bound fun x ↦ by
            have h1 (u : ℝ) : |hz u| ≤ 1 := by dsimp only [hz]; by_cases hu : u ≤ z <;> simp [hu]
            linarith [abs_sub (hz (W' x)) (hz (W x)), h1 (W' x), h1 (W x)]
      have hU2_eq : ∫ x, U2 x ∂P = ∫ x, U2' x ∂P :=
        (integral_triple_swap hW hW' hΔ_meas hmap3
          ((((measurable_fst.sub (measurable_fst.comp measurable_snd)).max measurable_const).mul
            (measurable_snd.comp measurable_snd)).mul
            ((hhz_meas.comp (measurable_fst.comp measurable_snd)).sub
              (hhz_meas.comp measurable_fst)))).symm
      have hL2_eq : ∫ x, L2 x ∂P = ∫ x, U1 x ∂P :=
        (integral_triple_swap hW hW' hΔ_meas hmap3
          ((((measurable_fst.sub (measurable_fst.comp measurable_snd)).max measurable_const).mul
            (measurable_snd.comp measurable_snd)).mul
            ((hg_meas.comp measurable_fst).sub
              (hg_meas.comp (measurable_fst.comp measurable_snd))))).symm
      have hU2'_id : U2' = fun x ↦
          max (W x - W' x) 0 * Δ_star x * (Set.Ico (W' x) (W x)).indicator (1 : ℝ → ℝ) z := by
        funext x; dsimp only [U2', hz]
        rcases le_or_gt (W x) (W' x) with hle | hgt
        · rw [max_eq_right (sub_nonpos.mpr hle), Ico_eq_empty (not_lt.mpr hle)]; simp
        · by_cases hW'z : W' x ≤ z
          · rw [indicator_of_mem (mem_Iic.mpr hW'z)]
            by_cases hWz : W x ≤ z
            · rw [indicator_of_mem (mem_Iic.mpr hWz), indicator_of_notMem (by simp [hWz])]; simp
            · have hmem : z ∈ Set.Ico (W' x) (W x) := ⟨hW'z, not_le.mp hWz⟩
              rw [indicator_of_notMem hWz, indicator_of_mem hmem]; simp
          · rw [indicator_of_notMem hW'z, indicator_of_notMem (fun hWz ↦ hW'z (hgt.le.trans hWz)),
              indicator_of_notMem (fun (hmem : z ∈ Set.Ico (W' x) (W x)) ↦ hW'z hmem.1)]; simp
      have hU1_le : ∫ x, U1 x ∂P ≤ C :=
        integral_max_sub_zero_mul_g_sub_le hm hWm hW' hΔ_meas hW2 hΔ2 hΔ_bound hmap3 z
      have hU2'_le : ∫ x, U2' x ∂P ≤ C := by
        rw [hU2'_id]
        exact integral_max_sub_zero_mul_indicator_Ico_le hm hWm hW' hΔ_meas hW2 hΔ2 hΔ_bound
          hmap3 z
      have hneg_sub (x : Ω) : -(W x - W' x) = W' x - W x := by ring
      have hbr_hi : ∫ x, rem x ∂P ≤ 2 * C := by
        have h1 := integral_mono hrem_int (hU1_int.add hU2_int) fun x ↦ by
          have hbr := (shaoZhang_pointwise_bracket (z := z) (hΔ_bound x)).2
          simpa only [Pi.add_apply, U1, U2, rem, g, hz, hneg_sub] using hbr
        dsimp only [Pi.add_apply] at h1
        rw [integral_add hU1_int hU2_int, hU2_eq] at h1; linarith
      have hbr_lo : -(2 * C) ≤ ∫ x, rem x ∂P := by
        have h1 := integral_mono (hU2'_int.add hL2_int).neg hrem_int fun x ↦ by
          have hbr := (shaoZhang_pointwise_bracket (z := z) (hΔ_bound x)).1
          simpa only [Pi.add_apply, Pi.neg_apply, U2', L2, rem, g, hz, hneg_sub] using hbr
        dsimp only [Pi.add_apply, Pi.neg_apply] at h1
        rw [integral_neg, integral_add hU2'_int hL2_int, hL2_eq] at h1; linarith
      exact abs_le.mpr ⟨hbr_lo, hbr_hi⟩
    calc (1 / (2 * lam)) * |∫ x, rem x ∂P|
        ≤ (1 / (2 * lam)) * (2 * C) := mul_le_mul_of_nonneg_left hrem_abs (by positivity)
      _ = (1 / lam) * C := by field_simp [hlam.ne']
  exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hb1 hb2)) hb3)

/-- **Bounded-Increment Kolmogorov–Smirnov Corollary**: if `(W, W')` is an approximate `lam`-linear
Stein exchangeable pair with remainder `R`, `MemLp W 2 P`, and `|W x - W' x| ≤ a` everywhere, then
`kolmogorovSmirnovDist (P.map W) (gaussianReal 0 1) ≤
  ∫ x, |1 - (1 / (2 * lam)) * (P[(W - W')^2 | m]) x| ∂P + ((∫ x, |W x| ∂P) + 1) * a +
  ∫ x, |R x| ∂P`. -/
theorem IsApproxLinearSteinPair.kolmogorovSmirnovDist_map_gaussianReal_le_of_abs_sub_le
    {Ω : Type*} {m : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {lam a : ℝ} {W W' R : Ω → ℝ}
    (h : IsApproxLinearSteinPair m P lam W W' R) (hW2 : MemLp W 2 P)
    (ha : ∀ x, |W x - W' x| ≤ a) :
    kolmogorovSmirnovDist (P.map W) (gaussianReal 0 1) ≤
      (∫ x, |1 - (1 / (2 * lam)) * (P[fun y ↦ (W y - W' y) ^ 2 | m]) x| ∂P) +
        ((∫ x, |W x| ∂P) + 1) * a +
        ∫ x, |R x| ∂P := by
  have ha_nn : 0 ≤ a := by
    by_cases hne : Nonempty Ω
    · obtain ⟨x₀⟩ := hne; exact (abs_nonneg _).trans (ha x₀)
    · exfalso
      have h0 : P Set.univ = 0 := by
        rw [Set.univ_eq_empty_iff.mpr (not_nonempty_iff.mp hne), measure_empty]
      have h1 : P Set.univ = 1 := IsProbabilityMeasure.measure_univ
      exact zero_ne_one (h0.symm.trans h1)
  rcases le_or_gt 1 (∫ x, |R x| ∂P) with hR1 | hR1
  · have hks : kolmogorovSmirnovDist (P.map W) (gaussianReal 0 1) ≤ 1 :=
      kolmogorovSmirnovDist_le_one _ _
    have ht1 : 0 ≤ ∫ x, |1 - (1 / (2 * lam)) * (P[fun y ↦ (W y - W' y) ^ 2 | m]) x| ∂P :=
      integral_nonneg fun _ ↦ abs_nonneg _
    have ht2 : 0 ≤ ((∫ x, |W x| ∂P) + 1) * a := by
      have hw_nn : 0 ≤ ∫ x, |W x| ∂P := integral_nonneg fun _ ↦ abs_nonneg _
      exact mul_nonneg (by linarith) ha_nn
    linarith
  · obtain ⟨-, hlam, -, hW_int, -, hR_int, hexch, hreg⟩ := isApproxLinearSteinPair_iff.mp h
    obtain ⟨hW, hW', hmap2⟩ := isExchangeablePair_iff.mp hexch
    have hmap3 : P.map (fun x ↦ (W x, W' x, a)) = P.map (fun x ↦ (W' x, W x, a)) := by
      let φ : ℝ × ℝ → ℝ × ℝ × ℝ := fun p ↦ (p.1, p.2, a)
      have hφ : Measurable φ := by fun_prop
      calc P.map (fun x ↦ (W x, W' x, a))
          = (P.map (fun x ↦ (W x, W' x))).map φ := (Measure.map_map hφ (hW.prodMk hW')).symm
        _ = (P.map (fun x ↦ (W' x, W x))).map φ := by rw [hmap2]
        _ = P.map (fun x ↦ (W' x, W x, a)) := Measure.map_map hφ (hW'.prodMk hW)
    have hbase := h.kolmogorovSmirnovDist_map_gaussianReal_le hW2 measurable_const ha hmap3
      (memLp_const a)
    have hce_smul : P[fun y ↦ (W y - W' y) * a | m] =ᵐ[P]
        fun x ↦ a * (lam * (W x + R x)) := by
      have hfn : (fun y ↦ (W y - W' y) * a) = a • (fun y ↦ W y - W' y) :=
        funext fun y ↦ by simp [smul_eq_mul, mul_comm]
      have hs : P[a • (fun y ↦ W y - W' y) | m] =ᵐ[P] a • P[fun y ↦ W y - W' y | m] :=
        condExp_smul a (fun y ↦ W y - W' y) m
      rw [hfn]
      filter_upwards [hs, hreg] with x hx1 hx2
      simp only [Pi.smul_apply, smul_eq_mul] at hx1; rw [hx1, hx2]
    have hmid : (1 / lam) * (∫ x, |(P[fun y ↦ (W y - W' y) * a | m]) x| ∂P) ≤
        ((∫ x, |W x| ∂P) + 1) * a := by
      have hint_eq : ∫ x, |(P[fun y ↦ (W y - W' y) * a | m]) x| ∂P =
          ∫ x, |a * (lam * (W x + R x))| ∂P :=
        integral_congr_ae (hce_smul.mono fun x hx ↦ by dsimp only; rw [hx])
      have hint_le : ∫ x, |a * (lam * (W x + R x))| ∂P ≤
          a * lam * ((∫ x, |W x| ∂P) + ∫ x, |R x| ∂P) := by
        have hdom : Integrable (fun x ↦ a * lam * (|W x| + |R x|)) P :=
          (hW_int.abs.add hR_int.abs).const_mul (a * lam)
        calc ∫ x, |a * (lam * (W x + R x))| ∂P
            ≤ ∫ x, a * lam * (|W x| + |R x|) ∂P :=
              integral_mono (integrable_condExp.abs.congr
                (hce_smul.mono fun x hx ↦ by dsimp only; rw [hx])) hdom fun x ↦ by
                dsimp only
                rw [abs_mul, abs_mul, abs_of_nonneg ha_nn, abs_of_pos hlam, ← mul_assoc]
                exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (mul_nonneg ha_nn hlam.le)
          _ = a * lam * ((∫ x, |W x| ∂P) + ∫ x, |R x| ∂P) := by
              rw [integral_const_mul, integral_add hW_int.abs hR_int.abs]
      rw [hint_eq]
      have h1 : (1 / lam) * (∫ x, |a * (lam * (W x + R x))| ∂P) ≤
          ((∫ x, |W x| ∂P) + ∫ x, |R x| ∂P) * a := by
        calc (1 / lam) * (∫ x, |a * (lam * (W x + R x))| ∂P)
            ≤ (1 / lam) * (a * lam * ((∫ x, |W x| ∂P) + ∫ x, |R x| ∂P)) :=
              mul_le_mul_of_nonneg_left hint_le (by positivity)
          _ = ((∫ x, |W x| ∂P) + ∫ x, |R x| ∂P) * a := by field_simp [hlam.ne']
      exact h1.trans (mul_le_mul_of_nonneg_right (by linarith) ha_nn)
    linarith

end ShaoZhangKolmogorov

end ProbabilityTheory

end
