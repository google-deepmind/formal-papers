/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Oscillatory Gamma Integrals and Monomial-Phase Asymptotics

Complex Laplace–Gamma identity on `{z : ℂ | 0 < z.re}`, explicit `2 * R^(α - 1)` tail bounds
and improper-integral limits for `∫ u in 0..R, exp (±i u) u^(α - 1)` (`0 < α < 1`), quantitative
asymptotic bounds for `∫ t in 0..ε, exp (±i c t^N)` and `∫ t in (-ε)..ε, exp (i c t^N)`
(`2 ≤ N`, `c ≠ 0`), and the `α = 1 / 2`, `N = 2` Fresnel specialization (`Γ(1 / 2) = √π`).

## Main declarations

* `Complex.integrableOn_exp_neg_mul_rpow`, `Complex.integral_exp_neg_mul_rpow_eq`
* `Complex.norm_integral_exp_I_mul_rpow_sub_le`,
  `Complex.norm_integral_exp_neg_I_mul_rpow_sub_le`
* `Complex.tendsto_integral_exp_I_mul_rpow_atTop`,
  `Complex.tendsto_integral_exp_neg_I_mul_rpow_atTop`
* `Complex.integral_exp_I_mul_pow_eq`, `Complex.norm_integral_exp_I_mul_pow_sub_le`,
  `Complex.norm_integral_exp_neg_I_mul_pow_sub_le`
* `Complex.norm_integral_Icc_exp_I_mul_pow_even_pos_sub_le`,
  `Complex.norm_integral_Icc_exp_I_mul_pow_even_neg_sub_le`,
  `Complex.norm_integral_Icc_exp_I_mul_pow_odd_sub_le`
* `Complex.norm_integral_exp_I_mul_rpow_half_sub_le`, `Complex.norm_integral_exp_I_mul_sq_sub_le`,
  `Complex.norm_integral_Icc_exp_I_mul_sq_sub_le`

## References

* Alexander Borichev, Karine Fouchet, Rachid Zarouf, *On the Fourier coefficients of powers of a
  finite Blaschke product*, arXiv:2401.17520 (2024) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace Complex

/-! ### Laplace–Gamma Identity on the Open Right Half-Plane -/

private lemma integrableOn_real_exp_neg_mul_rpow {α t : ℝ} (hα : 0 < α) (ht : 0 < t) :
    IntegrableOn (fun u : ℝ ↦ Real.exp (-(t * u)) * u ^ (α - 1)) (Ioi (0 : ℝ)) := by
  have h1 : IntegrableOn (fun u : ℝ ↦ Real.exp (-(t * u)) * (t * u) ^ (α - 1)) (Ioi (0 : ℝ)) :=
    (integrableOn_Ioi_comp_mul_left_iff (fun v : ℝ ↦ Real.exp (-v) * v ^ (α - 1)) 0 ht).2
      (by simpa [mul_zero] using Real.GammaIntegral_convergent hα)
  have h2 : IntegrableOn _ (Ioi (0 : ℝ)) := h1.const_mul (t ^ (-(α - 1)))
  refine h2.congr_fun (fun u (hu : 0 < u) ↦ ?_) measurableSet_Ioi
  dsimp only; rw [Real.mul_rpow ht.le hu.le]
  have hpow : t ^ (-(α - 1)) * t ^ (α - 1) = 1 := by
    rw [← Real.rpow_add ht, neg_add_cancel, Real.rpow_zero]
  linear_combination (Real.exp (-(t * u)) * u ^ (α - 1)) * hpow

private lemma aestronglyMeasurable_exp_mul_rpow {s : Set ℝ} (hs : ∀ u ∈ s, (0 : ℝ) < u)
    (hm : MeasurableSet s) (f : ℝ → ℂ) (hf : Continuous f) (r : ℝ) :
    AEStronglyMeasurable (fun u : ℝ ↦ f u * ((u ^ r : ℝ) : ℂ)) (volume.restrict s) :=
  ((hf.continuousOn).mul (continuous_ofReal.comp_continuousOn
    (continuousOn_id.rpow_const fun u hu ↦ Or.inl (ne_of_gt (hs u hu))))).aestronglyMeasurable hm

private lemma norm_exp_neg_mul_re_le {z : ℂ} {r u : ℝ} (hz : r ≤ z.re) (hu : 0 ≤ u) :
    Real.exp (-(z * (u : ℂ))).re ≤ Real.exp (-(r * u)) := by
  apply Real.exp_le_exp.mpr
  simp only [neg_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]; nlinarith

private lemma norm_exp_neg_mul_div_le {z : ℂ} (hzre : 0 ≤ z.re) (hznorm : 1 ≤ ‖z‖)
    {u : ℝ} (hu : 0 ≤ u) : ‖exp (-(z * (u : ℂ))) / (-z)‖ ≤ 1 := by
  rw [norm_div, norm_neg, norm_exp]
  exact (div_le_one (by linarith)).mpr
    ((by simpa using norm_exp_neg_mul_re_le (r := 0) hzre hu : Real.exp _ ≤ 1).trans hznorm)

/-- Integrability of the complex Laplace–Gamma integrand `u ↦ exp (-(z * u)) * u^(α - 1)` on
`(0, ∞)` for every `0 < α` and every `z : ℂ` in the open right half-plane `0 < z.re`. -/
theorem integrableOn_exp_neg_mul_rpow {α : ℝ} (hα : 0 < α) {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn (fun u : ℝ ↦ exp (-(z * (u : ℂ))) * ((u ^ (α - 1) : ℝ) : ℂ)) (Ioi (0 : ℝ)) := by
  refine (integrableOn_real_exp_neg_mul_rpow hα hz).mono'
    (aestronglyMeasurable_exp_mul_rpow (fun _ hu ↦ hu) measurableSet_Ioi _ (by fun_prop) _) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
  rw [norm_mul, norm_exp, norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hu.le _)]
  simp [neg_re, mul_re]

private lemma integral_exp_neg_mul_rpow_ofReal {α t : ℝ} (hα : 0 < α) (ht : 0 < t) :
    ∫ u in Ioi (0 : ℝ), exp (-((t : ℂ) * (u : ℂ))) * ((u ^ (α - 1) : ℝ) : ℂ) =
      exp (-(α : ℂ) * log (t : ℂ)) * (Real.Gamma α : ℂ) := by
  have hreal :
      ∫ u in Ioi (0 : ℝ), Real.exp (-(t * u)) * u ^ (α - 1) = t ^ (-α) * Real.Gamma α := by
    have h := _root_.integral_rpow_mul_exp_neg_mul_rpow (p := 1) (q := α - 1) (b := t)
      zero_lt_one (by linarith) ht
    have hcongr : (∫ u in Ioi (0 : ℝ), Real.exp (-(t * u)) * u ^ (α - 1)) =
        ∫ u in Ioi (0 : ℝ), u ^ (α - 1) * Real.exp (-t * u ^ (1 : ℝ)) :=
      setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by rw [Real.rpow_one, mul_comm, neg_mul]
    rw [hcongr, h, show α - 1 + 1 = α by ring]; simp only [div_one, mul_one]
  have h1 :
      (∫ u in Ioi (0 : ℝ), ((Real.exp (-(t * u)) * u ^ (α - 1) : ℝ) : ℂ)) =
        (((∫ u in Ioi (0 : ℝ), Real.exp (-(t * u)) * u ^ (α - 1)) : ℝ) : ℂ) := integral_ofReal
  rw [setIntegral_congr_fun measurableSet_Ioi (fun u (_ : u ∈ Ioi (0 : ℝ)) ↦ show
      exp (-((t : ℂ) * (u : ℂ))) * ((u ^ (α - 1) : ℝ) : ℂ) =
        ((Real.exp (-(t * u)) * u ^ (α - 1) : ℝ) : ℂ) by
      rw [ofReal_mul, ofReal_exp, ofReal_neg, ofReal_mul]),
    h1, hreal, Real.rpow_def_of_pos ht, ofReal_mul, ofReal_exp, ofReal_mul,
    ofReal_neg, ofReal_log ht.le, mul_comm (log (t : ℂ))]

private lemma differentiableOn_integral_exp_neg_mul_rpow {α : ℝ} (hα : 0 < α) :
    DifferentiableOn ℂ
      (fun z : ℂ ↦ ∫ u in Ioi (0 : ℝ), exp (-(z * (u : ℂ))) * ((u ^ (α - 1) : ℝ) : ℂ))
      {z : ℂ | 0 < z.re} := by
  intro z₀ (hre : 0 < z₀.re)
  let r : ℝ := z₀.re / 2
  have hr : 0 < r := half_pos hre
  have hs : Metric.ball z₀ r ∈ 𝓝 z₀ := Metric.ball_mem_nhds z₀ hr
  have hball_re : ∀ z ∈ Metric.ball z₀ r, r < z.re := fun z hz ↦ by
    have hdist : |z.re - z₀.re| < r := by
      calc |z.re - z₀.re| = |(z - z₀).re| := by simp
      _ ≤ ‖z - z₀‖ := Complex.abs_re_le_norm _
      _ < r := by simpa [dist_eq_norm] using hz
    have h1 := (abs_lt.mp hdist).1; dsimp only [r] at h1 ⊢; linarith
  have hF_meas : ∀ᶠ z in 𝓝 z₀,
      AEStronglyMeasurable (fun u : ℝ ↦ exp (-(z * (u : ℂ))) * ((u ^ (α - 1) : ℝ) : ℂ))
        (volume.restrict (Ioi (0 : ℝ))) := eventually_of_mem hs fun z hz ↦
    (integrableOn_exp_neg_mul_rpow hα (lt_trans hr (hball_re z hz))).aestronglyMeasurable
  have hbound : ∀ᵐ (u : ℝ) ∂(volume.restrict (Ioi (0 : ℝ))), ∀ z ∈ Metric.ball z₀ r,
      ‖(-(u : ℂ) * exp (-(z * (u : ℂ)))) * ((u ^ (α - 1) : ℝ) : ℂ)‖ ≤
        Real.exp (-(r * u)) * u ^ ((α + 1) - 1) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u) z hz
    rw [norm_mul, norm_mul, norm_neg, norm_real, norm_exp, norm_real,
      Real.norm_of_nonneg hu.le, Real.norm_of_nonneg (Real.rpow_nonneg hu.le _)]
    have hpow : u * u ^ (α - 1) = u ^ ((α + 1) - 1) := by
      have hadd := Real.rpow_add hu 1 (α - 1); rw [Real.rpow_one] at hadd
      rw [← hadd, show 1 + (α - 1) = (α + 1) - 1 by ring]
    calc u * Real.exp (-(z * (u : ℂ))).re * u ^ (α - 1)
        = Real.exp (-(z * (u : ℂ))).re * (u * u ^ (α - 1)) := by ring
      _ ≤ Real.exp (-(r * u)) * u ^ ((α + 1) - 1) := by
        rw [hpow]; exact mul_le_mul_of_nonneg_right
          (norm_exp_neg_mul_re_le (hball_re z hz).le hu.le) (Real.rpow_nonneg hu.le _)
  have hdiff : ∀ᵐ (u : ℝ) ∂(volume.restrict (Ioi (0 : ℝ))), ∀ z ∈ Metric.ball z₀ r,
      HasDerivAt (fun w : ℂ ↦ exp (-(w * (u : ℂ))) * ((u ^ (α - 1) : ℝ) : ℂ))
        ((-(u : ℂ) * exp (-(z * (u : ℂ)))) * ((u ^ (α - 1) : ℝ) : ℂ)) z :=
    Eventually.of_forall fun u z _ ↦ by
      have h1 : HasDerivAt (fun w : ℂ ↦ -(w * (u : ℂ))) (-(u : ℂ)) z := by
        simpa using ((hasDerivAt_id z).mul_const (u : ℂ)).fun_neg
      simpa [mul_comm] using h1.cexp.mul_const ((u ^ (α - 1) : ℝ) : ℂ)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hF_meas
    (integrableOn_exp_neg_mul_rpow hα hre)
    (aestronglyMeasurable_exp_mul_rpow (fun _ hu ↦ hu) measurableSet_Ioi _ (by fun_prop) _)
    hbound (integrableOn_real_exp_neg_mul_rpow (by linarith) hr) hdiff).2.differentiableAt
    |>.differentiableWithinAt

/-- Complex Laplace–Gamma identity on the open right half-plane: for `0 < α` and `0 < z.re`,
`∫ u in Ioi 0, exp (-(z * u)) * u^(α - 1) = exp (-α * log z) * Γ(α)`. -/
theorem integral_exp_neg_mul_rpow_eq {α : ℝ} (hα : 0 < α) {z : ℂ} (hz : 0 < z.re) :
    ∫ u in Ioi (0 : ℝ), exp (-(z * (u : ℂ))) * ((u ^ (α - 1) : ℝ) : ℂ) =
      exp (-(α : ℂ) * log z) * (Real.Gamma α : ℂ) := by
  let U : Set ℂ := {w : ℂ | 0 < w.re}
  let f : ℂ → ℂ := fun w ↦ ∫ u in Ioi (0 : ℝ), exp (-(w * (u : ℂ))) * ((u ^ (α - 1) : ℝ) : ℂ)
  let g : ℂ → ℂ := fun w ↦ exp (-(α : ℂ) * log w) * (Real.Gamma α : ℂ)
  have hUopen : IsOpen U := isOpen_lt continuous_const continuous_re
  have hUpreconn : IsPreconnected U := (convex_halfSpace_re_gt 0).isPreconnected
  have hf : AnalyticOnNhd ℂ f U :=
    (differentiableOn_integral_exp_neg_mul_rpow hα).analyticOnNhd hUopen
  have hg : AnalyticOnNhd ℂ g U := DifferentiableOn.analyticOnNhd (fun w hw ↦
    (((differentiableAt_const _).mul (differentiableAt_log (Or.inl hw))).cexp.mul_const
      _).differentiableWithinAt) hUopen
  have hclos : (1 : ℂ) ∈ closure ({w : ℂ | f w = g w} \ {(1 : ℂ)}) := by
    rw [mem_closure_iff_seq_limit]
    refine ⟨fun n : ℕ ↦ (((1 : ℝ) + 1 / ((n : ℝ) + 1) : ℝ) : ℂ), fun n ↦ ⟨?_, ?_⟩, ?_⟩
    · exact integral_exp_neg_mul_rpow_ofReal hα (by positivity)
    · intro heq; have hre := congr_arg re heq; simp only [ofReal_re, one_re] at hre
      linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
    · have ht : Tendsto (fun n : ℕ ↦ (1 : ℝ) + 1 / ((n : ℝ) + 1)) atTop (𝓝 (1 : ℝ)) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat
      simpa [Function.comp_def] using (continuous_ofReal.tendsto (1 : ℝ)).comp ht
  exact hf.eqOn_of_preconnected_of_mem_closure hg hUpreconn (by simp [U]) hclos hz

/-! ### Improper Oscillatory Gamma Integral and Explicit Tail Bound -/

private lemma norm_integral_exp_neg_mul_rpow_tail_le {α R ε : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hR : 0 < R) (hε : 0 < ε) :
    ‖∫ u in Ioi R, exp (-(((ε : ℂ) - I) * (u : ℂ))) * ((u ^ (α - 1) : ℝ) : ℂ)‖ ≤
      2 * R ^ (α - 1) := by
  let z : ℂ := (ε : ℂ) - I
  have hzre : 0 < z.re := by simp [z, hε]
  have hznorm : 1 ≤ ‖z‖ := (by simp [z] : (1 : ℝ) = |z.im|).trans_le (abs_im_le_norm z)
  have hzne : z ≠ 0 := norm_pos_iff.mp (by linarith)
  refine le_of_tendsto (continuous_norm.continuousAt.tendsto.comp
    (intervalIntegral_tendsto_integral_Ioi R
      ((integrableOn_exp_neg_mul_rpow hα₀ hzre).mono_set (Ioi_subset_Ioi hR.le)) tendsto_id)) ?_
  filter_upwards [eventually_ge_atTop R] with M hRM
  dsimp only [Function.comp_apply, id_eq]
  have hpos_mem : ∀ u ∈ uIcc R M, 0 < u := fun u hu ↦ by rw [uIcc_of_le hRM] at hu; linarith [hu.1]
  have hu_deriv : ∀ u ∈ uIcc R M,
      HasDerivAt (fun t : ℝ ↦ ((t ^ (α - 1) : ℝ) : ℂ)) (((α - 1) * u ^ (α - 2) : ℝ) : ℂ) u :=
    fun u hu ↦ by
      have h := Real.hasDerivAt_rpow_const (p := α - 1) (Or.inl (ne_of_gt (hpos_mem u hu)))
      rw [show α - 1 - 1 = α - 2 by ring] at h; exact h.ofReal_comp
  have hv_deriv : ∀ u ∈ uIcc R M,
      HasDerivAt (fun t : ℝ ↦ exp (-(z * (t : ℂ))) / (-z)) (exp (-(z * (u : ℂ)))) u :=
    fun u _ ↦ by
      have h1 : HasDerivAt (fun t : ℝ ↦ -(z * (t : ℂ))) (-z) u := by
        simpa using (((hasDerivAt_id u).ofReal_comp).const_mul z).fun_neg
      convert h1.cexp.div_const (-z) using 1; field_simp [hzne]
  have hpow_cont : ∀ c : ℝ, ContinuousOn (fun u : ℝ ↦ c * u ^ (α - 2)) (uIcc R M) := fun c ↦
    continuousOn_const.mul <|
      continuousOn_id.rpow_const fun u hu ↦ Or.inl (ne_of_gt (hpos_mem u hu))
  have hu'_int : IntervalIntegrable
      (fun u : ℝ ↦ (((α - 1) * u ^ (α - 2) : ℝ) : ℂ)) volume R M :=
    (continuous_ofReal.comp_continuousOn (hpow_cont (α - 1))).intervalIntegrable
  have hv'_int : IntervalIntegrable (fun u : ℝ ↦ exp (-(z * (u : ℂ)))) volume R M :=
    (by fun_prop : Continuous fun u : ℝ ↦ exp (-(z * (u : ℂ)))).intervalIntegrable R M
  rw [intervalIntegral.integral_congr (fun _ _ ↦ mul_comm _ _ : ∀ x ∈ uIcc R M, _),
    intervalIntegral.integral_mul_deriv_eq_deriv_mul hu_deriv hv_deriv hu'_int hv'_int]
  have hbdry_le :
      ∀ t : ℝ, 0 ≤ t → ‖((t ^ (α - 1) : ℝ) : ℂ) * (exp (-(z * (t : ℂ))) / (-z))‖ ≤ t ^ (α - 1) :=
    fun t ht ↦ by
      rw [norm_mul, norm_real, Real.norm_of_nonneg (Real.rpow_nonneg ht _)]
      exact mul_le_of_le_one_right (Real.rpow_nonneg ht _)
        (norm_exp_neg_mul_div_le hzre.le hznorm ht)
  let tailInt : ℂ :=
    ∫ u in R..M, (((α - 1) * u ^ (α - 2) : ℝ) : ℂ) * (exp (-(z * (u : ℂ))) / (-z))
  have hint_bound : ‖tailInt‖ ≤ R ^ (α - 1) - M ^ (α - 1) := by
    have hcont_real : IntervalIntegrable (fun u : ℝ ↦ (1 - α) * u ^ (α - 2)) volume R M :=
      (hpow_cont (1 - α)).intervalIntegrable
    have hle : ‖tailInt‖ ≤ ∫ u in R..M, (1 - α) * u ^ (α - 2) := by
      refine intervalIntegral.norm_integral_le_of_norm_le hRM ?_ hcont_real
      filter_upwards with u hu
      have hu' : 0 < u := lt_trans hR hu.1
      rw [norm_mul, norm_real, Real.norm_eq_abs, abs_mul, abs_of_neg (by linarith : α - 1 < 0),
        abs_of_nonneg (Real.rpow_nonneg hu'.le _),
        show -(α - 1) * u ^ (α - 2) = (1 - α) * u ^ (α - 2) by ring]
      exact mul_le_of_le_one_right (mul_nonneg (by linarith) (Real.rpow_nonneg hu'.le _))
        (norm_exp_neg_mul_div_le hzre.le hznorm hu'.le)
    have hftc : ∀ u ∈ uIcc R M,
        HasDerivAt (fun t : ℝ ↦ -(t ^ (α - 1))) ((1 - α) * u ^ (α - 2)) u := fun u hu ↦ by
      have h := (Real.hasDerivAt_rpow_const (p := α - 1) (Or.inl (ne_of_gt (hpos_mem u hu)))).neg
      convert h using 1; ring_nf
    linarith [show ∫ u in R..M, (1 - α) * u ^ (α - 2) = R ^ (α - 1) - M ^ (α - 1) by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hftc hcont_real]; ring]
  calc ‖((M ^ (α - 1) : ℝ) : ℂ) * (exp (-(z * (M : ℂ))) / (-z)) -
        ((R ^ (α - 1) : ℝ) : ℂ) * (exp (-(z * (R : ℂ))) / (-z)) - tailInt‖
      ≤ ‖((M ^ (α - 1) : ℝ) : ℂ) * (exp (-(z * (M : ℂ))) / (-z)) -
          ((R ^ (α - 1) : ℝ) : ℂ) * (exp (-(z * (R : ℂ))) / (-z))‖ + ‖tailInt‖ := norm_sub_le _ _
    _ ≤ (M ^ (α - 1) + R ^ (α - 1)) + (R ^ (α - 1) - M ^ (α - 1)) :=
      add_le_add ((norm_sub_le _ _).trans (add_le_add (hbdry_le M (by linarith))
        (hbdry_le R hR.le))) hint_bound
    _ = 2 * R ^ (α - 1) := by ring

/-- Explicit tail bound for the oscillatory Gamma integral: for `0 < α < 1` and `0 < R`,
`‖∫ u in 0..R, exp (i u) u^(α - 1) - exp (i π α / 2) Γ(α)‖ ≤ 2 * R^(α - 1)`. -/
theorem norm_integral_exp_I_mul_rpow_sub_le {α R : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hR : 0 < R) :
    ‖(∫ u in (0 : ℝ)..R, exp (I * (u : ℂ)) * ((u ^ (α - 1) : ℝ) : ℂ)) -
        exp (I * ((Real.pi * α / 2 : ℝ) : ℂ)) * (Real.Gamma α : ℂ)‖ ≤
      2 * R ^ (α - 1) := by
  have hz_tend : Tendsto (fun ε : ℝ ↦ (ε : ℂ) - I) (𝓝[>] (0 : ℝ)) (𝓝 (-I)) := by
    simpa using ((continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds).sub tendsto_const_nhds
  have htend_lhs :
      Tendsto
        (fun ε : ℝ ↦ ∫ u in (0 : ℝ)..R,
          exp (-(((ε : ℂ) - I) * (u : ℂ))) * ((u ^ (α - 1) : ℝ) : ℂ))
        (𝓝[>] (0 : ℝ))
        (𝓝 (∫ u in (0 : ℝ)..R, exp (I * (u : ℂ)) * ((u ^ (α - 1) : ℝ) : ℂ))) := by
    simp_rw [intervalIntegral.integral_of_le hR.le]
    refine tendsto_integral_filter_of_dominated_convergence (fun u : ℝ ↦ u ^ (α - 1))
      (Eventually.of_forall fun ε ↦
        aestronglyMeasurable_exp_mul_rpow (s := Ioc 0 R) (fun _ hu ↦ hu.1) measurableSet_Ioc
          (fun u : ℝ ↦ exp (-(((ε : ℂ) - I) * (u : ℂ)))) (by fun_prop) (α - 1))
      ?_ (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := R) (by linarith)).1 ?_
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u (hu : u ∈ Ioc 0 R)
      rw [norm_mul, norm_exp, norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hu.1.le _)]
      have hexp := norm_exp_neg_mul_re_le (z := (ε : ℂ) - I) (r := 0) (by simp [hε.le]) hu.1.le
      rw [zero_mul, neg_zero, Real.exp_zero] at hexp
      exact mul_le_of_le_one_left (Real.rpow_nonneg hu.1.le _) hexp
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u _
      have h1 : Tendsto (fun ε : ℝ ↦ -(((ε : ℂ) - I) * (u : ℂ))) (𝓝[>] (0 : ℝ))
          (𝓝 (I * (u : ℂ))) := by simpa [neg_mul] using (hz_tend.mul_const (u : ℂ)).neg
      exact ((continuous_exp.tendsto _).comp h1).mul_const _
  have htend_rhs :
      Tendsto
        (fun ε : ℝ ↦ exp (-(α : ℂ) * log ((ε : ℂ) - I)) * (Real.Gamma α : ℂ))
        (𝓝[>] (0 : ℝ))
        (𝓝 (exp (I * ((Real.pi * α / 2 : ℝ) : ℂ)) * (Real.Gamma α : ℂ))) := by
    have hlog : Tendsto (fun ε : ℝ ↦ log ((ε : ℂ) - I)) (𝓝[>] (0 : ℝ)) (𝓝 (log (-I))) :=
      (differentiableAt_log (Or.inr (by simp))).continuousAt.tendsto.comp hz_tend
    have harg : -(α : ℂ) * log (-I) = I * ((Real.pi * α / 2 : ℝ) : ℂ) := by
      rw [log_neg_I]; push_cast; ring
    rw [← harg]; exact ((continuous_exp.tendsto _).comp (tendsto_const_nhds.mul hlog)).mul_const _
  refine le_of_tendsto (htend_lhs.sub htend_rhs).norm ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  let z : ℂ := (ε : ℂ) - I
  have hzre : 0 < z.re := by simp [z, hε]
  have hint := integrableOn_exp_neg_mul_rpow hα₀ hzre
  have hsplit :
      (∫ u in Ioi (0 : ℝ), exp (-(z * (u : ℂ))) * ((u ^ (α - 1) : ℝ) : ℂ)) =
        (∫ u in (0 : ℝ)..R, exp (-(z * (u : ℂ))) * ((u ^ (α - 1) : ℝ) : ℂ)) +
        ∫ u in Ioi R, exp (-(z * (u : ℂ))) * ((u ^ (α - 1) : ℝ) : ℂ) := by
    rw [intervalIntegral.integral_of_le hR.le, ← setIntegral_union Set.Ioc_disjoint_Ioi_same
      measurableSet_Ioi (hint.mono_set Ioc_subset_Ioi_self) (hint.mono_set (Ioi_subset_Ioi hR.le)),
      Set.Ioc_union_Ioi_eq_Ioi hR.le]
  have hsub :
      (∫ u in (0 : ℝ)..R, exp (-(z * (u : ℂ))) * ((u ^ (α - 1) : ℝ) : ℂ)) -
        exp (-(α : ℂ) * log z) * (Real.Gamma α : ℂ) =
      -(∫ u in Ioi R, exp (-(z * (u : ℂ))) * ((u ^ (α - 1) : ℝ) : ℂ)) := by
    rw [← integral_exp_neg_mul_rpow_eq hα₀ hzre, hsplit]; ring
  rw [hsub, norm_neg]; exact norm_integral_exp_neg_mul_rpow_tail_le hα₀ hα₁ hR hε

private lemma conj_integral_exp_I_mul {b : ℝ} (hb : 0 ≤ b) (f g : ℝ → ℝ) :
    starRingEnd ℂ (∫ t in (0 : ℝ)..b, exp (I * ((f t : ℝ) : ℂ)) * ((g t : ℝ) : ℂ)) =
      ∫ t in (0 : ℝ)..b, exp (-(I * ((f t : ℝ) : ℂ))) * ((g t : ℝ) : ℂ) := by
  rw [intervalIntegral.integral_of_le hb, intervalIntegral.integral_of_le hb, ← integral_conj]
  refine setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ ?_
  rw [map_mul, ← exp_conj, map_mul, conj_I, conj_ofReal, conj_ofReal, neg_mul]

/-- Conjugate explicit tail bound for the oscillatory Gamma integral: for `0 < α < 1` and `0 < R`,
`‖∫ u in 0..R, exp (-i u) u^(α - 1) - exp (-i π α / 2) Γ(α)‖ ≤ 2 * R^(α - 1)`. -/
theorem norm_integral_exp_neg_I_mul_rpow_sub_le {α R : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hR : 0 < R) :
    ‖(∫ u in (0 : ℝ)..R, exp (-(I * (u : ℂ))) * ((u ^ (α - 1) : ℝ) : ℂ)) -
        exp (-(I * ((Real.pi * α / 2 : ℝ) : ℂ))) * (Real.Gamma α : ℂ)‖ ≤
      2 * R ^ (α - 1) := by
  have h := norm_integral_exp_I_mul_rpow_sub_le hα₀ hα₁ hR
  rwa [← norm_conj, map_sub, map_mul, ← exp_conj, map_mul, conj_I, conj_ofReal, conj_ofReal,
    neg_mul, conj_integral_exp_I_mul hR.le (fun u ↦ u) (fun u ↦ u ^ (α - 1))] at h

private lemma tendsto_rpow_sub_one_atTop {α : ℝ} (hα₁ : α < 1) :
    Tendsto (fun R : ℝ ↦ 2 * R ^ (α - 1)) atTop (𝓝 0) := by
  simpa [show -(1 - α) = α - 1 by ring] using
    (tendsto_rpow_neg_atTop (sub_pos.mpr hα₁)).const_mul 2

/-- Improper oscillatory Gamma integral limit: for `0 < α < 1`,
`∫ u in 0..R, exp (i u) u^(α - 1) → exp (i π α / 2) Γ(α)` as `R → +∞`. -/
theorem tendsto_integral_exp_I_mul_rpow_atTop {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    Tendsto
      (fun R : ℝ ↦ ∫ u in (0 : ℝ)..R, exp (I * (u : ℂ)) * ((u ^ (α - 1) : ℝ) : ℂ))
      atTop (𝓝 (exp (I * ((Real.pi * α / 2 : ℝ) : ℂ)) * (Real.Gamma α : ℂ))) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (eventually_gt_atTop (0 : ℝ) |>.mono fun _ hR ↦ norm_integral_exp_I_mul_rpow_sub_le hα₀ hα₁ hR)
    (tendsto_rpow_sub_one_atTop hα₁)

/-- Conjugate improper oscillatory Gamma integral limit: for `0 < α < 1`,
`∫ u in 0..R, exp (-i u) u^(α - 1) → exp (-i π α / 2) Γ(α)` as `R → +∞`. -/
theorem tendsto_integral_exp_neg_I_mul_rpow_atTop {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    Tendsto
      (fun R : ℝ ↦ ∫ u in (0 : ℝ)..R, exp (-(I * (u : ℂ))) * ((u ^ (α - 1) : ℝ) : ℂ))
      atTop (𝓝 (exp (-(I * ((Real.pi * α / 2 : ℝ) : ℂ))) * (Real.Gamma α : ℂ))) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (eventually_gt_atTop (0 : ℝ) |>.mono fun _ hR ↦
      norm_integral_exp_neg_I_mul_rpow_sub_le hα₀ hα₁ hR)
    (tendsto_rpow_sub_one_atTop hα₁)

/-! ### Monomial-Phase Oscillatory Integrals -/

private lemma monomial_subst_factor {N : ℕ} (hN : 2 ≤ N) {c t : ℝ} (hc : 0 < c) (ht : 0 < t) :
    (N : ℝ)⁻¹ * c ^ (-(1 : ℝ) / N) * (c * ((N : ℝ) * t ^ (N - 1))) *
      (c * t ^ N) ^ ((1 : ℝ) / N - 1) = 1 := by
  have hNne : (N : ℝ) ≠ 0 := by positivity
  rw [Real.mul_rpow hc.le (pow_nonneg ht.le N)]
  have hc_part : c ^ (-(1 : ℝ) / N) * c * c ^ ((1 : ℝ) / N - 1) = 1 := by
    conv_lhs => arg 1; arg 2; rw [← Real.rpow_one c]
    rw [← Real.rpow_add hc, ← Real.rpow_add hc,
      show -(1 : ℝ) / N + 1 + ((1 : ℝ) / N - 1) = 0 by ring, Real.rpow_zero]
  have ht_part : t ^ (N - 1) * (t ^ N) ^ ((1 : ℝ) / N - 1) = 1 := by
    rw [← Real.rpow_natCast t (N - 1), ← Real.rpow_natCast t N, ← Real.rpow_mul ht.le,
      ← Real.rpow_add ht, Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one,
      show (N : ℝ) - 1 + (N : ℝ) * ((1 : ℝ) / N - 1) = 0 by field_simp [hNne]; ring,
      Real.rpow_zero]
  calc
    (N : ℝ)⁻¹ * c ^ (-(1 : ℝ) / N) * (c * ((N : ℝ) * t ^ (N - 1))) *
        (c ^ ((1 : ℝ) / N - 1) * (t ^ N) ^ ((1 : ℝ) / N - 1))
        = ((N : ℝ)⁻¹ * (N : ℝ)) * (c ^ (-(1 : ℝ) / N) * c * c ^ ((1 : ℝ) / N - 1)) *
          (t ^ (N - 1) * (t ^ N) ^ ((1 : ℝ) / N - 1)) := by ring
    _ = 1 := by rw [inv_mul_cancel₀ hNne, hc_part, ht_part]; ring

/-- Monomial substitution reducing `∫ t in 0..ε, exp (i c t^N)` (for `2 ≤ N`, `0 < c`, `0 < ε`)
to an oscillatory Gamma integral with exponent `α = 1 / N`. -/
theorem integral_exp_I_mul_pow_eq {N : ℕ} (hN : 2 ≤ N) {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) :
    ∫ t in (0 : ℝ)..ε, exp (I * ((c * t ^ N : ℝ) : ℂ)) =
      ((N : ℂ)⁻¹ * ((c ^ (-(1 : ℝ) / N) : ℝ) : ℂ)) *
        ∫ u in (0 : ℝ)..(c * ε ^ N),
          exp (I * (u : ℂ)) * ((u ^ ((1 : ℝ) / N - 1) : ℝ) : ℂ) := by
  let g : ℝ → ℂ := fun u ↦ exp (I * (u : ℂ)) * ((u ^ ((1 : ℝ) / N - 1) : ℝ) : ℂ)
  have hsub := intervalIntegral.integral_deriv_smul_comp_of_deriv_nonneg (g := g)
    (Continuous.continuousOn (by fun_prop))
    (fun t _ ↦ (hasDerivAt_pow N t).const_mul c)
    (fun t ht ↦ by
      have ht0 : 0 ≤ t := by rw [min_eq_left hε.le] at ht; exact ht.1.le
      exact mul_nonneg hc.le (mul_nonneg (Nat.cast_nonneg N) (pow_nonneg ht0 _)))
  rw [show c * (0 : ℝ) ^ N = 0 by simp [zero_pow (by omega : N ≠ 0)]] at hsub
  rw [← hsub, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun t ht ↦ ?_)
  rw [uIoc_of_le hε.le] at ht; dsimp only [Function.comp_apply, g]; rw [real_smul]
  have hcast :
      ((N : ℂ)⁻¹ * ((c ^ (-(1 : ℝ) / N) : ℝ) : ℂ)) *
        (((c * ((N : ℝ) * t ^ (N - 1)) : ℝ) : ℂ) *
          (exp (I * ((c * t ^ N : ℝ) : ℂ)) * (((c * t ^ N) ^ ((1 : ℝ) / N - 1) : ℝ) : ℂ))) =
      (((N : ℝ)⁻¹ * c ^ (-(1 : ℝ) / N) * (c * ((N : ℝ) * t ^ (N - 1))) *
          (c * t ^ N) ^ ((1 : ℝ) / N - 1) : ℝ) : ℂ) *
        exp (I * ((c * t ^ N : ℝ) : ℂ)) := by push_cast; ring
  rw [hcast, monomial_subst_factor hN hc ht.1, ofReal_one, one_mul]

/-- Quantitative one-sided asymptotic bound for the monomial-phase oscillatory integral on
`[0, ε]`: for `2 ≤ N`, `0 < c`, and `0 < ε`,
`‖∫ t in 0..ε, exp (i c t^N) - N⁻¹ c^(-1/N) Γ(1/N) exp (i π / (2 N))‖`
is bounded above by `(2 / N) c^(-1/N) (c ε^N)^(1/N - 1)`. -/
theorem norm_integral_exp_I_mul_pow_sub_le {N : ℕ} (hN : 2 ≤ N) {c ε : ℝ}
    (hc : 0 < c) (hε : 0 < ε) :
    ‖(∫ t in (0 : ℝ)..ε, exp (I * ((c * t ^ N : ℝ) : ℂ))) -
        (((N : ℝ)⁻¹ * c ^ (-(1 : ℝ) / N) * Real.Gamma ((1 : ℝ) / N) : ℝ) : ℂ) *
          exp (I * ((Real.pi / (2 * N) : ℝ) : ℂ))‖ ≤
      (2 / (N : ℝ)) * c ^ (-(1 : ℝ) / N) * (c * ε ^ N) ^ ((1 : ℝ) / N - 1) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hα₁ : (1 : ℝ) / N < 1 := (div_lt_one hNpos).mpr (by exact_mod_cast (by omega : 1 < N))
  have hbase := norm_integral_exp_I_mul_rpow_sub_le (one_div_pos.mpr hNpos) hα₁ (by positivity :
    0 < c * ε ^ N)
  rw [integral_exp_I_mul_pow_eq hN hc hε]
  let s : ℂ := (N : ℂ)⁻¹ * ((c ^ (-(1 : ℝ) / N) : ℝ) : ℂ)
  have hfactor :
      s * (∫ u in (0 : ℝ)..(c * ε ^ N), exp (I * (u : ℂ)) * ((u ^ ((1 : ℝ) / N - 1) : ℝ) : ℂ)) -
        (((N : ℝ)⁻¹ * c ^ (-(1 : ℝ) / N) * Real.Gamma ((1 : ℝ) / N) : ℝ) : ℂ) *
          exp (I * ((Real.pi / (2 * N) : ℝ) : ℂ)) =
      s * ((∫ u in (0 : ℝ)..(c * ε ^ N), exp (I * (u : ℂ)) * ((u ^ ((1 : ℝ) / N - 1) : ℝ) : ℂ)) -
        exp (I * ((Real.pi * ((1 : ℝ) / N) / 2 : ℝ) : ℂ)) * (Real.Gamma ((1 : ℝ) / N) : ℂ)) := by
    rw [show Real.pi * ((1 : ℝ) / N) / 2 = Real.pi / (2 * N) by ring]
    dsimp only [s]; push_cast; ring
  have hsnorm : ‖s‖ = (N : ℝ)⁻¹ * c ^ (-(1 : ℝ) / N) := by
    dsimp only [s]; rw [norm_mul, norm_inv, norm_natCast, norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg hc.le _)]
  rw [hfactor, norm_mul, hsnorm]
  exact (mul_le_mul_of_nonneg_left hbase (by positivity)).trans_eq (by ring)

/-- Conjugate quantitative one-sided asymptotic bound for the monomial-phase oscillatory integral
on `[0, ε]`: for `2 ≤ N`, `0 < c`, and `0 < ε`,
`‖∫ t in 0..ε, exp (-i c t^N) - N⁻¹ c^(-1/N) Γ(1/N) exp (-i π / (2 N))‖`
is bounded above by `(2 / N) c^(-1/N) (c ε^N)^(1/N - 1)`. -/
theorem norm_integral_exp_neg_I_mul_pow_sub_le {N : ℕ} (hN : 2 ≤ N) {c ε : ℝ}
    (hc : 0 < c) (hε : 0 < ε) :
    ‖(∫ t in (0 : ℝ)..ε, exp (-(I * ((c * t ^ N : ℝ) : ℂ)))) -
        (((N : ℝ)⁻¹ * c ^ (-(1 : ℝ) / N) * Real.Gamma ((1 : ℝ) / N) : ℝ) : ℂ) *
          exp (-(I * ((Real.pi / (2 * N) : ℝ) : ℂ)))‖ ≤
      (2 / (N : ℝ)) * c ^ (-(1 : ℝ) / N) * (c * ε ^ N) ^ ((1 : ℝ) / N - 1) := by
  have h := norm_integral_exp_I_mul_pow_sub_le hN hc hε
  have hconj := conj_integral_exp_I_mul hε.le (fun t ↦ c * t ^ N) (fun _ ↦ 1)
  simp only [ofReal_one, mul_one] at hconj
  rwa [← norm_conj, map_sub, map_mul, conj_ofReal, ← exp_conj, map_mul, conj_I, conj_ofReal,
    neg_mul, hconj] at h

private lemma integral_Icc_exp_I_mul_pow_split (N : ℕ) (c ε : ℝ) :
    (∫ t in (-ε)..ε, exp (I * ((c * t ^ N : ℝ) : ℂ))) =
      (∫ t in (0 : ℝ)..ε, exp (I * ((c * (-t) ^ N : ℝ) : ℂ))) +
        ∫ t in (0 : ℝ)..ε, exp (I * ((c * t ^ N : ℝ) : ℂ)) := by
  have hcont : Continuous (fun t : ℝ ↦ exp (I * ((c * t ^ N : ℝ) : ℂ))) := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := (0 : ℝ))
    (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)]
  congr 1; simpa using (intervalIntegral.integral_comp_neg
    (fun t : ℝ ↦ exp (I * ((c * t ^ N : ℝ) : ℂ))) (a := (0 : ℝ)) (b := ε)).symm

private lemma integral_Icc_exp_I_mul_pow_even {N : ℕ} (hNeven : Even N) (c ε : ℝ) :
    (∫ t in (-ε)..ε, exp (I * ((c * t ^ N : ℝ) : ℂ))) =
      2 * ∫ t in (0 : ℝ)..ε, exp (I * ((c * t ^ N : ℝ) : ℂ)) := by
  rw [integral_Icc_exp_I_mul_pow_split]; simp_rw [hNeven.neg_pow]; ring

private lemma two_mul_norm_sub_le {x y z : ℂ} {b : ℝ} (h : ‖x - z‖ ≤ b)
    (hy : 2 * x - y = 2 * (x - z)) : ‖2 * x - y‖ ≤ 2 * b := by
  rw [hy, norm_mul, norm_ofNat]; exact mul_le_mul_of_nonneg_left h two_pos.le

private lemma integral_exp_I_mul_neg_const_pow (N : ℕ) (a ε : ℝ) :
    (∫ t in (0 : ℝ)..ε, exp (I * ((-a * t ^ N : ℝ) : ℂ))) =
      ∫ t in (0 : ℝ)..ε, exp (-(I * ((a * t ^ N : ℝ) : ℂ))) :=
  intervalIntegral.integral_congr fun t _ ↦ by congr 1; push_cast; ring

/-- Symmetric-interval oscillatory bound for even degree `N ≥ 2` and positive coefficient `0 < c`:
`‖∫ t in (-ε)..ε, exp (i c t^N) - (2 / N) c^(-1/N) Γ(1/N) exp (i π / (2 N))‖`
is bounded above by `(4 / N) c^(-1/N) (c ε^N)^(1/N - 1)`. -/
theorem norm_integral_Icc_exp_I_mul_pow_even_pos_sub_le {N : ℕ} (hN : 2 ≤ N) (hNeven : Even N)
    {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) :
    ‖(∫ t in (-ε)..ε, exp (I * ((c * t ^ N : ℝ) : ℂ))) -
        ((2 / (N : ℝ) * c ^ (-(1 : ℝ) / N) * Real.Gamma ((1 : ℝ) / N) : ℝ) : ℂ) *
          exp (I * ((Real.pi / (2 * N) : ℝ) : ℂ))‖ ≤
      (4 / (N : ℝ)) * c ^ (-(1 : ℝ) / N) * (c * ε ^ N) ^ ((1 : ℝ) / N - 1) := by
  rw [integral_Icc_exp_I_mul_pow_even hNeven]
  exact (two_mul_norm_sub_le (norm_integral_exp_I_mul_pow_sub_le hN hc hε)
    (by push_cast; ring)).trans_eq (by ring)

/-- Symmetric-interval oscillatory bound for even degree `N ≥ 2` and negative coefficient `c < 0`:
`‖∫ t in (-ε)..ε, exp (i c t^N) - (2 / N) |c|^(-1/N) Γ(1/N) exp (-i π / (2 N))‖`
is bounded above by `(4 / N) |c|^(-1/N) (|c| ε^N)^(1/N - 1)`. -/
theorem norm_integral_Icc_exp_I_mul_pow_even_neg_sub_le {N : ℕ} (hN : 2 ≤ N) (hNeven : Even N)
    {c ε : ℝ} (hc : c < 0) (hε : 0 < ε) :
    ‖(∫ t in (-ε)..ε, exp (I * ((c * t ^ N : ℝ) : ℂ))) -
        ((2 / (N : ℝ) * |c| ^ (-(1 : ℝ) / N) * Real.Gamma ((1 : ℝ) / N) : ℝ) : ℂ) *
          exp (-(I * ((Real.pi / (2 * N) : ℝ) : ℂ)))‖ ≤
      (4 / (N : ℝ)) * |c| ^ (-(1 : ℝ) / N) * (|c| * ε ^ N) ^ ((1 : ℝ) / N - 1) := by
  have hc_eq : c = -|c| := by rw [abs_of_neg hc, neg_neg]
  rw [integral_Icc_exp_I_mul_pow_even hNeven]
  conv_lhs => arg 1; arg 1; arg 2; rw [hc_eq, integral_exp_I_mul_neg_const_pow]
  exact (two_mul_norm_sub_le (norm_integral_exp_neg_I_mul_pow_sub_le hN (abs_pos.mpr hc.ne) hε)
    (by push_cast; ring)).trans_eq (by ring)

/-- Symmetric-interval oscillatory bound for odd degree `N ≥ 2` and any nonzero `c ≠ 0`:
`‖∫ t in (-ε)..ε, exp (i c t^N) - (2 / N) |c|^(-1/N) cos (π / (2 N)) Γ(1/N)‖`
is bounded above by `(4 / N) |c|^(-1/N) (|c| ε^N)^(1/N - 1)`. -/
theorem norm_integral_Icc_exp_I_mul_pow_odd_sub_le {N : ℕ} (hN : 2 ≤ N) (hNodd : Odd N)
    {c ε : ℝ} (hc : c ≠ 0) (hε : 0 < ε) :
    ‖(∫ t in (-ε)..ε, exp (I * ((c * t ^ N : ℝ) : ℂ))) -
        ((2 / (N : ℝ) * |c| ^ (-(1 : ℝ) / N) * Real.cos (Real.pi / (2 * N)) *
          Real.Gamma ((1 : ℝ) / N) : ℝ) : ℂ)‖ ≤
      (4 / (N : ℝ)) * |c| ^ (-(1 : ℝ) / N) * (|c| * ε ^ N) ^ ((1 : ℝ) / N - 1) := by
  let θ : ℝ := Real.pi / (2 * N)
  have hcos : exp (I * (θ : ℂ)) + exp (-(I * (θ : ℂ))) = 2 * ((Real.cos θ : ℝ) : ℂ) := by
    rw [show I * (θ : ℂ) = (θ : ℂ) * I by ring,
      show -((θ : ℂ) * I) = ((-θ : ℝ) : ℂ) * I by push_cast; ring, exp_mul_I, exp_mul_I,
      ← ofReal_cos, ← ofReal_sin, ← ofReal_cos, ← ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  let Ip : ℂ := ∫ t in (0 : ℝ)..ε, exp (I * ((|c| * t ^ N : ℝ) : ℂ))
  let Im : ℂ := ∫ t in (0 : ℝ)..ε, exp (-(I * ((|c| * t ^ N : ℝ) : ℂ)))
  have hpair : (∫ t in (-ε)..ε, exp (I * ((c * t ^ N : ℝ) : ℂ))) = Ip + Im := by
    rcases lt_or_gt_of_ne hc with hcneg | hcpos
    · rw [show c = -|c| by rw [abs_of_neg hcneg, neg_neg], integral_Icc_exp_I_mul_pow_split]
      simp_rw [hNodd.neg_pow, mul_neg, ← neg_mul, neg_neg, integral_exp_I_mul_neg_const_pow]; rfl
    · rw [show c = |c| from (abs_of_pos hcpos).symm, integral_Icc_exp_I_mul_pow_split]
      simp_rw [hNodd.neg_pow, mul_neg, ← neg_mul, integral_exp_I_mul_neg_const_pow, add_comm]; rfl
  let A : ℂ := (((N : ℝ)⁻¹ * |c| ^ (-(1 : ℝ) / N) * Real.Gamma ((1 : ℝ) / N) : ℝ) : ℂ)
  have hmain :
      ((2 / (N : ℝ) * |c| ^ (-(1 : ℝ) / N) * Real.cos θ * Real.Gamma ((1 : ℝ) / N) : ℝ) : ℂ) =
      A * exp (I * (θ : ℂ)) + A * exp (-(I * (θ : ℂ))) := by
    rw [← mul_add, hcos]; dsimp only [A]; push_cast; ring
  rw [hpair, show Real.pi / (2 * N) = θ from rfl, hmain,
    show (Ip + Im) - (A * exp (I * (θ : ℂ)) + A * exp (-(I * (θ : ℂ)))) =
      (Ip - A * exp (I * (θ : ℂ))) + (Im - A * exp (-(I * (θ : ℂ)))) by ring]
  exact (norm_add_le _ _).trans ((add_le_add
    (norm_integral_exp_I_mul_pow_sub_le hN (abs_pos.mpr hc) hε)
    (norm_integral_exp_neg_I_mul_pow_sub_le hN (abs_pos.mpr hc) hε)).trans_eq (by ring))

/-! ### Fresnel Specialization (`α = 1 / 2`, `N = 2`) -/

/-- Oscillatory Gamma witness at `α = 1 / 2` (`Γ(1 / 2) = √π`): for every `0 < R`,
`‖∫ u in 0..R, exp (i u) u^(-1/2) - exp (i π / 4) √π‖ ≤ 2 * R^(-1/2)`. -/
theorem norm_integral_exp_I_mul_rpow_half_sub_le {R : ℝ} (hR : 0 < R) :
    ‖(∫ u in (0 : ℝ)..R, exp (I * (u : ℂ)) * ((u ^ (-(1 : ℝ) / 2) : ℝ) : ℂ)) -
        exp (I * ((Real.pi / 4 : ℝ) : ℂ)) * (Real.sqrt Real.pi : ℂ)‖ ≤
      2 * R ^ (-(1 : ℝ) / 2) := by
  have h := norm_integral_exp_I_mul_rpow_sub_le (α := 1 / 2) (by norm_num) (by norm_num) hR
  rwa [show (1 : ℝ) / 2 - 1 = -(1 : ℝ) / 2 by norm_num,
    show Real.pi * (1 / 2) / 2 = Real.pi / 4 by ring, Real.Gamma_one_half_eq] at h

private lemma rpow_sq_neg_half {ε : ℝ} (hε : 0 < ε) : (ε ^ 2) ^ ((1 : ℝ) / 2 - 1) = ε⁻¹ := by
  rw [← Real.rpow_natCast ε 2, ← Real.rpow_mul hε.le,
    show ((2 : ℕ) : ℝ) * ((1 : ℝ) / 2 - 1) = -1 by norm_num, Real.rpow_neg_one]

/-- One-sided Fresnel specialization (`N = 2`, `c = 1`, `α = 1 / 2`, `Γ(1 / 2) = √π`):
for every `0 < ε`, `‖∫ t in 0..ε, exp (i t^2) - (√π / 2) exp (i π / 4)‖ ≤ ε⁻¹`. -/
theorem norm_integral_exp_I_mul_sq_sub_le {ε : ℝ} (hε : 0 < ε) :
    ‖(∫ t in (0 : ℝ)..ε, exp (I * ((t ^ 2 : ℝ) : ℂ))) -
        ((Real.sqrt Real.pi / 2 : ℝ) : ℂ) * exp (I * ((Real.pi / 4 : ℝ) : ℂ))‖ ≤ ε⁻¹ := by
  have h := norm_integral_exp_I_mul_pow_sub_le (N := 2) le_rfl (c := 1) zero_lt_one hε
  simp_rw [one_mul, Nat.cast_ofNat, Real.one_rpow, mul_one, rpow_sq_neg_half hε] at h
  rwa [show Real.pi / (2 * 2) = Real.pi / 4 by norm_num,
    show (2 : ℝ)⁻¹ * Real.Gamma (1 / 2) = Real.sqrt Real.pi / 2 by
      norm_num [Real.Gamma_one_half_eq]; ring,
    show (2 : ℝ) / 2 * ε⁻¹ = ε⁻¹ by norm_num] at h

/-- Symmetric Fresnel specialization (`N = 2`, `c = 1`, `α = 1 / 2`, `Γ(1 / 2) = √π`):
for every `0 < ε`, `‖∫ t in (-ε)..ε, exp (i t^2) - √π exp (i π / 4)‖ ≤ 2 * ε⁻¹`. -/
theorem norm_integral_Icc_exp_I_mul_sq_sub_le {ε : ℝ} (hε : 0 < ε) :
    ‖(∫ t in (-ε)..ε, exp (I * ((t ^ 2 : ℝ) : ℂ))) -
        ((Real.sqrt Real.pi : ℝ) : ℂ) * exp (I * ((Real.pi / 4 : ℝ) : ℂ))‖ ≤ 2 * ε⁻¹ := by
  have h := norm_integral_Icc_exp_I_mul_pow_even_pos_sub_le (N := 2) le_rfl even_two
    (c := 1) zero_lt_one hε
  simp_rw [one_mul, Nat.cast_ofNat, Real.one_rpow, mul_one, rpow_sq_neg_half hε] at h
  rwa [show Real.pi / (2 * 2) = Real.pi / 4 by norm_num,
    show 2 / 2 * Real.Gamma (1 / 2) = Real.sqrt Real.pi by norm_num [Real.Gamma_one_half_eq],
    show (4 : ℝ) / 2 * ε⁻¹ = 2 * ε⁻¹ by ring] at h
end Complex
