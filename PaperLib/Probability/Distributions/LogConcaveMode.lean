module

public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Moments.Variance
public import TauCeti.Analysis.Convex.LogConcave

import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
import TauCeti.MeasureTheory.Integral.Exp.Decay
import TauCeti.MeasureTheory.Integral.PrekopaLeindler.Basic
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Density
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Mode–Variance and Tail Bounds for Univariate Log-Concave Densities

This module establishes sharp pointwise exponential tail envelopes and two-sided mode–variance
inequalities for univariate log-concave probability densities under standard Lean axioms:

1. **Devroye's exponential mode envelope**: any log-concave probability density `f` with mode `m`
   satisfies `f x ≤ min (f m) (f m * Real.exp (1 - f m * |x - m|))`, and the corresponding envelope
   with rate `L > 0` is Lebesgue integrable (`ProbabilityTheory.le_min_exp_mode_of_logConcave`,
   `ProbabilityTheory.le_min_exp_of_le_mode_of_logConcave`,
   `ProbabilityTheory.integrable_min_exp_abs_sub`).
2. **Variance lower bounds**: `1 / √12 ≤ f m * √Var` and `1 / (2 * e) ≤ f m * √Var`
   (`ProbabilityTheory.inv_sqrt_twelve_le_mul_sqrt_variance_of_logConcave`,
   `ProbabilityTheory.inv_two_exp_one_le_mul_sqrt_variance_of_logConcave`).
3. **Ibragimov and Fradelizi variance upper bounds**: `f m * √Var ≤ 1` for every log-concave
   density and every point `m`, sharpened to `f m * √Var ≤ 1 / √2` under symmetry around `m`
   (`ProbabilityTheory.mul_sqrt_variance_le_one_of_logConcave`,
   `ProbabilityTheory.mul_sqrt_variance_le_inv_sqrt_two_of_logConcave_symmetric`).
4. **Sharpness witnesses**: the unit-rate exponential distribution achieves `f(0) * √Var = 1`
   (`ProbabilityTheory.exponentialPDFReal_one_mode_mul_sqrt_variance`), strictly exceeding `1 / √2`
   (`ProbabilityTheory.exists_logConcave_mode_mul_sqrt_variance_gt_inv_sqrt_two`).
-/

public section

noncomputable section

namespace ProbabilityTheory

open MeasureTheory
open scoped ENNReal

/-! ### Basic measurability, reflection, and integral shift properties -/

private theorem measurable_of_logConcave {f : ℝ → ℝ} (hf_nn : ∀ x, 0 ≤ f x)
    (hf_lc : TauCeti.LogConcave (fun x ↦ ENNReal.ofReal (f x))) : Measurable f := by
  refine measurable_of_Ici fun r ↦ ?_
  by_cases hr : r ≤ 0
  · convert MeasurableSet.univ using 1; ext x; simp [hr.trans (hf_nn x)]
  · push Not at hr
    have heq : f ⁻¹' Set.Ici r = {x : ℝ | ENNReal.ofReal r ≤ ENNReal.ofReal (f x)} := by
      ext x; simp [ENNReal.ofReal_le_ofReal_iff (hf_nn x)]
    rw [heq]
    exact (hf_lc.convex_ge (ENNReal.ofReal r)).ordConnected.measurableSet

private theorem isProbabilityMeasure_withDensity_ofReal {f : ℝ → ℝ} (hf_nn : ∀ x, 0 ≤ f x)
    (hf_int : Integrable f volume) (hf_one : ∫ x, f x = 1) :
    IsProbabilityMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) where
  measure_univ := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hf_int (ae_of_all _ hf_nn), hf_one, ENNReal.ofReal_one]

private theorem mode_pos_of_integral_eq_one {f : ℝ → ℝ} {m : ℝ} (hf_nn : ∀ x, 0 ≤ f x)
    (hf_one : ∫ x, f x = 1) (hf_mode : ∀ x, f x ≤ f m) : 0 < f m := by
  by_contra! hle
  have hzero : f = 0 := funext fun x ↦ le_antisymm ((hf_mode x).trans hle) (hf_nn x)
  simp [hzero] at hf_one

private theorem logConcave_comp_neg {f : ℝ → ℝ}
    (hf_lc : TauCeti.LogConcave (fun x ↦ ENNReal.ofReal (f x))) :
    TauCeti.LogConcave (fun x ↦ ENNReal.ofReal (f (-x))) :=
  hf_lc.comp_affineMap (-LinearMap.id).toAffineMap

private theorem logConcave_comp_add {f : ℝ → ℝ}
    (hf_lc : TauCeti.LogConcave (fun x ↦ ENNReal.ofReal (f x))) (m : ℝ) :
    TauCeti.LogConcave (fun t : ℝ ↦ ENNReal.ofReal (f (m + t))) := by
  rw [TauCeti.logConcave_def]
  intro t₁ t₂ a b ha hb hab
  have hcomb : m + (a • t₁ + b • t₂) = a • (m + t₁) + b • (m + t₂) := by
    simp only [smul_eq_mul]
    calc m + (a * t₁ + b * t₂) = (a + b) * m + (a * t₁ + b * t₂) := by rw [hab, one_mul]
      _ = a * (m + t₁) + b * (m + t₂) := by ring
  simpa only [hcomb] using hf_lc.rpow_mul_rpow_le (x := m + t₁) (y := m + t₂) ha hb hab

private theorem lintegral_Ioi_add_left_eq (φ : ℝ → ℝ≥0∞) (t : ℝ) :
    ∫⁻ s in Set.Ioi (0 : ℝ), φ (t + s) = ∫⁻ u in Set.Ioi t, φ u := by
  have hcomp : ∫⁻ s in Set.Ioi (0 : ℝ), φ (t + s) = ∫⁻ s, (Set.Ioi t).indicator φ (t + s) := by
    rw [← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr fun s ↦ ?_
    by_cases hs : s ∈ Set.Ioi (0 : ℝ)
    · have hs0 : 0 < s := hs
      rw [Set.indicator_of_mem hs, Set.indicator_of_mem (Set.mem_Ioi.mpr (by linarith))]
    · have hs0 : s ≤ 0 := not_lt.mp hs
      rw [Set.indicator_of_notMem hs,
        Set.indicator_of_notMem (fun h ↦ by linarith [Set.mem_Ioi.mp h])]
  rw [hcomp, lintegral_add_left_eq_self ((Set.Ioi t).indicator φ) t,
    lintegral_indicator measurableSet_Ioi]

private theorem integral_Ioi_neg_eq_Iio (g : ℝ → ℝ) (m : ℝ) :
    ∫ y in Set.Ioi (-m), g (-y) = ∫ x in Set.Iio m, g x := by
  have hcomp : ∫ y in Set.Ioi (-m), g (-y) = ∫ y, (Set.Iio m).indicator g (-y) := by
    rw [← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    by_cases hy : y ∈ Set.Ioi (-m)
    · have hy' : -m < y := hy
      dsimp only
      rw [Set.indicator_of_mem hy, Set.indicator_of_mem (Set.mem_Iio.mpr (by linarith))]
    · have hy' : y ≤ -m := not_lt.mp hy
      dsimp only
      rw [Set.indicator_of_notMem hy,
        Set.indicator_of_notMem (fun h ↦ by linarith [Set.mem_Iio.mp h])]
  rw [hcomp, integral_neg_eq_self, integral_indicator measurableSet_Iio]

private theorem integrableOn_Iio_of_Ioi_neg {g : ℝ → ℝ} {m : ℝ}
    (hg : IntegrableOn (fun y ↦ g (-y)) (Set.Ioi (-m)) volume) :
    IntegrableOn g (Set.Iio m) volume := by
  have hcomp := (hg.integrable_indicator measurableSet_Ioi).comp_neg
  have heq : (fun y : ℝ ↦ (Set.Ioi (-m)).indicator (fun y ↦ g (-y)) (-y)) =
      (Set.Iio m).indicator g := by
    ext x; by_cases hx : x ∈ Set.Iio m
    · have hx' : x < m := hx
      rw [Set.indicator_of_mem hx, Set.indicator_of_mem (Set.mem_Ioi.mpr (by linarith)), neg_neg]
    · have hx' : m ≤ x := not_lt.mp hx
      rw [Set.indicator_of_notMem hx,
        Set.indicator_of_notMem (fun h ↦ by linarith [Set.mem_Ioi.mp h])]
  rwa [heq, integrable_indicator_iff measurableSet_Iio] at hcomp

private theorem integral_Iio_add_Ioi_eq_one {f : ℝ → ℝ} (hf_int : Integrable f volume)
    (hf_one : ∫ x, f x = 1) (m : ℝ) :
    (∫ x in Set.Iio m, f x) + (∫ x in Set.Ioi m, f x) = 1 := by
  rw [setIntegral_congr_set Ioi_ae_eq_Ici, ← setIntegral_union (Set.Iio_disjoint_Ici le_rfl)
    measurableSet_Ici hf_int.integrableOn hf_int.integrableOn, Set.Iio_union_Ici]
  simpa using hf_one

/-! ### Devroye's exponential mode envelope -/

private theorem le_exp_mode_of_logConcave_of_lt {f : ℝ → ℝ} {m x : ℝ}
    (hf_nn : ∀ y, 0 ≤ f y) (hf_int : Integrable f volume) (hf_one : ∫ y, f y = 1)
    (hf_lc : TauCeti.LogConcave (fun y ↦ ENNReal.ofReal (f y)))
    (hf_mode : ∀ y, f y ≤ f m) (hmx : m < x) :
    f x ≤ f m * Real.exp (1 - f m * (x - m)) := by
  set M := f m
  have hM : 0 < M := mode_pos_of_integral_eq_one hf_nn hf_one hf_mode
  rcases (hf_nn x).eq_or_lt with hx0 | hxpos
  · rw [← hx0]; positivity
  by_cases hMu : M * (x - m) ≤ 1
  · calc f x ≤ M := hf_mode x
      _ = M * 1 := (mul_one M).symm
      _ ≤ M * Real.exp (1 - M * (x - m)) :=
          mul_le_mul_of_nonneg_left (Real.one_le_exp (sub_nonneg.mpr hMu)) hM.le
  push Not at hMu
  have hu : 0 < x - m := sub_pos.mpr hmx
  rcases (hf_mode x).lt_or_eq with hxlt | hxeq
  · set u := x - m
    set z := -Real.log (f x / M)
    have hfxM_pos : 0 < f x / M := div_pos hxpos hM
    have hz_pos : 0 < z := neg_pos.mpr (Real.log_neg hfxM_pos ((div_lt_one hM).mpr hxlt))
    have hlower : ∀ t ∈ Set.Icc (0 : ℝ) u, M * Real.exp (-(z / u) * t) ≤ f (m + t) := fun t ht ↦ by
      have hb0 : 0 ≤ t / u := div_nonneg ht.1 hu.le
      have ha0 : 0 ≤ 1 - t / u := sub_nonneg.mpr ((div_le_one hu).mpr ht.2)
      have hcomb : (1 - t / u) • m + (t / u) • x = m + t := by
        simp only [smul_eq_mul]; field_simp [hu.ne']; ring
      have hlc := hf_lc.rpow_mul_rpow_le (x := m) (y := x) ha0 hb0 (sub_add_cancel 1 (t / u))
      rw [hcomb, ENNReal.ofReal_rpow_of_nonneg hM.le ha0,
        ENNReal.ofReal_rpow_of_nonneg hxpos.le hb0,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg hM.le _),
        ENNReal.ofReal_le_ofReal_iff (hf_nn (m + t))] at hlc
      have hpow : M ^ (1 - t / u) * f x ^ (t / u) = M * Real.exp (-(z / u) * t) := by
        rw [Real.rpow_def_of_pos hM, Real.rpow_def_of_pos hxpos, ← Real.exp_add]
        have harg : Real.log M * (1 - t / u) + Real.log (f x) * (t / u) =
            Real.log M + -(z / u) * t := by
          simp only [z, Real.log_div hxpos.ne' hM.ne']; ring
        rw [harg, Real.exp_add, Real.exp_log hM]
      rwa [← hpow]
    have hcont_exp : Continuous (fun t : ℝ ↦ M * Real.exp (-(z / u) * t)) :=
      continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
    have hint_lower :
        ∫ t in (0 : ℝ)..u, M * Real.exp (-(z / u) * t) = M * u * (1 - Real.exp (-z)) / z := by
      let F : ℝ → ℝ := fun t ↦ -(M * u / z) * Real.exp (-(z / u) * t)
      have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) u,
          HasDerivAt F (M * Real.exp (-(z / u) * t)) t := fun t _ ↦ by
        have h1 : HasDerivAt (fun s : ℝ ↦ -(z / u) * s) (-(z / u)) t := by
          simpa using (hasDerivAt_id t).const_mul (-(z / u))
        refine ((h1.exp).const_mul (-(M * u / z))).congr_deriv ?_
        field_simp [hz_pos.ne', hu.ne']
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont_exp.intervalIntegrable 0 u)]
      have hzu : -(z / u) * u = -z := by field_simp [hu.ne']
      simp only [F, hzu, mul_zero, Real.exp_zero, mul_one]; field_simp [hz_pos.ne']; ring
    have hint_upper : ∫ t in (0 : ℝ)..u, f (m + t) ≤ 1 := by
      have hshift : ∫ t in (0 : ℝ)..u, f (m + t) = ∫ y in m..x, f y := by
        rw [intervalIntegral.integral_comp_add_left f m]; simp [u]
      rw [hshift, intervalIntegral.integral_of_le hmx.le]
      exact (setIntegral_le_integral hf_int (ae_of_all _ hf_nn)).trans_eq hf_one
    have hint_le : M * u * (1 - Real.exp (-z)) / z ≤ 1 := by
      rw [← hint_lower]
      exact (intervalIntegral.integral_mono_on hu.le (hcont_exp.intervalIntegrable 0 u)
        (hf_int.comp_add_left m).intervalIntegrable hlower).trans hint_upper
    have h1ez : 0 < 1 - Real.exp (-z) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hz_pos))
    have hMu_le : M * u ≤ z / (1 - Real.exp (-z)) :=
      (le_div_iff₀ h1ez).mpr (by simpa [mul_one] using (div_le_iff₀ hz_pos).mp hint_le)
    have hz_magic : z / (1 - Real.exp (-z)) ≤ z + 1 := by
      rw [div_le_iff₀ h1ez]
      have hexp : (z + 1) * Real.exp (-z) ≤ 1 := by
        calc (z + 1) * Real.exp (-z) ≤ Real.exp z * Real.exp (-z) :=
              mul_le_mul_of_nonneg_right (Real.add_one_le_exp z) (Real.exp_pos (-z)).le
          _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      linarith
    have hlog : Real.log (f x / M) ≤ 1 - M * u := by
      have : M * u ≤ -Real.log (f x / M) + 1 := hMu_le.trans hz_magic
      linarith
    have hdiv : f x / M ≤ Real.exp (1 - M * u) :=
      (Real.exp_log hfxM_pos).symm.trans_le (Real.exp_le_exp.mpr hlog)
    exact ((div_le_iff₀ hM).mp hdiv).trans_eq (mul_comm _ _)
  · exfalso
    have hge : ∀ y ∈ Set.Ioc m x, M ≤ f y := fun y hy ↦ by
      have hb0 : 0 ≤ (y - m) / (x - m) := div_nonneg (sub_nonneg.mpr hy.1.le) hu.le
      have ha0 : 0 ≤ 1 - (y - m) / (x - m) :=
        sub_nonneg.mpr ((div_le_one hu).mpr (sub_le_sub_right hy.2 m))
      have hcomb : (1 - (y - m) / (x - m)) • m + ((y - m) / (x - m)) • x = y := by
        simp only [smul_eq_mul]; field_simp [hu.ne']; ring
      have hseg := hf_lc.ge_on_segment' (x := m) (y := x) ha0 hb0 (sub_add_cancel 1 _)
      rwa [hcomb, hxeq, min_self, ENNReal.ofReal_le_ofReal_iff (hf_nn y)] at hseg
    have hint_ge : M * (x - m) ≤ 1 := by
      calc M * (x - m) = ∫ _ in Set.Ioc m x, M := by
            rw [setIntegral_const, Real.volume_real_Ioc_of_le hmx.le, smul_eq_mul, mul_comm]
        _ ≤ ∫ y in Set.Ioc m x, f y :=
            setIntegral_mono_on continuous_const.integrableOn_Ioc hf_int.integrableOn
              measurableSet_Ioc hge
        _ ≤ ∫ y, f y := setIntegral_le_integral hf_int (ae_of_all _ hf_nn)
        _ = 1 := hf_one
    linarith

/-- **Devroye's exponential envelope at a mode**: a univariate log-concave probability density
`f` with mode `m` satisfies `f x ≤ min (f m) (f m * Real.exp (1 - f m * |x - m|))` everywhere. -/
theorem le_min_exp_mode_of_logConcave {f : ℝ → ℝ} {m : ℝ} (hf_nn : ∀ x, 0 ≤ f x)
    (hf_int : Integrable f volume) (hf_one : ∫ x, f x = 1)
    (hf_lc : TauCeti.LogConcave (fun x ↦ ENNReal.ofReal (f x)))
    (hf_mode : ∀ x, f x ≤ f m) (x : ℝ) :
    f x ≤ min (f m) (f m * Real.exp (1 - f m * |x - m|)) := by
  refine le_min (hf_mode x) ?_
  rcases lt_trichotomy m x with hmx | rfl | hxm
  · rw [abs_of_pos (sub_pos.mpr hmx)]
    exact le_exp_mode_of_logConcave_of_lt hf_nn hf_int hf_one hf_lc hf_mode hmx
  · simp only [sub_self, abs_zero, mul_zero, sub_zero]
    calc f m = f m * 1 := (mul_one _).symm
      _ ≤ f m * Real.exp 1 := mul_le_mul_of_nonneg_left (Real.one_le_exp zero_le_one) (hf_nn m)
  · have hneg := le_exp_mode_of_logConcave_of_lt (f := fun y ↦ f (-y)) (m := -m) (x := -x)
      (fun y ↦ hf_nn (-y)) hf_int.comp_neg (by simpa [integral_neg_eq_self] using hf_one)
      (logConcave_comp_neg hf_lc) (fun y ↦ by simpa using hf_mode (-y)) (neg_lt_neg hxm)
    rw [abs_of_neg (sub_neg.mpr hxm), neg_sub]
    simpa [sub_eq_add_neg, add_comm (-x) m] using hneg

/-- **Devroye's exponential envelope from a mode lower bound**: if `L ≤ f m`, then every
univariate log-concave probability density `f` with mode `m` satisfies
`f x ≤ min (f m) (f m * Real.exp (1 - L * |x - m|))`. -/
theorem le_min_exp_of_le_mode_of_logConcave {f : ℝ → ℝ} {m L : ℝ} (hf_nn : ∀ x, 0 ≤ f x)
    (hf_int : Integrable f volume) (hf_one : ∫ x, f x = 1)
    (hf_lc : TauCeti.LogConcave (fun x ↦ ENNReal.ofReal (f x)))
    (hf_mode : ∀ x, f x ≤ f m) (hL : L ≤ f m) (x : ℝ) :
    f x ≤ min (f m) (f m * Real.exp (1 - L * |x - m|)) := by
  refine (le_min_exp_mode_of_logConcave hf_nn hf_int hf_one hf_lc hf_mode x).trans
    (min_le_min le_rfl (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (hf_nn m)))
  exact sub_le_sub_left (mul_le_mul_of_nonneg_right hL (abs_nonneg _)) 1

/-- The shifted bilateral exponential envelope `x ↦ min M (M * Real.exp (1 - L * |x - m|))`
is Lebesgue integrable on `ℝ` whenever `0 ≤ M` and `0 < L`. -/
theorem integrable_min_exp_abs_sub {M L : ℝ} (hM : 0 ≤ M) (hL : 0 < L) (m : ℝ) :
    Integrable (fun x : ℝ ↦ min M (M * Real.exp (1 - L * |x - m|))) volume := by
  have hexp_int : Integrable (fun x : ℝ ↦ (M * Real.exp 1) * Real.exp (-(L * |x - m|))) volume :=
    ((TauCeti.integrable_exp_neg_mul_abs hL).comp_sub_right m).const_mul (M * Real.exp 1)
  refine hexp_int.mono' (by fun_prop) (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (le_min hM (mul_nonneg hM (Real.exp_pos _).le))]
  calc min M (M * Real.exp (1 - L * |x - m|))
      ≤ M * Real.exp (1 - L * |x - m|) := min_le_right _ _
    _ = (M * Real.exp 1) * Real.exp (-(L * |x - m|)) := by
        rw [show 1 - L * |x - m| = 1 + -(L * |x - m|) from sub_eq_add_neg _ _,
          Real.exp_add, mul_assoc]

/-! ### Variance lower bounds -/

private theorem integrable_sub_mul_of_sq {f : ℝ → ℝ} {m : ℝ}
    (hf_nn : ∀ x, 0 ≤ f x) (hf_int : Integrable f volume) (hf_meas : Measurable f)
    (hsq : Integrable (fun x : ℝ ↦ (x - m) ^ 2 * f x) volume) :
    Integrable (fun x : ℝ ↦ (x - m) * f x) volume := by
  refine (hf_int.add hsq).mono' ((measurable_id.sub_const m).mul hf_meas).aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf_nn x)]
  have h1 : |x - m| ≤ 1 + (x - m) ^ 2 := by nlinarith [sq_abs (x - m), sq_nonneg (|x - m| - 1)]
  calc |x - m| * f x ≤ (1 + (x - m) ^ 2) * f x := mul_le_mul_of_nonneg_right h1 (hf_nn x)
    _ = (f + fun x ↦ (x - m) ^ 2 * f x) x := by simp; ring

private theorem memLp_id_two_of_integrable_sub_sq {f : ℝ → ℝ} {m : ℝ}
    (hf_nn : ∀ x, 0 ≤ f x) (hf_int : Integrable f volume) (hf_meas : Measurable f)
    (hsq : Integrable (fun x : ℝ ↦ (x - m) ^ 2 * f x) volume) :
    MemLp id 2 (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) := by
  have hlin := integrable_sub_mul_of_sq hf_nn hf_int hf_meas hsq
  have hsq_id : Integrable (fun x : ℝ ↦ x ^ 2 * f x) volume := by
    have heq : (fun x : ℝ ↦ x ^ 2 * f x) =
        fun x ↦ (x - m) ^ 2 * f x + (2 * m) * ((x - m) * f x) + m ^ 2 * f x := by ext x; ring
    rw [heq]; exact (hsq.add (hlin.const_mul (2 * m))).add (hf_int.const_mul (m ^ 2))
  refine (memLp_two_iff_integrable_sq aemeasurable_id.aestronglyMeasurable).mpr ?_
  rw [TauCeti.MeasureTheory.integrable_withDensity_ofReal_iff hf_meas.aemeasurable
    (ae_of_all _ hf_nn)]
  simpa [smul_eq_mul, mul_comm] using hsq_id

private theorem integrable_sub_sq_mul_of_logConcave {f : ℝ → ℝ} {m : ℝ}
    (hf_nn : ∀ x, 0 ≤ f x) (hf_int : Integrable f volume) (hf_one : ∫ x, f x = 1)
    (hf_lc : TauCeti.LogConcave (fun x ↦ ENNReal.ofReal (f x)))
    (hf_mode : ∀ x, f x ≤ f m) :
    Integrable (fun x : ℝ ↦ (x - m) ^ 2 * f x) volume := by
  have hM : 0 < f m := mode_pos_of_integral_eq_one hf_nn hf_one hf_mode
  have hM4 : 0 < f m / 4 := by positivity
  have hM2 : 0 < f m / 2 := by positivity
  let C : ℝ := f m * Real.exp 1 / (f m / 4) ^ 2
  have hdom : Integrable (fun x : ℝ ↦ C * Real.exp (-((f m / 2) * |x - m|))) volume :=
    ((TauCeti.integrable_exp_neg_mul_abs hM2).comp_sub_right m).const_mul C
  refine hdom.mono' ((measurable_id.sub_const m |>.pow_const 2).mul
    (measurable_of_logConcave hf_nn hf_lc)).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hf_nn x))]
  have hpoly : (f m / 4) * |x - m| ≤ Real.exp ((f m / 4) * |x - m|) :=
    le_trans (by linarith) (Real.add_one_le_exp ((f m / 4) * |x - m|))
  have hsq : (f m / 4) ^ 2 * (x - m) ^ 2 ≤ Real.exp ((f m / 2) * |x - m|) := by
    have h1 := pow_le_pow_left₀ (mul_nonneg hM4.le (abs_nonneg _)) hpoly 2
    rw [mul_pow, sq_abs, ← Real.exp_natCast_mul] at h1
    refine h1.trans_eq ?_; congr 1; simp only [Nat.cast_ofNat]; ring
  have hf_le := (le_min_exp_mode_of_logConcave hf_nn hf_int hf_one hf_lc hf_mode x).trans
    (min_le_right _ _)
  calc (x - m) ^ 2 * f x
      ≤ (x - m) ^ 2 * (f m * Real.exp (1 - f m * |x - m|)) :=
        mul_le_mul_of_nonneg_left hf_le (sq_nonneg _)
    _ = ((f m / 4) ^ 2 * (x - m) ^ 2) *
          ((f m * Real.exp 1 / (f m / 4) ^ 2) * Real.exp (-(f m * |x - m|))) := by
        rw [show 1 - f m * |x - m| = 1 + -(f m * |x - m|) from sub_eq_add_neg _ _, Real.exp_add]
        field_simp [hM4.ne']
    _ ≤ Real.exp ((f m / 2) * |x - m|) * (C * Real.exp (-(f m * |x - m|))) :=
        mul_le_mul_of_nonneg_right hsq (by positivity)
    _ = C * Real.exp (-((f m / 2) * |x - m|)) := by
        rw [mul_left_comm, ← Real.exp_add]; congr 2; ring

/-- **Mode–variance lower bound**: every univariate log-concave probability density `f` with mode
`m` satisfies `1 / √12 ≤ f m * √(Var[id; volume.withDensity (ENNReal.ofReal ∘ f)])`. -/
theorem inv_sqrt_twelve_le_mul_sqrt_variance_of_logConcave {f : ℝ → ℝ} {m : ℝ}
    (hf_nn : ∀ x, 0 ≤ f x) (hf_int : Integrable f volume) (hf_one : ∫ x, f x = 1)
    (hf_lc : TauCeti.LogConcave (fun x ↦ ENNReal.ofReal (f x)))
    (hf_mode : ∀ x, f x ≤ f m) :
    1 / Real.sqrt 12 ≤
      f m * Real.sqrt (variance id (volume.withDensity fun x ↦ ENNReal.ofReal (f x))) := by
  let μ : Measure ℝ := volume.withDensity fun x ↦ ENNReal.ofReal (f x)
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_withDensity_ofReal hf_nn hf_int hf_one
  have hf_meas : Measurable f := measurable_of_logConcave hf_nn hf_lc
  have hM : 0 < f m := mode_pos_of_integral_eq_one hf_nn hf_one hf_mode
  have hsub_sq := integrable_sub_sq_mul_of_logConcave hf_nn hf_int hf_one hf_lc hf_mode
  have _ : MemLp id 2 μ := memLp_id_two_of_integrable_sub_sq hf_nn hf_int hf_meas hsub_sq
  set c : ℝ := μ[id]
  have hshift_int : Integrable (fun x : ℝ ↦ (x - c) ^ 2 * f x) volume := by
    have hlin := integrable_sub_mul_of_sq hf_nn hf_int hf_meas hsub_sq
    have heq : (fun x : ℝ ↦ (x - c) ^ 2 * f x) =
        fun x ↦ (x - m) ^ 2 * f x + (2 * (m - c)) * ((x - m) * f x) + (m - c) ^ 2 * f x := by
      ext x; ring
    rw [heq]; exact (hsub_sq.add (hlin.const_mul (2 * (m - c)))).add (hf_int.const_mul ((m -
      c) ^ 2))
  have hvar_eq : variance id μ = ∫ x : ℝ, (x - c) ^ 2 * f x := by
    rw [variance_eq_integral aemeasurable_id,
      TauCeti.MeasureTheory.integral_withDensity_ofReal hf_meas.aemeasurable (ae_of_all _ hf_nn)]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by simp only [id_eq, smul_eq_mul, c]; ring)
  set r : ℝ := 1 / (2 * f m)
  have hr : 0 < r := by positivity
  let S : Set ℝ := Set.Icc (c - r) (c + r)
  let g : ℝ → ℝ := S.indicator (fun _ ↦ f m)
  have hg_int : Integrable g volume :=
    continuous_const.integrableOn_Icc.integrable_indicator measurableSet_Icc
  have hg_one : ∫ x : ℝ, g x = 1 := by
    rw [integral_indicator measurableSet_Icc, setIntegral_const, Real.volume_real_Icc_of_le
      (by linarith), smul_eq_mul]
    simp only [r]; field_simp [hM.ne']; ring
  have hg_sq_eq : (fun x : ℝ ↦ (x - c) ^ 2 * g x) = S.indicator (fun x ↦ (x - c) ^ 2 * f m) := by
    ext x; by_cases hx : x ∈ S <;> simp [g, hx]
  have hg_sq_int : Integrable (fun x : ℝ ↦ (x - c) ^ 2 * g x) volume := by
    rw [hg_sq_eq]
    exact ((Continuous.mul ((continuous_id.sub continuous_const).pow 2)
      continuous_const).integrableOn_Icc).integrable_indicator measurableSet_Icc
  have hg_sq_val : ∫ x : ℝ, (x - c) ^ 2 * g x = 1 / (12 * f m ^ 2) := by
    rw [hg_sq_eq, integral_indicator measurableSet_Icc, setIntegral_congr_set Ioc_ae_eq_Icc.symm,
      ← intervalIntegral.integral_of_le (by linarith : c - r ≤ c + r),
      intervalIntegral.integral_mul_const,
      intervalIntegral.integral_comp_sub_right (fun u : ℝ ↦ u ^ 2) c]
    simp only [sub_sub_cancel_left, add_sub_cancel_left, integral_pow]
    have hcube : r ^ 3 = 1 / (8 * f m ^ 3) := by simp only [r]; ring
    have hncube : (-r) ^ 3 = -(r ^ 3) := by ring
    rw [hncube, hcube]
    field_simp [hM.ne']; ring
  have hpoint : ∀ x : ℝ, r ^ 2 * (f x - g x) ≤ (x - c) ^ 2 * f x - (x - c) ^ 2 * g x := fun x ↦ by
    by_cases hx : x ∈ S
    · have hxc : (x - c) ^ 2 ≤ r ^ 2 := by
        rw [← sq_abs (x - c), ← sq_abs r]
        exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub_le_iff.mpr
          ⟨by linarith [hx.2], by linarith [hx.1]⟩).trans_eq (abs_of_pos hr).symm) 2
      have hfg : f x ≤ g x := by simpa [g, hx] using hf_mode x
      nlinarith
    · have hcx : r ^ 2 ≤ (x - c) ^ 2 := by
        have hgt : r < |x - c| := by
          simp only [S, Set.mem_Icc, not_and, not_le] at hx
          rcases lt_or_ge x (c - r) with hlt | hge
          · rw [abs_of_neg (by linarith)]; linarith
          · have : c + r < x := hx hge; rw [abs_of_pos (by linarith)]; linarith
        rw [← sq_abs (x - c)]; exact pow_le_pow_left₀ hr.le hgt.le 2
      have hgx : g x = 0 := Set.indicator_of_notMem hx _
      have hfx : 0 ≤ f x := hf_nn x
      rw [hgx, sub_zero, mul_zero, sub_zero]; nlinarith
  have hmono : ∫ x : ℝ, r ^ 2 * (f x - g x) ≤
      ∫ x : ℝ, (x - c) ^ 2 * f x - (x - c) ^ 2 * g x :=
    integral_mono ((hf_int.sub hg_int).const_mul (r ^ 2)) (hshift_int.sub hg_sq_int) hpoint
  have hlhs : ∫ x : ℝ, r ^ 2 * (f x - g x) = 0 := by
    rw [integral_const_mul, integral_sub hf_int hg_int, hf_one, hg_one, sub_self, mul_zero]
  have hrhs : ∫ x : ℝ, (x - c) ^ 2 * f x - (x - c) ^ 2 * g x =
      variance id μ - 1 / (12 * f m ^ 2) := by
    rw [integral_sub hshift_int hg_sq_int, hvar_eq, hg_sq_val]
  have hsqrt_lb : Real.sqrt (1 / (12 * f m ^ 2)) ≤ Real.sqrt (variance id μ) :=
    Real.sqrt_le_sqrt (by linarith)
  rw [Real.sqrt_div (by positivity), Real.sqrt_one, Real.sqrt_mul (by norm_num),
    Real.sqrt_sq hM.le] at hsqrt_lb
  calc 1 / Real.sqrt 12 = f m * (1 / (Real.sqrt 12 * f m)) := by field_simp [hM.ne']
    _ ≤ f m * Real.sqrt (variance id μ) := mul_le_mul_of_nonneg_left hsqrt_lb hM.le

/-- **Devroye's variance lower bound**: every univariate log-concave probability density `f` with
mode `m` satisfies
`1 / (2 * Real.exp 1) ≤ f m * √(Var[id; volume.withDensity (ENNReal.ofReal ∘ f)])`. -/
theorem inv_two_exp_one_le_mul_sqrt_variance_of_logConcave {f : ℝ → ℝ} {m : ℝ}
    (hf_nn : ∀ x, 0 ≤ f x) (hf_int : Integrable f volume) (hf_one : ∫ x, f x = 1)
    (hf_lc : TauCeti.LogConcave (fun x ↦ ENNReal.ofReal (f x)))
    (hf_mode : ∀ x, f x ≤ f m) :
    1 / (2 * Real.exp 1) ≤
      f m * Real.sqrt (variance id (volume.withDensity fun x ↦ ENNReal.ofReal (f x))) := by
  have hexp : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hsqrt12 : Real.sqrt 12 ≤ 2 * Real.exp 1 := by
    calc Real.sqrt 12 ≤ Real.sqrt (4 ^ 2) := Real.sqrt_le_sqrt (by norm_num)
      _ = 4 := Real.sqrt_sq (by norm_num)
      _ ≤ 2 * Real.exp 1 := by linarith
  exact (one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by norm_num)) hsqrt12).trans
    (inv_sqrt_twelve_le_mul_sqrt_variance_of_logConcave hf_nn hf_int hf_one hf_lc hf_mode)

/-! ### One-sided tail log-concavity, Ibragimov's bound, and Fradelizi's symmetric bound -/

private theorem logConcave_integral_Ioi {f : ℝ → ℝ} (hf_nn : ∀ x, 0 ≤ f x)
    (hf_int : Integrable f volume) (hf_lc : TauCeti.LogConcave (fun x ↦ ENNReal.ofReal (f x))) :
    TauCeti.LogConcave (fun t : ℝ ↦ ENNReal.ofReal (∫ u in Set.Ioi t, f u)) := by
  have hf_meas : Measurable f := measurable_of_logConcave hf_nn hf_lc
  let F : ℝ × ℝ → ℝ≥0∞ := fun p ↦ ENNReal.ofReal (f (p.1 + p.2))
  have hF_meas : Measurable F := (hf_meas.comp (measurable_fst.add measurable_snd)).ennreal_ofReal
  have hF_lc : TauCeti.LogConcave F :=
    hf_lc.comp_affineMap (LinearMap.fst ℝ ℝ ℝ + LinearMap.snd ℝ ℝ ℝ).toAffineMap
  have hprod := TauCeti.LogConcave.setLIntegral_prod_right
    (fun _ h0 h1 ↦ TauCeti.Real.hasPrekopaLeindler_volume h0 h1) hF_meas hF_lc
    measurableSet_Ioi (convex_Ioi 0)
  convert hprod using 2 with t
  rw [ofReal_integral_eq_lintegral_ofReal hf_int.integrableOn
    (ae_restrict_of_forall_mem measurableSet_Ioi fun u _ ↦ hf_nn u)]
  exact (lintegral_Ioi_add_left_eq (fun u ↦ ENNReal.ofReal (f u)) t).symm

private theorem integral_Ioi_add_le_exp_of_pos {f : ℝ → ℝ} {m : ℝ}
    (hf_nn : ∀ x, 0 ≤ f x) (hf_int : Integrable f volume)
    (hf_lc : TauCeti.LogConcave (fun x ↦ ENNReal.ofReal (f x)))
    (hfm : 0 < f m) (hR : 0 < ∫ x in Set.Ioi m, f x) {t : ℝ} (ht : 0 ≤ t) :
    ∫ x in Set.Ioi (m + t), f x ≤
      (∫ x in Set.Ioi m, f x) * Real.exp (-(f m / ∫ x in Set.Ioi m, f x) * t) := by
  set R : ℝ := ∫ x in Set.Ioi m, f x
  let Q : ℝ → ℝ := fun s ↦ ∫ x in Set.Ioi (m + s), f x
  have hQ_nn : ∀ s, 0 ≤ Q s := fun s ↦ setIntegral_nonneg measurableSet_Ioi fun x _ ↦ hf_nn x
  have hQ_lc : TauCeti.LogConcave (fun s ↦ ENNReal.ofReal (Q s)) :=
    logConcave_comp_add (logConcave_integral_Ioi hf_nn hf_int hf_lc) m
  have hQ_anti : Antitone Q := fun a b hab ↦
    setIntegral_mono_set hf_int.integrableOn (ae_of_all _ hf_nn)
      (ae_of_all _ fun _ (hx : m + b < _) ↦ (by linarith : m + a < _))
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp [R]
  rcases (hQ_nn t).eq_or_lt with hQt0 | hQt_pos
  · change Q t ≤ R * Real.exp (-(f m / R) * t); rw [← hQt0]; positivity
  have hex_b : ∃ b : ℝ, m < b ∧ 0 < f b := by
    by_contra! hnonpos
    have hzero : ∫ x in Set.Ioi m, f x = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ le_antisymm (hnonpos x hx) (hf_nn x)
    linarith
  rcases hex_b with ⟨b, hmb, hfb⟩
  have hslope_eps : ∀ ε > 0, (Real.log (Q t) - Real.log R) / t ≤ -(f m - ε) / R := by
    intro ε hε
    have hcont : ContinuousAt (fun s : ℝ ↦ f m * (f b / f m) ^ s) 0 :=
      continuousAt_const.mul ((Real.continuousAt_const_rpow (div_pos hfb hfm).ne').comp
        continuousAt_id)
    have hmem : ∀ᶠ s in nhds (0 : ℝ), f m - ε < f m * (f b / f m) ^ s :=
      hcont.eventually (Ioi_mem_nhds (show f m - ε < f m * (f b / f m) ^ (0 : ℝ) by simpa using hε))
    rw [Metric.eventually_nhds_iff] at hmem
    rcases hmem with ⟨δ, hδ, hmem_δ⟩
    let h := min (t / 2) (min ((b - m) / 2) ((b - m) * δ / 2))
    have hbm : 0 < b - m := sub_pos.mpr hmb
    have hh_pos : 0 < h := by positivity
    have hht : h < t := (min_le_left _ _).trans_lt (half_lt_self ht_pos)
    have hhb : h < b - m :=
      (min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hbm))
    have hhδ : h / (b - m) < δ := by
      have hh_le : h ≤ (b - m) * δ / 2 := (min_le_right _ _).trans (min_le_right _ _)
      exact (div_lt_iff₀ hbm).mpr (by nlinarith)
    have hlower : ∀ u ∈ Set.Ioc m (m + h), f m - ε ≤ f u := fun u hu ↦ by
      let s := (u - m) / (b - m)
      have hs0 : 0 ≤ s := div_nonneg (sub_nonneg.mpr hu.1.le) hbm.le
      have hs1 : s ≤ 1 := (div_le_one hbm).mpr (by linarith [hu.2, hhb])
      have hsδ : dist s 0 < δ := by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hs0]
        exact (div_le_div_of_nonneg_right (by linarith [hu.2]) hbm.le).trans_lt hhδ
      have hcomb : (1 - s) • m + s • b = u := by
        simp only [s, smul_eq_mul]; field_simp [hbm.ne']; ring
      have hlc := hf_lc.rpow_mul_rpow_le (x := m) (y := b) (sub_nonneg.mpr hs1) hs0
        (sub_add_cancel 1 s)
      rw [hcomb, ENNReal.ofReal_rpow_of_nonneg hfm.le (sub_nonneg.mpr hs1),
        ENNReal.ofReal_rpow_of_nonneg hfb.le hs0,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg hfm.le _),
        ENNReal.ofReal_le_ofReal_iff (hf_nn u)] at hlc
      have hpow : f m ^ (1 - s) * f b ^ s = f m * (f b / f m) ^ s := by
        rw [Real.rpow_sub hfm, Real.rpow_one, Real.div_rpow hfb.le hfm.le]; ring
      exact (hmem_δ hsδ).le.trans (hpow ▸ hlc)
    have hsplit : R - Q h = ∫ u in Set.Ioc m (m + h), f u := by
      have hunion : Set.Ioi m = Set.Ioc m (m + h) ∪ Set.Ioi (m + h) := by
        ext u; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]; constructor
        · intro hum; by_cases huh : u ≤
          m + h <;> [exact Or.inl ⟨hum, huh⟩; exact Or.inr (by linarith)]
        · rintro (⟨hum, _⟩ | huh) <;> linarith
      have hdisj : Disjoint (Set.Ioc m (m + h)) (Set.Ioi (m + h)) :=
        Set.disjoint_left.mpr fun _ hu1 hu2 ↦ by linarith [hu1.2, Set.mem_Ioi.mp hu2]
      have hint_eq : R = (∫ u in Set.Ioc m (m + h), f u) + Q h := by
        change ∫ u in Set.Ioi m, f u = (∫ u in Set.Ioc m (m + h), f u) + ∫ u in Set.Ioi (m + h), f u
        rw [hunion, setIntegral_union hdisj measurableSet_Ioi hf_int.integrableOn
          hf_int.integrableOn]
      linarith
    have hdiff_lb : h * (f m - ε) ≤ R - Q h := by
      rw [hsplit]
      calc h * (f m - ε) = ∫ _ in Set.Ioc m (m + h), (f m - ε) := by
            rw [setIntegral_const, Real.volume_real_Ioc_of_le (by linarith), smul_eq_mul,
              add_sub_cancel_left, mul_comm]
        _ ≤ ∫ u in Set.Ioc m (m + h), f u :=
            setIntegral_mono_on continuous_const.integrableOn_Ioc hf_int.integrableOn
              measurableSet_Ioc hlower
    have hQh_pos : 0 < Q h := hQt_pos.trans_le (hQ_anti hht.le)
    have hconc : (1 - h / t) * Real.log R + (h / t) * Real.log (Q t) ≤ Real.log (Q h) := by
      have ha0 : 0 ≤ 1 - h / t := sub_nonneg.mpr ((div_le_one ht_pos).mpr hht.le)
      have hb0 : 0 ≤ h / t := div_nonneg hh_pos.le ht_pos.le
      have hcomb : (1 - h / t) • (0 : ℝ) + (h / t) • t = h := by
        simp only [smul_eq_mul, mul_zero, zero_add]; field_simp [ht_pos.ne']
      have hlc := hQ_lc.rpow_mul_rpow_le (x := 0) (y := t) ha0 hb0 (sub_add_cancel 1 (h / t))
      have hQ0 : Q 0 = R := by simp [Q, R]
      rw [hcomb, hQ0, ENNReal.ofReal_rpow_of_nonneg hR.le ha0,
        ENNReal.ofReal_rpow_of_nonneg hQt_pos.le hb0,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg hR.le _),
        ENNReal.ofReal_le_ofReal_iff hQh_pos.le] at hlc
      have hlog := Real.log_le_log (mul_pos (Real.rpow_pos_of_pos hR _)
        (Real.rpow_pos_of_pos hQt_pos _)) hlc
      rwa [Real.log_mul (Real.rpow_pos_of_pos hR _).ne' (Real.rpow_pos_of_pos hQt_pos _).ne',
        Real.log_rpow hR, Real.log_rpow hQt_pos] at hlog
    have hlog_div : Real.log (Q h) - Real.log R ≤ -(h * (f m - ε)) / R := by
      rw [← Real.log_div hQh_pos.ne' hR.ne']
      calc Real.log (Q h / R) ≤ Q h / R - 1 := Real.log_le_sub_one_of_pos (div_pos hQh_pos hR)
        _ = -(R - Q h) / R := by field_simp [hR.ne']; ring
        _ ≤ -(h * (f m - ε)) / R := div_le_div_of_nonneg_right (by linarith) hR.le
    have hmul : h * ((Real.log (Q t) - Real.log R) / t) ≤ h * (-(f m - ε) / R) := by
      linarith [show h * ((Real.log (Q t) - Real.log R) / t) =
        (h / t) * (Real.log (Q t) - Real.log R) by ring,
        show h * (-(f m - ε) / R) = -(h * (f m - ε)) / R by ring]
    exact le_of_mul_le_mul_left hmul hh_pos
  have hslope : (Real.log (Q t) - Real.log R) / t ≤ -f m / R := by
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    have := hslope_eps (δ * R) (mul_pos hδ hR)
    have hsimp : -(f m - δ * R) / R = -f m / R + δ := by field_simp [hR.ne']; ring
    linarith
  have hlogt : Real.log (Q t) ≤ Real.log R + (-(f m / R) * t) := by
    have hmul := (div_le_iff₀ ht_pos).mp hslope
    linarith [show -(f m / R) * t = (-f m / R) * t by ring]
  calc Q t = Real.exp (Real.log (Q t)) := (Real.exp_log hQt_pos).symm
    _ ≤ Real.exp (Real.log R + (-(f m / R) * t)) := Real.exp_le_exp.mpr hlogt
    _ = R * Real.exp (-(f m / R) * t) := by rw [Real.exp_add, Real.exp_log hR]

private theorem mul_integral_Ioi_add_le {f : ℝ → ℝ} {m : ℝ}
    (hf_nn : ∀ x, 0 ≤ f x) (hf_int : Integrable f volume)
    (hf_lc : TauCeti.LogConcave (fun x ↦ ENNReal.ofReal (f x))) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤
      t) :
    (∫ x in Set.Ioi m, f x) * (∫ x in Set.Ioi (m + (s + t)), f x) ≤
      (∫ x in Set.Ioi (m + s), f x) * (∫ x in Set.Ioi (m + t), f x) := by
  let Q : ℝ → ℝ := fun u ↦ ∫ x in Set.Ioi (m + u), f x
  have hQ_nn : ∀ u, 0 ≤ Q u := fun u ↦ setIntegral_nonneg measurableSet_Ioi fun x _ ↦ hf_nn x
  have hQ_lc : TauCeti.LogConcave (fun u ↦ ENNReal.ofReal (Q u)) :=
    logConcave_comp_add (logConcave_integral_Ioi hf_nn hf_int hf_lc) m
  rcases hs.eq_or_lt with rfl | hs_pos
  · simp
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp [mul_comm]
  have hu : 0 < s + t := add_pos hs_pos ht_pos
  let a := s / (s + t); let b := t / (s + t)
  have ha0 : 0 ≤ a := div_nonneg hs_pos.le hu.le
  have hb0 : 0 ≤ b := div_nonneg ht_pos.le hu.le
  have hab : a + b = 1 := by simp only [a, b]; field_simp [hu.ne']
  have hcomb1 : a • (0 : ℝ) + b • (s + t) = t := by
    simp only [a, b, smul_eq_mul, mul_zero, zero_add]; field_simp [hu.ne']
  have hcomb2 : b • (0 : ℝ) + a • (s + t) = s := by
    simp only [a, b, smul_eq_mul, mul_zero, zero_add]; field_simp [hu.ne']
  have h1 := hQ_lc.rpow_mul_rpow_le (x := 0) (y := s + t) ha0 hb0 hab
  have h2 := hQ_lc.rpow_mul_rpow_le (x := 0) (y := s + t) hb0 ha0 (by linarith)
  rw [hcomb1] at h1; rw [hcomb2] at h2
  have hmul := mul_le_mul' h2 h1
  have hrearr :
      (ENNReal.ofReal (Q 0) ^ b * ENNReal.ofReal (Q (s + t)) ^ a) *
        (ENNReal.ofReal (Q 0) ^ a * ENNReal.ofReal (Q (s + t)) ^ b) =
      ENNReal.ofReal (Q 0) * ENNReal.ofReal (Q (s + t)) := by
    calc _ = (ENNReal.ofReal (Q 0) ^ b * ENNReal.ofReal (Q 0) ^ a) *
          (ENNReal.ofReal (Q (s + t)) ^ a * ENNReal.ofReal (Q (s + t)) ^ b) := by ring
      _ = ENNReal.ofReal (Q 0) * ENNReal.ofReal (Q (s + t)) := by
          rw [← ENNReal.rpow_add_of_nonneg _ _ hb0 ha0, add_comm b a, hab, ENNReal.rpow_one,
            ← ENNReal.rpow_add_of_nonneg _ _ ha0 hb0, hab, ENNReal.rpow_one]
  rw [hrearr, ← ENNReal.ofReal_mul (hQ_nn 0), ← ENNReal.ofReal_mul (hQ_nn s),
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg (hQ_nn s) (hQ_nn t))] at hmul
  simpa [Q] using hmul

private theorem lintegral_Ioi_sub_mul_eq_tail {f : ℝ → ℝ} (m : ℝ)
    (hf_nn : ∀ x, 0 ≤ f x) (hf_int : Integrable f volume) (hf_meas : Measurable f) :
    ∫⁻ x in Set.Ioi m, ENNReal.ofReal ((x - m) * f x) =
      ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (∫ x in Set.Ioi (m + t), f x) := by
  let K : ℝ → ℝ → ℝ≥0∞ := fun x t ↦ if m + t < x then ENNReal.ofReal (f x) else 0
  have hKm : Measurable (Function.uncurry K) := by
    have : Function.uncurry K = {p : ℝ × ℝ | m + p.2 < p.1}.indicator
        (fun p : ℝ × ℝ ↦ ENNReal.ofReal (f p.1)) := by
      funext ⟨x, t⟩; by_cases hp : m + t < x <;> simp [K, hp]
    rw [this]
    exact (hf_meas.comp measurable_fst).ennreal_ofReal.indicator
      (measurableSet_lt (measurable_const.add measurable_snd) measurable_fst)
  have hswap := lintegral_lintegral_swap (μ := volume.restrict (Set.Ioi m))
    (ν := volume.restrict (Set.Ioi (0 : ℝ))) hKm.aemeasurable
  have hlhs : ∫⁻ x in Set.Ioi m, (∫⁻ t in Set.Ioi (0 : ℝ), K x t) =
      ∫⁻ x in Set.Ioi m, ENNReal.ofReal ((x - m) * f x) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    have hsub : (fun t : ℝ ↦ K x t) =
        (Set.Iio (x - m)).indicator (fun _ ↦ ENNReal.ofReal (f x)) := by
      ext t; by_cases hxt : m + t < x <;> simp [K, hxt, lt_sub_iff_add_lt']
    rw [hsub, lintegral_indicator measurableSet_Iio, lintegral_const,
      Measure.restrict_restrict measurableSet_Iio, Set.inter_comm,
      show Set.Ioi (0 : ℝ) ∩ Set.Iio (x - m) = Set.Ioo 0 (x - m) from rfl,
      Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Ioo,
      ENNReal.ofReal_mul (sub_nonneg.mpr hx.le), sub_zero, mul_comm]
  have hrhs : ∫⁻ t in Set.Ioi (0 : ℝ), (∫⁻ x in Set.Ioi m, K x t) =
      ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (∫ x in Set.Ioi (m + t), f x) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    have hsub : (fun x : ℝ ↦ K x t) =
        (Set.Ioi (m + t)).indicator (fun x ↦ ENNReal.ofReal (f x)) := by
      ext x; by_cases hxt : m + t < x <;> simp [K, hxt]
    rw [hsub, lintegral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
      Set.inter_eq_self_of_subset_left (Set.Ioi_subset_Ioi (by linarith [Set.mem_Ioi.mp ht])),
      ← ofReal_integral_eq_lintegral_ofReal hf_int.integrableOn
        (ae_restrict_of_forall_mem measurableSet_Ioi fun x _ ↦ hf_nn x)]
  rw [← hlhs, hswap, hrhs]

private theorem lintegral_Ioi_sub_sq_mul_eq_tail {f : ℝ → ℝ} (m : ℝ)
    (hf_nn : ∀ x, 0 ≤ f x) (hf_int : Integrable f volume) (hf_meas : Measurable f) :
    ∫⁻ x in Set.Ioi m, ENNReal.ofReal ((x - m) ^ 2 * f x) =
      ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (2 * t * ∫ x in Set.Ioi (m + t), f x) := by
  let K : ℝ → ℝ → ℝ≥0∞ := fun x t ↦
    if m + t < x then ENNReal.ofReal (2 * t) * ENNReal.ofReal (f x) else 0
  have hKm : Measurable (Function.uncurry K) := by
    have : Function.uncurry K = {p : ℝ × ℝ | m + p.2 < p.1}.indicator
        (fun p : ℝ × ℝ ↦ ENNReal.ofReal (2 * p.2) * ENNReal.ofReal (f p.1)) := by
      funext ⟨x, t⟩; by_cases hp : m + t < x <;> simp [K, hp]
    rw [this]
    exact (((measurable_const.mul measurable_snd).ennreal_ofReal).mul
      ((hf_meas.comp measurable_fst).ennreal_ofReal)).indicator
      (measurableSet_lt (measurable_const.add measurable_snd) measurable_fst)
  have hswap := lintegral_lintegral_swap (μ := volume.restrict (Set.Ioi m))
    (ν := volume.restrict (Set.Ioi (0 : ℝ))) hKm.aemeasurable
  have hlhs : ∫⁻ x in Set.Ioi m, (∫⁻ t in Set.Ioi (0 : ℝ), K x t) =
      ∫⁻ x in Set.Ioi m, ENNReal.ofReal ((x - m) ^ 2 * f x) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    have hx0 : 0 < x - m := sub_pos.mpr hx
    have hsub : (fun t : ℝ ↦ K x t) =
        (Set.Iio (x - m)).indicator (fun t ↦ ENNReal.ofReal (2 * t) * ENNReal.ofReal (f x)) := by
      ext t; by_cases hxt : m + t < x <;> simp [K, hxt, lt_sub_iff_add_lt']
    rw [hsub, lintegral_indicator measurableSet_Iio,
      lintegral_mul_const' (ENNReal.ofReal (f x)) _ ENNReal.ofReal_ne_top,
      Measure.restrict_restrict measurableSet_Iio, Set.inter_comm,
      show Set.Ioi (0 : ℝ) ∩ Set.Iio (x - m) = Set.Ioo 0 (x - m) from rfl]
    have hIoo : ∫⁻ t in Set.Ioo 0 (x - m), ENNReal.ofReal (2 * t) =
        ENNReal.ofReal ((x - m) ^ 2) := by
      have hint : ∫ t in Set.Ioo 0 (x - m), (2 : ℝ) * t = (x - m) ^ 2 := by
        rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hx0.le,
          intervalIntegral.integral_const_mul, integral_id]; ring
      rw [← hint, ofReal_integral_eq_lintegral_ofReal (f := fun t : ℝ ↦ 2 * t)
        ((continuous_const.mul continuous_id).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self)
        (ae_restrict_of_forall_mem measurableSet_Ioo fun (t : ℝ) ht ↦
          mul_nonneg zero_le_two ht.1.le)]
    rw [hIoo, ← ENNReal.ofReal_mul (sq_nonneg _)]
  have hrhs : ∫⁻ t in Set.Ioi (0 : ℝ), (∫⁻ x in Set.Ioi m, K x t) =
      ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (2 * t * ∫ x in Set.Ioi (m + t), f x) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    have hsub : (fun x : ℝ ↦ K x t) =
        (Set.Ioi (m + t)).indicator (fun x ↦ ENNReal.ofReal (2 * t) * ENNReal.ofReal (f x)) := by
      ext x; by_cases hxt : m + t < x <;> simp [K, hxt]
    rw [hsub, lintegral_indicator measurableSet_Ioi,
      lintegral_const_mul' (ENNReal.ofReal (2 * t)) _ ENNReal.ofReal_ne_top,
      Measure.restrict_restrict measurableSet_Ioi,
      Set.inter_eq_self_of_subset_left (Set.Ioi_subset_Ioi (by linarith [Set.mem_Ioi.mp ht])),
      ← ofReal_integral_eq_lintegral_ofReal hf_int.integrableOn
        (ae_restrict_of_forall_mem measurableSet_Ioi fun x _ ↦ hf_nn x),
      ← ENNReal.ofReal_mul (by linarith [Set.mem_Ioi.mp ht])]
  rw [← hlhs, hswap, hrhs]

private theorem one_sided_moments_of_logConcave {f : ℝ → ℝ} (m : ℝ)
    (hf_nn : ∀ x, 0 ≤ f x) (hf_int : Integrable f volume)
    (hf_lc : TauCeti.LogConcave (fun x ↦ ENNReal.ofReal (f x))) (hfm : 0 < f m) :
    IntegrableOn (fun x ↦ (x - m) * f x) (Set.Ioi m) volume ∧
      IntegrableOn (fun x ↦ (x - m) ^ 2 * f x) (Set.Ioi m) volume ∧
      0 ≤ (∫ x in Set.Ioi m, (x - m) * f x) ∧
      (∫ x in Set.Ioi m, (x - m) * f x) ≤ (∫ x in Set.Ioi m, f x) ^ 2 / f m ∧
      0 ≤ (∫ x in Set.Ioi m, (x - m) ^ 2 * f x) ∧
      (∫ x in Set.Ioi m, f x) * (∫ x in Set.Ioi m, (x - m) ^ 2 * f x) ≤
        2 * (∫ x in Set.Ioi m, (x - m) * f x) ^ 2 ∧
      ((∫ x in Set.Ioi m, f x) = 0 → (∫ x in Set.Ioi m, (x - m) ^ 2 * f x) = 0) := by
  set R := ∫ x in Set.Ioi m, f x
  set M₁ := ∫ x in Set.Ioi m, (x - m) * f x
  set M₂ := ∫ x in Set.Ioi m, (x - m) ^ 2 * f x
  have hf_meas : Measurable f := measurable_of_logConcave hf_nn hf_lc
  have hR_nn : 0 ≤ R := setIntegral_nonneg measurableSet_Ioi fun x _ ↦ hf_nn x
  rcases hR_nn.eq_or_lt with hR0 | hR_pos
  · have hae : ∀ᵐ x ∂volume.restrict (Set.Ioi m), f x = 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ hf_nn) hf_int.integrableOn).mp hR0.symm
    have hM₁_zero : (fun x ↦ (x - m) * f x) =ᵐ[volume.restrict (Set.Ioi m)] 0 :=
      hae.mono fun x hx ↦ by simp [hx]
    have hM₂_zero : (fun x ↦ (x - m) ^ 2 * f x) =ᵐ[volume.restrict (Set.Ioi m)] 0 :=
      hae.mono fun x hx ↦ by simp [hx]
    have hM₁_eq : M₁ = 0 := by
      change ∫ x in Set.Ioi m, (x - m) * f x = 0; rw [integral_congr_ae hM₁_zero]; simp
    have hM₂_eq : M₂ = 0 := by
      change ∫ x in Set.Ioi m, (x - m) ^ 2 * f x = 0; rw [integral_congr_ae hM₂_zero]; simp
    refine ⟨(integrable_zero _ _ _).congr hM₁_zero.symm,
      (integrable_zero _ _ _).congr hM₂_zero.symm,
      hM₁_eq.ge, ?_, hM₂_eq.ge, ?_, fun _ ↦ hM₂_eq⟩ <;> simp [hM₁_eq, hM₂_eq, ← hR0]
  let Q : ℝ → ℝ := fun t ↦ ∫ x in Set.Ioi (m + t), f x
  have hQ_nn : ∀ t, 0 ≤ Q t := fun t ↦ setIntegral_nonneg measurableSet_Ioi fun x _ ↦ hf_nn x
  have hQ_anti : Antitone Q := fun a b hab ↦
    setIntegral_mono_set hf_int.integrableOn (ae_of_all _ hf_nn)
      (ae_of_all _ fun _ (hx : m + b < _) ↦ (by linarith : m + a < _))
  have hQ_meas : Measurable Q := hQ_anti.measurable
  have hrate : 0 < f m / R := div_pos hfm hR_pos
  have hQ_bound : ∀ t : ℝ, 0 ≤ t → Q t ≤ R * Real.exp (-((f m / R) * t)) := fun t ht ↦ by
    simpa [neg_mul] using integral_Ioi_add_le_exp_of_pos hf_nn hf_int hf_lc hfm hR_pos ht
  have hexp0 : IntegrableOn (fun t : ℝ ↦ R * (t ^ 0 * Real.exp (-((f m / R) * t))))
      (Set.Ioi (0 : ℝ)) volume :=
    (TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi 0 hrate).const_mul R
  have hQ_int : IntegrableOn Q (Set.Ioi (0 : ℝ)) volume := by
    refine hexp0.mono' hQ_meas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_of_nonneg (hQ_nn t), pow_zero, one_mul]; exact hQ_bound t ht.le
  have htQ_int : IntegrableOn (fun t : ℝ ↦ 2 * t * Q t) (Set.Ioi (0 : ℝ)) volume := by
    have hdom : IntegrableOn (fun t : ℝ ↦ (2 * R) * (t ^ 1 * Real.exp (-((f m / R) * t))))
        (Set.Ioi (0 : ℝ)) volume :=
      (TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi 1 hrate).const_mul (2 * R)
    refine hdom.mono' ((measurable_const.mul measurable_id).mul hQ_meas).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg zero_le_two ht.le) (hQ_nn t))]
    calc 2 * t * Q t ≤ 2 * t * (R * Real.exp (-((f m / R) * t))) :=
          mul_le_mul_of_nonneg_left (hQ_bound t ht.le) (by linarith [Set.mem_Ioi.mp ht])
      _ = (2 * R) * (t ^ 1 * Real.exp (-((f m / R) * t))) := by ring
  have htonelli1 := lintegral_Ioi_sub_mul_eq_tail m hf_nn hf_int hf_meas
  have htonelli2 := lintegral_Ioi_sub_sq_mul_eq_tail m hf_nn hf_int hf_meas
  have hM₁_int : IntegrableOn (fun x ↦ (x - m) * f x) (Set.Ioi m) volume := by
    refine ⟨((measurable_id.sub_const m).mul hf_meas).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (ae_restrict_of_forall_mem measurableSet_Ioi
        fun x hx ↦ mul_nonneg (sub_nonneg.mpr hx.le) (hf_nn x))).mpr ?_⟩
    rw [htonelli1, ← ofReal_integral_eq_lintegral_ofReal hQ_int
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t _ ↦ hQ_nn t)]
    exact ENNReal.ofReal_lt_top
  have hM₂_int : IntegrableOn (fun x ↦ (x - m) ^ 2 * f x) (Set.Ioi m) volume := by
    refine ⟨((measurable_id.sub_const m |>.pow_const 2).mul hf_meas).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (ae_restrict_of_forall_mem measurableSet_Ioi
        fun x _ ↦ mul_nonneg (sq_nonneg _) (hf_nn x))).mpr ?_⟩
    rw [htonelli2, ← ofReal_integral_eq_lintegral_ofReal htQ_int
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦
        mul_nonneg (mul_nonneg zero_le_two ht.le) (hQ_nn t))]
    exact ENNReal.ofReal_lt_top
  have hM₁_nn : 0 ≤ M₁ := setIntegral_nonneg measurableSet_Ioi fun x hx ↦
    mul_nonneg (sub_nonneg.mpr hx.le) (hf_nn x)
  have hM₂_nn : 0 ≤ M₂ := setIntegral_nonneg measurableSet_Ioi fun x _ ↦
    mul_nonneg (sq_nonneg _) (hf_nn x)
  have hM₁_eq : M₁ = ∫ t in Set.Ioi (0 : ℝ), Q t := by
    have h1 := ofReal_integral_eq_lintegral_ofReal hM₁_int
      (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦
        mul_nonneg (sub_nonneg.mpr hx.le) (hf_nn x))
    have h2 := ofReal_integral_eq_lintegral_ofReal hQ_int
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t _ ↦ hQ_nn t)
    exact (ENNReal.ofReal_eq_ofReal_iff hM₁_nn
      (setIntegral_nonneg measurableSet_Ioi fun t _ ↦ hQ_nn t)).mp
      (h1.trans (htonelli1.trans h2.symm))
  have hM₂_eq : M₂ = ∫ t in Set.Ioi (0 : ℝ), 2 * t * Q t := by
    have h1 := ofReal_integral_eq_lintegral_ofReal hM₂_int
      (ae_restrict_of_forall_mem measurableSet_Ioi fun x _ ↦ mul_nonneg (sq_nonneg _) (hf_nn x))
    have h2 := ofReal_integral_eq_lintegral_ofReal htQ_int
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦
        mul_nonneg (mul_nonneg zero_le_two ht.le) (hQ_nn t))
    exact (ENNReal.ofReal_eq_ofReal_iff hM₂_nn (setIntegral_nonneg measurableSet_Ioi fun t ht ↦
      mul_nonneg (mul_nonneg zero_le_two ht.le) (hQ_nn t))).mp (h1.trans (htonelli2.trans h2.symm))
  have hM₁_le : M₁ ≤ R ^ 2 / f m := by
    rw [hM₁_eq]
    calc ∫ t in Set.Ioi (0 : ℝ), Q t
        ≤ ∫ t in Set.Ioi (0 : ℝ), R * (t ^ 0 * Real.exp (-((f m / R) * t))) :=
          setIntegral_mono_on hQ_int hexp0 measurableSet_Ioi fun t ht ↦ by
            simpa only [pow_zero, one_mul] using hQ_bound t ht.le
      _ = R * ∫ t in Set.Ioi (0 : ℝ), t ^ 0 * Real.exp (-((f m / R) * t)) := integral_const_mul _ _
      _ = R * ((0 : ℕ).factorial / (f m / R) ^ (0 + 1)) := by
          rw [TauCeti.integral_pow_mul_exp_neg_mul_Ioi 0 hrate]
      _ = R ^ 2 / f m := by simp; field_simp [hfm.ne', hR_pos.ne']
  have hsubmult_int : R * M₂ ≤ 2 * M₁ ^ 2 := by
    have hprod_le : ∫⁻ t in Set.Ioi (0 : ℝ), ∫⁻ s in Set.Ioi (0 : ℝ),
        ENNReal.ofReal R * ENNReal.ofReal (Q (t + s)) ≤
        ∫⁻ t in Set.Ioi (0 : ℝ), ∫⁻ s in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (Q t) * ENNReal.ofReal (Q s) := by
      refine setLIntegral_mono' measurableSet_Ioi fun t ht ↦
        setLIntegral_mono' measurableSet_Ioi fun s hs ↦ ?_
      rw [← ENNReal.ofReal_mul hR_nn, ← ENNReal.ofReal_mul (hQ_nn t)]
      exact ENNReal.ofReal_le_ofReal (mul_integral_Ioi_add_le hf_nn hf_int hf_lc ht.le hs.le)
    have hrhs_eq : ∫⁻ t in Set.Ioi (0 : ℝ), ∫⁻ s in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (Q t) * ENNReal.ofReal (Q s) = ENNReal.ofReal (M₁ ^ 2) := by
      have hinner : ∀ t : ℝ, ∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal (Q t) * ENNReal.ofReal (Q s) =
          ENNReal.ofReal (Q t) * ENNReal.ofReal M₁ := fun t ↦ by
        rw [lintegral_const_mul' (ENNReal.ofReal (Q t)) _ ENNReal.ofReal_ne_top,
          ← ofReal_integral_eq_lintegral_ofReal hQ_int
            (ae_restrict_of_forall_mem measurableSet_Ioi fun s _ ↦ hQ_nn s), ← hM₁_eq]
      simp_rw [hinner]
      rw [lintegral_mul_const' (ENNReal.ofReal M₁) _ ENNReal.ofReal_ne_top,
        ← ofReal_integral_eq_lintegral_ofReal hQ_int
          (ae_restrict_of_forall_mem measurableSet_Ioi fun t _ ↦ hQ_nn t), ← hM₁_eq,
        ← ENNReal.ofReal_mul hM₁_nn, sq]
    have hlhs_eq : ∫⁻ t in Set.Ioi (0 : ℝ), ∫⁻ s in Set.Ioi (0 : ℝ),
        ENNReal.ofReal R * ENNReal.ofReal (Q (t + s)) = ENNReal.ofReal (R * (M₂ / 2)) := by
      let J : ℝ → ℝ → ℝ≥0∞ := fun t u ↦ if t < u then ENNReal.ofReal (Q u) else 0
      have hJm : Measurable (Function.uncurry J) := by
        have : Function.uncurry J = {p : ℝ × ℝ | p.1 < p.2}.indicator
            (fun p : ℝ × ℝ ↦ ENNReal.ofReal (Q p.2)) := by
          funext ⟨t, u⟩; by_cases hp : t < u <;> simp [J, hp]
        rw [this]
        exact (hQ_meas.comp measurable_snd).ennreal_ofReal.indicator
          (measurableSet_lt measurable_fst measurable_snd)
      have hswap := lintegral_lintegral_swap (μ := volume.restrict (Set.Ioi (0 : ℝ)))
        (ν := volume.restrict (Set.Ioi (0 : ℝ))) hJm.aemeasurable
      have hshift : ∀ t : ℝ, 0 < t → ∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal (Q (t + s)) =
          ∫⁻ u in Set.Ioi (0 : ℝ), J t u := fun t ht ↦ by
        have hsub : (fun u : ℝ ↦ J t u) =
            (Set.Ioi t).indicator (fun u ↦ ENNReal.ofReal (Q u)) := by
          ext u; by_cases htu : t < u <;> simp [J, htu]
        rw [lintegral_Ioi_add_left_eq (fun u ↦ ENNReal.ofReal (Q u)) t, hsub,
          lintegral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
          Set.inter_eq_self_of_subset_left (Set.Ioi_subset_Ioi ht.le)]
      have hlhs1 : ∫⁻ t in Set.Ioi (0 : ℝ), ∫⁻ s in Set.Ioi (0 : ℝ),
          ENNReal.ofReal R * ENNReal.ofReal (Q (t + s)) =
          ENNReal.ofReal R * ∫⁻ t in Set.Ioi (0 : ℝ), ∫⁻ u in Set.Ioi (0 : ℝ), J t u := by
        have hinner : ∫⁻ t in Set.Ioi (0 : ℝ), ∫⁻ s in Set.Ioi (0 : ℝ),
            ENNReal.ofReal R * ENNReal.ofReal (Q (t + s)) =
            ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal R * ∫⁻ u in Set.Ioi (0 : ℝ), J t u := by
          refine setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
          rw [lintegral_const_mul' (ENNReal.ofReal R) _ ENNReal.ofReal_ne_top, hshift t ht]
        rw [hinner, lintegral_const_mul' (ENNReal.ofReal R) _ ENNReal.ofReal_ne_top]
      have hlhs2 : ∫⁻ u in Set.Ioi (0 : ℝ), ∫⁻ t in Set.Ioi (0 : ℝ), J t u =
          ENNReal.ofReal (M₂ / 2) := by
        have hinner : ∫⁻ u in Set.Ioi (0 : ℝ), ∫⁻ t in Set.Ioi (0 : ℝ), J t u =
            ∫⁻ u in Set.Ioi (0 : ℝ), ENNReal.ofReal (2⁻¹ : ℝ) * ENNReal.ofReal (2 * u * Q u) := by
          refine setLIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
          have hsub : (fun t : ℝ ↦ J t u) =
              (Set.Iio u).indicator (fun _ ↦ ENNReal.ofReal (Q u)) := by
            ext t; by_cases htu : t < u <;> simp [J, htu]
          rw [hsub, lintegral_indicator measurableSet_Iio, lintegral_const,
            Measure.restrict_restrict measurableSet_Iio, Set.inter_comm,
            show Set.Ioi (0 : ℝ) ∩ Set.Iio u = Set.Ioo 0 u from rfl,
            Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
            Real.volume_Ioo, sub_zero, mul_comm, ← ENNReal.ofReal_mul (le_of_lt hu),
            ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2⁻¹)]
          congr 1; ring
        rw [hinner, lintegral_const_mul' (ENNReal.ofReal (2⁻¹ : ℝ)) _ ENNReal.ofReal_ne_top,
          ← ofReal_integral_eq_lintegral_ofReal htQ_int
            (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦
              mul_nonneg (mul_nonneg zero_le_two hu.le) (hQ_nn u)),
          ← hM₂_eq, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2⁻¹)]
        congr 1; ring
      rw [hlhs1, hswap, hlhs2, ← ENNReal.ofReal_mul hR_nn]
    rw [hlhs_eq, hrhs_eq, ENNReal.ofReal_le_ofReal_iff (sq_nonneg M₁)] at hprod_le
    linarith
  exact ⟨hM₁_int, hM₂_int, hM₁_nn, hM₁_le, hM₂_nn, hsubmult_int, fun h ↦ absurd h hR_pos.ne'⟩

private theorem variance_le_split_of_logConcave {f : ℝ → ℝ} (m : ℝ)
    (hf_nn : ∀ x, 0 ≤ f x) (hf_int : Integrable f volume) (hf_one : ∫ x, f x = 1)
    (hf_lc : TauCeti.LogConcave (fun x ↦ ENNReal.ofReal (f x))) (hfm : 0 < f m) :
    variance id (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) ≤
      ((∫ x in Set.Ioi m, f x) ^ 2 + (∫ x in Set.Iio m, f x) ^ 2) / f m ^ 2 := by
  let μ : Measure ℝ := volume.withDensity fun x ↦ ENNReal.ofReal (f x)
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_withDensity_ofReal hf_nn hf_int hf_one
  have hf_meas : Measurable f := measurable_of_logConcave hf_nn hf_lc
  set R := ∫ x in Set.Ioi m, f x
  set L := ∫ x in Set.Iio m, f x
  set M1p := ∫ x in Set.Ioi m, (x - m) * f x
  set M2p := ∫ x in Set.Ioi m, (x - m) ^ 2 * f x
  set M1m := ∫ x in Set.Iio m, (m - x) * f x
  set M2m := ∫ x in Set.Iio m, (m - x) ^ 2 * f x
  have hLR_sum : L + R = 1 := integral_Iio_add_Ioi_eq_one hf_int hf_one m
  have hR_nn : 0 ≤ R := setIntegral_nonneg measurableSet_Ioi fun x _ ↦ hf_nn x
  have hL_nn : 0 ≤ L := setIntegral_nonneg measurableSet_Iio fun x _ ↦ hf_nn x
  obtain ⟨hR_int1, hR_int2, hM1p_nn, hR_m₁, hM2p_nn, hR_m₂, hR_zero⟩ :=
    one_sided_moments_of_logConcave m hf_nn hf_int hf_lc hfm
  obtain ⟨hL_int1_raw, hL_int2_raw, hM1m_nn_raw, hL_m₁_raw, _, hL_m₂_raw, hL_zero_raw⟩ :=
    one_sided_moments_of_logConcave (-m) (fun y ↦ hf_nn (-y)) hf_int.comp_neg
      (logConcave_comp_neg hf_lc) (by simpa using hfm)
  have hL_eq : ∫ y in Set.Ioi (-m), f (-y) = L := integral_Ioi_neg_eq_Iio f m
  have hM1m_eq : ∫ y in Set.Ioi (-m), (y - -m) * f (-y) = M1m := by
    have heq : (fun y : ℝ ↦ (y - -m) * f (-y)) = fun y ↦ (m - (-y)) * f (-y) := by ext y; ring
    rw [heq]; exact integral_Ioi_neg_eq_Iio (fun x ↦ (m - x) * f x) m
  have hM2m_eq : ∫ y in Set.Ioi (-m), (y - -m) ^ 2 * f (-y) = M2m := by
    have heq : (fun y : ℝ ↦ (y - -m) ^ 2 * f (-y)) = fun y ↦ (m - (-y)) ^ 2 * f (-y) := by
      ext y; ring
    rw [heq]; exact integral_Ioi_neg_eq_Iio (fun x ↦ (m - x) ^ 2 * f x) m
  have hM1m_int : IntegrableOn (fun x ↦ (x - m) * f x) (Set.Iio m) volume :=
    integrableOn_Iio_of_Ioi_neg
      (hL_int1_raw.neg.congr_fun (fun y _ ↦ by dsimp; ring) measurableSet_Ioi)
  have hM2m_int : IntegrableOn (fun x ↦ (x - m) ^ 2 * f x) (Set.Iio m) volume :=
    integrableOn_Iio_of_Ioi_neg (hL_int2_raw.congr_fun (fun y _ ↦ by ring) measurableSet_Ioi)
  have hae_univ : (Set.Iio m ∪ Set.Ioi m : Set ℝ) =ᵐ[volume] Set.univ := by
    have hcompl : (Set.Iio m ∪ Set.Ioi m : Set ℝ) = ({m}ᶜ : Set ℝ) := by
      ext x; simp only [Set.mem_union, Set.mem_Iio, Set.mem_Ioi, Set.mem_compl_iff,
        Set.mem_singleton_iff]
      exact ne_iff_lt_or_gt.symm
    rw [hcompl]; exact ae_eq_univ.mpr (by simp)
  have hsq_int : Integrable (fun x : ℝ ↦ (x - m) ^ 2 * f x) volume := by
    have hunion := hM2m_int.union hR_int2
    rwa [IntegrableOn, Measure.restrict_congr_set hae_univ, Measure.restrict_univ] at hunion
  have hmem_sub : MemLp (fun x : ℝ ↦ x - m) 2 μ :=
    (memLp_id_two_of_integrable_sub_sq hf_nn hf_int hf_meas hsq_int).sub (memLp_const m)
  have hdisj : Disjoint (Set.Iio m) (Set.Ioi m) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ by linarith [Set.mem_Iio.mp h1, Set.mem_Ioi.mp h2]
  have hlin_val : ∫ x : ℝ, (x - m) * f x = M1p - M1m := by
    have hunion := setIntegral_union hdisj measurableSet_Ioi hM1m_int hR_int1
    rw [setIntegral_congr_set hae_univ, setIntegral_univ] at hunion
    have hleft : ∫ x in Set.Iio m, (x - m) * f x = -M1m := by
      change ∫ x in Set.Iio m, (x - m) * f x = -(∫ x in Set.Iio m, (m - x) * f x)
      rw [← integral_neg]; exact setIntegral_congr_fun measurableSet_Iio fun x _ ↦ by ring
    linarith
  have hsq_val : ∫ x : ℝ, (x - m) ^ 2 * f x = M2p + M2m := by
    have hunion := setIntegral_union hdisj measurableSet_Ioi hM2m_int hR_int2
    rw [setIntegral_congr_set hae_univ, setIntegral_univ] at hunion
    have hleft : ∫ x in Set.Iio m, (x - m) ^ 2 * f x = M2m :=
      setIntegral_congr_fun measurableSet_Iio fun x _ ↦ by ring
    linarith
  have hvar_eq : variance id μ = M2p + M2m - (M1p - M1m) ^ 2 := by
    have hv : variance id μ = variance (fun x : ℝ ↦ x - m) μ :=
      (variance_sub_const aemeasurable_id.aestronglyMeasurable m).symm
    rw [hv, variance_eq_sub hmem_sub]
    have h1 : μ[(fun x : ℝ ↦ x - m) ^ 2] = ∫ x : ℝ, (x - m) ^ 2 * f x := by
      rw [TauCeti.MeasureTheory.integral_withDensity_ofReal hf_meas.aemeasurable
        (ae_of_all _ hf_nn)]
      exact integral_congr_ae (ae_of_all _ fun x ↦ by simp [smul_eq_mul, mul_comm])
    have h2 : μ[fun x : ℝ ↦ x - m] = ∫ x : ℝ, (x - m) * f x := by
      rw [TauCeti.MeasureTheory.integral_withDensity_ofReal hf_meas.aemeasurable
        (ae_of_all _ hf_nn)]
      exact integral_congr_ae (ae_of_all _ fun x ↦ by simp [smul_eq_mul, mul_comm])
    rw [h1, h2, hsq_val, hlin_val]
  rw [hvar_eq]
  change M1p ≤ R ^ 2 / f m at hR_m₁
  change R * M2p ≤ 2 * M1p ^ 2 at hR_m₂
  change R = 0 → M2p = 0 at hR_zero
  have hM1m_nn : 0 ≤ M1m := hM1m_eq ▸ hM1m_nn_raw
  have hL_m₁ : M1m ≤ L ^ 2 / f m := by rw [← hM1m_eq, ← hL_eq]; simpa using hL_m₁_raw
  have hL_m₂ : L * M2m ≤ 2 * M1m ^ 2 := by rw [← hL_eq, ← hM2m_eq, ← hM1m_eq]; exact hL_m₂_raw
  have hL_zero : L = 0 → M2m = 0 := fun hL0 ↦ by rw [← hM2m_eq]; exact hL_zero_raw (hL_eq ▸ hL0)
  change M2p + M2m - (M1p - M1m) ^ 2 ≤ (R ^ 2 + L ^ 2) / f m ^ 2
  rcases hR_nn.eq_or_lt with hR0 | hR_pos
  · have hL1 : L = 1 := by linarith
    have hM1p0 : M1p = 0 := le_antisymm (by simpa [← hR0] using hR_m₁) hM1p_nn
    have hM2p0 : M2p = 0 := hR_zero hR0.symm
    have hM2m_le : M2m ≤ 2 * M1m ^ 2 := by simpa [hL1] using hL_m₂
    have hM1m_le : M1m ≤ 1 / f m := by simpa [hL1] using hL_m₁
    calc M2p + M2m - (M1p - M1m) ^ 2 = M2m - M1m ^ 2 := by simp [hM1p0, hM2p0]
      _ ≤ M1m ^ 2 := by linarith
      _ ≤ (1 / f m) ^ 2 := pow_le_pow_left₀ hM1m_nn hM1m_le 2
      _ = (R ^ 2 + L ^ 2) / f m ^ 2 := by rw [← hR0, hL1]; ring
  rcases hL_nn.eq_or_lt with hL0 | hL_pos
  · have hR1 : R = 1 := by linarith
    have hM1m0 : M1m = 0 := le_antisymm (by simpa [← hL0] using hL_m₁) hM1m_nn
    have hM2m0 : M2m = 0 := hL_zero hL0.symm
    have hM2p_le : M2p ≤ 2 * M1p ^ 2 := by simpa [hR1] using hR_m₂
    have hM1p_le : M1p ≤ 1 / f m := by simpa [hR1] using hR_m₁
    calc M2p + M2m - (M1p - M1m) ^ 2 = M2p - M1p ^ 2 := by simp [hM1m0, hM2m0]
      _ ≤ M1p ^ 2 := by linarith
      _ ≤ (1 / f m) ^ 2 := pow_le_pow_left₀ hM1p_nn hM1p_le 2
      _ = (R ^ 2 + L ^ 2) / f m ^ 2 := by rw [← hL0, hR1]; ring
  have hM2p_le : M2p ≤ 2 * M1p ^ 2 / R := (le_div_iff₀ hR_pos).mpr (by linarith [hR_m₂])
  have hM2m_le : M2m ≤ 2 * M1m ^ 2 / L := (le_div_iff₀ hL_pos).mpr (by linarith [hL_m₂])
  have hcR : 0 ≤ 2 / R - 1 := sub_nonneg.mpr (by rw [le_div_iff₀ hR_pos]; linarith)
  have hcL : 0 ≤ 2 / L - 1 := sub_nonneg.mpr (by rw [le_div_iff₀ hL_pos]; linarith)
  have hquad1 : (2 / R - 1) * M1p ^ 2 ≤ (2 / R - 1) * (R ^ 2 / f m) ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hM1p_nn hR_m₁ 2) hcR
  have hquad2 : (2 / L - 1) * M1m ^ 2 ≤ (2 / L - 1) * (L ^ 2 / f m) ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hM1m_nn hL_m₁ 2) hcL
  have hcross : 2 * M1p * M1m ≤ 2 * (R ^ 2 / f m) * (L ^ 2 / f m) := by
    linarith [mul_le_mul hR_m₁ hL_m₁ hM1m_nn (by positivity)]
  have hid1 : 2 * M1p ^ 2 / R + 2 * M1m ^ 2 / L - (M1p - M1m) ^ 2 =
      (2 / R - 1) * M1p ^ 2 + 2 * M1p * M1m + (2 / L - 1) * M1m ^ 2 := by ring
  have hid2 : (2 / R - 1) * (R ^ 2 / f m) ^ 2 + 2 * (R ^ 2 / f m) * (L ^ 2 / f m) +
      (2 / L - 1) * (L ^ 2 / f m) ^ 2 = (R ^ 2 + L ^ 2) / f m ^ 2 := by
    have hLsub : L = 1 - R := by linarith
    rw [hLsub]; field_simp [hR_pos.ne', hL_pos.ne', hfm.ne', show (1 - R) ≠ 0 by linarith]; ring
  linarith

/-- **Ibragimov's mode–variance upper bound**: every univariate log-concave probability density `f`
and every point `m` satisfy `f m * √(Var[id; volume.withDensity (ENNReal.ofReal ∘ f)]) ≤ 1`. -/
theorem mul_sqrt_variance_le_one_of_logConcave {f : ℝ → ℝ} (hf_nn : ∀ x, 0 ≤ f x)
    (hf_int : Integrable f volume) (hf_one : ∫ x, f x = 1)
    (hf_lc : TauCeti.LogConcave (fun x ↦ ENNReal.ofReal (f x))) (m : ℝ) :
    f m * Real.sqrt (variance id (volume.withDensity fun x ↦ ENNReal.ofReal (f x))) ≤ 1 := by
  rcases (hf_nn m).eq_or_lt with hfm0 | hfm
  · rw [← hfm0, zero_mul]; exact zero_le_one
  have hvar := variance_le_split_of_logConcave m hf_nn hf_int hf_one hf_lc hfm
  have hR_nn : 0 ≤ ∫ x in Set.Ioi m, f x := setIntegral_nonneg measurableSet_Ioi fun x _ ↦ hf_nn x
  have hL_nn : 0 ≤ ∫ x in Set.Iio m, f x := setIntegral_nonneg measurableSet_Iio fun x _ ↦ hf_nn x
  have hsum := integral_Iio_add_Ioi_eq_one hf_int hf_one m
  have hRL : (∫ x in Set.Ioi m, f x) ^ 2 + (∫ x in Set.Iio m, f x) ^ 2 ≤ 1 := by nlinarith
  have hsqrt : Real.sqrt (variance id (volume.withDensity fun x ↦ ENNReal.ofReal (f x))) ≤
      1 / f m := by
    calc Real.sqrt (variance id (volume.withDensity fun x ↦ ENNReal.ofReal (f x)))
        ≤ Real.sqrt (1 / f m ^ 2) :=
          Real.sqrt_le_sqrt (hvar.trans (div_le_div_of_nonneg_right hRL (sq_nonneg _)))
      _ = 1 / f m := by rw [Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq hfm.le]
  calc f m * Real.sqrt (variance id (volume.withDensity fun x ↦ ENNReal.ofReal (f x)))
      ≤ f m * (1 / f m) := mul_le_mul_of_nonneg_left hsqrt hfm.le
    _ = 1 := mul_one_div_cancel hfm.ne'

/-- **Fradelizi's symmetric mode–variance upper bound**: every univariate log-concave probability
density `f` symmetric around `m` satisfies
`f m * √(Var[id; volume.withDensity (ENNReal.ofReal ∘ f)]) ≤ 1 / √2`. -/
theorem mul_sqrt_variance_le_inv_sqrt_two_of_logConcave_symmetric {f : ℝ → ℝ} {m : ℝ}
    (hf_nn : ∀ x, 0 ≤ f x) (hf_int : Integrable f volume) (hf_one : ∫ x, f x = 1)
    (hf_lc : TauCeti.LogConcave (fun x ↦ ENNReal.ofReal (f x)))
    (hf_symm : ∀ t, f (m - t) = f (m + t)) :
    f m * Real.sqrt (variance id (volume.withDensity fun x ↦ ENNReal.ofReal (f x))) ≤
      1 / Real.sqrt 2 := by
  rcases (hf_nn m).eq_or_lt with hfm0 | hfm
  · rw [← hfm0, zero_mul]; positivity
  have hvar := variance_le_split_of_logConcave m hf_nn hf_int hf_one hf_lc hfm
  have hL_eq_R : ∫ x in Set.Iio m, f x = ∫ x in Set.Ioi m, f x := by
    have h1 : ∫ x in Set.Iio m, f x = ∫ t in Set.Ioi (0 : ℝ), f (m - t) := by
      have hcomp : ∫ t in Set.Ioi (0 : ℝ), f (m - t) = ∫ t, (Set.Iio m).indicator f (m - t) := by
        rw [← integral_indicator measurableSet_Ioi]
        refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
        dsimp only; by_cases ht : t ∈ Set.Ioi (0 : ℝ)
        · have ht' : 0 < t := ht
          rw [Set.indicator_of_mem ht, Set.indicator_of_mem (Set.mem_Iio.mpr (by linarith))]
        · have ht' : t ≤ 0 := not_lt.mp ht
          rw [Set.indicator_of_notMem ht,
            Set.indicator_of_notMem (fun h ↦ by linarith [Set.mem_Iio.mp h])]
      rw [hcomp, integral_sub_left_eq_self ((Set.Iio m).indicator f) volume m,
        integral_indicator measurableSet_Iio]
    have h2 : ∫ x in Set.Ioi m, f x = ∫ t in Set.Ioi (0 : ℝ), f (m + t) := by
      have hcomp : ∫ t in Set.Ioi (0 : ℝ), f (m + t) = ∫ t, (Set.Ioi m).indicator f (m + t) := by
        rw [← integral_indicator measurableSet_Ioi]
        refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
        dsimp only; by_cases ht : t ∈ Set.Ioi (0 : ℝ)
        · have ht' : 0 < t := ht
          rw [Set.indicator_of_mem ht, Set.indicator_of_mem (Set.mem_Ioi.mpr (by linarith))]
        · have ht' : t ≤ 0 := not_lt.mp ht
          rw [Set.indicator_of_notMem ht,
            Set.indicator_of_notMem (fun h ↦ by linarith [Set.mem_Ioi.mp h])]
      rw [hcomp, integral_add_left_eq_self ((Set.Ioi m).indicator f) m,
        integral_indicator measurableSet_Ioi]
    rw [h1, h2]
    exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ hf_symm t
  have hsum := integral_Iio_add_Ioi_eq_one hf_int hf_one m
  have hR_val : ∫ x in Set.Ioi m, f x = 1 / 2 := by linarith
  have hL_val : ∫ x in Set.Iio m, f x = 1 / 2 := by linarith
  have hvar2 : variance id (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) ≤
      1 / (2 * f m ^ 2) := by
    calc variance id (volume.withDensity fun x ↦ ENNReal.ofReal (f x))
        ≤ ((∫ x in Set.Ioi m, f x) ^ 2 + (∫ x in Set.Iio m, f x) ^ 2) / f m ^ 2 := hvar
      _ = 1 / (2 * f m ^ 2) := by rw [hR_val, hL_val]; ring
  have hsqrt : Real.sqrt (variance id (volume.withDensity fun x ↦ ENNReal.ofReal (f x))) ≤
      1 / (Real.sqrt 2 * f m) := by
    calc Real.sqrt (variance id (volume.withDensity fun x ↦ ENNReal.ofReal (f x)))
        ≤ Real.sqrt (1 / (2 * f m ^ 2)) := Real.sqrt_le_sqrt hvar2
      _ = 1 / (Real.sqrt 2 * f m) := by
          rw [Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_mul (by norm_num),
            Real.sqrt_sq hfm.le]
  calc f m * Real.sqrt (variance id (volume.withDensity fun x ↦ ENNReal.ofReal (f x)))
      ≤ f m * (1 / (Real.sqrt 2 * f m)) := mul_le_mul_of_nonneg_left hsqrt hfm.le
    _ = 1 / Real.sqrt 2 := by field_simp [hfm.ne']

/-! ### Sharpness witnesses -/

/-- The unit-rate exponential density `exponentialPDFReal 1` is a log-concave probability density
with mode at `0` attaining equality `exponentialPDFReal 1 0 * √Var = 1` in Ibragimov's bound. -/
theorem exponentialPDFReal_one_mode_mul_sqrt_variance :
    (∀ x : ℝ, 0 ≤ exponentialPDFReal 1 x) ∧
      Integrable (exponentialPDFReal 1) volume ∧
      (∫ x : ℝ, exponentialPDFReal 1 x = 1) ∧
      TauCeti.LogConcave (fun x : ℝ ↦ ENNReal.ofReal (exponentialPDFReal 1 x)) ∧
      (∀ x : ℝ, exponentialPDFReal 1 x ≤ exponentialPDFReal 1 0) ∧
      exponentialPDFReal 1 0 *
        Real.sqrt (variance id (volume.withDensity fun x ↦
          ENNReal.ofReal (exponentialPDFReal 1 x))) = 1 := by
  have hexp_eq : ∀ x : ℝ, exponentialPDFReal 1 x = if 0 ≤ x then Real.exp (-x) else 0 := fun x ↦ by
    rw [exponentialPDFReal, gammaPDFReal]
    simp only [Real.rpow_one, Real.Gamma_one, div_one, sub_self, Real.rpow_zero, mul_one, one_mul]
  have hnn : ∀ x : ℝ, 0 ≤ exponentialPDFReal 1 x := exponentialPDFReal_nonneg zero_lt_one
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have hint : Integrable (exponentialPDFReal 1) volume := by
    have h1 : Integrable (fun _ : ℝ ↦ (1 : ℝ)) (expMeasure 1) := integrable_const 1
    rw [TauCeti.Probability.integrable_expMeasure_iff zero_lt_one] at h1
    simpa [smul_eq_mul, mul_one] using h1
  have hone : ∫ x : ℝ, exponentialPDFReal 1 x = 1 := by
    have h1 := TauCeti.Probability.integral_expMeasure_eq zero_lt_one (fun _ : ℝ ↦ (1 : ℝ))
    simpa [smul_eq_mul, mul_one] using h1.symm
  have hlc : TauCeti.LogConcave (fun x : ℝ ↦ ENNReal.ofReal (exponentialPDFReal 1 x)) := by
    have hprod : (fun x : ℝ ↦ ENNReal.ofReal (exponentialPDFReal 1 x)) =
        (Set.Ici (0 : ℝ)).indicator (fun _ ↦ (1 : ℝ≥0∞)) *
          fun x ↦ ENNReal.ofReal (Real.exp (-x)) := by
      ext x; rw [hexp_eq x, Pi.mul_apply]; by_cases hx : 0 ≤ x <;> simp [hx]
    have hexp_lc : TauCeti.LogConcave (fun x : ℝ ↦ ENNReal.ofReal (Real.exp (-x))) :=
      TauCeti.logConcave_ofReal_exp_iff.mpr
        ⟨convex_univ, fun x _ y _ a b _ _ hab ↦ by simp only [smul_eq_mul]; linarith⟩
    exact hprod ▸ ((convex_Ici (0 : ℝ)).logConcave_indicator 1).mul hexp_lc
  have hmode : ∀ x : ℝ, exponentialPDFReal 1 x ≤ exponentialPDFReal 1 0 := fun x ↦ by
    rw [hexp_eq x, hexp_eq 0]
    by_cases hx : 0 ≤ x
    · simp [hx, Real.exp_le_one_iff.mpr (by linarith : -x ≤ 0)]
    · simp [hx]
  have hmeas : (volume.withDensity fun x : ℝ ↦ ENNReal.ofReal (exponentialPDFReal 1 x)) =
      expMeasure 1 := by
    rw [TauCeti.Probability.expMeasure_eq_withDensity]; rfl
  have hval : exponentialPDFReal 1 0 *
      Real.sqrt (variance id (volume.withDensity fun x ↦
        ENNReal.ofReal (exponentialPDFReal 1 x))) = 1 := by
    rw [hmeas, TauCeti.Probability.variance_id_expMeasure zero_lt_one, hexp_eq 0]; simp
  exact ⟨hnn, hint, hone, hlc, hmode, hval⟩

/-- There exists an asymmetric log-concave probability density with mode `m` whose product
`f m * √Var` strictly exceeds the symmetric sharp constant `1 / √2`. -/
theorem exists_logConcave_mode_mul_sqrt_variance_gt_inv_sqrt_two :
    ∃ (f : ℝ → ℝ) (m : ℝ),
      (∀ x, 0 ≤ f x) ∧ Integrable f volume ∧ (∫ x, f x = 1) ∧
        TauCeti.LogConcave (fun x ↦ ENNReal.ofReal (f x)) ∧ (∀ x, f x ≤ f m) ∧
        1 / Real.sqrt 2 <
          f m * Real.sqrt (variance id (volume.withDensity fun x ↦ ENNReal.ofReal (f x))) := by
  rcases exponentialPDFReal_one_mode_mul_sqrt_variance with ⟨hnn, hint, hone, hlc, hmode, hval⟩
  refine ⟨exponentialPDFReal 1, 0, hnn, hint, hone, hlc, hmode, ?_⟩
  rw [hval, div_lt_one (Real.sqrt_pos.mpr (by norm_num))]
  exact Real.lt_sqrt_of_sq_lt (by norm_num)

end ProbabilityTheory
