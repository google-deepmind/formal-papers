/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chunqing Liu, Chuyu Liu
-/
module

public import PaperLib.Analysis.Complex.UnivalentDistortion.Distortion
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
public import Mathlib.Analysis.Complex.JensenFormula

/-!
# Small boundary values on each of two outer arcs

A bounded clipping of the harmonic logarithm of the zero-free normalized quotient controls
the boundary integral. The constant 100 suffices for the quantitative extension.

This is a supporting module for L. V. Kovalev, *Sharp distortion growth for bilipschitz
extension of planar maps*, Conform. Geom. Dyn. **16** (2012), 124–131, Theorem 1.2
(doi:10.1090/s1088-4173-2012-00243-3).
-/

public section

open Set Filter Topology Metric Complex MeasureTheory
open scoped Interval

namespace PaperLib.EuclideanSpace.KovalevLine

private noncomputable def schlichtQuotient (f : ℂ → ℂ) (w : ℂ) : ℂ :=
  if w = 0 then 1 else f w / w

private lemma schlichtQuotient_analyticAt {f : ℂ → ℂ} (hf : IsSchlicht f)
    {w : ℂ} (hw : w ∈ ball 0 1) : AnalyticAt ℂ (schlichtQuotient f) w := by
  have hfa : ∀ v ∈ ball (0 : ℂ) 1, AnalyticAt ℂ f v :=
    fun v hv ↦ hf.differentiableOn.analyticAt (isOpen_ball.mem_nhds hv)
  rcases eq_or_ne w 0 with rfl|hw0
  · have h0 := hfa 0 (mem_ball_self one_pos)
    have hder : deriv f 0 ≠ 0 := by simp [hf.deriv_zero]
    have hord := h0.analyticOrderAt_eq_one_of_zero_deriv_ne_zero hf.map_zero hder
    obtain ⟨k, hk, _, hfK⟩ :=
      (h0.analyticOrderAt_eq_natCast (n := 1)).mp (by simpa using hord)
    have hfK' : f =ᶠ[𝓝 0] fun t ↦ t * k t := by
      filter_upwards [hfK] with v hv
      simpa [sub_zero, pow_one, smul_eq_mul] using hv
    have hk0 : k 0 = 1 := by
      have h := hfK'.deriv_eq
      rw [hf.deriv_zero] at h
      have hid : DifferentiableAt ℂ (fun t : ℂ ↦ t) 0 := differentiableAt_id
      have hd : deriv (fun t : ℂ ↦ t * k t) 0 = k 0 := by
        rw [deriv_fun_mul hid hk.differentiableAt]
        simp
      exact (h.trans hd).symm
    refine hk.congr ?_
    filter_upwards [hfK'] with v hv
    by_cases h : v = 0
    · simp [schlichtQuotient, h, hk0]
    · rw [schlichtQuotient, ite_eq_right h, hv]
      field_simp [h]
  · have hh : (fun t : ℂ ↦ f t / t) =ᶠ[𝓝 w] schlichtQuotient f := by
      filter_upwards [isOpen_ne.mem_nhds hw0] with v hv
      simp [schlichtQuotient, hv]
    exact ((hfa w hw).div analyticAt_id hw0).congr hh

private lemma schlichtQuotient_lower {f : ℂ → ℂ} (hf : IsSchlicht f)
    {w : ℂ} (hw : w ∈ ball 0 1) : (1 : ℝ) / 4 ≤ ‖schlichtQuotient f w‖ := by
  rcases eq_or_ne w 0 with rfl|hw0
  · norm_num [schlichtQuotient]
  have hr : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  have hr' : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  have hh := (norm_bounds_of_isSchlicht hf hw).1
  rw [schlichtQuotient, ite_eq_right hw0, norm_div]
  apply (le_div_iff₀ hr).2
  refine le_trans ?_ hh
  apply (le_div_iff₀ (by positivity : 0 < (1 + ‖w‖) ^ 2)).2
  have hsum : 1 + ‖w‖ ≤ 2 := by linarith only [hr']
  have hsq : (1 + ‖w‖) ^ 2 ≤ 4 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hsum)
      (show 0 ≤ 2 + (1 + ‖w‖) by positivity)]
  nlinarith only [mul_nonneg (sub_nonneg.mpr hsq) hr.le]

private noncomputable def clippedLog (t : ℝ) : ℝ := Real.log (max (1 / 4) (min 100 t))

private lemma continuous_clippedLog : Continuous clippedLog := by
  unfold clippedLog
  exact ((continuous_const.max (continuous_const.min continuous_id))).log
    (fun t ↦ ne_of_gt ((by norm_num : (0 : ℝ) < 1 / 4).trans_le (le_max_left _ _)))

private lemma clippedLog_bounds (t : ℝ) :
    -Real.log 4 ≤ clippedLog t ∧ clippedLog t ≤ Real.log 100 := by
  have hpos : (0 : ℝ) < max (1 / 4) (min 100 t) :=
    (by norm_num : (0 : ℝ) < 1 / 4).trans_le (le_max_left _ _)
  constructor
  · have h := Real.log_le_log (by norm_num : (0 : ℝ) < 1 / 4) (le_max_left _ (min 100 t))
    have he : Real.log ((1 : ℝ) / 4) = -Real.log 4 := by
      rw [show (1 : ℝ) / 4 = 4⁻¹ by norm_num, Real.log_inv]
    rw [he] at h
    exact h
  · exact Real.log_le_log hpos
      (max_le (by norm_num) (min_le_left _ _))

private lemma clippedLog_le_log {t : ℝ} (ht : (1 : ℝ) / 4 ≤ t) :
    clippedLog t ≤ Real.log t :=
  Real.log_le_log ((by norm_num : (0 : ℝ) < 1 / 4).trans_le (le_max_left _ _))
    (max_le ht (min_le_right _ _))

private lemma clippedLog_eq_high {t : ℝ} (ht : 100 ≤ t) :
    clippedLog t = Real.log 100 := by
  unfold clippedLog
  rw [min_eq_left ht, max_eq_right (by norm_num : (1 : ℝ) / 4 ≤ 100)]

private lemma circleMap_one_ne_one {θ : ℝ} (hθ : θ ∈ Ioo 0 (2 * Real.pi)) :
    circleMap (0 : ℂ) 1 θ ≠ 1 := by
  intro h
  have he : Complex.exp ((θ : ℂ) * I) = 1 := by
    simpa [circleMap_zero] using h
  have him : 0 ≤ ((θ : ℂ) * I).im := by
    simpa using hθ.1.le
  obtain ⟨n, hn⟩ := (Complex.exp_eq_one_iff_of_im_nonneg him).mp he
  have hreal : θ = (n : ℝ) * (2 * Real.pi) := by
    simpa [Complex.mul_im, Complex.mul_re] using congrArg Complex.im hn
  by_cases hn0 : n = 0
  · have ht0 : θ = 0 := by simpa only [hn0, Nat.cast_zero, zero_mul] using hreal
    exact hθ.1.ne' ht0
  · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
    have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    have hle := mul_le_mul_of_nonneg_right hnR Real.two_pi_pos.le
    rw [one_mul, ← hreal] at hle
    exact (not_le_of_gt hθ.2) hle

private lemma schlicht_radial_sequence :
    let r : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2)
    (∀ n, 0 < r n ∧ r n < 1) ∧ Tendsto r atTop (𝓝 1) := by
  let r : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2)
  have hr (n : ℕ) : 0 < r n ∧ r n < 1 := by
    dsimp [r]
    constructor
    · have h : 1 / ((n : ℝ) + 2) < 1 := by
        apply (div_lt_iff₀ (by positivity : 0 < (n : ℝ) + 2)).2
        linarith [Nat.cast_nonneg (α := ℝ) n]
      linarith
    · linarith [show 0 < 1 / ((n : ℝ) + 2) by positivity]
  have hrLim : Tendsto r atTop (𝓝 1) := by
    have ht := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
      (tendsto_add_atTop_nat 1)
    have ht' : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) := by
      convert ht using 1
      funext n
      simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
      ring
    have hc : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    simpa [r] using hc.sub ht'
  exact ⟨hr, hrLim⟩

private lemma clippedLog_radial_limit {f : ℂ → ℂ} {r : ℕ → ℝ}
    (hfC : ContinuousOn f (closedBall 0 1 \ {1}))
    (hr : ∀ n, 0 < r n ∧ r n < 1) (hrLim : Tendsto r atTop (𝓝 1))
    (θ : ℝ) (hθ : θ ∈ Ioo 0 (2 * Real.pi)) :
    Tendsto (fun n ↦ clippedLog ‖schlichtQuotient f (circleMap 0 (r n) θ)‖)
      atTop (𝓝 (clippedLog ‖f (circleMap 0 1 θ)‖)) := by
  let q := schlichtQuotient f
  have hmem (n : ℕ) (θ : ℝ) : circleMap (0 : ℂ) (r n) θ ∈ ball 0 1 := by
    rw [mem_ball_zero_iff, norm_circleMap_zero, abs_of_pos (hr n).1]
    exact (hr n).2
  let w := circleMap (0 : ℂ) 1 θ
  have hw1 : w ≠ 1 := circleMap_one_ne_one hθ
  have hwN : ‖w‖ = 1 := by simp [w]
  have hw0 : w ≠ 0 := by intro h; simp [h] at hwN
  have hw : w ∈ closedBall 0 1 \ {1} := ⟨mem_closedBall_zero_iff.mpr hwN.le, hw1⟩
  have hLim : Tendsto (fun n ↦ circleMap (0 : ℂ) (r n) θ) atTop (𝓝 w) :=
    (show Continuous (fun R : ℝ ↦ circleMap (0 : ℂ) R θ) from by
      unfold circleMap; fun_prop).continuousAt.tendsto.comp hrLim
  have hWithin : Tendsto (fun n ↦ circleMap (0 : ℂ) (r n) θ) atTop
      (𝓝[closedBall 0 1 \ {1}] w) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨hLim, Eventually.of_forall fun n ↦ ⟨ball_subset_closedBall (hmem n θ), ?_⟩⟩
    intro h
    have he : circleMap (0 : ℂ) (r n) θ = 1 := mem_singleton_iff.mp h
    have hh := hmem n θ
    rw [he, mem_ball_zero_iff, norm_one] at hh
    exact (lt_irrefl 1) hh
  have hfLim := (hfC w hw).tendsto.comp hWithin
  have hqLim : Tendsto (fun n ↦ q (circleMap 0 (r n) θ)) atTop (𝓝 (f w / w)) := by
    have hh := hfLim.div hLim hw0
    convert hh using 1
    funext n
    have hn : circleMap (0 : ℂ) (r n) θ ≠ 0 := by
      intro h
      have hh := norm_circleMap_zero (r n) θ
      simp [h, abs_of_pos (hr n).1] at hh
      exact (hr n).1.ne' hh.symm
    simp [q, schlichtQuotient, hn]
  have h := continuous_clippedLog.continuousAt.tendsto.comp hqLim.norm
  rw [norm_div, hwN, div_one] at h
  exact h

private lemma clippedLog_radial_integral_nonpos {f : ℂ → ℂ} (hf : IsSchlicht f)
    {r : ℝ} (hr : 0 < r) (hr' : r < 1) :
    (∫ θ, clippedLog ‖schlichtQuotient f (circleMap 0 r θ)‖
      ∂(volume.restrict (Ioo (0 : ℝ) (2 * Real.pi)))) ≤ 0 := by
  let T := 2 * Real.pi
  let μ : Measure ℝ := volume.restrict (Ioo 0 T)
  let q := schlichtQuotient f
  let F : ℝ → ℝ := fun θ ↦ clippedLog ‖q (circleMap 0 r θ)‖
  have hT : 0 < T := Real.two_pi_pos
  have hmem (θ : ℝ) : circleMap (0 : ℂ) r θ ∈ ball 0 1 := by
    rw [mem_ball_zero_iff, norm_circleMap_zero, abs_of_pos hr]
    exact hr'
  have hqA : AnalyticOnNhd ℂ q (ball 0 1) :=
    fun _ hw ↦ schlichtQuotient_analyticAt hf hw
  have hqc : Continuous (fun θ ↦ q (circleMap 0 r θ)) :=
    hqA.continuousOn.comp_continuous (continuous_circleMap 0 r) hmem
  have hFint : Integrable F μ := by
    change IntegrableOn F (Ioo 0 T) volume
    exact (continuous_clippedLog.comp hqc.norm).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hlogC : Continuous (fun θ ↦ Real.log ‖q (circleMap 0 r θ)‖) :=
    hqc.norm.log (fun θ ↦ ne_of_gt
      ((by norm_num : (0 : ℝ) < 1 / 4).trans_le (schlichtQuotient_lower hf (hmem θ))))
  have ha : AnalyticOnNhd ℂ q (closedBall 0 |r|) :=
    hqA.mono (closedBall_subset_ball (by rw [abs_of_pos hr]; exact hr'))
  have hq0 : q 0 = 1 := by simp [q, schlichtQuotient]
  have hMean := ha.circleAverage_log_norm_of_ne_zero (fun v hv ↦
    norm_pos_iff.mp ((by norm_num : (0 : ℝ) < 1 / 4).trans_le
        (schlichtQuotient_lower hf
          (closedBall_subset_ball (by rw [abs_of_pos hr]; exact hr') hv))))
  rw [hq0, norm_one, Real.log_one, Real.circleAverage_def, smul_eq_mul,
    intervalIntegral.integral_of_le hT.le, integral_Ioc_eq_integral_Ioo] at hMean
  have hMean' : (∫ θ, Real.log ‖q (circleMap 0 r θ)‖ ∂μ) = 0 :=
    (mul_eq_zero.mp hMean).resolve_left (inv_ne_zero hT.ne')
  have hi : Integrable (fun θ ↦ Real.log ‖q (circleMap 0 r θ)‖) μ :=
    hlogC.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  change (∫ θ, F θ ∂μ) ≤ 0
  calc
    _ ≤ ∫ θ, Real.log ‖q (circleMap 0 r θ)‖ ∂μ :=
      integral_mono hFint hi (fun θ ↦ clippedLog_le_log (schlichtQuotient_lower hf (hmem θ)))
    _ = 0 := hMean'

private lemma clippedLog_boundary_integral_nonpos {f : ℂ → ℂ} (hf : IsSchlicht f)
    (hfC : ContinuousOn f (closedBall 0 1 \ {1})) :
    let G : ℝ → ℝ := fun θ ↦ clippedLog ‖f (circleMap 0 1 θ)‖
    let μ : Measure ℝ := volume.restrict (Ioo (0 : ℝ) (2 * Real.pi))
    Integrable G μ ∧ (∫ θ, G θ ∂μ) ≤ 0 := by
  let T := 2 * Real.pi
  let S := Ioo (0 : ℝ) T
  let μ : Measure ℝ := volume.restrict S
  let q := schlichtQuotient f
  let r : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2)
  obtain ⟨hr, hrLim⟩ := schlicht_radial_sequence
  let F : ℕ → ℝ → ℝ := fun n θ ↦ clippedLog ‖q (circleMap 0 (r n) θ)‖
  let G : ℝ → ℝ := fun θ ↦ clippedLog ‖f (circleMap 0 1 θ)‖
  have hmem (n : ℕ) (θ : ℝ) : circleMap (0 : ℂ) (r n) θ ∈ ball 0 1 := by
    rw [mem_ball_zero_iff, norm_circleMap_zero, abs_of_pos (hr n).1]
    exact (hr n).2
  have hqA : AnalyticOnNhd ℂ q (ball 0 1) :=
    fun _ hw ↦ schlichtQuotient_analyticAt hf hw
  have hqC : ContinuousOn q (ball 0 1) := hqA.continuousOn
  have hqc (n : ℕ) :
      Continuous (fun θ ↦ q (circleMap 0 (r n) θ)) :=
    hqC.comp_continuous (continuous_circleMap 0 (r n)) (hmem n)
  have hFC (n : ℕ) : Continuous (F n) := continuous_clippedLog.comp (hqc n).norm
  have hbound (v : ℝ) : ‖clippedLog v‖ ≤ Real.log 100 + Real.log 4 := by
    rw [Real.norm_eq_abs, abs_le]
    have h := clippedLog_bounds v
    have h1 := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)
    have h2 := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 100)
    constructor <;> linarith
  let K := Real.log 100 + Real.log 4
  have hConst (c : ℝ) : Integrable (fun _ : ℝ ↦ c) μ := by
    change IntegrableOn (fun _ : ℝ ↦ c) (Ioo 0 T) volume
    exact (continuous_const.integrableOn_Icc : IntegrableOn (fun _ : ℝ ↦ c)
      (Icc 0 T) volume).mono_set Ioo_subset_Icc_self
  have hKi : Integrable (fun _ : ℝ ↦ K) μ := hConst K
  have hlim := clippedLog_radial_limit hfC hr hrLim
  have hae : ∀ᵐ θ ∂μ, Tendsto (fun n ↦ F n θ) atTop (𝓝 (G θ)) :=
    (ae_restrict_iff' measurableSet_Ioo).mpr
      (Eventually.of_forall fun θ hθ ↦ hlim θ hθ)
  have hGl := aestronglyMeasurable_of_tendsto_ae atTop
    (fun n ↦ (hFC n).aestronglyMeasurable) hae
  have hGint : Integrable G μ := hKi.mono' hGl (Eventually.of_forall fun θ ↦ hbound _)
  have hDC := tendsto_integral_of_dominated_convergence (μ := μ) (fun _ ↦ K)
    (fun n ↦ (hFC n).aestronglyMeasurable) hKi
    (fun n ↦ Eventually.of_forall fun θ ↦ hbound _) hae
  exact ⟨hGint, le_of_tendsto' hDC
    (fun n ↦ clippedLog_radial_integral_nonpos hf (hr n).1 (hr n).2)⟩

private lemma three_log_four_lt_log_hundred : 3 * Real.log 4 < Real.log 100 := by
  have he : Real.log (4 ^ 3 : ℝ) = 3 * Real.log 4 := by
    simpa only [Nat.cast_ofNat] using (Real.log_pow (4 : ℝ) 3)
  rw [← he]
  exact Real.log_lt_log (by norm_num) (by norm_num)

/-- Every angular interval of length pi/2 in the finite boundary of a
normalized schlicht function contains an image point of norm at most 100. -/
theorem schlicht_exists_small_boundary_point
    {f : ℂ → ℂ} (hf : IsSchlicht f)
    (hfC : ContinuousOn f (closedBall 0 1 \ {1}))
    {A B : ℝ} (hA : 0 ≤ A) (hB : B ≤ 2 * Real.pi) (hAB : B - A = Real.pi / 2) :
    ∃ θ ∈ Ioo A B, ‖f (circleMap 0 1 θ)‖ ≤ 100 := by
  let T := 2 * Real.pi
  let S := Ioo (0 : ℝ) T
  let U := Ioo A B
  let μ : Measure ℝ := volume.restrict S
  let G : ℝ → ℝ := fun θ ↦ clippedLog ‖f (circleMap 0 1 θ)‖
  have hT : 0 < T := Real.two_pi_pos
  have hU : U ⊆ S := fun _ h ↦ ⟨lt_of_le_of_lt hA h.1, h.2.trans_le hB⟩
  obtain ⟨hGint, hGle⟩ := clippedLog_boundary_integral_nonpos hf hfC
  have hConst (c : ℝ) : Integrable (fun _ : ℝ ↦ c) μ := by
    change IntegrableOn (fun _ : ℝ ↦ c) (Ioo 0 T) volume
    exact (continuous_const.integrableOn_Icc : IntegrableOn (fun _ : ℝ ↦ c)
      (Icc 0 T) volume).mono_set Ioo_subset_Icc_self
  by_contra! hbad
  let low := -Real.log 4
  let high := Real.log 100
  let H : ℝ → ℝ := fun θ ↦ U.indicator (fun _ ↦ high - low) θ + low
  have hHInt : Integrable H μ := by
    have h1 : Integrable (fun _ : ℝ ↦ high - low) μ := hConst (high - low)
    have h2 : Integrable (fun _ : ℝ ↦ low) μ := hConst low
    exact (h1.indicator measurableSet_Ioo).add h2
  have hHG : ∀ θ, H θ ≤ G θ := by
    intro θ
    by_cases hθ : θ ∈ U
    · have hh := clippedLog_eq_high (le_of_lt (hbad θ hθ))
      simp [H, G, Set.indicator_of_mem hθ, low, high, hh]
    · simpa [H, G, Set.indicator_of_notMem hθ, low] using (clippedLog_bounds _).1
  have hHle := (integral_mono hHInt hGint hHG).trans hGle
  have hUint : μ.real U = B - A := by
    change ((volume.restrict S) U).toReal = B - A
    rw [Measure.restrict_apply measurableSet_Ioo,
      inter_eq_left.mpr hU, Real.volume_Ioo, ENNReal.toReal_ofReal]
    linarith [Real.pi_pos]
  have hSint : μ.real univ = T := by
    change ((volume.restrict S) univ).toReal = T
    rw [Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero,
      ENNReal.toReal_ofReal hT.le]
  have hHcomp : (∫ θ, H θ ∂μ) = (B - A) * (high - low) + T * low := by
    unfold H
    rw [integral_add]
    · rw [integral_indicator_const _ measurableSet_Ioo, integral_const, hUint, hSint]
      simp
    · exact (hConst (high - low)).indicator measurableSet_Ioo
    · exact hConst low
  rw [hHcomp, hAB] at hHle
  have hstrict := three_log_four_lt_log_hundred
  dsimp [T, low, high] at hHle
  nlinarith only [hHle, mul_pos Real.pi_pos (sub_pos.mpr hstrict)]

end PaperLib.EuclideanSpace.KovalevLine
