module

public import PaperLib.Probability.CentralLimitTheorem.FejerEsseen.Parseval
public import Mathlib.Probability.Distributions.Gaussian.Real

import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Spatial De-Smoothing and Esseen's Fourier-Analytic Smoothing Inequality

This module establishes spatial slope-and-monotonicity de-smoothing for the real-line Fejér–sinc
kernel, conjugate-symmetry equivalences between `[-T, T]`, `[0, T]`, `(0, T]`, and `0..T` Fourier
integrals, Esseen's two-measure, Gaussian, and standard normal smoothing inequalities, and a
non-vacuity witness for the Gaussian smoothing bound.

## Main declarations

* `ProbabilityTheory.integrable_sub_mul_fejerSincKernel` and
  `ProbabilityTheory.abs_sub_le_of_fejerSincKernel_conv_le`: spatial slope-and-monotonicity
  de-smoothing bound `|F x - G x| ≤ 2 * B + 24 * M / (π * T)`.
* `ProbabilityTheory.integrableOn_Icc_charFun_sub_div_abs_iff_Icc`,
  `ProbabilityTheory.integrableOn_Icc_charFun_sub_div_abs_iff_Ioc`,
  `ProbabilityTheory.integrableOn_Icc_charFun_sub_div_abs_iff_intervalIntegrable`,
  `ProbabilityTheory.setIntegral_Icc_charFun_sub_div_abs_eq_Icc`,
  `ProbabilityTheory.setIntegral_Icc_charFun_sub_div_abs_eq_Ioc`, and
  `ProbabilityTheory.setIntegral_Icc_charFun_sub_div_abs_eq_intervalIntegral`: conjugate-symmetry
  integrability and integral equivalences on `[-T, T]`, `[0, T]`, `(0, T]`, and `0..T`.
* `ProbabilityTheory.abs_cdf_sub_cdf_le_of_integrableOn_Icc`,
  `ProbabilityTheory.abs_cdf_sub_cdf_le_of_integrableOn_Ioc`,
  `ProbabilityTheory.abs_cdf_sub_cdf_le_of_intervalIntegrable`,
  `ProbabilityTheory.abs_cdf_sub_cdf_gaussianReal_le_of_Icc`,
  `ProbabilityTheory.abs_cdf_sub_cdf_gaussianReal_le`,
  `ProbabilityTheory.abs_cdf_sub_cdf_gaussianReal_le_cexp`,
  `ProbabilityTheory.abs_cdf_sub_cdf_gaussianReal_zero_one_le`,
  `ProbabilityTheory.abs_cdf_sub_cdf_gaussianReal_zero_one_le_interval`, and
  `ProbabilityTheory.active_witness_esseen_gaussianReal`: Esseen's two-measure, Gaussian, and
  standard normal smoothing inequalities and active non-vacuity witness.

## References

* Marcus Michelen, Julian Sahasrabudhe, *Anti-concentration of random variables from zero-free
  regions*, arXiv:2102.07699 (2021) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory Real Set
open scoped NNReal

namespace ProbabilityTheory

/-! ### Spatial De-Smoothing and Esseen's Fourier-Analytic Smoothing Inequality -/

/-- If `F` is monotone, `G` is Lipschitz, and `|F u - G u| ≤ η₀`, then
`y ↦ (F (w - y) - G (w - y)) * fejerSincKernel T y` is Lebesgue integrable on `ℝ`. -/
theorem integrable_sub_mul_fejerSincKernel {F G : ℝ → ℝ} {η₀ : ℝ} {K : ℝ≥0} (hF : Monotone F)
    (hbnd : ∀ u : ℝ, |F u - G u| ≤ η₀) (hG : LipschitzWith K G) (T w : ℝ) :
    Integrable (fun y : ℝ ↦ (F (w - y) - G (w - y)) * fejerSincKernel T y) := by
  refine ((integrable_fejerSincKernel T).norm.const_mul η₀).mono'
    ((((hF.measurable.comp (measurable_const.sub measurable_id)).sub
      (hG.continuous.measurable.comp (measurable_const.sub measurable_id))).aestronglyMeasurable
      ).mul (continuous_fejerSincKernel T).aestronglyMeasurable) (ae_of_all _ fun y ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
  exact mul_le_mul (hbnd (w - y)) le_rfl (abs_nonneg _) ((abs_nonneg _).trans (hbnd 0))

/-- Spatial slope-and-monotonicity de-smoothing: if `F : ℝ → ℝ` is monotone nondecreasing,
`|F u - G u| ≤ η₀`, `|G u - G v| ≤ M * |u - v|` with `0 ≤ M`, and
`|∫ y, (F (w - y) - G (w - y)) * fejerSincKernel T y| ≤ B` for all `w : ℝ` with `0 < T` and
`0 ≤ B`, then `|F x - G x| ≤ 2 * B + 24 * M / (π * T)` for every `x : ℝ`. -/
theorem abs_sub_le_of_fejerSincKernel_conv_le {F G : ℝ → ℝ} {η₀ M T B : ℝ} (hF : Monotone F)
    (hbnd : ∀ u : ℝ, |F u - G u| ≤ η₀) (hM : 0 ≤ M)
    (hG : ∀ u v : ℝ, |G u - G v| ≤ M * |u - v|) (hT : 0 < T) (hB : 0 ≤ B)
    (hconv : ∀ w : ℝ, |∫ y : ℝ, (F (w - y) - G (w - y)) * fejerSincKernel T y| ≤ B) (x : ℝ) :
    |F x - G x| ≤ 2 * B + 24 * M / (Real.pi * T) := by
  have hG_lip : LipschitzWith M.toNNReal G :=
    lipschitzWith_iff_dist_le_mul.mpr fun u v ↦ by
      rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal M hM]
      exact hG u v
  let S : Set ℝ := Set.range fun u : ℝ ↦ |F u - G u|
  have hS_ne : S.Nonempty := ⟨|F 0 - G 0|, 0, rfl⟩
  have hS_bdd : BddAbove S := ⟨η₀, by rintro _ ⟨u, rfl⟩; exact hbnd u⟩
  let η : ℝ := sSup S
  have hle_η : ∀ u : ℝ, |F u - G u| ≤ η := fun u ↦ le_csSup hS_bdd ⟨u, rfl⟩
  have hη_nn : 0 ≤ η := (abs_nonneg _).trans (hle_η 0)
  suffices hmain : η ≤ 2 * B + 24 * M / (Real.pi * T) from (hle_η x).trans hmain
  rcases hη_nn.eq_or_lt with hη0 | hη_pos
  · rw [← hη0]; positivity
  have hstep : ∀ {s : ℝ}, 0 < s → ∫ y in {y : ℝ | s < |y|}, fejerSincKernel T y < 1 →
      η * (1 - ∫ y in {y : ℝ | s < |y|}, fejerSincKernel T y) ≤
        B + M * s * (1 - ∫ y in {y : ℝ | s < |y|}, fejerSincKernel T y) +
          η * ∫ y in {y : ℝ | s < |y|}, fejerSincKernel T y := by
    intro s hs hq1
    set q : ℝ := ∫ y in {y : ℝ | s < |y|}, fejerSincKernel T y
    have hk_int := integrable_fejerSincKernel T
    have hk_nn := fejerSincKernel_nonneg hT.le
    have hcompl : (Set.Icc (-s) s)ᶜ = {y : ℝ | s < |y|} := by
      ext y; simp only [Set.mem_compl_iff, Set.mem_Icc, Set.mem_ofPred_eq, ← abs_le, not_le]
    have hIcc_mass : ∫ y in Set.Icc (-s) s, fejerSincKernel T y = 1 - q := by
      have hadd := integral_add_compl (s := Set.Icc (-s) s) measurableSet_Icc hk_int
      rw [hcompl, integral_fejerSincKernel hT] at hadd; linarith
    have hy_zero : ∫ y in Set.Icc (-s) s, y * fejerSincKernel T y = 0 := by
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : -s ≤ s)]
      have hneg := intervalIntegral.integral_comp_neg (fun y : ℝ ↦ y * fejerSincKernel T y)
        (a := -s) (b := s)
      simp only [neg_neg, fejerSincKernel_neg_right, neg_mul] at hneg
      rw [intervalIntegral.integral_neg] at hneg; linarith
    have hlin_int : IntegrableOn (fun y : ℝ ↦ y * fejerSincKernel T y) (Set.Icc (-s) s) :=
      ((continuous_id.mul (continuous_fejerSincKernel T)).continuousOn).integrableOn_Icc
    have haff_int : ∀ c : ℝ,
        IntegrableOn (fun y : ℝ ↦ (c + M * y) * fejerSincKernel T y) (Set.Icc (-s) s) := fun c ↦
      IntegrableOn.congr_fun ((hk_int.integrableOn.const_mul c).add (hlin_int.const_mul M))
        (fun _ _ ↦ by dsimp only [Pi.add_apply]; ring) measurableSet_Icc
    have hlin_eval : ∀ c : ℝ,
        ∫ y in Set.Icc (-s) s, (c + M * y) * fejerSincKernel T y = c * (1 - q) := fun c ↦ by
      simp_rw [add_mul, mul_assoc]
      rw [integral_add (hk_int.integrableOn.const_mul c) (hlin_int.const_mul M),
        integral_const_mul, integral_const_mul, hIcc_mass, hy_zero, mul_zero, add_zero]
    have htail_le : ∀ w : ℝ,
        |∫ y in {y : ℝ | s < |y|}, (F (w - y) - G (w - y)) * fejerSincKernel T y| ≤ η * q :=
      fun w ↦ by
        rw [← Real.norm_eq_abs]
        refine (norm_integral_le_integral_norm _).trans ?_
        rw [← integral_const_mul]
        exact setIntegral_mono_on
          (integrable_sub_mul_fejerSincKernel hF hbnd hG_lip T w).integrableOn.norm
          (hk_int.integrableOn.const_mul η) (hcompl ▸ measurableSet_Icc.compl) fun y _ ↦ by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hk_nn y)]
            exact mul_le_mul_of_nonneg_right (hle_η (w - y)) (hk_nn y)
    have hsplit : ∀ w : ℝ, ∫ y : ℝ, (F (w - y) - G (w - y)) * fejerSincKernel T y =
        (∫ y in Set.Icc (-s) s, (F (w - y) - G (w - y)) * fejerSincKernel T y) +
          ∫ y in {y : ℝ | s < |y|}, (F (w - y) - G (w - y)) * fejerSincKernel T y := fun w ↦ by
      have h := integral_add_compl (s := Set.Icc (-s) s) measurableSet_Icc
        (integrable_sub_mul_fejerSincKernel hF hbnd hG_lip T w)
      rwa [hcompl, eq_comm] at h
    have hpt : ∀ x₀ : ℝ, |F x₀ - G x₀| * (1 - q) ≤ B + M * s * (1 - q) + η * q := fun x₀ ↦ by
      rcases le_or_gt 0 (F x₀ - G x₀) with hΔ | hΔ
      · let w : ℝ := x₀ + s
        have hm := setIntegral_mono_on (haff_int (F x₀ - G x₀ - M * s))
          (integrable_sub_mul_fejerSincKernel hF hbnd hG_lip T w).integrableOn measurableSet_Icc
          fun y hy ↦ mul_le_mul_of_nonneg_right (by
            have hFx : F x₀ ≤ F (w - y) := hF (by simp only [w]; linarith [hy.2])
            have hGx : G (w - y) - G x₀ ≤ M * (s - y) := (le_abs_self _).trans ((hG (w - y) x₀
              ).trans_eq (by rw [show w - y - x₀ = s - y by simp only [w]; ring,
                abs_of_nonneg (by linarith [hy.2] : 0 ≤ s - y)]))
            linarith) (hk_nn y)
        rw [hlin_eval (F x₀ - G x₀ - M * s)] at hm
        rw [abs_of_nonneg hΔ]
        linarith [hsplit w, (le_abs_self _).trans (hconv w), neg_le_of_abs_le (htail_le w)]
      · let w : ℝ := x₀ - s
        have hm := setIntegral_mono_on
          (integrable_sub_mul_fejerSincKernel hF hbnd hG_lip T w).integrableOn
          (haff_int (F x₀ - G x₀ + M * s)) measurableSet_Icc
          fun y hy ↦ mul_le_mul_of_nonneg_right (by
            have hFx : F (w - y) ≤ F x₀ := hF (by simp only [w]; linarith [hy.1])
            have hGx : G x₀ - G (w - y) ≤ M * (s + y) := (le_abs_self _).trans ((hG x₀ (w - y)
              ).trans_eq (by rw [show x₀ - (w - y) = s + y by simp only [w]; ring,
                abs_of_nonneg (by linarith [hy.1] : 0 ≤ s + y)]))
            linarith) (hk_nn y)
        rw [hlin_eval (F x₀ - G x₀ + M * s)] at hm
        rw [abs_of_neg hΔ]
        linarith [hsplit w, neg_le_of_abs_le (hconv w), (le_abs_self _).trans (htail_le w)]
    have hpos1q : 0 < 1 - q := sub_pos.mpr hq1
    rw [← le_div_iff₀ hpos1q]
    exact csSup_le hS_ne (by rintro _ ⟨x₀, rfl⟩; exact (le_div_iff₀ hpos1q).mpr (hpt x₀))
  rcases hM.eq_or_lt with rfl | hM_pos
  · let s : ℝ := 16 / (Real.pi * T)
    have hs : 0 < s := by positivity
    set q : ℝ := ∫ y in {y : ℝ | s < |y|}, fejerSincKernel T y with hq_def
    have hq : q ≤ 1 / 4 := (setIntegral_abs_gt_fejerSincKernel_le hT hs).trans_eq
      (by simp only [s]; field_simp; ring)
    have hm := hstep hs (by linarith)
    rw [← hq_def] at hm
    have h0 : 24 * (0 : ℝ) / (Real.pi * T) = 0 := by ring
    linarith [mul_le_mul_of_nonneg_left hq hη_nn]
  · let s : ℝ := η / (2 * M)
    have hs : 0 < s := by positivity
    set q : ℝ := ∫ y in {y : ℝ | s < |y|}, fejerSincKernel T y
    have hηq : η * q ≤ 8 * M / (Real.pi * T) :=
      (mul_le_mul_of_nonneg_left (setIntegral_abs_gt_fejerSincKernel_le hT hs) hη_nn).trans_eq
        (by simp only [s]; field_simp [hη_pos.ne', hM_pos.ne']; ring)
    have hMT : 0 ≤ M / (Real.pi * T) := by positivity
    have hsplit_div : 24 * M / (Real.pi * T) = 24 * (M / (Real.pi * T)) := by ring
    have hηq' : η * q ≤ 8 * (M / (Real.pi * T)) := hηq.trans_eq (by ring)
    rcases le_or_gt 1 q with hq1 | hq1
    · linarith [le_mul_of_one_le_right hη_nn hq1]
    · have hm := hstep hs hq1
      rw [show M * s = η / 2 by simp only [s]; field_simp] at hm
      linarith

private lemma norm_charFun_sub_div_abs_neg (μ ν : Measure ℝ) (t : ℝ) :
    ‖charFun μ (-t) - charFun ν (-t)‖ / |-t| = ‖charFun μ t - charFun ν t‖ / |t| := by
  rw [charFun_neg, charFun_neg, ← map_sub, RCLike.norm_conj, abs_neg]

/-- By conjugate symmetry `charFun ρ (-t) = conj (charFun ρ t)`, integrability of
`t ↦ ‖charFun μ t - charFun ν t‖ / |t|` on `[-T, T]` (`0 ≤ T`) is equivalent to integrability of
`t ↦ ‖charFun μ t - charFun ν t‖ / t` on `[0, T]`. -/
theorem integrableOn_Icc_charFun_sub_div_abs_iff_Icc (μ ν : Measure ℝ) {T : ℝ} (hT : 0 ≤ T) :
    IntegrableOn (fun t : ℝ ↦ ‖charFun μ t - charFun ν t‖ / |t|) (Set.Icc (-T) T) ↔
      IntegrableOn (fun t : ℝ ↦ ‖charFun μ t - charFun ν t‖ / t) (Set.Icc 0 T) := by
  let f : ℝ → ℝ := fun t ↦ ‖charFun μ t - charFun ν t‖ / |t|
  have hfg : IntegrableOn f (Set.Icc 0 T) ↔
      IntegrableOn (fun t : ℝ ↦ ‖charFun μ t - charFun ν t‖ / t) (Set.Icc 0 T) := by
    rw [integrableOn_Icc_iff_integrableOn_Ioc, integrableOn_Icc_iff_integrableOn_Ioc]
    exact integrableOn_congr_fun (fun t ht ↦ by simp only [f, abs_of_pos ht.1]) measurableSet_Ioc
  refine ⟨fun h ↦ hfg.mp (h.mono_set (Set.Icc_subset_Icc (by linarith) le_rfl)), fun h ↦ ?_⟩
  have hf0 : IntegrableOn f (Set.Icc 0 T) := hfg.mpr h
  have hf_neg : IntegrableOn f (Set.Icc (-T) 0) := by
    have hmap : IntegrableOn (f ∘ fun t : ℝ ↦ -t) ((fun t : ℝ ↦ -t) ⁻¹' Set.Icc 0 T) := by
      rw [← Measure.map_neg_eq_self (volume : Measure ℝ)] at hf0
      exact ((Homeomorph.neg ℝ).measurableEmbedding.integrableOn_map_iff (μ := volume)).mp hf0
    rw [show (fun t : ℝ ↦ -t) ⁻¹' Set.Icc 0 T = Set.Icc (-T) 0 by
      ext t; simp only [Set.mem_preimage, Set.mem_Icc]; constructor <;> intro ht <;>
        exact ⟨by linarith [ht.1, ht.2], by linarith [ht.1, ht.2]⟩] at hmap
    exact hmap.congr_fun (fun t _ ↦ norm_charFun_sub_div_abs_neg μ ν t) measurableSet_Icc
  simpa only [Set.Icc_union_Icc_eq_Icc (neg_nonpos.mpr hT) hT] using hf_neg.union hf0

/-- Integrability of `t ↦ ‖charFun μ t - charFun ν t‖ / |t|` on `[-T, T]` (`0 ≤ T`) is equivalent
to integrability of `t ↦ ‖charFun μ t - charFun ν t‖ / t` on `(0, T]`. -/
theorem integrableOn_Icc_charFun_sub_div_abs_iff_Ioc (μ ν : Measure ℝ) {T : ℝ} (hT : 0 ≤ T) :
    IntegrableOn (fun t : ℝ ↦ ‖charFun μ t - charFun ν t‖ / |t|) (Set.Icc (-T) T) ↔
      IntegrableOn (fun t : ℝ ↦ ‖charFun μ t - charFun ν t‖ / t) (Set.Ioc 0 T) := by
  rw [integrableOn_Icc_charFun_sub_div_abs_iff_Icc μ ν hT, integrableOn_Icc_iff_integrableOn_Ioc]

/-- Integrability of `t ↦ ‖charFun μ t - charFun ν t‖ / |t|` on `[-T, T]` (`0 ≤ T`) is equivalent
to `IntervalIntegrable` of `t ↦ ‖charFun μ t - charFun ν t‖ / t` on `0..T`. -/
theorem integrableOn_Icc_charFun_sub_div_abs_iff_intervalIntegrable (μ ν : Measure ℝ) {T : ℝ}
    (hT : 0 ≤ T) :
    IntegrableOn (fun t : ℝ ↦ ‖charFun μ t - charFun ν t‖ / |t|) (Set.Icc (-T) T) ↔
      IntervalIntegrable (fun t : ℝ ↦ ‖charFun μ t - charFun ν t‖ / t) volume 0 T := by
  rw [integrableOn_Icc_charFun_sub_div_abs_iff_Ioc μ ν hT,
    intervalIntegrable_iff_integrableOn_Ioc_of_le hT]

/-- For `0 ≤ T`, `∫ t in [-T, T], ‖charFun μ t - charFun ν t‖ / |t| =
2 * ∫ t in [0, T], ‖charFun μ t - charFun ν t‖ / t`. -/
theorem setIntegral_Icc_charFun_sub_div_abs_eq_Icc (μ ν : Measure ℝ) {T : ℝ} (hT : 0 ≤ T) :
    ∫ t in Set.Icc (-T) T, ‖charFun μ t - charFun ν t‖ / |t| =
      2 * ∫ t in Set.Icc 0 T, ‖charFun μ t - charFun ν t‖ / t := by
  let f : ℝ → ℝ := fun t ↦ ‖charFun μ t - charFun ν t‖ / |t|
  have hfg_eq : ∫ t in Set.Icc 0 T, f t =
      ∫ t in Set.Icc 0 T, ‖charFun μ t - charFun ν t‖ / t := by
    rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc]
    exact setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ by simp only [f, abs_of_pos ht.1]
  by_cases hint : IntegrableOn f (Set.Icc (-T) T)
  · have hi_neg : IntervalIntegrable f volume (-T) 0 :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (neg_nonpos.mpr hT)).mpr
        (hint.mono_set (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc le_rfl hT)))
    have hi_pos : IntervalIntegrable f volume 0 T :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr
        (hint.mono_set (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc (by linarith) le_rfl)))
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : -T ≤ T),
      ← intervalIntegral.integral_add_adjacent_intervals hi_neg hi_pos]
    have hneg : (∫ t in (-T)..(0 : ℝ), f t) = ∫ t in (0 : ℝ)..T, f t := by
      have hc := (intervalIntegral.integral_comp_neg f (a := 0) (b := T)).symm
      rw [neg_zero] at hc
      exact hc.trans (intervalIntegral.integral_congr fun t _ ↦ norm_charFun_sub_div_abs_neg μ ν t)
    rw [hneg, intervalIntegral.integral_of_le hT, ← integral_Icc_eq_integral_Ioc, hfg_eq, two_mul]
  · rw [integral_undef hint, integral_undef
      (mt (integrableOn_Icc_charFun_sub_div_abs_iff_Icc μ ν hT).mpr hint), mul_zero]

/-- For `0 ≤ T`, `∫ t in [-T, T], ‖charFun μ t - charFun ν t‖ / |t| =
2 * ∫ t in (0, T], ‖charFun μ t - charFun ν t‖ / t`. -/
theorem setIntegral_Icc_charFun_sub_div_abs_eq_Ioc (μ ν : Measure ℝ) {T : ℝ} (hT : 0 ≤ T) :
    ∫ t in Set.Icc (-T) T, ‖charFun μ t - charFun ν t‖ / |t| =
      2 * ∫ t in Set.Ioc 0 T, ‖charFun μ t - charFun ν t‖ / t := by
  rw [setIntegral_Icc_charFun_sub_div_abs_eq_Icc μ ν hT, integral_Icc_eq_integral_Ioc]

/-- For `0 ≤ T`, `∫ t in [-T, T], ‖charFun μ t - charFun ν t‖ / |t| =
2 * ∫ t in 0..T, ‖charFun μ t - charFun ν t‖ / t`. -/
theorem setIntegral_Icc_charFun_sub_div_abs_eq_intervalIntegral (μ ν : Measure ℝ) {T : ℝ}
    (hT : 0 ≤ T) :
    ∫ t in Set.Icc (-T) T, ‖charFun μ t - charFun ν t‖ / |t| =
      2 * ∫ t in (0 : ℝ)..T, ‖charFun μ t - charFun ν t‖ / t := by
  rw [setIntegral_Icc_charFun_sub_div_abs_eq_Ioc μ ν hT, intervalIntegral.integral_of_le hT]

/-- Esseen's two-measure smoothing inequality (`[-T, T]` form): if `μ, ν` are probability measures
on `ℝ`, `|cdf ν u - cdf ν v| ≤ M * |u - v|` with `0 ≤ M`, `0 < T`, and
`t ↦ ‖charFun μ t - charFun ν t‖ / |t|` is integrable on `[-T, T]`, then
`|cdf μ x - cdf ν x| ≤ π⁻¹ * ∫ t in [-T, T], ‖charFun μ t - charFun ν t‖ / |t| + 24 * M / (π * T)`.
-/
theorem abs_cdf_sub_cdf_le_of_integrableOn_Icc (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {M T : ℝ} (hM : 0 ≤ M)
    (hν_lip : ∀ u v : ℝ, |cdf ν u - cdf ν v| ≤ M * |u - v|) (hT : 0 < T)
    (hint : IntegrableOn (fun t : ℝ ↦ ‖charFun μ t - charFun ν t‖ / |t|) (Set.Icc (-T) T))
    (x : ℝ) :
    |cdf μ x - cdf ν x| ≤
      Real.pi⁻¹ * (∫ t in Set.Icc (-T) T, ‖charFun μ t - charFun ν t‖ / |t|) +
        24 * M / (Real.pi * T) := by
  have hbnd : ∀ u : ℝ, |cdf μ u - cdf ν u| ≤ 1 := fun u ↦
    abs_le.mpr ⟨by linarith [cdf_nonneg μ u, cdf_le_one ν u],
      by linarith [cdf_le_one μ u, cdf_nonneg ν u]⟩
  have hB : 0 ≤ (2 * Real.pi)⁻¹ * ∫ t in Set.Icc (-T) T, ‖charFun μ t - charFun ν t‖ / |t| :=
    mul_nonneg (inv_nonneg.mpr Real.two_pi_pos.le)
      (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ div_nonneg (norm_nonneg _) (abs_nonneg _))
  exact (abs_sub_le_of_fejerSincKernel_conv_le (monotone_cdf μ) hbnd hM hν_lip hT hB
    (abs_integral_cdf_sub_cdf_mul_fejerSincKernel_le μ ν hT hint) x).trans_eq (by ring)

/-- Esseen's two-measure smoothing inequality (`(0, T]` form). -/
theorem abs_cdf_sub_cdf_le_of_integrableOn_Ioc (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {M T : ℝ} (hM : 0 ≤ M)
    (hν_lip : ∀ u v : ℝ, |cdf ν u - cdf ν v| ≤ M * |u - v|) (hT : 0 < T)
    (hint : IntegrableOn (fun t : ℝ ↦ ‖charFun μ t - charFun ν t‖ / t) (Set.Ioc 0 T))
    (x : ℝ) :
    |cdf μ x - cdf ν x| ≤
      2 / Real.pi * (∫ t in Set.Ioc 0 T, ‖charFun μ t - charFun ν t‖ / t) +
        24 * M / (Real.pi * T) := by
  refine (abs_cdf_sub_cdf_le_of_integrableOn_Icc μ ν hM hν_lip hT
    ((integrableOn_Icc_charFun_sub_div_abs_iff_Ioc μ ν hT.le).mpr hint) x).trans_eq ?_
  rw [setIntegral_Icc_charFun_sub_div_abs_eq_Ioc μ ν hT.le]; ring

/-- Esseen's two-measure smoothing inequality (`0..T` interval-integral form). -/
theorem abs_cdf_sub_cdf_le_of_intervalIntegrable (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {M T : ℝ} (hM : 0 ≤ M)
    (hν_lip : ∀ u v : ℝ, |cdf ν u - cdf ν v| ≤ M * |u - v|) (hT : 0 < T)
    (hint : IntervalIntegrable (fun t : ℝ ↦ ‖charFun μ t - charFun ν t‖ / t) volume 0 T)
    (x : ℝ) :
    |cdf μ x - cdf ν x| ≤
      2 / Real.pi * (∫ t in (0 : ℝ)..T, ‖charFun μ t - charFun ν t‖ / t) +
        24 * M / (Real.pi * T) := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le] at hint
  rw [intervalIntegral.integral_of_le hT.le]
  exact abs_cdf_sub_cdf_le_of_integrableOn_Ioc μ ν hM hν_lip hT hint x

private lemma abs_cdf_gaussianReal_sub_le_private (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (u w : ℝ) :
    |cdf (gaussianReal m v) u - cdf (gaussianReal m v) w| ≤
      (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ * |u - w| := by
  have hpdf_le : ∀ z : ℝ, ‖gaussianPDFReal m v z‖ ≤ (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ :=
    fun z ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (gaussianPDFReal_nonneg m v z), gaussianPDFReal]
      exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))
  simpa only [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ)
    (f := cdf (gaussianReal m v)) (f' := gaussianPDFReal m v) (s := Set.univ)
    (C := (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹)
    (fun z _ ↦ (TauCeti.Probability.hasDerivAt_cdf_gaussianReal m hv z).hasDerivWithinAt)
    (fun z _ ↦ hpdf_le z) convex_univ (Set.mem_univ w) (Set.mem_univ u)

/-- Esseen's Gaussian smoothing inequality (`[-T, T]` form) for `gaussianReal m v` with `v ≠ 0`. -/
theorem abs_cdf_sub_cdf_gaussianReal_le_of_Icc (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) {T : ℝ} (hT : 0 < T)
    (hint : IntegrableOn (fun t : ℝ ↦ ‖charFun μ t - charFun (gaussianReal m v) t‖ / |t|)
      (Set.Icc (-T) T))
    (x : ℝ) :
    |cdf μ x - cdf (gaussianReal m v) x| ≤
      Real.pi⁻¹ * (∫ t in Set.Icc (-T) T, ‖charFun μ t - charFun (gaussianReal m v) t‖ / |t|) +
        24 * (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ / (Real.pi * T) :=
  abs_cdf_sub_cdf_le_of_integrableOn_Icc μ (gaussianReal m v) (by positivity)
    (abs_cdf_gaussianReal_sub_le_private m hv) hT hint x

/-- Esseen's Gaussian smoothing inequality (`(0, T]` form) for `gaussianReal m v` with `v ≠ 0`. -/
theorem abs_cdf_sub_cdf_gaussianReal_le (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) {T : ℝ} (hT : 0 < T)
    (hint : IntegrableOn (fun t : ℝ ↦ ‖charFun μ t - charFun (gaussianReal m v) t‖ / t)
      (Set.Ioc 0 T))
    (x : ℝ) :
    |cdf μ x - cdf (gaussianReal m v) x| ≤
      2 / Real.pi * (∫ t in Set.Ioc 0 T, ‖charFun μ t - charFun (gaussianReal m v) t‖ / t) +
        24 * (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ / (Real.pi * T) :=
  abs_cdf_sub_cdf_le_of_integrableOn_Ioc μ (gaussianReal m v) (by positivity)
    (abs_cdf_gaussianReal_sub_le_private m hv) hT hint x

/-- Esseen's Gaussian smoothing inequality over `(0, T]` with explicit Gaussian characteristic
function `Complex.exp (t * m * I - v * t ^ 2 / 2)`. -/
theorem abs_cdf_sub_cdf_gaussianReal_le_cexp (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) {T : ℝ} (hT : 0 < T)
    (hint : IntegrableOn
      (fun t : ℝ ↦ ‖charFun μ t - Complex.exp (t * m * Complex.I - v * t ^ 2 / 2)‖ / t)
      (Set.Ioc 0 T))
    (x : ℝ) :
    |cdf μ x - cdf (gaussianReal m v) x| ≤
      2 / Real.pi *
          (∫ t in Set.Ioc 0 T,
            ‖charFun μ t - Complex.exp (t * m * Complex.I - v * t ^ 2 / 2)‖ / t) +
        24 * (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ / (Real.pi * T) := by
  simp_rw [← charFun_gaussianReal (μ := m) (v := v)] at hint ⊢
  exact abs_cdf_sub_cdf_gaussianReal_le μ m hv hT hint x

/-- Esseen's standard normal (`gaussianReal 0 1`) smoothing inequality over `(0, T]` with explicit
characteristic function `Complex.exp (-(t ^ 2 / 2))`. -/
theorem abs_cdf_sub_cdf_gaussianReal_zero_one_le (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {T : ℝ} (hT : 0 < T)
    (hint : IntegrableOn (fun t : ℝ ↦ ‖charFun μ t - Complex.exp (-(t ^ 2 / 2))‖ / t)
      (Set.Ioc 0 T))
    (x : ℝ) :
    |cdf μ x - cdf (gaussianReal 0 1) x| ≤
      2 / Real.pi * (∫ t in Set.Ioc 0 T, ‖charFun μ t - Complex.exp (-(t ^ 2 / 2))‖ / t) +
        24 * (Real.sqrt (2 * Real.pi))⁻¹ / (Real.pi * T) := by
  have hcexp : ∀ t : ℝ, charFun (gaussianReal 0 1) t = Complex.exp (-(t ^ 2 / 2)) := fun t ↦ by
    rw [charFun_gaussianReal]; congr 1; simp
  have hint' : IntegrableOn
      (fun t : ℝ ↦ ‖charFun μ t - charFun (gaussianReal 0 1) t‖ / t) (Set.Ioc 0 T) := by
    simpa only [hcexp] using hint
  simpa only [hcexp, NNReal.coe_one, mul_one] using
    abs_cdf_sub_cdf_gaussianReal_le μ 0 one_ne_zero hT hint' x

/-- Esseen's standard normal (`gaussianReal 0 1`) smoothing inequality in `0..T` interval-integral
form with explicit characteristic function `Complex.exp (-(t ^ 2 / 2))`. -/
theorem abs_cdf_sub_cdf_gaussianReal_zero_one_le_interval (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {T : ℝ} (hT : 0 < T)
    (hint : IntervalIntegrable (fun t : ℝ ↦ ‖charFun μ t - Complex.exp (-(t ^ 2 / 2))‖ / t)
      volume 0 T)
    (x : ℝ) :
    |cdf μ x - cdf (gaussianReal 0 1) x| ≤
      2 / Real.pi * (∫ t in (0 : ℝ)..T, ‖charFun μ t - Complex.exp (-(t ^ 2 / 2))‖ / t) +
        24 * (Real.sqrt (2 * Real.pi))⁻¹ / (Real.pi * T) := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le] at hint
  rw [intervalIntegral.integral_of_le hT.le]
  exact abs_cdf_sub_cdf_gaussianReal_zero_one_le μ hT hint x

/-- Non-vacuous active witness for Esseen's Gaussian smoothing inequality on `ℝ`: two distinct
non-degenerate Gaussian laws `gaussianReal 0 2` and `gaussianReal 0 1` satisfy the hypotheses of
`abs_cdf_sub_cdf_gaussianReal_le` at bandwidth `T = 1`. -/
theorem active_witness_esseen_gaussianReal :
    ∃ (μ : Measure ℝ) (_ : IsProbabilityMeasure μ),
      μ ≠ gaussianReal 0 1 ∧
        IntegrableOn (fun t : ℝ ↦ ‖charFun μ t - charFun (gaussianReal 0 1) t‖ / t)
          (Set.Ioc 0 1) ∧
        ∀ x : ℝ,
          |cdf μ x - cdf (gaussianReal 0 1) x| ≤
            2 / Real.pi *
                (∫ t in Set.Ioc 0 1, ‖charFun μ t - charFun (gaussianReal 0 1) t‖ / t) +
              24 * (Real.sqrt (2 * Real.pi))⁻¹ / Real.pi := by
  have hint : IntegrableOn
      (fun t : ℝ ↦ ‖charFun (gaussianReal 0 2) t - charFun (gaussianReal 0 1) t‖ / t)
      (Set.Ioc 0 1) := by
    refine (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := (1 : ℝ))).mono'
      (((measurable_charFun.sub measurable_charFun).norm).div measurable_id).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hdiff : ‖charFun (gaussianReal 0 2) t - charFun (gaussianReal 0 1) t‖ ≤ t ^ 2 := by
      rw [charFun_gaussianReal, charFun_gaussianReal,
        show Complex.exp ((t : ℂ) * ((0 : ℝ) : ℂ) * Complex.I -
            (((2 : ℝ≥0) : ℝ) : ℂ) * (t : ℂ) ^ 2 / 2) = (Real.exp (-t ^ 2) : ℂ) by
          rw [Complex.ofReal_exp]; congr 1; push_cast; ring,
        show Complex.exp ((t : ℂ) * ((0 : ℝ) : ℂ) * Complex.I -
            (((1 : ℝ≥0) : ℝ) : ℂ) * (t : ℂ) ^ 2 / 2) = (Real.exp (-(t ^ 2 / 2)) : ℂ) by
          rw [Complex.ofReal_exp]; congr 1; push_cast; ring,
        ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_exp.mpr (by linarith [sq_nonneg t])))]
      linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity : 0 ≤ t ^ 2 / 2)),
        Real.add_one_le_exp (-t ^ 2)]
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg _) ht.1.le),
      div_le_iff₀ ht.1, one_mul]
    exact hdiff.trans (by nlinarith [ht.1, ht.2])
  refine ⟨gaussianReal 0 2, inferInstance, by rw [ne_eq, gaussianReal_ext_iff]; norm_num, hint,
    fun x ↦ ?_⟩
  simpa only [NNReal.coe_one, mul_one] using
    abs_cdf_sub_cdf_gaussianReal_le (gaussianReal 0 2) 0 one_ne_zero zero_lt_one hint x

end ProbabilityTheory
