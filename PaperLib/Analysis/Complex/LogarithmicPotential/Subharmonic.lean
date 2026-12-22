/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.LogarithmicPotential.Extended
public import PaperLib.Analysis.Complex.LogarithmicPotential.SpecialMeasures
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import TauCeti.Analysis.InnerProductSpace.Harmonic.Subharmonic

import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.SpecialFunctions.Integrability.Log
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import TauCeti.Analysis.Complex.LogOneAddNormSq
import TauCeti.Analysis.InnerProductSpace.Harmonic.MeanValue.Basic
import TauCeti.Analysis.InnerProductSpace.Harmonic.MeanValue.Converse

/-!
# Continuity under Lebesgue Domination and Subharmonicity of Logarithmic Potentials

Global continuity of logarithmic potentials of Borel measures dominated by scalar multiples of the
normalized uniform measure `TauCeti.Probability.uniformMeasure (-1) 1` on `[-1, 1]`, harmonicity
off compact supports, and subharmonicity of `-U^\mu` on `ℂ` and `U^\nu - U^\mu` on `ℂ \ F`.

## Main declarations

* `MeasureTheory.integrable_neg_log_norm_sub_uniformMeasure`,
  `MeasureTheory.continuous_logPotential_uniformMeasure`: integrability and global continuity of
  `U^{\mu_{\mathrm{unif}}}` on `ℂ`.
* `MeasureTheory.isFiniteMeasure_of_le_smul_uniformMeasure`,
  `MeasureTheory.compl_Icc_eq_zero_of_le_smul_uniformMeasure`,
  `MeasureTheory.nullSingletonClass_of_le_smul_uniformMeasure`,
  `MeasureTheory.integrable_neg_log_norm_sub_of_le_smul_uniformMeasure`,
  `MeasureTheory.extLogPotential_eq_coe_logPotential_of_le_smul_uniformMeasure`,
  `MeasureTheory.continuous_logPotential_of_le_smul_uniformMeasure`: finiteness, atomlessness,
  `[-1, 1]` support, agreement of `extLogPotential` with `logPotential`, and global continuity on
  `ℂ` under domination `μ ≤ (c : ℝ≥0∞) • uniformMeasure (-1) 1`.
* `MeasureTheory.continuousOn_logPotential_compl`,
  `MeasureTheory.harmonicOnNhd_logPotential_compl`: continuity and harmonicity of `logPotential η`
  off any compact support `K ⊂ ℝ`.
* `MeasureTheory.subharmonicOn_neg_logPotential`,
  `MeasureTheory.restrict_compl_le_iff`,
  `MeasureTheory.subharmonicOn_logPotential_sub_of_le_compl`: subharmonicity of `-U^\mu` on `ℂ`
  and of `U^\nu - U^\mu` on `ℂ \ F`.

## References

* Arno B. J. Kuijlaars, *Extremal polynomials on the $n$-grid*, arXiv:2301.01591 (2023) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set TauCeti TauCeti.Probability
  Topology
open scoped BigOperators ENNReal NNReal Real

namespace MeasureTheory

/-! ### Part 1: Global continuity under uniform Lebesgue domination -/

private lemma abs_neg_log_norm_sub_le (z : ℂ) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) (htz : t ≠ z.re) :
    |-Real.log ‖z - (t : ℂ)‖| ≤ |Real.log (t - z.re)| + |Real.log (‖z‖ + 1)| := by
  have hre : |t - z.re| ≤ ‖z - (t : ℂ)‖ := by
    have h := Complex.abs_re_le_norm ((t : ℂ) - z)
    rw [Complex.sub_re, Complex.ofReal_re, norm_sub_rev] at h
    exact h
  have hre_pos : 0 < |t - z.re| := abs_pos.mpr (sub_ne_zero.mpr htz)
  have hnorm_pos : 0 < ‖z - (t : ℂ)‖ := hre_pos.trans_le hre
  have ht_norm : ‖(t : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
    exact ht
  have hhi : ‖z - (t : ℂ)‖ ≤ ‖z‖ + 1 := (norm_sub_le z (t : ℂ)).trans (by linarith)
  have hlog_lo : Real.log (t - z.re) ≤ Real.log ‖z - (t : ℂ)‖ := by
    rw [← Real.log_abs (t - z.re)]
    exact Real.log_le_log hre_pos hre
  have hlog_hi : Real.log ‖z - (t : ℂ)‖ ≤ Real.log (‖z‖ + 1) := Real.log_le_log hnorm_pos hhi
  rw [abs_neg, abs_le]
  exact ⟨by linarith [neg_abs_le (Real.log (t - z.re)), abs_nonneg (Real.log (‖z‖ + 1))],
    by linarith [le_abs_self (Real.log (‖z‖ + 1)), abs_nonneg (Real.log (t - z.re))]⟩

private lemma norm_neg_log_norm_sub_le_of_bounds {δ R M : ℝ} (hδ : 0 < δ) {z₀ z : ℂ} {r : ℝ}
    (hz : z ∈ closedBall z₀ r) {t : ℝ} (htn : ‖(t : ℂ)‖ ≤ R)
    (hlow : δ ≤ ‖z - (t : ℂ)‖) (hM : M = max |Real.log δ| |Real.log (‖z₀‖ + r + R + 1)|) :
    ‖-Real.log ‖z - (t : ℂ)‖‖ ≤ M := by
  have hz' : ‖z - z₀‖ ≤ r := by rwa [mem_closedBall, dist_eq_norm] at hz
  have hhigh : ‖z - (t : ℂ)‖ ≤ ‖z₀‖ + r + R + 1 := by
    calc ‖z - (t : ℂ)‖ = ‖(z - z₀) + z₀ - (t : ℂ)‖ := by ring_nf
      _ ≤ ‖z - z₀‖ + ‖z₀‖ + ‖(t : ℂ)‖ :=
          (norm_sub_le _ _).trans (by linarith [norm_add_le (z - z₀) z₀])
      _ ≤ ‖z₀‖ + r + R + 1 := by linarith
  rw [hM, Real.norm_eq_abs, abs_neg, abs_le]
  exact ⟨by linarith [Real.log_le_log hδ hlow, neg_abs_le (Real.log δ),
      le_max_left |Real.log δ| |Real.log (‖z₀‖ + r + R + 1)|],
    by linarith [Real.log_le_log (hδ.trans_le hlow) hhigh,
      le_abs_self (Real.log (‖z₀‖ + r + R + 1)),
      le_max_right |Real.log δ| |Real.log (‖z₀‖ + r + R + 1)|]⟩

/-- For every `z : ℂ`, `t ↦ -Real.log ‖z - (t : ℂ)‖` is integrable against
`TauCeti.Probability.uniformMeasure (-1) 1`. -/
theorem integrable_neg_log_norm_sub_uniformMeasure (z : ℂ) :
    Integrable (fun t : ℝ ↦ -Real.log ‖z - (t : ℂ)‖) (uniformMeasure (-1 : ℝ) 1) := by
  have hii_log : IntervalIntegrable (fun t : ℝ ↦ |Real.log (t - z.re)| + |Real.log (‖z‖ + 1)|)
      volume (-1 : ℝ) 1 := by
    have hcomp := (intervalIntegral.intervalIntegrable_log' (a := -1 - z.re) (b := 1 - z.re)
      ).comp_sub_right z.re
    rw [sub_add_cancel, sub_add_cancel] at hcomp
    exact hcomp.abs.add intervalIntegrable_const
  have hii : IntervalIntegrable (fun t : ℝ ↦ -Real.log ‖z - (t : ℂ)‖) volume (-1 : ℝ) 1 := by
    refine hii_log.mono_fun (by fun_prop : Measurable fun t : ℝ ↦
      -Real.log ‖z - (t : ℂ)‖).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc,
      ae_restrict_of_ae (Measure.ae_ne volume z.re)] with t ht htz
    rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at ht
    simp only [Real.norm_eq_abs]
    exact (abs_neg_log_norm_sub_le z ⟨ht.1.le, ht.2⟩ htz).trans (le_abs_self _)
  have hon : IntegrableOn (fun t : ℝ ↦ -Real.log ‖z - (t : ℂ)‖) (Icc (-1 : ℝ) 1) volume := by
    rw [IntegrableOn, ← Measure.restrict_congr_set Ioc_ae_eq_Icc]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (-1 : ℝ) ≤ 1)).mp hii
  rw [uniformMeasure_neg_one_one_eq_smul_Icc]
  exact hon.smul_measure (by norm_num : (2 : ℝ≥0∞)⁻¹ ≠ ⊤)

private lemma integral_neg_log_norm_sub_uniformMeasure_approx_diff_le (m : ℕ) (z : ℂ) :
    0 ≤ logPotential (uniformMeasure (-1 : ℝ) 1) z -
      ∫ t : ℝ, -Real.log (max ((m : ℝ) + 1)⁻¹ ‖z - (t : ℂ)‖) ∂(uniformMeasure (-1 : ℝ) 1) ∧
    logPotential (uniformMeasure (-1 : ℝ) 1) z -
      ∫ t : ℝ, -Real.log (max ((m : ℝ) + 1)⁻¹ ‖z - (t : ℂ)‖) ∂(uniformMeasure (-1 : ℝ) 1) ≤
      ((m : ℝ) + 1)⁻¹ := by
  let δ : ℝ := ((m : ℝ) + 1)⁻¹
  have hδ : 0 < δ := by positivity
  have hint_u := integrable_neg_log_norm_sub_uniformMeasure z
  have hcont_trunc : Continuous fun t : ℝ ↦ -Real.log (max δ ‖z - (t : ℂ)‖) :=
    Continuous.neg (Continuous.log (by fun_prop) fun _ ↦ (hδ.trans_le (le_max_left _ _)).ne')
  have hint_trunc : Integrable (fun t : ℝ ↦ -Real.log (max δ ‖z - (t : ℂ)‖))
      (uniformMeasure (-1 : ℝ) 1) := by
    rw [uniformMeasure_neg_one_one_eq_smul_Icc]
    exact hcont_trunc.integrableOn_Icc.smul_measure (by norm_num : (2 : ℝ≥0∞)⁻¹ ≠ ⊤)
  change 0 ≤ logPotential (uniformMeasure (-1 : ℝ) 1) z -
      ∫ t : ℝ, -Real.log (max δ ‖z - (t : ℂ)‖) ∂(uniformMeasure (-1 : ℝ) 1) ∧
    logPotential (uniformMeasure (-1 : ℝ) 1) z -
      ∫ t : ℝ, -Real.log (max δ ‖z - (t : ℂ)‖) ∂(uniformMeasure (-1 : ℝ) 1) ≤ δ
  rw [logPotential_def, ← integral_sub hint_u hint_trunc]
  have hae_ne : ∀ᵐ t : ℝ ∂uniformMeasure (-1 : ℝ) 1, z ≠ (t : ℂ) := by
    rw [uniformMeasure_neg_one_one_eq_smul_Icc,
      Measure.ae_ennreal_smul_measure_iff (by norm_num : (2 : ℝ≥0∞)⁻¹ ≠ 0)]
    filter_upwards [ae_restrict_of_ae (Measure.ae_ne volume z.re)] with t htz heq
    exact htz (by have h := congrArg Complex.re heq; simpa using h.symm)
  have hnn : ∀ᵐ t : ℝ ∂uniformMeasure (-1 : ℝ) 1,
      0 ≤ -Real.log ‖z - (t : ℂ)‖ - -Real.log (max δ ‖z - (t : ℂ)‖) := by
    filter_upwards [hae_ne] with t hzt
    have hpos : 0 < ‖z - (t : ℂ)‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzt)
    linarith [Real.log_le_log hpos (le_max_right δ ‖z - (t : ℂ)‖)]
  refine ⟨integral_nonneg_of_ae hnn, ?_⟩
  let g : ℝ → ℝ := (Ioc (z.re - δ) (z.re + δ)).indicator (fun t ↦ Real.log δ - Real.log (t - z.re))
  have hcomp_log : IntervalIntegrable (fun t : ℝ ↦ Real.log (t - z.re)) volume
      (z.re - δ) (z.re + δ) := by
    have hcomp := (intervalIntegral.intervalIntegrable_log' (a := -δ) (b := δ)).comp_sub_right z.re
    rw [show -δ + z.re = z.re - δ by ring, show δ + z.re = z.re + δ by ring] at hcomp
    exact hcomp
  have hii_g : IntervalIntegrable (fun t : ℝ ↦ Real.log δ - Real.log (t - z.re)) volume
      (z.re - δ) (z.re + δ) :=
    intervalIntegrable_const.sub hcomp_log
  have hg_int : Integrable g volume := by
    rw [integrable_indicator_iff measurableSet_Ioc]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mp hii_g
  have hg_val : ∫ t : ℝ, g t ∂volume = 2 * δ := by
    rw [integral_indicator measurableSet_Ioc,
      ← intervalIntegral.integral_of_le (by linarith : z.re - δ ≤ z.re + δ),
      intervalIntegral.integral_sub intervalIntegrable_const hcomp_log,
      intervalIntegral.integral_const, smul_eq_mul,
      intervalIntegral.integral_comp_sub_right Real.log z.re,
      show z.re - δ - z.re = -δ by ring, show z.re + δ - z.re = δ by ring,
      integral_log, Real.log_neg_eq_log]
    ring
  have hle_g : ∀ᵐ t : ℝ ∂(volume.restrict (Icc (-1 : ℝ) 1)),
      -Real.log ‖z - (t : ℂ)‖ - -Real.log (max δ ‖z - (t : ℂ)‖) ≤ g t := by
    filter_upwards [ae_restrict_of_ae (Measure.ae_ne volume z.re)] with t htz
    have hre_pos : 0 < |t - z.re| := abs_pos.mpr (sub_ne_zero.mpr htz)
    have hre_le : |t - z.re| ≤ ‖z - (t : ℂ)‖ := by
      have h := Complex.abs_re_le_norm ((t : ℂ) - z)
      rw [Complex.sub_re, Complex.ofReal_re, norm_sub_rev] at h
      exact h
    by_cases hlt : ‖z - (t : ℂ)‖ < δ
    · have hre_lt : |t - z.re| < δ := hre_le.trans_lt hlt
      have ht_mem : t ∈ Ioc (z.re - δ) (z.re + δ) :=
        ⟨by linarith [(abs_lt.mp hre_lt).1], by linarith [(abs_lt.mp hre_lt).2]⟩
      dsimp only [g]
      rw [max_eq_left hlt.le, Set.indicator_of_mem ht_mem, ← Real.log_abs (t - z.re)]
      linarith [Real.log_le_log hre_pos hre_le]
    · have hge : δ ≤ ‖z - (t : ℂ)‖ := not_lt.mp hlt
      rw [max_eq_right hge, sub_self]
      dsimp only [g]
      by_cases ht_mem : t ∈ Ioc (z.re - δ) (z.re + δ)
      · rw [Set.indicator_of_mem ht_mem, ← Real.log_abs (t - z.re)]
        have hre_le' : |t - z.re| ≤ δ := abs_le.mpr ⟨by linarith [ht_mem.1], by linarith [ht_mem.2]⟩
        linarith [Real.log_le_log hre_pos hre_le']
      · rw [Set.indicator_of_notMem ht_mem]
  have hint_diff_vol : IntegrableOn
      (fun t : ℝ ↦ -Real.log ‖z - (t : ℂ)‖ - -Real.log (max δ ‖z - (t : ℂ)‖))
      (Icc (-1 : ℝ) 1) volume := by
    have h := hint_u.sub hint_trunc
    rw [uniformMeasure_neg_one_one_eq_smul_Icc] at h
    exact (integrable_smul_measure (by norm_num : (2 : ℝ≥0∞)⁻¹ ≠ 0)
      (by norm_num : (2 : ℝ≥0∞)⁻¹ ≠ ⊤)).mp h
  have hg_nonneg : 0 ≤ᵐ[volume] g := by
    filter_upwards [Measure.ae_ne volume z.re] with t htz
    change 0 ≤ g t
    dsimp only [g]
    by_cases hmem : t ∈ Ioc (z.re - δ) (z.re + δ)
    · rw [Set.indicator_of_mem hmem, ← Real.log_abs (t - z.re)]
      exact sub_nonneg.mpr (Real.log_le_log (abs_pos.mpr (sub_ne_zero.mpr htz))
        (abs_le.mpr ⟨by linarith [hmem.1], by linarith [hmem.2]⟩))
    · rw [Set.indicator_of_notMem hmem]
  calc ∫ t : ℝ, (-Real.log ‖z - (t : ℂ)‖ - -Real.log (max δ ‖z - (t : ℂ)‖))
        ∂(uniformMeasure (-1 : ℝ) 1)
      = (2 : ℝ)⁻¹ * ∫ t in Icc (-1 : ℝ) 1,
          (-Real.log ‖z - (t : ℂ)‖ - -Real.log (max δ ‖z - (t : ℂ)‖)) ∂volume := by
        rw [uniformMeasure_neg_one_one_eq_smul_Icc, integral_smul_measure]
        simp [smul_eq_mul]
    _ ≤ (2 : ℝ)⁻¹ * ∫ t in Icc (-1 : ℝ) 1, g t ∂volume :=
        mul_le_mul_of_nonneg_left (integral_mono_ae hint_diff_vol hg_int.integrableOn hle_g)
          (by positivity)
    _ ≤ (2 : ℝ)⁻¹ * ∫ t : ℝ, g t ∂volume :=
        mul_le_mul_of_nonneg_left (setIntegral_le_integral hg_int hg_nonneg) (by positivity)
    _ = δ := by rw [hg_val]; ring

/-- **Global continuity of the uniform logarithmic potential**
(`(i)`):
`logPotential (uniformMeasure (-1: ℝ) 1)` is continuous everywhere on `ℂ`. -/
@[fun_prop]
theorem continuous_logPotential_uniformMeasure :
    Continuous (logPotential (uniformMeasure (-1 : ℝ) 1)) := by
  let U : ℕ → ℂ → ℝ := fun m z ↦
    ∫ t : ℝ, -Real.log (max ((m : ℝ) + 1)⁻¹ ‖z - (t : ℂ)‖) ∂(uniformMeasure (-1 : ℝ) 1)
  have hcont_m (m : ℕ) : Continuous (U m) := by
    refine continuous_iff_continuousAt.mpr fun z₀ ↦ ?_
    let δ : ℝ := ((m : ℝ) + 1)⁻¹
    have hδ : 0 < δ := by positivity
    let M : ℝ := max |Real.log δ| |Real.log (max 1 (‖z₀‖ + 2))|
    refine continuousAt_of_dominated (bound := fun _ ↦ M) ?_ ?_ (integrable_const M) ?_
    · refine Eventually.of_forall fun z ↦ (Continuous.neg (Continuous.log (by fun_prop) fun _ ↦
        (hδ.trans_le (le_max_left _ _)).ne')).aestronglyMeasurable
    · filter_upwards [closedBall_mem_nhds z₀ zero_lt_one] with z hz
      rw [uniformMeasure_neg_one_one_eq_smul_Icc,
        Measure.ae_ennreal_smul_measure_iff (by norm_num : (2 : ℝ≥0∞)⁻¹ ≠ 0)]
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      have htn : ‖(t : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_le]; exact ht
      have hzn : ‖z‖ ≤ ‖z₀‖ + 1 := by
        have hz' : ‖z - z₀‖ ≤ 1 := by rwa [mem_closedBall, dist_eq_norm] at hz
        calc ‖z‖ = ‖(z - z₀) + z₀‖ := by ring_nf
          _ ≤ ‖z - z₀‖ + ‖z₀‖ := norm_add_le _ _
          _ ≤ ‖z₀‖ + 1 := by linarith
      have hhi : max δ ‖z - (t : ℂ)‖ ≤ max 1 (‖z₀‖ + 2) := max_le
        ((inv_le_one_of_one_le₀ (by linarith : (1 : ℝ) ≤ (m : ℝ) + 1)).trans (le_max_left _ _))
        ((norm_sub_le z (t : ℂ)).trans (by linarith [le_max_right (1 : ℝ) (‖z₀‖ + 2)]))
      have hlo : δ ≤ max δ ‖z - (t : ℂ)‖ := le_max_left _ _
      rw [Real.norm_eq_abs, abs_neg, abs_le]
      exact ⟨by linarith [Real.log_le_log hδ hlo, neg_abs_le (Real.log δ),
          le_max_left |Real.log δ| |Real.log (max 1 (‖z₀‖ + 2))|],
        by linarith [Real.log_le_log (hδ.trans_le hlo) hhi,
          le_abs_self (Real.log (max 1 (‖z₀‖ + 2))),
          le_max_right |Real.log δ| |Real.log (max 1 (‖z₀‖ + 2))|]⟩
    · refine Eventually.of_forall fun t ↦ ?_
      change ContinuousAt (fun z : ℂ ↦ -Real.log (δ ⊔ ‖z - (t : ℂ)‖)) z₀
      exact ((continuousAt_const.sup (ContinuousAt.norm (by fun_prop))).log
        (hδ.trans_le (le_max_left _ _)).ne').neg
  have htu : TendstoUniformly U (logPotential (uniformMeasure (-1 : ℝ) 1)) atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    filter_upwards [eventually_ge_atTop N] with m hm z
    obtain ⟨h0, hle⟩ := integral_neg_log_norm_sub_uniformMeasure_approx_diff_le m z
    dsimp only [U]
    rw [Real.dist_eq, abs_of_nonneg h0]
    have hinv : ((m : ℝ) + 1)⁻¹ ≤ ((N : ℝ) + 1)⁻¹ :=
      inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hm 1)
    exact hle.trans_lt (hinv.trans_lt (by simpa [one_div] using hN))
  exact htu.continuous (Eventually.of_forall hcont_m).frequently

/-- Any Borel measure dominated by `(c : ℝ≥0∞) • uniformMeasure (-1) 1` is finite. -/
theorem isFiniteMeasure_of_le_smul_uniformMeasure {μ : Measure ℝ} {c : ℝ≥0}
    (hμ : μ ≤ (c : ℝ≥0∞) • uniformMeasure (-1 : ℝ) 1) : IsFiniteMeasure μ := by
  have : IsProbabilityMeasure (uniformMeasure (-1 : ℝ) 1) :=
    isProbabilityMeasure_uniformMeasure (by norm_num)
  refine ⟨lt_of_le_of_lt (hμ Set.univ) ?_⟩
  rw [_root_.smul_apply, smul_eq_mul, measure_univ, mul_one]
  exact ENNReal.coe_lt_top

/-- Any Borel measure dominated by `(c : ℝ≥0∞) • uniformMeasure (-1) 1` is supported on
`[-1, 1]`. -/
theorem compl_Icc_eq_zero_of_le_smul_uniformMeasure {μ : Measure ℝ} {c : ℝ≥0}
    (hμ : μ ≤ (c : ℝ≥0∞) • uniformMeasure (-1 : ℝ) 1) : μ (Icc (-1 : ℝ) 1)ᶜ = 0 := by
  refine le_antisymm ((hμ _).trans_eq ?_) bot_le
  rw [_root_.smul_apply, uniformMeasure_neg_one_one_eq_smul_Icc, _root_.smul_apply,
    Measure.restrict_apply measurableSet_Icc.compl, Set.compl_inter_self, measure_empty,
    smul_zero, smul_zero]

/-- Any Borel measure dominated by `(c : ℝ≥0∞) • uniformMeasure (-1) 1` assigns measure zero to
every singleton. -/
theorem nullSingletonClass_of_le_smul_uniformMeasure {μ : Measure ℝ} {c : ℝ≥0}
    (hμ : μ ≤ (c : ℝ≥0∞) • uniformMeasure (-1 : ℝ) 1) : NullSingletonClass μ := by
  refine ⟨fun t ↦ le_antisymm ((hμ {t}).trans_eq ?_) bot_le⟩
  rw [_root_.smul_apply, uniformMeasure_neg_one_one_eq_smul_Icc, _root_.smul_apply,
    Measure.restrict_apply (measurableSet_singleton t),
    measure_mono_null Set.inter_subset_left (measure_singleton (μ := volume) t),
    smul_zero, smul_zero]

/-- For every `μ ≤ (c : ℝ≥0∞) • uniformMeasure (-1) 1` and `z : ℂ`, `t ↦ -Real.log ‖z - (t : ℂ)‖`
is `μ`-integrable. -/
theorem integrable_neg_log_norm_sub_of_le_smul_uniformMeasure {μ : Measure ℝ} {c : ℝ≥0}
    (hμ : μ ≤ (c : ℝ≥0∞) • uniformMeasure (-1 : ℝ) 1) (z : ℂ) :
    Integrable (fun t : ℝ ↦ -Real.log ‖z - (t : ℂ)‖) μ :=
  ((integrable_neg_log_norm_sub_uniformMeasure z).smul_measure ENNReal.coe_ne_top).mono_measure hμ

/-- For `μ ≤ (c : ℝ≥0∞) • uniformMeasure (-1) 1`, the extended potential agrees everywhere on `ℂ`
with the finite Bochner potential: `extLogPotential μ z = (logPotential μ z : EReal)`. -/
theorem extLogPotential_eq_coe_logPotential_of_le_smul_uniformMeasure {μ : Measure ℝ} {c : ℝ≥0}
    (hμ : μ ≤ (c : ℝ≥0∞) • uniformMeasure (-1 : ℝ) 1) (z : ℂ) :
    extLogPotential μ z = (logPotential μ z : EReal) := by
  have : IsFiniteMeasure μ := isFiniteMeasure_of_le_smul_uniformMeasure hμ
  have hns := nullSingletonClass_of_le_smul_uniformMeasure hμ
  have hna : ∀ᵐ t : ℝ ∂μ, z ≠ (t : ℂ) := by
    rcases eq_or_ne z.im 0 with him | him
    · have hz : (z.re : ℂ) = z := Complex.ext rfl (by simp [him])
      filter_upwards [Measure.ae_ne μ z.re] with t ht heq
      exact ht (Complex.ofReal_injective (heq.symm.trans hz.symm))
    · exact Eventually.of_forall fun t heq ↦ him (by rw [heq]; simp)
  exact extLogPotential_eq_coe_logPotential_of_integrable isCompact_Icc
    (compl_Icc_eq_zero_of_le_smul_uniformMeasure hμ) hna
    (integrable_neg_log_norm_sub_of_le_smul_uniformMeasure hμ z)

/-- **Global continuity under uniform Lebesgue domination**
(`(ii)`):
if `μ ≤ (c: ℝ≥0∞) • uniformMeasure (-1) 1`, then `logPotential μ` is continuous everywhere on
`ℂ`. -/
theorem continuous_logPotential_of_le_smul_uniformMeasure {μ : Measure ℝ} {c : ℝ≥0}
    (hμ : μ ≤ (c : ℝ≥0∞) • uniformMeasure (-1 : ℝ) 1) : Continuous (logPotential μ) := by
  have : IsFiniteMeasure μ := isFiniteMeasure_of_le_smul_uniformMeasure hμ
  let η : Measure ℝ := (c : ℝ≥0∞) • uniformMeasure (-1 : ℝ) 1
  have hη_le : η ≤ (c : ℝ≥0∞) • uniformMeasure (-1 : ℝ) 1 := le_rfl
  let ν : Measure ℝ := η - μ
  have hν_le : ν ≤ (c : ℝ≥0∞) • uniformMeasure (-1 : ℝ) 1 := Measure.sub_le.trans hη_le
  have : IsFiniteMeasure ν := isFiniteMeasure_of_le_smul_uniformMeasure hν_le
  have hadd : ν + μ = η := Measure.sub_add_cancel_of_le hμ
  have hpot_sum : ∀ z : ℂ, logPotential ν z + logPotential μ z =
      (c : ℝ) * logPotential (uniformMeasure (-1 : ℝ) 1) z := by
    intro z
    rw [logPotential_def, logPotential_def, logPotential_def,
      ← integral_add_measure (integrable_neg_log_norm_sub_of_le_smul_uniformMeasure hν_le z)
        (integrable_neg_log_norm_sub_of_le_smul_uniformMeasure hμ z),
      hadd]
    simp only [η, integral_smul_measure, ENNReal.coe_toReal, smul_eq_mul]
  have hlsc {ρ : Measure ℝ} (hρ : ρ ≤ (c : ℝ≥0∞) • uniformMeasure (-1 : ℝ) 1) :
      LowerSemicontinuous (logPotential ρ) := by
    have : IsFiniteMeasure ρ := isFiniteMeasure_of_le_smul_uniformMeasure hρ
    have hL := lowerSemicontinuous_extLogPotential isCompact_Icc
      (compl_Icc_eq_zero_of_le_smul_uniformMeasure hρ)
    rw [lowerSemicontinuous_iff_isOpen_preimage] at hL ⊢
    intro a
    have hset : (logPotential ρ) ⁻¹' Ioi a = (extLogPotential ρ) ⁻¹' Ioi (a : EReal) := by
      ext z
      simp [extLogPotential_eq_coe_logPotential_of_le_smul_uniformMeasure hρ z]
    rw [hset]
    exact hL (a : EReal)
  have husc : UpperSemicontinuous (logPotential μ) := by
    have heq : logPotential μ =
        fun z : ℂ ↦ (c : ℝ) * logPotential (uniformMeasure (-1 : ℝ) 1) z - logPotential ν z := by
      ext z; linarith [hpot_sum z]
    rw [heq]
    have hcont_c : UpperSemicontinuous
        (fun z : ℂ ↦ (c : ℝ) * logPotential (uniformMeasure (-1 : ℝ) 1) z) :=
      (continuous_const.mul continuous_logPotential_uniformMeasure).upperSemicontinuous
    have hlsc_neg : UpperSemicontinuous (fun z : ℂ ↦ -logPotential ν z) := (hlsc hν_le).neg
    simpa only [sub_eq_add_neg] using hcont_c.add hlsc_neg
  exact continuous_iff_lower_upperSemicontinuous.mpr ⟨hlsc hμ, husc⟩

/-- Specialization of `continuous_logPotential_of_le_smul_uniformMeasure` to
`μ ≤ uniformMeasure (-1) 1`. -/
theorem continuous_logPotential_of_le_uniformMeasure {μ : Measure ℝ}
    (hμ : μ ≤ uniformMeasure (-1 : ℝ) 1) : Continuous (logPotential μ) :=
  continuous_logPotential_of_le_smul_uniformMeasure (c := 1) (by simpa using hμ)

/-! ### Part 2: Harmonicity off compact support and subharmonicity -/

private lemma exists_pos_le_norm_sub_on_compact_of_disjoint
    {K : Set ℂ} {L : Set ℝ} (hK : IsCompact K) (hL : IsCompact L)
    (hdisj : Disjoint K (Complex.ofReal '' L)) :
    ∃ δ > 0, ∀ z ∈ K, ∀ t ∈ L, δ ≤ ‖z - (t : ℂ)‖ := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨1, one_pos, fun _ h ↦ h.elim⟩
  rcases L.eq_empty_or_nonempty with rfl | hLne
  · exact ⟨1, one_pos, fun _ _ _ h ↦ h.elim⟩
  obtain ⟨⟨z₀, t₀⟩, ⟨hz₀, ht₀⟩, hmin⟩ := (hK.prod hL).exists_isMinOn (hKne.prod hLne)
    (by fun_prop : Continuous fun p : ℂ × ℝ ↦ ‖p.1 - (p.2 : ℂ)‖).continuousOn
  have hpos : 0 < ‖z₀ - (t₀ : ℂ)‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ (Set.disjoint_left.mp hdisj hz₀) ⟨t₀, ht₀, h.symm⟩)
  exact ⟨‖z₀ - (t₀ : ℂ)‖, hpos, fun z hz t ht ↦ isMinOn_iff.mp hmin (z, t) ⟨hz, ht⟩⟩

private lemma integrable_neg_log_norm_sub_of_compl_null {η : Measure ℝ} [IsFiniteMeasure η]
    {K : Set ℝ} (hK : IsCompact K) (hη : η Kᶜ = 0) {z : ℂ} (hz : z ∉ Complex.ofReal '' K) :
    Integrable (fun t : ℝ ↦ -Real.log ‖z - (t : ℂ)‖) η := by
  have hcont : ContinuousOn (fun t : ℝ ↦ -Real.log ‖z - (t : ℂ)‖) K := fun t ht ↦
    (((ContinuousAt.norm (by fun_prop) : ContinuousAt (fun s : ℝ ↦ ‖z - (s : ℂ)‖) t).log
      (norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ hz ⟨t, ht, h.symm⟩)).ne').neg).continuousWithinAt
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hcont
  refine Integrable.of_bound (by fun_prop : Measurable fun t : ℝ ↦
    -Real.log ‖z - (t : ℂ)‖).aestronglyMeasurable C ?_
  filter_upwards [mem_ae_iff.mpr hη] with t ht using hC t ht

/-- For any finite measure `η` supported on a compact set `K ⊂ ℝ`, `logPotential η` is continuous
on `(Complex.ofReal '' K)ᶜ`. -/
theorem continuousOn_logPotential_compl {η : Measure ℝ} [IsFiniteMeasure η]
    {K : Set ℝ} (hK : IsCompact K) (hη : η Kᶜ = 0) :
    ContinuousOn (logPotential η) (Complex.ofReal '' K)ᶜ := by
  intro z₀ hz₀
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp
    (hK.image Complex.continuous_ofReal).isClosed.isOpen_compl z₀ hz₀
  have hcb : closedBall z₀ (r / 2) ⊆ (Complex.ofReal '' K)ᶜ :=
    (closedBall_subset_ball (half_lt_self hr)).trans hball
  obtain ⟨δ, hδ, hδle⟩ := exists_pos_le_norm_sub_on_compact_of_disjoint
    (isCompact_closedBall z₀ (r / 2)) hK (Set.subset_compl_iff_disjoint_right.mp hcb)
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  let M : ℝ := max |Real.log δ| |Real.log (‖z₀‖ + r / 2 + R + 1)|
  have hpot_eq : logPotential η = fun z : ℂ ↦ ∫ t : ℝ, -Real.log ‖z - (t : ℂ)‖ ∂η :=
    funext fun z ↦ logPotential_def η z
  rw [hpot_eq]
  refine (continuousAt_of_dominated (bound := fun _ ↦ M)
    (Eventually.of_forall fun z ↦ (by fun_prop : Measurable fun t : ℝ ↦
      -Real.log ‖z - (t : ℂ)‖).aestronglyMeasurable) ?_ (integrable_const M) ?_).continuousWithinAt
  · filter_upwards [closedBall_mem_nhds z₀ (half_pos hr)] with z hz
    filter_upwards [mem_ae_iff.mpr hη] with t ht
    exact norm_neg_log_norm_sub_le_of_bounds hδ hz (by rw [Complex.norm_real]; exact hR t ht)
      (hδle z hz t ht) rfl
  · filter_upwards [mem_ae_iff.mpr hη] with t ht
    have hne : z₀ - (t : ℂ) ≠ 0 := sub_ne_zero.mpr fun h ↦ hz₀ ⟨t, ht, h.symm⟩
    exact ((ContinuousAt.norm (by fun_prop) : ContinuousAt (fun z : ℂ ↦ ‖z - (t : ℂ)‖) z₀).log
      (norm_pos_iff.mpr hne).ne').neg

/-- **Harmonicity off compact support**
(`(i)`):
for any finite measure `η` supported on a compact set `K ⊂ ℝ`, `logPotential η` is harmonic on
`(Complex.ofReal '' K)ᶜ`. -/
theorem harmonicOnNhd_logPotential_compl {η : Measure ℝ} [IsFiniteMeasure η]
    {K : Set ℝ} (hK : IsCompact K) (hη : η Kᶜ = 0) :
    HarmonicOnNhd (logPotential η) (Complex.ofReal '' K)ᶜ := by
  have hopen : IsOpen (Complex.ofReal '' K)ᶜ :=
    (hK.image Complex.continuous_ofReal).isClosed.isOpen_compl
  refine TauCeti.harmonicOnNhd_of_setAverage_ball_eq (μ := volume) hopen
    (continuousOn_logPotential_compl hK hη) fun z₀ hz₀ ↦ ?_
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen z₀ hz₀
  refine Eventually.frequently ?_
  filter_upwards [Ioo_mem_nhdsGT hr] with ρ hρ
  have hcb : closedBall z₀ ρ ⊆ (Complex.ofReal '' K)ᶜ :=
    (closedBall_subset_ball hρ.2).trans hball
  have hpos_vol : 0 < volume.real (ball z₀ ρ) := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos (measure_ball_pos volume z₀ hρ.1).ne' measure_ball_lt_top.ne
  rw [setAverage_eq, smul_eq_mul, inv_mul_eq_iff_eq_mul₀ hpos_vol.ne']
  obtain ⟨δ, hδ, hδle⟩ := exists_pos_le_norm_sub_on_compact_of_disjoint
    (isCompact_closedBall z₀ ρ) hK (Set.subset_compl_iff_disjoint_right.mp hcb)
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  let M : ℝ := max |Real.log δ| |Real.log (‖z₀‖ + ρ + R + 1)|
  have : IsFiniteMeasure (volume.restrict (ball z₀ ρ)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have hmeas_prod : AEStronglyMeasurable (fun p : ℂ × ℝ ↦ -Real.log ‖p.1 - (p.2 : ℂ)‖)
      ((volume.restrict (ball z₀ ρ)).prod η) :=
    (by fun_prop : Measurable fun p : ℂ × ℝ ↦
      -Real.log ‖p.1 - (p.2 : ℂ)‖).aestronglyMeasurable
  have hint_prod : Integrable (fun p : ℂ × ℝ ↦ -Real.log ‖p.1 - (p.2 : ℂ)‖)
      ((volume.restrict (ball z₀ ρ)).prod η) := by
    rw [integrable_prod_iff hmeas_prod]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
      exact integrable_neg_log_norm_sub_of_compl_null hK hη
        (fun h ↦ hcb (ball_subset_closedBall hy) h)
    · refine Integrable.of_bound hmeas_prod.norm.integral_prod_right' (M * η.real Set.univ) ?_
      filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      calc ∫ t : ℝ, ‖-Real.log ‖y - (t : ℂ)‖‖ ∂η
          ≤ ∫ _t : ℝ, M ∂η := by
            refine integral_mono_ae ((integrable_neg_log_norm_sub_of_compl_null hK hη
              (fun h ↦ hcb (ball_subset_closedBall hy) h)).norm) (integrable_const M) ?_
            filter_upwards [mem_ae_iff.mpr hη] with t ht
            exact norm_neg_log_norm_sub_le_of_bounds hδ (ball_subset_closedBall hy)
              (by rw [Complex.norm_real]; exact hR t ht)
              (hδle y (ball_subset_closedBall hy) t ht) rfl
        _ = M * η.real Set.univ := by simp [smul_eq_mul, mul_comm]
  calc ∫ y in ball z₀ ρ, logPotential η y ∂volume
      = ∫ y, (∫ t, -Real.log ‖y - (t : ℂ)‖ ∂η) ∂(volume.restrict (ball z₀ ρ)) := by
        simp_rw [logPotential_def]
    _ = ∫ t, (∫ y in ball z₀ ρ, -Real.log ‖y - (t : ℂ)‖ ∂volume) ∂η :=
        integral_integral_swap hint_prod
    _ = ∫ t, (volume.real (ball z₀ ρ) * (-Real.log ‖z₀ - (t : ℂ)‖)) ∂η := by
        refine integral_congr_ae ?_
        filter_upwards [mem_ae_iff.mpr hη] with t ht
        have hharm : HarmonicOnNhd (fun y : ℂ ↦ -Real.log ‖y - (t : ℂ)‖) (closedBall z₀ ρ) := by
          intro y hy
          have hne : y - (t : ℂ) ≠ 0 := sub_ne_zero.mpr fun h ↦ hcb hy ⟨t, ht, h.symm⟩
          exact ((AnalyticAt.sub analyticAt_id analyticAt_const).harmonicAt_log_norm hne).neg
        have havg := hharm.setAverage_ball_eq hρ.1 (μ := volume)
        rw [setAverage_eq, smul_eq_mul] at havg
        exact (inv_mul_eq_iff_eq_mul₀ hpos_vol.ne').mp havg
    _ = volume.real (ball z₀ ρ) * logPotential η z₀ := by
        rw [integral_const_mul, logPotential_def]

private lemma integrableOn_ball_abs_log_norm (R : ℝ) :
    IntegrableOn (fun u : ℂ ↦ |Real.log ‖u‖|) (ball (0 : ℂ) R) volume := by
  rcases le_or_gt R 0 with hR | hR
  · simp [Metric.ball_eq_empty.mpr hR]
  let S : Set (ℝ × ℝ) := Icc (-R) R ×ˢ Icc (-R) R
  have hint_prod : IntegrableOn (fun p : ℝ × ℝ ↦ |Real.log ‖(p.1 : ℂ) + p.2 * Complex.I‖|)
      S volume := by
    have hvol : (volume.restrict S) =
        (volume.restrict (Icc (-R) R)).prod (volume.restrict (Icc (-R) R)) := by
      dsimp only [S]
      rw [Measure.volume_eq_prod ℝ ℝ, Measure.prod_restrict]
    rw [IntegrableOn, hvol]
    have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ |Real.log ‖(p.1 : ℂ) + p.2 * Complex.I‖|)
        ((volume.restrict (Icc (-R) R)).prod (volume.restrict (Icc (-R) R))) :=
      (by fun_prop : Measurable fun p : ℝ × ℝ ↦
        |Real.log ‖(p.1 : ℂ) + p.2 * Complex.I‖|).aestronglyMeasurable
    have hbd_ae (y : ℝ) (hy : y ∈ Icc (-R) R) :
        ∀ᵐ x : ℝ ∂(volume.restrict (Icc (-R) R)),
          ‖|Real.log ‖(x : ℂ) + y * Complex.I‖|‖ ≤ |Real.log x| + |Real.log (2 * R)| := by
      filter_upwards [ae_restrict_mem measurableSet_Icc,
        ae_restrict_of_ae (Measure.ae_ne volume (0 : ℝ))] with x hx hx0
      have hre_pos : 0 < |x| := abs_pos.mpr hx0
      have hre_le : |x| ≤ ‖(x : ℂ) + y * Complex.I‖ := by
        simpa using Complex.abs_re_le_norm ((x : ℂ) + y * Complex.I)
      have hhi : ‖(x : ℂ) + y * Complex.I‖ ≤ 2 * R := by
        have hxR : |x| ≤ R := abs_le.mpr hx
        have hyR : |y| ≤ R := abs_le.mpr hy
        calc ‖(x : ℂ) + y * Complex.I‖
            ≤ ‖(x : ℂ)‖ + ‖(y : ℂ) * Complex.I‖ := norm_add_le _ _
          _ = |x| + |y| := by simp [Complex.norm_real, Real.norm_eq_abs]
          _ ≤ 2 * R := by linarith
      have hlog_lo : Real.log x ≤ Real.log ‖(x : ℂ) + y * Complex.I‖ := by
        rw [← Real.log_abs x]; exact Real.log_le_log hre_pos hre_le
      have hlog_hi : Real.log ‖(x : ℂ) + y * Complex.I‖ ≤ Real.log (2 * R) :=
        Real.log_le_log (hre_pos.trans_le hre_le) hhi
      rw [Real.norm_eq_abs, abs_abs, abs_le]
      exact ⟨by linarith [neg_abs_le (Real.log x), abs_nonneg (Real.log (2 * R))],
        by linarith [le_abs_self (Real.log (2 * R)), abs_nonneg (Real.log x)]⟩
    have hii_bd : IntervalIntegrable (fun x : ℝ ↦ |Real.log x| + |Real.log (2 * R)|)
        volume (-R) R :=
      (intervalIntegral.intervalIntegrable_log' (a := -R) (b := R)).abs.add intervalIntegrable_const
    have hon_bd : IntegrableOn (fun x : ℝ ↦ |Real.log x| + |Real.log (2 * R)|)
        (Icc (-R) R) volume := by
      rw [IntegrableOn, ← Measure.restrict_congr_set Ioc_ae_eq_Icc]
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mp hii_bd
    have hint_x (y : ℝ) (hy : y ∈ Icc (-R) R) :
        Integrable (fun x : ℝ ↦ |Real.log ‖(x : ℂ) + y * Complex.I‖|)
          (volume.restrict (Icc (-R) R)) :=
      hon_bd.mono' (by fun_prop : Measurable fun x : ℝ ↦
        |Real.log ‖(x : ℂ) + y * Complex.I‖|).aestronglyMeasurable
        ((hbd_ae y hy).mono fun x hx ↦ by simpa [Real.norm_eq_abs] using hx)
    rw [integrable_prod_iff' hmeas]
    refine ⟨ae_restrict_of_forall_mem measurableSet_Icc hint_x, ?_⟩
    let C : ℝ := ∫ x in Icc (-R) R, (|Real.log x| + |Real.log (2 * R)|) ∂volume
    have : IsFiniteMeasure (volume.restrict (Icc (-R) R)) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
    refine Integrable.of_bound hmeas.norm.prod_swap.integral_prod_right' C ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    exact integral_mono_ae (hint_x y hy).norm hon_bd (hbd_ae y hy)
  have heq_fn : (fun p : ℝ × ℝ ↦ |Real.log ‖(p.1 : ℂ) + p.2 * Complex.I‖|) =
      (fun u : ℂ ↦ |Real.log ‖u‖|) ∘ Complex.measurableEquivRealProd.symm := by
    ext ⟨x, y⟩
    have hmk : Complex.measurableEquivRealProd.symm (x, y) = (x : ℂ) + y * Complex.I := by
      apply Complex.ext <;> simp
    rw [Function.comp_apply, hmk]
  have hint_pre : IntegrableOn (fun u : ℂ ↦ |Real.log ‖u‖|)
      (Complex.measurableEquivRealProd.symm '' S) volume := by
    rw [(Complex.volume_preserving_equiv_real_prod.symm.integrableOn_image
      Complex.measurableEquivRealProd.symm.measurableEmbedding), ← heq_fn]
    exact hint_prod
  refine hint_pre.mono_set fun u hu ↦ ?_
  rw [mem_ball_zero_iff] at hu
  refine ⟨(u.re, u.im), ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ?_⟩
  · linarith [neg_abs_le u.re, Complex.abs_re_le_norm u]
  · linarith [le_abs_self u.re, Complex.abs_re_le_norm u]
  · linarith [neg_abs_le u.im, Complex.abs_im_le_norm u]
  · linarith [le_abs_self u.im, Complex.abs_im_le_norm u]
  · apply Complex.ext <;> simp

private lemma integrableOn_ball_abs_log_norm_sub (z₀ a : ℂ) (ρ : ℝ) :
    IntegrableOn (fun y : ℂ ↦ |Real.log ‖y - a‖|) (ball z₀ ρ) volume := by
  have hmp : MeasurePreserving (Homeomorph.addRight (-a)) volume volume := by
    simpa only [Homeomorph.coe_addRight, ← sub_eq_add_neg] using
      measurePreserving_sub_right volume a
  have hcomp : IntegrableOn (fun y : ℂ ↦ |Real.log ‖y - a‖|) (ball a (‖z₀ - a‖ + ρ)) volume := by
    have heq : (fun y : ℂ ↦ |Real.log ‖y - a‖|) =
        (fun u : ℂ ↦ |Real.log ‖u‖|) ∘ Homeomorph.addRight (-a) := by
      ext y; simp [sub_eq_add_neg]
    have hpre : Homeomorph.addRight (-a) ⁻¹' ball (0 : ℂ) (‖z₀ - a‖ + ρ) =
        ball a (‖z₀ - a‖ + ρ) := by
      ext y; simp [mem_ball, dist_eq_norm, sub_eq_add_neg]
    rw [heq, ← hpre]
    exact (hmp.integrableOn_comp_preimage (Homeomorph.addRight (-a)).measurableEmbedding).mpr
      (integrableOn_ball_abs_log_norm (‖z₀ - a‖ + ρ))
  refine hcomp.mono_set fun y hy ↦ ?_
  rw [mem_ball, dist_eq_norm] at hy ⊢
  calc ‖y - a‖ = ‖(y - z₀) + (z₀ - a)‖ := by ring_nf
    _ ≤ ‖y - z₀‖ + ‖z₀ - a‖ := norm_add_le _ _
    _ < ρ + ‖z₀ - a‖ := by linarith
    _ = ‖z₀ - a‖ + ρ := by ring

private lemma log_norm_sub_le_setAverage_ball {z₀ a : ℂ} (hza : z₀ ≠ a) {ρ : ℝ} (hρ : 0 < ρ) :
    Real.log ‖z₀ - a‖ ≤ ⨍ y in ball z₀ ρ, Real.log ‖y - a‖ ∂volume := by
  have hpos_vol : 0 < volume.real (ball z₀ ρ) := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos (measure_ball_pos volume z₀ hρ).ne' measure_ball_lt_top.ne
  let ε : ℕ → ℝ := fun m ↦ ((m : ℝ) + 1)⁻¹
  let hε : ℕ → ℂ → ℝ := fun m w ↦
    Real.log (1 + ‖((Real.sqrt (ε m) : ℝ)⁻¹ : ℂ) * (w - a)‖ ^ 2)
  let φ : ℕ → ℂ → ℝ := fun m w ↦ (1 / 2 : ℝ) * (Real.log (ε m) + hε m w)
  have hφ_eq (m : ℕ) (w : ℂ) : φ m w = (1 / 2 : ℝ) * Real.log (‖w - a‖ ^ 2 + ε m) := by
    have hε_pos : 0 < ε m := by dsimp only [ε]; positivity
    have hsqrt_pos : 0 < Real.sqrt (ε m) := Real.sqrt_pos.mpr hε_pos
    have hnsq : ‖((Real.sqrt (ε m) : ℝ)⁻¹ : ℂ) * (w - a)‖ ^ 2 = (ε m)⁻¹ * ‖w - a‖ ^ 2 := by
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsqrt_pos,
        mul_pow, inv_pow, Real.sq_sqrt hε_pos.le]
    have hprod : ε m * (1 + ‖((Real.sqrt (ε m) : ℝ)⁻¹ : ℂ) * (w - a)‖ ^ 2) =
        ‖w - a‖ ^ 2 + ε m := by
      rw [hnsq]; field_simp [hε_pos.ne']; ring
    dsimp only [φ, hε]
    rw [← hprod, Real.log_mul hε_pos.ne' (by positivity)]
  have hsub_m (m : ℕ) : φ m z₀ ≤ ⨍ y in ball z₀ ρ, φ m y ∂volume := by
    have hε_pos : 0 < ε m := by dsimp only [ε]; positivity
    let g : ℂ → ℂ := fun w ↦ ((Real.sqrt (ε m) : ℝ)⁻¹ : ℂ) * (w - a)
    have hg_an (w : ℂ) : AnalyticAt ℂ g w :=
      analyticAt_const.mul (analyticAt_id.sub analyticAt_const)
    have hh_cd : ContDiffOn ℝ 2 (hε m) (ball z₀ ρ) := fun w _ ↦ by
      have hgn : ContDiffAt ℝ 2 (fun u : ℂ ↦ ‖g u‖ ^ 2) w :=
        ((hg_an w).contDiffAt.restrict_scalars ℝ).norm_sq ℝ
      have hq : ContDiffAt ℝ 2 (fun u : ℂ ↦ 1 + ‖g u‖ ^ 2) w := contDiffAt_const.add hgn
      exact (hq.log (by positivity)).contDiffWithinAt
    have hh_cont : ContinuousOn (hε m) (closedBall z₀ ρ) :=
      (Continuous.log (by fun_prop) fun _ ↦ by positivity).continuousOn
    have hh_lap (w : ℂ) (_ : w ∈ ball z₀ ρ) : 0 ≤ Δ (hε m) w := by
      rw [TauCeti.laplacian_log_one_add_norm_sq_of_analyticAt (hg_an w)]
      positivity
    have havg :=
      TauCeti.le_setAverage_ball_of_laplacian_nonneg (μ := volume) hh_cd hh_cont hh_lap hρ
    have hint_h : IntegrableOn (hε m) (ball z₀ ρ) volume :=
      (hh_cont.integrableOn_compact (isCompact_closedBall z₀ ρ)).mono_set ball_subset_closedBall
    have hconst_int : IntegrableOn (fun _ : ℂ ↦ Real.log (ε m)) (ball z₀ ρ) volume :=
      integrableOn_const measure_ball_lt_top.ne
    have hadd_avg : ⨍ y in ball z₀ ρ, φ m y ∂volume =
        (1 / 2 : ℝ) * (Real.log (ε m) + ⨍ y in ball z₀ ρ, hε m y ∂volume) := by
      rw [show (fun y ↦ φ m y) = fun y ↦ (1 / 2 : ℝ) * (Real.log (ε m) + hε m y) from rfl,
        setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul, integral_const_mul,
        integral_add hconst_int hint_h, setIntegral_const, smul_eq_mul]
      field_simp [hpos_vol.ne']
    dsimp only [φ]
    rw [hadd_avg]
    linarith
  have hz₀_tend : Tendsto (fun m : ℕ ↦ φ m z₀) atTop (𝓝 (Real.log ‖z₀ - a‖)) := by
    have hpos : 0 < ‖z₀ - a‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hza))
    have hε_tend : Tendsto ε atTop (𝓝 0) := by
      simpa only [ε, ← one_div] using tendsto_one_div_add_atTop_nhds_zero_nat
    have harg : Tendsto (fun m : ℕ ↦ ‖z₀ - a‖ ^ 2 + ε m) atTop (𝓝 (‖z₀ - a‖ ^ 2)) := by
      simpa using tendsto_const_nhds.add hε_tend
    have hhalf := ((Real.continuousAt_log hpos.ne').tendsto.comp harg).const_mul (1 / 2 : ℝ)
    rw [Real.log_pow, show (1 / 2 : ℝ) * ((2 : ℕ) * Real.log ‖z₀ - a‖) =
      Real.log ‖z₀ - a‖ by push_cast; ring] at hhalf
    exact hhalf.congr fun m ↦ (hφ_eq m z₀).symm
  let R₀ : ℝ := ‖z₀ - a‖ + ρ + 1
  let B : ℂ → ℝ := fun y ↦ |Real.log ‖y - a‖| + (1 / 2 : ℝ) * |Real.log (R₀ ^ 2 + 1)|
  have hB_int : Integrable B (volume.restrict (ball z₀ ρ)) :=
    (integrableOn_ball_abs_log_norm_sub z₀ a ρ).add (integrableOn_const measure_ball_lt_top.ne)
  have havg_tend : Tendsto (fun m : ℕ ↦ ⨍ y in ball z₀ ρ, φ m y ∂volume) atTop
      (𝓝 (⨍ y in ball z₀ ρ, Real.log ‖y - a‖ ∂volume)) := by
    simp_rw [setAverage_eq, smul_eq_mul]
    refine Tendsto.const_mul (volume.real (ball z₀ ρ))⁻¹ ?_
    refine tendsto_integral_of_dominated_convergence B ?_ hB_int ?_ ?_
    · refine fun m ↦ Continuous.aestronglyMeasurable ?_
      have heq_m : φ m = fun y ↦ (1 / 2 : ℝ) * Real.log (‖y - a‖ ^ 2 + ε m) := funext (hφ_eq m)
      rw [heq_m]
      refine continuous_const.mul (Continuous.log (by fun_prop) fun y ↦ ?_)
      have hε_pos : 0 < ε m := by dsimp only [ε]; positivity
      positivity
    · intro m
      filter_upwards [ae_restrict_mem measurableSet_ball,
        ae_restrict_of_ae (Measure.ae_ne volume a)] with y hy hya
      rw [hφ_eq m y, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2)]
      have hε_pos : 0 < ε m := by dsimp only [ε]; positivity
      have hε_le : ε m ≤ 1 := by dsimp only [ε]; exact inv_le_one_of_one_le₀ (by linarith)
      have hyn : ‖y - a‖ ≤ R₀ := by
        rw [mem_ball, dist_eq_norm] at hy
        calc ‖y - a‖ = ‖(y - z₀) + (z₀ - a)‖ := by ring_nf
          _ ≤ ‖y - z₀‖ + ‖z₀ - a‖ := norm_add_le _ _
          _ ≤ R₀ := by dsimp only [R₀]; linarith
      have hy_pos : 0 < ‖y - a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hya)
      have hlo : 2 * Real.log ‖y - a‖ ≤ Real.log (‖y - a‖ ^ 2 + ε m) := by
        rw [show (2 : ℝ) * Real.log ‖y - a‖ = Real.log (‖y - a‖ ^ 2) by rw [Real.log_pow]; norm_num]
        exact Real.log_le_log (sq_pos_of_pos hy_pos) (by linarith)
      have hhi : Real.log (‖y - a‖ ^ 2 + ε m) ≤ Real.log (R₀ ^ 2 + 1) :=
        Real.log_le_log (by positivity) (by nlinarith [norm_nonneg (y - a), hyn, hε_le])
      have habs_log : |Real.log (‖y - a‖ ^ 2 + ε m)| ≤
          2 * |Real.log ‖y - a‖| + |Real.log (R₀ ^ 2 + 1)| := by
        rw [abs_le]
        exact ⟨by linarith [neg_abs_le (Real.log ‖y - a‖), abs_nonneg (Real.log (R₀ ^ 2 + 1))],
          by linarith [le_abs_self (Real.log (R₀ ^ 2 + 1)), abs_nonneg (Real.log ‖y - a‖)]⟩
      dsimp only [B]
      linarith
    · filter_upwards [ae_restrict_of_ae (Measure.ae_ne volume a)] with y hya
      have hpos : 0 < ‖y - a‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hya))
      have hε_tend : Tendsto ε atTop (𝓝 0) := by
        simpa only [ε, ← one_div] using tendsto_one_div_add_atTop_nhds_zero_nat
      have harg : Tendsto (fun m : ℕ ↦ ‖y - a‖ ^ 2 + ε m) atTop (𝓝 (‖y - a‖ ^ 2)) := by
        simpa using tendsto_const_nhds.add hε_tend
      have hhalf := ((Real.continuousAt_log hpos.ne').tendsto.comp harg).const_mul (1 / 2 : ℝ)
      rw [Real.log_pow, show (1 / 2 : ℝ) * ((2 : ℕ) * Real.log ‖y - a‖) =
        Real.log ‖y - a‖ by push_cast; ring] at hhalf
      exact hhalf.congr fun m ↦ (hφ_eq m y).symm
  exact le_of_tendsto_of_tendsto hz₀_tend havg_tend (Eventually.of_forall hsub_m)

private lemma integral_abs_log_norm_sub_uniformMeasure_le (z : ℂ) {L : ℝ} (hL : ‖z‖ ≤ L) :
    ∫ t : ℝ, |Real.log ‖z - (t : ℂ)‖| ∂(uniformMeasure (-1 : ℝ) 1) ≤
      (2 : ℝ)⁻¹ * (∫ u in Icc (-(L + 1)) (L + 1), |Real.log u| ∂volume) +
        Real.log (L + 1) := by
  have hL_nn : 0 ≤ L := (norm_nonneg z).trans hL
  have hint_u := (integrable_neg_log_norm_sub_uniformMeasure z).norm
  have hbd_vol : IntegrableOn (fun t : ℝ ↦ |Real.log (t - z.re)| + Real.log (L + 1))
      (Icc (-1 : ℝ) 1) volume := by
    have hii : IntervalIntegrable (fun t : ℝ ↦ |Real.log (t - z.re)| + Real.log (L + 1))
        volume (-1 : ℝ) 1 := by
      have h := (intervalIntegral.intervalIntegrable_log'
        (a := -1 - z.re) (b := 1 - z.re)).comp_sub_right z.re
      rw [sub_add_cancel, sub_add_cancel] at h
      exact h.abs.add intervalIntegrable_const
    rw [IntegrableOn, ← Measure.restrict_congr_set Ioc_ae_eq_Icc]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (-1 : ℝ) ≤ 1)).mp hii
  have hzre : |z.re| ≤ L := (Complex.abs_re_le_norm z).trans hL
  have hlog_z1 : |Real.log (‖z‖ + 1)| ≤ Real.log (L + 1) := by
    rw [abs_of_nonneg (Real.log_nonneg (by linarith [norm_nonneg z]))]
    exact Real.log_le_log (by linarith [norm_nonneg z]) (by linarith)
  have hle_ae : ∀ᵐ t : ℝ ∂(volume.restrict (Icc (-1 : ℝ) 1)),
      |Real.log ‖z - (t : ℂ)‖| ≤ |Real.log (t - z.re)| + Real.log (L + 1) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc,
      ae_restrict_of_ae (Measure.ae_ne volume z.re)] with t ht htz
    simpa [abs_neg] using (abs_neg_log_norm_sub_le z ht htz).trans (add_le_add_right hlog_z1 _)
  have hint_z_vol : IntegrableOn (fun t : ℝ ↦ |Real.log ‖z - (t : ℂ)‖|)
      (Icc (-1 : ℝ) 1) volume := by
    rw [uniformMeasure_neg_one_one_eq_smul_Icc] at hint_u
    simpa only [IntegrableOn, Real.norm_eq_abs, abs_neg] using
      (integrable_smul_measure (by norm_num : (2 : ℝ≥0∞)⁻¹ ≠ 0)
        (by norm_num : (2 : ℝ≥0∞)⁻¹ ≠ ⊤)).mp hint_u
  have hsub_icc : Icc (-1 - z.re) (1 - z.re) ⊆ Icc (-(L + 1)) (L + 1) := fun u hu ↦
    ⟨by linarith [(abs_le.mp hzre).2, hu.1], by linarith [(abs_le.mp hzre).1, hu.2]⟩
  have hii_big : IntervalIntegrable (fun u : ℝ ↦ |Real.log u|) volume (-(L + 1)) (L + 1) :=
    (intervalIntegral.intervalIntegrable_log' (a := -(L + 1)) (b := L + 1)).abs
  have hon_big : IntegrableOn (fun u : ℝ ↦ |Real.log u|) (Icc (-(L + 1)) (L + 1)) volume := by
    rw [IntegrableOn, ← Measure.restrict_congr_set Ioc_ae_eq_Icc]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mp hii_big
  have hshift : ∫ t in Icc (-1 : ℝ) 1, |Real.log (t - z.re)| ∂volume =
      ∫ u in Icc (-1 - z.re) (1 - z.re), |Real.log u| ∂volume := by
    rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc, ← Measure.restrict_congr_set Ioc_ae_eq_Icc,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      ← intervalIntegral.integral_of_le (by linarith : -1 - z.re ≤ 1 - z.re),
      intervalIntegral.integral_comp_sub_right (fun u : ℝ ↦ |Real.log u|) z.re]
  have hmono_set : ∫ u in Icc (-1 - z.re) (1 - z.re), |Real.log u| ∂volume ≤
      ∫ u in Icc (-(L + 1)) (L + 1), |Real.log u| ∂volume :=
    setIntegral_mono_set hon_big (Eventually.of_forall fun _ ↦ abs_nonneg _)
      (Eventually.of_forall fun _ hu ↦ hsub_icc hu)
  have hadd_vol : ∫ t in Icc (-1 : ℝ) 1, (|Real.log (t - z.re)| + Real.log (L + 1)) ∂volume =
      (∫ t in Icc (-1 : ℝ) 1, |Real.log (t - z.re)| ∂volume) + (2 : ℝ) * Real.log (L + 1) := by
    have hii_1 : IntervalIntegrable (fun t : ℝ ↦ |Real.log (t - z.re)|) volume (-1 : ℝ) 1 := by
      have h := (intervalIntegral.intervalIntegrable_log'
        (a := -1 - z.re) (b := 1 - z.re)).comp_sub_right z.re
      rw [sub_add_cancel, sub_add_cancel] at h
      exact h.abs
    have hon_1 : IntegrableOn (fun t : ℝ ↦ |Real.log (t - z.re)|) (Icc (-1 : ℝ) 1) volume := by
      rw [IntegrableOn, ← Measure.restrict_congr_set Ioc_ae_eq_Icc]
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (-1 : ℝ) ≤ 1)).mp hii_1
    rw [integral_add hon_1 (integrableOn_const (by simp)), setIntegral_const,
      smul_eq_mul, measureReal_def, Real.volume_Icc]
    norm_num
  calc ∫ t : ℝ, |Real.log ‖z - (t : ℂ)‖| ∂(uniformMeasure (-1 : ℝ) 1)
      = (2 : ℝ)⁻¹ * ∫ t in Icc (-1 : ℝ) 1, |Real.log ‖z - (t : ℂ)‖| ∂volume := by
        rw [uniformMeasure_neg_one_one_eq_smul_Icc, integral_smul_measure]; simp [smul_eq_mul]
    _ ≤ (2 : ℝ)⁻¹ * ∫ t in Icc (-1 : ℝ) 1, (|Real.log (t - z.re)| + Real.log (L + 1)) ∂volume :=
        mul_le_mul_of_nonneg_left (integral_mono_ae hint_z_vol hbd_vol hle_ae) (by positivity)
    _ = (2 : ℝ)⁻¹ * (∫ u in Icc (-1 - z.re) (1 - z.re), |Real.log u| ∂volume +
          2 * Real.log (L + 1)) := by rw [hadd_vol, hshift]
    _ ≤ (2 : ℝ)⁻¹ * (∫ u in Icc (-(L + 1)) (L + 1), |Real.log u| ∂volume +
          2 * Real.log (L + 1)) :=
        mul_le_mul_of_nonneg_left (add_le_add hmono_set le_rfl) (by positivity)
    _ = (2 : ℝ)⁻¹ * (∫ u in Icc (-(L + 1)) (L + 1), |Real.log u| ∂volume) + Real.log (L + 1) := by
        ring

/-- **Subharmonicity of `-U^\mu`** (`(ii)`):
for any `μ ≤ (c: ℝ≥0∞) • uniformMeasure (-1) 1`, `-logPotential μ` is subharmonic everywhere
on `ℂ`. -/
theorem subharmonicOn_neg_logPotential {μ : Measure ℝ} {c : ℝ≥0}
    (hμ : μ ≤ (c : ℝ≥0∞) • uniformMeasure (-1 : ℝ) 1) :
    TauCeti.SubharmonicOn (fun z : ℂ ↦ -logPotential μ z) Set.univ := by
  have : IsFiniteMeasure μ := isFiniteMeasure_of_le_smul_uniformMeasure hμ
  have hns := nullSingletonClass_of_le_smul_uniformMeasure hμ
  refine ⟨(continuous_logPotential_of_le_smul_uniformMeasure hμ).neg.continuousOn, fun z₀ _ ↦ ?_⟩
  refine Eventually.frequently ?_
  filter_upwards [self_mem_nhdsWithin] with ρ hρ
  have hpos_vol : 0 < volume.real (ball z₀ ρ) := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos (measure_ball_pos volume z₀ hρ).ne' measure_ball_lt_top.ne
  rw [setAverage_eq, smul_eq_mul, le_inv_mul_iff₀ hpos_vol]
  let L : ℝ := ‖z₀‖ + ρ
  let M_u : ℝ := (2 : ℝ)⁻¹ * (∫ u in Icc (-(L + 1)) (L + 1), |Real.log u| ∂volume) +
    Real.log (L + 1)
  let M : ℝ := (c : ℝ) * M_u
  have : IsFiniteMeasure (volume.restrict (ball z₀ ρ)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have hmeas_prod : AEStronglyMeasurable (fun p : ℂ × ℝ ↦ Real.log ‖p.1 - (p.2 : ℂ)‖)
      ((volume.restrict (ball z₀ ρ)).prod μ) :=
    (by fun_prop : Measurable fun p : ℂ × ℝ ↦
      Real.log ‖p.1 - (p.2 : ℂ)‖).aestronglyMeasurable
  have hint_prod : Integrable (fun p : ℂ × ℝ ↦ Real.log ‖p.1 - (p.2 : ℂ)‖)
      ((volume.restrict (ball z₀ ρ)).prod μ) := by
    rw [integrable_prod_iff hmeas_prod]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
      exact (integrable_neg_log_norm_sub_of_le_smul_uniformMeasure hμ y).neg.congr
        (Eventually.of_forall fun _ ↦ neg_neg _)
    · refine Integrable.of_bound hmeas_prod.norm.integral_prod_right' M ?_
      filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
      have hy_bd : ‖y‖ ≤ L := by
        rw [mem_ball, dist_eq_norm] at hy
        calc ‖y‖ = ‖(y - z₀) + z₀‖ := by ring_nf
          _ ≤ ‖y - z₀‖ + ‖z₀‖ := norm_add_le _ _
          _ ≤ L := by dsimp only [L]; linarith
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      have hint_u_abs := (integrable_neg_log_norm_sub_uniformMeasure y).norm
      have hstep : ∫ t : ℝ, ‖Real.log ‖y - (t : ℂ)‖‖ ∂μ ≤
          (c : ℝ) * ∫ t : ℝ, |Real.log ‖y - (t : ℂ)‖| ∂(uniformMeasure (-1 : ℝ) 1) := by
        calc ∫ t : ℝ, ‖Real.log ‖y - (t : ℂ)‖‖ ∂μ
            ≤ ∫ t : ℝ, ‖Real.log ‖y - (t : ℂ)‖‖ ∂((c : ℝ≥0∞) • uniformMeasure (-1 : ℝ) 1) :=
              integral_mono_measure hμ (Eventually.of_forall fun _ ↦ norm_nonneg _)
                ((hint_u_abs.smul_measure ENNReal.coe_ne_top).congr
                  (Eventually.of_forall fun _ ↦ by simp))
          _ = (c : ℝ) * ∫ t : ℝ, |Real.log ‖y - (t : ℂ)‖| ∂(uniformMeasure (-1 : ℝ) 1) := by
              rw [integral_smul_measure]; simp [smul_eq_mul]
      exact hstep.trans (mul_le_mul_of_nonneg_left
        (integral_abs_log_norm_sub_uniformMeasure_le y hy_bd) c.coe_nonneg)
  have hneg_eq (w : ℂ) : -logPotential μ w = ∫ t : ℝ, Real.log ‖w - (t : ℂ)‖ ∂μ := by
    rw [logPotential_def, ← integral_neg]; simp_rw [neg_neg]
  have hae_z₀ : ∀ᵐ t : ℝ ∂μ, z₀ ≠ (t : ℂ) := by
    rcases eq_or_ne z₀.im 0 with him | him
    · have hz : (z₀.re : ℂ) = z₀ := Complex.ext rfl (by simp [him])
      filter_upwards [Measure.ae_ne μ z₀.re] with t hne heq
      exact hne (Complex.ofReal_injective (heq.symm.trans hz.symm))
    · exact Eventually.of_forall fun t heq ↦ him (by rw [heq]; simp)
  have hint_left : Integrable (fun t : ℝ ↦ volume.real (ball z₀ ρ) * Real.log ‖z₀ - (t : ℂ)‖)
      μ :=
    ((integrable_neg_log_norm_sub_of_le_smul_uniformMeasure hμ z₀).neg.congr
      (Eventually.of_forall fun _ ↦ neg_neg _)).const_mul _
  have hint_right : Integrable (fun t : ℝ ↦ ∫ y in ball z₀ ρ, Real.log ‖y - (t : ℂ)‖ ∂volume) μ :=
    hint_prod.integral_prod_right
  calc volume.real (ball z₀ ρ) * -logPotential μ z₀
      = ∫ t : ℝ, (volume.real (ball z₀ ρ) * Real.log ‖z₀ - (t : ℂ)‖) ∂μ := by
        rw [hneg_eq, ← integral_const_mul]
    _ ≤ ∫ t : ℝ, (∫ y in ball z₀ ρ, Real.log ‖y - (t : ℂ)‖ ∂volume) ∂μ := by
        refine integral_mono_ae hint_left hint_right ?_
        filter_upwards [hae_z₀] with t hne
        have havg := log_norm_sub_le_setAverage_ball hne hρ
        rwa [setAverage_eq, smul_eq_mul, le_inv_mul_iff₀ hpos_vol] at havg
    _ = ∫ y in ball z₀ ρ, (∫ t : ℝ, Real.log ‖y - (t : ℂ)‖ ∂μ) ∂volume :=
        (integral_integral_swap hint_prod).symm
    _ = ∫ y in ball z₀ ρ, -logPotential μ y ∂volume := by
        simp_rw [← hneg_eq]

/-- Measure restriction characterization of domination outside `F`. -/
theorem restrict_compl_le_iff {μ ν : Measure ℝ} {F : Set ℝ} (hF : MeasurableSet F) :
    ν.restrict Fᶜ ≤ μ.restrict Fᶜ ↔ ∀ ⦃A : Set ℝ⦄, MeasurableSet A → A ⊆ Fᶜ → ν A ≤ μ A := by
  constructor
  · intro h A hA hsub
    have := h A
    rwa [Measure.restrict_apply hA, Measure.restrict_apply hA,
      Set.inter_eq_left.mpr hsub] at this
  · intro h
    refine Measure.le_iff.mpr fun A hA ↦ ?_
    rw [Measure.restrict_apply hA, Measure.restrict_apply hA]
    exact h (hA.inter hF.compl) Set.inter_subset_right

/-- **Subharmonicity of `U^\nu - U^\mu` off `F`**
(`(ii)`):
if `μ, ν ≤ (c: ℝ≥0∞) • uniformMeasure (-1) 1`, `F ⊆ ℝ` is closed, and `ν A ≤ μ A` for every
Borel set `A ⊆ Fᶜ`, then `logPotential ν - logPotential μ` is subharmonic on
`(Complex.ofReal '' F)ᶜ`. -/
theorem subharmonicOn_logPotential_sub_of_le_compl {μ ν : Measure ℝ} {c : ℝ≥0} {F : Set ℝ}
    (hμ : μ ≤ (c : ℝ≥0∞) • uniformMeasure (-1 : ℝ) 1)
    (hν : ν ≤ (c : ℝ≥0∞) • uniformMeasure (-1 : ℝ) 1) (hF : IsClosed F)
    (hle : ∀ ⦃A : Set ℝ⦄, MeasurableSet A → A ⊆ Fᶜ → ν A ≤ μ A) :
    TauCeti.SubharmonicOn (fun z : ℂ ↦ logPotential ν z - logPotential μ z)
      (Complex.ofReal '' F)ᶜ := by
  have : IsFiniteMeasure μ := isFiniteMeasure_of_le_smul_uniformMeasure hμ
  have : IsFiniteMeasure ν := isFiniteMeasure_of_le_smul_uniformMeasure hν
  let K : Set ℝ := F ∩ Icc (-1 : ℝ) 1
  have hK : IsCompact K := isCompact_Icc.of_isClosed_subset (hF.inter isClosed_Icc)
    Set.inter_subset_right
  have hopen : IsOpen (Complex.ofReal '' K)ᶜ :=
    (hK.image Complex.continuous_ofReal).isClosed.isOpen_compl
  have hΩ_sub : (Complex.ofReal '' F)ᶜ ⊆ (Complex.ofReal '' K)ᶜ := by
    intro z hz ⟨t, ht, heq⟩
    exact hz ⟨t, ht.1, heq⟩
  let μ_F : Measure ℝ := μ.restrict F
  let ν_F : Measure ℝ := ν.restrict F
  let μ_C : Measure ℝ := μ.restrict Fᶜ
  let ν_C : Measure ℝ := ν.restrict Fᶜ
  let η : Measure ℝ := μ_C - ν_C
  have hμF_le : μ_F ≤ μ := Measure.restrict_le_self
  have hνF_le : ν_F ≤ ν := Measure.restrict_le_self
  have hμC_le : μ_C ≤ μ := Measure.restrict_le_self
  have hνC_le : ν_C ≤ ν := Measure.restrict_le_self
  have hνC_le_μC : ν_C ≤ μ_C := (restrict_compl_le_iff hF.measurableSet).mpr hle
  have hη_le : η ≤ (c : ℝ≥0∞) • uniformMeasure (-1 : ℝ) 1 :=
    (Measure.sub_le.trans hμC_le).trans hμ
  have : IsFiniteMeasure μ_F := isFiniteMeasure_of_le_smul_uniformMeasure (hμF_le.trans hμ)
  have : IsFiniteMeasure ν_F := isFiniteMeasure_of_le_smul_uniformMeasure (hνF_le.trans hν)
  have hsupp_compl {ρ : Measure ℝ} (hρ : ρ ≤ (c : ℝ≥0∞) • uniformMeasure (-1 : ℝ) 1) :
      (ρ.restrict F) Kᶜ = 0 := by
    rw [Measure.restrict_apply hK.measurableSet.compl]
    have hsub : Kᶜ ∩ F ⊆ (Icc (-1 : ℝ) 1)ᶜ := fun t ⟨h1, h2⟩ h3 ↦ h1 ⟨h2, h3⟩
    exact measure_mono_null hsub (compl_Icc_eq_zero_of_le_smul_uniformMeasure hρ)
  have hharm : HarmonicOnNhd (fun z : ℂ ↦ logPotential ν_F z - logPotential μ_F z)
      (Complex.ofReal '' K)ᶜ :=
    (harmonicOnNhd_logPotential_compl hK (hsupp_compl hν)).sub
      (harmonicOnNhd_logPotential_compl hK (hsupp_compl hμ))
  have hsub_all : TauCeti.SubharmonicOn (fun z : ℂ ↦ -logPotential η z) Set.univ :=
    subharmonicOn_neg_logPotential hη_le
  have hsub_C : TauCeti.SubharmonicOn
      (fun z : ℂ ↦ -logPotential η z + (logPotential ν_F z - logPotential μ_F z))
      (Complex.ofReal '' K)ᶜ := by
    have hdiff := (hsub_all.mono (Set.subset_univ _)).sub_harmonicOnNhd hharm.neg hopen
    refine hdiff.congr hopen fun z _ ↦ ?_
    simp only [Pi.sub_apply, Pi.neg_apply]
    ring
  have hF_img : Complex.ofReal '' F = (Complex.im ⁻¹' {(0 : ℝ)}) ∩ (Complex.re ⁻¹' F) := by
    ext z
    simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · rintro ⟨t, ht, rfl⟩; exact ⟨rfl, ht⟩
    · rintro ⟨him, hre⟩; exact ⟨z.re, hre, Complex.ext rfl him.symm⟩
  have hΩ_open : IsOpen (Complex.ofReal '' F)ᶜ := by
    rw [hF_img]
    exact ((isClosed_singleton.preimage Complex.continuous_im).inter
      (hF.preimage Complex.continuous_re)).isOpen_compl
  have : IsFiniteMeasure μ_C := isFiniteMeasure_of_le_smul_uniformMeasure (hμC_le.trans hμ)
  have : IsFiniteMeasure ν_C := isFiniteMeasure_of_le_smul_uniformMeasure (hνC_le.trans hν)
  have hη_add : η + ν_C = μ_C := Measure.sub_add_cancel_of_le hνC_le_μC
  have hμ_decomp : μ_F + μ_C = μ := Measure.restrict_add_restrict_compl hF.measurableSet
  have hν_decomp : ν_F + ν_C = ν := Measure.restrict_add_restrict_compl hF.measurableSet
  refine (hsub_C.mono hΩ_sub).congr hΩ_open fun z _ ↦ ?_
  have hint_η := integrable_neg_log_norm_sub_of_le_smul_uniformMeasure hη_le z
  have hint_μF := integrable_neg_log_norm_sub_of_le_smul_uniformMeasure (hμF_le.trans hμ) z
  have hint_νF := integrable_neg_log_norm_sub_of_le_smul_uniformMeasure (hνF_le.trans hν) z
  have hint_μC := integrable_neg_log_norm_sub_of_le_smul_uniformMeasure (hμC_le.trans hμ) z
  have hint_νC := integrable_neg_log_norm_sub_of_le_smul_uniformMeasure (hνC_le.trans hν) z
  have h1 : logPotential η z + logPotential ν_C z = logPotential μ_C z := by
    simp_rw [logPotential_def]
    rw [← integral_add_measure hint_η hint_νC, hη_add]
  have h2 : logPotential μ_F z + logPotential μ_C z = logPotential μ z := by
    simp_rw [logPotential_def]
    rw [← integral_add_measure hint_μF hint_μC, hμ_decomp]
  have h3 : logPotential ν_F z + logPotential ν_C z = logPotential ν z := by
    simp_rw [logPotential_def]
    rw [← integral_add_measure hint_νF hint_νC, hν_decomp]
  linarith

end MeasureTheory
