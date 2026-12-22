module

public import PaperLib.Analysis.HarmonicAnalysis.MuckenhouptWeight.Basic
public import PaperLib.Analysis.MetricMeasure.MaximalFunction

import TauCeti.MeasureTheory.Covering.Vitali

/-!
# Weighted Doubling, Lerner Domination, and Muckenhoupt Maximal Inequalities

This module proves weighted ball positivity and finiteness, subset concentration, global
closed-ball doubling of `μ.withDensity w`, Lerner's pointwise dual-maximal domination, and
Muckenhoupt's weighted weak-type $(p, p)$ and quantitative strong-type $(p, p)$ maximal
inequalities for $w \in A_p(\mu)$ ($1 < p < \infty$).

## Main declarations

* `MeasureTheory.withDensity_ball_pos`, `MeasureTheory.IsMuckenhouptWeight.withDensity_ball_pos`,
  `MeasureTheory.IsMuckenhouptWeight.withDensity_ball_lt_top`,
  `MeasureTheory.IsMuckenhouptWeight.rpow_div_measure_mul_withDensity_ball_le`,
  `MeasureTheory.IsMuckenhouptWeight.isDoublingMeasureWith_withDensity`,
  `MeasureTheory.IsMuckenhouptWeight.isDoublingMeasure_withDensity`: weighted doubling and subset
  concentration.
* `MeasureTheory.uncenteredMaximalFunction_le_muckenhouptConst_mul_dual`: Lerner's pointwise
  dual-maximal domination.
* `MeasureTheory.muckenhouptMaximalBound`, `MeasureTheory.muckenhouptMaximalBound_def`,
  `MeasureTheory.muckenhouptMaximalBound_mono`, `MeasureTheory.muckenhouptMaximalBound_pos`,
  `MeasureTheory.rpow_mul_withDensity_lt_maximalFunction_le`,
  `MeasureTheory.lintegral_rpow_uncenteredMaximalFunction_withDensity_le`,
  `MeasureTheory.lintegral_rpow_maximalFunction_withDensity_le`,
  `MeasureTheory.exists_lintegral_rpow_uncenteredMaximalFunction_withDensity_le`: weighted
  weak-type and quantitative strong-type $(p, p)$ maximal inequalities.

## References

* Xinyu Ren, Chao Zhang, *Boundedness of differential transforms for heat semigroups generated
  by fractional Laplacian*, arXiv:2111.00725 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

namespace MeasureTheory

/-! ### 1. Doubling and Lerner Pointwise Dual-Maximal Domination -/

section DoublingAndLerner

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

private lemma ae_pos_lt_top_rpow_neg {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {w : α → ℝ≥0∞} (hw : ∀ᵐ x ∂μ, 0 < w x ∧ w x < ∞) {s : ℝ} (hs : 0 ≤ s) :
    ∀ᵐ x ∂μ, 0 < w x ^ (-s) ∧ w x ^ (-s) < ∞ := by
  filter_upwards [hw] with x ⟨hx0, hxtop⟩
  rw [ENNReal.rpow_neg]
  exact ⟨ENNReal.inv_pos.mpr (ENNReal.rpow_ne_top_of_nonneg hs hxtop.ne),
    ENNReal.inv_lt_top.mpr (ENNReal.rpow_pos hx0 hxtop.ne)⟩

private lemma mul_rpow_sub_one_eq_rpow {a : ℝ≥0∞} (ha₀ : a ≠ 0) (ha_top : a ≠ ∞) (p : ℝ) :
    a * a ^ (p - 1) = a ^ p := by
  have h := (ENNReal.rpow_add (x := a) 1 (p - 1) ha₀ ha_top).symm
  rwa [ENNReal.rpow_one, add_sub_cancel] at h

private lemma lintegral_mul_le_Lp_mul_Lq_of_right_ae_pos_lt_top {α : Type*} [MeasurableSpace α]
    (ν : Measure α) {p q : ℝ} (hpq : p.HolderConjugate q) (f : α → ℝ≥0∞) {g : α → ℝ≥0∞}
    (hg : AEMeasurable g ν) (hg_pos : ∀ᵐ a ∂ν, 0 < g a ∧ g a < ∞) :
    ∫⁻ a, f a * g a ∂ν ≤ (∫⁻ a, f a ^ p ∂ν) ^ (1 / p) * (∫⁻ a, g a ^ q ∂ν) ^ (1 / q) := by
  obtain ⟨u, hum, hule, hueq⟩ := exists_measurable_le_lintegral_eq ν (fun a ↦ f a * g a)
  let f₀ : α → ℝ≥0∞ := fun a ↦ u a * (g a)⁻¹
  have hu_ae : u =ᵐ[ν] f₀ * g := by
    filter_upwards [hg_pos] with a ⟨ha0, hatop⟩
    dsimp [f₀]; rw [mul_assoc, ENNReal.inv_mul_cancel ha0.ne' hatop.ne, mul_one]
  have hf₀_le : ∀ᵐ a ∂ν, f₀ a ^ p ≤ f a ^ p := by
    filter_upwards [hg_pos] with a ⟨ha0, hatop⟩
    refine ENNReal.rpow_le_rpow ?_ hpq.nonneg; dsimp [f₀]
    calc u a * (g a)⁻¹ ≤ (f a * g a) * (g a)⁻¹ := mul_le_mul_left (hule a) _
      _ = f a := by rw [mul_assoc, ENNReal.mul_inv_cancel ha0.ne' hatop.ne, mul_one]
  calc ∫⁻ a, f a * g a ∂ν = ∫⁻ a, (f₀ * g) a ∂ν := hueq.trans (lintegral_congr_ae hu_ae)
    _ ≤ (∫⁻ a, f₀ a ^ p ∂ν) ^ (1 / p) * (∫⁻ a, g a ^ q ∂ν) ^ (1 / q) :=
      ENNReal.lintegral_mul_le_Lp_mul_Lq ν hpq (hum.aemeasurable.mul hg.inv) hg
    _ ≤ (∫⁻ a, f a ^ p ∂ν) ^ (1 / p) * (∫⁻ a, g a ^ q ∂ν) ^ (1 / q) :=
      mul_le_mul_left (ENNReal.rpow_le_rpow (lintegral_mono_ae hf₀_le) (by positivity [hpq.pos])) _

private lemma setLIntegral_ball_rpow_le_withDensity_mul_dual {μ : Measure X} {p : ℝ} (hp : 1 < p)
    {w : X → ℝ≥0∞} (hw_meas : AEMeasurable w μ) (hw_pos : ∀ᵐ y ∂μ, 0 < w y ∧ w y < ∞)
    (f : X → ℝ≥0∞) (x : X) (r : ℝ) :
    (∫⁻ y in ball x r, f y ∂μ) ^ p ≤
      (∫⁻ y in ball x r, f y ^ p ∂(μ.withDensity w)) *
        (∫⁻ y in ball x r, w y ^ (-(1 / (p - 1))) ∂μ) ^ (p - 1) := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hpq : p.HolderConjugate (p / (p - 1)) :=
    (Real.holderConjugate_iff_eq_conjExponent hp).mpr rfl
  let B := ball x r
  let g₁ : X → ℝ≥0∞ := fun y ↦ f y * w y ^ (1 / p)
  let g₂ : X → ℝ≥0∞ := fun y ↦ w y ^ (-(1 / p))
  have h1 : ∫⁻ y in B, f y ∂μ = ∫⁻ y in B, g₁ y * g₂ y ∂μ :=
    lintegral_congr_ae <| (ae_restrict_of_ae hw_pos).mono fun y ⟨hy0, hytop⟩ ↦ by
      dsimp [g₁, g₂]
      rw [mul_assoc, ← ENNReal.rpow_add _ _ hy0.ne' hytop.ne, add_neg_cancel, ENNReal.rpow_zero,
        mul_one]
  have hhold := lintegral_mul_le_Lp_mul_Lq_of_right_ae_pos_lt_top (μ.restrict B) hpq g₁
    (g := g₂) (hw_meas.restrict.pow_const _)
    (ae_restrict_of_ae (ae_pos_lt_top_rpow_neg hw_pos (s := 1 / p) (by positivity)))
  have hg₁p : ∫⁻ y in B, g₁ y ^ p ∂μ = ∫⁻ y in B, f y ^ p ∂(μ.withDensity w) := by
    rw [setLIntegral_withDensity_eq_setLIntegral_mul_non_measurable₀ μ hw_meas.restrict _
      measurableSet_ball (ae_restrict_of_ae (hw_pos.mono fun _ h ↦ h.2))]
    refine lintegral_congr_ae (.of_forall fun y ↦ ?_)
    dsimp [g₁]; rw [ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le, ← ENNReal.rpow_mul,
      one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one, mul_comm]
  have hg₂q : ∀ y, g₂ y ^ (p / (p - 1)) = w y ^ (-(1 / (p - 1))) := fun y ↦ by
    dsimp [g₂]; rw [← ENNReal.rpow_mul]; congr 1; field_simp [hp_pos.ne', hp1.ne']
  calc (∫⁻ y in B, f y ∂μ) ^ p
    _ ≤ ((∫⁻ y in B, g₁ y ^ p ∂μ) ^ (1 / p) *
          (∫⁻ y in B, g₂ y ^ (p / (p - 1)) ∂μ) ^ (1 / (p / (p - 1)))) ^ p :=
      h1 ▸ ENNReal.rpow_le_rpow hhold hp_pos.le
    _ = (∫⁻ y in B, f y ^ p ∂(μ.withDensity w)) *
          (∫⁻ y in B, w y ^ (-(1 / (p - 1))) ∂μ) ^ (p - 1) := by
      simp_rw [hg₂q, one_div_div, hg₁p]
      rw [ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
        one_div_mul_cancel hp_pos.ne', div_mul_cancel₀ _ hp_pos.ne', ENNReal.rpow_one]

/-- If `w` is `μ`-almost everywhere measurable and positive, then `(μ.withDensity w) (ball x r) > 0`
whenever `μ (ball x r) > 0`. -/
theorem withDensity_ball_pos {μ : Measure X} {w : X → ℝ≥0∞} (hw_meas : AEMeasurable w μ)
    (hw_pos : ∀ᵐ y ∂μ, 0 < w y) {x : X} {r : ℝ} (hB₀ : 0 < μ (ball x r)) :
    0 < (μ.withDensity w) (ball x r) := by
  rw [withDensity_apply _ measurableSet_ball,
    lintegral_congr_ae (ae_restrict_of_ae hw_meas.ae_eq_mk),
    lintegral_pos_iff_support hw_meas.measurable_mk]
  have hae : ∀ᵐ y ∂μ.restrict (ball x r), y ∈ Function.support (hw_meas.mk w) := by
    filter_upwards [ae_restrict_of_ae hw_pos, ae_restrict_of_ae hw_meas.ae_eq_mk] with y hy hmk
    exact Function.mem_support.mpr (hmk ▸ hy.ne')
  by_contra hle
  have huniv : (μ.restrict (ball x r)) univ = 0 := by
    rw [← union_compl_self (Function.support (hw_meas.mk w))]
    exact measure_union_null (nonpos_iff_eq_zero.mp (not_lt.mp hle)) (ae_iff.mp hae)
  rw [Measure.restrict_apply_univ] at huniv
  exact hB₀.ne' huniv

/-- For `w ∈ A_p(μ)`, every open ball of positive `μ`-measure has positive `μ.withDensity w` mass.
-/
theorem IsMuckenhouptWeight.withDensity_ball_pos {μ : Measure X} {p : ℝ} {w : X → ℝ≥0∞}
    (hw : IsMuckenhouptWeight μ p w) {x : X} {r : ℝ} (hB₀ : 0 < μ (ball x r)) :
    0 < (μ.withDensity w) (ball x r) :=
  MeasureTheory.withDensity_ball_pos hw.1 (hw.2.1.mono fun _ h ↦ h.1) hB₀

/-- For `w ∈ A_p(μ)` (`1 < p`), every open ball `ball x r` (`0 < r`) of finite `μ`-measure has
finite `μ.withDensity w` mass. -/
theorem IsMuckenhouptWeight.withDensity_ball_lt_top {μ : Measure X} {p : ℝ} {w : X → ℝ≥0∞}
    (hw : IsMuckenhouptWeight μ p w) (hp : 1 < p) {x : X} {r : ℝ} (hr : 0 < r)
    (hB_top : μ (ball x r) < ∞) :
    (μ.withDensity w) (ball x r) < ∞ := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  rcases eq_or_ne (μ (ball x r)) 0 with hB0 | hB0
  · rw [withDensity_apply _ measurableSet_ball, setLIntegral_measure_zero _ _ hB0]
    exact ENNReal.zero_lt_top
  · let σ : X → ℝ≥0∞ := fun y ↦ w y ^ (-(1 / (p - 1)))
    have hlam_pos : 0 < ∫⁻ y in ball x r, σ y ∂μ := by
      rw [← withDensity_apply _ measurableSet_ball]
      exact MeasureTheory.withDensity_ball_pos (hw.1.pow_const _)
        ((ae_pos_lt_top_rpow_neg hw.2.1 (by positivity)).mono fun _ h ↦ h.1)
        (pos_iff_ne_zero.mpr hB0)
    have havg_σ_pos : 0 < ⨍⁻ y in ball x r, σ y ∂μ := by
      rw [setLAverage_eq]; exact ENNReal.div_pos hlam_pos.ne' hB_top.ne
    have hprod_lt : (⨍⁻ y in ball x r, w y ∂μ) * (⨍⁻ y in ball x r, σ y ∂μ) ^ (p - 1) < ∞ :=
      (mul_rpow_setLAverage_le_muckenhouptConst μ p w x hr).trans_lt hw.2.2
    have havg_σ_top : ⨍⁻ y in ball x r, σ y ∂μ < ∞ := by
      by_contra htop; rw [not_lt, top_le_iff] at htop
      have hw_pos_int : 0 < ∫⁻ y in ball x r, w y ∂μ := by
        rw [← withDensity_apply _ measurableSet_ball]
        exact hw.withDensity_ball_pos (pos_iff_ne_zero.mpr hB0)
      have havg_w_pos : ⨍⁻ y in ball x r, w y ∂μ ≠ 0 := by
        rw [setLAverage_eq]; exact (ENNReal.div_pos hw_pos_int.ne' hB_top.ne).ne'
      rw [htop, ENNReal.top_rpow_of_pos hp1, ENNReal.mul_top havg_w_pos] at hprod_lt
      exact lt_irrefl ∞ hprod_lt
    have hrpow_pos : (⨍⁻ y in ball x r, σ y ∂μ) ^ (p - 1) ≠ 0 :=
      (ENNReal.rpow_pos havg_σ_pos havg_σ_top.ne).ne'
    have havg_w_lt : ⨍⁻ y in ball x r, w y ∂μ < ∞ := by
      by_contra htop; rw [not_lt, top_le_iff] at htop
      rw [htop, ENNReal.top_mul hrpow_pos] at hprod_lt; exact lt_irrefl ∞ hprod_lt
    rw [withDensity_apply _ measurableSet_ball, ← measure_mul_setLAverage _ hB_top.ne]
    exact ENNReal.mul_lt_top hB_top havg_w_lt

/-- Subset concentration inequality for `w ∈ A_p(μ)` (`1 < p`) on open balls `ball x r` (`0 < r`)
with `0 < μ (ball x r) < ∞` and measurable `S ⊆ ball x r`. -/
theorem IsMuckenhouptWeight.rpow_div_measure_mul_withDensity_ball_le
    {μ : Measure X} {p : ℝ} {w : X → ℝ≥0∞} (hw : IsMuckenhouptWeight μ p w) (hp : 1 < p)
    {x : X} {r : ℝ} (hr : 0 < r) (hB₀ : 0 < μ (ball x r)) (hB_top : μ (ball x r) ≠ ∞)
    {S : Set X} (hSm : MeasurableSet S) (hSB : S ⊆ ball x r) :
    (μ S / μ (ball x r)) ^ p * (μ.withDensity w) (ball x r) ≤
      muckenhouptConst μ p w * (μ.withDensity w) S := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  let B := ball x r
  let f : X → ℝ≥0∞ := S.indicator fun _ ↦ 1
  have hfp : (fun y ↦ f y ^ p) = f := by
    ext y; by_cases hy : y ∈ S <;> simp [f, hy, ENNReal.zero_rpow_of_pos hp_pos]
  have hhold := setLIntegral_ball_rpow_le_withDensity_mul_dual hp hw.1 hw.2.1 f x r
  rw [setLIntegral_indicator hSm, setLIntegral_one, inter_eq_left.mpr hSB, hfp,
    setLIntegral_indicator hSm, setLIntegral_one, inter_eq_left.mpr hSB] at hhold
  rw [ENNReal.div_rpow_of_nonneg _ _ hp_pos.le, ENNReal.div_eq_inv_mul]
  calc ((μ B ^ p)⁻¹ * μ S ^ p) * (μ.withDensity w) B
    _ ≤ ((μ B ^ p)⁻¹ * ((μ.withDensity w) S *
          (∫⁻ y in B, w y ^ (-(1 / (p - 1))) ∂μ) ^ (p - 1))) * (μ.withDensity w) B :=
      mul_le_mul_left (mul_le_mul_right hhold _) _
    _ = ((μ B ^ p)⁻¹ * μ B ^ p) *
          (((⨍⁻ y in B, w y ∂μ) * (⨍⁻ y in B, w y ^ (-(1 / (p - 1))) ∂μ) ^ (p - 1)) *
            (μ.withDensity w) S) := by
      rw [withDensity_apply w measurableSet_ball, ← measure_mul_setLAverage w hB_top,
        ← measure_mul_setLAverage (fun y ↦ w y ^ (-(1 / (p - 1)))) hB_top,
        ENNReal.mul_rpow_of_nonneg _ _ hp1.le, ← mul_rpow_sub_one_eq_rpow hB₀.ne' hB_top p]
      ring
    _ ≤ muckenhouptConst μ p w * (μ.withDensity w) S := by
      rw [ENNReal.inv_mul_cancel (ENNReal.rpow_pos hB₀ hB_top).ne'
        (ENNReal.rpow_ne_top_of_nonneg hp_pos.le hB_top), one_mul]
      exact mul_le_mul_left (mul_rpow_setLAverage_le_muckenhouptConst μ p w x hr) _

/-- Global closed-ball doubling of `μ.withDensity w` with explicit constant
`(muckenhouptConst μ p w).toNNReal * D ^ (3 * p)` when `IsDoublingMeasureWith D μ`, `w ∈ A_p(μ)`
(`1 < p`), and open balls of positive radius have positive finite `μ`-measure. -/
theorem IsMuckenhouptWeight.isDoublingMeasureWith_withDensity
    {D : ℝ≥0} {μ : Measure X} (hD : IsDoublingMeasureWith D μ)
    (hball : ∀ (x : X) {r : ℝ}, 0 < r → 0 < μ (ball x r) ∧ μ (ball x r) < ∞)
    {p : ℝ} {w : X → ℝ≥0∞} (hw : IsMuckenhouptWeight μ p w) (hp : 1 < p) :
    IsDoublingMeasureWith ((muckenhouptConst μ p w).toNNReal * D ^ (3 * p))
      (μ.withDensity w) := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  intro x r hr
  have h4r : 0 < 4 * r := by positivity
  obtain ⟨hB0, _⟩ := hball x hr
  obtain ⟨hB4_pos, hB4_top⟩ := hball x h4r
  have hvol : μ (ball x (4 * r)) ≤ (D : ℝ≥0∞) ^ 3 * μ (ball x r) :=
    (measure_mono ball_subset_closedBall).trans (hD.measure_closedBall_four_mul_le_ball x hr)
  have hD_pos : 0 < D := hD.pos_of_exists_closedBall_pos
    ⟨x, r, hr, hB0.trans_le (measure_mono ball_subset_closedBall)⟩
  have hconc := hw.rpow_div_measure_mul_withDensity_ball_le hp h4r hB4_pos hB4_top.ne
    measurableSet_ball (ball_subset_ball (by linarith))
  have hratio : ((D : ℝ≥0∞) ^ (3 * p))⁻¹ ≤ (μ (ball x r) / μ (ball x (4 * r))) ^ p := by
    have hdiv : ((D : ℝ≥0∞) ^ 3)⁻¹ ≤ μ (ball x r) / μ (ball x (4 * r)) := by
      rw [ENNReal.div_eq_inv_mul]
      calc ((D : ℝ≥0∞) ^ 3)⁻¹
        _ = ((D : ℝ≥0∞) ^ 3)⁻¹ * ((μ (ball x (4 * r)))⁻¹ * μ (ball x (4 * r))) := by
          rw [ENNReal.inv_mul_cancel hB4_pos.ne' hB4_top.ne, mul_one]
        _ ≤ ((D : ℝ≥0∞) ^ 3)⁻¹ * ((μ (ball x (4 * r)))⁻¹ * ((D : ℝ≥0∞) ^ 3 * μ (ball x r))) :=
          mul_le_mul_right (mul_le_mul_right hvol _) _
        _ = (μ (ball x (4 * r)))⁻¹ * μ (ball x r) := by
          rw [show ((D : ℝ≥0∞) ^ 3)⁻¹ * ((μ (ball x (4 * r)))⁻¹ * ((D : ℝ≥0∞) ^ 3 * μ (ball x r))) =
            (((D : ℝ≥0∞) ^ 3)⁻¹ * (D : ℝ≥0∞) ^ 3) * ((μ (ball x (4 * r)))⁻¹ * μ (ball x r)) by ring,
            ENNReal.inv_mul_cancel (pow_ne_zero 3 (ENNReal.coe_ne_zero.mpr hD_pos.ne'))
              (ENNReal.pow_ne_top ENNReal.coe_ne_top), one_mul]
    calc ((D : ℝ≥0∞) ^ (3 * p))⁻¹
      _ = (((D : ℝ≥0∞) ^ 3) ^ p)⁻¹ := by rw [← ENNReal.rpow_ofNat, ← ENNReal.rpow_mul]
      _ = (((D : ℝ≥0∞) ^ 3)⁻¹) ^ p := (ENNReal.inv_rpow _ _).symm
      _ ≤ (μ (ball x r) / μ (ball x (4 * r))) ^ p := ENNReal.rpow_le_rpow hdiv hp_pos.le
  calc (μ.withDensity w) (closedBall x (2 * r))
    _ ≤ (D : ℝ≥0∞) ^ (3 * p) * (((D : ℝ≥0∞) ^ (3 * p))⁻¹ * (μ.withDensity w) (ball x (4 * r))) := by
      rw [← mul_assoc, ENNReal.mul_inv_cancel
        (ENNReal.rpow_pos (ENNReal.coe_pos.mpr hD_pos) ENNReal.coe_ne_top).ne'
        (ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.coe_ne_top), one_mul]
      exact measure_mono (closedBall_subset_ball (by linarith))
    _ ≤ (D : ℝ≥0∞) ^ (3 * p) * (muckenhouptConst μ p w * (μ.withDensity w) (ball x r)) :=
      mul_le_mul_right ((mul_le_mul_left hratio _).trans hconc) _
    _ ≤ (((muckenhouptConst μ p w).toNNReal * D ^ (3 * p) : ℝ≥0) : ℝ≥0∞) *
          (μ.withDensity w) (closedBall x r) := by
      rw [ENNReal.coe_mul, ENNReal.coe_toNNReal hw.2.2.ne,
        ENNReal.coe_rpow_of_nonneg _ (by positivity),
        show (D : ℝ≥0∞) ^ (3 * p) * (muckenhouptConst μ p w * (μ.withDensity w) (ball x r)) =
          (muckenhouptConst μ p w * (D : ℝ≥0∞) ^ (3 * p)) * (μ.withDensity w) (ball x r) by ring]
      exact mul_le_mul_right (measure_mono ball_subset_closedBall) _

/-- Global doubling bridge (`IsDoublingMeasure (μ.withDensity w)`) for `w ∈ A_p(μ)` (`1 < p`). -/
theorem IsMuckenhouptWeight.isDoublingMeasure_withDensity
    {μ : Measure X} [IsDoublingMeasure μ]
    (hball : ∀ (x : X) {r : ℝ}, 0 < r → 0 < μ (ball x r) ∧ μ (ball x r) < ∞)
    {p : ℝ} {w : X → ℝ≥0∞} (hw : IsMuckenhouptWeight μ p w) (hp : 1 < p) :
    IsDoublingMeasure (μ.withDensity w) :=
  (hw.isDoublingMeasureWith_withDensity (isDoublingMeasureWith_doublingMeasureConstant μ)
    hball hp).isDoublingMeasure

/-- **Lerner's pointwise dual-maximal domination**: for `1 < p`, `w ∈ A_p(μ)`, dual weight
`σ z = w z ^ (-(1 / (p - 1)))`, and any `g : X → ℝ≥0∞`, when open balls of positive radius have
positive finite `μ`-measure, `uncenteredMaximalFunction μ g x` is bounded by `[w]_{A_p}^{1/(p-1)}`
times the `(p - 1)`-st root of the `w dμ`-maximal function of `(M_{σ dμ}^u (g σ⁻¹))^{p - 1} w⁻¹`.
-/
theorem uncenteredMaximalFunction_le_muckenhouptConst_mul_dual
    {μ : Measure X} (hball : ∀ (c : X) {r : ℝ}, 0 < r → 0 < μ (ball c r) ∧ μ (ball c r) < ∞)
    {p : ℝ} (hp : 1 < p) {w : X → ℝ≥0∞} (hw : IsMuckenhouptWeight μ p w)
    (g : X → ℝ≥0∞) (x : X) :
    TauCeti.uncenteredMaximalFunction μ g x ≤
      muckenhouptConst μ p w ^ (1 / (p - 1)) *
        TauCeti.uncenteredMaximalFunction (μ.withDensity w)
          (fun y ↦ TauCeti.uncenteredMaximalFunction
            (μ.withDensity fun z ↦ w z ^ (-(1 / (p - 1))))
            (fun z ↦ g z * (w z ^ (-(1 / (p - 1))))⁻¹) y ^ (p - 1) * (w y)⁻¹) x ^
          (1 / (p - 1)) := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hpq : p.HolderConjugate (p / (p - 1)) :=
    (Real.holderConjugate_iff_eq_conjExponent hp).mpr rfl
  let σ : X → ℝ≥0∞ := fun z ↦ w z ^ (-(1 / (p - 1)))
  let ν : Measure X := μ.withDensity w
  let lam : Measure X := μ.withDensity σ
  let h : X → ℝ≥0∞ := fun y ↦
    TauCeti.uncenteredMaximalFunction lam (fun z ↦ g z * (σ z)⁻¹) y ^ (p - 1) * (w y)⁻¹
  have hσ_wt : IsMuckenhouptWeight μ (p / (p - 1)) σ :=
    (isMuckenhouptWeight_dual_iff hpq hw.1 hw.2.1).mpr hw
  refine TauCeti.uncenteredMaximalFunction_le fun c r hx ↦ ?_
  have hr : 0 < r := pos_of_mem_ball hx
  obtain ⟨hB0, hBtop⟩ := hball c hr
  let B := ball c r
  have hνBtop : ν B ≠ ∞ := (hw.withDensity_ball_lt_top hp hr hBtop).ne
  have hlamBtop : lam B ≠ ∞ := (hσ_wt.withDensity_ball_lt_top hpq.symm.lt hr hBtop).ne
  have hg_int : ∫⁻ z in B, g z ∂μ = ∫⁻ z in B, g z * (σ z)⁻¹ ∂lam := by
    rw [setLIntegral_withDensity_eq_setLIntegral_mul_non_measurable₀ μ hσ_wt.1.restrict _
      measurableSet_ball (ae_restrict_of_ae (hσ_wt.2.1.mono fun _ hs ↦ hs.2))]
    refine lintegral_congr_ae (ae_restrict_of_ae (hσ_wt.2.1.mono fun z ⟨hz0, hztop⟩ ↦ ?_))
    dsimp; rw [mul_comm (σ z), mul_assoc, ENNReal.inv_mul_cancel hz0.ne' hztop.ne, mul_one]
  let A_lam : ℝ≥0∞ := ⨍⁻ z in B, g z * (σ z)⁻¹ ∂lam
  have havg_g : ⨍⁻ z in B, g z ∂μ = (lam B / μ B) * A_lam := by
    rw [setLAverage_eq, hg_int, ← measure_mul_setLAverage _ hlamBtop,
      ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul]; ring
  have hμ_bound : μ B * A_lam ^ (p - 1) ≤ ν B * TauCeti.uncenteredMaximalFunction ν h x := by
    have hh_int : ∫⁻ y in B, h y ∂ν = ∫⁻ y in B, TauCeti.uncenteredMaximalFunction lam
        (fun z ↦ g z * (σ z)⁻¹) y ^ (p - 1) ∂μ := by
      rw [setLIntegral_withDensity_eq_setLIntegral_mul_non_measurable₀ μ hw.1.restrict _
        measurableSet_ball (ae_restrict_of_ae (hw.2.1.mono fun _ hs ↦ hs.2))]
      refine lintegral_congr_ae (ae_restrict_of_ae (hw.2.1.mono fun y ⟨hy0, hytop⟩ ↦ ?_))
      dsimp [h]; rw [mul_comm (w y), mul_assoc, ENNReal.inv_mul_cancel hy0.ne' hytop.ne, mul_one]
    calc μ B * A_lam ^ (p - 1) = ∫⁻ _ in B, A_lam ^ (p - 1) ∂μ := by
          rw [setLIntegral_const, mul_comm]
      _ ≤ ∫⁻ y in B, h y ∂ν := hh_int.symm ▸ setLIntegral_mono' measurableSet_ball fun y hy ↦
          ENNReal.rpow_le_rpow (by simpa only [eNorm_eq_self] using
            TauCeti.setLAverage_le_uncenteredMaximalFunction lam (fun z ↦ g z * (σ z)⁻¹) hy) hp1.le
      _ = ν B * ⨍⁻ y in B, h y ∂ν := (measure_mul_setLAverage _ hνBtop).symm
      _ ≤ ν B * TauCeti.uncenteredMaximalFunction ν h x := mul_le_mul_right
          (by simpa only [eNorm_eq_self] using
            TauCeti.setLAverage_le_uncenteredMaximalFunction ν h hx) (ν B)
  have hpow_bound : (⨍⁻ z in B, g z ∂μ) ^ (p - 1) ≤
      muckenhouptConst μ p w * TauCeti.uncenteredMaximalFunction ν h x := by
    have hAp_ball : (ν B / μ B) * (lam B / μ B) ^ (p - 1) ≤ muckenhouptConst μ p w := by
      have heq : (ν B / μ B) * (lam B / μ B) ^ (p - 1) =
          (⨍⁻ y in B, w y ∂μ) * (⨍⁻ y in B, σ y ∂μ) ^ (p - 1) := by
        rw [setLAverage_eq, setLAverage_eq, withDensity_apply _ measurableSet_ball,
          withDensity_apply _ measurableSet_ball]
      exact heq ▸ mul_rpow_setLAverage_le_muckenhouptConst μ p w c hr
    calc (⨍⁻ z in B, g z ∂μ) ^ (p - 1)
      _ = ((lam B / μ B) ^ (p - 1) * (μ B)⁻¹) * (μ B * A_lam ^ (p - 1)) := by
        rw [havg_g, ENNReal.mul_rpow_of_nonneg _ _ hp1.le,
          show ((lam B / μ B) ^ (p - 1) * (μ B)⁻¹) * (μ B * A_lam ^ (p - 1)) =
            ((μ B)⁻¹ * μ B) * ((lam B / μ B) ^ (p - 1) * A_lam ^ (p - 1)) by ring,
          ENNReal.inv_mul_cancel hB0.ne' hBtop.ne, one_mul]
      _ ≤ ((lam B / μ B) ^ (p - 1) * (μ B)⁻¹) * (ν B * TauCeti.uncenteredMaximalFunction ν h x) :=
        mul_le_mul_right hμ_bound _
      _ = ((ν B / μ B) * (lam B / μ B) ^ (p - 1)) * TauCeti.uncenteredMaximalFunction ν h x := by
        rw [show ν B / μ B = (μ B)⁻¹ * ν B from ENNReal.div_eq_inv_mul]; ring
      _ ≤ muckenhouptConst μ p w * TauCeti.uncenteredMaximalFunction ν h x :=
        mul_le_mul_left hAp_ball _
  calc ⨍⁻ z in B, ‖g z‖ₑ ∂μ = ((⨍⁻ z in B, g z ∂μ) ^ (p - 1)) ^ (1 / (p - 1)) := by
        simp only [eNorm_eq_self]
        rw [← ENNReal.rpow_mul, mul_one_div_cancel hp1.ne', ENNReal.rpow_one]
    _ ≤ muckenhouptConst μ p w ^ (1 / (p - 1)) *
          TauCeti.uncenteredMaximalFunction ν h x ^ (1 / (p - 1)) :=
      (ENNReal.rpow_le_rpow hpow_bound (by positivity)).trans_eq
        (ENNReal.mul_rpow_of_nonneg _ _ (by positivity))

end DoublingAndLerner

/-! ### 2. Weighted Weak-Type and Strong-Type Maximal Inequalities -/

section WeightedMaximalTheorems

/-- Quantitative strong-type `(p, p)` constant `muckenhouptMaximalBound D p κ` for Muckenhoupt's
weighted maximal inequality at closed-ball doubling constant `D`, exponent `p`, and $A_p$ bound
`κ`. -/
noncomputable def muckenhouptMaximalBound (D : ℝ≥0) (p : ℝ) (κ : ℝ≥0) : ℝ≥0 :=
  if 1 < p then
    let q : ℝ := p / (p - 1)
    (Real.toNNReal (q * 2 ^ q / (q - 1)) * Real.toNNReal (p * 2 ^ p / (p - 1))) ^ (1 / p) *
      D ^ (18 * p / (p - 1)) * κ ^ (7 / (p - 1))
  else 0

/-- Definitional unfolding of `MeasureTheory.muckenhouptMaximalBound`. -/
theorem muckenhouptMaximalBound_def (D : ℝ≥0) (p : ℝ) (κ : ℝ≥0) :
    muckenhouptMaximalBound D p κ = if 1 < p then
      let q : ℝ := p / (p - 1)
      (Real.toNNReal (q * 2 ^ q / (q - 1)) * Real.toNNReal (p * 2 ^ p / (p - 1))) ^ (1 / p) *
        D ^ (18 * p / (p - 1)) * κ ^ (7 / (p - 1))
    else 0 := rfl

/-- Monotonicity of `muckenhouptMaximalBound D p` in the $A_p$ bound parameter `κ : ℝ≥0`. -/
theorem muckenhouptMaximalBound_mono (D : ℝ≥0) (p : ℝ) :
    Monotone (muckenhouptMaximalBound D p) := fun _ _ hκ ↦ by
  rw [muckenhouptMaximalBound_def, muckenhouptMaximalBound_def]
  split_ifs with hp
  · have : 0 < p - 1 := sub_pos.mpr hp; dsimp only; gcongr
  · exact le_rfl

/-- Strict positivity of `muckenhouptMaximalBound D p κ` for `0 < D`, `1 < p`, and `0 < κ`. -/
theorem muckenhouptMaximalBound_pos {D : ℝ≥0} (hD : 0 < D) {p : ℝ} (hp : 1 < p) {κ : ℝ≥0}
    (hκ : 0 < κ) : 0 < muckenhouptMaximalBound D p κ := by
  rw [muckenhouptMaximalBound_def, ite_eq_left_iff.mpr fun hnp ↦ (hnp hp).elim]
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hq : 1 < p / (p - 1) :=
    ((Real.holderConjugate_iff_eq_conjExponent hp).mpr rfl).symm.lt
  have hq_pos : 0 < p / (p - 1) := zero_lt_one.trans hq
  have hq1 : 0 < p / (p - 1) - 1 := sub_pos.mpr hq
  dsimp only
  refine mul_pos (mul_pos (NNReal.rpow_pos (mul_pos ?_ ?_)) (NNReal.rpow_pos hD))
    (NNReal.rpow_pos hκ)
  · exact Real.toNNReal_pos.mpr (div_pos (mul_pos hq_pos (Real.rpow_pos_of_pos two_pos _)) hq1)
  · exact Real.toNNReal_pos.mpr (div_pos (mul_pos hp_pos (Real.rpow_pos_of_pos two_pos _)) hp1)

variable {X : Type*} [PseudoMetricSpace X] [TopologicalSpace.SeparableSpace X]
  [MeasurableSpace X] [OpensMeasurableSpace X]

/-- **Muckenhoupt's weighted weak-type `(p, p)` maximal inequality**: under `IsDoublingMeasureWith`
on a separable opens-measurable pseudometric space with `0 < μ (ball x r) < ∞` (`0 < r`),
`1 < p`, and `w ∈ A_p(μ)`, `t ^ p * (μ.withDensity w) {x | t < maximalFunction μ f x}` is bounded
by `muckenhouptConst μ p w * D ^ (4 * p) * ∫⁻ x, ‖f x‖ₑ ^ p ∂(μ.withDensity w)`. -/
theorem rpow_mul_withDensity_lt_maximalFunction_le
    {F : Type*} [ENorm F] {D : ℝ≥0} {μ : Measure X} (hD : IsDoublingMeasureWith D μ)
    (hball : ∀ (x : X) {r : ℝ}, 0 < r → 0 < μ (ball x r) ∧ μ (ball x r) < ∞)
    {p : ℝ} (hp : 1 < p) {w : X → ℝ≥0∞} (hw : IsMuckenhouptWeight μ p w)
    (f : X → F) (t : ℝ≥0∞) :
    t ^ p * (μ.withDensity w) {x | t < TauCeti.maximalFunction μ f x} ≤
      muckenhouptConst μ p w * (D : ℝ≥0∞) ^ (4 * p) *
        ∫⁻ x, ‖f x‖ₑ ^ p ∂(μ.withDensity w) := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  rcases eq_or_ne t ∞ with rfl | _
  · simp
  let ν : Measure X := μ.withDensity w
  let C_const : ℝ≥0∞ := muckenhouptConst μ p w * (D : ℝ≥0∞) ^ (4 * p)
  have h4p : 0 ≤ 4 * p := by positivity
  have hC_top : C_const ≠ ∞ :=
    ENNReal.mul_ne_top hw.2.2.ne (ENNReal.rpow_ne_top_of_nonneg h4p ENNReal.coe_ne_top)
  let S : ℕ → Set X := fun N ↦ {x | ∃ r ∈ Ioc 0 (N : ℝ), t < ⨍⁻ y in ball x r, ‖f y‖ₑ ∂μ}
  have hS : {x | t < TauCeti.maximalFunction μ f x} = ⋃ N : ℕ, S N := by
    ext x; simp only [S, mem_ofPred_eq, mem_iUnion]
    refine ⟨fun hx ↦ ?_, fun ⟨_, r, hr, hlt⟩ ↦ TauCeti.lt_maximalFunction_iff.mpr ⟨r, hr.1, hlt⟩⟩
    obtain ⟨r, hr, hlt⟩ := TauCeti.lt_maximalFunction_iff.mp hx
    obtain ⟨N, hN⟩ := exists_nat_ge r; exact ⟨N, r, ⟨hr, hN⟩, hlt⟩
  have hmono : Monotone S := fun _ _ hle _ ⟨r, hr, hlt⟩ ↦
    ⟨r, ⟨hr.1, hr.2.trans (by exact_mod_cast hle)⟩, hlt⟩
  rw [hS, hmono.measure_iUnion, ENNReal.mul_iSup, ← lintegral_const_mul' _ _ hC_top]
  refine iSup_le fun N ↦ TauCeti.mul_measure_le_lintegral_of_forall_exists_ball (μ := ν)
    fun x ⟨r, hr, hlt⟩ ↦ ⟨r, hr, ?_⟩
  have h8r : 0 < 8 * r := mul_pos (by norm_num) hr.1
  obtain ⟨hB0, hBtop⟩ := hball x hr.1
  obtain ⟨hB8_0, hB8_top⟩ := hball x h8r
  have hvol8p : μ (ball x (8 * r)) ^ p ≤ (D : ℝ≥0∞) ^ (4 * p) * μ (ball x r) ^ p := by
    have hvol8 : μ (ball x (8 * r)) ≤ (D : ℝ≥0∞) ^ 4 * μ (ball x r) := calc
      μ (ball x (8 * r)) ≤ μ (closedBall x (2 * (4 * r))) := by
          rw [show (2 : ℝ) * (4 * r) = 8 * r by ring]; exact measure_mono ball_subset_closedBall
      _ ≤ (D : ℝ≥0∞) * ((D : ℝ≥0∞) ^ 3 * μ (ball x r)) :=
          (hD x (mul_pos (by norm_num) hr.1)).trans
            (mul_le_mul_right (hD.measure_closedBall_four_mul_le_ball x hr.1) _)
      _ = (D : ℝ≥0∞) ^ 4 * μ (ball x r) := by ring
    exact (ENNReal.rpow_le_rpow hvol8 hp_pos.le).trans_eq <| by
      rw [ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le, ← ENNReal.rpow_ofNat, ← ENNReal.rpow_mul]
  rw [setLAverage_eq] at hlt
  have htBp : t ^ p * μ (ball x r) ^ p ≤ (∫⁻ y in ball x r, ‖f y‖ₑ ^ p ∂ν) *
      (∫⁻ y in ball x (8 * r), w y ^ (-(1 / (p - 1))) ∂μ) ^ (p - 1) := calc
    t ^ p * μ (ball x r) ^ p ≤ (∫⁻ y in ball x r, ‖f y‖ₑ ∂μ) ^ p := by
        rw [← ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le]
        exact ENNReal.rpow_le_rpow (ENNReal.mul_lt_of_lt_div hlt).le hp_pos.le
    _ ≤ (∫⁻ y in ball x r, ‖f y‖ₑ ^ p ∂ν) *
          (∫⁻ y in ball x r, w y ^ (-(1 / (p - 1))) ∂μ) ^ (p - 1) :=
        setLIntegral_ball_rpow_le_withDensity_mul_dual hp hw.1 hw.2.1 (fun y ↦ ‖f y‖ₑ) x r
    _ ≤ (∫⁻ y in ball x r, ‖f y‖ₑ ^ p ∂ν) *
          (∫⁻ y in ball x (8 * r), w y ^ (-(1 / (p - 1))) ∂μ) ^ (p - 1) :=
        mul_le_mul_right (ENNReal.rpow_le_rpow
          (lintegral_mono_set (ball_subset_ball (by linarith))) hp1.le) _
  have hBp_pos : μ (ball x r) ^ p ≠ 0 := (ENNReal.rpow_pos hB0 hBtop.ne).ne'
  have hBp_top : μ (ball x r) ^ p ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hp_pos.le hBtop.ne
  rw [lintegral_const_mul' _ _ hC_top]
  calc t ^ p * ν (closedBall x (4 * r))
    _ ≤ ((μ (ball x r) ^ p)⁻¹ * (t ^ p * μ (ball x r) ^ p)) * ν (ball x (8 * r)) := by
      have h1 : (μ (ball x r) ^ p)⁻¹ * (t ^ p * μ (ball x r) ^ p) = t ^ p := by
        rw [mul_comm (t ^ p), ← mul_assoc, ENNReal.inv_mul_cancel hBp_pos hBp_top, one_mul]
      rw [h1]; exact mul_le_mul_right (measure_mono (closedBall_subset_ball (by linarith))) _
    _ ≤ ((μ (ball x r) ^ p)⁻¹ * ((∫⁻ y in ball x r, ‖f y‖ₑ ^ p ∂ν) *
          (∫⁻ y in ball x (8 * r), w y ^ (-(1 / (p - 1))) ∂μ) ^ (p - 1))) * ν (ball x (8 * r)) :=
      mul_le_mul_left (mul_le_mul_right htBp _) _
    _ = ((μ (ball x r) ^ p)⁻¹ * μ (ball x (8 * r)) ^ p) *
          (((⨍⁻ y in ball x (8 * r), w y ∂μ) *
            (⨍⁻ y in ball x (8 * r), w y ^ (-(1 / (p - 1))) ∂μ) ^ (p - 1)) *
            ∫⁻ y in ball x r, ‖f y‖ₑ ^ p ∂ν) := by
      rw [show ν (ball x (8 * r)) = μ (ball x (8 * r)) * ⨍⁻ y in ball x (8 * r), w y ∂μ by
          rw [withDensity_apply _ measurableSet_ball, measure_mul_setLAverage _ hB8_top.ne],
        ← measure_mul_setLAverage (fun y ↦ w y ^ (-(1 / (p - 1)))) hB8_top.ne,
        ENNReal.mul_rpow_of_nonneg _ _ hp1.le,
        ← mul_rpow_sub_one_eq_rpow hB8_0.ne' hB8_top.ne p]; ring
    _ ≤ ((μ (ball x r) ^ p)⁻¹ * ((D : ℝ≥0∞) ^ (4 * p) * μ (ball x r) ^ p)) *
          (muckenhouptConst μ p w * ∫⁻ y in ball x r, ‖f y‖ₑ ^ p ∂ν) :=
      mul_le_mul (mul_le_mul_right hvol8p _)
        (mul_le_mul_left (mul_rpow_setLAverage_le_muckenhouptConst μ p w x h8r) _) zero_le zero_le
    _ = C_const * ∫⁻ y in ball x r, ‖f y‖ₑ ^ p ∂ν := by
      dsimp [C_const]
      rw [mul_left_comm (μ (ball x r) ^ p)⁻¹, ENNReal.inv_mul_cancel hBp_pos hBp_top, mul_one]; ring

/-- **Muckenhoupt's quantitative strong-type `(p, p)` maximal theorem** (uncentered operator): on a
separable opens-measurable pseudometric space with `IsDoublingMeasureWith D μ` and
`0 < μ (ball x r) < ∞` (`0 < r`), if `1 < p`, `w ∈ A_p(μ)` with `muckenhouptConst μ p w ≤ κ`, and
`x ↦ ‖f x‖ₑ` is `μ`-almost everywhere measurable, then
`∫⁻ x, uncenteredMaximalFunction μ f x ^ p ∂(μ.withDensity w) ≤
  (muckenhouptMaximalBound D p κ : ℝ≥0∞) ^ p * ∫⁻ x, ‖f x‖ₑ ^ p ∂(μ.withDensity w)`. -/
theorem lintegral_rpow_uncenteredMaximalFunction_withDensity_le
    {F : Type*} [ENorm F] {D : ℝ≥0} {μ : Measure X} (hD : IsDoublingMeasureWith D μ)
    (hball : ∀ (x : X) {r : ℝ}, 0 < r → 0 < μ (ball x r) ∧ μ (ball x r) < ∞)
    {p : ℝ} (hp : 1 < p) {w : X → ℝ≥0∞} (hw : IsMuckenhouptWeight μ p w)
    {κ : ℝ≥0} (hκ : muckenhouptConst μ p w ≤ κ) {f : X → F}
    (hf : AEMeasurable (fun x ↦ ‖f x‖ₑ) μ) :
    ∫⁻ x, TauCeti.uncenteredMaximalFunction μ f x ^ p ∂(μ.withDensity w) ≤
      (muckenhouptMaximalBound D p κ : ℝ≥0∞) ^ p *
        ∫⁻ x, ‖f x‖ₑ ^ p ∂(μ.withDensity w) := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  let q : ℝ := p / (p - 1)
  have hpq : p.HolderConjugate q := (Real.holderConjugate_iff_eq_conjExponent hp).mpr rfl
  have hq : 1 < q := hpq.symm.lt
  have hq_pos : 0 < q := zero_lt_one.trans hq
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  let σ : X → ℝ≥0∞ := fun z ↦ w z ^ (-(1 / (p - 1)))
  let ν : Measure X := μ.withDensity w
  let lam : Measure X := μ.withDensity σ
  have hσ_wt : IsMuckenhouptWeight μ q σ :=
    (isMuckenhouptWeight_dual_iff hpq hw.1 hw.2.1).mpr hw
  have hσ_const : muckenhouptConst μ q σ ≤ (κ ^ (q - 1) : ℝ≥0) := by
    rw [muckenhouptConst_dual_eq hpq hw.2.1, ENNReal.coe_rpow_of_nonneg _ hq1.le]
    exact ENNReal.rpow_le_rpow hκ hq1.le
  let C_ν : ℝ≥0 := κ * D ^ (3 * p)
  let C_lam : ℝ≥0 := κ ^ (q - 1) * D ^ (3 * q)
  have hD_ν : IsDoublingMeasureWith C_ν ν := (hw.isDoublingMeasureWith_withDensity hD hball hp).mono
    (mul_le_mul_left (((ENNReal.toNNReal_le_toNNReal hw.2.2.ne ENNReal.coe_ne_top).mpr hκ
      ).trans_eq (ENNReal.toNNReal_coe κ)) _)
  have hD_lam : IsDoublingMeasureWith C_lam lam :=
    (hσ_wt.isDoublingMeasureWith_withDensity hD hball hq).mono
      (mul_le_mul_left (((ENNReal.toNNReal_le_toNNReal hσ_wt.2.2.ne ENNReal.coe_ne_top).mpr
        hσ_const).trans_eq (ENNReal.toNNReal_coe (κ ^ (q - 1)))) _)
  let g : X → ℝ≥0∞ := fun z ↦ ‖f z‖ₑ
  let u : X → ℝ≥0∞ := fun z ↦ g z * (σ z)⁻¹
  let h : X → ℝ≥0∞ := fun y ↦ TauCeti.uncenteredMaximalFunction lam u y ^ (p - 1) * (w y)⁻¹
  have hu_meas : AEMeasurable u lam :=
    (hf.mul hσ_wt.1.inv).mono_ac (withDensity_absolutelyContinuous μ σ)
  have hh_meas : AEMeasurable h ν :=
    (((TauCeti.measurable_uncenteredMaximalFunction lam u).pow_const (p - 1)).aemeasurable.mul
      hw.1.inv).mono_ac (withDensity_absolutelyContinuous μ w)
  have hlerner_p : ∀ x, TauCeti.uncenteredMaximalFunction μ f x ^ p ≤
      (κ : ℝ≥0∞) ^ q * TauCeti.uncenteredMaximalFunction ν h x ^ q := fun x ↦ by
    rw [← TauCeti.uncenteredMaximalFunction_enorm μ f]
    have hl := (uncenteredMaximalFunction_le_muckenhouptConst_mul_dual hball hp hw g x).trans
      (mul_le_mul_left (ENNReal.rpow_le_rpow hκ (by positivity)) _)
    exact (ENNReal.rpow_le_rpow hl hp_pos.le).trans_eq <| by
      rw [ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
        show 1 / (p - 1) * p = q by dsimp [q]; ring]
  have hh_int : ∫⁻ y, h y ^ q ∂ν = ∫⁻ y, TauCeti.uncenteredMaximalFunction lam u y ^ p ∂lam := by
    rw [lintegral_withDensity_eq_lintegral_mul_non_measurable₀ μ hw.1 (hw.2.1.mono fun _ s ↦ s.2),
      lintegral_withDensity_eq_lintegral_mul_non_measurable₀ μ hσ_wt.1
        (hσ_wt.2.1.mono fun _ s ↦ s.2)]
    refine lintegral_congr_ae (hw.2.1.mono fun y ⟨hy0, hytop⟩ ↦ ?_)
    dsimp [h, σ]
    rw [ENNReal.mul_rpow_of_nonneg _ _ hq_pos.le, ← ENNReal.rpow_mul, hpq.sub_one_mul_conj,
      ENNReal.inv_rpow, ← ENNReal.rpow_neg]
    have hw_pow : w y * w y ^ (-q) = w y ^ (-(1 / (p - 1))) := by
      have h1 := (ENNReal.rpow_add (x := w y) 1 (-q) hy0.ne' hytop.ne).symm
      rw [ENNReal.rpow_one] at h1; rw [h1]; congr 1; dsimp [q]; field_simp [hp1.ne']; ring
    rw [show w y * (TauCeti.uncenteredMaximalFunction lam u y ^ p * w y ^ (-q)) =
      (w y * w y ^ (-q)) * TauCeti.uncenteredMaximalFunction lam u y ^ p by ring, hw_pow]
  have hu_int : ∫⁻ z, u z ^ p ∂lam = ∫⁻ z, g z ^ p ∂ν := by
    rw [lintegral_withDensity_eq_lintegral_mul_non_measurable₀ μ hσ_wt.1
        (hσ_wt.2.1.mono fun _ s ↦ s.2),
      lintegral_withDensity_eq_lintegral_mul_non_measurable₀ μ hw.1 (hw.2.1.mono fun _ s ↦ s.2)]
    refine lintegral_congr_ae (hw.2.1.mono fun z ⟨hz0, hztop⟩ ↦ ?_)
    dsimp [u, σ]
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le, ENNReal.inv_rpow, ← ENNReal.rpow_neg,
      ← ENNReal.rpow_mul, show w z ^ (-(1 / (p - 1))) * (g z ^ p * w z ^ (-(1 / (p - 1)) * -p)) =
        (w z ^ (-(1 / (p - 1))) * w z ^ (-(1 / (p - 1)) * -p)) * g z ^ p by ring,
      ← ENNReal.rpow_add _ _ hz0.ne' hztop.ne,
      show -(1 / (p - 1)) + -(1 / (p - 1)) * -p = 1 by field_simp [hp1.ne']; ring,
      ENNReal.rpow_one]
  let m_q : ℝ≥0 := Real.toNNReal (q * 2 ^ q / (q - 1))
  let m_p : ℝ≥0 := Real.toNNReal (p * 2 ^ p / (p - 1))
  have hconst_eq : ((κ : ℝ≥0∞) ^ q * ((m_q : ℝ≥0∞) * (C_ν : ℝ≥0∞) ^ 6) *
      ((m_p : ℝ≥0∞) * (C_lam : ℝ≥0∞) ^ 6)) = (muckenhouptMaximalBound D p κ : ℝ≥0∞) ^ p := by
    rw [muckenhouptMaximalBound_def, ite_eq_left_iff.mpr fun hnp ↦ (hnp hp).elim]; dsimp only
    have hnn : (κ ^ q * (m_q * C_ν ^ 6) * (m_p * C_lam ^ 6) : ℝ≥0) =
        ((m_q * m_p) ^ (1 / p) * D ^ (18 * p / (p - 1)) * κ ^ (7 / (p - 1))) ^ p := by
      dsimp [C_ν, C_lam]
      rw [NNReal.mul_rpow, NNReal.mul_rpow, ← NNReal.rpow_mul, one_div_mul_cancel hp_pos.ne',
        NNReal.rpow_one, ← NNReal.rpow_mul, ← NNReal.rpow_mul, mul_pow, mul_pow,
        ← NNReal.rpow_natCast _ 6, ← NNReal.rpow_natCast _ 6, ← NNReal.rpow_natCast _ 6,
        ← NNReal.rpow_natCast _ 6, ← NNReal.rpow_mul, ← NNReal.rpow_mul, ← NNReal.rpow_mul]
      have hD_prod : D ^ (3 * p * (6 : ℕ)) * D ^ (3 * q * (6 : ℕ)) =
          D ^ (18 * p / (p - 1) * p) := by
        rw [← NNReal.rpow_add' (by dsimp [q]; positivity)]
        congr 1; dsimp [q]; field_simp [hp1.ne']; ring
      have hκ_prod : κ ^ q * κ ^ (6 : ℝ) * κ ^ ((q - 1) * (6 : ℕ)) = κ ^ (7 / (p - 1) * p) := by
        rw [← NNReal.rpow_add' (by positivity), ← NNReal.rpow_add' (by positivity)]
        congr 1; dsimp [q]; field_simp [hp1.ne']; ring
      calc κ ^ q * (m_q * (κ ^ ((6 : ℕ) : ℝ) * D ^ (3 * p * (6 : ℕ)))) *
            (m_p * (κ ^ ((q - 1) * (6 : ℕ)) * D ^ (3 * q * (6 : ℕ))))
        _ = (m_q * m_p) * (D ^ (3 * p * (6 : ℕ)) * D ^ (3 * q * (6 : ℕ))) *
              (κ ^ q * κ ^ (6 : ℝ) * κ ^ ((q - 1) * (6 : ℕ))) := by push_cast; ring
        _ = (m_q * m_p) * D ^ (18 * p / (p - 1) * p) * κ ^ (7 / (p - 1) * p) := by
          rw [hD_prod, hκ_prod]
    calc (κ : ℝ≥0∞) ^ q * ((m_q : ℝ≥0∞) * (C_ν : ℝ≥0∞) ^ 6) * ((m_p : ℝ≥0∞) * (C_lam : ℝ≥0∞) ^ 6)
      _ = ((κ ^ q * (m_q * C_ν ^ 6) * (m_p * C_lam ^ 6) : ℝ≥0) : ℝ≥0∞) := by
        push_cast [ENNReal.coe_rpow_of_nonneg _ hq_pos.le]; rfl
      _ = (((m_q * m_p) ^ (1 / p) * D ^ (18 * p / (p - 1)) * κ ^ (7 / (p - 1)) : ℝ≥0) :
            ℝ≥0∞) ^ p := by rw [hnn, ENNReal.coe_rpow_of_nonneg _ hp_pos.le]
  have hstep1 : ∫⁻ x, TauCeti.uncenteredMaximalFunction ν h x ^ q ∂ν ≤
      (m_q : ℝ≥0∞) * (C_ν : ℝ≥0∞) ^ 6 * ∫⁻ y, h y ^ q ∂ν :=
    hD_ν.lintegral_rpow_uncenteredMaximalFunction_ennreal_le hh_meas hq
  have hstep2 : ∫⁻ y, TauCeti.uncenteredMaximalFunction lam u y ^ p ∂lam ≤
      (m_p : ℝ≥0∞) * (C_lam : ℝ≥0∞) ^ 6 * ∫⁻ z, u z ^ p ∂lam :=
    hD_lam.lintegral_rpow_uncenteredMaximalFunction_ennreal_le hu_meas hp
  calc ∫⁻ x, TauCeti.uncenteredMaximalFunction μ f x ^ p ∂ν
    _ ≤ (κ : ℝ≥0∞) ^ q * ∫⁻ x, TauCeti.uncenteredMaximalFunction ν h x ^ q ∂ν :=
      (lintegral_mono hlerner_p).trans_eq
        (lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hq_pos.le ENNReal.coe_ne_top))
    _ ≤ (κ : ℝ≥0∞) ^ q * (((m_q : ℝ≥0∞) * (C_ν : ℝ≥0∞) ^ 6) *
          (((m_p : ℝ≥0∞) * (C_lam : ℝ≥0∞) ^ 6) * ∫⁻ z, u z ^ p ∂lam)) :=
      mul_le_mul_right (hstep1.trans (mul_le_mul_right (hh_int ▸ hstep2) _)) _
    _ = (muckenhouptMaximalBound D p κ : ℝ≥0∞) ^ p * ∫⁻ z, g z ^ p ∂ν := by
      rw [hu_int, ← hconst_eq]; ring

/-- **Muckenhoupt's quantitative strong-type `(p, p)` maximal theorem** (centered operator): under
the same hypotheses as `lintegral_rpow_uncenteredMaximalFunction_withDensity_le`,
`∫⁻ x, maximalFunction μ f x ^ p ∂(μ.withDensity w) ≤
  (muckenhouptMaximalBound D p κ : ℝ≥0∞) ^ p * ∫⁻ x, ‖f x‖ₑ ^ p ∂(μ.withDensity w)`. -/
theorem lintegral_rpow_maximalFunction_withDensity_le
    {F : Type*} [ENorm F] {D : ℝ≥0} {μ : Measure X} (hD : IsDoublingMeasureWith D μ)
    (hball : ∀ (x : X) {r : ℝ}, 0 < r → 0 < μ (ball x r) ∧ μ (ball x r) < ∞)
    {p : ℝ} (hp : 1 < p) {w : X → ℝ≥0∞} (hw : IsMuckenhouptWeight μ p w)
    {κ : ℝ≥0} (hκ : muckenhouptConst μ p w ≤ κ) {f : X → F}
    (hf : AEMeasurable (fun x ↦ ‖f x‖ₑ) μ) :
    ∫⁻ x, TauCeti.maximalFunction μ f x ^ p ∂(μ.withDensity w) ≤
      (muckenhouptMaximalBound D p κ : ℝ≥0∞) ^ p *
        ∫⁻ x, ‖f x‖ₑ ^ p ∂(μ.withDensity w) :=
  (lintegral_mono fun x ↦ ENNReal.rpow_le_rpow
    (TauCeti.maximalFunction_le_uncenteredMaximalFunction μ f x) (zero_lt_one.trans hp).le).trans
    (lintegral_rpow_uncenteredMaximalFunction_withDensity_le hD hball hp hw hκ hf)

/-- **Muckenhoupt's weighted strong-type `(p, p)` maximal theorem** (monotone strictly positive
bound-function form): for `1 < p` and any closed-ball doubling constant `D : ℝ≥0`, there exists a
monotone strictly positive bound function `K : ℝ≥0 → ℝ≥0` (`∀ κ, 0 < K κ`) depending only on `D`
and `p` such that every `w ∈ A_p(μ)` with `muckenhouptConst μ p w ≤ κ` satisfies
`∫⁻ x, (M_μ^u f x) ^ p ∂(μ.withDensity w) ≤ K κ ^ p * ∫⁻ x, ‖f x‖ₑ ^ p ∂(μ.withDensity w)`. -/
theorem exists_lintegral_rpow_uncenteredMaximalFunction_withDensity_le
    {F : Type*} [ENorm F] {D : ℝ≥0} {μ : Measure X} (hD : IsDoublingMeasureWith D μ)
    (hball : ∀ (x : X) {r : ℝ}, 0 < r → 0 < μ (ball x r) ∧ μ (ball x r) < ∞)
    {p : ℝ} (hp : 1 < p) :
    ∃ K : ℝ≥0 → ℝ≥0, Monotone K ∧ (∀ κ : ℝ≥0, 0 < K κ) ∧
      ∀ {w : X → ℝ≥0∞}, IsMuckenhouptWeight μ p w → ∀ {κ : ℝ≥0},
        muckenhouptConst μ p w ≤ κ → ∀ {f : X → F}, AEMeasurable (fun x ↦ ‖f x‖ₑ) μ →
          ∫⁻ x, TauCeti.uncenteredMaximalFunction μ f x ^ p ∂(μ.withDensity w) ≤
            (K κ : ℝ≥0∞) ^ p * ∫⁻ x, ‖f x‖ₑ ^ p ∂(μ.withDensity w) := by
  refine ⟨fun κ ↦ muckenhouptMaximalBound D p κ + 1,
    fun _ _ h ↦ add_le_add_left (muckenhouptMaximalBound_mono D p h) 1,
    fun _ ↦ add_pos_of_nonneg_of_pos zero_le one_pos, fun hw _ hκ _ hf ↦ ?_⟩
  exact (lintegral_rpow_uncenteredMaximalFunction_withDensity_le hD hball hp hw hκ hf).trans
    (mul_le_mul_left (ENNReal.rpow_le_rpow (ENNReal.coe_le_coe.mpr le_self_add)
      (zero_lt_one.trans hp).le) _)

end WeightedMaximalTheorems

end MeasureTheory

end
