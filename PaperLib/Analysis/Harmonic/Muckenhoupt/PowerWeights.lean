module

public import PaperLib.Analysis.Harmonic.Muckenhoupt.Defs
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import PaperLib.Analysis.Harmonic.Muckenhoupt.Hierarchy
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Power Weights on the Real Line and Nontriviality Witnesses

This module establishes the sharp classification of power weights $w_\alpha(x) = |x|^\alpha$ in the
Muckenhoupt classes $A_1(\mathrm{d}x)$ (`-1 < α ≤ 0`) and $A_p(\mathrm{d}x)$ (`-1 < α < p - 1`,
`1 < p`) on $(\mathbb{R}, \mathrm{d}x)$, together with concrete membership and non-membership
witnesses.

## Main declarations

* `MeasureTheory.realPowerWeight`, `MeasureTheory.realPowerWeight_apply`,
  `MeasureTheory.realPowerWeight_zero_exponent`, `MeasureTheory.measurable_realPowerWeight`,
  `MeasureTheory.ae_realPowerWeight_pos_lt_top`: power weight $|x|^\alpha$ on `ℝ` and basic API.
* `MeasureTheory.isMuckenhouptA1With_realPowerWeight_of_gt_neg_one_of_nonpos`,
  `MeasureTheory.isMuckenhouptA1_realPowerWeight_of_gt_neg_one_of_nonpos`,
  `MeasureTheory.isMuckenhouptAp_realPowerWeight_of_gt_neg_one_of_nonpos`: quantitative and
  qualitative $A_1$ and $A_p$ inclusions for `-1 < α ≤ 0`.
* `MeasureTheory.not_isMuckenhouptA1_realPowerWeight_of_pos`,
  `MeasureTheory.muckenhouptApChar_realPowerWeight_eq_top_of_le_neg_one`,
  `MeasureTheory.not_isMuckenhouptAp_realPowerWeight_of_le_neg_one`,
  `MeasureTheory.not_isMuckenhouptA1_realPowerWeight_of_le_neg_one`,
  `MeasureTheory.not_isMuckenhouptAp_realPowerWeight_of_sub_one_le`: sharp endpoint and
  non-integrability failures.
* `MeasureTheory.isMuckenhouptA1_realPowerWeight_iff`,
  `MeasureTheory.isMuckenhouptAp_realPowerWeight_iff`: complete characterizations of $A_1$ and
  $A_p$ power weights on `ℝ`.
* `MeasureTheory.isMuckenhouptA1_realPowerWeight_neg_half`,
  `MeasureTheory.exists_isMuckenhouptA1_volume_real`,
  `MeasureTheory.exists_not_isMuckenhouptAp_two_volume_real`: nontriviality witnesses.

## References

* Dariusz Kosz, Javier Martínez Perales, Victoria Paternostro, Ezequiel Rela, Luz Roncal,
  *Maximal operators on the infinite-dimensional torus*, arXiv:2109.04811 (2021) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open Metric Set
open scoped ENNReal NNReal

namespace MeasureTheory

section PowerWeights

private lemma setLAverage_pos_of_ae_pos {X : Type*} [MeasurableSpace X] {μ : Measure X} {s : Set X}
    (hs0 : μ s ≠ 0) (hstop : μ s ≠ ∞) {w : X → ℝ≥0∞} (hwm : AEMeasurable w (μ.restrict s))
    (hw : ∀ᵐ x ∂μ.restrict s, 0 < w x) :
    0 < ⨍⁻ z in s, w z ∂μ := by
  have hν : NeZero (μ.restrict s) := ⟨Measure.measure_univ_ne_zero.mp (by simpa using hs0)⟩
  rw [setLAverage_eq]
  refine ENNReal.div_pos (fun hint0 ↦ ?_) hstop
  obtain ⟨y, hy0, hypos⟩ := (((lintegral_eq_zero_iff' hwm).mp hint0).and hw).exists
  exact hypos.ne' hy0

/-- The real-line power weight $w_\alpha(x) = |x|^\alpha \in [0, \infty]$ (`α : ℝ`, `x : ℝ`). -/
noncomputable def realPowerWeight (α : ℝ) (x : ℝ) : ℝ≥0∞ :=
  (‖x‖ₑ : ℝ≥0∞) ^ α

@[simp, grind =]
theorem realPowerWeight_apply (α : ℝ) (x : ℝ) :
    realPowerWeight α x = (‖x‖ₑ : ℝ≥0∞) ^ α :=
  rfl

@[simp]
theorem realPowerWeight_zero_exponent :
    realPowerWeight 0 = fun _ ↦ (1 : ℝ≥0∞) := by
  ext x; simp

/-- Measurability of `realPowerWeight α` on `ℝ`. -/
@[fun_prop]
theorem measurable_realPowerWeight (α : ℝ) :
    Measurable (realPowerWeight α) :=
  measurable_id.eNorm.pow_const α

/-- Almost-everywhere positivity and finiteness of `realPowerWeight α` with respect to Lebesgue
`volume` on `ℝ` for every `α : ℝ`. -/
theorem ae_realPowerWeight_pos_lt_top (α : ℝ) :
    ∀ᵐ x ∂(volume : Measure ℝ), 0 < realPowerWeight α x ∧ realPowerWeight α x < ∞ := by
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (μ := (volume : Measure ℝ)) 0)] with x hx
  have hpos : 0 < (‖x‖ₑ : ℝ≥0∞) := eNorm_pos.mpr hx
  exact ⟨ENNReal.rpow_pos hpos eNorm_ne_top,
    (ENNReal.rpow_ne_top_of_ne_zero hpos.ne' eNorm_ne_top).lt_top⟩

private lemma setLIntegral_ball_zero_realPowerWeight {α : ℝ} (hα : -1 < α) {R : ℝ} (hR : 0 < R) :
    ∫⁻ z in ball (0 : ℝ) R, realPowerWeight α z ∂(volume : Measure ℝ) =
      ENNReal.ofReal (2 * R ^ (1 + α) / (1 + α)) := by
  have h1 := TauCeti.setLIntegral_closedBall_enorm_sub_rpow (E := ℝ) (mu := volume)
    (s := α) (by simpa using hα) hR.le 0
  have hcb : (ball (0 : ℝ) R : Set ℝ) =ᵐ[volume] closedBall (0 : ℝ) R := by
    rw [Real.ball_eq_Ioo, Real.closedBall_eq_Icc]; exact Ioo_ae_eq_Icc
  rw [Measure.restrict_congr_set hcb]
  simpa [realPowerWeight_apply, Real.volume_real_ball, zero_sub, eNorm_neg, mul_div_assoc] using h1

private lemma setLIntegral_ball_zero_one_realPowerWeight_eq_top {α : ℝ} (hα : α ≤ -1) :
    ∫⁻ z in ball (0 : ℝ) 1, realPowerWeight α z ∂(volume : Measure ℝ) = ∞ := by
  by_contra hlt
  have hint : IntegrableOn (fun x : ℝ ↦ ‖x‖ ^ α) (ball (0 : ℝ) 1) volume := by
    refine ⟨(by fun_prop : Measurable fun x : ℝ ↦ ‖x‖ ^ α).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    have hae : (fun x : ℝ ↦ ‖‖x‖ ^ α‖ₑ) =ᵐ[(volume : Measure ℝ).restrict (ball 0 1)]
        realPowerWeight α := by
      filter_upwards [ae_restrict_of_ae (compl_mem_ae_iff.mpr
        (measure_singleton (μ := (volume : Measure ℝ)) (0 : ℝ)))] with x hx
      have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      rw [Real.eNorm_eq_ofReal (Real.rpow_nonneg hxpos.le _),
        ← ENNReal.ofReal_rpow_of_pos hxpos, ofReal_norm, realPowerWeight_apply]
    simpa only [lintegral_congr_ae hae] using lt_top_iff_ne_top.mpr hlt
  have hiff := (TauCeti.integrableOn_norm_rpow_ball_iff (E := ℝ) (mu := volume)
    (s := α) (R := 1) zero_lt_one).mp hint
  rw [Module.finrank_self, Nat.cast_one] at hiff
  linarith

/-- Quantitative $A_1$ bound on $(\mathbb{R}, \mathrm{d}x)$ for `-1 < α ≤ 0`:
`IsMuckenhouptA1With volume ⟨3 / (1 + α), _⟩ (realPowerWeight α)`. -/
theorem isMuckenhouptA1With_realPowerWeight_of_gt_neg_one_of_nonpos {α : ℝ}
    (hα_lo : -1 < α) (hα_hi : α ≤ 0) :
    IsMuckenhouptA1With (volume : Measure ℝ) ⟨3 / (1 + α), div_nonneg (by norm_num) (by linarith)⟩
      (realPowerWeight α) := by
  have h1α : 0 < 1 + α := by linarith
  rcases eq_or_lt_of_le hα_hi with rfl | hα_neg
  · rw [realPowerWeight_zero_exponent]
    exact (isMuckenhouptA1With_const volume one_ne_zero).mono
      (show (1 : ℝ) ≤ 3 / (1 + 0) by norm_num)
  set K : ℝ≥0 := ⟨3 / (1 + α), div_nonneg (by norm_num) (by linarith)⟩
  have hK_eq : (K : ℝ≥0∞) = ENNReal.ofReal (3 / (1 + α)) :=
    (ENNReal.ofReal_eq_coe_nnreal (by positivity)).symm
  refine ⟨ae_realPowerWeight_pos_lt_top α, fun c r hr _ _ ↦ ?_⟩
  rcases le_or_gt (2 * r) |c| with hfar | hnear
  · have hcr_pos : 0 < |c| - r := by linarith
    have havg_le : ⨍⁻ z in ball c r, realPowerWeight α z ∂(volume : Measure ℝ) ≤
        ENNReal.ofReal ((|c| - r) ^ α) := by
      refine (laverage_mono_ae ?_).trans_eq
        (setLAverage_const (measure_ball_pos volume c hr).ne' measure_ball_lt_top.ne _)
      filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
      rw [mem_ball, Real.dist_eq] at hz
      have hdist : |c| - r < |z| := by
        have h1 : |c| - |z| ≤ |c - z| := abs_sub_abs_le_abs_sub c z
        rw [abs_sub_comm] at h1; linarith
      rw [realPowerWeight_apply, Real.eNorm_eq_ofReal_abs,
        ENNReal.ofReal_rpow_of_pos (hcr_pos.trans hdist)]
      exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos hcr_pos hdist.le hα_neg.le)
    filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
    rw [mem_ball, Real.dist_eq] at hy
    have hy_upper : |y| ≤ 3 * (|c| - r) := by linarith [abs_sub_abs_le_abs_sub y c]
    have hy_pos : 0 < |y| := by
      have h1 : |c| - |y| ≤ |c - y| := abs_sub_abs_le_abs_sub c y
      rw [abs_sub_comm] at h1; linarith
    refine havg_le.trans ?_
    rw [hK_eq, realPowerWeight_apply, Real.eNorm_eq_ofReal_abs,
      ENNReal.ofReal_rpow_of_pos hy_pos, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : (3 * (|c| - r)) ^ α ≤ |y| ^ α :=
      Real.rpow_le_rpow_of_nonpos hy_pos hy_upper hα_neg.le
    rw [Real.mul_rpow (by norm_num) hcr_pos.le] at h1
    have h2 : (3 : ℝ) ^ (-α) * (3 ^ α * (|c| - r) ^ α) = (|c| - r) ^ α := by
      rw [← mul_assoc, ← Real.rpow_add (by norm_num), neg_add_cancel, Real.rpow_zero, one_mul]
    have h3 : (3 : ℝ) ^ (-α) ≤ 3 / (1 + α) := by
      have hp : (3 : ℝ) ^ (-α) ≤ 3 ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      rw [Real.rpow_one] at hp
      exact hp.trans ((le_div_iff₀ h1α).mpr (by nlinarith))
    calc (|c| - r) ^ α = (3 : ℝ) ^ (-α) * (3 ^ α * (|c| - r) ^ α) := h2.symm
      _ ≤ (3 : ℝ) ^ (-α) * |y| ^ α := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ 3 / (1 + α) * |y| ^ α := mul_le_mul_of_nonneg_right h3 (by positivity)
  · have hsub : ball c r ⊆ ball (0 : ℝ) (3 * r) := fun z hz ↦ by
      rw [mem_ball, Real.dist_eq] at hz ⊢
      have h1 : |z| ≤ |z - c| + |c| := by simpa using abs_add_le (z - c) c
      rw [sub_zero]; linarith
    have hint_le := (lintegral_mono_set hsub).trans_eq
      (setLIntegral_ball_zero_realPowerWeight hα_lo (by positivity : 0 < 3 * r))
    have havg_le : ⨍⁻ z in ball c r, realPowerWeight α z ∂(volume : Measure ℝ) ≤
        ENNReal.ofReal (3 ^ (1 + α) / (1 + α) * r ^ α) := by
      rw [setLAverage_eq, Real.volume_ball]
      refine (ENNReal.div_le_div_right hint_le _).trans_eq ?_
      rw [← ENNReal.ofReal_div_of_pos (by positivity)]
      congr 1
      rw [Real.mul_rpow (by norm_num) hr.le, Real.rpow_add hr, Real.rpow_one]
      field_simp [h1α.ne', hr.ne']
    filter_upwards [ae_restrict_mem measurableSet_ball,
      ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton (μ := volume) (0 : ℝ)))]
      with y hy hy0
    have hy_pos : 0 < |y| := abs_pos.mpr hy0
    have hy_lt : |y| < 3 * r := by simpa [mem_ball, Real.dist_eq] using hsub hy
    refine havg_le.trans ?_
    rw [hK_eq, realPowerWeight_apply, Real.eNorm_eq_ofReal_abs,
      ENNReal.ofReal_rpow_of_pos hy_pos, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hry : r ^ α ≤ |y| ^ α * 3 ^ (-α) :=
      (Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith : |y| / 3 ≤ r) hα_neg.le).trans_eq
        (by rw [div_eq_mul_inv, Real.mul_rpow hy_pos.le (by norm_num),
          Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num)])
    have h3cancel : (3 : ℝ) ^ (1 + α) * (3 : ℝ) ^ (-α) = 3 := by
      rw [← Real.rpow_add (by norm_num), add_neg_cancel_right, Real.rpow_one]
    calc 3 ^ (1 + α) / (1 + α) * r ^ α
      _ ≤ 3 ^ (1 + α) / (1 + α) * (|y| ^ α * 3 ^ (-α)) :=
          mul_le_mul_of_nonneg_left hry (by positivity)
      _ = (3 ^ (1 + α) * 3 ^ (-α)) / (1 + α) * |y| ^ α := by ring
      _ = 3 / (1 + α) * |y| ^ α := by rw [h3cancel]

/-- Power weight inclusion `(1)`: for `-1 < α ≤ 0`, `realPowerWeight α` belongs to
$A_1(\mathrm{d}x)$ on `ℝ`. -/
theorem isMuckenhouptA1_realPowerWeight_of_gt_neg_one_of_nonpos {α : ℝ}
    (hα_lo : -1 < α) (hα_hi : α ≤ 0) :
    IsMuckenhouptA1 (volume : Measure ℝ) (realPowerWeight α) :=
  (isMuckenhouptA1With_realPowerWeight_of_gt_neg_one_of_nonpos hα_lo hα_hi).isMuckenhouptA1

/-- Corollary of `(1)` via $A_1 \subseteq A_p$: for `-1 < α ≤ 0` and `1 < p`, `realPowerWeight α`
belongs to $A_p(\mathrm{d}x)$. -/
theorem isMuckenhouptAp_realPowerWeight_of_gt_neg_one_of_nonpos {α p : ℝ}
    (hα_lo : -1 < α) (hα_hi : α ≤ 0) (hp : 1 < p) :
    IsMuckenhouptAp (volume : Measure ℝ) p (realPowerWeight α) :=
  (isMuckenhouptA1_realPowerWeight_of_gt_neg_one_of_nonpos hα_lo hα_hi).isMuckenhouptAp hp

/-- Sharp positive-exponent failure `(2)` for $A_1$: if `0 < α`, then
`¬ IsMuckenhouptA1 volume (realPowerWeight α)`. -/
theorem not_isMuckenhouptA1_realPowerWeight_of_pos {α : ℝ} (hα : 0 < α) :
    ¬ IsMuckenhouptA1 (volume : Measure ℝ) (realPowerWeight α) := by
  rintro ⟨K, hK⟩
  have h1α : 0 < 1 + α := by linarith
  have hvol_1 : (volume : Measure ℝ) (ball (0 : ℝ) 1) = 2 := by rw [Real.volume_ball]; norm_num
  have h0B : (volume : Measure ℝ) (ball (0 : ℝ) 1) ≠ 0 := by simp [hvol_1]
  have htopB : (volume : Measure ℝ) (ball (0 : ℝ) 1) ≠ ∞ := by simp [hvol_1]
  have havg : ⨍⁻ z in ball (0 : ℝ) 1, realPowerWeight α z ∂(volume : Measure ℝ) =
      ENNReal.ofReal ((1 + α)⁻¹) := by
    rw [setLAverage_eq, setLIntegral_ball_zero_realPowerWeight (by linarith) zero_lt_one,
      Real.one_rpow, mul_one, hvol_1, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
      ← ENNReal.ofReal_div_of_pos zero_lt_two]
    congr 1; field_simp [h1α.ne']
  set M : ℝ := (1 + α) * ((K : ℝ) + 1)
  have hM_pos : 0 < M := by positivity
  set δ : ℝ := min (2⁻¹ : ℝ) (M ^ (-α⁻¹) / 2)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hsub : ball (0 : ℝ) δ ⊆ ball (0 : ℝ) 1 :=
    ball_subset_ball ((min_le_left _ _).trans (by norm_num))
  have hae_δ : ∀ᵐ y ∂(volume : Measure ℝ).restrict (ball (0 : ℝ) δ),
      ⨍⁻ z in ball (0 : ℝ) 1, realPowerWeight α z ∂(volume : Measure ℝ) ≤
        (K : ℝ≥0∞) * realPowerWeight α y :=
    (Measure.restrict_mono hsub le_rfl).absolutelyContinuous (hK.2 0 1 zero_lt_one h0B htopB)
  have hne_δ : NeZero ((volume : Measure ℝ).restrict (ball (0 : ℝ) δ)) :=
    ⟨Measure.measure_univ_ne_zero.mp (by simp [hδ_pos])⟩
  obtain ⟨y, hy_le, hy_mem⟩ := (hae_δ.and (ae_restrict_mem measurableSet_ball)).exists
  rw [havg] at hy_le
  rw [mem_ball, Real.dist_eq, sub_zero] at hy_mem
  have hy_rpow : realPowerWeight α y ≤ ENNReal.ofReal (δ ^ α) := by
    rw [realPowerWeight_apply, Real.eNorm_eq_ofReal_abs,
      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg y) hα.le]
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (abs_nonneg y) hy_mem.le hα.le)
  have hle_δ : ENNReal.ofReal ((1 + α)⁻¹) ≤ ENNReal.ofReal ((K : ℝ) * δ ^ α) := by
    refine hy_le.trans ((mul_le_mul_right hy_rpow _).trans_eq ?_)
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg K)]
  have hreal_le : (1 + α)⁻¹ ≤ (K : ℝ) * δ ^ α :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle_δ
  have hδ_bound : δ ≤ M ^ (-α⁻¹) / 2 := min_le_right _ _
  have hδ_lt_inv : δ < M ^ (-α⁻¹) := by
    have : 0 < M ^ (-α⁻¹) := Real.rpow_pos_of_pos hM_pos _
    linarith
  have hpow_lt : δ ^ α < M⁻¹ := by
    calc δ ^ α < (M ^ (-α⁻¹)) ^ α := Real.rpow_lt_rpow hδ_pos.le hδ_lt_inv hα
      _ = M⁻¹ := by
          rw [← Real.rpow_mul hM_pos.le, neg_mul, inv_mul_cancel₀ hα.ne', Real.rpow_neg_one]
  have hKδ_lt : (K : ℝ) * δ ^ α < (1 + α)⁻¹ := by
    calc (K : ℝ) * δ ^ α ≤ ((K : ℝ) + 1) * δ ^ α := by nlinarith [Real.rpow_pos_of_pos hδ_pos α]
      _ < ((K : ℝ) + 1) * M⁻¹ := mul_lt_mul_of_pos_left hpow_lt (by positivity)
      _ = (1 + α)⁻¹ := by
          dsimp [M]
          have hK1 : (K : ℝ) + 1 ≠ 0 := by positivity
          field_simp [h1α.ne', hK1]
  exact hKδ_lt.not_ge hreal_le

/-- Non-integrability failure `(3a)` for $A_p$: if `α ≤ -1` and `1 < p`, then
`muckenhouptApChar volume p (realPowerWeight α) = ∞`. -/
theorem muckenhouptApChar_realPowerWeight_eq_top_of_le_neg_one {α p : ℝ}
    (hα : α ≤ -1) (hp : 1 < p) :
    muckenhouptApChar (volume : Measure ℝ) p (realPowerWeight α) = ∞ := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hvol_1 : (volume : Measure ℝ) (ball (0 : ℝ) 1) = 2 := by rw [Real.volume_ball]; norm_num
  have h0B : (volume : Measure ℝ) (ball (0 : ℝ) 1) ≠ 0 := by simp [hvol_1]
  have htopB : (volume : Measure ℝ) (ball (0 : ℝ) 1) ≠ ∞ := by simp [hvol_1]
  have havg_top : ⨍⁻ z in ball (0 : ℝ) 1, realPowerWeight α z ∂(volume : Measure ℝ) = ∞ := by
    rw [setLAverage_eq, setLIntegral_ball_zero_one_realPowerWeight_eq_top hα,
      ENNReal.top_div_of_ne_top htopB]
  have hdual_pos : 0 < (⨍⁻ y in ball (0 : ℝ) 1,
      realPowerWeight α y ^ (-1 / (p - 1)) ∂(volume : Measure ℝ)) ^ (p - 1) :=
    ENNReal.rpow_pos_of_nonneg (setLAverage_pos_of_ae_pos h0B htopB
      ((measurable_realPowerWeight α).pow_const _).aemeasurable
      ((ae_restrict_of_ae (ae_realPowerWeight_pos_lt_top α)).mono fun _ hy ↦
        ENNReal.rpow_pos hy.1 hy.2.ne)) hp1.le
  refine top_le_iff.mp ?_
  calc (∞ : ℝ≥0∞)
    _ = (⨍⁻ z in ball (0 : ℝ) 1, realPowerWeight α z ∂(volume : Measure ℝ)) *
          (⨍⁻ y in ball (0 : ℝ) 1,
            realPowerWeight α y ^ (-1 / (p - 1)) ∂(volume : Measure ℝ)) ^ (p - 1) := by
        rw [havg_top, ENNReal.top_mul hdual_pos.ne']
    _ ≤ muckenhouptApChar (volume : Measure ℝ) p (realPowerWeight α) :=
        mul_setLAverage_rpow_le_muckenhouptApChar p (realPowerWeight α) zero_lt_one h0B htopB

/-- Non-integrability failure `(3a)` for `IsMuckenhouptAp`: if `α ≤ -1` and `1 < p`, then
`¬ IsMuckenhouptAp volume p (realPowerWeight α)`. -/
theorem not_isMuckenhouptAp_realPowerWeight_of_le_neg_one {α p : ℝ}
    (hα : α ≤ -1) (hp : 1 < p) :
    ¬ IsMuckenhouptAp (volume : Measure ℝ) p (realPowerWeight α) :=
  fun h ↦ h.2.ne (muckenhouptApChar_realPowerWeight_eq_top_of_le_neg_one hα hp)

/-- Non-integrability failure `(3a)` for `IsMuckenhouptA1`: if `α ≤ -1`, then
`¬ IsMuckenhouptA1 volume (realPowerWeight α)`. -/
theorem not_isMuckenhouptA1_realPowerWeight_of_le_neg_one {α : ℝ} (hα : α ≤ -1) :
    ¬ IsMuckenhouptA1 (volume : Measure ℝ) (realPowerWeight α) := fun h ↦
  not_isMuckenhouptAp_realPowerWeight_of_le_neg_one hα one_lt_two (h.isMuckenhouptAp one_lt_two)

/-- Dual non-integrability failure `(3b)` for `IsMuckenhouptAp`: if `1 < p` and `p - 1 ≤ α`, then
`¬ IsMuckenhouptAp volume p (realPowerWeight α)`. -/
theorem not_isMuckenhouptAp_realPowerWeight_of_sub_one_le {α p : ℝ}
    (hp : 1 < p) (hα : p - 1 ≤ α) :
    ¬ IsMuckenhouptAp (volume : Measure ℝ) p (realPowerWeight α) := by
  intro h
  have hdual := (isMuckenhouptAp_iff_div_sub_dual hp).mp h
  have hq : 1 < p / (p - 1) := by rw [one_lt_div (sub_pos.mpr hp)]; linarith
  have hae_eq : (fun x : ℝ ↦ realPowerWeight α x ^ (-1 / (p - 1))) =ᵐ[volume]
      realPowerWeight (-α / (p - 1)) := .of_forall fun x ↦ by
    dsimp only; rw [realPowerWeight_apply, realPowerWeight_apply, ← ENNReal.rpow_mul]; congr 1; ring
  have hexp : -α / (p - 1) ≤ -1 := by rw [div_le_iff₀ (sub_pos.mpr hp)]; linarith
  exact not_isMuckenhouptAp_realPowerWeight_of_le_neg_one hexp hq (hdual.congr_ae hae_eq)

/-- Complete sharp characterization of $A_1(\mathrm{d}x)$ power weights on `ℝ`:
`IsMuckenhouptA1 volume (realPowerWeight α) ↔ -1 < α ∧ α ≤ 0`. -/
theorem isMuckenhouptA1_realPowerWeight_iff {α : ℝ} :
    IsMuckenhouptA1 (volume : Measure ℝ) (realPowerWeight α) ↔ -1 < α ∧ α ≤ 0 := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩,
    fun ⟨hlo, hhi⟩ ↦ isMuckenhouptA1_realPowerWeight_of_gt_neg_one_of_nonpos hlo hhi⟩
  · by_contra! hle
    exact not_isMuckenhouptA1_realPowerWeight_of_le_neg_one hle h
  · by_contra! hgt
    exact not_isMuckenhouptA1_realPowerWeight_of_pos hgt h

/-- Complete sharp characterization of $A_p(\mathrm{d}x)$ (`1 < p`) power weights on `ℝ`:
`IsMuckenhouptAp volume p (realPowerWeight α) ↔ -1 < α ∧ α < p - 1`. -/
theorem isMuckenhouptAp_realPowerWeight_iff {α p : ℝ} (hp : 1 < p) :
    IsMuckenhouptAp (volume : Measure ℝ) p (realPowerWeight α) ↔ -1 < α ∧ α < p - 1 := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hlo, hhi⟩ ↦ ?_⟩
  · by_contra! hle
    exact not_isMuckenhouptAp_realPowerWeight_of_le_neg_one hle hp h
  · by_contra! hge
    exact not_isMuckenhouptAp_realPowerWeight_of_sub_one_le hp hge h
  · rcases le_or_gt α 0 with hα0 | hα0
    · exact isMuckenhouptAp_realPowerWeight_of_gt_neg_one_of_nonpos hlo hα0 hp
    · set β : ℝ := -α / (p - 1)
      have hβ_lo : -1 < β := by dsimp [β]; rw [lt_div_iff₀ (sub_pos.mpr hp)]; linarith
      have hβ_hi : β ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (sub_pos.mpr hp).le
      have hjones := (isMuckenhouptA1_const (volume : Measure ℝ)
        one_ne_zero).isMuckenhouptAp_mul_rpow_one_sub
        (isMuckenhouptA1_realPowerWeight_of_gt_neg_one_of_nonpos hβ_lo hβ_hi) aemeasurable_const hp
      refine hjones.congr_ae (.of_forall fun x ↦ ?_)
      dsimp only
      rw [ENNReal.coe_one, one_mul, realPowerWeight_apply, realPowerWeight_apply,
        ← ENNReal.rpow_mul]
      congr 1; dsimp [β]; field_simp [(sub_pos.mpr hp).ne']; ring

/-- Nontrivial non-constant $A_1(\mathrm{d}x)$ witness $|x|^{-1/2}$ on `ℝ`. -/
theorem isMuckenhouptA1_realPowerWeight_neg_half :
    IsMuckenhouptA1 (volume : Measure ℝ) (realPowerWeight (-2⁻¹)) :=
  isMuckenhouptA1_realPowerWeight_of_gt_neg_one_of_nonpos (by norm_num) (by norm_num)

/-- Nontrivial existence witness: there exists a weight `w` belonging to $A_1(\mathrm{d}x)$ on `ℝ`.
-/
theorem exists_isMuckenhouptA1_volume_real :
    ∃ w : ℝ → ℝ≥0∞, IsMuckenhouptA1 (volume : Measure ℝ) w :=
  ⟨realPowerWeight (-2⁻¹), isMuckenhouptA1_realPowerWeight_neg_half⟩

/-- Nontrivial non-membership witness: there exists a positive almost-everywhere finite weight `w`
not belonging to $A_2(\mathrm{d}x)$ on `ℝ`. -/
theorem exists_not_isMuckenhouptAp_two_volume_real :
    ∃ w : ℝ → ℝ≥0∞, ¬ IsMuckenhouptAp (volume : Measure ℝ) 2 w :=
  ⟨realPowerWeight 1, not_isMuckenhouptAp_realPowerWeight_of_sub_one_le one_lt_two (by norm_num)⟩

end PowerWeights

end MeasureTheory
