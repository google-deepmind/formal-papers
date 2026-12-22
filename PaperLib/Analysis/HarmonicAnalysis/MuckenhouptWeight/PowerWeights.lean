module

public import PaperLib.Analysis.Harmonic.Muckenhoupt.PowerWeights
public import PaperLib.Analysis.HarmonicAnalysis.MuckenhouptWeight.Basic

import PaperLib.Analysis.HarmonicAnalysis.MuckenhouptWeight.WeightedMaximal
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Power Weights on `ℝ`: Sharp $A_1$ and $A_p$ Thresholds

This module establishes the sharp Muckenhoupt $A_1(\mathrm{d}x)$ (`-1 < γ ≤ 0`) and
$A_p(\mathrm{d}x)$ (`-1 < γ < p - 1`, `1 < p`) power-weight thresholds for
`realPowerWeight γ x = ‖x‖ₑ ^ γ` on `ℝ`, together with nontrivial positive and negative witnesses.

## Main declarations

* `MeasureTheory.isMuckenhouptOne_realPowerWeight`,
  `MeasureTheory.isMuckenhouptWeight_realPowerWeight`: positive $A_1$ and $A_p$ power-weight
  thresholds on `ℝ`.
* `MeasureTheory.not_isMuckenhouptWeight_realPowerWeight_of_le_neg_one`,
  `MeasureTheory.not_isMuckenhouptOne_realPowerWeight_of_le_neg_one`,
  `MeasureTheory.muckenhouptConst_realPowerWeight_eq_top_of_ge`,
  `MeasureTheory.not_isMuckenhouptWeight_realPowerWeight_of_ge`,
  `MeasureTheory.not_isMuckenhouptOne_realPowerWeight_of_pos`: sharp threshold failure theorems.
* `MeasureTheory.exists_isMuckenhouptOne_real`, `MeasureTheory.exists_not_isMuckenhouptOne_real`,
  `MeasureTheory.exists_isMuckenhouptWeight_real`,
  `MeasureTheory.exists_not_isMuckenhouptWeight_real`: nontrivial positive and negative witnesses
  on `ℝ`.

## References

* Theresa C. Anderson, Juha Lehrbäck, Carlos Mudarra, Antti V. Vähäkangas, *Weakly porous sets
  and Muckenhoupt $A_p$ distance functions*, arXiv:2209.06284 (2022) (source licensed under CC
  BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

namespace MeasureTheory

section PowerWeightsReal

private lemma ae_pos_lt_top_realPowerWeight (γ : ℝ) :
    ∀ᵐ x ∂(volume : Measure ℝ), 0 < realPowerWeight γ x ∧ realPowerWeight γ x < ∞ := by
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with x hx
  have hx0 : 0 < ‖x‖ₑ := pos_iff_ne_zero.mpr (eNorm_ne_zero.mpr hx)
  exact ⟨ENNReal.rpow_pos hx0 eNorm_ne_top,
    lt_top_iff_ne_top.mpr (ENNReal.rpow_ne_top_of_nonneg' hx0 eNorm_ne_top)⟩

private lemma setLIntegral_ball_zero_realPowerWeight {γ R : ℝ} (hγ : -1 < γ) (hR : 0 < R) :
    ∫⁻ y in ball (0 : ℝ) R, realPowerWeight γ y ∂volume =
      ENNReal.ofReal (2 * (R ^ (1 + γ) / (1 + γ))) := by
  have h1 := TauCeti.setLIntegral_closedBall_enorm_sub_rpow (E := ℝ) (mu := volume)
    (s := γ) (by simpa using hγ) hR.le 0
  have hcb : (ball (0 : ℝ) R : Set ℝ) =ᵐ[volume] closedBall (0 : ℝ) R := by
    rw [Real.ball_eq_Ioo, Real.closedBall_eq_Icc]; exact Ioo_ae_eq_Icc
  rw [Measure.restrict_congr_set hcb]
  simpa [realPowerWeight_apply, Real.volume_real_ball, zero_sub, eNorm_neg] using h1

private lemma setLIntegral_ball_zero_one_realPowerWeight_eq_top {γ : ℝ} (hγ : γ ≤ -1) :
    ∫⁻ y in ball (0 : ℝ) 1, realPowerWeight γ y ∂volume = ∞ := by
  by_contra hlt
  have hsub : Ioo (0 : ℝ) 1 ⊆ ball (0 : ℝ) 1 := fun x hx ↦ by
    rw [Real.ball_eq_Ioo]; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hfin : ∫⁻ x in Ioo (0 : ℝ) 1, ‖x‖ₑ ^ γ ∂volume < ∞ :=
    (lintegral_mono_set hsub).trans_lt (lt_top_iff_ne_top.mpr hlt)
  have hint : IntegrableOn (fun x : ℝ ↦ x ^ γ) (Ioo 0 1) volume := by
    refine ⟨(by fun_prop : Measurable fun x : ℝ ↦ x ^ γ).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    refine (setLIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_).trans_lt hfin
    rw [← ofReal_norm, Real.norm_of_nonneg (Real.rpow_nonneg hx.1.le _),
      ← ENNReal.ofReal_rpow_of_pos hx.1, ← ofReal_norm, Real.norm_of_nonneg hx.1.le]
  linarith [(intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mp hint]

private lemma setLAverage_ball_realPowerWeight_le {α : ℝ} (hα : -1 < α) (c : ℝ) {r : ℝ}
    (hr : 0 < r) :
    ⨍⁻ y in ball c r, realPowerWeight α y ∂volume ≤
      if |c| ≤ 2 * r then ENNReal.ofReal (3 / (α + 1) * (3 * r) ^ α)
      else ENNReal.ofReal (max ((|c| / 2) ^ α) ((3 * |c| / 2) ^ α)) := by
  have hvol : (volume : Measure ℝ) (ball c r) = ENNReal.ofReal (2 * r) := Real.volume_ball c r
  split_ifs with hc
  · have hsub : ball c r ⊆ ball (0 : ℝ) (3 * r) := fun y hy ↦ by
      rw [Real.ball_eq_Ioo, mem_Ioo] at hy ⊢; have := abs_le.mp hc; exact ⟨by linarith, by linarith⟩
    have h3r : 0 < 3 * r := by positivity
    have hα1 : 0 < 1 + α := by linarith
    rw [setLAverage_eq, hvol]
    refine (ENNReal.div_le_div_right (lintegral_mono_set hsub) _).trans_eq ?_
    rw [setLIntegral_ball_zero_realPowerWeight hα h3r, ← ENNReal.ofReal_div_of_pos (by positivity)]
    congr 1; rw [show 1 + α = α + 1 by ring, Real.rpow_add h3r, Real.rpow_one]
    field_simp [hα1.ne', hr.ne']
  · push Not at hc
    have hc_pos : 0 < |c| := by linarith
    have hc2_pos : 0 < |c| / 2 := half_pos hc_pos
    have hpt : ∀ y ∈ ball c r,
        realPowerWeight α y ≤ ENNReal.ofReal (max ((|c| / 2) ^ α) ((3 * |c| / 2) ^ α)) := by
      intro y hy; rw [Real.ball_eq_Ioo, mem_Ioo] at hy
      have hy_lo : |c| / 2 < |y| := by
        linarith [abs_sub_abs_le_abs_sub c y,
          (abs_lt.mpr ⟨by linarith, by linarith⟩ : |c - y| < r)]
      have hy_hi : |y| < 3 * |c| / 2 := by
        have htri := abs_add_le c (y - c); rw [add_sub_cancel] at htri
        linarith [htri, (abs_lt.mpr ⟨by linarith, by linarith⟩ : |y - c| < r)]
      have hy_pos : 0 < |y| := hc2_pos.trans hy_lo
      rw [realPowerWeight_apply, Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_pos hy_pos]
      refine ENNReal.ofReal_le_ofReal ?_
      rcases le_or_gt 0 α with hα0 | hα0
      · exact (Real.rpow_le_rpow hy_pos.le hy_hi.le hα0).trans (le_max_right _ _)
      · exact (Real.rpow_le_rpow_of_nonpos hc2_pos hy_lo.le hα0.le).trans (le_max_left _ _)
    rw [setLAverage_eq]
    refine (ENNReal.div_le_div_right (setLIntegral_mono' measurableSet_ball hpt) _).trans_eq ?_
    rw [setLIntegral_const, ENNReal.mul_div_cancel_right
      (hvol ▸ (ENNReal.ofReal_pos.mpr (by positivity)).ne') (hvol ▸ ENNReal.ofReal_ne_top)]

/-- Positive $A_1(\mathrm{d}x)$ power-weight threshold on `ℝ` (`-1 < γ ≤ 0`). -/
theorem isMuckenhouptOne_realPowerWeight {γ : ℝ} (hγ_lo : -1 < γ) (hγ_hi : γ ≤ 0) :
    IsMuckenhouptOne (volume : Measure ℝ) (realPowerWeight γ) := by
  let C : ℝ≥0 := Real.toNNReal (max (3 / (γ + 1)) ((3 : ℝ) ^ (-γ)))
  refine ⟨(measurable_realPowerWeight γ).aemeasurable, ae_pos_lt_top_realPowerWeight γ, C, ?_⟩
  rw [isMuckenhouptOneWith_iff]
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with x hx
  have hx_abs : 0 < |x| := abs_pos.mpr hx
  have hC_nonneg : 0 ≤ max (3 / (γ + 1)) ((3 : ℝ) ^ (-γ)) :=
    le_max_of_le_left (by positivity [show 0 < γ + 1 by linarith])
  refine TauCeti.uncenteredMaximalFunction_le fun c r hxc ↦ ?_
  have hr : 0 < r := pos_of_mem_ball hxc
  simp only [eNorm_eq_self]
  refine (setLAverage_ball_realPowerWeight_le hγ_lo c hr).trans ?_
  rw [show (C : ℝ≥0∞) = ENNReal.ofReal (max (3 / (γ + 1)) ((3 : ℝ) ^ (-γ))) from rfl,
    realPowerWeight_apply, Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_pos hx_abs,
    ← ENNReal.ofReal_mul hC_nonneg]
  split_ifs with hc
  · refine ENNReal.ofReal_le_ofReal ?_
    rw [Real.ball_eq_Ioo, mem_Ioo] at hxc; have := abs_le.mp hc
    have hx_lt : |x| < 3 * r := abs_lt.mpr ⟨by linarith, by linarith⟩
    exact mul_le_mul (le_max_left _ _) (Real.rpow_le_rpow_of_nonpos hx_abs hx_lt.le hγ_hi)
      (Real.rpow_nonneg (by positivity) _) hC_nonneg
  · push Not at hc; refine ENNReal.ofReal_le_ofReal ?_
    rw [Real.ball_eq_Ioo, mem_Ioo] at hxc
    have htri := abs_add_le c (x - c); rw [add_sub_cancel] at htri
    have hx_lt_3c2 : |x| < 3 * (|c| / 2) := by
      linarith [htri, (abs_lt.mpr ⟨by linarith, by linarith⟩ : |x - c| < r)]
    have hc2_pos : 0 < |c| / 2 := by linarith
    rw [max_eq_left (Real.rpow_le_rpow_of_nonpos hc2_pos (by linarith) hγ_hi)]
    have hbound : (|c| / 2) ^ γ ≤ (3 : ℝ) ^ (-γ) * |x| ^ γ := by
      have h1 : (|x| / 3) ^ γ = |x| ^ γ * (3 : ℝ) ^ (-γ) := by
        rw [div_eq_mul_inv, Real.mul_rpow hx_abs.le (by norm_num), Real.inv_rpow (by norm_num),
          ← Real.rpow_neg (by norm_num)]
      linarith [Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith : |x| / 3 ≤ |c| / 2) hγ_hi]
    exact hbound.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (Real.rpow_nonneg hx_abs.le _))

/-- Positive $A_p(\mathrm{d}x)$ power-weight threshold on `ℝ` (`1 < p`, `-1 < γ < p - 1`). -/
theorem isMuckenhouptWeight_realPowerWeight {p γ : ℝ} (hp : 1 < p) (hγ_lo : -1 < γ)
    (hγ_hi : γ < p - 1) :
    IsMuckenhouptWeight (volume : Measure ℝ) p (realPowerWeight γ) := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  let β : ℝ := -γ / (p - 1)
  have hβ_lo : -1 < β := by dsimp [β]; rw [lt_div_iff₀ hp1]; linarith
  have hdual : (fun y : ℝ ↦ realPowerWeight γ y ^ (-(1 / (p - 1)))) = realPowerWeight β := by
    ext y; rw [realPowerWeight_apply, realPowerWeight_apply, ← ENNReal.rpow_mul]
    congr 1; dsimp [β]; ring
  let K₁ : ℝ := (3 / (γ + 1)) * (3 / (β + 1)) ^ (p - 1)
  let K₂ : ℝ := max ((2 : ℝ)⁻¹ ^ γ) ((3 / 2 : ℝ) ^ γ) *
    max ((2 : ℝ)⁻¹ ^ β) ((3 / 2 : ℝ) ^ β) ^ (p - 1)
  refine ⟨(measurable_realPowerWeight γ).aemeasurable, ae_pos_lt_top_realPowerWeight γ, ?_⟩
  refine (muckenhouptConst_le_iff.mpr fun c r hr ↦ ?_).trans_lt
    (ENNReal.ofReal_lt_top : ENNReal.ofReal (max K₁ K₂) < ∞)
  rw [hdual]
  refine (mul_le_mul (setLAverage_ball_realPowerWeight_le hγ_lo c hr)
    (ENNReal.rpow_le_rpow (setLAverage_ball_realPowerWeight_le hβ_lo c hr) hp1.le)
    zero_le zero_le).trans ?_
  have hexp : γ + β * (p - 1) = 0 := by dsimp [β]; field_simp [hp1.ne']; ring
  split_ifs with hc
  · have h3r : 0 < 3 * r := by positivity
    have hγ1 : 0 < γ + 1 := by linarith
    have hβ1 : 0 < β + 1 := by linarith
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hp1.le, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hcancel : (3 * r) ^ γ * ((3 * r) ^ β) ^ (p - 1) = 1 := by
      rw [← Real.rpow_mul h3r.le, ← Real.rpow_add h3r, hexp, Real.rpow_zero]
    rw [Real.mul_rpow (x := 3 / (β + 1)) (y := (3 * r) ^ β) (by positivity) (by positivity),
      show (3 / (γ + 1) * (3 * r) ^ γ) * ((3 / (β + 1)) ^ (p - 1) * ((3 * r) ^ β) ^ (p - 1)) =
        K₁ * ((3 * r) ^ γ * ((3 * r) ^ β) ^ (p - 1)) by dsimp [K₁]; ring,
      hcancel, mul_one]
    exact le_max_left _ _
  · push Not at hc
    have hc_pos : 0 < |c| := by linarith
    have hscale : ∀ α : ℝ, max ((|c| / 2) ^ α) ((3 * |c| / 2) ^ α) =
        |c| ^ α * max ((2 : ℝ)⁻¹ ^ α) ((3 / 2 : ℝ) ^ α) := fun α ↦ by
      rw [div_eq_mul_inv, Real.mul_rpow hc_pos.le (by norm_num),
        show 3 * |c| / 2 = |c| * (3 / 2) by ring, Real.mul_rpow hc_pos.le (by norm_num),
        ← mul_max_of_nonneg _ _ (Real.rpow_nonneg hc_pos.le α)]
    rw [hscale γ, hscale β]
    have hpos_m : ∀ α : ℝ, 0 ≤ max ((2 : ℝ)⁻¹ ^ α) ((3 / 2 : ℝ) ^ α) := fun α ↦
      le_max_of_le_left (Real.rpow_nonneg (by norm_num) α)
    rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (Real.rpow_nonneg hc_pos.le _) (hpos_m β)) hp1.le,
      ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg hc_pos.le _) (hpos_m γ))]
    refine ENNReal.ofReal_le_ofReal ?_
    have hcancel : |c| ^ γ * (|c| ^ β) ^ (p - 1) = 1 := by
      rw [← Real.rpow_mul hc_pos.le, ← Real.rpow_add hc_pos, hexp, Real.rpow_zero]
    rw [Real.mul_rpow (Real.rpow_nonneg hc_pos.le _) (hpos_m β),
      show (|c| ^ γ * max ((2 : ℝ)⁻¹ ^ γ) ((3 / 2 : ℝ) ^ γ)) *
          ((|c| ^ β) ^ (p - 1) * max ((2 : ℝ)⁻¹ ^ β) ((3 / 2 : ℝ) ^ β) ^ (p - 1)) =
        K₂ * (|c| ^ γ * (|c| ^ β) ^ (p - 1)) by dsimp [K₂]; ring,
      hcancel, mul_one]
    exact le_max_right _ _

/-- For `1 < p` and `γ ≤ -1`, `realPowerWeight γ` does not belong to
`IsMuckenhouptWeight volume p`. -/
theorem not_isMuckenhouptWeight_realPowerWeight_of_le_neg_one {p γ : ℝ} (hp : 1 < p)
    (hγ : γ ≤ -1) :
    ¬ IsMuckenhouptWeight (volume : Measure ℝ) p (realPowerWeight γ) := fun hw ↦ by
  have hfin := hw.withDensity_ball_lt_top hp (x := (0 : ℝ)) zero_lt_one
    (by simp [Real.volume_ball] : (volume : Measure ℝ) (ball 0 1) < ∞)
  rw [withDensity_apply _ measurableSet_ball,
    setLIntegral_ball_zero_one_realPowerWeight_eq_top hγ] at hfin
  exact lt_irrefl ∞ hfin

/-- For `γ ≤ -1`, `realPowerWeight γ` does not belong to `IsMuckenhouptOne volume`. -/
theorem not_isMuckenhouptOne_realPowerWeight_of_le_neg_one {γ : ℝ} (hγ : γ ≤ -1) :
    ¬ IsMuckenhouptOne (volume : Measure ℝ) (realPowerWeight γ) := fun h1 ↦
  not_isMuckenhouptWeight_realPowerWeight_of_le_neg_one one_lt_two hγ
    (h1.isMuckenhouptWeight one_lt_two)

/-- For `1 < p` and `p - 1 ≤ γ`, `muckenhouptConst volume p (realPowerWeight γ) = ∞`. -/
theorem muckenhouptConst_realPowerWeight_eq_top_of_ge {p γ : ℝ} (hp : 1 < p) (hγ : p - 1 ≤ γ) :
    muckenhouptConst (volume : Measure ℝ) p (realPowerWeight γ) = ∞ := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hγ_gt : -1 < γ := by linarith
  have hγ1 : 0 < 1 + γ := by linarith
  let β : ℝ := -γ / (p - 1)
  have hβ_le : β ≤ -1 := by dsimp [β]; rw [div_le_iff₀ hp1]; linarith
  have hdual : (fun y : ℝ ↦ realPowerWeight γ y ^ (-(1 / (p - 1)))) = realPowerWeight β := by
    ext y; rw [realPowerWeight_apply, realPowerWeight_apply, ← ENNReal.rpow_mul]
    congr 1; dsimp [β]; ring
  have hle := mul_rpow_setLAverage_le_muckenhouptConst (volume : Measure ℝ) p (realPowerWeight γ)
    (0 : ℝ) zero_lt_one
  have hvol : (volume : Measure ℝ) (ball (0 : ℝ) 1) = 2 := by rw [Real.volume_ball]; norm_num
  have havg_w_pos : ⨍⁻ y in ball (0 : ℝ) 1, realPowerWeight γ y ∂volume ≠ 0 := by
    rw [setLAverage_eq, hvol, setLIntegral_ball_zero_realPowerWeight hγ_gt zero_lt_one]
    exact (ENNReal.div_pos (ENNReal.ofReal_pos.mpr (by positivity)).ne' (by norm_num)).ne'
  have havg_dual_top :
      ⨍⁻ y in ball (0 : ℝ) 1, realPowerWeight γ y ^ (-(1 / (p - 1))) ∂volume = ∞ := by
    rw [hdual, setLAverage_eq, hvol, setLIntegral_ball_zero_one_realPowerWeight_eq_top hβ_le,
      ENNReal.top_div_of_ne_top (by norm_num)]
  rw [havg_dual_top, ENNReal.top_rpow_of_pos hp1, ENNReal.mul_top havg_w_pos] at hle
  exact top_le_iff.mp hle

/-- For `1 < p` and `p - 1 ≤ γ`, `realPowerWeight γ` does not belong to
`IsMuckenhouptWeight volume p`. -/
theorem not_isMuckenhouptWeight_realPowerWeight_of_ge {p γ : ℝ} (hp : 1 < p) (hγ : p - 1 ≤ γ) :
    ¬ IsMuckenhouptWeight (volume : Measure ℝ) p (realPowerWeight γ) := by
  rw [isMuckenhouptWeight_iff, muckenhouptConst_realPowerWeight_eq_top_of_ge hp hγ]; simp

/-- For `0 < γ`, `realPowerWeight γ` does not belong to `IsMuckenhouptOne volume`. -/
theorem not_isMuckenhouptOne_realPowerWeight_of_pos {γ : ℝ} (hγ : 0 < γ) :
    ¬ IsMuckenhouptOne (volume : Measure ℝ) (realPowerWeight γ) := by
  have hp : 1 < 1 + γ / 2 := by linarith
  exact fun h1 ↦ not_isMuckenhouptWeight_realPowerWeight_of_ge hp (by linarith)
    (h1.isMuckenhouptWeight hp)

/-- Nontrivial positive witness on `ℝ`: there exists an $A_1(\mathrm{d}x)$ weight. -/
theorem exists_isMuckenhouptOne_real : ∃ w : ℝ → ℝ≥0∞, IsMuckenhouptOne volume w :=
  ⟨realPowerWeight (-1 / 2), isMuckenhouptOne_realPowerWeight (by norm_num) (by norm_num)⟩

/-- Nontrivial negative witness on `ℝ`: there exists an almost-everywhere positive, finite,
measurable weight on `ℝ` that is not in $A_1(\mathrm{d}x)$. -/
theorem exists_not_isMuckenhouptOne_real :
    ∃ w : ℝ → ℝ≥0∞, AEMeasurable w volume ∧ (∀ᵐ x ∂(volume : Measure ℝ), 0 < w x ∧ w x < ∞) ∧
      ¬ IsMuckenhouptOne volume w :=
  ⟨realPowerWeight 1, (measurable_realPowerWeight 1).aemeasurable, ae_pos_lt_top_realPowerWeight 1,
    not_isMuckenhouptOne_realPowerWeight_of_pos zero_lt_one⟩

/-- Nontrivial positive witness on `ℝ`: for every `1 < p`, there exists an $A_p(\mathrm{d}x)$
weight. -/
theorem exists_isMuckenhouptWeight_real {p : ℝ} (hp : 1 < p) :
    ∃ w : ℝ → ℝ≥0∞, IsMuckenhouptWeight volume p w :=
  ⟨realPowerWeight (-1 / 2), isMuckenhouptWeight_realPowerWeight hp (by norm_num) (by linarith)⟩

/-- Nontrivial negative witness on `ℝ`: for every `1 < p`, there exists an almost-everywhere
positive, finite, measurable weight on `ℝ` that is not in $A_p(\mathrm{d}x)$. -/
theorem exists_not_isMuckenhouptWeight_real {p : ℝ} (hp : 1 < p) :
    ∃ w : ℝ → ℝ≥0∞, AEMeasurable w volume ∧ (∀ᵐ x ∂(volume : Measure ℝ), 0 < w x ∧ w x < ∞) ∧
      ¬ IsMuckenhouptWeight volume p w :=
  ⟨realPowerWeight (p - 1), (measurable_realPowerWeight (p - 1)).aemeasurable,
    ae_pos_lt_top_realPowerWeight (p - 1),
    not_isMuckenhouptWeight_realPowerWeight_of_ge hp le_rfl⟩

end PowerWeightsReal

end MeasureTheory

end
