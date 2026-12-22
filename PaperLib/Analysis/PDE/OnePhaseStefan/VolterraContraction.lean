/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.OnePhaseStefan.LayerRepresentation

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Volterra Integral Operator, Square-Root Contraction Estimate, and Horizon Uniqueness

Volterra free-boundary integral operator, on-curve continuity, unified `O(√(t - t_s))`
contraction estimate, and finite-horizon uniqueness for `IsHorizonVolterraPair` (under standard
Lean axioms):

1. **Volterra curve and integral operator** (`volterraCurve`, `volterraIntegralOp`):
   Lipschitz/boundedness
   properties (`volterraCurve_lip_and_bdd`), weakly singular history integral
   (`integral_inv_mul_sqrt_sub_le`), on-curve continuity (`continuousOn_onCurve_curvePotentialX`),
   and full `[0, T]` continuity (`continuousOn_volterraIntegralOp`).
2. **Unified `O(√(t - t_s))` Volterra Lipschitz estimate** (`abs_volterraIntegralOp_sub_le`) and
   **horizon Volterra uniqueness** (`volterraPair_unique`).

## Main declarations

- `PaperLib.PDE.volterraCurve`,
  `PaperLib.PDE.volterraIntegralOp`.
- `PaperLib.PDE.volterraCurve_lip_and_bdd`,
  `PaperLib.PDE.continuousOn_onCurve_curvePotentialX`,
  `PaperLib.PDE.continuousOn_volterraIntegralOp`.
- `PaperLib.PDE.abs_volterraIntegralOp_sub_le`,
  `PaperLib.PDE.volterraPair_unique`.

## References

* Shumon Koga, Cenk Demir, Miroslav Krstic, *Event-Triggered Safe Stabilizing Boundary Control
  for the Stefan PDE System with Actuator Dynamics*, arXiv:2210.01454 (2022) (source licensed
  under CC BY 4.0).
-/

public section

namespace PaperLib.PDE

open Filter MeasureTheory Set
open scoped Topology

/-! ### 1. Volterra Curve, Step Operator, and On-Curve Continuity -/

/-- Candidate free-boundary trajectory `s(t) = s₀ - ∫₀ᵗ v(τ) dτ` associated with interface gradient
density `v`. -/
noncomputable def volterraCurve (s₀ : ℝ) (v : ℝ → ℝ) (t : ℝ) : ℝ :=
  s₀ - ∫ τ in (0 : ℝ)..t, v τ

/-- Definitional unfolding of `volterraCurve`. -/
theorem volterraCurve_def (s₀ : ℝ) (v : ℝ → ℝ) (t : ℝ) :
    volterraCurve s₀ v t = s₀ - ∫ τ in (0 : ℝ)..t, v τ := by rfl

/-- Fixed-point operator on `[0, T]` for the Cannon–Fasano–Primicerio Volterra integral equation,
evaluating to `u₀'(s₀)` for `t ≤ 0` and `2 * stefanLayerTempX` along `volterraCurve s₀ w` for
`t > 0`. -/
noncomputable def volterraIntegralOp (T s₀ : ℝ) (u₀ q w : ℝ → ℝ) (t : ℝ) : ℝ :=
  if t ≤ 0 then derivWithin u₀ (Set.Icc 0 s₀) s₀
  else 2 * stefanLayerTempX T s₀ u₀ q (volterraCurve s₀ w) w (volterraCurve s₀ w t) t

/-- Definitional unfolding of `volterraIntegralOp`. -/
theorem volterraIntegralOp_def (T s₀ : ℝ) (u₀ q w : ℝ → ℝ) (t : ℝ) :
    volterraIntegralOp T s₀ u₀ q w t =
      if t ≤ 0 then derivWithin u₀ (Set.Icc 0 s₀) s₀
      else 2 * stefanLayerTempX T s₀ u₀ q (volterraCurve s₀ w) w (volterraCurve s₀ w t) t := by rfl

/-- Initial value, `M`-Lipschitz continuity, and linear growth bound for `volterraCurve s₀ w` on
`[0, T]`. -/
theorem volterraCurve_lip_and_bdd {T s₀ M : ℝ} {w : ℝ → ℝ}
    (hw_cont : ContinuousOn w (Set.Icc 0 T)) (hw_bdd : ∀ τ ∈ Set.Icc 0 T, |w τ| ≤ M) :
    volterraCurve s₀ w 0 = s₀ ∧
    (∀ a ∈ Set.Icc 0 T, ∀ b ∈ Set.Icc 0 T,
      |volterraCurve s₀ w a - volterraCurve s₀ w b| ≤ M * |a - b|) ∧
    ∀ t ∈ Set.Icc 0 T, |volterraCurve s₀ w t| ≤ |s₀| + T * max M 0 := by
  refine ⟨by simp [volterraCurve_def], fun a ha b hb ↦ ?_, fun t ht ↦ ?_⟩
  · have hi_a : IntervalIntegrable w volume 0 a :=
      (hw_cont.mono (Set.Icc_subset_Icc_right ha.2)).intervalIntegrable_of_Icc ha.1
    have hi_ab : IntervalIntegrable w volume a b := by
      rcases le_total a b with hle | hge
      · exact (hw_cont.mono (Set.Icc_subset_Icc ha.1 hb.2)).intervalIntegrable_of_Icc hle
      · exact ((hw_cont.mono (Set.Icc_subset_Icc hb.1 ha.2)).intervalIntegrable_of_Icc hge).symm
    have hdiff : volterraCurve s₀ w a - volterraCurve s₀ w b = ∫ τ in a..b, w τ := by
      have hadj := intervalIntegral.integral_add_adjacent_intervals hi_a hi_ab
      rw [volterraCurve_def, volterraCurve_def]
      linarith
    rw [hdiff, ← Real.norm_eq_abs]
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b) (C := M)
      (f := w) fun τ hτ ↦ by
        rw [Real.norm_eq_abs]
        exact hw_bdd τ (Set.uIcc_subset_Icc ha hb (Set.uIoc_subset_uIcc hτ))
    rwa [abs_sub_comm b a] at hnorm
  · have hT : 0 ≤ T := ht.1.trans ht.2
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := t)
      (C := max M 0) (f := w) fun τ hτ ↦ by
        rw [Set.uIoc_of_le ht.1] at hτ
        rw [Real.norm_eq_abs]
        exact (hw_bdd τ ⟨hτ.1.le, hτ.2.trans ht.2⟩).trans (le_max_left M 0)
    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg ht.1] at hnorm
    rw [volterraCurve_def]
    have htri := abs_sub s₀ (∫ τ in (0 : ℝ)..t, w τ)
    have hmul : max M 0 * t ≤ T * max M 0 := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right ht.2 (le_max_right M 0)
    linarith [hT]

/-- Exact FTC upper bound `∫ τ in a..b, ((t - τ) * √(t - τ))⁻¹ ≤ 2 / √(t - b)` for `a ≤ b < t`. -/
private theorem integral_inv_mul_sqrt_sub_le {a b t : ℝ} (hab : a ≤ b) (hbt : b < t) :
    ∫ τ in a..b, ((t - τ) * Real.sqrt (t - τ))⁻¹ ≤ 2 / Real.sqrt (t - b) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · rw [intervalIntegral.integral_same]
    exact div_nonneg zero_le_two (Real.sqrt_nonneg _)
  · let Φ : ℝ → ℝ := fun τ ↦ 2 * (Real.sqrt (t - τ))⁻¹
    have hΦ_deriv : ∀ τ ∈ Set.Icc a b,
        HasDerivAt Φ (((t - τ) * Real.sqrt (t - τ))⁻¹) τ := by
      intro τ hτ
      have hpos : 0 < t - τ := sub_pos.mpr (hτ.2.trans_lt hbt)
      have hsub : HasDerivAt (fun s : ℝ ↦ t - s) (-1) τ := by
        simpa using (hasDerivAt_id' τ).const_sub t
      have hsq : HasDerivAt (fun s : ℝ ↦ Real.sqrt (t - s)) (-1 / (2 * Real.sqrt (t - τ))) τ := by
        simpa [div_eq_mul_inv, mul_comm] using hsub.sqrt hpos.ne'
      have hinv := (hsq.inv (Real.sqrt_pos.mpr hpos).ne').const_mul 2
      refine hinv.congr_deriv ?_
      rw [Real.sq_sqrt hpos.le]
      field_simp [hpos.ne', (Real.sqrt_pos.mpr hpos).ne']
    have hΦ_cont : ContinuousOn Φ (Set.Icc a b) :=
      fun τ hτ ↦ (hΦ_deriv τ hτ).continuousAt.continuousWithinAt
    have hf_cont : ContinuousOn (fun τ : ℝ ↦ ((t - τ) * Real.sqrt (t - τ))⁻¹) (Set.Icc a b) := by
      refine ContinuousOn.inv₀ ((continuousOn_const.sub continuousOn_id).mul
        (Real.continuous_sqrt.comp_continuousOn (continuousOn_const.sub continuousOn_id))) ?_
      intro τ hτ
      have hpos : 0 < t - τ := sub_pos.mpr (hτ.2.trans_lt hbt)
      exact mul_ne_zero hpos.ne' (Real.sqrt_pos.mpr hpos).ne'
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hlt.le hΦ_cont
      (fun τ hτ ↦ hΦ_deriv τ ⟨hτ.1.le, hτ.2.le⟩) (hf_cont.intervalIntegrable_of_Icc hlt.le)
    rw [hftc]
    dsimp only [Φ]
    have ha_nn : 0 ≤ 2 * (Real.sqrt (t - a))⁻¹ := by positivity
    rw [div_eq_mul_inv]
    linarith

/-- Continuity on `[0, T]` of the on-curve direct value `t ↦ curvePotentialX T γ μ (γ t) t` for any
`L`-Lipschitz curve `γ` and bounded measurable density `μ` on `[0, T]`. -/
theorem continuousOn_onCurve_curvePotentialX {T L M : ℝ} {γ μ : ℝ → ℝ} (hT : 0 ≤ T)
    (hγ_lip : ∀ t₁ ∈ Set.Icc 0 T, ∀ t₂ ∈ Set.Icc 0 T, |γ t₁ - γ t₂| ≤ L * |t₁ - t₂|)
    (hμ_meas : AEStronglyMeasurable μ (volume.restrict (Set.Ioc 0 T)))
    (hμ_bdd : ∀ τ ∈ Set.Icc 0 T, |μ τ| ≤ M) :
    ContinuousOn (fun t ↦ curvePotentialX T γ μ (γ t) t) (Set.Icc 0 T) := by
  have hM_nn : 0 ≤ M := (abs_nonneg _).trans (hμ_bdd 0 ⟨le_rfl, hT⟩)
  have hγ_cont : ContinuousOn γ (Set.Icc 0 T) := continuousOn_of_lipschitz_Icc hγ_lip
  obtain ⟨τm, _, hmax_γ⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr hT⟩
    (continuous_abs.comp_continuousOn hγ_cont)
  set Γ : ℝ := |γ τm|
  set C_tail : ℝ := max L 0 * M / (2 * Real.sqrt Real.pi) + 1 with hC_tail_def
  have hC_tail_pos : 0 < C_tail := by
    rw [hC_tail_def]
    positivity
  intro t₀ ht₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  rcases eq_or_lt_of_le ht₀.1 with ht0 | ht₀_pos
  · rw [← ht0]
    set δ : ℝ := ((ε / 2) / C_tail) ^ 2
    refine ⟨δ, by positivity, fun t ht hdist ↦ ?_⟩
    rw [Real.dist_eq, curvePotentialX_of_nonpos hT γ μ (γ 0) le_rfl, sub_zero]
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1] at hdist
    rw [curvePotentialX_eq_integral_t hγ_lip hμ_meas hμ_bdd (γ t) ht]
    have hb := abs_integral_onCurveKernelX_le_sqrt le_rfl ht.1 ht.2 hγ_lip hμ_bdd
    rw [sub_zero] at hb
    have hsq : Real.sqrt t ≤ (ε / 2) / C_tail :=
      (Real.sqrt_le_sqrt hdist.le).trans_eq (Real.sqrt_sq (by positivity))
    have hlt_eps : (max L 0 * M / (2 * Real.sqrt Real.pi)) * Real.sqrt t < ε := by
      have h1 : (max L 0 * M / (2 * Real.sqrt Real.pi)) * Real.sqrt t ≤
          C_tail * ((ε / 2) / C_tail) :=
        mul_le_mul (by linarith [hC_tail_def]) hsq (Real.sqrt_nonneg _) hC_tail_pos.le
      rw [mul_div_cancel₀ _ hC_tail_pos.ne'] at h1
      linarith
    exact hb.trans_lt hlt_eps
  · set η : ℝ := min (t₀ / 3) (((ε / 4) / C_tail) ^ 2 / 2)
    have hη_pos : 0 < η := lt_min (div_pos ht₀_pos (by norm_num)) (by positivity)
    set a : ℝ := t₀ - η with ha_def
    have ha_nn : 0 ≤ a := by
      have : η ≤ t₀ / 3 := min_le_left _ _
      linarith [ha_def, ht₀_pos]
    have ha_lt_t₀ : a < t₀ := by linarith [ha_def]
    have ha_le_T : a ≤ T := ha_lt_t₀.le.trans ht₀.2
    have hsqrt_2η : (max L 0 * M / (2 * Real.sqrt Real.pi)) * Real.sqrt (2 * η) ≤ ε / 4 := by
      have h2η : 2 * η ≤ ((ε / 4) / C_tail) ^ 2 := by
        have : η ≤ ((ε / 4) / C_tail) ^ 2 / 2 := min_le_right _ _
        linarith
      have hsq : Real.sqrt (2 * η) ≤ (ε / 4) / C_tail :=
        (Real.sqrt_le_sqrt h2η).trans_eq (Real.sqrt_sq (by positivity))
      calc
        (max L 0 * M / (2 * Real.sqrt Real.pi)) * Real.sqrt (2 * η) ≤
            C_tail * ((ε / 4) / C_tail) :=
          mul_le_mul (by linarith [hC_tail_def]) hsq (Real.sqrt_nonneg _) hC_tail_pos.le
        _ = ε / 4 := mul_div_cancel₀ _ hC_tail_pos.ne'
    have htrunk_cont : ContinuousAt
        (fun p : ℝ × ℝ ↦ ∫ τ in (0 : ℝ)..a, causalHeatKernelX (p.1 - γ τ) (p.2 - τ) * μ τ)
        (γ t₀, t₀) := by
      let W₀ : ℝ := |γ t₀| + 1 + Γ
      let C₁ : ℝ := (W₀ / (4 * Real.sqrt Real.pi * (η / 2) * Real.sqrt (η / 2))) * M
      have hnhds : {p : ℝ × ℝ | |p.1 - γ t₀| < 1 ∧ t₀ - η / 2 < p.2} ∈ 𝓝 (γ t₀, t₀) :=
        Filter.inter_mem
          ((isOpen_lt (continuous_abs.comp (continuous_fst.sub continuous_const))
            continuous_const).mem_nhds (by simp))
          ((isOpen_lt continuous_const continuous_snd).mem_nhds
            (show t₀ - η / 2 < t₀ by linarith))
      refine intervalIntegral.continuousAt_of_dominated_interval (bound := fun _ ↦ C₁) ?_ ?_
        intervalIntegrable_const ?_
      · filter_upwards [hnhds] with p _
        rw [Set.uIoc_of_le ha_nn]
        have hγ_sub : ContinuousOn γ (Set.Icc 0 a) :=
          hγ_cont.mono (Set.Icc_subset_Icc_right ha_le_T)
        have hS : MeasurableSet (Set.Ioc 0 a ∩ Set.Iio p.2) :=
          measurableSet_Ioc.inter measurableSet_Iio
        have hmap : ContinuousOn (fun τ : ℝ ↦ (p.1 - γ τ, p.2 - τ))
            (Set.Ioc 0 a ∩ Set.Iio p.2) :=
          (continuousOn_const.sub
            (hγ_sub.mono fun _ (hτ : _ ∈ Set.Ioc 0 a ∩ Set.Iio p.2) ↦ ⟨hτ.1.1.le, hτ.1.2⟩)).prodMk
            (continuousOn_const.sub continuousOn_id)
        have hc1 : ContinuousOn (fun τ ↦ causalHeatKernelX (p.1 - γ τ) (p.2 - τ))
            (Set.Ioc 0 a ∩ Set.Iio p.2) := fun τ hτ ↦
          ((continuousAt_causalHeatKernel_of_pos (p.1 - γ τ)
            (sub_pos.mpr hτ.2)).2.1).comp_continuousWithinAt_of_eq
            (hmap τ hτ) rfl
        have hm1 : AEStronglyMeasurable
            ((Set.Iio p.2).indicator fun τ ↦ causalHeatKernelX (p.1 - γ τ) (p.2 - τ))
            (volume.restrict (Set.Ioc 0 a)) := by
          rw [aestronglyMeasurable_indicator_iff measurableSet_Iio,
            Measure.restrict_restrict measurableSet_Iio, Set.inter_comm]
          exact hc1.aestronglyMeasurable hS
        have hind : Set.EqOn
            ((Set.Iio p.2).indicator fun τ ↦ causalHeatKernelX (p.1 - γ τ) (p.2 - τ))
            (fun τ ↦ causalHeatKernelX (p.1 - γ τ) (p.2 - τ)) (Set.Ioc 0 a) := fun τ _ ↦ by
          dsimp only
          by_cases hlt : τ < p.2
          · exact Set.indicator_of_mem hlt _
          · rw [Set.indicator_of_notMem hlt, causalHeatKernelX_of_nonpos _ (by linarith)]
        exact (hm1.congr (ae_restrict_of_forall_mem measurableSet_Ioc hind)).mul
          (hμ_meas.mono_set (Set.Ioc_subset_Ioc_right ha_le_T))
      · filter_upwards [hnhds] with p ⟨hpx, hpt⟩
        refine ae_of_all _ fun τ hτ ↦ ?_
        rw [Set.uIoc_of_le ha_nn] at hτ
        have hτ_mem : τ ∈ Set.Icc 0 T := ⟨hτ.1.le, hτ.2.trans ha_le_T⟩
        have hσ_ge : η / 2 ≤ p.2 - τ := by linarith [ha_def, hτ.2]
        have hσ_pos : 0 < p.2 - τ := (half_pos hη_pos).trans_le hσ_ge
        rw [Real.norm_eq_abs, abs_mul, abs_causalHeatKernelX_eq _ hσ_pos]
        have hexp : Real.exp (-(p.1 - γ τ) ^ 2 / (4 * (p.2 - τ))) ≤ 1 :=
          Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
            (by positivity))
        have hw : |p.1 - γ τ| ≤ W₀ := by
          have ha1 := abs_add_le (p.1 - γ t₀) (γ t₀ - γ τ)
          have hb1 := abs_sub (γ t₀) (γ τ)
          rw [sub_add_sub_cancel] at ha1
          have hγτ : |γ τ| ≤ Γ := isMaxOn_iff.mp hmax_γ τ hτ_mem
          dsimp only [W₀]
          linarith
        have hden : 4 * Real.sqrt Real.pi * (η / 2) * Real.sqrt (η / 2) ≤
            4 * Real.sqrt Real.pi * (p.2 - τ) * Real.sqrt (p.2 - τ) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hσ_ge (by positivity))
            (Real.sqrt_le_sqrt hσ_ge) (by positivity) (by positivity)
        have hk_le := (mul_le_of_le_one_right (by positivity) hexp).trans
          ((div_le_div_of_nonneg_right hw (by positivity)).trans
            (div_le_div_of_nonneg_left ((abs_nonneg _).trans hw) (by positivity) hden))
        exact mul_le_mul hk_le (hμ_bdd τ hτ_mem) (abs_nonneg _) (by positivity)
      · refine ae_of_all _ fun τ hτ ↦ ?_
        rw [Set.uIoc_of_le ha_nn] at hτ
        have hpos : 0 < t₀ - τ := by linarith [hτ.2]
        have hshift : ContinuousAt (fun p : ℝ × ℝ ↦ (p.1 - γ τ, p.2 - τ)) (γ t₀, t₀) :=
          ((continuous_fst.sub continuous_const).prodMk
            (continuous_snd.sub continuous_const)).continuousAt
        exact (((continuousAt_causalHeatKernel_of_pos (γ t₀ - γ τ) hpos).2.1).comp_of_eq
          hshift rfl).mul
          continuousAt_const
    obtain ⟨δ_tr, hδ_tr_pos, htr_close⟩ := Metric.continuousAt_iff.mp htrunk_cont (ε / 3)
      (by positivity)
    obtain ⟨δ_γ, hδ_γ_pos, hγ_osc⟩ := Metric.continuousWithinAt_iff.mp (hγ_cont t₀ ht₀) δ_tr
      hδ_tr_pos
    set δ : ℝ := min (min δ_tr δ_γ) (η / 2)
    have hδ_pos : 0 < δ := lt_min (lt_min hδ_tr_pos hδ_γ_pos) (half_pos hη_pos)
    refine ⟨δ, hδ_pos, fun t ht hdist ↦ ?_⟩
    have ht_η : |t - t₀| < η / 2 := by
      rw [Real.dist_eq] at hdist
      exact hdist.trans_le (min_le_right _ _)
    have ht_ge_a : a ≤ t := by linarith [ha_def, (abs_lt.mp ht_η).1]
    have hd_2d : dist (γ t, t) (γ t₀, t₀) < δ_tr := by
      refine max_lt ?_ (hdist.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
      exact hγ_osc ht (hdist.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
    have htr_lt : |(∫ τ in (0 : ℝ)..a, causalHeatKernelX (γ t - γ τ) (t - τ) * μ τ) -
        ∫ τ in (0 : ℝ)..a, causalHeatKernelX (γ t₀ - γ τ) (t₀ - τ) * μ τ| < ε / 3 := by
      simpa only [Real.dist_eq] using htr_close hd_2d
    have htail_t : |∫ τ in a..t, causalHeatKernelX (γ t - γ τ) (t - τ) * μ τ| ≤ ε / 4 := by
      refine (abs_integral_onCurveKernelX_le_sqrt ha_nn ht_ge_a ht.2 hγ_lip hμ_bdd).trans ?_
      refine (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by positivity)).trans hsqrt_2η
      linarith [ha_def, (abs_lt.mp ht_η).2, hη_pos]
    have htail_0 : |∫ τ in a..t₀, causalHeatKernelX (γ t₀ - γ τ) (t₀ - τ) * μ τ| ≤ ε / 4 := by
      refine (abs_integral_onCurveKernelX_le_sqrt ha_nn ha_lt_t₀.le ht₀.2 hγ_lip hμ_bdd).trans ?_
      refine (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by positivity)).trans hsqrt_2η
      linarith [ha_def, hη_pos]
    rw [curvePotentialX_eq_integral_t hγ_lip hμ_meas hμ_bdd (γ t) ht,
      curvePotentialX_eq_integral_t hγ_lip hμ_meas hμ_bdd (γ t₀) ht₀,
      ← intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_curveKernelX_mul le_rfl ha_nn ha_le_T hγ_lip hμ_meas hμ_bdd (γ t) ht)
        (intervalIntegrable_curveKernelX_mul ha_nn ht_ge_a ht.2 hγ_lip hμ_meas hμ_bdd (γ t) ht),
      ← intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_curveKernelX_mul le_rfl ha_nn ha_le_T hγ_lip hμ_meas hμ_bdd (γ t₀) ht₀)
        (intervalIntegrable_curveKernelX_mul ha_nn ha_lt_t₀.le ht₀.2 hγ_lip hμ_meas hμ_bdd
          (γ t₀) ht₀),
      Real.dist_eq]
    set I_t := ∫ τ in (0 : ℝ)..a, causalHeatKernelX (γ t - γ τ) (t - τ) * μ τ
    set I_0 := ∫ τ in (0 : ℝ)..a, causalHeatKernelX (γ t₀ - γ τ) (t₀ - τ) * μ τ
    set J_t := ∫ τ in a..t, causalHeatKernelX (γ t - γ τ) (t - τ) * μ τ
    set J_0 := ∫ τ in a..t₀, causalHeatKernelX (γ t₀ - γ τ) (t₀ - τ) * μ τ
    have hrew : (I_t + J_t) - (I_0 + J_0) = (I_t - I_0) + J_t + (-J_0) := by ring
    rw [hrew]
    have h1 := abs_add_le ((I_t - I_0) + J_t) (-J_0)
    have h2 := abs_add_le (I_t - I_0) J_t
    rw [abs_neg] at h1
    linarith

/-- Continuity of `volterraIntegralOp T s₀ u₀ q w` on `[0, T]` (`0 < T`) whenever `w` is continuous
on
`[0, T]` and `volterraCurve s₀ w > 0` on `[0, T]`. -/
theorem continuousOn_volterraIntegralOp {T s₀ : ℝ} {u₀ q w : ℝ → ℝ}
    (hT : 0 < T) (hs₀ : 0 < s₀) (hu₀ : ContDiffOn ℝ 1 u₀ (Set.Icc 0 s₀)) (hbc : u₀ s₀ = 0)
    (hq : PDE.IsPiecewiseContinuousOnIci q) (hw_cont : ContinuousOn w (Set.Icc 0 T))
    (hw_pos : ∀ t ∈ Set.Icc 0 T, 0 < volterraCurve s₀ w t) :
    ContinuousOn (volterraIntegralOp T s₀ u₀ q w) (Set.Icc 0 T) := by
  obtain ⟨Mq, _, hMq⟩ := hq.exists_abs_le_on_Icc hT.le
  obtain ⟨τw, _, hmax_w⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr hT.le⟩
    (continuous_abs.comp_continuousOn hw_cont)
  set Mw : ℝ := |w τw|
  have hw_bdd : ∀ τ ∈ Set.Icc 0 T, |w τ| ≤ Mw := fun τ hτ ↦ isMaxOn_iff.mp hmax_w τ hτ
  have hw_meas : AEStronglyMeasurable w (volume.restrict (Set.Ioc 0 T)) :=
    (hw_cont.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  set γ : ℝ → ℝ := volterraCurve s₀ w
  obtain ⟨hγ0, hγ_lip, _⟩ := volterraCurve_lip_and_bdd (s₀ := s₀) hw_cont hw_bdd
  have hγ_cont : ContinuousOn γ (Set.Icc 0 T) := continuousOn_of_lipschitz_Icc hγ_lip
  have hc_s : ContinuousOn (fun t ↦ curvePotentialX T γ w (γ t) t) (Set.Icc 0 T) :=
    continuousOn_onCurve_curvePotentialX hT.le hγ_lip hw_meas hw_bdd
  have hc_0 : ContinuousOn (fun t ↦ curvePotentialX T (fun _ ↦ 0) q (γ t) t) (Set.Icc 0 T) := by
    intro t ht
    have hmap : ContinuousWithinAt (fun τ : ℝ ↦ (γ τ, τ)) (Set.Icc 0 T) t :=
      (hγ_cont t ht).prodMk continuousWithinAt_id
    exact (offCurve_c21_curvePotential (γ := fun _ ↦ 0) continuousOn_const
      (aestronglyMeasurable_of_isPiecewiseContinuousOnIci hq hT.le) hMq ht
      (hw_pos t ht).ne').1.1.comp_continuousWithinAt_of_eq hmap rfl
  have hc_ns : ContinuousOn (fun t ↦ curvePotentialX T (fun τ ↦ -γ τ) w (γ t) t)
      (Set.Icc 0 T) := by
    intro t ht
    have hmap : ContinuousWithinAt (fun τ : ℝ ↦ (γ τ, τ)) (Set.Icc 0 T) t :=
      (hγ_cont t ht).prodMk continuousWithinAt_id
    have hpos := hw_pos t ht
    exact (offCurve_c21_curvePotential (γ := fun τ ↦ -γ τ) hγ_cont.neg hw_meas hw_bdd ht
      (by linarith : γ t ≠ -γ t)).1.1.comp_continuousWithinAt_of_eq hmap rfl
  let g_init : ℝ → ℝ := fun t ↦
    if t ≤ 0 then derivWithin u₀ (Set.Icc 0 s₀) s₀ else 2 * initPotentialX s₀ u₀ (γ t) t
  have hc_init : ContinuousOn g_init (Set.Icc 0 T) := by
    intro t₀ ht₀
    rcases eq_or_lt_of_le ht₀.1 with ht0 | ht₀_pos
    · rw [← ht0]
      let cl : ℝ → ℝ := fun t ↦ max 0 (min T t)
      have hrate : Tendsto (fun t : ℝ ↦ (γ (cl t) - s₀) / Real.sqrt t) (𝓝[>] 0) (𝓝 0) := by
        have hsqrt0 : Tendsto (fun t : ℝ ↦ Mw * Real.sqrt t) (𝓝[>] 0) (𝓝 0) := by
          simpa using ((Real.continuous_sqrt.tendsto 0).const_mul Mw).mono_left nhdsWithin_le_nhds
        refine squeeze_zero_norm' ?_ hsqrt0
        filter_upwards [self_mem_nhdsWithin,
          nhdsWithin_le_nhds (Iio_mem_nhds hT)] with t (ht_pos : 0 < t) (ht_lt : t < T)
        have hcl_eq : cl t = t := by
          dsimp only [cl]
          rw [min_eq_right ht_lt.le, max_eq_right ht_pos.le]
        rw [hcl_eq, ← hγ0, Real.norm_eq_abs, abs_div, abs_of_pos (Real.sqrt_pos.mpr ht_pos)]
        have hlip0 := hγ_lip t ⟨ht_pos.le, ht_lt.le⟩ 0 ⟨le_rfl, hT.le⟩
        rw [sub_zero, abs_of_pos ht_pos] at hlip0
        calc
          |γ t - γ 0| / Real.sqrt t ≤ (Mw * t) / Real.sqrt t :=
            div_le_div_of_nonneg_right hlip0 (Real.sqrt_nonneg _)
          _ = Mw * Real.sqrt t := by
            rw [div_eq_iff (Real.sqrt_pos.mpr ht_pos).ne', mul_assoc,
              Real.mul_self_sqrt ht_pos.le]
      have hlim := tendsto_two_mul_initPotentialX_at_zero hs₀ hu₀ hbc hrate
      rw [Metric.continuousWithinAt_iff]
      intro ε hε
      obtain ⟨δ₁, hδ₁, hclose⟩ := Metric.tendsto_nhdsWithin_nhds.mp hlim ε hε
      refine ⟨min δ₁ T, lt_min hδ₁ hT, fun t ht hdist ↦ ?_⟩
      rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
      · simp [g_init, hε]
      · have hcl_eq : cl t = t := by
          dsimp only [cl]
          rw [min_eq_right ht.2, max_eq_right ht_pos.le]
        have hd_lt : dist t 0 < δ₁ := hdist.trans_le (min_le_left _ _)
        have h1 := hclose ht_pos hd_lt
        rw [hcl_eq] at h1
        simpa only [g_init, not_le.mpr ht_pos, le_rfl, ↓reduceIte] using h1
    · have hmap : ContinuousWithinAt (fun τ : ℝ ↦ (γ τ, τ)) (Set.Icc 0 T) t₀ :=
        (hγ_cont t₀ ht₀).prodMk continuousWithinAt_id
      have hc_at := ((continuousAt_initPotential_derivs_pos hs₀.le hu₀.continuousOn hbc (γ t₀)
        ht₀_pos).1.comp_continuousWithinAt_of_eq hmap rfl).const_mul 2
      refine hc_at.congr_of_eventuallyEq ?_ (by simp [g_init, not_le.mpr ht₀_pos])
      filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds ht₀_pos)] with t (ht_pos : 0 < t)
      simp [g_init, not_le.mpr ht_pos]
  have hsum : ContinuousOn (fun t ↦ g_init t + 4 * curvePotentialX T (fun _ ↦ 0) q (γ t) t +
      2 * curvePotentialX T γ w (γ t) t + 2 * curvePotentialX T (fun τ ↦ -γ τ) w (γ t) t)
      (Set.Icc 0 T) :=
    ((hc_init.add (continuousOn_const.mul hc_0)).add (continuousOn_const.mul hc_s)).add
      (continuousOn_const.mul hc_ns)
  refine hsum.congr fun t ht ↦ ?_
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · simp [volterraIntegralOp_def, g_init, curvePotentialX_of_nonpos hT.le]
  · simp only [volterraIntegralOp_def, g_init, not_le.mpr ht_pos, ↓reduceIte,
      stefanLayerTempX_def, γ]
    ring

/-! ### 2. Unified `O(√(t - t_s))` Lipschitz Estimate and Volterra Uniqueness -/

private theorem abs_causalHeatKernelX_sub_of_ge {σ₀ W B_sep : ℝ}
    (hσ₀ : 0 < σ₀) (hB_nn : 0 ≤ B_sep)
    (hB : ∀ ⦃z : ℝ⦄, σ₀ ≤ |z| → ∀ σ : ℝ,
      causalHeatKernel z σ ≤ B_sep ∧
        |causalHeatKernelX z σ| ≤ B_sep * |z| ∧
        |causalHeatKernelXX z σ| ≤ B_sep * (1 + z ^ 2))
    {z₁ z₂ : ℝ} (hz₁ : z₁ ∈ Set.Icc σ₀ W) (hz₂ : z₂ ∈ Set.Icc σ₀ W) (σ : ℝ) :
    |causalHeatKernelX z₁ σ - causalHeatKernelX z₂ σ| ≤
      (B_sep * (1 + W ^ 2)) * |z₁ - z₂| := by
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun z ↦ causalHeatKernelX z σ)
    (f' := fun z ↦ causalHeatKernelXX z σ)
    (s := Set.Icc σ₀ W) (x := z₂) (y := z₁) (C := B_sep * (1 + W ^ 2))
    (fun z _ ↦ (hasDerivAt_causalHeatKernelX_x z σ).hasDerivWithinAt)
    (fun z hz ↦ by
      rw [Real.norm_eq_abs]
      have hz_pos : 0 < z := hσ₀.trans_le hz.1
      have hsep : σ₀ ≤ |z| := by
        rw [abs_of_pos hz_pos]
        exact hz.1
      have hsq : z ^ 2 ≤ W ^ 2 := pow_le_pow_left₀ hz_pos.le hz.2 2
      exact (hB hsep σ).2.2.trans (mul_le_mul_of_nonneg_left (by linarith) hB_nn))
    (convex_Icc σ₀ W) hz₂ hz₁
  simpa only [Real.norm_eq_abs] using hmvt

/-- **Unified `O(√(t - t_s))` Volterra Lipschitz estimate**: if `w₁ = w₂` on `[0, t_s]` and
`|w₁ - w₂| ≤ D` on `[t_s, t]` with `0 < t - t_s ≤ 1`, then
`|volterraIntegralOp T s₀ u₀ q w₁ t - volterraIntegralOp T s₀ u₀ q w₂ t| ≤ C * √(t - t_s) * D`
for an
explicit constant depending only on `(s₀, B_sep, G, Mq, M, T)` and **independent of `t_s` and
`t`**. -/
theorem abs_volterraIntegralOp_sub_le {T t_s t s₀ σ₀ B_sep G Mq M D : ℝ} {u₀ q w₁ w₂ : ℝ → ℝ}
    (ht_s : 0 ≤ t_s) (hlt : t_s < t) (htT : t ≤ T) (hδ1 : t - t_s ≤ 1)
    (hs₀ : 0 < s₀) (hu₀ : ContDiffOn ℝ 1 u₀ (Set.Icc 0 s₀)) (hbc : u₀ s₀ = 0)
    (hG : ∀ y ∈ Set.Icc 0 s₀, |derivWithin u₀ (Set.Icc 0 s₀) y| ≤ G)
    (hq : PDE.IsPiecewiseContinuousOnIci q) (hMq : ∀ τ ∈ Set.Icc 0 T, |q τ| ≤ Mq)
    (hw₁_cont : ContinuousOn w₁ (Set.Icc 0 T)) (hw₂_cont : ContinuousOn w₂ (Set.Icc 0 T))
    (hw₁_bdd : ∀ τ ∈ Set.Icc 0 T, |w₁ τ| ≤ M) (hw₂_bdd : ∀ τ ∈ Set.Icc 0 T, |w₂ τ| ≤ M)
    (hσ₀ : 0 < σ₀) (hB_pos : 0 < B_sep)
    (hB : ∀ ⦃z : ℝ⦄, σ₀ ≤ |z| → ∀ σ : ℝ,
      causalHeatKernel z σ ≤ B_sep ∧
        |causalHeatKernelX z σ| ≤ B_sep * |z| ∧
        |causalHeatKernelXX z σ| ≤ B_sep * (1 + z ^ 2))
    (hs₁_lo : ∀ τ ∈ Set.Icc 0 T, σ₀ ≤ volterraCurve s₀ w₁ τ)
    (hs₂_lo : ∀ τ ∈ Set.Icc 0 T, σ₀ ≤ volterraCurve s₀ w₂ τ)
    (hpast : ∀ τ ∈ Set.Icc 0 t_s, w₁ τ = w₂ τ)
    (hD_nn : 0 ≤ D) (htail : ∀ τ ∈ Set.Icc t_s t, |w₁ τ - w₂ τ| ≤ D) :
    |volterraIntegralOp T s₀ u₀ q w₁ t - volterraIntegralOp T s₀ u₀ q w₂ t| ≤
      ((4 * G + 5 * M) / Real.sqrt Real.pi +
        4 * T * (B_sep * (1 + (2 * (s₀ + T * M) + 1) ^ 2)) * Mq +
        2 * ((T + 2) * (B_sep * (1 + (2 * (s₀ + T * M) + 1) ^ 2)) * M +
          B_sep * (2 * (s₀ + T * M) + 1))) *
        Real.sqrt (t - t_s) * D := by
  have ht_pos : 0 < t := ht_s.trans_lt hlt
  have hT_nn : 0 ≤ T := ht_pos.le.trans htT
  have hG_nn : 0 ≤ G := (abs_nonneg _).trans (hG 0 ⟨le_rfl, hs₀.le⟩)
  have hMq_nn : 0 ≤ Mq := (abs_nonneg _).trans (hMq 0 ⟨le_rfl, hT_nn⟩)
  have hM_nn : 0 ≤ M := (abs_nonneg _).trans (hw₁_bdd 0 ⟨le_rfl, hT_nn⟩)
  set δt : ℝ := t - t_s with hδt_def
  have hδt_pos : 0 < δt := sub_pos.mpr hlt
  have hδt_le_sqrt : δt ≤ Real.sqrt δt :=
    (Real.le_sqrt hδt_pos.le hδt_pos.le).mpr (by nlinarith)
  set s₁ : ℝ → ℝ := volterraCurve s₀ w₁
  set s₂ : ℝ → ℝ := volterraCurve s₀ w₂
  obtain ⟨_, hs₁_lip, hs₁_hi⟩ := volterraCurve_lip_and_bdd (s₀ := s₀) hw₁_cont hw₁_bdd
  obtain ⟨_, hs₂_lip, hs₂_hi⟩ := volterraCurve_lip_and_bdd (s₀ := s₀) hw₂_cont hw₂_bdd
  have hw₁_meas : AEStronglyMeasurable w₁ (volume.restrict (Set.Ioc 0 T)) :=
    (hw₁_cont.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hw₂_meas : AEStronglyMeasurable w₂ (volume.restrict (Set.Ioc 0 T)) :=
    (hw₂_cont.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  set W : ℝ := 2 * (s₀ + T * M) + 1
  have hW_pos : 0 < W := by positivity
  set L_off : ℝ := B_sep * (1 + W ^ 2)
  have hL_off_nn : 0 ≤ L_off := by positivity
  have hs_mem_W : ∀ τ ∈ Set.Icc 0 T, s₁ τ ∈ Set.Icc σ₀ W ∧ s₂ τ ∈ Set.Icc σ₀ W := by
    intro τ hτ
    have hmaxM : max M 0 = M := max_eq_left hM_nn
    have h1 := hs₁_hi τ hτ
    have h2 := hs₂_hi τ hτ
    rw [abs_of_pos hs₀, hmaxM, abs_of_pos (hσ₀.trans_le (hs₁_lo τ hτ))] at h1
    rw [abs_of_pos hs₀, hmaxM, abs_of_pos (hσ₀.trans_le (hs₂_lo τ hτ))] at h2
    have hW_eq : W = 2 * (s₀ + T * M) + 1 := by rfl
    exact ⟨⟨hs₁_lo τ hτ, by linarith [hW_eq]⟩, ⟨hs₂_lo τ hτ, by linarith [hW_eq]⟩⟩
  have hsum_mem_W : ∀ a ∈ Set.Icc 0 T, ∀ b ∈ Set.Icc 0 T,
      s₁ a + s₁ b ∈ Set.Icc σ₀ W ∧ s₂ a + s₂ b ∈ Set.Icc σ₀ W := by
    intro a ha b hb
    have hmaxM : max M 0 = M := max_eq_left hM_nn
    have h1a := (le_abs_self _).trans (hs₁_hi a ha)
    have h1b := (le_abs_self _).trans (hs₁_hi b hb)
    have h2a := (le_abs_self _).trans (hs₂_hi a ha)
    have h2b := (le_abs_self _).trans (hs₂_hi b hb)
    rw [abs_of_pos hs₀, hmaxM] at h1a h1b h2a h2b
    have hW_eq : W = 2 * (s₀ + T * M) + 1 := by rfl
    exact ⟨⟨by linarith [hs₁_lo a ha, hs₁_lo b hb, hσ₀], by linarith [hW_eq]⟩,
      ⟨by linarith [hs₂_lo a ha, hs₂_lo b hb, hσ₀], by linarith [hW_eq]⟩⟩
  have hs_past_eq : ∀ τ ∈ Set.Icc 0 t_s, s₁ τ = s₂ τ := by
    intro τ hτ
    dsimp only [s₁, s₂, volterraCurve]
    congr 1
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [Set.uIcc_of_le hτ.1] at hr
    exact hpast r ⟨hr.1, hr.2.trans hτ.2⟩
  have hs_diff_tail : ∀ a ∈ Set.Icc t_s t, ∀ b ∈ Set.Icc a t,
      |(s₁ b - s₁ a) - (s₂ b - s₂ a)| ≤ (b - a) * D := by
    intro a ha b hb
    have ha_T : a ∈ Set.Icc 0 T := ⟨ht_s.trans ha.1, ha.2.trans htT⟩
    have hb_T : b ∈ Set.Icc 0 T := ⟨ha_T.1.trans hb.1, hb.2.trans htT⟩
    have hi1_0a : IntervalIntegrable w₁ volume 0 a :=
      (hw₁_cont.mono (Set.Icc_subset_Icc_right ha_T.2)).intervalIntegrable_of_Icc ha_T.1
    have hi1_ab : IntervalIntegrable w₁ volume a b :=
      (hw₁_cont.mono (Set.Icc_subset_Icc ha_T.1 hb_T.2)).intervalIntegrable_of_Icc hb.1
    have hi2_0a : IntervalIntegrable w₂ volume 0 a :=
      (hw₂_cont.mono (Set.Icc_subset_Icc_right ha_T.2)).intervalIntegrable_of_Icc ha_T.1
    have hi2_ab : IntervalIntegrable w₂ volume a b :=
      (hw₂_cont.mono (Set.Icc_subset_Icc ha_T.1 hb_T.2)).intervalIntegrable_of_Icc hb.1
    have h1 := intervalIntegral.integral_add_adjacent_intervals hi1_0a hi1_ab
    have h2 := intervalIntegral.integral_add_adjacent_intervals hi2_0a hi2_ab
    have heq_int : (s₁ b - s₁ a) - (s₂ b - s₂ a) = -(∫ r in a..b, (w₁ r - w₂ r)) := by
      dsimp only [s₁, s₂, volterraCurve]
      rw [intervalIntegral.integral_sub hi1_ab hi2_ab]
      linarith
    rw [heq_int, abs_neg, ← Real.norm_eq_abs]
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b) (C := D)
      (f := fun r ↦ w₁ r - w₂ r) fun r hr ↦ by
        rw [Set.uIoc_of_le hb.1] at hr
        rw [Real.norm_eq_abs]
        exact htail r ⟨ha.1.trans hr.1.le, hr.2.trans hb.2⟩
    rw [abs_of_nonneg (sub_nonneg.mpr hb.1)] at hnorm
    linarith
  have hs_diff_u : ∀ u ∈ Set.Icc t_s t, |s₁ u - s₂ u| ≤ δt * D := by
    intro u hu
    have h := hs_diff_tail t_s ⟨le_rfl, hlt.le⟩ u hu
    rw [hs_past_eq t_s ⟨ht_s, le_rfl⟩] at h
    have hrew : (s₁ u - s₂ t_s) - (s₂ u - s₂ t_s) = s₁ u - s₂ u := by ring
    rw [hrew] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by linarith [hu.2, hδt_def]) hD_nn)
  have hs_diff_t : |s₁ t - s₂ t| ≤ δt * D := hs_diff_u t ⟨hlt.le, le_rfl⟩
  have ht_Icc : t ∈ Set.Icc 0 T := ⟨ht_pos.le, htT⟩
  have ht_s_le_T : t_s ≤ T := hlt.le.trans htT
  have hp1 : |2 * initPotentialX s₀ u₀ (s₁ t) t - 2 * initPotentialX s₀ u₀ (s₂ t) t| ≤
      (4 * G / Real.sqrt Real.pi) * Real.sqrt δt * D := by
    have h1 := abs_two_mul_initPotentialX_sub_le hs₀ hu₀ hbc hG (s₁ t) (s₂ t) ht_pos
    have hsq_le : δt / Real.sqrt t ≤ Real.sqrt δt := by
      rw [div_le_iff₀ (Real.sqrt_pos.mpr ht_pos)]
      calc
        δt = Real.sqrt δt * Real.sqrt δt := (Real.mul_self_sqrt hδt_pos.le).symm
        _ ≤ Real.sqrt δt * Real.sqrt t :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith [hδt_def])) (Real.sqrt_nonneg _)
    calc
      |2 * initPotentialX s₀ u₀ (s₁ t) t - 2 * initPotentialX s₀ u₀ (s₂ t) t| ≤
          (4 * G / Real.sqrt (Real.pi * t)) * (δt * D) :=
        h1.trans (mul_le_mul_of_nonneg_left hs_diff_t (by positivity))
      _ = (4 * G / Real.sqrt Real.pi) * (δt / Real.sqrt t) * D := by
        rw [Real.sqrt_mul Real.pi_pos.le]
        ring
      _ ≤ (4 * G / Real.sqrt Real.pi) * Real.sqrt δt * D :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq_le (by positivity)) hD_nn
  have hp2 : |4 * curvePotentialX T (fun _ ↦ 0) q (s₁ t) t -
      4 * curvePotentialX T (fun _ ↦ 0) q (s₂ t) t| ≤
      4 * T * L_off * Mq * Real.sqrt δt * D := by
    have hq_meas := aestronglyMeasurable_of_isPiecewiseContinuousOnIci hq hT_nn
    have hi1 := intervalIntegrable_curveKernelX_mul le_rfl ht_pos.le htT (L := 0)
      (γ := fun _ ↦ 0) (fun _ _ _ _ ↦ by simp) hq_meas hMq (s₁ t) ht_Icc
    have hi2 := intervalIntegrable_curveKernelX_mul le_rfl ht_pos.le htT (L := 0)
      (γ := fun _ ↦ 0) (fun _ _ _ _ ↦ by simp) hq_meas hMq (s₂ t) ht_Icc
    have hdiff_eq : curvePotentialX T (fun _ ↦ 0) q (s₁ t) t -
        curvePotentialX T (fun _ ↦ 0) q (s₂ t) t =
        ∫ τ in (0 : ℝ)..t,
          (causalHeatKernelX (s₁ t) (t - τ) - causalHeatKernelX (s₂ t) (t - τ)) * q τ := by
      rw [curvePotentialX_eq_integral_t (L := 0) (fun _ _ _ _ ↦ by simp) hq_meas hMq (s₁ t) ht_Icc,
        curvePotentialX_eq_integral_t (L := 0) (fun _ _ _ _ ↦ by simp) hq_meas hMq (s₂ t) ht_Icc,
        ← intervalIntegral.integral_sub hi1 hi2]
      refine intervalIntegral.integral_congr fun τ _ ↦ ?_
      simp [sub_mul]
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := t)
      (C := L_off * |s₁ t - s₂ t| * Mq)
      (f := fun τ ↦ (causalHeatKernelX (s₁ t) (t - τ) - causalHeatKernelX (s₂ t) (t - τ)) * q τ)
      fun τ hτ ↦ by
        rw [Set.uIoc_of_le ht_pos.le] at hτ
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul
          (abs_causalHeatKernelX_sub_of_ge hσ₀ hB_pos.le hB (hs_mem_W t ht_Icc).1
            (hs_mem_W t ht_Icc).2 (t - τ))
          (hMq τ ⟨hτ.1.le, hτ.2.trans htT⟩) (abs_nonneg _) (by positivity)
    rw [Real.norm_eq_abs, sub_zero, abs_of_pos ht_pos] at hnorm
    have h4 : |4 * curvePotentialX T (fun _ ↦ 0) q (s₁ t) t -
        4 * curvePotentialX T (fun _ ↦ 0) q (s₂ t) t| =
        4 * |curvePotentialX T (fun _ ↦ 0) q (s₁ t) t -
          curvePotentialX T (fun _ ↦ 0) q (s₂ t) t| := by
      rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    rw [h4, hdiff_eq]
    have hstep1 : L_off * |s₁ t - s₂ t| * Mq * t ≤ T * L_off * Mq * Real.sqrt δt * D := by
      have ha : |s₁ t - s₂ t| ≤ Real.sqrt δt * D :=
        hs_diff_t.trans (mul_le_mul_of_nonneg_right hδt_le_sqrt hD_nn)
      have hb : L_off * |s₁ t - s₂ t| * Mq * t ≤ L_off * (Real.sqrt δt * D) * Mq * T := by
        have h1 : L_off * |s₁ t - s₂ t| * Mq ≤ L_off * (Real.sqrt δt * D) * Mq :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha hL_off_nn) hMq_nn
        exact mul_le_mul h1 htT ht_pos.le (by positivity)
      linarith
    linarith
  have hs₁_neg_lip : ∀ a ∈ Set.Icc 0 T, ∀ b ∈ Set.Icc 0 T, |-s₁ a - -s₁ b| ≤ M * |a - b| := by
    intro a ha b hb
    rw [show -s₁ a - -s₁ b = -(s₁ a - s₁ b) by ring, abs_neg]
    exact hs₁_lip a ha b hb
  have hs₂_neg_lip : ∀ a ∈ Set.Icc 0 T, ∀ b ∈ Set.Icc 0 T, |-s₂ a - -s₂ b| ≤ M * |a - b| := by
    intro a ha b hb
    rw [show -s₂ a - -s₂ b = -(s₂ a - s₂ b) by ring, abs_neg]
    exact hs₂_lip a ha b hb
  have hp4 : |2 * curvePotentialX T (fun τ ↦ -s₁ τ) w₁ (s₁ t) t -
      2 * curvePotentialX T (fun τ ↦ -s₂ τ) w₂ (s₂ t) t| ≤
      2 * ((T + 2) * L_off * M + B_sep * W) * Real.sqrt δt * D := by
    have hi1_a := intervalIntegrable_curveKernelX_mul le_rfl ht_s ht_s_le_T hs₁_neg_lip hw₁_meas
      hw₁_bdd (s₁ t) ht_Icc
    have hi1_b := intervalIntegrable_curveKernelX_mul ht_s hlt.le htT hs₁_neg_lip hw₁_meas hw₁_bdd
      (s₁ t) ht_Icc
    have hi2_a := intervalIntegrable_curveKernelX_mul le_rfl ht_s ht_s_le_T hs₂_neg_lip hw₂_meas
      hw₂_bdd (s₂ t) ht_Icc
    have hi2_b := intervalIntegrable_curveKernelX_mul ht_s hlt.le htT hs₂_neg_lip hw₂_meas hw₂_bdd
      (s₂ t) ht_Icc
    rw [curvePotentialX_eq_integral_t hs₁_neg_lip hw₁_meas hw₁_bdd (s₁ t) ht_Icc,
      curvePotentialX_eq_integral_t hs₂_neg_lip hw₂_meas hw₂_bdd (s₂ t) ht_Icc,
      ← intervalIntegral.integral_add_adjacent_intervals hi1_a hi1_b,
      ← intervalIntegral.integral_add_adjacent_intervals hi2_a hi2_b,
      ← mul_sub]
    set I_past := (∫ τ in (0 : ℝ)..t_s, causalHeatKernelX (s₁ t - -s₁ τ) (t - τ) * w₁ τ) -
      ∫ τ in (0 : ℝ)..t_s, causalHeatKernelX (s₂ t - -s₂ τ) (t - τ) * w₂ τ
    set I_tail := (∫ τ in t_s..t, causalHeatKernelX (s₁ t - -s₁ τ) (t - τ) * w₁ τ) -
      ∫ τ in t_s..t, causalHeatKernelX (s₂ t - -s₂ τ) (t - τ) * w₂ τ
    have hpast_le : |I_past| ≤ T * L_off * M * Real.sqrt δt * D := by
      dsimp only [I_past]
      rw [← intervalIntegral.integral_sub hi1_a hi2_a, ← Real.norm_eq_abs]
      have hn := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := t_s)
        (C := L_off * |s₁ t - s₂ t| * M)
        (f := fun τ ↦ causalHeatKernelX (s₁ t - -s₁ τ) (t - τ) * w₁ τ -
          causalHeatKernelX (s₂ t - -s₂ τ) (t - τ) * w₂ τ) fun τ hτ ↦ by
          rw [Set.uIoc_of_le ht_s] at hτ
          have hτ_p : τ ∈ Set.Icc 0 t_s := ⟨hτ.1.le, hτ.2⟩
          have hτ_T : τ ∈ Set.Icc 0 T := ⟨hτ.1.le, hτ.2.trans ht_s_le_T⟩
          rw [hpast τ hτ_p, hs_past_eq τ hτ_p, sub_neg_eq_add, sub_neg_eq_add, ← sub_mul,
            Real.norm_eq_abs, abs_mul]
          have hmem1 : s₁ t + s₂ τ ∈ Set.Icc σ₀ W := by
            rw [← hs_past_eq τ hτ_p]
            exact (hsum_mem_W t ht_Icc τ hτ_T).1
          have hmem2 : s₂ t + s₂ τ ∈ Set.Icc σ₀ W := (hsum_mem_W t ht_Icc τ hτ_T).2
          have hmvt := abs_causalHeatKernelX_sub_of_ge hσ₀ hB_pos.le hB hmem1 hmem2 (t - τ)
          rw [show (s₁ t + s₂ τ) - (s₂ t + s₂ τ) = s₁ t - s₂ t by ring] at hmvt
          exact mul_le_mul hmvt (hw₂_bdd τ hτ_T) (abs_nonneg _) (by positivity)
      rw [sub_zero, abs_of_nonneg ht_s] at hn
      have ha : |s₁ t - s₂ t| ≤ Real.sqrt δt * D :=
        hs_diff_t.trans (mul_le_mul_of_nonneg_right hδt_le_sqrt hD_nn)
      have hb : L_off * |s₁ t - s₂ t| * M * t_s ≤ L_off * (Real.sqrt δt * D) * M * T :=
        mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha hL_off_nn) hM_nn)
          ht_s_le_T ht_s (by positivity)
      linarith
    have htail_le : |I_tail| ≤ (2 * L_off * M + B_sep * W) * Real.sqrt δt * D := by
      dsimp only [I_tail]
      rw [← intervalIntegral.integral_sub hi1_b hi2_b, ← Real.norm_eq_abs]
      have hn := intervalIntegral.norm_integral_le_of_norm_le_const (a := t_s) (b := t)
        (C := (2 * L_off * M + B_sep * W) * D)
        (f := fun τ ↦ causalHeatKernelX (s₁ t - -s₁ τ) (t - τ) * w₁ τ -
          causalHeatKernelX (s₂ t - -s₂ τ) (t - τ) * w₂ τ) fun τ hτ ↦ by
          rw [Set.uIoc_of_le hlt.le] at hτ
          have hτ_tail : τ ∈ Set.Icc t_s t := ⟨hτ.1.le, hτ.2⟩
          have hτ_T : τ ∈ Set.Icc 0 T := ⟨ht_s.trans hτ.1.le, hτ.2.trans htT⟩
          rw [sub_neg_eq_add, sub_neg_eq_add, Real.norm_eq_abs]
          have hsplit : causalHeatKernelX (s₁ t + s₁ τ) (t - τ) * w₁ τ -
              causalHeatKernelX (s₂ t + s₂ τ) (t - τ) * w₂ τ =
              (causalHeatKernelX (s₁ t + s₁ τ) (t - τ) -
                causalHeatKernelX (s₂ t + s₂ τ) (t - τ)) * w₁ τ +
              causalHeatKernelX (s₂ t + s₂ τ) (t - τ) * (w₁ τ - w₂ τ) := by ring
          rw [hsplit]
          have hmvt := abs_causalHeatKernelX_sub_of_ge hσ₀ hB_pos.le hB
            (hsum_mem_W t ht_Icc τ hτ_T).1 (hsum_mem_W t ht_Icc τ hτ_T).2 (t - τ)
          have hsum_diff : |(s₁ t + s₁ τ) - (s₂ t + s₂ τ)| ≤ 2 * D := by
            have ha1 := abs_add_le (s₁ t - s₂ t) (s₁ τ - s₂ τ)
            have heq1 : (s₁ t - s₂ t) + (s₁ τ - s₂ τ) = (s₁ t + s₁ τ) - (s₂ t + s₂ τ) := by ring
            rw [heq1] at ha1
            have hd_τ := hs_diff_u τ hτ_tail
            nlinarith [hs_diff_t, hδ1, hD_nn]
          have hterm1 : |(causalHeatKernelX (s₁ t + s₁ τ) (t - τ) -
              causalHeatKernelX (s₂ t + s₂ τ) (t - τ)) * w₁ τ| ≤ 2 * L_off * M * D := by
            rw [abs_mul]
            calc
              |causalHeatKernelX (s₁ t + s₁ τ) (t - τ) -
                  causalHeatKernelX (s₂ t + s₂ τ) (t - τ)| * |w₁ τ| ≤
                  (L_off * (2 * D)) * M :=
                mul_le_mul (hmvt.trans (mul_le_mul_of_nonneg_left hsum_diff hL_off_nn))
                  (hw₁_bdd τ hτ_T) (abs_nonneg _) (by positivity)
              _ = 2 * L_off * M * D := by ring
          have hz2 := (hsum_mem_W t ht_Icc τ hτ_T).2
          have hz2_pos : 0 < s₂ t + s₂ τ := hσ₀.trans_le hz2.1
          have hsep2 : σ₀ ≤ |s₂ t + s₂ τ| := by
            rw [abs_of_pos hz2_pos]
            exact hz2.1
          have hterm2 : |causalHeatKernelX (s₂ t + s₂ τ) (t - τ) * (w₁ τ - w₂ τ)| ≤
              B_sep * W * D := by
            rw [abs_mul]
            have hk := (hB hsep2 (t - τ)).2.1
            rw [abs_of_pos hz2_pos] at hk
            exact mul_le_mul (hk.trans (mul_le_mul_of_nonneg_left hz2.2 hB_pos.le))
              (htail τ hτ_tail) (abs_nonneg _) (by positivity)
          exact (abs_add_le _ _).trans (by linarith)
      rw [← hδt_def, abs_of_pos hδt_pos] at hn
      have hc : (2 * L_off * M + B_sep * W) * D * δt ≤
          (2 * L_off * M + B_sep * W) * Real.sqrt δt * D := by
        rw [show (2 * L_off * M + B_sep * W) * Real.sqrt δt * D =
            (2 * L_off * M + B_sep * W) * D * Real.sqrt δt by ring]
        exact mul_le_mul_of_nonneg_left hδt_le_sqrt (by positivity)
      exact hn.trans hc
    have hrew : (∫ τ in (0 : ℝ)..t_s, causalHeatKernelX (s₁ t - -s₁ τ) (t - τ) * w₁ τ) +
        (∫ τ in t_s..t, causalHeatKernelX (s₁ t - -s₁ τ) (t - τ) * w₁ τ) -
        ((∫ τ in (0 : ℝ)..t_s, causalHeatKernelX (s₂ t - -s₂ τ) (t - τ) * w₂ τ) +
          ∫ τ in t_s..t, causalHeatKernelX (s₂ t - -s₂ τ) (t - τ) * w₂ τ) =
        I_past + I_tail := by
      dsimp only [I_past, I_tail]
      ring
    rw [hrew, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)]
    have htri := abs_add_le I_past I_tail
    linarith
  have hp3 : |2 * curvePotentialX T s₁ w₁ (s₁ t) t - 2 * curvePotentialX T s₂ w₂ (s₂ t) t| ≤
      (5 * M / Real.sqrt Real.pi) * Real.sqrt δt * D := by
    have hi1_a := intervalIntegrable_curveKernelX_mul le_rfl ht_s ht_s_le_T hs₁_lip hw₁_meas
      hw₁_bdd (s₁ t) ht_Icc
    have hi1_b := intervalIntegrable_curveKernelX_mul ht_s hlt.le htT hs₁_lip hw₁_meas hw₁_bdd
      (s₁ t) ht_Icc
    have hi2_a := intervalIntegrable_curveKernelX_mul le_rfl ht_s ht_s_le_T hs₂_lip hw₂_meas
      hw₂_bdd (s₂ t) ht_Icc
    have hi2_b := intervalIntegrable_curveKernelX_mul ht_s hlt.le htT hs₂_lip hw₂_meas hw₂_bdd
      (s₂ t) ht_Icc
    rw [curvePotentialX_eq_integral_t hs₁_lip hw₁_meas hw₁_bdd (s₁ t) ht_Icc,
      curvePotentialX_eq_integral_t hs₂_lip hw₂_meas hw₂_bdd (s₂ t) ht_Icc,
      ← intervalIntegral.integral_add_adjacent_intervals hi1_a hi1_b,
      ← intervalIntegral.integral_add_adjacent_intervals hi2_a hi2_b,
      ← mul_sub]
    set J_past := (∫ τ in (0 : ℝ)..t_s, causalHeatKernelX (s₁ t - s₁ τ) (t - τ) * w₁ τ) -
      ∫ τ in (0 : ℝ)..t_s, causalHeatKernelX (s₂ t - s₂ τ) (t - τ) * w₂ τ
    set J_tail := (∫ τ in t_s..t, causalHeatKernelX (s₁ t - s₁ τ) (t - τ) * w₁ τ) -
      ∫ τ in t_s..t, causalHeatKernelX (s₂ t - s₂ τ) (t - τ) * w₂ τ
    have hJ_past : |J_past| ≤ (M / Real.sqrt Real.pi) * Real.sqrt δt * D := by
      dsimp only [J_past]
      rw [← intervalIntegral.integral_sub hi1_a hi2_a, ← Real.norm_eq_abs]
      have hf_cont : ContinuousOn (fun τ : ℝ ↦ ((t - τ) * Real.sqrt (t - τ))⁻¹)
          (Set.Icc 0 t_s) := by
        refine ContinuousOn.inv₀ ((continuousOn_const.sub continuousOn_id).mul
          (Real.continuous_sqrt.comp_continuousOn (continuousOn_const.sub continuousOn_id))) ?_
        intro τ hτ
        have hpos : 0 < t - τ := sub_pos.mpr (hτ.2.trans_lt hlt)
        exact mul_ne_zero hpos.ne' (Real.sqrt_pos.mpr hpos).ne'
      have hdom := ((hf_cont.intervalIntegrable_of_Icc (μ := volume) ht_s).const_mul
        ((δt * D * M) / (2 * Real.sqrt Real.pi)))
      have hn := intervalIntegral.norm_integral_le_of_norm_le
        (f := fun τ ↦ causalHeatKernelX (s₁ t - s₁ τ) (t - τ) * w₁ τ -
          causalHeatKernelX (s₂ t - s₂ τ) (t - τ) * w₂ τ) ht_s
        (ae_of_all _ fun τ hτ ↦ by
          have hτ_p : τ ∈ Set.Icc 0 t_s := ⟨hτ.1.le, hτ.2⟩
          have hτ_T : τ ∈ Set.Icc 0 T := ⟨hτ.1.le, hτ.2.trans ht_s_le_T⟩
          have hpos : 0 < t - τ := sub_pos.mpr (hτ.2.trans_lt hlt)
          rw [hpast τ hτ_p, hs_past_eq τ hτ_p, ← sub_mul, Real.norm_eq_abs, abs_mul]
          have hmvt := abs_causalHeatKernelX_sub_le (s₁ t - s₂ τ) (s₂ t - s₂ τ) hpos
          rw [show (s₁ t - s₂ τ) - (s₂ t - s₂ τ) = s₁ t - s₂ t by ring] at hmvt
          calc
            |causalHeatKernelX (s₁ t - s₂ τ) (t - τ) -
                causalHeatKernelX (s₂ t - s₂ τ) (t - τ)| * |w₂ τ| ≤
                ((δt * D) / (2 * Real.sqrt Real.pi * (t - τ) * Real.sqrt (t - τ))) * M :=
              mul_le_mul (hmvt.trans (div_le_div_of_nonneg_right hs_diff_t (by positivity)))
                (hw₂_bdd τ hτ_T) (abs_nonneg _) (by positivity)
            _ = ((δt * D * M) / (2 * Real.sqrt Real.pi)) *
                ((t - τ) * Real.sqrt (t - τ))⁻¹ := by
              field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne', hpos.ne',
                (Real.sqrt_pos.mpr hpos).ne'])
        hdom
      have hint_le := integral_inv_mul_sqrt_sub_le ht_s hlt
      rw [← hδt_def] at hint_le
      calc
        ‖∫ τ in (0 : ℝ)..t_s, (causalHeatKernelX (s₁ t - s₁ τ) (t - τ) * w₁ τ -
            causalHeatKernelX (s₂ t - s₂ τ) (t - τ) * w₂ τ)‖ ≤
            ∫ τ in (0 : ℝ)..t_s,
              ((δt * D * M) / (2 * Real.sqrt Real.pi)) * ((t - τ) * Real.sqrt (t - τ))⁻¹ := hn
        _ = ((δt * D * M) / (2 * Real.sqrt Real.pi)) *
              ∫ τ in (0 : ℝ)..t_s, ((t - τ) * Real.sqrt (t - τ))⁻¹ :=
          intervalIntegral.integral_const_mul _ _
        _ ≤ ((δt * D * M) / (2 * Real.sqrt Real.pi)) * (2 / Real.sqrt δt) :=
          mul_le_mul_of_nonneg_left hint_le (by positivity)
        _ = (M / Real.sqrt Real.pi) * Real.sqrt δt * D := by
          have hdiv : δt / Real.sqrt δt = Real.sqrt δt := by
            rw [div_eq_iff (Real.sqrt_pos.mpr hδt_pos).ne', Real.mul_self_sqrt hδt_pos.le]
          calc
            ((δt * D * M) / (2 * Real.sqrt Real.pi)) * (2 / Real.sqrt δt) =
                (M / Real.sqrt Real.pi) * (δt / Real.sqrt δt) * D * (2 / 2) := by ring
            _ = (M / Real.sqrt Real.pi) * Real.sqrt δt * D := by
              rw [hdiv]
              ring
    have hJ_tail : |J_tail| ≤ (3 * M / (2 * Real.sqrt Real.pi)) * Real.sqrt δt * D := by
      dsimp only [J_tail]
      rw [← intervalIntegral.integral_sub hi1_b hi2_b, ← Real.norm_eq_abs]
      have hdom := (intervalIntegrable_inv_sqrt_sub hlt.le).const_mul
        ((3 * M * D) / (4 * Real.sqrt Real.pi))
      have hae_ne : ∀ᵐ τ : ℝ ∂volume, τ ≠ t := compl_mem_ae_iff.mpr (measure_singleton t)
      have hn := intervalIntegral.norm_integral_le_of_norm_le
        (f := fun τ ↦ causalHeatKernelX (s₁ t - s₁ τ) (t - τ) * w₁ τ -
          causalHeatKernelX (s₂ t - s₂ τ) (t - τ) * w₂ τ) hlt.le
        (hae_ne.mono fun τ hne hτ ↦ by
          have hpos : 0 < t - τ := sub_pos.mpr (lt_of_le_of_ne hτ.2 hne)
          have hτ_tail : τ ∈ Set.Icc t_s t := ⟨hτ.1.le, hτ.2⟩
          have hτ_T : τ ∈ Set.Icc 0 T := ⟨ht_s.trans hτ.1.le, hτ.2.trans htT⟩
          rw [Real.norm_eq_abs]
          have hsplit : causalHeatKernelX (s₁ t - s₁ τ) (t - τ) * w₁ τ -
              causalHeatKernelX (s₂ t - s₂ τ) (t - τ) * w₂ τ =
              (causalHeatKernelX (s₁ t - s₁ τ) (t - τ) -
                causalHeatKernelX (s₂ t - s₂ τ) (t - τ)) * w₁ τ +
              causalHeatKernelX (s₂ t - s₂ τ) (t - τ) * (w₁ τ - w₂ τ) := by ring
          rw [hsplit]
          have hmvt := abs_causalHeatKernelX_sub_le (s₁ t - s₁ τ) (s₂ t - s₂ τ) hpos
          have hch_diff := hs_diff_tail τ hτ_tail t ⟨hτ.2, le_rfl⟩
          have ht1 : |(causalHeatKernelX (s₁ t - s₁ τ) (t - τ) -
              causalHeatKernelX (s₂ t - s₂ τ) (t - τ)) * w₁ τ| ≤
              ((M * D) / (2 * Real.sqrt Real.pi)) * (Real.sqrt (t - τ))⁻¹ := by
            rw [abs_mul]
            have hk_le : |causalHeatKernelX (s₁ t - s₁ τ) (t - τ) -
                causalHeatKernelX (s₂ t - s₂ τ) (t - τ)| ≤
                D / (2 * Real.sqrt Real.pi * Real.sqrt (t - τ)) := by
              calc
                |causalHeatKernelX (s₁ t - s₁ τ) (t - τ) -
                    causalHeatKernelX (s₂ t - s₂ τ) (t - τ)| ≤
                    ((t - τ) * D) / (2 * Real.sqrt Real.pi * (t - τ) * Real.sqrt (t - τ)) :=
                  hmvt.trans (div_le_div_of_nonneg_right hch_diff (by positivity))
                _ = D / (2 * Real.sqrt Real.pi * Real.sqrt (t - τ)) := by
                  field_simp [hpos.ne', (Real.sqrt_pos.mpr Real.pi_pos).ne',
                    (Real.sqrt_pos.mpr hpos).ne']
            calc
              |causalHeatKernelX (s₁ t - s₁ τ) (t - τ) -
                  causalHeatKernelX (s₂ t - s₂ τ) (t - τ)| * |w₁ τ| ≤
                  (D / (2 * Real.sqrt Real.pi * Real.sqrt (t - τ))) * M :=
                mul_le_mul hk_le (hw₁_bdd τ hτ_T) (abs_nonneg _) (by positivity)
              _ = ((M * D) / (2 * Real.sqrt Real.pi)) * (Real.sqrt (t - τ))⁻¹ := by ring
          have hs₂_ch : |s₂ t - s₂ τ| ≤ M * (t - τ) := by
            have h := hs₂_lip t ht_Icc τ hτ_T
            rwa [abs_of_pos hpos] at h
          have ht2 : |causalHeatKernelX (s₂ t - s₂ τ) (t - τ) * (w₁ τ - w₂ τ)| ≤
              ((M * D) / (4 * Real.sqrt Real.pi)) * (Real.sqrt (t - τ))⁻¹ := by
            rw [abs_mul]
            calc
              |causalHeatKernelX (s₂ t - s₂ τ) (t - τ)| * |w₁ τ - w₂ τ| ≤
                  (M / (4 * Real.sqrt Real.pi * Real.sqrt (t - τ))) * D :=
                mul_le_mul (abs_causalHeatKernelX_le_of_abs_le hpos hs₂_ch)
                  (htail τ hτ_tail) (abs_nonneg _) (by positivity)
              _ = ((M * D) / (4 * Real.sqrt Real.pi)) * (Real.sqrt (t - τ))⁻¹ := by ring
          exact (abs_add_le _ _).trans (by
            have hcomb : ((M * D) / (2 * Real.sqrt Real.pi)) * (Real.sqrt (t - τ))⁻¹ +
                ((M * D) / (4 * Real.sqrt Real.pi)) * (Real.sqrt (t - τ))⁻¹ =
                ((3 * M * D) / (4 * Real.sqrt Real.pi)) * (Real.sqrt (t - τ))⁻¹ := by ring
            linarith))
        hdom
      calc
        ‖∫ τ in t_s..t, (causalHeatKernelX (s₁ t - s₁ τ) (t - τ) * w₁ τ -
            causalHeatKernelX (s₂ t - s₂ τ) (t - τ) * w₂ τ)‖ ≤
            ∫ τ in t_s..t, ((3 * M * D) / (4 * Real.sqrt Real.pi)) *
              (Real.sqrt (t - τ))⁻¹ := hn
        _ = (3 * M / (2 * Real.sqrt Real.pi)) * Real.sqrt δt * D := by
          rw [intervalIntegral.integral_const_mul, integral_inv_sqrt_sub hlt.le, ← hδt_def]
          field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne']
          ring
    have hrew : (∫ τ in (0 : ℝ)..t_s, causalHeatKernelX (s₁ t - s₁ τ) (t - τ) * w₁ τ) +
        (∫ τ in t_s..t, causalHeatKernelX (s₁ t - s₁ τ) (t - τ) * w₁ τ) -
        ((∫ τ in (0 : ℝ)..t_s, causalHeatKernelX (s₂ t - s₂ τ) (t - τ) * w₂ τ) +
          ∫ τ in t_s..t, causalHeatKernelX (s₂ t - s₂ τ) (t - τ) * w₂ τ) =
        J_past + J_tail := by
      dsimp only [J_past, J_tail]
      ring
    rw [hrew, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)]
    have htri := abs_add_le J_past J_tail
    have hsum : 2 * ((M / Real.sqrt Real.pi) * Real.sqrt δt * D +
        (3 * M / (2 * Real.sqrt Real.pi)) * Real.sqrt δt * D) =
        (5 * M / Real.sqrt Real.pi) * Real.sqrt δt * D := by ring
    linarith
  simp only [volterraIntegralOp_def, not_le.mpr ht_pos, ↓reduceIte, stefanLayerTempX_def]
  set A₁ := 2 * initPotentialX s₀ u₀ (s₁ t) t - 2 * initPotentialX s₀ u₀ (s₂ t) t
  set A₂ := 4 * curvePotentialX T (fun _ ↦ 0) q (s₁ t) t -
    4 * curvePotentialX T (fun _ ↦ 0) q (s₂ t) t
  set A₃ := 2 * curvePotentialX T s₁ w₁ (s₁ t) t - 2 * curvePotentialX T s₂ w₂ (s₂ t) t
  set A₄ := 2 * curvePotentialX T (fun τ ↦ -s₁ τ) w₁ (s₁ t) t -
    2 * curvePotentialX T (fun τ ↦ -s₂ τ) w₂ (s₂ t) t
  have htot_eq : 2 * (initPotentialX s₀ u₀ (s₁ t) t +
        2 * curvePotentialX T (fun _ ↦ 0) q (s₁ t) t +
        curvePotentialX T s₁ w₁ (s₁ t) t +
        curvePotentialX T (fun τ ↦ -s₁ τ) w₁ (s₁ t) t) -
      2 * (initPotentialX s₀ u₀ (s₂ t) t +
        2 * curvePotentialX T (fun _ ↦ 0) q (s₂ t) t +
        curvePotentialX T s₂ w₂ (s₂ t) t +
        curvePotentialX T (fun τ ↦ -s₂ τ) w₂ (s₂ t) t) =
      A₁ + A₂ + A₃ + A₄ := by
    dsimp only [A₁, A₂, A₃, A₄, s₁, s₂]
    ring
  rw [htot_eq]
  have ht1 := abs_add_le (A₁ + A₂ + A₃) A₄
  have ht2 := abs_add_le (A₁ + A₂) A₃
  have ht3 := abs_add_le A₁ A₂
  have hrhs : (4 * G / Real.sqrt Real.pi) * Real.sqrt δt * D +
      4 * T * L_off * Mq * Real.sqrt δt * D +
      (5 * M / Real.sqrt Real.pi) * Real.sqrt δt * D +
      2 * ((T + 2) * L_off * M + B_sep * W) * Real.sqrt δt * D =
      ((4 * G + 5 * M) / Real.sqrt Real.pi +
        4 * T * L_off * Mq +
        2 * ((T + 2) * L_off * M + B_sep * W)) * Real.sqrt δt * D := by ring
  linarith

/-- **Horizon Volterra uniqueness**: any two solutions `(v₁, s₁)` and `(v₂, s₂)` of
`IsHorizonVolterraPair T s₀ u₀ q` (`0 ≤ T`) agree identically on `[0, T]`. -/
theorem volterraPair_unique {T s₀ : ℝ} {u₀ q v₁ s₁ v₂ s₂ : ℝ → ℝ}
    (hT : 0 ≤ T) (hs₀ : 0 < s₀) (hu₀ : ContDiffOn ℝ 1 u₀ (Set.Icc 0 s₀)) (hbc : u₀ s₀ = 0)
    (hq : PDE.IsPiecewiseContinuousOnIci q)
    (hp₁ : IsHorizonVolterraPair T s₀ u₀ q v₁ s₁)
    (hp₂ : IsHorizonVolterraPair T s₀ u₀ q v₂ s₂) :
    Set.EqOn v₁ v₂ (Set.Icc 0 T) ∧ Set.EqOn s₁ s₂ (Set.Icc 0 T) := by
  have hs₁_eq_vc : Set.EqOn s₁ (volterraCurve s₀ v₁) (Set.Icc 0 T) :=
    fun t ht ↦ (hp₁.2.2.1 t ht).1
  have hs₂_eq_vc : Set.EqOn s₂ (volterraCurve s₀ v₂) (Set.Icc 0 T) :=
    fun t ht ↦ (hp₂.2.2.1 t ht).1
  have hv_eq : Set.EqOn v₁ v₂ (Set.Icc 0 T) := by
    obtain ⟨G_y, _, hmax_G⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr hs₀.le⟩
      (continuous_abs.comp_continuousOn (hu₀.continuousOn_derivWithin (uniqueDiffOn_Icc hs₀)
        le_rfl))
    set G : ℝ := |derivWithin u₀ (Set.Icc 0 s₀) G_y|
    have hG : ∀ y ∈ Set.Icc 0 s₀, |derivWithin u₀ (Set.Icc 0 s₀) y| ≤ G :=
      fun y hy ↦ isMaxOn_iff.mp hmax_G y hy
    obtain ⟨Mq, _, hMq⟩ := hq.exists_abs_le_on_Icc hT
    obtain ⟨Mv₁, _, hMv₁, _⟩ := hp₁.exists_lipschitz_bounds hT
    obtain ⟨Mv₂, _, hMv₂, _⟩ := hp₂.exists_lipschitz_bounds hT
    set M : ℝ := max Mv₁ Mv₂
    have hw₁_bdd : ∀ τ ∈ Set.Icc 0 T, |v₁ τ| ≤ M :=
      fun τ hτ ↦ (hMv₁ τ hτ).trans (le_max_left _ _)
    have hw₂_bdd : ∀ τ ∈ Set.Icc 0 T, |v₂ τ| ≤ M :=
      fun τ hτ ↦ (hMv₂ τ hτ).trans (le_max_right _ _)
    obtain ⟨τ1, hτ1_mem, hmin_s1⟩ := isCompact_Icc.exists_isMinOn ⟨0, left_mem_Icc.mpr hT⟩
      (hp₁.continuousOn_s hT)
    obtain ⟨τ2, hτ2_mem, hmin_s2⟩ := isCompact_Icc.exists_isMinOn ⟨0, left_mem_Icc.mpr hT⟩
      (hp₂.continuousOn_s hT)
    set σ₀ : ℝ := min (s₁ τ1) (s₂ τ2)
    have hσ₀ : 0 < σ₀ := lt_min (hp₁.2.2.1 τ1 hτ1_mem).2 (hp₂.2.2.1 τ2 hτ2_mem).2
    have hs₁_lo : ∀ τ ∈ Set.Icc 0 T, σ₀ ≤ volterraCurve s₀ v₁ τ := fun τ hτ ↦ by
      rw [← hs₁_eq_vc hτ]
      exact (min_le_left _ _).trans (isMinOn_iff.mp hmin_s1 τ hτ)
    have hs₂_lo : ∀ τ ∈ Set.Icc 0 T, σ₀ ≤ volterraCurve s₀ v₂ τ := fun τ hτ ↦ by
      rw [← hs₂_eq_vc hτ]
      exact (min_le_right _ _).trans (isMinOn_iff.mp hmin_s2 τ hτ)
    obtain ⟨B_sep, hB_pos, hB⟩ := exists_causalHeatKernel_offDiag_bounds hσ₀
    let C_lip : ℝ := (4 * G + 5 * M) / Real.sqrt Real.pi +
      4 * T * (B_sep * (1 + (2 * (s₀ + T * M) + 1) ^ 2)) * Mq +
      2 * ((T + 2) * (B_sep * (1 + (2 * (s₀ + T * M) + 1) ^ 2)) * M +
        B_sep * (2 * (s₀ + T * M) + 1)) + 1
    have hC_pos : 0 < C_lip := by
      have : 0 ≤ G := (abs_nonneg _).trans (hG 0 ⟨le_rfl, hs₀.le⟩)
      have : 0 ≤ Mq := (abs_nonneg _).trans (hMq 0 ⟨le_rfl, hT⟩)
      have : 0 ≤ M := (abs_nonneg _).trans (hw₁_bdd 0 ⟨le_rfl, hT⟩)
      dsimp only [C_lip]
      positivity
    set η : ℝ := min 1 ((1 / (2 * C_lip)) ^ 2)
    have hη_pos : 0 < η := lt_min one_pos (by positivity)
    let S_agree : Set ℝ := {u ∈ Set.Icc 0 T | Set.EqOn v₁ v₂ (Set.Icc 0 u)}
    have h0_mem : (0 : ℝ) ∈ S_agree := ⟨⟨le_rfl, hT⟩, fun τ hτ ↦ by
      have hτ0 : τ = 0 := le_antisymm hτ.2 hτ.1
      rw [hτ0, hp₁.2.1, hp₂.2.1]⟩
    have hbdd_S : BddAbove S_agree := ⟨T, fun u hu ↦ hu.1.2⟩
    set t_s : ℝ := sSup S_agree
    have ht_s_nn : 0 ≤ t_s := le_csSup hbdd_S h0_mem
    have ht_s_le_T : t_s ≤ T := csSup_le ⟨0, h0_mem⟩ fun u hu ↦ hu.1.2
    have hpast : Set.EqOn v₁ v₂ (Set.Icc 0 t_s) := by
      intro τ hτ
      rcases eq_or_lt_of_le hτ.2 with rfl | hτ_lt
      · by_cases h0 : t_s = 0
        · rw [h0] at hτ ⊢
          exact h0_mem.2 ⟨le_rfl, le_rfl⟩
        · have ht_s_pos : 0 < t_s := lt_of_le_of_ne ht_s_nn (Ne.symm h0)
          have hdiff_cont : ContinuousOn (fun r ↦ v₁ r - v₂ r) (Set.Icc 0 T) := hp₁.1.sub hp₂.1
          by_contra hne
          have hpos_d : 0 < |v₁ t_s - v₂ t_s| := abs_pos.mpr (sub_ne_zero.mpr hne)
          obtain ⟨δ_c, hδ_c, hc_osc⟩ := Metric.continuousWithinAt_iff.mp
            (hdiff_cont t_s ⟨ht_s_nn, ht_s_le_T⟩) (|v₁ t_s - v₂ t_s| / 2) (half_pos hpos_d)
          set u₀_lt : ℝ := max 0 (t_s - δ_c / 2)
          have hu₀_lt_t : u₀_lt < t_s := max_lt ht_s_pos (by linarith [half_pos hδ_c])
          obtain ⟨u, hu_S, hu_gt⟩ := exists_lt_of_lt_csSup ⟨0, h0_mem⟩ hu₀_lt_t
          have hu_dist : dist u t_s < δ_c := by
            rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (le_csSup hbdd_S hu_S))]
            have : t_s - δ_c / 2 < u := (le_max_right _ _).trans_lt hu_gt
            linarith [half_pos hδ_c]
          have hosc := hc_osc hu_S.1 hu_dist
          rw [Real.dist_eq, hu_S.2 ⟨hu_S.1.1, le_rfl⟩, sub_self, zero_sub, abs_neg] at hosc
          linarith
      · obtain ⟨u, hu_S, hτ_lt_u⟩ := exists_lt_of_lt_csSup ⟨0, h0_mem⟩ hτ_lt
        exact hu_S.2 ⟨hτ.1, hτ_lt_u.le⟩
    suffices h_eq_T : t_s = T by
      rwa [h_eq_T] at hpast
    by_contra hne_T
    have ht_s_lt_T : t_s < T := lt_of_le_of_ne ht_s_le_T hne_T
    set t₁ : ℝ := min T (t_s + η)
    have ht_s_lt_t₁ : t_s < t₁ := lt_min ht_s_lt_T (by linarith)
    have ht₁_le_T : t₁ ≤ T := min_le_left _ _
    obtain ⟨tm, htm_mem, hmax_d⟩ := isCompact_Icc.exists_isMaxOn
      ⟨t_s, left_mem_Icc.mpr ht_s_lt_t₁.le⟩
      (continuous_abs.comp_continuousOn ((hp₁.1.sub hp₂.1).mono
        (Set.Icc_subset_Icc ht_s_nn ht₁_le_T)))
    set D : ℝ := |v₁ tm - v₂ tm|
    have hD_nn : 0 ≤ D := abs_nonneg _
    have hD_le_half : D ≤ (1 / 2) * D := by
      rcases eq_or_lt_of_le htm_mem.1 with htm_eq | htm_gt
      · have hD0 : D = 0 := by
          dsimp only [D]
          rw [← htm_eq, hpast ⟨ht_s_nn, le_rfl⟩, sub_self, abs_zero]
        linarith
      · have hδ1 : tm - t_s ≤ 1 := by
          have : t₁ ≤ t_s + η := min_le_right _ _
          have : η ≤ 1 := min_le_left _ _
          linarith [htm_mem.2]
        have hstep := abs_volterraIntegralOp_sub_le ht_s_nn htm_gt (htm_mem.2.trans ht₁_le_T) hδ1
          hs₀ hu₀ hbc hG hq hMq hp₁.1 hp₂.1 hw₁_bdd hw₂_bdd hσ₀ hB_pos hB hs₁_lo hs₂_lo hpast
          hD_nn (fun τ hτ ↦ isMaxOn_iff.mp hmax_d τ ⟨hτ.1, hτ.2.trans htm_mem.2⟩)
        have htm_pos : 0 < tm := ht_s_nn.trans_lt htm_gt
        have htm_Ioc : tm ∈ Set.Ioc 0 T := ⟨htm_pos, htm_mem.2.trans ht₁_le_T⟩
        obtain ⟨_, hvc₁_lip, _⟩ := volterraCurve_lip_and_bdd (s₀ := s₀) hp₁.1 hw₁_bdd
        obtain ⟨_, hvc₂_lip, _⟩ := volterraCurve_lip_and_bdd (s₀ := s₀) hp₂.1 hw₂_bdd
        have hop1 : volterraIntegralOp T s₀ u₀ q v₁ tm = v₁ tm := by
          simp only [volterraIntegralOp_def, not_le.mpr htm_pos, ↓reduceIte]
          rw [hp₁.2.2.2 tm htm_Ioc, ← hs₁_eq_vc ⟨htm_pos.le, htm_Ioc.2⟩]
          congr 1
          exact stefanLayerTempX_congr_horizon hT le_rfl hq hvc₁_lip (by
              intro a ha b hb
              rw [hs₁_eq_vc ha, hs₁_eq_vc hb]
              exact hvc₁_lip a ha b hb)
            hp₁.1 hp₁.1 (fun τ hτ ↦ (hs₁_eq_vc hτ).symm) (fun _ _ ↦ rfl) (s₁ tm)
            ⟨htm_pos.le, htm_Ioc.2⟩
        have hop2 : volterraIntegralOp T s₀ u₀ q v₂ tm = v₂ tm := by
          simp only [volterraIntegralOp_def, not_le.mpr htm_pos, ↓reduceIte]
          rw [hp₂.2.2.2 tm htm_Ioc, ← hs₂_eq_vc ⟨htm_pos.le, htm_Ioc.2⟩]
          congr 1
          exact stefanLayerTempX_congr_horizon hT le_rfl hq hvc₂_lip (by
              intro a ha b hb
              rw [hs₂_eq_vc ha, hs₂_eq_vc hb]
              exact hvc₂_lip a ha b hb)
            hp₂.1 hp₂.1 (fun τ hτ ↦ (hs₂_eq_vc hτ).symm) (fun _ _ ↦ rfl) (s₂ tm)
            ⟨htm_pos.le, htm_Ioc.2⟩
        rw [hop1, hop2] at hstep
        have hsq_η : C_lip * Real.sqrt (tm - t_s) ≤ 1 / 2 := by
          have h1 : tm - t_s ≤ (1 / (2 * C_lip)) ^ 2 := by
            have : t₁ ≤ t_s + η := min_le_right _ _
            have : η ≤ (1 / (2 * C_lip)) ^ 2 := min_le_right _ _
            linarith [htm_mem.2]
          have h2 : Real.sqrt (tm - t_s) ≤ 1 / (2 * C_lip) :=
            (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq (by positivity))
          calc
            C_lip * Real.sqrt (tm - t_s) ≤ C_lip * (1 / (2 * C_lip)) :=
              mul_le_mul_of_nonneg_left h2 hC_pos.le
            _ = 1 / 2 := by field_simp [hC_pos.ne']
        calc
          D ≤ C_lip * Real.sqrt (tm - t_s) * D := by
            refine hstep.trans (mul_le_mul_of_nonneg_right ?_ hD_nn)
            refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
            dsimp only [C_lip]
            linarith
          _ ≤ (1 / 2) * D := mul_le_mul_of_nonneg_right hsq_η hD_nn
    have hD_zero : D = 0 := by linarith
    have ht₁_S : t₁ ∈ S_agree := by
      refine ⟨⟨ht_s_nn.trans ht_s_lt_t₁.le, ht₁_le_T⟩, fun τ hτ ↦ ?_⟩
      rcases le_or_gt τ t_s with hle | hgt
      · exact hpast ⟨hτ.1, hle⟩
      · have hle_D : |v₁ τ - v₂ τ| ≤ D := isMaxOn_iff.mp hmax_d τ ⟨hgt.le, hτ.2⟩
        rw [hD_zero] at hle_D
        exact sub_eq_zero.mp (abs_nonpos_iff.mp hle_D)
    linarith [le_csSup hbdd_S ht₁_S]
  refine ⟨hv_eq, fun t ht ↦ ?_⟩
  rw [hs₁_eq_vc ht, hs₂_eq_vc ht, volterraCurve_def, volterraCurve_def]
  congr 1
  refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
  rw [Set.uIcc_of_le ht.1] at hτ
  exact hv_eq ⟨hτ.1, hτ.2.trans ht.2⟩

end PaperLib.PDE
