module

public import PaperLib.Analysis.CoronaCauchyBeltrami.BlaschkeApprox
public import PaperLib.Analysis.CoronaCauchyBeltrami.HardyBoundary

import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Integrals.PosLog
import Mathlib.Basic.Complex.BigOperators
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import TauCeti.Analysis.Complex.HolomorphicFunctions.Montel.Basic

/-!
# Frostman Circle-Average Approximation and Outer Reduction for Treil's Theorem

This module completes the reduction of `Complex.TreilStableRankTheorem` to the core finite
Blaschke interpolation problem:

1. **Elementary circle-average Frostman theorem and finite Blaschke approximation of inner
   functions** (`Complex.exists_frostmanShift_log_tendsto_zero`,
   `Complex.exists_finiteBlaschke_ge_tendsto_pointwise`): Fubini on `UnitAddCircle` using
   `circleAverage_log_norm_sub_const_eq_log_radius_add_posLog`, followed by finite zero
   extraction and Montel compactness.
2. **Outer-function reduction from general corona pairs to simple finite Blaschke pairs**
   (`Complex.treilStableRankTheorem_of_finiteBlaschke`): using
   `Complex.exists_outer_exp_radialBoundaryValue_eq`, `Complex.exists_inner_outer_mul_eq`, and
   `Complex.exists_simpleFiniteBlaschke_approx`.
-/

@[expose] public section

open Set Metric Filter MeasureTheory Topology
open scoped ComplexConjugate ENNReal NNReal

namespace Complex

open PaperLib.Complex

/-! ### 4. Elementary circle-average Frostman theorem and finite Blaschke approximation -/

section FrostmanApprox

private lemma volume_singleton_unitAddCircle (x : UnitAddCircle) :
    volume ({x} : Set UnitAddCircle) = 0 := by
  have hmp :
      Measure.map ((↑) : ℝ → UnitAddCircle) (volume.restrict (Ioc (0 : ℝ) 1)) = volume := by
    simpa [zero_add] using (UnitAddCircle.measurePreserving_mk 0).map_eq
  rw [← hmp, Measure.map_apply AddCircle.measurable_mk' (measurableSet_singleton x),
    Measure.restrict_apply (AddCircle.measurable_mk' (measurableSet_singleton x))]
  have hsub : (((↑) : ℝ → UnitAddCircle) ⁻¹' {x} ∩ Ioc (0 : ℝ) 1).Subsingleton := by
    rintro a ⟨ha, ha_ioc⟩ b ⟨hb, hb_ioc⟩
    have ha' : a ∈ Ioc (0 : ℝ) (0 + 1) := by simpa using ha_ioc
    have hb' : b ∈ Ioc (0 : ℝ) (0 + 1) := by simpa using hb_ioc
    have heq : (a : UnitAddCircle) = (b : UnitAddCircle) := ha.trans hb.symm
    have h1 := congrArg (fun t : UnitAddCircle ↦ (AddCircle.equivIoc (1 : ℝ) 0 t : ℝ)) heq
    simpa [AddCircle.equivIoc_coe_eq ha', AddCircle.equivIoc_coe_eq hb'] using h1
  exact hsub.countable.measure_zero volume

private lemma volume_countable_unitAddCircle {s : Set UnitAddCircle} (hs : s.Countable) :
    volume s = 0 := by
  rw [← Set.biUnion_of_singleton s, measure_biUnion_null_iff hs]
  exact fun x _ ↦ volume_singleton_unitAddCircle x

private lemma circleAverage_eq_integral_unitAddCircle (g : ℂ → ℝ) (r : ℝ) :
    Real.circleAverage g 0 r =
      ∫ t : UnitAddCircle, g ((r : ℂ) * (AddCircle.toCircle t : ℂ)) := by
  rw [Real.circleAverage_def, smul_eq_mul]
  have hmeas : ∫ t : UnitAddCircle, g ((r : ℂ) * (AddCircle.toCircle t : ℂ)) =
      ∫ x in (0 : ℝ)..1, g ((r : ℂ) * (AddCircle.toCircle (x : UnitAddCircle) : ℂ)) := by
    have h := UnitAddCircle.integral_preimage (t := (0 : ℝ))
      (f := fun t : UnitAddCircle ↦ g ((r : ℂ) * (AddCircle.toCircle t : ℂ)))
    simpa [intervalIntegral.integral_of_le zero_le_one] using h.symm
  rw [hmeas]
  have hcomp := intervalIntegral.integral_comp_mul_left
    (f := fun θ : ℝ ↦ g (circleMap 0 r θ)) (a := (0 : ℝ)) (b := (1 : ℝ))
    (c := 2 * Real.pi) (by positivity)
  rw [mul_zero, mul_one, smul_eq_mul] at hcomp
  rw [← hcomp]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  congr 1
  simp only [circleMap, zero_add, AddCircle.toCircle_apply_mk, Circle.coe_exp, div_one]

private lemma integrable_log_norm_sub_circle (ρ : ℝ) (α : ℂ) :
    Integrable (fun s : UnitAddCircle ↦
      Real.log ‖α - (ρ : ℂ) * (AddCircle.toCircle s : ℂ)‖) volume := by
  have hci : CircleIntegrable (fun w ↦ Real.log ‖w - α‖) 0 ρ := by fun_prop
  have hcomp : IntervalIntegrable
      (fun x : ℝ ↦ Real.log ‖circleMap 0 ρ (2 * Real.pi * x) - α‖) volume 0 1 := by
    have h := (IntervalIntegrable.comp_mul_left_iff
      (f := fun θ : ℝ ↦ Real.log ‖circleMap 0 ρ θ - α‖) (a := 0) (b := 2 * Real.pi)
      (c := 2 * Real.pi) (by positivity)).mpr hci
    simpa [zero_div, div_self (by positivity : (2 * Real.pi : ℝ) ≠ 0)] using h
  have hIoc : Integrable (fun x : ℝ ↦
      Real.log ‖α - (ρ : ℂ) * (AddCircle.toCircle (x : UnitAddCircle) : ℂ)‖)
      (volume.restrict (Ioc 0 1)) := by
    refine ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hcomp).congr_fun
      (fun x _ ↦ ?_) measurableSet_Ioc
    rw [norm_sub_rev]
    simp only [circleMap, zero_add, AddCircle.toCircle_apply_mk, Circle.coe_exp, div_one]
  have hmeas : Measurable (fun s : UnitAddCircle ↦
      Real.log ‖α - (ρ : ℂ) * (AddCircle.toCircle s : ℂ)‖) :=
    Real.measurable_log.comp
      ((continuous_const.sub (continuous_const.mul
        (continuous_subtypeVal.comp AddCircle.continuous_toCircle))).norm.measurable)
  have hmp :
      Measure.map ((↑) : ℝ → UnitAddCircle) (volume.restrict (Ioc (0 : ℝ) 1)) = volume := by
    simpa [zero_add] using (UnitAddCircle.measurePreserving_mk 0).map_eq
  rw [← hmp]
  exact (integrable_map_measure hmeas.aestronglyMeasurable
    AddCircle.measurable_mk'.aemeasurable).mpr hIoc

private lemma integral_neg_log_blaschkeFactor_circle {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {α : ℂ} (hα : ‖α‖ ≤ 1) :
    ∫ s : UnitAddCircle,
        (-Real.log ‖(α - (ρ : ℂ) * (AddCircle.toCircle s : ℂ)) /
          (1 - starRingEnd ℂ ((ρ : ℂ) * (AddCircle.toCircle s : ℂ)) * α)‖) =
      -Real.log (max ρ ‖α‖) := by
  have h1_int : ∫ s : UnitAddCircle,
      Real.log ‖1 - starRingEnd ℂ ((ρ : ℂ) * (AddCircle.toCircle s : ℂ)) * α‖ = 0 := by
    have hsym : ∀ s : UnitAddCircle,
        ‖1 - starRingEnd ℂ ((ρ : ℂ) * (AddCircle.toCircle s : ℂ)) * α‖ =
          ‖1 - starRingEnd ℂ α * ((ρ : ℂ) * (AddCircle.toCircle s : ℂ))‖ := fun s ↦ by
      rw [← RCLike.norm_conj
        (1 - starRingEnd ℂ ((ρ : ℂ) * (AddCircle.toCircle s : ℂ)) * α)]
      simp [mul_comm]
    simp_rw [hsym]
    rw [← circleAverage_eq_integral_unitAddCircle
      (fun w ↦ Real.log ‖1 - starRingEnd ℂ α * w‖) ρ]
    have hne : ∀ w ∈ closedBall (0 : ℂ) |ρ|, 1 - starRingEnd ℂ α * w ≠ 0 :=
      fun w hw h0 ↦ by
        rw [abs_of_pos hρ0] at hw
        have hw1 : ‖w‖ < 1 := (mem_closedBall_zero_iff.mp hw).trans_lt hρ1
        have h1 : ‖(1 : ℂ)‖ = ‖starRingEnd ℂ α * w‖ := by
          rw [sub_eq_zero.mp h0]
        rw [norm_one, norm_mul, RCLike.norm_conj] at h1
        nlinarith [norm_nonneg α, norm_nonneg w]
    have hana :
        AnalyticOnNhd ℂ (fun w ↦ 1 - starRingEnd ℂ α * w) (closedBall (0 : ℂ) |ρ|) :=
      analyticOnNhd_const.sub (analyticOnNhd_const.mul analyticOnNhd_id)
    simpa using hana.circleAverage_log_norm_of_ne_zero hne
  have h2_int : ∫ s : UnitAddCircle,
      Real.log ‖α - (ρ : ℂ) * (AddCircle.toCircle s : ℂ)‖ =
        Real.log (max ρ ‖α‖) := by
    have hsym : ∀ s : UnitAddCircle,
        ‖α - (ρ : ℂ) * (AddCircle.toCircle s : ℂ)‖ =
          ‖(ρ : ℂ) * (AddCircle.toCircle s : ℂ) - α‖ := fun s ↦ norm_sub_rev _ _
    simp_rw [hsym]
    rw [← circleAverage_eq_integral_unitAddCircle (fun w ↦ Real.log ‖w - α‖) ρ,
      circleAverage_log_norm_sub_const_eq_log_radius_add_posLog hρ0.ne']
    simp only [zero_sub, norm_neg, Real.posLog_def, Pi.sup_apply, Pi.zero_apply, ← div_eq_inv_mul]
    by_cases hle : ‖α‖ ≤ ρ
    · rw [max_eq_left hle,
        sup_eq_left.mpr (Real.log_nonpos (by positivity) ((div_le_one hρ0).mpr hle)), add_zero]
    · push Not at hle
      rw [max_eq_right hle.le,
        sup_eq_right.mpr (Real.log_nonneg ((one_le_div hρ0).mpr hle.le)),
        Real.log_div (by linarith) hρ0.ne', add_sub_cancel]
  have hden_ne : ∀ s : UnitAddCircle,
      1 - starRingEnd ℂ ((ρ : ℂ) * (AddCircle.toCircle s : ℂ)) * α ≠ 0 := fun s ↦ by
    have hns : ‖(ρ : ℂ) * (AddCircle.toCircle s : ℂ)‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ0.le, Circle.norm_coe, mul_one]
      exact hρ1
    exact TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hα hns
  have hlog_eq : ∀ᵐ s : UnitAddCircle ∂volume,
      -Real.log ‖(α - (ρ : ℂ) * (AddCircle.toCircle s : ℂ)) /
          (1 - starRingEnd ℂ ((ρ : ℂ) * (AddCircle.toCircle s : ℂ)) * α)‖ =
        Real.log ‖1 - starRingEnd ℂ ((ρ : ℂ) * (AddCircle.toCircle s : ℂ)) * α‖ -
          Real.log ‖α - (ρ : ℂ) * (AddCircle.toCircle s : ℂ)‖ := by
    have hfinite :
        ({s : UnitAddCircle | α = (ρ : ℂ) * (AddCircle.toCircle s : ℂ)}).Subsingleton := by
      intro s₁ hs₁ s₂ hs₂
      have heq : (ρ : ℂ) * (AddCircle.toCircle s₁ : ℂ) =
          (ρ : ℂ) * (AddCircle.toCircle s₂ : ℂ) := hs₁.symm.trans hs₂
      have h1 := mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hρ0.ne') heq
      exact AddCircle.injective_toCircle (T := (1 : ℝ)) one_ne_zero (Subtype.ext h1)
    have hae_ne : ∀ᵐ s : UnitAddCircle ∂volume,
        α ≠ (ρ : ℂ) * (AddCircle.toCircle s : ℂ) := by
      rw [ae_iff]
      simp only [not_not]
      exact volume_countable_unitAddCircle hfinite.countable
    filter_upwards [hae_ne] with s hs
    have hnum_ne : α - (ρ : ℂ) * (AddCircle.toCircle s : ℂ) ≠ 0 := sub_ne_zero.mpr hs
    rw [norm_div, Real.log_div (norm_ne_zero_iff.mpr hnum_ne) (norm_ne_zero_iff.mpr (hden_ne s))]
    ring
  have hint1 : Integrable (fun s : UnitAddCircle ↦
      Real.log ‖1 - starRingEnd ℂ ((ρ : ℂ) * (AddCircle.toCircle s : ℂ)) * α‖)
      volume := by
    refine Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.of_compactSpace _)
    have hconj : Continuous fun s : UnitAddCircle ↦
        starRingEnd ℂ ((ρ : ℂ) * (AddCircle.toCircle s : ℂ)) :=
      Complex.continuous_conj.comp
        (continuous_const.mul (continuous_subtypeVal.comp AddCircle.continuous_toCircle))
    exact Continuous.log ((continuous_const.sub (hconj.mul continuous_const)).norm)
      fun s ↦ norm_ne_zero_iff.mpr (hden_ne s)
  have hint2 := integrable_log_norm_sub_circle ρ α
  rw [integral_congr_ae hlog_eq, integral_sub hint1 hint2, h1_int, h2_int, zero_sub]

/-- **Elementary Frostman Theorem (circle-average form)**: for any inner function $\Theta$ and any
$\eta \in (0, 1)$, there exist $w \in B(0, \eta)$ and $r_n \in (0, 1)$ with $r_n \to 1$ such that
$\Theta_w(0) \ne 0$ and $\int_{\mathbb{T}} -\log|\Theta_w(r_n e^{2\pi i t})|\, dt \to 0$. -/
theorem exists_frostmanShift_log_tendsto_zero {Θ : HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hΘ : IsInnerElement Θ) {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) :
    ∃ (w : ball (0 : ℂ) 1) (r : ℕ → ℝ) (hr : ∀ n, 0 < r n ∧ r n < 1),
      ‖w.val‖ < η ∧
      (frostmanShift w Θ hΘ.1).val ⟨0, mem_ball_self zero_lt_one⟩ ≠ 0 ∧
      Tendsto r atTop (𝓝 1) ∧
      Tendsto (fun n ↦ ∫⁻ t : UnitAddCircle,
          ENNReal.ofReal (-Real.log ‖(frostmanShift w Θ hΘ.1).val
            ⟨(r n : ℂ) * (AddCircle.toCircle t : ℂ), by
              rw [mem_ball_zero_iff, norm_mul, Complex.norm_real,
                Real.norm_of_nonneg (hr n).1.le, Circle.norm_coe, mul_one]
              exact (hr n).2⟩‖))
        atTop (𝓝 0) := by
  let ρ : ℝ := η / 2
  have hρ0 : 0 < ρ := by dsimp [ρ]; linarith
  have hρ1 : ρ < 1 := by dsimp [ρ]; linarith
  let W : UnitAddCircle → ball (0 : ℂ) 1 := fun s ↦
    ⟨(ρ : ℂ) * (AddCircle.toCircle s : ℂ), by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ0.le,
        Circle.norm_coe, mul_one]; exact hρ1⟩
  let Φ : ℝ → UnitAddCircle → UnitAddCircle → ℝ≥0∞ := fun r s t ↦
    ENNReal.ofReal (-Real.log
      ‖(bcfZeroExtend Θ.val ((r : ℂ) * (AddCircle.toCircle t : ℂ)) - (W s).val) /
        (1 - starRingEnd ℂ (W s).val *
          bcfZeroExtend Θ.val ((r : ℂ) * (AddCircle.toCircle t : ℂ)))‖)
  have hΘ_cont : ∀ r : ℝ, 0 < r → r < 1 →
      Continuous fun t : UnitAddCircle ↦
        bcfZeroExtend Θ.val ((r : ℂ) * (AddCircle.toCircle t : ℂ)) := fun r hr0 hr1 ↦
    (Θ.property.continuousOn).comp_continuous
      (continuous_const.mul (continuous_subtypeVal.comp AddCircle.continuous_toCircle))
      fun t ↦ by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le,
          Circle.norm_coe, mul_one]; exact hr1
  have hWcont : Continuous fun s : UnitAddCircle ↦ (W s).val :=
    continuous_const.mul (continuous_subtypeVal.comp AddCircle.continuous_toCircle)
  have hΦ_meas : ∀ r : ℝ, 0 < r → r < 1 →
      Measurable fun p : UnitAddCircle × UnitAddCircle ↦ Φ r p.1 p.2 := fun r hr0 hr1 ↦ by
    have hΘr := hΘ_cont r hr0 hr1
    have hWconj : Continuous fun p : UnitAddCircle × UnitAddCircle ↦
        starRingEnd ℂ (W p.1).val :=
      Complex.continuous_conj.comp (hWcont.comp continuous_fst)
    have hquot : Measurable fun p : UnitAddCircle × UnitAddCircle ↦
        (bcfZeroExtend Θ.val ((r : ℂ) * (AddCircle.toCircle p.2 : ℂ)) - (W p.1).val) /
        (1 - starRingEnd ℂ (W p.1).val *
          bcfZeroExtend Θ.val ((r : ℂ) * (AddCircle.toCircle p.2 : ℂ))) :=
      ((hΘr.comp continuous_snd).sub (hWcont.comp continuous_fst)).measurable.div
        (measurable_const.sub (hWconj.mul (hΘr.comp continuous_snd)).measurable)
    exact (Real.measurable_log.comp hquot.norm).neg.ennreal_ofReal
  -- For each `r ∈ (0, 1)`, compute the double lintegral via Tonelli.
  have htonelli : ∀ r : ℝ, 0 < r → r < 1 →
      ∫⁻ s : UnitAddCircle, (∫⁻ t : UnitAddCircle, Φ r s t) =
        ∫⁻ t : UnitAddCircle, ENNReal.ofReal
          (-Real.log
            (max ρ ‖bcfZeroExtend Θ.val ((r : ℂ) * (AddCircle.toCircle t : ℂ))‖)) := by
    intro r hr0 hr1
    rw [lintegral_lintegral_swap (hΦ_meas r hr0 hr1).aemeasurable]
    refine lintegral_congr fun t ↦ ?_
    let α : ℂ := bcfZeroExtend Θ.val ((r : ℂ) * (AddCircle.toCircle t : ℂ))
    have hα : ‖α‖ ≤ 1 := (norm_bcfZeroExtend_le_norm Θ _).trans hΘ.1
    have hnonneg : ∀ s : UnitAddCircle,
        0 ≤ -Real.log ‖(α - (W s).val) / (1 - starRingEnd ℂ (W s).val * α)‖ := fun s ↦ by
      have hns : ‖(W s).val‖ < 1 := mem_ball_zero_iff.mp (W s).property
      have hden_pos := TauCeti.norm_one_sub_conj_mul_pos_of_norm_le_one_of_norm_lt_one hα hns
      have hle1 : ‖(α - (W s).val) / (1 - starRingEnd ℂ (W s).val * α)‖ ≤ 1 := by
        rw [norm_div, div_le_one hden_pos, ← sq_le_sq₀ (norm_nonneg _) hden_pos.le]
        have h1 : 0 ≤ (1 - ‖α‖ ^ 2) * (1 - ‖(W s).val‖ ^ 2) :=
          mul_nonneg (sub_nonneg.mpr (pow_le_one₀ (n := 2) (norm_nonneg α) hα))
            (sub_nonneg.mpr (pow_le_one₀ (n := 2) (norm_nonneg (W s).val) hns.le))
        nlinarith [TauCeti.norm_sq_one_sub_conj_mul_sub_norm_sq_sub α (W s).val, h1]
      exact neg_nonneg.mpr (Real.log_nonpos (norm_nonneg _) hle1)
    have hint : Integrable (fun s : UnitAddCircle ↦
        -Real.log ‖(α - (W s).val) / (1 - starRingEnd ℂ (W s).val * α)‖) volume := by
      have hden_ne : ∀ s : UnitAddCircle, 1 - starRingEnd ℂ (W s).val * α ≠ 0 := fun s ↦
        TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hα
          (mem_ball_zero_iff.mp (W s).property)
      have hfinite : ({s : UnitAddCircle | α = (W s).val}).Subsingleton :=
        fun s₁ hs₁ s₂ hs₂ ↦
        AddCircle.injective_toCircle (T := (1 : ℝ)) one_ne_zero (Subtype.ext
          (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hρ0.ne') (hs₁.symm.trans hs₂)))
      have hae_ne : ∀ᵐ s : UnitAddCircle ∂volume, α ≠ (W s).val := by
        rw [ae_iff]
        simp only [not_not]
        exact volume_countable_unitAddCircle hfinite.countable
      have hae : (fun s : UnitAddCircle ↦
          -Real.log ‖(α - (W s).val) / (1 - starRingEnd ℂ (W s).val * α)‖) =ᵐ[volume]
          fun s : UnitAddCircle ↦
            Real.log ‖1 - starRingEnd ℂ (W s).val * α‖ - Real.log ‖α - (W s).val‖ := by
        filter_upwards [hae_ne] with s hs
        rw [norm_div, Real.log_div (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hs))
          (norm_ne_zero_iff.mpr (hden_ne s))]
        ring
      have h1 : Integrable (fun s : UnitAddCircle ↦
          Real.log ‖1 - starRingEnd ℂ (W s).val * α‖) volume := by
        have hconj : Continuous fun s : UnitAddCircle ↦ starRingEnd ℂ (W s).val :=
          Complex.continuous_conj.comp hWcont
        exact (Continuous.log ((continuous_const.sub (hconj.mul continuous_const)).norm)
          fun s ↦ norm_ne_zero_iff.mpr (hden_ne s)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have h2 := integrable_log_norm_sub_circle ρ α
      exact (h1.sub h2).congr hae.symm
    change ∫⁻ s : UnitAddCircle,
        ENNReal.ofReal (-Real.log ‖(α - (W s).val) / (1 - starRingEnd ℂ (W s).val * α)‖) =
      ENNReal.ofReal (-Real.log (max ρ ‖α‖))
    rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall hnonneg)]
    exact congrArg ENNReal.ofReal (integral_neg_log_blaschkeFactor_circle hρ0 hρ1 hα)
  -- The RHS tends to `0` as `r → 1⁻` by DCT since `‖Θ(r e^{2πit})‖ → 1` a.e.
  have hrhs_tendsto : Tendsto (fun r : ℝ ↦
      ∫ t : UnitAddCircle,
        (-Real.log (max ρ ‖bcfZeroExtend Θ.val ((r : ℂ) * (AddCircle.toCircle t : ℂ))‖)))
      (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    have h0 : (0 : ℝ) = ∫ _ : UnitAddCircle, (0 : ℝ) := by simp
    rw [h0]
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ -Real.log ρ) ?_ ?_
      (integrable_const _) ?_
    · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r ⟨hr0, hr1⟩
      exact (Continuous.log (continuous_const.max (hΘ_cont r hr0 hr1).norm)
        fun t ↦ (hρ0.trans_le (le_max_left _ _)).ne').neg.aestronglyMeasurable
    · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r ⟨hr0, hr1⟩
      refine Eventually.of_forall fun t ↦ ?_
      have hle1 :
          max ρ ‖bcfZeroExtend Θ.val ((r : ℂ) * (AddCircle.toCircle t : ℂ))‖ ≤ 1 :=
        max_le hρ1.le ((norm_bcfZeroExtend_le_norm Θ _).trans hΘ.1)
      have hpos :
          0 < max ρ ‖bcfZeroExtend Θ.val ((r : ℂ) * (AddCircle.toCircle t : ℂ))‖ :=
        hρ0.trans_le (le_max_left _ _)
      rw [Real.norm_eq_abs, abs_of_nonneg (neg_nonneg.mpr (Real.log_nonpos hpos.le hle1))]
      exact neg_le_neg (Real.log_le_log hρ0 (le_max_left _ _))
    · filter_upwards [hΘ.ae_tendsto_norm_radial_one] with t ht
      have hmax : Tendsto (fun r : ℝ ↦
          max ρ ‖bcfZeroExtend Θ.val ((r : ℂ) * (AddCircle.toCircle t : ℂ))‖)
          (𝓝[<] (1 : ℝ)) (𝓝 1) := by
        simpa [max_eq_right hρ1.le] using (tendsto_const_nhds (x := ρ)).max ht
      simpa [Real.log_one] using
        ((Real.continuousAt_log one_ne_zero).tendsto.comp hmax).neg
  -- Choose `r_n ∈ (1 - 1/(n+2), 1)` with double integral `< 2^(-n)`.
  have hex_r : ∀ n : ℕ, ∃ r : ℝ,
      1 - 1 / ((n : ℝ) + 2) < r ∧ r < 1 ∧
      ∫⁻ s : UnitAddCircle, (∫⁻ t : UnitAddCircle, Φ r s t) <
        ENNReal.ofReal ((1 / 2 : ℝ) ^ n) := by
    intro n
    have hpow_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ n := by positivity
    have hev1 := hrhs_tendsto.eventually (gt_mem_nhds hpow_pos)
    have hlow_lt1 : 1 - 1 / ((n : ℝ) + 2) < 1 := by
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
      linarith
    have hev2 := Ioo_mem_nhdsLT hlow_lt1
    obtain ⟨r, hr_lt_pow, hr_low, hr_lt1⟩ := (hev1.and hev2).exists
    have hr0 : 0 < r := by
      have : (1 / 2 : ℝ) ≤ 1 - 1 / ((n : ℝ) + 2) := by
        have h2 : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith
        have := one_div_le_one_div_of_le (by norm_num) h2
        linarith
      linarith
    refine ⟨r, hr_low, hr_lt1, ?_⟩
    rw [htonelli r hr0 hr_lt1]
    have hint_rhs : Integrable (fun t : UnitAddCircle ↦
        -Real.log (max ρ ‖bcfZeroExtend Θ.val ((r : ℂ) * (AddCircle.toCircle t : ℂ))‖))
        volume :=
      (Continuous.log (continuous_const.max (hΘ_cont r hr0 hr_lt1).norm)
        fun t ↦ (hρ0.trans_le (le_max_left _ _)).ne').neg.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hnn_rhs : ∀ t : UnitAddCircle,
        0 ≤ -Real.log
          (max ρ ‖bcfZeroExtend Θ.val ((r : ℂ) * (AddCircle.toCircle t : ℂ))‖) := by
      intro t
      exact neg_nonneg.mpr (Real.log_nonpos (hρ0.trans_le (le_max_left _ _)).le
        (max_le hρ1.le ((norm_bcfZeroExtend_le_norm Θ _).trans hΘ.1)))
    rw [← ofReal_integral_eq_lintegral_ofReal hint_rhs (Eventually.of_forall hnn_rhs)]
    exact (ENNReal.ofReal_lt_ofReal_iff hpow_pos).mpr hr_lt_pow
  choose r hr_low hr_lt1 hr_int using hex_r
  have hr_pos : ∀ n, 0 < r n := fun n ↦ by
    have h2 : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith
    have := one_div_le_one_div_of_le (by norm_num) h2
    linarith [hr_low n]
  have hr_tendsto : Tendsto r atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ?_ tendsto_const_nhds
      (Eventually.of_forall fun n ↦ (hr_low n).le) (Eventually.of_forall fun n ↦ (hr_lt1 n).le)
    have h0 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) := by
      have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
        (tendsto_add_atTop_nat 1)
      refine h1.congr fun n ↦ ?_
      dsimp only [Function.comp_apply]
      push_cast
      ring_nf
    simpa using tendsto_const_nhds.sub h0
  -- Sum over `n`: `∫⁻ s, ∑' n, ∫⁻ t, Φ (r n) s t < ∞`, so a.e. `s` has terms → `0`.
  have hsum_fin :
      ∫⁻ s : UnitAddCircle, (∑' n : ℕ, ∫⁻ t : UnitAddCircle, Φ (r n) s t) < ∞ := by
    rw [lintegral_tsum]
    · calc ∑' n : ℕ, ∫⁻ s : UnitAddCircle, (∫⁻ t : UnitAddCircle, Φ (r n) s t)
          ≤ ∑' n : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ n) :=
            tsum_le_tsum fun n ↦ (hr_int n).le
        _ = ENNReal.ofReal (∑' n : ℕ, (1 / 2 : ℝ) ^ n) :=
            (ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity)
              (summable_geometric_of_lt_one (by norm_num) (by norm_num))).symm
        _ < ∞ := ENNReal.ofReal_lt_top
    · intro n
      exact (hΦ_meas (r n) (hr_pos n) (hr_lt1 n)).lintegral_prod_right'.aemeasurable
  have hae_fin : ∀ᵐ s : UnitAddCircle ∂volume,
      (∑' n : ℕ, ∫⁻ t : UnitAddCircle, Φ (r n) s t) ≠ ∞ :=
    ae_lt_top' (AEMeasurable.tsum fun n ↦
      (hΦ_meas (r n) (hr_pos n) (hr_lt1 n)).lintegral_prod_right'.aemeasurable)
      hsum_fin.ne |>.mono fun _ h ↦ h.ne
  have hae_ne0 : ∀ᵐ s : UnitAddCircle ∂volume,
      (W s).val ≠ Θ.val ⟨0, mem_ball_self zero_lt_one⟩ := by
    have hsub :
        ({s : UnitAddCircle | (W s).val = Θ.val ⟨0, mem_ball_self zero_lt_one⟩}).Subsingleton :=
      fun s₁ hs₁ s₂ hs₂ ↦
        AddCircle.injective_toCircle (T := (1 : ℝ)) one_ne_zero (Subtype.ext
          (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hρ0.ne') (hs₁.trans hs₂.symm)))
    rw [ae_iff]
    simp only [not_not]
    exact volume_countable_unitAddCircle hsub.countable
  obtain ⟨s, hs_fin, hs_ne0⟩ := (hae_fin.and hae_ne0).exists
  refine ⟨W s, r, fun n ↦ ⟨hr_pos n, hr_lt1 n⟩, ?_, ?_, hr_tendsto, ?_⟩
  · dsimp only [W]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ0.le, Circle.norm_coe, mul_one]
    dsimp [ρ]; linarith
  · rw [coe_frostmanShift_apply]
    refine div_ne_zero (sub_ne_zero.mpr hs_ne0.symm) ?_
    exact TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
      ((BoundedContinuousFunction.norm_coe_le_norm Θ.val _).trans hΘ.1)
      (mem_ball_zero_iff.mp (W s).property)
  · have htend : Tendsto (fun n : ℕ ↦ ∫⁻ t : UnitAddCircle, Φ (r n) s t) atTop (𝓝 0) :=
      ENNReal.tendsto_atTop_zero_of_tsum_ne_top hs_fin
    refine htend.congr fun n ↦ lintegral_congr fun t ↦ ?_
    dsimp only [Φ]
    have hz_mem : (r n : ℂ) * (AddCircle.toCircle t : ℂ) ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hr_pos n).le,
        Circle.norm_coe, mul_one]; exact hr_lt1 n
    rw [coe_frostmanShift_apply, bcfZeroExtend_of_mem Θ.val hz_mem]

private lemma exists_finite_zeros_factorization {B : HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hB0 : B.val ⟨0, mem_ball_self zero_lt_one⟩ ≠ 0) {ρ : ℝ}
    (_hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ∃ (A : Multiset ℂ) (g : ℂ → ℂ),
      (∀ a ∈ A, ‖a‖ ≤ ρ) ∧
      DifferentiableOn ℂ g (ball (0 : ℂ) 1) ∧
      (∀ z ∈ closedBall (0 : ℂ) ρ, g z ≠ 0) ∧
      ∀ z ∈ ball (0 : ℂ) 1, bcfZeroExtend B.val z = blaschkeProduct 1 A z * g z := by
  classical
  have hana : AnalyticOnNhd ℂ (bcfZeroExtend B.val) (ball (0 : ℂ) 1) :=
    B.property.analyticOnNhd isOpen_ball
  -- For each `z ∈ closedBall 0 ρ`, `bcfZeroExtend B.1` is analytic and not identically zero on
  -- the connected open set `ball 0 1`, so its zeros in `closedBall 0 ρ` are isolated.
  have hnot_zero : ∀ z ∈ ball (0 : ℂ) 1, ¬ bcfZeroExtend B.val =ᶠ[𝓝 z] 0 :=
    fun z hz hev ↦ by
      have heq := hana.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (convex_ball (0 : ℂ) 1).isPreconnected hz hev
      have h0 := heq (mem_ball_self zero_lt_one)
      rw [bcfZeroExtend_of_mem B.val (mem_ball_self zero_lt_one)] at h0
      exact hB0 h0
  have hfin : ({z ∈ closedBall (0 : ℂ) ρ | bcfZeroExtend B.val z = 0}).Finite := by
    have hdisc : IsDiscrete {z ∈ closedBall (0 : ℂ) ρ | bcfZeroExtend B.val z = 0} := by
      rw [isDiscrete_iff_forall_mem_exists_isOpen]
      rintro z ⟨hz_cl, hz0⟩
      have hz_ball : z ∈ ball (0 : ℂ) 1 := closedBall_subset_ball hρ1 hz_cl
      rcases (hana z hz_ball).eventually_eq_zero_or_eventually_ne_zero with h1 | h2
      · exact (hnot_zero z hz_ball h1).elim
      · obtain ⟨U, hU_sub, hU_open, hzU⟩ :=
            _root_.mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp h2)
        refine ⟨U, hU_open, ?_⟩
        ext w
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff]
        refine ⟨fun ⟨hwU, _, hw0⟩ ↦ ?_, fun h ↦ h ▸ ⟨hzU, hz_cl, hz0⟩⟩
        by_contra hne
        exact hU_sub hwU hne hw0
    have hclosed : IsClosed {z ∈ closedBall (0 : ℂ) ρ | bcfZeroExtend B.val z = 0} :=
      (B.property.continuousOn.mono (closedBall_subset_ball hρ1)).preimage_isClosed_of_isClosed
        isClosed_closedBall isClosed_singleton
    exact ((isCompact_closedBall (0 : ℂ) ρ).of_isClosed_subset hclosed
      (fun _ h ↦ h.1)).finite hdisc
  -- Extract the exact finite multiset of zeros in `closedBall 0 ρ` by induction on total order.
  suffices haux : ∀ (f : ℂ → ℂ), DifferentiableOn ℂ f (ball (0 : ℂ) 1) →
      (∀ z ∈ ball (0 : ℂ) 1, ¬ f =ᶠ[𝓝 z] 0) →
      ({z ∈ closedBall (0 : ℂ) ρ | f z = 0}).Finite →
      ∃ (A : Multiset ℂ) (g : ℂ → ℂ),
        (∀ a ∈ A, ‖a‖ ≤ ρ) ∧
        DifferentiableOn ℂ g (ball (0 : ℂ) 1) ∧
        (∀ z ∈ closedBall (0 : ℂ) ρ, g z ≠ 0) ∧
        ∀ z ∈ ball (0 : ℂ) 1, f z = blaschkeProduct 1 A z * g z by
    exact haux (bcfZeroExtend B.val) B.property hnot_zero hfin
  intro f hf hnot hf_fin
  suffices hind : ∀ (N : ℕ) (f : ℂ → ℂ), DifferentiableOn ℂ f (ball (0 : ℂ) 1) →
      (∀ z ∈ ball (0 : ℂ) 1, ¬ f =ᶠ[𝓝 z] 0) →
      (hf_fin : ({z ∈ closedBall (0 : ℂ) ρ | f z = 0}).Finite) →
      (∑ z ∈ hf_fin.toFinset, (analyticOrderAt f z).toNat) ≤ N →
      ∃ (A : Multiset ℂ) (g : ℂ → ℂ),
        (∀ a ∈ A, ‖a‖ ≤ ρ) ∧
        DifferentiableOn ℂ g (ball (0 : ℂ) 1) ∧
        (∀ z ∈ closedBall (0 : ℂ) ρ, g z ≠ 0) ∧
        ∀ z ∈ ball (0 : ℂ) 1, f z = blaschkeProduct 1 A z * g z by
    exact hind (∑ z ∈ hf_fin.toFinset, (analyticOrderAt f z).toNat) f hf hnot hf_fin le_rfl
  intro N
  induction N with
  | zero =>
    intro f hf hnot hf_fin hsum0
    refine ⟨0, f, by simp, hf, fun z hz hfz ↦ ?_, fun z _ ↦ by simp⟩
    have hz_mem : z ∈ hf_fin.toFinset := hf_fin.mem_toFinset.mpr ⟨hz, hfz⟩
    have hle : (analyticOrderAt f z).toNat ≤ 0 :=
      (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hz_mem).trans hsum0
    have hz_ball : z ∈ ball (0 : ℂ) 1 := closedBall_subset_ball hρ1 hz
    have hana_f := hf.analyticOnNhd isOpen_ball z hz_ball
    have hne_top : analyticOrderAt f z ≠ ⊤ := mt analyticOrderAt_eq_top.mp (hnot z hz_ball)
    have hne_zero : analyticOrderAt f z ≠ 0 := hana_f.analyticOrderAt_ne_zero.mpr hfz
    have hpos : 0 < (analyticOrderAt f z).toNat := by
      cases h : analyticOrderAt f z with
      | top => exact (hne_top h).elim
      | coe n =>
        simp only [ENat.toNat_natCast]
        exact Nat.pos_of_ne_zero fun h0 ↦ hne_zero (by rw [h, h0]; rfl)
    omega
  | succ N ih =>
    intro f hf hnot hf_fin hsum
    by_cases hempty : hf_fin.toFinset = ∅
    · refine ⟨0, f, by simp, hf, fun z hz hfz ↦ ?_, fun z _ ↦ by simp⟩
      have := hf_fin.mem_toFinset.mpr ⟨hz, hfz⟩
      rw [hempty] at this; exact Finset.notMem_empty _ this
    · obtain ⟨a, ha_mem⟩ := Finset.ne_empty_iff_nonempty.mp hempty
      obtain ⟨ha_cl, hfa0⟩ := hf_fin.mem_toFinset.mp ha_mem
      have ha_norm : ‖a‖ ≤ ρ := mem_closedBall_zero_iff.mp ha_cl
      have ha_lt1 : ‖a‖ < 1 := ha_norm.trans_lt hρ1
      have ha_ball : a ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr ha_lt1
      let f₁ : ℂ → ℂ := fun z ↦ (1 - starRingEnd ℂ a * z) * dslope f a z
      have hf₁_diff : DifferentiableOn ℂ f₁ (ball (0 : ℂ) 1) :=
        ((differentiableOn_const 1).sub ((differentiableOn_const _).mul differentiableOn_id)).mul
          ((differentiableOn_dslope (isOpen_ball.mem_nhds ha_ball)).mpr hf)
      have hfac : ∀ z ∈ ball (0 : ℂ) 1, f z = blaschkeFactor a z * f₁ z := fun z hz ↦ by
        have hden : 1 - starRingEnd ℂ a * z ≠ 0 :=
          TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
            (mem_ball_zero_iff.mp hz).le ha_lt1
        dsimp only [f₁, blaschkeFactor_def]
        rw [div_mul_eq_mul_div, mul_comm (z - a), mul_assoc, mul_div_cancel_left₀ _ hden]
        have hds := sub_smul_dslope f a z
        rw [hfa0, sub_zero, smul_eq_mul] at hds
        rw [mul_comm]
        exact hds.symm
      have hf₁_not : ∀ z ∈ ball (0 : ℂ) 1, ¬ f₁ =ᶠ[𝓝 z] 0 := fun z hz hev ↦ by
        apply hnot z hz
        filter_upwards [isOpen_ball.mem_nhds hz, hev] with w hw hw0
        simp only [Pi.zero_apply] at hw0 ⊢
        rw [hfac w hw, hw0, mul_zero]
      have hf₁_sub : {z ∈ closedBall (0 : ℂ) ρ | f₁ z = 0} ⊆
          {z ∈ closedBall (0 : ℂ) ρ | f z = 0} := fun z ⟨hz_cl, hfz⟩ ↦
        ⟨hz_cl, by rw [hfac z (closedBall_subset_ball hρ1 hz_cl), hfz, mul_zero]⟩
      have hf₁_fin : ({z ∈ closedBall (0 : ℂ) ρ | f₁ z = 0}).Finite :=
        hf_fin.subset hf₁_sub
      -- Compare analytic orders: at `z ≠ a`, same order; at `a`, order drops by `1`.
      have hana_f₁ : AnalyticOnNhd ℂ f₁ (ball (0 : ℂ) 1) :=
        hf₁_diff.analyticOnNhd isOpen_ball
      have hana_b : AnalyticOnNhd ℂ (blaschkeFactor a) (ball (0 : ℂ) 1) := fun z hz ↦
        (analyticOnNhd_blaschkeFactor a) z (by
          change starRingEnd ℂ a * z ≠ 1
          intro h1
          exact TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
            (mem_ball_zero_iff.mp hz).le ha_lt1 (by rw [h1, sub_self]))
      have hord_rel : ∀ z ∈ ball (0 : ℂ) 1,
          analyticOrderAt f z = analyticOrderAt (blaschkeFactor a) z + analyticOrderAt f₁ z := by
        intro z hz
        have heq_nhds : f =ᶠ[𝓝 z] (blaschkeFactor a * f₁) := by
          filter_upwards [isOpen_ball.mem_nhds hz] with w hw using hfac w hw
        rw [analyticOrderAt_congr heq_nhds, analyticOrderAt_mul (hana_b z hz) (hana_f₁ z hz)]
      have hord_a_b : analyticOrderAt (blaschkeFactor a) a = 1 := by
        have hderiv : deriv (blaschkeFactor a) a ≠ 0 := by
          have hden : 1 - starRingEnd ℂ a * a ≠ 0 :=
            TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one ha_lt1.le ha_lt1
          have hhd : HasDerivAt (blaschkeFactor a)
              ((1 * (1 - starRingEnd ℂ a * a) - (a - a) * (-starRingEnd ℂ a)) /
                (1 - starRingEnd ℂ a * a) ^ 2) a := by
            rw [show blaschkeFactor a = fun z ↦ (z - a) / (1 - starRingEnd ℂ a * z) from
              funext (blaschkeFactor_def a)]
            exact ((hasDerivAt_id a).sub_const a).div
              ((((hasDerivAt_id a).const_mul (starRingEnd ℂ a)).const_sub 1).congr_deriv
                (by ring)) hden
          rw [hhd.deriv]
          simp [hden]
        exact (hana_b a ha_ball).analyticOrderAt_eq_one_of_zero_deriv_ne_zero
          (blaschkeFactor_self a) hderiv
      have hsum_drop :
          ∑ z ∈ hf₁_fin.toFinset, (analyticOrderAt f₁ z).toNat ≤ N := by
        have hsub_fin : hf₁_fin.toFinset ⊆ hf_fin.toFinset := fun z hz ↦
          hf_fin.mem_toFinset.mpr (hf₁_sub (hf₁_fin.mem_toFinset.mp hz))
        have hle_each : ∀ z ∈ hf_fin.toFinset,
            (analyticOrderAt f₁ z).toNat ≤ (analyticOrderAt f z).toNat := fun z hz ↦ by
          have hz_ball : z ∈ ball (0 : ℂ) 1 :=
            closedBall_subset_ball hρ1 (hf_fin.mem_toFinset.mp hz).1
          have hrel := hord_rel z hz_ball
          have htop : analyticOrderAt f z ≠ ⊤ := mt analyticOrderAt_eq_top.mp (hnot z hz_ball)
          have htop1 : analyticOrderAt f₁ z ≠ ⊤ :=
            mt analyticOrderAt_eq_top.mp (hf₁_not z hz_ball)
          have htopb : analyticOrderAt (blaschkeFactor a) z ≠ ⊤ := by
            intro ht; rw [ht, top_add] at hrel; exact htop hrel
          rw [hrel, ENat.toNat_add htopb htop1]
          omega
        have hlt_a : (analyticOrderAt f₁ a).toNat + 1 = (analyticOrderAt f a).toNat := by
          have hrel := hord_rel a ha_ball
          rw [hord_a_b] at hrel
          have htop1 : analyticOrderAt f₁ a ≠ ⊤ :=
            mt analyticOrderAt_eq_top.mp (hf₁_not a ha_ball)
          rw [hrel, ENat.toNat_add (by simp) htop1]
          simp [add_comm]
        calc ∑ z ∈ hf₁_fin.toFinset, (analyticOrderAt f₁ z).toNat
            ≤ ∑ z ∈ hf_fin.toFinset, (analyticOrderAt f₁ z).toNat :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub_fin fun _ _ _ ↦ Nat.zero_le _
          _ ≤ (∑ z ∈ hf_fin.toFinset, (analyticOrderAt f z).toNat) - 1 := by
              have h1 := Finset.add_sum_erase hf_fin.toFinset
                (fun z ↦ (analyticOrderAt f₁ z).toNat) ha_mem
              have h2 := Finset.add_sum_erase hf_fin.toFinset
                (fun z ↦ (analyticOrderAt f z).toNat) ha_mem
              have h3 : ∑ z ∈ hf_fin.toFinset.erase a, (analyticOrderAt f₁ z).toNat ≤
                  ∑ z ∈ hf_fin.toFinset.erase a, (analyticOrderAt f z).toNat :=
                Finset.sum_le_sum fun z hz ↦ hle_each z (Finset.mem_of_mem_erase hz)
              omega
          _ ≤ N := by omega
      obtain ⟨A, g, hA, hg_diff, hg_ne, hg_eq⟩ :=
        ih f₁ hf₁_diff hf₁_not hf₁_fin hsum_drop
      refine ⟨a ::ₘ A, g, fun b hb ↦ ?_, hg_diff, hg_ne, fun z hz ↦ ?_⟩
      · rcases Multiset.mem_cons.mp hb with rfl | hbA
        · exact ha_norm
        · exact hA b hbA
      · rw [blaschkeProduct_cons, mul_assoc, ← hg_eq z hz, hfac z hz]

/-- If $B \in H^\infty_b(B(0, 1))$ satisfies $\|B\| \le 1$, $B(0) \ne 0$, and
$\int_{\mathbb{T}} -\log|B(r_n e^{2\pi i t})|\, dt \to 0$ along a sequence $r_n \to 1^-$, then
there is a sequence of finite Blaschke products $B_k \to B$ pointwise on $B(0, 1)$ with
$|B(z)| \le |B_k(z)|$ on $B(0, 1)$. -/
theorem exists_finiteBlaschke_ge_tendsto_pointwise {B : HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hB_norm : ‖B‖ ≤ 1) (hB0 : B.val ⟨0, mem_ball_self zero_lt_one⟩ ≠ 0)
    {r : ℕ → ℝ} (hr : ∀ n, 0 < r n ∧ r n < 1) (_hr_lim : Tendsto r atTop (𝓝 1))
    (hlog : Tendsto (fun n ↦ ∫⁻ t : UnitAddCircle,
        ENNReal.ofReal (-Real.log ‖B.val ⟨(r n : ℂ) * (AddCircle.toCircle t : ℂ),
          by rw [mem_ball_zero_iff, norm_mul, Complex.norm_real,
               Real.norm_of_nonneg (hr n).1.le, Circle.norm_coe, mul_one]; exact (hr n).2⟩‖))
      atTop (𝓝 0)) :
    ∃ (u : ℕ → Circle) (A : ℕ → Multiset ℂ) (hA : ∀ k, ∀ a ∈ A k, ‖a‖ < 1),
      (∀ k, ∀ z : ball (0 : ℂ) 1,
        ‖B.val z‖ ≤ ‖(finiteBlaschkeHInfty (u k) (hA k)).val z‖) ∧
      ∀ z : ball (0 : ℂ) 1,
        Tendsto (fun k ↦ (finiteBlaschkeHInfty (u k) (hA k)).val z) atTop (𝓝 (B.val z)) := by
  let ρ : ℕ → ℝ := fun n ↦ (r n + 1) / 2
  have hρ0 : ∀ n, 0 < ρ n := fun n ↦ by dsimp [ρ]; linarith [(hr n).1]
  have hρ1 : ∀ n, ρ n < 1 := fun n ↦ by dsimp [ρ]; linarith [(hr n).2]
  choose A g hA_le hg_diff hg_ne hg_eq using fun n ↦
    exists_finite_zeros_factorization hB0 (hρ0 n) (hρ1 n)
  have hA_lt : ∀ n, ∀ a ∈ A n, ‖a‖ < 1 := fun n a ha ↦ (hA_le n a ha).trans_lt (hρ1 n)
  -- Each `g n` satisfies `‖g n z‖ ≤ 1` on `ball 0 1` by the maximum modulus principle.
  have hg_le1 : ∀ n, ∀ z ∈ ball (0 : ℂ) 1, ‖g n z‖ ≤ 1 := fun n z hz ↦ by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let η : ℝ := min (1 / 2) (ε / 2)
    have hη0 : 0 < η := lt_min (by norm_num) (by positivity)
    obtain ⟨r₀, _, hr₀_lt, hr₀⟩ := exists_radius_norm_blaschkeProduct_ge 1 (hA_lt n) hη0
    let R : ℝ := max ((‖z‖ + 1) / 2) ((r₀ + 1) / 2)
    have hR_pos : 0 < R := lt_of_lt_of_le (by linarith [norm_nonneg z]) (le_max_left _ _)
    have hz_R : ‖z‖ < R :=
      lt_of_lt_of_le (by linarith [mem_ball_zero_iff.mp hz]) (le_max_left _ _)
    have hr₀_R : r₀ < R := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    have hR_lt1 : R < 1 := max_lt (by linarith [mem_ball_zero_iff.mp hz]) (by linarith)
    have hsub : closedBall (0 : ℂ) R ⊆ ball (0 : ℂ) 1 := closedBall_subset_ball hR_lt1
    have hg_diffCl : DiffContOnCl ℂ (g n) (ball (0 : ℂ) R) :=
      ⟨(hg_diff n).mono (ball_subset_closedBall.trans hsub), by
        rw [closure_ball (0 : ℂ) hR_pos.ne']; exact (hg_diff n).continuousOn.mono hsub⟩
    have hmax := Complex.norm_le_of_forall_mem_frontier_norm_le
      (U := ball (0 : ℂ) R) isBounded_ball hg_diffCl (C := 1 / (1 - η))
      (fun w hw ↦ by
        rw [frontier_ball (0 : ℂ) hR_pos.ne'] at hw
        have hw_norm : ‖w‖ = R := mem_sphere_zero_iff_norm.mp hw
        have hw_ball : w ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (hw_norm.trans_lt hR_lt1)
        have hB_low : 1 - η ≤ ‖blaschkeProduct 1 (A n) w‖ :=
          hr₀ w hw_ball (hw_norm.symm ▸ hr₀_R.le)
        have hpos : 0 < 1 - η := by linarith [min_le_left (1 / 2 : ℝ) (ε / 2)]
        rw [le_div_iff₀ hpos]
        calc ‖g n w‖ * (1 - η) ≤ ‖g n w‖ * ‖blaschkeProduct 1 (A n) w‖ :=
              mul_le_mul_of_nonneg_left hB_low (norm_nonneg _)
          _ = ‖blaschkeProduct 1 (A n) w * g n w‖ := by rw [mul_comm, ← norm_mul]
          _ = ‖bcfZeroExtend B.val w‖ := by rw [← hg_eq n w hw_ball]
          _ ≤ 1 := (norm_bcfZeroExtend_le_norm B w).trans hB_norm)
      (by rw [closure_ball (0 : ℂ) hR_pos.ne']; exact mem_closedBall_zero_iff.mpr hz_R.le)
    refine hmax.trans ?_
    have hη_le1 : η ≤ 1 / 2 := min_le_left _ _
    have hη_le2 : η ≤ ε / 2 := min_le_right _ _
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  -- Show `‖g n 0‖ → 1` via mean value property of `log ‖g n‖` on `closedBall 0 (r n)`.
  have hg0_tendsto : Tendsto (fun n ↦ ‖g n 0‖) atTop (𝓝 1) := by
    have hneg_log_le : ∀ n,
        ENNReal.ofReal (-Real.log ‖g n 0‖) ≤
          ∫⁻ t : UnitAddCircle, ENNReal.ofReal (-Real.log ‖B.val
            ⟨(r n : ℂ) * (AddCircle.toCircle t : ℂ), by
              rw [mem_ball_zero_iff, norm_mul, Complex.norm_real,
                Real.norm_of_nonneg (hr n).1.le, Circle.norm_coe, mul_one]
              exact (hr n).2⟩‖) := by
      intro n
      have hana_g : AnalyticOnNhd ℂ (g n) (closedBall (0 : ℂ) |r n|) :=
        ((hg_diff n).analyticOnNhd isOpen_ball).mono (by
          rw [abs_of_pos (hr n).1]; exact closedBall_subset_ball (hr n).2)
      have hne_g : ∀ w ∈ closedBall (0 : ℂ) |r n|, g n w ≠ 0 := fun w hw ↦ by
        rw [abs_of_pos (hr n).1] at hw
        exact hg_ne n w (closedBall_subset_closedBall (by dsimp [ρ]; linarith [(hr n).2]) hw)
      have havg := hana_g.circleAverage_log_norm_of_ne_zero hne_g
      rw [circleAverage_eq_integral_unitAddCircle] at havg
      have hint_g : Integrable (fun t : UnitAddCircle ↦
          -Real.log ‖g n ((r n : ℂ) * (AddCircle.toCircle t : ℂ))‖) volume := by
        refine (Continuous.log ?_ ?_).neg.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
        · have hmap : Continuous fun t : UnitAddCircle ↦
              (r n : ℂ) * (AddCircle.toCircle t : ℂ) :=
            continuous_const.mul (continuous_subtypeVal.comp AddCircle.continuous_toCircle)
          exact ((hg_diff n).continuousOn.comp_continuous hmap fun t ↦ by
            rw [mem_ball_zero_iff, norm_mul, Complex.norm_real,
              Real.norm_of_nonneg (hr n).1.le, Circle.norm_coe, mul_one]
            exact (hr n).2).norm
        · intro t
          refine norm_ne_zero_iff.mpr (hg_ne n _ ?_)
          rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (hr n).1.le, Circle.norm_coe, mul_one]
          dsimp [ρ]; linarith [(hr n).2]
      have hnn_g : ∀ t : UnitAddCircle,
          0 ≤ -Real.log ‖g n ((r n : ℂ) * (AddCircle.toCircle t : ℂ))‖ := fun t ↦ by
        have hw_mem : (r n : ℂ) * (AddCircle.toCircle t : ℂ) ∈ ball (0 : ℂ) 1 := by
          rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hr n).1.le,
            Circle.norm_coe, mul_one]; exact (hr n).2
        exact neg_nonneg.mpr (Real.log_nonpos (norm_nonneg _) (hg_le1 n _ hw_mem))
      have hEq_lint : ENNReal.ofReal (-Real.log ‖g n 0‖) =
          ∫⁻ t : UnitAddCircle, ENNReal.ofReal
            (-Real.log ‖g n ((r n : ℂ) * (AddCircle.toCircle t : ℂ))‖) := by
        rw [← havg, ← integral_neg, ofReal_integral_eq_lintegral_ofReal hint_g
          (Eventually.of_forall hnn_g)]
      rw [hEq_lint]
      refine lintegral_mono_ae ?_
      have hfin_zero : ({t : UnitAddCircle |
          (r n : ℂ) * (AddCircle.toCircle t : ℂ) ∈ A n}).Finite := by
        have hsub : {t : UnitAddCircle | (r n : ℂ) * (AddCircle.toCircle t : ℂ) ∈ A n} ⊆
            (fun t : UnitAddCircle ↦ (r n : ℂ) * (AddCircle.toCircle t : ℂ)) ⁻¹'
              (A n).toFinset := fun t ht ↦ Multiset.mem_toFinset.mpr ht
        refine Set.Finite.subset ((A n).toFinset.finite_toSet.preimage ?_) hsub
        intro t₁ _ t₂ _ heq
        exact AddCircle.injective_toCircle (T := (1 : ℝ)) one_ne_zero (Subtype.ext
          (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (hr n).1.ne') heq))
      have hae_notMem : ∀ᵐ t : UnitAddCircle ∂volume,
          (r n : ℂ) * (AddCircle.toCircle t : ℂ) ∉ A n := by
        rw [ae_iff]
        simp only [not_not]
        exact volume_countable_unitAddCircle hfin_zero.countable
      filter_upwards [hae_notMem] with t ht
      let w : ℂ := (r n : ℂ) * (AddCircle.toCircle t : ℂ)
      have hw_mem : w ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hr n).1.le,
          Circle.norm_coe, mul_one]; exact (hr n).2
      have hw_cl : w ∈ closedBall (0 : ℂ) (ρ n) := by
        rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (hr n).1.le, Circle.norm_coe, mul_one]
        dsimp [ρ]; linarith [(hr n).2]
      have hBw_ne : B.val ⟨w, hw_mem⟩ ≠ 0 := by
        rw [← bcfZeroExtend_of_mem B.val hw_mem, hg_eq n w hw_mem]
        refine mul_ne_zero ?_ (hg_ne n w hw_cl)
        intro h0
        exact ht ((blaschkeProduct_eq_zero_iff 1 (isUnitDiscBlaschkeZeros_iff.mpr (hA_lt n))
          hw_mem).mp h0)
      have hBw_le : ‖B.val ⟨w, hw_mem⟩‖ ≤ ‖g n w‖ := by
        rw [← bcfZeroExtend_of_mem B.val hw_mem, hg_eq n w hw_mem, norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _)
          (norm_blaschkeProduct_le_one 1 (isUnitDiscBlaschkeZeros_iff.mpr (hA_lt n)) hw_mem)
      exact ENNReal.ofReal_le_ofReal (neg_le_neg (Real.log_le_log (norm_pos_iff.mpr hBw_ne) hBw_le))
    have hlog_to0 : Tendsto (fun n ↦ ENNReal.ofReal (-Real.log ‖g n 0‖)) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlog
        (fun _ ↦ bot_le) hneg_log_le
    have hreal_to0 : Tendsto (fun n ↦ -Real.log ‖g n 0‖) atTop (𝓝 0) := by
      have h1 := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hlog_to0
      simp only [ENNReal.toReal_zero] at h1
      refine h1.congr fun n ↦ ?_
      have hnn : 0 ≤ -Real.log ‖g n 0‖ :=
        neg_nonneg.mpr (Real.log_nonpos (norm_nonneg _) (hg_le1 n 0 (mem_ball_self zero_lt_one)))
      exact ENNReal.toReal_ofReal hnn
    have hlog_g0 : Tendsto (fun n ↦ Real.log ‖g n 0‖) atTop (𝓝 0) := by
      simpa using hreal_to0.neg
    have hexp := (Real.continuous_exp.tendsto 0).comp hlog_g0
    rw [Real.exp_zero] at hexp
    refine hexp.congr fun n ↦ ?_
    exact Real.exp_log (norm_pos_iff.mpr (hg_ne n 0 (mem_closedBall_self (hρ0 n).le)))
  -- Rotate each `g n` by a unimodular constant `u n` so `(u n)⁻¹ * g n 0 = ‖g n 0‖ > 0`.
  have hg0_pos : ∀ n, 0 < ‖g n 0‖ := fun n ↦
    norm_pos_iff.mpr (hg_ne n 0 (mem_closedBall_self (hρ0 n).le))
  let u : ℕ → Circle := fun n ↦
    ⟨g n 0 / (‖g n 0‖ : ℂ), mem_sphere_zero_iff_norm.mpr (by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (hg0_pos n).le,
        div_self (hg0_pos n).ne'])⟩
  let G : ℕ → ℂ → ℂ := fun n z ↦ ((u n : ℂ)⁻¹) * g n z
  have hG_diff : ∀ n, DifferentiableOn ℂ (G n) (ball (0 : ℂ) 1) := fun n ↦
    (differentiableOn_const _).mul (hg_diff n)
  have hG_le1 : ∀ n, ∀ z ∈ ball (0 : ℂ) 1, ‖G n z‖ ≤ 1 := fun n z hz ↦ by
    dsimp only [G]
    rw [norm_mul, norm_inv, Circle.norm_coe, inv_one, one_mul]
    exact hg_le1 n z hz
  have hG0 : ∀ n, G n 0 = (‖g n 0‖ : ℂ) := fun n ↦ by
    dsimp only [G, u]
    have hne : g n 0 ≠ 0 := hg_ne n 0 (mem_closedBall_self (hρ0 n).le)
    have hpos : (‖g n 0‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hg0_pos n).ne'
    field_simp [hne, hpos]
  obtain ⟨φ, hlim_fun, hφ_mono, hlim_diff, hlim_conv⟩ := TauCeti.montel isOpen_ball hG_diff
    (TauCeti.isLocallyBoundedOn_of_forall_norm_le fun n z hz ↦ hG_le1 n z hz)
  have hlim_le1 : ∀ z ∈ ball (0 : ℂ) 1, ‖hlim_fun z‖ ≤ 1 := fun z hz ↦
    le_of_tendsto (tendsto_norm.comp (hlim_conv.tendsto_at hz))
      (Eventually.of_forall fun n ↦ hG_le1 (φ n) z hz)
  have hlim0 : hlim_fun 0 = 1 := by
    have h1 := hlim_conv.tendsto_at (mem_ball_self zero_lt_one)
    have h2 : Tendsto (fun n ↦ G (φ n) 0) atTop (𝓝 (1 : ℂ)) := by
      simp_rw [hG0]
      exact (Complex.continuous_ofReal.tendsto 1).comp (hg0_tendsto.comp hφ_mono.tendsto_atTop)
    exact tendsto_nhds_unique h1 h2
  have hlim_one : ∀ z ∈ ball (0 : ℂ) 1, hlim_fun z = 1 := fun z hz ↦ by
    have hconst := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
      (convex_ball (0 : ℂ) 1).isPreconnected isOpen_ball hlim_diff (mem_ball_self zero_lt_one)
      (fun w hw ↦ by
        change ‖hlim_fun w‖ ≤ ‖hlim_fun 0‖
        rw [hlim0, norm_one]
        exact hlim_le1 w hw)
    have hcz := hconst hz
    rw [hlim0] at hcz
    exact hcz
  refine ⟨fun k ↦ u (φ k), fun k ↦ A (φ k), fun k a ha ↦ hA_lt (φ k) a ha,
    fun k z ↦ ?_, fun z ↦ ?_⟩
  · change ‖B.val z‖ ≤ ‖blaschkeProduct (u (φ k)) (A (φ k)) z.val‖
    have heq := hg_eq (φ k) z.val z.property
    rw [bcfZeroExtend_of_mem B.val z.property] at heq
    rw [heq, norm_mul, blaschkeProduct_def, blaschkeProduct_def, Circle.coe_one, one_mul,
      norm_mul, Circle.norm_coe, one_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (hg_le1 (φ k) z.val z.property)
  · have hmul : ∀ k, (finiteBlaschkeHInfty (u (φ k)) (fun a ha ↦ hA_lt (φ k) a ha)).val z *
        G (φ k) z.val = B.val z := fun k ↦ by
      change blaschkeProduct (u (φ k)) (A (φ k)) z.val *
        (((u (φ k) : ℂ)⁻¹) * g (φ k) z.val) = B.val z
      have heq := hg_eq (φ k) z.val z.property
      rw [bcfZeroExtend_of_mem B.val z.property] at heq
      rw [heq, blaschkeProduct_def, blaschkeProduct_def, Circle.coe_one, one_mul]
      have hu_ne : (u (φ k) : ℂ) ≠ 0 := Circle.coe_ne_zero _
      calc (u (φ k) : ℂ) * ((A (φ k)).map fun a ↦ blaschkeFactor a z.val).prod *
            ((u (φ k) : ℂ)⁻¹ * g (φ k) z.val)
          = ((u (φ k) : ℂ) * (u (φ k) : ℂ)⁻¹) *
              (((A (φ k)).map fun a ↦ blaschkeFactor a z.val).prod * g (φ k) z.val) := by ring
        _ = ((A (φ k)).map fun a ↦ blaschkeFactor a z.val).prod * g (φ k) z.val := by
            rw [mul_inv_cancel₀ hu_ne, one_mul]
    have hGz : Tendsto (fun k ↦ G (φ k) z.val) atTop (𝓝 1) := by
      rw [← hlim_one z.val z.property]
      exact hlim_conv.tendsto_at z.property
    have hdiv : Tendsto (fun k ↦ B.val z / G (φ k) z.val) atTop (𝓝 (B.val z / 1)) :=
      tendsto_const_nhds.div hGz one_ne_zero
    rw [div_one] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [hGz.eventually (isOpen_ne.mem_nhds one_ne_zero)] with k hGk_ne
    exact (eq_div_of_mul_eq hGk_ne (hmul k)).symm

end FrostmanApprox

/-! ### 5. Full reduction chain to simple finite Blaschke pairs -/

section OuterReduction

private lemma exists_unit_of_norm_sub_one_le_half {x : HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hx : ‖x - 1‖ ≤ 1 / 2) :
    ∃ u : (HInftyBanachAlg (ball (0 : ℂ) 1))ˣ,
      (u : HInftyBanachAlg (ball (0 : ℂ) 1)) = x ∧
      ‖(u : HInftyBanachAlg (ball (0 : ℂ) 1))‖ ≤ 3 / 2 ∧
      ‖((u⁻¹ : (HInftyBanachAlg (ball (0 : ℂ) 1))ˣ) :
        HInftyBanachAlg (ball (0 : ℂ) 1))‖ ≤ 2 := by
  have hlow : ∀ z : ball (0 : ℂ) 1, (1 / 2 : ℝ) ≤ ‖x.val z‖ := fun z ↦ by
    have h1 : ‖x.val z - 1‖ ≤ 1 / 2 := by
      have h2 := BoundedContinuousFunction.norm_coe_le_norm (x - 1).val z
      exact h2.trans hx
    have h3 := norm_sub_norm_le (1 : ℂ) (x.val z)
    rw [norm_one, norm_sub_rev] at h3
    linarith
  obtain ⟨u, hu⟩ := (isUnit_hInftyBanachAlg_iff_exists_pos_lower_bound x).mpr
    ⟨1 / 2, by norm_num, hlow⟩
  refine ⟨u, hu, ?_, ?_⟩
  · rw [hu]
    calc ‖x‖ = ‖(x - 1) + 1‖ := by ring_nf
      _ ≤ ‖x - 1‖ + ‖(1 : HInftyBanachAlg (ball (0 : ℂ) 1))‖ := norm_add_le _ _
      _ ≤ 1 / 2 + 1 := by rw [norm_one_hInftyBanachAlg_ball]; linarith
      _ = 3 / 2 := by norm_num
  · refine (BoundedContinuousFunction.norm_le (by norm_num)).mpr fun z ↦ ?_
    let ui : HInftyBanachAlg (ball (0 : ℂ) 1) := ↑u⁻¹
    have hmul : x.val z * ui.val z = 1 :=
      congrArg (fun y : HInftyBanachAlg (ball (0 : ℂ) 1) ↦ y.val z)
        (show x * ui = 1 by rw [← hu]; exact u.mul_inv)
    have hnm : ‖x.val z‖ * ‖ui.val z‖ = 1 := by rw [← norm_mul, hmul, norm_one]
    have hinv : ‖ui.val z‖ = ‖x.val z‖⁻¹ := eq_inv_of_mul_eq_one_right hnm
    change ‖ui.val z‖ ≤ 2
    rw [hinv]
    have := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) (hlow z)
    linarith

private lemma treil_stepA_finiteBlaschke
    (hcore : ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 1 ≤ C ∧
      ∀ (u₁ u₂ : Circle) (A₁ : Multiset ℂ) (A₂ : Finset ℂ),
        (∀ a ∈ A₁, ‖a‖ < 1) → ∀ (hA₂ : ∀ a ∈ A₂, ‖a‖ < 1),
        (∀ z ∈ ball (0 : ℂ) 1,
          δ ≤ ‖blaschkeProduct u₁ A₁ z‖ + ‖blaschkeProduct u₂ A₂.val z‖) →
        ∃ G : HInftyBanachAlg (ball (0 : ℂ) 1),
          ‖G‖ ≤ C ∧
          (∀ z : ball (0 : ℂ) 1, C⁻¹ ≤ ‖G.val z‖) ∧
          ∀ (a : ℂ) (ha : a ∈ A₂),
            G.val ⟨a, mem_ball_zero_iff.mpr (hA₂ a ha)⟩ = blaschkeProduct u₁ A₁ a)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ (u₁ : Circle) (A₁ : Multiset ℂ) (hA₁ : ∀ a ∈ A₁, ‖a‖ < 1)
        (f₂ : HInftyBanachAlg (ball (0 : ℂ) 1)),
        ‖f₂‖ ≤ 1 →
        (∀ z : ball (0 : ℂ) 1,
          δ ≤ ‖(finiteBlaschkeHInfty u₁ hA₁).val z‖ + ‖f₂.val z‖) →
        Ring.HasBoundedUnitBezoutSolution C (finiteBlaschkeHInfty u₁ hA₁) f₂ := by
  let δ₀ : ℝ := min δ 1
  have hδ₀_pos : 0 < δ₀ := lt_min hδ zero_lt_one
  have hδ₀_le1 : δ₀ ≤ 1 := min_le_right _ _
  have hδ₀_leδ : δ₀ ≤ δ := min_le_left _ _
  obtain ⟨C₀, hC₀, hC₀_core⟩ := hcore (δ₀ / 2) (by positivity)
  refine ⟨C₀ * (C₀ + 1), by nlinarith, fun u₁ A₁ hA₁ f₂ hf₂ hlow ↦ ?_⟩
  obtain ⟨r₀, hr₀_pos, hr₀_lt1, hr₀⟩ :=
    exists_radius_norm_blaschkeProduct_ge u₁ hA₁ (ε := 1 / 2) (by norm_num)
  let R : ℕ → ℝ := fun n ↦ max r₀ (1 - 1 / ((n : ℝ) + 2))
  let εs : ℕ → ℝ := fun n ↦ min (δ₀ / 2) (1 / ((n : ℝ) + 2))
  have hR0 : ∀ n, 0 ≤ R n := fun n ↦ hr₀_pos.le.trans (le_max_left _ _)
  have hR1 : ∀ n, R n < 1 := fun n ↦ max_lt hr₀_lt1 (by
    have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    linarith [div_pos one_pos hpos])
  have hεs_pos : ∀ n, 0 < εs n := fun n ↦ lt_min (by positivity) (by positivity)
  choose u₂ A₂ hA₂ happrox using fun n ↦
    exists_simpleFiniteBlaschke_approx f₂ hf₂ (hR0 n) (hR1 n) (hεs_pos n)
  let F₂ : ℕ → HInftyBanachAlg (ball (0 : ℂ) 1) :=
    fun n ↦ finiteBlaschkeHInfty (u₂ n) (fun a ha ↦ hA₂ n a (Finset.mem_val.mp ha))
  have hF₂_lim :
      ∀ z : ball (0 : ℂ) 1, Tendsto (fun n ↦ (F₂ n).val z) atTop (𝓝 (f₂.val z)) := by
    intro z
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hz1 : ‖z.val‖ < 1 := mem_ball_zero_iff.mp z.property
    obtain ⟨N₁, hN₁⟩ := exists_nat_gt ((1 - ‖z.val‖)⁻¹)
    obtain ⟨N₂, hN₂⟩ := exists_nat_gt ε⁻¹
    refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
    have h1 : 1 - 1 / ((n : ℝ) + 2) ≥ ‖z.val‖ := by
      have hn1 : (N₁ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr ((le_max_left _ _).trans hn)
      have hpos : 0 < 1 - ‖z.val‖ := sub_pos.mpr hz1
      have hgt : (1 - ‖z.val‖)⁻¹ < (n : ℝ) + 2 := by linarith
      have hinv : 1 / ((n : ℝ) + 2) < 1 - ‖z.val‖ := by
        rw [one_div]; exact (inv_lt_comm₀ hpos (by positivity)).mp hgt
      linarith
    have hz_mem : z.val ∈ closedBall (0 : ℂ) (R n) := by
      rw [mem_closedBall_zero_iff]
      exact h1.trans (le_max_right _ _)
    have hdist := happrox n z.val hz_mem
    rw [dist_eq_norm]
    change ‖blaschkeProduct (u₂ n) (A₂ n).val z.val - f₂.val z‖ < ε
    have hε_le : εs n < ε := by
      have hn2 : (N₂ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr ((le_max_right _ _).trans hn)
      have hgt : ε⁻¹ < (n : ℝ) + 2 := by linarith
      have hinv : 1 / ((n : ℝ) + 2) < ε := by
        rw [one_div]; exact (inv_lt_comm₀ hε (by positivity)).mp hgt
      exact (min_le_right _ _).trans_lt hinv
    exact hdist.trans hε_le
  have hsol : ∀ n, Ring.HasBoundedUnitBezoutSolution (C₀ * (C₀ + 1))
      (finiteBlaschkeHInfty u₁ hA₁) (F₂ n) := by
    intro n
    have hpair : ∀ z ∈ ball (0 : ℂ) 1, δ₀ / 2 ≤
        ‖blaschkeProduct u₁ A₁ z‖ + ‖blaschkeProduct (u₂ n) (A₂ n).val z‖ := by
      intro z hz
      by_cases hzr : r₀ ≤ ‖z‖
      · have hB1 := hr₀ z hz hzr
        linarith [norm_nonneg (blaschkeProduct (u₂ n) (A₂ n).val z)]
      · push Not at hzr
        have hzR : z ∈ closedBall (0 : ℂ) (R n) := by
          rw [mem_closedBall_zero_iff]; exact hzr.le.trans (le_max_left _ _)
        have hclose :
            ‖blaschkeProduct (u₂ n) (A₂ n).val z - f₂.val ⟨z, hz⟩‖ < δ₀ / 2 :=
          (happrox n z hzR).trans_le (min_le_left _ _)
        have htri :=
          norm_sub_norm_le (f₂.val ⟨z, hz⟩) (blaschkeProduct (u₂ n) (A₂ n).val z)
        rw [norm_sub_rev] at htri
        have hlz := hlow ⟨z, hz⟩
        rw [coe_finiteBlaschkeHInfty_apply] at hlz
        linarith
    obtain ⟨G, hG_norm, hG_low, hG_interp⟩ :=
      hC₀_core u₁ (u₂ n) A₁ (A₂ n) hA₁ (hA₂ n) hpair
    exact hasBoundedUnitBezoutSolution_of_finiteBlaschke_interp
      hC₀ u₁ (u₂ n) hA₁ (hA₂ n) hG_norm hG_low hG_interp
  exact hasBoundedUnitBezoutSolution_of_tendsto_pointwise (by nlinarith)
    (fun _ ↦ tendsto_const_nhds) hF₂_lim hsol

private lemma treil_stepB_inner
    (hstepA : ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 1 ≤ C ∧
      ∀ (u₁ : Circle) (A₁ : Multiset ℂ) (hA₁ : ∀ a ∈ A₁, ‖a‖ < 1)
        (f₂ : HInftyBanachAlg (ball (0 : ℂ) 1)),
        ‖f₂‖ ≤ 1 →
        (∀ z : ball (0 : ℂ) 1,
          δ ≤ ‖(finiteBlaschkeHInfty u₁ hA₁).val z‖ + ‖f₂.val z‖) →
        Ring.HasBoundedUnitBezoutSolution C (finiteBlaschkeHInfty u₁ hA₁) f₂)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ (Θ f₂ : HInftyBanachAlg (ball (0 : ℂ) 1)),
        IsInnerElement Θ → ‖f₂‖ ≤ 1 →
        (∀ z : ball (0 : ℂ) 1, δ ≤ ‖Θ.val z‖ + ‖f₂.val z‖) →
        Ring.HasBoundedUnitBezoutSolution C Θ f₂ := by
  let δ₀ : ℝ := min δ 1
  have hδ₀_pos : 0 < δ₀ := lt_min hδ zero_lt_one
  have hδ₀_le1 : δ₀ ≤ 1 := min_le_right _ _
  have hδ₀_leδ : δ₀ ≤ δ := min_le_left _ _
  obtain ⟨C_A, hC_A, hC_A_sol⟩ := hstepA (δ₀ / 2) (by positivity)
  refine ⟨2 * C_A, by linarith, fun Θ f₂ hΘ hf₂ hlow ↦ ?_⟩
  let η : ℝ := min (δ₀ / 8) (1 / (8 * C_A))
  have hη0 : 0 < η := lt_min (by positivity) (by positivity)
  have hη1 : η < 1 := (min_le_left _ _).trans_lt (by linarith)
  obtain ⟨w, r, hr, hw_lt, hΘw0, hr_lim, hlog_lim⟩ :=
    exists_frostmanShift_log_tendsto_zero hΘ hη0 hη1
  let Θw := frostmanShift w Θ hΘ.1
  have hΘw_norm : ‖Θw‖ ≤ 1 := norm_frostmanShift_le_one w Θ hΘ.1
  have hw_lt_half : ‖w.val‖ < 1 / 2 := hw_lt.trans_le ((min_le_left _ _).trans (by linarith))
  have hdiff_le : ‖Θ - Θw‖ ≤ 4 * η := by
    have h1 := norm_sub_frostmanShift_le w Θ hΘ.1
    have hden : (1 / 2 : ℝ) ≤ 1 - ‖w.val‖ := by linarith
    calc ‖Θ - Θw‖ ≤ 2 * ‖w.val‖ / (1 - ‖w.val‖) := h1
      _ ≤ 2 * η / (1 / 2) := by gcongr
      _ = 4 * η := by ring
  have hdiff_δ : ‖Θ - Θw‖ ≤ δ₀ / 2 := by
    have h1 : η ≤ δ₀ / 8 := min_le_left _ _
    linarith
  have hdiff_C : ‖Θ - Θw‖ * C_A ≤ 1 / 2 := by
    have h1 : η ≤ 1 / (8 * C_A) := min_le_right _ _
    have hpos : 0 < C_A := by linarith
    calc ‖Θ - Θw‖ * C_A ≤ (4 * η) * C_A := by gcongr
      _ ≤ (4 * (1 / (8 * C_A))) * C_A := by gcongr
      _ = 1 / 2 := by field_simp [hpos.ne']; ring
  obtain ⟨u, A, hA, hB_ge, hB_lim⟩ :=
    exists_finiteBlaschke_ge_tendsto_pointwise hΘw_norm hΘw0 hr hr_lim hlog_lim
  have hsol_k : ∀ k, Ring.HasBoundedUnitBezoutSolution C_A
      (finiteBlaschkeHInfty (u k) (hA k)) f₂ := fun k ↦ by
    refine hC_A_sol (u k) (A k) (hA k) f₂ hf₂ fun z ↦ ?_
    have h1 : ‖Θ.val z - Θw.val z‖ ≤ δ₀ / 2 :=
      (BoundedContinuousFunction.norm_coe_le_norm (Θ - Θw).val z).trans hdiff_δ
    have h2 := norm_sub_norm_le (Θ.val z) (Θw.val z)
    have h3 := hB_ge k z
    have h4 := hlow z
    linarith
  have hsol_Θw : Ring.HasBoundedUnitBezoutSolution C_A Θw f₂ :=
    hasBoundedUnitBezoutSolution_of_tendsto_pointwise (by linarith) hB_lim
      (fun _ ↦ tendsto_const_nhds) hsol_k
  obtain ⟨g₁, g₂, hg₁, hg₁_inv, hg₂, hbez⟩ :=
    Ring.hasBoundedUnitBezoutSolution_iff.mp hsol_Θw
  let x : HInftyBanachAlg (ball (0 : ℂ) 1) := Θ * ↑g₁ + f₂ * g₂
  have hx_sub : x - 1 = (Θ - Θw) * ↑g₁ := by
    dsimp only [x]
    have h1 : Θw * ↑g₁ + f₂ * g₂ = 1 := hbez
    calc Θ * ↑g₁ + f₂ * g₂ - 1
        = Θ * ↑g₁ + f₂ * g₂ - (Θw * ↑g₁ + f₂ * g₂) := by rw [h1]
      _ = (Θ - Θw) * ↑g₁ := by ring
  have hx_norm : ‖x - 1‖ ≤ 1 / 2 := by
    rw [hx_sub]
    calc ‖(Θ - Θw) * ↑g₁‖
        ≤ ‖Θ - Θw‖ * ‖(g₁ : HInftyBanachAlg (ball (0 : ℂ) 1))‖ := norm_mul_le _ _
      _ ≤ ‖Θ - Θw‖ * C_A := by gcongr
      _ ≤ 1 / 2 := hdiff_C
  obtain ⟨u_x, hux_eq, hux_norm, hux_inv⟩ := exists_unit_of_norm_sub_one_le_half hx_norm
  rw [Ring.hasBoundedUnitBezoutSolution_iff]
  let uxi : HInftyBanachAlg (ball (0 : ℂ) 1) := ↑u_x⁻¹
  refine ⟨u_x⁻¹ * g₁, uxi * g₂, ?_, ?_, ?_, ?_⟩
  · calc ‖((u_x⁻¹ * g₁ : (HInftyBanachAlg (ball (0 : ℂ) 1))ˣ) :
            HInftyBanachAlg (ball (0 : ℂ) 1))‖
        = ‖uxi * ↑g₁‖ := rfl
      _ ≤ ‖uxi‖ * ‖(g₁ : HInftyBanachAlg (ball (0 : ℂ) 1))‖ := norm_mul_le _ _
      _ ≤ 2 * C_A := mul_le_mul hux_inv hg₁ (norm_nonneg _) (by norm_num)
  · calc ‖(((u_x⁻¹ * g₁)⁻¹ : (HInftyBanachAlg (ball (0 : ℂ) 1))ˣ) :
            HInftyBanachAlg (ball (0 : ℂ) 1))‖
        = ‖(↑g₁⁻¹ : HInftyBanachAlg (ball (0 : ℂ) 1)) * ↑u_x‖ := by
          simp [mul_inv_rev]
      _ ≤ ‖(↑g₁⁻¹ : HInftyBanachAlg (ball (0 : ℂ) 1))‖ *
          ‖(u_x : HInftyBanachAlg (ball (0 : ℂ) 1))‖ := norm_mul_le _ _
      _ ≤ C_A * (3 / 2) := mul_le_mul hg₁_inv hux_norm (norm_nonneg _) (by linarith)
      _ ≤ 2 * C_A := by linarith
  · calc ‖uxi * g₂‖ ≤ ‖uxi‖ * ‖g₂‖ := norm_mul_le _ _
      _ ≤ 2 * C_A := mul_le_mul hux_inv hg₂ (norm_nonneg _) (by norm_num)
  · have hmul : Θ * (uxi * ↑g₁) + f₂ * (uxi * g₂) = uxi * x := by
      dsimp only [x]; ring
    change Θ * (uxi * ↑g₁) + f₂ * (uxi * g₂) = 1
    rw [hmul, ← hux_eq]
    exact u_x.inv_mul

private lemma treil_outer_perturbation_bd {δ₀ : ℝ} (hδ₀_pos : 0 < δ₀)
    (hδ₀_le1 : δ₀ ≤ 1) {f₁ f₂ : HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hf₁ : ‖f₁‖ ≤ 1) (hf₂ : ‖f₂‖ ≤ 1)
    (hlow : ∀ z : ball (0 : ℂ) 1, δ₀ ≤ ‖f₁.val z‖ + ‖f₂.val z‖) :
    ∃ h₀ : HInftyBanachAlg (ball (0 : ℂ) 1),
      ‖h₀‖ ≤ 4 / δ₀ ∧
      ∀ᵐ t : UnitAddCircle ∂volume,
        δ₀ / 4 ≤ ‖radialBoundaryValue (f₁ + f₂ * h₀) t‖ ∧
          ‖radialBoundaryValue (f₁ + f₂ * h₀) t‖ ≤ 5 / δ₀ := by
  let g_fn : ℝ → ℝ := fun x ↦
    if x < δ₀ / 2 then Real.log (4 / δ₀) else Real.log (δ₀ / 4)
  let u_fn : UnitAddCircle → ℝ := fun t ↦ g_fn ‖radialBoundaryValue f₁ t‖
  have hu_int : Integrable u_fn volume := by
    have hmeas_norm :
        AEMeasurable (fun t : UnitAddCircle ↦ ‖radialBoundaryValue f₁ t‖) volume :=
      (integrable_radialBoundaryValue f₁).aestronglyMeasurable.norm.aemeasurable
    have hg_meas : Measurable g_fn :=
      Measurable.ite measurableSet_Iio measurable_const measurable_const
    have hmeas_u : AEStronglyMeasurable u_fn volume :=
      (hg_meas.comp_aemeasurable hmeas_norm).aestronglyMeasurable
    refine Integrable.of_bound hmeas_u (max |Real.log (4 / δ₀)| |Real.log (δ₀ / 4)|)
      (Eventually.of_forall fun t ↦ ?_)
    dsimp only [u_fn, g_fn]
    split_ifs
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hu_le : ∀ᵐ t : UnitAddCircle ∂volume, u_fn t ≤ Real.log (4 / δ₀) :=
    Eventually.of_forall fun t ↦ by
      dsimp only [u_fn, g_fn]
      split_ifs
      · exact le_rfl
      · exact Real.log_le_log (by positivity) (by
          rw [div_le_div_iff₀ (by norm_num) hδ₀_pos]; nlinarith)
  obtain ⟨h₀, hh₀_norm, hh₀_bd, _⟩ := exists_outer_exp_radialBoundaryValue_eq hu_int hu_le
  rw [Real.exp_log (by positivity)] at hh₀_norm
  refine ⟨h₀, hh₀_norm, ?_⟩
  let f₁_tilde : HInftyBanachAlg (ball (0 : ℂ) 1) := f₁ + f₂ * h₀
  filter_upwards [fatouRadialLimitProperty f₁, fatouRadialLimitProperty f₂,
    fatouRadialLimitProperty h₀, hh₀_bd]
    with t ⟨L₁, hL₁⟩ ⟨L₂, hL₂⟩ ⟨L₀, hL₀⟩ hh0_eq
  have hft_eq : radialBoundaryValue f₁_tilde t =
      radialBoundaryValue f₁ t + radialBoundaryValue f₂ t * radialBoundaryValue h₀ t := by
    rw [(hL₁.add (hL₂.mul hL₀)).radialBoundaryValue_eq, hL₁.radialBoundaryValue_eq,
      hL₂.radialBoundaryValue_eq, hL₀.radialBoundaryValue_eq]
  have hbd_sum : δ₀ ≤ ‖radialBoundaryValue f₁ t‖ + ‖radialBoundaryValue f₂ t‖ := by
    rw [hL₁.radialBoundaryValue_eq, hL₂.radialBoundaryValue_eq]
    have hlim_sum := (tendsto_norm.comp (hasRadialBoundaryLimitAt_iff.mp hL₁)).add
      (tendsto_norm.comp (hasRadialBoundaryLimitAt_iff.mp hL₂))
    refine ge_of_tendsto hlim_sum ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r ⟨hr0, hr1⟩
    have hz : (r : ℂ) * (AddCircle.toCircle t : ℂ) ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le,
        Circle.norm_coe, mul_one]; exact hr1
    dsimp only [Function.comp_apply]
    rw [bcfZeroExtend_of_mem _ hz, bcfZeroExtend_of_mem _ hz]
    exact hlow ⟨_, hz⟩
  have hf1_le1 : ‖radialBoundaryValue f₁ t‖ ≤ 1 :=
    (norm_radialBoundaryValue_le_norm f₁ t).trans hf₁
  have hf2_le1 : ‖radialBoundaryValue f₂ t‖ ≤ 1 :=
    (norm_radialBoundaryValue_le_norm f₂ t).trans hf₂
  change δ₀ / 4 ≤ ‖radialBoundaryValue f₁_tilde t‖ ∧
    ‖radialBoundaryValue f₁_tilde t‖ ≤ 5 / δ₀
  rw [hft_eq]
  by_cases hlt : ‖radialBoundaryValue f₁ t‖ < δ₀ / 2
  · have hh0_val : ‖radialBoundaryValue h₀ t‖ = 4 / δ₀ := by
      rw [hh0_eq]; dsimp only [u_fn, g_fn]; simp only [hlt, ↓reduceIte]
      exact Real.exp_log (by positivity)
    have hf2_ge : δ₀ / 2 ≤ ‖radialBoundaryValue f₂ t‖ := by linarith
    have hprod_ge : 2 ≤ ‖radialBoundaryValue f₂ t * radialBoundaryValue h₀ t‖ := by
      rw [norm_mul, hh0_val]
      calc (2 : ℝ) = (δ₀ / 2) * (4 / δ₀) := by field_simp [hδ₀_pos.ne']; ring
        _ ≤ ‖radialBoundaryValue f₂ t‖ * (4 / δ₀) := by gcongr
    have hprod_le :
        ‖radialBoundaryValue f₂ t * radialBoundaryValue h₀ t‖ ≤ 4 / δ₀ := by
      rw [norm_mul, hh0_val]
      exact mul_le_of_le_one_left (by positivity) hf2_le1
    have htri1 := norm_sub_norm_le (radialBoundaryValue f₂ t * radialBoundaryValue h₀ t)
      (-radialBoundaryValue f₁ t)
    rw [sub_neg_eq_add, add_comm, norm_neg] at htri1
    have htri2 := norm_add_le (radialBoundaryValue f₁ t)
      (radialBoundaryValue f₂ t * radialBoundaryValue h₀ t)
    have h5 : 1 + 4 / δ₀ ≤ 5 / δ₀ := by
      have : 1 ≤ 1 / δ₀ := (one_le_div hδ₀_pos).mpr hδ₀_le1
      linarith [show 1 / δ₀ + 4 / δ₀ = 5 / δ₀ by ring]
    exact ⟨by linarith, by linarith⟩
  · push Not at hlt
    have hh0_val : ‖radialBoundaryValue h₀ t‖ = δ₀ / 4 := by
      rw [hh0_eq]; dsimp only [u_fn, g_fn]; simp only [not_lt.mpr hlt, ↓reduceIte]
      exact Real.exp_log (by positivity)
    have hprod_le :
        ‖radialBoundaryValue f₂ t * radialBoundaryValue h₀ t‖ ≤ δ₀ / 4 := by
      rw [norm_mul, hh0_val]
      exact mul_le_of_le_one_left (by positivity) hf2_le1
    have htri1 := norm_sub_norm_le (radialBoundaryValue f₁ t)
      (-(radialBoundaryValue f₂ t * radialBoundaryValue h₀ t))
    rw [sub_neg_eq_add, norm_neg] at htri1
    have htri2 := norm_add_le (radialBoundaryValue f₁ t)
      (radialBoundaryValue f₂ t * radialBoundaryValue h₀ t)
    have h5 : 1 + δ₀ / 4 ≤ 5 / δ₀ := by
      have : 1 ≤ 1 / δ₀ := (one_le_div hδ₀_pos).mpr hδ₀_le1
      have : δ₀ / 4 ≤ 4 / δ₀ := by
        rw [div_le_div_iff₀ (by norm_num) hδ₀_pos]; nlinarith
      linarith [show 1 / δ₀ + 4 / δ₀ = 5 / δ₀ by ring]
    exact ⟨by linarith, by linarith⟩

private lemma treil_outer_perturbation {δ₀ : ℝ} (hδ₀_pos : 0 < δ₀)
    (hδ₀_le1 : δ₀ ≤ 1) {f₁ f₂ : HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hf₁ : ‖f₁‖ ≤ 1) (hf₂ : ‖f₂‖ ≤ 1)
    (hlow : ∀ z : ball (0 : ℂ) 1, δ₀ ≤ ‖f₁.val z‖ + ‖f₂.val z‖) :
    ∃ (h₀ Θ : HInftyBanachAlg (ball (0 : ℂ) 1))
      (U₁ : (HInftyBanachAlg (ball (0 : ℂ) 1))ˣ),
      ‖h₀‖ ≤ 4 / δ₀ ∧
      IsInnerElement Θ ∧
      f₁ + f₂ * h₀ = Θ * ↑U₁ ∧
      ‖(U₁ : HInftyBanachAlg (ball (0 : ℂ) 1))‖ ≤ 5 / δ₀ ∧
      ‖((U₁⁻¹ : (HInftyBanachAlg (ball (0 : ℂ) 1))ˣ) :
        HInftyBanachAlg (ball (0 : ℂ) 1))‖ ≤ 4 / δ₀ ∧
      ∀ z : ball (0 : ℂ) 1, δ₀ ^ 2 / 5 ≤ ‖Θ.val z‖ + ‖f₂.val z‖ := by
  obtain ⟨h₀, hh₀_norm, hf₁t_bd⟩ :=
    treil_outer_perturbation_bd hδ₀_pos hδ₀_le1 hf₁ hf₂ hlow
  let f₁_tilde : HInftyBanachAlg (ball (0 : ℂ) 1) := f₁ + f₂ * h₀
  have hf₁t_ne : f₁_tilde ≠ 0 := by
    intro h0
    obtain ⟨t, ht_low, _⟩ := hf₁t_bd.exists
    rw [show f₁ + f₂ * h₀ = 0 from h0, radialBoundaryValue_zero, norm_zero] at ht_low
    linarith
  obtain ⟨Θ, O₁, hΘ, hO₁_outer, hfac⟩ := exists_inner_outer_mul_eq hf₁t_ne
  have hO₁_bd : ∀ᵐ t : UnitAddCircle ∂volume,
      δ₀ / 4 ≤ ‖radialBoundaryValue O₁ t‖ ∧
        ‖radialBoundaryValue O₁ t‖ ≤ 5 / δ₀ := by
    filter_upwards [hf₁t_bd, (isInnerElement_iff.mp hΘ).2, fatouRadialLimitProperty O₁]
      with t ht ⟨LΘ, hLΘ, hLΘ_norm⟩ ⟨LO, hLO⟩
    have hmul_eq : radialBoundaryValue (Θ * O₁) t =
        radialBoundaryValue Θ t * radialBoundaryValue O₁ t := by
      rw [(hLΘ.mul hLO).radialBoundaryValue_eq, hLΘ.radialBoundaryValue_eq,
        hLO.radialBoundaryValue_eq]
    rw [show f₁ + f₂ * h₀ = Θ * O₁ from hfac, hmul_eq, norm_mul,
      hLΘ.radialBoundaryValue_eq, hLΘ_norm, one_mul] at ht
    exact ht
  obtain ⟨U₁, hU₁⟩ := isUnit_of_isOuterElement_of_ae_le_norm hO₁_outer (by positivity)
    (hO₁_bd.mono fun _ h ↦ h.1)
  have hU₁_norm : ‖(U₁ : HInftyBanachAlg (ball (0 : ℂ) 1))‖ ≤ 5 / δ₀ := by
    rw [hU₁]
    exact norm_hInfty_le_of_ae_norm_radialBoundaryValue_le (by positivity)
      (hO₁_bd.mono fun _ h ↦ h.2)
  have hU₁_inv_norm : ‖((U₁⁻¹ : (HInftyBanachAlg (ball (0 : ℂ) 1))ˣ) :
      HInftyBanachAlg (ball (0 : ℂ) 1))‖ ≤ 4 / δ₀ := by
    refine norm_hInfty_le_of_ae_norm_radialBoundaryValue_le (by positivity) ?_
    filter_upwards [hO₁_bd, fatouRadialLimitProperty O₁,
      fatouRadialLimitProperty (↑U₁⁻¹ : HInftyBanachAlg (ball (0 : ℂ) 1))]
      with t ht ⟨LO, hLO⟩ ⟨Linv, hLinv⟩
    have h1 : O₁ * (↑U₁⁻¹ : HInftyBanachAlg (ball (0 : ℂ) 1)) = 1 := by
      rw [← hU₁]; exact U₁.mul_inv
    have hprod_one : radialBoundaryValue O₁ t *
        radialBoundaryValue (↑U₁⁻¹ : HInftyBanachAlg (ball (0 : ℂ) 1)) t = 1 := by
      have hm := (hLO.mul hLinv).radialBoundaryValue_eq
      rw [h1, radialBoundaryValue_one, ← hLO.radialBoundaryValue_eq,
        ← hLinv.radialBoundaryValue_eq] at hm
      exact hm.symm
    have hnm : ‖radialBoundaryValue O₁ t‖ *
        ‖radialBoundaryValue (↑U₁⁻¹ : HInftyBanachAlg (ball (0 : ℂ) 1)) t‖ = 1 := by
      rw [← norm_mul, hprod_one, norm_one]
    rw [eq_inv_of_mul_eq_one_right hnm]
    calc ‖radialBoundaryValue O₁ t‖⁻¹ ≤ (δ₀ / 4)⁻¹ :=
          inv_anti₀ (by positivity) ht.1
      _ = 4 / δ₀ := by field_simp [hδ₀_pos.ne']
  refine ⟨h₀, Θ, U₁, hh₀_norm, hΘ, hU₁ ▸ hfac, hU₁_norm, hU₁_inv_norm, ?_⟩
  intro z
  have hf1_eq : f₁.val z = Θ.val z * O₁.val z - f₂.val z * h₀.val z :=
    congrArg (fun y : HInftyBanachAlg (ball (0 : ℂ) 1) ↦ y.val z) (eq_sub_of_add_eq hfac)
  have hO1_le : ‖O₁.val z‖ ≤ 5 / δ₀ :=
    (BoundedContinuousFunction.norm_coe_le_norm O₁.val z).trans (hU₁ ▸ hU₁_norm)
  have hh0_le : ‖h₀.val z‖ ≤ 4 / δ₀ :=
    (BoundedContinuousFunction.norm_coe_le_norm h₀.val z).trans hh₀_norm
  have hbound : δ₀ ≤ (5 / δ₀) * (‖Θ.val z‖ + ‖f₂.val z‖) := by
    calc δ₀ ≤ ‖f₁.val z‖ + ‖f₂.val z‖ := hlow z
      _ = ‖Θ.val z * O₁.val z - f₂.val z * h₀.val z‖ + ‖f₂.val z‖ := by rw [hf1_eq]
      _ ≤ (‖Θ.val z * O₁.val z‖ + ‖f₂.val z * h₀.val z‖) + ‖f₂.val z‖ := by
          gcongr; exact norm_sub_le _ _
      _ = ‖Θ.val z‖ * ‖O₁.val z‖ + ‖f₂.val z‖ * (‖h₀.val z‖ + 1) := by
          rw [norm_mul, norm_mul]; ring
      _ ≤ ‖Θ.val z‖ * (5 / δ₀) + ‖f₂.val z‖ * (4 / δ₀ + 1) := by gcongr
      _ ≤ ‖Θ.val z‖ * (5 / δ₀) + ‖f₂.val z‖ * (5 / δ₀) := by
          have h1 : 4 / δ₀ + 1 ≤ 5 / δ₀ := by
            have : 1 ≤ 1 / δ₀ := (one_le_div hδ₀_pos).mpr hδ₀_le1
            linarith [show 4 / δ₀ + 1 / δ₀ = 5 / δ₀ by ring]
          gcongr
      _ = (5 / δ₀) * (‖Θ.val z‖ + ‖f₂.val z‖) := by ring
  rw [div_le_iff₀ (by norm_num)]
  have hmul := mul_le_mul_of_nonneg_left hbound hδ₀_pos.le
  have hcancel :
      δ₀ * (5 / δ₀ * (‖Θ.val z‖ + ‖f₂.val z‖)) =
        5 * (‖Θ.val z‖ + ‖f₂.val z‖) := by
    field_simp [hδ₀_pos.ne']
  linarith [hcancel]

/-- **Full reduction of Treil's stable-rank theorem to simple finite Blaschke interpolation**:
if for every $\delta > 0$ there is $C \ge 1$ such that every pair of finite Blaschke products
$(B_1, B_2)$ (with $B_2$ having simple zeros $A_2$) satisfying $|B_1| + |B_2| \ge \delta$ on
$B(0, 1)$ admits a $C$-bounded invertible holomorphic interpolant $G$ agreeing with $B_1$ on $A_2$,
then `Complex.TreilStableRankTheorem` holds unconditionally. -/
theorem treilStableRankTheorem_of_finiteBlaschke
    (hcore : ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 1 ≤ C ∧
      ∀ (u₁ u₂ : Circle) (A₁ : Multiset ℂ) (A₂ : Finset ℂ),
        (∀ a ∈ A₁, ‖a‖ < 1) → ∀ (hA₂ : ∀ a ∈ A₂, ‖a‖ < 1),
        (∀ z ∈ ball (0 : ℂ) 1,
          δ ≤ ‖blaschkeProduct u₁ A₁ z‖ + ‖blaschkeProduct u₂ A₂.val z‖) →
        ∃ G : HInftyBanachAlg (ball (0 : ℂ) 1),
          ‖G‖ ≤ C ∧
          (∀ z : ball (0 : ℂ) 1, C⁻¹ ≤ ‖G.val z‖) ∧
          ∀ (a : ℂ) (ha : a ∈ A₂),
            G.val ⟨a, mem_ball_zero_iff.mpr (hA₂ a ha)⟩ = blaschkeProduct u₁ A₁ a) :
    TreilStableRankTheorem := by
  rw [treilStableRankTheorem_iff_forall_le]
  intro δ hδ
  let δ₀ : ℝ := min δ 1
  have hδ₀_pos : 0 < δ₀ := lt_min hδ zero_lt_one
  have hδ₀_le1 : δ₀ ≤ 1 := min_le_right _ _
  have hδ₀_leδ : δ₀ ≤ δ := min_le_left _ _
  obtain ⟨C_B, hC_B, hC_B_sol⟩ :=
    treil_stepB_inner (fun _ h ↦ treil_stepA_finiteBlaschke hcore h)
      (δ := δ₀ ^ 2 / 5) (by positivity)
  let C_fin : ℝ := max (5 / δ₀ * C_B) ((16 / δ₀ ^ 2 + 1) * C_B)
  refine ⟨C_fin, by positivity, fun f₁ f₂ hf₁ hf₂ hlow ↦ ?_⟩
  obtain ⟨h₀, Θ, U₁, hh₀_norm, hΘ, hfac, hU₁_norm, hU₁_inv_norm, hΘ_low⟩ :=
    treil_outer_perturbation hδ₀_pos hδ₀_le1 hf₁ hf₂
      (fun z ↦ hδ₀_leδ.trans (hlow z))
  obtain ⟨g₁, g₂, hg₁, hg₁_inv, hg₂, hbez⟩ :=
    Ring.hasBoundedUnitBezoutSolution_iff.mp (hC_B_sol Θ f₂ hΘ hf₂ hΘ_low)
  rw [Ring.hasBoundedUnitBezoutSolution_iff]
  let U₁i : HInftyBanachAlg (ball (0 : ℂ) 1) := ↑U₁⁻¹
  let g₁v : HInftyBanachAlg (ball (0 : ℂ) 1) := ↑g₁
  refine ⟨U₁⁻¹ * g₁, h₀ * (U₁i * g₁v) + g₂, ?_, ?_, ?_, ?_⟩
  · calc ‖((U₁⁻¹ * g₁ : (HInftyBanachAlg (ball (0 : ℂ) 1))ˣ) :
            HInftyBanachAlg (ball (0 : ℂ) 1))‖
        = ‖U₁i * g₁v‖ := rfl
      _ ≤ ‖U₁i‖ * ‖g₁v‖ := norm_mul_le _ _
      _ ≤ (4 / δ₀) * C_B := mul_le_mul hU₁_inv_norm hg₁ (norm_nonneg _) (by positivity)
      _ ≤ (5 / δ₀) * C_B := by gcongr; norm_num
      _ ≤ C_fin := le_max_left _ _
  · calc ‖(((U₁⁻¹ * g₁)⁻¹ : (HInftyBanachAlg (ball (0 : ℂ) 1))ˣ) :
            HInftyBanachAlg (ball (0 : ℂ) 1))‖
        = ‖(↑g₁⁻¹ : HInftyBanachAlg (ball (0 : ℂ) 1)) * ↑U₁‖ := by
          simp [mul_inv_rev]
      _ ≤ ‖(↑g₁⁻¹ : HInftyBanachAlg (ball (0 : ℂ) 1))‖ *
          ‖(U₁ : HInftyBanachAlg (ball (0 : ℂ) 1))‖ := norm_mul_le _ _
      _ ≤ C_B * (5 / δ₀) := mul_le_mul hg₁_inv hU₁_norm (norm_nonneg _) (by positivity)
      _ = (5 / δ₀) * C_B := by ring
      _ ≤ C_fin := le_max_left _ _
  · calc ‖h₀ * (U₁i * g₁v) + g₂‖
        ≤ ‖h₀ * (U₁i * g₁v)‖ + ‖g₂‖ := norm_add_le _ _
      _ ≤ ‖h₀‖ * (‖U₁i‖ * ‖g₁v‖) + ‖g₂‖ := by
          gcongr
          exact (norm_mul_le _ _).trans
            (mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ (4 / δ₀) * ((4 / δ₀) * C_B) + C_B := by
          have h1 : ‖U₁i‖ * ‖g₁v‖ ≤ (4 / δ₀) * C_B :=
            mul_le_mul hU₁_inv_norm hg₁ (norm_nonneg _) (by positivity)
          have h2 :
              ‖h₀‖ * (‖U₁i‖ * ‖g₁v‖) ≤ (4 / δ₀) * ((4 / δ₀) * C_B) :=
            mul_le_mul hh₀_norm h1 (by positivity) (by positivity)
          linarith
      _ = (16 / δ₀ ^ 2 + 1) * C_B := by ring
      _ ≤ C_fin := le_max_right _ _
  · change f₁ * (U₁i * g₁v) + f₂ * (h₀ * (U₁i * g₁v) + g₂) = 1
    have hΘ_eq : Θ = (f₁ + f₂ * h₀) * U₁i := by
      calc Θ = Θ * 1 := (mul_one _).symm
        _ = Θ * (↑U₁ * U₁i) := by rw [U₁.mul_inv]
        _ = (Θ * ↑U₁) * U₁i := (mul_assoc _ _ _).symm
        _ = (f₁ + f₂ * h₀) * U₁i := by rw [← hfac]
    calc f₁ * (U₁i * g₁v) + f₂ * (h₀ * (U₁i * g₁v) + g₂)
        = ((f₁ + f₂ * h₀) * U₁i) * g₁v + f₂ * g₂ := by ring
      _ = Θ * g₁v + f₂ * g₂ := by rw [← hΘ_eq]
      _ = 1 := hbez

end OuterReduction

end Complex

