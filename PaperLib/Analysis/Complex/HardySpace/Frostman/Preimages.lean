/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.HardySpace.Frostman.Basic

import PaperLib.Analysis.CoronaCauchyBeltrami.BlaschkeFactor
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Analysis.SpecialFunctions.Integrals.PosLog
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.CircleAverage
import TauCeti.Analysis.Complex.Conformal.UnitDisc.Automorphism.Group
import TauCeti.Analysis.SpecialFunctions.Integrability.PosLog

/-!
# Circle and Disc Frostman Theorems and Preimage Multiplicity

proofs under standard Lean axioms of Frostman's theorem on concentric circles $s S^1$ ($0 < s < 1$)
and on the unit
disc $B(0, 1)$, together with almost-everywhere two-point fiber multiplicity for nonconstant
non-automorphic inner functions in `Complex.HInftyBanachAlg (ball (0 : ℂ) 1)`,

## Main declarations

- `Complex.ae_isBlaschkeElement_frostmanShift_circle`,
  `Complex.ae_isBlaschkeElement_neg_frostmanShift_circle`:
  Frostman's theorem on every concentric circle $s S^1$ ($0 < s < 1$).
- `Complex.ae_isBlaschkeElement_frostmanShift`,
  `Complex.ae_isBlaschkeElement_neg_frostmanShift`:
  Frostman's theorem on the unit disc $B(0, 1)$ with respect to planar Lebesgue measure.
- `Complex.ae_exists_ne_eq_of_isInnerElement`:
  every nonconstant inner element on $B(0, 1)$ that is not a holomorphic disc automorphism assumes
  area-almost every value $\zeta \in B(0, 1)$ at least twice in $B(0, 1)$.

## References

* Yuxia Liang, Jonathan R. Partington, *Cyclic nearly invariant subspaces for semigroups of
  isometries*, arXiv:2309.08306 (2023) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal NNReal Real

namespace Complex

open PaperLib.Complex

/-! ### Circle and disc Frostman theorems and preimage multiplicity -/

section FrostmanTheorem

private def radSeqP (n : ℕ) : ℝ := 1 - 1 / ((n : ℝ) + 2)

private lemma radSeqP_pos (n : ℕ) : 0 < radSeqP n := by
  have h1 : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  dsimp [radSeqP]; linarith

private lemma radSeqP_lt_one (n : ℕ) : radSeqP n < 1 := sub_lt_self 1 (by positivity)

private lemma radSeqP_mem (n : ℕ) : radSeqP n ∈ Ioo (0 : ℝ) 1 := ⟨radSeqP_pos n, radSeqP_lt_one n⟩

private lemma tendsto_radSeqP : Tendsto radSeqP atTop (𝓝 1) := by
  have h1 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
    ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)).congr
      fun n ↦ by simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring
  rw [show radSeqP = fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 2) from rfl]
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h1

private lemma tendsto_radSeqP_nhdsLT : Tendsto radSeqP atTop (𝓝[<] (1 : ℝ)) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ tendsto_radSeqP
    (Eventually.of_forall radSeqP_lt_one)

private lemma sphere_abs_subset_ball_Ioo {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    sphere (0 : ℂ) |r| ⊆ ball (0 : ℂ) 1 := by
  rw [abs_of_pos hr0]; exact sphere_subset_ball hr1

private lemma not_const_on_ball_of_mapsTo {φ : HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hφ : IsInnerElement φ) (hmaps : MapsTo (bcfZeroExtend φ.val) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    {c : ℂ} (hc : ∀ z ∈ ball (0 : ℂ) 1, bcfZeroExtend φ.val z = c) : False := by
  obtain ⟨t, ⟨L, hL, hL1⟩⟩ := (hφ.2).exists
  have hc_lim : Tendsto (fun r : ℝ ↦ bcfZeroExtend φ.val ((r : ℂ) * (AddCircle.toCircle t : ℂ)))
      (𝓝[<] 1) (𝓝 c) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r ⟨hr0, hr1⟩
      have hmem : (r : ℂ) * (AddCircle.toCircle t : ℂ) ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_mul, Circle.norm_coe, mul_one, Complex.norm_of_nonneg hr0.le]
        exact hr1
      exact (hc _ hmem).symm)
  have hc1 : ‖c‖ = 1 := (tendsto_nhds_unique (hasRadialBoundaryLimitAt_iff.mp hL) hc_lim) ▸ hL1
  have h0 := hmaps (mem_ball_self zero_lt_one)
  rw [mem_ball_zero_iff, hc 0 (mem_ball_self zero_lt_one), hc1] at h0
  exact lt_irrefl 1 h0

private lemma lintegral_posLog_inv_norm_frostmanRatio {a : ℂ} (ha : ‖a‖ ≤ 1)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    ∫⁻ α in Ioc 0 (2 * π), ENNReal.ofReal
      (Real.posLog ‖(a - circleMap 0 s α) /
        (1 - starRingEnd ℂ (circleMap 0 s α) * a)‖⁻¹) =
      ENNReal.ofReal (2 * π * (-Real.log (max s ‖a‖))) := by
  let h : ℂ → ℂ := fun ζ ↦ (ζ - a) / (1 - starRingEnd ℂ a * ζ)
  have hnorm_eq : ∀ ζ : ℂ, ‖(a - ζ) / (1 - starRingEnd ℂ ζ * a)‖ = ‖h ζ‖ := fun ζ ↦ by
    have hconj : starRingEnd ℂ (1 - starRingEnd ℂ ζ * a) = 1 - starRingEnd ℂ a * ζ := by
      simp [mul_comm]
    rw [norm_div, norm_div, norm_sub_rev a ζ, ← Complex.norm_conj (1 - starRingEnd ℂ ζ * a), hconj]
  have hs_sub : sphere (0 : ℂ) |s| ⊆ ball (0 : ℂ) 1 := sphere_abs_subset_ball_Ioo hs0 hs1
  have hden_ball : ∀ ζ ∈ ball (0 : ℂ) 1, 1 - starRingEnd ℂ a * ζ ≠ 0 := fun ζ hζ h0 ↦ by
    have hn : ‖starRingEnd ℂ a * ζ‖ = 1 := by rw [(sub_eq_zero.mp h0).symm, norm_one]
    rw [norm_mul, Complex.norm_conj] at hn
    linarith [mul_le_mul_of_nonneg_right ha (norm_nonneg ζ), mem_ball_zero_iff.mp hζ]
  have hh_an : AnalyticOnNhd ℂ h (ball (0 : ℂ) 1) :=
    (analyticOnNhd_id.sub analyticOnNhd_const).div
      (analyticOnNhd_const.sub (analyticOnNhd_const.mul analyticOnNhd_id)) hden_ball
  have hh_le1 : ∀ ζ ∈ sphere (0 : ℂ) |s|, ‖h ζ‖ ≤ 1 := fun ζ hζ ↦ by
    have hζ_lt : ‖ζ‖ < 1 := mem_ball_zero_iff.mp (hs_sub hζ)
    have hden_pos : 0 < ‖1 - starRingEnd ℂ a * ζ‖ := norm_pos_iff.mpr (hden_ball ζ (hs_sub hζ))
    rw [norm_div, div_le_one hden_pos, ← sq_le_sq₀ (norm_nonneg _) hden_pos.le]
    nlinarith [TauCeti.norm_sq_one_sub_conj_mul_sub_norm_sq_sub ζ a,
      mul_nonneg (sub_nonneg.mpr (show ‖ζ‖ ^ 2 ≤ 1 from pow_le_one₀ (norm_nonneg _) hζ_lt.le))
        (sub_nonneg.mpr (show ‖a‖ ^ 2 ≤ 1 from pow_le_one₀ (norm_nonneg _) ha))]
  have hpos_avg : Real.circleAverage (fun ζ ↦ Real.posLog ‖h ζ‖) 0 s = 0 := by
    have heq : EqOn (fun ζ ↦ Real.posLog ‖h ζ‖) (fun _ ↦ (0 : ℝ)) (sphere (0 : ℂ) |s|) :=
      fun ζ hζ ↦ (Real.posLog_eq_zero_iff ‖h ζ‖).mpr (by rw [abs_norm]; exact hh_le1 ζ hζ)
    rw [Real.circleAverage_congr_sphere heq, Real.circleAverage_const]
  have hcod_a : {ζ : ℂ | ζ ≠ a} ∈ codiscreteWithin (sphere (0 : ℂ) |s|) :=
    codiscreteWithin_iff_locallyFiniteComplementWithin.mpr fun _ _ ↦ ⟨univ, univ_mem,
      (Set.finite_singleton a).subset fun ζ hζ ↦ by simpa using hζ.2.2⟩
  have hlog_avg : Real.circleAverage (fun ζ ↦ Real.log ‖h ζ‖) 0 s = Real.log (max s ‖a‖) := by
    have hcongr : (fun ζ ↦ Real.log ‖h ζ‖) =ᶠ[codiscreteWithin (sphere (0 : ℂ) |s|)]
        ((fun ζ ↦ Real.log ‖ζ - a‖) - fun ζ ↦ Real.log ‖1 - starRingEnd ℂ a * ζ‖) := by
      filter_upwards [self_mem_codiscreteWithin _, hcod_a] with ζ hζ hζa
      rw [show h ζ = (ζ - a) / (1 - starRingEnd ℂ a * ζ) from rfl, norm_div,
        Real.log_div (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hζa))
          (norm_ne_zero_iff.mpr (hden_ball ζ (hs_sub hζ)))]
      rfl
    have hci1 : CircleIntegrable (fun ζ ↦ Real.log ‖ζ - a‖) 0 s := by
      fun_prop
    have hden_an : AnalyticOnNhd ℂ (fun ζ ↦ 1 - starRingEnd ℂ a * ζ) (ball (0 : ℂ) 1) :=
      analyticOnNhd_const.sub (analyticOnNhd_const.mul analyticOnNhd_id)
    have hci2 : CircleIntegrable (fun ζ ↦ Real.log ‖1 - starRingEnd ℂ a * ζ‖) 0 s :=
      (hden_an.mono hs_sub).meromorphicOn.circleIntegrable_log_norm
    have hcl : closedBall (0 : ℂ) |s| ⊆ ball (0 : ℂ) 1 := by
      rw [abs_of_pos hs0]; exact closedBall_subset_ball hs1
    have havg2 : Real.circleAverage (fun ζ ↦ Real.log ‖1 - starRingEnd ℂ a * ζ‖) 0 s = 0 := by
      have h0 := (hden_an.mono hcl).circleAverage_log_norm_of_ne_zero fun ζ hζ ↦
        hden_ball ζ (hcl hζ)
      simpa using h0
    rw [Real.circleAverage_congr_codiscreteWithin hcongr hs0.ne',
      Real.circleAverage_sub hci1 hci2,
      circleAverage_log_norm_sub_const_eq_log_radius_add_posLog hs0.ne', havg2, sub_zero,
      zero_sub, norm_neg]
    rcases le_or_gt ‖a‖ s with has | hsa
    · rw [(Real.posLog_eq_zero_iff (s⁻¹ * ‖a‖)).mpr (abs_le.mpr
        ⟨by linarith [show 0 ≤ s⁻¹ * ‖a‖ by positivity],
          by rw [inv_mul_le_iff₀ hs0, mul_one]; exact has⟩),
        add_zero, max_eq_left has]
    · rw [Real.posLog_eq_log (by
          rw [abs_of_nonneg (by positivity), le_inv_mul_iff₀ hs0, mul_one]; exact hsa.le),
        Real.log_mul (inv_ne_zero hs0.ne') (by linarith [hs0] : ‖a‖ ≠ 0), Real.log_inv,
        add_neg_cancel_left, max_eq_right hsa.le]
  calc ∫⁻ α in Ioc 0 (2 * π), ENNReal.ofReal
        (Real.posLog ‖(a - circleMap 0 s α) /
          (1 - starRingEnd ℂ (circleMap 0 s α) * a)‖⁻¹)
      = ∫⁻ α in Ioc 0 (2 * π), ENNReal.ofReal (Real.posLog ‖h (circleMap 0 s α)‖⁻¹) :=
          setLIntegral_congr_fun measurableSet_Ioc fun α _ ↦ by rw [hnorm_eq]
    _ = ENNReal.ofReal (2 * π * (Real.circleAverage (fun ζ ↦ Real.posLog ‖h ζ‖) 0 s -
          Real.circleAverage (fun ζ ↦ Real.log ‖h ζ‖) 0 s)) :=
          (hh_an.mono hs_sub).meromorphicOn.lintegral_ofReal_posLog_inv_norm_circleMap
    _ = ENNReal.ofReal (2 * π * (-Real.log (max s ‖a‖))) := by rw [hpos_avg, hlog_avg, zero_sub]

private lemma lintegral_posLog_inv_norm_frostmanShift_theta
    {φ : HInftyBanachAlg (ball (0 : ℂ) 1)} (hφ : IsInnerElement φ)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {ζ : ℂ} (hζ : ζ ∈ ball (0 : ℂ) 1) :
    ∫⁻ θ in Ioc 0 (2 * π), ENNReal.ofReal
      (Real.posLog ‖(bcfZeroExtend φ.val (circleMap 0 r θ) - ζ) /
        (1 - starRingEnd ℂ ζ * bcfZeroExtend φ.val (circleMap 0 r θ))‖⁻¹) =
      ENNReal.ofReal (2 * π * (-Real.circleAverage
        (fun z ↦ Real.log ‖bcfZeroExtend
            (frostmanShift ⟨ζ, hζ⟩ φ hφ.norm_le_one).val z‖) 0 r)) := by
  let ψ := frostmanShift ⟨ζ, hζ⟩ φ hφ.norm_le_one
  have hr_sub := sphere_abs_subset_ball_Ioo hr0 hr1
  have hψ_mero := ((isBoundedHolomorphicOn_bcfZeroExtend ψ).1.analyticOnNhd isOpen_ball |>.mono
    hr_sub).meromorphicOn
  have hpos_avg : Real.circleAverage (fun z ↦ Real.posLog ‖bcfZeroExtend ψ.val z‖) 0 r = 0 := by
    have heq : EqOn (fun z ↦ Real.posLog ‖bcfZeroExtend ψ.val z‖) (fun _ ↦ (0 : ℝ))
        (sphere (0 : ℂ) |r|) := fun z _ ↦ (Real.posLog_eq_zero_iff _).mpr (by
      rw [abs_norm]
      exact (norm_bcfZeroExtend_le_norm ψ z).trans
        (norm_frostmanShift_le_one ⟨ζ, hζ⟩ φ hφ.norm_le_one))
    rw [Real.circleAverage_congr_sphere heq, Real.circleAverage_const]
  calc ∫⁻ θ in Ioc 0 (2 * π), ENNReal.ofReal
        (Real.posLog ‖(bcfZeroExtend φ.val (circleMap 0 r θ) - ζ) /
          (1 - starRingEnd ℂ ζ * bcfZeroExtend φ.val (circleMap 0 r θ))‖⁻¹)
      = ∫⁻ θ in Ioc 0 (2 * π), ENNReal.ofReal
          (Real.posLog ‖bcfZeroExtend ψ.val (circleMap 0 r θ)‖⁻¹) := by
          refine setLIntegral_congr_fun measurableSet_Ioc fun θ _ ↦ ?_
          have hmem : circleMap 0 r θ ∈ ball (0 : ℂ) 1 := by
            rw [mem_ball_zero_iff, norm_circleMap_zero, abs_of_pos hr0]; exact hr1
          rw [bcfZeroExtend_of_mem _ hmem, bcfZeroExtend_of_mem _ hmem]
          change ENNReal.ofReal (Real.posLog ‖(φ.val ⟨_, hmem⟩ - ζ) /
            (1 - starRingEnd ℂ ζ * φ.val ⟨_, hmem⟩)‖⁻¹) =
            ENNReal.ofReal (Real.posLog ‖ψ.val ⟨_, hmem⟩‖⁻¹)
          rw [coe_frostmanShift_apply]
    _ = ENNReal.ofReal (2 * π *
          (Real.circleAverage (fun z ↦ Real.posLog ‖bcfZeroExtend ψ.val z‖) 0 r -
            Real.circleAverage (fun z ↦ Real.log ‖bcfZeroExtend ψ.val z‖) 0 r)) :=
          hψ_mero.lintegral_ofReal_posLog_inv_norm_circleMap
    _ = ENNReal.ofReal (2 * π * (-Real.circleAverage
          (fun z ↦ Real.log ‖bcfZeroExtend ψ.val z‖) 0 r)) := by rw [hpos_avg, zero_sub]

private lemma measurable_bcfZeroExtend (φ : HInftyBanachAlg (ball (0 : ℂ) 1)) :
    Measurable (bcfZeroExtend φ.val) := by
  classical
  have hpiece : (ball (0 : ℂ) 1).piecewise (bcfZeroExtend φ.val) (fun _ ↦ 0) =
      bcfZeroExtend φ.val := by
    ext z; by_cases hz : z ∈ ball (0 : ℂ) 1 <;> simp [Set.piecewise, hz, bcfZeroExtend_of_notMem]
  rw [← hpiece]
  exact ((isBoundedHolomorphicOn_bcfZeroExtend φ).1.continuousOn).measurable_piecewise
    continuousOn_const isOpen_ball.measurableSet

private def frostmanKernel (φ : HInftyBanachAlg (ball (0 : ℂ) 1)) (ζ w : ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.posLog ‖(bcfZeroExtend φ.val w - ζ) /
    (1 - starRingEnd ℂ ζ * bcfZeroExtend φ.val w)‖⁻¹)

private lemma measurable_frostmanKernel_circle (φ : HInftyBanachAlg (ball (0 : ℂ) 1)) (s r' : ℝ) :
    Measurable (fun p : ℝ × ℝ ↦ frostmanKernel φ (circleMap 0 s p.1) (circleMap 0 r' p.2)) := by
  have hm_s : Measurable (fun p : ℝ × ℝ ↦ circleMap 0 s p.1) :=
    (continuous_circleMap (0 : ℂ) s).measurable.comp measurable_fst
  have hm_r : Measurable (fun p : ℝ × ℝ ↦ bcfZeroExtend φ.val (circleMap 0 r' p.2)) :=
    (measurable_bcfZeroExtend φ).comp
      ((continuous_circleMap (0 : ℂ) r').measurable.comp measurable_snd)
  exact Measurable.ennreal_ofReal (Real.continuous_posLog.measurable.comp
    (((hm_r.sub hm_s).div (measurable_const.sub
      ((continuous_conj.measurable.comp hm_s).mul hm_r))).norm.inv))

private lemma measurable_frostmanKernel_disc (φ : HInftyBanachAlg (ball (0 : ℂ) 1)) (r' : ℝ) :
    Measurable (fun p : ℂ × ℝ ↦ frostmanKernel φ p.1 (circleMap 0 r' p.2)) := by
  have hm_w : Measurable (fun p : ℂ × ℝ ↦ bcfZeroExtend φ.val (circleMap 0 r' p.2)) :=
    (measurable_bcfZeroExtend φ).comp
      ((continuous_circleMap (0 : ℂ) r').measurable.comp measurable_snd)
  exact Measurable.ennreal_ofReal (Real.continuous_posLog.measurable.comp
    (((hm_w.sub measurable_fst).div (measurable_const.sub
      ((continuous_conj.measurable.comp measurable_fst).mul hm_w))).norm.inv))

private lemma frostman_ae_norm_radial_one {φ : HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hφ : IsInnerElement φ) :
    ∀ᵐ θ : ℝ ∂volume,
      Tendsto (fun n ↦ ‖bcfZeroExtend φ.val (circleMap 0 (radSeqP n) θ)‖) atTop (𝓝 1) := by
  let S : Set UnitAddCircle := {t : UnitAddCircle | Tendsto (fun r' : ℝ ↦
    ‖bcfZeroExtend φ.val ((r' : ℂ) * (AddCircle.toCircle t : ℂ))‖) (𝓝[<] 1) (𝓝 1)}
  obtain ⟨T, hST, hTm, hT0⟩ :=
    exists_measurable_superset_of_null (ae_iff.mp hφ.ae_tendsto_norm_radial_one)
  let T₀ : Set ℝ := ((↑) : ℝ → UnitAddCircle) ⁻¹' T ∩ Ioc 0 1
  have hT₀0 : volume T₀ = 0 := by
    have hmp := AddCircle.measurePreserving_mk (T := (1 : ℝ)) 0
    rw [zero_add] at hmp
    have hpre := hmp.measure_preimage hTm.nullMeasurableSet
    rw [Measure.restrict_apply (hTm.preimage (AddCircle.measurable_mk' (a := 1)))] at hpre
    exact hpre.trans hT0
  let U : Set ℝ := (fun θ : ℝ ↦ (2 * π)⁻¹ * θ) ⁻¹' T₀
  have hU0 : volume U = 0 := by
    rw [Real.volume_preimage_mul_left (inv_ne_zero Real.two_pi_pos.ne') T₀, hT₀0, mul_zero]
  have h_notU : ∀ᵐ θ : ℝ ∂volume, θ ∉ U := ae_iff.mpr (by simpa using hU0)
  have hae_Ioc : ∀ᵐ θ : ℝ ∂(volume.restrict (Ioc 0 (2 * π))),
      Tendsto (fun n ↦ ‖bcfZeroExtend φ.val (circleMap 0 (radSeqP n) θ)‖) atTop (𝓝 1) := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    refine h_notU.mono fun θ hθU hθIoc ↦ ?_
    have hx_Ioc : (2 * π)⁻¹ * θ ∈ Ioc 0 1 := ⟨mul_pos (inv_pos.mpr Real.two_pi_pos) hθIoc.1,
      by rw [← div_eq_inv_mul, div_le_one Real.two_pi_pos]; exact hθIoc.2⟩
    have hx_S : (((2 * π)⁻¹ * θ : ℝ) : UnitAddCircle) ∈ S := by
      by_contra hnot; exact hθU ⟨hST hnot, hx_Ioc⟩
    have hcm : ∀ r' : ℝ, (r' : ℂ) *
        (AddCircle.toCircle (((2 * π)⁻¹ * θ : ℝ) : UnitAddCircle) : ℂ) = circleMap 0 r' θ :=
      fun r' ↦ by
        rw [AddCircle.toCircle_apply_mk, div_one, Circle.coe_exp, circleMap, zero_add]
        congr 2; push_cast; field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
    exact (hx_S.comp tendsto_radSeqP_nhdsLT).congr fun n ↦ by
      dsimp only [Function.comp_apply]; rw [hcm (radSeqP n)]
  have hnull_Ioc : volume ({θ : ℝ | ¬ Tendsto (fun n ↦
      ‖bcfZeroExtend φ.val (circleMap 0 (radSeqP n) θ)‖) atTop (𝓝 1)} ∩
      Ioc 0 (0 + 2 * π)) = 0 := by
    rw [zero_add]
    simpa [ae_restrict_iff' measurableSet_Ioc] using ae_iff.mp hae_Ioc
  refine ae_iff.mpr ((isAddFundamentalDomain_Ioc Real.two_pi_pos 0).measure_zero_of_invariant _
    (fun m ↦ ?_) hnull_Ioc)
  obtain ⟨m, k, rfl⟩ := m; ext θ
  have hcm : ∀ n, circleMap 0 (radSeqP n) (θ - (k : ℤ) * (2 * π)) =
      circleMap 0 (radSeqP n) θ := fun n ↦ by
    rw [← zsmul_eq_mul]; exact (periodic_circleMap 0 (radSeqP n)).zsmul k |>.sub_eq θ
  have hv : ∀ (x : AddSubgroup.zmultiples (2 * π)), (x : ℝ) = (k : ℤ) * (2 * π) →
      (-x) +ᵥ θ = θ - (k : ℤ) * (2 * π) := fun x hx ↦ by
    change -(x : ℝ) + θ = θ - (k : ℤ) * (2 * π); rw [hx]; ring
  simp only [Set.mem_vadd_set_iff_neg_vadd_mem, mem_ofPred_eq]
  rw [hv _ (zsmul_eq_mul (2 * π) k)]; simp_rw [hcm]

private lemma frostman_integral_kernel_liminf_eq_zero_ae_Ioc
    {φ : HInftyBanachAlg (ball (0 : ℂ) 1)} (hφ : IsInnerElement φ)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    ∀ᵐ α : ℝ ∂volume, ∃ hζ : circleMap 0 s α ∈ ball (0 : ℂ) 1,
      Filter.liminf (fun n ↦ ENNReal.ofReal (-Real.circleAverage
        (fun z ↦ Real.log ‖bcfZeroExtend
          (frostmanShift ⟨circleMap 0 s α, hζ⟩ φ hφ.norm_le_one).val z‖) 0 (radSeqP n)))
        atTop = 0 := by
  let g : ℕ → ℝ → ℝ≥0∞ := fun n α ↦
    ∫⁻ θ in Ioc 0 (2 * π), frostmanKernel φ (circleMap 0 s α) (circleMap 0 (radSeqP n) θ)
  have hg_meas : ∀ n, Measurable (g n) := fun n ↦
    (measurable_frostmanKernel_circle φ s (radSeqP n)).lintegral_prod_right'
  have hhs_ball : ∀ α : ℝ, circleMap 0 s α ∈ ball (0 : ℂ) 1 := fun α ↦ by
    rw [mem_ball_zero_iff, norm_circleMap_zero, abs_of_pos hs0]; exact hs1
  have hint_g : ∀ n, ∫⁻ α in Ioc 0 (2 * π), g n α =
      ∫⁻ θ in Ioc 0 (2 * π), ENNReal.ofReal
        (2 * π * (-Real.log (max s ‖bcfZeroExtend φ.val (circleMap 0 (radSeqP n) θ)‖))) :=
            fun n ↦ by
    rw [← setLIntegral_prod (μ := volume) (ν := volume) (s := Ioc 0 (2 * π)) (t := Ioc 0 (2 * π))
        _ (measurable_frostmanKernel_circle φ s (radSeqP n)).aemeasurable,
      setLIntegral_prod_symm (μ := volume) (ν := volume) (s := Ioc 0 (2 * π)) (t := Ioc 0 (2 * π))
        _ (measurable_frostmanKernel_circle φ s (radSeqP n)).aemeasurable]
    refine setLIntegral_congr_fun measurableSet_Ioc fun θ _ ↦ ?_
    dsimp only [frostmanKernel]
    exact lintegral_posLog_inv_norm_frostmanRatio
      ((norm_bcfZeroExtend_le_norm φ _).trans hφ.norm_le_one) hs0 hs1
  have hbound_to_zero : Tendsto (fun n ↦ ∫⁻ α in Ioc 0 (2 * π), g n α) atTop (𝓝 0) := by
    have hcont_fn : ∀ n, Continuous fun θ ↦
        2 * π * (-Real.log (max s ‖bcfZeroExtend φ.val (circleMap 0 (radSeqP n) θ)‖)) := fun n ↦
      continuous_const.mul (Continuous.neg (Continuous.log (continuous_const.max
        (((isBoundedHolomorphicOn_bcfZeroExtend φ).1.continuousOn).comp_continuous
          (continuous_circleMap 0 (radSeqP n)) fun _ ↦ by
            rw [mem_ball_zero_iff, norm_circleMap_zero, abs_of_pos (radSeqP_pos n)]
            exact radSeqP_lt_one n).norm)
        fun _ ↦ (lt_max_of_lt_left hs0).ne'))
    have hrhs_tend : Tendsto (fun n ↦ ∫ θ in 0..2 * π,
        2 * π * (-Real.log (max s ‖bcfZeroExtend φ.val (circleMap 0 (radSeqP n) θ)‖)))
        atTop (𝓝 (∫ _ in 0..2 * π, (0 : ℝ))) := by
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
        (fun _ ↦ 2 * π * (-Real.log s))
        (Eventually.of_forall fun n ↦ (hcont_fn n).aestronglyMeasurable)
        (Eventually.of_forall fun n ↦ Eventually.of_forall fun θ _ ↦ ?_) (by simp) ?_
      · have hle1 : max s ‖bcfZeroExtend φ.val (circleMap 0 (radSeqP n) θ)‖ ≤ 1 :=
          max_le hs1.le ((norm_bcfZeroExtend_le_norm φ _).trans hφ.norm_le_one)
        rw [Real.norm_of_nonneg (mul_nonneg Real.two_pi_pos.le
          (by linarith [Real.log_nonpos (lt_max_of_lt_left hs0).le hle1]))]
        have hlog_le := Real.log_le_log hs0
          (le_max_left s ‖bcfZeroExtend φ.val (circleMap 0 (radSeqP n) θ)‖)
        exact mul_le_mul_of_nonneg_left (by linarith) Real.two_pi_pos.le
      · filter_upwards [frostman_ae_norm_radial_one hφ] with θ hθ _
        have hmax := (tendsto_const_nhds (x := s)).max hθ
        rw [max_eq_right hs1.le] at hmax
        simpa [Real.log_one] using tendsto_const_nhds.mul
          ((Real.continuousAt_log one_ne_zero).tendsto.comp hmax).neg
    have hofreal := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hrhs_tend
    simp only [intervalIntegral.integral_zero, ENNReal.ofReal_zero] at hofreal
    refine hofreal.congr fun n ↦ ?_
    dsimp only [Function.comp_def]
    rw [hint_g n, intervalIntegral.integral_of_le Real.two_pi_pos.le,
      ofReal_integral_eq_lintegral_ofReal
        ((hcont_fn n).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
        (Eventually.of_forall fun θ ↦ mul_nonneg Real.two_pi_pos.le (by
          have hle1 : max s ‖bcfZeroExtend φ.val (circleMap 0 (radSeqP n) θ)‖ ≤ 1 :=
            max_le hs1.le ((norm_bcfZeroExtend_le_norm φ _).trans hφ.norm_le_one)
          linarith [Real.log_nonpos (lt_max_of_lt_left hs0).le hle1]))]
  have hfatou : ∫⁻ α in Ioc 0 (2 * π), Filter.liminf (fun n ↦ g n α) atTop = 0 :=
    le_antisymm ((lintegral_liminf_le hg_meas).trans_eq hbound_to_zero.liminf_eq) bot_le
  have hae_Ioc := (lintegral_eq_zero_iff (Measurable.liminf hg_meas)).mp hfatou
  have hnull_Ioc : volume ({α : ℝ | Filter.liminf (fun n ↦ g n α) atTop ≠ 0} ∩
      Ioc 0 (0 + 2 * π)) = 0 := by
    rw [zero_add]
    simpa [ae_restrict_iff' measurableSet_Ioc] using ae_iff.mp hae_Ioc
  have hae_all : ∀ᵐ α : ℝ ∂volume, Filter.liminf (fun n ↦ g n α) atTop = 0 := by
    refine ae_iff.mpr ((isAddFundamentalDomain_Ioc Real.two_pi_pos 0).measure_zero_of_invariant _
      (fun m ↦ ?_) hnull_Ioc)
    obtain ⟨m, k, rfl⟩ := m; ext α
    have hcm : circleMap 0 s (α - (k : ℤ) * (2 * π)) = circleMap 0 s α := by
      rw [← zsmul_eq_mul]; exact (periodic_circleMap 0 s).zsmul k |>.sub_eq α
    have hv : ∀ (x : AddSubgroup.zmultiples (2 * π)), (x : ℝ) = (k : ℤ) * (2 * π) →
        (-x) +ᵥ α = α - (k : ℤ) * (2 * π) := fun x hx ↦ by
      change -(x : ℝ) + α = α - (k : ℤ) * (2 * π); rw [hx]; ring
    simp only [Set.mem_vadd_set_iff_neg_vadd_mem, mem_ofPred_eq]
    rw [hv _ (zsmul_eq_mul (2 * π) k)]; simp_rw [g, hcm]
  filter_upwards [hae_all] with α hα
  refine ⟨hhs_ball α, ?_⟩
  have hg_mul : ∀ n, g n α = ENNReal.ofReal (2 * π) * ENNReal.ofReal (-Real.circleAverage
      (fun z ↦ Real.log ‖bcfZeroExtend
        (frostmanShift ⟨circleMap 0 s α, hhs_ball α⟩ φ hφ.norm_le_one).val z‖) 0 (radSeqP n)) :=
    fun n ↦ by
      rw [← ENNReal.ofReal_mul Real.two_pi_pos.le]
      exact lintegral_posLog_inv_norm_frostmanShift_theta hφ (radSeqP_pos n) (radSeqP_lt_one n)
        (hhs_ball α)
  simp_rw [hg_mul] at hα
  rw [ENNReal.liminf_const_mul_of_ne_top ENNReal.ofReal_ne_top] at hα
  exact (mul_eq_zero.mp hα).resolve_left (ENNReal.ofReal_pos.mpr Real.two_pi_pos).ne'

/-- **Circle Frostman Theorem**: for any inner element `φ` and any radius $s \in (0, 1)$,
for Lebesgue-almost every angle $\theta \in \mathbb{R}$, the Frostman shift of `φ` at
$s e^{i\theta}$ is a Blaschke element. -/
theorem ae_isBlaschkeElement_frostmanShift_circle
    {φ : HInftyBanachAlg (ball (0 : ℂ) 1)} (hφ : IsInnerElement φ)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    ∀ᵐ θ : ℝ ∂volume, ∃ hζ : circleMap 0 s θ ∈ ball (0 : ℂ) 1,
      IsBlaschkeElement (frostmanShift ⟨circleMap 0 s θ, hζ⟩ φ hφ.norm_le_one) :=
  (frostman_integral_kernel_liminf_eq_zero_ae_Ioc hφ hs0 hs1).mono fun α ⟨hζ, hlim⟩ ↦
    ⟨hζ, isBlaschkeElement_of_isInnerElement_of_liminf_eq_zero
      (isInnerElement_frostmanShift ⟨circleMap 0 s α, hζ⟩ hφ) radSeqP_mem tendsto_radSeqP hlim⟩

/-- **Circle Frostman Theorem (negated shift)**: for any inner element `φ` and $s \in (0, 1)$,
for almost every $\theta \in \mathbb{R}$, the negated Frostman shift
$z \mapsto (s e^{i\theta} - \varphi(z))/(1 - s e^{-i\theta}\varphi(z))$ is a Blaschke element. -/
theorem ae_isBlaschkeElement_neg_frostmanShift_circle
    {φ : HInftyBanachAlg (ball (0 : ℂ) 1)} (hφ : IsInnerElement φ)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    ∀ᵐ θ : ℝ ∂volume, ∃ hζ : circleMap 0 s θ ∈ ball (0 : ℂ) 1,
      IsBlaschkeElement (-frostmanShift ⟨circleMap 0 s θ, hζ⟩ φ hφ.norm_le_one) :=
  (ae_isBlaschkeElement_frostmanShift_circle hφ hs0 hs1).mono fun _ ⟨hζ, hB⟩ ↦
    ⟨hζ, isBlaschkeElement_neg hB⟩

/-- **Frostman's Theorem on the Unit Disc**: for every inner element
`φ : HInftyBanachAlg (ball 0 1)`, for area-almost every $\zeta \in B(0, 1)$, the Frostman shift
`frostmanShift ⟨ζ, hζ⟩ φ hφ.norm_le_one` is a Blaschke element. -/
theorem ae_isBlaschkeElement_frostmanShift
    {φ : HInftyBanachAlg (ball (0 : ℂ) 1)} (hφ : IsInnerElement φ) :
    ∀ᵐ ζ : ℂ ∂(volume.restrict (ball (0 : ℂ) 1)), ∃ hζ : ζ ∈ ball (0 : ℂ) 1,
      IsBlaschkeElement (frostmanShift ⟨ζ, hζ⟩ φ hφ.norm_le_one) := by
  let u : ℕ → ℂ → ℝ≥0∞ := fun n ζ ↦
    ∫⁻ θ in Ioc 0 (2 * π), frostmanKernel φ ζ (circleMap 0 (radSeqP n) θ)
  have hu_meas : ∀ n, Measurable (u n) := fun n ↦
    (measurable_frostmanKernel_disc φ (radSeqP n)).lintegral_prod_right'
  have hu_mul : ∀ n {ζ : ℂ} (hζ : ζ ∈ ball (0 : ℂ) 1), u n ζ = ENNReal.ofReal (2 * π) *
      ENNReal.ofReal (-Real.circleAverage (fun z ↦ Real.log ‖bcfZeroExtend
        (frostmanShift ⟨ζ, hζ⟩ φ hφ.norm_le_one).val z‖) 0 (radSeqP n)) := fun n ζ hζ ↦ by
    dsimp [u, frostmanKernel]
    rw [lintegral_posLog_inv_norm_frostmanShift_theta hφ (radSeqP_pos n) (radSeqP_lt_one n) hζ,
      ENNReal.ofReal_mul Real.two_pi_pos.le]
  let E : Set ℂ := {ζ ∈ ball (0 : ℂ) 1 | Filter.liminf (fun n ↦ u n ζ) atTop ≠ 0}
  have hE_meas : MeasurableSet E := isOpen_ball.measurableSet.inter
    (measurableSet_eq_fun (Measurable.liminf hu_meas) measurable_const).compl
  have hpol_prod : ∫⁻ ζ, E.indicator (fun _ ↦ (1 : ℝ≥0∞)) ζ =
      ∫⁻ s in Ioi (0 : ℝ), ∫⁻ θ in Ioo (-π) π,
        ENNReal.ofReal s * E.indicator (fun _ ↦ (1 : ℝ≥0∞)) (Complex.polarCoord.symm (s, θ)) := by
    rw [← Complex.lintegral_comp_polarCoord_symm (E.indicator (fun _ ↦ (1 : ℝ≥0∞)))]
    have htar : Complex.polarCoord.target = Ioi (0 : ℝ) ×ˢ Ioo (-π) π := Complex.polarCoord_target
    change ∫⁻ p in Complex.polarCoord.target,
      ENNReal.ofReal p.1 • E.indicator (fun _ ↦ (1 : ℝ≥0∞)) (Complex.polarCoord.symm p) = _
    rw [htar, Measure.volume_eq_prod]
    have hcont_symm : Continuous (fun p : ℝ × ℝ ↦ Complex.polarCoord.symm p) := by
      simp_rw [Complex.polarCoord_symm_apply]
      exact (Complex.continuous_ofReal.comp continuous_fst).mul
        ((Complex.continuous_ofReal.comp (Real.continuous_cos.comp continuous_snd)).add
          ((Complex.continuous_ofReal.comp (Real.continuous_sin.comp continuous_snd)).mul
            continuous_const))
    have hsm : Measurable (fun p : ℝ × ℝ ↦
        ENNReal.ofReal p.1 • E.indicator (fun _ ↦ (1 : ℝ≥0∞)) (Complex.polarCoord.symm p)) :=
      (ENNReal.continuous_ofReal.measurable.comp measurable_fst).smul
        ((measurable_const.indicator hE_meas).comp hcont_symm.measurable)
    rw [setLIntegral_prod _ hsm.aemeasurable]
    rfl
  have hvol_E : volume E = 0 := by
    rw [show volume E = ∫⁻ ζ, E.indicator (fun _ ↦ (1 : ℝ≥0∞)) ζ from
      (lintegral_indicator_one hE_meas).symm, hpol_prod]
    refine setLIntegral_eq_zero measurableSet_Ioi fun s hs ↦ ?_
    by_cases hs1 : s < 1
    · have hae_θ : ∀ᵐ θ : ℝ ∂volume, Complex.polarCoord.symm (s, θ) ∉ E := by
        filter_upwards [frostman_integral_kernel_liminf_eq_zero_ae_Ioc hφ hs hs1]
          with θ ⟨hζ, hlim⟩
        rw [show Complex.polarCoord.symm (s, θ) = circleMap 0 s θ from by
          rw [Complex.polarCoord_symm_apply, circleMap, zero_add, Complex.exp_mul_I,
            ← Complex.ofReal_cos, ← Complex.ofReal_sin]]
        rintro ⟨_, hne⟩
        apply hne
        simp_rw [hu_mul _ hζ]
        rw [ENNReal.liminf_const_mul_of_ne_top ENNReal.ofReal_ne_top, hlim, mul_zero]
      exact lintegral_eq_zero_of_ae_eq_zero
        ((ae_restrict_of_ae hae_θ).mono fun θ hθ ↦ by
          dsimp only; rw [Set.indicator_of_notMem hθ, mul_zero]; rfl)
    · refine setLIntegral_eq_zero measurableSet_Ioo fun θ _ ↦ ?_
      have hnot : Complex.polarCoord.symm (s, θ) ∉ E := fun hmem ↦ by
        have hlt := mem_ball_zero_iff.mp hmem.1
        rw [Complex.norm_polarCoord_symm, abs_of_pos hs] at hlt
        exact hs1 hlt
      rw [Set.indicator_of_notMem hnot, mul_zero]; rfl
  have hae_E : ∀ᵐ ζ : ℂ ∂volume, ζ ∉ E :=
    ae_iff.mpr (by simpa only [not_not, Set.ofPred_mem_eq] using hvol_E)
  rw [ae_restrict_iff' isOpen_ball.measurableSet]
  refine hae_E.mono fun ζ hζE hζ_ball ↦ ⟨hζ_ball, ?_⟩
  have hlim_u : Filter.liminf (fun n ↦ u n ζ) atTop = 0 := not_not.mp fun hne ↦ hζE ⟨hζ_ball, hne⟩
  simp_rw [hu_mul _ hζ_ball] at hlim_u
  rw [ENNReal.liminf_const_mul_of_ne_top ENNReal.ofReal_ne_top] at hlim_u
  exact isBlaschkeElement_of_isInnerElement_of_liminf_eq_zero
    (isInnerElement_frostmanShift ⟨ζ, hζ_ball⟩ hφ) radSeqP_mem tendsto_radSeqP
    ((mul_eq_zero.mp hlim_u).resolve_left (ENNReal.ofReal_pos.mpr Real.two_pi_pos).ne')

/-- **Frostman's Theorem on the Unit Disc (negated shift)**: for every inner element `φ`,
for area-almost every $\zeta \in B(0, 1)$, the negated Frostman shift
$z \mapsto (\zeta - \varphi(z))/(1 - \bar{\zeta}\varphi(z))$ is a Blaschke element. -/
theorem ae_isBlaschkeElement_neg_frostmanShift
    {φ : HInftyBanachAlg (ball (0 : ℂ) 1)} (hφ : IsInnerElement φ) :
    ∀ᵐ ζ : ℂ ∂(volume.restrict (ball (0 : ℂ) 1)), ∃ hζ : ζ ∈ ball (0 : ℂ) 1,
      IsBlaschkeElement (-frostmanShift ⟨ζ, hζ⟩ φ hφ.norm_le_one) :=
  (ae_isBlaschkeElement_frostmanShift hφ).mono fun _ ⟨hζ, hB⟩ ↦ ⟨hζ, isBlaschkeElement_neg hB⟩

/-- **Non-Automorphic Inner Preimage Multiplicity**: let `φ` be a nonconstant inner element
(`MapsTo (bcfZeroExtend φ.1) (ball 0 1) (ball 0 1)`) that is not a holomorphic automorphism of
$B(0, 1)$. Then for area-almost every $\zeta \in B(0, 1)$, there exist distinct points
$\alpha \ne \beta$ in $B(0, 1)$ with $\varphi(\alpha) = \varphi(\beta) = \zeta$. -/
theorem ae_exists_ne_eq_of_isInnerElement
    {φ : HInftyBanachAlg (ball (0 : ℂ) 1)} (hφ : IsInnerElement φ)
    (hmaps : MapsTo (bcfZeroExtend φ.val) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    (hnbij : ¬ BijOn (bcfZeroExtend φ.val) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) :
    ∀ᵐ ζ : ℂ ∂(volume.restrict (ball (0 : ℂ) 1)),
      ∃ α β : ball (0 : ℂ) 1, α ≠ β ∧ φ.val α = ζ ∧ φ.val β = ζ := by
  let f : ℂ → ℂ := bcfZeroExtend φ.val
  have hf_diff := (isBoundedHolomorphicOn_bcfZeroExtend φ).1
  have hf_an := hf_diff.analyticOnNhd isOpen_ball
  have hderiv_ne : ∃ z₀ ∈ ball (0 : ℂ) 1, deriv f z₀ ≠ 0 := by
    by_contra! hall
    have hconst : ∀ z ∈ ball (0 : ℂ) 1, f z = f 0 := fun z hz ↦
      isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0 : ℂ) 1).isPreconnected
        hf_diff hall hz (mem_ball_self zero_lt_one)
    exact not_const_on_ball_of_mapsTo hφ hmaps hconst
  let C : Set ℂ := {z ∈ ball (0 : ℂ) 1 | deriv f z = 0}
  have hC_ct : C.Countable := by
    obtain ⟨z₀, hz₀, hfz₀⟩ := hderiv_ne
    have hcod := hf_an.deriv.preimage_zero_mem_codiscreteWithin hfz₀ hz₀
      ((convex_ball (0 : ℂ) 1).isConnected ⟨0, mem_ball_self zero_lt_one⟩)
    have hC_eq : C = ⋃ n : ℕ, {z ∈ closedBall (0 : ℂ) (radSeqP n) | deriv f z = 0} := by
      ext z
      simp only [C, mem_iUnion, mem_ofPred_eq, mem_closedBall_zero_iff, mem_ball_zero_iff]
      refine ⟨fun ⟨hz, hdz⟩ ↦ ?_, fun ⟨n, hn, hdz⟩ ↦ ⟨hn.trans_lt (radSeqP_lt_one n), hdz⟩⟩
      obtain ⟨n, hn⟩ := (tendsto_radSeqP.eventually (lt_mem_nhds hz)).exists
      exact ⟨n, hn.le, hdz⟩
    rw [hC_eq]
    refine Set.countable_iUnion fun n ↦ Set.Finite.countable ?_
    have hfin := (isCompact_closedBall (0 : ℂ) (radSeqP n)).finite_sdiff_of_mem_codiscreteWithin
      (codiscreteWithin_mono (closedBall_subset_ball (radSeqP_lt_one n)) hcod)
    exact hfin.subset fun z hz ↦ ⟨hz.1, fun hne ↦ hne hz.2⟩
  have hvol_img : volume (f '' C) = 0 := (hC_ct.image f).measure_zero volume
  have hae_not_crit : ∀ᵐ ζ : ℂ ∂(volume.restrict (ball (0 : ℂ) 1)), ζ ∉ f '' C :=
    ae_restrict_of_ae (ae_iff.mpr (by simpa only [not_not, Set.ofPred_mem_eq] using hvol_img))
  filter_upwards [ae_isBlaschkeElement_frostmanShift hφ, hae_not_crit] with ζ ⟨hζ, hBζ⟩ hζ_nc
  let B := frostmanShift ⟨ζ, hζ⟩ φ hφ.norm_le_one
  have hB_zero_iff : ∀ z : ball (0 : ℂ) 1, B.val z = 0 ↔ φ.val z = ζ := fun z ↦ by
    have hden : 1 - starRingEnd ℂ ζ * φ.val z ≠ 0 :=
      TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
        ((BoundedContinuousFunction.norm_coe_le_norm φ.val z).trans hφ.norm_le_one)
        (mem_ball_zero_iff.mp hζ)
    change (frostmanShift ⟨ζ, hζ⟩ φ hφ.norm_le_one).val z = 0 ↔ φ.val z = ζ
    rw [coe_frostmanShift_apply, div_eq_zero_iff, or_iff_left hden, sub_eq_zero]
  rcases isBlaschkeElement_iff.mp hBζ with ⟨u, A, hA, hBeq⟩ | ⟨u, z, hz, hBeq⟩
  · have hBeq' : B = finiteBlaschkeHInfty u hA := hBeq
    by_cases hcard0 : A.card = 0
    · exfalso
      have hA0 : A = ∅ := Multiset.card_eq_zero.mp hcard0
      subst hA0
      have hB_const : B = algebraMap ℂ (HInftyBanachAlg (ball (0 : ℂ) 1)) (u : ℂ) := by
        rw [hBeq']; apply Subtype.ext; ext w
        simp [coe_finiteBlaschkeHInfty_apply, Algebra.algebraMap_eq_smul_one]
      have hφ_eq : frostmanShift ⟨-ζ, by simpa using hζ⟩ B
          (norm_frostmanShift_le_one ⟨ζ, hζ⟩ φ hφ.norm_le_one) = φ :=
        frostmanShift_neg_frostmanShift ⟨ζ, hζ⟩ φ hφ.norm_le_one
      have hφ_eq' : frostmanShift ⟨-ζ, by simpa using hζ⟩
          (algebraMap ℂ (HInftyBanachAlg (ball (0 : ℂ) 1)) (u : ℂ))
          (hB_const ▸ norm_frostmanShift_le_one ⟨ζ, hζ⟩ φ hφ.norm_le_one) = φ := by
        simpa [hB_const] using hφ_eq
      exact not_const_on_ball_of_mapsTo hφ hmaps
        (c := ((u : ℂ) - (-ζ)) / (1 - starRingEnd ℂ (-ζ) * (u : ℂ))) fun w hw ↦ by
          rw [bcfZeroExtend_of_mem _ hw, ← hφ_eq', coe_frostmanShift_apply]
          simp [Algebra.algebraMap_eq_smul_one]
    · by_cases hcard1 : A.card = 1
      · exfalso
        obtain ⟨a, ha_eq⟩ := Multiset.card_eq_one.mp hcard1
        let a' : Complex.UnitDisc := Complex.UnitDisc.mk a (hA a (by simp [ha_eq]))
        let negζ : Complex.UnitDisc := Complex.UnitDisc.mk (-ζ)
          (by simpa using mem_ball_zero_iff.mp hζ)
        let e₁ := TauCeti.unitDiscStandardAutomorphismEquiv u a'
        let e₂ := TauCeti.unitDiscMoebiusEquiv negζ
        obtain ⟨u', a'', heeq⟩ := TauCeti.mem_unitDiscAut_iff.mp (TauCeti.unitDiscAut.mul_mem
          (TauCeti.mem_unitDiscAut_iff.mpr
            ⟨1, negζ, (TauCeti.unitDiscStandardAutomorphismEquiv_one _).symm⟩)
          (TauCeti.mem_unitDiscAut_iff.mpr ⟨u, a', rfl⟩))
        have hφ_eq := frostmanShift_neg_frostmanShift ⟨ζ, hζ⟩ φ hφ.norm_le_one
        refine hnbij ((bijOn_ball_iff_exists_unitDiscStandardAutomorphismEquiv hmaps).mpr
          ⟨u', a'', fun z ↦ ?_⟩)
        have hz_ball : (z : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr z.norm_lt_one
        have hBz : B.val ⟨z.val, hz_ball⟩ = (e₁ z : ℂ) := by
          rw [hBeq', coe_finiteBlaschkeHInfty_apply, ha_eq, blaschkeProduct_def,
            Multiset.map_singleton, Multiset.prod_singleton, blaschkeFactor_def,
            TauCeti.coe_unitDiscStandardAutomorphismEquiv_apply]
          rfl
        have hφz : φ.val ⟨z.val, hz_ball⟩ = ((e₂ * e₁) z : ℂ) := by
          rw [← hφ_eq]
          change (frostmanShift ⟨-ζ, by simpa using hζ⟩ B
            (norm_frostmanShift_le_one ⟨ζ, hζ⟩ φ hφ.norm_le_one)).val ⟨z.val, hz_ball⟩ = _
          rw [coe_frostmanShift_apply, Equiv.Perm.mul_apply, TauCeti.unitDiscMoebiusEquiv_apply,
            TauCeti.coe_unitDiscMoebius, hBz]
          rfl
        rw [hφz, heeq]
      · by_cases hdist : ∃ α ∈ A, ∃ β ∈ A, α ≠ β
        · rcases hdist with ⟨α, hα, β, hβ, hab⟩
          have hα_ball := mem_ball_zero_iff.mpr (hA α hα)
          have hβ_ball := mem_ball_zero_iff.mpr (hA β hβ)
          have hBα : B.val ⟨α, hα_ball⟩ = 0 := by
            rw [hBeq', coe_finiteBlaschkeHInfty_apply]
            exact (blaschkeProduct_eq_zero_iff u
              (isUnitDiscBlaschkeZeros_iff.mpr hA) hα_ball).mpr hα
          have hBβ : B.val ⟨β, hβ_ball⟩ = 0 := by
            rw [hBeq', coe_finiteBlaschkeHInfty_apply]
            exact (blaschkeProduct_eq_zero_iff u
              (isUnitDiscBlaschkeZeros_iff.mpr hA) hβ_ball).mpr hβ
          exact ⟨⟨α, hα_ball⟩, ⟨β, hβ_ball⟩, fun h ↦ hab (congrArg Subtype.val h),
            (hB_zero_iff _).mp hBα, (hB_zero_iff _).mp hBβ⟩
        · exfalso; push Not at hdist
          obtain ⟨a, ha⟩ := Multiset.card_pos_iff_exists_mem.mp (Nat.pos_of_ne_zero hcard0)
          have ha_ball := mem_ball_zero_iff.mpr (hA a ha)
          have hcount : 2 ≤ A.count a := by
            rw [Multiset.eq_replicate.mpr ⟨rfl, fun x hx ↦ hdist x hx a ha⟩,
              Multiset.count_replicate]
            simp only [↓reduceIte]
            omega
          have hdB := hasDerivAt_blaschkeProduct_zero_of_two_le_count u
            (isUnitDiscBlaschkeZeros_iff.mpr hA) hcount
          have hBa : B.val ⟨a, ha_ball⟩ = 0 := by
            rw [hBeq', coe_finiteBlaschkeHInfty_apply]
            exact (blaschkeProduct_eq_zero_iff u
              (isUnitDiscBlaschkeZeros_iff.mpr hA) ha_ball).mpr ha
          have hfa : f a = ζ := by
            rw [show f a = φ.val ⟨a, ha_ball⟩ from bcfZeroExtend_of_mem _ ha_ball]
            exact (hB_zero_iff _).mp hBa
          have hfa_diff := hf_diff.differentiableAt (isOpen_ball.mem_nhds ha_ball)
          have hden_a : 1 - starRingEnd ℂ ζ * f a ≠ 0 := by
            rw [hfa]
            exact TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
              (mem_ball_zero_iff.mp hζ).le (mem_ball_zero_iff.mp hζ)
          have hd_quo := (hfa_diff.hasDerivAt.sub_const ζ).div
            ((hasDerivAt_const a 1).sub (hfa_diff.hasDerivAt.const_mul (starRingEnd ℂ ζ))) hden_a
          have hev : blaschkeProduct u A =ᶠ[𝓝 a]
              fun z ↦ (f z - ζ) / (1 - starRingEnd ℂ ζ * f z) := by
            filter_upwards [isOpen_ball.mem_nhds ha_ball] with z hz
            have hBz : B.val ⟨z, hz⟩ = blaschkeProduct u A z := by
              rw [hBeq', coe_finiteBlaschkeHInfty_apply]
            rw [← hBz]; change _ = (bcfZeroExtend φ.val z - ζ) /
              (1 - starRingEnd ℂ ζ * bcfZeroExtend φ.val z)
            rw [bcfZeroExtend_of_mem _ hz, coe_frostmanShift_apply]
          have hd_eq := (hd_quo.congr_of_eventuallyEq hev).unique hdB
          have hfa' : bcfZeroExtend φ.val a = ζ := hfa
          simp only [Pi.sub_apply, hfa', sub_self, zero_mul, sub_zero,
            div_eq_zero_iff, mul_eq_zero, sq_eq_zero_iff] at hd_eq
          have hda0 : deriv f a = 0 := by
            rcases hd_eq with (hda | hden0) | hden0
            · exact hda
            · exact absurd (hfa ▸ hden0) hden_a
            · exact absurd (hfa ▸ hden0) hden_a
          exact hζ_nc ⟨a, ⟨ha_ball, hda0⟩, hfa⟩
  · have hBeq' : B = blaschkeSeqHInfty u hz := hBeq
    have hlim1 : Tendsto (fun n ↦ ‖z n‖) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hz.2.tendsto_atTop_zero
    obtain ⟨n, hn⟩ := (hlim1.eventually (lt_mem_nhds (mem_ball_zero_iff.mp (hz.1 0)))).exists
    have hne : z 0 ≠ z n := fun h ↦ by rw [h] at hn; exact lt_irrefl _ hn
    exact ⟨⟨z 0, hz.1 0⟩, ⟨z n, hz.1 n⟩, fun h ↦ hne (congrArg Subtype.val h),
      (hB_zero_iff _).mp (by rw [hBeq', coe_blaschkeSeqHInfty_eq_zero_iff]; exact ⟨0, rfl⟩),
      (hB_zero_iff _).mp (by rw [hBeq', coe_blaschkeSeqHInfty_eq_zero_iff]; exact ⟨n, rfl⟩)⟩

end FrostmanTheorem

end Complex

end
