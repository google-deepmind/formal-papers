/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Lorentzian.Chronology

import PaperLib.Geometry.Lorentzian.WickMetric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Chronology Push-Up Lemmas for Locally Lipschitz Causal Curves

Establishes the local and global chronology push-up theorems (`x ≪ y ≤ z → x ≪ z` and
`x ≤ y ≪ z → x ≪ z`) for locally Lipschitz causal curves on smooth time-oriented Lorentzian
manifolds, together with a 2D Minkowski non-vacuity witness, under standard Lean axioms.

## Main declarations

* `Manifold.ChronoLtIn.trans_isLipFutureCausalCurveOn`,
  `Manifold.IsLipFutureCausalCurveOn.trans_chronoLtIn`: local chronology push-up inside an open
  subset `U ⊆ X`.
* `Manifold.ChronoLt.trans_lipCausalLe`, `Manifold.LipCausalLe.trans_chronoLt`: global chronology
  push-up for `ChronoLt` and `LipCausalLe`.
* `Manifold.exists_chronoLt_pushUp_minkowski_witness`: non-vacuity witness on 2D Minkowski space
  showing push-up from chronological + null pairs.

## References

* Gregory J. Galloway, *A note on null distance and causality encoding*, arXiv:2306.17128 (2023)
  (source licensed under CC BY 4.0).
-/

public section

open Bundle Filter MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Manifold NNReal Topology

noncomputable section

namespace Manifold

open TauCeti TauCeti.Manifold

section ChronologyPushUp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  {n : ℕ} {g : ContMDiffNondegenerateMetric (I := I) (M := X)}

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
private def chartTimeFieldPushUp (τ_or : TimeOrientation g) (p₀ : X) (z : E) : E :=
  (trivializationAt E (TangentSpace I) p₀
    ⟨(extChartAt I p₀).symm z, τ_or ((extChartAt I p₀).symm z)⟩).2

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
private theorem continuousOn_chartTimeFieldPushUp (τ_or : TimeOrientation g) (p₀ : X) :
    ContinuousOn (chartTimeFieldPushUp τ_or p₀) (extChartAt I p₀).target := by
  intro z hz
  let triv := trivializationAt E (TangentSpace I) p₀
  have hy_src : (extChartAt I p₀).symm z ∈ (chartAt H p₀).source := by
    simpa [extChartAt_source] using (extChartAt I p₀).map_target hz
  have hmem : TotalSpace.mk' E ((extChartAt I p₀).symm z)
      (τ_or ((extChartAt I p₀).symm z)) ∈ triv.source := by
    rw [triv.mem_source, TangentBundle.trivializationAt_baseSet (I := I) p₀]; exact hy_src
  have hsec : ContinuousWithinAt
      (fun w : E ↦ TotalSpace.mk' E ((extChartAt I p₀).symm w)
        (τ_or ((extChartAt I p₀).symm w))) (extChartAt I p₀).target z :=
    τ_or.contMDiff.continuous.continuousAt.comp_continuousWithinAt
      (continuousOn_extChartAt_symm p₀ z hz)
  exact ContinuousAt.comp_continuousWithinAt (g := fun q : TangentBundle I X ↦ (triv q).2)
    (continuousAt_snd.comp (triv.continuousAt hmem)) hsec

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
private theorem chartTimeFieldPushUp_symmL (τ_or : TimeOrientation g) (p₀ : X) {z : E}
    (hz : z ∈ (extChartAt I p₀).target) :
    (trivializationAt E (TangentSpace I) p₀).symm ((extChartAt I p₀).symm z)
      (chartTimeFieldPushUp τ_or p₀ z) = τ_or ((extChartAt I p₀).symm z) := by
  let triv := trivializationAt E (TangentSpace I) p₀
  have hy_base : (extChartAt I p₀).symm z ∈ triv.baseSet := by
    rw [TangentBundle.trivializationAt_baseSet (I := I) p₀]
    simpa [extChartAt_source] using (extChartAt I p₀).map_target hz
  exact triv.symm_apply_apply_mk hy_base (τ_or ((extChartAt I p₀).symm z))

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
private theorem isFutureTimelikeCurveOnIn_of_chart_contDiffOn (τ_or : TimeOrientation g)
    {U : Set X} (p₀ : X) {ψ : ℝ → E} {a b : ℝ} (hab : a < b) (hψ : ContDiffOn ℝ ∞ ψ (Icc a b))
    (hmaps : ∀ t ∈ Icc a b, ψ t ∈ (extChartAt I p₀).target ∧ (extChartAt I p₀).symm (ψ t) ∈ U)
    (htl : ∀ t ∈ Icc a b,
      let w := derivWithin ψ (Icc a b) t
      g.chartMetric p₀ (ψ t) w w < 0 ∧
        g.chartMetric p₀ (ψ t) (chartTimeFieldPushUp τ_or p₀ (ψ t)) w < 0) :
    IsFutureTimelikeCurveOnIn τ_or U (fun t ↦ (extChartAt I p₀).symm (ψ t)) a b := by
  let e := extChartAt I p₀
  let triv := trivializationAt E (TangentSpace I) p₀
  let γ : ℝ → X := fun t ↦ e.symm (ψ t)
  have hγ_sm : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ (Icc a b) :=
    (contMDiffOn_extChartAt_symm p₀).comp (contMDiffOn_iff_contDiffOn.mpr hψ)
      fun t ht ↦ (hmaps t ht).1
  refine (isFutureTimelikeCurveOnIn_iff _ _ _ _ _).mpr
    ⟨.of_contMDiffOn hab hγ_sm fun t ht ↦ ?_, fun t ht ↦ (hmaps t ht).2⟩
  have hzt : ψ t ∈ e.target := (hmaps t ht).1
  have hyt_src : γ t ∈ (chartAt H p₀).source := by
    simpa [γ, e, extChartAt_source] using e.map_target hzt
  have hyt_base : γ t ∈ triv.baseSet :=
    TangentBundle.trivializationAt_baseSet (I := I) p₀ ▸ hyt_src
  set v : TangentSpace I (γ t) := curveVelocityWithin I γ (Icc a b) t
  have hd_eγ : HasDerivWithinAt (e ∘ γ) (mfderiv I 𝓘(ℝ, E) e (γ t) v) (Icc a b) t :=
    TauCeti.Manifold.hasDerivWithinAt_comp_curve (mdifferentiableAt_extChartAt hyt_src)
      (hasMFDerivWithinAt_curveVelocityWithin (hγ_sm.mdifferentiableOn (by simp) t ht))
  have heq_eγ : EqOn ψ (e ∘ γ) (Icc a b) := fun s hs ↦ (e.right_inv (hmaps s hs).1).symm
  have hw_eq : mfderiv I 𝓘(ℝ, E) e (γ t) v = derivWithin ψ (Icc a b) t :=
    ((hd_eγ.congr heq_eγ (heq_eγ ht)).derivWithin (uniqueDiffOn_Icc hab t ht)).symm
  have hsymm_v : triv.symm (γ t) (derivWithin ψ (Icc a b) t) = v := by
    rw [← hw_eq]
    have hclm : triv.continuousLinearMapAt ℝ (γ t) v = mfderiv I 𝓘(ℝ, E) e (γ t) v :=
      TangentBundle.continuousLinearMapAt_trivializationAt (I := I) hyt_src ▸ rfl
    rw [← hclm, ← Trivialization.symmL_apply (R := ℝ) triv hyt_base]
    exact Trivialization.symmL_continuousLinearMapAt (R := ℝ) triv hyt_base v
  obtain ⟨h1, h2⟩ := htl t ht
  rw [g.chartMetric_apply hzt, hsymm_v] at h1
  rw [g.chartMetric_apply hzt, chartTimeFieldPushUp_symmL τ_or p₀ hzt, hsymm_v] at h2
  exact (isFutureTimelikeVector_iff τ_or (γ t) v).mpr ⟨h1, h2⟩

omit [I.Boundaryless] in
private theorem isFutureTimelikeVector_chord_of_ae (hg : IsLorentzianMetric n g)
    (τ_or : TimeOrientation g) (q₀ : X) (Φ : E →L[ℝ] TangentSpace I q₀) {ψ : ℝ → E}
    {s₀ s₁ : ℝ} (hs : s₀ < s₁) {K : ℝ≥0} (hlip : LipschitzOnWith K ψ (Icc s₀ s₁)) {v : ℝ → E}
    (hae : ∀ᵐ t ∂(volume.restrict (Ioc s₀ s₁)),
      HasDerivAt ψ (v t) t ∧ IsFutureTimelikeVector τ_or q₀ (Φ (v t))) :
    IsFutureTimelikeVector τ_or q₀ (Φ (ψ s₁ - ψ s₀)) := by
  have hpair : ∀ N : TangentSpace I q₀,
      IsFutureCausalVector τ_or q₀ N → g q₀ N (Φ (ψ s₁ - ψ s₀)) < 0 := fun N hN ↦ by
    let ℓ : E →L[ℝ] ℝ := -((g q₀ N).comp Φ)
    have hlip_ℓ : LipschitzOnWith (‖ℓ‖₊ * K) (ℓ ∘ ψ) (uIcc s₀ s₁) := by
      rw [uIcc_of_le hs.le]; exact ℓ.lipschitzWith.comp_lipschitzOnWith hlip
    have hac := hlip_ℓ.absolutelyContinuousOnInterval
    have hae_pos : ∀ᵐ t ∂(volume.restrict (Ioc s₀ s₁)), 0 < deriv (ℓ ∘ ψ) t :=
      hae.mono fun t ⟨hd, hft⟩ ↦ by
        rw [(ℓ.hasFDerivAt.comp_hasDerivAt t hd).deriv]
        change 0 < -((g q₀ N) (Φ (v t)))
        rw [g.apply_comm q₀ N (Φ (v t))]
        exact neg_pos.mpr (hg.apply_neg_of_isFutureTimelikeVector hft hN)
    have hint : IntegrableOn (deriv (ℓ ∘ ψ)) (Ioc s₀ s₁) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hs.le).mp hac.intervalIntegrable_deriv
    have hpos : 0 < ∫ t in Ioc s₀ s₁, deriv (ℓ ∘ ψ) t := by
      rw [setIntegral_pos_iff_support_of_nonneg_ae (hae_pos.mono fun _ h ↦ h.le) hint]
      have hle : volume (Ioc s₀ s₁) ≤ volume (Function.support (deriv (ℓ ∘ ψ)) ∩ Ioc s₀ s₁) :=
        measure_mono_ae (((ae_restrict_iff' measurableSet_Ioc).mp hae_pos).mono fun _ ht hm ↦
          ⟨(ht hm).ne', hm⟩)
      exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hs)).trans_le (by rwa [Real.volume_Ioc] at hle)
    rw [← intervalIntegral.integral_of_le hs.le, hac.integral_deriv_eq_sub] at hpos
    have hcalc : (ℓ ∘ ψ) s₁ - (ℓ ∘ ψ) s₀ = -g q₀ N (Φ (ψ s₁ - ψ s₀)) := by
      simp only [ℓ, Function.comp_apply, neg_apply, ContinuousLinearMap.comp_apply, map_sub]; ring
    linarith
  set V : TangentSpace I q₀ := Φ (ψ s₁ - ψ s₀)
  set T : TangentSpace I q₀ := τ_or q₀
  have hTV : g q₀ T V < 0 := hpair T (τ_or.isFutureTimelikeVector_self q₀).isFutureCausalVector
  have hTT : g q₀ T T < 0 := τ_or.timelike q₀
  set a₀ : ℝ := -g q₀ T T
  have ha₀ : 0 < a₀ := neg_pos.mpr hTT
  set α : ℝ := (-g q₀ T V) / a₀
  have hα : 0 < α := div_pos (neg_pos.mpr hTV) ha₀
  set P : TangentSpace I q₀ := V - α • T
  have hperp : g q₀ T P = 0 := by
    simp only [P, map_sub, map_smul, smul_eq_mul, α, a₀]; field_simp [hTT.ne]; ring
  have hsplit : g q₀ V V = -a₀ * α ^ 2 + g q₀ P P := by
    conv_lhs => rw [show V = α • T + P by simp [P]]
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hperp, g.apply_comm q₀ P T,
      a₀]; ring
  refine (isFutureTimelikeVector_iff τ_or q₀ V).mpr ⟨?_, hTV⟩
  by_cases hP0 : P = 0
  · rw [hsplit, hP0, map_zero, add_zero, neg_mul]
    exact neg_lt_zero.mpr (mul_pos ha₀ (sq_pos_of_pos hα))
  · have hp : 0 < g q₀ P P := hg.pos_of_ortho_timelike hTT hperp hP0
    let N : TangentSpace I q₀ := (Real.sqrt a₀)⁻¹ • T + (Real.sqrt (g q₀ P P))⁻¹ • P
    have hsa : 0 < Real.sqrt a₀ := Real.sqrt_pos.mpr ha₀
    have hsp : 0 < Real.sqrt (g q₀ P P) := Real.sqrt_pos.mpr hp
    have hNN : g q₀ N N = 0 := by
      simp only [N, map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hperp,
        g.apply_comm q₀ P T, mul_zero, add_zero, zero_add]
      have h1 : (Real.sqrt a₀)⁻¹ * ((Real.sqrt a₀)⁻¹ * g q₀ T T) = -1 := by
        have hsq := Real.sq_sqrt ha₀.le
        have hT' : g q₀ T T = -a₀ := by dsimp [a₀]; ring
        rw [hT']; field_simp [hsa.ne']; nlinarith
      have h2 : (Real.sqrt (g q₀ P P))⁻¹ * ((Real.sqrt (g q₀ P P))⁻¹ * g q₀ P P) = 1 := by
        have hsq := Real.sq_sqrt hp.le; field_simp [hsp.ne']; nlinarith
      linarith
    have hTN : g q₀ T N < 0 := by
      simp only [N, map_add, map_smul, smul_eq_mul, hperp, mul_zero, add_zero]
      have hT' : g q₀ T T = -a₀ := by dsimp [a₀]; ring
      rw [hT', ← neg_mul_eq_mul_neg]
      exact neg_lt_zero.mpr (by positivity)
    have hNV := hpair N ((isFutureCausalVector_iff τ_or q₀ N).mpr ⟨hNN.le, hTN⟩)
    have hNV_eq : g q₀ N V = -Real.sqrt a₀ * α + Real.sqrt (g q₀ P P) := by
      conv_lhs => rw [show V = α • T + P by simp [P]]
      simp only [N, map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hperp,
        g.apply_comm q₀ P T, mul_zero, add_zero, zero_add]
      have hT' : g q₀ T T = -a₀ := by dsimp [a₀]; ring
      rw [hT']
      have h1 : (Real.sqrt a₀)⁻¹ * (α * -a₀) = -Real.sqrt a₀ * α := by
        have hsq := Real.sq_sqrt ha₀.le; field_simp [hsa.ne']; nlinarith
      have h2 : (Real.sqrt (g q₀ P P))⁻¹ * g q₀ P P = Real.sqrt (g q₀ P P) := by
        have hsq := Real.sq_sqrt hp.le; field_simp [hsp.ne']; nlinarith
      linarith
    have hlt_sqrt : Real.sqrt (g q₀ P P) < Real.sqrt a₀ * α := by linarith
    have hlt_sq : g q₀ P P < a₀ * α ^ 2 := by
      have hsq1 := mul_self_lt_mul_self hsp.le hlt_sqrt
      rwa [Real.mul_self_sqrt hp.le, mul_mul_mul_comm, Real.mul_self_sqrt ha₀.le, ← sq] at hsq1
    linarith

omit [I.Boundaryless] in
private theorem isFutureTimelikeVector_of_chart_neg (hg : IsLorentzianMetric n g)
    (τ_or : TimeOrientation g) (p₀ : X) {z T₀ v : E} (hz : z ∈ (extChartAt I p₀).target)
    (hTT : g.chartMetric p₀ z T₀ T₀ < 0)
    (hchartT : g.chartMetric p₀ z (chartTimeFieldPushUp τ_or p₀ z) T₀ < 0)
    (hvv : g.chartMetric p₀ z v v < 0) (hTv : g.chartMetric p₀ z T₀ v < 0) :
    IsFutureTimelikeVector τ_or ((extChartAt I p₀).symm z)
      ((trivializationAt E (TangentSpace I) p₀).symmL ℝ ((extChartAt I p₀).symm z) v) := by
  let q := (extChartAt I p₀).symm z
  let triv := trivializationAt E (TangentSpace I) p₀
  have hq_base : q ∈ triv.baseSet := by
    rw [TangentBundle.trivializationAt_baseSet (I := I) p₀]
    simpa [q, extChartAt_source] using (extChartAt I p₀).map_target hz
  let Φ : E →L[ℝ] TangentSpace I q := triv.symmL ℝ q
  have hΦ : ∀ w : E, Φ w = triv.symm q w := fun w ↦ Trivialization.symmL_apply triv hq_base w
  have hT_ft : IsFutureTimelikeVector τ_or q (Φ T₀) :=
    (isFutureTimelikeVector_iff τ_or q (Φ T₀)).mpr ⟨by rwa [hΦ, ← g.chartMetric_apply hz],
      by rwa [hΦ, ← chartTimeFieldPushUp_symmL τ_or p₀ hz, ← g.chartMetric_apply hz]⟩
  have hvv_q : g q (Φ v) (Φ v) < 0 := by rwa [hΦ, ← g.chartMetric_apply hz]
  have hTv_q : g q (Φ T₀) (Φ v) < 0 := by rwa [hΦ, hΦ, ← g.chartMetric_apply hz]
  have h_causal : IsCausalVector g q (Φ v) :=
    ((isTimelikeVector_iff g q (Φ v)).mpr hvv_q).isCausalVector
  rcases hg.isFutureCausalVector_or_neg τ_or h_causal with ⟨hfc, _⟩ | ⟨hfc_neg, _⟩
  · exact (isFutureTimelikeVector_iff τ_or q (Φ v)).mpr
      ⟨hvv_q, ((isFutureCausalVector_iff τ_or q (Φ v)).mp hfc).2⟩
  · exfalso
    have hneg := hg.apply_neg_of_isFutureTimelikeVector hT_ft hfc_neg
    rw [map_neg] at hneg; linarith

private theorem exists_chart_pushUp_constants (hg : IsLorentzianMetric n g)
    (τ_or : TimeOrientation g) {U : Set X} (hU : IsOpen U) {p₀ : X} (hp₀ : p₀ ∈ U) :
    let e := extChartAt I p₀
    let z₀ := e p₀
    let T₀ := chartTimeFieldPushUp τ_or p₀ z₀
    ∃ (r L a₀ c₁ : ℝ), 0 < r ∧ 0 < L ∧ 0 < a₀ ∧ 0 < c₁ ∧
      Metric.ball z₀ r ⊆ e.target ∩ e.symm ⁻¹' U ∧
      (∀ z₁ ∈ Metric.ball z₀ r, ∀ z₂ ∈ Metric.ball z₀ r,
        ‖g.chartMetric p₀ z₁ - g.chartMetric p₀ z₂‖ ≤ L * ‖z₁ - z₂‖) ∧
      (∀ z ∈ Metric.ball z₀ r,
        g.chartMetric p₀ z T₀ T₀ ≤ -a₀ ∧
        g.chartMetric p₀ z (chartTimeFieldPushUp τ_or p₀ z) T₀ ≤ -a₀) ∧
      (∀ y ∈ e.source, e y ∈ Metric.ball z₀ r → ∀ v : TangentSpace I y,
        IsFutureCausalVector τ_or y v →
        let w : E := mfderiv I 𝓘(ℝ, E) e y v
        g.chartMetric p₀ (e y) w w ≤ 0 ∧ g.chartMetric p₀ (e y) T₀ w ≤ -c₁ * ‖w‖) := by
  let e := extChartAt I p₀
  let triv := trivializationAt E (TangentSpace I) p₀
  let z₀ := e p₀
  let T₀ := chartTimeFieldPushUp τ_or p₀ z₀
  have hz₀_tgt : z₀ ∈ e.target := mem_extChartAt_target p₀
  have hB₀_T₀ : g.chartMetric p₀ z₀ T₀ T₀ < 0 := by
    rw [g.chartMetric_apply hz₀_tgt, chartTimeFieldPushUp_symmL τ_or p₀ hz₀_tgt, extChartAt_to_inv]
    exact τ_or.timelike p₀
  let a₀ : ℝ := -g.chartMetric p₀ z₀ T₀ T₀ / 2
  have ha₀_pos : 0 < a₀ := by dsimp [a₀]; linarith
  have hB_cd : ContDiffAt ℝ ∞ (g.chartMetric p₀) z₀ :=
    (g.contDiffOn_chartMetric p₀).contDiffAt (extChartAt_target_mem_nhds p₀)
  obtain ⟨K_B, V_B, hV_B, hlip_B⟩ := (hB_cd.of_le (by simp)).exists_lipschitzOnWith
  let L : ℝ := (K_B : ℝ) + 1
  have hL_pos : 0 < L := by positivity
  have hB_at : ContinuousAt (g.chartMetric p₀) z₀ := hB_cd.continuousAt
  have hT_at : ContinuousAt (chartTimeFieldPushUp τ_or p₀) z₀ :=
    (continuousOn_chartTimeFieldPushUp τ_or p₀).continuousAt (extChartAt_target_mem_nhds p₀)
  have h_nhds : (e.target ∩ e.symm ⁻¹' U) ∩ V_B ∩
      {z | g.chartMetric p₀ z T₀ T₀ < -a₀} ∩
      {z | g.chartMetric p₀ z (chartTimeFieldPushUp τ_or p₀ z) T₀ < -a₀} ∈ 𝓝 z₀ := by
    refine inter_mem (inter_mem (inter_mem ?_ hV_B) ?_) ?_
    · exact inter_mem (extChartAt_target_mem_nhds p₀)
        ((continuousAt_extChartAt_symm p₀).preimage_mem_nhds
          (hU.mem_nhds (by simpa only [z₀, extChartAt_to_inv] using hp₀)))
    · exact ((hB_at.clm_apply continuousAt_const).clm_apply continuousAt_const).eventually
        (Iio_mem_nhds (by dsimp [a₀]; linarith))
    · exact ((hB_at.clm_apply hT_at).clm_apply continuousAt_const).eventually
        (Iio_mem_nhds (by dsimp [T₀, a₀]; linarith))
  obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.mem_nhds_iff.mp h_nhds
  let r : ℝ := r₁ / 2
  have hr_pos : 0 < r := half_pos hr₁_pos
  have hcb_sub : Metric.closedBall z₀ r ⊆ Metric.ball z₀ r₁ :=
    Metric.closedBall_subset_ball (half_lt_self hr₁_pos)
  let S : Set (E × E) := Metric.closedBall z₀ r ×ˢ Metric.sphere (0 : E) 1
  have hS_comp : IsCompact S := (isCompact_closedBall z₀ r).prod (isCompact_sphere 0 1)
  have hfst_tgt : MapsTo Prod.fst S e.target := fun p hp ↦ (hr₁_sub (hcb_sub hp.1)).1.1.1.1
  have hB_S : ContinuousOn (fun p : E × E ↦ g.chartMetric p₀ p.1) S :=
    (g.contDiffOn_chartMetric p₀).continuousOn.comp continuousOn_fst hfst_tgt
  have hT_S : ContinuousOn (fun p : E × E ↦ chartTimeFieldPushUp τ_or p₀ p.1) S :=
    (continuousOn_chartTimeFieldPushUp τ_or p₀).comp continuousOn_fst hfst_tgt
  let f₁ : E × E → ℝ := fun p ↦ g.chartMetric p₀ p.1 p.2 p.2
  let f₂ : E × E → ℝ := fun p ↦ g.chartMetric p₀ p.1 (chartTimeFieldPushUp τ_or p₀ p.1) p.2
  let f₃ : E × E → ℝ := fun p ↦ g.chartMetric p₀ p.1 T₀ p.2
  have hf_max : ContinuousOn (fun p ↦ max (f₁ p) (f₂ p)) S :=
    ((hB_S.clm_apply continuousOn_snd).clm_apply continuousOn_snd).sup
      ((hB_S.clm_apply hT_S).clm_apply continuousOn_snd)
  have hf₃_cont : ContinuousOn f₃ S :=
    (hB_S.clm_apply continuousOn_const).clm_apply continuousOn_snd
  let Z : Set (E × E) := {p ∈ S | max (f₁ p) (f₂ p) ≤ 0}
  have hZ_comp : IsCompact Z := hS_comp.of_isClosed_subset
    (hf_max.preimage_isClosed_of_isClosed hS_comp.isClosed isClosed_Iic) fun _ hp ↦ hp.1
  have hf₃_neg : ∀ p ∈ Z, f₃ p < 0 := by
    rintro ⟨z, u⟩ ⟨⟨hz_cb, hu_sp⟩, hmax⟩
    have hz_r₁ := hcb_sub hz_cb
    have hz_tgt : z ∈ e.target := (hr₁_sub hz_r₁).1.1.1.1
    let q := e.symm z
    have hq_base : q ∈ triv.baseSet := by
      rw [TangentBundle.trivializationAt_baseSet (I := I) p₀]
      simpa [q, e, extChartAt_source] using e.map_target hz_tgt
    let Φ : E →L[ℝ] TangentSpace I q := triv.symmL ℝ q
    have hΦ : ∀ w : E, Φ w = triv.symm q w := fun w ↦ Trivialization.symmL_apply triv hq_base w
    have hT_ft : IsFutureTimelikeVector τ_or q (Φ T₀) :=
      (isFutureTimelikeVector_iff τ_or q (Φ T₀)).mpr
        ⟨by rw [hΦ, ← g.chartMetric_apply hz_tgt]
            exact ((hr₁_sub hz_r₁).1.2).trans (neg_lt_zero.mpr ha₀_pos),
          by rw [hΦ, ← chartTimeFieldPushUp_symmL τ_or p₀ hz_tgt, ← g.chartMetric_apply hz_tgt]
             exact ((hr₁_sub hz_r₁).2).trans (neg_lt_zero.mpr ha₀_pos)⟩
    have hu_ne : u ≠ 0 := fun h0 ↦ by simpa [h0] using Metric.mem_sphere.mp hu_sp
    have hΦu_ne : Φ u ≠ 0 := fun h0 ↦ hu_ne <| by
      have h1 := congrArg (triv.continuousLinearMapAt ℝ q) h0
      rwa [Trivialization.continuousLinearMapAt_symmL triv hq_base, map_zero] at h1
    have hu1 : g q (Φ u) (Φ u) ≤ 0 := by
      rw [hΦ, ← g.chartMetric_apply hz_tgt]; exact (le_max_left _ _).trans hmax
    have hu2 : g q (τ_or q) (Φ u) ≤ 0 := by
      rw [hΦ, ← chartTimeFieldPushUp_symmL τ_or p₀ hz_tgt, ← g.chartMetric_apply hz_tgt]
      exact (le_max_right _ _).trans hmax
    have hcausal : IsCausalVector g q (Φ u) := (isCausalVector_iff g q (Φ u)).mpr ⟨hu1, hΦu_ne⟩
    rcases hg.isFutureCausalVector_or_neg τ_or hcausal with ⟨hfc, _⟩ | ⟨hfc_neg, _⟩
    · dsimp [f₃]; rw [g.chartMetric_apply hz_tgt, ← hΦ, ← hΦ]
      exact hg.apply_neg_of_isFutureTimelikeVector hT_ft hfc
    · exfalso
      have hneg := ((isFutureCausalVector_iff τ_or q (-Φ u)).mp hfc_neg).2
      rw [map_neg] at hneg; linarith
  obtain ⟨c₁, hc₁_pos, hc₁_bound⟩ : ∃ c₁ > 0, ∀ p ∈ Z, f₃ p ≤ -c₁ := by
    by_cases hZ : Z.Nonempty
    · obtain ⟨p_max, hp_max, hmax_on⟩ :=
        hZ_comp.exists_isMaxOn hZ (hf₃_cont.mono fun _ hp ↦ hp.1)
      refine ⟨-f₃ p_max, neg_pos.mpr (hf₃_neg p_max hp_max), fun p hp ↦ ?_⟩
      have hle : f₃ p ≤ f₃ p_max := hmax_on hp
      linarith
    · exact ⟨1, one_pos, fun p hp ↦ (hZ ⟨p, hp⟩).elim⟩
  refine ⟨r, L, a₀, c₁, hr_pos, hL_pos, ha₀_pos, hc₁_pos,
    fun z hz ↦ (hr₁_sub (hcb_sub (Metric.ball_subset_closedBall hz))).1.1.1,
    fun z₁ hz₁ z₂ hz₂ ↦ ?_, fun z hz ↦ ?_, fun y hy_src hy_ball v hv ↦ ?_⟩
  · have h1 := (hr₁_sub (hcb_sub (Metric.ball_subset_closedBall hz₁))).1.1.2
    have h2 := (hr₁_sub (hcb_sub (Metric.ball_subset_closedBall hz₂))).1.1.2
    have hd := hlip_B.dist_le_mul z₁ h1 z₂ h2
    rw [dist_eq_norm, dist_eq_norm] at hd
    exact hd.trans (mul_le_mul_of_nonneg_right (by dsimp [L]; linarith) (norm_nonneg _))
  · have hm := hr₁_sub (hcb_sub (Metric.ball_subset_closedBall hz))
    exact ⟨hm.1.2.le, hm.2.le⟩
  · have hy_chart : y ∈ (chartAt H p₀).source := by simpa [e, extChartAt_source] using hy_src
    have hy_base : y ∈ triv.baseSet := TangentBundle.trivializationAt_baseSet (I := I) p₀ ▸ hy_chart
    set w : E := mfderiv I 𝓘(ℝ, E) e y v
    have hsymm_w : triv.symm y w = v := by
      have hclm : triv.continuousLinearMapAt ℝ y v = w :=
        TangentBundle.continuousLinearMapAt_trivializationAt (I := I) hy_chart ▸ rfl
      rw [← hclm, ← Trivialization.symmL_apply (R := ℝ) triv hy_base]
      exact Trivialization.symmL_continuousLinearMapAt (R := ℝ) triv hy_base v
    obtain ⟨hv1, hv2⟩ := (isFutureCausalVector_iff τ_or y v).mp hv
    have hey_tgt : e y ∈ e.target := e.map_source hy_src
    have hww : g.chartMetric p₀ (e y) w w ≤ 0 := by
      rw [g.chartMetric_extChartAt_apply hy_src, hsymm_w]; exact hv1
    have hTw_chart : g.chartMetric p₀ (e y) (chartTimeFieldPushUp τ_or p₀ (e y)) w ≤ 0 := by
      rw [g.chartMetric_apply hey_tgt, chartTimeFieldPushUp_symmL τ_or p₀ hey_tgt,
        e.left_inv hy_src, hsymm_w]; exact hv2.le
    refine ⟨hww, ?_⟩
    by_cases hw0 : w = 0
    · simp [hw0]
    · let u : E := ‖w‖⁻¹ • w
      have hu_sp : u ∈ Metric.sphere (0 : E) 1 := by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg w)),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw0)]
      have hinv_nn : 0 ≤ ‖w‖⁻¹ := inv_nonneg.mpr (norm_nonneg w)
      have hpZ : (e y, u) ∈ Z := ⟨⟨Metric.ball_subset_closedBall hy_ball, hu_sp⟩, max_le
        (by dsimp [f₁, u]; simp only [map_smul, smul_apply, smul_eq_mul]
            exact mul_nonpos_of_nonneg_of_nonpos hinv_nn
              (mul_nonpos_of_nonneg_of_nonpos hinv_nn hww))
        (by dsimp [f₂, u]; simp only [map_smul, smul_eq_mul]
            exact mul_nonpos_of_nonneg_of_nonpos hinv_nn hTw_chart)⟩
      have hb := hc₁_bound (e y, u) hpZ
      dsimp [f₃, u] at hb
      rw [map_smul, smul_eq_mul, ← div_eq_inv_mul,
        div_le_iff₀ (norm_pos_iff.mpr hw0)] at hb
      exact hb

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
private theorem norm_le_of_hasDerivAt_of_lipschitzOnWith {ψ : ℝ → E} {s₀ s₁ t : ℝ} {w : E}
    {C : ℝ≥0} (ht : t ∈ Ioo s₀ s₁) (hd : HasDerivAt ψ w t)
    (hlip : LipschitzOnWith C ψ (Icc s₀ s₁)) : ‖w‖ ≤ C := by
  refine le_of_tendsto hd.tendsto_slope_zero_right.norm ?_
  filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr ht.2)] with h hh
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hh.1.le), ← div_eq_inv_mul,
    div_le_iff₀ hh.1]
  have hd_lip := hlip.dist_le_mul (t + h) ⟨by linarith [ht.1, hh.1], by linarith [hh.2]⟩
    t (Ioo_subset_Icc_self ht)
  simpa only [dist_eq_norm, add_sub_cancel_left, Real.norm_of_nonneg hh.1.le] using hd_lip

omit [I.Boundaryless] in
private theorem chronoLtIn_partition_of_ae_chart_neg (hg : IsLorentzianMetric n g)
    (τ_or : TimeOrientation g) {U : Set X} (p₀ : X) {T₀ : E}
    {r L a₀ η₁ M_v s₀ s₁ : ℝ} {K_t : ℝ≥0} {ψt : ℝ → E}
    (hr_pos : 0 < r) (hL_pos : 0 < L) (ha₀_pos : 0 < a₀) (hη₁_pos : 0 < η₁)
    (hMv_pos : 0 < M_v) (hs₀₁ : s₀ < s₁)
    (hr_sub : Metric.ball (extChartAt I p₀ p₀) r ⊆
      (extChartAt I p₀).target ∩ (extChartAt I p₀).symm ⁻¹' U)
    (hB_lip : ∀ z₁ ∈ Metric.ball (extChartAt I p₀ p₀) r,
      ∀ z₂ ∈ Metric.ball (extChartAt I p₀ p₀) r,
        ‖g.chartMetric p₀ z₁ - g.chartMetric p₀ z₂‖ ≤ L * ‖z₁ - z₂‖)
    (hT₀_neg : ∀ z ∈ Metric.ball (extChartAt I p₀ p₀) r,
      g.chartMetric p₀ z T₀ T₀ ≤ -a₀ ∧
      g.chartMetric p₀ z (chartTimeFieldPushUp τ_or p₀ z) T₀ ≤ -a₀)
    (hψt_ball2 : ∀ t ∈ Icc s₀ s₁, ψt t ∈ Metric.ball (extChartAt I p₀ p₀) (r / 2))
    (hψt_lip : LipschitzOnWith K_t ψt (Icc s₀ s₁))
    (hae_ψt : ∀ᵐ t ∂(volume.restrict (Ioo s₀ s₁)), ∃ vt : E,
      HasDerivAt ψt vt t ∧ ‖vt‖ ≤ M_v ∧
      g.chartMetric p₀ (ψt t) vt vt ≤ -2 * η₁ ∧
      g.chartMetric p₀ (ψt t) T₀ vt ≤ -2 * η₁) :
    ChronoLtIn τ_or U ((extChartAt I p₀).symm (ψt s₀)) ((extChartAt I p₀).symm (ψt s₁)) := by
  classical
  let e := extChartAt I p₀
  let triv := trivializationAt E (TangentSpace I) p₀
  let z₀ := e p₀
  have hLM_pos : 0 < L * M_v ^ 2 := mul_pos hL_pos (sq_pos_of_pos hMv_pos)
  have hLTM_pos : 0 < L * (‖T₀‖ + 1) * M_v :=
    mul_pos (mul_pos hL_pos (by linarith only [norm_nonneg T₀])) hMv_pos
  let ρ : ℝ := min (r / 4) (min (η₁ / (L * M_v ^ 2)) (η₁ / (L * (‖T₀‖ + 1) * M_v)))
  have hρ_pos : 0 < ρ := lt_min (div_pos hr_pos (by norm_num))
    (lt_min (div_pos hη₁_pos hLM_pos) (div_pos hη₁_pos hLTM_pos))
  let N : ℕ := Nat.ceil ((s₁ - s₀) * ((K_t : ℝ) + 1) / (ρ / 2)) + 1
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.succ_pos _)
  let Δ : ℝ := (s₁ - s₀) / N
  have hΔ_pos : 0 < Δ := div_pos (sub_pos.mpr hs₀₁) hN_pos
  have hKΔ_lt : (K_t : ℝ) * Δ < ρ / 2 := by
    have hceil : (s₁ - s₀) * ((K_t : ℝ) + 1) / (ρ / 2) < N := by
      calc (s₁ - s₀) * ((K_t : ℝ) + 1) / (ρ / 2)
          ≤ Nat.ceil ((s₁ - s₀) * ((K_t : ℝ) + 1) / (ρ / 2)) := Nat.le_ceil _
        _ < N := by dsimp [N]; norm_cast; exact Nat.lt_succ_self _
    have hmul : (s₁ - s₀) * ((K_t : ℝ) + 1) < N * (ρ / 2) :=
      (div_lt_iff₀ (half_pos hρ_pos)).mp hceil
    have hΔ1 : ((K_t : ℝ) + 1) * Δ < ρ / 2 := by
      dsimp [Δ]; rw [mul_div_assoc', div_lt_iff₀ hN_pos]; linarith only [hmul]
    exact (mul_le_mul_of_nonneg_right (by linarith only : (K_t : ℝ) ≤ (K_t : ℝ) + 1)
      hΔ_pos.le).trans_lt hΔ1
  let τ : ℕ → ℝ := fun j ↦ s₀ + j * Δ
  have hτ_sub : ∀ {j : ℕ}, j < N → Icc (τ j) (τ (j + 1)) ⊆ Icc s₀ s₁ := fun {j} hj t ht ↦ by
    refine ⟨?_, ?_⟩
    · have : 0 ≤ (j : ℝ) * Δ := mul_nonneg (Nat.cast_nonneg j) hΔ_pos.le
      dsimp [τ] at ht; linarith only [ht.1, this]
    · have hj1 : ((j + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.succ_le_of_lt hj
      have hNΔ : (N : ℝ) * Δ = s₁ - s₀ := mul_div_cancel₀ _ hN_pos.ne'
      have hle : ((j + 1 : ℕ) : ℝ) * Δ ≤ s₁ - s₀ :=
        (mul_le_mul_of_nonneg_right hj1 hΔ_pos.le).trans_eq hNΔ
      dsimp [τ] at ht; linarith only [ht.2, hle]
  have hstep_j : ∀ j < N,
      ChronoLtIn τ_or U (e.symm (ψt (τ j))) (e.symm (ψt (τ (j + 1)))) := fun j hj ↦ by
    have hτ_lt : τ j < τ (j + 1) := by dsimp [τ]; push_cast; linarith only [hΔ_pos]
    let d_j : E := ψt (τ (j + 1)) - ψt (τ j)
    let seg : ℝ → E := fun s ↦ ψt (τ j) + ((s - τ j) / Δ) • d_j
    have hd_j_lt : ‖d_j‖ < ρ / 2 := by
      have hlip_j := (lipschitzOnWith_iff_norm_sub_le.mp hψt_lip)
        (hτ_sub hj (right_mem_Icc.mpr hτ_lt.le)) (hτ_sub hj (left_mem_Icc.mpr hτ_lt.le))
      have hdiff_τ : ‖τ (j + 1) - τ j‖ = Δ := by
        have : τ (j + 1) - τ j = Δ := by dsimp [τ]; push_cast; ring
        rw [this, Real.norm_of_nonneg hΔ_pos.le]
      rw [hdiff_τ] at hlip_j
      exact hlip_j.trans_lt hKΔ_lt
    have hseg_dist : ∀ s ∈ Icc (τ j) (τ (j + 1)), ‖seg s - ψt (τ j)‖ < ρ / 2 := fun s hs ↦ by
      have h0 : 0 ≤ (s - τ j) / Δ := div_nonneg (sub_nonneg.mpr hs.1) hΔ_pos.le
      have h1 : (s - τ j) / Δ ≤ 1 :=
        (div_le_one hΔ_pos).mpr (by dsimp [τ] at hs ⊢; push_cast at hs; linarith only [hs.2])
      simp only [seg, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg h0]
      exact ((mul_le_mul_of_nonneg_right h1 (norm_nonneg _)).trans_eq (one_mul _)).trans_lt hd_j_lt
    have hseg_ball : ∀ s ∈ Icc (τ j) (τ (j + 1)), seg s ∈ Metric.ball z₀ r := fun s hs ↦ by
      rw [Metric.mem_ball, dist_eq_norm]
      have h1_ball := hψt_ball2 (τ j) (hτ_sub hj (left_mem_Icc.mpr hτ_lt.le))
      rw [Metric.mem_ball, dist_eq_norm] at h1_ball
      change ‖ψt (τ j) - z₀‖ < r / 2 at h1_ball
      have h2 := hseg_dist s hs
      have hρ_r4 : ρ ≤ r / 4 := min_le_left _ _
      calc ‖seg s - z₀‖ = ‖(seg s - ψt (τ j)) + (ψt (τ j) - z₀)‖ := by abel_nf
        _ ≤ ‖seg s - ψt (τ j)‖ + ‖ψt (τ j) - z₀‖ := norm_add_le _ _
        _ < r := by linarith only [h1_ball, h2, hρ_r4, hr_pos]
    have hseg_sm : ContDiffOn ℝ ∞ seg (Icc (τ j) (τ (j + 1))) :=
      contDiffOn_const.add
        (((contDiff_id.sub contDiff_const).div_const Δ).smul contDiff_const).contDiffOn
    have hseg_deriv : ∀ s ∈ Icc (τ j) (τ (j + 1)),
        derivWithin seg (Icc (τ j) (τ (j + 1))) s = Δ⁻¹ • d_j := fun s hs ↦ by
      have hlin : HasDerivAt (fun t : ℝ ↦ (t - τ j) / Δ) (Δ⁻¹) s := by
        simpa only [one_div] using ((hasDerivAt_id' s).sub_const (τ j)).div_const Δ
      have hd0 : HasDerivAt seg (0 + Δ⁻¹ • d_j) s :=
        ((hasDerivAt_const s (ψt (τ j))).add (hlin.smul_const d_j)).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ rfl)
      rw [zero_add] at hd0
      exact hd0.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hτ_lt s hs)
    have hcurve_j := isFutureTimelikeCurveOnIn_of_chart_contDiffOn τ_or p₀ hτ_lt hseg_sm
      (fun s hs ↦ hr_sub (hseg_ball s hs)) fun s hs ↦ by
        rw [hseg_deriv s hs]
        let z := seg s
        have hz_ball := hseg_ball s hs
        have hz_tgt : z ∈ e.target := (hr_sub hz_ball).1
        let q₀ := e.symm z
        have hq₀_base : q₀ ∈ triv.baseSet := by
          rw [TangentBundle.trivializationAt_baseSet (I := I) p₀]
          simpa [q₀, e, extChartAt_source] using e.map_target hz_tgt
        let Φ : E →L[ℝ] TangentSpace I q₀ := triv.symmL ℝ q₀
        have hΦ : ∀ w : E, Φ w = triv.symm q₀ w :=
          fun w ↦ Trivialization.symmL_apply triv hq₀_base w
        have hae_j : ∀ᵐ t ∂(volume.restrict (Ioc (τ j) (τ (j + 1)))),
            ∃ vt : E, HasDerivAt ψt vt t ∧
              IsFutureTimelikeVector τ_or q₀ (Φ vt) := by
          rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
          have hsub_oo : Ioo (τ j) (τ (j + 1)) ⊆ Ioo s₀ s₁ := fun t ht ↦
            ⟨(hτ_sub hj (left_mem_Icc.mpr hτ_lt.le)).1.trans_lt ht.1,
              ht.2.trans_le (hτ_sub hj (right_mem_Icc.mpr hτ_lt.le)).2⟩
          filter_upwards [ae_mono (Measure.restrict_mono hsub_oo le_rfl) hae_ψt,
            ae_restrict_mem measurableSet_Ioo] with t ⟨vt, hd_vt, hvt_norm, hvv, hTv⟩ ht
          refine ⟨vt, hd_vt, ?_⟩
          have ht_j : t ∈ Icc (τ j) (τ (j + 1)) := Ioo_subset_Icc_self ht
          have ht_dist : ‖ψt t - ψt (τ j)‖ < ρ / 2 := by
            have hl := (lipschitzOnWith_iff_norm_sub_le.mp hψt_lip)
              (hτ_sub hj ht_j) (hτ_sub hj (left_mem_Icc.mpr hτ_lt.le))
            have hd_t : ‖t - τ j‖ ≤ Δ := by
              rw [Real.norm_of_nonneg (sub_nonneg.mpr ht_j.1)]
              dsimp [τ] at ht_j ⊢; push_cast at ht_j; linarith only [ht_j.2]
            exact (hl.trans (mul_le_mul_of_nonneg_left hd_t (NNReal.coe_nonneg _))).trans_lt hKΔ_lt
          have hzt_dist : ‖z - ψt t‖ < ρ := calc
            ‖z - ψt t‖ = ‖(z - ψt (τ j)) - (ψt t - ψt (τ j))‖ := by abel_nf
            _ ≤ ‖z - ψt (τ j)‖ + ‖ψt t - ψt (τ j)‖ := norm_sub_le _ _
            _ < ρ := by linarith only [hseg_dist s hs, ht_dist]
          have hψt_r : ψt t ∈ Metric.ball z₀ r :=
            Metric.ball_subset_ball (by linarith only [hr_pos]) (hψt_ball2 t (hτ_sub hj ht_j))
          let Dz := g.chartMetric p₀ z - g.chartMetric p₀ (ψt t)
          have hDz_norm : ‖Dz‖ ≤ L * ρ :=
            (hB_lip z hz_ball (ψt t) hψt_r).trans
              (mul_le_mul_of_nonneg_left hzt_dist.le hL_pos.le)
          have hz_vv : g.chartMetric p₀ z vt vt < 0 := by
            have herr : |Dz vt vt| ≤ η₁ := by
              rw [← Real.norm_eq_abs]
              have hop : ‖Dz vt vt‖ ≤ ‖Dz‖ * ‖vt‖ ^ 2 := by
                calc ‖Dz vt vt‖ ≤ ‖Dz vt‖ * ‖vt‖ := (Dz vt).le_opNorm vt
                  _ ≤ (‖Dz‖ * ‖vt‖) * ‖vt‖ :=
                      mul_le_mul_of_nonneg_right (Dz.le_opNorm vt) (norm_nonneg vt)
                  _ = ‖Dz‖ * ‖vt‖ ^ 2 := by ring
              have hρ1 : ρ ≤ η₁ / (L * M_v ^ 2) := (min_le_right _ _).trans (min_le_left _ _)
              calc ‖Dz vt vt‖ ≤ (L * ρ) * M_v ^ 2 :=
                    hop.trans (mul_le_mul hDz_norm (pow_le_pow_left₀ (norm_nonneg _) hvt_norm 2)
                      (sq_nonneg _) (mul_nonneg hL_pos.le hρ_pos.le))
                _ = ρ * (L * M_v ^ 2) := by ring
                _ ≤ (η₁ / (L * M_v ^ 2)) * (L * M_v ^ 2) := by gcongr
                _ = η₁ := div_mul_cancel₀ η₁ hLM_pos.ne'
            change g.chartMetric p₀ z vt vt < 0
            have hsub_eq :
                Dz vt vt = g.chartMetric p₀ z vt vt - g.chartMetric p₀ (ψt t) vt vt := rfl
            linarith only [(abs_le.mp herr).2, hvv, hsub_eq, hη₁_pos]
          have hz_Tv : g.chartMetric p₀ z T₀ vt < 0 := by
            have herr : |Dz T₀ vt| ≤ η₁ := by
              rw [← Real.norm_eq_abs]
              have hop : ‖Dz T₀ vt‖ ≤ ‖Dz‖ * ‖T₀‖ * ‖vt‖ := by
                calc ‖Dz T₀ vt‖ ≤ ‖Dz T₀‖ * ‖vt‖ := (Dz T₀).le_opNorm vt
                  _ ≤ (‖Dz‖ * ‖T₀‖) * ‖vt‖ :=
                      mul_le_mul_of_nonneg_right (Dz.le_opNorm T₀) (norm_nonneg vt)
              have hρ2 : ρ ≤ η₁ / (L * (‖T₀‖ + 1) * M_v) :=
                (min_le_right _ _).trans (min_le_right _ _)
              calc ‖Dz T₀ vt‖ ≤ (L * ρ) * (‖T₀‖ + 1) * M_v := by
                    have h1 : ‖Dz‖ * ‖T₀‖ ≤ (L * ρ) * (‖T₀‖ + 1) :=
                      mul_le_mul hDz_norm (by linarith only) (norm_nonneg _)
                        (mul_nonneg hL_pos.le hρ_pos.le)
                    exact hop.trans (mul_le_mul h1 hvt_norm (norm_nonneg _)
                      (mul_nonneg (mul_nonneg hL_pos.le hρ_pos.le)
                        (by linarith only [norm_nonneg T₀])))
                _ = ρ * (L * (‖T₀‖ + 1) * M_v) := by ring
                _ ≤ (η₁ / (L * (‖T₀‖ + 1) * M_v)) * (L * (‖T₀‖ + 1) * M_v) := by gcongr
                _ = η₁ := div_mul_cancel₀ η₁ hLTM_pos.ne'
            have hsub_eq :
                Dz T₀ vt = g.chartMetric p₀ z T₀ vt - g.chartMetric p₀ (ψt t) T₀ vt := rfl
            linarith only [(abs_le.mp herr).2, hTv, hsub_eq, hη₁_pos]
          exact isFutureTimelikeVector_of_chart_neg hg τ_or p₀ hz_tgt
            ((hT₀_neg z hz_ball).1.trans_lt (neg_lt_zero.mpr ha₀_pos))
            ((hT₀_neg z hz_ball).2.trans_lt (neg_lt_zero.mpr ha₀_pos)) hz_vv hz_Tv
        let v_fn : ℝ → E := fun t ↦
          if h : ∃ vt : E, HasDerivAt ψt vt t ∧ IsFutureTimelikeVector τ_or q₀ (Φ vt)
            then Classical.choose h else 0
        have hae_v : ∀ᵐ t ∂(volume.restrict (Ioc (τ j) (τ (j + 1)))),
            HasDerivAt ψt (v_fn t) t ∧ IsFutureTimelikeVector τ_or q₀ (Φ (v_fn t)) :=
          hae_j.mono fun t ht ↦ by
            dsimp only [v_fn]
            split
            · exact Classical.choose_spec ‹_›
            · exact absurd ht ‹_›
        have hchord := (isFutureTimelikeVector_chord_of_ae hg τ_or q₀ Φ
          hτ_lt (hψt_lip.mono (hτ_sub hj)) hae_v).smul (inv_pos.mpr hΔ_pos)
        rw [← map_smul Φ] at hchord
        obtain ⟨hc1, hc2⟩ := (isFutureTimelikeVector_iff τ_or q₀ _).mp hchord
        change g.chartMetric p₀ z (Δ⁻¹ • d_j) (Δ⁻¹ • d_j) < 0 ∧
          g.chartMetric p₀ z (chartTimeFieldPushUp τ_or p₀ z) (Δ⁻¹ • d_j) < 0
        rw [g.chartMetric_apply hz_tgt, g.chartMetric_apply hz_tgt,
          chartTimeFieldPushUp_symmL τ_or p₀ hz_tgt, ← hΦ]
        exact ⟨hc1, hc2⟩
    refine (chronoLtIn_iff _ _ _ _).mpr ⟨fun s ↦ e.symm (seg s), τ j, τ (j + 1), hcurve_j, ?_, ?_⟩
    · simp [seg]
    · have h1 : (τ (j + 1) - τ j) / Δ = 1 := by
        have : τ (j + 1) - τ j = Δ := by dsimp [τ]; push_cast; ring
        rw [this, div_self hΔ_pos.ne']
      simp [seg, h1, d_j]
  have hind : ∀ k < N, ChronoLtIn τ_or U (e.symm (ψt (τ 0))) (e.symm (ψt (τ (k + 1)))) := by
    intro k
    induction k with
    | zero => intro hk; exact hstep_j 0 hk
    | succ k ih =>
      intro hk
      exact (ih (Nat.lt_of_succ_lt hk)).trans (hstep_j (k + 1) hk)
  have hres := hind (Nat.ceil ((s₁ - s₀) * ((K_t : ℝ) + 1) / (ρ / 2))) (Nat.lt_succ_self _)
  have hτ0 : τ 0 = s₀ := by simp [τ]
  have hτN : τ (Nat.ceil ((s₁ - s₀) * ((K_t : ℝ) + 1) / (ρ / 2)) + 1) = s₁ := by
    change s₀ + (N : ℝ) * Δ = s₁
    dsimp [Δ]; rw [mul_div_cancel₀ _ hN_pos.ne']; ring
  rwa [hτ0, hτN] at hres

private theorem exists_nhdsWithin_pushUp_step (hg : IsLorentzianMetric n g)
    (τ_or : TimeOrientation g) {U : Set X} (hU : IsOpen U) {γ : ℝ → X} {a b : ℝ}
    (hγ : IsLipFutureCausalCurveOn τ_or γ a b) (hmaps : MapsTo γ (Icc a b) U)
    (t₀ : ℝ) (ht₀ : t₀ ∈ Icc a b) :
    ∃ δ > 0, ∀ s₀ ∈ Icc a b ∩ Metric.ball t₀ δ, ∀ s₁ ∈ Icc a b ∩ Metric.ball t₀ δ,
      s₀ < s₁ → ∀ p : X, ChronoLtIn τ_or U p (γ s₀) → ChronoLtIn τ_or U p (γ s₁) := by
  set p₀ : X := γ t₀
  let e := extChartAt I p₀
  let triv := trivializationAt E (TangentSpace I) p₀
  let z₀ := e p₀
  let T₀ := chartTimeFieldPushUp τ_or p₀ z₀
  obtain ⟨r, L, a₀, c₁, hr_pos, hL_pos, ha₀_pos, hc₁_pos, hr_sub, hB_lip, hT₀_neg, hcone⟩ :=
    exists_chart_pushUp_constants hg τ_or hU (hmaps ht₀)
  obtain ⟨u_lip, C_nn, hu_lip, hu_src, hψ_lip0⟩ :=
    ((isLocalLipschitzCurveOn_iff I γ (Icc a b)).mp hγ.isLocalLipschitzCurveOn).2 t₀ ht₀
  let ψ : ℝ → E := e ∘ γ
  have h_ball_nhds : u_lip ∩ ψ ⁻¹' Metric.ball z₀ (r / 4) ∈ 𝓝[Icc a b] t₀ :=
    inter_mem hu_lip (((continuousAt_extChartAt p₀).comp_continuousWithinAt
      (hγ.continuousOn t₀ ht₀)).preimage_mem_nhdsWithin
      (Metric.ball_mem_nhds z₀ (by positivity)))
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhdsWithin_iff.mp h_ball_nhds
  refine ⟨δ, hδ_pos, fun s₀ hs₀ s₁ hs₁ hs₀₁ p hp ↦ ?_⟩
  have hsub_Icc : Icc s₀ s₁ ⊆ Metric.ball t₀ δ ∩ Icc a b := fun t ht ↦
    ⟨(convex_ball t₀ δ).ordConnected.out hs₀.2 hs₁.2 ht, hs₀.1.1.trans ht.1, ht.2.trans hs₁.1.2⟩
  have hψ_src : ∀ t ∈ Icc s₀ s₁, γ t ∈ e.source :=
    fun t ht ↦ hu_src (hδ_sub (hsub_Icc ht)).1
  have hψ_ball4 : ∀ t ∈ Icc s₀ s₁, ψ t ∈ Metric.ball z₀ (r / 4) :=
    fun t ht ↦ (hδ_sub (hsub_Icc ht)).2
  have hψ_lip : LipschitzOnWith C_nn ψ (Icc s₀ s₁) :=
    hψ_lip0.mono fun t ht ↦ (hδ_sub (hsub_Icc ht)).1
  let C : ℝ := (C_nn : ℝ) + 1
  have hC_pos : 0 < C := by positivity
  let A : ℝ := (2 * L * (‖T₀‖ + 1) * C + 1) / (2 * c₁) + 1
  have hA_pos : 0 < A := by positivity
  have hA_c₁ : 2 * L * ‖T₀‖ * C + 1 ≤ 2 * A * c₁ := by
    have h1 : 2 * L * (‖T₀‖ + 1) * C + 1 ≤ 2 * A * c₁ := by
      dsimp [A]; field_simp [hc₁_pos.ne']; linarith only [hc₁_pos]
    have h2 : 2 * L * ‖T₀‖ * C ≤ 2 * L * (‖T₀‖ + 1) * C := by gcongr; linarith only
    linarith only [h1, h2]
  set y₀ : E := ψ s₀
  set y₁ : E := ψ s₁
  have hy₀_eq : e.symm y₀ = γ s₀ := e.left_inv (hψ_src s₀ (left_mem_Icc.mpr hs₀₁.le))
  have hy₁_eq : e.symm y₁ = γ s₁ := e.left_inv (hψ_src s₁ (right_mem_Icc.mpr hs₀₁.le))
  have he_tgt_nhds : e.target ∈ 𝓝 y₀ :=
    Filter.mem_of_superset (isOpen_ball.mem_nhds (hψ_ball4 s₀ (left_mem_Icc.mpr hs₀₁.le)))
      fun z hz ↦ (hr_sub (Metric.ball_subset_ball (by linarith only [hr_pos]) hz)).1
  have hcont_line : ContinuousAt (fun u : ℝ ↦ e.symm (y₀ - u • T₀)) 0 := by
    have h1 : ContinuousAt (fun u : ℝ ↦ y₀ - u • T₀) 0 :=
      continuousAt_const.sub (continuousAt_id.smul continuousAt_const)
    have h0 : y₀ - (0 : ℝ) • T₀ = y₀ := by rw [zero_smul, sub_zero]
    exact ContinuousAt.comp (h0.symm ▸ (continuousOn_extChartAt_symm p₀).continuousAt he_tgt_nhds)
      h1
  have hev_open : ∀ᶠ u : ℝ in 𝓝 0, ChronoLtIn τ_or U p (e.symm (y₀ - u • T₀)) := by
    have hmem : chronoFutureIn τ_or U p ∈ 𝓝 (e.symm y₀) := by
      rw [hy₀_eq]
      exact (isOpen_chronoFutureIn τ_or hU p).mem_nhds
        ((mem_chronoFutureIn_iff τ_or U p (γ s₀)).mpr hp)
    have hmem0 : chronoFutureIn τ_or U p ∈ 𝓝 ((fun u : ℝ ↦ e.symm (y₀ - u • T₀)) 0) := by
      simpa only [sub_zero, zero_smul] using hmem
    filter_upwards [hcont_line.eventually hmem0] with u hu
    exact (mem_chronoFutureIn_iff τ_or U p _).mp hu
  obtain ⟨δ_open, hδ_open_pos, hδ_open⟩ := Metric.mem_nhds_iff.mp hev_open
  let u_b1 : ℝ := r / (8 * (‖T₀‖ + 1))
  let u_b2 : ℝ := a₀ / (8 * L * (‖T₀‖ + 1) ^ 3)
  let u_b3 : ℝ := c₁ / (2 * L * (‖T₀‖ + 1) ^ 2)
  set u₀ : ℝ := min (δ_open / 2) (min u_b1 (min u_b2 u_b3))
  have hu₀_pos : 0 < u₀ := lt_min (by positivity)
    (lt_min (by dsimp [u_b1]; positivity)
      (lt_min (by dsimp [u_b2]; positivity) (by dsimp [u_b3]; positivity)))
  have hp_u₀ : ChronoLtIn τ_or U p (e.symm (y₀ - u₀ • T₀)) := by
    apply hδ_open
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hu₀_pos]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ_open_pos)
  have hu₀_r8 : u₀ * ‖T₀‖ ≤ r / 8 := calc
    u₀ * ‖T₀‖ ≤ u_b1 * (‖T₀‖ + 1) := by
      gcongr; exacts [(min_le_right _ _).trans (min_le_left _ _), by linarith only]
    _ = r / 8 := by dsimp [u_b1]; field_simp
  have hu₀_b2 : 2 * L * ‖T₀‖ ^ 3 * u₀ ≤ a₀ / 4 := calc
    2 * L * ‖T₀‖ ^ 3 * u₀ ≤ 2 * L * (‖T₀‖ + 1) ^ 3 * u_b2 := by
      gcongr
      · linarith only
      · exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    _ = a₀ / 4 := by dsimp [u_b2]; field_simp; ring
  have hu₀_b3 : L * ‖T₀‖ ^ 2 * u₀ ≤ c₁ / 2 := calc
    L * ‖T₀‖ ^ 2 * u₀ ≤ L * (‖T₀‖ + 1) ^ 2 * u_b3 := by
      gcongr
      · linarith only
      · exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    _ = c₁ / 2 := by dsimp [u_b3]; field_simp
  let uFun : ℝ → ℝ := fun t ↦ u₀ * Real.exp (-A * (t - s₀))
  let ψt : ℝ → E := fun t ↦ ψ t - uFun t • T₀
  let u₁ : ℝ := uFun s₁
  have hu₁_pos : 0 < u₁ := mul_pos hu₀_pos (Real.exp_pos _)
  have huFun_bounds : ∀ t ∈ Icc s₀ s₁, u₁ ≤ uFun t ∧ uFun t ≤ u₀ := fun t ht ↦
    ⟨mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonpos_left (sub_le_sub_right ht.2 s₀) (neg_nonpos.mpr hA_pos.le)))
        hu₀_pos.le,
      mul_le_of_le_one_right hu₀_pos.le (Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hA_pos.le) (sub_nonneg.mpr ht.1)))⟩
  have hψt_ball2 : ∀ t ∈ Icc s₀ s₁, ψt t ∈ Metric.ball z₀ (r / 2) := fun t ht ↦ by
    rw [Metric.mem_ball, dist_eq_norm]
    have h1 := hψ_ball4 t ht
    rw [Metric.mem_ball, dist_eq_norm] at h1
    have h2 : ‖uFun t • T₀‖ ≤ r / 8 := by
      rw [norm_smul, Real.norm_of_nonneg (hu₁_pos.le.trans (huFun_bounds t ht).1)]
      exact (mul_le_mul_of_nonneg_right (huFun_bounds t ht).2 (norm_nonneg _)).trans hu₀_r8
    calc ‖ψ t - uFun t • T₀ - z₀‖ = ‖(ψ t - z₀) - uFun t • T₀‖ := by abel_nf
      _ ≤ ‖ψ t - z₀‖ + ‖uFun t • T₀‖ := norm_sub_le _ _
      _ < r / 2 := by linarith only [h1, h2, hr_pos]
  have hd_uFun : ∀ t : ℝ, HasDerivAt uFun (-A * uFun t) t := fun t ↦ by
    have h1 := ((((hasDerivAt_id' t).sub_const s₀).const_mul (-A)).exp).const_mul u₀
    exact h1.congr_deriv (by dsimp [uFun]; ring)
  let K_u : ℝ≥0 := Real.toNNReal (A * u₀ * ‖T₀‖)
  have hu_lip_on : LipschitzOnWith K_u (fun t ↦ uFun t • T₀) (Icc s₀ s₁) :=
    (convex_Icc s₀ s₁).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (fun t _ ↦ ((hd_uFun t).smul_const T₀).hasDerivWithinAt) fun t ht ↦ by
        rw [← NNReal.coe_le_coe, coe_nnNorm, norm_smul, Real.norm_eq_abs, abs_mul,
          abs_of_neg (neg_lt_zero.mpr hA_pos),
          abs_of_pos (hu₁_pos.trans_le (huFun_bounds t ht).1), neg_neg,
          Real.coe_toNNReal _ (by positivity)]
        gcongr; exact (huFun_bounds t ht).2
  let K_t : ℝ≥0 := C_nn + K_u
  have hψt_lip : LipschitzOnWith K_t ψt (Icc s₀ s₁) := by
    rw [lipschitzOnWith_iff_norm_sub_le]
    intro x hx y hy
    have h1 := (lipschitzOnWith_iff_norm_sub_le.mp hψ_lip) hx hy
    have h2 := (lipschitzOnWith_iff_norm_sub_le.mp hu_lip_on) hx hy
    calc ‖ψt x - ψt y‖ = ‖(ψ x - ψ y) - (uFun x • T₀ - uFun y • T₀)‖ := by dsimp [ψt]; abel_nf
      _ ≤ ‖ψ x - ψ y‖ + ‖uFun x • T₀ - uFun y • T₀‖ := norm_sub_le _ _
      _ ≤ C_nn * ‖x - y‖ + K_u * ‖x - y‖ := add_le_add h1 h2
      _ = (K_t : ℝ) * ‖x - y‖ := by push_cast [K_t]; ring
  let M_v : ℝ := C + A * u₀ * ‖T₀‖
  have hMv_pos : 0 < M_v := by positivity
  let η₁ : ℝ := min ((a₀ / 4) * A ^ 2 * u₁ ^ 2) ((a₀ / 4) * A * u₁)
  have hη₁_pos : 0 < η₁ := lt_min (by positivity) (by positivity)
  have hae_γ : ∀ᵐ t ∂(volume.restrict (Ioo s₀ s₁)),
      MDifferentiableAt 𝓘(ℝ, ℝ) I γ t ∧ IsFutureCausalVector τ_or (γ t) (curveVelocity I γ t) :=
    ae_mono (Measure.restrict_mono (Ioo_subset_Icc_self.trans
      fun t ht ↦ (hsub_Icc ht).2) le_rfl) (((isLipFutureCausalCurveOn_iff τ_or γ a b).mp hγ).2.2)
  have hae_ψt : ∀ᵐ t ∂(volume.restrict (Ioo s₀ s₁)), ∃ vt : E,
      HasDerivAt ψt vt t ∧ ‖vt‖ ≤ M_v ∧
      g.chartMetric p₀ (ψt t) vt vt ≤ -2 * η₁ ∧
      g.chartMetric p₀ (ψt t) T₀ vt ≤ -2 * η₁ := by
    filter_upwards [hae_γ, ae_restrict_mem measurableSet_Ioo] with t ⟨hmd, hfc⟩ ht
    have ht_cc : t ∈ Icc s₀ s₁ := Ioo_subset_Icc_self ht
    have hyt_src : γ t ∈ e.source := hψ_src t ht_cc
    have hyt_chart : γ t ∈ (chartAt H p₀).source := by simpa [e, extChartAt_source] using hyt_src
    set w : E := mfderiv I 𝓘(ℝ, E) e (γ t) (curveVelocity I γ t)
    have hd_ψ : HasDerivAt ψ w t :=
      TauCeti.Manifold.hasDerivAt_comp_curve (mdifferentiableAt_extChartAt hyt_chart)
        (hasMFDerivAt_curveVelocity hmd)
    have hw_le : ‖w‖ ≤ C :=
      (norm_le_of_hasDerivAt_of_lipschitzOnWith ht hd_ψ hψ_lip).trans (by dsimp [C]; linarith only)
    let vt : E := w + (A * uFun t) • T₀
    have hd_vt : HasDerivAt ψt vt t := by
      change HasDerivAt (ψ - fun y ↦ uFun y • T₀) vt t
      simpa only [vt, neg_mul, neg_smul, sub_neg_eq_add] using
        hd_ψ.sub ((hd_uFun t).smul_const T₀)
    have hu_pos_t : 0 < uFun t := hu₁_pos.trans_le (huFun_bounds t ht_cc).1
    have hu_le_t : uFun t ≤ u₀ := (huFun_bounds t ht_cc).2
    have hvt_norm : ‖vt‖ ≤ M_v := calc
      ‖vt‖ ≤ ‖w‖ + ‖(A * uFun t) • T₀‖ := norm_add_le _ _
      _ = ‖w‖ + A * uFun t * ‖T₀‖ := by
          rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hA_pos.le hu_pos_t.le)]
      _ ≤ C + A * u₀ * ‖T₀‖ := by gcongr
    have hψ_ball_r : ψ t ∈ Metric.ball z₀ r :=
      Metric.ball_subset_ball (by linarith only [hr_pos]) (hψ_ball4 t ht_cc)
    have hψt_ball_r : ψt t ∈ Metric.ball z₀ r :=
      Metric.ball_subset_ball (by linarith only [hr_pos]) (hψt_ball2 t ht_cc)
    obtain ⟨hww0, hTw0⟩ := hcone (γ t) hyt_src hψ_ball_r (curveVelocity I γ t) hfc
    have hww : g.chartMetric p₀ (ψ t) w w ≤ 0 := hww0
    have hTw : g.chartMetric p₀ (ψ t) T₀ w ≤ -c₁ * ‖w‖ := hTw0
    have hTT : g.chartMetric p₀ (ψ t) T₀ T₀ ≤ -a₀ := (hT₀_neg (ψ t) hψ_ball_r).1
    have hsymm : g.chartMetric p₀ (ψ t) w T₀ = g.chartMetric p₀ (ψ t) T₀ w :=
      (g.isSymm_chartMetric (e.map_source hyt_src)).eq w T₀
    have hB_ψ_vv : g.chartMetric p₀ (ψ t) vt vt ≤
        -2 * A * c₁ * uFun t * ‖w‖ - a₀ * A ^ 2 * uFun t ^ 2 := by
      have hexp : g.chartMetric p₀ (ψ t) vt vt = g.chartMetric p₀ (ψ t) w w +
          2 * (A * uFun t) * g.chartMetric p₀ (ψ t) T₀ w +
          (A * uFun t) ^ 2 * g.chartMetric p₀ (ψ t) T₀ T₀ := by
        simp only [vt, map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hsymm]; ring
      have hterm2 : 2 * (A * uFun t) * g.chartMetric p₀ (ψ t) T₀ w ≤
          -2 * A * c₁ * uFun t * ‖w‖ := by
        calc 2 * (A * uFun t) * g.chartMetric p₀ (ψ t) T₀ w
            ≤ 2 * (A * uFun t) * (-c₁ * ‖w‖) := mul_le_mul_of_nonneg_left hTw (by positivity)
          _ = -2 * A * c₁ * uFun t * ‖w‖ := by ring
      have hterm3 : (A * uFun t) ^ 2 * g.chartMetric p₀ (ψ t) T₀ T₀ ≤
          -a₀ * A ^ 2 * uFun t ^ 2 := by
        calc (A * uFun t) ^ 2 * g.chartMetric p₀ (ψ t) T₀ T₀
            ≤ (A * uFun t) ^ 2 * (-a₀) := mul_le_mul_of_nonneg_left hTT (sq_nonneg _)
          _ = -a₀ * A ^ 2 * uFun t ^ 2 := by ring
      linarith only [hexp, hww, hterm2, hterm3]
    have hB_diff_norm : ‖g.chartMetric p₀ (ψt t) - g.chartMetric p₀ (ψ t)‖ ≤
        L * uFun t * ‖T₀‖ := by
      have hd := hB_lip (ψt t) hψt_ball_r (ψ t) hψ_ball_r
      have hsub : ψt t - ψ t = -(uFun t • T₀) := by simp [ψt]
      rw [hsub, norm_neg, norm_smul, Real.norm_of_nonneg hu_pos_t.le, ← mul_assoc] at hd
      exact hd
    have hvv_err : |g.chartMetric p₀ (ψt t) vt vt - g.chartMetric p₀ (ψ t) vt vt| ≤
        2 * A * c₁ * uFun t * ‖w‖ + (a₀ / 4) * A ^ 2 * uFun t ^ 2 := by
      let D := g.chartMetric p₀ (ψt t) - g.chartMetric p₀ (ψ t)
      have h1 : |D vt vt| ≤ ‖D‖ * ‖vt‖ ^ 2 := by
        rw [← Real.norm_eq_abs]
        calc ‖D vt vt‖ ≤ ‖D vt‖ * ‖vt‖ := (D vt).le_opNorm vt
          _ ≤ (‖D‖ * ‖vt‖) * ‖vt‖ := mul_le_mul_of_nonneg_right (D.le_opNorm vt) (norm_nonneg vt)
          _ = ‖D‖ * ‖vt‖ ^ 2 := by ring
      have hvt_sq : ‖vt‖ ^ 2 ≤ 2 * ‖w‖ ^ 2 + 2 * A ^ 2 * uFun t ^ 2 * ‖T₀‖ ^ 2 := by
        have htri : ‖vt‖ ≤ ‖w‖ + A * uFun t * ‖T₀‖ := by
          calc ‖vt‖ ≤ ‖w‖ + ‖(A * uFun t) • T₀‖ := norm_add_le _ _
            _ = ‖w‖ + A * uFun t * ‖T₀‖ := by
                rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hA_pos.le hu_pos_t.le)]
        have hsq1 : ‖vt‖ ^ 2 ≤ (‖w‖ + A * uFun t * ‖T₀‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) htri 2
        have hsq2 := sq_nonneg (‖w‖ - A * uFun t * ‖T₀‖)
        linarith only [hsq1, hsq2]
      have h2 : ‖D‖ * ‖vt‖ ^ 2 ≤
          (L * uFun t * ‖T₀‖) * (2 * ‖w‖ ^ 2 + 2 * A ^ 2 * uFun t ^ 2 * ‖T₀‖ ^ 2) :=
        mul_le_mul hB_diff_norm hvt_sq (sq_nonneg _) (by positivity)
      have hterm1 : 2 * L * uFun t * ‖T₀‖ * ‖w‖ ^ 2 ≤ 2 * A * c₁ * uFun t * ‖w‖ := by
        have hwC : ‖w‖ ^ 2 ≤ C * ‖w‖ := by
          rw [sq]; exact mul_le_mul_of_nonneg_right hw_le (norm_nonneg w)
        calc 2 * L * uFun t * ‖T₀‖ * ‖w‖ ^ 2
            = (2 * L * uFun t * ‖T₀‖) * ‖w‖ ^ 2 := by ring
          _ ≤ (2 * L * uFun t * ‖T₀‖) * (C * ‖w‖) :=
              mul_le_mul_of_nonneg_left hwC (by positivity)
          _ = (2 * L * ‖T₀‖ * C) * (uFun t * ‖w‖) := by ring
          _ ≤ (2 * A * c₁) * (uFun t * ‖w‖) :=
              mul_le_mul_of_nonneg_right (by linarith only [hA_c₁]) (by positivity)
          _ = 2 * A * c₁ * uFun t * ‖w‖ := by ring
      have hterm2 : 2 * L * uFun t * ‖T₀‖ * (A ^ 2 * uFun t ^ 2 * ‖T₀‖ ^ 2) ≤
          (a₀ / 4) * A ^ 2 * uFun t ^ 2 := by
        calc 2 * L * uFun t * ‖T₀‖ * (A ^ 2 * uFun t ^ 2 * ‖T₀‖ ^ 2)
            = (2 * L * ‖T₀‖ ^ 3 * uFun t) * (A ^ 2 * uFun t ^ 2) := by ring
          _ ≤ (2 * L * ‖T₀‖ ^ 3 * u₀) * (A ^ 2 * uFun t ^ 2) :=
              mul_le_mul_of_nonneg_right (by gcongr) (by positivity)
          _ ≤ (a₀ / 4) * (A ^ 2 * uFun t ^ 2) :=
              mul_le_mul_of_nonneg_right hu₀_b2 (by positivity)
          _ = (a₀ / 4) * A ^ 2 * uFun t ^ 2 := by ring
      change |D vt vt| ≤ _
      linarith only [h1, h2, hterm1, hterm2]
    have hB_ψt_vv : g.chartMetric p₀ (ψt t) vt vt ≤ -2 * η₁ := by
      have hlow : (a₀ / 2) * A ^ 2 * u₁ ^ 2 ≤ (3 * a₀ / 4) * A ^ 2 * uFun t ^ 2 := by
        have hsq : u₁ ^ 2 ≤ uFun t ^ 2 :=
          sq_le_sq' (by linarith only [hu₁_pos, (huFun_bounds t ht_cc).1])
            (huFun_bounds t ht_cc).1
        calc (a₀ / 2) * A ^ 2 * u₁ ^ 2
            ≤ (3 * a₀ / 4) * A ^ 2 * u₁ ^ 2 := by
              rw [mul_assoc, mul_assoc]
              exact mul_le_mul_of_nonneg_right (by linarith only [ha₀_pos]) (by positivity)
          _ ≤ (3 * a₀ / 4) * A ^ 2 * uFun t ^ 2 :=
              mul_le_mul_of_nonneg_left hsq (by positivity)
      have hη_le : η₁ ≤ (a₀ / 4) * A ^ 2 * u₁ ^ 2 := min_le_left _ _
      linarith only [hB_ψ_vv, (abs_le.mp hvv_err).2, hlow, hη_le]
    have hB_ψ_Tv : g.chartMetric p₀ (ψ t) T₀ vt ≤ -c₁ * ‖w‖ - a₀ * A * uFun t := by
      simp only [vt, map_add, map_smul, smul_eq_mul]
      have hterm : (A * uFun t) * g.chartMetric p₀ (ψ t) T₀ T₀ ≤ -a₀ * A * uFun t := by
        calc (A * uFun t) * g.chartMetric p₀ (ψ t) T₀ T₀
            ≤ (A * uFun t) * (-a₀) := mul_le_mul_of_nonneg_left hTT (by positivity)
          _ = -a₀ * A * uFun t := by ring
      linarith only [hTw, hterm]
    have hTv_err : |g.chartMetric p₀ (ψt t) T₀ vt - g.chartMetric p₀ (ψ t) T₀ vt| ≤
        (c₁ / 2) * ‖w‖ + (a₀ / 8) * A * uFun t := by
      let D := g.chartMetric p₀ (ψt t) - g.chartMetric p₀ (ψ t)
      have h1 : |D T₀ vt| ≤ ‖D‖ * ‖T₀‖ * (‖w‖ + A * uFun t * ‖T₀‖) := by
        rw [← Real.norm_eq_abs]
        have hop : ‖D T₀ vt‖ ≤ ‖D‖ * ‖T₀‖ * ‖vt‖ := by
          calc ‖D T₀ vt‖ ≤ ‖D T₀‖ * ‖vt‖ := (D T₀).le_opNorm vt
            _ ≤ (‖D‖ * ‖T₀‖) * ‖vt‖ :=
                mul_le_mul_of_nonneg_right (D.le_opNorm T₀) (norm_nonneg vt)
        have htri : ‖vt‖ ≤ ‖w‖ + A * uFun t * ‖T₀‖ := by
          calc ‖vt‖ ≤ ‖w‖ + ‖(A * uFun t) • T₀‖ := norm_add_le _ _
            _ = ‖w‖ + A * uFun t * ‖T₀‖ := by
                rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hA_pos.le hu_pos_t.le)]
        exact hop.trans (mul_le_mul_of_nonneg_left htri (by positivity))
      have h2 : ‖D‖ * ‖T₀‖ * (‖w‖ + A * uFun t * ‖T₀‖) ≤
          (L * ‖T₀‖ ^ 2 * uFun t) * ‖w‖ + (L * ‖T₀‖ ^ 3 * uFun t) * (A * uFun t) := by
        calc ‖D‖ * ‖T₀‖ * (‖w‖ + A * uFun t * ‖T₀‖)
            ≤ (L * uFun t * ‖T₀‖) * ‖T₀‖ * (‖w‖ + A * uFun t * ‖T₀‖) := by gcongr
          _ = (L * ‖T₀‖ ^ 2 * uFun t) * ‖w‖ + (L * ‖T₀‖ ^ 3 * uFun t) * (A * uFun t) := by ring
      have ht1 : (L * ‖T₀‖ ^ 2 * uFun t) * ‖w‖ ≤ (c₁ / 2) * ‖w‖ := by
        gcongr; exact (mul_le_mul_of_nonneg_left hu_le_t (by positivity)).trans hu₀_b3
      have ht2 : (L * ‖T₀‖ ^ 3 * uFun t) * (A * uFun t) ≤ (a₀ / 8) * A * uFun t := by
        have hb : L * ‖T₀‖ ^ 3 * uFun t ≤ a₀ / 8 := by
          have hb' : 2 * L * ‖T₀‖ ^ 3 * uFun t ≤ a₀ / 4 :=
            (mul_le_mul_of_nonneg_left hu_le_t (by positivity)).trans hu₀_b2
          linarith only [hb']
        calc (L * ‖T₀‖ ^ 3 * uFun t) * (A * uFun t)
            ≤ (a₀ / 8) * (A * uFun t) := mul_le_mul_of_nonneg_right hb (by positivity)
          _ = (a₀ / 8) * A * uFun t := by ring
      change |D T₀ vt| ≤ _
      linarith only [h1, h2, ht1, ht2]
    have hB_ψt_Tv : g.chartMetric p₀ (ψt t) T₀ vt ≤ -2 * η₁ := by
      have hη_le : η₁ ≤ (a₀ / 4) * A * u₁ := min_le_right _ _
      have hu1_le : A * u₁ ≤ A * uFun t :=
        mul_le_mul_of_nonneg_left (huFun_bounds t ht_cc).1 hA_pos.le
      have ha_le : (a₀ / 4) * (A * u₁) ≤ (a₀ / 4) * (A * uFun t) :=
        mul_le_mul_of_nonneg_left hu1_le (by positivity)
      have h2η : 2 * η₁ ≤ (a₀ * A * uFun t) / 2 := by
        calc 2 * η₁ ≤ 2 * ((a₀ / 4) * (A * u₁)) := by
              linarith only [hη_le, show (a₀ / 4) * A * u₁ = (a₀ / 4) * (A * u₁) by ring]
          _ ≤ 2 * ((a₀ / 4) * (A * uFun t)) := by linarith only [ha_le]
          _ = (a₀ * A * uFun t) / 2 := by ring
      have hsub_eq : g.chartMetric p₀ (ψt t) T₀ vt - g.chartMetric p₀ (ψ t) T₀ vt ≤
          (c₁ * ‖w‖) / 2 + (a₀ * A * uFun t) / 8 :=
        (abs_le.mp hTv_err).2.trans_eq (by ring)
      have hw_nn : 0 ≤ c₁ * ‖w‖ := mul_nonneg hc₁_pos.le (norm_nonneg w)
      have ha_nn : 0 ≤ a₀ * A * uFun t :=
        mul_nonneg (mul_nonneg ha₀_pos.le hA_pos.le) hu_pos_t.le
      linarith only [hB_ψ_Tv, hsub_eq, h2η, hw_nn, ha_nn]
    exact ⟨vt, hd_vt, hvt_norm, hB_ψt_vv, hB_ψt_Tv⟩
  have hstep_part := chronoLtIn_partition_of_ae_chart_neg hg τ_or p₀ hr_pos hL_pos ha₀_pos
    hη₁_pos hMv_pos hs₀₁ hr_sub hB_lip hT₀_neg hψt_ball2 hψt_lip hae_ψt
  have hψt_s₀ : ψt s₀ = y₀ - u₀ • T₀ := by
    dsimp only [ψt, uFun, y₀]; rw [sub_self, mul_zero, Real.exp_zero, mul_one]
  have hψt_s₁ : ψt s₁ = y₁ - u₁ • T₀ := rfl
  have hp_N : ChronoLtIn τ_or U p (e.symm (y₁ - u₁ • T₀)) := by
    rw [hψt_s₀, hψt_s₁] at hstep_part
    exact hp_u₀.trans hstep_part
  let vert : ℝ → E := fun s ↦ y₁ + (s - u₁) • T₀
  have hvert_sm : ContDiffOn ℝ ∞ vert (Icc 0 u₁) :=
    contDiffOn_const.add ((contDiff_id.sub contDiff_const).smul contDiff_const).contDiffOn
  have hvert_ball : ∀ s ∈ Icc 0 u₁, vert s ∈ Metric.ball z₀ r := fun s hs ↦ by
    rw [Metric.mem_ball, dist_eq_norm]
    have h1 := hψ_ball4 s₁ (right_mem_Icc.mpr hs₀₁.le)
    rw [Metric.mem_ball, dist_eq_norm] at h1
    change ‖y₁ - z₀‖ < r / 4 at h1
    have h2 : ‖(s - u₁) • T₀‖ ≤ r / 8 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hs.2), neg_sub]
      have hle : u₁ - s ≤ u₀ := by
        linarith only [hs.1, (huFun_bounds s₁ (right_mem_Icc.mpr hs₀₁.le)).2]
      exact (mul_le_mul_of_nonneg_right hle (norm_nonneg _)).trans hu₀_r8
    calc ‖vert s - z₀‖ = ‖(y₁ - z₀) + (s - u₁) • T₀‖ := by dsimp [vert]; abel_nf
      _ ≤ ‖y₁ - z₀‖ + ‖(s - u₁) • T₀‖ := norm_add_le _ _
      _ < r := by linarith only [h1, h2, hr_pos]
  have hvert_deriv : ∀ s ∈ Icc 0 u₁, derivWithin vert (Icc 0 u₁) s = T₀ := fun s hs ↦ by
    have hd : HasDerivWithinAt vert T₀ (Icc 0 u₁) s := by
      have hd0 : HasDerivAt vert (0 + (1 : ℝ) • T₀) s :=
        ((hasDerivAt_const s y₁).add
          (((hasDerivAt_id' s).sub_const u₁).smul_const T₀)).congr_of_eventuallyEq
            (Eventually.of_forall fun _ ↦ rfl)
      rw [zero_add, one_smul] at hd0
      exact hd0.hasDerivWithinAt
    exact hd.derivWithin (uniqueDiffOn_Icc hu₁_pos s hs)
  have hcurve_vert := isFutureTimelikeCurveOnIn_of_chart_contDiffOn τ_or p₀ hu₁_pos hvert_sm
    (fun s hs ↦ hr_sub (hvert_ball s hs)) fun s hs ↦ by
      rw [hvert_deriv s hs]
      have hb := hT₀_neg (vert s) (hvert_ball s hs)
      exact ⟨hb.1.trans_lt (neg_lt_zero.mpr ha₀_pos), hb.2.trans_lt (neg_lt_zero.mpr ha₀_pos)⟩
  have hp_end : ChronoLtIn τ_or U (e.symm (y₁ - u₁ • T₀)) (γ s₁) :=
    (chronoLtIn_iff _ _ _ _).mpr ⟨fun s ↦ e.symm (vert s), 0, u₁, hcurve_vert,
      by dsimp only [vert]; rw [zero_sub, neg_smul, ← sub_eq_add_neg],
      by dsimp only [vert]; rw [sub_self, zero_smul, add_zero, hy₁_eq]⟩
  exact hp_N.trans hp_end

/-- **Local chronology push-up (chronological followed by Lipschitz causal)**: if `x ≪_U y` inside
an open set `U` and `γ` is a locally Lipschitz future-pointing causal curve on `[a, b]` inside `U`
from `y` to `z`, then `x ≪_U z`. -/
theorem ChronoLtIn.trans_isLipFutureCausalCurveOn (hg : IsLorentzianMetric n g)
    {τ_or : TimeOrientation g} {U : Set X} (hU : IsOpen U) {x y z : X}
    (hxy : ChronoLtIn τ_or U x y) {γ : ℝ → X} {a b : ℝ}
    (hγ : IsLipFutureCausalCurveOn τ_or γ a b) (hmaps : MapsTo γ (Icc a b) U)
    (ha : γ a = y) (hb : γ b = z) : ChronoLtIn τ_or U x z := by
  classical
  have hab : a < b := ((isLipFutureCausalCurveOn_iff τ_or γ a b).mp hγ).1
  choose δ hδ_pos hδ_step using fun t : Icc a b ↦
    exists_nhdsWithin_pushUp_step hg τ_or hU hγ hmaps t.val t.property
  obtain ⟨ε, hε_pos, hε_cov⟩ := lebesgue_number_lemma_of_metric (isCompact_Icc (a := a) (b := b))
    (c := fun i : Icc a b ↦ Metric.ball i.val (δ i)) (fun _ ↦ isOpen_ball) fun t ht ↦
      mem_iUnion.mpr ⟨⟨t, ht⟩, Metric.mem_ball_self (hδ_pos ⟨t, ht⟩)⟩
  let M : ℕ := Nat.ceil ((b - a) / (ε / 2)) + 1
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (Nat.succ_pos _)
  let step : ℝ := (b - a) / M
  have hstep_pos : 0 < step := div_pos (sub_pos.mpr hab) hM_pos
  have hstep_lt : step < ε := by
    have hc : (b - a) / (ε / 2) < M := by
      calc (b - a) / (ε / 2) ≤ Nat.ceil ((b - a) / (ε / 2)) := Nat.le_ceil _
        _ < M := by dsimp [M]; norm_cast; exact Nat.lt_succ_self _
    have hm : b - a < M * (ε / 2) := (div_lt_iff₀ (half_pos hε_pos)).mp hc
    have hs : step < ε / 2 := by dsimp [step]; rw [div_lt_iff₀ hM_pos]; linarith
    linarith
  have hind : ∀ k ≤ M, ChronoLtIn τ_or U x (γ (a + k * step)) := by
    intro k
    induction k with
    | zero => intro _; simpa [ha] using hxy
    | succ k ih =>
      intro hk
      have hk_lt : k < M := Nat.lt_of_succ_le hk
      set s₀ := a + (k : ℝ) * step
      set s₁ := a + ((k + 1 : ℕ) : ℝ) * step
      have hs₀₁ : s₀ < s₁ := by dsimp [s₀, s₁]; push_cast; linarith
      have hs₁_le : s₁ ≤ b := by
        have hk1 : ((k + 1 : ℕ) : ℝ) ≤ M := by exact_mod_cast hk
        have hMs : (M : ℝ) * step = b - a := mul_div_cancel₀ _ hM_pos.ne'
        dsimp [s₁]; nlinarith
      have hs₀_mem : s₀ ∈ Icc a b :=
        ⟨le_add_of_nonneg_right (by positivity), hs₀₁.le.trans hs₁_le⟩
      have hs₁_mem : s₁ ∈ Icc a b := ⟨hs₀_mem.1.trans hs₀₁.le, hs₁_le⟩
      obtain ⟨i, hi⟩ := hε_cov s₀ hs₀_mem
      have hs₁_ball : s₁ ∈ Metric.ball s₀ ε := by
        rw [Metric.mem_ball, Real.dist_eq, show s₁ - s₀ = step by dsimp [s₀, s₁]; push_cast; ring,
          abs_of_pos hstep_pos]
        exact hstep_lt
      exact hδ_step i s₀ ⟨hs₀_mem, hi (Metric.mem_ball_self hε_pos)⟩
        s₁ ⟨hs₁_mem, hi hs₁_ball⟩ hs₀₁ x (ih (Nat.le_of_succ_le hk))
  have hM_end : a + (M : ℝ) * step = b := by
    dsimp [step]; rw [mul_div_cancel₀ _ hM_pos.ne']; ring
  simpa only [hM_end, hb] using hind M le_rfl

/-- **Local chronology push-up (Lipschitz causal followed by chronological)**: if `γ` is a locally
Lipschitz future-pointing causal curve on `[a, b]` inside an open set `U` from `x` to `y` and
`y ≪_U z`, then `x ≪_U z`. -/
theorem IsLipFutureCausalCurveOn.trans_chronoLtIn (hg : IsLorentzianMetric n g)
    {τ_or : TimeOrientation g} {U : Set X} (hU : IsOpen U) {γ : ℝ → X} {a b : ℝ}
    (hγ : IsLipFutureCausalCurveOn τ_or γ a b) (hmaps : MapsTo γ (Icc a b) U)
    {x y z : X} (ha : γ a = x) (hb : γ b = y) (hyz : ChronoLtIn τ_or U y z) :
    ChronoLtIn τ_or U x z := by
  rw [← chronoLtIn_reverseTimeOrientation_iff]
  exact ChronoLtIn.trans_isLipFutureCausalCurveOn hg hU
    ((chronoLtIn_reverseTimeOrientation_iff τ_or U z y).mpr hyz)
    (isLipFutureCausalCurveOn_reverse_reverseTimeOrientation hγ)
    (fun t ht ↦ hmaps ⟨by linarith [ht.2], by linarith [ht.1]⟩) (by simp [hb]) (by simp [ha])

/-- **Global chronology push-up**: `x ≪ y` and Lipschitz causal `y ≤ z` imply `x ≪ z`. -/
theorem ChronoLt.trans_lipCausalLe (hg : IsLorentzianMetric n g) {τ_or : TimeOrientation g}
    {x y z : X} (hxy : Lorentzian.ChronoLt τ_or x y) (hyz : LipCausalLe τ_or y z) :
    Lorentzian.ChronoLt τ_or x z := by
  rcases (lipCausalLe_iff τ_or y z).mp hyz with rfl | ⟨γ, a, b, hγ, ha, hb⟩
  · exact hxy
  · exact (chronoLtIn_univ_iff τ_or x z).mp
      (((chronoLtIn_univ_iff τ_or x y).mpr hxy).trans_isLipFutureCausalCurveOn hg isOpen_univ hγ
        (mapsTo_univ _ _) ha hb)

/-- **Global chronology push-up**: Lipschitz causal `x ≤ y` and `y ≪ z` imply `x ≪ z`. -/
theorem LipCausalLe.trans_chronoLt (hg : IsLorentzianMetric n g) {τ_or : TimeOrientation g}
    {x y z : X} (hxy : LipCausalLe τ_or x y) (hyz : Lorentzian.ChronoLt τ_or y z) :
    Lorentzian.ChronoLt τ_or x z := by
  rcases (lipCausalLe_iff τ_or x y).mp hxy with rfl | ⟨γ, a, b, hγ, ha, hb⟩
  · exact hyz
  · exact (chronoLtIn_univ_iff τ_or x z).mp
      (IsLipFutureCausalCurveOn.trans_chronoLtIn hg isOpen_univ hγ (mapsTo_univ _ _) ha hb
        ((chronoLtIn_univ_iff τ_or y z).mpr hyz))

end ChronologyPushUp

section MinkowskiWitness

/-- Non-vacuity witness on `2`-dimensional Minkowski space `(ℝ × ℝ, dx² - dt², ∂_t)`:
`(0, 0) ≪ (0, 1)` and `(0, 1) ≤ (1, 2)` push up via `ChronoLt.trans_lipCausalLe` to
`(0, 0) ≪ (1, 2)`, whereas `(0, 1)` and `(1, 2)` are null-separated and satisfy
`¬ Lorentzian.ChronoLt minkowskiTimeOrientation2 (0, 1) (1, 2)`. -/
theorem exists_chronoLt_pushUp_minkowski_witness :
    ∃ (p q r : ℝ × ℝ),
      Lorentzian.ChronoLt minkowskiTimeOrientation2 p q ∧
      LipCausalLe minkowskiTimeOrientation2 q r ∧
      ¬ Lorentzian.ChronoLt minkowskiTimeOrientation2 q r ∧
      Lorentzian.ChronoLt minkowskiTimeOrientation2 p r := by
  have hpq : Lorentzian.ChronoLt minkowskiTimeOrientation2 (0, 0) (0, 1) := by
    let γ₁ : ℝ → ℝ × ℝ := fun t ↦ (0, t)
    have hsm₁ : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ γ₁ (Icc 0 1) :=
      contMDiffOn_iff_contDiffOn.mpr (contDiff_const.prodMk contDiff_id).contDiffOn
    refine (Lorentzian.chronoLt_iff _ _ _).mpr
      ⟨γ₁, 0, 1, .of_contMDiffOn zero_lt_one hsm₁ fun t ht ↦ ?_, rfl, rfl⟩
    have hd : derivWithin γ₁ (Icc 0 1) t = (0, 1) :=
      (((hasDerivWithinAt_id t (Icc 0 1)).smul_const ((0, 1) : ℝ × ℝ)).congr
        (fun s _ ↦ by ext <;> simp [γ₁]) (by ext <;> simp [γ₁])).congr_deriv
          (one_smul ℝ ((0, 1) : ℝ × ℝ)) |>.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)
    rw [isFutureTimelikeVector_iff, minkowskiMetric2_apply, minkowskiMetric2_apply,
      minkowskiTimeOrientation2_apply, curveVelocityWithin_eq_derivWithin, hd]
    norm_num
  have hqr : LipCausalLe minkowskiTimeOrientation2 (0, 1) (1, 2) := by
    let γ₂ : ℝ → ℝ × ℝ := fun t ↦ (t, t + 1)
    have hsm₂ : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ γ₂ (Icc 0 1) :=
      contMDiffOn_iff_contDiffOn.mpr
        (contDiff_id.prodMk (contDiff_id.add contDiff_const)).contDiffOn
    have hfc₂ : IsFutureCausalCurveOn minkowskiTimeOrientation2 γ₂ 0 1 := by
      refine .of_contMDiffOn zero_lt_one hsm₂ fun t ht ↦ ?_
      have hd : derivWithin γ₂ (Icc 0 1) t = (1, 1) :=
        (((hasDerivWithinAt_const t (Icc 0 1) ((0, 1) : ℝ × ℝ)).add
          ((hasDerivWithinAt_id t (Icc 0 1)).smul_const ((1, 1) : ℝ × ℝ))).congr
            (fun s _ ↦ by ext <;> simp [γ₂]; ring)
            (by ext <;> simp [γ₂]; ring)).congr_deriv
              (by rw [zero_add, one_smul]) |>.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)
      rw [isFutureCausalVector_iff, minkowskiMetric2_apply, minkowskiMetric2_apply,
        minkowskiTimeOrientation2_apply, curveVelocityWithin_eq_derivWithin, hd]
      norm_num
    exact (lipCausalLe_iff minkowskiTimeOrientation2 (0, 1) (1, 2)).mpr
      (Or.inr ⟨γ₂, 0, 1, hfc₂.isLipFutureCausalCurveOn, by simp [γ₂], by norm_num [γ₂]⟩)
  have hnot_qr : ¬ Lorentzian.ChronoLt minkowskiTimeOrientation2 (0, 1) (1, 2) := by
    intro h
    obtain ⟨γ, a, b, hγ, ha, hb⟩ := (Lorentzian.chronoLt_iff _ _ _).mp h
    have hlt : (γ a).2 - (γ a).1 < (γ b).2 - (γ b).1 := by
      refine hγ.induction_on (P := fun u v ↦ (γ u).2 - (γ u).1 < (γ v).2 - (γ v).1)
        (fun u v huv hsm hvel ↦ ?_) (fun _ _ _ _ _ h₁ h₂ ↦ h₁.trans h₂)
      have hcd : ContDiffOn ℝ ∞ γ (Icc u v) := contMDiffOn_iff_contDiffOn.mp hsm
      have hf_diff : DifferentiableOn ℝ (fun s ↦ (γ s).2 - (γ s).1) (Icc u v) :=
        (hcd.snd.sub hcd.fst).differentiableOn (by simp)
      refine strictMonoOn_of_deriv_pos (convex_Icc u v) hf_diff.continuousOn
        (fun t ht ↦ ?_) (left_mem_Icc.mpr huv.le) (right_mem_Icc.mpr huv.le) huv
      rw [interior_Icc] at ht
      have ht_cc : t ∈ Icc u v := Ioo_subset_Icc_self ht
      obtain ⟨h1, h2⟩ := (isFutureTimelikeVector_iff _ _ _).mp (hvel t ht_cc)
      rw [minkowskiMetric2_apply, curveVelocityWithin_eq_derivWithin] at h1
      rw [minkowskiMetric2_apply, minkowskiTimeOrientation2_apply,
        curveVelocityWithin_eq_derivWithin] at h2
      have hd_γ := (hcd.differentiableOn (by simp) t ht_cc).hasDerivWithinAt
      have hd_f : derivWithin (fun s ↦ (γ s).2 - (γ s).1) (Icc u v) t =
          (derivWithin γ (Icc u v) t).2 - (derivWithin γ (Icc u v) t).1 :=
        (HasDerivWithinAt.sub hd_γ.snd hd_γ.fst).derivWithin (uniqueDiffOn_Icc huv t ht_cc)
      rw [← derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2), hd_f]
      nlinarith
    rw [ha, hb] at hlt; norm_num at hlt
  exact ⟨(0, 0), (0, 1), (1, 2), hpq, hqr, hnot_qr,
    ChronoLt.trans_lipCausalLe isLorentzianMetric_minkowskiMetric2 hpq hqr⟩

end MinkowskiWitness

end Manifold

end
