/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Lorentzian.LipschitzCausal

import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.Geometry.Manifold.Riemannian.ArcLength
import TauCeti.Geometry.Manifold.Riemannian.MetricBridge
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.MeasureTheory.Measure.Haar.Lipschitz

/-!
# Unit-Speed Reparametrization of Locally Lipschitz Causal Curves

Riemannian arc-length reparametrization for locally Lipschitz future-pointing causal curves and
locally Lipschitz piecewise causal curves on smooth Lorentzian manifolds: every such curve on
`[a, b]` admits a monotone reparametrization onto `[0, L]` (`0 < L`) that is `1`-Lipschitz into
`WithMetric g_R`, preserves the respective locally Lipschitz causal property, and has Riemannian
path length `ENNReal.ofReal (t - s)` on every subinterval `[s, t] ⊆ [0, L]`.

## Main declarations

* `TauCeti.Manifold.exists_unitSpeed_reparam_isLipFutureCausalCurveOn`
* `TauCeti.Manifold.exists_unitSpeed_reparam_isLipPiecewiseCausalCurveOn`

## References

* Annegret Burtscher, Leonardo García-Heveling, *Global Hyperbolicity through the Eyes of the
  Null Distance*, arXiv:2209.15610 (2022) (source licensed under CC BY 4.0).
-/

public section

open Bundle Filter MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Manifold NNReal Topology

noncomputable section

namespace TauCeti.Manifold

section UnitSpeedReparam

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]

omit [FiniteDimensional ℝ E] in
private theorem isLocalLipschitzCurveOn_toWithMetric
    (g_R : ContMDiffRiemannianMetric I ∞ E (fun x : X ↦ TangentSpace I x))
    {γ : ℝ → X} {s : Set ℝ} (hγ : IsLocalLipschitzCurveOn I γ s) :
    IsLocalLipschitzCurveOn I (WithMetric.toWithMetric g_R ∘ γ) s := by
  rw [isLocalLipschitzCurveOn_iff] at hγ ⊢
  refine ⟨WithMetric.continuous_toWithMetric.comp_continuousOn hγ.1, fun t₀ ht₀ ↦ ?_⟩
  obtain ⟨u, C, hu, hm, hlip⟩ := hγ.2 t₀ ht₀
  refine ⟨u, C, hu, fun t ht ↦ ?_, fun x hx y hy ↦ ?_⟩
  · rw [Function.comp_apply, extChartAt_source, WithMetric.mem_chartAt_source_iff]
    exact extChartAt_source I (γ t₀) ▸ hm ht
  · simp only [Function.comp_apply, WithMetric.extChartAt_apply]
    exact hlip hx hy

private theorem deriv_dist_le_norm_curveVelocity_withMetric [I.Boundaryless]
    (g_R : ContMDiffRiemannianMetric I ∞ E (fun x : X ↦ TangentSpace I x))
    [T2Space X] [PreconnectedSpace X]
    (α : ℝ → WithMetric g_R) (a t : ℝ)
    (hα : MDifferentiableAt 𝓘(ℝ, ℝ) I α t)
    (hf : let _ : MetricSpace (WithMetric g_R) := MetricSpace.ofRiemannianMetric I (WithMetric g_R);
      DifferentiableAt ℝ (fun s ↦ dist (α a) (α s)) t) :
    let _ : MetricSpace (WithMetric g_R) := MetricSpace.ofRiemannianMetric I (WithMetric g_R)
    deriv (fun s ↦ dist (α a) (α s)) t ≤ ‖curveVelocity I α t‖ := by
  let _ : MetricSpace (WithMetric g_R) := MetricSpace.ofRiemannianMetric I (WithMetric g_R)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set φ : ℝ → E := extChartAt I (α t) ∘ α
  set ψ : E → WithMetric g_R := ⇑(extChartAt I (α t)).symm
  have hφ_md : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) φ t :=
    (mdifferentiableAt_extChartAt (I := I) (mem_chart_source H (α t))).comp t hα
  set v : E := deriv φ t
  have hψ_at : ContMDiffAt 𝓘(ℝ, E) I 1 ψ (φ t) :=
    (contMDiffWithinAt_extChartAt_symm_target_self (I := I) (n := 1) (α t)).contMDiffAt
      (extChartAt_target_mem_nhds (I := I) (α t))
  have hψ_v : mfderiv 𝓘(ℝ, E) I ψ (φ t) v = curveVelocity I α t := by
    have hev : ψ ∘ φ =ᶠ[𝓝 t] α := Filter.eventually_of_mem
      (hα.continuousAt.preimage_mem_nhds (extChartAt_source_mem_nhds (I := I) (α t)))
      fun _ hs ↦ (extChartAt I (α t)).left_inv hs
    rw [← hev.curveVelocity_eq]
    exact ((hψ_at.mdifferentiableAt one_ne_zero).curveVelocity_comp_mfderiv
      hφ_md.differentiableAt.hasDerivAt).symm
  have hnorm_v : ‖mfderiv 𝓘(ℝ, E) I ψ (φ t) v‖ = ‖curveVelocity I α t‖ :=
    (by rintro _ _ rfl _ _ rfl; rfl :
      ∀ {p q : WithMetric g_R} (_ : p = q) {u : TangentSpace I p} {w : TangentSpace I q},
        HEq u w → ‖u‖ = ‖w‖)
      ((extChartAt I (α t)).left_inv (mem_extChartAt_source (α t)))
      (heq_of_eq hψ_v)
  set U : Set E := {z | ContMDiffAt 𝓘(ℝ, E) I 1 ψ z}
  have hU : IsOpen U := TauCeti.isOpen_setOfPred_contMDiffAt (by simp)
  have hcont_v : ContinuousAt (fun z : E ↦ ‖mfderiv 𝓘(ℝ, E) I ψ z v‖) (φ t) :=
    (ContMDiffOn.continuousOn_norm_mfderiv (fun z (hz : z ∈ U) ↦ hz.contMDiffWithinAt)
      le_rfl hU v).continuousAt (hU.mem_nhds hψ_at)
  obtain ⟨r₁, hr₁, hr₁_mem⟩ := Metric.eventually_nhds_iff_ball.mp <| Filter.Eventually.and
    (hU.mem_nhds hψ_at) <| hcont_v.eventually_lt continuousAt_const
      (by rw [hnorm_v]; exact lt_add_of_pos_right _ (half_pos hε))
  obtain ⟨r₂, hr₂, C, hlip_ψ⟩ :=
    TauCeti.IsRiemannianManifold.exists_lipschitzOnWith_of_contMDiffAt hψ_at
  have hcomp : Tendsto (fun h : ℝ ↦ t + h) (𝓝[>] (0 : ℝ)) (𝓝 t) :=
    ((continuous_const_add t).tendsto' 0 t (add_zero t)).mono_left nhdsWithin_le_nhds
  have hv_tend : Tendsto (fun h : ℝ ↦ φ t + h • v) (𝓝[>] (0 : ℝ)) (𝓝 (φ t)) :=
    ((continuous_const.add (continuous_id.smul continuous_const)).tendsto' 0 (φ t)
      (by simp [φ])).mono_left nhdsWithin_le_nhds
  refine le_of_tendsto hf.hasDerivAt.tendsto_slope_zero_right ?_
  filter_upwards [hcomp.eventually
    (hα.continuousAt.preimage_mem_nhds (extChartAt_source_mem_nhds (I := I) (α t))),
    hcomp.eventually (hφ_md.differentiableAt.continuousAt.preimage_mem_nhds
      (Metric.ball_mem_nhds (φ t) hr₂)),
    hv_tend.eventually (Metric.ball_mem_nhds (φ t) (lt_min hr₁ hr₂)),
    Metric.tendsto_nhds.mp hφ_md.differentiableAt.hasDerivAt.tendsto_slope_zero_right
      (ε / (2 * (C + 1))) (by positivity), self_mem_nhdsWithin]
    with h hsrc hφh hv_ball hrem (hpos : 0 < h)
  have hed1 : edist (α t) (ψ (φ t + h • v)) ≤
      ENNReal.ofReal (h * (‖curveVelocity I α t‖ + ε / 2)) := by
    calc edist (α t) (ψ (φ t + h • v))
        = edist (ψ (φ t)) (ψ (φ t + h • v)) := by
          congr 1; exact ((extChartAt I (α t)).left_inv (mem_extChartAt_source (α t))).symm
      _ ≤ ENNReal.ofReal (h * (‖curveVelocity I α t‖ + ε / 2)) := by
        have hseg : segment ℝ (φ t) (φ t + h • v) ⊆ Metric.ball (φ t) r₁ :=
          (convex_ball (φ t) r₁).segment_subset (Metric.mem_ball_self hr₁)
            (Metric.ball_subset_ball (min_le_left _ _) hv_ball)
        refine TauCeti.IsRiemannianManifold.edist_le_of_norm_mfderiv_le
          (fun z hz ↦ (hr₁_mem z (hseg hz)).1) fun z hz ↦ ?_
        have hdiff_v : (φ t + h • v - φ t : E) = h • v := by abel
        rw [(congrArg (mfderiv 𝓘(ℝ, E) I ψ z) hdiff_v).trans
          ((mfderiv 𝓘(ℝ, E) I ψ z).map_smul h v), norm_smul, Real.norm_of_nonneg hpos.le]
        exact mul_le_mul_of_nonneg_left (hr₁_mem z (hseg hz)).2.le hpos.le
  have hed2 : edist (ψ (φ t + h • v)) (α (t + h)) ≤ ENNReal.ofReal (h * (ε / 2)) := by
    rw [← (extChartAt I (α t)).left_inv hsrc]
    refine (hlip_ψ (Metric.ball_subset_ball (min_le_right _ _) hv_ball) hφh).trans ?_
    rw [edist_dist, dist_comm, dist_eq_norm, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul C.coe_nonneg]
    refine ENNReal.ofReal_le_ofReal ?_
    have hrem' : ‖φ (t + h) - φ t - h • v‖ ≤ h * (ε / (2 * (C + 1))) := by
      rw [← smul_inv_smul₀ hpos.ne' (φ (t + h) - φ t), ← smul_sub, norm_smul,
        Real.norm_of_nonneg hpos.le, ← dist_eq_norm]
      exact mul_le_mul_of_nonneg_left hrem.le hpos.le
    rw [show φ (t + h) - (φ t + h • v) = φ (t + h) - φ t - h • v by abel]
    exact ((mul_le_mul_of_nonneg_left hrem' C.coe_nonneg).trans_eq (by
      calc (C : ℝ) * (h * (ε / (2 * (C + 1))))
          = h * (ε / 2) * ((C : ℝ) / (C + 1)) := by field_simp)).trans
      (mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).mpr (by linarith)))
  have hed :=
    (edist_triangle (α t) (ψ (φ t + h • v)) (α (t + h))).trans (add_le_add hed1 hed2)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), edist_dist,
    ENNReal.ofReal_le_ofReal_iff (by positivity), smul_eq_mul, inv_mul_eq_div,
    div_le_iff₀ hpos] at *
  linarith [dist_triangle (α a) (α t) (α (t + h))]

private theorem norm_curveVelocity_le_of_lipschitzOnWith [T2Space X] [PreconnectedSpace X]
    (g_R : ContMDiffRiemannianMetric I ∞ E (fun x : X ↦ TangentSpace I x))
    {γ_w : ℝ → WithMetric g_R} {a b t : ℝ} {K : ℝ≥0}
    (hlip : let _ : MetricSpace (WithMetric g_R) :=
        MetricSpace.ofRiemannianMetric I (WithMetric g_R);
      LipschitzOnWith K γ_w (Icc a b))
    (ht : t ∈ Ioo a b) (hmd : MDifferentiableAt 𝓘(ℝ, ℝ) I γ_w t) :
    ‖curveVelocity I γ_w t‖ ≤ K := by
  let _ : MetricSpace (WithMetric g_R) := MetricSpace.ofRiemannianMetric I (WithMetric g_R)
  refine le_of_forall_gt_imp_ge_of_dense fun r hr ↦ ?_
  rcases eq_or_lt_of_le K.coe_nonneg with hK0 | hKpos
  · have hK0' : K = 0 := NNReal.coe_eq_zero.mp hK0.symm
    have hconst : γ_w =ᶠ[𝓝 t] fun _ ↦ γ_w t := by
      filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
      have hd := hlip ⟨ht.1.le, ht.2.le⟩ hs
      rw [hK0', ENNReal.coe_zero, zero_mul, nonpos_iff_eq_zero, edist_eq_zero] at hd
      exact hd.symm
    rw [hconst.curveVelocity_eq, curveVelocity_const, norm_zero]
    linarith [K.coe_nonneg]
  · have hr' : 1 < r / K := (one_lt_div hKpos).mpr hr
    have hrpos : 0 < r := hKpos.trans hr
    have hev := TauCeti.Manifold.eventually_enorm_apply_extChartAt_sub_le (I := I) (γ_w t) hr'
      (F := TangentSpace I (γ_w t))
    have hcomp : Tendsto (fun h : ℝ ↦ γ_w (t + h)) (𝓝[>] (0 : ℝ)) (𝓝 (γ_w t)) :=
      (hmd.continuousAt.tendsto.comp ((continuous_const_add t).tendsto' 0 t (add_zero t))).mono_left
        nhdsWithin_le_nhds
    have hmem : ∀ᶠ h : ℝ in 𝓝[>] 0, t + h ∈ Icc a b := by
      filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr ht.2)] with h hh
      exact ⟨by linarith [ht.1, hh.1], by linarith [hh.2]⟩
    have hchart : HasDerivAt (extChartAt I (γ_w t) ∘ γ_w) (curveVelocity I γ_w t) t :=
      hasDerivAt_extChartAt_comp_curve (hasMFDerivAt_curveVelocity hmd)
    let L : E →L[ℝ] TangentSpace I (γ_w t) :=
      (LinearMap.id : E →ₗ[ℝ] TangentSpace I (γ_w t)).toContinuousLinearMap
    have hslope : Tendsto (fun h : ℝ ↦ ‖h⁻¹ • L (extChartAt I (γ_w t) (γ_w (t + h)) -
        extChartAt I (γ_w t) (γ_w t))‖)
        (𝓝[>] 0) (𝓝 ‖L (curveVelocity I γ_w t)‖) := by
      have htr : Tendsto (fun h : ℝ ↦ slope (extChartAt I (γ_w t) ∘ γ_w) t (t + h))
          (𝓝[>] 0) (𝓝 (curveVelocity I γ_w t)) := by
        refine (hasDerivAt_iff_tendsto_slope.mp hchart).comp ?_
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          ((continuous_const_add t).tendsto' 0 t (add_zero t) |>.mono_left nhdsWithin_le_nhds)
          (eventually_nhdsWithin_of_forall fun h (hh : 0 < h) ↦ ?_)
        simp only [mem_compl_iff, mem_singleton_iff]
        linarith
      have hL := (L.continuous.continuousAt.tendsto.comp htr).norm
      simpa only [Function.comp_apply, slope_def_module, add_sub_cancel_left, L.map_smul] using hL
    have hslope' : Tendsto (fun h : ℝ ↦ ‖h⁻¹ • L (extChartAt I (γ_w t) (γ_w (t + h)) -
        extChartAt I (γ_w t) (γ_w t))‖)
        (𝓝[>] 0) (𝓝 ‖curveVelocity I γ_w t‖) := hslope
    refine le_of_tendsto hslope' ?_
    filter_upwards [hcomp.eventually hev, hmem, self_mem_nhdsWithin] with h hh hth (hpos : 0 < h)
    have hbound : ‖L (extChartAt I (γ_w t) (γ_w (t + h)) -
        extChartAt I (γ_w t) (γ_w t))‖ₑ ≤
        ENNReal.ofReal (r / K) * ‖ContinuousLinearMap.id ℝ (TangentSpace I (γ_w t))‖ₑ *
          edist (γ_w t) (γ_w (t + h)) :=
      hh (ContinuousLinearMap.id ℝ (TangentSpace I (γ_w t)))
    have hdist : edist (γ_w t) (γ_w (t + h)) ≤ (K : ℝ≥0∞) * ENNReal.ofReal h := by
      refine (hlip ⟨ht.1.le, ht.2.le⟩ hth).trans ?_
      rw [edist_dist, Real.dist_eq, show t - (t + h) = -h by ring, abs_neg, abs_of_pos hpos]
    have hid_le : ‖ContinuousLinearMap.id ℝ (TangentSpace I (γ_w t))‖ₑ ≤ 1 := by
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_one.mpr ContinuousLinearMap.norm_id_le
    have hle : ‖L (extChartAt I (γ_w t) (γ_w (t + h)) -
        extChartAt I (γ_w t) (γ_w t))‖ₑ ≤ ENNReal.ofReal (r * h) := by
      have h1 : ‖L (extChartAt I (γ_w t) (γ_w (t + h)) -
            extChartAt I (γ_w t) (γ_w t))‖ₑ ≤
          ENNReal.ofReal (r / K) * 1 * ((K : ℝ≥0∞) * ENNReal.ofReal h) := by
        calc ‖L (extChartAt I (γ_w t) (γ_w (t + h)) -
              extChartAt I (γ_w t) (γ_w t))‖ₑ
            ≤ ENNReal.ofReal (r / K) *
                ‖ContinuousLinearMap.id ℝ (TangentSpace I (γ_w t))‖ₑ *
                edist (γ_w t) (γ_w (t + h)) := hbound
          _ ≤ ENNReal.ofReal (r / K) * 1 * ((K : ℝ≥0∞) * ENNReal.ofReal h) := by gcongr
      refine h1.trans_eq ?_
      rw [mul_one, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity), ← mul_assoc, div_mul_cancel₀ _ hKpos.ne']
    have hle' : ‖L (extChartAt I (γ_w t) (γ_w (t + h)) -
        extChartAt I (γ_w t) (γ_w t))‖ ≤ r * h := by
      rw [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (mul_pos hrpos hpos).le] at hle
      exact hle
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
    calc h⁻¹ * ‖L (extChartAt I (γ_w t) (γ_w (t + h)) -
          extChartAt I (γ_w t) (γ_w t))‖
        ≤ h⁻¹ * (r * h) := mul_le_mul_of_nonneg_left hle' (inv_nonneg.mpr hpos.le)
      _ = r := by field_simp [hpos.ne']

private theorem aestronglyMeasurable_norm_curveVelocity_Icc [I.Boundaryless]
    (g_R : ContMDiffRiemannianMetric I ∞ E (fun x : X ↦ TangentSpace I x))
    {γ : ℝ → X} {a b : ℝ} (hγ : IsLocalLipschitzCurveOn I γ (Icc a b)) :
    AEStronglyMeasurable (fun t ↦ ‖curveVelocity I (WithMetric.toWithMetric g_R ∘ γ) t‖)
      (volume.restrict (Icc a b)) := by
  set γ_w : ℝ → WithMetric g_R := WithMetric.toWithMetric g_R ∘ γ
  have hγw : IsLocalLipschitzCurveOn I γ_w (Icc a b) :=
    isLocalLipschitzCurveOn_toWithMetric g_R hγ
  rw [isLocalLipschitzCurveOn_iff] at hγw
  rcases le_or_gt b a with hba | hab
  · rw [Measure.restrict_eq_zero.mpr (by simp [Real.volume_Icc, hba])]
    exact aestronglyMeasurable_zero_measure _
  have hopen : ∀ t₀ ∈ Icc a b, ∃ r > 0,
      Icc a b ∩ Metric.ball t₀ r ⊆ (γ_w ⁻¹' (extChartAt I (γ_w t₀)).source) :=
    fun t₀ ht₀ ↦
    let ⟨u, _, hu, hm, _⟩ := hγw.2 t₀ ht₀
    let ⟨r, hr, hs⟩ := Metric.mem_nhdsWithin_iff.mp hu
    ⟨r, hr, fun _ ht ↦ hm (hs (inter_comm _ _ ▸ ht))⟩
  choose r hr hsub using hopen
  obtain ⟨F, hF⟩ := isCompact_Icc.elim_nhdsWithin_subcover'
    (fun t₀ ht₀ ↦ Icc a b ∩ Metric.ball t₀ (r t₀ ht₀))
    (fun t₀ ht₀ ↦ inter_mem_nhdsWithin _ (Metric.ball_mem_nhds t₀ (hr t₀ ht₀)))
  rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
  have hcov : Ioo a b = ⋃ p : F, Ioo a b ∩ Metric.ball p.val.val (r p.val.val p.val.property) := by
    ext t; constructor
    · intro ht
      obtain ⟨p, hpF, htp⟩ := mem_iUnion₂.mp (hF (Ioo_subset_Icc_self ht))
      exact mem_iUnion.mpr ⟨⟨p, hpF⟩, ht, htp.2⟩
    · intro ht
      obtain ⟨_, ht1, _⟩ := mem_iUnion.mp ht
      exact ht1
  rw [hcov, aestronglyMeasurable_iUnion_iff]
  rintro ⟨⟨t₀, ht₀⟩, _⟩
  set U : Set ℝ := Ioo a b ∩ Metric.ball t₀ (r t₀ ht₀)
  have hU_open : IsOpen U := isOpen_Ioo.inter isOpen_ball
  set φ : ℝ → E := extChartAt I (γ_w t₀) ∘ γ_w
  set Fnorm : E × E → ℝ :=
    fun p ↦ ‖mfderiv 𝓘(ℝ, E) I (extChartAt I (γ_w t₀)).symm p.1 p.2‖
  have hcont_chart : ContinuousOn φ U :=
    (continuousOn_extChartAt (γ_w t₀)).comp (hγw.1.mono fun _ ht ↦ Ioo_subset_Icc_self ht.1)
      fun t ht ↦ hsub t₀ ht₀ ⟨Ioo_subset_Icc_self ht.1, ht.2⟩
  let S_c : Set E := {p : E | ContMDiffAt 𝓘(ℝ, E) I 1 (extChartAt I (γ_w t₀)).symm p}
  have hc_open : IsOpen S_c := TauCeti.isOpen_setOfPred_contMDiffAt (by simp)
  have hcont_norm : ContinuousOn Fnorm ((extChartAt I (γ_w t₀)).target ×ˢ univ) := by
    have hsub_u : (extChartAt I (γ_w t₀)).target ⊆ S_c := fun p hp ↦
      (contMDiffWithinAt_extChartAt_symm_target (n := 1) (γ_w t₀) hp).contMDiffAt
        (extChartAt_target_mem_nhds' hp)
    exact (ContMDiffOn.continuousOn_norm_mfderiv_apply
      (fun (z : E) (hz : z ∈ S_c) ↦ hz.contMDiffWithinAt)
      le_rfl hc_open).mono (prod_mono hsub_u Subset.rfl)
  borelize E
  have hφ_ae : AEStronglyMeasurable φ (volume.restrict U) :=
    hcont_chart.aestronglyMeasurable hU_open.measurableSet
  have hd_ae : AEStronglyMeasurable (deriv φ) (volume.restrict U) :=
    (stronglyMeasurable_deriv φ).aestronglyMeasurable
  have hpair_ae : AEStronglyMeasurable (fun t ↦ (φ t, deriv φ t)) (volume.restrict U) :=
    hφ_ae.prodMk hd_ae
  have hmaps : ∀ t ∈ U, (φ t, deriv φ t) ∈ (extChartAt I (γ_w t₀)).target ×ˢ univ :=
    fun t ht ↦ ⟨(extChartAt I (γ_w t₀)).map_source
      (hsub t₀ ht₀ ⟨Ioo_subset_Icc_self ht.1, ht.2⟩), mem_univ _⟩
  have hF_ae : AEStronglyMeasurable (fun t ↦ Fnorm (φ t, deriv φ t)) (volume.restrict U) := by
    have hV : IsOpen ((extChartAt I (γ_w t₀)).target ×ˢ (univ : Set E)) :=
      (isOpen_extChartAt_target (γ_w t₀)).prod isOpen_univ
    have hF_v : AEStronglyMeasurable Fnorm ((Measure.map (fun t ↦ (φ t, deriv φ t))
        (volume.restrict U)).restrict ((extChartAt I (γ_w t₀)).target ×ˢ (univ : Set E))) :=
      hcont_norm.aestronglyMeasurable_of_isSeparable hV.measurableSet
        (TopologicalSpace.IsSeparable.of_separableSpace _)
    rw [Measure.restrict_eq_self_of_ae_mem] at hF_v
    · exact hF_v.comp_aemeasurable hpair_ae.aemeasurable
    · refine (ae_map_iff hpair_ae.aemeasurable hV.measurableSet).mpr ?_
      exact (ae_restrict_mem hU_open.measurableSet).mono hmaps
  refine hF_ae.congr ?_
  filter_upwards [ae_mono (Measure.restrict_mono (fun _ (ht : _ ∈ U) ↦ Ioo_subset_Icc_self ht.1)
      le_rfl) ((isLocalLipschitzCurveOn_toWithMetric g_R hγ).ae_mdifferentiableAt_Icc),
    ae_restrict_mem hU_open.measurableSet] with t hmd ht
  have hmemU : t ∈ U := ht
  have hsrc : γ_w t ∈ (extChartAt I (γ_w t₀)).source :=
    hsub t₀ ht₀ ⟨Ioo_subset_Icc_self hmemU.1, hmemU.2⟩
  have hψ_at : ContMDiffAt 𝓘(ℝ, E) I 1 (extChartAt I (γ_w t₀)).symm (φ t) :=
    (contMDiffWithinAt_extChartAt_symm_target (n := 1) (γ_w t₀)
      ((extChartAt I (γ_w t₀)).map_source hsrc)).contMDiffAt
      (extChartAt_target_mem_nhds' ((extChartAt I (γ_w t₀)).map_source hsrc))
  have hφ_md : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) φ t :=
    (mdifferentiableAt_extChartAt (I := I) (extChartAt_source I (γ_w t₀) ▸ hsrc)).comp t hmd
  have hev : (extChartAt I (γ_w t₀)).symm ∘ φ =ᶠ[𝓝 t] γ_w := Filter.eventually_of_mem
    (hmd.continuousAt.preimage_mem_nhds ((isOpen_extChartAt_source (I := I) _).mem_nhds hsrc))
    fun _ hs ↦ (extChartAt I (γ_w t₀)).left_inv hs
  have hvel : mfderiv 𝓘(ℝ, E) I (extChartAt I (γ_w t₀)).symm (φ t) (deriv φ t) =
      curveVelocity I γ_w t := by
    rw [← hev.curveVelocity_eq]
    exact ((hψ_at.mdifferentiableAt one_ne_zero).curveVelocity_comp_mfderiv
      hφ_md.differentiableAt.hasDerivAt).symm
  dsimp only [Fnorm]
  rw [← hvel]
  exact (by rintro _ _ rfl _ _ rfl; rfl :
    ∀ {p q : WithMetric g_R} (_ : p = q) {u : TangentSpace I p} {w : TangentSpace I q},
      HEq u w → ‖u‖ = ‖w‖) ((extChartAt I (γ_w t₀)).left_inv hsrc) HEq.rfl

private theorem intervalIntegrable_norm_curveVelocity [T2Space X] [PreconnectedSpace X]
    [I.Boundaryless]
    (g_R : ContMDiffRiemannianMetric I ∞ E (fun x : X ↦ TangentSpace I x))
    {γ : ℝ → X} {a b : ℝ} (hγ : IsLocalLipschitzCurveOn I γ (Icc a b)) (hab : a ≤ b) :
    IntervalIntegrable (fun t ↦ ‖curveVelocity I (WithMetric.toWithMetric g_R ∘ γ) t‖)
      volume a b := by
  let _ : MetricSpace (WithMetric g_R) := MetricSpace.ofRiemannianMetric I (WithMetric g_R)
  obtain ⟨K, hlip⟩ := hγ.lipschitzOnWith_withMetric g_R
  set γ_w : ℝ → WithMetric g_R := WithMetric.toWithMetric g_R ∘ γ
  have hγw : IsLocalLipschitzCurveOn I γ_w (Icc a b) :=
    isLocalLipschitzCurveOn_toWithMetric g_R hγ
  have hmeas : AEStronglyMeasurable (fun t ↦ ‖curveVelocity I γ_w t‖)
      (volume.restrict (Ioc a b)) :=
    (aestronglyMeasurable_norm_curveVelocity_Icc g_R hγ).mono_measure
      (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
  have hbound : ∀ᵐ t ∂(volume.restrict (Ioc a b)),
      ‖‖curveVelocity I γ_w t‖‖ ≤ K := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    filter_upwards [ae_mono (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)
      hγw.ae_mdifferentiableAt_Icc, ae_restrict_mem measurableSet_Ioo] with t hmd ht
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact norm_curveVelocity_le_of_lipschitzOnWith g_R hlip ht hmd
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
    (IntegrableOn.of_bound measure_Ioc_lt_top hmeas K hbound)

private theorem dist_withMetric_le_integral_norm_curveVelocity [T2Space X] [PreconnectedSpace X]
    [I.Boundaryless]
    (g_R : ContMDiffRiemannianMetric I ∞ E (fun x : X ↦ TangentSpace I x))
    {γ : ℝ → X} {a b x y : ℝ} (hγ : IsLocalLipschitzCurveOn I γ (Icc a b))
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (hxy : x ≤ y) :
    let _ : MetricSpace (WithMetric g_R) := MetricSpace.ofRiemannianMetric I (WithMetric g_R)
    dist (WithMetric.toWithMetric g_R (γ x)) (WithMetric.toWithMetric g_R (γ y)) ≤
      ∫ r in x..y, ‖curveVelocity I (WithMetric.toWithMetric g_R ∘ γ) r‖ := by
  let _ : MetricSpace (WithMetric g_R) := MetricSpace.ofRiemannianMetric I (WithMetric g_R)
  obtain ⟨K, hlip⟩ := hγ.lipschitzOnWith_withMetric g_R
  set γ_w : ℝ → WithMetric g_R := WithMetric.toWithMetric g_R ∘ γ
  have hγw : IsLocalLipschitzCurveOn I γ_w (Icc a b) :=
    isLocalLipschitzCurveOn_toWithMetric g_R hγ
  set φ : ℝ → ℝ := fun s ↦ dist (γ_w x) (γ_w s)
  have hφ_lip : LipschitzOnWith K φ (Icc x y) := by
    intro s hs t ht
    rw [edist_dist, edist_dist, Real.dist_eq]
    have hsub : |dist (γ_w x) (γ_w s) - dist (γ_w x) (γ_w t)| ≤ dist (γ_w s) (γ_w t) := by
      simpa only [dist_comm (γ_w x)] using abs_dist_sub_le (γ_w s) (γ_w t) (γ_w x)
    refine (ENNReal.ofReal_le_ofReal hsub).trans ?_
    rw [← edist_dist, ← edist_dist]
    exact show edist (γ_w s) (γ_w t) ≤ K * edist s t from
      hlip (Icc_subset_Icc hx.1 hy.2 hs) (Icc_subset_Icc hx.1 hy.2 ht)
  have hφ_ac : AbsolutelyContinuousOnInterval φ x y := by
    rw [← uIcc_of_le hxy] at hφ_lip
    exact hφ_lip.absolutelyContinuousOnInterval
  have hftc : ∫ r in x..y, deriv φ r = φ y - φ x := hφ_ac.integral_deriv_eq_sub
  have hφx : φ x = 0 := dist_self _
  have hint_deriv : IntervalIntegrable (deriv φ) volume x y := hφ_ac.intervalIntegrable_deriv
  have hint_vel : IntervalIntegrable (fun r ↦ ‖curveVelocity I γ_w r‖) volume x y :=
    (intervalIntegrable_norm_curveVelocity g_R hγ (hx.1.trans hx.2)).mono_set (uIcc_subset_uIcc
      (by rwa [uIcc_of_le (hx.1.trans hx.2)] : x ∈ uIcc a b)
      (by rwa [uIcc_of_le (hx.1.trans hx.2)] : y ∈ uIcc a b))
  have hae_le : ∀ᵐ r ∂(volume.restrict (Ioc x y)),
      deriv φ r ≤ ‖curveVelocity I γ_w r‖ := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    have hae_diff : ∀ᵐ r ∂(volume.restrict (Ioo x y)), DifferentiableAt ℝ φ r := by
      rw [ae_restrict_iff' measurableSet_Ioo]
      filter_upwards [hφ_ac.ae_differentiableAt] with r hr hmem
      exact hr (Icc_subset_uIcc (Ioo_subset_Icc_self hmem))
    filter_upwards [ae_mono (Measure.restrict_mono (Ioo_subset_Icc_self.trans
      (Icc_subset_Icc hx.1 hy.2)) le_rfl) hγw.ae_mdifferentiableAt_Icc,
      hae_diff] with r hmd hdiff
    exact deriv_dist_le_norm_curveVelocity_withMetric g_R γ_w x r hmd hdiff
  calc dist (γ_w x) (γ_w y) = φ y - φ x := by simp [φ]
    _ = ∫ r in x..y, deriv φ r := hftc.symm
    _ = ∫ r in Ioc x y, deriv φ r := intervalIntegral.integral_of_le hxy
    _ ≤ ∫ r in Ioc x y, ‖curveVelocity I γ_w r‖ := by
        refine setIntegral_mono_ae_restrict ?_ ?_ hae_le
        · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hxy).mp hint_deriv
        · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hxy).mp hint_vel
    _ = ∫ r in x..y, ‖curveVelocity I γ_w r‖ := (intervalIntegral.integral_of_le hxy).symm

private theorem pathELength_eq_ofReal_sub_of_unitSpeed_ae
    (g_R : ContMDiffRiemannianMetric I ∞ E (fun x : X ↦ TangentSpace I x))
    {γ : ℝ → X} {a b s t : ℝ} (has : a ≤ s) (htb : t ≤ b)
    (hunit : ∀ᵐ r ∂(volume.restrict (Icc a b)),
      MDifferentiableAt 𝓘(ℝ, ℝ) I (WithMetric.toWithMetric g_R ∘ γ) r ∧
        ‖curveVelocity I (WithMetric.toWithMetric g_R ∘ γ) r‖ = 1) :
    Manifold.pathELength I (WithMetric.toWithMetric g_R ∘ γ) s t = ENNReal.ofReal (t - s) := by
  rw [Manifold.pathELength_eq_lintegral_mfderiv_Icc]
  have hae : ∀ᵐ r ∂(volume.restrict (Icc s t)),
      ‖mfderiv 𝓘(ℝ, ℝ) I (WithMetric.toWithMetric g_R ∘ γ) r 1‖ₑ =
        (1 : ℝ≥0∞) := by
    filter_upwards [ae_mono (Measure.restrict_mono (Icc_subset_Icc has htb) le_rfl) hunit]
      with r ⟨_, hr1⟩
    rw [← ofReal_norm]
    have h1 : ‖mfderiv 𝓘(ℝ, ℝ) I (WithMetric.toWithMetric g_R ∘ γ) r 1‖ =
        ‖curveVelocity I (WithMetric.toWithMetric g_R ∘ γ) r‖ := by
      simp only [curveVelocity_apply]; rfl
    rw [h1, hr1, ENNReal.ofReal_one]
  rw [lintegral_congr_ae hae, lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc,
    one_mul]

private theorem exists_unitSpeed_reparam_of_isLocalLipschitzCurveOn [T2Space X]
    [PreconnectedSpace X] [I.Boundaryless]
    (g_R : ContMDiffRiemannianMetric I ∞ E (fun x : X ↦ TangentSpace I x))
    {γ : ℝ → X} {a b : ℝ} (hab : a < b) (hγ : IsLocalLipschitzCurveOn I γ (Icc a b))
    (P : ℝ → Prop) (hP : ∀ᵐ t ∂(volume.restrict (Icc a b)), P t)
    (hne : ∀ᵐ t ∂(volume.restrict (Icc a b)),
      MDifferentiableAt 𝓘(ℝ, ℝ) I γ t ∧ curveVelocity I γ t ≠ 0) :
    ∃ (γ' : ℝ → X) (L : ℝ) (φ : ℝ → ℝ) (ℓ : ℝ → ℝ),
      0 < L ∧ StrictMonoOn φ (Icc 0 L) ∧ ContinuousOn φ (Icc 0 L) ∧
      φ 0 = a ∧ φ L = b ∧ EqOn γ' (γ ∘ φ) (Icc 0 L) ∧
      StrictMonoOn ℓ (Icc a b) ∧ (∀ t ∈ Icc a b, ℓ t ∈ Icc 0 L ∧ φ (ℓ t) = t) ∧
      (∀ s ∈ Icc 0 L, φ s ∈ Icc a b ∧ ℓ (φ s) = s) ∧
      (∀ Z : Set ℝ, Z ⊆ Icc a b → volume Z = 0 → volume (ℓ '' Z) = 0) ∧
      (let _ : MetricSpace (WithMetric g_R) := MetricSpace.ofRiemannianMetric I (WithMetric g_R);
        LipschitzOnWith 1 (WithMetric.toWithMetric g_R ∘ γ') (Icc 0 L)) ∧
      (∀ᵐ s ∂(volume.restrict (Icc 0 L)),
        MDifferentiableAt 𝓘(ℝ, ℝ) I γ' s ∧
        MDifferentiableAt 𝓘(ℝ, ℝ) I γ (φ s) ∧ P (φ s) ∧
        (∃ c : ℝ, 0 < c ∧ curveVelocity I γ' s = c • curveVelocity I γ (φ s)) ∧
        MDifferentiableAt 𝓘(ℝ, ℝ) I (WithMetric.toWithMetric g_R ∘ γ') s ∧
        ‖curveVelocity I (WithMetric.toWithMetric g_R ∘ γ') s‖ = 1) := by
  let _ : MetricSpace (WithMetric g_R) := MetricSpace.ofRiemannianMetric I (WithMetric g_R)
  set γ_w : ℝ → WithMetric g_R := WithMetric.toWithMetric g_R ∘ γ
  have hγw : IsLocalLipschitzCurveOn I γ_w (Icc a b) :=
    isLocalLipschitzCurveOn_toWithMetric g_R hγ
  set v : ℝ → ℝ := fun r ↦ ‖curveVelocity I γ_w r‖
  have hint_ab : IntervalIntegrable v volume a b :=
    intervalIntegrable_norm_curveVelocity g_R hγ hab.le
  have hv_nonneg : ∀ r, 0 ≤ v r := fun r ↦ norm_nonneg _
  have hv_pos : ∀ᵐ r ∂(volume.restrict (Icc a b)), 0 < v r := by
    filter_upwards [hne] with r ⟨hmd, hne0⟩
    rw [norm_pos_iff]
    intro hzero
    apply hne0
    have hto_md : MDifferentiableAt I I (WithMetric.toWithMetric g_R) (γ r) :=
      (WithMetric.hasMFDerivAt_toWithMetric (γ r)).mdifferentiableAt
    have hm := mfderiv_comp (I := 𝓘(ℝ, ℝ)) (I' := I) (I'' := I) r hto_md hmd
    have hcomp_v : curveVelocity I γ_w r =
        (mfderiv I I (WithMetric.toWithMetric g_R) (γ r)) (curveVelocity I γ r) := by
      rw [curveVelocity_apply, curveVelocity_apply, hm]; rfl
    rw [WithMetric.mfderiv_toWithMetric_apply] at hcomp_v
    change curveVelocity I γ r = 0
    rw [← hcomp_v, hzero]; rfl
  set ℓ : ℝ → ℝ := fun t ↦ ∫ r in a..t, v r
  set L : ℝ := ℓ b
  have hint_sub : ∀ {x y : ℝ}, x ∈ Icc a b → y ∈ Icc a b →
      IntervalIntegrable v volume x y :=
    fun hx hy ↦ hint_ab.mono_set
      (uIcc_subset_uIcc (uIcc_of_le hab.le ▸ hx) (uIcc_of_le hab.le ▸ hy))
  have hℓ_sub : ∀ {x y : ℝ}, x ∈ Icc a b → y ∈ Icc a b →
      ℓ y - ℓ x = ∫ r in x..y, v r := by
    intro x y hx hy
    have hx' : IntervalIntegrable v volume a x := hint_sub (left_mem_Icc.mpr hab.le) hx
    have hxy' : IntervalIntegrable v volume x y := hint_sub hx hy
    have hadd := intervalIntegral.integral_add_adjacent_intervals hx' hxy'
    dsimp only [ℓ]
    linarith
  have hℓ_strictMono : StrictMonoOn ℓ (Icc a b) := by
    intro x hx y hy hxy
    rw [← sub_pos, hℓ_sub hx hy, intervalIntegral.integral_of_le hxy.le,
      setIntegral_pos_iff_support_of_nonneg_ae (Eventually.of_forall hv_nonneg)
        ((hint_sub hx hy).1)]
    have hsub_occ : Ioc x y ⊆ Icc a b := Ioc_subset_Icc_self.trans (Icc_subset_Icc hx.1 hy.2)
    have hae_pos : ∀ᵐ r ∂(volume.restrict (Ioc x y)), r ∈ Function.support v := by
      filter_upwards [ae_mono (Measure.restrict_mono hsub_occ le_rfl) hv_pos] with r hr
      exact hr.ne'
    have hdiff_null : volume (Ioc x y \ Function.support v) = 0 := by
      rw [ae_restrict_iff' measurableSet_Ioc] at hae_pos
      refine measure_mono_null (fun r hr ↦ fun hnot ↦ hr.2 (hnot hr.1)) (ae_iff.mp hae_pos)
    rw [pos_iff_ne_zero]
    intro hsupp0
    have hle1 : volume (Ioc x y) ≤ volume (Function.support v ∩ Ioc x y) +
        volume (Ioc x y \ Function.support v) :=
      (measure_mono (fun r hr ↦ by by_cases h : r ∈ Function.support v <;>
        simp [hr, h])).trans (measure_union_le _ _)
    rw [hsupp0, hdiff_null, add_zero, Real.volume_Ioc] at hle1
    exact absurd hle1 (not_le.mpr (ENNReal.ofReal_pos.mpr (sub_pos.mpr hxy)))
  have hℓ_mono : MonotoneOn ℓ (Icc a b) := hℓ_strictMono.monotoneOn
  obtain ⟨K, hlip_w⟩ := hγ.lipschitzOnWith_withMetric g_R
  have hℓ_lip : LipschitzOnWith K ℓ (Icc a b) := by
    intro x hx y hy
    wlog hxy : x ≤ y generalizing x y
    · rw [edist_comm (ℓ x) (ℓ y), edist_comm x y]
      exact this hy hx (le_of_not_ge hxy)
    rw [edist_dist, edist_dist, Real.dist_eq, Real.dist_eq,
      show |x - y| = y - x by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hxy)],
      show |ℓ x - ℓ y| = ℓ y - ℓ x by
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hℓ_mono hx hy hxy))],
      hℓ_sub hx hy, intervalIntegral.integral_of_le hxy, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul K.coe_nonneg]
    refine ENNReal.ofReal_le_ofReal ?_
    have hint_xy : IntegrableOn v (Ioc x y) := (hint_sub hx hy).1
    have hae_le : ∀ᵐ r ∂(volume.restrict (Ioc x y)), v r ≤ K := by
      rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
      filter_upwards [ae_mono (Measure.restrict_mono (Ioo_subset_Icc_self.trans
          (Icc_subset_Icc hx.1 hy.2)) le_rfl) hγw.ae_mdifferentiableAt_Icc,
        ae_restrict_mem measurableSet_Ioo] with r hmd hr
      exact norm_curveVelocity_le_of_lipschitzOnWith g_R hlip_w
        ⟨hx.1.trans_lt hr.1, hr.2.trans_le hy.2⟩ hmd
    calc ∫ r in Ioc x y, v r
        ≤ ∫ r in Ioc x y, (K : ℝ) :=
          setIntegral_mono_ae_restrict hint_xy (integrableOn_const (by simp)) hae_le
      _ = K * (y - x) := by
          simp [max_eq_left (sub_nonneg.mpr hxy), mul_comm]
  have hℓa : ℓ a = 0 := intervalIntegral.integral_same
  have hL_pos : 0 < L :=
    hℓa ▸ hℓ_strictMono (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) hab
  have hℓ_cont : ContinuousOn ℓ (Icc a b) := hℓ_lip.continuousOn
  have hℓ_image : ℓ '' Icc a b = Icc 0 L := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨t, ht, rfl⟩
      exact ⟨hℓa ▸ hℓ_mono (left_mem_Icc.mpr hab.le) ht ht.1,
        hℓ_mono ht (right_mem_Icc.mpr hab.le) ht.2⟩
    · intro s hs
      have hs' : s ∈ Icc (ℓ a) (ℓ b) := by rwa [hℓa]
      exact intermediate_value_Icc hab.le hℓ_cont hs'
  let φ : ℝ → ℝ := fun s ↦ if hs : s ∈ Icc 0 L then
    Classical.choose (hℓ_image.symm.subset hs) else if s < 0 then a else b
  have hφ_mem : ∀ {s : ℝ}, s ∈ Icc 0 L → φ s ∈ Icc a b := fun {s} hs ↦ by
    dsimp only [φ]
    split_ifs
    exact (Classical.choose_spec (hℓ_image.symm.subset hs)).1
  have hℓφ : ∀ {s : ℝ}, s ∈ Icc 0 L → ℓ (φ s) = s := fun {s} hs ↦ by
    dsimp only [φ]
    split_ifs
    exact (Classical.choose_spec (hℓ_image.symm.subset hs)).2
  have hφℓ : ∀ {t : ℝ}, t ∈ Icc a b → φ (ℓ t) = t := fun {t} ht ↦ by
    have hlt_mem : ℓ t ∈ Icc 0 L := hℓ_image ▸ mem_image_of_mem ℓ ht
    exact hℓ_strictMono.injOn (hφ_mem hlt_mem) ht (hℓφ hlt_mem)
  have hφ_mono : StrictMonoOn φ (Icc 0 L) := by
    intro s₁ hs₁ s₂ hs₂ h12
    by_contra! hle
    have hle' := hℓ_mono (hφ_mem hs₂) (hφ_mem hs₁) hle
    rw [hℓφ hs₁, hℓφ hs₂] at hle'
    linarith
  have hφ0 : φ 0 = a := by rw [← hℓa]; exact hφℓ (left_mem_Icc.mpr hab.le)
  have hφL : φ L = b := hφℓ (right_mem_Icc.mpr hab.le)
  have hφ_cont : ContinuousOn φ (Icc 0 L) := by
    intro s hs
    refine Metric.continuousWithinAt_iff.mpr fun ε hε ↦ ?_
    set t := φ s
    have ht : t ∈ Icc a b := hφ_mem hs
    have hbelow : ∃ δ₁ > 0, ∀ s' ∈ Icc 0 L, s - δ₁ < s' → t - ε < φ s' := by
      rcases lt_or_ge a (t - ε) with hta | hta
      · have hmem_l : t - ε ∈ Icc a b := ⟨hta.le, (sub_lt_self t hε).le.trans ht.2⟩
        refine ⟨s - ℓ (t - ε), sub_pos.mpr ?_, fun s' hs' hs'gt ↦ ?_⟩
        · rw [← hℓφ hs]
          exact hℓ_strictMono hmem_l ht (sub_lt_self t hε)
        · by_contra! hle
          have := hℓ_mono (hφ_mem hs') hmem_l hle
          rw [hℓφ hs'] at this
          linarith
      · rcases eq_or_lt_of_le hs.1 with hs0 | hspos
        · refine ⟨1, one_pos, fun s' hs' _ ↦ ?_⟩
          have hφ_s : t = a := by dsimp only [t]; rw [← hs0, hφ0]
          have h1 : t - ε < a := by linarith
          exact h1.trans_le (hφ_mem hs').1
        · refine ⟨s, hspos, fun s' hs' hs'gt ↦ ?_⟩
          have hs'_pos : 0 < s' := by linarith
          have hφ_gt : a < φ s' := hφ0 ▸ hφ_mono (left_mem_Icc.mpr hL_pos.le) hs' hs'_pos
          linarith
    have habove : ∃ δ₂ > 0, ∀ s' ∈ Icc 0 L, s' < s + δ₂ → φ s' < t + ε := by
      rcases lt_or_ge (t + ε) b with htb | htb
      · have hmem_r : t + ε ∈ Icc a b := ⟨ht.1.trans (lt_add_of_pos_right t hε).le, htb.le⟩
        refine ⟨ℓ (t + ε) - s, sub_pos.mpr ?_, fun s' hs' hs'lt ↦ ?_⟩
        · rw [← hℓφ hs]
          exact hℓ_strictMono ht hmem_r (lt_add_of_pos_right t hε)
        · by_contra! hle
          have := hℓ_mono hmem_r (hφ_mem hs') hle
          rw [hℓφ hs'] at this
          linarith
      · rcases eq_or_lt_of_le hs.2 with hsL | hslt
        · refine ⟨1, one_pos, fun s' hs' _ ↦ ?_⟩
          have hφ_s : t = b := by dsimp only [t]; rw [hsL, hφL]
          have h1 : b < t + ε := by linarith
          exact (hφ_mem hs').2.trans_lt h1
        · refine ⟨L - s, sub_pos.mpr hslt, fun s' hs' hs'lt ↦ ?_⟩
          have hs'_lt : s' < L := by linarith
          have hφ_lt : φ s' < b := hφL ▸ hφ_mono hs' (right_mem_Icc.mpr hL_pos.le) hs'_lt
          linarith
    obtain ⟨δ₁, hδ₁, h1⟩ := hbelow
    obtain ⟨δ₂, hδ₂, h2⟩ := habove
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun s' hs' hdist ↦ ?_⟩
    rw [Real.dist_eq, abs_lt] at hdist
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [h1 s' hs' (by linarith [min_le_left δ₁ δ₂])],
      by linarith [h2 s' hs' (by linarith [min_le_right δ₁ δ₂])]⟩
  set γ₀ : ℝ → X := γ ∘ φ
  have hγ₀_lip : LipschitzOnWith 1 (WithMetric.toWithMetric g_R ∘ γ₀) (Icc 0 L) := by
    intro s₁ hs₁ s₂ hs₂
    wlog h12 : s₁ ≤ s₂ generalizing s₁ s₂
    · rw [edist_comm ((WithMetric.toWithMetric g_R ∘ γ₀) s₁), edist_comm s₁ s₂]
      exact this hs₂ hs₁ (le_of_not_ge h12)
    rw [edist_dist, edist_dist, Real.dist_eq,
      show |s₁ - s₂| = s₂ - s₁ by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h12)],
      ENNReal.coe_one, one_mul]
    refine ENNReal.ofReal_le_ofReal ?_
    calc dist (γ_w (φ s₁)) (γ_w (φ s₂))
        ≤ ∫ r in φ s₁..φ s₂, v r :=
          dist_withMetric_le_integral_norm_curveVelocity g_R hγ (hφ_mem hs₁) (hφ_mem hs₂)
            (hφ_mono.monotoneOn hs₁ hs₂ h12)
      _ = ℓ (φ s₂) - ℓ (φ s₁) := (hℓ_sub (hφ_mem hs₁) (hφ_mem hs₂)).symm
      _ = s₂ - s₁ := by rw [hℓφ hs₁, hℓφ hs₂]
  have hγ₀_loclip : IsLocalLipschitzCurveOn I γ₀ (Icc 0 L) :=
    IsLocalLipschitzCurveOn.of_lipschitzOnWith_withMetric g_R hγ₀_lip
  have hγ₀_w_loclip :
      IsLocalLipschitzCurveOn I (WithMetric.toWithMetric g_R ∘ γ₀) (Icc 0 L) :=
    isLocalLipschitzCurveOn_toWithMetric g_R hγ₀_loclip
  have hae_deriv_ℓ : ∀ᵐ t ∂(volume.restrict (Icc a b)), HasDerivAt ℓ (v t) t := by
    have hftc := hint_ab.ae_hasDerivAt_integral
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hftc] with t ht htmem
    have h1 : t ∈ uIcc a b := (uIcc_of_le hab.le).symm ▸ htmem
    have h2 : a ∈ uIcc a b := (uIcc_of_le hab.le).symm ▸ left_mem_Icc.mpr hab.le
    exact ht h1 a h2
  let Z₀ : Set ℝ := {t ∈ Icc a b | ¬ (MDifferentiableAt 𝓘(ℝ, ℝ) I γ t ∧
      curveVelocity I γ t ≠ 0 ∧ HasDerivAt ℓ (v t) t ∧ 0 < v t ∧ P t)}
  have hZ₀_null : volume Z₀ = 0 := by
    have hae_good : ∀ᵐ t ∂(volume.restrict (Icc a b)),
        MDifferentiableAt 𝓘(ℝ, ℝ) I γ t ∧ curveVelocity I γ t ≠ 0 ∧
        HasDerivAt ℓ (v t) t ∧ 0 < v t ∧ P t := by
      filter_upwards [hne, hae_deriv_ℓ, hv_pos, hP] with t ⟨h1, h2⟩ h3 h4 h5
      exact ⟨h1, h2, h3, h4, h5⟩
    rw [ae_restrict_iff' measurableSet_Icc] at hae_good
    exact measure_mono_null (fun t ht ↦ by simp only [not_imp]; exact ⟨ht.1, ht.2⟩)
      (ae_iff.mp hae_good)
  have hℓ_null : ∀ Z : Set ℝ, Z ⊆ Icc a b → volume Z = 0 → volume (ℓ '' Z) = 0 :=
    fun Z hZsub hZ0 ↦ (hℓ_lip.mono hZsub).addHaar_image_eq_zero volume volume le_rfl hZ0
  have hℓ_Z₀_null : volume (ℓ '' Z₀) = 0 := hℓ_null Z₀ (fun _ ht ↦ ht.1) hZ₀_null
  have hae_s : ∀ᵐ s ∂(volume.restrict (Icc 0 L)),
      MDifferentiableAt 𝓘(ℝ, ℝ) I γ₀ s ∧
      MDifferentiableAt 𝓘(ℝ, ℝ) I γ (φ s) ∧ P (φ s) ∧
      (∃ c : ℝ, 0 < c ∧ curveVelocity I γ₀ s = c • curveVelocity I γ (φ s)) ∧
      MDifferentiableAt 𝓘(ℝ, ℝ) I (WithMetric.toWithMetric g_R ∘ γ₀) s ∧
      ‖curveVelocity I (WithMetric.toWithMetric g_R ∘ γ₀) s‖ = 1 := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
    have hae_notZ : ∀ᵐ s ∂(volume.restrict (Ioo 0 L)), s ∉ ℓ '' Z₀ :=
      ae_mono Measure.restrict_le_self (compl_mem_ae_iff.mpr hℓ_Z₀_null)
    filter_upwards [ae_mono (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)
        hγ₀_loclip.ae_mdifferentiableAt_Icc,
      ae_mono (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)
        hγ₀_w_loclip.ae_mdifferentiableAt_Icc,
      ae_restrict_mem measurableSet_Ioo, hae_notZ]
      with s hmd_γ₀ hmd_γ₀w hs_oo hs_notZ
    have hs_cc : s ∈ Icc 0 L := Ioo_subset_Icc_self hs_oo
    have hnotZ : φ s ∉ Z₀ := fun hmem ↦ hs_notZ ⟨φ s, hmem, hℓφ hs_cc⟩
    have hgood : MDifferentiableAt 𝓘(ℝ, ℝ) I γ (φ s) ∧
        curveVelocity I γ (φ s) ≠ 0 ∧
        HasDerivAt ℓ (v (φ s)) (φ s) ∧ 0 < v (φ s) ∧ P (φ s) := by
      by_contra hbad
      exact hnotZ ⟨hφ_mem hs_cc, hbad⟩
    obtain ⟨hmd_γ, _, hℓ_deriv, hv_s_pos, hP_s⟩ := hgood
    have hφ_contAt : ContinuousAt φ s := hφ_cont.continuousAt (Icc_mem_nhds hs_oo.1 hs_oo.2)
    have hinv : ∀ᶠ y in 𝓝 s, ℓ (φ y) = y :=
      Filter.eventually_of_mem (Icc_mem_nhds hs_oo.1 hs_oo.2) fun _ hy ↦ hℓφ hy
    have hφ_deriv : HasDerivAt φ (v (φ s))⁻¹ s :=
      hℓ_deriv.of_local_left_inverse hφ_contAt hv_s_pos.ne' hinv
    have hvel_eq : curveVelocity I γ₀ s = (v (φ s))⁻¹ • curveVelocity I γ (φ s) :=
      curveVelocity_comp hφ_deriv hmd_γ
    have hmd_γw : MDifferentiableAt 𝓘(ℝ, ℝ) I γ_w (φ s) :=
      (WithMetric.hasMFDerivAt_toWithMetric (γ (φ s))).mdifferentiableAt.comp (φ s) hmd_γ
    have hvel_w : curveVelocity I (WithMetric.toWithMetric g_R ∘ γ₀) s =
        (v (φ s))⁻¹ • curveVelocity I γ_w (φ s) :=
      curveVelocity_comp (γ := γ_w) hφ_deriv hmd_γw
    refine ⟨hmd_γ₀, hmd_γ, hP_s,
      ⟨(v (φ s))⁻¹, inv_pos.mpr hv_s_pos, hvel_eq⟩, hmd_γ₀w, ?_⟩
    rw [hvel_w, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hv_s_pos).le,
      inv_mul_cancel₀ hv_s_pos.ne']
  exact ⟨γ₀, L, φ, ℓ, hL_pos, hφ_mono, hφ_cont, hφ0, hφL,
    fun _ _ ↦ rfl, hℓ_strictMono,
    fun t ht ↦ ⟨hℓ_image ▸ mem_image_of_mem ℓ ht, hφℓ ht⟩,
    fun s hs ↦ ⟨hφ_mem hs, hℓφ hs⟩, hℓ_null, hγ₀_lip, hae_s⟩

/-- Every locally Lipschitz future-pointing causal curve on `[a, b]` admits a monotone
reparametrization onto `[0, L]` (`0 < L`) that is `1`-Lipschitz into `WithMetric g_R`, locally
Lipschitz future-pointing causal, and of unit `g_R`-speed (`pathELength = ENNReal.ofReal (t - s)`
on every `[s, t] ⊆ [0, L]`). -/
theorem exists_unitSpeed_reparam_isLipFutureCausalCurveOn [T2Space X] [PreconnectedSpace X]
    [I.Boundaryless] {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    (τ_or : TimeOrientation g)
    (g_R : ContMDiffRiemannianMetric I ∞ E (fun x : X ↦ TangentSpace I x))
    {γ : ℝ → X} {a b : ℝ} (hγ : IsLipFutureCausalCurveOn τ_or γ a b) :
    ∃ γ₀ L φ,
      0 < L ∧ MonotoneOn φ (Icc 0 L) ∧ φ 0 = a ∧ φ L = b ∧
      EqOn γ₀ (γ ∘ φ) (Icc 0 L) ∧ γ₀ 0 = γ a ∧ γ₀ L = γ b ∧
      IsLipFutureCausalCurveOn τ_or γ₀ 0 L ∧
      (let _ : MetricSpace (WithMetric g_R) := MetricSpace.ofRiemannianMetric I (WithMetric g_R);
        LipschitzOnWith 1 (WithMetric.toWithMetric g_R ∘ γ₀) (Icc 0 L)) ∧
      (∀ s t, 0 ≤ s → s ≤ t → t ≤ L →
        Manifold.pathELength I (WithMetric.toWithMetric g_R ∘ γ₀) s t =
          ENNReal.ofReal (t - s)) := by
  have hne : ∀ᵐ t ∂(volume.restrict (Icc a b)),
      MDifferentiableAt 𝓘(ℝ, ℝ) I γ t ∧ curveVelocity I γ t ≠ 0 :=
    ((isLipFutureCausalCurveOn_iff _ _ _ _).mp hγ).2.2.mono
      fun _ ⟨hmd, hfc⟩ ↦ ⟨hmd, hfc.ne_zero⟩
  obtain ⟨γ₀, L, φ, _, hL_pos, hφ_mono, _, hφ0, hφL, heq,
      _, _, _, _, hγ₀_lip, hae_s⟩ :=
    exists_unitSpeed_reparam_of_isLocalLipschitzCurveOn g_R hγ.lt hγ.isLocalLipschitzCurveOn
      (fun t ↦ IsFutureCausalVector τ_or (γ t) (curveVelocity I γ t))
      (((isLipFutureCausalCurveOn_iff _ _ _ _).mp hγ).2.2.mono fun _ h ↦ h.2) hne
  let _ : MetricSpace (WithMetric g_R) := MetricSpace.ofRiemannianMetric I (WithMetric g_R)
  have hγ₀_loclip : IsLocalLipschitzCurveOn I γ₀ (Icc 0 L) :=
    IsLocalLipschitzCurveOn.of_lipschitzOnWith_withMetric g_R hγ₀_lip
  have hγ₀_fc : IsLipFutureCausalCurveOn τ_or γ₀ 0 L := by
    rw [isLipFutureCausalCurveOn_iff]
    refine ⟨hL_pos, hγ₀_loclip, ?_⟩
    rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
    filter_upwards [ae_mono (Measure.restrict_mono Ioo_subset_Icc_self le_rfl) hae_s,
      ae_restrict_mem measurableSet_Ioo] with s ⟨hmd_γ₀, _, hfc, ⟨c, hc, hvel⟩, _⟩ hs_oo
    refine ⟨hmd_γ₀, ?_⟩
    have hhs : γ₀ s = γ (φ s) := heq (Ioo_subset_Icc_self hs_oo)
    have hvel' : curveVelocity I γ₀ s = c • curveVelocity I γ (φ s) := hvel
    have hsub : ∀ {x y : X} (_ : x = y) {u : TangentSpace I x} {w : TangentSpace I y},
        HEq u w → IsFutureCausalVector τ_or x u → IsFutureCausalVector τ_or y w := by
      rintro _ _ rfl _ _ rfl h; exact h
    exact hsub hhs.symm (heq_of_eq hvel'.symm) (hfc.smul hc)
  have hunit : ∀ᵐ s ∂(volume.restrict (Icc 0 L)),
      MDifferentiableAt 𝓘(ℝ, ℝ) I (WithMetric.toWithMetric g_R ∘ γ₀) s ∧
        ‖curveVelocity I (WithMetric.toWithMetric g_R ∘ γ₀) s‖ = 1 :=
    hae_s.mono fun _ ⟨_, _, _, _, hmd_w, hnorm⟩ ↦ ⟨hmd_w, hnorm⟩
  refine ⟨γ₀, L, φ, hL_pos, hφ_mono.monotoneOn, hφ0, hφL, heq,
    by rw [heq (left_mem_Icc.mpr hL_pos.le), Function.comp_apply, hφ0],
    by rw [heq (right_mem_Icc.mpr hL_pos.le), Function.comp_apply, hφL],
    hγ₀_fc, hγ₀_lip,
    fun s t hs _ ht ↦ pathELength_eq_ofReal_sub_of_unitSpeed_ae g_R hs ht hunit⟩

/-- Every locally Lipschitz piecewise causal curve on `[a, b]` admits a monotone reparametrization
onto `[0, L]` (`0 < L`) that is `1`-Lipschitz into `WithMetric g_R`, locally Lipschitz piecewise
causal, and of unit `g_R`-speed (`pathELength = ENNReal.ofReal (t - s)` on `[s, t] ⊆ [0, L]`). -/
theorem exists_unitSpeed_reparam_isLipPiecewiseCausalCurveOn [T2Space X] [PreconnectedSpace X]
    [I.Boundaryless] {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    (τ_or : TimeOrientation g)
    (g_R : ContMDiffRiemannianMetric I ∞ E (fun x : X ↦ TangentSpace I x))
    {β : ℝ → X} {a b : ℝ} (hβ : IsLipPiecewiseCausalCurveOn τ_or β a b) :
    ∃ β₀ L φ,
      0 < L ∧ MonotoneOn φ (Icc 0 L) ∧ φ 0 = a ∧ φ L = b ∧
      EqOn β₀ (β ∘ φ) (Icc 0 L) ∧ β₀ 0 = β a ∧ β₀ L = β b ∧
      IsLipPiecewiseCausalCurveOn τ_or β₀ 0 L ∧
      (let _ : MetricSpace (WithMetric g_R) := MetricSpace.ofRiemannianMetric I (WithMetric g_R);
        LipschitzOnWith 1 (WithMetric.toWithMetric g_R ∘ β₀) (Icc 0 L)) ∧
      (∀ s t, 0 ≤ s → s ≤ t → t ≤ L →
        Manifold.pathELength I (WithMetric.toWithMetric g_R ∘ β₀) s t =
          ENNReal.ofReal (t - s)) := by
  have hne : ∀ᵐ t ∂(volume.restrict (Icc a b)),
      MDifferentiableAt 𝓘(ℝ, ℝ) I β t ∧ curveVelocity I β t ≠ 0 := by
    obtain ⟨k, p, hpa, hpb, hp, hpc⟩ := (isLipPiecewiseCausalCurveOn_iff _ _ _ _).mp hβ
    have hcov : Icc a b = ⋃ i : Fin (k + 1), Icc (p i.castSucc) (p i.succ) := by
      ext t; constructor
      · intro ht
        have hmem_fn : ∀ m : ℕ, (hm : m < k + 1) →
            t ∈ Icc (p 0) (p ⟨m + 1, Nat.succ_lt_succ hm⟩) →
            ∃ i : Fin (k + 1), i.val ≤ m ∧ t ∈ Icc (p i.castSucc) (p i.succ) := by
          intro m
          induction m with
          | zero => intro hm ht0; exact ⟨⟨0, hm⟩, le_rfl, ht0⟩
          | succ m ih =>
            intro hm htm
            rcases le_or_gt t (p ⟨m + 1, by omega⟩) with hle | hgt
            · obtain ⟨i, hi, hti⟩ := ih (Nat.lt_of_succ_lt hm) ⟨htm.1, hle⟩
              exact ⟨i, hi.trans (Nat.le_succ m), hti⟩
            · exact ⟨⟨m + 1, hm⟩, le_rfl, hgt.le, htm.2⟩
        have ht' : t ∈ Icc (p 0) (p (Fin.last (k + 1))) := by
          rw [hpa, hpb]; exact ht
        obtain ⟨i, _, hti⟩ := hmem_fn k (Nat.lt_succ_self k) ht'
        exact mem_iUnion.mpr ⟨i, hti⟩
      · intro ht
        obtain ⟨i, hti⟩ := mem_iUnion.mp ht
        have hp_mono : Monotone p := (Fin.strictMono_iff_lt_succ.mpr hp).monotone
        exact ⟨hpa ▸ (hp_mono (Fin.zero_le _)).trans hti.1,
          hpb ▸ hti.2.trans (hp_mono (Fin.le_last _))⟩
    rw [hcov, ae_restrict_iUnion_iff]
    intro i
    rcases hpc i with hf | hpast
    · filter_upwards [(isLipFutureCausalCurveOn_iff _ _ _ _).mp hf |>.2.2] with
        t ⟨hmd, hfc⟩
      exact ⟨hmd, hfc.ne_zero⟩
    · filter_upwards [(isLipPastCausalCurveOn_iff _ _ _ _).mp hpast |>.2.2] with
        t ⟨hmd, hfc⟩
      exact ⟨hmd, fun hz ↦ hfc.ne_zero (by rw [hz, neg_zero])⟩
  obtain ⟨β₀, L, φ, ℓ, hL_pos, hφ_mono, _, hφ0, hφL, heq,
      hℓ_mono, hℓ_inv, hφ_inv, hℓ_null,
      hβ₀_lip, hae_s⟩ :=
    exists_unitSpeed_reparam_of_isLocalLipschitzCurveOn g_R hβ.lt hβ.isLocalLipschitzCurveOn
      (fun _ ↦ True) (Eventually.of_forall fun _ ↦ trivial) hne
  let _ : MetricSpace (WithMetric g_R) := MetricSpace.ofRiemannianMetric I (WithMetric g_R)
  have hβ₀_loclip : IsLocalLipschitzCurveOn I β₀ (Icc 0 L) :=
    IsLocalLipschitzCurveOn.of_lipschitzOnWith_withMetric g_R hβ₀_lip
  obtain ⟨k, p, hpa, hpb, hp, hpc⟩ := (isLipPiecewiseCausalCurveOn_iff _ _ _ _).mp hβ
  have hp_mono : Monotone p := (Fin.strictMono_iff_lt_succ.mpr hp).monotone
  have hp_mem : ∀ i : Fin (k + 2), p i ∈ Icc a b := fun i ↦
    ⟨hpa ▸ hp_mono (Fin.zero_le i), hpb ▸ hp_mono (Fin.le_last i)⟩
  let q : Fin (k + 2) → ℝ := fun i ↦ ℓ (p i)
  have hq0 : q 0 = 0 := by
    dsimp only [q]
    rw [hpa, ← hφ0]
    exact (hφ_inv 0 (left_mem_Icc.mpr hL_pos.le)).2
  have hqL : q (Fin.last (k + 1)) = L := by
    dsimp only [q]
    rw [hpb, ← hφL]
    exact (hφ_inv L (right_mem_Icc.mpr hL_pos.le)).2
  have hq_lt : ∀ i : Fin (k + 1), q i.castSucc < q i.succ := fun i ↦
    hℓ_mono (hp_mem i.castSucc) (hp_mem i.succ) (hp i)
  have hq_mem : ∀ i : Fin (k + 2), q i ∈ Icc 0 L := fun i ↦ (hℓ_inv (p i) (hp_mem i)).1
  have hβ₀_pc : IsLipPiecewiseCausalCurveOn τ_or β₀ 0 L := by
    rw [isLipPiecewiseCausalCurveOn_iff]
    refine ⟨k, q, hq0, hqL, hq_lt, fun i ↦ ?_⟩
    have hsub_q : Icc (q i.castSucc) (q i.succ) ⊆ Icc 0 L :=
      Icc_subset_Icc (hq_mem i.castSucc).1 (hq_mem i.succ).2
    have hsub_p : Icc (p i.castSucc) (p i.succ) ⊆ Icc a b :=
      Icc_subset_Icc (hp_mem i.castSucc).1 (hp_mem i.succ).2
    have hloc_i : IsLocalLipschitzCurveOn I β₀ (Icc (q i.castSucc) (q i.succ)) :=
      hβ₀_loclip.mono hsub_q
    have hφ_maps : ∀ s ∈ Icc (q i.castSucc) (q i.succ),
        φ s ∈ Icc (p i.castSucc) (p i.succ) := by
      intro s hs
      have h1 : φ (q i.castSucc) ≤ φ s :=
        hφ_mono.monotoneOn (hq_mem i.castSucc) (hsub_q hs) hs.1
      have h2 : φ s ≤ φ (q i.succ) := hφ_mono.monotoneOn (hsub_q hs) (hq_mem i.succ) hs.2
      rw [(hℓ_inv (p i.castSucc) (hp_mem i.castSucc)).2] at h1
      rw [(hℓ_inv (p i.succ) (hp_mem i.succ)).2] at h2
      exact ⟨h1, h2⟩
    have hae_transfer : ∀ {P_v : ∀ x : X, TangentSpace I x → Prop},
        (∀ x v (c : ℝ), 0 < c → P_v x v → P_v x (c • v)) →
        (∀ᵐ t ∂(volume.restrict (Icc (p i.castSucc) (p i.succ))),
          MDifferentiableAt 𝓘(ℝ, ℝ) I β t ∧ P_v (β t) (curveVelocity I β t)) →
        ∀ᵐ s ∂(volume.restrict (Icc (q i.castSucc) (q i.succ))),
          MDifferentiableAt 𝓘(ℝ, ℝ) I β₀ s ∧
            P_v (β₀ s) (curveVelocity I β₀ s) := by
      intro P_v hsmul hae_p
      let Z : Set ℝ := {t ∈ Icc (p i.castSucc) (p i.succ) |
        ¬ (MDifferentiableAt 𝓘(ℝ, ℝ) I β t ∧ P_v (β t) (curveVelocity I β t))}
      have hZ_null : volume Z = 0 := by
        rw [ae_restrict_iff' measurableSet_Icc] at hae_p
        exact measure_mono_null
          (fun t ht ↦ by simp only [not_imp]; exact ⟨ht.1, ht.2⟩)
          (ae_iff.mp hae_p)
      have hℓZ_null : volume (ℓ '' Z) = 0 :=
        hℓ_null Z (fun _ ht ↦ hsub_p ht.1) hZ_null
      have hae_notZ : ∀ᵐ s ∂(volume.restrict (Icc (q i.castSucc) (q i.succ))),
          s ∉ ℓ '' Z :=
        ae_mono Measure.restrict_le_self (compl_mem_ae_iff.mpr hℓZ_null)
      filter_upwards [ae_mono (Measure.restrict_mono hsub_q le_rfl) hae_s,
        ae_restrict_mem measurableSet_Icc, hae_notZ]
        with s ⟨hmd_β₀, _, _, ⟨c, hc, hvel⟩, _⟩ hs_mem hs_notZ
      have hnotZ : φ s ∉ Z := fun hmem ↦
        hs_notZ ⟨φ s, hmem, (hφ_inv s (hsub_q hs_mem)).2⟩
      have hgood : MDifferentiableAt 𝓘(ℝ, ℝ) I β (φ s) ∧
          P_v (β (φ s)) (curveVelocity I β (φ s)) := by
        by_contra hbad
        exact hnotZ ⟨hφ_maps s hs_mem, hbad⟩
      refine ⟨hmd_β₀, ?_⟩
      have hheq : β₀ s = β (φ s) := heq (hsub_q hs_mem)
      have hvel' : curveVelocity I β₀ s = c • curveVelocity I β (φ s) := hvel
      have hsub : ∀ {x y : X} (_ : x = y) {u : TangentSpace I x} {w : TangentSpace I y},
          HEq u w → P_v x u → P_v y w := by
        rintro _ _ rfl _ _ rfl h; exact h
      exact hsub hheq.symm (heq_of_eq hvel'.symm) (hsmul _ _ c hc hgood.2)
    rcases hpc i with hf | hpast
    · rw [isLipFutureCausalCurveOn_iff]
      exact Or.inl ⟨hq_lt i, hloc_i, hae_transfer (P_v := IsFutureCausalVector τ_or)
        (fun _ _ _ hc h ↦ h.smul hc) ((isLipFutureCausalCurveOn_iff _ _ _ _).mp hf).2.2⟩
    · rw [isLipPastCausalCurveOn_iff]
      exact Or.inr ⟨hq_lt i, hloc_i, hae_transfer
        (P_v := fun x v ↦ IsFutureCausalVector τ_or x (-v))
        (fun _ _ _ hc h ↦ by simpa only [smul_neg] using h.smul hc)
        ((isLipPastCausalCurveOn_iff _ _ _ _).mp hpast).2.2⟩
  have hunit : ∀ᵐ s ∂(volume.restrict (Icc 0 L)),
      MDifferentiableAt 𝓘(ℝ, ℝ) I (WithMetric.toWithMetric g_R ∘ β₀) s ∧
        ‖curveVelocity I (WithMetric.toWithMetric g_R ∘ β₀) s‖ = 1 :=
    hae_s.mono fun _ ⟨_, _, _, _, hmd_w, hnorm⟩ ↦ ⟨hmd_w, hnorm⟩
  refine ⟨β₀, L, φ, hL_pos, hφ_mono.monotoneOn, hφ0, hφL, heq,
    by rw [heq (left_mem_Icc.mpr hL_pos.le), Function.comp_apply, hφ0],
    by rw [heq (right_mem_Icc.mpr hL_pos.le), Function.comp_apply, hφL],
    hβ₀_pc, hβ₀_lip,
    fun s t hs _ ht ↦ pathELength_eq_ofReal_sub_of_unitSpeed_ae g_R hs ht hunit⟩

end UnitSpeedReparam

end TauCeti.Manifold

end

end
