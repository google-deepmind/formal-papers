/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Lorentzian.LipschitzCausal

import PaperLib.Geometry.Lorentzian.WickMetric
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Geometry.Manifold.Riemannian.MetricBridge
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Lipschitz Causality on Complete Lorentzian Product Spacetimes

Chruściel locally Lipschitz causality, Lipschitz global hyperbolicity, and Lipschitz Cauchy
surfaces on Lorentzian product spacetimes `(M × ℝ, g_M ⊕ (-dt²), ∂_t)`, together with
non-vacuity witnesses in `2`-dimensional Minkowski space and on `Circle`.

## Main declarations

* `TauCeti.Manifold.time_lt_and_riemannianEDist_le_of_isLipFutureCausalCurveOn`: time increases
  strictly and spatial Riemannian extended distance is bounded by elapsed coordinate time along any
  locally Lipschitz future-pointing causal curve in `(M × ℝ, g_M ⊕ (-dt²), ∂_t)`.
* `TauCeti.Manifold.isLipCausalSpacetime_lorentzProdTimeOrientation`: every Lorentzian product
  spacetime is Lipschitz causal.
* `TauCeti.Manifold.lipCausalLe_lorentzProd_iff`: when `(M, g_M)` is complete,
  `LipCausalLe (lorentzProdTimeOrientation g_M) (x, t₁) (y, t₂)` holds iff `dist(x, y) ≤ t₂ - t₁`.
* `TauCeti.Manifold.isLipGloballyHyperbolic_lorentzProd`: Lipschitz global hyperbolicity of
  complete Lorentzian product spacetimes.
* `TauCeti.Manifold.isLipCauchySurface_lorentzProd_slice`: every horizontal slice `M × {t₀}` in
  a complete Lorentzian product spacetime is a Lipschitz Cauchy surface.
* `TauCeti.Manifold.exists_lorentzian_lipGloballyHyperbolic_witness`,
  `TauCeti.Manifold.exists_lorentzian_not_lipCausal_witness`: positive and negative witnesses.

## References

* Annegret Burtscher, Leonardo García-Heveling, *Global Hyperbolicity through the Eyes of the
  Null Distance*, arXiv:2209.15610 (2022) (source licensed under CC BY 4.0).
-/

public section

open Bundle Filter MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Manifold NNReal Topology

noncomputable section

namespace TauCeti.Manifold

section ProductBridge

private theorem deriv_dist_le_norm_curveVelocity
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {N : Type*} [MetricSpace N] [ChartedSpace H N] [IsManifold I 1 N]
    [RiemannianBundle (fun x : N ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : N ↦ TangentSpace I x)] [IsRiemannianManifold I N]
    (α : ℝ → N) (a t : ℝ) (hα : MDifferentiableAt 𝓘(ℝ, ℝ) I α t)
    (hf : DifferentiableAt ℝ (fun s ↦ dist (α a) (α s)) t) :
    deriv (fun s ↦ dist (α a) (α s)) t ≤ ‖curveVelocity I α t‖ := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set φ : ℝ → E := extChartAt I (α t) ∘ α
  set ψ : E → N := ⇑(extChartAt I (α t)).symm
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
      ∀ {p q : N} (_ : p = q) {u : TangentSpace I p} {w : TangentSpace I q},
        HEq u w → ‖u‖ = ‖w‖) ((extChartAt I (α t)).left_inv (mem_extChartAt_source (α t)))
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
        rw [(congrArg (mfderiv 𝓘(ℝ, E) I ψ z) (by abel : (φ t + h • v - φ t : E) = h • v)).trans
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
  have hed := (edist_triangle (α t) (ψ (φ t + h • v)) (α (t + h))).trans (add_le_add hed1 hed2)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), edist_dist,
    ENNReal.ofReal_le_ofReal_iff (by positivity), smul_eq_mul, inv_mul_eq_div,
    div_le_iff₀ hpos] at *
  linarith [dist_triangle (α a) (α t) (α (t + h))]

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

private theorem isLocalLipschitzCurveOn_prod_fst {γ : ℝ → M × ℝ} {s : Set ℝ}
    (hγ : IsLocalLipschitzCurveOn (I.prod 𝓘(ℝ, ℝ)) γ s) :
    IsLocalLipschitzCurveOn I (Prod.fst ∘ γ) s := by
  rw [isLocalLipschitzCurveOn_iff] at hγ ⊢
  refine ⟨continuous_fst.comp_continuousOn hγ.1, fun t₀ ht₀ ↦ ?_⟩
  obtain ⟨u, C, hu, hm, hl⟩ := hγ.2 t₀ ht₀
  exact ⟨u, C, hu, fun t ht ↦ by
    have h := hm ht; rw [extChartAt_prod, PartialEquiv.prod_source] at h; exact h.1,
    fun x hx y hy ↦ le_trans (by change edist (extChartAt I (γ t₀).1 (γ x).1) _ ≤ _
                                 rw [extChartAt_prod, Prod.edist_eq]; exact le_max_left _ _)
      (hl hx hy)⟩

private theorem tangentSpaceProdEquiv_curveVelocity {γ : ℝ → M × ℝ} {t : ℝ}
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)) γ t) :
    tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) (γ t) (curveVelocity (I.prod 𝓘(ℝ, ℝ)) γ t) =
      (curveVelocity I (Prod.fst ∘ γ) t,
        (NormedSpace.fromTangentSpace (γ t).2).symm (deriv (Prod.snd ∘ γ) t)) :=
  Prod.ext (by
    rw [← curveVelocityWithin_univ, ← curveVelocityWithin_univ, tangentSpaceProdEquiv_apply,
      curveVelocityWithin_map (hasMFDerivAt_fst (γ t)).mdifferentiableAt uniqueDiffWithinAt_univ
        hγ.mdifferentiableWithinAt, mfderiv_fst]; rfl) (by
    rw [← curveVelocity_eq_deriv (γ := Prod.snd ∘ γ)]
    simp only [← curveVelocityWithin_univ, tangentSpaceProdEquiv_apply]
    rw [curveVelocityWithin_map (hasMFDerivAt_snd (γ t)).mdifferentiableAt uniqueDiffWithinAt_univ
      hγ.mdifferentiableWithinAt, mfderiv_snd]; rfl)

private theorem absCont_prod_snd {γ : ℝ → M × ℝ} {a b : ℝ} (hab : a ≤ b)
    (hγ : IsLocalLipschitzCurveOn (I.prod 𝓘(ℝ, ℝ)) γ (Icc a b)) :
    AbsolutelyContinuousOnInterval (Prod.snd ∘ γ) a b := by
  obtain ⟨_, h⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact isCompact_Icc
    (f := Prod.snd ∘ γ) fun t₀ ht₀ ↦
      let ⟨u, C, hu, _, hl⟩ := (isLocalLipschitzCurveOn_iff _ _ _).mp hγ |>.2 t₀ ht₀
      ⟨C, u, hu, fun x hx y hy ↦ le_trans (by
        rw [Function.comp_apply, Function.comp_apply, extChartAt_prod, Prod.edist_eq]
        exact le_max_right _ _) (hl hx hy)⟩
  rw [← uIcc_of_le hab] at h; exact h.absolutelyContinuousOnInterval

variable [IsManifold I ∞ M]

private theorem time_lt_of_isLipFutureCausalCurveOn
    (g_M : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {γ : ℝ → M × ℝ} {a b : ℝ}
    (hγ : IsLipFutureCausalCurveOn (lorentzProdTimeOrientation g_M) γ a b) : (γ a).2 < (γ b).2 := by
  let β : ℝ → ℝ := Prod.snd ∘ γ
  have hβ_ac := absCont_prod_snd hγ.lt.le hγ.isLocalLipschitzCurveOn
  have hae := ((isLipFutureCausalCurveOn_iff _ _ _ _).mp hγ).2.2
  have hβ_pos : ∀ᵐ t ∂(MeasureTheory.volume.restrict (Ioc a b)), 0 < deriv β t := by
    filter_upwards [ae_mono (Measure.restrict_mono Ioc_subset_Icc_self le_rfl) hae]
      with t ⟨hmd, hfc⟩
    have h := (isFutureCausalVector_lorentzProd_iff g_M (γ t) _).mp hfc
    rw [tangentSpaceProdEquiv_curveVelocity hmd, ContinuousLinearEquiv.apply_symm_apply] at h
    exact h.2
  have hpos_int : 0 < ∫ t in Ioc a b, deriv β t := by
    rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae (hβ_pos.mono fun _ h ↦ h.le)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hγ.lt.le).mp hβ_ac.intervalIntegrable_deriv)]
    have hle : MeasureTheory.volume (Ioc a b) ≤
        MeasureTheory.volume (Function.support (deriv β) ∩ Ioc a b) :=
      measure_mono_ae (((ae_restrict_iff' measurableSet_Ioc).mp hβ_pos).mono fun _ ht hmem ↦
        ⟨(ht hmem).ne', hmem⟩)
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hγ.lt)).trans_le (by rwa [Real.volume_Ioc] at hle)
  rw [← intervalIntegral.integral_of_le hγ.lt.le, hβ_ac.integral_deriv_eq_sub] at hpos_int
  dsimp only [β, Function.comp_apply] at hpos_int; linarith

/-- Along any locally Lipschitz future-pointing causal curve `γ : ℝ → M × ℝ` on `[a, b]` for
`lorentzProdTimeOrientation g_M`, the time coordinate strictly increases and the Riemannian
extended distance between the spatial endpoints is bounded by `γ(b).2 - γ(a).2`. -/
theorem time_lt_and_riemannianEDist_le_of_isLipFutureCausalCurveOn
    [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [PreconnectedSpace M]
    (g_M : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {γ : ℝ → M × ℝ} {a b : ℝ}
    (hγ : IsLipFutureCausalCurveOn (lorentzProdTimeOrientation g_M) γ a b) :
    (γ a).2 < (γ b).2 ∧
      Manifold.riemannianEDist I (WithMetric.toWithMetric g_M (γ a).1)
        (WithMetric.toWithMetric g_M (γ b).1) ≤ ENNReal.ofReal ((γ b).2 - (γ a).2) := by
  refine ⟨time_lt_of_isLipFutureCausalCurveOn g_M hγ, ?_⟩
  let _ : MetricSpace (WithMetric g_M) := MetricSpace.ofRiemannianMetric I (WithMetric g_M)
  let β : ℝ → ℝ := Prod.snd ∘ γ
  have hβ_ac := absCont_prod_snd hγ.lt.le hγ.isLocalLipschitzCurveOn
  have hae := ((isLipFutureCausalCurveOn_iff _ _ _ _).mp hγ).2.2
  let α_w : ℝ → WithMetric g_M := WithMetric.toWithMetric g_M ∘ Prod.fst ∘ γ
  obtain ⟨Kα, hlip_α⟩ :=
    (isLocalLipschitzCurveOn_prod_fst hγ.isLocalLipschitzCurveOn).lipschitzOnWith_withMetric g_M
  let f : ℝ → ℝ := fun t ↦ dist (α_w a) (α_w t)
  have hlip_f : LipschitzOnWith Kα f (Icc a b) := fun s hs t ht ↦ by
    dsimp only [f]; rw [edist_dist, Real.dist_eq, dist_comm (α_w a) _, dist_comm (α_w a) _]
    exact (ENNReal.ofReal_le_ofReal (abs_dist_sub_le _ _ _)).trans
      ((edist_dist _ _).symm.trans_le (hlip_α hs ht))
  have hf_ac : AbsolutelyContinuousOnInterval f a b := by
    rw [← uIcc_of_le hγ.lt.le] at hlip_f; exact hlip_f.absolutelyContinuousOnInterval
  have hle_ae : ∀ᵐ t ∂(MeasureTheory.volume.restrict (Ioc a b)), deriv f t ≤ deriv β t := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    filter_upwards [ae_mono (Measure.restrict_mono Ioo_subset_Icc_self le_rfl) hae,
      (hlip_f.mono Ioo_subset_Icc_self).ae_differentiableWithinAt_real isOpen_Ioo.measurableSet,
      ae_restrict_mem isOpen_Ioo.measurableSet] with t ⟨hmd, hfc⟩ ht_diff ht
    have hsplit := (isFutureCausalVector_lorentzProd_iff g_M (γ t) _).mp hfc
    rw [tangentSpaceProdEquiv_curveVelocity hmd, ContinuousLinearEquiv.apply_symm_apply] at hsplit
    have hα_w_md : MDifferentiableAt 𝓘(ℝ, ℝ) I α_w t :=
      (WithMetric.contMDiff_toWithMetric.mdifferentiable one_ne_zero _).comp t
        ((hasMFDerivAt_fst (γ t)).mdifferentiableAt.comp t hmd)
    have hvel_with : mfderiv I I WithMetric.ofWithMetric (α_w t) (curveVelocity I α_w t) =
        curveVelocity I (Prod.fst ∘ γ) t := by
      rw [← curveVelocityWithin_univ, ← curveVelocityWithin_univ]
      exact (curveVelocityWithin_map (WithMetric.contMDiff_ofWithMetric.mdifferentiable
        one_ne_zero _) uniqueDiffWithinAt_univ hα_w_md.mdifferentiableWithinAt).symm
    have hsq : ‖curveVelocity I α_w t‖ ^ 2 ≤ (deriv β t) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, WithMetric.inner_def, hvel_with]; exact hsplit.1
    exact (deriv_dist_le_norm_curveVelocity α_w a t hα_w_md
      (ht_diff.differentiableAt (isOpen_Ioo.mem_nhds ht))).trans
      (by nlinarith [norm_nonneg (curveVelocity I α_w t), hsplit.2])
  have hint_le : f b - f a ≤ β b - β a := by
    rw [← hf_ac.integral_deriv_eq_sub, ← hβ_ac.integral_deriv_eq_sub,
      intervalIntegral.integral_of_le hγ.lt.le, intervalIntegral.integral_of_le hγ.lt.le]
    exact MeasureTheory.setIntegral_mono_ae_restrict
      hf_ac.intervalIntegrable_deriv.1 hβ_ac.intervalIntegrable_deriv.1 hle_ae
  dsimp only [β, Function.comp_apply] at hint_le
  change Manifold.riemannianEDist I (α_w a) (α_w b) ≤ _
  rw [← IsRiemannianManifold.out (I := I) (α_w a) (α_w b), edist_dist]
  exact ENNReal.ofReal_le_ofReal (by
    change f b ≤ (γ b).2 - (γ a).2; linarith [hint_le, show f a = 0 by simp [f]])

/-- Every Lorentzian product spacetime `(M × ℝ, g_M ⊕ (-dt²), ∂_t)` is Lipschitz causal. -/
theorem isLipCausalSpacetime_lorentzProdTimeOrientation
    (g_M : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) :
    IsLipCausalSpacetime (lorentzProdTimeOrientation g_M) := by
  rw [isLipCausalSpacetime_iff_no_closed_lipFutureCausalCurve]
  exact fun _ _ _ hγ hab ↦ (time_lt_of_isLipFutureCausalCurveOn g_M hγ).ne (congrArg Prod.snd hab)

/-- **Lipschitz causal relation on a complete Lorentzian product spacetime**: if `(M, g_M)` is a
complete connected Hausdorff finite-dimensional boundaryless Riemannian manifold, then
`LipCausalLe (lorentzProdTimeOrientation g_M) (x, t₁) (y, t₂)` holds if and only if
`dist_{g_M}(x, y) ≤ t₂ - t₁`. -/
theorem lipCausalLe_lorentzProd_iff
    [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [PreconnectedSpace M]
    (g_M : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (hcomp :
      let _ : MetricSpace (WithMetric g_M) := MetricSpace.ofRiemannianMetric I (WithMetric g_M)
      CompleteSpace (WithMetric g_M))
    (x y : M) (t₁ t₂ : ℝ) :
    let _ : MetricSpace (WithMetric g_M) := MetricSpace.ofRiemannianMetric I (WithMetric g_M)
    LipCausalLe (lorentzProdTimeOrientation g_M) (x, t₁) (y, t₂) ↔
      dist (WithMetric.toWithMetric g_M x) (WithMetric.toWithMetric g_M y) ≤ t₂ - t₁ := by
  let _ : MetricSpace (WithMetric g_M) := MetricSpace.ofRiemannianMetric I (WithMetric g_M)
  refine ⟨fun h ↦ ?_,
    fun hle ↦ ((causalLe_lorentzProd_iff g_M hcomp x y t₁ t₂).mpr hle).lipCausalLe⟩
  rcases (lipCausalLe_iff _ _ _).mp h with heq | ⟨γ, a, b, hγ, ha, hb⟩
  · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; simp
  · obtain ⟨hlt, hed⟩ := time_lt_and_riemannianEDist_le_of_isLipFutureCausalCurveOn g_M hγ
    rw [ha, hb] at hlt hed; rw [IsRiemannianManifold.dist_eq_toReal_riemannianEDist I]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hed).trans_eq
      (ENNReal.toReal_ofReal (sub_nonneg.mpr hlt.le))

/-- **Lipschitz global hyperbolicity of complete Lorentzian product spacetimes.** -/
theorem isLipGloballyHyperbolic_lorentzProd
    [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [PreconnectedSpace M]
    (g_M : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (hcomp :
      let _ : MetricSpace (WithMetric g_M) := MetricSpace.ofRiemannianMetric I (WithMetric g_M)
      CompleteSpace (WithMetric g_M)) :
    IsLipGloballyHyperbolic (Module.finrank ℝ E) (lorentzProdMetric g_M)
      (lorentzProdTimeOrientation g_M) := by
  let _ : MetricSpace (WithMetric g_M) := MetricSpace.ofRiemannianMetric I (WithMetric g_M)
  have hgh := (isGloballyHyperbolic_iff _ _ _).mp (isGloballyHyperbolic_lorentzProd g_M hcomp)
  rw [isLipGloballyHyperbolic_iff]
  refine ⟨hgh.1, isLipCausalSpacetime_lorentzProdTimeOrientation g_M, fun p q ↦ ?_⟩
  have hseg : lipCausalSegment (lorentzProdTimeOrientation g_M) p q =
      causalSegment (lorentzProdTimeOrientation g_M) p q := by
    ext z; simp only [mem_lipCausalSegment_iff, mem_causalSegment_iff,
      lipCausalLe_lorentzProd_iff g_M hcomp, causalLe_lorentzProd_iff g_M hcomp]
  rw [hseg]; exact hgh.2.2 p q

private theorem exists_tendsto_atTop_of_monotone_lip
    {α : Type*} [MetricSpace α] [CompleteSpace α] {w : ℝ → α} {t : ℝ → ℝ}
    (ht_mono : Monotone t) (ht_bdd : BddAbove (range t))
    (hlip : ∀ a b : ℝ, a ≤ b → dist (w a) (w b) ≤ t b - t a) :
    ∃ x : α, Tendsto w atTop (𝓝 x) := by
  have htend := tendsto_atTop_ciSup ht_mono ht_bdd
  have hcauchy : CauchySeq (fun n : ℕ ↦ w n) := Metric.cauchySeq_iff.mpr fun ε hε ↦ by
    obtain ⟨N, hN⟩ :=
      Metric.cauchySeq_iff.mp (htend.comp tendsto_natCast_atTop_atTop).cauchySeq ε hε
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    wlog hmn : m ≤ n generalizing m n
    · rw [dist_comm]; exact this n hn m hm (le_of_not_ge hmn)
    have hlt := hN n hn m hm
    simp only [Function.comp_apply, Real.dist_eq,
      abs_of_nonneg (sub_nonneg.mpr (ht_mono (Nat.cast_le.mpr hmn)))] at hlt
    exact (hlip m n (Nat.cast_le.mpr hmn)).trans_lt hlt
  obtain ⟨x, hx_tend⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨x, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hx_tend (ε / 2) (half_pos hε)
  obtain ⟨M₁, hM₁⟩ := Metric.tendsto_atTop.mp htend (ε / 2) (half_pos hε)
  refine ⟨max (N₁ : ℝ) M₁, fun s hs ↦ ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_ge (max (N₁ : ℝ) (max s M₁))
  have hs_dist := hM₁ s ((le_max_right _ _).trans hs)
  rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (le_ciSup ht_bdd s))] at hs_dist
  exact (dist_triangle _ (w n) _).trans_lt <| (add_lt_add
    (by linarith [hs_dist, hlip s n ((le_max_left _ _).trans ((le_max_right _ _).trans hn)),
      le_ciSup ht_bdd n]) (hN₁ n (Nat.cast_le.mp ((le_max_left _ _).trans hn)))).trans_eq
    (add_halves ε)

/-- Every horizontal slice `M × {t₀}` in a complete Lorentzian product spacetime is a Lipschitz
Cauchy surface. -/
theorem isLipCauchySurface_lorentzProd_slice
    [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [PreconnectedSpace M]
    (g_M : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (hcomp :
      let _ : MetricSpace (WithMetric g_M) := MetricSpace.ofRiemannianMetric I (WithMetric g_M)
      CompleteSpace (WithMetric g_M))
    (t₀ : ℝ) :
    IsLipCauchySurface (lorentzProdTimeOrientation g_M) (range fun x : M ↦ (x, t₀)) := by
  let _ : MetricSpace (WithMetric g_M) := MetricSpace.ofRiemannianMetric I (WithMetric g_M)
  have : CompleteSpace (WithMetric g_M) := hcomp
  rw [isLipCauchySurface_iff]; intro γ hγ; rw [isInextendibleLipFutureCausalCurve_iff] at hγ
  have hstrict : StrictMono (fun s : ℝ ↦ (γ s).2) :=
    fun a b hab ↦ time_lt_of_isLipFutureCausalCurveOn g_M (hγ.1 a b hab)
  have hcont : Continuous (fun s : ℝ ↦ (γ s).2) := continuous_snd.comp <|
    continuous_iff_continuousAt.mpr fun s ↦ ((hγ.1 (s - 1) (s + 1) (by linarith)).continuousOn
      ).continuousAt (Icc_mem_nhds (by linarith) (by linarith))
  have hlip : ∀ a b : ℝ, a ≤ b → dist (WithMetric.toWithMetric g_M (γ a).1)
      (WithMetric.toWithMetric g_M (γ b).1) ≤ (γ b).2 - (γ a).2 := fun a b hab ↦
    hab.eq_or_lt.elim (fun h ↦ by subst h; simp) fun hlt ↦ by
      obtain ⟨ht, hed⟩ :=
        time_lt_and_riemannianEDist_le_of_isLipFutureCausalCurveOn g_M (hγ.1 a b hlt)
      rw [IsRiemannianManifold.dist_eq_toReal_riemannianEDist I]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hed).trans_eq
        (ENNReal.toReal_ofReal (sub_nonneg.mpr ht.le))
  have htop : ∃ s₁ : ℝ, t₀ ≤ (γ s₁).2 := by
    by_contra h; push Not at h
    have hbdd : BddAbove (range fun s : ℝ ↦ (γ s).2) := ⟨t₀, by rintro _ ⟨s, rfl⟩; exact (h s).le⟩
    obtain ⟨x_w, hx_top⟩ := exists_tendsto_atTop_of_monotone_lip hstrict.monotone hbdd hlip
    exact hγ.2.1 ⟨(x_w.ofWithMetric, ⨆ s, (γ s).2), by
      simpa only [Prod.mk.eta, Function.comp_def, WithMetric.ofWithMetric_toWithMetric] using
        (WithMetric.continuous_ofWithMetric.continuousAt.tendsto.comp hx_top).prodMk_nhds
          (tendsto_atTop_ciSup hstrict.monotone hbdd)⟩
  have hbot : ∃ s₀ : ℝ, (γ s₀).2 ≤ t₀ := by
    by_contra h; push Not at h
    have hbdd : BddBelow (range fun s : ℝ ↦ (γ s).2) := ⟨t₀, by rintro _ ⟨s, rfl⟩; exact (h s).le⟩
    obtain ⟨x_w, hx_top⟩ := exists_tendsto_atTop_of_monotone_lip
      (w := fun s : ℝ ↦ WithMetric.toWithMetric g_M (γ (-s)).1) (t := fun s : ℝ ↦ -(γ (-s)).2)
      (fun a b hab ↦ neg_le_neg (hstrict.monotone (neg_le_neg hab)))
      ⟨-t₀, by rintro _ ⟨s, rfl⟩; exact neg_le_neg (h (-s)).le⟩
      fun a b hab ↦ by rw [dist_comm]; convert hlip (-b) (-a) (neg_le_neg hab) using 1; ring
    have hw : Tendsto (fun s : ℝ ↦ WithMetric.toWithMetric g_M (γ s).1) atBot (𝓝 x_w) :=
      (hx_top.comp tendsto_neg_atBot_atTop).congr fun s ↦ by
        simp only [Function.comp_apply, neg_neg]
    exact hγ.2.2 ⟨(x_w.ofWithMetric, ⨅ s, (γ s).2), by
      simpa only [Prod.mk.eta, Function.comp_def, WithMetric.ofWithMetric_toWithMetric] using
        (WithMetric.continuous_ofWithMetric.continuousAt.tendsto.comp hw).prodMk_nhds
          (tendsto_atBot_ciInf hstrict.monotone hbdd)⟩
  obtain ⟨s₀, hs₀⟩ := hbot; obtain ⟨s₁, hs₁⟩ := htop
  obtain ⟨s, -, hs_eq⟩ := intermediate_value_Icc
    (by by_contra hgt; push Not at hgt; linarith [hstrict hgt] : s₀ ≤ s₁)
    hcont.continuousOn ⟨hs₀, hs₁⟩
  exact ⟨s, ⟨(γ s).1, Prod.ext rfl hs_eq.symm⟩, fun s' ⟨_, hx'⟩ ↦
    hstrict.injective ((congrArg Prod.snd hx').symm.trans hs_eq.symm)⟩

end ProductBridge

section Witnesses

private theorem lipCausalLe_minkowski2_iff (p q : ℝ × ℝ) :
    LipCausalLe minkowskiTimeOrientation2 p q ↔ |q.1 - p.1| ≤ q.2 - p.2 := by
  rw [lipCausalLe_iff]
  refine ⟨?_, fun hle ↦ ?_⟩
  · rintro (rfl | ⟨γ, a, b, hγ, ha, hb⟩); · simp
    have hlip_proj (pr : ℝ × ℝ → ℝ) (hpr : ∀ u v, edist (pr u) (pr v) ≤ edist u v) :
        AbsolutelyContinuousOnInterval (pr ∘ γ) a b := by
      obtain ⟨_, hk⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact isCompact_Icc
        (f := pr ∘ γ) fun t₀ ht₀ ↦
          let ⟨u, C, hu, _, hl⟩ :=
            ((isLocalLipschitzCurveOn_iff _ _ _).mp hγ.isLocalLipschitzCurveOn).2 t₀ ht₀
          ⟨C, u, hu, fun x hx y hy ↦ (hpr _ _).trans (hl hx hy)⟩
      rw [← uIcc_of_le hγ.lt.le] at hk; exact hk.absolutelyContinuousOnInterval
    have hac₁ := hlip_proj Prod.fst fun _ _ ↦ by rw [Prod.edist_eq]; exact le_max_left _ _
    have hac₂ := hlip_proj Prod.snd fun _ _ ↦ by rw [Prod.edist_eq]; exact le_max_right _ _
    have hae : ∀ᵐ t ∂(MeasureTheory.volume.restrict (Ioc a b)),
        |deriv (Prod.fst ∘ γ) t| ≤ deriv (Prod.snd ∘ γ) t := by
      filter_upwards [ae_mono (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
        ((isLipFutureCausalCurveOn_iff _ _ _ _).mp hγ).2.2] with t ⟨hmd, hfc⟩
      have hd₁ : deriv (Prod.fst ∘ γ) t = (deriv γ t).1 :=
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t
          hmd.differentiableAt.hasDerivAt).deriv
      have hd₂ : deriv (Prod.snd ∘ γ) t = (deriv γ t).2 :=
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t
          hmd.differentiableAt.hasDerivAt).deriv
      rw [isFutureCausalVector_iff, minkowskiMetric2_apply, minkowskiMetric2_apply,
        minkowskiTimeOrientation2_apply, curveVelocity_eq_deriv] at hfc
      rw [hd₁, hd₂]; nlinarith [hfc.1, hfc.2, abs_nonneg (deriv γ t).1, sq_abs (deriv γ t).1]
    have hI₁ : ∫ t in a..b, deriv (Prod.fst ∘ γ) t = q.1 - p.1 := by
      rw [hac₁.integral_deriv_eq_sub, Function.comp_apply, Function.comp_apply, ha, hb]
    have hI₂ : ∫ t in a..b, deriv (Prod.snd ∘ γ) t = q.2 - p.2 := by
      rw [hac₂.integral_deriv_eq_sub, Function.comp_apply, Function.comp_apply, ha, hb]
    rw [← hI₁, ← hI₂, ← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_integral_norm hγ.lt.le).trans ?_
    rw [intervalIntegral.integral_of_le hγ.lt.le, intervalIntegral.integral_of_le hγ.lt.le]
    exact MeasureTheory.setIntegral_mono_ae_restrict hac₁.intervalIntegrable_deriv.norm.1
      hac₂.intervalIntegrable_deriv.1 (hae.mono fun _ ht ↦ by simpa [Real.norm_eq_abs] using ht)
  · rcases ((abs_nonneg _).trans hle).eq_or_lt with h0 | _
    · exact Or.inl (Prod.ext
        (by linarith [abs_nonpos_iff.mp (hle.trans h0.symm.le)]) (by linarith))
    · refine Or.inr ⟨fun s : ℝ ↦ p + s • (q - p), 0, 1,
        (IsFutureCausalCurveOn.of_contMDiffOn zero_lt_one ?_ ?_).isLipFutureCausalCurveOn,
        by simp, by simp⟩
      · rw [contMDiffOn_iff_contDiffOn]
        exact (contDiff_const.add (contDiff_id.smul contDiff_const)).contDiffOn
      · intro t ht
        have hderiv : derivWithin (fun s : ℝ ↦ p + s • (q - p)) (Icc 0 1) t = q - p :=
          (by simpa using ((hasDerivAt_id' t).smul_const (q - p)).const_add p :
            HasDerivAt (fun s : ℝ ↦ p + s • (q - p)) (q - p) t).hasDerivWithinAt.derivWithin
            (uniqueDiffOn_Icc zero_lt_one t ht)
        rw [isFutureCausalVector_iff, minkowskiMetric2_apply, minkowskiMetric2_apply,
          minkowskiTimeOrientation2_apply, curveVelocityWithin_eq_derivWithin, hderiv]
        exact ⟨by simp only [Prod.fst_sub, Prod.snd_sub]; nlinarith [abs_le.mp hle],
          by simp only [Prod.fst_sub, Prod.snd_sub]; linarith⟩

/-- **Positive witness**: `2`-dimensional Minkowski space `(ℝ × ℝ, dx² - dt², ∂_t)` is a
Lipschitz globally hyperbolic Lorentzian spacetime of signature `(1, 1)`. -/
theorem exists_lorentzian_lipGloballyHyperbolic_witness :
    ∃ (g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, ℝ × ℝ)) (M := ℝ × ℝ))
      (τ : TimeOrientation g), IsLorentzianMetric 1 g ∧ IsLipGloballyHyperbolic 1 g τ := by
  refine ⟨minkowskiMetric2, minkowskiTimeOrientation2, isLorentzianMetric_minkowskiMetric2, ?_⟩
  rw [isLipGloballyHyperbolic_iff]
  refine ⟨isLorentzianMetric_minkowskiMetric2, ?_, fun p q ↦ ?_⟩
  · rw [isLipCausalSpacetime_iff]; intro p q hpq hqp; rw [lipCausalLe_minkowski2_iff] at hpq hqp
    have h2 : p.2 = q.2 := le_antisymm
      (by linarith [abs_nonneg (q.1 - p.1)]) (by linarith [abs_nonneg (p.1 - q.1)])
    exact Prod.ext (sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm (by linarith [hpq, h2])
      (abs_nonneg _)))).symm h2
  · rw [show lipCausalSegment minkowskiTimeOrientation2 p q =
        {z : ℝ × ℝ | |z.1 - p.1| ≤ z.2 - p.2 ∧ |q.1 - z.1| ≤ q.2 - z.2} by
      ext z; simp only [mem_lipCausalSegment_iff, lipCausalLe_minkowski2_iff]; rfl]
    refine ((isCompact_Icc (a := p.1 - (q.2 - p.2)) (b := p.1 + (q.2 - p.2))).prod
      (isCompact_Icc (a := p.2) (b := q.2))).of_isClosed_subset
      ((isClosed_le (continuous_fst.sub continuous_const).abs (continuous_snd.sub continuous_const))
        |>.inter (isClosed_le (continuous_const.sub continuous_fst).abs
          (continuous_const.sub continuous_snd))) fun z ⟨h1, h2⟩ ↦ ?_
    have hbd : |z.1 - p.1| ≤ q.2 - p.2 := h1.trans (by linarith [abs_nonneg (q.1 - z.1)])
    obtain ⟨hl, hr⟩ := abs_le.mp hbd
    exact ⟨⟨by linarith, by linarith⟩, by linarith [abs_nonneg (z.1 - p.1)],
      by linarith [abs_nonneg (q.1 - z.1)]⟩

/-- **Negative witness**: the unit circle `Circle` equipped with the negated round metric `-g_{S¹}`
is a Lorentzian `(0, 1)` spacetime that is neither Lipschitz causal nor Lipschitz globally
hyperbolic. -/
theorem exists_lorentzian_not_lipCausal_witness :
    ∃ (g : ContMDiffNondegenerateMetric (I := 𝓡 1) (M := Circle))
      (τ : TimeOrientation g),
      IsLorentzianMetric 0 g ∧ ¬ IsLipCausalSpacetime τ ∧ ¬ IsLipGloballyHyperbolic 0 g τ := by
  obtain ⟨g, τ, hg, hnc, _⟩ := exists_lorentzian_not_causal_witness
  exact ⟨g, τ, hg, fun h ↦ hnc h.isCausalSpacetime,
    fun h ↦ hnc ((isLipGloballyHyperbolic_iff _ _ _).mp h).2.1.isCausalSpacetime⟩

end Witnesses

end TauCeti.Manifold

end
