/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Lorentzian.NullDistance

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Geometry.Manifold.Riemannian.MetricBridge
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Wick-Metric Comparison and Admissibility of Smooth Temporal Functions

Comparison between Sormani--Vega null length / null distance and the Burtscher--García-Heveling
Wick-rotated Riemannian metric `wickMetric`, admissibility of smooth temporal functions, and
non-vacuity witnesses on `2`-dimensional Minkowski space:

* **Lipschitz path length and distance bounds**:
  `TauCeti.Manifold.pathELength_ne_top_of_lipschitzOnWith`,
  `TauCeti.Manifold.edist_le_pathELength_of_lipschitzOnWith`, and
  `TauCeti.Manifold.dist_le_toReal_pathELength_of_lipschitzOnWith`.
* **Wick-metric comparison (`lem:wick`)**:
  `TauCeti.Manifold.nullELength_le_wick_pathELength`,
  `TauCeti.Manifold.wick_pathELength_le_sqrt_two_mul_nullELength`,
  `TauCeti.Manifold.nullLength_le_wick_pathELength`,
  `TauCeti.Manifold.wick_pathELength_le_sqrt_two_mul_nullLength`,
  `TauCeti.Manifold.riemannianEDist_wickMetric_le_sqrt_two_mul_nullEDist`, and
  `TauCeti.Manifold.dist_wickMetric_le_sqrt_two_mul_nullDist`.
* **Admissibility of smooth temporal functions**:
  `TauCeti.Manifold.IsTemporalFunction.isLocallyAntiLipschitzTimeFunction`,
  `TauCeti.Manifold.IsTemporalFunction.isLocallyLipCausalTimeFunction`, and
  `TauCeti.Manifold.IsTemporalFunction.isAdmissibleTimeFunction`.
* **Non-vacuity witnesses**: positive and negative witnesses on `2`-dimensional Minkowski space
  `ℝ × ℝ` with `τ(x, t) = t`.

## Main declarations

* `TauCeti.Manifold.pathELength_ne_top_of_lipschitzOnWith`,
  `TauCeti.Manifold.edist_le_pathELength_of_lipschitzOnWith`,
  `TauCeti.Manifold.dist_le_toReal_pathELength_of_lipschitzOnWith`
* `TauCeti.Manifold.nullELength_le_wick_pathELength`,
  `TauCeti.Manifold.wick_pathELength_le_sqrt_two_mul_nullELength`,
  `TauCeti.Manifold.nullLength_le_wick_pathELength`,
  `TauCeti.Manifold.wick_pathELength_le_sqrt_two_mul_nullLength`,
  `TauCeti.Manifold.riemannianEDist_wickMetric_le_sqrt_two_mul_nullEDist`,
  `TauCeti.Manifold.dist_wickMetric_le_sqrt_two_mul_nullDist`
* `TauCeti.Manifold.IsTemporalFunction.isLocallyAntiLipschitzTimeFunction`,
  `TauCeti.Manifold.IsTemporalFunction.isLocallyLipCausalTimeFunction`,
  `TauCeti.Manifold.IsTemporalFunction.isAdmissibleTimeFunction`
* `TauCeti.Manifold.lipCausalLe_minkowski2_iff`,
  `TauCeti.Manifold.minkowski_snd_isCauchyTimeFunction`,
  `TauCeti.Manifold.minkowski_snd_isAdmissibleTimeFunction`,
  `TauCeti.Manifold.minkowski_snd_abs_sub_le_nullDist`,
  `TauCeti.Manifold.minkowski_zero_not_isTimeFunction`

## References

* Annegret Burtscher, Leonardo García-Heveling, *Global Hyperbolicity through the Eyes of the
  Null Distance*, arXiv:2209.15610 (2022) (source licensed under CC BY 4.0).
-/

public section

open Bundle Filter Manifold MeasureTheory Metric Set Topology
open PaperLib.Geometry.Lorentzian
open scoped ContDiff ENNReal Manifold NNReal Topology

noncomputable section

namespace TauCeti.Manifold

/-! ### 1. Wick-Metric Comparison and Admissibility of Smooth Temporal Functions -/

section WickComparison

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}

private theorem deriv_dist_le_norm_curveVelocity [I.Boundaryless]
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
    (by rintro _ _ rfl _ _ rfl; rfl : ∀ {p q : N} (_ : p = q)
      {u : TangentSpace I p} {w : TangentSpace I q}, HEq u w → ‖u‖ = ‖w‖)
      ((extChartAt I (α t)).left_inv (mem_extChartAt_source (α t))) (heq_of_eq hψ_v)
  set U : Set E := {z | ContMDiffAt 𝓘(ℝ, E) I 1 ψ z}
  have hU : IsOpen U := TauCeti.isOpen_setOfPred_contMDiffAt (by simp)
  have hcont_v : ContinuousAt (fun z : E ↦ ‖mfderiv 𝓘(ℝ, E) I ψ z v‖) (φ t) :=
    (ContMDiffOn.continuousOn_norm_mfderiv (fun z (hz : z ∈ U) ↦ hz.contMDiffWithinAt)
      le_rfl hU v).continuousAt (hU.mem_nhds hψ_at)
  obtain ⟨r₁, hr₁, hr₁_mem⟩ := Metric.eventually_nhds_iff_ball.mp <|
    Filter.Eventually.and (hU.mem_nhds hψ_at)
      (hcont_v.eventually_lt (continuousAt_const (y := ‖curveVelocity I α t‖ + ε / 2))
        (by rw [hnorm_v]; linarith))
  obtain ⟨r₂, hr₂, C, hlip_ψ⟩ :=
    TauCeti.IsRiemannianManifold.exists_lipschitzOnWith_of_contMDiffAt hψ_at
  have hcomp : Tendsto (fun h : ℝ ↦ t + h) (𝓝[>] (0 : ℝ)) (𝓝 t) :=
    ((continuous_const_add t).tendsto' 0 t (add_zero t)).mono_left nhdsWithin_le_nhds
  have hv_tend : Tendsto (fun h : ℝ ↦ φ t + h • v) (𝓝[>] (0 : ℝ)) (𝓝 (φ t)) :=
    ((continuous_const.add (continuous_id.smul continuous_const)).tendsto' 0 (φ t)
      (by simp [φ])).mono_left nhdsWithin_le_nhds
  refine le_of_tendsto hf.hasDerivAt.tendsto_slope_zero_right ?_
  filter_upwards [hcomp.eventually (hα.continuousAt.preimage_mem_nhds
      (extChartAt_source_mem_nhds (I := I) (α t))),
    hcomp.eventually (hφ_md.differentiableAt.continuousAt.preimage_mem_nhds
      (Metric.ball_mem_nhds (φ t) hr₂)),
    hv_tend.eventually (Metric.ball_mem_nhds (φ t) (lt_min hr₁ hr₂)),
    Metric.tendsto_nhds.mp hφ_md.differentiableAt.hasDerivAt.tendsto_slope_zero_right
      (ε / (2 * (C + 1))) (by positivity), self_mem_nhdsWithin]
    with h hsrc hφh hv_ball hrem (hpos : 0 < h)
  have hed1 : edist (α t) (ψ (φ t + h • v)) ≤
      ENNReal.ofReal (h * (‖curveVelocity I α t‖ + ε / 2)) := by
    conv_lhs =>
      rw [show α t = ψ (φ t) from
        ((extChartAt I (α t)).left_inv (mem_extChartAt_source (α t))).symm]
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
    have hmul : (C : ℝ) * (h * (ε / (2 * (C + 1)))) =
        h * (ε / 2) * ((C : ℝ) / (C + 1)) := by field_simp
    exact ((mul_le_mul_of_nonneg_left hrem' C.coe_nonneg).trans_eq hmul).trans
      (mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).mpr (by linarith)))
  have hed := (edist_triangle (α t) (ψ (φ t + h • v)) (α (t + h))).trans (add_le_add hed1 hed2)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), edist_dist,
    ENNReal.ofReal_le_ofReal_iff (by positivity), smul_eq_mul, inv_mul_eq_div,
    div_le_iff₀ hpos] at *
  linarith [dist_triangle (α a) (α t) (α (t + h))]

variable [FiniteDimensional ℝ E] [I.Boundaryless]
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]

/-- Any curve that is Lipschitz on `[a, b]` with respect to a Riemannian metric `h` has finite
Riemannian path length on `[a, b]`. -/
theorem pathELength_ne_top_of_lipschitzOnWith [T2Space X] [PreconnectedSpace X]
    (h : ContMDiffRiemannianMetric I ∞ E (fun x : X ↦ TangentSpace I x))
    {γ : ℝ → X} {a b : ℝ} {K : ℝ≥0} (hlip :
      let _ := MetricSpace.ofRiemannianMetric I (WithMetric h)
      LipschitzOnWith K (WithMetric.toWithMetric h ∘ γ) (Icc a b)) :
    pathELength I (WithMetric.toWithMetric h ∘ γ) a b ≠ ⊤ := by
  let _ := MetricSpace.ofRiemannianMetric I (WithMetric h)
  let α : ℝ → WithMetric h := WithMetric.toWithMetric h ∘ γ
  rcases le_or_gt b a with hba | hab
  · rcases eq_or_lt_of_le hba with rfl | hlt; · simp
    rw [pathELength_eq_lintegral_mfderiv_Icc, Icc_eq_empty_of_lt hlt]; simp
  have hγ_loc := IsLocalLipschitzCurveOn.of_lipschitzOnWith_withMetric h hlip
  have hbound : ∀ᵐ t ∂(volume.restrict (Icc a b)),
      ‖mfderiv 𝓘(ℝ, ℝ) I α t 1‖ₑ ≤ ENNReal.ofReal (2 * K) := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
    filter_upwards [ae_mono (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)
      hγ_loc.ae_mdifferentiableAt_Icc, ae_restrict_mem measurableSet_Ioo] with t hγ_md ht
    have hα_md : MDifferentiableAt 𝓘(ℝ, ℝ) I α t :=
      (WithMetric.hasMFDerivAt_toWithMetric (γ t)).mdifferentiableAt.comp t hγ_md
    set v : TangentSpace I (α t) := curveVelocity I α t
    set ℓ : TangentSpace I (α t) →L[ℝ] ℝ := innerSL ℝ v
    let ℓE : E →L[ℝ] ℝ := ℓ
    let φ : ℝ → ℝ := fun s ↦ ℓE (extChartAt I (α t) (α s) - extChartAt I (α t) (α t))
    have hφ_deriv : HasDerivAt φ (‖v‖ ^ 2) t := by
      have h1 : HasDerivAt (extChartAt I (α t) ∘ α) (curveVelocity I α t) t := by
        refine (hasDerivAt_comp_curve (mdifferentiableAt_extChartAt (mem_chart_source H (α t)))
          (hasMFDerivAt_curveVelocity hα_md)).congr_deriv ?_
        rw [_root_.mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply,
          NormedSpace.fromTangentSpace_apply]
        exact DFunLike.congr_fun (mfderiv_extChartAt_self (I := I) (x := α t))
          (curveVelocity I α t)
      have heq : ℓE (curveVelocity I α t) = ‖v‖ ^ 2 := by
        change ℓ v = ‖v‖ ^ 2
        simp [ℓ, innerSL_apply_apply]
      exact heq ▸ ℓE.hasFDerivAt.comp_hasDerivAt t (h1.sub_const (extChartAt I (α t) (α t)))
    have hle_slope : ∀ᶠ s in 𝓝[≠] t, |φ s / (s - t)| ≤ 2 * ‖v‖ * K := by
      filter_upwards [nhdsWithin_le_nhds (Icc_mem_nhds ht.1 ht.2),
        nhdsWithin_le_nhds (hα_md.continuousAt.eventually
          (TauCeti.Manifold.eventually_enorm_apply_extChartAt_sub_le (I := I) (F := ℝ) (α t)
            one_lt_two)),
        self_mem_nhdsWithin] with s hs_mem hs_chart (hne : s ≠ t)
      have h1_en : ‖φ s‖ₑ ≤ ENNReal.ofReal 2 * ‖ℓ‖ₑ * (↑K * edist t s) :=
        (hs_chart ℓ).trans (mul_le_mul_of_nonneg_left (hlip (Ioo_subset_Icc_self ht) hs_mem)
          (by positivity))
      have h1 := ENNReal.toReal_mono (by finiteness) h1_en
      rw [Real.eNorm_eq_ofReal_abs, ← ofReal_norm, ENNReal.toReal_ofReal (abs_nonneg _),
        ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (norm_nonneg _),
        ENNReal.coe_toReal, edist_dist, Real.dist_eq, ENNReal.toReal_ofReal (abs_nonneg _),
        abs_sub_comm] at h1
      have hℓ : ‖ℓ‖ ≤ ‖v‖ :=
        (ContinuousLinearMap.opNorm_le_iff (norm_nonneg v)).mpr fun w ↦ abs_real_inner_le_norm v w
      rw [abs_div, div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hne))]
      exact h1.trans (calc 2 * ‖ℓ‖ * (↑K * |s - t|)
        _ ≤ 2 * ‖v‖ * (↑K * |s - t|) := by gcongr
        _ = 2 * ‖v‖ * ↑K * |s - t| := by ring)
    have htend : Tendsto (fun s ↦ |φ s / (s - t)|) (𝓝[≠] t) (𝓝 (‖v‖ ^ 2)) := by
      have h0 : φ t = 0 := by dsimp [φ]; rw [sub_self, map_zero]
      simpa only [slope_def_field, h0, sub_zero, Real.norm_eq_abs,
        abs_of_nonneg (sq_nonneg ‖v‖)] using (hasDerivAt_iff_tendsto_slope.mp hφ_deriv).norm
    have hsq : ‖v‖ ^ 2 ≤ 2 * ‖v‖ * K := le_of_tendsto htend hle_slope
    have hle : ‖v‖ ≤ 2 * K := (eq_or_lt_of_le (norm_nonneg v)).elim
      (fun h0 ↦ by rw [← h0]; positivity) fun hpos ↦ by nlinarith
    have hvel : ‖mfderiv 𝓘(ℝ, ℝ) I α t 1‖ₑ = ENNReal.ofReal ‖v‖ :=
      (congrArg (‖·‖ₑ) (curveVelocity_apply (I := I)).symm).trans (ofReal_norm _).symm
    rw [hvel]; exact ENNReal.ofReal_le_ofReal hle
  rw [pathELength_eq_lintegral_mfderiv_Icc]
  refine ne_top_of_le_ne_top ?_ (lintegral_mono_ae hbound)
  rw [setLIntegral_const]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by simp)

/-- The extended Riemannian distance between the endpoints of a curve that is Lipschitz on
`[a, b]` is bounded above by its Riemannian `pathELength` on `[a, b]`. -/
theorem edist_le_pathELength_of_lipschitzOnWith [T2Space X] [PreconnectedSpace X]
    (h : ContMDiffRiemannianMetric I ∞ E (fun x : X ↦ TangentSpace I x))
    {γ : ℝ → X} {a b : ℝ} (hab : a ≤ b) {K : ℝ≥0} (hlip :
      let _ := MetricSpace.ofRiemannianMetric I (WithMetric h)
      LipschitzOnWith K (WithMetric.toWithMetric h ∘ γ) (Icc a b)) :
    let _ := MetricSpace.ofRiemannianMetric I (WithMetric h)
    edist (WithMetric.toWithMetric h (γ a)) (WithMetric.toWithMetric h (γ b)) ≤
      pathELength I (WithMetric.toWithMetric h ∘ γ) a b := by
  let _ := MetricSpace.ofRiemannianMetric I (WithMetric h)
  let α : ℝ → WithMetric h := WithMetric.toWithMetric h ∘ γ
  rcases hab.eq_or_lt with rfl | hlt; · simp
  let f : ℝ → ℝ := fun s ↦ dist (α a) (α s)
  have hlip_f : LipschitzOnWith K f (Icc a b) := fun s hs t ht ↦ calc
    edist (f s) (f t) = ENNReal.ofReal |dist (α a) (α s) - dist (α a) (α t)| := by
      rw [edist_dist, Real.dist_eq]
    _ ≤ ENNReal.ofReal (dist (α s) (α t)) := ENNReal.ofReal_le_ofReal
        (by simpa only [dist_comm (α a)] using abs_dist_sub_le (α s) (α t) (α a))
    _ ≤ K * edist s t := by rw [← edist_dist]; exact hlip hs ht
  have hac_f : AbsolutelyContinuousOnInterval f a b := by
    rw [← uIcc_of_le hab] at hlip_f; exact hlip_f.absolutelyContinuousOnInterval
  have hγ_loc := IsLocalLipschitzCurveOn.of_lipschitzOnWith_withMetric h hlip
  have hae_le : ∀ᵐ t ∂(volume.restrict (Ioc a b)),
      ENNReal.ofReal (max (deriv f t) 0) ≤ ‖mfderiv 𝓘(ℝ, ℝ) I α t 1‖ₑ := by
    filter_upwards [ae_restrict_of_ae hac_f.boundedVariationOn.ae_differentiableAt_of_mem_uIcc,
      ae_mono (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
        hγ_loc.ae_mdifferentiableAt_Icc,
      ae_restrict_mem measurableSet_Ioc] with t hf_diff hγ_md ht
    have hd := deriv_dist_le_norm_curveVelocity α a t
      ((WithMetric.hasMFDerivAt_toWithMetric (γ t)).mdifferentiableAt.comp t hγ_md)
      (hf_diff (uIoc_subset_uIcc (uIoc_of_le hab ▸ ht)))
    have hvel : ‖mfderiv 𝓘(ℝ, ℝ) I α t 1‖ₑ = ENNReal.ofReal ‖curveVelocity I α t‖ :=
      (congrArg (‖·‖ₑ) (curveVelocity_apply (I := I)).symm).trans (ofReal_norm _).symm
    rw [hvel]; exact ENNReal.ofReal_le_ofReal (max_le hd (norm_nonneg _))
  have hint_max : IntegrableOn (fun t ↦ max (deriv f t) 0) (Ioc a b) volume := by
    have h1 := hac_f.intervalIntegrable_deriv.1
    rw [show (fun t ↦ max (deriv f t) 0) = fun t ↦ (deriv f t + |deriv f t|) / 2 from
      funext fun t ↦ (le_total 0 (deriv f t)).elim
        (fun h0 ↦ by simp [h0, abs_of_nonneg h0])
        (fun h0 ↦ by rw [max_eq_right h0, abs_of_nonpos h0]; ring)]
    exact (h1.add h1.abs).div_const 2
  have hle_int : dist (α a) (α b) ≤ ∫ t in Ioc a b, max (deriv f t) 0 := by
    rw [show dist (α a) (α b) = ∫ t in Ioc a b, deriv f t by
      rw [← intervalIntegral.integral_of_le hab, hac_f.integral_deriv_eq_sub]; simp [f]]
    exact setIntegral_mono_ae_restrict hac_f.intervalIntegrable_deriv.1 hint_max
      (Filter.Eventually.of_forall fun _ ↦ le_max_left _ _)
  calc edist (α a) (α b) = ENNReal.ofReal (dist (α a) (α b)) := edist_dist _ _
    _ ≤ ENNReal.ofReal (∫ t in Ioc a b, max (deriv f t) 0) := ENNReal.ofReal_le_ofReal hle_int
    _ = ∫⁻ t in Ioc a b, ENNReal.ofReal (max (deriv f t) 0) :=
        MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_max
          (Filter.Eventually.of_forall fun _ ↦ le_max_right _ _)
    _ ≤ ∫⁻ t in Ioc a b, ‖mfderiv 𝓘(ℝ, ℝ) I α t 1‖ₑ := lintegral_mono_ae hae_le
    _ = pathELength I α a b := by
        rw [pathELength_eq_lintegral_mfderiv_Icc, ← restrict_Ioc_eq_restrict_Icc]

/-- The real-valued Riemannian distance between the endpoints of a curve that is Lipschitz on
`[a, b]` is bounded above by `(pathELength ...).toReal`. -/
theorem dist_le_toReal_pathELength_of_lipschitzOnWith [T2Space X] [PreconnectedSpace X]
    (h : ContMDiffRiemannianMetric I ∞ E (fun x : X ↦ TangentSpace I x))
    {γ : ℝ → X} {a b : ℝ} (hab : a ≤ b) {K : ℝ≥0} (hlip :
      let _ := MetricSpace.ofRiemannianMetric I (WithMetric h)
      LipschitzOnWith K (WithMetric.toWithMetric h ∘ γ) (Icc a b)) :
    let _ := MetricSpace.ofRiemannianMetric I (WithMetric h)
    dist (WithMetric.toWithMetric h (γ a)) (WithMetric.toWithMetric h (γ b)) ≤
      (pathELength I (WithMetric.toWithMetric h ∘ γ) a b).toReal := by
  let _ := MetricSpace.ofRiemannianMetric I (WithMetric h)
  have h1 := ENNReal.toReal_mono (pathELength_ne_top_of_lipschitzOnWith h hlip)
    (edist_le_pathELength_of_lipschitzOnWith h hab hlip)
  rwa [edist_dist, ENNReal.toReal_ofReal dist_nonneg] at h1

private theorem wick_piece_ineq {n : ℕ}
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} (hg : IsLorentzianMetric n g)
    {τ_or : TimeOrientation g} {τ : X → ℝ} (hτ : IsTemporalFunction τ_or τ)
    {γ : ℝ → X} {u v : ℝ} (hγ : IsLocalLipschitzCurveOn I γ (Icc u v)) (huv : u < v)
    (hcausal : ∀ᵐ t ∂(volume.restrict (Icc u v)),
      g (γ t) (curveVelocity I γ t) (curveVelocity I γ t) ≤ 0)
    (hsgn : (∀ᵐ t ∂(volume.restrict (Ioc u v)), 0 ≤ deriv (τ ∘ γ) t) ∨
      (∀ᵐ t ∂(volume.restrict (Ioc u v)), deriv (τ ∘ γ) t ≤ 0))
    (hnull : nullELength τ γ u v = ENNReal.ofReal |τ (γ v) - τ (γ u)|) :
    let g_W := wickMetric hg hτ
    nullELength τ γ u v ≤ pathELength I (WithMetric.toWithMetric g_W ∘ γ) u v ∧
      pathELength I (WithMetric.toWithMetric g_W ∘ γ) u v ≤
        ENNReal.ofReal (Real.sqrt 2) * nullELength τ γ u v := by
  let g_W := wickMetric hg hτ
  have hτ_one : ContMDiff I 𝓘(ℝ, ℝ) 1 τ := hτ.contMDiff.of_le (by simp)
  have hac := hγ.absolutelyContinuousOnInterval_comp huv.le hτ_one
  have hint : IntegrableOn (deriv (τ ∘ γ)) (Ioc u v) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le huv.le).mp hac.intervalIntegrable_deriv
  have hftc : ∫ t in Ioc u v, deriv (τ ∘ γ) t = τ (γ v) - τ (γ u) := by
    rw [← intervalIntegral.integral_of_le huv.le, hac.integral_deriv_eq_sub]; rfl
  have hnull_int :
      nullELength τ γ u v = ∫⁻ t in Ioc u v, ENNReal.ofReal |deriv (τ ∘ γ) t| := by
    rw [hnull]; rcases hsgn with hpos | hneg
    · have h0 : 0 ≤ τ (γ v) - τ (γ u) := hftc ▸ integral_nonneg_of_ae hpos
      rw [abs_of_nonneg h0, ← hftc, MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint hpos]
      exact lintegral_congr_ae (hpos.mono fun t ht ↦ by simp only [abs_of_nonneg ht])
    · have h0 : τ (γ v) - τ (γ u) ≤ 0 := hftc ▸ integral_nonpos_of_ae hneg
      have hneg' : ∀ᵐ t ∂(volume.restrict (Ioc u v)), 0 ≤ (-deriv (τ ∘ γ)) t :=
        hneg.mono fun _ ht ↦ neg_nonneg.mpr ht
      have hneg_int : ∫ t in Ioc u v, (-deriv (τ ∘ γ)) t = -(τ (γ v) - τ (γ u)) := by
        rw [Pi.neg_def, integral_neg, hftc]
      rw [abs_of_nonpos h0, ← hneg_int, MeasureTheory.ofReal_integral_eq_lintegral_ofReal
        hint.neg hneg']
      exact lintegral_congr_ae (hneg.mono fun t ht ↦ by simp only [Pi.neg_apply, abs_of_nonpos ht])
  have hae_pt : ∀ᵐ t ∂(volume.restrict (Ioc u v)),
      ENNReal.ofReal |deriv (τ ∘ γ) t| ≤
        ‖mfderiv 𝓘(ℝ, ℝ) I (WithMetric.toWithMetric g_W ∘ γ) t 1‖ₑ ∧
      ‖mfderiv 𝓘(ℝ, ℝ) I (WithMetric.toWithMetric g_W ∘ γ) t 1‖ₑ ≤
        ENNReal.ofReal (Real.sqrt 2) * ENNReal.ofReal |deriv (τ ∘ γ) t| := by
    filter_upwards [ae_mono (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
        hγ.ae_mdifferentiableAt_Icc,
      ae_mono (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
        (hγ.ae_hasDerivAt_comp hτ_one),
      ae_mono (Measure.restrict_mono Ioc_subset_Icc_self le_rfl) hcausal] with t hmd hderiv hc
    have hnorm : ‖mfderiv 𝓘(ℝ, ℝ) I (WithMetric.toWithMetric g_W ∘ γ) t 1‖ₑ = ENNReal.ofReal
        (Real.sqrt (g_W.inner (γ t) (curveVelocity I γ t) (curveVelocity I γ t))) := by
      have hm : mfderiv 𝓘(ℝ, ℝ) I (WithMetric.toWithMetric g_W ∘ γ) t 1 =
          mfderiv I I (WithMetric.toWithMetric g_W) (γ t) (curveVelocity I γ t) := by
        rw [mfderiv_comp t (WithMetric.hasMFDerivAt_toWithMetric (γ t)).mdifferentiableAt hmd,
          ContinuousLinearMap.comp_apply, curveVelocity_apply]; rfl
      rw [← ofReal_norm, norm_eq_sqrt_real_inner, WithMetric.inner_def (g := g_W), hm]
      dsimp only [Function.comp_apply]; rw [WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric]
    rw [hderiv.deriv, hnorm, ← ENNReal.ofReal_mul (Real.sqrt_nonneg 2)]
    exact ⟨ENNReal.ofReal_le_ofReal (abs_mvfderiv_le_wick_norm hg hτ (γ t) _),
      ENNReal.ofReal_le_ofReal (wick_norm_le_sqrt_two_mul_abs_mvfderiv hg hτ hc)⟩
  rw [hnull_int]
  simp only [pathELength_eq_lintegral_mfderiv_Icc, ← restrict_Ioc_eq_restrict_Icc]
  refine ⟨lintegral_mono_ae (hae_pt.mono fun _ h ↦ h.1),
    (lintegral_mono_ae (hae_pt.mono fun _ h ↦ h.2)).trans_eq ?_⟩
  rw [MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

private theorem wick_pathELength_both {n : ℕ}
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} (hg : IsLorentzianMetric n g)
    {τ_or : TimeOrientation g} {τ : X → ℝ} (hτ : IsTemporalFunction τ_or τ)
    {β : ℝ → X} {a b : ℝ} (hβ : IsLipPiecewiseCausalCurveOn τ_or β a b) :
    nullELength τ β a b ≤ pathELength I (WithMetric.toWithMetric (wickMetric hg hτ) ∘ β) a b ∧
      pathELength I (WithMetric.toWithMetric (wickMetric hg hτ) ∘ β) a b ≤
        ENNReal.ofReal (Real.sqrt 2) * nullELength τ β a b := by
  have htf := IsTemporalFunction.isTimeFunction hg hτ
  have hτ_one : ContMDiff I 𝓘(ℝ, ℝ) 1 τ := hτ.contMDiff.of_le (by simp)
  refine hβ.induction_on (P := fun u v ↦
      nullELength τ β u v ≤ pathELength I (WithMetric.toWithMetric (wickMetric hg hτ) ∘ β) u v ∧
      pathELength I (WithMetric.toWithMetric (wickMetric hg hτ) ∘ β) u v ≤
        ENNReal.ofReal (Real.sqrt 2) * nullELength τ β u v) ?_ ?_
  · rintro u v (hf | hp)
    · obtain ⟨huv, hloc, hae⟩ := (isLipFutureCausalCurveOn_iff _ _ _ _).mp hf
      refine wick_piece_ineq hg hτ hloc huv
        (hae.mono fun _ h ↦ ((isFutureCausalVector_iff _ _ _).mp h.2).1) (Or.inl ?_)
        (nullELength_eq_ofReal_abs_sub_of_isLipFutureCausalCurveOn htf hf)
      filter_upwards [ae_mono (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
        (hloc.ae_hasDerivAt_comp hτ_one),
        ae_mono (Measure.restrict_mono Ioc_subset_Icc_self le_rfl) hae] with t hd ⟨_, hfc⟩
      rw [hd.deriv]; exact (hτ.mvfderiv_pos_of_isFutureCausalVector hg hfc).le
    · obtain ⟨huv, hloc, hae⟩ := (isLipPastCausalCurveOn_iff _ _ _ _).mp hp
      refine wick_piece_ineq hg hτ hloc huv (hae.mono fun t h ↦ by
          have hc := ((isFutureCausalVector_iff _ _ _).mp h.2).1
          simpa only [map_neg, neg_apply, neg_neg] using hc)
        (Or.inr ?_) (nullELength_eq_ofReal_abs_sub_of_isLipPastCausalCurveOn htf hp)
      filter_upwards [ae_mono (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
        (hloc.ae_hasDerivAt_comp hτ_one),
        ae_mono (Measure.restrict_mono Ioc_subset_Icc_self le_rfl) hae] with t hd ⟨_, hfc⟩
      have hp' := hτ.mvfderiv_pos_of_isFutureCausalVector hg hfc
      change 0 < mvfderiv I τ (β t) (-curveVelocity I β t) at hp'; rw [map_neg] at hp'
      have hd' : deriv (τ ∘ β) t = mvfderiv I τ (β t) (curveVelocity I β t) := hd.deriv; linarith
  · intro u v w huv hvw hu hv
    rw [← nullELength_add_of_mem_Icc τ β huv.le hvw.le, mul_add,
      ← pathELength_add huv.le hvw.le]
    exact ⟨add_le_add hu.1 hv.1, add_le_add hu.2 hv.2⟩

/-- **Wick-metric length lower bound (`lem:wick`, part 1)**. -/
theorem nullELength_le_wick_pathELength {n : ℕ}
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} (hg : IsLorentzianMetric n g)
    {τ_or : TimeOrientation g} {τ : X → ℝ} (hτ : IsTemporalFunction τ_or τ)
    {β : ℝ → X} {a b : ℝ} (hβ : IsLipPiecewiseCausalCurveOn τ_or β a b) :
    nullELength τ β a b ≤ pathELength I (WithMetric.toWithMetric (wickMetric hg hτ) ∘ β) a b :=
  (wick_pathELength_both hg hτ hβ).1

/-- **Wick-metric length upper bound (`lem:wick`, part 2)**. -/
theorem wick_pathELength_le_sqrt_two_mul_nullELength {n : ℕ}
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} (hg : IsLorentzianMetric n g)
    {τ_or : TimeOrientation g} {τ : X → ℝ} (hτ : IsTemporalFunction τ_or τ)
    {β : ℝ → X} {a b : ℝ} (hβ : IsLipPiecewiseCausalCurveOn τ_or β a b) :
    pathELength I (WithMetric.toWithMetric (wickMetric hg hτ) ∘ β) a b ≤
      ENNReal.ofReal (Real.sqrt 2) * nullELength τ β a b :=
  (wick_pathELength_both hg hτ hβ).2

/-- Real-valued Wick-metric length lower bound (`lem:wick`, part 1). -/
theorem nullLength_le_wick_pathELength {n : ℕ}
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} (hg : IsLorentzianMetric n g)
    {τ_or : TimeOrientation g} {τ : X → ℝ} (hτ : IsTemporalFunction τ_or τ)
    {β : ℝ → X} {a b : ℝ} (hβ : IsLipPiecewiseCausalCurveOn τ_or β a b) :
    nullLength τ β a b ≤
      (pathELength I (WithMetric.toWithMetric (wickMetric hg hτ) ∘ β) a b).toReal :=
  ENNReal.toReal_mono (ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (nullELength_ne_top_of_isLipPiecewiseCausalCurveOn
      (IsTemporalFunction.isTimeFunction hg hτ) hβ))
    (wick_pathELength_le_sqrt_two_mul_nullELength hg hτ hβ))
    (nullELength_le_wick_pathELength hg hτ hβ)

/-- Real-valued Wick-metric length upper bound (`lem:wick`, part 2). -/
theorem wick_pathELength_le_sqrt_two_mul_nullLength {n : ℕ}
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} (hg : IsLorentzianMetric n g)
    {τ_or : TimeOrientation g} {τ : X → ℝ} (hτ : IsTemporalFunction τ_or τ)
    {β : ℝ → X} {a b : ℝ} (hβ : IsLipPiecewiseCausalCurveOn τ_or β a b) :
    (pathELength I (WithMetric.toWithMetric (wickMetric hg hτ) ∘ β) a b).toReal ≤
      Real.sqrt 2 * nullLength τ β a b := by
  have hne := nullELength_ne_top_of_isLipPiecewiseCausalCurveOn
    (IsTemporalFunction.isTimeFunction hg hτ) hβ
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hne)
    (wick_pathELength_le_sqrt_two_mul_nullELength hg hτ hβ)
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.sqrt_nonneg 2)] at h

/-- **Wick-metric distance comparison (`lem:wick`)**: `d_{g_W}(p, q) ≤ √2 · d̂_τ(p, q)` in
`ℝ≥0∞`. -/
theorem riemannianEDist_wickMetric_le_sqrt_two_mul_nullEDist
    [T2Space X] [PreconnectedSpace X] {n : ℕ}
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} (hg : IsLorentzianMetric n g)
    {τ_or : TimeOrientation g} {τ : X → ℝ} (hτ : IsTemporalFunction τ_or τ) (p q : X) :
    riemannianEDist I (WithMetric.toWithMetric (wickMetric hg hτ) p)
      (WithMetric.toWithMetric (wickMetric hg hτ) q) ≤
      ENNReal.ofReal (Real.sqrt 2) * nullEDist τ_or τ p q := by
  let g_W := wickMetric hg hτ; let _ := MetricSpace.ofRiemannianMetric I (WithMetric g_W)
  by_cases hpq : p = q; · subst hpq; rw [riemannianEDist_self]; simp
  have hc_ne : ENNReal.ofReal (Real.sqrt 2) ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hdiv : riemannianEDist I (WithMetric.toWithMetric g_W p) (WithMetric.toWithMetric g_W q) /
      ENNReal.ofReal (Real.sqrt 2) ≤ nullEDist τ_or τ p q := by
    rw [nullEDist_eq_iInf_of_ne τ_or τ hpq]
    refine le_iInf fun β ↦ le_iInf fun a ↦ le_iInf fun b ↦ le_iInf fun hβ ↦
      le_iInf fun ha ↦ le_iInf fun hb ↦ ENNReal.div_le_of_le_mul' ?_
    obtain ⟨K, hlip⟩ := hβ.isLocalLipschitzCurveOn.lipschitzOnWith_withMetric g_W
    rw [← ha, ← hb, ← IsRiemannianManifold.out (I := I)]
    exact (edist_le_pathELength_of_lipschitzOnWith g_W hβ.lt.le hlip).trans
      (wick_pathELength_le_sqrt_two_mul_nullELength hg hτ hβ)
  calc riemannianEDist I (WithMetric.toWithMetric g_W p) (WithMetric.toWithMetric g_W q)
      = ENNReal.ofReal (Real.sqrt 2) * (riemannianEDist I (WithMetric.toWithMetric g_W p)
          (WithMetric.toWithMetric g_W q) / ENNReal.ofReal (Real.sqrt 2)) :=
        (ENNReal.mul_div_cancel hc_ne ENNReal.ofReal_ne_top).symm
    _ ≤ ENNReal.ofReal (Real.sqrt 2) * nullEDist τ_or τ p q := by gcongr

/-- **Wick-metric distance comparison (`lem:wick`)**:
`d_{g_W}(p, q) ≤ √2 · d̂_τ(p, q)` in `ℝ`. -/
theorem dist_wickMetric_le_sqrt_two_mul_nullDist [T2Space X] [PreconnectedSpace X] {n : ℕ}
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} (hg : IsLorentzianMetric n g)
    {τ_or : TimeOrientation g} {τ : X → ℝ} (hτ : IsTemporalFunction τ_or τ) (p q : X) :
    let _ := MetricSpace.ofRiemannianMetric I (WithMetric (wickMetric hg hτ))
    dist (WithMetric.toWithMetric (wickMetric hg hτ) p)
      (WithMetric.toWithMetric (wickMetric hg hτ) q) ≤ Real.sqrt 2 * nullDist τ_or τ p q := by
  let g_W := wickMetric hg hτ; let _ := MetricSpace.ofRiemannianMetric I (WithMetric g_W)
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (nullEDist_ne_top τ_or τ (IsTemporalFunction.isTimeFunction hg hτ) p q))
    (riemannianEDist_wickMetric_le_sqrt_two_mul_nullEDist hg hτ p q)
  rwa [← IsRiemannianManifold.out (I := I), edist_dist, ENNReal.toReal_ofReal dist_nonneg,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.sqrt_nonneg 2)] at h

/-- **`[SoVe, Cor. 4.16]` (anti-Lipschitz part)**: every smooth temporal function is locally
anti-Lipschitz with respect to any smooth Riemannian metric `h`. -/
theorem IsTemporalFunction.isLocallyAntiLipschitzTimeFunction
    [T2Space X] [PreconnectedSpace X] {n : ℕ}
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} (hg : IsLorentzianMetric n g)
    {τ_or : TimeOrientation g} {τ : X → ℝ} (hτ : IsTemporalFunction τ_or τ)
    (h : ContMDiffRiemannianMetric I ∞ E (fun x : X ↦ TangentSpace I x)) :
    IsLocallyAntiLipschitzTimeFunction τ_or h τ := by
  let g_W := wickMetric hg hτ; let _ := MetricSpace.ofRiemannianMetric I (WithMetric g_W)
  have htf := IsTemporalFunction.isTimeFunction hg hτ
  refine IsLocallyAntiLipschitzTimeFunction.of_riemannianMetric g_W h <|
    (isLocallyAntiLipschitzTimeFunction_iff τ_or g_W τ).mpr ⟨htf, fun _ ↦ ⟨univ, Filter.univ_mem,
      Real.sqrt 2, by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num),
      fun p _ q _ hpq ↦ ?_⟩⟩
  have h1 := dist_wickMetric_le_sqrt_two_mul_nullDist hg hτ p q
  rw [nullDist_eq_sub_of_lipCausalLe htf hpq] at h1
  rwa [one_div, inv_mul_le_iff₀ (Real.sqrt_pos.mpr two_pos)]

/-- Every smooth temporal function is locally causally Lipschitz with respect to any smooth
Riemannian metric `h`. -/
theorem IsTemporalFunction.isLocallyLipCausalTimeFunction
    [T2Space X] [PreconnectedSpace X] {n : ℕ}
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} (hg : IsLorentzianMetric n g)
    {τ_or : TimeOrientation g} {τ : X → ℝ} (hτ : IsTemporalFunction τ_or τ)
    (h : ContMDiffRiemannianMetric I ∞ E (fun x : X ↦ TangentSpace I x)) :
    IsLocallyLipCausalTimeFunction τ_or h τ := by
  let g_W := wickMetric hg hτ; let _ := MetricSpace.ofRiemannianMetric I (WithMetric g_W)
  have hbound (x : WithMetric g_W) (v : TangentSpace I x) :
      ‖mvfderiv I (τ ∘ WithMetric.ofWithMetric) x v‖ₑ ≤ (1 : ℝ≥0) * ‖v‖ₑ := by
    rw [WithMetric.mvfderiv_comp_ofWithMetric_apply, ENNReal.coe_one, one_mul,
      Real.eNorm_eq_ofReal_abs, ← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal
      ((abs_mvfderiv_le_wick_norm hg hτ x.ofWithMetric _).trans_eq ?_)
    rw [norm_eq_sqrt_real_inner, WithMetric.inner_def (g := g_W) x v v]
  refine IsLocallyLipCausalTimeFunction.of_riemannianMetric g_W h <|
    (isLocallyLipCausalTimeFunction_iff τ_or g_W τ).mpr
      ⟨IsTemporalFunction.isTimeFunction hg hτ,
        fun _ ↦ ⟨univ, Filter.univ_mem, 1, le_rfl, fun p _ q _ _ ↦ ?_⟩⟩
  have hed := TauCeti.Manifold.edist_le_mul_riemannianEDist
    ((hτ.contMDiff.comp WithMetric.contMDiff_ofWithMetric).of_le (by simp))
    one_ne_zero hbound (WithMetric.toWithMetric g_W p) (WithMetric.toWithMetric g_W q)
  rw [ENNReal.coe_one, one_mul, ← IsRiemannianManifold.out (I := I), edist_dist, edist_dist,
    Real.dist_eq] at hed
  have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top hed
  rw [ENNReal.toReal_ofReal (abs_nonneg _), ENNReal.toReal_ofReal dist_nonneg] at hle
  dsimp only [Function.comp_apply, WithMetric.ofWithMetric_toWithMetric] at hle
  rw [abs_sub_comm] at hle; exact (le_abs_self _).trans (by simpa only [one_mul] using hle)

/-- **`[SoVe, Cor. 4.16]`**: every smooth temporal function on a preconnected Hausdorff
finite-dimensional boundaryless Lorentzian manifold is admissible with respect to every smooth
Riemannian metric `h`. -/
theorem IsTemporalFunction.isAdmissibleTimeFunction
    [T2Space X] [PreconnectedSpace X] {n : ℕ}
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} (hg : IsLorentzianMetric n g)
    {τ_or : TimeOrientation g} {τ : X → ℝ} (hτ : IsTemporalFunction τ_or τ)
    (h : ContMDiffRiemannianMetric I ∞ E (fun x : X ↦ TangentSpace I x)) :
    IsAdmissibleTimeFunction τ_or h τ :=
  (isAdmissibleTimeFunction_iff τ_or h τ).mpr
    ⟨hτ.isLocallyAntiLipschitzTimeFunction hg h, hτ.isLocallyLipCausalTimeFunction hg h⟩

end WickComparison

/-! ### 2. Non-Vacuity Witnesses -/

section Witnesses

/-- Causal relation on `2`-dimensional Minkowski space `ℝ × ℝ` (`dx² - dt²`, `∂_t`). -/
theorem lipCausalLe_minkowski2_iff (p q : ℝ × ℝ) :
    LipCausalLe minkowskiTimeOrientation2 p q ↔ |q.1 - p.1| ≤ q.2 - p.2 := by
  rw [lipCausalLe_iff]; refine ⟨?_, fun hle ↦ ?_⟩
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
    have hae : ∀ᵐ t ∂(volume.restrict (Ioc a b)),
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
    exact setIntegral_mono_ae_restrict hac₁.intervalIntegrable_deriv.norm.1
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

/-- **Positive witness**: `τ(x, t) = t` on `2`-dimensional Minkowski space is a Cauchy time
function. -/
theorem minkowski_snd_isCauchyTimeFunction :
    IsCauchyTimeFunction minkowskiTimeOrientation2 (Prod.snd : ℝ × ℝ → ℝ) := by
  obtain ⟨hτ, -, -⟩ := minkowski_snd_steepTemporal_and_wickMetric
  have htf := IsTemporalFunction.isTimeFunction isLorentzianMetric_minkowskiMetric2
    hτ.isTemporalFunction
  refine (isCauchyTimeFunction_iff_tendsto htf).mpr fun γ hγ ↦ ?_
  rw [isInextendibleLipFutureCausalCurve_iff] at hγ
  have hle_fst {a b : ℝ} (hab : a ≤ b) : |(γ b).1 - (γ a).1| ≤ (γ b).2 - (γ a).2 :=
    (lipCausalLe_minkowski2_iff _ _).mp <| hab.eq_or_lt.elim (· ▸ .refl _ _) fun h ↦
      (lipCausalLe_iff _ _ _).mpr (Or.inr ⟨γ, a, b, hγ.1 a b h, rfl, rfl⟩)
  have hmono : Monotone (Prod.snd ∘ γ) := fun a b hab ↦ by
    change (γ a).2 ≤ (γ b).2; linarith [(abs_nonneg ((γ b).1 - (γ a).1)).trans (hle_fst hab)]
  have hlim (f : ℝ → ℝ × ℝ) (hf_m : Monotone (Prod.snd ∘ f))
      (hf_l : ∀ a b, a ≤ b → |(f b).1 - (f a).1| ≤ (f b).2 - (f a).2)
      (hbdd : BddAbove (range (Prod.snd ∘ f))) : ∃ p : ℝ × ℝ, Tendsto f atTop (𝓝 p) := by
    have hL₂ : Tendsto (fun t ↦ (f t).2) atTop (𝓝 (⨆ t, (f t).2)) :=
      tendsto_atTop_ciSup hf_m hbdd
    have hcau : Cauchy (atTop.map (fun t ↦ (f t).1)) := Metric.cauchy_iff.mpr
      ⟨Filter.map_neBot, fun ε hε ↦ ?_⟩
    · obtain ⟨L₁, hL₁⟩ := CompleteSpace.complete hcau
      exact ⟨(L₁, ⨆ t, (f t).2), Filter.Tendsto.prodMk_nhds hL₁ hL₂⟩
    · obtain ⟨T, hT⟩ :=
        Filter.eventually_atTop.mp (Metric.tendsto_nhds.mp hL₂ (ε / 2) (half_pos hε))
      refine ⟨(fun t ↦ (f t).1) '' Ici T, Filter.image_mem_map (mem_atTop T), ?_⟩
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩; rw [Real.dist_eq]
      have h1 := abs_lt.mp (hT a ha); have h2 := abs_lt.mp (hT b hb)
      rcases le_total a b with hab | hba
      · rw [abs_sub_comm]; have h3 := hf_l a b hab; linarith
      · have h3 := hf_l b a hba; linarith
  refine ⟨?_, ?_⟩
  · by_contra hnt; rw [tendsto_atTop_atTop] at hnt; push Not at hnt; obtain ⟨B, hB⟩ := hnt
    exact hγ.2.1 <| hlim γ hmono (fun _ _ hab ↦ hle_fst hab) ⟨B, by
      rintro _ ⟨t, rfl⟩; obtain ⟨a, hat, haB⟩ := hB t; exact ((hmono hat).trans_lt haB).le⟩
  · by_contra hnb; rw [tendsto_atBot_atBot] at hnb; push Not at hnb; obtain ⟨B, hB⟩ := hnb
    let g' : ℝ → ℝ × ℝ := fun t ↦ ((γ (-t)).1, -(γ (-t)).2)
    have hbdd' : BddAbove (range (Prod.snd ∘ g')) := ⟨-B, by
      rintro _ ⟨t, rfl⟩; obtain ⟨a, hat, haB⟩ := hB (-t)
      dsimp only [Function.comp_apply] at haB
      have ha' : (γ a).2 ≤ (γ (-t)).2 := hmono hat; dsimp [g']; linarith⟩
    obtain ⟨p, hp⟩ := hlim g' (fun _ _ hab ↦ neg_le_neg (hmono (neg_le_neg hab)))
      (fun a b hab ↦ by
        dsimp [g']; rw [abs_sub_comm]
        exact (hle_fst (neg_le_neg hab)).trans_eq (by ring)) hbdd'
    exact hγ.2.2 ⟨(p.1, -p.2), by
      have hp' := hp.comp tendsto_neg_atBot_atTop
      simpa [g', Function.comp_def] using (continuous_fst.continuousAt.tendsto.comp hp').prodMk_nhds
        (continuous_snd.neg.continuousAt.tendsto.comp hp')⟩

/-- **Positive witness**: `τ(x, t) = t` on `2`-dimensional Minkowski space is an admissible time
function for every smooth Riemannian metric `h`. -/
theorem minkowski_snd_isAdmissibleTimeFunction
    (h : ContMDiffRiemannianMetric 𝓘(ℝ, ℝ × ℝ) ∞ (ℝ × ℝ)
      (fun x : ℝ × ℝ ↦ TangentSpace 𝓘(ℝ, ℝ × ℝ) x)) :
    IsAdmissibleTimeFunction minkowskiTimeOrientation2 h (Prod.snd : ℝ × ℝ → ℝ) :=
  let ⟨hτ, _, _⟩ := minkowski_snd_steepTemporal_and_wickMetric
  hτ.isTemporalFunction.isAdmissibleTimeFunction isLorentzianMetric_minkowskiMetric2 h

/-- **Positive witness**: null distance with respect to `τ(x, t) = t` on `2`-dimensional
Minkowski space bounds `|t_q - t_p|`. -/
theorem minkowski_snd_abs_sub_le_nullDist (p q : ℝ × ℝ) :
    |q.2 - p.2| ≤ nullDist minkowskiTimeOrientation2 (Prod.snd : ℝ × ℝ → ℝ) p q :=
  abs_sub_le_nullDist minkowskiTimeOrientation2 Prod.snd
    minkowski_snd_isCauchyTimeFunction.isTimeFunction p q

/-- **Negative witness**: the constant zero function is not a time function on `2`-dimensional
Minkowski space. -/
theorem minkowski_zero_not_isTimeFunction :
    ¬ IsTimeFunction minkowskiTimeOrientation2 (fun _ : ℝ × ℝ ↦ (0 : ℝ)) := by
  intro hzero
  have hle : LipCausalLe minkowskiTimeOrientation2 ((0 : ℝ), (0 : ℝ)) ((0 : ℝ), (1 : ℝ)) :=
    (lipCausalLe_minkowski2_iff _ _).mpr (by norm_num)
  exact (lt_self_iff_false (0 : ℝ)).mp (hzero.lt_of_lipCausalLe_ne hle (by simp))

end Witnesses

end TauCeti.Manifold

end
