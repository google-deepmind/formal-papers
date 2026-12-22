/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Lorentzian.LipschitzCausal

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Geometry.Manifold.IntegralCurve.Maximal
import TauCeti.Geometry.Manifold.IntegralCurve.Regularity
import TauCeti.Geometry.Manifold.Riemannian.ArcLength
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Minimizing
import TauCeti.Geometry.Manifold.Riemannian.MetricBridge

/-!
# Future-Timelike Unit-Speed Integral Curve Extensions

This module constructs the `g_R`-normalized future-timelike unit vector field from a time
orientation `τ_or` and a smooth Riemannian metric `g_R` on a Lorentzian spacetime, and proves
that its maximal integral curves exist for all time when `WithMetric g_R` is complete and either
reach time `T > 0` inside an open relatively compact set `B` or exit `B` at some `t₁ ∈ (0, T]`.

## Main declarations

* `TauCeti.Manifold.exists_unitSpeed_futureTimelike_curve_of_complete`
* `TauCeti.Manifold.exists_unitSpeed_futureTimelike_curveOn_of_compact`

## References

* Annegret Burtscher, Leonardo García-Heveling, *Global Hyperbolicity through the Eyes of the
  Null Distance*, arXiv:2209.15610 (2022) (source licensed under CC BY 4.0).
-/

public section

open Bundle Filter MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Manifold NNReal Topology

noncomputable section

namespace TauCeti.Manifold

section FutureTimelikeExtension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]

private def unitTimeField {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    (τ_or : TimeOrientation g)
    (g_R : ContMDiffRiemannianMetric I ∞ E (fun x : X ↦ TangentSpace I x)) (x : X) :
    TangentSpace I x :=
  (Real.sqrt (g_R.inner x (τ_or.timeField x) (τ_or.timeField x)))⁻¹ • τ_or.timeField x

omit [FiniteDimensional ℝ E] in
private theorem contMDiff_unitTimeField {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    (τ_or : TimeOrientation g)
    (g_R : ContMDiffRiemannianMetric I ∞ E (fun x : X ↦ TangentSpace I x)) :
    ContMDiff I I.tangent ∞
      (fun x : X ↦ TotalSpace.mk' E x (unitTimeField τ_or g_R x)) := by
  have hsq : ContMDiff I 𝓘(ℝ, ℝ) ∞
      (fun x : X ↦ g_R.inner x (τ_or.timeField x) (τ_or.timeField x)) := by
    have hpair := g_R.contMDiff.clm_bundle_apply₂ τ_or.contMDiff τ_or.contMDiff
    exact fun x ↦ (contMDiffAt_totalSpace_iff.mp (hpair x)).2
  have hpos : ∀ x : X, 0 < g_R.inner x (τ_or.timeField x) (τ_or.timeField x) := fun x ↦
    g_R.pos x _ (τ_or.apply_ne_zero x)
  have hnorm : ContMDiff I 𝓘(ℝ, ℝ) ∞
      (fun x : X ↦ Real.sqrt (g_R.inner x (τ_or.timeField x) (τ_or.timeField x))) := fun x ↦
    (Real.contDiffAt_sqrt (hpos x).ne').contMDiffAt.comp x (hsq x)
  exact (hnorm.inv₀ fun x ↦ (Real.sqrt_pos.mpr (hpos x)).ne').smul_section τ_or.contMDiff

omit [FiniteDimensional ℝ E] in
private theorem unitTimeField_inner_self {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    (τ_or : TimeOrientation g)
    (g_R : ContMDiffRiemannianMetric I ∞ E (fun x : X ↦ TangentSpace I x)) (x : X) :
    g_R.inner x (unitTimeField τ_or g_R x) (unitTimeField τ_or g_R x) = 1 := by
  have hpos : 0 < g_R.inner x (τ_or.timeField x) (τ_or.timeField x) :=
    g_R.pos x _ (τ_or.apply_ne_zero x)
  simp only [unitTimeField, map_smul, smul_apply, smul_eq_mul]
  calc (Real.sqrt (g_R.inner x (τ_or.timeField x) (τ_or.timeField x)))⁻¹ *
        ((Real.sqrt (g_R.inner x (τ_or.timeField x) (τ_or.timeField x)))⁻¹ *
          g_R.inner x (τ_or.timeField x) (τ_or.timeField x))
      = ((Real.sqrt (g_R.inner x (τ_or.timeField x) (τ_or.timeField x))) ^ 2)⁻¹ *
          g_R.inner x (τ_or.timeField x) (τ_or.timeField x) := by ring
    _ = (g_R.inner x (τ_or.timeField x) (τ_or.timeField x))⁻¹ *
          g_R.inner x (τ_or.timeField x) (τ_or.timeField x) := by rw [Real.sq_sqrt hpos.le]
    _ = 1 := inv_mul_cancel₀ hpos.ne'

omit [FiniteDimensional ℝ E] in
private theorem isFutureTimelikeVector_unitTimeField
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} (τ_or : TimeOrientation g)
    (g_R : ContMDiffRiemannianMetric I ∞ E (fun x : X ↦ TangentSpace I x)) (x : X) :
    IsFutureTimelikeVector τ_or x (unitTimeField τ_or g_R x) :=
  (τ_or.isFutureTimelikeVector_self x).smul
    (inv_pos.mpr (Real.sqrt_pos.mpr (g_R.pos x _ (τ_or.apply_ne_zero x))))

omit [FiniteDimensional ℝ E] in
private theorem contMDiffOn_maximalIntegralCurve_of_contMDiff [T2Space X] [I.Boundaryless]
    {V : (x : X) → TangentSpace I x}
    (hV : ContMDiff I I.tangent ∞ (fun x : X ↦ TotalSpace.mk' E x (V x))) (q : X) :
    ContMDiffOn 𝓘(ℝ, ℝ) I ∞ (maximalIntegralCurve V q) (maximalIntegralCurveInterval V q) := by
  rw [contMDiffOn_infty]
  intro n
  let _ : IsManifold I (n + 1 : ℕ) X := IsManifold.of_le (n := ∞) (by simp)
  have hV₁ : ContMDiff I I.tangent 1 (fun x : X ↦ TotalSpace.mk' E x (V x)) :=
    hV.of_le (by simp)
  exact (contMDiffOn_succ_of_isMIntegralCurveOn n (isMIntegralCurveOn_maximalIntegralCurve hV₁)
    (fun _ _ ↦ BoundarylessManifold.isInteriorPoint)
    fun _ _ ↦ (hV.of_le (by simp)).contMDiffAt).of_le (by exact_mod_cast Nat.le_succ n)

private theorem norm_curveVelocity_withMetric_eq_one_of_isMIntegralCurveOn
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} (τ_or : TimeOrientation g)
    (g_R : ContMDiffRiemannianMetric I ∞ E (fun x : X ↦ TangentSpace I x))
    {γ : ℝ → X} {s : Set ℝ} (hs : IsOpen s)
    (hγ : IsMIntegralCurveOn γ (unitTimeField τ_or g_R) s) {t : ℝ} (ht : t ∈ s) :
    ‖curveVelocity I (WithMetric.toWithMetric g_R ∘ γ) t‖ = 1 := by
  have hhas_γ : HasMFDerivAt 𝓘(ℝ, ℝ) I γ t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (unitTimeField τ_or g_R (γ t))) :=
    (hγ t ht).hasMFDerivAt (hs.mem_nhds ht)
  have hhas_w := (WithMetric.hasMFDerivAt_toWithMetric (γ t) (g := g_R)).comp t hhas_γ
  have hvel_w : curveVelocity I (WithMetric.toWithMetric g_R ∘ γ) t =
      unitTimeField τ_or g_R (γ t) := by
    rw [← curveVelocityWithin_univ]
    refine curveVelocityWithin_eq_of_hasMFDerivWithinAt ?_ uniqueDiffWithinAt_univ
    exact hhas_w.hasMFDerivWithinAt.congr_mfderiv <| ContinuousLinearMap.ext fun z ↦ by
      change ContinuousLinearMap.id ℝ (TangentSpace I (γ t))
        ((1 : ℝ →L[ℝ] ℝ) z • unitTimeField τ_or g_R (γ t)) =
        (1 : ℝ →L[ℝ] ℝ) z • unitTimeField τ_or g_R (γ t)
      rfl
  have hsq : ‖curveVelocity I (WithMetric.toWithMetric g_R ∘ γ) t‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, WithMetric.inner_def, WithMetric.mfderiv_ofWithMetric_apply]
    change g_R.inner (γ t) (curveVelocity I (WithMetric.toWithMetric g_R ∘ γ) t)
      (curveVelocity I (WithMetric.toWithMetric g_R ∘ γ) t) = 1
    rw [hvel_w]
    exact unitTimeField_inner_self τ_or g_R (γ t)
  nlinarith [norm_nonneg (curveVelocity I (WithMetric.toWithMetric g_R ∘ γ) t)]

omit [FiniteDimensional ℝ E] in
private theorem not_tendsto_atTop_of_unitTimeField_isMIntegralCurve
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} (τ_or : TimeOrientation g)
    (g_R : ContMDiffRiemannianMetric I ∞ E (fun x : X ↦ TangentSpace I x))
    {γ : ℝ → X} (hγ : IsMIntegralCurve γ (unitTimeField τ_or g_R)) :
    ¬ ∃ p : X, Tendsto γ atTop (𝓝 p) := by
  rintro ⟨p, hp⟩
  let V := unitTimeField τ_or g_R
  have hV : ContMDiff I I.tangent ∞ (fun x : X ↦ TotalSpace.mk' E x (V x)) :=
    contMDiff_unitTimeField τ_or g_R
  let e := trivializationAt E (fun y : X ↦ TangentSpace I y) p
  let ℓ : E →L[ℝ] ℝ := g_R.inner p (V p)
  have hℓ_self : ℓ (V p) = 1 := unitTimeField_inner_self τ_or g_R p
  let w : X → ℝ := fun x ↦ ℓ ((e (TotalSpace.mk' E x (V x))).2)
  have hw_contAt : ∀ x ∈ (chartAt H p).source, ContinuousAt w x := fun x hx ↦ by
    have hx_base : TotalSpace.mk' E x (V x) ∈ e.source := by
      rw [e.mem_source]
      exact TangentBundle.trivializationAt_baseSet (I := I) p ▸ hx
    have hV_at : ContinuousAt (fun y : X ↦ TotalSpace.mk' E y (V y)) x :=
      hV.continuous.continuousAt
    have he_at : ContinuousAt (fun z : TangentBundle I X ↦ (e z).2) (TotalSpace.mk' E x (V x)) :=
      continuousAt_snd.comp (e.continuousAt hx_base)
    have hcomp : ContinuousAt (fun y : X ↦ (e (TotalSpace.mk' E y (V y))).2) x :=
      ContinuousAt.comp (f := fun y : X ↦ TotalSpace.mk' E y (V y))
        (g := fun z : TangentBundle I X ↦ (e z).2) he_at hV_at
    exact ℓ.continuous.continuousAt.comp hcomp
  have hwp : w p = 1 := by
    change ℓ (e (TotalSpace.mk' E p (V p))).2 = 1
    rw [← Bundle.Trivialization.continuousLinearMapAt_apply_of_mem ℝ e
        (TangentBundle.trivializationAt_baseSet (I := I) p ▸ mem_chart_source H p) (V p),
      continuousLinearMapAt_trivializationAt_self, hℓ_self]
  have hev : ∀ᶠ x in 𝓝 p, x ∈ (chartAt H p).source ∧ 1 / 2 < w x :=
    Filter.Eventually.and (chart_source_mem_nhds H p)
      ((hw_contAt p (mem_chart_source H p)).eventually (Ioi_mem_nhds (by rw [hwp]; norm_num)))
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp (hp.eventually hev)
  let u : ℝ → ℝ := fun t ↦ ℓ (extChartAt I p (γ t))
  have hγ_cont : Continuous γ := continuous_iff_continuousAt.mpr fun t ↦ (hγ t).continuousAt
  have hu_deriv : ∀ t ≥ T₀, HasDerivAt u (w (γ t)) t := fun t ht ↦ by
    have hsrc_c : γ t ∈ (chartAt H p).source := (hT₀ t ht).1
    have hd_chart : HasDerivAt (extChartAt I p ∘ γ)
        (mfderiv I 𝓘(ℝ, E) (extChartAt I p) (γ t) (V (γ t))) t := by
      have hV_eq : curveVelocity I γ t = V (γ t) := by
        rw [← curveVelocityWithin_univ]
        exact curveVelocityWithin_eq_of_hasMFDerivWithinAt (hγ t).hasMFDerivWithinAt
          uniqueDiffWithinAt_univ
      rw [← hV_eq]
      exact TauCeti.Manifold.hasDerivAt_comp_curve (mdifferentiableAt_extChartAt (I := I) hsrc_c)
        (hasMFDerivAt_curveVelocity (hγ t).mdifferentiableAt)
    have hd_u : HasDerivAt u (ℓ (mfderiv I 𝓘(ℝ, E) (extChartAt I p) (γ t) (V (γ t)))) t :=
      ℓ.hasFDerivAt.comp_hasDerivAt t hd_chart
    have heq : mfderiv I 𝓘(ℝ, E) (extChartAt I p) (γ t) (V (γ t)) =
        (e (TotalSpace.mk' E (γ t) (V (γ t)))).2 := by
      have hbase : γ t ∈ e.baseSet := TangentBundle.trivializationAt_baseSet (I := I) p ▸ hsrc_c
      rw [← Bundle.Trivialization.continuousLinearMapAt_apply_of_mem ℝ e hbase (V (γ t)),
        TangentBundle.continuousLinearMapAt_trivializationAt hsrc_c]
      rfl
    simpa only [w, heq] using hd_u
  have hbound : ∀ n : ℕ, u T₀ + (n : ℝ) / 2 ≤ u (T₀ + n) := fun n ↦ by
    have hcont_w : ContinuousOn (fun t ↦ w (γ t)) (Icc T₀ (T₀ + n)) := fun t ht ↦
      ((hw_contAt (γ t) (hT₀ t ht.1).1).comp hγ_cont.continuousAt).continuousWithinAt
    have hint_w : IntervalIntegrable (fun t ↦ w (γ t)) volume T₀ (T₀ + n) :=
      hcont_w.intervalIntegrable_of_Icc (by linarith)
    have hint_half : IntervalIntegrable (fun _ : ℝ ↦ (1 / 2 : ℝ)) volume T₀ (T₀ + n) :=
      intervalIntegrable_const
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht ↦ hu_deriv t ((uIcc_of_le (by linarith : T₀ ≤ T₀ + n) ▸ ht).1)) hint_w
    have hle : (n : ℝ) / 2 ≤ ∫ t in T₀..(T₀ + n), w (γ t) := by
      calc (n : ℝ) / 2 = ∫ _ in T₀..(T₀ + n), (1 / 2 : ℝ) := by
            simp only [intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul]; ring
        _ ≤ ∫ t in T₀..(T₀ + n), w (γ t) :=
            intervalIntegral.integral_mono_on (by linarith) hint_half hint_w
              fun t ht ↦ (hT₀ t ht.1).2.le
    linarith
  have hu_tend : Tendsto (fun n : ℕ ↦ u (T₀ + n)) atTop (𝓝 (ℓ (extChartAt I p p))) :=
    (ℓ.continuous.continuousAt.comp (continuousAt_extChartAt p)).tendsto.comp
      (hp.comp (tendsto_atTop_add_const_left atTop T₀ tendsto_natCast_atTop_atTop))
  have htop : Tendsto (fun n : ℕ ↦ u T₀ + (n : ℝ) / 2) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦
      ⟨Nat.ceil (2 * max 0 (b - u T₀)), fun n hn ↦ by
        have : (2 * max 0 (b - u T₀)) ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast hn)
        linarith [le_max_right 0 (b - u T₀)]⟩
  exact not_tendsto_atTop_of_tendsto_nhds hu_tend (tendsto_atTop_mono hbound htop)

/-- On a spacetime equipped with a complete Riemannian metric `g_R`, through every point `q`
there passes a globally smooth unit-`g_R`-speed future-pointing timelike curve `γ : ℝ → X`
(`γ 0 = q`) that is `1`-Lipschitz on `[0, ∞)` into `WithMetric g_R`, has `pathELength`
`ENNReal.ofReal (t - s)` for `0 ≤ s ≤ t`, and does not converge as `t → +∞`. -/
theorem exists_unitSpeed_futureTimelike_curve_of_complete [T2Space X] [PreconnectedSpace X]
    [I.Boundaryless] {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    (τ_or : TimeOrientation g)
    (g_R : ContMDiffRiemannianMetric I ∞ E (fun x : X ↦ TangentSpace I x))
    (hcomp :
      let _ : MetricSpace (WithMetric g_R) := MetricSpace.ofRiemannianMetric I (WithMetric g_R);
      CompleteSpace (WithMetric g_R))
    (q : X) :
    ∃ γ : ℝ → X,
      γ 0 = q ∧ ContMDiff 𝓘(ℝ, ℝ) I ∞ γ ∧
      (∀ a b : ℝ, a < b → IsFutureCausalCurveOn τ_or γ a b) ∧
      (∀ a b : ℝ, a < b → IsLipFutureCausalCurveOn τ_or γ a b) ∧
      (let _ : MetricSpace (WithMetric g_R) := MetricSpace.ofRiemannianMetric I (WithMetric g_R);
        LipschitzOnWith 1 (WithMetric.toWithMetric g_R ∘ γ) (Ici 0)) ∧
      (∀ s t : ℝ, 0 ≤ s → s ≤ t →
        Manifold.pathELength I (WithMetric.toWithMetric g_R ∘ γ) s t = ENNReal.ofReal (t - s)) ∧
      ¬ ∃ p : X, Tendsto γ atTop (𝓝 p) := by
  let _ : MetricSpace (WithMetric g_R) := MetricSpace.ofRiemannianMetric I (WithMetric g_R)
  have _ : ProperSpace (WithMetric g_R) := properSpace_of_completeSpace I
  let V := unitTimeField τ_or g_R
  have hV : ContMDiff I I.tangent ∞ (fun x : X ↦ TotalSpace.mk' E x (V x)) :=
    contMDiff_unitTimeField τ_or g_R
  have hV₁ : ContMDiff I I.tangent 1 (fun x : X ↦ TotalSpace.mk' E x (V x)) :=
    hV.of_le (by simp)
  let J := maximalIntegralCurveInterval V q
  let γ := maximalIntegralCurve V q
  have h0J : (0 : ℝ) ∈ J := zero_mem_maximalIntegralCurveInterval hV₁.contMDiffAt
  have hγ_int : IsMIntegralCurveOn γ V J := isMIntegralCurveOn_maximalIntegralCurve hV₁
  have hγ_sm : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ J := contMDiffOn_maximalIntegralCurve_of_contMDiff hV q
  have hlip_interval : ∀ {s : Set ℝ}, s.OrdConnected → s ⊆ J →
      LipschitzOnWith 1 (WithMetric.toWithMetric g_R ∘ γ) s := fun hs hsub ↦
    IsRiemannianManifold.lipschitzOnWith_of_norm_curveVelocity_le hs
      (fun t ht ↦ ((WithMetric.contMDiff_toWithMetric (k := ∞) (γ t)).comp t
        (hγ_sm.contMDiffAt (isOpen_maximalIntegralCurveInterval.mem_nhds (hsub ht)))).of_le
          (by simp))
      (fun t ht ↦ by
        have h1 : ‖curveVelocity I (WithMetric.toWithMetric g_R ∘ γ) t‖ = 1 :=
          norm_curveVelocity_withMetric_eq_one_of_isMIntegralCurveOn τ_or g_R
            isOpen_maximalIntegralCurveInterval hγ_int (hsub ht)
        rw [h1]
        norm_num)
  have hnot_up : ¬ BddAbove J := fun hbdd ↦ by
    have hlub := isLUB_csSup ⟨0, h0J⟩ hbdd
    obtain ⟨_, _, hb0, _⟩ := exists_Ioo_subset_maximalIntegralCurveInterval_of_isLUB hlub
    let b := sSup J
    let K : Set X := WithMetric.ofWithMetric '' closedBall (WithMetric.toWithMetric g_R q) b
    have hK : IsCompact K :=
      (isCompact_closedBall (WithMetric.toWithMetric g_R q) b).image
        WithMetric.continuous_ofWithMetric
    obtain ⟨t, ht_oo, htK⟩ := (Filter.Eventually.and (Ioo_mem_nhdsLT hb0)
      (eventually_notMem_nhdsLT_maximalIntegralCurve hV₁ hlub hK)).exists
    obtain ⟨s, hsJ, hts, -⟩ := hlub.exists_between ht_oo.2
    have hIcc_sub : Icc 0 t ⊆ J := fun r hr ↦
      ordConnected_maximalIntegralCurveInterval.out h0J hsJ ⟨hr.1, hr.2.trans hts.le⟩
    have hlip_t := hlip_interval ordConnected_Icc hIcc_sub
    have hdist := hlip_t (left_mem_Icc.mpr ht_oo.1.le) (right_mem_Icc.mpr ht_oo.1.le)
    rw [edist_dist, edist_dist, Function.comp_apply, Function.comp_apply,
      show γ 0 = q from maximalIntegralCurve_zero, ENNReal.coe_one, one_mul, Real.dist_eq,
      zero_sub, abs_neg, abs_of_nonneg ht_oo.1.le, ENNReal.ofReal_le_ofReal_iff ht_oo.1.le,
      dist_comm] at hdist
    exact htK ⟨WithMetric.toWithMetric g_R (γ t), hdist.trans ht_oo.2.le, rfl⟩
  have hnot_low : ¬ BddBelow J := fun hbdd ↦ by
    have hglb := isGLB_csInf ⟨0, h0J⟩ hbdd
    obtain ⟨_, _, ha0, _⟩ := exists_Ioo_subset_maximalIntegralCurveInterval_of_isGLB hglb
    let a := sInf J
    let K : Set X := WithMetric.ofWithMetric '' closedBall (WithMetric.toWithMetric g_R q) (-a)
    have hK : IsCompact K :=
      (isCompact_closedBall (WithMetric.toWithMetric g_R q) (-a)).image
        WithMetric.continuous_ofWithMetric
    obtain ⟨t, ht_oo, htK⟩ := (Filter.Eventually.and (Ioo_mem_nhdsGT ha0)
      (eventually_notMem_nhdsGT_maximalIntegralCurve hV₁ hglb hK)).exists
    obtain ⟨s, hsJ, -, hst⟩ := hglb.exists_between ht_oo.1
    have hIcc_sub : Icc t 0 ⊆ J := fun r hr ↦
      ordConnected_maximalIntegralCurveInterval.out hsJ h0J ⟨hst.le.trans hr.1, hr.2⟩
    have hlip_t := hlip_interval ordConnected_Icc hIcc_sub
    have hdist := hlip_t (right_mem_Icc.mpr ht_oo.2.le) (left_mem_Icc.mpr ht_oo.2.le)
    rw [edist_dist, edist_dist, Function.comp_apply, Function.comp_apply,
      show γ 0 = q from maximalIntegralCurve_zero, ENNReal.coe_one, one_mul, Real.dist_eq,
      zero_sub, abs_of_pos (neg_pos.mpr ht_oo.2),
      ENNReal.ofReal_le_ofReal_iff (neg_pos.mpr ht_oo.2).le, dist_comm] at hdist
    exact htK ⟨WithMetric.toWithMetric g_R (γ t), hdist.trans (neg_le_neg ht_oo.1.le), rfl⟩
  have hJ_univ : J = univ :=
    maximalIntegralCurveInterval_eq_univ_of_not_bddAbove_not_bddBelow hnot_up hnot_low
  have hγ_global : IsMIntegralCurve γ V :=
    TauCeti.isMIntegralCurve_maximalIntegralCurve_of_eq_univ hV₁ hJ_univ
  have hγ_cont : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ := contMDiff_of_isMIntegralCurve hγ_global hV
  have hfc : ∀ a b : ℝ, a < b → IsFutureCausalCurveOn τ_or γ a b := fun a b hab ↦
    IsFutureCausalCurveOn.of_contMDiffOn hab hγ_cont.contMDiffOn fun t ht ↦ by
      have hvel : curveVelocityWithin I γ (Icc a b) t = V (γ t) := by
        have heq := curveVelocityWithin_subset (subset_univ (Icc a b)) (uniqueDiffOn_Icc hab t ht)
          (hγ_cont.mdifferentiable (by simp) t).mdifferentiableWithinAt
        rw [heq]
        exact curveVelocityWithin_eq_of_hasMFDerivWithinAt (hγ_global t).hasMFDerivWithinAt
          uniqueDiffWithinAt_univ
      rw [hvel]
      exact (isFutureTimelikeVector_unitTimeField τ_or g_R (γ t)).isFutureCausalVector
  refine ⟨γ, maximalIntegralCurve_zero, hγ_cont, hfc,
    fun a b hab ↦ (hfc a b hab).isLipFutureCausalCurveOn,
    hlip_interval ordConnected_Ici (hJ_univ ▸ subset_univ _), fun s t _ hst ↦ ?_,
    not_tendsto_atTop_of_unitTimeField_isMIntegralCurve τ_or g_R hγ_global⟩
  exact pathELength_eq_of_norm_curveVelocity_eq_one fun r _ ↦
    norm_curveVelocity_withMetric_eq_one_of_isMIntegralCurveOn τ_or g_R isOpen_univ
      (hγ_global.isMIntegralCurveOn univ) (mem_univ r)

/-- Given an open relatively compact set `B` (`IsCompact (closure B)`), a point `q ∈ B`, and
`T > 0`, a unit-`g_R`-speed future-pointing timelike integral curve starting at `q` either reaches
time `T` inside `B` or exits `B` at some `t₁ ∈ (0, T]`. -/
theorem exists_unitSpeed_futureTimelike_curveOn_of_compact [T2Space X] [PreconnectedSpace X]
    [I.Boundaryless] {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    (τ_or : TimeOrientation g)
    (g_R : ContMDiffRiemannianMetric I ∞ E (fun x : X ↦ TangentSpace I x))
    {B : Set X} (hB_open : IsOpen B) (hB_comp : IsCompact (closure B))
    {q : X} (hq : q ∈ B) {T : ℝ} (hT : 0 < T) :
    ∃ (γ : ℝ → X) (t₁ : ℝ),
      0 < t₁ ∧ t₁ ≤ T ∧ γ 0 = q ∧ IsFutureCausalCurveOn τ_or γ 0 t₁ ∧
      MapsTo γ (Ico 0 t₁) B ∧ ((t₁ = T ∧ γ T ∈ B) ∨ γ t₁ ∉ B) ∧
      (let _ : MetricSpace (WithMetric g_R) := MetricSpace.ofRiemannianMetric I (WithMetric g_R);
        LipschitzOnWith 1 (WithMetric.toWithMetric g_R ∘ γ) (Icc 0 t₁)) ∧
      (∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ t₁ →
        Manifold.pathELength I (WithMetric.toWithMetric g_R ∘ γ) s t = ENNReal.ofReal (t - s)) := by
  let _ : MetricSpace (WithMetric g_R) := MetricSpace.ofRiemannianMetric I (WithMetric g_R)
  let V := unitTimeField τ_or g_R
  have hV : ContMDiff I I.tangent ∞ (fun x : X ↦ TotalSpace.mk' E x (V x)) :=
    contMDiff_unitTimeField τ_or g_R
  have hV₁ : ContMDiff I I.tangent 1 (fun x : X ↦ TotalSpace.mk' E x (V x)) := hV.of_le (by simp)
  let J := maximalIntegralCurveInterval V q
  let γ := maximalIntegralCurve V q
  have h0J : (0 : ℝ) ∈ J := zero_mem_maximalIntegralCurveInterval hV₁.contMDiffAt
  have hγ_int : IsMIntegralCurveOn γ V J := isMIntegralCurveOn_maximalIntegralCurve hV₁
  have hγ_sm : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ J := contMDiffOn_maximalIntegralCurve_of_contMDiff hV q
  let Bad : Set ℝ := {t ∈ Icc 0 T | t ∉ J ∨ γ t ∉ B}
  have h_finish : ∀ {t₁ : ℝ}, 0 < t₁ → t₁ ≤ T → Icc 0 t₁ ⊆ J →
      MapsTo γ (Ico 0 t₁) B → ((t₁ = T ∧ γ T ∈ B) ∨ γ t₁ ∉ B) →
      ∃ (γ₀ : ℝ → X) (t₁' : ℝ),
        0 < t₁' ∧ t₁' ≤ T ∧ γ₀ 0 = q ∧ IsFutureCausalCurveOn τ_or γ₀ 0 t₁' ∧
        MapsTo γ₀ (Ico 0 t₁') B ∧ ((t₁' = T ∧ γ₀ T ∈ B) ∨ γ₀ t₁' ∉ B) ∧
        LipschitzOnWith 1 (WithMetric.toWithMetric g_R ∘ γ₀) (Icc 0 t₁') ∧
        (∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ t₁' →
          Manifold.pathELength I (WithMetric.toWithMetric g_R ∘ γ₀) s t = ENNReal.ofReal (t - s)) :=
    fun {t₁} ht₁_pos ht₁_le hIcc_sub hmaps hexit ↦ by
      have hfc : IsFutureCausalCurveOn τ_or γ 0 t₁ :=
        IsFutureCausalCurveOn.of_contMDiffOn ht₁_pos (hγ_sm.mono hIcc_sub) fun t ht ↦ by
          have htJ : t ∈ J := hIcc_sub ht
          have hmd : MDifferentiableAt 𝓘(ℝ, ℝ) I γ t :=
            ((hγ_int t htJ).hasMFDerivAt
              (isOpen_maximalIntegralCurveInterval.mem_nhds htJ)).mdifferentiableAt
          have hvel : curveVelocityWithin I γ (Icc 0 t₁) t = V (γ t) := by
            have heq := curveVelocityWithin_subset (subset_univ (Icc 0 t₁))
              (uniqueDiffOn_Icc ht₁_pos t ht) hmd.mdifferentiableWithinAt
            rw [heq]
            exact curveVelocityWithin_eq_of_hasMFDerivWithinAt
              ((hγ_int t htJ).hasMFDerivAt
                (isOpen_maximalIntegralCurveInterval.mem_nhds htJ)).hasMFDerivWithinAt
              uniqueDiffWithinAt_univ
          rw [hvel]
          exact (isFutureTimelikeVector_unitTimeField τ_or g_R (γ t)).isFutureCausalVector
      have hlip : LipschitzOnWith 1 (WithMetric.toWithMetric g_R ∘ γ) (Icc 0 t₁) :=
        IsRiemannianManifold.lipschitzOnWith_of_norm_curveVelocity_le ordConnected_Icc
          (fun t ht ↦ ((WithMetric.contMDiff_toWithMetric (k := ∞) (γ t)).comp t
            (hγ_sm.contMDiffAt (isOpen_maximalIntegralCurveInterval.mem_nhds
              (hIcc_sub ht)))).of_le (by simp))
          (fun t ht ↦ by
            have h1 : ‖curveVelocity I (WithMetric.toWithMetric g_R ∘ γ) t‖ = 1 :=
              norm_curveVelocity_withMetric_eq_one_of_isMIntegralCurveOn τ_or g_R
                isOpen_maximalIntegralCurveInterval hγ_int (hIcc_sub ht)
            rw [h1]
            norm_num)
      refine ⟨γ, t₁, ht₁_pos, ht₁_le, maximalIntegralCurve_zero, hfc, hmaps, hexit, hlip,
        fun s t hs _ ht ↦ ?_⟩
      exact pathELength_eq_of_norm_curveVelocity_eq_one fun r hr ↦
        norm_curveVelocity_withMetric_eq_one_of_isMIntegralCurveOn τ_or g_R
          isOpen_maximalIntegralCurveInterval hγ_int
          (hIcc_sub ⟨hs.trans hr.1.le, hr.2.le.trans ht⟩)
  by_cases hne : Bad.Nonempty
  · let t₁ := sInf Bad
    have hbdd : BddBelow Bad := ⟨0, fun _ ht ↦ ht.1.1⟩
    have ht₁_le : t₁ ≤ T := csInf_le hbdd hne.some_mem |>.trans hne.some_mem.1.2
    have h0_not_mem : ∀ s ∈ Ico 0 t₁, s ∉ Bad := fun s hs hbad ↦
      (not_le_of_gt hs.2) (csInf_le hbdd hbad)
    have hIco_sub_J : Ico 0 t₁ ⊆ J := fun s hs ↦ by
      by_contra hns
      exact h0_not_mem s hs ⟨⟨hs.1, hs.2.le.trans ht₁_le⟩, Or.inl hns⟩
    have hmaps : MapsTo γ (Ico 0 t₁) B := fun s hs ↦ by
      by_contra hns
      exact h0_not_mem s hs ⟨⟨hs.1, hs.2.le.trans ht₁_le⟩, Or.inr hns⟩
    have ht₁_pos : 0 < t₁ := by
      have hgood0 : J ∩ γ ⁻¹' B ∈ 𝓝 (0 : ℝ) := inter_mem
        (isOpen_maximalIntegralCurveInterval.mem_nhds h0J)
        ((hγ_sm.continuousOn.continuousAt (isOpen_maximalIntegralCurveInterval.mem_nhds h0J)
          ).preimage_mem_nhds (hB_open.mem_nhds (by simpa only [γ, maximalIntegralCurve_zero])))
      obtain ⟨δ, hδ, hδ_sub⟩ := Metric.mem_nhds_iff.mp hgood0
      have hδ' : 0 < min δ T := lt_min hδ hT
      refine hδ'.trans_le (le_csInf hne fun b hb ↦ ?_)
      by_contra! hlt
      have hb_mem : b ∈ ball (0 : ℝ) δ := by
        rw [mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hb.1.1]
        exact hlt.trans_le (min_le_left _ _)
      exact hb.2.elim (· (hδ_sub hb_mem).1) (· (hδ_sub hb_mem).2)
    have ht₁J : t₁ ∈ J := by
      by_contra ht₁_notJ
      have hupper : ∀ s ∈ J, s ≤ t₁ := fun s hs ↦ by
        by_contra! hgt
        exact ht₁_notJ (ordConnected_maximalIntegralCurveInterval.out h0J hs ⟨ht₁_pos.le, hgt.le⟩)
      have hlub : IsLUB J t₁ := ⟨hupper, fun u hu ↦ by
        by_contra! hlt
        let s : ℝ := max 0 u
        have hs_mem : s ∈ Ico 0 t₁ := ⟨le_max_left 0 u, max_lt ht₁_pos hlt⟩
        have hs_le : s ≤ u := by
          have : u ≤ t₁ := by linarith
          dsimp only [s]; exact max_le (by linarith [hu (hIco_sub_J ⟨le_rfl, ht₁_pos⟩)]) le_rfl
        have hu' : (s + t₁) / 2 ∈ Ico 0 t₁ := ⟨by linarith [hs_mem.1], by linarith [hs_mem.2]⟩
        exact absurd (hu (hIco_sub_J hu')) (not_le_of_gt (by linarith [le_max_right 0 u, hlt]))⟩
      obtain ⟨s, hs_oo, hs_notK⟩ := (Filter.Eventually.and (Ioo_mem_nhdsLT ht₁_pos)
        (eventually_notMem_nhdsLT_maximalIntegralCurve hV₁ hlub hB_comp)).exists
      exact hs_notK (subset_closure (hmaps ⟨hs_oo.1.le, hs_oo.2⟩))
    have hIcc_sub : Icc 0 t₁ ⊆ J := fun s hs ↦
      ordConnected_maximalIntegralCurveInterval.out h0J ht₁J hs
    have hnotB : γ t₁ ∉ B := by
      intro hB
      have hgood_t₁ : J ∩ γ ⁻¹' B ∈ 𝓝 t₁ := inter_mem
        (isOpen_maximalIntegralCurveInterval.mem_nhds ht₁J)
        ((hγ_sm.continuousOn.continuousAt (isOpen_maximalIntegralCurveInterval.mem_nhds ht₁J)
          ).preimage_mem_nhds (hB_open.mem_nhds hB))
      obtain ⟨ε, hε, hε_sub⟩ := Metric.mem_nhds_iff.mp hgood_t₁
      obtain ⟨b, hbBad, hbt⟩ := exists_lt_of_csInf_lt hne (lt_add_of_pos_right t₁ hε)
      have hb_ball : b ∈ ball t₁ ε := by
        rw [mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (csInf_le hbdd hbBad))]
        linarith
      exact hbBad.2.elim (· (hε_sub hb_ball).1) (· (hε_sub hb_ball).2)
    exact h_finish ht₁_pos ht₁_le hIcc_sub hmaps (Or.inr hnotB)
  · rw [not_nonempty_iff_eq_empty] at hne
    have hall : ∀ t ∈ Icc 0 T, t ∈ J ∧ γ t ∈ B := fun t ht ↦ by
      by_contra hbad
      have hmem : t ∈ Bad := ⟨ht, not_and_or.mp hbad⟩
      rw [hne] at hmem
      exact hmem
    exact h_finish hT le_rfl (fun t ht ↦ (hall t ht).1)
      (fun t ht ↦ (hall t (Ico_subset_Icc_self ht)).2)
      (Or.inl ⟨rfl, (hall T (right_mem_Icc.mpr hT.le)).2⟩)

end FutureTimelikeExtension

end TauCeti.Manifold

end
