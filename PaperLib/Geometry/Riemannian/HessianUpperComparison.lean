/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.ConjugateIndex
public import PaperLib.Geometry.Riemannian.HessianComparison

import PaperLib.Geometry.Riemannian.IndexForm
import PaperLib.Geometry.Riemannian.ParallelTransport
import PaperLib.Geometry.Riemannian.SecondVariation
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Jacobi.Variation
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace

/-!
# Riemannian Hessian Upper Comparison Under Lower Sectional Curvature Bounds

This module establishes the conjugate-point-free lower bound on `firstConjugateTime` over a
normal tangent ball `Metric.ball 0 r`, the Riemannian Hessian upper comparison theorem for `dist p`
under a lower radial sectional curvature bound `κ ≤ K(w, γ'(t))`, the smooth half-squared
distance potential `halfDistSqOnNormalBall` on a normal ball (smooth across the center `p`) with
its radial-geodesic velocity/convexity calculus and unified Hessian upper bound, and concrete
`[Nontrivial]` equality and sharpness witnesses on `EuclideanSpace ℝ (Fin 2)`.

## Main declarations
* `Manifold.ofReal_le_firstConjugateTime_of_isNormalDomain_ball`,
  `Manifold.lt_firstConjugateTime_of_isNormalDomain_ball`,
  `Manifold.norm_lt_firstConjugateTime_of_isNormalDomain_ball`:
  absence of conjugate points on `(0, r)` inside a normal tangent ball `Metric.ball 0 r`.
* `Manifold.hessian_dist_le_curvatureCotangent_of_inner_eq_zero`,
  `Manifold.hessian_dist_le_curvatureCotangent_sub_sq`:
  the Riemannian Hessian upper comparison theorem for `dist p` under a lower radial sectional
  curvature bound `κ ≤ K`.
* `Manifold.halfDistSqOnNormalBall`,
  `Manifold.halfDistSqOnNormalBall_def`,
  `Manifold.halfDistSqOnNormalBall_self`,
  `Manifold.halfDistSqOnNormalBall_eq_dist_sq_div_two`,
  `Manifold.contMDiffOn_halfDistSqOnNormalBall`,
  `Manifold.mgradient_halfDistSqOnNormalBall_self`,
  `Manifold.mgradient_halfDistSqOnNormalBall_of_ne`,
  `Manifold.norm_mgradient_halfDistSqOnNormalBall`,
  `Manifold.mgradient_halfDistSqOnNormalBall_eq_curveVelocity`,
  `Manifold.sub_le_inner_mgradient_halfDistSqOnNormalBall_of_convexOn`,
  `Manifold.hessian_halfDistSqOnNormalBall_self`,
  `Manifold.hessian_halfDistSqOnNormalBall_le`,
  `Manifold.hessian_halfDistSqOnNormalBall_le_of_le`,
  `Manifold.hessian_halfDistSqOnNormalBall_le_of_nonneg`:
  the `C^∞` half-squared distance potential on a normal ball, its gradient, radial velocity,
  geodesic convexity inequality, and Hessian upper bounds across the entire normal ball.
* `Manifold.halfDistSqOnNormalBall_euclideanSpace_eq`,
  `Manifold.hessian_halfDistSqOnNormalBall_euclideanSpace_eq`,
  `Manifold.hessian_halfDistSqOnNormalBall_euclideanSpace_witness`,
  `Manifold.not_hessian_dist_le_curvatureCotangent_of_smaller_curvature`:
  concrete `[Nontrivial]` equality and sharpness witnesses on `EuclideanSpace ℝ (Fin 2)`.

## References

* Taeyoung Lee, Molei Tao, Melvin Leok, *Variational Symplectic Accelerated Optimization on Lie
  Groups*, arXiv:2103.14166 (2021) (source licensed under CC BY 4.0).
-/

public noncomputable section

open Bundle CovariantDerivative Filter Manifold MeasureTheory Metric Set TauCeti TauCeti.Manifold
  Topology
open scoped ContDiff ENNReal InnerProductSpace Manifold RealInnerProductSpace Topology

namespace Manifold

/-! ### 1. Conjugate-time lower bound on a normal ball -/

section NormalBallConjugateTime

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- On a normal tangent ball `Metric.ball 0 r` at `p`, no radial geodesic in any unit direction
`u` has a conjugate point before time `r`: `ENNReal.ofReal r ≤ firstConjugateTime I M p u`. -/
theorem ofReal_le_firstConjugateTime_of_isNormalDomain_ball {p : M} {r : ℝ}
    (hU : IsNormalDomain I M p (Metric.ball 0 r)) {u : TangentSpace I p} (hu : ‖u‖ = 1) :
    ENNReal.ofReal r ≤ firstConjugateTime I M p u := by
  rw [firstConjugateTime_def]
  refine le_iInf₂ fun t ⟨ht, hconj⟩ ↦ ?_
  refine ENNReal.ofReal_le_ofReal ?_
  by_contra htr
  push Not at htr
  have ht_mem : t • u ∈ Metric.ball (0 : TangentSpace I p) r := by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos ht, hu, mul_one]
    exact htr
  have hsub : Icc 0 t ⊆ geodesicInterval I M p u :=
    ordConnected_geodesicInterval.out zero_mem_geodesicInterval
      (mem_geodesicInterval_iff_smul_mem_expDomain.mpr (hU.subset_expDomain ht_mem))
  have hγ : IsGeodesicCurveOn I (fun s ↦ riemannianExp I M p (s • u)) (Icc 0 t) :=
    ((isGeodesicCurveOnFrom_maximalGeodesic (I := I) (p := p) (v := u)).isGeodesicCurveOn.congr
      (fun s _ ↦ riemannianExp_smul p u s)).mono (uniqueDiffOn_Icc ht) hsub
  have hinj : Function.Injective
      (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (t • u)) :=
    hU.injective_mfderiv_riemannianExp ht_mem
  exact (isConjugateOn_iff_not_injective_mfderiv_riemannianExp hγ isPreconnected_Icc hsub
    (left_mem_Icc.mpr ht.le) (right_mem_Icc.mpr ht.le) ht.ne').mp hconj hinj

/-- On a normal tangent ball `Metric.ball 0 r` at `p`, for any nonzero vector
`v : TangentSpace I p` with unit direction `u = ‖v‖⁻¹ • v` and any `0 < s < r`, the first
conjugate time along the radial geodesic in direction `u` strictly exceeds `s`. -/
theorem lt_firstConjugateTime_of_isNormalDomain_ball {p : M} {r s : ℝ} {v : TangentSpace I p}
    (hU : IsNormalDomain I M p (Metric.ball 0 r)) (hv0 : v ≠ 0) (hs : 0 < s) (hsr : s < r) :
    ENNReal.ofReal s < firstConjugateTime I M p (‖v‖⁻¹ • v) := by
  have hr : 0 < r := hs.trans hsr
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  have hu : ‖‖v‖⁻¹ • v‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hv_pos, inv_mul_cancel₀ hv_pos.ne']
  exact ((ENNReal.ofReal_lt_ofReal_iff hr).mpr hsr).trans_le
    (ofReal_le_firstConjugateTime_of_isNormalDomain_ball hU hu)

/-- On a normal tangent ball `Metric.ball 0 r` at `p`, for any nonzero vector
`v ∈ Metric.ball 0 r` with unit direction `u = ‖v‖⁻¹ • v`, the first conjugate time along the
radial geodesic in direction `u` strictly exceeds `‖v‖`. -/
theorem norm_lt_firstConjugateTime_of_isNormalDomain_ball {p : M} {r : ℝ} {v : TangentSpace I p}
    (hU : IsNormalDomain I M p (Metric.ball 0 r)) (hv : v ∈ Metric.ball 0 r) (hv0 : v ≠ 0) :
    ENNReal.ofReal ‖v‖ < firstConjugateTime I M p (‖v‖⁻¹ • v) :=
  lt_firstConjugateTime_of_isNormalDomain_ball hU hv0 (norm_pos_iff.mpr hv0)
    (mem_ball_zero_iff.mp hv)

end NormalBallConjugateTime

/-! ### 2. Riemannian Hessian upper comparison theorem -/

section HessianUpperComparison

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

omit [I.Boundaryless] [IsRiemannianManifold I M] in
/-- Helper: if `γ` and `δ` agree on a neighborhood of `0` and
`acceleration (leviCivitaConnection I M) δ 0 = 0`, then
`acceleration (leviCivitaConnection I M) γ 0 = 0`. -/
private theorem acceleration_eq_zero_of_eventuallyEq
    {γ δ : ℝ → M} (hγ : γ =ᶠ[𝓝 (0 : ℝ)] δ) (hγ0 : γ 0 = δ 0)
    (hacc : acceleration (leviCivitaConnection I M) δ 0 = 0) :
    acceleration (leviCivitaConnection I M) γ 0 = 0 := by
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hvel_ev : ∀ᶠ ε in 𝓝 (0 : ℝ),
      TotalSpace.mk' E (γ ε) (curveVelocity I γ ε) =
        TotalSpace.mk' E (δ ε) (curveVelocity I δ ε) := by
    filter_upwards [hγ.eventuallyEq_nhds] with ε hε
    simpa only [curveVelocityLiftWithin_apply, curveVelocityWithin_univ] using
      Filter.EventuallyEq.curveVelocityLiftWithin_eq (I := I)
        (γ := γ) (δ := δ) (s := univ) (t := ε)
        (by rw [nhdsWithin_univ]; exact hε) hε.self_of_nhds
  obtain ⟨U₀, hU₀_sub, hU₀_open, h0U₀⟩ := _root_.mem_nhds_iff.mp hvel_ev
  have htot := totalSpace_alongCurveWithin_eq_of_eqOn (leviCivitaConnection I M)
    (V₁ := curveVelocity I γ) (V₂ := curveVelocity I δ)
    (s := U₀) (fun ε hε ↦ hU₀_sub hε) h0U₀
  rw [alongCurveWithin_of_mem_nhds _ _ _ (hU₀_open.mem_nhds h0U₀),
    alongCurveWithin_of_mem_nhds _ _ _ (hU₀_open.mem_nhds h0U₀),
    ← acceleration_def, ← acceleration_def, hacc] at htot
  have hzero : ∀ (q₁ q₂ : M) (hq : q₁ = q₂) (v₁ : TangentSpace I q₁),
      TotalSpace.mk' E q₁ v₁ = TotalSpace.mk' E q₂ (0 : TangentSpace I q₂) → v₁ = 0 := by
    intro q₁ q₂ hq v₁ h; subst hq; exact TotalSpace.mk_inj.mp h
  exact hzero (γ 0) (δ 0) hγ0 _ htot

omit [IsRiemannianManifold I M] in
/-- Helper: basepoint and initial velocity of `maximalGeodesic I M z X`. -/
private theorem maximalGeodesic_zero_velocity_heq (z : M) (X : TangentSpace I z) :
    let η := maximalGeodesic I M z X
    ∃ hη0 : η 0 = z, (hη0 ▸ curveVelocity I η 0 : TangentSpace I z) = X := by
  let η : ℝ → M := maximalGeodesic I M z X
  have hη0 : η 0 = z := maximalGeodesic_zero z X
  have hvel := (isGeodesicCurveOnFrom_maximalGeodesic z X).velocity_heq
  rw [curveVelocityWithin_of_mem_nhds (isOpen_geodesicInterval.mem_nhds zero_mem_geodesicInterval)]
    at hvel
  have hcast : ∀ (q : M) (hq : q = z) (w : TangentSpace I q),
      HEq (hq ▸ w : TangentSpace I z) w := fun q hq w ↦ by subst hq; rfl
  exact ⟨hη0, eq_of_heq ((hcast (η 0) hη0 (curveVelocity I η 0)).trans hvel)⟩

/-- Helper: basic norm, domain, and unit-speed ray facts for `riemannianLog` on a normal ball. -/
private theorem radialLog_unit_spec {p z : M} {r : ℝ}
    (hU : IsNormalDomain I M p (Metric.ball 0 r)) (hz : z ∈ Metric.ball p r) (hnez : z ≠ p) :
    let s := dist p z
    let v := riemannianLog I M p (Metric.ball 0 r) z
    let u := ‖v‖⁻¹ • v
    0 < s ∧ s < r ∧ v ∈ Metric.ball (0 : TangentSpace I p) r ∧ v ≠ 0 ∧ ‖v‖ = s ∧
      riemannianExp I M p v = z ∧ ‖u‖ = 1 ∧ s • u = v := by
  set s : ℝ := dist p z
  have hs_pos : 0 < s := dist_pos.mpr hnez.symm
  have hs_lt : s < r := by simpa only [s, dist_comm] using Metric.mem_ball.mp hz
  set v : TangentSpace I p := riemannianLog I M p (Metric.ball 0 r) z
  have hz_img := mem_image_riemannianExp_ball_of_mem_ball hU hz
  have hv_mem : v ∈ Metric.ball (0 : TangentSpace I p) r := riemannianLog_mem hz_img
  have hv_ne : v ≠ 0 := (riemannianLog_eq_zero_iff_of_mem_ball hU hz).not.mpr hnez
  have hv_norm : ‖v‖ = s := norm_riemannianLog_eq_dist hU hz
  have hv_exp : riemannianExp I M p v = z := riemannianExp_riemannianLog hz_img
  set u : TangentSpace I p := ‖v‖⁻¹ • v
  have hu_norm : ‖u‖ = 1 := by
    dsimp only [u]
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, hv_norm, inv_mul_cancel₀ hs_pos.ne']
  have hsu : s • u = v := by
    dsimp only [u]; rw [← hv_norm, smul_inv_smul₀ (hv_norm.symm ▸ hs_pos.ne')]
  exact ⟨hs_pos, hs_lt, hv_mem, hv_ne, hv_norm, hv_exp, hu_norm, hsu⟩

/-- Helper: radial geodesic variation `F ε t = exp_p ((t / s) • log_p (η ε))` defines a Jacobi
field along `t ↦ exp_p (t • u)` on `[0, s]` with endpoints `J(0) = 0` and `J(s) = X`, and
transverse endpoint accelerations `0` at `ε = 0`. -/
private theorem isJacobiFieldOn_radialVariation {p z : M} {r : ℝ}
    (hU : IsNormalDomain I M p (Metric.ball 0 r)) (hz : z ∈ Metric.ball p r) (hnez : z ≠ p)
    (X : TangentSpace I z) :
    let s := dist p z
    let v := riemannianLog I M p (Metric.ball 0 r) z
    let u := ‖v‖⁻¹ • v
    let η := maximalGeodesic I M z X
    let F : ℝ → ℝ → M := fun ε t ↦
      riemannianExp I M p ((t / s) • riemannianLog I M p (Metric.ball 0 r) (η ε))
    (∃ tmax, s < tmax ∧ tmax < r ∧
      (∀ t ∈ Ioo (-tmax) tmax,
        ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ (fun q : ℝ × ℝ ↦ F q.1 q.2) (0, t)) ∧
      IsJacobiFieldOn I (F 0) (variationField I F) (Ioo (-tmax) tmax)) ∧
      F 0 = (fun t : ℝ ↦ riemannianExp I M p (t • u)) ∧
      IsJacobiFieldOn I (F 0) (variationField I F) (Icc 0 s) ∧
      variationField I F 0 = 0 ∧
      (∃ hFs0 : F 0 s = z, (hFs0 ▸ variationField I F s : TangentSpace I z) = X) ∧
      (∀ ε : ℝ, F ε 0 = p) ∧
      acceleration (leviCivitaConnection I M) (fun ε ↦ F ε s) 0 = 0 ∧
      ((fun ε ↦ energy I (F ε) 0 s) =ᶠ[𝓝 (0 : ℝ)] fun ε ↦ (dist p (η ε)) ^ 2 / (2 * s)) := by
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  set s : ℝ := dist p z
  set v : TangentSpace I p := riemannianLog I M p (Metric.ball 0 r) z
  set u : TangentSpace I p := ‖v‖⁻¹ • v
  obtain ⟨hs_pos, hs_lt, _, _, hv_norm, hv_exp, _, hsu_raw⟩ := radialLog_unit_spec hU hz hnez
  have hv_norm' : ‖v‖ = s := hv_norm
  have hsu : s • u = v := hsu_raw
  let η : ℝ → M := maximalGeodesic I M z X
  have hη_open : IsOpen (geodesicInterval I M z X) := isOpen_geodesicInterval
  have h0_η : (0 : ℝ) ∈ geodesicInterval I M z X := zero_mem_geodesicInterval
  have hη_geo : IsGeodesicCurveOn I η (geodesicInterval I M z X) :=
    (isGeodesicCurveOnFrom_maximalGeodesic z X).isGeodesicCurveOn
  obtain ⟨hη0_raw, hη_vel0_raw⟩ := maximalGeodesic_zero_velocity_heq z X
  have hη0 : η 0 = z := hη0_raw
  have hη_vel0 : (hη0 ▸ curveVelocity I η 0 : TangentSpace I z) = X := hη_vel0_raw
  have hη_cont := (hη_geo.contMDiffOn.contMDiffAt (hη_open.mem_nhds h0_η)).continuousAt
  have hη_ball_nhds : ∀ᶠ ε in 𝓝 (0 : ℝ),
      ε ∈ geodesicInterval I M z X ∧ η ε ∈ Metric.ball p r :=
    Filter.inter_mem (hη_open.mem_nhds h0_η)
      (hη_cont.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds (hη0.symm ▸ hz)))
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.eventually_nhds_iff.mp hη_ball_nhds
  let w : ℝ → TangentSpace I p := fun ε ↦ riemannianLog I M p (Metric.ball 0 r) (η ε)
  let F : ℝ → ℝ → M := fun ε t ↦ riemannianExp I M p ((t / s) • w ε)
  have hw0 : w 0 = v := by simp [w, hη0, v]
  have hw_smooth : ∀ ε ∈ Metric.ball (0 : ℝ) δ,
      ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, TangentSpace I p) ∞ w ε := fun ε hε ↦ by
    have hε' := hδ_sub hε
    have hlog_sm := hU.contMDiffOn_riemannianLog.contMDiffAt
      (hU.isOpen_image.mem_nhds (mem_image_riemannianExp_ball_of_mem_ball hU hε'.2))
    exact hlog_sm.comp ε (hη_geo.contMDiffOn_infty.contMDiffAt (hη_open.mem_nhds hε'.1))
  obtain ⟨tmax, hs_tmax, htmax_r⟩ := exists_between hs_lt
  have hF_dom : ∀ t ∈ Ioo (-tmax) tmax,
      (t / s) • w 0 ∈ Metric.ball (0 : TangentSpace I p) r := by
    intro t ht
    rw [hw0, mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hs_pos, hv_norm',
      div_mul_cancel₀ _ hs_pos.ne']
    exact abs_lt.mpr ⟨by linarith [ht.1, htmax_r], ht.2.trans htmax_r⟩
  have hF_smooth_at : ∀ t ∈ Ioo (-tmax) tmax,
      ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ (fun q : ℝ × ℝ ↦ F q.1 q.2) (0, t) := by
    intro t ht
    have h1 : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ (fun q : ℝ × ℝ ↦ q.2 / s) (0, t) :=
      contMDiffAt_iff_contDiffAt.mpr (contDiffAt_snd.div_const s)
    have h2 : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, TangentSpace I p) ∞
        (fun q : ℝ × ℝ ↦ w q.1) (0, t) :=
      ContMDiffAt.comp (g := w) (f := Prod.fst) (0, t)
        (hw_smooth 0 (Metric.mem_ball_self hδ_pos)) (contMDiffAt_iff_contDiffAt.mpr contDiffAt_fst)
    exact (contMDiffAt_riemannianExp (hU.subset_expDomain (hF_dom t ht))).comp (0, t) (h1.smul h2)
  have hF0_eq : F 0 = fun t : ℝ ↦ riemannianExp I M p (t • u) := by
    funext t; dsimp only [F]; rw [hw0, ← hsu, smul_smul, div_mul_cancel₀ _ hs_pos.ne']
  have hIcc_sub_Ioo : Icc (0 : ℝ) s ⊆ Ioo (-tmax) tmax := fun t ht ↦
    ⟨by linarith [ht.1, hs_pos, hs_tmax], ht.2.trans_lt hs_tmax⟩
  have hF_acc_zero : ∀ t ∈ Ioo (-tmax) tmax,
      ∀ᶠ ε in 𝓝 (0 : ℝ), acceleration (leviCivitaConnection I M) (F ε) t = 0 := by
    intro t ht
    have hcont : ContinuousAt (fun ε ↦ (t / s) • w ε) 0 :=
      (hw_smooth 0 (Metric.mem_ball_self hδ_pos)).continuousAt.const_smul (t / s)
    filter_upwards [hcont.preimage_mem_nhds
      (Metric.isOpen_ball.mem_nhds (hF_dom t ht))] with ε hε
    have hgeod : t ∈ geodesicInterval I M p (s⁻¹ • w ε) := by
      rw [mem_geodesicInterval_iff_smul_mem_expDomain, smul_smul, ← div_eq_mul_inv]
      exact hU.subset_expDomain hε
    have hFe_eq : F ε = maximalGeodesic I M p (s⁻¹ • w ε) := by
      funext τ; dsimp only [F]; rw [← riemannianExp_smul, smul_smul, div_eq_mul_inv]
    rw [hFe_eq]
    exact acceleration_maximalGeodesic_eq_zero hgeod
  have hJ_jacobi_Ioo : IsJacobiFieldOn I (F 0) (variationField I F) (Ioo (-tmax) tmax) :=
    isJacobiFieldOn_variationField isOpen_Ioo
      (fun t ht ↦ (hF_smooth_at t ht).of_le (by simp)) hF_acc_zero
  have hJ0 : variationField I F 0 = 0 := by
    rw [variationField_apply, show (fun q ↦ F q 0) = fun _ ↦ p from funext fun ε ↦ by simp [F]]
    exact curveVelocity_const (I := I) p
  have hF_right_ev : (fun ε ↦ F ε s) =ᶠ[𝓝 (0 : ℝ)] η := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ_pos)] with ε hε
    dsimp only [F, w]
    rw [div_self hs_pos.ne', one_smul,
      riemannianExp_riemannianLog (mem_image_riemannianExp_ball_of_mem_ball hU (hδ_sub hε).2)]
  have hFs0 : F 0 s = z := by
    change riemannianExp I M p ((s / s) • w 0) = z
    rw [div_self hs_pos.ne', one_smul, hw0, hv_exp]
  have hJs : (hFs0 ▸ variationField I F s : TangentSpace I z) = X := by
    have hvel_eq : TotalSpace.mk' E (F 0 s) (variationField I F s) =
        TotalSpace.mk' E (η 0) (curveVelocity I η 0) := by
      simpa only [curveVelocityLiftWithin_apply, curveVelocityWithin_univ,
        variationField_apply] using Filter.EventuallyEq.curveVelocityLiftWithin_eq (I := I)
        (γ := fun ε ↦ F ε s) (δ := η) (s := univ) (t := (0 : ℝ))
        (by rw [nhdsWithin_univ]; exact hF_right_ev) hF_right_ev.self_of_nhds
    have hcast : ∀ (q₁ q₂ : M) (h₁ : q₁ = z) (h₂ : q₂ = z)
        (v₁ : TangentSpace I q₁) (v₂ : TangentSpace I q₂),
        TotalSpace.mk' E q₁ v₁ = TotalSpace.mk' E q₂ v₂ →
        (h₁ ▸ v₁ : TangentSpace I z) = (h₂ ▸ v₂ : TangentSpace I z) := by
      intro q₁ q₂ h₁ h₂ v₁ v₂ heq; subst h₁; subst h₂; exact TotalSpace.mk_inj.mp heq
    exact (hcast (F 0 s) (η 0) hFs0 hη0 _ _ hvel_eq).trans hη_vel0
  have henergy_ev : (fun ε ↦ energy I (F ε) 0 s) =ᶠ[𝓝 (0 : ℝ)]
      fun ε ↦ (dist p (η ε)) ^ 2 / (2 * s) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ_pos)] with ε hε
    have hε' := hδ_sub hε
    have hw_mem := riemannianLog_mem (mem_image_riemannianExp_ball_of_mem_ball hU hε'.2)
    have hFe_eq : F ε = maximalGeodesic I M p (s⁻¹ • w ε) := by
      funext τ; dsimp only [F]; rw [← riemannianExp_smul, smul_smul, div_eq_mul_inv]
    have hs_mem : s ∈ geodesicInterval I M p (s⁻¹ • w ε) := by
      rw [mem_geodesicInterval_iff_smul_mem_expDomain, smul_smul, mul_inv_cancel₀ hs_pos.ne',
        one_smul]
      exact hU.subset_expDomain hw_mem
    rw [hFe_eq, energy_maximalGeodesic zero_mem_geodesicInterval hs_mem, sub_zero, norm_smul,
      Real.norm_eq_abs, abs_inv, abs_of_pos hs_pos, norm_riemannianLog_eq_dist hU hε'.2]
    dsimp only [s]
    field_simp [hs_pos.ne']
  exact ⟨⟨tmax, hs_tmax, htmax_r, hF_smooth_at, hJ_jacobi_Ioo⟩, hF0_eq,
    hJ_jacobi_Ioo.mono (uniqueDiffOn_Icc hs_pos) hIcc_sub_Ioo, hJ0, ⟨hFs0, hJs⟩,
    fun ε ↦ by simp,
    acceleration_eq_zero_of_eventuallyEq hF_right_ev (hFs0.trans hη0.symm)
      (acceleration_maximalGeodesic_eq_zero h0_η),
    henergy_ev⟩

/-- Helper: second variation of the radial variation `F` equates `hessian I (dist p) z X X`
with `geodesicIndexForm I γ J J 0 s` along `γ(t) = exp_p(t • u)`. -/
private theorem hessian_dist_eq_geodesicIndexForm_radial {p z : M} {r : ℝ}
    (hU : IsNormalDomain I M p (Metric.ball 0 r)) (hz : z ∈ Metric.ball p r) (hnez : z ≠ p)
    {X : TangentSpace I z} (hX : inner ℝ (mgradient I (dist p) z) X = 0) :
    let s := dist p z
    let v := riemannianLog I M p (Metric.ball 0 r) z
    let u := ‖v‖⁻¹ • v
    let γ : ℝ → M := fun t ↦ riemannianExp I M p (t • u)
    ∃ J : ∀ t, TangentSpace I (γ t),
      hessian I (dist p) z X X = geodesicIndexForm I γ J J 0 s ∧
      IsJacobiFieldOn I γ J (Icc 0 s) ∧
      J 0 = 0 ∧
      ∃ hγs : γ s = z, (hγs ▸ J s : TangentSpace I z) = X := by
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  set s : ℝ := dist p z
  have hs_pos : 0 < s := dist_pos.mpr hnez.symm
  set v : TangentSpace I p := riemannianLog I M p (Metric.ball 0 r) z
  set u : TangentSpace I p := ‖v‖⁻¹ • v
  let γ : ℝ → M := fun t ↦ riemannianExp I M p (t • u)
  set η : ℝ → M := maximalGeodesic I M z X
  set F : ℝ → ℝ → M := fun ε t ↦
    riemannianExp I M p ((t / s) • riemannianLog I M p (Metric.ball 0 r) (η ε))
  have hη_open : IsOpen (geodesicInterval I M z X) := isOpen_geodesicInterval
  have h0_η : (0 : ℝ) ∈ geodesicInterval I M z X := zero_mem_geodesicInterval
  have hη_geo := (isGeodesicCurveOnFrom_maximalGeodesic z X).isGeodesicCurveOn
  obtain ⟨hη0_raw, hη_vel0_raw⟩ := maximalGeodesic_zero_velocity_heq z X
  have hη0 : η 0 = z := hη0_raw
  have hη_vel0 : (hη0 ▸ curveVelocity I η 0 : TangentSpace I z) = X := hη_vel0_raw
  obtain ⟨⟨tmax, hs_tmax, _, hF_smooth_at, hJ_jacobi_Ioo⟩, hF0_eq, hJ_jacobi_Icc, hJ0,
    ⟨hFs0, hJs⟩, hF_left, hacc_right, henergy_ev⟩ :=
    isJacobiFieldOn_radialVariation hU hz hnez X
  have hIcc_sub_Ioo : Icc (0 : ℝ) s ⊆ Ioo (-tmax) tmax := fun t ht ↦
    ⟨by linarith [ht.1, hs_pos, hs_tmax], ht.2.trans_lt hs_tmax⟩
  have hacc_left : acceleration (leviCivitaConnection I M) (fun ε ↦ F ε 0) 0 = 0 := by
    have hconst : (fun ε ↦ F ε 0) = fun _ ↦ p := funext hF_left
    rw [hconst, acceleration_def, show curveVelocity I (fun _ : ℝ ↦ p) = fun _ ↦
      (0 : TangentSpace I p) from funext fun _ ↦ curveVelocity_const (I := I) p]
    exact alongCurve_zero _ _ _
  have hF0_geod_uIoo : IsGeodesicCurveOn I (F 0) (uIoo 0 s) := by
    rw [uIoo_of_le hs_pos.le]
    exact hJ_jacobi_Ioo.isGeodesicCurveOn.mono isOpen_Ioo.uniqueDiffOn
      (Ioo_subset_Icc_self.trans hIcc_sub_Ioo)
  have hsec_var : HasDerivAt (deriv (fun ε ↦ energy I (F ε) 0 s))
      (geodesicIndexForm I (F 0) (variationField I F) (variationField I F) 0 s) 0 :=
    hasDerivAt_deriv_energy_of_transverse_acceleration_eq_zero
      (fun t ht ↦ (hF_smooth_at t (hIcc_sub_Ioo (uIcc_of_le hs_pos.le ▸ ht))).of_le (by simp))
      hF0_geod_uIoo hacc_left hacc_right
  have hdist_c2 : ContMDiffAt I 𝓘(ℝ) 2 (dist p) z :=
    (contMDiffAt_dist_of_mem_ball_ne hU hz hnez).of_le (by simp)
  have hhess_sq : hessian I (fun q ↦ (dist p q) ^ 2 / (2 * s)) z X X =
      hessian I (dist p) z X X := by
    have hcomp := hessian_comp (I := I) (h := fun t : ℝ ↦ t / (2 * s))
      (f := fun q ↦ (dist p q) ^ 2) (x := z)
      (contDiffAt_id.div_const (2 * s)) (hdist_c2.pow 2) X X
    have hd1 : deriv (fun t : ℝ ↦ t / (2 * s)) ((dist p z) ^ 2) = 1 / (2 * s) := by simp
    have hd2 : deriv (deriv (fun t : ℝ ↦ t / (2 * s))) ((dist p z) ^ 2) = 0 := by
      rw [show deriv (fun t : ℝ ↦ t / (2 * s)) = fun _ ↦ 1 / (2 * s) from funext fun _ ↦ by simp,
        deriv_const]
    change hessian I ((fun t : ℝ ↦ t / (2 * s)) ∘ fun q ↦ (dist p q) ^ 2) z X X = _
    rw [hcomp, hd1, hd2, zero_mul, zero_mul, add_zero, hessian_sq hdist_c2 X X,
      ← inner_mgradient, hX, mul_zero, zero_add]
    change (1 / (2 * s)) * (2 * s * hessian I (dist p) z X X) = hessian I (dist p) z X X
    field_simp [hs_pos.ne']
  have hsec_dist : HasDerivAt (deriv (fun ε ↦ (dist p (η ε)) ^ 2 / (2 * s)))
      (hessian I (dist p) z X X) 0 := by
    have h := hasDerivAt_deriv_comp_geodesicOn_eq_hessian ((hdist_c2.pow 2).div_const (2 * s))
      (hη_open.mem_nhds h0_η) hη_geo hη0
    rwa [hη_vel0, hhess_sq] at h
  have hderiv_ev : deriv (fun ε ↦ (dist p (η ε)) ^ 2 / (2 * s)) =ᶠ[𝓝 (0 : ℝ)]
      deriv (fun ε ↦ energy I (F ε) 0 s) :=
    henergy_ev.symm.eventuallyEq_nhds.mono fun _ h ↦ h.deriv_eq
  have hidx_eq := hsec_dist.unique (hsec_var.congr_of_eventuallyEq hderiv_ev)
  have aux : ∀ (γ₁ : ℝ → M) (hγ₁ : γ₁ = γ) (J₁ : ∀ t, TangentSpace I (γ₁ t)),
      hessian I (dist p) z X X = geodesicIndexForm I γ₁ J₁ J₁ 0 s →
      IsJacobiFieldOn I γ₁ J₁ (Icc 0 s) → J₁ 0 = 0 →
      (∃ h1 : γ₁ s = z, (h1 ▸ J₁ s : TangentSpace I z) = X) →
      ∃ J : ∀ t, TangentSpace I (γ t),
        hessian I (dist p) z X X = geodesicIndexForm I γ J J 0 s ∧
        IsJacobiFieldOn I γ J (Icc 0 s) ∧ J 0 = 0 ∧
        ∃ hγs : γ s = z, (hγs ▸ J s : TangentSpace I z) = X := by
    intro γ₁ hγ₁ J₁ h1 h2 h3 h4; subst hγ₁; exact ⟨J₁, h1, h2, h3, h4⟩
  exact aux (F 0) hF0_eq (variationField I F) hidx_eq hJ_jacobi_Icc hJ0 ⟨hFs0, hJs⟩

/-- **Hessian Upper Comparison Theorem (tangential-orthogonal direction).** Let `Metric.ball 0 r`
be a normal domain at `p`, and let `z ∈ Metric.ball p r` with `z ≠ p`. Let `v = log_p z`,
`u = ‖v‖⁻¹ • v`, and `γ(t) = exp_p(t • u)` be the unit-speed radial geodesic from `p` to `z`
(reaching `z` at `s = dist p z`). Suppose that along `γ((0, s))`, all radial sectional curvatures
containing `γ'(t)` are bounded below by `κ`, and that `0 < κ → dist p z < π / √κ`. Then for
every tangent vector `X : TangentSpace I z` orthogonal to `mgradient I (dist p) z`,
`hessian I (dist p) z X X ≤ curvatureCotangent κ (dist p z) * ‖X‖ ^ 2`. -/
theorem hessian_dist_le_curvatureCotangent_of_inner_eq_zero {p z : M} {r κ : ℝ}
    (hU : IsNormalDomain I M p (Metric.ball 0 r)) (hz : z ∈ Metric.ball p r) (hnez : z ≠ p)
    (hdom : 0 < κ → dist p z < Real.pi / Real.sqrt κ)
    (hK : let v := riemannianLog I M p (Metric.ball 0 r) z
      let u := ‖v‖⁻¹ • v
      ∀ t ∈ Ioo (0 : ℝ) (dist p z),
        ∀ w : TangentSpace I (riemannianExp I M p (t • u)),
          LinearIndependent ℝ ![w, curveVelocity I (fun τ : ℝ ↦ riemannianExp I M p (τ • u)) t] →
          κ ≤ (leviCivitaConnection I M).sectionalCurvature
            (isMetricCompatible_leviCivitaConnection I)
            (riemannianExp I M p (t • u)) w
            (curveVelocity I (fun τ : ℝ ↦ riemannianExp I M p (τ • u)) t))
    {X : TangentSpace I z} (hX : inner ℝ (mgradient I (dist p) z) X = 0) :
    hessian I (dist p) z X X ≤ curvatureCotangent κ (dist p z) * ‖X‖ ^ 2 := by
  set s : ℝ := dist p z
  set v : TangentSpace I p := riemannianLog I M p (Metric.ball 0 r) z
  set u : TangentSpace I p := ‖v‖⁻¹ • v
  obtain ⟨hs_pos, hs_lt, hv_mem, hv_ne, _, _, hu_norm, hsu⟩ := radialLog_unit_spec hU hz hnez
  let γ : ℝ → M := fun t ↦ riemannianExp I M p (t • u)
  obtain ⟨J_raw, hhess_eq_idx_raw, hJ_jac_raw, hJ0_raw, hγs_raw, hJs_raw⟩ :=
    hessian_dist_eq_geodesicIndexForm_radial hU hz hnez hX
  let J : ∀ t, TangentSpace I (γ t) := J_raw
  have hhess_eq_idx : hessian I (dist p) z X X = geodesicIndexForm I γ J J 0 s :=
    hhess_eq_idx_raw
  have hJ_jac : IsJacobiFieldOn I γ J (Icc 0 s) := hJ_jac_raw
  have hJ0 : J 0 = 0 := hJ0_raw
  have hγs : γ s = z := hγs_raw
  have hJs : (hγs ▸ J s : TangentSpace I z) = X := hJs_raw
  have hγ : IsGeodesicCurveOn I γ (Icc 0 s) := hJ_jac.isGeodesicCurveOn
  let x_s : TangentSpace I (γ s) := hγs.symm ▸ X
  have hx_s_eq : J s = x_s := by
    have aux : ∀ (q : M) (hq : q = z) (a : TangentSpace I q),
        (hq ▸ a : TangentSpace I z) = X → a = (hq.symm ▸ X : TangentSpace I q) := by
      intro q hq a h; subst hq; exact h
    exact aux (γ s) hγs (J s) hJs
  let w₀ : TangentSpace I (γ 0) := (geodesicParallelTransport hγ hs_pos.le).symm x_s
  let P : ∀ t, TangentSpace I (γ t) := geodesicParallelSection hγ hs_pos.le w₀
  have hP_smooth : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞
      (fun t ↦ TotalSpace.mk' E (γ t) (P t)) (Icc 0 s) :=
    contMDiffOn_geodesicParallelSection hγ hs_pos.le w₀
  have hP_par : ∀ t ∈ Icc 0 s,
      alongCurveWithin (leviCivitaConnection I M) γ P (Icc 0 s) t = 0 :=
    fun t ht ↦ alongCurveWithin_geodesicParallelSection hγ hs_pos.le w₀ ht
  have hPs : P s = x_s := by
    change geodesicParallelSection hγ hs_pos.le w₀ s = x_s
    rw [← geodesicParallelTransport_apply hγ hs_pos.le w₀]
    exact (geodesicParallelTransport hγ hs_pos.le).apply_symm_apply x_s
  have hX_norm : ‖x_s‖ = ‖X‖ := by
    have aux : ∀ (q : M) (hq : q = z), ‖(hq.symm ▸ X : TangentSpace I q)‖ = ‖X‖ := by
      intro q hq; subst hq; rfl
    exact aux (γ s) hγs
  have hP_norm : ∀ t ∈ Icc 0 s, ‖P t‖ = ‖X‖ := fun t ht ↦ by
    have h1 := norm_geodesicParallelSection hγ hs_pos.le w₀ ht
    have h2 : ‖w₀‖ = ‖x_s‖ := (geodesicParallelTransport hγ hs_pos.le).symm.norm_map x_s
    exact h1.trans (h2.trans hX_norm)
  have hP_orth : ∀ t ∈ Icc 0 s,
      inner ℝ (P t) (curveVelocityWithin I γ (Icc 0 s) t) = 0 := by
    have hvel_s : curveVelocityWithin I γ (Icc 0 s) s = curveVelocity I γ s := by
      have hmd : MDifferentiableAt 𝓘(ℝ, ℝ) I γ s := by
        have hmem : s • u ∈ Metric.ball (0 : TangentSpace I p) r := hsu.symm ▸ hv_mem
        have hray : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, TangentSpace I p) 1 (fun t : ℝ ↦ t • u) s :=
          (contMDiff_iff_contDiff.mpr (contDiff_id.smul contDiff_const)).contMDiffAt
        exact ((contMDiffAt_riemannianExp (hU.subset_expDomain hmem)).of_le (by simp) |>.comp s
          hray).mdifferentiableAt one_ne_zero
      rw [← curveVelocityWithin_univ]
      exact curveVelocityWithin_subset (subset_univ _)
        (uniqueDiffOn_Icc hs_pos s (right_mem_Icc.mpr hs_pos.le)) hmd.mdifferentiableWithinAt
    have hgrad_s : mgradient I (dist p) (γ s) = curveVelocity I γ s :=
      mgradient_dist_eq_curveVelocity hU hu_norm hs_pos hs_lt
    have h0_orth : inner ℝ w₀ (curveVelocityWithin I γ (Icc 0 s) 0) = 0 := by
      have hinner_s := inner_geodesicParallelSection_curveVelocityWithin hγ hs_pos.le w₀
        (right_mem_Icc.mpr hs_pos.le)
      change inner ℝ (P s) (curveVelocityWithin I γ (Icc 0 s) s) =
        inner ℝ w₀ (curveVelocityWithin I γ (Icc 0 s) 0) at hinner_s
      rw [← hinner_s, hPs, hvel_s, ← hgrad_s, real_inner_comm]
      have aux : ∀ (q : M) (hq : q = z),
          inner ℝ (mgradient I (dist p) q) (hq.symm ▸ X : TangentSpace I q) =
            inner ℝ (mgradient I (dist p) z) X := by
        intro q hq; subst hq; rfl
      rw [aux (γ s) hγs, hX]
    intro t ht
    rw [inner_geodesicParallelSection_curveVelocityWithin hγ hs_pos.le w₀ ht, h0_orth]
  have hs_sin_pos : 0 < curvatureSine κ s := TauCeti.curvatureSine_pos hs_pos hdom
  let φ : ℝ → ℝ := fun t ↦ curvatureSine κ t / curvatureSine κ s
  let φ' : ℝ → ℝ := fun t ↦ curvatureCosine κ t / curvatureSine κ s
  let W : ∀ t, TangentSpace I (γ t) := fun t ↦ φ t • P t
  have hφ_d : ∀ t, HasDerivAt φ (φ' t) t := fun t ↦ (hasDerivAt_curvatureSine κ t).div_const _
  have hφ'_d : ∀ t, HasDerivAt φ' (-κ * φ t) t := fun t ↦
    ((hasDerivAt_curvatureCosine κ t).div_const (curvatureSine κ s)).congr_deriv (by
      dsimp only [φ]; ring)
  have hW_smooth : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 1
      (fun t ↦ TotalSpace.mk' E (γ t) (W t)) (Icc 0 s) :=
    ((((contDiff_curvatureSine κ).div_const (curvatureSine κ s)).of_le
      (by simp)).contMDiff.contMDiffOn).smul_totalSpace (hP_smooth.of_le (by simp))
  have hW0 : W 0 = 0 := by simp [W, φ]
  have hWs : J s = W s := by
    have hφs : φ s = 1 := div_self hs_sin_pos.ne'
    rw [hx_s_eq, ← hPs]; simp [W, hφs]
  have hlt_conj : ENNReal.ofReal s < firstConjugateTime I M p u :=
    lt_firstConjugateTime_of_isNormalDomain_ball hU hv_ne hs_pos hs_lt
  have hidx_le := geodesicIndexForm_jacobi_le hs_pos (hsu.symm ▸ hU.subset_expDomain hv_mem)
    hlt_conj hW_smooth hW0 hJ_jac hJ0 hWs
  rw [← hhess_eq_idx] at hidx_le
  have hP_coord : ∀ t ∈ Icc 0 s,
      DifferentiableWithinAt ℝ (sectionCoord ℝ (F := E) γ P (γ t)) (Icc 0 s) t := fun t ht ↦
    differentiableWithinAt_sectionCoord γ P ((hP_smooth t ht).mdifferentiableWithinAt (by simp))
      (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) _)
  have hDW : ∀ t ∈ Icc 0 s,
      alongCurveWithin (leviCivitaConnection I M) γ W (Icc 0 s) t = φ' t • P t := fun t ht ↦ by
    rw [alongCurveWithin_smul (leviCivitaConnection I M) γ P φ (Icc 0 s)
        (hφ_d t).differentiableAt.differentiableWithinAt (hP_coord t ht),
      (hφ_d t).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hs_pos t ht),
      hP_par t ht, smul_zero, add_zero]
  let curv : ℝ → ℝ := fun t ↦
    inner ℝ ((leviCivitaConnection I M).curvatureTensor (γ t) (P t)
      (curveVelocityWithin I γ (Icc 0 s) t) (curveVelocityWithin I γ (Icc 0 s) t)) (P t)
  have hidx_W : geodesicIndexForm I γ W W 0 s =
      ∫ t in (0 : ℝ)..s, ((φ' t) ^ 2 * ‖X‖ ^ 2 - (φ t) ^ 2 * curv t) := by
    rw [geodesicIndexForm_def, uIcc_of_le hs_pos.le]
    refine intervalIntegral.integral_congr fun t ht_u ↦ ?_
    have ht : t ∈ Icc 0 s := uIcc_of_le hs_pos.le ▸ ht_u
    rw [hDW t ht, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
      hP_norm t ht]
    dsimp only [W, curv]
    simp only [map_smul, LinearMap.smul_apply, real_inner_smul_left, real_inner_smul_right]
    ring
  have hcurv_cont : ContinuousOn curv (Icc 0 s) := by
    have hvel : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 0
        (fun t ↦ TotalSpace.mk' E (γ t) (curveVelocityWithin I γ (Icc 0 s) t)) (Icc 0 s) :=
      (hγ.contMDiffOn_infty.contMDiffOn_curveVelocityLiftWithin (m := 0) (by norm_num)
        (uniqueDiffOn_Icc hs_pos).uniqueMDiffOn).congr fun t _ ↦
        (curveVelocityLiftWithin_apply γ (Icc 0 s) t).symm
    have hR := contMDiffOn_curvatureTensor_sectionAlong (leviCivitaConnection I M) (n := 0)
      (hP_smooth.of_le (by norm_num)) hvel hvel
    exact continuousOn_inner_sectionAlong hR.continuousOn hP_smooth.continuousOn
  have hcurv_lb : ∀ t ∈ Ioo 0 s, κ * ‖X‖ ^ 2 ≤ curv t := fun t ht ↦ by
    have hvel_eq : curveVelocityWithin I γ (Icc 0 s) t = curveVelocity I γ t :=
      curveVelocityWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)
    have hspeed : ‖curveVelocity I γ t‖ = 1 := by
      have hgeod_t : t ∈ geodesicInterval I M p u := by
        rw [mem_geodesicInterval_iff_smul_mem_expDomain]
        have hmem : t • u ∈ Metric.ball (0 : TangentSpace I p) r := by
          rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos ht.1, hu_norm, mul_one]
          exact ht.2.trans hs_lt
        exact hU.subset_expDomain hmem
      have hγ_max : γ = maximalGeodesic I M p u := funext fun τ ↦ riemannianExp_smul p u τ
      rw [hγ_max, ← curveVelocityWithin_of_mem_nhds (isOpen_geodesicInterval.mem_nhds hgeod_t),
        norm_curveVelocityWithin_maximalGeodesic hgeod_t, hu_norm]
    have hKt : ∀ w : TangentSpace I (γ t), LinearIndependent ℝ ![w, curveVelocity I γ t] →
        κ ≤ (leviCivitaConnection I M).sectionalCurvature
          (isMetricCompatible_leviCivitaConnection I) (γ t) w (curveVelocity I γ t) :=
      hK t ht
    have hnum := ((leviCivitaConnection I M).forall_le_sectionalCurvature_fixed_iff
      (isMetricCompatible_leviCivitaConnection I) (γ t) (curveVelocity I γ t) κ).mp hKt (P t)
    have hdet : (Matrix.gram ℝ ![P t, curveVelocity I γ t]).det = ‖X‖ ^ 2 := by
      rw [Matrix.real_det_gram_fin_two, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
        hspeed, one_pow, mul_one, hP_norm t (Ioo_subset_Icc_self ht), ← hvel_eq,
        hP_orth t (Ioo_subset_Icc_self ht), zero_pow two_ne_zero, sub_zero]
    dsimp only [curv]
    rw [hvel_eq, ← hdet]
    exact hnum
  have hint_lhs : IntervalIntegrable (fun t ↦ (φ' t) ^ 2 * ‖X‖ ^ 2 - (φ t) ^ 2 * curv t)
      volume 0 s := by
    have hφc : Continuous φ := (contDiff_curvatureSine κ).continuous.div_const _
    have hφ'c : Continuous φ' := (contDiff_curvatureCosine κ).continuous.div_const _
    exact (((hφ'c.pow 2).mul_const (‖X‖ ^ 2)).continuousOn.sub
      ((hφc.pow 2).continuousOn.mul hcurv_cont)).intervalIntegrable_of_Icc hs_pos.le
  have hint_rhs : IntervalIntegrable (fun t ↦ ((φ' t) ^ 2 - κ * (φ t) ^ 2) * ‖X‖ ^ 2)
      volume 0 s :=
    (((((contDiff_curvatureCosine κ).continuous.div_const _).pow 2).sub
      (continuous_const.mul
        (((contDiff_curvatureSine κ).continuous.div_const _).pow 2))).mul_const
      (‖X‖ ^ 2)).intervalIntegrable 0 s
  have hmono_int : ∫ t in (0 : ℝ)..s, ((φ' t) ^ 2 * ‖X‖ ^ 2 - (φ t) ^ 2 * curv t) ≤
      ∫ t in (0 : ℝ)..s, ((φ' t) ^ 2 - κ * (φ t) ^ 2) * ‖X‖ ^ 2 := by
    refine intervalIntegral.integral_mono_on_of_le_Ioo hs_pos.le hint_lhs hint_rhs fun t ht ↦ ?_
    have h1 := mul_le_mul_of_nonneg_left (hcurv_lb t ht) (sq_nonneg (φ t))
    linarith
  have hftc : ∫ t in (0 : ℝ)..s, ((φ' t) ^ 2 - κ * (φ t) ^ 2) = curvatureCotangent κ s := by
    have hderiv : ∀ t ∈ uIcc (0 : ℝ) s,
        HasDerivAt (fun τ ↦ φ τ * φ' τ) ((φ' t) ^ 2 - κ * (φ t) ^ 2) t := fun t _ ↦
      ((hφ_d t).mul (hφ'_d t)).congr_deriv (by ring)
    have hint0 : IntervalIntegrable (fun t ↦ (φ' t) ^ 2 - κ * (φ t) ^ 2) volume 0 s :=
      ((((contDiff_curvatureCosine κ).continuous.div_const _).pow 2).sub
        (continuous_const.mul
          (((contDiff_curvatureSine κ).continuous.div_const _).pow 2))).intervalIntegrable 0 s
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint0]
    have hφ0 : φ 0 = 0 := by simp [φ]
    have hφs : φ s = 1 := div_self hs_sin_pos.ne'
    rw [hφ0, hφs, zero_mul, sub_zero, one_mul, curvatureCotangent_def]
  rw [hidx_W] at hidx_le
  refine hidx_le.trans (hmono_int.trans_eq ?_)
  rw [intervalIntegral.integral_mul_const, hftc]

/-- **Hessian Upper Comparison Theorem (all tangent directions).** Under the hypotheses of
`hessian_dist_le_curvatureCotangent_of_inner_eq_zero`, for every tangent vector
`v : TangentSpace I z`,
`hessian I (dist p) z v v` is bounded above by
`curvatureCotangent κ (dist p z) * (‖v‖ ^ 2 - ⟪mgradient I (dist p) z, v⟫ ^ 2)`. -/
theorem hessian_dist_le_curvatureCotangent_sub_sq {p z : M} {r κ : ℝ}
    (hU : IsNormalDomain I M p (Metric.ball 0 r)) (hz : z ∈ Metric.ball p r) (hnez : z ≠ p)
    (hdom : 0 < κ → dist p z < Real.pi / Real.sqrt κ)
    (hK : let v := riemannianLog I M p (Metric.ball 0 r) z
      let u := ‖v‖⁻¹ • v
      ∀ t ∈ Ioo (0 : ℝ) (dist p z),
        ∀ w : TangentSpace I (riemannianExp I M p (t • u)),
          LinearIndependent ℝ ![w, curveVelocity I (fun τ : ℝ ↦ riemannianExp I M p (τ • u)) t] →
          κ ≤ (leviCivitaConnection I M).sectionalCurvature
            (isMetricCompatible_leviCivitaConnection I)
            (riemannianExp I M p (t • u)) w
            (curveVelocity I (fun τ : ℝ ↦ riemannianExp I M p (τ • u)) t))
    (v : TangentSpace I z) :
    hessian I (dist p) z v v ≤
      curvatureCotangent κ (dist p z) * (‖v‖ ^ 2 - (inner ℝ (mgradient I (dist p) z) v) ^ 2) := by
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  set g : TangentSpace I z := mgradient I (dist p) z
  set c : ℝ := inner ℝ g v
  set X : TangentSpace I z := v - c • g
  have hg1 : ‖g‖ = 1 := norm_mgradient_dist_eq_one hU hz hnez
  have hg_inner : inner ℝ g g = 1 := by rw [real_inner_self_eq_norm_sq, hg1, one_pow]
  have hX_orth : inner ℝ g X = 0 := by
    dsimp only [X, c]
    rw [inner_sub_right, real_inner_smul_right, hg_inner, mul_one, sub_self]
  have hX_norm_sq : ‖X‖ ^ 2 = ‖v‖ ^ 2 - c ^ 2 := by
    dsimp only [X]
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, hg1, mul_one, sq_abs,
      real_inner_smul_right, real_inner_comm g v]
    change ‖v‖ ^ 2 - 2 * (c * c) + c ^ 2 = ‖v‖ ^ 2 - c ^ 2
    ring
  have hdist_c2 : ContMDiffAt I 𝓘(ℝ) 2 (dist p) z :=
    (contMDiffAt_dist_of_mem_ball_ne hU hz hnez).of_le (by simp)
  have hv_eq : v = X + c • g := by dsimp only [X]; abel
  have hhess_eq : hessian I (dist p) z v v = hessian I (dist p) z X X := by
    have hgX : hessian I (dist p) z g X = 0 := hessian_dist_mgradient_eq_zero hU hz hnez X
    have hXg : hessian I (dist p) z X g = 0 := (hessian_symm z hdist_c2 X g).trans hgX
    have hgg : hessian I (dist p) z g g = 0 := hessian_dist_mgradient_eq_zero hU hz hnez g
    conv_lhs => rw [hv_eq]
    rw [hessian_add_left, hessian_add_right, hessian_add_right, hessian_smul_left,
      hessian_smul_left, hessian_smul_right, hessian_smul_right, hgX, hXg, hgg]
    ring
  rw [hhess_eq, ← hX_norm_sq]
  exact hessian_dist_le_curvatureCotangent_of_inner_eq_zero hU hz hnez hdom hK hX_orth

end HessianUpperComparison

/-! ### 3. Smooth half-squared distance on a normal ball and Hessian upper bounds -/

section HalfDistSqOnNormalBall

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

variable (I M) in
/-- **Smooth half-squared distance on a normal ball.** Defined as
`‖riemannianLog I M p (Metric.ball 0 r) q‖ ^ 2 / 2`. When `Metric.ball 0 r` is a normal domain at
`p`, this agrees with `(dist p q) ^ 2 / 2` throughout `Metric.ball p r` and is `C^∞` everywhere on
the ball, including at the center `p`. -/
def halfDistSqOnNormalBall (p : M) (r : ℝ) (q : M) : ℝ :=
  ‖riemannianLog I M p (Metric.ball 0 r) q‖ ^ 2 / 2

/-- Unfolding identity for `halfDistSqOnNormalBall`. -/
theorem halfDistSqOnNormalBall_def (p : M) (r : ℝ) (q : M) :
    halfDistSqOnNormalBall I M p r q =
      ‖riemannianLog I M p (Metric.ball 0 r) q‖ ^ 2 / 2 := by
  rfl

/-- `halfDistSqOnNormalBall` is `C^∞` on the normal neighborhood `exp_p '' Metric.ball 0 r`,
including at the center `p`. -/
theorem contMDiffOn_halfDistSqOnNormalBall_image {r : ℝ} {p : M}
    (hU : IsNormalDomain I M p (Metric.ball 0 r)) :
    ContMDiffOn I 𝓘(ℝ) ∞ (halfDistSqOnNormalBall I M p r)
      (riemannianExp I M p '' Metric.ball 0 r) :=
  ((contDiff_norm_sq ℝ).div_const 2).contMDiff.comp_contMDiffOn hU.contMDiffOn_riemannianLog

/-- Helper: local equality of `hessian` for two functions agreeing on a neighborhood of `q` when
the first is `C²` at `q`. -/
private theorem hessian_eq_of_eventuallyEq {f g : M → ℝ} {q : M}
    (hf : ContMDiffAt I 𝓘(ℝ) 2 f q)
    (hfg : f =ᶠ[𝓝 q] g) (v w : TangentSpace I q) :
    hessian I f q v w = hessian I g q v w := by
  let _ : IsManifold I (1 + 1) M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hGf : MDiffAt (T% (mgradient I f)) q :=
    (contMDiffAt_mgradient (n := 1) (by simpa only [one_add_one_eq_two] using hf)).mdifferentiableAt
      one_ne_zero
  rw [← I.hessianForm_apply, ← I.hessianForm_apply, I.hessianForm_congr_of_eventuallyEq hGf hfg]

variable [I.Boundaryless]

/-- At the center `p` of a normal ball, `halfDistSqOnNormalBall` vanishes. -/
@[simp]
theorem halfDistSqOnNormalBall_self {r : ℝ} {p : M}
    (hU : IsNormalDomain I M p (Metric.ball 0 r)) :
    halfDistSqOnNormalBall I M p r p = 0 := by
  rw [halfDistSqOnNormalBall_def, hU.riemannianLog_self, norm_zero, zero_pow two_ne_zero, zero_div]

/-- At the center `p` of a normal ball, the Riemannian gradient of `halfDistSqOnNormalBall`
vanishes. -/
theorem mgradient_halfDistSqOnNormalBall_self {r : ℝ} {p : M}
    (hU : IsNormalDomain I M p (Metric.ball 0 r)) :
    mgradient I (halfDistSqOnNormalBall I M p r) p = 0 := by
  let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  have hlog : MDifferentiableAt I 𝓘(ℝ, TangentSpace I p)
      (riemannianLog I M p (Metric.ball 0 r)) p :=
    hU.mdifferentiableAt_riemannianLog hU.self_mem_image
  let g : M → ℝ := fun q ↦ ‖riemannianLog I M p (Metric.ball 0 r) q‖ ^ 2
  have hsq_mdiff : MDifferentiableAt I 𝓘(ℝ) g p :=
    ((contDiff_norm_sq ℝ (n := 2)).contMDiff.mdifferentiable two_ne_zero _).comp p hlog
  have hsq_grad : mgradient I g p = 0 := by
    rw [mgradient_eq_zero_iff]
    ext v
    simpa only [g, Function.comp_def, fderiv_norm_sq_apply, hU.riemannianLog_self, map_zero,
      smul_zero, zero_apply] using
      mvfderiv_comp_apply_of_differentiableAt (φ := fun z : TangentSpace I p ↦ ‖z‖ ^ 2)
        ((contDiff_norm_sq ℝ (n := 2)).differentiable two_ne_zero).differentiableAt hlog v
  have hhalf_diff : DifferentiableAt ℝ (fun t : ℝ ↦ t / 2) (g p) :=
    differentiableAt_id.div_const 2
  change mgradient I ((fun t : ℝ ↦ t / 2) ∘ g) p = 0
  rw [mgradient_comp_deriv (f := g) hhalf_diff hsq_mdiff, hsq_grad, smul_zero]

/-- At the center `p` of a normal ball, the Riemannian Hessian of `halfDistSqOnNormalBall` equals
the Riemannian metric `inner ℝ`. -/
theorem hessian_halfDistSqOnNormalBall_self {r : ℝ} {p : M}
    (hU : IsNormalDomain I M p (Metric.ball 0 r)) (v w : TangentSpace I p) :
    hessian I (halfDistSqOnNormalBall I M p r) p v w = inner ℝ v w := by
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let g : M → ℝ := fun q ↦ ‖riemannianLog I M p (Metric.ball 0 r) q‖ ^ 2
  have hlog_c2 : ContMDiffAt I 𝓘(ℝ, TangentSpace I p) 2
      (riemannianLog I M p (Metric.ball 0 r)) p :=
    (hU.contMDiffOn_riemannianLog.contMDiffAt (hU.isOpen_image.mem_nhds hU.self_mem_image)).of_le
      (by simp)
  have hsq_c2 : ContMDiffAt I 𝓘(ℝ) 2 g p :=
    (contDiff_norm_sq ℝ).contDiffAt.contMDiffAt.comp p hlog_c2
  have hmvf_log : ∀ u : TangentSpace I p,
      mvfderiv I (riemannianLog I M p (Metric.ball 0 r)) p u = u := fun u ↦ by
    have hcomp := DFunLike.congr_fun
      (hU.mfderiv_riemannianLog_comp_mfderiv_riemannianExp hU.zero_mem) u
    change (mfderiv I 𝓘(ℝ, TangentSpace I p) (riemannianLog I M p (Metric.ball 0 r))
        (riemannianExp I M p 0))
        ((mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) 0) u) = u at hcomp
    have htr : ∀ q : M, q = p →
        (mfderiv I 𝓘(ℝ, TangentSpace I p) (riemannianLog I M p (Metric.ball 0 r)) q)
          (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) 0 u) = u →
        mvfderiv I (riemannianLog I M p (Metric.ball 0 r)) p u = u := by
      intro q hq h
      subst hq
      rw [mfderiv_riemannianExp_apply_zero _ u] at h
      exact h
    exact htr (riemannianExp I M p 0) (riemannianExp_zero p) hcomp
  have hmvf_sq : mvfderiv I g p v = 0 := by
    simpa only [g, Function.comp_def, fderiv_norm_sq_apply, hU.riemannianLog_self, map_zero,
      smul_zero, zero_apply] using
      mvfderiv_comp_apply_of_differentiableAt (φ := fun z : TangentSpace I p ↦ ‖z‖ ^ 2)
        ((contDiff_norm_sq ℝ (n := 2)).differentiable two_ne_zero).differentiableAt
        (hlog_c2.mdifferentiableAt two_ne_zero) v
  have hhess_sq : hessian I g p v w = 2 * inner ℝ v w := by
    rw [hessian_norm_sq_comp_of_eq_zero hlog_c2 BoundarylessManifold.isInteriorPoint
      hU.riemannianLog_self v w, hmvf_log v, hmvf_log w]
  have hhalf_c2 : ContDiffAt ℝ 2 (fun t : ℝ ↦ t / 2) (g p) := contDiffAt_id.div_const 2
  have hd1 : deriv (fun t : ℝ ↦ t / 2) (g p) = 1 / 2 := by simp
  have hd2 : deriv (deriv (fun t : ℝ ↦ t / 2)) (g p) = 0 := by
    rw [show deriv (fun t : ℝ ↦ t / 2) = fun _ ↦ (1 / 2 : ℝ) from funext fun _ ↦ by simp,
      deriv_const]
  change hessian I ((fun t : ℝ ↦ t / 2) ∘ g) p v w = inner ℝ v w
  rw [hessian_comp (I := I) (f := g) hhalf_c2 hsq_c2 v w, hd1, hd2, hmvf_sq, mul_zero, zero_mul,
    add_zero, hhess_sq]
  ring

variable [IsRiemannianManifold I M]

/-- On the metric ball `Metric.ball p r`, `halfDistSqOnNormalBall` equals `(dist p q) ^ 2 / 2`. -/
theorem halfDistSqOnNormalBall_eq_dist_sq_div_two {r : ℝ} {p q : M}
    (hU : IsNormalDomain I M p (Metric.ball 0 r)) (hq : q ∈ Metric.ball p r) :
    halfDistSqOnNormalBall I M p r q = (dist p q) ^ 2 / 2 := by
  rw [halfDistSqOnNormalBall_def, norm_riemannianLog_eq_dist hU hq]

/-- `halfDistSqOnNormalBall I M p r` is `C^∞` on the entire metric ball `Metric.ball p r`,
including at the center `p`. -/
theorem contMDiffOn_halfDistSqOnNormalBall {r : ℝ} {p : M}
    (hU : IsNormalDomain I M p (Metric.ball 0 r)) :
    ContMDiffOn I 𝓘(ℝ) ∞ (halfDistSqOnNormalBall I M p r) (Metric.ball p r) :=
  (contMDiffOn_halfDistSqOnNormalBall_image hU).mono
    fun _ hq ↦ mem_image_riemannianExp_ball_of_mem_ball hU hq

/-- Away from the center `p` in a normal ball `Metric.ball p r`, the gradient of
`halfDistSqOnNormalBall` is `dist p q • mgradient I (dist p) q`. -/
theorem mgradient_halfDistSqOnNormalBall_of_ne {r : ℝ} {p q : M}
    (hU : IsNormalDomain I M p (Metric.ball 0 r)) (hq : q ∈ Metric.ball p r) (hne : q ≠ p) :
    mgradient I (halfDistSqOnNormalBall I M p r) q = dist p q • mgradient I (dist p) q := by
  let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  have hev : halfDistSqOnNormalBall I M p r =ᶠ[𝓝 q]
      (fun t : ℝ ↦ t ^ 2 / 2) ∘ dist p := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hq] with x hx
    exact halfDistSqOnNormalBall_eq_dist_sq_div_two hU hx
  have hdist_mdiff : MDifferentiableAt I 𝓘(ℝ) (dist p) q :=
    (contMDiffAt_dist_of_mem_ball_ne hU hq hne).mdifferentiableAt (by simp)
  have hgrad_eq : mgradient I (halfDistSqOnNormalBall I M p r) q =
      mgradient I ((fun t : ℝ ↦ t ^ 2 / 2) ∘ dist p) q := by
    refine ext_inner_right ℝ fun v ↦ ?_
    rw [inner_mgradient, inner_mgradient, hev.mvfderiv_eq]
  have hd : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) (dist p q) (dist p q) := by
    convert (hasDerivAt_pow 2 (dist p q)).div_const 2 using 1
    ring
  rw [hgrad_eq, mgradient_comp_hasDerivAt hd hdist_mdiff]

/-- Throughout a normal ball `Metric.ball p r` (including at `q = p`), the norm of the gradient of
`halfDistSqOnNormalBall` equals `dist p q`. -/
theorem norm_mgradient_halfDistSqOnNormalBall {r : ℝ} {p q : M}
    (hU : IsNormalDomain I M p (Metric.ball 0 r)) (hq : q ∈ Metric.ball p r) :
    ‖mgradient I (halfDistSqOnNormalBall I M p r) q‖ = dist p q := by
  rcases eq_or_ne q p with rfl | hne
  · rw [mgradient_halfDistSqOnNormalBall_self hU, norm_zero, dist_self]
  · rw [mgradient_halfDistSqOnNormalBall_of_ne hU hq hne, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg dist_nonneg, norm_mgradient_dist_eq_one hU hq hne, mul_one]

/-- Along the constant-speed radial geodesic `γ(τ) = exp_p(τ • log_p q)` on a normal ball
`Metric.ball p r`, one has `γ 0 = p`, `γ 1 = q`, and the Riemannian gradient of
`halfDistSqOnNormalBall` at `γ 1` equals the terminal velocity `curveVelocity I γ 1`. -/
theorem mgradient_halfDistSqOnNormalBall_eq_curveVelocity {r : ℝ} {p q : M}
    (hU : IsNormalDomain I M p (Metric.ball 0 r)) (hq : q ∈ Metric.ball p r) :
    let v : TangentSpace I p := riemannianLog I M p (Metric.ball 0 r) q
    let γ : ℝ → M := fun τ ↦ riemannianExp I M p (τ • v)
    γ 0 = p ∧ γ 1 = q ∧
      mgradient I (halfDistSqOnNormalBall I M p r) (γ 1) = curveVelocity I γ 1 := by
  intro v γ
  have hq_img := mem_image_riemannianExp_ball_of_mem_ball hU hq
  have hv_mem : v ∈ Metric.ball (0 : TangentSpace I p) r := riemannianLog_mem hq_img
  have hγ0 : γ 0 = p := by dsimp only [γ]; rw [zero_smul, riemannianExp_zero]
  have hγ1 : γ 1 = q := by
    dsimp only [γ, v]; rw [one_smul, riemannianExp_riemannianLog hq_img]
  refine ⟨hγ0, hγ1, ?_⟩
  rcases eq_or_ne q p with hqp | hne
  · have hv0 : v = 0 := by dsimp only [v]; rw [hqp]; exact hU.riemannianLog_self
    have hconst : γ = fun _ ↦ p := funext fun τ ↦ by
      dsimp only [γ]; rw [hv0, smul_zero, riemannianExp_zero]
    have hgrad0 : mgradient I (halfDistSqOnNormalBall I M p r) (γ 1) = 0 := by
      have aux : ∀ z : M, z = p → mgradient I (halfDistSqOnNormalBall I M p r) z = 0 := by
        intro z hz; subst hz; exact mgradient_halfDistSqOnNormalBall_self hU
      exact aux (γ 1) (hγ1.trans hqp)
    rw [hgrad0]
    conv_rhs => rw [hconst]
    exact (curveVelocity_const p).symm
  · have hv1_mem : (1 : ℝ) • v ∈ Metric.ball (0 : TangentSpace I p) r := by
      simpa only [one_smul] using hv_mem
    have hv_ne : v ≠ 0 := (riemannianLog_eq_zero_iff_of_mem_ball hU hq).not.mpr hne
    have hv1_ne : (1 : ℝ) • v ≠ 0 := by simpa only [one_smul] using hv_ne
    have hv1_norm : ‖(1 : ℝ) • v‖ = dist p (γ 1) := by
      rw [one_smul, hγ1]; exact norm_riemannianLog_eq_dist hU hq
    have hv_pos : 0 < ‖(1 : ℝ) • v‖ := norm_pos_iff.mpr hv1_ne
    have hsmul : ‖(1 : ℝ) • v‖ • (‖(1 : ℝ) • v‖⁻¹ • ((1 : ℝ) • v)) = v := by
      rw [smul_inv_smul₀ hv_pos.ne', one_smul]
    rw [mgradient_halfDistSqOnNormalBall_of_ne hU (hγ1.symm ▸ hq) (hγ1.symm ▸ hne), ← hv1_norm]
    dsimp only [γ]
    rw [mgradient_dist_riemannianExp hU hv1_mem hv1_ne]
    let L : TangentSpace I p →L[ℝ] TangentSpace I (riemannianExp I M p ((1 : ℝ) • v)) :=
      mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) ((1 : ℝ) • v)
    have hL : ‖(1 : ℝ) • v‖ • L (‖(1 : ℝ) • v‖⁻¹ • ((1 : ℝ) • v)) = L v := by
      rw [← L.map_smul, hsmul]
    exact hL.trans (curveVelocity_riemannianExp_smul (hU.subset_expDomain hv1_mem)).symm

/-- **Radial geodesic convexity inequality via `halfDistSqOnNormalBall`.** If `q ∈ Metric.ball p r`
lies in a normal ball at `p`, `f : M → ℝ` is differentiable at `q`, and `f` is convex on `[0, 1]`
along the radial geodesic `τ ↦ exp_p(τ • log_p q)` from `p` to `q`, then
`f q - f p ≤ ⟪mgradient I f q, mgradient I (halfDistSqOnNormalBall I M p r) q⟫`. -/
theorem sub_le_inner_mgradient_halfDistSqOnNormalBall_of_convexOn {r : ℝ} {p q : M} {f : M → ℝ}
    (hU : IsNormalDomain I M p (Metric.ball 0 r)) (hq : q ∈ Metric.ball p r)
    (hf : MDifferentiableAt I 𝓘(ℝ) f q)
    (hconv : ConvexOn ℝ (Icc (0 : ℝ) 1)
      (f ∘ fun τ : ℝ ↦ riemannianExp I M p (τ • riemannianLog I M p (Metric.ball 0 r) q))) :
    f q - f p ≤
      inner ℝ (mgradient I f q) (mgradient I (halfDistSqOnNormalBall I M p r) q) := by
  let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  set v : TangentSpace I p := riemannianLog I M p (Metric.ball 0 r) q
  set γ : ℝ → M := fun τ ↦ riemannianExp I M p (τ • v)
  obtain ⟨hγ0_raw, hγ1_raw, hgrad_raw⟩ := mgradient_halfDistSqOnNormalBall_eq_curveVelocity hU hq
  have hγ0 : γ 0 = p := hγ0_raw
  have hγ1 : γ 1 = q := hγ1_raw
  have hgrad : mgradient I (halfDistSqOnNormalBall I M p r) (γ 1) = curveVelocity I γ 1 :=
    hgrad_raw
  have hv1_exp : (1 : ℝ) • v ∈ expDomain I M p := by
    apply hU.subset_expDomain
    simpa only [one_smul] using riemannianLog_mem (mem_image_riemannianExp_ball_of_mem_ball hU hq)
  have hγ_mdiff : MDifferentiableAt 𝓘(ℝ, ℝ) I γ 1 := by
    have hray : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, TangentSpace I p) ∞ (fun τ : ℝ ↦ τ • v) 1 :=
      (contDiff_id.smul contDiff_const).contMDiff.contMDiffAt
    exact ((contMDiffAt_riemannianExp hv1_exp).comp 1 hray).mdifferentiableAt (by simp)
  set d : ℝ := inner ℝ (mgradient I f q) (mgradient I (halfDistSqOnNormalBall I M p r) q)
  have hd_eq : mvfderiv I f (γ 1) (curveVelocity I γ 1) = d := by
    rw [← inner_mgradient, ← hgrad]
    have aux : ∀ z : M, z = q →
        inner ℝ (mgradient I f z) (mgradient I (halfDistSqOnNormalBall I M p r) z) = d := by
      intro z hz; subst hz; rfl
    exact aux (γ 1) hγ1
  have hφ_deriv : HasDerivAt (f ∘ γ) d 1 := by
    rw [← hd_eq]
    have hf1 : MDifferentiableAt I 𝓘(ℝ) f (γ 1) := by rw [hγ1]; exact hf
    exact hasDerivAt_comp_curve hf1 (hasMFDerivAt_curveVelocity hγ_mdiff)
  have hrev : HasDerivAt (fun t : ℝ ↦ (f ∘ γ) (1 - t)) (-d) 0 := by
    have hsub : HasDerivAt (fun t : ℝ ↦ (1 : ℝ) - t) (-1) 0 := by
      convert (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hasDerivAt_id' (0 : ℝ)) using 1
      ring
    have hφ10 : HasDerivAt (f ∘ γ) d ((1 : ℝ) - 0) := by simpa only [sub_zero] using hφ_deriv
    simpa only [Function.comp_def, mul_neg, mul_one] using hφ10.comp (0 : ℝ) hsub
  have hmono_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] (0 : ℝ) :=
    nhdsWithin_mono 0 (fun _ (hx : _ ∈ Ioi (0 : ℝ)) ↦ ne_of_gt hx)
  have htend : Tendsto (fun t : ℝ ↦ -(t⁻¹ • ((f ∘ γ) (1 - (0 + t)) - (f ∘ γ) (1 - 0))))
      (𝓝[>] (0 : ℝ)) (𝓝 d) := by
    simpa only [neg_neg] using
      ((hasDerivAt_iff_tendsto_slope_zero.mp hrev).mono_left hmono_nhds).neg
  have hsec : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      f q - f p ≤ -(t⁻¹ • ((f ∘ γ) (1 - (0 + t)) - (f ∘ γ) (1 - 0))) := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have hcvx := hconv.2 (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
      ht.1.le (sub_nonneg.mpr ht.2.le) (add_sub_cancel t 1)
    simp only [smul_eq_mul, mul_zero, zero_add, mul_one, Function.comp_apply, sub_zero] at hcvx ⊢
    rw [hγ0, hγ1] at hcvx
    rw [hγ1]
    have hdiff : t * (f q - f p) ≤ f q - f (γ (1 - t)) := by linarith
    have hinv_pos : 0 < t⁻¹ := inv_pos.mpr ht.1
    have hmul := mul_le_mul_of_nonneg_left hdiff hinv_pos.le
    rw [inv_mul_cancel_left₀ ht.1.ne'] at hmul
    linarith
  exact ge_of_tendsto htend hsec

/-- **Unified Hessian Upper Comparison for `halfDistSqOnNormalBall` across an entire normal ball.**
Suppose `Metric.ball 0 r` is a normal domain at `p`, `0 < κ → r ≤ π / √κ`, and every radial
sectional curvature along every unit-speed radial geodesic inside `Metric.ball p r` is bounded below
by `κ`. Then for every `q ∈ Metric.ball p r` (including `q = p`, where `dist p p = 0` gives
`max 1 (dist p p * curvatureCotangent κ (dist p p)) = 1`) and every `v : TangentSpace I q`,
`hessian I (halfDistSqOnNormalBall I M p r) q v v ≤
max 1 (dist p q * curvatureCotangent κ (dist p q)) * ‖v‖ ^ 2`. -/
theorem hessian_halfDistSqOnNormalBall_le {κ r : ℝ} {p q : M}
    (hU : IsNormalDomain I M p (Metric.ball 0 r))
    (hdom : 0 < κ → r ≤ Real.pi / Real.sqrt κ)
    (hK : ∀ u : TangentSpace I p, ‖u‖ = 1 → ∀ t ∈ Ioo (0 : ℝ) r,
      ∀ w : TangentSpace I (riemannianExp I M p (t • u)),
        LinearIndependent ℝ ![w, curveVelocity I (fun τ : ℝ ↦ riemannianExp I M p (τ • u)) t] →
        κ ≤ (leviCivitaConnection I M).sectionalCurvature
          (isMetricCompatible_leviCivitaConnection I)
          (riemannianExp I M p (t • u)) w
          (curveVelocity I (fun τ : ℝ ↦ riemannianExp I M p (τ • u)) t))
    (hq : q ∈ Metric.ball p r) (v : TangentSpace I q) :
    hessian I (halfDistSqOnNormalBall I M p r) q v v ≤
      max 1 (dist p q * curvatureCotangent κ (dist p q)) * ‖v‖ ^ 2 := by
  rcases eq_or_ne q p with rfl | hne
  · simp only [dist_self, zero_mul, max_eq_left zero_le_one, one_mul]
    rw [hessian_halfDistSqOnNormalBall_self hU v v, real_inner_self_eq_norm_sq]
  · let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
    let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
      IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
    set s : ℝ := dist p q
    have hpos : 0 < s := dist_pos.mpr hne.symm
    have hlt : s < r := by simpa only [s, dist_comm] using Metric.mem_ball.mp hq
    have hdom_q : 0 < κ → s < Real.pi / Real.sqrt κ := fun hκ ↦ hlt.trans_le (hdom hκ)
    have hpot_c2 : ContMDiffAt I 𝓘(ℝ) 2 (halfDistSqOnNormalBall I M p r) q :=
      ((contMDiffOn_halfDistSqOnNormalBall hU).contMDiffAt
        (Metric.isOpen_ball.mem_nhds hq)).of_le (by simp)
    have hdist_c2 : ContMDiffAt I 𝓘(ℝ) 2 (dist p) q :=
      (contMDiffAt_dist_of_mem_ball_ne hU hq hne).of_le (by simp)
    let f : ℝ → ℝ := fun t ↦ t ^ 2 / 2
    have hf_c2 : ContDiffAt ℝ 2 f (dist p q) := (contDiff_id.pow 2 |>.div_const 2).contDiffAt
    have hev : halfDistSqOnNormalBall I M p r =ᶠ[𝓝 q] f ∘ dist p := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hq] with x hx
      exact halfDistSqOnNormalBall_eq_dist_sq_div_two hU hx
    have hd_all : ∀ t : ℝ, deriv f t = t := fun t ↦ by
      have hd : HasDerivAt f t t := by
        convert (hasDerivAt_pow 2 t).div_const 2 using 1
        ring
      exact hd.deriv
    have hd1 : deriv f (dist p q) = s := hd_all s
    have hd2 : deriv (deriv f) (dist p q) = 1 := by
      rw [show deriv f = id from funext hd_all, deriv_id]
    rw [hessian_eq_of_eventuallyEq hpot_c2 hev v v,
      hessian_comp (I := I) hf_c2 hdist_c2 v v, hd1, hd2, ← inner_mgradient]
    have hK_q : let w₀ := riemannianLog I M p (Metric.ball 0 r) q
        let u := ‖w₀‖⁻¹ • w₀
        ∀ t ∈ Ioo (0 : ℝ) s,
          ∀ w : TangentSpace I (riemannianExp I M p (t • u)),
            LinearIndependent ℝ
              ![w, curveVelocity I (fun τ : ℝ ↦ riemannianExp I M p (τ • u)) t] →
            κ ≤ (leviCivitaConnection I M).sectionalCurvature
              (isMetricCompatible_leviCivitaConnection I) (riemannianExp I M p (t • u)) w
              (curveVelocity I (fun τ : ℝ ↦ riemannianExp I M p (τ • u)) t) := by
      intro w₀ u t ht w hli
      have hw0_norm : ‖w₀‖ = s := norm_riemannianLog_eq_dist hU hq
      have hu1 : ‖u‖ = 1 := by
        dsimp only [u]
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, hw0_norm, inv_mul_cancel₀ hpos.ne']
      exact hK u hu1 t ⟨ht.1, ht.2.trans hlt⟩ w hli
    have hcomp_dist := hessian_dist_le_curvatureCotangent_sub_sq hU hq hne hdom_q hK_q v
    set g : TangentSpace I q := mgradient I (dist p) q
    have hg1 : ‖g‖ = 1 := norm_mgradient_dist_eq_one hU hq hne
    have hcs : (inner ℝ g v) ^ 2 ≤ ‖v‖ ^ 2 := by
      have habs : |inner ℝ g v| ≤ ‖v‖ := by
        simpa [hg1] using abs_real_inner_le_norm g v
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs 2
    have hdiff_nn : 0 ≤ ‖v‖ ^ 2 - (inner ℝ g v) ^ 2 := sub_nonneg.mpr hcs
    set C : ℝ := max 1 (s * curvatureCotangent κ s)
    have h1 : s * hessian I (dist p) q v v ≤ C * (‖v‖ ^ 2 - (inner ℝ g v) ^ 2) := by
      calc s * hessian I (dist p) q v v
          ≤ s * (curvatureCotangent κ s * (‖v‖ ^ 2 - (inner ℝ g v) ^ 2)) :=
            mul_le_mul_of_nonneg_left hcomp_dist hpos.le
        _ = (s * curvatureCotangent κ s) * (‖v‖ ^ 2 - (inner ℝ g v) ^ 2) := by ring
        _ ≤ C * (‖v‖ ^ 2 - (inner ℝ g v) ^ 2) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) hdiff_nn
    have h2 : 1 * (inner ℝ g v) * (inner ℝ g v) ≤ C * (inner ℝ g v) ^ 2 := by
      rw [one_mul, ← sq]
      exact le_mul_of_one_le_left (sq_nonneg _) (le_max_left _ _)
    linarith

/-- **Uniform-constant Hessian Upper Comparison for `halfDistSqOnNormalBall`.** If in addition to
the hypotheses of `hessian_halfDistSqOnNormalBall_le`, `1 ≤ L` and
`dist p x * curvatureCotangent κ (dist p x) ≤ L` for all `x ∈ Metric.ball p r \ {p}`, then
`hessian I (halfDistSqOnNormalBall I M p r) q v v ≤ L * ‖v‖ ^ 2` throughout `Metric.ball p r`. -/
theorem hessian_halfDistSqOnNormalBall_le_of_le {κ r L : ℝ} {p q : M}
    (hU : IsNormalDomain I M p (Metric.ball 0 r))
    (hdom : 0 < κ → r ≤ Real.pi / Real.sqrt κ)
    (hK : ∀ u : TangentSpace I p, ‖u‖ = 1 → ∀ t ∈ Ioo (0 : ℝ) r,
      ∀ w : TangentSpace I (riemannianExp I M p (t • u)),
        LinearIndependent ℝ ![w, curveVelocity I (fun τ : ℝ ↦ riemannianExp I M p (τ • u)) t] →
        κ ≤ (leviCivitaConnection I M).sectionalCurvature
          (isMetricCompatible_leviCivitaConnection I)
          (riemannianExp I M p (t • u)) w
          (curveVelocity I (fun τ : ℝ ↦ riemannianExp I M p (τ • u)) t))
    (hL1 : 1 ≤ L)
    (hL : ∀ x ∈ Metric.ball p r, x ≠ p → dist p x * curvatureCotangent κ (dist p x) ≤ L)
    (hq : q ∈ Metric.ball p r) (v : TangentSpace I q) :
    hessian I (halfDistSqOnNormalBall I M p r) q v v ≤ L * ‖v‖ ^ 2 := by
  have hle := hessian_halfDistSqOnNormalBall_le hU hdom hK hq v
  have hcoeff : max 1 (dist p q * curvatureCotangent κ (dist p q)) ≤ L := by
    rcases eq_or_ne q p with rfl | hqp
    · simp [hL1]
    · exact max_le hL1 (hL q hq hqp)
  exact hle.trans (mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _))

/-- Helper: for `κ ≥ 0` and `0 < t` with `0 < κ → t < π / √κ`, `t * curvatureCotangent κ t ≤ 1`.
-/
private theorem mul_curvatureCotangent_le_one_of_nonneg {κ t : ℝ} (hκ : 0 ≤ κ) (ht : 0 < t)
    (hdom : 0 < κ → t < Real.pi / Real.sqrt κ) :
    t * curvatureCotangent κ t ≤ 1 := by
  rcases hκ.eq_or_lt with rfl | hκ_pos
  · rw [curvatureCotangent_zero_left, mul_inv_cancel₀ ht.ne']
  · have hs : 0 < Real.sqrt κ := Real.sqrt_pos.mpr hκ_pos
    set θ : ℝ := Real.sqrt κ * t
    have hθ_pos : 0 < θ := mul_pos hs ht
    have hθ_lt : θ < Real.pi := (lt_div_iff₀' hs).mp (hdom hκ_pos)
    have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt
    have hmono : MonotoneOn (fun x : ℝ ↦ Real.sin x - x * Real.cos x) (Icc 0 θ) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 θ) (by fun_prop) (by fun_prop) fun x hx ↦ ?_
      rw [interior_Icc] at hx
      have hd : HasDerivAt (fun y : ℝ ↦ Real.sin y - y * Real.cos y) (x * Real.sin x) x := by
        convert (Real.hasDerivAt_sin x).sub ((hasDerivAt_id' x).mul (Real.hasDerivAt_cos x))
          using 1
        ring
      rw [hd.deriv]
      exact mul_nonneg hx.1.le
        (Real.sin_pos_of_pos_of_lt_pi hx.1 (hx.2.trans hθ_lt)).le
    have hle0 := hmono (left_mem_Icc.mpr hθ_pos.le) (right_mem_Icc.mpr hθ_pos.le) hθ_pos.le
    simp only [Real.sin_zero, zero_mul, sub_zero] at hle0
    have hcot : t * curvatureCotangent κ t = θ * Real.cos θ / Real.sin θ := by
      rw [curvatureCotangent_of_pos hκ_pos, Real.cot_eq_cos_div_sin]
      dsimp only [θ]
      ring
    rw [hcot, div_le_one hsin_pos]
    linarith

/-- **Nonnegative-curvature specialization of the Hessian upper bound for `halfDistSqOnNormalBall`
(sharp `1`-Lipschitz gradient regime).** When `0 ≤ κ`, `0 < κ → r ≤ π / √κ`, and radial
sectional curvatures on `Metric.ball p r` are bounded below by `κ`,
`hessian I (halfDistSqOnNormalBall I M p r) q v v ≤ ‖v‖ ^ 2` throughout `Metric.ball p r`. -/
theorem hessian_halfDistSqOnNormalBall_le_of_nonneg {κ r : ℝ} {p q : M}
    (hU : IsNormalDomain I M p (Metric.ball 0 r)) (hκ : 0 ≤ κ)
    (hdom : 0 < κ → r ≤ Real.pi / Real.sqrt κ)
    (hK : ∀ u : TangentSpace I p, ‖u‖ = 1 → ∀ t ∈ Ioo (0 : ℝ) r,
      ∀ w : TangentSpace I (riemannianExp I M p (t • u)),
        LinearIndependent ℝ ![w, curveVelocity I (fun τ : ℝ ↦ riemannianExp I M p (τ • u)) t] →
        κ ≤ (leviCivitaConnection I M).sectionalCurvature
          (isMetricCompatible_leviCivitaConnection I)
          (riemannianExp I M p (t • u)) w
          (curveVelocity I (fun τ : ℝ ↦ riemannianExp I M p (τ • u)) t))
    (hq : q ∈ Metric.ball p r) (v : TangentSpace I q) :
    hessian I (halfDistSqOnNormalBall I M p r) q v v ≤ ‖v‖ ^ 2 := by
  simpa only [one_mul] using
    hessian_halfDistSqOnNormalBall_le_of_le hU hdom hK le_rfl
      (fun x hx hne ↦ mul_curvatureCotangent_le_one_of_nonneg hκ (dist_pos.mpr hne.symm)
        fun hκ_pos ↦ (by simpa only [dist_comm] using Metric.mem_ball.mp hx : dist p x < r).trans_le
          (hdom hκ_pos))
      hq v

end HalfDistSqOnNormalBall

/-! ### 4. Concrete `[Nontrivial]` witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

/-- **Flat witness on `EuclideanSpace ℝ (Fin 2)` (`κ = 0`).** On `Metric.ball 0 r` (`0 < r`),
`halfDistSqOnNormalBall` equals `‖q‖ ^ 2 / 2`. -/
theorem halfDistSqOnNormalBall_euclideanSpace_eq {r : ℝ} {q : EuclideanSpace ℝ (Fin 2)}
    (hq : q ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r) :
    halfDistSqOnNormalBall 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) 0 r q =
      ‖q‖ ^ 2 / 2 := by
  have hr : 0 < r := dist_nonneg.trans_lt (Metric.mem_ball.mp hq)
  have hU := isNormalDomain_ball_model_space (F := EuclideanSpace ℝ (Fin 2)) 0 hr
  rw [halfDistSqOnNormalBall_eq_dist_sq_div_two hU hq, dist_zero_left]

/-- **Flat Hessian equality witness on `EuclideanSpace ℝ (Fin 2)` (`κ = 0`).** For every
`q ∈ Metric.ball 0 r` and `v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) q`, the Hessian of
`halfDistSqOnNormalBall` equals `‖v‖ ^ 2`, attaining equality in
`hessian_halfDistSqOnNormalBall_le` across the entire ball. -/
theorem hessian_halfDistSqOnNormalBall_euclideanSpace_eq {r : ℝ}
    {q : EuclideanSpace ℝ (Fin 2)} (hq : q ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r)
    (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) q) :
    hessian 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (halfDistSqOnNormalBall 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) 0 r)
      q v v = ‖v‖ ^ 2 := by
  have hr : 0 < r := dist_nonneg.trans_lt (Metric.mem_ball.mp hq)
  have hU := isNormalDomain_ball_model_space (F := EuclideanSpace ℝ (Fin 2)) 0 hr
  have hhalf_c2 : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ) 2
      (halfDistSqOnNormalBall 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) 0 r)
      q :=
    ((contMDiffOn_halfDistSqOnNormalBall hU).contMDiffAt
      (Metric.isOpen_ball.mem_nhds hq)).of_le (by simp)
  have hpot_c2 : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ) 2
      (radialPotentialOnNormalBall 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))
        0 0 r) q :=
    ((contMDiffOn_radialPotentialOnNormalBall hU).contMDiffAt
      (Metric.isOpen_ball.mem_nhds hq)).of_le (by simp)
  have hev : halfDistSqOnNormalBall 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))
        0 r =ᶠ[𝓝 q]
      (fun t : ℝ ↦ t / 2) ∘
        radialPotentialOnNormalBall 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))
          0 0 r := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hq] with x hx
    change halfDistSqOnNormalBall 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))
        0 r x =
      radialPotentialOnNormalBall 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))
        0 0 r x / 2
    rw [halfDistSqOnNormalBall_euclideanSpace_eq hx,
      radialPotentialOnNormalBall_euclideanSpace_eq hx]
  have hhalf_c2' : ContDiffAt ℝ 2 (fun t : ℝ ↦ t / 2)
      (radialPotentialOnNormalBall 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))
        0 0 r q) :=
    contDiffAt_id.div_const 2
  have hd1 : deriv (fun t : ℝ ↦ t / 2)
      (radialPotentialOnNormalBall 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))
        0 0 r q) = 1 / 2 := by simp
  have hd2 : deriv (deriv (fun t : ℝ ↦ t / 2))
      (radialPotentialOnNormalBall 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))
        0 0 r q) = 0 := by
    rw [show deriv (fun t : ℝ ↦ t / 2) = fun _ ↦ (1 / 2 : ℝ) from funext fun _ ↦ by simp,
      deriv_const]
  rw [hessian_eq_of_eventuallyEq hhalf_c2 hev v v,
    hessian_comp (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) hhalf_c2' hpot_c2 v v,
    hd1, hd2, zero_mul, zero_mul, add_zero,
    hessian_radialPotentialOnNormalBall_euclideanSpace_eq hq v]
  ring

/-- **Non-vacuity witness on `EuclideanSpace ℝ (Fin 2)`.** Flat `EuclideanSpace ℝ (Fin 2)`
(`finrank = 2`) has normal ball `Metric.ball 0 r` (`r > 0`) and vanishing sectional curvature
(`0 ≤ K`), so all hypotheses of `hessian_halfDistSqOnNormalBall_le` hold simultaneously with
`κ = 0` and exact equality holds everywhere on `Metric.ball 0 r`. -/
theorem hessian_halfDistSqOnNormalBall_euclideanSpace_witness {r : ℝ} (hr : 0 < r) :
    IsNormalDomain 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) 0
        (Metric.ball 0 r) ∧
      (∀ u : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 0, ‖u‖ = 1 →
        ∀ t ∈ Ioo (0 : ℝ) r,
          ∀ w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
              (riemannianExp 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) 0
                (t • u)),
            LinearIndependent ℝ ![w, curveVelocity 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
              (fun τ : ℝ ↦ riemannianExp 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
                (EuclideanSpace ℝ (Fin 2)) 0 (τ • u)) t] →
            (0 : ℝ) ≤ (leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
              (EuclideanSpace ℝ (Fin 2))).sectionalCurvature
              (isMetricCompatible_leviCivitaConnection _)
              (riemannianExp 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) 0
                (t • u))
              w (curveVelocity 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
                (fun τ : ℝ ↦ riemannianExp 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
                  (EuclideanSpace ℝ (Fin 2)) 0 (τ • u)) t)) ∧
      (∀ q ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r,
        ∀ v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) q,
          hessian 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
            (halfDistSqOnNormalBall 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
              (EuclideanSpace ℝ (Fin 2)) 0 r) q v v =
            max 1 (dist 0 q * curvatureCotangent 0 (dist 0 q)) * ‖v‖ ^ 2) := by
  refine ⟨isNormalDomain_ball_model_space 0 hr, ?_, ?_⟩
  · intro u _ t _ w _
    rw [CovariantDerivative.sectionalCurvature_apply,
      curvatureTensor_leviCivitaConnection_model_space]
    simp only [LinearMap.zero_apply, inner_zero_left, zero_div, le_refl]
  · intro q hq v
    rw [hessian_halfDistSqOnNormalBall_euclideanSpace_eq hq v]
    rcases eq_or_ne q 0 with rfl | hq0
    · simp
    · have hd : dist (0 : EuclideanSpace ℝ (Fin 2)) q ≠ 0 := (dist_pos.mpr hq0.symm).ne'
      rw [curvatureCotangent_zero_left, mul_inv_cancel₀ hd]
      simp

/-- **Sharpness / negative witness for the curvature lower-bound hypothesis.** In flat
`EuclideanSpace ℝ (Fin 2)` (sectional curvature `0`), the Hessian upper comparison bound with a
strictly larger curvature parameter `κ = 1` fails: `curvatureCotangent 1 1 = cot 1 < 1`, whereas
`hessian (dist 0) e₀ e₁ e₁ = 1`. -/
theorem not_hessian_dist_le_curvatureCotangent_of_smaller_curvature :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let e₁ : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) e₀ :=
      (NormedSpace.fromTangentSpace e₀).symm (EuclideanSpace.single 1 1)
    ¬ (hessian 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (dist (0 : EuclideanSpace ℝ (Fin 2))) e₀ e₁ e₁ ≤
        curvatureCotangent 1 (dist (0 : EuclideanSpace ℝ (Fin 2)) e₀) * ‖e₁‖ ^ 2) := by
  intro e₀ e₁ hle
  have h1 := hessian_dist_euclideanSpace_eq.2
  have he0_norm : ‖e₀‖ = 1 := by simp [e₀]
  have he1_norm : ‖e₁‖ = 1 := by
    rw [norm_tangentSpace_vectorSpace]
    change ‖(EuclideanSpace.single 1 (1 : ℝ) : EuclideanSpace ℝ (Fin 2))‖ = 1
    simp
  have hdist_e0 : dist (0 : EuclideanSpace ℝ (Fin 2)) e₀ = 1 := by
    rw [dist_zero_left, he0_norm]
  rw [h1, hdist_e0, he1_norm, one_pow, mul_one,
    curvatureCotangent_of_pos one_pos, Real.sqrt_one, one_mul, one_mul,
    Real.cot_eq_cos_div_sin] at hle
  have hpi_gt : 3 < Real.pi := Real.pi_gt_three
  have hpi_lt : Real.pi < 4 := Real.pi_lt_four
  have hsin_pos : 0 < Real.sin 1 := Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith)
  have hcos_lt : Real.cos 1 < Real.cos (Real.pi / 4) :=
    Real.strictAntiOn_cos ⟨by positivity, by linarith⟩ ⟨by norm_num, by linarith⟩ (by linarith)
  have hsin_gt : Real.sin (Real.pi / 4) < Real.sin 1 :=
    Real.strictMonoOn_sin ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
  rw [Real.cos_pi_div_four] at hcos_lt
  rw [Real.sin_pi_div_four] at hsin_gt
  have hdiv_lt : Real.cos 1 / Real.sin 1 < 1 := (div_lt_one hsin_pos).mpr (hcos_lt.trans hsin_gt)
  linarith

end Witnesses

end Manifold
