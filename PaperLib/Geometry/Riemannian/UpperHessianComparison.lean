/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.HessianComparison

import PaperLib.Geometry.Riemannian.ConjugateIndex
import PaperLib.Geometry.Riemannian.IndexForm
import PaperLib.Geometry.Riemannian.ParallelTransport
import PaperLib.Geometry.Riemannian.SecondVariation
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Euclidean
import TauCeti.Geometry.Manifold.Riemannian.Jacobi.ExpKernel
import TauCeti.Geometry.Manifold.Riemannian.Jacobi.Variation
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace

/-!
# Upper Hessian Comparison and Ray-Local Radial Potential Bounds

This module proves the upper Riemannian Hessian comparison theorem under a lower radial sectional
curvature bound `a ≤ 0` on a normal ball (via the Riemannian index lemma against a scaled parallel
test vector field), together with the resulting ray-local Hessian upper and lower bounds for the
smooth radial comparison potential `TauCeti.Manifold.radialPotentialOnNormalBall`.

## Main declarations
* `Riemannian.hessian_dist_le_curvatureCotangent_sub_sq`:
  upper Hessian comparison for the distance function `dist p` under a lower radial sectional
  curvature bound `a ≤ 0` along the unit-speed radial geodesic from `p` to `z`.
* `Riemannian.hessian_radialPotentialOnNormalBall_le`:
  ray-local upper Hessian bound for `radialPotentialOnNormalBall I M a p r` (`a ≤ 0`) across the
  entire normal ball `Metric.ball p r`, including at the center `p`.
* `Riemannian.hessian_radialPotentialOnNormalBall_ge_of_ray`:
  ray-local lower Hessian bound for `radialPotentialOnNormalBall I M b p r` under a single-ray
  upper radial sectional curvature bound `≤ b` with `0 < b → dist p q < π / (2√b)`.
* `Riemannian.riemannianLog_symm_eq_neg_dist_smul_mgradient_dist`,
  `Riemannian.mgradient_radialPotentialOnNormalBall_eq_smul_riemannianLog`,
  `Riemannian.mgradient_radialPotentialOnNormalBall_zero_eq_neg_two_smul`,
  `Riemannian.hessian_radialPotentialOnNormalBall_zero_of_ne`,
  `Riemannian.hasDerivAt_radialPotential_comp_exp_smul`:
  geodesic-reversal logarithm gradient identities, flat radial-potential Hessian expansion, and
  first/second derivative formulas for smooth radial potentials along normal geodesics.
* `Riemannian.upperHessianComparison_euclideanSpace_witness`:
  concrete equality and sharpness witness on `EuclideanSpace ℝ (Fin 2)`.

## References

* Duc Toan Nguyen, César A. Uribe, *Intrinsic Decentralized Stochastic Riemannian Optimization
  on Manifolds with Bounded Sectional Curvature*, arXiv:2603.17096 (2026) (source licensed under
  CC BY 4.0).
-/

public noncomputable section

open Bundle CovariantDerivative Filter Manifold MeasureTheory Metric Set TauCeti TauCeti.Manifold
  Topology
open scoped ContDiff ENNReal InnerProductSpace Manifold RealInnerProductSpace Topology

namespace Riemannian

/-! ### 1. Private helpers: radial variation, index equality, and conjugate-time bound -/

section Helpers

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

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
  have hform := I.hessianForm_congr_of_eventuallyEq hGf hfg
  rw [← I.hessianForm_apply, ← I.hessianForm_apply, hform]

end Helpers

section UpperComparison

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

private theorem hessian_dist_eq_geodesicIndexForm_radialVariation {p z : M} {r : ℝ}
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
  have hs_lt : s < r := by simpa only [s, dist_comm] using Metric.mem_ball.mp hz
  set v : TangentSpace I p := riemannianLog I M p (Metric.ball 0 r) z
  have hz_img := mem_image_riemannianExp_ball_of_mem_ball hU hz
  have hv_norm : ‖v‖ = s := norm_riemannianLog_eq_dist hU hz
  have hv_exp : riemannianExp I M p v = z := riemannianExp_riemannianLog hz_img
  set u : TangentSpace I p := ‖v‖⁻¹ • v
  have hsu : s • u = v := by
    dsimp only [u]; rw [← hv_norm, smul_inv_smul₀ (hv_norm.symm ▸ hs_pos.ne')]
  let η : ℝ → M := maximalGeodesic I M z X
  have hη_open : IsOpen (geodesicInterval I M z X) := isOpen_geodesicInterval
  have h0_η : (0 : ℝ) ∈ geodesicInterval I M z X := zero_mem_geodesicInterval
  have hη_geo : IsGeodesicCurveOn I η (geodesicInterval I M z X) :=
    (isGeodesicCurveOnFrom_maximalGeodesic z X).isGeodesicCurveOn
  have hη0 : η 0 = z := maximalGeodesic_zero z X
  have hη_vel0 : (hη0 ▸ curveVelocity I η 0 : TangentSpace I z) = X := by
    have hvel := (isGeodesicCurveOnFrom_maximalGeodesic z X).velocity_heq
    rw [curveVelocityWithin_of_mem_nhds (hη_open.mem_nhds h0_η)] at hvel
    have hcast : ∀ (q : M) (hq : q = z) (w : TangentSpace I q),
        HEq (hq ▸ w : TangentSpace I z) w := fun q hq w ↦ by subst hq; rfl
    exact eq_of_heq ((hcast (η 0) hη0 (curveVelocity I η 0)).trans hvel)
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
  have hF_dom : ∀ t ∈ Ioo (-tmax) tmax, (t / s) • w 0 ∈ Metric.ball (0 : TangentSpace I p) r := by
    intro t ht
    rw [hw0, mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hs_pos, hv_norm,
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
    field_simp [hs_pos.ne']
  have hacc_left : acceleration (leviCivitaConnection I M) (fun ε ↦ F ε 0) 0 = 0 := by
    have hconst : (fun ε ↦ F ε 0) = fun _ ↦ p := funext fun ε ↦ by simp [F]
    rw [hconst, acceleration_def, show curveVelocity I (fun _ : ℝ ↦ p) = fun _ ↦
      (0 : TangentSpace I p) from funext fun _ ↦ curveVelocity_const (I := I) p]
    exact alongCurve_zero _ _ _
  have hacc_right : acceleration (leviCivitaConnection I M) (fun ε ↦ F ε s) 0 = 0 :=
    acceleration_eq_zero_of_eventuallyEq hF_right_ev (hFs0.trans hη0.symm)
      (acceleration_maximalGeodesic_eq_zero h0_η)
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
  have hhess_idx : hessian I (dist p) z X X =
      geodesicIndexForm I (F 0) (variationField I F) (variationField I F) 0 s :=
    hsec_dist.unique (hsec_var.congr_of_eventuallyEq hderiv_ev)
  have hJ_Icc : IsJacobiFieldOn I (F 0) (variationField I F) (Icc 0 s) :=
    hJ_jacobi_Ioo.mono (uniqueDiffOn_Icc hs_pos) hIcc_sub_Ioo
  have htr : ∀ (γ₁ : ℝ → M) (hγ₁ : γ₁ = fun t : ℝ ↦ riemannianExp I M p (t • u))
      (J₁ : ∀ t, TangentSpace I (γ₁ t)),
      hessian I (dist p) z X X = geodesicIndexForm I γ₁ J₁ J₁ 0 s →
      IsJacobiFieldOn I γ₁ J₁ (Icc 0 s) → J₁ 0 = 0 →
      (∃ h1 : γ₁ s = z, (h1 ▸ J₁ s : TangentSpace I z) = X) →
      ∃ J : ∀ t, TangentSpace I (riemannianExp I M p (t • u)),
        hessian I (dist p) z X X =
          geodesicIndexForm I (fun t : ℝ ↦ riemannianExp I M p (t • u)) J J 0 s ∧
        IsJacobiFieldOn I (fun t : ℝ ↦ riemannianExp I M p (t • u)) J (Icc 0 s) ∧
        J 0 = 0 ∧
        ∃ hγs : riemannianExp I M p (s • u) = z, (hγs ▸ J s : TangentSpace I z) = X := by
    intro γ₁ hγ₁ J₁ h1 h2 h3 h4
    subst hγ₁
    exact ⟨J₁, h1, h2, h3, h4⟩
  exact htr (F 0) hF0_eq (variationField I F) hhess_idx hJ_Icc hJ0 ⟨hFs0, hJs⟩

omit [IsRiemannianManifold I M] in
private theorem ofReal_lt_firstConjugateTime_of_isNormalDomain {p : M} {r s : ℝ}
    {u : TangentSpace I p} (hU : IsNormalDomain I M p (Metric.ball 0 r))
    (hu : ‖u‖ = 1) (hs : 0 < s) (hsr : s < r) :
    ENNReal.ofReal s < firstConjugateTime I M p u := by
  have hmem_s : s • u ∈ Metric.ball (0 : TangentSpace I p) r := by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hs, hu, mul_one]
    exact hsr
  have hle : ENNReal.ofReal s ≤ firstConjugateTime I M p u := by
    rw [firstConjugateTime_def]
    refine le_iInf₂ fun t ⟨ht_pos, hconj⟩ ↦ ?_
    by_contra hlt
    push Not at hlt
    have hts : t < s := (ENNReal.ofReal_lt_ofReal_iff hs).mp hlt
    have hmem_t : t • u ∈ Metric.ball (0 : TangentSpace I p) r := by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos, hu, mul_one]
      exact hts.trans hsr
    have hsub : Icc 0 t ⊆ geodesicInterval I M p u :=
      ordConnected_geodesicInterval.out zero_mem_geodesicInterval
        (mem_geodesicInterval_iff_smul_mem_expDomain.mpr (hU.subset_expDomain hmem_t))
    have hγ : IsGeodesicCurveOn I (fun τ ↦ riemannianExp I M p (τ • u)) (Icc 0 t) :=
      ((isGeodesicCurveOnFrom_maximalGeodesic (I := I) (p := p) (v := u)).isGeodesicCurveOn.congr
        (fun τ _ ↦ riemannianExp_smul p u τ)).mono (uniqueDiffOn_Icc ht_pos) hsub
    have hnot := (isConjugateOn_iff_not_injective_mfderiv_riemannianExp hγ isPreconnected_Icc hsub
      (left_mem_Icc.mpr ht_pos.le) (right_mem_Icc.mpr ht_pos.le) ht_pos.ne').mp hconj
    exact hnot (hU.injective_mfderiv_riemannianExp hmem_t)
  exact lt_firstConjugateTime_of_le_of_injective_mfderiv hs (hU.subset_expDomain hmem_s) hle
    (hU.injective_mfderiv_riemannianExp hmem_s)

private theorem hessian_dist_le_curvatureCotangent_of_inner_eq_zero {p z : M} {r a : ℝ}
    (hU : IsNormalDomain I M p (Metric.ball 0 r)) (hz : z ∈ Metric.ball p r) (hnez : z ≠ p)
    (ha : a ≤ 0)
    (hK : let v := riemannianLog I M p (Metric.ball 0 r) z
      let u := ‖v‖⁻¹ • v
      ∀ t ∈ Ioo (0 : ℝ) (dist p z),
        ∀ w : TangentSpace I (riemannianExp I M p (t • u)),
          LinearIndependent ℝ ![w, curveVelocity I (fun τ : ℝ ↦ riemannianExp I M p (τ • u)) t] →
          a ≤ (leviCivitaConnection I M).sectionalCurvature
            (isMetricCompatible_leviCivitaConnection I)
            (riemannianExp I M p (t • u)) w
            (curveVelocity I (fun τ : ℝ ↦ riemannianExp I M p (τ • u)) t))
    {X : TangentSpace I z} (hX : inner ℝ (mgradient I (dist p) z) X = 0) :
    hessian I (dist p) z X X ≤ curvatureCotangent a (dist p z) * ‖X‖ ^ 2 := by
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  set s : ℝ := dist p z
  have hs_pos : 0 < s := dist_pos.mpr hnez.symm
  have hs_lt : s < r := by simpa only [s, dist_comm] using Metric.mem_ball.mp hz
  set v : TangentSpace I p := riemannianLog I M p (Metric.ball 0 r) z
  have hv_norm : ‖v‖ = s := norm_riemannianLog_eq_dist hU hz
  set u : TangentSpace I p := ‖v‖⁻¹ • v
  have hu_norm : ‖u‖ = 1 := by
    dsimp only [u]
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, hv_norm, inv_mul_cancel₀ hs_pos.ne']
  set γ : ℝ → M := fun t ↦ riemannianExp I M p (t • u)
  obtain ⟨J, hhess_eq_idx, hJ_jacobi, hJ0, hγs, hJs⟩ :=
    hessian_dist_eq_geodesicIndexForm_radialVariation hU hz hnez hX
  have hγ : IsGeodesicCurveOn I γ (Icc 0 s) := hJ_jacobi.isGeodesicCurveOn
  have hmem_s : s • u ∈ Metric.ball (0 : TangentSpace I p) r := by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hs_pos, hu_norm, mul_one]
    exact hs_lt
  have hlt_conj : ENNReal.ofReal s < firstConjugateTime I M p u :=
    ofReal_lt_firstConjugateTime_of_isNormalDomain hU hu_norm hs_pos hs_lt
  let e₀ : TangentSpace I (γ 0) := (geodesicParallelTransport hγ hs_pos.le).symm (J s)
  let P : ∀ t, TangentSpace I (γ t) := geodesicParallelSection hγ hs_pos.le e₀
  have hPs : P s = J s :=
    (geodesicParallelTransport_apply hγ hs_pos.le e₀).symm.trans
      ((geodesicParallelTransport hγ hs_pos.le).apply_symm_apply (J s))
  have hnorm_Js : ‖J s‖ = ‖X‖ := by
    have hcast : ∀ (q : M) (hq : q = z) (w : TangentSpace I q),
        ‖w‖ = ‖(hq ▸ w : TangentSpace I z)‖ := fun q hq w ↦ by subst hq; rfl
    rw [hcast (γ s) hγs (J s), hJs]
  have hnorm_P : ∀ t ∈ Icc (0 : ℝ) s, ‖P t‖ = ‖X‖ := fun t ht ↦ by
    rw [norm_geodesicParallelSection hγ hs_pos.le e₀ ht,
      LinearIsometryEquiv.norm_map, hnorm_Js]
  have hvel_s : curveVelocityWithin I γ (Icc 0 s) s = curveVelocity I γ s := by
    have hray : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, TangentSpace I p) 1 (fun t : ℝ ↦ t • u) s :=
      (contMDiff_iff_contDiff.mpr (contDiff_id.smul contDiff_const)).contMDiffAt
    have hmd : MDifferentiableAt 𝓘(ℝ, ℝ) I γ s :=
      ((contMDiffAt_riemannianExp (hU.subset_expDomain hmem_s)).of_le (by simp) |>.comp s
        hray).mdifferentiableAt one_ne_zero
    rw [← curveVelocityWithin_univ]
    exact curveVelocityWithin_subset (subset_univ _)
      (uniqueDiffOn_Icc hs_pos s (right_mem_Icc.mpr hs_pos.le)) hmd.mdifferentiableWithinAt
  have hP_orth : ∀ t ∈ Icc (0 : ℝ) s,
      inner ℝ (P t) (curveVelocityWithin I γ (Icc 0 s) t) = 0 := fun t ht ↦ by
    rw [inner_geodesicParallelSection_curveVelocityWithin hγ hs_pos.le e₀ ht,
      ← inner_geodesicParallelTransport_curveVelocityWithin hγ hs_pos.le e₀,
      geodesicParallelTransport_apply]
    change inner ℝ (P s) (curveVelocityWithin I γ (Icc 0 s) s) = 0
    rw [hPs, hvel_s]
    have hgrad_s : mgradient I (dist p) (γ s) = curveVelocity I γ s :=
      mgradient_dist_eq_curveVelocity hU hu_norm hs_pos hs_lt
    rw [← hgrad_s, real_inner_comm]
    have hcast : ∀ (q : M) (hq : q = z) (w : TangentSpace I q),
        inner ℝ (mgradient I (dist p) q) w =
          inner ℝ (mgradient I (dist p) z) (hq ▸ w : TangentSpace I z) := by
      intro q hq w; subst hq; rfl
    rw [hcast (γ s) hγs (J s), hJs, hX]
  have hsin_pos : 0 < curvatureSine a s :=
    (InRadialComparisonDomain.of_nonpos ha hs_pos).curvatureSine_pos
  let φ : ℝ → ℝ := fun t ↦ curvatureSine a t / curvatureSine a s
  let φ' : ℝ → ℝ := fun t ↦ curvatureCosine a t / curvatureSine a s
  have hφ_deriv : ∀ t : ℝ, HasDerivAt φ (φ' t) t := fun t ↦
    (hasDerivAt_curvatureSine a t).div_const (curvatureSine a s)
  have hφ'_deriv : ∀ t : ℝ, HasDerivAt φ' (-a * φ t) t := fun t ↦ by
    simpa only [φ, neg_mul, neg_div, mul_div_assoc] using
      (hasDerivAt_curvatureCosine a t).div_const (curvatureSine a s)
  have hφ_smooth : ContDiff ℝ ∞ φ := (contDiff_curvatureSine a).div_const _
  let W : ∀ t, TangentSpace I (γ t) := fun t ↦ φ t • P t
  have hW_smooth : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 1
      (fun t ↦ TotalSpace.mk' E (γ t) (W t)) (Icc 0 s) :=
    (hφ_smooth.contMDiff.contMDiffOn.of_le (by simp)).smul_totalSpace
      ((contMDiffOn_geodesicParallelSection hγ hs_pos.le e₀).of_le (by simp))
  have hW0 : W 0 = 0 := by simp [W, φ]
  have hWs : J s = W s := by
    simp [W, φ, div_self hsin_pos.ne', hPs]
  have hidx_le : geodesicIndexForm I γ J J 0 s ≤ geodesicIndexForm I γ W W 0 s :=
    geodesicIndexForm_jacobi_le hs_pos (hU.subset_expDomain hmem_s) hlt_conj hW_smooth hW0
      hJ_jacobi hJ0 hWs
  have hDW : ∀ t ∈ Icc (0 : ℝ) s,
      alongCurveWithin (leviCivitaConnection I M) γ W (Icc 0 s) t = φ' t • P t := fun t ht ↦ by
    have hP_coord : DifferentiableWithinAt ℝ (sectionCoord ℝ (F := E) γ P (γ t)) (Icc 0 s) t :=
      differentiableWithinAt_sectionCoord γ P
        (((contMDiffOn_geodesicParallelSection hγ hs_pos.le e₀).of_le (by simp) t
          ht).mdifferentiableWithinAt one_ne_zero)
        (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) _)
    rw [alongCurveWithin_smul _ γ P φ (Icc 0 s) (hφ_deriv t).differentiableAt.differentiableWithinAt
      hP_coord, alongCurveWithin_geodesicParallelSection hγ hs_pos.le e₀ ht, smul_zero, add_zero,
      (hφ_deriv t).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hs_pos t ht)]
  have hcurv_ge : ∀ t ∈ Ioo (0 : ℝ) s,
      a * φ t ^ 2 * ‖X‖ ^ 2 ≤
        inner ℝ ((leviCivitaConnection I M).curvatureTensor (γ t) (W t)
          (curveVelocityWithin I γ (Icc 0 s) t) (curveVelocityWithin I γ (Icc 0 s) t)) (W t) := by
    intro t ht
    have ht_Icc : t ∈ Icc 0 s := Ioo_subset_Icc_self ht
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
    have hnum := ((leviCivitaConnection I M).forall_le_sectionalCurvature_fixed_iff
      (isMetricCompatible_leviCivitaConnection I) (γ t) (curveVelocity I γ t) a).mp
      (hK t ht) (P t)
    have hdet : (Matrix.gram ℝ ![P t, curveVelocity I γ t]).det = ‖X‖ ^ 2 := by
      rw [Matrix.real_det_gram_fin_two, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
        hnorm_P t ht_Icc, hspeed, one_pow, mul_one, ← hvel_eq, hP_orth t ht_Icc,
        zero_pow two_ne_zero, sub_zero]
    rw [hdet] at hnum
    have hW_curv : inner ℝ ((leviCivitaConnection I M).curvatureTensor (γ t) (W t)
          (curveVelocityWithin I γ (Icc 0 s) t) (curveVelocityWithin I γ (Icc 0 s) t)) (W t) =
        φ t ^ 2 * inner ℝ ((leviCivitaConnection I M).curvatureTensor (γ t) (P t)
          (curveVelocity I γ t) (curveVelocity I γ t)) (P t) := by
      dsimp only [W]
      rw [hvel_eq, map_smul, LinearMap.smul_apply, LinearMap.smul_apply, real_inner_smul_left,
        real_inner_smul_right]
      ring
    rw [hW_curv]
    have hmul := mul_le_mul_of_nonneg_left hnum (sq_nonneg (φ t))
    linarith
  have hint_W : IntervalIntegrable (fun t ↦
      inner ℝ (alongCurveWithin (leviCivitaConnection I M) γ W (uIcc 0 s) t)
        (alongCurveWithin (leviCivitaConnection I M) γ W (uIcc 0 s) t) -
      inner ℝ ((leviCivitaConnection I M).curvatureTensor (γ t) (W t)
        (curveVelocityWithin I γ (uIcc 0 s) t) (curveVelocityWithin I γ (uIcc 0 s) t)) (W t))
      volume 0 s := by
    have hDW_cont : ContinuousOn (fun t ↦ TotalSpace.mk' E (γ t)
        (alongCurveWithin (leviCivitaConnection I M) γ W (uIcc 0 s) t)) (Icc 0 s) := by
      rw [uIcc_of_le hs_pos.le]
      have h_rhs : ContinuousOn (fun t ↦ TotalSpace.mk' E (γ t) (φ' t • P t)) (Icc 0 s) :=
        ((((contDiff_curvatureCosine a).div_const _).contMDiff.contMDiffOn.of_le
          (by simp : (0 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))).smul_totalSpace
          ((contMDiffOn_geodesicParallelSection hγ hs_pos.le e₀).of_le
            (by simp : (0 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞)))).continuousOn
      exact h_rhs.congr fun t ht ↦ congrArg (TotalSpace.mk' E (γ t)) (hDW t ht)
    have hvel_cont : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 0
        (fun t ↦ TotalSpace.mk' E (γ t) (curveVelocityWithin I γ (uIcc 0 s) t)) (uIcc 0 s) := by
      rw [uIcc_of_le hs_pos.le]
      exact (hγ.contMDiffOn.contMDiffOn_curveVelocityLiftWithin (m := 0) (by norm_num)
        (uniqueDiffOn_Icc hs_pos).uniqueMDiffOn).congr fun t _ ↦
        (curveVelocityLiftWithin_apply γ (Icc 0 s) t).symm
    have hR_cont := contMDiffOn_curvatureTensor_sectionAlong (leviCivitaConnection I M) (n := 0)
      (uIcc_of_le hs_pos.le ▸ hW_smooth.of_le (by norm_num)) hvel_cont hvel_cont
    exact ((continuousOn_inner_sectionAlong hDW_cont hDW_cont).sub
      (continuousOn_inner_sectionAlong (uIcc_of_le hs_pos.le ▸ hR_cont.continuousOn)
        hW_smooth.continuousOn)).intervalIntegrable_of_Icc hs_pos.le
  have hmodel_cont : Continuous (fun t ↦ (φ' t ^ 2 - a * φ t ^ 2) * ‖X‖ ^ 2) :=
    (((((contDiff_curvatureCosine a).div_const _).continuous.pow 2).sub
      (continuous_const.mul (hφ_smooth.continuous.pow 2))).mul continuous_const)
  have hpointwise : ∀ t ∈ Ioo (0 : ℝ) s,
      inner ℝ (alongCurveWithin (leviCivitaConnection I M) γ W (uIcc 0 s) t)
        (alongCurveWithin (leviCivitaConnection I M) γ W (uIcc 0 s) t) -
      inner ℝ ((leviCivitaConnection I M).curvatureTensor (γ t) (W t)
        (curveVelocityWithin I γ (uIcc 0 s) t) (curveVelocityWithin I γ (uIcc 0 s) t)) (W t) ≤
      (φ' t ^ 2 - a * φ t ^ 2) * ‖X‖ ^ 2 := fun t ht ↦ by
    rw [uIcc_of_le hs_pos.le, hDW t (Ioo_subset_Icc_self ht), real_inner_self_eq_norm_sq,
      norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hnorm_P t (Ioo_subset_Icc_self ht)]
    linarith [hcurv_ge t ht]
  have hint_le : geodesicIndexForm I γ W W 0 s ≤
      ∫ t in (0 : ℝ)..s, (φ' t ^ 2 - a * φ t ^ 2) * ‖X‖ ^ 2 := by
    rw [geodesicIndexForm_def]
    refine intervalIntegral.integral_mono_ae_restrict hs_pos.le hint_W
      (hmodel_cont.intervalIntegrable 0 s) ?_
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact hpointwise t ht
  have hftc : (∫ t in (0 : ℝ)..s, (φ' t ^ 2 - a * φ t ^ 2) * ‖X‖ ^ 2) =
      curvatureCotangent a s * ‖X‖ ^ 2 := by
    have hderiv_prim : ∀ t ∈ uIcc (0 : ℝ) s,
        HasDerivAt (fun τ ↦ φ' τ * φ τ * ‖X‖ ^ 2) ((φ' t ^ 2 - a * φ t ^ 2) * ‖X‖ ^ 2) t := by
      intro t _
      refine (((hφ'_deriv t).mul (hφ_deriv t)).mul_const (‖X‖ ^ 2)).congr_deriv ?_
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_prim
      (hmodel_cont.intervalIntegrable 0 s)]
    simp [φ, φ', curvatureCotangent_def, div_self hsin_pos.ne']
  rw [hhess_eq_idx]
  exact hidx_le.trans (hint_le.trans hftc.le)

/-- **Upper Hessian Comparison Theorem (all tangent directions, `a ≤ 0`).** Let `Metric.ball 0 r`
be a normal domain at `p`, and let `z ∈ Metric.ball p r` with `z ≠ p`. Let `v = log_p z`,
`u = ‖v‖⁻¹ • v`, and `γ(t) = exp_p(t • u)` be the unit-speed radial geodesic from `p` to `z`.
Suppose `a ≤ 0` and along `γ((0, dist p z))`, all radial sectional curvatures containing `γ'(t)`
are bounded below by `a`. Then for every `v : TangentSpace I z`,
`hessian I (dist p) z v v ≤ curvatureCotangent a (dist p z) * (‖v‖ ^ 2 - ⟪∇(dist p)(z), v⟫ ^ 2)`.
-/
theorem hessian_dist_le_curvatureCotangent_sub_sq {p z : M} {r a : ℝ}
    (hU : IsNormalDomain I M p (Metric.ball 0 r)) (hz : z ∈ Metric.ball p r) (hnez : z ≠ p)
    (ha : a ≤ 0)
    (hK : let v := riemannianLog I M p (Metric.ball 0 r) z
      let u := ‖v‖⁻¹ • v
      ∀ t ∈ Ioo (0 : ℝ) (dist p z),
        ∀ w : TangentSpace I (riemannianExp I M p (t • u)),
          LinearIndependent ℝ ![w, curveVelocity I (fun τ : ℝ ↦ riemannianExp I M p (τ • u)) t] →
          a ≤ (leviCivitaConnection I M).sectionalCurvature
            (isMetricCompatible_leviCivitaConnection I)
            (riemannianExp I M p (t • u)) w
            (curveVelocity I (fun τ : ℝ ↦ riemannianExp I M p (τ • u)) t))
    (v : TangentSpace I z) :
    hessian I (dist p) z v v ≤
      curvatureCotangent a (dist p z) * (‖v‖ ^ 2 - (inner ℝ (mgradient I (dist p) z) v) ^ 2) := by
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
  exact hessian_dist_le_curvatureCotangent_of_inner_eq_zero hU hz hnez ha hK hX_orth

/-- **Ray-local Upper Hessian Comparison for the smooth radial comparison potential (`a ≤ 0`).**
For any `q ∈ Metric.ball p r` (including `q = p`), if `a ≤ 0` and all radial sectional curvatures
along the single radial geodesic from `p` to `q` are bounded below by `a`, then for all
`v : TangentSpace I q`,
`hessian I (radialPotentialOnNormalBall I M a p r) q v v ≤ φ_a''(dist p q) * ‖v‖ ^ 2`. -/
theorem hessian_radialPotentialOnNormalBall_le {a r : ℝ} {p q : M}
    (hU : IsNormalDomain I M p (Metric.ball 0 r)) (ha : a ≤ 0) (hq : q ∈ Metric.ball p r)
    (hK : let v := riemannianLog I M p (Metric.ball 0 r) q
      let u := ‖v‖⁻¹ • v
      ∀ t ∈ Ioo (0 : ℝ) (dist p q),
        ∀ w : TangentSpace I (riemannianExp I M p (t • u)),
          LinearIndependent ℝ ![w, curveVelocity I (fun τ : ℝ ↦ riemannianExp I M p (τ • u)) t] →
          a ≤ (leviCivitaConnection I M).sectionalCurvature
            (isMetricCompatible_leviCivitaConnection I)
            (riemannianExp I M p (t • u)) w
            (curveVelocity I (fun τ : ℝ ↦ riemannianExp I M p (τ • u)) t))
    (v : TangentSpace I q) :
    hessian I (radialPotentialOnNormalBall I M a p r) q v v ≤
      radialDistancePotentialSecondDeriv a (dist p q) * ‖v‖ ^ 2 := by
  rcases eq_or_ne q p with rfl | hne
  · rw [dist_self, hessian_radialPotentialOnNormalBall_self hU v]
  · let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
    let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
      IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
    have hpos : 0 < dist p q := dist_pos.mpr hne.symm
    have hdom_q : InRadialComparisonDomain a (dist p q) :=
      InRadialComparisonDomain.of_nonpos ha hpos
    have hpot_c2 : ContMDiffAt I 𝓘(ℝ) 2 (radialPotentialOnNormalBall I M a p r) q :=
      ((contMDiffOn_radialPotentialOnNormalBall hU).contMDiffAt
        (Metric.isOpen_ball.mem_nhds hq)).of_le (by simp)
    have hdist_c2 : ContMDiffAt I 𝓘(ℝ) 2 (dist p) q :=
      (contMDiffAt_dist_of_mem_ball_ne hU hq hne).of_le (by simp)
    have hphi_c2 : ContDiffAt ℝ 2 (radialDistancePotential a) (dist p q) :=
      ((contDiff_radialDistancePotential a).of_le (by simp)).contDiffAt
    have hev : radialPotentialOnNormalBall I M a p r =ᶠ[𝓝 q]
        radialDistancePotential a ∘ dist p := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hq] with x hx
      exact radialPotentialOnNormalBall_eq_radialDistancePotential hU hx
    rw [hessian_eq_of_eventuallyEq hpot_c2 hev v v,
      hessian_comp (I := I) hphi_c2 hdist_c2 v v]
    have hd1 : deriv (radialDistancePotential a) (dist p q) =
        radialDistancePotentialDeriv a (dist p q) :=
      deriv_radialDistancePotential a (dist p q)
    have hd2 : deriv (deriv (radialDistancePotential a)) (dist p q) =
        radialDistancePotentialSecondDeriv a (dist p q) := by
      have hfun : deriv (radialDistancePotential a) = radialDistancePotentialDeriv a :=
        funext (deriv_radialDistancePotential a)
      rw [hfun, deriv_radialDistancePotentialDeriv]
    rw [hd1, hd2, ← inner_mgradient]
    have hcomp_dist := hessian_dist_le_curvatureCotangent_sub_sq hU hq hne ha hK v
    have hderiv_pos : 0 < radialDistancePotentialDeriv a (dist p q) :=
      radialDistancePotentialDeriv_pos hdom_q
    have hmul := mul_le_mul_of_nonneg_left hcomp_dist hderiv_pos.le
    have hode := radialDistancePotentialSecondDeriv_eq_deriv_mul_curvatureCotangent hdom_q
    nlinarith [hmul, hode]

/-- **Ray-local Lower Hessian Comparison for the smooth radial comparison potential.**
For any `q ∈ Metric.ball p r` (including `q = p`), if `0 < b → dist p q < π / (2√b)` and all
radial sectional curvatures along the single radial geodesic from `p` to `q` are bounded above by
`b`, then for all `v : TangentSpace I q`,
`φ_b''(dist p q) * ‖v‖ ^ 2 ≤ hessian I (radialPotentialOnNormalBall I M b p r) q v v`. -/
theorem hessian_radialPotentialOnNormalBall_ge_of_ray {b r : ℝ} {p q : M}
    (hU : IsNormalDomain I M p (Metric.ball 0 r)) (hq : q ∈ Metric.ball p r)
    (hdom : 0 < b → dist p q < Real.pi / (2 * Real.sqrt b))
    (hK : let v := riemannianLog I M p (Metric.ball 0 r) q
      let u := ‖v‖⁻¹ • v
      ∀ t ∈ Ioo (0 : ℝ) (dist p q),
        ∀ w : TangentSpace I (riemannianExp I M p (t • u)),
          LinearIndependent ℝ ![w, curveVelocity I (fun τ : ℝ ↦ riemannianExp I M p (τ • u)) t] →
          (leviCivitaConnection I M).sectionalCurvature
            (isMetricCompatible_leviCivitaConnection I)
            (riemannianExp I M p (t • u)) w
            (curveVelocity I (fun τ : ℝ ↦ riemannianExp I M p (τ • u)) t) ≤ b)
    (v : TangentSpace I q) :
    radialDistancePotentialSecondDeriv b (dist p q) * ‖v‖ ^ 2 ≤
      hessian I (radialPotentialOnNormalBall I M b p r) q v v := by
  rcases eq_or_ne q p with rfl | hne
  · rw [dist_self, hessian_radialPotentialOnNormalBall_self hU v]
  · let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
    let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
      IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
    have hpos : 0 < dist p q := dist_pos.mpr hne.symm
    have hdom_q : InRadialComparisonDomain b (dist p q) :=
      (inRadialComparisonDomain_iff b (dist p q)).mpr ⟨hpos, hdom⟩
    have hpot_c2 : ContMDiffAt I 𝓘(ℝ) 2 (radialPotentialOnNormalBall I M b p r) q :=
      ((contMDiffOn_radialPotentialOnNormalBall hU).contMDiffAt
        (Metric.isOpen_ball.mem_nhds hq)).of_le (by simp)
    have hdist_c2 : ContMDiffAt I 𝓘(ℝ) 2 (dist p) q :=
      (contMDiffAt_dist_of_mem_ball_ne hU hq hne).of_le (by simp)
    have hphi_c2 : ContDiffAt ℝ 2 (radialDistancePotential b) (dist p q) :=
      ((contDiff_radialDistancePotential b).of_le (by simp)).contDiffAt
    have hev : radialPotentialOnNormalBall I M b p r =ᶠ[𝓝 q]
        radialDistancePotential b ∘ dist p := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hq] with x hx
      exact radialPotentialOnNormalBall_eq_radialDistancePotential hU hx
    rw [hessian_eq_of_eventuallyEq hpot_c2 hev v v,
      hessian_comp (I := I) hphi_c2 hdist_c2 v v]
    have hd1 : deriv (radialDistancePotential b) (dist p q) =
        radialDistancePotentialDeriv b (dist p q) :=
      deriv_radialDistancePotential b (dist p q)
    have hd2 : deriv (deriv (radialDistancePotential b)) (dist p q) =
        radialDistancePotentialSecondDeriv b (dist p q) := by
      have hfun : deriv (radialDistancePotential b) = radialDistancePotentialDeriv b :=
        funext (deriv_radialDistancePotential b)
      rw [hfun, deriv_radialDistancePotentialDeriv]
    rw [hd1, hd2, ← inner_mgradient]
    have hcomp_dist := hessian_dist_ge_curvatureCotangent_sub_sq hU hq hne
      hdom_q.lt_pi_div_sqrt_of_pos hK v
    have hderiv_pos : 0 < radialDistancePotentialDeriv b (dist p q) :=
      radialDistancePotentialDeriv_pos hdom_q
    have hmul := mul_le_mul_of_nonneg_left hcomp_dist hderiv_pos.le
    have hode := radialDistancePotentialSecondDeriv_eq_deriv_mul_curvatureCotangent hdom_q
    nlinarith [hmul, hode]

/-- **Geodesic-reversal logarithm gradient identity.** On overlapping normal balls of radius `r` at
`a` and `b` with `b ∈ Metric.ball a r` and `b ≠ a`, the reverse logarithm satisfies
`riemannianLog I M b (Metric.ball 0 r) a = -(dist a b) • mgradient I (dist a) b`. -/
theorem riemannianLog_symm_eq_neg_dist_smul_mgradient_dist {a b : M} {r : ℝ}
    (hUa : IsNormalDomain I M a (Metric.ball 0 r))
    (hUb : IsNormalDomain I M b (Metric.ball 0 r))
    (hb : b ∈ Metric.ball a r) (hne : b ≠ a) :
    riemannianLog I M b (Metric.ball 0 r) a = -(dist a b) • mgradient I (dist a) b := by
  set v : TangentSpace I a := riemannianLog I M a (Metric.ball 0 r) b
  have hb_img := mem_image_riemannianExp_ball_of_mem_ball hUa hb
  have hv_mem : v ∈ Metric.ball (0 : TangentSpace I a) r := riemannianLog_mem hb_img
  have hv_exp : riemannianExp I M a v = b := riemannianExp_riemannianLog hb_img
  have hv_norm : ‖v‖ = dist a b := norm_riemannianLog_eq_dist hUa hb
  have hd_pos : 0 < dist a b := dist_pos.mpr hne.symm
  have hv_ne : v ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hv_norm; exact hd_pos.ne hv_norm
  have h1_mem : (1 : ℝ) ∈ geodesicInterval I M a v :=
    mem_expDomain_iff.mp (hUa.subset_expDomain hv_mem)
  set q₁ : M := maximalGeodesic I M a v 1
  have hq₁_exp : q₁ = riemannianExp I M a v := (riemannianExp_def a v).symm
  have hq₁ : q₁ = b := hq₁_exp.trans hv_exp
  set w : TangentSpace I q₁ :=
    curveVelocityWithin I (maximalGeodesic I M a v) (geodesicInterval I M a v) 1
  have hw_mem : -w ∈ Metric.ball (0 : TangentSpace I q₁) r := by
    rw [mem_ball_zero_iff, norm_neg, norm_curveVelocityWithin_maximalGeodesic h1_mem, hv_norm]
    simpa only [dist_comm] using Metric.mem_ball.mp hb
  have hexp_neg_w : riemannianExp I M q₁ (-w) = a := by
    have hadd := maximalGeodesic_add h1_mem
      (by simpa only [add_neg_cancel] using zero_mem_geodesicInterval :
        (1 : ℝ) + (-1) ∈ geodesicInterval I M a v)
    rw [add_neg_cancel, maximalGeodesic_zero] at hadd
    rw [show -w = (-1 : ℝ) • w by simp, riemannianExp_smul]
    exact hadd.symm
  have hw_eq_grad : w = dist a b • mgradient I (dist a) q₁ := by
    have hmax_eq : maximalGeodesic I M a v = fun t : ℝ ↦ riemannianExp I M a (t • v) :=
      funext fun t ↦ (riemannianExp_smul a v t).symm
    have h1v : (1 : ℝ) • v ∈ expDomain I M a := by
      rw [one_smul]; exact hUa.subset_expDomain hv_mem
    have hw_vel : w = curveVelocity I (maximalGeodesic I M a v) 1 :=
      curveVelocityWithin_of_mem_nhds (isOpen_geodesicInterval.mem_nhds h1_mem)
    have hmf : mfderiv 𝓘(ℝ, TangentSpace I a) I (riemannianExp I M a) v v =
        dist a b • mgradient I (dist a) (riemannianExp I M a v) := by
      rw [mgradient_dist_riemannianExp hUa hv_mem hv_ne]
      have hlin := (mfderiv 𝓘(ℝ, TangentSpace I a) I (riemannianExp I M a) v).map_smul
        (dist a b) (‖v‖⁻¹ • v : TangentSpace 𝓘(ℝ, TangentSpace I a) v)
      rw [← hlin]
      congr 1
      change (v : TangentSpace I a) = dist a b • (‖v‖⁻¹ • v)
      rw [smul_smul, ← hv_norm, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv_ne), one_smul]
    have hstep1 : ∀ (γ₁ γ₂ : ℝ → M) (hγ : γ₁ = γ₂) (p : M) (hp1 : γ₁ 1 = p) (hp2 : γ₂ 1 = p),
        (hp1 ▸ curveVelocity I γ₁ 1 : TangentSpace I p) =
          (hp2 ▸ curveVelocity I γ₂ 1 : TangentSpace I p) := by
      intro γ₁ γ₂ hγ p hp1 hp2; subst hγ; rfl
    have hstep2 : ∀ (u : TangentSpace I a) (hu : u = v),
        (congrArg (riemannianExp I M a) hu ▸
          mfderiv 𝓘(ℝ, TangentSpace I a) I (riemannianExp I M a) u v :
          TangentSpace I (riemannianExp I M a v)) =
        mfderiv 𝓘(ℝ, TangentSpace I a) I (riemannianExp I M a) v v := by
      intro u hu; subst hu; rfl
    have htr : ∀ (p : M) (hp : q₁ = p),
        (hp ▸ w : TangentSpace I p) = dist a b • mgradient I (dist a) p →
        w = dist a b • mgradient I (dist a) q₁ := by
      intro p hp hh; subst hp; exact hh
    refine htr (riemannianExp I M a v) hq₁_exp ?_
    rw [hw_vel, hstep1 _ _ hmax_eq (riemannianExp I M a v) hq₁_exp
      (congrArg (riemannianExp I M a) (one_smul ℝ v)), curveVelocity_riemannianExp_smul h1v,
      hstep2 ((1 : ℝ) • v) (one_smul ℝ v), hmf]
  have htr : ∀ (q : M) (hq : q₁ = q) (hUq : IsNormalDomain I M q (Metric.ball 0 r)),
      riemannianLog I M q (Metric.ball 0 r) a = -(dist a b) • mgradient I (dist a) q := by
    intro q hq hUq; subst hq
    have hlog := hUq.riemannianLog_riemannianExp hw_mem
    rw [hexp_neg_w] at hlog; rw [hlog, hw_eq_grad, neg_smul]
  exact htr b hq₁ hUb

/-- Gradient of `radialPotentialOnNormalBall I M κ a r` at `b ≠ a` expressed via `log_b a`. -/
theorem mgradient_radialPotentialOnNormalBall_eq_smul_riemannianLog {a b : M} {r κ : ℝ}
    (hUa : IsNormalDomain I M a (Metric.ball 0 r))
    (hUb : IsNormalDomain I M b (Metric.ball 0 r))
    (hb : b ∈ Metric.ball a r) (hne : b ≠ a) :
    mgradient I (radialPotentialOnNormalBall I M κ a r) b =
      -(radialDistancePotentialDeriv κ (dist a b) / dist a b) •
        riemannianLog I M b (Metric.ball 0 r) a := by
  have hd_pos : 0 < dist a b := dist_pos.mpr hne.symm
  rw [mgradient_radialPotentialOnNormalBall_of_ne hUa hb hne,
    riemannianLog_symm_eq_neg_dist_smul_mgradient_dist hUa hUb hb hne, smul_smul]
  congr 1; field_simp [hd_pos.ne']

/-- Gradient of the squared distance potential `radialPotentialOnNormalBall I M 0 a r` at any
`b ∈ Metric.ball a r` equals `(-2 : ℝ) • riemannianLog I M b (Metric.ball 0 r) a`. -/
theorem mgradient_radialPotentialOnNormalBall_zero_eq_neg_two_smul {a b : M} {r : ℝ}
    (hUa : IsNormalDomain I M a (Metric.ball 0 r))
    (hUb : IsNormalDomain I M b (Metric.ball 0 r))
    (hb : b ∈ Metric.ball a r) :
    mgradient I (radialPotentialOnNormalBall I M 0 a r) b =
      (-2 : ℝ) • riemannianLog I M b (Metric.ball 0 r) a := by
  rcases eq_or_ne b a with rfl | hne
  · rw [mgradient_radialPotentialOnNormalBall_self hUa, hUa.riemannianLog_self, smul_zero]
  · have hd_pos : 0 < dist a b := dist_pos.mpr hne.symm
    rw [mgradient_radialPotentialOnNormalBall_eq_smul_riemannianLog hUa hUb hb hne,
      radialDistancePotentialDeriv_zero_left]
    congr 1; field_simp [hd_pos.ne']

/-- Expansion of the Hessian of `radialPotentialOnNormalBall I M 0 a r` away from the center `a`
in terms of the gradient and Hessian of `dist a`. -/
theorem hessian_radialPotentialOnNormalBall_zero_of_ne {a q : M} {r : ℝ}
    (hUa : IsNormalDomain I M a (Metric.ball 0 r)) (hq : q ∈ Metric.ball a r) (hne : q ≠ a)
    (w : TangentSpace I q) :
    hessian I (radialPotentialOnNormalBall I M 0 a r) q w w =
      2 * (inner ℝ (mgradient I (dist a) q) w) ^ 2 +
        2 * dist a q * hessian I (dist a) q w w := by
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hpot_c2 : ContMDiffAt I 𝓘(ℝ) 2 (radialPotentialOnNormalBall I M 0 a r) q :=
    ((contMDiffOn_radialPotentialOnNormalBall hUa).contMDiffAt
      (Metric.isOpen_ball.mem_nhds hq)).of_le (by simp)
  have hdist_c2 : ContMDiffAt I 𝓘(ℝ) 2 (dist a) q :=
    (contMDiffAt_dist_of_mem_ball_ne hUa hq hne).of_le (by simp)
  have hev : radialPotentialOnNormalBall I M 0 a r =ᶠ[𝓝 q] fun x ↦ (dist a x) ^ 2 := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hq] with x hx
    rw [radialPotentialOnNormalBall_eq_radialDistancePotential hUa hx,
      radialDistancePotential_zero_left]
  rw [hessian_eq_of_eventuallyEq hpot_c2 hev w w, hessian_sq hdist_c2 w w,
    ← inner_mgradient]
  ring

/-- First and second derivatives and constant speed of a smooth radial potential
`radialPotentialOnNormalBall I M κ a r` composed with a normal geodesic `t ↦ exp_b(t • v)`. -/
theorem hasDerivAt_radialPotential_comp_exp_smul {a b : M} {r κ T : ℝ}
    {v : TangentSpace I b} (hUa : IsNormalDomain I M a (Metric.ball 0 r))
    (hUb : IsNormalDomain I M b (Metric.ball 0 r))
    (hv_ball : ∀ t ∈ Icc 0 T, t • v ∈ Metric.ball (0 : TangentSpace I b) r)
    (hγ_ball : ∀ t ∈ Icc 0 T, riemannianExp I M b (t • v) ∈ Metric.ball a r) :
    let γ : ℝ → M := fun t ↦ riemannianExp I M b (t • v)
    let f : M → ℝ := radialPotentialOnNormalBall I M κ a r
    (∀ t ∈ Icc 0 T, HasDerivAt (f ∘ γ) (inner ℝ (mgradient I f (γ t)) (curveVelocity I γ t)) t) ∧
    (∀ t ∈ Icc 0 T, HasDerivAt (deriv (f ∘ γ))
      (hessian I f (γ t) (curveVelocity I γ t) (curveVelocity I γ t)) t) ∧
    (∀ t ∈ Icc 0 T, ‖curveVelocity I γ t‖ = ‖v‖) := by
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let γ : ℝ → M := fun t ↦ riemannianExp I M b (t • v)
  let f : M → ℝ := radialPotentialOnNormalBall I M κ a r
  have hγ_max : γ = maximalGeodesic I M b v := funext fun t ↦ riemannianExp_smul b v t
  have hmem_geo : ∀ t ∈ Icc 0 T, t ∈ geodesicInterval I M b v := fun t ht ↦
    mem_geodesicInterval_iff_smul_mem_expDomain.mpr (hUb.subset_expDomain (hv_ball t ht))
  have hγ_geo : IsGeodesicCurveOn I (maximalGeodesic I M b v) (geodesicInterval I M b v) :=
    (isGeodesicCurveOnFrom_maximalGeodesic b v).isGeodesicCurveOn
  have h1 : ∀ t ∈ Icc 0 T,
      HasDerivAt (f ∘ γ) (inner ℝ (mgradient I f (γ t)) (curveVelocity I γ t)) t := by
    intro t ht
    have hft : MDifferentiableAt I 𝓘(ℝ) f (γ t) :=
      ((contMDiffOn_radialPotentialOnNormalBall hUa).contMDiffAt
        (Metric.isOpen_ball.mem_nhds (hγ_ball t ht))).mdifferentiableAt (by simp)
    have hγt : MDifferentiableAt 𝓘(ℝ, ℝ) I γ t := by
      rw [hγ_max]
      exact (hγ_geo.contMDiffOn_infty.contMDiffAt
        (isOpen_geodesicInterval.mem_nhds (hmem_geo t ht))).mdifferentiableAt (by simp)
    have hm := hasMFDerivAt_iff_hasFDerivAt.mp (hft.hasMFDerivAt.comp t hγt.hasMFDerivAt)
    have hcomp : HasDerivAt (f ∘ γ) (mvfderiv I f (γ t) (curveVelocity I γ t)) t := by
      refine hasDerivAt_iff_hasFDerivAt.mpr
        (hm.congr_fderiv (ContinuousLinearMap.ext fun x : ℝ ↦ ?_))
      have hscal : (mfderiv 𝓘(ℝ, ℝ) I γ t) (x : TangentSpace 𝓘(ℝ, ℝ) t) =
          x • curveVelocity I γ t := by
        calc (mfderiv 𝓘(ℝ, ℝ) I γ t) (x : TangentSpace 𝓘(ℝ, ℝ) t)
            = (mfderiv 𝓘(ℝ, ℝ) I γ t) (x • (1 : TangentSpace 𝓘(ℝ, ℝ) t)) :=
              congrArg (mfderiv 𝓘(ℝ, ℝ) I γ t) (mul_one x).symm
          _ = x • curveVelocity I γ t := by rw [map_smul, curveVelocity_apply]; rfl
      change (mfderiv I 𝓘(ℝ) f (γ t)) ((mfderiv 𝓘(ℝ, ℝ) I γ t) (x : TangentSpace 𝓘(ℝ, ℝ) t)) =
        x • mvfderiv I f (γ t) (curveVelocity I γ t)
      rw [hscal, map_smul]; rfl
    rwa [← inner_mgradient] at hcomp
  have h2 : ∀ t ∈ Icc 0 T, HasDerivAt (deriv (f ∘ γ))
      (hessian I f (γ t) (curveVelocity I γ t) (curveVelocity I γ t)) t := by
    intro t ht
    have ht_geo : t ∈ geodesicInterval I M b v := hmem_geo t ht
    have hf_c2 : ContMDiffAt I 𝓘(ℝ) 2 f (γ t) :=
      ((contMDiffOn_radialPotentialOnNormalBall hUa).contMDiffAt
        (Metric.isOpen_ball.mem_nhds (hγ_ball t ht))).of_le (by simp)
    let w : TangentSpace I (γ t) := curveVelocity I γ t
    let δ : ℝ → M := maximalGeodesic I M (γ t) w
    have hδ0 : δ 0 = γ t := maximalGeodesic_zero (γ t) w
    have hδ_vel0 : (hδ0 ▸ curveVelocity I δ 0 : TangentSpace I (γ t)) = w := by
      have hvel := (isGeodesicCurveOnFrom_maximalGeodesic (γ t) w).velocity_heq
      rw [curveVelocityWithin_of_mem_nhds (isOpen_geodesicInterval.mem_nhds
        zero_mem_geodesicInterval)] at hvel
      have hcast : ∀ (q : M) (hq : q = γ t) (u : TangentSpace I q),
          HEq (hq ▸ u : TangentSpace I (γ t)) u := fun q hq u ↦ by subst hq; rfl
      exact eq_of_heq ((hcast (δ 0) hδ0 (curveVelocity I δ 0)).trans hvel)
    have hsec_δ := hasDerivAt_deriv_comp_geodesicOn_eq_hessian hf_c2
      (isOpen_geodesicInterval.mem_nhds zero_mem_geodesicInterval)
      (isGeodesicCurveOnFrom_maximalGeodesic (γ t) w).isGeodesicCurveOn hδ0
    rw [hδ_vel0] at hsec_δ
    have hshift_nhds : ∀ᶠ τ in 𝓝 (0 : ℝ), t + τ ∈ geodesicInterval I M b v := by
      have hcont : ContinuousAt (fun τ : ℝ ↦ t + τ) 0 :=
        (continuous_const.add continuous_id).continuousAt
      exact hcont.preimage_mem_nhds
        (by simpa only [add_zero] using isOpen_geodesicInterval.mem_nhds ht_geo)
    have hδ_ev : (f ∘ δ) =ᶠ[𝓝 (0 : ℝ)] fun τ ↦ (f ∘ γ) (t + τ) := by
      filter_upwards [hshift_nhds] with τ hτ
      have hadd := maximalGeodesic_add ht_geo hτ
      have hδ_eq : δ τ = γ (t + τ) := by
        have htr : ∀ (γ₁ : ℝ → M) (h : γ₁ = γ),
            maximalGeodesic I M (γ₁ t) (curveVelocity I γ₁ t) τ =
              maximalGeodesic I M (γ t) (curveVelocity I γ t) τ := by
          intro γ₁ h; subst h; rfl
        have hvel_eq : curveVelocityWithin I (maximalGeodesic I M b v)
            (geodesicInterval I M b v) t = curveVelocity I (maximalGeodesic I M b v) t :=
          curveVelocityWithin_of_mem_nhds (isOpen_geodesicInterval.mem_nhds ht_geo)
        dsimp only [δ, w]
        rw [← htr (maximalGeodesic I M b v) hγ_max.symm, ← hvel_eq, ← hadd, hγ_max]
      simp only [Function.comp_apply, hδ_eq]
    have hderiv_ev : deriv (f ∘ δ) =ᶠ[𝓝 (0 : ℝ)] fun τ ↦ deriv (f ∘ γ) (t + τ) := by
      filter_upwards [hδ_ev.eventuallyEq_nhds] with τ hτ
      rw [hτ.deriv_eq, deriv_comp_const_add (f ∘ γ) t τ]
    have hshift0 := hsec_δ.congr_of_eventuallyEq hderiv_ev.symm
    have hsub := HasDerivAt.comp_of_eq t hshift0 ((hasDerivAt_id' t).sub_const t) (sub_self t).symm
    simpa only [Function.comp_def, add_sub_cancel, mul_one] using hsub
  have h3 : ∀ t ∈ Icc 0 T, ‖curveVelocity I γ t‖ = ‖v‖ := fun t ht ↦ by
    rw [hγ_max, ← curveVelocityWithin_of_mem_nhds
      (isOpen_geodesicInterval.mem_nhds (hmem_geo t ht)),
      norm_curveVelocityWithin_maximalGeodesic (hmem_geo t ht)]
  exact ⟨h1, h2, h3⟩

end UpperComparison

/-! ### 2. Concrete Euclidean witness -/

section Witnesses

/-- **Concrete witness for upper Hessian comparison on `EuclideanSpace ℝ (Fin 2)`.** At `e₀` in
the normal ball `Metric.ball 0 2`, `hessian (dist 0)` along the orthogonal vector `e₁` equals `1`,
attaining equality for `a = 0` and strict inequality against `curvatureCotangent (-1) 1 = coth 1`.
-/
theorem upperHessianComparison_euclideanSpace_witness :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let e₁ : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) e₀ :=
      (NormedSpace.fromTangentSpace e₀).symm (EuclideanSpace.single 1 1)
    hessian 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (dist (0 : EuclideanSpace ℝ (Fin 2))) e₀ e₁ e₁ ≤
        curvatureCotangent 0 (dist (0 : EuclideanSpace ℝ (Fin 2)) e₀) * ‖e₁‖ ^ 2 ∧
      hessian 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (dist (0 : EuclideanSpace ℝ (Fin 2))) e₀ e₁ e₁ <
        curvatureCotangent (-1) (dist (0 : EuclideanSpace ℝ (Fin 2)) e₀) * ‖e₁‖ ^ 2 := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) e₀ :=
    (NormedSpace.fromTangentSpace e₀).symm (EuclideanSpace.single 1 1)
  have h1 := hessian_dist_euclideanSpace_eq
  refine ⟨h1.1.le, ?_⟩
  have hnot := not_hessian_dist_ge_curvatureCotangent_of_greater_curvature
  exact lt_of_not_ge hnot

end Witnesses

end Riemannian
