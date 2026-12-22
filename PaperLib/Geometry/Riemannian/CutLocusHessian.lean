/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.CutDomain
public import PaperLib.Geometry.Riemannian.HessianComparison
public import PaperLib.Geometry.Riemannian.SplitComparison
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Sectional.Basic

import PaperLib.Geometry.Riemannian.BonnetMyers
import PaperLib.Geometry.Riemannian.ParallelTransport
import PaperLib.Geometry.Riemannian.SecondVariation
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Curve
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Completeness
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.ConstantSpeed
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Corner
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Euclidean
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Gauss.Basic
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Gauss.Distance
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Minimizing
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Reparametrization
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Trajectory
import TauCeti.Geometry.Manifold.Riemannian.Gradient.ChainRule
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Hessian.ChainRule
import TauCeti.Geometry.Manifold.Riemannian.Hessian.Eikonal
import TauCeti.Geometry.Manifold.Riemannian.Jacobi.ExpKernel
import TauCeti.Geometry.Manifold.Riemannian.Jacobi.Reparametrization
import TauCeti.Geometry.Manifold.Riemannian.Jacobi.Tangential
import TauCeti.Geometry.Manifold.Riemannian.Jacobi.Variation

/-!
# Lower-Curvature Hessian Comparison and Calabi Upper-Support Functions

This module develops the Riemannian Hessian comparison theorem under a lower radial sectional
curvature bound, Calabi's cut-locus avoidance lemma and smooth upper-support distance functions
near cut points, the pointwise sectional-to-Ricci lower bound, and concrete Euclidean witnesses
(see Petersen, *Riemannian Geometry*, 3rd ed., Springer GTM 171, 2016, Chapters 6–7, and
Calabi, *Duke Math. J.* 25, 1958). It also re-exports `PaperLib.Geometry.Riemannian.CutDomain`.

## Main declarations
* `Manifold.hessian_dist_le_curvatureCotangent_sub_sq_of_isNormalDomain`,
  `Manifold.hessian_dist_le_curvatureCotangent_sub_sq_of_mem_ball`,
  `Manifold.hessian_dist_le_curvatureCotangent_sub_sq_of_notMem_cutLocus`:
  Riemannian Hessian comparison upper bound under a lower radial sectional curvature bound `≥ k`
  on general minimizing normal domains, normal balls, and away from the cut locus.
* `Manifold.notMem_cutLocus_along_minimizing`,
  `Manifold.exists_calabi_upperSupport_of_sectionalCurvature_ge_mem_ball`,
  `Manifold.exists_calabi_upperSupport_of_sectionalCurvature_ge`:
  Calabi's cut-locus avoidance along interior points of minimizing geodesics and existence of
  local `C^∞` upper-support distance functions `δ + dist (γ δ) ·` with controlled Hessian near
  arbitrary points `q ≠ p` (both on `Metric.ball p R` and globally on `M`, for all `k : ℝ`).
* `Manifold.ricciTensor_ge_of_sectionalCurvature_ge`:
  pointwise sectional-to-Ricci lower bound `Ric(X, X) ≥ (n - 1) k ‖X‖²`.
* `Manifold.cutLocus_euclideanSpace_eq_empty`,
  `Manifold.hessian_dist_le_curvatureCotangent_euclideanSpace_eq`,
  `Manifold.not_hessian_dist_le_curvatureCotangent_of_less_curvature`:
  flat Euclidean empty cut locus, exact Hessian comparison equality for arbitrary `E, p, q, X`,
  and curvature-bound sharpness for arbitrary `dim E ≥ 2` and `k > 0`.

## References

* Weiyang Li, Fanheng Xu, *Interior gradient estimates for mean curvature equations on
  Riemannian manifolds*, arXiv:2610.24745 (2026) (source licensed under CC BY 4.0).
-/

public noncomputable section

open TauCeti TauCeti.Manifold Bundle CovariantDerivative Filter Function Manifold MeasureTheory
  Metric Module Set Topology
open scoped ContDiff ENNReal InnerProductSpace Manifold RealInnerProductSpace Topology

namespace Manifold

/-! ### 1. Lower-curvature Riemannian Hessian comparison (Petersen Theorem 6.4.3) -/

section LowerCurvatureHessianComparison

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private theorem norm_smul_inv_norm_eq_one {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {w : F} (hw : w ≠ 0) : ‖‖w‖⁻¹ • w‖ = 1 := by
  have hpos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private theorem norm_cast_tangent {q₁ q₂ : M} (hq : q₁ = q₂) (u : TangentSpace I q₁) :
    ‖(hq ▸ u : TangentSpace I q₂)‖ = ‖u‖ := by
  subst hq; rfl

private theorem contMDiffAt_dist_of_isNormalDomain {p q : M} {U : Set (TangentSpace I p)}
    (hU : IsNormalDomain I M p U)
    (hdist : ∀ w ∈ U, dist p (riemannianExp I M p w) = ‖w‖)
    (hq : q ∈ riemannianExp I M p '' U) (hne : q ≠ p) :
    ContMDiffAt I 𝓘(ℝ) ∞ (dist p) q := by
  have hv_ne : riemannianLog I M p U q ≠ 0 := by
    intro h0
    have hexp := riemannianExp_riemannianLog hq
    rw [h0, riemannianExp_zero] at hexp
    exact hne hexp.symm
  have hlog : ContMDiffAt I 𝓘(ℝ, TangentSpace I p) ∞ (riemannianLog I M p U) q :=
    hU.contMDiffOn_riemannianLog.contMDiffAt (hU.isOpen_image.mem_nhds hq)
  have hnorm : ContMDiffAt I 𝓘(ℝ) ∞ (fun x ↦ ‖riemannianLog I M p U x‖) q :=
    (contDiffAt_norm ℝ hv_ne).contMDiffAt.comp q hlog
  refine hnorm.congr_of_eventuallyEq ?_
  filter_upwards [hU.isOpen_image.mem_nhds hq] with x hx
  have hexp := riemannianExp_riemannianLog hx
  calc dist p x
      = dist p (riemannianExp I M p (riemannianLog I M p U x)) := by rw [hexp]
    _ = ‖riemannianLog I M p U x‖ := hdist _ (riemannianLog_mem hx)

private theorem mgradient_dist_riemannianExp_of_isNormalDomain {p : M}
    {U : Set (TangentSpace I p)} (hU : IsNormalDomain I M p U)
    (hdist : ∀ w ∈ U, dist p (riemannianExp I M p w) = ‖w‖)
    {v : TangentSpace I p} (hv : v ∈ U) (hv0 : v ≠ 0) :
    mgradient I (dist p) (riemannianExp I M p v) =
      mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v (‖v‖⁻¹ • v) := by
  let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  have hv_exp : v ∈ expDomain I M p := hU.subset_expDomain hv
  have hv_norm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  have hq_img : riemannianExp I M p v ∈ riemannianExp I M p '' U := mem_image_of_mem _ hv
  have hq_ne : riemannianExp I M p v ≠ p := by
    intro h
    have hd := hdist v hv
    rw [h, dist_self] at hd
    exact hv_norm_pos.ne hd
  have hdist_mdiff : MDifferentiableAt I 𝓘(ℝ) (dist p) (riemannianExp I M p v) :=
    (contMDiffAt_dist_of_isNormalDomain hU hdist hq_img hq_ne).mdifferentiableAt (by simp)
  have hexp_mdiff : MDifferentiableAt 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v :=
    (contMDiffAt_riemannianExp hv_exp).mdifferentiableAt (by simp)
  refine ext_inner_right ℝ fun X ↦ ?_
  let w : TangentSpace I p :=
    mfderiv I 𝓘(ℝ, TangentSpace I p) (riemannianLog I M p U) (riemannianExp I M p v) X
  have hX : mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v w = X :=
    DFunLike.congr_fun (hU.mfderiv_riemannianExp_comp_mfderiv_riemannianLog hv) X
  have hcomp_dist : dist p ∘ riemannianExp I M p =ᶠ[𝓝 v] fun y ↦ ‖y‖ := by
    filter_upwards [hU.isOpen.mem_nhds hv] with y hy
    exact hdist y hy
  have hnorm_deriv : HasFDerivAt (fun y : TangentSpace I p ↦ ‖y‖)
      (innerSL ℝ (‖v‖⁻¹ • v)) v := by
    have hsq := (hasStrictFDerivAt_norm_sq v).hasFDerivAt
    have hsqrt := (Real.hasDerivAt_sqrt (pow_ne_zero 2 hv_norm_pos.ne')).comp_hasFDerivAt v hsq
    have hfun : ((fun x : ℝ ↦ Real.sqrt x) ∘ fun y : TangentSpace I p ↦ ‖y‖ ^ 2) =
        fun y : TangentSpace I p ↦ ‖y‖ :=
      funext fun y ↦ Real.sqrt_sq (norm_nonneg y)
    rw [hfun] at hsqrt
    refine hsqrt.congr_fderiv ?_
    ext y
    simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
      real_inner_smul_left, Real.sqrt_sq hv_norm_pos.le]
    field_simp [hv_norm_pos.ne']
  have hcomp_hasMF : HasMFDerivAt 𝓘(ℝ, TangentSpace I p) 𝓘(ℝ)
      (dist p ∘ riemannianExp I M p) v
      (innerSL ℝ (E := TangentSpace I p) (‖v‖⁻¹ • v)) :=
    (hasMFDerivAt_iff_hasFDerivAt (𝕜 := ℝ) (E := TangentSpace I p) (E' := ℝ).mpr
      hnorm_deriv).congr_of_eventuallyEq_abuse hcomp_dist
  have hmvf : mvfderiv I (dist p) (riemannianExp I M p v) X = inner ℝ (‖v‖⁻¹ • v) w := by
    have h1 := hasMFDerivAt_unique (hdist_mdiff.hasMFDerivAt.comp v hexp_mdiff.hasMFDerivAt)
      hcomp_hasMF
    have h2 := DFunLike.congr_fun h1 w
    change mvfderiv I (dist p) (riemannianExp I M p v)
        (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v w) =
      inner ℝ (‖v‖⁻¹ • v) w at h2
    rwa [hX] at h2
  rw [inner_mgradient, hmvf, ← hX]
  let L : TangentSpace I p →L[ℝ] TangentSpace I (riemannianExp I M p v) :=
    mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v
  change inner ℝ (‖v‖⁻¹ • v) w = inner ℝ (L (‖v‖⁻¹ • v)) (L w)
  rw [L.map_smul, real_inner_smul_left, real_inner_smul_left]
  congr 1
  exact (inner_mfderiv_riemannianExp_radial hv_exp).symm

private theorem norm_mgradient_dist_of_isNormalDomain {p q : M} {U : Set (TangentSpace I p)}
    (hU : IsNormalDomain I M p U)
    (hdist : ∀ w ∈ U, dist p (riemannianExp I M p w) = ‖w‖)
    (hq : q ∈ riemannianExp I M p '' U) (hne : q ≠ p) :
    ‖mgradient I (dist p) q‖ = 1 := by
  set v : TangentSpace I p := riemannianLog I M p U q
  have hv_mem : v ∈ U := riemannianLog_mem hq
  have hv_ne : v ≠ 0 := by
    intro h0
    have hexp := riemannianExp_riemannianLog hq
    dsimp only [v] at h0
    rw [h0, riemannianExp_zero] at hexp
    exact hne hexp.symm
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  have hmain : ∀ (z : M), riemannianExp I M p v = z → ‖mgradient I (dist p) z‖ = 1 := by
    intro z hz
    subst hz
    rw [mgradient_dist_riemannianExp_of_isNormalDomain hU hdist hv_mem hv_ne]
    set u : TangentSpace I p := ‖v‖⁻¹ • v
    have hu : ‖u‖ = 1 := norm_smul_inv_norm_eq_one hv_ne
    have hv_eq : ‖v‖ • u = v := smul_inv_smul₀ hv_pos.ne' v
    have h1 := inner_mfderiv_riemannianExp_unit_radial (I := I) (M := M) (p := p)
      (v := u) (r := ‖v‖) (hv_eq.symm ▸ hU.subset_expDomain hv_mem) hu
    rw [hv_eq, real_inner_self_eq_norm_sq] at h1
    nlinarith [norm_nonneg (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v u)]
  exact hmain q (riemannianExp_riemannianLog hq)

private theorem hessian_dist_mgradient_of_isNormalDomain {p q : M} {U : Set (TangentSpace I p)}
    (hU : IsNormalDomain I M p U)
    (hdist : ∀ w ∈ U, dist p (riemannianExp I M p w) = ‖w‖)
    (hq : q ∈ riemannianExp I M p '' U) (hne : q ≠ p)
    (X : TangentSpace I q) :
    hessian I (dist p) q (mgradient I (dist p) q) X = 0 := by
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hf : ContMDiffAt I 𝓘(ℝ) 2 (dist p) q :=
    (contMDiffAt_dist_of_isNormalDomain hU hdist hq hne).of_le (by simp)
  have hc : (fun y ↦ ‖mgradient I (dist p) y‖ ^ 2) =ᶠ[𝓝 q] fun _ ↦ (1 : ℝ) := by
    filter_upwards [hU.isOpen_image.mem_nhds hq, isOpen_ne.mem_nhds hne] with y hy hyne
    rw [norm_mgradient_dist_of_isNormalDomain hU hdist hy hyne, one_pow]
  exact hessian_mgradient_eq_zero_of_eventually_norm_sq_eq_const hf hc X

private theorem mgradient_dist_eq_curveVelocity_of_isNormalDomain {p : M}
    {U : Set (TangentSpace I p)} (hU : IsNormalDomain I M p U)
    (hdist : ∀ w ∈ U, dist p (riemannianExp I M p w) = ‖w‖)
    {s : ℝ} {u : TangentSpace I p} (hu : ‖u‖ = 1) (hs : 0 < s) (hsu : s • u ∈ U) :
    mgradient I (dist p) (riemannianExp I M p (s • u)) =
      curveVelocity I (fun t : ℝ ↦ riemannianExp I M p (t • u)) s := by
  have hne : s • u ≠ 0 := by
    intro h
    have := congrArg norm h
    rw [norm_smul, Real.norm_of_nonneg hs.le, hu, mul_one, norm_zero] at this
    exact hs.ne' this
  have hnorm : ‖s • u‖ = s := by rw [norm_smul, Real.norm_of_nonneg hs.le, hu, mul_one]
  rw [mgradient_dist_riemannianExp_of_isNormalDomain hU hdist hsu hne, hnorm, smul_smul,
    inv_mul_cancel₀ hs.ne', one_smul, curveVelocity_riemannianExp_smul (hU.subset_expDomain hsu)]

omit [I.Boundaryless] in
private theorem acceleration_eq_zero_of_eventuallyEq {γ δ : ℝ → M}
    (hγ : γ =ᶠ[𝓝 (0 : ℝ)] δ) (hγ0 : γ 0 = δ 0)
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

private theorem hessian_dist_eq_geodesicIndexForm_of_isNormalDomain {p z : M}
    {U : Set (TangentSpace I p)} (hU : IsNormalDomain I M p U)
    (hdist : ∀ w ∈ U, dist p (riemannianExp I M p w) = ‖w‖)
    (hz : z ∈ riemannianExp I M p '' U) (hnez : z ≠ p)
    {X : TangentSpace I z} (hX : inner ℝ (mgradient I (dist p) z) X = 0) :
    let s := dist p z
    let v := riemannianLog I M p U z
    let u := ‖v‖⁻¹ • v
    let η := maximalGeodesic I M z X
    let F : ℝ → ℝ → M := fun ε t ↦
      riemannianExp I M p ((t / s) • riemannianLog I M p U (η ε))
    hessian I (dist p) z X X =
      geodesicIndexForm I (F 0) (variationField I F) (variationField I F) 0 s ∧
      F 0 = (fun t : ℝ ↦ riemannianExp I M p (t • u)) ∧
      IsJacobiFieldOn I (F 0) (variationField I F) (Icc 0 s) ∧
      variationField I F 0 = 0 ∧
      ∃ hFs0 : F 0 s = z, (hFs0 ▸ variationField I F s : TangentSpace I z) = X := by
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  set s : ℝ := dist p z
  have hs_pos : 0 < s := dist_pos.mpr hnez.symm
  set v : TangentSpace I p := riemannianLog I M p U z
  have hv_mem : v ∈ U := riemannianLog_mem hz
  have hv_exp : riemannianExp I M p v = z := riemannianExp_riemannianLog hz
  have hv_norm : ‖v‖ = s := by rw [← hdist v hv_mem, hv_exp]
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
  have hη_U_nhds : ∀ᶠ ε in 𝓝 (0 : ℝ),
      ε ∈ geodesicInterval I M z X ∧ η ε ∈ riemannianExp I M p '' U :=
    Filter.inter_mem (hη_open.mem_nhds h0_η)
      (hη_cont.preimage_mem_nhds (hU.isOpen_image.mem_nhds (hη0.symm ▸ hz)))
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.eventually_nhds_iff.mp hη_U_nhds
  let w : ℝ → TangentSpace I p := fun ε ↦ riemannianLog I M p U (η ε)
  let F : ℝ → ℝ → M := fun ε t ↦ riemannianExp I M p ((t / s) • w ε)
  have hw0 : w 0 = v := by simp [w, hη0, v]
  have hw_smooth : ∀ ε ∈ Metric.ball (0 : ℝ) δ,
      ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, TangentSpace I p) ∞ w ε := fun ε hε ↦ by
    have hε' := hδ_sub hε
    have hlog_sm := hU.contMDiffOn_riemannianLog.contMDiffAt (hU.isOpen_image.mem_nhds hε'.2)
    exact hlog_sm.comp ε (hη_geo.contMDiffOn_infty.contMDiffAt (hη_open.mem_nhds hε'.1))
  let raySet : Set ℝ := {t : ℝ | (t / s) • v ∈ U}
  have hray_open : IsOpen raySet :=
    hU.isOpen.preimage ((continuous_id.div_const s).smul continuous_const)
  have hIcc_ray : Icc (0 : ℝ) s ⊆ raySet := fun t ht ↦
    hU.smul_mem hv_mem (div_nonneg ht.1 hs_pos.le) ((div_le_one hs_pos).mpr ht.2)
  obtain ⟨ρ, hρ_pos, hρ_sub⟩ := isCompact_Icc.exists_thickening_subset_open hray_open hIcc_ray
  let tmin : ℝ := -(ρ / 2)
  let tmax : ℝ := s + ρ / 2
  have htmin_neg : tmin < 0 := neg_lt_zero.mpr (half_pos hρ_pos)
  have hs_tmax : s < tmax := lt_add_of_pos_right s (half_pos hρ_pos)
  have hIcc_sub_Ioo : Icc (0 : ℝ) s ⊆ Ioo tmin tmax := fun t ht ↦
    ⟨htmin_neg.trans_le ht.1, ht.2.trans_lt hs_tmax⟩
  have hF_dom : ∀ t ∈ Ioo tmin tmax, (t / s) • w 0 ∈ U := by
    intro t ht
    rw [hw0]
    refine hρ_sub (Metric.mem_thickening_iff.mpr ?_)
    by_cases ht0 : t < 0
    · refine ⟨0, left_mem_Icc.mpr hs_pos.le, ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_neg ht0]
      dsimp [tmin] at ht
      linarith [ht.1]
    · push Not at ht0
      by_cases hts : t ≤ s
      · exact ⟨t, ⟨ht0, hts⟩, by simp [hρ_pos]⟩
      · push Not at hts
        refine ⟨s, right_mem_Icc.mpr hs_pos.le, ?_⟩
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hts)]
        dsimp [tmax] at ht
        linarith [ht.2]
  have hF_smooth_at : ∀ t ∈ Ioo tmin tmax,
      ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ (fun q : ℝ × ℝ ↦ F q.1 q.2) (0, t) := by
    intro t ht
    have h1 : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ (fun q : ℝ × ℝ ↦ q.2 / s) (0, t) :=
      contMDiffAt_iff_contDiffAt.mpr (contDiffAt_snd.div_const s)
    have h2 : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, TangentSpace I p) ∞
        (fun q : ℝ × ℝ ↦ w q.1) (0, t) :=
      ContMDiffAt.comp (g := w) (f := Prod.fst) (0, t)
        (hw_smooth 0 (Metric.mem_ball_self hδ_pos))
        (contMDiffAt_iff_contDiffAt.mpr contDiffAt_fst)
    exact (contMDiffAt_riemannianExp (hU.subset_expDomain (hF_dom t ht))).comp (0, t) (h1.smul h2)
  have hF0_eq : F 0 = fun t : ℝ ↦ riemannianExp I M p (t • u) := by
    funext t; dsimp only [F]; rw [hw0, ← hsu, smul_smul, div_mul_cancel₀ _ hs_pos.ne']
  have hF_acc_zero : ∀ t ∈ Ioo tmin tmax,
      ∀ᶠ ε in 𝓝 (0 : ℝ), acceleration (leviCivitaConnection I M) (F ε) t = 0 := by
    intro t ht
    have hcont : ContinuousAt (fun ε ↦ (t / s) • w ε) 0 :=
      (hw_smooth 0 (Metric.mem_ball_self hδ_pos)).continuousAt.const_smul (t / s)
    filter_upwards [hcont.preimage_mem_nhds (hU.isOpen.mem_nhds (hF_dom t ht))] with ε hε
    have hgeod : t ∈ geodesicInterval I M p (s⁻¹ • w ε) := by
      rw [mem_geodesicInterval_iff_smul_mem_expDomain, smul_smul, ← div_eq_mul_inv]
      exact hU.subset_expDomain hε
    have hFe_eq : F ε = maximalGeodesic I M p (s⁻¹ • w ε) := by
      funext τ; dsimp only [F]; rw [← riemannianExp_smul, smul_smul, div_eq_mul_inv]
    rw [hFe_eq]
    exact acceleration_maximalGeodesic_eq_zero hgeod
  have hJ_jacobi_Ioo : IsJacobiFieldOn I (F 0) (variationField I F) (Ioo tmin tmax) :=
    isJacobiFieldOn_variationField isOpen_Ioo
      (fun t ht ↦ (hF_smooth_at t ht).of_le (by simp)) hF_acc_zero
  have hJ0 : variationField I F 0 = 0 := by
    rw [variationField_apply, show (fun q ↦ F q 0) = fun _ ↦ p from funext fun ε ↦ by simp [F]]
    exact curveVelocity_const (I := I) p
  have hF_right_ev : (fun ε ↦ F ε s) =ᶠ[𝓝 (0 : ℝ)] η := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ_pos)] with ε hε
    dsimp only [F, w]
    rw [div_self hs_pos.ne', one_smul, riemannianExp_riemannianLog (hδ_sub hε).2]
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
    have hw_mem := riemannianLog_mem hε'.2
    have hFe_eq : F ε = maximalGeodesic I M p (s⁻¹ • w ε) := by
      funext τ; dsimp only [F]; rw [← riemannianExp_smul, smul_smul, div_eq_mul_inv]
    have hs_mem : s ∈ geodesicInterval I M p (s⁻¹ • w ε) := by
      rw [mem_geodesicInterval_iff_smul_mem_expDomain, smul_smul, mul_inv_cancel₀ hs_pos.ne',
        one_smul]
      exact hU.subset_expDomain hw_mem
    rw [hFe_eq, energy_maximalGeodesic zero_mem_geodesicInterval hs_mem, sub_zero, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le), ← hdist (w ε) hw_mem,
      riemannianExp_riemannianLog hε'.2]
    field_simp [hs_pos.ne']
  have hacc_left : acceleration (leviCivitaConnection I M) (fun ε ↦ F ε 0) 0 = 0 := by
    have hconst : (fun ε ↦ F ε 0) = fun _ ↦ p := funext fun _ ↦ by simp [F]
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
    (contMDiffAt_dist_of_isNormalDomain hU hdist hz hnez).of_le (by simp)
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
  exact ⟨hsec_dist.unique (hsec_var.congr_of_eventuallyEq hderiv_ev), hF0_eq,
    hJ_jacobi_Ioo.mono (uniqueDiffOn_Icc hs_pos) hIcc_sub_Ioo, hJ0, ⟨hFs0, hJs⟩⟩

private theorem hessian_dist_le_curvatureCotangent_of_inner_eq_zero {p q : M}
    {U : Set (TangentSpace I p)} {k : ℝ} (hU : IsNormalDomain I M p U)
    (hdist : ∀ w ∈ U, dist p (riemannianExp I M p w) = ‖w‖)
    (hq : q ∈ riemannianExp I M p '' U) (hne : q ≠ p)
    (hdom : 0 < k → dist p q < Real.pi / Real.sqrt k)
    (hK : let v := riemannianLog I M p U q
      let u := ‖v‖⁻¹ • v
      ∀ t ∈ Ioo (0 : ℝ) (dist p q),
        ∀ w : TangentSpace I (riemannianExp I M p (t • u)),
          LinearIndependent ℝ ![w, curveVelocity I (fun τ : ℝ ↦ riemannianExp I M p (τ • u)) t] →
          k ≤ (leviCivitaConnection I M).sectionalCurvature
            (isMetricCompatible_leviCivitaConnection I)
            (riemannianExp I M p (t • u)) w
            (curveVelocity I (fun τ : ℝ ↦ riemannianExp I M p (τ • u)) t))
    {X : TangentSpace I q} (hX : inner ℝ (mgradient I (dist p) q) X = 0) :
    hessian I (dist p) q X X ≤ TauCeti.curvatureCotangent k (dist p q) * ‖X‖ ^ 2 := by
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  set s : ℝ := dist p q
  have hs_pos : 0 < s := dist_pos.mpr hne.symm
  set v : TangentSpace I p := riemannianLog I M p U q
  have hv_mem : v ∈ U := riemannianLog_mem hq
  have hv_norm : ‖v‖ = s := by rw [← hdist v hv_mem, riemannianExp_riemannianLog hq]
  set u : TangentSpace I p := ‖v‖⁻¹ • v
  have hu_norm : ‖u‖ = 1 := by
    dsimp only [u]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v)), hv_norm,
      inv_mul_cancel₀ hs_pos.ne']
  have hsu : s • u = v := by
    dsimp only [u]; rw [← hv_norm, smul_inv_smul₀ (hv_norm.symm ▸ hs_pos.ne')]
  obtain ⟨hhess_eq_idx, hF0_eq, hJ_jacobi_Icc, hJ0, hFs0, hJs⟩ :=
    hessian_dist_eq_geodesicIndexForm_of_isNormalDomain hU hdist hq hne hX
  let γ : ℝ → M := fun t ↦ riemannianExp I M p (t • u)
  have hsub_geo : Icc 0 s ⊆ geodesicInterval I M p u :=
    ordConnected_geodesicInterval.out zero_mem_geodesicInterval
      (mem_geodesicInterval_iff_smul_mem_expDomain.mpr (hsu ▸ hU.subset_expDomain hv_mem))
  have hγ_geo : IsGeodesicCurveOn I γ (Icc 0 s) := by
    dsimp only [γ]; rw [← hF0_eq]; exact hJ_jacobi_Icc.isGeodesicCurveOn
  have hlt_conj : ENNReal.ofReal s < firstConjugateTime I M p u := by
    refine lt_firstConjugateTime_of_le_of_injective_mfderiv hs_pos
      (hsu ▸ hU.subset_expDomain hv_mem) ?_
      (hsu ▸ hU.injective_mfderiv_riemannianExp hv_mem)
    refine le_iInf₂ fun t ⟨ht_pos, hconj⟩ ↦ ENNReal.ofReal_le_ofReal ?_
    by_contra hts
    push Not at hts
    have htu_mem : t • u ∈ U := by
      have htu_eq : t • u = (t / s) • v := by
        dsimp only [u]; rw [hv_norm, smul_smul, div_eq_mul_inv]
      rw [htu_eq]
      exact hU.smul_mem hv_mem (div_nonneg ht_pos.le hs_pos.le) ((div_le_one hs_pos).mpr hts.le)
    have hsub_t : Icc 0 t ⊆ geodesicInterval I M p u :=
      ordConnected_geodesicInterval.out zero_mem_geodesicInterval
        (mem_geodesicInterval_iff_smul_mem_expDomain.mpr (hU.subset_expDomain htu_mem))
    have hγ_t : IsGeodesicCurveOn I γ (Icc 0 t) :=
      hγ_geo.mono (uniqueDiffOn_Icc ht_pos) (Icc_subset_Icc_right hts.le)
    exact (isConjugateOn_iff_not_injective_mfderiv_riemannianExp hγ_t isPreconnected_Icc hsub_t
      (left_mem_Icc.mpr ht_pos.le) (right_mem_Icc.mpr ht_pos.le) ht_pos.ne').mp hconj
      (hU.injective_mfderiv_riemannianExp htu_mem)
  let F0 : ℝ → M := (fun ε t ↦
    riemannianExp I M p ((t / s) • riemannianLog I M p U (maximalGeodesic I M q X ε))) 0
  set J : ∀ t, TangentSpace I (F0 t) := variationField I (fun ε t ↦
    riemannianExp I M p ((t / s) • riemannianLog I M p U (maximalGeodesic I M q X ε)))
  let Jγ : ∀ t, TangentSpace I (γ t) := fun t ↦ tangentSpaceCast I (F0 t) (γ t) (J t)
  have hF0_eq' : F0 = γ := hF0_eq
  have hFs0' : F0 s = q := hFs0
  have hJs' : (hFs0' ▸ J s : TangentSpace I q) = X := hJs
  have hJγ0 : Jγ 0 = 0 := by simp [Jγ, hJ0]
  have hJ_gamma : IsJacobiFieldOn I γ Jγ (Icc 0 s) := by
    have htr : ∀ (γ₁ : ℝ → M), γ₁ = γ →
        ∀ (V₁ : ∀ t, TangentSpace I (γ₁ t)), IsJacobiFieldOn I γ₁ V₁ (Icc 0 s) →
        IsJacobiFieldOn I γ (fun t ↦ tangentSpaceCast I (γ₁ t) (γ t) (V₁ t)) (Icc 0 s) := by
      intro γ₁ hγ₁ V₁ hV₁; subst hγ₁
      exact hV₁.congr fun _ _ ↦ rfl
    exact htr F0 hF0_eq' J hJ_jacobi_Icc
  have hidx_gamma : geodesicIndexForm I γ Jγ Jγ 0 s = hessian I (dist p) q X X := by
    have htr : ∀ (γ₁ : ℝ → M), γ₁ = γ →
        ∀ (V₁ : ∀ t, TangentSpace I (γ₁ t)),
        geodesicIndexForm I γ₁ V₁ V₁ 0 s = hessian I (dist p) q X X →
        geodesicIndexForm I γ (fun t ↦ tangentSpaceCast I (γ₁ t) (γ t) (V₁ t))
          (fun t ↦ tangentSpaceCast I (γ₁ t) (γ t) (V₁ t)) 0 s = hessian I (dist p) q X X := by
      intro γ₁ hγ₁ V₁ hV₁; subst hγ₁; exact hV₁
    exact htr F0 hF0_eq' J hhess_eq_idx.symm
  have hFs_gamma : γ s = q := (congrFun hF0_eq'.symm s).trans hFs0'
  have hJγs_eq : (hFs_gamma ▸ Jγ s : TangentSpace I q) = X := by
    have hcast : ∀ (γ₁ : ℝ → M) (hγ₁ : γ₁ = γ) (h₁ : γ₁ s = q) (h₂ : γ s = q)
        (V₁ : ∀ t, TangentSpace I (γ₁ t)),
        (h₁ ▸ V₁ s : TangentSpace I q) =
          (h₂ ▸ tangentSpaceCast I (γ₁ s) (γ s) (V₁ s) : TangentSpace I q) := by
      intro γ₁ hγ₁ h₁ h₂ V₁; subst hγ₁; rfl
    exact (hcast F0 hF0_eq' hFs0' hFs_gamma J).symm.trans hJs'
  have hJγs_norm : ‖Jγ s‖ = ‖X‖ := by
    rw [← norm_cast_tangent hFs_gamma (Jγ s), hJγs_eq]
  have hJγs_orth : inner ℝ (Jγ s) (curveVelocityWithin I γ (Icc 0 s) s) = 0 := by
    have hvel_s : curveVelocityWithin I γ (Icc 0 s) s = curveVelocity I γ s := by
      have hmd : MDifferentiableAt 𝓘(ℝ, ℝ) I γ s := by
        have hray : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, TangentSpace I p) 1 (fun t : ℝ ↦ t • u) s :=
          (contMDiff_iff_contDiff.mpr (contDiff_id.smul contDiff_const)).contMDiffAt
        exact ((contMDiffAt_riemannianExp (hsu ▸ hU.subset_expDomain hv_mem)).of_le (by simp)
          |>.comp s hray).mdifferentiableAt one_ne_zero
      rw [← curveVelocityWithin_univ]
      exact curveVelocityWithin_subset (subset_univ _)
        (uniqueDiffOn_Icc hs_pos s (right_mem_Icc.mpr hs_pos.le)) hmd.mdifferentiableWithinAt
    have hgrad_s : mgradient I (dist p) (γ s) = curveVelocity I γ s :=
      mgradient_dist_eq_curveVelocity_of_isNormalDomain hU hdist hu_norm hs_pos (hsu.symm ▸ hv_mem)
    rw [hvel_s, ← hgrad_s, real_inner_comm]
    have hcast_in : ∀ (z : M) (hz : z = q) (w : TangentSpace I z),
        inner ℝ (mgradient I (dist p) z) w =
          inner ℝ (mgradient I (dist p) q) (hz ▸ w : TangentSpace I q) := by
      intro z hz w; subst hz; rfl
    rw [hcast_in (γ s) hFs_gamma (Jγ s), hJγs_eq, hX]
  let v₀ : TangentSpace I (γ 0) := (geodesicParallelTransport hγ_geo hs_pos.le).symm (Jγ s)
  let P : ∀ t, TangentSpace I (γ t) := geodesicParallelSection hγ_geo hs_pos.le v₀
  have hPs : P s = Jγ s := by
    dsimp only [P, v₀]
    rw [← geodesicParallelTransport_apply,
      (geodesicParallelTransport hγ_geo hs_pos.le).apply_symm_apply]
  have hP_norm : ∀ t ∈ Icc 0 s, ‖P t‖ = ‖X‖ := fun t ht ↦ by
    rw [norm_geodesicParallelSection hγ_geo hs_pos.le v₀ ht]
    dsimp only [v₀]
    rw [LinearIsometryEquiv.norm_map, hJγs_norm]
  have hP_orth : ∀ t ∈ Icc 0 s,
      inner ℝ (P t) (curveVelocityWithin I γ (Icc 0 s) t) = 0 := fun t ht ↦ by
    rw [inner_geodesicParallelSection_curveVelocityWithin hγ_geo hs_pos.le v₀ ht,
      ← inner_geodesicParallelSection_curveVelocityWithin hγ_geo hs_pos.le v₀
        (right_mem_Icc.mpr hs_pos.le)]
    change inner ℝ (P s) (curveVelocityWithin I γ (Icc 0 s) s) = 0
    rw [hPs, hJγs_orth]
  let g : ℝ → ℝ := TauCeti.radialModelFun k s
  let W : ∀ t, TangentSpace I (γ t) := fun t ↦ g t • P t
  have hs_sin : TauCeti.curvatureSine k s ≠ 0 := (TauCeti.curvatureSine_pos hs_pos hdom).ne'
  have hW_c1 : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 1
      (fun t ↦ TotalSpace.mk' E (γ t) (W t)) (Icc 0 s) :=
    ((TauCeti.contDiff_radialModelFun k s).of_le
      (by norm_num)).contMDiff.contMDiffOn.smul_totalSpace
      ((contMDiffOn_geodesicParallelSection hγ_geo hs_pos.le v₀).of_le (by norm_num))
  have hW0 : W 0 = 0 := by simp [W, g]
  have hWs : W s = Jγ s := by simp [W, g, TauCeti.radialModelFun_right hs_sin, hPs]
  have hidx_le := geodesicIndexForm_jacobi_le hs_pos (hsu ▸ hU.subset_expDomain hv_mem) hlt_conj
    hW_c1 hW0 hJ_gamma hJγ0 hWs.symm
  rw [hidx_gamma] at hidx_le
  rcases eq_or_ne X 0 with rfl | hX0
  · have hW_zero : EqOn W (fun t ↦ (0 : TangentSpace I (γ t))) (uIcc 0 s) := fun t ht ↦ by
      have ht_icc : t ∈ Icc 0 s := uIcc_of_le hs_pos.le ▸ ht
      have hPt0 : P t = 0 := norm_eq_zero.mp (by rw [hP_norm t ht_icc, norm_zero])
      dsimp only [W]
      rw [hPt0, smul_zero]
    have hidx0 : geodesicIndexForm I γ W W 0 s = 0 := by
      rw [geodesicIndexForm_congr hW_zero hW_zero, geodesicIndexForm_zero_left]
    rw [hidx0] at hidx_le
    simpa only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero] using hidx_le
  · set c : ℝ := ‖X‖
    have hc_pos : 0 < c := norm_pos_iff.mpr hX0
    let P₀ : ∀ t, TangentSpace I (γ t) := fun t ↦ c⁻¹ • P t
    have hP₀_c1 : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 1
        (fun t ↦ TotalSpace.mk' E (γ t) (P₀ t)) (Icc 0 s) :=
      contMDiffOn_const.smul_totalSpace
        ((contMDiffOn_geodesicParallelSection hγ_geo hs_pos.le v₀).of_le (by norm_num))
    have hP₀_par : ∀ t ∈ Icc 0 s,
        alongCurveWithin (leviCivitaConnection I M) γ P₀ (Icc 0 s) t = 0 := fun t ht ↦ by
      rw [alongCurveWithin_const_smul,
        alongCurveWithin_geodesicParallelSection hγ_geo hs_pos.le v₀ ht, smul_zero]
    have hP₀_unit : ∀ t ∈ Icc 0 s, ‖P₀ t‖ = 1 := fun t ht ↦ by
      dsimp only [P₀]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc_pos.le), hP_norm t ht,
        inv_mul_cancel₀ hc_pos.ne']
    have hW_eq : W = fun t ↦ (c * g t) • P₀ t := funext fun t ↦ by
      dsimp only [W, P₀]
      rw [smul_smul, mul_comm c (g t), mul_assoc, mul_inv_cancel₀ hc_pos.ne', mul_one]
    have hidx_W := geodesicIndexForm_smul_parallel_eq hs_pos.le hP₀_c1 hP₀_par hP₀_unit
      ((TauCeti.contDiff_radialModelFun k s).differentiable (by simp) |>.const_mul c)
    rw [← hW_eq] at hidx_W
    have hR_bound : ∀ t ∈ Ioo 0 s,
        k ≤ inner ℝ ((leviCivitaConnection I M).curvatureTensor (γ t) (P₀ t)
          (curveVelocityWithin I γ (Icc 0 s) t)
          (curveVelocityWithin I γ (Icc 0 s) t)) (P₀ t) := by
      intro t ht
      have ht_icc : t ∈ Icc 0 s := Ioo_subset_Icc_self ht
      have hvel_eq : curveVelocityWithin I γ (Icc 0 s) t = curveVelocity I γ t :=
        curveVelocityWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)
      have hspeed : ‖curveVelocity I γ t‖ = 1 := by
        have hγ_max : γ = maximalGeodesic I M p u := funext fun τ ↦ riemannianExp_smul p u τ
        rw [hγ_max, ← curveVelocityWithin_of_mem_nhds
          (isOpen_geodesicInterval.mem_nhds (hsub_geo ht_icc)),
          norm_curveVelocityWithin_maximalGeodesic (hsub_geo ht_icc), hu_norm]
      have horth_t : inner ℝ (P₀ t) (curveVelocity I γ t) = 0 := by
        rw [← hvel_eq]; dsimp only [P₀]
        rw [real_inner_smul_left, hP_orth t ht_icc, mul_zero]
      have hdet : (Matrix.gram ℝ ![P₀ t, curveVelocity I γ t]).det = 1 := by
        rw [Matrix.real_det_gram_fin_two, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
          hP₀_unit t ht_icc, hspeed, horth_t]; ring
      have hlin : LinearIndependent ℝ ![P₀ t, curveVelocity I γ t] :=
        Matrix.det_gram_ne_zero_iff_linearIndependent.mp (by rw [hdet]; exact one_ne_zero)
      have hnum := ((leviCivitaConnection I M).forall_le_sectionalCurvature_fixed_iff
        (isMetricCompatible_leviCivitaConnection I) (γ t) (curveVelocity I γ t) k).mp
        (hK t ht) (P₀ t)
      rw [hdet, mul_one, ← hvel_eq] at hnum
      exact hnum
    let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
    have hvel : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 0
        (fun t ↦ TotalSpace.mk' E (γ t) (curveVelocityWithin I γ (Icc 0 s) t)) (Icc 0 s) :=
      (hγ_geo.contMDiffOn.contMDiffOn_curveVelocityLiftWithin (m := 0)
        (by norm_num) (uniqueDiffOn_Icc hs_pos).uniqueMDiffOn).congr
        fun t _ ↦ (curveVelocityLiftWithin_apply γ (Icc 0 s) t).symm
    have hcont_curv : ContinuousOn (fun t ↦ inner ℝ ((leviCivitaConnection I M).curvatureTensor
        (γ t) (P₀ t) (curveVelocityWithin I γ (Icc 0 s) t)
        (curveVelocityWithin I γ (Icc 0 s) t)) (P₀ t)) (Icc 0 s) := by
      have hR := contMDiffOn_curvatureTensor_sectionAlong (leviCivitaConnection I M) (n := 0)
        (hP₀_c1.of_le (by norm_num)) hvel hvel
      exact continuousOn_inner_sectionAlong hR.continuousOn hP₀_c1.continuousOn
    have hcont_lhs : ContinuousOn (fun t ↦
        deriv (fun τ ↦ c * g τ) t ^ 2 -
          (c * g t) ^ 2 * inner ℝ ((leviCivitaConnection I M).curvatureTensor (γ t) (P₀ t)
            (curveVelocityWithin I γ (Icc 0 s) t)
            (curveVelocityWithin I γ (Icc 0 s) t)) (P₀ t)) (Icc 0 s) := by
      have hd_eq : deriv (fun τ ↦ c * g τ) = fun τ ↦ c * (TauCeti.curvatureCosine k τ /
          TauCeti.curvatureSine k s) := funext fun τ ↦
        ((TauCeti.hasDerivAt_radialModelFun k s τ).const_mul c).deriv
      rw [hd_eq]
      have hcos_c : ContinuousOn
          (fun τ ↦ c * (TauCeti.curvatureCosine k τ / TauCeti.curvatureSine k s)) (Icc 0 s) :=
        (continuous_const.mul
          ((TauCeti.contDiff_curvatureCosine k).continuous.div_const _)).continuousOn
      have hsin_c : ContinuousOn (fun τ ↦ c * g τ) (Icc 0 s) :=
        (continuous_const.mul (TauCeti.contDiff_radialModelFun k s).continuous).continuousOn
      exact (hcos_c.pow 2).sub ((hsin_c.pow 2).mul hcont_curv)
    have hcont_rhs : ContinuousOn
        (fun t ↦ c ^ 2 * (deriv g t ^ 2 - k * g t ^ 2)) (Icc 0 s) := by
      have hd_eq : deriv g = fun τ ↦ TauCeti.curvatureCosine k τ / TauCeti.curvatureSine k s :=
        funext fun τ ↦ (TauCeti.hasDerivAt_radialModelFun k s τ).deriv
      rw [hd_eq]
      have hcos_c : ContinuousOn
          (fun τ ↦ TauCeti.curvatureCosine k τ / TauCeti.curvatureSine k s) (Icc 0 s) :=
        ((TauCeti.contDiff_curvatureCosine k).continuous.div_const _).continuousOn
      have hsin_c : ContinuousOn g (Icc 0 s) :=
        (TauCeti.contDiff_radialModelFun k s).continuous.continuousOn
      exact continuousOn_const.mul ((hcos_c.pow 2).sub (continuousOn_const.mul (hsin_c.pow 2)))
    have hint_le : ∫ t in (0 : ℝ)..s,
        (deriv (fun τ ↦ c * g τ) t ^ 2 -
          (c * g t) ^ 2 * inner ℝ ((leviCivitaConnection I M).curvatureTensor (γ t) (P₀ t)
            (curveVelocityWithin I γ (Icc 0 s) t)
            (curveVelocityWithin I γ (Icc 0 s) t)) (P₀ t)) ≤
        ∫ t in (0 : ℝ)..s, c ^ 2 * (deriv g t ^ 2 - k * g t ^ 2) := by
      refine intervalIntegral.integral_mono_on_of_le_Ioo hs_pos.le
        (hcont_lhs.intervalIntegrable_of_Icc hs_pos.le)
        (hcont_rhs.intervalIntegrable_of_Icc hs_pos.le) fun t ht ↦ ?_
      have hd_t : deriv (fun τ ↦ c * g τ) t = c * deriv g t :=
        deriv_const_mul c ((TauCeti.contDiff_radialModelFun k s).differentiable (by simp) t)
      rw [hd_t]
      have hmul := mul_le_mul_of_nonneg_left (hR_bound t ht) (sq_nonneg (c * g t))
      nlinarith
    rw [intervalIntegral.integral_const_mul,
      TauCeti.integral_radialModelFun_eq_curvatureCotangent hs_sin, mul_comm] at hint_le
    exact hidx_le.trans (hidx_W.trans_le hint_le)

/-- **Riemannian Hessian comparison theorem (lower sectional curvature bound, general normal
domain).** Let `U` be a normal domain at `p` on which `dist p (exp_p w) = ‖w‖`, and let
`q ∈ exp_p '' U` with `q ≠ p`. If along the radial geodesic `γ(t) = exp_p(t • u)` (`s = dist p q`)
all radial sectional curvatures are at least `k` and `0 < k → s < π / √k`, then for every
`X : TangentSpace I q`,
`hessian I (dist p) q X X ≤ curvatureCotangent k (dist p q) * (‖X‖ ^ 2 - ⟪∇(dist p)(q), X⟫ ^ 2)`.
No completeness assumption is required. -/
theorem hessian_dist_le_curvatureCotangent_sub_sq_of_isNormalDomain
    {p q : M} {U : Set (TangentSpace I p)} {k : ℝ}
    (hU : IsNormalDomain I M p U)
    (hdist : ∀ w ∈ U, dist p (riemannianExp I M p w) = ‖w‖)
    (hq : q ∈ riemannianExp I M p '' U) (hne : q ≠ p)
    (hdom : 0 < k → dist p q < Real.pi / Real.sqrt k)
    (hK : let v := riemannianLog I M p U q
      let u := ‖v‖⁻¹ • v
      ∀ t ∈ Ioo (0 : ℝ) (dist p q),
        ∀ w : TangentSpace I (riemannianExp I M p (t • u)),
          LinearIndependent ℝ ![w, curveVelocity I (fun τ : ℝ ↦ riemannianExp I M p (τ • u)) t] →
          k ≤ (leviCivitaConnection I M).sectionalCurvature
            (isMetricCompatible_leviCivitaConnection I)
            (riemannianExp I M p (t • u)) w
            (curveVelocity I (fun τ : ℝ ↦ riemannianExp I M p (τ • u)) t))
    (X : TangentSpace I q) :
    hessian I (dist p) q X X ≤
      TauCeti.curvatureCotangent k (dist p q) *
        (‖X‖ ^ 2 - (inner ℝ (mgradient I (dist p) q) X) ^ 2) := by
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  set g : TangentSpace I q := mgradient I (dist p) q
  set c : ℝ := inner ℝ g X
  set X_perp : TangentSpace I q := X - c • g
  have hg1 : ‖g‖ = 1 := norm_mgradient_dist_of_isNormalDomain hU hdist hq hne
  have hg_inner : inner ℝ g g = 1 := by rw [real_inner_self_eq_norm_sq, hg1, one_pow]
  have hX_orth : inner ℝ g X_perp = 0 := by
    dsimp only [X_perp, c]
    rw [inner_sub_right, real_inner_smul_right, hg_inner, mul_one, sub_self]
  have hX_norm_sq : ‖X_perp‖ ^ 2 = ‖X‖ ^ 2 - c ^ 2 := by
    dsimp only [X_perp]
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, hg1, mul_one, sq_abs,
      real_inner_smul_right, real_inner_comm g X]
    change ‖X‖ ^ 2 - 2 * (c * c) + c ^ 2 = ‖X‖ ^ 2 - c ^ 2
    ring
  have hdist_c2 : ContMDiffAt I 𝓘(ℝ) 2 (dist p) q :=
    (contMDiffAt_dist_of_isNormalDomain hU hdist hq hne).of_le (by simp)
  have hX_eq : X = X_perp + c • g := by dsimp only [X_perp]; abel
  have hhess_eq : hessian I (dist p) q X X = hessian I (dist p) q X_perp X_perp := by
    have hgX : hessian I (dist p) q g X_perp = 0 :=
      hessian_dist_mgradient_of_isNormalDomain hU hdist hq hne X_perp
    have hXg : hessian I (dist p) q X_perp g = 0 := (hessian_symm q hdist_c2 X_perp g).trans hgX
    have hgg : hessian I (dist p) q g g = 0 :=
      hessian_dist_mgradient_of_isNormalDomain hU hdist hq hne g
    conv_lhs => rw [hX_eq]
    rw [hessian_add_left, hessian_add_right, hessian_add_right, hessian_smul_left,
      hessian_smul_left, hessian_smul_right, hessian_smul_right, hgX, hXg, hgg]
    ring
  rw [hhess_eq, ← hX_norm_sq]
  exact hessian_dist_le_curvatureCotangent_of_inner_eq_zero hU hdist hq hne hdom hK hX_orth

variable [IsRiemannianManifold I M]

/-- **Riemannian Hessian comparison theorem (normal ball).** Specialization of
`hessian_dist_le_curvatureCotangent_sub_sq_of_isNormalDomain` to a normal ball `Metric.ball p r`.
No completeness assumption is required. -/
theorem hessian_dist_le_curvatureCotangent_sub_sq_of_mem_ball
    {p q : M} {r k : ℝ}
    (hU : IsNormalDomain I M p (Metric.ball 0 r)) (hq : q ∈ Metric.ball p r) (hne : q ≠ p)
    (hdom : 0 < k → dist p q < Real.pi / Real.sqrt k)
    (hK : let v := riemannianLog I M p (Metric.ball 0 r) q
      let u := ‖v‖⁻¹ • v
      ∀ t ∈ Ioo (0 : ℝ) (dist p q),
        ∀ w : TangentSpace I (riemannianExp I M p (t • u)),
          LinearIndependent ℝ ![w, curveVelocity I (fun τ : ℝ ↦ riemannianExp I M p (τ • u)) t] →
          k ≤ (leviCivitaConnection I M).sectionalCurvature
            (isMetricCompatible_leviCivitaConnection I)
            (riemannianExp I M p (t • u)) w
            (curveVelocity I (fun τ : ℝ ↦ riemannianExp I M p (τ • u)) t))
    (X : TangentSpace I q) :
    hessian I (dist p) q X X ≤
      TauCeti.curvatureCotangent k (dist p q) *
        (‖X‖ ^ 2 - (inner ℝ (mgradient I (dist p) q) X) ^ 2) :=
  hessian_dist_le_curvatureCotangent_sub_sq_of_isNormalDomain hU
    (fun _ hw ↦ hU.dist_riemannianExp_eq_of_mem_ball Subset.rfl hw)
    (mem_image_riemannianExp_ball_of_mem_ball hU hq) hne hdom hK X

/-- **Riemannian Hessian comparison theorem (away from the cut locus).** On a complete
boundaryless smooth Riemannian manifold, the lower-curvature Hessian upper bound holds at every
point `q ≠ p` outside `cutLocus I M p`. -/
theorem hessian_dist_le_curvatureCotangent_sub_sq_of_notMem_cutLocus [CompleteSpace M]
    {p q : M} {k : ℝ} (hne : q ≠ p) (hq : q ∉ cutLocus I M p)
    (hdom : 0 < k → dist p q < Real.pi / Real.sqrt k)
    (hK : let v := riemannianLog I M p (cutDomain I M p) q
      let u := ‖v‖⁻¹ • v
      ∀ t ∈ Ioo (0 : ℝ) (dist p q),
        ∀ w : TangentSpace I (riemannianExp I M p (t • u)),
          LinearIndependent ℝ ![w, curveVelocity I (fun τ : ℝ ↦ riemannianExp I M p (τ • u)) t] →
          k ≤ (leviCivitaConnection I M).sectionalCurvature
            (isMetricCompatible_leviCivitaConnection I)
            (riemannianExp I M p (t • u)) w
            (curveVelocity I (fun τ : ℝ ↦ riemannianExp I M p (τ • u)) t))
    (X : TangentSpace I q) :
    hessian I (dist p) q X X ≤
      TauCeti.curvatureCotangent k (dist p q) *
        (‖X‖ ^ 2 - (inner ℝ (mgradient I (dist p) q) X) ^ 2) :=
  hessian_dist_le_curvatureCotangent_sub_sq_of_isNormalDomain (isNormalDomain_cutDomain p)
    (fun _ hw ↦ dist_riemannianExp_eq_norm_of_mem_cutDomain hw) (not_not.mp hq) hne hdom hK X

end LowerCurvatureHessianComparison

/-! ### 2. Calabi cut-locus avoidance and smooth upper-support comparison -/

section CalabiSupport

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]

private theorem continuous_riemannianExp_of_complete (p : M) :
    Continuous (riemannianExp I M p) := by
  rw [← continuousOn_univ, ← expDomain_eq_univ_of_completeSpace (I := I) p]
  exact (contMDiffOn_riemannianExp p).continuousOn

omit [IsRiemannianManifold I M] [CompleteSpace M] in
private theorem riemannianExp_curveVelocity_eq_add_of_isGeodesicCurve {γ : ℝ → M}
    (hγ : IsGeodesicCurve I γ) (t₀ s : ℝ) :
    riemannianExp I M (γ t₀) (s • curveVelocity I γ t₀) = γ (t₀ + s) := by
  let a := min t₀ (t₀ + s) - 1
  let b := max t₀ (t₀ + s) + 1
  have hIoo : IsGeodesicCurveOn I γ (Ioo a b) :=
    (isGeodesicCurveOn_univ.mpr hγ).mono (uniqueDiffOn_Ioo a b) (subset_univ _)
  have ht₀ : t₀ ∈ Ioo a b :=
    ⟨by linarith [min_le_left t₀ (t₀ + s)], by linarith [le_max_left t₀ (t₀ + s)]⟩
  have hts : t₀ + s ∈ Ioo a b :=
    ⟨by linarith [min_le_right t₀ (t₀ + s)], by linarith [le_max_right t₀ (t₀ + s)]⟩
  simpa only [riemannianExp_smul, add_sub_cancel_left] using hIoo.maximalGeodesic_sub_eq ht₀ hts

omit [IsRiemannianManifold I M] [CompleteSpace M] in
private theorem riemannianExp_neg_curveVelocity_eq_sub_of_isGeodesicCurve {γ : ℝ → M}
    (hγ : IsGeodesicCurve I γ) (t₀ s : ℝ) :
    riemannianExp I M (γ t₀) (s • (-curveVelocity I γ t₀)) = γ (t₀ - s) := by
  rw [smul_neg, ← neg_smul, riemannianExp_curveVelocity_eq_add_of_isGeodesicCurve hγ t₀ (-s),
    ← sub_eq_add_neg]

/-- **Calabi cut-locus avoidance along interior points of a minimizing geodesic.** If
`γ : ℝ → M` is a unit-speed geodesic minimizing distance from `p = γ 0` to `q = γ L` on `[0, L]`,
then for every `δ ∈ (0, L)`, the endpoint `q` does not lie in `cutLocus I M (γ δ)`. -/
theorem notMem_cutLocus_along_minimizing {p q : M} {γ : ℝ → M} {L δ : ℝ}
    (hγ : IsGeodesicCurve I γ) (hγ0 : γ 0 = p) (hγL : γ L = q)
    (hsp : ∀ t, ‖curveVelocity I γ t‖ = 1)
    (hmin : ∀ t ∈ Icc 0 L, dist p (γ t) = t)
    (hδ0 : 0 < δ) (hδL : δ < L) :
    q ∉ cutLocus I M (γ δ) := by
  let p' : M := γ δ
  let L' : ℝ := L - δ
  have hL'_pos : 0 < L' := sub_pos.mpr hδL
  let v' : TangentSpace I p' := curveVelocity I γ δ
  have hv'_norm : ‖v'‖ = 1 := hsp δ
  have hexp_p' : ∀ s : ℝ, riemannianExp I M p' (s • v') = γ (δ + s) :=
    riemannianExp_curveVelocity_eq_add_of_isGeodesicCurve hγ δ
  have hexp_L' : riemannianExp I M p' (L' • v') = q := by
    rw [hexp_p']; dsimp [L']; rw [add_sub_cancel, hγL]
  have hp'q_dist : dist p' q = L' := by
    refine le_antisymm ?_ ?_
    · have hle := dist_riemannianExp_le p' (L' • v')
      rwa [hexp_L', norm_smul, Real.norm_of_nonneg hL'_pos.le, hv'_norm, mul_one] at hle
    · have htri := dist_triangle p p' q
      have hpq : dist p q = L := hγL ▸ hmin L ⟨by linarith, le_rfl⟩
      have hpp' : dist p p' = δ := hmin δ ⟨hδ0.le, hδL.le⟩
      dsimp [L']; linarith
  suffices hlt_cut : ENNReal.ofReal L' < cutTime I M p' v' by
    intro hq_mem
    apply hq_mem
    refine ⟨L' • v', Or.inr ?_, hexp_L'⟩
    have hnorm : ‖L' • v'‖ = L' := by
      rw [norm_smul, Real.norm_of_nonneg hL'_pos.le, hv'_norm, mul_one]
    have hdir : ‖L' • v'‖⁻¹ • (L' • v') = v' := by
      rw [hnorm, smul_smul, inv_mul_cancel₀ hL'_pos.ne', one_smul]
    change ENNReal.ofReal ‖L' • v'‖ < cutTime I M p' (‖L' • v'‖⁻¹ • (L' • v'))
    rwa [hdir, hnorm]
  by_contra hnot_cut
  push Not at hnot_cut
  let s : ℕ → ℝ := fun k ↦ L' + 1 / ((k : ℝ) + 1)
  have hs_gt : ∀ k : ℕ, L' < s k := fun k ↦ lt_add_of_pos_right L' (by positivity)
  have hs_le : ∀ k : ℕ, s k ≤ L' + 1 := fun k ↦ by
    dsimp only [s]
    have hk : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    linarith [div_le_one_of_le₀ hk (by positivity)]
  have hs_tend : Tendsto s atTop (𝓝 L') := by
    simpa only [add_zero] using
      (tendsto_const_nhds (x := L')).add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hdist_lt : ∀ k : ℕ, dist p' (riemannianExp I M p' (s k • v')) < s k := fun k ↦ by
    have hle : dist p' (riemannianExp I M p' (s k • v')) ≤ s k := by
      simpa [norm_smul, Real.norm_of_nonneg (hL'_pos.trans (hs_gt k)).le, hv'_norm] using
        dist_riemannianExp_le p' (s k • v')
    refine hle.lt_of_ne fun heq ↦ ?_
    have hle_cut := (le_cutTime_of_dist_eq (hL'_pos.trans (hs_gt k)).le heq).trans hnot_cut
    exact (ENNReal.ofReal_lt_ofReal_iff (hL'_pos.trans (hs_gt k))).mpr (hs_gt k) |>.not_ge hle_cut
  have hw_ex : ∀ k : ℕ, ∃ w : TangentSpace I p',
      riemannianExp I M p' w = riemannianExp I M p' (s k • v') ∧ ‖w‖ < s k := fun k ↦ by
    obtain ⟨w, hw_eq, hw_norm⟩ := exists_riemannianExp_eq_and_norm_eq_dist
      (expDomain_eq_univ_of_completeSpace (I := I) p') (riemannianExp I M p' (s k • v'))
    exact ⟨w, hw_eq, hw_norm ▸ hdist_lt k⟩
  choose w hw_eq hw_lt using hw_ex
  obtain ⟨w_inf, hw_inf_mem, φ, hφ_mono, hw_sub⟩ :=
    (isCompact_closedBall (0 : TangentSpace I p') (L' + 1)).isSeqCompact
      (fun k ↦ mem_closedBall_zero_iff.mpr ((hw_lt k).le.trans (hs_le k)))
  have hexp_inf : riemannianExp I M p' w_inf = q := by
    rw [← hexp_L']
    have h1 : Tendsto (fun j ↦ riemannianExp I M p' (w (φ j))) atTop
        (𝓝 (riemannianExp I M p' w_inf)) :=
      ((continuous_riemannianExp_of_complete p').tendsto w_inf).comp hw_sub
    have h2 : Tendsto (fun j ↦ riemannianExp I M p' (w (φ j))) atTop
        (𝓝 (riemannianExp I M p' (L' • v'))) :=
      (((continuous_riemannianExp_of_complete p').tendsto (L' • v')).comp
        ((hs_tend.comp hφ_mono.tendsto_atTop).smul_const v')).congr fun j ↦ (hw_eq (φ j)).symm
    exact tendsto_nhds_unique h1 h2
  have hw_inf_norm : ‖w_inf‖ = L' := by
    refine le_antisymm ?_ ?_
    · exact le_of_tendsto_of_tendsto hw_sub.norm (hs_tend.comp hφ_mono.tendsto_atTop)
        (Eventually.of_forall fun j ↦ (hw_lt (φ j)).le)
    · have hle := dist_riemannianExp_le p' w_inf
      rwa [hexp_inf, hp'q_dist] at hle
  by_cases hcase : w_inf = L' • v'
  · have hnot_loc : ¬ IsLocalDiffeomorphAt 𝓘(ℝ, TangentSpace I p') I ∞
        (riemannianExp I M p') (L' • v') := by
      intro hloc
      obtain ⟨V, hV_nhds, hV_inj⟩ := hloc.exists_mem_nhds_injOn
      have hs_su_tend : Tendsto (fun j ↦ s (φ j) • v') atTop (𝓝 (L' • v')) :=
        (hs_tend.comp hφ_mono.tendsto_atTop).smul_const v'
      rw [hcase] at hw_sub
      obtain ⟨j, hj1, hj2⟩ :=
        ((hw_sub.eventually hV_nhds).and (hs_su_tend.eventually hV_nhds)).exists
      have hzeq := hV_inj hj1 hj2 (hw_eq (φ j))
      have hnorm_eq := congrArg norm hzeq
      have hpos_j : 0 ≤ s (φ j) := (hL'_pos.trans (hs_gt (φ j))).le
      rw [norm_smul, Real.norm_of_nonneg hpos_j, hv'_norm, mul_one] at hnorm_eq
      exact (hw_lt (φ j)).ne hnorm_eq
    have hnot_inj : ¬ Function.Injective
        (mfderiv 𝓘(ℝ, TangentSpace I p') I (riemannianExp I M p') (L' • v')) := fun hinj ↦
      hnot_loc (isLocalDiffeomorphAt_riemannianExp_of_injective_mfderiv
        (expDomain_eq_univ_of_completeSpace (I := I) p' ▸ mem_univ _) hinj)
    have hsub_p' : Icc 0 L' ⊆ geodesicInterval I M p' v' := by
      rw [geodesicInterval_eq_preimage_expDomain, expDomain_eq_univ_of_completeSpace,
        preimage_univ]
      exact subset_univ _
    have hγ_p' : IsGeodesicCurveOn I (fun r ↦ riemannianExp I M p' (r • v')) (Icc 0 L') :=
      ((isGeodesicCurveOnFrom_maximalGeodesic p' v').isGeodesicCurveOn.congr
        (fun r _ ↦ riemannianExp_smul p' v' r)).mono (uniqueDiffOn_Icc hL'_pos) hsub_p'
    have hconj_fwd : IsConjugateOn I (fun r ↦ riemannianExp I M p' (r • v')) (Icc 0 L') 0 L' :=
      (isConjugateOn_iff_not_injective_mfderiv_riemannianExp hγ_p' isPreconnected_Icc hsub_p'
        (left_mem_Icc.mpr hL'_pos.le) (right_mem_Icc.mpr hL'_pos.le) hL'_pos.ne').mpr hnot_inj
    let u_q : TangentSpace I q := hγL ▸ (-curveVelocity I γ L)
    have hu_q_norm : ‖u_q‖ = 1 :=
      (norm_cast_tangent hγL (-curveVelocity I γ L)).trans (by rw [norm_neg, hsp L])
    have hexp_q : ∀ r : ℝ, riemannianExp I M q (r • u_q) = γ (L - r) := by
      have htr : ∀ (q₁ : M) (hq₁ : γ L = q₁) (r : ℝ),
          riemannianExp I M q₁ (r • (hq₁ ▸ (-curveVelocity I γ L))) = γ (L - r) := by
        intro q₁ hq₁ r; subst hq₁
        exact riemannianExp_neg_curveVelocity_eq_sub_of_isGeodesicCurve hγ L r
      exact htr q hγL
    have hconj_rev : IsConjugateOn I (fun r ↦ riemannianExp I M q (r • u_q)) (Icc 0 L') 0 L' := by
      rcases isConjugateOn_iff.mp hconj_fwd with ⟨_, _, _, J, hJ, hJ0, hJL', t₀, ht₀, hJt₀⟩
      have hmaps : MapsTo (fun r : ℝ ↦ -1 * r + L') (Icc 0 L') (Icc 0 L') := fun r hr ↦
        ⟨by linarith [hr.2], by linarith [hr.1]⟩
      have hJ_aff := hJ.comp_affine (-1) L' (uniqueDiffOn_Icc hL'_pos) hmaps
      have hcurve_eq : ((fun r ↦ riemannianExp I M p' (r • v')) ∘ fun r : ℝ ↦ -1 * r + L') =
          fun r ↦ riemannianExp I M q (r • u_q) := funext fun r ↦ by
        dsimp only [Function.comp_apply]
        rw [hexp_p', hexp_q]; congr 1; dsimp [L']; ring
      have htr : ∀ (γ₁ γ₂ : ℝ → M) (hγ_eq : γ₁ = γ₂) (V₁ : ∀ r, TangentSpace I (γ₁ r)),
          IsJacobiFieldOn I γ₁ V₁ (Icc 0 L') → V₁ 0 = 0 → V₁ L' = 0 →
          (∃ r₀ ∈ Icc 0 L', V₁ r₀ ≠ 0) → IsConjugateOn I γ₂ (Icc 0 L') 0 L' := by
        intro γ₁ γ₂ hγ_eq V₁ hV₁ hV₁0 hV₁L' ⟨r₀, hr₀, hV₁r₀⟩; subst hγ_eq
        exact isConjugateOn_iff.mpr ⟨left_mem_Icc.mpr hL'_pos.le, right_mem_Icc.mpr hL'_pos.le,
          hL'_pos.ne, V₁, hV₁, hV₁0, hV₁L', r₀, hr₀, hV₁r₀⟩
      have hJ_at : ∀ (r₁ r₂ : ℝ), r₁ = r₂ → (J r₂ = 0 ↔ J r₁ = 0) := by
        intro r₁ r₂ hr; subst hr; rfl
      refine htr _ _ hcurve_eq (fun r ↦ J (-1 * r + L')) hJ_aff
        ((hJ_at (-1 * 0 + L') L' (by ring)).mp hJL')
        ((hJ_at (-1 * L' + L') 0 (by ring)).mp hJ0)
        ⟨L' - t₀, ⟨by linarith [ht₀.2], by linarith [ht₀.1]⟩,
          mt (hJ_at (-1 * (L' - t₀) + L') t₀ (by ring)).mpr hJt₀⟩
    have hconj_le : firstConjugateTime I M q u_q ≤ ENNReal.ofReal L' :=
      iInf₂_le L' ⟨hL'_pos, hconj_rev⟩
    have hmin_qp : dist q (riemannianExp I M q (L • u_q)) = L := by
      rw [hexp_q L, sub_self, hγ0, dist_comm, ← hγL]
      exact hmin L ⟨by linarith, le_rfl⟩
    have hcut_ge : ENNReal.ofReal L ≤ cutTime I M q u_q :=
      le_cutTime_of_dist_eq (by linarith) hmin_qp
    have hL_le_L' : ENNReal.ofReal L ≤ ENNReal.ofReal L' :=
      hcut_ge.trans ((cutTime_le_firstConjugateTime q hu_q_norm).trans hconj_le)
    have hL_le : L ≤ L' := (ENNReal.ofReal_le_ofReal_iff hL'_pos.le).mp hL_le_L'
    dsimp [L'] at hL_le
    linarith
  · have hnot_ray : ¬ SameRay ℝ ((-δ) • v') (-w_inf) := by
      intro hsame
      rw [show (-δ) • v' = δ • (-v') by rw [smul_neg, neg_smul]] at hsame
      rcases hsame with h0 | h0 | ⟨c₁, c₂, hc₁, hc₂, hce⟩
      · have hv0 : v' = 0 := neg_eq_zero.mp ((smul_eq_zero_iff_right hδ0.ne').mp h0)
        rw [hv0, norm_zero] at hv'_norm; exact absurd hv'_norm zero_ne_one
      · have hw0 : w_inf = 0 := neg_eq_zero.mp h0
        rw [hw0, norm_zero] at hw_inf_norm; exact absurd hw_inf_norm hL'_pos.ne
      · rw [smul_smul] at hce
        have hnorm_ce := congrArg norm hce
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (mul_pos hc₁ hδ0).le,
          Real.norm_of_nonneg hc₂.le, norm_neg, norm_neg, hv'_norm, hw_inf_norm,
          mul_one] at hnorm_ce
        rw [hnorm_ce, ← smul_smul, smul_neg, smul_neg, smul_neg, neg_inj] at hce
        have hce' := congrArg (c₂⁻¹ • ·) hce
        rw [inv_smul_smul₀ hc₂.ne', inv_smul_smul₀ hc₂.ne'] at hce'
        exact hcase hce'.symm
    have hlt_tri := dist_riemannianExp_lt_norm_add_norm
      (expDomain_eq_univ_of_completeSpace (I := I) p' ▸ mem_univ ((-δ) • v'))
      (expDomain_eq_univ_of_completeSpace (I := I) p' ▸ mem_univ w_inf) hnot_ray
    have hexp_back : riemannianExp I M p' ((-δ) • v') = p := by
      rw [hexp_p', add_neg_cancel, hγ0]
    rw [hexp_back, hexp_inf, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hδ0, hv'_norm,
      mul_one, hw_inf_norm] at hlt_tri
    have hmin_L := hmin L ⟨by linarith, le_rfl⟩
    rw [hγL] at hmin_L
    dsimp [L'] at hlt_tri
    linarith

/-- **Ball-localized Calabi smooth upper-support distance function (Petersen Lemma 7.1.9 /
Calabi 1958).** On a complete boundaryless smooth Riemannian manifold with sectional curvature
bounded below by `k : ℝ` on `Metric.ball p R`, for every `q ∈ Metric.ball p R` with `q ≠ p`
(in particular at any cut point) satisfying `0 < k → dist p q < π / √k`, and every `ε > 0`,
there exist an open neighborhood `U ⊆ Metric.ball p R` of `q` and a function `r_supp : M → ℝ`
smooth (`C^∞`) on `U` such that `dist p x ≤ r_supp x` on `U`, `r_supp q = dist p q`,
`‖mgradient I r_supp q‖ = 1`, and `hessian I r_supp q X X` satisfies both the tangential-projection
and `max{ct_k(dist p q), 0}` upper bounds with tolerance `ε`. -/
theorem exists_calabi_upperSupport_of_sectionalCurvature_ge_mem_ball
    {p q : M} {R k ε : ℝ}
    (hK : ∀ x ∈ Metric.ball p R, ∀ u v : TangentSpace I x, LinearIndependent ℝ ![u, v] →
      k ≤ (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u v)
    (hq_ball : q ∈ Metric.ball p R) (hne : q ≠ p)
    (hdom : 0 < k → dist p q < Real.pi / Real.sqrt k) (hε : 0 < ε) :
    ∃ (U : Set M) (r_supp : M → ℝ),
      IsOpen U ∧ q ∈ U ∧ U ⊆ Metric.ball p R ∧
      ContMDiffOn I 𝓘(ℝ) ∞ r_supp U ∧
      (∀ x ∈ U, dist p x ≤ r_supp x) ∧
      r_supp q = dist p q ∧
      ‖mgradient I r_supp q‖ = 1 ∧
      ∀ X : TangentSpace I q,
        hessian I r_supp q X X ≤
          (TauCeti.curvatureCotangent k (dist p q) + ε) *
            (‖X‖ ^ 2 - (inner ℝ (mgradient I r_supp q) X) ^ 2) ∧
        hessian I r_supp q X X ≤
          (max (TauCeti.curvatureCotangent k (dist p q)) 0 + ε) * ‖X‖ ^ 2 := by
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  set L : ℝ := dist p q
  have hL_pos : 0 < L := dist_pos.mpr hne.symm
  have hL_lt_R : L < R := by simpa only [L, dist_comm] using Metric.mem_ball.mp hq_ball
  obtain ⟨v₀, hv₀_exp, hv₀_norm⟩ := exists_riemannianExp_eq_and_norm_eq_dist
    (expDomain_eq_univ_of_completeSpace (I := I) p) q
  have hv₀_ne : v₀ ≠ 0 := norm_ne_zero_iff.mp (hv₀_norm.symm ▸ hL_pos.ne')
  set u₀ : TangentSpace I p := ‖v₀‖⁻¹ • v₀
  have hu₀ : ‖u₀‖ = 1 := norm_smul_inv_norm_eq_one hv₀_ne
  have hLu₀ : L • u₀ = v₀ := by
    dsimp only [L, u₀]; rw [← hv₀_norm, smul_inv_smul₀ (hv₀_norm.symm ▸ hL_pos.ne')]
  let γ : ℝ → M := maximalGeodesic I M p u₀
  have hgeod_univ : geodesicInterval I M p u₀ = univ := by
    rw [geodesicInterval_eq_preimage_expDomain, expDomain_eq_univ_of_completeSpace, preimage_univ]
  have hγ : IsGeodesicCurve I γ :=
    isGeodesicCurveOn_univ.mp
      (hgeod_univ ▸ (isGeodesicCurveOnFrom_maximalGeodesic p u₀).isGeodesicCurveOn)
  have hγ0 : γ 0 = p := maximalGeodesic_zero p u₀
  have hγL : γ L = q := by
    dsimp [γ]; rw [← riemannianExp_smul, hLu₀, hv₀_exp]
  have hsp : ∀ t, ‖curveVelocity I γ t‖ = 1 := fun t ↦ by
    have hgeod : t ∈ geodesicInterval I M p u₀ := hgeod_univ.symm ▸ mem_univ t
    dsimp [γ]
    rw [← curveVelocityWithin_of_mem_nhds (isOpen_geodesicInterval.mem_nhds hgeod),
      norm_curveVelocityWithin_maximalGeodesic hgeod, hu₀]
  have hmin : ∀ t ∈ Icc 0 L, dist p (γ t) = t := fun t ht ↦ by
    dsimp [γ]; rw [← riemannianExp_smul]
    have hmin_L : dist p (riemannianExp I M p (L • u₀)) = ‖L • u₀‖ := by
      rw [hLu₀, hv₀_exp, hv₀_norm]
    simpa [norm_smul, Real.norm_of_nonneg ht.1, hu₀] using
      dist_riemannianExp_smul_eq_norm_of_le (I := I) (p := p) (v := u₀) hmin_L ht.1 ht.2
  have hcont_cot : ContinuousAt (TauCeti.curvatureCotangent k) L :=
    (TauCeti.hasDerivAt_curvatureCotangent_of_pos hL_pos hdom).continuousAt
  obtain ⟨δ₁, hδ₁_pos, hδ₁_lt⟩ := Metric.continuousAt_iff.mp hcont_cot ε hε
  set δ : ℝ := min (L / 2) (δ₁ / 2)
  have hδ0 : 0 < δ := lt_min (half_pos hL_pos) (half_pos hδ₁_pos)
  have hδL : δ < L := (min_le_left _ _).trans_lt (half_lt_self hL_pos)
  have hcot_le : TauCeti.curvatureCotangent k (L - δ) ≤
      TauCeti.curvatureCotangent k L + ε := by
    have hdist_L : dist (L - δ) L < δ₁ := by
      rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hδ0]
      exact (min_le_right _ _).trans_lt (half_lt_self hδ₁_pos)
    have hlt := Real.dist_eq _ _ ▸ hδ₁_lt hdist_L
    linarith [(abs_lt.mp hlt).2]
  let p' : M := γ δ
  have hq_not_cut : q ∉ cutLocus I M p' :=
    notMem_cutLocus_along_minimizing hγ hγ0 hγL hsp hmin hδ0 hδL
  have hp'q_dist : dist p' q = L - δ := by
    refine le_antisymm ?_ ?_
    · have hexp := riemannianExp_curveVelocity_eq_add_of_isGeodesicCurve hγ δ (L - δ)
      rw [add_sub_cancel, hγL] at hexp
      have hle := dist_riemannianExp_le p' ((L - δ) • curveVelocity I γ δ)
      rwa [hexp, norm_smul, Real.norm_of_nonneg (sub_pos.mpr hδL).le, hsp δ, mul_one] at hle
    · have htri := dist_triangle p p' q
      have hpq : dist p q = L := rfl
      have hpp' : dist p p' = δ := hmin δ ⟨hδ0.le, hδL.le⟩
      linarith
  have hq_ne_p' : q ≠ p' := fun h ↦ by
    rw [h, dist_self] at hp'q_dist; linarith [sub_pos.mpr hδL]
  let U : Set M := Metric.ball p R ∩ (riemannianExp I M p' '' cutDomain I M p') ∩ {x | x ≠ p'}
  let φ : ℝ → ℝ := fun t ↦ δ + t
  have hφ : ContDiff ℝ ∞ φ := contDiff_const.add contDiff_id
  let r_supp : M → ℝ := φ ∘ dist p'
  have hgrad_eq : mgradient I r_supp q = mgradient I (dist p') q := by
    have hdist_c1 : MDifferentiableAt I 𝓘(ℝ) (dist p') q :=
      (contMDiffAt_dist_of_notMem_cutLocus hq_ne_p' hq_not_cut).mdifferentiableAt (by simp)
    rw [mgradient_comp_deriv (hφ.contDiffAt.differentiableAt (by simp)) hdist_c1]
    simp [φ]
  refine ⟨U, r_supp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (Metric.isOpen_ball.inter (isNormalDomain_cutDomain p').isOpen_image).inter isOpen_ne
  · exact ⟨⟨hq_ball, not_not.mp hq_not_cut⟩, hq_ne_p'⟩
  · exact fun _ hx ↦ hx.1.1
  · intro x hx
    have hx_dist : ContMDiffAt I 𝓘(ℝ) ∞ (dist p') x :=
      contMDiffAt_dist_of_notMem_cutLocus hx.2 (not_not_intro hx.1.2)
    exact ((contMDiffAt_const (c := δ)).add hx_dist).contMDiffWithinAt
  · intro x _
    calc dist p x ≤ dist p p' + dist p' x := dist_triangle p p' x
      _ = r_supp x := by dsimp [r_supp, φ, p']; rw [hmin δ ⟨hδ0.le, hδL.le⟩]
  · dsimp [r_supp, φ]; rw [hp'q_dist]; ring
  · rw [hgrad_eq]
    exact norm_mgradient_dist_of_notMem_cutLocus hq_ne_p' hq_not_cut
  · intro X
    have hdist_c2 : ContMDiffAt I 𝓘(ℝ) 2 (dist p') q :=
      (contMDiffAt_dist_of_notMem_cutLocus hq_ne_p' hq_not_cut).of_le (by simp)
    have hhess_eq : hessian I r_supp q X X = hessian I (dist p') q X X := by
      have hd1 : deriv φ (dist p' q) = 1 := by simp [φ]
      have hd2 : deriv (deriv φ) (dist p' q) = 0 := by
        rw [show deriv φ = fun _ ↦ (1 : ℝ) from funext fun _ ↦ by simp [φ], deriv_const]
      rw [hessian_comp (I := I) (h := φ) (f := dist p')
        (hφ.contDiffAt.of_le (by simp)) hdist_c2 X X, hd1, hd2]
      ring
    have hdom_sub : 0 < k → dist p' q < Real.pi / Real.sqrt k := fun hk ↦ by
      rw [hp'q_dist]; linarith [hdom hk]
    rw [hgrad_eq, hhess_eq]
    have hcomp := hessian_dist_le_curvatureCotangent_sub_sq_of_notMem_cutLocus (k := k)
      hq_ne_p' hq_not_cut hdom_sub ?_ X
    · rw [hp'q_dist] at hcomp
      have hS_nonneg : 0 ≤ ‖X‖ ^ 2 - (inner ℝ (mgradient I (dist p') q) X) ^ 2 := by
        have hcs := abs_real_inner_le_norm (mgradient I (dist p') q) X
        rw [norm_mgradient_dist_of_notMem_cutLocus hq_ne_p' hq_not_cut, one_mul] at hcs
        have hsq_le : (inner ℝ (mgradient I (dist p') q) X) ^ 2 ≤ ‖X‖ ^ 2 := by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) hcs 2
        linarith
      have hbd1 : hessian I (dist p') q X X ≤
          (TauCeti.curvatureCotangent k L + ε) *
            (‖X‖ ^ 2 - (inner ℝ (mgradient I (dist p') q) X) ^ 2) :=
        hcomp.trans (mul_le_mul_of_nonneg_right hcot_le hS_nonneg)
      have hS_le : ‖X‖ ^ 2 - (inner ℝ (mgradient I (dist p') q) X) ^ 2 ≤ ‖X‖ ^ 2 := by
        linarith [sq_nonneg (inner ℝ (mgradient I (dist p') q) X)]
      have hmax_pos : 0 ≤ max (TauCeti.curvatureCotangent k L) 0 + ε := by
        linarith [le_max_right (TauCeti.curvatureCotangent k L) 0]
      have hbd2 : hessian I (dist p') q X X ≤
          (max (TauCeti.curvatureCotangent k L) 0 + ε) * ‖X‖ ^ 2 :=
        calc hessian I (dist p') q X X
            ≤ (TauCeti.curvatureCotangent k L + ε) *
                (‖X‖ ^ 2 - (inner ℝ (mgradient I (dist p') q) X) ^ 2) := hbd1
          _ ≤ (max (TauCeti.curvatureCotangent k L) 0 + ε) *
                (‖X‖ ^ 2 - (inner ℝ (mgradient I (dist p') q) X) ^ 2) :=
              mul_le_mul_of_nonneg_right
                (by linarith [le_max_left (TauCeti.curvatureCotangent k L) 0]) hS_nonneg
          _ ≤ (max (TauCeti.curvatureCotangent k L) 0 + ε) * ‖X‖ ^ 2 :=
              mul_le_mul_of_nonneg_left hS_le hmax_pos
      exact ⟨hbd1, hbd2⟩
    · intro v u t ht w hlin
      have hq_img : q ∈ riemannianExp I M p' '' cutDomain I M p' := not_not.mp hq_not_cut
      have hv_norm : ‖v‖ = dist p' q := by
        rw [← dist_riemannianExp_eq_norm_of_mem_cutDomain (riemannianLog_mem hq_img),
          riemannianExp_riemannianLog hq_img]
      have hv_ne : v ≠ 0 := norm_ne_zero_iff.mp (hv_norm.symm ▸ (dist_pos.mpr hq_ne_p'.symm).ne')
      have hu_norm : ‖u‖ = 1 := norm_smul_inv_norm_eq_one hv_ne
      have hy_ball : riemannianExp I M p' (t • u) ∈ Metric.ball p R := by
        rw [Metric.mem_ball, dist_comm]
        have hpp' : dist p p' = δ := hmin δ ⟨hδ0.le, hδL.le⟩
        calc dist p (riemannianExp I M p' (t • u))
            ≤ dist p p' + dist p' (riemannianExp I M p' (t • u)) := dist_triangle _ _ _
          _ ≤ δ + ‖t • u‖ := by linarith [dist_riemannianExp_le p' (t • u)]
          _ < R := by
              rw [norm_smul, Real.norm_of_nonneg ht.1.le, hu_norm, mul_one]
              linarith [ht.2, hp'q_dist, hL_lt_R]
      exact hK _ hy_ball w _ hlin

/-- **Calabi smooth upper-support distance function (Petersen Lemma 7.1.9 / Calabi 1958).**
On a complete boundaryless smooth Riemannian manifold with global sectional curvature bounded
below by `k : ℝ`, for every `q ≠ p` satisfying `0 < k → dist p q < π / √k`, and every `ε > 0`,
there exist an open neighborhood `U` of `q` and a function `r_supp : M → ℝ` smooth (`C^∞`) on `U`
such that `dist p x ≤ r_supp x` on `U`, `r_supp q = dist p q`, `‖mgradient I r_supp q‖ = 1`, and
`hessian I r_supp q X X` satisfies both the tangential-projection and `max{ct_k(dist p q), 0}`
upper bounds with tolerance `ε`. -/
theorem exists_calabi_upperSupport_of_sectionalCurvature_ge
    {p q : M} {k ε : ℝ}
    (hK : ∀ x : M, ∀ u v : TangentSpace I x, LinearIndependent ℝ ![u, v] →
      k ≤ (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u v)
    (hne : q ≠ p) (hdom : 0 < k → dist p q < Real.pi / Real.sqrt k) (hε : 0 < ε) :
    ∃ (U : Set M) (r_supp : M → ℝ),
      IsOpen U ∧ q ∈ U ∧ ContMDiffOn I 𝓘(ℝ) ∞ r_supp U ∧
      (∀ x ∈ U, dist p x ≤ r_supp x) ∧ r_supp q = dist p q ∧ ‖mgradient I r_supp q‖ = 1 ∧
      ∀ X : TangentSpace I q,
        hessian I r_supp q X X ≤
          (TauCeti.curvatureCotangent k (dist p q) + ε) *
            (‖X‖ ^ 2 - (inner ℝ (mgradient I r_supp q) X) ^ 2) ∧
        hessian I r_supp q X X ≤
          (max (TauCeti.curvatureCotangent k (dist p q)) 0 + ε) * ‖X‖ ^ 2 := by
  obtain ⟨U, r_supp, hU_open, hqU, -, hr_smooth, hr_ge, hr_eq, hgrad, hhess⟩ :=
    exists_calabi_upperSupport_of_sectionalCurvature_ge_mem_ball (R := dist p q + 1)
      (fun x _ ↦ hK x) (by rw [Metric.mem_ball, dist_comm]; linarith) hne hdom hε
  exact ⟨U, r_supp, hU_open, hqU, hr_smooth, hr_ge, hr_eq, hgrad, hhess⟩

end CalabiSupport

/-! ### 3. Sectional-to-Ricci lower bound and concrete Euclidean witnesses -/

section RicciBound

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- **Pointwise sectional-to-Ricci curvature lower bound.** On a smooth finite-dimensional
Riemannian manifold of dimension `n = Module.finrank ℝ E`, if every tangent two-plane at `x` has
sectional curvature at least `k`, then
`((n : ℝ) - 1) * k * ‖X‖ ^ 2 ≤ (leviCivitaConnection I M).ricciTensor x X X` for every
`X : TangentSpace I x`. -/
theorem ricciTensor_ge_of_sectionalCurvature_ge
    {x : M} {k : ℝ}
    (hK : ∀ u v : TangentSpace I x, LinearIndependent ℝ ![u, v] →
      k ≤ (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u v)
    (X : TangentSpace I x) :
    ((Module.finrank ℝ E : ℝ) - 1) * k * ‖X‖ ^ 2 ≤
      (leviCivitaConnection I M).ricciTensor x X X :=
  (leviCivitaConnection I M).le_ricciTensor_of_le_sectionalCurvature
    (isMetricCompatible_leviCivitaConnection I) hK X

end RicciBound

section EuclideanWitnesses

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Empty cut locus of flat Euclidean space.** In any finite-dimensional real inner product
space `E`, the cut locus of every point `p : E` is empty. -/
theorem cutLocus_euclideanSpace_eq_empty (p : E) :
    cutLocus 𝓘(ℝ, E) E p = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro q hq; apply hq
  let w : TangentSpace 𝓘(ℝ, E) p := (NormedSpace.fromTangentSpace p).symm (q - p)
  refine ⟨w, ?_, ?_⟩
  · rcases eq_or_ne w 0 with hw0 | hw0
    · rw [hw0]; exact zero_mem_cutDomain p
    · right; set u := ‖w‖⁻¹ • w; have hu : ‖u‖ = 1 := norm_smul_inv_norm_eq_one hw0
      have hmin : dist p (riemannianExp 𝓘(ℝ, E) E p ((‖w‖ + 1) • u)) = ‖w‖ + 1 := by
        rw [riemannianExp_model_space, dist_self_add_right, ← norm_tangentSpace_vectorSpace,
          norm_smul, Real.norm_of_nonneg (by positivity), hu, mul_one]
      exact ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (lt_add_one ‖w‖)).trans_le
        (le_cutTime_of_dist_eq (by positivity) hmin)
  · simp [w, riemannianExp_model_space]

private lemma mgradient_dist_euclideanSpace (p : E) {q : E} (hne : q ≠ p) :
    mgradient 𝓘(ℝ, E) (dist p) q =
      (NormedSpace.fromTangentSpace q).symm ((dist p q)⁻¹ • (q - p)) := by
  have hr_pos : 0 < dist p q := dist_pos.mpr hne.symm
  have hsq : HasFDerivAt (fun x : E ↦ ‖x - p‖ ^ 2) ((2 : ℝ) • innerSL ℝ (q - p)) q := by
    have hs := (hasStrictFDerivAt_norm_sq (q - p)).hasFDerivAt.comp q
      ((hasFDerivAt_id q).sub (hasFDerivAt_const p q))
    refine hs.congr_fderiv (ContinuousLinearMap.ext fun u ↦ ?_)
    simp [two_smul]
  have hsqrt := (Real.hasDerivAt_sqrt
    (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))).ne').comp_hasFDerivAt q hsq
  have hdist_eq : (Real.sqrt ∘ fun x : E ↦ ‖x - p‖ ^ 2) = dist p := funext fun x ↦ by
    simp only [Function.comp_apply, Real.sqrt_sq (norm_nonneg _), dist_eq_norm, norm_sub_rev]
  rw [hdist_eq] at hsqrt
  have hfd : HasFDerivAt (dist p) ((dist p q)⁻¹ • innerSL ℝ (q - p)) q := by
    refine hsqrt.congr_fderiv (ContinuousLinearMap.ext fun u ↦ ?_)
    have hsq_eq : Real.sqrt (‖q - p‖ ^ 2) = dist p q := by
      rw [Real.sqrt_sq (norm_nonneg _), dist_comm, dist_eq_norm]
    simp only [hsq_eq, smul_apply, innerSL_apply_apply, smul_eq_mul]
    field_simp [hr_pos.ne']
  symm; rw [eq_mgradient_iff]; intro X
  rw [mvfderiv_eq_fderiv, ContinuousLinearMap.comp_apply, hfd.fderiv]
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
  rw [inner_tangentSpace_vectorSpace, ContinuousLinearEquiv.apply_symm_apply, real_inner_smul_left]
  rfl

private lemma hessian_dist_sq_euclideanSpace (p q : E) (X : TangentSpace 𝓘(ℝ, E) q) :
    hessian 𝓘(ℝ, E) (fun x : E ↦ dist p x ^ 2) q X X = 2 * ‖X‖ ^ 2 := by
  let _ : IsManifold 𝓘(ℝ, E) 2 E := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) 1 E (fun x : E ↦ TangentSpace 𝓘(ℝ, E) x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let f : E → ℝ := fun x ↦ ‖x - p‖ ^ 2
  have hf_eq : (fun x : E ↦ dist p x ^ 2) = f := funext fun x ↦ by
    dsimp [f]; rw [dist_comm, dist_eq_norm]
  have hf_c2 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 f q :=
    ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).contDiffAt.contMDiffAt
  rw [hf_eq]
  let X₀ : E := NormedSpace.fromTangentSpace q X
  let η : ℝ → E := fun t ↦ q + t • X₀
  have hη0 : η 0 = q := by simp [η]
  have hη_vel0 : (hη0 ▸ curveVelocity 𝓘(ℝ, E) η 0 : TangentSpace 𝓘(ℝ, E) q) = X := by
    have hvel := (isGeodesicCurveOnFrom_add_smul q X₀).velocity_heq
    rw [curveVelocityWithin_univ] at hvel
    have hcast : ∀ (x : E) (hx : x = q) (w : TangentSpace 𝓘(ℝ, E) x),
        HEq (hx ▸ w : TangentSpace 𝓘(ℝ, E) q) w := fun x hx w ↦ by subst hx; rfl
    exact eq_of_heq ((hcast (η 0) hη0 _).trans hvel)
  have h1 := hasDerivAt_deriv_comp_geodesicOn_eq_hessian hf_c2 Filter.univ_mem
    (isGeodesicCurveOnFrom_add_smul q X₀).isGeodesicCurveOn hη0
  rw [hη_vel0] at h1
  have hnorm_X : ‖X₀‖ = ‖X‖ := (norm_tangentSpace_vectorSpace (x := q) (v := X)).symm
  have hcomp : f ∘ η = fun t : ℝ ↦
      ‖q - p‖ ^ 2 + 2 * inner ℝ (q - p) X₀ * t + ‖X‖ ^ 2 * t ^ 2 := funext fun t ↦ by
    dsimp only [Function.comp_apply, f, η]
    rw [show q + t • X₀ - p = (q - p) + t • X₀ by abel, norm_add_sq_real, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_right, hnorm_X]; ring
  have hd1 : deriv (f ∘ η) = fun t : ℝ ↦ 2 * inner ℝ (q - p) X₀ + 2 * ‖X‖ ^ 2 * t := by
    rw [hcomp]; funext t
    have h : HasDerivAt (fun s : ℝ ↦ ‖q - p‖ ^ 2 + 2 * inner ℝ (q - p) X₀ * s + ‖X‖ ^ 2 * s ^ 2)
        (2 * inner ℝ (q - p) X₀ + 2 * ‖X‖ ^ 2 * t) t := by
      convert ((hasDerivAt_const t _).add ((hasDerivAt_id' t).const_mul _)).add
        ((hasDerivAt_pow 2 t).const_mul (‖X‖ ^ 2)) using 1; ring
    exact h.deriv
  have hd2 : HasDerivAt (deriv (f ∘ η)) (2 * ‖X‖ ^ 2) 0 := by
    rw [hd1]
    convert (hasDerivAt_const (0 : ℝ) _).add ((hasDerivAt_id' (0 : ℝ)).const_mul (2 * ‖X‖ ^ 2))
      using 1; ring
  exact h1.unique hd2

/-- **Exact equality witness in lower-curvature Hessian comparison on any finite-dimensional real
inner product space `E`** (`k = 0`). For every `p : E`, `q ≠ p` (`r := dist p q > 0`), and
`X : TangentSpace 𝓘(ℝ, E) q`, `hessian (dist p) q X X` attains exact equality with
`curvatureCotangent 0 r * (‖X‖² - ⟪∇(dist p)(q), X⟫²) = r⁻¹ (‖X‖² - ⟪X, r⁻¹(q - p)⟫²)`. -/
theorem hessian_dist_le_curvatureCotangent_euclideanSpace_eq (p : E) {q : E} (hne : q ≠ p)
    (X : TangentSpace 𝓘(ℝ, E) q) :
    hessian 𝓘(ℝ, E) (dist p) q X X =
      TauCeti.curvatureCotangent 0 (dist p q) *
        (‖X‖ ^ 2 - (inner ℝ (mgradient 𝓘(ℝ, E) (dist p) q) X) ^ 2) ∧
      hessian 𝓘(ℝ, E) (dist p) q X X =
        (dist p q)⁻¹ *
          (‖X‖ ^ 2 - (inner ℝ (NormedSpace.fromTangentSpace q X)
            ((dist p q)⁻¹ • (q - p))) ^ 2) := by
  let _ : IsManifold 𝓘(ℝ, E) 2 E := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) 1 E (fun x : E ↦ TangentSpace 𝓘(ℝ, E) x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hnot_cut : q ∉ cutLocus 𝓘(ℝ, E) E p := by
    rw [cutLocus_euclideanSpace_eq_empty]; exact notMem_empty q
  have hdist_c2 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 (dist p) q :=
    (contMDiffAt_dist_of_notMem_cutLocus hne hnot_cut).of_le (by simp)
  have hsq := hessian_sq (I := 𝓘(ℝ, E)) hdist_c2 X X
  rw [hessian_dist_sq_euclideanSpace p q X,
    ← inner_mgradient (I := 𝓘(ℝ, E)) (f := dist p) (x := q) X] at hsq
  have hr_pos : 0 < dist p q := dist_pos.mpr hne.symm
  have hhess : hessian 𝓘(ℝ, E) (dist p) q X X =
      (dist p q)⁻¹ * (‖X‖ ^ 2 - (inner ℝ (mgradient 𝓘(ℝ, E) (dist p) q) X) ^ 2) := by
    have hmul' : dist p q * hessian 𝓘(ℝ, E) (dist p) q X X =
        ‖X‖ ^ 2 - (inner ℝ (mgradient 𝓘(ℝ, E) (dist p) q) X) ^ 2 := by linarith
    rw [← hmul', inv_mul_cancel_left₀ hr_pos.ne']
  have hgrad_inner : inner ℝ (mgradient 𝓘(ℝ, E) (dist p) q) X =
      inner ℝ (NormedSpace.fromTangentSpace q X) ((dist p q)⁻¹ • (q - p)) := by
    rw [mgradient_dist_euclideanSpace p hne, inner_tangentSpace_vectorSpace,
      ContinuousLinearEquiv.apply_symm_apply, real_inner_comm]
  refine ⟨?_, ?_⟩
  · rwa [TauCeti.curvatureCotangent_zero_left]
  · rwa [← hgrad_inner]

/-- **Sharpness / negative witness for the curvature bound hypothesis.** On any finite-dimensional
real inner product space `E` with `2 ≤ Module.finrank ℝ E` (sectional curvature `0`), for every
`p : E`, `q ≠ p`, and `k > 0` with `dist p q < π / √k`, we have `ct_k(r) < ct_0(r) = 1 / r` and
there exists a nonzero tangent vector `X` orthogonal to `q - p` violating the `k`-curvature Hessian
comparison upper bound. -/
theorem not_hessian_dist_le_curvatureCotangent_of_less_curvature
    (hdim : 2 ≤ Module.finrank ℝ E) (p : E) {q : E} (hne : q ≠ p) {k : ℝ} (hk : 0 < k)
    (hdom : dist p q < Real.pi / Real.sqrt k) :
    TauCeti.curvatureCotangent k (dist p q) < TauCeti.curvatureCotangent 0 (dist p q) ∧
      ∃ X : TangentSpace 𝓘(ℝ, E) q, X ≠ 0 ∧
        inner ℝ (NormedSpace.fromTangentSpace q X) (q - p) = 0 ∧
        TauCeti.curvatureCotangent k (dist p q) *
            (‖X‖ ^ 2 - (inner ℝ (mgradient 𝓘(ℝ, E) (dist p) q) X) ^ 2) <
          hessian 𝓘(ℝ, E) (dist p) q X X := by
  set r := dist p q; have hr_pos : 0 < r := dist_pos.mpr hne.symm
  have hsk_pos : 0 < Real.sqrt k := Real.sqrt_pos.mpr hk
  set θ := Real.sqrt k * r; have hθ_pos : 0 < θ := mul_pos hsk_pos hr_pos
  have hθ_lt_pi : θ < Real.pi := by rwa [lt_div_iff₀' hsk_pos] at hdom
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt_pi
  have hsin_gt : θ * Real.cos θ < Real.sin θ := by
    let g : ℝ → ℝ := fun t ↦ Real.sin t - t * Real.cos t
    have hg_cont : ContinuousOn g (Icc 0 θ) :=
      (Real.continuous_sin.sub (continuous_id.mul Real.continuous_cos)).continuousOn
    have hg_deriv : ∀ t ∈ interior (Icc 0 θ), 0 < deriv g t := fun t ht ↦ by
      rw [interior_Icc] at ht
      have hd : HasDerivAt g (t * Real.sin t) t := by
        have h0 := (Real.hasDerivAt_sin t).sub ((hasDerivAt_id t).mul (Real.hasDerivAt_cos t))
        exact h0.congr_deriv (by dsimp only [id_eq]; ring)
      rw [hd.deriv]
      exact mul_pos ht.1 (Real.sin_pos_of_pos_of_lt_pi ht.1 (ht.2.trans hθ_lt_pi))
    have hlt := strictMonoOn_of_deriv_pos (convex_Icc 0 θ) hg_cont hg_deriv
      (left_mem_Icc.mpr hθ_pos.le) (right_mem_Icc.mpr hθ_pos.le) hθ_pos
    dsimp [g] at hlt; simp only [Real.sin_zero, zero_mul, sub_zero] at hlt; linarith
  have hcot_lt : TauCeti.curvatureCotangent k r < TauCeti.curvatureCotangent 0 r := by
    rw [TauCeti.curvatureCotangent_of_pos hk, TauCeti.curvatureCotangent_zero_left,
      Real.cot_eq_cos_div_sin, inv_eq_one_div, ← mul_div_assoc, div_lt_div_iff₀ hsin_pos hr_pos]
    calc Real.sqrt k * Real.cos θ * r = θ * Real.cos θ := by dsimp [θ]; ring
      _ < 1 * Real.sin θ := by simpa only [one_mul] using hsin_gt
  refine ⟨hcot_lt, ?_⟩
  let S : Submodule ℝ E := Submodule.span ℝ {q - p}
  have hS_fin : Module.finrank ℝ S = 1 := finrank_span_singleton (sub_ne_zero.mpr hne)
  have hsum_fin := Submodule.finrank_add_finrank_orthogonal S
  have hSorth_pos : 0 < Module.finrank ℝ Sᗮ := by omega
  have : Nontrivial Sᗮ := Module.nontrivial_of_finrank_pos hSorth_pos
  obtain ⟨v, hv_ne⟩ := exists_ne (0 : Sᗮ)
  have hv_mem : (v : E) ≠ 0 := fun h0 ↦ hv_ne (Subtype.ext h0)
  let X : TangentSpace 𝓘(ℝ, E) q := (NormedSpace.fromTangentSpace q).symm (v : E)
  have hX_ne : X ≠ 0 := fun h0 ↦ hv_mem (by
    simpa [X] using congrArg (NormedSpace.fromTangentSpace q) h0)
  have hX_orth : inner ℝ (NormedSpace.fromTangentSpace q X) (q - p) = 0 := by
    rw [show NormedSpace.fromTangentSpace q X = (v : E) from
      ContinuousLinearEquiv.apply_symm_apply _ _]
    exact (S.mem_orthogonal' (v : E)).mp v.property (q - p)
      (Submodule.subset_span (mem_singleton _))
  refine ⟨X, hX_ne, hX_orth, ?_⟩
  have heq := (hessian_dist_le_curvatureCotangent_euclideanSpace_eq p hne X).1
  have hS_pos : 0 < ‖X‖ ^ 2 - (inner ℝ (mgradient 𝓘(ℝ, E) (dist p) q) X) ^ 2 := by
    have hgrad_orth : inner ℝ (mgradient 𝓘(ℝ, E) (dist p) q) X = 0 := by
      have hcomm : inner ℝ (q - p) (NormedSpace.fromTangentSpace q X) = 0 :=
        (real_inner_comm _ _).trans hX_orth
      rw [mgradient_dist_euclideanSpace p hne, inner_tangentSpace_vectorSpace,
        ContinuousLinearEquiv.apply_symm_apply, real_inner_smul_left, hcomm, mul_zero]
    rw [hgrad_orth]; simp [norm_pos_iff.mpr hX_ne]
  rw [heq]; exact mul_lt_mul_of_pos_right hcot_lt hS_pos

end EuclideanWitnesses

end Manifold
