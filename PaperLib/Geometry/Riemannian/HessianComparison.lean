/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.ComparisonFunction
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Gauss.Distance
public import TauCeti.Geometry.Manifold.Riemannian.Hessian.ChainRule
public import TauCeti.Geometry.Manifold.Riemannian.Hessian.Eikonal
public import TauCeti.Geometry.Manifold.Riemannian.Hessian.NormSq
public import TauCeti.Geometry.Manifold.Riemannian.Jacobi.Comparison

import PaperLib.Geometry.Riemannian.SecondVariation
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Jacobi.Tangential
import TauCeti.Geometry.Manifold.Riemannian.Jacobi.Variation
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace

/-!
# Hessian Comparison Theorem and Smooth Radial Comparison Potentials

This module establishes the Riemannian Hessian comparison theorem on normal balls and constructs
the smooth radial comparison potential `radialPotentialOnNormalBall`, which agrees with
`radialDistancePotential b (dist p q)` throughout a normal ball `Metric.ball p r` and remains `C^∞`
even at the center `p`.

## Main declarations
* `TauCeti.Manifold.mem_image_riemannianExp_ball_of_mem_ball`,
  `TauCeti.Manifold.norm_riemannianLog_eq_dist`,
  `TauCeti.Manifold.contMDiffAt_dist_of_mem_ball_ne`,
  `TauCeti.Manifold.mgradient_dist_eq_mfderiv_riemannianExp`,
  `TauCeti.Manifold.mgradient_dist_eq_curveVelocity`,
  `TauCeti.Manifold.norm_mgradient_dist_eq_one`,
  `TauCeti.Manifold.hessian_dist_mgradient_eq_zero`:
  smoothness, gradient formula via the Gauss lemma, unit-gradient (eikonal) identity, and
  annihilation of the radial gradient by the Hessian of `dist p` on a punctured normal ball.
* `TauCeti.Manifold.hasDerivAt_deriv_comp_geodesicOn_eq_hessian`:
  local second derivative along a geodesic on a neighborhood of `0` equals the Riemannian Hessian
  (without completeness).
* `TauCeti.Manifold.hessian_dist_ge_curvatureCotangent_of_inner_eq_zero`,
  `TauCeti.Manifold.hessian_dist_ge_curvatureCotangent_sub_sq`:
  the Riemannian Hessian comparison theorem under an upper radial sectional curvature bound `≤ b`.
* `TauCeti.Manifold.radialPotentialOnNormalBall`,
  `TauCeti.Manifold.radialPotentialOnNormalBall_def`,
  `TauCeti.Manifold.radialPotentialOnNormalBall_eq_radialDistancePotential`,
  `TauCeti.Manifold.contMDiffOn_radialPotentialOnNormalBall`,
  `TauCeti.Manifold.mgradient_radialPotentialOnNormalBall_self`,
  `TauCeti.Manifold.mgradient_radialPotentialOnNormalBall_of_ne`,
  `TauCeti.Manifold.norm_mgradient_radialPotentialOnNormalBall`,
  `TauCeti.Manifold.hessian_radialPotentialOnNormalBall_self`,
  `TauCeti.Manifold.hessian_radialPotentialOnNormalBall_ge`,
  `TauCeti.Manifold.hessian_radialPotentialOnNormalBall_ge_of_ne`:
  the `C^∞` radial comparison potential on a normal ball (smooth across the center `p`), its
  gradient and Hessian at `p` and away from `p`, and the unified Hessian lower bound across the
  entire ball.
* `TauCeti.Manifold.radialPotentialOnNormalBall_euclideanSpace_eq`,
  `TauCeti.Manifold.hessian_radialPotentialOnNormalBall_euclideanSpace_eq`,
  `TauCeti.Manifold.hessian_dist_euclideanSpace_eq`,
  `TauCeti.Manifold.not_hessian_dist_ge_curvatureCotangent_of_greater_curvature`:
  concrete `[Nontrivial]` equality and sharpness witnesses on `EuclideanSpace ℝ (Fin 2)`.
-/

public noncomputable section

open Bundle CovariantDerivative Filter Manifold Metric Set Topology
open scoped ContDiff ENNReal InnerProductSpace Manifold RealInnerProductSpace Topology

namespace TauCeti.Manifold

/-! ### 1. Distance function calculus on a normal ball -/

section NormalBallDistance

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

/-- Every point of the metric ball `Metric.ball p r` lies in the exponential image of the tangent
ball `Metric.ball 0 r` when `Metric.ball 0 r` is a normal domain at `p`. -/
theorem mem_image_riemannianExp_ball_of_mem_ball {p z : M} {r : ℝ}
    (hU : IsNormalDomain I M p (Metric.ball 0 r)) (hz : z ∈ Metric.ball p r) :
    z ∈ riemannianExp I M p '' Metric.ball 0 r := by
  rw [hU.image_riemannianExp_ball Subset.rfl, Metric.mem_eball', edist_dist]
  have hdist : dist p z < r := by simpa only [dist_comm] using Metric.mem_ball.mp hz
  exact (ENNReal.ofReal_lt_ofReal_iff (dist_nonneg.trans_lt hdist)).mpr hdist

/-- On a normal ball `Metric.ball p r`, the norm of the Riemannian logarithm equals the Riemannian
distance from the center `p`. -/
theorem norm_riemannianLog_eq_dist {p z : M} {r : ℝ}
    (hU : IsNormalDomain I M p (Metric.ball 0 r)) (hz : z ∈ Metric.ball p r) :
    ‖riemannianLog I M p (Metric.ball 0 r) z‖ = dist p z := by
  have hz_img := mem_image_riemannianExp_ball_of_mem_ball hU hz
  have hed := hU.edist_eq_enorm_riemannianLog_of_mem_ball Subset.rfl hz_img
  rw [dist_edist, hed, toReal_eNorm]

/-- On a normal ball `Metric.ball p r`, the Riemannian logarithm of `z` vanishes if and only if
`z = p`. -/
theorem riemannianLog_eq_zero_iff_of_mem_ball {p z : M} {r : ℝ}
    (hU : IsNormalDomain I M p (Metric.ball 0 r)) (hz : z ∈ Metric.ball p r) :
    riemannianLog I M p (Metric.ball 0 r) z = 0 ↔ z = p := by
  rw [← norm_eq_zero, norm_riemannianLog_eq_dist hU hz, dist_eq_zero, eq_comm]

/-- Away from the center `p`, the distance function `dist p` is `C^∞` at every point of a normal
ball `Metric.ball p r`. -/
theorem contMDiffAt_dist_of_mem_ball_ne {p z : M} {r : ℝ}
    (hU : IsNormalDomain I M p (Metric.ball 0 r)) (hz : z ∈ Metric.ball p r) (hnez : z ≠ p) :
    ContMDiffAt I 𝓘(ℝ) ∞ (dist p) z := by
  have hz_img := mem_image_riemannianExp_ball_of_mem_ball hU hz
  have hv_ne : riemannianLog I M p (Metric.ball 0 r) z ≠ 0 :=
    (riemannianLog_eq_zero_iff_of_mem_ball hU hz).not.mpr hnez
  have hlog : ContMDiffAt I 𝓘(ℝ, TangentSpace I p) ∞ (riemannianLog I M p (Metric.ball 0 r)) z :=
    hU.contMDiffOn_riemannianLog.contMDiffAt (hU.isOpen_image.mem_nhds hz_img)
  have hnorm : ContMDiffAt I 𝓘(ℝ) ∞
      (fun q ↦ ‖riemannianLog I M p (Metric.ball 0 r) q‖) z :=
    (contDiffAt_norm ℝ hv_ne).contMDiffAt.comp z hlog
  refine hnorm.congr_of_eventuallyEq ?_
  filter_upwards [Metric.isOpen_ball.mem_nhds hz] with q hq
  exact (norm_riemannianLog_eq_dist hU hq).symm

/-- **Gradient of the distance function via the Gauss lemma (exponential form).** At a nonzero
vector `v` in a normal ball `Metric.ball 0 r`, with unit direction `u = ‖v‖⁻¹ • v`, the Riemannian
gradient of `dist p` at `exp_p v` is `d(exp_p)_v (u)`. -/
theorem mgradient_dist_riemannianExp {p : M} {r : ℝ} {v : TangentSpace I p}
    (hU : IsNormalDomain I M p (Metric.ball 0 r)) (hv : v ∈ Metric.ball 0 r) (hv0 : v ≠ 0) :
    mgradient I (dist p) (riemannianExp I M p v) =
      mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v (‖v‖⁻¹ • v) := by
  let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  have hv_exp : v ∈ expDomain I M p := hU.subset_expDomain hv
  have hv_norm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  have hq_img : riemannianExp I M p v ∈ riemannianExp I M p '' Metric.ball 0 r :=
    mem_image_of_mem _ hv
  have hq_ball : riemannianExp I M p v ∈ Metric.ball p r := by
    rw [Metric.mem_ball, dist_comm, hU.dist_riemannianExp_eq_of_mem_ball Subset.rfl hv]
    exact mem_ball_zero_iff.mp hv
  have hq_ne : riemannianExp I M p v ≠ p := by
    intro h
    have := hU.dist_riemannianExp_eq_of_mem_ball Subset.rfl hv
    rw [h, dist_self] at this
    exact hv_norm_pos.ne this
  have hdist_mdiff : MDifferentiableAt I 𝓘(ℝ) (dist p) (riemannianExp I M p v) :=
    (contMDiffAt_dist_of_mem_ball_ne hU hq_ball hq_ne).mdifferentiableAt (by simp)
  have hexp_mdiff : MDifferentiableAt 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v :=
    (contMDiffAt_riemannianExp hv_exp).mdifferentiableAt (by simp)
  refine ext_inner_right ℝ fun X ↦ ?_
  let w : TangentSpace I p :=
    mfderiv I 𝓘(ℝ, TangentSpace I p) (riemannianLog I M p (Metric.ball 0 r))
      (riemannianExp I M p v) X
  have hX : mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v w = X := by
    have hcomp := hU.mfderiv_riemannianExp_comp_mfderiv_riemannianLog hv
    exact DFunLike.congr_fun hcomp X
  have hcomp_dist : dist p ∘ riemannianExp I M p =ᶠ[𝓝 v] fun y ↦ ‖y‖ := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hv] with y hy
    exact hU.dist_riemannianExp_eq_of_mem_ball Subset.rfl hy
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

/-- **Gradient of the distance function via the Gauss lemma.** At a point `z ≠ p` in a normal ball
`Metric.ball p r`, letting `v = riemannianLog I M p (Metric.ball 0 r) z` and `u = ‖v‖⁻¹ • v`, the
Riemannian gradient of `dist p` at `z` equals `d(exp_p)_v (u)` (transported along
`exp_p v = z`). -/
theorem mgradient_dist_eq_mfderiv_riemannianExp {p z : M} {r : ℝ}
    (hU : IsNormalDomain I M p (Metric.ball 0 r)) (hz : z ∈ Metric.ball p r) (hnez : z ≠ p) :
    let v : TangentSpace I p := riemannianLog I M p (Metric.ball 0 r) z
    let u : TangentSpace I p := ‖v‖⁻¹ • v
    mgradient I (dist p) z =
      (riemannianExp_riemannianLog (mem_image_riemannianExp_ball_of_mem_ball hU hz) ▸
        mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v u : TangentSpace I z) := by
  intro v u
  have hz_img := mem_image_riemannianExp_ball_of_mem_ball hU hz
  have hv_mem : v ∈ Metric.ball (0 : TangentSpace I p) r := riemannianLog_mem hz_img
  have hv_ne : v ≠ 0 := (riemannianLog_eq_zero_iff_of_mem_ball hU hz).not.mpr hnez
  have hmain : ∀ (q : M) (hq : riemannianExp I M p v = q),
      mgradient I (dist p) q =
        (hq ▸ mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v u : TangentSpace I q) := by
    intro q hq
    subst hq
    exact mgradient_dist_riemannianExp hU hv_mem hv_ne
  exact hmain z (riemannianExp_riemannianLog hz_img)

/-- Along a radial unit-speed geodesic `t ↦ exp_p (t • u)` (`‖u‖ = 1`), the gradient of `dist p`
at `exp_p (s • u)` (`0 < s < r`) equals the velocity of that radial geodesic at time `s`. -/
theorem mgradient_dist_eq_curveVelocity {p : M} {r s : ℝ} {u : TangentSpace I p}
    (hU : IsNormalDomain I M p (Metric.ball 0 r)) (hu : ‖u‖ = 1) (hs : 0 < s) (hsr : s < r) :
    mgradient I (dist p) (riemannianExp I M p (s • u)) =
      curveVelocity I (fun t : ℝ ↦ riemannianExp I M p (t • u)) s := by
  have hmem : s • u ∈ Metric.ball (0 : TangentSpace I p) r := by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hs, hu, mul_one]
    exact hsr
  have hne : s • u ≠ 0 := by
    intro h
    have := congrArg norm h
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs, hu, mul_one, norm_zero] at this
    exact hs.ne' this
  have hnorm : ‖s • u‖ = s := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs, hu, mul_one]
  rw [mgradient_dist_riemannianExp hU hmem hne, hnorm, smul_smul, inv_mul_cancel₀ hs.ne', one_smul,
    curveVelocity_riemannianExp_smul (hU.subset_expDomain hmem)]

/-- **Eikonal equation on a punctured normal ball.** At every point `z ≠ p` of a normal ball
`Metric.ball p r`, the Riemannian gradient of `dist p` has unit norm:
`‖mgradient I (dist p) z‖ = 1`. -/
theorem norm_mgradient_dist_eq_one {p z : M} {r : ℝ}
    (hU : IsNormalDomain I M p (Metric.ball 0 r)) (hz : z ∈ Metric.ball p r) (hnez : z ≠ p) :
    ‖mgradient I (dist p) z‖ = 1 := by
  have hz_img := mem_image_riemannianExp_ball_of_mem_ball hU hz
  set v : TangentSpace I p := riemannianLog I M p (Metric.ball 0 r) z
  have hv_mem : v ∈ Metric.ball (0 : TangentSpace I p) r := riemannianLog_mem hz_img
  have hv_ne : v ≠ 0 := (riemannianLog_eq_zero_iff_of_mem_ball hU hz).not.mpr hnez
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  have hmain : ∀ (q : M), riemannianExp I M p v = q → ‖mgradient I (dist p) q‖ = 1 := by
    intro q hq
    subst hq
    rw [mgradient_dist_riemannianExp hU hv_mem hv_ne]
    set u : TangentSpace I p := ‖v‖⁻¹ • v
    have hu : ‖u‖ = 1 := by
      dsimp only [u]
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hv_pos, inv_mul_cancel₀ hv_pos.ne']
    have hv_eq : ‖v‖ • u = v := smul_inv_smul₀ hv_pos.ne' v
    have h1 := inner_mfderiv_riemannianExp_unit_radial (I := I) (M := M) (p := p)
      (v := u) (r := ‖v‖) (hv_eq.symm ▸ hU.subset_expDomain hv_mem) hu
    rw [hv_eq, real_inner_self_eq_norm_sq] at h1
    nlinarith [norm_nonneg (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v u)]
  exact hmain z (riemannianExp_riemannianLog hz_img)

/-- **Radial vanishing of the Hessian of `dist p`.** At every point `z ≠ p` of a normal ball
`Metric.ball p r`, `hessian I (dist p) z (mgradient I (dist p) z) v = 0` for all
`v : TangentSpace I z`. -/
theorem hessian_dist_mgradient_eq_zero {p z : M} {r : ℝ}
    (hU : IsNormalDomain I M p (Metric.ball 0 r)) (hz : z ∈ Metric.ball p r) (hnez : z ≠ p)
    (v : TangentSpace I z) :
    hessian I (dist p) z (mgradient I (dist p) z) v = 0 := by
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hf : ContMDiffAt I 𝓘(ℝ) 2 (dist p) z :=
    (contMDiffAt_dist_of_mem_ball_ne hU hz hnez).of_le (by simp)
  have hc : (fun y ↦ ‖mgradient I (dist p) y‖ ^ 2) =ᶠ[𝓝 z] fun _ ↦ (1 : ℝ) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hz, isOpen_ne.mem_nhds hnez] with y hy hyne
    rw [norm_mgradient_dist_eq_one hU hy hyne, one_pow]
  exact hessian_mgradient_eq_zero_of_eventually_norm_sq_eq_const hf hc v

end NormalBallDistance

/-! ### 2. Local geodesic second derivative and Hessian comparison theorem -/

section LocalGeodesicHessian

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- **Local second derivative along a geodesic equals the Riemannian Hessian.** If `f : M → ℝ` is
`C²` at `z` and `η : ℝ → M` is a geodesic on a neighborhood `s ∈ 𝓝 0` with `η 0 = z`, then the
second derivative of `f ∘ η` at `0` equals `hessian I f z w w`, where `w` is the velocity of `η`
at `0`. No completeness assumption is required. -/
theorem hasDerivAt_deriv_comp_geodesicOn_eq_hessian {f : M → ℝ} {z : M}
    (hf : ContMDiffAt I 𝓘(ℝ) 2 f z) {η : ℝ → M} {s : Set ℝ} (hs : s ∈ 𝓝 (0 : ℝ))
    (hη : IsGeodesicCurveOn I η s) (hη0 : η 0 = z) :
    HasDerivAt (deriv (f ∘ η))
      (hessian I f z (hη0 ▸ curveVelocity I η 0) (hη0 ▸ curveVelocity I η 0)) 0 := by
  subst hη0
  let cov := leviCivitaConnection I M
  obtain ⟨u, hus, hu_open, h0u⟩ := _root_.mem_nhds_iff.mp hs
  have hη_u : IsGeodesicCurveOn I η u := hη.mono hu_open.uniqueDiffOn hus
  have hη_c2 : ContMDiffOn 𝓘(ℝ, ℝ) I 2 η u := hη_u.contMDiffOn
  have hη_mdiff : ∀ t ∈ u, MDifferentiableAt 𝓘(ℝ, ℝ) I η t := fun t ht ↦
    (hη_c2.contMDiffAt (hu_open.mem_nhds ht)).mdifferentiableAt two_ne_zero
  have hf_ev : ∀ᶠ x in 𝓝 (η 0), ContMDiffAt I 𝓘(ℝ) 2 f x :=
    (TauCeti.isOpen_setOfPred_contMDiffAt (I := I) (I' := 𝓘(ℝ)) (n := 2) (f := f)
      (by simp)).mem_nhds hf
  have hderiv_ev : deriv (f ∘ η) =ᶠ[𝓝 0]
      fun t ↦ inner ℝ (mgradient I f (η t)) (curveVelocity I η t) := by
    filter_upwards [hu_open.mem_nhds h0u,
      (hη_c2.continuousOn.continuousAt (hu_open.mem_nhds h0u)).preimage_mem_nhds hf_ev]
      with t ht hft
    have hfs : MDifferentiableAt I 𝓘(ℝ) f (η t) := hft.mdifferentiableAt two_ne_zero
    have hcomp : HasDerivAt (f ∘ η) (mvfderiv I f (η t) (curveVelocity I η t)) t := by
      have hm := hasMFDerivAt_iff_hasFDerivAt.mp
        (hfs.hasMFDerivAt.comp t (hη_mdiff t ht).hasMFDerivAt)
      refine hasDerivAt_iff_hasFDerivAt.mpr (hm.congr_fderiv ?_)
      refine ContinuousLinearMap.ext fun (x : ℝ) ↦ ?_
      have h1 : (mfderiv 𝓘(ℝ, ℝ) I η t) (x : TangentSpace 𝓘(ℝ, ℝ) t) =
          x • curveVelocity I η t := by
        calc (mfderiv 𝓘(ℝ, ℝ) I η t) (x : TangentSpace 𝓘(ℝ, ℝ) t)
            = (mfderiv 𝓘(ℝ, ℝ) I η t) (x • (1 : TangentSpace 𝓘(ℝ, ℝ) t)) :=
              congrArg (mfderiv 𝓘(ℝ, ℝ) I η t) (mul_one x).symm
          _ = x • curveVelocity I η t := by rw [map_smul, curveVelocity_apply]; rfl
      change (mfderiv I 𝓘(ℝ) f (η t)) ((mfderiv 𝓘(ℝ, ℝ) I η t) (x : TangentSpace 𝓘(ℝ, ℝ) t)) =
        x • mvfderiv I f (η t) (curveVelocity I η t)
      rw [h1, map_smul]
      rfl
    rw [hcomp.deriv, ← inner_mgradient (I := I) (f := f) (x := η t)]
  let _ : IsManifold I (1 + 1) M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hgrad_c1 : ContMDiffAt I I.tangent 1
      (fun y ↦ TotalSpace.mk' E y (mgradient I f y)) (η 0) :=
    contMDiffAt_mgradient (I := I) (f := f) (x := η 0) (n := 1)
      (by simpa only [one_add_one_eq_two] using hf)
  have hgrad_mdiff : MDiffAt (T% (mgradient I f)) (η 0) := hgrad_c1.mdifferentiableAt one_ne_zero
  have hbase : η 0 ∈ (trivializationAt E (TangentSpace I) (η 0)).baseSet :=
    FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (η 0)
  have hgrad_coord : DifferentiableAt ℝ
      (sectionCoord ℝ (F := E) η (fun t ↦ mgradient I f (η t)) (η 0)) 0 :=
    differentiableAt_sectionCoord η (fun t ↦ mgradient I f (η t))
      (hgrad_mdiff.comp 0 (hη_mdiff 0 h0u)) hbase
  have hvel_coord : DifferentiableAt ℝ
      (sectionCoord ℝ (F := E) η (curveVelocity I η) (η 0)) 0 :=
    differentiableAt_sectionCoord_curveVelocity (I := I) (E := E) (γ := η)
      hη_c2 hu_open h0u
  have hprod := (isMetricCompatible_leviCivitaConnection I).hasDerivAt_inner_alongCurve
    (hη_mdiff 0 h0u) hgrad_coord hvel_coord
  have hpull : alongCurve cov η (fun t ↦ mgradient I f (η t)) 0 =
      cov (mgradient I f) (η 0) (curveVelocity I η 0) := by
    simpa only [alongCurveWithin_univ, curveVelocityWithin_univ] using
      alongCurveWithin_pullback_curveVelocityWithin cov η (mgradient I f)
        (uniqueDiffOn_univ 0 (mem_univ 0)) (hη_mdiff 0 h0u).mdifferentiableWithinAt hgrad_mdiff
  have hacc : alongCurve cov η (curveVelocity I η) 0 = 0 := by
    rw [← acceleration_def]
    exact ((isGeodesicCurveOn_iff_of_isOpen hu_open).mp hη_u).2 0 h0u
  refine (hprod.congr_of_eventuallyEq hderiv_ev).congr_deriv ?_
  rw [hpull, hacc, inner_zero_right, add_zero, I.hessian_eq_inner_leviCivitaConnection_mgradient]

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

end LocalGeodesicHessian

section HessianComparison

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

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
  exact ⟨⟨tmax, hs_tmax, htmax_r, hF_smooth_at, hJ_jacobi_Ioo⟩, hF0_eq,
    hJ_jacobi_Ioo.mono (uniqueDiffOn_Icc hs_pos) hIcc_sub_Ioo, hJ0, ⟨hFs0, hJs⟩,
    fun ε ↦ by simp,
    acceleration_eq_zero_of_eventuallyEq hF_right_ev (hFs0.trans hη0.symm)
      (acceleration_maximalGeodesic_eq_zero h0_η),
    henergy_ev⟩

/-- Helper: second variation of the radial variation `F` equates `hessian I (dist p) z X X`
with `geodesicIndexForm I (F 0) J J 0 s`. -/
private theorem hessian_dist_eq_geodesicIndexForm_radialVariation {p z : M} {r : ℝ}
    (hU : IsNormalDomain I M p (Metric.ball 0 r)) (hz : z ∈ Metric.ball p r) (hnez : z ≠ p)
    {X : TangentSpace I z} (hX : inner ℝ (mgradient I (dist p) z) X = 0) :
    let s := dist p z
    let v := riemannianLog I M p (Metric.ball 0 r) z
    let u := ‖v‖⁻¹ • v
    let η := maximalGeodesic I M z X
    let F : ℝ → ℝ → M := fun ε t ↦
      riemannianExp I M p ((t / s) • riemannianLog I M p (Metric.ball 0 r) (η ε))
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
  set η : ℝ → M := maximalGeodesic I M z X
  set F : ℝ → ℝ → M := fun ε t ↦
    riemannianExp I M p ((t / s) • riemannianLog I M p (Metric.ball 0 r) (η ε))
  have hη_open : IsOpen (geodesicInterval I M z X) := isOpen_geodesicInterval
  have h0_η : (0 : ℝ) ∈ geodesicInterval I M z X := zero_mem_geodesicInterval
  have hη_geo := (isGeodesicCurveOnFrom_maximalGeodesic z X).isGeodesicCurveOn
  have hη0 : η 0 = z := maximalGeodesic_zero z X
  have hη_vel0 : (hη0 ▸ curveVelocity I η 0 : TangentSpace I z) = X := by
    have hvel := (isGeodesicCurveOnFrom_maximalGeodesic z X).velocity_heq
    rw [curveVelocityWithin_of_mem_nhds (hη_open.mem_nhds h0_η)] at hvel
    have hcast : ∀ (q : M) (hq : q = z) (w : TangentSpace I q),
        HEq (hq ▸ w : TangentSpace I z) w := fun q hq w ↦ by subst hq; rfl
    exact eq_of_heq ((hcast (η 0) hη0 (curveVelocity I η 0)).trans hvel)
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
  exact ⟨hsec_dist.unique (hsec_var.congr_of_eventuallyEq hderiv_ev), hF0_eq, hJ_jacobi_Icc, hJ0,
    ⟨hFs0, hJs⟩⟩

/-- **Hessian Comparison Theorem (tangential-orthogonal direction).** Let `Metric.ball 0 r` be a
normal domain at `p`, and let `z ∈ Metric.ball p r` with `z ≠ p`. Let `v = log_p z`,
`u = ‖v‖⁻¹ • v`, and `γ(t) = exp_p(t • u)` be the unit-speed radial geodesic from `p` to `z`
(reaching `z` at `s = dist p z`). Suppose that along `γ((0, s))`, all radial sectional curvatures
containing `γ'(t)` are bounded above by `b`, and that `0 < b → dist p z < π / √b`. Then for every
tangent vector `X : TangentSpace I z` orthogonal to `mgradient I (dist p) z`,
`curvatureCotangent b (dist p z) * ‖X‖ ^ 2 ≤ hessian I (dist p) z X X`. -/
theorem hessian_dist_ge_curvatureCotangent_of_inner_eq_zero {p z : M} {r b : ℝ}
    (hU : IsNormalDomain I M p (Metric.ball 0 r)) (hz : z ∈ Metric.ball p r) (hnez : z ≠ p)
    (hdom : 0 < b → dist p z < Real.pi / Real.sqrt b)
    (hK : let v := riemannianLog I M p (Metric.ball 0 r) z
      let u := ‖v‖⁻¹ • v
      ∀ t ∈ Ioo (0 : ℝ) (dist p z),
        ∀ w : TangentSpace I (riemannianExp I M p (t • u)),
          LinearIndependent ℝ ![w, curveVelocity I (fun τ : ℝ ↦ riemannianExp I M p (τ • u)) t] →
          (leviCivitaConnection I M).sectionalCurvature (isMetricCompatible_leviCivitaConnection I)
            (riemannianExp I M p (t • u)) w
            (curveVelocity I (fun τ : ℝ ↦ riemannianExp I M p (τ • u)) t) ≤ b)
    {X : TangentSpace I z} (hX : inner ℝ (mgradient I (dist p) z) X = 0) :
    curvatureCotangent b (dist p z) * ‖X‖ ^ 2 ≤ hessian I (dist p) z X X := by
  have _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  have _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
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
  obtain ⟨hhess_eq_idx, hF0_eq, hJ_jacobi_Icc, hJ0, hFs0, hJs⟩ :=
    hessian_dist_eq_geodesicIndexForm_radialVariation hU hz hnez hX
  set η : ℝ → M := maximalGeodesic I M z X
  set F : ℝ → ℝ → M := fun ε t ↦
    riemannianExp I M p ((t / s) • riemannianLog I M p (Metric.ball 0 r) (η ε))
  have hidx_eq : geodesicIndexForm I (F 0) (variationField I F) (variationField I F) 0 s =
      inner ℝ (alongCurveWithin (leviCivitaConnection I M) (F 0) (variationField I F) (Icc 0 s) s)
        (variationField I F s) := by
    rw [hJ_jacobi_Icc.geodesicIndexForm_eq_sub hs_pos.le
        (hJ_jacobi_Icc.contMDiffOn.of_le (by norm_num)),
      hJ0, inner_zero_right, sub_zero]
  have hJ_orth_s : inner ℝ (variationField I F s)
      (curveVelocityWithin I (F 0) (Icc 0 s) s) = 0 := by
    have hvel_s : curveVelocityWithin I (F 0) (Icc 0 s) s = curveVelocity I (F 0) s := by
      have hmd : MDifferentiableAt 𝓘(ℝ, ℝ) I (F 0) s := by
        rw [hF0_eq]
        have hmem : s • u ∈ Metric.ball (0 : TangentSpace I p) r := by
          rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hs_pos, hu_norm, mul_one]
          exact hs_lt
        have hray : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, TangentSpace I p) 1 (fun t : ℝ ↦ t • u) s :=
          (contMDiff_iff_contDiff.mpr (contDiff_id.smul contDiff_const)).contMDiffAt
        exact ((contMDiffAt_riemannianExp (hU.subset_expDomain hmem)).of_le (by simp) |>.comp s
          hray).mdifferentiableAt one_ne_zero
      rw [← curveVelocityWithin_univ]
      exact curveVelocityWithin_subset (subset_univ _)
        (uniqueDiffOn_Icc hs_pos s (right_mem_Icc.mpr hs_pos.le)) hmd.mdifferentiableWithinAt
    rw [hvel_s]
    have hgrad_s : mgradient I (dist p) (F 0 s) = curveVelocity I (F 0) s := by
      rw [hF0_eq]
      exact mgradient_dist_eq_curveVelocity hU hu_norm hs_pos hs_lt
    rw [← hgrad_s, real_inner_comm]
    have hcast_inner : ∀ (q : M) (hq : q = z) (w : TangentSpace I q),
        inner ℝ (mgradient I (dist p) q) w =
          inner ℝ (mgradient I (dist p) z) (hq ▸ w : TangentSpace I z) := by
      intro q hq w; subst hq; rfl
    rw [hcast_inner (F 0 s) hFs0 (variationField I F s), hJs, hX]
  have hJ_orth : ∀ t ∈ Icc (0 : ℝ) s,
      inner ℝ (variationField I F t) (curveVelocityWithin I (F 0) (Icc 0 s) t) = 0 := by
    have haff_s := hJ_jacobi_Icc.inner_curveVelocityWithin_eq isPreconnected_Icc
      (left_mem_Icc.mpr hs_pos.le) (right_mem_Icc.mpr hs_pos.le)
    rw [hJ0, inner_zero_left, zero_add, sub_zero, hJ_orth_s] at haff_s
    have hDJ0 : inner ℝ
        (alongCurveWithin (leviCivitaConnection I M) (F 0) (variationField I F) (Icc 0 s) 0)
        (curveVelocityWithin I (F 0) (Icc 0 s) 0) = 0 :=
      (mul_eq_zero.mp haff_s.symm).resolve_left hs_pos.ne'
    intro t ht
    rw [hJ_jacobi_Icc.inner_curveVelocityWithin_eq isPreconnected_Icc
        (left_mem_Icc.mpr hs_pos.le) ht, hJ0, inner_zero_left, hDJ0, mul_zero, add_zero]
  have hR_bound : ∀ t ∈ Ioo (0 : ℝ) s,
      inner ℝ ((leviCivitaConnection I M).curvatureTensor (F 0 t) (variationField I F t)
          (curveVelocityWithin I (F 0) (Icc 0 s) t)
          (curveVelocityWithin I (F 0) (Icc 0 s) t))
        (variationField I F t) ≤ b * ‖variationField I F t‖ ^ 2 := by
    intro t ht
    have hvel_eq : curveVelocityWithin I (F 0) (Icc 0 s) t = curveVelocity I (F 0) t :=
      curveVelocityWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)
    have hspeed : ‖curveVelocity I (F 0) t‖ = 1 := by
      have hgeod_t : t ∈ geodesicInterval I M p u := by
        rw [mem_geodesicInterval_iff_smul_mem_expDomain]
        have hmem : t • u ∈ Metric.ball (0 : TangentSpace I p) r := by
          rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos ht.1, hu_norm, mul_one]
          exact ht.2.trans hs_lt
        exact hU.subset_expDomain hmem
      have hF0_max : F 0 = maximalGeodesic I M p u :=
        hF0_eq.trans (funext fun τ ↦ riemannianExp_smul p u τ)
      rw [hF0_max, ← curveVelocityWithin_of_mem_nhds (isOpen_geodesicInterval.mem_nhds hgeod_t),
        norm_curveVelocityWithin_maximalGeodesic hgeod_t, hu_norm]
    have hKt : ∀ w : TangentSpace I (F 0 t),
        LinearIndependent ℝ ![w, curveVelocity I (F 0) t] →
        (leviCivitaConnection I M).sectionalCurvature (isMetricCompatible_leviCivitaConnection I)
          (F 0 t) w (curveVelocity I (F 0) t) ≤ b := by
      have hK_t := hK t ht
      have htr : ∀ (γ₁ : ℝ → M), γ₁ = (fun τ : ℝ ↦ riemannianExp I M p (τ • u)) →
          ∀ w : TangentSpace I (γ₁ t),
            LinearIndependent ℝ ![w, curveVelocity I γ₁ t] →
            (leviCivitaConnection I M).sectionalCurvature
              (isMetricCompatible_leviCivitaConnection I) (γ₁ t) w (curveVelocity I γ₁ t) ≤ b := by
        intro γ₁ hγ₁; subst hγ₁; exact hK_t
      exact htr (F 0) hF0_eq
    have hnum := ((leviCivitaConnection I M).forall_sectionalCurvature_le_fixed_iff
      (isMetricCompatible_leviCivitaConnection I) (F 0 t) (curveVelocity I (F 0) t) b).mp
      hKt (variationField I F t)
    have hdet : (Matrix.gram ℝ ![variationField I F t, curveVelocity I (F 0) t]).det =
        ‖variationField I F t‖ ^ 2 := by
      rw [Matrix.real_det_gram_fin_two, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
        hspeed, one_pow, mul_one, ← hvel_eq, hJ_orth t (Ioo_subset_Icc_self ht),
        zero_pow two_ne_zero, sub_zero]
    rw [hvel_eq, ← hdet]
    exact hnum
  have hcomp := hJ_jacobi_Icc.curvatureCotangent_mul_norm_sq_le_inner_alongCurveWithin_self
    hs_pos.le Subset.rfl hJ0 (by simpa only [sub_zero] using hdom) hR_bound
  have hnorm_Js : ‖variationField I F s‖ = ‖X‖ := by
    have hcast_norm : ∀ (q : M) (hq : q = z) (w : TangentSpace I q),
        ‖w‖ = ‖(hq ▸ w : TangentSpace I z)‖ := by
      intro q hq w; subst hq; rfl
    rw [hcast_norm (F 0 s) hFs0 (variationField I F s), hJs]
  rw [sub_zero, hnorm_Js, ← hidx_eq, ← hhess_eq_idx] at hcomp
  exact hcomp

/-- **Hessian Comparison Theorem (all tangent directions).** Under the hypotheses of
`hessian_dist_ge_curvatureCotangent_of_inner_eq_zero`, for every tangent vector
`v : TangentSpace I z`,
`curvatureCotangent b (dist p z) * (‖v‖ ^ 2 - ⟪mgradient I (dist p) z, v⟫ ^ 2)` is bounded above
by `hessian I (dist p) z v v`. -/
theorem hessian_dist_ge_curvatureCotangent_sub_sq {p z : M} {r b : ℝ}
    (hU : IsNormalDomain I M p (Metric.ball 0 r)) (hz : z ∈ Metric.ball p r) (hnez : z ≠ p)
    (hdom : 0 < b → dist p z < Real.pi / Real.sqrt b)
    (hK : let v := riemannianLog I M p (Metric.ball 0 r) z
      let u := ‖v‖⁻¹ • v
      ∀ t ∈ Ioo (0 : ℝ) (dist p z),
        ∀ w : TangentSpace I (riemannianExp I M p (t • u)),
          LinearIndependent ℝ ![w, curveVelocity I (fun τ : ℝ ↦ riemannianExp I M p (τ • u)) t] →
          (leviCivitaConnection I M).sectionalCurvature (isMetricCompatible_leviCivitaConnection I)
            (riemannianExp I M p (t • u)) w
            (curveVelocity I (fun τ : ℝ ↦ riemannianExp I M p (τ • u)) t) ≤ b)
    (v : TangentSpace I z) :
    curvatureCotangent b (dist p z) * (‖v‖ ^ 2 - (inner ℝ (mgradient I (dist p) z) v) ^ 2) ≤
      hessian I (dist p) z v v := by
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
  exact hessian_dist_ge_curvatureCotangent_of_inner_eq_zero hU hz hnez hdom hK hX_orth

end HessianComparison

/-! ### 3. Smooth radial comparison potential on a normal ball -/

section SmoothRadialPotential

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

variable (I M) in
/-- **Smooth radial comparison potential on a normal ball.** Defined via the analytic quadratic
potential `radialDistancePotentialQuadratic b` applied to the squared norm of the Riemannian
logarithm `‖log_p q‖ ^ 2`. On `Metric.ball p r`, this equals `radialDistancePotential b (dist p q)`
and is `C^∞` throughout the entire ball, including at the center `p`. -/
def radialPotentialOnNormalBall (b : ℝ) (p : M) (r : ℝ) (q : M) : ℝ :=
  radialDistancePotentialQuadratic b (‖riemannianLog I M p (Metric.ball 0 r) q‖ ^ 2)

/-- Unfolding identity for `radialPotentialOnNormalBall`. -/
theorem radialPotentialOnNormalBall_def (b : ℝ) (p : M) (r : ℝ) (q : M) :
    radialPotentialOnNormalBall I M b p r q =
      radialDistancePotentialQuadratic b (‖riemannianLog I M p (Metric.ball 0 r) q‖ ^ 2) := by
  rfl

/-- The smooth radial comparison potential is `C^∞` on the normal neighborhood
`exp_p '' Metric.ball 0 r`, including at the center `p`. -/
theorem contMDiffOn_radialPotentialOnNormalBall_image {b r : ℝ} {p : M}
    (hU : IsNormalDomain I M p (Metric.ball 0 r)) :
    ContMDiffOn I 𝓘(ℝ) ∞ (radialPotentialOnNormalBall I M b p r)
      (riemannianExp I M p '' Metric.ball 0 r) := by
  have hsq : ContMDiffOn I 𝓘(ℝ) ∞
      (fun q ↦ ‖riemannianLog I M p (Metric.ball 0 r) q‖ ^ 2)
      (riemannianExp I M p '' Metric.ball 0 r) :=
    (contDiff_norm_sq ℝ).contMDiff.comp_contMDiffOn hU.contMDiffOn_riemannianLog
  exact (contDiff_radialDistancePotentialQuadratic b).contMDiff.comp_contMDiffOn hsq

/-- Helper: first derivative of `radialDistancePotentialQuadratic b` at `0` equals
`radialDistancePotentialSecondDeriv b 0 / 2`. -/
private theorem deriv_radialDistancePotentialQuadratic_zero (b : ℝ) :
    deriv (radialDistancePotentialQuadratic b) 0 =
      radialDistancePotentialSecondDeriv b 0 / 2 := by
  have hq : ContDiff ℝ ∞ (radialDistancePotentialQuadratic b) :=
    contDiff_radialDistancePotentialQuadratic b
  have hcomp_eq : (fun t : ℝ ↦ radialDistancePotentialQuadratic b (t ^ 2)) =
      radialDistancePotential b :=
    funext fun t ↦ (radialDistancePotential_eq_quadratic_sq b t).symm
  have hd1 : ∀ t : ℝ, deriv (radialDistancePotential b) t =
      deriv (radialDistancePotentialQuadratic b) (t ^ 2) * (2 * t) := fun t ↦ by
    rw [← hcomp_eq]
    have h1 : HasDerivAt (radialDistancePotentialQuadratic b)
        (deriv (radialDistancePotentialQuadratic b) (t ^ 2)) (t ^ 2) :=
      ((hq.differentiable (by simp)) (t ^ 2)).hasDerivAt
    have h2 : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
      simpa using hasDerivAt_pow 2 t
    exact (HasDerivAt.comp (h₂ := radialDistancePotentialQuadratic b) (h := fun s : ℝ ↦ s ^ 2)
      t h1 h2).deriv
  have hprod_deriv : HasDerivAt
      (fun t : ℝ ↦ deriv (radialDistancePotentialQuadratic b) (t ^ 2) * (2 * t))
      (deriv (radialDistancePotentialQuadratic b) 0 * 2) 0 := by
    have hq' : Differentiable ℝ (deriv (radialDistancePotentialQuadratic b)) :=
      (hq.of_le (by simp)).differentiable_deriv_two
    have hf : HasDerivAt (fun t : ℝ ↦ deriv (radialDistancePotentialQuadratic b) (t ^ 2))
        (deriv (deriv (radialDistancePotentialQuadratic b)) ((0 : ℝ) ^ 2) * (2 * 0)) 0 := by
      have h1 := (hq' ((0 : ℝ) ^ 2)).hasDerivAt
      have h2 : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * (0 : ℝ)) 0 := by
        simpa using hasDerivAt_pow 2 (0 : ℝ)
      exact HasDerivAt.comp (h₂ := deriv (radialDistancePotentialQuadratic b))
        (h := fun s : ℝ ↦ s ^ 2) 0 h1 h2
    have hg : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 0 := by
      simpa using (hasDerivAt_id' (0 : ℝ)).const_mul (2 : ℝ)
    convert hf.mul hg using 1
    simp [zero_pow two_ne_zero]
  have hsecond : HasDerivAt (deriv (radialDistancePotential b))
      (radialDistancePotentialSecondDeriv b 0) 0 := by
    have hfun : deriv (radialDistancePotential b) = radialDistancePotentialDeriv b :=
      funext (deriv_radialDistancePotential b)
    rw [hfun]
    exact hasDerivAt_radialDistancePotentialDeriv b 0
  have heq : deriv (radialDistancePotentialQuadratic b) 0 * 2 =
      radialDistancePotentialSecondDeriv b 0 :=
    hprod_deriv.unique (by rwa [show (fun t : ℝ ↦ deriv (radialDistancePotentialQuadratic b) (t ^ 2)
      * (2 * t)) = deriv (radialDistancePotential b) from funext fun t ↦ (hd1 t).symm])
  linarith

/-- Helper: local equality of `hessian` for two functions that agree on a neighborhood of `q`
with `f` being `C²` at `q`. -/
private theorem hessian_eq_of_eventuallyEq {f g : M → ℝ} {q : M}
    (hf : ContMDiffAt I 𝓘(ℝ) 2 f q) (hfg : f =ᶠ[𝓝 q] g) (v w : TangentSpace I q) :
    hessian I f q v w = hessian I g q v w := by
  let _ : IsManifold I (1 + 1) M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hGf : MDiffAt (T% (mgradient I f)) q :=
    (contMDiffAt_mgradient (n := 1) (by simpa only [one_add_one_eq_two] using hf)).mdifferentiableAt
      one_ne_zero
  rw [← I.hessianForm_apply, ← I.hessianForm_apply, I.hessianForm_congr_of_eventuallyEq hGf hfg]

variable [I.Boundaryless]

/-- At the center `p` of a normal ball, `radialPotentialOnNormalBall` equals `φ_b(0)`. -/
@[simp]
theorem radialPotentialOnNormalBall_self {b r : ℝ} {p : M}
    (hU : IsNormalDomain I M p (Metric.ball 0 r)) :
    radialPotentialOnNormalBall I M b p r p = radialDistancePotential b 0 := by
  rw [radialPotentialOnNormalBall_def, hU.riemannianLog_self, norm_zero,
    radialDistancePotential_eq_quadratic_sq]

/-- At the center `p` of a normal ball, the Riemannian gradient of `radialPotentialOnNormalBall`
vanishes. -/
theorem mgradient_radialPotentialOnNormalBall_self {b r : ℝ} {p : M}
    (hU : IsNormalDomain I M p (Metric.ball 0 r)) :
    mgradient I (radialPotentialOnNormalBall I M b p r) p = 0 := by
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
  have hq_diff : DifferentiableAt ℝ (radialDistancePotentialQuadratic b) (g p) :=
    ((contDiff_radialDistancePotentialQuadratic b).differentiable (by simp)) _
  change mgradient I (radialDistancePotentialQuadratic b ∘ g) p = 0
  rw [mgradient_comp_deriv (f := g) hq_diff hsq_mdiff, hsq_grad, smul_zero]

/-- At the center `p` of a normal ball, the Riemannian Hessian of `radialPotentialOnNormalBall`
is `radialDistancePotentialSecondDeriv b 0 * ‖v‖ ^ 2` on the diagonal. -/
theorem hessian_radialPotentialOnNormalBall_self {b r : ℝ} {p : M}
    (hU : IsNormalDomain I M p (Metric.ball 0 r)) (v : TangentSpace I p) :
    hessian I (radialPotentialOnNormalBall I M b p r) p v v =
      radialDistancePotentialSecondDeriv b 0 * ‖v‖ ^ 2 := by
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
  have hq_c2 : ContDiffAt ℝ 2 (radialDistancePotentialQuadratic b) (g p) :=
    ((contDiff_radialDistancePotentialQuadratic b).of_le (by simp)).contDiffAt
  have hmvf_log : mvfderiv I (riemannianLog I M p (Metric.ball 0 r)) p v = v := by
    have hcomp := DFunLike.congr_fun
      (hU.mfderiv_riemannianLog_comp_mfderiv_riemannianExp hU.zero_mem) v
    change (mfderiv I 𝓘(ℝ, TangentSpace I p) (riemannianLog I M p (Metric.ball 0 r))
        (riemannianExp I M p 0))
        ((mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) 0) v) = v at hcomp
    have htr : ∀ q : M, q = p →
        (mfderiv I 𝓘(ℝ, TangentSpace I p) (riemannianLog I M p (Metric.ball 0 r)) q)
          (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) 0 v) = v →
        mvfderiv I (riemannianLog I M p (Metric.ball 0 r)) p v = v := by
      intro q hq h
      subst hq
      rw [mfderiv_riemannianExp_apply_zero _ v] at h
      exact h
    exact htr (riemannianExp I M p 0) (riemannianExp_zero p) hcomp
  have hmvf_sq : mvfderiv I g p v = 0 := by
    simpa only [g, Function.comp_def, fderiv_norm_sq_apply, hU.riemannianLog_self, map_zero,
      smul_zero, zero_apply] using
      mvfderiv_comp_apply_of_differentiableAt (φ := fun z : TangentSpace I p ↦ ‖z‖ ^ 2)
        ((contDiff_norm_sq ℝ (n := 2)).differentiable two_ne_zero).differentiableAt
        (hlog_c2.mdifferentiableAt two_ne_zero) v
  have hhess_sq : hessian I g p v v = 2 * ‖v‖ ^ 2 := by
    rw [hessian_norm_sq_comp_of_eq_zero hlog_c2 BoundarylessManifold.isInteriorPoint
        hU.riemannianLog_self v v, hmvf_log, real_inner_self_eq_norm_sq]
  change hessian I (radialDistancePotentialQuadratic b ∘ g) p v v = _
  rw [hessian_comp (I := I) (f := g) hq_c2 hsq_c2 v v, hmvf_sq, mul_zero, add_zero]
  have hgp : g p = 0 := by simp [g, hU.riemannianLog_self]
  rw [hgp, deriv_radialDistancePotentialQuadratic_zero, hhess_sq]
  ring

variable [IsRiemannianManifold I M]

/-- On the entire metric ball `Metric.ball p r`, `radialPotentialOnNormalBall` agrees pointwise
with `radialDistancePotential b (dist p q)`. -/
theorem radialPotentialOnNormalBall_eq_radialDistancePotential {b r : ℝ} {p q : M}
    (hU : IsNormalDomain I M p (Metric.ball 0 r)) (hq : q ∈ Metric.ball p r) :
    radialPotentialOnNormalBall I M b p r q = radialDistancePotential b (dist p q) := by
  rw [radialPotentialOnNormalBall_def, norm_riemannianLog_eq_dist hU hq,
    ← radialDistancePotential_eq_quadratic_sq]

/-- The radial comparison potential `radialPotentialOnNormalBall I M b p r` is `C^∞` on the
entire metric ball `Metric.ball p r`, including at the center `p`. -/
theorem contMDiffOn_radialPotentialOnNormalBall {b r : ℝ} {p : M}
    (hU : IsNormalDomain I M p (Metric.ball 0 r)) :
    ContMDiffOn I 𝓘(ℝ) ∞ (radialPotentialOnNormalBall I M b p r) (Metric.ball p r) :=
  (contMDiffOn_radialPotentialOnNormalBall_image hU).mono
    fun _ hq ↦ mem_image_riemannianExp_ball_of_mem_ball hU hq

/-- Away from the center `p` in a normal ball `Metric.ball p r`, the gradient of
`radialPotentialOnNormalBall` is `φ_b'(dist p q) • mgradient I (dist p) q`. -/
theorem mgradient_radialPotentialOnNormalBall_of_ne {b r : ℝ} {p q : M}
    (hU : IsNormalDomain I M p (Metric.ball 0 r)) (hq : q ∈ Metric.ball p r) (hne : q ≠ p) :
    mgradient I (radialPotentialOnNormalBall I M b p r) q =
      radialDistancePotentialDeriv b (dist p q) • mgradient I (dist p) q := by
  let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  have hev : radialPotentialOnNormalBall I M b p r =ᶠ[𝓝 q]
      radialDistancePotential b ∘ dist p := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hq] with x hx
    exact radialPotentialOnNormalBall_eq_radialDistancePotential hU hx
  have hdist_mdiff : MDifferentiableAt I 𝓘(ℝ) (dist p) q :=
    (contMDiffAt_dist_of_mem_ball_ne hU hq hne).mdifferentiableAt (by simp)
  have hgrad_eq : mgradient I (radialPotentialOnNormalBall I M b p r) q =
      mgradient I (radialDistancePotential b ∘ dist p) q := by
    refine ext_inner_right ℝ fun v ↦ ?_
    rw [inner_mgradient, inner_mgradient, hev.mvfderiv_eq]
  rw [hgrad_eq, mgradient_comp_hasDerivAt (hasDerivAt_radialDistancePotential b (dist p q))
    hdist_mdiff]

/-- Throughout a normal ball `Metric.ball p r` with `InRadialComparisonDomain b r` (including at
`q = p`), the norm of the gradient of `radialPotentialOnNormalBall` equals `φ_b'(dist p q)`. -/
theorem norm_mgradient_radialPotentialOnNormalBall {b r : ℝ} {p q : M}
    (hU : IsNormalDomain I M p (Metric.ball 0 r)) (hr : InRadialComparisonDomain b r)
    (hq : q ∈ Metric.ball p r) :
    ‖mgradient I (radialPotentialOnNormalBall I M b p r) q‖ =
      radialDistancePotentialDeriv b (dist p q) := by
  rcases eq_or_ne q p with rfl | hne
  · rw [mgradient_radialPotentialOnNormalBall_self hU, norm_zero, dist_self,
      radialDistancePotentialDeriv_zero_right]
  · have hpos : 0 < dist p q := dist_pos.mpr hne.symm
    have hlt : dist p q < r := by simpa only [dist_comm] using Metric.mem_ball.mp hq
    have hdom : InRadialComparisonDomain b (dist p q) := hr.mono_right hpos hlt.le
    rw [mgradient_radialPotentialOnNormalBall_of_ne hU hq hne, norm_smul, Real.norm_eq_abs,
      abs_of_pos (radialDistancePotentialDeriv_pos hdom), norm_mgradient_dist_eq_one hU hq hne,
      mul_one]

/-- **Unified Hessian Comparison for the smooth radial comparison potential (all points of the
normal ball, including the center `p`).** Suppose `Metric.ball 0 r` is a normal domain at `p` with
`InRadialComparisonDomain b r`, and every radial sectional curvature along every unit-speed radial
geodesic inside `Metric.ball p r` is bounded above by `b`. Then for every `q ∈ Metric.ball p r`
(including `q = p`) and every `v : TangentSpace I q`,
`φ_b''(dist p q) * ‖v‖ ^ 2 ≤ hessian I (radialPotentialOnNormalBall I M b p r) q v v`. -/
theorem hessian_radialPotentialOnNormalBall_ge {b r : ℝ} {p q : M}
    (hU : IsNormalDomain I M p (Metric.ball 0 r)) (hr : InRadialComparisonDomain b r)
    (hK : ∀ u : TangentSpace I p, ‖u‖ = 1 → ∀ t ∈ Ioo (0 : ℝ) r,
      ∀ w : TangentSpace I (riemannianExp I M p (t • u)),
        LinearIndependent ℝ ![w, curveVelocity I (fun τ : ℝ ↦ riemannianExp I M p (τ • u)) t] →
        (leviCivitaConnection I M).sectionalCurvature (isMetricCompatible_leviCivitaConnection I)
          (riemannianExp I M p (t • u)) w
          (curveVelocity I (fun τ : ℝ ↦ riemannianExp I M p (τ • u)) t) ≤ b)
    (hq : q ∈ Metric.ball p r) (v : TangentSpace I q) :
    radialDistancePotentialSecondDeriv b (dist p q) * ‖v‖ ^ 2 ≤
      hessian I (radialPotentialOnNormalBall I M b p r) q v v := by
  rcases eq_or_ne q p with rfl | hne
  · rw [dist_self, hessian_radialPotentialOnNormalBall_self hU v]
  · let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
    let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
      IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
    have hpos : 0 < dist p q := dist_pos.mpr hne.symm
    have hlt : dist p q < r := by simpa only [dist_comm] using Metric.mem_ball.mp hq
    have hdom_q : InRadialComparisonDomain b (dist p q) := hr.mono_right hpos hlt.le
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
    have hK_q : let w₀ := riemannianLog I M p (Metric.ball 0 r) q
        let u := ‖w₀‖⁻¹ • w₀
        ∀ t ∈ Ioo (0 : ℝ) (dist p q),
          ∀ w : TangentSpace I (riemannianExp I M p (t • u)),
            LinearIndependent ℝ
              ![w, curveVelocity I (fun τ : ℝ ↦ riemannianExp I M p (τ • u)) t] →
            (leviCivitaConnection I M).sectionalCurvature
              (isMetricCompatible_leviCivitaConnection I) (riemannianExp I M p (t • u)) w
              (curveVelocity I (fun τ : ℝ ↦ riemannianExp I M p (τ • u)) t) ≤ b := by
      intro w₀ u t ht w hli
      have hw0_norm : ‖w₀‖ = dist p q := norm_riemannianLog_eq_dist hU hq
      have hu1 : ‖u‖ = 1 := by
        dsimp only [u]
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, hw0_norm, inv_mul_cancel₀ hpos.ne']
      exact hK u hu1 t ⟨ht.1, ht.2.trans hlt⟩ w hli
    have hcomp_dist := hessian_dist_ge_curvatureCotangent_sub_sq hU hq hne
      hdom_q.lt_pi_div_sqrt_of_pos hK_q v
    have hderiv_pos : 0 < radialDistancePotentialDeriv b (dist p q) :=
      radialDistancePotentialDeriv_pos hdom_q
    have hmul := mul_le_mul_of_nonneg_left hcomp_dist hderiv_pos.le
    have hode := radialDistancePotentialSecondDeriv_eq_deriv_mul_curvatureCotangent hdom_q
    nlinarith [hmul, hode]

/-- **Off-center Hessian Comparison for `radialPotentialOnNormalBall` in `φ_b' C_b` form.**
For `q ∈ Metric.ball p r` with `q ≠ p` under `InRadialComparisonDomain b r` and radial curvature
`≤ b`, `φ_b'(dist p q) * C_b(dist p q) * ‖v‖ ^ 2` is bounded above by
`hessian I (radialPotentialOnNormalBall I M b p r) q v v`. -/
theorem hessian_radialPotentialOnNormalBall_ge_of_ne {b r : ℝ} {p q : M}
    (hU : IsNormalDomain I M p (Metric.ball 0 r)) (hr : InRadialComparisonDomain b r)
    (hK : ∀ u : TangentSpace I p, ‖u‖ = 1 → ∀ t ∈ Ioo (0 : ℝ) r,
      ∀ w : TangentSpace I (riemannianExp I M p (t • u)),
        LinearIndependent ℝ ![w, curveVelocity I (fun τ : ℝ ↦ riemannianExp I M p (τ • u)) t] →
        (leviCivitaConnection I M).sectionalCurvature (isMetricCompatible_leviCivitaConnection I)
          (riemannianExp I M p (t • u)) w
          (curveVelocity I (fun τ : ℝ ↦ riemannianExp I M p (τ • u)) t) ≤ b)
    (hq : q ∈ Metric.ball p r) (hne : q ≠ p) (v : TangentSpace I q) :
    radialDistancePotentialDeriv b (dist p q) * curvatureCotangent b (dist p q) * ‖v‖ ^ 2 ≤
      hessian I (radialPotentialOnNormalBall I M b p r) q v v := by
  have hpos : 0 < dist p q := dist_pos.mpr hne.symm
  have hlt : dist p q < r := by simpa only [dist_comm] using Metric.mem_ball.mp hq
  rw [← radialDistancePotentialSecondDeriv_eq_deriv_mul_curvatureCotangent
    (hr.mono_right hpos hlt.le)]
  exact hessian_radialPotentialOnNormalBall_ge hU hr hK hq v

end SmoothRadialPotential

/-! ### 4. Concrete `[Nontrivial]` witnesses -/

section Witnesses

/-- **Flat witness on `EuclideanSpace ℝ (Fin 2)` (`b = 0`).** On `Metric.ball 0 r` (`0 < r`),
`radialPotentialOnNormalBall` equals `‖q‖ ^ 2`. -/
theorem radialPotentialOnNormalBall_euclideanSpace_eq {r : ℝ} {q : EuclideanSpace ℝ (Fin 2)}
    (hq : q ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r) :
    radialPotentialOnNormalBall 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))
      0 0 r q = ‖q‖ ^ 2 := by
  have hr : 0 < r := dist_nonneg.trans_lt (Metric.mem_ball.mp hq)
  have hU := isNormalDomain_ball_model_space (F := EuclideanSpace ℝ (Fin 2)) 0 hr
  rw [radialPotentialOnNormalBall_eq_radialDistancePotential hU hq,
    radialDistancePotential_zero_left, dist_zero_left]

/-- **Flat Hessian witness on `EuclideanSpace ℝ (Fin 2)` (`b = 0`).** For every
`q ∈ Metric.ball 0 r` and `v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) q`, the Hessian of
`radialPotentialOnNormalBall` equals `2 * ‖v‖ ^ 2` (attaining equality in
`hessian_radialPotentialOnNormalBall_ge`). -/
theorem hessian_radialPotentialOnNormalBall_euclideanSpace_eq {r : ℝ}
    {q : EuclideanSpace ℝ (Fin 2)} (hq : q ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r)
    (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) q) :
    hessian 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (radialPotentialOnNormalBall 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))
        0 0 r) q v v = 2 * ‖v‖ ^ 2 := by
  have hr : 0 < r := dist_nonneg.trans_lt (Metric.mem_ball.mp hq)
  have hU := isNormalDomain_ball_model_space (F := EuclideanSpace ℝ (Fin 2)) 0 hr
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ‖x‖ ^ 2
  have hf_c2 : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ) 2 f q :=
    (contDiff_norm_sq ℝ).contDiffAt.contMDiffAt
  have hpot_c2 : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ) 2
      (radialPotentialOnNormalBall 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))
        0 0 r) q :=
    ((contMDiffOn_radialPotentialOnNormalBall hU).contMDiffAt
      (Metric.isOpen_ball.mem_nhds hq)).of_le (by simp)
  have hev : radialPotentialOnNormalBall 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))
      0 0 r =ᶠ[𝓝 q] f := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hq] with x hx
    exact radialPotentialOnNormalBall_euclideanSpace_eq hx
  rw [hessian_eq_of_eventuallyEq hpot_c2 hev v v]
  let η : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ q + t • NormedSpace.fromTangentSpace q v
  have hη_geo : IsGeodesicCurveOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) η univ :=
    (isGeodesicCurveOnFrom_add_smul q (NormedSpace.fromTangentSpace q v)).isGeodesicCurveOn
  have hη0 : η 0 = q := by simp [η]
  have hη_vel0 : (hη0 ▸ curveVelocity 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) η 0 :
      TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) q) = v := by
    have hvel := (isGeodesicCurveOnFrom_add_smul q (NormedSpace.fromTangentSpace q v)).velocity_heq
    rw [curveVelocityWithin_univ] at hvel
    have hcast : ∀ (x : EuclideanSpace ℝ (Fin 2)) (hx : x = q)
        (w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x),
        HEq (hx ▸ w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) q) w := by
      intro x hx w; subst hx; rfl
    exact eq_of_heq ((hcast (η 0) hη0 _).trans hvel)
  have h1 := hasDerivAt_deriv_comp_geodesicOn_eq_hessian hf_c2 Filter.univ_mem hη_geo hη0
  rw [hη_vel0] at h1
  have hnorm_v : ‖NormedSpace.fromTangentSpace q v‖ = ‖v‖ :=
    (norm_tangentSpace_vectorSpace (x := q) (v := v)).symm
  have hcomp : f ∘ η = fun t : ℝ ↦ ‖q‖ ^ 2 + 2 * inner ℝ q (NormedSpace.fromTangentSpace q v) * t +
      ‖v‖ ^ 2 * t ^ 2 := by
    funext t
    dsimp only [Function.comp_apply, f, η]
    rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_right,
      hnorm_v]
    ring
  have hd1 : deriv (f ∘ η) = fun t : ℝ ↦
      2 * inner ℝ q (NormedSpace.fromTangentSpace q v) + 2 * ‖v‖ ^ 2 * t := by
    rw [hcomp]
    funext t
    set c : ℝ := 2 * inner ℝ q (NormedSpace.fromTangentSpace q v)
    have hlin : HasDerivAt (fun s : ℝ ↦ c * s) c t := by
      simpa using (hasDerivAt_id' t).const_mul c
    have hquad : HasDerivAt (fun s : ℝ ↦ ‖v‖ ^ 2 * s ^ 2) (2 * ‖v‖ ^ 2 * t) t := by
      convert (hasDerivAt_pow 2 t).const_mul (‖v‖ ^ 2) using 1
      ring
    have h : HasDerivAt (fun s : ℝ ↦ ‖q‖ ^ 2 + c * s + ‖v‖ ^ 2 * s ^ 2)
        (c + 2 * ‖v‖ ^ 2 * t) t := by
      convert ((hasDerivAt_const t (‖q‖ ^ 2)).add hlin).add hquad using 1
      ring
    exact h.deriv
  have hd2 : HasDerivAt (deriv (f ∘ η)) (2 * ‖v‖ ^ 2) 0 := by
    rw [hd1]
    set c : ℝ := 2 * inner ℝ q (NormedSpace.fromTangentSpace q v)
    convert (hasDerivAt_const (0 : ℝ) c).add
      ((hasDerivAt_id' (0 : ℝ)).const_mul (2 * ‖v‖ ^ 2)) using 1
    ring
  exact h1.unique hd2

/-- **Equality witness in Hessian comparison on `EuclideanSpace ℝ (Fin 2)` (`b = 0`).** At the
unit point `e₀ = EuclideanSpace.single 0 1` in `Metric.ball 0 2`, for the orthogonal tangent vector
`e₁ = EuclideanSpace.single 1 1`, `hessian (dist 0)` attains exact equality with
`curvatureCotangent 0 (dist 0 e₀) * ‖e₁‖ ^ 2 = 1`. -/
theorem hessian_dist_euclideanSpace_eq :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let e₁ : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) e₀ :=
      (NormedSpace.fromTangentSpace e₀).symm (EuclideanSpace.single 1 1)
    hessian 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (dist (0 : EuclideanSpace ℝ (Fin 2))) e₀ e₁ e₁ =
      curvatureCotangent 0 (dist (0 : EuclideanSpace ℝ (Fin 2)) e₀) * ‖e₁‖ ^ 2 ∧
      hessian 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (dist (0 : EuclideanSpace ℝ (Fin 2))) e₀ e₁ e₁ =
        1 := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) e₀ :=
    (NormedSpace.fromTangentSpace e₀).symm (EuclideanSpace.single 1 1)
  have he0_norm : ‖e₀‖ = 1 := by simp [e₀]
  have he1_norm : ‖e₁‖ = 1 := by
    rw [norm_tangentSpace_vectorSpace]
    change ‖(EuclideanSpace.single 1 (1 : ℝ) : EuclideanSpace ℝ (Fin 2))‖ = 1
    simp
  have hdist_e0 : dist (0 : EuclideanSpace ℝ (Fin 2)) e₀ = 1 := by
    rw [dist_zero_left, he0_norm]
  have he0_mem : e₀ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 2 := by
    rw [Metric.mem_ball, dist_comm, hdist_e0]; norm_num
  have he0_ne : e₀ ≠ 0 := by
    intro h; rw [h, norm_zero] at he0_norm; exact zero_ne_one he0_norm
  have hU := isNormalDomain_ball_model_space (F := EuclideanSpace ℝ (Fin 2)) 0
    (by norm_num : (0 : ℝ) < 2)
  have hdist_c2 : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ) 2
      (dist (0 : EuclideanSpace ℝ (Fin 2))) e₀ :=
    (contMDiffAt_dist_of_mem_ball_ne hU he0_mem he0_ne).of_le (by simp)
  have hinner01 :
      inner ℝ e₀ (EuclideanSpace.single 1 (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) = 0 := by
    simp [e₀, EuclideanSpace.inner_single_left]
  have hgrad_orth : inner ℝ (mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (dist (0 : EuclideanSpace ℝ (Fin 2))) e₀) e₁ = 0 := by
    let v₀ : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (0 : EuclideanSpace ℝ (Fin 2)) :=
      (NormedSpace.fromTangentSpace (0 : EuclideanSpace ℝ (Fin 2))).symm e₀
    have hv0_norm : ‖v₀‖ = 1 := by
      rw [norm_tangentSpace_vectorSpace]
      simpa [v₀] using he0_norm
    have hv0_mem : v₀ ∈ Metric.ball
        (0 : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (0 : EuclideanSpace ℝ (Fin 2))) 2 := by
      rw [mem_ball_zero_iff, hv0_norm]; norm_num
    have hv0_ne : v₀ ≠ 0 := by
      intro h; rw [h, norm_zero] at hv0_norm; exact zero_ne_one hv0_norm
    have hexp_v0 : riemannianExp 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) 0 v₀ =
        e₀ := by
      simp [v₀, riemannianExp_model_space]
    have hgrad_exp := mgradient_dist_riemannianExp hU hv0_mem hv0_ne
    have hgrad_val : NormedSpace.fromTangentSpace e₀
        (mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
          (dist (0 : EuclideanSpace ℝ (Fin 2))) e₀) = e₀ := by
      have htr : ∀ (q : EuclideanSpace ℝ (Fin 2)),
          riemannianExp 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) 0 v₀ = q →
          NormedSpace.fromTangentSpace q
            (mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
              (dist (0 : EuclideanSpace ℝ (Fin 2))) q) = e₀ := by
        intro q hq
        subst hq
        rw [hgrad_exp, mfderiv_riemannianExp_apply_model_space, hv0_norm, inv_one, one_smul]
        exact (NormedSpace.fromTangentSpace (0 : EuclideanSpace ℝ (Fin 2))).apply_symm_apply e₀
      exact htr e₀ hexp_v0
    rw [inner_tangentSpace_vectorSpace, hgrad_val]
    exact hinner01
  have hsq_eq : hessian 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ (dist 0 x) ^ 2) e₀ e₁ e₁ = 2 := by
    have hev : (fun x : EuclideanSpace ℝ (Fin 2) ↦ (dist 0 x) ^ 2) =ᶠ[𝓝 e₀]
        radialPotentialOnNormalBall 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))
          0 0 2 := by
      filter_upwards [Metric.isOpen_ball.mem_nhds he0_mem] with x hx
      rw [radialPotentialOnNormalBall_euclideanSpace_eq hx, dist_zero_left]
    rw [hessian_eq_of_eventuallyEq (hdist_c2.pow 2) hev e₁ e₁,
      hessian_radialPotentialOnNormalBall_euclideanSpace_eq he0_mem e₁, he1_norm]
    norm_num
  have hhess_one : hessian 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (dist (0 : EuclideanSpace ℝ (Fin 2))) e₀ e₁ e₁ = 1 := by
    have hsq := hessian_sq hdist_c2 e₁ e₁
    rw [hsq_eq, ← inner_mgradient, hgrad_orth, hdist_e0] at hsq
    linarith
  refine ⟨?_, hhess_one⟩
  rw [hhess_one, hdist_e0, curvatureCotangent_zero_left, he1_norm]
  norm_num

/-- **Sharpness / negative witness for the curvature bound hypothesis.** In flat
`EuclideanSpace ℝ (Fin 2)` (sectional curvature `0`), the Hessian comparison lower bound with a
strictly smaller curvature parameter `b = -1` fails: `curvatureCotangent (-1) 1 = coth 1 > 1`,
whereas `hessian (dist 0) e₀ e₁ e₁ = 1`. -/
theorem not_hessian_dist_ge_curvatureCotangent_of_greater_curvature :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let e₁ : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) e₀ :=
      (NormedSpace.fromTangentSpace e₀).symm (EuclideanSpace.single 1 1)
    ¬ (curvatureCotangent (-1) (dist (0 : EuclideanSpace ℝ (Fin 2)) e₀) * ‖e₁‖ ^ 2 ≤
        hessian 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (dist (0 : EuclideanSpace ℝ (Fin 2))) e₀ e₁ e₁) := by
  intro e₀ e₁ hle
  have h1 := hessian_dist_euclideanSpace_eq.2
  have he0_norm : ‖e₀‖ = 1 := by simp [e₀]
  have he1_norm : ‖e₁‖ = 1 := by
    rw [norm_tangentSpace_vectorSpace]
    change ‖(EuclideanSpace.single 1 (1 : ℝ) : EuclideanSpace ℝ (Fin 2))‖ = 1
    simp
  have hdist_e0 : dist (0 : EuclideanSpace ℝ (Fin 2)) e₀ = 1 := by
    rw [dist_zero_left, he0_norm]
  rw [h1, hdist_e0, he1_norm, one_pow, mul_one, curvatureCotangent_of_neg (by norm_num)] at hle
  simp only [neg_neg, Real.sqrt_one, one_mul] at hle
  have hsinh_pos : 0 < Real.sinh 1 := Real.sinh_pos_iff.mpr one_pos
  have hlt : Real.sinh 1 < Real.cosh 1 := by
    rw [Real.sinh_eq, Real.cosh_eq]
    have hexp : 0 < Real.exp (-1) := Real.exp_pos (-1)
    linarith
  have hgt : 1 < Real.cosh 1 / Real.sinh 1 := (one_lt_div hsinh_pos).mpr hlt
  linarith

end Witnesses

end TauCeti.Manifold
