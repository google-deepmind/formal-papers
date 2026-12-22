/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic

import PaperLib.Geometry.Riemannian.HessianComparison
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Calculus.DerivativeTest
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Euclidean
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Exponential.VariableBase
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.HopfRinow
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Length
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.Scalar

/-!
# First-Order Optimality and Lipschitz Regularity on Geodesically Convex Sets

This module develops fundamental first-order Riemannian calculus and variational optimality
results on geodesically convex subsets of Riemannian manifolds, proved under standard Lean
axioms:

1. The gradient identity `∇(dist(y, ·)^2)(x) = -2 log_x(y)` on mutually normal metric balls.
2. Quantitative Lipschitz regularity on a geodesically convex set from a uniform Riemannian
   gradient bound `‖∇f‖ ≤ δ`.
3. **Constrained Fréchet mean stationarity**: if `X` is a geodesically convex subset lying within
   a common normal radius `r`, data points `{y_i}_{i ∈ ι}` lie in `X`, and `y_bar ∈ X` minimizes
   `x ↦ ∑ i, dist(y_i, x)^2` over `X`, then `∑ i, log_{y_bar}(y_i) = 0`, even when `y_bar` lies
   on the topological boundary `∂X`.
4. Existence of constrained Fréchet means on nonempty closed bounded subsets of complete
   Riemannian manifolds via the Hopf–Rinow theorem.

## Main declarations
* `Riemannian.mgradient_dist_sq_eq_neg_two_smul_riemannianLog`:
  exact gradient of squared Riemannian distance on normal balls.
* `Riemannian.lipschitzOn_of_norm_mgradient_le`:
  a `C^1` function on a geodesically convex set with `‖∇f‖ ≤ δ` is `δ`-Lipschitz.
* `Riemannian.sum_riemannianLog_eq_zero_of_isMinOn_sum_dist_sq`:
  vanishing of the sum of Riemannian logarithms at any constrained Fréchet minimizer `y_bar ∈ X`
  (including boundary minimizers).
* `Riemannian.exists_isMinOn_sum_dist_sq_of_isClosed`:
  existence of a constrained Fréchet minimizer on any nonempty closed bounded subset of a
  complete Riemannian manifold.
* `Riemannian.frechetMean_boundary_witness_unitSquare`,
  `Riemannian.lipschitzOn_sin_cos_witness_euclideanSpace`:
  concrete non-degenerate witnesses on `EuclideanSpace ℝ (Fin 2)`, including a boundary Fréchet
  minimizer on the unit square `[0, 1]^2`.

## References

* Duc Toan Nguyen, César A. Uribe, *Intrinsic Decentralized Stochastic Riemannian Optimization
  on Manifolds with Bounded Sectional Curvature*, arXiv:2603.17096 (2026) (source licensed under
  CC BY 4.0).
-/

public noncomputable section

open Bundle Filter Manifold Metric Set TauCeti.Manifold Topology
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace Topology

namespace Riemannian

section CalculusHelpers

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- Two functions agreeing on a neighborhood of `x` have the same Riemannian gradient at `x`. -/
private theorem mgradient_eq_of_eventuallyEq {f g : M → ℝ} {x : M} (hfg : f =ᶠ[𝓝 x] g) :
    mgradient I f x = mgradient I g x := by
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [inner_mgradient, inner_mgradient, hfg.mvfderiv_eq]

/-- Chain rule along a differentiable curve: `(f ∘ γ)'(t) = ⟪mgradient I f (γ t), γ'(t)⟫`. -/
private theorem hasDerivAt_comp_curve {f : M → ℝ} {γ : ℝ → M} {t : ℝ}
    (hf : MDifferentiableAt I 𝓘(ℝ) f (γ t)) (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I γ t) :
    HasDerivAt (f ∘ γ) (inner ℝ (mgradient I f (γ t)) (curveVelocity I γ t)) t := by
  have hm := hasMFDerivAt_iff_hasFDerivAt.mp (hf.hasMFDerivAt.comp t hγ.hasMFDerivAt)
  refine hasDerivAt_iff_hasFDerivAt.mpr (hm.congr_fderiv ?_)
  refine ContinuousLinearMap.ext fun (a : ℝ) ↦ ?_
  have h1 : (mfderiv 𝓘(ℝ, ℝ) I γ t) (a : TangentSpace 𝓘(ℝ, ℝ) t) = a • curveVelocity I γ t := by
    calc (mfderiv 𝓘(ℝ, ℝ) I γ t) (a : TangentSpace 𝓘(ℝ, ℝ) t)
        = (mfderiv 𝓘(ℝ, ℝ) I γ t) (a • (1 : TangentSpace 𝓘(ℝ, ℝ) t)) :=
          congrArg (mfderiv 𝓘(ℝ, ℝ) I γ t) (mul_one a).symm
      _ = a • curveVelocity I γ t := by rw [map_smul, curveVelocity_apply]; rfl
  rw [inner_mgradient]
  change (mfderiv I 𝓘(ℝ) f (γ t)) ((mfderiv 𝓘(ℝ, ℝ) I γ t) (a : TangentSpace 𝓘(ℝ, ℝ) t)) =
    a • mvfderiv I f (γ t) (curveVelocity I γ t)
  rw [h1, map_smul]
  rfl

/-- Endpoint-transported chain rule along a curve with `γ t = p`. -/
private theorem hasDerivAt_comp_curve_of_eq {f : M → ℝ} {γ : ℝ → M} {t : ℝ} {p : M}
    (hp : γ t = p) (hf : MDifferentiableAt I 𝓘(ℝ) f p)
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I γ t) :
    HasDerivAt (f ∘ γ)
      (inner ℝ (mgradient I f p) (hp ▸ curveVelocity I γ t : TangentSpace I p)) t := by
  subst hp
  exact hasDerivAt_comp_curve hf hγ

end CalculusHelpers

/-! ### 1. Gradient of squared distance on normal balls -/

section DistSqGradient

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

/-- Squared distance from `y` is smooth at every point `x ∈ Metric.ball y r` of a normal ball. -/
private theorem contMDiffAt_dist_sq_of_mem_ball {x y : M} {r : ℝ}
    (hUy : IsNormalDomain I M y (Metric.ball 0 r)) (hx : x ∈ Metric.ball y r) :
    ContMDiffAt I 𝓘(ℝ) ∞ (fun q ↦ dist y q ^ 2) x := by
  have hpot := (contMDiffOn_radialPotentialOnNormalBall (b := 0) hUy).contMDiffAt
    (Metric.isOpen_ball.mem_nhds hx)
  refine hpot.congr_of_eventuallyEq ?_
  filter_upwards [Metric.isOpen_ball.mem_nhds hx] with q hq
  rw [radialPotentialOnNormalBall_eq_radialDistancePotential hUy hq,
    TauCeti.radialDistancePotential_zero_left]

/-- **Gradient of squared Riemannian distance on normal balls.** If `Metric.ball 0 r` is a normal
domain at both `y` and `x` and `x ∈ Metric.ball y r`, then the Riemannian gradient of
`q ↦ dist y q ^ 2` at `x` equals `-2 • log_x(y)`. -/
theorem mgradient_dist_sq_eq_neg_two_smul_riemannianLog {x y : M} {r : ℝ}
    (hUy : IsNormalDomain I M y (Metric.ball 0 r))
    (hUx : IsNormalDomain I M x (Metric.ball 0 r))
    (hx : x ∈ Metric.ball y r) :
    mgradient I (fun q ↦ dist y q ^ 2) x =
      (-2 : ℝ) • riemannianLog I M x (Metric.ball 0 r) y := by
  have hev : (fun q ↦ dist y q ^ 2) =ᶠ[𝓝 x] radialPotentialOnNormalBall I M 0 y r := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hx] with q hq
    rw [radialPotentialOnNormalBall_eq_radialDistancePotential hUy hq,
      TauCeti.radialDistancePotential_zero_left]
  rw [mgradient_eq_of_eventuallyEq hev]
  rcases eq_or_ne x y with rfl | hne
  · rw [mgradient_radialPotentialOnNormalBall_self hUy, hUx.riemannianLog_self, smul_zero]
  · rw [mgradient_radialPotentialOnNormalBall_of_ne hUy hx hne,
      TauCeti.radialDistancePotentialDeriv_zero_left]
    set s : ℝ := dist y x
    have hs_pos : 0 < s := dist_pos.mpr hne.symm
    have hs_lt : s < r := by simpa only [s, dist_comm] using Metric.mem_ball.mp hx
    set v : TangentSpace I y := riemannianLog I M y (Metric.ball 0 r) x
    have hx_img := mem_image_riemannianExp_ball_of_mem_ball hUy hx
    have hv_mem : v ∈ Metric.ball (0 : TangentSpace I y) r := riemannianLog_mem hx_img
    have hv_norm : ‖v‖ = s := norm_riemannianLog_eq_dist hUy hx
    set u : TangentSpace I y := ‖v‖⁻¹ • v
    have hu_norm : ‖u‖ = 1 := by
      dsimp only [u]
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, hv_norm, inv_mul_cancel₀ hs_pos.ne']
    have hsu : s • u = v := by
      dsimp only [u]
      rw [← hv_norm, smul_inv_smul₀ (hv_norm.symm ▸ hs_pos.ne')]
    have hexp_su : riemannianExp I M y (s • u) = x := by
      rw [hsu]
      exact riemannianExp_riemannianLog hx_img
    have hs_geod : s ∈ geodesicInterval I M y u := by
      rw [mem_geodesicInterval_iff_smul_mem_expDomain, hsu]
      exact hUy.subset_expDomain hv_mem
    have h0_geod : s + (-s) ∈ geodesicInterval I M y u := by
      rw [add_neg_cancel]
      exact zero_mem_geodesicInterval
    -- Time reversal of the radial unit-speed geodesic `t ↦ exp_y(t • u)` from `s` back to `0`.
    have hrev : ∀ (q : M) (_ : riemannianExp I M y (s • u) = q),
        riemannianExp I M q ((-s) • mgradient I (dist y) q) = y := by
      intro q hq
      subst hq
      have hadd := maximalGeodesic_add hs_geod h0_geod
      have hmax_eq : maximalGeodesic I M y u = fun t : ℝ ↦ riemannianExp I M y (t • u) :=
        funext fun t ↦ (riemannianExp_smul y u t).symm
      rw [add_neg_cancel, maximalGeodesic_zero,
        curveVelocityWithin_of_mem_nhds (isOpen_geodesicInterval.mem_nhds hs_geod),
        hmax_eq] at hadd
      rw [← mgradient_dist_eq_curveVelocity hUy hu_norm hs_pos hs_lt, ← riemannianExp_smul] at hadd
      exact hadd.symm
    have hexp_back : riemannianExp I M x ((-s) • mgradient I (dist y) x) = y := hrev x hexp_su
    have hback_mem : (-s) • mgradient I (dist y) x ∈ Metric.ball (0 : TangentSpace I x) r := by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hs_pos,
        norm_mgradient_dist_eq_one hUy hx hne, mul_one]
      exact hs_lt
    have hlog_eq : riemannianLog I M x (Metric.ball 0 r) y = (-s) • mgradient I (dist y) x := by
      have h := hUx.riemannianLog_riemannianExp hback_mem
      rwa [hexp_back] at h
    rw [hlog_eq, smul_smul]
    congr 1
    ring

end DistSqGradient

/-! ### 2. Lipschitz regularity on geodesically convex sets -/

section GeodesicLipschitz

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

/-- **Lipschitz regularity from a uniform gradient bound on a geodesically convex set.** Let
`X ⊆ M` be geodesically convex within a common normal radius `r`, so that every pair of points
`x, y ∈ X` satisfies `dist x y < r` and the minimizing geodesic segment `t ↦ exp_x(t • log_x y)`
remains in `X` for `t ∈ [0, 1]`. If `f : M → ℝ` is `C^1` at every point of `X` with
`‖mgradient I f x‖ ≤ δ`, then `|f x - f y| ≤ δ * dist x y` for all `x, y ∈ X`. -/
theorem lipschitzOn_of_norm_mgradient_le {X : Set M} {r δ : ℝ}
    (hU : ∀ x ∈ X, IsNormalDomain I M x (Metric.ball 0 r))
    (hconv : ∀ x ∈ X, ∀ y ∈ X, ∀ t ∈ Icc (0 : ℝ) 1,
      riemannianExp I M x (t • riemannianLog I M x (Metric.ball 0 r) y) ∈ X)
    (hdist : ∀ x ∈ X, ∀ y ∈ X, dist x y < r)
    {f : M → ℝ} (hf : ∀ x ∈ X, ContMDiffAt I 𝓘(ℝ) 1 f x)
    (hgrad : ∀ x ∈ X, ‖mgradient I f x‖ ≤ δ) :
    ∀ x ∈ X, ∀ y ∈ X, |f x - f y| ≤ δ * dist x y := by
  intro x hx y hy
  have hy_ball : y ∈ Metric.ball x r := by rw [Metric.mem_ball, dist_comm]; exact hdist x hx y hy
  have hy_img := mem_image_riemannianExp_ball_of_mem_ball (hU x hx) hy_ball
  set v : TangentSpace I x := riemannianLog I M x (Metric.ball 0 r) y
  have hv_mem : v ∈ Metric.ball (0 : TangentSpace I x) r := riemannianLog_mem hy_img
  have hv_norm : ‖v‖ = dist x y := norm_riemannianLog_eq_dist (hU x hx) hy_ball
  let γ : ℝ → M := fun t ↦ riemannianExp I M x (t • v)
  have hγ_eq_max : γ = maximalGeodesic I M x v := funext fun t ↦ riemannianExp_smul x v t
  have hγ0 : γ 0 = x := by simp [γ]
  have hγ1 : γ 1 = y := by dsimp only [γ]; rw [one_smul]; exact riemannianExp_riemannianLog hy_img
  have hderiv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (f ∘ γ)
      (inner ℝ (mgradient I f (γ t)) (curveVelocity I γ t)) (Icc 0 1) t := by
    intro t ht
    have htv_exp : t • v ∈ expDomain I M x :=
      (hU x hx).subset_expDomain ((hU x hx).smul_mem hv_mem ht.1 ht.2)
    have hγ_mdiff : MDifferentiableAt 𝓘(ℝ, ℝ) I γ t := by
      have hray : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, TangentSpace I x) 1 (fun s : ℝ ↦ s • v) t :=
        (contMDiff_iff_contDiff.mpr (contDiff_id.smul contDiff_const)).contMDiffAt
      exact (((contMDiffAt_riemannianExp htv_exp).of_le (by simp)).comp t hray).mdifferentiableAt
        one_ne_zero
    exact (hasDerivAt_comp_curve ((hf (γ t) (hconv x hx y hy t ht)).mdifferentiableAt one_ne_zero)
      hγ_mdiff).hasDerivWithinAt
  have hbound : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖inner ℝ (mgradient I f (γ t)) (curveVelocity I γ t)‖ ≤ δ * dist x y := by
    intro t ht
    have ht_geod : t ∈ geodesicInterval I M x v := (hU x hx).mem_geodesicInterval hv_mem ht.1 ht.2
    have hvel_norm : ‖curveVelocity I γ t‖ = dist x y := by
      rw [hγ_eq_max, ← curveVelocityWithin_of_mem_nhds (isOpen_geodesicInterval.mem_nhds ht_geod),
        norm_curveVelocityWithin_maximalGeodesic ht_geod, hv_norm]
    calc ‖inner ℝ (mgradient I f (γ t)) (curveVelocity I γ t)‖
        = |inner ℝ (mgradient I f (γ t)) (curveVelocity I γ t)| := Real.norm_eq_abs _
      _ ≤ ‖mgradient I f (γ t)‖ * ‖curveVelocity I γ t‖ := abs_real_inner_le_norm _ _
      _ ≤ δ * dist x y := by
          rw [hvel_norm]
          exact mul_le_mul_of_nonneg_right (hgrad (γ t) (hconv x hx y hy t ht)) dist_nonneg
  have hmvt := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    hderiv hbound (right_mem_Icc.mpr zero_le_one) (left_mem_Icc.mpr zero_le_one)
  simp only [Function.comp_apply, hγ0, hγ1, Real.norm_eq_abs, zero_sub, abs_neg, abs_one,
    mul_one] at hmvt
  exact hmvt

end GeodesicLipschitz

/-! ### 3. Constrained Fréchet mean stationarity -/

section FrechetStationarity

section BundleVelocity

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Velocity of a fibrewise-rescaled curve `t ↦ ⟨(ζ t).proj, c • (ζ t).2⟩` passing through the
zero section at `t = 0`: in the canonical splitting `zeroSectionTangentEquiv p₀`, the horizontal
component is preserved and the vertical component scales by `c`. -/
private theorem mfderiv_smul_totalSpace_apply {p₀ : M} {ζ : ℝ → TangentBundle I M} {c : ℝ}
    {u v : TangentSpace I p₀}
    (hζ0 : ζ 0 = zeroSection E (TangentSpace I) p₀)
    (hζ_c1 : ContMDiffAt 𝓘(ℝ, ℝ) I.tangent 1 ζ 0)
    (hζ_vel : mfderiv 𝓘(ℝ, ℝ) I.tangent ζ 0 (1 : ℝ) =
      (TauCeti.Bundle.zeroSectionTangentEquiv (I := I) (F := E) (V := TangentSpace I) p₀).symm
        (u, v)) :
    mfderiv 𝓘(ℝ, ℝ) I.tangent (fun t ↦ (⟨(ζ t).proj, c • (ζ t).snd⟩ : TangentBundle I M)) 0
        (1 : ℝ) =
      (TauCeti.Bundle.zeroSectionTangentEquiv (I := I) (F := E) (V := TangentSpace I) p₀).symm
        (u, c • v) := by
  let ζc : ℝ → TangentBundle I M := fun t ↦ ⟨(ζ t).proj, c • (ζ t).snd⟩
  have hζc0 : ζc 0 = zeroSection E (TangentSpace I) p₀ := by
    dsimp only [ζc]
    rw [hζ0]
    change TotalSpace.mk' E p₀ (c • (0 : TangentSpace I p₀)) = TotalSpace.mk' E p₀ 0
    rw [smul_zero]
  have hζc_c1 : ContMDiffAt 𝓘(ℝ, ℝ) I.tangent 1 ζc 0 :=
    (contMDiffAt_const (c := c)).smul_totalSpace hζ_c1
  set triv := trivializationAt E (TangentSpace I) p₀
  have hp₀_base : p₀ ∈ triv.baseSet := FiberBundle.mem_baseSet_trivializationAt E _ p₀
  have hζ_hasMF : HasMFDerivAt 𝓘(ℝ, ℝ) I.tangent ζ 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight (u, triv.continuousLinearMapAt ℝ p₀ v)) := by
    refine (hζ_c1.mdifferentiableAt one_ne_zero).hasMFDerivAt.congr_mfderiv ?_
    refine ContinuousLinearMap.ext fun (s : ℝ) ↦ ?_
    have hs : mfderiv 𝓘(ℝ, ℝ) I.tangent ζ 0 s = s • mfderiv 𝓘(ℝ, ℝ) I.tangent ζ 0 (1 : ℝ) := by
      calc mfderiv 𝓘(ℝ, ℝ) I.tangent ζ 0 s
          = mfderiv 𝓘(ℝ, ℝ) I.tangent ζ 0 (s • (1 : ℝ)) := by rw [smul_eq_mul, mul_one]
        _ = s • mfderiv 𝓘(ℝ, ℝ) I.tangent ζ 0 (1 : ℝ) := map_smul _ _ _
    rw [hs, hζ_vel, TauCeti.Bundle.zeroSectionTangentEquiv_symm_apply]
    rfl
  have hζ_split := (hasMFDerivAt_totalSpace_curve_iff (IB := I) (F := E) (V := TangentSpace I)
    (z := ζ) (t := 0) (a := u) (b := triv.continuousLinearMapAt ℝ p₀ v)).mp hζ_hasMF
  have hζ_proj_eq : (ζ 0).proj = p₀ := congrArg TotalSpace.proj hζ0
  have hζc_proj_eq : (ζc 0).proj = p₀ := congrArg TotalSpace.proj hζc0
  have hbase_deriv : HasDerivAt (fun t ↦ extChartAt I (ζc 0).proj (ζc t).proj) u 0 := by
    simpa only [ζc, hζc_proj_eq, hζ_proj_eq] using hζ_split.2.1
  have hfib_ev : (fun t ↦ (trivializationAt E (TangentSpace I) p₀ (ζc t)).2) =ᶠ[𝓝 (0 : ℝ)]
      fun t ↦ c • (trivializationAt E (TangentSpace I) p₀ (ζ t)).2 := by
    have hproj_cont : ContinuousAt (fun t ↦ (ζ t).proj) 0 :=
      (FiberBundle.continuous_proj E (TangentSpace I)).continuousAt.comp hζ_c1.continuousAt
    filter_upwards [hproj_cont.preimage_mem_nhds
      (triv.open_baseSet.mem_nhds (hζ_proj_eq.symm ▸ hp₀_base))] with t ht
    exact (triv.linear ℝ ht).map_smul c (ζ t).snd
  have hfib_deriv : HasDerivAt
      (fun t ↦ (trivializationAt E (TangentSpace I) (ζc 0).proj (ζc t)).2)
      (triv.continuousLinearMapAt ℝ p₀ (c • v)) 0 := by
    rw [hζc_proj_eq]
    have h1 : HasDerivAt (fun t ↦ c • (triv (ζ t)).2)
        (c • triv.continuousLinearMapAt ℝ p₀ v) 0 := by
      have h2 := hζ_split.2.2
      rw [hζ_proj_eq] at h2
      exact h2.const_smul c
    rw [map_smul]
    exact h1.congr_of_eventuallyEq hfib_ev
  have hζc_hasMF : HasMFDerivAt 𝓘(ℝ, ℝ) I.tangent ζc 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight (u, triv.continuousLinearMapAt ℝ p₀ (c • v))) :=
    (hasMFDerivAt_totalSpace_curve_iff (IB := I) (F := E) (V := TangentSpace I) (z := ζc) (t := 0)
      (a := u) (b := triv.continuousLinearMapAt ℝ p₀ (c • v))).mpr
        ⟨hζc_c1.continuousAt, hbase_deriv, hfib_deriv⟩
  rw [hζc_hasMF.mfderiv, TauCeti.Bundle.zeroSectionTangentEquiv_symm_apply]
  exact one_smul ℝ _

end BundleVelocity

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- **Geodesic interpolation of two `C^1` curves in a geodesically convex set.** Given two `C^1`
curves `α, β : ℝ → M` passing through `p₀ ∈ X` at `t = 0` that stay in `X` on `[0, ε]`, and any
weight `c ∈ [0, 1]`, there is a `C^1` curve `γ` passing through `p₀` at `t = 0` that stays in `X`
on `[0, ε']` for some `ε' > 0` and has velocity `(1 - c) • α'(0) + c • β'(0)` at `t = 0`. -/
private theorem exists_geodesic_interp_curve {X : Set M} {r : ℝ}
    (hU : ∀ x ∈ X, IsNormalDomain I M x (Metric.ball 0 r))
    (hconv : ∀ x ∈ X, ∀ y ∈ X, ∀ t ∈ Icc (0 : ℝ) 1,
      riemannianExp I M x (t • riemannianLog I M x (Metric.ball 0 r) y) ∈ X)
    {p₀ : M} (hp₀ : p₀ ∈ X) {α β : ℝ → M} (hα0 : α 0 = p₀) (hβ0 : β 0 = p₀)
    (hα_c1 : ContMDiffAt 𝓘(ℝ, ℝ) I 1 α 0) (hβ_c1 : ContMDiffAt 𝓘(ℝ, ℝ) I 1 β 0)
    (hα_X : ∃ ε > 0, ∀ t ∈ Icc (0 : ℝ) ε, α t ∈ X)
    (hβ_X : ∃ ε > 0, ∀ t ∈ Icc (0 : ℝ) ε, β t ∈ X)
    {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) :
    ∃ (γ : ℝ → M) (hγ0 : γ 0 = p₀),
      ContMDiffAt 𝓘(ℝ, ℝ) I 1 γ 0 ∧
      (∃ ε' > 0, ∀ t ∈ Icc (0 : ℝ) ε', γ t ∈ X) ∧
      (hγ0 ▸ curveVelocity I γ 0 : TangentSpace I p₀) =
        (1 - c) • (hα0 ▸ curveVelocity I α 0 : TangentSpace I p₀) +
          c • (hβ0 ▸ curveVelocity I β 0 : TangentSpace I p₀) := by
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  set F : TangentBundle I M → M × M := fun z ↦ (z.proj, riemannianExp I M z.proj z.snd)
  set z₀ : TangentBundle I M := zeroSection E (TangentSpace I) p₀
  have hFz₀ : F z₀ = (p₀, p₀) := by simp [F, z₀, zeroSection]
  have hloc := isLocalDiffeomorphAt_prodMk_proj_riemannianExp_zeroSection (I := I) (M := M) p₀
  let Φinv := hloc.localInverse
  have hsrc₀ : (p₀, p₀) ∈ Φinv.source := hFz₀ ▸ hloc.localInverse_mem_source
  have hΦinv₀ : Φinv (p₀, p₀) = z₀ := hFz₀ ▸ hloc.localInverse_left_inv hloc.localInverse_mem_target
  -- Lift `(α t, β t)` to `TM` via `Φinv`, rescale fibers by `c`, and apply `exp`.
  let ζ : ℝ → TangentBundle I M := fun t ↦ Φinv (α t, β t)
  let ζc : ℝ → TangentBundle I M := fun t ↦ ⟨(ζ t).proj, c • (ζ t).snd⟩
  let γ : ℝ → M := fun t ↦ riemannianExp I M (ζc t).proj (ζc t).snd
  have hζ0 : ζ 0 = z₀ := by simp [ζ, hα0, hβ0, hΦinv₀]
  have hζc0 : ζc 0 = z₀ := by
    dsimp only [ζc]
    rw [hζ0]
    change TotalSpace.mk' E p₀ (c • (0 : TangentSpace I p₀)) = TotalSpace.mk' E p₀ 0
    rw [smul_zero]
  have hγ0 : γ 0 = p₀ := by dsimp only [γ]; rw [hζc0]; simp [z₀, zeroSection]
  have hpair_c1 : ContMDiffAt 𝓘(ℝ, ℝ) (I.prod I) 1 (fun t ↦ (α t, β t)) 0 := hα_c1.prodMk hβ_c1
  have hΦinv_c1 : ContMDiffAt (I.prod I) I.tangent 1 Φinv (α 0, β 0) := by
    rw [hα0, hβ0, ← hFz₀]; exact hloc.contMDiffAt_localInverse.of_le (by simp)
  have hζ_c1 : ContMDiffAt 𝓘(ℝ, ℝ) I.tangent 1 ζ 0 := hΦinv_c1.comp 0 hpair_c1
  have hζc_c1 : ContMDiffAt 𝓘(ℝ, ℝ) I.tangent 1 ζc 0 :=
    (contMDiffAt_const (c := c)).smul_totalSpace hζ_c1
  have hexp_c1 : ContMDiffAt I.tangent I 1
      (fun z : TangentBundle I M ↦ riemannianExp I M z.proj z.snd) (ζc 0) := by
    rw [hζc0]
    exact ((contMDiffOn_riemannianExp_tangentBundle (I := I) (M := M)).contMDiffAt
      (isOpen_setOfPred_mem_expDomain.mem_nhds (zero_mem_expDomain p₀))).of_le (by simp)
  have hγ_c1 : ContMDiffAt 𝓘(ℝ, ℝ) I 1 γ 0 := hexp_c1.comp 0 hζc_c1
  -- Membership in `X` for small nonnegative `t`: `ζ t` matches `(α t, log_{α t}(β t))`.
  have hr_pos : 0 < r := by
    have h0 := mem_ball_zero_iff.mp (hU p₀ hp₀).zero_mem
    rwa [norm_zero] at h0
  have hev_dom : ∀ᶠ t in 𝓝 (0 : ℝ), (α t, β t) ∈ Φinv.source ∧ ‖(ζ t).snd‖ < r := by
    refine Filter.Eventually.and
      (hpair_c1.continuousAt.preimage_mem_nhds (Φinv.open_source.mem_nhds (by rwa [hα0, hβ0]))) ?_
    have h0_lt : ‖(ζ 0).snd‖ < r := by
      rw [hζ0]; convert hr_pos using 1; exact norm_zero (E := TangentSpace I p₀)
    exact ((TauCeti.continuous_norm_bundle E (TangentSpace I)).continuousAt.comp
      hζ_c1.continuousAt).preimage_mem_nhds (isOpen_Iio.mem_nhds h0_lt)
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.eventually_nhds_iff.mp hev_dom
  obtain ⟨ε₁, hε₁_pos, hε₁⟩ := hα_X
  obtain ⟨ε₂, hε₂_pos, hε₂⟩ := hβ_X
  have hγ_X : ∃ ε' > 0, ∀ t ∈ Icc (0 : ℝ) ε', γ t ∈ X := by
    refine ⟨min (min ε₁ ε₂) (δ / 2), lt_min (lt_min hε₁_pos hε₂_pos) (half_pos hδ_pos), ?_⟩
    intro t ht
    have ht1 : t ∈ Icc (0 : ℝ) ε₁ := ⟨ht.1, ht.2.trans ((min_le_left _ _).trans (min_le_left _ _))⟩
    have ht2 : t ∈ Icc (0 : ℝ) ε₂ := ⟨ht.1, ht.2.trans ((min_le_left _ _).trans (min_le_right _ _))⟩
    have ht_ball : dist t 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]; linarith [ht.2.trans (min_le_right _ _)]
    obtain ⟨ht_src, ht_norm⟩ := hδ_sub ht_ball
    have hF_ζ : F (ζ t) = (α t, β t) := hloc.localInverse_right_inv ht_src
    have hmk : ∀ (z : TangentBundle I M) (_ : z.proj = α t),
        riemannianExp I M z.proj z.snd = β t → ‖z.snd‖ < r →
        z = TotalSpace.mk' E (α t) (riemannianLog I M (α t) (Metric.ball 0 r) (β t)) := by
      rintro ⟨b, w⟩ rfl hexp_w hnorm_w
      have hw : w ∈ Metric.ball (0 : TangentSpace I (α t)) r := mem_ball_zero_iff.mpr hnorm_w
      have hlog := (hU (α t) (hε₁ t ht1)).riemannianLog_riemannianExp hw
      rw [hexp_w] at hlog
      exact congrArg (TotalSpace.mk' E (α t)) hlog.symm
    have hζ_eq := hmk (ζ t) (congrArg Prod.fst hF_ζ) (congrArg Prod.snd hF_ζ) ht_norm
    have hγ_eq : γ t = riemannianExp I M (α t)
        (c • riemannianLog I M (α t) (Metric.ball 0 r) (β t)) := by dsimp only [γ, ζc]; rw [hζ_eq]
    rw [hγ_eq]
    exact hconv (α t) (hε₁ t ht1) (β t) (hε₂ t ht2) c hc
  -- Compute `γ'(0)` via `zeroSectionTangentEquiv` and `mfderiv_prodMk_proj_riemannianExp`.
  let e := TauCeti.Bundle.zeroSectionTangentEquiv (I := I) (F := E) (V := TangentSpace I) p₀
  let u : TangentSpace I p₀ := hα0 ▸ curveVelocity I α 0
  let w : TangentSpace I p₀ := hβ0 ▸ curveVelocity I β 0
  have hcast_eq : ∀ {q : M} (hq : q = p₀) (v : TangentSpace I q),
      (hq ▸ v : TangentSpace I p₀) = v := fun hq _ ↦ by subst hq; rfl
  have hFd : MDifferentiableAt I.tangent (I.prod I) F z₀ :=
    ((contMDiffOn_prodMk_proj_riemannianExp (I := I) (M := M) _ (zero_mem_expDomain p₀)).contMDiffAt
      (isOpen_setOfPred_mem_expDomain.mem_nhds (zero_mem_expDomain p₀))).mdifferentiableAt (by simp)
  have hFζ_ev : F ∘ ζ =ᶠ[𝓝 (0 : ℝ)] fun t ↦ (α t, β t) :=
    hev_dom.mono fun _ ht ↦ hloc.localInverse_right_inv ht.1
  have hvel_pair : mfderiv 𝓘(ℝ, ℝ) (I.prod I) (fun t ↦ (α t, β t)) 0 (1 : ℝ) = (u, w) := by
    rw [mfderiv_prodMk (hα_c1.mdifferentiableAt one_ne_zero) (hβ_c1.mdifferentiableAt one_ne_zero)]
    change (mfderiv 𝓘(ℝ, ℝ) I α 0 (1 : ℝ), mfderiv 𝓘(ℝ, ℝ) I β 0 (1 : ℝ)) = (u, w)
    rw [← curveVelocity_apply, ← curveVelocity_apply]
    exact Prod.ext (hcast_eq hα0 _).symm (hcast_eq hβ0 _).symm
  have hζ_vel : mfderiv 𝓘(ℝ, ℝ) I.tangent ζ 0 (1 : ℝ) = e.symm (u, w - u) := by
    set vζ : TangentSpace I.tangent z₀ := mfderiv 𝓘(ℝ, ℝ) I.tangent ζ 0 (1 : ℝ)
    set ab := e vζ
    have hvζ_eq : vζ = e.symm ab := (e.symm_apply_apply vζ).symm
    have hcomp := mfderiv_comp_apply_of_eq (0 : ℝ) hFd (hζ_c1.mdifferentiableAt one_ne_zero) hζ0
      (1 : ℝ)
    have h1 : mfderiv I.tangent (I.prod I) F z₀ vζ = (u, w) := by
      rw [← hcomp, hFζ_ev.mfderiv_eq]; exact hvel_pair
    rw [hvζ_eq, mfderiv_prodMk_proj_riemannianExp_zeroSection_apply p₀ ab.1 ab.2] at h1
    have ha : ab.1 = u := congrArg Prod.fst h1
    have hb : ab.2 = w - u := eq_sub_of_add_eq' (ha ▸ congrArg Prod.snd h1)
    rw [hvζ_eq, show ab = (u, w - u) from Prod.ext ha hb]
  have hζc_vel : mfderiv 𝓘(ℝ, ℝ) I.tangent ζc 0 (1 : ℝ) = e.symm (u, c • (w - u)) :=
    mfderiv_smul_totalSpace_apply hζ0 hζ_c1 hζ_vel
  have hγ_vel : (hγ0 ▸ curveVelocity I γ 0 : TangentSpace I p₀) = (1 - c) • u + c • w := by
    have hcomp := mfderiv_comp_apply_of_eq (0 : ℝ) hFd (hζc_c1.mdifferentiableAt one_ne_zero) hζc0
      (1 : ℝ)
    rw [hζc_vel, mfderiv_prodMk_proj_riemannianExp_zeroSection_apply p₀ u (c • (w - u))] at hcomp
    have hFζc_eq : F ∘ ζc = fun t ↦ ((ζc t).proj, γ t) := rfl
    have hproj_mdiff : MDifferentiableAt 𝓘(ℝ, ℝ) I (fun t ↦ (ζc t).proj) 0 :=
      ((Bundle.contMDiff_proj (TangentSpace I) (n := 1)).contMDiffAt.comp 0 hζc_c1)
        |>.mdifferentiableAt one_ne_zero
    rw [hFζc_eq, mfderiv_prodMk hproj_mdiff (hγ_c1.mdifferentiableAt one_ne_zero)] at hcomp
    have hsnd := congrArg Prod.snd hcomp
    change mfderiv 𝓘(ℝ, ℝ) I γ 0 (1 : ℝ) = u + c • (w - u) at hsnd
    rw [hcast_eq hγ0 _, curveVelocity_apply, hsnd, smul_sub, sub_smul, one_smul]
    abel
  exact ⟨γ, hγ0, hγ_c1, hγ_X, hγ_vel⟩

/-- **Iterative barycentric curve in a geodesically convex set.** For any nonempty finite family
`z : Fin (m + 1) → M` in `X` and base point `y_bar ∈ X`, there exists a `C^1` curve `γ : ℝ → M`
with `γ 0 = y_bar`, remaining in `X` on `[0, ε]` for some `ε > 0`, whose initial velocity is the
average `((m + 1 : ℝ)⁻¹) • ∑ j, log_{y_bar}(z j)`. -/
private theorem exists_barycentric_curve {X : Set M} {r : ℝ}
    (hU : ∀ x ∈ X, IsNormalDomain I M x (Metric.ball 0 r))
    (hconv : ∀ x ∈ X, ∀ y ∈ X, ∀ t ∈ Icc (0 : ℝ) 1,
      riemannianExp I M x (t • riemannianLog I M x (Metric.ball 0 r) y) ∈ X)
    {y_bar : M} (hy_bar : y_bar ∈ X) :
    ∀ (m : ℕ) (z : Fin (m + 1) → M), (∀ j, z j ∈ X) →
      ∃ (γ : ℝ → M) (h0 : γ 0 = y_bar),
        ContMDiffAt 𝓘(ℝ, ℝ) I 1 γ 0 ∧
        (∃ ε > 0, ∀ t ∈ Icc (0 : ℝ) ε, γ t ∈ X) ∧
        (h0 ▸ curveVelocity I γ 0 : TangentSpace I y_bar) =
          ((m + 1 : ℝ)⁻¹) • ∑ j : Fin (m + 1), riemannianLog I M y_bar (Metric.ball 0 r) (z j) := by
  intro m
  induction m with
  | zero =>
    intro z hz
    set v₀ := riemannianLog I M y_bar (Metric.ball 0 r) (z 0)
    let γ : ℝ → M := fun t ↦ riemannianExp I M y_bar (t • v₀)
    have h0 : γ 0 = y_bar := by simp [γ]
    refine ⟨γ, h0, (contMDiffAt_riemannianExp_smul_zero y_bar v₀).of_le (by simp),
      ⟨1, zero_lt_one, fun t ht ↦ hconv y_bar hy_bar (z 0) (hz 0) t ht⟩, ?_⟩
    have hcast : ∀ {q : M} (hq : q = y_bar) (v : TangentSpace I q),
        (hq ▸ v : TangentSpace I y_bar) = v := fun hq _ ↦ by subst hq; rfl
    rw [hcast h0 _, curveVelocity_riemannianExp_smul_zero]
    simp [v₀]
  | succ m ih =>
    intro z hz
    obtain ⟨α, hα0, hα_c1, hα_X, hα_vel⟩ := ih (z ∘ Fin.castSucc) (fun j ↦ hz j.castSucc)
    set w_last := riemannianLog I M y_bar (Metric.ball 0 r) (z (Fin.last (m + 1)))
    let β : ℝ → M := fun t ↦ riemannianExp I M y_bar (t • w_last)
    have hβ0 : β 0 = y_bar := by simp [β]
    have hβ_c1 : ContMDiffAt 𝓘(ℝ, ℝ) I 1 β 0 :=
      (contMDiffAt_riemannianExp_smul_zero y_bar w_last).of_le (by simp)
    have hβ_X : ∃ ε > 0, ∀ t ∈ Icc (0 : ℝ) ε, β t ∈ X :=
      ⟨1, zero_lt_one, fun t ht ↦ hconv y_bar hy_bar (z (Fin.last (m + 1))) (hz _) t ht⟩
    have hβ_vel : (hβ0 ▸ curveVelocity I β 0 : TangentSpace I y_bar) = w_last := by
      have hcast : ∀ {q : M} (hq : q = y_bar) (v : TangentSpace I q),
          (hq ▸ v : TangentSpace I y_bar) = v := fun hq _ ↦ by subst hq; rfl
      rw [hcast hβ0 _, curveVelocity_riemannianExp_smul_zero]
    have hm1_pos : (0 : ℝ) < (m + 1 : ℝ) := by positivity
    have hm2_pos : (0 : ℝ) < ((m + 1 : ℕ) + 1 : ℝ) := by positivity
    have hc_mem : (((m + 1 : ℕ) + 1 : ℝ)⁻¹) ∈ Icc (0 : ℝ) 1 := by
      refine ⟨by positivity, ?_⟩
      rw [inv_le_one₀ hm2_pos]; push_cast; linarith
    obtain ⟨γ, hγ0, hγ_c1, hγ_X, hγ_vel⟩ := exists_geodesic_interp_curve hU hconv hy_bar
      hα0 hβ0 hα_c1 hβ_c1 hα_X hβ_X hc_mem
    refine ⟨γ, hγ0, hγ_c1, hγ_X, ?_⟩
    rw [hγ_vel, hα_vel, hβ_vel, smul_smul]
    have hcoeff : (1 - ((m + 1 : ℕ) + 1 : ℝ)⁻¹) * (m + 1 : ℝ)⁻¹ =
        ((m + 1 : ℕ) + 1 : ℝ)⁻¹ := by
      push_cast
      field_simp [hm1_pos.ne', (by positivity : (m : ℝ) + 1 + 1 ≠ 0)]
      ring
    rw [hcoeff, ← smul_add, Fin.sum_univ_castSucc (n := m + 1)]
    rfl

variable [IsRiemannianManifold I M] in
/-- **First-order stationarity of constrained Fréchet means.** Suppose `X ⊆ M` is geodesically
convex within a uniform normal radius `r` (`∀ x y ∈ X, dist x y < r`), `{y_i}_{i ∈ ι} ⊆ X` is a
finite sample, and `y_bar ∈ X` minimizes `x ↦ ∑ i, dist (y i) x ^ 2` over `X`. Then
`∑ i, riemannianLog I M y_bar (Metric.ball 0 r) (y i) = 0`, even when `y_bar` lies on `∂X`. -/
theorem sum_riemannianLog_eq_zero_of_isMinOn_sum_dist_sq {X : Set M} {r : ℝ}
    (hU : ∀ x ∈ X, IsNormalDomain I M x (Metric.ball 0 r))
    (hconv : ∀ x ∈ X, ∀ y ∈ X, ∀ t ∈ Icc (0 : ℝ) 1,
      riemannianExp I M x (t • riemannianLog I M x (Metric.ball 0 r) y) ∈ X)
    (hdist : ∀ x ∈ X, ∀ y ∈ X, dist x y < r)
    {ι : Type*} [Fintype ι] {y : ι → M} (hy : ∀ i : ι, y i ∈ X)
    {y_bar : M} (hy_bar : y_bar ∈ X)
    (hmin : IsMinOn (fun x ↦ ∑ i : ι, dist (y i) x ^ 2) X y_bar) :
    ∑ i : ι, riemannianLog I M y_bar (Metric.ball 0 r) (y i) = 0 := by
  rcases isEmpty_or_nonempty ι with hEmpty | hNonempty
  · simp
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := ι))
  let equiv : Fin (m + 1) ≃ ι := (Fintype.equivFinOfCardEq hm).symm
  obtain ⟨γ, hγ0, hγ_c1, ⟨ε, hε_pos, hγ_X⟩, hγ_vel⟩ :=
    exists_barycentric_curve hU hconv hy_bar m (y ∘ equiv) (fun j ↦ hy (equiv j))
  set S : TangentSpace I y_bar := ∑ i : ι, riemannianLog I M y_bar (Metric.ball 0 r) (y i)
  have hsum_eq : ∑ j : Fin (m + 1), riemannianLog I M y_bar (Metric.ball 0 r) (y (equiv j)) = S :=
    Equiv.sum_comp equiv fun i ↦ riemannianLog I M y_bar (Metric.ball 0 r) (y i)
  rw [Function.comp_def, hsum_eq] at hγ_vel
  -- Differentiate `φ ∘ γ` at `t = 0`, where `φ x = ∑ i, dist (y i) x ^ 2`.
  let φ : M → ℝ := fun x ↦ ∑ i : ι, dist (y i) x ^ 2
  have hterm_deriv : ∀ i : ι, HasDerivAt (fun t ↦ dist (y i) (γ t) ^ 2)
      (inner ℝ ((-2 : ℝ) • riemannianLog I M y_bar (Metric.ball 0 r) (y i))
        (((m + 1 : ℝ)⁻¹) • S)) 0 := by
    intro i
    have hy_ball : y_bar ∈ Metric.ball (y i) r := by
      rw [Metric.mem_ball, dist_comm]; exact hdist (y i) (hy i) y_bar hy_bar
    have hmdiff : MDifferentiableAt I 𝓘(ℝ) (fun q ↦ dist (y i) q ^ 2) y_bar :=
      (contMDiffAt_dist_sq_of_mem_ball (hU (y i) (hy i)) hy_ball).mdifferentiableAt (by simp)
    have hgrad := mgradient_dist_sq_eq_neg_two_smul_riemannianLog
      (hU (y i) (hy i)) (hU y_bar hy_bar) hy_ball
    have hd := hasDerivAt_comp_curve_of_eq hγ0 hmdiff (hγ_c1.mdifferentiableAt one_ne_zero)
    rwa [hgrad, hγ_vel] at hd
  have hφ_deriv : HasDerivAt (φ ∘ γ) (-(2 / (m + 1 : ℝ)) * ‖S‖ ^ 2) 0 := by
    refine (HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ hterm_deriv i).congr_deriv ?_
    calc ∑ i : ι, inner ℝ ((-2 : ℝ) • riemannianLog I M y_bar (Metric.ball 0 r) (y i))
            (((m + 1 : ℝ)⁻¹) • S)
        = ∑ i : ι, (-2 : ℝ) * ((m + 1 : ℝ)⁻¹ *
            inner ℝ (riemannianLog I M y_bar (Metric.ball 0 r) (y i)) S) :=
          Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_smul_left, real_inner_smul_right]
      _ = (-2 : ℝ) * ((m + 1 : ℝ)⁻¹ *
            ∑ i : ι, inner ℝ (riemannianLog I M y_bar (Metric.ball 0 r) (y i)) S) := by
          rw [← Finset.mul_sum, ← Finset.mul_sum]
      _ = (-2 : ℝ) * ((m + 1 : ℝ)⁻¹ * inner ℝ S S) := by rw [sum_inner]
      _ = -(2 / (m + 1 : ℝ)) * ‖S‖ ^ 2 := by rw [real_inner_self_eq_norm_sq]; ring
  -- Since `γ t ∈ X` on `[0, ε]` and `y_bar` minimizes `φ` on `X`, `0 ≤ (φ ∘ γ)'(0)`.
  have hloc_min : IsLocalMinOn (φ ∘ γ) (Ici (0 : ℝ)) 0 := by
    have hmem : Ici (0 : ℝ) ∩ Ioo (-1 : ℝ) ε ∈ 𝓝[Ici (0 : ℝ)] (0 : ℝ) :=
      inter_mem_nhdsWithin (Ici 0) (Ioo_mem_nhds (by norm_num) hε_pos)
    refine Filter.mem_of_superset hmem fun t ht ↦ ?_
    change φ (γ 0) ≤ φ (γ t)
    rw [hγ0]
    exact hmin (hγ_X t ⟨ht.1, ht.2.2.le⟩)
  have hnonneg : 0 ≤ -(2 / (m + 1 : ℝ)) * ‖S‖ ^ 2 :=
    hloc_min.hasDerivWithinAt_Ici_nonneg hφ_deriv.hasDerivWithinAt
  have hcoeff_pos : (0 : ℝ) < 2 / (m + 1 : ℝ) := by positivity
  have hnorm_sq_le : ‖S‖ ^ 2 ≤ 0 := by nlinarith
  exact norm_eq_zero.mp (by nlinarith [norm_nonneg S])

end FrechetStationarity

/-! ### 4. Existence of constrained Fréchet means via Hopf–Rinow -/

section FrechetExistence

/-- **Existence of constrained Fréchet means on closed bounded sets.** On a complete Riemannian
manifold, every nonempty closed bounded subset `X` is compact by the Hopf–Rinow theorem and
therefore admits a minimizer of `x ↦ ∑ i, dist (y i) x ^ 2` over `X`. -/
theorem exists_isMinOn_sum_dist_sq_of_isClosed
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M] [CompleteSpace M]
    {X : Set M} (hX_ne : X.Nonempty) (hX_closed : IsClosed X) (hX_bdd : Bornology.IsBounded X)
    {ι : Type*} [Fintype ι] (y : ι → M) :
    ∃ y_bar ∈ X, IsMinOn (fun x ↦ ∑ i : ι, dist (y i) x ^ 2) X y_bar := by
  obtain ⟨p, _⟩ := hX_ne
  have : ProperSpace M :=
    ((tfae_expDomain_eq_univ (I := I) p).out 3 2).mp ‹CompleteSpace M›
  have hX_compact : IsCompact X := Metric.isCompact_of_isClosed_isBounded hX_closed hX_bdd
  have hcont : Continuous fun x : M ↦ ∑ i : ι, dist (y i) x ^ 2 := by fun_prop
  exact hX_compact.exists_isMinOn ⟨p, ‹_›⟩ hcont.continuousOn

end FrechetExistence

/-! ### 5. Concrete non-degenerate witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

/-- **Boundary Fréchet mean witness on the closed unit square `[0, 1]^2 ⊆ ℝ^2`.** For the two
boundary vertices `y 0 = (0, 0)` and `y 1 = (1, 0)`, the constrained Fréchet minimizer
`y_bar = (1/2, 0)` lies on the topological boundary `frontier X` and satisfies the vanishing
logarithm-sum identity `log_{y_bar}(y 0) + log_{y_bar}(y 1) = 0`. -/
theorem frechetMean_boundary_witness_unitSquare :
    let X : Set (EuclideanSpace ℝ (Fin 2)) :=
      {x | 0 ≤ x 0 ∧ x 0 ≤ 1 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1}
    let y : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![0, EuclideanSpace.single 0 1]
    let y_bar : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 ((1 : ℝ) / 2)
    y_bar ∈ frontier X ∧
      IsMinOn (fun x ↦ ∑ i : Fin 2, dist (y i) x ^ 2) X y_bar ∧
      ∑ i : Fin 2, riemannianLog 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        (EuclideanSpace ℝ (Fin 2)) y_bar (Metric.ball 0 2) (y i) = 0 := by
  intro X y y_bar
  have hy_bar_mem : y_bar ∈ X := by
    simp only [X, y_bar, mem_ofPred_eq, EuclideanSpace.single, PiLp.single_apply]
    norm_num
  have hfrontier : y_bar ∈ frontier X := by
    refine ⟨subset_closure hy_bar_mem, fun hint ↦ ?_⟩
    obtain ⟨ε, hε_pos, hball⟩ := Metric.isOpen_iff.mp isOpen_interior y_bar hint
    let q : EuclideanSpace ℝ (Fin 2) := y_bar - (ε / 2) • EuclideanSpace.single 1 1
    have hq_mem : q ∈ Metric.ball y_bar ε := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hsub : q - y_bar = -((ε / 2) • EuclideanSpace.single 1 (1 : ℝ)) := by
        dsimp only [q]; abel
      rw [hsub, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (half_pos hε_pos)]
      have hnorm1 : ‖(EuclideanSpace.single 1 (1 : ℝ) : EuclideanSpace ℝ (Fin 2))‖ = 1 := by simp
      rw [hnorm1, mul_one]
      linarith
    have hq_X : q ∈ X := interior_subset (hball hq_mem)
    have hq1 : q 1 = -(ε / 2) := by simp [q, y_bar, EuclideanSpace.single]
    linarith [hq_X.2.2.1]
  have hmin : IsMinOn (fun x ↦ ∑ i : Fin 2, dist (y i) x ^ 2) X y_bar := by
    intro x _
    simp only [Fin.sum_univ_two, y, Matrix.cons_val_zero, Matrix.cons_val_one,
      EuclideanSpace.dist_sq_eq, Real.dist_eq, sq_abs, PiLp.zero_apply, EuclideanSpace.single,
      PiLp.single_apply, y_bar]
    norm_num
    nlinarith [sq_nonneg (x 0 - 1 / 2), sq_nonneg (x 1)]
  have hU : ∀ x ∈ X, IsNormalDomain 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (EuclideanSpace ℝ (Fin 2)) x (Metric.ball 0 2) :=
    fun x _ ↦ isNormalDomain_ball_model_space x (by norm_num)
  have hdist : ∀ x ∈ X, ∀ z ∈ X, dist x z < 2 := by
    intro x hx z hz
    have hsq : dist x z ^ 2 < 2 ^ 2 := by
      rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
      simp only [Real.dist_eq, sq_abs]
      have h0 : (x 0 - z 0) ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2.1, hz.1, hz.2.1]
      have h1 : (x 1 - z 1) ^ 2 ≤ 1 := by nlinarith [hx.2.2.1, hx.2.2.2, hz.2.2.1, hz.2.2.2]
      nlinarith
    nlinarith [dist_nonneg (x := x) (y := z)]
  have hconv : ∀ x ∈ X, ∀ z ∈ X, ∀ t ∈ Icc (0 : ℝ) 1,
      riemannianExp 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) x
        (t • riemannianLog 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
          (EuclideanSpace ℝ (Fin 2)) x (Metric.ball 0 2) z) ∈ X := by
    intro x hx z hz t ht
    have hz_ball : z ∈ Metric.ball x 2 := by rw [Metric.mem_ball, dist_comm]; exact hdist x hx z hz
    rw [riemannianLog_ball_model_space hz_ball, riemannianExp_model_space, map_smul,
      ContinuousLinearEquiv.apply_symm_apply]
    simp only [X, mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    exact ⟨by nlinarith [hx.1, hz.1, ht.1, ht.2], by nlinarith [hx.2.1, hz.2.1, ht.1, ht.2],
      by nlinarith [hx.2.2.1, hz.2.2.1, ht.1, ht.2], by nlinarith [hx.2.2.2, hz.2.2.2, ht.1, ht.2]⟩
  have hy : ∀ i : Fin 2, y i ∈ X := by
    intro i
    fin_cases i
    · simp only [X, y, mem_ofPred_eq]; norm_num
    · simp only [X, y, mem_ofPred_eq, EuclideanSpace.single]; norm_num
  exact ⟨hfrontier, hmin,
    sum_riemannianLog_eq_zero_of_isMinOn_sum_dist_sq hU hconv hdist hy hy_bar_mem hmin⟩

/-- **Lipschitz regularity witness on `EuclideanSpace ℝ (Fin 2)`.** The nonlinear function
`f x = sin (x 0) + cos (x 1)` has `‖mgradient f x‖ ≤ √2` everywhere, so
`lipschitzOn_of_norm_mgradient_le` implies `|f x - f y| ≤ √2 * dist x y` on the closed unit ball
`Metric.closedBall 0 1`. -/
theorem lipschitzOn_sin_cos_witness_euclideanSpace :
    ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
      ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
        |(Real.sin (x 0) + Real.cos (x 1)) - (Real.sin (y 0) + Real.cos (y 1))| ≤
          Real.sqrt 2 * dist x y := by
  let X : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ Real.sin (x 0) + Real.cos (x 1)
  have hU : ∀ x ∈ X, IsNormalDomain 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (EuclideanSpace ℝ (Fin 2)) x (Metric.ball 0 3) :=
    fun x _ ↦ isNormalDomain_ball_model_space x (by norm_num)
  have hdist : ∀ x ∈ X, ∀ y ∈ X, dist x y < 3 := by
    intro x hx y hy
    linarith [dist_triangle_right x y 0, Metric.mem_closedBall.mp hx, Metric.mem_closedBall.mp hy]
  have hconv : ∀ x ∈ X, ∀ y ∈ X, ∀ t ∈ Icc (0 : ℝ) 1,
      riemannianExp 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) x
        (t • riemannianLog 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
          (EuclideanSpace ℝ (Fin 2)) x (Metric.ball 0 3) y) ∈ X := by
    intro x hx y hy t ht
    have hy_ball : y ∈ Metric.ball x 3 := by rw [Metric.mem_ball, dist_comm]; exact hdist x hx y hy
    rw [riemannianLog_ball_model_space hy_ball, riemannianExp_model_space, map_smul,
      ContinuousLinearEquiv.apply_symm_apply]
    have hcomb : x + t • (y - x) = (1 - t) • x + t • y := by module
    rw [hcomb]
    exact convex_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 hx hy (sub_nonneg.mpr ht.2) ht.1
      (sub_add_cancel 1 t)
  have hf : ∀ x ∈ X, ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ) 1 f x := by
    intro x _
    have h0 : ContDiff ℝ 1 (fun z : EuclideanSpace ℝ (Fin 2) ↦ Real.sin (z 0)) :=
      Real.contDiff_sin.comp
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff
    have h1 : ContDiff ℝ 1 (fun z : EuclideanSpace ℝ (Fin 2) ↦ Real.cos (z 1)) :=
      Real.contDiff_cos.comp
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff
    exact (h0.add h1).contDiffAt.contMDiffAt
  have hgrad : ∀ x ∈ X, ‖mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) f x‖ ≤ Real.sqrt 2 := by
    intro x _
    let g : EuclideanSpace ℝ (Fin 2) :=
      Real.cos (x 0) • EuclideanSpace.single 0 1 + (-Real.sin (x 1)) • EuclideanSpace.single 1 1
    let w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x :=
      (NormedSpace.fromTangentSpace x).symm g
    have hfderiv : HasFDerivAt f
        (Real.cos (x 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
          (-Real.sin (x 1)) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) x := by
      have h0 : HasFDerivAt (Real.sin ∘ ⇑(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)))
          (Real.cos (x 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) x :=
        (Real.hasDerivAt_sin (x 0)).comp_hasFDerivAt x
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
      have h1 : HasFDerivAt (Real.cos ∘ ⇑(EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)))
          ((-Real.sin (x 1)) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) x :=
        (Real.hasDerivAt_cos (x 1)).comp_hasFDerivAt x
          (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt
      exact h0.add h1
    have hw_eq : w = mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) f x := by
      rw [eq_mgradient_iff]
      intro v
      rw [inner_tangentSpace_vectorSpace, TauCeti.mvfderiv_eq_fderiv_apply, hfderiv.fderiv]
      dsimp only [w]
      rw [ContinuousLinearEquiv.apply_symm_apply]
      set u : EuclideanSpace ℝ (Fin 2) := NormedSpace.fromTangentSpace x v
      change inner ℝ g u = Real.cos (x 0) * u 0 + (-Real.sin (x 1)) * u 1
      simp only [g, inner_add_left, real_inner_smul_left, EuclideanSpace.inner_single_left,
        map_one, one_mul]
    rw [← hw_eq, norm_tangentSpace_vectorSpace]
    change ‖g‖ ≤ Real.sqrt 2
    rw [Real.le_sqrt (norm_nonneg g) (by norm_num)]
    have hg_sq : ‖g‖ ^ 2 = Real.cos (x 0) ^ 2 + Real.sin (x 1) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [g, EuclideanSpace.single, Real.norm_eq_abs]
    rw [hg_sq]
    linarith [Real.cos_sq_le_one (x 0), Real.sin_sq_le_one (x 1)]
  exact lipschitzOn_of_norm_mgradient_le hU hconv hdist hf hgrad

end Witnesses

end Riemannian
