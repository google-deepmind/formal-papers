/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.Connected
public import TauCeti.Geometry.Manifold.Riemannian.Distance
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Coordinates
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic
public import TauCeti.Geometry.Sphere.Connected

import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import TauCeti.Geometry.Manifold.ContMDiff.FiniteDimension
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Euclidean
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Gauss.Distance
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Distortion
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Expansion
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Hessian.ChainRule
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Geodesic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Metric
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Regularity
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Normal-Coordinate Hessian Expansions of the Distance and Half Squared-Distance Functions

This module establishes the local smoothness, center identities, and uniform quadratic/linear
Riemannian Hessian asymptotics of the half squared-distance function `q ↦ dist p q ^ 2 / 2` and
the distance function `dist p` on a sufficiently small normal ball around any point `p` of a
smooth (`∞`), boundaryless, finite-dimensional, Hausdorff Riemannian manifold `(M, g)`.

In normal coordinates `exp_p : U → exp_p '' U` centered at `p`, the function
`g(q) := ‖log_p q‖ ^ 2 / 2` has exact coordinate directional derivatives
`X_w g(exp_p v) = ⟪v, w⟫` and `X_u (X_w g)(exp_p v) = ⟪u, w⟫`, so the Levi-Civita Hessian
satisfies the exact normal-coordinate identity
`hessian I g (exp_p v) (d(exp_p)_v u) (d(exp_p)_v w) = ⟪u, w⟫ - ⟪v, Γ_p(v)(u, w)⟫`,
where `Γ_p(v)(u, w) = d(log_p)_{exp_p v}(∇_{X_u} X_w(exp_p v))` is smooth near `0` and vanishes at
`v = 0`. Combining the `O(‖v‖)` bound on `Γ_p(v)`, the `O(‖v‖ ^ 2)` expansion of the exponential
pullback metric, and uniform bi-Lipschitz distortion bounds on `d(exp_p)_v` yields the sharp
`O(dist(p, q) ^ 2)` Hessian estimate for `dist(p, ·) ^ 2 / 2`, and via `hessian_sq` the sharp
`O(dist(p, q))` estimate for `dist(p, ·)` away from `p`, all under standard Lean axioms.

## Main declarations

* `RiemannianGeometry.contMDiffOn_half_norm_sq_riemannianLog`,
  `RiemannianGeometry.mgradient_half_norm_sq_riemannianLog_self`,
  `RiemannianGeometry.hessian_half_norm_sq_riemannianLog_riemannianExp`,
  `RiemannianGeometry.hessian_half_norm_sq_riemannianLog_self`,
  `RiemannianGeometry.exists_normalBall_hessian_half_norm_sq_riemannianLog_sub_inner_le`:
  normal-coordinate smoothness, center gradient/Hessian, exact Hessian identity, and uniform
  `O(‖log_p q‖ ^ 2)` bilinear Hessian bound without requiring a global Riemannian metric space.
* `RiemannianGeometry.contMDiffOn_half_dist_sq`,
  `RiemannianGeometry.contMDiffAt_half_dist_sq`,
  `RiemannianGeometry.mgradient_half_dist_sq_self`,
  `RiemannianGeometry.hessian_half_dist_sq_self`,
  `RiemannianGeometry.exists_normalBall_hessian_half_dist_sq_sub_inner_le_bilin`,
  `RiemannianGeometry.exists_normalBall_hessian_half_dist_sq_sub_inner_le`:
  `C^∞` regularity of `q ↦ dist p q ^ 2 / 2` across the center `p` on any normal ball, exact
  vanishing gradient and metric-tensor Hessian at `p`, and uniform `O(dist p q ^ 2)` bilinear and
  quadratic Hessian asymptotics on a normal ball.
* `RiemannianGeometry.hessian_half_dist_sq_eq_of_ne`,
  `RiemannianGeometry.abs_hessian_dist_sub_le_of_abs_hessian_half_dist_sq_sub_le_bilin`,
  `RiemannianGeometry.abs_hessian_dist_sub_le_of_abs_hessian_half_dist_sq_sub_le`,
  `RiemannianGeometry.exists_normalBall_hessian_dist_sub_le`,
  `RiemannianGeometry.exists_normalBall_hessian_dist_expansion`:
  chain-rule transfer from `dist p ^ 2 / 2` to `dist p` off the center and the combined uniform
  normal-ball expansion theorem.
* `RiemannianGeometry.hessian_half_dist_sq_euclideanSpace_eq`,
  `RiemannianGeometry.hessian_dist_euclideanSpace_exact_witness`,
  `RiemannianGeometry.hessian_half_dist_sq_self_unitSphere_two`,
  `RiemannianGeometry.exists_normalBall_hessian_dist_expansion_unitSphere_two`,
  `RiemannianGeometry.hessian_half_dist_sq_unitSphere_two_sharpness_witness`:
  non-degenerate flat (`ℝ²`), positively curved (`S²`), and curved nonzero-error sharpness
  witnesses.

## References

* Yuhang Liu, *Almost Positive Sectional Curvature with Bounded Geometry on $S^2\times S^2$*,
  arXiv:2608.20888 (2026) (source licensed under CC BY 4.0).
-/

public noncomputable section

open Asymptotics Bundle CovariantDerivative Filter Manifold Metric Set TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology

namespace RiemannianGeometry

/-! ### 1. Normal-coordinate Hessian identity and `O(‖log_p q‖²)` estimate -/

section NormalCoordinatesBasic

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

private theorem hasFDerivAt_half_norm_sq {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (z : F) :
    HasFDerivAt (fun y : F ↦ ‖y‖ ^ 2 / 2) (innerSL ℝ z) z := by
  have hsq : HasFDerivAt (fun y : F ↦ ‖y‖ ^ 2) ((2 : ℝ) • innerSL ℝ z) z := by
    have hd : DifferentiableAt ℝ (fun y : F ↦ ‖y‖ ^ 2) z :=
      (contDiff_norm_sq ℝ (n := 2)).differentiable two_ne_zero z
    refine hd.hasFDerivAt.congr_fderiv ?_
    ext w
    simp [fderiv_norm_sq_apply]
  have hhalf := hsq.const_smul (2⁻¹ : ℝ)
  have hfun : ((2⁻¹ : ℝ) • fun y : F ↦ ‖y‖ ^ 2) = fun y : F ↦ ‖y‖ ^ 2 / 2 := by
    funext y
    simp [div_eq_inv_mul]
  rw [hfun] at hhalf
  refine hhalf.congr_fderiv ?_
  ext w
  simp [smul_smul]

private theorem mvfderiv_half_norm_sq_riemannianLog {p : M} {U : Set (TangentSpace I p)}
    (hU : IsNormalDomain I M p U) {q : M} (hq : q ∈ riemannianExp I M p '' U)
    (ξ : TangentSpace I q) :
    mvfderiv I (fun x ↦ ‖riemannianLog I M p U x‖ ^ 2 / 2) q ξ =
      inner ℝ (riemannianLog I M p U q) (mvfderiv I (riemannianLog I M p U) q ξ) := by
  have hlog : MDifferentiableAt I 𝓘(ℝ, TangentSpace I p) (riemannianLog I M p U) q :=
    hU.mdifferentiableAt_riemannianLog hq
  have hfd := hasFDerivAt_half_norm_sq (riemannianLog I M p U q)
  have hcomp := mvfderiv_comp_apply_of_differentiableAt (I := I)
    (φ := fun z : TangentSpace I p ↦ ‖z‖ ^ 2 / 2) hfd.differentiableAt hlog ξ
  simpa only [Function.comp_def, hfd.fderiv, innerSL_apply_apply] using hcomp

private theorem mvfderiv_riemannianLog_normalCoordinateField {p : M} {U : Set (TangentSpace I p)}
    (hU : IsNormalDomain I M p U) {q : M} (hq : q ∈ riemannianExp I M p '' U)
    (w : TangentSpace I p) :
    mvfderiv I (riemannianLog I M p U) q (normalCoordinateField I M p U w q) = w := by
  obtain ⟨v, hv, rfl⟩ := hq
  rw [hU.normalCoordinateField_riemannianExp hv,
    mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, NormedSpace.fromTangentSpace_apply]
  exact DFunLike.congr_fun (hU.mfderiv_riemannianLog_comp_mfderiv_riemannianExp hv) w

private theorem mvfderiv_half_norm_sq_riemannianLog_normalCoordinateField {p : M}
    {U : Set (TangentSpace I p)} (hU : IsNormalDomain I M p U) {q : M}
    (hq : q ∈ riemannianExp I M p '' U) (w : TangentSpace I p) :
    mvfderiv I (fun x ↦ ‖riemannianLog I M p U x‖ ^ 2 / 2) q
        (normalCoordinateField I M p U w q) =
      inner ℝ (riemannianLog I M p U q) w := by
  rw [mvfderiv_half_norm_sq_riemannianLog hU hq,
    mvfderiv_riemannianLog_normalCoordinateField hU hq]

private theorem hessian_congr_of_eventuallyEq {f g : M → ℝ} {q : M}
    (hf : ContMDiffAt I 𝓘(ℝ) 2 f q) (hg : ContMDiffAt I 𝓘(ℝ) 2 g q)
    (hfg : f =ᶠ[𝓝 q] g) (v w : TangentSpace I q) :
    hessian I f q v w = hessian I g q v w := by
  let _ : IsManifold I (1 + 1) M := IsManifold.of_le (n := ∞) (by simp)
  have hGf : MDiffAt (T% (mgradient I f)) q :=
    (contMDiffAt_mgradient (n := 1) (by simpa only [one_add_one_eq_two] using hf)).mdifferentiableAt
      one_ne_zero
  have hGg : MDiffAt (T% (mgradient I g)) q :=
    (contMDiffAt_mgradient (n := 1) (by simpa only [one_add_one_eq_two] using hg)).mdifferentiableAt
      one_ne_zero
  have hgrad_ev : mgradient I f =ᶠ[𝓝 q] mgradient I g := by
    filter_upwards [hfg.eventuallyEq_nhds] with x hx
    refine @ext_inner_right ℝ (TangentSpace I x) _ _ _ _ _ fun u ↦ ?_
    rw [inner_mgradient, inner_mgradient, hx.mvfderiv_eq]
  rw [I.hessian_eq_inner_leviCivitaConnection_mgradient,
    I.hessian_eq_inner_leviCivitaConnection_mgradient,
    (leviCivitaConnection I M).isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      hGf hGg Filter.univ_mem hgrad_ev]

/-- The half squared Riemannian logarithm `q ↦ ‖log_p q‖ ^ 2 / 2` is `C^∞` on the normal
neighborhood `exp_p '' U`, including at the center `p`. -/
theorem contMDiffOn_half_norm_sq_riemannianLog {p : M} {U : Set (TangentSpace I p)}
    (hU : IsNormalDomain I M p U) :
    ContMDiffOn I 𝓘(ℝ) ∞ (fun q ↦ ‖riemannianLog I M p U q‖ ^ 2 / 2)
      (riemannianExp I M p '' U) := by
  have hsq : ContMDiffOn I 𝓘(ℝ) ∞ (fun q ↦ ‖riemannianLog I M p U q‖ ^ 2)
      (riemannianExp I M p '' U) :=
    (contDiff_norm_sq ℝ).contMDiff.comp_contMDiffOn hU.contMDiffOn_riemannianLog
  exact hsq.div_const 2

/-- **Exact normal-coordinate Hessian identity for `q ↦ ‖log_p q‖ ^ 2 / 2`.**
On a normal domain `U` at `p`, for every `v ∈ U` and `u, w ∈ T_p M`,
`Hess(‖log_p ·‖² / 2)_{exp_p v}(d(exp_p)_v u, d(exp_p)_v w)` equals
`⟪u, w⟫ - ⟪v, d(log_p)(∇_{X_u} X_w)⟫`. -/
theorem hessian_half_norm_sq_riemannianLog_riemannianExp {p : M} {U : Set (TangentSpace I p)}
    (hU : IsNormalDomain I M p U) {v : TangentSpace I p} (hv : v ∈ U)
    (u w : TangentSpace I p) :
    hessian I (fun q ↦ ‖riemannianLog I M p U q‖ ^ 2 / 2) (riemannianExp I M p v)
        (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v u)
        (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v w) =
      inner ℝ u w -
        inner ℝ v (mvfderiv I (riemannianLog I M p U) (riemannianExp I M p v)
          ((leviCivitaConnection I M) (normalCoordinateField I M p U w) (riemannianExp I M p v)
            (normalCoordinateField I M p U u (riemannianExp I M p v)))) := by
  set q := riemannianExp I M p v
  have hq : q ∈ riemannianExp I M p '' U := mem_image_of_mem _ hv
  have hg2 : ContMDiffAt I 𝓘(ℝ) 2 (fun x ↦ ‖riemannianLog I M p U x‖ ^ 2 / 2) q :=
    ((contMDiffOn_half_norm_sq_riemannianLog hU).contMDiffAt
      (hU.isOpen_image.mem_nhds hq)).of_le (by simp)
  have hXw : MDiffAt (T% (normalCoordinateField I M p U w)) q :=
    hU.mdifferentiableAt_normalCoordinateField w hq
  have hformula := hessian_apply_eq_mvfderiv_sub q hg2
    (normalCoordinateField I M p U u) (normalCoordinateField I M p U w) hXw
  rw [hU.normalCoordinateField_riemannianExp hv u,
    hU.normalCoordinateField_riemannianExp hv w] at hformula
  have hev : (fun y ↦ mvfderiv I (fun x ↦ ‖riemannianLog I M p U x‖ ^ 2 / 2) y
        (normalCoordinateField I M p U w y)) =ᶠ[𝓝 q]
      fun y ↦ inner ℝ (riemannianLog I M p U y) w := by
    filter_upwards [hU.isOpen_image.mem_nhds hq] with y hy
    exact mvfderiv_half_norm_sq_riemannianLog_normalCoordinateField hU hy w
  have hfirst : mvfderiv I (fun y ↦ mvfderiv I (fun x ↦ ‖riemannianLog I M p U x‖ ^ 2 / 2) y
        (normalCoordinateField I M p U w y)) q
        (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v u) =
      inner ℝ u w := by
    rw [hev.mvfderiv_eq]
    have hlin : HasFDerivAt (fun z : TangentSpace I p ↦ inner ℝ z w)
        ((innerSL ℝ).flip w) (riemannianLog I M p U q) :=
      ((innerSL ℝ).flip w).hasFDerivAt
    have hcomp := mvfderiv_comp_apply_of_differentiableAt (I := I)
      (φ := fun z : TangentSpace I p ↦ inner ℝ z w) hlin.differentiableAt
      (hU.mdifferentiableAt_riemannianLog hq)
      (normalCoordinateField I M p U u q)
    rw [hU.normalCoordinateField_riemannianExp hv u] at hcomp
    have hlog_u := mvfderiv_riemannianLog_normalCoordinateField hU hq u
    rw [hU.normalCoordinateField_riemannianExp hv u] at hlog_u
    simpa only [Function.comp_def, hlin.fderiv, ContinuousLinearMap.flip_apply,
      innerSL_apply_apply, hlog_u] using hcomp
  have hsecond : mvfderiv I (fun x ↦ ‖riemannianLog I M p U x‖ ^ 2 / 2) q
      ((leviCivitaConnection I M) (normalCoordinateField I M p U w) q
        (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v u)) =
      inner ℝ v (mvfderiv I (riemannianLog I M p U) q
        ((leviCivitaConnection I M) (normalCoordinateField I M p U w) q
          (normalCoordinateField I M p U u q))) := by
    rw [mvfderiv_half_norm_sq_riemannianLog hU hq, hU.riemannianLog_riemannianExp hv,
      hU.normalCoordinateField_riemannianExp hv u]
  rw [hformula, hfirst, hsecond]

end NormalCoordinatesBasic

section NormalCoordinatesExpansion

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- Cached normed-group structure on `T_p M →L[ℝ] T_p M` to keep operator-space synthesis
fast in nested bilinear-map estimates. -/
local instance instNormedAddCommGroupNormalHessianEnd (p : M) :
    NormedAddCommGroup (TangentSpace I p →L[ℝ] TangentSpace I p) :=
  inferInstance

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- Cached normed-space structure on `T_p M →L[ℝ] T_p M` alongside its norm. -/
local instance instNormedSpaceNormalHessianEnd (p : M) :
    NormedSpace ℝ (TangentSpace I p →L[ℝ] TangentSpace I p) :=
  inferInstance

/-- At the center `p` of a normal domain `U`, the Riemannian gradient of
`q ↦ ‖log_p q‖ ^ 2 / 2` vanishes. -/
theorem mgradient_half_norm_sq_riemannianLog_self {p : M} {U : Set (TangentSpace I p)}
    (hU : IsNormalDomain I M p U) :
    mgradient I (fun q ↦ ‖riemannianLog I M p U q‖ ^ 2 / 2) p = 0 := by
  rw [mgradient_eq_zero_iff]
  ext v
  rw [mvfderiv_half_norm_sq_riemannianLog hU hU.self_mem_image, hU.riemannianLog_self,
    inner_zero_left, zero_apply]

/-- At the center `p` of a normal domain `U`, the Riemannian Hessian of
`q ↦ ‖log_p q‖ ^ 2 / 2` equals the metric inner product `inner ℝ v w`. -/
theorem hessian_half_norm_sq_riemannianLog_self {p : M} {U : Set (TangentSpace I p)}
    (hU : IsNormalDomain I M p U) (v w : TangentSpace I p) :
    hessian I (fun q ↦ ‖riemannianLog I M p U q‖ ^ 2 / 2) p v w = inner ℝ v w := by
  have h0 := hessian_half_norm_sq_riemannianLog_riemannianExp hU hU.zero_mem v w
  rw [inner_zero_left, sub_zero] at h0
  have htr : ∀ (q : M) (hq : q = p) (ξ η : TangentSpace I q),
      HEq ξ v → HEq η w →
      hessian I (fun x ↦ ‖riemannianLog I M p U x‖ ^ 2 / 2) q ξ η = inner ℝ v w →
      hessian I (fun x ↦ ‖riemannianLog I M p U x‖ ^ 2 / 2) p v w = inner ℝ v w := by
    intro q hq ξ η hξ hη h
    subst hq
    rw [eq_of_heq hξ, eq_of_heq hη] at h
    exact h
  exact htr (riemannianExp I M p 0) (riemannianExp_zero p)
    (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) 0 v)
    (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) 0 w)
    (by
      rw [mfderiv_riemannianExp_apply_zero]
      exact TauCeti.heq_tangentSpaceCast (riemannianExp_zero p).symm v)
    (by
      rw [mfderiv_riemannianExp_apply_zero]
      exact TauCeti.heq_tangentSpaceCast (riemannianExp_zero p).symm w)
    h0

/-- The Christoffel bilinear map in normal coordinates at `p` relative to a normal domain `U`,
extended by zero outside `U`. For `v ∈ U`, it sends `(u, w)` to
`d(log_p)_{exp_p v}(∇_{X_u} X_w(exp_p v))`. -/
private def normalCoordChristoffel {p : M} {U : Set (TangentSpace I p)}
    (hU : IsNormalDomain I M p U) (v : TangentSpace I p) :
    TangentSpace I p →L[ℝ] TangentSpace I p →L[ℝ] TangentSpace I p := by
  classical
  exact if hv : v ∈ U then
    LinearMap.toContinuousLinearMap
      { toFun := fun u ↦
          LinearMap.toContinuousLinearMap
            { toFun := fun w ↦
                mvfderiv I (riemannianLog I M p U) (riemannianExp I M p v)
                  ((leviCivitaConnection I M) (normalCoordinateField I M p U w)
                    (riemannianExp I M p v)
                    (normalCoordinateField I M p U u (riemannianExp I M p v)))
              map_add' := fun w₁ w₂ ↦ by
                have hq : riemannianExp I M p v ∈ riemannianExp I M p '' U :=
                  mem_image_of_mem _ hv
                rw [normalCoordinateField_add,
                  (leviCivitaConnection I M).isCovariantDerivativeOnUniv.add
                    (hU.mdifferentiableAt_normalCoordinateField w₁ hq)
                    (hU.mdifferentiableAt_normalCoordinateField w₂ hq),
                  add_apply, map_add]
              map_smul' := fun c w ↦ by
                have hq : riemannianExp I M p v ∈ riemannianExp I M p '' U :=
                  mem_image_of_mem _ hv
                have hsmul : c • normalCoordinateField I M p U w =
                    (fun _ : M ↦ c) • normalCoordinateField I M p U w := rfl
                have hleib := (leviCivitaConnection I M).isCovariantDerivativeOnUniv.leibniz
                  (hU.mdifferentiableAt_normalCoordinateField w hq)
                  (mdifferentiableAt_const (c := c))
                rw [normalCoordinateField_smul, hsmul, hleib,
                  add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
                  mvfderiv_const, zero_apply, zero_smul, add_zero, map_smul, RingHom.id_apply] }
        map_add' := fun u₁ u₂ ↦ by
          ext w
          simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
            add_apply, normalCoordinateField_add, Pi.add_apply, map_add]
        map_smul' := fun c u ↦ by
          ext w
          simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
            smul_apply, normalCoordinateField_smul, Pi.smul_apply, map_smul, RingHom.id_apply] }
  else 0

omit [I.Boundaryless] [T2Space M] in
private theorem normalCoordChristoffel_apply {p : M} {U : Set (TangentSpace I p)}
    (hU : IsNormalDomain I M p U) {v : TangentSpace I p} (hv : v ∈ U)
    (u w : TangentSpace I p) :
    normalCoordChristoffel hU v u w =
      mvfderiv I (riemannianLog I M p U) (riemannianExp I M p v)
        ((leviCivitaConnection I M) (normalCoordinateField I M p U w) (riemannianExp I M p v)
          (normalCoordinateField I M p U u (riemannianExp I M p v))) := by
  simp only [normalCoordChristoffel, hv, ↓reduceDIte, LinearMap.coe_toContinuousLinearMap']
  rfl

private theorem normalCoordChristoffel_zero {p : M} {U : Set (TangentSpace I p)}
    (hU : IsNormalDomain I M p U) :
    normalCoordChristoffel hU 0 = 0 := by
  ext u w
  rw [normalCoordChristoffel_apply hU hU.zero_mem u w, riemannianExp_zero,
    hU.leviCivitaConnection_normalCoordinateField_self w, zero_apply, map_zero, zero_apply,
    zero_apply]

private theorem contDiffAt_normalCoordChristoffel {p : M} {U : Set (TangentSpace I p)}
    (hU : IsNormalDomain I M p U) :
    ContDiffAt ℝ ∞ (normalCoordChristoffel hU) 0 := by
  apply contMDiffAt_iff_contDiffAt.mp
  apply contMDiffAt_clm_apply.mpr
  intro u
  apply contMDiffAt_clm_apply.mpr
  intro w
  have : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  have hcov := contMDiffOn_leviCivitaConnection (I := I) (n := ∞) (m := ∞) (k := ∞)
    hU.isOpen_image (by simp) (by simp) (by simpa using hU.contMDiffOn_normalCoordinateField w)
  have hfield := hcov.clm_bundle_apply (hU.contMDiffOn_normalCoordinateField u)
  have hlogfield := hU.contMDiffOn_riemannianLog.contMDiffOn_mvfderiv_apply hU.isOpen_image
    hfield (by simp)
  have hcomp : ContMDiffAt 𝓘(ℝ, TangentSpace I p) 𝓘(ℝ, TangentSpace I p) ∞
      (fun v ↦ mvfderiv I (riemannianLog I M p U) (riemannianExp I M p v)
        ((leviCivitaConnection I M) (normalCoordinateField I M p U w) (riemannianExp I M p v)
          (normalCoordinateField I M p U u (riemannianExp I M p v)))) 0 :=
    (hlogfield.contMDiffAt (by
      rw [riemannianExp_zero]
      exact hU.isOpen_image.mem_nhds hU.self_mem_image)).comp 0
      (contMDiffAt_riemannianExp (I := I) (zero_mem_expDomain p))
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [hU.isOpen.mem_nhds hU.zero_mem] with v hv
  exact normalCoordChristoffel_apply hU hv u w

private theorem exists_normalCoordChristoffel_bound {p : M} {U : Set (TangentSpace I p)}
    (hU : IsNormalDomain I M p U) :
    ∃ r > 0, ∃ C > 0, ∀ v ∈ Metric.ball (0 : TangentSpace I p) r,
      ‖normalCoordChristoffel hU v‖ ≤ C * ‖v‖ := by
  have hO := ((contDiffAt_normalCoordChristoffel hU).differentiableAt (by simp)).isBigO_sub
  obtain ⟨C, hC, hb⟩ := isBigO_iff'.mp hO
  simp only [sub_zero, normalCoordChristoffel_zero] at hb
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp hb
  exact ⟨r, hr, C, hC, fun v hv ↦ hball v hv⟩

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- Cached normed-group structure on `T_p M →L[ℝ] T_p M →L[ℝ] T_p M`. -/
local instance instNormedAddCommGroupNormalHessianBilin (p : M) :
    NormedAddCommGroup (TangentSpace I p →L[ℝ] TangentSpace I p →L[ℝ] TangentSpace I p) :=
  inferInstance

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- Cached normed-space structure on `T_p M →L[ℝ] T_p M →L[ℝ] T_p M`. -/
local instance instNormedSpaceNormalHessianBilin (p : M) :
    NormedSpace ℝ (TangentSpace I p →L[ℝ] TangentSpace I p →L[ℝ] TangentSpace I p) :=
  inferInstance

private theorem exists_abs_riemannianExpPullbackMetric_sub_inner_le (p : M) :
    ∃ r > 0, ∃ C > 0, ∀ v ∈ Metric.ball (0 : TangentSpace I p) r,
      ∀ u w : TangentSpace I p,
        |inner ℝ (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v u)
            (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v w) - inner ℝ u w| ≤
          C * ‖v‖ ^ 2 * ‖u‖ * ‖w‖ := by
  obtain ⟨r, hr, C₃, hC₃, -, hcurv_bd⟩ := exists_abs_inner_mfderiv_riemannianExp_sub_le (I := I) p
  let R : TangentSpace I p →L[ℝ] TangentSpace I p →L[ℝ] TangentSpace I p →L[ℝ] TangentSpace I p :=
    LinearMap.toContinuousLinearMap
      (LinearMap.toContinuousLinearMap.toLinearMap.comp
        (((leviCivitaConnection I M).curvatureTensor p).compr₂
          LinearMap.toContinuousLinearMap.toLinearMap))
  have hR_apply : ∀ a b c : TangentSpace I p,
      R a b c = (leviCivitaConnection I M).curvatureTensor p a b c := fun a b c ↦ by
    simp only [R, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_comp,
      LinearEquiv.coe_toLinearMap, Function.comp_apply, LinearMap.compr₂_apply]
  refine ⟨r, hr, C₃ * r + (1 / 3 : ℝ) * ‖R‖ + 1, by positivity, fun v hv u w ↦ ?_⟩
  have hv_lt : ‖v‖ < r := mem_ball_zero_iff.mp hv
  have h1 := hcurv_bd v hv u w
  have h2 : |(1 / 3 : ℝ) * inner ℝ ((leviCivitaConnection I M).curvatureTensor p u v v) w| ≤
      (1 / 3 : ℝ) * ‖R‖ * ‖v‖ ^ 2 * ‖u‖ * ‖w‖ := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3)]
    have hinner : |inner ℝ ((leviCivitaConnection I M).curvatureTensor p u v v) w| ≤
        ‖R u v v‖ * ‖w‖ := by
      rw [← hR_apply u v v]
      exact abs_real_inner_le_norm _ _
    have hop : ‖R u v v‖ ≤ ‖R‖ * ‖u‖ * ‖v‖ * ‖v‖ := by
      calc
        ‖R u v v‖ ≤ ‖R u v‖ * ‖v‖ := (R u v).le_opNorm v
        _ ≤ (‖R u‖ * ‖v‖) * ‖v‖ := mul_le_mul_of_nonneg_right ((R u).le_opNorm v) (norm_nonneg v)
        _ ≤ ((‖R‖ * ‖u‖) * ‖v‖) * ‖v‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (R.le_opNorm u) (norm_nonneg v)) (norm_nonneg v)
        _ = ‖R‖ * ‖u‖ * ‖v‖ * ‖v‖ := by ring
    have hmul := mul_le_mul_of_nonneg_right hop (norm_nonneg w)
    have hcomb : |inner ℝ ((leviCivitaConnection I M).curvatureTensor p u v v) w| ≤
        ‖R‖ * ‖v‖ ^ 2 * ‖u‖ * ‖w‖ := by
      calc
        |inner ℝ ((leviCivitaConnection I M).curvatureTensor p u v v) w|
            ≤ ‖R u v v‖ * ‖w‖ := hinner
        _ ≤ ‖R‖ * ‖u‖ * ‖v‖ * ‖v‖ * ‖w‖ := hmul
        _ = ‖R‖ * ‖v‖ ^ 2 * ‖u‖ * ‖w‖ := by ring
    nlinarith
  have hsplit :
      inner ℝ (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v u)
          (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v w) - inner ℝ u w =
        (inner ℝ (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v u)
            (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v w) - inner ℝ u w +
          (1 / 3 : ℝ) * inner ℝ ((leviCivitaConnection I M).curvatureTensor p u v v) w) -
          (1 / 3 : ℝ) * inner ℝ ((leviCivitaConnection I M).curvatureTensor p u v v) w := by
    ring
  have htri :
      |inner ℝ (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v u)
          (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v w) - inner ℝ u w| ≤
        C₃ * ‖v‖ ^ 3 * ‖u‖ * ‖w‖ + (1 / 3 : ℝ) * ‖R‖ * ‖v‖ ^ 2 * ‖u‖ * ‖w‖ := by
    rw [hsplit]
    exact (abs_sub _ _).trans (add_le_add h1 h2)
  have hcube : C₃ * ‖v‖ ^ 3 * ‖u‖ * ‖w‖ ≤ C₃ * r * ‖v‖ ^ 2 * ‖u‖ * ‖w‖ := by
    have hnonneg : 0 ≤ ‖v‖ ^ 2 * ‖u‖ * ‖w‖ := by positivity
    have : C₃ * ‖v‖ ^ 3 * ‖u‖ * ‖w‖ = (C₃ * ‖v‖) * (‖v‖ ^ 2 * ‖u‖ * ‖w‖) := by ring
    rw [this]
    have : C₃ * r * ‖v‖ ^ 2 * ‖u‖ * ‖w‖ = (C₃ * r) * (‖v‖ ^ 2 * ‖u‖ * ‖w‖) := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv_lt.le hC₃.le) hnonneg
  have hnn : 0 ≤ ‖v‖ ^ 2 * ‖u‖ * ‖w‖ := by positivity
  nlinarith

/-- **Uniform `O(‖log_p q‖²)` bilinear Hessian bound on a normal neighborhood.**
Every point `p` admits a normal ball `Metric.ball 0 r₀ ⊆ T_p M` and a constant `C > 0` such that
throughout `exp_p '' Metric.ball 0 r₀`,
`|Hess(‖log_p ·‖² / 2)_q(v, w) - ⟪v, w⟫| ≤ C * ‖log_p q‖² * ‖v‖ * ‖w‖`. -/
theorem exists_normalBall_hessian_half_norm_sq_riemannianLog_sub_inner_le (p : M) :
    ∃ r₀ > 0, ∃ C > 0, IsNormalDomain I M p (Metric.ball 0 r₀) ∧
      ∀ q ∈ riemannianExp I M p '' Metric.ball 0 r₀, ∀ v w : TangentSpace I q,
        |hessian I (fun x ↦ ‖riemannianLog I M p (Metric.ball 0 r₀) x‖ ^ 2 / 2) q v w -
            inner ℝ v w| ≤
          C * ‖riemannianLog I M p (Metric.ball 0 r₀) q‖ ^ 2 * ‖v‖ * ‖w‖ := by
  obtain ⟨r₁, hr₁, hU₁, -, hlog_bd⟩ :=
    exists_isNormalDomain_ball_norm_mfderiv_bounds (I := I) (M := M) p (c := 2) one_lt_two
  obtain ⟨r₂, hr₂, C₂, hC₂, hΓ_bd⟩ := exists_normalCoordChristoffel_bound hU₁
  obtain ⟨r₃, hr₃, C₃, hC₃, hG_bd⟩ := exists_abs_riemannianExpPullbackMetric_sub_inner_le (I := I) p
  set r₀ := min r₁ (min r₂ r₃)
  have hr₀ : 0 < r₀ := lt_min hr₁ (lt_min hr₂ hr₃)
  have hsub₁ : Metric.ball (0 : TangentSpace I p) r₀ ⊆ Metric.ball 0 r₁ :=
    Metric.ball_subset_ball (min_le_left _ _)
  have hsub₂ : Metric.ball (0 : TangentSpace I p) r₀ ⊆ Metric.ball 0 r₂ :=
    Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _))
  have hsub₃ : Metric.ball (0 : TangentSpace I p) r₀ ⊆ Metric.ball 0 r₃ :=
    Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _))
  have hU₀ : IsNormalDomain I M p (Metric.ball 0 r₀) := hU₁.ball hsub₁ hr₀
  refine ⟨r₀, hr₀, 4 * (C₃ + C₂), by positivity, hU₀, fun q hq v w ↦ ?_⟩
  obtain ⟨z, hz₀, rfl⟩ := hq
  have hz₁ : z ∈ Metric.ball (0 : TangentSpace I p) r₁ := hsub₁ hz₀
  have hq₁ : riemannianExp I M p z ∈ riemannianExp I M p '' Metric.ball 0 r₁ :=
    mem_image_of_mem _ hz₁
  have hq₀ : riemannianExp I M p z ∈ riemannianExp I M p '' Metric.ball 0 r₀ :=
    mem_image_of_mem _ hz₀
  have hlog_ev : (fun x ↦ ‖riemannianLog I M p (Metric.ball 0 r₀) x‖ ^ 2 / 2) =ᶠ[
      𝓝 (riemannianExp I M p z)]
      fun x ↦ ‖riemannianLog I M p (Metric.ball 0 r₁) x‖ ^ 2 / 2 := by
    filter_upwards [hU₀.isOpen_image.mem_nhds hq₀] with x hx
    obtain ⟨y, hy₀, rfl⟩ := hx
    rw [hU₀.riemannianLog_riemannianExp hy₀, hU₁.riemannianLog_riemannianExp (hsub₁ hy₀)]
  have hf₀ : ContMDiffAt I 𝓘(ℝ) 2
      (fun x ↦ ‖riemannianLog I M p (Metric.ball 0 r₀) x‖ ^ 2 / 2) (riemannianExp I M p z) :=
    ((contMDiffOn_half_norm_sq_riemannianLog hU₀).contMDiffAt
      (hU₀.isOpen_image.mem_nhds hq₀)).of_le (by simp)
  have hf₁ : ContMDiffAt I 𝓘(ℝ) 2
      (fun x ↦ ‖riemannianLog I M p (Metric.ball 0 r₁) x‖ ^ 2 / 2) (riemannianExp I M p z) :=
    ((contMDiffOn_half_norm_sq_riemannianLog hU₁).contMDiffAt
      (hU₁.isOpen_image.mem_nhds hq₁)).of_le (by simp)
  rw [hessian_congr_of_eventuallyEq hf₀ hf₁ hlog_ev v w, hU₀.riemannianLog_riemannianExp hz₀]
  set u : TangentSpace I p := mfderiv I 𝓘(ℝ, TangentSpace I p)
    (riemannianLog I M p (Metric.ball 0 r₁)) (riemannianExp I M p z) v
  set u' : TangentSpace I p := mfderiv I 𝓘(ℝ, TangentSpace I p)
    (riemannianLog I M p (Metric.ball 0 r₁)) (riemannianExp I M p z) w
  have hv_eq : mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) z u = v :=
    DFunLike.congr_fun (hU₁.mfderiv_riemannianExp_comp_mfderiv_riemannianLog hz₁) v
  have hw_eq : mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) z u' = w :=
    DFunLike.congr_fun (hU₁.mfderiv_riemannianExp_comp_mfderiv_riemannianLog hz₁) w
  have hu_le : ‖u‖ ≤ 2 * ‖v‖ := (hlog_bd _ hq₁ v).2
  have hu'_le : ‖u'‖ ≤ 2 * ‖w‖ := (hlog_bd _ hq₁ w).2
  have hident := hessian_half_norm_sq_riemannianLog_riemannianExp hU₁ hz₁ u u'
  rw [hv_eq, hw_eq] at hident
  have hdiff :
      hessian I (fun x ↦ ‖riemannianLog I M p (Metric.ball 0 r₁) x‖ ^ 2 / 2)
          (riemannianExp I M p z) v w - inner ℝ v w =
        -(inner ℝ (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) z u)
            (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) z u') - inner ℝ u u') -
          inner ℝ z (normalCoordChristoffel hU₁ z u u') := by
    rw [hident, hv_eq, hw_eq, normalCoordChristoffel_apply hU₁ hz₁ u u']
    ring
  have hterm₁ := hG_bd z (hsub₃ hz₀) u u'
  have hterm₂ : |inner ℝ z (normalCoordChristoffel hU₁ z u u')| ≤
      C₂ * ‖z‖ ^ 2 * ‖u‖ * ‖u'‖ := by
    calc
      |inner ℝ z (normalCoordChristoffel hU₁ z u u')|
          ≤ ‖z‖ * ‖normalCoordChristoffel hU₁ z u u'‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖z‖ * (‖normalCoordChristoffel hU₁ z‖ * ‖u‖ * ‖u'‖) :=
          mul_le_mul_of_nonneg_left ((normalCoordChristoffel hU₁ z).le_opNorm₂ u u') (norm_nonneg z)
      _ ≤ ‖z‖ * (C₂ * ‖z‖ * ‖u‖ * ‖u'‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (hΓ_bd z (hsub₂ hz₀)) (norm_nonneg u)) (norm_nonneg u'))
            (norm_nonneg z)
      _ = C₂ * ‖z‖ ^ 2 * ‖u‖ * ‖u'‖ := by ring
  have hsum :
      |hessian I (fun x ↦ ‖riemannianLog I M p (Metric.ball 0 r₁) x‖ ^ 2 / 2)
          (riemannianExp I M p z) v w - inner ℝ v w| ≤
        (C₃ + C₂) * ‖z‖ ^ 2 * ‖u‖ * ‖u'‖ := by
    rw [hdiff]
    have htri := abs_sub
      (-(inner ℝ (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) z u)
          (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) z u') - inner ℝ u u'))
      (inner ℝ z (normalCoordChristoffel hU₁ z u u'))
    rw [abs_neg] at htri
    linarith
  have hprod : ‖u‖ * ‖u'‖ ≤ 4 * ‖v‖ * ‖w‖ := by
    have := mul_le_mul hu_le hu'_le (norm_nonneg u') (by positivity)
    linarith
  calc
    |hessian I (fun x ↦ ‖riemannianLog I M p (Metric.ball 0 r₁) x‖ ^ 2 / 2)
        (riemannianExp I M p z) v w - inner ℝ v w|
        ≤ (C₃ + C₂) * ‖z‖ ^ 2 * (‖u‖ * ‖u'‖) := by linarith
    _ ≤ (C₃ + C₂) * ‖z‖ ^ 2 * (4 * ‖v‖ * ‖w‖) :=
        mul_le_mul_of_nonneg_left hprod (by positivity)
    _ = 4 * (C₃ + C₂) * ‖z‖ ^ 2 * ‖v‖ * ‖w‖ := by ring

end NormalCoordinatesExpansion

/-! ### 2. Half squared-distance smoothness, center identities, and `O(dist²)` Hessian expansion -/

section HalfDistSq

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

private theorem mem_image_riemannianExp_ball {p z : M} {r : ℝ}
    (hU : IsNormalDomain I M p (Metric.ball 0 r)) (hz : z ∈ Metric.ball p r) :
    z ∈ riemannianExp I M p '' Metric.ball 0 r := by
  rw [hU.image_riemannianExp_ball Subset.rfl, Metric.mem_eball', edist_dist]
  have hdist : dist p z < r := by simpa only [dist_comm] using Metric.mem_ball.mp hz
  exact (ENNReal.ofReal_lt_ofReal_iff (dist_nonneg.trans_lt hdist)).mpr hdist

private theorem norm_riemannianLog_eq_dist_ball {p z : M} {r : ℝ}
    (hU : IsNormalDomain I M p (Metric.ball 0 r)) (hz : z ∈ Metric.ball p r) :
    ‖riemannianLog I M p (Metric.ball 0 r) z‖ = dist p z := by
  have hz_img := mem_image_riemannianExp_ball hU hz
  have hed := hU.edist_eq_enorm_riemannianLog_of_mem_ball Subset.rfl hz_img
  rw [dist_edist, hed, toReal_eNorm]

private theorem contMDiffAt_dist_of_ne_ball {p z : M} {r : ℝ}
    (hU : IsNormalDomain I M p (Metric.ball 0 r)) (hz : z ∈ Metric.ball p r) (hnez : z ≠ p) :
    ContMDiffAt I 𝓘(ℝ) ∞ (dist p) z := by
  have hz_img := mem_image_riemannianExp_ball hU hz
  have hv_ne : riemannianLog I M p (Metric.ball 0 r) z ≠ 0 := by
    intro h0
    have hd : dist p z = 0 := by
      rw [← norm_riemannianLog_eq_dist_ball hU hz, h0, norm_zero]
    exact hnez (dist_eq_zero.mp hd).symm
  have hlog : ContMDiffAt I 𝓘(ℝ, TangentSpace I p) ∞ (riemannianLog I M p (Metric.ball 0 r)) z :=
    hU.contMDiffOn_riemannianLog.contMDiffAt (hU.isOpen_image.mem_nhds hz_img)
  have hnorm : ContMDiffAt I 𝓘(ℝ) ∞ (fun q ↦ ‖riemannianLog I M p (Metric.ball 0 r) q‖) z :=
    (contDiffAt_norm ℝ hv_ne).contMDiffAt.comp z hlog
  refine hnorm.congr_of_eventuallyEq ?_
  filter_upwards [Metric.isOpen_ball.mem_nhds hz] with q hq
  exact (norm_riemannianLog_eq_dist_ball hU hq).symm

/-- On any normal ball `Metric.ball p r`, the half squared-distance function
`q ↦ dist p q ^ 2 / 2` is `C^∞` throughout the entire ball, including at the center `p`. -/
theorem contMDiffOn_half_dist_sq {p : M} {r : ℝ}
    (hU : IsNormalDomain I M p (Metric.ball 0 r)) :
    ContMDiffOn I 𝓘(ℝ) ∞ (fun q ↦ dist p q ^ 2 / 2) (Metric.ball p r) := by
  refine ((contMDiffOn_half_norm_sq_riemannianLog hU).mono
    fun _ hq ↦ mem_image_riemannianExp_ball hU hq).congr fun q hq ↦ ?_
  rw [norm_riemannianLog_eq_dist_ball hU hq]

/-- At any point `q` of a normal ball `Metric.ball p r` (including `q = p`), the half
squared-distance function `x ↦ dist p x ^ 2 / 2` is `C^∞` at `q`. -/
theorem contMDiffAt_half_dist_sq {p q : M} {r : ℝ}
    (hU : IsNormalDomain I M p (Metric.ball 0 r)) (hq : q ∈ Metric.ball p r) :
    ContMDiffAt I 𝓘(ℝ) ∞ (fun x ↦ dist p x ^ 2 / 2) q :=
  (contMDiffOn_half_dist_sq hU).contMDiffAt (Metric.isOpen_ball.mem_nhds hq)

/-- At the base point `p`, the Riemannian gradient of `q ↦ dist p q ^ 2 / 2` vanishes. -/
theorem mgradient_half_dist_sq_self (p : M) :
    mgradient I (fun q ↦ dist p q ^ 2 / 2) p = 0 := by
  obtain ⟨r, hr, hU⟩ := exists_isNormalDomain_ball (I := I) (M := M) p
  have hev : (fun q ↦ dist p q ^ 2 / 2) =ᶠ[𝓝 p]
      fun q ↦ ‖riemannianLog I M p (Metric.ball 0 r) q‖ ^ 2 / 2 := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr)] with q hq
    rw [norm_riemannianLog_eq_dist_ball hU hq]
  have hgrad_eq : mgradient I (fun q ↦ dist p q ^ 2 / 2) p =
      mgradient I (fun q ↦ ‖riemannianLog I M p (Metric.ball 0 r) q‖ ^ 2 / 2) p := by
    refine @ext_inner_right ℝ (TangentSpace I p) _ _ _ _ _ fun v ↦ ?_
    rw [inner_mgradient, inner_mgradient, hev.mvfderiv_eq]
  rw [hgrad_eq, mgradient_half_norm_sq_riemannianLog_self hU]

/-- At the base point `p`, the Riemannian Hessian of `q ↦ dist p q ^ 2 / 2` is the metric inner
product `inner ℝ v w`. -/
theorem hessian_half_dist_sq_self (p : M) (v w : TangentSpace I p) :
    hessian I (fun q ↦ dist p q ^ 2 / 2) p v w = inner ℝ v w := by
  obtain ⟨r, hr, hU⟩ := exists_isNormalDomain_ball (I := I) (M := M) p
  have hp : p ∈ Metric.ball p r := Metric.mem_ball_self hr
  have hev : (fun q ↦ dist p q ^ 2 / 2) =ᶠ[𝓝 p]
      fun q ↦ ‖riemannianLog I M p (Metric.ball 0 r) q‖ ^ 2 / 2 := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hp] with q hq
    rw [norm_riemannianLog_eq_dist_ball hU hq]
  have hf2 : ContMDiffAt I 𝓘(ℝ) 2 (fun q ↦ dist p q ^ 2 / 2) p :=
    (contMDiffAt_half_dist_sq hU hp).of_le (by simp)
  have hg2 : ContMDiffAt I 𝓘(ℝ) 2
      (fun q ↦ ‖riemannianLog I M p (Metric.ball 0 r) q‖ ^ 2 / 2) p :=
    ((contMDiffOn_half_norm_sq_riemannianLog hU).contMDiffAt
      (hU.isOpen_image.mem_nhds hU.self_mem_image)).of_le (by simp)
  rw [hessian_congr_of_eventuallyEq hf2 hg2 hev v w,
    hessian_half_norm_sq_riemannianLog_self hU v w]

/-- **Uniform `O(dist²)` bilinear Hessian expansion of `q ↦ dist p q ^ 2 / 2` on a normal ball.**
For every point `p : M`, there exist `r₀ > 0` and `C > 0` such that `Metric.ball 0 r₀` is a normal
domain at `p` and for all `q ∈ Metric.ball p r₀` and `v, w : TangentSpace I q`,
`|hessian I (fun x ↦ dist p x ^ 2 / 2) q v w - inner ℝ v w| ≤ C * dist p q ^ 2 * ‖v‖ * ‖w‖`. -/
theorem exists_normalBall_hessian_half_dist_sq_sub_inner_le_bilin (p : M) :
    ∃ r₀ > 0, ∃ C > 0, IsNormalDomain I M p (Metric.ball 0 r₀) ∧
      ∀ q ∈ Metric.ball p r₀, ∀ v w : TangentSpace I q,
        |hessian I (fun x ↦ dist p x ^ 2 / 2) q v w - inner ℝ v w| ≤
          C * dist p q ^ 2 * ‖v‖ * ‖w‖ := by
  obtain ⟨r₀, hr₀, C, hC, hU, hbound⟩ :=
    exists_normalBall_hessian_half_norm_sq_riemannianLog_sub_inner_le (I := I) p
  refine ⟨r₀, hr₀, C, hC, hU, fun q hq v w ↦ ?_⟩
  have hq_img := mem_image_riemannianExp_ball hU hq
  have hev : (fun x ↦ dist p x ^ 2 / 2) =ᶠ[𝓝 q]
      fun x ↦ ‖riemannianLog I M p (Metric.ball 0 r₀) x‖ ^ 2 / 2 := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hq] with x hx
    rw [norm_riemannianLog_eq_dist_ball hU hx]
  have hf2 : ContMDiffAt I 𝓘(ℝ) 2 (fun x ↦ dist p x ^ 2 / 2) q :=
    (contMDiffAt_half_dist_sq hU hq).of_le (by simp)
  have hg2 : ContMDiffAt I 𝓘(ℝ) 2
      (fun x ↦ ‖riemannianLog I M p (Metric.ball 0 r₀) x‖ ^ 2 / 2) q :=
    ((contMDiffOn_half_norm_sq_riemannianLog hU).contMDiffAt
      (hU.isOpen_image.mem_nhds hq_img)).of_le (by simp)
  rw [hessian_congr_of_eventuallyEq hf2 hg2 hev v w, ← norm_riemannianLog_eq_dist_ball hU hq]
  exact hbound q hq_img v w

/-- **Uniform `O(dist²)` Hessian expansion of `q ↦ dist p q ^ 2 / 2` on a normal ball.**
For every point `p : M`, there exist `r₀ > 0` and `C > 0` such that `Metric.ball 0 r₀` is a normal
domain at `p` and for every `q ∈ Metric.ball p r₀` and `v : TangentSpace I q`,
`|hessian I (fun x ↦ dist p x ^ 2 / 2) q v v - ‖v‖ ^ 2| ≤ C * dist p q ^ 2 * ‖v‖ ^ 2`. -/
theorem exists_normalBall_hessian_half_dist_sq_sub_inner_le (p : M) :
    ∃ r₀ > 0, ∃ C > 0, IsNormalDomain I M p (Metric.ball 0 r₀) ∧
      ∀ q ∈ Metric.ball p r₀, ∀ v : TangentSpace I q,
        |hessian I (fun x ↦ dist p x ^ 2 / 2) q v v - ‖v‖ ^ 2| ≤
          C * dist p q ^ 2 * ‖v‖ ^ 2 := by
  obtain ⟨r₀, hr₀, C, hC, hU, hbound⟩ :=
    exists_normalBall_hessian_half_dist_sq_sub_inner_le_bilin (I := I) p
  refine ⟨r₀, hr₀, C, hC, hU, fun q hq v ↦ ?_⟩
  have h := hbound q hq v v
  rw [real_inner_self_eq_norm_sq] at h
  simpa only [mul_assoc, sq] using h

end HalfDistSq

/-! ### 3. Distance Hessian expansion away from the center via `hessian_sq` -/

section DistExpansion

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

/-- Off the center `p` in a normal ball `Metric.ball p r`, the Hessian of `dist p ^ 2 / 2` splits
as `(d(dist p)_q v)(d(dist p)_q w) + dist p q * Hess(dist p)_q(v, w)`. -/
theorem hessian_half_dist_sq_eq_of_ne {p q : M} {r : ℝ}
    (hU : IsNormalDomain I M p (Metric.ball 0 r)) (hq : q ∈ Metric.ball p r) (hne : q ≠ p)
    (v w : TangentSpace I q) :
    hessian I (fun x ↦ dist p x ^ 2 / 2) q v w =
      mvfderiv I (dist p) q v * mvfderiv I (dist p) q w +
        dist p q * hessian I (dist p) q v w := by
  have hdist2 : ContMDiffAt I 𝓘(ℝ) 2 (dist p) q :=
    (contMDiffAt_dist_of_ne_ball hU hq hne).of_le (by simp)
  have hsq2 : ContMDiffAt I 𝓘(ℝ) 2 (fun x ↦ dist p x ^ 2) q := hdist2.pow 2
  have hhalf_comp : ContDiffAt ℝ 2 (fun t : ℝ ↦ t / 2) (dist p q ^ 2) :=
    (contDiff_id.div_const 2).contDiffAt
  have hcomp := hessian_comp (I := I) (f := fun x ↦ dist p x ^ 2) hhalf_comp hsq2 v w
  have hd1 : deriv (fun t : ℝ ↦ t / 2) (dist p q ^ 2) = 2⁻¹ := by
    have h := (hasDerivAt_id' (dist p q ^ 2)).div_const (2 : ℝ)
    simpa only [one_div] using h.deriv
  have hd2 : deriv (deriv (fun t : ℝ ↦ t / 2)) (dist p q ^ 2) = 0 := by
    have hfun : deriv (fun t : ℝ ↦ t / 2) = fun _ : ℝ ↦ (2⁻¹ : ℝ) := by
      funext t
      simpa only [one_div] using ((hasDerivAt_id' t).div_const (2 : ℝ)).deriv
    rw [hfun, deriv_const]
  have hsq := hessian_sq hdist2 v w
  change hessian I ((fun t : ℝ ↦ t / 2) ∘ fun x ↦ dist p x ^ 2) q v w = _
  rw [hcomp, hd1, hd2, zero_mul, zero_mul, add_zero, hsq]
  ring

/-- Pointwise bilinear transfer from an `O(dist²)` Hessian estimate for `dist p ^ 2 / 2` to an
`O(dist)` Hessian estimate for `dist p` away from `p`. -/
theorem abs_hessian_dist_sub_le_of_abs_hessian_half_dist_sq_sub_le_bilin
    {p q : M} {r C : ℝ} (hU : IsNormalDomain I M p (Metric.ball 0 r))
    (hq : q ∈ Metric.ball p r) (hne : q ≠ p) (v w : TangentSpace I q)
    (h : |hessian I (fun x ↦ dist p x ^ 2 / 2) q v w - inner ℝ v w| ≤
      C * dist p q ^ 2 * ‖v‖ * ‖w‖) :
    |hessian I (dist p) q v w -
        (dist p q)⁻¹ * (inner ℝ v w - mvfderiv I (dist p) q v * mvfderiv I (dist p) q w)| ≤
      C * dist p q * ‖v‖ * ‖w‖ := by
  have hd_pos : 0 < dist p q := dist_pos.mpr hne.symm
  have hd_ne : dist p q ≠ 0 := hd_pos.ne'
  have hsplit := hessian_half_dist_sq_eq_of_ne hU hq hne v w
  have halg :
      hessian I (dist p) q v w -
          (dist p q)⁻¹ * (inner ℝ v w - mvfderiv I (dist p) q v * mvfderiv I (dist p) q w) =
        (dist p q)⁻¹ * (hessian I (fun x ↦ dist p x ^ 2 / 2) q v w - inner ℝ v w) := by
    rw [hsplit]
    field_simp [hd_ne]
    ring
  rw [halg, abs_mul, abs_of_pos (inv_pos.mpr hd_pos)]
  calc
    (dist p q)⁻¹ * |hessian I (fun x ↦ dist p x ^ 2 / 2) q v w - inner ℝ v w|
        ≤ (dist p q)⁻¹ * (C * dist p q ^ 2 * ‖v‖ * ‖w‖) :=
        mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hd_pos.le)
    _ = C * dist p q * ‖v‖ * ‖w‖ := by
        field_simp [hd_ne]

/-- Pointwise quadratic transfer from an `O(dist²)` Hessian estimate for `dist p ^ 2 / 2` to an
`O(dist)` Hessian estimate for `dist p` away from `p`. -/
theorem abs_hessian_dist_sub_le_of_abs_hessian_half_dist_sq_sub_le
    {p q : M} {r C : ℝ} (hU : IsNormalDomain I M p (Metric.ball 0 r))
    (hq : q ∈ Metric.ball p r) (hne : q ≠ p) (v : TangentSpace I q)
    (h : |hessian I (fun x ↦ dist p x ^ 2 / 2) q v v - ‖v‖ ^ 2| ≤
      C * dist p q ^ 2 * ‖v‖ ^ 2) :
    |hessian I (dist p) q v v -
        (dist p q)⁻¹ * (‖v‖ ^ 2 - (mvfderiv I (dist p) q v) ^ 2)| ≤
      C * dist p q * ‖v‖ ^ 2 := by
  have h' := abs_hessian_dist_sub_le_of_abs_hessian_half_dist_sq_sub_le_bilin hU hq hne v v (by
    rw [real_inner_self_eq_norm_sq]
    simpa only [mul_assoc, sq] using h)
  rw [real_inner_self_eq_norm_sq] at h'
  simpa only [mul_assoc, sq] using h'

/-- **Uniform `O(dist)` Hessian expansion of `dist p` on a punctured normal ball.**
For every point `p : M`, there exist `r₀ > 0` and `C > 0` such that `Metric.ball 0 r₀` is a normal
domain at `p` and for every `q ∈ Metric.ball p r₀` with `q ≠ p` and `v : TangentSpace I q`,
`|hessian I (dist p) q v v - (dist p q)⁻¹ * (‖v‖ ^ 2 - (mvfderiv I (dist p) q v) ^ 2)| ≤
  C * dist p q * ‖v‖ ^ 2`. -/
theorem exists_normalBall_hessian_dist_sub_le (p : M) :
    ∃ r₀ > 0, ∃ C > 0, IsNormalDomain I M p (Metric.ball 0 r₀) ∧
      ∀ q ∈ Metric.ball p r₀, q ≠ p → ∀ v : TangentSpace I q,
        |hessian I (dist p) q v v -
            (dist p q)⁻¹ * (‖v‖ ^ 2 - (mvfderiv I (dist p) q v) ^ 2)| ≤
          C * dist p q * ‖v‖ ^ 2 := by
  obtain ⟨r₀, hr₀, C, hC, hU, hbound⟩ :=
    exists_normalBall_hessian_half_dist_sq_sub_inner_le (I := I) p
  exact ⟨r₀, hr₀, C, hC, hU, fun q hq hne v ↦
    abs_hessian_dist_sub_le_of_abs_hessian_half_dist_sq_sub_le hU hq hne v (hbound q hq v)⟩

/-- **Combined normal-ball Hessian expansion for `dist p ^ 2 / 2` and `dist p`.**
For every point `p : M`, there exist a single radius `r₀ > 0` and constant `C > 0` such that
`Metric.ball 0 r₀` is a normal domain at `p` and both the `O(dist p q ^ 2)` Hessian estimate for
`dist p ^ 2 / 2` throughout `Metric.ball p r₀` and the `O(dist p q)` Hessian estimate for `dist p`
away from `p` hold simultaneously. -/
theorem exists_normalBall_hessian_dist_expansion (p : M) :
    ∃ r₀ > 0, ∃ C > 0, IsNormalDomain I M p (Metric.ball 0 r₀) ∧
      (∀ q ∈ Metric.ball p r₀, ∀ v : TangentSpace I q,
        |hessian I (fun x ↦ dist p x ^ 2 / 2) q v v - ‖v‖ ^ 2| ≤
          C * dist p q ^ 2 * ‖v‖ ^ 2) ∧
      (∀ q ∈ Metric.ball p r₀, q ≠ p → ∀ v : TangentSpace I q,
        |hessian I (dist p) q v v -
            (dist p q)⁻¹ * (‖v‖ ^ 2 - (mvfderiv I (dist p) q v) ^ 2)| ≤
          C * dist p q * ‖v‖ ^ 2) := by
  obtain ⟨r₀, hr₀, C, hC, hU, hbound⟩ :=
    exists_normalBall_hessian_half_dist_sq_sub_inner_le (I := I) p
  exact ⟨r₀, hr₀, C, hC, hU, hbound, fun q hq hne v ↦
    abs_hessian_dist_sub_le_of_abs_hessian_half_dist_sq_sub_le hU hq hne v (hbound q hq v)⟩

end DistExpansion

/-! ### 4. Concrete non-degenerate witnesses -/

section Witnesses

private theorem hasDerivAt_deriv_comp_geodesic_eq_hessian
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {f : M → ℝ} {z : M} (hf : ContMDiffAt I 𝓘(ℝ) 2 f z)
    {η : ℝ → M} (hη : IsGeodesicCurve I η) (hη0 : η 0 = z) :
    HasDerivAt (deriv (f ∘ η))
      (hessian I f z (hη0 ▸ curveVelocity I η 0) (hη0 ▸ curveVelocity I η 0)) 0 := by
  subst hη0
  let _ : IsManifold I (1 + 1) M := IsManifold.of_le (n := ∞) (by simp)
  have hη_on : IsGeodesicCurveOn I η univ := isGeodesicCurveOn_univ.mpr hη
  have hη_c2 : ContMDiff 𝓘(ℝ, ℝ) I 2 η := contMDiffOn_univ.mp hη_on.contMDiffOn
  have hη_mdiff : ∀ t : ℝ, MDifferentiableAt 𝓘(ℝ, ℝ) I η t := fun t ↦
    (hη_c2 t).mdifferentiableAt two_ne_zero
  have hf_ev : ∀ᶠ x in 𝓝 (η 0), ContMDiffAt I 𝓘(ℝ) 2 f x :=
    (TauCeti.isOpen_setOfPred_contMDiffAt (I := I) (I' := 𝓘(ℝ)) (n := 2) (f := f)
      (by simp)).mem_nhds hf
  have hderiv_ev : deriv (f ∘ η) =ᶠ[𝓝 0]
      fun t ↦ inner ℝ (mgradient I f (η t)) (curveVelocity I η t) := by
    filter_upwards [(hη_c2.continuous.continuousAt).preimage_mem_nhds hf_ev] with t hft
    have hcomp : HasDerivAt (f ∘ η) (mvfderiv I f (η t) (curveVelocity I η t)) t :=
      hasDerivAt_comp_curve (hft.mdifferentiableAt two_ne_zero)
        (hasMFDerivAt_curveVelocity (hη_mdiff t))
    rw [hcomp.deriv, ← inner_mgradient (I := I) (f := f) (x := η t)]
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
      (hgrad_mdiff.comp 0 (hη_mdiff 0)) hbase
  have hvel_c1 : ContMDiffAt 𝓘(ℝ, ℝ) I.tangent 1
      (fun t ↦ TotalSpace.mk' E (η t) (curveVelocity I η t)) 0 := by
    have hlift : ContMDiff 𝓘(ℝ, ℝ) I.tangent 1 (curveVelocityLift I η) := by
      simpa only [contMDiffOn_univ, curveVelocityLiftWithin_univ] using
        hη_c2.contMDiffOn.contMDiffOn_curveVelocityLiftWithin (m := 1) (by norm_num)
          uniqueMDiffOn_univ
    have heq : curveVelocityLift I η = fun t ↦ TotalSpace.mk' E (η t) (curveVelocity I η t) :=
      funext fun t ↦ curveVelocityLift_apply _ _
    rw [← heq]
    exact hlift 0
  have hvel_coord : DifferentiableAt ℝ
      (sectionCoord ℝ (F := E) η (curveVelocity I η) (η 0)) 0 :=
    differentiableAt_sectionCoord η (curveVelocity I η)
      (hvel_c1.mdifferentiableAt one_ne_zero) hbase
  have hinner_deriv := (isMetricCompatible_leviCivitaConnection I).hasDerivAt_inner_alongCurve
    (hη_mdiff 0) hgrad_coord hvel_coord
  have hpull : alongCurve (leviCivitaConnection I M) η (fun t ↦ mgradient I f (η t)) 0 =
      leviCivitaConnection I M (mgradient I f) (η 0) (curveVelocity I η 0) :=
    alongCurve_pullback (leviCivitaConnection I M) η (mgradient I f)
      (hasMFDerivAt_curveVelocity (hη_mdiff 0)) hgrad_mdiff
  have hacc : alongCurve (leviCivitaConnection I M) η (curveVelocity I η) 0 = 0 := by
    rw [← acceleration_def, ← accelerationWithin_univ]
    exact hη_on.accelerationWithin_eq_zero 0 (mem_univ 0)
  rw [hpull, hacc, inner_zero_right, add_zero,
    ← I.hessian_eq_inner_leviCivitaConnection_mgradient] at hinner_deriv
  exact hinner_deriv.congr_of_eventuallyEq hderiv_ev

/-- **Flat Euclidean witness (`ℝ²`, exact zero error for `dist 0 ^ 2 / 2`).**
On `EuclideanSpace ℝ (Fin 2)`, the Riemannian Hessian of `x ↦ dist 0 x ^ 2 / 2` equals the metric
inner product identically at every point `q` and for all tangent vectors `v, w`. -/
theorem hessian_half_dist_sq_euclideanSpace_eq (q : EuclideanSpace ℝ (Fin 2))
    (v w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) q) :
    hessian 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        (fun x : EuclideanSpace ℝ (Fin 2) ↦ dist 0 x ^ 2 / 2) q v w =
      inner ℝ v w := by
  have hfun : (fun x : EuclideanSpace ℝ (Fin 2) ↦ dist (0 : EuclideanSpace ℝ (Fin 2)) x ^ 2 / 2) =
      fun x ↦ ‖x‖ ^ 2 / 2 := by
    funext x
    rw [dist_zero_left]
  rw [hfun]
  have hgrad_eq : gradient (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2 / 2) = id := by
    funext x
    rw [gradient, (hasFDerivAt_half_norm_sq x).fderiv]
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm_apply_apply x
  have hgrad_diff : DifferentiableAt ℝ (gradient (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2 / 2))
      q := by
    rw [hgrad_eq]
    exact differentiableAt_id
  rw [hessian_eq_iteratedFDeriv_model_space hgrad_diff v w, iteratedFDeriv_two_apply]
  have hfderiv : fderiv ℝ (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2 / 2) = innerSL ℝ := by
    funext x
    exact (hasFDerivAt_half_norm_sq x).fderiv
  rw [hfderiv, (innerSL ℝ (E := EuclideanSpace ℝ (Fin 2))).fderiv]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  exact (inner_tangentSpace_vectorSpace v w).symm

/-- **Flat Euclidean witness (`ℝ²`, exact zero error for `dist 0`).**
On `EuclideanSpace ℝ (Fin 2)`, for every nonzero point `q` and every tangent vector `v`, the
Hessian of `dist 0` equals `(dist 0 q)⁻¹ * (‖v‖ ^ 2 - (mvfderiv (dist 0) q v) ^ 2)` with zero
error. -/
theorem hessian_dist_euclideanSpace_exact_witness {q : EuclideanSpace ℝ (Fin 2)} (hq : q ≠ 0)
    (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) q) :
    hessian 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (dist (0 : EuclideanSpace ℝ (Fin 2))) q v v =
      (dist (0 : EuclideanSpace ℝ (Fin 2)) q)⁻¹ *
        (‖v‖ ^ 2 -
          (mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (dist (0 : EuclideanSpace ℝ (Fin 2))) q v) ^ 2)
    := by
  have hr : 0 < ‖q‖ + 1 := by positivity
  have hU := isNormalDomain_ball_model_space (F := EuclideanSpace ℝ (Fin 2)) 0 hr
  have hmem : q ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (‖q‖ + 1) := by
    rw [Metric.mem_ball, dist_zero_right]
    linarith
  have h0 : |hessian 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ dist 0 x ^ 2 / 2) q v v - ‖v‖ ^ 2| ≤
      0 * dist (0 : EuclideanSpace ℝ (Fin 2)) q ^ 2 * ‖v‖ ^ 2 := by
    rw [hessian_half_dist_sq_euclideanSpace_eq, real_inner_self_eq_norm_sq, sub_self, abs_zero]
    simp
  have hle := abs_hessian_dist_sub_le_of_abs_hessian_half_dist_sq_sub_le hU hmem hq v h0
  simp only [zero_mul] at hle
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hle)

/-- **Round 2-sphere center witness (`S² ⊂ ℝ³`).**
Equipped with its intrinsic Riemannian distance, the round unit 2-sphere satisfies
`hessian (dist p · ^ 2 / 2) p v w = inner ℝ v w` at the north pole `p`. -/
theorem hessian_half_dist_sq_self_unitSphere_two :
    let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
    let _ := (connectedSpace_euclideanSphere (ι := Fin 3) (by simp)).toPreconnectedSpace
    let mS := MetricSpace.ofRiemannianMetric (𝓡 2) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    let _ := mS.toPseudoMetricSpace; let _ := mS.toDist
    let p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
    ∀ v w : TangentSpace (𝓡 2) p,
      hessian (𝓡 2) (fun q ↦ dist p q ^ 2 / 2) p v w = inner ℝ v w := by
  intro _ _ _ _ _ p v w
  exact hessian_half_dist_sq_self (I := 𝓡 2) p v w

/-- **Round 2-sphere normal-ball expansion witness (`S² ⊂ ℝ³`).**
Equipped with its intrinsic Riemannian distance, the round unit 2-sphere instantiates the combined
normal-ball Hessian expansion for both `dist p ^ 2 / 2` and `dist p` at the north pole `p`. -/
theorem exists_normalBall_hessian_dist_expansion_unitSphere_two :
    let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
    let _ := (connectedSpace_euclideanSphere (ι := Fin 3) (by simp)).toPreconnectedSpace
    let mS := MetricSpace.ofRiemannianMetric (𝓡 2) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    let _ := mS.toPseudoMetricSpace; let _ := mS.toDist
    let p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
    ∃ r₀ > 0, ∃ C > 0,
      IsNormalDomain (𝓡 2) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) p (Metric.ball 0 r₀) ∧
      (∀ q ∈ Metric.ball p r₀, ∀ v : TangentSpace (𝓡 2) q,
        |hessian (𝓡 2) (fun x ↦ dist p x ^ 2 / 2) q v v - ‖v‖ ^ 2| ≤
          C * dist p q ^ 2 * ‖v‖ ^ 2) ∧
      (∀ q ∈ Metric.ball p r₀, q ≠ p → ∀ v : TangentSpace (𝓡 2) q,
        |hessian (𝓡 2) (dist p) q v v -
            (dist p q)⁻¹ * (‖v‖ ^ 2 - (mvfderiv (𝓡 2) (dist p) q v) ^ 2)| ≤
          C * dist p q * ‖v‖ ^ 2) := by
  intro _ _ _ _ _ p
  exact exists_normalBall_hessian_dist_expansion (I := 𝓡 2) p

/-- **Curved nonzero-error sharpness witness on the round unit 2-sphere (`S² ⊂ ℝ³`).**
Inside a small normal ball around the north pole `p = e₀`, there exist a point `q ≠ p` at
distance `t ∈ (0, π / 2)` and a unit orthogonal tangent vector `w : TangentSpace (𝓡 2) q` with
`mvfderiv (𝓡 2) (dist p) q w = 0`, `hessian (𝓡 2) (dist p) q w w = cos t / sin t`, and
`hessian (𝓡 2) (fun x ↦ dist p x ^ 2 / 2) q w w = t * cos t / sin t < 1 = ‖w‖ ^ 2`, showing that
the curvature-induced error terms in the normal-ball Hessian expansions are strictly nonzero on
positively curved manifolds. -/
theorem hessian_half_dist_sq_unitSphere_two_sharpness_witness :
    let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
    let _ := (connectedSpace_euclideanSphere (ι := Fin 3) (by simp)).toPreconnectedSpace
    let mS := MetricSpace.ofRiemannianMetric (𝓡 2) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    let _ := mS.toPseudoMetricSpace; let _ := mS.toDist
    let p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
    ∃ q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      ∃ w : TangentSpace (𝓡 2) q,
        q ≠ p ∧ 0 < dist p q ∧ dist p q < Real.pi / 2 ∧ ‖w‖ = 1 ∧
        mvfderiv (𝓡 2) (dist p) q w = 0 ∧
        hessian (𝓡 2) (dist p) q w w = Real.cos (dist p q) / Real.sin (dist p q) ∧
        hessian (𝓡 2) (fun x ↦ dist p x ^ 2 / 2) q w w =
          dist p q * Real.cos (dist p q) / Real.sin (dist p q) ∧
        hessian (𝓡 2) (fun x ↦ dist p x ^ 2 / 2) q w w < ‖w‖ ^ 2 := by
  intro hF hPre mS hPM hD p
  obtain ⟨R, hR, hUR⟩ :=
    exists_isNormalDomain_ball (I := 𝓡 2) (M := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) p
  set r := min R (Real.pi / 2)
  have hr : 0 < r := lt_min hR (by positivity)
  have hU : IsNormalDomain (𝓡 2) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) p
      (Metric.ball 0 r) :=
    hUR.ball (Metric.ball_subset_ball (min_le_left _ _)) hr
  set t := r / 2 with ht_def
  have ht_pos : 0 < t := by positivity
  have ht_lt_r : t < r := by linarith
  have ht_lt_pi2 : t < Real.pi / 2 := lt_of_lt_of_le ht_lt_r (min_le_right _ _)
  have ht_lt_pi : t < Real.pi := by linarith [Real.pi_pos]
  let e₁ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1
  let e₂ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1
  have hpe₁ : inner ℝ (p : EuclideanSpace ℝ (Fin 3)) e₁ = 0 := by
    simp [p, e₁, EuclideanSpace.inner_single_left]
  have hpe₂ : inner ℝ (p : EuclideanSpace ℝ (Fin 3)) e₂ = 0 := by
    simp [p, e₂, EuclideanSpace.inner_single_left]
  have he₁e₂ : inner ℝ e₁ e₂ = 0 := by
    simp [e₁, e₂, EuclideanSpace.inner_single_left]
  have he₁_norm : ‖e₁‖ = 1 := by simp [e₁]
  have he₂_norm : ‖e₂‖ = 1 := by simp [e₂]
  let q₁ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    ⟨e₁, mem_sphere_zero_iff_norm.mpr he₁_norm⟩
  let q₂ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    ⟨e₂, mem_sphere_zero_iff_norm.mpr he₂_norm⟩
  let q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := sphereGreatCircle p q₁ hpe₁ t
  have hqq₂ : inner ℝ (q : EuclideanSpace ℝ (Fin 3)) (q₂ : EuclideanSpace ℝ (Fin 3)) = 0 := by
    simp [q, q₁, q₂, inner_add_left, real_inner_smul_left, hpe₂, he₁e₂]
  set γ := sphereGreatCircle q q₂ hqq₂
  have hγ_geo : IsGeodesicCurve (𝓡 2) γ := isGeodesicCurve_sphereGreatCircle q q₂ hqq₂
  have hγ_c2 : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) 2 γ :=
    contMDiffOn_univ.mp (isGeodesicCurveOn_univ.mpr hγ_geo).contMDiffOn
  have hγ0 : γ 0 = q := sphereGreatCircle_zero q q₂ hqq₂
  -- On `Metric.ball p r` (`r ≤ π / 2`), `dist p x = Real.arccos ⟪p, x⟫`.
  have hdist_arccos : ∀ x ∈ Metric.ball p r,
      dist p x = Real.arccos (inner ℝ (p : EuclideanSpace ℝ (Fin 3))
        (x : EuclideanSpace ℝ (Fin 3))) := fun x hx ↦ by
    have hx_img := mem_image_riemannianExp_ball hU hx
    obtain ⟨v, hv, rfl⟩ := hx_img
    have hv_lt : ‖v‖ < r := mem_ball_zero_iff.mp hv
    have hdist_eq : dist p (riemannianExp (𝓡 2) _ p v) = ‖v‖ :=
      hU.dist_riemannianExp_eq_of_mem_ball Subset.rfl hv
    have hp1 : inner ℝ (p : EuclideanSpace ℝ (Fin 3)) (p : EuclideanSpace ℝ (Fin 3)) = 1 := by
      rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp p.property, one_pow]
    have hinner : inner ℝ (p : EuclideanSpace ℝ (Fin 3))
        ((riemannianExp (𝓡 2) _ p v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
          EuclideanSpace ℝ (Fin 3)) = Real.cos ‖v‖ := by
      rw [coe_riemannianExp_sphere, inner_add_right, real_inner_smul_right, hp1, mul_one,
        real_inner_smul_right, inner_coe_mvfderiv_subtypeVal_sphere, mul_zero, add_zero]
    rw [hdist_eq, hinner, Real.arccos_cos (norm_nonneg v)
      ((hv_lt.le.trans (min_le_right _ _)).trans (by linarith [Real.pi_pos]))]
  -- Check `q ∈ Metric.ball p r` and `dist p q = t`.
  have hu₁_orth : (e₁ : EuclideanSpace ℝ (Fin 3)) ∈
      (ℝ ∙ (p : EuclideanSpace ℝ (Fin 3)))ᗮ := by
    rwa [Submodule.mem_orthogonal_singleton_iff_inner_right]
  let u₁ : TangentSpace (𝓡 2) p := (sphereTangentEquiv p).symm ⟨e₁, hu₁_orth⟩
  have hu₁_norm : ‖u₁‖ = 1 := by
    rw [(sphereTangentEquiv p).symm.norm_map]
    exact he₁_norm
  have htu₁_mem : t • u₁ ∈ Metric.ball (0 : TangentSpace (𝓡 2) p) r := by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg ht_pos.le, hu₁_norm, mul_one]
    exact ht_lt_r
  have hexp_q : riemannianExp (𝓡 2) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) p (t • u₁) =
      q := by
    apply Subtype.ext
    have hnorm : ‖t • u₁‖ = t := by
      rw [norm_smul, Real.norm_of_nonneg ht_pos.le, hu₁_norm, mul_one]
    rw [coe_riemannianExp_sphere, hnorm, map_smul, smul_smul,
      div_mul_cancel₀ _ ht_pos.ne']
    have hmv := coe_sphereTangentEquiv_apply p u₁
    rw [LinearIsometryEquiv.apply_symm_apply] at hmv
    rw [mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, NormedSpace.fromTangentSpace_apply,
      ← hmv]
    simp [q, q₁, coe_sphereGreatCircle]
  have hdist_pq : dist p q = t := by
    rw [← hexp_q, hU.dist_riemannianExp_eq_of_mem_ball Subset.rfl htu₁_mem, norm_smul,
      Real.norm_of_nonneg ht_pos.le, hu₁_norm, mul_one]
  have hq_mem : q ∈ Metric.ball p r := by
    rw [Metric.mem_ball, dist_comm, hdist_pq]
    exact ht_lt_r
  have hq_ne : q ≠ p := by
    intro h
    rw [h, dist_self] at hdist_pq
    linarith
  -- Along `γ`, `⟪p, γ s⟫ = cos t * cos s`, so `dist p (γ s) = arccos (cos t * cos s)` near `0`.
  have hinner_γ : ∀ s : ℝ, inner ℝ (p : EuclideanSpace ℝ (Fin 3))
      (γ s : EuclideanSpace ℝ (Fin 3)) = Real.cos t * Real.cos s := fun s ↦ by
    have hp1 : inner ℝ (p : EuclideanSpace ℝ (Fin 3)) (p : EuclideanSpace ℝ (Fin 3)) = 1 := by
      rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp p.property, one_pow]
    simp only [γ, q, q₁, q₂, coe_sphereGreatCircle, inner_add_right, real_inner_smul_right,
      hp1, hpe₁, hpe₂, mul_one, mul_zero, add_zero]
    ring
  have hγ_ball : ∀ᶠ s in 𝓝 (0 : ℝ), γ s ∈ Metric.ball p r := by
    have hcont : ContinuousAt γ 0 := hγ_c2.continuous.continuousAt
    exact hcont.preimage_mem_nhds (by rw [hγ0]; exact Metric.isOpen_ball.mem_nhds hq_mem)
  have hdist_γ_ev : (dist p ∘ γ) =ᶠ[𝓝 (0 : ℝ)] fun s ↦ Real.arccos (Real.cos t * Real.cos s) := by
    filter_upwards [hγ_ball] with s hs
    exact (hdist_arccos (γ s) hs).trans (by rw [hinner_γ s])
  -- Compute first and second derivatives of `s ↦ arccos (cos t * cos s)` at `s = 0`.
  have hcost_pos : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo ⟨by linarith, ht_lt_pi2⟩
  have hsint_pos : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht_pos ht_lt_pi
  have hcost_lt1 : Real.cos t < 1 := by
    have hsq : Real.cos t ^ 2 + Real.sin t ^ 2 = 1 := Real.cos_sq_add_sin_sq t
    nlinarith [sq_pos_of_pos hsint_pos]
  let φ : ℝ → ℝ := fun s ↦ Real.arccos (Real.cos t * Real.cos s)
  have hφ_deriv_ev : ∀ᶠ s in 𝓝 (0 : ℝ),
      HasDerivAt φ (Real.cos t * Real.sin s / Real.sqrt (1 - (Real.cos t * Real.cos s) ^ 2)) s := by
    have hlt_ev : ∀ᶠ s in 𝓝 (0 : ℝ), |Real.cos t * Real.cos s| < 1 := by
      have hcont : ContinuousAt (fun s ↦ |Real.cos t * Real.cos s|) 0 :=
        ((continuous_const.mul Real.continuous_cos).abs).continuousAt
      refine hcont.eventually (Iio_mem_nhds ?_)
      simp [abs_of_pos hcost_pos, hcost_lt1]
    filter_upwards [hlt_ev] with s hs
    have hne1 : Real.cos t * Real.cos s ≠ 1 := (abs_lt.mp hs).2.ne
    have hne_neg1 : Real.cos t * Real.cos s ≠ -1 := (abs_lt.mp hs).1.ne'
    have h1 := Real.hasDerivAt_arccos hne_neg1 hne1
    have h2 : HasDerivAt (fun u : ℝ ↦ Real.cos t * Real.cos u) (-(Real.cos t * Real.sin s)) s := by
      simpa [mul_neg] using (Real.hasDerivAt_cos s).const_mul (Real.cos t)
    have hcomp := h1.comp s h2
    exact hcomp.congr_deriv (by ring)
  have hderiv_φ_ev : deriv φ =ᶠ[𝓝 (0 : ℝ)]
      fun s ↦ Real.cos t * Real.sin s / Real.sqrt (1 - (Real.cos t * Real.cos s) ^ 2) :=
    hφ_deriv_ev.mono fun s hs ↦ hs.deriv
  have hsqrt0 : Real.sqrt (1 - (Real.cos t * Real.cos 0) ^ 2) = Real.sin t := by
    rw [Real.cos_zero, mul_one, ← Real.sin_sq, Real.sqrt_sq hsint_pos.le]
  have hderiv_φ_zero : HasDerivAt φ 0 0 := by
    simpa [Real.sin_zero] using hφ_deriv_ev.self_of_nhds
  have hderiv2_φ_zero : HasDerivAt (deriv φ) (Real.cos t / Real.sin t) 0 := by
    have hnum : HasDerivAt (fun s : ℝ ↦ Real.cos t * Real.sin s) (Real.cos t) 0 := by
      simpa [Real.cos_zero] using (Real.hasDerivAt_sin 0).const_mul (Real.cos t)
    have hden_in : HasDerivAt (fun s : ℝ ↦ 1 - (Real.cos t * Real.cos s) ^ 2) 0 0 := by
      have hinner : HasDerivAt (fun s : ℝ ↦ Real.cos t * Real.cos s) 0 0 := by
        simpa [Real.sin_zero] using (Real.hasDerivAt_cos 0).const_mul (Real.cos t)
      have hsq : HasDerivAt (fun s : ℝ ↦ (Real.cos t * Real.cos s) ^ 2) 0 0 := by
        simpa using hinner.fun_pow 2
      simpa only [sub_zero] using (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub hsq
    have hden_ne : 1 - (Real.cos t * Real.cos 0) ^ 2 ≠ 0 := by
      rw [Real.cos_zero, mul_one, ← Real.sin_sq]
      exact (sq_pos_of_pos hsint_pos).ne'
    have hden : HasDerivAt (fun s : ℝ ↦ Real.sqrt (1 - (Real.cos t * Real.cos s) ^ 2)) 0 0 := by
      simpa using hden_in.sqrt hden_ne
    have hquot := hnum.fun_div hden (by rw [hsqrt0]; exact hsint_pos.ne')
    refine (hquot.congr_deriv ?_).congr_of_eventuallyEq hderiv_φ_ev
    rw [Real.sin_zero, hsqrt0]
    field_simp [hsint_pos.ne']
    ring
  set w : TangentSpace (𝓡 2) q := hγ0 ▸ curveVelocity (𝓡 2) γ 0
  have hw_norm : ‖w‖ = 1 := by
    have htr : ∀ (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (hx : x = q)
        (ξ : TangentSpace (𝓡 2) x), ‖(hx ▸ ξ : TangentSpace (𝓡 2) q)‖ = ‖ξ‖ := by
      intro x hx ξ
      subst hx
      rfl
    rw [htr (γ 0) hγ0, norm_curveVelocity_sphereGreatCircle]
  have hd_c2 : ContMDiffAt (𝓡 2) 𝓘(ℝ) 2 (dist p) q :=
    (contMDiffAt_dist_of_ne_ball hU hq_mem hq_ne).of_le (by simp)
  have hhess_d : hessian (𝓡 2) (dist p) q w w = Real.cos t / Real.sin t := by
    have h1 := hasDerivAt_deriv_comp_geodesic_eq_hessian hd_c2 hγ_geo hγ0
    have h2 : HasDerivAt (deriv (dist p ∘ γ)) (Real.cos t / Real.sin t) 0 :=
      hderiv2_φ_zero.congr_of_eventuallyEq
        (hdist_γ_ev.eventuallyEq_nhds.mono fun s hs ↦ hs.deriv_eq)
    exact h1.unique h2
  have hmvf_d : mvfderiv (𝓡 2) (dist p) q w = 0 := by
    have htr : ∀ (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (hx : x = q)
        (ξ : TangentSpace (𝓡 2) x),
        mvfderiv (𝓡 2) (dist p) q (hx ▸ ξ) = mvfderiv (𝓡 2) (dist p) x ξ := by
      intro x hx ξ
      subst hx
      rfl
    rw [htr (γ 0) hγ0]
    have hcomp := hasDerivAt_comp_curve
      ((by rw [hγ0]; exact hd_c2.mdifferentiableAt two_ne_zero))
      (hasMFDerivAt_curveVelocity ((hγ_c2 0).mdifferentiableAt two_ne_zero))
    exact hcomp.unique (hderiv_φ_zero.congr_of_eventuallyEq hdist_γ_ev)
  have hhess_f : hessian (𝓡 2) (fun x ↦ dist p x ^ 2 / 2) q w w =
      t * Real.cos t / Real.sin t := by
    rw [hessian_half_dist_sq_eq_of_ne hU hq_mem hq_ne w w, hmvf_d, hdist_pq, hhess_d]
    ring
  have hlt_one : t * Real.cos t / Real.sin t < 1 := by
    rw [div_lt_one hsint_pos]
    let g : ℝ → ℝ := fun s ↦ Real.sin s - s * Real.cos s
    have hg_deriv : ∀ s ∈ Icc (0 : ℝ) t, HasDerivAt g (s * Real.sin s) s := fun s _ ↦ by
      have h1 := Real.hasDerivAt_sin s
      have h2 := (hasDerivAt_id' s).fun_mul (Real.hasDerivAt_cos s)
      exact (h1.fun_sub h2).congr_deriv (by ring)
    have hg_cont : ContinuousOn g (Icc 0 t) := fun s hs ↦
      (hg_deriv s hs).continuousAt.continuousWithinAt
    have hg_diff : DifferentiableOn ℝ g (Ioo 0 t) := fun s hs ↦
      (hg_deriv s (Ioo_subset_Icc_self hs)).differentiableAt.differentiableWithinAt
    obtain ⟨c, hc, hgc⟩ := exists_deriv_eq_slope g ht_pos hg_cont hg_diff
    have hgc_val : deriv g c = c * Real.sin c := (hg_deriv c (Ioo_subset_Icc_self hc)).deriv
    have hsin_c : 0 < Real.sin c :=
      Real.sin_pos_of_pos_of_lt_pi hc.1 (hc.2.trans ht_lt_pi)
    have hslope_pos : 0 < (g t - g 0) / (t - 0) := by
      rw [← hgc, hgc_val]
      exact mul_pos hc.1 hsin_c
    have hgt : 0 < g t := by
      have hg0 : g 0 = 0 := by simp [g]
      rw [hg0, sub_zero, sub_zero] at hslope_pos
      exact (div_pos_iff_of_pos_right ht_pos).mp hslope_pos
    linarith [hgt]
  refine ⟨q, w, hq_ne, ?_, ?_, hw_norm, hmvf_d, ?_, ?_, ?_⟩
  · rwa [hdist_pq]
  · rwa [hdist_pq]
  · rwa [hdist_pq]
  · rwa [hdist_pq]
  · rw [hhess_f, hw_norm, one_pow]
    exact hlt_one

end Witnesses

end RiemannianGeometry
