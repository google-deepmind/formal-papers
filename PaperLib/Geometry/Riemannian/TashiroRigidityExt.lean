/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.ConformalPFunction
public import PaperLib.Geometry.Riemannian.HessianSplitting
public import PaperLib.Topology.Covering.Degree
public import PaperLib.Topology.Covering.ProperHomeomorph
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Euclidean

import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.ConstantSpeed
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Exponential
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.HopfRinow
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Jacobi.Exponential.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Metric

/-!
# Tashiro Euclidean Rigidity for $\nabla\nabla h = g$

Formalizes Tashiro's rigidity theorem on complete, connected, Hausdorff, smooth, boundaryless
Riemannian manifolds $(M, g)$ of dimension $d = \mathrm{finrank}_\mathbb{R}\, E$:

1. **Critical point and radial quadratic potential**: If $\mathrm{Hess}\, h = g$ everywhere on a
   geodesically complete connected manifold $(M, g)$, then $h$ has a critical point $p_0 \in M$
   ($\nabla h(p_0) = 0$) and satisfies $h(\exp_{p_0}(v)) = h(p_0) + \frac{1}{2}\|v\|^2$ for every
   $v \in T_{p_0} M$.
2. **Flatness along radial geodesics and local isometric exponential map**: Because
   $\Delta h \equiv d$ is constant, the closed-conformal-gradient curvature identity gives
   $R(\cdot, \cdot)\nabla h \equiv 0$, so radial Jacobi fields $J(t) = d(\exp_{p_0})_{tv}(tw)$
   satisfy $D_t^2 J \equiv 0$ and $\|d(\exp_{p_0})_v(w)\| = \|w\|$.
   Hence $\exp_{p_0}$ is a local Riemannian isometry and a proper map, hence a covering map whose
   fiber over $p_0$ is the singleton $\{0\}$.
3. **Global Euclidean isometry**: Upgrading $\exp_{p_0}$ to a global `RiemannianIsometry` and
   precomposing with an orthonormal frame gives a global smooth Riemannian isometry
   $\Phi : \mathbb{R}^d \xrightarrow{\sim} M$ with $h(\Phi(x)) = h(\Phi(0)) + \frac{1}{2}\|x\|^2$.
4. **Constant-multiple and positive-potential corollaries**: If $\mathrm{Hess}\, u = k g$
   ($k \ne 0$) then $\Phi : \mathbb{R}^d \xrightarrow{\sim} M$ has
   $u(\Phi(x)) = u(\Phi(0)) + \frac{k}{2}\|x\|^2$; if additionally $u > 0$ and $u$ is non-constant,
   then `HessianSplitting` rules out $k = 0$ and Euclidean rigidity rules out $k < 0$, forcing
   $k > 0$.
5. **Concrete witnesses**: `[Nontrivial]` witnesses on `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

* `TauCeti.Manifold.exists_mgradient_eq_zero_of_hessian_eq_inner`
* `TauCeti.Manifold.mgradient_riemannianExp_smul_eq`
* `TauCeti.Manifold.apply_riemannianExp_of_hessian_eq_inner`
* `TauCeti.Manifold.isLocalRiemannianIsometry_riemannianExp_of_hessian_eq_inner`
* `TauCeti.Manifold.isProperMap_riemannianExp_of_hessian_eq_inner`
* `TauCeti.Manifold.exists_riemannianIsometry_euclideanSpace_of_hessian_eq_inner`
* `TauCeti.Manifold.exists_riemannianIsometry_of_hessian_eq_smul_inner`
* `TauCeti.Manifold.exists_riemannianIsometry_of_hessian_eq_smul_inner_of_pos`
* `TauCeti.Manifold.exists_riemannianIsometry_euclideanSpace_of_hessian_eq_inner_of_completeSpace`
* `TauCeti.Manifold.exists_riemannianIsometry_of_hessian_eq_smul_inner_of_pos_of_completeSpace`
* `TauCeti.Manifold.tashiro_euclidean_two_witnesses`

## References

* Shun Maeta, *Classification of gradient Einstein-type Kähler manifolds with $α=0$*,
  arXiv:2503.19596 (2025) (source licensed under CC0 1.0).
-/

@[expose] public section

noncomputable section

open Bundle CovariantDerivative Filter Manifold Module PaperLib.Geometry.Riemannian Set
  Topology
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace

namespace TauCeti.Manifold

section Auxiliary

private lemma norm_eq_of_point_eq {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {x y : M} (hxy : x = y) {u : TangentSpace I x} {v : TangentSpace I y} (huv : HEq u v) :
    ‖u‖ = ‖v‖ := by
  subst hxy; cases huv; rfl

private lemma inner_self_eq_of_point_eq {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {x y : M} (hxy : x = y) {u : TangentSpace I x} {v : TangentSpace I y} (huv : HEq u v) :
    inner ℝ u u = inner ℝ v v := by
  subst hxy; cases huv; rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

omit [I.Boundaryless] [T2Space M] in
private lemma leviCivita_mgradient_eq_self {h : M → ℝ}
    (hhess : ∀ (x : M) (u v : TangentSpace I x), hessian I h x u v = inner ℝ u v)
    (x : M) (u : TangentSpace I x) :
    leviCivitaConnection I M (mgradient I h) x u = u := by
  apply ext_inner_right ℝ; intro v
  rw [← I.hessian_eq_inner_leviCivitaConnection_mgradient, hhess x u v]

omit [I.Boundaryless] in
private lemma curvatureTensor_mgradient_eq_zero {h : M → ℝ} (hh : ContMDiff I 𝓘(ℝ) ∞ h)
    (hhess : ∀ (x : M) (u v : TangentSpace I x), hessian I h x u v = inner ℝ u v)
    (x : M) (u v : TangentSpace I x) :
    (leviCivitaConnection I M).curvatureTensor x u v (mgradient I h x) = 0 := by
  have hcl : IsClosedConformalGradient I h :=
    (isClosedConformalGradient_iff_exists_hessian_eq_mul_inner I h).mpr
      ⟨hh, fun _ ↦ 1, fun y a b ↦ by rw [one_mul]; exact hhess y a b⟩
  have hΔ : laplaceBeltrami I h = fun _ ↦ (Module.finrank ℝ E : ℝ) := funext fun y ↦ by
    let b := stdOrthonormalBasis ℝ (TangentSpace I y)
    rw [laplaceBeltrami_eq_sum_hessian I h y b]
    simp only [hhess, real_inner_self_eq_norm_sq, b.orthonormal.1, one_pow, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      (tangentSpaceCastModel I y).toLinearEquiv.finrank_eq]
  rw [riemannCurvature_mgradient_of_isClosedConformalGradient hcl x u v, hΔ, mgradient_const]
  simp

private lemma isGeodesicCurve_maximalGeodesic {p : M} {v : TangentSpace I p}
    (hv : IsGeodesicallyCompleteAt I M p) :
    IsGeodesicCurve I (maximalGeodesic I M p v) := by
  have hg := (isGeodesicCurveOnFrom_maximalGeodesic (I := I) (M := M) p v).isGeodesicCurveOn
  have hdom : expDomain I M p = univ := expDomain_eq_univ_iff.mpr hv
  have hgeod : geodesicInterval I M p v = univ := by
    rw [geodesicInterval_eq_preimage_expDomain, hdom, preimage_univ]
  rwa [hgeod, isGeodesicCurveOn_univ] at hg

private lemma isGeodesicCurve_riemannianExp_smul {p : M} {v : TangentSpace I p}
    (hv : IsGeodesicallyCompleteAt I M p) :
    IsGeodesicCurve I (fun t : ℝ ↦ riemannianExp I M p (t • v)) := by
  have hfun : (fun t : ℝ ↦ riemannianExp I M p (t • v)) = maximalGeodesic I M p v :=
    funext fun t ↦ riemannianExp_smul p v t
  rw [hfun]
  exact isGeodesicCurve_maximalGeodesic hv

omit [I.Boundaryless] [T2Space M] in
private lemma mgradient_sub_smul_curveVelocity_eq_zero {h : M → ℝ} (hh : ContMDiff I 𝓘(ℝ) ∞ h)
    (hhess : ∀ (x : M) (u v : TangentSpace I x), hessian I h x u v = inner ℝ u v)
    {γ : ℝ → M} (hγ : IsGeodesicCurve I γ) (t₀ t₁ : ℝ)
    (hinit : mgradient I h (γ t₁) - (t₁ - t₀) • curveVelocity I γ t₁ = 0) (t : ℝ) :
    mgradient I h (γ t) - (t - t₀) • curveVelocity I γ t = 0 := by
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let cov := leviCivitaConnection I M
  have hcov := isMetricCompatible_leviCivitaConnection I (M := M)
  have hγ2 : ContMDiff 𝓘(ℝ, ℝ) I 2 γ := (isGeodesicCurve_iff.mp hγ).1
  have hγ_md : ∀ r : ℝ, MDifferentiableAt 𝓘(ℝ, ℝ) I γ r :=
    fun r ↦ (hγ2 r).mdifferentiableAt (by norm_num)
  have hG : CMDiff ∞ (T% (mgradient I h)) := contMDiff_mgradient hh
  have hG_md (r : ℝ) : MDiffAt (T% (mgradient I h)) (γ r) := hG.mdifferentiableAt (by simp)
  have hG_coord (r : ℝ) :
      DifferentiableAt ℝ (sectionCoord ℝ (F := E) γ (fun s ↦ mgradient I h (γ s)) (γ r)) r := by
    have hcomp : MDifferentiableAt 𝓘(ℝ, ℝ) I.tangent
        (fun s ↦ TotalSpace.mk' E (γ s) (mgradient I h (γ s))) r :=
      (hG_md r).comp r (hγ_md r)
    exact differentiableAt_sectionCoord γ (fun s ↦ mgradient I h (γ s)) hcomp
      (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ r))
  have hV_coord (r : ℝ) :
      DifferentiableAt ℝ (sectionCoord ℝ (F := E) γ (curveVelocity I γ) (γ r)) r := by
    have hdw := differentiableWithinAt_sectionCoord_curveVelocityWithin γ uniqueDiffOn_univ
      hγ2.contMDiffOn (mem_univ r)
      (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ r))
    simpa only [curveVelocityWithin_univ, differentiableWithinAt_univ] using hdw
  have hf_diff (r : ℝ) : DifferentiableAt ℝ (fun s : ℝ ↦ s - t₀) r :=
    differentiableAt_id.sub_const t₀
  have hSV_coord (r : ℝ) :
      DifferentiableAt ℝ (sectionCoord ℝ (F := E) γ
        (fun s ↦ (s - t₀) • curveVelocity I γ s) (γ r)) r := by
    rw [sectionCoord_fun_smul]
    exact (hf_diff r).smul (hV_coord r)
  let W : ∀ r : ℝ, TangentSpace I (γ r) :=
    fun r ↦ mgradient I h (γ r) - (r - t₀) • curveVelocity I γ r
  have hW_coord (r : ℝ) : DifferentiableAt ℝ (sectionCoord ℝ (F := E) γ W (γ r)) r := by
    rw [sectionCoord_fun_sub]
    exact (hG_coord r).sub (hSV_coord r)
  have hW_par (r : ℝ) : cov.alongCurve γ W r = 0 := by
    have h1 : cov.alongCurve γ (fun s ↦ mgradient I h (γ s)) r = curveVelocity I γ r := by
      rw [cov.alongCurve_pullback γ (mgradient I h)
          (hasMFDerivAt_curveVelocity (hγ_md r)) (hG_md r),
        leviCivita_mgradient_eq_self hhess]
    have h2 : cov.alongCurve γ (fun s ↦ (s - t₀) • curveVelocity I γ s) r =
        curveVelocity I γ r := by
      rw [← cov.alongCurveWithin_univ]
      have hγ_on : IsGeodesicCurveOn I γ univ := isGeodesicCurveOn_univ.mpr hγ
      have hs := hγ_on.alongCurveWithin_smul_curveVelocityWithin (f := fun s : ℝ ↦ s - t₀)
        (mem_univ r) (hf_diff r).differentiableWithinAt
      have hderiv : derivWithin (fun s : ℝ ↦ s - t₀) univ r = 1 := by
        simpa only [id_eq] using ((hasDerivWithinAt_id r univ).sub_const t₀).derivWithin
          uniqueDiffWithinAt_univ
      simpa only [curveVelocityWithin_univ, hderiv, one_smul] using hs
    change cov.alongCurve γ (fun s ↦ mgradient I h (γ s) - (s - t₀) • curveVelocity I γ s) r = 0
    rw [cov.alongCurve_sub γ _ _ (hG_coord r) (hSV_coord r), h1, h2, sub_self]
  have h0_coord (r : ℝ) :
      DifferentiableAt ℝ
        (sectionCoord ℝ (F := E) γ (fun s ↦ (0 : TangentSpace I (γ s))) (γ r)) r := by
    have hfun : sectionCoord ℝ (F := E) γ (fun s ↦ (0 : TangentSpace I (γ s))) (γ r) =
        fun _ ↦ 0 := funext fun s ↦ by simp [sectionCoord_apply]
    rw [hfun]
    exact differentiableAt_const 0
  have h0_par (r : ℝ) : cov.alongCurve γ (fun s ↦ (0 : TangentSpace I (γ s))) r = 0 :=
    cov.alongCurve_zero γ r
  exact hcov.eq_of_alongCurve_eq_zero isPreconnected_univ (fun r _ ↦ hγ_md r)
    (fun r _ ↦ hW_coord r) (fun r _ ↦ h0_coord r) (fun r _ ↦ hW_par r) (fun r _ ↦ h0_par r)
    (mem_univ t₁) (mem_univ t) hinit

end Auxiliary

section CriticalAndQuadratic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [ConnectedSpace M]
  [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- If `Hess h = g` everywhere on a geodesically complete, connected, boundaryless, Hausdorff
smooth Riemannian manifold, then `h` admits a critical point `p₀` (`mgradient I h p₀ = 0`). -/
theorem exists_mgradient_eq_zero_of_hessian_eq_inner
    (hcomp : ∀ x : M, IsGeodesicallyCompleteAt I M x) {h : M → ℝ} (hh : ContMDiff I 𝓘(ℝ) ∞ h)
    (hhess : ∀ (x : M) (u v : TangentSpace I x), hessian I h x u v = inner ℝ u v) :
    ∃ p₀ : M, mgradient I h p₀ = 0 := by
  let p : M := Classical.arbitrary M
  let γ := maximalGeodesic I M p (-mgradient I h p)
  have hγ : IsGeodesicCurve I γ := isGeodesicCurve_maximalGeodesic (hcomp p)
  have hfrom := isGeodesicCurveOnFrom_maximalGeodesic (I := I) (M := M) p (-mgradient I h p)
  have hγ0 : γ 0 = p := maximalGeodesic_zero p (-mgradient I h p)
  have hvel0 : curveVelocity I γ 0 = -mgradient I h p := by
    have hdom : expDomain I M p = univ := expDomain_eq_univ_iff.mpr (hcomp p)
    have hgeod : geodesicInterval I M p (-mgradient I h p) = univ := by
      rw [geodesicInterval_eq_preimage_expDomain, hdom, preimage_univ]
    have h1 := hfrom.hasMFDerivAt_zero (by rw [hgeod]; exact Filter.univ_mem)
    simpa only [← curveVelocityWithin_univ, γ] using
      curveVelocityWithin_eq_of_hasMFDerivWithinAt h1.hasMFDerivWithinAt uniqueDiffWithinAt_univ
  have hinit : mgradient I h (γ 0) - ((0 : ℝ) - 1) • curveVelocity I γ 0 = 0 := by
    rw [hγ0, hvel0]; module
  have h1 := mgradient_sub_smul_curveVelocity_eq_zero hh hhess hγ 1 0 hinit 1
  rw [sub_self, zero_smul, sub_zero] at h1
  exact ⟨γ 1, h1⟩

omit [ConnectedSpace M] in
/-- If `Hess h = g` and `mgradient I h p₀ = 0`, then along every radial geodesic
`γ(t) = exp_{p₀}(t v)` we have `mgradient I h (γ t) = t • curveVelocity I γ t`. -/
theorem mgradient_riemannianExp_smul_eq {p₀ : M} {h : M → ℝ} (hp₀ : mgradient I h p₀ = 0)
    (hcomp : IsGeodesicallyCompleteAt I M p₀) (hh : ContMDiff I 𝓘(ℝ) ∞ h)
    (hhess : ∀ (x : M) (u v : TangentSpace I x), hessian I h x u v = inner ℝ u v)
    (v : TangentSpace I p₀) (t : ℝ) :
    mgradient I h (riemannianExp I M p₀ (t • v)) =
      t • curveVelocity I (fun s : ℝ ↦ riemannianExp I M p₀ (s • v)) t := by
  have hγ : IsGeodesicCurve I (fun s : ℝ ↦ riemannianExp I M p₀ (s • v)) :=
    isGeodesicCurve_riemannianExp_smul hcomp
  have hinit : mgradient I h (riemannianExp I M p₀ ((0 : ℝ) • v)) -
      ((0 : ℝ) - 0) • curveVelocity I (fun s : ℝ ↦ riemannianExp I M p₀ (s • v)) 0 = 0 := by
    have hsub : ((0 : ℝ) - 0) • curveVelocity I (fun s : ℝ ↦ riemannianExp I M p₀ (s • v)) 0 =
        0 := by
      rw [sub_self]
      exact zero_smul ℝ _
    have hm0 : mgradient I h (riemannianExp I M p₀ ((0 : ℝ) • v)) = 0 := by
      rw [zero_smul, riemannianExp_zero, hp₀]
    rw [hsub, sub_zero, hm0]
  have ht := mgradient_sub_smul_curveVelocity_eq_zero hh hhess hγ 0 0 hinit t
  simpa only [sub_zero, sub_eq_zero] using ht

omit [ConnectedSpace M] in
/-- **Radial quadratic formula**: if `Hess h = g` on a geodesically complete manifold and
`∇h(p₀) = 0`, then `h(exp_{p₀}(v)) = h(p₀) + (1 / 2) ‖v‖²` for every `v ∈ T_{p₀} M`. -/
theorem apply_riemannianExp_of_hessian_eq_inner {p₀ : M} {h : M → ℝ} (hp₀ : mgradient I h p₀ = 0)
    (hcomp : IsGeodesicallyCompleteAt I M p₀) (hh : ContMDiff I 𝓘(ℝ) ∞ h)
    (hhess : ∀ (x : M) (u v : TangentSpace I x), hessian I h x u v = inner ℝ u v)
    (v : TangentSpace I p₀) :
    h (riemannianExp I M p₀ v) = h p₀ + (1 / 2 : ℝ) * ‖v‖ ^ 2 := by
  let γ : ℝ → M := fun s ↦ riemannianExp I M p₀ (s • v)
  have hγ : IsGeodesicCurve I γ := isGeodesicCurve_riemannianExp_smul hcomp
  have hγ2 : ContMDiff 𝓘(ℝ, ℝ) I 2 γ := (isGeodesicCurve_iff.mp hγ).1
  have hspeed (t : ℝ) : ‖curveVelocity I γ t‖ = ‖v‖ := by
    have hγ_on : IsGeodesicCurveOn I γ univ := isGeodesicCurveOn_univ.mpr hγ
    have hs := hγ_on.norm_curveVelocityWithin_eq isPreconnected_univ (mem_univ t) (mem_univ 0)
    simp only [curveVelocityWithin_univ] at hs
    have h0 : curveVelocity I γ 0 = v := by
      simpa only [γ] using curveVelocity_riemannianExp_smul_zero p₀ v
    exact hs.trans (norm_eq_of_point_eq (by simp [γ]) (heq_of_eq h0))
  have hderiv (t : ℝ) : HasDerivAt (fun s ↦ h (γ s)) (t * ‖v‖ ^ 2) t := by
    have hγ_md : MDifferentiableAt 𝓘(ℝ, ℝ) I γ t := (hγ2 t).mdifferentiableAt (by norm_num)
    have hh_md : MDifferentiableAt I 𝓘(ℝ) h (γ t) := (hh (γ t)).mdifferentiableAt (by simp)
    have hchain := hasDerivAt_comp_curve hh_md (hasMFDerivAt_curveVelocity hγ_md)
    have hgrad_inner : mvfderiv I h (γ t) (curveVelocity I γ t) = t * ‖v‖ ^ 2 := by
      rw [← inner_mgradient, mgradient_riemannianExp_smul_eq hp₀ hcomp hh hhess v t,
        real_inner_smul_left, real_inner_self_eq_norm_sq, hspeed t]
    exact hgrad_inner ▸ hchain
  have hderiv_quad (t : ℝ) :
      HasDerivAt (fun s : ℝ ↦ h p₀ + (s ^ 2 / 2) * ‖v‖ ^ 2) (t * ‖v‖ ^ 2) t := by
    have hd : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := by
      simpa [mul_comm] using ((hasDerivAt_pow 2 t).div_const 2)
    simpa [mul_comm] using (hd.mul_const (‖v‖ ^ 2)).const_add (h p₀)
  have hconst : (fun t : ℝ ↦ h (γ t) - (h p₀ + (t ^ 2 / 2) * ‖v‖ ^ 2)) 1 =
      (fun t : ℝ ↦ h (γ t) - (h p₀ + (t ^ 2 / 2) * ‖v‖ ^ 2)) 0 :=
    is_const_of_deriv_eq_zero (fun t ↦ ((hderiv t).sub (hderiv_quad t)).differentiableAt)
      (fun t ↦ by rw [((hderiv t).sub (hderiv_quad t)).deriv, sub_self]) 1 0
  have h0 : h (γ 0) = h p₀ := by simp [γ]
  have h1 : γ 1 = riemannianExp I M p₀ v := by simp [γ]
  dsimp only at hconst
  rw [h0, h1] at hconst
  linarith

end CriticalAndQuadratic

section ExponentialRigidity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- **Isometric differential of the exponential map**: if `Hess h = g` on a geodesically complete
manifold and `∇h(p₀) = 0`, then `d(exp_{p₀})_v` preserves norms and inner products for every
`v ∈ T_{p₀} M`, making `exp_{p₀} : T_{p₀} M → M` a local Riemannian isometry. -/
theorem isLocalRiemannianIsometry_riemannianExp_of_hessian_eq_inner
    {p₀ : M} {h : M → ℝ} (hcomp : IsGeodesicallyCompleteAt I M p₀) (hh : ContMDiff I 𝓘(ℝ) ∞ h)
    (hhess : ∀ (x : M) (u v : TangentSpace I x), hessian I h x u v = inner ℝ u v)
    (hp₀ : mgradient I h p₀ = 0) :
    IsLocalRiemannianIsometry 𝓘(ℝ, TangentSpace I p₀) I (riemannianExp I M p₀) := by
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hcov := isMetricCompatible_leviCivitaConnection I (M := M)
  have hexp_sm : ContMDiff 𝓘(ℝ, TangentSpace I p₀) I ∞ (riemannianExp I M p₀) := by
    rw [← contMDiffOn_univ, ← expDomain_eq_univ_iff.mpr hcomp]
    exact contMDiffOn_riemannianExp p₀
  have hnorm_eq (v w : TangentSpace I p₀) :
      ‖mfderiv 𝓘(ℝ, TangentSpace I p₀) I (riemannianExp I M p₀) v w‖ = ‖w‖ := by
    let γ : ℝ → M := fun t ↦ riemannianExp I M p₀ (t • v)
    let J : ∀ t : ℝ, TangentSpace I (γ t) :=
      fun t ↦ mfderiv 𝓘(ℝ, TangentSpace I p₀) I (riemannianExp I M p₀) (t • v) (t • w)
    have hdom : expDomain I M p₀ = univ := expDomain_eq_univ_iff.mpr hcomp
    have hgeod : geodesicInterval I M p₀ v = univ := by
      rw [geodesicInterval_eq_preimage_expDomain, hdom, preimage_univ]
    have hJ : IsJacobiFieldOn I γ J univ := by
      have hJ' := isJacobiFieldOn_mfderiv_riemannianExp p₀ v w
      rwa [hgeod] at hJ'
    have hγ : IsGeodesicCurve I γ := isGeodesicCurve_riemannianExp_smul hcomp
    have hγ2 : ContMDiff 𝓘(ℝ, ℝ) I 2 γ := (isGeodesicCurve_iff.mp hγ).1
    have hγ_md (t : ℝ) : MDifferentiableAt 𝓘(ℝ, ℝ) I γ t := (hγ2 t).mdifferentiableAt (by norm_num)
    have hJ0 : J 0 = 0 := by
      dsimp only [J]
      rw [show (0 : ℝ) • w = (0 : TangentSpace 𝓘(ℝ, TangentSpace I p₀) ((0 : ℝ) • v)) from
        zero_smul ℝ w, ContinuousLinearMap.map_zero]
    have hcurv_J (t : ℝ) : (leviCivitaConnection I M).curvatureTensor (γ t) (J t)
        (curveVelocity I γ t) (curveVelocity I γ t) = 0 := by
      rcases eq_or_ne t 0 with rfl | ht
      · rw [hJ0, map_zero, LinearMap.zero_apply, LinearMap.zero_apply]
      · have hg := mgradient_riemannianExp_smul_eq hp₀ hcomp hh hhess v t
        have hvel : curveVelocity I γ t = t⁻¹ • mgradient I h (γ t) := by
          rw [hg, smul_smul, inv_mul_cancel₀ ht, one_smul]
        rw [hvel, LinearMap.map_smul, curvatureTensor_mgradient_eq_zero hh hhess, smul_zero]
    let K : ∀ t : ℝ, TangentSpace I (γ t) := alongCurve (leviCivitaConnection I M) γ J
    have hK_eq : (leviCivitaConnection I M).alongCurveWithin γ J univ = K :=
      funext fun s ↦ (leviCivitaConnection I M).alongCurveWithin_univ γ J s
    have hK_par (t : ℝ) : alongCurve (leviCivitaConnection I M) γ K t = 0 := by
      have h1 := hJ.equation t (mem_univ t)
      rw [curveVelocityWithin_univ, hcurv_J t, add_zero, hK_eq,
        (leviCivitaConnection I M).alongCurveWithin_univ] at h1
      exact h1
    have hJ_coord (t : ℝ) : DifferentiableAt ℝ (sectionCoord ℝ (F := E) γ J (γ t)) t := by
      simpa only [differentiableWithinAt_univ] using
        hJ.differentiableWithinAt_sectionCoord (mem_univ t)
    have hK_coord (t : ℝ) : DifferentiableAt ℝ (sectionCoord ℝ (F := E) γ K (γ t)) t := by
      have h1 := hJ.differentiableWithinAt_sectionCoord_alongCurveWithin (mem_univ t)
      rw [hK_eq, differentiableWithinAt_univ] at h1
      exact h1
    have htK_coord (t : ℝ) :
        DifferentiableAt ℝ (sectionCoord ℝ (F := E) γ (fun r ↦ r • K r) (γ t)) t := by
      rw [sectionCoord_fun_smul]
      exact differentiableAt_id.smul (hK_coord t)
    let L : ∀ t : ℝ, TangentSpace I (γ t) := fun t ↦ J t - t • K t
    have hL_coord (t : ℝ) : DifferentiableAt ℝ (sectionCoord ℝ (F := E) γ L (γ t)) t := by
      rw [sectionCoord_fun_sub]
      exact (hJ_coord t).sub (htK_coord t)
    have hL_par (t : ℝ) : alongCurve (leviCivitaConnection I M) γ L t = 0 := by
      have htK : alongCurve (leviCivitaConnection I M) γ (fun r ↦ r • K r) t = K t := by
        have hsm := alongCurve_smul (leviCivitaConnection I M) γ K (fun r : ℝ ↦ r)
          differentiableAt_id (hK_coord t)
        rw [deriv_id'', one_smul, hK_par t, smul_zero, add_zero] at hsm
        exact hsm
      change alongCurve (leviCivitaConnection I M) γ (fun r ↦ J r - r • K r) t = 0
      rw [alongCurve_sub (leviCivitaConnection I M) γ J _ (hJ_coord t) (htK_coord t), htK, sub_self]
    have h0_coord (t : ℝ) :
        DifferentiableAt ℝ (sectionCoord ℝ (F := E) γ
          (fun r ↦ (0 : TangentSpace I (γ r))) (γ t)) t := by
      have hfun : sectionCoord ℝ (F := E) γ (fun r ↦ (0 : TangentSpace I (γ r))) (γ t) =
          fun _ ↦ 0 := funext fun s ↦ by simp [sectionCoord_apply]
      rw [hfun]
      exact differentiableAt_const 0
    have hL0 : L 0 = 0 := by
      rw [show L 0 = J 0 - (0 : ℝ) • K 0 from rfl, hJ0, zero_smul, sub_zero]
    have hL1 : L 1 = 0 :=
      hcov.eq_of_alongCurve_eq_zero isPreconnected_univ (fun t _ ↦ hγ_md t)
        (fun t _ ↦ hL_coord t) (fun t _ ↦ h0_coord t) (fun t _ ↦ hL_par t)
        (fun t _ ↦ alongCurve_zero (leviCivitaConnection I M) γ t) (mem_univ 0) (mem_univ 1) hL0
    have hJ1 : J 1 = K 1 := by
      have hsub := sub_eq_zero.mp hL1
      simpa only [L, one_smul] using hsub
    have hK_inner : inner ℝ (K 1) (K 1) = inner ℝ (K 0) (K 0) :=
      hcov.inner_eq_of_alongCurveWithin_eq_zero isPreconnected_univ
        (fun t _ ↦ (hγ_md t).mdifferentiableWithinAt)
        (fun t _ ↦ (hK_coord t).differentiableWithinAt)
        (fun t _ ↦ (hK_coord t).differentiableWithinAt)
        (fun t _ ↦ by rw [alongCurveWithin_univ]; exact hK_par t)
        (fun t _ ↦ by rw [alongCurveWithin_univ]; exact hK_par t)
        (mem_univ 1) (mem_univ 0)
    have hK0 : K 0 = w := by
      have hinit := alongCurveWithin_mfderiv_riemannianExp_zero (I := I) (M := M) p₀ v w
      rwa [hgeod, alongCurveWithin_univ] at hinit
    have hK0_inner : inner ℝ (K 0) (K 0) = inner ℝ w w :=
      inner_self_eq_of_point_eq (by simp [γ]) (heq_of_eq hK0)
    have hnorm_K1 : ‖K 1‖ = ‖w‖ := by
      rw [norm_eq_sqrt_real_inner, hK_inner, hK0_inner, ← norm_eq_sqrt_real_inner]
    have hJ1_eq : ‖J 1‖ = ‖K 1‖ := congrArg norm hJ1
    have hJ1_norm : ‖J 1‖ = ‖mfderiv 𝓘(ℝ, TangentSpace I p₀) I (riemannianExp I M p₀) v w‖ := by
      have hv1 : (1 : ℝ) • v = v := one_smul ℝ v
      have hw1 : (1 : ℝ) • w = w := one_smul ℝ w
      refine norm_eq_of_point_eq (by simp [γ]) ?_
      dsimp only [J]
      rw [hv1, hw1]
      exact HEq.rfl
    exact hJ1_norm.symm.trans (hJ1_eq.trans hnorm_K1)
  have hinner (v a b : TangentSpace I p₀) :
      inner ℝ (mfderiv 𝓘(ℝ, TangentSpace I p₀) I (riemannianExp I M p₀) v a)
        (mfderiv 𝓘(ℝ, TangentSpace I p₀) I (riemannianExp I M p₀) v b) = inner ℝ a b := by
    have h1 := congrArg (· ^ 2) (hnorm_eq v (a + b))
    have h2 := congrArg (· ^ 2) (hnorm_eq v a)
    have h3 := congrArg (· ^ 2) (hnorm_eq v b)
    have hmap : mfderiv 𝓘(ℝ, TangentSpace I p₀) I (riemannianExp I M p₀) v (a + b) =
        mfderiv 𝓘(ℝ, TangentSpace I p₀) I (riemannianExp I M p₀) v a +
        mfderiv 𝓘(ℝ, TangentSpace I p₀) I (riemannianExp I M p₀) v b := map_add _ a b
    rw [hmap, norm_add_sq_real, norm_add_sq_real] at h1
    linarith
  have hinv (v : TangentSpace I p₀) :
      (mfderiv 𝓘(ℝ, TangentSpace I p₀) I (riemannianExp I M p₀) v).IsInvertible := by
    let L := mfderiv 𝓘(ℝ, TangentSpace I p₀) I (riemannianExp I M p₀) v
    have hinj : Function.Injective L := by
      intro a b hab
      have hsub : L (a - b) = 0 := by rw [map_sub, hab, sub_self]
      have h0 : ‖(a - b : TangentSpace I p₀)‖ = 0 := by
        have hn := hnorm_eq v (a - b)
        rw [show mfderiv 𝓘(ℝ, TangentSpace I p₀) I (riemannianExp I M p₀) v (a - b) = L (a - b)
          from rfl, hsub, norm_zero] at hn
        exact hn.symm
      exact sub_eq_zero.mp (norm_eq_zero.mp h0)
    have hdim : Module.finrank ℝ (TangentSpace 𝓘(ℝ, TangentSpace I p₀) v) =
        Module.finrank ℝ (TangentSpace I (riemannianExp I M p₀ v)) := by
      rw [(tangentSpaceCastModel 𝓘(ℝ, TangentSpace I p₀) v).toLinearEquiv.finrank_eq,
        (tangentSpaceCastModel I p₀).toLinearEquiv.finrank_eq,
        (tangentSpaceCastModel I (riemannianExp I M p₀ v)).toLinearEquiv.finrank_eq]
    let e := LinearMap.linearEquivOfInjective L.toLinearMap hinj hdim
    exact ⟨e.toContinuousLinearEquiv, ContinuousLinearMap.ext fun w ↦ by
      simp [e]; rfl⟩
  exact ⟨hexp_sm, hinv, hinner⟩

/-- **Properness of the exponential map** under `Hess h = g` and `∇h(p₀) = 0`. -/
theorem isProperMap_riemannianExp_of_hessian_eq_inner
    {p₀ : M} {h : M → ℝ} (hcomp : IsGeodesicallyCompleteAt I M p₀) (hh : ContMDiff I 𝓘(ℝ) ∞ h)
    (hhess : ∀ (x : M) (u v : TangentSpace I x), hessian I h x u v = inner ℝ u v)
    (hp₀ : mgradient I h p₀ = 0) :
    IsProperMap (riemannianExp I M p₀) := by
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  have hcont : Continuous (riemannianExp I M p₀) :=
    (isLocalRiemannianIsometry_riemannianExp_of_hessian_eq_inner
      hcomp hh hhess hp₀).contMDiff.continuous
  refine isProperMap_iff_isCompact_preimage.mpr ⟨hcont, fun K hK ↦ ?_⟩
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · simp
  · obtain ⟨C, hC⟩ := (hK.image hh.continuous).bddAbove
    let R : ℝ := Real.sqrt (2 * max (C - h p₀) 0)
    have hsub : riemannianExp I M p₀ ⁻¹' K ⊆ Metric.closedBall (0 : TangentSpace I p₀) R := by
      intro v hv
      have hv_le : h (riemannianExp I M p₀ v) ≤ C := hC (mem_image_of_mem h hv)
      rw [apply_riemannianExp_of_hessian_eq_inner hp₀ hcomp hh hhess v] at hv_le
      have hsq : ‖v‖ ^ 2 ≤ R ^ 2 := by
        rw [Real.sq_sqrt (by positivity)]
        linarith [le_max_left (C - h p₀) 0]
      have hle_R : ‖v‖ ≤ R := by nlinarith [norm_nonneg v, Real.sqrt_nonneg (2 * max (C - h p₀) 0)]
      simpa only [Metric.mem_closedBall, dist_zero_right] using hle_R
    exact (isCompact_closedBall (0 : TangentSpace I p₀) R).of_isClosed_subset
      (hK.isClosed.preimage hcont) hsub

end ExponentialRigidity

section GlobalRigidity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [ConnectedSpace M]
  [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- **Tashiro's Euclidean rigidity theorem**: if `(M, g)` is a geodesically complete, connected,
Hausdorff, boundaryless smooth Riemannian manifold of dimension `d = finrank ℝ E` admitting a
smooth function `h` with `Hess h = g` everywhere, then there is a global smooth Riemannian isometry
`Φ : EuclideanSpace ℝ (Fin d) ≃ᵢ M` such that `h (Φ x) = h (Φ 0) + (1 / 2) * ‖x‖ ^ 2` for all
`x`. -/
theorem exists_riemannianIsometry_euclideanSpace_of_hessian_eq_inner
    (hcomp : ∀ x : M, IsGeodesicallyCompleteAt I M x) {h : M → ℝ} (hh : ContMDiff I 𝓘(ℝ) ∞ h)
    (hhess : ∀ (x : M) (u v : TangentSpace I x), hessian I h x u v = inner ℝ u v) :
    ∃ Φ : RiemannianIsometry (𝓡 (Module.finrank ℝ E)) I
        (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) M,
      ∀ x : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)),
        h (Φ x) = h (Φ 0) + (1 / 2 : ℝ) * ‖x‖ ^ 2 := by
  obtain ⟨p₀, hp₀⟩ := exists_mgradient_eq_zero_of_hessian_eq_inner hcomp hh hhess
  have hloc_isom := isLocalRiemannianIsometry_riemannianExp_of_hessian_eq_inner
    (hcomp p₀) hh hhess hp₀
  have hproper := isProperMap_riemannianExp_of_hessian_eq_inner (hcomp p₀) hh hhess hp₀
  have hloc_diff : IsLocalDiffeomorph 𝓘(ℝ, TangentSpace I p₀) I ∞ (riemannianExp I M p₀) :=
    isLocalDiffeomorph_of_mfderiv_eq hloc_isom.contMDiff (by simp) fun v ↦ by
      obtain ⟨e, he⟩ := hloc_isom.isInvertible_mfderiv v
      exact ⟨e, he⟩
  have hloc_homeo : IsLocalHomeomorph (riemannianExp I M p₀) := hloc_diff.isLocalHomeomorph
  have hcov_map : IsCoveringMap (riemannianExp I M p₀) :=
    hloc_homeo.isCoveringMap_of_isProperMap hproper
  have hdeg : hcov_map.degree p₀ = 1 := by
    rw [IsCoveringMap.degree_apply, Nat.card_eq_one_iff_exists]
    refine ⟨⟨0, riemannianExp_zero p₀⟩, fun ⟨v, hv⟩ ↦ Subtype.ext ?_⟩
    have hq := apply_riemannianExp_of_hessian_eq_inner hp₀ (hcomp p₀) hh hhess v
    rw [hv] at hq
    have hv0 : ‖v‖ ^ 2 = 0 := by linarith
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hv0)
  have hhomeo : IsHomeomorph (riemannianExp I M p₀) :=
    (hcov_map.isHomeomorph_iff_degree_eq_one_of_preconnected p₀).mpr hdeg
  let d := Module.finrank ℝ E
  let Ψ : RiemannianIsometry 𝓘(ℝ, TangentSpace I p₀) I (TangentSpace I p₀) M :=
    { toDiffeomorph := hloc_diff.diffeomorphOfBijective hhomeo.bijective
      inner_mfderiv' := fun v a b ↦ by
        have hcoe : (hloc_diff.diffeomorphOfBijective hhomeo.bijective :
            TangentSpace I p₀ → M) = riemannianExp I M p₀ :=
          hloc_diff.coe_diffeomorphOfBijective hhomeo.bijective
        rw [hcoe]
        exact hloc_isom.inner_mfderiv v a b }
  let b := (stdOrthonormalBasis ℝ (TangentSpace I p₀)).reindex
    (finCongr (tangentSpaceCastModel I p₀).toLinearEquiv.finrank_eq)
  let L_iso : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] TangentSpace I p₀ := b.repr.symm
  let Φ₀ : RiemannianIsometry (𝓡 d) 𝓘(ℝ, TangentSpace I p₀)
      (EuclideanSpace ℝ (Fin d)) (TangentSpace I p₀) :=
    L_iso.toAffineIsometryEquiv.toRiemannianIsometry
  let Φ : RiemannianIsometry (𝓡 d) I (EuclideanSpace ℝ (Fin d)) M := Φ₀.trans Ψ
  refine ⟨Φ, fun x ↦ ?_⟩
  have hΨ_coe : (Ψ : TangentSpace I p₀ → M) = riemannianExp I M p₀ :=
    hloc_diff.coe_diffeomorphOfBijective hhomeo.bijective
  have hΦ_apply (y : EuclideanSpace ℝ (Fin d)) : Φ y = riemannianExp I M p₀ (L_iso y) := by
    rw [show Φ y = Ψ (Φ₀ y) from RiemannianIsometry.trans_apply Φ₀ Ψ y, hΨ_coe]
    have hΦ₀ : Φ₀ y = L_iso y :=
      congrFun (AffineIsometryEquiv.coe_toRiemannianIsometry L_iso.toAffineIsometryEquiv) y
    rw [hΦ₀]
  rw [hΦ_apply x, hΦ_apply 0, map_zero, riemannianExp_zero,
    apply_riemannianExp_of_hessian_eq_inner hp₀ (hcomp p₀) hh hhess (L_iso x), L_iso.norm_map]

/-- **Constant-multiple Hessian rigidity**: if `Hess u = k g` with `k ≠ 0` on a geodesically
complete, connected, Hausdorff, boundaryless smooth Riemannian manifold, then `M` is globally
isometric to `EuclideanSpace ℝ (Fin d)` via `Φ` with `u (Φ x) = u (Φ 0) + (k / 2) * ‖x‖ ^ 2`. -/
theorem exists_riemannianIsometry_of_hessian_eq_smul_inner
    (hcomp : ∀ x : M, IsGeodesicallyCompleteAt I M x) {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) ∞ u)
    {k : ℝ} (hk : k ≠ 0)
    (hhess : ∀ (x : M) (a b : TangentSpace I x), hessian I u x a b = k * inner ℝ a b) :
    ∃ Φ : RiemannianIsometry (𝓡 (Module.finrank ℝ E)) I
        (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) M,
      ∀ x : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)),
        u (Φ x) = u (Φ 0) + (k / 2 : ℝ) * ‖x‖ ^ 2 := by
  let h : M → ℝ := fun x ↦ k⁻¹ * u x
  have hh : ContMDiff I 𝓘(ℝ) ∞ h := contMDiff_const.mul hu
  have hhess_h (x : M) (a b : TangentSpace I x) : hessian I h x a b = inner ℝ a b := by
    change hessian I (k⁻¹ • u) x a b = inner ℝ a b
    rw [hessian_smul I k⁻¹ (hu.of_le (by simp)) x a b, hhess x a b,
      ← mul_assoc, inv_mul_cancel₀ hk, one_mul]
  obtain ⟨Φ, hΦ⟩ := exists_riemannianIsometry_euclideanSpace_of_hessian_eq_inner hcomp hh hhess_h
  refine ⟨Φ, fun x ↦ ?_⟩
  have hx := congrArg (k * ·) (hΦ x)
  dsimp only [h] at hx
  rw [← mul_assoc, mul_inv_cancel₀ hk, one_mul, mul_add, ← mul_assoc, mul_inv_cancel₀ hk,
    one_mul] at hx
  rw [hx]
  ring

/-- **Positive potential Hessian rigidity**: if `u > 0` is non-constant and `Hess u = k g` on a
geodesically complete, connected, Hausdorff, boundaryless smooth Riemannian manifold, then
necessarily `0 < k`, and there is a global smooth Riemannian isometry
`Φ : EuclideanSpace ℝ (Fin d) ≃ᵢ M` with `0 < u (Φ 0)` and
`u (Φ x) = u (Φ 0) + (k / 2) * ‖x‖ ^ 2`. -/
theorem exists_riemannianIsometry_of_hessian_eq_smul_inner_of_pos
    (hcomp : ∀ x : M, IsGeodesicallyCompleteAt I M x) {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) ∞ u)
    (hu_pos : ∀ x : M, 0 < u x) (hu_nc : ∃ x y : M, u x ≠ u y) {k : ℝ}
    (hhess : ∀ (x : M) (a b : TangentSpace I x), hessian I u x a b = k * inner ℝ a b) :
    0 < k ∧ ∃ Φ : RiemannianIsometry (𝓡 (Module.finrank ℝ E)) I
        (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) M,
      0 < u (Φ 0) ∧ ∀ x : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)),
        u (Φ x) = u (Φ 0) + (k / 2 : ℝ) * ‖x‖ ^ 2 := by
  have hd_pos : 0 < Module.finrank ℝ E := by
    by_contra hd0
    have hd : Module.finrank ℝ E = 0 := Nat.eq_zero_of_not_pos hd0
    obtain ⟨x, y, hxy⟩ := hu_nc
    obtain ⟨Φ, _⟩ := exists_riemannianIsometry_of_hessian_eq_smul_inner
      hcomp hu one_ne_zero fun a v w ↦ by
        have hsub : Subsingleton (TangentSpace I a) := by
          rw [← Module.finrank_zero_iff (R := ℝ),
            (tangentSpaceCastModel I a).toLinearEquiv.finrank_eq]
          exact hd
        rw [Subsingleton.elim v 0, hessian_zero_left, inner_zero_left, mul_zero]
    have hx' : x = Φ (Φ.symm x) := (Φ.apply_symm_apply x).symm
    have hy' : y = Φ (Φ.symm y) := (Φ.apply_symm_apply y).symm
    have hsubE : Subsingleton (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) := by
      rw [← Module.finrank_zero_iff (R := ℝ), finrank_euclideanSpace_fin]; exact hd
    exact hxy (by rw [hx', hy', Subsingleton.elim (Φ.symm x) (Φ.symm y)])
  rcases lt_trichotomy k 0 with hk_neg | rfl | hk_pos
  · obtain ⟨Φ, hΦ⟩ := exists_riemannianIsometry_of_hessian_eq_smul_inner
      hcomp hu hk_neg.ne hhess
    have hu0 : 0 < u (Φ 0) := hu_pos (Φ 0)
    have hrad : 0 ≤ 2 * u (Φ 0) / (-k) + 1 := by
      have hkpos : 0 < -k := neg_pos.mpr hk_neg
      positivity
    let r : ℝ := Real.sqrt (2 * u (Φ 0) / (-k) + 1)
    let x : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
      EuclideanSpace.single ⟨0, hd_pos⟩ r
    have hnorm : ‖x‖ ^ 2 = 2 * u (Φ 0) / (-k) + 1 := by
      have hnx : ‖x‖ = |r| := by simp [x]
      rw [hnx, sq_abs, Real.sq_sqrt hrad]
    have hneg_val : u (Φ x) ≤ 0 := by
      rw [hΦ x, hnorm]
      have hk_nz : k ≠ 0 := hk_neg.ne
      have hid : u (Φ 0) + (k / 2 : ℝ) * (2 * u (Φ 0) / (-k) + 1) = k / 2 := by
        field_simp [hk_nz]
        ring
      rw [hid]
      linarith
    exact absurd (hu_pos (Φ x)) (not_lt.mpr hneg_val)
  · obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hd_pos.ne'
    have h0 : ∀ (x : M) (a b : TangentSpace I x), hessian I u x a b = 0 := fun x a b ↦ by
      rw [hhess x a b, zero_mul]
    obtain ⟨N, _, _, _, _, _, _, _, Φ, -, a, b, ha, haff⟩ :=
      isometric_splitting_of_hessian_eq_zero (n := n) hn hcomp hu hu_nc h0
    let y₀ : N := Classical.arbitrary N
    let t : ℝ := -(b + 1) / a
    have hval : u (Φ (t, y₀)) = -1 := by
      rw [haff t y₀]
      dsimp only [t]
      field_simp [ha]
      ring
    exact absurd (hu_pos (Φ (t, y₀))) (by linarith)
  · obtain ⟨Φ, hΦ⟩ := exists_riemannianIsometry_of_hessian_eq_smul_inner
      hcomp hu hk_pos.ne' hhess
    exact ⟨hk_pos, Φ, hu_pos (Φ 0), hΦ⟩

end GlobalRigidity

section CompleteMetricSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [ConnectedSpace M]
  [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]

/-- Metric-completeness form of `exists_riemannianIsometry_euclideanSpace_of_hessian_eq_inner`. -/
theorem exists_riemannianIsometry_euclideanSpace_of_hessian_eq_inner_of_completeSpace
    {h : M → ℝ} (hh : ContMDiff I 𝓘(ℝ) ∞ h)
    (hhess : ∀ (x : M) (u v : TangentSpace I x), hessian I h x u v = inner ℝ u v) :
    ∃ Φ : RiemannianIsometry (𝓡 (Module.finrank ℝ E)) I
        (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) M,
      ∀ x : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)),
        h (Φ x) = h (Φ 0) + (1 / 2 : ℝ) * ‖x‖ ^ 2 :=
  exists_riemannianIsometry_euclideanSpace_of_hessian_eq_inner
    (fun x ↦ isGeodesicallyCompleteAt_of_completeSpace x) hh hhess

/-- Metric-completeness form of `exists_riemannianIsometry_of_hessian_eq_smul_inner_of_pos`. -/
theorem exists_riemannianIsometry_of_hessian_eq_smul_inner_of_pos_of_completeSpace
    {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) ∞ u) (hu_pos : ∀ x : M, 0 < u x)
    (hu_nc : ∃ x y : M, u x ≠ u y) {k : ℝ}
    (hhess : ∀ (x : M) (a b : TangentSpace I x), hessian I u x a b = k * inner ℝ a b) :
    0 < k ∧ ∃ Φ : RiemannianIsometry (𝓡 (Module.finrank ℝ E)) I
        (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) M,
      0 < u (Φ 0) ∧ ∀ x : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)),
        u (Φ x) = u (Φ 0) + (k / 2 : ℝ) * ‖x‖ ^ 2 :=
  exists_riemannianIsometry_of_hessian_eq_smul_inner_of_pos
    (fun x ↦ isGeodesicallyCompleteAt_of_completeSpace x) hu hu_pos hu_nc hhess

end CompleteMetricSpace

section Witnesses

/-- Concrete `[Nontrivial]` witnesses on `EuclideanSpace ℝ (Fin 2)`:
1. `h₁(x) = (1 / 2) ‖x‖²` satisfies `Hess h₁ = g`.
2. `h₂(x) = -(1 / 2) ‖x‖²` satisfies `Hess h₂ = -g` (showing why positivity `0 < u` in
   `exists_riemannianIsometry_of_hessian_eq_smul_inner_of_pos` is needed to force `0 < k`).
3. `h₃(x) = x₀²` fails `Hess h₃ = k g`. -/
theorem tashiro_euclidean_two_witnesses :
    let h₁ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
    let h₂ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ -(1 / 2 : ℝ) * ‖x‖ ^ 2
    let h₃ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ x 0 ^ 2
    Nontrivial (EuclideanSpace ℝ (Fin 2)) ∧
      (∀ (x : EuclideanSpace ℝ (Fin 2)) (u v : TangentSpace (𝓡 2) x),
        hessian (𝓡 2) h₁ x u v = inner ℝ u v) ∧
      (∀ (x : EuclideanSpace ℝ (Fin 2)) (u v : TangentSpace (𝓡 2) x),
        hessian (𝓡 2) h₂ x u v = (-1 : ℝ) * inner ℝ u v) ∧
      ¬ (∃ k : ℝ, ∀ (x : EuclideanSpace ℝ (Fin 2)) (u v : TangentSpace (𝓡 2) x),
        hessian (𝓡 2) h₃ x u v = k * inner ℝ u v) := by
  let _ : IsContMDiffRiemannianBundle (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2))
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ TangentSpace (𝓡 2) x) :=
    IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
  let h₁ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
  let h₂ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ -(1 / 2 : ℝ) * ‖x‖ ^ 2
  let h₃ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ x 0 ^ 2
  have hh₁ : ∀ (x : EuclideanSpace ℝ (Fin 2)) (u v : TangentSpace (𝓡 2) x),
      hessian (𝓡 2) h₁ x u v = inner ℝ u v := fun x u v ↦ by
    have hsq_sm : ContMDiff (𝓡 2) 𝓘(ℝ) 2 (fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖z‖ ^ 2) :=
      contMDiff_iff_contDiff.mpr (contDiff_norm_sq ℝ)
    rw [show h₁ = (1 / 2 : ℝ) • fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖z‖ ^ 2 from rfl,
      hessian_smul (𝓡 2) (1 / 2 : ℝ) hsq_sm x u v, hessian_norm_sq_model_space x u v,
      ← fromTangentSpaceₗᵢ_apply x u, ← fromTangentSpaceₗᵢ_apply x v,
      (fromTangentSpaceₗᵢ x).inner_map_map]
    ring
  have hh₁_sm : ContMDiff (𝓡 2) 𝓘(ℝ) 2 h₁ :=
    contMDiff_iff_contDiff.mpr (contDiff_const.mul (contDiff_norm_sq ℝ))
  have hh₂ : ∀ (x : EuclideanSpace ℝ (Fin 2)) (u v : TangentSpace (𝓡 2) x),
      hessian (𝓡 2) h₂ x u v = (-1 : ℝ) * inner ℝ u v := fun x u v ↦ by
    have heq : h₂ = (-1 : ℝ) • h₁ := funext fun y ↦ by dsimp [h₁, h₂]; ring
    rw [heq, hessian_smul (𝓡 2) (-1 : ℝ) hh₁_sm x u v, hh₁ x u v]
  refine ⟨inferInstance, hh₁, hh₂, ?_⟩
  rintro ⟨k, hk⟩
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let v₀ := (tangentSpaceCastModel (𝓡 2) (0 : EuclideanSpace ℝ (Fin 2))).symm e₀
  let v₁ := (tangentSpaceCastModel (𝓡 2) (0 : EuclideanSpace ℝ (Fin 2))).symm e₁
  have hgrad₃ : mgradient (𝓡 2) h₃ =
      fun y ↦ (tangentSpaceCastModel (𝓡 2) y).symm ((2 * y 0) • e₀) := funext fun y ↦ by
    apply (tangentSpaceCastModel (𝓡 2) y).injective; apply ext_inner_right ℝ; intro w
    have hL : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0 ^ 2) ((2 * y 0) • L) y := by
      simpa [L, smul_eq_mul] using (L.hasFDerivAt (x := y)).pow 2
    rw [ContinuousLinearEquiv.apply_symm_apply, inner_smul_left]
    have h1 := inner_mgradient_model_space (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0 ^ 2) y w
    rw [hL.fderiv] at h1
    have hid : inner ℝ (tangentSpaceCastModel (𝓡 2) y (mgradient (𝓡 2) h₃ y)) w =
        inner ℝ (mgradient (𝓡 2) h₃ y) ((tangentSpaceCastModel (𝓡 2) y).symm w) := rfl
    rw [hid]
    change inner ℝ (mgradient (𝓡 2) (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0 ^ 2) y)
        ((tangentSpaceCastModel (𝓡 2) y).symm w) = _ at h1
    rw [h1, smul_apply, smul_eq_mul, real_inner_comm,
      EuclideanSpace.inner_single_right]
    simp [L]
  have hcov₃ (u : TangentSpace (𝓡 2) (0 : EuclideanSpace ℝ (Fin 2))) :
      leviCivitaConnection (𝓡 2) (EuclideanSpace ℝ (Fin 2))
        (fun y : EuclideanSpace ℝ (Fin 2) ↦
          (tangentSpaceCastModel (𝓡 2) y).symm ((2 * y 0) • e₀)) 0 u =
        (tangentSpaceCastModel (𝓡 2) 0).symm ((2 * (tangentSpaceCastModel (𝓡 2) 0 u) 0) • e₀) := by
    apply (tangentSpaceCastModel (𝓡 2) (0 : EuclideanSpace ℝ (Fin 2))).injective
    have hd0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ 2 * y 0) ((2 : ℝ) • L) 0 := by
      simpa [L] using L.hasFDerivAt.const_mul 2
    have hd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦
        (tangentSpaceCastModel (𝓡 2) y).symm ((2 * y 0) • e₀))
        (((2 : ℝ) • L).smulRight e₀) 0 := hd0.smul_const e₀
    conv_lhs => rw [((tangentSpaceCastModel (𝓡 2) 0).symm_apply_apply u).symm]
    rw [leviCivitaConnection_eq_fderiv_model_space hd.differentiableAt, hd.fderiv,
      ContinuousLinearEquiv.apply_symm_apply]; simp [L]
  have h00 : hessian (𝓡 2) h₃ 0 v₀ v₀ = 2 := by
    rw [(𝓡 2).hessian_eq_inner_leviCivitaConnection_mgradient, hgrad₃, hcov₃]
    change inner ℝ ((2 * (tangentSpaceCastModel (𝓡 2) 0 v₀) 0) • e₀)
      (tangentSpaceCastModel (𝓡 2) 0 v₀) = 2; rw [real_inner_smul_left]; simp [v₀, e₀]
  have h11 : hessian (𝓡 2) h₃ 0 v₁ v₁ = 0 := by
    rw [(𝓡 2).hessian_eq_inner_leviCivitaConnection_mgradient, hgrad₃, hcov₃]
    change inner ℝ ((2 * (tangentSpaceCastModel (𝓡 2) 0 v₁) 0) • e₀)
      (tangentSpaceCastModel (𝓡 2) 0 v₁) = 0; rw [real_inner_smul_left]; simp [v₁, e₀, e₁]
  have heq0 := hk 0 v₀ v₀
  have heq1 := hk 0 v₁ v₁
  have hnorm0 : inner ℝ v₀ v₀ = 1 := by
    change inner ℝ e₀ e₀ = 1; rw [EuclideanSpace.inner_single_right]; simp [e₀]
  have hnorm1 : inner ℝ v₁ v₁ = 1 := by
    change inner ℝ e₁ e₁ = 1; rw [EuclideanSpace.inner_single_right]; simp [e₁]
  rw [h00, hnorm0, mul_one] at heq0
  rw [h11, hnorm1, mul_one] at heq1
  linarith

end Witnesses

end TauCeti.Manifold

end

