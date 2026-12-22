/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.GeodesicSphere
public import Mathlib.Analysis.Normed.Module.Connected
public import TauCeti.Geometry.Manifold.IsManifold.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Hyperbolic.UpperHalfSpace.Metric
public import TauCeti.Geometry.Manifold.Riemannian.Scaling
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Geodesic
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic

import TauCeti.Geometry.Manifold.Riemannian.Isometry.Exponential
import TauCeti.Geometry.Manifold.Riemannian.Jacobi.Comparison
import TauCeti.Geometry.Manifold.Riemannian.Jacobi.Exponential.Metric.Basic
import TauCeti.Geometry.Manifold.Riemannian.Jacobi.Exponential.Metric.Jets
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Radius
import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Distance
import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Isometry

/-!
# Space Forms and Constant-Curvature Models

This module constructs concrete complete simply connected space-form models for every curvature sign
(`b = 0`, `b > 0`, `b < 0`) in every dimension `d + 1 ≥ 1`, proves constant-rescaling invariance of
geodesics and normal balls, establishes explicit normal-ball radii for each model, and provides
concrete nontrivial witnesses combining space forms with geodesic-sphere embeddings from
`PaperLib.Geometry.Riemannian.GeodesicSphere`.

## Main declarations
* `TauCeti.hasConstantSectionalCurvature_euclideanSpace`,
  `TauCeti.isNormalDomain_ball_unitSphere`,
  `TauCeti.sphereModelMetric`, `TauCeti.sphereModelMetric_def`,
  `TauCeti.hasConstantSectionalCurvature_sphereModel`, `TauCeti.isNormalDomain_ball_sphereModel`,
  `TauCeti.coe_riemannianExp_upperHalfSpace`, `TauCeti.isNormalDomain_univ_upperHalfSpace`,
  `TauCeti.isNormalDomain_ball_upperHalfSpace`, `TauCeti.hyperbolicModelMetric`,
  `TauCeti.hyperbolicModelMetric_def`, `TauCeti.hasConstantSectionalCurvature_hyperbolicModel`,
  `TauCeti.completeSpace_hyperbolicModel`, `TauCeti.isNormalDomain_ball_hyperbolicModel`,
  `TauCeti.exists_spaceForm_normalBall`:
  complete constant-curvature space-form models for all `b : ℝ` with explicit normal balls.
* `TauCeti.flatSphereCylinder_witness`, `TauCeti.sphericalGeodesicSphere_witness`:
  concrete `[Nontrivial]` witnesses in `ℝ^3 × ℝ^ℓ` and `S^3`.
-/

public noncomputable section

open Bundle CovariantDerivative Function Manifold Metric Set Topology
open PaperLib.Geometry.Riemannian
open scoped Bundle ContDiff ENNReal InnerProductSpace Manifold NNReal TauCeti Topology

namespace TauCeti

/-! ### 1. Constant-rescaling invariance of geodesics and normal balls -/

section ConstantRescaling

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Constant positive rescaling of a smooth metric preserves the Christoffel map of its
Levi-Civita connection. -/
private theorem christoffelMap_leviCivitaConnection_rescale_const
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {c : ℝ} (hc : 0 < c) {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ E) (x : M) :
    (let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
        ⟨(g.rescale (fun _ ↦ c) contMDiff_const fun _ ↦ hc).toRiemannianMetric⟩;
      let _ : IsContMDiffRiemannianBundle I 1 E (fun y : M ↦ TangentSpace I y) :=
        IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp);
      Manifold.christoffelMap b ((leviCivitaConnection I M).isCovariantDerivativeOn
        (s := (trivializationAt E (TangentSpace I) x).baseSet)) x) =
    (let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩;
      let _ : IsContMDiffRiemannianBundle I 1 E (fun y : M ↦ TangentSpace I y) :=
        IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp);
      Manifold.christoffelMap b ((leviCivitaConnection I M).isCovariantDerivativeOn
        (s := (trivializationAt E (TangentSpace I) x).baseSet)) x) := by
  let g' := g.rescale (fun _ ↦ c) contMDiff_const fun _ ↦ hc
  let e := trivializationAt E (TangentSpace I) x
  have hx : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) x
  ext v u
  have hmd : MDiffAt (T% (fun y : M ↦ e.symm y v)) x := by
    let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
    exact TangentBundle.mdifferentiableAt_trivializationAt_symm_apply x v
  have hlc := g.leviCivitaConnection_rescale_const_apply (by simp) hc hmd
  have h1 := by
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g'.toRiemannianMetric⟩
    let _ : IsContMDiffRiemannianBundle I 1 E (fun y : M ↦ TangentSpace I y) :=
      IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
    exact Manifold.covariantDerivative_symm_apply_symm b
      ((leviCivitaConnection I M).isCovariantDerivativeOn (s := e.baseSet)) hx v u
  have h2 := by
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩
    let _ : IsContMDiffRiemannianBundle I 1 E (fun y : M ↦ TangentSpace I y) :=
      IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
    exact Manifold.covariantDerivative_symm_apply_symm b
      ((leviCivitaConnection I M).isCovariantDerivativeOn (s := e.baseSet)) hx v u
  have heq : e.symm x
      (let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g'.toRiemannianMetric⟩;
        let _ : IsContMDiffRiemannianBundle I 1 E (fun y : M ↦ TangentSpace I y) :=
          IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp);
        Manifold.christoffelMap b ((leviCivitaConnection I M).isCovariantDerivativeOn
          (s := e.baseSet)) x v u) =
      e.symm x
        (let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩;
          let _ : IsContMDiffRiemannianBundle I 1 E (fun y : M ↦ TangentSpace I y) :=
            IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp);
          Manifold.christoffelMap b ((leviCivitaConnection I M).isCovariantDerivativeOn
            (s := e.baseSet)) x v u) := by
    rw [← h1, ← h2]
    exact DFunLike.congr_fun hlc (e.symm x u)
  have hlin := congrArg (e.continuousLinearMapAt ℝ x) heq
  rw [e.continuousLinearMapAt_apply_of_mem ℝ hx, e.continuousLinearMapAt_apply_of_mem ℝ hx,
    e.apply_mk_symm hx, e.apply_mk_symm hx] at hlin
  exact hlin

/-- Constant positive rescaling preserves `expDomain` and `riemannianExp`. -/
private theorem exp_rescale_const [I.Boundaryless] [T2Space M]
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {c : ℝ} (hc : 0 < c) (p : M) :
    ((let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
        ⟨(g.rescale (fun _ ↦ c) contMDiff_const fun _ ↦ hc).toRiemannianMetric⟩;
      Manifold.expDomain I M p) =
      (let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩;
        Manifold.expDomain I M p)) ∧
    ((let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
        ⟨(g.rescale (fun _ ↦ c) contMDiff_const fun _ ↦ hc).toRiemannianMetric⟩;
      Manifold.riemannianExp I M p) =
      (let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩;
        Manifold.riemannianExp I M p)) := by
  let g' := g.rescale (fun _ ↦ c) contMDiff_const fun _ ↦ hc
  have hgeo (γ : ℝ → M) (s : Set ℝ) :
      (let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g'.toRiemannianMetric⟩;
        let _ : IsContMDiffRiemannianBundle I 1 E (fun y : M ↦ TangentSpace I y) :=
          IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp);
        Manifold.IsGeodesicCurveOn I γ s) ↔
      (let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩;
        let _ : IsContMDiffRiemannianBundle I 1 E (fun y : M ↦ TangentSpace I y) :=
          IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp);
        Manifold.IsGeodesicCurveOn I γ s) := by
    by_cases hs : UniqueDiffOn ℝ s
    · let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
      have h1 :=
        let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g'.toRiemannianMetric⟩
        let _ : IsContMDiffRiemannianBundle I 1 E (fun y : M ↦ TangentSpace I y) :=
          IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
        Manifold.isGeodesicCurveOn_iff_chart (I := I) (M := M) (γ := γ) hs
      have h2 :=
        let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩
        let _ : IsContMDiffRiemannianBundle I 1 E (fun y : M ↦ TangentSpace I y) :=
          IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
        Manifold.isGeodesicCurveOn_iff_chart (I := I) (M := M) (γ := γ) hs
      rw [h1, h2]
      exact and_congr_right fun _ ↦ forall₂_congr fun r _ ↦ by
        rw [christoffelMap_leviCivitaConnection_rescale_const g hc]
    · exact ⟨fun h ↦ absurd (let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
          ⟨g'.toRiemannianMetric⟩; h.uniqueDiffOn) hs,
        fun h ↦ absurd (let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
          ⟨g.toRiemannianMetric⟩; h.uniqueDiffOn) hs⟩
  have hfrom (γ : ℝ → M) (s : Set ℝ) (v : TangentSpace I p) :
      (let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g'.toRiemannianMetric⟩;
        let _ : IsContMDiffRiemannianBundle I 1 E (fun y : M ↦ TangentSpace I y) :=
          IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp);
        Manifold.IsGeodesicCurveOnFrom I γ s p v) ↔
      (let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩;
        let _ : IsContMDiffRiemannianBundle I 1 E (fun y : M ↦ TangentSpace I y) :=
          IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp);
        Manifold.IsGeodesicCurveOnFrom I γ s p v) :=
    ⟨fun h ↦
      have ⟨h1, h2, h3⟩ :=
        let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g'.toRiemannianMetric⟩
        (⟨(hgeo γ s).1 h.isGeodesicCurveOn, h.zero_mem, h.initial_eq⟩ : _ ∧ _ ∧ _)
      let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩
      let _ : IsContMDiffRiemannianBundle I 1 E (fun y : M ↦ TangentSpace I y) :=
        IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
      ⟨h1, h2, h3⟩,
     fun h ↦
      have ⟨h1, h2, h3⟩ :=
        let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩
        (⟨(hgeo γ s).2 h.isGeodesicCurveOn, h.zero_mem, h.initial_eq⟩ : _ ∧ _ ∧ _)
      let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g'.toRiemannianMetric⟩
      let _ : IsContMDiffRiemannianBundle I 1 E (fun y : M ↦ TangentSpace I y) :=
        IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
      ⟨h1, h2, h3⟩⟩
  have hint (v : TangentSpace I p) :
      (let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g'.toRiemannianMetric⟩;
        Manifold.geodesicInterval I M p v) =
      (let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩;
        Manifold.geodesicInterval I M p v) := by
    ext t
    simp only [Manifold.mem_geodesicInterval_iff]
    exact exists_congr fun γ ↦ exists_congr fun a ↦ exists_congr fun b ↦
      and_congr_left fun _ ↦ hfrom γ (Ioo a b) v
  refine ⟨by ext v; simp only [Manifold.mem_expDomain_iff, hint], funext fun v ↦ ?_⟩
  by_cases hv : (let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩;
      (1 : ℝ) ∈ Manifold.geodesicInterval I M p v)
  · obtain ⟨γ, a, b, hγ, h1⟩ := (let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
      ⟨g.toRiemannianMetric⟩; (Manifold.mem_geodesicInterval_iff (I := I) (M := M)).1 hv)
    refine (?_ : _ = γ 1).trans (?_ : _ = γ 1).symm
    · let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g'.toRiemannianMetric⟩
      rw [Manifold.riemannianExp_def]
      exact ((hfrom γ (Ioo a b) v).2 hγ).eqOn_maximalGeodesic h1
    · let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩
      rw [Manifold.riemannianExp_def]; exact hγ.eqOn_maximalGeodesic h1
  · have hv' : ¬ (let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
        ⟨g'.toRiemannianMetric⟩; (1 : ℝ) ∈ Manifold.geodesicInterval I M p v) := fun h ↦
      hv (Eq.mp (congrArg (fun s : Set ℝ ↦ (1 : ℝ) ∈ s) (hint v)) h)
    refine (?_ : _ = p).trans (?_ : _ = p).symm
    · let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g'.toRiemannianMetric⟩
      rw [Manifold.riemannianExp_def]; exact Manifold.maximalGeodesic_eq_of_not_mem hv'
    · let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩
      rw [Manifold.riemannianExp_def]; exact Manifold.maximalGeodesic_eq_of_not_mem hv

/-- An injective differential of `riemannianExp` at an exponential-domain vector yields a local
diffeomorphism at that vector. Abstracting the manifold avoids unfolding concrete metric bundles. -/
private theorem isLocalDiffeomorphAt_riemannianExp_of_injective_mfderiv
    [I.Boundaryless] [T2Space M]
    [RiemannianBundle (fun y : M ↦ TangentSpace I y)]
    [IsContMDiffRiemannianBundle I ∞ E (fun y : M ↦ TangentSpace I y)]
    {p : M} {v : TangentSpace I p} (hv : v ∈ Manifold.expDomain I M p)
    (hinj : Injective (mfderiv 𝓘(ℝ, TangentSpace I p) I (Manifold.riemannianExp I M p) v)) :
    IsLocalDiffeomorphAt 𝓘(ℝ, TangentSpace I p) I ∞ (Manifold.riemannianExp I M p) v := by
  let _ : FiniteDimensional ℝ (TangentSpace I p) := inferInstanceAs (FiniteDimensional ℝ E)
  let _ : FiniteDimensional ℝ (TangentSpace I (Manifold.riemannianExp I M p v)) :=
    inferInstanceAs (FiniteDimensional ℝ E)
  let e := (mfderiv 𝓘(ℝ, TangentSpace I p) I (Manifold.riemannianExp I M p) v).toLinearMap
    |>.linearEquivOfInjective hinj (by simp [TauCeti.finrank_tangentSpace])
  exact isLocalDiffeomorphAt_of_mfderiv_eq (Manifold.contMDiffOn_riemannianExp (I := I) p)
    (Manifold.isOpen_expDomain (I := I) p) hv BoundarylessManifold.isInteriorPoint (by simp)
    (e := e.toContinuousLinearEquiv) (by ext; simp [e])

/-- On any constant-curvature-`1` manifold, `riemannianExp` is a local diffeomorphism at every
exponential-domain vector of norm `< π`. -/
private theorem isLocalDiffeomorphAt_riemannianExp_of_const_curv_one
    [I.Boundaryless] [T2Space M]
    [RiemannianBundle (fun y : M ↦ TangentSpace I y)]
    [IsContMDiffRiemannianBundle I ∞ E (fun y : M ↦ TangentSpace I y)]
    (hK : (leviCivitaConnection I M).HasConstantSectionalCurvature
      (isMetricCompatible_leviCivitaConnection I) 1)
    {p : M} {v : TangentSpace I p} (hv : v ∈ Manifold.expDomain I M p) (hvlt : ‖v‖ < Real.pi) :
    IsLocalDiffeomorphAt 𝓘(ℝ, TangentSpace I p) I ∞ (Manifold.riemannianExp I M p) v := by
  refine isLocalDiffeomorphAt_riemannianExp_of_injective_mfderiv hv
    ((injective_iff_map_eq_zero _).2 fun w hw ↦ ?_)
  let w' : TangentSpace I p := w
  have hinner := Manifold.inner_mfderiv_riemannianExp_of_hasSectionalCurvatureAt
    (I := I) (M := M) (p := p) (v := v) (κ := 1) hv (fun t _ ↦ hK.hasSectionalCurvatureAt _) w' w'
  have hw' : mfderiv 𝓘(ℝ, TangentSpace I p) I (Manifold.riemannianExp I M p) v w' = 0 := hw
  rw [hw', inner_zero_left] at hinner
  have hs_pos : 0 < curvatureSine (1 * ‖v‖ ^ 2) 1 := by
    rw [one_mul]
    refine curvatureSine_pos zero_lt_one fun hpos ↦ ?_
    rw [Real.sqrt_sq (norm_nonneg v)]
    exact (one_lt_div (norm_pos_iff.mpr fun h0 ↦ by simp [h0] at hpos)).2 hvlt
  set a : ℝ := ⟪(ℝ ∙ v).starProjection w', (ℝ ∙ v).starProjection w'⟫_ℝ
  set b : ℝ := ⟪w' - (ℝ ∙ v).starProjection w', w' - (ℝ ∙ v).starProjection w'⟫_ℝ
  have ha_nn : 0 ≤ a := real_inner_self_nonneg
  have hb_nn : 0 ≤ b := real_inner_self_nonneg
  have ha0 : a = 0 := by nlinarith [pow_pos hs_pos 2]
  have hb0 : b = 0 := by nlinarith [pow_pos hs_pos 2]
  exact (sub_eq_zero.1 ((inner_self_eq_zero (𝕜 := ℝ)).1 hb0)).trans
    ((inner_self_eq_zero (𝕜 := ℝ)).1 ha0)

/-- Transport `IsNormalDomain` across two equal `RiemannianMetric` structures on
`TangentSpace I`. -/
private theorem isNormalDomain_ball_of_riemannianBundle_eq
    (inst : RiemannianBundle (fun y : M ↦ TangentSpace I y))
    (instM : let _ := inst; IsContMDiffRiemannianBundle I ∞ E (fun y : M ↦ TangentSpace I y))
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (hg : inst.g = g.toRiemannianMetric) {p : M} {r : ℝ}
    (hU : let _ := inst; let _ := instM; Manifold.IsNormalDomain I M p (Metric.ball 0 r)) :
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩
    Manifold.IsNormalDomain I M p (Metric.ball 0 r) := by
  obtain ⟨_⟩ := inst; subst hg; exact hU

/-- A normal ball of radius `r / √c` for `g` transfers to a normal ball of radius `r` for `c • g`.
-/
private theorem isNormalDomain_ball_rescale_const [I.Boundaryless] [T2Space M]
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {c r : ℝ} (hc : 0 < c) (p : M)
    (hU : let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩;
      Manifold.IsNormalDomain I M p (Metric.ball 0 (r / Real.sqrt c))) :
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
      ⟨(g.rescale (fun _ ↦ c) contMDiff_const fun _ ↦ hc).toRiemannianMetric⟩
    Manifold.IsNormalDomain I M p (Metric.ball 0 r) := by
  let g' := g.rescale (fun _ ↦ c) contMDiff_const fun _ ↦ hc
  obtain ⟨hdom_eq, hexp_eq⟩ := exp_rescale_const g hc p
  have hball_eq :
      (let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g'.toRiemannianMetric⟩;
        Metric.ball (0 : TangentSpace I p) r) =
      (let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩;
        Metric.ball (0 : TangentSpace I p) (r / Real.sqrt c)) := by
    ext v
    have h1 : (let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g'.toRiemannianMetric⟩;
        ‖v‖) = Real.sqrt (g'.inner p v v) :=
      let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g'.toRiemannianMetric⟩
      norm_eq_sqrt_real_inner v
    have h2 : (let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩;
        ‖v‖) = Real.sqrt (g.inner p v v) :=
      let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩
      norm_eq_sqrt_real_inner v
    have hmem1 : (v ∈ (let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
          ⟨g'.toRiemannianMetric⟩; Metric.ball (0 : TangentSpace I p) r)) ↔
        (let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g'.toRiemannianMetric⟩;
          ‖v‖) < r :=
      let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g'.toRiemannianMetric⟩
      mem_ball_zero_iff
    have hmem2 : (v ∈ (let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
          ⟨g.toRiemannianMetric⟩; Metric.ball (0 : TangentSpace I p) (r / Real.sqrt c))) ↔
        (let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩;
          ‖v‖) < r / Real.sqrt c :=
      let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩
      mem_ball_zero_iff
    rw [hmem1, hmem2, h1, h2, ContMDiffRiemannianMetric.rescale_inner, Real.sqrt_mul hc.le,
      lt_div_iff₀' (Real.sqrt_pos.mpr hc)]
  have hsub : (let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g'.toRiemannianMetric⟩;
        Metric.ball (0 : TangentSpace I p) r) ⊆
      (let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g'.toRiemannianMetric⟩;
        Manifold.expDomain I M p) := by
    rw [hball_eq, hdom_eq]; exact let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
      ⟨g.toRiemannianMetric⟩; hU.subset_expDomain
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g'.toRiemannianMetric⟩
  refine ⟨Metric.isOpen_ball,
    by rw [hball_eq]; exact let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
        ⟨g.toRiemannianMetric⟩; hU.zero_mem,
    by rw [hball_eq]; exact let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
        ⟨g.toRiemannianMetric⟩; hU.starConvex,
    hsub,
    by rw [hball_eq, hexp_eq]; exact let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
        ⟨g.toRiemannianMetric⟩; hU.injOn,
    fun ⟨v, hv⟩ ↦ ?_⟩
  have hv' : v ∈ (let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩;
      Metric.ball (0 : TangentSpace I p) (r / Real.sqrt c)) := by rwa [← hball_eq]
  have hdomv : v ∈ Manifold.expDomain I M p := hsub hv
  have hdomv' : v ∈ (let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
      ⟨g.toRiemannianMetric⟩; Manifold.expDomain I M p) := by rwa [← hdom_eq]
  refine isLocalDiffeomorphAt_riemannianExp_of_injective_mfderiv hdomv fun w₁ w₂ hEq ↦ ?_
  have hinj_g : Injective (let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
      ⟨g.toRiemannianMetric⟩;
      mfderiv 𝓘(ℝ, TangentSpace I p) I (Manifold.riemannianExp I M p) v) :=
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩
    hU.injective_mfderiv_riemannianExp hv'
  have hderiv_eq (w : TangentSpace I p) :
      mfderiv 𝓘(ℝ, TangentSpace I p) I (Manifold.riemannianExp I M p) v w =
        (let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩;
          mfderiv 𝓘(ℝ, TangentSpace I p) I (Manifold.riemannianExp I M p) v w) := by
    have h1 := Manifold.curveVelocity_riemannianExp_add_smul (I := I) (M := M) (p := p)
      (v := v) (w := w) (u := 0) (by simpa only [zero_smul, add_zero] using hdomv)
    rw [zero_smul, add_zero] at h1
    have h2' : (let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩;
        Manifold.curveVelocity I (fun s : ℝ ↦ Manifold.riemannianExp I M p (v + s • w)) 0 =
          mfderiv 𝓘(ℝ, TangentSpace I p) I (Manifold.riemannianExp I M p) v w) := by
      let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩
      have h := Manifold.curveVelocity_riemannianExp_add_smul (I := I) (M := M) (p := p)
        (v := v) (w := w) (u := 0) (by simpa only [zero_smul, add_zero] using hdomv')
      rwa [zero_smul, add_zero] at h
    have hcurve : (fun s : ℝ ↦ Manifold.riemannianExp I M p (v + s • w)) =
        (fun s : ℝ ↦ (let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
          ⟨g.toRiemannianMetric⟩; Manifold.riemannianExp I M p (v + s • w))) :=
      funext fun s ↦ congrFun hexp_eq (v + s • w)
    exact h1.symm.trans ((congrArg (fun γ ↦ Manifold.curveVelocity I γ 0) hcurve).trans h2')
  exact hinj_g (by rw [← hderiv_eq w₁, ← hderiv_eq w₂]; exact hEq)

end ConstantRescaling

/-! ### 2. Concrete complete space-form models (`b = 0`, `b > 0`, `b < 0`) -/

section FlatModel

/-- Euclidean space `ℝ^(d + 1)` has constant sectional curvature `0`. -/
theorem hasConstantSectionalCurvature_euclideanSpace (d : ℕ) :
    (leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1)))
      (EuclideanSpace ℝ (Fin (d + 1)))).HasConstantSectionalCurvature
      (isMetricCompatible_leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1)))) 0 :=
  CovariantDerivative.hasConstantSectionalCurvature_zero_of_curvatureTensor_eq_zero _ _
    Manifold.curvatureTensor_leviCivitaConnection_model_space

end FlatModel

section SphericalModel

/-- On the unit round sphere `S^n` of an `(n + 1)`-dimensional inner product space, every tangent
ball `Metric.ball 0 r` with `0 < r ≤ π` is a normal domain at every base point `p`. -/
theorem isNormalDomain_ball_unitSphere {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} [Fact (Module.finrank ℝ E = n + 1)] (p : Metric.sphere (0 : E) 1)
    {r : ℝ} (hr : 0 < r) (hrpi : r ≤ Real.pi) :
    Manifold.IsNormalDomain (𝓡 n) (Metric.sphere (0 : E) 1) p (Metric.ball 0 r) := by
  have hdim : Module.finrank ℝ E = n + 1 := Fact.out
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  have hexp_univ : Manifold.expDomain (𝓡 n) (Metric.sphere (0 : E) 1) p = Set.univ := by
    refine eq_univ_of_forall fun v ↦ ?_
    by_cases hv : v = 0
    · subst hv; exact Manifold.zero_mem_expDomain (I := 𝓡 n) (M := Metric.sphere (0 : E) 1) p
    have ha : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
    let u : TangentSpace (𝓡 n) p := ‖v‖⁻¹ • v
    have hu : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ ha]
    let q : Metric.sphere (0 : E) 1 :=
      ⟨mvfderiv (𝓡 n) ((↑) : Metric.sphere (0 : E) 1 → E) p u,
        mem_sphere_zero_iff_norm.mpr (by rw [← norm_tangentSpace_sphere, hu])⟩
    have hgeo := (isGeodesicCurveOnFrom_sphereGreatCircle p q
      (inner_coe_mvfderiv_subtypeVal_sphere p u) u rfl).comp_mul_left ‖v‖
      uniqueDiffOn_univ (mapsTo_univ _ _) (mem_univ _)
    rw [show ‖v‖ • u = v from smul_inv_smul₀ ha v] at hgeo
    rw [Manifold.mem_expDomain_iff, Manifold.mem_geodesicInterval_iff]
    exact ⟨_, -1, 2, hgeo.mono (uniqueDiffOn_Ioo _ _) (subset_univ _) (by norm_num), by norm_num⟩
  refine ⟨Metric.isOpen_ball, Metric.mem_ball_self hr,
    (convex_ball (0 : TangentSpace (𝓡 n) p) r).starConvex (Metric.mem_ball_self hr),
    hexp_univ.symm ▸ subset_univ _, fun v hv w hw hvw ↦ ?_, fun ⟨v, hv⟩ ↦
      isLocalDiffeomorphAt_riemannianExp_of_const_curv_one hasConstantSectionalCurvature_sphere
        (hexp_univ.symm ▸ mem_univ v) ((mem_ball_zero_iff.1 hv).trans_le hrpi)⟩
  have hvlt : ‖v‖ < Real.pi := (mem_ball_zero_iff.1 hv).trans_le hrpi
  have hwlt : ‖w‖ < Real.pi := (mem_ball_zero_iff.1 hw).trans_le hrpi
  have hcoe := congrArg (Subtype.val : Metric.sphere (0 : E) 1 → E) hvw
  rw [coe_riemannianExp_sphere, coe_riemannianExp_sphere] at hcoe
  have hcos : Real.cos ‖v‖ = Real.cos ‖w‖ := by
    have hp1 : inner ℝ (p : E) (p : E) = 1 := by
      rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.1 p.property, one_pow]
    simpa only [inner_add_right, real_inner_smul_right, hp1, mul_one,
      inner_coe_mvfderiv_subtypeVal_sphere, mul_zero, add_zero] using
      congrArg (inner ℝ (p : E)) hcoe
  have hnorm_eq : ‖v‖ = ‖w‖ :=
    Real.strictAntiOn_cos.injOn ⟨norm_nonneg v, hvlt.le⟩ ⟨norm_nonneg w, hwlt.le⟩ hcos
  by_cases hv0 : ‖v‖ = 0
  · rw [norm_eq_zero.1 hv0, norm_eq_zero.1 (hnorm_eq.symm.trans hv0)]
  · have hvpos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hv0)
    have hsin_pos : 0 < Real.sin ‖v‖ / ‖v‖ :=
      div_pos (Real.sin_pos_of_pos_of_lt_pi hvpos hvlt) hvpos
    rw [← hnorm_eq] at hcoe
    exact injective_mvfderiv_subtypeVal_sphere p
      (smul_right_injective E hsin_pos.ne' (add_left_cancel hcoe))

/-- The round metric of constant sectional curvature `b > 0` on `S^(d + 1)`, namely
`sphereRoundMetricOfRadius (1 / Real.sqrt b) _`. -/
@[expose] def sphereModelMetric (d : ℕ) {b : ℝ} (hb : 0 < b) :
    let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (d + 2))) = d + 1 + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    ContMDiffRiemannianMetric (𝓡 (d + 1)) ∞ (EuclideanSpace ℝ (Fin (d + 1)))
      (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1 ↦
        TangentSpace (𝓡 (d + 1)) x) :=
  let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (d + 2))) = d + 1 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  sphereRoundMetricOfRadius (1 / Real.sqrt b) (div_pos one_pos (Real.sqrt_pos.mpr hb))

/-- Definitional formula for `sphereModelMetric`. -/
theorem sphereModelMetric_def (d : ℕ) {b : ℝ} (hb : 0 < b) :
    let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (d + 2))) = d + 1 + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    sphereModelMetric d hb =
      sphereRoundMetricOfRadius (1 / Real.sqrt b) (div_pos one_pos (Real.sqrt_pos.mpr hb)) := by
  rfl

/-- The spherical model `S^(d + 1)(1 / √b)` (`b > 0`) has constant sectional curvature `b`. -/
theorem hasConstantSectionalCurvature_sphereModel (d : ℕ) {b : ℝ} (hb : 0 < b) :
    let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (d + 2))) = d + 1 + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    let _ : RiemannianBundle (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1 ↦
        TangentSpace (𝓡 (d + 1)) x) := ⟨(sphereModelMetric d hb).toRiemannianMetric⟩
    (leviCivitaConnection (𝓡 (d + 1))
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1)).HasConstantSectionalCurvature
      (isMetricCompatible_leviCivitaConnection (𝓡 (d + 1))) b := by
  let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (d + 2))) = d + 1 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have h := hasConstantSectionalCurvature_sphereRoundMetricOfRadius
    (E := EuclideanSpace ℝ (Fin (d + 2))) (n := d + 1)
    (r := 1 / Real.sqrt b) (div_pos one_pos (Real.sqrt_pos.mpr hb))
  have hcurv : ((1 / Real.sqrt b) ^ 2)⁻¹ = b := by
    rw [one_div, inv_pow, inv_inv, Real.sq_sqrt hb.le]
  rwa [hcurv] at h

/-- On the spherical model `S^(d + 1)(1 / √b)` (`b > 0`), every tangent ball `Metric.ball 0 r`
with `0 < r ≤ π / √b` is a normal domain at every base point `p`. -/
theorem isNormalDomain_ball_sphereModel (d : ℕ) {b r : ℝ} (hb : 0 < b) (hr : 0 < r)
    (hrpi : r ≤ Real.pi / Real.sqrt b)
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1) :
    let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (d + 2))) = d + 1 + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    let _ : RiemannianBundle (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1 ↦
        TangentSpace (𝓡 (d + 1)) x) := ⟨(sphereModelMetric d hb).toRiemannianMetric⟩
    Manifold.IsNormalDomain (𝓡 (d + 1))
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1) p (Metric.ball 0 r) := by
  let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (d + 2))) = d + 1 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  let g0 : ContMDiffRiemannianMetric (𝓡 (d + 1)) ∞ (EuclideanSpace ℝ (Fin (d + 1)))
      (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1 ↦
        TangentSpace (𝓡 (d + 1)) x) :=
    (sphereRoundMetric (E := EuclideanSpace ℝ (Fin (d + 2))) (n := d + 1)).ofLE le_top
  have hc : 0 < (1 / Real.sqrt b) ^ 2 := pow_pos (div_pos one_pos (Real.sqrt_pos.mpr hb)) 2
  have hrad : r / Real.sqrt ((1 / Real.sqrt b) ^ 2) = r * Real.sqrt b := by
    rw [Real.sqrt_sq (div_nonneg zero_le_one (Real.sqrt_nonneg b)), one_div, div_inv_eq_mul]
  have hU0 :=
    isNormalDomain_ball_unitSphere (E := EuclideanSpace ℝ (Fin (d + 2))) (n := d + 1) p
      (mul_pos hr (Real.sqrt_pos.mpr hb)) ((le_div_iff₀ (Real.sqrt_pos.mpr hb)).1 hrpi)
  rw [← hrad] at hU0
  have hU1 := isNormalDomain_ball_rescale_const g0 hc p
    (isNormalDomain_ball_of_riemannianBundle_eq inferInstance inferInstance g0
      (ContMDiffRiemannianMetric.toRiemannianMetric_ofLE _ _).symm hU0)
  let g1 := g0.rescale (fun _ ↦ (1 / Real.sqrt b) ^ 2) contMDiff_const fun _ ↦ hc
  have hmeq : g1.toRiemannianMetric = (sphereModelMetric d hb).toRiemannianMetric := by
    have hinner :
        g1.toRiemannianMetric.inner = (sphereModelMetric d hb).toRiemannianMetric.inner := by
      ext x v w
      change g1.inner x v w = (sphereModelMetric d hb).inner x v w
      rw [ContMDiffRiemannianMetric.rescale_inner, ContMDiffRiemannianMetric.ofLE_inner,
        sphereRoundMetric_inner, sphereModelMetric_def, sphereRoundMetricOfRadius_inner,
        inner_tangentSpace_sphere]
    cases h1 : g1.toRiemannianMetric
    cases h2 : (sphereModelMetric d hb).toRiemannianMetric
    rw [h1, h2] at hinner
    simp only at hinner
    subst hinner
    rfl
  exact isNormalDomain_ball_of_riemannianBundle_eq ⟨g1.toRiemannianMetric⟩
    (Bundle.instIsContMDiffRiemannianBundle g1) (sphereModelMetric d hb) hmeq hU1

end SphericalModel

section HyperbolicModel

/-- Positivity of the denominator `curvatureCosine (-‖v‖²) τ - v.snd * curvatureSine (-‖v‖²) τ`
for every `v ∈ E × ℝ` and `τ ∈ ℝ`. -/
private theorem upperHalfSpaceGeodesic_denom_pos {E : Type*} [NormedAddCommGroup E]
    (v : WithLp 2 (E × ℝ)) (τ : ℝ) :
    0 < curvatureCosine (-‖v‖ ^ 2) τ - v.snd * curvatureSine (-‖v‖ ^ 2) τ := by
  have hfg : curvatureCosine (-‖v‖ ^ 2) τ ^ 2 - ‖v‖ ^ 2 * curvatureSine (-‖v‖ ^ 2) τ ^ 2 = 1 := by
    linarith [curvatureCosine_sq_add_mul_curvatureSine_sq (-‖v‖ ^ 2) τ]
  have hnorm : ‖v‖ ^ 2 = ‖v.fst‖ ^ 2 + v.snd ^ 2 := by
    simpa [Real.norm_eq_abs, sq_abs] using WithLp.prod_norm_sq_eq_of_L2 v
  have hf_pos : 0 < curvatureCosine (-‖v‖ ^ 2) τ := by
    rcases eq_or_lt_of_le (sq_nonneg ‖v‖) with h0 | hpos
    · rw [← h0, neg_zero, curvatureCosine_zero_left]
      exact zero_lt_one
    · rw [curvatureCosine_of_neg (neg_lt_zero.mpr hpos)]
      exact Real.cosh_pos _
  nlinarith [mul_nonneg (sq_nonneg ‖v.fst‖) (sq_nonneg (curvatureSine (-‖v‖ ^ 2) τ)),
    sq_nonneg (curvatureCosine (-‖v‖ ^ 2) τ + v.snd * curvatureSine (-‖v‖ ^ 2) τ)]

/-- Explicit closed-form geodesic in `UpperHalfSpace E` starting at `(0, 1)` with initial velocity
`v ∈ E × ℝ`. -/
private def upperHalfSpaceGeodesic {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v : WithLp 2 (E × ℝ)) (τ : ℝ) : UpperHalfSpace E :=
  let D := curvatureCosine (-‖v‖ ^ 2) τ - v.snd * curvatureSine (-‖v‖ ^ 2) τ
  UpperHalfSpace.mk
    (WithLp.toLp 2 ((curvatureSine (-‖v‖ ^ 2) τ / D) • v.fst, 1 / D))
    (div_pos one_pos (upperHalfSpaceGeodesic_denom_pos v τ))

/-- Explicit closed-form formula for the exponential map of `UpperHalfSpace E` at `(0, 1)`. -/
theorem coe_riemannianExp_upperHalfSpace {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (v : TangentSpace 𝓘(ℝ, WithLp 2 (E × ℝ)) (UpperHalfSpace.basePoint (E := E))) :
    let w : WithLp 2 (E × ℝ) :=
      tangentSpaceCastModel 𝓘(ℝ, WithLp 2 (E × ℝ)) (UpperHalfSpace.basePoint (E := E)) v
    let f := curvatureCosine (-‖w‖ ^ 2) 1
    let g := curvatureSine (-‖w‖ ^ 2) 1
    let D := f - w.snd * g
    (Manifold.riemannianExp 𝓘(ℝ, WithLp 2 (E × ℝ)) (UpperHalfSpace E)
      (UpperHalfSpace.basePoint (E := E)) v : WithLp 2 (E × ℝ)) =
      WithLp.toLp 2 ((g / D) • w.fst, 1 / D) := by
  let p : UpperHalfSpace E := UpperHalfSpace.basePoint
  let w : WithLp 2 (E × ℝ) := tangentSpaceCastModel 𝓘(ℝ, WithLp 2 (E × ℝ)) p v
  let fFn : ℝ → ℝ := curvatureCosine (-‖w‖ ^ 2)
  let gFn : ℝ → ℝ := curvatureSine (-‖w‖ ^ 2)
  let DFn : ℝ → ℝ := fun τ ↦ fFn τ - w.snd * gFn τ
  let D1Fn : ℝ → ℝ := fun τ ↦ ‖w‖ ^ 2 * gFn τ - w.snd * fFn τ
  have hDpos (τ : ℝ) : 0 < DFn τ := upperHalfSpaceGeodesic_denom_pos w τ
  have hfg (τ : ℝ) : fFn τ ^ 2 - ‖w‖ ^ 2 * gFn τ ^ 2 = 1 := by
    linarith [curvatureCosine_sq_add_mul_curvatureSine_sq (-‖w‖ ^ 2) τ]
  have hDFn_deriv (τ : ℝ) : HasDerivAt DFn (D1Fn τ) τ :=
    (by simpa only [neg_neg] using hasDerivAt_curvatureCosine (-‖w‖ ^ 2) τ :
      HasDerivAt fFn (‖w‖ ^ 2 * gFn τ) τ).sub
      ((hasDerivAt_curvatureSine (-‖w‖ ^ 2) τ).const_mul w.snd)
  have hD1Fn_deriv (τ : ℝ) : HasDerivAt D1Fn (‖w‖ ^ 2 * DFn τ) τ :=
    (((hasDerivAt_curvatureSine (-‖w‖ ^ 2) τ).const_mul (‖w‖ ^ 2)).sub
      ((by simpa only [neg_neg] using hasDerivAt_curvatureCosine (-‖w‖ ^ 2) τ :
        HasDerivAt fFn (‖w‖ ^ 2 * gFn τ) τ).const_mul w.snd)).congr_deriv (by simp only [DFn]; ring)
  let cFn : ℝ → WithLp 2 (E × ℝ) := fun τ ↦ WithLp.toLp 2 ((gFn τ / DFn τ) • w.fst, 1 / DFn τ)
  let c1Fn : ℝ → WithLp 2 (E × ℝ) :=
    fun τ ↦ WithLp.toLp 2 ((1 / DFn τ ^ 2) • w.fst, -D1Fn τ / DFn τ ^ 2)
  have hc_hasDeriv (τ : ℝ) : HasDerivAt cFn (c1Fn τ) τ := by
    have hDne : DFn τ ≠ 0 := (hDpos τ).ne'
    have hq1 : HasDerivAt (fun t ↦ gFn t / DFn t) (1 / DFn τ ^ 2) τ :=
      ((hasDerivAt_curvatureSine (-‖w‖ ^ 2) τ).div (hDFn_deriv τ) hDne).congr_deriv (by
        have hnum : fFn τ * DFn τ - gFn τ * D1Fn τ = 1 := by simp only [DFn, D1Fn]; linarith [hfg τ]
        rw [hnum])
    have hq2 : HasDerivAt (fun t ↦ 1 / DFn t) (-D1Fn τ / DFn τ ^ 2) τ :=
      ((hasDerivAt_const τ 1).div (hDFn_deriv τ) hDne).congr_deriv (by simp)
    exact (WithLp.linearEquiv 2 ℝ (E × ℝ)).symm.toContinuousLinearEquiv.hasFDerivAt.comp_hasDerivAt
      τ ((hq1.smul_const w.fst).prodMk hq2)
  have hc1_hasDeriv (τ : ℝ) : HasDerivAt c1Fn (WithLp.toLp 2 ((-2 * D1Fn τ / DFn τ ^ 3) • w.fst,
      (2 * D1Fn τ ^ 2 - ‖w‖ ^ 2 * DFn τ ^ 2) / DFn τ ^ 3)) τ := by
    have hDne : DFn τ ≠ 0 := (hDpos τ).ne'
    have hD2_deriv : HasDerivAt (fun t ↦ DFn t ^ 2) (2 * DFn τ * D1Fn τ) τ :=
      ((hDFn_deriv τ).pow 2).congr_deriv (by ring)
    have hfst : HasDerivAt (fun t ↦ 1 / DFn t ^ 2) (-2 * D1Fn τ / DFn τ ^ 3) τ :=
      ((hasDerivAt_const τ 1).div hD2_deriv (pow_ne_zero 2 hDne)).congr_deriv (by
        field_simp [hDne]; ring)
    have hsnd : HasDerivAt (fun t ↦ -D1Fn t / DFn t ^ 2)
        ((2 * D1Fn τ ^ 2 - ‖w‖ ^ 2 * DFn τ ^ 2) / DFn τ ^ 3) τ :=
      ((hD1Fn_deriv τ).neg.div hD2_deriv (pow_ne_zero 2 hDne)).congr_deriv (by
        simp only [Pi.neg_apply]; field_simp [hDne]; ring)
    exact (WithLp.linearEquiv 2 ℝ (E × ℝ)).symm.toContinuousLinearEquiv.hasFDerivAt.comp_hasDerivAt
      τ ((hfst.smul_const w.fst).prodMk hsnd)
  have hcoe_geod : UpperHalfSpace.coe ∘ upperHalfSpaceGeodesic w = cFn :=
    funext fun τ ↦ UpperHalfSpace.coe_mk _ _
  have hgamma_smooth : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, WithLp 2 (E × ℝ)) 2 (upperHalfSpaceGeodesic w) := by
    rw [← UpperHalfSpace.contMDiff_coe_comp_iff, hcoe_geod, contMDiff_iff_contDiff]
    have hD_smooth : ContDiff ℝ 2 DFn :=
      ((contDiff_curvatureCosine (-‖w‖ ^ 2)).sub
        (contDiff_const.mul (contDiff_curvatureSine (-‖w‖ ^ 2)))).of_le (by simp)
    exact (WithLp.linearEquiv 2 ℝ (E × ℝ)).symm.toContinuousLinearEquiv.contDiff.comp <|
      ((((contDiff_curvatureSine (-‖w‖ ^ 2)).of_le (by simp)).div hD_smooth
        fun τ ↦ (hDpos τ).ne').smul contDiff_const).prodMk
        (contDiff_const.div hD_smooth fun τ ↦ (hDpos τ).ne')
  have hext (τ : ℝ) : extChartAt 𝓘(ℝ, WithLp 2 (E × ℝ)) (upperHalfSpaceGeodesic w τ) ∘
      upperHalfSpaceGeodesic w = cFn := by
    ext1 t
    rw [Function.comp_apply, extChartAt_coe, Function.comp_apply, modelWithCornersSelf_coe, id_eq,
      UpperHalfSpace.chartAt_apply]
    exact congrFun hcoe_geod t
  have hgeo_on : Manifold.IsGeodesicCurveOn 𝓘(ℝ, WithLp 2 (E × ℝ))
      (upperHalfSpaceGeodesic w) Set.univ := by
    rw [Manifold.isGeodesicCurveOn_iff_chart uniqueDiffOn_univ]
    refine ⟨hgamma_smooth.contMDiffOn, fun τ _ ↦ ?_⟩
    rw [hext τ, derivWithin_univ, derivWithin_univ,
      show deriv cFn = c1Fn from funext fun t ↦ (hc_hasDeriv t).deriv,
      (hc1_hasDeriv τ).deriv, UpperHalfSpace.christoffelMap_leviCivitaConnection_apply,
      show UpperHalfSpace.height (upperHalfSpaceGeodesic w τ) = 1 / DFn τ from
        UpperHalfSpace.height_mk _ _, one_div, inv_inv]
    have hDne : DFn τ ≠ 0 := (hDpos τ).ne'
    have hnorm : ‖w‖ ^ 2 = ‖w.fst‖ ^ 2 + w.snd ^ 2 := by
      simpa [Real.norm_eq_abs, sq_abs] using WithLp.prod_norm_sq_eq_of_L2 w
    have hspeed : inner ℝ (c1Fn τ) (c1Fn τ) = ‖w‖ ^ 2 / DFn τ ^ 2 := by
      rw [real_inner_self_eq_norm_sq, WithLp.prod_norm_sq_eq_of_L2]
      simp only [c1Fn, WithLp.toLp_fst, WithLp.toLp_snd, norm_smul, Real.norm_eq_abs,
        mul_pow, sq_abs]
      have halg : ‖w.fst‖ ^ 2 + D1Fn τ ^ 2 = ‖w‖ ^ 2 * DFn τ ^ 2 := by
        simp only [DFn, D1Fn]; nlinarith [hfg τ, hnorm]
      field_simp [hDne]; linarith
    rw [hspeed]
    apply (WithLp.ext_iff 2).2
    refine Prod.ext ?_ ?_
    · simp only [c1Fn, WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_zero, WithLp.toLp_snd,
        Prod.fst_add, Prod.smul_fst, Prod.fst_zero, smul_zero, zero_add, sub_eq_add_neg,
        smul_add, smul_smul, ← neg_smul]
      rw [← add_smul, ← add_smul]
      convert zero_smul ℝ w.fst
      field_simp [hDne]; ring
    · simp only [c1Fn, WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_sub, WithLp.ofLp_zero,
        WithLp.toLp_snd, Prod.snd_add, Prod.smul_snd, Prod.snd_sub, Prod.snd_zero,
        smul_eq_mul, mul_one]
      field_simp [hDne]; ring
  have h0 : upperHalfSpaceGeodesic w 0 = p := by
    apply UpperHalfSpace.ext
    rw [show (upperHalfSpaceGeodesic w 0 : WithLp 2 (E × ℝ)) = cFn 0 from congrFun hcoe_geod 0,
      show (p : WithLp 2 (E × ℝ)) = WithLp.toLp 2 (0, 1) from UpperHalfSpace.coe_basePoint]
    simp [cFn, fFn, gFn, DFn]
  have hvel : cast (congrArg (TangentSpace 𝓘(ℝ, WithLp 2 (E × ℝ))) h0)
      (Manifold.curveVelocityWithin 𝓘(ℝ, WithLp 2 (E × ℝ))
        (upperHalfSpaceGeodesic w) Set.univ 0) = v := by
    have hcoord : tangentSpaceCastModel 𝓘(ℝ, WithLp 2 (E × ℝ)) (upperHalfSpaceGeodesic w 0)
        (Manifold.curveVelocityWithin 𝓘(ℝ, WithLp 2 (E × ℝ))
          (upperHalfSpaceGeodesic w) Set.univ 0) = w := by
      have hdv := Manifold.derivWithin_extChartAt_comp_curve (I := 𝓘(ℝ, WithLp 2 (E × ℝ)))
        (s := Set.univ) (t := 0) hgamma_smooth.continuous.continuousWithinAt
      rw [hext 0, derivWithin_univ, (hc_hasDeriv 0).deriv] at hdv
      refine hdv.symm.trans ((WithLp.ext_iff 2).2 ?_)
      simp only [c1Fn, fFn, gFn, DFn, D1Fn, curvatureCosine_zero_right, curvatureSine_zero_right,
        mul_zero, sub_zero, one_pow, div_one, one_smul, mul_one, zero_sub, neg_neg]; rfl
    apply (tangentSpaceCastModel 𝓘(ℝ, WithLp 2 (E × ℝ)) p).injective
    have hcast : ∀ {a b : UpperHalfSpace E} (hab : a = b)
        (x : TangentSpace 𝓘(ℝ, WithLp 2 (E × ℝ)) a),
        tangentSpaceCastModel 𝓘(ℝ, WithLp 2 (E × ℝ)) b
          (cast (congrArg (TangentSpace 𝓘(ℝ, WithLp 2 (E × ℝ))) hab) x) =
        tangentSpaceCastModel 𝓘(ℝ, WithLp 2 (E × ℝ)) a x := by intro _ _ hab _; subst hab; rfl
    exact (hcast h0 _).trans hcoord
  have hgeofrom : Manifold.IsGeodesicCurveOnFrom 𝓘(ℝ, WithLp 2 (E × ℝ))
      (upperHalfSpaceGeodesic w) Set.univ p v :=
    ⟨hgeo_on, mem_univ 0, TotalSpace.ext h0 ((cast_heq _ _).symm.trans (heq_of_eq hvel))⟩
  dsimp only
  change (Manifold.riemannianExp 𝓘(ℝ, WithLp 2 (E × ℝ)) (UpperHalfSpace E) p v :
      WithLp 2 (E × ℝ)) = cFn 1
  rw [Manifold.riemannianExp_def, hgeofrom.eq_maximalGeodesic_of_univ 1]
  exact congrFun hcoe_geod 1

/-- **Global normal domain of hyperbolic upper half-space.**
The entire tangent space at `UpperHalfSpace.basePoint` is a normal domain of `UpperHalfSpace E`. -/
theorem isNormalDomain_univ_upperHalfSpace {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    Manifold.IsNormalDomain 𝓘(ℝ, WithLp 2 (E × ℝ)) (UpperHalfSpace E)
      (UpperHalfSpace.basePoint (E := E)) Set.univ := by
  let _ : MetricSpace (UpperHalfSpace E) :=
    MetricSpace.ofRiemannianMetric 𝓘(ℝ, WithLp 2 (E × ℝ)) (UpperHalfSpace E)
  have _ : CompleteSpace (UpperHalfSpace E) := UpperHalfSpace.completeSpace_of_riemannianMetric
  have hexp_univ : Manifold.expDomain 𝓘(ℝ, WithLp 2 (E × ℝ)) (UpperHalfSpace E)
      (UpperHalfSpace.basePoint (E := E)) = Set.univ :=
    Manifold.expDomain_eq_univ_of_completeSpace (UpperHalfSpace.basePoint (E := E))
  have hld : IsLocalDiffeomorphOn
      𝓘(ℝ, TangentSpace 𝓘(ℝ, WithLp 2 (E × ℝ)) (UpperHalfSpace.basePoint (E := E)))
      𝓘(ℝ, WithLp 2 (E × ℝ)) ∞
      (Manifold.riemannianExp 𝓘(ℝ, WithLp 2 (E × ℝ)) (UpperHalfSpace E)
        (UpperHalfSpace.basePoint (E := E))) Set.univ := fun ⟨v, _⟩ ↦
    isLocalDiffeomorphAt_riemannianExp_of_injective_mfderiv (hexp_univ.symm ▸ mem_univ v)
      ((injective_iff_map_eq_zero _).2 fun w hw ↦ by
        let w' : TangentSpace 𝓘(ℝ, WithLp 2 (E × ℝ)) (UpperHalfSpace.basePoint (E := E)) := w
        have hle := Manifold.norm_le_norm_mfderiv_riemannianExp_of_sectionalCurvature_nonpos
          (I := 𝓘(ℝ, WithLp 2 (E × ℝ))) (M := UpperHalfSpace E)
          (hexp_univ.symm ▸ mem_univ v)
          (fun _ _ u z huz ↦ by
            rw [(UpperHalfSpace.hasConstantSectionalCurvature.hasSectionalCurvatureAt
              _).sectionalCurvature_eq u z huz]
            norm_num) w'
        have hw' : mfderiv 𝓘(ℝ, TangentSpace 𝓘(ℝ, WithLp 2 (E × ℝ))
            (UpperHalfSpace.basePoint (E := E))) 𝓘(ℝ, WithLp 2 (E × ℝ))
            (Manifold.riemannianExp 𝓘(ℝ, WithLp 2 (E × ℝ)) (UpperHalfSpace E)
              (UpperHalfSpace.basePoint (E := E))) v w' = 0 := hw
        rw [hw', norm_zero] at hle
        exact norm_le_zero_iff.mp hle)
  refine ⟨isOpen_univ, mem_univ 0, starConvex_univ 0, hexp_univ.symm ▸ Subset.rfl, ?_, hld⟩
  intro v₁ _ v₂ _ hv
  set w₁ := tangentSpaceCastModel 𝓘(ℝ, WithLp 2 (E × ℝ)) (UpperHalfSpace.basePoint (E := E)) v₁
  set w₂ := tangentSpaceCastModel 𝓘(ℝ, WithLp 2 (E × ℝ)) (UpperHalfSpace.basePoint (E := E)) v₂
  let D (w : WithLp 2 (E × ℝ)) :=
    curvatureCosine (-‖w‖ ^ 2) 1 - w.snd * curvatureSine (-‖w‖ ^ 2) 1
  have hcoe := congrArg UpperHalfSpace.coe hv
  rw [coe_riemannianExp_upperHalfSpace v₁, coe_riemannianExp_upperHalfSpace v₂] at hcoe
  have hfst : (curvatureSine (-‖w₁‖ ^ 2) 1 / D w₁) • w₁.fst =
      (curvatureSine (-‖w₂‖ ^ 2) 1 / D w₂) • w₂.fst := by
    simpa [w₁, w₂, D] using congrArg WithLp.fst hcoe
  have hsnd : 1 / D w₁ = 1 / D w₂ := by simpa [w₁, w₂, D] using congrArg WithLp.snd hcoe
  have hDeq : D w₁ = D w₂ := by simpa [one_div] using congrArg Inv.inv hsnd
  have hf_formula (w : WithLp 2 (E × ℝ)) :
      (‖(curvatureSine (-‖w‖ ^ 2) 1 / D w) • w.fst‖ ^ 2 + (1 / D w) ^ 2 + 1) / (2 * (1 / D w)) =
      curvatureCosine (-‖w‖ ^ 2) 1 := by
    have hDne : D w ≠ 0 := (upperHalfSpaceGeodesic_denom_pos w 1).ne'
    have hfg : curvatureCosine (-‖w‖ ^ 2) 1 ^ 2 - ‖w‖ ^ 2 * curvatureSine (-‖w‖ ^ 2) 1 ^ 2 = 1 := by
      linarith [curvatureCosine_sq_add_mul_curvatureSine_sq (-‖w‖ ^ 2) 1]
    have hnorm : ‖w‖ ^ 2 = ‖w.fst‖ ^ 2 + w.snd ^ 2 := by
      simpa [Real.norm_eq_abs, sq_abs] using WithLp.prod_norm_sq_eq_of_L2 w
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, div_pow]
    have hnum : curvatureSine (-‖w‖ ^ 2) 1 ^ 2 * ‖w.fst‖ ^ 2 + 1 + D w ^ 2 =
        2 * D w * curvatureCosine (-‖w‖ ^ 2) 1 := by simp only [D]; nlinarith [hfg, hnorm]
    field_simp [hDne]; nlinarith [hnum]
  have hfeq : curvatureCosine (-‖w₁‖ ^ 2) 1 = curvatureCosine (-‖w₂‖ ^ 2) 1 := by
    rw [← hf_formula w₁, ← hf_formula w₂, hfst, hsnd]
  have hf_cosh (w : WithLp 2 (E × ℝ)) : curvatureCosine (-‖w‖ ^ 2) 1 = Real.cosh ‖w‖ := by
    rcases eq_or_lt_of_le (norm_nonneg w) with h0 | hpos
    · rw [← h0]; simp
    · rw [curvatureCosine_of_neg (neg_lt_zero.mpr (pow_pos hpos 2)), neg_neg,
        Real.sqrt_sq hpos.le, mul_one]
  have hnorm_eq : ‖w₁‖ = ‖w₂‖ := by
    rw [hf_cosh w₁, hf_cosh w₂] at hfeq
    exact Real.cosh_strictMonoOn.injOn (norm_nonneg w₁) (norm_nonneg w₂) hfeq
  have hgpos : 0 < curvatureSine (-‖w₁‖ ^ 2) 1 :=
    curvatureSine_pos zero_lt_one fun h ↦ absurd h (not_lt.mpr (by linarith [sq_nonneg ‖w₁‖]))
  have hsnd_eq : w₁.snd = w₂.snd := by
    have : w₁.snd * curvatureSine (-‖w₂‖ ^ 2) 1 = w₂.snd * curvatureSine (-‖w₂‖ ^ 2) 1 := by
      simp only [D, hnorm_eq] at hDeq; linarith
    exact mul_right_cancel₀ (hnorm_eq ▸ hgpos).ne' this
  have hfst_eq : w₁.fst = w₂.fst := by
    rw [hnorm_eq, hDeq] at hfst
    exact smul_right_injective E
      (div_pos (hnorm_eq ▸ hgpos) (upperHalfSpaceGeodesic_denom_pos w₂ 1)).ne' hfst
  exact (tangentSpaceCastModel 𝓘(ℝ, WithLp 2 (E × ℝ))
      (UpperHalfSpace.basePoint (E := E))).injective
    ((WithLp.ext_iff 2).2 (Prod.ext hfst_eq hsnd_eq))

/-- Every tangent ball `Metric.ball 0 r` (`r > 0`) at `UpperHalfSpace.basePoint` is a normal
domain of `UpperHalfSpace E`. -/
theorem isNormalDomain_ball_upperHalfSpace {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {r : ℝ} (hr : 0 < r) :
    Manifold.IsNormalDomain 𝓘(ℝ, WithLp 2 (E × ℝ)) (UpperHalfSpace E)
      (UpperHalfSpace.basePoint (E := E)) (Metric.ball 0 r) :=
  isNormalDomain_univ_upperHalfSpace.ball (subset_univ _) hr

/-- The complete hyperbolic metric of constant sectional curvature `b < 0` on
`UpperHalfSpace (EuclideanSpace ℝ (Fin d))`. -/
@[expose] def hyperbolicModelMetric (d : ℕ) {b : ℝ} (hb : b < 0) :
    ContMDiffRiemannianMetric 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)) ∞
      (WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ))
      (fun x : UpperHalfSpace (EuclideanSpace ℝ (Fin d)) ↦
        TangentSpace 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)) x) :=
  ((UpperHalfSpace.riemannianMetric (E := EuclideanSpace ℝ (Fin d))).ofLE (m := ∞) le_top).rescale
    (fun _ ↦ (-b)⁻¹) contMDiff_const fun _ ↦ inv_pos.mpr (neg_pos.mpr hb)

/-- Definitional formula for `hyperbolicModelMetric`. -/
theorem hyperbolicModelMetric_def (d : ℕ) {b : ℝ} (hb : b < 0) :
    hyperbolicModelMetric d hb =
      ((UpperHalfSpace.riemannianMetric
        (E := EuclideanSpace ℝ (Fin d))).ofLE (m := ∞) le_top).rescale
        (fun _ ↦ (-b)⁻¹) contMDiff_const fun _ ↦ inv_pos.mpr (neg_pos.mpr hb) := by
  rfl

/-- The rescaled hyperbolic model `UpperHalfSpace (ℝ^d)` with metric `hyperbolicModelMetric d hb`
has constant sectional curvature `b < 0`. -/
theorem hasConstantSectionalCurvature_hyperbolicModel (d : ℕ) {b : ℝ} (hb : b < 0) :
    let _ : RiemannianBundle (fun x : UpperHalfSpace (EuclideanSpace ℝ (Fin d)) ↦
        TangentSpace 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)) x) :=
      ⟨(hyperbolicModelMetric d hb).toRiemannianMetric⟩
    (leviCivitaConnection 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ))
      (UpperHalfSpace (EuclideanSpace ℝ (Fin d)))).HasConstantSectionalCurvature
      (isMetricCompatible_leviCivitaConnection 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ))) b
    := by
  have hc : 0 < (-b)⁻¹ := inv_pos.mpr (neg_pos.mpr hb)
  have hmul : (-b)⁻¹ * b = -1 := by field_simp [hb.ne]
  let g0 := (UpperHalfSpace.riemannianMetric (E := EuclideanSpace ℝ (Fin d))).ofLE (m := ∞) le_top
  have hcurv0 : g0.IsConstantCurvatureTensor (-1) :=
    (ContMDiffRiemannianMetric.isConstantCurvatureTensor_iff_of_riemannianBundle_eq
      (ContMDiffRiemannianMetric.toRiemannianMetric_ofLE _ _).symm (-1)).2
      UpperHalfSpace.curvatureTensor_eq
  have hcurv : (hyperbolicModelMetric d hb).IsConstantCurvatureTensor b := by
    rw [hyperbolicModelMetric,
      ContMDiffRiemannianMetric.isConstantCurvatureTensor_rescale_const_iff g0 hc, hmul]
    exact hcurv0
  let _ : RiemannianBundle (fun x : UpperHalfSpace (EuclideanSpace ℝ (Fin d)) ↦
      TangentSpace 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)) x) :=
    ⟨(hyperbolicModelMetric d hb).toRiemannianMetric⟩
  exact CovariantDerivative.hasConstantSectionalCurvature_of_curvatureTensor_eq_smul_inner_sub
    _ _ _ fun p w u v ↦
      ContMDiffRiemannianMetric.IsConstantCurvatureTensor.curvatureTensor_eq _ _ hcurv p w u v

/-- The rescaled hyperbolic model `UpperHalfSpace (ℝ^d)` with metric `hyperbolicModelMetric d hb`
is metrically complete for its induced Riemannian distance. -/
theorem completeSpace_hyperbolicModel (d : ℕ) {b : ℝ} (hb : b < 0) :
    let _ : RiemannianBundle (fun x : UpperHalfSpace (EuclideanSpace ℝ (Fin d)) ↦
        TangentSpace 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)) x) :=
      ⟨(hyperbolicModelMetric d hb).toRiemannianMetric⟩
    let _ : IsContinuousRiemannianBundle (WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ))
        (fun x : UpperHalfSpace (EuclideanSpace ℝ (Fin d)) ↦
          TangentSpace 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)) x) :=
      Bundle.instIsContinuousRiemannianBundle
        (hyperbolicModelMetric d hb).toContinuousRiemannianMetric
    @CompleteSpace (UpperHalfSpace (EuclideanSpace ℝ (Fin d)))
      (MetricSpace.ofRiemannianMetric 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ))
        (UpperHalfSpace (EuclideanSpace ℝ (Fin d)))).toPseudoMetricSpace.toUniformSpace := by
  let g := hyperbolicModelMetric d hb
  let C : ℝ≥0 := ⟨Real.sqrt (-b), Real.sqrt_nonneg (-b)⟩
  have hC0 : C ≠ 0 :=
    NNReal.coe_ne_zero.mp (Real.sqrt_pos.mpr (neg_pos.mpr hb)).ne'
  have hW : @CompleteSpace (WithMetric g)
      (PseudoEMetricSpace.ofRiemannianMetric 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ))
        (WithMetric g)).toUniformSpace := by
    let _ : MetricSpace (UpperHalfSpace (EuclideanSpace ℝ (Fin d))) :=
      MetricSpace.ofRiemannianMetric 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ))
        (UpperHalfSpace (EuclideanSpace ℝ (Fin d)))
    have _ : CompleteSpace (UpperHalfSpace (EuclideanSpace ℝ (Fin d))) :=
      UpperHalfSpace.completeSpace_of_riemannianMetric
    refine WithMetric.completeSpace_of_sq_norm_le_mul hC0 fun x v ↦ ?_
    change ‖v‖ ^ 2 ≤ (Real.sqrt (-b)) ^ 2 * g.inner x v v
    have hc : 0 < (-b)⁻¹ := inv_pos.mpr (neg_pos.mpr hb)
    rw [Real.sq_sqrt (neg_nonneg.mpr hb.le)]
    change ‖v‖ ^ 2 ≤ (-b) * (((UpperHalfSpace.riemannianMetric
        (E := EuclideanSpace ℝ (Fin d))).ofLE (m := ∞) le_top).rescale
        (fun _ ↦ (-b)⁻¹) contMDiff_const fun _ ↦ hc).inner x v v
    rw [ContMDiffRiemannianMetric.rescale_inner, ContMDiffRiemannianMetric.ofLE_inner]
    change ‖v‖ ^ 2 ≤ (-b) * ((-b)⁻¹ * ⟪v, v⟫_ℝ)
    rw [real_inner_self_eq_norm_sq, ← mul_assoc, mul_inv_cancel₀ (neg_ne_zero.mpr hb.ne), one_mul]
  let _ : RiemannianBundle (fun x : UpperHalfSpace (EuclideanSpace ℝ (Fin d)) ↦
      TangentSpace 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)) x) := ⟨g.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle (WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ))
      (fun x : UpperHalfSpace (EuclideanSpace ℝ (Fin d)) ↦
        TangentSpace 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)) x) :=
    Bundle.instIsContinuousRiemannianBundle g.toContinuousRiemannianMetric
  have hPre : PreconnectedSpace (UpperHalfSpace (EuclideanSpace ℝ (Fin d))) := inferInstance
  have hPreW : PreconnectedSpace (WithMetric g) :=
    DenseRange.preconnectedSpace (WithMetric.homeomorph g).symm.surjective.denseRange
      (WithMetric.homeomorph g).symm.continuous
  let _ : MetricSpace (UpperHalfSpace (EuclideanSpace ℝ (Fin d))) :=
    MetricSpace.ofRiemannianMetric 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ))
      (UpperHalfSpace (EuclideanSpace ℝ (Fin d)))
  let _ : PseudoEMetricSpace (WithMetric g) :=
    .ofRiemannianMetric 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)) (WithMetric g)
  let Φ : RiemannianIsometry 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ))
      𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ))
      (WithMetric g) (UpperHalfSpace (EuclideanSpace ℝ (Fin d))) :=
    WithMetric.riemannianIsometryOfInner g fun _ _ _ ↦ rfl
  exact @IsometryEquiv.completeSpace _ _ _ _ hW (IsometryClass.toIsometryEquiv Φ.symm)

/-- On the rescaled hyperbolic model `UpperHalfSpace (ℝ^d)` with metric
`hyperbolicModelMetric d hb`, every tangent ball `Metric.ball 0 r` (`r > 0`) at
`UpperHalfSpace.basePoint` is a normal domain. -/
theorem isNormalDomain_ball_hyperbolicModel (d : ℕ) {b r : ℝ} (hb : b < 0) (hr : 0 < r) :
    let _ : RiemannianBundle (fun x : UpperHalfSpace (EuclideanSpace ℝ (Fin d)) ↦
        TangentSpace 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)) x) :=
      ⟨(hyperbolicModelMetric d hb).toRiemannianMetric⟩
    Manifold.IsNormalDomain 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ))
      (UpperHalfSpace (EuclideanSpace ℝ (Fin d)))
      (UpperHalfSpace.basePoint (E := EuclideanSpace ℝ (Fin d))) (Metric.ball 0 r) := by
  have hc : 0 < (-b)⁻¹ := inv_pos.mpr (neg_pos.mpr hb)
  let g0 := (UpperHalfSpace.riemannianMetric (E := EuclideanSpace ℝ (Fin d))).ofLE (m := ∞) le_top
  exact isNormalDomain_ball_rescale_const g0 hc _
    (isNormalDomain_ball_of_riemannianBundle_eq inferInstance inferInstance g0
      (ContMDiffRiemannianMetric.toRiemannianMetric_ofLE _ _).symm
      (isNormalDomain_ball_upperHalfSpace (E := EuclideanSpace ℝ (Fin d))
        (div_pos hr (Real.sqrt_pos.mpr hc))))

end HyperbolicModel

section UnifiedSpaceForm

/-- **Existence of a complete constant-curvature space form with a normal ball of radius `r`.**
For every curvature `b : ℝ`, every `d : ℕ`, and every radius `r` in the radial comparison domain
`InRadialComparisonDomain b r`, there exists a complete `(d + 1)`-dimensional `C^∞` boundaryless
Riemannian manifold `(N, p)` of constant sectional curvature `b` whose tangent ball
`Metric.ball 0 r` at `p` is a normal domain. -/
theorem exists_spaceForm_normalBall (b : ℝ) (d : ℕ) {r : ℝ}
    (hr : InRadialComparisonDomain b r) :
    ∃ (F : Type) (_ : NormedAddCommGroup F) (_ : NormedSpace ℝ F) (_ : FiniteDimensional ℝ F)
      (_ : Fact (Module.finrank ℝ F = d + 1))
      (N : Type) (_ : MetricSpace N) (_ : CompleteSpace N) (_ : ChartedSpace F N)
      (_ : IsManifold 𝓘(ℝ, F) ∞ N)
      (_ : RiemannianBundle (fun y : N ↦ TangentSpace 𝓘(ℝ, F) y))
      (_ : IsContMDiffRiemannianBundle 𝓘(ℝ, F) ∞ F (fun y : N ↦ TangentSpace 𝓘(ℝ, F) y))
      (_ : IsRiemannianManifold 𝓘(ℝ, F) N)
      (p : N),
      (leviCivitaConnection 𝓘(ℝ, F) N).HasConstantSectionalCurvature
        (isMetricCompatible_leviCivitaConnection 𝓘(ℝ, F)) b ∧
      Manifold.IsNormalDomain 𝓘(ℝ, F) N p (Metric.ball 0 r) := by
  rcases lt_trichotomy 0 b with hb | rfl | hb
  · let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (d + 2))) = d + 1 + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    let gS := sphereModelMetric d hb
    let N := WithMetric gS
    have hT3 : T3Space N := (WithMetric.homeomorph gS).isEmbedding.t3Space
    have hPre : PreconnectedSpace N := by
      have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin (d + 2))) := by
        rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_cast; omega
      have _ : PreconnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1) :=
        Subtype.preconnectedSpace (isPathConnected_sphere
          (E := EuclideanSpace ℝ (Fin (d + 2))) hrank 0 zero_le_one).isConnected.isPreconnected
      exact DenseRange.preconnectedSpace (WithMetric.homeomorph gS).symm.surjective.denseRange
        (WithMetric.homeomorph gS).symm.continuous
    let _ : MetricSpace N := MetricSpace.ofRiemannianMetric (𝓡 (d + 1)) N
    have hcomp : CompleteSpace N := complete_of_compact
    let p₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1 :=
      ⟨EuclideanSpace.single 0 1, by simp⟩
    let p : N := WithMetric.toWithMetric gS p₀
    let _ : RiemannianBundle (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1 ↦
        TangentSpace (𝓡 (d + 1)) x) := ⟨gS.toRiemannianMetric⟩
    let _ : IsContMDiffRiemannianBundle (𝓡 (d + 1)) ∞ (EuclideanSpace ℝ (Fin (d + 1)))
        (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1 ↦
          TangentSpace (𝓡 (d + 1)) x) := Bundle.instIsContMDiffRiemannianBundle gS
    let Φ : RiemannianIsometry (𝓡 (d + 1)) (𝓡 (d + 1)) N
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1) :=
      WithMetric.riemannianIsometryOfInner gS fun _ _ _ ↦ rfl
    refine ⟨EuclideanSpace ℝ (Fin (d + 1)), inferInstance, inferInstance, inferInstance,
      ⟨finrank_euclideanSpace_fin⟩, N, inferInstance, hcomp, inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance, p,
      (Φ.hasConstantSectionalCurvature_iff b).1
        (hasConstantSectionalCurvature_sphereModel d hb), ?_⟩
    have hΦp : Φ p = p₀ := WithMetric.riemannianIsometryOfInner_apply gS _ p
    exact (Φ.isNormalDomain_ball_iff p r).1
      (hΦp.symm ▸ isNormalDomain_ball_sphereModel d hb hr.pos (hr.lt_pi_div_sqrt_of_pos hb).le p₀)
  · refine ⟨EuclideanSpace ℝ (Fin (d + 1)), inferInstance, inferInstance, inferInstance,
      ⟨finrank_euclideanSpace_fin⟩, EuclideanSpace ℝ (Fin (d + 1)), inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, 0,
      hasConstantSectionalCurvature_euclideanSpace d,
      Manifold.isNormalDomain_ball_model_space 0 hr.pos⟩
  · let gH := hyperbolicModelMetric d hb
    let F := WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)
    let N := WithMetric gH
    have hdim : Module.finrank ℝ F = d + 1 := by
      rw [(WithLp.linearEquiv 2 ℝ (EuclideanSpace ℝ (Fin d) × ℝ)).finrank_eq,
        Module.finrank_prod, finrank_euclideanSpace_fin, Module.finrank_self]
    have hT3 : T3Space N := (WithMetric.homeomorph gH).isEmbedding.t3Space
    have hPre : PreconnectedSpace N :=
      DenseRange.preconnectedSpace (WithMetric.homeomorph gH).symm.surjective.denseRange
        (WithMetric.homeomorph gH).symm.continuous
    let _ : MetricSpace N := MetricSpace.ofRiemannianMetric 𝓘(ℝ, F) N
    let _ : RiemannianBundle (fun x : UpperHalfSpace (EuclideanSpace ℝ (Fin d)) ↦
        TangentSpace 𝓘(ℝ, F) x) := ⟨gH.toRiemannianMetric⟩
    let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, F) ∞ F
        (fun x : UpperHalfSpace (EuclideanSpace ℝ (Fin d)) ↦
          TangentSpace 𝓘(ℝ, F) x) := Bundle.instIsContMDiffRiemannianBundle gH
    let _ : IsContinuousRiemannianBundle F
        (fun x : UpperHalfSpace (EuclideanSpace ℝ (Fin d)) ↦
          TangentSpace 𝓘(ℝ, F) x) :=
      Bundle.instIsContinuousRiemannianBundle gH.toContinuousRiemannianMetric
    let Φ : RiemannianIsometry 𝓘(ℝ, F) 𝓘(ℝ, F) N
        (UpperHalfSpace (EuclideanSpace ℝ (Fin d))) :=
      WithMetric.riemannianIsometryOfInner gH fun _ _ _ ↦ rfl
    have hcomp : CompleteSpace N := by
      let _ : MetricSpace (UpperHalfSpace (EuclideanSpace ℝ (Fin d))) :=
        MetricSpace.ofRiemannianMetric 𝓘(ℝ, F) (UpperHalfSpace (EuclideanSpace ℝ (Fin d)))
      exact (IsometryClass.toIsometryEquiv Φ).completeSpace_iff.2
        (completeSpace_hyperbolicModel d hb)
    let p₀ := UpperHalfSpace.basePoint (E := EuclideanSpace ℝ (Fin d))
    let p : N := WithMetric.toWithMetric gH p₀
    refine ⟨F, inferInstance, inferInstance, inferInstance, ⟨hdim⟩, N, inferInstance, hcomp,
      inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, p,
      (Φ.hasConstantSectionalCurvature_iff b).1
        (hasConstantSectionalCurvature_hyperbolicModel d hb), ?_⟩
    have hΦp : Φ p = p₀ := WithMetric.riemannianIsometryOfInner_apply gH _ p
    exact (Φ.isNormalDomain_ball_iff p r).1
      (hΦp.symm ▸ isNormalDomain_ball_hyperbolicModel d hb hr.pos)

end UnifiedSpaceForm

/-! ### 3. Concrete nontrivial witnesses -/

section Witnesses

/-- **Concrete flat sphere-cylinder witness.**
For `0 < r' < r` and any `ℓ : ℕ`, the geodesic sphere-cylinder `S^2(r') × ℝ^ℓ` embeds
isometrically into `B_{ℝ^3}(r) × ℝ^ℓ` with sphere-factor sectional curvature
`1 / r'^2 = geodesicSphereSectionalCurvature 0 r'` and all sectional curvatures `≤ 1 / r'^2`. -/
theorem flatSphereCylinder_witness (ℓ : ℕ) {r r' : ℝ} (hr' : 0 < r') (hrr' : r' < r) :
    let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    let hdom : InRadialComparisonDomain 0 r' := InRadialComparisonDomain.of_nonpos le_rfl hr'
    let gS := sphereRoundMetricOfRadius
      (E := EuclideanSpace ℝ (Fin 3)) (n := 2) (curvatureSine 0 r') hdom.curvatureSine_pos
    let _ : RiemannianBundle (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
        TangentSpace (𝓡 2) x) := ⟨gS.toRiemannianMetric⟩
    let _ : IsContMDiffRiemannianBundle (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2))
        (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
          TangentSpace (𝓡 2) x) := Bundle.instIsContMDiffRiemannianBundle gS
    ∃ (f : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin ℓ) →
        EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin ℓ)),
      IsIsometricEmbedding ((𝓡 2).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin ℓ)))
        (𝓘(ℝ, EuclideanSpace ℝ (Fin 3)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin ℓ))) ∞ f ∧
      (∀ q, f q ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) r ×ˢ
        (Set.univ : Set (EuclideanSpace ℝ (Fin ℓ)))) ∧
      geodesicSphereSectionalCurvature 0 r' = 1 / r' ^ 2 ∧
      (∀ (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin ℓ))
        (u v : TangentSpace ((𝓡 2).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin ℓ))) p),
        LinearIndependent ℝ ![u, v] →
        (leviCivitaConnection ((𝓡 2).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin ℓ)))
          (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
            EuclideanSpace ℝ (Fin ℓ))).sectionalCurvature
          (isMetricCompatible_leviCivitaConnection ((𝓡 2).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin ℓ))))
          p u v ≤ 1 / r' ^ 2) := by
  intro hF hdom gS hRB hCB
  let e : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ]
      TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (0 : EuclideanSpace ℝ (Fin 3)) :=
    { toLinearEquiv :=
        (NormedSpace.fromTangentSpace (0 : EuclideanSpace ℝ (Fin 3))).symm.toLinearEquiv
      norm_map' := fun v ↦ by
        simpa using (norm_tangentSpace_vectorSpace (x := (0 : EuclideanSpace ℝ (Fin 3)))
          (v := (NormedSpace.fromTangentSpace (0 : EuclideanSpace ℝ (Fin 3))).symm v)) }
  have hU : Manifold.IsNormalDomain 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (EuclideanSpace ℝ (Fin 3)) 0 (Metric.ball 0 r) :=
    Manifold.isNormalDomain_ball_model_space 0 (hr'.trans hrr')
  refine ⟨Prod.map (geodesicSphereMap 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (EuclideanSpace ℝ (Fin 3)) (0 : EuclideanSpace ℝ (Fin 3)) e r') id,
    isIsometricEmbedding_geodesicSphereMap_prod_euclideanSpace
      𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) e
      (hasConstantSectionalCurvature_euclideanSpace 2) hU hrr' hdom,
    geodesicSphereMap_prod_mem_ball_prod_univ 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) e hU hr' hrr',
    geodesicSphereSectionalCurvature_zero_left r', fun p u v huv ↦ ?_⟩
  rw [← geodesicSphereSectionalCurvature_zero_left r']
  exact sectionalCurvature_geodesicSphere_prod_euclideanSpace_le 2 ℓ hdom p u v huv

/-- **Concrete spherical geodesic sphere witness.**
For `0 < r' < r < π / 2`, the geodesic sphere `S^2(sin r')` embeds isometrically into the normal
ball of radius `r` in the unit 3-sphere `S^3` with constant sectional curvature
`1 / Real.sin r' ^ 2 = geodesicSphereSectionalCurvature 1 r'`. -/
theorem sphericalGeodesicSphere_witness {r r' : ℝ} (hr' : 0 < r') (hrr' : r' < r)
    (hr : r < Real.pi / 2) :
    let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    let hdom : InRadialComparisonDomain 1 r' :=
      (inRadialComparisonDomain_iff 1 r').2 ⟨hr', fun _ ↦ by
        rw [Real.sqrt_one, mul_one]; exact hrr'.trans hr⟩
    let gS := sphereRoundMetricOfRadius
      (E := EuclideanSpace ℝ (Fin 3)) (n := 2) (curvatureSine 1 r') hdom.curvatureSine_pos
    let _ : RiemannianBundle (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
        TangentSpace (𝓡 2) x) := ⟨gS.toRiemannianMetric⟩
    let _ : PreconnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
      Subtype.preconnectedSpace (isPathConnected_sphere
        (E := EuclideanSpace ℝ (Fin 4))
        (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num)
        0 zero_le_one).isConnected.isPreconnected
    ∃ (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (f : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 →
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      IsIsometricEmbedding (𝓡 2) (𝓡 3) ∞ f ∧
      (∀ q, (riemannianEDist (𝓡 3) p (f q)).toReal < r) ∧
      geodesicSphereSectionalCurvature 1 r' = 1 / Real.sin r' ^ 2 ∧
      (leviCivitaConnection (𝓡 2)
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)).HasConstantSectionalCurvature
        (isMetricCompatible_leviCivitaConnection (𝓡 2)) (1 / Real.sin r' ^ 2) := by
  intro hF3 hF4 hdom gS hRB hPre
  let p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    ⟨EuclideanSpace.single 0 1, by simp⟩
  have hU : Manifold.IsNormalDomain (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      p (Metric.ball 0 r) :=
    isNormalDomain_ball_unitSphere p (hr'.trans hrr') (by linarith [Real.pi_pos])
  have hfin : Module.finrank ℝ (TangentSpace (𝓡 3) p) = 3 := by
    rw [TauCeti.finrank_tangentSpace, finrank_euclideanSpace_fin]
  let e : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] TangentSpace (𝓡 3) p :=
    ((stdOrthonormalBasis ℝ (TangentSpace (𝓡 3) p)).reindex (finCongr hfin)).repr.symm
  have hcurv : geodesicSphereSectionalCurvature 1 r' = 1 / Real.sin r' ^ 2 := by
    have hsin : Real.sin (Real.sqrt 1 * r') ≠ 0 := by
      rw [Real.sqrt_one, one_mul]
      exact (Real.sin_pos_of_pos_of_lt_pi hr' (by linarith [Real.pi_pos])).ne'
    simpa [Real.sqrt_one] using geodesicSphereSectionalCurvature_of_pos one_pos hsin
  refine ⟨p, geodesicSphereMap (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) p e r',
    isIsometricEmbedding_geodesicSphereMap (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      e hasConstantSectionalCurvature_sphere hU hrr' hdom,
    fun q ↦ ?_, hcurv, ?_⟩
  · set v : TangentSpace (𝓡 3) p := r' • e (q : EuclideanSpace ℝ (Fin 3))
    have hvnorm : ‖v‖ = r' := by
      rw [norm_smul, Real.norm_of_nonneg hr'.le, e.norm_map,
        mem_sphere_zero_iff_norm.mp q.property, mul_one]
    have hdom' : (1 : ℝ) ∈ Manifold.geodesicInterval (𝓡 3)
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) p v :=
      Manifold.mem_expDomain_iff.1
        (hU.subset_expDomain (by rw [mem_ball_zero_iff, hvnorm]; exact hrr'))
    have hgeo := Manifold.isGeodesicCurveOnFrom_maximalGeodesic (I := 𝓡 3)
      (M := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) p v
    have hed : riemannianEDist (𝓡 3) p
        (geodesicSphereMap (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) p e r' q) ≤
        ‖v‖ₑ := by
      rw [geodesicSphereMap_apply, Manifold.riemannianExp_def]
      refine (Manifold.riemannianEDist_le_pathELength
        ((hgeo.isGeodesicCurveOn.contMDiffOn.mono (Manifold.ordConnected_geodesicInterval.out
          Manifold.zero_mem_geodesicInterval hdom')).of_le (by simp))
        hgeo.base_eq rfl zero_le_one).trans_eq ?_
      simpa [sub_zero, ENNReal.ofReal_one, mul_one] using
        Manifold.pathELength_maximalGeodesic (I := 𝓡 3)
          (M := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (p := p) (v := v)
          Manifold.zero_mem_geodesicInterval hdom'
    exact (by simpa [toReal_eNorm, hvnorm] using ENNReal.toReal_mono eNorm_ne_top hed :
      (riemannianEDist (𝓡 3) p _).toReal ≤ r').trans_lt hrr'
  · rw [← hcurv]
    exact hasConstantSectionalCurvature_geodesicSphere 2 hdom

end Witnesses

end TauCeti
