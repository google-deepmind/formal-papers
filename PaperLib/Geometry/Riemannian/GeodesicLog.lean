module

public import PaperLib.Geometry.Riemannian.ParallelTransport
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Gauss.Distance

import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Euclidean

/-!
# Unique Minimizing Geodesic Logarithm and Parallel Transport

This module develops the Riemannian logarithm, minimizing geodesic curve, and pairwise Levi-Civita
parallel transport between points joined by a unique length-minimizing geodesic on a smooth,
finite-dimensional, boundaryless Riemannian manifold, together with reversal symmetry, antisymmetry
of the logarithm under parallel transport, normal-ball compatibility, and the flat Euclidean
specialization.

## Main definitions

* `PaperLib.Manifold.HasUniqueMinGeodesic`: existence and uniqueness of a tangent vector
  `v : TangentSpace I x` with `riemannianExp I M x v = y` and `‖v‖ = dist x y`.
* `PaperLib.Manifold.minGeodesicLog`: totalized Riemannian logarithm returning the unique minimizing
  initial velocity when `HasUniqueMinGeodesic I x y` holds, and `0` otherwise.
* `PaperLib.Manifold.minGeodesic`: the all-time geodesic
  `maximalGeodesic I M x (minGeodesicLog I x y)`.
* `PaperLib.Manifold.minGeodesicPTEquiv`, `PaperLib.Manifold.minGeodesicPT`: isometric and
  totalized linear parallel transport along `minGeodesic I x y` on `[0, 1]`.

## Main results

* `PaperLib.Manifold.hasUniqueMinGeodesic_of_isNormalDomain_ball`,
  `PaperLib.Manifold.minGeodesicLog_eq_riemannianLog_of_isNormalDomain_ball`: normal-ball
  compatibility via Gauss's lemma.
* `PaperLib.Manifold.HasUniqueMinGeodesic.symm`, `PaperLib.Manifold.minGeodesic_symm`: reversal
  symmetry of unique minimizing geodesics.
* `PaperLib.Manifold.minGeodesicPTEquiv_symm`, `PaperLib.Manifold.minGeodesicPT_minGeodesicLog`,
  `PaperLib.Manifold.minGeodesicPT_minGeodesicLog_symm`: inverse symmetry of parallel transport and
  antisymmetry of the logarithm under parallel transport.
* `PaperLib.Manifold.hasUniqueMinGeodesic_model_space`,
  `PaperLib.Manifold.minGeodesicLog_model_space`, `PaperLib.Manifold.minGeodesic_model_space`,
  `PaperLib.Manifold.minGeodesicPT_model_space`: specialization to finite-dimensional real inner
  product spaces.

## References

* M. P. do Carmo, *Riemannian Geometry*, Birkhäuser, 1992, DOI:10.1007/978-1-4757-2201-7.
* J. Jost, *Riemannian Geometry and Geometric Analysis*, Springer, 2017,
  DOI:10.1007/978-3-319-61860-9.
* H. Karcher, *Riemannian center of mass and mollifier smoothing*, Comm. Pure Appl. Math. 30
  (1977), 509–541, DOI:10.1002/cpa.3160300502.
* X. Pennec, *Intrinsic Statistics on Riemannian Manifolds: Basic Tools for Geometric
  Measurements*, J. Math. Imaging Vision 25 (2006), 127–154, DOI:10.1007/s10851-006-6228-4.
* Jo Andersson Stokke, Ronny Bergmann, Martin Hanik, Christoph von Tycowicz, *p-Laplacians for
  Manifold-valued Hypergraphs*, arXiv:2507.10335 (2025) (source licensed under CC BY 4.0).
-/

public noncomputable section

open Bundle CovariantDerivative Function Manifold Metric Set
open TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace Topology

namespace PaperLib.Manifold

/-! ### 1. Unique minimizing geodesic and Riemannian logarithm -/

section MinGeodesicLog

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

variable (I) in
/-- Points `x, y : M` are joined by a **unique minimizing geodesic** if there exists a unique
tangent vector `v : TangentSpace I x` with `riemannianExp I M x v = y` and `‖v‖ = dist x y`. -/
def HasUniqueMinGeodesic (x y : M) : Prop :=
  ∃! v : TangentSpace I x, riemannianExp I M x v = y ∧ ‖v‖ = dist x y

/-- Unfolding equivalence for `HasUniqueMinGeodesic`. -/
theorem hasUniqueMinGeodesic_def (x y : M) :
    HasUniqueMinGeodesic I x y ↔
      ∃! v : TangentSpace I x, riemannianExp I M x v = y ∧ ‖v‖ = dist x y := by
  rfl

variable (I) in
/-- The **minimizing geodesic logarithm** `minGeodesicLog I x y : TangentSpace I x`, returning the
unique minimizing initial velocity when `HasUniqueMinGeodesic I x y` holds and `0` otherwise. -/
def minGeodesicLog (x y : M) : TangentSpace I x := by
  classical
  exact if h : HasUniqueMinGeodesic I x y then ((hasUniqueMinGeodesic_def x y).mp h).choose else 0

/-- Unfolding identity for `minGeodesicLog`. -/
theorem minGeodesicLog_def (x y : M) :
    minGeodesicLog I x y =
      @dite (TangentSpace I x) (HasUniqueMinGeodesic I x y) (Classical.propDecidable _)
        (fun h ↦ ((hasUniqueMinGeodesic_def x y).mp h).choose) (fun _ ↦ 0) := by
  rfl

/-- The exponential map sends `minGeodesicLog I x y` to `y` when `HasUniqueMinGeodesic I x y`. -/
theorem riemannianExp_minGeodesicLog {x y : M} (h : HasUniqueMinGeodesic I x y) :
    riemannianExp I M x (minGeodesicLog I x y) = y := by
  rw [minGeodesicLog_def, dite_eq_left h]
  exact ((hasUniqueMinGeodesic_def x y).mp h).choose_spec.1.1

/-- The norm of `minGeodesicLog I x y` equals `dist x y` when `HasUniqueMinGeodesic I x y`. -/
theorem norm_minGeodesicLog {x y : M} (h : HasUniqueMinGeodesic I x y) :
    ‖minGeodesicLog I x y‖ = dist x y := by
  rw [minGeodesicLog_def, dite_eq_left h]
  exact ((hasUniqueMinGeodesic_def x y).mp h).choose_spec.1.2

/-- Uniqueness characterization of `minGeodesicLog I x y` from exponential image and norm. -/
theorem minGeodesicLog_eq_of_exp_and_norm {x y : M} (h : HasUniqueMinGeodesic I x y)
    {v : TangentSpace I x} (he : riemannianExp I M x v = y) (hn : ‖v‖ = dist x y) :
    minGeodesicLog I x y = v :=
  h.unique ⟨riemannianExp_minGeodesicLog h, norm_minGeodesicLog h⟩ ⟨he, hn⟩

/-- When `HasUniqueMinGeodesic I x y` holds, `minGeodesicLog I x y = 0` iff `x = y`. -/
theorem minGeodesicLog_eq_zero_iff {x y : M} (h : HasUniqueMinGeodesic I x y) :
    minGeodesicLog I x y = 0 ↔ x = y := by
  rw [← norm_eq_zero, norm_minGeodesicLog h, dist_eq_zero]

section Boundaryless

variable [I.Boundaryless]

/-- Every point `x : M` is joined to itself by a unique minimizing geodesic with velocity `0`. -/
theorem hasUniqueMinGeodesic_self (x : M) : HasUniqueMinGeodesic I x x :=
  ⟨0, ⟨riemannianExp_zero x, by simp⟩, fun v ⟨_, hn⟩ ↦ norm_eq_zero.mp (hn.trans (dist_self x))⟩

/-- The minimizing geodesic logarithm at identical endpoints vanishes. -/
@[simp]
theorem minGeodesicLog_self (x : M) : minGeodesicLog I x x = 0 :=
  minGeodesicLog_eq_of_exp_and_norm (hasUniqueMinGeodesic_self x) (riemannianExp_zero x) (by simp)

section NormalBall

variable [IsRiemannianManifold I M]

/-- On the image of a normal tangent ball `Metric.ball 0 r`, `HasUniqueMinGeodesic I x y` holds. -/
theorem hasUniqueMinGeodesic_of_isNormalDomain_ball {x y : M} {r : ℝ}
    (hU : IsNormalDomain I M x (Metric.ball 0 r))
    (hy : y ∈ riemannianExp I M x '' Metric.ball 0 r) :
    HasUniqueMinGeodesic I x y := by
  obtain ⟨v, hv, rfl⟩ := hy
  have hdist : dist x (riemannianExp I M x v) = ‖v‖ :=
    hU.dist_riemannianExp_eq_of_mem_ball Subset.rfl hv
  refine ⟨v, ⟨rfl, hdist.symm⟩, fun w ⟨hw_exp, hw_norm⟩ ↦ ?_⟩
  have hw_ball : w ∈ Metric.ball (0 : TangentSpace I x) r := by
    rw [mem_ball_zero_iff, hw_norm, hdist]
    exact mem_ball_zero_iff.mp hv
  exact hU.injOn hw_ball hv hw_exp

/-- On the image of a normal tangent ball, `minGeodesicLog` agrees with `riemannianLog`. -/
theorem minGeodesicLog_eq_riemannianLog_of_isNormalDomain_ball {x y : M} {r : ℝ}
    (hU : IsNormalDomain I M x (Metric.ball 0 r))
    (hy : y ∈ riemannianExp I M x '' Metric.ball 0 r) :
    minGeodesicLog I x y = riemannianLog I M x (Metric.ball 0 r) y := by
  have h := hasUniqueMinGeodesic_of_isNormalDomain_ball hU hy
  obtain ⟨v, hv, rfl⟩ := hy
  rw [hU.riemannianLog_riemannianExp hv]
  exact minGeodesicLog_eq_of_exp_and_norm h rfl
    (hU.dist_riemannianExp_eq_of_mem_ball Subset.rfl hv).symm

end NormalBall

end Boundaryless

end MinGeodesicLog

/-! ### 2. Unique minimizing geodesic curve and reversal symmetry -/

section MinGeodesicCurve

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

variable (I) in
/-- The **unique minimizing geodesic** curve `minGeodesic I x y : ℝ → M`, defined as the maximal
geodesic from `x` with initial velocity `minGeodesicLog I x y`. -/
def minGeodesic (x y : M) : ℝ → M :=
  maximalGeodesic I M x (minGeodesicLog I x y)

/-- Unfolding identity for `minGeodesic`. -/
theorem minGeodesic_def (x y : M) :
    minGeodesic I x y = maximalGeodesic I M x (minGeodesicLog I x y) := by
  rfl

/-- At time `0`, `minGeodesic I x y` starts at `x`. -/
@[simp]
theorem minGeodesic_zero (x y : M) : minGeodesic I x y 0 = x :=
  maximalGeodesic_zero x (minGeodesicLog I x y)

/-- At time `1`, `minGeodesic I x y` reaches `y` when `HasUniqueMinGeodesic I x y` holds. -/
theorem minGeodesic_one {x y : M} (h : HasUniqueMinGeodesic I x y) :
    minGeodesic I x y 1 = y := by
  rw [minGeodesic_def, ← riemannianExp_def, riemannianExp_minGeodesicLog h]

/-- Linear isometric identification between tangent spaces at equal base points `p = q`. -/
private def tangentSpaceLinearIsometryEquiv {p q : M} (hpq : p = q) :
    TangentSpace I p ≃ₗᵢ[ℝ] TangentSpace I q :=
  (tangentSpaceCast I p q).toLinearEquiv.isometryOfInner fun v w ↦ by
    cases hpq
    have hv : tangentSpaceCast I p p v = v := eq_of_heq (TauCeti.heq_tangentSpaceCast rfl v)
    have hw : tangentSpaceCast I p p w = w := eq_of_heq (TauCeti.heq_tangentSpaceCast rfl w)
    change ⟪tangentSpaceCast I p p v, tangentSpaceCast I p p w⟫_ℝ = ⟪v, w⟫_ℝ
    rw [hv, hw]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private theorem tangentSpaceLinearIsometryEquiv_coe {p q : M} (hpq : p = q)
    (v : TangentSpace I p) :
    tangentSpaceLinearIsometryEquiv (I := I) hpq v = tangentSpaceCast I p q v :=
  rfl

private theorem alongCurveWithin_tangentSpaceCast_eq_zero'
    {γ₁ γ₂ : ℝ → M} {V₁ : ∀ t, TangentSpace I (γ₁ t)} {s : Set ℝ} {t : ℝ}
    (heq : EqOn γ₁ γ₂ s) (ht : t ∈ s)
    (hzero : alongCurveWithin (leviCivitaConnection I M) γ₁ V₁ s t = 0) :
    alongCurveWithin (leviCivitaConnection I M) γ₂
      (fun u ↦ tangentSpaceCast I (γ₁ u) (γ₂ u) (V₁ u)) s t = 0 := by
  have hpt : γ₁ t = γ₂ t := heq ht
  have hev_sec : EqOn (sectionCoord ℝ (F := E) γ₁ V₁ (γ₂ t))
      (sectionCoord ℝ (F := E) γ₂ (fun u ↦ tangentSpaceCast I (γ₁ u) (γ₂ u) (V₁ u)) (γ₂ t)) s :=
    fun u hu ↦ by
      have htot : TotalSpace.mk' E (γ₁ u) (V₁ u) =
          TotalSpace.mk' E (γ₂ u) (tangentSpaceCast I (γ₁ u) (γ₂ u) (V₁ u)) :=
        TotalSpace.ext (heq hu) (TauCeti.heq_tangentSpaceCast (heq hu) (V₁ u)).symm
      rw [sectionCoord_apply, sectionCoord_apply]
      exact congrArg (fun z : TangentBundle I M ↦
        (trivializationAt E (TangentSpace I) (γ₂ t)).continuousLinearMapAt ℝ z.proj z.snd) htot
  have hinchart : alongCurveInChartWithin (leviCivitaConnection I M) γ₁ V₁ s (γ₂ t) t =
      alongCurveInChartWithin (leviCivitaConnection I M) γ₂
        (fun u ↦ tangentSpaceCast I (γ₁ u) (γ₂ u) (V₁ u)) s (γ₂ t) t := by
    have hchart : EqOn (extChartAt I (γ₂ t) ∘ γ₁) (extChartAt I (γ₂ t) ∘ γ₂) s :=
      fun u hu ↦ congrArg (extChartAt I (γ₂ t)) (heq hu)
    rw [alongCurveInChartWithin_apply, alongCurveInChartWithin_apply,
      derivWithin_congr hev_sec (hev_sec ht), hev_sec ht,
      derivWithin_congr hchart (hchart ht), hpt]
  rw [alongCurveWithin_apply, ← hinchart]
  rw [alongCurveWithin_apply] at hzero
  have h1 : alongCurveInChartWithin (leviCivitaConnection I M) γ₁ V₁ s (γ₁ t) t =
      alongCurveInChartWithin (leviCivitaConnection I M) γ₁ V₁ s (γ₂ t) t := by rw [hpt]
  rw [h1] at hzero
  have hsymm : ∀ (q : M), q = γ₂ t → ∀ z : E,
      HEq ((trivializationAt E (TangentSpace I) q).symmL ℝ q z)
        ((trivializationAt E (TangentSpace I) (γ₂ t)).symmL ℝ (γ₂ t) z) := by
    intro q hq z; subst hq; rfl
  exact eq_of_heq ((hsymm (γ₁ t) hpt _).symm.trans (heq_of_eq hzero))

section Complete

variable [I.Boundaryless] [IsRiemannianManifold I M] [CompleteSpace M]

/-- On a complete Riemannian manifold, `minGeodesic I x y` is an all-time geodesic curve. -/
theorem isGeodesicCurve_minGeodesic (x y : M) :
    IsGeodesicCurve I (minGeodesic I x y) := by
  rw [minGeodesic_def]
  exact isGeodesicCurveOn_univ.mp
    (isGeodesicCurveOnFrom_maximalGeodesic_univ x (minGeodesicLog I x y)).isGeodesicCurveOn

/-- On a complete Riemannian manifold, `minGeodesic I x y` is a geodesic segment on `[0, 1]`. -/
theorem isGeodesicCurveOn_minGeodesic_Icc (x y : M) :
    IsGeodesicCurveOn I (minGeodesic I x y) (Icc 0 1) :=
  (isGeodesicCurveOn_univ.mpr (isGeodesicCurve_minGeodesic x y)).mono
    (uniqueDiffOn_Icc zero_lt_one) (subset_univ _)

private theorem reversed_maximalGeodesic_spec {p q : M} {v : TangentSpace I p}
    (he : riemannianExp I M p v = q) (hn : ‖v‖ = dist p q) :
    ∃ w : TangentSpace I q,
      w = -tangentSpaceCast I (maximalGeodesic I M p v 1) q
        (curveVelocity I (maximalGeodesic I M p v) 1) ∧
      (∀ t : ℝ, maximalGeodesic I M q w t = maximalGeodesic I M p v (1 - t)) ∧
      riemannianExp I M q w = p ∧ ‖w‖ = dist q p := by
  set γ := maximalGeodesic I M p v
  have hγ_univ : IsGeodesicCurveOnFrom I γ univ p v :=
    isGeodesicCurveOnFrom_maximalGeodesic_univ p v
  have hγ_geo : IsGeodesicCurve I γ := isGeodesicCurveOn_univ.mp hγ_univ.isGeodesicCurveOn
  have hγ1 : γ 1 = q := (riemannianExp_def p v).symm.trans he
  let w : TangentSpace I q := -tangentSpaceCast I (γ 1) q (curveVelocity I γ 1)
  let φ : ℝ → ℝ := fun t ↦ (-1 : ℝ) * t + 1
  let δ : ℝ → M := γ ∘ φ
  have hδ_geo : IsGeodesicCurve I δ := hγ_geo.comp_affine (-1) 1
  have hφ : HasDerivAt φ (-1) 0 := by
    simpa only [φ, add_zero] using (hasDerivAt_const_mul (-1 : ℝ) (x := (0 : ℝ))).add_const (1 : ℝ)
  have hγ_diff1 : MDifferentiableAt 𝓘(ℝ, ℝ) I γ (φ 0) :=
    hγ_geo.contMDiff_infty.contMDiffAt.mdifferentiableAt (by simp)
  have hδ_vel0 : curveVelocity I δ 0 = -curveVelocity I γ (φ 0) := by
    simpa only [neg_one_smul] using curveVelocity_comp (γ := γ) (φ := φ) hφ hγ_diff1
  have hδ0 : δ 0 = q := by simp [δ, φ, hγ1]
  have hδ_from : IsGeodesicCurveOnFrom I δ univ q w := by
    refine ⟨isGeodesicCurveOn_univ.mpr hδ_geo, mem_univ 0, TotalSpace.ext hδ0 ?_⟩
    rw [curveVelocityWithin_univ, hδ_vel0]
    have h10 : φ 0 = 1 := by simp [φ]
    have hheq1 : HEq (-curveVelocity I γ (φ 0)) (-curveVelocity I γ 1) := by rw [h10]
    have hcast : tangentSpaceCast I (γ 1) q (-curveVelocity I γ 1) = w := map_neg _ _
    rw [← hcast]
    exact hheq1.trans (TauCeti.heq_tangentSpaceCast hγ1 (-curveVelocity I γ 1)).symm
  have hmax : ∀ t : ℝ, maximalGeodesic I M q w t = γ (1 - t) := fun t ↦
    (hδ_from.eq_maximalGeodesic_of_univ t).trans (by simp [δ, φ, sub_eq_add_neg, add_comm])
  have hexp_w : riemannianExp I M q w = p := by
    rw [riemannianExp_def, hmax 1]; simp [γ]
  have hnorm_v0 : ‖curveVelocity I γ 0‖ = ‖v‖ := by
    have hsq := inner_curveVelocity_maximalGeodesic_self (I := I) (p := p) (v := v)
      zero_mem_geodesicInterval
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      (by simpa only [real_inner_self_eq_norm_sq] using hsq)
  have hnorm_γ1 : ‖curveVelocity I γ 1‖ = ‖v‖ :=
    (hγ_geo.norm_curveVelocity_eq 1 0).trans hnorm_v0
  have hnorm_w : ‖w‖ = dist q p := by
    rw [norm_neg, ← tangentSpaceLinearIsometryEquiv_coe hγ1,
      LinearIsometryEquiv.norm_map, hnorm_γ1, hn, dist_comm]
  exact ⟨w, rfl, hmax, hexp_w, hnorm_w⟩

/-- Reversal symmetry of `HasUniqueMinGeodesic`: if `(x, y)` has a unique minimizing geodesic on a
complete Riemannian manifold, then so does `(y, x)`. -/
theorem HasUniqueMinGeodesic.symm {x y : M} (h : HasUniqueMinGeodesic I x y) :
    HasUniqueMinGeodesic I y x := by
  obtain ⟨w, -, hw_max, hw_exp, hw_norm⟩ := reversed_maximalGeodesic_spec
    (riemannianExp_minGeodesicLog h) (norm_minGeodesicLog h)
  refine ⟨w, ⟨hw_exp, hw_norm⟩, fun w' ⟨hw'_exp, hw'_norm⟩ ↦ ?_⟩
  obtain ⟨v', -, hv'_max, hv'_exp, hv'_norm⟩ := reversed_maximalGeodesic_spec hw'_exp hw'_norm
  have hv'_eq : v' = minGeodesicLog I x y :=
    (minGeodesicLog_eq_of_exp_and_norm h hv'_exp hv'_norm).symm
  have hcurves : maximalGeodesic I M y w' = maximalGeodesic I M y w := by
    ext t
    calc maximalGeodesic I M y w' t
        = maximalGeodesic I M y w' (1 - (1 - t)) := by ring_nf
      _ = maximalGeodesic I M x v' (1 - t) := (hv'_max (1 - t)).symm
      _ = maximalGeodesic I M x (minGeodesicLog I x y) (1 - t) := by rw [hv'_eq]
      _ = maximalGeodesic I M y w t := (hw_max t).symm
  have hvel0 := congrArg (fun γ : ℝ → M ↦ TotalSpace.mk' E (γ 0) (curveVelocity I γ 0)) hcurves
  have hfrom' := isGeodesicCurveOnFrom_maximalGeodesic_univ (I := I) y w'
  have hfrom := isGeodesicCurveOnFrom_maximalGeodesic_univ (I := I) y w
  have eq1 : TotalSpace.mk' E (maximalGeodesic I M y w' 0)
      (curveVelocity I (maximalGeodesic I M y w') 0) = TotalSpace.mk' E y w' := by
    simpa only [curveVelocityWithin_univ] using hfrom'.initial_eq
  have eq2 : TotalSpace.mk' E (maximalGeodesic I M y w 0)
      (curveVelocity I (maximalGeodesic I M y w) 0) = TotalSpace.mk' E y w := by
    simpa only [curveVelocityWithin_univ] using hfrom.initial_eq
  exact TotalSpace.mk_inj.mp (eq1.symm.trans (hvel0.trans eq2))

/-- Reversal symmetry for `minGeodesic`: `minGeodesic I y x t = minGeodesic I x y (1 - t)`. -/
theorem minGeodesic_symm {x y : M} (h : HasUniqueMinGeodesic I x y) (t : ℝ) :
    minGeodesic I y x t = minGeodesic I x y (1 - t) := by
  obtain ⟨w, -, hw_max, hw_exp, hw_norm⟩ := reversed_maximalGeodesic_spec
    (riemannianExp_minGeodesicLog h) (norm_minGeodesicLog h)
  have hw_eq : minGeodesicLog I y x = w :=
    minGeodesicLog_eq_of_exp_and_norm h.symm hw_exp hw_norm
  rw [minGeodesic_def, hw_eq, hw_max, minGeodesic_def]

/-! ### 3. Pairwise parallel transport along the unique minimizing geodesic -/

/-- **Isometric parallel transport** `TangentSpace I x ≃ₗᵢ[ℝ] TangentSpace I y` along the unique
minimizing geodesic `minGeodesic I x y` on `[0, 1]`. -/
def minGeodesicPTEquiv {x y : M} (h : HasUniqueMinGeodesic I x y) :
    TangentSpace I x ≃ₗᵢ[ℝ] TangentSpace I y :=
  ((tangentSpaceLinearIsometryEquiv (minGeodesic_zero (I := I) x y).symm).trans
    (geodesicParallelTransport (isGeodesicCurveOn_minGeodesic_Icc (I := I) x y) zero_le_one)).trans
    (tangentSpaceLinearIsometryEquiv (minGeodesic_one h))

private theorem minGeodesicPTEquiv_apply_cast {x y : M} (h : HasUniqueMinGeodesic I x y)
    (v : TangentSpace I x) :
    minGeodesicPTEquiv h v =
      tangentSpaceCast I (minGeodesic I x y 1) y
        (geodesicParallelSection (isGeodesicCurveOn_minGeodesic_Icc (I := I) x y) zero_le_one
          (tangentSpaceCast I x (minGeodesic I x y 0) v) 1) := by
  simp only [minGeodesicPTEquiv, LinearIsometryEquiv.trans_apply,
    tangentSpaceLinearIsometryEquiv_coe, geodesicParallelTransport_apply]

variable (I) in
/-- **Totalized linear parallel transport** `minGeodesicPT I x y : TangentSpace I x →ₗ[ℝ]
TangentSpace I y`, returning `(minGeodesicPTEquiv h).toLinearMap` when `HasUniqueMinGeodesic I x y`
holds and `0` otherwise. -/
def minGeodesicPT (x y : M) : TangentSpace I x →ₗ[ℝ] TangentSpace I y := by
  classical
  exact if h : HasUniqueMinGeodesic I x y then (minGeodesicPTEquiv h).toLinearMap else 0

/-- Unfolding identity for `minGeodesicPT`. -/
theorem minGeodesicPT_def (x y : M) :
    minGeodesicPT I x y =
      @dite (TangentSpace I x →ₗ[ℝ] TangentSpace I y) (HasUniqueMinGeodesic I x y)
        (Classical.propDecidable _) (fun h ↦ (minGeodesicPTEquiv h).toLinearMap) (fun _ ↦ 0) := by
  rfl

/-- Evaluation of `minGeodesicPT` agrees with `minGeodesicPTEquiv` under `HasUniqueMinGeodesic`. -/
theorem minGeodesicPT_eq_equiv {x y : M} (h : HasUniqueMinGeodesic I x y)
    (v : TangentSpace I x) :
    minGeodesicPT I x y v = minGeodesicPTEquiv h v := by
  rw [minGeodesicPT_def, dite_eq_left h]
  rfl

/-- Parallel transport from `x` to `x` along the constant minimizing geodesic is the identity
linear isometry. -/
theorem minGeodesicPTEquiv_refl (x : M) :
    minGeodesicPTEquiv (hasUniqueMinGeodesic_self (I := I) x) =
      LinearIsometryEquiv.refl ℝ (TangentSpace I x) := by
  ext v
  set hγ := isGeodesicCurveOn_minGeodesic_Icc (I := I) x x
  have hconst : ∀ t : ℝ, minGeodesic I x x t = x := fun t ↦ by
    rw [minGeodesic_def, minGeodesicLog_self, maximalGeodesic_zero_velocity]
  let W : ∀ t : ℝ, TangentSpace I (minGeodesic I x x t) :=
    fun t ↦ tangentSpaceCast I x (minGeodesic I x x t) v
  have hW_smooth : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞
      (fun t ↦ TotalSpace.mk' E (minGeodesic I x x t) (W t)) (Icc 0 1) :=
    (contMDiffOn_const (c := TotalSpace.mk' E x v)).congr fun t _ ↦
      TotalSpace.ext (hconst t) (TauCeti.heq_tangentSpaceCast (hconst t).symm v)
  have hW_coord : ∀ t ∈ Icc (0 : ℝ) 1,
      DifferentiableWithinAt ℝ (sectionCoord ℝ (F := E) (V := TangentSpace I)
        (minGeodesic I x x) W (minGeodesic I x x t)) (Icc 0 1) t :=
    fun t ht ↦ differentiableWithinAt_sectionCoord (I := I) (minGeodesic I x x) W
      ((hW_smooth t ht).mdifferentiableWithinAt (by simp))
      (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) _)
  have hW_par : ∀ t ∈ Icc (0 : ℝ) 1,
      alongCurveWithin (leviCivitaConnection I M) (minGeodesic I x x) W (Icc 0 1) t = 0 := by
    intro t ht
    have h0 : alongCurveWithin (leviCivitaConnection I M) (fun _ : ℝ ↦ x) (fun _ ↦ v)
        (Icc 0 1) t = 0 := by
      refine alongCurveWithin_const_of_hasDerivWithinAt _ x ?_
        (uniqueDiffOn_Icc zero_lt_one t ht)
      exact hasDerivWithinAt_const t (Icc 0 1) v
    exact alongCurveWithin_tangentSpaceCast_eq_zero' (fun s _ ↦ (hconst s).symm) ht h0
  have heq := eq_geodesicParallelSection_of_alongCurveWithin_eq_zero hγ zero_le_one
    hW_coord hW_par rfl ⟨zero_le_one, le_rfl⟩
  rw [minGeodesicPTEquiv_apply_cast, ← heq]
  exact eq_of_heq ((TauCeti.heq_tangentSpaceCast (hconst 1) _).trans
    (TauCeti.heq_tangentSpaceCast (hconst 1).symm v))

/-- Totalized parallel transport from `x` to `x` is the identity linear map. -/
@[simp]
theorem minGeodesicPT_self (x : M) : minGeodesicPT I x x = LinearMap.id := by
  ext v
  rw [minGeodesicPT_eq_equiv (hasUniqueMinGeodesic_self x), minGeodesicPTEquiv_refl]
  rfl

/-- Evaluation of `minGeodesicPT I x x` at `v` returns `v`. -/
theorem minGeodesicPT_apply_self (x : M) (v : TangentSpace I x) :
    minGeodesicPT I x x v = v := by
  rw [minGeodesicPT_self, LinearMap.id_apply]

/-- Reversal of `minGeodesicPTEquiv`: the inverse of parallel transport from `x` to `y` is
parallel transport from `y` to `x`. -/
theorem minGeodesicPTEquiv_symm {x y : M} (h : HasUniqueMinGeodesic I x y) :
    (minGeodesicPTEquiv h).symm = minGeodesicPTEquiv h.symm := by
  ext w
  rw [LinearIsometryEquiv.symm_apply_eq]
  suffices hinv : ∀ v : TangentSpace I x,
      minGeodesicPTEquiv h.symm (minGeodesicPTEquiv h v) = v by
    have hsurj := (minGeodesicPTEquiv h).surjective w
    obtain ⟨v, rfl⟩ := hsurj
    rw [hinv v]
  intro v
  set γ₁ := minGeodesic I x y
  set γ₂ := minGeodesic I y x
  set hγ₁ := isGeodesicCurveOn_minGeodesic_Icc (I := I) x y
  set hγ₂ := isGeodesicCurveOn_minGeodesic_Icc (I := I) y x
  let v₀ : TangentSpace I (γ₁ 0) := tangentSpaceCast I x (γ₁ 0) v
  let V₁ : ∀ s : ℝ, TangentSpace I (γ₁ s) := geodesicParallelSection hγ₁ zero_le_one v₀
  let φ : ℝ → ℝ := fun t ↦ 1 - t
  have hmaps : MapsTo φ (Icc 0 1) (Icc 0 1) := fun t ht ↦ ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hφ_diff : ∀ t, HasDerivAt φ (-1) t := fun t ↦ by
    have h1 : φ = fun s ↦ (-1 : ℝ) * s + 1 := by ext s; simp [φ, sub_eq_add_neg, add_comm]
    rw [h1]
    exact (hasDerivAt_const_mul (-1 : ℝ)).add_const (1 : ℝ)
  have hγ₂_eq : ∀ t : ℝ, γ₂ t = (γ₁ ∘ φ) t := minGeodesic_symm h
  let V_comp : ∀ t : ℝ, TangentSpace I ((γ₁ ∘ φ) t) := fun t ↦ V₁ (φ t)
  let W : ∀ t : ℝ, TangentSpace I (γ₂ t) :=
    fun t ↦ tangentSpaceCast I ((γ₁ ∘ φ) t) (γ₂ t) (V_comp t)
  have hV₁_smooth := contMDiffOn_geodesicParallelSection hγ₁ zero_le_one v₀
  have hW_smooth : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞
      (fun t ↦ TotalSpace.mk' E (γ₂ t) (W t)) (Icc 0 1) := by
    have hcomp : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞
        (fun t ↦ TotalSpace.mk' E ((γ₁ ∘ φ) t) (V_comp t)) (Icc 0 1) :=
      hV₁_smooth.comp (contDiff_const.sub contDiff_id).contMDiff.contMDiffOn hmaps
    exact hcomp.congr fun t _ ↦
      TotalSpace.ext (hγ₂_eq t) (TauCeti.heq_tangentSpaceCast (hγ₂_eq t).symm (V_comp t))
  have hW_coord : ∀ t ∈ Icc (0 : ℝ) 1,
      DifferentiableWithinAt ℝ (sectionCoord ℝ (F := E) γ₂ W (γ₂ t)) (Icc 0 1) t :=
    fun t ht ↦ differentiableWithinAt_sectionCoord γ₂ W
      ((hW_smooth t ht).mdifferentiableWithinAt (by simp))
      (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) _)
  have hW_par : ∀ t ∈ Icc (0 : ℝ) 1,
      alongCurveWithin (leviCivitaConnection I M) γ₂ W (Icc 0 1) t = 0 := by
    intro t ht
    have hs : φ t ∈ Icc (0 : ℝ) 1 := hmaps ht
    have hV₁_coord : DifferentiableWithinAt ℝ (sectionCoord ℝ (F := E) γ₁ V₁ (γ₁ (φ t)))
        (Icc 0 1) (φ t) :=
      differentiableWithinAt_sectionCoord γ₁ V₁
        ((hV₁_smooth (φ t) hs).mdifferentiableWithinAt (by simp))
        (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) _)
    have hγ₁_chart : DifferentiableWithinAt ℝ (extChartAt I (γ₁ (φ t)) ∘ γ₁) (Icc 0 1) (φ t) :=
      (((contMDiffAt_extChartAt' (mem_chart_source H (γ₁ (φ t)))).comp_contMDiffWithinAt (φ t)
        (hγ₁.contMDiffOn (φ t) hs)).contDiffWithinAt.differentiableWithinAt (by simp))
    have hcomp_zero : alongCurveWithin (leviCivitaConnection I M) (γ₁ ∘ φ) V_comp
        (Icc 0 1) t = 0 := by
      rw [alongCurveWithin_comp _ γ₁ V₁ φ (hφ_diff t).differentiableAt.differentiableWithinAt
        hmaps hγ₁_chart hV₁_coord, alongCurveWithin_geodesicParallelSection hγ₁ zero_le_one v₀ hs,
        smul_zero]
    exact alongCurveWithin_tangentSpaceCast_eq_zero' (fun u _ ↦ (hγ₂_eq u).symm) ht hcomp_zero
  let w₀ : TangentSpace I (γ₂ 0) :=
    tangentSpaceCast I y (γ₂ 0) (minGeodesicPTEquiv h v)
  have hW0 : W 0 = w₀ := by
    have h1 : minGeodesicPTEquiv h v = tangentSpaceCast I (γ₁ 1) y (V₁ 1) :=
      minGeodesicPTEquiv_apply_cast h v
    have hφ0 : φ 0 = 1 := sub_zero 1
    have hheq1 : HEq (W 0) (V_comp 0) := TauCeti.heq_tangentSpaceCast (hγ₂_eq 0).symm (V_comp 0)
    have hheq2 : HEq (V_comp 0) (V₁ 1) := by dsimp [V_comp]; rw [hφ0]
    have hheq3 : HEq (V₁ 1) (minGeodesicPTEquiv h v) := by
      rw [h1]; exact (TauCeti.heq_tangentSpaceCast (minGeodesic_one h) (V₁ 1)).symm
    have hheq4 : HEq (minGeodesicPTEquiv h v) w₀ :=
      (TauCeti.heq_tangentSpaceCast (minGeodesic_zero y x).symm _).symm
    exact eq_of_heq (hheq1.trans (hheq2.trans (hheq3.trans hheq4)))
  have heq := eq_geodesicParallelSection_of_alongCurveWithin_eq_zero hγ₂ zero_le_one
    hW_coord hW_par hW0 ⟨zero_le_one, le_rfl⟩
  rw [minGeodesicPTEquiv_apply_cast, ← heq]
  have hφ1 : φ 1 = 0 := sub_self 1
  have hheq1 : HEq (tangentSpaceCast I (γ₂ 1) x (W 1)) (W 1) :=
    TauCeti.heq_tangentSpaceCast (minGeodesic_one h.symm) (W 1)
  have hheq2 : HEq (W 1) (V_comp 1) := TauCeti.heq_tangentSpaceCast (hγ₂_eq 1).symm (V_comp 1)
  have hheq3 : HEq (V_comp 1) (V₁ 0) := by dsimp [V_comp]; rw [hφ1]
  have hheq4 : HEq (V₁ 0) v₀ := heq_of_eq (geodesicParallelSection_apply_left hγ₁ zero_le_one v₀)
  have hheq5 : HEq v₀ v := TauCeti.heq_tangentSpaceCast (minGeodesic_zero x y).symm v
  exact eq_of_heq (hheq1.trans (hheq2.trans (hheq3.trans (hheq4.trans hheq5))))

/-- Left-inverse identity for `minGeodesicPT` under `HasUniqueMinGeodesic`. -/
theorem minGeodesicPT_symm_apply {x y : M} (h : HasUniqueMinGeodesic I x y)
    (v : TangentSpace I x) :
    minGeodesicPT I y x (minGeodesicPT I x y v) = v := by
  rw [minGeodesicPT_eq_equiv h, minGeodesicPT_eq_equiv h.symm, ← minGeodesicPTEquiv_symm h,
    LinearIsometryEquiv.symm_apply_apply]

/-- Right-inverse identity for `minGeodesicPT` under `HasUniqueMinGeodesic`. -/
theorem minGeodesicPT_apply_symm {x y : M} (h : HasUniqueMinGeodesic I x y)
    (w : TangentSpace I y) :
    minGeodesicPT I x y (minGeodesicPT I y x w) = w :=
  minGeodesicPT_symm_apply h.symm w

/-- `minGeodesicPT` preserves Riemannian inner products when `HasUniqueMinGeodesic` holds. -/
theorem inner_minGeodesicPT {x y : M} (h : HasUniqueMinGeodesic I x y)
    (v w : TangentSpace I x) :
    ⟪minGeodesicPT I x y v, minGeodesicPT I x y w⟫_ℝ = ⟪v, w⟫_ℝ := by
  rw [minGeodesicPT_eq_equiv h, minGeodesicPT_eq_equiv h, LinearIsometryEquiv.inner_map_map]

/-- `minGeodesicPT` preserves norms when `HasUniqueMinGeodesic` holds. -/
theorem norm_minGeodesicPT {x y : M} (h : HasUniqueMinGeodesic I x y)
    (v : TangentSpace I x) :
    ‖minGeodesicPT I x y v‖ = ‖v‖ := by
  rw [minGeodesicPT_eq_equiv h, LinearIsometryEquiv.norm_map]

/-- **Antisymmetry of the minimizing geodesic logarithm under parallel transport**:
parallel transport from `x` to `y` carries `minGeodesicLog I x y` to `-minGeodesicLog I y x`. -/
theorem minGeodesicPT_minGeodesicLog {x y : M} (h : HasUniqueMinGeodesic I x y) :
    minGeodesicPT I x y (minGeodesicLog I x y) = -minGeodesicLog I y x := by
  obtain ⟨w, hw_def, -, hw_exp, hw_norm⟩ := reversed_maximalGeodesic_spec
    (riemannianExp_minGeodesicLog h) (norm_minGeodesicLog h)
  have hlog_yx : minGeodesicLog I y x = w :=
    minGeodesicLog_eq_of_exp_and_norm h.symm hw_exp hw_norm
  let γ := minGeodesic I x y
  set hγ := isGeodesicCurveOn_minGeodesic_Icc (I := I) x y
  have hγ_univ : IsGeodesicCurveOnFrom I γ univ x (minGeodesicLog I x y) := by
    dsimp [γ]
    rw [minGeodesic_def]
    exact isGeodesicCurveOnFrom_maximalGeodesic_univ x (minGeodesicLog I x y)
  have hvel0_within : curveVelocityWithin I γ (Icc 0 1) 0 =
      tangentSpaceCast I x (γ 0) (minGeodesicLog I x y) := by
    rw [curveVelocityWithin_subset (subset_univ _)
      (uniqueDiffOn_Icc zero_lt_one 0 ⟨le_rfl, zero_le_one⟩)
      (hγ_univ.isGeodesicCurveOn.mdifferentiableOn 0 (mem_univ 0))]
    exact eq_of_heq (hγ_univ.velocity_heq.trans
      (TauCeti.heq_tangentSpaceCast (minGeodesic_zero x y).symm _).symm)
  have hvel1_within : curveVelocityWithin I γ (Icc 0 1) 1 = curveVelocity I γ 1 := by
    rw [curveVelocityWithin_subset (subset_univ _)
      (uniqueDiffOn_Icc zero_lt_one 1 ⟨zero_le_one, le_rfl⟩)
      (hγ_univ.isGeodesicCurveOn.mdifferentiableOn 1 (mem_univ 1)), curveVelocityWithin_univ]
  have hpt_vel := geodesicParallelTransport_curveVelocityWithin hγ zero_le_one
  rw [hvel0_within, hvel1_within] at hpt_vel
  rw [minGeodesicPT_eq_equiv h, minGeodesicPTEquiv_apply_cast, ← geodesicParallelTransport_apply,
    hpt_vel, hlog_yx, hw_def, neg_neg]
  rfl

/-- Symmetric form of logarithm antisymmetry: parallel transport from `y` to `x` carries
`minGeodesicLog I y x` to `-minGeodesicLog I x y`. -/
theorem minGeodesicPT_minGeodesicLog_symm {x y : M} (h : HasUniqueMinGeodesic I x y) :
    minGeodesicPT I y x (minGeodesicLog I y x) = -minGeodesicLog I x y :=
  minGeodesicPT_minGeodesicLog h.symm

end Complete

end MinGeodesicCurve

/-! ### 4. Euclidean specialization -/

section ModelSpace

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- Every pair of points `x, y` in a finite-dimensional real inner product space `F` is joined by a
unique minimizing geodesic. -/
theorem hasUniqueMinGeodesic_model_space (x y : F) :
    HasUniqueMinGeodesic 𝓘(ℝ, F) x y := by
  refine ⟨(NormedSpace.fromTangentSpace x).symm (y - x), ⟨?_, ?_⟩, fun v ⟨hv_exp, _⟩ ↦ ?_⟩
  · rw [riemannianExp_model_space (F := F), ContinuousLinearEquiv.apply_symm_apply, add_sub_cancel]
  · rw [norm_tangentSpace_vectorSpace, ContinuousLinearEquiv.apply_symm_apply, dist_eq_norm,
      norm_sub_rev]
  · rw [riemannianExp_model_space (F := F)] at hv_exp
    exact (NormedSpace.fromTangentSpace x).eq_symm_apply.mpr (eq_sub_of_add_eq' hv_exp)

/-- In a finite-dimensional real inner product space `F`, `minGeodesicLog 𝓘(ℝ, F) x y` is `y - x`
under the canonical identification `NormedSpace.fromTangentSpace x`. -/
@[simp]
theorem minGeodesicLog_model_space (x y : F) :
    minGeodesicLog 𝓘(ℝ, F) x y = (NormedSpace.fromTangentSpace x).symm (y - x) := by
  refine minGeodesicLog_eq_of_exp_and_norm (hasUniqueMinGeodesic_model_space x y) ?_ ?_
  · rw [riemannianExp_model_space (F := F), ContinuousLinearEquiv.apply_symm_apply, add_sub_cancel]
  · rw [norm_tangentSpace_vectorSpace, ContinuousLinearEquiv.apply_symm_apply, dist_eq_norm,
      norm_sub_rev]

/-- In a finite-dimensional real inner product space `F`, `minGeodesic 𝓘(ℝ, F) x y` is the affine
line `t ↦ x + t • (y - x)`. -/
theorem minGeodesic_model_space (x y : F) (t : ℝ) :
    minGeodesic 𝓘(ℝ, F) x y t = x + t • (y - x) := by
  rw [minGeodesic_def, minGeodesicLog_model_space]
  exact maximalGeodesic_model_space (F := F) x ((NormedSpace.fromTangentSpace x).symm (y - x)) t

/-- In a finite-dimensional real inner product space `F`, `minGeodesicPT 𝓘(ℝ, F) x y` is the
canonical flat identification `T_x F ≃ F ≃ T_y F`. -/
@[simp]
theorem minGeodesicPT_model_space (x y : F) (v : TangentSpace 𝓘(ℝ, F) x) :
    minGeodesicPT 𝓘(ℝ, F) x y v =
      (NormedSpace.fromTangentSpace y).symm (NormedSpace.fromTangentSpace x v) := by
  have h := hasUniqueMinGeodesic_model_space x y
  rw [minGeodesicPT_eq_equiv h, minGeodesicPTEquiv_apply_cast]
  let γ := minGeodesic 𝓘(ℝ, F) x y
  set hγ := isGeodesicCurveOn_minGeodesic_Icc (I := 𝓘(ℝ, F)) x y
  let w : F := NormedSpace.fromTangentSpace x v
  let W : ∀ t : ℝ, TangentSpace 𝓘(ℝ, F) (γ t) :=
    fun t ↦ (NormedSpace.fromTangentSpace (γ t)).symm w
  have hγ_smooth : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, F) ∞ γ := by
    have h1 : γ = fun t : ℝ ↦ x + t • (y - x) := funext (minGeodesic_model_space x y)
    rw [h1, contMDiff_iff_contDiff]
    fun_prop
  have hW_smooth : ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, F).tangent) ∞
      (fun t ↦ TotalSpace.mk' F (γ t) (W t)) := by
    intro t
    rw [contMDiffAt_totalSpace_iff]
    refine ⟨hγ_smooth t, ?_⟩
    refine (contMDiffAt_const (c := w)).congr_of_eventuallyEq ?_
    filter_upwards with r
    rw [trivializationAt_model_space_apply]
    rfl
  have hW_coord : ∀ t ∈ Icc (0 : ℝ) 1,
      DifferentiableWithinAt ℝ (sectionCoord ℝ (F := F) γ W (γ t)) (Icc 0 1) t :=
    fun t _ ↦ (differentiableAt_sectionCoord γ W
      ((hW_smooth t).mdifferentiableAt (by simp))
      (FiberBundle.mem_baseSet_trivializationAt F (TangentSpace 𝓘(ℝ, F)) _)).differentiableWithinAt
  have hW_par : ∀ t ∈ Icc (0 : ℝ) 1,
      alongCurveWithin (leviCivitaConnection 𝓘(ℝ, F) F) γ W (Icc 0 1) t = 0 := by
    intro t _
    have hsec : sectionCoord ℝ (F := F) γ W (γ t) = fun _ : ℝ ↦ w := by
      ext s
      have hs : γ s ∈ (trivializationAt F (TangentSpace 𝓘(ℝ, F)) (γ t)).baseSet :=
        FiberBundle.mem_baseSet_trivializationAt F (TangentSpace 𝓘(ℝ, F)) (γ s)
      rw [sectionCoord_apply,
        Bundle.Trivialization.continuousLinearMapAt_apply_of_mem ℝ _ hs,
        trivializationAt_model_space_apply]
      rfl
    rw [alongCurveWithin_apply, alongCurveInChartWithin_apply, hsec, derivWithin_fun_const,
      christoffelMap_leviCivita_model_space, zero_apply, zero_apply, add_zero]
    exact map_zero _
  have hW0 : W 0 = tangentSpaceCast 𝓘(ℝ, F) x (γ 0) v := rfl
  have heq := eq_geodesicParallelSection_of_alongCurveWithin_eq_zero hγ zero_le_one
    hW_coord hW_par hW0 ⟨zero_le_one, le_rfl⟩
  rw [← heq]
  rfl

end ModelSpace

end PaperLib.Manifold
