/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.GeodesicLog
public import PaperLib.Geometry.Metric.Busemann
public import PaperLib.Geometry.Metric.Hadamard
public import TauCeti.AlgebraicTopology.UniversalCover.Classification.Pointed.Basic
public import TauCeti.AlgebraicTopology.UniversalCover.Classification.Pointed.Equivalence
public import TauCeti.Geometry.Manifold.Immersion.LocalDiffeomorph
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.HopfRinow
public import TauCeti.Geometry.Manifold.Riemannian.Jacobi.Comparison

import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Contractible
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.Riemannian.Covering.Criterion
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Completeness
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Euclidean
import TauCeti.Geometry.Manifold.Topology
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace
import TauCeti.Topology.Covering.Homeomorph

/-!
# Hadamard Manifolds, the Cartan–Hadamard Theorem, and $\mathrm{CAT}(0)$ Comparison

This module develops Hadamard manifolds—complete, simply connected, boundaryless smooth Riemannian
manifolds of nonpositive sectional curvature—building on `TauCeti`'s geodesic completeness, Jacobi
comparison, and Riemannian covering criterion to establish the Cartan–Hadamard theorem, the
$\mathrm{CAT}(0)$ comparison structure, geodesic rays, scaled Busemann functions, Stewart's
inequality in $\mathrm{CAT}(0)$ spaces, and the three-point Busemann comparison bound:

1. **Hadamard manifolds and model spaces**: `RiemannianGeometry.IsHadamardManifold`, its
   definitional equivalences (`RiemannianGeometry.isHadamardManifold_def`,
   `RiemannianGeometry.isHadamardManifold_iff`), and the Euclidean space instantiation
   `RiemannianGeometry.isHadamardManifold_model_space`.
2. **Cartan–Hadamard theorem and $\mathrm{CAT}(0)$ comparison**: local diffeomorphism property
   (`RiemannianGeometry.IsHadamardManifold.isLocalDiffeomorph_riemannianExp`), topological covering
   property (`RiemannianGeometry.IsHadamardManifold.isCoveringMap_riemannianExp`), global
   bijectivity (`RiemannianGeometry.IsHadamardManifold.bijective_riemannianExp`), global normal
   domain (`RiemannianGeometry.IsHadamardManifold.isNormalDomain_univ`), uniqueness of minimizing
   geodesics (`RiemannianGeometry.IsHadamardManifold.hasUniqueMinGeodesic`), global inverse
   identities (`RiemannianGeometry.IsHadamardManifold.riemannianExp_minGeodesicLog`,
   `RiemannianGeometry.IsHadamardManifold.minGeodesicLog_riemannianExp`), non-expansiveness of the
   Riemannian logarithm (`RiemannianGeometry.IsHadamardManifold.norm_minGeodesicLog_sub_le_dist`),
   the induced $\mathrm{CAT}(0)$ structure
   (`RiemannianGeometry.IsHadamardManifold.toIsCATZeroSpace`), cosine comparison
   (`RiemannianGeometry.IsHadamardManifold.dist_sq_ge_add_sub_two_inner_minGeodesicLog`), and
   geodesic convexity of squared distance
   (`RiemannianGeometry.IsHadamardManifold.geodesicallyConvex_dist_sq`).
3. **Geodesic rays, scaled Busemann functions, Stewart's inequality, and three-point bound**:
   `RiemannianGeometry.geodesicRay`, `RiemannianGeometry.geodesicRay_def`,
   `RiemannianGeometry.isIsometricRay_geodesicRay`, `RiemannianGeometry.scaledBusemann`,
   `RiemannianGeometry.scaledBusemann_def`, `RiemannianGeometry.scaledBusemann_zero`,
   `RiemannianGeometry.scaledBusemann_smul_of_nonneg`,
   `RiemannianGeometry.scaledBusemann_riemannianExp_unit`,
   `RiemannianGeometry.busemannRay_geodesicRay_le_dist_sub`,
   `TauCeti.IsCATZeroSpace.stewart_ineq`, and
   `RiemannianGeometry.IsHadamardManifold.dist_sq_le_add_two_scaledBusemann`.

## Main declarations

- `RiemannianGeometry.IsHadamardManifold`, `RiemannianGeometry.isHadamardManifold_def`,
  `RiemannianGeometry.isHadamardManifold_iff`,
  `RiemannianGeometry.isHadamardManifold_model_space`.
- `RiemannianGeometry.IsHadamardManifold.isLocalDiffeomorph_riemannianExp`,
  `RiemannianGeometry.IsHadamardManifold.isCoveringMap_riemannianExp`,
  `RiemannianGeometry.IsHadamardManifold.bijective_riemannianExp`,
  `RiemannianGeometry.IsHadamardManifold.isNormalDomain_univ`,
  `RiemannianGeometry.IsHadamardManifold.hasUniqueMinGeodesic`,
  `RiemannianGeometry.IsHadamardManifold.riemannianExp_minGeodesicLog`,
  `RiemannianGeometry.IsHadamardManifold.minGeodesicLog_riemannianExp`,
  `RiemannianGeometry.IsHadamardManifold.norm_minGeodesicLog_sub_le_dist`,
  `RiemannianGeometry.IsHadamardManifold.toIsCATZeroSpace`,
  `RiemannianGeometry.IsHadamardManifold.dist_sq_ge_add_sub_two_inner_minGeodesicLog`,
  `RiemannianGeometry.IsHadamardManifold.geodesicallyConvex_dist_sq`.
- `RiemannianGeometry.geodesicRay`, `RiemannianGeometry.geodesicRay_def`,
  `RiemannianGeometry.isIsometricRay_geodesicRay`,
  `RiemannianGeometry.scaledBusemann`, `RiemannianGeometry.scaledBusemann_def`,
  `RiemannianGeometry.scaledBusemann_zero`,
  `RiemannianGeometry.scaledBusemann_smul_of_nonneg`,
  `RiemannianGeometry.scaledBusemann_riemannianExp_unit`,
  `RiemannianGeometry.busemannRay_geodesicRay_le_dist_sub`,
  `TauCeti.IsCATZeroSpace.stewart_ineq`,
  `RiemannianGeometry.IsHadamardManifold.dist_sq_le_add_two_scaledBusemann`.

## References

* Zhanyuan Cai, Emre Sahinoglu, Shahin Shahrampour, *Curvature-Independent Regret Bounds for
  Distributed Online Optimization on Hadamard Manifolds*, arXiv:2609.13646 (2026) (source
  licensed under CC BY 4.0).
-/

public noncomputable section

open Bundle CovariantDerivative Filter Function Manifold Metric Module Set Topology
open PaperLib.Manifold TauCeti.Manifold
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal RealInnerProductSpace Topology

namespace RiemannianGeometry

/-! ### 1. Definition of Hadamard manifolds and model space -/

section Defs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  (M : Type*) [MetricSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

/-- A **Hadamard manifold** is a complete, simply connected, boundaryless smooth Riemannian
manifold with nonpositive sectional curvature on every tangent $2$-plane. -/
structure IsHadamardManifold : Prop where
  /-- Metric completeness of the Riemannian manifold. -/
  complete : CompleteSpace M
  /-- Simple connectedness of the underlying topological manifold. -/
  simplyConnected : SimplyConnectedSpace M
  /-- Nonpositivity of sectional curvature on all linearly independent tangent pairs. -/
  sectionalCurvature_nonpos :
    ∀ (x : M) (u v : TangentSpace I x),
      LinearIndependent ℝ ![u, v] →
      (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u v ≤ 0

omit [I.Boundaryless] [IsRiemannianManifold I M] in
/-- Definitional unfolding equivalence for `IsHadamardManifold`. -/
theorem isHadamardManifold_def :
    IsHadamardManifold I M ↔
      CompleteSpace M ∧ SimplyConnectedSpace M ∧
      ∀ (x : M) (u v : TangentSpace I x),
        LinearIndependent ℝ ![u, v] →
        (leviCivitaConnection I M).sectionalCurvature
          (isMetricCompatible_leviCivitaConnection I) x u v ≤ 0 :=
  ⟨fun h ↦ ⟨h.complete, h.simplyConnected, h.sectionalCurvature_nonpos⟩,
   fun ⟨hc, hsc, hk⟩ ↦ ⟨hc, hsc, hk⟩⟩

omit [I.Boundaryless] [IsRiemannianManifold I M] in
/-- Logical characterization of `IsHadamardManifold`. -/
theorem isHadamardManifold_iff :
    IsHadamardManifold I M ↔
      CompleteSpace M ∧ SimplyConnectedSpace M ∧
      ∀ (x : M) (u v : TangentSpace I x),
        LinearIndependent ℝ ![u, v] →
        (leviCivitaConnection I M).sectionalCurvature
          (isMetricCompatible_leviCivitaConnection I) x u v ≤ 0 :=
  isHadamardManifold_def I M

end Defs

/-- Every finite-dimensional real inner product space is a Hadamard manifold. -/
theorem isHadamardManifold_model_space
    (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] :
    IsHadamardManifold 𝓘(ℝ, F) F where
  complete := inferInstance
  simplyConnected := SimplyConnectedSpace.ofContractible F
  sectionalCurvature_nonpos x u v huv := by
    have h0 :=
      (CovariantDerivative.hasConstantSectionalCurvature_iff
        (leviCivitaConnection 𝓘(ℝ, F) F)
        (isMetricCompatible_leviCivitaConnection 𝓘(ℝ, F)) 0).mp
        (CovariantDerivative.hasConstantSectionalCurvature_zero_of_curvatureTensor_eq_zero
          (leviCivitaConnection 𝓘(ℝ, F) F)
          (isMetricCompatible_leviCivitaConnection 𝓘(ℝ, F))
          curvatureTensor_leviCivitaConnection_model_space)
    exact ((CovariantDerivative.hasSectionalCurvatureAt_iff
      (leviCivitaConnection 𝓘(ℝ, F) F)
      (isMetricCompatible_leviCivitaConnection 𝓘(ℝ, F)) x 0).mp (h0 x) u v huv).le

/-! ### 2. Cartan–Hadamard theorem and CAT(0) comparison -/

section CartanHadamard

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

/-- On a Hadamard manifold, `riemannianExp I M p` is a smooth local diffeomorphism at every
tangent vector. -/
theorem IsHadamardManifold.isLocalDiffeomorph_riemannianExp
    (hM : IsHadamardManifold I M) (p : M) :
    IsLocalDiffeomorph 𝓘(ℝ, TangentSpace I p) I ∞ (riemannianExp I M p) := by
  have := hM.complete
  have hdom : expDomain I M p = Set.univ := expDomain_eq_univ_of_completeSpace p
  intro v
  refine TauCeti.isLocalDiffeomorphAt_of_injective_mfderiv
    (contMDiffOn_riemannianExp p) (isOpen_expDomain p) (hdom ▸ mem_univ v)
    (BoundarylessManifold.isInteriorPoint (I := 𝓘(ℝ, TangentSpace I p))) (by simp) ?_ rfl
  exact (injective_iff_map_eq_zero _).mpr fun w hw ↦
    norm_eq_zero.mp <| le_antisymm
      ((norm_le_norm_mfderiv_riemannianExp_of_sectionalCurvature_nonpos (hdom ▸ mem_univ v)
        (fun _ _ u z huz ↦ hM.sectionalCurvature_nonpos _ u z huz) w).trans
        (by rw [hw, norm_zero]))
      (norm_nonneg w)

/-- **Cartan–Hadamard covering theorem**: on a Hadamard manifold `M`, the Riemannian exponential
map `riemannianExp I M p : TangentSpace I p → M` at every basepoint `p` is a covering map. -/
theorem IsHadamardManifold.isCoveringMap_riemannianExp
    (hM : IsHadamardManifold I M) (p : M) :
    IsCoveringMap (riemannianExp I M p) := by
  have := hM.complete
  have hdom : expDomain I M p = Set.univ := expDomain_eq_univ_of_completeSpace p
  exact isCoveringMap_of_norm_le_norm_mfderiv (hM.isLocalDiffeomorph_riemannianExp p) fun v w ↦
    norm_le_norm_mfderiv_riemannianExp_of_sectionalCurvature_nonpos
      (hdom ▸ mem_univ v) (fun _ _ u z huz ↦ hM.sectionalCurvature_nonpos _ u z huz) w

/-- **Cartan–Hadamard bijectivity theorem**: on a Hadamard manifold `M`, the Riemannian exponential
map `riemannianExp I M p : TangentSpace I p → M` at every basepoint `p` is bijective. -/
theorem IsHadamardManifold.bijective_riemannianExp (hM : IsHadamardManifold I M) (p : M) :
    Function.Bijective (riemannianExp I M p) := by
  have := hM.simplyConnected
  have : LocallyPathConnectedSpace H := I.locallyPathConnectedSpace
  have : LocallyPathConnectedSpace M := ChartedSpace.locallyPathConnectedSpace H M
  have : SimplyConnectedSpace (TangentSpace I p) := SimplyConnectedSpace.ofContractible _
  obtain ⟨e, -, he⟩ :=
    (hM.isCoveringMap_riemannianExp p).exists_homeomorph_comp_eq_of_simplyConnectedSpace
      IsCoveringMap.id (riemannianExp_zero p) (rfl : id p = p)
  have hfun : riemannianExp I M p = e := funext fun v ↦ (congrFun he v).symm
  rw [hfun]
  exact e.bijective

/-- On a Hadamard manifold, all of `TangentSpace I p` is a normal domain at every basepoint `p`. -/
theorem IsHadamardManifold.isNormalDomain_univ (hM : IsHadamardManifold I M) (p : M) :
    IsNormalDomain I M p Set.univ where
  isOpen := isOpen_univ
  zero_mem := mem_univ 0
  starConvex := starConvex_univ 0
  subset_expDomain := fun v _ ↦ by
    have := hM.complete
    rw [expDomain_eq_univ_of_completeSpace p]
    exact mem_univ v
  injOn := (hM.bijective_riemannianExp p).injective.injOn
  isLocalDiffeomorphOn := fun ⟨v, _⟩ ↦ hM.isLocalDiffeomorph_riemannianExp p v

/-- Every pair of points `x, y : M` in a Hadamard manifold is joined by a unique minimizing
geodesic. -/
theorem IsHadamardManifold.hasUniqueMinGeodesic (hM : IsHadamardManifold I M) (x y : M) :
    HasUniqueMinGeodesic I x y := by
  have := hM.complete
  rw [hasUniqueMinGeodesic_def]
  obtain ⟨v, hv_exp, hv_norm⟩ :=
    exists_riemannianExp_eq_and_norm_eq_dist (expDomain_eq_univ_of_completeSpace (I := I) x) y
  exact ⟨v, ⟨hv_exp, hv_norm⟩, fun w ⟨hw_exp, _⟩ ↦
    (hM.bijective_riemannianExp x).injective (hw_exp.trans hv_exp.symm)⟩

/-- On a Hadamard manifold, `riemannianExp I M x (minGeodesicLog I x y) = y` for all `x, y`. -/
@[simp]
theorem IsHadamardManifold.riemannianExp_minGeodesicLog (hM : IsHadamardManifold I M) (x y : M) :
    riemannianExp I M x (minGeodesicLog I x y) = y :=
  PaperLib.Manifold.riemannianExp_minGeodesicLog (hM.hasUniqueMinGeodesic x y)

/-- On a Hadamard manifold, `minGeodesicLog I x (riemannianExp I M x v) = v` for all `x, v`. -/
@[simp]
theorem IsHadamardManifold.minGeodesicLog_riemannianExp
    (hM : IsHadamardManifold I M) (x : M) (v : TangentSpace I x) :
    minGeodesicLog I x (riemannianExp I M x v) = v :=
  (hM.bijective_riemannianExp x).injective (hM.riemannianExp_minGeodesicLog x _)

/-- **Non-expansiveness of the Riemannian logarithm on a Hadamard manifold**:
`‖minGeodesicLog I p x - minGeodesicLog I p y‖ ≤ dist x y`. -/
theorem IsHadamardManifold.norm_minGeodesicLog_sub_le_dist
    (hM : IsHadamardManifold I M) (p x y : M) :
    ‖minGeodesicLog I p x - minGeodesicLog I p y‖ ≤ dist x y := by
  have := hM.complete
  have hdom : expDomain I M p = Set.univ := expDomain_eq_univ_of_completeSpace p
  let Φ : Diffeomorph 𝓘(ℝ, TangentSpace I p) I (TangentSpace I p) M ∞ :=
    (hM.isLocalDiffeomorph_riemannianExp p).diffeomorphOfBijective
      (hM.bijective_riemannianExp p)
  have hΦ_coe : (Φ : TangentSpace I p → M) = riemannianExp I M p :=
    IsLocalDiffeomorph.coe_diffeomorphOfBijective _ _
  have hΦ_symm (z : M) : Φ.symm z = minGeodesicLog I p z := by
    apply (hM.bijective_riemannianExp p).injective
    have h1 : (Φ : TangentSpace I p → M) (Φ.symm z) = z := Φ.apply_symm_apply z
    rw [hΦ_coe] at h1
    exact h1.trans (hM.riemannianExp_minGeodesicLog p z).symm
  let w := minGeodesicLog I x y
  let γ : ℝ → M := maximalGeodesic I M x w
  have hγ_geo : IsGeodesicCurve I γ :=
    isGeodesicCurveOn_univ.mp (isGeodesicCurveOnFrom_maximalGeodesic_univ x w).isGeodesicCurveOn
  have hγ0 : γ 0 = x := maximalGeodesic_zero x w
  have hγ1 : γ 1 = y := by
    dsimp only [γ, w]
    rw [← riemannianExp_def, hM.riemannianExp_minGeodesicLog x y]
  have hvel0 : ‖curveVelocity I γ 0‖ = dist x y := by
    have hsq := inner_curveVelocity_maximalGeodesic_self (I := I) (p := x) (v := w)
      zero_mem_geodesicInterval
    have hnw : ‖curveVelocity I γ 0‖ = ‖w‖ :=
      (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
        (by simpa only [real_inner_self_eq_norm_sq] using hsq)
    exact hnw.trans (norm_minGeodesicLog (hM.hasUniqueMinGeodesic x y))
  let c : ℝ → TangentSpace I p := Φ.symm ∘ γ
  have hc_md : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, TangentSpace I p) ∞ c :=
    Φ.symm.contMDiff.comp hγ_geo.contMDiff_infty
  have hc_diff : Differentiable ℝ c :=
    (contMDiff_iff_contDiff.mp hc_md).differentiable (by simp)
  have hbound : ∀ t : ℝ, ‖deriv c t‖ ≤ dist x y := by
    intro t
    have hf_md : MDifferentiableAt 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (c t) :=
      (hM.isLocalDiffeomorph_riemannianExp p (c t)).mdifferentiableAt (by simp)
    have hcomp : riemannianExp I M p ∘ c = γ := by
      ext s
      have h1 : (Φ : TangentSpace I p → M) (Φ.symm (γ s)) = γ s := Φ.apply_symm_apply (γ s)
      rwa [hΦ_coe] at h1
    have hchain : curveVelocity I γ t =
        mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (c t) (deriv c t) := by
      have h1 := hf_md.curveVelocity_comp_mfderiv (hc_diff t).hasDerivAt
      rwa [hcomp] at h1
    calc ‖deriv c t‖
        ≤ ‖mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (c t) (deriv c t)‖ :=
          norm_le_norm_mfderiv_riemannianExp_of_sectionalCurvature_nonpos
            (v := c t) (hdom ▸ mem_univ _)
            (fun _ _ u z huz ↦ hM.sectionalCurvature_nonpos _ u z huz) _
      _ = ‖curveVelocity I γ t‖ :=
          (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
            (by
              have hpt : riemannianExp I M p (c t) = γ t := congrFun hcomp t
              rw [← hchain, hpt])
      _ = dist x y := (hγ_geo.norm_curveVelocity_eq t 0).trans hvel0
  have hmvi := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ ↦ (hc_diff t).hasDerivAt.hasDerivWithinAt) (fun t _ ↦ hbound t) (mem_univ 0)
    (mem_univ 1)
  simp only [c, Function.comp_apply, hγ0, hγ1, hΦ_symm, Real.norm_eq_abs, sub_zero, abs_one,
    mul_one] at hmvi
  rwa [norm_sub_rev] at hmvi

/-- Every Hadamard manifold is a $\mathrm{CAT}(0)$ metric space. -/
theorem IsHadamardManifold.toIsCATZeroSpace (hM : IsHadamardManifold I M) :
    TauCeti.IsCATZeroSpace M := by
  have := hM.complete
  have hgeo : TauCeti.IsGeodesicSpace M := by
    refine ⟨fun x y ↦ ⟨minGeodesic I x y, ?_, ?_, ?_⟩⟩
    · exact minGeodesic_zero x y
    · exact minGeodesic_one (hM.hasUniqueMinGeodesic x y)
    · intro s hs t ht
      have hmin : dist x (riemannianExp I M x (minGeodesicLog I x y)) = ‖minGeodesicLog I x y‖ := by
        rw [hM.riemannianExp_minGeodesicLog x y, norm_minGeodesicLog (hM.hasUniqueMinGeodesic x y)]
      simp only [minGeodesic_def, ← riemannianExp_smul]
      rw [dist_riemannianExp_smul_riemannianExp_smul hmin.ge hs ht,
        norm_minGeodesicLog (hM.hasUniqueMinGeodesic x y)]
  refine (TauCeti.isCATZeroSpace_iff_dist_sq_le).mpr ?_
  intro γ x y hγ z t ht
  set p := γ t
  set u := minGeodesicLog I p z
  set v := minGeodesicLog I p x
  set w := minGeodesicLog I p y
  have hu : ‖u‖ = dist p z := norm_minGeodesicLog (hM.hasUniqueMinGeodesic p z)
  have hv : ‖v‖ = dist p x := norm_minGeodesicLog (hM.hasUniqueMinGeodesic p x)
  have hw : ‖w‖ = dist p y := norm_minGeodesicLog (hM.hasUniqueMinGeodesic p y)
  have hpx : dist p x = t * dist x y := by
    simpa only [p, dist_comm] using hγ.dist_source_apply ht
  have hpy : dist p y = (1 - t) * dist x y := by
    simpa only [p] using hγ.dist_apply_target ht
  have huv : ‖u - v‖ ≤ dist z x := hM.norm_minGeodesicLog_sub_le_dist p z x
  have huw : ‖u - w‖ ≤ dist z y := hM.norm_minGeodesicLog_sub_le_dist p z y
  rcases ht.1.eq_or_lt with rfl | ht0
  · have hp_eq : p = x := hγ.source
    simp [hp_eq]
  rcases ht.2.eq_or_lt with rfl | ht1
  · have hp_eq : p = y := hγ.target
    simp [hp_eq]
  rcases eq_or_ne x y with hxy | hxy
  · subst hxy
    have hγt : γ t = x := Eq.symm (by simpa [dist_self] using hγ.dist_source_apply ht)
    simp only [p, hγt, dist_self]
    ring_nf
    exact le_rfl
  let ξ := minGeodesicLog I x y
  let a := minGeodesicLog I x p
  have hξ : ‖ξ‖ = dist x y := norm_minGeodesicLog (hM.hasUniqueMinGeodesic x y)
  have ha : ‖a‖ = t * dist x y :=
    (norm_minGeodesicLog (hM.hasUniqueMinGeodesic x p)).trans (by rw [dist_comm, hpx])
  have haξ_sub : ‖a - ξ‖ ≤ (1 - t) * dist x y :=
    (hM.norm_minGeodesicLog_sub_le_dist x p y).trans (by rw [hpy])
  have haξ_sq : ‖a - ξ‖ ^ 2 ≤ ((1 - t) * dist x y) ^ 2 :=
    sq_le_sq.mpr (by
      rw [abs_norm, abs_of_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) dist_nonneg)]
      exact haξ_sub)
  have haξ_cs : inner ℝ a ξ ≤ t * dist x y ^ 2 := by
    have h1 := real_inner_le_norm a ξ
    rw [ha, hξ] at h1
    linarith [show (t * dist x y) * dist x y = t * dist x y ^ 2 by ring]
  have haξ_exp : ‖a - ξ‖ ^ 2 = (t ^ 2 + 1) * dist x y ^ 2 - 2 * inner ℝ a ξ := by
    rw [norm_sub_sq_real, ha, hξ]
    ring
  have haξ_in : inner ℝ a ξ = t * dist x y ^ 2 := by
    have h1 : (t ^ 2 + 1) * dist x y ^ 2 - 2 * inner ℝ a ξ ≤ ((1 - t) * dist x y) ^ 2 :=
      haξ_exp ▸ haξ_sq
    have hsub := sub_le_iff_le_add'.mp h1
    have hid2 : 2 * (t * dist x y ^ 2) =
        (t ^ 2 + 1) * dist x y ^ 2 - ((1 - t) * dist x y) ^ 2 := by ring
    linarith
  have ha_tξ_sq : ‖a - t • ξ‖ ^ 2 = 0 := by
    simp only [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_of_nonneg ht.1]
    change ‖a‖ ^ 2 - 2 * (t * inner ℝ a ξ) + (t * ‖ξ‖) ^ 2 = 0
    rw [ha, hξ, haξ_in]; ring
  have ha_eq : a = t • ξ := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp ha_tξ_sq))
  have hp_exp : p = riemannianExp I M x (t • ξ) :=
    ha_eq ▸ (hM.riemannianExp_minGeodesicLog x p).symm
  let η : ℝ → M := maximalGeodesic I M x ξ
  have hη_from : IsGeodesicCurveOnFrom I η univ x ξ :=
    isGeodesicCurveOnFrom_maximalGeodesic_univ x ξ
  have hη_geo : IsGeodesicCurve I η := isGeodesicCurveOn_univ.mp hη_from.isGeodesicCurveOn
  have hη_eq : ∀ r : ℝ, η r = riemannianExp I M x (r • ξ) := fun r ↦
    (riemannianExp_smul x ξ r).symm
  have hη_vel0 : ‖curveVelocity I η 0‖ = dist x y := by
    have hsq := inner_curveVelocity_maximalGeodesic_self (I := I) (p := x) (v := ξ)
      zero_mem_geodesicInterval
    exact ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      (by simpa only [real_inner_self_eq_norm_sq] using hsq)).trans hξ
  have hex_w₀ : ∃ w₀ : TangentSpace I p, ‖w₀‖ = dist x y ∧
      ∀ r : ℝ, riemannianExp I M p (r • w₀) = riemannianExp I M x ((r + t) • ξ) := by
    let φ : ℝ → ℝ := fun r ↦ 1 * r + t
    let δ : ℝ → M := η ∘ φ
    have hδ_geo : IsGeodesicCurve I δ := hη_geo.comp_affine 1 t
    have hδ0 : δ 0 = p := by simp [δ, φ, hη_eq, hp_exp]
    have hw₀_norm : ‖curveVelocity I δ 0‖ = dist x y := by
      have h1 : HasDerivAt φ 1 0 := by
        convert (hasDerivAt_id (0 : ℝ)).add_const t using 1; ext r; simp [φ]
      have h2 : MDifferentiableAt 𝓘(ℝ, ℝ) I η (φ 0) :=
        hη_geo.contMDiff_infty.contMDiffAt.mdifferentiableAt (by simp)
      change ‖curveVelocity I (η ∘ φ) 0‖ = dist x y
      rw [curveVelocity_comp h1 h2, one_smul, hη_geo.norm_curveVelocity_eq (φ 0) 0, hη_vel0]
    have hδ_from : IsGeodesicCurveOnFrom I δ univ (δ 0) (curveVelocity I δ 0) :=
      ⟨isGeodesicCurveOn_univ.mpr hδ_geo, mem_univ 0, by rw [curveVelocityWithin_univ]⟩
    have hexp_δ (r : ℝ) : riemannianExp I M (δ 0) (r • curveVelocity I δ 0) =
        riemannianExp I M x ((r + t) • ξ) := by
      rw [riemannianExp_smul, hδ_from.eq_maximalGeodesic_of_univ r]; simp [δ, φ, hη_eq]
    rw [← hδ0]; exact ⟨curveVelocity I δ 0, hw₀_norm, hexp_δ⟩
  obtain ⟨w₀, hw₀_norm, hexp_w₀⟩ := hex_w₀
  have hv_eq : v = (-t) • w₀ := by
    refine minGeodesicLog_eq_of_exp_and_norm (hM.hasUniqueMinGeodesic p x) ?_ ?_
    · rw [hexp_w₀ (-t), neg_add_cancel, zero_smul, riemannianExp_zero]
    · rw [norm_smul, Real.norm_of_nonpos (neg_nonpos.mpr ht.1), neg_neg, hw₀_norm, hpx]
  have hw_eq : w = (1 - t) • w₀ := by
    refine minGeodesicLog_eq_of_exp_and_norm (hM.hasUniqueMinGeodesic p y) ?_ ?_
    · rw [hexp_w₀ (1 - t), sub_add_cancel, one_smul]; exact hM.riemannianExp_minGeodesicLog x y
    · rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht.2), hw₀_norm, hpy]
  have hcomb : (1 - t) • v + t • w = 0 := by
    rw [hv_eq, hw_eq, smul_smul, smul_smul, ← add_smul]; convert zero_smul ℝ w₀; ring
  have hvw_eq : ‖v - w‖ ^ 2 = dist x y ^ 2 := by
    rw [hv_eq, hw_eq, ← sub_smul, norm_smul, Real.norm_of_nonpos (by linarith), hw₀_norm]; ring
  have hid :
      (1 - t) * ‖u - v‖ ^ 2 + t * ‖u - w‖ ^ 2 - t * (1 - t) * ‖v - w‖ ^ 2 =
        ‖u - ((1 - t) • v + t • w)‖ ^ 2 := by
    simp only [norm_sub_sq_real, norm_add_sq_real, inner_add_right,
      inner_smul_right, inner_smul_left, real_inner_comm v u, real_inner_comm w u,
      real_inner_comm w v, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht.2),
      Real.norm_of_nonneg ht.1, RCLike.conj_to_real]
    ring
  have hsq_uv : ‖u - v‖ ^ 2 ≤ dist z x ^ 2 :=
    sq_le_sq.mpr (by rw [abs_norm, abs_of_nonneg dist_nonneg]; exact huv)
  have hsq_uw : ‖u - w‖ ^ 2 ≤ dist z y ^ 2 :=
    sq_le_sq.mpr (by rw [abs_norm, abs_of_nonneg dist_nonneg]; exact huw)
  have hlin :
      (1 - t) * ‖u - v‖ ^ 2 + t * ‖u - w‖ ^ 2 - t * (1 - t) * ‖v - w‖ ^ 2 ≤
        (1 - t) * dist z x ^ 2 + t * dist z y ^ 2 - t * (1 - t) * dist x y ^ 2 := by
    rw [hvw_eq]
    have h1 := mul_le_mul_of_nonneg_left hsq_uv (sub_nonneg.mpr ht.2)
    have h2 := mul_le_mul_of_nonneg_left hsq_uw ht.1
    linarith
  rw [hcomb, sub_zero, hu, dist_comm p z] at hid; linarith

/-- **Hadamard cosine comparison inequality**:
`dist p x ^ 2 + dist p y ^ 2 - 2 * inner ℝ (minGeodesicLog I p x) (minGeodesicLog I p y)` is at
most `dist x y ^ 2`. -/
theorem IsHadamardManifold.dist_sq_ge_add_sub_two_inner_minGeodesicLog
    (hM : IsHadamardManifold I M) (p x y : M) :
    dist p x ^ 2 + dist p y ^ 2 -
      2 * inner ℝ (minGeodesicLog I p x) (minGeodesicLog I p y) ≤ dist x y ^ 2 := by
  have h : ‖minGeodesicLog I p x - minGeodesicLog I p y‖ ^ 2 ≤ dist x y ^ 2 :=
    sq_le_sq.mpr (by
      rw [abs_norm, abs_of_nonneg dist_nonneg]
      exact hM.norm_minGeodesicLog_sub_le_dist p x y)
  rw [norm_sub_sq_real, norm_minGeodesicLog (hM.hasUniqueMinGeodesic p x),
    norm_minGeodesicLog (hM.hasUniqueMinGeodesic p y)] at h
  change dist p x ^ 2 + dist p y ^ 2 -
    2 * ⟪minGeodesicLog I p x, minGeodesicLog I p y⟫_ℝ ≤ dist x y ^ 2
  linarith

/-- On a Hadamard manifold, the squared distance function `z ↦ dist z p ^ 2` is convex along
every constant-speed minimizing geodesic segment. -/
theorem IsHadamardManifold.geodesicallyConvex_dist_sq
    (hM : IsHadamardManifold I M) (p : M) {γ : ℝ → M} {x y : M}
    (hγ : TauCeti.IsGeodesicSegment γ x y) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    dist (γ t) p ^ 2 ≤ (1 - t) * dist x p ^ 2 + t * dist y p ^ 2 := by
  let _ := hM.toIsCATZeroSpace
  have h := hγ.dist_sq_le p ht
  rw [dist_comm p (γ t), dist_comm p x, dist_comm p y] at h
  have hsub : 0 ≤ t * (1 - t) * dist x y ^ 2 :=
    mul_nonneg (mul_nonneg ht.1 (sub_nonneg.mpr ht.2)) (sq_nonneg _)
  linarith

end CartanHadamard

/-! ### 3. Geodesic rays, scaled Busemann functions, and three-point bound -/

section BusemannDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [MetricSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- The unit-speed geodesic ray `t ↦ riemannianExp I M p (t • (‖v‖⁻¹ • v))` emitted from `p` in
the direction of `v`. -/
@[expose] def geodesicRay (p : M) (v : TangentSpace I p) (t : ℝ) : M :=
  riemannianExp I M p (t • (‖v‖⁻¹ • v))

/-- Definitional unfolding identity for `geodesicRay`. -/
theorem geodesicRay_def (p : M) (v : TangentSpace I p) (t : ℝ) :
    geodesicRay I p v t = riemannianExp I M p (t • (‖v‖⁻¹ • v)) :=
  rfl

/-- The **scaled Busemann function** `scaledBusemann I y v x = ‖v‖ * b_{γ_{-v}}(x)` anchored at
`y` with tangent covector direction `v` (vanishing when `v = 0`). -/
@[expose] def scaledBusemann (y : M) (v : TangentSpace I y) (x : M) : ℝ := by
  classical
  exact if v = 0 then 0 else ‖v‖ * Metric.busemannRay (geodesicRay I y (-v)) x

/-- Definitional unfolding identity for `scaledBusemann`. -/
theorem scaledBusemann_def (y : M) (v : TangentSpace I y) (x : M) :
    scaledBusemann I y v x =
      @ite ℝ (v = 0) (Classical.propDecidable _) 0
        (‖v‖ * Metric.busemannRay (geodesicRay I y (-v)) x) :=
  rfl

/-- At `v = 0`, the scaled Busemann function vanishes identically. -/
@[simp]
theorem scaledBusemann_zero (y : M) (x : M) :
    scaledBusemann I y 0 x = 0 := by
  classical
  rw [scaledBusemann_def]
  exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h

/-- Positive homogeneity of `scaledBusemann` in the tangent vector `v` for `0 ≤ c`. -/
theorem scaledBusemann_smul_of_nonneg (y : M) (v : TangentSpace I y)
    {c : ℝ} (hc : 0 ≤ c) (x : M) :
    scaledBusemann I y (c • v) x = c * scaledBusemann I y v x := by
  classical
  rcases hc.eq_or_lt with rfl | hcpos
  · simp
  by_cases hv : v = 0
  · simp [hv]
  have hcv : c • v ≠ 0 := smul_ne_zero hcpos.ne' hv
  have hray : geodesicRay I y (-(c • v)) = geodesicRay I y (-v) := by
    ext t
    simp only [geodesicRay_def, norm_neg, norm_smul, Real.norm_of_nonneg hcpos.le, mul_inv,
      smul_neg]
    congr 2
    have hsc : t * (c⁻¹ * ‖v‖⁻¹) * c = t * ‖v‖⁻¹ := by field_simp [hcpos.ne']
    rw [smul_smul, smul_smul, hsc, mul_smul]
  rw [scaledBusemann_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hcv),
    scaledBusemann_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hv), hray,
    norm_smul, Real.norm_of_nonneg hcpos.le, mul_assoc]

end BusemannDefs

section BusemannHadamard

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

/-- On a Hadamard manifold, `geodesicRay I p v` is an isometric ray whenever `v ≠ 0`. -/
theorem isIsometricRay_geodesicRay (hM : IsHadamardManifold I M)
    {p : M} {v : TangentSpace I p} (hv : v ≠ 0) :
    Metric.IsIsometricRay (geodesicRay I p v) := by
  rw [Metric.isIsometricRay_iff]
  intro s hs t ht
  let u := ‖v‖⁻¹ • v
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  let R := max s t + 1
  have hR : 0 < R := by positivity
  have hmin : dist p (riemannianExp I M p (R • u)) = ‖R • u‖ := by
    rw [← norm_minGeodesicLog (hM.hasUniqueMinGeodesic p _), hM.minGeodesicLog_riemannianExp]
  have hsI : s ∈ Icc 0 R := ⟨hs, (le_max_left s t).trans (by linarith)⟩
  have htI : t ∈ Icc 0 R := ⟨ht, (le_max_right s t).trans (by linarith)⟩
  simp only [geodesicRay_def]
  rw [dist_riemannianExp_smul_riemannianExp_smul_of_mem_Icc hmin hsI htI, hu, mul_one]

/-- Calibration of `scaledBusemann I y v` along the positive ray `s ↦ riemannianExp I M y
(s • (‖v‖⁻¹ • v))` for `0 ≤ s` and `v ≠ 0`. -/
theorem scaledBusemann_riemannianExp_unit (hM : IsHadamardManifold I M) (y : M)
    {v : TangentSpace I y} (hv : v ≠ 0) {s : ℝ} (hs : 0 ≤ s) :
    scaledBusemann I y v (riemannianExp I M y (s • (‖v‖⁻¹ • v))) = s * ‖v‖ := by
  classical
  have := hM.complete
  let u := ‖v‖⁻¹ • v
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  let x := riemannianExp I M y (s • u)
  let η : ℝ → M := maximalGeodesic I M y u
  have hη_from : IsGeodesicCurveOnFrom I η univ y u :=
    isGeodesicCurveOnFrom_maximalGeodesic_univ y u
  have hη_geo : IsGeodesicCurve I η := isGeodesicCurveOn_univ.mp hη_from.isGeodesicCurveOn
  have hη_eq : ∀ r : ℝ, η r = riemannianExp I M y (r • u) := fun r ↦
    (riemannianExp_smul y u r).symm
  have hη_vel0 : ‖curveVelocity I η 0‖ = 1 := by
    have hsq := inner_curveVelocity_maximalGeodesic_self (I := I) (p := y) (v := u)
      zero_mem_geodesicInterval
    have hnu : ‖curveVelocity I η 0‖ = ‖u‖ :=
      (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
        (by simpa only [real_inner_self_eq_norm_sq] using hsq)
    exact hnu.trans hu
  have hray_neg : ∀ t : ℝ, geodesicRay I y (-v) t = η (-t) := fun t ↦ by
    rw [geodesicRay_def, hη_eq]
    congr 1
    simp only [u, norm_neg, smul_neg, neg_smul]
  have hdist_ray : ∀ t : ℝ, 0 ≤ t → dist x (geodesicRay I y (-v) t) - t = s := by
    intro t ht
    rw [hray_neg, dist_comm]
    let φ : ℝ → ℝ := fun r ↦ 1 * r + -t
    let δ : ℝ → M := η ∘ φ
    have hδ_geo : IsGeodesicCurve I δ := hη_geo.comp_affine 1 (-t)
    let w_t := curveVelocity I δ 0
    have hw_t_norm : ‖w_t‖ = 1 := by
      have h1 : HasDerivAt φ 1 0 := by
        convert (hasDerivAt_id (0 : ℝ)).add_const (-t) using 1
        ext r
        simp [φ]
      have h2 : MDifferentiableAt 𝓘(ℝ, ℝ) I η (φ 0) :=
        hη_geo.contMDiff_infty.contMDiffAt.mdifferentiableAt (by simp)
      change ‖curveVelocity I (η ∘ φ) 0‖ = 1
      rw [curveVelocity_comp h1 h2, one_smul,
        hη_geo.norm_curveVelocity_eq (φ 0) 0, hη_vel0]
    have hφ0 : φ 0 = -t := by simp [φ]
    have hδ0 : δ 0 = η (-t) := by simp [δ, hφ0]
    have hδ_from : IsGeodesicCurveOnFrom I δ univ (δ 0) w_t :=
      ⟨isGeodesicCurveOn_univ.mpr hδ_geo, mem_univ 0, by rw [curveVelocityWithin_univ]⟩
    have hexp_st : riemannianExp I M (δ 0) ((s + t) • w_t) = x := by
      rw [riemannianExp_smul, hδ_from.eq_maximalGeodesic_of_univ (s + t)]
      simp only [δ, φ, Function.comp_apply, one_mul, add_neg_cancel_right, x, hη_eq]
    have hlog_st : minGeodesicLog I (δ 0) x = (s + t) • w_t := by
      rw [← hexp_st, hM.minGeodesicLog_riemannianExp]
    have hdist_st : dist (δ 0) x = s + t := by
      rw [← norm_minGeodesicLog (hM.hasUniqueMinGeodesic (δ 0) x), hlog_st, norm_smul,
        Real.norm_of_nonneg (by linarith), hw_t_norm, mul_one]
    rw [hδ0] at hdist_st
    linarith
  have hbus : Metric.busemannRay (geodesicRay I y (-v)) x = s := by
    refine tendsto_nhds_unique
      (Metric.tendsto_dist_sub_busemannRay (isIsometricRay_geodesicRay hM (neg_ne_zero.mpr hv)) x)
      (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact (hdist_ray t ht).symm
  rw [scaledBusemann_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hv)]
  change ‖v‖ * Metric.busemannRay (geodesicRay I y (-v)) x = s * ‖v‖
  rw [hbus, mul_comm]

/-- Upper bound on the Busemann function along the reversed ray `geodesicRay I y (-v)` at any
nonnegative time `s ≥ 0`. -/
theorem busemannRay_geodesicRay_le_dist_sub (hM : IsHadamardManifold I M) (y : M)
    {v : TangentSpace I y} (hv : v ≠ 0) {s : ℝ} (hs : 0 ≤ s) (x : M) :
    Metric.busemannRay (geodesicRay I y (-v)) x ≤ dist x (geodesicRay I y (-v) s) - s :=
  Metric.busemannRay_le_dist_sub (isIsometricRay_geodesicRay hM (neg_ne_zero.mpr hv)) x hs

end BusemannHadamard

end RiemannianGeometry

/-! ### 4. Stewart's inequality in CAT(0) spaces -/

namespace TauCeti.IsCATZeroSpace

/-- **Stewart's inequality in a $\mathrm{CAT}(0)$ pseudometric space**: along any constant-speed
minimizing geodesic segment $\gamma$ from $b$ to $c$ passing through $p = \gamma(t)$
($t \in [0, 1]$),
$(d(p, a)^2 + d(p, b)\, d(p, c))\, d(b, c) \le d(a, b)^2\, d(p, c) + d(a, c)^2\, d(p, b)$. -/
theorem stewart_ineq {X : Type*} [PseudoMetricSpace X] [IsCATZeroSpace X]
    {a b c p : X} {γ : ℝ → X} (hγ : IsGeodesicSegment γ b c)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (hp : γ t = p) :
    (dist p a ^ 2 + dist p b * dist p c) * dist b c ≤
      dist a b ^ 2 * dist p c + dist a c ^ 2 * dist p b := by
  have hcat := hγ.dist_sq_le a ht
  rw [hp, dist_comm a p] at hcat
  have hpb : dist p b = t * dist b c := by
    rw [← hp, dist_comm]; exact hγ.dist_source_apply ht
  have hpc : dist p c = (1 - t) * dist b c := by
    rw [← hp]; exact hγ.dist_apply_target ht
  have hmul := mul_le_mul_of_nonneg_right hcat (dist_nonneg (x := b) (y := c))
  calc (dist p a ^ 2 + dist p b * dist p c) * dist b c
      = dist p a ^ 2 * dist b c + (t * dist b c) * ((1 - t) * dist b c) * dist b c := by
        rw [hpb, hpc]; ring
    _ ≤ ((1 - t) * dist a b ^ 2 + t * dist a c ^ 2 - t * (1 - t) * dist b c ^ 2) * dist b c +
          (t * dist b c) * ((1 - t) * dist b c) * dist b c :=
        add_le_add_left hmul _
    _ = dist a b ^ 2 * ((1 - t) * dist b c) + dist a c ^ 2 * (t * dist b c) := by ring
    _ = dist a b ^ 2 * dist p c + dist a c ^ 2 * dist p b := by rw [hpb, hpc]

end TauCeti.IsCATZeroSpace

namespace RiemannianGeometry

section ThreePoint

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

/-- **Three-point Busemann comparison inequality on a Hadamard manifold**:
`dist p x ^ 2 ≤ dist p y ^ 2 + dist x y ^ 2 + 2 * scaledBusemann I y (-minGeodesicLog I y p) x`. -/
theorem IsHadamardManifold.dist_sq_le_add_two_scaledBusemann
    (hM : IsHadamardManifold I M) (x y p : M) :
    dist p x ^ 2 ≤
      dist p y ^ 2 + dist x y ^ 2 + 2 * scaledBusemann I y (-minGeodesicLog I y p) x := by
  classical
  rcases eq_or_ne p y with hpy | hpy
  · subst hpy
    simp [dist_self, dist_comm]
  let v := -minGeodesicLog I y p
  let L : ℝ := dist p y
  have hL_pos : 0 < L := dist_pos.mpr hpy
  have hv_norm : ‖v‖ = L := by
    rw [norm_neg, norm_minGeodesicLog (hM.hasUniqueMinGeodesic y p), dist_comm]
  have hv : v ≠ 0 := norm_ne_zero_iff.mp (hv_norm.symm ▸ hL_pos).ne'
  have hlog_ne : minGeodesicLog I y p ≠ 0 := by
    intro h0
    apply hv
    simp [v, h0]
  have hray_L : geodesicRay I y (-v) L = p := by
    rw [← hv_norm]
    simp only [geodesicRay_def, neg_neg, v, norm_neg]
    rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hlog_ne),
      one_smul, hM.riemannianExp_minGeodesicLog y p]
  have hray_0 : geodesicRay I y (-v) 0 = y := by
    simp only [geodesicRay_def, zero_smul, riemannianExp_zero]
  let b : ℝ := Metric.busemannRay (geodesicRay I y (-v)) x
  let g : ℝ → ℝ := fun t ↦ dist x (geodesicRay I y (-v) t) - t
  have hiso := isIsometricRay_geodesicRay hM (neg_ne_zero.mpr hv)
  have hg_lim : Tendsto g atTop (𝓝 b) := Metric.tendsto_dist_sub_busemannRay hiso x
  have hinv_lim : Tendsto (fun t : ℝ ↦ t⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hrhs_lim :
      Tendsto (fun t : ℝ ↦ dist x y ^ 2 * (1 - L * t⁻¹) + L * (g t * (2 + g t * t⁻¹) + L))
        atTop (𝓝 (dist x y ^ 2 * (1 - L * 0) + L * (b * (2 + b * 0) + L))) :=
    (tendsto_const_nhds.mul (tendsto_const_nhds.sub (tendsto_const_nhds.mul hinv_lim))).add
      (tendsto_const_nhds.mul
        ((hg_lim.mul (tendsto_const_nhds.add (hg_lim.mul hinv_lim))).add tendsto_const_nhds))
  have hev : ∀ᶠ t : ℝ in atTop,
      dist p x ^ 2 ≤ dist x y ^ 2 * (1 - L * t⁻¹) + L * (g t * (2 + g t * t⁻¹) + L) := by
    filter_upwards [eventually_gt_atTop L] with t ht
    have ht_pos : 0 < t := hL_pos.trans ht
    have hdy_t : dist y (geodesicRay I y (-v) t) = t :=
      calc dist y (geodesicRay I y (-v) t)
          = dist (geodesicRay I y (-v) 0) (geodesicRay I y (-v) t) := by rw [hray_0]
        _ = t := (Metric.isIsometricRay_iff.mp hiso le_rfl ht_pos.le).trans
            (by rw [zero_sub, abs_neg, abs_of_pos ht_pos])
    let σ : ℝ → M := fun s ↦ geodesicRay I y (-v) (s * t)
    have hσ : TauCeti.IsGeodesicSegment σ y (geodesicRay I y (-v) t) := by
      refine TauCeti.isGeodesicSegment_of_dist_le (by simp [σ, hray_0]) (by simp [σ]) ?_
      intro s₁ hs₁ s₂ hs₂ hs12
      dsimp only [σ]
      rw [Metric.isIsometricRay_iff.mp hiso (mul_nonneg hs₁.1 ht_pos.le)
        (mul_nonneg hs₂.1 ht_pos.le), abs_sub_comm,
        abs_of_nonneg (sub_nonneg.mpr (mul_le_mul_of_nonneg_right hs12 ht_pos.le)), hdy_t]
      ring_nf
      exact le_rfl
    have hs₀ : L / t ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg hL_pos.le ht_pos.le, (div_le_one ht_pos).mpr ht.le⟩
    have hσ_s₀ : σ (L / t) = p := by
      dsimp only [σ]
      rw [div_mul_cancel₀ _ ht_pos.ne', hray_L]
    have hstew :
        (dist p x ^ 2 + dist p y * dist p (geodesicRay I y (-v) t)) *
          dist y (geodesicRay I y (-v) t) ≤
        dist x y ^ 2 * dist p (geodesicRay I y (-v) t) +
          dist x (geodesicRay I y (-v) t) ^ 2 * dist p y := by
      let _ := hM.toIsCATZeroSpace
      exact TauCeti.IsCATZeroSpace.stewart_ineq hσ hs₀ hσ_s₀
    have hdp_t : dist p (geodesicRay I y (-v) t) = t - L := by
      rw [← hray_L]
      exact (Metric.isIsometricRay_iff.mp hiso hL_pos.le ht_pos.le).trans
        (by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ht.le)])
    have hdpy : dist p y = L := rfl
    rw [hdy_t, hdp_t, hdpy] at hstew
    have hdiv := div_le_div_of_nonneg_right hstew ht_pos.le
    rw [mul_div_cancel_right₀ _ ht_pos.ne'] at hdiv
    have hdx_t : dist x (geodesicRay I y (-v) t) = g t + t := sub_add_cancel _ t |>.symm
    have halg :
        (dist x y ^ 2 * (t - L) + dist x (geodesicRay I y (-v) t) ^ 2 * L) / t - L * (t - L) =
        dist x y ^ 2 * (1 - L * t⁻¹) + L * (g t * (2 + g t * t⁻¹) + L) := by
      rw [hdx_t]
      field_simp [ht_pos.ne']
      ring
    linarith
  have hlim_le := ge_of_tendsto hrhs_lim hev
  have hscaled : scaledBusemann I y v x = L * b := by
    rw [scaledBusemann_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hv), hv_norm]
  change dist p x ^ 2 ≤ L ^ 2 + dist x y ^ 2 + 2 * scaledBusemann I y v x
  rw [hscaled]
  linarith [show dist x y ^ 2 * (1 - L * 0) + L * (b * (2 + b * 0) + L) =
    L ^ 2 + dist x y ^ 2 + 2 * (L * b) by ring]

end ThreePoint

end RiemannianGeometry
