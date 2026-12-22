/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.ComparisonFunction
public import PaperLib.Geometry.Riemannian.IsometricEmbedding
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Gauss.Distance
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Radius
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Prod
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace

import TauCeti.Geometry.Manifold.Riemannian.Jacobi.Exponential.Metric.Basic
import TauCeti.Geometry.Manifold.Riemannian.Jacobi.Exponential.Metric.Jets

/-!
# Geodesic Spheres and Product Sphere-Euclidean Embeddings in Constant Curvature

Geodesic spheres inside normal balls of constant-curvature Riemannian manifolds, their induced
round metrics of radius `curvatureSine b r'`, constant sectional curvature
`geodesicSphereSectionalCurvature b r'`, and product sphere-Euclidean isometric embeddings.

## Main declarations
* `TauCeti.geodesicSphereMap`, `TauCeti.geodesicSphereMap_def`, `TauCeti.geodesicSphereMap_apply`:
  geodesic-sphere parametrization `q ↦ exp_p (r' • e q)`.
* `TauCeti.isIsometricEmbedding_geodesicSphereMap`, `TauCeti.range_geodesicSphereMap_eq`,
  `TauCeti.dist_geodesicSphereMap_eq`, `TauCeti.geodesicSphereMap_mem_ball`,
  `TauCeti.hasConstantSectionalCurvature_geodesicSphere`:
  induced round metric of radius `curvatureSine b r'` and constant sectional curvature
  `geodesicSphereSectionalCurvature b r' = C_b(r')^2 + b`.
* `TauCeti.isIsometricEmbedding_geodesicSphereMap_prod_euclideanSpace`,
  `TauCeti.geodesicSphereMap_prod_mem_ball_prod_univ`,
  `TauCeti.sectionalCurvature_geodesicSphere_prod_euclideanSpace_le`,
  `TauCeti.sectionalCurvature_geodesicSphere_prod_euclideanSpace_sphere_eq`,
  `TauCeti.sectionalCurvature_geodesicSphere_prod_euclideanSpace_mixed_eq_zero`:
  sphere-cylinder isometric embeddings and their sectional curvature profile.
-/

public section

open scoped ContDiff InnerProductSpace Manifold Matrix TauCeti Topology
open Bundle CovariantDerivative Function Metric Set
open PaperLib.Geometry.Riemannian

noncomputable section

namespace TauCeti

/-! ### 1. Geodesic spheres in constant curvature -/

section GeodesicSphere

section GeodesicSphereBasic

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] (J : ModelWithCorners ℝ F G)
  (N : Type*) [TopologicalSpace N] [ChartedSpace G N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)] [IsManifold J ∞ N]
  [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)]

/-- Parametrization `q ↦ exp_p (r' • e q)` of the geodesic sphere of radius `r'` centered at `p`
via a linear isometry equivalence `e : ℝ^(d + 1) ≃ₗᵢ T_p N`. -/
def geodesicSphereMap {d : ℕ} (p : N)
    (e : EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] TangentSpace J p) (r' : ℝ)
    (q : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) : N :=
  Manifold.riemannianExp J N p (r' • e (q : EuclideanSpace ℝ (Fin (d + 1))))

/-- Definitional formula for `geodesicSphereMap`. -/
theorem geodesicSphereMap_def {d : ℕ} (p : N)
    (e : EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] TangentSpace J p) (r' : ℝ) :
    geodesicSphereMap J N p e r' =
      fun q : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ↦
        Manifold.riemannianExp J N p (r' • e (q : EuclideanSpace ℝ (Fin (d + 1)))) := by
  rfl

/-- Evaluation formula for `geodesicSphereMap`. -/
@[simp, grind =]
theorem geodesicSphereMap_apply {d : ℕ} (p : N)
    (e : EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] TangentSpace J p) (r' : ℝ)
    (q : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    geodesicSphereMap J N p e r' q =
      Manifold.riemannianExp J N p (r' • e (q : EuclideanSpace ℝ (Fin (d + 1)))) := by
  rfl

/-- The range of `geodesicSphereMap J N p e r'` for `0 < r'` is the geodesic sphere
`exp_p '' sphere 0 r'`. -/
theorem range_geodesicSphereMap_eq {d : ℕ} (p : N)
    (e : EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] TangentSpace J p) {r' : ℝ} (hr' : 0 < r') :
    Set.range (geodesicSphereMap J N p e r') =
      Manifold.riemannianExp J N p '' Metric.sphere (0 : TangentSpace J p) r' := by
  ext y
  constructor
  · rintro ⟨q, rfl⟩
    refine ⟨r' • e (q : EuclideanSpace ℝ (Fin (d + 1))), ?_, rfl⟩
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg hr'.le, e.norm_map,
      mem_sphere_zero_iff_norm.mp q.property, mul_one]
  · rintro ⟨v, hv, rfl⟩
    have hvnorm : ‖v‖ = r' := mem_sphere_zero_iff_norm.mp hv
    let u : EuclideanSpace ℝ (Fin (d + 1)) := r'⁻¹ • e.symm v
    have hu : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr'.le),
        e.symm.norm_map, hvnorm, inv_mul_cancel₀ hr'.ne']
    refine ⟨⟨u, hu⟩, ?_⟩
    simp only [geodesicSphereMap_apply, u, map_smul, LinearIsometryEquiv.apply_symm_apply,
      smul_smul, mul_inv_cancel₀ hr'.ne', one_smul]

/-- **Geodesic sphere isometric embedding in constant curvature.**
In a constant-curvature `b` Riemannian manifold `(N, g)` of dimension `d + 1`, the geodesic sphere
parametrization `q ↦ exp_p (r' • e q)` inside a normal ball `ball 0 r` (`0 < r' < r`,
`InRadialComparisonDomain b r'`) is a `C^∞` isometric embedding of the round sphere
`S^d(curvatureSine b r')` into `N`. -/
theorem isIsometricEmbedding_geodesicSphereMap [J.Boundaryless] [T2Space N] {d : ℕ} {b r r' : ℝ}
    {p : N} (e : EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] TangentSpace J p)
    (hK : (leviCivitaConnection J N).HasConstantSectionalCurvature
      (isMetricCompatible_leviCivitaConnection J) b)
    (hU : Manifold.IsNormalDomain J N p (Metric.ball 0 r)) (hrr' : r' < r)
    (hdom : InRadialComparisonDomain b r') :
    let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (d + 1))) = d + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    let _ : RiemannianBundle
        (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ↦ TangentSpace (𝓡 d) x) :=
      ⟨(sphereRoundMetricOfRadius (curvatureSine b r') hdom.curvatureSine_pos).toRiemannianMetric⟩
    IsIsometricEmbedding (𝓡 d) J ∞ (geodesicSphereMap J N p e r') := by
  intro _ _
  have hr' : 0 < r' := hdom.pos
  let L : EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] TangentSpace J p :=
    r' • e.toContinuousLinearEquiv.toContinuousLinearMap
  have hL_sphere : ContMDiff (𝓡 d) 𝓘(ℝ, TangentSpace J p) ∞
      (fun q : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ↦
        L (q : EuclideanSpace ℝ (Fin (d + 1)))) :=
    L.contDiff.contMDiff.comp (contMDiff_coe_sphere.of_le le_top)
  have hmem_ball (q : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
      L (q : EuclideanSpace ℝ (Fin (d + 1))) ∈ Metric.ball (0 : TangentSpace J p) r := by
    rw [mem_ball_zero_iff]
    change ‖r' • e (q : EuclideanSpace ℝ (Fin (d + 1)))‖ < r
    rw [norm_smul, Real.norm_of_nonneg hr'.le, e.norm_map,
      mem_sphere_zero_iff_norm.mp q.property, mul_one]
    exact hrr'
  have hmem_exp (q : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
      L (q : EuclideanSpace ℝ (Fin (d + 1))) ∈ Manifold.expDomain J N p :=
    hU.subset_expDomain (hmem_ball q)
  have hcmd : ContMDiff (𝓡 d) J ∞ (geodesicSphereMap J N p e r') := fun q ↦
    ((Manifold.contMDiffOn_riemannianExp (I := J) (M := N) p _ (hmem_exp q)).contMDiffAt
      ((Manifold.isOpen_expDomain (I := J) (M := N) p).mem_nhds (hmem_exp q))).comp q (hL_sphere q)
  have hinj : Injective (geodesicSphereMap J N p e r') := fun q₁ q₂ hq ↦
    Subtype.ext (e.injective (smul_right_injective (TangentSpace J p) hr'.ne'
      (hU.injOn (hmem_ball q₁) (hmem_ball q₂) hq)))
  have hinner : ∀ (q : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)
      (v w : TangentSpace (𝓡 d) q),
      inner ℝ (mfderiv (𝓡 d) J (geodesicSphereMap J N p e r') q v)
        (mfderiv (𝓡 d) J (geodesicSphereMap J N p e r') q w) = inner ℝ v w := by
    intro q v w
    set x : TangentSpace J p := L (q : EuclideanSpace ℝ (Fin (d + 1)))
    have hxnorm : ‖x‖ = r' := by
      change ‖r' • e (q : EuclideanSpace ℝ (Fin (d + 1)))‖ = r'
      rw [norm_smul, Real.norm_of_nonneg hr'.le, e.norm_map,
        mem_sphere_zero_iff_norm.mp q.property, mul_one]
    have hexp_diff :
        MDifferentiableAt 𝓘(ℝ, TangentSpace J p) J (Manifold.riemannianExp J N p) x :=
      ((Manifold.contMDiffOn_riemannianExp (I := J) (M := N) p _ (hmem_exp q)).contMDiffAt
        ((Manifold.isOpen_expDomain (I := J) (M := N) p).mem_nhds (hmem_exp q))).mdifferentiableAt
          (by simp)
    have hL_diff : MDifferentiableAt (𝓡 d) 𝓘(ℝ, TangentSpace J p)
        (fun y : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ↦
          L (y : EuclideanSpace ℝ (Fin (d + 1)))) q :=
      (hL_sphere q).mdifferentiableAt (by simp)
    have hLu (u : TangentSpace (𝓡 d) q) :
        mfderiv (𝓡 d) 𝓘(ℝ, TangentSpace J p)
            (fun y : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ↦
              L (y : EuclideanSpace ℝ (Fin (d + 1)))) q u =
          L (mvfderiv (𝓡 d) ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 →
            EuclideanSpace ℝ (Fin (d + 1))) q u) := by
      have hι : MDifferentiableAt (𝓡 d) 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1)))
          ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 →
            EuclideanSpace ℝ (Fin (d + 1))) q :=
        (contMDiff_coe_sphere (m := 1) q).mdifferentiableAt one_ne_zero
      have h1 := mfderiv_comp_apply (I := 𝓡 d) (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1))))
        (I'' := 𝓘(ℝ, TangentSpace J p)) q L.mdifferentiableAt hι u
      rw [L.mfderiv_eq] at h1
      exact h1.trans (congrArg L
        ((mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply _ q u).trans
          (NormedSpace.fromTangentSpace_apply _ _)).symm)
    have hcomp_v (u : TangentSpace (𝓡 d) q) :
        mfderiv (𝓡 d) J (geodesicSphereMap J N p e r') q u =
          mfderiv 𝓘(ℝ, TangentSpace J p) J (Manifold.riemannianExp J N p) x
            (L (mvfderiv (𝓡 d) ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 →
              EuclideanSpace ℝ (Fin (d + 1))) q u)) := by
      change mfderiv (𝓡 d) J (Manifold.riemannianExp J N p ∘
          (fun y : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ↦
            L (y : EuclideanSpace ℝ (Fin (d + 1))))) q u = _
      rw [mfderiv_comp_apply q hexp_diff hL_diff u, hLu u]
    have horth (u : TangentSpace (𝓡 d) q) :
        ⟪(L (mvfderiv (𝓡 d) ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 →
          EuclideanSpace ℝ (Fin (d + 1))) q u) : TangentSpace J p), x⟫_ℝ = 0 := by
      change ⟪r' • e (mvfderiv (𝓡 d) ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 →
        EuclideanSpace ℝ (Fin (d + 1))) q u), r' • e (q : EuclideanSpace ℝ (Fin (d + 1)))⟫_ℝ = 0
      rw [real_inner_smul_left, real_inner_smul_right, e.inner_map_map, real_inner_comm,
        inner_coe_mvfderiv_subtypeVal_sphere, mul_zero, mul_zero]
    rw [hcomp_v v, hcomp_v w]
    have hmetric := Manifold.inner_mfderiv_riemannianExp_of_inner_eq_zero_of_hasSectionalCurvatureAt
      (I := J) (M := N) (p := p) (v := x) (κ := b)
      (hmem_exp q) (fun t _ ↦ hK.hasSectionalCurvatureAt _) _ _ (horth v) (horth w)
    rw [hxnorm] at hmetric
    have hLinner :
        ⟪L (mvfderiv (𝓡 d) ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 →
            EuclideanSpace ℝ (Fin (d + 1))) q v),
          L (mvfderiv (𝓡 d) ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 →
            EuclideanSpace ℝ (Fin (d + 1))) q w)⟫_ℝ =
          r' ^ 2 * ⟪mvfderiv (𝓡 d) ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 →
              EuclideanSpace ℝ (Fin (d + 1))) q v,
            mvfderiv (𝓡 d) ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 →
              EuclideanSpace ℝ (Fin (d + 1))) q w⟫_ℝ := by
      change ⟪r' • e _, r' • e _⟫_ℝ = _
      rw [real_inner_smul_left, real_inner_smul_right, e.inner_map_map, ← mul_assoc, sq]
    refine hmetric.trans ?_
    rw [hLinner, ← mul_assoc, ← mul_pow, mul_comm _ r', mul_curvatureSine_mul_sq, mul_one]
    change _ = (sphereRoundMetricOfRadius (curvatureSine b r') hdom.curvatureSine_pos).inner q v w
    rw [sphereRoundMetricOfRadius_inner, inner_tangentSpace_sphere]
  exact isIsometricEmbedding_of_isIsometricImmersion_of_injective
    ((isIsometricImmersion_iff_contMDiff_inner_mfderiv (by simp)).2 ⟨hcmd, hinner⟩) hinj

end GeodesicSphereBasic

section GeodesicSphereDist

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] (J : ModelWithCorners ℝ F G) [J.Boundaryless]
  {N : Type*} [MetricSpace N] [ChartedSpace G N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)] [IsManifold J ∞ N]
  [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)]
  [IsRiemannianManifold J N]

/-- In a normal ball of radius `r`, every point on `geodesicSphereMap J N p e r'` (`0 < r' < r`)
lies at Riemannian distance `r'` from `p`. -/
theorem dist_geodesicSphereMap_eq {d : ℕ} {p : N}
    (e : EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] TangentSpace J p) {r r' : ℝ}
    (hU : Manifold.IsNormalDomain J N p (Metric.ball 0 r)) (hr' : 0 < r') (hrr' : r' < r)
    (q : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    dist p (geodesicSphereMap J N p e r' q) = r' := by
  have hvnorm : ‖r' • e (q : EuclideanSpace ℝ (Fin (d + 1)))‖ = r' := by
    rw [norm_smul, Real.norm_of_nonneg hr'.le, e.norm_map,
      mem_sphere_zero_iff_norm.mp q.property, mul_one]
  have hv : r' • e (q : EuclideanSpace ℝ (Fin (d + 1))) ∈ Metric.ball (0 : TangentSpace J p) r := by
    rw [mem_ball_zero_iff, hvnorm]
    exact hrr'
  rw [geodesicSphereMap_apply, hU.dist_riemannianExp_eq_of_mem_ball Subset.rfl hv, hvnorm]

/-- In a normal ball of radius `r`, the image of `geodesicSphereMap J N p e r'` (`0 < r' < r`)
lies inside the open metric ball `Metric.ball p r`. -/
theorem geodesicSphereMap_mem_ball {d : ℕ} {p : N}
    (e : EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] TangentSpace J p) {r r' : ℝ}
    (hU : Manifold.IsNormalDomain J N p (Metric.ball 0 r)) (hr' : 0 < r') (hrr' : r' < r)
    (q : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    geodesicSphereMap J N p e r' q ∈ Metric.ball p r := by
  rw [Metric.mem_ball, dist_comm, dist_geodesicSphereMap_eq J e hU hr' hrr' q]
  exact hrr'

end GeodesicSphereDist

/-- **Constant sectional curvature of a geodesic sphere.**
The round sphere `S^d(curvatureSine b r')` (`InRadialComparisonDomain b r'`) has constant sectional
curvature `geodesicSphereSectionalCurvature b r' = curvatureCotangent b r' ^ 2 + b`. -/
theorem hasConstantSectionalCurvature_geodesicSphere (d : ℕ) {b r' : ℝ}
    (hdom : InRadialComparisonDomain b r') :
    let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (d + 1))) = d + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    let _ : RiemannianBundle
        (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ↦ TangentSpace (𝓡 d) x) :=
      ⟨(sphereRoundMetricOfRadius (curvatureSine b r') hdom.curvatureSine_pos).toRiemannianMetric⟩
    (leviCivitaConnection (𝓡 d)
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)).HasConstantSectionalCurvature
      (isMetricCompatible_leviCivitaConnection (𝓡 d)) (geodesicSphereSectionalCurvature b r') := by
  let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (d + 1))) = d + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  rw [geodesicSphereSectionalCurvature_eq_inv_curvatureSine_sq hdom.curvatureSine_ne_zero]
  exact hasConstantSectionalCurvature_sphereRoundMetricOfRadius hdom.curvatureSine_pos

end GeodesicSphere

/-! ### 2. Product sphere-Euclidean embeddings and sectional curvature -/

section ProductSphereEuclidean

/-- **Product sphere-Euclidean isometric embedding.**
In a constant-curvature `b` manifold `(N, g)`, `Prod.map (geodesicSphereMap J N p e r') id` is a
`C^∞` isometric embedding of `S^d(curvatureSine b r') × ℝ^ℓ` into `N × ℝ^ℓ`. -/
theorem isIsometricEmbedding_geodesicSphereMap_prod_euclideanSpace
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {G : Type*} [TopologicalSpace G] (J : ModelWithCorners ℝ F G) [J.Boundaryless]
    (N : Type*) [TopologicalSpace N] [T2Space N] [ChartedSpace G N]
    [RiemannianBundle (fun y : N ↦ TangentSpace J y)] [IsManifold J ∞ N]
    [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)]
    {d ℓ : ℕ} {b r r' : ℝ} {p : N}
    (e : EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] TangentSpace J p)
    (hK : (leviCivitaConnection J N).HasConstantSectionalCurvature
      (isMetricCompatible_leviCivitaConnection J) b)
    (hU : Manifold.IsNormalDomain J N p (Metric.ball 0 r)) (hrr' : r' < r)
    (hdom : InRadialComparisonDomain b r') :
    let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (d + 1))) = d + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    let _ : RiemannianBundle
        (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ↦ TangentSpace (𝓡 d) x) :=
      ⟨(sphereRoundMetricOfRadius (curvatureSine b r') hdom.curvatureSine_pos).toRiemannianMetric⟩
    IsIsometricEmbedding ((𝓡 d).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin ℓ)))
      (J.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin ℓ))) ∞
      (Prod.map (geodesicSphereMap J N p e r') (id : EuclideanSpace ℝ (Fin ℓ) → _)) := by
  let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (d + 1))) = d + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  let _ : RiemannianBundle
      (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ↦ TangentSpace (𝓡 d) x) :=
    ⟨(sphereRoundMetricOfRadius (curvatureSine b r') hdom.curvatureSine_pos).toRiemannianMetric⟩
  exact (isIsometricEmbedding_geodesicSphereMap J N e hK hU hrr' hdom).prodMap
    (IsIsometricEmbedding.id 𝓘(ℝ, EuclideanSpace ℝ (Fin ℓ)) (EuclideanSpace ℝ (Fin ℓ)) ∞)
    (by simp)

/-- The image of `Prod.map (geodesicSphereMap J N p e r') id` lies inside
`Metric.ball p r ×ˢ Set.univ`. -/
theorem geodesicSphereMap_prod_mem_ball_prod_univ
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {G : Type*} [TopologicalSpace G] (J : ModelWithCorners ℝ F G) [J.Boundaryless]
    {N : Type*} [MetricSpace N] [ChartedSpace G N]
    [RiemannianBundle (fun y : N ↦ TangentSpace J y)] [IsManifold J ∞ N]
    [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)]
    [IsRiemannianManifold J N] {d ℓ : ℕ} {r r' : ℝ} {p : N}
    (e : EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] TangentSpace J p)
    (hU : Manifold.IsNormalDomain J N p (Metric.ball 0 r)) (hr' : 0 < r') (hrr' : r' < r)
    (q : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 × EuclideanSpace ℝ (Fin ℓ)) :
    Prod.map (geodesicSphereMap J N p e r') (id : EuclideanSpace ℝ (Fin ℓ) → _) q ∈
      Metric.ball p r ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin ℓ))) :=
  ⟨geodesicSphereMap_mem_ball J e hU hr' hrr' q.1, mem_univ _⟩

/-- Exact formula for the sectional curvature numerator of a product `M × ℝ^ℓ` where `M` has
constant curvature tensor with parameter `κ`. -/
private theorem inner_curvatureTensor_prod_euclideanSpace
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {κ : ℝ} (hcurv : ∀ (x : M) (w u v : TangentSpace I x),
      (leviCivitaConnection I M).curvatureTensor x w u v =
        κ • (inner ℝ u v • w - inner ℝ w v • u))
    {ℓ : ℕ} (p : M × EuclideanSpace ℝ (Fin ℓ))
    (u v : TangentSpace (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin ℓ))) p) :
    inner ℝ ((leviCivitaConnection (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin ℓ)))
        (M × EuclideanSpace ℝ (Fin ℓ))).curvatureTensor p u v v) u =
      κ * (inner ℝ (Manifold.tangentSpaceProdEquiv p u).1
            (Manifold.tangentSpaceProdEquiv p u).1 *
          inner ℝ (Manifold.tangentSpaceProdEquiv p v).1
            (Manifold.tangentSpaceProdEquiv p v).1 -
        inner ℝ (Manifold.tangentSpaceProdEquiv p u).1
          (Manifold.tangentSpaceProdEquiv p v).1 ^ 2) := by
  rw [Manifold.inner_tangentSpace_prod,
    Manifold.tangentSpaceProdEquiv_curvatureTensor_leviCivitaConnection_prod,
    Manifold.curvatureTensor_leviCivitaConnection_model_space]
  simp only [hcurv, real_inner_smul_left, inner_sub_left, LinearMap.zero_apply,
    inner_zero_left, add_zero]
  rw [real_inner_comm (Manifold.tangentSpaceProdEquiv p v).1
    (Manifold.tangentSpaceProdEquiv p u).1]
  ring

/-- For an orthogonal product, the Gram determinant of the first factor is at most the total Gram
determinant. -/
private theorem gram_det_fst_le_prod
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
    {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
    [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
    (p : M × N) (u v : TangentSpace (I.prod J) p) :
    inner ℝ (Manifold.tangentSpaceProdEquiv p u).1 (Manifold.tangentSpaceProdEquiv p u).1 *
        inner ℝ (Manifold.tangentSpaceProdEquiv p v).1 (Manifold.tangentSpaceProdEquiv p v).1 -
      inner ℝ (Manifold.tangentSpaceProdEquiv p u).1 (Manifold.tangentSpaceProdEquiv p v).1 ^ 2 ≤
      (Matrix.gram ℝ ![u, v]).det := by
  set u₁ := (Manifold.tangentSpaceProdEquiv p u).1
  set u₂ := (Manifold.tangentSpaceProdEquiv p u).2
  set v₁ := (Manifold.tangentSpaceProdEquiv p v).1
  set v₂ := (Manifold.tangentSpaceProdEquiv p v).2
  rw [Matrix.real_det_gram_fin_two, Manifold.inner_tangentSpace_prod,
    Manifold.inner_tangentSpace_prod, Manifold.inner_tangentSpace_prod]
  have hcs2 : inner ℝ u₂ v₂ ^ 2 ≤ inner ℝ u₂ u₂ * inner ℝ v₂ v₂ := by
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    have h := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm u₂ v₂) 2
    rw [sq_abs, mul_pow] at h
    exact h
  have hcross : 2 * (inner ℝ u₁ v₁ * inner ℝ u₂ v₂) ≤
      inner ℝ u₁ u₁ * inner ℝ v₂ v₂ + inner ℝ u₂ u₂ * inner ℝ v₁ v₁ := by
    have hmul : inner ℝ u₁ v₁ * inner ℝ u₂ v₂ ≤ (‖u₁‖ * ‖v₁‖) * (‖u₂‖ * ‖v₂‖) :=
      (le_abs_self _).trans <| by
        rw [abs_mul]
        exact mul_le_mul (abs_real_inner_le_norm u₁ v₁) (abs_real_inner_le_norm u₂ v₂)
          (abs_nonneg _) (mul_nonneg (norm_nonneg u₁) (norm_nonneg v₁))
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    nlinarith [sq_nonneg (‖u₁‖ * ‖v₂‖ - ‖u₂‖ * ‖v₁‖)]
  nlinarith

/-- Curvature-tensor helper for `M × ℝ^ℓ` when `M` has constant curvature tensor `κ ≥ 0`. -/
private theorem sectionalCurvature_prod_euclideanSpace_profile
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {κ : ℝ} (hκ : 0 ≤ κ)
    (hcurv : ∀ (x : M) (w u v : TangentSpace I x),
      (leviCivitaConnection I M).curvatureTensor x w u v =
        κ • (inner ℝ u v • w - inner ℝ w v • u))
    (ℓ : ℕ) (p : M × EuclideanSpace ℝ (Fin ℓ))
    (u v : TangentSpace (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin ℓ))) p) :
    (LinearIndependent ℝ ![u, v] →
      (leviCivitaConnection (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin ℓ)))
        (M × EuclideanSpace ℝ (Fin ℓ))).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin ℓ))))
        p u v ≤ κ) ∧
    (LinearIndependent ℝ ![u, v] →
      (Manifold.tangentSpaceProdEquiv p u).2 = 0 →
      (Manifold.tangentSpaceProdEquiv p v).2 = 0 →
      (leviCivitaConnection (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin ℓ)))
        (M × EuclideanSpace ℝ (Fin ℓ))).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin ℓ))))
        p u v = κ) ∧
    ((Manifold.tangentSpaceProdEquiv p v).1 = 0 →
      (leviCivitaConnection (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin ℓ)))
        (M × EuclideanSpace ℝ (Fin ℓ))).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin ℓ))))
        p u v = 0) := by
  refine ⟨fun huv ↦ ?_, fun huv hu2 hv2 ↦ ?_, fun hv1 ↦ ?_⟩
  · rw [sectionalCurvature_apply,
      div_le_iff₀ (Matrix.posDef_gram_of_linearIndependent huv).det_pos,
      inner_curvatureTensor_prod_euclideanSpace hcurv p u v]
    exact mul_le_mul_of_nonneg_left (gram_det_fst_le_prod p u v) hκ
  · rw [sectionalCurvature_apply,
      div_eq_iff (Matrix.posDef_gram_of_linearIndependent huv).det_pos.ne',
      inner_curvatureTensor_prod_euclideanSpace hcurv p u v,
      Matrix.real_det_gram_fin_two, Manifold.inner_tangentSpace_prod,
      Manifold.inner_tangentSpace_prod, Manifold.inner_tangentSpace_prod, hu2, hv2]
    simp only [inner_zero_left, add_zero]
  · rw [sectionalCurvature_apply, inner_curvatureTensor_prod_euclideanSpace hcurv p u v, hv1]
    simp

/-- **Upper sectional curvature bound on `S^d(curvatureSine b r') × ℝ^ℓ`.**
Every tangent 2-plane of `S^d(curvatureSine b r') × ℝ^ℓ` has sectional curvature at most
`geodesicSphereSectionalCurvature b r' = C_b(r')^2 + b`. -/
theorem sectionalCurvature_geodesicSphere_prod_euclideanSpace_le (d ℓ : ℕ) {b r' : ℝ}
    (hdom : InRadialComparisonDomain b r') :
    let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (d + 1))) = d + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    let gS := sphereRoundMetricOfRadius
      (E := EuclideanSpace ℝ (Fin (d + 1))) (n := d) (curvatureSine b r') hdom.curvatureSine_pos
    let _ : RiemannianBundle
        (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ↦ TangentSpace (𝓡 d) x) :=
      ⟨gS.toRiemannianMetric⟩
    let _ : IsContMDiffRiemannianBundle (𝓡 d) ∞ (EuclideanSpace ℝ (Fin d))
        (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ↦ TangentSpace (𝓡 d) x) :=
      Bundle.instIsContMDiffRiemannianBundle gS
    ∀ (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 × EuclideanSpace ℝ (Fin ℓ))
      (u v : TangentSpace ((𝓡 d).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin ℓ))) p),
      LinearIndependent ℝ ![u, v] →
      (leviCivitaConnection ((𝓡 d).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin ℓ)))
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ×
          EuclideanSpace ℝ (Fin ℓ))).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection ((𝓡 d).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin ℓ))))
        p u v ≤ geodesicSphereSectionalCurvature b r' := by
  intro _ gS _ _ p u v huv
  rw [geodesicSphereSectionalCurvature_eq_inv_curvatureSine_sq hdom.curvatureSine_ne_zero]
  exact (sectionalCurvature_prod_euclideanSpace_profile (inv_nonneg.mpr (sq_nonneg _))
    (ContMDiffRiemannianMetric.IsConstantCurvatureTensor.curvatureTensor_eq gS _
      (isConstantCurvatureTensor_sphereRoundMetricOfRadius hdom.curvatureSine_pos))
    ℓ p u v).1 huv

/-- **Sectional curvature of sphere-factor 2-planes in `S^d(curvatureSine b r') × ℝ^ℓ`.**
Every 2-plane tangent to the sphere factor has sectional curvature equal to
`geodesicSphereSectionalCurvature b r'`. -/
theorem sectionalCurvature_geodesicSphere_prod_euclideanSpace_sphere_eq (d ℓ : ℕ) {b r' : ℝ}
    (hdom : InRadialComparisonDomain b r') :
    let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (d + 1))) = d + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    let gS := sphereRoundMetricOfRadius (E := EuclideanSpace ℝ (Fin (d + 1))) (n := d)
      (curvatureSine b r') hdom.curvatureSine_pos
    let _ : RiemannianBundle (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ↦
        TangentSpace (𝓡 d) x) := ⟨gS.toRiemannianMetric⟩
    let _ : IsContMDiffRiemannianBundle (𝓡 d) ∞ (EuclideanSpace ℝ (Fin d))
        (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ↦ TangentSpace (𝓡 d) x) :=
      Bundle.instIsContMDiffRiemannianBundle gS
    ∀ (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 × EuclideanSpace ℝ (Fin ℓ))
      (u v : TangentSpace ((𝓡 d).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin ℓ))) p),
      LinearIndependent ℝ ![u, v] →
      (Manifold.tangentSpaceProdEquiv p u).2 = 0 →
      (Manifold.tangentSpaceProdEquiv p v).2 = 0 →
      (leviCivitaConnection ((𝓡 d).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin ℓ)))
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ×
          EuclideanSpace ℝ (Fin ℓ))).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection ((𝓡 d).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin ℓ))))
        p u v = geodesicSphereSectionalCurvature b r' := by
  intro _ gS _ _ p u v huv hu2 hv2
  rw [geodesicSphereSectionalCurvature_eq_inv_curvatureSine_sq hdom.curvatureSine_ne_zero]
  exact (sectionalCurvature_prod_euclideanSpace_profile (inv_nonneg.mpr (sq_nonneg _))
    (ContMDiffRiemannianMetric.IsConstantCurvatureTensor.curvatureTensor_eq gS _
      (isConstantCurvatureTensor_sphereRoundMetricOfRadius hdom.curvatureSine_pos))
    ℓ p u v).2.1 huv hu2 hv2

/-- **Sectional curvature of mixed sphere-Euclidean 2-planes in `S^d(curvatureSine b r') × ℝ^ℓ`.**
Every mixed 2-plane spanned by one sphere-tangent vector and one Euclidean-tangent vector has
sectional curvature `0`. -/
theorem sectionalCurvature_geodesicSphere_prod_euclideanSpace_mixed_eq_zero (d ℓ : ℕ) {b r' : ℝ}
    (hdom : InRadialComparisonDomain b r') :
    let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (d + 1))) = d + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    let gS := sphereRoundMetricOfRadius (curvatureSine b r') hdom.curvatureSine_pos
    let _ : RiemannianBundle (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ↦
      TangentSpace (𝓡 d) x) := ⟨gS.toRiemannianMetric⟩
    let _ : IsContMDiffRiemannianBundle (𝓡 d) ∞ (EuclideanSpace ℝ (Fin d)) (fun x :
        Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ↦ TangentSpace (𝓡 d) x) :=
      Bundle.instIsContMDiffRiemannianBundle gS
    ∀ (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 × EuclideanSpace ℝ (Fin ℓ))
      (u v : TangentSpace ((𝓡 d).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin ℓ))) p),
      (Manifold.tangentSpaceProdEquiv p u).2 = 0 →
      (Manifold.tangentSpaceProdEquiv p v).1 = 0 →
      (leviCivitaConnection ((𝓡 d).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin ℓ)))
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ×
          EuclideanSpace ℝ (Fin ℓ))).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection ((𝓡 d).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin ℓ))))
        p u v = 0 := by
  intro _ gS _ _ p u v _ hv1
  exact (sectionalCurvature_prod_euclideanSpace_profile (inv_nonneg.mpr (sq_nonneg _))
    (ContMDiffRiemannianMetric.IsConstantCurvatureTensor.curvatureTensor_eq gS _
      (isConstantCurvatureTensor_sphereRoundMetricOfRadius hdom.curvatureSine_pos))
    ℓ p u v).2.2 hv1

end ProductSphereEuclidean

end TauCeti

end
