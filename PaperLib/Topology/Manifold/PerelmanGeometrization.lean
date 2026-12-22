/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Meta.Megatheorem
public import PaperLib.Topology.GeometricManifolds.AgolVirtualFibering
public import PaperLib.Topology.GeometricManifolds.PoincareHomologySphere
public import TauCeti.Geometry.Manifold.Instances.LensSpace
public import TauCeti.Geometry.Manifold.Smoothable
public import TauCeti.LowDimTopology.Geometrization
public import TauCeti.LowDimTopology.JSJDecomposition

import PaperLib.Topology.Manifold.Ellipticization
import PaperLib.Topology.ManifoldStabilization.MoiseMunkresUniqueness
import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain
import TauCeti.Geometry.Manifold.ConnectedSum.Congr
import TauCeti.Geometry.Manifold.ConnectedSum.Prime
import TauCeti.Geometry.Manifold.ConnectedSum.Topology
import TauCeti.Geometry.Manifold.Instances.Torus
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import TauCeti.Geometry.Manifold.ModelTransport.Diffeomorph
import TauCeti.Geometry.Manifold.Riemannian.Covering.Complete
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Isometry

/-!
# Perelman's Geometrization Theorem and Three-Dimensional Poincaré Theorems

Derived `@[megatheorem_corollary]` proof of Perelman's geometrization theorem for closed orientable
irreducible smooth 3-manifolds (`PaperLib.Topology.Manifold.perelman_geometrization`, i.e.
`TauCeti.GeometrizationConjecture`, Kirby Problem 3.45) from the canonical published
Thurston–Perelman geometrization theorem
`PaperLib.Topology.Manifold.thurston_perelman_geometrization` (declared in
`PaperLib.Topology.Manifold.Ellipticization`), together with:

1. Unmarked (under standard Lean axioms) base-case witnesses and hypothesis-sharpness
   counterexamples:
   - `S³` self-homeomorphism, self-diffeomorphism, smoothability, homology-sphere structure, and
     the trivial lens space `L(1; 1, 1) ≃ₜ S³`;
   - empty geometric torus decompositions for connected Seifert-fibered smooth 3-manifolds,
     including concrete smooth `ℝ³`-modelled structures on the 3-torus `T³ = (S¹ × S¹) × S¹` and
     `S² × S¹`;
   - sharpness counterexamples refuting homeomorphism/diffeomorphism to `S³` when simple
     connectivity is dropped (`PoincareHomologySphere`, `LensSpace m ℓ` for `m ≥ 2`), when
     compactness is dropped (`ℝ³`, `PuncturedNormed ℝ³`), or when connectedness is dropped
     (`Bool × S³`), plus failure of atoroidality on `T³`.
2. Tagged `@[megatheorem_corollary]` consequences:
   - Perelman's geometrization theorem (`perelman_geometrization`), proved from
     `thurston_perelman_geometrization` via the Hopf Seifert fibration on `S³`, Alexander-type ball
     recognition of connected-sum necks in irreducible 3-manifolds, and smooth `S³` absorption;
   - topological and smooth 3-dimensional Poincaré theorems (`perelman_poincare_homeomorph` and
     `perelman_poincare_diffeomorph`), smoothability, spherical geometric structure, $R$-homology
     $3$-sphere property, and pairwise homeomorphism / diffeomorphism of closed simply connected
     3-manifolds;
   - geometric torus decompositions of closed orientable irreducible smooth 3-manifolds;
   - the Perelman–Thurston hyperbolization dichotomy for closed orientable irreducible atoroidal
     smooth 3-manifolds (`IsSeifertFibered M ∨ IsHyperbolic M`).

## Main declarations

All public declarations live in `namespace PaperLib.Topology.Manifold`:

- **Base-case witnesses & helper bridges (under standard Lean axioms)**:
  `nonempty_homeomorph_sphere_three_self`,
  `nonempty_diffeomorph_sphere_three_self`,
  `nonempty_homeomorph_lensSpace_one_sphere_three`,
  `isSmoothable_sphere_three`, `isHomologySphere_sphere_three`,
  `isHyperbolic_of_diffeomorph_compactSpace`,
  `exists_smooth_structure_prod_euclidean`,
  `exists_isGeometricTorusDecomposition_of_isSeifertFibered`,
  `exists_isGeometricTorusDecomposition_of_homeomorph_torus_three`,
  `exists_isGeometricTorusDecomposition_of_homeomorph_sphereTwo_prod_circle`,
  `exists_smooth_structure_torus_three_isGeometricTorusDecomposition`,
  `exists_smooth_structure_sphereTwo_prod_circle_isGeometricTorusDecomposition`.
- **Hypothesis-sharpness counterexamples (under standard Lean axioms)**:
  `isEmpty_diffeomorph_poincareHomologySphere_sphere_three`,
  `isEmpty_diffeomorph_lensSpace_sphere_three`,
  `isEmpty_diffeomorph_euclideanSpace_three_sphere_three`,
  `simplyConnectedSpace_puncturedEuclidean_three`,
  `isEmpty_diffeomorph_puncturedEuclidean_three_sphere_three`,
  `isSmoothable_bool_prod_sphere_three`,
  `isEmpty_diffeomorph_bool_prod_sphere_three`,
  `not_isAtoroidal_torus_three`.
- **`@[megatheorem_corollary]` consequences**:
  `perelman_geometrization`,
  `perelman_poincare_homeomorph`, `perelman_poincare_diffeomorph`,
  `perelman_poincare_homeomorph_of_isClosedConnectedThreeManifold`,
  `perelman_poincare_smoothable`,
  `perelman_poincare_hasGeometricStructure_spherical`,
  `perelman_poincare_isHomologySphere`,
  `perelman_poincare_nonempty_homeomorph_between`,
  `perelman_poincare_nonempty_diffeomorph_between`,
  `perelman_geometrization_exists_isGeometricTorusDecomposition`,
  `perelman_geometrization_closed_orientable_atoroidal_or_seifert`.
-/

public section

open Bundle Manifold Metric Module Set TauCeti Topology TopologicalSpace
open scoped ContDiff Manifold

universe u v

namespace PaperLib.Topology.Manifold

/-! ### 1. Base-Case Witnesses & Hypothesis-Sharpness Counterexamples (under standard Lean axioms)
-/

section BaseCaseWitnesses

/-- Base-case (under standard Lean axioms) witness for Poincaré: `S³` is homeomorphic to itself. -/
theorem nonempty_homeomorph_sphere_three_self :
    Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  ⟨Homeomorph.refl _⟩

/-- Base-case (under standard Lean axioms) witness for smooth Poincaré: `S³` is smoothly
diffeomorphic to itself. -/
theorem nonempty_diffeomorph_sphere_three_self :
    Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  ⟨Diffeomorph.refl (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∞⟩

/-- Under standard Lean axioms, nontrivial spherical quotient witness: the trivial lens space
`L(1; 1, 1)` is
homeomorphic to `S³ ⊆ ℝ⁴`. -/
theorem nonempty_homeomorph_lensSpace_one_sphere_three :
    Nonempty (LensSpace 1 ![1, 1] ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  have hinj : Function.Injective (LensSpace.mk 1 ![1, 1]) := fun x y h ↦ by
    obtain ⟨a, ha⟩ := (LensSpace.mk_eq_mk_iff 1 ![1, 1] x y).mp h
    have ha1 : a = 1 := Subsingleton.elim a 1
    rw [ha1, map_one, LinearIsometryEquiv.coe_one, id_eq] at ha
    exact Subtype.ext ha.symm
  have hmk : IsHomeomorph (LensSpace.mk 1 ![1, 1]) :=
    isHomeomorph_iff_isQuotientMap_injective.mpr
      ⟨(LensSpace.isOpenQuotientMap_mk 1 ![1, 1]).isQuotientMap, hinj⟩
  have hfin : Module.finrank ℝ (EuclideanSpace ℂ (Fin 2)) =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) := by
    simp [finrank_real_of_complex]
  exact ⟨(hmk.homeomorph _).symm.trans (sphereHomeomorphOfFinrankEq hfin)⟩

/-- Under standard Lean axioms, witness: the round 3-sphere `S³ ⊆ ℝ⁴` is smoothable for `𝓡 3`. -/
theorem isSmoothable_sphere_three :
    IsSmoothable (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  IsSmoothable.of_isManifold

/-- Under standard Lean axioms, witness: the round 3-sphere `S³ ⊆ ℝ⁴` is an `R`-homology 3-sphere
for every
commutative ring `R`. -/
theorem isHomologySphere_sphere_three (R : Type) [CommRing R] :
    TopologicalSpace.IsHomologySphere R 3 (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) =
      Module.finrank ℝ (EuclideanSpace ℝ (ULift.{0} (Fin 4))) := by
    simp
  have e : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ TopCat.sphere.{0} 3 :=
    (sphereHomeomorphOfFinrankEq hfin).trans (diskBoundaryHomeomorph.{0} 4).symm
  exact (TopologicalSpace.Homeomorph.isHomologySphere_iff R 3 e).mpr
    (TopologicalSpace.isHomologySphere_sphere R 3)

/-- Under standard Lean axioms, pullback bridge: a smooth diffeomorphism `Φ : M ≃ₘ^∞⟮I, J⟯ N` from
a compact
manifold `M` onto a hyperbolic manifold `N` induces a hyperbolic metric on `M`. -/
theorem isHyperbolic_of_diffeomorph_compactSpace
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
    {M : Type*} [TopologicalSpace M] [T3Space M] [PreconnectedSpace M] [CompactSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M]
    {N : Type*} [TopologicalSpace N] [T3Space N] [PreconnectedSpace N]
    [ChartedSpace H' N] [IsManifold J ∞ N]
    (Φ : M ≃ₘ^∞⟮I, J⟯ N) (hN : IsHyperbolic (I := J) (M := N)) :
    IsHyperbolic (I := I) (M := M) := by
  obtain ⟨g⟩ := isHyperbolic_iff.mp hN
  have hΦ_smooth : ContMDiff I J (∞ + 1) Φ := by simpa using Φ.contMDiff
  have hΦ_inv : ∀ x, (mfderiv I J Φ x).IsInvertible := fun _ ↦ Φ.isInvertible_mfderiv (by simp)
  let g' : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x) :=
    g.metric.pullback Φ hΦ_smooth fun x ↦ (hΦ_inv x).injective
  have hg'_curv : g'.IsConstantCurvatureTensor (-1) := by
    rw [ContMDiffRiemannianMetric.isConstantCurvatureTensor_iff]
    intro x w u v
    let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨g'.toRiemannianMetric⟩
    let _ : RiemannianBundle (fun y : N ↦ TangentSpace J y) := ⟨g.metric.toRiemannianMetric⟩
    have hiso : IsLocalRiemannianIsometry I J Φ :=
      g.metric.isLocalRiemannianIsometry_pullback_of_isInvertible hΦ_smooth hΦ_inv
    apply (hΦ_inv x).injective
    rw [hiso.mfderiv_curvatureTensor x w u v, g.curvatureTensor_eq (Φ x)]
    simp only [map_smul, map_sub, hiso.inner_mfderiv]
  exact isHyperbolic_iff.mpr ⟨HyperbolicMetric.ofCompactSpace hg'_curv⟩

/-- Under standard Lean axioms, model-transport helper: if `M` and `N` are smooth `ℝⁿ`- and
`ℝᵐ`-modelled manifolds,
then `M × N` admits a smooth `ℝⁿ⁺ᵐ`-modelled manifold structure. -/
theorem exists_smooth_structure_prod_euclidean {n m : ℕ} {M N : Type*}
    [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [ChartedSpace (EuclideanSpace ℝ (Fin m)) N]
    [IsManifold (𝓡 n) ∞ M] [IsManifold (𝓡 m) ∞ N] :
    ∃ (_ : ChartedSpace (EuclideanSpace ℝ (Fin (n + m))) (M × N)),
      IsManifold (𝓡 (n + m)) ∞ (M × N) := by
  let L : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) ≃L[ℝ]
      EuclideanSpace ℝ (Fin (n + m)) :=
    (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := m)).symm.toContinuousLinearEquiv
  let Φ : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) ≃ₘ^∞⟮
      𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)), 𝓡 (n + m)⟯
      EuclideanSpace ℝ (Fin (n + m)) := L.toDiffeomorph
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) (M × N) :=
    prodChartedSpace _ _ _ _
  have _ : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) ∞ (M × N) := by
    rw [modelWithCornersSelf_prod]
    exact (inferInstance : IsManifold ((𝓡 n).prod (𝓡 m)) ∞ (M × N))
  exact ⟨Φ.toHomeomorph.chartedSpaceComp (M × N), Φ.isManifold_chartedSpaceComp (M × N)⟩

/-- Base-case (under standard Lean axioms) witness for Geometrization: every connected
Seifert-fibered smooth
3-manifold admits the empty geometric torus decomposition. -/
theorem exists_isGeometricTorusDecomposition_of_isSeifertFibered
    {M : Type u} [TopologicalSpace M] [T3Space M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    [ConnectedSpace M] (h : IsSeifertFibered M) :
    ∃ (n : ℕ) (T : Fin n → C(Circle × Circle, M)), IsGeometricTorusDecomposition T :=
  ⟨0, Fin.elim0, isGeometricTorusDecomposition_of_isEmpty_of_isSeifertFibered h⟩

/-- Base-case (under standard Lean axioms) witness for Geometrization: any smooth 3-manifold
homeomorphic to the
3-torus `(S¹ × S¹) × S¹` admits a geometric torus decomposition (with zero tori). -/
theorem exists_isGeometricTorusDecomposition_of_homeomorph_torus_three
    {M : Type u} [TopologicalSpace M] [T3Space M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (e : M ≃ₜ (Circle × Circle) × Circle) :
    ∃ (n : ℕ) (T : Fin n → C(Circle × Circle, M)), IsGeometricTorusDecomposition T := by
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) (Circle × Circle) := torusChartedSpace
  have _ : ConnectedSpace M := e.symm.surjective.connectedSpace e.symm.continuous
  have hSeif : IsSeifertFibered M :=
    e.isSeifertFibered_iff.mpr (isSeifertFibered_prod_circle (Circle × Circle))
  exact exists_isGeometricTorusDecomposition_of_isSeifertFibered hSeif

/-- Base-case (under standard Lean axioms) witness for Geometrization: any smooth 3-manifold
homeomorphic to
`S² × S¹` admits a geometric torus decomposition (with zero tori). -/
theorem exists_isGeometricTorusDecomposition_of_homeomorph_sphereTwo_prod_circle
    {M : Type u} [TopologicalSpace M] [T3Space M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (e : M ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle) :
    ∃ (n : ℕ) (T : Fin n → C(Circle × Circle, M)), IsGeometricTorusDecomposition T := by
  have _ : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    simplyConnectedSpace_sphere_euclideanSpace (n := 2) le_rfl
  have _ : ConnectedSpace M := e.symm.surjective.connectedSpace e.symm.continuous
  have hSeif : IsSeifertFibered M :=
    e.isSeifertFibered_iff.mpr
      (isSeifertFibered_prod_circle (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
  exact exists_isGeometricTorusDecomposition_of_isSeifertFibered hSeif

/-- Under standard Lean axioms, concrete witness: the 3-torus `(S¹ × S¹) × S¹` carries a smooth
`ℝ³`-modelled
3-manifold structure admitting a geometric torus decomposition. -/
theorem exists_smooth_structure_torus_three_isGeometricTorusDecomposition :
    ∃ (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) ((Circle × Circle) × Circle))
      (_ : IsManifold (𝓡 3) ∞ ((Circle × Circle) × Circle)),
      ∃ (n : ℕ) (T : Fin n → C(Circle × Circle, (Circle × Circle) × Circle)),
        IsGeometricTorusDecomposition T := by
  obtain ⟨c2, m2⟩ :=
    exists_smooth_structure_prod_euclidean (n := 1) (m := 1) (M := Circle) (N := Circle)
  obtain ⟨c3, m3⟩ :=
    exists_smooth_structure_prod_euclidean (n := 2) (m := 1) (M := Circle × Circle) (N := Circle)
  exact ⟨c3, m3,
    exists_isGeometricTorusDecomposition_of_homeomorph_torus_three (Homeomorph.refl _)⟩

/-- Under standard Lean axioms, concrete witness: `S² × S¹` carries a smooth `ℝ³`-modelled
3-manifold structure
admitting a geometric torus decomposition. -/
theorem exists_smooth_structure_sphereTwo_prod_circle_isGeometricTorusDecomposition :
    ∃ (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3))
        (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle))
      (_ : IsManifold (𝓡 3) ∞ (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle)),
      ∃ (n : ℕ) (T : Fin n →
          C(Circle × Circle, sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle)),
        IsGeometricTorusDecomposition T := by
  obtain ⟨c3, m3⟩ := exists_smooth_structure_prod_euclidean (n := 2) (m := 1)
    (M := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (N := Circle)
  exact ⟨c3, m3,
    exists_isGeometricTorusDecomposition_of_homeomorph_sphereTwo_prod_circle (Homeomorph.refl _)⟩

end BaseCaseWitnesses

section SharpnessCounterexamples

/-- **Simple-connectivity sharpness (Poincaré homology sphere, smooth form)**:
`PoincareHomologySphere` is a closed orientable spherical smooth rational homology 3-sphere with
`H₁ = 0`, yet it is not simply connected and hence not diffeomorphic to `S³`. -/
theorem isEmpty_diffeomorph_poincareHomologySphere_sphere_three :
    IsEmpty (PoincareHomologySphere ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  ⟨fun d ↦ PoincareHomologySphere.isEmpty_homeomorph_sphere_three.false d.toHomeomorph⟩

/-- **Simple-connectivity sharpness (lens spaces, smooth form)**: for every `m ≥ 2` and every
weight pair `ℓ : Fin 2 → (ZMod m)ˣ`, `LensSpace m ℓ` is a closed orientable spherical smooth
3-manifold that is not simply connected and hence not diffeomorphic to `S³`. -/
theorem isEmpty_diffeomorph_lensSpace_sphere_three (m : ℕ) [NeZero m] (ℓ : Fin 2 → (ZMod m)ˣ)
    (hm : 2 ≤ m) :
    IsEmpty (LensSpace m ℓ ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  ⟨fun d ↦ (isEmpty_homeomorph_lensSpace_sphere_three m ℓ hm).false d.toHomeomorph⟩

/-- **Compactness sharpness (`ℝ³`, smooth form)**: `ℝ³` is a connected simply connected smooth
3-manifold, non-compact and hence not diffeomorphic to `S³`. -/
theorem isEmpty_diffeomorph_euclideanSpace_three_sphere_three :
    IsEmpty (EuclideanSpace ℝ (Fin 3) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  ⟨fun d ↦ isEmpty_homeomorph_euclideanSpace_three_sphere_three.false d.toHomeomorph⟩

/-- **Compactness sharpness (`ℝ³ \ {0}`)**: `PuncturedNormed ℝ³` is simply connected (via
`ℝ³ \ {0} ≃ₜ S² × ℝ`), while `isEmpty_homeomorph_puncturedEuclidean_three_sphere_three` shows it
is not homeomorphic to `S³`. -/
theorem simplyConnectedSpace_puncturedEuclidean_three :
    SimplyConnectedSpace (PuncturedNormed (EuclideanSpace ℝ (Fin 3))) :=
  instSimplyConnectedSpacePuncturedEuclidean 0

/-- **Compactness sharpness (`ℝ³ \ {0}`, smooth form)**: `PuncturedNormed ℝ³` is a connected simply
connected non-compact 3-manifold not diffeomorphic to `S³`. -/
theorem isEmpty_diffeomorph_puncturedEuclidean_three_sphere_three :
    IsEmpty (PuncturedNormed (EuclideanSpace ℝ (Fin 3)) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  ⟨fun d ↦ isEmpty_homeomorph_puncturedEuclidean_three_sphere_three.false d.toHomeomorph⟩

/-- Under standard Lean axioms, witness: the disconnected compact 3-manifold `Bool × S³` is
smoothable for `𝓡 3`
(via `Bool × S³ ≃ₜ S³ ⊕ S³`). -/
theorem isSmoothable_bool_prod_sphere_three :
    IsSmoothable (𝓡 3) (Bool × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  let S3 := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
  let e : Bool × S3 ≃ₜ S3 ⊕ S3 :=
    { toFun := fun ⟨b, x⟩ ↦ cond b (Sum.inl x) (Sum.inr x)
      invFun := Sum.elim (fun x ↦ (true, x)) (fun x ↦ (false, x))
      left_inv := fun ⟨b, _⟩ ↦ by cases b <;> rfl
      right_inv := fun s ↦ by cases s <;> rfl
      continuous_toFun := by
        rw [continuous_iff_continuousAt]
        rintro ⟨b, x⟩
        have hopen : IsOpen ({b} ×ˢ (Set.univ : Set S3)) :=
          (isOpen_discrete {b}).prod isOpen_univ
        have hmem : (b, x) ∈ ({b} ×ˢ (Set.univ : Set S3)) := ⟨rfl, trivial⟩
        cases b
        · exact (continuous_inr.comp continuous_snd).continuousAt.congr
            (Filter.eventually_of_mem (hopen.mem_nhds hmem) fun ⟨b', _⟩ hp ↦ by
              obtain rfl : b' = false := hp.1
              rfl)
        · exact (continuous_inl.comp continuous_snd).continuousAt.congr
            (Filter.eventually_of_mem (hopen.mem_nhds hmem) fun ⟨b', _⟩ hp ↦ by
              obtain rfl : b' = true := hp.1
              rfl)
      continuous_invFun := Continuous.sumElim
        (continuous_const.prodMk continuous_id) (continuous_const.prodMk continuous_id) }
  exact e.isSmoothable_congr.mpr IsSmoothable.of_isManifold

/-- **Connectedness sharpness (`Bool × S³`, smooth form)**: for every `ℝ³`-atlas on `Bool × S³`,
`Bool × S³` is not diffeomorphic to `S³`. -/
theorem isEmpty_diffeomorph_bool_prod_sphere_three
    (c : ChartedSpace (EuclideanSpace ℝ (Fin 3))
      (Bool × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    IsEmpty ((Bool × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  ⟨fun d ↦ isEmpty_homeomorph_bool_prod_sphere_three.false d.toHomeomorph⟩

/-- **Atoroidality sharpness (`T³`)**: the closed 3-torus `(S¹ × S¹) × S¹` is not atoroidal,
because the slice `T² × {1} ↪ T³` is a locally flat incompressible torus. -/
theorem not_isAtoroidal_torus_three :
    ¬ IsAtoroidal ((Circle × Circle) × Circle) := by
  rw [isAtoroidal_iff_of_compactSpace]
  push Not
  let S : C(Circle × Circle, (Circle × Circle) × Circle) :=
    ContinuousMap.prodMk (ContinuousMap.id (Circle × Circle))
      (ContinuousMap.const (Circle × Circle) (1 : Circle))
  refine ⟨S, ?_, isIncompressible_of_leftInverse (r := ContinuousMap.fst) rfl⟩
  rw [isLocallyFlat_iff]
  refine ⟨isEmbedding_prodMkLeft (1 : Circle), fun x ↦ ?_⟩
  let e1 : EuclideanSpace ℝ (Fin 1) ≃ₜ ℝ :=
    (EuclideanSpace.equiv (Fin 1) ℝ).toHomeomorph.trans (Homeomorph.funUnique (Fin 1) ℝ)
  let cCircle : OpenPartialHomeomorph Circle ℝ :=
    (chartAt (EuclideanSpace ℝ (Fin 1)) (1 : Circle)).trans
      ((Homeomorph.subRight (chartAt (EuclideanSpace ℝ (Fin 1)) (1 : Circle) 1)).trans
        e1).toOpenPartialHomeomorph
  have h1_mem : (1 : Circle) ∈ cCircle.source := by
    simp [cCircle]
  have h1_val : cCircle 1 = 0 := by
    simp [cCircle, e1]
  let cT2 : OpenPartialHomeomorph (Circle × Circle) (EuclideanSpace ℝ (Fin 2)) :=
    @chartAt _ _ _ _ torusChartedSpace x
  refine ⟨cT2.prod cCircle, ⟨@mem_chart_source _ _ _ _ torusChartedSpace x, h1_mem⟩,
    fun y hy ↦ ?_⟩
  have hy2 : y.2 ∈ cCircle.source := hy.2
  constructor
  · rintro ⟨z, rfl⟩
    exact h1_val
  · intro hzero
    have hy2_eq : y.2 = 1 := cCircle.injOn hy2 h1_mem (hzero.trans h1_val.symm)
    exact ⟨y.1, Prod.ext rfl hy2_eq.symm⟩

end SharpnessCounterexamples

/-! ### 2. Geometric-Decomposition Reduction Helpers -/

section ReductionHelpers

/-- The Hopf equivalence relation on the unit sphere `S³ ⊂ ℂ²`: two unit vectors lie in the same
Hopf fiber when they differ by multiplication by a unit complex scalar `t ∈ S¹`. -/
private def hopfSetoid : Setoid (sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) where
  r x y := ∃ t : Circle, (t : ℂ) • x.val = y.val
  iseqv :=
    { refl x := ⟨1, by simp⟩
      symm := by
        rintro x y ⟨t, h⟩
        refine ⟨t⁻¹, ?_⟩
        rw [← h, smul_smul, ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one, one_smul]
      trans := by
        rintro x y z ⟨t, h₁⟩ ⟨s, h₂⟩
        refine ⟨s * t, ?_⟩
        rw [← h₂, ← h₁, smul_smul, Circle.coe_mul] }

private theorem norm_sq_add_norm_sq_eq_one (x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    ‖x.val 0‖ ^ 2 + ‖x.val 1‖ ^ 2 = 1 := by
  have h1 : ‖x.val‖ ^ 2 = 1 := by
    rw [mem_sphere_zero_iff_norm.mp x.property, one_pow]
  rw [EuclideanSpace.norm_sq_eq] at h1
  simpa [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] using h1

private theorem hopfChart_aux_mem_sphere {u : ℂ} (hu : ‖u‖ < 1) (w : Circle) :
    WithLp.toLp 2 (![(Real.sqrt (1 - ‖u‖ ^ 2) : ℂ) * (w : ℂ), (w : ℂ) * u]) ∈
      sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 := by
  rw [mem_sphere_zero_iff_norm]
  have hsq : 1 - ‖u‖ ^ 2 ≥ 0 := by nlinarith [norm_nonneg u]
  have hnorm2 : ‖WithLp.toLp 2 (![(Real.sqrt (1 - ‖u‖ ^ 2) : ℂ) * (w : ℂ), (w : ℂ) * u])‖ ^ 2 =
      1 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hsq, Circle.norm_coe]
  nlinarith [norm_nonneg (WithLp.toLp 2 (![(Real.sqrt (1 - ‖u‖ ^ 2) : ℂ) * (w : ℂ), (w : ℂ) * u]))]

/-- Normalize a nonzero complex number to the unit circle `S¹` (sending `0` to `1`). -/
private noncomputable def unitPhase (z : ℂ) : Circle :=
  if h : z = 0 then 1
  else ⟨z / (‖z‖ : ℂ), mem_sphere_zero_iff_norm.mpr <| by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_norm, div_self (norm_ne_zero_iff.mpr h)]⟩

private theorem coe_unitPhase {z : ℂ} (hz : z ≠ 0) : (unitPhase z : ℂ) = z / (‖z‖ : ℂ) := by
  simp [unitPhase, hz]

private theorem unitPhase_mul_norm {z : ℂ} (hz : z ≠ 0) : (unitPhase z : ℂ) * (‖z‖ : ℂ) = z := by
  rw [coe_unitPhase hz, div_mul_cancel₀ _ (by simp [hz])]

private theorem unitPhase_smul_circle (t : Circle) {z : ℂ} (hz : z ≠ 0) :
    unitPhase ((t : ℂ) * z) = t * unitPhase z := by
  ext; rw [coe_unitPhase (mul_ne_zero (Circle.coe_ne_zero t) hz), Circle.coe_mul, coe_unitPhase hz,
    norm_mul, Circle.norm_coe, one_mul, mul_div_assoc]

private theorem unitPhase_pos_real_mul {r : ℝ} (hr : 0 < r) (w : Circle) :
    unitPhase ((r : ℂ) * (w : ℂ)) = w := by
  ext; rw [coe_unitPhase (mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') (Circle.coe_ne_zero w)),
    norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, Circle.norm_coe, mul_one]
  exact mul_div_cancel_left₀ (w : ℂ) (Complex.ofReal_ne_zero.mpr hr.ne')

/-- The open partial homeomorphism on `{x ∈ S³ ⊂ ℂ² | x 0 ≠ 0}` trivializing the Hopf fibration
onto the interior of the model solid torus `V(0, 1)`. -/
private noncomputable def hopfChartZero :
    OpenPartialHomeomorph (sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) SolidTorus where
  toFun x :=
    (⟨((unitPhase (x.val 0))⁻¹ : Circle) * x.val 1, by
      rw [mem_closedBall_zero_iff, norm_mul, Circle.norm_coe, one_mul]
      have hsq := norm_sq_add_norm_sq_eq_one x
      nlinarith [sq_nonneg ‖x.val 0‖, norm_nonneg (x.val 1)]⟩, unitPhase (x.val 0))
  invFun a :=
    if h : ‖(a.1 : ℂ)‖ < 1 then
      ⟨WithLp.toLp 2 (![(Real.sqrt (1 - ‖(a.1 : ℂ)‖ ^ 2) : ℂ) * (a.2 : ℂ),
        (a.2 : ℂ) * (a.1 : ℂ)]), hopfChart_aux_mem_sphere h a.2⟩
    else ⟨WithLp.toLp 2 ![1, 0], by
      rw [mem_sphere_zero_iff_norm]
      have h2 : ‖WithLp.toLp 2 (![(1 : ℂ), 0])‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two]
      nlinarith [norm_nonneg (WithLp.toLp 2 (![(1 : ℂ), 0]))]⟩
  source := {x | x.val 0 ≠ 0}
  target := {a : SolidTorus | ‖(a.1 : ℂ)‖ < 1}
  map_source' := fun x hx ↦ by
    simp only [mem_ofPred_eq] at hx ⊢
    have hsq := norm_sq_add_norm_sq_eq_one x
    have hpos : 0 < ‖x.val 0‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
    rw [norm_mul, Circle.norm_coe, one_mul]; nlinarith [norm_nonneg (x.val 1)]
  map_target' := fun a ha ↦ by
    simp only [mem_ofPred_eq] at ha ⊢
    rw [dite_eq_left ha]
    have hpos : 0 < 1 - ‖(a.1 : ℂ)‖ ^ 2 := by nlinarith [norm_nonneg (a.1 : ℂ)]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr hpos))
      (Circle.coe_ne_zero a.2)
  left_inv' := fun x hx ↦ by
    simp only [mem_ofPred_eq] at hx
    have hsq := norm_sq_add_norm_sq_eq_one x
    have hpos : 0 < ‖x.val 0‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
    have hlt : ‖((unitPhase (x.val 0))⁻¹ : Circle) * x.val 1‖ < 1 := by
      rw [norm_mul, Circle.norm_coe, one_mul]; nlinarith [norm_nonneg (x.val 1)]
    rw [dite_eq_left hlt]; ext i; fin_cases i
    · have h1 : 1 - ‖((unitPhase (x.val 0))⁻¹ : Circle) * x.val 1‖ ^ 2 = ‖x.val 0‖ ^ 2 := by
        rw [norm_mul, Circle.norm_coe, one_mul]; linarith
      change (Real.sqrt (1 - ‖((unitPhase (x.val 0))⁻¹ : Circle) * x.val 1‖ ^ 2) : ℂ) *
        (unitPhase (x.val 0) : ℂ) = x.val 0
      rw [h1, Real.sqrt_sq (norm_nonneg _), mul_comm]; exact unitPhase_mul_norm hx
    · change (unitPhase (x.val 0) : ℂ) * (((unitPhase (x.val 0))⁻¹ : Circle) * x.val 1) = x.val 1
      rw [← mul_assoc, ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one, one_mul]
  right_inv' := fun a ha ↦ by
    simp only [mem_ofPred_eq] at ha
    have hsqrt_pos : 0 < Real.sqrt (1 - ‖(a.1 : ℂ)‖ ^ 2) :=
      Real.sqrt_pos.mpr (by nlinarith [norm_nonneg (a.1 : ℂ)])
    rw [dite_eq_left ha]
    have hw := unitPhase_pos_real_mul hsqrt_pos a.2
    refine Prod.ext (Subtype.ext ?_) hw
    change (((unitPhase ((Real.sqrt (1 - ‖(a.1 : ℂ)‖ ^ 2) : ℂ) * (a.2 : ℂ)))⁻¹ : Circle) : ℂ) *
      ((a.2 : ℂ) * (a.1 : ℂ)) = a.1
    rw [hw, ← mul_assoc, ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one, one_mul]
  open_source := isOpen_ne.preimage ((PiLp.continuous_apply 2 _ 0).comp continuous_subtypeVal)
  open_target := isOpen_lt (continuous_norm.comp (continuous_subtypeVal.comp continuous_fst))
    continuous_const
  continuousOn_toFun := by
    have h0 : Continuous fun x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 ↦ x.val 0 :=
      (PiLp.continuous_apply 2 _ 0).comp continuous_subtypeVal
    have h1 : Continuous fun x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 ↦ x.val 1 :=
      (PiLp.continuous_apply 2 _ 1).comp continuous_subtypeVal
    have hW : ContinuousOn (fun x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 ↦
        unitPhase (x.val 0)) {x | x.val 0 ≠ 0} := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hdiv : ContinuousOn (fun x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 ↦
          x.val 0 / (‖x.val 0‖ : ℂ)) {x | x.val 0 ≠ 0} :=
        h0.continuousOn.div (Complex.continuous_ofReal.comp h0.norm).continuousOn
          fun x hx ↦ Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hx)
      exact Continuous.subtype_mk ((continuousOn_iff_continuous_domRestrict.mp hdiv).congr
        fun x ↦ (coe_unitPhase x.property).symm) _
    refine ContinuousOn.prodMk ?_ hW
    rw [continuousOn_iff_continuous_domRestrict]
    exact Continuous.subtype_mk (((continuous_subtypeVal.comp
      (continuousOn_iff_continuous_domRestrict.mp hW)).inv₀ fun _ ↦ Circle.coe_ne_zero _).mul
      (h1.comp continuous_subtypeVal)) _
  continuousOn_invFun := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine Continuous.subtype_mk ?_ _
    have ha1 : Continuous fun a : {a : SolidTorus | ‖(a.1 : ℂ)‖ < 1} ↦ (a.val.1 : ℂ) :=
      continuous_subtypeVal.comp (continuous_fst.comp continuous_subtypeVal)
    have ha2 : Continuous fun a : {a : SolidTorus | ‖(a.1 : ℂ)‖ < 1} ↦ (a.val.2 : ℂ) :=
      continuous_subtypeVal.comp (continuous_snd.comp continuous_subtypeVal)
    have hcont : Continuous (fun a : {a : SolidTorus | ‖(a.1 : ℂ)‖ < 1} ↦
        WithLp.toLp 2 (![(Real.sqrt (1 - ‖(a.val.1 : ℂ)‖ ^ 2) : ℂ) * (a.val.2 : ℂ),
          (a.val.2 : ℂ) * (a.val.1 : ℂ)])) := by
      refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
      fin_cases i
      · exact (Complex.continuous_ofReal.comp
          ((continuous_const.sub (ha1.norm.pow 2)).sqrt)).mul ha2
      · exact ha2.mul ha1
    exact hcont.congr fun a ↦ by
      have ha : ‖(a.val.1 : ℂ)‖ < 1 := a.property
      change _ = ((if h : ‖(a.val.1 : ℂ)‖ < 1 then _ else _ :
        sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) : EuclideanSpace ℂ (Fin 2))
      rw [dite_eq_left ha]

private theorem isSeifertChart_hopfChartZero :
    IsSeifertChart hopfSetoid 0 1 hopfChartZero where
  source_saturated := by
    rintro x hx y ⟨t, ht⟩
    simp only [hopfChartZero, mem_ofPred_eq] at hx ⊢
    exact ht ▸ mul_ne_zero (Circle.coe_ne_zero t) hx
  target_saturated := fun a ha b hab ↦ by
    rw [SolidTorus.fiberSetoid_zero_one] at hab; simpa [hopfChartZero, hab] using ha
  rel_iff := fun x hx y hy ↦ by
    simp only [hopfChartZero, mem_ofPred_eq] at hx hy
    rw [SolidTorus.fiberSetoid_zero_one]
    simp only [hopfChartZero, OpenPartialHomeomorph.coe_mk, Subtype.mk.injEq]
    constructor
    · rintro ⟨t, ht⟩
      have h0 : (t : ℂ) * x.val 0 = y.val 0 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0) ht
      have h1 : (t : ℂ) * x.val 1 = y.val 1 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 1) ht
      rw [← h0, ← h1, unitPhase_smul_circle t hx, mul_inv_rev, Circle.coe_mul, mul_assoc,
        ← mul_assoc (↑t⁻¹ : ℂ), ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one, one_mul]
    · intro heq
      have hnorm1 : ‖x.val 1‖ = ‖y.val 1‖ := by
        simpa [norm_mul, Circle.norm_coe] using congrArg (fun z : ℂ ↦ ‖z‖) heq
      have hnorm0 : ‖x.val 0‖ = ‖y.val 0‖ := by
        have hx1 := norm_sq_add_norm_sq_eq_one x; have hy1 := norm_sq_add_norm_sq_eq_one y
        rw [hnorm1] at hx1; nlinarith [norm_nonneg (x.val 0), norm_nonneg (y.val 0)]
      refine ⟨unitPhase (y.val 0) * (unitPhase (x.val 0))⁻¹, ?_⟩
      ext i; fin_cases i
      · change ((unitPhase (y.val 0) * (unitPhase (x.val 0))⁻¹ : Circle) : ℂ) * x.val 0 = y.val 0
        rw [Circle.coe_mul, mul_assoc]
        have hwx : ((unitPhase (x.val 0))⁻¹ : Circle) * x.val 0 = (‖x.val 0‖ : ℂ) := by
          nth_rw 2 [← unitPhase_mul_norm hx]
          rw [← mul_assoc, ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one, one_mul]
        rw [hwx, hnorm0]; exact unitPhase_mul_norm hy
      · change ((unitPhase (y.val 0) * (unitPhase (x.val 0))⁻¹ : Circle) : ℂ) * x.val 1 = y.val 1
        rw [Circle.coe_mul, mul_assoc, heq, ← mul_assoc, ← Circle.coe_mul, mul_inv_cancel,
          Circle.coe_one, one_mul]

/-- The round 3-sphere `S³ ⊆ ℝ⁴` is Seifert-fibered (via the Hopf fibration). -/
private theorem isSeifertFibered_sphere_three :
    IsSeifertFibered (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  have hfin : Module.finrank ℝ (EuclideanSpace ℂ (Fin 2)) =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) := by simp [finrank_real_of_complex]
  refine (sphereHomeomorphOfFinrankEq hfin).isSeifertFibered_iff.mp
    (isSeifertFibered_iff.mpr ⟨hopfSetoid, isSeifertFibration_iff.mpr fun x ↦ ?_⟩)
  by_cases hx0 : x.val 0 ≠ 0
  · exact ⟨0, 1, zero_lt_one, isCoprime_one_right, hopfChartZero, hx0, isSeifertChart_hopfChartZero⟩
  · push Not at hx0
    have hx1 : x.val 1 ≠ 0 := by
      have hsq := norm_sq_add_norm_sq_eq_one x
      rw [hx0, norm_zero, zero_pow two_ne_zero, zero_add] at hsq
      intro h1; rw [h1, norm_zero, zero_pow two_ne_zero] at hsq; norm_num at hsq
    let e := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.swap (0 : Fin 2) 1)
    let swap : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 ≃ₜ
        sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 :=
      { toFun := fun v ↦ ⟨e v.val, by simp [e.norm_map, mem_sphere_zero_iff_norm.mp v.property]⟩
        invFun := fun v ↦
          ⟨e.symm v.val, by simp [e.symm.norm_map, mem_sphere_zero_iff_norm.mp v.property]⟩
        left_inv := fun v ↦ Subtype.ext (e.symm_apply_apply v.val)
        right_inv := fun v ↦ Subtype.ext (e.apply_symm_apply v.val)
        continuous_toFun := (e.continuous.comp continuous_subtypeVal).subtype_mk fun v ↦ by
          simp [e.norm_map, mem_sphere_zero_iff_norm.mp v.property]
        continuous_invFun := (e.symm.continuous.comp continuous_subtypeVal).subtype_mk fun v ↦ by
          simp [e.symm.norm_map, mem_sphere_zero_iff_norm.mp v.property] }
    have hswap_rel : ∀ a b, hopfSetoid a b ↔ hopfSetoid (swap a) (swap b) := fun a b ↦ by
      constructor <;> rintro ⟨t, ht⟩ <;> refine ⟨t, ?_⟩ <;> ext i <;> fin_cases i
      · simpa [swap, e] using congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 1) ht
      · simpa [swap, e] using congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0) ht
      · simpa [swap, e] using congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 1) ht
      · simpa [swap, e] using congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0) ht
    exact ⟨0, 1, zero_lt_one, isCoprime_one_right, swap.transOpenPartialHomeomorph hopfChartZero,
      by simpa [swap, e, hopfChartZero] using hx1,
      { source_saturated := fun a ha b hab ↦ isSeifertChart_hopfChartZero.source_saturated
          (swap a) ha (swap b) ((hswap_rel a b).mp hab)
        target_saturated := isSeifertChart_hopfChartZero.target_saturated
        rel_iff := fun a ha b hb ↦ (hswap_rel a b).trans
          (isSeifertChart_hopfChartZero.rel_iff (swap a) ha (swap b) hb) }⟩

/-- A smooth diffeomorphism pulls back a finite-volume hyperbolic structure. -/
private theorem isFiniteVolumeHyperbolic_of_diffeomorph
    {M N : Type*} [TopologicalSpace M] [T3Space M] [PreconnectedSpace M] [LindelofSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    [TopologicalSpace N] [T3Space N] [PreconnectedSpace N] [LindelofSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
    (Φ : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ N) (hN : IsFiniteVolumeHyperbolic (𝓡 3) N) :
    IsFiniteVolumeHyperbolic (𝓡 3) M := by
  let _ : MeasurableSpace M := borel M; have _ : BorelSpace M := ⟨rfl⟩
  let _ : MeasurableSpace N := borel N; have _ : BorelSpace N := ⟨rfl⟩
  obtain ⟨g, hvol⟩ := (isFiniteVolumeHyperbolic_iff (I := 𝓡 3) (M := N)).mp hN
  have hΦ_smooth : ContMDiff (𝓡 3) (𝓡 3) (∞ + 1) Φ := by simpa using Φ.contMDiff
  have hΦ_inv : ∀ x, (mfderiv (𝓡 3) (𝓡 3) Φ x).IsInvertible :=
    fun _ ↦ Φ.isInvertible_mfderiv (by simp)
  let g' : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M ↦ TangentSpace (𝓡 3) x) :=
    g.metric.pullback Φ hΦ_smooth fun x ↦ (hΦ_inv x).injective
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 3) x) := ⟨g'.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M ↦ TangentSpace (𝓡 3) x) := Bundle.instIsContMDiffRiemannianBundle g'
  let _ : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 3))
      (fun x : M ↦ TangentSpace (𝓡 3) x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
      (IB := 𝓡 3) (n := ∞) (F := EuclideanSpace ℝ (Fin 3)) (V := fun x : M ↦ TangentSpace (𝓡 3) x)
  let _ : RiemannianBundle (fun y : N ↦ TangentSpace (𝓡 3) y) := ⟨g.metric.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun y : N ↦ TangentSpace (𝓡 3) y) := Bundle.instIsContMDiffRiemannianBundle g.metric
  let _ : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 3))
      (fun y : N ↦ TangentSpace (𝓡 3) y) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
      (IB := 𝓡 3) (n := ∞) (F := EuclideanSpace ℝ (Fin 3)) (V := fun y : N ↦ TangentSpace (𝓡 3) y)
  have hiso : IsLocalRiemannianIsometry (𝓡 3) (𝓡 3) Φ :=
    g.metric.isLocalRiemannianIsometry_pullback_of_isInvertible hΦ_smooth hΦ_inv
  have hg'_curv : g'.IsConstantCurvatureTensor (-1) := by
    rw [ContMDiffRiemannianMetric.isConstantCurvatureTensor_iff]
    intro x w u v; apply (hΦ_inv x).injective
    rw [hiso.mfderiv_curvatureTensor x w u v, g.curvatureTensor_eq (Φ x)]
    simp only [map_smul, map_sub, hiso.inner_mfderiv]
  have hgeodN : ∀ y : N, Manifold.IsGeodesicallyCompleteAt (𝓡 3) N y := by
    have _ : LocallyCompactSpace N := Manifold.locallyCompact_of_finiteDimensional (M := N) (𝓡 3)
    let _ : MetricSpace N := MetricSpace.ofRiemannianMetric (𝓡 3) N
    have _ : CompleteSpace N := g.complete
    exact fun y ↦ Manifold.isGeodesicallyCompleteAt_of_completeSpace y
  have hcomp : @CompleteSpace M
      (MetricSpace.ofRiemannianMetric (𝓡 3) M).toPseudoMetricSpace.toUniformSpace :=
    g.metric.completeSpace_pullback_of_isCoveringMap hΦ_smooth hΦ_inv
      Φ.toHomeomorph.isCoveringMap hgeodN
  refine (isFiniteVolumeHyperbolic_iff (I := 𝓡 3) (M := M)).mpr
    ⟨{ metric := g', complete := hcomp, curvature := hg'_curv }, ?_⟩
  rw [HyperbolicMetric.hasFiniteVolume_iff] at hvol ⊢
  have hmp : MeasureTheory.MeasurePreserving Φ.toHomeomorph
      (riemannianVolume (𝓡 3) M) (riemannianVolume (𝓡 3) N) :=
    Φ.toHomeomorph.measurePreserving_riemannianVolume fun x v w ↦ hiso.inner_mfderiv x v w
  refine ⟨?_⟩
  have huniv : riemannianVolume (𝓡 3) M univ = riemannianVolume (𝓡 3) N univ := by
    simpa using hmp.measure_preimage (MeasurableSet.univ.nullMeasurableSet)
  rw [huniv]; exact MeasureTheory.measure_lt_top (riemannianVolume (𝓡 3) N) univ

/-- A smooth diffeomorphism transports a geometric torus decomposition. -/
private theorem isGeometricTorusDecomposition_of_diffeomorph
    {M N : Type*} [TopologicalSpace M] [T3Space M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    [TopologicalSpace N] [T3Space N] [SecondCountableTopology N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
    {n : ℕ} {T : Fin n → C(Circle × Circle, N)}
    (Φ : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ N) (hT : IsGeometricTorusDecomposition T) :
    IsGeometricTorusDecomposition
      (fun i ↦ (⟨Φ.symm, Φ.symm.continuous⟩ : C(N, M)).comp (T i)) where
  finite := inferInstance
  isLocallyFlat i := (hT.isLocallyFlat i).homeomorph_comp Φ.symm.toHomeomorph
  isIncompressible i := by
    have hΦ_inc : IsIncompressible (⟨Φ.symm, Φ.symm.continuous⟩ : C(N, M)) :=
      isIncompressible_of_leftInverse (r := ⟨Φ, Φ.continuous⟩)
        (by ext y; exact Φ.apply_symm_apply y)
    exact hΦ_inc.comp (hT.isIncompressible i)
  pairwise_disjoint i j hij := Set.disjoint_left.mpr fun x ⟨a, ha⟩ ⟨b, hb⟩ ↦
    Set.disjoint_left.mp (hT.pairwise_disjoint hij)
      ⟨a, by simpa using congrArg Φ ha⟩ ⟨b, by simpa using congrArg Φ hb⟩
  isSeifertFibered_or_isFiniteVolumeHyperbolic x hx U hU := by
    have hUimg : Φ '' (U : Set M) = connectedComponentIn (⋃ i, range (T i))ᶜ (Φ x) := by
      have hset : Φ '' (⋃ i, range (fun p ↦ Φ.symm (T i p)))ᶜ = (⋃ i, range (T i))ᶜ := by
        ext y; simp only [mem_image, mem_compl_iff, mem_iUnion, mem_range]
        exact ⟨fun ⟨z, hz, hy⟩ ⟨i, a, ha⟩ ↦ hz ⟨i, a, by simp [← hy, ha]⟩,
          fun hy ↦ ⟨Φ.symm y, fun ⟨i, a, ha⟩ ↦ hy ⟨i, a, by simpa using congrArg Φ ha⟩, by simp⟩⟩
      rw [hU]
      have hconn := Φ.toHomeomorph.image_connectedComponentIn
        (s := (⋃ i, range (fun p ↦ Φ.symm (T i p)))ᶜ) hx
      change Φ.toHomeomorph '' (⋃ i, range (fun p ↦ Φ.symm (T i p)))ᶜ = (⋃ i, range (T i))ᶜ at hset
      rw [hset] at hconn; exact hconn
    have hx' : Φ x ∉ ⋃ i, range (T i) := fun ⟨_, ⟨i, rfl⟩, a, ha⟩ ↦
      hx (mem_iUnion.mpr ⟨i, a, by simp [ha]⟩)
    let V : Opens N := ⟨Φ '' (U : Set M), Φ.toHomeomorph.isOpenMap _ U.isOpen⟩
    have hV : (V : Set N) = connectedComponentIn (⋃ i, range (T i))ᶜ (Φ x) := hUimg
    have _ : PreconnectedSpace U :=
      Subtype.preconnectedSpace (hU ▸ isPreconnected_connectedComponentIn)
    have _ : PreconnectedSpace V :=
      Subtype.preconnectedSpace (hV ▸ isPreconnected_connectedComponentIn)
    let Ψ : U ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ V :=
      { toFun := fun u ↦ ⟨Φ u.val, ⟨u.val, u.property, rfl⟩⟩
        invFun := fun v ↦
          ⟨Φ.symm v.val, by rcases v.property with ⟨u, hu, hvu⟩; simpa [← hvu] using hu⟩
        left_inv := fun u ↦ Subtype.ext (Φ.symm_apply_apply u.val)
        right_inv := fun v ↦ Subtype.ext (Φ.apply_symm_apply v.val)
        contMDiff_toFun :=
          (ContMDiff.subtypeVal_comp_iff V _).mp (Φ.contMDiff.comp contMDiff_subtypeVal)
        contMDiff_invFun :=
          (ContMDiff.subtypeVal_comp_iff U _).mp (Φ.symm.contMDiff.comp contMDiff_subtypeVal) }
    rcases hT.isSeifertFibered_or_isFiniteVolumeHyperbolic (Φ x) hx' V hV with hSeif | hHyp
    · exact Or.inl (Ψ.toHomeomorph.isSeifertFibered_iff.mpr hSeif)
    · exact Or.inr (isFiniteVolumeHyperbolic_of_diffeomorph Ψ hHyp)

/-- Removing an embedded closed 3-ball from a connected 3-manifold leaves a connected open set. -/
private theorem isConnected_compl_image_closedBall
    {N : Type u} [TopologicalSpace N] [T2Space N] [ConnectedSpace N]
    {e : EuclideanSpace ℝ (Fin 3) → N} (he : IsOpenEmbedding e) :
    IsConnected (e '' closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1)ᶜ := by
  have hclosed : IsClosed (e '' closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1).image he.continuous).isClosed
  have hne : (e '' closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1)ᶜ.Nonempty := by
    let v : EuclideanSpace ℝ (Fin 3) := (2 : ℝ) • EuclideanSpace.single 0 (1 : ℝ)
    refine ⟨e v, fun ⟨w, hw, hwe⟩ ↦ ?_⟩
    rw [he.injective hwe, mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by norm_num),
      PiLp.norm_single] at hw; norm_num at hw
  refine ⟨hne, isPreconnected_iff_subset_of_disjoint_closed.mpr fun S T hS hT hsub hdisj ↦ ?_⟩
  let shell : Set (EuclideanSpace ℝ (Fin 3)) := {v | 1 < ‖v‖ ∧ ‖v‖ < 2}
  have hshell_sub : e '' shell ⊆ (e '' closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1)ᶜ := by
    rintro _ ⟨v, hv, rfl⟩ ⟨w, hw, hwe⟩
    rw [he.injective hwe, mem_closedBall_zero_iff] at hw; linarith [hv.1]
  have hshell_conn : IsPreconnected (e '' shell) := by
    let ψ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Ioo (1 : ℝ) 2 →
        EuclideanSpace ℝ (Fin 3) := fun p ↦ p.2.val • p.1.val
    have hψ_range : range ψ = shell := by
      ext v; simp only [mem_range, shell, mem_ofPred_eq, Prod.exists, Subtype.exists]
      refine ⟨fun ⟨u, hu, t, ht, hv⟩ ↦ ?_, fun hv ↦ ?_⟩
      · rw [← hv, norm_smul, Real.norm_of_nonneg (by linarith [ht.1]),
          mem_sphere_zero_iff_norm.mp hu, mul_one]; exact ht
      · have hv0 : 0 < ‖v‖ := lt_trans zero_lt_one hv.1
        refine ⟨‖v‖⁻¹ • v, ?_, ‖v‖, hv, ?_⟩
        · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hv0.ne']
        · change ‖v‖ • (‖v‖⁻¹ • v) = v; rw [smul_smul, mul_inv_cancel₀ hv0.ne', one_smul]
    have _ : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
      Subtype.connectedSpace (isConnected_sphere
        (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num)
        (0 : EuclideanSpace ℝ (Fin 3)) zero_le_one)
    have _ : ConnectedSpace (Ioo (1 : ℝ) 2) :=
      Subtype.connectedSpace ⟨⟨3 / 2, by norm_num, by norm_num⟩, isPreconnected_Ioo⟩
    rw [← hψ_range, ← range_comp]
    exact isPreconnected_range (he.continuous.comp ((continuous_subtypeVal.comp
      continuous_snd).smul (continuous_subtypeVal.comp continuous_fst)))
  have hside : ∀ (A B : Set N), IsClosed A → IsClosed B →
      (e '' closedBall 0 1)ᶜ ⊆ A ∪ B → (e '' closedBall 0 1)ᶜ ∩ (A ∩ B) = ∅ →
      e '' shell ⊆ A → (e '' closedBall 0 1)ᶜ ⊆ A := by
    intro A B hA hB hAB hAB_disj hAshell
    let V : Set N := e '' ball (0 : EuclideanSpace ℝ (Fin 3)) 2 ∪ ((e '' closedBall 0 1)ᶜ \ B)
    let W : Set N := (e '' closedBall 0 1)ᶜ \ A
    have hVopen : IsOpen V := (he.isOpenMap _ isOpen_ball).union (hclosed.isOpen_compl.sdiff hB)
    have hWopen : IsOpen W := hclosed.isOpen_compl.sdiff hA
    have hVWdisj : Disjoint V W := Set.disjoint_left.mpr fun x hxV hxW ↦ by
      rcases hxV with ⟨v, hv, rfl⟩ | ⟨_, hxB⟩
      · by_cases hv1 : ‖v‖ ≤ 1
        · exact hxW.1 ⟨v, mem_closedBall_zero_iff.mpr hv1, rfl⟩
        · exact hxW.2 (hAshell ⟨v, ⟨lt_of_not_ge hv1, mem_ball_zero_iff.mp hv⟩, rfl⟩)
      · rcases hAB hxW.1 with hAx | hBx
        · exact hxW.2 hAx
        · exact hxB hBx
    have hVWcov : V ∪ W = univ := by
      ext x; simp only [mem_union, mem_univ, iff_true]
      by_cases hx : x ∈ e '' closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1
      · rcases hx with ⟨v, hv, rfl⟩
        exact Or.inl (Or.inl ⟨v, mem_ball_zero_iff.mpr
          (lt_of_le_of_lt (mem_closedBall_zero_iff.mp hv) (by norm_num)), rfl⟩)
      · rcases hAB hx with hAx | hBx
        · exact Or.inl (Or.inr ⟨hx, fun hBx' ↦ by
            have : x ∈ (e '' closedBall 0 1)ᶜ ∩ (A ∩ B) := ⟨hx, hAx, hBx'⟩
            rw [hAB_disj] at this; exact this⟩)
        · exact Or.inr ⟨hx, fun hAx' ↦ by
            have : x ∈ (e '' closedBall 0 1)ᶜ ∩ (A ∩ B) := ⟨hx, hAx', hBx⟩
            rw [hAB_disj] at this; exact this⟩
    intro x hx; by_contra hxA
    obtain ⟨y, _, hyV, hyW⟩ := isPreconnected_univ V W hVopen hWopen (by rw [hVWcov])
      ⟨e 0, mem_univ _, Or.inl ⟨0, mem_ball_self (by norm_num), rfl⟩⟩ ⟨x, mem_univ x, hx, hxA⟩
    exact Set.disjoint_left.mp hVWdisj hyV hyW
  have hshell_disj : e '' shell ∩ (S ∩ T) = ∅ := by
    ext x; simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
    intro hx hS' hT'
    have : x ∈ (e '' closedBall 0 1)ᶜ ∩ (S ∩ T) := ⟨hshell_sub hx, hS', hT'⟩
    rw [hdisj] at this; exact this
  rcases isPreconnected_iff_subset_of_disjoint_closed.mp hshell_conn S T hS hT
      (hshell_sub.trans hsub) hshell_disj with hSshell | hTshell
  · exact Or.inl (hside S T hS hT hsub hdisj hSshell)
  · exact Or.inr (hside T S hT hS (by rw [union_comm]; exact hsub)
      (by rw [inter_comm T S]; exact hdisj) hTshell)

/-- Gluing an open ball `e : ℝ³ → N` (restricted to `D³`) with a complementary closed 3-ball
`g : D³ → N` agreeing on `S² = ∂D³` yields a homeomorphism `N ≃ₜ S³`. -/
private theorem nonempty_homeomorph_sphere_three_of_two_balls
    {N : Type u} [TopologicalSpace N] [T2Space N]
    {e : EuclideanSpace ℝ (Fin 3) → N} (he : IsOpenEmbedding e)
    {g : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 → N}
    (hg_cont : Continuous g) (hg_inj : Function.Injective g)
    (hg_bdry : ∀ x : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1,
      ‖(x : EuclideanSpace ℝ (Fin 3))‖ = 1 → g x = e x.val)
    (hg_int : g '' {x | ‖(x : EuclideanSpace ℝ (Fin 3))‖ < 1} =
      (e '' closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1)ᶜ) :
    Nonempty (N ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  let proj : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 →
      closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 := fun z ↦
    ⟨WithLp.toLp 2 (fun i : Fin 3 ↦ z.val i.castSucc), by
      rw [mem_closedBall_zero_iff]
      have hz : ‖z.val‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.mp z.property, one_pow]
      rw [EuclideanSpace.norm_sq_eq] at hz
      have hsum : ∑ i : Fin 3, ‖z.val i.castSucc‖ ^ 2 + ‖z.val (Fin.last 3)‖ ^ 2 = 1 := by
        simpa [Fin.sum_univ_castSucc] using hz
      have h3 : ‖WithLp.toLp 2 (fun i : Fin 3 ↦ z.val i.castSucc)‖ ^ 2 ≤ 1 := by
        rw [EuclideanSpace.norm_sq_eq]; nlinarith [sq_nonneg ‖z.val (Fin.last 3)‖]
      nlinarith [norm_nonneg (WithLp.toLp 2 (fun i : Fin 3 ↦ z.val i.castSucc))]⟩
  have hproj_cont : Continuous proj := Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun i ↦ (PiLp.continuous_apply 2 _ i.castSucc).comp continuous_subtypeVal)) _
  have hproj_norm_sq : ∀ z : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      ‖(proj z : EuclideanSpace ℝ (Fin 3))‖ ^ 2 + (z.val (Fin.last 3)) ^ 2 = 1 := fun z ↦ by
    have hz : ‖z.val‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.mp z.property, one_pow]
    rw [EuclideanSpace.norm_sq_eq] at hz ⊢
    simpa [proj, Fin.sum_univ_castSucc, Real.norm_eq_abs, sq_abs] using hz
  let hfun : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → N := fun z ↦
    if 0 ≤ z.val (Fin.last 3) then e (proj z).val else g (proj z)
  have hfun_cont : Continuous hfun := by
    have hU : IsClosed {z : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | 0 ≤ z.val (Fin.last 3)} :=
      isClosed_le continuous_const ((PiLp.continuous_apply 2 _ (Fin.last 3)).comp
        continuous_subtypeVal)
    have hL : IsClosed {z : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | z.val (Fin.last 3) ≤ 0} :=
      isClosed_le ((PiLp.continuous_apply 2 _ (Fin.last 3)).comp continuous_subtypeVal)
        continuous_const
    have hcov : {z : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | 0 ≤ z.val (Fin.last 3)} ∪
        {z | z.val (Fin.last 3) ≤ 0} = univ := by ext z; simp [le_total]
    rw [← continuousOn_univ, ← hcov]
    refine ContinuousOn.union_of_isClosed ?_ ?_ hU hL
    · exact (he.continuous.comp (continuous_subtypeVal.comp hproj_cont)).continuousOn.congr
        fun z hz ↦ ite_eq_left hz
    · refine (hg_cont.comp hproj_cont).continuousOn.congr fun z hz ↦ ?_
      by_cases h0 : 0 ≤ z.val (Fin.last 3)
      · have hz0 : z.val (Fin.last 3) = 0 := le_antisymm hz h0
        have hnorm1 : ‖(proj z : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
          have hsq := hproj_norm_sq z
          rw [hz0, zero_pow two_ne_zero, add_zero] at hsq
          nlinarith [norm_nonneg (proj z : EuclideanSpace ℝ (Fin 3))]
        exact (ite_eq_left h0).trans (hg_bdry (proj z) hnorm1).symm
      · exact ite_eq_right h0
  have hfun_inj : Function.Injective hfun := by
    intro z₁ z₂ heq
    have hsame : proj z₁ = proj z₂ ∧ (0 ≤ z₁.val (Fin.last 3) ↔ 0 ≤ z₂.val (Fin.last 3)) := by
      by_cases h1 : 0 ≤ z₁.val (Fin.last 3) <;> by_cases h2 : 0 ≤ z₂.val (Fin.last 3)
      · simp only [hfun, ite_eq_left h1, ite_eq_left h2] at heq
        exact ⟨Subtype.ext (he.injective heq), iff_of_true h1 h2⟩
      · exfalso
        simp only [hfun, ite_eq_left h1, ite_eq_right h2] at heq
        have hlt2 : ‖(proj z₂ : EuclideanSpace ℝ (Fin 3))‖ < 1 := by
          have hsq := hproj_norm_sq z₂
          nlinarith [sq_pos_of_neg (lt_of_not_ge h2),
            norm_nonneg (proj z₂ : EuclideanSpace ℝ (Fin 3))]
        have hmem : g (proj z₂) ∈ (e '' closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1)ᶜ :=
          hg_int ▸ ⟨proj z₂, hlt2, rfl⟩
        exact hmem (heq ▸ ⟨(proj z₁).val, (proj z₁).property, rfl⟩)
      · exfalso
        simp only [hfun, ite_eq_right h1, ite_eq_left h2] at heq
        have hlt1 : ‖(proj z₁ : EuclideanSpace ℝ (Fin 3))‖ < 1 := by
          have hsq := hproj_norm_sq z₁
          nlinarith [sq_pos_of_neg (lt_of_not_ge h1),
            norm_nonneg (proj z₁ : EuclideanSpace ℝ (Fin 3))]
        have hmem : g (proj z₁) ∈ (e '' closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1)ᶜ :=
          hg_int ▸ ⟨proj z₁, hlt1, rfl⟩
        exact hmem (heq.symm ▸ ⟨(proj z₂).val, (proj z₂).property, rfl⟩)
      · simp only [hfun, ite_eq_right h1, ite_eq_right h2] at heq
        exact ⟨hg_inj heq, iff_of_false h1 h2⟩
    ext i
    refine Fin.lastCases ?_ (fun j ↦
      congrArg (fun v : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ v.val j) hsame.1) i
    have hsq1 := hproj_norm_sq z₁; have hsq2 := hproj_norm_sq z₂; rw [hsame.1] at hsq1
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (by linarith :
        (z₁.val (Fin.last 3)) ^ 2 = (z₂.val (Fin.last 3)) ^ 2) with h | h
    · exact h
    · by_cases h1 : 0 ≤ z₁.val (Fin.last 3)
      · have h2 := hsame.2.mp h1; linarith
      · have h2 : ¬ 0 ≤ z₂.val (Fin.last 3) := fun h2' ↦ h1 (hsame.2.mpr h2'); linarith
  have hfun_surj : Function.Surjective hfun := by
    intro y
    by_cases hy : y ∈ e '' closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1
    · rcases hy with ⟨v, hv, rfl⟩
      have hsq : 0 ≤ 1 - ‖v‖ ^ 2 := by
        have := mem_closedBall_zero_iff.mp hv; nlinarith [norm_nonneg v]
      let zvec : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2
        (Fin.snoc (α := fun _ ↦ ℝ) (fun i : Fin 3 ↦ v i) (Real.sqrt (1 - ‖v‖ ^ 2)))
      have hzmem : zvec ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := by
        rw [mem_sphere_zero_iff_norm]
        have h2 : ‖zvec‖ ^ 2 = 1 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
          have hv2 : ∑ i : Fin 3, (v i) ^ 2 = ‖v‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
          simp only [zvec, Fin.snoc_castSucc, Fin.snoc_last, Real.norm_eq_abs, sq_abs,
            Real.sq_sqrt hsq]; linarith
        nlinarith [norm_nonneg zvec]
      have hpos : 0 ≤ zvec (Fin.last 3) := by
        change 0 ≤ Fin.snoc (α := fun _ ↦ ℝ) (fun i : Fin 3 ↦ v i) (Real.sqrt (1 - ‖v‖ ^ 2))
          (Fin.last 3)
        rw [Fin.snoc_last]; exact Real.sqrt_nonneg _
      refine ⟨⟨zvec, hzmem⟩, ?_⟩
      simp only [hfun, ite_eq_left hpos]; congr 1; ext i; simp [proj, zvec]
    · rcases (hg_int.symm ▸ hy : y ∈ g '' {x | ‖(x : EuclideanSpace ℝ (Fin 3))‖ < 1}) with
        ⟨x, hx, rfl⟩
      have hpos : 0 < 1 - ‖(x : EuclideanSpace ℝ (Fin 3))‖ ^ 2 := by
        have hlt : ‖(x : EuclideanSpace ℝ (Fin 3))‖ < 1 := hx
        nlinarith [norm_nonneg (x : EuclideanSpace ℝ (Fin 3))]
      let zvec : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2
        (Fin.snoc (α := fun _ ↦ ℝ) (fun i : Fin 3 ↦ x.val i) (-Real.sqrt (1 - ‖x.val‖ ^ 2)))
      have hzmem : zvec ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := by
        rw [mem_sphere_zero_iff_norm]
        have h2 : ‖zvec‖ ^ 2 = 1 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
          have hv2 : ∑ i : Fin 3, (x.val i) ^ 2 = ‖x.val‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
          simp only [zvec, Fin.snoc_castSucc, Fin.snoc_last, Real.norm_eq_abs, sq_abs,
            neg_sq, Real.sq_sqrt hpos.le]; linarith
        nlinarith [norm_nonneg zvec]
      have hneg : ¬ 0 ≤ zvec (Fin.last 3) := by
        change ¬ 0 ≤ Fin.snoc (α := fun _ ↦ ℝ) (fun i : Fin 3 ↦ x.val i)
          (-Real.sqrt (1 - ‖x.val‖ ^ 2)) (Fin.last 3)
        rw [Fin.snoc_last, not_le, neg_lt_zero]; exact Real.sqrt_pos.mpr hpos
      refine ⟨⟨zvec, hzmem⟩, ?_⟩
      simp only [hfun, ite_eq_right hneg]; congr 1; apply Subtype.ext; ext i; simp [proj, zvec]
  exact ⟨(hfun_cont.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective hfun ⟨hfun_inj, hfun_surj⟩)).symm⟩

/-- An irreducible (`IsSphereBoundsBall`) closed connected smooth 3-manifold `M` written as a
connected sum `M ≃ N₁ # N₂` of two closed connected smooth 3-manifolds has one summand smoothly
diffeomorphic to `S³`. -/
@[megatheorem_corollary]
private theorem nonempty_diffeomorph_sphere_or_of_isSphereBoundsBall
    {M N₁ N₂ : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [TopologicalSpace N₁] [T2Space N₁] [CompactSpace N₁] [ConnectedSpace N₁]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N₁] [IsManifold (𝓡 3) ∞ N₁]
    [TopologicalSpace N₂] [T2Space N₂] [CompactSpace N₂] [ConnectedSpace N₂]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N₂] [IsManifold (𝓡 3) ∞ N₂]
    (hM : IsSphereBoundsBall M) (hsum : IsSmoothConnectedSum M N₁ N₂) :
    Nonempty (N₁ ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∨
      Nonempty (N₂ ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  obtain ⟨e₁, e₂, h₁, h₂, d₁, d₂, ⟨φ⟩⟩ := (isSmoothConnectedSum_iff).mp hsum
  let _ := ConnectedSum.chartedSpace (H := EuclideanSpace ℝ (Fin 3)) h₁ h₂
  have _ : T2Space (ConnectedSum e₁ e₂) := ConnectedSum.t2Space h₁ h₂
  have _ : IsManifold (𝓡 3) ∞ (ConnectedSum e₁ e₂) := ConnectedSum.isManifold h₁ h₂ d₁ d₂
  have hX : IsSphereBoundsBall (ConnectedSum e₁ e₂) := φ.toHomeomorph.symm.isSphereBoundsBall hM
  have hinv_norm : ∀ v : EuclideanSpace ℝ (Fin 3), v ≠ 0 →
      ‖EuclideanGeometry.inversion (0 : EuclideanSpace ℝ (Fin 3)) 1 v‖ = ‖v‖⁻¹ := fun v hv ↦ by
    rw [EuclideanGeometry.inversion, dist_zero_right, vsub_eq_sub, sub_zero, vadd_eq_add,
      add_zero, norm_smul, Real.norm_of_nonneg (by positivity), one_div, inv_pow, sq, mul_inv,
      mul_assoc, inv_mul_cancel₀ (norm_pos_iff.mpr hv).ne', mul_one]
  have hinv_unit : ∀ v : EuclideanSpace ℝ (Fin 3), ‖v‖ = 1 →
      EuclideanGeometry.inversion (0 : EuclideanSpace ℝ (Fin 3)) 1 v = v := fun v hv ↦ by
    rw [EuclideanGeometry.inversion, dist_zero_right, vsub_eq_sub, sub_zero, vadd_eq_add,
      add_zero, hv]; simp
  have hne0 : ∀ s : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      e₁ s.val ∈ ConnectedSum.puncture e₁ := fun s ↦ ConnectedSum.mem_puncture.mpr fun hs ↦ by
    have h1 := mem_sphere_zero_iff_norm.mp s.property
    rw [h₁.injective hs, norm_zero] at h1; norm_num at h1
  let f : C((TopCat.sphere 2 : TopCat.{u}), ConnectedSum e₁ e₂) :=
    ⟨fun s ↦ ConnectedSum.inl e₁ e₂ ⟨e₁ s.down.val, hne0 s.down⟩,
      (ConnectedSum.continuous_inl e₁ e₂).comp
        ((h₁.continuous.comp (continuous_subtypeVal.comp continuous_uliftDown)).subtype_mk _)⟩
  have hf_closed : IsClosedEmbedding f := f.continuous.isClosedEmbedding fun s t hst ↦
    ULift.ext (Subtype.ext (h₁.injective
      (congrArg Subtype.val (ConnectedSum.inl_injective h₂.injective hst))))
  let collar : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → ConnectedSum e₁ e₂ :=
    fun p ↦ ConnectedSum.inl e₁ e₂ ⟨e₁ (Real.exp p.2 • p.1.val),
      ConnectedSum.mem_puncture.mpr fun h0 ↦ by
        have hnorm := congrArg norm (h₁.injective h0)
        rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos p.2).le,
          mem_sphere_zero_iff_norm.mp p.1.property, mul_one, norm_zero] at hnorm
        exact (Real.exp_pos p.2).ne' hnorm⟩
  have hcollar_open : IsOpenEmbedding collar := by
    let ψHomeo : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ ≃ₜ
        ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) :=
      { toFun := fun p ↦ ⟨Real.exp p.2 • p.1.val, fun h0 ↦ by
          have hnorm := congrArg norm h0
          rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos p.2).le,
            mem_sphere_zero_iff_norm.mp p.1.property, mul_one, norm_zero] at hnorm
          exact (Real.exp_pos p.2).ne' hnorm⟩
        invFun := fun v ↦
          (⟨‖v.val‖⁻¹ • v.val, by
            rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
              inv_mul_cancel₀ (norm_ne_zero_iff.mpr v.property)]⟩, Real.log ‖v.val‖)
        left_inv := fun ⟨s, t⟩ ↦ by
          have hnorm : ‖Real.exp t • s.val‖ = Real.exp t := by
            rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos t).le,
              mem_sphere_zero_iff_norm.mp s.property, mul_one]
          ext
          · simp [hnorm, smul_smul]
          · simp [hnorm]
        right_inv := fun ⟨v, hv⟩ ↦ by
          ext : 1; simp [Real.exp_log (norm_pos_iff.mpr hv), smul_smul,
            mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv)]
        continuous_toFun := ((Real.continuous_exp.comp continuous_snd).smul
          (continuous_subtypeVal.comp continuous_fst)).subtype_mk _
        continuous_invFun := (((continuous_subtypeVal.norm.inv₀ fun v ↦
          norm_ne_zero_iff.mpr v.property).smul continuous_subtypeVal).subtype_mk fun v ↦ by
            simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr v.property)]).prodMk
              (continuous_subtypeVal.norm.log fun v ↦ norm_ne_zero_iff.mpr v.property) }
    have hcomp : collar = ConnectedSum.inl e₁ e₂ ∘
        (fun v : ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) ↦
          ⟨e₁ v.val, ConnectedSum.mem_puncture.mpr fun h0 ↦ v.property (h₁.injective h0)⟩) ∘
          ψHomeo := rfl
    rw [hcomp]
    refine (ConnectedSum.isOpenEmbedding_inl h₁ h₂).comp (IsOpenEmbedding.comp ?_
      ψHomeo.isOpenEmbedding)
    exact ((ConnectedSum.puncture e₁).isOpen.isOpenEmbedding_subtypeVal.of_comp_iff _).mp
      (h₁.comp isOpen_compl_singleton.isOpenEmbedding_subtypeVal)
  have hf_flat : IsLocallyFlat (EuclideanSpace ℝ (Fin 2)) ℝ f := by
    have h1 : IsLocallyFlat (EuclideanSpace ℝ (Fin 2)) ℝ
        (collar ∘ fun s : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ (s, (0 : ℝ))) :=
      (isLocallyFlat_prodMkLeft (N := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
        (F := EuclideanSpace ℝ (Fin 2)) (F' := ℝ)).isOpenEmbedding_comp hcollar_open
    have h2 : (f : TopCat.sphere.{u} 2 → ConnectedSum e₁ e₂) =
        (collar ∘ fun s : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ (s, (0 : ℝ))) ∘
          Homeomorph.ulift := by
      ext s; exact congrArg (ConnectedSum.inl e₁ e₂) (Subtype.ext (by simp [Homeomorph.ulift]))
    exact h2 ▸ h1.comp_homeomorph Homeomorph.ulift
  obtain ⟨g, hg_closed, hg_bdry⟩ := (isSphereBoundsBall_iff _).mp hX f hf_closed hf_flat
  let A₁ : Set (ConnectedSum e₁ e₂) := ConnectedSum.inl e₁ e₂ '' {x : ConnectedSum.puncture e₁ |
    x.val ∉ e₁ '' closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1}
  let A₂ : Set (ConnectedSum e₁ e₂) := ConnectedSum.inr e₁ e₂ '' {y : ConnectedSum.puncture e₂ |
    y.val ∉ e₂ '' closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1}
  have hA₁_open : IsOpen A₁ := (ConnectedSum.isOpenEmbedding_inl h₁ h₂).isOpenMap _
    (((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1).image
      h₁.continuous).isClosed.isOpen_compl.preimage continuous_subtypeVal)
  have hA₂_open : IsOpen A₂ := (ConnectedSum.isOpenEmbedding_inr h₁ h₂).isOpenMap _
    (((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1).image
      h₂.continuous).isClosed.isOpen_compl.preimage continuous_subtypeVal)
  have hA₁A₂_disj : Disjoint A₁ A₂ := Set.disjoint_left.mpr fun p ⟨x, hx, hpx⟩ ⟨y, hy, hpy⟩ ↦ by
    obtain ⟨v, hv, hvx, hvy⟩ :=
      (ConnectedSum.inl_eq_inr_iff h₁.injective).mp (hpx.trans hpy.symm)
    by_cases hv1 : ‖v‖ ≤ 1
    · exact hx ⟨v, mem_closedBall_zero_iff.mpr hv1, hvx⟩
    · push Not at hv1
      have hinv1 : ‖EuclideanGeometry.inversion (0 : EuclideanSpace ℝ (Fin 3)) 1 v‖ ≤ 1 := by
        rw [hinv_norm v hv]; exact inv_le_one_of_one_le₀ hv1.le
      exact hy ⟨_, mem_closedBall_zero_iff.mpr hinv1, hvy⟩
  have hA₁S_disj : Disjoint A₁ (range f) := Set.disjoint_left.mpr fun _ ⟨x, hx, hpx⟩ ⟨s, hs⟩ ↦ by
    have hval := congrArg Subtype.val
      (ConnectedSum.inl_injective h₂.injective (hs.trans hpx.symm)).symm
    exact hx ⟨s.down.val,
      mem_closedBall_zero_iff.mpr (mem_sphere_zero_iff_norm.mp s.down.property).le, hval.symm⟩
  have hA₂S_disj : Disjoint A₂ (range f) := Set.disjoint_left.mpr fun _ ⟨y, hy, hpy⟩ ⟨s, hs⟩ ↦ by
    obtain ⟨v, _, hvx, hvy⟩ :=
      (ConnectedSum.inl_eq_inr_iff h₁.injective).mp (hs.trans hpy.symm)
    rw [h₁.injective hvx, hinv_unit s.down.val (mem_sphere_zero_iff_norm.mp s.down.property)] at hvy
    exact hy ⟨s.down.val,
      mem_closedBall_zero_iff.mpr (mem_sphere_zero_iff_norm.mp s.down.property).le, hvy⟩
  have hpart : A₁ ∪ A₂ = (range f)ᶜ := by
    ext p; simp only [mem_union, mem_compl_iff]
    refine ⟨fun h hp ↦ h.elim (fun h1 ↦ Set.disjoint_left.mp hA₁S_disj h1 hp)
      (fun h2 ↦ Set.disjoint_left.mp hA₂S_disj h2 hp), fun hp ↦ ?_⟩
    obtain ⟨x | y, rfl⟩ := ConnectedSum.mk_surjective e₁ e₂ p
    · rw [ConnectedSum.mk_inl] at hp ⊢
      by_cases hx : x.val ∈ e₁ '' closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1
      · rcases hx with ⟨v, hv, hvx⟩
        have hv0 : v ≠ 0 := fun h0 ↦ ConnectedSum.mem_puncture.mp x.property (by rw [← hvx, h0])
        have hv_lt : ‖v‖ < 1 := lt_of_le_of_ne (mem_closedBall_zero_iff.mp hv) fun h1 ↦
          hp ⟨ULift.up ⟨v, mem_sphere_zero_iff_norm.mpr h1⟩,
            congrArg (ConnectedSum.inl e₁ e₂) (Subtype.ext hvx)⟩
        right
        have hinv_gt : 1 < ‖EuclideanGeometry.inversion (0 : EuclideanSpace ℝ (Fin 3)) 1 v‖ := by
          rw [hinv_norm v hv0]; exact one_lt_inv_iff₀.mpr ⟨norm_pos_iff.mpr hv0, hv_lt⟩
        have hy_mem := ConnectedSum.apply_inversion_mem_puncture h₂.injective hv0
        refine ⟨⟨e₂ (EuclideanGeometry.inversion 0 1 v), hy_mem⟩, fun ⟨w, hw, hwe⟩ ↦ by
          rw [h₂.injective hwe, mem_closedBall_zero_iff] at hw; linarith, ?_⟩
        have hgl := ConnectedSum.inl_eq_inr (e₁ := e₁) (e₂ := e₂) v
          (by rw [hvx]; exact x.property) hy_mem
        have hx_eq : (⟨e₁ v, by rw [hvx]; exact x.property⟩ : ConnectedSum.puncture e₁) = x :=
          Subtype.ext hvx
        simpa [hx_eq] using hgl.symm
      · exact Or.inl ⟨x, hx, rfl⟩
    · rw [ConnectedSum.mk_inr] at hp ⊢
      by_cases hy : y.val ∈ e₂ '' closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1
      · rcases hy with ⟨w, hw, hwy⟩
        have hw0 : w ≠ 0 := fun h0 ↦ ConnectedSum.mem_puncture.mp y.property (by rw [← hwy, h0])
        have hw_lt : ‖w‖ < 1 := lt_of_le_of_ne (mem_closedBall_zero_iff.mp hw) fun h1 ↦ by
          refine hp ⟨ULift.up ⟨w, mem_sphere_zero_iff_norm.mpr h1⟩, ?_⟩
          have hinv_w := hinv_unit w h1
          have hgl := ConnectedSum.inl_eq_inr (e₁ := e₁) (e₂ := e₂) w
            (hne0 ⟨w, mem_sphere_zero_iff_norm.mpr h1⟩) (by rw [hinv_w, hwy]; exact y.property)
          have hy_eq : (⟨e₂ (EuclideanGeometry.inversion 0 1 w), by
              rw [hinv_w, hwy]; exact y.property⟩ : ConnectedSum.puncture e₂) = y :=
            Subtype.ext (show e₂ (EuclideanGeometry.inversion 0 1 w) = y.val by rw [hinv_w, hwy])
          simpa [f, hy_eq] using hgl
        left
        have hinv_gt : 1 < ‖EuclideanGeometry.inversion (0 : EuclideanSpace ℝ (Fin 3)) 1 w‖ := by
          rw [hinv_norm w hw0]; exact one_lt_inv_iff₀.mpr ⟨norm_pos_iff.mpr hw0, hw_lt⟩
        have hx_mem := ConnectedSum.apply_inversion_mem_puncture h₁.injective hw0
        refine ⟨⟨e₁ (EuclideanGeometry.inversion 0 1 w), hx_mem⟩, fun ⟨v, hv, hve⟩ ↦ by
          rw [h₁.injective hve, mem_closedBall_zero_iff] at hv; linarith, ?_⟩
        have hgl := ConnectedSum.inl_inversion_eq_inr (e₁ := e₁) (e₂ := e₂) hx_mem
          (by rw [hwy]; exact y.property)
        have hy_eq : (⟨e₂ w, by rw [hwy]; exact y.property⟩ : ConnectedSum.puncture e₂) = y :=
          Subtype.ext hwy
        simpa [hy_eq] using hgl
      · exact Or.inr ⟨y, hy, rfl⟩
  have hSide_conn : ∀ {N : Type u} [TopologicalSpace N] [T2Space N] [ConnectedSpace N]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {e : EuclideanSpace ℝ (Fin 3) → N}
      (he : IsOpenEmbedding e) (ι : ConnectedSum.puncture e → ConnectedSum e₁ e₂),
      Continuous ι → IsConnected (ι '' {x : ConnectedSum.puncture e |
        x.val ∉ e '' closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1}) :=
    fun {N} _ _ _ _ {e} he ι hι ↦ by
      let j : ↥((e '' closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1)ᶜ) → ConnectedSum e₁ e₂ :=
        fun x ↦ ι ⟨x.val, ConnectedSum.mem_puncture.mpr fun h0 ↦
          x.property ⟨0, mem_closedBall_self zero_le_one, h0.symm⟩⟩
      have hrange : range j = ι '' {x : ConnectedSum.puncture e |
          x.val ∉ e '' closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1} := by
        ext p; simp only [mem_range, mem_image, mem_ofPred_eq, Subtype.exists]
        exact ⟨fun ⟨x, hx, h⟩ ↦ ⟨x, ConnectedSum.mem_puncture.mpr fun h0 ↦
            hx ⟨0, mem_closedBall_self zero_le_one, h0.symm⟩, hx, h⟩,
          fun ⟨x, _, hx, h⟩ ↦ ⟨x, hx, h⟩⟩
      rw [← hrange]
      have _ : ConnectedSpace ↥((e '' closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1)ᶜ) :=
        Subtype.connectedSpace (isConnected_compl_image_closedBall he)
      exact isConnected_range (hι.comp (continuous_subtypeVal.subtype_mk _))
  have hA₁_conn : IsConnected A₁ := hSide_conn h₁ _ (ConnectedSum.continuous_inl e₁ e₂)
  have hA₂_conn : IsConnected A₂ := hSide_conn h₂ _ (ConnectedSum.continuous_inr e₁ e₂)
  let B : Opens (EuclideanSpace ℝ (Fin 3)) := ⟨ball 0 1, isOpen_ball⟩
  let intMap : B → ConnectedSum e₁ e₂ :=
    fun v ↦ g (ULift.up ⟨v.val, ball_subset_closedBall v.property⟩)
  have hint_cont : Continuous intMap :=
    g.continuous.comp (continuous_uliftUp.comp (continuous_subtypeVal.subtype_mk _))
  have hint_inj : Function.Injective intMap := fun v w hvw ↦ by
    have h1 := hg_closed.injective (a₁ := ULift.up ⟨v.val, ball_subset_closedBall v.property⟩)
      (a₂ := ULift.up ⟨w.val, ball_subset_closedBall w.property⟩) hvw
    have h2 := congrArg (fun d : TopCat.disk.{u} 3 ↦ d.down.val) h1
    exact Subtype.ext h2
  have hD_open : IsOpen (range intMap) :=
    (hint_cont.isOpenEmbedding_of_injective (E := EuclideanSpace ℝ (Fin 3))
      (F := EuclideanSpace ℝ (Fin 3)) hint_inj rfl).isOpen_range
  have hD_conn : IsConnected (range intMap) := by
    have _ : ConnectedSpace B :=
      Subtype.connectedSpace ⟨⟨0, mem_ball_self zero_lt_one⟩, (convex_ball 0 1).isPreconnected⟩
    exact isConnected_range hint_cont
  have hD_sub : range intMap ⊆ A₁ ∪ A₂ := by
    rw [hpart]; rintro _ ⟨v, rfl⟩ ⟨s, hs⟩
    have hnorm := congrArg (fun d : TopCat.disk.{u} 3 ↦ ‖d.down.val‖)
      (hg_closed.injective (hs.symm.trans (ContinuousMap.congr_fun hg_bdry s).symm))
    have hv1 : ‖v.val‖ < 1 := mem_ball_zero_iff.mp v.property
    have hs1 : ‖s.down.val‖ = 1 := mem_sphere_zero_iff_norm.mp s.down.property
    change ‖v.val‖ = ‖s.down.val‖ at hnorm; linarith
  have hD_eq_inter : range intMap = range g ∩ (range f)ᶜ := by
    ext p; simp only [mem_inter_iff, mem_compl_iff, mem_range]
    refine ⟨fun ⟨v, hv⟩ ↦ ⟨⟨ULift.up ⟨v.val, ball_subset_closedBall v.property⟩, hv⟩,
      by simpa [hpart] using hD_sub ⟨v, hv⟩⟩, fun ⟨⟨d, hd⟩, hnot⟩ ↦ ?_⟩
    subst hd
    have hlt : ‖d.down.val‖ < 1 :=
      lt_of_le_of_ne (mem_closedBall_zero_iff.mp d.down.property) fun h1 ↦
      hnot ⟨ULift.up ⟨d.down.val, mem_sphere_zero_iff_norm.mpr h1⟩,
        (ContinuousMap.congr_fun hg_bdry
          (ULift.up ⟨d.down.val, mem_sphere_zero_iff_norm.mpr h1⟩)).symm⟩
    exact ⟨⟨d.down.val, mem_ball_zero_iff.mpr hlt⟩, rfl⟩
  have finish : ∀ {N : Type u} [TopologicalSpace N] [T2Space N] [CompactSpace N] [ConnectedSpace N]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
      {e : EuclideanSpace ℝ (Fin 3) → N} (he : IsOpenEmbedding e)
      (ι : ConnectedSum.puncture e → ConnectedSum e₁ e₂) (hι : IsOpenEmbedding ι)
      {A : Set (ConnectedSum e₁ e₂)} (_ : A = ι '' {x : ConnectedSum.puncture e |
        x.val ∉ e '' closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1})
      (_ : IsConnected A) (_ : Disjoint A (range f)) (_ : range intMap ⊆ A)
      (_ : ∀ x : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1, ‖x.val‖ = 1 →
        ∃ hx : e x.val ∈ ConnectedSum.puncture e, g (ULift.up x) = ι ⟨e x.val, hx⟩),
      Nonempty (N ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    fun {N} _ _ _ _ _ _ {e} he ι hι {A} hA_def hA_conn hAS_disj hDA hbd_ι ↦ by
      have hDeq : range intMap = A := by
        have hclopen : IsClopen {p : A | (p : ConnectedSum e₁ e₂) ∈ range intMap} := by
          refine ⟨?_, hD_open.preimage continuous_subtypeVal⟩
          have heq : {p : A | (p : ConnectedSum e₁ e₂) ∈ range intMap} =
              (Subtype.val : A → ConnectedSum e₁ e₂) ⁻¹' range g := by
            ext ⟨p, hp⟩
            simp only [mem_ofPred_eq, mem_preimage, hD_eq_inter, mem_inter_iff, mem_compl_iff]
            exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, Set.disjoint_left.mp hAS_disj hp⟩⟩
          rw [heq]; exact hg_closed.isClosed_range.preimage continuous_subtypeVal
        obtain ⟨p₀, hp₀⟩ := hD_conn.nonempty
        have _ : ConnectedSpace A := Subtype.connectedSpace hA_conn
        have huniv := hclopen.eq_univ ⟨⟨p₀, hDA hp₀⟩, hp₀⟩
        exact Set.Subset.antisymm hDA fun p hp ↦
          show (⟨p, hp⟩ : A) ∈ {q : A | (q : ConnectedSum e₁ e₂) ∈ range intMap} from
            huniv ▸ mem_univ _
      have hgrange : range g ⊆ range ι := by
        rintro _ ⟨d, rfl⟩
        by_cases h1 : ‖d.down.val‖ = 1
        · obtain ⟨hx, hgx⟩ := hbd_ι d.down h1; exact ⟨⟨e d.down.val, hx⟩, hgx.symm⟩
        · have hlt : ‖d.down.val‖ < 1 :=
            lt_of_le_of_ne (mem_closedBall_zero_iff.mp d.down.property) h1
          have hpA : g d ∈ A := hDeq ▸ ⟨⟨d.down.val, mem_ball_zero_iff.mpr hlt⟩, rfl⟩
          rw [hA_def] at hpA; rcases hpA with ⟨x, _, hx⟩; exact ⟨x, hx⟩
      let gN : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 → N := fun x ↦
        ((hι.isEmbedding.toHomeomorph.symm ⟨g (ULift.up x), hgrange ⟨ULift.up x, rfl⟩⟩) :
          ConnectedSum.puncture e).val
      have hgN_ι : ∀ x, ι ⟨gN x,
          (hι.isEmbedding.toHomeomorph.symm
            ⟨g (ULift.up x), hgrange ⟨ULift.up x, rfl⟩⟩).property⟩ =
          g (ULift.up x) := fun x ↦
        congrArg Subtype.val
          (hι.isEmbedding.toHomeomorph.apply_symm_apply ⟨g (ULift.up x), hgrange ⟨ULift.up x, rfl⟩⟩)
      have hgN_cont : Continuous gN :=
        continuous_subtypeVal.comp (hι.isEmbedding.toHomeomorph.symm.continuous.comp
          ((g.continuous.comp continuous_uliftUp).subtype_mk _))
      have hgN_inj : Function.Injective gN := fun x y hxy ↦ by
        have h1 : ι ⟨gN x, _⟩ = ι ⟨gN y, _⟩ := congrArg ι (Subtype.ext hxy)
        rw [hgN_ι x, hgN_ι y] at h1; exact ULift.up.inj (hg_closed.injective h1)
      have hgN_bdry : ∀ x : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1, ‖x.val‖ = 1 →
          gN x = e x.val := fun x hx ↦ by
        obtain ⟨_, hgx⟩ := hbd_ι x hx
        exact congrArg Subtype.val (hι.injective ((hgN_ι x).trans hgx))
      have hgN_int :
          gN '' {x | ‖x.val‖ < 1} = (e '' closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1)ᶜ := by
        ext y; constructor
        · rintro ⟨x, hx, rfl⟩
          have hmem : g (ULift.up x) ∈ A := hDeq ▸ ⟨⟨x.val, mem_ball_zero_iff.mpr hx⟩, rfl⟩
          rw [hA_def] at hmem; rcases hmem with ⟨z, hz, hzx⟩
          have : z.val = gN x := congrArg Subtype.val (hι.injective (hzx.trans (hgN_ι x).symm))
          rwa [← this]
        · intro hy
          have hy0 : y ∈ ConnectedSum.puncture e := ConnectedSum.mem_puncture.mpr fun h0 ↦
            hy ⟨0, mem_closedBall_self zero_le_one, h0.symm⟩
          have hmem : ι ⟨y, hy0⟩ ∈ range intMap := hDeq.symm ▸ (hA_def ▸ ⟨⟨y, hy0⟩, hy, rfl⟩)
          rcases hmem with ⟨v, hv⟩
          exact ⟨⟨v.val, ball_subset_closedBall v.property⟩, mem_ball_zero_iff.mp v.property,
            congrArg Subtype.val
            (hι.injective ((hgN_ι ⟨v.val, ball_subset_closedBall v.property⟩).trans hv))⟩
      obtain ⟨eHomeo⟩ := nonempty_homeomorph_sphere_three_of_two_balls he hgN_cont hgN_inj
        hgN_bdry hgN_int
      have _ : SecondCountableTopology N :=
        ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) N
      exact PaperLib.Topology.ManifoldStabilization.nonempty_diffeomorph_three_of_homeomorph eHomeo
  have hD_side : range intMap ⊆ A₁ ∨ range intMap ⊆ A₂ := by
    by_cases h1 : (range intMap ∩ A₁).Nonempty
    · refine Or.inl fun p hp ↦ (hD_sub hp).elim id fun hp2 ↦ ?_
      obtain ⟨q, _, hq1, hq2⟩ := hD_conn.isPreconnected A₁ A₂ hA₁_open hA₂_open hD_sub
        h1 ⟨p, hp, hp2⟩
      exact (Set.disjoint_left.mp hA₁A₂_disj hq1 hq2).elim
    · exact Or.inr fun p hp ↦ (hD_sub hp).elim (fun hp1 ↦ (h1 ⟨p, hp, hp1⟩).elim) id
  rcases hD_side with hDA₁ | hDA₂
  · exact Or.inl (finish h₁ _ (ConnectedSum.isOpenEmbedding_inl h₁ h₂) rfl hA₁_conn hA₁S_disj
      hDA₁ fun x hx ↦ ⟨hne0 ⟨x.val, mem_sphere_zero_iff_norm.mpr hx⟩,
        ContinuousMap.congr_fun hg_bdry (ULift.up ⟨x.val, mem_sphere_zero_iff_norm.mpr hx⟩)⟩)
  · refine Or.inr (finish h₂ _ (ConnectedSum.isOpenEmbedding_inr h₁ h₂) rfl hA₂_conn hA₂S_disj
      hDA₂ fun x hx ↦ ?_)
    have hx0 : x.val ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hx; norm_num at hx
    have hinv_x := hinv_unit x.val hx
    have hy_mem : e₂ x.val ∈ ConnectedSum.puncture e₂ := by
      rw [← hinv_x]; exact ConnectedSum.apply_inversion_mem_puncture h₂.injective hx0
    refine ⟨hy_mem, ?_⟩
    have h1 : g (ULift.up x) = ConnectedSum.inl e₁ e₂
        ⟨e₁ x.val, hne0 ⟨x.val, mem_sphere_zero_iff_norm.mpr hx⟩⟩ :=
      ContinuousMap.congr_fun hg_bdry (ULift.up ⟨x.val, mem_sphere_zero_iff_norm.mpr hx⟩)
    have h2 := ConnectedSum.inl_eq_inr (e₁ := e₁) (e₂ := e₂) x.val
      (hne0 ⟨x.val, mem_sphere_zero_iff_norm.mpr hx⟩)
      (ConnectedSum.apply_inversion_mem_puncture h₂.injective hx0)
    have hsub : (⟨e₂ (EuclideanGeometry.inversion 0 1 x.val),
        ConnectedSum.apply_inversion_mem_puncture h₂.injective hx0⟩ : ConnectedSum.puncture e₂) =
        ⟨e₂ x.val, hy_mem⟩ := Subtype.ext (congrArg e₂ hinv_x)
    exact h1.trans (hsub ▸ h2)

end ReductionHelpers

/-! ### 3. Perelman's Geometrization Theorem (Derived from `thurston_perelman_geometrization`) -/

section GeometrizationTheorem

/-- **Perelman's geometrization theorem** (Perelman 2002–2003; Thurston 1982; Kirby Problem 3.45):
every closed orientable irreducible smooth 3-manifold admits a geometric torus decomposition into
Seifert-fibered and finite-volume hyperbolic pieces (`TauCeti.GeometrizationConjecture`).

Derived as a corollary of the full prime-and-geometric decomposition theorem
`PaperLib.Topology.Manifold.thurston_perelman_geometrization`. -/
@[megatheorem_corollary]
theorem perelman_geometrization : GeometrizationConjecture.{u} := by
  rw [geometrizationConjecture_iff]
  intro M _ _ _ _ _ _ hIrr
  have _ : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) M
  obtain ⟨k, P, hTop, hT2, hComp, hConn, hSC, hChart, hMan, hOri, hPrime, hIter, hDecomp⟩ :=
    thurston_perelman_geometrization (M := M)
  cases k with
  | zero =>
    obtain ⟨Φ⟩ := (isSmoothIteratedConnectedSum_zero_iff P).mp hIter
    have hSeif : IsSeifertFibered M :=
      Φ.toHomeomorph.isSeifertFibered_iff.mpr isSeifertFibered_sphere_three
    exact exists_isGeometricTorusDecomposition_of_isSeifertFibered hSeif
  | succ k =>
    obtain ⟨N, hTopN, hT2N, hCompN, hChartN, hManN, hIterN, hsum⟩ :=
      (isSmoothIteratedConnectedSum_succ_iff P).mp hIter
    have _ : ConnectedSpace N := connectedSpace_of_isSmoothIteratedConnectedSum hIterN
    rcases nonempty_diffeomorph_sphere_or_of_isSphereBoundsBall hIrr hsum with hP | hN
    · obtain ⟨dP⟩ := hP; exact ((hPrime 0).isEmpty_diffeomorph_sphere.false dP).elim
    · obtain ⟨dN⟩ := hN
      obtain ⟨Φ⟩ := nonempty_diffeomorph_of_isSmoothConnectedSum_sphere hsum dN
      obtain ⟨n, T, hT⟩ := hDecomp 0
      exact ⟨n, fun i ↦ (⟨Φ.symm, Φ.symm.continuous⟩ : C(P 0, M)).comp (T i),
        isGeometricTorusDecomposition_of_diffeomorph Φ hT.toIsGeometricTorusDecomposition⟩

end GeometrizationTheorem

/-! ### 4. Three-Dimensional Poincaré Theorems and Geometrization Corollaries -/

section PoincareCorollaries

/-- **Perelman's topological Poincaré theorem** (Perelman 2002–2003; Moise 1952; Munkres 1960):
every closed simply connected topological 3-manifold is homeomorphic to the round 3-sphere
`S³ ⊆ ℝ⁴`. -/
@[megatheorem_corollary]
theorem perelman_poincare_homeomorph
    {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [SimplyConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] :
    Nonempty (M ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  obtain ⟨cSmooth, hSmooth⟩ :=
    isSmoothable_iff.mp
      (PaperLib.Topology.ManifoldStabilization.isSmoothable_of_compactSpace_le_three
        (n := 3) (by decide) M)
  exact @perelman_ellipticization_homeomorph_sphere_three_of_simplyConnected
    M _ _ _ _ cSmooth hSmooth

/-- **Perelman's smooth Poincaré theorem** (Perelman 2002–2003; Moise 1952; Munkres 1960): every
closed simply connected smooth 3-manifold is smoothly diffeomorphic to the round 3-sphere
`S³ ⊆ ℝ⁴`. -/
@[megatheorem_corollary]
theorem perelman_poincare_diffeomorph
    {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [SimplyConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] :
    Nonempty (M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  have _ : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) M
  obtain ⟨e⟩ := perelman_ellipticization_homeomorph_sphere_three_of_simplyConnected (M := M)
  exact PaperLib.Topology.ManifoldStabilization.nonempty_diffeomorph_three_of_homeomorph e

/-- Every simply connected closed connected 3-manifold (`IsClosedConnectedThreeManifold`) is
homeomorphic to `S³ ⊆ ℝ⁴`. -/
@[megatheorem_corollary]
theorem perelman_poincare_homeomorph_of_isClosedConnectedThreeManifold
    {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [SimplyConnectedSpace M] (hM : IsClosedConnectedThreeManifold M) :
    Nonempty (M ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  obtain ⟨_, _, _, _⟩ := isClosedConnectedThreeManifold_iff.mp hM
  exact perelman_poincare_homeomorph

/-- Every closed simply connected topological 3-manifold is smoothable for `𝓡 3`. -/
@[megatheorem_corollary]
theorem perelman_poincare_smoothable
    {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [SimplyConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] :
    IsSmoothable (𝓡 3) M := by
  obtain ⟨e⟩ := perelman_poincare_homeomorph (M := M)
  exact isSmoothable_sphere_three.of_homeomorph e

/-- Every closed simply connected topological 3-manifold admits a spherical geometric structure. -/
@[megatheorem_corollary]
theorem perelman_poincare_hasGeometricStructure_spherical
    {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [SimplyConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] :
    HasGeometricStructure M .spherical := by
  obtain ⟨e⟩ := perelman_poincare_homeomorph (M := M)
  exact e.hasGeometricStructure_iff.mpr hasGeometricStructure_spherical_sphere_three

/-- Every closed simply connected topological 3-manifold is an `R`-homology 3-sphere for every
commutative ring `R`. -/
@[megatheorem_corollary]
theorem perelman_poincare_isHomologySphere
    (R : Type u) [CommRing R]
    {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [SimplyConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] :
    TopologicalSpace.IsHomologySphere R 3 M := by
  obtain ⟨e⟩ := perelman_poincare_homeomorph (M := M)
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) =
      Module.finrank ℝ (EuclideanSpace ℝ (ULift.{u} (Fin 4))) := by
    simp
  have eTop : M ≃ₜ TopCat.sphere.{u} 3 :=
    (e.trans (sphereHomeomorphOfFinrankEq hfin)).trans (diskBoundaryHomeomorph.{u} 4).symm
  exact (TopologicalSpace.Homeomorph.isHomologySphere_iff R 3 eTop).mpr
    (TopologicalSpace.isHomologySphere_sphere R 3)

/-- Any two closed simply connected topological 3-manifolds are homeomorphic. -/
@[megatheorem_corollary]
theorem perelman_poincare_nonempty_homeomorph_between
    {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [SimplyConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {N : Type v} [TopologicalSpace N] [T2Space N] [CompactSpace N]
    [SimplyConnectedSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] :
    Nonempty (M ≃ₜ N) := by
  obtain ⟨eM⟩ := perelman_poincare_homeomorph (M := M)
  obtain ⟨eN⟩ := perelman_poincare_homeomorph (M := N)
  exact ⟨eM.trans eN.symm⟩

/-- Any two closed simply connected smooth 3-manifolds are smoothly diffeomorphic. -/
@[megatheorem_corollary]
theorem perelman_poincare_nonempty_diffeomorph_between
    {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [SimplyConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {N : Type v} [TopologicalSpace N] [T2Space N] [CompactSpace N]
    [SimplyConnectedSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] :
    Nonempty (M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ N) := by
  obtain ⟨dM⟩ := perelman_poincare_diffeomorph (M := M)
  obtain ⟨dN⟩ := perelman_poincare_diffeomorph (M := N)
  exact ⟨dM.trans dN.symm⟩

end PoincareCorollaries

section GeometrizationCorollaries

variable {M : Type u} [MetricSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [ConnectedSpace M] [Orientable (𝓡 3) M]

/-- Every closed orientable irreducible smooth 3-manifold admits a geometric torus
decomposition. -/
@[megatheorem_corollary]
theorem perelman_geometrization_exists_isGeometricTorusDecomposition (hM : IsSphereBoundsBall M) :
    ∃ (n : ℕ) (T : Fin n → C(Circle × Circle, M)), IsGeometricTorusDecomposition T :=
  perelman_geometrization.{u}.exists_isGeometricTorusDecomposition M hM

/-- **Perelman–Thurston hyperbolization dichotomy**: every closed orientable irreducible atoroidal
smooth 3-manifold is either Seifert-fibered or hyperbolic. -/
@[megatheorem_corollary]
theorem perelman_geometrization_closed_orientable_atoroidal_or_seifert
    (hM : IsSphereBoundsBall M) (hAtor : IsAtoroidal M) :
    IsSeifertFibered M ∨ IsHyperbolic (I := 𝓡 3) (M := M) := by
  obtain ⟨n, T, hT⟩ := perelman_geometrization_exists_isGeometricTorusDecomposition hM
  have hEmpty : IsEmpty (Fin n) :=
    ⟨fun i ↦ isAtoroidal_iff_of_compactSpace.mp hAtor (T i) (hT.isLocallyFlat i)
      (hT.isIncompressible i)⟩
  let x₀ : M := Classical.arbitrary M
  have hx₀ : x₀ ∉ ⋃ i, range (T i) := by
    simp [iUnion_of_empty]
  have hU : ((⊤ : Opens M) : Set M) = connectedComponentIn (⋃ i, range (T i))ᶜ x₀ := by
    rw [Opens.coe_top, iUnion_of_empty, compl_empty, connectedComponentIn_univ,
      PreconnectedSpace.connectedComponent_eq_univ]
  have hpiece := hT.isSeifertFibered_or_isFiniteVolumeHyperbolic x₀ hx₀ (⊤ : Opens M) hU
  let Φ : (⊤ : Opens M) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M := Diffeomorph.ofTop (⊤ : Opens M) rfl
  have _ : PreconnectedSpace (⊤ : Opens M) :=
    Subtype.preconnectedSpace (hU ▸ isPreconnected_connectedComponentIn)
  rcases hpiece with hSeif | hHyp
  · exact Or.inl (Φ.toHomeomorph.isSeifertFibered_iff.mp hSeif)
  · exact Or.inr (isHyperbolic_of_diffeomorph_compactSpace Φ.symm hHyp.isHyperbolic)

end GeometrizationCorollaries

end PaperLib.Topology.Manifold
