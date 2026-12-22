/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Meta.Megatheorem
public import PaperLib.Topology.GeometricManifolds.PoincareHomologySphere
public import TauCeti.AlgebraicTopology.UniversalCover.Basic
public import TauCeti.Geometry.Manifold.ConnectedSum.Prime
public import TauCeti.Geometry.Manifold.Instances.LensSpace
public import TauCeti.Geometry.Manifold.Orientation.Basic
public import TauCeti.Geometry.Manifold.Riemannian.GeometricStructure.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Hyperbolic.VirtualFibering
public import TauCeti.Geometry.Manifold.Riemannian.Hyperbolic.VirtualHaken
public import TauCeti.LowDimTopology.Geometrization
public import TauCeti.LowDimTopology.JSJDecomposition

import Mathlib.GroupTheory.Coprod.Basic
import PaperLib.Topology.GeometricManifolds.AgolVirtualFibering
import PaperLib.Topology.Manifold.GeometrizationDecomposition
import PaperLib.Topology.ManifoldStabilization.MoiseMunkresUniqueness
import TauCeti.AlgebraicTopology.FundamentalGroup.ComplSingleton
import TauCeti.AlgebraicTopology.FundamentalGroup.Product
import TauCeti.AlgebraicTopology.FundamentalGroup.VanKampen.Basic
import TauCeti.AlgebraicTopology.Singular.LocalHomology.LocalIndex
import TauCeti.AlgebraicTopology.UniversalCover.Circle.FundamentalGroup
import TauCeti.AlgebraicTopology.UniversalCover.Covering
import TauCeti.AlgebraicTopology.UniversalCover.LensSpace.FundamentalGroup
import TauCeti.Geometry.Manifold.ConnectedSum.Congr
import TauCeti.Geometry.Manifold.ConnectedSum.Independence
import TauCeti.Geometry.Manifold.ConnectedSum.Sphere.Basic
import TauCeti.Geometry.Manifold.ConnectedSum.Sphere.Reduction
import TauCeti.Geometry.Manifold.ConnectedSum.Topology
import TauCeti.Geometry.Manifold.Degree.Homological
import TauCeti.Geometry.Manifold.ModelTransport.Diffeomorph
import TauCeti.Geometry.Manifold.Orientation.Cover.Basic
import TauCeti.Geometry.Manifold.Orientation.Cover.FundamentalGroup
import TauCeti.Geometry.Manifold.Orientation.Cover.Smooth
import TauCeti.Geometry.Manifold.Orientation.Preserving
import TauCeti.Geometry.Manifold.Orientation.Pullback
import TauCeti.Geometry.Manifold.Riemannian.GeometricStructure.UniversalCover
import TauCeti.Topology.Homotopy.Covering

/-!
# Thurston–Perelman Geometrization and Perelman's Ellipticization Theorem

Derived `@[megatheorem_corollary]` proof of Grigori Perelman's resolution of William Thurston's
geometrization theorem (`PaperLib.Topology.Manifold.thurston_perelman_geometrization`) from the
unified prime–JSJ–Thurston-8-geometries megatheorem
`PaperLib.Topology.Manifold.perelman_prime_jsj_geometrization`, together with the derived
`@[megatheorem_corollary]` proof of Perelman's ellipticization theorem
(`PaperLib.Topology.Manifold.perelman_ellipticization`, the spherical space form theorem for closed
smooth 3-manifolds with finite fundamental group):

1. Structural lemmas under standard Lean axioms relating spherical geometric structures, finite
   `π₁`, compactness, connectedness, atoroidality, universal covers, and obstructions to virtual
   fibering and virtual Haken-ness, plus private base-case witnesses (`S³`, `Σ(2, 3, 5)`, lens
   spaces `L(m; ℓ₀, ℓ₁)`) and public hypothesis-sharpness counterexamples (`T³`, `S² × S¹`, `ℝ³`,
   `Bool × S³`).
2. Derived `@[megatheorem_corollary]` geometrization theorem:
   `PaperLib.Topology.Manifold.thurston_perelman_geometrization` (deduced from
   `PaperLib.Topology.Manifold.perelman_prime_jsj_geometrization`).
3. Tagged `@[megatheorem_corollary]` consequences: `perelman_ellipticization` (proved from
   `thurston_perelman_geometrization` via Seifert–van Kampen for connected sums, Thurston's
   classification of compact model geometries, and the orientation double cover degree obstruction
   on `S³`), orientability, spherical quotient covering `S³ → M`, universal-cover identification,
   non-virtual-fibering, topological 3D Poincaré (`M ≃ₜ S³`), and the full `_iff` characterization.

## Main declarations

All public declarations live in `namespace PaperLib.Topology.Manifold`:

- **Definitions**:
  `IsSmoothConnectedSum`, `IsSmoothIteratedConnectedSum`, `IsThurstonGeometricTorusDecomposition`.
- **Derived `@[megatheorem_corollary]` geometrization theorem**:
  `PaperLib.Topology.Manifold.thurston_perelman_geometrization`.
- **General helper lemmas (under standard Lean axioms)**:
  `isSmoothConnectedSum_iff`, `IsSmoothConnectedSum.toIsConnectedSumOf`,
  `isSmoothIteratedConnectedSum_zero_iff`, `isSmoothIteratedConnectedSum_succ_iff`,
  `connectedSpace_of_isSmoothIteratedConnectedSum`,
  `nonempty_diffeomorph_of_isSmoothConnectedSum_sphere`,
  `isAtoroidal_of_finite_fundamentalGroup`,
  `finite_of_properlyDiscontinuousSMul_of_compactSpace`,
  `hasGeometricStructure_spherical_iff_exists_finite_isQuotientCoveringMap`,
  `hasGeometricStructure_spherical_universalCover_homeomorph`,
  `finite_fundamentalGroup_of_hasGeometricStructure_spherical`,
  `compactSpace_of_hasGeometricStructure_spherical`,
  `connectedSpace_of_hasGeometricStructure_spherical`,
  `isAtoroidal_of_hasGeometricStructure_spherical`,
  `not_exists_finiteCover_mappingTorus_of_hasGeometricStructure_spherical`,
  `not_isVirtuallyHaken_of_hasGeometricStructure_spherical`,
  `nonempty_homeomorph_sphere_three_of_hasGeometricStructure_spherical`.
- **Hypothesis-sharpness counterexamples (under standard Lean axioms)**:
  `infinite_fundamentalGroup_prod_circle`,
  `not_hasGeometricStructure_spherical_prod_circle`,
  `not_hasGeometricStructure_spherical_torus_three`,
  `not_hasGeometricStructure_spherical_sphereTwo_prod_circle`,
  `not_hasGeometricStructure_spherical_of_noncompactSpace`,
  `not_hasGeometricStructure_spherical_euclideanSpace_three`,
  `not_hasGeometricStructure_spherical_bool_prod_sphere_three`.
- **`@[megatheorem_corollary]` consequences**:
  `perelman_ellipticization`,
  `perelman_ellipticization_orientable`,
  `perelman_ellipticization_hasGeometricStructure_spherical`,
  `perelman_ellipticization_exists_finite_spherical_quotient`,
  `perelman_ellipticization_nonempty_homeomorph_universalCover_sphere_three`,
  `perelman_ellipticization_not_exists_finiteCover_mappingTorus`,
  `perelman_ellipticization_homeomorph_sphere_three_of_simplyConnected`,
  `perelman_ellipticization_hasGeometricStructure_spherical_iff_finite_fundamentalGroup`.

## References

- W. P. Thurston, *Three-dimensional manifolds, Kleinian groups and hyperbolic geometry*,
  Bull. Amer. Math. Soc. (N.S.) **6** (1982), no. 3, 357–381, Conjecture 1.1.
  DOI: `10.1090/S0273-0979-1982-15003-0`.
- P. Scott, *The geometries of 3-manifolds*, Bull. London Math. Soc. **15** (1983), no. 5,
  401–487, Sections 3–5 (Theorem 5.3). DOI: `10.1112/blms/15.5.401`.
- H.-D. Cao and X.-P. Zhu, *A complete proof of the Poincaré and geometrization conjectures —
  application of the Hamilton–Perelman theory of the Ricci flow*, Asian J. Math. **10** (2006),
  no. 2, 165–492, Theorems 1.1.1 and 1.1.2. DOI: `10.4310/AJM.2006.v10.n2.a2`.
- B. Kleiner and J. Lott, *Notes on Perelman's papers*, Geom. Topol. **12** (2008), no. 5,
  2587–2855, Theorem 1.1 and Section 93. DOI: `10.2140/gt.2008.12.2587`.
- L. Bessières, G. Besson, M. Boileau, S. Maillot, and J. Porti, *Geometrisation of 3-manifolds*,
  EMS Tracts in Mathematics **13**, European Mathematical Society, Zürich, 2010, Theorems 1.1.2
  and 1.1.3. ISBN `978-3-03719-082-1`, DOI: `10.4171/082`.
- J. Morgan and G. Tian, *The Geometrization Conjecture*, Clay Mathematics Monographs **5**,
  American Mathematical Society, Providence, RI, 2014, Theorem 0.1 and Corollary 0.2.
  ISBN `978-0-8218-5201-9`.
-/

public section

open Metric Set TauCeti Topology TopologicalSpace
open scoped ContDiff Manifold

universe u

namespace PaperLib.Topology.Manifold

/-! ### 1. Structural Lemmas for Spherical Space Forms (under standard Lean axioms) -/

section StandardAxiomsHelpers

/-- Any topological space whose fundamental group is finite at every basepoint is atoroidal:
an incompressible torus `T² → M` would inject `π₁(S¹) ≃* Multiplicative ℤ` into `π₁(M)`,
contradicting finiteness. -/
theorem isAtoroidal_of_finite_fundamentalGroup
    {M : Type u} [TopologicalSpace M]
    (hfin : ∀ x : M, Finite (FundamentalGroup M x)) :
    IsAtoroidal M := by
  rw [isAtoroidal_iff]
  intro S _ hS
  let i : C(Circle, Circle × Circle) :=
    ContinuousMap.prodMk (ContinuousMap.id Circle) (ContinuousMap.const Circle (1 : Circle))
  have hS_inj : Function.Injective (FundamentalGroup.map S (i (1 : Circle))) :=
    hS.fundamentalGroup_injective (i 1)
  have _ : Finite (FundamentalGroup M (S (i 1))) := hfin (S (i 1))
  have _ : Finite (FundamentalGroup (Circle × Circle) (i 1)) :=
    Finite.of_injective _ hS_inj
  have hi_inc : IsIncompressible i :=
    isIncompressible_of_leftInverse (f := i) (r := ContinuousMap.fst) rfl
  have _ : Finite (FundamentalGroup Circle 1) :=
    Finite.of_injective _ (hi_inc.fundamentalGroup_injective 1)
  have _ : Finite (Multiplicative ℤ) :=
    Finite.of_equiv _ (Circle.fundamentalGroupMulEquiv (1 : Circle)).toEquiv
  exact (not_finite (Multiplicative ℤ)).elim

/-- Any group or monoid acting properly discontinuously on a compact nonempty topological space is
finite. -/
theorem finite_of_properlyDiscontinuousSMul_of_compactSpace
    (Γ : Type*) {X : Type*} [TopologicalSpace X] [CompactSpace X] [Nonempty X]
    [SMul Γ X] [ProperlyDiscontinuousSMul Γ X] :
    Finite Γ := by
  have hfin : Set.Finite (Set.univ : Set Γ) := by
    have h := ProperlyDiscontinuousSMul.finite_disjoint_inter_image (Γ := Γ) (T := X)
      isCompact_univ isCompact_univ
    refine h.subset fun γ _ ↦ ?_
    obtain ⟨x⟩ := ‹Nonempty X›
    exact ⟨γ • x, ⟨x, Set.mem_univ x, rfl⟩, Set.mem_univ _⟩
  exact Set.finite_univ_iff.mp hfin

/-- A topological space admits a spherical geometric structure if and only if it is the base of a
quotient covering map `S³ → M` by a finite subgroup `Γ ≤ Isom(S³)` acting freely by isometries. -/
theorem hasGeometricStructure_spherical_iff_exists_finite_isQuotientCoveringMap
    {M : Type u} [TopologicalSpace M] :
    HasGeometricStructure M .spherical ↔
      ∃ Γ : Subgroup (Isom (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)),
        Finite Γ ∧ ∃ p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M,
          IsQuotientCoveringMap p Γ := by
  rw [hasGeometricStructure_iff_exists_isQuotientCoveringMap]
  constructor
  · rintro ⟨Γ, hΓ, p, hp⟩
    have _ : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
      NormedSpace.sphere_nonempty_rclike ℝ zero_le_one
    exact ⟨Γ, finite_of_properlyDiscontinuousSMul_of_compactSpace Γ
      (X := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), p, hp⟩
  · rintro ⟨Γ, hΓ, p, hp⟩
    exact ⟨Γ, inferInstance, p, hp⟩

/-- Every space carrying a spherical geometric structure has universal cover homeomorphic to the
round 3-sphere `S³ ⊆ ℝ⁴` at every basepoint. -/
theorem hasGeometricStructure_spherical_universalCover_homeomorph
    {M : Type u} [TopologicalSpace M] (h : HasGeometricStructure M .spherical) (x₀ : M) :
    Nonempty (UniversalCover x₀ ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  obtain ⟨_, _, _, _, _, _, e, -, -⟩ := h.exists_homeomorph_universalCover x₀
  exact ⟨e.symm⟩

/-- Every space carrying a spherical geometric structure has finite fundamental group at every
basepoint (its deck group `Γ ≤ Isom(S³)` is finite and `π₁(M, x₀) ≃* Γᵐᵒᵖ`). -/
theorem finite_fundamentalGroup_of_hasGeometricStructure_spherical
    {M : Type u} [TopologicalSpace M] (h : HasGeometricStructure M .spherical) (x₀ : M) :
    Finite (FundamentalGroup M x₀) := by
  obtain ⟨Γ, hΓ, p, hp⟩ :=
    hasGeometricStructure_spherical_iff_exists_finite_isQuotientCoveringMap.mp h
  obtain ⟨y, hy⟩ := hp.surjective x₀
  have _ : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    simplyConnectedSpace_sphere_three
  have _ : Finite Γᵐᵒᵖ := Finite.of_equiv Γ MulOpposite.opEquiv
  exact Finite.of_equiv Γᵐᵒᵖ (hp.fundamentalGroupEquiv ⟨y, hy⟩).symm.toEquiv

/-- Every space carrying a spherical geometric structure is compact, as a continuous surjective
image of the compact 3-sphere `S³ ⊆ ℝ⁴`. -/
theorem compactSpace_of_hasGeometricStructure_spherical
    {M : Type u} [TopologicalSpace M] (h : HasGeometricStructure M .spherical) :
    CompactSpace M := by
  obtain ⟨_, _, p, hp⟩ := hasGeometricStructure_iff_exists_isQuotientCoveringMap.mp h
  exact hp.surjective.compactSpace hp.continuous

/-- Every space carrying a spherical geometric structure is connected, as a continuous surjective
image of the connected 3-sphere `S³ ⊆ ℝ⁴`. -/
theorem connectedSpace_of_hasGeometricStructure_spherical
    {M : Type u} [TopologicalSpace M] (h : HasGeometricStructure M .spherical) :
    ConnectedSpace M := by
  obtain ⟨_, _, p, hp⟩ := hasGeometricStructure_iff_exists_isQuotientCoveringMap.mp h
  have _ : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    simplyConnectedSpace_sphere_three
  exact hp.surjective.connectedSpace hp.continuous

/-- Every space carrying a spherical geometric structure is atoroidal. -/
theorem isAtoroidal_of_hasGeometricStructure_spherical
    {M : Type u} [TopologicalSpace M] (h : HasGeometricStructure M .spherical) :
    IsAtoroidal M :=
  isAtoroidal_of_finite_fundamentalGroup
    (finite_fundamentalGroup_of_hasGeometricStructure_spherical h)

/-- No space carrying a spherical geometric structure admits a connected finite cover with a
mapping-torus presentation (as it is covered by the compact simply connected locally path-connected
3-sphere `S³`). -/
theorem not_exists_finiteCover_mappingTorus_of_hasGeometricStructure_spherical
    {M : Type u} [TopologicalSpace M] (h : HasGeometricStructure M .spherical) :
    ¬ ∃ (N : Type u) (_ : TopologicalSpace N) (_ : ConnectedSpace N) (p : N → M),
        IsFiniteCover p ∧ Nonempty (MappingTorusPresentation N) := by
  obtain ⟨_, _, p, hp⟩ := hasGeometricStructure_iff_exists_isQuotientCoveringMap.mp h
  have _ : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    simplyConnectedSpace_sphere_three
  have _ : LocallyPathConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) _
  exact not_exists_finiteCover_mappingTorus_of_isCoveringMap_compact_simplyConnected
    hp.isCoveringMap

/-- No space carrying a spherical geometric structure is virtually Haken (as its fundamental group
is finite at every basepoint). -/
theorem not_isVirtuallyHaken_of_hasGeometricStructure_spherical
    {M : Type u} [TopologicalSpace M] (h : HasGeometricStructure M .spherical) :
    ¬ IsVirtuallyHaken M :=
  not_isVirtuallyHaken_of_finite_fundamentalGroup
    (finite_fundamentalGroup_of_hasGeometricStructure_spherical h)

/-- Any simply connected space admitting a spherical geometric structure is homeomorphic to the
round 3-sphere `S³ ⊆ ℝ⁴`. -/
theorem nonempty_homeomorph_sphere_three_of_hasGeometricStructure_spherical
    {M : Type u} [TopologicalSpace M] [SimplyConnectedSpace M]
    (h : HasGeometricStructure M .spherical) :
    Nonempty (M ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  have _ : LocallyPathConnectedSpace M := h.locallyPathConnectedSpace
  have _ : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    simplyConnectedSpace_sphere_three
  have _ : LocallyPathConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) _
  obtain ⟨_, _, p, hp⟩ := hasGeometricStructure_iff_exists_isQuotientCoveringMap.mp h
  let x₀ : M := Classical.arbitrary M
  obtain ⟨y₀, hy₀⟩ := hp.surjective x₀
  obtain ⟨e, -, -⟩ := hp.isCoveringMap.exists_homeomorph_comp_eq_of_simplyConnectedSpace
    (IsCoveringMap.id (X := M)) hy₀ rfl
  exact ⟨e.symm⟩

end StandardAxiomsHelpers

/-! ### 2. Private Base-Case Witnesses (under standard Lean axioms) -/

section BaseCaseWitnesses

/-- Base-case witness (under standard Lean axioms) for ellipticization: the round 3-sphere
`S³ ⊆ ℝ⁴` has finite (trivial) fundamental group, is orientable, and admits a spherical geometric
structure. -/
private theorem sphere_three_ellipticization_witness :
    (∀ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      Finite (FundamentalGroup (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) x)) ∧
    Orientable (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∧
    HasGeometricStructure (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) .spherical := by
  have _ : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    simplyConnectedSpace_sphere_three
  exact ⟨fun _ ↦ inferInstance, orientable_sphere_three,
    hasGeometricStructure_spherical_sphere_three⟩

/-- Nontrivial base-case witness (under standard Lean axioms) for ellipticization: the Poincaré
homology sphere `Σ(2, 3, 5) = S³ / 2I` has finite fundamental group of order `120`, is orientable,
and admits a spherical geometric structure. -/
private theorem poincareHomologySphere_ellipticization_witness :
    (∀ x : PoincareHomologySphere, Finite (FundamentalGroup PoincareHomologySphere x)) ∧
    (∀ x : PoincareHomologySphere,
      Nat.card (FundamentalGroup PoincareHomologySphere x) = 120) ∧
    Orientable (𝓡 3) PoincareHomologySphere ∧
    HasGeometricStructure PoincareHomologySphere .spherical :=
  ⟨fun x ↦ Nat.finite_of_card_ne_zero
      (by rw [PoincareHomologySphere.card_fundamentalGroup x]; decide),
    PoincareHomologySphere.card_fundamentalGroup,
    PoincareHomologySphere.orientable,
    PoincareHomologySphere.hasGeometricStructure_spherical⟩

/-- Infinite family of base-case witnesses (under standard Lean axioms) for ellipticization: for
every `m ≥ 1` and every weight pair `ℓ : Fin 2 → (ZMod m)ˣ`, the 3-dimensional lens space
`L(m; ℓ₀, ℓ₁)` has finite fundamental group (of order `m`) and admits a spherical geometric
structure. -/
private theorem lensSpace_ellipticization_witness (m : ℕ) [NeZero m] (ℓ : Fin 2 → (ZMod m)ˣ) :
    (∀ x : LensSpace m ℓ, Finite (FundamentalGroup (LensSpace m ℓ) x)) ∧
    HasGeometricStructure (LensSpace m ℓ) .spherical :=
  ⟨fun x ↦ Nat.finite_of_card_ne_zero
      (by rw [LensSpace.card_fundamentalGroup m ℓ le_rfl x]; exact NeZero.ne m),
    LensSpace.hasGeometricStructure_spherical m ℓ⟩

end BaseCaseWitnesses

/-! ### 3. Hypothesis-Sharpness Counterexamples (under standard Lean axioms) -/

section SharpnessCounterexamples

/-- For any topological space `F` and point `x : F`, the product `F × S¹` has infinite fundamental
group at `(x, 1)` (since `π₁(F × S¹, (x, 1)) ≃* π₁(F, x) × ℤ`). -/
theorem infinite_fundamentalGroup_prod_circle {F : Type u} [TopologicalSpace F] (x : F) :
    Infinite (FundamentalGroup (F × Circle) (x, (1 : Circle))) := by
  have _ : Infinite (FundamentalGroup Circle (1 : Circle)) :=
    (Circle.fundamentalGroupMulEquiv (1 : Circle)).toEquiv.infinite_iff.mpr inferInstance
  exact (FundamentalGroup.prodMulEquiv x (1 : Circle)).toEquiv.infinite_iff.mpr inferInstance

/-- For any nonempty topological space `F`, the product `F × S¹` has infinite fundamental group and
therefore cannot admit a spherical geometric structure. -/
theorem not_hasGeometricStructure_spherical_prod_circle
    {F : Type u} [TopologicalSpace F] [Nonempty F] :
    ¬ HasGeometricStructure (F × Circle) .spherical := fun h ↦ by
  let x : F := Classical.arbitrary F
  have _ : Finite (FundamentalGroup (F × Circle) (x, (1 : Circle))) :=
    finite_fundamentalGroup_of_hasGeometricStructure_spherical h (x, 1)
  have _ : Infinite (FundamentalGroup (F × Circle) (x, (1 : Circle))) :=
    infinite_fundamentalGroup_prod_circle x
  exact not_finite (FundamentalGroup (F × Circle) (x, (1 : Circle)))

/-- **Finite-`π₁` sharpness (`T³`)**: the closed connected orientable smooth 3-torus
`(S¹ × S¹) × S¹` has infinite fundamental group and admits no spherical geometric structure. -/
theorem not_hasGeometricStructure_spherical_torus_three :
    ¬ HasGeometricStructure ((Circle × Circle) × Circle) .spherical :=
  not_hasGeometricStructure_spherical_prod_circle (F := Circle × Circle)

/-- **Finite-`π₁` sharpness (`S² × S¹`)**: the closed connected orientable smooth 3-manifold
`S² × S¹` has infinite fundamental group (`π₁ ≃* ℤ`) and admits no spherical geometric
structure. -/
theorem not_hasGeometricStructure_spherical_sphereTwo_prod_circle :
    ¬ HasGeometricStructure (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle) .spherical := by
  have _ : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    NormedSpace.sphere_nonempty_rclike ℝ zero_le_one
  exact not_hasGeometricStructure_spherical_prod_circle
    (F := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)

/-- No non-compact topological space admits a spherical geometric structure. -/
theorem not_hasGeometricStructure_spherical_of_noncompactSpace
    {M : Type u} [TopologicalSpace M] [NoncompactSpace M] :
    ¬ HasGeometricStructure M .spherical := fun h ↦
  not_compactSpace_iff.mpr ‹NoncompactSpace M›
    (compactSpace_of_hasGeometricStructure_spherical h)

/-- **Compactness sharpness (`ℝ³`)**: Euclidean 3-space `ℝ³` is connected, orientable, and simply
connected (hence has finite `π₁`), yet is non-compact and therefore admits no spherical geometric
structure. -/
theorem not_hasGeometricStructure_spherical_euclideanSpace_three :
    ¬ HasGeometricStructure (EuclideanSpace ℝ (Fin 3)) .spherical :=
  not_hasGeometricStructure_spherical_of_noncompactSpace

/-- **Connectedness sharpness (`Bool × S³`)**: two disjoint copies of `S³` form a compact smooth
3-manifold with trivial (finite) fundamental group at every basepoint, yet fail to be connected
and therefore admit no spherical geometric structure. -/
theorem not_hasGeometricStructure_spherical_bool_prod_sphere_three :
    ¬ HasGeometricStructure (Bool × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) .spherical := by
  intro h
  have _ : ConnectedSpace (Bool × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    connectedSpace_of_hasGeometricStructure_spherical h
  have _ : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    NormedSpace.sphere_nonempty_rclike ℝ zero_le_one
  have _ : ConnectedSpace Bool :=
    (Prod.fst_surjective (β := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)).connectedSpace
      continuous_fst
  have hne : (true : Bool) = false := by
    have htop := (isClopen_discrete ({true} : Set Bool)).eq_univ (Set.singleton_nonempty true)
    have hmem : false ∈ ({true} : Set Bool) := htop ▸ Set.mem_univ false
    exact hmem.symm
  cases hne

end SharpnessCounterexamples

/-! ### 4. Thurston–Perelman Geometrization (Derived from `perelman_prime_jsj_geometrization`) -/

section ThurstonGeometrization

/-- The smooth 3-manifold `M` is a **smooth connected sum** of `N₁` and `N₂` along coordinate
balls `e₁ : ℝ³ → N₁` and `e₂ : ℝ³ → N₂`. -/
def IsSmoothConnectedSum (M : Type u) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    (N₁ : Type u) [TopologicalSpace N₁] [T1Space N₁]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N₁]
    (N₂ : Type u) [TopologicalSpace N₂] [T1Space N₂]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N₂] : Prop :=
  ∃ (e₁ : EuclideanSpace ℝ (Fin 3) → N₁) (e₂ : EuclideanSpace ℝ (Fin 3) → N₂)
    (h₁ : IsOpenEmbedding e₁) (h₂ : IsOpenEmbedding e₂),
    IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) ∞ e₁ ∧
      IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) ∞ e₂ ∧
      let _ := ConnectedSum.chartedSpace (H := EuclideanSpace ℝ (Fin 3)) h₁ h₂
      Nonempty (ConnectedSum e₁ e₂ ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M)

/-- Defining characterization of `IsSmoothConnectedSum`. -/
theorem isSmoothConnectedSum_iff {M N₁ N₂ : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [TopologicalSpace N₁] [T1Space N₁] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N₁]
    [TopologicalSpace N₂] [T1Space N₂] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N₂] :
    IsSmoothConnectedSum M N₁ N₂ ↔
      ∃ (e₁ : EuclideanSpace ℝ (Fin 3) → N₁) (e₂ : EuclideanSpace ℝ (Fin 3) → N₂)
        (h₁ : IsOpenEmbedding e₁) (h₂ : IsOpenEmbedding e₂),
        IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) ∞ e₁ ∧
          IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) ∞ e₂ ∧
          let _ := ConnectedSum.chartedSpace (H := EuclideanSpace ℝ (Fin 3)) h₁ h₂
          Nonempty (ConnectedSum e₁ e₂ ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M) :=
  Iff.rfl

/-- Every smooth 3-manifold connected sum presentation yields `TauCeti.IsConnectedSumOf`. -/
theorem IsSmoothConnectedSum.toIsConnectedSumOf {M N₁ N₂ : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [TopologicalSpace N₁] [T1Space N₁] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N₁]
    [TopologicalSpace N₂] [T1Space N₂] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N₂]
    (h : IsSmoothConnectedSum M N₁ N₂) : IsConnectedSumOf (𝓡 3) ⊤ M N₁ N₂ := by
  obtain ⟨e₁, e₂, h₁, h₂, d₁, d₂, ⟨φ⟩⟩ := h
  exact isConnectedSumOf_of_diffeomorph h₁ h₂ d₁ d₂ φ

/-- The smooth 3-manifold `M` is an **iterated smooth connected sum** of finitely many smooth
3-manifolds `P 0, …, P (k - 1)`: for `k = 0` it is diffeomorphic to `S³`, and for `k + 1` it is a
smooth connected sum of `P 0` with a closed smooth 3-manifold presenting `P 1, …, P k`. -/
def IsSmoothIteratedConnectedSum : {k : ℕ} → (P : Fin k → Type u) →
    [∀ i, TopologicalSpace (P i)] → [∀ i, T1Space (P i)] →
    [∀ i, ChartedSpace (EuclideanSpace ℝ (Fin 3)) (P i)] →
    (M : Type u) → [TopologicalSpace M] → [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] → Prop
  | 0, _, _, _, _, M, _, _ =>
    Nonempty (M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
  | k + 1, P, _, _, _, M, _, _ =>
    ∃ (N : Type u) (_ : TopologicalSpace N) (_ : T2Space N) (_ : CompactSpace N)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) N) (_ : IsManifold (𝓡 3) ∞ N),
      IsSmoothIteratedConnectedSum (k := k) (fun i ↦ P i.succ) N ∧
        IsSmoothConnectedSum M (P 0) N

/-- Characterization of an empty iterated smooth connected sum as diffeomorphism to `S³`. -/
@[simp]
theorem isSmoothIteratedConnectedSum_zero_iff (P : Fin 0 → Type u)
    [∀ i, TopologicalSpace (P i)] [∀ i, T1Space (P i)]
    [∀ i, ChartedSpace (EuclideanSpace ℝ (Fin 3)) (P i)]
    {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] :
    IsSmoothIteratedConnectedSum P M ↔
      Nonempty (M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  Iff.rfl

/-- Characterization of a nonempty iterated smooth connected sum. -/
theorem isSmoothIteratedConnectedSum_succ_iff {k : ℕ} (P : Fin (k + 1) → Type u)
    [∀ i, TopologicalSpace (P i)] [∀ i, T1Space (P i)]
    [∀ i, ChartedSpace (EuclideanSpace ℝ (Fin 3)) (P i)]
    {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] :
    IsSmoothIteratedConnectedSum P M ↔
      ∃ (N : Type u) (_ : TopologicalSpace N) (_ : T2Space N) (_ : CompactSpace N)
        (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) N) (_ : IsManifold (𝓡 3) ∞ N),
        IsSmoothIteratedConnectedSum (fun i ↦ P i.succ) N ∧ IsSmoothConnectedSum M (P 0) N :=
  Iff.rfl

/-- Any iterated smooth connected sum of connected 3-manifolds is connected. -/
theorem connectedSpace_of_isSmoothIteratedConnectedSum :
    ∀ {k : ℕ} {P : Fin k → Type u}
      [∀ i, TopologicalSpace (P i)] [∀ i, T2Space (P i)] [∀ i, ConnectedSpace (P i)]
      [∀ i, ChartedSpace (EuclideanSpace ℝ (Fin 3)) (P i)]
      {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M],
      IsSmoothIteratedConnectedSum P M → ConnectedSpace M
  | 0, P, _, _, _, _, M, _, _, hM => by
    obtain ⟨Φ⟩ := (isSmoothIteratedConnectedSum_zero_iff P).mp hM
    have _ : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
      simplyConnectedSpace_sphere_three
    exact Φ.symm.toHomeomorph.surjective.connectedSpace Φ.symm.continuous
  | _ + 1, P, _, _, _, _, M, _, _, hM => by
    obtain ⟨N, _, _, _, _, _, hN, hMN⟩ := (isSmoothIteratedConnectedSum_succ_iff P).mp hM
    have _ : ConnectedSpace N := connectedSpace_of_isSmoothIteratedConnectedSum hN
    obtain ⟨e₁, e₂, h₁, h₂, -, -, ⟨ψ⟩⟩ := (isSmoothConnectedSum_iff).mp hMN
    let _ := ConnectedSum.chartedSpace (H := EuclideanSpace ℝ (Fin 3)) h₁ h₂
    have hrank1 : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 3)) := by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num
    have _ : ConnectedSpace (ConnectedSum e₁ e₂) := ConnectedSum.connectedSpace hrank1 h₁ h₂
    exact ψ.toHomeomorph.surjective.connectedSpace ψ.continuous

/-- A **Thurston geometric torus decomposition** of a smooth 3-manifold `M` is a geometric torus
decomposition (`TauCeti.IsGeometricTorusDecomposition`) whose complementary connected components
each carry one of Thurston's eight model geometries (`TauCeti.HasGeometricStructure`). -/
structure IsThurstonGeometricTorusDecomposition {M : Type u} {ι : Type*}
    [TopologicalSpace M] [T3Space M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (T : ι → C(Circle × Circle, M)) : Prop extends IsGeometricTorusDecomposition T where
  /-- Every complementary connected component carries one of Thurston's eight model geometries. -/
  exists_hasGeometricStructure (x : M) (hx : x ∉ ⋃ i, range (T i)) (U : Opens M)
    (hU : (U : Set M) = connectedComponentIn (⋃ i, range (T i))ᶜ x) :
    ∃ G : ModelGeometry, HasGeometricStructure U G

private theorem isSmoothIteratedConnectedSum_of_isIteratedConnectedSum :
    ∀ {k : ℕ} {P : Fin k → Type u}
      [∀ i, TopologicalSpace (P i)] [∀ i, T1Space (P i)]
      [∀ i, ChartedSpace (EuclideanSpace ℝ (Fin 3)) (P i)]
      {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M],
      IsIteratedConnectedSum 3 P M → IsSmoothIteratedConnectedSum P M
  | 0, P, _, _, _, _, _, _, h =>
    (isSmoothIteratedConnectedSum_zero_iff P).mpr ((isIteratedConnectedSum_zero_iff P).mp h)
  | _ + 1, P, _, _, _, _, _, _, h => by
    obtain ⟨N, _, _, _, _, _, hN, hSum⟩ := (isIteratedConnectedSum_succ_iff P).mp h
    obtain ⟨e₁, e₂, h₁, h₂, d₁, d₂, hφ⟩ := isConnectedSumOf_iff.mp hSum
    exact (isSmoothIteratedConnectedSum_succ_iff P).mpr
      ⟨N, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, isSmoothIteratedConnectedSum_of_isIteratedConnectedSum hN,
        ⟨e₁, e₂, h₁, h₂, d₁, d₂, hφ⟩⟩

/-- **Thurston–Perelman Geometrization Theorem** (Thurston 1982, Conjecture 1.1; Scott 1983,
Theorem 5.3; Cao–Zhu 2006, Theorems 1.1.1 & 1.1.2; Kleiner–Lott 2008, Theorem 1.1 & Section 93;
Bessières–Besson–Boileau–Maillot–Porti 2010, Theorems 1.1.2 & 1.1.3; Morgan–Tian 2014,
Theorem 0.1 & Corollary 0.2):

Every closed connected orientable smooth 3-manifold `M` decomposes as a finite iterated connected
sum of closed connected orientable prime smooth 3-manifolds `P 0, …, P (k - 1)`, each admitting a
Thurston geometric torus decomposition along finitely many disjoint locally flat incompressible
tori into Seifert-fibered and finite-volume hyperbolic complementary pieces carrying one of
Thurston's eight model geometries.

Derived as a `@[megatheorem_corollary]` from
`PaperLib.Topology.Manifold.perelman_prime_jsj_geometrization` by forgetting JSJ minimality and
ambient-isotopy uniqueness on each prime factor's canonical geometric JSJ decomposition.

## References

- W. P. Thurston, *Three-dimensional manifolds, Kleinian groups and hyperbolic geometry*,
  Bull. Amer. Math. Soc. (N.S.) **6** (1982), no. 3, 357–381, Conjecture 1.1.
  DOI: `10.1090/S0273-0979-1982-15003-0`.
- P. Scott, *The geometries of 3-manifolds*, Bull. London Math. Soc. **15** (1983), no. 5,
  401–487, Sections 3–5 (Theorem 5.3). DOI: `10.1112/blms/15.5.401`.
- H.-D. Cao and X.-P. Zhu, *A complete proof of the Poincaré and geometrization conjectures —
  application of the Hamilton–Perelman theory of the Ricci flow*, Asian J. Math. **10** (2006),
  no. 2, 165–492, Theorems 1.1.1 and 1.1.2. DOI: `10.4310/AJM.2006.v10.n2.a2`.
- B. Kleiner and J. Lott, *Notes on Perelman's papers*, Geom. Topol. **12** (2008), no. 5,
  2587–2855, Theorem 1.1 and Section 93. DOI: `10.2140/gt.2008.12.2587`.
- L. Bessières, G. Besson, M. Boileau, S. Maillot, and J. Porti, *Geometrisation of 3-manifolds*,
  EMS Tracts in Mathematics **13**, European Mathematical Society, Zürich, 2010, Theorems 1.1.2
  and 1.1.3. ISBN `978-3-03719-082-1`, DOI: `10.4171/082`.
- J. Morgan and G. Tian, *The Geometrization Conjecture*, Clay Mathematics Monographs **5**,
  American Mathematical Society, Providence, RI, 2014, Theorem 0.1 and Corollary 0.2.
  ISBN `978-0-8218-5201-9`. -/
@[megatheorem_corollary]
theorem thurston_perelman_geometrization
    {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [Orientable (𝓡 3) M] :
    ∃ (k : ℕ) (P : Fin k → Type u)
      (_ : ∀ i, TopologicalSpace (P i))
      (_ : ∀ i, T2Space (P i))
      (_ : ∀ i, CompactSpace (P i))
      (_ : ∀ i, ConnectedSpace (P i))
      (_ : ∀ i, SecondCountableTopology (P i))
      (_ : ∀ i, ChartedSpace (EuclideanSpace ℝ (Fin 3)) (P i))
      (_ : ∀ i, IsManifold (𝓡 3) ∞ (P i)),
      (∀ i, Orientable (𝓡 3) (P i)) ∧
      (∀ i, IsPrimeManifold 3 (P i)) ∧
      IsSmoothIteratedConnectedSum P M ∧
      ∀ i, ∃ (n : ℕ) (T : Fin n → C(Circle × Circle, P i)),
        IsThurstonGeometricTorusDecomposition T := by
  obtain ⟨k, P, _, _, _, _, _, _, _, hOri, hPrime, hSum, hDecomp⟩ :=
    perelman_prime_jsj_geometrization.{u} M
  refine ⟨k, P, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, hOri, hPrime,
    isSmoothIteratedConnectedSum_of_isIteratedConnectedSum hSum, fun i ↦ ?_⟩
  obtain ⟨⟨n, T, -, hGeom, hStruct⟩, -⟩ :=
    (hasCanonicalGeometricJSJDecomposition_iff (P i)).mp (hDecomp i)
  exact ⟨n, T, ⟨hGeom, hStruct⟩⟩

/-- For any closed connected orientable smooth 3-manifold `P`, if `M` is a smooth connected sum of
`P` with a smooth 3-manifold `N` diffeomorphic to `S³`, then `M` is smoothly diffeomorphic to
`P`. -/
theorem nonempty_diffeomorph_of_isSmoothConnectedSum_sphere
    {M P N : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [TopologicalSpace P] [T2Space P] [ConnectedSpace P]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) P] [IsManifold (𝓡 3) ∞ P] [Orientable (𝓡 3) P]
    [TopologicalSpace N] [T2Space N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
    (h : IsSmoothConnectedSum M P N)
    (dN : N ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    Nonempty (M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ P) := by
  obtain ⟨e₁, e₂, h₁, h₂, d₁, d₂, ⟨φ⟩⟩ := h
  let _ := ConnectedSum.chartedSpace (H := EuclideanSpace ℝ (Fin 3)) h₁ h₂
  have he₂' : IsOpenEmbedding (dN ∘ e₂) := dN.toHomeomorph.isOpenEmbedding.comp h₂
  have hd₂' : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (dN ∘ e₂) := fun x ↦
    IsLocalDiffeomorphAt.comp (hf := d₂ x) (hg := dN.isLocalDiffeomorph (e₂ x))
  let _ := ConnectedSum.chartedSpace (H := EuclideanSpace ℝ (Fin 3)) h₁ he₂'
  obtain ⟨ψN⟩ := ConnectedSum.nonempty_diffeomorph_of_eventuallyEq (Diffeomorph.refl _ _ _) dN
    (e₁' := e₁) (e₂' := dN ∘ e₂) Filter.EventuallyEq.rfl Filter.EventuallyEq.rfl
    h₁ h₂ h₁ he₂' d₁ d₂ d₁ hd₂'
  have hE : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  have _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨oE₀⟩ := (inferInstance : Orientable (𝓡 3) (EuclideanSpace ℝ (Fin 3))).nonempty_orientation
  obtain ⟨oP₀⟩ := (inferInstance : Orientable (𝓡 3) P).nonempty_orientation
  obtain ⟨oS₀⟩ := orientable_sphere_three.nonempty_orientation
  let oE := oE₀.reindex (finCongr hE)
  let oP := oP₀.reindex (finCongr hE)
  let oS := oS₀.reindex (finCongr hE)
  let v : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    (NormedSpace.sphere_nonempty_rclike ℝ zero_le_one).some
  let s : EuclideanSpace ℝ (Fin 3) → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := sphereBall v
  have hs_open : IsOpenEmbedding s := isOpenEmbedding_sphereBall v
  have hs_diff : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ s := isLocalDiffeomorph_sphereBall v ∞
  have hS_pres : ∃ oS' : Manifold.Orientation (𝓡 3)
      (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (Fin 3),
      oE.IsOrientationPreservingAt oS' s 0 := by
    obtain ⟨A, hA⟩ := (hs_diff 0).isInvertible_mfderiv (by simp)
    rcases Manifold.Orientation.isOrientationPreservingAt_or_isOrientationReversingAt
      oE oS s 0 A hA with hp | hr
    · exact ⟨oS, hp⟩
    · exact ⟨-oS, (Manifold.Orientation.isOrientationPreservingAt_neg_right ..).mpr hr⟩
  obtain ⟨oS', hs_pres⟩ := hS_pres
  have _ : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    simplyConnectedSpace_sphere_three
  have step : ∀ (f₁ : EuclideanSpace ℝ (Fin 3) → P)
      (f₂ : EuclideanSpace ℝ (Fin 3) → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (hf₁ : IsOpenEmbedding f₁) (hf₂ : IsOpenEmbedding f₂)
      (df₁ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ f₁) (df₂ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ f₂),
      oE.IsOrientationPreservingAt oS' f₂ 0 →
      let _ := ConnectedSum.chartedSpace (H := EuclideanSpace ℝ (Fin 3)) hf₁ hf₂
      Nonempty (ConnectedSum f₁ f₂ ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ P) := by
    intro f₁ f₂ hf₁ hf₂ df₁ df₂ hf₂_pres
    let _ := ConnectedSum.chartedSpace (H := EuclideanSpace ℝ (Fin 3)) hf₁ hf₂
    let _ := ConnectedSum.chartedSpace (H := EuclideanSpace ℝ (Fin 3)) hf₁ hs_open
    have hf₁_or : ∃ oP' : Manifold.Orientation (𝓡 3) P (Fin 3),
        oE.IsOrientationPreservingAt oP' f₁ 0 := by
      obtain ⟨A, hA⟩ := (df₁ 0).isInvertible_mfderiv (by simp)
      rcases Manifold.Orientation.isOrientationPreservingAt_or_isOrientationReversingAt
        oE oP f₁ 0 A hA with hp | hr
      · exact ⟨oP, hp⟩
      · exact ⟨-oP, (Manifold.Orientation.isOrientationPreservingAt_neg_right ..).mpr hr⟩
    obtain ⟨oP', hf₁_pres⟩ := hf₁_or
    obtain ⟨ψ⟩ := ConnectedSum.nonempty_diffeomorph_of_isOrientationPreservingAt
      hf₁ hf₂ hf₁ hs_open df₁ df₂ df₁ hs_diff oE oE oP' oS' hf₁_pres hf₁_pres hf₂_pres hs_pres
    exact ⟨ψ.trans (connectedSumSphereDiffeomorph hf₁ df₁ v)⟩
  obtain ⟨A₂, hA₂⟩ := (hd₂' 0).isInvertible_mfderiv (by simp)
  rcases Manifold.Orientation.isOrientationPreservingAt_or_isOrientationReversingAt
    oE oS' (dN ∘ e₂) 0 A₂ hA₂ with hp | hr
  · obtain ⟨χ⟩ := step e₁ (dN ∘ e₂) h₁ he₂' d₁ hd₂' hp
    exact ⟨(φ.symm.trans ψN).trans χ⟩
  · obtain ⟨R, hR⟩ := exists_det_neg (F := EuclideanSpace ℝ (Fin 3))
    have h₁R := h₁.comp_linearIsometryEquiv R
    have h₂R := he₂'.comp_linearIsometryEquiv R
    have d₁R := d₁.comp_linearIsometryEquiv R
    have d₂R := hd₂'.comp_linearIsometryEquiv R
    have hr' : oE.IsOrientationPreservingAt oS' ((dN ∘ e₂) ∘ R) 0 :=
      Manifold.Orientation.isOrientationPreservingAt_comp_of_det_neg (by simpa using hr) hR
    let _ := ConnectedSum.chartedSpace (H := EuclideanSpace ℝ (Fin 3)) h₁R h₂R
    obtain ⟨χ⟩ := step (e₁ ∘ R) ((dN ∘ e₂) ∘ R) h₁R h₂R d₁R d₂R hr'
    exact ⟨((φ.symm.trans ψN).trans
      (ConnectedSum.compLinearIsometryEquivDiffeomorph R h₁ he₂' d₁ hd₂')).trans χ⟩

end ThurstonGeometrization

section EllipticizationReductionHelpers

/-- Reduced alternating word predicate on `List (G₁ ⊕ G₂)`. -/
private def IsAlt {G₁ G₂ : Type*} [One G₁] [One G₂] : List (G₁ ⊕ G₂) → Prop
  | [] => True
  | .inl g :: t => g ≠ 1 ∧ (∀ a t', t ≠ .inl a :: t') ∧ IsAlt t
  | .inr g :: t => g ≠ 1 ∧ (∀ b t', t ≠ .inr b :: t') ∧ IsAlt t

private theorem isAlt_map_swap {G₁ G₂ : Type*} [One G₁] [One G₂] :
    ∀ {w : List (G₁ ⊕ G₂)}, IsAlt w → IsAlt (w.map Sum.swap)
  | [], _ => trivial
  | .inl _ :: t, ⟨hg, ht, hw⟩ => by
    refine ⟨hg, ?_, isAlt_map_swap hw⟩
    intro _ _ h
    cases t with
    | nil => cases h
    | cons x xs => cases x with
      | inl a => exact ht a xs rfl
      | inr _ => cases h
  | .inr _ :: t, ⟨hg, ht, hw⟩ => by
    refine ⟨hg, ?_, isAlt_map_swap hw⟩
    intro _ _ h
    cases t with
    | nil => cases h
    | cons x xs => cases x with
      | inl _ => cases h
      | inr b => exact ht b xs rfl

private def actLeft {G₁ G₂ : Type*} [Group G₁] [DecidableEq G₁] (a : G₁) :
    List (G₁ ⊕ G₂) → List (G₁ ⊕ G₂)
  | [] => if a = 1 then [] else [.inl a]
  | .inl g :: t => if a * g = 1 then t else .inl (a * g) :: t
  | .inr b :: t => if a = 1 then .inr b :: t else .inl a :: .inr b :: t

private theorem isAlt_actLeft {G₁ G₂ : Type*} [Group G₁] [DecidableEq G₁] [One G₂]
    (a : G₁) : ∀ {w : List (G₁ ⊕ G₂)}, IsAlt w → IsAlt (actLeft a w)
  | [], _ => by by_cases ha : a = 1 <;> simp [actLeft, ha, IsAlt]
  | .inl g :: t, ⟨_, ht, hw⟩ => by by_cases h : a * g = 1 <;> simp [actLeft, h, IsAlt, ht, hw]
  | .inr b :: t, ⟨hb, ht, hw⟩ => by by_cases ha : a = 1 <;> simp [actLeft, ha, IsAlt, hb, ht, hw]

private theorem actLeft_one {G₁ G₂ : Type*} [Group G₁] [DecidableEq G₁] [One G₂] :
    ∀ {w : List (G₁ ⊕ G₂)}, IsAlt w → actLeft (1 : G₁) w = w
  | [], _ => by simp [actLeft]
  | .inl g :: _, ⟨hg, _, _⟩ => by simp [actLeft, hg]
  | .inr _ :: _, _ => by simp [actLeft]

private theorem actLeft_mul {G₁ G₂ : Type*} [Group G₁] [DecidableEq G₁] [One G₂] (a₁ a₂ : G₁) :
    ∀ {w : List (G₁ ⊕ G₂)}, IsAlt w → actLeft (a₁ * a₂) w = actLeft a₁ (actLeft a₂ w)
  | [], _ | .inr _ :: _, _ => by
    by_cases h2 : a₂ = 1
    · subst h2; simp [actLeft]
    · by_cases h12 : a₁ * a₂ = 1 <;> simp [actLeft, h2, h12]
  | .inl g :: t, ⟨_, ht, _⟩ => by
    by_cases h2 : a₂ * g = 1
    · have h12 : a₁ * a₂ * g = a₁ := by rw [mul_assoc, h2, mul_one]
      cases t with
      | nil => by_cases h1 : a₁ = 1 <;> simp [actLeft, h2, h12, h1]
      | cons x xs => cases x with
        | inl c => exact (ht c xs rfl).elim
        | inr _ => by_cases h1 : a₁ = 1 <;> simp [actLeft, h2, h12, h1]
    · by_cases h12 : a₁ * a₂ * g = 1
      · simp [actLeft, h2, h12, show a₁ * (a₂ * g) = 1 by simpa [mul_assoc] using h12]
      · simp [actLeft, h2, show a₁ * (a₂ * g) ≠ 1 by simpa [mul_assoc] using h12, mul_assoc]

private def mkAltHom {A B : Type*} [Group A] [DecidableEq A] [One B] :
    A →* Equiv.Perm {w : List (A ⊕ B) // IsAlt w} where
  toFun g :=
    { toFun := fun w ↦ ⟨actLeft g w.val, isAlt_actLeft g w.property⟩
      invFun := fun w ↦ ⟨actLeft g⁻¹ w.val, isAlt_actLeft g⁻¹ w.property⟩
      left_inv := fun w ↦ Subtype.ext (by
        dsimp only
        rw [← actLeft_mul g⁻¹ g w.property, inv_mul_cancel, actLeft_one w.property])
      right_inv := fun w ↦ Subtype.ext (by
        dsimp only
        rw [← actLeft_mul g g⁻¹ w.property, mul_inv_cancel, actLeft_one w.property]) }
  map_one' := by ext w : 2; exact actLeft_one w.property
  map_mul' g₁ g₂ := by ext w : 2; exact actLeft_mul g₁ g₂ w.property

/-- The free product of two nontrivial groups is infinite (van der Waerden's representation). -/
private theorem infinite_coprod_of_nontrivial {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    [Nontrivial G₁] [Nontrivial G₂] : Infinite (Monoid.Coprod G₁ G₂) := by
  let _ := Classical.decEq G₁; let _ := Classical.decEq G₂
  obtain ⟨a, ha⟩ := exists_ne (1 : G₁); obtain ⟨b, hb⟩ := exists_ne (1 : G₂)
  let sw : {w : List (G₁ ⊕ G₂) // IsAlt w} ≃ {w : List (G₂ ⊕ G₁) // IsAlt w} :=
    ⟨fun w ↦ ⟨w.val.map Sum.swap, isAlt_map_swap w.property⟩,
      fun w ↦ ⟨w.val.map Sum.swap, isAlt_map_swap w.property⟩,
      fun w ↦ Subtype.ext (by simp [List.map_map]),
      fun w ↦ Subtype.ext (by simp [List.map_map])⟩
  let hom₂ : G₂ →* Equiv.Perm {w : List (G₁ ⊕ G₂) // IsAlt w} :=
    ⟨⟨fun g ↦ sw.symm.permCongr (mkAltHom g), by ext w : 2; simp⟩,
      fun _ _ ↦ by ext w : 2; simp⟩
  let ρ := Monoid.Coprod.lift mkAltHom hom₂
  let x : Monoid.Coprod G₁ G₂ := Monoid.Coprod.inl a * Monoid.Coprod.inr b
  have hlen : ∀ n : ℕ, (ρ (x ^ n) ⟨[], trivial⟩).val.length = 2 * n ∧
      (∀ c t, (ρ (x ^ n) ⟨[], trivial⟩).val ≠ .inr c :: t) := fun n ↦ by
    induction n with
    | zero => exact ⟨by simp, fun _ _ h ↦ by simp at h⟩
    | succ n ih =>
      rw [pow_succ', map_mul, Equiv.Perm.mul_apply]
      have hstep : (ρ x (ρ (x ^ n) ⟨[], trivial⟩)).val =
          actLeft a ((actLeft b ((ρ (x ^ n) ⟨[], trivial⟩).val.map Sum.swap)).map Sum.swap) := by
        simp [x, ρ, hom₂, mkAltHom, sw]
      rw [hstep]
      cases hw : (ρ (x ^ n) ⟨[], trivial⟩).val with
      | nil =>
        have hn0 : 2 * n = 0 := by rw [← ih.1, hw]; rfl
        simp [actLeft, ha, hb]; omega
      | cons head tail =>
        cases head with
        | inl g =>
          have hl : (List.cons (.inl g) tail).length = 2 * n := hw ▸ ih.1
          simp [actLeft, ha, hb, List.map_map] at hl ⊢; omega
        | inr c => exact (ih.2 c tail hw).elim
  refine Infinite.of_injective (fun n : ℕ ↦ x ^ n) fun m n hmn ↦ ?_
  change x ^ m = x ^ n at hmn
  have h1 := (hlen m).1; have h2 := (hlen n).1; rw [hmn] at h1; omega

/-- Seifert–van Kampen for a 3-dimensional smooth connected sum: `π₁(M) ≃* π₁(N₁) ∗ π₁(N₂)`. -/
private theorem exists_fundamentalGroup_connectedSum_mulEquiv
    {M N₁ N₂ : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [TopologicalSpace N₁] [T2Space N₁] [ConnectedSpace N₁]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N₁]
    [TopologicalSpace N₂] [T2Space N₂] [ConnectedSpace N₂]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N₂]
    (hsum : IsSmoothConnectedSum M N₁ N₂) :
    ∃ (x : M) (x₁ : N₁) (x₂ : N₂),
      Nonempty (Monoid.Coprod (FundamentalGroup N₁ x₁) (FundamentalGroup N₂ x₂) ≃*
        FundamentalGroup M x) := by
  obtain ⟨e₁, e₂, h₁, h₂, -, -, ⟨φ⟩⟩ := (isSmoothConnectedSum_iff).mp hsum
  let _ := ConnectedSum.chartedSpace (H := EuclideanSpace ℝ (Fin 3)) h₁ h₂
  let A : Set (ConnectedSum e₁ e₂) := range (ConnectedSum.inl e₁ e₂)
  let B : Set (ConnectedSum e₁ e₂) := range (ConnectedSum.inr e₁ e₂)
  have hCover : interior A ∪ interior B = univ := by
    rw [(ConnectedSum.isOpenEmbedding_inl h₁ h₂).isOpen_range.interior_eq,
      (ConnectedSum.isOpenEmbedding_inr h₁ h₂).isOpen_range.interior_eq]
    exact ConnectedSum.range_inl_union_range_inr e₁ e₂
  have hrank1 : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num
  have hrank2 : 2 < Module.rank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num
  let v₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  have hv₀ : v₀ ≠ 0 := fun h ↦ by
    have := congrArg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w 0) h; simp [v₀] at this
  have hP1_pc : PathConnectedSpace (ConnectedSum.puncture e₁) := by
    have _ : ConnectedSpace (ConnectedSum.puncture e₁) :=
      Subtype.connectedSpace ⟨⟨e₁ v₀, ConnectedSum.mem_puncture.mpr (h₁.injective.ne hv₀)⟩,
        ConnectedSum.isPreconnected_puncture hrank1 h₁⟩
    have _ : LocallyPathConnectedSpace (ConnectedSum.puncture e₁) :=
      ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) _
    exact PathConnectedSpace.of_locallyPathConnectedSpace
  have hP2_pc : PathConnectedSpace (ConnectedSum.puncture e₂) := by
    have _ : ConnectedSpace (ConnectedSum.puncture e₂) :=
      Subtype.connectedSpace ⟨⟨e₂ v₀, ConnectedSum.mem_puncture.mpr (h₂.injective.ne hv₀)⟩,
        ConnectedSum.isPreconnected_puncture hrank1 h₂⟩
    have _ : LocallyPathConnectedSpace (ConnectedSum.puncture e₂) :=
      ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) _
    exact PathConnectedSpace.of_locallyPathConnectedSpace
  have hAB_eq : A ∩ B = range (fun v : PuncturedNormed (EuclideanSpace ℝ (Fin 3)) ↦
      ConnectedSum.inl e₁ e₂
        ⟨e₁ v.val, ConnectedSum.mem_puncture.mpr (h₁.injective.ne v.property)⟩) := by
    ext p; simp only [mem_inter_iff, A, B, mem_range]; constructor
    · rintro ⟨⟨x, rfl⟩, ⟨y, hy⟩⟩
      obtain ⟨v, hv, hvx, -⟩ := (ConnectedSum.inl_eq_inr_iff h₁.injective).mp hy.symm
      exact ⟨⟨v, hv⟩, congrArg (ConnectedSum.inl e₁ e₂) (Subtype.ext hvx)⟩
    · rintro ⟨v, rfl⟩
      have hy := ConnectedSum.apply_inversion_mem_puncture h₂.injective v.property
      exact ⟨⟨⟨e₁ v.val, ConnectedSum.mem_puncture.mpr (h₁.injective.ne v.property)⟩, rfl⟩,
        ⟨⟨e₂ (EuclideanGeometry.inversion 0 1 v.val), hy⟩,
          (ConnectedSum.inl_eq_inr v.val
            (ConnectedSum.mem_puncture.mpr (h₁.injective.ne v.property)) hy).symm⟩⟩
  have hAB_homeo : PuncturedNormed (EuclideanSpace ℝ (Fin 3)) ≃ₜ
      (A ∩ B : Set (ConnectedSum e₁ e₂)) := by
    have hemb : IsOpenEmbedding (fun v : PuncturedNormed (EuclideanSpace ℝ (Fin 3)) ↦
        ConnectedSum.inl e₁ e₂
          ⟨e₁ v.val, ConnectedSum.mem_puncture.mpr (h₁.injective.ne v.property)⟩) :=
      (ConnectedSum.isOpenEmbedding_inl h₁ h₂).comp
        (((ConnectedSum.puncture e₁).isOpen.isOpenEmbedding_subtypeVal.of_comp_iff _).mp
          (h₁.comp isOpen_compl_singleton.isOpenEmbedding_subtypeVal))
    exact hemb.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hAB_eq.symm)
  have hAB_sc : IsSimplyConnected (A ∩ B) := by
    have _ : SimplyConnectedSpace (PuncturedNormed (EuclideanSpace ℝ (Fin 3))) :=
      instSimplyConnectedSpacePuncturedEuclidean 0
    exact hAB_homeo.symm.toHomotopyEquiv.simplyConnectedSpace
  let q₁ : ConnectedSum.puncture e₁ := ⟨e₁ v₀, ConnectedSum.mem_puncture.mpr (h₁.injective.ne hv₀)⟩
  let q₂ : ConnectedSum.puncture e₂ :=
    ⟨e₂ (EuclideanGeometry.inversion 0 1 v₀),
      ConnectedSum.apply_inversion_mem_puncture h₂.injective hv₀⟩
  let p₀ : ConnectedSum e₁ e₂ := ConnectedSum.inl e₁ e₂ q₁
  have hp₀A : p₀ ∈ A := ⟨q₁, rfl⟩
  have hp₀B : p₀ ∈ B := ⟨q₂, (ConnectedSum.inl_eq_inr v₀ q₁.property q₂.property).symm⟩
  let eVK := vanKampenEquiv hCover (isPathConnected_range (ConnectedSum.continuous_inl e₁ e₂))
    (isPathConnected_range (ConnectedSum.continuous_inr e₁ e₂)) hAB_sc hp₀A hp₀B
  let eA : ({e₁ 0}ᶜ : Set N₁) ≃ₜ A :=
    (Homeomorph.setCongr (Set.ext fun _ ↦ ConnectedSum.mem_puncture.symm)).trans
      (ConnectedSum.isOpenEmbedding_inl h₁ h₂).isEmbedding.toHomeomorph
  let eB : ({e₂ 0}ᶜ : Set N₂) ≃ₜ B :=
    (Homeomorph.setCongr (Set.ext fun _ ↦ ConnectedSum.mem_puncture.symm)).trans
      (ConnectedSum.isOpenEmbedding_inr h₁ h₂).isEmbedding.toHomeomorph
  let q₁' : ({e₁ 0}ᶜ : Set N₁) := ⟨q₁.val, ConnectedSum.mem_puncture.mp q₁.property⟩
  let q₂' : ({e₂ 0}ᶜ : Set N₂) := ⟨q₂.val, ConnectedSum.mem_puncture.mp q₂.property⟩
  let g₁ : FundamentalGroup N₁ q₁.val ≃* FundamentalGroup A ⟨p₀, hp₀A⟩ :=
    (MulEquiv.ofBijective _
      (fundamentalGroup_map_subtypeVal_compl_singleton_bijective hrank2 (e₁ 0) q₁')).symm.trans
      (FundamentalGroup.homeomorphMulEquivOfEq eA (Subtype.ext rfl))
  let g₂ : FundamentalGroup N₂ q₂.val ≃* FundamentalGroup B ⟨p₀, hp₀B⟩ :=
    (MulEquiv.ofBijective _
      (fundamentalGroup_map_subtypeVal_compl_singleton_bijective hrank2 (e₂ 0) q₂')).symm.trans
      (FundamentalGroup.homeomorphMulEquivOfEq eB
        (Subtype.ext (ConnectedSum.inl_eq_inr v₀ q₁.property q₂.property).symm))
  let gCoprod : Monoid.Coprod (FundamentalGroup N₁ q₁.val) (FundamentalGroup N₂ q₂.val) ≃*
      Monoid.Coprod (FundamentalGroup A ⟨p₀, hp₀A⟩) (FundamentalGroup B ⟨p₀, hp₀B⟩) :=
    MonoidHom.toMulEquiv
      (Monoid.Coprod.lift (Monoid.Coprod.inl.comp g₁.toMonoidHom)
        (Monoid.Coprod.inr.comp g₂.toMonoidHom))
      (Monoid.Coprod.lift (Monoid.Coprod.inl.comp g₁.symm.toMonoidHom)
        (Monoid.Coprod.inr.comp g₂.symm.toMonoidHom))
      (Monoid.Coprod.hom_ext (by ext x; simp) (by ext x; simp))
      (Monoid.Coprod.hom_ext (by ext x; simp) (by ext x; simp))
  exact ⟨φ p₀, q₁.val, q₂.val,
    ⟨gCoprod.trans (eVK.trans (FundamentalGroup.homeomorphMulEquiv φ.toHomeomorph p₀))⟩⟩

/-- None of Thurston's seven non-spherical model geometries has a compact underlying space. -/
private theorem not_compactSpace_modelGeometry_space_of_ne_spherical {G : ModelGeometry}
    (hG : G ≠ .spherical) : ¬ CompactSpace G.Space := by
  have of_surj : ∀ (f : G.Space → ℝ), Continuous f → Function.Surjective f →
      ¬ CompactSpace G.Space := fun f hf hsurj _ ↦
    not_compactSpace_iff.mpr (inferInstance : NoncompactSpace ℝ) (hsurj.compactSpace hf)
  cases G with
  | spherical => exact (hG rfl).elim
  | euclidean =>
    exact of_surj (fun x ↦ x 0) (PiLp.continuous_apply 2 _ 0)
      fun r ↦ ⟨EuclideanSpace.single 0 r, by simp⟩
  | hyperbolic =>
    have hheight : Continuous (fun p : UpperHalfSpace (EuclideanSpace ℝ (Fin 2)) ↦ p.height) := by
      have heq : (fun p : UpperHalfSpace (EuclideanSpace ℝ (Fin 2)) ↦ p.height) =
          (WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin 2)) ℝ) ∘
            (fun p : UpperHalfSpace (EuclideanSpace ℝ (Fin 2)) ↦ (p : WithLp 2 _)) :=
        funext fun p ↦ (UpperHalfSpace.snd_coe p).symm
      rw [heq]
      exact (WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin 2)) ℝ).continuous.comp
        UpperHalfSpace.contMDiff_coe.continuous
    exact of_surj (fun p ↦ Real.log (UpperHalfSpace.height p))
      (hheight.log fun p ↦ (UpperHalfSpace.height_pos p).ne')
      fun r ↦ ⟨UpperHalfSpace.mk (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin 2)), Real.exp r))
        (by simpa using Real.exp_pos r), by simp [UpperHalfSpace.height_mk]⟩
  | sphereProd =>
    have _ : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
      NormedSpace.sphere_nonempty_rclike ℝ zero_le_one
    exact of_surj Prod.snd continuous_snd Prod.snd_surjective
  | hyperbolicProd =>
    have _ : Nonempty (UpperHalfSpace ℝ) :=
      ⟨UpperHalfSpace.mk (WithLp.toLp 2 ((0 : ℝ), 1)) (by simp)⟩
    exact of_surj Prod.snd continuous_snd Prod.snd_surjective
  | sl2Tilde =>
    exact of_surj (fun p ↦ (SL2Tilde.toProdDiffeomorph p).1)
      (continuous_fst.comp SL2Tilde.toProdDiffeomorph.continuous)
      fun r ↦ ⟨SL2Tilde.toProdDiffeomorph.symm (r, 0, 0), by simp⟩
  | nil =>
    exact of_surj (fun p ↦ (Nil.toProdDiffeomorph p).1)
      (continuous_fst.comp Nil.toProdDiffeomorph.continuous)
      fun r ↦ ⟨Nil.toProdDiffeomorph.symm (r, 0, 0), by simp⟩
  | sol =>
    exact of_surj (fun p ↦ (Sol.toProdDiffeomorph p).1)
      (continuous_fst.comp Sol.toProdDiffeomorph.continuous)
      fun r ↦ ⟨Sol.toProdDiffeomorph.symm (r, 0, 0), by simp⟩

/-- If a compact Hausdorff space `M` with finite fundamental group carries a Thurston geometric
structure modelled on `G`, then `G = .spherical`. -/
private theorem eq_spherical_of_hasGeometricStructure_compact_finite_pi1
    {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    {G : ModelGeometry} (hG : HasGeometricStructure M G)
    (hfin : ∀ x : M, Finite (FundamentalGroup M x)) : G = .spherical := by
  by_contra hne
  obtain ⟨Γ, _, p, hp⟩ := hasGeometricStructure_iff_exists_isQuotientCoveringMap.mp hG
  have hp_cov : IsCoveringMap p := hp.isCoveringMap
  obtain ⟨y₀⟩ := (inferInstance : Nonempty G.Space)
  have _ : Finite (FundamentalGroup M (p y₀)) := hfin (p y₀)
  have _ : Finite Γᵐᵒᵖ :=
    Finite.of_equiv (FundamentalGroup M (p y₀)) (hp.fundamentalGroupEquiv ⟨y₀, rfl⟩).toEquiv
  have _ : Finite Γ := Finite.of_equiv Γᵐᵒᵖ MulOpposite.opEquiv.symm
  have hcov : ∀ x : M, ∃ K : Set M, IsCompact K ∧ K ∈ 𝓝 x ∧ IsCompact (p ⁻¹' K) := fun x ↦ by
    obtain ⟨y, hy⟩ := hp.surjective x
    have _ : Nonempty (p ⁻¹' {x}) := ⟨⟨y, hy⟩⟩
    let t := (hp_cov x).toTrivialization
    obtain ⟨K, hKcomp, hKint, hKU⟩ :=
      exists_compact_subset t.open_baseSet ((hp_cov x).mem_toTrivialization_baseSet)
    have _ : Finite (p ⁻¹' {x}) := by
      refine Finite.of_surjective (fun γ : Γ ↦ (⟨γ • y, by
        rw [mem_preimage, mem_singleton_iff, hp.apply_eq_iff_mem_orbit.mpr ⟨γ, rfl⟩, hy]⟩ :
        p ⁻¹' {x})) fun ⟨z, hz⟩ ↦ ?_
      obtain ⟨γ, rfl⟩ := hp.apply_eq_iff_mem_orbit.mp (hz.trans hy.symm)
      exact ⟨γ, Subtype.ext rfl⟩
    let S : Set (M × (p ⁻¹' {x})) := K ×ˢ univ
    have hsub : S ⊆ t.target := fun ⟨_, _⟩ ⟨hm, _⟩ ↦ ⟨hKU hm, trivial⟩
    have himg : t.toOpenPartialHomeomorph.symm '' S = p ⁻¹' K := by
      ext z; simp only [mem_image, mem_preimage, S, mem_prod, mem_univ, and_true]; constructor
      · rintro ⟨⟨m, f⟩, hm, rfl⟩
        have ht := hsub ⟨hm, trivial⟩
        have hpz := t.proj_toFun (t.toOpenPartialHomeomorph.symm (m, f)) (t.map_target ht)
        have h1 : (t.toOpenPartialHomeomorph (t.toOpenPartialHomeomorph.symm (m, f))).1 = m :=
          congrArg Prod.fst (t.right_inv ht)
        exact (hpz.symm.trans h1).symm ▸ hm
      · intro hz
        have hzs : z ∈ t.source := t.source_eq ▸ hKU hz
        exact ⟨t z, (t.proj_toFun z hzs).symm ▸ hz, t.left_inv hzs⟩
    exact ⟨K, hKcomp, mem_interior_iff_mem_nhds.mp hKint,
      himg ▸ (hKcomp.prod isCompact_univ).image_of_continuousOn
        (t.toOpenPartialHomeomorph.continuousOn_symm.mono hsub)⟩
  choose K _ hKnhds hKpre using hcov
  obtain ⟨s, hs⟩ := isCompact_univ.elim_nhds_subcover K (fun x _ ↦ hKnhds x)
  have huniv : (univ : Set G.Space) = ⋃ x ∈ s, p ⁻¹' K x := by
    ext y; simp only [mem_univ, mem_iUnion, mem_preimage, true_iff]
    simpa only [mem_iUnion] using hs.2 (mem_univ (p y))
  exact not_compactSpace_modelGeometry_space_of_ne_spherical hne
    ⟨by rw [huniv]; exact s.isCompact_biUnion fun x _ ↦ hKpre x⟩

/-- **Orientable Ellipticization** (deduced from `thurston_perelman_geometrization`): every closed
connected orientable smooth 3-manifold with finite fundamental group admits a spherical geometric
structure. -/
@[megatheorem_corollary]
private theorem hasGeometricStructure_spherical_of_orientable_finite_fundamentalGroup
    {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [Orientable (𝓡 3) M]
    (hfin : ∀ x : M, Finite (FundamentalGroup M x)) :
    HasGeometricStructure M .spherical := by
  obtain ⟨k, P, hTop, hT2, hComp, hConn, hSC, hChart, hMan, hOri, hPrime, hIter, hDecomp⟩ :=
    thurston_perelman_geometrization (M := M)
  have hmain : ∀ (k : ℕ) (P : Fin k → Type u)
      [∀ i, TopologicalSpace (P i)] [∀ i, T2Space (P i)] [∀ i, CompactSpace (P i)]
      [∀ i, ConnectedSpace (P i)] [∀ i, SecondCountableTopology (P i)]
      [∀ i, ChartedSpace (EuclideanSpace ℝ (Fin 3)) (P i)]
      [∀ i, IsManifold (𝓡 3) ∞ (P i)],
      (∀ i, Orientable (𝓡 3) (P i)) → (∀ i, IsPrimeManifold 3 (P i)) →
      (∀ i, ∃ (n : ℕ) (T : Fin n → C(Circle × Circle, P i)),
        IsThurstonGeometricTorusDecomposition T) →
      ∀ (M : Type u) [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
        [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M],
        IsSmoothIteratedConnectedSum P M → (∀ x : M, Finite (FundamentalGroup M x)) →
        HasGeometricStructure M .spherical := by
    intro k; induction k with
    | zero =>
      intro P _ _ _ _ _ _ _ _ _ _ M _ _ _ _ _ _ hIter _
      obtain ⟨Φ⟩ := (isSmoothIteratedConnectedSum_zero_iff P).mp hIter
      exact Φ.toHomeomorph.hasGeometricStructure_iff.mpr
        hasGeometricStructure_spherical_sphere_three
    | succ k ih =>
      intro P _ _ _ _ _ _ _ hOri hPrime hDecomp M _ _ _ _ _ _ hIter hfinM
      obtain ⟨N, _, _, _, _, _, hIterN, hsum⟩ := (isSmoothIteratedConnectedSum_succ_iff P).mp hIter
      have _ : ConnectedSpace N := connectedSpace_of_isSmoothIteratedConnectedSum hIterN
      obtain ⟨xM, xP, xN, ⟨eVK⟩⟩ := exists_fundamentalGroup_connectedSum_mulEquiv hsum
      have _ : Finite (FundamentalGroup M xM) := hfinM xM
      have _ : Finite (Monoid.Coprod (FundamentalGroup (P 0) xP) (FundamentalGroup N xN)) :=
        Finite.of_equiv _ eVK.symm.toEquiv
      have _ : Finite (FundamentalGroup (P 0) xP) := Finite.of_injective _
        (Monoid.Coprod.inl_injective (M := FundamentalGroup (P 0) xP) (N := FundamentalGroup N xN))
      have _ : Finite (FundamentalGroup N xN) := Finite.of_injective _
        (Monoid.Coprod.inr_injective (M := FundamentalGroup (P 0) xP) (N := FundamentalGroup N xN))
      have _ : LocallyPathConnectedSpace (P 0) :=
        ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) (P 0)
      have _ : PathConnectedSpace (P 0) := PathConnectedSpace.of_locallyPathConnectedSpace
      have hfinP0 : ∀ x : P 0, Finite (FundamentalGroup (P 0) x) := fun x ↦
        Finite.of_equiv (FundamentalGroup (P 0) xP)
          (FundamentalGroup.fundamentalGroupMulEquivOfPath
            (PathConnectedSpace.somePath xP x)).toEquiv
      have _ : LocallyPathConnectedSpace N :=
        ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) N
      have _ : PathConnectedSpace N := PathConnectedSpace.of_locallyPathConnectedSpace
      have hfinN : ∀ x : N, Finite (FundamentalGroup N x) := fun x ↦
        Finite.of_equiv (FundamentalGroup N xN)
          (FundamentalGroup.fundamentalGroupMulEquivOfPath
            (PathConnectedSpace.somePath xN x)).toEquiv
      have hP0_sph : HasGeometricStructure (P 0) .spherical := by
        obtain ⟨n, T, hT⟩ := hDecomp 0
        have _ : IsEmpty (Fin n) :=
          ⟨fun i ↦ isAtoroidal_iff_of_compactSpace.mp
            (isAtoroidal_of_finite_fundamentalGroup hfinP0)
            (T i) (hT.isLocallyFlat i) (hT.isIncompressible i)⟩
        let y₀ : P 0 := Classical.arbitrary (P 0)
        have hU : ((⊤ : Opens (P 0)) : Set (P 0)) =
            connectedComponentIn (⋃ i, range (T i))ᶜ y₀ := by
          rw [Opens.coe_top, iUnion_of_empty, compl_empty, connectedComponentIn_univ,
            PreconnectedSpace.connectedComponent_eq_univ]
        obtain ⟨G, hG⟩ := hT.exists_hasGeometricStructure y₀ (by simp [iUnion_of_empty]) ⊤ hU
        have hG' : HasGeometricStructure (P 0) G :=
          (Homeomorph.Set.univ (P 0)).hasGeometricStructure_iff.mp hG
        rwa [eq_spherical_of_hasGeometricStructure_compact_finite_pi1 hG' hfinP0] at hG'
      have htriv : Subsingleton (FundamentalGroup (P 0) xP) ∨
          Subsingleton (FundamentalGroup N xN) := by
        by_contra hboth; push Not at hboth
        have _ : Nontrivial (FundamentalGroup (P 0) xP) := hboth.1
        have _ : Nontrivial (FundamentalGroup N xN) := hboth.2
        have _ : Infinite (Monoid.Coprod (FundamentalGroup (P 0) xP) (FundamentalGroup N xN)) :=
          infinite_coprod_of_nontrivial
        exact not_finite (Monoid.Coprod (FundamentalGroup (P 0) xP) (FundamentalGroup N xN))
      rcases htriv with hP0_triv | hN_triv
      · exfalso
        have _ : SimplyConnectedSpace (P 0) :=
          simplyConnectedSpace_of_subsingleton_fundamentalGroup xP
        obtain ⟨eS3⟩ :=
          nonempty_homeomorph_sphere_three_of_hasGeometricStructure_spherical hP0_sph
        obtain ⟨dS3⟩ :=
          PaperLib.Topology.ManifoldStabilization.nonempty_diffeomorph_three_of_homeomorph eS3
        exact (hPrime 0).isEmpty_diffeomorph_sphere.false dS3
      · have hN_sph : HasGeometricStructure N .spherical :=
          ih (fun i ↦ P i.succ) (fun i ↦ hOri i.succ) (fun i ↦ hPrime i.succ)
            (fun i ↦ hDecomp i.succ) N hIterN hfinN
        have _ : SimplyConnectedSpace N :=
          simplyConnectedSpace_of_subsingleton_fundamentalGroup xN
        obtain ⟨eN⟩ :=
          nonempty_homeomorph_sphere_three_of_hasGeometricStructure_spherical hN_sph
        have _ : SecondCountableTopology N :=
          ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) N
        obtain ⟨dN⟩ :=
          PaperLib.Topology.ManifoldStabilization.nonempty_diffeomorph_three_of_homeomorph eN
        obtain ⟨Φ⟩ := nonempty_diffeomorph_of_isSmoothConnectedSum_sphere hsum dN
        exact Φ.toHomeomorph.hasGeometricStructure_iff.mpr hP0_sph
  exact hmain k P hOri hPrime hDecomp M hIter hfin

/-- Every fixed-point-free continuous self-map of `S³` has homological degree `1`. -/
private theorem degree_eq_one_of_no_fixed_point_sphere_three
    (o : HomologicalOrientation (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (EuclideanSpace ℝ (Fin 3)) 3)
    (hE : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3)
    (f : C(sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (hfix : ∀ x, f x ≠ x) :
    o.degree o hE f = 1 := by
  let S3 := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
  let negMap : C(S3, S3) :=
    ⟨fun x ↦ ⟨-x.val, by
        rw [mem_sphere_zero_iff_norm, norm_neg, mem_sphere_zero_iff_norm.mp x.property]⟩,
      continuous_subtypeVal.neg.subtype_mk fun x ↦ by
        simp [S3, mem_sphere_zero_iff_norm.mp x.property]⟩
  have hne : ∀ p : unitInterval × S3,
      (1 - (p.1 : ℝ)) • (f p.2).val - (p.1 : ℝ) • p.2.val ≠ 0 := by
    rintro ⟨t, x⟩ h0
    have heq : (1 - (t : ℝ)) • (f x).val = (t : ℝ) • x.val := sub_eq_zero.mp h0
    have hnorm := congrArg norm heq
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr t.property.2),
      Real.norm_of_nonneg t.property.1, mem_sphere_zero_iff_norm.mp (f x).property,
      mem_sphere_zero_iff_norm.mp x.property, mul_one, mul_one] at hnorm
    have ht : (t : ℝ) = 1 / 2 := by linarith
    rw [ht] at heq; norm_num at heq
    exact hfix x (Subtype.ext heq)
  let H₁ : f.Homotopy negMap :=
    { toFun := fun p ↦
        let v := (1 - (p.1 : ℝ)) • (f p.2).val - (p.1 : ℝ) • p.2.val
        ⟨‖v‖⁻¹ • v, by
          rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
            inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hne p))]⟩
      continuous_toFun := by
        let v : unitInterval × S3 → EuclideanSpace ℝ (Fin 4) := fun p ↦
          (1 - (p.1 : ℝ)) • (f p.2).val - (p.1 : ℝ) • p.2.val
        have hv : Continuous v :=
          ((continuous_const.sub (continuous_subtypeVal.comp continuous_fst)).smul
            (continuous_subtypeVal.comp (f.continuous.comp continuous_snd))).sub
            ((continuous_subtypeVal.comp continuous_fst).smul
              (continuous_subtypeVal.comp continuous_snd))
        exact ((hv.norm.inv₀ fun p ↦ norm_ne_zero_iff.mpr (hne p)).smul hv).subtype_mk _
      map_zero_left := fun x ↦ by ext : 1; simp [mem_sphere_zero_iff_norm.mp (f x).property]
      map_one_left := fun x ↦ by ext : 1; simp [negMap, mem_sphere_zero_iff_norm.mp x.property] }
  let rotVec : unitInterval × S3 → EuclideanSpace ℝ (Fin 4) := fun p ↦
    WithLp.toLp 2 ![Real.cos (Real.pi * p.1) * p.2.val 0 - Real.sin (Real.pi * p.1) * p.2.val 1,
      Real.sin (Real.pi * p.1) * p.2.val 0 + Real.cos (Real.pi * p.1) * p.2.val 1,
      Real.cos (Real.pi * p.1) * p.2.val 2 - Real.sin (Real.pi * p.1) * p.2.val 3,
      Real.sin (Real.pi * p.1) * p.2.val 2 + Real.cos (Real.pi * p.1) * p.2.val 3]
  have hrot_norm : ∀ p, rotVec p ∈ S3 := fun ⟨t, x⟩ ↦ by
    have hsq : ‖rotVec (t, x)‖ ^ 2 = 1 := by
      have hx : ‖x.val‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.mp x.property, one_pow]
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four] at hx ⊢
      simp only [rotVec, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val, Matrix.cons_val_succ, Matrix.vecHead,
        Matrix.vecTail, Function.comp_apply] at hx ⊢
      have hsc := Real.sin_sq_add_cos_sq (Real.pi * (t : ℝ))
      nlinarith [sq_nonneg (x.val 0), sq_nonneg (x.val 1),
        sq_nonneg (x.val 2), sq_nonneg (x.val 3)]
    rw [mem_sphere_zero_iff_norm]
    nlinarith [norm_nonneg (rotVec (t, x))]
  let H₂ : (ContinuousMap.id S3).Homotopy negMap :=
    { toFun := fun p ↦ ⟨rotVec p, hrot_norm p⟩
      continuous_toFun := by
        refine (PiLp.continuous_toLp 2 _ |>.comp (continuous_pi fun i ↦ ?_)).subtype_mk _
        have hc : Continuous fun p : unitInterval × S3 ↦ Real.cos (Real.pi * p.1) :=
          Real.continuous_cos.comp (continuous_const.mul
            (continuous_subtypeVal.comp continuous_fst))
        have hs : Continuous fun p : unitInterval × S3 ↦ Real.sin (Real.pi * p.1) :=
          Real.continuous_sin.comp (continuous_const.mul
            (continuous_subtypeVal.comp continuous_fst))
        have hx : ∀ j : Fin 4, Continuous fun p : unitInterval × S3 ↦ p.2.val j := fun j ↦
          (PiLp.continuous_apply 2 _ j).comp (continuous_subtypeVal.comp continuous_snd)
        fin_cases i
        · exact (hc.mul (hx 0)).sub (hs.mul (hx 1))
        · exact (hs.mul (hx 0)).add (hc.mul (hx 1))
        · exact (hc.mul (hx 2)).sub (hs.mul (hx 3))
        · exact (hs.mul (hx 2)).add (hc.mul (hx 3))
      map_zero_left := fun x ↦ by ext i; fin_cases i <;> simp [rotVec]
      map_one_left := fun x ↦ by ext i; fin_cases i <;> simp [rotVec, negMap] }
  have _ : Nonempty S3 := NormedSpace.sphere_nonempty_rclike ℝ zero_le_one
  rw [o.degree_eq_of_homotopy o hE hE H₁ H₁.continuous.isProperMap,
    ← o.degree_eq_of_homotopy o hE hE H₂ H₂.continuous.isProperMap, o.degree_id hE]

/-- A non-orientable closed connected smooth 3-manifold cannot have a spherical orientation double
cover (the deck involution has degree `-1`, whereas any lift to `S³` is fixed-point-free and hence
has degree `1`). -/
private theorem not_hasGeometricStructure_spherical_orientationCover_of_not_orientable
    {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (hnot : ¬ Orientable (𝓡 3) M)
    (hsph : HasGeometricStructure (Manifold.OrientationCover (𝓡 3) M) .spherical) : False := by
  let S3 := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
  let Mtilde := Manifold.OrientationCover (𝓡 3) M
  have _ : ConnectedSpace Mtilde :=
    not_not.mp ((Manifold.OrientationCover.orientable_iff_not_connectedSpace (I := 𝓡 3)
      (M := M)).not.mp hnot)
  obtain ⟨Γ, hΓ_fin, p, hp⟩ :=
    hasGeometricStructure_spherical_iff_exists_finite_isQuotientCoveringMap.mp hsph
  have hp_cov : IsCoveringMap p := hp.isCoveringMap
  have _ : IsCancelSMul Γ S3 := hp.isCancelSMul
  let Q : Type := MulAction.orbitRel.Quotient Γ S3
  let qFun : S3 → Q := Quotient.mk (MulAction.orbitRel Γ S3)
  let qMap : C(S3, Q) := ⟨qFun, continuous_quotient_mk'⟩
  let eFun : Q → Mtilde := Quotient.lift p fun _ _ ⟨γ, hγ⟩ ↦
    hγ ▸ hp.apply_eq_iff_mem_orbit.mpr ⟨γ, rfl⟩
  have he_quot : IsQuotientMap eFun :=
    isQuotientMap_quotient_mk'.of_comp_isQuotientMap hp.toIsQuotientMap
  have he_inj : Function.Injective eFun := fun a b hab ↦
    Quotient.inductionOn₂ a b (fun _ _ hxy ↦ Quotient.sound (hp.apply_eq_iff_mem_orbit.mp hxy)) hab
  let e : Q ≃ₜ Mtilde :=
    (isHomeomorph_iff_isQuotientMap_injective.mpr ⟨he_quot, he_inj⟩).homeomorph _
  have _ : T2Space Q := e.isEmbedding.t2Space
  have _ : CompactSpace Q := e.symm.surjective.compactSpace e.symm.continuous
  have _ : ConnectedSpace Q := e.symm.surjective.connectedSpace e.symm.continuous
  have _ : Nonempty Q := ConnectedSpace.toNonempty
  have hq_cov : IsCoveringMap qFun := by
    rw [show qFun = e.symm ∘ p from funext fun _ ↦ (e.symm_apply_eq.mpr rfl).symm]
    exact e.symm.isCoveringMap.comp hp_cov fun x ↦
      (Set.finite_singleton (e x)).subset fun y hy ↦ by simpa [e.symm_apply_eq] using hy
  let cQ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) Q :=
    { atlas := (fun c ↦ e.toOpenPartialHomeomorph.trans c) ''
        atlas (EuclideanSpace ℝ (Fin 3)) Mtilde
      chartAt := fun x ↦ e.toOpenPartialHomeomorph.trans
        (chartAt (EuclideanSpace ℝ (Fin 3)) (e x))
      mem_chart_source := fun x ↦ by simp [mem_chart_source]
      chart_mem_atlas := fun x ↦ ⟨chartAt _ (e x), chart_mem_atlas _ _, rfl⟩ }
  have _ : IsManifold (𝓡 3) ∞ Q :=
    { compatible := by
        rintro _ _ ⟨c₁, hc₁, rfl⟩ ⟨c₂, hc₂, rfl⟩
        have hcomp : (e.toOpenPartialHomeomorph.trans c₁).symm.trans
            (e.toOpenPartialHomeomorph.trans c₂) = c₁.symm.trans c₂ := by ext <;> simp
        rw [hcomp]; exact HasGroupoid.compatible hc₁ hc₂ }
  let eDiff : Q ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ Mtilde :=
    { toEquiv := e.toEquiv
      contMDiff_toFun := fun x ↦ by
        rw [contMDiffAt_iff]
        refine ⟨e.continuous.continuousAt, contDiffWithinAt_id.congr_of_eventuallyEq
          (Filter.EventuallyEq.filter_mono (Filter.eventually_of_mem
            ((chartAt (EuclideanSpace ℝ (Fin 3)) (e x)).open_target.mem_nhds
              (mem_chart_target _ (e x))) fun z hz ↦ ?_) nhdsWithin_le_nhds) ?_⟩
        · change (chartAt _ (e x)) (e (e.symm ((chartAt _ (e x)).symm z))) = z
          rw [e.apply_symm_apply]; exact (chartAt _ (e x)).right_inv hz
        · change (chartAt _ (e x)) (e (e.symm ((chartAt _ (e x)).symm
            ((chartAt _ (e x)) (e x))))) = (chartAt _ (e x)) (e x)
          rw [e.apply_symm_apply, (chartAt _ (e x)).right_inv (mem_chart_target _ (e x))]
      contMDiff_invFun := fun y ↦ by
        obtain ⟨x, rfl⟩ := e.surjective y
        rw [contMDiffAt_iff]
        refine ⟨e.symm.continuous.continuousAt, contDiffWithinAt_id.congr_of_eventuallyEq
          (Filter.EventuallyEq.filter_mono (Filter.eventually_of_mem
            ((chartAt (EuclideanSpace ℝ (Fin 3)) (e x)).open_target.mem_nhds
              (mem_chart_target _ (e x))) fun z hz ↦ ?_) nhdsWithin_le_nhds) ?_⟩
        · change (chartAt _ (e (e.symm (e x)))) (e (e.symm ((chartAt _ (e x)).symm z))) = z
          rw [e.apply_symm_apply, e.apply_symm_apply]; exact (chartAt _ (e x)).right_inv hz
        · change (chartAt _ (e (e.symm (e x)))) (e (e.symm ((chartAt _ (e x)).symm
            ((chartAt _ (e x)) (e x))))) = (chartAt _ (e x)) (e x)
          rw [e.apply_symm_apply, e.apply_symm_apply,
            (chartAt _ (e x)).right_inv (mem_chart_target _ (e x))] }
  have hE : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  have hcard : Fintype.card (Fin 3) = Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by simp
  let oM : Manifold.Orientation (𝓡 3) Mtilde (Fin 3) :=
    (Manifold.OrientationCover.canonicalOrientation (I := 𝓡 3) (M := M)).reindex (finCongr hE)
  let oQ : Manifold.Orientation (𝓡 3) Q (Fin 3) :=
    oM.pullback (eDiff.contMDiff.of_le (by simp)) (fun _ ↦ eDiff.isInvertible_mfderiv (by simp))
      hcard
  let deck := Manifold.OrientationCover.deckDiffeomorph (I := 𝓡 3) (M := M) ∞
  let τQ : Q ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ Q := eDiff.trans (deck.trans eDiff.symm)
  let τQMap : C(Q, Q) := ⟨τQ, τQ.continuous⟩
  have hτQ_nofix : ∀ y : Q, τQ y ≠ y := fun y h ↦ by
    have h1 : eDiff (τQ y) = eDiff y := congrArg eDiff h
    rw [show eDiff (τQ y) = VectorBundleOrientationCover.deck (e y) from by
      change eDiff (eDiff.symm (deck (eDiff y))) = _
      rw [eDiff.apply_symm_apply]
      exact Manifold.OrientationCover.deckDiffeomorph_apply (I := 𝓡 3) (M := M) ∞ (e y)] at h1
    exact VectorBundleOrientationCover.deck_ne_self (e y) h1
  have hτQ_rev : ∀ y : Q,
      Manifold.Orientation.IsOrientationReversingAt oQ oQ τQ y := fun y ↦ by
    have h1 := Manifold.Orientation.isOrientationPreservingAt_pullback oM
      (eDiff.contMDiff.of_le (by simp)) (fun _ ↦ eDiff.isInvertible_mfderiv (by simp)) hcard y
    have h2 : oM.IsOrientationPreservingAt (-oM) VectorBundleOrientationCover.deck (e y) := by
      simpa using (Manifold.OrientationCover.isOrientationReversingAt_deck (I := 𝓡 3) (M := M)
        (e y)).reindex (finCongr hE)
    have h3 : (-oM).IsOrientationPreservingAt (-oQ) eDiff.symm
        (VectorBundleOrientationCover.deck (e y)) := by
      simpa using (Manifold.Orientation.isOrientationPreservingAt_pullback oM
        (eDiff.contMDiff.of_le (by simp)) (fun _ ↦ eDiff.isInvertible_mfderiv (by simp)) hcard
        (eDiff.symm (VectorBundleOrientationCover.deck (e y)))).diffeomorph_symm (by simp)
    have hτeq : (⇑τQ : Q → Q) =
        ⇑eDiff.symm ∘ VectorBundleOrientationCover.deck ∘ ⇑eDiff :=
      funext fun z ↦ congrArg eDiff.symm
        (Manifold.OrientationCover.deckDiffeomorph_apply (I := 𝓡 3) (M := M) ∞ (eDiff z))
    have hcomp :=
      h3.comp (f := ⇑VectorBundleOrientationCover.deck ∘ ⇑eDiff) (x := y) (h2.comp h1)
    rw [← hτeq] at hcomp
    exact (Manifold.Orientation.isOrientationPreservingAt_neg_right oQ oQ τQ y).mp hcomp
  let oQ_hom : HomologicalOrientation Q (EuclideanSpace ℝ (Fin 3)) 3 :=
    oQ.toHomologicalOrientation hE
  obtain ⟨oS₀⟩ := orientable_sphere_three.nonempty_orientation
  let oS_hom : HomologicalOrientation S3 (EuclideanSpace ℝ (Fin 3)) 3 :=
    (oS₀.reindex (finCongr hE)).toHomologicalOrientation hE
  have hdeg_τQ : oQ_hom.degree oQ_hom hE τQMap = -1 := by
    obtain ⟨y₀⟩ := (inferInstance : Nonempty Q)
    have hpre : (τQMap ⁻¹' {y₀}) = {τQ.symm y₀} := by
      ext y; exact τQ.toEquiv.eq_symm_apply.symm
    have hfin : (τQMap ⁻¹' {y₀}).Finite := hpre ▸ Set.finite_singleton _
    rw [oQ_hom.degree_eq_sum_localIndex oQ_hom hE hE τQ.continuous.isProperMap hfin,
      show hfin.toFinset = {τQ.symm y₀} by ext y; simp [hpre], Finset.sum_singleton,
      Manifold.Orientation.localIndex_toHomologicalOrientation hE hE oQ oQ
        τQMap (τQ.isInvertible_mfderiv (by simp))]
    exact Manifold.Orientation.orientationSign_of_isOrientationReversingAt
      (hτQ_rev (τQ.symm y₀))
  have _ : SimplyConnectedSpace S3 := simplyConnectedSpace_sphere_three
  have _ : LocallyPathConnectedSpace S3 :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) S3
  have _ : LocallyPathConnectedSpace Q :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) Q
  let x₀ : S3 := (NormedSpace.sphere_nonempty_rclike ℝ zero_le_one).some
  obtain ⟨x₁, hx₁⟩ := Quotient.mk_surjective (τQ (qFun x₀))
  obtain ⟨tauLift, ⟨_, htau_comp⟩, -⟩ :=
    hq_cov.existsUnique_continuousMap_lifts (τQMap.comp qMap) x₀ x₁ hx₁
  have htau_nofix : ∀ x : S3, tauLift x ≠ x := fun x hx ↦ by
    have h1 := congrFun htau_comp x
    simp only [Function.comp_apply, ContinuousMap.comp_apply, hx] at h1
    exact hτQ_nofix (qFun x) h1.symm
  have hdeg_tau : oS_hom.degree oS_hom hE tauLift = 1 :=
    degree_eq_one_of_no_fixed_point_sphere_three oS_hom hE tauLift htau_nofix
  have hcomap_γ : ∀ γ : Γ,
      oS_hom.comap (Homeomorph.smul γ (α := S3)).isOpenEmbedding = oS_hom := fun γ ↦ by
    let aγ : S3 ≃ₜ S3 := Homeomorph.smul γ
    let aγMap : C(S3, S3) := ⟨aγ, aγ.continuous⟩
    have hdeg_aγ : oS_hom.degree oS_hom hE aγMap = 1 := by
      by_cases hγ : γ = 1
      · subst hγ
        rw [show aγMap = ContinuousMap.id S3 by ext x; simp [aγMap, aγ], oS_hom.degree_id hE]
      · exact degree_eq_one_of_no_fixed_point_sphere_three oS_hom hE aγMap fun x hx ↦
          hγ (IsCancelSMul.eq_one_of_smul (by simpa [aγMap, aγ] using hx))
    rcases oS_hom.eq_or_eq_neg hE (oS_hom.comap aγ.isOpenEmbedding) with heq | hneg
    · exact heq
    · exfalso
      have hpre : (aγMap ⁻¹' {aγ x₀}) = {x₀} := by ext x; exact aγ.injective.eq_iff
      have hfin : (aγMap ⁻¹' {aγ x₀}).Finite := hpre ▸ Set.finite_singleton _
      have hsum := oS_hom.degree_eq_sum_localIndex oS_hom hE hE aγ.continuous.isProperMap hfin
      rw [show hfin.toFinset = {x₀} by ext x; simp [hpre], Finset.sum_singleton] at hsum
      have hloc := HomologicalOrientation.localIndex_comap oS_hom oS_hom hE IsOpenEmbedding.id
        aγ.isOpenEmbedding (f := ContinuousMap.id S3) (g := aγMap) (x := x₀)
        (Filter.Eventually.of_forall fun _ ↦ rfl)
      rw [HomologicalOrientation.comap_id, hneg, oS_hom.localIndex_neg_right oS_hom hE,
        oS_hom.localIndex_id hE, id_eq] at hloc
      linarith
  have hloc_const : ∀ γ : Γ, oS_hom.localIndex oQ_hom qMap (γ • x₀) =
      oS_hom.localIndex oQ_hom qMap x₀ := fun γ ↦ by
    have h1 := HomologicalOrientation.localIndex_comap oS_hom oQ_hom hE
      (Homeomorph.smul γ (α := S3)).isOpenEmbedding IsOpenEmbedding.id
      (f := qMap) (g := qMap) (x := x₀)
      (Filter.Eventually.of_forall fun _ ↦ Quotient.sound ⟨γ, rfl⟩)
    rw [hcomap_γ γ, HomologicalOrientation.comap_id] at h1; exact h1.symm
  have hloc_pm : oS_hom.localIndex oQ_hom qMap x₀ = 1 ∨ oS_hom.localIndex oQ_hom qMap x₀ = -1 :=
    oS_hom.localIndex_eq_one_or_eq_neg_one_of_isLocalHomeomorphOn oQ_hom hE
      hq_cov.isLocalHomeomorph.isLocalHomeomorphOn (mem_univ x₀)
  have hfib_fin : (qMap ⁻¹' {qFun x₀}).Finite := (Set.finite_range fun γ : Γ ↦ γ • x₀).subset
    fun _ hx ↦ let ⟨γ, hγ⟩ := Quotient.exact hx; ⟨γ, hγ⟩
  have hdeg_q_ne : oS_hom.degree oQ_hom hE qMap ≠ 0 := by
    rw [oS_hom.degree_eq_sum_localIndex oQ_hom hE hE qMap.continuous.isProperMap hfib_fin,
      show ∑ x ∈ hfib_fin.toFinset, oS_hom.localIndex oQ_hom qMap x =
          ∑ _ ∈ hfib_fin.toFinset, oS_hom.localIndex oQ_hom qMap x₀ from
        Finset.sum_congr rfl fun x hx ↦ by
          obtain ⟨γ, hγ⟩ := Quotient.exact (hfib_fin.mem_toFinset.mp hx)
          rw [← hγ]; exact hloc_const γ,
      Finset.sum_const, nsmul_eq_mul]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (Finset.card_pos.mpr
      ⟨x₀, hfib_fin.mem_toFinset.mpr rfl⟩).ne') (by rcases hloc_pm with h | h <;> simp [h])
  have hdeg_lhs := oS_hom.degree_comp oQ_hom oQ_hom hE hE hE
    τQMap.continuous.isProperMap qMap.continuous.isProperMap
  have hdeg_rhs := oS_hom.degree_comp oS_hom oQ_hom hE hE hE
    qMap.continuous.isProperMap tauLift.continuous.isProperMap
  rw [show τQMap.comp qMap = qMap.comp tauLift from
    ContinuousMap.ext fun x ↦ (congrFun htau_comp x).symm] at hdeg_lhs
  rw [hdeg_lhs, hdeg_τQ, hdeg_tau, mul_one] at hdeg_rhs; exact hdeg_q_ne (by linarith)

end EllipticizationReductionHelpers

/-! ### 5. Perelman's Ellipticization Theorem (Derived from `thurston_perelman_geometrization`) -/

section Megatheorem

/-- **Perelman's ellipticization theorem** (spherical space form theorem; Perelman 2002–2003;
Kleiner–Lott 2008; Morgan–Tian 2014): every closed connected smooth 3-manifold with finite
fundamental group is orientable and admits a spherical geometric structure.

Derived from `PaperLib.Topology.Manifold.thurston_perelman_geometrization`. -/
@[megatheorem_corollary]
theorem perelman_ellipticization
    {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (hfin : ∀ x : M, Finite (FundamentalGroup M x)) :
    Orientable (𝓡 3) M ∧ HasGeometricStructure M .spherical := by
  have hOri : Orientable (𝓡 3) M := by
    by_contra hnot
    have _ : ConnectedSpace (Manifold.OrientationCover (𝓡 3) M) := not_not.mp
      ((Manifold.OrientationCover.orientable_iff_not_connectedSpace (I := 𝓡 3) (M := M)).not.mp
        hnot)
    have hfin_cov : ∀ p : Manifold.OrientationCover (𝓡 3) M,
        Finite (FundamentalGroup (Manifold.OrientationCover (𝓡 3) M) p) := fun p ↦ by
      have _ : Finite (FundamentalGroup M p.proj) := hfin p.proj
      exact Finite.of_injective _
        ((Manifold.OrientationCover.isCoveringMap_proj (𝓡 3) M).mapOfEq_injective (e := p) rfl)
    exact not_hasGeometricStructure_spherical_orientationCover_of_not_orientable hnot
      (hasGeometricStructure_spherical_of_orientable_finite_fundamentalGroup hfin_cov)
  exact ⟨hOri, hasGeometricStructure_spherical_of_orientable_finite_fundamentalGroup hfin⟩

end Megatheorem

/-! ### 6. Corollaries of Perelman's Ellipticization Theorem -/

section EllipticizationCorollaries

/-- Every closed connected smooth 3-manifold with finite fundamental group is orientable. -/
@[megatheorem_corollary]
theorem perelman_ellipticization_orientable
    {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (hfin : ∀ x : M, Finite (FundamentalGroup M x)) :
    Orientable (𝓡 3) M :=
  (perelman_ellipticization hfin).1

/-- Every closed connected smooth 3-manifold with finite fundamental group admits a spherical
geometric structure. -/
@[megatheorem_corollary]
theorem perelman_ellipticization_hasGeometricStructure_spherical
    {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (hfin : ∀ x : M, Finite (FundamentalGroup M x)) :
    HasGeometricStructure M .spherical :=
  (perelman_ellipticization hfin).2

/-- Every closed connected smooth 3-manifold with finite fundamental group is realized as the
base of a quotient covering map `S³ → M` by a finite subgroup `Γ ≤ Isom(S³)` acting freely by
isometries. -/
@[megatheorem_corollary]
theorem perelman_ellipticization_exists_finite_spherical_quotient
    {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (hfin : ∀ x : M, Finite (FundamentalGroup M x)) :
    ∃ Γ : Subgroup (Isom (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)),
      Finite Γ ∧ ∃ p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M,
        IsQuotientCoveringMap p Γ :=
  hasGeometricStructure_spherical_iff_exists_finite_isQuotientCoveringMap.mp
    (perelman_ellipticization_hasGeometricStructure_spherical hfin)

/-- The universal cover of any closed connected smooth 3-manifold with finite fundamental group is
homeomorphic to the round 3-sphere `S³ ⊆ ℝ⁴`. -/
@[megatheorem_corollary]
theorem perelman_ellipticization_nonempty_homeomorph_universalCover_sphere_three
    {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (hfin : ∀ x : M, Finite (FundamentalGroup M x)) (x₀ : M) :
    Nonempty (UniversalCover x₀ ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  hasGeometricStructure_spherical_universalCover_homeomorph
    (perelman_ellipticization_hasGeometricStructure_spherical hfin) x₀

/-- No closed connected smooth 3-manifold with finite fundamental group admits a connected finite
cover with a mapping-torus presentation (combining Perelman's ellipticization theorem with the
compact universal-cover obstruction). -/
@[megatheorem_corollary]
theorem perelman_ellipticization_not_exists_finiteCover_mappingTorus
    {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (hfin : ∀ x : M, Finite (FundamentalGroup M x)) :
    ¬ ∃ (N : Type u) (_ : TopologicalSpace N) (_ : ConnectedSpace N) (p : N → M),
        IsFiniteCover p ∧ Nonempty (MappingTorusPresentation N) :=
  not_exists_finiteCover_mappingTorus_of_hasGeometricStructure_spherical
    (perelman_ellipticization_hasGeometricStructure_spherical hfin)

/-- **Topological 3D Poincaré deduced from Perelman's ellipticization theorem**: every closed
simply connected smooth 3-manifold is homeomorphic to the round 3-sphere `S³ ⊆ ℝ⁴`. -/
@[megatheorem_corollary]
theorem perelman_ellipticization_homeomorph_sphere_three_of_simplyConnected
    {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [SimplyConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] :
    Nonempty (M ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  nonempty_homeomorph_sphere_three_of_hasGeometricStructure_spherical
    (perelman_ellipticization_hasGeometricStructure_spherical fun _ ↦ inferInstance)

/-- **Full characterization of closed spherical 3-manifolds**: a closed connected smooth
3-manifold admits a spherical geometric structure if and only if its fundamental group is finite
at every basepoint. -/
@[megatheorem_corollary]
theorem perelman_ellipticization_hasGeometricStructure_spherical_iff_finite_fundamentalGroup
    {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] :
    HasGeometricStructure M .spherical ↔ ∀ x : M, Finite (FundamentalGroup M x) :=
  ⟨fun h x ↦ finite_fundamentalGroup_of_hasGeometricStructure_spherical h x,
    perelman_ellipticization_hasGeometricStructure_spherical⟩

end EllipticizationCorollaries

end PaperLib.Topology.Manifold
