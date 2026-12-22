module

public import PaperLib.AlgebraicTopology.PoincareDuality.IntersectionForm
public import PaperLib.Topology.SurfaceMappingClass.HyperbolicSurface
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Topology.Homotopy.Contractible
public import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.FiniteCWType
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Homological
public import TauCeti.AlgebraicTopology.Singular.SurfaceGenus
public import TauCeti.Analysis.Complex.Circle.Basic
public import TauCeti.Analysis.Complex.Circle.BigOperators
public import TauCeti.Analysis.Complex.Circle.CharacterExtension
public import TauCeti.Analysis.Complex.Circle.Conj
public import TauCeti.Analysis.Complex.Circle.HalfAngle
public import TauCeti.Analysis.Complex.Circle.Path
public import TauCeti.Analysis.Complex.Circle.PolarCurve
public import TauCeti.Analysis.Complex.Circle.PowerRecurrence
public import TauCeti.Analysis.Complex.Circle.Rotation
public import TauCeti.Analysis.Complex.Circle.Torsion
public import TauCeti.Analysis.Normed.Module.Ball.Homeomorph
public import TauCeti.Topology.CWComplex.Classical.RealProjective.Basic
public import TauCeti.Topology.CWComplex.Classical.RealProjective.Grassmannian
public import TauCeti.Topology.CWComplex.Classical.RealProjective.Inclusion

import PaperLib.AlgebraicTopology.RationalHomotopy.Rationalization.Hurewicz
import PaperLib.AlgebraicTopology.Singular.ManifoldTopHomology.Basic
import PaperLib.Topology.Surface.EulerGenus
import PaperLib.Topology.SurfaceMappingClass.CellularComplex
import Mathlib.Topology.Homotopy.Affine
import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.Sphere
import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.Surface.Basic
import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.Surface.Cover
import TauCeti.AlgebraicTopology.Cellular.RealProjective.Homology
import TauCeti.AlgebraicTopology.Singular.Sphere
import TauCeti.AlgebraicTopology.Sphere.CircleEmbedding
import TauCeti.AlgebraicTopology.Sphere.SimplyConnected
import TauCeti.Analysis.Complex.Conformal.Jordan.Schoenflies
import TauCeti.Analysis.Complex.Fuchsian.Polygon.EulerCharacteristic
import TauCeti.Geometry.Sphere.Circle

/-!
# Homological Recognition and Jordan--Schoenflies Separation of the Two-Sphere

Under standard Lean axioms, recognition theorems characterizing `Metric.sphere (0 : EuclideanSpace
ℝ (Fin 3)) 1`
among closed topological `2`-manifolds, together with the Jordan--Schoenflies trichotomy and
closure-nullhomotopy theorem for open subsets bounded by a Jordan curve:

1. **Hyperbolic surface Euler characteristic**: `HyperbolicSurface g hg` (`g ≥ 2`) has
   `TauCeti.FiniteCWType` and `TauCeti.eulerChar (HyperbolicSurface g hg) = 2 - 2 * g`.
2. **Closed `2`-sphere recognition**: for a compact connected Hausdorff `2`-manifold `S`
   (`ChartedSpace E S`, `Module.finrank ℝ E = 2`), `S ≃ₜ S²` iff `S` is homologically oriented
   with `TauCeti.surfaceGenus S = 0`, iff `IsHomologySphere ℤ 2 S` (no orientability assumed), and
   iff `SimplyConnectedSpace S`, plus the oriented `H₁(S; ℤ) = 0` criterion.
3. **Equatorial hemispheres and punctured `2`-spheres**: `S² \ E₀ = H_+ ∪ H_-` into disjoint open
   connected hemispheres with `closure H_± ≃ₜ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1`,
   and stereographic homeomorphisms `{x : S² // x ≠ q} ≃ₜ EuclideanSpace ℝ (Fin 2)`.
4. **Jordan--Schoenflies trichotomy and closure-nullhomotopy**: for `C ⊆ S²` homeomorphic to
   `Circle` (or `Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1`) and open `U ⊆ S²` with
   `Disjoint U C` and `frontier U ⊆ C`, either `U = ∅`, `closure U ≃ₜ closedBall 0 1`, or
   `U = Cᶜ` (`closure U = Set.univ`), and for `U.Nonempty` the inclusion `U → closure U` is
   nullhomotopic; plus transport along `M ≃ₜ S²` and `[Nontrivial]` witnesses.

## Main declarations

- `TopologicalSpace.instFiniteCWTypeHyperbolicSurface`,
  `TopologicalSpace.eulerChar_hyperbolicSurface`
- `TopologicalSpace.homeomorph_sphere_two_of_oriented_surfaceGenus_eq_zero`,
  `TopologicalSpace.nonempty_homeomorph_sphere_two_iff_oriented_surfaceGenus_eq_zero`,
  `TopologicalSpace.homeomorph_sphere_two_of_oriented_isZero_singularHomology_one`
- `TopologicalSpace.isHomologySphere_sphere_two`,
  `TopologicalSpace.homeomorph_sphere_two_of_isHomologySphere`,
  `TopologicalSpace.nonempty_homeomorph_sphere_two_iff_isHomologySphere`
- `TopologicalSpace.homeomorph_sphere_two_of_simplyConnectedSpace`,
  `TopologicalSpace.nonempty_homeomorph_sphere_two_iff_simplyConnectedSpace`
- `TopologicalSpace.sphereTwoEquator`, `TopologicalSpace.sphereTwoUpperHemisphere`,
  `TopologicalSpace.sphereTwoLowerHemisphere`,
  `TopologicalSpace.sphereTwoClosedUpperHemisphereHomeomorph`,
  `TopologicalSpace.sphereTwoClosedLowerHemisphereHomeomorph`,
  `TopologicalSpace.sphereTwo_compl_equator_components`
- `TopologicalSpace.sphereTwoComplSingletonHomeomorph`,
  `TopologicalSpace.contractibleSpace_sphereTwo_compl_singleton`,
  `TopologicalSpace.sphereTwo_compl_singleton_contractible`
- `TopologicalSpace.sphereTwo_open_nullhomotopic_in_closure_of_frontier_subset`,
  `TopologicalSpace.sphereTwo_open_nullhomotopic_in_closure_of_frontier_subset_of_sphere`,
  `TopologicalSpace.open_nullhomotopic_in_closure_of_homeomorph_sphereTwo`,
  `TopologicalSpace.open_nullhomotopic_in_closure_of_homeomorph_sphereTwo_of_sphere`,
  `TopologicalSpace.open_nullhomotopic_in_closure_of_isHomologySphere_two`

## References

* Alexander Lytchak, Koichi Nagano, Stephan Stadler, *CAT(0) 4-manifolds are Euclidean*,
  arXiv:2109.09438 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open AlgebraicTopology CategoryTheory.Limits Metric Module Set Topology
open scoped InnerProductSpace TensorProduct

namespace TopologicalSpace

/-! ### 1. Euler Characteristic of `HyperbolicSurface g hg` and `2`-Sphere Recognition -/

section SphereRecognition

private lemma isZero_singularHomology_one_of_simplyConnectedSpace
    (X : Type) [TopologicalSpace X] [SimplyConnectedSpace X] :
    IsZero (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of X)) := by
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  have hsubG : Subsingleton (FundamentalGroup X x₀) :=
    inferInstanceAs (Subsingleton (CategoryTheory.End (FundamentalGroupoid.mk x₀)))
  have _ : Subsingleton (Group.Abelianization (FundamentalGroup X x₀)) := ⟨fun a b ↦ by
    induction a using Quot.ind with | _ a =>
    induction b using Quot.ind with | _ b =>
    exact congrArg (Quot.mk _) (hsubG.elim a b)⟩
  have _ : Subsingleton (Additive (Group.Abelianization (FundamentalGroup X x₀))) :=
    Multiplicative.toAdd.subsingleton
  have _ := (TauCeti.HurewiczOne.hurewiczSingularHomologyOneAddEquiv X x₀).symm.toEquiv.subsingleton
  exact ModuleCat.isZero_iff_subsingleton.mpr inferInstance

private def orbitQuotientHomeomorphHyperbolicSurface (g : ℕ) (hg : 2 ≤ g) :
    MulAction.orbitRel.Quotient (hyperbolicSurfaceGroup g hg) UpperHalfPlane ≃ₜ
      HyperbolicSurface g hg := by
  have hqc := isQuotientCoveringMap_hyperbolicSurfaceProj g hg
  let f : MulAction.orbitRel.Quotient (hyperbolicSurfaceGroup g hg) UpperHalfPlane →
      HyperbolicSurface g hg :=
    Quotient.lift (hyperbolicSurfaceProj g hg) fun _ _ h ↦ hqc.apply_eq_iff_mem_orbit.mpr h
  have hf_bij : Function.Bijective f := ⟨fun a b hab ↦ by
    induction a using Quotient.inductionOn with | _ a =>
    induction b using Quotient.inductionOn with | _ b =>
    exact Quotient.sound (hqc.apply_eq_iff_mem_orbit.mp hab),
    fun y ↦ let ⟨z, hz⟩ := hyperbolicSurfaceProj_surjective g hg y; ⟨⟦z⟧, hz⟩⟩
  have hinv_cont : Continuous (Equiv.ofBijective f hf_bij).symm := by
    rw [hqc.toIsQuotientMap.continuous_iff]
    have hcomp : (Equiv.ofBijective f hf_bij).symm ∘ hyperbolicSurfaceProj g hg =
        Quotient.mk (MulAction.orbitRel (hyperbolicSurfaceGroup g hg) UpperHalfPlane) :=
      funext fun _ ↦ (Equiv.ofBijective f hf_bij).symm_apply_eq.mpr rfl
    exact hcomp ▸ continuous_quotient_mk'
  exact ⟨Equiv.ofBijective f hf_bij, isQuotientMap_quotient_mk'.continuous_iff.mpr hqc.continuous,
    hinv_cont⟩

/-- For every `g ≥ 2`, `HyperbolicSurface g hg` has finite CW type. -/
instance instFiniteCWTypeHyperbolicSurface (g : ℕ) (hg : 2 ≤ g) :
    TauCeti.FiniteCWType (HyperbolicSurface g hg) := by
  let _ : NeZero g := ⟨by omega⟩
  have hmap : ∀ i, (hyperbolicCommPairing g hg).map i ∈ hyperbolicSurfaceGroup g hg := fun i ↦ by
    rw [hyperbolicSurfaceGroup_def]; exact Subgroup.subset_closure (Set.mem_range_self i)
  let _ := (hyperbolicCommPairing g hg).finiteCWType_orbitRel_quotient hmap
    (hyperbolicSurfaceGroup_locallyFinite g hg) (hyperbolicSurfaceGroup_disjoint_interior g hg)
  exact (orbitQuotientHomeomorphHyperbolicSurface g hg).symm.finiteCWType

/-- **Euler characteristic of `HyperbolicSurface g hg`**: `χ(Σ_g) = 2 - 2g` for `g ≥ 2`. -/
theorem eulerChar_hyperbolicSurface (g : ℕ) (hg : 2 ≤ g) :
    TauCeti.eulerChar (HyperbolicSurface g hg) = 2 - 2 * (g : ℤ) := by
  let _ : NeZero g := ⟨by omega⟩
  set sp := hyperbolicCommPairing g hg
  have hmap : ∀ i, sp.map i ∈ hyperbolicSurfaceGroup g hg := fun i ↦ by
    rw [hyperbolicSurfaceGroup_def]; exact Subgroup.subset_closure (Set.mem_range_self i)
  let _ := sp.finiteCWType_orbitRel_quotient hmap
    (hyperbolicSurfaceGroup_locallyFinite g hg) (hyperbolicSurfaceGroup_disjoint_interior g hg)
  rw [(orbitQuotientHomeomorphHyperbolicSurface g hg).symm.toHomotopyEquiv.eulerChar_eq]
  have hχ := sp.eulerChar_orbitRel_quotient hmap
    (hyperbolicSurfaceGroup_locallyFinite g hg) (hyperbolicSurfaceGroup_disjoint_interior g hg)
  have hV : Nat.card sp.FiniteVertexCycle = 1 := by
    have _ : Subsingleton sp.FiniteVertexCycle := ⟨fun a b ↦ by
      induction a using Quotient.inductionOn with | _ a =>
      induction b using Quotient.inductionOn with | _ b =>
      have ha : a.val ∈ sp.cycle 0 := by
        rw [hyperbolicCommPairing_cycle_eq_univ g hg 0]; exact Finset.mem_univ a.val
      have hb : b.val ∈ sp.cycle 0 := by
        rw [hyperbolicCommPairing_cycle_eq_univ g hg 0]; exact Finset.mem_univ b.val
      exact Quotient.sound ((sp.mem_cycle_iff_sameCycle a.val b.val).1
        (sp.mem_cycle_trans (sp.mem_cycle_comm.1 ha) hb))⟩
    have _ : Nonempty sp.FiniteVertexCycle := ⟨Quotient.mk'' ⟨0, by
      simp [TauCeti.UpperHalfPlane.CompactConvexPolygon.vertex_toConvexPolygon]⟩⟩
    exact Nat.card_unique
  have hk : Nat.card {i : Fin (4 * g) // sp.pair i = i} = 0 := by
    have _ : IsEmpty {i : Fin (4 * g) // sp.pair i = i} :=
      ⟨fun ⟨i, hi⟩ ↦ commPair_ne_self g i (by rwa [hyperbolicCommPairing_pair] at hi)⟩
    simp
  have hE : Nat.card sp.SideRepresentative = 2 * g := by
    have h2 := sp.two_mul_natCard_sideRepresentative; rw [hk, add_zero] at h2; omega
  rw [hχ, hV, hk, hE]; push_cast; ring

/-- **Orientable genus-zero recognition of `S²`**: every compact connected Hausdorff topological
`2`-manifold `S` with a homological orientation and `TauCeti.surfaceGenus S = 0` is homeomorphic to
`Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1`. -/
theorem homeomorph_sphere_two_of_oriented_surfaceGenus_eq_zero
    {S E : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E S]
    (hE : finrank ℝ E = 2) (hO : Nonempty (TauCeti.HomologicalOrientation S E 2))
    (hg : TauCeti.surfaceGenus S = 0) :
    Nonempty (S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  rcases closed_orientable_surface_classification hE hO with hSph | hTor | ⟨g, hg2, ⟨eHyp⟩⟩
  · exact hSph
  · exfalso
    obtain ⟨eTor⟩ := hTor
    have hgen := eTor.surfaceGenus_eq
    rw [hg, TauCeti.surfaceGenus_circle_prod_circle] at hgen; omega
  · exfalso
    let _ : TauCeti.FiniteCWType S := eHyp.finiteCWType
    obtain ⟨o⟩ := hO
    have hχ₁ := eHyp.toHomotopyEquiv.eulerChar_eq
    rw [eulerChar_hyperbolicSurface g hg2] at hχ₁
    have hχ₂ := o.eulerChar_eq_two_sub_finrank_singularHomology_one hE
    rw [TauCeti.surfaceGenus_def] at hg; omega

/-- **Characterization of `S²` by orientability and genus zero**. -/
theorem nonempty_homeomorph_sphere_two_iff_oriented_surfaceGenus_eq_zero
    {S E : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E S]
    (hE : finrank ℝ E = 2) :
    Nonempty (S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ↔
      Nonempty (TauCeti.HomologicalOrientation S E 2) ∧ TauCeti.surfaceGenus S = 0 := by
  refine ⟨fun ⟨e⟩ ↦ ?_, fun ⟨hO, hg⟩ ↦
    homeomorph_sphere_two_of_oriented_surfaceGenus_eq_zero hE hO hg⟩
  have _ : SimplyConnectedSpace S :=
    e.toHomotopyEquiv.simplyConnectedSpace_of_sphere_euclideanSpace le_rfl
  exact ⟨TauCeti.HomologicalOrientation.nonempty_of_simplyConnectedSpace hE,
    e.surfaceGenus_eq.trans (TauCeti.surfaceGenus_sphere_of_two_le (n := 2) le_rfl)⟩

/-- **Orientable vanishing-`H₁(S; ℤ)` recognition of `S²`**: every compact connected Hausdorff
topological `2`-manifold `S` with a homological orientation and `H₁(S; ℤ) = 0` is homeomorphic to
`Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1`. -/
theorem homeomorph_sphere_two_of_oriented_isZero_singularHomology_one
    {S E : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E S]
    (hE : finrank ℝ E = 2) (hO : Nonempty (TauCeti.HomologicalOrientation S E 2))
    (hH₁ : IsZero (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of S))) :
    Nonempty (S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  have _ := ModuleCat.isZero_iff_subsingleton.mp hH₁
  have _ := (TopCat.ratTensorSingularHomologyEquiv (TopCat.of S) 1).symm.toEquiv.subsingleton
  apply homeomorph_sphere_two_of_oriented_surfaceGenus_eq_zero hE hO
  rw [TauCeti.surfaceGenus_def, finrank_zero_of_subsingleton, Nat.zero_div]

/-- `Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1` is an `R`-homology `2`-sphere over every
commutative ring `R : Type`. -/
instance isHomologySphere_sphere_two (R : Type) [CommRing R] :
    IsHomologySphere R 2 (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  let e : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ TopCat.sphere.{0} 2 :=
    (TauCeti.sphereHomeomorphOfFinrankEq
      ((finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).trans
        (TauCeti.finrank_euclideanSpace_ulift_fin.{0} 3).symm)).trans
      (TauCeti.diskBoundaryHomeomorph.{0} 3).symm
  (Homeomorph.isHomologySphere_iff R 2 e).mpr inferInstance

/-- **Integral homology `2`-sphere recognition**: every compact connected Hausdorff topological
`2`-manifold `S` satisfying `[IsHomologySphere ℤ 2 S]` (with no prior orientability hypothesis) is
homeomorphic to `Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1`. -/
theorem homeomorph_sphere_two_of_isHomologySphere
    {S E : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E S]
    [hS : IsHomologySphere ℤ 2 S] (hE : finrank ℝ E = 2) :
    Nonempty (S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  obtain ⟨e₁⟩ := hS.nonempty_linearEquiv 1
  obtain ⟨e₂⟩ := hS.nonempty_linearEquiv 2
  have hH₁ : IsZero (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of S)) := by
    have _ := ModuleCat.isZero_iff_subsingleton.mp
      (TauCeti.isZero_singularHomologyFunctor_topCatSphere_of_ne (ModuleCat.of ℤ ℤ)
        (n := 2) (q := 0) (by omega))
    have _ := e₁.toEquiv.subsingleton
    exact ModuleCat.isZero_iff_subsingleton.mpr inferInstance
  have hH₂_not_zero : ¬ IsZero (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S)) := fun hz ↦ by
    have _ := ModuleCat.isZero_iff_subsingleton.mp hz
    let isoCoeff : ModuleCat.of ℤ ℤ ≅ ModuleCat.of ℤ (ULift.{0} ℤ) :=
      (ULift.moduleEquiv : ULift.{0} ℤ ≃ₗ[ℤ] ℤ).symm.toModuleIso
    let isoMap := ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).mapIso isoCoeff).app (TopCat.of S)
    let isoSph := CategoryTheory.Iso.trans
      ((TauCeti.reducedSingularHomologySuccIso (ModuleCat.of ℤ ℤ) 1).app
        (TopCat.sphere.{0} 2)).symm
      (TauCeti.reducedSingularHomologyTopCatSphereIso (ModuleCat.of ℤ ℤ) 2)
    have _ := isoMap.toLinearEquiv.toEquiv.subsingleton
    have _ := e₂.symm.toEquiv.subsingleton
    exact not_subsingleton ℤ isoSph.symm.toLinearEquiv.toEquiv.subsingleton
  exact open PaperLib.AlgebraicTopology.Singular in
    homeomorph_sphere_two_of_oriented_isZero_singularHomology_one hE
      (ManifoldTopHomology.nonempty_homologicalOrientation_of_not_isZero_singularHomology
        hE hH₂_not_zero) hH₁

/-- **Characterization of `S²` as an integral homology `2`-sphere**. -/
theorem nonempty_homeomorph_sphere_two_iff_isHomologySphere
    {S E : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E S]
    (hE : finrank ℝ E = 2) :
    Nonempty (S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ↔ IsHomologySphere ℤ 2 S :=
  ⟨fun ⟨e⟩ ↦ (Homeomorph.isHomologySphere_iff ℤ 2 e).mpr inferInstance,
    fun h ↦ @homeomorph_sphere_two_of_isHomologySphere S E _ _ _ _ _ _ _ _ h hE⟩

/-- **Simply connected closed `2`-manifold recognition**: every compact simply connected Hausdorff
topological `2`-manifold `S` is homeomorphic to `Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1`. -/
theorem homeomorph_sphere_two_of_simplyConnectedSpace
    {S E : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S] [SimplyConnectedSpace S]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E S]
    (hE : finrank ℝ E = 2) :
    Nonempty (S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  homeomorph_sphere_two_of_oriented_isZero_singularHomology_one hE
    (TauCeti.HomologicalOrientation.nonempty_of_simplyConnectedSpace hE)
    (isZero_singularHomology_one_of_simplyConnectedSpace S)

/-- **Characterization of `S²` by simple connectivity**. -/
theorem nonempty_homeomorph_sphere_two_iff_simplyConnectedSpace
    {S E : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E S]
    (hE : finrank ℝ E = 2) :
    Nonempty (S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ↔ SimplyConnectedSpace S :=
  ⟨fun ⟨e⟩ ↦ e.toHomotopyEquiv.simplyConnectedSpace_of_sphere_euclideanSpace le_rfl,
    fun h ↦ @homeomorph_sphere_two_of_simplyConnectedSpace S E _ _ _ h _ _ _ _ hE⟩

end SphereRecognition

/-! ### 2. Equatorial Hemispheres and Stereographic Punctures on `S²` -/

section HemispheresAndPunctures

/-- The standard equator `{x ∈ S² | x 2 = 0}` of `S²`. -/
def sphereTwoEquator : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  {x | (x : EuclideanSpace ℝ (Fin 3)) 2 = 0}

/-- Unfolding identity for `TopologicalSpace.sphereTwoEquator`. -/
theorem sphereTwoEquator_def :
    sphereTwoEquator =
      {x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 | (x : EuclideanSpace ℝ (Fin 3)) 2 = 0} := rfl

/-- Membership characterization for `TopologicalSpace.sphereTwoEquator`. -/
@[simp, grind =]
theorem mem_sphereTwoEquator {x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} :
    x ∈ sphereTwoEquator ↔ (x : EuclideanSpace ℝ (Fin 3)) 2 = 0 := Iff.rfl

/-- The open northern hemisphere `{x ∈ S² | 0 < x 2}` of `S²`. -/
def sphereTwoUpperHemisphere : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  {x | 0 < (x : EuclideanSpace ℝ (Fin 3)) 2}

/-- Unfolding identity for `TopologicalSpace.sphereTwoUpperHemisphere`. -/
theorem sphereTwoUpperHemisphere_def :
    sphereTwoUpperHemisphere =
      {x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 | 0 < (x : EuclideanSpace ℝ (Fin 3)) 2} := rfl

/-- Membership characterization for `TopologicalSpace.sphereTwoUpperHemisphere`. -/
@[simp, grind =]
theorem mem_sphereTwoUpperHemisphere {x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} :
    x ∈ sphereTwoUpperHemisphere ↔ 0 < (x : EuclideanSpace ℝ (Fin 3)) 2 := Iff.rfl

/-- The open southern hemisphere `{x ∈ S² | x 2 < 0}` of `S²`. -/
def sphereTwoLowerHemisphere : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  {x | (x : EuclideanSpace ℝ (Fin 3)) 2 < 0}

/-- Unfolding identity for `TopologicalSpace.sphereTwoLowerHemisphere`. -/
theorem sphereTwoLowerHemisphere_def :
    sphereTwoLowerHemisphere =
      {x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 | (x : EuclideanSpace ℝ (Fin 3)) 2 < 0} := rfl

/-- Membership characterization for `TopologicalSpace.sphereTwoLowerHemisphere`. -/
@[simp, grind =]
theorem mem_sphereTwoLowerHemisphere {x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} :
    x ∈ sphereTwoLowerHemisphere ↔ (x : EuclideanSpace ℝ (Fin 3)) 2 < 0 := Iff.rfl

private lemma continuous_sphereTwo_coord (i : Fin 3) :
    Continuous fun x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
      (x : EuclideanSpace ℝ (Fin 3)) i :=
  (PiLp.continuous_apply 2 _ i).comp continuous_subtypeVal

private lemma sphereTwo_coord_sq_sum (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ((x : EuclideanSpace ℝ (Fin 3)) 0) ^ 2 + ((x : EuclideanSpace ℝ (Fin 3)) 1) ^ 2 +
      ((x : EuclideanSpace ℝ (Fin 3)) 2) ^ 2 = 1 := by
  have h1 : ‖(x : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = 1 := by
    rw [mem_sphere_zero_iff_norm.mp x.property, one_pow]
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h1
  simpa [Real.norm_eq_abs, sq_abs] using h1

private lemma plane_norm_sq_eq (y : EuclideanSpace ℝ (Fin 2)) :
    ‖y‖ ^ 2 = (y 0) ^ 2 + (y 1) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]

/-- Homeomorphism from `{x ∈ S² | 0 ≤ x 2}` onto
`Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1` via coordinate projection. -/
def sphereTwoNonnegHemisphereHomeomorph :
    {x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 | 0 ≤ (x : EuclideanSpace ℝ (Fin 3)) 2} ≃ₜ
      closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 where
  toFun x := ⟨WithLp.toLp 2 fun i ↦ (x.val : EuclideanSpace ℝ (Fin 3)) i.castSucc, by
    rw [mem_closedBall_zero_iff]
    set v : EuclideanSpace ℝ (Fin 2) :=
      WithLp.toLp 2 fun i : Fin 2 ↦ (x.val : EuclideanSpace ℝ (Fin 3)) i.castSucc
    have hx1 : ((x.val : EuclideanSpace ℝ (Fin 3)) 0) ^ 2 +
        ((x.val : EuclideanSpace ℝ (Fin 3)) 1) ^ 2 +
        ((x.val : EuclideanSpace ℝ (Fin 3)) 2) ^ 2 = 1 := by
      have h1 : ‖(x.val : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = 1 := by
        rw [mem_sphere_zero_iff_norm.mp x.val.property, one_pow]
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h1
      simpa [Real.norm_eq_abs, sq_abs] using h1
    have hv : ‖v‖ ^ 2 ≤ 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs]
      change ((x.val : EuclideanSpace ℝ (Fin 3)) 0) ^ 2 +
        ((x.val : EuclideanSpace ℝ (Fin 3)) 1) ^ 2 ≤ 1
      linarith [sq_nonneg ((x.val : EuclideanSpace ℝ (Fin 3)) 2)]
    nlinarith [norm_nonneg v]⟩
  invFun y := ⟨⟨WithLp.toLp 2 fun j : Fin 3 ↦
    if hj : j.val < 2 then (y : EuclideanSpace ℝ (Fin 2)) ⟨j.val, hj⟩
    else Real.sqrt (1 - ‖(y : EuclideanSpace ℝ (Fin 2))‖ ^ 2), by
    rw [mem_sphere_zero_iff_norm]
    have hy : ‖(y : EuclideanSpace ℝ (Fin 2))‖ ≤ 1 := mem_closedBall_zero_iff.mp y.property
    have hnonneg : 0 ≤ 1 - ‖(y : EuclideanSpace ℝ (Fin 2))‖ ^ 2 := by
      nlinarith [norm_nonneg (y : EuclideanSpace ℝ (Fin 2))]
    have hy2 : ‖(y : EuclideanSpace ℝ (Fin 2))‖ ^ 2 =
        ((y : EuclideanSpace ℝ (Fin 2)) 0) ^ 2 + ((y : EuclideanSpace ℝ (Fin 2)) 1) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
    set v : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 fun j : Fin 3 ↦
      if hj : j.val < 2 then (y : EuclideanSpace ℝ (Fin 2)) ⟨j.val, hj⟩
      else Real.sqrt (1 - ‖(y : EuclideanSpace ℝ (Fin 2))‖ ^ 2)
    have hv : ‖v‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      have h0 : v 0 = (y : EuclideanSpace ℝ (Fin 2)) 0 := rfl
      have h1 : v 1 = (y : EuclideanSpace ℝ (Fin 2)) 1 := rfl
      have h2 : v 2 = Real.sqrt (1 - ‖(y : EuclideanSpace ℝ (Fin 2))‖ ^ 2) := rfl
      simp only [Real.norm_eq_abs, sq_abs, h0, h1, h2]
      rw [Real.sq_sqrt hnonneg, hy2]; ring
    nlinarith [norm_nonneg v]⟩, Real.sqrt_nonneg _⟩
  left_inv x := by
    apply Subtype.ext; apply Subtype.ext; ext j; fin_cases j
    · rfl
    · rfl
    · change Real.sqrt (1 - ‖(WithLp.toLp 2
        fun i : Fin 2 ↦ (x.val : EuclideanSpace ℝ (Fin 3)) i.castSucc :
          EuclideanSpace ℝ (Fin 2))‖ ^ 2) = (x.val : EuclideanSpace ℝ (Fin 3)) 2
      rw [plane_norm_sq_eq]
      have h1 : 1 - (((x.val : EuclideanSpace ℝ (Fin 3)) 0) ^ 2 +
          ((x.val : EuclideanSpace ℝ (Fin 3)) 1) ^ 2) =
          ((x.val : EuclideanSpace ℝ (Fin 3)) 2) ^ 2 := by linarith [sphereTwo_coord_sq_sum x.val]
      exact (congrArg Real.sqrt h1).trans (Real.sqrt_sq x.property)
  right_inv y := by apply Subtype.ext; ext i; fin_cases i <;> rfl
  continuous_toFun := by
    refine Continuous.subtype_mk
      ((EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i ↦ ?_)) _
    exact (continuous_sphereTwo_coord i.castSucc).comp continuous_subtypeVal
  continuous_invFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk
      ((EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp (continuous_pi fun j ↦ ?_)) _) _
    fin_cases j
    · exact (PiLp.continuous_apply 2 _ 0).comp continuous_subtypeVal
    · exact (PiLp.continuous_apply 2 _ 1).comp continuous_subtypeVal
    · exact Real.continuous_sqrt.comp
        (continuous_const.sub ((continuous_norm.comp continuous_subtypeVal).pow 2))

/-- `sphereTwoUpperHemisphere` is open in `S²`. -/
theorem isOpen_sphereTwoUpperHemisphere : IsOpen sphereTwoUpperHemisphere :=
  isOpen_lt continuous_const (continuous_sphereTwo_coord 2)

/-- `sphereTwoLowerHemisphere` is open in `S²`. -/
theorem isOpen_sphereTwoLowerHemisphere : IsOpen sphereTwoLowerHemisphere :=
  isOpen_lt (continuous_sphereTwo_coord 2) continuous_const

/-- `sphereTwoUpperHemisphere` and `sphereTwoLowerHemisphere` are disjoint. -/
theorem disjoint_sphereTwoUpperHemisphere_lowerHemisphere :
    Disjoint sphereTwoUpperHemisphere sphereTwoLowerHemisphere :=
  Set.disjoint_left.mpr fun _ (hpos : 0 < _) (hneg : _ < 0) ↦ lt_asymm hpos hneg

/-- The complement of `sphereTwoEquator` in `S²` is the union of the upper and lower hemispheres. -/
theorem compl_sphereTwoEquator_eq_union :
    sphereTwoEquatorᶜ = sphereTwoUpperHemisphere ∪ sphereTwoLowerHemisphere := by
  ext x
  simp only [mem_compl_iff, mem_sphereTwoEquator, mem_union, mem_sphereTwoUpperHemisphere,
    mem_sphereTwoLowerHemisphere]
  exact ne_iff_lt_or_gt.trans or_comm

/-- Antipodal negation on `S²` maps `sphereTwoUpperHemisphere` onto `sphereTwoLowerHemisphere`. -/
theorem antipodal_image_sphereTwoUpperHemisphere :
    (Homeomorph.neg (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) '' sphereTwoUpperHemisphere =
      sphereTwoLowerHemisphere := by
  ext x
  simp only [mem_image, Homeomorph.coe_neg, mem_sphereTwoUpperHemisphere,
    mem_sphereTwoLowerHemisphere]
  refine ⟨?_, fun hx ↦ ⟨-x, ?_, neg_neg x⟩⟩
  · rintro ⟨y, hy, rfl⟩; change (-y : EuclideanSpace ℝ (Fin 3)) 2 < 0; simp [hy]
  · change 0 < (-x : EuclideanSpace ℝ (Fin 3)) 2; simp [hx]

/-- `sphereTwoUpperHemisphere` is connected. -/
theorem isConnected_sphereTwoUpperHemisphere : IsConnected sphereTwoUpperHemisphere := by
  let g : ball (0 : EuclideanSpace ℝ (Fin 2)) 1 → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    fun y ↦ (sphereTwoNonnegHemisphereHomeomorph.symm ⟨y.val, ball_subset_closedBall
        y.property⟩).val
  have hg_cont : Continuous g :=
    continuous_subtypeVal.comp (sphereTwoNonnegHemisphereHomeomorph.symm.continuous.comp
      (Continuous.subtype_mk continuous_subtypeVal _))
  have himg : Set.range g = sphereTwoUpperHemisphere := by
    ext x; simp only [mem_range, mem_sphereTwoUpperHemisphere]
    refine ⟨?_, fun (hx : 0 < _) ↦ ?_⟩
    · rintro ⟨y, rfl⟩
      have hy : ‖(y : EuclideanSpace ℝ (Fin 2))‖ < 1 := mem_ball_zero_iff.mp y.property
      exact Real.sqrt_pos.mpr (by nlinarith [norm_nonneg (y : EuclideanSpace ℝ (Fin 2))])
    · let z := sphereTwoNonnegHemisphereHomeomorph ⟨x, hx.le⟩
      have hz_ball : z.val ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
        rw [mem_ball_zero_iff]
        have hsq : ‖z.val‖ ^ 2 < 1 := by
          rw [plane_norm_sq_eq]
          change ((x : EuclideanSpace ℝ (Fin 3)) 0) ^ 2 +
            ((x : EuclideanSpace ℝ (Fin 3)) 1) ^ 2 < 1
          linarith [sphereTwo_coord_sq_sum x, sq_pos_of_pos hx]
        nlinarith [norm_nonneg z.val]
      exact ⟨⟨z.val, hz_ball⟩, congrArg Subtype.val
        (sphereTwoNonnegHemisphereHomeomorph.symm_apply_apply ⟨x, hx.le⟩)⟩
  have _ : ConnectedSpace (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    isConnected_iff_connectedSpace.mp ((convex_ball (0 : EuclideanSpace ℝ (Fin 2)) 1).isConnected
      (nonempty_ball.mpr one_pos))
  exact himg ▸ isConnected_range hg_cont

/-- `sphereTwoLowerHemisphere` is connected. -/
theorem isConnected_sphereTwoLowerHemisphere : IsConnected sphereTwoLowerHemisphere := by
  rw [← antipodal_image_sphereTwoUpperHemisphere]
  exact isConnected_sphereTwoUpperHemisphere.image _ (Homeomorph.neg _).continuous.continuousOn

/-- The closure of `sphereTwoUpperHemisphere` in `S²` is `{x ∈ S² | 0 ≤ x 2}`. -/
theorem closure_sphereTwoUpperHemisphere_eq :
    closure sphereTwoUpperHemisphere =
      {x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 | 0 ≤ (x : EuclideanSpace ℝ (Fin 3)) 2} := by
  refine subset_antisymm (closure_minimal (fun _ (hx : 0 < _) ↦ hx.le)
    (isClosed_le continuous_const (continuous_sphereTwo_coord 2))) fun x hx ↦ ?_
  let y : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    sphereTwoNonnegHemisphereHomeomorph ⟨x, hx⟩
  have hy_cl : y.val ∈ closure (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
    rw [closure_ball (0 : EuclideanSpace ℝ (Fin 2)) one_ne_zero]; exact y.property
  rw [Metric.mem_closure_iff] at hy_cl ⊢
  intro ε hε
  let f : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 →
      sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    fun w ↦ (sphereTwoNonnegHemisphereHomeomorph.symm w).val
  have hf_cont : Continuous f :=
    continuous_subtypeVal.comp sphereTwoNonnegHemisphereHomeomorph.symm.continuous
  have hfy : f y = x :=
    congrArg Subtype.val (sphereTwoNonnegHemisphereHomeomorph.symm_apply_apply ⟨x, hx⟩)
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.mp hf_cont.continuousAt ε hε
  obtain ⟨w, hw_ball, hw_dist⟩ := hy_cl δ hδ
  let w' : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := ⟨w, ball_subset_closedBall hw_ball⟩
  have hw'_pos : f w' ∈ sphereTwoUpperHemisphere :=
    Real.sqrt_pos.mpr (by nlinarith [mem_ball_zero_iff.mp hw_ball, norm_nonneg w])
  refine ⟨f w', hw'_pos, ?_⟩
  rw [← hfy, dist_comm]
  exact hclose (by change dist w y.val < δ; rwa [dist_comm])

/-- The closure of `sphereTwoLowerHemisphere` in `S²` is `{x ∈ S² | x 2 ≤ 0}`. -/
theorem closure_sphereTwoLowerHemisphere_eq :
    closure sphereTwoLowerHemisphere =
      {x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 | (x : EuclideanSpace ℝ (Fin 3)) 2 ≤ 0} := by
  rw [← antipodal_image_sphereTwoUpperHemisphere, ← Homeomorph.image_closure,
    closure_sphereTwoUpperHemisphere_eq]
  ext x; simp only [mem_image, Homeomorph.coe_neg, mem_ofPred_eq]
  refine ⟨?_, fun hx ↦ ⟨-x, ?_, neg_neg x⟩⟩
  · rintro ⟨y, hy, rfl⟩; change (-y : EuclideanSpace ℝ (Fin 3)) 2 ≤ 0; simp [hy]
  · change 0 ≤ (-x : EuclideanSpace ℝ (Fin 3)) 2; simp [hx]

/-- Explicit homeomorphism from `closure sphereTwoUpperHemisphere` onto
`Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1` via coordinate projection. -/
def sphereTwoClosedUpperHemisphereHomeomorph :
    closure sphereTwoUpperHemisphere ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
  (Homeomorph.setCongr closure_sphereTwoUpperHemisphere_eq).trans
    sphereTwoNonnegHemisphereHomeomorph

/-- Coordinate evaluation of `sphereTwoClosedUpperHemisphereHomeomorph`. -/
@[simp, grind =]
theorem coe_sphereTwoClosedUpperHemisphereHomeomorph_apply
    (x : closure sphereTwoUpperHemisphere) (i : Fin 2) :
    (sphereTwoClosedUpperHemisphereHomeomorph x : EuclideanSpace ℝ (Fin 2)) i =
      (x.val : EuclideanSpace ℝ (Fin 3)) i.castSucc := rfl

/-- Explicit homeomorphism from `closure sphereTwoLowerHemisphere` onto
`Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1` via antipodal reflection. -/
def sphereTwoClosedLowerHemisphereHomeomorph :
    closure sphereTwoLowerHemisphere ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
  (((Homeomorph.neg (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)).image
    (closure sphereTwoUpperHemisphere)).trans
      (Homeomorph.setCongr ((Homeomorph.image_closure _ _).trans
        (congrArg closure antipodal_image_sphereTwoUpperHemisphere)))).symm.trans
    sphereTwoClosedUpperHemisphereHomeomorph

private lemma contractibleSpace_closedBall_finTwo :
    ContractibleSpace (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
  (convex_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).contractibleSpace
    (nonempty_closedBall.mpr zero_le_one)

/-- `closure sphereTwoUpperHemisphere` is contractible. -/
instance contractibleSpace_closure_sphereTwoUpperHemisphere :
    ContractibleSpace (closure sphereTwoUpperHemisphere) :=
  let _ := contractibleSpace_closedBall_finTwo
  sphereTwoClosedUpperHemisphereHomeomorph.contractibleSpace

/-- `closure sphereTwoLowerHemisphere` is contractible. -/
instance contractibleSpace_closure_sphereTwoLowerHemisphere :
    ContractibleSpace (closure sphereTwoLowerHemisphere) :=
  let _ := contractibleSpace_closedBall_finTwo
  sphereTwoClosedLowerHemisphereHomeomorph.contractibleSpace

/-- **Equatorial complement and contractible closed hemispheres on `S²`**. -/
theorem sphereTwo_compl_equator_components :
    sphereTwoEquatorᶜ = sphereTwoUpperHemisphere ∪ sphereTwoLowerHemisphere ∧
    Disjoint sphereTwoUpperHemisphere sphereTwoLowerHemisphere ∧
    IsOpen sphereTwoUpperHemisphere ∧ IsOpen sphereTwoLowerHemisphere ∧
    IsConnected sphereTwoUpperHemisphere ∧ IsConnected sphereTwoLowerHemisphere ∧
    Nonempty (closure sphereTwoUpperHemisphere ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) ∧
    Nonempty (closure sphereTwoLowerHemisphere ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) ∧
    ContractibleSpace (closure sphereTwoUpperHemisphere) ∧
    ContractibleSpace (closure sphereTwoLowerHemisphere) :=
  ⟨compl_sphereTwoEquator_eq_union, disjoint_sphereTwoUpperHemisphere_lowerHemisphere,
    isOpen_sphereTwoUpperHemisphere, isOpen_sphereTwoLowerHemisphere,
    isConnected_sphereTwoUpperHemisphere, isConnected_sphereTwoLowerHemisphere,
    ⟨sphereTwoClosedUpperHemisphereHomeomorph⟩, ⟨sphereTwoClosedLowerHemisphereHomeomorph⟩,
    inferInstance, inferInstance⟩

/-- Stereographic homeomorphism `{x : S² // x ≠ q} ≃ₜ EuclideanSpace ℝ (Fin 2)`. -/
def sphereTwoComplSingletonHomeomorph (q : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    {x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 // x ≠ q} ≃ₜ EuclideanSpace ℝ (Fin 2) :=
  have hq1 : ‖(q : EuclideanSpace ℝ (Fin 3))‖ = 1 := norm_eq_of_mem_sphere q
  have hq0 : (q : EuclideanSpace ℝ (Fin 3)) ≠ 0 := fun h ↦ by simp [h] at hq1
  have _ : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hsrc : {x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 | x ≠ q} =
      (stereographic hq1).source := by ext x; simp [stereographic_source]
  ((Homeomorph.setCongr hsrc).trans (stereographic hq1).toHomeomorphSourceTarget).trans <|
    ((Homeomorph.setCongr (stereographic_target hq1)).trans (Homeomorph.Set.univ _)).trans
      (OrthonormalBasis.fromOrthogonalSpanSingleton 2 hq0).repr.toHomeomorph

/-- Every punctured `2`-sphere `{x : S² // x ≠ q}` is contractible. -/
instance contractibleSpace_sphereTwo_compl_singleton
    (q : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ContractibleSpace {x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 // x ≠ q} :=
  (sphereTwoComplSingletonHomeomorph q).contractibleSpace

/-- **Stereographic homeomorphism and contractibility of punctured `S²`**. -/
theorem sphereTwo_compl_singleton_contractible (q : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    Nonempty ({x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 // x ≠ q} ≃ₜ
      EuclideanSpace ℝ (Fin 2)) ∧
    ContractibleSpace {x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 // x ≠ q} :=
  ⟨⟨sphereTwoComplSingletonHomeomorph q⟩, inferInstance⟩

end HemispheresAndPunctures

/-! ### 3. standard Lean axioms Jordan--Schoenflies Trichotomy and Nullhomotopy on `S²` -/

section JordanSchoenfliesNullhomotopy

private lemma exists_sphereTwo_homeomorph_image_equator_eq
    {C : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)} (hC : Nonempty (Circle ≃ₜ C)) :
    ∃ Φ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      Φ '' sphereTwoEquator = C := by
  obtain ⟨eC⟩ := hC
  have hCJ : TauCeti.IsJordanCurve C := TauCeti.isJordanCurve_iff.mpr ⟨eC.symm⟩
  let γ : sphere (0 : ℂ) 1 → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    fun z ↦ (eC (Circle.homeomorphSphere.symm z)).val
  have hγ_cont : Continuous γ :=
    continuous_subtypeVal.comp (eC.continuous.comp Circle.homeomorphSphere.symm.continuous)
  have hγ_inj : Function.Injective γ := fun a b hab ↦
    Circle.homeomorphSphere.symm.injective (eC.injective (Subtype.ext hab))
  have hrank : 2 < Module.rank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    rw [← finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num
  have hnot_surj :=
    TauCeti.not_surjective_of_continuous_injective_circle_sphere hrank hγ_cont hγ_inj
  have hrange : Set.range γ = C := by
    ext x; simp only [mem_range, γ]
    exact ⟨fun ⟨_, h⟩ ↦ h ▸ (eC _).property,
      fun hx ↦ ⟨Circle.homeomorphSphere (eC.symm ⟨x, hx⟩), by simp⟩⟩
  obtain ⟨v, hv⟩ : ∃ v, v ∉ C := by rw [← hrange]; simpa [Function.Surjective] using hnot_surj
  have _ : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3) := ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨e₀, -, he₀⟩ := hCJ.exists_homeomorph_image_inner_eq_zero hv
  let b : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1
  have hab : ‖b‖ = ‖(v : EuclideanSpace ℝ (Fin 3))‖ :=
    (show ‖b‖ = 1 by simp [b]).trans (norm_eq_of_mem_sphere v).symm
  let R : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (ℝ ∙ (b - (v : EuclideanSpace ℝ (Fin 3))))ᗮ.reflection
  have hRb : R b = (v : EuclideanSpace ℝ (Fin 3)) := Submodule.reflection_sub hab
  let eR : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    { toFun := fun x ↦ ⟨R x.val, by
        rw [mem_sphere_zero_iff_norm, R.norm_map]; exact mem_sphere_zero_iff_norm.mp x.property⟩
      invFun := fun x ↦ ⟨R.symm x.val, by
        rw [mem_sphere_zero_iff_norm, R.symm.norm_map]; exact mem_sphere_zero_iff_norm.mp
            x.property⟩
      left_inv := fun x ↦ Subtype.ext (R.symm_apply_apply x.val)
      right_inv := fun x ↦ Subtype.ext (R.apply_symm_apply x.val)
      continuous_toFun := continuous_induced_rng.mpr (R.continuous.comp continuous_subtypeVal)
      continuous_invFun :=
        continuous_induced_rng.mpr (R.symm.continuous.comp continuous_subtypeVal) }
  have heR_eq : eR '' sphereTwoEquator =
      {y : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 |
        ⟪(y : EuclideanSpace ℝ (Fin 3)), (v : EuclideanSpace ℝ (Fin 3))⟫_ℝ = 0} := by
    ext y; simp only [mem_image, mem_sphereTwoEquator, mem_ofPred_eq]
    refine ⟨?_, fun hy ↦ ⟨eR.symm y, ?_, eR.apply_symm_apply y⟩⟩
    · rintro ⟨x, hx, rfl⟩
      have hinner : ⟪(x : EuclideanSpace ℝ (Fin 3)), b⟫_ℝ = (x : EuclideanSpace ℝ (Fin 3)) 2 := by
        simp [b]
      change ⟪R x.val, (v : EuclideanSpace ℝ (Fin 3))⟫_ℝ = 0
      rw [← hRb, R.inner_map_map, hinner, hx]
    · have hinner : ⟪(eR.symm y : EuclideanSpace ℝ (Fin 3)), b⟫_ℝ =
          (eR.symm y : EuclideanSpace ℝ (Fin 3)) 2 := by
        simp [b]
      rw [← hinner, ← R.inner_map_map, hRb]
      change ⟪R (R.symm y.val), (v : EuclideanSpace ℝ (Fin 3))⟫_ℝ = 0
      rwa [R.apply_symm_apply]
  exact ⟨eR.trans e₀, by
    change (e₀ ∘ eR) '' sphereTwoEquator = C
    rw [Set.image_comp, heR_eq, he₀]⟩

private lemma eq_empty_or_subset_of_isConnected_disjoint_equator
    {V H : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)}
    (hV_open : IsOpen V) (hclV : closure V ⊆ V ∪ sphereTwoEquator)
    (hH_conn : IsConnected H) (hH_disj : Disjoint H sphereTwoEquator) :
    V ∩ H = ∅ ∨ H ⊆ V := by
  have _ : ConnectedSpace H := isConnected_iff_connectedSpace.mp hH_conn
  let A : Set H := (Subtype.val : H → _) ⁻¹' V
  have hA_eq : A = (Subtype.val : H → _) ⁻¹' closure V :=
    subset_antisymm (Set.preimage_mono subset_closure) fun y hy ↦
      (hclV hy).resolve_right (Set.disjoint_left.mp hH_disj y.property)
  have hA_clopen : IsClopen A :=
    ⟨hA_eq ▸ isClosed_closure.preimage continuous_subtypeVal,
      hV_open.preimage continuous_subtypeVal⟩
  rcases isClopen_iff.mp hA_clopen with hA0 | hA1
  · exact Or.inl (eq_empty_iff_forall_notMem.mpr fun x ⟨hxV, hxH⟩ ↦ by
      have hmem : (⟨x, hxH⟩ : H) ∈ A := hxV; rw [hA0] at hmem; exact hmem)
  · exact Or.inr fun x hxH ↦ by
      have hmem : (⟨x, hxH⟩ : H) ∈ A := hA1 ▸ mem_univ _; exact hmem

/-- **Jordan--Schoenflies trichotomy and closure-nullhomotopy on `S²`**: if `C ⊆ S²` is homeomorphic
to `Circle` and `U ⊆ S²` is open with `Disjoint U C` and `frontier U ⊆ C`, then:
(a) either `U = ∅`, or `closure U ≃ₜ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1`, or
`U = Cᶜ` with `closure U = Set.univ`; and
(b) whenever `U.Nonempty`, the inclusion `U → closure U` is homotopic to a constant map. -/
theorem sphereTwo_open_nullhomotopic_in_closure_of_frontier_subset
    {C U : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)}
    (hC : Nonempty (Circle ≃ₜ C)) (hU : IsOpen U) (hUC : Disjoint U C) (hfr : frontier U ⊆ C) :
    (U = ∅ ∨
      Nonempty (closure U ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) ∨
      U = Cᶜ ∧ closure U = Set.univ) ∧
    (U.Nonempty →
      ∃ c : closure U,
        ContinuousMap.Homotopic (ContinuousMap.inclusion subset_closure)
          (ContinuousMap.const U c)) := by
  obtain ⟨Φ, hΦC⟩ := exists_sphereTwo_homeomorph_image_equator_eq hC
  have hpreC : Φ ⁻¹' C = sphereTwoEquator := by rw [← hΦC, Φ.preimage_image]
  set V : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := Φ ⁻¹' U
  have hU_eq : U = Φ '' V := (Φ.image_preimage U).symm
  have hV_open : IsOpen V := hU.preimage Φ.continuous
  have hV_sub : V ⊆ sphereTwoUpperHemisphere ∪ sphereTwoLowerHemisphere := by
    rw [← compl_sphereTwoEquator_eq_union]
    exact Disjoint.subset_compl_right (hpreC ▸ hUC.preimage Φ)
  have hclV : closure V ⊆ V ∪ sphereTwoEquator := fun x hx ↦ by
    by_cases hxV : x ∈ V
    · exact Or.inl hxV
    · right
      have hx_fr : Φ x ∈ frontier U := by
        rw [frontier, mem_sdiff, hU.interior_eq, hU_eq, ← Φ.image_closure]
        exact ⟨⟨x, hx, rfl⟩, fun ⟨y, hy, hyx⟩ ↦ hxV (Φ.injective hyx ▸ hy)⟩
      exact hpreC ▸ hfr hx_fr
  have htri : U = ∅ ∨
      Nonempty (closure U ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) ∨
      U = Cᶜ ∧ closure U = Set.univ := by
    have hdisj_pos : Disjoint sphereTwoUpperHemisphere sphereTwoEquator :=
      Set.disjoint_left.mpr fun _ (hx : 0 < _) (h0 : _ = 0) ↦ ne_of_gt hx h0
    have hdisj_neg : Disjoint sphereTwoLowerHemisphere sphereTwoEquator :=
      Set.disjoint_left.mpr fun _ (hx : _ < 0) (h0 : _ = 0) ↦ ne_of_lt hx h0
    rcases eq_empty_or_subset_of_isConnected_disjoint_equator hV_open hclV
        isConnected_sphereTwoUpperHemisphere hdisj_pos with h1 | h1 <;>
      rcases eq_empty_or_subset_of_isConnected_disjoint_equator hV_open hclV
        isConnected_sphereTwoLowerHemisphere hdisj_neg with h2 | h2
    · left
      have hV0 : V = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx ↦
        (hV_sub hx).elim (fun hp ↦ eq_empty_iff_forall_notMem.mp h1 x ⟨hx, hp⟩)
          (fun hn ↦ eq_empty_iff_forall_notMem.mp h2 x ⟨hx, hn⟩)
      rw [hU_eq, hV0, image_empty]
    · right; left
      have hV_eq : V = sphereTwoLowerHemisphere := subset_antisymm
        (fun x hx ↦ (hV_sub hx).resolve_left
          fun hp ↦ eq_empty_iff_forall_notMem.mp h1 x ⟨hx, hp⟩) h2
      have hclU : closure U = Φ '' closure sphereTwoLowerHemisphere := by
        rw [hU_eq, hV_eq, Homeomorph.image_closure]
      exact ⟨((Homeomorph.setCongr hclU).trans (Φ.image _).symm).trans
        sphereTwoClosedLowerHemisphereHomeomorph⟩
    · right; left
      have hV_eq : V = sphereTwoUpperHemisphere := subset_antisymm
        (fun x hx ↦ (hV_sub hx).resolve_right
          fun hn ↦ eq_empty_iff_forall_notMem.mp h2 x ⟨hx, hn⟩) h1
      have hclU : closure U = Φ '' closure sphereTwoUpperHemisphere := by
        rw [hU_eq, hV_eq, Homeomorph.image_closure]
      exact ⟨((Homeomorph.setCongr hclU).trans (Φ.image _).symm).trans
        sphereTwoClosedUpperHemisphereHomeomorph⟩
    · right; right
      have hV_eq : V = sphereTwoEquatorᶜ := by
        rw [compl_sphereTwoEquator_eq_union]; exact subset_antisymm hV_sub (union_subset h1 h2)
      have hclV_univ : closure V = Set.univ := by
        rw [hV_eq, compl_sphereTwoEquator_eq_union, closure_union,
          closure_sphereTwoUpperHemisphere_eq, closure_sphereTwoLowerHemisphere_eq]
        ext x; simp only [mem_union, mem_ofPred_eq, mem_univ, iff_true]
        exact le_total 0 ((x : EuclideanSpace ℝ (Fin 3)) 2)
      exact ⟨by rw [hU_eq, hV_eq, Φ.image_compl, hΦC],
        by rw [hU_eq, ← Homeomorph.image_closure, hclV_univ, Set.image_univ, Φ.surjective.range_eq]⟩
  refine ⟨htri, fun hUne ↦ ?_⟩
  rcases htri with rfl | hBall | ⟨_, hclU⟩
  · exact False.elim (Set.not_nonempty_empty hUne)
  · obtain ⟨eBall⟩ := hBall
    let _ := contractibleSpace_closedBall_finTwo
    let _ : ContractibleSpace (closure U) := eBall.contractibleSpace
    obtain ⟨c, hc⟩ := (id_nullhomotopic (closure U)).comp_left
      (ContinuousMap.inclusion subset_closure)
    exact ⟨c, by simpa using hc⟩
  · obtain ⟨eC⟩ := hC
    let q : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := (eC 1).val
    let g : C(U, {y : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 // y ≠ q}) :=
      ⟨fun x ↦ ⟨x.val, fun hx ↦ Set.disjoint_left.mp hUC x.property (hx ▸ (eC 1).property)⟩,
        Continuous.subtype_mk continuous_subtypeVal _⟩
    let j : C({y : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 // y ≠ q}, closure U) :=
      ⟨fun y ↦ ⟨y.val, hclU.symm ▸ mem_univ y.val⟩, Continuous.subtype_mk continuous_subtypeVal _⟩
    obtain ⟨c, hc⟩ := ((id_nullhomotopic
      {y : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 // y ≠ q}).comp_left g).comp_right j
    have hcomp : j.comp ((ContinuousMap.id _).comp g) = ContinuousMap.inclusion subset_closure :=
      ContinuousMap.ext fun _ ↦ rfl
    exact ⟨c, hcomp ▸ hc⟩

/-- Variant of `sphereTwo_open_nullhomotopic_in_closure_of_frontier_subset` phrased with
`Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ≃ₜ C`. -/
theorem sphereTwo_open_nullhomotopic_in_closure_of_frontier_subset_of_sphere
    {C U : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)}
    (hC : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ≃ₜ C))
    (hU : IsOpen U) (hUC : Disjoint U C) (hfr : frontier U ⊆ C) :
    (U = ∅ ∨
      Nonempty (closure U ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) ∨
      U = Cᶜ ∧ closure U = Set.univ) ∧
    (U.Nonempty →
      ∃ c : closure U,
        ContinuousMap.Homotopic (ContinuousMap.inclusion subset_closure)
          (ContinuousMap.const U c)) :=
  let ⟨eC⟩ := hC
  sphereTwo_open_nullhomotopic_in_closure_of_frontier_subset
    ⟨TauCeti.EuclideanSpace.sphereHomeomorphCircle.symm.trans eC⟩ hU hUC hfr

/-- **Transport of the Jordan--Schoenflies trichotomy and closure-nullhomotopy** along any
homeomorphism `e : M ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1`. -/
theorem open_nullhomotopic_in_closure_of_homeomorph_sphereTwo
    {M : Type*} [TopologicalSpace M]
    (e : M ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    {C U : Set M} (hC : Nonempty (Circle ≃ₜ C))
    (hU : IsOpen U) (hUC : Disjoint U C) (hfr : frontier U ⊆ C) :
    (U = ∅ ∨
      Nonempty (closure U ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) ∨
      U = Cᶜ ∧ closure U = Set.univ) ∧
    (U.Nonempty →
      ∃ c : closure U,
        ContinuousMap.Homotopic (ContinuousMap.inclusion subset_closure)
          (ContinuousMap.const U c)) := by
  obtain ⟨eC⟩ := hC
  have hfr' : frontier (e '' U) ⊆ e '' C := fun y hy ↦ by
    rw [frontier, mem_sdiff, ← e.image_closure, ← e.image_interior] at hy
    obtain ⟨⟨x, hxcl, rfl⟩, hxnot⟩ := hy
    exact ⟨x, hfr ⟨hxcl, fun hxi ↦ hxnot ⟨x, hxi, rfl⟩⟩, rfl⟩
  obtain ⟨htri', hnull'⟩ := sphereTwo_open_nullhomotopic_in_closure_of_frontier_subset
    ⟨eC.trans (e.image C)⟩ (e.isOpenMap U hU)
    (Set.disjoint_image_of_injective e.injective hUC) hfr'
  let eCl : closure U ≃ₜ closure (e '' U) :=
    (e.image (closure U)).trans (Homeomorph.setCongr (e.image_closure U))
  have htri : U = ∅ ∨
      Nonempty (closure U ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) ∨
      U = Cᶜ ∧ closure U = Set.univ := by
    rcases htri' with h0 | hBall | ⟨hcompl, huniv⟩
    · exact Or.inl (Set.image_eq_empty.mp h0)
    · obtain ⟨eBall⟩ := hBall
      exact Or.inr (Or.inl ⟨eCl.trans eBall⟩)
    · exact Or.inr (Or.inr
        ⟨by rw [← e.preimage_image U, hcompl, ← e.image_compl, e.preimage_image],
          by rw [← e.preimage_image (closure U), e.image_closure, huniv, Set.preimage_univ]⟩)
  refine ⟨htri, fun hUne ↦ ?_⟩
  obtain ⟨c', hc'⟩ := hnull' (hUne.image e)
  let eU : U ≃ₜ e '' U := e.image U
  have hpull := (ContinuousMap.Homotopic.refl eCl.symm.toContinuousMap).comp
    (hc'.comp (ContinuousMap.Homotopic.refl eU.toContinuousMap))
  have hleft : eCl.symm.toContinuousMap.comp
      ((ContinuousMap.inclusion subset_closure).comp eU.toContinuousMap) =
      ContinuousMap.inclusion subset_closure :=
    ContinuousMap.ext fun x ↦ Subtype.ext (e.symm_apply_apply x.val)
  have hright : eCl.symm.toContinuousMap.comp
      ((ContinuousMap.const (e '' U) c').comp eU.toContinuousMap) =
      ContinuousMap.const U (eCl.symm c') := ContinuousMap.ext fun _ ↦ rfl
  exact ⟨eCl.symm c', by rwa [hleft, hright] at hpull⟩

/-- Variant of `open_nullhomotopic_in_closure_of_homeomorph_sphereTwo` phrased with
`Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ≃ₜ C`. -/
theorem open_nullhomotopic_in_closure_of_homeomorph_sphereTwo_of_sphere
    {M : Type*} [TopologicalSpace M]
    (e : M ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    {C U : Set M} (hC : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ≃ₜ C))
    (hU : IsOpen U) (hUC : Disjoint U C) (hfr : frontier U ⊆ C) :
    (U = ∅ ∨
      Nonempty (closure U ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) ∨
      U = Cᶜ ∧ closure U = Set.univ) ∧
    (U.Nonempty →
      ∃ c : closure U,
        ContinuousMap.Homotopic (ContinuousMap.inclusion subset_closure)
          (ContinuousMap.const U c)) :=
  let ⟨eC⟩ := hC
  open_nullhomotopic_in_closure_of_homeomorph_sphereTwo e
    ⟨TauCeti.EuclideanSpace.sphereHomeomorphCircle.symm.trans eC⟩ hU hUC hfr

/-- **Jordan--Schoenflies trichotomy and closure-nullhomotopy on closed integral homology
`2`-spheres**. -/
theorem open_nullhomotopic_in_closure_of_isHomologySphere_two
    {S E : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E S]
    [IsHomologySphere ℤ 2 S] (hE : finrank ℝ E = 2)
    {C U : Set S} (hC : Nonempty (Circle ≃ₜ C))
    (hU : IsOpen U) (hUC : Disjoint U C) (hfr : frontier U ⊆ C) :
    (U = ∅ ∨
      Nonempty (closure U ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) ∨
      U = Cᶜ ∧ closure U = Set.univ) ∧
    (U.Nonempty →
      ∃ c : closure U,
        ContinuousMap.Homotopic (ContinuousMap.inclusion subset_closure)
          (ContinuousMap.const U c)) :=
  let ⟨e⟩ := homeomorph_sphere_two_of_isHomologySphere (S := S) hE
  open_nullhomotopic_in_closure_of_homeomorph_sphereTwo e hC hU hUC hfr

end JordanSchoenfliesNullhomotopy

/-! ### 4. `[Nontrivial]` Positive and Negative Non-Vacuity Witnesses -/

section NonVacuityWitnesses

private lemma northPole_mem_sphereTwo :
    (EuclideanSpace.single 2 (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) ∈
      sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by rw [mem_sphere_zero_iff_norm]; simp

/-- Positive `[Nontrivial]` witness for closed `2`-sphere recognition. -/
theorem exists_nontrivial_homologySphere_two_surface :
    ∃ (S E : Type) (_ : TopologicalSpace S) (_ : T2Space S) (_ : CompactSpace S)
      (_ : ConnectedSpace S) (_ : SimplyConnectedSpace S) (_ : Nontrivial S)
      (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E) (_ : FiniteDimensional ℝ E)
      (_ : ChartedSpace E S),
      finrank ℝ E = 2 ∧ IsHomologySphere ℤ 2 S ∧
      Nonempty (TauCeti.HomologicalOrientation S E 2) ∧ TauCeti.surfaceGenus S = 0 ∧
      Nonempty (S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  let S := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
  have _ : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  let np : S := ⟨EuclideanSpace.single 2 1, northPole_mem_sphereTwo⟩
  have hne : np ≠ -np := fun h ↦ by
    have h2 := congrArg (fun u : S ↦ (u : EuclideanSpace ℝ (Fin 3)) 2) h
    change (EuclideanSpace.single 2 (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) 2 =
      -(EuclideanSpace.single 2 (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) 2 at h2
    simp at h2; norm_num at h2
  have _ : Nontrivial S := ⟨np, -np, hne⟩
  have hE : finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
  exact ⟨S, EuclideanSpace ℝ (Fin 2), inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, hE,
    inferInstance, TauCeti.HomologicalOrientation.nonempty_of_simplyConnectedSpace hE,
    TauCeti.surfaceGenus_sphere_of_two_le (n := 2) le_rfl, ⟨Homeomorph.refl S⟩⟩

/-- Negative `[Nontrivial]` witness: `Circle × Circle` is neither homeomorphic to `S²`, nor an
integral homology `2`-sphere, nor simply connected, while `RealProjectiveSpace 2` has genus `0`
yet is neither homeomorphic to `S²` nor an integral homology `2`-sphere. -/
theorem not_sphereTwo_properties_torus_and_realProjectivePlane :
    Nontrivial (Circle × Circle) ∧ TauCeti.surfaceGenus (Circle × Circle) = 1 ∧
    IsEmpty (Circle × Circle ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧
    ¬ IsHomologySphere ℤ 2 (Circle × Circle) ∧ ¬ SimplyConnectedSpace (Circle × Circle) ∧
    TauCeti.surfaceGenus (TauCeti.RealProjectiveSpace 2) = 0 ∧
    IsEmpty (TauCeti.RealProjectiveSpace 2 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧
    ¬ IsHomologySphere ℤ 2 (TauCeti.RealProjectiveSpace 2) := by
  have _ : Nontrivial Circle := ⟨1, -1, (Circle.neg_ne_self 1).symm⟩
  have hemptyT : IsEmpty (Circle × Circle ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := ⟨fun e ↦ by
    have hgen := e.surfaceGenus_eq
    rw [TauCeti.surfaceGenus_circle_prod_circle,
      TauCeti.surfaceGenus_sphere_of_two_le (n := 2) le_rfl] at hgen; omega⟩
  have hnot_z : ¬ IsZero (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of (Circle × Circle))) := fun hz ↦ by
    have _ := ModuleCat.isZero_iff_subsingleton.mp hz
    have _ := (TopCat.ratTensorSingularHomologyEquiv
      (TopCat.of (Circle × Circle)) 1).symm.toEquiv.subsingleton
    have h0 : TauCeti.surfaceGenus (Circle × Circle) = 0 := by
      rw [TauCeti.surfaceGenus_def, finrank_zero_of_subsingleton, Nat.zero_div]
    rw [TauCeti.surfaceGenus_circle_prod_circle] at h0; omega
  have hnot_hsT : ¬ IsHomologySphere ℤ 2 (Circle × Circle) := fun ⟨h⟩ ↦ by
    obtain ⟨e₁⟩ := h 1
    have _ := ModuleCat.isZero_iff_subsingleton.mp
      (TauCeti.isZero_singularHomologyFunctor_topCatSphere_of_ne (ModuleCat.of ℤ ℤ)
        (n := 2) (q := 0) (by omega))
    have _ := e₁.toEquiv.subsingleton
    exact hnot_z (ModuleCat.isZero_iff_subsingleton.mpr inferInstance)
  have hnot_scT : ¬ SimplyConnectedSpace (Circle × Circle) := fun hsc ↦
    hnot_z (@isZero_singularHomology_one_of_simplyConnectedSpace _ _ hsc)
  have hemptyP : IsEmpty (TauCeti.RealProjectiveSpace 2 ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := ⟨fun e ↦ by
    have hχ := e.toHomotopyEquiv.eulerChar_eq
    have h1 : TauCeti.eulerChar (TauCeti.RealProjectiveSpace 2) = 1 :=
      TauCeti.RealProjectiveSpace.eulerChar_two
    have h2 : TauCeti.eulerChar (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) = 2 := by
      rw [TauCeti.eulerChar_sphere (n := 2) (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3))]
      norm_num
    omega⟩
  have hnot_hsP : ¬ IsHomologySphere ℤ 2 (TauCeti.RealProjectiveSpace 2) := fun ⟨h⟩ ↦ by
    obtain ⟨e₂⟩ := h 2
    let isoSph := CategoryTheory.Iso.trans
      ((TauCeti.reducedSingularHomologySuccIso (ModuleCat.of ℤ ℤ) 1).app
        (TopCat.sphere.{0} 2)).symm
      (TauCeti.reducedSingularHomologyTopCatSphereIso (ModuleCat.of ℤ ℤ) 2)
    have hrat := (TopCat.ratTensorSingularHomologyEquiv
      (TopCat.of (TauCeti.RealProjectiveSpace 2)) 2).symm.trans
      ((LinearEquiv.baseChange ℤ ℚ _ _ (e₂.trans isoSph.toLinearEquiv)).trans
        (TensorProduct.AlgebraTensorModule.rid ℤ ℚ ℚ))
    have hfin := hrat.finrank_eq
    rw [finrank_self, TauCeti.RealProjectiveSpace.finrank_singularHomology_of_two_ne_zero
      (two_ne_zero' ℚ) 2] at hfin
    norm_num at hfin
  exact ⟨inferInstance, TauCeti.surfaceGenus_circle_prod_circle, hemptyT, hnot_hsT, hnot_scT,
    TauCeti.surfaceGenus_realProjectiveSpace 2, hemptyP, hnot_hsP⟩

/-- Positive `[Nontrivial]` witnesses for Jordan--Schoenflies nullhomotopy in both nontrivial
regimes (`U = sphereTwoUpperHemisphere` and `U = sphereTwoEquatorᶜ`) and negative sharpness witness
(`U = Set.univ`, dropping `Disjoint U C`). -/
theorem exists_nontrivial_jordan_schoenflies_nullhomotopy_witnesses :
    Nonempty (Circle ≃ₜ sphereTwoEquator) ∧
    Nontrivial sphereTwoUpperHemisphere ∧
    (∃ c : closure sphereTwoUpperHemisphere,
      ContinuousMap.Homotopic (ContinuousMap.inclusion subset_closure)
        (ContinuousMap.const sphereTwoUpperHemisphere c)) ∧
    Nontrivial ↥(sphereTwoEquatorᶜ) ∧
    (∃ c : closure (sphereTwoEquatorᶜ),
      ContinuousMap.Homotopic (ContinuousMap.inclusion subset_closure)
        (ContinuousMap.const ↥(sphereTwoEquatorᶜ) c)) ∧
    ¬ ∃ c : closure (Set.univ : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)),
      ContinuousMap.Homotopic
        (ContinuousMap.inclusion (subset_closure :
          (Set.univ : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) ⊆ closure Set.univ))
        (ContinuousMap.const _ c) := by
  let np : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    ⟨EuclideanSpace.single 2 1, northPole_mem_sphereTwo⟩
  have hC : Nonempty (Circle ≃ₜ sphereTwoEquator) := by
    let eEq : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ≃ₜ sphereTwoEquator :=
      { toFun := fun y ↦ ⟨⟨WithLp.toLp 2 fun j : Fin 3 ↦
            if hj : j.val < 2 then (y : EuclideanSpace ℝ (Fin 2)) ⟨j.val, hj⟩ else 0, by
          rw [mem_sphere_zero_iff_norm]
          have hy : ‖(y : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 := by
            rw [mem_sphere_zero_iff_norm.mp y.property, one_pow]
          set v : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 fun j : Fin 3 ↦
            if hj : j.val < 2 then (y : EuclideanSpace ℝ (Fin 2)) ⟨j.val, hj⟩ else 0
          have hv : ‖v‖ ^ 2 = 1 := by
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
            have h0 : v 0 = (y : EuclideanSpace ℝ (Fin 2)) 0 := rfl
            have h1 : v 1 = (y : EuclideanSpace ℝ (Fin 2)) 1 := rfl
            have h2 : v 2 = 0 := rfl
            simp only [Real.norm_eq_abs, sq_abs, h0, h1, h2]
            rw [← plane_norm_sq_eq]; linarith
          nlinarith [norm_nonneg v]⟩, rfl⟩
        invFun := fun x ↦ ⟨WithLp.toLp 2 fun i : Fin 2 ↦
            (x.val : EuclideanSpace ℝ (Fin 3)) i.castSucc, by
          rw [mem_sphere_zero_iff_norm]
          have hx := sphereTwo_coord_sq_sum x.val
          have hx2 : (x.val : EuclideanSpace ℝ (Fin 3)) 2 = 0 := x.property
          set v : EuclideanSpace ℝ (Fin 2) :=
            WithLp.toLp 2 fun i : Fin 2 ↦ (x.val : EuclideanSpace ℝ (Fin 3)) i.castSucc
          have hv : ‖v‖ ^ 2 = 1 := by
            rw [plane_norm_sq_eq]
            change ((x.val : EuclideanSpace ℝ (Fin 3)) 0) ^ 2 +
              ((x.val : EuclideanSpace ℝ (Fin 3)) 1) ^ 2 = 1
            nlinarith
          nlinarith [norm_nonneg v]⟩
        left_inv := fun y ↦ by apply Subtype.ext; ext i; fin_cases i <;> rfl
        right_inv := fun x ↦ by
          apply Subtype.ext; apply Subtype.ext; ext j; fin_cases j
          · rfl
          · rfl
          · exact x.property.symm
        continuous_toFun := by
          refine Continuous.subtype_mk (Continuous.subtype_mk
            ((EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp (continuous_pi fun j ↦ ?_)) _) _
          fin_cases j
          · exact (PiLp.continuous_apply 2 _ 0).comp continuous_subtypeVal
          · exact (PiLp.continuous_apply 2 _ 1).comp continuous_subtypeVal
          · exact continuous_const
        continuous_invFun := by
          refine Continuous.subtype_mk
            ((EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i ↦ ?_)) _
          exact (continuous_sphereTwo_coord i.castSucc).comp continuous_subtypeVal }
    exact ⟨TauCeti.EuclideanSpace.sphereHomeomorphCircle.symm.trans eEq⟩
  let p₁ : sphereTwoUpperHemisphere := ⟨np, by simp [np]⟩
  let v₂ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2
    fun j ↦ if j = 0 then (3 / 5 : ℝ) else if j = 1 then 0 else (4 / 5 : ℝ)
  have hv₂_mem : v₂ ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
    rw [mem_sphere_zero_iff_norm]
    have hv : ‖v₂‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      have h0 : v₂ 0 = 3 / 5 := rfl
      have h1 : v₂ 1 = 0 := rfl
      have h2 : v₂ 2 = 4 / 5 := rfl
      simp only [Real.norm_eq_abs, sq_abs, h0, h1, h2]; norm_num
    nlinarith [norm_nonneg v₂]
  let p₂ : sphereTwoUpperHemisphere := ⟨⟨v₂, hv₂_mem⟩, show (0 : ℝ) < 4 / 5 by norm_num⟩
  have hp_ne : p₁ ≠ p₂ := fun h ↦ by
    have h0 := congrArg (fun u : sphereTwoUpperHemisphere ↦ (u.val : EuclideanSpace ℝ (Fin 3)) 0) h
    change (0 : ℝ) = 3 / 5 at h0; norm_num at h0
  have hfr_upper : frontier sphereTwoUpperHemisphere ⊆ sphereTwoEquator := fun x hx ↦ by
    rw [frontier, mem_sdiff, closure_sphereTwoUpperHemisphere_eq,
      isOpen_sphereTwoUpperHemisphere.interior_eq] at hx
    exact le_antisymm (not_lt.mp hx.2) hx.1
  have hnull_upper := (sphereTwo_open_nullhomotopic_in_closure_of_frontier_subset hC
    isOpen_sphereTwoUpperHemisphere
    (Set.disjoint_left.mpr fun _ (hx : 0 < _) (h0 : _ = 0) ↦ ne_of_gt hx h0) hfr_upper).2
    ⟨p₁.val, p₁.property⟩
  let q₁ : ↥(sphereTwoEquatorᶜ) := ⟨p₁.val, show (1 : ℝ) ≠ 0 by norm_num⟩
  let q₂ : ↥(sphereTwoEquatorᶜ) := ⟨-p₁.val, show -(1 : ℝ) ≠ 0 by norm_num⟩
  have hq_ne : q₁ ≠ q₂ := fun h ↦ by
    have h2 := congrArg (fun u : ↥(sphereTwoEquatorᶜ) ↦ (u.val : EuclideanSpace ℝ (Fin 3)) 2) h
    change (1 : ℝ) = -1 at h2; norm_num at h2
  have hfr_compl : frontier (sphereTwoEquatorᶜ) ⊆ sphereTwoEquator := by
    rw [frontier_compl]
    exact frontier_subset_iff_isClosed.mpr
      (isClosed_eq (continuous_sphereTwo_coord 2) continuous_const)
  have hnull_compl := (sphereTwo_open_nullhomotopic_in_closure_of_frontier_subset hC
    (isClosed_eq (continuous_sphereTwo_coord 2) continuous_const).isOpen_compl
    disjoint_compl_left hfr_compl).2 ⟨q₁.val, q₁.property⟩
  refine ⟨hC, ⟨p₁, p₂, hp_ne⟩, hnull_upper, ⟨q₁, q₂, hq_ne⟩, hnull_compl, ?_⟩
  rintro ⟨c, hc⟩
  let S := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
  let eU : S ≃ₜ (Set.univ : Set S) := (Homeomorph.Set.univ S).symm
  let eCl : closure (Set.univ : Set S) ≃ₜ S :=
    (Homeomorph.setCongr closure_univ).trans (Homeomorph.Set.univ S)
  have hid_hom := (ContinuousMap.Homotopic.refl eCl.toContinuousMap).comp
    (hc.comp (ContinuousMap.Homotopic.refl eU.toContinuousMap))
  have hid_eq : eCl.toContinuousMap.comp
      ((ContinuousMap.inclusion subset_closure).comp eU.toContinuousMap) =
      ContinuousMap.id S := ContinuousMap.ext fun _ ↦ rfl
  have hconst_eq : eCl.toContinuousMap.comp
      ((ContinuousMap.const _ c).comp eU.toContinuousMap) =
      ContinuousMap.const S (eCl c) := ContinuousMap.ext fun _ ↦ rfl
  rw [hid_eq, hconst_eq] at hid_hom
  have _ : ContractibleSpace S := (contractible_iff_id_nullhomotopic S).mpr ⟨eCl c, hid_hom⟩
  have hχ1 : TauCeti.eulerChar S = 1 := TauCeti.eulerChar_of_contractibleSpace
  have hχ2 : TauCeti.eulerChar S = 2 := by
    rw [TauCeti.eulerChar_sphere (n := 2) (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3))]
    norm_num
  omega

end NonVacuityWitnesses

end TopologicalSpace
