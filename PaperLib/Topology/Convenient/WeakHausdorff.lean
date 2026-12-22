module

public import PaperLib.Topology.Convenient.CartesianClosed
public import PaperLib.Topology.Separation.LocallyHausdorff
public import Mathlib.CategoryTheory.Monoidal.Closed.Ideal
public import Mathlib.Topology.Compactification.OnePoint.Basic

import Mathlib.Topology.Convenient.OpenClosed

/-!
# Weak Hausdorff Topological Spaces, $k$-Closed Diagonals, and `CGWHCat`

Following McCord and Strickland, this module develops **weak Hausdorff** spaces
(`UWeakHausdorffSpace.{u}`, `WeakHausdorffSpace`), $k$-closed subsets (`IsKClosed.{u}`), and
**compactly generated weak Hausdorff** spaces (`UCGWHSpace.{u}`, `CGWHSpace`, `CGWHCat.{u, w}`),
including the $k$-closed diagonal and quotient criteria, the universal weak-Hausdorff reflector,
exponential-ideal structure, symmetric Cartesian closedness of `CGWHCat`, and strict separation
witnesses on `OnePoint ℚ` and `LineWithTwoOrigins`.

## Main declarations

* `UWeakHausdorffSpace`, `WeakHausdorffSpace`, `uWeakHausdorffSpace_iff`, `weakHausdorffSpace_iff`,
  `IsKClosed`, `isKClosed_def`, `isKClosed_iff`, `IsClosed.isKClosed`, `isKClosed_iff_isClosed`,
  `IsKClosed.inter`, `IsKClosed.iInter`, `IsKClosed.sInter`, `IsKClosed.preimage`, `UCGWHSpace`,
  `CGWHSpace`, `uCGWHSpace_iff`, `cgwhSpace_iff`, `CGWHCat`, `CGWHCat.cgwhToCompactlyGenerated`,
  `CGWHCat.fullyFaithfulCgwhToCompactlyGenerated`, `CGWHCat.cgwhToTop`, `CGWHCat.isoOfHomeo`,
  `CGWHCat.homeoOfIso`, `CGWHCat.isoEquivHomeo`.
* `UWeakHausdorffSpace.instUWeakHausdorffSpaceOfT2Space`,
  `UWeakHausdorffSpace.instT1SpaceOfUWeakHausdorffSpace`,
  `UWeakHausdorffSpace.isClosed_range_of_continuous`,
  `UWeakHausdorffSpace.isClosedMap_rangeFactorization`,
  `UWeakHausdorffSpace.isQuotientMap_rangeFactorization`,
  `UWeakHausdorffSpace.compactSpace_range`, `UWeakHausdorffSpace.normalSpace_range`,
  `UWeakHausdorffSpace.t4Space_range`, `UWeakHausdorffSpace.t2Space_range`,
  `UWeakHausdorffSpace.mono`, `UWeakHausdorffSpace.of_continuous_injective`,
  `Topology.IsEmbedding.uWeakHausdorffSpace`, `Homeomorph.uWeakHausdorffSpace_iff`,
  `UWeakHausdorffSpace.instUWeakHausdorffSpaceSubtype`,
  `UWeakHausdorffSpace.instUWeakHausdorffSpacePi`,
  `UWeakHausdorffSpace.instUWeakHausdorffSpaceProd`,
  `UWeakHausdorffSpace.instUWeakHausdorffSpaceWithGeneratedByTopology`,
  `UCGWHSpace.instUCGWHSpaceWithGeneratedByTopology`,
  `UWeakHausdorffSpace.instUWeakHausdorffSpaceSum`,
  `UWeakHausdorffSpace.instUWeakHausdorffSpaceSigma`, `IsOpen.uCompactlyGeneratedSpace`,
  `IsClosed.uCompactlyGeneratedSpace`, `IsOpen.uCGWHSpace`, `IsClosed.uCGWHSpace`,
  `Topology.IsOpenEmbedding.uCGWHSpace`, `Topology.IsClosedEmbedding.uCGWHSpace`.
* `uWeakHausdorffSpace_withGeneratedByTopology_tfae`,
  `uWeakHausdorffSpace_withGeneratedByTopology_iff_isClosed_eq`,
  `uWeakHausdorffSpace_withGeneratedByTopology_iff_isKClosed_diagonal`,
  `isClosed_eq_forall_compHaus_iff_isKClosed_diagonal`,
  `uWeakHausdorffSpace_iff_isKClosed_diagonal`, `isKClosed_rel_of_uWeakHausdorffSpace_quotient`,
  `uWeakHausdorffSpace_quotient_of_isKClosed_rel`, `uWeakHausdorffSpace_quotient_iff_isKClosed_rel`,
  `weakHausdorffSetoid`, `isKClosed_weakHausdorffSetoid_rel`, `WeakHausdorffQuotient`,
  `WeakHausdorffQuotient.instUWeakHausdorffSpace`, `WeakHausdorffQuotient.instUCGWHSpace`,
  `WeakHausdorffQuotient.mk`, `WeakHausdorffQuotient.desc`,
  `UWeakHausdorffSpace.instUWeakHausdorffSpaceContinuousMapGeneratedBy`, `CGWHCat.toCGWH`,
  `CGWHCat.adj`, `CGWHCat.instReflectiveCgwhToCompactlyGenerated`, `CGWHCat.instHasLimits`,
  `CGWHCat.instHasColimits`, `CGWHCat.instExponentialIdealCgwhToCompactlyGenerated`,
  `CGWHCat.instCartesianMonoidalCategory`, `CGWHCat.instBraidedCategory`,
  `CGWHCat.instSymmetricCategory`, `CGWHCat.instMonoidalClosed`,
  `CGWHCat.instPreservesFiniteProductsReflector`, `CGWHCat.instPreservesFiniteProductsToCGWH`.
* `OnePoint.not_t2Space_rat`, `OnePoint.instSequentialSpaceOfPseudoMetrizableSpace`,
  `OnePoint.isClosed_of_isCompact`, `OnePoint.instUWeakHausdorffSpaceOfFirstCountableT2`,
  `OnePoint.instUCGWHSpaceRat`, `TopologicalSpace.LineWithTwoOrigins.not_uWeakHausdorffSpace`,
  `TopologicalSpace.LineWithTwoOrigins.not_weakHausdorffSpace`,
  `exists_nontrivial_cgwh_compact_not_t2`,
  `exists_nontrivial_cg_locallyHausdorff_not_weakHausdorff`.

## References

* Jeremy Brazas, *Constructing arcs from paths using Zorn's Lemma*, arXiv:2207.07242 (2022)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open CategoryTheory MonoidalCategory MonoidalClosed Limits Filter Set TopologicalSpace Topology
open scoped CartesianClosed OnePoint unitInterval

universe u v w

/-! ### 1. Weak Hausdorff Spaces, $k$-Closed Subsets, and the Category `CGWHCat` -/

/-- A space `Y` is *weak Hausdorff* relative to `CompHaus.{u}` if every `f : C(K, Y)` with
`K : CompHaus.{u}` has closed range in `Y`. -/
@[univ_out_params]
class UWeakHausdorffSpace (Y : Type v) [TopologicalSpace Y] : Prop where
  /-- Every continuous map from a `u`-small compact Hausdorff space into `Y` has closed range. -/
  isClosed_range : ∀ (K : CompHaus.{u}) (f : C(K, Y)), IsClosed (Set.range f)

/-- Same-universe specialization: `Y : Type u` is *weak Hausdorff* relative to `CompHaus.{u}`. -/
abbrev WeakHausdorffSpace (Y : Type u) [TopologicalSpace Y] : Prop := UWeakHausdorffSpace.{u} Y

/-- Unbundled characterization of `WeakHausdorffSpace Y` over compact Hausdorff spaces in `Type u`.
-/
theorem weakHausdorffSpace_iff {Y : Type u} [TopologicalSpace Y] :
    WeakHausdorffSpace Y ↔ ∀ (K : Type u) [TopologicalSpace K] [CompactSpace K] [T2Space K]
      (f : K → Y), Continuous f → IsClosed (Set.range f) :=
  ⟨fun h K _ _ _ f hf ↦ h.isClosed_range (CompHaus.of K) ⟨f, hf⟩,
   fun h ↦ ⟨fun K f ↦ h K f f.continuous⟩⟩

section WeakHausdorffDefs
variable {Y : Type v} [TopologicalSpace Y]

/-- Unfolding characterization of `UWeakHausdorffSpace.{u} Y` in terms of continuous maps from
`CompHaus.{u}`. -/
@[grind =]
theorem uWeakHausdorffSpace_iff :
    UWeakHausdorffSpace.{u} Y ↔ ∀ (K : CompHaus.{u}) (f : C(K, Y)), IsClosed (Set.range f) :=
  ⟨fun h ↦ h.isClosed_range, fun h ↦ ⟨h⟩⟩

/-- A subset `S ⊆ Y` is *$k$-closed* relative to `CompHaus.{u}` if its preimage in
`WithGeneratedByTopology (fun K : CompHaus.{u} ↦ K) Y` is closed. -/
def IsKClosed (S : Set Y) : Prop :=
  IsClosed (WithGeneratedByTopology.equiv (X := fun K : CompHaus.{u} ↦ K) ⁻¹' S)

/-- Definitional unfolding of `IsKClosed.{u}`. -/
theorem isKClosed_def (S : Set Y) :
    IsKClosed.{u} S =
      IsClosed (WithGeneratedByTopology.equiv (X := fun K : CompHaus.{u} ↦ K) ⁻¹' S) := rfl

/-- Characterization of `IsKClosed.{u} S` via closed preimages along all maps from `CompHaus.{u}`.
-/
@[grind =]
theorem isKClosed_iff {S : Set Y} :
    IsKClosed.{u} S ↔ ∀ (K : CompHaus.{u}) (f : C(K, Y)), IsClosed (f ⁻¹' S) := by
  rw [isKClosed_def, WithGeneratedByTopology.isClosed_iff]; rfl

/-- Every closed subset of `Y` is $k$-closed for every probe universe `u`. -/
theorem IsClosed.isKClosed {S : Set Y} (hS : IsClosed S) : IsKClosed.{u} S := by
  rw [isKClosed_def]; exact hS.preimage WithGeneratedByTopology.continuous_equiv

/-- On a `u`-compactly generated space `Y`, $k$-closed subsets coincide with closed subsets. -/
theorem isKClosed_iff_isClosed [UCompactlyGeneratedSpace.{u} Y] {S : Set Y} :
    IsKClosed.{u} S ↔ IsClosed S := by
  rw [isKClosed_iff]
  exact ⟨UCompactlyGeneratedSpace.isClosed, fun hS _ f ↦ hS.preimage f.continuous⟩

/-- The empty subset of `Y` is $k$-closed. -/
theorem IsKClosed.empty : IsKClosed.{u} (∅ : Set Y) := isClosed_empty.isKClosed

/-- The whole space `Set.univ : Set Y` is $k$-closed. -/
theorem IsKClosed.univ : IsKClosed.{u} (Set.univ : Set Y) := isClosed_univ.isKClosed

/-- Binary intersection of $k$-closed subsets is $k$-closed. -/
theorem IsKClosed.inter {S T : Set Y} (hS : IsKClosed.{u} S) (hT : IsKClosed.{u} T) :
    IsKClosed.{u} (S ∩ T) := by
  rw [isKClosed_def] at hS hT ⊢; rw [Set.preimage_inter]; exact IsClosed.inter hS hT

/-- Arbitrary indexed intersection of $k$-closed subsets is $k$-closed. -/
theorem IsKClosed.iInter {ι : Sort*} {S : ι → Set Y} (hS : ∀ i, IsKClosed.{u} (S i)) :
    IsKClosed.{u} (⋂ i, S i) := by
  rw [isKClosed_def, Set.preimage_iInter]; exact isClosed_iInter hS

/-- Arbitrary set-indexed intersection of $k$-closed subsets is $k$-closed. -/
theorem IsKClosed.sInter {𝒜 : Set (Set Y)} (h𝒜 : ∀ S ∈ 𝒜, IsKClosed.{u} S) :
    IsKClosed.{u} (⋂₀ 𝒜) := by
  rw [Set.sInter_eq_biInter]
  exact IsKClosed.iInter fun S ↦ IsKClosed.iInter fun hS ↦ h𝒜 S hS

/-- Preimages of $k$-closed subsets along continuous maps are $k$-closed. -/
theorem IsKClosed.preimage {Z : Type w} [TopologicalSpace Z] {S : Set Y} (hS : IsKClosed.{u} S)
    {g : Z → Y} (hg : Continuous g) : IsKClosed.{u} (g ⁻¹' S) := by
  rw [isKClosed_iff] at hS ⊢
  exact fun K f ↦ Set.preimage_comp.symm ▸ hS K ⟨g ∘ f, hg.comp f.continuous⟩

end WeakHausdorffDefs

/-- A space `Y` is *compactly generated weak Hausdorff* (`UCGWHSpace.{u} Y`) if it is both
`u`-compactly generated and `u`-weak Hausdorff. -/
@[univ_out_params]
class UCGWHSpace (Y : Type v) [TopologicalSpace Y] : Prop extends
    UCompactlyGeneratedSpace.{u} Y, UWeakHausdorffSpace.{u} Y

/-- Same-universe specialization of `UCGWHSpace`. -/
abbrev CGWHSpace (Y : Type u) [TopologicalSpace Y] : Prop := UCGWHSpace.{u} Y

namespace UCGWHSpace

/-- Synthesis of `UCGWHSpace.{u} Y` from `UCompactlyGeneratedSpace.{u}` and `UWeakHausdorffSpace`.
-/
instance instUCGWHSpaceOfCompactlyGeneratedOfWeakHausdorff {Y : Type v} [TopologicalSpace Y]
    [UCompactlyGeneratedSpace.{u} Y] [UWeakHausdorffSpace.{u} Y] : UCGWHSpace.{u} Y := ⟨⟩

end UCGWHSpace

/-- Equivalence decomposing `UCGWHSpace.{u} Y` into `UCompactlyGeneratedSpace.{u}` and
`UWeakHausdorffSpace.{u}`. -/
@[simp, grind =]
theorem uCGWHSpace_iff {Y : Type v} [TopologicalSpace Y] :
    UCGWHSpace.{u} Y ↔ UCompactlyGeneratedSpace.{u} Y ∧ UWeakHausdorffSpace.{u} Y :=
  ⟨fun h ↦ ⟨h.toUCompactlyGeneratedSpace, h.toUWeakHausdorffSpace⟩,
   fun h ↦ @UCGWHSpace.mk Y _ h.1 h.2⟩

/-- Unbundled characterization of `CGWHSpace Y` on `Y : Type u`. -/
theorem cgwhSpace_iff {Y : Type u} [TopologicalSpace Y] :
    CGWHSpace Y ↔ CompactlyGeneratedSpace Y ∧ WeakHausdorffSpace Y := uCGWHSpace_iff

namespace UWeakHausdorffSpace

/-- Every Hausdorff (`T2Space`) topological space is weak Hausdorff for every probe universe `u`. -/
instance (priority := 100) instUWeakHausdorffSpaceOfT2Space {Y : Type v} [TopologicalSpace Y]
    [T2Space Y] : UWeakHausdorffSpace.{u} Y where
  isClosed_range _ f := (isCompact_range f.continuous).isClosed

end UWeakHausdorffSpace
/-- `CGWHCat.{u, w}` is the bundled category of `w`-small `u`-compactly generated `u`-weak
Hausdorff spaces, modeled as a full subcategory of `CompactlyGenerated.{u, w}`. -/
structure CGWHCat where
  /-- The underlying `u`-compactly generated space of an object of `CGWHCat.{u, w}`. -/
  toCompactlyGenerated : CompactlyGenerated.{u, w}
  /-- The underlying topological space is `u`-weak Hausdorff. -/
  [is_weak_hausdorff : UWeakHausdorffSpace.{u} toCompactlyGenerated]

namespace CGWHCat

/-- Default inhabited witness `ULift (Fin 2)` in `CGWHCat.{u, w}`. -/
instance : Inhabited CGWHCat.{u, w} :=
  ⟨{ toCompactlyGenerated := CompactlyGenerated.of (ULift.{w} (Fin 2)) }⟩

/-- Coercion of an object of `CGWHCat.{u, w}` to its underlying carrier `Type w`. -/
instance : CoeSort CGWHCat.{u, w} (Type w) := ⟨fun X ↦ X.toCompactlyGenerated⟩

attribute [instance] is_weak_hausdorff
/-- Every object of `CGWHCat.{u, w}` is a `UCGWHSpace.{u}`. -/
instance (X : CGWHCat.{u, w}) : UCGWHSpace.{u} X := inferInstance

/-- Full subcategory structure on `CGWHCat.{u, w}` induced from `CompactlyGenerated.{u, w}`. -/
instance : Category.{w, w + 1} CGWHCat.{u, w} :=
  inferInstanceAs <| Category (InducedCategory _ toCompactlyGenerated)

/-- Concrete category structure on `CGWHCat.{u, w}` via continuous maps `C(·, ·)`. -/
instance : ConcreteCategory.{w} CGWHCat.{u, w} (C(·, ·)) :=
  inferInstanceAs <| ConcreteCategory (InducedCategory _ toCompactlyGenerated) _

/-- Bundle a `w`-small `u`-CGWH space `X` as an object of `CGWHCat.{u, w}`. -/
abbrev of (X : Type w) [TopologicalSpace X] [UCGWHSpace.{u} X] : CGWHCat.{u, w} where
  toCompactlyGenerated := CompactlyGenerated.of X
  is_weak_hausdorff := inferInstanceAs (UWeakHausdorffSpace.{u} X)

/-- View `f : C(X, Y)` between `u`-CGWH spaces as a morphism in `CGWHCat.{u, w}`. -/
abbrev ofHom {X Y : Type w} [TopologicalSpace X] [UCGWHSpace.{u} X] [TopologicalSpace Y]
    [UCGWHSpace.{u} Y] (f : C(X, Y)) : of.{u, w} X ⟶ of.{u, w} Y := ConcreteCategory.ofHom f

/-- The fully faithful inclusion functor `CGWHCat.{u, w} ⥤ CompactlyGenerated.{u, w}`. -/
@[simps!]
def cgwhToCompactlyGenerated : CGWHCat.{u, w} ⥤ CompactlyGenerated.{u, w} := inducedFunctor _

/-- Witness that `cgwhToCompactlyGenerated` is fully faithful. -/
def fullyFaithfulCgwhToCompactlyGenerated : cgwhToCompactlyGenerated.{u, w}.FullyFaithful :=
  fullyFaithfulInducedFunctor _

/-- `cgwhToCompactlyGenerated` is a full functor. -/
instance : cgwhToCompactlyGenerated.{u, w}.Full := fullyFaithfulCgwhToCompactlyGenerated.full

/-- `cgwhToCompactlyGenerated` is a faithful functor. -/
instance : cgwhToCompactlyGenerated.{u, w}.Faithful :=
  fullyFaithfulCgwhToCompactlyGenerated.faithful

/-- The fully faithful forgetful functor `CGWHCat.{u, w} ⥤ TopCat.{w}`. -/
@[simps!]
def cgwhToTop : CGWHCat.{u, w} ⥤ TopCat.{w} :=
  cgwhToCompactlyGenerated.{u, w} ⋙ CompactlyGenerated.compactlyGeneratedToTop.{u, w}

/-- Witness that `cgwhToTop` is fully faithful. -/
def fullyFaithfulCgwhToTop : cgwhToTop.{u, w}.FullyFaithful :=
  fullyFaithfulCgwhToCompactlyGenerated.comp CompactlyGenerated.fullyFaithfulCompactlyGeneratedToTop

/-- `cgwhToTop` is a full functor. -/
instance : cgwhToTop.{u, w}.Full := fullyFaithfulCgwhToTop.full

/-- `cgwhToTop` is a faithful functor. -/
instance : cgwhToTop.{u, w}.Faithful := fullyFaithfulCgwhToTop.faithful

/-- Construct an isomorphism in `CGWHCat.{u, w}` from a homeomorphism `X ≃ₜ Y`. -/
@[simps hom inv]
def isoOfHomeo {X Y : CGWHCat.{u, w}} (f : X ≃ₜ Y) : X ≅ Y where
  hom := ConcreteCategory.ofHom ⟨f, f.continuous⟩
  inv := ConcreteCategory.ofHom ⟨f.symm, f.symm.continuous⟩
  hom_inv_id := by ext x; exact f.symm_apply_apply x
  inv_hom_id := by ext x; exact f.apply_symm_apply x

/-- Extract a homeomorphism `X ≃ₜ Y` from an isomorphism `X ≅ Y` in `CGWHCat.{u, w}`. -/
@[simps!]
def homeoOfIso {X Y : CGWHCat.{u, w}} (f : X ≅ Y) : X ≃ₜ Y :=
  CompactlyGenerated.homeoOfIso (cgwhToCompactlyGenerated.mapIso f)

/-- Equivalence between categorical isomorphisms in `CGWHCat.{u, w}` and homeomorphisms. -/
@[simps]
def isoEquivHomeo {X Y : CGWHCat.{u, w}} : (X ≅ Y) ≃ (X ≃ₜ Y) where
  toFun := homeoOfIso
  invFun := isoOfHomeo
  left_inv _ := by ext; rfl
  right_inv _ := by ext; rfl

end CGWHCat

/-! ### 2. Separation Hierarchy, Compact Images, and Permanence Properties -/

namespace UWeakHausdorffSpace

/-- Every `u`-weak Hausdorff space is a $T_1$ topological space. -/
instance (priority := 100) instT1SpaceOfUWeakHausdorffSpace {Y : Type v} [TopologicalSpace Y]
    [UWeakHausdorffSpace.{u} Y] : T1Space Y where
  t1 y := by
    let c : C(CompHaus.of PUnit.{u + 1}, Y) := ContinuousMap.const _ y
    have hrange : Set.range c = {y} := Set.range_const
    exact hrange ▸ UWeakHausdorffSpace.isClosed_range (CompHaus.of PUnit.{u + 1}) c

end UWeakHausdorffSpace

/-- The range subspace `Set.range f` of continuous `f : K → Y` from compact `K` is compact. -/
theorem UWeakHausdorffSpace.compactSpace_range {K : Type*} {Y : Type*} [TopologicalSpace K]
    [CompactSpace K] [TopologicalSpace Y] {f : K → Y} (hf : Continuous f) :
    CompactSpace (Set.range f) :=
  isCompact_iff_compactSpace.mp (isCompact_range hf)

section CompactImages
variable {K : Type u} {Y : Type v} [TopologicalSpace K] [CompactSpace K] [T2Space K]
  [TopologicalSpace Y] [UWeakHausdorffSpace.{u} Y]
/-- Every continuous `f : K → Y` from compact Hausdorff `K : Type u` into `Y` has closed range. -/
theorem UWeakHausdorffSpace.isClosed_range_of_continuous {f : K → Y} (hf : Continuous f) :
    IsClosed (Set.range f) := UWeakHausdorffSpace.isClosed_range (CompHaus.of K) ⟨f, hf⟩

/-- `Set.rangeFactorization f : K → Set.range f` is a closed map when `K` is compact Hausdorff. -/
theorem UWeakHausdorffSpace.isClosedMap_rangeFactorization {f : K → Y} (hf : Continuous f) :
    IsClosedMap (Set.rangeFactorization f) := by
  intro F hF
  have : CompactSpace F := isCompact_iff_compactSpace.mp hF.isCompact
  have heq : Subtype.val ⁻¹' Set.range (f ∘ (Subtype.val : F → K)) =
      Set.rangeFactorization f '' F := by
    ext ⟨y, hy⟩
    simp only [Set.mem_preimage, Set.mem_range, Function.comp_apply, Set.mem_image, Subtype.ext_iff,
      subtypeVal_rangeFactorization, Subtype.exists, exists_prop]
  exact heq ▸ (UWeakHausdorffSpace.isClosed_range_of_continuous
    (hf.comp continuous_subtypeVal)).preimage continuous_subtypeVal

/-- `Set.rangeFactorization f` is a quotient map when `K : Type u` is compact Hausdorff. -/
theorem UWeakHausdorffSpace.isQuotientMap_rangeFactorization {f : K → Y} (hf : Continuous f) :
    IsQuotientMap (Set.rangeFactorization f) :=
  (UWeakHausdorffSpace.isClosedMap_rangeFactorization hf).isQuotientMap
    hf.rangeFactorization Set.rangeFactorization_surjective

/-- The image subspace `Set.range f` of compact Hausdorff `K` in `Y` is a normal space. -/
theorem UWeakHausdorffSpace.normalSpace_range {f : K → Y} (hf : Continuous f) :
    NormalSpace (Set.range f) where
  normal A₁ A₂ hA₁ hA₂ hdisj := by
    let f₀ : K → Set.range f := Set.rangeFactorization f
    have hf₀_closed : IsClosedMap f₀ := UWeakHausdorffSpace.isClosedMap_rangeFactorization hf
    obtain ⟨U₁, U₂, hU₁, hU₂, hsub₁, hsub₂, hUdisj⟩ :=
      normal_separation (hA₁.preimage hf.rangeFactorization)
        (hA₂.preimage hf.rangeFactorization) (hdisj.preimage f₀)
    refine ⟨(f₀ '' U₁ᶜ)ᶜ, (f₀ '' U₂ᶜ)ᶜ,
      (hf₀_closed _ hU₁.isClosed_compl).isOpen_compl,
      (hf₀_closed _ hU₂.isClosed_compl).isOpen_compl,
      by rintro _ hz ⟨x, hxU₁, rfl⟩; exact hxU₁ (hsub₁ hz),
      by rintro _ hz ⟨x, hxU₂, rfl⟩; exact hxU₂ (hsub₂ hz),
      Set.disjoint_left.mpr fun z hz₁ hz₂ ↦ ?_⟩
    obtain ⟨x, rfl⟩ := Set.rangeFactorization_surjective z
    exact Set.disjoint_left.mp hUdisj (by by_contra hx; exact hz₁ ⟨x, hx, rfl⟩)
      (by by_contra hx; exact hz₂ ⟨x, hx, rfl⟩)

/-- The image subspace `Set.range f` of compact Hausdorff `K` in `Y` is $T_4$ (`T4Space`). -/
theorem UWeakHausdorffSpace.t4Space_range {f : K → Y} (hf : Continuous f) :
    T4Space (Set.range f) :=
  let _ : NormalSpace (Set.range f) := UWeakHausdorffSpace.normalSpace_range hf; inferInstance

/-- The image subspace `Set.range f` of compact Hausdorff `K` in `Y` is Hausdorff (`T2Space`). -/
theorem UWeakHausdorffSpace.t2Space_range {f : K → Y} (hf : Continuous f) :
    T2Space (Set.range f) :=
  let _ : T4Space (Set.range f) := UWeakHausdorffSpace.t4Space_range hf; inferInstance

end CompactImages

section Permanence

/-- Weak Hausdorffness pulls back along any continuous injection `j : Z → Y` into `Y`. -/
theorem UWeakHausdorffSpace.of_continuous_injective {Y : Type v} {Z : Type w}
    [TopologicalSpace Y] [TopologicalSpace Z] [UWeakHausdorffSpace.{u} Y]
    {j : Z → Y} (hj_cont : Continuous j) (hj_inj : Function.Injective j) :
    UWeakHausdorffSpace.{u} Z where
  isClosed_range K f := by
    have hrange : Set.range f = j ⁻¹' Set.range (j ∘ f) := by ext; simp [hj_inj.eq_iff]
    exact hrange ▸ (UWeakHausdorffSpace.isClosed_range K
      ⟨j ∘ f, hj_cont.comp f.continuous⟩).preimage hj_cont

/-- Weak Hausdorffness is preserved under passing to a finer topology `t₁ ≤ t₂` on `Y`. -/
theorem UWeakHausdorffSpace.mono {Y : Type v} {t₁ t₂ : TopologicalSpace Y} (hle : t₁ ≤ t₂)
    (h₂ : @UWeakHausdorffSpace.{u} Y t₂) : @UWeakHausdorffSpace.{u} Y t₁ :=
  @UWeakHausdorffSpace.of_continuous_injective.{u, v, v} Y Y t₂ t₁ h₂ id
    (continuous_id_iff_le.mpr hle) Function.injective_id

namespace UWeakHausdorffSpace

/-- The compactly generated refinement of any `u`-weak Hausdorff space remains `u`-weak Hausdorff.
-/
instance instUWeakHausdorffSpaceWithGeneratedByTopology {Y : Type v} [TopologicalSpace Y]
    [hY : UWeakHausdorffSpace.{u} Y] :
    UWeakHausdorffSpace.{u} (WithGeneratedByTopology (fun K : CompHaus.{u} ↦ K) Y) :=
  UWeakHausdorffSpace.mono (TopologicalSpace.generatedBy_le (X := fun K : CompHaus.{u} ↦ K)) hY

end UWeakHausdorffSpace

namespace UCGWHSpace

/-- The compactly generated refinement of any `u`-weak Hausdorff space `Y` is `u`-CGWH. -/
instance instUCGWHSpaceWithGeneratedByTopology {Y : Type v} [TopologicalSpace Y]
    [UWeakHausdorffSpace.{u} Y] :
    UCGWHSpace.{u} (WithGeneratedByTopology (fun K : CompHaus.{u} ↦ K) Y) := inferInstance

end UCGWHSpace

/-- Weak Hausdorffness pulls back along any topological embedding `j : Z → Y`. -/
theorem Topology.IsEmbedding.uWeakHausdorffSpace {Y : Type v} {Z : Type w}
    [TopologicalSpace Y] [TopologicalSpace Z] [UWeakHausdorffSpace.{u} Y]
    {j : Z → Y} (hj : IsEmbedding j) : UWeakHausdorffSpace.{u} Z :=
  UWeakHausdorffSpace.of_continuous_injective hj.continuous hj.injective

namespace UWeakHausdorffSpace

/-- Every subspace `S : Set Y` of a `u`-weak Hausdorff space `Y` is `u`-weak Hausdorff. -/
instance instUWeakHausdorffSpaceSubtype {Y : Type v} [TopologicalSpace Y]
    [UWeakHausdorffSpace.{u} Y] (S : Set Y) : UWeakHausdorffSpace.{u} S :=
  IsEmbedding.subtypeVal.uWeakHausdorffSpace

end UWeakHausdorffSpace

/-- Homeomorphisms preserve and reflect `UWeakHausdorffSpace.{u}`. -/
theorem Homeomorph.uWeakHausdorffSpace_iff {Y : Type v} {Z : Type w}
    [TopologicalSpace Y] [TopologicalSpace Z] (e : Y ≃ₜ Z) :
    UWeakHausdorffSpace.{u} Y ↔ UWeakHausdorffSpace.{u} Z :=
  ⟨fun _ ↦ e.symm.isEmbedding.uWeakHausdorffSpace,
   fun _ ↦ e.isEmbedding.uWeakHausdorffSpace⟩

namespace UWeakHausdorffSpace

/-- Arbitrary indexed Tychonoff products `∀ a, Y a` of `u`-weak Hausdorff spaces are `u`-weak
Hausdorff. -/
instance instUWeakHausdorffSpacePi {α : Type w} {Y : α → Type v} [∀ a, TopologicalSpace (Y a)]
    [∀ a, UWeakHausdorffSpace.{u} (Y a)] : UWeakHausdorffSpace.{u} (∀ a, Y a) where
  isClosed_range K f := by
    let C : ∀ a, Set (Y a) := fun a ↦ Set.range (fun x ↦ f x a)
    have hBox_closed : IsClosed (Set.univ.pi C) := isClosed_set_pi fun a _ ↦
      UWeakHausdorffSpace.isClosed_range_of_continuous ((continuous_apply a).comp f.continuous)
    have _ : ∀ a, T2Space (C a) := fun a ↦
      UWeakHausdorffSpace.t2Space_range ((continuous_apply a).comp f.continuous)
    have _ : T2Space (Set.univ.pi C) := T2Space.of_injective_continuous
      (f := fun (z : Set.univ.pi C) a ↦ (⟨z.val a, z.property a (Set.mem_univ a)⟩ : C a))
      (fun _ _ hz ↦ Subtype.ext (funext fun a ↦ congrArg Subtype.val (congrFun hz a)))
      (continuous_pi fun a ↦ ((continuous_apply a).comp continuous_subtypeVal).subtype_mk _)
    let fBox : K → Set.univ.pi C := fun x ↦ ⟨f x, fun a _ ↦ ⟨x, rfl⟩⟩
    have himg : Set.range f = Subtype.val '' Set.range fBox := by ext; simp [fBox]
    exact himg ▸ hBox_closed.isClosedEmbedding_subtypeVal.isClosedMap _
      (isCompact_range (f.continuous.subtype_mk _)).isClosed

/-- Binary Tychonoff products `Y × Z` of `u`-weak Hausdorff spaces are `u`-weak Hausdorff, and
hence so is their $k$-product `WithGeneratedByTopology (fun K : CompHaus.{u} ↦ K) (Y × Z)`. -/
instance instUWeakHausdorffSpaceProd {Y : Type v} {Z : Type w}
    [TopologicalSpace Y] [TopologicalSpace Z] [UWeakHausdorffSpace.{u} Y]
    [UWeakHausdorffSpace.{u} Z] : UWeakHausdorffSpace.{u} (Y × Z) where
  isClosed_range K f := by
    let C₁ : Set Y := Set.range (Prod.fst ∘ f)
    let C₂ : Set Z := Set.range (Prod.snd ∘ f)
    have hC₁ : IsClosed C₁ :=
      UWeakHausdorffSpace.isClosed_range_of_continuous (continuous_fst.comp f.continuous)
    have hC₂ : IsClosed C₂ :=
      UWeakHausdorffSpace.isClosed_range_of_continuous (continuous_snd.comp f.continuous)
    have _ : T2Space C₁ := UWeakHausdorffSpace.t2Space_range (continuous_fst.comp f.continuous)
    have _ : T2Space C₂ := UWeakHausdorffSpace.t2Space_range (continuous_snd.comp f.continuous)
    have _ : T2Space (C₁ ×ˢ C₂) := (Homeomorph.Set.prod C₁ C₂).isEmbedding.t2Space
    let fBox : K → C₁ ×ˢ C₂ := fun x ↦ ⟨f x, ⟨⟨x, rfl⟩, ⟨x, rfl⟩⟩⟩
    have himg : Set.range f = Subtype.val '' Set.range fBox := by ext; simp [fBox]
    exact himg ▸ (hC₁.prod hC₂).isClosedEmbedding_subtypeVal.isClosedMap _
      (isCompact_range (f.continuous.subtype_mk _)).isClosed

end UWeakHausdorffSpace

private theorem isClosed_preimage_range_of_isClosedEmbedding {K : CompHaus.{u}} {A : Type v}
    {B : Type w} [TopologicalSpace A] [TopologicalSpace B] [UWeakHausdorffSpace.{u} A]
    {ι : A → B} (hι : IsClosedEmbedding ι) (f : C(K, B)) :
    IsClosed (ι ⁻¹' Set.range f) := by
  let K₀ : Set K := f ⁻¹' Set.range ι
  have _ : CompactSpace K₀ :=
    isCompact_iff_compactSpace.mp (hι.isClosed_range.preimage f.continuous).isCompact
  let g₀ : K₀ → Set.range ι := (Set.range ι).restrictPreimage f
  let e : A ≃ₜ Set.range ι := hι.toIsEmbedding.toHomeomorph
  have heq : Set.range (e.symm ∘ g₀) = ι ⁻¹' Set.range f := by
    ext a
    refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun ⟨x, hx⟩ ↦ ⟨⟨x, a, hx.symm⟩, ?_⟩⟩
    · subst hx; exact ⟨x.val, (congrArg Subtype.val (e.apply_symm_apply (g₀ x))).symm⟩
    · apply hι.injective
      change (e (e.symm (g₀ ⟨x, a, hx.symm⟩))).val = ι a
      rw [e.apply_symm_apply]; exact hx
  exact heq ▸ UWeakHausdorffSpace.isClosed_range_of_continuous
    (e.symm.continuous.comp f.continuous.restrictPreimage)

namespace UWeakHausdorffSpace

/-- Binary disjoint unions `Y ⊕ Z` of `u`-weak Hausdorff spaces are `u`-weak Hausdorff. -/
instance instUWeakHausdorffSpaceSum {Y : Type v} {Z : Type w}
    [TopologicalSpace Y] [TopologicalSpace Z] [UWeakHausdorffSpace.{u} Y]
    [UWeakHausdorffSpace.{u} Z] : UWeakHausdorffSpace.{u} (Y ⊕ Z) where
  isClosed_range _ f := isClosed_sum_iff.mpr
    ⟨isClosed_preimage_range_of_isClosedEmbedding .inl f,
     isClosed_preimage_range_of_isClosedEmbedding .inr f⟩

/-- Indexed disjoint unions `Σ a, Y a` of `u`-weak Hausdorff spaces are `u`-weak Hausdorff. -/
instance instUWeakHausdorffSpaceSigma {α : Type w} {Y : α → Type v}
    [∀ a, TopologicalSpace (Y a)] [∀ a, UWeakHausdorffSpace.{u} (Y a)] :
    UWeakHausdorffSpace.{u} (Σ a, Y a) where
  isClosed_range _ f := isClosed_sigma_iff.mpr fun _ ↦
    isClosed_preimage_range_of_isClosedEmbedding IsClosedEmbedding.sigmaMk f

end UWeakHausdorffSpace

namespace CompHaus

/-- Every open subset `U : Opens K` of `K : CompHaus.{u}` is generated by `CompHaus.{u}`. -/
instance instIsGeneratedByCompHausOpens (K : CompHaus.{u}) (U : Opens K) :
    IsGeneratedBy (fun L : CompHaus.{u} ↦ L) U := by
  have _ : LocallyCompactSpace U := U.isOpen.locallyCompactSpace; infer_instance

/-- Every closed subset `F : Closeds K` of `K : CompHaus.{u}` is generated by `CompHaus.{u}`. -/
instance instIsGeneratedByCompHausCloseds (K : CompHaus.{u}) (F : Closeds K) :
    IsGeneratedBy (fun L : CompHaus.{u} ↦ L) F := by
  have _ : CompactSpace F := isCompact_iff_compactSpace.mp F.isClosed.isCompact; infer_instance

end CompHaus
/-- Every open subset of a `u`-compactly generated space is `u`-compactly generated. -/
theorem IsOpen.uCompactlyGeneratedSpace {Y : Type v} [TopologicalSpace Y]
    [UCompactlyGeneratedSpace.{u} Y] {U : Set Y} (hU : IsOpen U) :
    UCompactlyGeneratedSpace.{u} U :=
  (Topology.isGeneratedBy_compHaus_iff U).mp (hU.isGeneratedBy (X := fun K : CompHaus.{u} ↦ K))

/-- Every closed subset of a `u`-compactly generated space is `u`-compactly generated. -/
theorem IsClosed.uCompactlyGeneratedSpace {Y : Type v} [TopologicalSpace Y]
    [UCompactlyGeneratedSpace.{u} Y] {F : Set Y} (hF : IsClosed F) :
    UCompactlyGeneratedSpace.{u} F :=
  (Topology.isGeneratedBy_compHaus_iff F).mp (hF.isGeneratedBy (X := fun K : CompHaus.{u} ↦ K))

/-- Every open subset of a `u`-CGWH space is `u`-CGWH. -/
theorem IsOpen.uCGWHSpace {Y : Type v} [TopologicalSpace Y] [UCGWHSpace.{u} Y] {U : Set Y}
    (hU : IsOpen U) : UCGWHSpace.{u} U :=
  let _ : UCompactlyGeneratedSpace.{u} U := hU.uCompactlyGeneratedSpace; inferInstance

/-- Every closed subset of a `u`-CGWH space is `u`-CGWH. -/
theorem IsClosed.uCGWHSpace {Y : Type v} [TopologicalSpace Y] [UCGWHSpace.{u} Y] {F : Set Y}
    (hF : IsClosed F) : UCGWHSpace.{u} F :=
  let _ : UCompactlyGeneratedSpace.{u} F := hF.uCompactlyGeneratedSpace; inferInstance

/-- The domain of any open embedding into a `u`-CGWH space is `u`-CGWH. -/
theorem Topology.IsOpenEmbedding.uCGWHSpace {Y : Type v} {Z : Type w}
    [TopologicalSpace Y] [TopologicalSpace Z] [UCGWHSpace.{u} Y] {f : Z → Y}
    (hf : IsOpenEmbedding f) : UCGWHSpace.{u} Z :=
  let _ : UCompactlyGeneratedSpace.{u} Z :=
    (Topology.isGeneratedBy_compHaus_iff Z).mp (hf.isGeneratedBy (X := fun K : CompHaus.{u} ↦ K))
  let _ : UWeakHausdorffSpace.{u} Z := hf.isEmbedding.uWeakHausdorffSpace
  inferInstance

/-- The domain of any closed embedding into a `u`-CGWH space is `u`-CGWH. -/
theorem Topology.IsClosedEmbedding.uCGWHSpace {Y : Type v} {Z : Type w}
    [TopologicalSpace Y] [TopologicalSpace Z] [UCGWHSpace.{u} Y] {f : Z → Y}
    (hf : IsClosedEmbedding f) : UCGWHSpace.{u} Z :=
  let _ : UCompactlyGeneratedSpace.{u} Z :=
    (Topology.isGeneratedBy_compHaus_iff Z).mp (hf.isGeneratedBy (X := fun K : CompHaus.{u} ↦ K))
  let _ : UWeakHausdorffSpace.{u} Z := hf.isEmbedding.uWeakHausdorffSpace
  inferInstance

end Permanence

/-! ### 3. McCord--Strickland $k$-Closed Diagonal Criterion and Universal Weak-Hausdorff Quotient -/

section DiagonalAndQuotient

/-- **McCord--Strickland $k$-closed diagonal theorem**: for any topological space `Y`, the
following three conditions are equivalent:
1. `WithGeneratedByTopology (fun K : CompHaus.{u} ↦ K) Y` is `u`-weak Hausdorff;
2. for every `K : CompHaus.{u}` and `f, g : C(K, Y)`, `{x : K | f x = g x}` is closed in `K`;
3. `Set.diagonal Y` is $k$-closed in `Y × Y` (`IsKClosed.{u} (Set.diagonal Y)`). -/
theorem uWeakHausdorffSpace_withGeneratedByTopology_tfae (Y : Type v) [TopologicalSpace Y] :
    List.TFAE
      [UWeakHausdorffSpace.{u} (WithGeneratedByTopology (fun K : CompHaus.{u} ↦ K) Y),
       ∀ (K : CompHaus.{u}) (f g : C(K, Y)), IsClosed {x : K | f x = g x},
       IsKClosed.{u} (Set.diagonal Y)] := by
  tfae_have 2 ↔ 3 := by
    rw [isKClosed_iff]
    exact ⟨fun h K φ ↦ h K (ContinuousMap.fst.comp φ) (ContinuousMap.snd.comp φ),
      fun h K f g ↦ h K (f.prodMk g)⟩
  tfae_have 1 → 2 := by
    intro hwh K f g
    let f' := f.toGeneratedBy (fun L : CompHaus.{u} ↦ L)
    let g' := g.toGeneratedBy (fun L : CompHaus.{u} ↦ L)
    let fg : K ⊕ K → WithGeneratedByTopology (fun L : CompHaus.{u} ↦ L) Y := Sum.elim f' g'
    have _ : T2Space (Set.range fg) :=
      UWeakHausdorffSpace.t2Space_range (f'.continuous.sumElim g'.continuous)
    let f₀ : K → Set.range fg := fun x ↦ ⟨f' x, Sum.inl x, rfl⟩
    let g₀ : K → Set.range fg := fun x ↦ ⟨g' x, Sum.inr x, rfl⟩
    have heq : {x : K | f x = g x} = {x : K | f₀ x = g₀ x} := by ext; simp [f₀, g₀, f', g']
    exact heq ▸ isClosed_eq (f'.continuous.subtype_mk _) (g'.continuous.subtype_mk _)
  tfae_have 2 → 1 := by
    intro heq
    rw [uWeakHausdorffSpace_iff]
    intro K f
    rw [WithGeneratedByTopology.isClosed_iff]
    intro L g
    let fY : C(K, Y) := (WithGeneratedByTopology.counit (fun M : CompHaus.{u} ↦ M) Y).comp f
    let E : Set (K × L) := {p : K × L | fY p.1 = g p.2}
    have hE_comp : IsCompact E :=
      (heq (CompHaus.of (K × L)) (fY.comp ContinuousMap.fst) (g.comp ContinuousMap.snd)).isCompact
    have himg : Prod.snd '' E = g ⁻¹' WithGeneratedByTopology.equiv.symm ⁻¹' Set.range f := by
      ext z
      refine ⟨fun ⟨⟨x, z'⟩, hE, hzz⟩ ↦ ?_, fun ⟨x, hx⟩ ↦ ⟨(x, z), ?_, rfl⟩⟩
      · subst hzz
        have hEq : WithGeneratedByTopology.equiv (f x) = g z' := by simpa [E, fY] using hE
        exact ⟨x, WithGeneratedByTopology.equiv.injective (by simpa using hEq)⟩
      · change (WithGeneratedByTopology.counit (fun M : CompHaus.{u} ↦ M) Y) (f x) = g z
        rw [WithGeneratedByTopology.counit_apply, hx]
        exact WithGeneratedByTopology.equiv.apply_symm_apply (g z)
    exact himg ▸ (hE_comp.image continuous_snd).isClosed
  tfae_finish

/-- Equivalence `(a) ↔ (b)` of the McCord--Strickland diagonal theorem for any space `Y`. -/
theorem uWeakHausdorffSpace_withGeneratedByTopology_iff_isClosed_eq {Y : Type v}
    [TopologicalSpace Y] :
    UWeakHausdorffSpace.{u} (WithGeneratedByTopology (fun K : CompHaus.{u} ↦ K) Y) ↔
      ∀ (K : CompHaus.{u}) (f g : C(K, Y)), IsClosed {x : K | f x = g x} :=
  (uWeakHausdorffSpace_withGeneratedByTopology_tfae Y).out 1 2

/-- Equivalence `(a) ↔ (c)` of the McCord--Strickland diagonal theorem for any space `Y`. -/
theorem uWeakHausdorffSpace_withGeneratedByTopology_iff_isKClosed_diagonal {Y : Type v}
    [TopologicalSpace Y] :
    UWeakHausdorffSpace.{u} (WithGeneratedByTopology (fun K : CompHaus.{u} ↦ K) Y) ↔
      IsKClosed.{u} (Set.diagonal Y) :=
  (uWeakHausdorffSpace_withGeneratedByTopology_tfae Y).out 1 3

/-- Equivalence `(b) ↔ (c)` between closed probe equalizers and $k$-closed `Set.diagonal Y`. -/
theorem isClosed_eq_forall_compHaus_iff_isKClosed_diagonal {Y : Type v} [TopologicalSpace Y] :
    (∀ (K : CompHaus.{u}) (f g : C(K, Y)), IsClosed {x : K | f x = g x}) ↔
      IsKClosed.{u} (Set.diagonal Y) :=
  (uWeakHausdorffSpace_withGeneratedByTopology_tfae Y).out 2 3

/-- On a `u`-compactly generated space `Y`, `Y` is `u`-weak Hausdorff iff `Set.diagonal Y` is
$k$-closed in `Y × Y`. -/
theorem uWeakHausdorffSpace_iff_isKClosed_diagonal {Y : Type v} [TopologicalSpace Y]
    [UCompactlyGeneratedSpace.{u} Y] :
    UWeakHausdorffSpace.{u} Y ↔ IsKClosed.{u} (Set.diagonal Y) := by
  let e := IsGeneratedBy.homeomorph (X := fun K : CompHaus.{u} ↦ K) (Y := Y)
  rw [← e.uWeakHausdorffSpace_iff,
    uWeakHausdorffSpace_withGeneratedByTopology_iff_isKClosed_diagonal]

/-- Forward direction of the $k$-closed quotient criterion: whenever `s : Setoid Y` has `u`-weak
Hausdorff quotient `Quotient s`, `{p : Y × Y | s.r p.1 p.2}` is $k$-closed in `Y × Y`. -/
theorem isKClosed_rel_of_uWeakHausdorffSpace_quotient {Y : Type v} [TopologicalSpace Y]
    (s : Setoid Y) [UWeakHausdorffSpace.{u} (Quotient s)] :
    IsKClosed.{u} {p : Y × Y | s.r p.1 p.2} := by
  have hdiag : IsKClosed.{u} (Set.diagonal (Quotient s)) :=
    uWeakHausdorffSpace_withGeneratedByTopology_iff_isKClosed_diagonal.mp inferInstance
  let q : C(Y, Quotient s) := ⟨Quotient.mk s, continuous_quotient_mk'⟩
  let q₂ : C(Y × Y, Quotient s × Quotient s) :=
    (q.comp ContinuousMap.fst).prodMk (q.comp ContinuousMap.snd)
  have hpre : {p : Y × Y | s.r p.1 p.2} = q₂ ⁻¹' Set.diagonal (Quotient s) := by
    ext ⟨y₁, y₂⟩; simp [q₂, q, Set.diagonal, Quotient.eq]
  exact hpre ▸ hdiag.preimage q₂.continuous

/-- Backward direction of the $k$-closed quotient criterion: on a `u`-compactly generated space
`Y`, if `{p : Y × Y | s.r p.1 p.2}` is $k$-closed in `Y × Y`, then `Quotient s` is `u`-weak
Hausdorff. -/
theorem uWeakHausdorffSpace_quotient_of_isKClosed_rel {Y : Type v} [TopologicalSpace Y]
    [UCompactlyGeneratedSpace.{u} Y] (s : Setoid Y)
    (hs : IsKClosed.{u} {p : Y × Y | s.r p.1 p.2}) :
    UWeakHausdorffSpace.{u} (Quotient s) := by
  rw [uWeakHausdorffSpace_iff_isKClosed_diagonal.{u}]
  have hquot : IsQuotientMap
      (WithGeneratedByTopology.prodMap (fun K : CompHaus.{u} ↦ K)
        (Quotient.mk s) (Quotient.mk s) continuous_quotient_mk' continuous_quotient_mk') :=
    (isQuotientMap_quotient_mk' (s := s)).withGeneratedByTopology_prodMap
      (X := fun K : CompHaus.{u} ↦ K) (isQuotientMap_quotient_mk' (s := s))
  rw [isKClosed_def] at hs ⊢
  rw [← hquot.isClosed_preimage]
  have hpre : (WithGeneratedByTopology.prodMap (fun K : CompHaus.{u} ↦ K)
        (Quotient.mk s) (Quotient.mk s) continuous_quotient_mk' continuous_quotient_mk') ⁻¹'
      ((WithGeneratedByTopology.equiv (X := fun K : CompHaus.{u} ↦ K)) ⁻¹'
        Set.diagonal (Quotient s)) =
      (WithGeneratedByTopology.equiv (X := fun K : CompHaus.{u} ↦ K)) ⁻¹'
        {p : Y × Y | s.r p.1 p.2} := by ext; simp [Set.diagonal, Quotient.eq]
  rwa [hpre]

/-- **$k$-closed equivalence-relation quotient criterion**: for a `u`-compactly generated space `Y`
and `s : Setoid Y`, `Quotient s` is `u`-weak Hausdorff iff `{p : Y × Y | s.r p.1 p.2}` is
$k$-closed in `Y × Y`. -/
theorem uWeakHausdorffSpace_quotient_iff_isKClosed_rel {Y : Type v} [TopologicalSpace Y]
    [UCompactlyGeneratedSpace.{u} Y] (s : Setoid Y) :
    UWeakHausdorffSpace.{u} (Quotient s) ↔ IsKClosed.{u} {p : Y × Y | s.r p.1 p.2} :=
  ⟨fun _ ↦ isKClosed_rel_of_uWeakHausdorffSpace_quotient s,
   uWeakHausdorffSpace_quotient_of_isKClosed_rel s⟩

/-- The universal weak-Hausdorff equivalence relation $R_{\mathrm{wh}}(Z)$ on `Z`, defined as the
infimum of all `Setoid Z` whose quotient `Quotient s` is `u`-weak Hausdorff. -/
@[instance_reducible]
def weakHausdorffSetoid (Z : Type v) [TopologicalSpace Z] : Setoid Z :=
  sInf {s : Setoid Z | UWeakHausdorffSpace.{u} (Quotient s)}

/-- Definitional unfolding of `weakHausdorffSetoid.{u}`. -/
theorem weakHausdorffSetoid_def (Z : Type v) [TopologicalSpace Z] :
    weakHausdorffSetoid.{u} Z = sInf {s : Setoid Z | UWeakHausdorffSpace.{u} (Quotient s)} := rfl

/-- Two points are equivalent under `weakHausdorffSetoid.{u} Z` iff they are identified by every
setoid on `Z` whose quotient is `u`-weak Hausdorff. -/
@[grind =]
theorem weakHausdorffSetoid_rel_iff {Z : Type v} [TopologicalSpace Z] {x y : Z} :
    (weakHausdorffSetoid.{u} Z).r x y ↔
      ∀ s : Setoid Z, UWeakHausdorffSpace.{u} (Quotient s) → s.r x y := by
  change (sInf {s : Setoid Z | UWeakHausdorffSpace.{u} (Quotient s)}) x y ↔ _
  rw [Setoid.sInf_iff]; simp only [Set.mem_ofPred_eq]

/-- The universal weak-Hausdorff quotient $Z / R_{\mathrm{wh}}(Z)$ relative to `CompHaus.{u}`. -/
def WeakHausdorffQuotient (Z : Type v) [TopologicalSpace Z] : Type v :=
  Quotient (weakHausdorffSetoid.{u} Z)

namespace WeakHausdorffQuotient

/-- Quotient topology on `WeakHausdorffQuotient.{u} Z`. -/
instance instTopologicalSpace (Z : Type v) [TopologicalSpace Z] :
    TopologicalSpace (WeakHausdorffQuotient.{u} Z) :=
  inferInstanceAs <| TopologicalSpace (Quotient (weakHausdorffSetoid.{u} Z))

end WeakHausdorffQuotient

/-- For any topological space `Z`, the universal weak-Hausdorff equivalence relation
`weakHausdorffSetoid.{u} Z` is $k$-closed in `Z × Z`. -/
theorem isKClosed_weakHausdorffSetoid_rel {Z : Type v} [TopologicalSpace Z] :
    IsKClosed.{u} {p : Z × Z | (weakHausdorffSetoid.{u} Z).r p.1 p.2} := by
  have heq : {p : Z × Z | (weakHausdorffSetoid.{u} Z).r p.1 p.2} =
      ⋂ s : {s : Setoid Z // UWeakHausdorffSpace.{u} (Quotient s)},
        {p : Z × Z | s.val.r p.1 p.2} := by ext ⟨_, _⟩; simp [weakHausdorffSetoid_rel_iff]
  exact heq ▸ IsKClosed.iInter fun s ↦
    @isKClosed_rel_of_uWeakHausdorffSpace_quotient.{u} Z _ s.val s.property

namespace WeakHausdorffQuotient

/-- `WeakHausdorffQuotient.{u} Z` is `u`-compactly generated when `Z` is `u`-compactly generated. -/
instance instUCompactlyGeneratedSpace (Z : Type v) [TopologicalSpace Z]
    [UCompactlyGeneratedSpace.{u} Z] :
    UCompactlyGeneratedSpace.{u} (WeakHausdorffQuotient.{u} Z) :=
  inferInstanceAs <| UCompactlyGeneratedSpace.{u} (Quotient (weakHausdorffSetoid.{u} Z))

/-- `WeakHausdorffQuotient.{u} Z` is `u`-weak Hausdorff when `Z` is `u`-compactly generated. -/
instance instUWeakHausdorffSpace (Z : Type v) [TopologicalSpace Z]
    [UCompactlyGeneratedSpace.{u} Z] :
    UWeakHausdorffSpace.{u} (WeakHausdorffQuotient.{u} Z) :=
  uWeakHausdorffSpace_quotient_of_isKClosed_rel (weakHausdorffSetoid.{u} Z)
    isKClosed_weakHausdorffSetoid_rel

/-- `WeakHausdorffQuotient.{u} Z` is `u`-CGWH when `Z` is `u`-compactly generated. -/
instance instUCGWHSpace (Z : Type v) [TopologicalSpace Z]
    [UCompactlyGeneratedSpace.{u} Z] :
    UCGWHSpace.{u} (WeakHausdorffQuotient.{u} Z) := inferInstance

/-- Canonical quotient map $\eta_Z : C(Z, Z / R_{\mathrm{wh}}(Z))$. -/
def mk {Z : Type v} [TopologicalSpace Z] : C(Z, WeakHausdorffQuotient.{u} Z) :=
  ⟨Quotient.mk (weakHausdorffSetoid.{u} Z), continuous_quotient_mk'⟩

/-- Definitional unfolding of `WeakHausdorffQuotient.mk`. -/
theorem mk_def {Z : Type v} [TopologicalSpace Z] :
    (mk : C(Z, WeakHausdorffQuotient.{u} Z)) =
      ⟨Quotient.mk (weakHausdorffSetoid.{u} Z), continuous_quotient_mk'⟩ := rfl

/-- Pointwise evaluation of `WeakHausdorffQuotient.mk`. -/
theorem mk_apply {Z : Type v} [TopologicalSpace Z] (z : Z) :
    (mk : C(Z, WeakHausdorffQuotient.{u} Z)) z = Quotient.mk (weakHausdorffSetoid.{u} Z) z := rfl

/-- `WeakHausdorffQuotient.mk` is surjective. -/
theorem mk_surjective {Z : Type v} [TopologicalSpace Z] :
    Function.Surjective (mk : C(Z, WeakHausdorffQuotient.{u} Z)) := Quotient.mk_surjective

/-- `WeakHausdorffQuotient.mk` is a quotient map. -/
theorem isQuotientMap_mk {Z : Type v} [TopologicalSpace Z] :
    IsQuotientMap (mk : C(Z, WeakHausdorffQuotient.{u} Z)) := isQuotientMap_quotient_mk'

/-- Two points have the same image under `WeakHausdorffQuotient.mk` iff every `u`-weak Hausdorff
quotient of `Z` identifies them. -/
@[grind =]
theorem mk_eq_mk_iff {Z : Type v} [TopologicalSpace Z] {x y : Z} :
    (mk : C(Z, WeakHausdorffQuotient.{u} Z)) x = mk y ↔
      ∀ s : Setoid Z, UWeakHausdorffSpace.{u} (Quotient s) → s.r x y := by
  change Quotient.mk (weakHausdorffSetoid.{u} Z) x =
      Quotient.mk (weakHausdorffSetoid.{u} Z) y ↔ _
  rw [Quotient.eq, weakHausdorffSetoid_rel_iff]

/-- Every `φ : C(Z, W)` into `u`-weak Hausdorff `W` respects `weakHausdorffSetoid.{u} Z`. -/
theorem map_eq_of_rel {Z : Type v} {W : Type w} [TopologicalSpace Z]
    [TopologicalSpace W] [UWeakHausdorffSpace.{u} W] (φ : C(Z, W)) {x y : Z}
    (hxy : (weakHausdorffSetoid.{u} Z).r x y) : φ x = φ y := by
  let kerSetoid : Setoid Z := Setoid.ker φ
  have hker_wh : UWeakHausdorffSpace.{u} (Quotient kerSetoid) :=
    UWeakHausdorffSpace.of_continuous_injective (φ.continuous.quotient_lift fun _ _ h ↦ h)
      fun a b hab ↦ by
        induction a using Quotient.inductionOn with | _ a =>
        induction b using Quotient.inductionOn with | _ b =>
        exact Quotient.sound hab
  exact weakHausdorffSetoid_rel_iff.mp hxy kerSetoid hker_wh

/-- Universal factorization of any `φ : C(Z, W)` into `u`-weak Hausdorff `W` through
`WeakHausdorffQuotient.{u} Z`. -/
def desc {Z : Type v} {W : Type w} [TopologicalSpace Z] [TopologicalSpace W]
    [UWeakHausdorffSpace.{u} W] (φ : C(Z, W)) : C(WeakHausdorffQuotient.{u} Z, W) where
  toFun := Quotient.lift φ fun _ _ hxy ↦ map_eq_of_rel.{u} φ hxy
  continuous_toFun := φ.continuous.quotient_lift _

/-- Definitional unfolding of `WeakHausdorffQuotient.desc`. -/
theorem desc_def {Z : Type v} {W : Type w} [TopologicalSpace Z] [TopologicalSpace W]
    [UWeakHausdorffSpace.{u} W] (φ : C(Z, W)) :
    desc.{u} φ =
      ⟨Quotient.lift φ fun _ _ hxy ↦ map_eq_of_rel.{u} φ hxy,
       φ.continuous.quotient_lift _⟩ := rfl

/-- Evaluation of `WeakHausdorffQuotient.desc φ` on a quotient class `mk z`. -/
@[simp, grind =]
theorem desc_mk {Z : Type v} {W : Type w} [TopologicalSpace Z] [TopologicalSpace W]
    [UWeakHausdorffSpace.{u} W] (φ : C(Z, W)) (z : Z) : desc.{u} φ (mk z) = φ z := rfl

/-- Composition of `WeakHausdorffQuotient.desc φ` with `WeakHausdorffQuotient.mk` recovers `φ`. -/
@[simp]
theorem desc_comp_mk {Z : Type v} {W : Type w} [TopologicalSpace Z] [TopologicalSpace W]
    [UWeakHausdorffSpace.{u} W] (φ : C(Z, W)) : (desc.{u} φ).comp mk = φ := by ext; rfl

/-- Uniqueness of continuous factorizations through `WeakHausdorffQuotient.mk`. -/
theorem hom_ext {Z : Type v} {W : Type w} [TopologicalSpace Z] [TopologicalSpace W]
    {g₁ g₂ : C(WeakHausdorffQuotient.{u} Z, W)} (h : g₁.comp mk = g₂.comp mk) :
    g₁ = g₂ := by
  ext q; induction q using Quotient.inductionOn with | _ z => exact DFunLike.congr_fun h z

end WeakHausdorffQuotient

namespace UWeakHausdorffSpace

/-- `ContinuousMapGeneratedBy (fun K : CompHaus.{u} ↦ K) A B` is `u`-weak Hausdorff whenever `B`
is `u`-weak Hausdorff, so its $k$-refinement is `u`-CGWH. -/
instance instUWeakHausdorffSpaceContinuousMapGeneratedBy {A : Type v} {B : Type w}
    [TopologicalSpace A] [TopologicalSpace B] [UWeakHausdorffSpace.{u} B] :
    UWeakHausdorffSpace.{u} (ContinuousMapGeneratedBy (fun K : CompHaus.{u} ↦ K) A B) := by
  let evMap : ContinuousMapGeneratedBy (fun K : CompHaus.{u} ↦ K) A B → A → B :=
    fun h a ↦ h a
  have hev_cont : Continuous evMap := continuous_pi fun a ↦ by
    let P : CompHaus.{u} := CompHaus.of PUnit.{u + 1}
    let ca : C(P, A) := ContinuousMap.const P a
    exact (continuous_eval_const PUnit.unit).comp
      (ContinuousMapGeneratedBy.continuous_precomp (X := fun K : CompHaus.{u} ↦ K) (i := P) ca)
  exact UWeakHausdorffSpace.of_continuous_injective hev_cont
    fun _ _ h ↦ DFunLike.ext _ _ (congrFun h)

end UWeakHausdorffSpace

end DiagonalAndQuotient

namespace CGWHCat

/-- Universal weak-Hausdorff reflector `CompactlyGenerated.{u, w} ⥤ CGWHCat.{u, w}` sending `Z` to
`WeakHausdorffQuotient.{u} Z`. -/
@[simps obj]
def toCGWH : CompactlyGenerated.{u, w} ⥤ CGWHCat.{u, w} where
  obj Z := CGWHCat.of (WeakHausdorffQuotient.{u} Z)
  map f := CGWHCat.ofHom (WeakHausdorffQuotient.desc.{u}
    (WeakHausdorffQuotient.mk.comp f.hom.hom))
  map_id _ := ConcreteCategory.ext (WeakHausdorffQuotient.hom_ext (by ext; rfl))
  map_comp _ _ := ConcreteCategory.ext (WeakHausdorffQuotient.hom_ext (by ext; rfl))

/-- Definitional unfolding of `CGWHCat.toCGWH`. -/
theorem toCGWH_def :
    toCGWH.{u, w} =
      { obj := fun Z ↦ CGWHCat.of (WeakHausdorffQuotient.{u} Z)
        map := fun f ↦ CGWHCat.ofHom (WeakHausdorffQuotient.desc.{u}
          (WeakHausdorffQuotient.mk.comp f.hom.hom))
        map_id := fun _ ↦ ConcreteCategory.ext (WeakHausdorffQuotient.hom_ext (by ext; rfl))
        map_comp := fun _ _ ↦
          ConcreteCategory.ext (WeakHausdorffQuotient.hom_ext (by ext; rfl)) } := rfl

/-- Action of `CGWHCat.toCGWH.map f` on a quotient class `WeakHausdorffQuotient.mk z`. -/
@[simp, grind =]
theorem toCGWH_map_mk {Z₁ Z₂ : CompactlyGenerated.{u, w}} (f : Z₁ ⟶ Z₂) (z : Z₁) :
    (toCGWH.{u, w}.map f) (WeakHausdorffQuotient.mk z) = WeakHausdorffQuotient.mk (f z) := rfl

/-- Reflective adjunction `toCGWH.{u, w} ⊣ cgwhToCompactlyGenerated.{u, w}`. -/
def adj : toCGWH.{u, w} ⊣ cgwhToCompactlyGenerated.{u, w} :=
  Adjunction.mkOfHomEquiv
    { homEquiv Z W :=
        { toFun g := ConcreteCategory.ofHom (g.hom.hom.hom.comp WeakHausdorffQuotient.mk)
          invFun φ := ConcreteCategory.ofHom (WeakHausdorffQuotient.desc.{u} (W := W) φ.hom.hom)
          left_inv _ := ConcreteCategory.ext (WeakHausdorffQuotient.hom_ext (by ext; rfl))
          right_inv _ := ConcreteCategory.ext (by ext; rfl) }
      homEquiv_naturality_left_symm _ _ :=
        ConcreteCategory.ext (WeakHausdorffQuotient.hom_ext (by ext; rfl))
      homEquiv_naturality_right _ _ := ConcreteCategory.ext (by ext; rfl) }

/-- `CGWHCat.{u, w}` is a reflective full subcategory of `CompactlyGenerated.{u, w}`. -/
instance instReflectiveCgwhToCompactlyGenerated : Reflective cgwhToCompactlyGenerated.{u, w} where
  L := toCGWH.{u, w}
  adj := adj.{u, w}

/-- `CGWHCat.{u, w}` has all small limits, computed directly in `CompactlyGenerated.{u, w}`. -/
instance instHasLimits : HasLimits CGWHCat.{u, w} :=
  hasLimits_of_reflective cgwhToCompactlyGenerated.{u, w}

/-- `CGWHCat.{u, w}` has all small colimits, formed by applying the reflector to colimits in
`CompactlyGenerated.{u, w}`. -/
instance instHasColimits : HasColimits CGWHCat.{u, w} :=
  hasColimits_of_reflective cgwhToCompactlyGenerated.{u, w}

/-- `CGWHCat.{u, w}` is an exponential ideal in `CompactlyGenerated.{u, w}`: for any
`A : CompactlyGenerated.{u, w}` and `B : CGWHCat.{u, w}`, `A ⟹ cgwhToCompactlyGenerated.obj B` is
`u`-weak Hausdorff. -/
instance instExponentialIdealCgwhToCompactlyGenerated :
    ExponentialIdeal cgwhToCompactlyGenerated.{u, w} := by
  refine ExponentialIdeal.mk' cgwhToCompactlyGenerated.{u, w} fun B A ↦ ?_
  let E : CompactlyGenerated.{u, w} := A ⟹ cgwhToCompactlyGenerated.{u, w}.obj B
  have hwh : UWeakHausdorffSpace.{u} E := by
    change UWeakHausdorffSpace.{u}
      (WithGeneratedByTopology (fun K : CompHaus.{u} ↦ K)
        (ContinuousMapGeneratedBy (fun K : CompHaus.{u} ↦ K) A B))
    infer_instance
  exact ⟨{ toCompactlyGenerated := E, is_weak_hausdorff := hwh }, ⟨Iso.refl E⟩⟩

/-- Chosen finite products (`CartesianMonoidalCategory`) on `CGWHCat.{u, w}`. -/
noncomputable instance instCartesianMonoidalCategory :
    CartesianMonoidalCategory CGWHCat.{u, w} :=
  CartesianMonoidalCategory.ofReflective cgwhToCompactlyGenerated.{u, w}

/-- Braided monoidal structure on `CGWHCat.{u, w}`. -/
noncomputable instance instBraidedCategory : BraidedCategory CGWHCat.{u, w} :=
  .ofCartesianMonoidalCategory

/-- Symmetric Cartesian monoidal structure on `CGWHCat.{u, w}`. -/
noncomputable instance instSymmetricCategory : SymmetricCategory CGWHCat.{u, w} :=
  CartesianMonoidalCategory.toSymmetricCategory

/-- **McCord--Steenrod--Strickland theorem**: `CGWHCat.{u, w}` is Cartesian closed
(`MonoidalClosed`). -/
noncomputable instance instMonoidalClosed : MonoidalClosed CGWHCat.{u, w} :=
  cartesianClosedOfReflective cgwhToCompactlyGenerated.{u, w}

/-- The reflector `reflector cgwhToCompactlyGenerated` preserves finite $k$-products. -/
instance instPreservesFiniteProductsReflector :
    PreservesFiniteProducts (reflector cgwhToCompactlyGenerated.{u, w}) :=
  PreservesFiniteProducts.of_exponentialIdeal cgwhToCompactlyGenerated.{u, w}

/-- The universal weak-Hausdorff reflector `CGWHCat.toCGWH` preserves finite $k$-products. -/
instance instPreservesFiniteProductsToCGWH : PreservesFiniteProducts toCGWH.{u, w} :=
  inferInstanceAs <| PreservesFiniteProducts (reflector cgwhToCompactlyGenerated.{u, w})

end CGWHCat

/-! ### 4. Strictness of the Weak Hausdorff Separation Hierarchy -/

namespace OnePoint

/-- The Alexandroff one-point compactification `OnePoint ℚ` of `ℚ` is nontrivial. -/
instance instNontrivialRat : Nontrivial (OnePoint ℚ) :=
  ⟨⟨(0 : ℚ), ∞, OnePoint.coe_ne_infty 0⟩⟩

/-- `OnePoint ℚ` is not Hausdorff (`¬ T2Space`): separating `(0 : ℚ)` from `∞` produces a
compact neighborhood of `0` in `ℚ`, contradicting `PaperLib.Rat.not_locallyCompactSpace`. -/
theorem not_t2Space_rat : ¬ T2Space (OnePoint ℚ) := by
  intro _
  obtain ⟨U, V, hUo, hVo, h0U, hinfV, hdisj⟩ := t2_separation (OnePoint.coe_ne_infty (0 : ℚ))
  have hKc : IsCompact (((↑) : ℚ → OnePoint ℚ) ⁻¹' V)ᶜ :=
    ((OnePoint.isOpen_iff_of_mem hinfV).mp hVo).2
  have h0_nhds : (((↑) : ℚ → OnePoint ℚ) ⁻¹' V)ᶜ ∈ 𝓝 (0 : ℚ) :=
    Filter.mem_of_superset ((hUo.preimage OnePoint.continuous_coe).mem_nhds h0U)
      fun _ hxU hxV ↦ Set.disjoint_left.mp hdisj hxU hxV
  have _ : WeaklyLocallyCompactSpace ℚ := ⟨fun q ↦ by
    refine ⟨(Homeomorph.addLeft q) '' (((↑) : ℚ → OnePoint ℚ) ⁻¹' V)ᶜ,
      hKc.image (Homeomorph.addLeft q).continuous, ?_⟩
    have hmap : Filter.map (Homeomorph.addLeft q) (𝓝 (0 : ℚ)) = 𝓝 q := by simp
    exact hmap ▸ Filter.image_mem_map h0_nhds⟩
  exact PaperLib.Rat.not_locallyCompactSpace inferInstance

/-- For any pseudometrizable space `X` (in particular `ℚ`), `OnePoint X` is sequential, and hence
`u`-compactly generated for every universe `u`. -/
instance instSequentialSpaceOfPseudoMetrizableSpace {X : Type*} [TopologicalSpace X]
    [PseudoMetrizableSpace X] : SequentialSpace (OnePoint X) := by
  refine ⟨fun S hS ↦ ?_⟩
  have hS₀_closed : IsClosed (((↑) : X → OnePoint X) ⁻¹' S) :=
    (hS.preimage OnePoint.continuous_coe.seqContinuous).isClosed
  by_cases hinf : (∞ : OnePoint X) ∈ S
  · exact (OnePoint.isClosed_iff_of_mem hinf).mpr hS₀_closed
  · rw [OnePoint.isClosed_iff_of_notMem hinf]
    refine ⟨hS₀_closed, isCompact_iff_isSeqCompact.mpr ?_⟩
    by_contra hnot_seq
    have hex : ∃ q : ℕ → X, (∀ n, q n ∈ ((↑) : X → OnePoint X) ⁻¹' S) ∧
        ∀ a ∈ ((↑) : X → OnePoint X) ⁻¹' S, ∀ (φ : ℕ → ℕ),
          StrictMono φ → ¬ Tendsto (q ∘ φ) atTop (𝓝 a) := by
      simpa [IsSeqCompact] using hnot_seq
    obtain ⟨q, hqS₀, hno_sub⟩ := hex
    have htend : Tendsto (fun n ↦ (q n : OnePoint X)) atTop (𝓝 ∞) := by
      refine OnePoint.tendsto_coe_infty.comp (hasBasis_coclosedCompact.tendsto_right_iff.mpr ?_)
      rintro K ⟨_, hK_comp⟩
      by_contra hnot_ev
      rw [Filter.not_eventually] at hnot_ev
      obtain ⟨ψ, hψ_mono, hψK⟩ :=
        extraction_of_frequently_atTop (hnot_ev.mono fun _ hn ↦ not_not.mp hn)
      obtain ⟨a, _, χ, hχ_mono, hlim⟩ := hK_comp.isSeqCompact hψK
      exact hno_sub a
        (hS₀_closed.mem_of_tendsto hlim (Eventually.of_forall fun n ↦ hqS₀ (ψ (χ n))))
        (ψ ∘ χ) (hψ_mono.comp hχ_mono) hlim
    exact hinf (hS hqS₀ htend)

/-- In `OnePoint X` for any first-countable Hausdorff space `X` (e.g. `ℚ`), every compact subset
`C ⊆ OnePoint X` is closed. -/
theorem isClosed_of_isCompact {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    [T2Space X] {C : Set (OnePoint X)} (hC : IsCompact C) : IsClosed C := by
  by_cases hinf : (∞ : OnePoint X) ∈ C
  · rw [OnePoint.isClosed_iff_of_mem hinf]
    refine isClosed_of_closure_subset fun q hq ↦ ?_
    obtain ⟨r, hr_mem, hr_lim⟩ := mem_closure_iff_seq_limit.mp hq
    let M : Set X := insert q (Set.range r)
    have hM_comp : IsCompact M := hr_lim.isCompact_insert_range
    let CM : Set (OnePoint X) := C ∩ ((↑) : X → OnePoint X) '' M
    have hCM_comp : IsCompact CM :=
      hC.inter_right (OnePoint.isClosed_image_coe.mpr ⟨hM_comp.isClosed, hM_comp⟩)
    have hCM_pre_closed : IsClosed (((↑) : X → OnePoint X) ⁻¹' CM) :=
      (OnePoint.isOpenEmbedding_coe.isInducing.isCompact_preimage' hCM_comp
        (Set.inter_subset_right.trans (Set.image_subset_range _ _))).isClosed
    exact (hCM_pre_closed.mem_of_tendsto hr_lim
      (Eventually.of_forall fun n ↦ ⟨hr_mem n, r n, Or.inr ⟨n, rfl⟩, rfl⟩)).1
  · rw [OnePoint.isClosed_iff_of_notMem hinf]
    have hpre_comp : IsCompact (((↑) : X → OnePoint X) ⁻¹' C) := by
      refine OnePoint.isOpenEmbedding_coe.isInducing.isCompact_preimage' hC fun z hz ↦ ?_
      by_contra hznot
      exact hinf ((OnePoint.notMem_range_coe_iff.mp hznot) ▸ hz)
    exact ⟨hpre_comp.isClosed, hpre_comp⟩

/-- For any first-countable Hausdorff space `X`, `OnePoint X` is `u`-weak Hausdorff. -/
instance instUWeakHausdorffSpaceOfFirstCountableT2 {X : Type*} [TopologicalSpace X]
    [FirstCountableTopology X] [T2Space X] : UWeakHausdorffSpace.{u} (OnePoint X) where
  isClosed_range _ f := OnePoint.isClosed_of_isCompact (isCompact_range f.continuous)

/-- `OnePoint ℚ` is `u`-CGWH (`UCGWHSpace.{u} (OnePoint ℚ)`) for every probe universe `u`. -/
instance instUCGWHSpaceRat : UCGWHSpace.{u} (OnePoint ℚ) := inferInstance

end OnePoint

namespace TopologicalSpace.LineWithTwoOrigins

/-- `LineWithTwoOrigins` is `u`-compactly generated for every probe universe `u`. -/
instance instUCompactlyGeneratedSpace : UCompactlyGeneratedSpace.{u} LineWithTwoOrigins :=
  inferInstanceAs <| UCompactlyGeneratedSpace.{u} (Quotient lineWithTwoOriginsSetoid)

/-- The image of `unitInterval` in `LineWithTwoOrigins` under `chart false` is not closed. -/
theorem not_isClosed_range_chart_false_unitInterval :
    ¬ IsClosed (Set.range fun x : unitInterval ↦ chart false (x : ℝ)) := by
  intro hcl
  have hnot_mem : origin true ∉ Set.range fun x : unitInterval ↦ chart false (x : ℝ) := by
    rintro ⟨x, hx⟩
    have hx' : chart false (x : ℝ) = origin true := hx
    have hx₀ : (x : ℝ) = 0 := by simpa using congrArg proj hx'
    rw [hx₀, chart_zero] at hx'
    exact origin_false_ne_origin_true hx'
  have hmem_cl : origin true ∈
      closure (Set.range fun x : unitInterval ↦ chart false (x : ℝ)) := by
    rw [mem_closure_iff]
    intro U hUo ho₁
    have h0 : (0 : ℝ) ∈ chart true ⁻¹' U := by rw [Set.mem_preimage, chart_zero]; exact ho₁
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (hUo.preimage (continuous_chart true)) 0 h0
    let t : ℝ := min (ε / 2) (1 / 2)
    have ht_pos : 0 < t := lt_min (half_pos hε) (by norm_num)
    have ht_le_one : t ≤ 1 := (min_le_right _ _).trans (by norm_num)
    have ht_mem_ball : t ∈ Metric.ball (0 : ℝ) ε := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht_pos]
      exact (min_le_left _ _).trans_lt (half_lt_self hε)
    have heq : chart false t = chart true t := chart_eq_of_ne_zero ht_pos.ne' false true
    exact ⟨chart false t, heq ▸ hball ht_mem_ball, ⟨⟨t, ht_pos.le, ht_le_one⟩, rfl⟩⟩
  exact hnot_mem (hcl.closure_eq ▸ hmem_cl)

/-- `LineWithTwoOrigins` is not `u`-weak Hausdorff for any universe `u`. -/
theorem not_uWeakHausdorffSpace : ¬ UWeakHausdorffSpace.{u} LineWithTwoOrigins := by
  intro _
  let K : CompHaus.{u} := CompHaus.of (ULift.{u} unitInterval)
  let f : C(K, LineWithTwoOrigins) :=
    ⟨fun x ↦ chart false (x.down : ℝ),
     (continuous_chart false).comp (continuous_subtypeVal.comp continuous_uliftDown)⟩
  have hrange : Set.range f = Set.range fun x : unitInterval ↦ chart false (x : ℝ) := by
    ext z
    exact ⟨fun ⟨y, hy⟩ ↦ ⟨y.down, hy⟩, fun ⟨x, hx⟩ ↦ ⟨ULift.up x, hx⟩⟩
  exact not_isClosed_range_chart_false_unitInterval
    (hrange ▸ UWeakHausdorffSpace.isClosed_range K f)

/-- `LineWithTwoOrigins` is not weak Hausdorff (`¬ WeakHausdorffSpace`). -/
theorem not_weakHausdorffSpace : ¬ WeakHausdorffSpace LineWithTwoOrigins :=
  not_uWeakHausdorffSpace.{0}

end TopologicalSpace.LineWithTwoOrigins

/-- **Strictness between `CGWH` and compactly generated `T₂`**: `OnePoint ℚ` is a nontrivial
compact, sequential, compactly generated weak Hausdorff space whose compact subsets are all closed,
yet which is not Hausdorff (`¬ T2Space`). -/
theorem exists_nontrivial_cgwh_compact_not_t2 :
    ∃ (X : Type) (t : TopologicalSpace X),
      Nontrivial X ∧ @CompactSpace X t ∧ @SequentialSpace X t ∧ @CGWHSpace X t ∧
        (∀ C : Set X, @IsCompact X t C → @IsClosed X t C) ∧ ¬ @T2Space X t :=
  ⟨OnePoint ℚ, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
   fun _ hC ↦ OnePoint.isClosed_of_isCompact hC, OnePoint.not_t2Space_rat⟩

/-- **Strictness between locally Hausdorff compactly generated `T₁` and `CGWH`**:
`LineWithTwoOrigins` is a nontrivial compactly generated, locally Hausdorff, $T_1$ topological
space that is not weak Hausdorff (`¬ WeakHausdorffSpace`). -/
theorem exists_nontrivial_cg_locallyHausdorff_not_weakHausdorff :
    ∃ (X : Type) (t : TopologicalSpace X),
      Nontrivial X ∧ @CompactlyGeneratedSpace X t ∧ @IsLocallyHausdorff X t ∧
        @T1Space X t ∧ ¬ @WeakHausdorffSpace X t :=
  ⟨TopologicalSpace.LineWithTwoOrigins, inferInstance, inferInstance, inferInstance,
   inferInstance, inferInstance, TopologicalSpace.LineWithTwoOrigins.not_weakHausdorffSpace⟩
