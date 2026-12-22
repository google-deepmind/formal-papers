module

public import TauCeti.Topology.CategoryTheory.ActionGroupoid.Basic
public import TauCeti.Topology.CategoryTheory.Comma
public import TauCeti.Topology.CategoryTheory.ComposableArrows
public import TauCeti.Topology.CategoryTheory.Elements.Basic
public import TauCeti.Topology.CategoryTheory.Functor.Continuous
public import TauCeti.Topology.CategoryTheory.Groupoid.Examples

import TauCeti.Topology.CategoryTheory.Etale

/-!
# Topological Categories, Proper and Étale Categories, and Preorder Categories

This module develops categories internal to topological spaces in the total-arrow model
(`Quiver.Total C`), together with proper and étale quiver/category mixins, bridges to
`TauCeti.IsTopologicalGroupoid`, closure under standard categorical constructions, nerve
fiber-product specializations, and preorder topological categories:

- **Topological, proper, and étale categories**: `CategoryTheory.IsTopologicalCategory` records
  continuity of source, target, unit section, and composable-pair composition without requiring
  arrow invertibility; `CategoryTheory.IsProperCategory` records properness of the combined
  source-target anchor; and `CategoryTheory.IsEtaleCategory` records local homeomorphicity of
  source and target.
- **Groupoid bridges and unit embeddings**: every `TauCeti.IsTopologicalGroupoid` is a topological
  category, a groupoid is a topological groupoid iff it is a topological category with continuous
  inversion, and a topological groupoid is étale iff its source (or target) map is a local
  homeomorphism. In any topological category, the unit section is an embedding (closed under
  `T2Space (Quiver.Total C)`, open under `IsLocalHomeomorph Quiver.Total.left`), and continuity of
  functors between topological categories is detected on total arrows alone.
- **Closure and nerve decompositions**: `IsTopologicalCategory`, `IsProperCategory`, and
  `IsEtaleCategory` are closed under products, full subcategories, comma categories, categories of
  elements, continuous monoid actions (`ActionCategory M X`), and topological monoids
  (`SingleObj M`), and specialize Segal's nerve homeomorphisms in degree zero and `n + 1`.
- **Preorder topological categories and witnesses**: equipping `Quiver.Total P` for a topological
  preorder `P` with the subspace topology from `P × P` makes `P` a topological category (proper
  under `OrderClosedTopology P` or `DiscreteTopology P`, étale under `DiscreteTopology P`),
  supplying non-groupoid positive and negative witnesses on `ℝ`, `Fin 2`, `SingleObj ℕ × Fin 2`,
  and `Codiscrete ℝ` with discrete arrows.

## Main declarations

- `CategoryTheory.IsTopologicalCategory`, `CategoryTheory.IsProperCategory`,
  `CategoryTheory.IsEtaleCategory`: `Prop`-valued mixins for topological, proper, and étale
  categories/quivers on `C` and `Quiver.Total C`.
- `CategoryTheory.isTopologicalGroupoid_iff_isTopologicalCategory_and_continuous_inverse`,
  `CategoryTheory.isEtaleCategory_iff_isLocalHomeomorph_source`,
  `CategoryTheory.IsTopologicalCategory.isEmbedding_unit`,
  `CategoryTheory.IsTopologicalCategory.isClosedEmbedding_unit`,
  `CategoryTheory.IsTopologicalCategory.isOpenEmbedding_unit`: groupoid bridges and unit-section
  embeddings.
- `CategoryTheory.isEtaleCategory_fullSubcategory_of_isOpen`,
  `CategoryTheory.isTopologicalCategory_elements`,
  `CategoryTheory.ComposableArrows.zeroHomeomorphOfIsTopologicalCategory`,
  `CategoryTheory.ComposableArrows.precompHomeomorphOfIsTopologicalCategory`: closure theorems
  and nerve fiber-product homeomorphisms.
- `CategoryTheory.instTopologicalSpaceTotalPreorder`,
  `CategoryTheory.instIsTopologicalCategoryPreorder`,
  `CategoryTheory.isClosedEmbedding_total_preorder`: subspace arrow topology and topological
  category structure on preorders, with concrete witnesses on `ℝ`, `Fin 2`, and `Codiscrete ℝ`.

## References

* Mark V. Lawson, *Some étale groupoids as groupoids of fractions*, arXiv:2609.34813 (2026)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open Topology

namespace CategoryTheory

section Defs

/-- A category equipped with topologies on objects and total arrows in which the source map,
target map, unit section, and composition on the subspace of composable pairs are continuous. -/
class IsTopologicalCategory (C : Type*) [Category C] [TopologicalSpace C]
    [TopologicalSpace (Quiver.Total C)] : Prop where
  /-- Continuity of the source map `Quiver.Total.left : Quiver.Total C → C`. -/
  continuous_source : Continuous (Quiver.Total.left : Quiver.Total C → C)
  /-- Continuity of the target map `Quiver.Total.right : Quiver.Total C → C`. -/
  continuous_target : Continuous (Quiver.Total.right : Quiver.Total C → C)
  /-- Continuity of the unit section `x ↦ ⟨x, x, 𝟙 x⟩`. -/
  continuous_unit : Continuous fun x : C ↦ (⟨x, x, 𝟙 x⟩ : Quiver.Total C)
  /-- Continuity of categorical composition on the fiber product of composable total arrows. -/
  continuous_comp : Continuous fun p :
    {p : Quiver.Total C × Quiver.Total C // p.1.right = p.2.left} ↦
      p.val.1.comp p.val.2 p.property

attribute [fun_prop] IsTopologicalCategory.continuous_source
  IsTopologicalCategory.continuous_target IsTopologicalCategory.continuous_unit
  IsTopologicalCategory.continuous_comp

/-- Explicit conjunction characterization of `CategoryTheory.IsTopologicalCategory`. -/
@[simp, grind =]
theorem isTopologicalCategory_iff (C : Type*) [Category C] [TopologicalSpace C]
    [TopologicalSpace (Quiver.Total C)] :
    IsTopologicalCategory C ↔
      Continuous (Quiver.Total.left : Quiver.Total C → C) ∧
      Continuous (Quiver.Total.right : Quiver.Total C → C) ∧
      Continuous (fun x : C ↦ (⟨x, x, 𝟙 x⟩ : Quiver.Total C)) ∧
      Continuous (fun p :
        {p : Quiver.Total C × Quiver.Total C // p.1.right = p.2.left} ↦
        p.val.1.comp p.val.2 p.property) :=
  ⟨fun h ↦ ⟨h.continuous_source, h.continuous_target, h.continuous_unit, h.continuous_comp⟩,
    fun ⟨hs, ht, hu, hc⟩ ↦ ⟨hs, ht, hu, hc⟩⟩

/-- A quiver with topologies on objects and total arrows whose combined source-target anchor map
`a ↦ (a.left, a.right)` is proper. -/
class IsProperCategory (C : Type*) [Quiver C] [TopologicalSpace C]
    [TopologicalSpace (Quiver.Total C)] : Prop where
  /-- Properness of the source-target anchor map `Quiver.Total C → C × C`. -/
  isProperMap_source_target : IsProperMap (fun a : Quiver.Total C ↦ (a.left, a.right))

/-- Explicit characterization of `CategoryTheory.IsProperCategory` by properness of `(s, t)`. -/
@[simp, grind =]
theorem isProperCategory_iff (C : Type*) [Quiver C] [TopologicalSpace C]
    [TopologicalSpace (Quiver.Total C)] :
    IsProperCategory C ↔ IsProperMap (fun a : Quiver.Total C ↦ (a.left, a.right)) :=
  ⟨fun h ↦ h.isProperMap_source_target, fun h ↦ ⟨h⟩⟩

/-- A quiver with topologies on objects and total arrows in which both the source map and the
target map are local homeomorphisms. -/
class IsEtaleCategory (C : Type*) [Quiver C] [TopologicalSpace C]
    [TopologicalSpace (Quiver.Total C)] : Prop where
  /-- The source map `Quiver.Total.left : Quiver.Total C → C` is a local homeomorphism. -/
  isLocalHomeomorph_source : IsLocalHomeomorph (Quiver.Total.left : Quiver.Total C → C)
  /-- The target map `Quiver.Total.right : Quiver.Total C → C` is a local homeomorphism. -/
  isLocalHomeomorph_target : IsLocalHomeomorph (Quiver.Total.right : Quiver.Total C → C)

/-- Explicit conjunction characterization of `CategoryTheory.IsEtaleCategory`. -/
@[simp, grind =]
theorem isEtaleCategory_iff (C : Type*) [Quiver C] [TopologicalSpace C]
    [TopologicalSpace (Quiver.Total C)] :
    IsEtaleCategory C ↔
      IsLocalHomeomorph (Quiver.Total.left : Quiver.Total C → C) ∧
      IsLocalHomeomorph (Quiver.Total.right : Quiver.Total C → C) :=
  ⟨fun h ↦ ⟨h.isLocalHomeomorph_source, h.isLocalHomeomorph_target⟩, fun ⟨hs, ht⟩ ↦ ⟨hs, ht⟩⟩

end Defs

section BridgesAndUnits

/-- Every topological groupoid is a topological category by forgetting continuity of arrow
inversion. -/
instance instIsTopologicalCategoryOfIsTopologicalGroupoid (C : Type*) [Category C]
    [IsGroupoid C] [TopologicalSpace C] [TopologicalSpace (Quiver.Total C)]
    [TauCeti.IsTopologicalGroupoid C] : IsTopologicalCategory C where
  continuous_source := TauCeti.IsTopologicalGroupoid.continuous_source
  continuous_target := TauCeti.IsTopologicalGroupoid.continuous_target
  continuous_unit := TauCeti.IsTopologicalGroupoid.continuous_unit
  continuous_comp := TauCeti.IsTopologicalGroupoid.continuous_comp

/-- A groupoid with topologies on objects and total arrows is a topological groupoid if and only if
it is a topological category and arrow inversion is continuous. -/
theorem isTopologicalGroupoid_iff_isTopologicalCategory_and_continuous_inverse
    (C : Type*) [Category C] [IsGroupoid C] [TopologicalSpace C]
    [TopologicalSpace (Quiver.Total C)] :
    TauCeti.IsTopologicalGroupoid C ↔
      IsTopologicalCategory C ∧
        Continuous (fun a : Quiver.Total C ↦ (⟨a.right, a.left, inv a.hom⟩ : Quiver.Total C)) :=
  ⟨fun h ↦ ⟨inferInstance, h.continuous_inverse⟩,
    fun ⟨h, hinv⟩ ↦
      ⟨h.continuous_source, h.continuous_target, h.continuous_unit, hinv, h.continuous_comp⟩⟩

/-- A topological groupoid is étale if and only if its source map is a local homeomorphism, since
arrow inversion is a homeomorphism exchanging source and target. -/
theorem isEtaleCategory_iff_isLocalHomeomorph_source (C : Type*) [Category C] [IsGroupoid C]
    [TopologicalSpace C] [TopologicalSpace (Quiver.Total C)]
    [TauCeti.IsTopologicalGroupoid C] :
    IsEtaleCategory C ↔ IsLocalHomeomorph (Quiver.Total.left : Quiver.Total C → C) :=
  ⟨fun h ↦ h.isLocalHomeomorph_source, fun hs ↦
    ⟨hs, (TauCeti.IsTopologicalGroupoid.isLocalHomeomorph_source_iff_target C).mp hs⟩⟩

/-- A topological groupoid is étale if and only if its target map is a local homeomorphism, since
arrow inversion is a homeomorphism exchanging source and target. -/
theorem isEtaleCategory_iff_isLocalHomeomorph_target (C : Type*) [Category C] [IsGroupoid C]
    [TopologicalSpace C] [TopologicalSpace (Quiver.Total C)]
    [TauCeti.IsTopologicalGroupoid C] :
    IsEtaleCategory C ↔ IsLocalHomeomorph (Quiver.Total.right : Quiver.Total C → C) :=
  ⟨fun h ↦ h.isLocalHomeomorph_target, fun ht ↦
    ⟨(TauCeti.IsTopologicalGroupoid.isLocalHomeomorph_source_iff_target C).mpr ht, ht⟩⟩

namespace IsProperCategory

/-- Every hom set in a proper étale quiver is finite, without any separation assumption. -/
theorem finite_hom {C : Type*} [Quiver C] [TopologicalSpace C]
    [TopologicalSpace (Quiver.Total C)] [IsProperCategory C] [IsEtaleCategory C] (x y : C) :
    Finite (x ⟶ y) :=
  TauCeti.finite_hom_of_proper_source_target isProperMap_source_target
    IsEtaleCategory.isLocalHomeomorph_source x y

/-- Every automorphism group in a proper étale category is finite. -/
theorem finite_aut {C : Type*} [Category C] [TopologicalSpace C]
    [TopologicalSpace (Quiver.Total C)] [IsProperCategory C] [IsEtaleCategory C] (x : C) :
    Finite (Aut x) :=
  TauCeti.finite_aut_of_proper_source_target isProperMap_source_target
    IsEtaleCategory.isLocalHomeomorph_source x

end IsProperCategory

namespace IsTopologicalCategory

variable {C : Type*} [Category C] [TopologicalSpace C] [TopologicalSpace (Quiver.Total C)]
  [IsTopologicalCategory C]

/-- In any topological category, the unit section `x ↦ ⟨x, x, 𝟙 x⟩` is a topological embedding
because the continuous source map is a left inverse. -/
theorem isEmbedding_unit :
    Topology.IsEmbedding (fun x : C ↦ (⟨x, x, 𝟙 x⟩ : Quiver.Total C)) :=
  Function.LeftInverse.isEmbedding (fun _ ↦ rfl) continuous_source continuous_unit

/-- In a topological category with Hausdorff total arrows, the unit section is a closed
embedding. -/
theorem isClosedEmbedding_unit [T2Space (Quiver.Total C)] :
    Topology.IsClosedEmbedding (fun x : C ↦ (⟨x, x, 𝟙 x⟩ : Quiver.Total C)) :=
  ⟨isEmbedding_unit, TauCeti.isClosed_range_unit continuous_unit continuous_source⟩

/-- In a topological category with Hausdorff total arrows, the object space is Hausdorff. -/
theorem t2Space_obj [T2Space (Quiver.Total C)] : T2Space C :=
  isEmbedding_unit.t2Space

/-- In a topological category whose source map is a local homeomorphism, the unit section is an
open embedding. -/
theorem isOpenEmbedding_unit
    (hs : IsLocalHomeomorph (Quiver.Total.left : Quiver.Total C → C)) :
    Topology.IsOpenEmbedding (fun x : C ↦ (⟨x, x, 𝟙 x⟩ : Quiver.Total C)) :=
  ⟨isEmbedding_unit, TauCeti.isOpen_range_unit continuous_unit hs⟩

/-- In an étale topological category, the unit section is an open embedding. -/
theorem isOpenEmbedding_unit_of_isEtaleCategory [IsEtaleCategory C] :
    Topology.IsOpenEmbedding (fun x : C ↦ (⟨x, x, 𝟙 x⟩ : Quiver.Total C)) :=
  isOpenEmbedding_unit IsEtaleCategory.isLocalHomeomorph_source

end IsTopologicalCategory

namespace Functor

/-- A functor between topological categories is topologically continuous if and only if its map on
total arrows is continuous. -/
theorem isTopologicallyContinuous_iff_continuous_mapTotal_of_isTopologicalCategory
    {C D : Type*} [Category C] [Category D] [TopologicalSpace C] [TopologicalSpace D]
    [TopologicalSpace (Quiver.Total C)] [TopologicalSpace (Quiver.Total D)]
    [IsTopologicalCategory C] [IsTopologicalCategory D] (F : C ⥤ D) :
    F.IsTopologicallyContinuous ↔ Continuous F.toPrefunctor.mapTotal :=
  isTopologicallyContinuous_iff_continuous_mapTotal_of_continuous_unit_source F
    IsTopologicalCategory.continuous_unit IsTopologicalCategory.continuous_source

end Functor

end BridgesAndUnits

section Closure

/-- The binary product of two topological categories, equipped with the product topologies on
objects and total arrows, is a topological category. -/
instance instIsTopologicalCategoryProd {C D : Type*} [Category C] [Category D]
    [TopologicalSpace C] [TopologicalSpace D]
    [TopologicalSpace (Quiver.Total C)] [TopologicalSpace (Quiver.Total D)]
    [IsTopologicalCategory C] [IsTopologicalCategory D] :
    IsTopologicalCategory (C × D) where
  continuous_source := TauCeti.continuous_source_prod
    IsTopologicalCategory.continuous_source IsTopologicalCategory.continuous_source
  continuous_target := TauCeti.continuous_target_prod
    IsTopologicalCategory.continuous_target IsTopologicalCategory.continuous_target
  continuous_unit := TauCeti.continuous_unit_prod
    IsTopologicalCategory.continuous_unit IsTopologicalCategory.continuous_unit
  continuous_comp := by
    simpa only [Quiver.Total.comp_def] using TauCeti.continuous_comp_prod
      (by simpa only [Quiver.Total.comp_def] using
        (IsTopologicalCategory.continuous_comp (C := C)))
      (by simpa only [Quiver.Total.comp_def] using
        (IsTopologicalCategory.continuous_comp (C := D)))

/-- The binary product of two proper categories is a proper category. -/
instance instIsProperCategoryProd {C D : Type*} [Category C] [Category D]
    [TopologicalSpace C] [TopologicalSpace D]
    [TopologicalSpace (Quiver.Total C)] [TopologicalSpace (Quiver.Total D)]
    [IsProperCategory C] [IsProperCategory D] :
    IsProperCategory (C × D) where
  isProperMap_source_target := TauCeti.isProperMap_source_target_prod
    IsProperCategory.isProperMap_source_target IsProperCategory.isProperMap_source_target

/-- The binary product of two étale categories is an étale category. -/
instance instIsEtaleCategoryProd {C D : Type*} [Category C] [Category D]
    [TopologicalSpace C] [TopologicalSpace D]
    [TopologicalSpace (Quiver.Total C)] [TopologicalSpace (Quiver.Total D)]
    [IsEtaleCategory C] [IsEtaleCategory D] :
    IsEtaleCategory (C × D) where
  isLocalHomeomorph_source := TauCeti.isLocalHomeomorph_source_prod
    IsEtaleCategory.isLocalHomeomorph_source IsEtaleCategory.isLocalHomeomorph_source
  isLocalHomeomorph_target := TauCeti.isLocalHomeomorph_target_prod
    IsEtaleCategory.isLocalHomeomorph_target IsEtaleCategory.isLocalHomeomorph_target

/-- Every full subcategory of a topological category, equipped with the subspace topologies on
objects and total arrows, is a topological category. -/
instance instIsTopologicalCategoryFullSubcategory {C : Type*} [Category C]
    [TopologicalSpace C] [TopologicalSpace (Quiver.Total C)] [IsTopologicalCategory C]
    (P : ObjectProperty C) : IsTopologicalCategory P.FullSubcategory where
  continuous_source := TauCeti.continuous_source_fullSubcategory
    IsTopologicalCategory.continuous_source
  continuous_target := TauCeti.continuous_target_fullSubcategory
    IsTopologicalCategory.continuous_target
  continuous_unit := TauCeti.continuous_unit_fullSubcategory
    IsTopologicalCategory.continuous_unit
  continuous_comp := by
    simpa only [Quiver.Total.comp_def] using TauCeti.continuous_comp_fullSubcategory (P := P)
      (by simpa only [Quiver.Total.comp_def] using
        (IsTopologicalCategory.continuous_comp (C := C)))

/-- Every full subcategory of a proper category is a proper category. -/
instance instIsProperCategoryFullSubcategory {C : Type*} [Category C]
    [TopologicalSpace C] [TopologicalSpace (Quiver.Total C)] [IsProperCategory C]
    (P : ObjectProperty C) : IsProperCategory P.FullSubcategory where
  isProperMap_source_target := TauCeti.isProperMap_source_target_fullSubcategory
    IsProperCategory.isProperMap_source_target

/-- The full subcategory on an open set of objects of an étale category is an étale category. -/
theorem isEtaleCategory_fullSubcategory_of_isOpen {C : Type*} [Category C]
    [TopologicalSpace C] [TopologicalSpace (Quiver.Total C)] [IsEtaleCategory C]
    {P : ObjectProperty C} (hP : IsOpen {x | P x}) :
    IsEtaleCategory P.FullSubcategory where
  isLocalHomeomorph_source := TauCeti.isLocalHomeomorph_source_fullSubcategory hP
    IsEtaleCategory.isLocalHomeomorph_source
    IsEtaleCategory.isLocalHomeomorph_target.continuous
  isLocalHomeomorph_target := TauCeti.isLocalHomeomorph_target_fullSubcategory hP
    IsEtaleCategory.isLocalHomeomorph_source.continuous
    IsEtaleCategory.isLocalHomeomorph_target

/-- A full subcategory of an étale groupoid cut out by an isomorphism-invariant object property is
an étale category without any openness assumption on the object set. -/
instance instIsEtaleCategoryFullSubcategoryOfIsClosedUnderIsomorphisms {C : Type*}
    [Category C] [IsGroupoid C] [TopologicalSpace C] [TopologicalSpace (Quiver.Total C)]
    [IsEtaleCategory C] (P : ObjectProperty C) [P.IsClosedUnderIsomorphisms] :
    IsEtaleCategory P.FullSubcategory where
  isLocalHomeomorph_source :=
    TauCeti.isLocalHomeomorph_source_fullSubcategory_of_isClosedUnderIsomorphisms
      IsEtaleCategory.isLocalHomeomorph_source
  isLocalHomeomorph_target :=
    TauCeti.isLocalHomeomorph_target_fullSubcategory_of_isClosedUnderIsomorphisms
      IsEtaleCategory.isLocalHomeomorph_target

/-- For functors `L : A ⥤ T` and `R : B ⥤ T` out of topological categories `A` and `B` into a
category `T` whose total arrows carry a topology, the comma category `Comma L R` is a topological
category. -/
instance instIsTopologicalCategoryComma {A B T : Type*} [Category A] [Category B] [Category T]
    [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace (Quiver.Total T)]
    [TopologicalSpace (Quiver.Total A)] [TopologicalSpace (Quiver.Total B)]
    [IsTopologicalCategory A] [IsTopologicalCategory B] (L : A ⥤ T) (R : B ⥤ T) :
    IsTopologicalCategory (Comma L R) where
  continuous_source := Comma.continuous_source
  continuous_target := Comma.continuous_target
  continuous_unit := Comma.continuous_unit
    IsTopologicalCategory.continuous_unit IsTopologicalCategory.continuous_unit
  continuous_comp := by
    simpa only [Quiver.Total.comp_def] using Comma.continuous_comp (L := L) (R := R)
      (by simpa only [Quiver.Total.comp_def] using
        (IsTopologicalCategory.continuous_comp (C := A)))
      (by simpa only [Quiver.Total.comp_def] using
        (IsTopologicalCategory.continuous_comp (C := B)))

/-- For functors `L : A ⥤ T` and `R : B ⥤ T` out of topological groupoids `A` and `B` into a
category `T` whose total arrows carry a topology, the comma category `Comma L R` is a topological
groupoid. -/
instance instIsTopologicalGroupoidComma {A B T : Type*} [Category A] [Category B] [Category T]
    [IsGroupoid A] [IsGroupoid B]
    [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace (Quiver.Total T)]
    [TopologicalSpace (Quiver.Total A)] [TopologicalSpace (Quiver.Total B)]
    [TauCeti.IsTopologicalGroupoid A] [TauCeti.IsTopologicalGroupoid B]
    (L : A ⥤ T) (R : B ⥤ T) :
    TauCeti.IsTopologicalGroupoid (Comma L R) :=
  (isTopologicalGroupoid_iff_isTopologicalCategory_and_continuous_inverse (Comma L R)).mpr
    ⟨inferInstance, Comma.continuous_inverse
      TauCeti.IsTopologicalGroupoid.continuous_inverse
      TauCeti.IsTopologicalGroupoid.continuous_inverse⟩

/-- For a functor `F : C ⥤ Type*` out of a topological category `C` whose total space `F.Elements`
carries a topology with continuous anchor `Functor.Elements.obj` and continuous action
`Functor.Elements.act F`, the category of elements `F.Elements` is a topological category. -/
theorem isTopologicalCategory_elements {C : Type*} [Category C] [TopologicalSpace C]
    [TopologicalSpace (Quiver.Total C)] [IsTopologicalCategory C] (F : C ⥤ Type*)
    [TopologicalSpace F.Elements]
    (hp : Continuous (Functor.Elements.obj : F.Elements → C))
    (hact : Continuous (Functor.Elements.act F)) :
    IsTopologicalCategory F.Elements where
  continuous_source := Functor.Elements.continuous_source
  continuous_target := Functor.Elements.continuous_target_iff.mpr hact
  continuous_unit := Functor.Elements.continuous_unit IsTopologicalCategory.continuous_unit hp
  continuous_comp := by
    simpa only [Quiver.Total.comp_def] using Functor.Elements.continuous_comp (F := F)
      (by simpa only [Quiver.Total.comp_def] using
        (IsTopologicalCategory.continuous_comp (C := C)))

/-- For a continuous action of a topological monoid `M` on a topological space `X`, the action
category `ActionCategory M X` (with object space homeomorphic to `X` and total-arrow space
homeomorphic to `M × X`) is a topological category. -/
instance instIsTopologicalCategoryActionCategory (M X : Type*) [Monoid M] [MulAction M X]
    [TopologicalSpace M] [TopologicalSpace X] [ContinuousMul M] [ContinuousSMul M X] :
    IsTopologicalCategory (ActionCategory M X) where
  continuous_source := TauCeti.ActionGroupoid.continuous_source M X
  continuous_target := TauCeti.ActionGroupoid.continuous_target M X
  continuous_unit := TauCeti.ActionGroupoid.continuous_unit M X
  continuous_comp := TauCeti.ActionGroupoid.continuous_comp M X

/-- For any topological monoid `M`, the one-object category `SingleObj M` (with singleton object
space and total-arrow space homeomorphic to `M`) is a topological category. -/
instance instIsTopologicalCategorySingleObj (M : Type*) [Monoid M] [TopologicalSpace M]
    [ContinuousMul M] : IsTopologicalCategory (SingleObj M) where
  continuous_source := continuous_of_const fun _ _ ↦ Subsingleton.elim _ _
  continuous_target := continuous_of_const fun _ _ ↦ Subsingleton.elim _ _
  continuous_unit := continuous_of_const fun x y ↦ by
    cases Subsingleton.elim x y
    rfl
  continuous_comp := by
    apply (TauCeti.OneObjectGroupoid.arrowHomeomorph M).isInducing.continuous_iff.mpr
    convert ((TauCeti.OneObjectGroupoid.arrowHomeomorph M).continuous.comp
        (continuous_snd.comp continuous_subtypeVal)).mul
      ((TauCeti.OneObjectGroupoid.arrowHomeomorph M).continuous.comp
        (continuous_fst.comp continuous_subtypeVal)) using 1
    funext p
    exact TauCeti.OneObjectGroupoid.arrowHomeomorph_comp M p.val.1 p.val.2 p.property

/-- For any discrete space `M`, the one-object quiver `SingleObj M` is an étale quiver. -/
instance instIsEtaleCategorySingleObj (M : Type*) [TopologicalSpace M]
    [DiscreteTopology M] : IsEtaleCategory (SingleObj M) := by
  have : DiscreteTopology (Quiver.Total (SingleObj M)) :=
    (TauCeti.OneObjectGroupoid.arrowHomeomorph M).isEmbedding.discreteTopology
  exact ⟨(IsCoveringMap.of_discreteTopology _).isLocalHomeomorph,
    (IsCoveringMap.of_discreteTopology _).isLocalHomeomorph⟩

namespace ComposableArrows

/-- In any topological category `C`, the space `ComposableArrows C 0` of zero-simplices of the
topological nerve is homeomorphic to the object space `C`. -/
def zeroHomeomorphOfIsTopologicalCategory (C : Type*) [Category C] [TopologicalSpace C]
    [TopologicalSpace (Quiver.Total C)] [IsTopologicalCategory C] :
    ComposableArrows C 0 ≃ₜ C :=
  zeroHomeomorph IsTopologicalCategory.continuous_source IsTopologicalCategory.continuous_unit

/-- Definitional unfolding of `ComposableArrows.zeroHomeomorphOfIsTopologicalCategory` to
`ComposableArrows.zeroHomeomorph`. -/
theorem zeroHomeomorphOfIsTopologicalCategory_def (C : Type*) [Category C]
    [TopologicalSpace C] [TopologicalSpace (Quiver.Total C)] [IsTopologicalCategory C] :
    zeroHomeomorphOfIsTopologicalCategory C =
      zeroHomeomorph IsTopologicalCategory.continuous_source
        IsTopologicalCategory.continuous_unit :=
  rfl

/-- Evaluation of `ComposableArrows.zeroHomeomorphOfIsTopologicalCategory` at a `0`-simplex reads
its unique vertex. -/
@[simp, grind =]
theorem zeroHomeomorphOfIsTopologicalCategory_apply {C : Type*} [Category C]
    [TopologicalSpace C] [TopologicalSpace (Quiver.Total C)] [IsTopologicalCategory C]
    (F : ComposableArrows C 0) :
    zeroHomeomorphOfIsTopologicalCategory C F = F.obj 0 :=
  zeroHomeomorph_apply _ _ F

/-- The inverse of `ComposableArrows.zeroHomeomorphOfIsTopologicalCategory` sends an object `x` to
`ComposableArrows.mk₀ x`. -/
@[simp, grind =]
theorem zeroHomeomorphOfIsTopologicalCategory_symm_apply {C : Type*} [Category C]
    [TopologicalSpace C] [TopologicalSpace (Quiver.Total C)] [IsTopologicalCategory C] (x : C) :
    (zeroHomeomorphOfIsTopologicalCategory C).symm x = mk₀ x :=
  zeroHomeomorph_symm_apply _ _ x

/-- In any topological category `C`, the space `ComposableArrows C (n + 1)` of `(n + 1)`-simplices
of the topological nerve is homeomorphic to the fiber product of `Quiver.Total C` and
`ComposableArrows C n` along target and initial vertex. -/
def precompHomeomorphOfIsTopologicalCategory (C : Type*) [Category C] [TopologicalSpace C]
    [TopologicalSpace (Quiver.Total C)] [IsTopologicalCategory C] (n : ℕ) :
    ComposableArrows C (n + 1) ≃ₜ
      {p : Quiver.Total C × ComposableArrows C n // p.1.right = p.2.left} :=
  precompHomeomorph IsTopologicalCategory.continuous_source
    IsTopologicalCategory.continuous_unit
    (by simpa only [Quiver.Total.comp_def] using (IsTopologicalCategory.continuous_comp (C := C)))
    n

/-- Definitional unfolding of `ComposableArrows.precompHomeomorphOfIsTopologicalCategory` to
`ComposableArrows.precompHomeomorph`. -/
theorem precompHomeomorphOfIsTopologicalCategory_def (C : Type*) [Category C]
    [TopologicalSpace C] [TopologicalSpace (Quiver.Total C)] [IsTopologicalCategory C] (n : ℕ) :
    precompHomeomorphOfIsTopologicalCategory C n =
      precompHomeomorph IsTopologicalCategory.continuous_source
        IsTopologicalCategory.continuous_unit
        (by simpa only [Quiver.Total.comp_def] using
          (IsTopologicalCategory.continuous_comp (C := C))) n :=
  rfl

/-- Underlying pair of `ComposableArrows.precompHomeomorphOfIsTopologicalCategory` at an
`(n + 1)`-simplex: its first arrow and its tail `δ₀`. -/
@[simp, grind =]
theorem precompHomeomorphOfIsTopologicalCategory_apply {C : Type*} [Category C]
    [TopologicalSpace C] [TopologicalSpace (Quiver.Total C)] [IsTopologicalCategory C]
    (n : ℕ) (F : ComposableArrows C (n + 1)) :
    (precompHomeomorphOfIsTopologicalCategory C n F).val =
      (F.totalArrow 0 1 (Fin.zero_le _), F.δ₀) :=
  precompHomeomorph_apply _ _ _ n F

/-- The inverse of `ComposableArrows.precompHomeomorphOfIsTopologicalCategory` prepends a matching
total arrow to an `n`-string. -/
@[simp, grind =]
theorem precompHomeomorphOfIsTopologicalCategory_symm_apply {C : Type*} [Category C]
    [TopologicalSpace C] [TopologicalSpace (Quiver.Total C)] [IsTopologicalCategory C]
    (n : ℕ) (p : {p : Quiver.Total C × ComposableArrows C n // p.1.right = p.2.left}) :
    (precompHomeomorphOfIsTopologicalCategory C n).symm p =
      p.val.2.precomp (p.val.1.hom ≫ eqToHom p.property) :=
  precompHomeomorph_symm_apply _ _ _ n p

end ComposableArrows

end Closure

section PreorderAndWitnesses

/-- For a preorder `P` equipped with a topology, the total arrows of the thin category `P` carry
the subspace topology induced from `P × P` by recording source and target endpoints. -/
instance instTopologicalSpaceTotalPreorder (P : Type*) [Preorder P] [TopologicalSpace P] :
    TopologicalSpace (Quiver.Total P) :=
  TopologicalSpace.induced (fun a : Quiver.Total P ↦ (a.left, a.right)) inferInstance

/-- For a preorder `P` equipped with a topology, the endpoint map `a ↦ (a.left, a.right)` is a
topological embedding of `Quiver.Total P` into `P × P`. -/
theorem isEmbedding_total_preorder {P : Type*} [Preorder P] [TopologicalSpace P] :
    Topology.IsEmbedding (fun a : Quiver.Total P ↦ (a.left, a.right)) := by
  refine ⟨⟨rfl⟩, ?_⟩
  rintro ⟨x, y, f⟩ ⟨x', y', g⟩ h
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact congrArg (Quiver.Total.mk x y) (Subsingleton.elim f g)

/-- The image of `Quiver.Total P` in `P × P` under `(left, right)` is the order relation
`{(x, y) | x ≤ y}`. -/
theorem range_total_preorder {P : Type*} [Preorder P] :
    Set.range (fun a : Quiver.Total P ↦ (a.left, a.right)) = {p : P × P | p.1 ≤ p.2} := by
  ext ⟨x, y⟩
  exact ⟨fun ⟨a, ha⟩ ↦ by obtain ⟨rfl, rfl⟩ := Prod.mk.inj ha; exact leOfHom a.hom,
    fun h ↦ ⟨⟨x, y, homOfLE h⟩, rfl⟩⟩

/-- For a Hausdorff preorder `P`, `Quiver.Total P` is Hausdorff. -/
instance instT2SpaceTotalPreorder {P : Type*} [Preorder P] [TopologicalSpace P] [T2Space P] :
    T2Space (Quiver.Total P) :=
  isEmbedding_total_preorder.t2Space

/-- For a second-countable preorder `P`, `Quiver.Total P` is second countable. -/
instance instSecondCountableTopologyTotalPreorder {P : Type*} [Preorder P] [TopologicalSpace P]
    [SecondCountableTopology P] : SecondCountableTopology (Quiver.Total P) :=
  isEmbedding_total_preorder.isInducing.secondCountableTopology

/-- Every preorder `P` equipped with a topology on `P` and the induced subspace topology on
`Quiver.Total P` is a topological category. -/
instance instIsTopologicalCategoryPreorder (P : Type*) [Preorder P] [TopologicalSpace P] :
    IsTopologicalCategory P where
  continuous_source := continuous_fst.comp isEmbedding_total_preorder.continuous
  continuous_target := continuous_snd.comp isEmbedding_total_preorder.continuous
  continuous_unit := isEmbedding_total_preorder.continuous_iff.mpr
    (continuous_id.prodMk continuous_id)
  continuous_comp := isEmbedding_total_preorder.continuous_iff.mpr <| by
    simpa only [Function.comp_def, Quiver.Total.comp_left, Quiver.Total.comp_right] using
      (continuous_fst.comp (isEmbedding_total_preorder.continuous.comp
        (continuous_fst.comp continuous_subtypeVal))).prodMk
      (continuous_snd.comp (isEmbedding_total_preorder.continuous.comp
        (continuous_snd.comp continuous_subtypeVal)))

/-- For a discrete preorder `P`, `Quiver.Total P` carries the discrete topology. -/
instance instDiscreteTopologyTotalPreorder {P : Type*} [Preorder P] [TopologicalSpace P]
    [DiscreteTopology P] : DiscreteTopology (Quiver.Total P) :=
  isEmbedding_total_preorder.discreteTopology

/-- Every preorder `P` equipped with the discrete topology is an étale category. -/
instance instIsEtaleCategoryPreorder (P : Type*) [Preorder P] [TopologicalSpace P]
    [DiscreteTopology P] : IsEtaleCategory P where
  isLocalHomeomorph_source := (IsCoveringMap.of_discreteTopology _).isLocalHomeomorph
  isLocalHomeomorph_target := (IsCoveringMap.of_discreteTopology _).isLocalHomeomorph

/-- Every preorder `P` equipped with the discrete topology has a proper source-target map. -/
instance instIsProperCategoryPreorderOfDiscreteTopology (P : Type*) [Preorder P]
    [TopologicalSpace P] [DiscreteTopology P] : IsProperCategory P where
  isProperMap_source_target :=
    (Topology.IsClosedEmbedding.mk isEmbedding_total_preorder (isClosed_discrete _)).isProperMap

/-- For a preorder `P` with an order-closed topology, the endpoint embedding
`Quiver.Total P → P × P` is a closed embedding. -/
theorem isClosedEmbedding_total_preorder {P : Type*} [Preorder P] [TopologicalSpace P]
    [OrderClosedTopology P] :
    Topology.IsClosedEmbedding (fun a : Quiver.Total P ↦ (a.left, a.right)) :=
  ⟨isEmbedding_total_preorder, range_total_preorder (P := P) ▸ isClosed_le_prod⟩

/-- Every preorder `P` with an order-closed topology is a proper category. -/
instance instIsProperCategoryPreorderOfOrderClosedTopology (P : Type*) [Preorder P]
    [TopologicalSpace P] [OrderClosedTopology P] : IsProperCategory P where
  isProperMap_source_target := isClosedEmbedding_total_preorder.isProperMap

/-- The real line `ℝ` with its standard order and Euclidean topology is a topological category. -/
theorem isTopologicalCategory_real : IsTopologicalCategory ℝ :=
  inferInstance

/-- The real line `ℝ` as a thin preorder category is not a groupoid, because the morphism
`0 ⟶ 1` witnessing `0 ≤ 1` has no inverse. -/
theorem not_isGroupoid_real : ¬ IsGroupoid ℝ := by
  intro h
  have hIso : IsIso (homOfLE (zero_le_one : (0 : ℝ) ≤ 1)) := h.all_isIso _
  have hle : (1 : ℝ) ≤ 0 := leOfHom (inv (homOfLE (zero_le_one : (0 : ℝ) ≤ 1)))
  linarith

/-- The real line `ℝ` as a topological preorder category is proper (by order-closedness) yet not
étale, because every neighborhood of the identity arrow at `0` contains non-identity arrows
`0 ⟶ ε` with `0 < ε`. -/
theorem not_isEtaleCategory_real : ¬ IsEtaleCategory ℝ := by
  intro h
  have hopen : IsOpen (Set.range fun x : ℝ ↦ (⟨x, x, 𝟙 x⟩ : Quiver.Total ℝ)) :=
    (IsTopologicalCategory.isOpenEmbedding_unit_of_isEtaleCategory (C := ℝ)).isOpen_range
  rw [isEmbedding_total_preorder.isInducing.isOpen_iff] at hopen
  obtain ⟨W, hW, hWpre⟩ := hopen
  have h0W : ((0 : ℝ), (0 : ℝ)) ∈ W := by
    have hmem : (⟨0, 0, 𝟙 (0 : ℝ)⟩ : Quiver.Total ℝ) ∈
        Set.range (fun x : ℝ ↦ (⟨x, x, 𝟙 x⟩ : Quiver.Total ℝ)) := ⟨0, rfl⟩
    rw [← hWpre] at hmem
    exact hmem
  obtain ⟨U, V, hU, h0U, hV, h0V, hUV⟩ := mem_nhds_prod_iff'.mp (hW.mem_nhds h0W)
  obtain ⟨a, b, hab, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hV.mem_nhds h0V)
  obtain ⟨ε, hε0, hεb⟩ := exists_between hab.2
  have hεV : ε ∈ V := hsub ⟨hab.1.trans hε0, hεb⟩
  have hmem : (⟨0, ε, homOfLE hε0.le⟩ : Quiver.Total ℝ) ∈
      (fun a : Quiver.Total ℝ ↦ (a.left, a.right)) ⁻¹' W := hUV ⟨h0U, hεV⟩
  rw [hWpre] at hmem
  obtain ⟨x, hx⟩ := hmem
  have h0x : x = 0 := congrArg Quiver.Total.left hx
  have hεx : x = ε := congrArg Quiver.Total.right hx
  linarith

/-- Equipping the total arrows of the pair groupoid `Codiscrete ℝ` with the discrete topology `⊥`
while keeping the Euclidean topology on objects violates `IsTopologicalCategory`, because the unit
section pulls back open singletons to non-open singletons in `ℝ`. -/
theorem not_isTopologicalCategory_codiscrete_real_bot :
    ¬ @IsTopologicalCategory (Codiscrete ℝ) inferInstance inferInstance ⊥ := by
  rintro ⟨-, -, ⟨hu⟩, -⟩
  let x₀ : Codiscrete ℝ := (TauCeti.PairGroupoid.objectHomeomorph ℝ).symm 0
  let a₀ : Quiver.Total (Codiscrete ℝ) := ⟨x₀, x₀, 𝟙 x₀⟩
  have hopenC : IsOpen ((fun x : Codiscrete ℝ ↦
      (⟨x, x, 𝟙 x⟩ : Quiver.Total (Codiscrete ℝ))) ⁻¹' {a₀}) :=
    hu {a₀} trivial
  have hopen : IsOpen (((TauCeti.PairGroupoid.objectHomeomorph ℝ).symm) ⁻¹'
      ((fun x : Codiscrete ℝ ↦ (⟨x, x, 𝟙 x⟩ : Quiver.Total (Codiscrete ℝ))) ⁻¹' {a₀})) :=
    hopenC.preimage (TauCeti.PairGroupoid.objectHomeomorph ℝ).symm.continuous
  have hpre : ((TauCeti.PairGroupoid.objectHomeomorph ℝ).symm) ⁻¹'
      ((fun x : Codiscrete ℝ ↦ (⟨x, x, 𝟙 x⟩ : Quiver.Total (Codiscrete ℝ))) ⁻¹' {a₀}) =
      {(0 : ℝ)} := by
    ext r
    simp only [Set.mem_preimage, Set.mem_singleton_iff, a₀, x₀]
    exact ⟨fun hr ↦ (TauCeti.PairGroupoid.objectHomeomorph ℝ).symm.injective
        (congrArg Quiver.Total.left hr),
      fun hr ↦ by subst hr; rfl⟩
  rw [hpre] at hopen
  obtain ⟨a, b, hab, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hopen.mem_nhds rfl)
  obtain ⟨x, hx1, hx2⟩ := exists_between hab.2
  have hx0 : x = 0 := hsub ⟨hab.1.trans hx1, hx2⟩
  linarith

/-- The product `SingleObj ℕ × Fin 2` is a nontrivial étale topological category that fails to be
proper because its endomorphism monoids are infinite. -/
theorem not_isProperCategory_singleObj_nat_prod_fin_two :
    ¬ IsProperCategory (SingleObj ℕ × Fin 2) := by
  intro h
  let x₀ : SingleObj ℕ × Fin 2 := (SingleObj.star ℕ, 0)
  have hfin : Finite (x₀ ⟶ x₀) := IsProperCategory.finite_hom x₀ x₀
  have hinj : Function.Injective
      (fun n : ℕ ↦ ((n : SingleObj.star ℕ ⟶ SingleObj.star ℕ), 𝟙 (0 : Fin 2)) :
        ℕ → (x₀ ⟶ x₀)) :=
    fun m n hmn ↦ congrArg (fun f : x₀ ⟶ x₀ ↦ (f.1 : ℕ)) hmn
  have : Finite ℕ := Finite.of_injective _ hinj
  exact not_finite ℕ

end PreorderAndWitnesses

end CategoryTheory
