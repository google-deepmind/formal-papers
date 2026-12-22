module

public import PaperLib.CategoryTheory.RegularCategory.Protomodular
public import Mathlib.CategoryTheory.RegularCategory.Basic

import PaperLib.CategoryTheory.RegularCategory.Coslice

/-!
# Semi-Localizations of Categories and Regularity Inheritance

This module develops semi-localizations of categories in the sense of Cassidy--Hébert--Kelly,
Mantovani, and Gran--Lack: reflective full subcategories `i : D ⥤ C` whose left adjoint reflector
`reflector i : C ⥤ D` inverts pullbacks of `reflector i`-inverted morphisms along morphisms whose
codomain belongs to the essential image `i.essImage`.

We establish:
1. Reflectivity and the semi-localization property for equivalences of categories, together with
   nontrivial positive and negative witnesses (`GrpCat.{0}` and the three-element reflective chain
   inside the Boolean poset `Bool × Bool`).
2. General inheritance of finite limits, finite coproducts, zero objects, and Bourn protomodularity
   by reflective subcategories, along with inversion of unit components and preservation of regular
   epimorphisms by `reflector i`.
3. Characterization of semi-localizations among reflective subcategories of categories with
   pullbacks as those whose reflector preserves all pullback squares over cospan vertices in
   `i.essImage`.
4. Inheritance of categorical regularity by any semi-localization `D` of a regular category `C`.

## Main declarations
- `CategoryTheory.IsSemiLocalization`, `CategoryTheory.isSemiLocalization_iff`: semi-localizations
  of categories and their definitional characterization.
- `CategoryTheory.reflectiveOfIsEquivalence`, `CategoryTheory.reflectiveOfIsEquivalence_L`,
  `CategoryTheory.reflectiveOfIsEquivalence_adj`, `CategoryTheory.reflectiveOfIsEquivalence_def`,
  `CategoryTheory.isSemiLocalization_of_isEquivalence`: reflectivity and semi-localization for
  equivalences of categories.
- `CategoryTheory.exists_nontrivial_isSemiLocalization`,
  `CategoryTheory.exists_not_isSemiLocalization`: nontrivial positive and negative witnesses for
  `CategoryTheory.IsSemiLocalization`.
- `CategoryTheory.hasFiniteLimits_of_reflective`,
  `CategoryTheory.hasFiniteCoproducts_of_reflective`, `CategoryTheory.Reflective.hasZeroObject`,
  `CategoryTheory.Reflective.isBournProtomodular`,
  `CategoryTheory.Reflective.isIso_reflector_unit_app`,
  `CategoryTheory.Reflective.isRegularEpi_reflector_map`: structural inheritance and reflector
  properties for reflective subcategories.
- `CategoryTheory.IsSemiLocalization.preservesPullback_of_essImage_target`,
  `CategoryTheory.isSemiLocalization_iff_preservesPullback_of_essImage_target`: pullback
  preservation characterization of semi-localizations over vertices in `i.essImage`.
- `CategoryTheory.IsSemiLocalization.regular`: regularity of any semi-localization of a regular
  category.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits CategoryTheory.Functor

namespace CategoryTheory

section SemiLocalizationDefinition
universe v₁ v₂ u₁ u₂

/-- A reflective full subcategory `i : D ⥤ C` is a semi-localization if morphisms inverted by
`reflector i` are stable under pullback in `C` along morphisms whose codomain belongs to the
essential image `i.essImage`. -/
def IsSemiLocalization {D : Type u₁} [Category.{v₁} D] {C : Type u₂} [Category.{v₂} C]
    (i : D ⥤ C) [Reflective i] : Prop :=
  ∀ ⦃P X Y Z : C⦄ ⦃p₁ : P ⟶ X⦄ ⦃p₂ : P ⟶ Y⦄ ⦃f : X ⟶ Z⦄ ⦃g : Y ⟶ Z⦄,
    IsPullback p₁ p₂ f g →
    i.essImage Z →
    IsIso ((reflector i).map g) →
    IsIso ((reflector i).map p₁)

/-- Definitional characterization of `CategoryTheory.IsSemiLocalization` via pullback stability of
morphisms inverted by `reflector i` over cospan vertices in `i.essImage`. -/
@[grind =]
lemma isSemiLocalization_iff {D : Type u₁} [Category.{v₁} D] {C : Type u₂} [Category.{v₂} C]
    (i : D ⥤ C) [Reflective i] :
    IsSemiLocalization i ↔
      ∀ ⦃P X Y Z : C⦄ ⦃p₁ : P ⟶ X⦄ ⦃p₂ : P ⟶ Y⦄ ⦃f : X ⟶ Z⦄ ⦃g : Y ⟶ Z⦄,
        IsPullback p₁ p₂ f g →
        i.essImage Z →
        IsIso ((reflector i).map g) →
        IsIso ((reflector i).map p₁) :=
  Iff.rfl

/-- Every functor that is an equivalence of categories is reflective, with reflector `i.inv` and
adjunction `i.asEquivalence.symm.toAdjunction`. -/
@[instance_reducible]
noncomputable def reflectiveOfIsEquivalence {D : Type u₁} [Category.{v₁} D]
    {C : Type u₂} [Category.{v₂} C] (i : D ⥤ C) [i.IsEquivalence] : Reflective i where
  L := i.inv
  adj := i.asEquivalence.symm.toAdjunction

/-- The left adjoint reflector of `CategoryTheory.reflectiveOfIsEquivalence` is `i.inv`. -/
@[simp, grind =]
lemma reflectiveOfIsEquivalence_L {D : Type u₁} [Category.{v₁} D]
    {C : Type u₂} [Category.{v₂} C] (i : D ⥤ C) [i.IsEquivalence] :
    (reflectiveOfIsEquivalence i).L = i.inv := rfl

/-- The adjunction of `CategoryTheory.reflectiveOfIsEquivalence` is
`i.asEquivalence.symm.toAdjunction`. -/
@[simp, grind =]
lemma reflectiveOfIsEquivalence_adj {D : Type u₁} [Category.{v₁} D]
    {C : Type u₂} [Category.{v₂} C] (i : D ⥤ C) [i.IsEquivalence] :
    (reflectiveOfIsEquivalence i).adj = i.asEquivalence.symm.toAdjunction := rfl

/-- Explicit definition of `CategoryTheory.reflectiveOfIsEquivalence`. -/
lemma reflectiveOfIsEquivalence_def {D : Type u₁} [Category.{v₁} D]
    {C : Type u₂} [Category.{v₂} C] (i : D ⥤ C) [i.IsEquivalence] :
    reflectiveOfIsEquivalence i =
      { L := i.inv, adj := i.asEquivalence.symm.toAdjunction } := rfl

/-- Every reflective functor that is an equivalence of categories is a semi-localization. -/
lemma isSemiLocalization_of_isEquivalence {D : Type u₁} [Category.{v₁} D]
    {C : Type u₂} [Category.{v₂} C] (i : D ⥤ C) [Reflective i] [i.IsEquivalence] :
    IsSemiLocalization i := by
  intro P X Y Z p₁ p₂ f g hsq hZ hg
  have : IsIso ((reflectorAdjunction i).unit.app Y) :=
    Functor.essImage.unit_isIso (Functor.EssSurj.mem_essImage i Y)
  have : IsIso ((reflectorAdjunction i).unit.app Z) :=
    Functor.essImage.unit_isIso hZ
  have hnat : g ≫ (reflectorAdjunction i).unit.app Z =
      (reflectorAdjunction i).unit.app Y ≫ i.map ((reflector i).map g) :=
    (reflectorAdjunction i).unit.naturality g
  have : IsIso (g ≫ (reflectorAdjunction i).unit.app Z) := by
    rw [hnat]
    exact IsIso.comp_isIso
  have : IsIso g := IsIso.of_isIso_comp_right g ((reflectorAdjunction i).unit.app Z)
  have : IsIso p₁ := hsq.isIso_fst_of_isIso
  infer_instance

end SemiLocalizationDefinition

section SemiLocalizationWitnesses

private abbrev BoolSq : Type := OrderDual (OrderDual (Bool × Bool))

private abbrev Chain3 : Type := { p : BoolSq // p.2 ≤ p.1 }

private def chain3Incl : Chain3 ⥤ BoolSq :=
  (show Monotone (Subtype.val : Chain3 → BoolSq) from fun _ _ h ↦ h).functor

private instance instReflectiveChain3Incl : Reflective chain3Incl where
  L := (show Monotone (fun p : BoolSq ↦ (⟨(max p.1 p.2, p.2), le_max_right _ _⟩ : Chain3)) from
    fun _ _ h ↦ ⟨max_le_max h.1 h.2, h.2⟩).functor
  adj := Adjunction.mkOfUnitCounit
    { unit :=
        { app p := homOfLE ⟨le_max_left p.1 p.2, le_rfl⟩
          naturality _ _ _ := Subsingleton.elim _ _ }
      counit :=
        { app d := homOfLE ⟨max_le le_rfl d.property, le_rfl⟩
          naturality _ _ _ := Subsingleton.elim _ _ }
      left_triangle := by ext; exact Subsingleton.elim _ _
      right_triangle := by ext; exact Subsingleton.elim _ _ }
  map_surjective f := ⟨homOfLE (leOfHom f), Subsingleton.elim _ _⟩
  map_injective _ := Subsingleton.elim _ _

private lemma hasPullbacks_boolSq : HasPullbacks BoolSq :=
  have : ∀ {X Y Z : BoolSq} {f : X ⟶ Z} {g : Y ⟶ Z}, HasLimit (cospan f g) :=
    fun {X Y _ _ _} ↦
      let W : BoolSq := (min X.1 Y.1, min X.2 Y.2)
      ⟨⟨⟨PullbackCone.mk (W := W)
          (homOfLE ⟨min_le_left _ _, min_le_left _ _⟩)
          (homOfLE ⟨min_le_right _ _, min_le_right _ _⟩)
          (Subsingleton.elim _ _),
        PullbackCone.IsLimit.mk _
          (fun s ↦ homOfLE ⟨le_min (leOfHom s.fst).1 (leOfHom s.snd).1,
            le_min (leOfHom s.fst).2 (leOfHom s.snd).2⟩)
          (fun _ ↦ Subsingleton.elim _ _)
          (fun _ ↦ Subsingleton.elim _ _)
          (fun _ _ _ _ ↦ Subsingleton.elim _ _)⟩⟩⟩
  hasPullbacks_of_hasLimit_cospan BoolSq

/-- Positive non-vacuity witness: the identity functor on `GrpCat.{0}` is a semi-localization on a
nontrivial category. -/
lemma exists_nontrivial_isSemiLocalization :
    ∃ (D C : Type 1) (_ : Category.{0} D) (_ : Category.{0} C) (_ : Nontrivial D)
      (i : D ⥤ C) (_ : Reflective i), IsSemiLocalization i := by
  have : Reflective (𝟭 GrpCat.{0}) := reflectiveOfIsEquivalence (𝟭 GrpCat.{0})
  exact ⟨GrpCat.{0}, GrpCat.{0}, inferInstance, inferInstance, inferInstance, 𝟭 GrpCat.{0},
    inferInstance, isSemiLocalization_of_isEquivalence (𝟭 GrpCat.{0})⟩

/-- Negative non-tautology witness: in the Boolean poset category `Bool × Bool`, the three-element
reflective chain `{ p : Bool × Bool // p.2 ≤ p.1 }` with reflector `(a, b) ↦ (max a b, b)` is a
nontrivial reflective full subcategory of a category with pullbacks that is not a
semi-localization. -/
lemma exists_not_isSemiLocalization :
    ∃ (D C : Type) (_ : SmallCategory D) (_ : SmallCategory C) (_ : Nontrivial D)
      (_ : HasPullbacks C) (i : D ⥤ C) (_ : Reflective i),
      ¬ IsSemiLocalization i := by
  have hNontriv : Nontrivial Chain3 :=
    ⟨⟨(false, false), le_rfl⟩, ⟨(true, false), Bool.false_le _⟩, by decide⟩
  refine ⟨Chain3, BoolSq, inferInstance, inferInstance, hNontriv, hasPullbacks_boolSq,
    chain3Incl, inferInstance, ?_⟩
  intro hSL
  let P : BoolSq := (false, false)
  let X : BoolSq := (true, false)
  let Y : BoolSq := (false, true)
  let Z : BoolSq := (true, true)
  let p₁ : P ⟶ X := homOfLE ⟨Bool.false_le _, le_rfl⟩
  let p₂ : P ⟶ Y := homOfLE ⟨le_rfl, Bool.false_le _⟩
  let f : X ⟶ Z := homOfLE ⟨le_rfl, Bool.false_le _⟩
  let g : Y ⟶ Z := homOfLE ⟨Bool.false_le _, le_rfl⟩
  have hsq : IsPullback p₁ p₂ f g :=
    ⟨⟨Subsingleton.elim _ _⟩, ⟨PullbackCone.IsLimit.mk _
      (fun s ↦ homOfLE ⟨(leOfHom s.snd).1, (leOfHom s.fst).2⟩)
      (fun _ ↦ Subsingleton.elim _ _)
      (fun _ ↦ Subsingleton.elim _ _)
      (fun _ _ _ _ ↦ Subsingleton.elim _ _)⟩⟩
  have hZ : chain3Incl.essImage Z := ⟨⟨Z, le_rfl⟩, ⟨Iso.refl Z⟩⟩
  have hg : IsIso ((reflector chain3Incl).map g) :=
    ⟨homOfLE ⟨le_rfl, le_rfl⟩, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  have hp₁ : IsIso ((reflector chain3Incl).map p₁) := hSL hsq hZ hg
  have hle : (reflector chain3Incl).obj X ≤ (reflector chain3Incl).obj P :=
    leOfHom (inv ((reflector chain3Incl).map p₁))
  exact absurd hle.1 (by decide)

end SemiLocalizationWitnesses

section ReflectiveInheritance
universe v₁ v₂ u₁ u₂
variable {D : Type u₁} [Category.{v₁} D] {C : Type u₂} [Category.{v₂} C]

/-- A reflective subcategory of a finitely complete category has finite limits. -/
lemma hasFiniteLimits_of_reflective [HasFiniteLimits C] (i : D ⥤ C) [Reflective i] :
    HasFiniteLimits D :=
  ⟨fun _ _ _ ↦ hasLimitsOfShape_of_reflective i⟩

/-- A reflective subcategory of a category with finite coproducts has finite coproducts. -/
lemma hasFiniteCoproducts_of_reflective [HasFiniteCoproducts C] (i : D ⥤ C) [Reflective i] :
    HasFiniteCoproducts D :=
  ⟨fun _ ↦ hasColimitsOfShape_of_reflective i⟩

/-- A reflective subcategory of a category with a zero object has a zero object. -/
lemma Reflective.hasZeroObject [HasZeroObject C] (i : D ⥤ C) [Reflective i] :
    HasZeroObject D := by
  obtain ⟨zeroC, hTo, hFrom⟩ := HasZeroObject.zero (C := C)
  let Z : D := (reflector i).obj zeroC
  have hToD (Y : D) : Nonempty (Unique (Z ⟶ Y)) := by
    have := (hTo (i.obj Y)).some
    exact ⟨((reflectorAdjunction i).homEquiv zeroC Y).unique⟩
  have hFromD (Y : D) : Nonempty (Unique (Y ⟶ Z)) := by
    let hFromZ := (hFrom (i.obj Z)).some
    let hFromY := (hFrom (i.obj Y)).some
    let fZ : i.obj Z ⟶ zeroC := hFromZ.default
    let η₀ : zeroC ⟶ i.obj Z := (reflectorAdjunction i).unit.app zeroC
    have hZ_uniq : Unique (Z ⟶ Z) := (hToD Z).some
    have h_id : fZ ≫ η₀ = 𝟙 (i.obj Z) := by
      obtain ⟨g, hg⟩ := i.map_surjective (fZ ≫ η₀)
      rw [← hg, hZ_uniq.uniq g, ← hZ_uniq.uniq (𝟙 Z), i.map_id]
    exact ⟨{
      default := i.preimage (hFromY.default ≫ η₀)
      uniq := fun m ↦ i.map_injective (by
        rw [i.map_preimage]
        calc i.map m
          _ = i.map m ≫ 𝟙 (i.obj Z) := (comp_id _).symm
          _ = i.map m ≫ fZ ≫ η₀ := by rw [h_id]
          _ = (i.map m ≫ fZ) ≫ η₀ := (assoc _ _ _).symm
          _ = hFromY.default ≫ η₀ := by rw [hFromY.uniq (i.map m ≫ fZ)]) }⟩
  exact ⟨⟨Z, hToD, hFromD⟩⟩

/-- A reflective subcategory of a Bourn-protomodular category is Bourn-protomodular. -/
theorem Reflective.isBournProtomodular [HasPullbacks D] [HasPullbacks C] (i : D ⥤ C) [Reflective i]
    (hC : IsBournProtomodular C) : IsBournProtomodular D := by
  have : PreservesLimitsOfShape WalkingCospan i :=
    (reflectorAdjunction i).rightAdjoint_preservesLimits.preservesLimitsOfShape
  exact IsBournProtomodular.of_reflectsIsomorphisms i hC

/-- The reflector of a reflective subcategory inverts every component of the adjunction unit. -/
lemma Reflective.isIso_reflector_unit_app (i : D ⥤ C) [Reflective i] (X : C) :
    IsIso ((reflector i).map ((reflectorAdjunction i).unit.app X)) :=
  inferInstance

/-- The reflector of a reflective subcategory preserves regular epimorphisms. -/
lemma Reflective.isRegularEpi_reflector_map (i : D ⥤ C) [Reflective i] {X Y : C} (f : X ⟶ Y)
    [IsRegularEpi f] : IsRegularEpi ((reflector i).map f) := by
  let r := IsRegularEpi.getStruct f
  have : PreservesColimitsOfShape WalkingParallelPair (reflector i) :=
    (reflectorAdjunction i).leftAdjoint_preservesColimits.preservesColimitsOfShape
  exact ⟨⟨{
    W := (reflector i).obj r.W
    left := (reflector i).map r.left
    right := (reflector i).map r.right
    w := by rw [← (reflector i).map_comp, ← (reflector i).map_comp, r.w]
    isColimit := isColimitCoforkMapOfIsColimit (reflector i) r.w r.isColimit }⟩⟩

end ReflectiveInheritance

section SemiLocalizationPullbacks
universe v₁ v₂ u₁ u₂

attribute [local simp] pullback.lift_fst pullback.lift_snd pullback.lift_fst_assoc
  pullback.lift_snd_assoc

variable {D : Type u₁} [Category.{v₁} D] {C : Type u₂} [Category.{v₂} C] [HasPullbacks C]

/-- In a semi-localization `i : D ⥤ C` of a category with pullbacks, `reflector i` preserves every
pullback square in `C` whose cospan vertex `Z` belongs to `i.essImage`. -/
lemma IsSemiLocalization.preservesPullback_of_essImage_target
    {i : D ⥤ C} [Reflective i] (hSL : IsSemiLocalization i)
    {P X Y Z : C} {p₁ : P ⟶ X} {p₂ : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (hsq : IsPullback p₁ p₂ f g) (hZ : i.essImage Z) :
    IsPullback ((reflector i).map p₁) ((reflector i).map p₂)
      ((reflector i).map f) ((reflector i).map g) := by
  have : PreservesLimitsOfShape WalkingCospan i :=
    (reflectorAdjunction i).rightAdjoint_preservesLimits.preservesLimitsOfShape
  have : HasLimitsOfShape WalkingCospan D := hasLimitsOfShape_of_reflective i
  let η := (reflectorAdjunction i).unit
  let ε := (reflectorAdjunction i).counit
  let T := reflector i ⋙ i
  have : IsIso (η.app Z) := Functor.essImage.unit_isIso hZ
  let g' : Y ⟶ T.obj Z := g ≫ η.app Z
  have hf_nat : f ≫ η.app Z = η.app X ≫ T.map f := η.naturality f
  have hg_nat : g ≫ η.app Z = η.app Y ≫ T.map g := η.naturality g
  let u₁ : P ⟶ Limits.pullback (T.map f) g' :=
    Limits.pullback.lift (p₁ ≫ η.app X) p₂ (by
      rw [assoc, ← hf_nat, ← assoc, hsq.w, assoc])
  have hsq₁ : IsPullback p₁ u₁ (η.app X) (Limits.pullback.fst (T.map f) g') :=
    ⟨⟨by simp [u₁]⟩, ⟨PullbackCone.IsLimit.mk _
      (fun s ↦ hsq.lift s.fst (s.snd ≫ Limits.pullback.snd (T.map f) g') (by
        rw [← cancel_mono (η.app Z), assoc, hf_nat, ← assoc, s.condition, assoc,
          Limits.pullback.condition]
        simp [g']))
      (fun _ ↦ by simp)
      (fun s ↦ Limits.pullback.hom_ext (by simp [u₁, s.condition]) (by simp [u₁]))
      (fun s m hm₁ hm₂ ↦ hsq.hom_ext (by simp [hm₁]) (by
        have := hm₂ =≫ Limits.pullback.snd (T.map f) g'
        simpa [u₁] using this))⟩⟩
  let u₂ : Limits.pullback (T.map f) g' ⟶ Limits.pullback (T.map f) (T.map g) :=
    Limits.pullback.lift (Limits.pullback.fst (T.map f) g')
      (Limits.pullback.snd (T.map f) g' ≫ η.app Y)
      (calc Limits.pullback.fst (T.map f) g' ≫ T.map f
        _ = Limits.pullback.snd (T.map f) g' ≫ g' := Limits.pullback.condition
        _ = Limits.pullback.snd (T.map f) g' ≫ g ≫ η.app Z := rfl
        _ = Limits.pullback.snd (T.map f) g' ≫ η.app Y ≫ T.map g := by rw [hg_nat]
        _ = (Limits.pullback.snd (T.map f) g' ≫ η.app Y) ≫ T.map g := (assoc _ _ _).symm)
  have hsq₂ : IsPullback (Limits.pullback.snd (T.map f) g') u₂
      (η.app Y) (Limits.pullback.snd (T.map f) (T.map g)) :=
    ⟨⟨by simp [u₂]⟩, ⟨PullbackCone.IsLimit.mk _
      (fun s ↦ Limits.pullback.lift (s.snd ≫ Limits.pullback.fst (T.map f) (T.map g)) s.fst (by
        rw [assoc, Limits.pullback.condition, ← assoc, ← s.condition, assoc, ← hg_nat]))
      (fun _ ↦ by simp)
      (fun s ↦ Limits.pullback.hom_ext (by simp [u₂]) (by simp [u₂, s.condition]))
      (fun s m hm₁ hm₂ ↦ Limits.pullback.hom_ext
        (by
          have := hm₂ =≫ Limits.pullback.fst (T.map f) (T.map g)
          simpa [u₂] using this)
        (by simp [hm₁]))⟩⟩
  have : IsIso ((reflector i).map u₁) :=
    hSL hsq₁.flip (i.obj_mem_essImage ((reflector i).obj X))
      (Reflective.isIso_reflector_unit_app i X)
  have : IsIso ((reflector i).map u₂) :=
    hSL hsq₂.flip (i.obj_mem_essImage ((reflector i).obj Y))
      (Reflective.isIso_reflector_unit_app i Y)
  let P_D := Limits.pullback ((reflector i).map f) ((reflector i).map g)
  let π₁ : P_D ⟶ (reflector i).obj X := Limits.pullback.fst _ _
  let π₂ : P_D ⟶ (reflector i).obj Y := Limits.pullback.snd _ _
  let sqD : IsPullback π₁ π₂ ((reflector i).map f) ((reflector i).map g) :=
    IsPullback.of_hasPullback ((reflector i).map f) ((reflector i).map g)
  have sqiD : IsPullback (i.map π₁) (i.map π₂) (T.map f) (T.map g) := sqD.map i
  let sqC := IsPullback.of_hasPullback (T.map f) (T.map g)
  let eC : i.obj P_D ≅ Limits.pullback (T.map f) (T.map g) :=
    { hom := sqC.lift (i.map π₁) (i.map π₂) sqiD.w
      inv := sqiD.lift (Limits.pullback.fst _ _) (Limits.pullback.snd _ _) sqC.w
      hom_inv_id := sqiD.hom_ext (by simp) (by simp)
      inv_hom_id := sqC.hom_ext (by simp) (by simp) }
  let wIso : (reflector i).obj P ≅ P_D :=
    asIso ((reflector i).map u₁) ≪≫ asIso ((reflector i).map u₂) ≪≫
      (reflector i).mapIso eC.symm ≪≫ asIso (ε.app P_D)
  have hw₁ : wIso.hom ≫ π₁ = (reflector i).map p₁ := by
    dsimp [wIso]
    have hε_fst : ε.app P_D ≫ π₁ = (reflector i).map (i.map π₁) ≫ ε.app _ :=
      (ε.naturality π₁).symm
    have hfst : eC.inv ≫ i.map π₁ = Limits.pullback.fst (T.map f) (T.map g) :=
      sqiD.lift_fst _ _ _
    rw [assoc, assoc, assoc, hε_fst, ← assoc ((reflector i).map eC.inv),
      ← (reflector i).map_comp, hfst, ← assoc ((reflector i).map u₂),
      ← (reflector i).map_comp, Limits.pullback.lift_fst,
      ← assoc ((reflector i).map u₁), ← (reflector i).map_comp, Limits.pullback.lift_fst,
      (reflector i).map_comp, assoc, (reflectorAdjunction i).left_triangle_components X, comp_id]
  have hw₂ : wIso.hom ≫ π₂ = (reflector i).map p₂ := by
    dsimp [wIso]
    have hε_snd : ε.app P_D ≫ π₂ = (reflector i).map (i.map π₂) ≫ ε.app _ :=
      (ε.naturality π₂).symm
    have hsnd : eC.inv ≫ i.map π₂ = Limits.pullback.snd (T.map f) (T.map g) :=
      sqiD.lift_snd _ _ _
    rw [assoc, assoc, assoc, hε_snd, ← assoc ((reflector i).map eC.inv),
      ← (reflector i).map_comp, hsnd, ← assoc ((reflector i).map u₂),
      ← (reflector i).map_comp, Limits.pullback.lift_snd,
      ← assoc ((reflector i).map u₁), ← (reflector i).map_comp,
      reassoc_of% (Limits.pullback.lift_snd (p₁ ≫ η.app X) p₂ _),
      (reflector i).map_comp, assoc, (reflectorAdjunction i).left_triangle_components Y, comp_id]
  exact IsPullback.of_iso sqD wIso.symm (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by rw [Iso.refl_hom, comp_id, Iso.symm_hom, ← hw₁, wIso.inv_hom_id_assoc])
    (by rw [Iso.refl_hom, comp_id, Iso.symm_hom, ← hw₂, wIso.inv_hom_id_assoc])
    (by simp) (by simp)

/-- A reflective full subcategory `i : D ⥤ C` of a category with pullbacks is a semi-localization
if and only if `reflector i` preserves all pullback squares in `C` whose cospan vertex lies in
`i.essImage`. -/
lemma isSemiLocalization_iff_preservesPullback_of_essImage_target (i : D ⥤ C) [Reflective i] :
    IsSemiLocalization i ↔
      ∀ ⦃P X Y Z : C⦄ ⦃p₁ : P ⟶ X⦄ ⦃p₂ : P ⟶ Y⦄ ⦃f : X ⟶ Z⦄ ⦃g : Y ⟶ Z⦄,
        IsPullback p₁ p₂ f g → i.essImage Z →
        IsPullback ((reflector i).map p₁) ((reflector i).map p₂)
          ((reflector i).map f) ((reflector i).map g) :=
  ⟨fun hSL _ _ _ _ _ _ _ _ hsq hZ ↦ hSL.preservesPullback_of_essImage_target hsq hZ,
    fun hPres _ _ _ _ _ _ _ _ hsq hZ hg ↦ @IsPullback.isIso_fst_of_isIso _ _ _ _ _ _ _ _ _ _
      (hPres hsq hZ) hg⟩

end SemiLocalizationPullbacks

section SemiLocalizationRegular
universe v₁ v₂ u₁ u₂

attribute [local simp] pullback.lift_fst pullback.lift_snd pullback.lift_fst_assoc
  pullback.lift_snd_assoc

variable {D : Type u₁} [Category.{v₁} D] {C : Type u₂} [Category.{v₂} C]

private lemma reflector_counit_naturality (i : D ⥤ C) [Reflective i] {X Y : D} (f : X ⟶ Y) :
    (reflector i).map (i.map f) ≫ (reflectorAdjunction i).counit.app Y =
      (reflectorAdjunction i).counit.app X ≫ f :=
  (reflectorAdjunction i).counit.naturality f

private lemma comp_inv_reflector_counit (i : D ⥤ C) [Reflective i] {X Y : D} (f : X ⟶ Y) :
    f ≫ inv ((reflectorAdjunction i).counit.app Y) =
      inv ((reflectorAdjunction i).counit.app X) ≫ (reflector i).map (i.map f) := by
  rw [IsIso.comp_inv_eq, assoc, reflector_counit_naturality i f, IsIso.inv_hom_id_assoc]

private noncomputable def Reflective.isColimitCoforkOfMap
    (i : D ⥤ C) [Reflective i] {W Y : D} {g₁ g₂ : W ⟶ Y}
    {Q : C} {q : i.obj Y ⟶ Q} (hq_w : i.map g₁ ≫ q = i.map g₂ ≫ q)
    (hcC : IsColimit (Cofork.ofπ q hq_w)) :
    IsColimit (Cofork.ofπ
      (inv ((reflectorAdjunction i).counit.app Y) ≫ (reflector i).map q)
      (f := g₁) (g := g₂)
      (by
        rw [← assoc, comp_inv_reflector_counit i g₁, assoc, ← (reflector i).map_comp, hq_w,
          (reflector i).map_comp, ← assoc, ← comp_inv_reflector_counit i g₂, assoc])) := by
  have : PreservesColimitsOfShape WalkingParallelPair (reflector i) :=
    (reflectorAdjunction i).leftAdjoint_preservesColimits.preservesColimitsOfShape
  let ε := (reflectorAdjunction i).counit
  let hq_L : (reflector i).map (i.map g₁) ≫ (reflector i).map q =
      (reflector i).map (i.map g₂) ≫ (reflector i).map q := by
    rw [← (reflector i).map_comp, ← (reflector i).map_comp, hq_w]
  let hc_Lq : IsColimit (Cofork.ofπ ((reflector i).map q) hq_L) :=
    isColimitCoforkMapOfIsColimit (reflector i) hq_w hcC
  let liftCocone (s : Cofork g₁ g₂) :
      Cofork ((reflector i).map (i.map g₁)) ((reflector i).map (i.map g₂)) :=
    Cofork.ofπ (ε.app Y ≫ s.π) (by
      rw [← assoc, reflector_counit_naturality i g₁, assoc, s.condition, ← assoc,
        ← reflector_counit_naturality i g₂, assoc])
  refine Cofork.IsColimit.mk _
    (fun s ↦ hc_Lq.desc (liftCocone s))
    (fun s ↦ by
      have hfac : (reflector i).map q ≫ hc_Lq.desc (liftCocone s) = ε.app Y ≫ s.π :=
        hc_Lq.fac (liftCocone s) WalkingParallelPair.one
      change (inv (ε.app Y) ≫ (reflector i).map q) ≫ hc_Lq.desc (liftCocone s) = s.π
      rw [assoc, hfac, IsIso.inv_hom_id_assoc])
    (fun s u hu ↦ Cofork.IsColimit.hom_ext hc_Lq (by
      have hfac : (reflector i).map q ≫ hc_Lq.desc (liftCocone s) = ε.app Y ≫ s.π :=
        hc_Lq.fac (liftCocone s) WalkingParallelPair.one
      change (reflector i).map q ≫ u = (reflector i).map q ≫ hc_Lq.desc (liftCocone s)
      rw [hfac]
      have hu' : ε.app Y ≫ (inv (ε.app Y) ≫ (reflector i).map q) ≫ u = ε.app Y ≫ s.π :=
        ε.app Y ≫= hu
      rwa [← assoc, ← assoc, IsIso.hom_inv_id, id_comp] at hu'))

private lemma Reflective.isIso_reflector_desc_of_isColimit_cofork
    (i : D ⥤ C) [Reflective i]
    {W Y Z : D} {g₁ g₂ : W ⟶ Y} {f : Y ⟶ Z} (hf_w : g₁ ≫ f = g₂ ≫ f)
    (hcD : IsColimit (Cofork.ofπ f hf_w))
    {Q : C} {q : i.obj Y ⟶ Q} (hq_w : i.map g₁ ≫ q = i.map g₂ ≫ q)
    (hcC : IsColimit (Cofork.ofπ q hq_w))
    {m : Q ⟶ i.obj Z} (hqm : q ≫ m = i.map f) :
    IsIso ((reflector i).map m) := by
  let ε := (reflectorAdjunction i).counit
  let hcQ := Reflective.isColimitCoforkOfMap i hq_w hcC
  let e : (reflector i).obj Q ≅ Z := hcQ.coconePointUniqueUpToIso hcD
  have h_eq : (reflector i).map m ≫ ε.app Z = e.hom := by
    have hf1 : (inv (ε.app Y) ≫ (reflector i).map q) ≫ e.hom = f :=
      hcQ.fac (Cofork.ofπ f hf_w) WalkingParallelPair.one
    refine Cofork.IsColimit.hom_ext hcQ ?_
    change (inv (ε.app Y) ≫ (reflector i).map q) ≫ ((reflector i).map m ≫ ε.app Z) =
      (inv (ε.app Y) ≫ (reflector i).map q) ≫ e.hom
    rw [assoc, ← assoc ((reflector i).map q), ← (reflector i).map_comp, hqm,
      reflector_counit_naturality i f, IsIso.inv_hom_id_assoc, hf1]
  have : IsIso ((reflector i).map m ≫ ε.app Z) := by
    rw [h_eq]
    infer_instance
  exact IsIso.of_isIso_comp_right ((reflector i).map m) (ε.app Z)

/-- Any semi-localization `D` of a regular category `C` is a regular category. -/
theorem IsSemiLocalization.regular [Regular C] {i : D ⥤ C} [Reflective i]
    (hSL : IsSemiLocalization i) : Regular D := by
  have : HasFiniteLimits D := hasFiniteLimits_of_reflective i
  have : PreservesLimitsOfShape WalkingCospan i :=
    (reflectorAdjunction i).rightAdjoint_preservesLimits.preservesLimitsOfShape
  let ε := (reflectorAdjunction i).counit
  refine
    { hasCoequalizer_of_isKernelPair := fun hkp ↦ by
        have hkpC : IsKernelPair (i.map _) (i.map _) (i.map _) := hkp.map i
        have : HasCoequalizer (i.map _) (i.map _) :=
          Regular.hasCoequalizer_of_isKernelPair hkpC
        exact HasColimit.mk ⟨_, Reflective.isColimitCoforkOfMap i
          (coequalizer.condition _ _) (coequalizerIsCoequalizer _ _)⟩
      regularEpiIsStableUnderBaseChange := ⟨fun {X Y P Z f g f' g'} hsq hg ↦ by
        rw [MorphismProperty.regularEpi_iff] at hg ⊢
        have : IsRegularEpi g := hg
        have hrD : IsKernelPair g (Limits.pullback.fst g g) (Limits.pullback.snd g g) :=
          IsKernelPair.of_hasPullback g
        let hc_g : IsColimit (Cofork.ofπ g hrD.w) :=
          isColimitCoforkOfEffectiveEpi g _ (Limits.pullback.isLimit g g)
        have hrC : IsKernelPair (i.map g)
            (i.map (Limits.pullback.fst g g)) (i.map (Limits.pullback.snd g g)) :=
          hrD.map i
        have : HasCoequalizer (i.map (Limits.pullback.fst g g))
            (i.map (Limits.pullback.snd g g)) :=
          Regular.hasCoequalizer_of_isKernelPair hrC
        let q := coequalizer.π (i.map (Limits.pullback.fst g g))
          (i.map (Limits.pullback.snd g g))
        let m := coequalizer.desc (i.map g) hrC.w
        have hqm : q ≫ m = i.map g := coequalizer.π_desc _ _
        have hLm : IsIso ((reflector i).map m) :=
          Reflective.isIso_reflector_desc_of_isColimit_cofork i hrD.w hc_g
            (coequalizer.condition _ _) (coequalizerIsCoequalizer _ _) hqm
        let sq₁ := IsPullback.of_hasPullback (i.map f) m
        let sq₂ := IsPullback.of_hasPullback (Limits.pullback.snd (i.map f) m) q
        have sq_tot : IsPullback
            (Limits.pullback.fst (Limits.pullback.snd (i.map f) m) q ≫
              Limits.pullback.fst (i.map f) m)
            (Limits.pullback.snd (Limits.pullback.snd (i.map f) m) q)
            (i.map f) (i.map g) := by
          rw [← hqm]
          exact sq₂.paste_horiz sq₁
        have sq_i : IsPullback (i.map g') (i.map f') (i.map f) (i.map g) := hsq.flip.map i
        let eP : i.obj P ≅ Limits.pullback (Limits.pullback.snd (i.map f) m) q :=
          { hom := sq_tot.lift (i.map g') (i.map f') sq_i.w
            inv := sq_i.lift _ _ sq_tot.w
            hom_inv_id := sq_i.hom_ext (by simp) (by simp)
            inv_hom_id := sq_tot.hom_ext (by simp) (by simp) }
        have hLq' : IsRegularEpi
            ((reflector i).map (Limits.pullback.fst (Limits.pullback.snd (i.map f) m) q)) :=
          Reflective.isRegularEpi_reflector_map i _
        have : IsIso ((reflector i).map (Limits.pullback.fst (i.map f) m)) :=
          hSL sq₁ (i.obj_mem_essImage Z) hLm
        let e_src : P ≅ (reflector i).obj
            (Limits.pullback (Limits.pullback.snd (i.map f) m) q) :=
          (asIso (ε.app P)).symm ≪≫ (reflector i).mapIso eP
        let e_tgt : (reflector i).obj (Limits.pullback (i.map f) m) ≅ X :=
          asIso ((reflector i).map (Limits.pullback.fst (i.map f) m)) ≪≫ asIso (ε.app X)
        have h_arrow : e_src.symm.hom ≫ g' =
            (reflector i).map (Limits.pullback.fst (Limits.pullback.snd (i.map f) m) q) ≫
              e_tgt.hom := by
          dsimp [e_src, e_tgt, ε]
          rw [assoc, ← reflector_counit_naturality i g', ← assoc, ← (reflector i).map_comp,
            show eP.inv ≫ i.map g' = _ from sq_i.lift_fst _ _ sq_tot.w,
            (reflector i).map_comp, assoc]
        exact ⟨⟨RegularEpi.ofArrowIso (Arrow.isoMk e_src.symm e_tgt h_arrow) hLq'.getStruct⟩⟩⟩ }

end SemiLocalizationRegular

end CategoryTheory
