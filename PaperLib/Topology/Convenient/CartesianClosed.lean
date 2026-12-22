module

public import PaperLib.Topology.CompactOpen.CoreCompact
public import Mathlib.CategoryTheory.Monoidal.Closed.Cartesian
public import Mathlib.Topology.Category.CompactlyGenerated
public import Mathlib.Topology.Convenient.Category
public import TauCeti.Topology.Convenient.CompactlyGenerated
public import TauCeti.Topology.Convenient.HomSpace


/-!
# Probe-Generated Topologies, Cartesian Closedness, and Compactly Generated Products

Escardó--Lawson--Simpson probe-generated spaces, change of probe families, symmetric Cartesian
closedness of `ContinuousGeneratedByCat X` and `GeneratedByTopCat X`, quotient preservation under
$X$-products, and compact Hausdorff probes (`CompactlyGenerated`), including core-compact
Whitehead--Day--Kelly product theorems and compact-open hom comparisons extending
`TauCeti.Topology.Convenient.CompactlyGenerated` and `TauCeti.Topology.Convenient.HomSpace`.

## Main declarations

* `TopologicalSpace.generatedBy_le_generatedBy`, `Topology.WithGeneratedByTopology.changeProbes`,
  `Topology.IsGeneratedBy.trans`, `ContinuousGeneratedByCat.changeProbesFunctor`,
  `GeneratedByTopCat.changeProbesFunctor`, `GeneratedByTopCat.changeProbesEquivalence`: change of
  probe families and coreflection comparisons.
* `ContinuousGeneratedByCat.instMonoidalClosed`, `GeneratedByTopCat.instMonoidalClosed`,
  `ContinuousMap.generatedByCurryEquiv`, `Topology.WithGeneratedByTopology.prodMap`,
  `Topology.IsQuotientMap.withGeneratedByTopology_prodMap`: symmetric Cartesian closedness and
  quotient preservation by $X$-products.
* `CompactlyGenerated.equivGeneratedByTopCat`, `CompactlyGenerated.instMonoidalClosed`,
  `Topology.uCompactlyGeneratedSpace_prod_of_coreCompactSpace_left`,
  `Topology.uCompactlyGeneratedSpace_prod_of_coreCompactSpace_right`,
  `Topology.compactlyGeneratedSpace_prod_of_coreCompactSpace_left`,
  `Topology.compactlyGeneratedProductHomeomorph`,
  `Topology.ContinuousMapGeneratedBy.homeomorphContinuousMapOfCompactT2`: `CompactlyGenerated`,
  core-compact Whitehead--Day--Kelly products, and compact-open comparisons.

## References

* Markus Linckelmann, *The operad of Latin hypercubes*, arXiv:2402.19077 (2024) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open CategoryTheory MonoidalCategory Limits Topology

/-! ### 1. Change of Probe Families and Comparison of Coreflections -/

section ChangeProbes
universe v t t' u u'
variable {ι : Type t} {X : ι → Type u} [∀ i, TopologicalSpace (X i)]
  {κ : Type t'} {X' : κ → Type u'} [∀ j, TopologicalSpace (X' j)]
  {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]

/-- If every probe `X i` is `X'`-generated, then `generatedBy X ≤ generatedBy X'` on `Y`. -/
theorem TopologicalSpace.generatedBy_le_generatedBy (h : ∀ i, IsGeneratedBy X' (X i)) :
    generatedBy X (Y := Y) ≤ generatedBy X' (Y := Y) := by
  refine iSup₂_le fun i f ↦ ?_
  have := h i
  refine (coinduced_mono (f := f) (IsGeneratedBy.le_generatedBy (X := X') (Y := X i))).trans ?_
  change coinduced (⇑f) (⨆ (j : κ) (g : C(X' j, X i)), coinduced g _) ≤ _
  rw [coinduced_iSup]; refine iSup_le fun j ↦ ?_
  rw [coinduced_iSup]; refine iSup_le fun g ↦ ?_
  rw [coinduced_compose]; exact le_iSup₂_of_le j (f.comp g) le_rfl

/-- Open sets in `WithGeneratedByTopology X' Y` pull back to open sets in
`WithGeneratedByTopology X Y` when every `X i` is `X'`-generated. -/
theorem Topology.WithGeneratedByTopology.isOpen_of_forall_isGeneratedBy
    (h : ∀ i, IsGeneratedBy X' (X i)) {U : Set (WithGeneratedByTopology X' Y)} (hU : IsOpen U) :
    IsOpen ((equiv (X := X') (Y := Y)).symm ∘ equiv (X := X) (Y := Y) ⁻¹' U) := by
  rw [isOpen_iff] at hU ⊢
  intro i f; have := h i; exact (IsGeneratedBy.isOpen_iff X').mpr fun _ g ↦ hU (f.comp g)

/-- Continuous identity comparison `WithGeneratedByTopology X Y → WithGeneratedByTopology X' Y`. -/
def Topology.WithGeneratedByTopology.changeProbes (h : ∀ i, IsGeneratedBy X' (X i)) :
    C(WithGeneratedByTopology X Y, WithGeneratedByTopology X' Y) :=
  ⟨(equiv (X := X') (Y := Y)).symm ∘ equiv (X := X) (Y := Y),
    continuous_def.mpr fun _ hU ↦ isOpen_of_forall_isGeneratedBy h hU⟩

/-- Definitional unfolding of `Topology.WithGeneratedByTopology.changeProbes`. -/
theorem Topology.WithGeneratedByTopology.changeProbes_def (h : ∀ i, IsGeneratedBy X' (X i)) :
    changeProbes (Y := Y) h = ⟨(equiv (X := X') (Y := Y)).symm ∘ equiv (X := X) (Y := Y),
      continuous_def.mpr fun _ hU ↦ isOpen_of_forall_isGeneratedBy h hU⟩ := rfl

/-- Pointwise action of `Topology.WithGeneratedByTopology.changeProbes`. -/
@[simp, grind =] theorem Topology.WithGeneratedByTopology.changeProbes_apply
    (h : ∀ i, IsGeneratedBy X' (X i)) (y : WithGeneratedByTopology X Y) :
    changeProbes h y = (equiv (X := X') (Y := Y)).symm (equiv (X := X) (Y := Y) y) := rfl

/-- `WithGeneratedByTopology.changeProbes` commutes with the counits to `Y`. -/
@[simp] theorem Topology.WithGeneratedByTopology.counit_comp_changeProbes
    (h : ∀ i, IsGeneratedBy X' (X i)) : (counit X' Y).comp (changeProbes h) = counit X Y := by
  ext y; simp

/-- Every `X'`-continuous map `g : Y → Z` is `X`-continuous when every `X i` is `X'`-generated. -/
theorem Topology.ContinuousGeneratedBy.of_forall_isGeneratedBy (h : ∀ i, IsGeneratedBy X' (X i))
    {g : Y → Z} (hg : ContinuousGeneratedBy X' g) : ContinuousGeneratedBy X g := fun i f ↦ by
  have := h i; exact (IsGeneratedBy.continuous_iff X' _).mpr fun _ k ↦ hg (f.comp k)

/-- Canonical inclusion `ContinuousMapGeneratedBy X' Y Z → ContinuousMapGeneratedBy X Y Z`. -/
def Topology.ContinuousMapGeneratedBy.changeProbes (h : ∀ i, IsGeneratedBy X' (X i))
    (g : ContinuousMapGeneratedBy X' Y Z) : ContinuousMapGeneratedBy X Y Z :=
  ⟨g, g.prop.of_forall_isGeneratedBy h⟩

/-- Definitional unfolding of `Topology.ContinuousMapGeneratedBy.changeProbes`. -/
theorem Topology.ContinuousMapGeneratedBy.changeProbes_def (h : ∀ i, IsGeneratedBy X' (X i))
    (g : ContinuousMapGeneratedBy X' Y Z) :
    g.changeProbes h = ⟨g, g.prop.of_forall_isGeneratedBy h⟩ := rfl

/-- Pointwise evaluation of `Topology.ContinuousMapGeneratedBy.changeProbes`. -/
@[simp, grind =] theorem Topology.ContinuousMapGeneratedBy.changeProbes_apply
    (h : ∀ i, IsGeneratedBy X' (X i)) (g : ContinuousMapGeneratedBy X' Y Z) (y : Y) :
    g.changeProbes h y = g y := rfl

namespace ContinuousGeneratedByCat
/-- Faithful identity-on-objects functor from `X'`-continuous spaces to `X`-continuous spaces. -/
@[simps obj] def changeProbesFunctor (h : ∀ i, IsGeneratedBy X' (X i)) :
    ContinuousGeneratedByCat.{v} X' ⥤ ContinuousGeneratedByCat.{v} X :=
  { obj := fun A ↦ ContinuousGeneratedByCat.of A, map := fun g ↦ { hom := g.hom.changeProbes h } }

/-- Definitional unfolding of `ContinuousGeneratedByCat.changeProbesFunctor`. -/
theorem changeProbesFunctor_def (h : ∀ i, IsGeneratedBy X' (X i)) :
    changeProbesFunctor.{v} h =
      { obj := fun A ↦ ContinuousGeneratedByCat.of A
        map := fun g ↦ { hom := g.hom.changeProbes h } } := rfl

/-- Pointwise action of `ContinuousGeneratedByCat.changeProbesFunctor` on morphisms. -/
@[simp, grind =] theorem changeProbesFunctor_map_apply
    (h : ∀ i, IsGeneratedBy X' (X i)) {A B : ContinuousGeneratedByCat.{v} X'} (g : A ⟶ B) (a : A) :
    (changeProbesFunctor.{v} h).map g a = g a := rfl

/-- `ContinuousGeneratedByCat.changeProbesFunctor` is faithful. -/
instance instFaithfulChangeProbesFunctor (h : ∀ i, IsGeneratedBy X' (X i)) :
    (changeProbesFunctor.{v} h).Faithful where
  map_injective hfg :=
    ConcreteCategory.ext (DFunLike.ext _ _ fun y ↦ ConcreteCategory.congr_hom hfg y)
end ContinuousGeneratedByCat

/-- Transitivity of probe generation when every `X i` is `X'`-generated. -/
theorem Topology.IsGeneratedBy.trans (h : ∀ i, IsGeneratedBy X' (X i)) [IsGeneratedBy X Y] :
    IsGeneratedBy X' Y := IsGeneratedBy.iff_le_generatedBy.mpr <|
  (IsGeneratedBy.le_generatedBy (X := X)).trans (TopologicalSpace.generatedBy_le_generatedBy h)

namespace GeneratedByTopCat
/-- Full and faithful inclusion functor `GeneratedByTopCat X ⥤ GeneratedByTopCat X'`. -/
def changeProbesFunctor (h : ∀ i, IsGeneratedBy X' (X i)) :
    GeneratedByTopCat.{v} X ⥤ GeneratedByTopCat.{v} X' := ObjectProperty.ιOfLE fun _ hA ↦ hA.trans h

/-- Definitional unfolding of `GeneratedByTopCat.changeProbesFunctor`. -/
theorem changeProbesFunctor_def (h : ∀ i, IsGeneratedBy X' (X i)) :
    changeProbesFunctor.{v} h = ObjectProperty.ιOfLE fun _ hA ↦ hA.trans h := rfl

/-- Underlying `TopCat` object of `GeneratedByTopCat.changeProbesFunctor`. -/
@[simp] theorem changeProbesFunctor_obj_obj (h : ∀ i, IsGeneratedBy X' (X i))
    (A : GeneratedByTopCat.{v} X) : ((changeProbesFunctor.{v} h).obj A).obj = A.obj := rfl

/-- Underlying `TopCat` morphism of `GeneratedByTopCat.changeProbesFunctor`. -/
@[simp] theorem changeProbesFunctor_map_hom (h : ∀ i, IsGeneratedBy X' (X i))
    {A B : GeneratedByTopCat.{v} X} (f : A ⟶ B) :
    ((changeProbesFunctor.{v} h).map f).hom = f.hom := rfl

/-- `GeneratedByTopCat.changeProbesFunctor` is full. -/
instance instFullChangeProbesFunctor (h : ∀ i, IsGeneratedBy X' (X i)) :
    (changeProbesFunctor.{v} h).Full :=
  inferInstanceAs (ObjectProperty.ιOfLE _).Full

/-- `GeneratedByTopCat.changeProbesFunctor` is faithful. -/
instance instFaithfulChangeProbesFunctor (h : ∀ i, IsGeneratedBy X' (X i)) :
    (changeProbesFunctor.{v} h).Faithful :=
  inferInstanceAs (ObjectProperty.ιOfLE _).Faithful
end GeneratedByTopCat

/-- Generation-equivalent probe families induce the exact same generated topology on `Y`. -/
theorem TopologicalSpace.generatedBy_eq_generatedBy (h₁ : ∀ i, IsGeneratedBy X' (X i))
    (h₂ : ∀ j, IsGeneratedBy X (X' j)) : generatedBy X (Y := Y) = generatedBy X' (Y := Y) :=
  le_antisymm (generatedBy_le_generatedBy h₁) (generatedBy_le_generatedBy h₂)

/-- Homeomorphism `WithGeneratedByTopology X Y ≃ₜ WithGeneratedByTopology X' Y` induced by
generation-equivalent probe families. -/
def Topology.WithGeneratedByTopology.changeProbesHomeomorph (h₁ : ∀ i, IsGeneratedBy X' (X i))
    (h₂ : ∀ j, IsGeneratedBy X (X' j)) :
    WithGeneratedByTopology X Y ≃ₜ WithGeneratedByTopology X' Y :=
  { toFun := changeProbes h₁, invFun := changeProbes h₂,
    left_inv := fun _ ↦ by simp, right_inv := fun _ ↦ by simp }

/-- Definitional unfolding of `Topology.WithGeneratedByTopology.changeProbesHomeomorph`. -/
theorem Topology.WithGeneratedByTopology.changeProbesHomeomorph_def
    (h₁ : ∀ i, IsGeneratedBy X' (X i)) (h₂ : ∀ j, IsGeneratedBy X (X' j)) :
    changeProbesHomeomorph (Y := Y) h₁ h₂ =
      { toFun := changeProbes h₁, invFun := changeProbes h₂,
        left_inv := fun _ ↦ by simp, right_inv := fun _ ↦ by simp } := rfl

/-- Forward evaluation of `Topology.WithGeneratedByTopology.changeProbesHomeomorph`. -/
@[simp, grind =] theorem Topology.WithGeneratedByTopology.changeProbesHomeomorph_apply
    (h₁ : ∀ i, IsGeneratedBy X' (X i)) (h₂ : ∀ j, IsGeneratedBy X (X' j))
    (y : WithGeneratedByTopology X Y) : changeProbesHomeomorph h₁ h₂ y = changeProbes h₁ y := rfl

/-- Inverse evaluation of `Topology.WithGeneratedByTopology.changeProbesHomeomorph`. -/
@[simp, grind =] theorem Topology.WithGeneratedByTopology.changeProbesHomeomorph_symm_apply
    (h₁ : ∀ i, IsGeneratedBy X' (X i)) (h₂ : ∀ j, IsGeneratedBy X (X' j))
    (y : WithGeneratedByTopology X' Y) :
    (changeProbesHomeomorph h₁ h₂).symm y = changeProbes h₂ y := rfl

/-- Generation-equivalent probe families have the same probe-continuous maps `Y → Z`. -/
theorem Topology.continuousGeneratedBy_iff_of_forall_isGeneratedBy
    (h₁ : ∀ i, IsGeneratedBy X' (X i)) (h₂ : ∀ j, IsGeneratedBy X (X' j)) {g : Y → Z} :
    ContinuousGeneratedBy X g ↔ ContinuousGeneratedBy X' g :=
  ⟨fun hg ↦ hg.of_forall_isGeneratedBy h₂, fun hg ↦ hg.of_forall_isGeneratedBy h₁⟩

/-- Generation-equivalent probe families generate the exact same topological spaces. -/
theorem Topology.isGeneratedBy_iff_of_forall_isGeneratedBy (h₁ : ∀ i, IsGeneratedBy X' (X i))
    (h₂ : ∀ j, IsGeneratedBy X (X' j)) : IsGeneratedBy X Y ↔ IsGeneratedBy X' Y :=
  ⟨fun hY ↦ hY.trans h₁, fun hY ↦ hY.trans h₂⟩

/-- Equivalence `GeneratedByTopCat X ≌ GeneratedByTopCat X'` for generation-equivalent probes. -/
@[simps] def GeneratedByTopCat.changeProbesEquivalence (h₁ : ∀ i, IsGeneratedBy X' (X i))
    (h₂ : ∀ j, IsGeneratedBy X (X' j)) : GeneratedByTopCat.{v} X ≌ GeneratedByTopCat.{v} X' :=
  { functor := changeProbesFunctor h₁, inverse := changeProbesFunctor h₂,
    unitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ rfl),
    counitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ rfl) }

/-- Definitional unfolding of `GeneratedByTopCat.changeProbesEquivalence`. -/
theorem GeneratedByTopCat.changeProbesEquivalence_def (h₁ : ∀ i, IsGeneratedBy X' (X i))
    (h₂ : ∀ j, IsGeneratedBy X (X' j)) : changeProbesEquivalence.{v} h₁ h₂ =
      { functor := changeProbesFunctor h₁, inverse := changeProbesFunctor h₂,
        unitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ rfl),
        counitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ rfl) } := rfl
end ChangeProbes

/-! ### 2. Symmetric Cartesian Closedness of `ContinuousGeneratedByCat` and `GeneratedByTopCat` -/

section ConvenientCartesianClosed
universe v v' t u
variable {ι : Type t} {X : ι → Type u} [∀ i, TopologicalSpace (X i)]

/-- Pairing of two `X`-continuous maps into a Tychonoff product is `X`-continuous. -/
theorem Topology.ContinuousGeneratedBy.prodMk {T Y Z : Type*} [TopologicalSpace T]
    [TopologicalSpace Y] [TopologicalSpace Z] {f : T → Y} {g : T → Z}
    (hf : ContinuousGeneratedBy X f) (hg : ContinuousGeneratedBy X g) :
    ContinuousGeneratedBy X (fun t ↦ (f t, g t)) := fun _ p ↦ (hf p).prodMk (hg p)

/-- Product map of two `X`-continuous maps between Tychonoff products is `X`-continuous. -/
theorem Topology.ContinuousGeneratedBy.prodMap {A B C D : Type*} [TopologicalSpace A]
    [TopologicalSpace B] [TopologicalSpace C] [TopologicalSpace D] {f : A → B} {g : C → D}
    (hf : ContinuousGeneratedBy X f) (hg : ContinuousGeneratedBy X g) :
    ContinuousGeneratedBy X (Prod.map f g) :=
  (hf.comp continuous_fst.continuousGeneratedBy).prodMk
    (hg.comp continuous_snd.continuousGeneratedBy)

/-- Pointwise extensionality for morphisms in `ContinuousGeneratedByCat X`. -/
@[ext] theorem ContinuousGeneratedByCat.hom_ext {Y Z : ContinuousGeneratedByCat.{v} X}
    {f g : Y ⟶ Z} (h : ∀ y : Y, f y = g y) : f = g := ConcreteCategory.ext (DFunLike.ext _ _ h)

/-- Homeomorphism `WithGeneratedByTopology X A ≃ₜ WithGeneratedByTopology X B` from `A ≃ₜ B`. -/
def Topology.WithGeneratedByTopology.congrHomeomorph (X : ι → Type u)
    [∀ i, TopologicalSpace (X i)] {A : Type v} {B : Type v'}
    [TopologicalSpace A] [TopologicalSpace B] (e : A ≃ₜ B) :
    WithGeneratedByTopology X A ≃ₜ WithGeneratedByTopology X B :=
  { toFun := e.continuous.continuousGeneratedBy.continuousMap,
    invFun := e.symm.continuous.continuousGeneratedBy.continuousMap,
    left_inv := fun _ ↦ (equiv (X := X)).injective (by simp),
    right_inv := fun _ ↦ (equiv (X := X)).injective (by simp) }

/-- Forward evaluation of `Topology.WithGeneratedByTopology.congrHomeomorph`. -/
@[simp, grind =] theorem Topology.WithGeneratedByTopology.congrHomeomorph_apply (X : ι → Type u)
    [∀ i, TopologicalSpace (X i)] {A : Type v} {B : Type v'}
    [TopologicalSpace A] [TopologicalSpace B] (e : A ≃ₜ B) (a : WithGeneratedByTopology X A) :
    congrHomeomorph X e a = equiv.symm (e (equiv a)) := rfl

/-- Inverse evaluation of `Topology.WithGeneratedByTopology.congrHomeomorph`. -/
@[simp, grind =] theorem Topology.WithGeneratedByTopology.congrHomeomorph_symm_apply
    (X : ι → Type u) [∀ i, TopologicalSpace (X i)] {A : Type v} {B : Type v'}
    [TopologicalSpace A] [TopologicalSpace B] (e : A ≃ₜ B) (b : WithGeneratedByTopology X B) :
    (congrHomeomorph X e).symm b = equiv.symm (e.symm (equiv b)) := rfl

namespace ContinuousGeneratedByCat
/-- Monoidal structure on `ContinuousGeneratedByCat X` given by Tychonoff products and `PUnit`. -/
instance instMonoidalCategory :
    MonoidalCategory (ContinuousGeneratedByCat.{v} X) where
  tensorObj Y Z := ContinuousGeneratedByCat.of (Y × Z)
  whiskerLeft _ {_ _} f :=
    ContinuousGeneratedByCat.homMk (Prod.map id f) (ContinuousGeneratedBy.id.prodMap f.hom.prop)
  whiskerRight {_ _} f _ :=
    ContinuousGeneratedByCat.homMk (Prod.map f id) (f.hom.prop.prodMap ContinuousGeneratedBy.id)
  tensorHom f g := ContinuousGeneratedByCat.homMk (Prod.map f g) (f.hom.prop.prodMap g.hom.prop)
  tensorUnit := ContinuousGeneratedByCat.of PUnit.{v + 1}
  associator Y Z W :=
    { hom := ContinuousGeneratedByCat.homMk (Homeomorph.prodAssoc Y Z W)
        (Homeomorph.continuous _).continuousGeneratedBy
      inv := ContinuousGeneratedByCat.homMk (Homeomorph.prodAssoc Y Z W).symm
        (Homeomorph.continuous _).continuousGeneratedBy }
  leftUnitor Y :=
    { hom := ContinuousGeneratedByCat.homMk Prod.snd continuous_snd.continuousGeneratedBy
      inv := ContinuousGeneratedByCat.homMk (fun y : Y ↦ (PUnit.unit, y))
        (continuous_const.prodMk continuous_id).continuousGeneratedBy }
  rightUnitor _ :=
    { hom := ContinuousGeneratedByCat.homMk Prod.fst continuous_fst.continuousGeneratedBy
      inv := ContinuousGeneratedByCat.homMk (fun y ↦ (y, PUnit.unit))
        (continuous_id.prodMk continuous_const).continuousGeneratedBy }

/-- Underlying carrier of a tensor product in `ContinuousGeneratedByCat X`. -/
@[simp, grind =] theorem tensorObj_carrier
    (Y Z : ContinuousGeneratedByCat.{v} X) :
    (Y ⊗ Z : ContinuousGeneratedByCat.{v} X).carrier = (Y × Z) := rfl

/-- Underlying carrier of the tensor unit in `ContinuousGeneratedByCat X`. -/
@[simp, grind =] theorem tensorUnit_carrier :
    (𝟙_ (ContinuousGeneratedByCat.{v} X)).carrier = PUnit.{v + 1} := rfl

/-- Cartesian monoidal category structure on `ContinuousGeneratedByCat X`. -/
instance instCartesianMonoidalCategory :
    CartesianMonoidalCategory (ContinuousGeneratedByCat.{v} X) where
  isTerminalTensorUnit := IsTerminal.ofUniqueHom
    (fun _ ↦ ContinuousGeneratedByCat.homMk (fun _ ↦ PUnit.unit)
      continuous_const.continuousGeneratedBy) (fun _ _ ↦ by ext; rfl)
  fst _ _ := ContinuousGeneratedByCat.homMk Prod.fst continuous_fst.continuousGeneratedBy
  snd _ _ := ContinuousGeneratedByCat.homMk Prod.snd continuous_snd.continuousGeneratedBy
  tensorProductIsBinaryProduct _ _ := BinaryFan.IsLimit.mk _
    (fun {_} f g ↦ ContinuousGeneratedByCat.homMk (fun t ↦ (f t, g t))
      (f.hom.prop.prodMk g.hom.prop)) (fun _ _ ↦ by ext; rfl) (fun _ _ ↦ by ext; rfl)
    (fun {_} _ _ _ hf hg ↦ by
      ext t; exact Prod.ext (ConcreteCategory.congr_hom hf t) (ConcreteCategory.congr_hom hg t))

/-- Pointwise evaluation of the first product projection in `ContinuousGeneratedByCat X`. -/
@[simp, grind =] theorem fst_apply (Y Z : ContinuousGeneratedByCat.{v} X)
    (p : Y × Z) : dsimp% (CartesianMonoidalCategory.fst Y Z : (Y ⊗ Z) ⟶ Y) p = p.1 := rfl

/-- Pointwise evaluation of the second product projection in `ContinuousGeneratedByCat X`. -/
@[simp, grind =] theorem snd_apply (Y Z : ContinuousGeneratedByCat.{v} X)
    (p : Y × Z) : dsimp% (CartesianMonoidalCategory.snd Y Z : (Y ⊗ Z) ⟶ Z) p = p.2 := rfl

/-- Braided monoidal structure on `ContinuousGeneratedByCat X`. -/
instance instBraidedCategory :
    BraidedCategory (ContinuousGeneratedByCat.{v} X) := .ofCartesianMonoidalCategory

/-- Symmetric monoidal structure on `ContinuousGeneratedByCat X`. -/
instance instSymmetricCategory :
    SymmetricCategory (ContinuousGeneratedByCat.{v} X) :=
  CartesianMonoidalCategory.toSymmetricCategory

/-- `ContinuousGeneratedByCat X` is complete (`HasLimits`). -/
instance instHasLimits :
    HasLimits (ContinuousGeneratedByCat.{v} X) :=
  Adjunction.has_limits_of_equivalence (ContinuousGeneratedByCat.toGeneratedByTopCat.{v} (X := X))

/-- `ContinuousGeneratedByCat X` is cocomplete (`HasColimits`). -/
instance instHasColimits :
    HasColimits (ContinuousGeneratedByCat.{v} X) :=
  Adjunction.has_colimits_of_equivalence
    (ContinuousGeneratedByCat.toGeneratedByTopCat.{v} (X := X))
end ContinuousGeneratedByCat

namespace GeneratedByTopCat
/-- Chosen terminal object `GeneratedByTopCat.of PUnit` in `GeneratedByTopCat X`. -/
def isTerminalPUnit : IsTerminal (GeneratedByTopCat.of (X := X) PUnit.{v + 1}) :=
  IsTerminal.ofUniqueHom
    (fun _ ↦ ObjectProperty.homMk (TopCat.ofHom ⟨fun _ ↦ PUnit.unit, continuous_const⟩))
    (fun _ _ ↦ by ext)

/-- Chosen binary product fan in `GeneratedByTopCat X` with apex `Y ×_X Z`. -/
def prodBinaryFan (Y Z : GeneratedByTopCat.{v} X) : BinaryFan Y Z :=
  BinaryFan.mk (P := GeneratedByTopCat.of (WithGeneratedByTopology X (Y × Z)))
    (ObjectProperty.homMk (TopCat.ofHom ⟨Prod.fst ∘ WithGeneratedByTopology.equiv (X := X),
      continuous_fst.comp WithGeneratedByTopology.continuous_equiv⟩))
    (ObjectProperty.homMk (TopCat.ofHom ⟨Prod.snd ∘ WithGeneratedByTopology.equiv (X := X),
      continuous_snd.comp WithGeneratedByTopology.continuous_equiv⟩))

/-- Limit witness for `GeneratedByTopCat.prodBinaryFan Y Z`. -/
def prodBinaryFanIsLimit (Y Z : GeneratedByTopCat.{v} X) :
    IsLimit (prodBinaryFan Y Z) :=
  BinaryFan.IsLimit.mk _
    (fun {T} f g ↦ ObjectProperty.homMk (TopCat.ofHom
      ⟨(WithGeneratedByTopology.equiv (X := X) (Y := Y × Z)).symm ∘ fun t : T ↦ (f.hom t, g.hom t),
        (IsGeneratedBy.equiv_symm_comp_continuous_iff (X := X) _).mpr
          (f.hom.hom.continuous.prodMk g.hom.hom.continuous)⟩))
    (fun f g ↦ InducedCategory.hom_ext <| TopCat.ext fun t ↦ congr_arg Prod.fst
      ((WithGeneratedByTopology.equiv (X := X) (Y := Y × Z)).apply_symm_apply (f.hom t, g.hom t)))
    (fun f g ↦ InducedCategory.hom_ext <| TopCat.ext fun t ↦ congr_arg Prod.snd
      ((WithGeneratedByTopology.equiv (X := X) (Y := Y × Z)).apply_symm_apply (f.hom t, g.hom t)))
    (fun {_} f g m hf hg ↦ InducedCategory.hom_ext <| TopCat.ext fun t ↦ by
      have h1 : (WithGeneratedByTopology.equiv (X := X) (Y := Y × Z) (m.hom t)).1 = f.hom t :=
        ConcreteCategory.congr_hom (congr_arg InducedCategory.Hom.hom hf) t
      have h2 : (WithGeneratedByTopology.equiv (X := X) (Y := Y × Z) (m.hom t)).2 = g.hom t :=
        ConcreteCategory.congr_hom (congr_arg InducedCategory.Hom.hom hg) t
      change m.hom t = (WithGeneratedByTopology.equiv (X := X) (Y := Y × Z)).symm (f.hom t, g.hom t)
      exact (WithGeneratedByTopology.equiv (X := X) (Y := Y × Z)).injective
        ((Prod.ext h1 h2).trans
          ((WithGeneratedByTopology.equiv (X := X) (Y := Y × Z)).apply_symm_apply _).symm))

/-- Cartesian monoidal structure on `GeneratedByTopCat X` with binary product `Y ×_X Z`. -/
instance instCartesianMonoidalCategory :
    CartesianMonoidalCategory (GeneratedByTopCat.{v} X) :=
  .ofChosenFiniteProducts ⟨_, isTerminalPUnit⟩
    (fun Y Z ↦ ⟨prodBinaryFan Y Z, prodBinaryFanIsLimit Y Z⟩)

/-- Braided monoidal structure on `GeneratedByTopCat X`. -/
instance instBraidedCategory :
    BraidedCategory (GeneratedByTopCat.{v} X) := .ofCartesianMonoidalCategory

/-- Symmetric monoidal structure on `GeneratedByTopCat X`. -/
instance instSymmetricCategory :
    SymmetricCategory (GeneratedByTopCat.{v} X) := CartesianMonoidalCategory.toSymmetricCategory

/-- Underlying `TopCat` object of a tensor product in `GeneratedByTopCat X`. -/
@[simp] theorem tensorObj_obj (Y Z : GeneratedByTopCat.{v} X) :
    (Y ⊗ Z : GeneratedByTopCat.{v} X).obj = TopCat.of (WithGeneratedByTopology X (Y × Z)) := rfl

/-- Underlying `TopCat` object of the tensor unit in `GeneratedByTopCat X`. -/
@[simp] theorem tensorUnit_obj :
    (𝟙_ (GeneratedByTopCat.{v} X)).obj = TopCat.of PUnit.{v + 1} := rfl

/-- Pointwise evaluation of the first product projection in `GeneratedByTopCat X`. -/
@[simp, grind =] theorem fst_hom_apply (Y Z : GeneratedByTopCat.{v} X)
    (p : WithGeneratedByTopology X (Y × Z)) : dsimp% (CartesianMonoidalCategory.fst Y Z).hom p =
      (WithGeneratedByTopology.equiv (X := X) (Y := Y × Z) p).1 := rfl

/-- Pointwise evaluation of the second product projection in `GeneratedByTopCat X`. -/
@[simp, grind =] theorem snd_hom_apply (Y Z : GeneratedByTopCat.{v} X)
    (p : WithGeneratedByTopology X (Y × Z)) : dsimp% (CartesianMonoidalCategory.snd Y Z).hom p =
      (WithGeneratedByTopology.equiv (X := X) (Y := Y × Z) p).2 := rfl
end GeneratedByTopCat

/-- Induced continuous map `A ×_X C → B ×_X D` between `X`-generated binary products. -/
def Topology.WithGeneratedByTopology.prodMap {A B C D : Type*} [TopologicalSpace A]
    [TopologicalSpace B] [TopologicalSpace C] [TopologicalSpace D]
    (X : ι → Type u) [∀ i, TopologicalSpace (X i)] (p : A → B) (q : C → D)
    (hp : Continuous p) (hq : Continuous q) :
    C(WithGeneratedByTopology X (A × C), WithGeneratedByTopology X (B × D)) :=
  (hp.prodMap hq).continuousGeneratedBy.continuousMap

/-- Definitional unfolding of `Topology.WithGeneratedByTopology.prodMap`. -/
theorem Topology.WithGeneratedByTopology.prodMap_def {A B C D : Type*} [TopologicalSpace A]
    [TopologicalSpace B] [TopologicalSpace C] [TopologicalSpace D]
    (X : ι → Type u) [∀ i, TopologicalSpace (X i)] (p : A → B) (q : C → D)
    (hp : Continuous p) (hq : Continuous q) :
    prodMap X p q hp hq = (hp.prodMap hq).continuousGeneratedBy.continuousMap := rfl

/-- Pointwise evaluation of `Topology.WithGeneratedByTopology.prodMap`. -/
@[simp, grind =] theorem Topology.WithGeneratedByTopology.prodMap_apply {A B C D : Type*}
    [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C] [TopologicalSpace D]
    (X : ι → Type u) [∀ i, TopologicalSpace (X i)] (p : A → B) (q : C → D)
    (hp : Continuous p) (hq : Continuous q) (x : WithGeneratedByTopology X (A × C)) :
    prodMap X p q hp hq x =
      (equiv (X := X) (Y := B × D)).symm (Prod.map p q (equiv (X := X) (Y := A × C) x)) := rfl

section EscardoLawsonSimpsonClosed
variable [∀ i, LocallyCompactSpace (X i)] [∀ i j, IsGeneratedBy X (X i × X j)]

namespace ContinuousGeneratedByCat
/-- Internal hom functor on `ContinuousGeneratedByCat X` sending `Z` to `C_X(Y, Z)`. -/
def ihomFunctor (Y : ContinuousGeneratedByCat.{v} X) :
    ContinuousGeneratedByCat.{v} X ⥤ ContinuousGeneratedByCat.{v} X :=
  { obj := fun Z ↦ ContinuousGeneratedByCat.of (ContinuousMapGeneratedBy X Y Z),
    map := fun g ↦ { hom := g.hom.postcomp } }

/-- Definitional unfolding of `ContinuousGeneratedByCat.ihomFunctor`. -/
theorem ihomFunctor_def (Y : ContinuousGeneratedByCat.{v} X) :
    ihomFunctor Y =
      { obj := fun Z ↦ ContinuousGeneratedByCat.of (ContinuousMapGeneratedBy X Y Z)
        map := fun g ↦ { hom := g.hom.postcomp } } := rfl

/-- Underlying carrier of `(ContinuousGeneratedByCat.ihomFunctor Y).obj Z`. -/
@[simp, grind =] theorem ihomFunctor_obj_carrier
    (Y Z : ContinuousGeneratedByCat.{v} X) :
    ((ihomFunctor Y).obj Z).carrier = ContinuousMapGeneratedBy X Y Z := rfl

/-- Elements of `(ContinuousGeneratedByCat.ihomFunctor Y).obj Z` coerce to functions `Y → Z`. -/
instance instFunLikeIhomFunctorObj
    (Y Z : ContinuousGeneratedByCat.{v} X) : FunLike ((ihomFunctor Y).obj Z) Y Z :=
  inferInstanceAs (FunLike (ContinuousMapGeneratedBy X Y Z) Y Z)

/-- Pointwise action of `(ContinuousGeneratedByCat.ihomFunctor Y).map g`. -/
@[simp, grind =] theorem ihomFunctor_map_apply
    (Y : ContinuousGeneratedByCat.{v} X) {Z₁ Z₂ : ContinuousGeneratedByCat.{v} X} (g : Z₁ ⟶ Z₂)
    (f : (ihomFunctor Y).obj Z₁) (y : Y) : dsimp% ((ihomFunctor Y).map g f) y = g (f y) := rfl

/-- Currying unit `𝟭 ⟶ (Y ⊗ -) ⋙ ihomFunctor Y` on `ContinuousGeneratedByCat X`. -/
def ihomUnit (Y : ContinuousGeneratedByCat.{v} X) :
    𝟭 (ContinuousGeneratedByCat.{v} X) ⟶ tensorLeft Y ⋙ ihomFunctor Y :=
  { app := fun _ ↦ { hom := ContinuousMapGeneratedBy.curryEquiv .id } }

/-- Definitional unfolding of `ContinuousGeneratedByCat.ihomUnit`. -/
theorem ihomUnit_def (Y : ContinuousGeneratedByCat.{v} X) :
    ihomUnit Y = { app := fun _ ↦ { hom := ContinuousMapGeneratedBy.curryEquiv .id } } := rfl

/-- Pointwise evaluation of `ContinuousGeneratedByCat.ihomUnit`. -/
@[simp, grind =] theorem ihomUnit_app_apply
    (Y Z : ContinuousGeneratedByCat.{v} X) (z : Z) (y : Y) :
    (dsimp% ((ihomUnit Y).app Z) z) y = (y, z) := rfl

/-- Evaluation counit `ihomFunctor Y ⋙ (Y ⊗ -) ⟶ 𝟭` on `ContinuousGeneratedByCat X`. -/
def ihomCounit (Y : ContinuousGeneratedByCat.{v} X) :
    ihomFunctor Y ⋙ tensorLeft Y ⟶ 𝟭 (ContinuousGeneratedByCat.{v} X) :=
  { app := fun _ ↦ { hom := ContinuousMapGeneratedBy.ev } }

/-- Definitional unfolding of `ContinuousGeneratedByCat.ihomCounit`. -/
theorem ihomCounit_def (Y : ContinuousGeneratedByCat.{v} X) :
    ihomCounit Y = { app := fun _ ↦ { hom := ContinuousMapGeneratedBy.ev } } := rfl

/-- Pointwise evaluation of `ContinuousGeneratedByCat.ihomCounit`. -/
@[simp, grind =] theorem ihomCounit_app_apply
    (Y Z : ContinuousGeneratedByCat.{v} X)
    (p : (Y ⊗ (ihomFunctor Y).obj Z : ContinuousGeneratedByCat.{v} X)) :
    dsimp% ((ihomCounit Y).app Z) p = p.2 p.1 := rfl

/-- Tensor-hom adjunction `tensorLeft Y ⊣ ihomFunctor Y` on `ContinuousGeneratedByCat X`. -/
def tensorProductAdjunction (Y : ContinuousGeneratedByCat.{v} X) :
    tensorLeft Y ⊣ ihomFunctor Y := { unit := ihomUnit Y, counit := ihomCounit Y }

/-- Definitional unfolding of `ContinuousGeneratedByCat.tensorProductAdjunction`. -/
theorem tensorProductAdjunction_def (Y : ContinuousGeneratedByCat.{v} X) :
    tensorProductAdjunction Y = { unit := ihomUnit Y, counit := ihomCounit Y } := rfl

/-- **Escardó--Lawson--Simpson theorem** for $\mathbf{Top}_X$: `ContinuousGeneratedByCat X` is
Cartesian closed (`MonoidalClosed`) when probes are locally compact with `X`-generated products. -/
instance instMonoidalClosed :
    MonoidalClosed (ContinuousGeneratedByCat.{v} X) where
  closed Y := { rightAdj := ihomFunctor Y, adj := tensorProductAdjunction Y }
end ContinuousGeneratedByCat

/-- Exponential currying bijection `C(Y ×_X Z, T) ≃ C(Z, k_X(C_X(Y, T)))` for `X`-generated `Z`. -/
def ContinuousMap.generatedByCurryEquiv {Y Z T : Type*} [TopologicalSpace Y]
    [TopologicalSpace Z] [TopologicalSpace T] [IsGeneratedBy X Z] :
    C(WithGeneratedByTopology X (Y × Z), T) ≃
      C(Z, WithGeneratedByTopology X (ContinuousMapGeneratedBy X Y T)) where
  toFun g :=
    let gX := ContinuousMapGeneratedBy.comp ⟨g, g.continuous.continuousGeneratedBy⟩
      (WithGeneratedByTopology.equivSymmAsContinuousMapGeneratedBy X (Y × Z))
    ⟨WithGeneratedByTopology.equiv.symm ∘ ContinuousMapGeneratedBy.curryEquiv gX,
      (IsGeneratedBy.equiv_symm_comp_continuous_iff (X := X) _).mpr <|
        (IsGeneratedBy.continuous_iff X _).mpr (ContinuousMapGeneratedBy.curryEquiv gX).prop⟩
  invFun h :=
    let hX := ContinuousMapGeneratedBy.comp
      (WithGeneratedByTopology.equivAsContinuousMapGeneratedBy X _)
      ⟨h, h.continuous.continuousGeneratedBy⟩
    ⟨ContinuousMapGeneratedBy.curryEquiv.symm hX ∘ WithGeneratedByTopology.equiv,
      (IsGeneratedBy.continuous_iff X _).mpr fun _ f ↦
        (ContinuousMapGeneratedBy.curryEquiv.symm hX).prop
          ⟨WithGeneratedByTopology.equiv ∘ f,
            WithGeneratedByTopology.continuous_equiv.comp f.continuous⟩⟩
  left_inv g := by ext p; exact congr_arg g (WithGeneratedByTopology.equiv.symm_apply_apply p)
  right_inv h := by
    ext z; apply (WithGeneratedByTopology.equiv (X := X)).injective
    change WithGeneratedByTopology.equiv (WithGeneratedByTopology.equiv.symm _) =
      WithGeneratedByTopology.equiv (h z)
    rw [Equiv.apply_symm_apply]; ext; rfl

/-- Definitional unfolding of `ContinuousMap.generatedByCurryEquiv`. -/
theorem ContinuousMap.generatedByCurryEquiv_def {Y Z T : Type*} [TopologicalSpace Y]
    [TopologicalSpace Z] [TopologicalSpace T] [IsGeneratedBy X Z]
    (g : C(WithGeneratedByTopology X (Y × Z), T)) :
    ⇑(generatedByCurryEquiv (X := X) g) = WithGeneratedByTopology.equiv.symm ∘
      ContinuousMapGeneratedBy.curryEquiv
        (ContinuousMapGeneratedBy.comp ⟨g, g.continuous.continuousGeneratedBy⟩
          (WithGeneratedByTopology.equivSymmAsContinuousMapGeneratedBy X (Y × Z))) := rfl

/-- Forward evaluation of `ContinuousMap.generatedByCurryEquiv`. -/
@[simp, grind =] theorem ContinuousMap.generatedByCurryEquiv_apply_apply {Y Z T : Type*}
    [TopologicalSpace Y] [TopologicalSpace Z] [TopologicalSpace T] [IsGeneratedBy X Z]
    (g : C(WithGeneratedByTopology X (Y × Z), T)) (z : Z) (y : Y) :
    (WithGeneratedByTopology.equiv (X := X) (generatedByCurryEquiv (X := X) g z)) y =
      g ((WithGeneratedByTopology.equiv (X := X) (Y := Y × Z)).symm (y, z)) := rfl

/-- Inverse evaluation of `ContinuousMap.generatedByCurryEquiv`. -/
@[simp, grind =] theorem ContinuousMap.generatedByCurryEquiv_symm_apply {Y Z T : Type*}
    [TopologicalSpace Y] [TopologicalSpace Z] [TopologicalSpace T] [IsGeneratedBy X Z]
    (h : C(Z, WithGeneratedByTopology X (ContinuousMapGeneratedBy X Y T)))
    (p : WithGeneratedByTopology X (Y × Z)) :
    (generatedByCurryEquiv (X := X)).symm h p = (WithGeneratedByTopology.equiv (X := X)
      (h (WithGeneratedByTopology.equiv (X := X) (Y := Y × Z) p).2))
      (WithGeneratedByTopology.equiv (X := X) (Y := Y × Z) p).1 := rfl

namespace GeneratedByTopCat
/-- Internal hom functor on `GeneratedByTopCat X` sending `T` to `k_X(C_X(Y, T))`. -/
@[simps obj] def ihomFunctor (Y : GeneratedByTopCat.{v} X) :
    GeneratedByTopCat.{v} X ⥤ GeneratedByTopCat.{v} X where
  obj T := GeneratedByTopCat.of (WithGeneratedByTopology X (ContinuousMapGeneratedBy X Y T))
  map g := ObjectProperty.homMk (TopCat.ofHom
    ((ContinuousMapGeneratedBy.postcomp
      ⟨g.hom.hom, g.hom.hom.continuous.continuousGeneratedBy⟩).prop.continuousMap))

/-- Definitional unfolding of `GeneratedByTopCat.ihomFunctor`. -/
theorem ihomFunctor_def (Y : GeneratedByTopCat.{v} X) : ihomFunctor Y =
    { obj := fun T ↦
        GeneratedByTopCat.of (WithGeneratedByTopology X (ContinuousMapGeneratedBy X Y T)),
      map := fun g ↦ ObjectProperty.homMk (TopCat.ofHom
        ((ContinuousMapGeneratedBy.postcomp
          ⟨g.hom.hom, g.hom.hom.continuous.continuousGeneratedBy⟩).prop.continuousMap)) } := rfl

/-- Pointwise evaluation of `(GeneratedByTopCat.ihomFunctor Y).map g`. -/
@[simp, grind =] theorem ihomFunctor_map_hom_apply (Y : GeneratedByTopCat.{v} X)
    {T₁ T₂ : GeneratedByTopCat.{v} X} (g : T₁ ⟶ T₂)
    (f : WithGeneratedByTopology X (ContinuousMapGeneratedBy X Y T₁)) (y : Y) :
    (WithGeneratedByTopology.equiv (X := X)
      (Y := ContinuousMapGeneratedBy X Y T₂) (((ihomFunctor Y).map g).hom f)) y =
      g.hom (WithGeneratedByTopology.equiv (X := X)
        (Y := ContinuousMapGeneratedBy X Y T₁) f y) := rfl

/-- Tensor-hom adjunction `tensorLeft Y ⊣ ihomFunctor Y` on `GeneratedByTopCat X`. -/
def tensorProductAdjunction (Y : GeneratedByTopCat.{v} X) :
    tensorLeft Y ⊣ ihomFunctor Y :=
  Adjunction.mkOfHomEquiv
    { homEquiv Z T :=
        { toFun g := ObjectProperty.homMk (TopCat.ofHom
            (ContinuousMap.generatedByCurryEquiv (X := X) (Y := Y) (Z := Z) (T := T) g.hom.hom))
          invFun h := ObjectProperty.homMk (TopCat.ofHom
            ((ContinuousMap.generatedByCurryEquiv (X := X) (Y := Y) (Z := Z) (T := T)).symm
              h.hom.hom))
          left_inv g := InducedCategory.hom_ext <| TopCat.ext fun p ↦
            congr_arg (· p) ((ContinuousMap.generatedByCurryEquiv (X := X)).left_inv g.hom.hom)
          right_inv h := InducedCategory.hom_ext <| TopCat.ext fun z ↦
            congr_arg (· z) ((ContinuousMap.generatedByCurryEquiv (X := X)).right_inv h.hom.hom) }
      homEquiv_naturality_left_symm _ _ := InducedCategory.hom_ext <| TopCat.ext fun _ ↦ rfl
      homEquiv_naturality_right _ _ := InducedCategory.hom_ext <| TopCat.ext fun _ ↦
        (WithGeneratedByTopology.equiv (X := X) (Y := ContinuousMapGeneratedBy X Y _)).injective
          (DFunLike.ext _ _ fun _ ↦ rfl) }

/-- **Escardó--Lawson--Simpson theorem** for $\mathbf{Gen}(X)$: `GeneratedByTopCat X` is Cartesian
closed (`MonoidalClosed`) when probes are locally compact with `X`-generated products. -/
instance instMonoidalClosed :
    MonoidalClosed (GeneratedByTopCat.{v} X) where
  closed Y := { rightAdj := ihomFunctor Y, adj := tensorProductAdjunction Y }
end GeneratedByTopCat

/-- One-sided quotient preservation for `X`-products: if `p : A → B` is a quotient map in
$\mathbf{Gen}(X)$ and `C` is any topological space, then `p ×_X id_C` is a quotient map. -/
theorem Topology.IsQuotientMap.withGeneratedByTopology_prodMap_id {A B C : Type*}
    [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
    [IsGeneratedBy X A] [IsGeneratedBy X B] {p : A → B} (hp : IsQuotientMap p) :
    IsQuotientMap
      (WithGeneratedByTopology.prodMap X p (id : C → C) hp.continuous continuous_id) := by
  let fprod := WithGeneratedByTopology.prodMap X p (id : C → C) hp.continuous continuous_id
  have hsurj : Function.Surjective fprod := fun y ↦ by
    obtain ⟨a, ha⟩ := hp.surjective (WithGeneratedByTopology.equiv y).1
    exact ⟨WithGeneratedByTopology.equiv.symm (a, (WithGeneratedByTopology.equiv y).2),
      (WithGeneratedByTopology.equiv (X := X)).injective (by simp [fprod, ha])⟩
  rw [isQuotientMap_iff, isCoinducing_iff]
  refine ⟨fun U ↦ ⟨fun hpre ↦ ?_, fun hU ↦ hU.preimage fprod.continuous⟩, hsurj⟩
  let swapCA := WithGeneratedByTopology.congrHomeomorph X (Homeomorph.prodComm C A)
  let H_curried := ContinuousMap.generatedByCurryEquiv (X := X)
    ⟨((· ∈ U) ∘ fprod) ∘ swapCA, (continuous_Prop.mpr hpre).comp swapCA.continuous⟩
  have hslice : ∀ b : B, ContinuousGeneratedBy X
      (fun c : C ↦ WithGeneratedByTopology.equiv.symm (b, c) ∈ U) := fun b ↦ by
    obtain ⟨a, rfl⟩ := hp.surjective b
    exact (WithGeneratedByTopology.equiv (X := X) (H_curried a)).prop
  let h_curried : B → WithGeneratedByTopology X (ContinuousMapGeneratedBy X C Prop) := fun b ↦
    WithGeneratedByTopology.equiv.symm ⟨fun c ↦ WithGeneratedByTopology.equiv.symm (b, c) ∈ U,
      hslice b⟩
  have hfactor : h_curried ∘ p = H_curried := by
    ext a; apply (WithGeneratedByTopology.equiv (X := X)).injective
    ext c; dsimp [h_curried, H_curried, fprod, swapCA]; rfl
  have hh_cont : Continuous h_curried := hp.continuous_iff.mpr (hfactor ▸ H_curried.continuous)
  let swapBC := WithGeneratedByTopology.congrHomeomorph X (Homeomorph.prodComm B C)
  have hh_BC : Continuous (fun x : WithGeneratedByTopology X (B × C) ↦ x ∈ U) :=
    ((ContinuousMap.generatedByCurryEquiv (X := X)).symm ⟨h_curried, hh_cont⟩).continuous.comp
      swapBC.continuous
  exact continuous_Prop.mp hh_BC

/-- **Quotient preservation for `X`-products**: if `p : A → B` and `q : C → D` are quotient maps
between `X`-generated spaces, then `p ×_X q : A ×_X C → B ×_X D` is a quotient map. -/
theorem Topology.IsQuotientMap.withGeneratedByTopology_prodMap {A B C D : Type*}
    [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C] [TopologicalSpace D]
    [IsGeneratedBy X A] [IsGeneratedBy X B] [IsGeneratedBy X C] [IsGeneratedBy X D]
    {p : A → B} {q : C → D} (hp : IsQuotientMap p) (hq : IsQuotientMap q) :
    IsQuotientMap (WithGeneratedByTopology.prodMap X p q hp.continuous hq.continuous) := by
  let swap1 := WithGeneratedByTopology.congrHomeomorph X (Homeomorph.prodComm B C)
  let swap2 := WithGeneratedByTopology.congrHomeomorph X (Homeomorph.prodComm D B)
  have hid_q : IsQuotientMap
      (WithGeneratedByTopology.prodMap X (id : B → B) q continuous_id hq.continuous) := by
    have hcomp : (WithGeneratedByTopology.prodMap X (id : B → B) q continuous_id hq.continuous :
        WithGeneratedByTopology X (B × C) → WithGeneratedByTopology X (B × D)) =
        swap2 ∘ WithGeneratedByTopology.prodMap X q (id : B → B) hq.continuous continuous_id ∘
          swap1 := by
      ext x; apply (WithGeneratedByTopology.equiv (X := X)).injective; simp [swap1, swap2]; rfl
    rw [hcomp]
    exact swap2.isQuotientMap.comp
      ((hq.withGeneratedByTopology_prodMap_id (X := X)).comp swap1.isQuotientMap)
  have hfactor : (WithGeneratedByTopology.prodMap X p q hp.continuous hq.continuous :
      WithGeneratedByTopology X (A × C) → WithGeneratedByTopology X (B × D)) =
      WithGeneratedByTopology.prodMap X (id : B → B) q continuous_id hq.continuous ∘
        WithGeneratedByTopology.prodMap X p (id : C → C) hp.continuous continuous_id := by
    ext x; apply (WithGeneratedByTopology.equiv (X := X)).injective; simp; rfl
  rw [hfactor]
  exact hid_q.comp (hp.withGeneratedByTopology_prodMap_id (X := X))
end EscardoLawsonSimpsonClosed
end ConvenientCartesianClosed

/-! ### 3. Compactly Generated Spaces and the Whitehead--Day--Kelly Product Theorem -/

section CompactlyGeneratedCategory
universe u v w

namespace Topology
/-- Binary products of compact Hausdorff probes `K₁, K₂ : CompHaus.{u}` are `CompHaus`-generated. -/
instance instIsGeneratedByCompHausProd (K₁ K₂ : CompHaus.{u}) :
    IsGeneratedBy (fun K : CompHaus.{u} ↦ K) (K₁ × K₂) :=
  inferInstanceAs (IsGeneratedBy (fun K : CompHaus.{u} ↦ K) (CompHaus.of (K₁ × K₂)))
end Topology

namespace CompactlyGenerated
/-- Comparison functor `CompactlyGenerated.{u, w} ⥤ GeneratedByTopCat.{w} (CompHaus.{u})`. -/
def toGeneratedByTopCat :
    CompactlyGenerated.{u, w} ⥤ GeneratedByTopCat.{w} (fun K : CompHaus.{u} ↦ K) :=
  { obj := fun Y ↦
      { obj := Y.toTop, property := inferInstanceAs (IsGeneratedBy (fun K : CompHaus.{u} ↦ K) Y) },
    map := fun f ↦ ObjectProperty.homMk f.hom }

/-- Definitional unfolding of `CompactlyGenerated.toGeneratedByTopCat`. -/
theorem toGeneratedByTopCat_def : toGeneratedByTopCat.{u, w} =
    { obj := fun Y ↦
        { obj := Y.toTop,
          property := inferInstanceAs (IsGeneratedBy (fun K : CompHaus.{u} ↦ K) Y) },
      map := fun f ↦ ObjectProperty.homMk f.hom } := rfl

/-- Underlying `TopCat` object of `CompactlyGenerated.toGeneratedByTopCat`. -/
@[simp] theorem toGeneratedByTopCat_obj_obj (Y : CompactlyGenerated.{u, w}) :
    (toGeneratedByTopCat.{u, w}.obj Y).obj = Y.toTop := rfl

/-- Underlying `TopCat` morphism of `CompactlyGenerated.toGeneratedByTopCat`. -/
@[simp] theorem toGeneratedByTopCat_map_hom {Y Z : CompactlyGenerated.{u, w}} (f : Y ⟶ Z) :
    (toGeneratedByTopCat.{u, w}.map f).hom = f.hom := rfl

/-- Inverse functor `GeneratedByTopCat.{w} (CompHaus.{u}) ⥤ CompactlyGenerated.{u, w}`. -/
def fromGeneratedByTopCat :
    GeneratedByTopCat.{w} (fun K : CompHaus.{u} ↦ K) ⥤ CompactlyGenerated.{u, w} :=
  { obj := fun Y ↦
      { toTop := Y.obj,
        is_compactly_generated := (Topology.isGeneratedBy_compHaus_iff Y.obj).mp Y.property },
    map := fun f ↦ InducedCategory.homMk f.hom }

/-- Definitional unfolding of `CompactlyGenerated.fromGeneratedByTopCat`. -/
theorem fromGeneratedByTopCat_def : fromGeneratedByTopCat.{u, w} =
    { obj := fun Y ↦
        { toTop := Y.obj,
          is_compactly_generated := (Topology.isGeneratedBy_compHaus_iff Y.obj).mp Y.property },
      map := fun f ↦ InducedCategory.homMk f.hom } := rfl

/-- Underlying `TopCat` object of `CompactlyGenerated.fromGeneratedByTopCat`. -/
@[simp] theorem fromGeneratedByTopCat_obj_toTop
    (Y : GeneratedByTopCat.{w} (fun K : CompHaus.{u} ↦ K)) :
    (fromGeneratedByTopCat.{u, w}.obj Y).toTop = Y.obj := rfl

/-- Underlying `TopCat` morphism of `CompactlyGenerated.fromGeneratedByTopCat`. -/
@[simp] theorem fromGeneratedByTopCat_map_hom
    {Y Z : GeneratedByTopCat.{w} (fun K : CompHaus.{u} ↦ K)} (f : Y ⟶ Z) :
    (fromGeneratedByTopCat.{u, w}.map f).hom = f.hom := rfl

/-- Canonical equivalence `CompactlyGenerated.{u, w} ≌ GeneratedByTopCat.{w} (CompHaus.{u})`. -/
@[simps functor inverse] def equivGeneratedByTopCat :
    CompactlyGenerated.{u, w} ≌ GeneratedByTopCat.{w} (fun K : CompHaus.{u} ↦ K) :=
  { functor := toGeneratedByTopCat.{u, w}, inverse := fromGeneratedByTopCat.{u, w},
    unitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ rfl),
    counitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ rfl),
    functor_unitIso_comp := fun _ ↦ rfl }

/-- Definitional unfolding of `CompactlyGenerated.equivGeneratedByTopCat`. -/
theorem equivGeneratedByTopCat_def : equivGeneratedByTopCat.{u, w} =
    { functor := toGeneratedByTopCat.{u, w}, inverse := fromGeneratedByTopCat.{u, w},
      unitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ rfl),
      counitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ rfl),
      functor_unitIso_comp := fun _ ↦ rfl } := rfl

/-- Coreflector functor `TopCat.{w} ⥤ CompactlyGenerated.{u, w}`. -/
def topToCompactlyGenerated : TopCat.{w} ⥤ CompactlyGenerated.{u, w} :=
  TopCat.toGeneratedByTopCat.{w} (X := fun K : CompHaus.{u} ↦ K) ⋙ fromGeneratedByTopCat.{u, w}

/-- Coreflective adjunction `compactlyGeneratedToTop ⊣ topToCompactlyGenerated`. -/
def adj : compactlyGeneratedToTop.{u, w} ⊣ topToCompactlyGenerated.{u, w} :=
  (equivGeneratedByTopCat.{u, w}.toAdjunction.comp
    (GeneratedByTopCat.adj.{w} (X := fun K : CompHaus.{u} ↦ K))).ofNatIsoLeft
    (NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ rfl))

/-- `CompactlyGenerated.{u, w}` is coreflective in `TopCat.{w}`. -/
instance instCoreflectiveCompactlyGeneratedToTop : Coreflective compactlyGeneratedToTop.{u, w} :=
  { R := topToCompactlyGenerated.{u, w}, adj := adj.{u, w} }

/-- `CompactlyGenerated.{u, w}` is complete. -/
instance instHasLimits : HasLimits CompactlyGenerated.{u, w} :=
  hasLimits_of_coreflective compactlyGeneratedToTop.{u, w}

/-- `CompactlyGenerated.{u, w}` is cocomplete. -/
instance instHasColimits : HasColimits CompactlyGenerated.{u, w} :=
  Adjunction.has_colimits_of_equivalence equivGeneratedByTopCat.{u, w}.functor

/-- Cartesian monoidal category structure on `CompactlyGenerated.{u, w}`. -/
noncomputable instance instCartesianMonoidalCategory :
    CartesianMonoidalCategory CompactlyGenerated.{u, w} := .ofHasFiniteProducts

/-- Braided monoidal structure on `CompactlyGenerated.{u, w}`. -/
noncomputable instance instBraidedCategory : BraidedCategory CompactlyGenerated.{u, w} :=
  .ofCartesianMonoidalCategory

/-- Symmetric monoidal structure on `CompactlyGenerated.{u, w}`. -/
noncomputable instance instSymmetricCategory : SymmetricCategory CompactlyGenerated.{u, w} :=
  CartesianMonoidalCategory.toSymmetricCategory

/-- `CompactlyGenerated.{u, w}` is Cartesian closed (`MonoidalClosed`). -/
noncomputable instance instMonoidalClosed : MonoidalClosed CompactlyGenerated.{u, w} :=
  cartesianClosedOfEquiv equivGeneratedByTopCat.{u, w}.symm
end CompactlyGenerated

namespace Topology
private theorem isQuotientMap_sigmaEvalCompHaus (A : Type v) [TopologicalSpace A]
    [UCompactlyGeneratedSpace.{u} A] :
    IsQuotientMap (fun (x : (f : (L : CompHaus.{u}) × C(L, A)) × f.1) ↦ x.1.2 x.2) := by
  rw [isQuotientMap_iff]
  refine ⟨⟨?_⟩, fun a ↦ ⟨⟨⟨CompHaus.of PUnit.{u + 1}, ContinuousMap.const _ a⟩, PUnit.unit⟩, rfl⟩⟩
  have h := IsGeneratedBy.generatedBy_eq (X := fun K : CompHaus.{u} ↦ K) (Y := A)
  rw [TopologicalSpace.generatedBy_eq_coinduced] at h; exact h.symm

/-- **Whitehead--Day--Kelly product theorem** (core-compact left factor): if `A` is core-compact and
`u`-compactly generated, and `B` is `u`-compactly generated, then `A × B` is `u`-compactly
generated. -/
theorem uCompactlyGeneratedSpace_prod_of_coreCompactSpace_left {A : Type v} {B : Type w}
    [TopologicalSpace A] [TopologicalSpace B]
    [PaperLib.CoreCompactSpace A] [UCompactlyGeneratedSpace.{u} A]
    [UCompactlyGeneratedSpace.{u} B] :
    UCompactlyGeneratedSpace.{u} (A × B) := by
  have hqB := PaperLib.Topology.IsQuotientMap.prodMap_id_of_coreCompactSpace (X := A)
    (isQuotientMap_sigmaEvalCompHaus.{u, w} B)
  have hqBA := hqB.comp (Homeomorph.sigmaProdDistrib).symm.isQuotientMap
  have : ∀ f : (L : CompHaus.{u}) × C(L, B),
      IsGeneratedBy (fun M : CompHaus.{u} ↦ M) (f.1 × A) := fun f ↦ by
    have : UCompactlyGeneratedSpace.{u} f.1 := (isGeneratedBy_compHaus_iff f.1).mp inferInstance
    have : UCompactlyGeneratedSpace.{u} (f.1 × A) :=
      TauCeti.uCompactlyGeneratedSpace_prod_of_locallyCompactSpace_left
    infer_instance
  have : IsGeneratedBy (fun M : CompHaus.{u} ↦ M) (B × A) :=
    hqBA.isGeneratedBy (X := fun M : CompHaus.{u} ↦ M)
  exact (isGeneratedBy_compHaus_iff (A × B)).mp
    ((Homeomorph.prodComm B A).isQuotientMap.isGeneratedBy (X := fun M : CompHaus.{u} ↦ M))

/-- **Whitehead--Day--Kelly product theorem** (core-compact right factor): if `A` is `u`-compactly
generated and `B` is core-compact and `u`-compactly generated, then `A × B` is `u`-compactly
generated. -/
theorem uCompactlyGeneratedSpace_prod_of_coreCompactSpace_right {A : Type v} {B : Type w}
    [TopologicalSpace A] [TopologicalSpace B]
    [UCompactlyGeneratedSpace.{u} A] [PaperLib.CoreCompactSpace B]
    [UCompactlyGeneratedSpace.{u} B] :
    UCompactlyGeneratedSpace.{u} (A × B) := by
  have : UCompactlyGeneratedSpace.{u} (B × A) :=
    uCompactlyGeneratedSpace_prod_of_coreCompactSpace_left
  exact (isGeneratedBy_compHaus_iff (A × B)).mp
    ((Homeomorph.prodComm B A).isQuotientMap.isGeneratedBy (X := fun M : CompHaus.{u} ↦ M))

/-- Same-universe specialization of Whitehead--Day--Kelly for core-compact `A`. -/
theorem compactlyGeneratedSpace_prod_of_coreCompactSpace_left {A B : Type u}
    [TopologicalSpace A] [TopologicalSpace B]
    [PaperLib.CoreCompactSpace A] [CompactlyGeneratedSpace A] [CompactlyGeneratedSpace B] :
    CompactlyGeneratedSpace (A × B) := uCompactlyGeneratedSpace_prod_of_coreCompactSpace_left

section ProductHomeomorph
variable (A : Type v) (B : Type w) [TopologicalSpace A] [TopologicalSpace B]
  [PaperLib.CoreCompactSpace A] [UCompactlyGeneratedSpace.{u} A] [UCompactlyGeneratedSpace.{u} B]

/-- Counit homeomorphism `A ×_k B ≃ₜ A × B` when `A` is core-compact and `A, B` are compactly
generated. -/
def compactlyGeneratedProductHomeomorph :
    WithGeneratedByTopology (fun K : CompHaus.{u} ↦ K) (A × B) ≃ₜ A × B :=
  have : UCompactlyGeneratedSpace.{u} (A × B) :=
    uCompactlyGeneratedSpace_prod_of_coreCompactSpace_left
  IsGeneratedBy.homeomorph

/-- Definitional unfolding of `Topology.compactlyGeneratedProductHomeomorph`. -/
theorem compactlyGeneratedProductHomeomorph_def :
    compactlyGeneratedProductHomeomorph.{u, v, w} A B =
      (have : UCompactlyGeneratedSpace.{u} (A × B) :=
        uCompactlyGeneratedSpace_prod_of_coreCompactSpace_left
       IsGeneratedBy.homeomorph) := rfl

/-- Forward evaluation of `Topology.compactlyGeneratedProductHomeomorph`. -/
@[simp, grind =] theorem compactlyGeneratedProductHomeomorph_apply
    (p : WithGeneratedByTopology (fun K : CompHaus.{u} ↦ K) (A × B)) :
    compactlyGeneratedProductHomeomorph.{u, v, w} A B p = WithGeneratedByTopology.equiv p := rfl

/-- Inverse evaluation of `Topology.compactlyGeneratedProductHomeomorph`. -/
@[simp, grind =] theorem compactlyGeneratedProductHomeomorph_symm_apply (p : A × B) :
    (compactlyGeneratedProductHomeomorph.{u, v, w} A B).symm p =
      WithGeneratedByTopology.equiv.symm p := rfl
end ProductHomeomorph
end Topology
end CompactlyGeneratedCategory

/-! ### 4. Compact-Open Comparison and Nontrivial Witnesses -/

section CompactOpenComparison
universe u v w

/-- `ContinuousMap.toContinuousMapGeneratedBy G` is bijective when `Y` is `G`-generated. -/
theorem ContinuousMap.bijective_toContinuousMapGeneratedBy {ι : Type*} (G : ι → Type*)
    [∀ i, TopologicalSpace (G i)] {Y : Type v} {T : Type w}
    [TopologicalSpace Y] [TopologicalSpace T] [IsGeneratedBy G Y] :
    Function.Bijective (ContinuousMap.toContinuousMapGeneratedBy G (Y := Y) (Z := T)) :=
  (ContinuousMapGeneratedBy.equivContinuousMap (G := G) (Y := Y) (Z := T)).symm.bijective

namespace Topology
/-- `k`-refinement homeomorphism identifying the internal hom in `GeneratedByTopCat G` with
`WithGeneratedByTopology G C(Y, T)` when compact subsets of `Y` lift along `G`. -/
def WithGeneratedByTopology.homeomorphContinuousMap {ι : Type*} {G : ι → Type u}
    [∀ i, TopologicalSpace (G i)] {Y : Type v} {T : Type w}
    [TopologicalSpace Y] [TopologicalSpace T] [IsGeneratedBy G Y]
    (hG : ∀ ⦃K : Set Y⦄, IsCompact K →
      ∃ (i : ι) (L : Set (G i)) (p : C(G i, Y)), IsCompact L ∧ p '' L = K) :
    WithGeneratedByTopology G (ContinuousMapGeneratedBy G Y T) ≃ₜ
      WithGeneratedByTopology G C(Y, T) :=
  congrHomeomorph G (ContinuousMapGeneratedBy.homeomorphContinuousMap (G := G) hG)

/-- Specialization of `ContinuousMapGeneratedBy.homeomorphContinuousMap` when compact subsets
of `Y` are T2. -/
def ContinuousMapGeneratedBy.homeomorphContinuousMapOfCompactT2 {Y : Type u} {T : Type w}
    [TopologicalSpace Y] [TopologicalSpace T] [CompactlyGeneratedSpace Y]
    (hY : ∀ ⦃L : Set Y⦄, IsCompact L → T2Space L) :
    ContinuousMapGeneratedBy (fun K : CompHaus.{u} ↦ K) Y T ≃ₜ C(Y, T) :=
  homeomorphContinuousMap fun L hL ↦ by
    have : CompactSpace L := isCompact_iff_compactSpace.mp hL
    have : T2Space L := hY hL
    exact ⟨CompHaus.of L, Set.univ, ⟨Subtype.val, continuous_subtypeVal⟩, isCompact_univ,
      by simp⟩


/-- Every function `g : Y → Z` is `PUnit`-continuous, since every map from `PUnit` is continuous. -/
theorem continuousGeneratedBy_punit {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    (g : Y → Z) : ContinuousGeneratedBy (fun _ : Bool ↦ PUnit) g :=
  fun _ _ ↦ continuous_of_discreteTopology

/-- The step function `x ↦ if 0 < x then 1 else 0` on `ℝ` is not `(fun _ : Bool ↦ ℝ)`-continuous. -/
theorem not_continuousGeneratedBy_real_step :
    ¬ ContinuousGeneratedBy (fun _ : Bool ↦ ℝ) (fun x : ℝ ↦ if 0 < x then (1 : ℝ) else 0) := by
  intro h
  have hc : Continuous (fun x : ℝ ↦ if 0 < x then (1 : ℝ) else 0) := @h true (ContinuousMap.id ℝ)
  have hopen : IsOpen ((fun x : ℝ ↦ if 0 < x then (1 : ℝ) else 0) ⁻¹' Set.Iio (1 / 2 : ℝ)) :=
    isOpen_Iio.preimage hc
  have heq :
      (fun x : ℝ ↦ if 0 < x then (1 : ℝ) else 0) ⁻¹' Set.Iio (1 / 2 : ℝ) = Set.Iic 0 := by
    ext x; by_cases hx : 0 < x
    · simp only [Set.mem_preimage, hx, ↓reduceIte, Set.mem_Iio, Set.mem_Iic, not_le.mpr hx,
        iff_false, not_lt]; norm_num
    · simp only [Set.mem_preimage, hx, ↓reduceIte, Set.mem_Iio, Set.mem_Iic, not_lt.mp hx,
        iff_true]; norm_num
  rw [heq] at hopen
  rcases isClopen_iff.mp ⟨isClosed_Iic, hopen⟩ with h0 | h1
  · exact Set.notMem_empty 0 (h0 ▸ Set.mem_Iic.mpr le_rfl)
  · linarith [Set.mem_Iic.mp (h1 ▸ Set.mem_univ (1 : ℝ))]

/-- Nontrivial positive witness for `ContinuousGeneratedBy`: on `ℝ`, the discontinuous step
function is `PUnit`-continuous while failing ordinary continuity. -/
theorem exists_nontrivial_continuousGeneratedBy_not_continuous :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (g : Y → Y),
      Nontrivial Y ∧ ContinuousGeneratedBy (fun _ : Bool ↦ PUnit.{1}) g ∧ ¬ Continuous g :=
  ⟨ℝ, inferInstance, fun x ↦ if 0 < x then 1 else 0, inferInstance,
    continuousGeneratedBy_punit _, fun hc ↦
      not_continuousGeneratedBy_real_step hc.continuousGeneratedBy⟩

/-- Nontrivial negative witness for `ContinuousGeneratedBy`: on `ℝ` with `ℝ`-probes, there exists a
map `ℝ → ℝ` that is not probe-continuous. -/
theorem exists_nontrivial_not_continuousGeneratedBy :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (g : Y → Y),
      Nontrivial Y ∧ ¬ ContinuousGeneratedBy (fun _ : Bool ↦ Y) g :=
  ⟨ℝ, inferInstance, fun x ↦ if 0 < x then 1 else 0, inferInstance,
    not_continuousGeneratedBy_real_step⟩
end Topology
end CompactOpenComparison
