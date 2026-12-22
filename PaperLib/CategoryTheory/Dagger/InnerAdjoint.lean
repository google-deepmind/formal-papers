module

public import PaperLib.CategoryTheory.Dagger.InnerProduct
public import TauCeti.CategoryTheory.Bicategory.Biequivalence

/-!
# Inner Adjoints and Strictification of Unitary Categories to Dagger Categories

This module formalizes inner adjoints in inner product categories, the induced strict
adjoint-involution dagger category `CategoryTheory.AdjointDagger`, the canonical isomorphism of
inner product / unitary categories `C ≅ AdjointDagger C`, and the strictification 1-equivalence and
2-biequivalence between `CategoryTheory.UnitaryCat` and `CategoryTheory.DaggerTwoCat`.

## Main declarations

- `CategoryTheory.IsInnerAdjoint`, `CategoryTheory.innerAdjoint`,
  `CategoryTheory.existsUnique_isInnerAdjoint`: existence, uniqueness, and involution laws for inner
  adjoints `f* := φ_B ≫ f† ≫ φ_A⁻¹`.
- `CategoryTheory.AdjointDagger`, `CategoryTheory.InnerProductCategory.toAdjointDagger`,
  `CategoryTheory.InnerProductCategory.fromAdjointDagger`: strictification of an inner product
  category to a `DaggerCategory` via `(Id, φ⁻¹)`.
- `CategoryTheory.UnitaryCat.strictifyToDagger`,
  `CategoryTheory.UnitaryCat.catEquivDaggerTwoCat`,
  `CategoryTheory.UnitaryCat.biequivalenceDaggerTwoCat`: strict 2-functor
  `UnitaryCat ⥤ DaggerTwoCat` and equivalence / `TauCeti.Biequivalence UnitaryCat DaggerTwoCat`.

## References

* Robin Cockett, Durgesh Kumar, Priyaa Varshinee Srinivasan, *Unitary, Inner product, and Dagger
  categories*, arXiv:2603.27614 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace CategoryTheory

open _root_.Opposite Bicategory
open scoped DaggerCategory Pseudofunctor.StrongTrans

universe v v₁ v₂ u u₁ u₂

/-! ### Inner adjoints: existence, uniqueness, and involution laws -/

/-- A morphism `g : B ⟶ A` in an `InnerProductCategory` is an inner adjoint of `f : A ⟶ B` if
`⟨x ≫ f | y⟩ = ⟨x | y ≫ g⟩` for all cospans `x : X ⟶ A` and `y : Y ⟶ B`. -/
def IsInnerAdjoint {C : Type u} [Category.{v} C] [InvolutiveCategory C] [InnerProductCategory C]
    {A B : C} (f : A ⟶ B) (g : B ⟶ A) : Prop :=
  ∀ {X Y : C} (x : X ⟶ A) (y : Y ⟶ B), innerProd (x ≫ f) y = innerProd x (y ≫ g)

/-- The canonical inner adjoint `f* := φ_B ≫ f† ≫ φ_A⁻¹ : B ⟶ A` of `f : A ⟶ B` in an
`InnerProductCategory`, where `φ_X = ipUnitaryIso X = ⟨𝟙 X | 𝟙 X⟩`. -/
def innerAdjoint {C : Type u} [Category.{v} C] [InvolutiveCategory C] [InnerProductCategory C]
    {A B : C} (f : A ⟶ B) : B ⟶ A :=
  (InnerProductCategory.ipUnitaryIso B).hom ≫ daggerMap f ≫
    (InnerProductCategory.ipUnitaryIso A).inv

/-- Definitional unfolding of `CategoryTheory.innerAdjoint`. -/
theorem innerAdjoint_def {C : Type u} [Category.{v} C] [InvolutiveCategory C]
    [InnerProductCategory C] {A B : C} (f : A ⟶ B) :
    innerAdjoint f =
      (InnerProductCategory.ipUnitaryIso B).hom ≫ daggerMap f ≫
        (InnerProductCategory.ipUnitaryIso A).inv :=
  rfl

/-- `innerAdjoint f` satisfies `⟨x ≫ f | y⟩ = ⟨x | y ≫ innerAdjoint f⟩`. -/
theorem isInnerAdjoint_innerAdjoint {C : Type u} [Category.{v} C] [InvolutiveCategory C]
    [InnerProductCategory C] {A B : C} (f : A ⟶ B) :
    IsInnerAdjoint f (innerAdjoint f) := by
  let _ : UnitaryCategory C := InnerProductCategory.toUnitaryCategory C
  intro X Y x y
  rw [InnerProductCategory.innerProd_eq_comp_ipUnitaryIso (x ≫ f) y,
    InnerProductCategory.innerProd_eq_comp_ipUnitaryIso x (y ≫ innerAdjoint f), innerAdjoint_def]
  change (x ≫ f) ≫ (unitaryIso B).hom ≫ daggerMap y =
    x ≫ (unitaryIso A).hom ≫ daggerMap (y ≫ (unitaryIso B).hom ≫ daggerMap f ≫
      (unitaryIso A).inv)
  simp only [daggerMap_comp, Category.assoc]
  have hA : (unitaryIso A).hom ≫ daggerMap (unitaryIso A).inv = (involutorIso A).hom :=
    UnitaryCategory.unitaryIso_hom_comp_daggerMap_inv A
  have hnat : (involutorIso A).hom ≫ daggerMap (daggerMap f) = f ≫ (involutorIso B).hom :=
    (involutorIso_hom_naturality f).symm
  have hB : (involutorIso B).hom ≫ daggerMap (unitaryIso B).hom = (unitaryIso B).hom :=
    (UnitaryCategory.unitaryIso_hom_eq_involutor_comp_daggerMap B).symm
  rw [reassoc_of% hA, reassoc_of% hnat, reassoc_of% hB]

namespace IsInnerAdjoint

/-- Uniqueness of the inner adjoint: if `IsInnerAdjoint f g`, then `g = innerAdjoint f`. -/
theorem eq_innerAdjoint {C : Type u} [Category.{v} C] [InvolutiveCategory C]
    [InnerProductCategory C] {A B : C} {f : A ⟶ B} {g : B ⟶ A} (hg : IsInnerAdjoint f g) :
    g = innerAdjoint f := by
  have h1 := hg (𝟙 A) (𝟙 B)
  have h2 := isInnerAdjoint_innerAdjoint f (𝟙 A) (𝟙 B)
  have heq : innerProd (𝟙 A) (𝟙 B ≫ g) = innerProd (𝟙 A) (𝟙 B ≫ innerAdjoint f) :=
    h1.symm.trans h2
  rw [Category.id_comp, Category.id_comp,
    InnerProductCategory.innerProd_eq_comp_ipUnitaryIso,
    InnerProductCategory.innerProd_eq_comp_ipUnitaryIso,
    Category.id_comp, Category.id_comp] at heq
  exact daggerMap_injective ((cancel_epi (InnerProductCategory.ipUnitaryIso A).hom).mp heq)

end IsInnerAdjoint

/-- Every morphism `f : A ⟶ B` in an `InnerProductCategory` admits a unique inner adjoint, namely
`innerAdjoint f`. -/
theorem existsUnique_isInnerAdjoint {C : Type u} [Category.{v} C] [InvolutiveCategory C]
    [InnerProductCategory C] {A B : C} (f : A ⟶ B) :
    ∃! g : B ⟶ A, IsInnerAdjoint f g :=
  ⟨innerAdjoint f, isInnerAdjoint_innerAdjoint f, fun _ hg ↦ hg.eq_innerAdjoint⟩

/-- Double inner adjoint involutivity: `innerAdjoint (innerAdjoint f) = f`. -/
@[simp, grind =]
theorem innerAdjoint_innerAdjoint {C : Type u} [Category.{v} C] [InvolutiveCategory C]
    [InnerProductCategory C] {A B : C} (f : A ⟶ B) :
    innerAdjoint (innerAdjoint f) = f := by
  let _ : UnitaryCategory C := InnerProductCategory.toUnitaryCategory C
  rw [innerAdjoint_def, innerAdjoint_def]
  change (unitaryIso A).hom ≫
      daggerMap ((unitaryIso B).hom ≫ daggerMap f ≫ (unitaryIso A).inv) ≫ (unitaryIso B).inv = f
  simp only [daggerMap_comp, Category.assoc]
  have hA : (unitaryIso A).hom ≫ daggerMap (unitaryIso A).inv = (involutorIso A).hom :=
    UnitaryCategory.unitaryIso_hom_comp_daggerMap_inv A
  have hnat : (involutorIso A).hom ≫ daggerMap (daggerMap f) = f ≫ (involutorIso B).hom :=
    (involutorIso_hom_naturality f).symm
  have hB : (involutorIso B).hom ≫ daggerMap (unitaryIso B).hom = (unitaryIso B).hom :=
    (UnitaryCategory.unitaryIso_hom_eq_involutor_comp_daggerMap B).symm
  rw [reassoc_of% hA, reassoc_of% hnat, reassoc_of% hB, Iso.hom_inv_id, Category.comp_id]

/-- Symmetric inner-adjoint identity `⟨x ≫ innerAdjoint f | y⟩ = ⟨x | y ≫ f⟩`. -/
theorem innerProd_comp_innerAdjoint_left {C : Type u} [Category.{v} C] [InvolutiveCategory C]
    [InnerProductCategory C] {A B X Y : C} (f : A ⟶ B) (x : X ⟶ B) (y : Y ⟶ A) :
    innerProd (x ≫ innerAdjoint f) y = innerProd x (y ≫ f) := by
  conv_rhs => rw [← innerAdjoint_innerAdjoint f]
  exact isInnerAdjoint_innerAdjoint (innerAdjoint f) x y

/-- Inner adjoint of an identity morphism: `innerAdjoint (𝟙 A) = 𝟙 A`. -/
@[simp, grind =]
theorem innerAdjoint_id {C : Type u} [Category.{v} C] [InvolutiveCategory C]
    [InnerProductCategory C] (A : C) :
    innerAdjoint (𝟙 A) = 𝟙 A := by
  symm
  apply IsInnerAdjoint.eq_innerAdjoint
  intro X Y x y
  rw [Category.comp_id, Category.comp_id]

/-- Contravariant functoriality of `innerAdjoint`:
`innerAdjoint (f ≫ g) = innerAdjoint g ≫ innerAdjoint f`. -/
@[simp, grind =]
theorem innerAdjoint_comp {C : Type u} [Category.{v} C] [InvolutiveCategory C]
    [InnerProductCategory C] {A B D : C} (f : A ⟶ B) (g : B ⟶ D) :
    innerAdjoint (f ≫ g) = innerAdjoint g ≫ innerAdjoint f := by
  symm
  apply IsInnerAdjoint.eq_innerAdjoint
  intro X Y x y
  rw [← Category.assoc x, isInnerAdjoint_innerAdjoint g, isInnerAdjoint_innerAdjoint f,
    Category.assoc y]

namespace DaggerCategory

/-- On a strict `DaggerCategory`, `innerAdjoint f` coincides with `f†`. -/
@[simp, grind =]
theorem innerAdjoint_eq {C : Type u} [DaggerCategory.{v} C] {A B : C} (f : A ⟶ B) :
    innerAdjoint f = f† := by
  symm
  apply IsInnerAdjoint.eq_innerAdjoint
  intro _ _ _ _
  simp

end DaggerCategory

namespace UnitaryCategory

/-- In `UnitaryCategory.toInnerProductCategory C`, `ipUnitaryIso X` equals `unitaryIso X`. -/
theorem ipUnitaryIso_eq {C : Type u} [Category.{v} C] [InvolutiveCategory C] [UnitaryCategory C]
    (X : C) :
    @InnerProductCategory.ipUnitaryIso C _ _ (toInnerProductCategory C) X =
      CategoryTheory.unitaryIso X := by
  apply Iso.ext
  change 𝟙 X ≫ (CategoryTheory.unitaryIso X).hom ≫ daggerMap (𝟙 X) =
    (CategoryTheory.unitaryIso X).hom
  rw [daggerMap_id, Category.id_comp, Category.comp_id]

/-- In `UnitaryCategory.toInnerProductCategory C`, `innerAdjoint f` equals
`(unitaryIso B).hom ≫ f† ≫ (unitaryIso A).inv`. -/
theorem innerAdjoint_eq {C : Type u} [Category.{v} C] [InvolutiveCategory C] [UnitaryCategory C]
    {A B : C} (f : A ⟶ B) :
    @innerAdjoint C _ _ (toInnerProductCategory C) A B f =
      (CategoryTheory.unitaryIso B).hom ≫ daggerMap f ≫ (CategoryTheory.unitaryIso A).inv := by
  let _ : InnerProductCategory C := toInnerProductCategory C
  rw [innerAdjoint_def, ipUnitaryIso_eq B, ipUnitaryIso_eq A]

end UnitaryCategory

/-! ### The adjoint-involution dagger category `AdjointDagger C` -/

/-- Type wrapper equipping an `InnerProductCategory C` with its strict adjoint-involution
`DaggerCategory` structure `(C, (-)^*)`, where `f† := innerAdjoint f`. -/
structure AdjointDagger (C : Type u) : Type u where
  /-- Wrap an object of `C` into `AdjointDagger C`. -/
  of ::
  /-- Underlying object of `C`. -/
  as : C

namespace AdjointDagger

/-- Category structure on `AdjointDagger C` inherited from `C`. -/
instance instCategory {C : Type u} [Category.{v} C] : Category.{v} (AdjointDagger C) where
  Hom X Y := X.as ⟶ Y.as
  id X := 𝟙 X.as
  comp f g := f ≫ g
  id_comp := Category.id_comp
  comp_id := Category.comp_id
  assoc := Category.assoc

/-- Strict `DaggerCategory` structure on `AdjointDagger C` with `f† := innerAdjoint f`. -/
instance instDaggerCategory {C : Type u} [Category.{v} C] [InvolutiveCategory C]
    [InnerProductCategory C] : DaggerCategory.{v} (AdjointDagger C) where
  dagger {X Y} f := innerAdjoint (C := C) (A := X.as) (B := Y.as) f
  dagger_id X := innerAdjoint_id (C := C) X.as
  dagger_comp {X Y Z} f g := innerAdjoint_comp (C := C) (A := X.as) (B := Y.as) (D := Z.as) f g
  dagger_dagger {X Y} f := innerAdjoint_innerAdjoint (C := C) (A := X.as) (B := Y.as) f

/-- In `AdjointDagger C`, `f†` unfolds to `innerAdjoint f` in `C`. -/
@[simp, grind =]
theorem dagger_eq {C : Type u} [Category.{v} C] [InvolutiveCategory C] [InnerProductCategory C]
    {X Y : AdjointDagger C} (f : X ⟶ Y) :
    (f† : Y ⟶ X) = innerAdjoint (C := C) (A := X.as) (B := Y.as) f :=
  rfl

/-- Forward underlying functor `C ⥤ AdjointDagger C`. -/
@[implicit_reducible]
def toFunctor (C : Type u) [Category.{v} C] : C ⥤ AdjointDagger C where
  obj X := of X
  map f := f

/-- Inverse underlying functor `AdjointDagger C ⥤ C`. -/
@[implicit_reducible]
def fromFunctor (C : Type u) [Category.{v} C] : AdjointDagger C ⥤ C where
  obj X := X.as
  map f := f

end AdjointDagger

namespace InnerProductCategory

/-- Forward involutive functor `V_C = (Id, φ⁻¹) : C → AdjointDagger C`. -/
@[implicit_reducible]
def toAdjointDaggerInvolutive (C : Type u) [Category.{v} C] [InvolutiveCategory C]
    [InnerProductCategory C] : InvolutiveFunctor C (AdjointDagger C) where
  toFunctor := AdjointDagger.toFunctor C
  preservator := NatIso.ofComponents
    (fun X ↦
      { hom := (ipUnitaryIso X.unop).inv
        inv := (ipUnitaryIso X.unop).hom
        hom_inv_id := (ipUnitaryIso X.unop).inv_hom_id
        inv_hom_id := (ipUnitaryIso X.unop).hom_inv_id })
    (fun {X Y} f ↦ by
      change daggerMap f.unop ≫ (ipUnitaryIso Y.unop).inv =
        (ipUnitaryIso X.unop).inv ≫ innerAdjoint (C := C) f.unop
      rw [innerAdjoint_def, Iso.inv_hom_id_assoc])
  coherence X := by
    let _ : UnitaryCategory C := toUnitaryCategory C
    change (involutorIso X).hom ≫ (unitaryIso (daggerObj X)).inv =
      𝟙 X ≫ innerAdjoint (C := C) (unitaryIso X).inv
    rw [Category.id_comp, innerAdjoint_def]
    change (involutorIso X).hom ≫ (unitaryIso (daggerObj X)).inv =
      (unitaryIso X).hom ≫ daggerMap (unitaryIso X).inv ≫ (unitaryIso (daggerObj X)).inv
    rw [← UnitaryCategory.unitaryIso_daggerObj_hom X, Iso.hom_inv_id, Category.comp_id]
    have hcomp := UnitaryCategory.unitaryIso_hom_comp_daggerObj_hom X
    rw [← hcomp, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- Forward inner-product-preserving functor `V_C = (Id, φ⁻¹) : C → AdjointDagger C` strictifying
an inner product category to its adjoint-involution dagger category. -/
@[implicit_reducible]
def toAdjointDagger (C : Type u) [Category.{v} C] [InvolutiveCategory C] [InnerProductCategory C] :
    InnerProductFunctor C (AdjointDagger C) where
  toInvolutiveFunctor := toAdjointDaggerInvolutive C
  preservesInnerProduct {A B X} f g := by
    change f ≫ innerAdjoint (C := C) (A := B) (B := X) g =
      CategoryTheory.innerProd (C := C) f g ≫ (ipUnitaryIso B).inv
    rw [innerAdjoint_def, innerProd_eq_comp_ipUnitaryIso, Category.assoc, Category.assoc]

/-- Inverse involutive functor `V_C⁻¹ = (Id, φ) : AdjointDagger C → C`. -/
@[implicit_reducible]
def fromAdjointDaggerInvolutive (C : Type u) [Category.{v} C] [InvolutiveCategory C]
    [InnerProductCategory C] : InvolutiveFunctor (AdjointDagger C) C where
  toFunctor := AdjointDagger.fromFunctor C
  preservator := NatIso.ofComponents
    (fun X ↦ ipUnitaryIso X.unop.as)
    (fun {X Y} f ↦ by
      change innerAdjoint (C := C) f.unop ≫ (ipUnitaryIso Y.unop.as).hom =
        (ipUnitaryIso X.unop.as).hom ≫ daggerMap f.unop
      rw [innerAdjoint_def, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id])
  coherence X := by
    let _ : UnitaryCategory C := toUnitaryCategory C
    change 𝟙 X.as ≫ (unitaryIso X.as).hom =
      (involutorIso X.as).hom ≫ daggerMap (unitaryIso X.as).hom
    rw [Category.id_comp, ← UnitaryCategory.unitaryIso_hom_eq_involutor_comp_daggerMap]

/-- Inverse inner-product-preserving functor `V_C⁻¹ = (Id, φ) : AdjointDagger C → C`. -/
@[implicit_reducible]
def fromAdjointDagger (C : Type u) [Category.{v} C] [InvolutiveCategory C]
    [InnerProductCategory C] :
    InnerProductFunctor (AdjointDagger C) C where
  toInvolutiveFunctor := fromAdjointDaggerInvolutive C
  preservesInnerProduct {A B X} f g := by
    let f' : A.as ⟶ X.as := f
    let g' : B.as ⟶ X.as := g
    change CategoryTheory.innerProd (C := C) f' g' =
      (f' ≫ innerAdjoint (C := C) g') ≫ (ipUnitaryIso B.as).hom
    rw [innerAdjoint_def, innerProd_eq_comp_ipUnitaryIso]
    simp only [Category.assoc]
    rw [Iso.inv_hom_id, Category.comp_id]

/-- Strict right-inverse law `(toAdjointDagger C).comp (fromAdjointDagger C) = id C`. -/
@[simp, grind =]
theorem toAdjointDagger_comp_fromAdjointDagger (C : Type u) [Category.{v} C] [InvolutiveCategory C]
    [InnerProductCategory C] :
    (toAdjointDagger C).comp (fromAdjointDagger C) = InnerProductFunctor.id C :=
  InnerProductFunctor.ext_toFunctor rfl

/-- Strict left-inverse law
`(fromAdjointDagger C).comp (toAdjointDagger C) = id (AdjointDagger C)`. -/
@[simp, grind =]
theorem fromAdjointDagger_comp_toAdjointDagger (C : Type u) [Category.{v} C] [InvolutiveCategory C]
    [InnerProductCategory C] :
    (fromAdjointDagger C).comp (toAdjointDagger C) = InnerProductFunctor.id (AdjointDagger C) :=
  InnerProductFunctor.ext_toFunctor rfl

end InnerProductCategory

/-! ### Strictification 2-functor and equivalence `UnitaryCat ≃ DaggerTwoCat` -/

namespace UnitaryFunctor

/-- Every unitary functor preserves inner adjoints strictly: `F(f*) = F(f)*`. -/
theorem map_innerAdjoint {C : Type u₁} [Category.{v₁} C] [InvolutiveCategory C] [UnitaryCategory C]
    {D : Type u₂} [Category.{v₂} D] [InvolutiveCategory D] [UnitaryCategory D]
    (F : UnitaryFunctor C D) {A B : C} (f : A ⟶ B) :
    F.toInvolutiveFunctor.toFunctor.map
        (@innerAdjoint C _ _ (UnitaryCategory.toInnerProductCategory C) A B f) =
      @innerAdjoint D _ _ (UnitaryCategory.toInnerProductCategory D)
        (F.toInvolutiveFunctor.toFunctor.obj A) (F.toInvolutiveFunctor.toFunctor.obj B)
        (F.toInvolutiveFunctor.toFunctor.map f) := by
  rw [UnitaryCategory.innerAdjoint_eq, UnitaryCategory.innerAdjoint_eq,
    Functor.map_comp, Functor.map_comp]
  have hFB : F.toInvolutiveFunctor.toFunctor.map (unitaryIso B).hom =
      (unitaryIso (F.toInvolutiveFunctor.toFunctor.obj B)).hom ≫
        (F.toInvolutiveFunctor.preservatorIso B).inv := by
    apply (cancel_mono (F.toInvolutiveFunctor.preservatorIso B).hom).mp
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact F.isUnitary B
  have hFA : (F.toInvolutiveFunctor.preservatorIso A).inv ≫
      F.toInvolutiveFunctor.toFunctor.map (unitaryIso A).inv =
      (unitaryIso (F.toInvolutiveFunctor.toFunctor.obj A)).inv := by
    apply (cancel_epi (unitaryIso (F.toInvolutiveFunctor.toFunctor.obj A)).hom).mp
    rw [Iso.hom_inv_id, ← F.isUnitary A, Category.assoc,
      ← Category.assoc (F.toInvolutiveFunctor.preservatorIso A).hom,
      Iso.hom_inv_id, Category.id_comp, ← Functor.map_comp, Iso.hom_inv_id, Functor.map_id]
  have hnat : (F.toInvolutiveFunctor.preservatorIso B).inv ≫
      F.toInvolutiveFunctor.toFunctor.map (daggerMap f) =
      daggerMap (F.toInvolutiveFunctor.toFunctor.map f) ≫
        (F.toInvolutiveFunctor.preservatorIso A).inv := by
    apply (cancel_epi (F.toInvolutiveFunctor.preservatorIso B).hom).mp
    rw [Iso.hom_inv_id_assoc]
    have hp := F.toInvolutiveFunctor.preservator_hom_naturality f
    change F.toInvolutiveFunctor.toFunctor.map (daggerMap f) ≫
        (F.toInvolutiveFunctor.preservatorIso A).hom =
      (F.toInvolutiveFunctor.preservatorIso B).hom ≫
        daggerMap (F.toInvolutiveFunctor.toFunctor.map f) at hp
    rw [← Category.assoc, ← hp, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [hFB]
  simp only [Category.assoc]
  rw [reassoc_of% hnat, hFA]

end UnitaryFunctor

namespace UnitaryCat

/-- Strict 2-functor `UnitaryCat ⥤ DaggerTwoCat` sending a unitary category `U` to its strict
adjoint-involution dagger category `AdjointDagger U.carrier`, a unitary functor `(F, γ)` to `F`,
and an achiral transformation `α` to `α`. -/
@[implicit_reducible]
def strictifyToDagger : StrictPseudofunctor UnitaryCat.{v, u} DaggerTwoCat.{v, u} :=
  StrictPseudofunctor.mkImplicit
    { obj := fun U ↦
        @DaggerTwoCat.of (AdjointDagger U.carrier)
          (@AdjointDagger.instDaggerCategory U.carrier _ _
            (UnitaryCategory.toInnerProductCategory U.carrier))
      map := fun {U W} F ↦
        @DaggerFunctor.mk (AdjointDagger U.carrier)
          (@AdjointDagger.instDaggerCategory U.carrier _ _
            (UnitaryCategory.toInnerProductCategory U.carrier))
          (AdjointDagger W.carrier)
          (@AdjointDagger.instDaggerCategory W.carrier _ _
            (UnitaryCategory.toInnerProductCategory W.carrier))
          { obj := fun X ↦ AdjointDagger.of (F.toInvolutiveFunctor.toFunctor.obj X.as)
            map := fun f ↦ F.toInvolutiveFunctor.toFunctor.map f
            map_id := fun X ↦ F.toInvolutiveFunctor.toFunctor.map_id X.as
            map_comp := fun f g ↦ F.toInvolutiveFunctor.toFunctor.map_comp f g }
          (fun f ↦ F.map_innerAdjoint f)
      map₂ := fun {U W F G} η ↦
        @DaggerAchiralTrans.mk (AdjointDagger U.carrier)
          (@AdjointDagger.instDaggerCategory U.carrier _ _
            (UnitaryCategory.toInnerProductCategory U.carrier))
          (AdjointDagger W.carrier)
          (@AdjointDagger.instDaggerCategory W.carrier _ _
            (UnitaryCategory.toInnerProductCategory W.carrier))
          _ _
          { app := fun X ↦ η.toNatTrans.app X.as
            naturality := fun {_ _} f ↦ η.toNatTrans.naturality f }
          (fun X ↦ by
            change η.toNatTrans.app X.as ≫
              @innerAdjoint W.carrier _ _ (UnitaryCategory.toInnerProductCategory W.carrier) _ _
                (η.toNatTrans.app X.as) = 𝟙 _
            rw [UnitaryCategory.innerAdjoint_eq,
              AchiralTrans.unitary_conj_assoc F.isUnitary G.isUnitary η X.as,
              Iso.hom_inv_id])
      map₂_id := fun _ ↦ rfl
      map₂_comp := fun _ _ ↦ rfl
      map_id := fun _ ↦ rfl
      map_comp := fun _ _ ↦ rfl
      map₂_whisker_left := fun f _ _ η ↦
        DaggerAchiralTrans.ext (NatTrans.ext (funext fun X ↦
          (Category.comp_id
            (η.toNatTrans.app (f.toInvolutiveFunctor.toFunctor.obj X.as))).symm.trans
            (Category.id_comp _).symm))
      map₂_whisker_right := fun η g ↦
        DaggerAchiralTrans.ext (NatTrans.ext (funext fun X ↦
          (Category.comp_id
            (g.toInvolutiveFunctor.toFunctor.map (η.toNatTrans.app X.as))).symm.trans
            (Category.id_comp _).symm)) }

/-- Unit 1-morphism `V_U = (Id, φ⁻¹) : U ⟶ toUnitaryCat.obj (strictifyToDagger.obj U)` in
`UnitaryCat`. -/
@[implicit_reducible]
def unitToStrictify (U : UnitaryCat.{v, u}) :
    U ⟶ DaggerTwoCat.toUnitaryCat.obj (strictifyToDagger.obj U) where
  toInvolutiveFunctor :=
    @InnerProductCategory.toAdjointDaggerInvolutive U.carrier _ _
      (UnitaryCategory.toInnerProductCategory U.carrier)
  isUnitary X := by
    change (unitaryIso X).hom ≫
      (@InnerProductCategory.ipUnitaryIso U.carrier _ _
        (UnitaryCategory.toInnerProductCategory U.carrier) X).inv = 𝟙 _
    rw [UnitaryCategory.ipUnitaryIso_eq X, Iso.hom_inv_id]

/-- Inverse unit 1-morphism `V_U⁻¹ = (Id, φ) : toUnitaryCat.obj (strictifyToDagger.obj U) ⟶ U` in
`UnitaryCat`. -/
@[implicit_reducible]
def invFromStrictify (U : UnitaryCat.{v, u}) :
    DaggerTwoCat.toUnitaryCat.obj (strictifyToDagger.obj U) ⟶ U where
  toInvolutiveFunctor :=
    @InnerProductCategory.fromAdjointDaggerInvolutive U.carrier _ _
      (UnitaryCategory.toInnerProductCategory U.carrier)
  isUnitary X := by
    change 𝟙 X.as ≫
      (@InnerProductCategory.ipUnitaryIso U.carrier _ _
        (UnitaryCategory.toInnerProductCategory U.carrier) X.as).hom = (unitaryIso X.as).hom
    rw [Category.id_comp, UnitaryCategory.ipUnitaryIso_eq X.as]

/-- Strict 1-cell inverse law `unitToStrictify U ≫ invFromStrictify U = 𝟙 U` in `UnitaryCat`. -/
@[simp, grind =]
theorem unitToStrictify_comp_inv (U : UnitaryCat.{v, u}) :
    unitToStrictify U ≫ invFromStrictify U = 𝟙 U :=
  UnitaryFunctor.ext_toFunctor rfl

/-- Strict 1-cell inverse law `invFromStrictify U ≫ unitToStrictify U = 𝟙 _` in `UnitaryCat`. -/
@[simp, grind =]
theorem invFromStrictify_comp_unit (U : UnitaryCat.{v, u}) :
    invFromStrictify U ≫ unitToStrictify U =
      𝟙 (DaggerTwoCat.toUnitaryCat.obj (strictifyToDagger.obj U)) :=
  UnitaryFunctor.ext_toFunctor rfl

/-- Forward 1-morphism `D ⟶ strictifyToDagger.obj (toUnitaryCat.obj D)` in `DaggerTwoCat` for a
strict dagger category `D`. -/
@[implicit_reducible]
def daggerToStrictify (D : DaggerTwoCat.{v, u}) :
    D ⟶ strictifyToDagger.obj (DaggerTwoCat.toUnitaryCat.obj D) where
  toFunctor := AdjointDagger.toFunctor D.carrier
  map_dagger' f := by
    let _ : UnitaryCategory D.carrier := DaggerCategory.instUnitaryCategory D.carrier
    change f† = @innerAdjoint D.carrier _ _
      (UnitaryCategory.toInnerProductCategory D.carrier) _ _ f
    rw [UnitaryCategory.innerAdjoint_eq]
    change f† = 𝟙 _ ≫ f† ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id]

/-- Inverse counit 1-morphism `strictifyToDagger.obj (toUnitaryCat.obj D) ⟶ D` in `DaggerTwoCat`. -/
@[implicit_reducible]
def invDaggerFromStrictify (D : DaggerTwoCat.{v, u}) :
    strictifyToDagger.obj (DaggerTwoCat.toUnitaryCat.obj D) ⟶ D where
  toFunctor := AdjointDagger.fromFunctor D.carrier
  map_dagger' {X Y} f := by
    let _ : UnitaryCategory D.carrier := DaggerCategory.instUnitaryCategory D.carrier
    let X₀ : D.carrier := X.as
    let Y₀ : D.carrier := Y.as
    let f' : X₀ ⟶ Y₀ := f
    change @innerAdjoint D.carrier _ _
      (UnitaryCategory.toInnerProductCategory D.carrier) X₀ Y₀ f' = f'†
    rw [UnitaryCategory.innerAdjoint_eq]
    change 𝟙 _ ≫ f'† ≫ 𝟙 _ = f'†
    rw [Category.id_comp, Category.comp_id]

/-- Strict 1-cell inverse law `daggerToStrictify D ≫ invDaggerFromStrictify D = 𝟙 D`. -/
@[simp, grind =]
theorem daggerToStrictify_comp_inv (D : DaggerTwoCat.{v, u}) :
    daggerToStrictify D ≫ invDaggerFromStrictify D = 𝟙 D :=
  rfl

/-- Strict 1-cell inverse law `invDaggerFromStrictify D ≫ daggerToStrictify D = 𝟙 _`. -/
@[simp, grind =]
theorem invDaggerFromStrictify_comp_unit (D : DaggerTwoCat.{v, u}) :
    invDaggerFromStrictify D ≫ daggerToStrictify D =
      𝟙 (strictifyToDagger.obj (DaggerTwoCat.toUnitaryCat.obj D)) :=
  rfl

/-- 1-categorical equivalence `UnitaryCat ≌ DaggerTwoCat` between unitary categories and strict
dagger categories with unitary / dagger functors as morphisms. -/
def catEquivDaggerTwoCat : UnitaryCat.{v, u} ≌ DaggerTwoCat.{v, u} where
  functor :=
    { obj := strictifyToDagger.obj
      map := strictifyToDagger.map
      map_id := strictifyToDagger.map_id
      map_comp := strictifyToDagger.map_comp }
  inverse :=
    { obj := DaggerTwoCat.toUnitaryCat.obj
      map := DaggerTwoCat.toUnitaryCat.map
      map_id := DaggerTwoCat.toUnitaryCat.map_id
      map_comp := DaggerTwoCat.toUnitaryCat.map_comp }
  unitIso := NatIso.ofComponents
    (fun U ↦
      { hom := unitToStrictify U
        inv := invFromStrictify U
        hom_inv_id := unitToStrictify_comp_inv U
        inv_hom_id := invFromStrictify_comp_unit U })
    (fun {_ _} _ ↦ UnitaryFunctor.ext_toFunctor rfl)
  counitIso := NatIso.ofComponents
    (fun D ↦
      { hom := invDaggerFromStrictify D
        inv := daggerToStrictify D })
    (fun {_ _} _ ↦ rfl)
  functor_unitIso_comp _ := rfl

/-- Naturality of `unitToStrictify` as a strict equality of 1-cells in `UnitaryCat`. -/
theorem unit_nat_eq {U₁ U₂ : UnitaryCat.{v, u}} (f : U₁ ⟶ U₂) :
    (Pseudofunctor.id UnitaryCat).map f ≫ unitToStrictify U₂ =
      unitToStrictify U₁ ≫
        (strictifyToDagger.toPseudofunctor.comp DaggerTwoCat.toUnitaryCat.toPseudofunctor).map f :=
  UnitaryFunctor.ext_toFunctor rfl

/-- Naturality of `invFromStrictify` as a strict equality of 1-cells in `UnitaryCat`. -/
theorem unitInv_nat_eq {U₁ U₂ : UnitaryCat.{v, u}} (f : U₁ ⟶ U₂) :
    (strictifyToDagger.toPseudofunctor.comp DaggerTwoCat.toUnitaryCat.toPseudofunctor).map f ≫
        invFromStrictify U₂ =
      invFromStrictify U₁ ≫ (Pseudofunctor.id UnitaryCat).map f :=
  UnitaryFunctor.ext_toFunctor rfl

private theorem hom₁_comp_obj {U₁ U₂ U₃ : UnitaryCat.{v, u}} (f : U₁ ⟶ U₂) (g : U₂ ⟶ U₃)
    (X : U₁.carrier) :
    (f ≫ g).toInvolutiveFunctor.toFunctor.obj X =
      g.toInvolutiveFunctor.toFunctor.obj (f.toInvolutiveFunctor.toFunctor.obj X) :=
  rfl

private theorem id_mapId_app (D : DaggerTwoCat.{v, u}) (X : D.carrier) :
    @id (X ⟶ X) ((DaggerTwoCat.toUnitaryCat.toPseudofunctor.mapId D).hom.toNatTrans.app X) =
      𝟙 X :=
  UnitaryFunctor.eqToHom_toNatTrans_app_of_eq (DaggerTwoCat.toUnitaryCat.map_id D) X rfl

private theorem id_dag_mapId_app (D : DaggerTwoCat.{v, u}) (X : D.carrier) :
    @id (AdjointDagger.of X ⟶ AdjointDagger.of X)
      ((DaggerTwoCat.toUnitaryCat.toPseudofunctor.mapId D).hom.toNatTrans.app X) =
      𝟙 (AdjointDagger.of X) :=
  UnitaryFunctor.eqToHom_toNatTrans_app_of_eq (DaggerTwoCat.toUnitaryCat.map_id D) X rfl

private theorem id_mapComp_app {D₁ D₂ D₃ : DaggerTwoCat.{v, u}} (f : D₁ ⟶ D₂)
    (g : D₂ ⟶ D₃) (X : D₁.carrier) :
    @id (g.toFunctor.obj (f.toFunctor.obj X) ⟶ g.toFunctor.obj (f.toFunctor.obj X))
      ((DaggerTwoCat.toUnitaryCat.toPseudofunctor.mapComp f g).hom.toNatTrans.app X) =
      𝟙 (g.toFunctor.obj (f.toFunctor.obj X)) :=
  UnitaryFunctor.eqToHom_toNatTrans_app_of_eq (DaggerTwoCat.toUnitaryCat.map_comp f g) X rfl

private theorem id_dag_mapComp_app {D₁ D₂ D₃ : DaggerTwoCat.{v, u}} (f : D₁ ⟶ D₂)
    (g : D₂ ⟶ D₃) (X : D₁.carrier) :
    @id (AdjointDagger.of (g.toFunctor.obj (f.toFunctor.obj X)) ⟶
        AdjointDagger.of (g.toFunctor.obj (f.toFunctor.obj X)))
      ((DaggerTwoCat.toUnitaryCat.toPseudofunctor.mapComp f g).hom.toNatTrans.app X) =
      𝟙 (AdjointDagger.of (g.toFunctor.obj (f.toFunctor.obj X))) :=
  UnitaryFunctor.eqToHom_toNatTrans_app_of_eq (DaggerTwoCat.toUnitaryCat.map_comp f g) X rfl

private theorem id_strictify_mapId_app (U : UnitaryCat.{v, u})
    (X : AdjointDagger U.carrier) :
    @id (X ⟶ X)
      ((DaggerTwoCat.toUnitaryCat.toPseudofunctor.mapId
        (strictifyToDagger.obj U)).hom.toNatTrans.app X) = 𝟙 X :=
  id_mapId_app (strictifyToDagger.obj U) X

private theorem id_strictify_as_mapId_app (U : UnitaryCat.{v, u})
    (X : AdjointDagger U.carrier) :
    @id (X.as ⟶ X.as)
      ((DaggerTwoCat.toUnitaryCat.toPseudofunctor.mapId
        (strictifyToDagger.obj U)).hom.toNatTrans.app X) = 𝟙 X.as :=
  id_mapId_app (strictifyToDagger.obj U) X

private theorem id_strictify_of_mapComp_app {U₁ U₂ U₃ : UnitaryCat.{v, u}}
    (f : U₁ ⟶ U₂) (g : U₂ ⟶ U₃) (X : U₁.carrier) :
    @id (AdjointDagger.of
        (g.toInvolutiveFunctor.toFunctor.obj (f.toInvolutiveFunctor.toFunctor.obj X)) ⟶
      AdjointDagger.of
        (g.toInvolutiveFunctor.toFunctor.obj (f.toInvolutiveFunctor.toFunctor.obj X)))
      ((DaggerTwoCat.toUnitaryCat.toPseudofunctor.mapComp
        (strictifyToDagger.map f) (strictifyToDagger.map g)).hom.toNatTrans.app
        (AdjointDagger.of X)) = 𝟙 _ :=
  id_mapComp_app (strictifyToDagger.map f) (strictifyToDagger.map g) (AdjointDagger.of X)

private theorem id_strictify_as_mapComp_app {U₁ U₂ U₃ : UnitaryCat.{v, u}}
    (f : U₁ ⟶ U₂) (g : U₂ ⟶ U₃) (X : AdjointDagger U₁.carrier) :
    @id (g.toInvolutiveFunctor.toFunctor.obj (f.toInvolutiveFunctor.toFunctor.obj X.as) ⟶
        g.toInvolutiveFunctor.toFunctor.obj (f.toInvolutiveFunctor.toFunctor.obj X.as))
      ((DaggerTwoCat.toUnitaryCat.toPseudofunctor.mapComp
        (strictifyToDagger.map f) (strictifyToDagger.map g)).hom.toNatTrans.app X) = 𝟙 _ :=
  id_mapComp_app (strictifyToDagger.map f) (strictifyToDagger.map g) X

private theorem id_toUnitary_strictify_map_id {U₁ U₂ : UnitaryCat.{v, u}} (f : U₁ ⟶ U₂)
    (X : AdjointDagger U₁.carrier) :
    @id (AdjointDagger.of (f.toInvolutiveFunctor.toFunctor.obj X.as) ⟶
        AdjointDagger.of (f.toInvolutiveFunctor.toFunctor.obj X.as))
      ((DaggerTwoCat.toUnitaryCat.toPseudofunctor.map
        (strictifyToDagger.toPseudofunctor.map f)).toInvolutiveFunctor.toFunctor.map (𝟙 X)) =
      𝟙 _ :=
  f.toInvolutiveFunctor.toFunctor.map_id X.as

private theorem id_toUnitary_strictify_of_map_id {U₁ U₂ : UnitaryCat.{v, u}} (f : U₁ ⟶ U₂)
    (X : U₁.carrier) :
    @id (AdjointDagger.of (f.toInvolutiveFunctor.toFunctor.obj X) ⟶
        AdjointDagger.of (f.toInvolutiveFunctor.toFunctor.obj X))
      ((DaggerTwoCat.toUnitaryCat.toPseudofunctor.map
        (strictifyToDagger.toPseudofunctor.map f)).toInvolutiveFunctor.toFunctor.map
        (𝟙 (AdjointDagger.of X))) = 𝟙 _ :=
  f.toInvolutiveFunctor.toFunctor.map_id X

private theorem id_strictify_toUnitary_map_id {D₁ D₂ : DaggerTwoCat.{v, u}} (f : D₁ ⟶ D₂)
    (X : AdjointDagger D₁.carrier) :
    @id (AdjointDagger.of (f.toFunctor.obj X.as) ⟶ AdjointDagger.of (f.toFunctor.obj X.as))
      ((strictifyToDagger.toPseudofunctor.map
        (DaggerTwoCat.toUnitaryCat.toPseudofunctor.map f)).toFunctor.map (𝟙 X)) = 𝟙 _ :=
  f.toFunctor.map_id X.as

private theorem id_strictify_toUnitary_of_map_id {D₁ D₂ : DaggerTwoCat.{v, u}} (f : D₁ ⟶ D₂)
    (X : D₁.carrier) :
    @id (AdjointDagger.of (f.toFunctor.obj X) ⟶ AdjointDagger.of (f.toFunctor.obj X))
      ((strictifyToDagger.toPseudofunctor.map
        (DaggerTwoCat.toUnitaryCat.toPseudofunctor.map f)).toFunctor.map
        (𝟙 (AdjointDagger.of X))) = 𝟙 _ :=
  f.toFunctor.map_id X

private theorem id_unit_nat_app {U₁ U₂ : UnitaryCat.{v, u}} (f : U₁ ⟶ U₂)
    (X : U₁.carrier) :
    @id (AdjointDagger.of (f.toInvolutiveFunctor.toFunctor.obj X) ⟶
        AdjointDagger.of (f.toInvolutiveFunctor.toFunctor.obj X))
      ((eqToIso (unit_nat_eq f)).hom.toNatTrans.app X) = 𝟙 _ :=
  UnitaryFunctor.eqToHom_toNatTrans_app_of_eq (unit_nat_eq f) X rfl

private theorem id_as_unit_nat_app {U₁ U₂ : UnitaryCat.{v, u}} (f : U₁ ⟶ U₂)
    (X : U₁.carrier) :
    @id (f.toInvolutiveFunctor.toFunctor.obj X ⟶ f.toInvolutiveFunctor.toFunctor.obj X)
      ((eqToIso (unit_nat_eq f)).hom.toNatTrans.app X) = 𝟙 _ :=
  UnitaryFunctor.eqToHom_toNatTrans_app_of_eq (unit_nat_eq f) X rfl

private theorem id_unit_nat_id_app (U : UnitaryCat.{v, u}) (X : U.carrier) :
    @id (AdjointDagger.of X ⟶ AdjointDagger.of X)
      ((eqToIso (unit_nat_eq (𝟙 U))).hom.toNatTrans.app X) = 𝟙 (AdjointDagger.of X) :=
  UnitaryFunctor.eqToHom_toNatTrans_app_of_eq (unit_nat_eq (𝟙 U)) X rfl

private theorem id_unitInv_nat_app {U₁ U₂ : UnitaryCat.{v, u}} (f : U₁ ⟶ U₂)
    (X : AdjointDagger U₁.carrier) :
    @id (f.toInvolutiveFunctor.toFunctor.obj X.as ⟶
        f.toInvolutiveFunctor.toFunctor.obj X.as)
      ((eqToIso (unitInv_nat_eq f)).hom.toNatTrans.app X) = 𝟙 _ :=
  UnitaryFunctor.eqToHom_toNatTrans_app_of_eq (unitInv_nat_eq f) X rfl

private theorem id_dag_unitInv_nat_app {U₁ U₂ : UnitaryCat.{v, u}} (f : U₁ ⟶ U₂)
    (X : AdjointDagger U₁.carrier) :
    @id (AdjointDagger.of (f.toInvolutiveFunctor.toFunctor.obj X.as) ⟶
        AdjointDagger.of (f.toInvolutiveFunctor.toFunctor.obj X.as))
      ((eqToIso (unitInv_nat_eq f)).hom.toNatTrans.app X) = 𝟙 _ :=
  UnitaryFunctor.eqToHom_toNatTrans_app_of_eq (unitInv_nat_eq f) X rfl

private theorem id_unitInv_nat_of_app {U₁ U₂ : UnitaryCat.{v, u}} (f : U₁ ⟶ U₂)
    (X : U₁.carrier) :
    @id (f.toInvolutiveFunctor.toFunctor.obj X ⟶ f.toInvolutiveFunctor.toFunctor.obj X)
      ((eqToIso (unitInv_nat_eq f)).hom.toNatTrans.app (AdjointDagger.of X)) = 𝟙 _ :=
  UnitaryFunctor.eqToHom_toNatTrans_app_of_eq (unitInv_nat_eq f) (AdjointDagger.of X) rfl

private theorem id_unitInv_nat_id_app (U : UnitaryCat.{v, u}) (X : AdjointDagger U.carrier) :
    @id (X.as ⟶ X.as) ((eqToIso (unitInv_nat_eq (𝟙 U))).hom.toNatTrans.app X) = 𝟙 X.as :=
  UnitaryFunctor.eqToHom_toNatTrans_app_of_eq (unitInv_nat_eq (𝟙 U)) X rfl

private theorem id_unitInv_nat_comp_app {U₁ U₂ U₃ : UnitaryCat.{v, u}}
    (f : U₁ ⟶ U₂) (g : U₂ ⟶ U₃) (X : AdjointDagger U₁.carrier) :
    @id (g.toInvolutiveFunctor.toFunctor.obj (f.toInvolutiveFunctor.toFunctor.obj X.as) ⟶
        g.toInvolutiveFunctor.toFunctor.obj (f.toInvolutiveFunctor.toFunctor.obj X.as))
      ((eqToIso (unitInv_nat_eq (f ≫ g))).hom.toNatTrans.app X) = 𝟙 _ :=
  UnitaryFunctor.eqToHom_toNatTrans_app_of_eq (unitInv_nat_eq (f ≫ g)) X rfl

private theorem id_unit_comp_inv_app (U : UnitaryCat.{v, u}) (X : U.carrier) :
    @id (X ⟶ X) ((eqToIso (unitToStrictify_comp_inv U).symm).hom.toNatTrans.app X) = 𝟙 X :=
  UnitaryFunctor.eqToHom_toNatTrans_app_of_eq (unitToStrictify_comp_inv U).symm X rfl

private theorem id_inv_comp_unit_app (U : UnitaryCat.{v, u}) (X : AdjointDagger U.carrier) :
    @id (X ⟶ X) ((eqToIso (invFromStrictify_comp_unit U)).hom.toNatTrans.app X) = 𝟙 X :=
  UnitaryFunctor.eqToHom_toNatTrans_app_of_eq (invFromStrictify_comp_unit U) X rfl

/-- Biequivalence of 2-categories `TauCeti.Biequivalence UnitaryCat DaggerTwoCat` between unitary
categories and strict dagger categories. -/
noncomputable def biequivalenceDaggerTwoCat :
    TauCeti.Biequivalence UnitaryCat.{v, u} DaggerTwoCat.{v, u} where
  functor := strictifyToDagger.toPseudofunctor
  inverse := DaggerTwoCat.toUnitaryCat.toPseudofunctor
  unitEquiv := Bicategory.Equivalence.mkOfAdjointifyCounit
    (f :=
      { app := fun U ↦ unitToStrictify U
        naturality := fun f ↦ eqToIso (unit_nat_eq f)
        naturality_naturality := fun {U₁ _ f g} η ↦
          UnitaryFunctor.hom_ext (NatTrans.ext (funext fun X ↦
            (fun (X₀ : U₁.carrier) ↦
              let Y₁ := AdjointDagger.of (f.toInvolutiveFunctor.toFunctor.obj X₀)
              let Y₂ := AdjointDagger.of (g.toInvolutiveFunctor.toFunctor.obj X₀)
              (by simp only [Y₁, Y₂, id_unit_nat_app, Category.comp_id, Category.id_comp] :
                @id (Y₁ ⟶ Y₂) (η.toNatTrans.app X₀) ≫
                  @id (Y₂ ⟶ Y₂) ((eqToIso (unit_nat_eq g)).hom.toNatTrans.app X₀) =
                @id (Y₁ ⟶ Y₁) ((eqToIso (unit_nat_eq f)).hom.toNatTrans.app X₀) ≫
                  @id (Y₁ ⟶ Y₂) (η.toNatTrans.app X₀))) X))
        naturality_id := fun U ↦
          UnitaryFunctor.hom_ext (NatTrans.ext (funext fun X ↦
            (fun (X₀ : U.carrier) ↦
              let Y := AdjointDagger.of X₀
              (by simp only [Y, id_unit_nat_id_app, id_strictify_mapId_app,
                    Category.id_comp] :
                @id (Y ⟶ Y) ((eqToIso (unit_nat_eq (𝟙 U))).hom.toNatTrans.app X₀) ≫
                  (𝟙 Y ≫
                    @id (Y ⟶ Y) ((DaggerTwoCat.toUnitaryCat.toPseudofunctor.mapId
                      (strictifyToDagger.obj U)).hom.toNatTrans.app Y)) =
                𝟙 Y ≫ 𝟙 Y ≫ 𝟙 Y)) X))
        naturality_comp := fun {U₁ _ _} f g ↦
          UnitaryFunctor.hom_ext (NatTrans.ext (funext fun X ↦
            (fun (X₀ : U₁.carrier) ↦
              let Y₁ := AdjointDagger.of (f.toInvolutiveFunctor.toFunctor.obj X₀)
              let Y := AdjointDagger.of
                (g.toInvolutiveFunctor.toFunctor.obj (f.toInvolutiveFunctor.toFunctor.obj X₀))
              (by simp only [Y₁, Y, id_strictify_of_mapComp_app, id_unit_nat_app, hom₁_comp_obj,
                    id_toUnitary_strictify_of_map_id, Category.id_comp] :
                @id (Y ⟶ Y) ((eqToIso (unit_nat_eq (f ≫ g))).hom.toNatTrans.app X₀) ≫
                  (𝟙 Y ≫
                    @id (Y ⟶ Y) ((DaggerTwoCat.toUnitaryCat.toPseudofunctor.mapComp
                      (strictifyToDagger.map f) (strictifyToDagger.map g)).hom.toNatTrans.app
                      (AdjointDagger.of X₀))) =
                𝟙 Y ≫ 𝟙 Y ≫
                  @id (Y ⟶ Y) ((eqToIso (unit_nat_eq g)).hom.toNatTrans.app
                    (f.toInvolutiveFunctor.toFunctor.obj X₀)) ≫
                  𝟙 Y ≫
                  @id (Y ⟶ Y) ((DaggerTwoCat.toUnitaryCat.toPseudofunctor.map
                    (strictifyToDagger.toPseudofunctor.map g)).toInvolutiveFunctor.toFunctor.map
                    (@id (Y₁ ⟶ Y₁) ((eqToIso (unit_nat_eq f)).hom.toNatTrans.app X₀))) ≫
                  𝟙 Y)) X)) })
    (g :=
      { app := fun U ↦ invFromStrictify U
        naturality := fun f ↦ eqToIso (unitInv_nat_eq f)
        naturality_naturality := fun {U₁ _ f g} η ↦
          UnitaryFunctor.hom_ext (NatTrans.ext (funext fun X ↦
            (fun (X₀ : AdjointDagger U₁.carrier) ↦
              let Y₁ := f.toInvolutiveFunctor.toFunctor.obj X₀.as
              let Y₂ := g.toInvolutiveFunctor.toFunctor.obj X₀.as
              (by simp only [Y₁, Y₂, id_unitInv_nat_app, Category.comp_id, Category.id_comp] :
                @id (Y₁ ⟶ Y₂) (η.toNatTrans.app X₀.as) ≫
                  @id (Y₂ ⟶ Y₂) ((eqToIso (unitInv_nat_eq g)).hom.toNatTrans.app X₀) =
                @id (Y₁ ⟶ Y₁) ((eqToIso (unitInv_nat_eq f)).hom.toNatTrans.app X₀) ≫
                  @id (Y₁ ⟶ Y₂) (η.toNatTrans.app X₀.as))) X))
        naturality_id := fun U ↦
          UnitaryFunctor.hom_ext (NatTrans.ext (funext fun X ↦
            (fun (X₀ : AdjointDagger U.carrier) ↦
              (by simp only [id_unitInv_nat_id_app, id_strictify_as_mapId_app,
                    Category.id_comp] :
                @id (X₀.as ⟶ X₀.as) ((eqToIso (unitInv_nat_eq (𝟙 U))).hom.toNatTrans.app X₀) ≫
                  𝟙 X₀.as =
                (𝟙 X₀.as ≫
                  @id (X₀.as ⟶ X₀.as) ((DaggerTwoCat.toUnitaryCat.toPseudofunctor.mapId
                    (strictifyToDagger.obj U)).hom.toNatTrans.app X₀)) ≫ 𝟙 X₀.as ≫ 𝟙 X₀.as)) X))
        naturality_comp := fun {U₁ _ _} f g ↦
          UnitaryFunctor.hom_ext (NatTrans.ext (funext fun X ↦
            (fun (X₀ : AdjointDagger U₁.carrier) ↦
              let Y₁ := f.toInvolutiveFunctor.toFunctor.obj X₀.as
              let Y := g.toInvolutiveFunctor.toFunctor.obj Y₁
              (by simp only [Y₁, Y, id_unitInv_nat_comp_app, id_strictify_as_mapComp_app,
                    id_unitInv_nat_app, id_unitInv_nat_of_app, Functor.map_id, Category.id_comp] :
                @id (Y ⟶ Y) ((eqToIso (unitInv_nat_eq (f ≫ g))).hom.toNatTrans.app X₀) ≫ 𝟙 Y =
                (𝟙 Y ≫
                  @id (Y ⟶ Y) ((DaggerTwoCat.toUnitaryCat.toPseudofunctor.mapComp
                    (strictifyToDagger.map f) (strictifyToDagger.map g)).hom.toNatTrans.app X₀)) ≫
                  𝟙 Y ≫
                  @id (Y ⟶ Y) ((eqToIso (unitInv_nat_eq g)).hom.toNatTrans.app
                    (AdjointDagger.of Y₁)) ≫
                  𝟙 Y ≫
                  g.toInvolutiveFunctor.toFunctor.map
                    (@id (Y₁ ⟶ Y₁) ((eqToIso (unitInv_nat_eq f)).hom.toNatTrans.app X₀)) ≫
                    𝟙 Y)) X)) })
    (Pseudofunctor.StrongTrans.isoMk
      (fun U ↦ eqToIso (unitToStrictify_comp_inv U).symm)
      (fun {U₁ U₂} f ↦
        UnitaryFunctor.hom_ext (NatTrans.ext (funext fun X ↦
          (fun (X₀ : U₁.carrier) ↦
            let Y : U₂.carrier := f.toInvolutiveFunctor.toFunctor.obj X₀
            (by simp only [Y, id_unit_comp_inv_app, id_as_unit_nat_app,
                  id_unitInv_nat_of_app, Functor.map_id, Category.id_comp] :
              @id (Y ⟶ Y) ((eqToIso (unitToStrictify_comp_inv U₂).symm).hom.toNatTrans.app Y) ≫
                (𝟙 Y ≫
                  @id (Y ⟶ Y) ((eqToIso (unit_nat_eq f)).hom.toNatTrans.app X₀) ≫ 𝟙 Y ≫
                  @id (Y ⟶ Y) ((eqToIso (unitInv_nat_eq f)).hom.toNatTrans.app
                    (AdjointDagger.of X₀)) ≫ 𝟙 Y) =
              (𝟙 Y ≫ 𝟙 Y) ≫
                f.toInvolutiveFunctor.toFunctor.map
                  (@id (X₀ ⟶ X₀)
                    ((eqToIso (unitToStrictify_comp_inv U₁).symm).hom.toNatTrans.app X₀)))) X))))
    (Pseudofunctor.StrongTrans.isoMk
      (fun U ↦ eqToIso (invFromStrictify_comp_unit U))
      (fun {U₁ U₂} f ↦
        UnitaryFunctor.hom_ext (NatTrans.ext (funext fun X ↦
          (fun (X₀ : AdjointDagger U₁.carrier) ↦
            let Y : AdjointDagger U₂.carrier :=
              AdjointDagger.of (f.toInvolutiveFunctor.toFunctor.obj X₀.as)
            (by simp only [Y, id_inv_comp_unit_app, id_dag_unitInv_nat_app,
                  id_unit_nat_app, id_toUnitary_strictify_map_id, Category.id_comp] :
              @id (Y ⟶ Y) ((eqToIso (invFromStrictify_comp_unit U₂)).hom.toNatTrans.app Y) ≫
                (𝟙 Y ≫ 𝟙 Y) =
              (𝟙 Y ≫
                @id (Y ⟶ Y) ((eqToIso (unitInv_nat_eq f)).hom.toNatTrans.app X₀) ≫ 𝟙 Y ≫
                @id (Y ⟶ Y) ((eqToIso (unit_nat_eq f)).hom.toNatTrans.app X₀.as) ≫ 𝟙 Y) ≫
                @id (Y ⟶ Y) ((DaggerTwoCat.toUnitaryCat.toPseudofunctor.map
                  (strictifyToDagger.toPseudofunctor.map f)).toInvolutiveFunctor.toFunctor.map
                  (@id (X₀ ⟶ X₀)
                    ((eqToIso (invFromStrictify_comp_unit U₁)).hom.toNatTrans.app X₀))))) X))))
  counitEquiv := Bicategory.Equivalence.mkOfAdjointifyCounit
    (f :=
      { app := fun D ↦ invDaggerFromStrictify D
        naturality := fun _ ↦ Iso.refl _
        naturality_naturality := fun {D₁ _ f g} η ↦
          DaggerAchiralTrans.ext (NatTrans.ext (funext fun X ↦
            (fun (X₀ : AdjointDagger D₁.carrier) ↦
              let Y₁ := f.toFunctor.obj X₀.as
              let Y₂ := g.toFunctor.obj X₀.as
              (by simp only [Category.comp_id, Category.id_comp] :
                @id (Y₁ ⟶ Y₂) (η.toNatTrans.app X₀.as) ≫ 𝟙 Y₂ =
                𝟙 Y₁ ≫ @id (Y₁ ⟶ Y₂) (η.toNatTrans.app X₀.as))) X))
        naturality_id := fun D ↦
          DaggerAchiralTrans.ext (NatTrans.ext (funext fun X ↦
            (fun (X₀ : AdjointDagger D.carrier) ↦
              (by simp only [id_mapId_app, Category.id_comp] :
                (𝟙 X₀.as ≫ 𝟙 X₀.as : X₀.as ⟶ X₀.as) =
                (@id (X₀.as ⟶ X₀.as)
                  ((DaggerTwoCat.toUnitaryCat.toPseudofunctor.mapId D).hom.toNatTrans.app X₀.as) ≫
                  𝟙 X₀.as) ≫ 𝟙 X₀.as ≫ 𝟙 X₀.as)) X))
        naturality_comp := fun {D₁ _ _} f g ↦
          DaggerAchiralTrans.ext (NatTrans.ext (funext fun X ↦
            (fun (X₀ : AdjointDagger D₁.carrier) ↦
              let Y := g.toFunctor.obj (f.toFunctor.obj X₀.as)
              (by simp only [Y, id_mapComp_app, Functor.map_id, Category.id_comp] :
                (𝟙 Y ≫ 𝟙 Y : Y ⟶ Y) =
                (@id (Y ⟶ Y)
                  ((DaggerTwoCat.toUnitaryCat.toPseudofunctor.mapComp f g).hom.toNatTrans.app
                    X₀.as) ≫ 𝟙 Y) ≫
                  𝟙 Y ≫ 𝟙 Y ≫ 𝟙 Y ≫ g.toFunctor.map (𝟙 (f.toFunctor.obj X₀.as)) ≫ 𝟙 Y)) X)) })
    (g :=
      { app := fun D ↦ daggerToStrictify D
        naturality := fun _ ↦ Iso.refl _
        naturality_naturality := fun {D₁ _ f g} η ↦
          DaggerAchiralTrans.ext (NatTrans.ext (funext fun X ↦
            (fun (X₀ : D₁.carrier) ↦
              let Y₁ := AdjointDagger.of (f.toFunctor.obj X₀)
              let Y₂ := AdjointDagger.of (g.toFunctor.obj X₀)
              (by simp only [Category.comp_id, Category.id_comp] :
                @id (Y₁ ⟶ Y₂) (η.toNatTrans.app X₀) ≫ 𝟙 Y₂ =
                𝟙 Y₁ ≫ @id (Y₁ ⟶ Y₂) (η.toNatTrans.app X₀))) X))
        naturality_id := fun D ↦
          DaggerAchiralTrans.ext (NatTrans.ext (funext fun X ↦
            (fun (X₀ : D.carrier) ↦
              let Y := AdjointDagger.of X₀
              (by simp only [Y, id_dag_mapId_app, Category.id_comp] :
                𝟙 Y ≫
                  (@id (Y ⟶ Y)
                    ((DaggerTwoCat.toUnitaryCat.toPseudofunctor.mapId D).hom.toNatTrans.app X₀) ≫
                    𝟙 Y) =
                𝟙 Y ≫ 𝟙 Y ≫ 𝟙 Y)) X))
        naturality_comp := fun {D₁ _ _} f g ↦
          DaggerAchiralTrans.ext (NatTrans.ext (funext fun X ↦
            (fun (X₀ : D₁.carrier) ↦
              let Y₁ := AdjointDagger.of (f.toFunctor.obj X₀)
              let Y := AdjointDagger.of (g.toFunctor.obj (f.toFunctor.obj X₀))
              (by simp only [Y₁, Y, id_dag_mapComp_app, id_strictify_toUnitary_of_map_id,
                    Category.id_comp] :
                𝟙 Y ≫
                  (@id (Y ⟶ Y)
                    ((DaggerTwoCat.toUnitaryCat.toPseudofunctor.mapComp f g).hom.toNatTrans.app
                      X₀) ≫ 𝟙 Y) =
                𝟙 Y ≫ 𝟙 Y ≫ 𝟙 Y ≫ 𝟙 Y ≫
                  @id (Y ⟶ Y) ((strictifyToDagger.toPseudofunctor.map
                    (DaggerTwoCat.toUnitaryCat.toPseudofunctor.map g)).toFunctor.map (𝟙 Y₁)) ≫
                  𝟙 Y)) X)) })
    (Pseudofunctor.StrongTrans.isoMk
      (fun _ ↦ Iso.refl _)
      (fun {D₁ _} f ↦
        DaggerAchiralTrans.ext (NatTrans.ext (funext fun X ↦
          (fun (X₀ : AdjointDagger D₁.carrier) ↦
            let Y := AdjointDagger.of (f.toFunctor.obj X₀.as)
            (by simp only [Y, id_strictify_toUnitary_map_id, Category.id_comp] :
              (𝟙 Y ≫ 𝟙 Y ≫ 𝟙 Y ≫ 𝟙 Y ≫ 𝟙 Y ≫ 𝟙 Y : Y ⟶ Y) =
              (𝟙 Y ≫ 𝟙 Y) ≫
                @id (Y ⟶ Y) ((strictifyToDagger.toPseudofunctor.map
                  (DaggerTwoCat.toUnitaryCat.toPseudofunctor.map f)).toFunctor.map (𝟙 X₀)))) X))))
    (Pseudofunctor.StrongTrans.isoMk
      (fun _ ↦ Iso.refl _)
      (fun {D₁ _} f ↦
        DaggerAchiralTrans.ext (NatTrans.ext (funext fun X ↦
          (fun (X₀ : D₁.carrier) ↦
            let Y := f.toFunctor.obj X₀
            (by simp only [Y, Functor.map_id, Category.id_comp] :
              (𝟙 Y ≫ 𝟙 Y ≫ 𝟙 Y : Y ⟶ Y) =
              (𝟙 Y ≫ 𝟙 Y ≫ 𝟙 Y ≫ 𝟙 Y ≫ 𝟙 Y) ≫ f.toFunctor.map (𝟙 X₀))) X))))

end UnitaryCat

end CategoryTheory
