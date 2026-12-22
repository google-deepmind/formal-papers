module

public import PaperLib.CategoryTheory.Dagger.InvolutiveTwoCat
public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic

/-!
# Unitary Categories, Unitary Functors, and Pre-Unitary Coreflection Adjunction

This module formalizes unitary structures on achiral involutive categories, unitary involutive
functors, the strict 2-category `CategoryTheory.UnitaryCat`, the category of pre-unitary objects
`CategoryTheory.PreUnitaryObj`, the strict 2-adjunction between the forgetful strict 2-functor
`UnitaryCat ⥤ InvolutiveCat` and the pre-unitary right 2-adjoint `InvolutiveCat ⥤ UnitaryCat`, and
the exact necessary-and-sufficient criterion characterizing when the unit of this 2-adjunction is
an internal equivalence in `UnitaryCat`.

## Main declarations

- `CategoryTheory.UnitaryCategory`, `CategoryTheory.unitaryIso`,
  `CategoryTheory.DaggerCategory.instUnitaryCategory`,
  `CategoryTheory.UnitaryCategory.instOpposite`: unitary categories, structural identities, and
  canonical dagger/opposite instances.
- `CategoryTheory.InvolutiveFunctor.IsUnitary`, `CategoryTheory.UnitaryFunctor`,
  `CategoryTheory.AchiralTrans.unitary_conj`, `CategoryTheory.UnitaryCat`,
  `CategoryTheory.UnitaryCat.forgetToInvolutiveCat`, `CategoryTheory.DaggerTwoCat.toUnitaryCat`,
  `CategoryTheory.DaggerTwoCat.homCatEquivUnitary`: unitary functors and the strict 2-category
  `UnitaryCat`.
- `CategoryTheory.PreUnitaryObj`, `CategoryTheory.UnitaryCat.coreflector`,
  `CategoryTheory.UnitaryCat.adjunctionHomCatEquiv`, `CategoryTheory.UnitaryCat.adjunction1Cat`,
  `CategoryTheory.UnitaryCat.forgetUnitEquivalence`,
  `CategoryTheory.UnitaryCat.nonempty_unitEquivalence_iff`,
  `CategoryTheory.UnitaryCat.unitEquivalenceOfThin`: pre-unitary objects, the strict 2-adjunction
  `forgetToInvolutiveCat ⊣ coreflector`, and sharp unit equivalence criteria.

## References

* Robin Cockett, Durgesh Kumar, Priyaa Varshinee Srinivasan, *Unitary, Inner product, and Dagger
  categories*, arXiv:2603.27614 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace CategoryTheory

open _root_.Opposite Bicategory
open scoped DaggerCategory

universe v v₁ v₂ v₃ v₄ u u₁ u₂ u₃ u₄

/-! ### Unitary categories and unitary structure map identities -/

/-- A unitary category structure on an achiral involutive category `C` assigns to each object
`X : C` a (not necessarily natural) isomorphism `unitaryIso X : X ≅ daggerObj X` satisfying
`[U.1]` `(unitaryIso (daggerObj X)).hom = daggerMap (unitaryIso X).inv` and `[U.2]`
`(unitaryIso X).hom ≫ (unitaryIso (daggerObj X)).hom = (involutorIso X).hom`. -/
class UnitaryCategory (C : Type u) [Category.{v} C] [InvolutiveCategory C] where
  /-- The unitary structure isomorphism `φ_X : X ≅ X†` at `X : C`. -/
  unitaryIso (X : C) : X ≅ daggerObj X
  /-- Axiom `[U.1]`: `φ_{X†} = (φ_X⁻¹)†`. -/
  unitaryIso_daggerObj (X : C) :
    (unitaryIso (daggerObj X)).hom = daggerMap (unitaryIso X).inv := by cat_disch
  /-- Axiom `[U.2]`: `φ_X ≫ φ_{X†} = ι_X`. -/
  unitaryIso_comp_daggerObj (X : C) :
    (unitaryIso X).hom ≫ (unitaryIso (daggerObj X)).hom = (involutorIso X).hom := by cat_disch

/-- Unitary structure isomorphism `φ_X : X ≅ daggerObj X` in a `UnitaryCategory`. -/
def unitaryIso {C : Type u} [Category.{v} C] [InvolutiveCategory C] [UnitaryCategory C]
    (X : C) : X ≅ daggerObj X :=
  UnitaryCategory.unitaryIso X

namespace UnitaryCategory

variable {C : Type u} [Category.{v} C] [InvolutiveCategory C]

/-- Two `UnitaryCategory` structures on `C` coincide when their forward unitary structure maps
agree on every object. -/
@[ext]
theorem ext {U₁ U₂ : UnitaryCategory C}
    (h : ∀ X : C, (@unitaryIso C _ _ U₁ X).hom = (@unitaryIso C _ _ U₂ X).hom) :
    U₁ = U₂ := by
  cases U₁ with
  | mk φ₁ _ _ =>
    cases U₂ with
    | mk φ₂ _ _ =>
      congr
      funext X
      exact Iso.ext (h X)

end UnitaryCategory

namespace UnitaryCategory

variable {C : Type u} [Category.{v} C] [InvolutiveCategory C] [UnitaryCategory C]

/-- Axiom `[U.1]` rewritten in terms of `CategoryTheory.unitaryIso`. -/
@[simp, grind =]
theorem unitaryIso_daggerObj_hom (X : C) :
    (CategoryTheory.unitaryIso (daggerObj X)).hom =
      daggerMap (CategoryTheory.unitaryIso X).inv :=
  UnitaryCategory.unitaryIso_daggerObj X

/-- Axiom `[U.2]` rewritten in terms of `CategoryTheory.unitaryIso`. -/
@[reassoc, grind =]
theorem unitaryIso_hom_comp_daggerObj_hom (X : C) :
    (CategoryTheory.unitaryIso X).hom ≫ (CategoryTheory.unitaryIso (daggerObj X)).hom =
      (involutorIso X).hom :=
  UnitaryCategory.unitaryIso_comp_daggerObj X

/-- Pre-unitary identity `φ_X ≫ (φ_X⁻¹)† = ι_X` combining `[U.1]` and `[U.2]`. -/
@[reassoc (attr := simp), grind =]
theorem unitaryIso_hom_comp_daggerMap_inv (X : C) :
    (CategoryTheory.unitaryIso X).hom ≫ daggerMap (CategoryTheory.unitaryIso X).inv =
      (involutorIso X).hom := by
  rw [← unitaryIso_daggerObj_hom, unitaryIso_hom_comp_daggerObj_hom]

/-- Identity `(i)`: `φ_X† = φ_{X†}⁻¹`. -/
@[simp, grind =]
theorem daggerMap_unitaryIso_hom (X : C) :
    daggerMap (CategoryTheory.unitaryIso X).hom =
      (CategoryTheory.unitaryIso (daggerObj X)).inv := by
  apply (cancel_epi (CategoryTheory.unitaryIso (daggerObj X)).hom).mp
  rw [Iso.hom_inv_id, unitaryIso_daggerObj_hom, ← daggerMap_comp, Iso.hom_inv_id, daggerMap_id]

/-- Inverse form of `[U.1]`: `(φ_{X†})⁻¹ = φ_X†`. -/
theorem unitaryIso_daggerObj_inv (X : C) :
    (CategoryTheory.unitaryIso (daggerObj X)).inv =
      daggerMap (CategoryTheory.unitaryIso X).hom :=
  (daggerMap_unitaryIso_hom X).symm

/-- Identity `(ii)`: `φ_X = ι_X ≫ φ_X†`. -/
theorem unitaryIso_hom_eq_involutor_comp_daggerMap (X : C) :
    (CategoryTheory.unitaryIso X).hom =
      (involutorIso X).hom ≫ daggerMap (CategoryTheory.unitaryIso X).hom := by
  rw [daggerMap_unitaryIso_hom, ← unitaryIso_hom_comp_daggerObj_hom, Category.assoc,
    Iso.hom_inv_id, Category.comp_id]

/-- Identity `(iii)`: `φ_X⁻¹ ≫ ι_X = (φ_X⁻¹)†`. -/
@[reassoc]
theorem unitaryIso_inv_comp_involutor (X : C) :
    (CategoryTheory.unitaryIso X).inv ≫ (involutorIso X).hom =
      daggerMap (CategoryTheory.unitaryIso X).inv := by
  rw [← unitaryIso_hom_comp_daggerMap_inv, Iso.inv_hom_id_assoc]

/-- Identity `(iv)`: `ι_{X†} ≫ (φ_{X†})† ≫ ι_X⁻¹ = φ_X⁻¹`. -/
@[reassoc]
theorem involutor_comp_daggerMap_unitaryIso_daggerObj_comp_inv (X : C) :
    (involutorIso (daggerObj X)).hom ≫ daggerMap (CategoryTheory.unitaryIso (daggerObj X)).hom ≫
      (involutorIso X).inv = (CategoryTheory.unitaryIso X).inv := by
  rw [unitaryIso_daggerObj_hom, daggerMap_involutive, ← Category.assoc, ← Category.assoc,
    Iso.hom_inv_id, Category.id_comp, Category.assoc, Iso.hom_inv_id, Category.comp_id]

end UnitaryCategory

namespace DaggerCategory

/-- Every strict `DaggerCategory` carries a canonical `UnitaryCategory` structure given by
identity unitary structure maps `Iso.refl X`. -/
@[instance_reducible, instance 100]
def instUnitaryCategory (C : Type u) [DaggerCategory.{v} C] : UnitaryCategory C where
  unitaryIso X := Iso.refl X
  unitaryIso_daggerObj X := (DaggerCategory.dagger_id X).symm
  unitaryIso_comp_daggerObj X := Category.id_comp (𝟙 X)

/-- Forward component of `unitaryIso X` on a `DaggerCategory` is `𝟙 X`. -/
@[simp, grind =]
theorem unitaryIso_hom {C : Type u} [DaggerCategory.{v} C] (X : C) :
    (unitaryIso X).hom = 𝟙 X :=
  rfl

/-- Inverse component of `unitaryIso X` on a `DaggerCategory` is `𝟙 X`. -/
@[simp, grind =]
theorem unitaryIso_inv {C : Type u} [DaggerCategory.{v} C] (X : C) :
    (unitaryIso X).inv = 𝟙 X :=
  rfl

end DaggerCategory

namespace UnitaryCategory

/-- The opposite category `Cᵒᵖ` of a unitary category `C` inherits a canonical `UnitaryCategory`
structure with `unitaryIso (op X) := (unitaryIso X).symm.op`. -/
instance instOpposite {C : Type u} [Category.{v} C] [InvolutiveCategory C] [UnitaryCategory C] :
    UnitaryCategory Cᵒᵖ where
  unitaryIso X := (CategoryTheory.unitaryIso X.unop).symm.op
  unitaryIso_daggerObj X := Quiver.Hom.unop_inj (by
    change (CategoryTheory.unitaryIso (daggerObj X.unop)).inv =
      daggerMap (CategoryTheory.unitaryIso X.unop).hom
    exact (daggerMap_unitaryIso_hom X.unop).symm)
  unitaryIso_comp_daggerObj X := Quiver.Hom.unop_inj (by
    change (CategoryTheory.unitaryIso (daggerObj X.unop)).inv ≫
        (CategoryTheory.unitaryIso X.unop).inv = (involutorIso X.unop).inv
    apply (cancel_epi (involutorIso X.unop).hom).mp
    rw [Iso.hom_inv_id, ← unitaryIso_hom_comp_daggerObj_hom, Category.assoc,
      ← Category.assoc (CategoryTheory.unitaryIso (daggerObj X.unop)).hom,
      Iso.hom_inv_id, Category.id_comp, Iso.hom_inv_id])

end UnitaryCategory

/-! ### Unitary functors and preservator determination -/

namespace InvolutiveFunctor

/-- An involutive functor `F : C → D` between unitary categories is unitary if
`F(φ_X) ≫ γ_X = φ_{F(X)}` holds for every object `X : C`. -/
def IsUnitary {C : Type u₁} [Category.{v₁} C] [InvolutiveCategory C] [UnitaryCategory C]
    {D : Type u₂} [Category.{v₂} D] [InvolutiveCategory D] [UnitaryCategory D]
    (F : InvolutiveFunctor C D) : Prop :=
  ∀ X : C, F.toFunctor.map (unitaryIso X).hom ≫ (F.preservatorIso X).hom =
    (unitaryIso (F.toFunctor.obj X)).hom

/-- For a unitary functor `F`, the preservator component `γ_X` is uniquely determined by the
underlying functor via `γ_X = F(φ_X⁻¹) ≫ φ_{F(X)}`. -/
theorem preservator_eq_of_isUnitary {C : Type u₁} [Category.{v₁} C] [InvolutiveCategory C]
    [UnitaryCategory C] {D : Type u₂} [Category.{v₂} D] [InvolutiveCategory D] [UnitaryCategory D]
    {F : InvolutiveFunctor C D} (hF : F.IsUnitary) (X : C) :
    (F.preservatorIso X).hom =
      F.toFunctor.map (unitaryIso X).inv ≫ (unitaryIso (F.toFunctor.obj X)).hom := by
  rw [← hF X, ← Category.assoc, ← F.toFunctor.map_comp, Iso.inv_hom_id, F.toFunctor.map_id,
    Category.id_comp]

/-- Two unitary involutive functors with the same underlying functor are equal. -/
theorem eq_of_toFunctor_eq_of_isUnitary {C : Type u₁} [Category.{v₁} C] [InvolutiveCategory C]
    [UnitaryCategory C] {D : Type u₂} [Category.{v₂} D] [InvolutiveCategory D] [UnitaryCategory D]
    {F G : InvolutiveFunctor C D} (hF : F.IsUnitary) (hG : G.IsUnitary)
    (heq : F.toFunctor = G.toFunctor) : F = G := by
  rcases F with ⟨F₀, γ₁, c₁⟩
  rcases G with ⟨G₀, γ₂, c₂⟩
  dsimp at heq
  subst heq
  refine InvolutiveFunctor.ext rfl (heq_of_eq ?_)
  ext ⟨X⟩
  exact (preservator_eq_of_isUnitary hF X).trans (preservator_eq_of_isUnitary hG X).symm

/-- An involutive functor between strict `DaggerCategory` instances is unitary if and only if its
preservator components are all identities, in which case its underlying functor is a strict dagger
functor (`Functor.IsDagger`). -/
theorem isUnitary_dagger_iff {C : Type u₁} [DaggerCategory.{v₁} C]
    {D : Type u₂} [DaggerCategory.{v₂} D] (F : InvolutiveFunctor C D) :
    F.IsUnitary ↔ ∀ X : C, F.preservator.hom.app (op X) = 𝟙 (F.toFunctor.obj X) := by
  constructor
  · intro h X
    have hX : F.toFunctor.map (𝟙 X) ≫ F.preservator.hom.app (op X) = 𝟙 (F.toFunctor.obj X) := h X
    rw [F.toFunctor.map_id, Category.id_comp] at hX
    exact hX
  · intro h X
    change F.toFunctor.map (𝟙 X) ≫ F.preservator.hom.app (op X) = 𝟙 (F.toFunctor.obj X)
    rw [F.toFunctor.map_id, Category.id_comp, h X]

/-- Any unitary involutive functor between strict dagger categories preserves the dagger on the
nose (`Functor.IsDagger`). -/
theorem toFunctor_isDagger_of_isUnitary {C : Type u₁} [DaggerCategory.{v₁} C]
    {D : Type u₂} [DaggerCategory.{v₂} D] {F : InvolutiveFunctor C D} (hF : F.IsUnitary) :
    F.toFunctor.IsDagger :=
  Functor.IsDagger.of_involutiveFunctor F ((isUnitary_dagger_iff F).mp hF)

/-- The identity involutive functor on a unitary category is unitary. -/
theorem isUnitary_id (C : Type u₁) [Category.{v₁} C] [InvolutiveCategory C] [UnitaryCategory C] :
    (InvolutiveFunctor.id C).IsUnitary := by
  intro X
  change (unitaryIso X).hom ≫ 𝟙 (daggerObj X) = (unitaryIso X).hom
  exact Category.comp_id _

/-- Composition of unitary involutive functors is unitary. -/
theorem isUnitary_comp {C : Type u₁} [Category.{v₁} C] [InvolutiveCategory C] [UnitaryCategory C]
    {D : Type u₂} [Category.{v₂} D] [InvolutiveCategory D] [UnitaryCategory D]
    {E : Type u₃} [Category.{v₃} E] [InvolutiveCategory E] [UnitaryCategory E]
    {F : InvolutiveFunctor C D} {G : InvolutiveFunctor D E}
    (hF : F.IsUnitary) (hG : G.IsUnitary) : (F.comp G).IsUnitary := by
  intro X
  change G.toFunctor.map (F.toFunctor.map (unitaryIso X).hom) ≫
      (G.toFunctor.map (F.preservatorIso X).hom ≫ (G.preservatorIso (F.toFunctor.obj X)).hom) =
    (unitaryIso (G.toFunctor.obj (F.toFunctor.obj X))).hom
  rw [← Category.assoc, ← G.toFunctor.map_comp, hF X, hG (F.toFunctor.obj X)]

end InvolutiveFunctor

namespace AchiralTrans

/-- Every achiral transformation `α : F ⟹ G` between unitary functors conjugates the unitary
structure maps via `α_X ≫ φ_{G(X)} ≫ (α_X)‡ = φ_{F(X)}`. -/
@[reassoc]
theorem unitary_conj {C : Type u₁} [Category.{v₁} C] [InvolutiveCategory C] [UnitaryCategory C]
    {D : Type u₂} [Category.{v₂} D] [InvolutiveCategory D] [UnitaryCategory D]
    {F G : InvolutiveFunctor C D} (hF : F.IsUnitary) (hG : G.IsUnitary)
    (α : AchiralTrans F G) (X : C) :
    α.toNatTrans.app X ≫ (unitaryIso (G.toFunctor.obj X)).hom ≫ daggerMap (α.toNatTrans.app X) =
      (unitaryIso (F.toFunctor.obj X)).hom := by
  have ht : α.toNatTrans.app (daggerObj X) ≫ (G.preservatorIso X).hom ≫
      daggerMap (α.toNatTrans.app X) = (F.preservatorIso X).hom :=
    α.tether X
  rw [← hG X, ← Category.assoc, ← Category.assoc (α.toNatTrans.app X),
    ← α.toNatTrans.naturality (unitaryIso X).hom,
    Category.assoc (F.toFunctor.map (unitaryIso X).hom),
    Category.assoc (F.toFunctor.map (unitaryIso X).hom),
    Category.assoc (α.toNatTrans.app (daggerObj X)), ht, hF X]

end AchiralTrans

/-! ### Bundled unitary functors and the strict 2-category `UnitaryCat` -/

/-- Bundled unitary functor between unitary categories `C` and `D`. -/
structure UnitaryFunctor (C : Type u₁) [Category.{v₁} C] [InvolutiveCategory C]
    [UnitaryCategory C] (D : Type u₂) [Category.{v₂} D] [InvolutiveCategory D]
    [UnitaryCategory D] where
  /-- The underlying involutive functor. -/
  toInvolutiveFunctor : InvolutiveFunctor C D
  /-- Unitarity compatibility `F(φ_X) ≫ γ_X = φ_{F(X)}`. -/
  isUnitary : toInvolutiveFunctor.IsUnitary := by cat_disch

namespace UnitaryFunctor

variable {B : Type u₁} [Category.{v₁} B] [InvolutiveCategory B] [UnitaryCategory B]
  {C : Type u₂} [Category.{v₂} C] [InvolutiveCategory C] [UnitaryCategory C]
  {D : Type u₃} [Category.{v₃} D] [InvolutiveCategory D] [UnitaryCategory D]
  {E : Type u₄} [Category.{v₄} E] [InvolutiveCategory E] [UnitaryCategory E]

/-- Extensionality of `UnitaryFunctor` via equality of underlying involutive functors. -/
@[ext]
theorem ext {F G : UnitaryFunctor C D}
    (h : F.toInvolutiveFunctor = G.toInvolutiveFunctor) : F = G := by
  cases F
  cases G
  congr

/-- Two `UnitaryFunctor`s are equal as soon as their underlying ordinary functors `C ⥤ D` agree. -/
theorem ext_toFunctor {F G : UnitaryFunctor C D}
    (h : F.toInvolutiveFunctor.toFunctor = G.toInvolutiveFunctor.toFunctor) : F = G :=
  ext (InvolutiveFunctor.eq_of_toFunctor_eq_of_isUnitary F.isUnitary G.isUnitary h)

/-- Identity unitary functor on `C₀`. -/
@[implicit_reducible]
def id (C₀ : Type u₁) [Category.{v₁} C₀] [InvolutiveCategory C₀] [UnitaryCategory C₀] :
    UnitaryFunctor C₀ C₀ where
  toInvolutiveFunctor := InvolutiveFunctor.id C₀
  isUnitary := InvolutiveFunctor.isUnitary_id C₀

/-- Horizontal composition of unitary functors. -/
@[implicit_reducible]
def comp (F : UnitaryFunctor B C) (G : UnitaryFunctor C D) : UnitaryFunctor B D where
  toInvolutiveFunctor := F.toInvolutiveFunctor.comp G.toInvolutiveFunctor
  isUnitary := InvolutiveFunctor.isUnitary_comp F.isUnitary G.isUnitary

/-- Underlying involutive functor of `UnitaryFunctor.id C₀`. -/
@[simp, grind =]
theorem id_toInvolutiveFunctor (C₀ : Type u₁) [Category.{v₁} C₀] [InvolutiveCategory C₀]
    [UnitaryCategory C₀] :
    (UnitaryFunctor.id C₀).toInvolutiveFunctor = InvolutiveFunctor.id C₀ :=
  rfl

/-- Underlying involutive functor of `F.comp G`. -/
@[simp, grind =]
theorem comp_toInvolutiveFunctor (F : UnitaryFunctor B C) (G : UnitaryFunctor C D) :
    (F.comp G).toInvolutiveFunctor = F.toInvolutiveFunctor.comp G.toInvolutiveFunctor :=
  rfl

/-- Left unit law for `UnitaryFunctor.comp`. -/
@[simp, grind =]
theorem id_comp (F : UnitaryFunctor C D) : (UnitaryFunctor.id C).comp F = F :=
  ext (InvolutiveFunctor.id_comp F.toInvolutiveFunctor)

/-- Right unit law for `UnitaryFunctor.comp`. -/
@[simp, grind =]
theorem comp_id (F : UnitaryFunctor C D) : F.comp (UnitaryFunctor.id D) = F :=
  ext (InvolutiveFunctor.comp_id F.toInvolutiveFunctor)

/-- Associativity of `UnitaryFunctor.comp`. -/
@[simp, grind =]
theorem comp_assoc (F : UnitaryFunctor B C) (G : UnitaryFunctor C D) (H : UnitaryFunctor D E) :
    (F.comp G).comp H = F.comp (G.comp H) :=
  ext (InvolutiveFunctor.comp_assoc F.toInvolutiveFunctor G.toInvolutiveFunctor
    H.toInvolutiveFunctor)

/-- Category of unitary functors `C → D` and achiral transformations. -/
instance instCategory : Category (UnitaryFunctor C D) where
  Hom F G := AchiralTrans F.toInvolutiveFunctor G.toInvolutiveFunctor
  id F := AchiralTrans.id F.toInvolutiveFunctor
  comp α β := AchiralTrans.comp α β
  id_comp α := AchiralTrans.ext (Category.id_comp α.toNatTrans)
  comp_id α := AchiralTrans.ext (Category.comp_id α.toNatTrans)
  assoc α β γ := AchiralTrans.ext (Category.assoc α.toNatTrans β.toNatTrans γ.toNatTrans)

/-- Extensionality of 2-cells in `UnitaryFunctor C D`. -/
@[ext]
theorem hom_ext {F G : UnitaryFunctor C D} {α β : F ⟶ G}
    (h : α.toNatTrans = β.toNatTrans) : α = β :=
  AchiralTrans.ext h

/-- Build an isomorphism `F ≅ G` in `UnitaryFunctor C D` from an `InvertibleAchiralTrans` between
their underlying involutive functors. -/
def isoOfInvertible {F G : UnitaryFunctor C D}
    (α : InvertibleAchiralTrans F.toInvolutiveFunctor G.toInvolutiveFunctor) : F ≅ G where
  hom := α.toIso.hom
  inv := α.toIso.inv
  hom_inv_id := α.toIso.hom_inv_id
  inv_hom_id := α.toIso.inv_hom_id

/-- Componentwise evaluation of `eqToHom h` in `UnitaryFunctor C D`. -/
theorem eqToHom_toNatTrans_app_of_eq {F G : UnitaryFunctor C D} (h : F = G) (X : C)
    (hX : F.toInvolutiveFunctor.toFunctor.obj X = G.toInvolutiveFunctor.toFunctor.obj X) :
    (eqToHom h : F ⟶ G).toNatTrans.app X = eqToHom hX := by
  cases h
  cases Subsingleton.elim hX rfl
  rfl

/-- Sandwiching a morphism between `eqToHom`s in `UnitaryFunctor C D` with definitionally equal
object maps. -/
theorem eq_eqToHom_sandwich_app {F₁ G₁ F₂ G₂ : UnitaryFunctor C D}
    (h₁ : F₁ = G₁) (h₂ : G₂ = F₂) (X : C)
    (hX₁ : F₁.toInvolutiveFunctor.toFunctor.obj X = G₁.toInvolutiveFunctor.toFunctor.obj X)
    (hX₂ : G₂.toInvolutiveFunctor.toFunctor.obj X = F₂.toInvolutiveFunctor.toFunctor.obj X)
    (m : G₁.toInvolutiveFunctor.toFunctor.obj X ⟶ G₂.toInvolutiveFunctor.toFunctor.obj X) :
    eqToHom hX₁ ≫ m ≫ eqToHom hX₂ =
      (eqToHom h₁ : F₁ ⟶ G₁).toNatTrans.app X ≫ m ≫
        (eqToHom h₂ : G₂ ⟶ F₂).toNatTrans.app X := by
  cases h₁
  cases h₂
  cases Subsingleton.elim hX₁ rfl
  cases Subsingleton.elim hX₂ rfl
  rfl

/-- Upgrade a bundled `DaggerFunctor` to a `UnitaryFunctor`. -/
def ofDaggerFunctor {C₁ : Type u₁} [DaggerCategory.{v₁} C₁]
    {D₁ : Type u₂} [DaggerCategory.{v₂} D₁] (F : DaggerFunctor C₁ D₁) :
    UnitaryFunctor C₁ D₁ where
  toInvolutiveFunctor := F.toInvolutiveFunctor
  isUnitary := (InvolutiveFunctor.isUnitary_dagger_iff F.toInvolutiveFunctor).mpr (fun _ ↦ rfl)

/-- Canonical bijection between `DaggerFunctor C₁ D₁` and `UnitaryFunctor C₁ D₁` on strict dagger
categories. -/
def equivDaggerFunctor (C₁ : Type u₁) [DaggerCategory.{v₁} C₁]
    (D₁ : Type u₂) [DaggerCategory.{v₂} D₁] :
    DaggerFunctor C₁ D₁ ≃ UnitaryFunctor C₁ D₁ where
  toFun := ofDaggerFunctor
  invFun G :=
    { toFunctor := G.toInvolutiveFunctor.toFunctor
      map_dagger' := @(InvolutiveFunctor.toFunctor_isDagger_of_isUnitary G.isUnitary).map_dagger }
  left_inv F := by
    cases F
    rfl
  right_inv G := ext_toFunctor rfl

end UnitaryFunctor

/-- Bundled unitary category, serving as the 0-cells of the strict 2-category `UnitaryCat`. -/
structure UnitaryCat : Type (max (u + 1) (v + 1)) where
  /-- Bundle a unitary category into `UnitaryCat`. -/
  of ::
  /-- The underlying object type. -/
  carrier : Type u
  /-- Category structure on `carrier`. -/
  [instCategory : Category.{v} carrier]
  /-- Achiral involutive structure on `carrier`. -/
  [instInvolutiveCategory : InvolutiveCategory carrier]
  /-- Unitary structure on `carrier`. -/
  [instUnitaryCategory : UnitaryCategory carrier]

namespace UnitaryCat

/-- Coerce an object of `UnitaryCat` to its underlying type. -/
instance instCoeSort : CoeSort UnitaryCat.{v, u} (Type u) :=
  ⟨UnitaryCat.carrier⟩

/-- Category instance on `C.carrier` for `C : UnitaryCat`. -/
instance category (C : UnitaryCat.{v, u}) : Category.{v} C.carrier :=
  C.instCategory

/-- Achiral involutive category instance on `C.carrier` for `C : UnitaryCat`. -/
instance involutiveCategory (C : UnitaryCat.{v, u}) : InvolutiveCategory C.carrier :=
  C.instInvolutiveCategory

/-- Unitary category instance on `C.carrier` for `C : UnitaryCat`. -/
instance unitaryCategory (C : UnitaryCat.{v, u}) : UnitaryCategory C.carrier :=
  C.instUnitaryCategory

/-- Default one-object terminal unitary category. -/
instance instInhabited : Inhabited UnitaryCat.{v, u} :=
  let _ : DaggerCategory.{v} TerminalDaggerObj.{u} := TerminalDaggerObj.daggerCategory.{v, u}
  ⟨UnitaryCat.of TerminalDaggerObj.{u}⟩

/-- Bicategory structure on `UnitaryCat`. -/
instance instBicategory : Bicategory.{max v u, max v u} UnitaryCat.{v, u} where
  Hom C D := UnitaryFunctor C.carrier D.carrier
  id C := UnitaryFunctor.id C.carrier
  comp F G := UnitaryFunctor.comp F G
  homCategory _ _ := UnitaryFunctor.instCategory
  whiskerLeft {_ _ _} V {_ _} α := AchiralTrans.whiskerLeft V.toInvolutiveFunctor α
  whiskerRight {_ _ _} {_ _} α W := AchiralTrans.whiskerRight α W.toInvolutiveFunctor
  associator {_ _ _ _} F G H :=
    @Iso.mk _ UnitaryFunctor.instCategory (UnitaryFunctor.comp (UnitaryFunctor.comp F G) H)
      (UnitaryFunctor.comp F (UnitaryFunctor.comp G H))
      (InvolutiveFunctor.associatorIso F.toInvolutiveFunctor G.toInvolutiveFunctor
        H.toInvolutiveFunctor).hom
      (InvolutiveFunctor.associatorIso F.toInvolutiveFunctor G.toInvolutiveFunctor
        H.toInvolutiveFunctor).inv
      (InvolutiveFunctor.associatorIso F.toInvolutiveFunctor G.toInvolutiveFunctor
        H.toInvolutiveFunctor).hom_inv_id
      (InvolutiveFunctor.associatorIso F.toInvolutiveFunctor G.toInvolutiveFunctor
        H.toInvolutiveFunctor).inv_hom_id
  leftUnitor {C _} F :=
    @Iso.mk _ UnitaryFunctor.instCategory (UnitaryFunctor.comp (UnitaryFunctor.id C.carrier) F) F
      (InvolutiveFunctor.leftUnitorIso F.toInvolutiveFunctor).hom
      (InvolutiveFunctor.leftUnitorIso F.toInvolutiveFunctor).inv
      (InvolutiveFunctor.leftUnitorIso F.toInvolutiveFunctor).hom_inv_id
      (InvolutiveFunctor.leftUnitorIso F.toInvolutiveFunctor).inv_hom_id
  rightUnitor {_ D} F :=
    @Iso.mk _ UnitaryFunctor.instCategory (UnitaryFunctor.comp F (UnitaryFunctor.id D.carrier)) F
      (InvolutiveFunctor.rightUnitorIso F.toInvolutiveFunctor).hom
      (InvolutiveFunctor.rightUnitorIso F.toInvolutiveFunctor).inv
      (InvolutiveFunctor.rightUnitorIso F.toInvolutiveFunctor).hom_inv_id
      (InvolutiveFunctor.rightUnitorIso F.toInvolutiveFunctor).inv_hom_id
  whiskerLeft_id {_ _ _} _ _ := AchiralTrans.ext (NatTrans.ext (funext fun _ ↦ rfl))
  whiskerLeft_comp {_ _ _} _ {_ _ _} _ _ :=
    AchiralTrans.ext (NatTrans.ext (funext fun _ ↦ rfl))
  id_whiskerLeft {_ _} {_ _} α := AchiralTrans.ext (NatTrans.ext (funext fun X ↦ by
    change α.toNatTrans.app X = 𝟙 _ ≫ α.toNatTrans.app X ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id]))
  comp_whiskerLeft {_ _ _ _} V W {_ _} α :=
    AchiralTrans.ext (NatTrans.ext (funext fun X ↦ by
      change α.toNatTrans.app
          (W.toInvolutiveFunctor.toFunctor.obj (V.toInvolutiveFunctor.toFunctor.obj X)) =
        𝟙 _ ≫ α.toNatTrans.app
          (W.toInvolutiveFunctor.toFunctor.obj (V.toInvolutiveFunctor.toFunctor.obj X)) ≫ 𝟙 _
      rw [Category.id_comp, Category.comp_id]))
  id_whiskerRight {_ _ _} F W :=
    AchiralTrans.ext (NatTrans.ext (funext fun X ↦
      W.toInvolutiveFunctor.toFunctor.map_id (F.toInvolutiveFunctor.toFunctor.obj X)))
  comp_whiskerRight {_ _ _} {_ _ _} α β W :=
    AchiralTrans.ext (NatTrans.ext (funext fun X ↦
      W.toInvolutiveFunctor.toFunctor.map_comp (α.toNatTrans.app X) (β.toNatTrans.app X)))
  whiskerRight_id {_ _} {_ _} α := AchiralTrans.ext (NatTrans.ext (funext fun X ↦ by
    change α.toNatTrans.app X = 𝟙 _ ≫ α.toNatTrans.app X ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id]))
  whiskerRight_comp {_ _ _ _} {_ _} α W U :=
    AchiralTrans.ext (NatTrans.ext (funext fun X ↦ by
      change U.toInvolutiveFunctor.toFunctor.map
          (W.toInvolutiveFunctor.toFunctor.map (α.toNatTrans.app X)) =
        𝟙 _ ≫ U.toInvolutiveFunctor.toFunctor.map
          (W.toInvolutiveFunctor.toFunctor.map (α.toNatTrans.app X)) ≫ 𝟙 _
      rw [Category.id_comp, Category.comp_id]))
  whisker_assoc {_ _ _ _} V {_ _} α W :=
    AchiralTrans.ext (NatTrans.ext (funext fun X ↦ by
      change W.toInvolutiveFunctor.toFunctor.map
          (α.toNatTrans.app (V.toInvolutiveFunctor.toFunctor.obj X)) =
        𝟙 _ ≫ W.toInvolutiveFunctor.toFunctor.map
          (α.toNatTrans.app (V.toInvolutiveFunctor.toFunctor.obj X)) ≫ 𝟙 _
      rw [Category.id_comp, Category.comp_id]))
  whisker_exchange {_ _ _} {_ _} {_ _} η θ :=
    AchiralTrans.ext
      (NatTrans.ext (funext fun X ↦ (θ.toNatTrans.naturality (η.toNatTrans.app X)).symm))
  pentagon {_ _ _ _ _} _ _ _ K := AchiralTrans.ext (NatTrans.ext (funext fun _ ↦ by
    change K.toInvolutiveFunctor.toFunctor.map (𝟙 _) ≫ 𝟙 _ ≫ 𝟙 _ = 𝟙 _ ≫ 𝟙 _
    rw [Functor.map_id, Category.id_comp]))
  triangle {_ _ _} _ G := AchiralTrans.ext (NatTrans.ext (funext fun _ ↦ by
    change 𝟙 _ ≫ 𝟙 _ = G.toInvolutiveFunctor.toFunctor.map (𝟙 _)
    rw [Functor.map_id, Category.id_comp]))

/-- `UnitaryCat` is a strict 2-category (`Bicategory.Strict`). -/
instance instStrict : Bicategory.Strict UnitaryCat.{v, u} where
  id_comp {_ _} F := UnitaryFunctor.id_comp F
  comp_id {_ _} F := UnitaryFunctor.comp_id F
  assoc {_ _ _ _} F G H := UnitaryFunctor.comp_assoc F G H
  leftUnitor_eqToIso {_ _} F :=
    Iso.ext (UnitaryFunctor.hom_ext (NatTrans.ext (funext fun X ↦
      (UnitaryFunctor.eqToHom_toNatTrans_app_of_eq (UnitaryFunctor.id_comp F) X rfl).symm)))
  rightUnitor_eqToIso {_ _} F :=
    Iso.ext (UnitaryFunctor.hom_ext (NatTrans.ext (funext fun X ↦
      (UnitaryFunctor.eqToHom_toNatTrans_app_of_eq (UnitaryFunctor.comp_id F) X rfl).symm)))
  associator_eqToIso {_ _ _ _} F G H :=
    Iso.ext (UnitaryFunctor.hom_ext (NatTrans.ext (funext fun X ↦
      (UnitaryFunctor.eqToHom_toNatTrans_app_of_eq
        (UnitaryFunctor.comp_assoc F G H) X rfl).symm)))

/-- Exposed 1-category instance on `UnitaryCat` induced by `instStrict`. -/
instance instLargeCategory : LargeCategory.{max v u} UnitaryCat.{v, u} where
  id_comp := Bicategory.Strict.id_comp
  comp_id := Bicategory.Strict.comp_id
  assoc := Bicategory.Strict.assoc

end UnitaryCat

namespace StrictPseudofunctor

/-- Construct a `StrictPseudofunctor` between strict bicategories with `@[implicit_reducible]`
object, 1-cell, and 2-cell projections. -/
@[implicit_reducible]
def mkImplicit {B : Type*} [Bicategory B] [Bicategory.Strict B]
    {C : Type*} [Bicategory C] [Bicategory.Strict C]
    (S : StrictPseudofunctorPreCore B C) : StrictPseudofunctor B C where
  obj := S.obj
  map := S.map
  map_id := S.map_id
  mapId x := eqToIso (S.map_id x)
  mapId_eq_eqToIso _ := rfl
  map₂ := S.map₂
  map₂_id := S.map₂_id
  map₂_comp := S.map₂_comp
  map_comp := S.map_comp
  mapComp f g := eqToIso (S.map_comp f g)
  map₂_left_unitor f := (StrictPseudofunctor.mk'' S).map₂_left_unitor f
  map₂_right_unitor f := (StrictPseudofunctor.mk'' S).map₂_right_unitor f
  map₂_associator f g h := (StrictPseudofunctor.mk'' S).map₂_associator f g h
  map₂_whisker_left f _ _ η := (StrictPseudofunctor.mk'' S).map₂_whisker_left f η
  map₂_whisker_right η f := (StrictPseudofunctor.mk'' S).map₂_whisker_right η f

end StrictPseudofunctor

namespace UnitaryCat

/-- Forgetful strict 2-functor `UnitaryCat ⥤ InvolutiveCat` (`ℐ : UNITARY → aChiral`). -/
@[implicit_reducible]
def forgetToInvolutiveCat : StrictPseudofunctor UnitaryCat.{v, u} InvolutiveCat.{v, u} :=
  StrictPseudofunctor.mkImplicit
    { obj := fun C ↦ InvolutiveCat.of C.carrier
      map := fun F ↦ F.toInvolutiveFunctor
      map₂ := fun η ↦ η
      map₂_id := fun _ ↦ rfl
      map₂_comp := fun _ _ ↦ rfl
      map_id := fun _ ↦ rfl
      map_comp := fun _ _ ↦ rfl
      map₂_whisker_left := fun f _ _ η ↦
        AchiralTrans.ext (NatTrans.ext (funext fun X ↦
          (Category.comp_id (η.toNatTrans.app (f.toInvolutiveFunctor.toFunctor.obj X))).symm.trans
            (Category.id_comp _).symm))
      map₂_whisker_right := fun η g ↦
        AchiralTrans.ext (NatTrans.ext (funext fun X ↦
          (Category.comp_id (g.toInvolutiveFunctor.toFunctor.map (η.toNatTrans.app X))).symm.trans
            (Category.id_comp _).symm)) }

end UnitaryCat

namespace DaggerTwoCat

/-- Canonical strict 2-functor `DaggerTwoCat ⥤ UnitaryCat` equipping each dagger category with
identity unitary structure maps. -/
@[implicit_reducible]
def toUnitaryCat : StrictPseudofunctor DaggerTwoCat.{v, u} UnitaryCat.{v, u} :=
  StrictPseudofunctor.mkImplicit
    { obj := fun C ↦ UnitaryCat.of C.carrier
      map := fun F ↦ UnitaryFunctor.ofDaggerFunctor F
      map₂ := fun η ↦ η.toAchiralTrans
      map₂_id := fun _ ↦ AchiralTrans.ext rfl
      map₂_comp := fun _ _ ↦ AchiralTrans.ext rfl
      map_id := fun _ ↦ UnitaryFunctor.ext_toFunctor rfl
      map_comp := fun _ _ ↦ UnitaryFunctor.ext_toFunctor rfl
      map₂_whisker_left := fun f g g' η ↦
        AchiralTrans.ext (NatTrans.ext (funext fun X ↦
          (Category.comp_id (η.toNatTrans.app (f.toFunctor.obj X))).symm.trans
            ((Category.id_comp _).symm.trans
              (UnitaryFunctor.eq_eqToHom_sandwich_app
                (F₁ := UnitaryFunctor.ofDaggerFunctor (f ≫ g))
                (G₁ := (UnitaryFunctor.ofDaggerFunctor f).comp (UnitaryFunctor.ofDaggerFunctor g))
                (F₂ := UnitaryFunctor.ofDaggerFunctor (f ≫ g'))
                (G₂ := (UnitaryFunctor.ofDaggerFunctor f).comp (UnitaryFunctor.ofDaggerFunctor g'))
                (UnitaryFunctor.ext_toFunctor rfl)
                (UnitaryFunctor.ext_toFunctor rfl) X rfl rfl
                (η.toNatTrans.app (f.toFunctor.obj X))))))
      map₂_whisker_right := fun {_ _ _ f f'} η g ↦
        AchiralTrans.ext (NatTrans.ext (funext fun X ↦
          (Category.comp_id (g.toFunctor.map (η.toNatTrans.app X))).symm.trans
            ((Category.id_comp _).symm.trans
              (UnitaryFunctor.eq_eqToHom_sandwich_app
                (F₁ := UnitaryFunctor.ofDaggerFunctor (f ≫ g))
                (G₁ := (UnitaryFunctor.ofDaggerFunctor f).comp (UnitaryFunctor.ofDaggerFunctor g))
                (F₂ := UnitaryFunctor.ofDaggerFunctor (f' ≫ g))
                (G₂ := (UnitaryFunctor.ofDaggerFunctor f').comp (UnitaryFunctor.ofDaggerFunctor g))
                (UnitaryFunctor.ext_toFunctor rfl)
                (UnitaryFunctor.ext_toFunctor rfl) X rfl rfl
                (g.toFunctor.map (η.toNatTrans.app X)))))) }

/-- For strict dagger categories `C` and `D`, `DaggerTwoCat.toUnitaryCat` induces an equivalence
of hom-categories `(C ⟶ D) ≌ (toUnitaryCat.obj C ⟶ toUnitaryCat.obj D)` (reflecting that unitary
functors between dagger categories are strictly dagger functors). -/
def homCatEquivUnitary (C D : DaggerTwoCat.{v, u}) :
    (C ⟶ D) ≌ (toUnitaryCat.obj C ⟶ toUnitaryCat.obj D) where
  functor :=
    { obj := fun F ↦ @UnitaryFunctor.ofDaggerFunctor C.carrier _ D.carrier _ F
      map := fun η ↦ η.toAchiralTrans
      map_id := fun _ ↦ AchiralTrans.ext rfl
      map_comp := fun _ _ ↦ AchiralTrans.ext rfl }
  inverse :=
    { obj := fun G ↦
        let G' : UnitaryFunctor C.carrier D.carrier := G
        (UnitaryFunctor.equivDaggerFunctor C.carrier D.carrier).symm G'
      map := fun {F₁ G₁} α ↦
        let F₁' : UnitaryFunctor C.carrier D.carrier := F₁
        let G₁' : UnitaryFunctor C.carrier D.carrier := G₁
        let α' : F₁' ⟶ G₁' := α
        DaggerAchiralTrans.mk α'.toNatTrans (fun X ↦ by
          have hF₁ := (InvolutiveFunctor.isUnitary_dagger_iff F₁'.toInvolutiveFunctor).mp
            F₁'.isUnitary X
          have hG₁ := (InvolutiveFunctor.isUnitary_dagger_iff G₁'.toInvolutiveFunctor).mp
            G₁'.isUnitary X
          have ht : α'.toNatTrans.app X ≫ G₁'.toInvolutiveFunctor.preservator.hom.app (op X) ≫
              (α'.toNatTrans.app X)† = F₁'.toInvolutiveFunctor.preservator.hom.app (op X) :=
            α'.tether X
          rw [hG₁, Category.id_comp, hF₁] at ht
          exact ht)
      map_id := fun _ ↦ DaggerAchiralTrans.ext rfl
      map_comp := fun _ _ ↦ DaggerAchiralTrans.ext rfl }
  unitIso := Iso.refl _
  counitIso := NatIso.ofComponents
    (fun G ↦
      let G' : UnitaryFunctor C.carrier D.carrier := G
      eqToIso (by exact (UnitaryFunctor.equivDaggerFunctor C.carrier D.carrier).right_inv G'))
    (fun {G₁ G₂} α ↦ AchiralTrans.ext (NatTrans.ext (funext fun X ↦ by
      let G₁' : UnitaryFunctor C.carrier D.carrier := G₁
      let G₂' : UnitaryFunctor C.carrier D.carrier := G₂
      let e₁ := (UnitaryFunctor.equivDaggerFunctor C.carrier D.carrier).right_inv G₁'
      let e₂ := (UnitaryFunctor.equivDaggerFunctor C.carrier D.carrier).right_inv G₂'
      have he₁ : (eqToHom e₁ : _ ⟶ G₁').toNatTrans.app X = 𝟙 _ :=
        UnitaryFunctor.eqToHom_toNatTrans_app_of_eq e₁ X (by rfl)
      have he₂ : (eqToHom e₂ : _ ⟶ G₂').toNatTrans.app X = 𝟙 _ :=
        UnitaryFunctor.eqToHom_toNatTrans_app_of_eq e₂ X (by rfl)
      exact ((congrArg (CategoryStruct.comp (α.toNatTrans.app X)) he₂).trans
        (Category.comp_id _)).trans
        (((congrArg (fun m ↦ m ≫ α.toNatTrans.app X) he₁).trans (Category.id_comp _)).symm))))
  functor_unitIso_comp F := AchiralTrans.ext (NatTrans.ext (funext fun X ↦ by
    let G' : UnitaryFunctor C.carrier D.carrier := UnitaryFunctor.ofDaggerFunctor F
    let e := (UnitaryFunctor.equivDaggerFunctor C.carrier D.carrier).right_inv G'
    have he : (eqToHom e : _ ⟶ G').toNatTrans.app X = 𝟙 _ :=
      UnitaryFunctor.eqToHom_toNatTrans_app_of_eq e X (by rfl)
    exact (Category.id_comp _).trans he))

end DaggerTwoCat

/-! ### Pre-unitary objects and the 2-adjunction `forgetToInvolutiveCat ⊣ coreflector` -/

/-- A pre-unitary object of an achiral involutive category `C` is a pair `(X, h)` where `X : C`
and `h : X ≅ daggerObj X` satisfies `h.hom ≫ daggerMap h.inv = (involutorIso X).hom`. -/
structure PreUnitaryObj (C : Type u) [Category.{v} C] [InvolutiveCategory C] : Type (max u v) where
  /-- The underlying object `X : C`. -/
  obj : C
  /-- The pre-unitary isomorphism `h : X ≅ daggerObj X`. -/
  iso : obj ≅ daggerObj obj
  /-- Pre-unitarity law `h.hom ≫ (h.inv)† = ι_X`. -/
  preUnitary : iso.hom ≫ daggerMap iso.inv = (involutorIso obj).hom := by cat_disch

namespace PreUnitaryObj

variable {C : Type u} [Category.{v} C] [InvolutiveCategory C]

/-- Extensionality for `PreUnitaryObj C` via equality of underlying objects and forward
isomorphisms. -/
theorem ext_hom {P Q : PreUnitaryObj C} (hobj : P.obj = Q.obj)
    (hiso : P.iso.hom = eqToHom hobj ≫ Q.iso.hom ≫ eqToHom (congrArg daggerObj hobj.symm)) :
    P = Q := by
  cases P with
  | mk X₁ i₁ _ =>
    cases Q with
    | mk X₂ i₂ _ =>
      dsimp at hobj hiso
      subst hobj
      rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id] at hiso
      congr
      exact Iso.ext hiso

/-- Category structure on `PreUnitaryObj C`: morphisms `(X, h) ⟶ (Y, h')` are morphisms `X ⟶ Y`
in `C`. -/
instance instCategory : Category.{v} (PreUnitaryObj C) where
  Hom P Q := P.obj ⟶ Q.obj
  id P := 𝟙 P.obj
  comp f g := f ≫ g
  id_comp f := Category.id_comp f
  comp_id f := Category.comp_id f
  assoc f g h := Category.assoc f g h

/-- `eqToHom` in `PreUnitaryObj C` reduces to `eqToHom` on the underlying objects in `C`. -/
theorem eqToHom_eq {P Q : PreUnitaryObj C} (hPQ : P = Q) (hobj : P.obj = Q.obj) :
    (eqToHom hPQ : P ⟶ Q) = eqToHom hobj := by
  cases hPQ
  cases Subsingleton.elim hobj rfl
  rfl

/-- Dual pre-unitary object `(X, h)† := (X†, (h⁻¹)†)`. -/
@[implicit_reducible]
def dual (P : PreUnitaryObj C) : PreUnitaryObj C where
  obj := daggerObj P.obj
  iso := (daggerMapIso P.iso).symm
  preUnitary := by
    change daggerMap P.iso.inv ≫ daggerMap (daggerMap P.iso.hom) =
      (involutorIso (daggerObj P.obj)).hom
    apply (cancel_mono (involutorIso (daggerObj P.obj)).inv).mp
    have hd := congrArg daggerMap P.preUnitary
    rw [daggerMap_comp, daggerMap_involutorIso_hom] at hd
    have hmid : daggerMap (daggerMap P.iso.hom) ≫ daggerMap (daggerMap P.iso.inv) =
        𝟙 (daggerObj (daggerObj P.obj)) := by
      rw [← daggerMap_comp, ← daggerMap_comp, P.iso.hom_inv_id, daggerMap_id, daggerMap_id]
    have hout : daggerMap P.iso.inv ≫ daggerMap P.iso.hom = 𝟙 (daggerObj P.obj) := by
      rw [← daggerMap_comp, P.iso.hom_inv_id, daggerMap_id]
    rw [Iso.hom_inv_id, ← hd, Category.assoc,
      ← Category.assoc (daggerMap (daggerMap P.iso.hom)), hmid, Category.id_comp, hout]

/-- Achiral involutive category structure on `PreUnitaryObj C`. -/
instance instInvolutiveCategory : InvolutiveCategory (PreUnitaryObj C) where
  dagger :=
    { obj := fun P ↦ dual P.unop
      map := fun {P Q} f ↦ @daggerMap C _ _ Q.unop.obj P.unop.obj f.unop
      map_id := fun P ↦ daggerMap_id P.unop.obj
      map_comp := fun {P Q R} f g ↦
        @daggerMap_comp C _ _ R.unop.obj Q.unop.obj P.unop.obj g.unop f.unop }
  involutor :=
    { hom :=
        { app := fun P ↦ (InvolutiveCategory.involutor (C := C)).hom.app P.obj
          naturality := fun {P Q} f ↦ @involutorIso_hom_naturality C _ _ P.obj Q.obj f }
      inv :=
        { app := fun P ↦ (InvolutiveCategory.involutor (C := C)).inv.app P.obj
          naturality := fun {P Q} f ↦ @involutorIso_inv_naturality C _ _ P.obj Q.obj f }
      hom_inv_id := NatTrans.ext (funext fun P ↦ (involutorIso P.obj).hom_inv_id)
      inv_hom_id := NatTrans.ext (funext fun P ↦ (involutorIso P.obj).inv_hom_id) }
  triangle P := InvolutiveCategory.triangle P.obj

/-- Canonical `UnitaryCategory` structure on `PreUnitaryObj C` with `unitaryIso P := P.iso`. -/
instance instUnitaryCategory : UnitaryCategory (PreUnitaryObj C) where
  unitaryIso P :=
    { hom := P.iso.hom
      inv := P.iso.inv
      hom_inv_id := P.iso.hom_inv_id
      inv_hom_id := P.iso.inv_hom_id }
  unitaryIso_daggerObj _ := rfl
  unitaryIso_comp_daggerObj P := P.preUnitary

/-- Forgetful involutive functor `PreUnitaryObj C₀ → C₀` sending `(X, h) ↦ X`. -/
@[implicit_reducible]
def forgetFunctor (C₀ : Type u) [Category.{v} C₀] [InvolutiveCategory C₀] :
    InvolutiveFunctor (PreUnitaryObj C₀) C₀ where
  toFunctor :=
    { obj := fun P ↦ P.obj
      map := fun f ↦ f }
  preservator := NatIso.ofComponents
    (fun P ↦
      { hom := 𝟙 (daggerObj P.unop.obj)
        inv := 𝟙 (daggerObj P.unop.obj)
        hom_inv_id := Category.comp_id _
        inv_hom_id := Category.comp_id _ })
    (fun {_ _} f ↦ by
      change daggerMap f.unop ≫ 𝟙 _ = 𝟙 _ ≫ daggerMap f.unop
      rw [Category.comp_id, Category.id_comp])
  coherence P := by
    change (involutorIso P.obj).hom ≫ 𝟙 _ = (involutorIso P.obj).hom ≫ daggerMap (𝟙 _)
    rw [daggerMap_id]

/-- Canonical unitary embedding `C₀ → PreUnitaryObj C₀` for a unitary category `C₀`, sending
`X ↦ (X, unitaryIso X)`. -/
@[implicit_reducible]
def ofUnitaryFunctor (C₀ : Type u) [Category.{v} C₀] [InvolutiveCategory C₀]
    [UnitaryCategory C₀] :
    UnitaryFunctor C₀ (PreUnitaryObj C₀) where
  toInvolutiveFunctor :=
    { toFunctor :=
        { obj := fun X ↦
            ⟨X, unitaryIso X, UnitaryCategory.unitaryIso_hom_comp_daggerMap_inv X⟩
          map := fun f ↦ f }
      preservator := NatIso.ofComponents
        (fun X ↦
          { hom := (𝟙 (daggerObj X.unop) : daggerObj X.unop ⟶ daggerObj X.unop)
            inv := (𝟙 (daggerObj X.unop) : daggerObj X.unop ⟶ daggerObj X.unop)
            hom_inv_id := Category.comp_id (𝟙 (daggerObj X.unop))
            inv_hom_id := Category.comp_id (𝟙 (daggerObj X.unop)) })
        (fun {_ _} f ↦ by
          change daggerMap f.unop ≫ 𝟙 _ = 𝟙 _ ≫ daggerMap f.unop
          rw [Category.comp_id, Category.id_comp])
      coherence := fun X ↦ by
        change (involutorIso X).hom ≫ 𝟙 _ = (involutorIso X).hom ≫ daggerMap (𝟙 _)
        rw [daggerMap_id] }
  isUnitary X := by
    change (unitaryIso X).hom ≫ 𝟙 (daggerObj X) = (unitaryIso X).hom
    exact Category.comp_id (unitaryIso X).hom

end PreUnitaryObj

namespace InvolutiveFunctor

/-- Pushforward of pre-unitary objects along an involutive functor `F : C → D`, sending
`(X, h)` to `(F X, F(h) ≪≫ γ_X)`. -/
@[implicit_reducible]
def mapPreUnitaryObj {C : Type u₁} [Category.{v₁} C] [InvolutiveCategory C]
    {D : Type u₂} [Category.{v₂} D] [InvolutiveCategory D]
    (F : InvolutiveFunctor C D) (P : PreUnitaryObj C) : PreUnitaryObj D where
  obj := F.toFunctor.obj P.obj
  iso := F.toFunctor.mapIso P.iso ≪≫ F.preservatorIso P.obj
  preUnitary := by
    change (F.toFunctor.map P.iso.hom ≫ (F.preservatorIso P.obj).hom) ≫
        daggerMap ((F.preservatorIso P.obj).inv ≫ F.toFunctor.map P.iso.inv) =
      (involutorIso (F.toFunctor.obj P.obj)).hom
    have hnat : (F.preservatorIso P.obj).hom ≫ daggerMap (F.toFunctor.map P.iso.inv) =
        F.toFunctor.map (daggerMap P.iso.inv) ≫ (F.preservatorIso (daggerObj P.obj)).hom :=
      (F.preservator_hom_naturality P.iso.inv).symm
    have hmap : F.toFunctor.map P.iso.hom ≫ F.toFunctor.map (daggerMap P.iso.inv) =
        F.toFunctor.map (involutorIso P.obj).hom := by
      rw [← F.toFunctor.map_comp, P.preUnitary]
    have hcoh : F.toFunctor.map (involutorIso P.obj).hom ≫
        (F.preservatorIso (daggerObj P.obj)).hom =
        (involutorIso (F.toFunctor.obj P.obj)).hom ≫ daggerMap (F.preservatorIso P.obj).hom :=
      F.coherence P.obj
    simp only [daggerMap_comp, Category.assoc]
    rw [reassoc_of% hnat, reassoc_of% hmap, reassoc_of% hcoh,
      ← daggerMap_comp, Iso.inv_hom_id, daggerMap_id, Category.comp_id]

/-- Induced involutive functor `PreUnitaryObj C → PreUnitaryObj D` for
`F : InvolutiveFunctor C D`. -/
@[implicit_reducible]
def mapPreUnitary {C : Type u₁} [Category.{v₁} C] [InvolutiveCategory C]
    {D : Type u₂} [Category.{v₂} D] [InvolutiveCategory D]
    (F : InvolutiveFunctor C D) : InvolutiveFunctor (PreUnitaryObj C) (PreUnitaryObj D) where
  toFunctor :=
    { obj := F.mapPreUnitaryObj
      map := fun f ↦ F.toFunctor.map f
      map_id := fun P ↦ F.toFunctor.map_id P.obj
      map_comp := fun f g ↦ F.toFunctor.map_comp f g }
  preservator := NatIso.ofComponents
    (fun P ↦
      { hom := (F.preservatorIso P.unop.obj).hom
        inv := (F.preservatorIso P.unop.obj).inv
        hom_inv_id := (F.preservatorIso P.unop.obj).hom_inv_id
        inv_hom_id := (F.preservatorIso P.unop.obj).inv_hom_id })
    (fun {_ _} f ↦ F.preservator_hom_naturality f.unop)
  coherence P := F.coherence P.obj

/-- `F.mapPreUnitary` is always a unitary functor. -/
theorem isUnitary_mapPreUnitary {C : Type u₁} [Category.{v₁} C] [InvolutiveCategory C]
    {D : Type u₂} [Category.{v₂} D] [InvolutiveCategory D]
    (F : InvolutiveFunctor C D) : F.mapPreUnitary.IsUnitary :=
  fun _ ↦ rfl

end InvolutiveFunctor

namespace UnitaryFunctor

/-- Bundled `UnitaryFunctor (PreUnitaryObj C) (PreUnitaryObj D)` induced by
`F : InvolutiveFunctor C D`. -/
@[implicit_reducible]
def mapPreUnitary {C : Type u₁} [Category.{v₁} C] [InvolutiveCategory C]
    {D : Type u₂} [Category.{v₂} D] [InvolutiveCategory D]
    (F : InvolutiveFunctor C D) : UnitaryFunctor (PreUnitaryObj C) (PreUnitaryObj D) where
  toInvolutiveFunctor := F.mapPreUnitary
  isUnitary := F.isUnitary_mapPreUnitary

/-- Sandwiching a morphism between `eqToHom`s in `UnitaryFunctor (PreUnitaryObj C)
(PreUnitaryObj D)`. -/
theorem eq_eqToHom_preUnitary_sandwich_app {C : Type u₁} [Category.{v₁} C] [InvolutiveCategory C]
    {D : Type u₂} [Category.{v₂} D] [InvolutiveCategory D]
    {F₁ G₁ F₂ G₂ : UnitaryFunctor (PreUnitaryObj C) (PreUnitaryObj D)}
    (h₁ : F₁ = G₁) (h₂ : G₂ = F₂) (P : PreUnitaryObj C)
    (hX₁ : (F₁.toInvolutiveFunctor.toFunctor.obj P).obj =
      (G₁.toInvolutiveFunctor.toFunctor.obj P).obj)
    (hX₂ : (G₂.toInvolutiveFunctor.toFunctor.obj P).obj =
      (F₂.toInvolutiveFunctor.toFunctor.obj P).obj)
    (m : (G₁.toInvolutiveFunctor.toFunctor.obj P).obj ⟶
      (G₂.toInvolutiveFunctor.toFunctor.obj P).obj) :
    eqToHom hX₁ ≫ m ≫ eqToHom hX₂ =
      (eqToHom h₁ : F₁ ⟶ G₁).toNatTrans.app P ≫ m ≫
        (eqToHom h₂ : G₂ ⟶ F₂).toNatTrans.app P := by
  cases h₁
  cases h₂
  cases Subsingleton.elim hX₁ rfl
  cases Subsingleton.elim hX₂ rfl
  rfl

/-- Identity preservation for `UnitaryFunctor.mapPreUnitary`. -/
theorem mapPreUnitary_id (C : Type u₁) [Category.{v₁} C] [InvolutiveCategory C] :
    UnitaryFunctor.mapPreUnitary (InvolutiveFunctor.id C) =
      UnitaryFunctor.id (PreUnitaryObj C) := by
  have h_obj : ∀ P : PreUnitaryObj C,
      (UnitaryFunctor.mapPreUnitary (InvolutiveFunctor.id C)).toInvolutiveFunctor.toFunctor.obj P =
        (UnitaryFunctor.id (PreUnitaryObj C)).toInvolutiveFunctor.toFunctor.obj P :=
    fun P ↦ PreUnitaryObj.ext_hom (by rfl) (by
      change P.iso.hom ≫ 𝟙 (daggerObj P.obj) = 𝟙 P.obj ≫ P.iso.hom ≫ 𝟙 (daggerObj P.obj)
      rw [Category.id_comp])
  exact UnitaryFunctor.ext_toFunctor (Functor.ext h_obj (fun P Q f ↦
    ((Category.comp_id f).symm.trans (Category.id_comp _).symm).trans
      (congrArg₂ CategoryStruct.comp (PreUnitaryObj.eqToHom_eq (h_obj P) (by rfl)).symm
        (congrArg (CategoryStruct.comp f)
          (PreUnitaryObj.eqToHom_eq (h_obj Q).symm (by rfl)).symm))))

/-- Composition preservation for `UnitaryFunctor.mapPreUnitary`. -/
theorem mapPreUnitary_comp {C : Type u₁} [Category.{v₁} C] [InvolutiveCategory C]
    {D : Type u₂} [Category.{v₂} D] [InvolutiveCategory D]
    {E : Type u₃} [Category.{v₃} E] [InvolutiveCategory E]
    (F : InvolutiveFunctor C D) (G : InvolutiveFunctor D E) :
    UnitaryFunctor.mapPreUnitary (F.comp G) =
      (UnitaryFunctor.mapPreUnitary F).comp (UnitaryFunctor.mapPreUnitary G) := by
  have h_obj : ∀ P : PreUnitaryObj C,
      (UnitaryFunctor.mapPreUnitary (F.comp G)).toInvolutiveFunctor.toFunctor.obj P =
        ((UnitaryFunctor.mapPreUnitary F).comp
          (UnitaryFunctor.mapPreUnitary G)).toInvolutiveFunctor.toFunctor.obj P :=
    fun P ↦ PreUnitaryObj.ext_hom (by rfl) (by
      change G.toFunctor.map (F.toFunctor.map P.iso.hom) ≫
          (G.toFunctor.map (F.preservatorIso P.obj).hom ≫
            (G.preservatorIso (F.toFunctor.obj P.obj)).hom) =
        𝟙 _ ≫ (G.toFunctor.map (F.toFunctor.map P.iso.hom ≫ (F.preservatorIso P.obj).hom) ≫
          (G.preservatorIso (F.toFunctor.obj P.obj)).hom) ≫ 𝟙 _
      rw [Category.id_comp, Category.comp_id, Functor.map_comp, Category.assoc])
  exact UnitaryFunctor.ext_toFunctor (Functor.ext h_obj (fun P Q f ↦
    ((Category.comp_id (G.toFunctor.map (F.toFunctor.map f))).symm.trans
      (Category.id_comp _).symm).trans
      (congrArg₂ CategoryStruct.comp (PreUnitaryObj.eqToHom_eq (h_obj P) (by rfl)).symm
        (congrArg (CategoryStruct.comp (G.toFunctor.map (F.toFunctor.map f)))
          (PreUnitaryObj.eqToHom_eq (h_obj Q).symm (by rfl)).symm))))

end UnitaryFunctor

namespace UnitaryCat

/-- For a locally uniform involutive category `X : InvolutiveCat.{u, u}`,
`PreUnitaryObj X.carrier` has type `Type u`, assembling into the strict 2-functor
`coreflector : InvolutiveCat.{u, u} ⥤ UnitaryCat.{u, u}`. -/
@[implicit_reducible]
def coreflector : StrictPseudofunctor InvolutiveCat.{u, u} UnitaryCat.{u, u} :=
  StrictPseudofunctor.mkImplicit
    { obj := fun X ↦ UnitaryCat.of (PreUnitaryObj X.carrier)
      map := fun F ↦ UnitaryFunctor.mapPreUnitary F
      map₂ := fun α ↦
        AchiralTrans.ofTether
          { app := fun P ↦ α.toNatTrans.app P.obj
            naturality := fun {_ _} f ↦ α.toNatTrans.naturality f }
          (fun P ↦ α.tether P.obj)
      map₂_id := fun _ ↦ AchiralTrans.ext rfl
      map₂_comp := fun _ _ ↦ AchiralTrans.ext rfl
      map_id := fun X ↦ UnitaryFunctor.mapPreUnitary_id X.carrier
      map_comp := fun F G ↦ UnitaryFunctor.mapPreUnitary_comp F G
      map₂_whisker_left := fun f g g' η ↦
        AchiralTrans.ext (NatTrans.ext (funext fun P ↦
          (Category.comp_id (η.toNatTrans.app (f.toFunctor.obj P.obj))).symm.trans
            ((Category.id_comp _).symm.trans
              (UnitaryFunctor.eq_eqToHom_preUnitary_sandwich_app
                (F₁ := UnitaryFunctor.mapPreUnitary (f.comp g))
                (G₁ := (UnitaryFunctor.mapPreUnitary f).comp (UnitaryFunctor.mapPreUnitary g))
                (F₂ := UnitaryFunctor.mapPreUnitary (f.comp g'))
                (G₂ := (UnitaryFunctor.mapPreUnitary f).comp (UnitaryFunctor.mapPreUnitary g'))
                (UnitaryFunctor.mapPreUnitary_comp f g)
                (UnitaryFunctor.mapPreUnitary_comp f g').symm P (by rfl) (by rfl)
                (η.toNatTrans.app (f.toFunctor.obj P.obj))))))
      map₂_whisker_right := fun {_ _ _ f f'} η g ↦
        AchiralTrans.ext (NatTrans.ext (funext fun P ↦
          (Category.comp_id (g.toFunctor.map (η.toNatTrans.app P.obj))).symm.trans
            ((Category.id_comp _).symm.trans
              (UnitaryFunctor.eq_eqToHom_preUnitary_sandwich_app
                (F₁ := UnitaryFunctor.mapPreUnitary (f.comp g))
                (G₁ := (UnitaryFunctor.mapPreUnitary f).comp (UnitaryFunctor.mapPreUnitary g))
                (F₂ := UnitaryFunctor.mapPreUnitary (f'.comp g))
                (G₂ := (UnitaryFunctor.mapPreUnitary f').comp (UnitaryFunctor.mapPreUnitary g))
                (UnitaryFunctor.mapPreUnitary_comp f g)
                (UnitaryFunctor.mapPreUnitary_comp f' g).symm P (by rfl) (by rfl)
                (g.toFunctor.map (η.toNatTrans.app P.obj)))))) }

/-- Unit 1-cell `η_U : U ⟶ coreflector.obj (forgetToInvolutiveCat.obj U)` in `UnitaryCat`. -/
@[implicit_reducible]
def unitApp (U : UnitaryCat.{u, u}) :
    U ⟶ coreflector.obj (forgetToInvolutiveCat.obj U) :=
  PreUnitaryObj.ofUnitaryFunctor U.carrier

/-- Counit 1-cell `ε_X : forgetToInvolutiveCat.obj (coreflector.obj X) ⟶ X` in
`InvolutiveCat`. -/
@[implicit_reducible]
def counitApp (X : InvolutiveCat.{u, u}) :
    forgetToInvolutiveCat.obj (coreflector.obj X) ⟶ X :=
  PreUnitaryObj.forgetFunctor X.carrier

/-- Strict left triangle identity `ℐ(η_U) ≫ ε_{ℐ(U)} = 𝟙 (ℐ(U))`. -/
@[simp, grind =]
theorem left_triangle (U : UnitaryCat.{u, u}) :
    forgetToInvolutiveCat.map (unitApp U) ≫ counitApp (forgetToInvolutiveCat.obj U) =
      𝟙 (forgetToInvolutiveCat.obj U) :=
  InvolutiveFunctor.ext rfl (heq_of_eq (Iso.ext (NatTrans.ext (funext fun ⟨X⟩ ↦
    Category.id_comp (𝟙 (daggerObj X))))))

/-- Strict right triangle identity `η_{Unitary(X)} ≫ Unitary(ε_X) = 𝟙 (Unitary(X))`. -/
@[simp, grind =]
theorem right_triangle (X : InvolutiveCat.{u, u}) :
    unitApp (coreflector.obj X) ≫ coreflector.map (counitApp X) =
      𝟙 (coreflector.obj X) := by
  let L : UnitaryFunctor (PreUnitaryObj X.carrier) (PreUnitaryObj X.carrier) :=
    unitApp (coreflector.obj X) ≫ coreflector.map (counitApp X)
  let R : UnitaryFunctor (PreUnitaryObj X.carrier) (PreUnitaryObj X.carrier) :=
    𝟙 (coreflector.obj X)
  have h_obj : ∀ P : PreUnitaryObj X.carrier,
      L.toInvolutiveFunctor.toFunctor.obj P = R.toInvolutiveFunctor.toFunctor.obj P :=
    fun P ↦ PreUnitaryObj.ext_hom (by rfl) (by
      change P.iso.hom ≫ 𝟙 (daggerObj P.obj) = 𝟙 P.obj ≫ P.iso.hom ≫ 𝟙 (daggerObj P.obj)
      rw [Category.id_comp])
  exact UnitaryFunctor.ext_toFunctor (Functor.ext h_obj (fun P Q f ↦
    ((Category.comp_id (f : P.obj ⟶ Q.obj)).symm.trans (Category.id_comp _).symm).trans
      (congrArg₂ CategoryStruct.comp (PreUnitaryObj.eqToHom_eq (h_obj P) (by rfl)).symm
        (congrArg (CategoryStruct.comp (f : P.obj ⟶ Q.obj))
          (PreUnitaryObj.eqToHom_eq (h_obj Q).symm (by rfl)).symm))))

/-- Left inverse law `(unitApp U) ≫ coreflector.map (forgetToInvolutiveCat.map G ≫ counitApp X) =
G` for the 2-adjunction `forgetToInvolutiveCat ⊣ coreflector`. -/
theorem adjunction_left_inv {U : UnitaryCat.{u, u}} {X : InvolutiveCat.{u, u}}
    (G : U ⟶ coreflector.obj X) :
    unitApp U ≫ coreflector.map (forgetToInvolutiveCat.map G ≫ counitApp X) = G := by
  let G' : UnitaryFunctor U.carrier (PreUnitaryObj X.carrier) := G
  let L : UnitaryFunctor U.carrier (PreUnitaryObj X.carrier) :=
    unitApp U ≫ coreflector.map (forgetToInvolutiveCat.map G ≫ counitApp X)
  have h_obj : ∀ A : U.carrier,
      L.toInvolutiveFunctor.toFunctor.obj A = G'.toInvolutiveFunctor.toFunctor.obj A :=
    fun A ↦ PreUnitaryObj.ext_hom (by rfl) (by
      let P := G'.toInvolutiveFunctor.toFunctor.obj A
      let f₁ : P.obj ⟶ (G'.toInvolutiveFunctor.toFunctor.obj (daggerObj A)).obj :=
        G'.toInvolutiveFunctor.toFunctor.map (unitaryIso A).hom
      let f₂ : (G'.toInvolutiveFunctor.toFunctor.obj (daggerObj A)).obj ⟶ daggerObj P.obj :=
        (G'.toInvolutiveFunctor.preservatorIso A).hom
      have hG : f₁ ≫ f₂ = P.iso.hom := G'.isUnitary A
      exact ((Category.assoc f₁ f₂ (𝟙 (daggerObj P.obj))).symm.trans
        (congrArg (fun m ↦ m ≫ 𝟙 (daggerObj P.obj)) hG)).trans
        (Category.id_comp (P.iso.hom ≫ 𝟙 (daggerObj P.obj))).symm)
  exact UnitaryFunctor.ext_toFunctor (Functor.ext h_obj (fun A B f ↦
    ((Category.comp_id (G'.toInvolutiveFunctor.toFunctor.map f :
        (G'.toInvolutiveFunctor.toFunctor.obj A).obj ⟶
          (G'.toInvolutiveFunctor.toFunctor.obj B).obj)).symm.trans
      (Category.id_comp _).symm).trans
      (congrArg₂ CategoryStruct.comp (PreUnitaryObj.eqToHom_eq (h_obj A) (by rfl)).symm
        (congrArg (CategoryStruct.comp (G'.toInvolutiveFunctor.toFunctor.map f :
            (G'.toInvolutiveFunctor.toFunctor.obj A).obj ⟶
              (G'.toInvolutiveFunctor.toFunctor.obj B).obj))
          (PreUnitaryObj.eqToHom_eq (h_obj B).symm (by rfl)).symm))))

/-- Right inverse law `forgetToInvolutiveCat.map (unitApp U ≫ coreflector.map F) ≫ counitApp X =
F` for the 2-adjunction `forgetToInvolutiveCat ⊣ coreflector`. -/
theorem adjunction_right_inv {U : UnitaryCat.{u, u}} {X : InvolutiveCat.{u, u}}
    (F : forgetToInvolutiveCat.obj U ⟶ X) :
    forgetToInvolutiveCat.map (unitApp U ≫ coreflector.map F) ≫ counitApp X = F :=
  InvolutiveFunctor.ext rfl (heq_of_eq (Iso.ext (NatTrans.ext (funext fun ⟨A⟩ ↦ by
    change (F.toFunctor.map (𝟙 _) ≫ (F.preservatorIso A).hom) ≫ 𝟙 _ = (F.preservatorIso A).hom
    rw [F.toFunctor.map_id, Category.id_comp, Category.comp_id]))))

/-- Forward hom-bijection `(U ⟶ coreflector.obj X) ≃ (forgetToInvolutiveCat.obj U ⟶ X)` of the
strict 2-adjunction `forgetToInvolutiveCat ⊣ coreflector`. -/
@[implicit_reducible]
def adjunctionHomEquiv (U : UnitaryCat.{u, u}) (X : InvolutiveCat.{u, u}) :
    (U ⟶ coreflector.obj X) ≃ (forgetToInvolutiveCat.obj U ⟶ X) where
  toFun G := forgetToInvolutiveCat.map G ≫ counitApp X
  invFun F := unitApp U ≫ coreflector.map F
  left_inv := adjunction_left_inv
  right_inv := adjunction_right_inv

/-- Strict 2-adjunction equivalence of hom-categories
`(U ⟶ coreflector.obj X) ≌ (forgetToInvolutiveCat.obj U ⟶ X)`. -/
def adjunctionHomCatEquiv (U : UnitaryCat.{u, u}) (X : InvolutiveCat.{u, u}) :
    (U ⟶ coreflector.obj X) ≌ (forgetToInvolutiveCat.obj U ⟶ X) where
  functor :=
    { obj := fun G ↦ forgetToInvolutiveCat.map G ≫ counitApp X
      map := fun α ↦ forgetToInvolutiveCat.map₂ α ▷ counitApp X
      map_id := fun _ ↦ by
        rw [forgetToInvolutiveCat.map₂_id, Bicategory.id_whiskerRight]
      map_comp := fun α β ↦ by
        rw [forgetToInvolutiveCat.map₂_comp, Bicategory.comp_whiskerRight] }
  inverse :=
    { obj := fun F ↦ unitApp U ≫ coreflector.map F
      map := fun β ↦ unitApp U ◁ coreflector.map₂ β
      map_id := fun _ ↦ by
        rw [coreflector.map₂_id, Bicategory.whiskerLeft_id]
      map_comp := fun β₁ β₂ ↦ by
        rw [coreflector.map₂_comp, Bicategory.whiskerLeft_comp] }
  unitIso := NatIso.ofComponents
    (fun G ↦ eqToIso (by exact (adjunction_left_inv G).symm))
    (fun {G₁ G₂} α ↦ AchiralTrans.ext (NatTrans.ext (funext fun A ↦ by
      let G₁' : UnitaryFunctor U.carrier (PreUnitaryObj X.carrier) := G₁
      let G₂' : UnitaryFunctor U.carrier (PreUnitaryObj X.carrier) := G₂
      let e₁ : G₁' = unitApp U ≫ coreflector.map (forgetToInvolutiveCat.map G₁ ≫ counitApp X) :=
        (adjunction_left_inv G₁).symm
      let e₂ : G₂' = unitApp U ≫ coreflector.map (forgetToInvolutiveCat.map G₂ ≫ counitApp X) :=
        (adjunction_left_inv G₂).symm
      have he₁ : ((eqToHom e₁ : G₁' ⟶ _).toNatTrans.app A :
          (G₁'.toInvolutiveFunctor.toFunctor.obj A).obj ⟶ _) = 𝟙 _ :=
        (UnitaryFunctor.eqToHom_toNatTrans_app_of_eq e₁ A
          (Functor.congr_obj (congrArg (fun H ↦ H.toInvolutiveFunctor.toFunctor) e₁) A)).trans
          (PreUnitaryObj.eqToHom_eq _ (by rfl))
      have he₂ : ((eqToHom e₂ : G₂' ⟶ _).toNatTrans.app A :
          (G₂'.toInvolutiveFunctor.toFunctor.obj A).obj ⟶ _) = 𝟙 _ :=
        (UnitaryFunctor.eqToHom_toNatTrans_app_of_eq e₂ A
          (Functor.congr_obj (congrArg (fun H ↦ H.toInvolutiveFunctor.toFunctor) e₂) A)).trans
          (PreUnitaryObj.eqToHom_eq _ (by rfl))
      exact ((congrArg (CategoryStruct.comp (α.toNatTrans.app A :
          (G₁'.toInvolutiveFunctor.toFunctor.obj A).obj ⟶
            (G₂'.toInvolutiveFunctor.toFunctor.obj A).obj)) he₂).trans
        (Category.comp_id _)).trans
        (((congrArg (fun m ↦ m ≫ (α.toNatTrans.app A :
            (G₁'.toInvolutiveFunctor.toFunctor.obj A).obj ⟶
              (G₂'.toInvolutiveFunctor.toFunctor.obj A).obj)) he₁).trans
          (Category.id_comp _)).symm))))
  counitIso := NatIso.ofComponents
    (fun F ↦ eqToIso (by exact adjunction_right_inv F))
    (fun {F₁ F₂} β ↦ AchiralTrans.ext (NatTrans.ext (funext fun A ↦ by
      let e₁ := adjunction_right_inv F₁
      let e₂ := adjunction_right_inv F₂
      have he₁ : (eqToHom e₁ : _ ⟶ F₁).toNatTrans.app A = 𝟙 _ :=
        InvolutiveFunctor.eqToHom_toNatTrans_app_of_eq e₁ A (by rfl)
      have he₂ : (eqToHom e₂ : _ ⟶ F₂).toNatTrans.app A = 𝟙 _ :=
        InvolutiveFunctor.eqToHom_toNatTrans_app_of_eq e₂ A (by rfl)
      exact ((congrArg (CategoryStruct.comp (β.toNatTrans.app A)) he₂).trans
        (Category.comp_id _)).trans
        (((congrArg (fun m ↦ m ≫ β.toNatTrans.app A) he₁).trans (Category.id_comp _)).symm))))
  functor_unitIso_comp G := AchiralTrans.ext (NatTrans.ext (funext fun A ↦ by
    let G' : UnitaryFunctor U.carrier (PreUnitaryObj X.carrier) := G
    let e₁ : G' = unitApp U ≫ coreflector.map (forgetToInvolutiveCat.map G ≫ counitApp X) :=
      (adjunction_left_inv G).symm
    let e₂ := adjunction_right_inv (forgetToInvolutiveCat.map G ≫ counitApp X)
    have he₁ : ((eqToHom e₁ : G' ⟶ _).toNatTrans.app A :
        (G'.toInvolutiveFunctor.toFunctor.obj A).obj ⟶ _) = 𝟙 _ :=
      (UnitaryFunctor.eqToHom_toNatTrans_app_of_eq e₁ A
        (Functor.congr_obj (congrArg (fun H ↦ H.toInvolutiveFunctor.toFunctor) e₁) A)).trans
        (PreUnitaryObj.eqToHom_eq _ (by rfl))
    have he₂ : (eqToHom e₂ : _ ⟶ forgetToInvolutiveCat.map G ≫ counitApp X).toNatTrans.app A =
        𝟙 _ :=
      InvolutiveFunctor.eqToHom_toNatTrans_app_of_eq e₂ A (by rfl)
    exact (congrArg₂ CategoryStruct.comp he₁ he₂).trans (Category.comp_id _)))

/-- Induced 1-categorical adjunction `forgetToInvolutiveCat.toFunctor ⊣ coreflector.toFunctor`. -/
def adjunction1Cat :
    forgetToInvolutiveCat.{u, u}.toFunctor ⊣ coreflector.{u}.toFunctor :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun U X ↦
        { toFun := fun F ↦ unitApp U ≫ coreflector.map F
          invFun := fun G ↦ forgetToInvolutiveCat.map G ≫ counitApp X
          left_inv := fun F ↦ adjunction_right_inv F
          right_inv := fun G ↦ adjunction_left_inv G }
      homEquiv_naturality_left_symm := fun {_ _ X} f g ↦
        Bicategory.Strict.assoc (forgetToInvolutiveCat.map f)
          (forgetToInvolutiveCat.map g) (counitApp X)
      homEquiv_naturality_right := fun {U X₁ _} f g ↦
        let f' : forgetToInvolutiveCat.obj U ⟶ X₁ := f
        (congrArg (fun h ↦ unitApp U ≫ h) (coreflector.map_comp f' g)).trans
          (Bicategory.Strict.assoc (unitApp U) (coreflector.map f') (coreflector.map g)).symm }

/-- In `InvolutiveCat`, `forgetToInvolutiveCat.map (unitApp U)` is unconditionally part of an
internal adjoint equivalence `ℐ(U) ≃ ℐ(Unitary(ℐ(U)))` with inverse `counitApp (ℐ(U))`. -/
def forgetUnitEquivalence (U : UnitaryCat.{u, u}) :
    Bicategory.Equivalence (forgetToInvolutiveCat.obj U)
      (forgetToInvolutiveCat.obj (coreflector.obj (forgetToInvolutiveCat.obj U))) :=
  Bicategory.Equivalence.mkOfAdjointifyCounit
    (f := forgetToInvolutiveCat.map (unitApp U))
    (g := counitApp (forgetToInvolutiveCat.obj U))
    (eqToIso (left_triangle U).symm)
    (InvertibleAchiralTrans.mk
      (F := counitApp (forgetToInvolutiveCat.obj U) ≫ forgetToInvolutiveCat.map (unitApp U))
      (G := 𝟙 (forgetToInvolutiveCat.obj (coreflector.obj (forgetToInvolutiveCat.obj U))))
      { hom :=
          { app := fun P ↦ (𝟙 P.obj : P.obj ⟶ P.obj)
            naturality := fun {_ _} f ↦ by
              change f ≫ 𝟙 _ = 𝟙 _ ≫ f
              rw [Category.comp_id, Category.id_comp] }
        inv :=
          { app := fun P ↦ (𝟙 P.obj : P.obj ⟶ P.obj)
            naturality := fun {_ _} f ↦ by
              change f ≫ 𝟙 _ = 𝟙 _ ≫ f
              rw [Category.comp_id, Category.id_comp] }
        hom_inv_id := NatTrans.ext (funext fun P ↦ Category.comp_id (𝟙 P.obj))
        inv_hom_id := NatTrans.ext (funext fun P ↦ Category.comp_id (𝟙 P.obj)) }
      (fun P ↦
        (congrArg (fun m ↦ 𝟙 (daggerObj P.obj) ≫ 𝟙 (daggerObj P.obj) ≫ m)
          (daggerMap_id P.obj)).trans
          (congrArg (CategoryStruct.comp (𝟙 (daggerObj P.obj)))
            (Category.comp_id (𝟙 (daggerObj P.obj)))))).toIso

/-- Necessary and sufficient criterion for `unitApp U` to admit a quasi-inverse in `UnitaryCat`:
there exists a quasi-inverse unitary functor `G` with `𝟙 U ≅ unitApp U ≫ G` and
`G ≫ unitApp U ≅ 𝟙 _` in `UnitaryCat` if and only if every pre-unitary object `(X, h)` of `U` lies
in the `u ≫ φ_Y ≫ u†` orbit of some object `Y : U` along an isomorphism `u : X ≅ Y`. -/
theorem nonempty_unitEquivalence_iff (U : UnitaryCat.{u, u}) :
    (∃ G : coreflector.obj (forgetToInvolutiveCat.obj U) ⟶ U,
      Nonempty (𝟙 U ≅ unitApp U ≫ G) ∧
        Nonempty (G ≫ unitApp U ≅ 𝟙 (coreflector.obj (forgetToInvolutiveCat.obj U)))) ↔
      ∀ P : PreUnitaryObj U.carrier,
        ∃ (Y : U.carrier) (u : P.obj ≅ Y),
          u.hom ≫ (unitaryIso Y).hom ≫ daggerMap u.hom = P.iso.hom := by
  constructor
  · rintro ⟨G, _, ⟨ε⟩⟩ P
    let G' : UnitaryFunctor (PreUnitaryObj U.carrier) U.carrier := G
    let ηU : UnitaryFunctor U.carrier (PreUnitaryObj U.carrier) :=
      PreUnitaryObj.ofUnitaryFunctor U.carrier
    let ε' : G'.comp ηU ≅ UnitaryFunctor.id (PreUnitaryObj U.carrier) := ε
    let α : UnitaryFunctor.id (PreUnitaryObj U.carrier) ⟶ G'.comp ηU := ε'.inv
    let u : P.obj ≅ G'.toInvolutiveFunctor.toFunctor.obj P :=
      { hom := ε'.inv.toNatTrans.app P
        inv := ε'.hom.toNatTrans.app P
        hom_inv_id := congrFun (congrArg NatTrans.app (congrArg AchiralTrans.toNatTrans
          ε'.inv_hom_id)) P
        inv_hom_id := congrFun (congrArg NatTrans.app (congrArg AchiralTrans.toNatTrans
          ε'.hom_inv_id)) P }
    refine ⟨G'.toInvolutiveFunctor.toFunctor.obj P, u, ?_⟩
    exact AchiralTrans.unitary_conj (UnitaryFunctor.id _).isUnitary
      (G'.comp ηU).isUnitary α P
  · intro horb
    choose Y u hu using horb
    let G₀ : PreUnitaryObj U.carrier ⥤ U.carrier :=
      { obj := Y
        map := fun {P Q} f ↦ (u P).inv ≫ f ≫ (u Q).hom
        map_id := fun P ↦ by
          change (u P).inv ≫ 𝟙 P.obj ≫ (u P).hom = 𝟙 (Y P)
          rw [Category.id_comp, (u P).inv_hom_id]
        map_comp := fun {P Q R} f g ↦ by
          change (u P).inv ≫ (f ≫ g) ≫ (u R).hom =
            ((u P).inv ≫ f ≫ (u Q).hom) ≫ ((u Q).inv ≫ g ≫ (u R).hom)
          simp only [Category.assoc]
          rw [← Category.assoc (u Q).hom, (u Q).hom_inv_id, Category.id_comp] }
    have hconj_nat : ∀ {A₁ A₂ B₁ B₂ C₁ C₂ : U.carrier}
        (v₁ : A₁ ≅ B₁) (v₂ : A₂ ≅ B₂) (c₁ : A₁ ⟶ C₁) (d₁ : C₁ ⟶ A₁) (c₂ : A₂ ⟶ C₂)
        (g : A₁ ⟶ A₂) (rhs : C₁ ⟶ C₂),
        c₁ ≫ d₁ = 𝟙 A₁ → rhs = d₁ ≫ g ≫ c₂ →
        (v₁.inv ≫ g ≫ v₂.hom) ≫ (v₂.inv ≫ c₂) = (v₁.inv ≫ c₁) ≫ rhs := by
      intro A₁ A₂ B₁ B₂ C₁ C₂ v₁ v₂ c₁ d₁ c₂ g rhs hcd hrhs
      subst hrhs
      simp only [Category.assoc]
      rw [← Category.assoc v₂.hom, v₂.hom_inv_id, Category.id_comp,
        ← Category.assoc c₁, hcd, Category.id_comp]
    let γ : (InvolutiveCategory.dagger (C := PreUnitaryObj U.carrier)) ⋙ G₀ ≅
        G₀.op ⋙ (InvolutiveCategory.dagger (C := U.carrier)) :=
      NatIso.ofComponents
        (fun P ↦ (u (PreUnitaryObj.dual P.unop)).symm ≪≫ (daggerMapIso (u P.unop)).symm)
        (fun {P Q} f ↦
          hconj_nat (u (PreUnitaryObj.dual P.unop)) (u (PreUnitaryObj.dual Q.unop))
            (daggerMap (u P.unop).inv) (daggerMap (u P.unop).hom)
            (daggerMap (u Q.unop).inv) (daggerMap f.unop)
            (daggerMap ((u Q.unop).inv ≫ f.unop ≫ (u P.unop).hom))
            (daggerMapIso (u P.unop)).symm.hom_inv_id
            ((daggerMap_comp _ _).trans (by rw [daggerMap_comp, Category.assoc])))
    let Ginv : InvolutiveFunctor (PreUnitaryObj U.carrier) U.carrier :=
      { toFunctor := G₀
        preservator := γ
        coherence := fun P ↦ by
          change ((u P).inv ≫ (involutorIso P.obj).hom ≫
              (u (PreUnitaryObj.dual (PreUnitaryObj.dual P))).hom) ≫
              ((u (PreUnitaryObj.dual (PreUnitaryObj.dual P))).inv ≫
                daggerMap (u (PreUnitaryObj.dual P)).inv) =
            (involutorIso (Y P)).hom ≫
              daggerMap ((u (PreUnitaryObj.dual P)).inv ≫ daggerMap (u P).inv)
          simp only [daggerMap_comp, Category.assoc]
          rw [← Category.assoc (u (PreUnitaryObj.dual (PreUnitaryObj.dual P))).hom,
            Iso.hom_inv_id, Category.id_comp, involutorIso_hom_naturality_assoc (u P).inv] }
    have hGu : Ginv.IsUnitary := by
      intro P
      change ((u P).inv ≫ P.iso.hom ≫ (u (PreUnitaryObj.dual P)).hom) ≫
          ((u (PreUnitaryObj.dual P)).inv ≫ daggerMap (u P).inv) =
        (unitaryIso (Y P)).hom
      simp only [Category.assoc]
      rw [← Category.assoc (u (PreUnitaryObj.dual P)).hom, Iso.hom_inv_id, Category.id_comp,
        ← hu P]
      simp only [Category.assoc]
      rw [← Category.assoc (u P).inv, (u P).inv_hom_id, Category.id_comp,
        ← daggerMap_comp, (u P).inv_hom_id, daggerMap_id, Category.comp_id]
    let G : UnitaryFunctor (PreUnitaryObj U.carrier) U.carrier := ⟨Ginv, hGu⟩
    let ηU : UnitaryFunctor U.carrier (PreUnitaryObj U.carrier) :=
      PreUnitaryObj.ofUnitaryFunctor U.carrier
    have hUnit : Nonempty (𝟙 U ≅ unitApp U ≫ G) := by
      refine ⟨UnitaryFunctor.isoOfInvertible (InvertibleAchiralTrans.mk
        (F := (UnitaryFunctor.id U.carrier).toInvolutiveFunctor)
        (G := (ηU.comp G).toInvolutiveFunctor)
        (@NatIso.ofComponents U.carrier _ U.carrier _ (𝟭 U.carrier)
          (ηU.toInvolutiveFunctor.toFunctor ⋙ G₀)
          (fun X ↦ u (ηU.toInvolutiveFunctor.toFunctor.obj X))
          (fun {X₁ X₂} f ↦ by
            let Q₁ := ηU.toInvolutiveFunctor.toFunctor.obj X₁
            let Q₂ := ηU.toInvolutiveFunctor.toFunctor.obj X₂
            change f ≫ (u Q₂).hom = (u Q₁).hom ≫ (u Q₁).inv ≫ f ≫ (u Q₂).hom
            rw [← Category.assoc (u Q₁).hom, (u Q₁).hom_inv_id, Category.id_comp]))
        (fun X ↦ by
          let P₀ := ηU.toInvolutiveFunctor.toFunctor.obj (daggerObj X)
          let P₁ := PreUnitaryObj.dual (ηU.toInvolutiveFunctor.toFunctor.obj X)
          have hid : (𝟙 (daggerObj X) : daggerObj X ⟶ daggerObj X) ≫ (u P₁).hom = (u P₁).hom :=
            Category.id_comp (u P₁).hom
          change (u P₀).hom ≫ (((u P₀).inv ≫ 𝟙 (daggerObj X) ≫ (u P₁).hom) ≫
              ((u P₁).inv ≫ daggerMap (u _).inv)) ≫ daggerMap (u _).hom = 𝟙 (daggerObj X)
          rw [hid]
          simp only [Category.assoc]
          rw [← Category.assoc (u P₁).hom, Iso.hom_inv_id, Category.id_comp,
            ← Category.assoc (u P₀).hom, Iso.hom_inv_id, Category.id_comp,
            ← daggerMap_comp, Iso.hom_inv_id, daggerMap_id]
          rfl))⟩
    have hCounit : Nonempty
        (G ≫ unitApp U ≅ 𝟙 (coreflector.obj (forgetToInvolutiveCat.obj U))) := by
      refine ⟨UnitaryFunctor.isoOfInvertible (InvertibleAchiralTrans.mk
        (F := (G.comp ηU).toInvolutiveFunctor)
        (G := (UnitaryFunctor.id (PreUnitaryObj U.carrier)).toInvolutiveFunctor)
        (NatIso.ofComponents
          (fun P ↦
            { hom := (u P).inv
              inv := (u P).hom
              hom_inv_id := (u P).inv_hom_id
              inv_hom_id := (u P).hom_inv_id })
          (fun {P₁ P₂} f ↦ by
            change ((u P₁).inv ≫ f ≫ (u P₂).hom) ≫ (u P₂).inv = (u P₁).inv ≫ f
            rw [Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]))
        (fun P ↦ by
          have hid : (𝟙 (daggerObj P.obj) : daggerObj P.obj ⟶ daggerObj P.obj) ≫
              daggerMap (u P).inv = daggerMap (u P).inv :=
            Category.id_comp (daggerMap (u P).inv)
          change (u (PreUnitaryObj.dual P)).inv ≫ 𝟙 (daggerObj P.obj) ≫
              daggerMap (u P).inv =
            ((u (PreUnitaryObj.dual P)).inv ≫ daggerMap (u P).inv) ≫ 𝟙 _
          rw [hid, Category.comp_id]))⟩
    exact ⟨G, hUnit, hCounit⟩

/-- Whenever `U` is a thin unitary category (`[Quiver.IsThin U.carrier]`), every pre-unitary object
of `U` automatically coincides with `unitaryIso`, so `unitApp U` is an internal equivalence in
`UnitaryCat`. -/
noncomputable def unitEquivalenceOfThin (U : UnitaryCat.{u, u}) [Quiver.IsThin U.carrier] :
    Bicategory.Equivalence U (coreflector.obj (forgetToInvolutiveCat.obj U)) := by
  have horb : ∀ P : PreUnitaryObj U.carrier,
      ∃ (Y : U.carrier) (u : P.obj ≅ Y),
        u.hom ≫ (unitaryIso Y).hom ≫ daggerMap u.hom = P.iso.hom :=
    fun P ↦ ⟨P.obj, Iso.refl P.obj, Subsingleton.elim _ _⟩
  let hEx := (nonempty_unitEquivalence_iff U).mpr horb
  exact Bicategory.Equivalence.mkOfAdjointifyCounit
    (Classical.choice hEx.choose_spec.1)
    (Classical.choice hEx.choose_spec.2)

end UnitaryCat

end CategoryTheory
