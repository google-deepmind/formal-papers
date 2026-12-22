module

public import PaperLib.CategoryTheory.Dagger.InvolutiveFunctor
public import Mathlib.CategoryTheory.Bicategory.Functor.StrictPseudofunctor
public import Mathlib.CategoryTheory.Bicategory.LocallyGroupoid
public import Mathlib.CategoryTheory.Category.Cat

/-!
# Strict 2-Categories of Achiral Involutive and Dagger Categories

This module organizes achiral involutive categories, involutive functors, and achiral
transformations into the strict 2-category `CategoryTheory.InvolutiveCat`, its locally groupoidal
strict `(2,1)`-category `CategoryTheory.InvolutiveIsoCat` of invertible achiral transformations,
and the strict 2-category `CategoryTheory.DaggerTwoCat` of strict dagger categories, strict dagger
functors, and dagger-isometric natural transformations, connected by forgetful and inclusion strict
pseudofunctors.

## Main declarations

- `CategoryTheory.InvertibleAchiralTrans`, `CategoryTheory.InvertibleAchiralTrans.equivIso`,
  `CategoryTheory.InvertibleAchiralTrans.equivDualTethered`: bundled invertible achiral
  transformations and equivalences with `F ≅ G` and dual-tethered achiral transformations.
- `CategoryTheory.InvolutiveCat`, `CategoryTheory.InvolutiveCat.instBicategory`,
  `CategoryTheory.InvolutiveCat.instStrict`, `CategoryTheory.InvolutiveCat.forgetToCat`,
  `CategoryTheory.InvolutiveCat.not_isLocallyGroupoid`: strict 2-category of achiral involutive
  categories, forgetful strict 2-functor to `Cat`, and proof that `InvolutiveCat` is not locally
  groupoidal.
- `CategoryTheory.InvolutiveIsoCat`, `CategoryTheory.InvolutiveIsoCat.instBicategory`,
  `CategoryTheory.InvolutiveIsoCat.instStrict`, `CategoryTheory.InvolutiveIsoCat.isLocallyGroupoid`,
  `CategoryTheory.InvolutiveIsoCat.inclusionStrict`: strict `(2,1)`-category in which all 2-cells
  are invertible achiral transformations.
- `CategoryTheory.DaggerAchiralTrans`, `CategoryTheory.DaggerTwoCat`,
  `CategoryTheory.DaggerTwoCat.instBicategory`, `CategoryTheory.DaggerTwoCat.instStrict`,
  `CategoryTheory.DaggerTwoCat.toInvolutiveCat`, `CategoryTheory.DaggerTwoCat.homEquivInvolutive`:
  strict 2-category of dagger categories and locally isomorphic strict 2-functor into
  `InvolutiveCat`.

## References

* Robin Cockett, Durgesh Kumar, Priyaa Varshinee Srinivasan, *Unitary, Inner product, and Dagger
  categories*, arXiv:2603.27614 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace CategoryTheory

open _root_.Opposite Bicategory
open scoped DaggerCategory

universe v v₁ v₂ v₃ v₄ u u₁ u₂ u₃ u₄

/-! ### Auxiliary universe-polymorphic terminal dagger category -/

/-- Universe-polymorphic one-object carrier equipped with a `DaggerCategory.{v}` structure. -/
structure TerminalDaggerObj : Type u where
  /-- The unique object of `TerminalDaggerObj`. -/
  star ::

namespace TerminalDaggerObj

/-- Default inhabitant of `TerminalDaggerObj`. -/
instance instInhabited : Inhabited TerminalDaggerObj.{u} :=
  ⟨TerminalDaggerObj.star⟩

/-- `TerminalDaggerObj` is a `Subsingleton`. -/
instance instSubsingleton : Subsingleton TerminalDaggerObj.{u} where
  allEq a b := by
    cases a
    cases b
    rfl

/-- `DaggerCategory.{v}` structure on `TerminalDaggerObj.{u}` with unit homs `PUnit.{v + 1}`. -/
@[instance_reducible]
def daggerCategory : DaggerCategory.{v} TerminalDaggerObj.{u} where
  Hom _ _ := PUnit.{v + 1}
  id _ := PUnit.unit
  comp _ _ := PUnit.unit
  dagger _ := PUnit.unit
  dagger_id _ := rfl
  dagger_comp _ _ := rfl
  dagger_dagger _ := rfl

end TerminalDaggerObj

/-! ### Invertible achiral transformations -/

/-- An invertible achiral transformation between involutive functors `F, G : C → D` is a natural
isomorphism `toNatIso : F.toFunctor ≅ G.toFunctor` whose forward component satisfies componentwise
tethering. -/
@[ext]
structure InvertibleAchiralTrans {C : Type u₁} [Category.{v₁} C] [InvolutiveCategory C]
    {D : Type u₂} [Category.{v₂} D] [InvolutiveCategory D]
    (F G : InvolutiveFunctor C D) where
  /-- The underlying natural isomorphism `F.toFunctor ≅ G.toFunctor`. -/
  toNatIso : F.toFunctor ≅ G.toFunctor
  /-- Componentwise tethering of `toNatIso.hom`. -/
  tether (X : C) :
    toNatIso.hom.app (daggerObj X) ≫ G.preservator.hom.app (op X) ≫
      daggerMap (toNatIso.hom.app X) = F.preservator.hom.app (op X) := by cat_disch

namespace InvertibleAchiralTrans

/-- Forward achiral transformation `F ⟶ G` underlying `e : InvertibleAchiralTrans F G`. -/
def toAchiralTrans {C : Type u₁} [Category.{v₁} C] [InvolutiveCategory C]
    {D : Type u₂} [Category.{v₂} D] [InvolutiveCategory D]
    {F G : InvolutiveFunctor C D} (e : InvertibleAchiralTrans F G) : AchiralTrans F G :=
  AchiralTrans.ofTether e.toNatIso.hom e.tether

/-- Inverse achiral transformation `G ⟶ F` underlying `e : InvertibleAchiralTrans F G`. -/
def invAchiralTrans {C : Type u₁} [Category.{v₁} C] [InvolutiveCategory C]
    {D : Type u₂} [Category.{v₂} D] [InvolutiveCategory D]
    {F G : InvolutiveFunctor C D} (e : InvertibleAchiralTrans F G) : AchiralTrans G F :=
  AchiralTrans.invOfNatIso e.toNatIso e.tether

/-- Convert `e : InvertibleAchiralTrans F G` to an isomorphism `F ≅ G` in
`InvolutiveFunctor C D`. -/
@[simps]
def toIso {C : Type u₁} [Category.{v₁} C] [InvolutiveCategory C]
    {D : Type u₂} [Category.{v₂} D] [InvolutiveCategory D]
    {F G : InvolutiveFunctor C D} (e : InvertibleAchiralTrans F G) : F ≅ G where
  hom := e.toAchiralTrans
  inv := e.invAchiralTrans
  hom_inv_id := InvolutiveFunctor.hom_ext e.toNatIso.hom_inv_id
  inv_hom_id := InvolutiveFunctor.hom_ext e.toNatIso.inv_hom_id

/-- Construct `InvertibleAchiralTrans F G` from an isomorphism `F ≅ G` in
`InvolutiveFunctor C D`. -/
@[simps]
def ofIso {C : Type u₁} [Category.{v₁} C] [InvolutiveCategory C]
    {D : Type u₂} [Category.{v₂} D] [InvolutiveCategory D]
    {F G : InvolutiveFunctor C D} (e : F ≅ G) : InvertibleAchiralTrans F G where
  toNatIso :=
    { hom := e.hom.toNatTrans
      inv := e.inv.toNatTrans
      hom_inv_id := congrArg AchiralTrans.toNatTrans e.hom_inv_id
      inv_hom_id := congrArg AchiralTrans.toNatTrans e.inv_hom_id }
  tether := e.hom.tether

/-- Canonical bijection between `InvertibleAchiralTrans F G` and `F ≅ G` in
`InvolutiveFunctor C D`. -/
@[simps]
def equivIso {C : Type u₁} [Category.{v₁} C] [InvolutiveCategory C]
    {D : Type u₂} [Category.{v₂} D] [InvolutiveCategory D]
    (F G : InvolutiveFunctor C D) : InvertibleAchiralTrans F G ≃ (F ≅ G) where
  toFun := toIso
  invFun := ofIso
  left_inv e := by
    ext : 1
    rfl
  right_inv e := by
    ext : 2
    rfl

/-- Canonical bijection between `InvertibleAchiralTrans F G` and dual-tethered achiral
transformations `{ α : AchiralTrans F G // α.IsDualTethered }`. -/
noncomputable def equivDualTethered {C : Type u₁} [Category.{v₁} C] [InvolutiveCategory C]
    {D : Type u₂} [Category.{v₂} D] [InvolutiveCategory D]
    (F G : InvolutiveFunctor C D) :
    InvertibleAchiralTrans F G ≃ { α : AchiralTrans F G // α.IsDualTethered } where
  toFun e :=
    ⟨e.toAchiralTrans,
      (e.toAchiralTrans.isIso_iff_dualTether).mp
        (show IsIso e.toNatIso.hom from inferInstance)⟩
  invFun s :=
    let hIso : IsIso s.val.toNatTrans := (s.val.isIso_iff_dualTether).mpr s.property
    { toNatIso := @asIso _ _ _ _ s.val.toNatTrans hIso
      tether := s.val.tether }
  left_inv e := by
    ext : 2
    rfl
  right_inv s := by
    apply Subtype.ext
    ext : 1
    rfl

end InvertibleAchiralTrans

namespace InvolutiveFunctor

/-- Left unitor 2-isomorphism `(id C).comp F ≅ F` induced by `Functor.leftUnitor`. -/
def leftUnitorIso {C : Type u₁} [Category.{v₁} C] [InvolutiveCategory C]
    {D : Type u₂} [Category.{v₂} D] [InvolutiveCategory D]
    (F : InvolutiveFunctor C D) : (InvolutiveFunctor.id C).comp F ≅ F :=
  (InvertibleAchiralTrans.mk (F := (InvolutiveFunctor.id C).comp F) (G := F)
    (Functor.leftUnitor F.toFunctor) (fun _ ↦ by
      simp only [comp_toFunctor, id_toFunctor, Functor.comp_obj, Functor.id_obj,
        Functor.leftUnitor_hom_app, Functor.op_obj, daggerMap_id, Category.id_comp,
        comp_preservator, id_preservator, Iso.trans_hom, Functor.isoWhiskerRight_hom,
        Iso.refl_hom, Functor.isoWhiskerLeft_hom, NatTrans.comp_app, Functor.whiskerRight_app,
        NatTrans.id_app, Functor.map_id, Functor.whiskerLeft_app]
      exact Category.comp_id _)).toIso

/-- Right unitor 2-isomorphism `F.comp (id D) ≅ F` induced by `Functor.rightUnitor`. -/
def rightUnitorIso {C : Type u₁} [Category.{v₁} C] [InvolutiveCategory C]
    {D : Type u₂} [Category.{v₂} D] [InvolutiveCategory D]
    (F : InvolutiveFunctor C D) : F.comp (InvolutiveFunctor.id D) ≅ F :=
  (InvertibleAchiralTrans.mk (F := F.comp (InvolutiveFunctor.id D)) (G := F)
    (Functor.rightUnitor F.toFunctor) (fun _ ↦ by
      simp only [comp_toFunctor, id_toFunctor, Functor.comp_obj, Functor.id_obj,
        Functor.rightUnitor_hom_app, Functor.op_obj, daggerMap_id, Category.id_comp,
        comp_preservator, id_preservator, Iso.trans_hom, Functor.isoWhiskerRight_hom,
        Functor.isoWhiskerLeft_hom, Iso.refl_hom, NatTrans.comp_app, Functor.whiskerRight_app,
        Functor.id_map, Functor.whiskerLeft_app, NatTrans.id_app, Category.comp_id]
      exact Category.comp_id _)).toIso

/-- Associator 2-isomorphism `(F.comp G).comp H ≅ F.comp (G.comp H)` induced by
`Functor.associator`. -/
def associatorIso {B : Type u₁} [Category.{v₁} B] [InvolutiveCategory B]
    {C : Type u₂} [Category.{v₂} C] [InvolutiveCategory C]
    {D : Type u₃} [Category.{v₃} D] [InvolutiveCategory D]
    {E : Type u₄} [Category.{v₄} E] [InvolutiveCategory E]
    (F : InvolutiveFunctor B C) (G : InvolutiveFunctor C D) (H : InvolutiveFunctor D E) :
    (F.comp G).comp H ≅ F.comp (G.comp H) :=
  (InvertibleAchiralTrans.mk (F := (F.comp G).comp H) (G := F.comp (G.comp H))
    (Functor.associator F.toFunctor G.toFunctor H.toFunctor) (fun _ ↦ by
      simp only [comp_toFunctor, Functor.comp_obj, Functor.associator_hom_app, Functor.op_obj,
        comp_preservator, Functor.isoWhiskerLeft_trans, Functor.isoWhiskerLeft_twice,
        Iso.trans_hom, Functor.isoWhiskerRight_hom, Functor.isoWhiskerLeft_hom, Iso.symm_hom,
        NatTrans.comp_app, Functor.whiskerRight_app, Functor.comp_map, Functor.whiskerLeft_app,
        Functor.associator_inv_app, Category.comp_id, Category.id_comp, daggerMap_id,
        Functor.isoWhiskerRight_trans, Functor.isoWhiskerRight_twice, Iso.trans_assoc]
      exact Category.comp_id _)).toIso

/-- Componentwise evaluation of `eqToHom h` between involutive functors whose object maps agree. -/
theorem eqToHom_toNatTrans_app_of_eq {C : Type u₁} [Category.{v₁} C] [InvolutiveCategory C]
    {D : Type u₂} [Category.{v₂} D] [InvolutiveCategory D]
    {F G : InvolutiveFunctor C D} (h : F = G) (X : C)
    (hX : F.toFunctor.obj X = G.toFunctor.obj X) :
    (eqToHom h : F ⟶ G).toNatTrans.app X = eqToHom hX := by
  cases h
  cases Subsingleton.elim hX rfl
  rfl

/-- Sandwiching a morphism between `eqToHom`s of involutive functors with definitionally equal
object maps leaves the morphism unchanged. -/
theorem eq_eqToHom_sandwich_app {C : Type u₁} [Category.{v₁} C] [InvolutiveCategory C]
    {D : Type u₂} [Category.{v₂} D] [InvolutiveCategory D]
    {F₁ G₁ F₂ G₂ : InvolutiveFunctor C D} (h₁ : F₁ = G₁) (h₂ : G₂ = F₂) (X : C)
    (hX₁ : F₁.toFunctor.obj X = G₁.toFunctor.obj X)
    (hX₂ : G₂.toFunctor.obj X = F₂.toFunctor.obj X)
    (m : G₁.toFunctor.obj X ⟶ G₂.toFunctor.obj X) :
    eqToHom hX₁ ≫ m ≫ eqToHom hX₂ =
      (eqToHom h₁ : F₁ ⟶ G₁).toNatTrans.app X ≫ m ≫
        (eqToHom h₂ : G₂ ⟶ F₂).toNatTrans.app X := by
  cases h₁
  cases h₂
  cases Subsingleton.elim hX₁ rfl
  cases Subsingleton.elim hX₂ rfl
  rfl

end InvolutiveFunctor

/-! ### The strict 2-category `InvolutiveCat` -/

/-- Bundled achiral involutive category, serving as the 0-cells of the strict 2-category
`InvolutiveCat`. -/
structure InvolutiveCat : Type (max (u + 1) (v + 1)) where
  /-- Bundle an achiral involutive category into `InvolutiveCat`. -/
  of ::
  /-- The underlying object type. -/
  carrier : Type u
  /-- Category structure on `carrier`. -/
  [instCategory : Category.{v} carrier]
  /-- Achiral involutive structure on `carrier`. -/
  [instInvolutiveCategory : InvolutiveCategory carrier]

namespace InvolutiveCat

/-- Coerce an object of `InvolutiveCat` to its underlying type. -/
instance instCoeSort : CoeSort InvolutiveCat.{v, u} (Type u) :=
  ⟨InvolutiveCat.carrier⟩

/-- Category instance on `C.carrier` for `C : InvolutiveCat`. -/
instance category (C : InvolutiveCat.{v, u}) : Category.{v} C.carrier :=
  C.instCategory

/-- Achiral involutive category instance on `C.carrier` for `C : InvolutiveCat`. -/
instance involutiveCategory (C : InvolutiveCat.{v, u}) : InvolutiveCategory C.carrier :=
  C.instInvolutiveCategory

/-- Default one-object terminal involutive category. -/
instance instInhabited : Inhabited InvolutiveCat.{v, u} :=
  let _ : DaggerCategory.{v} TerminalDaggerObj.{u} := TerminalDaggerObj.daggerCategory.{v, u}
  ⟨InvolutiveCat.of TerminalDaggerObj.{u}⟩

/-- Underlying bundled `Cat` object of `C : InvolutiveCat`. -/
def toCat (C : InvolutiveCat.{v, u}) : Cat.{v, u} :=
  Cat.of C.carrier

/-- 1-cells and 2-cells of `InvolutiveCat` organize into a bicategory. -/
instance instBicategory : Bicategory.{max v u, max v u} InvolutiveCat.{v, u} where
  Hom C D := InvolutiveFunctor C.carrier D.carrier
  id C := InvolutiveFunctor.id C.carrier
  comp F G := InvolutiveFunctor.comp F G
  homCategory _ _ := InvolutiveFunctor.instCategory
  whiskerLeft {_ _ _} V {_ _} α := AchiralTrans.whiskerLeft V α
  whiskerRight {_ _ _} {_ _} α W := AchiralTrans.whiskerRight α W
  associator {_ _ _ _} F G H := InvolutiveFunctor.associatorIso F G H
  leftUnitor {_ _} F := InvolutiveFunctor.leftUnitorIso F
  rightUnitor {_ _} F := InvolutiveFunctor.rightUnitorIso F
  whiskerLeft_id {_ _ _} _ _ := InvolutiveFunctor.hom_ext (NatTrans.ext (funext fun _ ↦ rfl))
  whiskerLeft_comp {_ _ _} _ {_ _ _} _ _ :=
    InvolutiveFunctor.hom_ext (NatTrans.ext (funext fun _ ↦ rfl))
  id_whiskerLeft {_ _} {_ _} α := InvolutiveFunctor.hom_ext (NatTrans.ext (funext fun X ↦ by
    change α.toNatTrans.app X = 𝟙 _ ≫ α.toNatTrans.app X ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id]))
  comp_whiskerLeft {_ _ _ _} V W {_ _} α :=
    InvolutiveFunctor.hom_ext (NatTrans.ext (funext fun X ↦ by
      change α.toNatTrans.app (W.toFunctor.obj (V.toFunctor.obj X)) =
        𝟙 _ ≫ α.toNatTrans.app (W.toFunctor.obj (V.toFunctor.obj X)) ≫ 𝟙 _
      rw [Category.id_comp, Category.comp_id]))
  id_whiskerRight {_ _ _} F W :=
    InvolutiveFunctor.hom_ext (NatTrans.ext (funext fun X ↦ W.toFunctor.map_id (F.toFunctor.obj X)))
  comp_whiskerRight {_ _ _} {_ _ _} α β W :=
    InvolutiveFunctor.hom_ext
      (NatTrans.ext (funext fun X ↦ W.toFunctor.map_comp (α.toNatTrans.app X) (β.toNatTrans.app X)))
  whiskerRight_id {_ _} {_ _} α := InvolutiveFunctor.hom_ext (NatTrans.ext (funext fun X ↦ by
    change α.toNatTrans.app X = 𝟙 _ ≫ α.toNatTrans.app X ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id]))
  whiskerRight_comp {_ _ _ _} {_ _} α W U :=
    InvolutiveFunctor.hom_ext (NatTrans.ext (funext fun X ↦ by
      change U.toFunctor.map (W.toFunctor.map (α.toNatTrans.app X)) =
        𝟙 _ ≫ U.toFunctor.map (W.toFunctor.map (α.toNatTrans.app X)) ≫ 𝟙 _
      rw [Category.id_comp, Category.comp_id]))
  whisker_assoc {_ _ _ _} V {_ _} α W :=
    InvolutiveFunctor.hom_ext (NatTrans.ext (funext fun X ↦ by
      change W.toFunctor.map (α.toNatTrans.app (V.toFunctor.obj X)) =
        𝟙 _ ≫ W.toFunctor.map (α.toNatTrans.app (V.toFunctor.obj X)) ≫ 𝟙 _
      rw [Category.id_comp, Category.comp_id]))
  whisker_exchange {_ _ _} {_ _} {_ _} η θ :=
    InvolutiveFunctor.hom_ext
      (NatTrans.ext (funext fun X ↦ (θ.toNatTrans.naturality (η.toNatTrans.app X)).symm))
  pentagon {_ _ _ _ _} _ _ _ K := InvolutiveFunctor.hom_ext (NatTrans.ext (funext fun _ ↦ by
    change K.toFunctor.map (𝟙 _) ≫ 𝟙 _ ≫ 𝟙 _ = 𝟙 _ ≫ 𝟙 _
    rw [Functor.map_id, Category.id_comp]))
  triangle {_ _ _} _ G := InvolutiveFunctor.hom_ext (NatTrans.ext (funext fun _ ↦ by
    change 𝟙 _ ≫ 𝟙 _ = G.toFunctor.map (𝟙 _)
    rw [Functor.map_id, Category.id_comp]))

/-- `InvolutiveCat` is a strict 2-category (`Bicategory.Strict`). -/
instance instStrict : Bicategory.Strict InvolutiveCat.{v, u} where
  id_comp {_ _} F := InvolutiveFunctor.id_comp F
  comp_id {_ _} F := InvolutiveFunctor.comp_id F
  assoc {_ _ _ _} F G H := InvolutiveFunctor.comp_assoc F G H
  leftUnitor_eqToIso {_ _} F :=
    Iso.ext (InvolutiveFunctor.hom_ext (NatTrans.ext (funext fun X ↦
      (InvolutiveFunctor.eqToHom_toNatTrans_app_of_eq (InvolutiveFunctor.id_comp F) X rfl).symm)))
  rightUnitor_eqToIso {_ _} F :=
    Iso.ext (InvolutiveFunctor.hom_ext (NatTrans.ext (funext fun X ↦
      (InvolutiveFunctor.eqToHom_toNatTrans_app_of_eq (InvolutiveFunctor.comp_id F) X rfl).symm)))
  associator_eqToIso {_ _ _ _} F G H :=
    Iso.ext (InvolutiveFunctor.hom_ext (NatTrans.ext (funext fun X ↦
      (InvolutiveFunctor.eqToHom_toNatTrans_app_of_eq
        (InvolutiveFunctor.comp_assoc F G H) X rfl).symm)))

/-- Exposed 1-category instance on `InvolutiveCat` induced by `instStrict`. -/
instance instLargeCategory : LargeCategory.{max v u} InvolutiveCat.{v, u} where
  id_comp := Bicategory.Strict.id_comp
  comp_id := Bicategory.Strict.comp_id
  assoc := Bicategory.Strict.assoc

/-- Forgetful strict 2-functor `InvolutiveCat ⥤ Cat` sending an involutive category to its
underlying category, an involutive functor to `toFunctor`, and an achiral transformation to
`toNatTrans`. -/
def forgetToCat : StrictPseudofunctor InvolutiveCat.{v, u} Cat.{v, u} :=
  StrictPseudofunctor.mk''
    { obj := fun C ↦ Cat.of C.carrier
      map := fun F ↦ F.toFunctor.toCatHom
      map₂ := fun η ↦ η.toNatTrans.toCatHom₂
      map₂_id := fun _ ↦ rfl
      map₂_comp := fun _ _ ↦ rfl
      map_id := fun _ ↦ rfl
      map_comp := fun _ _ ↦ rfl
      map₂_whisker_left := fun f _ _ η ↦
        Cat.Hom₂.ext (NatTrans.ext (funext fun X ↦
          (Category.comp_id (η.toNatTrans.app (f.toFunctor.obj X))).symm.trans
            (Category.id_comp _).symm))
      map₂_whisker_right := fun η g ↦
        Cat.Hom₂.ext (NatTrans.ext (funext fun X ↦
          (Category.comp_id (g.toFunctor.map (η.toNatTrans.app X))).symm.trans
            (Category.id_comp _).symm)) }

/-- Bundled terminal object of `InvolutiveCat.{0, 1}` built on `TerminalDaggerObj.{1}`. -/
def terminalObj : InvolutiveCat.{0, 1} :=
  @InvolutiveCat.of TerminalDaggerObj.{1}
    (TerminalDaggerObj.daggerCategory.{0, 1}).toCategory
    (@DaggerCategory.toInvolutiveCategory _ TerminalDaggerObj.daggerCategory.{0, 1})

/-- Constant strict dagger functor from `terminalObj` to `RelCat.{0}` picking out
`X : RelCat.{0}`. -/
def constRelFunctor (X : RelCat.{0}) : terminalObj ⟶ InvolutiveCat.of RelCat.{0} :=
  @InvolutiveFunctor.ofDaggerFunctor TerminalDaggerObj.{1}
    TerminalDaggerObj.daggerCategory.{0, 1} RelCat.{0} _
    ((@CategoryTheory.Functor.const TerminalDaggerObj.{1}
      (TerminalDaggerObj.daggerCategory.{0, 1}).toCategory _ _).obj X)
    (@Functor.IsDagger.mk TerminalDaggerObj.{1} TerminalDaggerObj.daggerCategory.{0, 1}
      RelCat.{0} _
      ((@CategoryTheory.Functor.const TerminalDaggerObj.{1}
        (TerminalDaggerObj.daggerCategory.{0, 1}).toCategory _ _).obj X)
      (fun _ ↦ (DaggerCategory.dagger_id X).symm))

/-- `InvolutiveCat.{0, 1}` is not locally groupoidal because `RelCat.embedFinTwoToFinThree`
induces a non-invertible achiral transformation between constant dagger functors into `RelCat`. -/
theorem not_isLocallyGroupoid : ¬ Bicategory.IsLocallyGroupoid InvolutiveCat.{0, 1} := by
  intro hlg
  let C₀ : InvolutiveCat.{0, 1} := terminalObj
  let D₀ : InvolutiveCat.{0, 1} := InvolutiveCat.of RelCat.{0}
  let X₂ : RelCat.{0} := RelCat.graphFunctor.obj (Fin 2)
  let X₃ : RelCat.{0} := RelCat.graphFunctor.obj (Fin 3)
  let F : C₀ ⟶ D₀ := constRelFunctor X₂
  let G : C₀ ⟶ D₀ := constRelFunctor X₃
  let αNat : F.toFunctor ⟶ G.toFunctor :=
    { app := fun _ ↦ RelCat.embedFinTwoToFinThree
      naturality := fun {_ _} f ↦ by
        have hf : f = PUnit.unit := rfl
        subst hf
        change 𝟙 X₂ ≫ RelCat.embedFinTwoToFinThree = RelCat.embedFinTwoToFinThree ≫ 𝟙 X₃
        rw [Category.id_comp, Category.comp_id] }
  let α : F ⟶ G :=
    AchiralTrans.ofTether αNat (fun _ ↦ by
      change RelCat.embedFinTwoToFinThree ≫ 𝟙 X₃ ≫ RelCat.embedFinTwoToFinThree† = 𝟙 X₂
      rw [Category.id_comp]
      exact (DaggerCategory.isIsometry_iff RelCat.embedFinTwoToFinThree).mp
        RelCat.isIsometry_embedFinTwoToFinThree)
  have hGrp : IsGroupoid (C₀ ⟶ D₀) := hlg C₀ D₀
  have hIsoHom : IsIso (C := C₀ ⟶ D₀) α :=
    @IsGroupoid.all_isIso (C₀ ⟶ D₀) _ hGrp F G α
  have hNatIso : IsIso α.toNatTrans :=
    (AchiralTrans.isIso_toNatTrans_iff α).mpr hIsoHom
  have hAppIso : IsIso (α.toNatTrans.app TerminalDaggerObj.star) :=
    @NatIso.isIso_app_of_isIso _ _ _ _ _ _ α.toNatTrans hNatIso TerminalDaggerObj.star
  have hUnitary : DaggerCategory.IsUnitary RelCat.embedFinTwoToFinThree :=
    (RelCat.isUnitary_iff_isIso RelCat.embedFinTwoToFinThree).mpr hAppIso
  exact RelCat.not_isUnitary_embedFinTwoToFinThree hUnitary

end InvolutiveCat

/-! ### The strict `(2,1)`-category `InvolutiveIsoCat` -/

/-- Bundled achiral involutive category serving as the 0-cells of the strict `(2,1)`-category
`InvolutiveIsoCat` in which 2-cells are invertible achiral transformations. -/
structure InvolutiveIsoCat : Type (max (u + 1) (v + 1)) where
  /-- Bundle an achiral involutive category into `InvolutiveIsoCat`. -/
  of ::
  /-- The underlying object type. -/
  carrier : Type u
  /-- Category structure on `carrier`. -/
  [instCategory : Category.{v} carrier]
  /-- Achiral involutive structure on `carrier`. -/
  [instInvolutiveCategory : InvolutiveCategory carrier]

namespace InvolutiveIsoCat

/-- Coerce an object of `InvolutiveIsoCat` to its underlying type. -/
instance instCoeSort : CoeSort InvolutiveIsoCat.{v, u} (Type u) :=
  ⟨InvolutiveIsoCat.carrier⟩

/-- Category instance on `C.carrier` for `C : InvolutiveIsoCat`. -/
instance category (C : InvolutiveIsoCat.{v, u}) : Category.{v} C.carrier :=
  C.instCategory

/-- Achiral involutive category instance on `C.carrier` for `C : InvolutiveIsoCat`. -/
instance involutiveCategory (C : InvolutiveIsoCat.{v, u}) : InvolutiveCategory C.carrier :=
  C.instInvolutiveCategory

/-- Default inhabitant of `InvolutiveIsoCat`. -/
instance instInhabited : Inhabited InvolutiveIsoCat.{v, u} :=
  let _ : DaggerCategory.{v} TerminalDaggerObj.{u} := TerminalDaggerObj.daggerCategory.{v, u}
  ⟨InvolutiveIsoCat.of TerminalDaggerObj.{u}⟩

/-- Project `C : InvolutiveIsoCat` to the corresponding object of `InvolutiveCat`. -/
def toInvolutiveCat (C : InvolutiveIsoCat.{v, u}) : InvolutiveCat.{v, u} :=
  InvolutiveCat.of C.carrier

private theorem core_isoMk_eqToIso {C D : InvolutiveCat.{v, u}} {f g : C ⟶ D} (h : f = g) :
    Core.isoMk (eqToIso h) = eqToIso (congrArg Core.mk h) := by
  cases h
  rfl

/-- Bicategory structure on `InvolutiveIsoCat`. -/
instance instBicategory : Bicategory.{max v u, max v u} InvolutiveIsoCat.{v, u} where
  Hom C D := Core (C.toInvolutiveCat ⟶ D.toInvolutiveCat)
  id C := ⟨𝟙 C.toInvolutiveCat⟩
  comp F G := ⟨F.of ≫ G.of⟩
  homCategory C D := inferInstanceAs (Category (Core (C.toInvolutiveCat ⟶ D.toInvolutiveCat)))
  whiskerLeft {_ _ _} V {_ _} η := CoreHom.mk (whiskerLeftIso V.of (CoreHom.iso η))
  whiskerRight {_ _ _} {_ _} η W := CoreHom.mk (whiskerRightIso (CoreHom.iso η) W.of)
  associator {_ _ _ _} F G H := Core.isoMk (associator F.of G.of H.of)
  leftUnitor {_ _} F := Core.isoMk (leftUnitor F.of)
  rightUnitor {_ _} F := Core.isoMk (rightUnitor F.of)
  whiskerLeft_id {_ _ _} V F := CoreHom.ext (Iso.ext (Bicategory.whiskerLeft_id V.of F.of))
  whiskerLeft_comp {_ _ _} V {_ _ _} η θ :=
    CoreHom.ext (Iso.ext (Bicategory.whiskerLeft_comp V.of (CoreHom.iso η).hom (CoreHom.iso θ).hom))
  id_whiskerLeft {_ _} {_ _} η :=
    CoreHom.ext (Iso.ext (Bicategory.id_whiskerLeft (CoreHom.iso η).hom))
  comp_whiskerLeft {_ _ _ _} V W {_ _} η :=
    CoreHom.ext (Iso.ext (Bicategory.comp_whiskerLeft V.of W.of (CoreHom.iso η).hom))
  id_whiskerRight {_ _ _} F W := CoreHom.ext (Iso.ext (Bicategory.id_whiskerRight F.of W.of))
  comp_whiskerRight {_ _ _} {_ _ _} η θ W :=
    CoreHom.ext
      (Iso.ext (Bicategory.comp_whiskerRight (CoreHom.iso η).hom (CoreHom.iso θ).hom W.of))
  whiskerRight_id {_ _} {_ _} η :=
    CoreHom.ext (Iso.ext (Bicategory.whiskerRight_id (CoreHom.iso η).hom))
  whiskerRight_comp {_ _ _ _} {_ _} η W U :=
    CoreHom.ext (Iso.ext (Bicategory.whiskerRight_comp (CoreHom.iso η).hom W.of U.of))
  whisker_assoc {_ _ _ _} V {_ _} η W :=
    CoreHom.ext (Iso.ext (Bicategory.whisker_assoc V.of (CoreHom.iso η).hom W.of))
  whisker_exchange {_ _ _} {_ _} {_ _} η θ :=
    CoreHom.ext (Iso.ext (Bicategory.whisker_exchange (CoreHom.iso η).hom (CoreHom.iso θ).hom))
  pentagon {_ _ _ _ _} F G H K :=
    CoreHom.ext (Iso.ext (Bicategory.pentagon F.of G.of H.of K.of))
  triangle {_ _ _} F G :=
    CoreHom.ext (Iso.ext (Bicategory.triangle F.of G.of))

/-- Hom-groupoid instance on 1-morphisms of `InvolutiveIsoCat`. -/
instance instGroupoidHom (C D : InvolutiveIsoCat.{v, u}) : Groupoid.{max v u} (C ⟶ D) :=
  inferInstanceAs (Groupoid (Core (C.toInvolutiveCat ⟶ D.toInvolutiveCat)))

/-- `InvolutiveIsoCat` is a strict `(2,1)`-category (`Bicategory.Strict`). -/
instance instStrict : Bicategory.Strict InvolutiveIsoCat.{v, u} where
  id_comp {_ _} F := by
    cases F with
    | mk f => exact congrArg Core.mk (Bicategory.Strict.id_comp f)
  comp_id {_ _} F := by
    cases F with
    | mk f => exact congrArg Core.mk (Bicategory.Strict.comp_id f)
  assoc {_ _ _ _} F G H := by
    cases F with
    | mk f =>
      cases G with
      | mk g =>
        cases H with
        | mk h => exact congrArg Core.mk (Bicategory.Strict.assoc f g h)
  leftUnitor_eqToIso {_ _} F := by
    cases F with
    | mk f =>
      change Core.isoMk (leftUnitor f) = eqToIso (congrArg Core.mk (Bicategory.Strict.id_comp f))
      rw [Bicategory.Strict.leftUnitor_eqToIso f]
      exact core_isoMk_eqToIso (Bicategory.Strict.id_comp f)
  rightUnitor_eqToIso {_ _} F := by
    cases F with
    | mk f =>
      change Core.isoMk (rightUnitor f) = eqToIso (congrArg Core.mk (Bicategory.Strict.comp_id f))
      rw [Bicategory.Strict.rightUnitor_eqToIso f]
      exact core_isoMk_eqToIso (Bicategory.Strict.comp_id f)
  associator_eqToIso {_ _ _ _} F G H := by
    cases F with
    | mk f =>
      cases G with
      | mk g =>
        cases H with
        | mk h =>
          change Core.isoMk (associator f g h) =
            eqToIso (congrArg Core.mk (Bicategory.Strict.assoc f g h))
          rw [Bicategory.Strict.associator_eqToIso f g h]
          exact core_isoMk_eqToIso (Bicategory.Strict.assoc f g h)

/-- Exposed 1-category instance on `InvolutiveIsoCat` induced by `instStrict`. -/
instance instLargeCategory : LargeCategory.{max v u} InvolutiveIsoCat.{v, u} where
  id_comp := Bicategory.Strict.id_comp
  comp_id := Bicategory.Strict.comp_id
  assoc := Bicategory.Strict.assoc

/-- Every hom-category in `InvolutiveIsoCat` is a groupoid (`IsLocallyGroupoid`). -/
theorem isLocallyGroupoid : Bicategory.IsLocallyGroupoid InvolutiveIsoCat.{v, u} :=
  fun _ _ ↦ inferInstance

/-- Canonical strict 2-functor embedding `InvolutiveIsoCat` into `InvolutiveCat`. -/
def inclusionStrict : StrictPseudofunctor InvolutiveIsoCat.{v, u} InvolutiveCat.{v, u} :=
  StrictPseudofunctor.mk''
    { obj := fun C ↦ C.toInvolutiveCat
      map := fun F ↦ F.of
      map₂ := fun η ↦ (CoreHom.iso η).hom
      map₂_id := fun _ ↦ rfl
      map₂_comp := fun _ _ ↦ rfl
      map_id := fun _ ↦ rfl
      map_comp := fun _ _ ↦ rfl
      map₂_whisker_left := fun _ _ _ _ ↦ by
        rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
        rfl
      map₂_whisker_right := fun _ _ ↦ by
        rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
        rfl }

end InvolutiveIsoCat

/-! ### The strict 2-category `DaggerTwoCat` of strict dagger categories -/

/-- A 2-cell between strict dagger functors `F, G : DaggerFunctor C D` is a natural transformation
`toNatTrans : F.toFunctor ⟶ G.toFunctor` whose components are dagger isometries. -/
@[ext]
structure DaggerAchiralTrans {C : Type u₁} [DaggerCategory.{v₁} C]
    {D : Type u₂} [DaggerCategory.{v₂} D] (F G : DaggerFunctor C D) where
  /-- The underlying natural transformation `F.toFunctor ⟶ G.toFunctor`. -/
  toNatTrans : F.toFunctor ⟶ G.toFunctor
  /-- Componentwise dagger-isometry law `α_X ≫ (α_X)† = 𝟙 (F X)`. -/
  isometry_app (X : C) : toNatTrans.app X ≫ (toNatTrans.app X)† = 𝟙 (F.toFunctor.obj X) := by
    cat_disch

namespace DaggerAchiralTrans

/-- Identity 2-cell on a strict dagger functor `F`. -/
def id {C : Type u₁} [DaggerCategory.{v₁} C] {D : Type u₂} [DaggerCategory.{v₂} D]
    (F : DaggerFunctor C D) : DaggerAchiralTrans F F where
  toNatTrans := 𝟙 F.toFunctor
  isometry_app _ := by simp

/-- Vertical composition of dagger-isometric natural transformations. -/
def comp {C : Type u₁} [DaggerCategory.{v₁} C] {D : Type u₂} [DaggerCategory.{v₂} D]
    {F G H : DaggerFunctor C D} (α : DaggerAchiralTrans F G) (β : DaggerAchiralTrans G H) :
    DaggerAchiralTrans F H where
  toNatTrans := α.toNatTrans ≫ β.toNatTrans
  isometry_app X := by
    change (α.toNatTrans.app X ≫ β.toNatTrans.app X) ≫
      (α.toNatTrans.app X ≫ β.toNatTrans.app X)† = 𝟙 _
    rw [DaggerCategory.dagger_comp, Category.assoc,
      ← Category.assoc (β.toNatTrans.app X), β.isometry_app X, Category.id_comp, α.isometry_app X]

/-- Left whiskering of `α : DaggerAchiralTrans F G` along `V : DaggerFunctor C D`. -/
def whiskerLeft {C : Type u₁} [DaggerCategory.{v₁} C] {D : Type u₂} [DaggerCategory.{v₂} D]
    {E : Type u₃} [DaggerCategory.{v₃} E] (V : DaggerFunctor C D) {F G : DaggerFunctor D E}
    (α : DaggerAchiralTrans F G) : DaggerAchiralTrans (V.comp F) (V.comp G) where
  toNatTrans := Functor.whiskerLeft V.toFunctor α.toNatTrans
  isometry_app X := α.isometry_app (V.toFunctor.obj X)

/-- Right whiskering of `α : DaggerAchiralTrans F G` along `W : DaggerFunctor D E`. -/
def whiskerRight {C : Type u₁} [DaggerCategory.{v₁} C] {D : Type u₂} [DaggerCategory.{v₂} D]
    {E : Type u₃} [DaggerCategory.{v₃} E] {F G : DaggerFunctor C D} (α : DaggerAchiralTrans F G)
    (W : DaggerFunctor D E) : DaggerAchiralTrans (F.comp W) (G.comp W) where
  toNatTrans := Functor.whiskerRight α.toNatTrans W.toFunctor
  isometry_app X := by
    change W.toFunctor.map (α.toNatTrans.app X) ≫ (W.toFunctor.map (α.toNatTrans.app X))† = 𝟙 _
    rw [← Functor.IsDagger.map_dagger, ← W.toFunctor.map_comp, α.isometry_app X, W.toFunctor.map_id]

/-- Upgrade `α : DaggerAchiralTrans F G` to an `AchiralTrans` between the induced involutive
functors. -/
def toAchiralTrans {C : Type u₁} [DaggerCategory.{v₁} C] {D : Type u₂} [DaggerCategory.{v₂} D]
    {F G : DaggerFunctor C D} (α : DaggerAchiralTrans F G) :
    AchiralTrans F.toInvolutiveFunctor G.toInvolutiveFunctor :=
  AchiralTrans.ofDaggerIsometry α.toNatTrans α.isometry_app

end DaggerAchiralTrans

namespace DaggerFunctor

/-- Category structure on `DaggerFunctor C D` with `DaggerAchiralTrans` as morphisms. -/
@[instance_reducible]
def homCategory (C : Type u₁) [DaggerCategory.{v₁} C]
    (D : Type u₂) [DaggerCategory.{v₂} D] : Category (DaggerFunctor C D) where
  Hom := DaggerAchiralTrans
  id := DaggerAchiralTrans.id
  comp := DaggerAchiralTrans.comp
  id_comp α := DaggerAchiralTrans.ext (Category.id_comp α.toNatTrans)
  comp_id α := DaggerAchiralTrans.ext (Category.comp_id α.toNatTrans)
  assoc α β γ := DaggerAchiralTrans.ext (Category.assoc α.toNatTrans β.toNatTrans γ.toNatTrans)

/-- Left unit law for `DaggerFunctor.comp`. -/
@[simp, grind =]
theorem id_comp {C : Type u₁} [DaggerCategory.{v₁} C] {D : Type u₂} [DaggerCategory.{v₂} D]
    (F : DaggerFunctor C D) : (DaggerFunctor.id C).comp F = F := by
  cases F
  rfl

/-- Right unit law for `DaggerFunctor.comp`. -/
@[simp, grind =]
theorem comp_id {C : Type u₁} [DaggerCategory.{v₁} C] {D : Type u₂} [DaggerCategory.{v₂} D]
    (F : DaggerFunctor C D) : F.comp (DaggerFunctor.id D) = F := by
  cases F
  rfl

/-- Associativity of `DaggerFunctor.comp`. -/
@[simp, grind =]
theorem comp_assoc {B : Type u} [DaggerCategory.{v} B] {C : Type u₁} [DaggerCategory.{v₁} C]
    {D : Type u₂} [DaggerCategory.{v₂} D] {E : Type u₃} [DaggerCategory.{v₃} E]
    (F : DaggerFunctor B C) (G : DaggerFunctor C D) (H : DaggerFunctor D E) :
    (F.comp G).comp H = F.comp (G.comp H) := by
  cases F
  cases G
  cases H
  rfl

end DaggerFunctor

/-- Bundled strict dagger category, serving as the 0-cells of the strict 2-category
`DaggerTwoCat`. -/
structure DaggerTwoCat : Type (max (u + 1) (v + 1)) where
  /-- Bundle a `DaggerCategory` into `DaggerTwoCat`. -/
  of ::
  /-- The underlying object type. -/
  carrier : Type u
  /-- Dagger category structure on `carrier`. -/
  [instDaggerCategory : DaggerCategory.{v} carrier]

namespace DaggerTwoCat

/-- Coerce an object of `DaggerTwoCat` to its underlying type. -/
instance instCoeSort : CoeSort DaggerTwoCat.{v, u} (Type u) :=
  ⟨DaggerTwoCat.carrier⟩

/-- `DaggerCategory` instance on `C.carrier` for `C : DaggerTwoCat`. -/
instance daggerCategory (C : DaggerTwoCat.{v, u}) : DaggerCategory.{v} C.carrier :=
  C.instDaggerCategory

/-- Default one-object terminal dagger category. -/
instance instInhabited : Inhabited DaggerTwoCat.{v, u} :=
  let _ : DaggerCategory.{v} TerminalDaggerObj.{u} := TerminalDaggerObj.daggerCategory.{v, u}
  ⟨DaggerTwoCat.of TerminalDaggerObj.{u}⟩

/-- Bicategory structure on `DaggerTwoCat`. -/
instance instBicategory : Bicategory.{max v u, max v u} DaggerTwoCat.{v, u} where
  Hom C D := DaggerFunctor C.carrier D.carrier
  id C := DaggerFunctor.id C.carrier
  comp F G := DaggerFunctor.comp F G
  homCategory C D := DaggerFunctor.homCategory C.carrier D.carrier
  whiskerLeft {_ _ _} V {_ _} α := DaggerAchiralTrans.whiskerLeft V α
  whiskerRight {_ _ _} {_ _} α W := DaggerAchiralTrans.whiskerRight α W
  associator {A _ _ D} F G H :=
    @Iso.mk _ (DaggerFunctor.homCategory A.carrier D.carrier) _ _
      ⟨(Functor.associator F.toFunctor G.toFunctor H.toFunctor).hom, fun X ↦ by
        change 𝟙 (H.toFunctor.obj (G.toFunctor.obj (F.toFunctor.obj X))) ≫
          (𝟙 (H.toFunctor.obj (G.toFunctor.obj (F.toFunctor.obj X))))† = 𝟙 _
        rw [DaggerCategory.dagger_id, Category.comp_id]⟩
      ⟨(Functor.associator F.toFunctor G.toFunctor H.toFunctor).inv, fun X ↦ by
        change 𝟙 (H.toFunctor.obj (G.toFunctor.obj (F.toFunctor.obj X))) ≫
          (𝟙 (H.toFunctor.obj (G.toFunctor.obj (F.toFunctor.obj X))))† = 𝟙 _
        rw [DaggerCategory.dagger_id, Category.comp_id]⟩
      (DaggerAchiralTrans.ext (Functor.associator F.toFunctor G.toFunctor H.toFunctor).hom_inv_id)
      (DaggerAchiralTrans.ext (Functor.associator F.toFunctor G.toFunctor H.toFunctor).inv_hom_id)
  leftUnitor {C D} F :=
    @Iso.mk _ (DaggerFunctor.homCategory C.carrier D.carrier) _ _
      ⟨(Functor.leftUnitor F.toFunctor).hom, fun X ↦ by
        change 𝟙 (F.toFunctor.obj X) ≫ (𝟙 (F.toFunctor.obj X))† = 𝟙 (F.toFunctor.obj X)
        rw [DaggerCategory.dagger_id, Category.comp_id]⟩
      ⟨(Functor.leftUnitor F.toFunctor).inv, fun X ↦ by
        change 𝟙 (F.toFunctor.obj X) ≫ (𝟙 (F.toFunctor.obj X))† = 𝟙 (F.toFunctor.obj X)
        rw [DaggerCategory.dagger_id, Category.comp_id]⟩
      (DaggerAchiralTrans.ext (Functor.leftUnitor F.toFunctor).hom_inv_id)
      (DaggerAchiralTrans.ext (Functor.leftUnitor F.toFunctor).inv_hom_id)
  rightUnitor {C D} F :=
    @Iso.mk _ (DaggerFunctor.homCategory C.carrier D.carrier) _ _
      ⟨(Functor.rightUnitor F.toFunctor).hom, fun X ↦ by
        change 𝟙 (F.toFunctor.obj X) ≫ (𝟙 (F.toFunctor.obj X))† = 𝟙 (F.toFunctor.obj X)
        rw [DaggerCategory.dagger_id, Category.comp_id]⟩
      ⟨(Functor.rightUnitor F.toFunctor).inv, fun X ↦ by
        change 𝟙 (F.toFunctor.obj X) ≫ (𝟙 (F.toFunctor.obj X))† = 𝟙 (F.toFunctor.obj X)
        rw [DaggerCategory.dagger_id, Category.comp_id]⟩
      (DaggerAchiralTrans.ext (Functor.rightUnitor F.toFunctor).hom_inv_id)
      (DaggerAchiralTrans.ext (Functor.rightUnitor F.toFunctor).inv_hom_id)
  whiskerLeft_id {_ _ _} _ _ := DaggerAchiralTrans.ext (NatTrans.ext (funext fun _ ↦ rfl))
  whiskerLeft_comp {_ _ _} _ {_ _ _} _ _ :=
    DaggerAchiralTrans.ext (NatTrans.ext (funext fun _ ↦ rfl))
  id_whiskerLeft {_ _} {_ _} α := DaggerAchiralTrans.ext (NatTrans.ext (funext fun X ↦ by
    change α.toNatTrans.app X = 𝟙 _ ≫ α.toNatTrans.app X ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id]))
  comp_whiskerLeft {_ _ _ _} V W {_ _} α :=
    DaggerAchiralTrans.ext (NatTrans.ext (funext fun X ↦ by
      change α.toNatTrans.app (W.toFunctor.obj (V.toFunctor.obj X)) =
        𝟙 _ ≫ α.toNatTrans.app (W.toFunctor.obj (V.toFunctor.obj X)) ≫ 𝟙 _
      rw [Category.id_comp, Category.comp_id]))
  id_whiskerRight {_ _ _} F W :=
    DaggerAchiralTrans.ext (NatTrans.ext (funext fun X ↦ W.toFunctor.map_id (F.toFunctor.obj X)))
  comp_whiskerRight {_ _ _} {_ _ _} α β W :=
    DaggerAchiralTrans.ext
      (NatTrans.ext (funext fun X ↦ W.toFunctor.map_comp (α.toNatTrans.app X) (β.toNatTrans.app X)))
  whiskerRight_id {_ _} {_ _} α := DaggerAchiralTrans.ext (NatTrans.ext (funext fun X ↦ by
    change α.toNatTrans.app X = 𝟙 _ ≫ α.toNatTrans.app X ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id]))
  whiskerRight_comp {_ _ _ _} {_ _} α W U :=
    DaggerAchiralTrans.ext (NatTrans.ext (funext fun X ↦ by
      change U.toFunctor.map (W.toFunctor.map (α.toNatTrans.app X)) =
        𝟙 _ ≫ U.toFunctor.map (W.toFunctor.map (α.toNatTrans.app X)) ≫ 𝟙 _
      rw [Category.id_comp, Category.comp_id]))
  whisker_assoc {_ _ _ _} V {_ _} α W :=
    DaggerAchiralTrans.ext (NatTrans.ext (funext fun X ↦ by
      change W.toFunctor.map (α.toNatTrans.app (V.toFunctor.obj X)) =
        𝟙 _ ≫ W.toFunctor.map (α.toNatTrans.app (V.toFunctor.obj X)) ≫ 𝟙 _
      rw [Category.id_comp, Category.comp_id]))
  whisker_exchange {_ _ _} {_ _} {_ _} η θ :=
    DaggerAchiralTrans.ext
      (NatTrans.ext (funext fun X ↦ (θ.toNatTrans.naturality (η.toNatTrans.app X)).symm))
  pentagon {_ _ _ _ _} _ _ _ K := DaggerAchiralTrans.ext (NatTrans.ext (funext fun _ ↦ by
    change K.toFunctor.map (𝟙 _) ≫ 𝟙 _ ≫ 𝟙 _ = 𝟙 _ ≫ 𝟙 _
    rw [Functor.map_id, Category.id_comp]))
  triangle {_ _ _} _ G := DaggerAchiralTrans.ext (NatTrans.ext (funext fun _ ↦ by
    change 𝟙 _ ≫ 𝟙 _ = G.toFunctor.map (𝟙 _)
    rw [Functor.map_id, Category.id_comp]))

/-- Componentwise evaluation of `eqToHom h` between 1-morphisms of `DaggerTwoCat`. -/
theorem hom₂_eqToHom_app_of_eq {C D : DaggerTwoCat.{v, u}} {F G : C ⟶ D} (h : F = G)
    (X : C.carrier) (hX : F.toFunctor.obj X = G.toFunctor.obj X) :
    (eqToHom h : F ⟶ G).toNatTrans.app X = eqToHom hX := by
  cases h
  cases Subsingleton.elim hX rfl
  rfl

/-- `DaggerTwoCat` is a strict 2-category (`Bicategory.Strict`). -/
instance instStrict : Bicategory.Strict DaggerTwoCat.{v, u} where
  id_comp {_ _} F := DaggerFunctor.id_comp F
  comp_id {_ _} F := DaggerFunctor.comp_id F
  assoc {_ _ _ _} F G H := DaggerFunctor.comp_assoc F G H
  leftUnitor_eqToIso {_ _} F :=
    Iso.ext (DaggerAchiralTrans.ext (NatTrans.ext (funext fun X ↦
      (hom₂_eqToHom_app_of_eq (DaggerFunctor.id_comp F) X rfl).symm)))
  rightUnitor_eqToIso {_ _} F :=
    Iso.ext (DaggerAchiralTrans.ext (NatTrans.ext (funext fun X ↦
      (hom₂_eqToHom_app_of_eq (DaggerFunctor.comp_id F) X rfl).symm)))
  associator_eqToIso {_ _ _ _} F G H :=
    Iso.ext (DaggerAchiralTrans.ext (NatTrans.ext (funext fun X ↦
      (hom₂_eqToHom_app_of_eq (DaggerFunctor.comp_assoc F G H) X rfl).symm)))

/-- Exposed 1-category instance on `DaggerTwoCat` induced by `instStrict`. -/
instance instLargeCategory : LargeCategory.{max v u} DaggerTwoCat.{v, u} where
  id_comp := Bicategory.Strict.id_comp
  comp_id := Bicategory.Strict.comp_id
  assoc := Bicategory.Strict.assoc

/-- Canonical strict 2-functor embedding `DaggerTwoCat` into `InvolutiveCat`. -/
def toInvolutiveCat : StrictPseudofunctor DaggerTwoCat.{v, u} InvolutiveCat.{v, u} :=
  StrictPseudofunctor.mk''
    { obj := fun C ↦ InvolutiveCat.of C.carrier
      map := fun F ↦ F.toInvolutiveFunctor
      map₂ := fun η ↦ η.toAchiralTrans
      map₂_id := fun _ ↦ InvolutiveFunctor.hom_ext rfl
      map₂_comp := fun _ _ ↦ InvolutiveFunctor.hom_ext rfl
      map_id := fun _ ↦ DaggerFunctor.toInvolutiveFunctor_id
      map_comp := fun F G ↦ DaggerFunctor.toInvolutiveFunctor_comp F G
      map₂_whisker_left := fun f g g' η ↦
        InvolutiveFunctor.hom_ext (NatTrans.ext (funext fun X ↦
          (Category.comp_id (η.toNatTrans.app (f.toFunctor.obj X))).symm.trans
            ((Category.id_comp _).symm.trans
              (InvolutiveFunctor.eq_eqToHom_sandwich_app
                (DaggerFunctor.toInvolutiveFunctor_comp f g)
                (DaggerFunctor.toInvolutiveFunctor_comp f g').symm X rfl rfl
                (η.toNatTrans.app (f.toFunctor.obj X))))))
      map₂_whisker_right := fun {_ _ _ f f'} η g ↦
        InvolutiveFunctor.hom_ext (NatTrans.ext (funext fun X ↦
          (Category.comp_id (g.toFunctor.map (η.toNatTrans.app X))).symm.trans
            ((Category.id_comp _).symm.trans
              (InvolutiveFunctor.eq_eqToHom_sandwich_app
                (DaggerFunctor.toInvolutiveFunctor_comp f g)
                (DaggerFunctor.toInvolutiveFunctor_comp f' g).symm X rfl rfl
                (g.toFunctor.map (η.toNatTrans.app X)))))) }

/-- Bijection between 2-cells `F ⟶ G` in `DaggerTwoCat` and achiral transformations
`F.toInvolutiveFunctor ⟶ G.toInvolutiveFunctor` in `InvolutiveCat`. -/
@[simps]
def homEquivInvolutive {C D : DaggerTwoCat.{v, u}} (F G : C ⟶ D) :
    (F ⟶ G) ≃ (F.toInvolutiveFunctor ⟶ G.toInvolutiveFunctor) where
  toFun η := η.toAchiralTrans
  invFun α := DaggerAchiralTrans.mk α.toNatTrans (achiralTrans_dagger_isometry α)
  left_inv _ := DaggerAchiralTrans.ext rfl
  right_inv _ := InvolutiveFunctor.hom_ext rfl

end DaggerTwoCat

end CategoryTheory
