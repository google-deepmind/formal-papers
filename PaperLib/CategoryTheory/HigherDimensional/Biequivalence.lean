/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.CategoryTheory.HigherDimensional.InternalEquivalence
public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.CategoryTheory.Bicategory.InducedBicategory

/-!
# Biequivalences, Whitehead's Criterion, and Separation Witnesses

This module establishes the equivalence-relation operations (`refl`, `symm`, `trans`) on
`TauCeti.Biequivalence`, proves Whitehead's theorem characterizing biequivalence pseudofunctors as
biessentially surjective local equivalences, and constructs `[Nontrivial]` separation witnesses for
each Whitehead condition.

## Main declarations

* `TauCeti.Biequivalence.refl`, `TauCeti.Biequivalence.symm`, `TauCeti.Biequivalence.trans`:
  reflexivity, symmetry, and transitivity of biequivalences.
* `TauCeti.Biequivalence.isBiessSurj_functor`,
  `TauCeti.Biequivalence.isLocalEquivalence_functor`,
  `CategoryTheory.Pseudofunctor.biequivalenceOfBiessSurjOfLocalEquivalence`,
  `CategoryTheory.Pseudofunctor.isBiequivalence_iff`,
  `CategoryTheory.Pseudofunctor.isBiequivalence_iff_locallyFull_locallyFaithful_locallyEssSurj`:
  Whitehead's criterion for bicategories.
* `CategoryTheory.Pseudofunctor.discreteFinInclusion`,
  `CategoryTheory.Pseudofunctor.abelianForget2Cells`,
  `CategoryTheory.Pseudofunctor.singleObjIntProj`,
  `CategoryTheory.Pseudofunctor.singleObjIntProjProd`,
  `CategoryTheory.Pseudofunctor.singleObjIntIncl`,
  `CategoryTheory.Pseudofunctor.singleObjIntInclProd`: concrete `[Nontrivial]` witnesses separating
  biessential surjectivity, local faithfulness, local fullness, and local essential surjectivity.

## Source correspondence

* —
  Part (1): `TauCeti.Biequivalence.refl`, `TauCeti.Biequivalence.symm`,
  `TauCeti.Biequivalence.trans`.
  Part (2): `TauCeti.Biequivalence.isBiessSurj_functor`,
  `TauCeti.Biequivalence.isLocalEquivalence_functor`,
  `CategoryTheory.Pseudofunctor.biequivalenceOfBiessSurjOfLocalEquivalence`,
  `CategoryTheory.Pseudofunctor.isBiequivalence_iff`.
  Part (3): `CategoryTheory.Pseudofunctor.discreteFinInclusion`,
  `CategoryTheory.Pseudofunctor.isBiequivalence_id_discreteFin2`,
  `CategoryTheory.Pseudofunctor.abelianForget2Cells`,
  `CategoryTheory.Pseudofunctor.singleObjIntProj`,
  `CategoryTheory.Pseudofunctor.singleObjIntProjProd`,
  `CategoryTheory.Pseudofunctor.singleObjIntIncl`,
  `CategoryTheory.Pseudofunctor.singleObjIntInclProd`.

## References

* Joaquim Reizi Higuchi, *The Strict 2-Category Structure of Distorted Monoidal Categories*,
  arXiv:2511.17544 (2025) (source licensed under CC BY 4.0).
-/

public section

universe w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

namespace TauCeti.Biequivalence

open _root_.CategoryTheory _root_.CategoryTheory.Bicategory _root_.CategoryTheory.Pseudofunctor
open scoped _root_.CategoryTheory.Pseudofunctor.StrongTrans

section EquivalenceRelation

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {C : Type u₂} [Bicategory.{w₂, v₂} C]
  {D : Type u₃} [Bicategory.{w₃, v₃} D]

/-- Reflexivity of biequivalences: the identity biequivalence on a bicategory `B`. -/
@[expose] noncomputable def refl (B : Type u₁) [Bicategory.{w₁, v₁} B] : Biequivalence B B where
  functor := _root_.CategoryTheory.Pseudofunctor.id B
  inverse := _root_.CategoryTheory.Pseudofunctor.id B
  unitEquiv := (idCompEquiv (_root_.CategoryTheory.Pseudofunctor.id B)).symm
  counitEquiv := idCompEquiv (_root_.CategoryTheory.Pseudofunctor.id B)

@[simp]
theorem refl_functor (B : Type u₁) [Bicategory.{w₁, v₁} B] :
    (Biequivalence.refl B).functor = _root_.CategoryTheory.Pseudofunctor.id B := rfl

@[simp]
theorem refl_inverse (B : Type u₁) [Bicategory.{w₁, v₁} B] :
    (Biequivalence.refl B).inverse = _root_.CategoryTheory.Pseudofunctor.id B := rfl

/-- Symmetry of biequivalences: exchange the forward and inverse pseudofunctors and reverse the
unit and counit equivalences. -/
@[expose] def symm (E : Biequivalence B C) : Biequivalence C B where
  functor := E.inverse
  inverse := E.functor
  unitEquiv := E.counitEquiv.symm
  counitEquiv := E.unitEquiv.symm

@[simp]
theorem symm_functor (E : Biequivalence B C) : E.symm.functor = E.inverse := rfl

@[simp]
theorem symm_inverse (E : Biequivalence B C) : E.symm.inverse = E.functor := rfl

/-- Transitivity of biequivalences: compose `E₁ : Biequivalence B C` and `E₂ : Biequivalence C D`
to a biequivalence between `B` and `D` with forward pseudofunctor `E₁.functor.comp E₂.functor`
and inverse pseudofunctor `E₂.inverse.comp E₁.inverse`. -/
@[expose] noncomputable def trans (E₁ : Biequivalence B C) (E₂ : Biequivalence C D) :
    Biequivalence B D where
  functor := E₁.functor.comp E₂.functor
  inverse := E₂.inverse.comp E₁.inverse
  unitEquiv :=
    E₁.unitEquiv.trans
      ((E₁.functor.whiskerLeftEquiv (idCompEquiv E₁.inverse).symm).trans
        ((E₁.functor.whiskerLeftEquiv (whiskerRightEquiv E₂.unitEquiv E₁.inverse)).trans
          ((E₁.functor.whiskerLeftEquiv
              (compAssocEquiv E₂.functor E₂.inverse E₁.inverse)).trans
            (compAssocEquiv E₁.functor E₂.functor (E₂.inverse.comp E₁.inverse)).symm)))
  counitEquiv :=
    (compAssocEquiv E₂.inverse E₁.inverse (E₁.functor.comp E₂.functor)).trans
      ((E₂.inverse.whiskerLeftEquiv
          (compAssocEquiv E₁.inverse E₁.functor E₂.functor).symm).trans
        ((E₂.inverse.whiskerLeftEquiv (whiskerRightEquiv E₁.counitEquiv E₂.functor)).trans
          ((E₂.inverse.whiskerLeftEquiv (idCompEquiv E₂.functor)).trans E₂.counitEquiv)))

@[simp]
theorem trans_functor (E₁ : Biequivalence B C) (E₂ : Biequivalence C D) :
    (E₁.trans E₂).functor = E₁.functor.comp E₂.functor := rfl

@[simp]
theorem trans_inverse (E₁ : Biequivalence B C) (E₂ : Biequivalence C D) :
    (E₁.trans E₂).inverse = E₂.inverse.comp E₁.inverse := rfl

/-- The forward pseudofunctor of any biequivalence satisfies `IsBiequivalence`. -/
instance isBiequivalence_functor (E : Biequivalence B C) : E.functor.IsBiequivalence :=
  ⟨⟨E, rfl⟩⟩

/-- The inverse pseudofunctor of any biequivalence satisfies `IsBiequivalence`. -/
instance isBiequivalence_inverse (E : Biequivalence B C) : E.inverse.IsBiequivalence :=
  E.symm.isBiequivalence_functor

end EquivalenceRelation

section WhiteheadNecessity

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {C : Type u₂} [Bicategory.{w₂, v₂} C]

/-- Necessity of biessential surjectivity in Whitehead's criterion: the forward pseudofunctor of
every biequivalence is biessentially surjective. -/
theorem isBiessSurj_functor (E : Biequivalence B C) : E.functor.IsBiessSurj :=
  ⟨fun c ↦
    ⟨E.inverse.obj c,
      ⟨(TauCeti.CategoryTheory.Pseudofunctor.eval C c).mapEquivalence E.counitEquiv⟩⟩⟩

private def compMapFunctorIso (E : Biequivalence B C) (a b : B) :
    Bicategory.postcomp a (E.unitEquiv.hom.app b) ≅
      (E.functor.mapFunctor a b ⋙ E.inverse.mapFunctor (E.functor.obj a) (E.functor.obj b)) ⋙
        Bicategory.precomp (E.inverse.obj (E.functor.obj b)) (E.unitEquiv.hom.app a) :=
  NatIso.ofComponents
    (fun f ↦ E.unitEquiv.hom.naturality f)
    (fun θ ↦ E.unitEquiv.hom.naturality_naturality θ)

private theorem isEquivalence_comp_mapFunctor (E : Biequivalence B C) (a b : B) :
    (E.functor.mapFunctor a b ⋙
      E.inverse.mapFunctor (E.functor.obj a) (E.functor.obj b)).IsEquivalence := by
  let ea := (TauCeti.CategoryTheory.Pseudofunctor.eval B a).mapEquivalence E.unitEquiv
  let eb := (TauCeti.CategoryTheory.Pseudofunctor.eval B b).mapEquivalence E.unitEquiv
  have hpost : (Bicategory.postcomp a (E.unitEquiv.hom.app b)).IsEquivalence := by
    change (Bicategory.postcomp a eb.hom).IsEquivalence
    exact (Bicategory.postcompEquivalence a eb).isEquivalence_functor
  have hpre : (Bicategory.precomp (E.inverse.obj (E.functor.obj b))
      (E.unitEquiv.hom.app a)).IsEquivalence := by
    change (Bicategory.precomp (E.inverse.obj (E.functor.obj b)) ea.hom).IsEquivalence
    exact (Bicategory.precompEquivalence (E.inverse.obj (E.functor.obj b)) ea).isEquivalence_functor
  have hcomp : ((E.functor.mapFunctor a b ⋙
      E.inverse.mapFunctor (E.functor.obj a) (E.functor.obj b)) ⋙
      Bicategory.precomp (E.inverse.obj (E.functor.obj b))
        (E.unitEquiv.hom.app a)).IsEquivalence :=
    @Functor.isEquivalence_of_iso _ _ _ _ _ _ (compMapFunctorIso E a b) hpost
  exact @Functor.isEquivalence_of_comp_right _ _ _ _ _ _
    (E.functor.mapFunctor a b ⋙ E.inverse.mapFunctor (E.functor.obj a) (E.functor.obj b))
    (Bicategory.precomp (E.inverse.obj (E.functor.obj b)) (E.unitEquiv.hom.app a)) hpre hcomp

private theorem isLocallyFaithful_functor_aux (E : Biequivalence B C) :
    E.functor.IsLocallyFaithful :=
  ⟨fun a b ↦
    have : (E.functor.mapFunctor a b ⋙
        E.inverse.mapFunctor (E.functor.obj a) (E.functor.obj b)).IsEquivalence :=
      isEquivalence_comp_mapFunctor E a b
    Functor.Faithful.of_comp (E.functor.mapFunctor a b)
      (E.inverse.mapFunctor (E.functor.obj a) (E.functor.obj b))⟩

private theorem isLocallyFull_functor_aux (E : Biequivalence B C) :
    E.functor.IsLocallyFull :=
  ⟨fun a b ↦
    have : (E.functor.mapFunctor a b ⋙
        E.inverse.mapFunctor (E.functor.obj a) (E.functor.obj b)).IsEquivalence :=
      isEquivalence_comp_mapFunctor E a b
    have : E.inverse.IsLocallyFaithful := isLocallyFaithful_functor_aux E.symm
    Functor.Full.of_comp_faithful (E.functor.mapFunctor a b)
      (E.inverse.mapFunctor (E.functor.obj a) (E.functor.obj b))⟩

/-- Necessity of local equivalence in Whitehead's criterion: the forward pseudofunctor of every
biequivalence is a local equivalence. -/
theorem isLocalEquivalence_functor (E : Biequivalence B C) : E.functor.IsLocalEquivalence := by
  have : E.functor.IsLocallyFaithful := isLocallyFaithful_functor_aux E
  have : E.functor.IsLocallyFull := isLocallyFull_functor_aux E
  have : E.inverse.IsLocallyFaithful := isLocallyFaithful_functor_aux E.symm
  have : E.inverse.IsLocallyFull := isLocallyFull_functor_aux E.symm
  have : E.functor.IsLocallyEssSurj :=
    ⟨fun a b ↦ ⟨fun h ↦ by
      have : (E.functor.mapFunctor a b ⋙
          E.inverse.mapFunctor (E.functor.obj a) (E.functor.obj b)).IsEquivalence :=
        isEquivalence_comp_mapFunctor E a b
      let G := E.inverse.mapFunctor (E.functor.obj a) (E.functor.obj b)
      let FG := E.functor.mapFunctor a b ⋙ G
      exact ⟨FG.objPreimage (G.obj h), ⟨G.preimageIso (FG.objObjPreimageIso (G.obj h))⟩⟩⟩⟩
  exact .of_locallyFull_of_locallyFaithful_of_locallyEssSurj E.functor

end WhiteheadNecessity

end TauCeti.Biequivalence

namespace CategoryTheory.Pseudofunctor

open Bicategory
open scoped Pseudofunctor.StrongTrans

section LiftStrongTrans

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {C : Type u₂} [Bicategory.{w₂, v₂} C]
  {D : Type u₃} [Bicategory.{w₃, v₃} D]

private noncomputable def liftMapIso (F : B ⥤ᵖ C) [F.IsLocalEquivalence] {a b : B} {f g : a ⟶ b}
    (α : F.map f ≅ F.map g) : f ≅ g :=
  (F.mapFunctor a b).preimageIso α

@[simp]
private theorem map₂_liftMapIso_hom (F : B ⥤ᵖ C) [F.IsLocalEquivalence] {a b : B} {f g : a ⟶ b}
    (α : F.map f ≅ F.map g) : F.map₂ (F.liftMapIso α).hom = α.hom :=
  (F.mapFunctor a b).map_preimage α.hom

@[simp]
private theorem map₂_liftMapIso_inv (F : B ⥤ᵖ C) [F.IsLocalEquivalence] {a b : B} {f g : a ⟶ b}
    (α : F.map f ≅ F.map g) : F.map₂ (F.liftMapIso α).inv = α.inv :=
  (F.mapFunctor a b).map_preimage α.inv

private theorem map₂_injective (F : B ⥤ᵖ C) [F.IsLocalEquivalence] {a b : B} {f g : a ⟶ b}
    {α β : f ⟶ g} (h : F.map₂ α = F.map₂ β) : α = β :=
  (F.mapFunctor a b).map_injective h

private def liftStrongTransNatTarget
    (F : B ⥤ᵖ C) {P Q : D ⥤ᵖ B}
    (app : ∀ a, P.obj a ⟶ Q.obj a)
    (θapp : ∀ a, F.obj (P.obj a) ⟶ F.obj (Q.obj a))
    (appIso : ∀ a, F.map (app a) ≅ θapp a)
    (θnat : ∀ {a b} (f : a ⟶ b), F.map (P.map f) ≫ θapp b ≅ θapp a ≫ F.map (Q.map f))
    {a b : D} (f : a ⟶ b) :
    F.map (P.map f ≫ app b) ≅ F.map (app a ≫ Q.map f) :=
  F.mapComp (P.map f) (app b) ≪≫
    whiskerLeftIso (F.map (P.map f)) (appIso b) ≪≫
    θnat f ≪≫
    whiskerRightIso (appIso a).symm (F.map (Q.map f)) ≪≫
    (F.mapComp (app a) (Q.map f)).symm

private theorem liftStrongTrans_naturality_naturality
    (F : B ⥤ᵖ C) {P Q : D ⥤ᵖ B}
    (app : ∀ a, P.obj a ⟶ Q.obj a)
    (θapp : ∀ a, F.obj (P.obj a) ⟶ F.obj (Q.obj a))
    (appIso : ∀ a, F.map (app a) ≅ θapp a)
    (θnat : ∀ {a b} (f : a ⟶ b), F.map (P.map f) ≫ θapp b ≅ θapp a ≫ F.map (Q.map f))
    {a b : D} {f g : a ⟶ b} (γ : f ⟶ g)
    (hθ : F.map₂ (P.map₂ γ) ▷ θapp b ≫ (θnat g).hom =
      (θnat f).hom ≫ θapp a ◁ F.map₂ (Q.map₂ γ)) :
    F.map₂ (P.map₂ γ ▷ app b) ≫ (liftStrongTransNatTarget F app θapp appIso θnat g).hom =
      (liftStrongTransNatTarget F app θapp appIso θnat f).hom ≫ F.map₂ (app a ◁ Q.map₂ γ) := by
  simp only [liftStrongTransNatTarget, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, F.map₂_whisker_right, F.map₂_whisker_left, Category.assoc,
    Iso.inv_hom_id_assoc]
  rw [← whisker_exchange_assoc, reassoc_of% hθ, whisker_exchange_assoc]

private theorem liftStrongTrans_naturality_id
    (F : B ⥤ᵖ C) {P Q : D ⥤ᵖ B}
    (app : ∀ a, P.obj a ⟶ Q.obj a)
    (θapp : ∀ a, F.obj (P.obj a) ⟶ F.obj (Q.obj a))
    (appIso : ∀ a, F.map (app a) ≅ θapp a)
    (θnat : ∀ {a b} (f : a ⟶ b), F.map (P.map f) ≫ θapp b ≅ θapp a ≫ F.map (Q.map f))
    (a : D)
    (hθ : (θnat (𝟙 a)).hom ≫ θapp a ◁ (F.map₂ (Q.mapId a).hom ≫ (F.mapId (Q.obj a)).hom) =
      (F.map₂ (P.mapId a).hom ≫ (F.mapId (P.obj a)).hom) ▷ θapp a ≫
        (λ_ (θapp a)).hom ≫ (ρ_ (θapp a)).inv) :
    (liftStrongTransNatTarget F app θapp appIso θnat (𝟙 a)).hom ≫
        F.map₂ (app a ◁ (Q.mapId a).hom) =
      F.map₂ ((P.mapId a).hom ▷ app a) ≫
        F.map₂ (λ_ (app a)).hom ≫ F.map₂ (ρ_ (app a)).inv := by
  rw [← cancel_mono (F.map₂ (ρ_ (app a)).hom)]
  simp only [Category.assoc, ← PrelaxFunctor.map₂_comp, Iso.inv_hom_id]
  simp only [PrelaxFunctor.map₂_comp, Category.comp_id,
    liftStrongTransNatTarget, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    F.map₂_whisker_left, F.map₂_whisker_right, F.map₂_left_unitor, F.map₂_right_unitor,
    Category.assoc, Iso.inv_hom_id_assoc]
  rw [← whiskerLeft_comp_assoc (F.map (app a)), ← whisker_exchange_assoc (appIso a).inv,
    reassoc_of% hθ]
  simp only [comp_whiskerRight, Category.assoc]
  rw [whisker_exchange_assoc, whisker_exchange_assoc, leftUnitor_naturality_assoc,
    ← rightUnitor_inv_naturality_assoc]
  simp

private theorem liftStrongTrans_naturality_comp
    (F : B ⥤ᵖ C) {P Q : D ⥤ᵖ B}
    (app : ∀ a, P.obj a ⟶ Q.obj a)
    (θapp : ∀ a, F.obj (P.obj a) ⟶ F.obj (Q.obj a))
    (appIso : ∀ a, F.map (app a) ≅ θapp a)
    (θnat : ∀ {a b} (f : a ⟶ b), F.map (P.map f) ≫ θapp b ≅ θapp a ≫ F.map (Q.map f))
    {a b c : D} (f : a ⟶ b) (g : b ⟶ c)
    (hθ : (θnat (f ≫ g)).hom ≫
        θapp a ◁ (F.map₂ (Q.mapComp f g).hom ≫ (F.mapComp (Q.map f) (Q.map g)).hom) =
      (F.map₂ (P.mapComp f g).hom ≫ (F.mapComp (P.map f) (P.map g)).hom) ▷ θapp c ≫
        (α_ (F.map (P.map f)) (F.map (P.map g)) (θapp c)).hom ≫
        F.map (P.map f) ◁ (θnat g).hom ≫
        (α_ (F.map (P.map f)) (θapp b) (F.map (Q.map g))).inv ≫
        (θnat f).hom ▷ F.map (Q.map g) ≫
        (α_ (θapp a) (F.map (Q.map f)) (F.map (Q.map g))).hom) :
    (liftStrongTransNatTarget F app θapp appIso θnat (f ≫ g)).hom ≫
        F.map₂ (app a ◁ (Q.mapComp f g).hom) =
      F.map₂ ((P.mapComp f g).hom ▷ app c) ≫
        F.map₂ (α_ (P.map f) (P.map g) (app c)).hom ≫
        (F.mapComp (P.map f) (P.map g ≫ app c)).hom ≫
        F.map (P.map f) ◁ (liftStrongTransNatTarget F app θapp appIso θnat g).hom ≫
        (F.mapComp (P.map f) (app b ≫ Q.map g)).inv ≫
        F.map₂ (α_ (P.map f) (app b) (Q.map g)).inv ≫
        (F.mapComp (P.map f ≫ app b) (Q.map g)).hom ≫
        (liftStrongTransNatTarget F app θapp appIso θnat f).hom ▷ F.map (Q.map g) ≫
        (F.mapComp (app a ≫ Q.map f) (Q.map g)).inv ≫
        F.map₂ (α_ (app a) (Q.map f) (Q.map g)).hom := by
  have hassoc_inv : F.map₂ (α_ (P.map f) (app b) (Q.map g)).inv =
      (F.mapComp (P.map f) (app b ≫ Q.map g)).hom ≫
      F.map (P.map f) ◁ (F.mapComp (app b) (Q.map g)).hom ≫
      (α_ (F.map (P.map f)) (F.map (app b)) (F.map (Q.map g))).inv ≫
      (F.mapComp (P.map f) (app b)).inv ▷ F.map (Q.map g) ≫
      (F.mapComp (P.map f ≫ app b) (Q.map g)).inv := by
    rw [← cancel_epi (F.map₂ (α_ (P.map f) (app b) (Q.map g)).hom),
      PrelaxFunctor.map₂_hom_inv, F.map₂_associator]
    simp
  simp only [liftStrongTransNatTarget, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, F.map₂_whisker_left, F.map₂_whisker_right, F.map₂_associator, hassoc_inv,
    whiskerLeft_comp, comp_whiskerRight, Category.assoc, Iso.inv_hom_id_assoc,
    whiskerLeft_inv_hom_assoc, inv_hom_whiskerRight_assoc]
  rw [← cancel_mono ((F.mapComp (app a) (Q.map f ≫ Q.map g)).hom)]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [← whisker_exchange (appIso a).inv (F.map₂ (Q.mapComp f g).hom),
    ← cancel_mono (F.map (app a) ◁ (F.mapComp (Q.map f) (Q.map g)).hom)]
  simp only [Category.assoc, whiskerLeft_inv_hom, Category.comp_id]
  rw [← whisker_exchange (appIso a).inv (F.mapComp (Q.map f) (Q.map g)).hom,
    ← whiskerLeft_comp_assoc (θapp a), reassoc_of% hθ]
  simp only [comp_whiskerRight, Category.assoc]
  rw [whisker_exchange_assoc, whisker_exchange_assoc,
    associator_naturality_right_assoc, associator_naturality_left,
    associator_inv_naturality_middle_assoc]
  simp

private noncomputable def liftStrongTrans (F : B ⥤ᵖ C) [F.IsLocalEquivalence]
    {P Q : D ⥤ᵖ B} (θ : P.comp F ⟶ Q.comp F) : P ⟶ Q :=
  let app : ∀ a, P.obj a ⟶ Q.obj a := fun a ↦
    (F.mapFunctor (P.obj a) (Q.obj a)).objPreimage (θ.app a)
  let appIso : ∀ a, F.map (app a) ≅ θ.app a := fun a ↦
    (F.mapFunctor (P.obj a) (Q.obj a)).objObjPreimageIso (θ.app a)
  { app := app
    naturality {a b} f :=
      F.liftMapIso (liftStrongTransNatTarget F app θ.app appIso θ.naturality f)
    naturality_naturality {a b f g} γ := by
      apply F.map₂_injective
      simp only [PrelaxFunctor.map₂_comp, F.map₂_liftMapIso_hom]
      exact liftStrongTrans_naturality_naturality F app θ.app appIso θ.naturality γ
        (θ.naturality_naturality γ)
    naturality_id a := by
      apply F.map₂_injective
      simp only [PrelaxFunctor.map₂_comp, F.map₂_liftMapIso_hom]
      exact liftStrongTrans_naturality_id F app θ.app appIso θ.naturality a (θ.naturality_id a)
    naturality_comp {a b c} f g := by
      apply F.map₂_injective
      simp only [PrelaxFunctor.map₂_comp, F.map₂_whisker_left, F.map₂_whisker_right,
        F.map₂_liftMapIso_hom, Category.assoc]
      simpa only [F.map₂_whisker_left, F.map₂_whisker_right, Category.assoc] using
        liftStrongTrans_naturality_comp F app θ.app appIso θ.naturality f g
          (θ.naturality_comp f g) }

private noncomputable def liftStrongTransAppIso (F : B ⥤ᵖ C) [F.IsLocalEquivalence]
    {P Q : D ⥤ᵖ B} (θ : P.comp F ⟶ Q.comp F) (a : D) :
    F.map ((F.liftStrongTrans θ).app a) ≅ θ.app a :=
  (F.mapFunctor (P.obj a) (Q.obj a)).objObjPreimageIso (θ.app a)

private noncomputable def liftStrongEquiv (F : B ⥤ᵖ C) [F.IsLocalEquivalence]
    {P Q : D ⥤ᵖ B} (e : P.comp F ≌ Q.comp F) : P ≌ Q := by
  let η : P ⟶ Q := F.liftStrongTrans e.hom
  have hη : ∀ a : D, Bicategory.IsEquivalence (η.app a) := fun a ↦ by
    have : Bicategory.IsEquivalence (F.map (η.app a)) :=
      (isEquivalence_congr (F.liftStrongTransAppIso e.hom a)).mpr
        (StrongTrans.isEquivalence_equiv_hom_app e a)
    exact F.isEquivalence_of_map (η.app a)
  exact StrongTrans.equivOfApp η
    (fun a ↦ @Bicategory.IsEquivalence.asEquivalence _ _ _ _ (η.app a) (hη a)) (fun _ ↦ rfl)

end LiftStrongTrans

section WhiteheadSufficiency

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {C : Type u₂} [Bicategory.{w₂, v₂} C]

private noncomputable def biessSurjObj (F : B ⥤ᵖ C) [F.IsBiessSurj] (c : C) : B :=
  (IsBiessSurj.exists_equivalence (F := F) c).choose

private noncomputable def biessSurjEquiv (F : B ⥤ᵖ C) [F.IsBiessSurj] (c : C) :
    F.obj (F.biessSurjObj c) ≌ c :=
  (IsBiessSurj.exists_equivalence (F := F) c).choose_spec.some

private noncomputable def whiteheadHomEquiv (F : B ⥤ᵖ C) [F.IsBiessSurj] [F.IsLocalEquivalence]
    (c d : C) : (F.biessSurjObj c ⟶ F.biessSurjObj d) ≌ (c ⟶ d) :=
  (F.mapFunctor (F.biessSurjObj c) (F.biessSurjObj d)).asEquivalence.trans
    ((Bicategory.postcompEquivalence _ (F.biessSurjEquiv d)).trans
      (Bicategory.precompEquivalence _ (F.biessSurjEquiv c).symm))

private noncomputable def whiteheadInvHomFunctor (F : B ⥤ᵖ C) [F.IsBiessSurj]
    [F.IsLocalEquivalence] (c d : C) :
    (c ⟶ d) ⥤ (F.biessSurjObj c ⟶ F.biessSurjObj d) :=
  (F.whiteheadHomEquiv c d).inverse

private noncomputable def whiteheadPhiCounit (F : B ⥤ᵖ C) [F.IsBiessSurj] [F.IsLocalEquivalence]
    {c d : C} (h : c ⟶ d) :
    (F.biessSurjEquiv c).inv ≫
        (F.map ((F.whiteheadInvHomFunctor c d).obj h) ≫ (F.biessSurjEquiv d).hom) ≅ h :=
  (F.whiteheadHomEquiv c d).counitIso.app h

private noncomputable def whiteheadCounitNat (F : B ⥤ᵖ C) [F.IsBiessSurj] [F.IsLocalEquivalence]
    {c d : C} (h : c ⟶ d) :
    F.map ((F.whiteheadInvHomFunctor c d).obj h) ≫ (F.biessSurjEquiv d).hom ≅
      (F.biessSurjEquiv c).hom ≫ h :=
  (λ_ _).symm ≪≫
    whiskerRightIso (F.biessSurjEquiv c).unit _ ≪≫
    α_ (F.biessSurjEquiv c).hom (F.biessSurjEquiv c).inv _ ≪≫
    whiskerLeftIso (F.biessSurjEquiv c).hom (F.whiteheadPhiCounit h)

private theorem whiteheadCounitNat_naturality (F : B ⥤ᵖ C) [F.IsBiessSurj] [F.IsLocalEquivalence]
    {c d : C} {h₁ h₂ : c ⟶ d} (θ : h₁ ⟶ h₂) :
    F.map₂ ((F.whiteheadInvHomFunctor c d).map θ) ▷ (F.biessSurjEquiv d).hom ≫
        (F.whiteheadCounitNat h₂).hom =
      (F.whiteheadCounitNat h₁).hom ≫ (F.biessSurjEquiv c).hom ◁ θ := by
  have hnat :
      (F.biessSurjEquiv c).inv ◁
          (F.map₂ ((F.whiteheadInvHomFunctor c d).map θ) ▷ (F.biessSurjEquiv d).hom) ≫
        (F.whiteheadPhiCounit h₂).hom =
      (F.whiteheadPhiCounit h₁).hom ≫ θ :=
    (F.whiteheadHomEquiv c d).counitIso.hom.naturality θ
  simp only [whiteheadCounitNat, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
    whiskerLeftIso_hom, Category.assoc]
  rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc,
    associator_naturality_right_assoc, ← whiskerLeft_comp, hnat, whiskerLeft_comp]

private theorem map₂_whiskerRight_cancel (F : B ⥤ᵖ C) [F.IsBiessSurj] [F.IsLocalEquivalence]
    {a : B} {d : C} {f g : a ⟶ F.biessSurjObj d} {α β : f ⟶ g}
    (h : F.map₂ α ▷ (F.biessSurjEquiv d).hom = F.map₂ β ▷ (F.biessSurjEquiv d).hom) :
    α = β :=
  F.map₂_injective ((Bicategory.postcompEquivalence _ (F.biessSurjEquiv d)).functor.map_injective h)

private noncomputable def liftPostcompIso (F : B ⥤ᵖ C) [F.IsBiessSurj] {x d : C}
    {u v : x ⟶ F.obj (F.biessSurjObj d)}
    (α : u ≫ (F.biessSurjEquiv d).hom ≅ v ≫ (F.biessSurjEquiv d).hom) : u ≅ v :=
  (Bicategory.postcomp x (F.biessSurjEquiv d).hom).preimageIso α

@[simp]
private theorem liftPostcompIso_hom_whiskerRight (F : B ⥤ᵖ C) [F.IsBiessSurj] {x d : C}
    {u v : x ⟶ F.obj (F.biessSurjObj d)}
    (α : u ≫ (F.biessSurjEquiv d).hom ≅ v ≫ (F.biessSurjEquiv d).hom) :
    (F.liftPostcompIso α).hom ▷ (F.biessSurjEquiv d).hom = α.hom :=
  (Bicategory.postcomp x (F.biessSurjEquiv d).hom).map_preimage α.hom

@[simp]
private theorem liftPostcompIso_inv_whiskerRight (F : B ⥤ᵖ C) [F.IsBiessSurj] {x d : C}
    {u v : x ⟶ F.obj (F.biessSurjObj d)}
    (α : u ≫ (F.biessSurjEquiv d).hom ≅ v ≫ (F.biessSurjEquiv d).hom) :
    (F.liftPostcompIso α).inv ▷ (F.biessSurjEquiv d).hom = α.inv :=
  (Bicategory.postcomp x (F.biessSurjEquiv d).hom).map_preimage α.inv

private noncomputable def whiteheadInvMapIdPostcomp (F : B ⥤ᵖ C) [F.IsBiessSurj]
    [F.IsLocalEquivalence] (c : C) :
    F.map ((F.whiteheadInvHomFunctor c c).obj (𝟙 c)) ≫ (F.biessSurjEquiv c).hom ≅
      F.map (𝟙 (F.biessSurjObj c)) ≫ (F.biessSurjEquiv c).hom :=
  F.whiteheadCounitNat (𝟙 c) ≪≫
    ρ_ (F.biessSurjEquiv c).hom ≪≫
    (λ_ (F.biessSurjEquiv c).hom).symm ≪≫
    whiskerRightIso (F.mapId (F.biessSurjObj c)).symm (F.biessSurjEquiv c).hom

private noncomputable def whiteheadInvMapCompPostcomp (F : B ⥤ᵖ C) [F.IsBiessSurj]
    [F.IsLocalEquivalence] {c d z : C} (h : c ⟶ d) (k : d ⟶ z) :
    F.map ((F.whiteheadInvHomFunctor c z).obj (h ≫ k)) ≫ (F.biessSurjEquiv z).hom ≅
      F.map ((F.whiteheadInvHomFunctor c d).obj h ≫ (F.whiteheadInvHomFunctor d z).obj k) ≫
        (F.biessSurjEquiv z).hom :=
  F.whiteheadCounitNat (h ≫ k) ≪≫
    (α_ (F.biessSurjEquiv c).hom h k).symm ≪≫
    whiskerRightIso (F.whiteheadCounitNat h).symm k ≪≫
    α_ (F.map ((F.whiteheadInvHomFunctor c d).obj h)) (F.biessSurjEquiv d).hom k ≪≫
    whiskerLeftIso (F.map ((F.whiteheadInvHomFunctor c d).obj h)) (F.whiteheadCounitNat k).symm ≪≫
    (α_ (F.map ((F.whiteheadInvHomFunctor c d).obj h))
      (F.map ((F.whiteheadInvHomFunctor d z).obj k)) (F.biessSurjEquiv z).hom).symm ≪≫
    whiskerRightIso
      (F.mapComp ((F.whiteheadInvHomFunctor c d).obj h)
        ((F.whiteheadInvHomFunctor d z).obj k)).symm
      (F.biessSurjEquiv z).hom

@[reassoc]
private theorem whiskerRight_whiteheadCounitNat (F : B ⥤ᵖ C) [F.IsBiessSurj] [F.IsLocalEquivalence]
    {x d z : C} {u v : x ⟶ F.obj (F.biessSurjObj d)} (β : u ⟶ v) (k : d ⟶ z) :
    u ◁ (F.whiteheadCounitNat k).inv ≫
        (α_ u (F.map ((F.whiteheadInvHomFunctor d z).obj k)) (F.biessSurjEquiv z).hom).inv ≫
        β ▷ F.map ((F.whiteheadInvHomFunctor d z).obj k) ▷ (F.biessSurjEquiv z).hom =
      (α_ u (F.biessSurjEquiv d).hom k).inv ≫
        (β ▷ (F.biessSurjEquiv d).hom) ▷ k ≫
        (α_ v (F.biessSurjEquiv d).hom k).hom ≫
        v ◁ (F.whiteheadCounitNat k).inv ≫
        (α_ v (F.map ((F.whiteheadInvHomFunctor d z).obj k)) (F.biessSurjEquiv z).hom).inv := by
  rw [associator_naturality_left_assoc, ← associator_inv_naturality_left,
    ← whisker_exchange_assoc]
  simp

@[implicit_reducible]
private noncomputable def whiteheadInv (F : B ⥤ᵖ C) [F.IsBiessSurj] [F.IsLocalEquivalence] :
    C ⥤ᵖ B where
  obj c := F.biessSurjObj c
  map {c d} h := (F.whiteheadInvHomFunctor c d).obj h
  map₂ {c d h₁ h₂} θ := (F.whiteheadInvHomFunctor c d).map θ
  map₂_id {c d} h := (F.whiteheadInvHomFunctor c d).map_id h
  map₂_comp {c d h₁ h₂ h₃} θ φ := (F.whiteheadInvHomFunctor c d).map_comp θ φ
  mapId c := F.liftMapIso (F.liftPostcompIso (F.whiteheadInvMapIdPostcomp c))
  mapComp {c d z} h k := F.liftMapIso (F.liftPostcompIso (F.whiteheadInvMapCompPostcomp h k))
  map₂_whisker_left {c d z} h {k₁ k₂} θ := by
    apply F.map₂_whiskerRight_cancel
    simp only [PrelaxFunctor.map₂_comp, F.map₂_whisker_left, comp_whiskerRight, Category.assoc,
      F.map₂_liftMapIso_hom, F.map₂_liftMapIso_inv, F.liftPostcompIso_hom_whiskerRight,
      F.liftPostcompIso_inv_whiskerRight]
    have hnat1 := F.whiteheadCounitNat_naturality (h ◁ θ)
    have hnat2 : (F.whiteheadCounitNat k₁).inv ≫
        F.map₂ ((F.whiteheadInvHomFunctor d z).map θ) ▷ (F.biessSurjEquiv z).hom =
        (F.biessSurjEquiv d).hom ◁ θ ≫ (F.whiteheadCounitNat k₂).inv := by
      rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
      exact F.whiteheadCounitNat_naturality θ
    simp only [whiteheadInvMapCompPostcomp, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
      Iso.symm_inv, whiskerRightIso_hom, whiskerRightIso_inv, whiskerLeftIso_hom,
      whiskerLeftIso_inv, Category.assoc]
    rw [← cancel_mono (F.whiteheadCounitNat (h ≫ k₂)).hom]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, hnat1,
      inv_hom_whiskerRight_assoc, whisker_assoc, Iso.inv_hom_id_assoc]
    rw [← whiskerLeft_comp_assoc, hnat2, whiskerLeft_comp]
    simp only [Category.assoc, whiskerLeft_inv_hom_assoc]
    rw [associator_inv_naturality_right_assoc, Iso.hom_inv_id_assoc, whisker_exchange_assoc]
    simp
  map₂_whisker_right {c d z} {h₁ h₂} θ k := by
    apply F.map₂_whiskerRight_cancel
    simp only [PrelaxFunctor.map₂_comp, F.map₂_whisker_right, comp_whiskerRight, Category.assoc,
      F.map₂_liftMapIso_hom, F.map₂_liftMapIso_inv, F.liftPostcompIso_hom_whiskerRight,
      F.liftPostcompIso_inv_whiskerRight]
    have hnat1 := F.whiteheadCounitNat_naturality (θ ▷ k)
    have hnat2 : (F.whiteheadCounitNat h₁).inv ≫
        F.map₂ ((F.whiteheadInvHomFunctor c d).map θ) ▷ (F.biessSurjEquiv d).hom =
        (F.biessSurjEquiv c).hom ◁ θ ≫ (F.whiteheadCounitNat h₂).inv := by
      rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
      exact F.whiteheadCounitNat_naturality θ
    simp only [whiteheadInvMapCompPostcomp, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
      Iso.symm_inv, whiskerRightIso_hom, whiskerRightIso_inv, whiskerLeftIso_hom,
      whiskerLeftIso_inv, Category.assoc]
    rw [← cancel_mono (F.whiteheadCounitNat (h₂ ≫ k)).hom]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, hnat1,
      inv_hom_whiskerRight_assoc]
    rw [F.whiskerRight_whiteheadCounitNat_assoc]
    simp only [Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, whiskerLeft_inv_hom_assoc]
    rw [← comp_whiskerRight_assoc, hnat2, comp_whiskerRight]
    simp
  map₂_associator {c d z w} f g h := by
    apply F.map₂_whiskerRight_cancel
    simp only [PrelaxFunctor.map₂_comp, F.map₂_whisker_right, F.map₂_whisker_left,
      F.map₂_associator, comp_whiskerRight, Category.assoc, F.map₂_liftMapIso_hom,
      F.map₂_liftMapIso_inv, F.liftPostcompIso_hom_whiskerRight,
      F.liftPostcompIso_inv_whiskerRight]
    have hnat := F.whiteheadCounitNat_naturality (α_ f g h).hom
    simp only [whiteheadInvMapCompPostcomp, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
      Iso.symm_inv, whiskerRightIso_hom, whiskerRightIso_inv, whiskerLeftIso_hom,
      whiskerLeftIso_inv, Category.assoc]
    rw [← cancel_mono (F.whiteheadCounitNat (f ≫ g ≫ h)).hom]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, hnat,
      inv_hom_whiskerRight_assoc, whisker_assoc, Iso.inv_hom_id_assoc,
      F.liftPostcompIso_inv_whiskerRight]
    rw [F.whiskerRight_whiteheadCounitNat_assoc, F.liftPostcompIso_hom_whiskerRight]
    simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerRightIso_hom,
      whiskerRightIso_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, comp_whiskerRight,
      whiskerLeft_comp, Category.assoc, Iso.hom_inv_id_assoc, inv_hom_whiskerRight_assoc,
      whiskerLeft_inv_hom_assoc]
    rw [F.whiskerRight_whiteheadCounitNat_assoc]
    simp only [Iso.hom_inv_id_assoc, inv_hom_whiskerRight_whiskerRight_assoc,
      whiskerLeft_inv_hom_whiskerRight_assoc]
    let gf := F.map ((F.whiteheadInvHomFunctor c d).obj f)
    let gg := F.map ((F.whiteheadInvHomFunctor d z).obj g)
    let gh := F.map ((F.whiteheadInvHomFunctor z w).obj h)
    let ec := (F.biessSurjEquiv c).hom
    let ed := (F.biessSurjEquiv d).hom
    let ez := (F.biessSurjEquiv z).hom
    let ew := (F.biessSurjEquiv w).hom
    have h1 : (gf ≫ gg) ◁ (F.whiteheadCounitNat h).inv ≫
        (α_ (gf ≫ gg) gh ew).inv ≫ (α_ gf gg gh).hom ▷ ew ≫
        (α_ gf (gg ≫ gh) ew).hom ≫ gf ◁ (α_ gg gh ew).hom ≫
        gf ◁ gg ◁ (F.whiteheadCounitNat h).hom = (α_ gf gg (ez ≫ h)).hom := by
      have p1 : (α_ (gf ≫ gg) gh ew).inv ≫ (α_ gf gg gh).hom ▷ ew ≫
          (α_ gf (gg ≫ gh) ew).hom ≫ gf ◁ (α_ gg gh ew).hom =
          (α_ gf gg (gh ≫ ew)).hom := by bicategory
      rw [reassoc_of% p1, ← associator_naturality_right, whiskerLeft_inv_hom_assoc]
    rw [reassoc_of% h1]
    have h2 : (α_ gf gg ez).inv ▷ h ≫ (α_ (gf ≫ gg) ez h).hom ≫
        (α_ gf gg (ez ≫ h)).hom ≫ gf ◁ (α_ gg ez h).inv =
        (α_ gf (gg ≫ ez) h).hom := by bicategory
    rw [reassoc_of% h2]
    have h3 : (gf ◁ (F.whiteheadCounitNat g).inv) ▷ h ≫
        (α_ gf (gg ≫ ez) h).hom ≫ gf ◁ (F.whiteheadCounitNat g).hom ▷ h =
        (α_ gf (ed ≫ g) h).hom := by
      rw [← associator_naturality_middle, ← comp_whiskerRight_assoc,
        whiskerLeft_inv_hom, id_whiskerRight, Category.id_comp]
    rw [reassoc_of% h3]
    have h4 : (α_ gf ed g).hom ▷ h ≫ (α_ gf (ed ≫ g) h).hom ≫
        gf ◁ (α_ ed g h).hom ≫ (α_ gf ed (g ≫ h)).inv =
        (α_ (gf ≫ ed) g h).hom := by bicategory
    rw [reassoc_of% h4, ← associator_naturality_left_assoc,
      inv_hom_whiskerRight_whiskerRight_assoc]
    bicategory
  map₂_left_unitor {c d} f := by
    apply F.map₂_whiskerRight_cancel
    simp only [PrelaxFunctor.map₂_comp, F.map₂_whisker_right, F.map₂_left_unitor,
      comp_whiskerRight, Category.assoc, F.map₂_liftMapIso_hom, F.liftPostcompIso_hom_whiskerRight]
    have hnat := F.whiteheadCounitNat_naturality (λ_ f).hom
    simp only [whiteheadInvMapCompPostcomp, whiteheadInvMapIdPostcomp, Iso.trans_hom,
      Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Category.assoc]
    rw [← cancel_mono (F.whiteheadCounitNat f).hom]
    simp only [Category.assoc, hnat, inv_hom_whiskerRight_assoc]
    rw [F.whiskerRight_whiteheadCounitNat_assoc, F.liftPostcompIso_hom_whiskerRight]
    simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, comp_whiskerRight,
      Category.assoc, Iso.hom_inv_id_assoc, inv_hom_whiskerRight_assoc]
    rw [F.whiskerRight_whiteheadCounitNat_assoc]
    simp only [Iso.hom_inv_id_assoc, inv_hom_whiskerRight_whiskerRight_assoc,
      leftUnitor_whiskerRight, Category.assoc, Iso.inv_hom_id_assoc,
      leftUnitor_naturality_assoc, Iso.inv_hom_id, Category.comp_id]
    bicategory
  map₂_right_unitor {c d} f := by
    apply F.map₂_whiskerRight_cancel
    simp only [PrelaxFunctor.map₂_comp, F.map₂_whisker_left, F.map₂_right_unitor,
      comp_whiskerRight, Category.assoc, F.map₂_liftMapIso_hom, F.liftPostcompIso_hom_whiskerRight]
    have hnat := F.whiteheadCounitNat_naturality (ρ_ f).hom
    simp only [whiteheadInvMapCompPostcomp, whiteheadInvMapIdPostcomp, Iso.trans_hom,
      Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Category.assoc]
    rw [← cancel_mono (F.whiteheadCounitNat f).hom]
    simp only [Category.assoc, hnat, inv_hom_whiskerRight_assoc, whisker_assoc,
      Iso.inv_hom_id_assoc, F.liftPostcompIso_hom_whiskerRight]
    simp

private noncomputable def whiteheadCounitTrans (F : B ⥤ᵖ C) [F.IsBiessSurj]
    [F.IsLocalEquivalence] : (whiteheadInv F).comp F ⟶ Pseudofunctor.id C where
  app c := (F.biessSurjEquiv c).hom
  naturality {c d} h := F.whiteheadCounitNat h
  naturality_naturality {c d h₁ h₂} θ := F.whiteheadCounitNat_naturality θ
  naturality_id c := by
    change (F.whiteheadCounitNat (𝟙 c)).hom ≫ (F.biessSurjEquiv c).hom ◁ 𝟙 (𝟙 c) =
      (F.map₂ (F.liftMapIso (F.liftPostcompIso (F.whiteheadInvMapIdPostcomp c))).hom ≫
        (F.mapId (F.biessSurjObj c)).hom) ▷ (F.biessSurjEquiv c).hom ≫
      (λ_ (F.biessSurjEquiv c).hom).hom ≫ (ρ_ (F.biessSurjEquiv c).hom).inv
    simp [whiteheadInvMapIdPostcomp]
  naturality_comp {c d z} h k := by
    change (F.whiteheadCounitNat (h ≫ k)).hom ≫ (F.biessSurjEquiv c).hom ◁ 𝟙 (h ≫ k) =
      (F.map₂ (F.liftMapIso (F.liftPostcompIso (F.whiteheadInvMapCompPostcomp h k))).hom ≫
        (F.mapComp ((F.whiteheadInvHomFunctor c d).obj h)
          ((F.whiteheadInvHomFunctor d z).obj k)).hom) ▷ (F.biessSurjEquiv z).hom ≫
      (α_ (F.map ((F.whiteheadInvHomFunctor c d).obj h))
        (F.map ((F.whiteheadInvHomFunctor d z).obj k)) (F.biessSurjEquiv z).hom).hom ≫
      F.map ((F.whiteheadInvHomFunctor c d).obj h) ◁ (F.whiteheadCounitNat k).hom ≫
      (α_ (F.map ((F.whiteheadInvHomFunctor c d).obj h)) (F.biessSurjEquiv d).hom k).inv ≫
      (F.whiteheadCounitNat h).hom ▷ k ≫
      (α_ (F.biessSurjEquiv c).hom h k).hom
    simp [whiteheadInvMapCompPostcomp]

private noncomputable def whiteheadCounitEquiv (F : B ⥤ᵖ C) [F.IsBiessSurj]
    [F.IsLocalEquivalence] : (whiteheadInv F).comp F ≌ Pseudofunctor.id C :=
  StrongTrans.equivOfApp (whiteheadCounitTrans F) (fun c ↦ F.biessSurjEquiv c) (fun _ ↦ rfl)

private noncomputable def whiteheadUnitEquiv (F : B ⥤ᵖ C) [F.IsBiessSurj]
    [F.IsLocalEquivalence] : Pseudofunctor.id B ≌ F.comp (whiteheadInv F) :=
  F.liftStrongEquiv
    ((idCompEquiv F).trans
      ((compIdEquiv F).symm.trans
        ((F.whiskerLeftEquiv (whiteheadCounitEquiv F).symm).trans
          (compAssocEquiv F (whiteheadInv F) F).symm)))

/-- Sufficiency in Whitehead's theorem for bicategories: every biessentially surjective local
equivalence `F : B ⥤ᵖ C` extends to a `TauCeti.Biequivalence B C` with forward pseudofunctor
`F`. -/
noncomputable def biequivalenceOfBiessSurjOfLocalEquivalence (F : B ⥤ᵖ C)
    [F.IsBiessSurj] [F.IsLocalEquivalence] : TauCeti.Biequivalence B C where
  functor := F
  inverse := whiteheadInv F
  unitEquiv := whiteheadUnitEquiv F
  counitEquiv := whiteheadCounitEquiv F

@[simp]
theorem biequivalenceOfBiessSurjOfLocalEquivalence_functor (F : B ⥤ᵖ C)
    [F.IsBiessSurj] [F.IsLocalEquivalence] :
    (F.biequivalenceOfBiessSurjOfLocalEquivalence).functor = F := by
  rw [biequivalenceOfBiessSurjOfLocalEquivalence]

/-- **Whitehead's theorem for bicategories**: a pseudofunctor `F : B ⥤ᵖ C` is a biequivalence
pseudofunctor if and only if it is both biessentially surjective and a local equivalence. -/
theorem isBiequivalence_iff (F : B ⥤ᵖ C) :
    F.IsBiequivalence ↔ F.IsBiessSurj ∧ F.IsLocalEquivalence := by
  refine ⟨fun ⟨⟨E, hE⟩⟩ ↦ ?_, fun ⟨_, _⟩ ↦ ?_⟩
  · subst hE
    exact ⟨TauCeti.Biequivalence.isBiessSurj_functor E,
      TauCeti.Biequivalence.isLocalEquivalence_functor E⟩
  · exact ⟨⟨F.biequivalenceOfBiessSurjOfLocalEquivalence, rfl⟩⟩

/-- Explicit characterization of biequivalence pseudofunctors via biessential surjectivity, local
fullness, local faithfulness, and local essential surjectivity. -/
theorem isBiequivalence_iff_locallyFull_locallyFaithful_locallyEssSurj (F : B ⥤ᵖ C) :
    F.IsBiequivalence ↔
      F.IsBiessSurj ∧ F.IsLocallyFull ∧ F.IsLocallyFaithful ∧ F.IsLocallyEssSurj := by
  rw [isBiequivalence_iff, isLocalEquivalence_iff_locallyFull_locallyFaithful_locallyEssSurj]

/-- The identity pseudofunctor on any bicategory `B` is a biequivalence pseudofunctor. -/
instance isBiequivalence_id (B : Type u₁) [Bicategory.{w₁, v₁} B] :
    (Pseudofunctor.id B).IsBiequivalence :=
  ⟨⟨TauCeti.Biequivalence.refl B, rfl⟩⟩

/-- The composition of two biequivalence pseudofunctors is a biequivalence pseudofunctor. -/
instance isBiequivalence_comp {D : Type u₃} [Bicategory.{w₃, v₃} D]
    (F : B ⥤ᵖ C) (G : C ⥤ᵖ D) [hF : F.IsBiequivalence] [hG : G.IsBiequivalence] :
    (F.comp G).IsBiequivalence := by
  obtain ⟨E₁, rfl⟩ := hF.exists_biequivalence
  obtain ⟨E₂, rfl⟩ := hG.exists_biequivalence
  exact ⟨⟨TauCeti.Biequivalence.trans E₁ E₂, rfl⟩⟩

end WhiteheadSufficiency

end CategoryTheory.Pseudofunctor

namespace CategoryTheory.Pseudofunctor

open Bicategory

section SeparationWitnesses

/-- Inclusion of the one-object discrete bicategory `LocallyDiscrete (Discrete (Fin 1))` into the
`[Nontrivial]` two-object discrete bicategory `LocallyDiscrete (Discrete (Fin 2))`. -/
def discreteFinInclusion :
    LocallyDiscrete (Discrete (Fin 1)) ⥤ᵖ LocallyDiscrete (Discrete (Fin 2)) :=
  (Discrete.functor (fun _ : Fin 1 ↦ Discrete.mk (0 : Fin 2))).toPseudofunctor

/-- `LocallyDiscrete (Discrete (Fin 2))` is nontrivial (`0 ≠ 1`). -/
scoped instance instNontrivialLocallyDiscreteFinTwo :
    Nontrivial (LocallyDiscrete (Discrete (Fin 2))) := by
  have : Nontrivial (Discrete (Fin 2)) :=
    ⟨⟨0⟩, ⟨1⟩, fun h ↦ by
      have h01 : (0 : Fin 2) = 1 := congrArg Discrete.as h
      omega⟩
  infer_instance

/-- Positive `[Nontrivial]` witness for `IsBiequivalence`: the identity pseudofunctor on the
two-object discrete bicategory `LocallyDiscrete (Discrete (Fin 2))`. -/
theorem isBiequivalence_id_discreteFin2 :
    (Pseudofunctor.id (LocallyDiscrete (Discrete (Fin 2)))).IsBiequivalence :=
  inferInstance

/-- `discreteFinInclusion` is a local equivalence. -/
theorem isLocalEquivalence_discreteFinInclusion :
    discreteFinInclusion.IsLocalEquivalence := by
  rw [isLocalEquivalence_iff_locallyFull_locallyFaithful_locallyEssSurj]
  refine ⟨?_, ?_, ?_⟩
  · rw [discreteFinInclusion, Functor.isLocallyFull_toPseudofunctor_iff]
    exact ⟨fun {_ _} f₁ f₂ _ ↦ Subsingleton.elim f₁ f₂⟩
  · rw [discreteFinInclusion]
    infer_instance
  · rw [discreteFinInclusion, Functor.isLocallyEssSurj_toPseudofunctor_iff]
    refine ⟨fun {X Y} g ↦ ?_⟩
    have hXY : X = Y := Discrete.ext (Subsingleton.elim X.as Y.as)
    subst hXY
    exact ⟨𝟙 X, Subsingleton.elim _ _⟩

/-- `discreteFinInclusion` is not biessentially surjective onto
`LocallyDiscrete (Discrete (Fin 2))`, separating `IsLocalEquivalence` from `IsBiessSurj` and
`IsBiequivalence`. -/
theorem not_isBiessSurj_discreteFinInclusion :
    ¬ discreteFinInclusion.IsBiessSurj := by
  rintro ⟨h⟩
  obtain ⟨a, ⟨e⟩⟩ := h ⟨⟨1⟩⟩
  have h01 : (0 : Fin 2) = 1 := Discrete.eq_of_hom e.hom.as
  omega

/-- `discreteFinInclusion` is not a biequivalence pseudofunctor. -/
theorem not_isBiequivalence_discreteFinInclusion :
    ¬ discreteFinInclusion.IsBiequivalence := by
  rw [isBiequivalence_iff]
  exact fun h ↦ not_isBiessSurj_discreteFinInclusion h.1

/-- Canonical terminal functor `C ⥤ Discrete PUnit`. -/
def toDiscretePUnitFunctor (C : Type u₁) [Category.{v₁} C] : C ⥤ Discrete PUnit.{1} where
  obj _ := ⟨PUnit.unit⟩
  map _ := 𝟙 _

/-- Projection from `\mathbf{B}\mathbb{Z}` (`LocallyDiscrete (SingleObj (Multiplicative ℤ))`) to the
terminal locally discrete bicategory `LocallyDiscrete (Discrete PUnit)`. -/
def singleObjIntProj :
    LocallyDiscrete (SingleObj (Multiplicative ℤ)) ⥤ᵖ LocallyDiscrete (Discrete PUnit.{1}) :=
  (toDiscretePUnitFunctor (SingleObj (Multiplicative ℤ))).toPseudofunctor

/-- `singleObjIntProj` is biessentially surjective. -/
theorem isBiessSurj_singleObjIntProj : singleObjIntProj.IsBiessSurj :=
  ⟨fun ⟨⟨_⟩⟩ ↦ ⟨⟨SingleObj.star (Multiplicative ℤ)⟩, ⟨Bicategory.Equivalence.id _⟩⟩⟩

/-- `singleObjIntProj` is locally faithful. -/
theorem isLocallyFaithful_singleObjIntProj : singleObjIntProj.IsLocallyFaithful := by
  rw [singleObjIntProj]; infer_instance

/-- `singleObjIntProj` is locally essentially surjective. -/
theorem isLocallyEssSurj_singleObjIntProj : singleObjIntProj.IsLocallyEssSurj := by
  rw [singleObjIntProj, Functor.isLocallyEssSurj_toPseudofunctor_iff]
  refine ⟨fun {X Y} g ↦ ?_⟩
  cases X; cases Y
  exact ⟨(1 : Multiplicative ℤ), Subsingleton.elim _ g⟩

/-- `singleObjIntProj` is not locally full, separating local fullness from biessential
surjectivity, local faithfulness, and local essential surjectivity. -/
theorem not_isLocallyFull_singleObjIntProj : ¬ singleObjIntProj.IsLocallyFull := by
  rw [singleObjIntProj, Functor.isLocallyFull_toPseudofunctor_iff]
  intro h
  let s : SingleObj (Multiplicative ℤ) := SingleObj.star (Multiplicative ℤ)
  have h01 : (Multiplicative.ofAdd (0 : ℤ) : s ⟶ s) = Multiplicative.ofAdd (1 : ℤ) :=
    @Functor.Faithful.map_injective _ _ _ _ _ h s s
      (Multiplicative.ofAdd (0 : ℤ)) (Multiplicative.ofAdd (1 : ℤ)) (Subsingleton.elim _ _)
  have h01' : (0 : ℤ) = 1 := congrArg Multiplicative.toAdd h01
  omega

/-- `singleObjIntProj` is not a biequivalence pseudofunctor. -/
theorem not_isBiequivalence_singleObjIntProj : ¬ singleObjIntProj.IsBiequivalence := by
  rw [isBiequivalence_iff_locallyFull_locallyFaithful_locallyEssSurj]
  exact fun h ↦ not_isLocallyFull_singleObjIntProj h.2.1

/-- Product of `singleObjIntProj` with the identity on `Discrete (Fin 2)`, providing `[Nontrivial]`
carrier types on both domain and codomain. -/
def singleObjIntProjProd :
    LocallyDiscrete (SingleObj (Multiplicative ℤ) × Discrete (Fin 2)) ⥤ᵖ
      LocallyDiscrete (Discrete PUnit.{1} × Discrete (Fin 2)) :=
  ((toDiscretePUnitFunctor (SingleObj (Multiplicative ℤ))).prod (𝟭 (Discrete (Fin 2)))
    ).toPseudofunctor

/-- `LocallyDiscrete (SingleObj (Multiplicative ℤ) × Discrete (Fin 2))` is nontrivial. -/
scoped instance instNontrivialLocallyDiscreteSingleObjIntProdFinTwo :
    Nontrivial (LocallyDiscrete (SingleObj (Multiplicative ℤ) × Discrete (Fin 2))) := by
  have : Nontrivial (SingleObj (Multiplicative ℤ) × Discrete (Fin 2)) :=
    ⟨(SingleObj.star (Multiplicative ℤ), ⟨0⟩), (SingleObj.star (Multiplicative ℤ), ⟨1⟩),
      fun h ↦ by
        have h01 : (0 : Fin 2) = 1 := congrArg (fun p ↦ p.2.as) h
        omega⟩
  infer_instance

/-- `LocallyDiscrete (Discrete PUnit.{1} × Discrete (Fin 2))` is nontrivial. -/
scoped instance instNontrivialLocallyDiscretePUnitProdFinTwo :
    Nontrivial (LocallyDiscrete (Discrete PUnit.{1} × Discrete (Fin 2))) := by
  have : Nontrivial (Discrete PUnit.{1} × Discrete (Fin 2)) :=
    ⟨(⟨PUnit.unit⟩, ⟨0⟩), (⟨PUnit.unit⟩, ⟨1⟩), fun h ↦ by
      have h01 : (0 : Fin 2) = 1 := congrArg (fun p ↦ p.2.as) h
      omega⟩
  infer_instance

/-- `singleObjIntProjProd` is biessentially surjective. -/
theorem isBiessSurj_singleObjIntProjProd : singleObjIntProjProd.IsBiessSurj :=
  ⟨fun ⟨(⟨_⟩, k)⟩ ↦ ⟨⟨(SingleObj.star (Multiplicative ℤ), k)⟩, ⟨Bicategory.Equivalence.id _⟩⟩⟩

/-- `singleObjIntProjProd` is locally faithful. -/
theorem isLocallyFaithful_singleObjIntProjProd : singleObjIntProjProd.IsLocallyFaithful := by
  rw [singleObjIntProjProd]; infer_instance

/-- `singleObjIntProjProd` is locally essentially surjective. -/
theorem isLocallyEssSurj_singleObjIntProjProd : singleObjIntProjProd.IsLocallyEssSurj := by
  rw [singleObjIntProjProd, Functor.isLocallyEssSurj_toPseudofunctor_iff]
  refine ⟨fun {X Y} g ↦ ?_⟩
  rcases X with ⟨⟨⟩, X₂⟩
  rcases Y with ⟨⟨⟩, Y₂⟩
  exact ⟨((1 : Multiplicative ℤ), g.2), Prod.ext (Subsingleton.elim _ g.1) rfl⟩

/-- `singleObjIntProjProd` is not locally full, separating local fullness on `[Nontrivial]`
bicategories. -/
theorem not_isLocallyFull_singleObjIntProjProd : ¬ singleObjIntProjProd.IsLocallyFull := by
  rw [singleObjIntProjProd, Functor.isLocallyFull_toPseudofunctor_iff]
  intro h
  let x : SingleObj (Multiplicative ℤ) × Discrete (Fin 2) :=
    (SingleObj.star (Multiplicative ℤ), ⟨0⟩)
  have h01 : ((Multiplicative.ofAdd (0 : ℤ), 𝟙 (Discrete.mk (0 : Fin 2))) : x ⟶ x) =
      (Multiplicative.ofAdd (1 : ℤ), 𝟙 (Discrete.mk (0 : Fin 2))) :=
    @Functor.Faithful.map_injective _ _ _ _ _ h x x _ _ (Prod.ext (Subsingleton.elim _ _) rfl)
  have h01' : (0 : ℤ) = 1 := congrArg (fun p ↦ Multiplicative.toAdd p.1) h01
  omega

/-- Inclusion of the terminal locally discrete bicategory `LocallyDiscrete (Discrete PUnit)` into
`\mathbf{B}\mathbb{Z}` (`LocallyDiscrete (SingleObj (Multiplicative ℤ))`). -/
def singleObjIntIncl :
    LocallyDiscrete (Discrete PUnit.{1}) ⥤ᵖ LocallyDiscrete (SingleObj (Multiplicative ℤ)) :=
  (Discrete.functor (fun _ : PUnit.{1} ↦ SingleObj.star (Multiplicative ℤ))).toPseudofunctor

/-- `singleObjIntIncl` is biessentially surjective. -/
theorem isBiessSurj_singleObjIntIncl : singleObjIntIncl.IsBiessSurj :=
  ⟨fun ⟨_⟩ ↦ ⟨⟨⟨PUnit.unit⟩⟩, ⟨Bicategory.Equivalence.id _⟩⟩⟩

/-- `singleObjIntIncl` is locally faithful. -/
theorem isLocallyFaithful_singleObjIntIncl : singleObjIntIncl.IsLocallyFaithful := by
  rw [singleObjIntIncl]; infer_instance

/-- `singleObjIntIncl` is locally full. -/
theorem isLocallyFull_singleObjIntIncl : singleObjIntIncl.IsLocallyFull := by
  rw [singleObjIntIncl, Functor.isLocallyFull_toPseudofunctor_iff]
  exact ⟨fun {_ _} f₁ f₂ _ ↦ Subsingleton.elim f₁ f₂⟩

/-- `singleObjIntIncl` is not locally essentially surjective, separating local essential
surjectivity from biessential surjectivity, local faithfulness, and local fullness. -/
theorem not_isLocallyEssSurj_singleObjIntIncl : ¬ singleObjIntIncl.IsLocallyEssSurj := by
  rw [singleObjIntIncl, Functor.isLocallyEssSurj_toPseudofunctor_iff]
  intro h
  let F := Discrete.functor (fun _ : PUnit.{1} ↦ SingleObj.star (Multiplicative ℤ))
  let x : Discrete PUnit.{1} := ⟨PUnit.unit⟩
  let g : F.obj x ⟶ F.obj x := Multiplicative.ofAdd (1 : ℤ)
  let f : x ⟶ x := @Functor.preimage _ _ _ _ x x F h g
  have hf : F.map f = g := @Functor.map_preimage _ _ _ _ F h x x g
  have hfId : f = 𝟙 x := Subsingleton.elim _ _
  rw [hfId, CategoryTheory.Functor.map_id] at hf
  have h01 : (0 : ℤ) = 1 := congrArg Multiplicative.toAdd hf
  omega

/-- `singleObjIntIncl` is not a biequivalence pseudofunctor. -/
theorem not_isBiequivalence_singleObjIntIncl : ¬ singleObjIntIncl.IsBiequivalence := by
  rw [isBiequivalence_iff_locallyFull_locallyFaithful_locallyEssSurj]
  exact fun h ↦ not_isLocallyEssSurj_singleObjIntIncl h.2.2.2

/-- Product of `singleObjIntIncl` with the identity on `Discrete (Fin 2)`, providing `[Nontrivial]`
carrier types on both domain and codomain. -/
def singleObjIntInclProd :
    LocallyDiscrete (Discrete PUnit.{1} × Discrete (Fin 2)) ⥤ᵖ
      LocallyDiscrete (SingleObj (Multiplicative ℤ) × Discrete (Fin 2)) :=
  ((Discrete.functor (fun _ : PUnit.{1} ↦ SingleObj.star (Multiplicative ℤ))).prod
    (𝟭 (Discrete (Fin 2)))).toPseudofunctor

/-- `singleObjIntInclProd` is biessentially surjective. -/
theorem isBiessSurj_singleObjIntInclProd : singleObjIntInclProd.IsBiessSurj :=
  ⟨fun ⟨(_, k)⟩ ↦ ⟨⟨(⟨PUnit.unit⟩, k)⟩, ⟨Bicategory.Equivalence.id _⟩⟩⟩

/-- `singleObjIntInclProd` is locally faithful. -/
theorem isLocallyFaithful_singleObjIntInclProd : singleObjIntInclProd.IsLocallyFaithful := by
  rw [singleObjIntInclProd]; infer_instance

/-- `singleObjIntInclProd` is locally full. -/
theorem isLocallyFull_singleObjIntInclProd : singleObjIntInclProd.IsLocallyFull := by
  rw [singleObjIntInclProd, Functor.isLocallyFull_toPseudofunctor_iff]
  exact ⟨fun {_ _} f₁ f₂ hmap ↦ Prod.ext (Subsingleton.elim f₁.1 f₂.1) (congrArg (·.2) hmap)⟩

/-- `singleObjIntInclProd` is not locally essentially surjective, separating local essential
surjectivity on `[Nontrivial]` bicategories. -/
theorem not_isLocallyEssSurj_singleObjIntInclProd : ¬ singleObjIntInclProd.IsLocallyEssSurj := by
  rw [singleObjIntInclProd, Functor.isLocallyEssSurj_toPseudofunctor_iff]
  intro h
  let F := (Discrete.functor (fun _ : PUnit.{1} ↦ SingleObj.star (Multiplicative ℤ))).prod
    (𝟭 (Discrete (Fin 2)))
  let x : Discrete PUnit.{1} × Discrete (Fin 2) := (⟨PUnit.unit⟩, ⟨0⟩)
  let g : F.obj x ⟶ F.obj x := (Multiplicative.ofAdd (1 : ℤ), 𝟙 (Discrete.mk (0 : Fin 2)))
  let f : x ⟶ x := @Functor.preimage _ _ _ _ x x F h g
  have hf : F.map f = g := @Functor.map_preimage _ _ _ _ F h x x g
  have hf1 : f.1 = 𝟙 (Discrete.mk PUnit.unit) := Subsingleton.elim _ _
  have h1 : (Discrete.functor (fun _ : PUnit.{1} ↦ SingleObj.star (Multiplicative ℤ))).map f.1 =
      Multiplicative.ofAdd (1 : ℤ) := congrArg (·.1) hf
  rw [hf1, CategoryTheory.Functor.map_id] at h1
  have h01 : (0 : ℤ) = 1 := congrArg Multiplicative.toAdd h1
  omega

/-- Constant two-object family in `Cat` taking both indices in `Fin 2` to the one-object groupoid
`SingleObj (Multiplicative ℤ)`. -/
abbrev AbelianTwoCatObj : Fin 2 → Cat.{0, 0} :=
  fun _ ↦ Cat.of (SingleObj (Multiplicative ℤ))

/-- Full sub-bicategory of `Cat.{0, 0}` on two copies of `SingleObj (Multiplicative ℤ)`. -/
abbrev AbelianTwoBicategory : Type :=
  InducedBicategory Cat.{0, 0} AbelianTwoCatObj

/-- Induced `1`-category on two copies of `SingleObj (Multiplicative ℤ)`, discarding non-identity
natural transformations. -/
abbrev AbelianTwoOneCat : Type :=
  InducedCategory Cat.{0, 0} AbelianTwoCatObj

/-- `AbelianTwoBicategory` is nontrivial (`0 ≠ 1` in `Fin 2`). -/
scoped instance instNontrivialAbelianTwoBicategory : Nontrivial AbelianTwoBicategory :=
  inferInstanceAs (Nontrivial (Fin 2))

/-- `LocallyDiscrete AbelianTwoOneCat` is nontrivial (`0 ≠ 1` in `Fin 2`). -/
scoped instance instNontrivialLocallyDiscreteAbelianTwoOneCat :
    Nontrivial (LocallyDiscrete AbelianTwoOneCat) := by
  have : Nontrivial AbelianTwoOneCat := inferInstanceAs (Nontrivial (Fin 2))
  infer_instance

private theorem singleObj_int_functor_eq_of_natTrans
    {F G : SingleObj (Multiplicative ℤ) ⥤ SingleObj (Multiplicative ℤ)} (η : F ⟶ G) :
    F = G := by
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun X Y n ↦ ?_)
  cases X; cases Y
  have hnat : Multiplicative.toAdd (η.app (SingleObj.star (Multiplicative ℤ))) +
      Multiplicative.toAdd (F.map n) =
      Multiplicative.toAdd (G.map n) +
      Multiplicative.toAdd (η.app (SingleObj.star (Multiplicative ℤ))) :=
    congrArg Multiplicative.toAdd (η.naturality n)
  have hmap : F.map n = G.map n := Multiplicative.toAdd.injective (by omega)
  simpa using hmap

/-- Strict `2`-cell-collapsing projection from `AbelianTwoBicategory` to the locally discrete
bicategory `LocallyDiscrete AbelianTwoOneCat`, witnessing `IsBiessSurj`, `IsLocallyFull`,
`IsLocallyEssSurj`, and `¬ IsLocallyFaithful` on `[Nontrivial]` bicategories. -/
def abelianForget2Cells :
    AbelianTwoBicategory ⥤ᵖ LocallyDiscrete AbelianTwoOneCat where
  obj a := ⟨a⟩
  map f := ⟨InducedCategory.homMk f.hom⟩
  map₂ η := eqToHom <| Discrete.ext <| InducedCategory.hom_ext <| Cat.Hom.ext <|
    singleObj_int_functor_eq_of_natTrans η.hom.toNatTrans
  mapId _ := Iso.refl _
  mapComp _ _ := Iso.refl _
  map₂_whisker_left _ _ _ _ := Subsingleton.elim _ _
  map₂_whisker_right _ _ := Subsingleton.elim _ _
  map₂_associator _ _ _ := Subsingleton.elim _ _
  map₂_left_unitor _ := Subsingleton.elim _ _
  map₂_right_unitor _ := Subsingleton.elim _ _

/-- `abelianForget2Cells` is biessentially surjective. -/
theorem isBiessSurj_abelianForget2Cells : abelianForget2Cells.IsBiessSurj :=
  ⟨fun ⟨a⟩ ↦ ⟨a, ⟨Bicategory.Equivalence.id _⟩⟩⟩

/-- `abelianForget2Cells` is locally full. -/
theorem isLocallyFull_abelianForget2Cells : abelianForget2Cells.IsLocallyFull :=
  ⟨fun _ _ ↦ ⟨fun θ ↦ by
    have hfg := InducedBicategory.hom_ext
      (congrArg InducedCategory.Hom.hom (congrArg Discrete.as (LocallyDiscrete.eq_of_hom θ)))
    exact ⟨eqToHom hfg, Subsingleton.elim _ _⟩⟩⟩

/-- `abelianForget2Cells` is locally essentially surjective. -/
theorem isLocallyEssSurj_abelianForget2Cells : abelianForget2Cells.IsLocallyEssSurj :=
  ⟨fun _ _ ↦ ⟨fun ⟨h⟩ ↦ ⟨InducedBicategory.mkHom h.hom, ⟨Iso.refl _⟩⟩⟩⟩

private def intOneNatTrans :
    𝟭 (SingleObj (Multiplicative ℤ)) ⟶ 𝟭 (SingleObj (Multiplicative ℤ)) where
  app _ := Multiplicative.ofAdd (1 : ℤ)
  naturality {X Y} n := by
    cases X; cases Y
    exact Multiplicative.toAdd.injective (Int.add_comm 1 (Multiplicative.toAdd n))

/-- `abelianForget2Cells` is not locally faithful, separating local faithfulness from biessential
surjectivity, local fullness, and local essential surjectivity on `[Nontrivial]` bicategories. -/
theorem not_isLocallyFaithful_abelianForget2Cells : ¬ abelianForget2Cells.IsLocallyFaithful := by
  intro h
  let a : AbelianTwoBicategory := (0 : Fin 2)
  let η : (𝟙 a : a ⟶ a) ⟶ 𝟙 a := InducedBicategory.mkHom₂ intOneNatTrans.toCatHom₂
  have hFaith : (abelianForget2Cells.mapFunctor a a).Faithful := inferInstance
  have heq : η = 𝟙 (𝟙 a) := hFaith.map_injective (Subsingleton.elim _ _)
  have h1 := congrArg
    (fun m : (𝟙 a : a ⟶ a) ⟶ 𝟙 a ↦
      Multiplicative.toAdd (m.hom.toNatTrans.app (SingleObj.star (Multiplicative ℤ)))) heq
  change (1 : ℤ) = 0 at h1
  omega

/-- `abelianForget2Cells` is not a biequivalence pseudofunctor. -/
theorem not_isBiequivalence_abelianForget2Cells : ¬ abelianForget2Cells.IsBiequivalence := by
  rw [isBiequivalence_iff_locallyFull_locallyFaithful_locallyEssSurj]
  exact fun h ↦ not_isLocallyFaithful_abelianForget2Cells h.2.2.1

end SeparationWitnesses

end CategoryTheory.Pseudofunctor
