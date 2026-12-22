/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.CategoryTheory.Bicategory.Homotopy
public import TauCeti.CategoryTheory.Bicategory.Basic
public import TauCeti.CategoryTheory.Bicategory.FunctorBicategory.Evaluation

import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate

/-!
# Internal Equivalences, Local Pseudofunctorial Properties, and Pointwise Strong Equivalences

This module develops the calculus of internal equivalences in bicategories, representable
characterizations via postcomposition and precomposition hom-functors, local and global Whitehead
properties of pseudofunctors, pseudofunctorial preservation and local-equivalence reflection of
internal equivalences, and the pointwise mate-conjugation characterization of strong equivalences in
functor bicategories `B ⥤ᵖ C`.

## Main declarations

* `CategoryTheory.Bicategory.isEquivalence_iff_exists_quasiInverse`,
  `CategoryTheory.Bicategory.postcompEquivalence`,
  `CategoryTheory.Bicategory.precompEquivalence`: quasi-inverse characterization of
  `CategoryTheory.Bicategory.IsEquivalence` (imported from
  `PaperLib.CategoryTheory.Bicategory.Homotopy`) and explicit hom-category equivalences induced
  by postcomposition and precomposition with an internal adjoint equivalence.
* `CategoryTheory.Pseudofunctor.IsLocallyFaithful`,
  `CategoryTheory.Pseudofunctor.IsLocallyFull`,
  `CategoryTheory.Pseudofunctor.IsLocallyEssSurj`,
  `CategoryTheory.Pseudofunctor.IsLocalEquivalence`,
  `CategoryTheory.Pseudofunctor.IsBiessSurj`,
  `CategoryTheory.Pseudofunctor.IsBiequivalence`: local and global Whitehead conditions on a
  pseudofunctor `F: B ⥤ᵖ C` (disjoint from Grothendieck-topology local predicates on `1`-functors),
  with closure under `Pseudofunctor.id` and `Pseudofunctor.comp`.
* `CategoryTheory.Pseudofunctor.isEquivalence_of_map`,
  `CategoryTheory.Pseudofunctor.isEquivalence_map_iff`,
  `CategoryTheory.Pseudofunctor.nonempty_equivalence_obj_iff`: local-equivalence reflection of
  internal equivalences and object equivalences (complementing `Pseudofunctor.mapEquivalence` and
  `Pseudofunctor.map_isEquivalence` from `PaperLib.CategoryTheory.Bicategory.Homotopy`).
* `CategoryTheory.Pseudofunctor.StrongTrans.equivOfApp`,
  `CategoryTheory.Pseudofunctor.StrongTrans.isEquivalence_app`,
  `CategoryTheory.Pseudofunctor.StrongTrans.isEquivalence_iff`: pointwise characterization of
  strong equivalences in the functor bicategory `B ⥤ᵖ C` via mate conjugation.
* `CategoryTheory.Pseudofunctor.idCompEquiv`,
  `CategoryTheory.Pseudofunctor.compIdEquiv`,
  `CategoryTheory.Pseudofunctor.compAssocEquiv`,
  `CategoryTheory.Pseudofunctor.whiskerLeftEquiv`,
  `CategoryTheory.Pseudofunctor.whiskerRightEquiv`: unitor, associator, and whiskering equivalences
  for pseudofunctor composition.
* `CategoryTheory.Bicategory.isEquivalence_toLoc_iff`,
  `CategoryTheory.Bicategory.not_isEquivalence_natShiftEndo`,
  `CategoryTheory.Bicategory.exists_isEquivalence_and_not_natShiftTwoBicategory`: locally discrete
  internal-equivalence characterization and `[Nontrivial]` separation witnesses.

## Source correspondence

* — conventions on `CategoryTheory.Pseudofunctor`,
  `CategoryTheory.Pseudofunctor.StrongTrans`, `CategoryTheory.Bicategory.Adjunction`,
  `CategoryTheory.Bicategory.Equivalence`, and `TauCeti.Biequivalence`.
* — `CategoryTheory.Bicategory.IsEquivalence` (imported from
  `PaperLib.CategoryTheory.Bicategory.Homotopy`),
  `CategoryTheory.Pseudofunctor.IsLocallyFaithful`,
  `CategoryTheory.Pseudofunctor.IsLocallyFull`,
  `CategoryTheory.Pseudofunctor.IsLocallyEssSurj`,
  `CategoryTheory.Pseudofunctor.IsLocalEquivalence`,
  `CategoryTheory.Pseudofunctor.IsBiessSurj`,
  `CategoryTheory.Pseudofunctor.IsBiequivalence`.
* —
  Part (1): `CategoryTheory.Bicategory.isEquivalence_id`,
  `CategoryTheory.Bicategory.isEquivalence_of_iso`,
  `CategoryTheory.Bicategory.isEquivalence_congr`,
  `CategoryTheory.Bicategory.isEquivalence_comp`,
  `CategoryTheory.Bicategory.isEquivalence_of_comp_left`,
  `CategoryTheory.Bicategory.isEquivalence_of_comp_right` (imported from
  `PaperLib.CategoryTheory.Bicategory.Homotopy`),
  `CategoryTheory.Bicategory.isEquivalence_iff_exists_quasiInverse`,
  `CategoryTheory.Bicategory.isEquivalence_toLoc_iff`,
  `CategoryTheory.Bicategory.not_isEquivalence_natShiftEndo`.
  Part (2): `CategoryTheory.Bicategory.postcompEquivalence`,
  `CategoryTheory.Bicategory.precompEquivalence`,
  `CategoryTheory.Bicategory.isEquivalence_iff_forall_postcomp`,
  `CategoryTheory.Bicategory.isEquivalence_iff_forall_precomp` (imported from
  `PaperLib.CategoryTheory.Bicategory.Homotopy`).
  Part (3): `CategoryTheory.Pseudofunctor.mapEquivalence`,
  `CategoryTheory.Pseudofunctor.map_isEquivalence` (imported from
  `PaperLib.CategoryTheory.Bicategory.Homotopy`),
  `CategoryTheory.Pseudofunctor.isEquivalence_of_map`,
  `CategoryTheory.Pseudofunctor.isEquivalence_map_iff`,
  `CategoryTheory.Pseudofunctor.nonempty_equivalence_obj_iff`.
  Part (4): `CategoryTheory.Pseudofunctor.StrongTrans.equivOfApp`,
  `CategoryTheory.Pseudofunctor.StrongTrans.isEquivalence_app`,
  `CategoryTheory.Pseudofunctor.StrongTrans.isEquivalence_iff`.
-/

public section

universe w₁ w₂ w₃ w₄ v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

namespace CategoryTheory.Bicategory

section InternalEquivalence

variable {B : Type u₁} [Bicategory.{w₁, v₁} B]

/-- Characterization of `Bicategory.IsEquivalence` in terms of a two-sided quasi-inverse `g`
equipped with unit and counit `2`-isomorphisms `𝟙 a ≅ f ≫ g` and `g ≫ f ≅ 𝟙 b`. -/
theorem isEquivalence_iff_exists_quasiInverse {a b : B} (f : a ⟶ b) :
    IsEquivalence f ↔
      ∃ g : b ⟶ a, Nonempty (𝟙 a ≅ f ≫ g) ∧ Nonempty (g ≫ f ≅ 𝟙 b) :=
  (isEquivalence_iff_exists_equivalence f).trans
    ⟨fun ⟨e, he⟩ ↦ ⟨e.inv, ⟨he ▸ e.unit⟩, ⟨he ▸ e.counit⟩⟩,
      fun ⟨_, ⟨η⟩, ⟨ε⟩⟩ ↦ ⟨Equivalence.mkOfAdjointifyCounit η ε, rfl⟩⟩

/-- Postcomposition with the forward `1`-cell of an internal adjoint equivalence `e : a ≌ b` defines
an equivalence of hom-categories `(x ⟶ a) ≌ (x ⟶ b)`. -/
@[expose] def postcompEquivalence (x : B) {a b : B} (e : a ≌ b) : (x ⟶ a) ≌ (x ⟶ b) where
  functor := Bicategory.postcomp x e.hom
  inverse := Bicategory.postcomp x e.inv
  unitIso := (rightUnitorNatIso x a).symm ≪≫ (postcomposing x a a).mapIso e.unit ≪≫
    (associatorNatIsoLeft x e.hom e.inv).symm
  counitIso := associatorNatIsoLeft x e.inv e.hom ≪≫ (postcomposing x b b).mapIso e.counit ≪≫
    rightUnitorNatIso x b
  functor_unitIso_comp h := by
    change ((ρ_ h).inv ≫ h ◁ e.unit.hom ≫ (α_ h e.hom e.inv).inv) ▷ e.hom ≫
      (α_ (h ≫ e.hom) e.inv e.hom).hom ≫ (h ≫ e.hom) ◁ e.counit.hom ≫ (ρ_ (h ≫ e.hom)).hom =
        𝟙 (h ≫ e.hom)
    calc ((ρ_ h).inv ≫ h ◁ e.unit.hom ≫ (α_ h e.hom e.inv).inv) ▷ e.hom ≫
          (α_ (h ≫ e.hom) e.inv e.hom).hom ≫ (h ≫ e.hom) ◁ e.counit.hom ≫ (ρ_ (h ≫ e.hom)).hom
      _ = 𝟙 _ ⊗≫ h ◁ leftZigzag e.unit.hom e.counit.hom ⊗≫ 𝟙 _ := by bicategory
      _ = 𝟙 (h ≫ e.hom) := by rw [e.left_triangle_hom]; bicategory

@[simp]
theorem postcompEquivalence_functor (x : B) {a b : B} (e : a ≌ b) :
    (postcompEquivalence x e).functor = Bicategory.postcomp x e.hom := rfl

@[simp]
theorem postcompEquivalence_inverse (x : B) {a b : B} (e : a ≌ b) :
    (postcompEquivalence x e).inverse = Bicategory.postcomp x e.inv := rfl

/-- Precomposition with the forward `1`-cell of an internal adjoint equivalence `e : a ≌ b` defines
an equivalence of hom-categories `(b ⟶ y) ≌ (a ⟶ y)`. -/
@[expose] def precompEquivalence (y : B) {a b : B} (e : a ≌ b) : (b ⟶ y) ≌ (a ⟶ y) where
  functor := Bicategory.precomp y e.hom
  inverse := Bicategory.precomp y e.inv
  unitIso := (leftUnitorNatIso b y).symm ≪≫ (precomposing b b y).mapIso e.counit.symm ≪≫
    associatorNatIsoRight e.inv e.hom y
  counitIso := (associatorNatIsoRight e.hom e.inv y).symm ≪≫
    (precomposing a a y).mapIso e.unit.symm ≪≫ leftUnitorNatIso a y
  functor_unitIso_comp h := by
    change e.hom ◁ ((λ_ h).inv ≫ e.counit.inv ▷ h ≫ (α_ e.inv e.hom h).hom) ≫
      (α_ e.hom e.inv (e.hom ≫ h)).inv ≫ e.unit.inv ▷ (e.hom ≫ h) ≫ (λ_ (e.hom ≫ h)).hom =
        𝟙 (e.hom ≫ h)
    calc e.hom ◁ ((λ_ h).inv ≫ e.counit.inv ▷ h ≫ (α_ e.inv e.hom h).hom) ≫
          (α_ e.hom e.inv (e.hom ≫ h)).inv ≫ e.unit.inv ▷ (e.hom ≫ h) ≫ (λ_ (e.hom ≫ h)).hom
      _ = 𝟙 _ ⊗≫ rightZigzag e.counit.inv e.unit.inv ▷ h ⊗≫ 𝟙 _ := by bicategory
      _ = 𝟙 (e.hom ≫ h) := by
        rw [← leftZigzagIso_inv, e.left_triangle]; simp only [Iso.trans_inv, Iso.symm_inv]
        bicategory

@[simp]
theorem precompEquivalence_functor (y : B) {a b : B} (e : a ≌ b) :
    (precompEquivalence y e).functor = Bicategory.precomp y e.hom := rfl

@[simp]
theorem precompEquivalence_inverse (y : B) {a b : B} (e : a ≌ b) :
    (precompEquivalence y e).inverse = Bicategory.precomp y e.inv := rfl

end InternalEquivalence

end CategoryTheory.Bicategory

namespace CategoryTheory.Pseudofunctor

open Bicategory

section LocalPredicates

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {C : Type u₂} [Bicategory.{w₂, v₂} C]
  {D : Type u₃} [Bicategory.{w₃, v₃} D]

/-- A pseudofunctor `F : B ⥤ᵖ C` is *locally faithful* if every hom-functor
`F.mapFunctor a b : (a ⟶ b) ⥤ (F.obj a ⟶ F.obj b)` is faithful. -/
class IsLocallyFaithful (F : B ⥤ᵖ C) : Prop where
  /-- Every hom-functor of `F` is faithful. -/
  faithful_mapFunctor (a b : B) : (F.mapFunctor a b).Faithful

attribute [instance] IsLocallyFaithful.faithful_mapFunctor

/-- A pseudofunctor `F : B ⥤ᵖ C` is *locally full* if every hom-functor
`F.mapFunctor a b : (a ⟶ b) ⥤ (F.obj a ⟶ F.obj b)` is full. -/
class IsLocallyFull (F : B ⥤ᵖ C) : Prop where
  /-- Every hom-functor of `F` is full. -/
  full_mapFunctor (a b : B) : (F.mapFunctor a b).Full

attribute [instance] IsLocallyFull.full_mapFunctor

/-- A pseudofunctor `F : B ⥤ᵖ C` is *locally essentially surjective* if every hom-functor
`F.mapFunctor a b : (a ⟶ b) ⥤ (F.obj a ⟶ F.obj b)` is essentially surjective. -/
class IsLocallyEssSurj (F : B ⥤ᵖ C) : Prop where
  /-- Every hom-functor of `F` is essentially surjective. -/
  essSurj_mapFunctor (a b : B) : (F.mapFunctor a b).EssSurj

attribute [instance] IsLocallyEssSurj.essSurj_mapFunctor

/-- A pseudofunctor `F : B ⥤ᵖ C` is a *local equivalence* if every hom-functor
`F.mapFunctor a b : (a ⟶ b) ⥤ (F.obj a ⟶ F.obj b)` is an equivalence of categories. -/
class IsLocalEquivalence (F : B ⥤ᵖ C) : Prop where
  /-- Every hom-functor of `F` is an equivalence of categories. -/
  isEquivalence_mapFunctor (a b : B) : (F.mapFunctor a b).IsEquivalence

attribute [instance] IsLocalEquivalence.isEquivalence_mapFunctor

/-- A pseudofunctor `F : B ⥤ᵖ C` is *biessentially surjective* if every object `c : C` is
internally equivalent in `C` to `F.obj a` for some object `a : B`. -/
class IsBiessSurj (F : B ⥤ᵖ C) : Prop where
  /-- Every object of `C` is internally equivalent to an image object `F.obj a`. -/
  exists_equivalence (c : C) : ∃ a : B, Nonempty (F.obj a ≌ c)

/-- A pseudofunctor `F : B ⥤ᵖ C` is a *biequivalence pseudofunctor* if there exists a
`TauCeti.Biequivalence B C` whose forward pseudofunctor is `F`. -/
class IsBiequivalence (F : B ⥤ᵖ C) : Prop where
  /-- Existence of a biequivalence extending `F`. -/
  exists_biequivalence : ∃ E : TauCeti.Biequivalence B C, E.functor = F

@[simp, grind =]
theorem isLocallyFaithful_iff (F : B ⥤ᵖ C) :
    F.IsLocallyFaithful ↔ ∀ a b : B, (F.mapFunctor a b).Faithful :=
  ⟨fun h ↦ h.faithful_mapFunctor, fun h ↦ ⟨h⟩⟩

@[simp, grind =]
theorem isLocallyFull_iff (F : B ⥤ᵖ C) :
    F.IsLocallyFull ↔ ∀ a b : B, (F.mapFunctor a b).Full :=
  ⟨fun h ↦ h.full_mapFunctor, fun h ↦ ⟨h⟩⟩

@[simp, grind =]
theorem isLocallyEssSurj_iff (F : B ⥤ᵖ C) :
    F.IsLocallyEssSurj ↔ ∀ a b : B, (F.mapFunctor a b).EssSurj :=
  ⟨fun h ↦ h.essSurj_mapFunctor, fun h ↦ ⟨h⟩⟩

@[simp, grind =]
theorem isLocalEquivalence_iff (F : B ⥤ᵖ C) :
    F.IsLocalEquivalence ↔ ∀ a b : B, (F.mapFunctor a b).IsEquivalence :=
  ⟨fun h ↦ h.isEquivalence_mapFunctor, fun h ↦ ⟨h⟩⟩

@[simp, grind =]
theorem isBiessSurj_iff (F : B ⥤ᵖ C) :
    F.IsBiessSurj ↔ ∀ c : C, ∃ a : B, Nonempty (F.obj a ≌ c) :=
  ⟨fun h ↦ h.exists_equivalence, fun h ↦ ⟨h⟩⟩

@[simp, grind =]
theorem isBiequivalence_def (F : B ⥤ᵖ C) :
    F.IsBiequivalence ↔ ∃ E : TauCeti.Biequivalence B C, E.functor = F :=
  ⟨fun h ↦ h.exists_biequivalence, fun h ↦ ⟨h⟩⟩

/-- Every local equivalence pseudofunctor is locally faithful. -/
instance IsLocalEquivalence.toIsLocallyFaithful (F : B ⥤ᵖ C) [F.IsLocalEquivalence] :
    F.IsLocallyFaithful := ⟨fun _ _ ↦ inferInstance⟩

/-- Every local equivalence pseudofunctor is locally full. -/
instance IsLocalEquivalence.toIsLocallyFull (F : B ⥤ᵖ C) [F.IsLocalEquivalence] :
    F.IsLocallyFull := ⟨fun _ _ ↦ inferInstance⟩

/-- Every local equivalence pseudofunctor is locally essentially surjective. -/
instance IsLocalEquivalence.toIsLocallyEssSurj (F : B ⥤ᵖ C) [F.IsLocalEquivalence] :
    F.IsLocallyEssSurj := ⟨fun _ _ ↦ inferInstance⟩

/-- Construct `IsLocalEquivalence F` from `IsLocallyFull F`, `IsLocallyFaithful F`, and
`IsLocallyEssSurj F`. -/
theorem IsLocalEquivalence.of_locallyFull_of_locallyFaithful_of_locallyEssSurj
    (F : B ⥤ᵖ C) [F.IsLocallyFull] [F.IsLocallyFaithful] [F.IsLocallyEssSurj] :
    F.IsLocalEquivalence :=
  ⟨fun _ _ ↦ @Functor.IsEquivalence.mk _ _ _ _ _ inferInstance inferInstance inferInstance⟩

/-- A pseudofunctor is a local equivalence if and only if it is locally full, locally faithful,
and locally essentially surjective. -/
theorem isLocalEquivalence_iff_locallyFull_locallyFaithful_locallyEssSurj (F : B ⥤ᵖ C) :
    F.IsLocalEquivalence ↔ F.IsLocallyFull ∧ F.IsLocallyFaithful ∧ F.IsLocallyEssSurj :=
  ⟨fun _ ↦ ⟨inferInstance, inferInstance, inferInstance⟩,
    fun ⟨_, _, _⟩ ↦ .of_locallyFull_of_locallyFaithful_of_locallyEssSurj F⟩

@[simp]
theorem id_mapFunctor (a b : B) : (Pseudofunctor.id B).mapFunctor a b = 𝟭 (a ⟶ b) := rfl

@[simp]
theorem comp_mapFunctor (F : B ⥤ᵖ C) (G : C ⥤ᵖ D) (a b : B) :
    (F.comp G).mapFunctor a b = F.mapFunctor a b ⋙ G.mapFunctor (F.obj a) (F.obj b) := rfl

/-- The identity pseudofunctor on any bicategory `B` is locally faithful. -/
instance isLocallyFaithful_id (B : Type u₁) [Bicategory.{w₁, v₁} B] :
    (Pseudofunctor.id B).IsLocallyFaithful :=
  ⟨fun a b ↦ inferInstanceAs (𝟭 (a ⟶ b)).Faithful⟩

/-- The identity pseudofunctor on any bicategory `B` is locally full. -/
instance isLocallyFull_id (B : Type u₁) [Bicategory.{w₁, v₁} B] :
    (Pseudofunctor.id B).IsLocallyFull :=
  ⟨fun a b ↦ inferInstanceAs (𝟭 (a ⟶ b)).Full⟩

/-- The identity pseudofunctor on any bicategory `B` is locally essentially surjective. -/
instance isLocallyEssSurj_id (B : Type u₁) [Bicategory.{w₁, v₁} B] :
    (Pseudofunctor.id B).IsLocallyEssSurj :=
  ⟨fun a b ↦ inferInstanceAs (𝟭 (a ⟶ b)).EssSurj⟩

/-- The identity pseudofunctor on any bicategory `B` is a local equivalence. -/
instance isLocalEquivalence_id (B : Type u₁) [Bicategory.{w₁, v₁} B] :
    (Pseudofunctor.id B).IsLocalEquivalence :=
  ⟨fun a b ↦ inferInstanceAs (𝟭 (a ⟶ b)).IsEquivalence⟩

/-- The identity pseudofunctor on any bicategory `B` is biessentially surjective. -/
instance isBiessSurj_id (B : Type u₁) [Bicategory.{w₁, v₁} B] :
    (Pseudofunctor.id B).IsBiessSurj :=
  ⟨fun c ↦ ⟨c, ⟨Bicategory.Equivalence.id c⟩⟩⟩

/-- The composition of two locally faithful pseudofunctors is locally faithful. -/
instance isLocallyFaithful_comp (F : B ⥤ᵖ C) (G : C ⥤ᵖ D)
    [F.IsLocallyFaithful] [G.IsLocallyFaithful] : (F.comp G).IsLocallyFaithful :=
  ⟨fun a b ↦ inferInstanceAs (F.mapFunctor a b ⋙ G.mapFunctor (F.obj a) (F.obj b)).Faithful⟩

/-- The composition of two locally full pseudofunctors is locally full. -/
instance isLocallyFull_comp (F : B ⥤ᵖ C) (G : C ⥤ᵖ D)
    [F.IsLocallyFull] [G.IsLocallyFull] : (F.comp G).IsLocallyFull :=
  ⟨fun a b ↦ inferInstanceAs (F.mapFunctor a b ⋙ G.mapFunctor (F.obj a) (F.obj b)).Full⟩

/-- The composition of two locally essentially surjective pseudofunctors is locally essentially
surjective. -/
instance isLocallyEssSurj_comp (F : B ⥤ᵖ C) (G : C ⥤ᵖ D)
    [F.IsLocallyEssSurj] [G.IsLocallyEssSurj] : (F.comp G).IsLocallyEssSurj :=
  ⟨fun a b ↦ inferInstanceAs (F.mapFunctor a b ⋙ G.mapFunctor (F.obj a) (F.obj b)).EssSurj⟩

/-- The composition of two local equivalence pseudofunctors is a local equivalence. -/
instance isLocalEquivalence_comp (F : B ⥤ᵖ C) (G : C ⥤ᵖ D)
    [F.IsLocalEquivalence] [G.IsLocalEquivalence] : (F.comp G).IsLocalEquivalence :=
  ⟨fun a b ↦
    inferInstanceAs (F.mapFunctor a b ⋙ G.mapFunctor (F.obj a) (F.obj b)).IsEquivalence⟩

end LocalPredicates

section MapEquivalence

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {C : Type u₂} [Bicategory.{w₂, v₂} C]
  {D : Type u₃} [Bicategory.{w₃, v₃} D]

/-- The composition of two biessentially surjective pseudofunctors is biessentially surjective. -/
instance isBiessSurj_comp (F : B ⥤ᵖ C) (G : C ⥤ᵖ D)
    [F.IsBiessSurj] [G.IsBiessSurj] : (F.comp G).IsBiessSurj :=
  ⟨fun d ↦ by
    obtain ⟨c, ⟨ec⟩⟩ := IsBiessSurj.exists_equivalence (F := G) d
    obtain ⟨a, ⟨ea⟩⟩ := IsBiessSurj.exists_equivalence (F := F) c
    exact ⟨a, ⟨(G.mapEquivalence ea).trans ec⟩⟩⟩

/-- A local equivalence reflects internal equivalences: if `[F.IsLocalEquivalence]` and
`F.map f` is an internal equivalence in `C`, then `f` is an internal equivalence in `B`. -/
theorem isEquivalence_of_map (F : B ⥤ᵖ C) [F.IsLocalEquivalence] {a b : B}
    (f : a ⟶ b) [Bicategory.IsEquivalence (F.map f)] : Bicategory.IsEquivalence f := by
  let eC : F.obj a ≌ F.obj b := Bicategory.IsEquivalence.asEquivalence (F.map f)
  let g : b ⟶ a := (F.mapFunctor b a).objPreimage eC.inv
  let β : F.map g ≅ eC.inv := (F.mapFunctor b a).objObjPreimageIso eC.inv
  let ηC : F.map (𝟙 a) ≅ F.map (f ≫ g) :=
    F.mapId a ≪≫ eC.unit ≪≫ whiskerLeftIso (F.map f) β.symm ≪≫ (F.mapComp f g).symm
  let εC : F.map (g ≫ f) ≅ F.map (𝟙 b) :=
    F.mapComp g f ≪≫ whiskerRightIso β (F.map f) ≪≫ eC.counit ≪≫ (F.mapId b).symm
  exact ⟨⟨Equivalence.mkOfAdjointifyCounit
    ((F.mapFunctor a a).preimageIso ηC) ((F.mapFunctor b b).preimageIso εC), rfl⟩⟩

/-- When `F : B ⥤ᵖ C` is a local equivalence, a `1`-cell `f : a ⟶ b` is an internal equivalence in
`B` if and only if `F.map f` is an internal equivalence in `C`. -/
theorem isEquivalence_map_iff (F : B ⥤ᵖ C) [F.IsLocalEquivalence] {a b : B}
    (f : a ⟶ b) : Bicategory.IsEquivalence (F.map f) ↔ Bicategory.IsEquivalence f :=
  ⟨fun _ ↦ F.isEquivalence_of_map f, fun _ ↦ inferInstance⟩

/-- When `F : B ⥤ᵖ C` is a local equivalence, two objects `a, b : B` are internally equivalent in
`B` if and only if `F.obj a` and `F.obj b` are internally equivalent in `C`. -/
theorem nonempty_equivalence_obj_iff (F : B ⥤ᵖ C) [F.IsLocalEquivalence] (a b : B) :
    Nonempty (F.obj a ≌ F.obj b) ↔ Nonempty (a ≌ b) := by
  refine ⟨fun ⟨eC⟩ ↦ ?_, fun ⟨e⟩ ↦ ⟨F.mapEquivalence e⟩⟩
  let f : a ⟶ b := (F.mapFunctor a b).objPreimage eC.hom
  let α : F.map f ≅ eC.hom := (F.mapFunctor a b).objObjPreimageIso eC.hom
  have : Bicategory.IsEquivalence (F.map f) := isEquivalence_of_iso α.symm
  have : Bicategory.IsEquivalence f := F.isEquivalence_of_map f
  exact ⟨Bicategory.IsEquivalence.asEquivalence f⟩

end MapEquivalence

section StrongTransPointwise

open scoped Pseudofunctor.StrongTrans

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {C : Type u₂} [Bicategory.{w₂, v₂} C]

private def mateIso {c d e f : C} {g : c ⟶ e} {h : d ⟶ f}
    (e₁ : c ≌ d) (e₂ : e ≌ f) (α : g ≫ e₂.hom ≅ e₁.hom ≫ h) :
    e₁.inv ≫ g ≅ h ≫ e₂.inv :=
  whiskerLeftIso e₁.inv
      ((ρ_ g).symm ≪≫ whiskerLeftIso g e₂.unit ≪≫ (α_ g e₂.hom e₂.inv).symm ≪≫
        whiskerRightIso α e₂.inv ≪≫ α_ e₁.hom h e₂.inv) ≪≫
    (α_ e₁.inv e₁.hom (h ≫ e₂.inv)).symm ≪≫
    whiskerRightIso e₁.counit (h ≫ e₂.inv) ≪≫
    λ_ (h ≫ e₂.inv)

private theorem mateIso_hom {c d e f : C} {g : c ⟶ e} {h : d ⟶ f}
    (e₁ : c ≌ d) (e₂ : e ≌ f) (α : g ≫ e₂.hom ≅ e₁.hom ≫ h) :
    (mateIso e₁ e₂ α).hom = mateEquiv e₁.adj e₂.adj α.hom := by
  rw [mateEquiv_apply']
  simp only [mateIso, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    whiskerLeft_comp, Equivalence.adj_unit, Equivalence.adj_counit]
  bicategory

private theorem mateEquiv_naturality {c d e f : C} {g₁ g₂ : c ⟶ e} {h₁ h₂ : d ⟶ f}
    {l₁ : c ⟶ d} {r₁ : d ⟶ c} {l₂ : e ⟶ f} {r₂ : f ⟶ e}
    (adj₁ : l₁ ⊣ r₁) (adj₂ : l₂ ⊣ r₂)
    (α : g₁ ≫ l₂ ⟶ l₁ ≫ h₁) (β : g₂ ≫ l₂ ⟶ l₁ ≫ h₂)
    (θ : g₁ ⟶ g₂) (φ : h₁ ⟶ h₂) (hnat : θ ▷ l₂ ≫ β = α ≫ l₁ ◁ φ) :
    r₁ ◁ θ ≫ mateEquiv adj₁ adj₂ β = mateEquiv adj₁ adj₂ α ≫ φ ▷ r₂ := by
  rw [mateEquiv_apply', mateEquiv_apply']
  calc r₁ ◁ θ ≫
        (𝟙 _ ⊗≫ r₁ ◁ g₂ ◁ adj₂.unit ⊗≫ r₁ ◁ β ▷ r₂ ⊗≫ adj₁.counit ▷ h₂ ▷ r₂ ⊗≫ 𝟙 _)
    _ = 𝟙 _ ⊗≫ r₁ ◁ (θ ▷ (𝟙 e) ≫ g₂ ◁ adj₂.unit) ⊗≫ r₁ ◁ β ▷ r₂ ⊗≫
          adj₁.counit ▷ h₂ ▷ r₂ ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ r₁ ◁ g₁ ◁ adj₂.unit ⊗≫ r₁ ◁ (θ ▷ l₂ ≫ β) ▷ r₂ ⊗≫
          adj₁.counit ▷ h₂ ▷ r₂ ⊗≫ 𝟙 _ := by rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ r₁ ◁ g₁ ◁ adj₂.unit ⊗≫ r₁ ◁ α ▷ r₂ ⊗≫
          ((r₁ ≫ l₁) ◁ φ ≫ adj₁.counit ▷ h₂) ▷ r₂ ⊗≫ 𝟙 _ := by rw [hnat]; bicategory
    _ = (𝟙 _ ⊗≫ r₁ ◁ g₁ ◁ adj₂.unit ⊗≫ r₁ ◁ α ▷ r₂ ⊗≫ adj₁.counit ▷ h₁ ▷ r₂ ⊗≫ 𝟙 _) ≫
          φ ▷ r₂ := by rw [whisker_exchange]; bicategory

private theorem mateIso_unit_naturality {c d e f : C} {g : c ⟶ e} {h : d ⟶ f}
    (e₁ : c ≌ d) (e₂ : e ≌ f) (α : g ≫ e₂.hom ≅ e₁.hom ≫ h) :
    g ◁ e₂.unit.hom ≫
        ((α_ g e₂.hom e₂.inv).inv ≫ α.hom ▷ e₂.inv ≫ (α_ e₁.hom h e₂.inv).hom ≫
          e₁.hom ◁ (mateIso e₁ e₂ α).inv ≫ (α_ e₁.hom e₁.inv g).inv) =
      ((ρ_ g).hom ≫ (λ_ g).inv) ≫ e₁.unit.hom ▷ g := by
  rw [← cancel_mono (α_ e₁.hom e₁.inv g).hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [← cancel_mono (e₁.hom ◁ (mateIso e₁ e₂ α).hom)]
  simp only [Category.assoc, whiskerLeft_inv_hom, Category.comp_id]
  rw [mateIso_hom, mateEquiv_apply']
  dsimp only [Equivalence.adj_unit, Equivalence.adj_counit]
  symm
  calc (ρ_ g).hom ≫ (λ_ g).inv ≫ e₁.unit.hom ▷ g ≫ (α_ e₁.hom e₁.inv g).hom ≫
        e₁.hom ◁ (𝟙 _ ⊗≫ e₁.inv ◁ g ◁ e₂.unit.hom ⊗≫ e₁.inv ◁ α.hom ▷ e₂.inv ⊗≫
          e₁.counit.hom ▷ h ▷ e₂.inv ⊗≫ 𝟙 _)
    _ = 𝟙 _ ⊗≫ (e₁.unit.hom ▷ (g ≫ 𝟙 e) ≫ (e₁.hom ≫ e₁.inv) ◁ g ◁ e₂.unit.hom) ⊗≫
          (e₁.hom ≫ e₁.inv) ◁ α.hom ▷ e₂.inv ⊗≫
          e₁.hom ◁ e₁.counit.hom ▷ (h ≫ e₂.inv) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ g ◁ e₂.unit.hom ⊗≫
          (e₁.unit.hom ▷ (g ≫ e₂.hom) ≫ (e₁.hom ≫ e₁.inv) ◁ α.hom) ▷ e₂.inv ⊗≫
          e₁.hom ◁ e₁.counit.hom ▷ (h ≫ e₂.inv) ⊗≫ 𝟙 _ := by rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ g ◁ e₂.unit.hom ⊗≫ α.hom ▷ e₂.inv ⊗≫
          leftZigzag e₁.unit.hom e₁.counit.hom ▷ (h ≫ e₂.inv) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; bicategory
    _ = g ◁ e₂.unit.hom ≫ (α_ g e₂.hom e₂.inv).inv ≫ α.hom ▷ e₂.inv ≫
          (α_ e₁.hom h e₂.inv).hom := by rw [e₁.left_triangle_hom]; bicategory

private theorem mateIso_counit_naturality {c d e f : C} {g : c ⟶ e} {h : d ⟶ f}
    (e₁ : c ≌ d) (e₂ : e ≌ f) (α : g ≫ e₂.hom ≅ e₁.hom ≫ h) :
    h ◁ e₂.counit.hom ≫ ((ρ_ h).hom ≫ (λ_ h).inv) =
      ((α_ h e₂.inv e₂.hom).inv ≫ (mateIso e₁ e₂ α).inv ▷ e₂.hom ≫ (α_ e₁.inv g e₂.hom).hom ≫
        e₁.inv ◁ α.hom ≫ (α_ e₁.inv e₁.hom h).inv) ≫ e₁.counit.hom ▷ h := by
  rw [← cancel_epi ((α_ h e₂.inv e₂.hom).hom)]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← cancel_epi ((mateIso e₁ e₂ α).hom ▷ e₂.hom), hom_inv_whiskerRight_assoc]
  rw [mateIso_hom, mateEquiv_apply']
  dsimp only [Equivalence.adj_unit, Equivalence.adj_counit]
  calc (𝟙 _ ⊗≫ e₁.inv ◁ g ◁ e₂.unit.hom ⊗≫ e₁.inv ◁ α.hom ▷ e₂.inv ⊗≫
          e₁.counit.hom ▷ h ▷ e₂.inv ⊗≫ 𝟙 _) ▷ e₂.hom ≫
        (α_ h e₂.inv e₂.hom).hom ≫ h ◁ e₂.counit.hom ≫ (ρ_ h).hom ≫ (λ_ h).inv
    _ = 𝟙 _ ⊗≫ e₁.inv ◁ g ◁ e₂.unit.hom ▷ e₂.hom ⊗≫
          e₁.inv ◁ α.hom ▷ e₂.inv ▷ e₂.hom ⊗≫
          (e₁.counit.hom ▷ (h ≫ e₂.inv ≫ e₂.hom) ≫ 𝟙 d ◁ h ◁ e₂.counit.hom) ⊗≫ 𝟙 _ := by
      bicategory
    _ = 𝟙 _ ⊗≫ e₁.inv ◁ g ◁ e₂.unit.hom ▷ e₂.hom ⊗≫
          e₁.inv ◁ (α.hom ▷ (e₂.inv ≫ e₂.hom) ≫ (e₁.hom ≫ h) ◁ e₂.counit.hom) ⊗≫
          e₁.counit.hom ▷ h := by rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ e₁.inv ◁ g ◁ leftZigzag e₂.unit.hom e₂.counit.hom ⊗≫
          e₁.inv ◁ α.hom ⊗≫ e₁.counit.hom ▷ h := by rw [← whisker_exchange]; bicategory
    _ = (α_ e₁.inv g e₂.hom).hom ≫ e₁.inv ◁ α.hom ≫ (α_ e₁.inv e₁.hom h).inv ≫
          e₁.counit.hom ▷ h := by rw [e₂.left_triangle_hom]; bicategory

@[reducible]
private def equivWithHom {a b : C} (e : a ≌ b) (f : a ⟶ b) (hf : e.hom = f) : a ≌ b where
  hom := f
  inv := e.inv
  unit := e.unit ≪≫ whiskerRightIso (eqToIso hf) e.inv
  counit := adjointifyCounit (e.unit ≪≫ whiskerRightIso (eqToIso hf) e.inv)
    (whiskerLeftIso e.inv (eqToIso hf.symm) ≪≫ e.counit)
  left_triangle := adjointifyCounit_left_triangle _ _

namespace StrongTrans

private def equivInvOfHomEq {F G : B ⥤ᵖ C} (σ : F ⟶ G)
    (e : ∀ a, F.obj a ≌ G.obj a) (h : ∀ a, (e a).hom = σ.app a) : G ⟶ F where
  app a := (e a).inv
  naturality {a b} f :=
    (mateIso (equivWithHom (e a) (σ.app a) (h a)) (equivWithHom (e b) (σ.app b) (h b))
      (σ.naturality f)).symm
  naturality_naturality {a b f g} θ := by
    let ea := equivWithHom (e a) (σ.app a) (h a)
    let eb := equivWithHom (e b) (σ.app b) (h b)
    change G.map₂ θ ▷ eb.inv ≫ (mateIso ea eb (σ.naturality g)).inv =
      (mateIso ea eb (σ.naturality f)).inv ≫ ea.inv ◁ F.map₂ θ
    rw [← cancel_epi (mateIso ea eb (σ.naturality f)).hom, Iso.hom_inv_id_assoc]
    rw [← cancel_mono (mateIso ea eb (σ.naturality g)).hom]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [mateIso_hom, mateIso_hom]
    exact (mateEquiv_naturality ea.adj eb.adj
      (σ.naturality f).hom (σ.naturality g).hom (F.map₂ θ) (G.map₂ θ)
      (σ.naturality_naturality θ)).symm
  naturality_id a := by
    let ea := equivWithHom (e a) (σ.app a) (h a)
    change (mateIso ea ea (σ.naturality (𝟙 a))).inv ≫ ea.inv ◁ (F.mapId a).hom =
      (G.mapId a).hom ▷ ea.inv ≫ (λ_ ea.inv).hom ≫ (ρ_ ea.inv).inv
    rw [← cancel_epi (mateIso ea ea (σ.naturality (𝟙 a))).hom, Iso.hom_inv_id_assoc, mateIso_hom]
    have hnat := mateEquiv_naturality ea.adj ea.adj
      ((λ_ ea.hom).hom ≫ (ρ_ ea.hom).inv) (σ.naturality (𝟙 a)).hom
      (F.mapId a).inv (G.mapId a).inv
      (by
        change (F.mapId a).inv ▷ σ.app a ≫ (σ.naturality (𝟙 a)).hom =
          ((λ_ (σ.app a)).hom ≫ (ρ_ (σ.app a)).inv) ≫ σ.app a ◁ (G.mapId a).inv
        rw [σ.naturality_id_hom]; simp)
    rw [mateEquiv_leftUnitor_hom_rightUnitor_inv] at hnat
    rw [← cancel_epi (ea.inv ◁ (F.mapId a).inv), ← Category.assoc, hnat]
    simp
  naturality_comp {a b c} f g := by
    let ea := equivWithHom (e a) (σ.app a) (h a)
    let eb := equivWithHom (e b) (σ.app b) (h b)
    let ec := equivWithHom (e c) (σ.app c) (h c)
    change (mateIso ea ec (σ.naturality (f ≫ g))).inv ≫ ea.inv ◁ (F.mapComp f g).hom =
      (G.mapComp f g).hom ▷ ec.inv ≫ (α_ (G.map f) (G.map g) ec.inv).hom ≫
        G.map f ◁ (mateIso eb ec (σ.naturality g)).inv ≫
        (α_ (G.map f) eb.inv (F.map g)).inv ≫
        (mateIso ea eb (σ.naturality f)).inv ▷ F.map g ≫
        (α_ ea.inv (F.map f) (F.map g)).hom
    have hnat := mateEquiv_naturality ea.adj ec.adj
      (leftAdjointSquare.vcomp (σ.naturality f).hom (σ.naturality g).hom)
      (σ.naturality (f ≫ g)).hom (F.mapComp f g).inv (G.mapComp f g).inv
      (by
        change (F.mapComp f g).inv ▷ σ.app c ≫ (σ.naturality (f ≫ g)).hom =
          leftAdjointSquare.vcomp (σ.naturality f).hom (σ.naturality g).hom ≫
            σ.app a ◁ (G.mapComp f g).inv
        rw [σ.naturality_comp_hom]; dsimp [leftAdjointSquare.vcomp]; simp)
    rw [mateEquiv_vcomp ea.adj eb.adj ec.adj] at hnat
    dsimp [rightAdjointSquare.vcomp] at hnat
    rw [← mateIso_hom ea ec, ← mateIso_hom ea eb, ← mateIso_hom eb ec] at hnat
    rw [← cancel_epi (mateIso ea ec (σ.naturality (f ≫ g))).hom, Iso.hom_inv_id_assoc]
    rw [← cancel_epi (ea.inv ◁ (F.mapComp f g).inv), ← Category.assoc, hnat]
    simp

/-- Construct an internal adjoint equivalence `F ≌ G` in the functor bicategory `B ⥤ᵖ C` from a
strong transformation `σ : F ⟶ G` together with a family of pointwise internal adjoint
equivalences `e a : F.obj a ≌ G.obj a` whose forward `1`-cells equal `σ.app a`. The inverse strong
transformation is assembled by mate conjugation along `(e a).adj`. -/
def equivOfApp {F G : B ⥤ᵖ C} (σ : F ⟶ G)
    (e : ∀ a, F.obj a ≌ G.obj a) (h : ∀ a, (e a).hom = σ.app a) : F ≌ G :=
  Bicategory.Equivalence.mkOfAdjointifyCounit
    (f := σ) (g := equivInvOfHomEq σ e h)
    (isoMk (fun a ↦ (equivWithHom (e a) (σ.app a) (h a)).unit)
      (fun {a b} f ↦ mateIso_unit_naturality
        (equivWithHom (e a) (σ.app a) (h a))
        (equivWithHom (e b) (σ.app b) (h b))
        (σ.naturality f)))
    (isoMk (fun a ↦ (equivWithHom (e a) (σ.app a) (h a)).counit)
      (fun {a b} f ↦ mateIso_counit_naturality
        (equivWithHom (e a) (σ.app a) (h a))
        (equivWithHom (e b) (σ.app b) (h b))
        (σ.naturality f)))

@[simp]
theorem equivOfApp_hom {F G : B ⥤ᵖ C} (σ : F ⟶ G)
    (e : ∀ a, F.obj a ≌ G.obj a) (h : ∀ a, (e a).hom = σ.app a) :
    (equivOfApp σ e h).hom = σ := by
  rw [equivOfApp]; rfl

@[simp]
theorem equivOfApp_inv_app {F G : B ⥤ᵖ C} (σ : F ⟶ G)
    (e : ∀ a, F.obj a ≌ G.obj a) (h : ∀ a, (e a).hom = σ.app a) (a : B) :
    (equivOfApp σ e h).inv.app a = (e a).inv := by
  rw [equivOfApp]; rfl

/-- Every component of an internal equivalence in the functor bicategory `B ⥤ᵖ C` is an internal
equivalence in `C`. -/
instance isEquivalence_app {F G : B ⥤ᵖ C} (σ : F ⟶ G) [Bicategory.IsEquivalence σ]
    (a : B) : Bicategory.IsEquivalence (σ.app a) :=
  (TauCeti.CategoryTheory.Pseudofunctor.eval C a).map_isEquivalence σ

/-- Every component of the forward strong transformation of `e : F ≌ G` is an internal
equivalence. -/
theorem isEquivalence_equiv_hom_app {F G : B ⥤ᵖ C} (e : F ≌ G) (a : B) :
    Bicategory.IsEquivalence (e.hom.app a) :=
  inferInstance

/-- Pointwise characterization of strong equivalences: a strong transformation `σ : F ⟶ G` in the
functor bicategory `B ⥤ᵖ C` is an internal equivalence if and only if every component
`σ.app a : F.obj a ⟶ G.obj a` is an internal equivalence in `C`. -/
theorem isEquivalence_iff {F G : B ⥤ᵖ C} (σ : F ⟶ G) :
    Bicategory.IsEquivalence σ ↔ ∀ a : B, Bicategory.IsEquivalence (σ.app a) :=
  ⟨fun _ ↦ isEquivalence_app σ,
    fun h ↦ Equivalence.isEquivalence_hom
      (equivOfApp σ (fun a ↦ @IsEquivalence.asEquivalence _ _ _ _ (σ.app a) (h a))
        (fun _ ↦ rfl))⟩

end StrongTrans

end StrongTransPointwise

section FunctorBicategoryCoherence

open scoped Pseudofunctor.StrongTrans

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {C : Type u₂} [Bicategory.{w₂, v₂} C]
  {D : Type u₃} [Bicategory.{w₃, v₃} D] {E : Type u₄} [Bicategory.{w₄, v₄} E]

/-- Left unitor strong transformation `(Pseudofunctor.id B).comp F ⟶ F` with identity
components. -/
@[expose] def idCompHom (F : B ⥤ᵖ C) : (Pseudofunctor.id B).comp F ⟶ F where
  app a := 𝟙 (F.obj a)
  naturality f := ρ_ (F.map f) ≪≫ (λ_ (F.map f)).symm
  naturality_naturality θ := rightUnitor_trans_leftUnitor_symm_naturality (F.map₂ θ)
  naturality_id a := by
    change (ρ_ (F.map (𝟙 a)) ≪≫ (λ_ (F.map (𝟙 a))).symm).hom ≫ 𝟙 (F.obj a) ◁ (F.mapId a).hom =
      (F.map₂ (𝟙 (𝟙 a)) ≫ (F.mapId a).hom) ▷ 𝟙 (F.obj a) ≫
        (λ_ (𝟙 (F.obj a))).hom ≫ (ρ_ (𝟙 (F.obj a))).inv
    simp
  naturality_comp f g := by
    change (ρ_ (F.map (f ≫ g)) ≪≫ (λ_ (F.map (f ≫ g))).symm).hom ≫
        𝟙 (F.obj _) ◁ (F.mapComp f g).hom =
      (F.map₂ (𝟙 (f ≫ g)) ≫ (F.mapComp f g).hom) ▷ 𝟙 (F.obj _) ≫
        (α_ (F.map f) (F.map g) (𝟙 (F.obj _))).hom ≫
        F.map f ◁ (ρ_ (F.map g) ≪≫ (λ_ (F.map g)).symm).hom ≫
        (α_ (F.map f) (𝟙 (F.obj _)) (F.map g)).inv ≫
        (ρ_ (F.map f) ≪≫ (λ_ (F.map f)).symm).hom ▷ F.map g ≫
        (α_ (𝟙 (F.obj _)) (F.map f) (F.map g)).hom
    simp

@[simp]
theorem idCompHom_app (F : B ⥤ᵖ C) (a : B) : (idCompHom F).app a = 𝟙 (F.obj a) := rfl

/-- Right unitor strong transformation `F.comp (Pseudofunctor.id C) ⟶ F` with identity
components. -/
@[expose] def compIdHom (F : B ⥤ᵖ C) : F.comp (Pseudofunctor.id C) ⟶ F where
  app a := 𝟙 (F.obj a)
  naturality f := ρ_ (F.map f) ≪≫ (λ_ (F.map f)).symm
  naturality_naturality θ := rightUnitor_trans_leftUnitor_symm_naturality (F.map₂ θ)
  naturality_id a := by
    change (ρ_ (F.map (𝟙 a)) ≪≫ (λ_ (F.map (𝟙 a))).symm).hom ≫ 𝟙 (F.obj a) ◁ (F.mapId a).hom =
      ((F.mapId a).hom ≫ 𝟙 (𝟙 (F.obj a))) ▷ 𝟙 (F.obj a) ≫
        (λ_ (𝟙 (F.obj a))).hom ≫ (ρ_ (𝟙 (F.obj a))).inv
    simp
  naturality_comp f g := by
    change (ρ_ (F.map (f ≫ g)) ≪≫ (λ_ (F.map (f ≫ g))).symm).hom ≫
        𝟙 (F.obj _) ◁ (F.mapComp f g).hom =
      ((F.mapComp f g).hom ≫ 𝟙 (F.map f ≫ F.map g)) ▷ 𝟙 (F.obj _) ≫
        (α_ (F.map f) (F.map g) (𝟙 (F.obj _))).hom ≫
        F.map f ◁ (ρ_ (F.map g) ≪≫ (λ_ (F.map g)).symm).hom ≫
        (α_ (F.map f) (𝟙 (F.obj _)) (F.map g)).inv ≫
        (ρ_ (F.map f) ≪≫ (λ_ (F.map f)).symm).hom ▷ F.map g ≫
        (α_ (𝟙 (F.obj _)) (F.map f) (F.map g)).hom
    simp

@[simp]
theorem compIdHom_app (F : B ⥤ᵖ C) (a : B) : (compIdHom F).app a = 𝟙 (F.obj a) := rfl

/-- Associator strong transformation `(F.comp G).comp H ⟶ F.comp (G.comp H)` with identity
components. -/
@[expose] def compAssocHom (F : B ⥤ᵖ C) (G : C ⥤ᵖ D) (H : D ⥤ᵖ E) :
    (F.comp G).comp H ⟶ F.comp (G.comp H) where
  app a := 𝟙 (H.obj (G.obj (F.obj a)))
  naturality f := ρ_ (H.map (G.map (F.map f))) ≪≫ (λ_ (H.map (G.map (F.map f)))).symm
  naturality_naturality θ :=
    rightUnitor_trans_leftUnitor_symm_naturality (H.map₂ (G.map₂ (F.map₂ θ)))
  naturality_id a := by
    change (ρ_ (H.map (G.map (F.map (𝟙 a)))) ≪≫ (λ_ (H.map (G.map (F.map (𝟙 a))))).symm).hom ≫
        𝟙 _ ◁ (H.map₂ (G.map₂ (F.mapId a).hom) ≫
          (H.map₂ (G.mapId (F.obj a)).hom ≫ (H.mapId (G.obj (F.obj a))).hom)) =
      (H.map₂ (G.map₂ (F.mapId a).hom ≫ (G.mapId (F.obj a)).hom) ≫
        (H.mapId (G.obj (F.obj a))).hom) ▷ 𝟙 _ ≫
        (λ_ (𝟙 _)).hom ≫ (ρ_ (𝟙 _)).inv
    simp
  naturality_comp f g := by
    change (ρ_ (H.map (G.map (F.map (f ≫ g)))) ≪≫
          (λ_ (H.map (G.map (F.map (f ≫ g))))).symm).hom ≫
        𝟙 _ ◁ (H.map₂ (G.map₂ (F.mapComp f g).hom) ≫
          (H.map₂ (G.mapComp (F.map f) (F.map g)).hom ≫
            (H.mapComp (G.map (F.map f)) (G.map (F.map g))).hom)) =
      (H.map₂ (G.map₂ (F.mapComp f g).hom ≫ (G.mapComp (F.map f) (F.map g)).hom) ≫
        (H.mapComp (G.map (F.map f)) (G.map (F.map g))).hom) ▷ 𝟙 _ ≫
        (α_ (H.map (G.map (F.map f))) (H.map (G.map (F.map g))) (𝟙 _)).hom ≫
        H.map (G.map (F.map f)) ◁
          (ρ_ (H.map (G.map (F.map g))) ≪≫ (λ_ (H.map (G.map (F.map g)))).symm).hom ≫
        (α_ (H.map (G.map (F.map f))) (𝟙 _) (H.map (G.map (F.map g)))).inv ≫
        (ρ_ (H.map (G.map (F.map f))) ≪≫ (λ_ (H.map (G.map (F.map f)))).symm).hom ▷
          H.map (G.map (F.map g)) ≫
        (α_ (𝟙 _) (H.map (G.map (F.map f))) (H.map (G.map (F.map g)))).hom
    simp

@[simp]
theorem compAssocHom_app (F : B ⥤ᵖ C) (G : C ⥤ᵖ D) (H : D ⥤ᵖ E) (a : B) :
    (compAssocHom F G H).app a = 𝟙 (H.obj (G.obj (F.obj a))) := rfl

/-- Right whiskering `F.comp Q ⟶ G.comp Q` of a strong transformation `η : F ⟶ G` along a
pseudofunctor `Q : C ⥤ᵖ D`. -/
@[expose] def whiskerRight {F G : B ⥤ᵖ C} (η : F ⟶ G) (Q : C ⥤ᵖ D) : F.comp Q ⟶ G.comp Q where
  app a := Q.map (η.app a)
  naturality f :=
    (Q.mapComp (F.map f) (η.app _)).symm ≪≫
      Q.map₂Iso (η.naturality f) ≪≫
      Q.mapComp (η.app _) (G.map f)
  naturality_naturality {a b f g} θ := by
    change Q.map₂ (F.map₂ θ) ▷ Q.map (η.app b) ≫
        ((Q.mapComp (F.map g) (η.app b)).inv ≫ Q.map₂ (η.naturality g).hom ≫
          (Q.mapComp (η.app a) (G.map g)).hom) =
      ((Q.mapComp (F.map f) (η.app b)).inv ≫ Q.map₂ (η.naturality f).hom ≫
        (Q.mapComp (η.app a) (G.map f)).hom) ≫
        Q.map (η.app a) ◁ Q.map₂ (G.map₂ θ)
    have h := congrArg Q.map₂ (η.naturality_naturality θ)
    simp only [PrelaxFunctor.map₂_comp, Q.map₂_whisker_right, Q.map₂_whisker_left,
      Category.assoc] at h
    rw [← cancel_epi (Q.mapComp (F.map f) (η.app b)).hom]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [reassoc_of% h]
    simp
  naturality_id a := by
    change ((Q.mapComp (F.map (𝟙 a)) (η.app a)).inv ≫ Q.map₂ (η.naturality (𝟙 a)).hom ≫
        (Q.mapComp (η.app a) (G.map (𝟙 a))).hom) ≫
        Q.map (η.app a) ◁ (Q.map₂ (G.mapId a).hom ≫ (Q.mapId (G.obj a)).hom) =
      (Q.map₂ (F.mapId a).hom ≫ (Q.mapId (F.obj a)).hom) ▷ Q.map (η.app a) ≫
        (λ_ (Q.map (η.app a))).hom ≫ (ρ_ (Q.map (η.app a))).inv
    rw [η.naturality_id_hom]
    simp only [PrelaxFunctor.map₂_comp, Q.map₂_whisker_right, Q.map₂_whisker_left,
      Q.map₂_left_unitor, whiskerLeft_comp, comp_whiskerRight, Category.assoc,
      Iso.inv_hom_id_assoc]
    rw [← cancel_mono (ρ_ (Q.map (η.app a))).hom]
    have hinv : Q.map₂ (G.mapId a).inv ≫ Q.map₂ (G.mapId a).hom = 𝟙 _ :=
      Q.map₂_inv_hom (G.mapId a)
    have hρ : Q.map₂ (ρ_ (η.app a)).inv ≫ (Q.mapComp (η.app a) (𝟙 (G.obj a))).hom ≫
        Q.map (η.app a) ◁ (Q.mapId (G.obj a)).hom ≫ (ρ_ (Q.map (η.app a))).hom = 𝟙 _ := by
      rw [← Q.map₂_right_unitor, ← PrelaxFunctor.map₂_comp, Iso.inv_hom_id, PrelaxFunctor.map₂_id]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [← whiskerLeft_comp_assoc (Q.map (η.app a)) (Q.map₂ (G.mapId a).inv), hinv]
    simp only [Bicategory.whiskerLeft_id, Category.id_comp, hρ, Category.comp_id]
  naturality_comp {a b c} f g := by
    change ((Q.mapComp (F.map (f ≫ g)) (η.app c)).inv ≫ Q.map₂ (η.naturality (f ≫ g)).hom ≫
        (Q.mapComp (η.app a) (G.map (f ≫ g))).hom) ≫
        Q.map (η.app a) ◁ (Q.map₂ (G.mapComp f g).hom ≫ (Q.mapComp (G.map f) (G.map g)).hom) =
      (Q.map₂ (F.mapComp f g).hom ≫ (Q.mapComp (F.map f) (F.map g)).hom) ▷ Q.map (η.app c) ≫
        (α_ (Q.map (F.map f)) (Q.map (F.map g)) (Q.map (η.app c))).hom ≫
        Q.map (F.map f) ◁
          ((Q.mapComp (F.map g) (η.app c)).inv ≫ Q.map₂ (η.naturality g).hom ≫
            (Q.mapComp (η.app b) (G.map g)).hom) ≫
        (α_ (Q.map (F.map f)) (Q.map (η.app b)) (Q.map (G.map g))).inv ≫
        ((Q.mapComp (F.map f) (η.app b)).inv ≫ Q.map₂ (η.naturality f).hom ≫
          (Q.mapComp (η.app a) (G.map f)).hom) ▷ Q.map (G.map g) ≫
        (α_ (Q.map (η.app a)) (Q.map (G.map f)) (Q.map (G.map g))).hom
    have hassoc_inv : Q.map₂ (α_ (F.map f) (η.app b) (G.map g)).inv =
        (Q.mapComp (F.map f) (η.app b ≫ G.map g)).hom ≫
        Q.map (F.map f) ◁ (Q.mapComp (η.app b) (G.map g)).hom ≫
        (α_ (Q.map (F.map f)) (Q.map (η.app b)) (Q.map (G.map g))).inv ≫
        (Q.mapComp (F.map f) (η.app b)).inv ▷ Q.map (G.map g) ≫
        (Q.mapComp (F.map f ≫ η.app b) (G.map g)).inv := by
      rw [← cancel_epi (Q.map₂ (α_ (F.map f) (η.app b) (G.map g)).hom),
        PrelaxFunctor.map₂_hom_inv, Q.map₂_associator]
      simp
    rw [η.naturality_comp_hom]
    simp only [PrelaxFunctor.map₂_comp, Q.map₂_whisker_left, Q.map₂_whisker_right,
      Q.map₂_associator, hassoc_inv, whiskerLeft_comp, comp_whiskerRight, Category.assoc,
      Iso.inv_hom_id_assoc]
    have hinv : Q.map₂ (G.mapComp f g).inv ≫ Q.map₂ (G.mapComp f g).hom = 𝟙 _ :=
      Q.map₂_inv_hom (G.mapComp f g)
    rw [← whiskerLeft_comp_assoc (Q.map (η.app a)) (Q.map₂ (G.mapComp f g).inv), hinv]
    simp

@[simp]
theorem whiskerRight_app {F G : B ⥤ᵖ C} (η : F ⟶ G) (Q : C ⥤ᵖ D) (a : B) :
    (whiskerRight η Q).app a = Q.map (η.app a) := rfl

/-- Left unitor equivalence `(Pseudofunctor.id B).comp F ≌ F` in the functor bicategory. -/
noncomputable def idCompEquiv (F : B ⥤ᵖ C) : (Pseudofunctor.id B).comp F ≌ F :=
  StrongTrans.equivOfApp (idCompHom F) (fun a ↦ Bicategory.Equivalence.id (F.obj a))
    (fun _ ↦ rfl)

/-- Right unitor equivalence `F.comp (Pseudofunctor.id C) ≌ F` in the functor bicategory. -/
noncomputable def compIdEquiv (F : B ⥤ᵖ C) : F.comp (Pseudofunctor.id C) ≌ F :=
  StrongTrans.equivOfApp (compIdHom F) (fun a ↦ Bicategory.Equivalence.id (F.obj a))
    (fun _ ↦ rfl)

/-- Associator equivalence `(F.comp G).comp H ≌ F.comp (G.comp H)` in the functor bicategory. -/
noncomputable def compAssocEquiv (F : B ⥤ᵖ C) (G : C ⥤ᵖ D) (H : D ⥤ᵖ E) :
    (F.comp G).comp H ≌ F.comp (G.comp H) :=
  StrongTrans.equivOfApp (compAssocHom F G H)
    (fun a ↦ Bicategory.Equivalence.id (H.obj (G.obj (F.obj a)))) (fun _ ↦ rfl)

/-- Whiskering an internal adjoint equivalence `e : F ≌ G` on the left by a pseudofunctor
`P : B ⥤ᵖ C` produces an internal adjoint equivalence `P.comp F ≌ P.comp G`. -/
noncomputable def whiskerLeftEquiv (P : B ⥤ᵖ C) {F G : C ⥤ᵖ D} (e : F ≌ G) :
    P.comp F ≌ P.comp G :=
  StrongTrans.equivOfApp (P.whiskerLeft e.hom)
    (fun a ↦ (TauCeti.CategoryTheory.Pseudofunctor.eval D (P.obj a)).mapEquivalence e)
    (fun _ ↦ rfl)

/-- Whiskering an internal adjoint equivalence `e : F ≌ G` on the right by a pseudofunctor
`Q : C ⥤ᵖ D` produces an internal adjoint equivalence `F.comp Q ≌ G.comp Q`. -/
noncomputable def whiskerRightEquiv {F G : B ⥤ᵖ C} (e : F ≌ G) (Q : C ⥤ᵖ D) :
    F.comp Q ≌ G.comp Q :=
  StrongTrans.equivOfApp (whiskerRight e.hom Q)
    (fun a ↦ Q.mapEquivalence
      ((TauCeti.CategoryTheory.Pseudofunctor.eval C a).mapEquivalence e)) (fun _ ↦ rfl)

@[simp]
theorem idCompEquiv_hom (F : B ⥤ᵖ C) : (idCompEquiv F).hom = idCompHom F :=
  StrongTrans.equivOfApp_hom _ _ _

@[simp]
theorem compIdEquiv_hom (F : B ⥤ᵖ C) : (compIdEquiv F).hom = compIdHom F :=
  StrongTrans.equivOfApp_hom _ _ _

@[simp]
theorem compAssocEquiv_hom (F : B ⥤ᵖ C) (G : C ⥤ᵖ D) (H : D ⥤ᵖ E) :
    (compAssocEquiv F G H).hom = compAssocHom F G H :=
  StrongTrans.equivOfApp_hom _ _ _

@[simp]
theorem whiskerLeftEquiv_hom (P : B ⥤ᵖ C) {F G : C ⥤ᵖ D} (e : F ≌ G) :
    (P.whiskerLeftEquiv e).hom = P.whiskerLeft e.hom :=
  StrongTrans.equivOfApp_hom _ _ _

@[simp]
theorem whiskerRightEquiv_hom {F G : B ⥤ᵖ C} (e : F ≌ G) (Q : C ⥤ᵖ D) :
    (whiskerRightEquiv e Q).hom = whiskerRight e.hom Q :=
  StrongTrans.equivOfApp_hom _ _ _

end FunctorBicategoryCoherence

end CategoryTheory.Pseudofunctor

namespace CategoryTheory

section LocallyDiscreteCharacterization

open Bicategory

/-- Transfer `[Nontrivial C]` to the locally discrete bicategory `LocallyDiscrete C`. -/
instance LocallyDiscrete.instNontrivial {C : Type u₁} [Nontrivial C] :
    Nontrivial (LocallyDiscrete C) :=
  LocallyDiscrete.locallyDiscreteEquiv.nontrivial

/-- A `1`-cell `f.toLoc` in `LocallyDiscrete C` is an internal equivalence if and only if the
underlying morphism `f` in `C` is an isomorphism. -/
theorem Bicategory.isEquivalence_toLoc_iff {C : Type u₁} [Category.{v₁} C] {a b : C}
    (f : a ⟶ b) : IsEquivalence f.toLoc ↔ IsIso f := by
  rw [isEquivalence_iff_exists_quasiInverse]
  constructor
  · rintro ⟨⟨g⟩, ⟨η⟩, ⟨ε⟩⟩
    exact ⟨g, congrArg Discrete.as (LocallyDiscrete.eq_of_hom η.inv),
      congrArg Discrete.as (LocallyDiscrete.eq_of_hom ε.hom)⟩
  · intro hf
    exact ⟨(inv f).toLoc, ⟨eqToIso (Discrete.ext (IsIso.hom_inv_id f).symm)⟩,
      ⟨eqToIso (Discrete.ext (IsIso.inv_hom_id f))⟩⟩

/-- Every functor `F : C ⥤ D` induces a locally faithful pseudofunctor between locally discrete
bicategories. -/
instance Functor.isLocallyFaithful_toPseudofunctor {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] (F : C ⥤ D) :
    F.toPseudofunctor.IsLocallyFaithful :=
  ⟨fun _ _ ↦ ⟨fun {_ _} η₁ η₂ _ ↦ Subsingleton.elim η₁ η₂⟩⟩

/-- For a functor `F : C ⥤ D`, `F.toPseudofunctor` is locally full if and only if `F` is faithful
as a functor of `1`-categories. -/
theorem Functor.isLocallyFull_toPseudofunctor_iff {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] (F : C ⥤ D) :
    F.toPseudofunctor.IsLocallyFull ↔ F.Faithful := by
  constructor
  · intro h
    refine ⟨fun {X Y} f₁ f₂ hmap ↦ ?_⟩
    have η := (F.toPseudofunctor.mapFunctor ⟨X⟩ ⟨Y⟩).preimage (eqToHom (Discrete.ext hmap))
    exact congrArg Discrete.as (LocallyDiscrete.eq_of_hom η)
  · intro h
    refine ⟨fun ⟨X⟩ ⟨Y⟩ ↦ ⟨fun {f g} θ ↦ ?_⟩⟩
    have hfg : f = g :=
      Discrete.ext (h.map_injective (congrArg Discrete.as (LocallyDiscrete.eq_of_hom θ)))
    exact ⟨eqToHom hfg, Subsingleton.elim _ _⟩

/-- For a functor `F : C ⥤ D`, `F.toPseudofunctor` is locally essentially surjective if and only if
`F` is full as a functor of `1`-categories. -/
theorem Functor.isLocallyEssSurj_toPseudofunctor_iff {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] (F : C ⥤ D) :
    F.toPseudofunctor.IsLocallyEssSurj ↔ F.Full := by
  constructor
  · intro h
    refine ⟨fun {X Y} g ↦ ?_⟩
    let f : LocallyDiscrete.mk X ⟶ LocallyDiscrete.mk Y :=
      (F.toPseudofunctor.mapFunctor ⟨X⟩ ⟨Y⟩).objPreimage ⟨g⟩
    let iso : F.toPseudofunctor.map f ≅ ⟨g⟩ :=
      (F.toPseudofunctor.mapFunctor ⟨X⟩ ⟨Y⟩).objObjPreimageIso ⟨g⟩
    exact ⟨f.as, congrArg Discrete.as (LocallyDiscrete.eq_of_hom iso.hom)⟩
  · intro h
    refine ⟨fun ⟨X⟩ ⟨Y⟩ ↦ ⟨fun ⟨g⟩ ↦ ?_⟩⟩
    exact ⟨⟨F.preimage g⟩, ⟨eqToIso (Discrete.ext (F.map_preimage g))⟩⟩

end LocallyDiscreteCharacterization

end CategoryTheory

namespace CategoryTheory.Bicategory

section InternalEquivalenceWitnesses

/-- Positive and negative `[Nontrivial]` witness carrier: the locally discrete bicategory on the
product of the additive monoid `ℕ` (as a one-object category) with the two-object discrete category
`Discrete (Fin 2)`. -/
abbrev NatShiftTwoBicategory : Type :=
  LocallyDiscrete (SingleObj (Multiplicative ℕ) × Discrete (Fin 2))

/-- `NatShiftTwoBicategory` is nontrivial (`(⋆, 0) ≠ (⋆, 1)`). -/
scoped instance instNontrivialNatShiftTwoBicategory : Nontrivial NatShiftTwoBicategory := by
  have : Nontrivial (SingleObj (Multiplicative ℕ) × Discrete (Fin 2)) :=
    ⟨(SingleObj.star (Multiplicative ℕ), ⟨0⟩), (SingleObj.star (Multiplicative ℕ), ⟨1⟩),
      fun h ↦ by
        have h01 : (0 : Fin 2) = 1 := congrArg (fun p ↦ p.2.as) h
        omega⟩
  infer_instance

/-- The shift endomorphism `(1, id)` at object `(⋆, 0)` in `NatShiftTwoBicategory`. -/
def natShiftEndo :
    LocallyDiscrete.mk (SingleObj.star (Multiplicative ℕ), Discrete.mk (0 : Fin 2)) ⟶
      LocallyDiscrete.mk (SingleObj.star (Multiplicative ℕ), Discrete.mk (0 : Fin 2)) :=
  Quiver.Hom.toLoc
    ((Multiplicative.ofAdd (1 : ℕ), 𝟙 (Discrete.mk (0 : Fin 2))) :
      (SingleObj.star (Multiplicative ℕ), Discrete.mk (0 : Fin 2)) ⟶
        (SingleObj.star (Multiplicative ℕ), Discrete.mk (0 : Fin 2)))

/-- Non-vacuity witness: the identity `1`-cell on `[Nontrivial]` `NatShiftTwoBicategory` is an
internal equivalence, whereas the shift `1`-cell `natShiftEndo` is not an internal equivalence. -/
theorem not_isEquivalence_natShiftEndo :
    ¬ IsEquivalence natShiftEndo := by
  rw [natShiftEndo, isEquivalence_toLoc_iff]
  rintro ⟨⟨g₁, _⟩, hfg, _⟩
  have h1 : Multiplicative.toAdd (g₁ : Multiplicative ℕ) + 1 = 0 :=
    congrArg (fun p : (SingleObj.star (Multiplicative ℕ), Discrete.mk (0 : Fin 2)) ⟶
      (SingleObj.star (Multiplicative ℕ), Discrete.mk (0 : Fin 2)) ↦
        Multiplicative.toAdd (p.1 : Multiplicative ℕ)) hfg
  omega

/-- Positive and negative `[Nontrivial]` witnesses for `Bicategory.IsEquivalence` on
`NatShiftTwoBicategory`. -/
theorem exists_isEquivalence_and_not_natShiftTwoBicategory :
    (∃ (x : NatShiftTwoBicategory) (f : x ⟶ x), IsEquivalence f) ∧
      ∃ (x : NatShiftTwoBicategory) (f : x ⟶ x), ¬ IsEquivalence f :=
  let x₀ : NatShiftTwoBicategory :=
    LocallyDiscrete.mk (SingleObj.star (Multiplicative ℕ), Discrete.mk (0 : Fin 2))
  ⟨⟨x₀, 𝟙 x₀, inferInstance⟩, ⟨x₀, natShiftEndo, not_isEquivalence_natShiftEndo⟩⟩

end InternalEquivalenceWitnesses

end CategoryTheory.Bicategory
