/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.Quandle.Iteration
public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.CategoryTheory.ConcreteCategory.Forget

import PaperLib.Algebra.Quandle.HomQuandle
import Mathlib.CategoryTheory.ConcreteCategory.EpiMono

/-!
# Concrete Category of Quandles and Group-to-Quandle Functors

This module defines the bundled concrete category `Quandle.QuandleCat` of quandles and quandle
homomorphisms (`ShelfHom`), establishes the mutually inverse equivalence between categorical
isomorphisms in `Quandle.QuandleCat` and `ShelfEquiv`, proves that `forget QuandleCat` reflects
isomorphisms and characterizes categorical isomorphisms and monomorphisms, and constructs the
iteration endofunctors `iterFunctor n` together with the group-to-quandle functors `conjFunctor`,
`conjNFunctor n`, and `coreFunctor` and the natural isomorphism
`conjNFunctor n ≅ conjFunctor ⋙ iterFunctor n`.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `Quandle.QuandleCat`, `Quandle.QuandleCat.instCoeSort`, `Quandle.QuandleCat.of`,
  `Quandle.QuandleCat.Hom`, `Quandle.QuandleCat.instCategory`,
  `Quandle.QuandleCat.instConcreteCategory`, `Quandle.QuandleCat.Hom.hom`,
  `Quandle.QuandleCat.ofHom`, `Quandle.QuandleCat.instInhabited`: concrete category of quandles
  and quandle homomorphisms.
* `ShelfEquiv.toQuandleCatIso`, `CategoryTheory.Iso.toQuandleEquiv`: mutually inverse bridge
  between categorical isomorphisms in `Quandle.QuandleCat` and `ShelfEquiv`.
* `Quandle.QuandleCat.iterFunctor`, `Quandle.QuandleCat.conjFunctor`,
  `Quandle.QuandleCat.conjNFunctor`, `Quandle.QuandleCat.coreFunctor`,
  `Quandle.QuandleCat.conjNFunctorIso`: iteration endofunctors on `Quandle.QuandleCat`,
  conjugation and core functors from `GrpCat`, and natural decomposition of `n`-fold conjugation.

## Main results

* `Quandle.QuandleCat.of_def`, `Quandle.QuandleCat.Hom.hom_def`, `Quandle.QuandleCat.hom_ext`,
  `Quandle.QuandleCat.hom_id`, `Quandle.QuandleCat.hom_comp`, `Quandle.QuandleCat.hom_ofHom`,
  `Quandle.QuandleCat.ofHom_hom`, `Quandle.QuandleCat.ofHom_id`,
  `Quandle.QuandleCat.ofHom_comp`: `ConcreteCategory` projection, extensionality, and identity
  laws for `Quandle.QuandleCat`.
* `Quandle.toQuandleEquiv_toQuandleCatIso`, `Quandle.toQuandleCatIso_toQuandleEquiv`,
  `Quandle.QuandleCat.instReflectsIsomorphismsForget`, `Quandle.QuandleCat.isIso_iff_bijective`,
  `Quandle.QuandleCat.mono_iff_injective`: round-trip cancellation for isomorphisms and
  equivalences, reflection of isomorphisms by `forget QuandleCat`, and characterizations of
  isomorphisms as bijections and monomorphisms as injections.
* `Quandle.QuandleCat.iterFunctor_obj`, `Quandle.QuandleCat.iterFunctor_map_hom`,
  `Quandle.QuandleCat.conjFunctor_obj`, `Quandle.QuandleCat.conjFunctor_map_hom`,
  `Quandle.QuandleCat.conjNFunctor_obj`, `Quandle.QuandleCat.conjNFunctor_map_hom`,
  `Quandle.QuandleCat.coreFunctor_obj`, `Quandle.QuandleCat.coreFunctor_map_hom`,
  `Quandle.QuandleCat.conjNFunctorIso_hom_app`, `Quandle.QuandleCat.conjNFunctorIso_inv_app`:
  object, morphism, and component evaluation laws for the iteration, conjugation, and core
  functors and `conjNFunctorIso`.

## References

* [D. Joyce, *A classifying invariant of knots, the knot quandle*][Joyce1982] (1982), Journal of
  Pure and Applied Algebra 23(1), 37--65, doi:10.1016/0022-4049(82)90077-9.
* [R. Fenn and C. Rourke, *Racks and links in codimension two*][FennRourke1992] (1992), Journal of
  Knot Theory and its Ramifications 1(4), 343--406, doi:10.1142/s0218216592000203, MR1194995.
* S. Mac Lane, *Categories for the Working Mathematician* (1998), Graduate Texts in Mathematics 5,
  Ch. I and Ch. IV, doi:10.1007/978-1-4757-4721-8, ISBN 978-0-387-98403-2, MR1712872.
* Pedro Lopes, Manpreet Singh, *Constructing an infinite family of quandles from a quandle*,
  arXiv:2211.13360 (2022) (source licensed under CC BY 4.0).

## Tags

quandle, rack, concrete category, forgetful functor, conjugation functor, core quandle, iteration
-/

public section

universe v

open CategoryTheory
open scoped Quandles

/-! ### Concrete Category `Quandle.QuandleCat` -/

namespace Quandle

/-- Bundled category of quandles and quandle homomorphisms (`ShelfHom`). -/
structure QuandleCat : Type (v + 1) where
  /-- The underlying carrier type. -/
  carrier : Type v
  /-- Quandle structure on `carrier`. -/
  [instQuandle : Quandle carrier]

attribute [instance] QuandleCat.instQuandle

namespace QuandleCat

section Basic

/-- Coercion from an object of `Quandle.QuandleCat` to its underlying type. -/
instance instCoeSort : CoeSort QuandleCat.{v} (Type v) := ⟨QuandleCat.carrier⟩

attribute [coe] QuandleCat.carrier

/-- Bundle a type `Q` equipped with `[Quandle Q]` as an object of `Quandle.QuandleCat`. -/
abbrev of (Q : Type v) [Quandle Q] : QuandleCat.{v} := ⟨Q⟩

/-- Carrier-projection identity `(of Q : Type v) = Q`. -/
theorem of_def (Q : Type v) [Quandle Q] : (of Q : Type v) = Q := rfl

/-- Bundled quandle morphisms in `Quandle.QuandleCat`. -/
@[ext] structure Hom (A B : QuandleCat.{v}) where
  /-- Construct a morphism from a `ShelfHom`. -/
  mk ::
  /-- The underlying `ShelfHom`. -/
  hom' : A →◃ B

/-- Category structure on `Quandle.QuandleCat` via identity and composition of `ShelfHom`s. -/
instance instCategory : Category QuandleCat.{v} where
  Hom := Hom
  id A := ⟨ShelfHom.id A⟩
  comp f g := ⟨g.hom'.comp f.hom'⟩

/-- Concrete category structure on `Quandle.QuandleCat` with `ShelfHom` morphisms. -/
instance instConcreteCategory : ConcreteCategory QuandleCat.{v} (fun A B ↦ A →◃ B) where
  hom := Hom.hom'
  ofHom := Hom.mk

/-- Extract the underlying `ShelfHom` from a morphism in `Quandle.QuandleCat`. -/
abbrev Hom.hom {A B : QuandleCat.{v}} (f : Hom A B) : A →◃ B :=
  ConcreteCategory.hom (C := QuandleCat.{v}) f

/-- Definitional unfolding of `Hom.hom` as the structure field `Hom.hom'`. -/
theorem Hom.hom_def {A B : QuandleCat.{v}} (f : Hom A B) : f.hom = f.hom' := rfl

/-- Package a `ShelfHom` as a morphism in `Quandle.QuandleCat`. -/
abbrev ofHom {A B : Type v} [Quandle A] [Quandle B] (f : A →◃ B) :
    of A ⟶ of B := ConcreteCategory.ofHom (C := QuandleCat.{v}) f

/-- Two morphisms in `Quandle.QuandleCat` are equal if their underlying `ShelfHom`s agree. -/
@[ext] theorem hom_ext {A B : QuandleCat.{v}} {f g : A ⟶ B} (hf : f.hom = g.hom) : f = g :=
  Hom.ext hf

/-- The underlying `ShelfHom` of the identity morphism in `Quandle.QuandleCat` is
`ShelfHom.id`. -/
@[simp, grind =] theorem hom_id (A : QuandleCat.{v}) :
    (𝟙 A : A ⟶ A).hom = ShelfHom.id A := rfl

/-- The underlying `ShelfHom` of a composite in `Quandle.QuandleCat` is the composite
`ShelfHom`. -/
@[simp, grind =] theorem hom_comp {A B C : QuandleCat.{v}} (f : A ⟶ B) (g : B ⟶ C) :
    (f ≫ g).hom = g.hom.comp f.hom := rfl

/-- Extracting `hom` from `ofHom f` recovers `f`. -/
@[simp, grind =] theorem hom_ofHom {A B : Type v} [Quandle A] [Quandle B]
    (f : A →◃ B) : (ofHom f).hom = f := rfl

/-- Re-packaging `f.hom` via `ofHom` recovers `f`. -/
@[simp, grind =] theorem ofHom_hom {A B : QuandleCat.{v}} (f : A ⟶ B) : ofHom f.hom = f := rfl

/-- Packaging `ShelfHom.id A` via `ofHom` yields `𝟙 (of A)`. -/
@[simp, grind =] theorem ofHom_id (A : Type v) [Quandle A] :
    ofHom (ShelfHom.id A) = 𝟙 (of A) := rfl

/-- Packaging a composition of `ShelfHom`s via `ofHom` yields categorical composition. -/
@[simp, grind =] theorem ofHom_comp {A B C : Type v} [Quandle A] [Quandle B]
    [Quandle C] (f : A →◃ B) (g : B →◃ C) :
    ofHom (g.comp f) = ofHom f ≫ ofHom g := rfl

/-- Default object `of PUnit` in `Quandle.QuandleCat`. -/
instance instInhabited : Inhabited QuandleCat.{v} := ⟨of PUnit.{v + 1}⟩

end Basic

end QuandleCat

end Quandle

/-! ### Categorical Isomorphism Bridge with `ShelfEquiv` -/

namespace ShelfEquiv

section QuandleCatIso

variable {A B : Type v} [Quandle A] [Quandle B]

/-- Build an isomorphism in `Quandle.QuandleCat` from a `ShelfEquiv`. -/
@[expose] def toQuandleCatIso (e : A ≃◃ B) :
    Quandle.QuandleCat.of A ≅ Quandle.QuandleCat.of B where
  hom := Quandle.QuandleCat.ofHom e.toShelfHom
  inv := Quandle.QuandleCat.ofHom e.symm.toShelfHom
  hom_inv_id := Quandle.QuandleCat.hom_ext <| DFunLike.ext _ _ e.symm_apply_apply
  inv_hom_id := Quandle.QuandleCat.hom_ext <| DFunLike.ext _ _ e.apply_symm_apply

/-- Forward morphism of `e.toQuandleCatIso` is `Quandle.QuandleCat.ofHom e.toShelfHom`. -/
@[simp] theorem toQuandleCatIso_hom (e : A ≃◃ B) :
    e.toQuandleCatIso.hom = Quandle.QuandleCat.ofHom e.toShelfHom := rfl

/-- Inverse morphism of `e.toQuandleCatIso` is `Quandle.QuandleCat.ofHom e.symm.toShelfHom`. -/
@[simp] theorem toQuandleCatIso_inv (e : A ≃◃ B) :
    e.toQuandleCatIso.inv = Quandle.QuandleCat.ofHom e.symm.toShelfHom := rfl

end QuandleCatIso

end ShelfEquiv

namespace CategoryTheory.Iso

/-- Build a `ShelfEquiv` from an isomorphism in `Quandle.QuandleCat`. -/
@[expose] def toQuandleEquiv {A B : Quandle.QuandleCat.{v}} (i : A ≅ B) : A ≃◃ B where
  toFun := i.hom.hom
  invFun := i.inv.hom
  left_inv := DFunLike.congr_fun (congrArg Quandle.QuandleCat.Hom.hom i.hom_inv_id)
  right_inv := DFunLike.congr_fun (congrArg Quandle.QuandleCat.Hom.hom i.inv_hom_id)
  map_act' := i.hom.hom.map_act

/-- Evaluation of `i.toQuandleEquiv` at `a` equals `i.hom a`. -/
@[simp] theorem toQuandleEquiv_apply {A B : Quandle.QuandleCat.{v}} (i : A ≅ B)
    (a : A) : i.toQuandleEquiv a = i.hom a := rfl

/-- Evaluation of `i.toQuandleEquiv.symm` at `b` equals `i.inv b`. -/
@[simp] theorem toQuandleEquiv_symm_apply {A B : Quandle.QuandleCat.{v}} (i : A ≅ B)
    (b : B) : i.toQuandleEquiv.symm b = i.inv b := rfl

end CategoryTheory.Iso

namespace Quandle

/-- Converting a `ShelfEquiv` to a `QuandleCat` isomorphism and back recovers it. -/
@[simp] theorem toQuandleEquiv_toQuandleCatIso {A B : Type v} [Quandle A] [Quandle B]
    (e : A ≃◃ B) : e.toQuandleCatIso.toQuandleEquiv = e :=
  ShelfEquiv.ext fun _ ↦ rfl

/-- Converting a `QuandleCat` isomorphism to a `ShelfEquiv` and back recovers it. -/
@[simp] theorem toQuandleCatIso_toQuandleEquiv {A B : QuandleCat.{v}} (i : A ≅ B) :
    i.toQuandleEquiv.toQuandleCatIso = i :=
  CategoryTheory.Iso.ext <| QuandleCat.hom_ext <| DFunLike.ext _ _ fun _ ↦ rfl

/-! ### Reflection of Isomorphisms, Monomorphisms, and Group-to-Quandle Functors -/

namespace QuandleCat

section Forget

/-- `forget QuandleCat` reflects isomorphisms. -/
instance instReflectsIsomorphismsForget : (forget QuandleCat.{v}).ReflectsIsomorphisms where
  reflects f _ :=
    (ShelfEquiv.ofBijective f.hom
      ((CategoryTheory.isIso_iff_bijective ((forget QuandleCat.{v}).map f)).mp inferInstance)
      ).toQuandleCatIso.isIso_hom

/-- A morphism in `Quandle.QuandleCat` is an isomorphism iff its underlying map is bijective. -/
theorem isIso_iff_bijective {A B : QuandleCat.{v}} (f : A ⟶ B) :
    IsIso f ↔ Function.Bijective f :=
  ConcreteCategory.isIso_iff_bijective f

/-- A morphism in `Quandle.QuandleCat` is a monomorphism iff its underlying map is injective. -/
theorem mono_iff_injective {A B : QuandleCat.{v}} (f : A ⟶ B) :
    Mono f ↔ Function.Injective f := by
  refine ⟨fun hf x y hxy ↦ ?_, fun hf ↦ ConcreteCategory.mono_of_injective f hf⟩
  let c₁ : of (Shelf.Trivial PUnit.{v + 1}) ⟶ A := ofHom (Quandle.constHom _ A x)
  let c₂ : of (Shelf.Trivial PUnit.{v + 1}) ⟶ A := ofHom (Quandle.constHom _ A y)
  have hc : c₁ = c₂ := (cancel_mono f).mp <| hom_ext <| DFunLike.ext _ _ fun _ ↦ hxy
  exact DFunLike.congr_fun (congrArg Hom.hom hc) (Shelf.Trivial.ofVal PUnit.unit)

end Forget

section Functors

/-- The `n`-th iteration endofunctor `Q ↦ Quandle.Iter n Q` on `Quandle.QuandleCat`. -/
@[expose] def iterFunctor (n : ℤ) : QuandleCat.{v} ⥤ QuandleCat.{v} where
  obj Q := of (Iter n Q)
  map f := ofHom (Iter.map n f.hom)
  map_id _ := hom_ext (Iter.map_id n)
  map_comp f g := hom_ext (Iter.map_comp n g.hom f.hom)

/-- Object action of `Quandle.QuandleCat.iterFunctor n`. -/
@[simp, grind =] theorem iterFunctor_obj (n : ℤ) (Q : QuandleCat.{v}) :
    (iterFunctor.{v} n).obj Q = of (Iter n Q) := rfl

/-- Morphism action of `Quandle.QuandleCat.iterFunctor n`. -/
@[simp, grind =] theorem iterFunctor_map_hom (n : ℤ) {P Q : QuandleCat.{v}} (f : P ⟶ Q) :
    ((iterFunctor.{v} n).map f).hom = Iter.map n f.hom := rfl

/-- The conjugation quandle functor `G ↦ Quandle.Conj G` from `GrpCat` to `Quandle.QuandleCat`. -/
@[expose] def conjFunctor : GrpCat.{v} ⥤ QuandleCat.{v} where
  obj G := of (Conj G)
  map f := ofHom (Conj.map f.hom)
  map_id _ := hom_ext (DFunLike.ext _ _ fun _ ↦ rfl)
  map_comp _ _ := hom_ext (DFunLike.ext _ _ fun _ ↦ rfl)

/-- Object action of `Quandle.QuandleCat.conjFunctor`. -/
@[simp, grind =] theorem conjFunctor_obj (G : GrpCat.{v}) :
    conjFunctor.{v}.obj G = of (Conj G) := rfl

/-- Morphism action of `Quandle.QuandleCat.conjFunctor`. -/
@[simp, grind =] theorem conjFunctor_map_hom {G H : GrpCat.{v}} (f : G ⟶ H) :
    (conjFunctor.{v}.map f).hom = Conj.map f.hom := rfl

/-- The `n`-fold conjugation quandle functor `G ↦ Quandle.ConjN n G` from `GrpCat` to
`Quandle.QuandleCat`. -/
@[expose] def conjNFunctor (n : ℤ) : GrpCat.{v} ⥤ QuandleCat.{v} where
  obj G := of (ConjN n G)
  map f := ofHom (ConjN.map n f.hom)
  map_id _ := hom_ext (ConjN.map_id n)
  map_comp f g := hom_ext (ConjN.map_comp n g.hom f.hom)

/-- Object action of `Quandle.QuandleCat.conjNFunctor n`. -/
@[simp, grind =] theorem conjNFunctor_obj (n : ℤ) (G : GrpCat.{v}) :
    (conjNFunctor.{v} n).obj G = of (ConjN n G) := rfl

/-- Morphism action of `Quandle.QuandleCat.conjNFunctor n`. -/
@[simp, grind =] theorem conjNFunctor_map_hom (n : ℤ) {G H : GrpCat.{v}} (f : G ⟶ H) :
    ((conjNFunctor.{v} n).map f).hom = ConjN.map n f.hom := rfl

/-- The Takasaki--Joyce core quandle functor `G ↦ Quandle.Core G` from `GrpCat` to
`Quandle.QuandleCat`. -/
@[expose] def coreFunctor : GrpCat.{v} ⥤ QuandleCat.{v} where
  obj G := of (Core G)
  map f := ofHom (Core.map f.hom)
  map_id _ := hom_ext Core.map_id
  map_comp f g := hom_ext (Core.map_comp g.hom f.hom)

/-- Object action of `Quandle.QuandleCat.coreFunctor`. -/
@[simp, grind =] theorem coreFunctor_obj (G : GrpCat.{v}) :
    coreFunctor.{v}.obj G = of (Core G) := rfl

/-- Morphism action of `Quandle.QuandleCat.coreFunctor`. -/
@[simp, grind =] theorem coreFunctor_map_hom {G H : GrpCat.{v}} (f : G ⟶ H) :
    (coreFunctor.{v}.map f).hom = Core.map f.hom := rfl

/-- Natural isomorphism `conjNFunctor n ≅ conjFunctor ⋙ iterFunctor n` factoring `n`-fold
conjugation through `n`-fold quandle iteration. -/
@[expose] def conjNFunctorIso (n : ℤ) :
    conjNFunctor.{v} n ≅ conjFunctor.{v} ⋙ iterFunctor.{v} n :=
  NatIso.ofComponents (fun G ↦ (Iter.conjEquivConjN n G).symm.toQuandleCatIso)
    fun _ ↦ hom_ext (DFunLike.ext _ _ fun _ ↦ rfl)

/-- Forward component of `Quandle.QuandleCat.conjNFunctorIso n` at `G : GrpCat`. -/
@[simp] theorem conjNFunctorIso_hom_app (n : ℤ) (G : GrpCat.{v}) :
    (conjNFunctorIso.{v} n).hom.app G =
      ofHom (Iter.conjEquivConjN n G).symm.toShelfHom := rfl

/-- Inverse component of `Quandle.QuandleCat.conjNFunctorIso n` at `G : GrpCat`. -/
@[simp] theorem conjNFunctorIso_inv_app (n : ℤ) (G : GrpCat.{v}) :
    (conjNFunctorIso.{v} n).inv.app G =
      ofHom (Iter.conjEquivConjN n G).toShelfHom := rfl

end Functors

end QuandleCat

end Quandle

end
