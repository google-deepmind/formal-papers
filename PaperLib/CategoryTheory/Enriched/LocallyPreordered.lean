/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.CategoryTheory.Generator.Basic
public import Mathlib.CategoryTheory.Products.Associator
public import Mathlib.Order.Category.PartOrd
public import Mathlib.Order.Category.Preord

/-!
# Locally Preordered Categories, Duals, Functors, Strict 2-Categories, and Smash Composition

A *locally preordered category* (`CategoryTheory.LocallyPreordered`) is a category `C` equipped with
a `Preorder` on every hom-type `P ⟶ Q` such that morphism composition is monotone on both the left
and the right. Locally preordered categories sit at the intersection of `Preord`-enriched category
theory and thin strict `2`-category theory.

This module develops:
1. **Locally preordered categories and monotone composition maps**
   (`CategoryTheory.LocallyPreordered`, `CategoryTheory.LocallyPreordered.comp_mono`,
   `CategoryTheory.LocallyPreordered.precompOrderHom`,
   `CategoryTheory.LocallyPreordered.postcompOrderHom`,
   `CategoryTheory.LocallyPreordered.compOrderHom`): two-sided monotonicity of composition and
   bundled `OrderHom`s for precomposition, postcomposition, and joint composition.
2. **Enriched covariant hom-functors into `Preord`**
   (`CategoryTheory.LocallyPreordered.preordCoyonedaObj`,
   `CategoryTheory.LocallyPreordered.faithful_preordCoyonedaObj_of_isSeparator`): the functor
   `C ⥤ Preord.{v}` sending `x ↦ Preord.of (s ⟶ x)` and postcomposing morphisms, together with
   faithfulness whenever `s` is a separator in `C`.
3. **Induced strict `2`-category structure** (`CategoryTheory.LocallyPreorderedBicat`,
   `CategoryTheory.instBicategoryLocallyPreorderedBicat`,
   `CategoryTheory.instStrictBicategoryLocallyPreorderedBicat`): type synonym equipping any locally
   preordered category `C` with `Category`, `Bicategory`, and `Bicategory.Strict` instances whose
   `2`-morphisms `f ⟶ g` come from `Preorder.smallCategory (a ⟶ b)`.
4. **Initial-adjoined preorder categories and order factorization**
   (`CategoryTheory.WithInitial.identHom`, `CategoryTheory.WithInitial.identHom_comp`,
   `CategoryTheory.WithInitial.identHom_comp_homOfLE`,
   `CategoryTheory.WithInitial.nonempty_hom_of_iff`,
   `CategoryTheory.WithInitial.exists_identHom_comp_eq_iff`): unique identifying morphisms
   `WithInitial.star ⟶ WithInitial.of x` and equivalence between `x ≤ y` and factorization of
   identifying morphisms in `WithInitial X`.
5. **Pointed smash-composition bifunctor on initial-adjoined hom-categories**
   (`CategoryTheory.LocallyPreordered.withInitialComp`,
   `CategoryTheory.LocallyPreordered.withInitialComp_assoc_obj`,
   `CategoryTheory.LocallyPreordered.withInitialComp_assoc_map`,
   `CategoryTheory.LocallyPreordered.withInitialComp_assoc`): the bifunctor
   `WithInitial (a ⟶ b) × WithInitial (b ⟶ c) ⥤ WithInitial (a ⟶ c)` treating `WithInitial.star` as
   an absorbing initial basepoint and satisfying strict associativity on objects and morphisms.
6. **Pointwise locally preordered structures on `Preord` and `PartOrd`**
   (`Preord.instPreorderHom`, `Preord.instLocallyPreordered`,
   `CategoryTheory.LocallyPreordered.preord_nat_strict_comp_mono`,
   `PartOrd.instPartialOrderHom`, `PartOrd.instLocallyPreordered`,
   `CategoryTheory.LocallyPreordered.exists_lt_hom_partOrd_bool`): pointwise orders on monotone
   maps in `Preord.{u}` and `PartOrd.{u}` with concrete non-degeneracy witnesses.
7. **Discrete locally preordered categories and horizontal, vertical, and double duals**
   (`CategoryTheory.DiscreteLocallyPreordered`, `CategoryTheory.instLocallyPreorderedOp`,
   `CategoryTheory.VertDual`, `CategoryTheory.DoubleDual`): discrete equality partial orders on any
   category and duality reversing arrow direction and/or hom-set orderings.
8. **Lax, oplax, and strict functors** (`CategoryTheory.LocallyPreordered.LaxFunctor`,
   `CategoryTheory.LocallyPreordered.OplaxFunctor`,
   `CategoryTheory.LocallyPreordered.StrictFunctor`,
   `CategoryTheory.LocallyPreordered.StrictFunctor.ofLaxOplax`): lax, oplax, and strict functors
   between locally preordered categories, identity and composition, and antisymmetry equivalence
   when target hom-orders are antisymmetric.

## References

* F. Borceux, *Handbook of Categorical Algebra: Volume 1, Basic Category Theory*, Encyclopedia of
  Mathematics and its Applications, vol. 50, Cambridge University Press, 1994,
  doi:10.1017/CBO9780511525858, ISBN 0-521-44178-1.
* G. M. Kelly, *Basic Concepts of Enriched Category Theory*, London Mathematical Society Lecture
  Note Series, vol. 64, Cambridge University Press, 1982, ISBN 0-521-28702-2.
* M. Wand, *Fixed-point constructions in order-enriched categories*, Theoretical Computer Science
  8 (1979), no. 1, 13–30, doi:10.1016/0304-3975(79)90053-7.
* S. Lack, *A 2-Categories Companion*, in *Towards Higher Categories*, IMA Volumes in Mathematics
  and its Applications, vol. 152, Springer, 2010, pp. 105–191, doi:10.1007/978-1-4419-1524-5_4.
* Vincent Abbott, Gioele Zardini, *Diagrammatic Negative Information*, arXiv:2404.03224 (2024)
  (source licensed under CC BY 4.0).
## Tags

locally preordered category, locally ordered category, order-enriched category, strict
2-category, lax functor, oplax functor, strict functor, vertical dual
-/

public section

universe v u

namespace CategoryTheory

/-! ### 1. Locally Preordered Categories and Monotone Composition Maps -/

/-- A *locally preordered category* is a category `C` equipped with a `Preorder` on each hom-type
`P ⟶ Q` such that morphism composition `f ≫ g` is monotone in both the left and right arguments. -/
class LocallyPreordered (C : Type u) [Category.{v} C] where
  /-- The preorder on each hom-type `P ⟶ Q`. -/
  homPreorder : ∀ P Q : C, Preorder (P ⟶ Q) := by infer_instance
  /-- Postcomposition with any morphism `g : Q ⟶ R` preserves inequality on `P ⟶ Q`. -/
  comp_mono_left : ∀ {P Q R : C} {f₁ f₂ : P ⟶ Q}, f₁ ≤ f₂ → ∀ (g : Q ⟶ R), f₁ ≫ g ≤ f₂ ≫ g
  /-- Precomposition with any morphism `f : P ⟶ Q` preserves inequality on `Q ⟶ R`. -/
  comp_mono_right : ∀ {P Q R : C} (f : P ⟶ Q) {g₁ g₂ : Q ⟶ R}, g₁ ≤ g₂ → f ≫ g₁ ≤ f ≫ g₂

attribute [instance_reducible, instance] LocallyPreordered.homPreorder

namespace LocallyPreordered

section MonotoneComposition

variable {C : Type u} [Category.{v} C] [LocallyPreordered C]

/-- Joint monotonicity of composition in a locally preordered category: `f₁ ≤ f₂` and `g₁ ≤ g₂`
imply `f₁ ≫ g₁ ≤ f₂ ≫ g₂`. -/
@[gcongr]
theorem comp_mono {P Q R : C} {f₁ f₂ : P ⟶ Q} {g₁ g₂ : Q ⟶ R}
    (hf : f₁ ≤ f₂) (hg : g₁ ≤ g₂) : f₁ ≫ g₁ ≤ f₂ ≫ g₂ :=
  (comp_mono_left hf g₁).trans (comp_mono_right f₂ hg)

/-- Bundled monotone map `(b ⟶ c) →o (a ⟶ c)` given by precomposing with `f : a ⟶ b`. -/
@[expose]
def precompOrderHom {a b : C} (f : a ⟶ b) (c : C) : (b ⟶ c) →o (a ⟶ c) where
  toFun g := f ≫ g
  monotone' _ _ hg := comp_mono_right f hg

/-- Definitional formula for `LocallyPreordered.precompOrderHom`. -/
theorem precompOrderHom_def {a b : C} (f : a ⟶ b) (c : C) :
    precompOrderHom f c = ⟨fun g ↦ f ≫ g, fun _ _ hg ↦ comp_mono_right f hg⟩ := rfl

@[simp, grind =]
theorem precompOrderHom_apply {a b : C} (f : a ⟶ b) (c : C) (g : b ⟶ c) :
    precompOrderHom f c g = f ≫ g := rfl

/-- Precomposing with `𝟙 a` yields the identity `OrderHom` on `a ⟶ c`. -/
@[simp, grind =]
theorem precompOrderHom_id (a c : C) :
    precompOrderHom (𝟙 a) c = OrderHom.id := by
  ext g
  simp

/-- Contravariant functoriality of `LocallyPreordered.precompOrderHom` with respect to composition
in the first variable. -/
@[simp, grind =]
theorem precompOrderHom_comp {a b b' : C} (f : a ⟶ b) (f' : b ⟶ b') (c : C) :
    precompOrderHom (f ≫ f') c = (precompOrderHom f c).comp (precompOrderHom f' c) := by
  ext g
  simp

/-- Bundled monotone map `(a ⟶ b) →o (a ⟶ c)` given by postcomposing with `g : b ⟶ c`. -/
@[expose]
def postcompOrderHom (a : C) {b c : C} (g : b ⟶ c) : (a ⟶ b) →o (a ⟶ c) where
  toFun f := f ≫ g
  monotone' _ _ hf := comp_mono_left hf g

/-- Definitional formula for `LocallyPreordered.postcompOrderHom`. -/
theorem postcompOrderHom_def (a : C) {b c : C} (g : b ⟶ c) :
    postcompOrderHom a g = ⟨fun f ↦ f ≫ g, fun _ _ hf ↦ comp_mono_left hf g⟩ := rfl

@[simp, grind =]
theorem postcompOrderHom_apply (a : C) {b c : C} (g : b ⟶ c) (f : a ⟶ b) :
    postcompOrderHom a g f = f ≫ g := rfl

/-- Postcomposing with `𝟙 b` yields the identity `OrderHom` on `a ⟶ b`. -/
@[simp, grind =]
theorem postcompOrderHom_id (a b : C) :
    postcompOrderHom a (𝟙 b) = OrderHom.id := by
  ext f
  simp

/-- Covariant functoriality of `LocallyPreordered.postcompOrderHom` with respect to composition in
the second variable. -/
@[simp, grind =]
theorem postcompOrderHom_comp (a : C) {b c d : C} (g : b ⟶ c) (h : c ⟶ d) :
    postcompOrderHom a (g ≫ h) = (postcompOrderHom a h).comp (postcompOrderHom a g) := by
  ext f
  simp

/-- Bundled monotone composition map `(a ⟶ b) × (b ⟶ c) →o (a ⟶ c)` sending `(f, g) ↦ f ≫ g`. -/
@[expose]
def compOrderHom (a b c : C) : (a ⟶ b) × (b ⟶ c) →o (a ⟶ c) where
  toFun p := p.1 ≫ p.2
  monotone' _ _ h := comp_mono h.1 h.2

/-- Definitional formula for `LocallyPreordered.compOrderHom`. -/
theorem compOrderHom_def (a b c : C) :
    compOrderHom a b c = ⟨fun p ↦ p.1 ≫ p.2, fun _ _ h ↦ comp_mono h.1 h.2⟩ := rfl

@[simp, grind =]
theorem compOrderHom_apply (a b c : C) (p : (a ⟶ b) × (b ⟶ c)) :
    compOrderHom a b c p = p.1 ≫ p.2 := rfl

/-! ### 2. Enriched Covariant Hom-Functors into `Preord` -/

/-- Enriched covariant hom-functor `C ⥤ Preord.{v}` represented by `s : C`, mapping an object `x`
to `Preord.of (s ⟶ x)` and a morphism `m : x ⟶ y` to `postcompOrderHom s m`. -/
@[expose]
def preordCoyonedaObj (s : C) : C ⥤ Preord.{v} where
  obj x := Preord.of (s ⟶ x)
  map m := Preord.ofHom (postcompOrderHom s m)
  map_id _ := by
    ext f
    simp
  map_comp _ _ := by
    ext f
    simp

/-- Definitional formula for `LocallyPreordered.preordCoyonedaObj`. -/
theorem preordCoyonedaObj_def (s : C) :
    preordCoyonedaObj s =
      { obj := fun x ↦ Preord.of (s ⟶ x)
        map := fun m ↦ Preord.ofHom (postcompOrderHom s m)
        map_id := fun _ ↦ by ext f; simp
        map_comp := fun _ _ ↦ by ext f; simp } := rfl

@[simp, grind =]
theorem preordCoyonedaObj_obj (s x : C) :
    (preordCoyonedaObj s).obj x = Preord.of (s ⟶ x) := rfl

@[simp, grind =]
theorem preordCoyonedaObj_map (s : C) {x y : C} (m : x ⟶ y) :
    (preordCoyonedaObj s).map m = Preord.ofHom (postcompOrderHom s m) := rfl

/-- If `s : C` is a separator (`IsSeparator s`), then the enriched covariant hom-functor
`LocallyPreordered.preordCoyonedaObj s : C ⥤ Preord.{v}` is faithful. -/
theorem faithful_preordCoyonedaObj_of_isSeparator {s : C} (hs : IsSeparator s) :
    (preordCoyonedaObj s).Faithful where
  map_injective {_ _} {f g} hfg :=
    hs.def f g fun h ↦ congrArg (fun φ ↦ φ.hom h) hfg

end MonotoneComposition

end LocallyPreordered

/-! ### 3. Induced Strict 2-Category of a Locally Preordered Category -/

/-- Type synonym equipping a locally preordered category `C` with its induced strict `2`-category
(`Bicategory` + `Bicategory.Strict`) structure, whose `1`-morphisms `a ⟶ b` are morphisms of `C` and
whose `2`-morphisms `f ⟶ g` witness `f ≤ g` via `Preorder.smallCategory (a ⟶ b)`. -/
@[expose]
def LocallyPreorderedBicat (C : Type u) : Type u := C

namespace LocallyPreorderedBicat

/-- View an object of `C` as an object of `LocallyPreorderedBicat C`. -/
@[expose]
def of {C : Type u} (x : C) : LocallyPreorderedBicat C := x

/-- View an object of `LocallyPreorderedBicat C` as an object of `C`. -/
@[expose]
def as {C : Type u} (x : LocallyPreorderedBicat C) : C := x

/-- Canonical bijection between `C` and `LocallyPreorderedBicat C`. -/
@[expose]
def equiv (C : Type u) : C ≃ LocallyPreorderedBicat C where
  toFun := of
  invFun := as
  left_inv _ := rfl
  right_inv _ := rfl

/-- Definitional formula for `LocallyPreorderedBicat.equiv`. -/
theorem equiv_def (C : Type u) :
    equiv C = ⟨of, as, fun _ ↦ rfl, fun _ ↦ rfl⟩ := rfl

@[simp, grind =]
theorem equiv_apply {C : Type u} (x : C) : equiv C x = of x := rfl

@[simp, grind =]
theorem equiv_symm_apply {C : Type u} (x : LocallyPreorderedBicat C) :
    (equiv C).symm x = x.as := rfl

@[simp, grind =]
theorem as_of {C : Type u} (x : C) : (of x).as = x := rfl

@[simp, grind =]
theorem of_as {C : Type u} (x : LocallyPreorderedBicat C) : of x.as = x := rfl

/-- `LocallyPreorderedBicat C` inherits `Inhabited` from `C`. -/
instance instInhabited (C : Type u) [Inhabited C] : Inhabited (LocallyPreorderedBicat C) :=
  ⟨of default⟩

end LocallyPreorderedBicat

/-- Category structure on `LocallyPreorderedBicat C` inherited directly from `C`. -/
instance instCategoryLocallyPreorderedBicat (C : Type u) [Category.{v} C] :
    Category.{v} (LocallyPreorderedBicat C) :=
  inferInstanceAs (Category.{v} C)

/-- Locally preordered structure on `LocallyPreorderedBicat C` inherited from `C`. -/
instance instLocallyPreorderedLocallyPreorderedBicat (C : Type u) [Category.{v} C]
    [LocallyPreordered C] : LocallyPreordered (LocallyPreorderedBicat C) :=
  inferInstanceAs (LocallyPreordered C)

/-- Induced `Bicategory` structure on `LocallyPreorderedBicat C`: `1`-morphisms are `a ⟶ b`,
`2`-morphisms `f ⟶ g` come from `Preorder.smallCategory (a ⟶ b)` (`ULift (PLift (f ≤ g))`), left and
right whiskerings are given by right and left monotonicity of composition, and unitors and
associators are induced by `eqToIso`. -/
instance instBicategoryLocallyPreorderedBicat (C : Type u) [Category.{v} C]
    [LocallyPreordered C] : Bicategory.{v, v} (LocallyPreorderedBicat C) where
  toCategoryStruct := (instCategoryLocallyPreorderedBicat C).toCategoryStruct
  homCategory a b := Preorder.smallCategory (a ⟶ b)
  whiskerLeft {_ _ _} f {_ _} η :=
    homOfLE (LocallyPreordered.comp_mono_right (C := LocallyPreorderedBicat C) f (leOfHom η))
  whiskerRight {_ _ _} {_ _} η h :=
    homOfLE (LocallyPreordered.comp_mono_left (C := LocallyPreorderedBicat C) (leOfHom η) h)
  associator f g h := eqToIso (Category.assoc (obj := LocallyPreorderedBicat C) f g h)
  leftUnitor f := eqToIso (Category.id_comp (obj := LocallyPreorderedBicat C) f)
  rightUnitor f := eqToIso (Category.comp_id (obj := LocallyPreorderedBicat C) f)
  whiskerLeft_id := by intros; exact Subsingleton.elim _ _
  whiskerLeft_comp := by intros; exact Subsingleton.elim _ _
  id_whiskerLeft := by intros; exact Subsingleton.elim _ _
  comp_whiskerLeft := by intros; exact Subsingleton.elim _ _
  id_whiskerRight := by intros; exact Subsingleton.elim _ _
  comp_whiskerRight := by intros; exact Subsingleton.elim _ _
  whiskerRight_id := by intros; exact Subsingleton.elim _ _
  whiskerRight_comp := by intros; exact Subsingleton.elim _ _
  whisker_assoc := by intros; exact Subsingleton.elim _ _
  whisker_exchange := by intros; exact Subsingleton.elim _ _
  pentagon := by intros; exact Subsingleton.elim _ _
  triangle := by intros; exact Subsingleton.elim _ _

/-- The induced bicategory `LocallyPreorderedBicat C` of a locally preordered category `C` is a
strict `2`-category (`Bicategory.Strict`). -/
instance instStrictBicategoryLocallyPreorderedBicat (C : Type u) [Category.{v} C]
    [LocallyPreordered C] : Bicategory.Strict (LocallyPreorderedBicat C) where
  id_comp f := Category.id_comp (obj := LocallyPreorderedBicat C) f
  comp_id f := Category.comp_id (obj := LocallyPreorderedBicat C) f
  assoc f g h := Category.assoc (obj := LocallyPreorderedBicat C) f g h
  leftUnitor_eqToIso _ := rfl
  rightUnitor_eqToIso _ := rfl
  associator_eqToIso _ _ _ := rfl

namespace LocallyPreorderedBicat

section TwoCells

open Bicategory

variable {C : Type u} [Category.{v} C] [LocallyPreordered C]

/-- Existence of a `2`-morphism `f ⟶ g` in `LocallyPreorderedBicat C` is equivalent to `f ≤ g`. -/
@[simp, grind =]
theorem nonempty_twoHom_iff {a b : LocallyPreorderedBicat C} {f g : a ⟶ b} :
    Nonempty (f ⟶ g) ↔ f ≤ g :=
  ⟨fun ⟨η⟩ ↦ leOfHom η, fun h ↦ ⟨homOfLE h⟩⟩

/-- Formula for left whiskering in `LocallyPreorderedBicat C`. -/
theorem whiskerLeft_eq {a b c : LocallyPreorderedBicat C} (f : a ⟶ b) {g h : b ⟶ c}
    (η : g ⟶ h) :
    f ◁ η = homOfLE (LocallyPreordered.comp_mono_right (C := LocallyPreorderedBicat C) f
      (leOfHom η)) := rfl

/-- Formula for right whiskering in `LocallyPreorderedBicat C`. -/
theorem whiskerRight_eq {a b c : LocallyPreorderedBicat C} {f g : a ⟶ b} (η : f ⟶ g)
    (h : b ⟶ c) :
    η ▷ h = homOfLE (LocallyPreordered.comp_mono_left (C := LocallyPreorderedBicat C) (leOfHom η)
      h) := rfl

/-- Formula for the associator in `LocallyPreorderedBicat C`. -/
theorem associator_eq {a b c d : LocallyPreorderedBicat C}
    (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    α_ f g h = eqToIso (Category.assoc (obj := LocallyPreorderedBicat C) f g h) := rfl

/-- Formula for the left unitor in `LocallyPreorderedBicat C`. -/
theorem leftUnitor_eq {a b : LocallyPreorderedBicat C} (f : a ⟶ b) :
    λ_ f = eqToIso (Category.id_comp (obj := LocallyPreorderedBicat C) f) := rfl

/-- Formula for the right unitor in `LocallyPreorderedBicat C`. -/
theorem rightUnitor_eq {a b : LocallyPreorderedBicat C} (f : a ⟶ b) :
    ρ_ f = eqToIso (Category.comp_id (obj := LocallyPreorderedBicat C) f) := rfl

end TwoCells

end LocallyPreorderedBicat

/-! ### 4. Initial-Adjoined Preorder Categories and Order Factorization -/

namespace WithInitial

section GeneralCategory

variable {X : Type u} [Category.{v} X]

/-- The unique identifying morphism from the adjoined initial object `WithInitial.star` to
`WithInitial.of x`. -/
@[expose]
def identHom (x : X) : (WithInitial.star : WithInitial X) ⟶ WithInitial.of x :=
  PUnit.unit

/-- Definitional formula for `WithInitial.identHom`. -/
theorem identHom_def (x : X) :
    identHom x = (PUnit.unit : (WithInitial.star : WithInitial X) ⟶ WithInitial.of x) := rfl

/-- Evaluation of `WithInitial.incl` on objects gives `WithInitial.of`. -/
@[scoped simp, scoped grind =]
theorem incl_obj (x : X) : (incl : X ⥤ WithInitial X).obj x = of x := rfl

/-- Postcomposing `WithInitial.identHom x` with any `t : WithInitial.of x ⟶ WithInitial.of y`
yields `WithInitial.identHom y`. -/
@[simp, grind =]
theorem identHom_comp {x y : X} (t : WithInitial.of x ⟶ WithInitial.of y) :
    identHom x ≫ t = identHom y :=
  rfl

/-- If `X` is a thin category (`Quiver.IsThin X`), then every hom-type in `WithInitial X` is a
`Subsingleton`. -/
scoped instance instSubsingletonHomOfIsThin [Quiver.IsThin X] (U V : WithInitial X) :
    Subsingleton (U ⟶ V) :=
  match U, V with
  | .of x, .of y => inferInstanceAs (Subsingleton (x ⟶ y))
  | .of _, .star => inferInstanceAs (Subsingleton PEmpty)
  | .star, .of _ => inferInstanceAs (Subsingleton PUnit)
  | .star, .star => inferInstanceAs (Subsingleton PUnit)

end GeneralCategory

section PreorderCategory

variable {X : Type u} [Preorder X]

/-- In the initial-adjoined preorder category `WithInitial X`, postcomposing
`WithInitial.identHom x` with the included inequality morphism `WithInitial.incl.map (homOfLE h)`
yields `WithInitial.identHom y`. -/
theorem identHom_comp_homOfLE {x y : X} (h : x ≤ y) :
    identHom x ≫ WithInitial.incl.map (homOfLE h) = identHom y :=
  identHom_comp (WithInitial.incl.map (homOfLE h))

/-- In `WithInitial X` for a preordered type `X`, the hom-type `WithInitial.of x ⟶ WithInitial.of y`
is nonempty if and only if `x ≤ y`. -/
theorem nonempty_hom_of_iff {x y : X} :
    Nonempty (WithInitial.of x ⟶ WithInitial.of y) ↔ x ≤ y :=
  ⟨fun ⟨t⟩ ↦ leOfHom (WithInitial.down t), fun h ↦ ⟨WithInitial.incl.map (homOfLE h)⟩⟩

/-- Order-factorization in `WithInitial X`: for a preordered type `X`, an inequality `x ≤ y` holds
if and only if there exists a morphism `t : WithInitial.of x ⟶ WithInitial.of y` factoring the
identifying morphisms via `WithInitial.identHom x ≫ t = WithInitial.identHom y`. -/
theorem exists_identHom_comp_eq_iff {x y : X} :
    (∃ t : WithInitial.of x ⟶ WithInitial.of y, identHom x ≫ t = identHom y) ↔ x ≤ y :=
  ⟨fun ⟨t, _⟩ ↦ leOfHom (WithInitial.down t),
   fun h ↦ ⟨WithInitial.incl.map (homOfLE h), identHom_comp _⟩⟩

end PreorderCategory

end WithInitial

/-! ### 5. Pointed Smash-Composition Bifunctor on Initial-Adjoined Hom-Categories -/

namespace LocallyPreordered

section SmashComposition

open scoped WithInitial

variable {C : Type u} [Category.{v} C] [LocallyPreordered C]

private theorem isThin_hom (a b : C) : Quiver.IsThin (a ⟶ b) :=
  fun _ _ ↦ Preorder.subsingleton_hom _ _

/-- Pointed smash-composition bifunctor
`WithInitial (a ⟶ b) × WithInitial (b ⟶ c) ⥤ WithInitial (a ⟶ c)` on initial-adjoined
hom-categories of a locally preordered category `C`. Pairs `(WithInitial.of f, WithInitial.of g)`
compose to `WithInitial.of (f ≫ g)`, while any pair containing `WithInitial.star` maps to
`WithInitial.star`. -/
@[expose]
def withInitialComp (a b c : C) :
    WithInitial (a ⟶ b) × WithInitial (b ⟶ c) ⥤ WithInitial (a ⟶ c) where
  obj p :=
    match p.1, p.2 with
    | .of f, .of g => .of (f ≫ g)
    | .star, _ => .star
    | .of _, .star => .star
  map {p₁ p₂} m :=
    match p₁, p₂, m with
    | (.of _, .of _), (.of _, .of _), m =>
        WithInitial.incl.map
          (homOfLE (comp_mono (leOfHom (WithInitial.down m.1)) (leOfHom (WithInitial.down m.2))))
    | (.of _, .of _), (.star, _), m => (WithInitial.false_of_to_star m.1).elim
    | (.of _, .of _), (.of _, .star), m => (WithInitial.false_of_to_star m.2).elim
    | (.star, _), (.of _, .of _), _ => PUnit.unit
    | (.star, _), (.star, _), _ => PUnit.unit
    | (.star, _), (.of _, .star), _ => PUnit.unit
    | (.of _, .star), (.of _, .of _), _ => PUnit.unit
    | (.of _, .star), (.star, _), _ => PUnit.unit
    | (.of _, .star), (.of _, .star), _ => PUnit.unit
  map_id _ := by
    have : Quiver.IsThin (a ⟶ c) := fun _ _ ↦ Preorder.subsingleton_hom _ _
    exact Subsingleton.elim _ _
  map_comp _ _ := by
    have : Quiver.IsThin (a ⟶ c) := fun _ _ ↦ Preorder.subsingleton_hom _ _
    exact Subsingleton.elim _ _

/-- Definitional formula for the object map of `LocallyPreordered.withInitialComp` on a pair
`(X, Y)`. -/
theorem withInitialComp_def (a b c : C) (X : WithInitial (a ⟶ b)) (Y : WithInitial (b ⟶ c)) :
    (withInitialComp a b c).obj (X, Y) =
      match X, Y with
      | .of f, .of g => .of (f ≫ g)
      | .star, _ => .star
      | .of _, .star => .star := rfl

/-- Object action of `LocallyPreordered.withInitialComp` on a pair of included morphisms
`(WithInitial.of f, WithInitial.of g)`. -/
@[simp, grind =]
theorem withInitialComp_obj_of_of (a b c : C) (f : a ⟶ b) (g : b ⟶ c) :
    (withInitialComp a b c).obj (WithInitial.of f, WithInitial.of g) =
      WithInitial.of (f ≫ g) := rfl

/-- Absorbing left-basepoint action of `LocallyPreordered.withInitialComp` on
`(WithInitial.star, Y)`. -/
@[simp, grind =]
theorem withInitialComp_obj_star_left (a b c : C) (Y : WithInitial (b ⟶ c)) :
    (withInitialComp a b c).obj (WithInitial.star, Y) = WithInitial.star := rfl

/-- Absorbing right-basepoint action of `LocallyPreordered.withInitialComp` on
`(X, WithInitial.star)`. -/
@[simp, grind =]
theorem withInitialComp_obj_star_right (a b c : C) (X : WithInitial (a ⟶ b)) :
    (withInitialComp a b c).obj (X, WithInitial.star) = WithInitial.star := by
  cases X <;> rfl

/-- Action of `LocallyPreordered.withInitialComp` on a product morphism
`Prod.mkHom (WithInitial.incl.map (homOfLE hf)) (WithInitial.incl.map (homOfLE hg))`. -/
@[simp, grind =]
theorem withInitialComp_map_incl_homOfLE (a b c : C) {f₁ f₂ : a ⟶ b} {g₁ g₂ : b ⟶ c}
    (hf : f₁ ≤ f₂) (hg : g₁ ≤ g₂) :
    (withInitialComp a b c).map
        (Prod.mkHom (WithInitial.incl.map (homOfLE hf)) (WithInitial.incl.map (homOfLE hg))) =
      WithInitial.incl.map (homOfLE (comp_mono hf hg)) :=
  rfl

/-- Action of `LocallyPreordered.withInitialComp` on a pair of identifying morphisms
`Prod.mkHom (WithInitial.identHom f) (WithInitial.identHom g)` produces
`WithInitial.identHom (f ≫ g)`. -/
@[simp, grind =]
theorem withInitialComp_map_identHom (a b c : C) (f : a ⟶ b) (g : b ⟶ c) :
    (withInitialComp a b c).map (Prod.mkHom (WithInitial.identHom f) (WithInitial.identHom g)) =
      WithInitial.identHom (f ≫ g) :=
  rfl

/-- Strict associativity of `LocallyPreordered.withInitialComp` on objects `((X, Y), Z)` and
`(X, (Y, Z))`. -/
theorem withInitialComp_assoc_obj (a b c d : C)
    (X : WithInitial (a ⟶ b)) (Y : WithInitial (b ⟶ c)) (Z : WithInitial (c ⟶ d)) :
    (withInitialComp a c d).obj ((withInitialComp a b c).obj (X, Y), Z) =
      (withInitialComp a b d).obj (X, (withInitialComp b c d).obj (Y, Z)) := by
  cases X <;> cases Y <;> cases Z <;> simp

/-- Strict associativity of `LocallyPreordered.withInitialComp` on morphisms `((m₁, m₂), m₃)` and
`(m₁, (m₂, m₃))`. -/
theorem withInitialComp_assoc_map (a b c d : C)
    {X₁ X₂ : WithInitial (a ⟶ b)} {Y₁ Y₂ : WithInitial (b ⟶ c)} {Z₁ Z₂ : WithInitial (c ⟶ d)}
    (m₁ : X₁ ⟶ X₂) (m₂ : Y₁ ⟶ Y₂) (m₃ : Z₁ ⟶ Z₂) :
    (withInitialComp a c d).map
        (Prod.mkHom ((withInitialComp a b c).map (Prod.mkHom m₁ m₂)) m₃) =
      eqToHom (withInitialComp_assoc_obj a b c d X₁ Y₁ Z₁) ≫
        (withInitialComp a b d).map
          (Prod.mkHom m₁ ((withInitialComp b c d).map (Prod.mkHom m₂ m₃))) ≫
        eqToHom (withInitialComp_assoc_obj a b c d X₂ Y₂ Z₂).symm := by
  have := isThin_hom a d
  exact Subsingleton.elim _ _

/-- Functor-level strict associativity of `LocallyPreordered.withInitialComp` across composable
quadruples `(a, b, c, d)` in `C`, comparing `((X, Y), Z)` and `(X, (Y, Z))` simultaneously on both
objects and morphisms along `CategoryTheory.prod.associator`. -/
theorem withInitialComp_assoc (a b c d : C) :
    (withInitialComp a b c).prod (𝟭 (WithInitial (c ⟶ d))) ⋙ withInitialComp a c d =
      prod.associator (WithInitial (a ⟶ b)) (WithInitial (b ⟶ c)) (WithInitial (c ⟶ d)) ⋙
        (𝟭 (WithInitial (a ⟶ b))).prod (withInitialComp b c d) ⋙ withInitialComp a b d := by
  have := isThin_hom a d
  refine CategoryTheory.Functor.ext (fun p ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
  exact withInitialComp_assoc_obj a b c d p.1.1 p.1.2 p.2

end SmashComposition

end LocallyPreordered

end CategoryTheory

/-! ### 6. Concrete Pointwise Order on `Preord` and Non-Vacuity Benchmark -/

namespace Preord

open CategoryTheory

/-- Pointwise `Preorder` on morphisms `X ⟶ Y` in `Preord.{u}`, induced from `OrderHom` via
`f ≤ g ↔ ∀ x : X, f x ≤ g x`. -/
scoped instance instPreorderHom {X Y : Preord.{u}} : Preorder (X ⟶ Y) :=
  Preorder.lift Hom.hom

@[scoped simp, scoped grind =]
theorem hom_le_iff {X Y : Preord.{u}} {f g : X ⟶ Y} :
    f ≤ g ↔ ∀ x : X, f x ≤ g x :=
  Iff.rfl

/-- Bundling monotone maps via `Preord.ofHom` reflects and preserves the pointwise order. -/
@[scoped grind =]
theorem ofHom_le_ofHom_iff {X Y : Type u} [Preorder X] [Preorder Y] {f g : X →o Y} :
    ofHom f ≤ ofHom g ↔ f ≤ g :=
  Iff.rfl

/-- `Preord.{u}` is a locally preordered category under the pointwise order on monotone maps. -/
scoped instance instLocallyPreordered : LocallyPreordered Preord.{u} where
  homPreorder _ _ := inferInstance
  comp_mono_left {_ _ _} {_ _} hf g x := g.hom.monotone (hf x)
  comp_mono_right {_ _ _} f {_ _} hg x := hg (f x)

end Preord

namespace PartOrd

open CategoryTheory

/-- Pointwise `PartialOrder` on morphisms `X ⟶ Y` in `PartOrd.{u}`, induced from `OrderHom` via
`f ≤ g ↔ ∀ x : X, f x ≤ g x`. -/
scoped instance instPartialOrderHom {X Y : PartOrd.{u}} : PartialOrder (X ⟶ Y) :=
  PartialOrder.lift Hom.hom (fun _ _ h ↦ PartOrd.hom_ext h)

/-- Characterization of the pointwise partial order on morphisms in `PartOrd.{u}`. -/
@[scoped grind =]
theorem hom_le_iff {X Y : PartOrd.{u}} {f g : X ⟶ Y} :
    f ≤ g ↔ ∀ x : X, f x ≤ g x :=
  Iff.rfl

/-- Bundling monotone maps via `PartOrd.ofHom` reflects and preserves the pointwise order. -/
@[scoped grind =]
theorem ofHom_le_ofHom_iff {X Y : Type u} [PartialOrder X] [PartialOrder Y] {f g : X →o Y} :
    ofHom f ≤ ofHom g ↔ f ≤ g :=
  Iff.rfl

/-- `PartOrd.{u}` is a locally preordered category under the pointwise partial order on monotone
maps. -/
scoped instance instLocallyPreordered : LocallyPreordered PartOrd.{u} where
  homPreorder _ _ := inferInstance
  comp_mono_left {_ _ _} {_ _} hf g x := g.hom.monotone (hf x)
  comp_mono_right {_ _ _} f {_ _} hg x := hg (f x)

end PartOrd

namespace CategoryTheory.LocallyPreordered

section Benchmarks

open scoped Preord PartOrd

/-- Concrete non-vacuity benchmark on `Preord.of ℕ`: there exist monotone endomorphisms
`f₁, f₂, g : Preord.of ℕ ⟶ Preord.of ℕ` (namely `id`, `n ↦ n + 1`, and `n ↦ 2 * n`) witnessing
strict hom-inequalities `f₁ < f₂` and `f₁ ≫ g < f₂ ≫ g`. -/
theorem preord_nat_strict_comp_mono :
    ∃ (f₁ f₂ g : Preord.of ℕ ⟶ Preord.of ℕ), f₁ < f₂ ∧ f₁ ≫ g < f₂ ≫ g := by
  let f₁ : Preord.of ℕ ⟶ Preord.of ℕ := 𝟙 (Preord.of ℕ)
  let f₂ : Preord.of ℕ ⟶ Preord.of ℕ :=
    Preord.ofHom ⟨fun n ↦ n + 1, fun _ _ h ↦ Nat.add_le_add_right h 1⟩
  let g : Preord.of ℕ ⟶ Preord.of ℕ :=
    Preord.ofHom ⟨fun n ↦ 2 * n, fun _ _ h ↦ Nat.mul_le_mul_left 2 h⟩
  refine ⟨f₁, f₂, g, ?_, ?_⟩
  · rw [lt_iff_le_not_ge]
    refine ⟨fun n ↦ Nat.le_succ n, fun h ↦ ?_⟩
    have h0 : (1 : ℕ) ≤ 0 := h 0
    omega
  · rw [lt_iff_le_not_ge]
    refine ⟨comp_mono_left (fun n ↦ Nat.le_succ n) g, fun h ↦ ?_⟩
    have h0 : (2 : ℕ) ≤ 0 := h 0
    omega

/-- Concrete non-vacuity benchmark on `PartOrd.of Bool`: the constant-`false`, identity, and
constant-`true` monotone endomorphisms satisfy strict hom-inequalities `f < 𝟙 B ∧ 𝟙 B < g`. -/
theorem exists_lt_hom_partOrd_bool :
    let B : PartOrd.{0} := PartOrd.of Bool
    ∃ (f g : B ⟶ B), f < 𝟙 B ∧ 𝟙 B < g := by
  intro B
  let f : B ⟶ B := PartOrd.ofHom ⟨fun _ ↦ false, fun _ _ _ ↦ Bool.false_le _⟩
  let g : B ⟶ B := PartOrd.ofHom ⟨fun _ ↦ true, fun _ _ _ ↦ Bool.le_true _⟩
  refine ⟨f, g, lt_of_le_of_ne (fun _ ↦ Bool.false_le _) fun h ↦ ?_,
    lt_of_le_of_ne (fun _ ↦ Bool.le_true _) fun h ↦ ?_⟩
  · exact Bool.false_ne_true (congrArg (fun k : B ⟶ B ↦ k true) h)
  · exact Bool.false_ne_true (congrArg (fun k : B ⟶ B ↦ k false) h)

end Benchmarks

end CategoryTheory.LocallyPreordered

/-! ### 7. Discrete Locally Preordered Categories and Duals -/

namespace CategoryTheory

section Discrete

/-- Wrapper equipping any category `C` with the discrete locally preordered (in fact locally
posetal) structure, where `f ≤ g ↔ f = g`. -/
structure DiscreteLocallyPreordered (C : Type u) where
  /-- Wrap an object of `C` as an object of `DiscreteLocallyPreordered C`. -/
  of ::
  /-- The underlying object in `C`. -/
  as : C

namespace DiscreteLocallyPreordered

/-- Morphisms in `DiscreteLocallyPreordered C` are morphisms in `C`. -/
structure Hom {C : Type u} [Quiver.{v} C] (X Y : DiscreteLocallyPreordered C) where
  /-- The underlying morphism in `C`. -/
  toHom : X.as ⟶ Y.as

/-- The category structure on `DiscreteLocallyPreordered C`, inherited from `C`. -/
instance instCategory {C : Type u} [Category.{v} C] :
    Category.{v} (DiscreteLocallyPreordered C) where
  Hom X Y := Hom X Y
  id X := ⟨𝟙 X.as⟩
  comp f g := ⟨f.toHom ≫ g.toHom⟩
  id_comp f := by cases f; exact congrArg Hom.mk (Category.id_comp _)
  comp_id f := by cases f; exact congrArg Hom.mk (Category.comp_id _)
  assoc f g h := by cases f; cases g; cases h; exact congrArg Hom.mk (Category.assoc _ _ _)

@[ext]
lemma hom_ext {C : Type u} [Category.{v} C] {X Y : DiscreteLocallyPreordered C}
    {f g : X ⟶ Y} (h : f.toHom = g.toHom) : f = g := by
  cases f; cases g; exact congrArg Hom.mk h

@[simp]
lemma id_toHom {C : Type u} [Category.{v} C] (X : DiscreteLocallyPreordered C) :
    (𝟙 X : X ⟶ X).toHom = 𝟙 X.as := rfl

@[simp]
lemma comp_toHom {C : Type u} [Category.{v} C] {X Y Z : DiscreteLocallyPreordered C}
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).toHom = f.toHom ≫ g.toHom := rfl

/-- Discrete equality partial order on each hom-set of `DiscreteLocallyPreordered C`. -/
instance instPartialOrderHom {C : Type u} [Category.{v} C]
    (X Y : DiscreteLocallyPreordered C) : PartialOrder (X ⟶ Y) where
  le := (· = ·)
  le_refl _ := rfl
  le_trans _ _ _ h₁ h₂ := h₁.trans h₂
  le_antisymm _ _ h _ := h

/-- The discrete locally preordered category structure on `DiscreteLocallyPreordered C`. -/
instance instLocallyPreordered {C : Type u} [Category.{v} C] :
    LocallyPreordered (DiscreteLocallyPreordered C) where
  homPreorder _ _ := inferInstance
  comp_mono_left {_ _ _} {_ _} hf g := congrArg (· ≫ g) hf
  comp_mono_right {_ _ _} f {_ _} hg := congrArg (f ≫ ·) hg

@[simp]
lemma le_iff {C : Type u} [Category.{v} C] {X Y : DiscreteLocallyPreordered C} (f g : X ⟶ Y) :
    f ≤ g ↔ f = g := Iff.rfl

end DiscreteLocallyPreordered

end Discrete

section Duals

/-- The horizontal dual `Cᵒᵖ` of a locally preordered category inherits the same hom-set
orderings on reversed arrows. -/
instance instLocallyPreorderedOp (C : Type u) [Category.{v} C]
    [LocallyPreordered C] : LocallyPreordered Cᵒᵖ where
  homPreorder X Y := Preorder.lift (Quiver.Hom.unop : (X ⟶ Y) → (Y.unop ⟶ X.unop))
  comp_mono_left {_ _ _} {_ _} hf g := LocallyPreordered.comp_mono_right g.unop hf
  comp_mono_right {_ _ _} f {_ _} hg := LocallyPreordered.comp_mono_left hg f.unop

/-- Characterization of hom-set inequality in the horizontal dual `Cᵒᵖ`. -/
@[simp]
lemma op_le_iff {C : Type u} [Category.{v} C] [LocallyPreordered C]
    {X Y : Cᵒᵖ} (f g : X ⟶ Y) :
    f ≤ g ↔ f.unop ≤ g.unop := Iff.rfl

/-- Equivalence of hom-set inequality under `.op`. -/
theorem hom_op_le_iff {C : Type u} [Category.{v} C] [LocallyPreordered C]
    {X Y : C} (f g : X ⟶ Y) :
    f.op ≤ g.op ↔ f ≤ g := Iff.rfl

/-- The vertical dual of a locally preordered category `C`, obtained by reversing the preorder
on each hom-set while keeping objects and morphism direction unchanged. -/
structure VertDual (C : Type u) where
  /-- Wrap an object of `C` as an object of `VertDual C`. -/
  of ::
  /-- Unwrap an object of `VertDual C` to `C`. -/
  unVert : C

namespace VertDual

/-- Morphisms in `VertDual C` are morphisms in `C`. -/
structure Hom {C : Type u} [Quiver.{v} C] (X Y : VertDual C) where
  /-- The underlying morphism in `C`. -/
  toHom : X.unVert ⟶ Y.unVert

/-- The category structure on `VertDual C`, inherited from `C` with the same arrow direction. -/
instance instCategory {C : Type u} [Category.{v} C] : Category.{v} (VertDual C) where
  Hom X Y := Hom X Y
  id X := ⟨𝟙 X.unVert⟩
  comp f g := ⟨f.toHom ≫ g.toHom⟩
  id_comp f := by cases f; exact congrArg Hom.mk (Category.id_comp _)
  comp_id f := by cases f; exact congrArg Hom.mk (Category.comp_id _)
  assoc f g h := by cases f; cases g; cases h; exact congrArg Hom.mk (Category.assoc _ _ _)

/-- Wrap a morphism of `C` as a morphism in `VertDual C`. -/
@[expose]
def ofHom {C : Type u} [Category.{v} C] {X Y : C} (f : X ⟶ Y) : of X ⟶ of Y :=
  ⟨f⟩

@[ext]
lemma hom_ext {C : Type u} [Category.{v} C] {X Y : VertDual C} {f g : X ⟶ Y}
    (h : f.toHom = g.toHom) : f = g := by
  cases f; cases g; exact congrArg Hom.mk h

@[simp]
lemma toHom_ofHom {C : Type u} [Category.{v} C] {X Y : C} (f : X ⟶ Y) :
    (ofHom f).toHom = f := rfl

@[simp]
lemma ofHom_toHom {C : Type u} [Category.{v} C] {X Y : VertDual C} (f : X ⟶ Y) :
    (⟨f.toHom⟩ : X ⟶ Y) = f := rfl

@[simp]
lemma id_toHom {C : Type u} [Category.{v} C] (X : VertDual C) :
    (𝟙 X : X ⟶ X).toHom = 𝟙 X.unVert := rfl

@[simp]
lemma comp_toHom {C : Type u} [Category.{v} C] {X Y Z : VertDual C}
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).toHom = f.toHom ≫ g.toHom := rfl

/-- The locally preordered category structure on `VertDual C`, reversing the hom-set ordering. -/
instance instLocallyPreordered (C : Type u) [Category.{v} C]
    [LocallyPreordered C] : LocallyPreordered (VertDual C) where
  homPreorder X Y := Preorder.lift (fun (f : X ⟶ Y) ↦ OrderDual.toDual f.toHom)
  comp_mono_left {_ _ _} {_ _} hf g := LocallyPreordered.comp_mono_left (C := C) hf g.toHom
  comp_mono_right {_ _ _} f {_ _} hg := LocallyPreordered.comp_mono_right (C := C) f.toHom hg

/-- Antisymmetry of hom-orders is preserved by vertical duality. -/
instance instIsAntisymmHom (C : Type u) [Category.{v} C] [LocallyPreordered C]
    [h : ∀ X Y : C, Std.Antisymm (α := X ⟶ Y) LE.le] (X Y : VertDual C) :
    Std.Antisymm (α := X ⟶ Y) LE.le where
  antisymm _ _ h₁ h₂ := hom_ext ((h X.unVert Y.unVert).antisymm _ _ h₂ h₁)

/-- Characterization of hom-set inequality in `VertDual C`. -/
@[simp]
lemma le_iff {C : Type u} [Category.{v} C] [LocallyPreordered C]
    {X Y : VertDual C} (f g : X ⟶ Y) :
    f ≤ g ↔ g.toHom ≤ f.toHom := Iff.rfl

/-- Characterization of order between wrapped morphisms in `VertDual C`. -/
theorem ofHom_le_iff {C : Type u} [Category.{v} C] [LocallyPreordered C]
    {X Y : C} (f g : X ⟶ Y) :
    ofHom f ≤ ofHom g ↔ g ≤ f := Iff.rfl

end VertDual

/-- The double dual of a locally preordered category, reversing both arrow direction and hom-set
orderings. -/
abbrev DoubleDual (C : Type u) := (VertDual C)ᵒᵖ

namespace DoubleDual

/-- Characterization of hom-set inequality in `DoubleDual C`. -/
theorem le_iff {C : Type u} [Category.{v} C] [LocallyPreordered C]
    {X Y : DoubleDual C} (f g : X ⟶ Y) :
    f ≤ g ↔ g.unop.toHom ≤ f.unop.toHom := Iff.rfl

end DoubleDual

end Duals

/-! ### 8. Lax, Oplax, and Strict Functors -/

namespace LocallyPreordered

section Functors

universe u₁ v₁ u₂ v₂ u₃ v₃ u₄ v₄

/-- A lax functor between locally preordered categories preserves hom-orders and relaxes the
identity and composition laws to `𝟙 (obj X) ≤ map (𝟙 X)` and `map f ≫ map g ≤ map (f ≫ g)`. -/
structure LaxFunctor
    (C : Type u₁) [Category.{v₁} C] [LocallyPreordered C]
    (D : Type u₂) [Category.{v₂} D] [LocallyPreordered D] where
  /-- Action on objects. -/
  obj : C → D
  /-- Action on morphisms. -/
  map : ∀ {X Y : C}, (X ⟶ Y) → (obj X ⟶ obj Y)
  /-- Monotonicity on hom-sets. -/
  map_mono : ∀ {X Y : C} {f g : X ⟶ Y}, f ≤ g → map f ≤ map g
  /-- Lax identity law. -/
  id_le_map_id : ∀ X : C, 𝟙 (obj X) ≤ map (𝟙 X)
  /-- Lax composition law. -/
  comp_le_map_comp : ∀ {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z),
    map f ≫ map g ≤ map (f ≫ g)

namespace LaxFunctor

section

variable {C : Type u₁} [Category.{v₁} C] [LocallyPreordered C]
  {D : Type u₂} [Category.{v₂} D] [LocallyPreordered D]

@[ext (iff := false)]
lemma ext {F G : LaxFunctor C D}
    (hobj : ∀ X, F.obj X = G.obj X)
    (hmap : ∀ {X Y} (f : X ⟶ Y),
      F.map f = eqToHom (hobj X) ≫ G.map f ≫ eqToHom (hobj Y).symm) :
    F = G := by
  obtain ⟨o₁, m₁, _, _, _⟩ := F
  obtain ⟨o₂, m₂, _, _, _⟩ := G
  obtain rfl : o₁ = o₂ := funext hobj
  have hm : @m₁ = @m₂ := by
    funext X Y f
    simpa using hmap f
  subst hm
  rfl

end

variable (C : Type u₁) [Category.{v₁} C] [LocallyPreordered C]

/-- The identity lax functor on `C`. -/
@[expose]
def id : LaxFunctor C C where
  obj X := X
  map f := f
  map_mono h := h
  id_le_map_id _ := le_rfl
  comp_le_map_comp _ _ := le_rfl

variable {C}

@[simp]
lemma id_obj (X : C) : (LaxFunctor.id C).obj X = X := rfl

@[simp]
lemma id_map {X Y : C} (f : X ⟶ Y) : (LaxFunctor.id C).map f = f := rfl

section Comp

variable {D : Type u₂} [Category.{v₂} D] [LocallyPreordered D]
  {E : Type u₃} [Category.{v₃} E] [LocallyPreordered E]
  {K : Type u₄} [Category.{v₄} K] [LocallyPreordered K]

/-- Composition of lax functors between locally preordered categories. -/
@[expose]
def comp (F : LaxFunctor C D) (G : LaxFunctor D E) : LaxFunctor C E where
  obj X := G.obj (F.obj X)
  map f := G.map (F.map f)
  map_mono h := G.map_mono (F.map_mono h)
  id_le_map_id X := (G.id_le_map_id (F.obj X)).trans (G.map_mono (F.id_le_map_id X))
  comp_le_map_comp f g :=
    (G.comp_le_map_comp (F.map f) (F.map g)).trans (G.map_mono (F.comp_le_map_comp f g))

@[simp]
lemma comp_obj (F : LaxFunctor C D) (G : LaxFunctor D E) (X : C) :
    (F.comp G).obj X = G.obj (F.obj X) := rfl

@[simp]
lemma comp_map (F : LaxFunctor C D) (G : LaxFunctor D E) {X Y : C} (f : X ⟶ Y) :
    (F.comp G).map f = G.map (F.map f) := rfl

/-- Left unit law for composition of lax functors. -/
theorem id_comp (F : LaxFunctor C D) : (LaxFunctor.id C).comp F = F := rfl

/-- Right unit law for composition of lax functors. -/
theorem comp_id (F : LaxFunctor C D) : F.comp (LaxFunctor.id D) = F := rfl

/-- Associativity of composition of lax functors. -/
theorem comp_assoc (F : LaxFunctor C D) (G : LaxFunctor D E) (H : LaxFunctor E K) :
    (F.comp G).comp H = F.comp (G.comp H) := rfl

end Comp

end LaxFunctor

/-- An oplax functor between locally preordered categories preserves hom-orders and relaxes the
identity and composition laws to `map (𝟙 X) ≤ 𝟙 (obj X)` and `map (f ≫ g) ≤ map f ≫ map g`. -/
structure OplaxFunctor
    (C : Type u₁) [Category.{v₁} C] [LocallyPreordered C]
    (D : Type u₂) [Category.{v₂} D] [LocallyPreordered D] where
  /-- Action on objects. -/
  obj : C → D
  /-- Action on morphisms. -/
  map : ∀ {X Y : C}, (X ⟶ Y) → (obj X ⟶ obj Y)
  /-- Monotonicity on hom-sets. -/
  map_mono : ∀ {X Y : C} {f g : X ⟶ Y}, f ≤ g → map f ≤ map g
  /-- Oplax identity law. -/
  map_id_le_id : ∀ X : C, map (𝟙 X) ≤ 𝟙 (obj X)
  /-- Oplax composition law. -/
  map_comp_le_comp : ∀ {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z),
    map (f ≫ g) ≤ map f ≫ map g

namespace OplaxFunctor

section

variable {C : Type u₁} [Category.{v₁} C] [LocallyPreordered C]
  {D : Type u₂} [Category.{v₂} D] [LocallyPreordered D]

@[ext (iff := false)]
lemma ext {F G : OplaxFunctor C D}
    (hobj : ∀ X, F.obj X = G.obj X)
    (hmap : ∀ {X Y} (f : X ⟶ Y),
      F.map f = eqToHom (hobj X) ≫ G.map f ≫ eqToHom (hobj Y).symm) :
    F = G := by
  obtain ⟨o₁, m₁, _, _, _⟩ := F
  obtain ⟨o₂, m₂, _, _, _⟩ := G
  obtain rfl : o₁ = o₂ := funext hobj
  have hm : @m₁ = @m₂ := by
    funext X Y f
    simpa using hmap f
  subst hm
  rfl

end

variable (C : Type u₁) [Category.{v₁} C] [LocallyPreordered C]

/-- The identity oplax functor on `C`. -/
@[expose]
def id : OplaxFunctor C C where
  obj X := X
  map f := f
  map_mono h := h
  map_id_le_id _ := le_rfl
  map_comp_le_comp _ _ := le_rfl

variable {C}

@[simp]
lemma id_obj (X : C) : (OplaxFunctor.id C).obj X = X := rfl

@[simp]
lemma id_map {X Y : C} (f : X ⟶ Y) : (OplaxFunctor.id C).map f = f := rfl

section Comp

variable {D : Type u₂} [Category.{v₂} D] [LocallyPreordered D]
  {E : Type u₃} [Category.{v₃} E] [LocallyPreordered E]
  {K : Type u₄} [Category.{v₄} K] [LocallyPreordered K]

/-- Composition of oplax functors between locally preordered categories. -/
@[expose]
def comp (F : OplaxFunctor C D) (G : OplaxFunctor D E) : OplaxFunctor C E where
  obj X := G.obj (F.obj X)
  map f := G.map (F.map f)
  map_mono h := G.map_mono (F.map_mono h)
  map_id_le_id X := (G.map_mono (F.map_id_le_id X)).trans (G.map_id_le_id (F.obj X))
  map_comp_le_comp f g :=
    (G.map_mono (F.map_comp_le_comp f g)).trans (G.map_comp_le_comp (F.map f) (F.map g))

@[simp]
lemma comp_obj (F : OplaxFunctor C D) (G : OplaxFunctor D E) (X : C) :
    (F.comp G).obj X = G.obj (F.obj X) := rfl

@[simp]
lemma comp_map (F : OplaxFunctor C D) (G : OplaxFunctor D E) {X Y : C} (f : X ⟶ Y) :
    (F.comp G).map f = G.map (F.map f) := rfl

/-- Left unit law for composition of oplax functors. -/
theorem id_comp (F : OplaxFunctor C D) : (OplaxFunctor.id C).comp F = F := rfl

/-- Right unit law for composition of oplax functors. -/
theorem comp_id (F : OplaxFunctor C D) : F.comp (OplaxFunctor.id D) = F := rfl

/-- Associativity of composition of oplax functors. -/
theorem comp_assoc (F : OplaxFunctor C D) (G : OplaxFunctor D E) (H : OplaxFunctor E K) :
    (F.comp G).comp H = F.comp (G.comp H) := rfl

end Comp

end OplaxFunctor

/-- A strict functor between locally preordered categories is an ordinary functor that preserves
hom-orders. -/
structure StrictFunctor
    (C : Type u₁) [Category.{v₁} C] [LocallyPreordered C]
    (D : Type u₂) [Category.{v₂} D] [LocallyPreordered D] where
  /-- The underlying ordinary functor. -/
  toFunctor : C ⥤ D
  /-- Preservation of hom-set ordering. -/
  map_mono : ∀ {X Y : C} {f g : X ⟶ Y}, f ≤ g → toFunctor.map f ≤ toFunctor.map g

namespace StrictFunctor

section

variable {C : Type u₁} [Category.{v₁} C] [LocallyPreordered C]
  {D : Type u₂} [Category.{v₂} D] [LocallyPreordered D]

@[ext]
lemma ext {F G : StrictFunctor C D} (h : F.toFunctor = G.toFunctor) : F = G := by
  cases F; cases G; cases h; rfl

/-- View a strict locally preordered functor as a lax functor. -/
@[expose]
def toLax (F : StrictFunctor C D) : LaxFunctor C D where
  obj := F.toFunctor.obj
  map := F.toFunctor.map
  map_mono := F.map_mono
  id_le_map_id X := (F.toFunctor.map_id X).ge
  comp_le_map_comp f g := (F.toFunctor.map_comp f g).ge

/-- View a strict locally preordered functor as an oplax functor. -/
@[expose]
def toOplax (F : StrictFunctor C D) : OplaxFunctor C D where
  obj := F.toFunctor.obj
  map := F.toFunctor.map
  map_mono := F.map_mono
  map_id_le_id X := (F.toFunctor.map_id X).le
  map_comp_le_comp f g := (F.toFunctor.map_comp f g).le

@[simp]
lemma toLax_obj (F : StrictFunctor C D) (X : C) : F.toLax.obj X = F.toFunctor.obj X := rfl

@[simp]
lemma toLax_map (F : StrictFunctor C D) {X Y : C} (f : X ⟶ Y) :
    F.toLax.map f = F.toFunctor.map f := rfl

@[simp]
lemma toOplax_obj (F : StrictFunctor C D) (X : C) : F.toOplax.obj X = F.toFunctor.obj X := rfl

@[simp]
lemma toOplax_map (F : StrictFunctor C D) {X Y : C} (f : X ⟶ Y) :
    F.toOplax.map f = F.toFunctor.map f := rfl

/-- A monotone mapping on objects and morphisms into a locally preordered category with
antisymmetric hom-orders that satisfies both the lax and oplax identity and composition laws is a
strict functor. -/
@[expose]
def ofLaxOplax [∀ X Y : D, Std.Antisymm (α := X ⟶ Y) LE.le]
    (obj : C → D) (map : ∀ {X Y : C}, (X ⟶ Y) → (obj X ⟶ obj Y))
    (hmono : ∀ {X Y : C} {f g : X ⟶ Y}, f ≤ g → map f ≤ map g)
    (hid_lax : ∀ X : C, 𝟙 (obj X) ≤ map (𝟙 X))
    (hid_oplax : ∀ X : C, map (𝟙 X) ≤ 𝟙 (obj X))
    (hcomp_lax : ∀ {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z), map f ≫ map g ≤ map (f ≫ g))
    (hcomp_oplax : ∀ {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z), map (f ≫ g) ≤ map f ≫ map g) :
    StrictFunctor C D where
  toFunctor :=
    { obj := obj
      map := map
      map_id := fun X ↦ antisymm (hid_oplax X) (hid_lax X)
      map_comp := fun f g ↦ antisymm (hcomp_oplax f g) (hcomp_lax f g) }
  map_mono := hmono

end

variable (C : Type u₁) [Category.{v₁} C] [LocallyPreordered C]

/-- The identity strict locally preordered functor on `C`. -/
@[expose]
def id : StrictFunctor C C where
  toFunctor := 𝟭 C
  map_mono h := h

variable {C}

@[simp]
lemma id_toFunctor : (StrictFunctor.id C).toFunctor = 𝟭 C := rfl

section Comp

variable {D : Type u₂} [Category.{v₂} D] [LocallyPreordered D]
  {E : Type u₃} [Category.{v₃} E] [LocallyPreordered E]
  {K : Type u₄} [Category.{v₄} K] [LocallyPreordered K]

/-- Composition of strict locally preordered functors. -/
@[expose]
def comp (F : StrictFunctor C D) (G : StrictFunctor D E) : StrictFunctor C E where
  toFunctor := F.toFunctor ⋙ G.toFunctor
  map_mono h := G.map_mono (F.map_mono h)

@[simp]
lemma comp_toFunctor (F : StrictFunctor C D) (G : StrictFunctor D E) :
    (F.comp G).toFunctor = F.toFunctor ⋙ G.toFunctor := rfl

/-- Left unit law for composition of strict locally preordered functors. -/
theorem id_comp (F : StrictFunctor C D) : (StrictFunctor.id C).comp F = F := rfl

/-- Right unit law for composition of strict locally preordered functors. -/
theorem comp_id (F : StrictFunctor C D) : F.comp (StrictFunctor.id D) = F := rfl

/-- Associativity of composition of strict locally preordered functors. -/
theorem comp_assoc (F : StrictFunctor C D) (G : StrictFunctor D E) (H : StrictFunctor E K) :
    (F.comp G).comp H = F.comp (G.comp H) := rfl

end Comp

end StrictFunctor

section LaxOplaxStrict

variable {C : Type u₁} [Category.{v₁} C] [LocallyPreordered C]
  {D : Type u₂} [Category.{v₂} D] [LocallyPreordered D]
  [∀ X Y : D, Std.Antisymm (α := X ⟶ Y) LE.le]

/-- Upgrade a lax functor into an antisymmetric locally preordered category to a strict functor
when it also satisfies the oplax laws. -/
@[expose]
def LaxFunctor.toStrictOfOplax (F : LaxFunctor C D)
    (hid : ∀ X : C, F.map (𝟙 X) ≤ 𝟙 (F.obj X))
    (hcomp : ∀ {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z), F.map (f ≫ g) ≤ F.map f ≫ F.map g) :
    StrictFunctor C D :=
  StrictFunctor.ofLaxOplax F.obj F.map F.map_mono
    F.id_le_map_id hid F.comp_le_map_comp hcomp

/-- Upgrade an oplax functor into an antisymmetric locally preordered category to a strict functor
when it also satisfies the lax laws. -/
@[expose]
def OplaxFunctor.toStrictOfLax (F : OplaxFunctor C D)
    (hid : ∀ X : C, 𝟙 (F.obj X) ≤ F.map (𝟙 X))
    (hcomp : ∀ {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z), F.map f ≫ F.map g ≤ F.map (f ≫ g)) :
    StrictFunctor C D :=
  StrictFunctor.ofLaxOplax F.obj F.map F.map_mono
    hid F.map_id_le_id hcomp F.map_comp_le_comp

@[simp]
lemma LaxFunctor.toStrictOfOplax_obj (F : LaxFunctor C D)
    (hid : ∀ X : C, F.map (𝟙 X) ≤ 𝟙 (F.obj X))
    (hcomp : ∀ {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z), F.map (f ≫ g) ≤ F.map f ≫ F.map g)
    (X : C) :
    (F.toStrictOfOplax hid hcomp).toFunctor.obj X = F.obj X := rfl

@[simp]
lemma LaxFunctor.toStrictOfOplax_map (F : LaxFunctor C D)
    (hid : ∀ X : C, F.map (𝟙 X) ≤ 𝟙 (F.obj X))
    (hcomp : ∀ {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z), F.map (f ≫ g) ≤ F.map f ≫ F.map g)
    {X Y : C} (f : X ⟶ Y) :
    (F.toStrictOfOplax hid hcomp).toFunctor.map f = F.map f := rfl

@[simp]
lemma OplaxFunctor.toStrictOfLax_obj (F : OplaxFunctor C D)
    (hid : ∀ X : C, 𝟙 (F.obj X) ≤ F.map (𝟙 X))
    (hcomp : ∀ {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z), F.map f ≫ F.map g ≤ F.map (f ≫ g))
    (X : C) :
    (F.toStrictOfLax hid hcomp).toFunctor.obj X = F.obj X := rfl

@[simp]
lemma OplaxFunctor.toStrictOfLax_map (F : OplaxFunctor C D)
    (hid : ∀ X : C, 𝟙 (F.obj X) ≤ F.map (𝟙 X))
    (hcomp : ∀ {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z), F.map f ≫ F.map g ≤ F.map (f ≫ g))
    {X Y : C} (f : X ⟶ Y) :
    (F.toStrictOfLax hid hcomp).toFunctor.map f = F.map f := rfl

end LaxOplaxStrict

end Functors

end LocallyPreordered

end CategoryTheory
