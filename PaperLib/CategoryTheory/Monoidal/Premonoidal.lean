/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.Monoidal.Category
public import Mathlib.Order.Fin.Basic

import Mathlib.CategoryTheory.Types.Basic

/-!
# Binoidal Categories, Premonoidal Categories, and the Funny Tensor Product

This module formalizes the foundational theory of binoidal categories, premonoidal categories,
strict premonoidal categories, and the funny tensor product `C □ D` of categories following
Foltz–Kelly–Lair (1980), Power–Robinson (1997), and Weber (2013). All results are proved
unconditionally under standard Lean axioms.

1. **Binoidal categories (`CategoryTheory.BinoidalCategory`)**: categories equipped with a binary
   object operation `tensorObj : C → C → C` and separate left and right whiskering endofunctors
   `whiskerLeft (X : C) : C ⥤ C` and `whiskerRight (Y : C) : C ⥤ C` agreeing on objects with
   `tensorObj`, without requiring the interchange law between left and right whiskering.
2. **Centrality and the center (`CategoryTheory.BinoidalCategory.IsCentral`,
   `CategoryTheory.BinoidalCategory.Center`)**: morphisms commuting with all left and right
   whiskerings, closure under identities, composition, and isomorphisms, and the canonical
   monoidal category structure on the center `Center C` of a premonoidal category.
3. **Premonoidal and strict premonoidal categories (`CategoryTheory.PremonoidalCategory`,
   `CategoryTheory.StrictPremonoidalCategory`)**: binoidal categories with a unit object and
   central natural associator and unitors satisfying the pentagon and triangle equations,
   including Kelly's unit-coherence identity `(leftUnitor tensorUnit).hom =
   (rightUnitor tensorUnit).hom` and the strict specialization via `eqToIso`.
4. **The funny tensor product (`CategoryTheory.FunnyTensor`)**: the category `C □ D` constructed
   as a quotient of free paths of left and right coordinate steps modulo separate functoriality
   in each coordinate, its generator inclusions `FunnyTensor.inl` and `FunnyTensor.inr`, its
   universal property `FunnyTensor.lift` and uniqueness `FunnyTensor.functor_ext`, the comparison
   functor `FunnyTensor.toProd : FunnyTensor C D ⥤ C × D`, and a concrete sharpness theorem
   showing failure of the interchange square on `ULift (Fin 2)`.

## Main definitions

* `CategoryTheory.BinoidalCategory`, `CategoryTheory.BinoidalCategory.whiskerL`,
  `CategoryTheory.BinoidalCategory.whiskerR`, `CategoryTheory.BinoidalCategory.ofMonoidalCategory`:
  binoidal categories, induced whiskering morphisms, and the canonical instance on a monoidal
  category.
* `CategoryTheory.BinoidalCategory.IsCentral`, `CategoryTheory.BinoidalCategory.Center`,
  `CategoryTheory.BinoidalCategory.instMonoidalCategoryCenter`: central morphisms and the wide
  monoidal center subcategory of a premonoidal category.
* `CategoryTheory.PremonoidalCategory`, `CategoryTheory.PremonoidalCategory.ofMonoidalCategory`,
  `CategoryTheory.StrictPremonoidalCategory`, `CategoryTheory.StrictPremonoidalCategory.mk'`:
  premonoidal and strict premonoidal categories.
* `CategoryTheory.FunnyTensor`, `CategoryTheory.FunnyTensor.inl`, `CategoryTheory.FunnyTensor.inr`,
  `CategoryTheory.FunnyTensor.lift`, `CategoryTheory.FunnyTensor.toProd`: the funny tensor product
  of categories, its universal lift, and its comparison functor to the Cartesian product.

## Main results

* `CategoryTheory.BinoidalCategory.isCentral_id`, `CategoryTheory.BinoidalCategory.IsCentral.comp`,
  `CategoryTheory.BinoidalCategory.IsCentral.inv`,
  `CategoryTheory.BinoidalCategory.isCentral_iso_iff`,
  `CategoryTheory.BinoidalCategory.isCentral_eqToHom`,
  `CategoryTheory.BinoidalCategory.isCentral_of_monoidal`: closure of central morphisms and
  centrality of all morphisms in a monoidal category.
* `CategoryTheory.PremonoidalCategory.associator_naturality`,
  `CategoryTheory.PremonoidalCategory.leftUnitor_tensorUnit_eq_rightUnitor_tensorUnit`,
  `CategoryTheory.BinoidalCategory.IsCentral.whiskerL`,
  `CategoryTheory.BinoidalCategory.IsCentral.whiskerR`: three-variable associator naturality,
  Kelly's unit coherence, and preservation of centrality under whiskering.
* `CategoryTheory.FunnyTensor.functor_ext_of_eq`, `CategoryTheory.FunnyTensor.functor_ext`:
  uniqueness of functors out of the funny tensor product.
* `CategoryTheory.FunnyTensor.interchange_ne_ulift_fin2`,
  `CategoryTheory.FunnyTensor.not_faithful_toProd_ulift_fin2`: failure of the interchange square
  and non-faithfulness of `FunnyTensor.toProd` on `ULift (Fin 2)`.

## Notation

Scoped in `CategoryTheory.BinoidalCategory`:
* `X ⊗ₚ Y` for `BinoidalCategory.tensorObj X Y`.
* `X ⋉ g` for `BinoidalCategory.whiskerL X g`.
* `f ⋊ Y` for `BinoidalCategory.whiskerR f Y`.

## References

* François Foltz, G. M. Kelly, and Christian Lair, *Algebraic categories with few monoidal
  biclosed structures or none*, Journal of Pure and Applied Algebra **17** (1980), 171–177,
  `doi:10.1016/0022-4049(80)90082-1`.
* John Power and Edmund Robinson, *Premonoidal categories and notions of computation*,
  Mathematical Structures in Computer Science **7** (1997), 453–468,
  `doi:10.1017/s0960129597002375`.
* Mark Weber, *Free products of higher operad algebras*, Theory and Applications of Categories
  **28** (2013), 24–65, `doi:10.70930/tac/y636ib6i`.
* Saunders Mac Lane, *Categories for the Working Mathematician*, Graduate Texts in Mathematics
  **5**, Springer (1971), `doi:10.1007/978-1-4612-9839-7`.
* Tom Leinster, *Higher Operads, Higher Categories*, London Mathematical Society Lecture Note
  Series **298**, Cambridge University Press (2004), `doi:10.1017/cbo9780511525896`.
* James Hefford, Aleks Kissinger, *On the Pre- and Promonoidal Structure of Spacetime*,
  arXiv:2206.09678 (2022) (source licensed under CC BY 4.0).

## Tags

category theory, binoidal category, premonoidal category, central morphism, center,
funny tensor product
-/

public section

universe w v v₁ v₂ v₃ u u₁ u₂ u₃

namespace CategoryTheory

/-! ### 1. Binoidal Categories -/

/-- A binoidal category is a category equipped with a binary object operation `tensorObj` and
separate left and right whiskering endofunctors agreeing on objects with `tensorObj`, without
requiring the interchange law between left and right whiskering. -/
class BinoidalCategory (C : Type u) [Category.{v} C] where
  /-- Binary tensor product on objects. -/
  tensorObj : C → C → C
  /-- Left whiskering endofunctor `Y ↦ X ⊗ Y` for each object `X`. -/
  whiskerLeft (X : C) : C ⥤ C
  /-- Right whiskering endofunctor `X ↦ X ⊗ Y` for each object `Y`. -/
  whiskerRight (Y : C) : C ⥤ C
  /-- Object action of `whiskerLeft X` agrees with `tensorObj X`. -/
  whiskerLeft_obj (X Y : C) : (whiskerLeft X).obj Y = tensorObj X Y
  /-- Object action of `whiskerRight Y` agrees with `tensorObj · Y`. -/
  whiskerRight_obj (X Y : C) : (whiskerRight Y).obj X = tensorObj X Y

namespace BinoidalCategory

section Basic
variable {C : Type u} [Category.{v} C] [BinoidalCategory C]

/-- Left whiskering morphism `tensorObj X Y₁ ⟶ tensorObj X Y₂` obtained from `(whiskerLeft X).map`
via `whiskerLeft_obj`. -/
@[expose]
def whiskerL (X : C) {Y₁ Y₂ : C} (g : Y₁ ⟶ Y₂) : tensorObj X Y₁ ⟶ tensorObj X Y₂ :=
  eqToHom (whiskerLeft_obj X Y₁).symm ≫ (whiskerLeft X).map g ≫ eqToHom (whiskerLeft_obj X Y₂)

/-- Right whiskering morphism `tensorObj X₁ Y ⟶ tensorObj X₂ Y` obtained from
`(whiskerRight Y).map` via `whiskerRight_obj`. -/
@[expose]
def whiskerR {X₁ X₂ : C} (f : X₁ ⟶ X₂) (Y : C) : tensorObj X₁ Y ⟶ tensorObj X₂ Y :=
  eqToHom (whiskerRight_obj X₁ Y).symm ≫ (whiskerRight Y).map f ≫ eqToHom (whiskerRight_obj X₂ Y)

/-- Scoped notation for `BinoidalCategory.tensorObj`. -/
scoped infixr:70 " ⊗ₚ " => BinoidalCategory.tensorObj

/-- Scoped notation for `BinoidalCategory.whiskerL`. -/
scoped infixr:81 " ⋉ " => BinoidalCategory.whiskerL

/-- Scoped notation for `BinoidalCategory.whiskerR`. -/
scoped infixl:81 " ⋊ " => BinoidalCategory.whiskerR

@[simp]
theorem whiskerL_id (X Y : C) : X ⋉ 𝟙 Y = 𝟙 (X ⊗ₚ Y) := by
  simp [whiskerL]

@[simp]
theorem whiskerL_comp (X : C) {Y₁ Y₂ Y₃ : C} (g₁ : Y₁ ⟶ Y₂) (g₂ : Y₂ ⟶ Y₃) :
    X ⋉ (g₁ ≫ g₂) = (X ⋉ g₁) ≫ (X ⋉ g₂) := by
  simp [whiskerL]

@[simp]
theorem whiskerR_id (X Y : C) : 𝟙 X ⋊ Y = 𝟙 (X ⊗ₚ Y) := by
  simp [whiskerR]

@[simp]
theorem whiskerR_comp {X₁ X₂ X₃ : C} (f₁ : X₁ ⟶ X₂) (f₂ : X₂ ⟶ X₃) (Y : C) :
    (f₁ ≫ f₂) ⋊ Y = (f₁ ⋊ Y) ≫ (f₂ ⋊ Y) := by
  simp [whiskerR]

@[simp]
theorem whiskerL_eqToHom (X : C) {Y₁ Y₂ : C} (h : Y₁ = Y₂) :
    X ⋉ eqToHom h = eqToHom (congrArg (tensorObj X) h) := by
  subst h
  simp

@[simp]
theorem whiskerR_eqToHom {X₁ X₂ : C} (h : X₁ = X₂) (Y : C) :
    eqToHom h ⋊ Y = eqToHom (congrArg (fun X ↦ X ⊗ₚ Y) h) := by
  subst h
  simp

instance instIsIsoWhiskerL (X : C) {Y₁ Y₂ : C} (g : Y₁ ⟶ Y₂) [IsIso g] : IsIso (X ⋉ g) := by
  dsimp [whiskerL]
  infer_instance

instance instIsIsoWhiskerR {X₁ X₂ : C} (f : X₁ ⟶ X₂) [IsIso f] (Y : C) : IsIso (f ⋊ Y) := by
  dsimp [whiskerR]
  infer_instance

@[simp]
theorem whiskerL_inv (X : C) {Y₁ Y₂ : C} (g : Y₁ ⟶ Y₂) [IsIso g] :
    inv (X ⋉ g) = X ⋉ inv g := by
  symm
  apply IsIso.eq_inv_of_hom_inv_id
  rw [← whiskerL_comp, IsIso.hom_inv_id, whiskerL_id]

@[simp]
theorem whiskerR_inv {X₁ X₂ : C} (f : X₁ ⟶ X₂) [IsIso f] (Y : C) :
    inv (f ⋊ Y) = inv f ⋊ Y := by
  symm
  apply IsIso.eq_inv_of_hom_inv_id
  rw [← whiskerR_comp, IsIso.hom_inv_id, whiskerR_id]

end Basic

/-- Every monoidal category underlies a canonical binoidal category. -/
@[expose, instance_reducible]
def ofMonoidalCategory (C : Type u) [Category.{v} C] [MonoidalCategory C] :
    BinoidalCategory C where
  tensorObj := MonoidalCategory.tensorObj
  whiskerLeft X :=
    { obj := fun Y ↦ MonoidalCategory.tensorObj X Y
      map := fun f ↦ MonoidalCategory.whiskerLeft X f
      map_id := fun Y ↦ MonoidalCategory.whiskerLeft_id X Y
      map_comp := fun f g ↦ MonoidalCategory.whiskerLeft_comp X f g }
  whiskerRight Y :=
    { obj := fun X ↦ MonoidalCategory.tensorObj X Y
      map := fun f ↦ MonoidalCategory.whiskerRight f Y
      map_id := fun X ↦ MonoidalCategory.id_whiskerRight X Y
      map_comp := fun f g ↦ MonoidalCategory.comp_whiskerRight f g Y }
  whiskerLeft_obj _ _ := rfl
  whiskerRight_obj _ _ := rfl

attribute [scoped instance] ofMonoidalCategory

/-! ### 2. Central Morphisms -/

section Central
variable {C : Type u} [Category.{v} C] [BinoidalCategory C]

/-- A morphism `f : X₁ ⟶ X₂` in a binoidal category is *central* if it commutes with both left
and right whiskering of every morphism `g : Y₁ ⟶ Y₂`. -/
@[expose]
def IsCentral {X₁ X₂ : C} (f : X₁ ⟶ X₂) : Prop :=
  (∀ {Y₁ Y₂ : C} (g : Y₁ ⟶ Y₂), (f ⋊ Y₁) ≫ (X₂ ⋉ g) = (X₁ ⋉ g) ≫ (f ⋊ Y₂)) ∧
    (∀ {Y₁ Y₂ : C} (g : Y₁ ⟶ Y₂), (Y₁ ⋉ f) ≫ (g ⋊ X₂) = (g ⋊ X₁) ≫ (Y₂ ⋉ f))

theorem isCentral_iff {X₁ X₂ : C} (f : X₁ ⟶ X₂) :
    IsCentral f ↔
      (∀ {Y₁ Y₂ : C} (g : Y₁ ⟶ Y₂), (f ⋊ Y₁) ≫ (X₂ ⋉ g) = (X₁ ⋉ g) ≫ (f ⋊ Y₂)) ∧
        (∀ {Y₁ Y₂ : C} (g : Y₁ ⟶ Y₂), (Y₁ ⋉ f) ≫ (g ⋊ X₂) = (g ⋊ X₁) ≫ (Y₂ ⋉ f)) :=
  Iff.rfl

theorem IsCentral.left_comm {X₁ X₂ : C} {f : X₁ ⟶ X₂} (hf : IsCentral f)
    {Y₁ Y₂ : C} (g : Y₁ ⟶ Y₂) :
    (f ⋊ Y₁) ≫ (X₂ ⋉ g) = (X₁ ⋉ g) ≫ (f ⋊ Y₂) :=
  hf.1 g

theorem IsCentral.right_comm {X₁ X₂ : C} {f : X₁ ⟶ X₂} (hf : IsCentral f)
    {Y₁ Y₂ : C} (g : Y₁ ⟶ Y₂) :
    (Y₁ ⋉ f) ≫ (g ⋊ X₂) = (g ⋊ X₁) ≫ (Y₂ ⋉ f) :=
  hf.2 g

@[simp]
theorem isCentral_id (X : C) : IsCentral (𝟙 X) := by
  refine ⟨fun g ↦ ?_, fun g ↦ ?_⟩ <;> simp

theorem IsCentral.comp {X₁ X₂ X₃ : C} {f₁ : X₁ ⟶ X₂} {f₂ : X₂ ⟶ X₃}
    (hf₁ : IsCentral f₁) (hf₂ : IsCentral f₂) : IsCentral (f₁ ≫ f₂) := by
  refine ⟨fun g ↦ ?_, fun g ↦ ?_⟩
  · rw [whiskerR_comp, Category.assoc, hf₂.left_comm g, ← Category.assoc, hf₁.left_comm g,
      Category.assoc, whiskerR_comp]
  · rw [whiskerL_comp, Category.assoc, hf₂.right_comm g, ← Category.assoc, hf₁.right_comm g,
      Category.assoc, whiskerL_comp]

theorem IsCentral.inv {X₁ X₂ : C} (e : X₁ ≅ X₂) (he : IsCentral e.hom) : IsCentral e.inv := by
  refine ⟨fun g ↦ ?_, fun g ↦ ?_⟩
  · rw [← cancel_epi (e.hom ⋊ _), ← cancel_mono (e.hom ⋊ _), ← Category.assoc,
      ← Category.assoc, ← whiskerR_comp, e.hom_inv_id, whiskerR_id, Category.id_comp,
      Category.assoc, ← whiskerR_comp, e.inv_hom_id, whiskerR_id, Category.comp_id,
      he.left_comm g]
  · rw [← cancel_epi (_ ⋉ e.hom), ← cancel_mono (_ ⋉ e.hom), ← Category.assoc,
      ← Category.assoc, ← whiskerL_comp, e.hom_inv_id, whiskerL_id, Category.id_comp,
      Category.assoc, ← whiskerL_comp, e.inv_hom_id, whiskerL_id, Category.comp_id,
      he.right_comm g]

@[simp]
theorem isCentral_iso_iff {X₁ X₂ : C} (e : X₁ ≅ X₂) : IsCentral e.hom ↔ IsCentral e.inv :=
  ⟨IsCentral.inv e, fun h ↦ by
    simpa using IsCentral.inv e.symm h⟩

@[simp]
theorem isCentral_eqToHom {X₁ X₂ : C} (h : X₁ = X₂) : IsCentral (eqToHom h) := by
  subst h
  exact isCentral_id X₁

end Central

/-- In a monoidal category, every morphism is central with respect to the induced binoidal
structure. -/
theorem isCentral_of_monoidal {C : Type u} [Category.{v} C] [MonoidalCategory C]
    {X₁ X₂ : C} (f : X₁ ⟶ X₂) :
    @IsCentral C _ (ofMonoidalCategory C) X₁ X₂ f := by
  refine ⟨fun g ↦ ?_, fun g ↦ ?_⟩
  · dsimp [whiskerL, whiskerR, ofMonoidalCategory]
    simp only [Category.id_comp, Category.comp_id]
    exact (MonoidalCategory.whisker_exchange f g).symm
  · dsimp [whiskerL, whiskerR, ofMonoidalCategory]
    simp only [Category.id_comp, Category.comp_id]
    exact MonoidalCategory.whisker_exchange g f

end BinoidalCategory

/-! ### 3. Premonoidal and Strict Premonoidal Categories -/

open scoped BinoidalCategory

/-- A premonoidal category is a binoidal category equipped with a unit object `tensorUnit` and
central natural associator and unitor isomorphisms satisfying the pentagon and triangle
equations. -/
class PremonoidalCategory (C : Type u) [Category.{v} C] extends BinoidalCategory C where
  /-- The tensor unit object. -/
  tensorUnit : C
  /-- The associator isomorphism `(X ⊗ₚ Y) ⊗ₚ Z ≅ X ⊗ₚ (Y ⊗ₚ Z)`. -/
  associator (X Y Z : C) : (X ⊗ₚ Y) ⊗ₚ Z ≅ X ⊗ₚ (Y ⊗ₚ Z)
  /-- Every component of the associator is central. -/
  associator_central (X Y Z : C) : BinoidalCategory.IsCentral (associator X Y Z).hom
  /-- Naturality of the associator in the first variable. -/
  associator_naturality_left {X₁ X₂ : C} (f : X₁ ⟶ X₂) (Y Z : C) :
    ((f ⋊ Y) ⋊ Z) ≫ (associator X₂ Y Z).hom = (associator X₁ Y Z).hom ≫ (f ⋊ (Y ⊗ₚ Z))
  /-- Naturality of the associator in the second variable. -/
  associator_naturality_middle (X : C) {Y₁ Y₂ : C} (g : Y₁ ⟶ Y₂) (Z : C) :
    ((X ⋉ g) ⋊ Z) ≫ (associator X Y₂ Z).hom = (associator X Y₁ Z).hom ≫ (X ⋉ (g ⋊ Z))
  /-- Naturality of the associator in the third variable. -/
  associator_naturality_right (X Y : C) {Z₁ Z₂ : C} (h : Z₁ ⟶ Z₂) :
    ((X ⊗ₚ Y) ⋉ h) ≫ (associator X Y Z₂).hom = (associator X Y Z₁).hom ≫ (X ⋉ (Y ⋉ h))
  /-- The left unitor isomorphism `tensorUnit ⊗ₚ X ≅ X`. -/
  leftUnitor (X : C) : tensorUnit ⊗ₚ X ≅ X
  /-- Every component of the left unitor is central. -/
  leftUnitor_central (X : C) : BinoidalCategory.IsCentral (leftUnitor X).hom
  /-- Naturality of the left unitor. -/
  leftUnitor_naturality {X₁ X₂ : C} (f : X₁ ⟶ X₂) :
    (tensorUnit ⋉ f) ≫ (leftUnitor X₂).hom = (leftUnitor X₁).hom ≫ f
  /-- The right unitor isomorphism `X ⊗ₚ tensorUnit ≅ X`. -/
  rightUnitor (X : C) : X ⊗ₚ tensorUnit ≅ X
  /-- Every component of the right unitor is central. -/
  rightUnitor_central (X : C) : BinoidalCategory.IsCentral (rightUnitor X).hom
  /-- Naturality of the right unitor. -/
  rightUnitor_naturality {X₁ X₂ : C} (f : X₁ ⟶ X₂) :
    (f ⋊ tensorUnit) ≫ (rightUnitor X₂).hom = (rightUnitor X₁).hom ≫ f
  /-- Mac Lane's pentagon coherence equation. -/
  pentagon (W X Y Z : C) :
    ((associator W X Y).hom ⋊ Z) ≫ (associator W (X ⊗ₚ Y) Z).hom ≫
      (W ⋉ (associator X Y Z).hom) =
      (associator (W ⊗ₚ X) Y Z).hom ≫ (associator W X (Y ⊗ₚ Z)).hom
  /-- Mac Lane's triangle coherence equation. -/
  triangle (X Y : C) :
    (associator X tensorUnit Y).hom ≫ (X ⋉ (leftUnitor Y).hom) = (rightUnitor X).hom ⋊ Y

namespace PremonoidalCategory

section Coherence
variable {C : Type u} [Category.{v} C] [PremonoidalCategory C]

/-- Simultaneous three-variable naturality of the associator along left-to-right whiskering
composites. -/
theorem associator_naturality {X₁ X₂ Y₁ Y₂ Z₁ Z₂ : C}
    (f : X₁ ⟶ X₂) (g : Y₁ ⟶ Y₂) (h : Z₁ ⟶ Z₂) :
    ((f ⋊ Y₁) ⋊ Z₁) ≫ ((X₂ ⋉ g) ⋊ Z₁) ≫ ((X₂ ⊗ₚ Y₂) ⋉ h) ≫ (associator X₂ Y₂ Z₂).hom =
      (associator X₁ Y₁ Z₁).hom ≫ (f ⋊ (Y₁ ⊗ₚ Z₁)) ≫ (X₂ ⋉ (g ⋊ Z₁)) ≫
        (X₂ ⋉ (Y₂ ⋉ h)) := by
  calc
    ((f ⋊ Y₁) ⋊ Z₁) ≫ ((X₂ ⋉ g) ⋊ Z₁) ≫ ((X₂ ⊗ₚ Y₂) ⋉ h) ≫ (associator X₂ Y₂ Z₂).hom
      = ((f ⋊ Y₁) ⋊ Z₁) ≫ ((X₂ ⋉ g) ⋊ Z₁) ≫ (associator X₂ Y₂ Z₁).hom ≫
          (X₂ ⋉ (Y₂ ⋉ h)) := by
        rw [associator_naturality_right]
    _ = ((f ⋊ Y₁) ⋊ Z₁) ≫ (((X₂ ⋉ g) ⋊ Z₁) ≫ (associator X₂ Y₂ Z₁).hom) ≫
          (X₂ ⋉ (Y₂ ⋉ h)) := by
        simp only [Category.assoc]
    _ = (((f ⋊ Y₁) ⋊ Z₁) ≫ (associator X₂ Y₁ Z₁).hom) ≫ (X₂ ⋉ (g ⋊ Z₁)) ≫
          (X₂ ⋉ (Y₂ ⋉ h)) := by
        rw [associator_naturality_middle]
        simp only [Category.assoc]
    _ = (associator X₁ Y₁ Z₁).hom ≫ (f ⋊ (Y₁ ⊗ₚ Z₁)) ≫ (X₂ ⋉ (g ⋊ Z₁)) ≫
          (X₂ ⋉ (Y₂ ⋉ h)) := by
        rw [associator_naturality_left]
        simp only [Category.assoc]

/-- Kelly's unit-coherence theorem in a premonoidal category: the left and right unitors at the
tensor unit coincide. -/
theorem leftUnitor_tensorUnit_eq_rightUnitor_tensorUnit :
    (leftUnitor (tensorUnit : C)).hom = (rightUnitor (tensorUnit : C)).hom := by
  let I : C := tensorUnit
  -- Step 1: Show `ρ_I ⋊ I = ρ_{I ⊗ I}` from right-unitor naturality.
  have h2 : ((rightUnitor I).hom ⋊ I) = (rightUnitor (I ⊗ₚ I)).hom := by
    rw [← cancel_mono (rightUnitor I).hom]
    exact rightUnitor_naturality (rightUnitor I).hom
  -- Step 2: Postcompose the pentagon at `(I, I, I, I)` with `I ⋉ (I ⋉ λ_I)` and reduce both sides.
  have hp :
      (((associator I I I).hom ⋊ I) ≫
        (associator I (I ⊗ₚ I) I).hom ≫
        (I ⋉ (associator I I I).hom)) ≫
        (I ⋉ (I ⋉ (leftUnitor I).hom)) =
      ((associator (I ⊗ₚ I) I I).hom ≫
        (associator I I (I ⊗ₚ I)).hom) ≫
        (I ⋉ (I ⋉ (leftUnitor I).hom)) :=
    congrArg (· ≫ (I ⋉ (I ⋉ (leftUnitor I).hom))) (pentagon I I I I)
  have hlhs :
      (((associator I I I).hom ⋊ I) ≫
        (associator I (I ⊗ₚ I) I).hom ≫
        (I ⋉ (associator I I I).hom)) ≫
        (I ⋉ (I ⋉ (leftUnitor I).hom)) =
      (((associator I I I).hom ≫ (I ⋉ (rightUnitor I).hom)) ⋊ I) ≫
        (associator I I I).hom := by
    calc
      (((associator I I I).hom ⋊ I) ≫
          (associator I (I ⊗ₚ I) I).hom ≫
          (I ⋉ (associator I I I).hom)) ≫
          (I ⋉ (I ⋉ (leftUnitor I).hom))
        = ((associator I I I).hom ⋊ I) ≫
            (associator I (I ⊗ₚ I) I).hom ≫
            (I ⋉ ((associator I I I).hom ≫ (I ⋉ (leftUnitor I).hom))) := by
          rw [Category.assoc, Category.assoc, BinoidalCategory.whiskerL_comp]
      _ = ((associator I I I).hom ⋊ I) ≫
            ((associator I (I ⊗ₚ I) I).hom ≫ (I ⋉ ((rightUnitor I).hom ⋊ I))) := by
          rw [triangle I I]
      _ = ((associator I I I).hom ⋊ I) ≫
            (((I ⋉ (rightUnitor I).hom) ⋊ I) ≫ (associator I I I).hom) := by
          rw [← associator_naturality_middle I (rightUnitor I).hom I]
      _ = (((associator I I I).hom ≫ (I ⋉ (rightUnitor I).hom)) ⋊ I) ≫
            (associator I I I).hom := by
          rw [← Category.assoc, ← BinoidalCategory.whiskerR_comp]
  have hrhs :
      ((associator (I ⊗ₚ I) I I).hom ≫
        (associator I I (I ⊗ₚ I)).hom) ≫
        (I ⋉ (I ⋉ (leftUnitor I).hom)) =
      ((rightUnitor (I ⊗ₚ I)).hom ⋊ I) ≫ (associator I I I).hom := by
    calc
      ((associator (I ⊗ₚ I) I I).hom ≫
          (associator I I (I ⊗ₚ I)).hom) ≫
          (I ⋉ (I ⋉ (leftUnitor I).hom))
        = (associator (I ⊗ₚ I) I I).hom ≫
            ((associator I I (I ⊗ₚ I)).hom ≫ (I ⋉ (I ⋉ (leftUnitor I).hom))) := by
          rw [Category.assoc]
      _ = ((associator (I ⊗ₚ I) I I).hom ≫ ((I ⊗ₚ I) ⋉ (leftUnitor I).hom)) ≫
            (associator I I I).hom := by
          rw [← associator_naturality_right I I (leftUnitor I).hom, Category.assoc]
      _ = ((rightUnitor (I ⊗ₚ I)).hom ⋊ I) ≫ (associator I I I).hom := by
          rw [triangle (I ⊗ₚ I) I]
  -- Step 3: Cancel `α_{I,I,I}` and `ρ` to obtain `α_{I,I,I} ≫ (I ⋉ ρ_I) = ρ_{I ⊗ I}`.
  have h3 : (associator I I I).hom ≫ (I ⋉ (rightUnitor I).hom) =
      (rightUnitor (I ⊗ₚ I)).hom := by
    have h4 : (((associator I I I).hom ≫ (I ⋉ (rightUnitor I).hom)) ⋊ I) =
        ((rightUnitor (I ⊗ₚ I)).hom ⋊ I) := by
      rw [← cancel_mono (associator I I I).hom, ← hlhs, hp, hrhs]
    have h5 := congrArg (· ≫ (rightUnitor (I ⊗ₚ I)).hom) h4
    rw [rightUnitor_naturality, rightUnitor_naturality,
      cancel_epi (rightUnitor ((I ⊗ₚ I) ⊗ₚ I)).hom] at h5
    exact h5
  -- Step 4: Compare with the triangle identity at `(I, I)` and cancel `I ⋉ -` via `λ`.
  have h6 : (I ⋉ (leftUnitor I).hom) = (I ⋉ (rightUnitor I).hom) := by
    rw [← cancel_epi (associator I I I).hom, triangle I I, h2, h3]
  have h7 := congrArg (· ≫ (leftUnitor I).hom) h6
  rw [leftUnitor_naturality (leftUnitor I).hom,
    leftUnitor_naturality (rightUnitor I).hom,
    cancel_epi (leftUnitor (I ⊗ₚ I)).hom] at h7
  exact h7

end Coherence

section FromMonoidal
attribute [local instance] BinoidalCategory.ofMonoidalCategory

/-- Every monoidal category is canonically a premonoidal category. -/
@[expose, instance_reducible]
def ofMonoidalCategory (C : Type u) [Category.{v} C] [MonoidalCategory C] :
    PremonoidalCategory C where
  toBinoidalCategory := BinoidalCategory.ofMonoidalCategory C
  tensorUnit := MonoidalCategory.tensorUnit C
  associator := MonoidalCategory.associator
  associator_central X Y Z :=
    BinoidalCategory.isCentral_of_monoidal (MonoidalCategory.associator X Y Z).hom
  associator_naturality_left := fun {X₁ X₂} f Y Z ↦ by
    simp only [BinoidalCategory.whiskerR, eqToHom_refl, Category.id_comp, Category.comp_id]
    exact MonoidalCategory.associator_naturality_left f Y Z
  associator_naturality_middle := fun X {Y₁ Y₂} g Z ↦ by
    simp only [BinoidalCategory.whiskerL, BinoidalCategory.whiskerR, eqToHom_refl,
      Category.id_comp, Category.comp_id]
    exact MonoidalCategory.associator_naturality_middle X g Z
  associator_naturality_right := fun X Y {Z₁ Z₂} h ↦ by
    simp only [BinoidalCategory.whiskerL, eqToHom_refl, Category.id_comp, Category.comp_id]
    exact MonoidalCategory.associator_naturality_right X Y h
  leftUnitor := MonoidalCategory.leftUnitor
  leftUnitor_central X :=
    BinoidalCategory.isCentral_of_monoidal (MonoidalCategory.leftUnitor X).hom
  leftUnitor_naturality := fun {X₁ X₂} f ↦ by
    simp only [BinoidalCategory.whiskerL, eqToHom_refl, Category.id_comp, Category.comp_id]
    exact MonoidalCategory.leftUnitor_naturality f
  rightUnitor := MonoidalCategory.rightUnitor
  rightUnitor_central X :=
    BinoidalCategory.isCentral_of_monoidal (MonoidalCategory.rightUnitor X).hom
  rightUnitor_naturality := fun {X₁ X₂} f ↦ by
    simp only [BinoidalCategory.whiskerR, eqToHom_refl, Category.id_comp, Category.comp_id]
    exact MonoidalCategory.rightUnitor_naturality f
  pentagon W X Y Z := by
    simp only [BinoidalCategory.whiskerL, BinoidalCategory.whiskerR, eqToHom_refl,
      Category.id_comp, Category.comp_id]
    exact MonoidalCategory.pentagon W X Y Z
  triangle X Y := by
    simp only [BinoidalCategory.whiskerL, BinoidalCategory.whiskerR, eqToHom_refl,
      Category.id_comp, Category.comp_id]
    exact MonoidalCategory.triangle X Y

attribute [scoped instance] ofMonoidalCategory

end FromMonoidal

end PremonoidalCategory

namespace BinoidalCategory

section Center
variable {C : Type u} [Category.{v} C] [PremonoidalCategory C]

/-- In a premonoidal category, left whiskering preserves central morphisms. -/
theorem IsCentral.whiskerL (X : C) {Y₁ Y₂ : C} {g : Y₁ ⟶ Y₂} (hg : IsCentral g) :
    IsCentral (X ⋉ g) := by
  refine ⟨fun {W₁ W₂} h ↦ ?_, fun {W₁ W₂} h ↦ ?_⟩
  · refine (cancel_mono (PremonoidalCategory.associator X Y₂ W₂).hom).mp ?_
    rw [Category.assoc, PremonoidalCategory.associator_naturality_right, ← Category.assoc,
      PremonoidalCategory.associator_naturality_middle, Category.assoc, ← whiskerL_comp,
      hg.left_comm h, whiskerL_comp, ← Category.assoc,
      ← PremonoidalCategory.associator_naturality_right, Category.assoc,
      ← PremonoidalCategory.associator_naturality_middle, ← Category.assoc]
  · refine (cancel_epi (PremonoidalCategory.associator W₁ X Y₁).hom).mp ?_
    rw [← Category.assoc, ← PremonoidalCategory.associator_naturality_right, Category.assoc,
      ← PremonoidalCategory.associator_naturality_left, ← Category.assoc,
      hg.right_comm (h ⋊ X), Category.assoc, PremonoidalCategory.associator_naturality_right,
      ← Category.assoc, PremonoidalCategory.associator_naturality_left, Category.assoc]

/-- In a premonoidal category, right whiskering preserves central morphisms. -/
theorem IsCentral.whiskerR {X₁ X₂ : C} {f : X₁ ⟶ X₂} (hf : IsCentral f) (Y : C) :
    IsCentral (f ⋊ Y) := by
  refine ⟨fun {W₁ W₂} h ↦ ?_, fun {W₁ W₂} h ↦ ?_⟩
  · refine (cancel_mono (PremonoidalCategory.associator X₂ Y W₂).hom).mp ?_
    rw [Category.assoc, PremonoidalCategory.associator_naturality_right, ← Category.assoc,
      PremonoidalCategory.associator_naturality_left, Category.assoc,
      hf.left_comm (Y ⋉ h), ← Category.assoc,
      ← PremonoidalCategory.associator_naturality_right, Category.assoc,
      ← PremonoidalCategory.associator_naturality_left, ← Category.assoc]
  · refine (cancel_epi (PremonoidalCategory.associator W₁ X₁ Y).hom).mp ?_
    rw [← Category.assoc, ← PremonoidalCategory.associator_naturality_middle, Category.assoc,
      ← PremonoidalCategory.associator_naturality_left, ← Category.assoc, ← whiskerR_comp,
      hf.right_comm h, whiskerR_comp, Category.assoc,
      PremonoidalCategory.associator_naturality_middle, ← Category.assoc,
      PremonoidalCategory.associator_naturality_left, Category.assoc]

end Center

/-- The center `Center C` of a binoidal category `C` is the wide subcategory consisting of all
objects of `C` and all central morphisms. -/
structure Center (C : Type u) [Category.{v} C] [BinoidalCategory C] where
  /-- View an object of `C` as an object of `Center C`. -/
  of ::
  /-- The underlying object in `C`. -/
  as : C

instance instCategoryCenter (C : Type u) [Category.{v} C] [BinoidalCategory C] :
    Category.{v} (Center C) where
  Hom X Y := { f : X.as ⟶ Y.as // IsCentral f }
  id X := ⟨𝟙 X.as, isCentral_id X.as⟩
  comp f g := ⟨f.val ≫ g.val, f.property.comp g.property⟩

/-- The center of a premonoidal category is canonically a monoidal category. -/
instance instMonoidalCategoryCenter (C : Type u) [Category.{v} C] [PremonoidalCategory C] :
    MonoidalCategory (Center C) where
  tensorObj X Y := ⟨X.as ⊗ₚ Y.as⟩
  whiskerLeft X _ _ g := ⟨X.as ⋉ g.val, g.property.whiskerL X.as⟩
  whiskerRight f Y := ⟨f.val ⋊ Y.as, f.property.whiskerR Y.as⟩
  tensorUnit := ⟨PremonoidalCategory.tensorUnit⟩
  associator X Y Z :=
    { hom := ⟨(PremonoidalCategory.associator X.as Y.as Z.as).hom,
        PremonoidalCategory.associator_central X.as Y.as Z.as⟩
      inv := ⟨(PremonoidalCategory.associator X.as Y.as Z.as).inv,
        (PremonoidalCategory.associator_central X.as Y.as Z.as).inv _⟩
      hom_inv_id := Subtype.ext (PremonoidalCategory.associator X.as Y.as Z.as).hom_inv_id
      inv_hom_id := Subtype.ext (PremonoidalCategory.associator X.as Y.as Z.as).inv_hom_id }
  leftUnitor X :=
    { hom := ⟨(PremonoidalCategory.leftUnitor X.as).hom,
        PremonoidalCategory.leftUnitor_central X.as⟩
      inv := ⟨(PremonoidalCategory.leftUnitor X.as).inv,
        (PremonoidalCategory.leftUnitor_central X.as).inv _⟩
      hom_inv_id := Subtype.ext (PremonoidalCategory.leftUnitor X.as).hom_inv_id
      inv_hom_id := Subtype.ext (PremonoidalCategory.leftUnitor X.as).inv_hom_id }
  rightUnitor X :=
    { hom := ⟨(PremonoidalCategory.rightUnitor X.as).hom,
        PremonoidalCategory.rightUnitor_central X.as⟩
      inv := ⟨(PremonoidalCategory.rightUnitor X.as).inv,
        (PremonoidalCategory.rightUnitor_central X.as).inv _⟩
      hom_inv_id := Subtype.ext (PremonoidalCategory.rightUnitor X.as).hom_inv_id
      inv_hom_id := Subtype.ext (PremonoidalCategory.rightUnitor X.as).inv_hom_id }
  id_tensorHom_id X₁ X₂ := by
    apply Subtype.ext
    change (𝟙 X₁.as ⋊ X₂.as) ≫ (X₁.as ⋉ 𝟙 X₂.as) = 𝟙 (X₁.as ⊗ₚ X₂.as)
    rw [whiskerR_id, whiskerL_id, Category.id_comp]
  tensorHom_comp_tensorHom {X₁ Y₁ Z₁ X₂ Y₂ Z₂} f₁ f₂ g₁ g₂ := by
    apply Subtype.ext
    change ((f₁.val ⋊ X₂.as) ≫ (Y₁.as ⋉ f₂.val)) ≫ ((g₁.val ⋊ Y₂.as) ≫ (Z₁.as ⋉ g₂.val)) =
      ((f₁.val ≫ g₁.val) ⋊ X₂.as) ≫ (Z₁.as ⋉ (f₂.val ≫ g₂.val))
    rw [whiskerR_comp, whiskerL_comp, Category.assoc, ← Category.assoc (Y₁.as ⋉ f₂.val),
      f₂.property.right_comm g₁.val, Category.assoc, Category.assoc]
  whiskerLeft_id X Y := Subtype.ext (whiskerL_id X.as Y.as)
  id_whiskerRight X Y := Subtype.ext (whiskerR_id X.as Y.as)
  associator_naturality {X₁ X₂ X₃ Y₁ Y₂ Y₃} f g h := by
    apply Subtype.ext
    dsimp [MonoidalCategory.tensorHom, CategoryStruct.comp]
    simp only [whiskerR_comp, whiskerL_comp, Category.assoc,
      PremonoidalCategory.associator_naturality]
  leftUnitor_naturality f := Subtype.ext (PremonoidalCategory.leftUnitor_naturality f.val)
  rightUnitor_naturality f := Subtype.ext (PremonoidalCategory.rightUnitor_naturality f.val)
  pentagon W X Y Z := Subtype.ext (PremonoidalCategory.pentagon W.as X.as Y.as Z.as)
  triangle X Y := Subtype.ext (PremonoidalCategory.triangle X.as Y.as)

end BinoidalCategory

/-- A strict premonoidal category is a premonoidal category whose tensor product is strictly
associative and unital on objects, with structural isomorphisms given by `eqToIso`. -/
class StrictPremonoidalCategory (C : Type u) [Category.{v} C] extends PremonoidalCategory C where
  /-- Strict associativity on objects. -/
  tensor_assoc (X Y Z : C) : (X ⊗ₚ Y) ⊗ₚ Z = X ⊗ₚ (Y ⊗ₚ Z)
  /-- Strict left unit law on objects. -/
  left_tensor_unit (X : C) : tensorUnit ⊗ₚ X = X
  /-- Strict right unit law on objects. -/
  right_tensor_unit (X : C) : X ⊗ₚ tensorUnit = X
  /-- The associator equals `eqToIso` of strict associativity. -/
  associator_eq (X Y Z : C) : associator X Y Z = eqToIso (tensor_assoc X Y Z)
  /-- The left unitor equals `eqToIso` of the strict left unit law. -/
  leftUnitor_eq (X : C) : leftUnitor X = eqToIso (left_tensor_unit X)
  /-- The right unitor equals `eqToIso` of the strict right unit law. -/
  rightUnitor_eq (X : C) : rightUnitor X = eqToIso (right_tensor_unit X)

namespace StrictPremonoidalCategory

/-- Construct a `StrictPremonoidalCategory` from a `BinoidalCategory` with strict associativity and
unit laws on objects and naturality of `eqToHom` whiskering; centrality, pentagon, and triangle
coherence hold automatically. -/
@[expose, instance_reducible]
def mk' {C : Type u} [Category.{v} C] [BinoidalCategory C]
    (tensorUnit : C)
    (tensor_assoc : ∀ X Y Z : C, (X ⊗ₚ Y) ⊗ₚ Z = X ⊗ₚ (Y ⊗ₚ Z))
    (left_tensor_unit : ∀ X : C, tensorUnit ⊗ₚ X = X)
    (right_tensor_unit : ∀ X : C, X ⊗ₚ tensorUnit = X)
    (whisker_assoc_left : ∀ {X₁ X₂ : C} (f : X₁ ⟶ X₂) (Y Z : C),
      ((f ⋊ Y) ⋊ Z) ≫ eqToHom (tensor_assoc X₂ Y Z) =
        eqToHom (tensor_assoc X₁ Y Z) ≫ (f ⋊ (Y ⊗ₚ Z)))
    (whisker_assoc_middle : ∀ (X : C) {Y₁ Y₂ : C} (g : Y₁ ⟶ Y₂) (Z : C),
      ((X ⋉ g) ⋊ Z) ≫ eqToHom (tensor_assoc X Y₂ Z) =
        eqToHom (tensor_assoc X Y₁ Z) ≫ (X ⋉ (g ⋊ Z)))
    (whisker_assoc_right : ∀ (X Y : C) {Z₁ Z₂ : C} (h : Z₁ ⟶ Z₂),
      ((X ⊗ₚ Y) ⋉ h) ≫ eqToHom (tensor_assoc X Y Z₂) =
        eqToHom (tensor_assoc X Y Z₁) ≫ (X ⋉ (Y ⋉ h)))
    (whisker_left_unit : ∀ {X₁ X₂ : C} (f : X₁ ⟶ X₂),
      (tensorUnit ⋉ f) ≫ eqToHom (left_tensor_unit X₂) = eqToHom (left_tensor_unit X₁) ≫ f)
    (whisker_right_unit : ∀ {X₁ X₂ : C} (f : X₁ ⟶ X₂),
      (f ⋊ tensorUnit) ≫ eqToHom (right_tensor_unit X₂) = eqToHom (right_tensor_unit X₁) ≫ f) :
    StrictPremonoidalCategory C where
  tensorUnit := tensorUnit
  associator X Y Z := eqToIso (tensor_assoc X Y Z)
  associator_central X Y Z := BinoidalCategory.isCentral_eqToHom (tensor_assoc X Y Z)
  associator_naturality_left := whisker_assoc_left
  associator_naturality_middle := whisker_assoc_middle
  associator_naturality_right := whisker_assoc_right
  leftUnitor X := eqToIso (left_tensor_unit X)
  leftUnitor_central X := BinoidalCategory.isCentral_eqToHom (left_tensor_unit X)
  leftUnitor_naturality := whisker_left_unit
  rightUnitor X := eqToIso (right_tensor_unit X)
  rightUnitor_central X := BinoidalCategory.isCentral_eqToHom (right_tensor_unit X)
  rightUnitor_naturality := whisker_right_unit
  pentagon W X Y Z := by
    simp
  triangle X Y := by
    simp
  tensor_assoc := tensor_assoc
  left_tensor_unit := left_tensor_unit
  right_tensor_unit := right_tensor_unit
  associator_eq _ _ _ := rfl
  leftUnitor_eq _ := rfl
  rightUnitor_eq _ := rfl

end StrictPremonoidalCategory

/-! ### 4. The Funny Tensor Product of Categories -/

/-- Object wrapper for the funny tensor product `C □ D` of two categories `C` and `D`. -/
structure FunnyTensor (C : Type u₁) (D : Type u₂) where
  /-- Wrap a pair `(c, d) : C × D` as an object of `FunnyTensor C D`. -/
  mk ::
  /-- Underlying pair of objects in `C × D`. -/
  toProdObj : C × D

namespace FunnyTensor

section Objects
variable {C : Type u₁} {D : Type u₂}

/-- First coordinate of an object in `FunnyTensor C D`. -/
@[expose]
def fst (x : FunnyTensor C D) : C := x.toProdObj.1

/-- Second coordinate of an object in `FunnyTensor C D`. -/
@[expose]
def snd (x : FunnyTensor C D) : D := x.toProdObj.2

@[ext]
theorem ext {x y : FunnyTensor C D} (h₁ : x.fst = y.fst) (h₂ : x.snd = y.snd) : x = y := by
  rcases x with ⟨⟨c₁, d₁⟩⟩
  rcases y with ⟨⟨c₂, d₂⟩⟩
  cases h₁
  cases h₂
  rfl

end Objects

section PathQuotient
variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]

/-- Free paths built from left coordinate steps `(f, d)` and right coordinate steps `(c, g)`. -/
inductive FunnyPath :
    FunnyTensor C D → FunnyTensor C D → Type (max u₁ v₁ u₂ v₂)
  | /-- Empty path at an object `x`. -/
    nil (x : FunnyTensor C D) : FunnyPath x x
  | /-- Left coordinate step `f : c₁ ⟶ c₂` at fixed `d`, followed by `p`. -/
    consLeft {c₁ c₂ : C} (f : c₁ ⟶ c₂) (d : D) {z : FunnyTensor C D}
      (p : FunnyPath (mk (c₂, d)) z) : FunnyPath (mk (c₁, d)) z
  | /-- Right coordinate step `g : d₁ ⟶ d₂` at fixed `c`, followed by `p`. -/
    consRight (c : C) {d₁ d₂ : D} (g : d₁ ⟶ d₂) {z : FunnyTensor C D}
      (p : FunnyPath (mk (c, d₂)) z) : FunnyPath (mk (c, d₁)) z

/-- Concatenation of free paths in `FunnyTensor C D`. -/
@[expose]
def FunnyPath.append :
    {x y z : FunnyTensor C D} → FunnyPath x y → FunnyPath y z → FunnyPath x z
  | _, _, _, .nil _, q => q
  | _, _, _, .consLeft f d p, q => .consLeft f d (p.append q)
  | _, _, _, .consRight c g p, q => .consRight c g (p.append q)

/-- Appending the empty path on the right leaves a path unchanged. -/
theorem FunnyPath.append_nil {x y : FunnyTensor C D} (p : FunnyPath x y) :
    p.append (.nil y) = p := by
  induction p with
  | nil _ => rfl
  | consLeft f d p ih => simp [FunnyPath.append, ih]
  | consRight c g p ih => simp [FunnyPath.append, ih]

/-- Path concatenation in `FunnyTensor C D` is associative. -/
theorem FunnyPath.append_assoc {w x y z : FunnyTensor C D}
    (p : FunnyPath w x) (q : FunnyPath x y) (r : FunnyPath y z) :
    (p.append q).append r = p.append (q.append r) := by
  induction p with
  | nil _ => rfl
  | consLeft f d p ih => simp [FunnyPath.append, ih]
  | consRight c g p ih => simp [FunnyPath.append, ih]

/-- Congruence relation on `FunnyPath` generated by separate functoriality in each coordinate. -/
inductive FunnyRel :
    ∀ {x y : FunnyTensor C D}, FunnyPath x y → FunnyPath x y → Prop
  | /-- Reflexivity. -/
    refl {x y : FunnyTensor C D} (p : FunnyPath x y) : FunnyRel p p
  | /-- Symmetry. -/
    symm {x y : FunnyTensor C D} {p q : FunnyPath x y} (h : FunnyRel p q) : FunnyRel q p
  | /-- Transitivity. -/
    trans {x y : FunnyTensor C D} {p q r : FunnyPath x y}
      (h₁ : FunnyRel p q) (h₂ : FunnyRel q r) : FunnyRel p r
  | /-- Congruence under left step prepending. -/
    congrLeft {c₁ c₂ : C} (f : c₁ ⟶ c₂) (d : D) {z : FunnyTensor C D}
      {p q : FunnyPath (mk (c₂, d)) z} (h : FunnyRel p q) :
      FunnyRel (.consLeft f d p) (.consLeft f d q)
  | /-- Congruence under right step prepending. -/
    congrRight (c : C) {d₁ d₂ : D} (g : d₁ ⟶ d₂) {z : FunnyTensor C D}
      {p q : FunnyPath (mk (c, d₂)) z} (h : FunnyRel p q) :
      FunnyRel (.consRight c g p) (.consRight c g q)
  | /-- Left identity law. -/
    idLeft (c : C) (d : D) {z : FunnyTensor C D} (p : FunnyPath (mk (c, d)) z) :
      FunnyRel (.consLeft (𝟙 c) d p) p
  | /-- Left composition law. -/
    compLeft {c₁ c₂ c₃ : C} (f₁ : c₁ ⟶ c₂) (f₂ : c₂ ⟶ c₃) (d : D) {z : FunnyTensor C D}
      (p : FunnyPath (mk (c₃, d)) z) :
      FunnyRel (.consLeft (f₁ ≫ f₂) d p) (.consLeft f₁ d (.consLeft f₂ d p))
  | /-- Right identity law. -/
    idRight (c : C) (d : D) {z : FunnyTensor C D} (p : FunnyPath (mk (c, d)) z) :
      FunnyRel (.consRight c (𝟙 d) p) p
  | /-- Right composition law. -/
    compRight (c : C) {d₁ d₂ d₃ : D} (g₁ : d₁ ⟶ d₂) (g₂ : d₂ ⟶ d₃) {z : FunnyTensor C D}
      (p : FunnyPath (mk (c, d₃)) z) :
      FunnyRel (.consRight c (g₁ ≫ g₂) p) (.consRight c g₁ (.consRight c g₂ p))

/-- Left congruence of `FunnyRel` under path concatenation. -/
theorem FunnyRel.append_left {x y z : FunnyTensor C D}
    (p : FunnyPath x y) {q₁ q₂ : FunnyPath y z} (hq : FunnyRel q₁ q₂) :
    FunnyRel (p.append q₁) (p.append q₂) := by
  induction p with
  | nil _ => exact hq
  | consLeft f d p ih => exact .congrLeft f d (ih hq)
  | consRight c g p ih => exact .congrRight c g (ih hq)

/-- Right congruence of `FunnyRel` under path concatenation. -/
theorem FunnyRel.append_right {x y z : FunnyTensor C D}
    {p₁ p₂ : FunnyPath x y} (hp : FunnyRel p₁ p₂) (q : FunnyPath y z) :
    FunnyRel (p₁.append q) (p₂.append q) := by
  induction hp with
  | refl p => exact .refl _
  | symm _ ih => exact .symm (ih q)
  | trans _ _ ih₁ ih₂ => exact .trans (ih₁ q) (ih₂ q)
  | congrLeft f d _ ih => exact .congrLeft f d (ih q)
  | congrRight c g _ ih => exact .congrRight c g (ih q)
  | idLeft c d p => exact .idLeft c d (p.append q)
  | compLeft f₁ f₂ d p => exact .compLeft f₁ f₂ d (p.append q)
  | idRight c d p => exact .idRight c d (p.append q)
  | compRight c g₁ g₂ p => exact .compRight c g₁ g₂ (p.append q)

/-- Setoid on `FunnyPath x y` generated by separate functoriality in each coordinate. -/
@[expose]
def funnySetoid (x y : FunnyTensor C D) : Setoid (FunnyPath x y) where
  r := FunnyRel
  iseqv := ⟨FunnyRel.refl, FunnyRel.symm, FunnyRel.trans⟩

instance instCategory : Category.{max u₁ v₁ u₂ v₂} (FunnyTensor C D) where
  Hom x y := Quotient (funnySetoid x y)
  id x := Quotient.mk _ (.nil x)
  comp := Quotient.map₂ FunnyPath.append fun _ _ hp _ _ hq ↦
    .trans (.append_right hp _) (.append_left _ hq)
  id_comp := by
    rintro x y ⟨p⟩
    rfl
  comp_id := by
    rintro x y ⟨p⟩
    exact Quotient.sound (by rw [FunnyPath.append_nil]; exact .refl p)
  assoc := by
    rintro w x y z ⟨p⟩ ⟨q⟩ ⟨r⟩
    exact Quotient.sound (by rw [FunnyPath.append_assoc]; exact .refl _)

/-- Generator morphism `(f, id_d) : mk (c₁, d) ⟶ mk (c₂, d)` in `FunnyTensor C D`. -/
@[expose]
def inl {c₁ c₂ : C} (f : c₁ ⟶ c₂) (d : D) : mk (c₁, d) ⟶ mk (c₂, d) :=
  Quotient.mk _ (.consLeft f d (.nil _))

/-- Generator morphism `(id_c, g) : mk (c, d₁) ⟶ mk (c, d₂)` in `FunnyTensor C D`. -/
@[expose]
def inr (c : C) {d₁ d₂ : D} (g : d₁ ⟶ d₂) : mk (c, d₁) ⟶ mk (c, d₂) :=
  Quotient.mk _ (.consRight c g (.nil _))

@[simp]
theorem inl_id (c : C) (d : D) : inl (𝟙 c) d = 𝟙 (mk (c, d)) :=
  Quotient.sound (.idLeft c d (.nil _))

@[simp]
theorem inl_comp {c₁ c₂ c₃ : C} (f₁ : c₁ ⟶ c₂) (f₂ : c₂ ⟶ c₃) (d : D) :
    inl (f₁ ≫ f₂) d = inl f₁ d ≫ inl f₂ d :=
  Quotient.sound (.compLeft f₁ f₂ d (.nil _))

@[simp]
theorem inr_id (c : C) (d : D) : inr c (𝟙 d) = 𝟙 (mk (c, d)) :=
  Quotient.sound (.idRight c d (.nil _))

@[simp]
theorem inr_comp (c : C) {d₁ d₂ d₃ : D} (g₁ : d₁ ⟶ d₂) (g₂ : d₂ ⟶ d₃) :
    inr c (g₁ ≫ g₂) = inr c g₁ ≫ inr c g₂ :=
  Quotient.sound (.compRight c g₁ g₂ (.nil _))

/-- Right-whiskering inclusion functor `C ⥤ FunnyTensor C D` at a fixed object `d : D`. -/
@[expose]
def whiskerRightFunctor (d : D) : C ⥤ FunnyTensor C D where
  obj c := mk (c, d)
  map f := inl f d

/-- Left-whiskering inclusion functor `D ⥤ FunnyTensor C D` at a fixed object `c : C`. -/
@[expose]
def whiskerLeftFunctor (c : C) : D ⥤ FunnyTensor C D where
  obj d := mk (c, d)
  map g := inr c g

private theorem path_induction {P : ∀ {x y : FunnyTensor C D}, (x ⟶ y) → Prop}
    (hid : ∀ x, P (𝟙 x))
    (hinl : ∀ {c₁ c₂ : C} (f : c₁ ⟶ c₂) (d : D) {z : FunnyTensor C D}
      (m : mk (c₂, d) ⟶ z), P m → P (inl f d ≫ m))
    (hinr : ∀ (c : C) {d₁ d₂ : D} (g : d₁ ⟶ d₂) {z : FunnyTensor C D}
      (m : mk (c, d₂) ⟶ z), P m → P (inr c g ≫ m))
    {x y : FunnyTensor C D} (p : FunnyPath x y) : P (Quotient.mk _ p) := by
  induction p with
  | nil x => exact hid x
  | consLeft f d p ih => exact hinl f d (Quotient.mk _ p) ih
  | consRight c g p ih => exact hinr c g (Quotient.mk _ p) ih

/-- Induction principle on morphisms in `FunnyTensor C D`: every morphism is generated from
identities by post-composing with `inl` and `inr` steps. -/
theorem hom_induction {P : ∀ {x y : FunnyTensor C D}, (x ⟶ y) → Prop}
    (hid : ∀ x, P (𝟙 x))
    (hinl : ∀ {c₁ c₂ : C} (f : c₁ ⟶ c₂) (d : D) {z : FunnyTensor C D}
      (m : mk (c₂, d) ⟶ z), P m → P (inl f d ≫ m))
    (hinr : ∀ (c : C) {d₁ d₂ : D} (g : d₁ ⟶ d₂) {z : FunnyTensor C D}
      (m : mk (c, d₂) ⟶ z), P m → P (inr c g ≫ m))
    {x y : FunnyTensor C D} (m : x ⟶ y) : P m :=
  Quotient.inductionOn m (path_induction hid hinl hinr)

section UniversalProperty
variable {E : Type u₃} [Category.{v₃} E]

/-- Evaluation of a free path in `FunnyTensor C D` along object-compatible functor families
`F` and `G`. -/
@[expose]
def evalPath (F : D → (C ⥤ E)) (G : C → (D ⥤ E))
    (hobj : ∀ (c : C) (d : D), (F d).obj c = (G c).obj d) :
    ∀ {x y : FunnyTensor C D}, FunnyPath x y →
      ((F x.toProdObj.2).obj x.toProdObj.1 ⟶ (F y.toProdObj.2).obj y.toProdObj.1)
  | _, _, .nil x => 𝟙 ((F x.toProdObj.2).obj x.toProdObj.1)
  | _, _, .consLeft f d p => (F d).map f ≫ evalPath F G hobj p
  | _, _, .consRight c g p =>
      eqToHom (hobj c _) ≫ (G c).map g ≫ eqToHom (hobj c _).symm ≫ evalPath F G hobj p

/-- `evalPath` respects the generating congruence `FunnyRel`. -/
theorem evalPath_respects (F : D → (C ⥤ E)) (G : C → (D ⥤ E))
    (hobj : ∀ (c : C) (d : D), (F d).obj c = (G c).obj d)
    {x y : FunnyTensor C D} {p q : FunnyPath x y} (h : FunnyRel p q) :
    evalPath F G hobj p = evalPath F G hobj q := by
  induction h with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | congrLeft f d _ ih => simp [evalPath, ih]
  | congrRight c g _ ih => simp [evalPath, ih]
  | idLeft c d p => simp [evalPath]
  | compLeft f₁ f₂ d p => simp [evalPath]
  | idRight c d p => simp [evalPath]
  | compRight c g₁ g₂ p => simp [evalPath]

/-- `evalPath` sends path concatenation to morphism composition in `E`. -/
theorem evalPath_append (F : D → (C ⥤ E)) (G : C → (D ⥤ E))
    (hobj : ∀ (c : C) (d : D), (F d).obj c = (G c).obj d)
    {x y z : FunnyTensor C D} (p : FunnyPath x y) (q : FunnyPath y z) :
    evalPath F G hobj (p.append q) = evalPath F G hobj p ≫ evalPath F G hobj q := by
  induction p with
  | nil _ => simp [FunnyPath.append, evalPath]
  | consLeft f d p ih => simp [FunnyPath.append, evalPath, ih]
  | consRight c g p ih => simp [FunnyPath.append, evalPath, ih]

/-- Universal property of `FunnyTensor C D`: a pair of object-compatible functor families
`F : D → (C ⥤ E)` and `G : C → (D ⥤ E)` induces a unique functor `FunnyTensor C D ⥤ E`. -/
@[expose]
def lift (F : D → (C ⥤ E)) (G : C → (D ⥤ E))
    (hobj : ∀ (c : C) (d : D), (F d).obj c = (G c).obj d) :
    FunnyTensor C D ⥤ E where
  obj x := (F x.snd).obj x.fst
  map := Quotient.lift (evalPath F G hobj) fun _ _ h ↦ evalPath_respects F G hobj h
  map_id _ := rfl
  map_comp := by
    rintro x y z ⟨p⟩ ⟨q⟩
    exact evalPath_append F G hobj p q

@[simp]
theorem lift_obj (F : D → (C ⥤ E)) (G : C → (D ⥤ E))
    (hobj : ∀ (c : C) (d : D), (F d).obj c = (G c).obj d) (x : FunnyTensor C D) :
    (lift F G hobj).obj x = (F x.snd).obj x.fst :=
  rfl

@[simp]
theorem lift_map_inl (F : D → (C ⥤ E)) (G : C → (D ⥤ E))
    (hobj : ∀ (c : C) (d : D), (F d).obj c = (G c).obj d)
    {c₁ c₂ : C} (f : c₁ ⟶ c₂) (d : D) :
    (lift F G hobj).map (inl f d) = (F d).map f := by
  change (F d).map f ≫ 𝟙 _ = (F d).map f
  exact Category.comp_id _

@[simp]
theorem lift_map_inr (F : D → (C ⥤ E)) (G : C → (D ⥤ E))
    (hobj : ∀ (c : C) (d : D), (F d).obj c = (G c).obj d)
    (c : C) {d₁ d₂ : D} (g : d₁ ⟶ d₂) :
    (lift F G hobj).map (inr c g) =
      eqToHom (hobj c d₁) ≫ (G c).map g ≫ eqToHom (hobj c d₂).symm := by
  change eqToHom (hobj c d₁) ≫ (G c).map g ≫ eqToHom (hobj c d₂).symm ≫ 𝟙 _ = _
  simp

/-- Uniqueness for functors out of `FunnyTensor C D` agreeing strictly on objects and on all
generator morphisms `inl` and `inr`. -/
theorem functor_ext_of_eq {H₁ H₂ : FunnyTensor C D ⥤ E}
    (hobj : ∀ x, H₁.obj x = H₂.obj x)
    (hinl : ∀ {c₁ c₂ : C} (f : c₁ ⟶ c₂) (d : D),
      H₁.map (inl f d) ≫ eqToHom (hobj (mk (c₂, d))) =
        eqToHom (hobj (mk (c₁, d))) ≫ H₂.map (inl f d))
    (hinr : ∀ (c : C) {d₁ d₂ : D} (g : d₁ ⟶ d₂),
      H₁.map (inr c g) ≫ eqToHom (hobj (mk (c, d₂))) =
        eqToHom (hobj (mk (c, d₁))) ≫ H₂.map (inr c g)) :
    H₁ = H₂ := by
  refine Functor.ext hobj fun x y m ↦ ?_
  induction m using hom_induction with
  | hid x => simp
  | hinl f d m ih =>
      rw [H₁.map_comp, H₂.map_comp, Category.assoc, ih, ← Category.assoc, hinl, Category.assoc]
  | hinr c g m ih =>
      rw [H₁.map_comp, H₂.map_comp, Category.assoc, ih, ← Category.assoc, hinr, Category.assoc]

/-- Uniqueness of `FunnyTensor.lift`: any functor `H : FunnyTensor C D ⥤ E` agrees with
`lift` applied to its whiskered restrictions. -/
theorem functor_ext (H : FunnyTensor C D ⥤ E) :
    H = lift (fun d ↦ whiskerRightFunctor d ⋙ H) (fun c ↦ whiskerLeftFunctor c ⋙ H)
      (fun _ _ ↦ by rfl) := by
  refine functor_ext_of_eq (fun _ ↦ rfl) (fun f d ↦ ?_) (fun c {d₁ d₂} g ↦ ?_)
  · change H.map (inl f d) ≫ 𝟙 _ = 𝟙 _ ≫ (H.map (inl f d) ≫ 𝟙 _)
    simp
  · change H.map (inr c g) ≫ 𝟙 _ = 𝟙 _ ≫ (𝟙 _ ≫ H.map (inr c g) ≫ 𝟙 _ ≫ 𝟙 _)
    simp

end UniversalProperty

/-- Canonical comparison functor `FunnyTensor C D ⥤ C × D` collapsing the funny tensor product
onto the Cartesian product of categories. -/
@[expose]
def toProd : FunnyTensor C D ⥤ C × D :=
  lift
    (fun d ↦
      { obj := fun c ↦ (c, d)
        map := fun f ↦ (f, 𝟙 d) })
    (fun c ↦
      { obj := fun d ↦ (c, d)
        map := fun g ↦ (𝟙 c, g) })
    (fun _ _ ↦ rfl)

@[simp]
theorem toProd_obj (x : FunnyTensor C D) : toProd.obj x = x.toProdObj :=
  rfl

@[simp]
theorem toProd_map_inl {c₁ c₂ : C} (f : c₁ ⟶ c₂) (d : D) :
    toProd.map (inl f d) = (f, 𝟙 d) := by
  simp [toProd]
  rfl

@[simp]
theorem toProd_map_inr (c : C) {d₁ d₂ : D} (g : d₁ ⟶ d₂) :
    toProd.map (inr c g) = (𝟙 c, g) := by
  simp [toProd]
  rfl

end PathQuotient

/-! ### 5. Sharpness: Failure of Interchange in `FunnyTensor` -/

section Sharpness

private def flipFunctor (b : Bool) : ULift.{u} (Fin 2) ⥤ Type where
  obj _ := Bool
  map {x y} _ := TypeCat.ofHom (if x.down = y.down then id else if b then not else id)
  map_id x := by
    ext z
    simp
  map_comp {x y z} f g := by
    have hf : x ≤ y := leOfHom f
    have hg : y ≤ z := leOfHom g
    change (x.down : ℕ) ≤ y.down at hf
    change (y.down : ℕ) ≤ z.down at hg
    ext w
    rcases x with ⟨⟨_ | _ | x, hx⟩⟩ <;>
      rcases y with ⟨⟨_ | _ | y, hy⟩⟩ <;>
      rcases z with ⟨⟨_ | _ | z, hz⟩⟩ <;>
      simp only [Nat.reduceAdd] at hf hg <;>
      first
      | omega
      | (simp only [CategoryStruct.comp, TypeCat.Fun.comp, ConcreteCategory.hom]
         cases b <;> cases w <;> rfl)

private def idULiftFin2Functor : ULift.{u} (Fin 2) ⥤ Type where
  obj _ := Bool
  map _ := TypeCat.ofHom id

/-- Sharpness of the funny tensor product: on `C = ULift (Fin 2)` and `D = ULift (Fin 2)`, the
interchange square `inl f ⟨0⟩ ≫ inr ⟨1⟩ g = inr ⟨0⟩ g ≫ inl f ⟨1⟩` fails for the unique
non-identity arrows `f` and `g`. -/
theorem interchange_ne_ulift_fin2 :
    let c₀ : ULift.{u₁} (Fin 2) := ⟨0⟩
    let c₁ : ULift.{u₁} (Fin 2) := ⟨1⟩
    let d₀ : ULift.{u₂} (Fin 2) := ⟨0⟩
    let d₁ : ULift.{u₂} (Fin 2) := ⟨1⟩
    let f : c₀ ⟶ c₁ := homOfLE (by decide)
    let g : d₀ ⟶ d₁ := homOfLE (by decide)
    inl f d₀ ≫ inr c₁ g ≠ inr c₀ g ≫ inl f d₁ := by
  intro c₀ c₁ d₀ d₁ f g h
  let H : FunnyTensor (ULift.{u₁} (Fin 2)) (ULift.{u₂} (Fin 2)) ⥤ Type :=
    lift (fun d ↦ flipFunctor (d.down == 1)) (fun _ ↦ idULiftFin2Functor) (fun _ _ ↦ rfl)
  have hval := congrFun (congrArg (fun m ↦ (H.map m : Bool → Bool)) h) true
  have hlhs : (H.map (inl f d₀ ≫ inr c₁ g) : Bool → Bool) true = true := by
    rw [Functor.map_comp]
    rfl
  have hrhs : (H.map (inr c₀ g ≫ inl f d₁) : Bool → Bool) true = false := by
    rw [Functor.map_comp]
    rfl
  rw [hlhs, hrhs] at hval
  cases hval

/-- Consequently, the comparison functor `FunnyTensor.toProd` into the Cartesian product is not
faithful on `ULift (Fin 2)`. -/
theorem not_faithful_toProd_ulift_fin2 :
    ¬ (toProd (C := ULift.{u₁} (Fin 2)) (D := ULift.{u₂} (Fin 2))).Faithful := by
  intro hfaith
  apply interchange_ne_ulift_fin2.{u₁, u₂}
  apply (@toProd (ULift.{u₁} (Fin 2)) _ (ULift.{u₂} (Fin 2)) _).map_injective
  ext <;> simp

end Sharpness

end FunnyTensor

end CategoryTheory
