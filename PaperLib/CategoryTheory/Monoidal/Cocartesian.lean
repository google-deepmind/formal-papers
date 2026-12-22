/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

import Mathlib.CategoryTheory.Limits.Types.Colimits
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic
public import Mathlib.CategoryTheory.Monoidal.OfHasFiniteProducts
public import Mathlib.CategoryTheory.Monoidal.Opposite

/-!
# Cocartesian Monoidal Categories

This module develops the dual of `CategoryTheory.CartesianMonoidalCategory`: a **cocartesian
monoidal category** (`CategoryTheory.CocartesianMonoidalCategory`) is a monoidal category whose
monoidal unit `𝟙_ C` is an initial object and whose monoidal product `X ⊗ Y` is a binary coproduct
of `X` and `Y` with injections determined by the unitors and initiality of `𝟙_ C`.

All results are proved under standard Lean axioms.

## Main definitions

* `CategoryTheory.CocartesianMonoidalCategory`: monoidal category with initial tensor unit and
  binary coproduct tensor product.
* `CategoryTheory.CocartesianMonoidalCategory.fromUnit`: unique morphism `𝟙_ C ⟶ X`.
* `CategoryTheory.CocartesianMonoidalCategory.desc`: copairing morphism `X ⊗ Y ⟶ Z`.
* `CategoryTheory.CocartesianMonoidalCategory.descEquiv`: couniversal equivalence
  `(X ⟶ Z) × (Y ⟶ Z) ≃ (X ⊗ Y ⟶ Z)`.
* `CategoryTheory.BraidedCategory.ofCocartesianMonoidalCategory`,
  `CategoryTheory.SymmetricCategory.ofCocartesianMonoidalCategory`: canonical symmetric braiding
  on any cocartesian monoidal category.
* `CategoryTheory.CocartesianMonoidalCategory.ofHasFiniteCoproducts`,
  `CategoryTheory.CocartesianMonoidalCategory.types`,
  `CategoryTheory.CocartesianMonoidalCategory.instOpposite`: cocartesian monoidal structures from
  finite coproducts, on `Type u`, and on the opposite of a Cartesian monoidal category.

## Main results

* `CategoryTheory.CocartesianMonoidalCategory.fromUnit_unique`,
  `CategoryTheory.CocartesianMonoidalCategory.hom_ext`,
  `CategoryTheory.CocartesianMonoidalCategory.desc_unique`,
  `CategoryTheory.CocartesianMonoidalCategory.desc_comp`: initiality and copairing calculus.
* `CategoryTheory.CocartesianMonoidalCategory.inl_whiskerLeft`,
  `CategoryTheory.CocartesianMonoidalCategory.inr_whiskerLeft`,
  `CategoryTheory.CocartesianMonoidalCategory.inl_whiskerRight`,
  `CategoryTheory.CocartesianMonoidalCategory.inr_whiskerRight`,
  `CategoryTheory.CocartesianMonoidalCategory.inl_tensorHom`,
  `CategoryTheory.CocartesianMonoidalCategory.inr_tensorHom`,
  `CategoryTheory.CocartesianMonoidalCategory.inl_inl_associator_hom`,
  `CategoryTheory.CocartesianMonoidalCategory.inr_inl_associator_hom`,
  `CategoryTheory.CocartesianMonoidalCategory.inr_associator_hom`: compatibility of coproduct
  injections with whiskering, tensoring, and associators.
* `CategoryTheory.CocartesianMonoidalCategory.inl_op`,
  `CategoryTheory.CocartesianMonoidalCategory.inr_op`,
  `CategoryTheory.CocartesianMonoidalCategory.fromUnit_op`,
  `CategoryTheory.CocartesianMonoidalCategory.desc_op`: opposite-category duality identities.

## References

* S. Mac Lane, *Categories for the Working Mathematician*, 2nd ed., Springer, 1998,
  doi:10.1007/978-1-4612-9839-7.
* P. Selinger, *A survey of graphical languages for monoidal categories*, Lecture Notes in Phys.
  813 (2010), 289–355, doi:10.1007/978-3-642-12821-9_4.
* Masahito Hasegawa, Jean-Simon Pacaud Lemay, *Traced Monads and Hopf Monads*, arXiv:2208.06529
  (2022) (source licensed under CC BY 4.0).
-/

public section

universe v u

open CategoryTheory.Category CategoryTheory.MonoidalCategory

namespace CategoryTheory

/-- A **cocartesian monoidal category** is a monoidal category whose monoidal unit `𝟙_ C` is an
initial object and whose monoidal product `X ⊗ Y` is a binary coproduct of `X` and `Y` with
injections `inl X Y = (ρ_ X).inv ≫ X ◁ isInitialTensorUnit.to Y` and
`inr X Y = (λ_ Y).inv ≫ isInitialTensorUnit.to X ▷ Y`. -/
class CocartesianMonoidalCategory (C : Type u) [Category.{v} C] extends
    MonoidalCategory C where
  /-- The monoidal unit `𝟙_ C` is an initial object. -/
  isInitialTensorUnit : Limits.IsInitial (𝟙_ C)
  /-- The first coproduct injection `X ⟶ X ⊗ Y`. -/
  inl (X Y : C) : X ⟶ X ⊗ Y
  /-- The second coproduct injection `Y ⟶ X ⊗ Y`. -/
  inr (X Y : C) : Y ⟶ X ⊗ Y
  /-- Coherence defining `inl X Y` from the right unitor and initiality of `𝟙_ C`. -/
  inl_def (X Y : C) :
    inl X Y = (ρ_ X).inv ≫ X ◁ isInitialTensorUnit.to Y := by cat_disch
  /-- Coherence defining `inr X Y` from the left unitor and initiality of `𝟙_ C`. -/
  inr_def (X Y : C) :
    inr X Y = (λ_ Y).inv ≫ isInitialTensorUnit.to X ▷ Y := by cat_disch
  /-- The monoidal product `X ⊗ Y` equipped with `inl X Y` and `inr X Y` is a binary coproduct. -/
  tensorProductIsBinaryCoproduct (X Y : C) :
    Limits.IsColimit (Limits.BinaryCofan.mk (inl X Y) (inr X Y))

namespace CocartesianMonoidalCategory

section API

variable {C : Type u} [Category.{v} C] [CocartesianMonoidalCategory C]

/-- The unique morphism from the initial monoidal unit `𝟙_ C` to `X`. -/
@[expose]
def fromUnit (X : C) : 𝟙_ C ⟶ X :=
  isInitialTensorUnit.to X

/-- Definitional unfolding of `CocartesianMonoidalCategory.fromUnit`. -/
lemma fromUnit_def (X : C) : fromUnit X = isInitialTensorUnit.to X := rfl

/-- In a cocartesian monoidal category, there is a unique morphism `𝟙_ C ⟶ X` for every `X`. -/
instance instUniqueFromUnit (X : C) : Unique (𝟙_ C ⟶ X) :=
  Limits.isInitialEquivUnique _ _ isInitialTensorUnit _

/-- Any two morphisms out of the monoidal unit `𝟙_ C` in a cocartesian monoidal category are
equal. -/
@[ext]
lemma fromUnit_unique {X : C} (f g : 𝟙_ C ⟶ X) : f = g :=
  Subsingleton.elim f g

/-- The unique morphism from `𝟙_ C` to `𝟙_ C` is the identity. -/
@[simp]
lemma fromUnit_unit : fromUnit (𝟙_ C) = 𝟙 (𝟙_ C) :=
  fromUnit_unique _ _

/-- Postcomposing `fromUnit X` with `f : X ⟶ Y` yields `fromUnit Y`. -/
@[reassoc, simp]
lemma fromUnit_comp {X Y : C} (f : X ⟶ Y) : fromUnit X ≫ f = fromUnit Y :=
  fromUnit_unique _ _

/-- The copairing morphism `desc f g : X ⊗ Y ⟶ Z` induced by `f : X ⟶ Z` and `g : Y ⟶ Z`. -/
@[expose]
def desc {X Y Z : C} (f : X ⟶ Z) (g : Y ⟶ Z) : X ⊗ Y ⟶ Z :=
  (Limits.BinaryCofan.IsColimit.desc' (tensorProductIsBinaryCoproduct X Y) f g).val

/-- Definitional unfolding of `CocartesianMonoidalCategory.desc`. -/
lemma desc_def {X Y Z : C} (f : X ⟶ Z) (g : Y ⟶ Z) :
    desc f g = (Limits.BinaryCofan.IsColimit.desc' (tensorProductIsBinaryCoproduct X Y) f g).val :=
  rfl

/-- Precomposing `desc f g` with `inl X Y` yields `f`. -/
@[reassoc, simp]
lemma inl_desc {X Y Z : C} (f : X ⟶ Z) (g : Y ⟶ Z) : inl X Y ≫ desc f g = f :=
  (Limits.BinaryCofan.IsColimit.desc' (tensorProductIsBinaryCoproduct X Y) f g).property.1

/-- Precomposing `desc f g` with `inr X Y` yields `g`. -/
@[reassoc, simp]
lemma inr_desc {X Y Z : C} (f : X ⟶ Z) (g : Y ⟶ Z) : inr X Y ≫ desc f g = g :=
  (Limits.BinaryCofan.IsColimit.desc' (tensorProductIsBinaryCoproduct X Y) f g).property.2

/-- Extensionality for morphisms out of `X ⊗ Y` in a cocartesian monoidal category. -/
@[ext]
lemma hom_ext {X Y Z : C} {f g : X ⊗ Y ⟶ Z}
    (h_inl : inl X Y ≫ f = inl X Y ≫ g) (h_inr : inr X Y ≫ f = inr X Y ≫ g) :
    f = g :=
  Limits.BinaryCofan.IsColimit.hom_ext (tensorProductIsBinaryCoproduct X Y) h_inl h_inr

/-- Uniqueness of the copairing morphism `desc f g`. -/
lemma desc_unique {X Y Z : C} {f : X ⟶ Z} {g : Y ⟶ Z} {m : X ⊗ Y ⟶ Z}
    (h₁ : inl X Y ≫ m = f) (h₂ : inr X Y ≫ m = g) : m = desc f g := by
  ext <;> simp [h₁, h₂]

/-- Copairing the two coproduct injections yields the identity on `X ⊗ Y`. -/
@[simp]
lemma desc_inl_inr {X Y : C} : desc (inl X Y) (inr X Y) = 𝟙 (X ⊗ Y) := by
  ext <;> simp

/-- Postcomposing `desc f g` with `h` yields `desc (f ≫ h) (g ≫ h)`. -/
@[reassoc, simp]
lemma desc_comp {X Y Z W : C} (f : X ⟶ Z) (g : Y ⟶ Z) (h : Z ⟶ W) :
    desc f g ≫ h = desc (f ≫ h) (g ≫ h) := by
  ext <;> simp [inl_desc_assoc, inr_desc_assoc]

/-- The couniversal property of a cocartesian monoidal product as a bijection. -/
@[expose, simps]
def descEquiv {X Y Z : C} : (X ⟶ Z) × (Y ⟶ Z) ≃ (X ⊗ Y ⟶ Z) where
  toFun p := desc p.1 p.2
  invFun f := (inl X Y ≫ f, inr X Y ≫ f)
  left_inv p := by ext <;> simp
  right_inv f := by ext <;> simp

/-- Left whiskering commutes with the first coproduct injection by initiality of `𝟙_ C`. -/
@[reassoc (attr := simp)]
lemma inl_whiskerLeft (X : C) {Y₁ Y₂ : C} (g : Y₁ ⟶ Y₂) :
    inl X Y₁ ≫ (X ◁ g) = inl X Y₂ := by
  rw [inl_def, inl_def, Category.assoc, ← MonoidalCategory.whiskerLeft_comp]
  congr 2
  exact fromUnit_unique _ _

/-- Left whiskering acts on the second coproduct injection by `g`. -/
@[reassoc (attr := simp)]
lemma inr_whiskerLeft (X : C) {Y₁ Y₂ : C} (g : Y₁ ⟶ Y₂) :
    inr X Y₁ ≫ (X ◁ g) = g ≫ inr X Y₂ := by
  rw [inr_def, inr_def, Category.assoc, ← whisker_exchange, ← leftUnitor_inv_naturality_assoc]

/-- Right whiskering acts on the first coproduct injection by `f`. -/
@[reassoc (attr := simp)]
lemma inl_whiskerRight {X₁ X₂ : C} (f : X₁ ⟶ X₂) (Y : C) :
    inl X₁ Y ≫ (f ▷ Y) = f ≫ inl X₂ Y := by
  rw [inl_def, inl_def, Category.assoc, whisker_exchange, ← rightUnitor_inv_naturality_assoc]

/-- Right whiskering commutes with the second coproduct injection by initiality of `𝟙_ C`. -/
@[reassoc (attr := simp)]
lemma inr_whiskerRight {X₁ X₂ : C} (f : X₁ ⟶ X₂) (Y : C) :
    inr X₁ Y ≫ (f ▷ Y) = inr X₂ Y := by
  rw [inr_def, inr_def, Category.assoc, ← comp_whiskerRight]
  congr 2
  exact fromUnit_unique _ _

/-- Naturality of the first coproduct injection with respect to `tensorHom`. -/
@[reassoc (attr := simp)]
lemma inl_tensorHom {X₁ X₂ Y₁ Y₂ : C} (f : X₁ ⟶ X₂) (g : Y₁ ⟶ Y₂) :
    inl X₁ Y₁ ≫ (f ⊗ₘ g) = f ≫ inl X₂ Y₂ := by
  simp [tensorHom_def]

/-- Naturality of the second coproduct injection with respect to `tensorHom`. -/
@[reassoc (attr := simp)]
lemma inr_tensorHom {X₁ X₂ Y₁ Y₂ : C} (f : X₁ ⟶ X₂) (g : Y₁ ⟶ Y₂) :
    inr X₁ Y₁ ≫ (f ⊗ₘ g) = g ≫ inr X₂ Y₂ := by
  simp [tensorHom_def]

/-- The forward associator maps the left-nested first injection `inl X Y ≫ inl (X ⊗ Y) Z` to
`inl X (Y ⊗ Z)`. -/
@[reassoc (attr := simp)]
lemma inl_inl_associator_hom (X Y Z : C) :
    inl X Y ≫ inl (X ⊗ Y) Z ≫ (α_ X Y Z).hom = inl X (Y ⊗ Z) := by
  rw [inl_def (X ⊗ Y) Z, inl_def X Y, inl_def X (Y ⊗ Z)]
  have h1 : (X ⊗ Y) ◁ isInitialTensorUnit.to Z ≫ (α_ X Y Z).hom =
      (α_ X Y (𝟙_ C)).hom ≫ X ◁ (Y ◁ isInitialTensorUnit.to Z) := by
    rw [associator_naturality_right]
  rw [Category.assoc, Category.assoc, h1]
  have h2 : (ρ_ (X ⊗ Y)).inv ≫ (α_ X Y (𝟙_ C)).hom = X ◁ (ρ_ Y).inv := by monoidal
  rw [reassoc_of% h2, ← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp]
  congr 2
  exact fromUnit_unique _ _

/-- The forward associator maps the middle injection `inr X Y ≫ inl (X ⊗ Y) Z` to
`inl Y Z ≫ inr X (Y ⊗ Z)`. -/
@[reassoc (attr := simp)]
lemma inr_inl_associator_hom (X Y Z : C) :
    inr X Y ≫ inl (X ⊗ Y) Z ≫ (α_ X Y Z).hom = inl Y Z ≫ inr X (Y ⊗ Z) := by
  rw [inl_def (X ⊗ Y) Z, inr_def X Y, inl_def Y Z, inr_def X (Y ⊗ Z)]
  have h1 : (X ⊗ Y) ◁ isInitialTensorUnit.to Z ≫ (α_ X Y Z).hom =
      (α_ X Y (𝟙_ C)).hom ≫ X ◁ (Y ◁ isInitialTensorUnit.to Z) := by
    rw [associator_naturality_right]
  rw [Category.assoc, Category.assoc, h1]
  have h2 : (ρ_ (X ⊗ Y)).inv ≫ (α_ X Y (𝟙_ C)).hom = X ◁ (ρ_ Y).inv := by monoidal
  rw [reassoc_of% h2, ← MonoidalCategory.whiskerLeft_comp, ← whisker_exchange,
    ← leftUnitor_inv_naturality_assoc]

/-- The forward associator maps `inr (X ⊗ Y) Z` to `inr Y Z ≫ inr X (Y ⊗ Z)`. -/
@[reassoc (attr := simp)]
lemma inr_associator_hom (X Y Z : C) :
    inr (X ⊗ Y) Z ≫ (α_ X Y Z).hom = inr Y Z ≫ inr X (Y ⊗ Z) := by
  have h1 : isInitialTensorUnit.to (X ⊗ Y) =
      (λ_ (𝟙_ C)).inv ≫ (isInitialTensorUnit.to X ⊗ₘ isInitialTensorUnit.to Y) :=
    isInitialTensorUnit.hom_ext _ _
  have hMid : (X ◁ isInitialTensorUnit.to Y) ▷ Z ≫ (α_ X Y Z).hom =
      (α_ X (𝟙_ C) Z).hom ≫ X ◁ (isInitialTensorUnit.to Y ▷ Z) :=
    associator_naturality_middle _ _ _
  have h2 : (λ_ Z).inv ≫ (λ_ (𝟙_ C)).inv ▷ Z ≫ (α_ (𝟙_ C) (𝟙_ C) Z).hom =
      (λ_ Z).inv ≫ (λ_ (𝟙_ C ⊗ Z)).inv := by monoidal
  rw [inr_def (X ⊗ Y) Z, inr_def Y Z, inr_def X (Y ⊗ Z), Category.assoc,
    h1, comp_whiskerRight_assoc, tensorHom_def, comp_whiskerRight_assoc, hMid,
    associator_naturality_left_assoc, reassoc_of% h2,
    ← whisker_exchange, Category.assoc, ← leftUnitor_inv_naturality_assoc]

/-- The inverse associator maps `inl X (Y ⊗ Z)` to `inl X Y ≫ inl (X ⊗ Y) Z`. -/
@[reassoc (attr := simp)]
lemma inl_associator_inv (X Y Z : C) :
    inl X (Y ⊗ Z) ≫ (α_ X Y Z).inv = inl X Y ≫ inl (X ⊗ Y) Z := by
  rw [← cancel_mono (α_ X Y Z).hom, Category.assoc, Iso.inv_hom_id, Category.comp_id,
    Category.assoc, inl_inl_associator_hom]

/-- The inverse associator maps the middle injection `inl Y Z ≫ inr X (Y ⊗ Z)` to
`inr X Y ≫ inl (X ⊗ Y) Z`. -/
@[reassoc (attr := simp)]
lemma inl_inr_associator_inv (X Y Z : C) :
    inl Y Z ≫ inr X (Y ⊗ Z) ≫ (α_ X Y Z).inv = inr X Y ≫ inl (X ⊗ Y) Z := by
  rw [← cancel_mono (α_ X Y Z).hom, Category.assoc, Category.assoc, Iso.inv_hom_id,
    Category.comp_id, Category.assoc, inr_inl_associator_hom]

/-- The inverse associator maps `inr Y Z ≫ inr X (Y ⊗ Z)` to `inr (X ⊗ Y) Z`. -/
@[reassoc (attr := simp)]
lemma inr_inr_associator_inv (X Y Z : C) :
    inr Y Z ≫ inr X (Y ⊗ Z) ≫ (α_ X Y Z).inv = inr (X ⊗ Y) Z := by
  rw [← cancel_mono (α_ X Y Z).hom, Category.assoc, Category.assoc, Iso.inv_hom_id,
    Category.comp_id, inr_associator_hom]

end API

end CocartesianMonoidalCategory

/-- Canonical braided monoidal structure induced by `CocartesianMonoidalCategory`, swapping
coproduct summands via `CocartesianMonoidalCategory.desc (inr Y X) (inl Y X)`. -/
@[expose, instance_reducible]
def BraidedCategory.ofCocartesianMonoidalCategory {C : Type u} [Category.{v} C]
    [CocartesianMonoidalCategory C] : BraidedCategory C where
  braiding X Y :=
    { hom := CocartesianMonoidalCategory.desc (CocartesianMonoidalCategory.inr Y X)
        (CocartesianMonoidalCategory.inl Y X)
      inv := CocartesianMonoidalCategory.desc (CocartesianMonoidalCategory.inr X Y)
        (CocartesianMonoidalCategory.inl X Y)
      hom_inv_id := by apply CocartesianMonoidalCategory.hom_ext <;> simp
      inv_hom_id := by apply CocartesianMonoidalCategory.hom_ext <;> simp }
  braiding_naturality_right X {_ _} f := by apply CocartesianMonoidalCategory.hom_ext <;> simp
  braiding_naturality_left {_ _} f Z := by apply CocartesianMonoidalCategory.hom_ext <;> simp
  hexagon_forward X Y Z := by
    apply CocartesianMonoidalCategory.hom_ext
    · apply CocartesianMonoidalCategory.hom_ext <;> simp
    · simp
  hexagon_reverse X Y Z := by
    apply CocartesianMonoidalCategory.hom_ext
    · simp
    · apply CocartesianMonoidalCategory.hom_ext <;> simp

/-- Canonical symmetric monoidal structure induced by `CocartesianMonoidalCategory`. -/
@[expose, instance_reducible]
def SymmetricCategory.ofCocartesianMonoidalCategory {C : Type u} [Category.{v} C]
    [CocartesianMonoidalCategory C] :
    let _ := BraidedCategory.ofCocartesianMonoidalCategory (C := C)
    SymmetricCategory C :=
  let _ := BraidedCategory.ofCocartesianMonoidalCategory (C := C)
  { symmetry := fun X Y ↦ by
      change CocartesianMonoidalCategory.desc _ _ ≫ CocartesianMonoidalCategory.desc _ _ = _
      apply CocartesianMonoidalCategory.hom_ext <;> simp }

namespace CocartesianMonoidalCategory

section OfHasFiniteCoproducts

/-- Any category with an initial object and binary coproducts carries a cocartesian monoidal
structure extending `monoidalOfHasFiniteCoproducts C`. -/
@[expose, instance_reducible]
noncomputable def ofHasFiniteCoproducts (C : Type u) [Category.{v} C]
    [Limits.HasInitial C] [Limits.HasBinaryCoproducts C] :
    CocartesianMonoidalCategory C :=
  let _ : MonoidalCategory C := monoidalOfHasFiniteCoproducts C
  { toMonoidalCategory := monoidalOfHasFiniteCoproducts C
    isInitialTensorUnit := Limits.initialIsInitial
    inl := fun _ _ ↦ Limits.coprod.inl
    inr := fun _ _ ↦ Limits.coprod.inr
    inl_def := fun X Y ↦ by
      change Limits.coprod.inl =
        Limits.coprod.inl ≫ Limits.coprod.map (𝟙 X) (Limits.initialIsInitial.to Y)
      rw [Limits.coprod.inl_map, Category.id_comp]
    inr_def := fun X Y ↦ by
      change Limits.coprod.inr =
        Limits.coprod.inr ≫ Limits.coprod.map (Limits.initialIsInitial.to X) (𝟙 Y)
      rw [Limits.coprod.inr_map, Category.id_comp]
    tensorProductIsBinaryCoproduct := fun X Y ↦ Limits.coprodIsCoprod X Y }

/-- The underlying `MonoidalCategory` of `ofHasFiniteCoproducts C` is
`monoidalOfHasFiniteCoproducts C`. -/
lemma ofHasFiniteCoproducts_toMonoidalCategory (C : Type u) [Category.{v} C]
    [Limits.HasInitial C] [Limits.HasBinaryCoproducts C] :
    (ofHasFiniteCoproducts C).toMonoidalCategory = monoidalOfHasFiniteCoproducts C := rfl

/-- The first coproduct injection of `ofHasFiniteCoproducts C` is `Limits.coprod.inl`. -/
lemma ofHasFiniteCoproducts_inl (C : Type u) [Category.{v} C]
    [Limits.HasInitial C] [Limits.HasBinaryCoproducts C] (X Y : C) :
    @CocartesianMonoidalCategory.inl C _ (ofHasFiniteCoproducts C) X Y =
      Limits.coprod.inl := rfl

/-- The second coproduct injection of `ofHasFiniteCoproducts C` is `Limits.coprod.inr`. -/
lemma ofHasFiniteCoproducts_inr (C : Type u) [Category.{v} C]
    [Limits.HasInitial C] [Limits.HasBinaryCoproducts C] (X Y : C) :
    @CocartesianMonoidalCategory.inr C _ (ofHasFiniteCoproducts C) X Y =
      Limits.coprod.inr := rfl

/-- Concrete instantiation of `CocartesianMonoidalCategory` on `Type u` equipped with
`monoidalOfHasFiniteCoproducts (Type u)`. -/
@[expose, instance_reducible]
noncomputable def types : CocartesianMonoidalCategory (Type u) :=
  ofHasFiniteCoproducts (Type u)

/-- The underlying `MonoidalCategory` of `CocartesianMonoidalCategory.types` is
`monoidalOfHasFiniteCoproducts (Type u)`. -/
lemma types_toMonoidalCategory :
    (types : CocartesianMonoidalCategory (Type u)).toMonoidalCategory =
      monoidalOfHasFiniteCoproducts (Type u) := rfl

end OfHasFiniteCoproducts

section Opposite

open Opposite

/-- The opposite category `Cᵒᵖ` of a Cartesian monoidal category `C` carries a canonical
cocartesian monoidal structure extending `monoidalCategoryOp`. -/
instance instOpposite {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] :
    CocartesianMonoidalCategory Cᵒᵖ where
  toMonoidalCategory := CategoryTheory.monoidalCategoryOp
  isInitialTensorUnit :=
    Limits.IsInitial.ofUniqueHom (fun X ↦ (CartesianMonoidalCategory.toUnit X.unop).op)
      (fun _ _ ↦ Quiver.Hom.unop_inj (CartesianMonoidalCategory.toUnit_unique _ _))
  inl X Y := (CartesianMonoidalCategory.fst X.unop Y.unop).op
  inr X Y := (CartesianMonoidalCategory.snd X.unop Y.unop).op
  inl_def X Y := Quiver.Hom.unop_inj <| by
    change CartesianMonoidalCategory.fst X.unop Y.unop =
      X.unop ◁ CartesianMonoidalCategory.toUnit Y.unop ≫ (ρ_ X.unop).hom
    exact CartesianMonoidalCategory.fst_def X.unop Y.unop
  inr_def X Y := Quiver.Hom.unop_inj <| by
    change CartesianMonoidalCategory.snd X.unop Y.unop =
      CartesianMonoidalCategory.toUnit X.unop ▷ Y.unop ≫ (λ_ Y.unop).hom
    exact CartesianMonoidalCategory.snd_def X.unop Y.unop
  tensorProductIsBinaryCoproduct X Y :=
    Limits.BinaryCofan.IsColimit.mk _
      (fun f g ↦ (CartesianMonoidalCategory.lift f.unop g.unop).op)
      (fun f g ↦ Quiver.Hom.unop_inj (CartesianMonoidalCategory.lift_fst f.unop g.unop))
      (fun f g ↦ Quiver.Hom.unop_inj (CartesianMonoidalCategory.lift_snd f.unop g.unop))
      (fun f g m hf hg ↦ Quiver.Hom.unop_inj <| by
        apply CartesianMonoidalCategory.hom_ext
        · simpa using congrArg Quiver.Hom.unop hf
        · simpa using congrArg Quiver.Hom.unop hg)

/-- First coproduct injection in `Cᵒᵖ` for a Cartesian monoidal category `C`. -/
lemma inl_op {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] (X Y : Cᵒᵖ) :
    inl X Y = (CartesianMonoidalCategory.fst X.unop Y.unop).op := rfl

/-- Second coproduct injection in `Cᵒᵖ` for a Cartesian monoidal category `C`. -/
lemma inr_op {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] (X Y : Cᵒᵖ) :
    inr X Y = (CartesianMonoidalCategory.snd X.unop Y.unop).op := rfl

/-- Unique morphism out of the initial unit `𝟙_ Cᵒᵖ` in `Cᵒᵖ` for a Cartesian monoidal
category `C`. -/
lemma fromUnit_op {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] (X : Cᵒᵖ) :
    fromUnit X = (CartesianMonoidalCategory.toUnit X.unop).op := rfl

/-- Copairing in `Cᵒᵖ` is the opposite of Cartesian pairing in `C`. -/
lemma desc_op {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] {X Y Z : Cᵒᵖ}
    (f : X ⟶ Z) (g : Y ⟶ Z) :
    desc f g = (CartesianMonoidalCategory.lift f.unop g.unop).op := rfl

end Opposite

end CocartesianMonoidalCategory

end CategoryTheory
