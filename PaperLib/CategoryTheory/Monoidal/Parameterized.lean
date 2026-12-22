/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.CategoryTheory.Endomorphism
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.Monoidal.Discrete

/-!
# Strict Monoidal Categories and the Parameterized Construction

A monoidal category `C` is **strict** (`CategoryTheory.IsStrictMonoidal`) when tensor product is
strictly associative and unital on objects, and the associator and left and right unitors coincide
with the canonical transport isomorphisms `eqToIso` induced by those object equalities.

Over any strict monoidal category `C`, the **parameterized category** `CategoryTheory.Para C` has
the same objects as `C`, while a morphism `X ⟶ Y` consists of a parameter object `param : C`
together with a morphism `hom : param ⊗ X.as ⟶ Y.as` in `C`. Composition tensors parameter objects
via the associator, and identities take parameter `𝟙_ C` via the left unitor. Strictness of `C`
guarantees that the categorical identity and associativity laws hold strictly as equalities of
morphisms in `Para C` without quotienting parameters by isomorphism.

This module also defines the faithful canonical embedding `Para.lift C : C ⥤ Para C`, characterizes
iterated endomorphism powers `(End.of f ^ N).asHom` via `Para.iterParam`, and establishes
strict-monoidal instances on discrete monoids (`Discrete M`) together with both subsingleton and
infinite non-thin hom-set witnesses in `Para`.

## Main declarations

* `CategoryTheory.IsStrictMonoidal`: predicate class for strict monoidal categories.
* `CategoryTheory.IsStrictMonoidal.associator_hom_eq`,
  `CategoryTheory.IsStrictMonoidal.associator_inv_eq`,
  `CategoryTheory.IsStrictMonoidal.leftUnitor_hom_eq`,
  `CategoryTheory.IsStrictMonoidal.leftUnitor_inv_eq`,
  `CategoryTheory.IsStrictMonoidal.rightUnitor_hom_eq`,
  `CategoryTheory.IsStrictMonoidal.rightUnitor_inv_eq`,
  `CategoryTheory.IsStrictMonoidal.tensorHom_assoc`,
  `CategoryTheory.IsStrictMonoidal.id_tensorUnit_tensorHom`,
  `CategoryTheory.IsStrictMonoidal.tensorHom_id_tensorUnit`: structural-morphism and
  tensor-coherence equations in a strict monoidal category.
* `CategoryTheory.Para`, `CategoryTheory.Para.of_as`, `CategoryTheory.Para.as_of`,
  `CategoryTheory.Para.Hom`, `CategoryTheory.Para.Hom.ext_of_eqToHom`,
  `CategoryTheory.Para.Hom.ext_eqToHom_iff`, `CategoryTheory.Para.instCategoryPara`,
  `CategoryTheory.Para.Hom.mk'`: objects, parameterized morphisms, extensionality, and category
  structure on `Para C`.
* `CategoryTheory.Para.lift`, `CategoryTheory.Para.lift_faithful`, `CategoryTheory.Para.lift_obj`,
  `CategoryTheory.Para.lift_map_param`, `CategoryTheory.Para.lift_map_hom`: faithful canonical
  embedding `C ⥤ Para C`.
* `CategoryTheory.Para.iterParam`, `CategoryTheory.Para.pow_param`,
  `CategoryTheory.Para.pow_zero_eq`, `CategoryTheory.Para.pow_succ_eq`,
  `CategoryTheory.Para.pow_one_eq`, `CategoryTheory.Para.pow_add_eq`: iterated parameter objects and
  endomorphism powers in `Para C`.
* `CategoryTheory.IsStrictMonoidal.instDiscrete`,
  `CategoryTheory.Para.discrete_hom_subsingleton`,
  `CategoryTheory.Para.exists_injective_discreteEndNat`: strict monoidal discrete categories and
  thin / non-thin hom witnesses in `Para`.

## References

* Tyler Hanks, Baike She, Matthew Hale, Evan Patterson, Matthew Klawonn, et al., *Modeling Model
  Predictive Control: A Category Theoretic Framework for Multistage Control Problems*,
  arXiv:2305.03820 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace CategoryTheory

open Category MonoidalCategory

universe v u

/-! ### Strict monoidal categories -/

/-- A monoidal category `C` is strict if tensor product on objects is strictly associative and
unital, and the associator and left and right unitors equal the canonical `eqToIso` isomorphisms
induced by those object equalities. -/
class IsStrictMonoidal (C : Type u) [Category.{v} C] [MonoidalCategory.{v} C] : Prop where
  /-- Strict associativity of tensor product on objects. -/
  tensorObj_assoc : ∀ X Y Z : C, (X ⊗ Y) ⊗ Z = X ⊗ (Y ⊗ Z)
  /-- Strict left unitality of tensor product on objects. -/
  tensorUnit_tensorObj : ∀ X : C, 𝟙_ C ⊗ X = X
  /-- Strict right unitality of tensor product on objects. -/
  tensorObj_tensorUnit : ∀ X : C, X ⊗ 𝟙_ C = X
  /-- The associator equals `eqToIso` along `tensorObj_assoc`. -/
  associator_eq_eqToIso : ∀ X Y Z : C, α_ X Y Z = eqToIso (tensorObj_assoc X Y Z)
  /-- The left unitor equals `eqToIso` along `tensorUnit_tensorObj`. -/
  leftUnitor_eq_eqToIso : ∀ X : C, λ_ X = eqToIso (tensorUnit_tensorObj X)
  /-- The right unitor equals `eqToIso` along `tensorObj_tensorUnit`. -/
  rightUnitor_eq_eqToIso : ∀ X : C, ρ_ X = eqToIso (tensorObj_tensorUnit X)

namespace IsStrictMonoidal

section API

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [IsStrictMonoidal C]

/-- In a strict monoidal category, `(α_ X Y Z).hom` equals `eqToHom (tensorObj_assoc X Y Z)`. -/
theorem associator_hom_eq (X Y Z : C) :
    (α_ X Y Z).hom = eqToHom (tensorObj_assoc X Y Z) := by
  rw [associator_eq_eqToIso]
  rfl

/-- In a strict monoidal category, `(α_ X Y Z).inv` equals
`eqToHom (tensorObj_assoc X Y Z).symm`. -/
theorem associator_inv_eq (X Y Z : C) :
    (α_ X Y Z).inv = eqToHom (tensorObj_assoc X Y Z).symm := by
  rw [associator_eq_eqToIso]
  rfl

/-- In a strict monoidal category, `(λ_ X).hom` equals `eqToHom (tensorUnit_tensorObj X)`. -/
theorem leftUnitor_hom_eq (X : C) :
    (λ_ X).hom = eqToHom (tensorUnit_tensorObj X) := by
  rw [leftUnitor_eq_eqToIso]
  rfl

/-- In a strict monoidal category, `(λ_ X).inv` equals
`eqToHom (tensorUnit_tensorObj X).symm`. -/
theorem leftUnitor_inv_eq (X : C) :
    (λ_ X).inv = eqToHom (tensorUnit_tensorObj X).symm := by
  rw [leftUnitor_eq_eqToIso]
  rfl

/-- In a strict monoidal category, `(ρ_ X).hom` equals `eqToHom (tensorObj_tensorUnit X)`. -/
theorem rightUnitor_hom_eq (X : C) :
    (ρ_ X).hom = eqToHom (tensorObj_tensorUnit X) := by
  rw [rightUnitor_eq_eqToIso]
  rfl

/-- In a strict monoidal category, `(ρ_ X).inv` equals
`eqToHom (tensorObj_tensorUnit X).symm`. -/
theorem rightUnitor_inv_eq (X : C) :
    (ρ_ X).inv = eqToHom (tensorObj_tensorUnit X).symm := by
  rw [rightUnitor_eq_eqToIso]
  rfl

/-- In a strict monoidal category, tensor product of morphisms is associative up to `eqToHom`
conjugation along `tensorObj_assoc`. -/
theorem tensorHom_assoc {X₁ X₂ X₃ Y₁ Y₂ Y₃ : C} (f₁ : X₁ ⟶ Y₁) (f₂ : X₂ ⟶ Y₂) (f₃ : X₃ ⟶ Y₃) :
    (f₁ ⊗ₘ f₂) ⊗ₘ f₃ =
      eqToHom (tensorObj_assoc X₁ X₂ X₃) ≫ (f₁ ⊗ₘ f₂ ⊗ₘ f₃) ≫
        eqToHom (tensorObj_assoc Y₁ Y₂ Y₃).symm := by
  rw [← associator_hom_eq, ← associator_inv_eq, associator_conjugation]

/-- In a strict monoidal category, tensoring on the left with `𝟙 (𝟙_ C)` conjugates a morphism by
`eqToHom` along `tensorUnit_tensorObj`. -/
theorem id_tensorUnit_tensorHom {X Y : C} (f : X ⟶ Y) :
    𝟙 (𝟙_ C) ⊗ₘ f =
      eqToHom (tensorUnit_tensorObj X) ≫ f ≫ eqToHom (tensorUnit_tensorObj Y).symm := by
  rw [id_tensorHom, id_whiskerLeft, leftUnitor_hom_eq, leftUnitor_inv_eq]

/-- In a strict monoidal category, tensoring on the right with `𝟙 (𝟙_ C)` conjugates a morphism by
`eqToHom` along `tensorObj_tensorUnit`. -/
theorem tensorHom_id_tensorUnit {X Y : C} (f : X ⟶ Y) :
    f ⊗ₘ 𝟙 (𝟙_ C) =
      eqToHom (tensorObj_tensorUnit X) ≫ f ≫ eqToHom (tensorObj_tensorUnit Y).symm := by
  rw [tensorHom_id, whiskerRight_id, rightUnitor_hom_eq, rightUnitor_inv_eq]

end API

end IsStrictMonoidal

/-! ### The parameterized category `Para C` -/

/-- Objects of the parameterized category `Para C` over a monoidal category `C`, wrapping an
underlying object `as : C`. -/
@[ext]
structure Para (C : Type u) : Type u where of ::
  /-- The underlying object of `C`. -/
  as : C

namespace Para

/-- Constructing `Para.of X.as` recovers `X`. -/
theorem of_as {C : Type u} (X : Para C) : of X.as = X := rfl

/-- Extracting `.as` from `Para.of x` recovers `x`. -/
theorem as_of {C : Type u} (x : C) : (of x).as = x := rfl

/-- A morphism `X ⟶ Y` in `Para C` consists of a parameter object `param : C` and a morphism
`hom : param ⊗ X.as ⟶ Y.as` in `C`. -/
@[ext]
structure Hom {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] (X Y : Para C) :
    Type (max u v) where
  /-- The parameter object in `C`. -/
  param : C
  /-- The underlying morphism `param ⊗ X.as ⟶ Y.as` in `C`. -/
  hom : param ⊗ X.as ⟶ Y.as

/-- Extensionality for morphisms in `Para C` using `eqToHom` along equal parameter objects. -/
theorem Hom.ext_of_eqToHom {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C]
    {X Y : Para C} {f g : Hom X Y} (hp : f.param = g.param)
    (hh : f.hom = eqToHom (congrArg (· ⊗ X.as) hp) ≫ g.hom) : f = g :=
  Hom.ext hp (hh.symm ▸ eqToHom_comp_heq g.hom (congrArg (· ⊗ X.as) hp))

/-- Equality of morphisms in `Para C` in terms of equality of parameter objects and `eqToHom`
transport of the underlying morphisms. -/
theorem Hom.ext_eqToHom_iff {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C]
    {X Y : Para C} {f g : Hom X Y} :
    f = g ↔ ∃ h : f.param = g.param, f.hom = eqToHom (congrArg (· ⊗ X.as) h) ≫ g.hom :=
  ⟨fun h ↦ h ▸ ⟨rfl, (Category.id_comp _).symm⟩, fun ⟨hp, hh⟩ ↦ Hom.ext_of_eqToHom hp hh⟩

section Category

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [IsStrictMonoidal C]

/-- When `C` is strict monoidal, `Para C` forms a category whose identities have parameter `𝟙_ C`
and whose composition tensors parameter objects via the associator. -/
instance instCategoryPara : Category.{max u v} (Para C) where
  Hom X Y := Hom X Y
  id X := ⟨𝟙_ C, (λ_ X.as).hom⟩
  comp {X _ _} f g :=
    ⟨g.param ⊗ f.param, (α_ g.param f.param X.as).hom ≫ g.param ◁ f.hom ≫ g.hom⟩
  id_comp {X Y} f := by
    refine Hom.ext_of_eqToHom (IsStrictMonoidal.tensorObj_tensorUnit f.param) ?_
    dsimp only
    rw [← Category.assoc, MonoidalCategory.triangle, IsStrictMonoidal.rightUnitor_hom_eq,
      MonoidalCategory.eqToHom_whiskerRight]
  comp_id {X Y} f := by
    refine Hom.ext_of_eqToHom (IsStrictMonoidal.tensorUnit_tensorObj f.param) ?_
    dsimp only
    rw [MonoidalCategory.leftUnitor_naturality, ← Category.assoc,
      ← MonoidalCategory.leftUnitor_whiskerRight, IsStrictMonoidal.leftUnitor_hom_eq,
      MonoidalCategory.eqToHom_whiskerRight]
  assoc {W X Y Z} f g h := by
    refine Hom.ext_of_eqToHom (IsStrictMonoidal.tensorObj_assoc h.param g.param f.param).symm ?_
    dsimp only
    have h₁ : (h.param ⊗ g.param) ◁ f.hom ≫ (α_ h.param g.param X.as).hom =
        (α_ h.param g.param (f.param ⊗ W.as)).hom ≫ h.param ◁ g.param ◁ f.hom :=
      MonoidalCategory.associator_naturality_right h.param g.param f.hom
    calc
      (α_ h.param (g.param ⊗ f.param) W.as).hom ≫
          h.param ◁ ((α_ g.param f.param W.as).hom ≫ g.param ◁ f.hom ≫ g.hom) ≫ h.hom
        = ((α_ h.param (g.param ⊗ f.param) W.as).hom ≫
            h.param ◁ (α_ g.param f.param W.as).hom) ≫
            h.param ◁ g.param ◁ f.hom ≫ h.param ◁ g.hom ≫ h.hom := by
          simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
      _ = (α_ h.param g.param f.param).inv ▷ W.as ≫
            ((α_ h.param g.param f.param).hom ▷ W.as ≫
              (α_ h.param (g.param ⊗ f.param) W.as).hom ≫
              h.param ◁ (α_ g.param f.param W.as).hom) ≫
            h.param ◁ g.param ◁ f.hom ≫ h.param ◁ g.hom ≫ h.hom := by
          simp only [← MonoidalCategory.comp_whiskerRight_assoc, Iso.inv_hom_id,
            MonoidalCategory.id_whiskerRight, Category.id_comp, Category.assoc]
      _ = eqToHom (congrArg (· ⊗ W.as)
            (IsStrictMonoidal.tensorObj_assoc h.param g.param f.param).symm) ≫
            (α_ (h.param ⊗ g.param) f.param W.as).hom ≫
            ((α_ h.param g.param (f.param ⊗ W.as)).hom ≫ h.param ◁ g.param ◁ f.hom) ≫
            h.param ◁ g.hom ≫ h.hom := by
          rw [MonoidalCategory.pentagon, IsStrictMonoidal.associator_inv_eq,
            MonoidalCategory.eqToHom_whiskerRight]
          simp only [Category.assoc]
      _ = _ := by
          rw [← h₁]
          simp only [Category.assoc]

/-- Construct a morphism `X ⟶ Y` in `Para C` from a parameter object `param : C` and an
underlying morphism `hom : param ⊗ X.as ⟶ Y.as` in `C`. -/
@[expose] def Hom.mk' {X Y : Para C} (param : C) (hom : param ⊗ X.as ⟶ Y.as) : X ⟶ Y :=
  ⟨param, hom⟩

/-- Definitional unfolding of `Para.Hom.mk'`. -/
theorem Hom.mk'_def {X Y : Para C} (param : C) (hom : param ⊗ X.as ⟶ Y.as) :
    Hom.mk' param hom = ⟨param, hom⟩ := rfl

/-- The parameter object of `Para.Hom.mk' param hom` is `param`. -/
@[simp]
theorem Hom.mk'_param {X Y : Para C} (param : C) (hom : param ⊗ X.as ⟶ Y.as) :
    (Hom.mk' param hom).param = param := rfl

/-- The underlying morphism of `Para.Hom.mk' param hom` is `hom`. -/
@[simp]
theorem Hom.mk'_hom {X Y : Para C} (param : C) (hom : param ⊗ X.as ⟶ Y.as) :
    (Hom.mk' param hom).hom = hom := rfl

/-- The parameter object of the identity morphism `𝟙 X` in `Para C` is `𝟙_ C`. -/
@[simp]
theorem id_param (X : Para C) : (𝟙 X : X ⟶ X).param = 𝟙_ C := rfl

/-- The underlying morphism of the identity morphism `𝟙 X` in `Para C` is `(λ_ X.as).hom`. -/
@[simp]
theorem id_hom (X : Para C) : (𝟙 X : X ⟶ X).hom = (λ_ X.as).hom := rfl

/-- The parameter object of a composite `f ≫ g` in `Para C` is `g.param ⊗ f.param`. -/
@[simp]
theorem comp_param {X Y Z : Para C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).param = g.param ⊗ f.param := rfl

/-- The underlying morphism of a composite `f ≫ g` in `Para C`. -/
@[simp]
theorem comp_hom {X Y Z : Para C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).hom = (α_ g.param f.param X.as).hom ≫ g.param ◁ f.hom ≫ g.hom := rfl

/-- The parameter object of `eqToHom h` in `Para C` is `𝟙_ C`. -/
@[simp]
theorem eqToHom_param {X Y : Para C} (h : X = Y) : (eqToHom h).param = 𝟙_ C := by
  cases h
  rfl

/-- The underlying morphism of `eqToHom h` in `Para C`. -/
@[simp]
theorem eqToHom_hom {X Y : Para C} (h : X = Y) :
    (eqToHom h).hom = eqToHom (by
      rw [eqToHom_param, IsStrictMonoidal.tensorUnit_tensorObj]
      exact congrArg as h) := by
  cases h
  simp [IsStrictMonoidal.leftUnitor_hom_eq]

/-! ### Canonical embedding `Para.lift` -/

variable (C) in
/-- The canonical embedding `C ⥤ Para C` viewing each morphism `f : X ⟶ Y` in `C` as a
parameterized morphism with trivial parameter `𝟙_ C`. -/
@[expose] def lift : C ⥤ Para C where
  obj X := ⟨X⟩
  map f := ⟨𝟙_ C, (λ_ _).hom ≫ f⟩
  map_id X := by
    dsimp only
    rw [Category.comp_id]
    rfl
  map_comp {X Y Z} f g := by
    refine Hom.ext_of_eqToHom (IsStrictMonoidal.tensorObj_tensorUnit (𝟙_ C)).symm ?_
    dsimp only [comp_param, comp_hom]
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc,
      MonoidalCategory.leftUnitor_naturality_assoc, MonoidalCategory.triangle_assoc,
      IsStrictMonoidal.rightUnitor_hom_eq, MonoidalCategory.eqToHom_whiskerRight,
      eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

/-- `Para.lift C` acts on objects by wrapping in `Para.of`. -/
@[simp]
theorem lift_obj (X : C) : (lift C).obj X = of X := rfl

/-- The parameter object of `(Para.lift C).map f` is `𝟙_ C`. -/
@[simp]
theorem lift_map_param {X Y : C} (f : X ⟶ Y) : ((lift C).map f).param = 𝟙_ C := rfl

/-- The underlying morphism of `(Para.lift C).map f` is `(λ_ X).hom ≫ f`. -/
@[simp]
theorem lift_map_hom {X Y : C} (f : X ⟶ Y) :
    ((lift C).map f).hom = (λ_ X).hom ≫ f := rfl

/-- The canonical embedding `Para.lift C : C ⥤ Para C` is faithful. -/
instance lift_faithful : (lift C).Faithful where
  map_injective {X _} _ _ h :=
    (cancel_epi (λ_ X).hom).mp (eq_of_heq (Hom.ext_iff.mp h).2)

end Category

/-! ### Iterated parameters and endomorphism powers in `Para C` -/

/-- Iterated left-associated tensor power `U ⊗ (U ⊗ ⋯ ⊗ 𝟙_ C)` of an object `U : C`. -/
@[expose] def iterParam {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] (U : C) : ℕ → C
  | 0 => 𝟙_ C
  | n + 1 => U ⊗ iterParam U n

/-- `Para.iterParam U 0` is the tensor unit `𝟙_ C`. -/
@[simp]
theorem iterParam_zero {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] (U : C) :
    iterParam U 0 = 𝟙_ C := rfl

/-- `Para.iterParam U (n + 1)` is `U ⊗ iterParam U n`. -/
@[simp]
theorem iterParam_succ {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] (U : C) (n : ℕ) :
    iterParam U (n + 1) = U ⊗ iterParam U n := rfl

section EndomorphismPowers

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [IsStrictMonoidal C]

/-- The `0`-th endomorphism power of `f : X ⟶ X` in `Para C` is the identity `𝟙 X`. -/
theorem pow_zero_eq {X : Para C} (f : X ⟶ X) : (End.of f ^ 0).asHom = 𝟙 X := rfl

/-- The `(N + 1)`-st endomorphism power of `f : X ⟶ X` in `Para C` satisfies
`(End.of f ^ (N + 1)).asHom = (End.of f ^ N).asHom ≫ f`. -/
theorem pow_succ_eq {X : Para C} (f : X ⟶ X) (N : ℕ) :
    (End.of f ^ (N + 1)).asHom = (End.of f ^ N).asHom ≫ f := by
  rw [pow_succ']
  rfl

/-- The `1`-st endomorphism power of `f : X ⟶ X` in `Para C` equals `f`. -/
theorem pow_one_eq {X : Para C} (f : X ⟶ X) : (End.of f ^ 1).asHom = f := by
  rw [pow_one]

/-- The parameter object of the `N`-th endomorphism power `(End.of f ^ N).asHom` in `Para C` is
`Para.iterParam f.param N`. -/
@[simp]
theorem pow_param {X : Para C} (f : X ⟶ X) (N : ℕ) :
    (End.of f ^ N).asHom.param = iterParam f.param N := by
  induction N with
  | zero => rw [pow_zero_eq, id_param, iterParam_zero]
  | succ N ih => rw [pow_succ_eq, comp_param, ih, iterParam_succ]

/-- Additive decomposition of endomorphism powers in `Para C`. -/
theorem pow_add_eq {X : Para C} (f : X ⟶ X) (M N : ℕ) :
    (End.of f ^ (M + N)).asHom = (End.of f ^ N).asHom ≫ (End.of f ^ M).asHom := by
  rw [pow_add]
  rfl

/-- `Para.lift C` preserves endomorphism powers. -/
theorem lift_map_pow {X : C} (f : X ⟶ X) (N : ℕ) :
    (lift C).map (End.of f ^ N).asHom = (End.of ((lift C).map f) ^ N).asHom := by
  change ((lift C).mapEnd X (End.of f ^ N)).asHom = _
  rw [map_pow]
  rfl

end EndomorphismPowers

end Para

/-! ### Discrete strict monoidal categories and non-thin witnesses -/

namespace IsStrictMonoidal

/-- The discrete monoidal category `Discrete M` of any monoid `M` is strict monoidal. -/
instance instDiscrete {M : Type u} [Monoid M] : IsStrictMonoidal (Discrete M) where
  tensorObj_assoc X Y Z := Discrete.ext (mul_assoc X.as Y.as Z.as)
  tensorUnit_tensorObj X := Discrete.ext (one_mul X.as)
  tensorObj_tensorUnit X := Discrete.ext (mul_one X.as)
  associator_eq_eqToIso _ _ _ := rfl
  leftUnitor_eq_eqToIso _ := rfl
  rightUnitor_eq_eqToIso _ := rfl

end IsStrictMonoidal

namespace Para

/-- In `Para (Discrete M)` over a right-cancellative monoid `M`, every hom-set `X ⟶ Y` is a
subsingleton because `p * x = y` determines the parameter `p` uniquely. -/
theorem discrete_hom_subsingleton {M : Type u} [CancelMonoid M]
    (X Y : Para (Discrete M)) : Subsingleton (X ⟶ Y) := by
  refine ⟨fun f g ↦ ?_⟩
  have hf : f.param.as * X.as.as = Y.as.as := Discrete.eq_of_hom f.hom
  have hg : g.param.as * X.as.as = Y.as.as := Discrete.eq_of_hom g.hom
  have hp : f.param = g.param := Discrete.ext (mul_right_cancel (hf.trans hg.symm))
  exact Hom.ext hp (Subsingleton.helim (congrArg (fun p ↦ p ⊗ X.as ⟶ Y.as) hp) f.hom g.hom)

/-- A concrete non-thin witness for `Para C`: over the discrete strict monoidal category on
`End (ℕ : Type)`, endomorphisms of the absorbing constant zero map contain an injective family
indexed by `ℕ`. -/
theorem exists_injective_discreteEndNat :
    let zeroFun : End (ℕ : Type) := End.of (TypeCat.ofHom fun _ : ℕ ↦ (0 : ℕ))
    let X : Para (Discrete (End (ℕ : Type))) := Para.of (Discrete.mk zeroFun)
    ∃ φ : ℕ → (X ⟶ X), Function.Injective φ := by
  intro zeroFun X
  let step : ℕ → End (ℕ : Type) := fun n ↦ End.of (TypeCat.ofHom fun k ↦ if k = 0 then 0 else n)
  have hmul : ∀ n : ℕ, step n * zeroFun = zeroFun := fun n ↦ by
    ext k
    simp [End.mul_asHom, zeroFun, step]
  refine ⟨fun n ↦ Hom.mk' (Discrete.mk (step n)) (Discrete.eqToHom (hmul n)), fun m n h ↦ ?_⟩
  have hp : (Discrete.mk (step m) : Discrete (End (ℕ : Type))) = Discrete.mk (step n) :=
    congrArg Hom.param h
  have hstep : step m = step n := congrArg Discrete.as hp
  have h1 := congrArg (fun e : End (ℕ : Type) ↦ e.asHom (1 : ℕ)) hstep
  simpa [step] using h1

end Para

end CategoryTheory
