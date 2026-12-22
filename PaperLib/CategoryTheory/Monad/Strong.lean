module

public import PaperLib.CategoryTheory.Monad.TypeDistributiveLaw
public import Mathlib.Algebra.FreeMonoid.Basic
public import Mathlib.CategoryTheory.Monoidal.Types.Basic

/-!
# Strong and Commutative Monads on Monoidal Categories

This module develops right and left tensorial strengths on arbitrary monads `T : Monad C` over a
non-strict monoidal category `C`, their canonical equivalence over a symmetric monoidal category,
the two Kock double strengths `dstLeft` and `dstRight`, commutativity of strong monads and the
resulting symmetric lax monoidal coherence laws (left and right unitality, associativity, and
braiding symmetry), transport of strengths and commutativity along monad isomorphisms, and concrete
witnesses (the identity monad and the `Type u` writer monad `writerTypeMonad`, which is commutative
if and only if its monoid is commutative).

## Main declarations

- `CategoryTheory.Monad.RightStrength`, `CategoryTheory.Monad.LeftStrength`: right and left
  tensorial strengths on a monad `T : Monad C` over a monoidal category `C`, with `@[ext]` and
  `@[reassoc (attr := simp)]` naturality, unitor, associator, unit, and multiplication laws.
- `CategoryTheory.Monad.RightStrength.toLeftStrength`,
  `CategoryTheory.Monad.LeftStrength.toRightStrength`,
  `CategoryTheory.Monad.RightStrength.equivLeftStrength`: canonical equivalence between right and
  left tensorial strengths on a symmetric monoidal category.
- `CategoryTheory.Monad.RightStrength.dstLeft`, `CategoryTheory.Monad.RightStrength.dstRight`,
  `CategoryTheory.Monad.RightStrength.braiding_dstLeft_braiding`: the two Kock double strengths
  `T.obj A ⊗ T.obj B ⟶ T.obj (A ⊗ B)`, their naturality, unitality, and braiding transposition.
- `CategoryTheory.Monad.RightStrength.IsCommutative`,
  `CategoryTheory.Monad.RightStrength.isCommutative_iff_braiding`,
  `CategoryTheory.Monad.RightStrength.dstLeft_leftUnitality`,
  `CategoryTheory.Monad.RightStrength.dstLeft_rightUnitality`,
  `CategoryTheory.Monad.RightStrength.dstLeft_associativity`,
  `CategoryTheory.Monad.RightStrength.dstLeft_braiding`: commutativity of a strong monad and the
  induced symmetric lax monoidal coherence laws for `dstLeft`.
- `CategoryTheory.MonadIso.mapRightStrength`,
  `CategoryTheory.MonadIso.isCommutative_mapRightStrength_iff`: transport of right strengths and
  commutativity along monad isomorphisms.
- `CategoryTheory.Monad.id.rightStrength`, `CategoryTheory.Monad.id.isCommutative_rightStrength`,
  `CategoryTheory.Monad.writerRightStrength`,
  `CategoryTheory.Monad.isCommutative_writerRightStrength_iff`,
  `CategoryTheory.Monad.isCommutative_writerRightStrength_nat`,
  `CategoryTheory.Monad.not_isCommutative_writerRightStrength_freeMonoid_bool`: concrete
  `[Nontrivial]` commutative and non-commutative strong monad witnesses.

## References

* Guido Boccali, Andrea Laretto, Fosco Loregian, Stefano Luneia, *Bicategories of Automata,
  Automata in Bicategories*, arXiv:2303.03865 (2023) (source licensed under CC BY 4.0).
* Related companion mechanization (arXiv:2303.03865):
  https://github.com/iwilare/agda-categories/blob/mealy/src.
-/

@[expose] public section

namespace CategoryTheory

open MonoidalCategory BraidedCategory SymmetricCategory

universe v u

namespace Monad

section Monoidal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A right tensorial strength on a monad `T : Monad C` over a monoidal category `C` is a family
of morphisms `app A B : T.obj A ⊗ B ⟶ T.obj (A ⊗ B)` natural in both variables and compatible with
the right unitor, the associator, and the unit and multiplication of `T`. -/
@[ext]
structure RightStrength (T : Monad C) where
  /-- Component morphism `T.obj A ⊗ B ⟶ T.obj (A ⊗ B)`. -/
  app (A B : C) : T.obj A ⊗ B ⟶ T.obj (A ⊗ B)
  /-- Naturality in both variables. -/
  naturality {A A' B B' : C} (f : A ⟶ A') (g : B ⟶ B') :
      (T.map f ⊗ₘ g) ≫ app A' B' = app A B ≫ T.map (f ⊗ₘ g)
  /-- Compatibility with the right unitor `ρ_`. -/
  rightUnitor (A : C) : app A (𝟙_ C) ≫ T.map (ρ_ A).hom = (ρ_ (T.obj A)).hom
  /-- Compatibility with the monoidal associator `α_`. -/
  associator (A B D : C) :
      (app A B ▷ D) ≫ app (A ⊗ B) D ≫ T.map (α_ A B D).hom =
        (α_ (T.obj A) B D).hom ≫ app A (B ⊗ D)
  /-- Compatibility with the monad unit `T.η`. -/
  unit (A B : C) : dsimp% (T.η.app A ▷ B) ≫ app A B = T.η.app (A ⊗ B)
  /-- Compatibility with the monad multiplication `T.μ`. -/
  mul (A B : C) :
      dsimp% (T.μ.app A ▷ B) ≫ app A B = app (T.obj A) B ≫ T.map (app A B) ≫ T.μ.app (A ⊗ B)

attribute [reassoc (attr := simp)]
  RightStrength.naturality
  RightStrength.rightUnitor
  RightStrength.associator
  RightStrength.unit
  RightStrength.mul

/-- A left tensorial strength on a monad `T : Monad C` over a monoidal category `C` is a family
of morphisms `app A B : A ⊗ T.obj B ⟶ T.obj (A ⊗ B)` natural in both variables and compatible with
the left unitor, the associator, and the unit and multiplication of `T`. -/
@[ext]
structure LeftStrength (T : Monad C) where
  /-- Component morphism `A ⊗ T.obj B ⟶ T.obj (A ⊗ B)`. -/
  app (A B : C) : A ⊗ T.obj B ⟶ T.obj (A ⊗ B)
  /-- Naturality in both variables. -/
  naturality {A A' B B' : C} (f : A ⟶ A') (g : B ⟶ B') :
      (f ⊗ₘ T.map g) ≫ app A' B' = app A B ≫ T.map (f ⊗ₘ g)
  /-- Compatibility with the left unitor `λ_`. -/
  leftUnitor (B : C) : app (𝟙_ C) B ≫ T.map (λ_ B).hom = (λ_ (T.obj B)).hom
  /-- Compatibility with the monoidal associator `α_`. -/
  associator (A B D : C) :
      (A ◁ app B D) ≫ app A (B ⊗ D) ≫ T.map (α_ A B D).inv =
        (α_ A B (T.obj D)).inv ≫ app (A ⊗ B) D
  /-- Compatibility with the monad unit `T.η`. -/
  unit (A B : C) : dsimp% (A ◁ T.η.app B) ≫ app A B = T.η.app (A ⊗ B)
  /-- Compatibility with the monad multiplication `T.μ`. -/
  mul (A B : C) :
      dsimp% (A ◁ T.μ.app B) ≫ app A B = app A (T.obj B) ≫ T.map (app A B) ≫ T.μ.app (A ⊗ B)

attribute [reassoc (attr := simp)]
  LeftStrength.naturality
  LeftStrength.leftUnitor
  LeftStrength.associator
  LeftStrength.unit
  LeftStrength.mul

namespace RightStrength

variable {T : Monad C} (τ : T.RightStrength)

@[reassoc (attr := simp)]
lemma naturality_left {A A' : C} (f : A ⟶ A') (B : C) :
    (T.map f ▷ B) ≫ τ.app A' B = τ.app A B ≫ T.map (f ▷ B) := by
  simpa only [tensorHom_id] using τ.naturality f (𝟙 B)

@[reassoc (attr := simp)]
lemma naturality_right (A : C) {B B' : C} (g : B ⟶ B') :
    (T.obj A ◁ g) ≫ τ.app A B' = τ.app A B ≫ T.map (A ◁ g) := by
  simpa only [id_tensorHom, Functor.map_id] using τ.naturality (𝟙 A) g

@[reassoc]
lemma associator_inv (A B D : C) :
    (α_ (T.obj A) B D).inv ≫ (τ.app A B ▷ D) ≫ τ.app (A ⊗ B) D =
      τ.app A (B ⊗ D) ≫ T.map (α_ A B D).inv := by
  rw [Iso.inv_comp_eq, ← τ.associator_assoc A B D, ← Functor.map_comp, Iso.hom_inv_id,
    Functor.map_id, Category.comp_id]

end RightStrength

namespace LeftStrength

variable {T : Monad C} (σ : T.LeftStrength)

@[reassoc (attr := simp)]
lemma naturality_left {A A' : C} (f : A ⟶ A') (B : C) :
    (f ▷ T.obj B) ≫ σ.app A' B = σ.app A B ≫ T.map (f ▷ B) := by
  simpa only [tensorHom_id, Functor.map_id] using σ.naturality f (𝟙 B)

@[reassoc (attr := simp)]
lemma naturality_right (A : C) {B B' : C} (g : B ⟶ B') :
    (A ◁ T.map g) ≫ σ.app A B' = σ.app A B ≫ T.map (A ◁ g) := by
  simpa only [id_tensorHom] using σ.naturality (𝟙 A) g

@[reassoc]
lemma associator_hom (A B D : C) :
    (α_ A B (T.obj D)).hom ≫ (A ◁ σ.app B D) ≫ σ.app A (B ⊗ D) =
      σ.app (A ⊗ B) D ≫ T.map (α_ A B D).hom := by
  rw [← Iso.eq_inv_comp, ← σ.associator_assoc A B D, ← Functor.map_comp, Iso.inv_hom_id,
    Functor.map_id, Category.comp_id]

end LeftStrength

end Monoidal

section IdRightStrength

variable (C : Type u) [Category.{v} C] [MonoidalCategory C]

/-- Canonical right tensorial strength on the identity monad `Monad.id C` over any monoidal
category `C`, given by identity morphisms. -/
def id.rightStrength : (Monad.id C).RightStrength where
  app A B := 𝟙 (A ⊗ B)
  naturality f g := by
    change (f ⊗ₘ g) ≫ 𝟙 _ = 𝟙 _ ≫ (f ⊗ₘ g)
    rw [Category.comp_id, Category.id_comp]
  rightUnitor A := by
    change 𝟙 _ ≫ (ρ_ A).hom = (ρ_ A).hom
    exact Category.id_comp _
  associator A B D := by
    change (𝟙 _ ▷ D) ≫ 𝟙 _ ≫ (α_ A B D).hom = (α_ A B D).hom ≫ 𝟙 _
    rw [id_whiskerRight, Category.id_comp, Category.id_comp, Category.comp_id]
  unit A B := by
    change (𝟙 A ▷ B) ≫ 𝟙 _ = 𝟙 _
    rw [id_whiskerRight, Category.id_comp]
  mul A B := by
    change (𝟙 A ▷ B) ≫ 𝟙 _ = 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _
    rw [id_whiskerRight, Category.id_comp, Category.id_comp]

@[simp, grind =]
lemma id.rightStrength_app (A B : C) : (id.rightStrength C).app A B = 𝟙 (A ⊗ B) := rfl

end IdRightStrength

section Symmetric

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]

private lemma symm_braiding_left_assoc_id (X Y Z : C) :
    (α_ X Y Z).hom ≫ (X ◁ (β_ Y Z).hom) ≫ (β_ X (Z ⊗ Y)).hom ≫ (α_ Z Y X).hom =
      (β_ (X ⊗ Y) Z).hom ≫ (Z ◁ (β_ X Y).hom) := by
  rw [braiding_tensor_right_hom X Z Y, braiding_tensor_left_hom X Y Z]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

private lemma symm_braiding_left_cod_id (A B D : C) :
    (D ◁ (β_ A B).hom) ≫ (α_ D B A).inv ≫ ((β_ D B).hom ▷ A) ≫
        (β_ (B ⊗ D) A).hom ≫ (α_ A B D).inv =
      (β_ D (A ⊗ B)).hom := by
  rw [braiding_tensor_left_hom B D A, braiding_tensor_right_hom D A B]
  simp only [Category.assoc]
  rw [← cancel_mono (α_ A B D).hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [← reassoc_of% (yang_baxter D A B)]
  simp only [Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc, symmetry, id_whiskerRight,
    Category.id_comp, Iso.inv_hom_id, Category.comp_id]

private lemma symm_braiding_right_assoc_id (X Y Z : C) :
    (α_ X Y Z).inv ≫ ((β_ X Y).hom ▷ Z) ≫ (β_ (Y ⊗ X) Z).hom ≫ (α_ Z Y X).inv =
      (β_ X (Y ⊗ Z)).hom ≫ ((β_ Y Z).hom ▷ X) := by
  rw [braiding_tensor_left_hom Y X Z, braiding_tensor_right_hom X Y Z]
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]

private lemma symm_braiding_right_cod_id (A B D : C) :
    ((β_ B D).hom ▷ A) ≫ (α_ D B A).hom ≫ (D ◁ (β_ B A).hom) ≫
        (β_ D (A ⊗ B)).hom ≫ (α_ A B D).hom =
      (β_ (B ⊗ D) A).hom := by
  rw [braiding_tensor_right_hom D A B, braiding_tensor_left_hom B D A]
  simp only [Category.assoc]
  rw [← cancel_epi (α_ B D A).inv]
  simp only [Iso.inv_hom_id_assoc]
  rw [reassoc_of% (yang_baxter B D A)]
  simp only [← whiskerLeft_comp_assoc, symmetry, whiskerLeft_id, Category.id_comp,
    Iso.hom_inv_id_assoc]

private lemma symm_braiding_bimod_dom (A X D : C) :
    ((β_ A X).hom ▷ D) ≫ (α_ X A D).hom =
      (α_ A X D).hom ≫ (β_ A (X ⊗ D)).hom ≫ (α_ X D A).hom ≫ (X ◁ (β_ D A).hom) := by
  rw [braiding_tensor_right_hom A X D]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc,
    ← whiskerLeft_comp, symmetry, whiskerLeft_id, Category.comp_id]

private lemma symm_braiding_bimod_cod (A B D : C) :
    (α_ B A D).inv ≫ ((β_ B A).hom ▷ D) ≫ (α_ A B D).hom =
      (B ◁ (β_ A D).hom) ≫ (α_ B D A).inv ≫ (β_ (B ⊗ D) A).hom := by
  rw [braiding_tensor_left_hom B D A]
  simp only [Iso.inv_hom_id_assoc, ← whiskerLeft_comp_assoc, symmetry,
    whiskerLeft_id, Category.id_comp]

namespace RightStrength

variable {T : Monad C}

/-- In a symmetric monoidal category, every right strength `τ` induces a canonical left strength
`(β_ A (T.obj B)).hom ≫ τ.app B A ≫ T.map (β_ B A).hom`. -/
def toLeftStrength (τ : T.RightStrength) : T.LeftStrength where
  app A B := (β_ A (T.obj B)).hom ≫ τ.app B A ≫ T.map (β_ B A).hom
  naturality f g := by
    rw [braiding_naturality_assoc, τ.naturality_assoc, ← Functor.map_comp, braiding_naturality,
      Functor.map_comp]
    simp only [Category.assoc]
  leftUnitor B := by
    rw [Category.assoc, Category.assoc, ← Functor.map_comp, braiding_leftUnitor,
      τ.rightUnitor, braiding_rightUnitor]
  associator A B D := by
    rw [← cancel_epi (α_ A B (T.obj D)).hom]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    calc
      (α_ A B (T.obj D)).hom ≫
          (A ◁ ((β_ B (T.obj D)).hom ≫ τ.app D B ≫ T.map (β_ D B).hom)) ≫
          (β_ A (T.obj (B ⊗ D))).hom ≫ τ.app (B ⊗ D) A ≫ T.map (β_ (B ⊗ D) A).hom ≫
          T.map (α_ A B D).inv
        = (α_ A B (T.obj D)).hom ≫ (A ◁ (β_ B (T.obj D)).hom) ≫
            (β_ A (T.obj D ⊗ B)).hom ≫ (τ.app D B ▷ A) ≫
            τ.app (D ⊗ B) A ≫ T.map (((β_ D B).hom ▷ A) ≫ (β_ (B ⊗ D) A).hom ≫
              (α_ A B D).inv) := by
          simp only [whiskerLeft_comp, Category.assoc, braiding_naturality_right_assoc,
            τ.naturality_left_assoc, ← Functor.map_comp]
      _ = (α_ A B (T.obj D)).hom ≫ (A ◁ (β_ B (T.obj D)).hom) ≫
            (β_ A (T.obj D ⊗ B)).hom ≫ (α_ (T.obj D) B A).hom ≫
            τ.app D (B ⊗ A) ≫ T.map ((α_ D B A).inv ≫ ((β_ D B).hom ▷ A) ≫
              (β_ (B ⊗ D) A).hom ≫ (α_ A B D).inv) := by
          have h1 : (τ.app D B ▷ A) ≫ τ.app (D ⊗ B) A =
              (α_ (T.obj D) B A).hom ≫ τ.app D (B ⊗ A) ≫ T.map (α_ D B A).inv := by
            rw [← τ.associator_assoc, ← Functor.map_comp, Iso.hom_inv_id, Functor.map_id,
              Category.comp_id]
          simp only [reassoc_of% h1, ← Functor.map_comp]
      _ = (β_ (A ⊗ B) (T.obj D)).hom ≫ (T.obj D ◁ (β_ A B).hom) ≫
            τ.app D (B ⊗ A) ≫ T.map ((α_ D B A).inv ≫ ((β_ D B).hom ▷ A) ≫
              (β_ (B ⊗ D) A).hom ≫ (α_ A B D).inv) := by
          simp only [reassoc_of% (symm_braiding_left_assoc_id A B (T.obj D))]
      _ = (β_ (A ⊗ B) (T.obj D)).hom ≫ τ.app D (A ⊗ B) ≫ T.map (β_ D (A ⊗ B)).hom := by
          rw [τ.naturality_right_assoc, ← Functor.map_comp, symm_braiding_left_cod_id]
  unit A B := by
    rw [braiding_naturality_right_assoc, τ.unit_assoc, ← T.unit_naturality, symmetry_assoc]
  mul A B := by
    rw [braiding_naturality_right_assoc, τ.mul_assoc]
    simp only [Category.assoc]
    congr 2
    rw [← T.mu_naturality]
    simp only [← Functor.map_comp_assoc]
    congr 2
    simp only [symmetry_assoc]

@[simp, grind =]
lemma toLeftStrength_app (τ : T.RightStrength) (A B : C) :
    τ.toLeftStrength.app A B = (β_ A (T.obj B)).hom ≫ τ.app B A ≫ T.map (β_ B A).hom := rfl

/-- Bimodule pentagon compatibility between a right strength `τ` and its induced left strength
`τ.toLeftStrength` on `(A ⊗ T.obj B) ⊗ D`. -/
@[reassoc]
theorem toLeftStrength_associator_comm (τ : T.RightStrength) (A B D : C) :
    (τ.toLeftStrength.app A B ▷ D) ≫ τ.app (A ⊗ B) D ≫ T.map (α_ A B D).hom =
      (α_ A (T.obj B) D).hom ≫ (A ◁ τ.app B D) ≫ τ.toLeftStrength.app A (B ⊗ D) := by
  dsimp only [toLeftStrength]
  calc
    (((β_ A (T.obj B)).hom ≫ τ.app B A ≫ T.map (β_ B A).hom) ▷ D) ≫
        τ.app (A ⊗ B) D ≫ T.map (α_ A B D).hom
      = ((β_ A (T.obj B)).hom ▷ D) ≫ (τ.app B A ▷ D) ≫ τ.app (B ⊗ A) D ≫
          T.map (((β_ B A).hom ▷ D) ≫ (α_ A B D).hom) := by
        simp only [comp_whiskerRight, Category.assoc, τ.naturality_left_assoc, ← Functor.map_comp]
    _ = ((β_ A (T.obj B)).hom ▷ D) ≫ (α_ (T.obj B) A D).hom ≫ τ.app B (A ⊗ D) ≫
          T.map ((α_ B A D).inv ≫ ((β_ B A).hom ▷ D) ≫ (α_ A B D).hom) := by
        have h1 : (τ.app B A ▷ D) ≫ τ.app (B ⊗ A) D =
            (α_ (T.obj B) A D).hom ≫ τ.app B (A ⊗ D) ≫ T.map (α_ B A D).inv := by
          rw [← τ.associator_assoc, ← Functor.map_comp, Iso.hom_inv_id, Functor.map_id,
            Category.comp_id]
        simp only [reassoc_of% h1, ← Functor.map_comp]
    _ = (α_ A (T.obj B) D).hom ≫ (β_ A (T.obj B ⊗ D)).hom ≫
          (α_ (T.obj B) D A).hom ≫ (T.obj B ◁ (β_ D A).hom) ≫ τ.app B (A ⊗ D) ≫
          T.map ((B ◁ (β_ A D).hom) ≫ (α_ B D A).inv ≫ (β_ (B ⊗ D) A).hom) := by
        simp only [reassoc_of% (symm_braiding_bimod_dom A (T.obj B) D),
          symm_braiding_bimod_cod A B D]
    _ = (α_ A (T.obj B) D).hom ≫ (β_ A (T.obj B ⊗ D)).hom ≫
          (α_ (T.obj B) D A).hom ≫ τ.app B (D ⊗ A) ≫
          T.map ((α_ B D A).inv ≫ (β_ (B ⊗ D) A).hom) := by
        rw [τ.naturality_right_assoc]
        simp only [← Functor.map_comp, ← whiskerLeft_comp_assoc, symmetry, whiskerLeft_id,
          Category.id_comp]
    _ = (α_ A (T.obj B) D).hom ≫ (β_ A (T.obj B ⊗ D)).hom ≫
          (τ.app B D ▷ A) ≫ τ.app (B ⊗ D) A ≫ T.map (β_ (B ⊗ D) A).hom := by
        have h2 : (α_ (T.obj B) D A).hom ≫ τ.app B (D ⊗ A) =
            (τ.app B D ▷ A) ≫ τ.app (B ⊗ D) A ≫ T.map (α_ B D A).hom :=
          (τ.associator B D A).symm
        simp only [reassoc_of% h2, ← Functor.map_comp, Iso.hom_inv_id_assoc]
    _ = (α_ A (T.obj B) D).hom ≫ (A ◁ τ.app B D) ≫
          (β_ A (T.obj (B ⊗ D))).hom ≫ τ.app (B ⊗ D) A ≫ T.map (β_ (B ⊗ D) A).hom := by
        simp only [braiding_naturality_right_assoc]

end RightStrength

namespace LeftStrength

variable {T : Monad C}

/-- In a symmetric monoidal category, every left strength `σ` induces a canonical right strength
`(β_ (T.obj A) B).hom ≫ σ.app B A ≫ T.map (β_ B A).hom`. -/
def toRightStrength (σ : T.LeftStrength) : T.RightStrength where
  app A B := (β_ (T.obj A) B).hom ≫ σ.app B A ≫ T.map (β_ B A).hom
  naturality f g := by
    rw [braiding_naturality_assoc, σ.naturality_assoc, ← Functor.map_comp, braiding_naturality,
      Functor.map_comp]
    simp only [Category.assoc]
  rightUnitor A := by
    rw [Category.assoc, Category.assoc, ← Functor.map_comp, braiding_rightUnitor,
      σ.leftUnitor, braiding_leftUnitor]
  associator A B D := by
    rw [← cancel_epi (α_ (T.obj A) B D).inv]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    calc
      (α_ (T.obj A) B D).inv ≫
          (((β_ (T.obj A) B).hom ≫ σ.app B A ≫ T.map (β_ B A).hom) ▷ D) ≫
          (β_ (T.obj (A ⊗ B)) D).hom ≫ σ.app D (A ⊗ B) ≫ T.map (β_ D (A ⊗ B)).hom ≫
          T.map (α_ A B D).hom
        = (α_ (T.obj A) B D).inv ≫ ((β_ (T.obj A) B).hom ▷ D) ≫
            (β_ (B ⊗ T.obj A) D).hom ≫ (D ◁ σ.app B A) ≫
            σ.app D (B ⊗ A) ≫ T.map ((D ◁ (β_ B A).hom) ≫ (β_ D (A ⊗ B)).hom ≫
              (α_ A B D).hom) := by
          simp only [comp_whiskerRight, Category.assoc, braiding_naturality_left_assoc,
            σ.naturality_right_assoc, ← Functor.map_comp]
      _ = (α_ (T.obj A) B D).inv ≫ ((β_ (T.obj A) B).hom ▷ D) ≫
            (β_ (B ⊗ T.obj A) D).hom ≫ (α_ D B (T.obj A)).inv ≫
            σ.app (D ⊗ B) A ≫ T.map ((α_ D B A).hom ≫ (D ◁ (β_ B A).hom) ≫
              (β_ D (A ⊗ B)).hom ≫ (α_ A B D).hom) := by
          have h1 : (D ◁ σ.app B A) ≫ σ.app D (B ⊗ A) =
              (α_ D B (T.obj A)).inv ≫ σ.app (D ⊗ B) A ≫ T.map (α_ D B A).hom := by
            rw [← σ.associator_assoc, ← Functor.map_comp, Iso.inv_hom_id, Functor.map_id,
              Category.comp_id]
          simp only [reassoc_of% h1, ← Functor.map_comp]
      _ = (β_ (T.obj A) (B ⊗ D)).hom ≫ ((β_ B D).hom ▷ T.obj A) ≫
            σ.app (D ⊗ B) A ≫ T.map ((α_ D B A).hom ≫ (D ◁ (β_ B A).hom) ≫
              (β_ D (A ⊗ B)).hom ≫ (α_ A B D).hom) := by
          simp only [reassoc_of% (symm_braiding_right_assoc_id (T.obj A) B D)]
      _ = (β_ (T.obj A) (B ⊗ D)).hom ≫ σ.app (B ⊗ D) A ≫ T.map (β_ (B ⊗ D) A).hom := by
          rw [σ.naturality_left_assoc, ← Functor.map_comp, symm_braiding_right_cod_id]
  unit A B := by
    rw [braiding_naturality_left_assoc, σ.unit_assoc, ← T.unit_naturality, symmetry_assoc]
  mul A B := by
    rw [braiding_naturality_left_assoc, σ.mul_assoc]
    simp only [Category.assoc]
    congr 2
    rw [← T.mu_naturality]
    simp only [← Functor.map_comp_assoc]
    congr 2
    simp only [symmetry_assoc]

@[simp, grind =]
lemma toRightStrength_app (σ : T.LeftStrength) (A B : C) :
    σ.toRightStrength.app A B = (β_ (T.obj A) B).hom ≫ σ.app B A ≫ T.map (β_ B A).hom := rfl

end LeftStrength

namespace RightStrength

variable {T : Monad C}

@[simp]
lemma toLeftStrength_toRightStrength (τ : T.RightStrength) :
    τ.toLeftStrength.toRightStrength = τ := by
  ext A B
  simp only [LeftStrength.toRightStrength_app, toLeftStrength_app, Category.assoc,
    symmetry_assoc, ← Functor.map_comp, symmetry, Functor.map_id, Category.comp_id]

@[simp]
lemma _root_.CategoryTheory.Monad.LeftStrength.toRightStrength_toLeftStrength
    (σ : T.LeftStrength) : σ.toRightStrength.toLeftStrength = σ := by
  ext A B
  simp only [toLeftStrength_app, LeftStrength.toRightStrength_app, Category.assoc,
    symmetry_assoc, ← Functor.map_comp, symmetry, Functor.map_id, Category.comp_id]

/-- Canonical equivalence between right tensorial strengths and left tensorial strengths on a
monad `T` over a symmetric monoidal category `C`. -/
def equivLeftStrength (T : Monad C) : T.RightStrength ≃ T.LeftStrength where
  toFun := toLeftStrength
  invFun := LeftStrength.toRightStrength
  left_inv := toLeftStrength_toRightStrength
  right_inv := LeftStrength.toRightStrength_toLeftStrength

@[simp, grind =]
lemma equivLeftStrength_apply (τ : T.RightStrength) :
    equivLeftStrength T τ = τ.toLeftStrength := rfl

@[simp, grind =]
lemma equivLeftStrength_symm_apply (σ : T.LeftStrength) :
    (equivLeftStrength T).symm σ = σ.toRightStrength := rfl

/-- First Kock double strength `dstLeft A B : T.obj A ⊗ T.obj B ⟶ T.obj (A ⊗ B)`, applying the
right strength `τ.app A (T.obj B)` followed by `T.map (τ.toLeftStrength.app A B)` and `T.μ`. -/
def dstLeft (τ : T.RightStrength) (A B : C) : T.obj A ⊗ T.obj B ⟶ T.obj (A ⊗ B) :=
  τ.app A (T.obj B) ≫ T.map (τ.toLeftStrength.app A B) ≫ T.μ.app (A ⊗ B)

lemma dstLeft_def (τ : T.RightStrength) (A B : C) :
    τ.dstLeft A B = τ.app A (T.obj B) ≫ T.map (τ.toLeftStrength.app A B) ≫ T.μ.app (A ⊗ B) := rfl

/-- Second Kock double strength `dstRight A B : T.obj A ⊗ T.obj B ⟶ T.obj (A ⊗ B)`, applying the
left strength `τ.toLeftStrength.app (T.obj A) B` followed by `T.map (τ.app A B)` and `T.μ`. -/
def dstRight (τ : T.RightStrength) (A B : C) : T.obj A ⊗ T.obj B ⟶ T.obj (A ⊗ B) :=
  τ.toLeftStrength.app (T.obj A) B ≫ T.map (τ.app A B) ≫ T.μ.app (A ⊗ B)

lemma dstRight_def (τ : T.RightStrength) (A B : C) :
    τ.dstRight A B = τ.toLeftStrength.app (T.obj A) B ≫ T.map (τ.app A B) ≫ T.μ.app (A ⊗ B) := rfl

/-- Naturality of the first double strength `dstLeft` in both arguments. -/
@[reassoc (attr := simp)]
theorem dstLeft_naturality (τ : T.RightStrength) {A A' B B' : C} (f : A ⟶ A') (g : B ⟶ B') :
    (T.map f ⊗ₘ T.map g) ≫ τ.dstLeft A' B' = τ.dstLeft A B ≫ T.map (f ⊗ₘ g) := by
  dsimp only [dstLeft]
  rw [τ.naturality_assoc, ← Functor.map_comp_assoc, τ.toLeftStrength.naturality,
    Functor.map_comp_assoc, T.mu_naturality]
  simp only [Category.assoc]

@[reassoc (attr := simp)]
lemma dstLeft_naturality_left (τ : T.RightStrength) {A A' : C} (f : A ⟶ A') (B : C) :
    (T.map f ▷ T.obj B) ≫ τ.dstLeft A' B = τ.dstLeft A B ≫ T.map (f ▷ B) := by
  simpa only [tensorHom_id, Functor.map_id] using τ.dstLeft_naturality f (𝟙 B)

@[reassoc (attr := simp)]
lemma dstLeft_naturality_right (τ : T.RightStrength) (A : C) {B B' : C} (g : B ⟶ B') :
    (T.obj A ◁ T.map g) ≫ τ.dstLeft A B' = τ.dstLeft A B ≫ T.map (A ◁ g) := by
  simpa only [id_tensorHom, Functor.map_id] using τ.dstLeft_naturality (𝟙 A) g

/-- Naturality of the second double strength `dstRight` in both arguments. -/
@[reassoc (attr := simp)]
theorem dstRight_naturality (τ : T.RightStrength) {A A' B B' : C} (f : A ⟶ A') (g : B ⟶ B') :
    (T.map f ⊗ₘ T.map g) ≫ τ.dstRight A' B' = τ.dstRight A B ≫ T.map (f ⊗ₘ g) := by
  dsimp only [dstRight]
  rw [τ.toLeftStrength.naturality_assoc, ← Functor.map_comp_assoc, τ.naturality,
    Functor.map_comp_assoc, T.mu_naturality]
  simp only [Category.assoc]

@[reassoc (attr := simp)]
lemma dstRight_naturality_left (τ : T.RightStrength) {A A' : C} (f : A ⟶ A') (B : C) :
    (T.map f ▷ T.obj B) ≫ τ.dstRight A' B = τ.dstRight A B ≫ T.map (f ▷ B) := by
  simpa only [tensorHom_id, Functor.map_id] using τ.dstRight_naturality f (𝟙 B)

@[reassoc (attr := simp)]
lemma dstRight_naturality_right (τ : T.RightStrength) (A : C) {B B' : C} (g : B ⟶ B') :
    (T.obj A ◁ T.map g) ≫ τ.dstRight A B' = τ.dstRight A B ≫ T.map (A ◁ g) := by
  simpa only [id_tensorHom, Functor.map_id] using τ.dstRight_naturality (𝟙 A) g

/-- Left unit law for `dstLeft`: precomposing in the first slot with `T.η.app A` recovers the
induced left strength `τ.toLeftStrength.app A B`. -/
@[reassoc (attr := simp)]
theorem dstLeft_unit_left (τ : T.RightStrength) (A B : C) :
    dsimp% (T.η.app A ▷ T.obj B) ≫ τ.dstLeft A B = τ.toLeftStrength.app A B := by
  dsimp only [dstLeft]
  rw [τ.unit_assoc, ← T.unit_naturality_assoc, T.left_unit, Category.comp_id]
  rfl

/-- Right unit law for `dstLeft`: precomposing in the second slot with `T.η.app B` recovers `τ`. -/
@[reassoc (attr := simp)]
theorem dstLeft_unit_right (τ : T.RightStrength) (A B : C) :
    dsimp% (T.obj A ◁ T.η.app B) ≫ τ.dstLeft A B = τ.app A B := by
  dsimp only [dstLeft]
  rw [τ.naturality_right_assoc, ← Functor.map_comp_assoc, τ.toLeftStrength.unit,
    T.right_unit, Category.comp_id]

/-- Joint unit law `(T.η.app A ⊗ₘ T.η.app B) ≫ τ.dstLeft A B = T.η.app (A ⊗ B)`. -/
@[reassoc (attr := simp)]
theorem dstLeft_unit (τ : T.RightStrength) (A B : C) :
    dsimp% (T.η.app A ⊗ₘ T.η.app B) ≫ τ.dstLeft A B = T.η.app (A ⊗ B) := by
  rw [tensorHom_def, Category.assoc, τ.dstLeft_unit_right, τ.unit]

/-- Left unit law for `dstRight`: precomposing in the first slot with `T.η.app A` recovers
`τ.toLeftStrength.app A B`. -/
@[reassoc (attr := simp)]
theorem dstRight_unit_left (τ : T.RightStrength) (A B : C) :
    dsimp% (T.η.app A ▷ T.obj B) ≫ τ.dstRight A B = τ.toLeftStrength.app A B := by
  dsimp only [dstRight]
  rw [τ.toLeftStrength.naturality_left_assoc, ← Functor.map_comp_assoc, τ.unit,
    T.right_unit, Category.comp_id]
  rfl

/-- Right unit law for `dstRight`: precomposing in the second slot with `T.η.app B` recovers `τ`. -/
@[reassoc (attr := simp)]
theorem dstRight_unit_right (τ : T.RightStrength) (A B : C) :
    dsimp% (T.obj A ◁ T.η.app B) ≫ τ.dstRight A B = τ.app A B := by
  dsimp only [dstRight]
  rw [τ.toLeftStrength.unit_assoc, ← T.unit_naturality_assoc, T.left_unit, Category.comp_id]

/-- Joint unit law `(T.η.app A ⊗ₘ T.η.app B) ≫ τ.dstRight A B = T.η.app (A ⊗ B)`. -/
@[reassoc (attr := simp)]
theorem dstRight_unit (τ : T.RightStrength) (A B : C) :
    dsimp% (T.η.app A ⊗ₘ T.η.app B) ≫ τ.dstRight A B = T.η.app (A ⊗ B) := by
  rw [tensorHom_def, Category.assoc, τ.dstRight_unit_right, τ.unit]

/-- Conjugating `dstLeft B A` by the symmetric braiding produces `dstRight A B`. -/
@[reassoc]
theorem braiding_dstLeft_braiding (τ : T.RightStrength) (A B : C) :
    (β_ (T.obj A) (T.obj B)).hom ≫ τ.dstLeft B A ≫ T.map (β_ B A).hom = τ.dstRight A B := by
  dsimp only [dstLeft, dstRight, toLeftStrength]
  simp only [Category.assoc]
  congr 2
  rw [← T.mu_naturality]
  simp only [← Functor.map_comp_assoc, ← Functor.map_comp, Category.assoc, symmetry,
    Functor.map_id, Category.comp_id]

/-- Conjugating `dstRight B A` by the symmetric braiding produces `dstLeft A B`. -/
@[reassoc]
theorem braiding_dstRight_braiding (τ : T.RightStrength) (A B : C) :
    (β_ (T.obj A) (T.obj B)).hom ≫ τ.dstRight B A ≫ T.map (β_ B A).hom = τ.dstLeft A B := by
  rw [← τ.braiding_dstLeft_braiding B A]
  simp only [Category.assoc, symmetry_assoc, ← Functor.map_comp, symmetry, Functor.map_id,
    Category.comp_id]

/-- A right strength `τ : T.RightStrength` on a symmetric monoidal category is *commutative* (in
Kock's sense) if its two double strengths `dstLeft` and `dstRight` coincide at all objects. -/
def IsCommutative (τ : T.RightStrength) : Prop :=
  ∀ A B : C, τ.dstLeft A B = τ.dstRight A B

lemma isCommutative_def (τ : T.RightStrength) :
    τ.IsCommutative = ∀ A B : C, τ.dstLeft A B = τ.dstRight A B := rfl

@[grind =]
lemma isCommutative_iff (τ : T.RightStrength) :
    τ.IsCommutative ↔ ∀ A B : C, τ.dstLeft A B = τ.dstRight A B := Iff.rfl

/-- Commutativity of a strong monad `τ` is equivalent to symmetry of `dstLeft` with respect to the
braiding `β_`. -/
theorem isCommutative_iff_braiding (τ : T.RightStrength) :
    τ.IsCommutative ↔
      ∀ A B : C, (β_ (T.obj A) (T.obj B)).hom ≫ τ.dstLeft B A ≫ T.map (β_ B A).hom =
        τ.dstLeft A B := by
  simp only [isCommutative_iff, braiding_dstLeft_braiding]
  exact forall_congr' fun A ↦ forall_congr' fun B ↦ eq_comm

/-- Braiding symmetry of `dstLeft` for a commutative strong monad. -/
@[reassoc]
theorem dstLeft_braiding {τ : T.RightStrength} (hτ : τ.IsCommutative) (A B : C) :
    τ.dstLeft A B ≫ T.map (β_ A B).hom = (β_ (T.obj A) (T.obj B)).hom ≫ τ.dstLeft B A := by
  have h := (τ.isCommutative_iff_braiding.mp hτ) B A
  rw [← h]
  simp only [symmetry_assoc]

/-- Left monoidal unitality of `dstLeft` on a symmetric monoidal category. -/
@[reassoc]
theorem dstLeft_leftUnitality (τ : T.RightStrength) (B : C) :
    dsimp% (T.η.app (𝟙_ C) ▷ T.obj B) ≫ τ.dstLeft (𝟙_ C) B ≫ T.map (λ_ B).hom =
      (λ_ (T.obj B)).hom := by
  rw [← Category.assoc]
  exact congrArg (· ≫ T.map (λ_ B).hom) (τ.dstLeft_unit_left (𝟙_ C) B) |>.trans
    (τ.toLeftStrength.leftUnitor B)

/-- Right monoidal unitality of `dstLeft` on a symmetric monoidal category. -/
@[reassoc]
theorem dstLeft_rightUnitality (τ : T.RightStrength) (A : C) :
    dsimp% (T.obj A ◁ T.η.app (𝟙_ C)) ≫ τ.dstLeft A (𝟙_ C) ≫ T.map (ρ_ A).hom =
      (ρ_ (T.obj A)).hom := by
  rw [← Category.assoc, τ.dstLeft_unit_right, τ.rightUnitor]

/-- Monoidal associativity of `dstLeft` for a commutative strong monad. -/
@[reassoc]
theorem dstLeft_associativity {τ : T.RightStrength} (hτ : τ.IsCommutative) (A B D : C) :
    (τ.dstLeft A B ▷ T.obj D) ≫ τ.dstLeft (A ⊗ B) D ≫ T.map (α_ A B D).hom =
      (α_ (T.obj A) (T.obj B) (T.obj D)).hom ≫ (T.obj A ◁ τ.dstLeft B D) ≫
        τ.dstLeft A (B ⊗ D) := by
  let σ := τ.toLeftStrength
  have lhs_eq :
      (τ.dstLeft A B ▷ T.obj D) ≫ τ.dstLeft (A ⊗ B) D ≫ T.map (α_ A B D).hom =
        (τ.app A (T.obj B) ▷ T.obj D) ≫ τ.app (A ⊗ T.obj B) (T.obj D) ≫
          T.map ((σ.app A B ▷ T.obj D) ≫ τ.dstLeft (A ⊗ B) D ≫ T.map (α_ A B D).hom) ≫
          T.μ.app (A ⊗ (B ⊗ D)) := by
    dsimp only [dstLeft, σ]
    simp only [comp_whiskerRight, Category.assoc]
    rw [τ.mul_assoc (A ⊗ B) (T.obj D)]
    simp only [τ.naturality_left_assoc]
    congr 2
    rw [← T.mu_naturality_assoc, ← reassoc_of% (T.assoc ((A ⊗ B) ⊗ D)), ← T.mu_naturality]
    simp only [Functor.map_comp, Category.assoc]
    congr 3
    rw [← Functor.map_comp_assoc, ← T.mu_naturality, Functor.map_comp_assoc]
  have mid_eq :
      (σ.app A B ▷ T.obj D) ≫ τ.dstLeft (A ⊗ B) D ≫ T.map (α_ A B D).hom =
        (α_ A (T.obj B) (T.obj D)).hom ≫ (A ◁ τ.dstLeft B D) ≫ σ.app A (B ⊗ D) := by
    calc
      (σ.app A B ▷ T.obj D) ≫ τ.dstLeft (A ⊗ B) D ≫ T.map (α_ A B D).hom
        = (σ.app A B ▷ T.obj D) ≫ τ.dstRight (A ⊗ B) D ≫ T.map (α_ A B D).hom := by
          rw [hτ (A ⊗ B) D]
      _ = (σ.app A B ▷ T.obj D) ≫ σ.app (T.obj (A ⊗ B)) D ≫ T.map (τ.app (A ⊗ B) D) ≫
            T.μ.app ((A ⊗ B) ⊗ D) ≫ T.map (α_ A B D).hom := by
          dsimp only [dstRight, σ]; simp only [Category.assoc]
      _ = σ.app (A ⊗ T.obj B) D ≫ T.map ((σ.app A B ▷ D) ≫ τ.app (A ⊗ B) D ≫
            T.map (α_ A B D).hom) ≫ T.μ.app (A ⊗ (B ⊗ D)) := by
          rw [σ.naturality_left_assoc, ← T.mu_naturality]
          simp only [← Functor.map_comp_assoc]
      _ = (σ.app (A ⊗ T.obj B) D ≫ T.map (α_ A (T.obj B) D).hom) ≫
            T.map (A ◁ τ.app B D) ≫ T.map (σ.app A (B ⊗ D)) ≫ T.μ.app (A ⊗ (B ⊗ D)) := by
          dsimp only [σ]
          rw [τ.toLeftStrength_associator_comm A B D]
          simp only [Functor.map_comp, Category.assoc]
      _ = (α_ A (T.obj B) (T.obj D)).hom ≫ (A ◁ σ.app (T.obj B) D) ≫
            (σ.app A (T.obj B ⊗ D) ≫ T.map (A ◁ τ.app B D)) ≫
            T.map (σ.app A (B ⊗ D)) ≫ T.μ.app (A ⊗ (B ⊗ D)) := by
          rw [← σ.associator_hom A (T.obj B) D]
          simp only [Category.assoc]
      _ = (α_ A (T.obj B) (T.obj D)).hom ≫ (A ◁ σ.app (T.obj B) D) ≫
            (A ◁ T.map (τ.app B D)) ≫
            (σ.app A (T.obj (B ⊗ D)) ≫ T.map (σ.app A (B ⊗ D)) ≫ T.μ.app (A ⊗ (B ⊗ D))) := by
          rw [← σ.naturality_right A (τ.app B D)]
          simp only [Category.assoc]
      _ = (α_ A (T.obj B) (T.obj D)).hom ≫ (A ◁ τ.dstRight B D) ≫ σ.app A (B ⊗ D) := by
          rw [← σ.mul A (B ⊗ D)]
          dsimp only [dstRight, σ]
          simp only [whiskerLeft_comp, Category.assoc]
      _ = (α_ A (T.obj B) (T.obj D)).hom ≫ (A ◁ τ.dstLeft B D) ≫ σ.app A (B ⊗ D) := by
          rw [hτ B D]
  rw [lhs_eq, mid_eq]
  simp only [Functor.map_comp, Category.assoc]
  rw [τ.associator_assoc A (T.obj B) (T.obj D), ← τ.naturality_right_assoc]
  rfl

end RightStrength

end Symmetric

/-- The canonical right strength on the identity monad `Monad.id C` over any symmetric monoidal
category `C` is commutative. -/
theorem id.isCommutative_rightStrength (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [SymmetricCategory C] : (id.rightStrength C).IsCommutative := by
  intro A B
  dsimp only [RightStrength.dstLeft, RightStrength.dstRight, RightStrength.toLeftStrength]
  change 𝟙 (A ⊗ B) ≫ ((β_ A B).hom ≫ 𝟙 (B ⊗ A) ≫ (β_ B A).hom) ≫ 𝟙 (A ⊗ B) =
    ((β_ A B).hom ≫ 𝟙 (B ⊗ A) ≫ (β_ B A).hom) ≫ 𝟙 (A ⊗ B) ≫ 𝟙 (A ⊗ B)
  simp only [Category.id_comp, Category.comp_id, symmetry]

end Monad

namespace MonadIso

section Monoidal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {T₁ T₂ : Monad C}

/-- Transport a right tensorial strength along a monad isomorphism `e : T₁ ≅ T₂`. -/
def mapRightStrength (e : T₁ ≅ T₂) (τ : T₁.RightStrength) : T₂.RightStrength where
  app A B := (e.inv.app A ▷ B) ≫ τ.app A B ≫ e.hom.app (A ⊗ B)
  naturality {A A' B B'} f g := by
    have hnat : (T₂.map f ⊗ₘ g) ≫ (e.inv.app A' ▷ B') =
        (e.inv.app A ▷ B) ≫ (T₁.map f ⊗ₘ g) := by
      rw [← tensorHom_id (e.inv.app A') B', ← tensorHom_id (e.inv.app A) B,
        tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, e.inv.toNatTrans.naturality,
        Category.comp_id, Category.id_comp]
    rw [reassoc_of% hnat, τ.naturality_assoc, e.hom.toNatTrans.naturality]
    simp only [Category.assoc]
  rightUnitor A := by
    rw [Category.assoc, Category.assoc, ← e.hom.toNatTrans.naturality, τ.rightUnitor_assoc,
      ← rightUnitor_naturality, ← comp_whiskerRight_assoc]
    have hinv : e.inv.app A ≫ e.hom.app A = 𝟙 (T₂.obj A) :=
      congrArg (fun k ↦ k.app A) e.inv_hom_id
    rw [hinv, id_whiskerRight, Category.id_comp]
  associator A B D := by
    have hcancel : (e.hom.app (A ⊗ B) ▷ D) ≫ (e.inv.app (A ⊗ B) ▷ D) =
        𝟙 (T₁.obj (A ⊗ B) ⊗ D) := by
      rw [← comp_whiskerRight]
      have hhom : e.hom.app (A ⊗ B) ≫ e.inv.app (A ⊗ B) = 𝟙 (T₁.obj (A ⊗ B)) :=
        congrArg (fun k ↦ k.app (A ⊗ B)) e.hom_inv_id
      rw [hhom, id_whiskerRight]
    simp only [comp_whiskerRight, Category.assoc]
    rw [reassoc_of% hcancel, ← e.hom.toNatTrans.naturality (α_ A B D).hom, τ.associator_assoc]
    have hassoc_nat : (e.inv.app A ▷ B ▷ D) ≫ (α_ (T₁.obj A) B D).hom =
        (α_ (T₂.obj A) B D).hom ≫ (e.inv.app A ▷ (B ⊗ D)) := by
      rw [whiskerRight_tensor (e.inv.app A) B D, Iso.hom_inv_id_assoc]
    rw [reassoc_of% hassoc_nat]
  unit A B := by
    rw [← comp_whiskerRight_assoc, MonadHom.app_η, τ.unit_assoc, MonadHom.app_η]
  mul A B := by
    have hmul : dsimp% T₂.μ.app A ≫ e.inv.app A =
        (T₂.map (e.inv.app A) ≫ e.inv.app (T₁.obj A)) ≫ T₁.μ.app A := e.inv.app_μ A
    rw [← comp_whiskerRight_assoc, hmul]
    simp only [comp_whiskerRight, Category.assoc, τ.mul_assoc]
    have hnat : (T₂.map (e.inv.app A) ▷ B) ≫ (e.inv.app (T₁.obj A) ▷ B) ≫
        τ.app (T₁.obj A) B =
        (e.inv.app (T₂.obj A) ▷ B) ≫ τ.app (T₂.obj A) B ≫ T₁.map (e.inv.app A ▷ B) := by
      have h1 : T₂.map (e.inv.app A) ≫ e.inv.app (T₁.obj A) =
          e.inv.app (T₂.obj A) ≫ T₁.map (e.inv.app A) := e.inv.toNatTrans.naturality (e.inv.app A)
      rw [← comp_whiskerRight_assoc, h1, comp_whiskerRight_assoc, τ.naturality_left]
    rw [reassoc_of% hnat]
    congr 2
    have hμ : T₁.μ.app (A ⊗ B) ≫ e.hom.app (A ⊗ B) =
        T₁.map (e.hom.app (A ⊗ B)) ≫ e.hom.app (T₂.obj (A ⊗ B)) ≫ T₂.μ.app (A ⊗ B) := by
      simpa only [Category.assoc] using e.hom.app_μ (A ⊗ B)
    rw [hμ]
    simp only [← Functor.map_comp_assoc]
    have h2 : T₁.map ((e.inv.app A ▷ B) ≫ τ.app A B ≫ e.hom.app (A ⊗ B)) ≫
        e.hom.app (T₂.obj (A ⊗ B)) =
        e.hom.app (T₂.obj A ⊗ B) ≫
          T₂.map ((e.inv.app A ▷ B) ≫ τ.app A B ≫ e.hom.app (A ⊗ B)) :=
      e.hom.toNatTrans.naturality _
    rw [reassoc_of% h2]

@[simp, grind =]
lemma mapRightStrength_app (e : T₁ ≅ T₂) (τ : T₁.RightStrength) (A B : C) :
    (mapRightStrength e τ).app A B = (e.inv.app A ▷ B) ≫ τ.app A B ≫ e.hom.app (A ⊗ B) := rfl

@[simp]
lemma mapRightStrength_refl (τ : T₁.RightStrength) :
    mapRightStrength (Iso.refl T₁) τ = τ := by
  ext A B
  change (𝟙 (T₁.obj A) ▷ B) ≫ τ.app A B ≫ 𝟙 (T₁.obj (A ⊗ B)) = τ.app A B
  rw [id_whiskerRight, Category.id_comp, Category.comp_id]

@[simp]
lemma mapRightStrength_trans {T₃ : Monad C} (e₁ : T₁ ≅ T₂) (e₂ : T₂ ≅ T₃) (τ : T₁.RightStrength) :
    mapRightStrength (e₁ ≪≫ e₂) τ = mapRightStrength e₂ (mapRightStrength e₁ τ) := by
  ext A B
  change ((e₂.inv.app A ≫ e₁.inv.app A) ▷ B) ≫ τ.app A B ≫
      (e₁.hom.app (A ⊗ B) ≫ e₂.hom.app (A ⊗ B)) =
    (e₂.inv.app A ▷ B) ≫ ((e₁.inv.app A ▷ B) ≫ τ.app A B ≫ e₁.hom.app (A ⊗ B)) ≫
      e₂.hom.app (A ⊗ B)
  simp only [comp_whiskerRight, Category.assoc]

@[simp]
lemma mapRightStrength_symm_mapRightStrength (e : T₁ ≅ T₂) (τ : T₁.RightStrength) :
    mapRightStrength e.symm (mapRightStrength e τ) = τ := by
  rw [← mapRightStrength_trans, Iso.self_symm_id, mapRightStrength_refl]

@[simp]
lemma mapRightStrength_mapRightStrength_symm (e : T₁ ≅ T₂) (τ : T₂.RightStrength) :
    mapRightStrength e (mapRightStrength e.symm τ) = τ := by
  rw [← mapRightStrength_trans, Iso.symm_self_id, mapRightStrength_refl]

end Monoidal

section Symmetric

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] {T₁ T₂ : Monad C}

lemma mapRightStrength_toLeftStrength_app (e : T₁ ≅ T₂) (τ : T₁.RightStrength) (A B : C) :
    (mapRightStrength e τ).toLeftStrength.app A B =
      (A ◁ e.inv.app B) ≫ τ.toLeftStrength.app A B ≫ e.hom.app (A ⊗ B) := by
  simp only [Monad.RightStrength.toLeftStrength_app, mapRightStrength_app, Category.assoc]
  rw [← braiding_naturality_right_assoc A (e.inv.app B)]
  congr 3
  rw [← e.hom.toNatTrans.naturality (β_ B A).hom]

lemma mapRightStrength_dstLeft (e : T₁ ≅ T₂) (τ : T₁.RightStrength) (A B : C) :
    (mapRightStrength e τ).dstLeft A B =
      (e.inv.app A ⊗ₘ e.inv.app B) ≫ τ.dstLeft A B ≫ e.hom.app (A ⊗ B) := by
  dsimp only [Monad.RightStrength.dstLeft]
  rw [mapRightStrength_app, mapRightStrength_toLeftStrength_app, tensorHom_def]
  simp only [Functor.map_comp, Category.assoc]
  congr 1
  have h1 : e.hom.app (A ⊗ T₂.obj B) ≫ T₂.map (A ◁ e.inv.app B) =
      T₁.map (A ◁ e.inv.app B) ≫ e.hom.app (A ⊗ T₁.obj B) :=
    (e.hom.toNatTrans.naturality (A ◁ e.inv.app B)).symm
  rw [reassoc_of% h1, ← τ.naturality_right_assoc]
  congr 2
  have h2 : e.hom.app (A ⊗ T₁.obj B) ≫ T₂.map (τ.toLeftStrength.app A B) =
      T₁.map (τ.toLeftStrength.app A B) ≫ e.hom.app (T₁.obj (A ⊗ B)) :=
    (e.hom.toNatTrans.naturality (τ.toLeftStrength.app A B)).symm
  have h3 : e.hom.app (T₁.obj (A ⊗ B)) ≫ T₂.map (e.hom.app (A ⊗ B)) =
      T₁.map (e.hom.app (A ⊗ B)) ≫ e.hom.app (T₂.obj (A ⊗ B)) :=
    (e.hom.toNatTrans.naturality (e.hom.app (A ⊗ B))).symm
  have hμ : T₁.map (e.hom.app (A ⊗ B)) ≫ e.hom.app (T₂.obj (A ⊗ B)) ≫ T₂.μ.app (A ⊗ B) =
      T₁.μ.app (A ⊗ B) ≫ e.hom.app (A ⊗ B) := by
    simpa only [Category.assoc] using (e.hom.app_μ (A ⊗ B)).symm
  rw [reassoc_of% h2, reassoc_of% h3, hμ]

lemma mapRightStrength_dstRight (e : T₁ ≅ T₂) (τ : T₁.RightStrength) (A B : C) :
    (mapRightStrength e τ).dstRight A B =
      (e.inv.app A ⊗ₘ e.inv.app B) ≫ τ.dstRight A B ≫ e.hom.app (A ⊗ B) := by
  rw [← (mapRightStrength e τ).braiding_dstLeft_braiding, mapRightStrength_dstLeft]
  simp only [Category.assoc]
  rw [← braiding_naturality_assoc (e.inv.app A) (e.inv.app B)]
  congr 1
  rw [← e.hom.toNatTrans.naturality (β_ B A).hom, ← Category.assoc (τ.dstLeft B A),
    ← Category.assoc (β_ (T₁.obj A) (T₁.obj B)).hom, τ.braiding_dstLeft_braiding]

/-- Transporting a right strength along a monad isomorphism preserves and reflects commutativity. -/
@[simp]
theorem isCommutative_mapRightStrength_iff (e : T₁ ≅ T₂) (τ : T₁.RightStrength) :
    (mapRightStrength e τ).IsCommutative ↔ τ.IsCommutative := by
  refine ⟨fun h ↦ ?_, fun h A B ↦ ?_⟩
  · rw [← mapRightStrength_symm_mapRightStrength e τ]
    intro A B
    rw [mapRightStrength_dstLeft, mapRightStrength_dstRight, h A B]
  · rw [mapRightStrength_dstLeft, mapRightStrength_dstRight, h A B]

end Symmetric

end MonadIso

namespace Monad

section WriterStrength

/-- Canonical right tensorial strength on `writerTypeMonad W` (`X ↦ W × X`) over `Type u`, sending
`((w, a), b)` to `(w, (a, b))`. -/
def writerRightStrength (W : Type u) [Monoid W] : (writerTypeMonad W).RightStrength where
  app A B := ↾fun p : (W × A) × B ↦ (p.1.1, (p.1.2, p.2))
  naturality _ _ := rfl
  rightUnitor _ := rfl
  associator _ _ _ := rfl
  unit _ _ := rfl
  mul _ _ := rfl

@[simp, grind =]
lemma writerRightStrength_app_apply (W : Type u) [Monoid W] {A B : Type u}
    (p : (W × A) × B) :
    (dsimp% (writerRightStrength W).app A B p) = (p.1.1, (p.1.2, p.2)) := rfl

@[simp, grind =]
lemma writerRightStrength_toLeftStrength_app_apply (W : Type u) [Monoid W] {A B : Type u}
    (p : A × (W × B)) :
    (dsimp% (writerRightStrength W).toLeftStrength.app A B p) = (p.2.1, (p.1, p.2.2)) := rfl

@[simp, grind =]
lemma writerRightStrength_dstLeft_apply (W : Type u) [Monoid W] {A B : Type u}
    (p : (W × A) × (W × B)) :
    (dsimp% (writerRightStrength W).dstLeft A B p) = (p.1.1 * p.2.1, (p.1.2, p.2.2)) := rfl

@[simp, grind =]
lemma writerRightStrength_dstRight_apply (W : Type u) [Monoid W] {A B : Type u}
    (p : (W × A) × (W × B)) :
    (dsimp% (writerRightStrength W).dstRight A B p) = (p.2.1 * p.1.1, (p.1.2, p.2.2)) := rfl

/-- The writer monad `writerTypeMonad W` equipped with its canonical right strength on `Type u` is
commutative if and only if the monoid `W` is commutative (`∀ a b : W, a * b = b * a`). -/
theorem isCommutative_writerRightStrength_iff (W : Type u) [Monoid W] :
    (writerRightStrength W).IsCommutative ↔ ∀ a b : W, a * b = b * a := by
  refine ⟨fun h a b ↦ ?_, fun h A B ↦ ?_⟩
  · have hab := congrArg
      (fun f : ((writerTypeMonad W).obj PUnit ⊗ (writerTypeMonad W).obj PUnit) ⟶
          (writerTypeMonad W).obj (PUnit ⊗ PUnit) ↦
        (f ((a, PUnit.unit), (b, PUnit.unit))).1)
      (h PUnit PUnit)
    exact hab
  · ext ⟨⟨w₁, a⟩, ⟨w₂, b⟩⟩
    change (w₁ * w₂, (a, b)) = (w₂ * w₁, (a, b))
    rw [h w₁ w₂]

/-- Whenever `W` is a commutative monoid, `writerRightStrength W` is a commutative strong monad. -/
theorem isCommutative_writerRightStrength (W : Type u) [CommMonoid W] :
    (writerRightStrength W).IsCommutative :=
  (isCommutative_writerRightStrength_iff W).mpr mul_comm

/-- Concrete `[Nontrivial]` commutative strong monad witness on `Type 0` via the multiplicative
monoid `ℕ`. -/
theorem isCommutative_writerRightStrength_nat :
    (writerRightStrength ℕ).IsCommutative :=
  isCommutative_writerRightStrength ℕ

/-- Concrete `[Nontrivial]` non-commutative strong monad witness on `Type 0`: the writer monad for
`FreeMonoid Bool` is a strong monad whose canonical strength is not commutative. -/
theorem not_isCommutative_writerRightStrength_freeMonoid_bool :
    ¬ (writerRightStrength (FreeMonoid Bool)).IsCommutative := by
  rw [isCommutative_writerRightStrength_iff]
  intro h
  have htf := congrArg FreeMonoid.toList (h (FreeMonoid.of true) (FreeMonoid.of false))
  have hlist : ([true, false] : List Bool) = [false, true] := htf
  injection hlist with hhead
  cases hhead

end WriterStrength

end Monad

end CategoryTheory
