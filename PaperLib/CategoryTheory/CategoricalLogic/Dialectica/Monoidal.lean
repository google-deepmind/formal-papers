/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.CategoryTheory.CategoricalLogic.Dialectica.Basic
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# The Disjunctive Monoidal Structure on `GSet`

This module equips Valeria de Paiva's Dialectica category `GSet` with the disjunctive
symmetric monoidal product `⊔`:
- on objects, `(Q₁, A₁, κ₁) ⊔ (Q₂, A₂, κ₂)` has questions `(A₂ → Q₁) × (A₁ → Q₂)`, answers
  `A₁ × A₂`, and Boolean relation `((q₁, q₂), (a₁, a₂)) ↦ κ₁ (q₁ a₂) a₁ || κ₂ (q₂ a₁) a₂`;
- the monoidal unit is `(PUnit, PUnit, fun _ _ ↦ false)`.

To keep `GSet` free of monoidal instance diamonds (since `GSet` supports several distinct linear
logic monoidal structures), we provide the explicit operations and coherence isomorphisms on
`GSet`, packaged both as explicit structures (`GSet.disjMonoidalCategory`,
`GSet.disjSymmetricCategory`) and as global canonical `MonoidalCategory` and `SymmetricCategory`
instances on the type synonym `DisjGSet`.

## Main declarations

- `PaperLib.CategoryTheory.Dialectica.GSet.disjObj`,
  `PaperLib.CategoryTheory.Dialectica.GSet.disjUnit`,
  `PaperLib.CategoryTheory.Dialectica.GSet.disjHom`,
  `PaperLib.CategoryTheory.Dialectica.GSet.disjWhiskerLeft`,
  `PaperLib.CategoryTheory.Dialectica.GSet.disjWhiskerRight`.
- `PaperLib.CategoryTheory.Dialectica.GSet.disjAssociator`,
  `PaperLib.CategoryTheory.Dialectica.GSet.disjLeftUnitor`,
  `PaperLib.CategoryTheory.Dialectica.GSet.disjRightUnitor`,
  `PaperLib.CategoryTheory.Dialectica.GSet.disjBraiding`.
- `PaperLib.CategoryTheory.Dialectica.GSet.disjMonoidalCategory`,
  `PaperLib.CategoryTheory.Dialectica.GSet.disjSymmetricCategory`.
- `PaperLib.CategoryTheory.Dialectica.DisjGSet`,
  `PaperLib.CategoryTheory.Dialectica.DisjGSet.instCategory`,
  `PaperLib.CategoryTheory.Dialectica.DisjGSet.instMonoidalCategory`,
  `PaperLib.CategoryTheory.Dialectica.DisjGSet.instSymmetricCategory`.
- `PaperLib.CategoryTheory.Dialectica.DisjGSet.unitHomEquivAnswer`,
  `PaperLib.CategoryTheory.Dialectica.DisjGSet.ofFunctor`,
  `PaperLib.CategoryTheory.Dialectica.DisjGSet.toGSetFunctor`,
  `PaperLib.CategoryTheory.Dialectica.DisjGSet.equivGSet`.

## References

- V. C. V. de Paiva, *A Dialectica-like model of linear logic*, in *Category Theory and
  Computer Science*, LNCS 389, Springer-Verlag, 1989, pp. 341–356,
  `doi:10.1007/BFb0018360`.
- A. Blass, *Questions and answers — a category arising in linear logic, complexity theory,
  and set theory*, 1995, `doi:10.48550/arxiv.math/9309208`.
- S. Mac Lane, *Categories for the Working Mathematician*, Graduate Texts in Math. 5,
  Springer-Verlag, 1971, `doi:10.1007/978-1-4612-9839-7`.
* Andrea Censi, Emilio Frazzoli, Jonathan Lorand, Gioele Zardini, *Categorification of Negative
  Information using Enrichment*, arXiv:2207.13589 (2022) (source licensed under CC BY 4.0).
-/

public section

universe u

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.BraidedCategory

namespace PaperLib.CategoryTheory.Dialectica

namespace GSet

/-! ### Disjunctive Monoidal Operations on `GSet` -/

/-- The disjunctive monoidal product `X ⊔ Y` of two objects in `GSet`:
questions are pairs `(Y.Answer → X.Question) × (X.Answer → Y.Question)`, answers are pairs
`X.Answer × Y.Answer`, and the Boolean relation is `X.rel (q.1 a.2) a.1 || Y.rel (q.2 a.1) a.2`. -/
@[expose]
def disjObj (X Y : GSet.{u}) : GSet.{u} where
  Question := (Y.Answer → X.Question) × (X.Answer → Y.Question)
  Answer := X.Answer × Y.Answer
  rel q a := X.rel (q.1 a.2) a.1 || Y.rel (q.2 a.1) a.2

@[simp]
lemma disjObj_question (X Y : GSet.{u}) :
    (X.disjObj Y).Question = ((Y.Answer → X.Question) × (X.Answer → Y.Question)) :=
  rfl

@[simp]
lemma disjObj_answer (X Y : GSet.{u}) :
    (X.disjObj Y).Answer = (X.Answer × Y.Answer) :=
  rfl

@[simp]
lemma disjObj_rel (X Y : GSet.{u}) (q : (X.disjObj Y).Question) (a : (X.disjObj Y).Answer) :
    (X.disjObj Y).rel q a = (X.rel (q.1 a.2) a.1 || Y.rel (q.2 a.1) a.2) :=
  rfl

lemma disjObj_holds (X Y : GSet.{u}) (q : (X.disjObj Y).Question) (a : (X.disjObj Y).Answer) :
    (X.disjObj Y).Holds q a ↔ X.Holds (q.1 a.2) a.1 ∨ Y.Holds (q.2 a.1) a.2 := by
  simp only [holds_iff, disjObj_rel, Bool.or_eq_true]

/-- The monoidal unit `1_⊔ = (PUnit, PUnit, false)` for the disjunctive product on `GSet`. -/
@[expose]
def disjUnit : GSet.{u} where
  Question := PUnit.{u + 1}
  Answer := PUnit.{u + 1}
  rel _ _ := false

@[simp]
lemma disjUnit_question : disjUnit.{u}.Question = PUnit.{u + 1} :=
  rfl

@[simp]
lemma disjUnit_answer : disjUnit.{u}.Answer = PUnit.{u + 1} :=
  rfl

@[simp]
lemma disjUnit_rel (q : disjUnit.{u}.Question) (a : disjUnit.{u}.Answer) :
    disjUnit.{u}.rel q a = false :=
  rfl

lemma disjUnit_not_holds (q : disjUnit.{u}.Question) (a : disjUnit.{u}.Answer) :
    ¬ disjUnit.{u}.Holds q a := by
  simp only [holds_iff, disjUnit_rel, Bool.false_eq_true, not_false_eq_true]

/-- The disjunctive tensor product `f ⊔ g` of two morphisms in `GSet`. -/
@[expose]
def disjHom {X₁ Y₁ X₂ Y₂ : GSet.{u}} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    X₁.disjObj X₂ ⟶ Y₁.disjObj Y₂ where
  backward q := (fun a₂ ↦ f.backward (q.1 (g.forward a₂)),
    fun a₁ ↦ g.backward (q.2 (f.forward a₁)))
  forward a := (f.forward a.1, g.forward a.2)
  rel_le q a := by
    have h₁ := Bool.le_iff_imp.1 (f.rel_le (q.1 (g.forward a.2)) a.1)
    have h₂ := Bool.le_iff_imp.1 (g.rel_le (q.2 (f.forward a.1)) a.2)
    change (X₁.rel _ _ || X₂.rel _ _) ≤ (Y₁.rel _ _ || Y₂.rel _ _)
    rw [Bool.le_iff_imp, Bool.or_eq_true, Bool.or_eq_true]
    exact Or.imp h₁ h₂

@[simp]
lemma disjHom_backward {X₁ Y₁ X₂ Y₂ : GSet.{u}} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂)
    (q : (Y₁.disjObj Y₂).Question) :
    (disjHom f g).backward q =
      (fun a₂ ↦ f.backward (q.1 (g.forward a₂)), fun a₁ ↦ g.backward (q.2 (f.forward a₁))) :=
  rfl

@[simp]
lemma disjHom_forward {X₁ Y₁ X₂ Y₂ : GSet.{u}} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂)
    (a : (X₁.disjObj X₂).Answer) :
    (disjHom f g).forward a = (f.forward a.1, g.forward a.2) :=
  rfl

/-- Left whiskering `X ◁ g` for the disjunctive product on `GSet`. -/
@[expose]
def disjWhiskerLeft (X : GSet.{u}) {Y₁ Y₂ : GSet.{u}} (g : Y₁ ⟶ Y₂) :
    X.disjObj Y₁ ⟶ X.disjObj Y₂ where
  backward q := (fun a₂ ↦ q.1 (g.forward a₂), fun a₁ ↦ g.backward (q.2 a₁))
  forward a := (a.1, g.forward a.2)
  rel_le q a := by
    have h₂ := Bool.le_iff_imp.1 (g.rel_le (q.2 a.1) a.2)
    change (X.rel _ _ || Y₁.rel _ _) ≤ (X.rel _ _ || Y₂.rel _ _)
    rw [Bool.le_iff_imp, Bool.or_eq_true, Bool.or_eq_true]
    exact Or.imp_right h₂

@[simp]
lemma disjWhiskerLeft_backward (X : GSet.{u}) {Y₁ Y₂ : GSet.{u}} (g : Y₁ ⟶ Y₂)
    (q : (X.disjObj Y₂).Question) :
    (disjWhiskerLeft X g).backward q =
      (fun a₂ ↦ q.1 (g.forward a₂), fun a₁ ↦ g.backward (q.2 a₁)) :=
  rfl

@[simp]
lemma disjWhiskerLeft_forward (X : GSet.{u}) {Y₁ Y₂ : GSet.{u}} (g : Y₁ ⟶ Y₂)
    (a : (X.disjObj Y₁).Answer) :
    (disjWhiskerLeft X g).forward a = (a.1, g.forward a.2) :=
  rfl

/-- Right whiskering `f ▷ Y` for the disjunctive product on `GSet`. -/
@[expose]
def disjWhiskerRight {X₁ X₂ : GSet.{u}} (f : X₁ ⟶ X₂) (Y : GSet.{u}) :
    X₁.disjObj Y ⟶ X₂.disjObj Y where
  backward q := (fun a₂ ↦ f.backward (q.1 a₂), fun a₁ ↦ q.2 (f.forward a₁))
  forward a := (f.forward a.1, a.2)
  rel_le q a := by
    have h₁ := Bool.le_iff_imp.1 (f.rel_le (q.1 a.2) a.1)
    change (X₁.rel _ _ || Y.rel _ _) ≤ (X₂.rel _ _ || Y.rel _ _)
    rw [Bool.le_iff_imp, Bool.or_eq_true, Bool.or_eq_true]
    exact Or.imp_left h₁

@[simp]
lemma disjWhiskerRight_backward {X₁ X₂ : GSet.{u}} (f : X₁ ⟶ X₂) (Y : GSet.{u})
    (q : (X₂.disjObj Y).Question) :
    (disjWhiskerRight f Y).backward q =
      (fun a₂ ↦ f.backward (q.1 a₂), fun a₁ ↦ q.2 (f.forward a₁)) :=
  rfl

@[simp]
lemma disjWhiskerRight_forward {X₁ X₂ : GSet.{u}} (f : X₁ ⟶ X₂) (Y : GSet.{u})
    (a : (X₁.disjObj Y).Answer) :
    (disjWhiskerRight f Y).forward a = (f.forward a.1, a.2) :=
  rfl

/-- The associator isomorphism `(X ⊔ Y) ⊔ Z ≅ X ⊔ (Y ⊔ Z)` for the disjunctive product on
`GSet`. -/
@[expose]
def disjAssociator (X Y Z : GSet.{u}) :
    (X.disjObj Y).disjObj Z ≅ X.disjObj (Y.disjObj Z) where
  hom :=
    { backward := fun q ↦
        (fun a₃ ↦ (fun a₂ ↦ q.1 (a₂, a₃), fun a₁ ↦ (q.2 a₁).1 a₃),
          fun a₁₂ ↦ (q.2 a₁₂.1).2 a₁₂.2)
      forward := fun a ↦ (a.1.1, (a.1.2, a.2))
      rel_le := fun _ _ ↦ (Bool.or_assoc _ _ _).le }
  inv :=
    { backward := fun q ↦
        (fun a₂₃ ↦ (q.1 a₂₃.2).1 a₂₃.1,
          fun a₁ ↦ (fun a₃ ↦ (q.1 a₃).2 a₁, fun a₂ ↦ q.2 (a₁, a₂)))
      forward := fun a ↦ ((a.1, a.2.1), a.2.2)
      rel_le := fun _ _ ↦ (Bool.or_assoc _ _ _).symm.le }
  hom_inv_id := rfl
  inv_hom_id := rfl

@[simp]
lemma disjAssociator_hom_backward (X Y Z : GSet.{u})
    (q : (X.disjObj (Y.disjObj Z)).Question) :
    (disjAssociator X Y Z).hom.backward q =
      (fun a₃ ↦ (fun a₂ ↦ q.1 (a₂, a₃), fun a₁ ↦ (q.2 a₁).1 a₃),
        fun a₁₂ ↦ (q.2 a₁₂.1).2 a₁₂.2) :=
  rfl

@[simp]
lemma disjAssociator_hom_forward (X Y Z : GSet.{u})
    (a : ((X.disjObj Y).disjObj Z).Answer) :
    (disjAssociator X Y Z).hom.forward a = (a.1.1, (a.1.2, a.2)) :=
  rfl

@[simp]
lemma disjAssociator_inv_backward (X Y Z : GSet.{u})
    (q : ((X.disjObj Y).disjObj Z).Question) :
    (disjAssociator X Y Z).inv.backward q =
      (fun a₂₃ ↦ (q.1 a₂₃.2).1 a₂₃.1,
        fun a₁ ↦ (fun a₃ ↦ (q.1 a₃).2 a₁, fun a₂ ↦ q.2 (a₁, a₂))) :=
  rfl

@[simp]
lemma disjAssociator_inv_forward (X Y Z : GSet.{u})
    (a : (X.disjObj (Y.disjObj Z)).Answer) :
    (disjAssociator X Y Z).inv.forward a = ((a.1, a.2.1), a.2.2) :=
  rfl

/-- The left unitor isomorphism `1_⊔ ⊔ X ≅ X` for the disjunctive product on `GSet`. -/
@[expose]
def disjLeftUnitor (X : GSet.{u}) : disjUnit.disjObj X ≅ X where
  hom :=
    { backward := fun q ↦ (fun _ ↦ PUnit.unit, fun _ ↦ q)
      forward := fun a ↦ a.2
      rel_le := fun q a ↦ by simp [disjObj, disjUnit] }
  inv :=
    { backward := fun q ↦ q.2 PUnit.unit
      forward := fun a ↦ (PUnit.unit, a)
      rel_le := fun q a ↦ by simp [disjObj, disjUnit] }
  hom_inv_id := rfl
  inv_hom_id := rfl

@[simp]
lemma disjLeftUnitor_hom_backward (X : GSet.{u}) (q : X.Question) :
    (disjLeftUnitor X).hom.backward q = (fun _ ↦ PUnit.unit, fun _ ↦ q) :=
  rfl

@[simp]
lemma disjLeftUnitor_hom_forward (X : GSet.{u}) (a : (disjUnit.disjObj X).Answer) :
    (disjLeftUnitor X).hom.forward a = a.2 :=
  rfl

@[simp]
lemma disjLeftUnitor_inv_backward (X : GSet.{u}) (q : (disjUnit.disjObj X).Question) :
    (disjLeftUnitor X).inv.backward q = q.2 PUnit.unit :=
  rfl

@[simp]
lemma disjLeftUnitor_inv_forward (X : GSet.{u}) (a : X.Answer) :
    (disjLeftUnitor X).inv.forward a = (PUnit.unit, a) :=
  rfl

/-- The right unitor isomorphism `X ⊔ 1_⊔ ≅ X` for the disjunctive product on `GSet`. -/
@[expose]
def disjRightUnitor (X : GSet.{u}) : X.disjObj disjUnit ≅ X where
  hom :=
    { backward := fun q ↦ (fun _ ↦ q, fun _ ↦ PUnit.unit)
      forward := fun a ↦ a.1
      rel_le := fun q a ↦ by simp [disjObj, disjUnit] }
  inv :=
    { backward := fun q ↦ q.1 PUnit.unit
      forward := fun a ↦ (a, PUnit.unit)
      rel_le := fun q a ↦ by simp [disjObj, disjUnit] }
  hom_inv_id := rfl
  inv_hom_id := rfl

@[simp]
lemma disjRightUnitor_hom_backward (X : GSet.{u}) (q : X.Question) :
    (disjRightUnitor X).hom.backward q = (fun _ ↦ q, fun _ ↦ PUnit.unit) :=
  rfl

@[simp]
lemma disjRightUnitor_hom_forward (X : GSet.{u}) (a : (X.disjObj disjUnit).Answer) :
    (disjRightUnitor X).hom.forward a = a.1 :=
  rfl

@[simp]
lemma disjRightUnitor_inv_backward (X : GSet.{u}) (q : (X.disjObj disjUnit).Question) :
    (disjRightUnitor X).inv.backward q = q.1 PUnit.unit :=
  rfl

@[simp]
lemma disjRightUnitor_inv_forward (X : GSet.{u}) (a : X.Answer) :
    (disjRightUnitor X).inv.forward a = (a, PUnit.unit) :=
  rfl

/-- The symmetric braiding isomorphism `X ⊔ Y ≅ Y ⊔ X` for the disjunctive product on `GSet`. -/
@[expose]
def disjBraiding (X Y : GSet.{u}) : X.disjObj Y ≅ Y.disjObj X where
  hom :=
    { backward := fun q ↦ (q.2, q.1)
      forward := fun a ↦ (a.2, a.1)
      rel_le := fun _ _ ↦ (Bool.or_comm _ _).le }
  inv :=
    { backward := fun q ↦ (q.2, q.1)
      forward := fun a ↦ (a.2, a.1)
      rel_le := fun _ _ ↦ (Bool.or_comm _ _).le }
  hom_inv_id := rfl
  inv_hom_id := rfl

@[simp]
lemma disjBraiding_hom_backward (X Y : GSet.{u}) (q : (Y.disjObj X).Question) :
    (disjBraiding X Y).hom.backward q = (q.2, q.1) :=
  rfl

@[simp]
lemma disjBraiding_hom_forward (X Y : GSet.{u}) (a : (X.disjObj Y).Answer) :
    (disjBraiding X Y).hom.forward a = (a.2, a.1) :=
  rfl

@[simp]
lemma disjBraiding_inv_backward (X Y : GSet.{u}) (q : (X.disjObj Y).Question) :
    (disjBraiding X Y).inv.backward q = (q.2, q.1) :=
  rfl

@[simp]
lemma disjBraiding_inv_forward (X Y : GSet.{u}) (a : (Y.disjObj X).Answer) :
    (disjBraiding X Y).inv.forward a = (a.2, a.1) :=
  rfl

/-- Explicit `MonoidalCategory` structure on `GSet` given by the disjunctive product `⊔` and
unit `disjUnit`. Not registered as a global instance on `GSet` to avoid diamonds with other linear
logic monoidal structures; see `DisjGSet` for the canonical global instance. -/
@[expose, instance_reducible]
def disjMonoidalCategory : MonoidalCategory.{u} GSet.{u} where
  tensorObj := disjObj
  whiskerLeft := disjWhiskerLeft
  whiskerRight := disjWhiskerRight
  tensorHom := disjHom
  tensorUnit := disjUnit
  associator := disjAssociator
  leftUnitor := disjLeftUnitor
  rightUnitor := disjRightUnitor
  tensorHom_def _ _ := rfl
  id_tensorHom_id _ _ := rfl
  tensorHom_comp_tensorHom _ _ _ _ := rfl
  whiskerLeft_id _ _ := rfl
  id_whiskerRight _ _ := rfl
  associator_naturality _ _ _ := rfl
  leftUnitor_naturality _ := rfl
  rightUnitor_naturality _ := rfl
  pentagon _ _ _ _ := rfl
  triangle _ _ := rfl

/-- Explicit `SymmetricCategory` structure on `GSet` for the disjunctive monoidal structure
`GSet.disjMonoidalCategory`. -/
@[expose, instance_reducible]
def disjSymmetricCategory : @SymmetricCategory.{u} GSet.{u} _ disjMonoidalCategory :=
  @SymmetricCategory.mk GSet.{u} _ disjMonoidalCategory
    (@BraidedCategory.mk GSet.{u} _ disjMonoidalCategory
      disjBraiding
      (fun _ {_ _} _ ↦ rfl)
      (fun {_ _} _ _ ↦ rfl)
      (fun _ _ _ ↦ rfl)
      (fun _ _ _ ↦ rfl))
    (fun _ _ ↦ rfl)

end GSet

/-! ### The Disjunctive Monoidal Category `DisjGSet` -/

/-- `GSet` equipped with its canonical disjunctive symmetric monoidal structure
`(GSet, ⊔, 1_⊔)`. -/
@[ext]
structure DisjGSet : Type (u + 1) where of ::
  /-- The underlying object of `GSet`. -/
  toGSet : GSet.{u}

namespace DisjGSet

@[simp]
lemma toGSet_of (X : GSet.{u}) : (of X).toGSet = X :=
  rfl

@[simp]
lemma of_toGSet (X : DisjGSet.{u}) : of X.toGSet = X :=
  rfl

/-- Category structure on `DisjGSet`, with morphisms `X ⟶ Y` given directly by `GSet.Hom
X.toGSet Y.toGSet`. -/
instance instCategory : Category.{u, u + 1} DisjGSet.{u} where
  Hom X Y := GSet.Hom X.toGSet Y.toGSet
  id X := 𝟙 X.toGSet
  comp {X Y Z} f g := CategoryStruct.comp (X := X.toGSet) (Y := Y.toGSet) (Z := Z.toGSet) f g
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

@[simp]
lemma id_backward (X : DisjGSet.{u}) : (𝟙 X : X ⟶ X).backward = id :=
  rfl

@[simp]
lemma id_forward (X : DisjGSet.{u}) : (𝟙 X : X ⟶ X).forward = id :=
  rfl

@[simp]
lemma comp_backward {X Y Z : DisjGSet.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).backward = f.backward ∘ g.backward :=
  rfl

@[simp]
lemma comp_forward {X Y Z : DisjGSet.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).forward = g.forward ∘ f.forward :=
  rfl

/-- Two morphisms in `DisjGSet` are equal if their backward and forward components agree
pointwise. -/
theorem hom_ext {X Y : DisjGSet.{u}} {f g : X ⟶ Y}
    (hb : ∀ q, f.backward q = g.backward q) (hf : ∀ a, f.forward a = g.forward a) :
    f = g :=
  GSet.hom_ext hb hf

/-- Extensionality characterization of equality of morphisms in `DisjGSet`. -/
theorem hom_ext_iff {X Y : DisjGSet.{u}} {f g : X ⟶ Y} :
    f = g ↔ f.backward = g.backward ∧ f.forward = g.forward :=
  GSet.hom_ext_iff

/-- Canonical `MonoidalCategory` instance on `DisjGSet` given by the disjunctive product `⊔` and
unit `1_⊔`. -/
instance instMonoidalCategory : MonoidalCategory.{u} DisjGSet.{u} where
  tensorObj X Y := of (X.toGSet.disjObj Y.toGSet)
  whiskerLeft X {_ _} f := GSet.disjWhiskerLeft X.toGSet f
  whiskerRight {_ _} f Y := GSet.disjWhiskerRight f Y.toGSet
  tensorHom f g := GSet.disjHom f g
  tensorUnit := of GSet.disjUnit
  associator X Y Z :=
    { hom := (GSet.disjAssociator X.toGSet Y.toGSet Z.toGSet).hom
      inv := (GSet.disjAssociator X.toGSet Y.toGSet Z.toGSet).inv
      hom_inv_id := rfl
      inv_hom_id := rfl }
  leftUnitor X :=
    { hom := (GSet.disjLeftUnitor X.toGSet).hom
      inv := (GSet.disjLeftUnitor X.toGSet).inv
      hom_inv_id := rfl
      inv_hom_id := rfl }
  rightUnitor X :=
    { hom := (GSet.disjRightUnitor X.toGSet).hom
      inv := (GSet.disjRightUnitor X.toGSet).inv
      hom_inv_id := rfl
      inv_hom_id := rfl }
  tensorHom_def _ _ := rfl
  id_tensorHom_id _ _ := rfl
  tensorHom_comp_tensorHom _ _ _ _ := rfl
  whiskerLeft_id _ _ := rfl
  id_whiskerRight _ _ := rfl
  associator_naturality _ _ _ := rfl
  leftUnitor_naturality _ := rfl
  rightUnitor_naturality _ := rfl
  pentagon _ _ _ _ := rfl
  triangle _ _ := rfl

/-- Canonical `SymmetricCategory` instance on `DisjGSet`. -/
instance instSymmetricCategory : SymmetricCategory.{u} DisjGSet.{u} where
  braiding X Y :=
    @Iso.mk DisjGSet.{u} _ (X ⊗ Y) (Y ⊗ X)
      (GSet.disjBraiding X.toGSet Y.toGSet).hom
      (GSet.disjBraiding X.toGSet Y.toGSet).inv rfl rfl
  braiding_naturality_right _ {_ _} _ := rfl
  braiding_naturality_left {_ _} _ _ := rfl
  hexagon_forward _ _ _ := rfl
  hexagon_reverse _ _ _ := rfl
  symmetry _ _ := rfl

@[simp]
lemma tensorObj_toGSet (X Y : DisjGSet.{u}) :
    (X ⊗ Y).toGSet = X.toGSet.disjObj Y.toGSet :=
  rfl

@[simp]
lemma tensorUnit_toGSet : (𝟙_ DisjGSet.{u}).toGSet = GSet.disjUnit :=
  rfl

@[simp]
lemma tensorObj_rel (X Y : DisjGSet.{u})
    (q : (X ⊗ Y).toGSet.Question) (a : (X ⊗ Y).toGSet.Answer) :
    (X ⊗ Y).toGSet.rel q a = (X.toGSet.rel (q.1 a.2) a.1 || Y.toGSet.rel (q.2 a.1) a.2) :=
  rfl

@[simp]
lemma tensorUnit_rel (q : (𝟙_ DisjGSet.{u}).toGSet.Question)
    (a : (𝟙_ DisjGSet.{u}).toGSet.Answer) :
    (𝟙_ DisjGSet.{u}).toGSet.rel q a = false :=
  rfl

@[simp]
lemma tensorHom_backward {X₁ Y₁ X₂ Y₂ : DisjGSet.{u}} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂)
    (q : (Y₁ ⊗ Y₂).toGSet.Question) :
    (f ⊗ₘ g).backward q =
      (fun a₂ ↦ f.backward (q.1 (g.forward a₂)), fun a₁ ↦ g.backward (q.2 (f.forward a₁))) :=
  rfl

@[simp]
lemma tensorHom_forward {X₁ Y₁ X₂ Y₂ : DisjGSet.{u}} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂)
    (a : (X₁ ⊗ X₂).toGSet.Answer) :
    (f ⊗ₘ g).forward a = (f.forward a.1, g.forward a.2) :=
  rfl

@[simp]
lemma whiskerLeft_backward (X : DisjGSet.{u}) {Y₁ Y₂ : DisjGSet.{u}} (g : Y₁ ⟶ Y₂)
    (q : (X ⊗ Y₂).toGSet.Question) :
    (X ◁ g).backward q = (fun a₂ ↦ q.1 (g.forward a₂), fun a₁ ↦ g.backward (q.2 a₁)) :=
  rfl

@[simp]
lemma whiskerLeft_forward (X : DisjGSet.{u}) {Y₁ Y₂ : DisjGSet.{u}} (g : Y₁ ⟶ Y₂)
    (a : (X ⊗ Y₁).toGSet.Answer) :
    (X ◁ g).forward a = (a.1, g.forward a.2) :=
  rfl

@[simp]
lemma whiskerRight_backward {X₁ X₂ : DisjGSet.{u}} (f : X₁ ⟶ X₂) (Y : DisjGSet.{u})
    (q : (X₂ ⊗ Y).toGSet.Question) :
    (f ▷ Y).backward q = (fun a₂ ↦ f.backward (q.1 a₂), fun a₁ ↦ q.2 (f.forward a₁)) :=
  rfl

@[simp]
lemma whiskerRight_forward {X₁ X₂ : DisjGSet.{u}} (f : X₁ ⟶ X₂) (Y : DisjGSet.{u})
    (a : (X₁ ⊗ Y).toGSet.Answer) :
    (f ▷ Y).forward a = (f.forward a.1, a.2) :=
  rfl

@[simp]
lemma associator_hom_backward (X Y Z : DisjGSet.{u})
    (q : (X ⊗ (Y ⊗ Z)).toGSet.Question) :
    (α_ X Y Z).hom.backward q =
      (fun a₃ ↦ (fun a₂ ↦ q.1 (a₂, a₃), fun a₁ ↦ (q.2 a₁).1 a₃),
        fun a₁₂ ↦ (q.2 a₁₂.1).2 a₁₂.2) :=
  rfl

@[simp]
lemma associator_hom_forward (X Y Z : DisjGSet.{u})
    (a : ((X ⊗ Y) ⊗ Z).toGSet.Answer) :
    (α_ X Y Z).hom.forward a = (a.1.1, (a.1.2, a.2)) :=
  rfl

@[simp]
lemma associator_inv_backward (X Y Z : DisjGSet.{u})
    (q : ((X ⊗ Y) ⊗ Z).toGSet.Question) :
    (α_ X Y Z).inv.backward q =
      (fun a₂₃ ↦ (q.1 a₂₃.2).1 a₂₃.1,
        fun a₁ ↦ (fun a₃ ↦ (q.1 a₃).2 a₁, fun a₂ ↦ q.2 (a₁, a₂))) :=
  rfl

@[simp]
lemma associator_inv_forward (X Y Z : DisjGSet.{u})
    (a : (X ⊗ (Y ⊗ Z)).toGSet.Answer) :
    (α_ X Y Z).inv.forward a = ((a.1, a.2.1), a.2.2) :=
  rfl

@[simp]
lemma leftUnitor_hom_backward (X : DisjGSet.{u}) (q : X.toGSet.Question) :
    (λ_ X).hom.backward q = (fun _ ↦ PUnit.unit, fun _ ↦ q) :=
  rfl

@[simp]
lemma leftUnitor_hom_forward (X : DisjGSet.{u}) (a : (𝟙_ DisjGSet.{u} ⊗ X).toGSet.Answer) :
    (λ_ X).hom.forward a = a.2 :=
  rfl

@[simp]
lemma leftUnitor_inv_backward (X : DisjGSet.{u})
    (q : (𝟙_ DisjGSet.{u} ⊗ X).toGSet.Question) :
    (λ_ X).inv.backward q = q.2 PUnit.unit :=
  rfl

@[simp]
lemma leftUnitor_inv_forward (X : DisjGSet.{u}) (a : X.toGSet.Answer) :
    (λ_ X).inv.forward a = (PUnit.unit, a) :=
  rfl

@[simp]
lemma rightUnitor_hom_backward (X : DisjGSet.{u}) (q : X.toGSet.Question) :
    (ρ_ X).hom.backward q = (fun _ ↦ q, fun _ ↦ PUnit.unit) :=
  rfl

@[simp]
lemma rightUnitor_hom_forward (X : DisjGSet.{u}) (a : (X ⊗ 𝟙_ DisjGSet.{u}).toGSet.Answer) :
    (ρ_ X).hom.forward a = a.1 :=
  rfl

@[simp]
lemma rightUnitor_inv_backward (X : DisjGSet.{u})
    (q : (X ⊗ 𝟙_ DisjGSet.{u}).toGSet.Question) :
    (ρ_ X).inv.backward q = q.1 PUnit.unit :=
  rfl

@[simp]
lemma rightUnitor_inv_forward (X : DisjGSet.{u}) (a : X.toGSet.Answer) :
    (ρ_ X).inv.forward a = (a, PUnit.unit) :=
  rfl

@[simp]
lemma braiding_hom_backward (X Y : DisjGSet.{u}) (q : (Y ⊗ X).toGSet.Question) :
    (β_ X Y).hom.backward q = (q.2, q.1) :=
  rfl

@[simp]
lemma braiding_hom_forward (X Y : DisjGSet.{u}) (a : (X ⊗ Y).toGSet.Answer) :
    (β_ X Y).hom.forward a = (a.2, a.1) :=
  rfl

@[simp]
lemma braiding_inv_backward (X Y : DisjGSet.{u}) (q : (X ⊗ Y).toGSet.Question) :
    (β_ X Y).inv.backward q = (q.2, q.1) :=
  rfl

@[simp]
lemma braiding_inv_forward (X Y : DisjGSet.{u}) (a : (Y ⊗ X).toGSet.Answer) :
    (β_ X Y).inv.forward a = (a.2, a.1) :=
  rfl

/-! ### Morphisms out of the Disjunctive Unit -/

/-- Canonical bijection `(𝟙_ DisjGSet.{u} ⟶ X) ≃ X.toGSet.Answer`: the unique backward map
`X.toGSet.Question → PUnit` carries no data, and `false ≤ X.toGSet.rel _ _` holds universally. -/
@[expose]
def unitHomEquivAnswer (X : DisjGSet.{u}) :
    (𝟙_ DisjGSet.{u} ⟶ X) ≃ X.toGSet.Answer where
  toFun f := f.forward PUnit.unit
  invFun a :=
    { backward := fun _ ↦ PUnit.unit
      forward := fun _ ↦ a
      rel_le := fun _ _ ↦ Bool.false_le _ }
  left_inv f := by
    apply DisjGSet.hom_ext
    · intro q
      cases f.backward q
      rfl
    · intro a
      cases a
      rfl
  right_inv _ := rfl

@[simp]
lemma unitHomEquivAnswer_apply (X : DisjGSet.{u}) (f : 𝟙_ DisjGSet.{u} ⟶ X) :
    unitHomEquivAnswer X f = f.forward PUnit.unit :=
  rfl

@[simp]
lemma unitHomEquivAnswer_symm_apply_backward (X : DisjGSet.{u}) (a : X.toGSet.Answer)
    (q : X.toGSet.Question) :
    ((unitHomEquivAnswer X).symm a).backward q = PUnit.unit :=
  rfl

@[simp]
lemma unitHomEquivAnswer_symm_apply_forward (X : DisjGSet.{u}) (a : X.toGSet.Answer)
    (u : (𝟙_ DisjGSet.{u}).toGSet.Answer) :
    ((unitHomEquivAnswer X).symm a).forward u = a :=
  rfl

/-! ### Equivalence Between `DisjGSet` and `GSet` -/

/-- The canonical functor `GSet ⥤ DisjGSet`. -/
@[expose, simps]
def ofFunctor : GSet.{u} ⥤ DisjGSet.{u} where
  obj := of
  map f := f

/-- The canonical forgetful functor `DisjGSet ⥤ GSet`. -/
@[expose, simps]
def toGSetFunctor : DisjGSet.{u} ⥤ GSet.{u} where
  obj := toGSet
  map f := f

/-- The canonical equivalence of categories `DisjGSet ≌ GSet`. -/
@[expose, simps]
def equivGSet : DisjGSet.{u} ≌ GSet.{u} where
  functor := toGSetFunctor
  inverse := ofFunctor
  unitIso := Iso.refl _
  counitIso := Iso.refl _

end DisjGSet

end PaperLib.CategoryTheory.Dialectica
