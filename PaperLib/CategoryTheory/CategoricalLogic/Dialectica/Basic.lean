/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.CategoryTheory.Category.Preorder

/-!
# The Dialectica Category `GSet`

This module formalizes Valeria de Paiva's Dialectica category `GSet = GC` for `C = Set`
(de Paiva 1989; Blass 1995), where an object consists of a type of questions `Q`, a type of
answers `A`, and a Boolean correctness relation `κ : Q → A → Bool`. A morphism
`(Q₁, A₁, κ₁) ⟶ (Q₂, A₂, κ₂)` is a problem reduction consisting of a backward map on questions
`Q₂ → Q₁` and a forward map on answers `A₁ → A₂` preserving correctness (`κ₁ (backward q) a ≤ κ₂ q
(forward a)` in `Bool`).

## Main declarations

- `PaperLib.CategoryTheory.Dialectica.GSet`: objects `(Question, Answer, rel)` of `GSet`.
- `PaperLib.CategoryTheory.Dialectica.GSet.Holds` and
  `PaperLib.CategoryTheory.Dialectica.GSet.ofRel`: conversion between `Prop`-valued relations
  and `Bool`-valued relations in `GSet`.
- `PaperLib.CategoryTheory.Dialectica.GSet.Hom` and
  `PaperLib.CategoryTheory.Dialectica.GSet.instCategory`: morphisms and category instance on
  `GSet`.
- `PaperLib.CategoryTheory.Dialectica.GSet.isoMk`,
  `PaperLib.CategoryTheory.Dialectica.GSet.isoQuestionEquiv`, and
  `PaperLib.CategoryTheory.Dialectica.GSet.isoAnswerEquiv`: isomorphisms in `GSet`.
- `PaperLib.CategoryTheory.Dialectica.GSet.Hom.depWitness` and
  `PaperLib.CategoryTheory.Dialectica.GSet.homEquivDep`: equivalence between morphisms in
  `GSet` and pairs of maps equipped with dependent families of morphisms in the thin preorder
  category `Bool`.
- `PaperLib.CategoryTheory.Dialectica.GSet.natLe` and
  `PaperLib.CategoryTheory.Dialectica.GSet.natDoubleReduction`: concrete non-degenerate object
  and reduction in `GSet.{0}`.

## References

- V. de Paiva, *The Dialectica categories*, in *Categories in Computer Science and Logic*,
  Contemp. Math. 92, Amer. Math. Soc., 1989, `doi:10.1090/conm/092/1003194`.
- V. C. V. de Paiva, *A Dialectica-like model of linear logic*, in *Category Theory and
  Computer Science*, LNCS 389, Springer-Verlag, 1989, pp. 341–356,
  `doi:10.1007/BFb0018360`.
- A. Blass, *Questions and answers — a category arising in linear logic, complexity theory,
  and set theory*, 1995, `doi:10.48550/arxiv.math/9309208`.
- F. Borceux, *Handbook of Categorical Algebra: Volume 1, Basic Category Theory*,
  Encyclopedia Math. Appl. 50, Cambridge Univ. Press, 1994, ISBN `0-521-44178-1`,
  `doi:10.1017/cbo9780511525858`.
* Andrea Censi, Emilio Frazzoli, Jonathan Lorand, Gioele Zardini, *Categorification of Negative
  Information using Enrichment*, arXiv:2207.13589 (2022) (source licensed under CC BY 4.0).
-/

public section

universe u

open CategoryTheory

namespace PaperLib.CategoryTheory.Dialectica

/-- An object of Valeria de Paiva's Dialectica category `GSet` (de Paiva 1989; Blass 1995):
a type of questions `Question`, a type of answers `Answer`, and a Boolean correctness relation
`rel : Question → Answer → Bool`. -/
structure GSet : Type (u + 1) where
  /-- The type of questions. -/
  Question : Type u
  /-- The type of answers. -/
  Answer : Type u
  /-- The Boolean correctness relation assigning `true` when an answer solves a question. -/
  rel : Question → Answer → Bool

namespace GSet

/-- The propositional correctness predicate `X.rel q a = true` of an object `X : GSet`. -/
@[expose]
def Holds (X : GSet.{u}) (q : X.Question) (a : X.Answer) : Prop :=
  X.rel q a = true

lemma holds_def (X : GSet.{u}) (q : X.Question) (a : X.Answer) :
    X.Holds q a = (X.rel q a = true) :=
  rfl

@[simp]
lemma holds_iff (X : GSet.{u}) (q : X.Question) (a : X.Answer) :
    X.Holds q a ↔ X.rel q a = true :=
  Iff.rfl

/-- Decidability of `X.Holds q a` inherited from `X.rel q a = true`. -/
instance instDecidableHolds (X : GSet.{u}) (q : X.Question) (a : X.Answer) :
    Decidable (X.Holds q a) :=
  inferInstanceAs (Decidable (X.rel q a = true))

/-- Construct an object of `GSet` from a `Prop`-valued relation `R : Q → A → Prop` using
classical decidability. -/
@[expose]
noncomputable def ofRel (Q A : Type u) (R : Q → A → Prop) : GSet.{u} where
  Question := Q
  Answer := A
  rel q a := @decide (R q a) (Classical.propDecidable (R q a))

@[simp]
lemma ofRel_question (Q A : Type u) (R : Q → A → Prop) :
    (ofRel Q A R).Question = Q :=
  rfl

@[simp]
lemma ofRel_answer (Q A : Type u) (R : Q → A → Prop) :
    (ofRel Q A R).Answer = A :=
  rfl

@[simp]
lemma ofRel_rel_eq_true (Q A : Type u) (R : Q → A → Prop) (q : Q) (a : A) :
    (ofRel Q A R).rel q a = true ↔ R q a :=
  @decide_eq_true_iff (R q a) (Classical.propDecidable (R q a))

@[simp]
lemma ofRel_holds (Q A : Type u) (R : Q → A → Prop) (q : Q) (a : A) :
    (ofRel Q A R).Holds q a ↔ R q a :=
  ofRel_rel_eq_true Q A R q a

/-- A morphism `X ⟶ Y` in `GSet` is a problem reduction consisting of a backward map on questions
`Y.Question → X.Question` and a forward map on answers `X.Answer → Y.Answer` preserving the
Boolean correctness relation (`false ≤ true`). -/
@[ext]
structure Hom (X Y : GSet.{u}) : Type u where
  /-- The backward map transforming questions of `Y` into questions of `X`. -/
  backward : Y.Question → X.Question
  /-- The forward map transforming answers of `X` into answers of `Y`. -/
  forward : X.Answer → Y.Answer
  /-- Correctness monotonicity: a correct answer in `X` maps to a correct answer in `Y`. -/
  rel_le : ∀ (q : Y.Question) (a : X.Answer), X.rel (backward q) a ≤ Y.rel q (forward a)

namespace Hom

/-- Construct a morphism in `GSet` from an implication between `rel ... = true` statements. -/
def mkOfImp {X Y : GSet.{u}} (backward : Y.Question → X.Question)
    (forward : X.Answer → Y.Answer)
    (h : ∀ (q : Y.Question) (a : X.Answer),
      X.rel (backward q) a = true → Y.rel q (forward a) = true) : Hom X Y where
  backward := backward
  forward := forward
  rel_le q a := Bool.le_iff_imp.2 (h q a)

@[simp]
lemma mkOfImp_backward {X Y : GSet.{u}} (backward : Y.Question → X.Question)
    (forward : X.Answer → Y.Answer)
    (h : ∀ (q : Y.Question) (a : X.Answer),
      X.rel (backward q) a = true → Y.rel q (forward a) = true) :
    (mkOfImp backward forward h).backward = backward := by
  rfl

@[simp]
lemma mkOfImp_forward {X Y : GSet.{u}} (backward : Y.Question → X.Question)
    (forward : X.Answer → Y.Answer)
    (h : ∀ (q : Y.Question) (a : X.Answer),
      X.rel (backward q) a = true → Y.rel q (forward a) = true) :
    (mkOfImp backward forward h).forward = forward := by
  rfl

/-- Correctness preservation of a `GSet` morphism in implication form. -/
lemma rel_imp {X Y : GSet.{u}} (f : Hom X Y) (q : Y.Question) (a : X.Answer)
    (h : X.rel (f.backward q) a = true) : Y.rel q (f.forward a) = true :=
  Bool.le_iff_imp.1 (f.rel_le q a) h

/-- Correctness preservation of a `GSet` morphism expressed via `GSet.Holds`. -/
lemma holds_map {X Y : GSet.{u}} (f : Hom X Y) (q : Y.Question) (a : X.Answer)
    (h : X.Holds (f.backward q) a) : Y.Holds q (f.forward a) :=
  f.rel_imp q a h

end Hom

/-- The category structure on `GSet`, with componentwise identities and composition
(contravariant on questions, covariant on answers). -/
instance instCategory : Category.{u, u + 1} GSet.{u} where
  Hom := Hom
  id _ :=
    { backward := id
      forward := id
      rel_le := fun _ _ ↦ le_rfl }
  comp f g :=
    { backward := f.backward ∘ g.backward
      forward := g.forward ∘ f.forward
      rel_le := fun q a ↦ (f.rel_le (g.backward q) a).trans (g.rel_le q (f.forward a)) }
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

@[simp]
lemma id_backward (X : GSet.{u}) : (𝟙 X : X ⟶ X).backward = id :=
  rfl

@[simp]
lemma id_forward (X : GSet.{u}) : (𝟙 X : X ⟶ X).forward = id :=
  rfl

@[simp]
lemma comp_backward {X Y Z : GSet.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).backward = f.backward ∘ g.backward :=
  rfl

@[simp]
lemma comp_forward {X Y Z : GSet.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).forward = g.forward ∘ f.forward :=
  rfl

/-- Two morphisms in `GSet` are equal if their backward and forward components agree pointwise. -/
theorem hom_ext {X Y : GSet.{u}} {f g : X ⟶ Y}
    (hb : ∀ q, f.backward q = g.backward q) (hf : ∀ a, f.forward a = g.forward a) :
    f = g :=
  Hom.ext (funext hb) (funext hf)

/-- Extensionality characterization of equality of morphisms in `GSet`. -/
theorem hom_ext_iff {X Y : GSet.{u}} {f g : X ⟶ Y} :
    f = g ↔ f.backward = g.backward ∧ f.forward = g.forward :=
  Hom.ext_iff

/-- Construct an isomorphism `X ≅ Y` in `GSet` from bijections on questions and answers
preserving the Boolean correctness relation. -/
def isoMk {X Y : GSet.{u}} (eQ : X.Question ≃ Y.Question) (eA : X.Answer ≃ Y.Answer)
    (hrel : ∀ (q : Y.Question) (a : X.Answer), X.rel (eQ.symm q) a = Y.rel q (eA a)) :
    X ≅ Y where
  hom :=
    { backward := eQ.symm
      forward := eA
      rel_le := fun q a ↦ (hrel q a).le }
  inv :=
    { backward := eQ
      forward := eA.symm
      rel_le := fun q a ↦ by
        have h := hrel (eQ q) (eA.symm a)
        simp only [Equiv.symm_apply_apply, Equiv.apply_symm_apply] at h
        exact h.symm.le }
  hom_inv_id := hom_ext (fun q ↦ eQ.symm_apply_apply q) (fun a ↦ eA.symm_apply_apply a)
  inv_hom_id := hom_ext (fun q ↦ eQ.apply_symm_apply q) (fun a ↦ eA.apply_symm_apply a)

@[simp]
lemma isoMk_hom_backward {X Y : GSet.{u}} (eQ : X.Question ≃ Y.Question)
    (eA : X.Answer ≃ Y.Answer)
    (hrel : ∀ (q : Y.Question) (a : X.Answer), X.rel (eQ.symm q) a = Y.rel q (eA a)) :
    (isoMk eQ eA hrel).hom.backward = eQ.symm := by
  rfl

@[simp]
lemma isoMk_hom_forward {X Y : GSet.{u}} (eQ : X.Question ≃ Y.Question)
    (eA : X.Answer ≃ Y.Answer)
    (hrel : ∀ (q : Y.Question) (a : X.Answer), X.rel (eQ.symm q) a = Y.rel q (eA a)) :
    (isoMk eQ eA hrel).hom.forward = eA := by
  rfl

@[simp]
lemma isoMk_inv_backward {X Y : GSet.{u}} (eQ : X.Question ≃ Y.Question)
    (eA : X.Answer ≃ Y.Answer)
    (hrel : ∀ (q : Y.Question) (a : X.Answer), X.rel (eQ.symm q) a = Y.rel q (eA a)) :
    (isoMk eQ eA hrel).inv.backward = eQ := by
  rfl

@[simp]
lemma isoMk_inv_forward {X Y : GSet.{u}} (eQ : X.Question ≃ Y.Question)
    (eA : X.Answer ≃ Y.Answer)
    (hrel : ∀ (q : Y.Question) (a : X.Answer), X.rel (eQ.symm q) a = Y.rel q (eA a)) :
    (isoMk eQ eA hrel).inv.forward = eA.symm := by
  rfl

/-- An isomorphism `X ≅ Y` in `GSet` induces a bijection `X.Question ≃ Y.Question`. -/
def isoQuestionEquiv {X Y : GSet.{u}} (e : X ≅ Y) : X.Question ≃ Y.Question where
  toFun := e.inv.backward
  invFun := e.hom.backward
  left_inv q := congrFun (congrArg Hom.backward e.hom_inv_id) q
  right_inv q := congrFun (congrArg Hom.backward e.inv_hom_id) q

@[simp]
lemma isoQuestionEquiv_apply {X Y : GSet.{u}} (e : X ≅ Y) (q : X.Question) :
    isoQuestionEquiv e q = e.inv.backward q := by
  rfl

@[simp]
lemma isoQuestionEquiv_symm_apply {X Y : GSet.{u}} (e : X ≅ Y) (q : Y.Question) :
    (isoQuestionEquiv e).symm q = e.hom.backward q := by
  rfl

/-- An isomorphism `X ≅ Y` in `GSet` induces a bijection `X.Answer ≃ Y.Answer`. -/
def isoAnswerEquiv {X Y : GSet.{u}} (e : X ≅ Y) : X.Answer ≃ Y.Answer where
  toFun := e.hom.forward
  invFun := e.inv.forward
  left_inv a := congrFun (congrArg Hom.forward e.hom_inv_id) a
  right_inv a := congrFun (congrArg Hom.forward e.inv_hom_id) a

@[simp]
lemma isoAnswerEquiv_apply {X Y : GSet.{u}} (e : X ≅ Y) (a : X.Answer) :
    isoAnswerEquiv e a = e.hom.forward a := by
  rfl

@[simp]
lemma isoAnswerEquiv_symm_apply {X Y : GSet.{u}} (e : X ≅ Y) (a : Y.Answer) :
    (isoAnswerEquiv e).symm a = e.inv.forward a := by
  rfl

/-- An isomorphism in `GSet` preserves the Boolean correctness relation strictly. -/
theorem iso_rel_eq {X Y : GSet.{u}} (e : X ≅ Y) (q : Y.Question) (a : X.Answer) :
    X.rel (e.hom.backward q) a = Y.rel q (e.hom.forward a) := by
  apply le_antisymm (e.hom.rel_le q a)
  have h := e.inv.rel_le (e.hom.backward q) (e.hom.forward a)
  have hq : e.inv.backward (e.hom.backward q) = q :=
    congrFun (congrArg Hom.backward e.inv_hom_id) q
  have ha : e.inv.forward (e.hom.forward a) = a :=
    congrFun (congrArg Hom.forward e.hom_inv_id) a
  rw [hq, ha] at h
  exact h

/-- View the monotonicity condition of a `GSet` morphism as a dependent family of morphisms in the
thin preorder category `Bool`. -/
def Hom.depWitness {X Y : GSet.{u}} (f : X ⟶ Y) (q : Y.Question) (a : X.Answer) :
    (X.rel (f.backward q) a : Bool) ⟶ Y.rel q (f.forward a) :=
  homOfLE (f.rel_le q a)

/-- Equivalence between morphisms `X ⟶ Y` in `GSet` and pairs of maps
`(backward, forward)` equipped with a dependent family of witnessing morphisms in the thin
preorder category `Bool`. -/
def homEquivDep (X Y : GSet.{u}) :
    (X ⟶ Y) ≃
      Σ p : (Y.Question → X.Question) × (X.Answer → Y.Answer),
        (q : Y.Question) → (a : X.Answer) → (X.rel (p.1 q) a : Bool) ⟶ Y.rel q (p.2 a) where
  toFun f := ⟨(f.backward, f.forward), f.depWitness⟩
  invFun d :=
    { backward := d.1.1
      forward := d.1.2
      rel_le := fun q a ↦ leOfHom (d.2 q a) }
  left_inv _ := rfl
  right_inv d := by
    rcases d with ⟨⟨b, f⟩, w⟩
    refine Sigma.ext rfl (heq_of_eq ?_)
    funext q a
    exact Subsingleton.elim _ _

@[simp]
lemma homEquivDep_apply_fst (X Y : GSet.{u}) (f : X ⟶ Y) :
    (homEquivDep X Y f).1 = (f.backward, f.forward) := by
  rfl

@[simp]
lemma homEquivDep_symm_apply_backward (X Y : GSet.{u})
    (d : Σ p : (Y.Question → X.Question) × (X.Answer → Y.Answer),
      (q : Y.Question) → (a : X.Answer) → (X.rel (p.1 q) a : Bool) ⟶ Y.rel q (p.2 a)) :
    ((homEquivDep X Y).symm d).backward = d.1.1 := by
  rfl

@[simp]
lemma homEquivDep_symm_apply_forward (X Y : GSet.{u})
    (d : Σ p : (Y.Question → X.Question) × (X.Answer → Y.Answer),
      (q : Y.Question) → (a : X.Answer) → (X.rel (p.1 q) a : Bool) ⟶ Y.rel q (p.2 a)) :
    ((homEquivDep X Y).symm d).forward = d.1.2 := by
  rfl

/-! ### Concrete Non-Degenerate Witness -/

/-- The problem of finding a natural number at least as large as a given question `q : ℕ`. -/
@[expose]
def natLe : GSet.{0} where
  Question := ℕ
  Answer := ℕ
  rel q a := decide (q ≤ a)

@[simp]
lemma natLe_holds_iff (q a : ℕ) : natLe.Holds q a ↔ q ≤ a :=
  decide_eq_true_iff

/-- A non-identity self-reduction on `natLe` doubling every answer. -/
def natDoubleReduction : natLe ⟶ natLe :=
  Hom.mkOfImp id (fun a : ℕ ↦ 2 * a) fun (q a : ℕ) h ↦ by
    simp only [natLe, id_eq, decide_eq_true_eq] at h ⊢
    omega

/-- Positive benchmark check on `natLe`: `5` is a valid answer to `2`. -/
theorem natLe_holds_two_five : natLe.Holds (2 : ℕ) (5 : ℕ) := by
  rw [natLe_holds_iff]
  omega

/-- Negative benchmark check on `natLe`: `2` is not a valid answer to `5`. -/
theorem not_natLe_holds_five_two : ¬ natLe.Holds (5 : ℕ) (2 : ℕ) := by
  rw [natLe_holds_iff]
  omega

end GSet

end PaperLib.CategoryTheory.Dialectica
