module

public import PaperLib.CategoryTheory.HigherDimensional.TwoMonad.Basic
public import Mathlib.CategoryTheory.Category.Cat

import Mathlib.Algebra.Group.Int.Defs
import Mathlib.CategoryTheory.CodiscreteCategory
import Mathlib.CategoryTheory.SingleObj

/-!
# Pseudo-Algebras, Lax Morphisms, and Algebra 2-Cells for Strict 2-Monads

Building on `PaperLib.CategoryTheory.HigherDimensional.TwoMonad.Basic`, this module develops
pseudo-algebras (`CategoryTheory.TwoMonad.PseudoAlgebra`) for a strict $2$-monad `T` on a strict
bicategory `B`, promotion from strict algebras (`CategoryTheory.TwoMonad.PseudoAlgebra.ofStrict`),
lax morphisms (`CategoryTheory.TwoMonad.LaxHom`), and algebra $2$-cells
(`CategoryTheory.TwoMonad.LaxHom.Hom₂`). It establishes that `T.PseudoAlgebra`, lax morphisms,
and algebra $2$-cells form a strict bicategory equipped with a strict forgetful pseudofunctor to
`B`, and classifies pseudo-algebras for the identity $2$-monad `TwoMonad.id B` together with
concrete `Cat.{0, 0}` separation witnesses.

## Main declarations

* `CategoryTheory.TwoMonad.PseudoAlgebra`, `CategoryTheory.TwoMonad.PseudoAlgebra.ofStrict`:
  pseudo-algebras over a strict $2$-monad and promotion from strict algebras.
* `CategoryTheory.TwoMonad.LaxHom`, `CategoryTheory.TwoMonad.LaxHom.Hom₂`,
  `CategoryTheory.TwoMonad.LaxHom.instCategory`, `CategoryTheory.TwoMonad.LaxHom.eqToHom_cell₂`,
  `CategoryTheory.TwoMonad.LaxHom.whiskerLeft`, `CategoryTheory.TwoMonad.LaxHom.whiskerRight`,
  `CategoryTheory.TwoMonad.LaxHom.hcomp`: lax morphisms, $2$-cells, and strict $1$-composition.
* `CategoryTheory.TwoMonad.PseudoAlgebra.instBicategory`,
  `CategoryTheory.TwoMonad.PseudoAlgebra.instStrictBicategory`,
  `CategoryTheory.TwoMonad.PseudoAlgebra.forget`: strict bicategory structure on pseudo-algebras
  and the strict forgetful pseudofunctor.
* `CategoryTheory.TwoMonad.PseudoAlgebra.idUnitIsoAct`,
  `CategoryTheory.TwoMonad.PseudoAlgebra.id_isIso_act_of_strict`,
  `CategoryTheory.TwoMonad.codiscreteConstPseudoAlgebra`,
  `CategoryTheory.TwoMonad.codiscreteSwapPseudoAlgebra`,
  `CategoryTheory.TwoMonad.singleObjIntPseudoAlgebra`,
  `CategoryTheory.TwoMonad.singleObjIntZeroPseudoAlgebra`,
  `CategoryTheory.TwoMonad.singleObjIntNonIdLaxHom`,
  `CategoryTheory.TwoMonad.singleObjIntNonIdHom₂`: identity $2$-monad classification and
  `Cat.{0, 0}` separation witnesses.

## References

* Joaquim Reizi Higuchi, *The Strict 2-Category Structure of Distorted Monoidal Categories*,
  arXiv:2511.17544 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace CategoryTheory

open Bicategory

universe w₁ v₁ u₁

namespace TwoMonad

/-! ### Private Strict Bicategory Helpers -/

section StrictHelpers

private theorem heq_eqToHom_left {C : Type u₁} [Category.{v₁} C] {a b c d e : C}
    {f : b ⟶ c} {g : d ⟶ e} (p : a = b) (h : HEq f g) : HEq (eqToHom p ≫ f) g :=
  (eqToHom_comp_heq f p).trans h

private theorem heq_eqToHom_right {C : Type u₁} [Category.{v₁} C] {a b c d e : C}
    {f : a ⟶ b} {g : d ⟶ e} (p : b = c) (h : HEq f g) : HEq (f ≫ eqToHom p) g :=
  (comp_eqToHom_heq f p).trans h

private theorem heq_eqToHom_left_target {C : Type u₁} [Category.{v₁} C] {a b c d e : C}
    {f : a ⟶ b} {g : d ⟶ e} (p : c = d) (h : HEq f g) : HEq f (eqToHom p ≫ g) :=
  h.trans (eqToHom_comp_heq g p).symm

private theorem heq_eqToHom_right_target {C : Type u₁} [Category.{v₁} C] {a b c d e : C}
    {f : a ⟶ b} {g : c ⟶ d} (p : d = e) (h : HEq f g) : HEq f (g ≫ eqToHom p) :=
  h.trans (comp_eqToHom_heq g p).symm

private theorem heq_eqToHom_id {C : Type u₁} [Category.{v₁} C] {a b c : C}
    (p : a = b) (hc : a = c) : HEq (eqToHom p) (𝟙 c) := by subst p hc; rfl

private theorem heq_comp_eqToHom_comp {C : Type u₁} [Category.{v₁} C] {a b c d : C}
    {f : a ⟶ b} (p : b = c) {g : c ⟶ d} {a' b' c' : C} {f' : a' ⟶ b'} {g' : b' ⟶ c'}
    (ha : a = a') (hb : b = b') (hd : d = c') (hf : HEq f f') (hg : HEq g g') :
    HEq (f ≫ eqToHom p ≫ g) (f' ≫ g') := by
  subst p ha hb hd; rw [eqToHom_refl, Category.id_comp, eq_of_heq hf, eq_of_heq hg]

private theorem heq_comp_eqToHom_both {C : Type u₁} [Category.{v₁} C] {a b c d : C}
    {f : a ⟶ b} (p : b = c) {g : c ⟶ d} {a' b' c' d' : C} {f' : a' ⟶ b'} (q : b' = c')
    {g' : c' ⟶ d'} (ha : a = a') (hb : b = b') (hd : d = d')
    (hf : HEq f f') (hg : HEq g g') : HEq (f ≫ eqToHom p ≫ g) (f' ≫ eqToHom q ≫ g') := by
  subst p q ha hb hd; simp [eq_of_heq hf, eq_of_heq hg]

private theorem heq_comp_eqToHom_id_left {C : Type u₁} [Category.{v₁} C] {a b c d : C}
    {f : a ⟶ b} (p : b = c) {g : c ⟶ d} {x y : C} {g' : x ⟶ y} (hab : a = b) (hx : a = x)
    (hd : d = y) (hf : HEq f (𝟙 a)) (hg : HEq g g') : HEq (f ≫ eqToHom p ≫ g) g' := by
  subst p hab hx hd; simp [eq_of_heq hf, eq_of_heq hg]

private theorem heq_comp_eqToHom_id_right {C : Type u₁} [Category.{v₁} C] {a b c d : C}
    {f : a ⟶ b} (p : b = c) {g : c ⟶ d} {x y : C} {f' : x ⟶ y} (ha : a = x) (hb : b = y)
    (hcd : c = d) (hf : HEq f f') (hg : HEq g (𝟙 c)) : HEq (f ≫ eqToHom p ≫ g) f' := by
  subst p ha hb hcd; simp [eq_of_heq hg, eq_of_heq hf]

private theorem heq_comp_eqToHom_ids {C : Type u₁} [Category.{v₁} C] {a b c d x : C}
    {f : a ⟶ b} (p : b = c) {g : c ⟶ d} (hx : a = x) (hab : a = b) (hcd : c = d)
    (hf : HEq f (𝟙 a)) (hg : HEq g (𝟙 c)) : HEq (f ≫ eqToHom p ≫ g) (𝟙 x) := by
  subst hx hab p hcd; simp [eq_of_heq hf, eq_of_heq hg]

variable {B : Type u₁} [Bicategory.{w₁, v₁} B]

private theorem heq_whiskerLeft {a b c : B} {f₁ f₂ : a ⟶ b} (hf : f₁ = f₂)
    {g₁ g₂ g₁' g₂' : b ⟶ c} {η : g₁ ⟶ g₂} {θ : g₁' ⟶ g₂'}
    (hg₁ : g₁ = g₁') (hg₂ : g₂ = g₂') (h : HEq η θ) : HEq (f₁ ◁ η) (f₂ ◁ θ) := by
  subst hf hg₁ hg₂; cases h; rfl

private theorem heq_whiskerRight {a b c : B} {f₁ f₂ f₁' f₂' : a ⟶ b}
    {η : f₁ ⟶ f₂} {θ : f₁' ⟶ f₂'} (hf₁ : f₁ = f₁') (hf₂ : f₂ = f₂') (h : HEq η θ)
    {g₁ g₂ : b ⟶ c} (hg : g₁ = g₂) : HEq (η ▷ g₁) (θ ▷ g₂) := by
  subst hf₁ hf₂ hg; cases h; rfl

private theorem heq_whiskerLeft_eqToHom {a b c : B} (f : a ⟶ b) {g h : b ⟶ c}
    (p : g = h) : HEq (f ◁ eqToHom p) (𝟙 (f ≫ g)) := by
  subst p; rw [eqToHom_refl, Bicategory.whiskerLeft_id]

private lemma heq_whiskerLeft_comp3 {a b c : B} (f : a ⟶ b)
    {g₁ g₂ g₃ g₄ g₁' g₄' : b ⟶ c} {α : g₁ ⟶ g₂} {p : g₂ = g₃} {β : g₃ ⟶ g₄}
    {θ : g₁' ⟶ g₄'} (hg₁ : g₁ = g₁') (hg₄ : g₄ = g₄') (h : HEq (α ≫ eqToHom p ≫ β) θ) :
    HEq ((f ◁ α) ≫ eqToHom (congrArg (f ≫ ·) p) ≫ (f ◁ β)) (f ◁ θ) := by
  have heq1 : f ◁ (α ≫ eqToHom p ≫ β) = (f ◁ α) ≫ eqToHom (congrArg (f ≫ ·) p) ≫ (f ◁ β) := by
    simp only [Bicategory.whiskerLeft_comp, whiskerLeft_eqToHom]
  exact (heq_of_eq heq1.symm).trans (heq_whiskerLeft rfl hg₁ hg₄ h)

private lemma heq_whiskerRight_comp3 {a b c : B} {f₁ f₂ f₃ f₄ f₁' f₄' : a ⟶ b}
    {α : f₁ ⟶ f₂} {p : f₂ = f₃} {β : f₃ ⟶ f₄} {θ : f₁' ⟶ f₄'}
    (hf₁ : f₁ = f₁') (hf₄ : f₄ = f₄') (h : HEq (α ≫ eqToHom p ≫ β) θ) (g : b ⟶ c) :
    HEq ((α ▷ g) ≫ eqToHom (congrArg (· ≫ g) p) ≫ (β ▷ g)) (θ ▷ g) := by
  have heq1 : (α ≫ eqToHom p ≫ β) ▷ g = (α ▷ g) ≫ eqToHom (congrArg (· ≫ g) p) ≫ (β ▷ g) := by
    simp only [Bicategory.comp_whiskerRight, eqToHom_whiskerRight]
  exact (heq_of_eq heq1.symm).trans (heq_whiskerRight hf₁ hf₄ h rfl)

private lemma heq_whiskerLeft_comp3_comp5 {a b c : B} (f : a ⟶ b)
    {g₁ g₂ g₃ g₄ h₁ h₂ h₃ h₄ h₅ h₆ : b ⟶ c} {α : g₁ ⟶ g₂} {p : g₂ = g₃} {β : g₃ ⟶ g₄}
    {γ₁ : h₁ ⟶ h₂} {q₁ : h₂ = h₃} {γ₂ : h₃ ⟶ h₄} {q₂ : h₄ = h₅} {γ₃ : h₅ ⟶ h₆}
    (hg₁ : g₁ = h₁) (hg₄ : g₄ = h₆)
    (h : HEq (α ≫ eqToHom p ≫ β) (γ₁ ≫ eqToHom q₁ ≫ γ₂ ≫ eqToHom q₂ ≫ γ₃)) :
    HEq ((f ◁ α) ≫ eqToHom (congrArg (f ≫ ·) p) ≫ (f ◁ β))
      ((f ◁ γ₁) ≫ eqToHom (congrArg (f ≫ ·) q₁) ≫ (f ◁ γ₂) ≫
        eqToHom (congrArg (f ≫ ·) q₂) ≫ (f ◁ γ₃)) := by
  have heqL : f ◁ (α ≫ eqToHom p ≫ β) = (f ◁ α) ≫ eqToHom (congrArg (f ≫ ·) p) ≫ (f ◁ β) := by
    simp only [Bicategory.whiskerLeft_comp, whiskerLeft_eqToHom]
  have heqR : f ◁ (γ₁ ≫ eqToHom q₁ ≫ γ₂ ≫ eqToHom q₂ ≫ γ₃) = (f ◁ γ₁) ≫
      eqToHom (congrArg (f ≫ ·) q₁) ≫ (f ◁ γ₂) ≫ eqToHom (congrArg (f ≫ ·) q₂) ≫ (f ◁ γ₃) := by
    simp only [Bicategory.whiskerLeft_comp, whiskerLeft_eqToHom]
  exact (heq_of_eq heqL.symm).trans ((heq_whiskerLeft rfl hg₁ hg₄ h).trans (heq_of_eq heqR))

private lemma heq_whiskerRight_comp3_comp5 {a b c : B} {g₁ g₂ g₃ g₄ h₁ h₂ h₃ h₄ h₅ h₆ : a ⟶ b}
    {α : g₁ ⟶ g₂} {p : g₂ = g₃} {β : g₃ ⟶ g₄}
    {γ₁ : h₁ ⟶ h₂} {q₁ : h₂ = h₃} {γ₂ : h₃ ⟶ h₄} {q₂ : h₄ = h₅} {γ₃ : h₅ ⟶ h₆}
    (hg₁ : g₁ = h₁) (hg₄ : g₄ = h₆)
    (h : HEq (α ≫ eqToHom p ≫ β) (γ₁ ≫ eqToHom q₁ ≫ γ₂ ≫ eqToHom q₂ ≫ γ₃)) (k : b ⟶ c) :
    HEq ((α ▷ k) ≫ eqToHom (congrArg (· ≫ k) p) ≫ (β ▷ k))
      ((γ₁ ▷ k) ≫ eqToHom (congrArg (· ≫ k) q₁) ≫ (γ₂ ▷ k) ≫
        eqToHom (congrArg (· ≫ k) q₂) ≫ (γ₃ ▷ k)) := by
  have heqL : (α ≫ eqToHom p ≫ β) ▷ k = (α ▷ k) ≫ eqToHom (congrArg (· ≫ k) p) ≫ (β ▷ k) := by
    simp only [Bicategory.comp_whiskerRight, eqToHom_whiskerRight]
  have heqR : (γ₁ ≫ eqToHom q₁ ≫ γ₂ ≫ eqToHom q₂ ≫ γ₃) ▷ k = (γ₁ ▷ k) ≫
      eqToHom (congrArg (· ≫ k) q₁) ≫ (γ₂ ▷ k) ≫ eqToHom (congrArg (· ≫ k) q₂) ≫ (γ₃ ▷ k) := by
    simp only [Bicategory.comp_whiskerRight, eqToHom_whiskerRight]
  exact (heq_of_eq heqL.symm).trans ((heq_whiskerRight hg₁ hg₄ h rfl).trans (heq_of_eq heqR))

private lemma assoc_3_2 {C : Type u₁} [Category.{v₁} C] {x₁ x₂ x₃ x₄ x₅ : C}
    (a : x₁ ⟶ x₂) (b : x₂ ⟶ x₃) (c : x₃ ⟶ x₄) (d : x₄ ⟶ x₅) :
    a ≫ b ≫ c ≫ d = (a ≫ b ≫ c) ≫ d := by simp only [Category.assoc]

private lemma assoc_mul_1 {C : Type u₁} [Category.{v₁} C] {x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ : C}
    (a₁ : x₁ ⟶ x₂) (a₂ : x₂ ⟶ x₃) (a₃ : x₃ ⟶ x₄) (a₄ : x₄ ⟶ x₅) (a₅ : x₅ ⟶ x₆) (a₆ : x₆ ⟶ x₇)
    (a₇ : x₇ ⟶ x₈) :
    (a₁ ≫ a₂ ≫ a₃ ≫ a₄ ≫ a₅) ≫ a₆ ≫ a₇ = a₁ ≫ a₂ ≫ a₃ ≫ (a₄ ≫ a₅ ≫ a₆ ≫ a₇) := by
  simp only [Category.assoc]

private lemma assoc_mul_2 {C : Type u₁} [Category.{v₁} C] {x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ x₉ x₁₀ : C}
    (a₁ : x₁ ⟶ x₂) (a₂ : x₂ ⟶ x₃) (a₃ : x₃ ⟶ x₄) (a₄ : x₄ ⟶ x₅) (a₅ : x₅ ⟶ x₆) (a₆ : x₆ ⟶ x₇)
    (a₇ : x₇ ⟶ x₈) (a₈ : x₈ ⟶ x₉) (a₉ : x₉ ⟶ x₁₀) :
    a₁ ≫ a₂ ≫ a₃ ≫ a₄ ≫ (a₅ ≫ a₆ ≫ a₇ ≫ a₈ ≫ a₉) =
      a₁ ≫ a₂ ≫ ((a₃ ≫ a₄ ≫ a₅) ≫ a₆ ≫ a₇ ≫ a₈ ≫ a₉) := by simp only [Category.assoc]

private lemma assoc_mul_bullet2 {C : Type u₁} [Category.{v₁} C]
    {x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ x₉ x₁₀ : C} (a₁ : x₁ ⟶ x₂) (a₂ : x₂ ⟶ x₃) (a₃ : x₃ ⟶ x₄)
    (a₄ : x₄ ⟶ x₅) (a₅ : x₅ ⟶ x₆) (a₆ : x₆ ⟶ x₇) (a₇ : x₇ ⟶ x₈) (a₈ : x₈ ⟶ x₉)
    (a₉ : x₉ ⟶ x₁₀) :
    (a₁ ≫ a₂ ≫ a₃) ≫ a₄ ≫ (a₅ ≫ a₆ ≫ a₇) ≫ a₈ ≫ a₉ =
      a₁ ≫ a₂ ≫ (a₃ ≫ a₄ ≫ a₅) ≫ a₆ ≫ a₇ ≫ a₈ ≫ a₉ := by simp only [Category.assoc]

private lemma heq_comp3_tail {C : Type u₁} [Category.{v₁} C] {x₁ x₂ x₃ x₄ x₅ x₅' : C}
    {a₁ : x₁ ⟶ x₂} {a₂ : x₂ ⟶ x₃} {a₃ : x₃ ⟶ x₄} {c : x₄ ⟶ x₅} {c' : x₄ ⟶ x₅'}
    (h5 : x₅ = x₅') (hc : HEq c c') : HEq (a₁ ≫ a₂ ≫ a₃ ≫ c) (a₁ ≫ a₂ ≫ a₃ ≫ c') := by
  subst h5; rw [eq_of_heq hc]

private lemma heq_comp5_tail {C : Type u₁} [Category.{v₁} C] {x₁ x₂ x₃ x₄ x₅ x₆ x₅' x₆' : C}
    {a₁ : x₁ ⟶ x₂} {a₂ : x₂ ⟶ x₃} {a₃ : x₃ ⟶ x₄} (p : x₄ = x₅) {a₅ : x₅ ⟶ x₆}
    (q : x₄ = x₅') {a₅' : x₅' ⟶ x₆'} (h6 : x₆ = x₆') (ha : HEq a₅ a₅') :
    HEq (a₁ ≫ a₂ ≫ a₃ ≫ eqToHom p ≫ a₅) (a₁ ≫ a₂ ≫ a₃ ≫ eqToHom q ≫ a₅') := by
  subst p q h6; rw [eq_of_heq ha]

variable [Bicategory.Strict B]

private lemma assoc4 {x₁ x₂ x₃ x₄ x₅ : B} (a : x₁ ⟶ x₂) (b : x₂ ⟶ x₃) (c : x₃ ⟶ x₄)
    (d : x₄ ⟶ x₅) : (a ≫ b ≫ c) ≫ d = a ≫ b ≫ c ≫ d :=
  (Bicategory.Strict.assoc a (b ≫ c) d).trans (congrArg (a ≫ ·) (Bicategory.Strict.assoc b c d))

private theorem heq_id_whiskerLeft {a b : B} {f g : a ⟶ b} (η : f ⟶ g) : HEq (𝟙 a ◁ η) η := by
  simp [Bicategory.Strict.leftUnitor_eqToIso]

private theorem heq_whiskerRight_id {a b : B} {f g : a ⟶ b} (η : f ⟶ g) : HEq (η ▷ 𝟙 b) η := by
  simp [Bicategory.Strict.rightUnitor_eqToIso]

private theorem heq_comp_whiskerLeft {a b c d : B} (f : a ⟶ b) (g : b ⟶ c)
    {h h' : c ⟶ d} (η : h ⟶ h') : HEq ((f ≫ g) ◁ η) (f ◁ (g ◁ η)) := by
  simp [Bicategory.Strict.associator_eqToIso]

private theorem heq_whiskerRight_comp {a b c d : B} {f f' : a ⟶ b} (η : f ⟶ f')
    (g : b ⟶ c) (h : c ⟶ d) : HEq (η ▷ (g ≫ h)) ((η ▷ g) ▷ h) := by
  simp [Bicategory.Strict.associator_eqToIso]

private theorem heq_whisker_assoc {a b c d : B} (f : a ⟶ b) {g g' : b ⟶ c} (η : g ⟶ g')
    (h : c ⟶ d) : HEq ((f ◁ η) ▷ h) (f ◁ (η ▷ h)) := by
  simp [Bicategory.Strict.associator_eqToIso]

private theorem heq_map₂_whiskerLeft (T : TwoMonad B) {X Y Z : B} (f : X ⟶ Y)
    {g h : Y ⟶ Z} (η : g ⟶ h) : HEq (T.map₂ (f ◁ η)) (T.map f ◁ T.map₂ η) := by
  rw [T.map₂_whiskerLeft]; exact heq_eqToHom_left _ (heq_eqToHom_right _ HEq.rfl)

private theorem heq_map₂_whiskerRight (T : TwoMonad B) {X Y Z : B} {f g : X ⟶ Y}
    (η : f ⟶ g) (h : Y ⟶ Z) : HEq (T.map₂ (η ▷ h)) (T.map₂ η ▷ T.map h) := by
  rw [T.map₂_whiskerRight]; exact heq_eqToHom_left _ (heq_eqToHom_right _ HEq.rfl)

private theorem heq_map₂_eqToHom_whiskerRight (T : TwoMonad B) {X Y Z : B} {f g : X ⟶ Y}
    (p : f = g) (k : T.obj Y ⟶ Z) : HEq (T.map₂ (eqToHom p) ▷ k) (𝟙 (T.map f ≫ k)) := by
  subst p; change HEq (T.map₂ (𝟙 f) ▷ k) (𝟙 (T.map f ≫ k))
  rw [T.map₂_id, Bicategory.id_whiskerRight]

end StrictHelpers

/-! ### Pseudo-Algebras for a Strict 2-Monad -/

section PseudoAlgebra

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] [Bicategory.Strict B]

/-- A pseudo-algebra `(carrier, act, unit, mul)` for a strict $2$-monad `T` on `B` carries
an invertible unit constraint `unit : 𝟙 carrier ≅ T.η.app carrier ≫ act` and multiplication
constraint `mul : T.map act ≫ act ≅ T.μ.app carrier ≫ act` satisfying the two unit triangle
coherences and the associativity pentagon. -/
structure PseudoAlgebra (T : TwoMonad B) where
  /-- Underlying $0$-cell carrier in `B`. -/
  carrier : B
  /-- Structure $1$-morphism `T(carrier) ⟶ carrier`. -/
  act : T.obj carrier ⟶ carrier
  /-- Unit $2$-isomorphism `𝟙 carrier ≅ T.η.app carrier ≫ act`. -/
  unit : 𝟙 carrier ≅ T.η.app carrier ≫ act
  /-- Associativity $2$-isomorphism `T.map act ≫ act ≅ T.μ.app carrier ≫ act`. -/
  mul : T.map act ≫ act ≅ T.μ.app carrier ≫ act
  /-- Left unit coherence triangle relating `act ◁ unit.hom` and
  `T.η.app (T.obj carrier) ◁ mul.hom` to `𝟙 act`. -/
  unit_left_coherence :
    eqToHom (Bicategory.Strict.comp_id act).symm ≫
      act ◁ unit.hom ≫
      eqToHom (((Bicategory.Strict.assoc act (T.η.app carrier) act).symm.trans
        (congrArg (· ≫ act) (T.eta_naturality act))).trans
        (Bicategory.Strict.assoc (T.η.app (T.obj carrier)) (T.map act) act)) ≫
      T.η.app (T.obj carrier) ◁ mul.hom ≫
      eqToHom (((Bicategory.Strict.assoc (T.η.app (T.obj carrier)) (T.μ.app carrier)
          act).symm.trans
        (congrArg (· ≫ act) (T.unit_left carrier))).trans
        (Bicategory.Strict.id_comp act)) =
    𝟙 act
  /-- Right unit coherence triangle relating `T.map₂ unit.hom ▷ act` and
  `T.map (T.η.app carrier) ◁ mul.hom` to `𝟙 act`. -/
  unit_right_coherence :
    eqToHom ((congrArg (· ≫ act) (T.map_id carrier)).trans
        (Bicategory.Strict.id_comp act)).symm ≫
      T.map₂ unit.hom ▷ act ≫
      eqToHom ((congrArg (· ≫ act) (T.map_comp (T.η.app carrier) act)).trans
        (Bicategory.Strict.assoc (T.map (T.η.app carrier)) (T.map act) act)) ≫
      T.map (T.η.app carrier) ◁ mul.hom ≫
      eqToHom (((Bicategory.Strict.assoc (T.map (T.η.app carrier)) (T.μ.app carrier)
          act).symm.trans
        (congrArg (· ≫ act) (T.unit_right carrier))).trans
        (Bicategory.Strict.id_comp act)) =
    𝟙 act
  /-- Associativity pentagon coherence for `mul.hom`. -/
  assoc_coherence :
    T.map (T.map act) ◁ mul.hom ≫
      eqToHom (((Bicategory.Strict.assoc (T.map (T.map act)) (T.μ.app carrier) act).symm.trans
        (congrArg (· ≫ act) (T.mu_naturality act))).trans
        (Bicategory.Strict.assoc (T.μ.app (T.obj carrier)) (T.map act) act)) ≫
      T.μ.app (T.obj carrier) ◁ mul.hom =
    eqToHom ((Bicategory.Strict.assoc (T.map (T.map act)) (T.map act) act).symm.trans
        (congrArg (· ≫ act) (T.map_comp (T.map act) act).symm)) ≫
      T.map₂ mul.hom ▷ act ≫
      eqToHom ((congrArg (· ≫ act) (T.map_comp (T.μ.app carrier) act)).trans
        (Bicategory.Strict.assoc (T.map (T.μ.app carrier)) (T.map act) act)) ≫
      T.map (T.μ.app carrier) ◁ mul.hom ≫
      eqToHom (((Bicategory.Strict.assoc (T.map (T.μ.app carrier)) (T.μ.app carrier)
          act).symm.trans
        (congrArg (· ≫ act) (T.mul_assoc carrier))).trans
        (Bicategory.Strict.assoc (T.μ.app (T.obj carrier)) (T.μ.app carrier) act))

namespace PseudoAlgebra

/-- Construct a `T.PseudoAlgebra` from a strict `T`-algebra whose unit and multiplication laws
hold on the nose. -/
@[expose]
def ofStrict {T : TwoMonad B} (carrier : B) (act : T.obj carrier ⟶ carrier)
    (unit_eq : T.η.app carrier ≫ act = 𝟙 carrier)
    (mul_eq : T.map act ≫ act = T.μ.app carrier ≫ act) : T.PseudoAlgebra where
  carrier := carrier
  act := act
  unit := eqToIso unit_eq.symm
  mul := eqToIso mul_eq
  unit_left_coherence := by
    exact eq_of_heq <| heq_eqToHom_left _ <| heq_comp_eqToHom_ids _
      (Bicategory.Strict.comp_id act) (by rw [unit_eq.symm]; rfl)
      ((congrArg (T.η.app (T.obj carrier) ≫ ·) mul_eq).trans
        ((Bicategory.Strict.assoc _ _ _).symm.trans
          ((congrArg (· ≫ act) (T.unit_left carrier)).trans (Bicategory.Strict.id_comp act))))
      (heq_whiskerLeft_eqToHom act unit_eq.symm)
      (heq_eqToHom_right _ (heq_whiskerLeft_eqToHom (T.η.app (T.obj carrier)) mul_eq))
  unit_right_coherence := by
    exact eq_of_heq <| heq_eqToHom_left _ <| heq_comp_eqToHom_ids _
      (by rw [T.map_id, Bicategory.Strict.id_comp]) (by rw [unit_eq.symm]; rfl)
      ((congrArg (T.map (T.η.app carrier) ≫ ·) mul_eq).trans
        ((Bicategory.Strict.assoc _ _ _).symm.trans
          ((congrArg (· ≫ act) (T.unit_right carrier)).trans (Bicategory.Strict.id_comp act))))
      (heq_map₂_eqToHom_whiskerRight T unit_eq.symm act)
      (heq_eqToHom_right _ (heq_whiskerLeft_eqToHom (T.map (T.η.app carrier)) mul_eq))
  assoc_coherence := by
    refine eq_of_heq ((heq_comp_eqToHom_ids _ rfl (by rw [mul_eq]) (by rw [mul_eq])
      (heq_whiskerLeft_eqToHom (T.map (T.map act)) mul_eq)
      (heq_whiskerLeft_eqToHom (T.μ.app (T.obj carrier)) mul_eq)).trans ?_)
    exact (heq_eqToHom_left _ (heq_comp_eqToHom_ids _
      (by rw [T.map_comp, Bicategory.Strict.assoc]) (by rw [mul_eq])
      ((congrArg (T.map (T.μ.app carrier) ≫ ·) mul_eq).trans
        ((Bicategory.Strict.assoc _ _ _).symm.trans
          ((congrArg (· ≫ act) (T.mul_assoc carrier)).trans (Bicategory.Strict.assoc _ _ _))))
      (heq_map₂_eqToHom_whiskerRight T mul_eq act)
      (heq_eqToHom_right _ (heq_whiskerLeft_eqToHom (T.map (T.μ.app carrier)) mul_eq)))).symm

/-- Underlying carrier of `PseudoAlgebra.ofStrict`. -/
@[simp, grind =]
theorem ofStrict_carrier {T : TwoMonad B} (c : B) (a : T.obj c ⟶ c)
    (hu : T.η.app c ≫ a = 𝟙 c) (hm : T.map a ≫ a = T.μ.app c ≫ a) :
    (ofStrict c a hu hm).carrier = c := rfl

/-- Structure $1$-morphism of `PseudoAlgebra.ofStrict`. -/
@[simp, grind =]
theorem ofStrict_act {T : TwoMonad B} (c : B) (a : T.obj c ⟶ c)
    (hu : T.η.app c ≫ a = 𝟙 c) (hm : T.map a ≫ a = T.μ.app c ≫ a) :
    (ofStrict c a hu hm).act = a := rfl

/-- Unit $2$-isomorphism of `PseudoAlgebra.ofStrict`. -/
@[simp]
theorem ofStrict_unit {T : TwoMonad B} (c : B) (a : T.obj c ⟶ c)
    (hu : T.η.app c ≫ a = 𝟙 c) (hm : T.map a ≫ a = T.μ.app c ≫ a) :
    (ofStrict c a hu hm).unit = eqToIso hu.symm := rfl

/-- Multiplication $2$-isomorphism of `PseudoAlgebra.ofStrict`. -/
@[simp]
theorem ofStrict_mul {T : TwoMonad B} (c : B) (a : T.obj c ⟶ c)
    (hu : T.η.app c ≫ a = 𝟙 c) (hm : T.map a ≫ a = T.μ.app c ≫ a) :
    (ofStrict c a hu hm).mul = eqToIso hm := rfl

end PseudoAlgebra

end PseudoAlgebra

/-! ### Lax Morphisms and 2-Cells Between Pseudo-Algebras -/

section LaxHom

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] [Bicategory.Strict B] {T : TwoMonad B}

/-- A lax morphism `(hom, lax) : A → C` between pseudo-algebras `A` and `C` for a strict
$2$-monad `T` consists of a $1$-morphism `hom : A.carrier ⟶ C.carrier` and a $2$-morphism
`lax : T.map hom ≫ C.act ⟶ A.act ≫ hom` compatible with the algebra unit and multiplication
constraints. -/
structure LaxHom (A C : T.PseudoAlgebra) where
  /-- Underlying $1$-morphism between algebra carriers. -/
  hom : A.carrier ⟶ C.carrier
  /-- Lax compatibility $2$-cell `T.map hom ≫ C.act ⟶ A.act ≫ hom`. -/
  lax : T.map hom ≫ C.act ⟶ A.act ≫ hom
  /-- Unit coherence for `lax` with respect to `A.unit` and `C.unit`. -/
  unit_coh :
    eqToHom (Bicategory.Strict.comp_id hom).symm ≫
      hom ◁ C.unit.hom ≫
      eqToHom (((Bicategory.Strict.assoc hom (T.η.app C.carrier) C.act).symm.trans
        (congrArg (· ≫ C.act) (T.eta_naturality hom))).trans
        (Bicategory.Strict.assoc (T.η.app A.carrier) (T.map hom) C.act)) ≫
      T.η.app A.carrier ◁ lax =
    eqToHom (Bicategory.Strict.id_comp hom).symm ≫
      A.unit.hom ▷ hom ≫
      eqToHom (Bicategory.Strict.assoc (T.η.app A.carrier) A.act hom)
  /-- Multiplication coherence for `lax` with respect to `A.mul` and `C.mul`. -/
  mul_coh :
    T.map (T.map hom) ◁ C.mul.hom ≫
      eqToHom (((Bicategory.Strict.assoc (T.map (T.map hom)) (T.μ.app C.carrier) C.act).symm.trans
        (congrArg (· ≫ C.act) (T.mu_naturality hom))).trans
        (Bicategory.Strict.assoc (T.μ.app A.carrier) (T.map hom) C.act)) ≫
      T.μ.app A.carrier ◁ lax =
    eqToHom ((Bicategory.Strict.assoc (T.map (T.map hom)) (T.map C.act) C.act).symm.trans
        (congrArg (· ≫ C.act) (T.map_comp (T.map hom) C.act).symm)) ≫
      T.map₂ lax ▷ C.act ≫
      eqToHom ((congrArg (· ≫ C.act) (T.map_comp A.act hom)).trans
        (Bicategory.Strict.assoc (T.map A.act) (T.map hom) C.act)) ≫
      T.map A.act ◁ lax ≫
      eqToHom (Bicategory.Strict.assoc (T.map A.act) A.act hom).symm ≫
      A.mul.hom ▷ hom ≫
      eqToHom (Bicategory.Strict.assoc (T.μ.app A.carrier) A.act hom)

namespace LaxHom

attribute [simp, reassoc] unit_coh mul_coh

private theorem unit_coh_heq {A C : T.PseudoAlgebra} (f : LaxHom A C) :
    HEq (f.hom ◁ C.unit.hom ≫ eqToHom (((Bicategory.Strict.assoc f.hom (T.η.app C.carrier)
        C.act).symm.trans (congrArg (· ≫ C.act) (T.eta_naturality f.hom))).trans
        (Bicategory.Strict.assoc (T.η.app A.carrier) (T.map f.hom) C.act)) ≫
      T.η.app A.carrier ◁ f.lax) (A.unit.hom ▷ f.hom) :=
  (eqToHom_comp_heq _ _).symm.trans
    ((heq_of_eq f.unit_coh).trans ((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)))

private theorem mul_coh_heq {A C : T.PseudoAlgebra} (f : LaxHom A C) :
    HEq (T.map (T.map f.hom) ◁ C.mul.hom ≫ eqToHom (((Bicategory.Strict.assoc
        (T.map (T.map f.hom)) (T.μ.app C.carrier) C.act).symm.trans
        (congrArg (· ≫ C.act) (T.mu_naturality f.hom))).trans
        (Bicategory.Strict.assoc (T.μ.app A.carrier) (T.map f.hom) C.act)) ≫
      T.μ.app A.carrier ◁ f.lax)
      (T.map₂ f.lax ▷ C.act ≫ eqToHom ((congrArg (· ≫ C.act) (T.map_comp A.act f.hom)).trans
        (Bicategory.Strict.assoc (T.map A.act) (T.map f.hom) C.act)) ≫
      T.map A.act ◁ f.lax ≫ eqToHom (Bicategory.Strict.assoc (T.map A.act) A.act f.hom).symm ≫
      A.mul.hom ▷ f.hom) :=
  (heq_of_eq f.mul_coh).trans ((eqToHom_comp_heq _ _).trans
    (heq_comp rfl rfl (Bicategory.Strict.assoc (T.μ.app A.carrier) A.act f.hom).symm HEq.rfl
      (heq_comp rfl rfl (Bicategory.Strict.assoc (T.μ.app A.carrier) A.act f.hom).symm HEq.rfl
        (heq_comp rfl rfl (Bicategory.Strict.assoc (T.μ.app A.carrier) A.act f.hom).symm HEq.rfl
          (heq_comp rfl rfl (Bicategory.Strict.assoc (T.μ.app A.carrier) A.act f.hom).symm HEq.rfl
            (comp_eqToHom_heq _ _))))))

/-- Extensionality for `LaxHom` via heterogeneous equality of the lax $2$-cells. -/
@[ext]
theorem ext {A C : T.PseudoAlgebra} {f g : LaxHom A C}
    (hhom : f.hom = g.hom) (hlax : HEq f.lax g.lax) : f = g := by
  cases f with | mk hf lf ucf mcf => cases g with | mk hg lg ucg mcg =>
  dsimp at hhom hlax; subst hhom; cases eq_of_heq hlax; rfl

/-- Extensionality for `LaxHom` via `eqToHom`-conjugated equality of the lax $2$-cells. -/
theorem ext_of_hom_eq {A C : T.PseudoAlgebra} {f g : LaxHom A C} (hhom : f.hom = g.hom)
    (hlax : f.lax ≫ eqToHom (by rw [hhom]) = eqToHom (by rw [hhom]) ≫ g.lax) : f = g := by
  refine ext hhom ((conj_eqToHom_iff_heq f.lax g.lax (by rw [hhom]) (by rw [hhom])).mp ?_)
  have h : f.lax = (f.lax ≫ eqToHom (by rw [hhom])) ≫ eqToHom (by rw [hhom]) := by simp
  rwa [hlax, Category.assoc] at h

/-- Identity lax morphism on a pseudo-algebra `A`. -/
@[expose]
def id (A : T.PseudoAlgebra) : LaxHom A A where
  hom := 𝟙 A.carrier
  lax := eqToHom (((congrArg (· ≫ A.act) (T.map_id A.carrier)).trans
    (Bicategory.Strict.id_comp A.act)).trans (Bicategory.Strict.comp_id A.act).symm)
  unit_coh := by
    apply eq_of_heq
    refine heq_eqToHom_left _ (heq_eqToHom_left_target _ (heq_eqToHom_right_target _ ?_))
    refine (heq_comp_eqToHom_id_right _ rfl rfl
      (by rw [T.map_id, Bicategory.Strict.id_comp, Bicategory.Strict.comp_id])
      HEq.rfl (heq_whiskerLeft_eqToHom (T.η.app A.carrier) _)).trans ?_
    exact (heq_id_whiskerLeft A.unit.hom).trans (heq_whiskerRight_id A.unit.hom).symm
  mul_coh := by
    apply eq_of_heq
    let idLaxPath : T.map (𝟙 A.carrier) ≫ A.act = A.act ≫ 𝟙 A.carrier :=
      ((congrArg (· ≫ A.act) (T.map_id A.carrier)).trans
        (Bicategory.Strict.id_comp A.act)).trans (Bicategory.Strict.comp_id A.act).symm
    have hmap : T.map (T.map (𝟙 A.carrier)) = 𝟙 (T.obj (T.obj A.carrier)) := by
      rw [T.map_id, T.map_id]
    refine HEq.trans (?_ : HEq _ A.mul.hom) (HEq.symm (?_ : HEq _ A.mul.hom))
    · exact heq_comp_eqToHom_id_right _ (by rw [hmap, Bicategory.Strict.id_comp])
        (by rw [hmap, Bicategory.Strict.id_comp])
        (by rw [T.map_id, Bicategory.Strict.id_comp, Bicategory.Strict.comp_id])
        ((heq_whiskerLeft hmap rfl rfl HEq.rfl).trans (heq_id_whiskerLeft A.mul.hom))
        (heq_whiskerLeft_eqToHom (T.μ.app A.carrier) idLaxPath)
    · refine heq_eqToHom_left _ (heq_comp_eqToHom_id_left _
        (by rw [T.map_id, Bicategory.Strict.id_comp, Bicategory.Strict.comp_id])
        (congrArg (· ≫ A.act) (congrArg T.map (by rw [T.map_id, Bicategory.Strict.id_comp])))
        (congrArg (T.μ.app A.carrier ≫ ·) (Bicategory.Strict.comp_id A.act))
        (heq_map₂_eqToHom_whiskerRight T idLaxPath A.act) ?_)
      exact heq_comp_eqToHom_id_left _
        (by rw [T.map_id, Bicategory.Strict.id_comp, Bicategory.Strict.comp_id])
        (by rw [T.map_id, Bicategory.Strict.id_comp])
        (congrArg (T.μ.app A.carrier ≫ ·) (Bicategory.Strict.comp_id A.act))
        (heq_whiskerLeft_eqToHom (T.map A.act) idLaxPath)
        (heq_eqToHom_right _ (heq_whiskerRight_id A.mul.hom))

/-- Underlying $1$-morphism of `LaxHom.id`. -/
@[simp, grind =]
theorem id_hom (A : T.PseudoAlgebra) : (LaxHom.id A).hom = 𝟙 A.carrier := rfl

/-- Lax compatibility $2$-cell of `LaxHom.id`. -/
@[simp]
theorem id_lax (A : T.PseudoAlgebra) :
    (LaxHom.id A).lax = eqToHom (((congrArg (· ≫ A.act) (T.map_id A.carrier)).trans
      (Bicategory.Strict.id_comp A.act)).trans (Bicategory.Strict.comp_id A.act).symm) := rfl

private theorem id_lax_heq (A : T.PseudoAlgebra) : HEq (LaxHom.id A).lax (𝟙 A.act) := by
  rw [id_lax]
  exact heq_eqToHom_id _ ((congrArg (· ≫ A.act) (T.map_id A.carrier)).trans
    (Bicategory.Strict.id_comp A.act))

private lemma laxComp_eta_mid {A C D : T.PseudoAlgebra} (f : LaxHom A C) (g : LaxHom C D) :
    T.η.app A.carrier ≫ T.map f.hom ≫ C.act ≫ g.hom =
      f.hom ≫ T.η.app C.carrier ≫ C.act ≫ g.hom :=
  (Bicategory.Strict.assoc _ _ _).symm.trans <|
    (congrArg (· ≫ C.act ≫ g.hom) (T.eta_naturality f.hom).symm).trans
      (Bicategory.Strict.assoc _ _ _)

private lemma laxComp_eta_conj {A C D : T.PseudoAlgebra} (f : LaxHom A C) (g : LaxHom C D) :
    f.hom ≫ T.η.app C.carrier ≫ C.act ≫ g.hom =
      (T.η.app A.carrier ≫ T.map f.hom ≫ C.act) ≫ g.hom :=
  (laxComp_eta_mid f g).symm.trans (assoc4 (T.η.app A.carrier) (T.map f.hom) C.act g.hom).symm

private lemma laxComp_mu_mid {A C D : T.PseudoAlgebra} (f : LaxHom A C) (g : LaxHom C D) :
    T.μ.app A.carrier ≫ T.map f.hom ≫ C.act ≫ g.hom =
      T.map (T.map f.hom) ≫ T.μ.app C.carrier ≫ C.act ≫ g.hom :=
  (Bicategory.Strict.assoc _ _ _).symm.trans <|
    (congrArg (· ≫ C.act ≫ g.hom) (T.mu_naturality f.hom).symm).trans
      (Bicategory.Strict.assoc _ _ _)

private lemma laxComp_mu_conj {A C D : T.PseudoAlgebra} (f : LaxHom A C) (g : LaxHom C D) :
    T.map (T.map f.hom) ≫ T.μ.app C.carrier ≫ C.act ≫ g.hom =
      (T.μ.app A.carrier ≫ T.map f.hom ≫ C.act) ≫ g.hom :=
  (laxComp_mu_mid f g).symm.trans (assoc4 (T.μ.app A.carrier) (T.map f.hom) C.act g.hom).symm

private abbrev compLax {A C D : T.PseudoAlgebra} (f : LaxHom A C) (g : LaxHom C D) :
    T.map (f.hom ≫ g.hom) ≫ D.act ⟶ A.act ≫ f.hom ≫ g.hom :=
  eqToHom ((congrArg (· ≫ D.act) (T.map_comp f.hom g.hom)).trans
      (Bicategory.Strict.assoc (T.map f.hom) (T.map g.hom) D.act)) ≫
    T.map f.hom ◁ g.lax ≫ eqToHom (Bicategory.Strict.assoc (T.map f.hom) C.act g.hom).symm ≫
    f.lax ▷ g.hom ≫ eqToHom (Bicategory.Strict.assoc A.act f.hom g.hom)

private lemma comp_unit_coh {A C D : T.PseudoAlgebra} (f : LaxHom A C) (g : LaxHom C D)
    {p₁ : (f.hom ≫ g.hom) ≫ T.η.app D.carrier ≫ D.act =
      T.η.app A.carrier ≫ T.map (f.hom ≫ g.hom) ≫ D.act} :
    HEq ((f.hom ≫ g.hom) ◁ D.unit.hom ≫ eqToHom p₁ ≫ T.η.app A.carrier ◁ compLax f g)
      (A.unit.hom ▷ (f.hom ≫ g.hom)) := by
  have hL1 : HEq (T.η.app A.carrier ◁ compLax f g)
      (f.hom ◁ (T.η.app C.carrier ◁ g.lax) ≫
        eqToHom (laxComp_eta_conj f g) ≫ (T.η.app A.carrier ◁ f.lax) ▷ g.hom) := by
    simp only [compLax, Bicategory.whiskerLeft_comp, whiskerLeft_eqToHom]
    refine heq_eqToHom_left _ (heq_comp_eqToHom_both _ _
      ((Bicategory.Strict.assoc _ _ _).symm.trans <|
        (congrArg (· ≫ T.map g.hom ≫ D.act) (T.eta_naturality f.hom).symm).trans
          (Bicategory.Strict.assoc _ _ _))
      (laxComp_eta_mid f g) (assoc4 (T.η.app A.carrier) A.act f.hom g.hom).symm ?_
      (heq_eqToHom_right _ (heq_whisker_assoc (T.η.app A.carrier) f.lax g.hom).symm))
    exact (heq_comp_whiskerLeft (T.η.app A.carrier) (T.map f.hom) g.lax).symm.trans <|
      (heq_whiskerLeft (T.eta_naturality f.hom).symm rfl rfl HEq.rfl).trans <|
      heq_comp_whiskerLeft f.hom (T.η.app C.carrier) g.lax
  let qg := ((Bicategory.Strict.assoc g.hom (T.η.app D.carrier) D.act).symm.trans
    (congrArg (· ≫ D.act) (T.eta_naturality g.hom))).trans
    (Bicategory.Strict.assoc (T.η.app C.carrier) (T.map g.hom) D.act)
  have hg0 := (heq_whiskerLeft_comp3 f.hom
    ((Bicategory.Strict.comp_id g.hom).trans (Bicategory.Strict.id_comp g.hom).symm)
    (Bicategory.Strict.assoc _ _ _).symm g.unit_coh_heq).trans
    (heq_whisker_assoc f.hom C.unit.hom g.hom).symm
  refine (heq_comp_eqToHom_both p₁ (congrArg (f.hom ≫ ·) qg) (Bicategory.Strict.assoc _ _ _)
    (Bicategory.Strict.assoc _ _ _) (assoc4 (T.η.app A.carrier) A.act f.hom g.hom).symm
    (heq_comp_whiskerLeft f.hom g.hom D.unit.hom) hL1).trans ?_
  refine (heq_of_eq (assoc_3_2 _ _ _ _)).trans ?_
  let qf := ((Bicategory.Strict.assoc f.hom (T.η.app C.carrier) C.act).symm.trans
    (congrArg (· ≫ C.act) (T.eta_naturality f.hom))).trans
    (Bicategory.Strict.assoc (T.η.app A.carrier) (T.map f.hom) C.act)
  refine (heq_comp_eqToHom_both (laxComp_eta_conj f g) (congrArg (· ≫ g.hom) qf)
    (by simp only [Bicategory.Strict.comp_id])
    (assoc4 f.hom (T.η.app C.carrier) C.act g.hom).symm rfl hg0 HEq.rfl).trans ?_
  exact (heq_whiskerRight_comp3
    ((Bicategory.Strict.comp_id f.hom).trans (Bicategory.Strict.id_comp f.hom).symm)
    (Bicategory.Strict.assoc _ _ _).symm f.unit_coh_heq g.hom).trans
    (heq_whiskerRight_comp A.unit.hom f.hom g.hom).symm

private lemma comp_mul_wl_mu {A C D : T.PseudoAlgebra} (f : LaxHom A C) (g : LaxHom C D) :
    HEq (T.μ.app A.carrier ◁ compLax f g)
      (T.map (T.map f.hom) ◁ (T.μ.app C.carrier ◁ g.lax) ≫
        eqToHom (laxComp_mu_conj f g) ≫ (T.μ.app A.carrier ◁ f.lax) ▷ g.hom) := by
  simp only [compLax, Bicategory.whiskerLeft_comp, whiskerLeft_eqToHom]
  refine heq_eqToHom_left _ (heq_comp_eqToHom_both _ _
    ((Bicategory.Strict.assoc _ _ _).symm.trans <|
      (congrArg (· ≫ T.map g.hom ≫ D.act) (T.mu_naturality f.hom).symm).trans
        (Bicategory.Strict.assoc _ _ _))
    (laxComp_mu_mid f g) (assoc4 (T.μ.app A.carrier) A.act f.hom g.hom).symm ?_
    (heq_eqToHom_right _ (heq_whisker_assoc (T.μ.app A.carrier) f.lax g.hom).symm))
  exact (heq_comp_whiskerLeft (T.μ.app A.carrier) (T.map f.hom) g.lax).symm.trans <|
    (heq_whiskerLeft (T.mu_naturality f.hom).symm rfl rfl HEq.rfl).trans <|
    heq_comp_whiskerLeft (T.map (T.map f.hom)) (T.μ.app C.carrier) g.lax

private lemma comp_mul_wr_lax {A C D : T.PseudoAlgebra} (f : LaxHom A C) (g : LaxHom C D) :
    HEq (T.map₂ (compLax f g) ▷ D.act)
      (T.map (T.map f.hom) ◁ (T.map₂ g.lax ▷ D.act) ≫
        eqToHom (by simp only [← Bicategory.Strict.assoc, T.map_comp]) ≫
        T.map₂ (f.lax ▷ g.hom) ▷ D.act) := by
  simp only [compLax, T.map₂_comp, T.map₂_eqToHom, Bicategory.comp_whiskerRight,
    eqToHom_whiskerRight]
  refine heq_eqToHom_left _ (heq_comp_eqToHom_both _ _
    (by rw [T.map_comp, Bicategory.Strict.assoc]) (by rw [T.map_comp, Bicategory.Strict.assoc])
    (congrArg (· ≫ D.act) (congrArg T.map (Bicategory.Strict.assoc A.act f.hom g.hom).symm))
    ?_ (heq_eqToHom_right _ HEq.rfl))
  exact (heq_whiskerRight (T.map_comp (T.map f.hom) (T.map g.hom ≫ D.act))
      (T.map_comp (T.map f.hom) (C.act ≫ g.hom))
      (T.heq_map₂_whiskerLeft (T.map f.hom) g.lax) rfl).trans
    (heq_whisker_assoc (T.map (T.map f.hom)) (T.map₂ g.lax) D.act)

private lemma comp_mul_wl_act {A C D : T.PseudoAlgebra} (f : LaxHom A C) (g : LaxHom C D) :
    HEq (T.map A.act ◁ compLax f g)
      (T.map A.act ◁ (T.map f.hom ◁ g.lax) ≫
        eqToHom (by simp only [← Bicategory.Strict.assoc]) ≫
        (T.map A.act ◁ f.lax) ▷ g.hom) := by
  simp only [compLax, Bicategory.whiskerLeft_comp, whiskerLeft_eqToHom]
  exact heq_eqToHom_left _ (heq_comp_eqToHom_both _ _ rfl rfl
    (assoc4 (T.map A.act) A.act f.hom g.hom).symm HEq.rfl
    (heq_eqToHom_right _ (heq_whisker_assoc (T.map A.act) f.lax g.hom).symm))

private lemma comp_mul_exchange {A C D : T.PseudoAlgebra} (f : LaxHom A C) (g : LaxHom C D) :
    HEq (T.map (T.map f.hom) ◁ (T.map C.act ◁ g.lax) ≫
        eqToHom (by simp only [← Bicategory.Strict.assoc, T.map_comp]) ≫
        (T.map₂ f.lax ▷ C.act) ▷ g.hom)
      (T.map₂ (f.lax ▷ g.hom) ▷ D.act ≫
        eqToHom (by simp only [← Bicategory.Strict.assoc, T.map_comp]) ≫
        T.map A.act ◁ (T.map f.hom ◁ g.lax)) := by
  have hl : HEq (T.map (T.map f.hom) ◁ (T.map C.act ◁ g.lax) ≫
      eqToHom (by simp only [← Bicategory.Strict.assoc, T.map_comp]) ≫
      (T.map₂ f.lax ▷ C.act) ▷ g.hom)
      (T.map (T.map f.hom ≫ C.act) ◁ g.lax ≫ T.map₂ f.lax ▷ (C.act ≫ g.hom)) :=
    heq_comp_eqToHom_comp _ (by rw [T.map_comp, Bicategory.Strict.assoc])
      ((Bicategory.Strict.assoc _ _ _).symm.trans (congrArg (· ≫ C.act ≫ g.hom)
        (T.map_comp (T.map f.hom) C.act).symm)) (Bicategory.Strict.assoc _ _ _)
      ((heq_comp_whiskerLeft (T.map (T.map f.hom)) (T.map C.act) g.lax).symm.trans
        (heq_whiskerLeft (T.map_comp _ _).symm rfl rfl HEq.rfl))
      (heq_whiskerRight_comp (T.map₂ f.lax) C.act g.hom).symm
  have hr : HEq (T.map₂ f.lax ▷ (T.map g.hom ≫ D.act) ≫ T.map (A.act ≫ f.hom) ◁ g.lax)
      (T.map₂ (f.lax ▷ g.hom) ▷ D.act ≫
        eqToHom (by simp only [← Bicategory.Strict.assoc, T.map_comp]) ≫
        T.map A.act ◁ (T.map f.hom ◁ g.lax)) :=
    (heq_comp_eqToHom_comp _ (by simp only [T.map_comp, Bicategory.Strict.assoc])
      (by simp only [T.map_comp, Bicategory.Strict.assoc])
      (by simp only [T.map_comp, Bicategory.Strict.assoc])
      ((heq_whiskerRight_comp (T.map₂ f.lax) (T.map g.hom) D.act).trans
        (heq_whiskerRight (T.map_comp (T.map f.hom ≫ C.act) g.hom).symm
          (T.map_comp (A.act ≫ f.hom) g.hom).symm
          (T.heq_map₂_whiskerRight f.lax g.hom).symm rfl)).symm
      ((heq_whiskerLeft (T.map_comp A.act f.hom) rfl rfl HEq.rfl).trans
        (heq_comp_whiskerLeft (T.map A.act) (T.map f.hom) g.lax)).symm).symm
  exact hl.trans ((heq_of_eq (Bicategory.whisker_exchange (T.map₂ f.lax) g.lax)).trans hr)

private lemma comp_mul_coh {A C D : T.PseudoAlgebra} (f : LaxHom A C) (g : LaxHom C D)
    {pL : T.map (T.map (f.hom ≫ g.hom)) ≫ T.μ.app D.carrier ≫ D.act =
      T.μ.app A.carrier ≫ T.map (f.hom ≫ g.hom) ≫ D.act}
    {pR₁ : T.map (T.map (f.hom ≫ g.hom)) ≫ T.map D.act ≫ D.act =
      T.map (T.map (f.hom ≫ g.hom) ≫ D.act) ≫ D.act}
    {pR₂ : T.map (A.act ≫ f.hom ≫ g.hom) ≫ D.act =
      T.map A.act ≫ T.map (f.hom ≫ g.hom) ≫ D.act}
    {pR₃ : T.map A.act ≫ A.act ≫ f.hom ≫ g.hom = (T.map A.act ≫ A.act) ≫ f.hom ≫ g.hom}
    {pR₄ : (T.μ.app A.carrier ≫ A.act) ≫ f.hom ≫ g.hom =
      T.μ.app A.carrier ≫ A.act ≫ f.hom ≫ g.hom} :
    HEq (T.map (T.map (f.hom ≫ g.hom)) ◁ D.mul.hom ≫ eqToHom pL ≫
        T.μ.app A.carrier ◁ compLax f g)
      (eqToHom pR₁ ≫ T.map₂ (compLax f g) ▷ D.act ≫ eqToHom pR₂ ≫
        T.map A.act ◁ compLax f g ≫ eqToHom pR₃ ≫
        A.mul.hom ▷ (f.hom ≫ g.hom) ≫ eqToHom pR₄) := by
  have hm : T.map (T.map (f.hom ≫ g.hom)) = T.map (T.map f.hom) ≫ T.map (T.map g.hom) := by
    rw [T.map_comp, T.map_comp]
  refine HEq.trans (?_ : HEq _ (T.map (T.map f.hom) ◁ (T.map₂ g.lax ▷ D.act) ≫
      eqToHom (by simp only [← Bicategory.Strict.assoc, T.map_comp]) ≫
      (T.map₂ (f.lax ▷ g.hom) ▷ D.act ≫
        eqToHom (by simp only [← Bicategory.Strict.assoc, T.map_comp]) ≫
        T.map A.act ◁ (T.map f.hom ◁ g.lax)) ≫
      eqToHom (assoc4 (T.map A.act) (T.map f.hom) C.act g.hom).symm ≫
      (T.map A.act ◁ f.lax) ▷ g.hom ≫
      eqToHom ((assoc4 (T.map A.act) A.act f.hom g.hom).trans
        (Bicategory.Strict.assoc (T.map A.act) A.act (f.hom ≫ g.hom)).symm) ≫
      A.mul.hom ▷ (f.hom ≫ g.hom)))
    (HEq.symm ?_)
  · let qg := ((Bicategory.Strict.assoc (T.map (T.map g.hom)) (T.μ.app D.carrier)
        D.act).symm.trans (congrArg (· ≫ D.act) (T.mu_naturality g.hom))).trans
      (Bicategory.Strict.assoc (T.μ.app C.carrier) (T.map g.hom) D.act)
    refine (heq_comp_eqToHom_both pL (congrArg (T.map (T.map f.hom) ≫ ·) qg)
      (by rw [hm, Bicategory.Strict.assoc]) (by rw [hm, Bicategory.Strict.assoc])
      (assoc4 (T.μ.app A.carrier) A.act f.hom g.hom).symm
      ((heq_whiskerLeft hm rfl rfl HEq.rfl).trans
        (heq_comp_whiskerLeft (T.map (T.map f.hom)) (T.map (T.map g.hom)) D.mul.hom))
      (comp_mul_wl_mu f g)).trans ?_
    refine (heq_of_eq (assoc_3_2 _ _ _ _)).trans ?_
    let q₂' := (congrArg (T.map (T.map f.hom) ≫ ·)
        (Bicategory.Strict.assoc (T.map C.act) C.act g.hom).symm).trans
      (Bicategory.Strict.assoc (T.map (T.map f.hom)) (T.map C.act ≫ C.act) g.hom).symm
    have hg0 := (heq_whiskerLeft_comp3_comp5 (T.map (T.map f.hom))
      (by rw [T.map_comp, Bicategory.Strict.assoc])
      (Bicategory.Strict.assoc _ _ _).symm g.mul_coh_heq).trans
      (heq_comp5_tail _ q₂' (Bicategory.Strict.assoc _ _ _).symm
        (heq_whisker_assoc (T.map (T.map f.hom)) C.mul.hom g.hom).symm)
    let q_conj := (assoc4 (T.map (T.map f.hom)) (T.μ.app C.carrier) C.act g.hom).trans
      (laxComp_mu_conj f g)
    refine (heq_comp (by simp only [T.map_comp, Bicategory.Strict.assoc])
      (assoc4 _ _ _ _).symm rfl hg0 (heq_eqToHom_left (laxComp_mu_conj f g)
        (heq_eqToHom_left_target q_conj HEq.rfl))).trans ?_
    refine (heq_of_eq (assoc_mul_1 _ _ _ _ _ _ _)).trans ?_
    let p_exch : T.map (T.map f.hom) ≫ T.map C.act ≫ C.act ≫ g.hom =
        (T.map (T.map f.hom ≫ C.act) ≫ C.act) ≫ g.hom :=
      (assoc4 (T.map (T.map f.hom)) (T.map C.act) C.act g.hom).symm.trans (congrArg (· ≫ g.hom)
        ((Bicategory.Strict.assoc _ _ _).symm.trans
          (congrArg (· ≫ C.act) (T.map_comp (T.map f.hom) C.act).symm)))
    let p_mid : (T.map (A.act ≫ f.hom) ≫ C.act) ≫ g.hom =
        (T.map A.act ≫ T.map f.hom ≫ C.act) ≫ g.hom :=
      congrArg (· ≫ g.hom) ((congrArg (· ≫ C.act) (T.map_comp A.act f.hom)).trans
        (Bicategory.Strict.assoc (T.map A.act) (T.map f.hom) C.act))
    let p_end : (T.map A.act ≫ A.act ≫ f.hom) ≫ g.hom =
        (T.map A.act ≫ A.act) ≫ f.hom ≫ g.hom :=
      (assoc4 (T.map A.act) A.act f.hom g.hom).trans
        (Bicategory.Strict.assoc (T.map A.act) A.act (f.hom ≫ g.hom)).symm
    have h_fmul : HEq (eqToHom q₂' ≫ (T.map (T.map f.hom) ◁ C.mul.hom) ▷ g.hom ≫
          eqToHom q_conj ≫ (T.μ.app A.carrier ◁ f.lax) ▷ g.hom)
        (eqToHom p_exch ≫ (T.map₂ f.lax ▷ C.act) ▷ g.hom ≫ eqToHom p_mid ≫
          (T.map A.act ◁ f.lax) ▷ g.hom ≫ eqToHom p_end ≫ A.mul.hom ▷ (f.hom ≫ g.hom)) := by
      refine heq_eqToHom_left _ (heq_eqToHom_left_target _ ?_)
      refine (heq_whiskerRight_comp3_comp5 (by rw [T.map_comp, Bicategory.Strict.assoc])
        (Bicategory.Strict.assoc _ _ _).symm f.mul_coh_heq g.hom).trans ?_
      exact heq_comp5_tail _ p_end
        (Bicategory.Strict.assoc (T.μ.app A.carrier ≫ A.act) f.hom g.hom)
        (heq_whiskerRight_comp A.mul.hom f.hom g.hom).symm
    refine (heq_comp3_tail ((assoc4 (T.μ.app A.carrier) A.act f.hom g.hom).trans
        (Bicategory.Strict.assoc (T.μ.app A.carrier) A.act (f.hom ≫ g.hom)).symm)
      h_fmul).trans ?_
    refine (heq_of_eq (assoc_mul_2 _ _ _ _ _ _ _ _ _)).trans ?_
    refine heq_comp rfl rfl rfl HEq.rfl (heq_eqToHom_left _ (heq_eqToHom_left_target _ ?_))
    exact heq_comp_eqToHom_both p_mid
      (assoc4 (T.map A.act) (T.map f.hom) C.act g.hom).symm
      (by simp only [T.map_comp, Bicategory.Strict.assoc])
      (p_mid.trans (assoc4 (T.map A.act) (T.map f.hom) C.act g.hom))
      rfl (comp_mul_exchange f g) HEq.rfl
  · let q1 : T.map ((A.act ≫ f.hom) ≫ g.hom) ≫ D.act =
        T.map A.act ≫ T.map f.hom ≫ T.map g.hom ≫ D.act := by
      simp only [T.map_comp, Bicategory.Strict.assoc]
    let q2 : (T.map A.act ≫ A.act ≫ f.hom) ≫ g.hom =
        (T.map A.act ≫ A.act) ≫ f.hom ≫ g.hom :=
      (assoc4 (T.map A.act) A.act f.hom g.hom).trans (Bicategory.Strict.assoc _ _ _).symm
    refine heq_eqToHom_left _ (heq_comp_eqToHom_both pR₂ q1
      (by simp only [T.map_comp, Bicategory.Strict.assoc])
      (congrArg (· ≫ D.act) (congrArg T.map (Bicategory.Strict.assoc _ _ _).symm))
      pR₄.symm (comp_mul_wr_lax f g)
      (heq_comp_eqToHom_both pR₃ q2 (by rw [T.map_comp, Bicategory.Strict.assoc])
        (assoc4 (T.map A.act) A.act f.hom g.hom).symm pR₄.symm (comp_mul_wl_act f g)
        (comp_eqToHom_heq (A.mul.hom ▷ (f.hom ≫ g.hom)) pR₄)) |>.trans ?_)
    exact heq_of_eq (assoc_mul_bullet2 _ _ _ _ _ _ _ _ _)

/-- Composition of lax morphisms between pseudo-algebras. -/
@[expose]
def comp {A C D : T.PseudoAlgebra} (f : LaxHom A C) (g : LaxHom C D) : LaxHom A D where
  hom := f.hom ≫ g.hom
  lax :=
    eqToHom ((congrArg (· ≫ D.act) (T.map_comp f.hom g.hom)).trans
        (Bicategory.Strict.assoc (T.map f.hom) (T.map g.hom) D.act)) ≫
      T.map f.hom ◁ g.lax ≫ eqToHom (Bicategory.Strict.assoc (T.map f.hom) C.act g.hom).symm ≫
      f.lax ▷ g.hom ≫ eqToHom (Bicategory.Strict.assoc A.act f.hom g.hom)
  unit_coh := by
    exact eq_of_heq <| heq_eqToHom_left _ <| heq_eqToHom_left_target _ <|
      heq_eqToHom_right_target _ (comp_unit_coh f g)
  mul_coh := by exact eq_of_heq (comp_mul_coh f g)

/-- Underlying $1$-morphism of `LaxHom.comp`. -/
@[simp, grind =]
theorem comp_hom {A C D : T.PseudoAlgebra} (f : LaxHom A C) (g : LaxHom C D) :
    (f.comp g).hom = f.hom ≫ g.hom := rfl

/-- Lax compatibility $2$-cell of `LaxHom.comp`. -/
@[simp]
theorem comp_lax {A C D : T.PseudoAlgebra} (f : LaxHom A C) (g : LaxHom C D) :
    (f.comp g).lax =
      eqToHom ((congrArg (· ≫ D.act) (T.map_comp f.hom g.hom)).trans
          (Bicategory.Strict.assoc (T.map f.hom) (T.map g.hom) D.act)) ≫
        T.map f.hom ◁ g.lax ≫
        eqToHom (Bicategory.Strict.assoc (T.map f.hom) C.act g.hom).symm ≫
        f.lax ▷ g.hom ≫ eqToHom (Bicategory.Strict.assoc A.act f.hom g.hom) := rfl

private theorem comp_lax_heq {A C D : T.PseudoAlgebra} (f : LaxHom A C) (g : LaxHom C D) :
    HEq (f.comp g).lax (T.map f.hom ◁ g.lax ≫
      eqToHom (Bicategory.Strict.assoc (T.map f.hom) C.act g.hom).symm ≫ f.lax ▷ g.hom) := by
  rw [comp_lax]
  exact heq_eqToHom_left _ (heq_comp rfl rfl (Bicategory.Strict.assoc A.act f.hom g.hom).symm
    HEq.rfl (heq_comp rfl rfl (Bicategory.Strict.assoc A.act f.hom g.hom).symm HEq.rfl
      (heq_eqToHom_right _ HEq.rfl)))

/-- Left unitality of composition for lax morphisms on the nose. -/
@[simp]
theorem id_comp {A C : T.PseudoAlgebra} (f : LaxHom A C) : (LaxHom.id A).comp f = f := by
  refine ext (Bicategory.Strict.id_comp f.hom) ((comp_lax_heq (LaxHom.id A) f).trans ?_)
  have hR : HEq ((LaxHom.id A).lax ▷ f.hom) (𝟙 ((T.map (LaxHom.id A).hom ≫ A.act) ≫ f.hom)) := by
    have hax : (T.map (LaxHom.id A).hom ≫ A.act) ≫ f.hom = A.act ≫ f.hom := by
      rw [id_hom, T.map_id, Bicategory.Strict.id_comp]
    refine (heq_whiskerRight (by rw [id_hom, T.map_id, Bicategory.Strict.id_comp])
      (by rw [id_hom, Bicategory.Strict.comp_id]) (id_lax_heq A) rfl).trans ?_
    rw [hax]; exact heq_of_eq (Bicategory.id_whiskerRight A.act f.hom)
  exact heq_comp_eqToHom_id_right _ (by rw [id_hom, T.map_id, Bicategory.Strict.id_comp])
    (by rw [id_hom, T.map_id, Bicategory.Strict.id_comp])
    (by rw [id_hom, T.map_id, Bicategory.Strict.id_comp, Bicategory.Strict.comp_id])
    ((heq_whiskerLeft (T.map_id A.carrier) rfl rfl HEq.rfl).trans (heq_id_whiskerLeft f.lax)) hR

/-- Right unitality of composition for lax morphisms on the nose. -/
@[simp]
theorem comp_id {A C : T.PseudoAlgebra} (f : LaxHom A C) : f.comp (LaxHom.id C) = f := by
  refine ext (Bicategory.Strict.comp_id f.hom) ((comp_lax_heq f (LaxHom.id C)).trans ?_)
  have hL : HEq (T.map f.hom ◁ (LaxHom.id C).lax)
      (𝟙 (T.map f.hom ≫ T.map (LaxHom.id C).hom ≫ C.act)) := by
    have hax : T.map f.hom ≫ T.map (LaxHom.id C).hom ≫ C.act = T.map f.hom ≫ C.act := by
      rw [id_hom, T.map_id, Bicategory.Strict.id_comp]
    refine (heq_whiskerLeft rfl (by rw [id_hom, T.map_id, Bicategory.Strict.id_comp])
      (by rw [id_hom, Bicategory.Strict.comp_id]) (id_lax_heq C)).trans ?_
    rw [hax]; exact heq_of_eq (Bicategory.whiskerLeft_id (T.map f.hom) C.act)
  exact heq_comp_eqToHom_id_left _
    (by rw [id_hom, T.map_id, Bicategory.Strict.id_comp, Bicategory.Strict.comp_id])
    (by rw [id_hom, T.map_id, Bicategory.Strict.id_comp])
    (Bicategory.Strict.comp_id _) hL (heq_whiskerRight_id f.lax)

/-- Associativity of composition for lax morphisms on the nose. -/
theorem comp_assoc {A C D E : T.PseudoAlgebra}
    (f : LaxHom A C) (g : LaxHom C D) (h : LaxHom D E) :
    (f.comp g).comp h = f.comp (g.comp h) := by
  refine ext (Bicategory.Strict.assoc f.hom g.hom h.hom) ?_
  have hL : HEq ((f.comp g).comp h).lax
      (T.map (f.hom ≫ g.hom) ◁ h.lax ≫ eqToHom (((congrArg (· ≫ D.act ≫ h.hom)
          (T.map_comp f.hom g.hom)).trans (Bicategory.Strict.assoc (T.map f.hom)
          (T.map g.hom) (D.act ≫ h.hom))).trans
          (assoc4 (T.map f.hom) (T.map g.hom) D.act h.hom).symm) ≫
        (T.map f.hom ◁ g.lax) ▷ h.hom ≫ eqToHom (congrArg (· ≫ h.hom)
          (Bicategory.Strict.assoc (T.map f.hom) C.act g.hom).symm) ≫
        (f.lax ▷ g.hom) ▷ h.hom) := by
    refine (comp_lax_heq (f.comp g) h).trans (heq_comp_eqToHom_both _ _ rfl rfl
      (congrArg (· ≫ h.hom) (Bicategory.Strict.assoc A.act f.hom g.hom).symm) HEq.rfl ?_)
    have hcomp := heq_whiskerRight (by rw [comp_hom, T.map_comp, Bicategory.Strict.assoc])
      (by rw [comp_hom]; exact (Bicategory.Strict.assoc A.act f.hom g.hom).symm)
      (comp_lax_heq f g) (g₁ := h.hom) rfl
    simp only [Bicategory.comp_whiskerRight, eqToHom_whiskerRight] at hcomp; exact hcomp
  have hR : HEq (f.comp (g.comp h)).lax
      (T.map f.hom ◁ (T.map g.hom ◁ h.lax) ≫ eqToHom (congrArg (T.map f.hom ≫ ·)
          (Bicategory.Strict.assoc (T.map g.hom) D.act h.hom).symm) ≫
        T.map f.hom ◁ (g.lax ▷ h.hom) ≫ eqToHom ((congrArg (T.map f.hom ≫ ·)
          (Bicategory.Strict.assoc C.act g.hom h.hom)).trans
          (Bicategory.Strict.assoc (T.map f.hom) C.act (g.hom ≫ h.hom)).symm) ≫
        f.lax ▷ (g.hom ≫ h.hom)) := by
    have hwl := heq_whiskerLeft (f₁ := T.map f.hom) rfl
      (by rw [comp_hom, T.map_comp, Bicategory.Strict.assoc])
      (by rw [comp_hom]; exact (Bicategory.Strict.assoc C.act g.hom h.hom).symm)
      (comp_lax_heq g h)
    simp only [Bicategory.whiskerLeft_comp, whiskerLeft_eqToHom] at hwl
    refine (comp_lax_heq f (g.comp h)).trans ((heq_comp_eqToHom_both _
      ((congrArg (T.map f.hom ≫ ·) (Bicategory.Strict.assoc C.act g.hom h.hom)).trans
        (Bicategory.Strict.assoc (T.map f.hom) C.act (g.hom ≫ h.hom)).symm)
      (by rw [comp_hom, T.map_comp, Bicategory.Strict.assoc])
      (congrArg (T.map f.hom ≫ ·) (Bicategory.Strict.assoc C.act g.hom h.hom)).symm
      rfl hwl (heq_whiskerRight rfl rfl HEq.rfl (comp_hom g h))).trans ?_)
    exact heq_of_eq (by simp only [Category.assoc])
  refine hL.trans ((heq_comp_eqToHom_both _ _ (by rw [T.map_comp, Bicategory.Strict.assoc])
    (by rw [T.map_comp, Bicategory.Strict.assoc]) (Bicategory.Strict.assoc _ _ _)
    ((heq_whiskerLeft (T.map_comp f.hom g.hom) rfl rfl HEq.rfl).trans
      (heq_comp_whiskerLeft (T.map f.hom) (T.map g.hom) h.lax)) ?_).trans hR.symm)
  exact heq_comp_eqToHom_both _ _ (Bicategory.Strict.assoc (T.map f.hom) (T.map g.hom ≫ D.act) _)
    (Bicategory.Strict.assoc (T.map f.hom) (C.act ≫ g.hom) h.hom)
    (Bicategory.Strict.assoc (A.act ≫ f.hom) g.hom h.hom)
    (heq_whisker_assoc (T.map f.hom) g.lax h.hom) (heq_whiskerRight_comp f.lax g.hom h.hom).symm

/-- A $2$-morphism between lax morphisms `f g : LaxHom A C` is a $2$-cell `cell₂ : f.hom ⟶ g.hom`
compatible with the lax $2$-cells `f.lax` and `g.lax`. -/
structure Hom₂ {A C : T.PseudoAlgebra} (f g : LaxHom A C) where
  /-- Underlying $2$-morphism `f.hom ⟶ g.hom` in `B`. -/
  cell₂ : f.hom ⟶ g.hom
  /-- Compatibility with `f.lax` and `g.lax`. -/
  comm : T.map₂ cell₂ ▷ C.act ≫ g.lax = f.lax ≫ A.act ◁ cell₂

namespace Hom₂

attribute [reassoc (attr := simp)] comm

/-- Extensionality for $2$-morphisms of lax morphisms. -/
@[ext]
theorem ext {A C : T.PseudoAlgebra} {f g : LaxHom A C} {α β : Hom₂ f g}
    (h : α.cell₂ = β.cell₂) : α = β := by
  cases α; cases β; subst h; rfl

/-- Identity $2$-morphism on a lax morphism. -/
@[expose]
def id {A C : T.PseudoAlgebra} (f : LaxHom A C) : Hom₂ f f where
  cell₂ := 𝟙 f.hom
  comm := by rw [T.map₂_id, Bicategory.id_whiskerRight, Bicategory.whiskerLeft_id,
    Category.id_comp, Category.comp_id]

/-- Vertical composition of $2$-morphisms of lax morphisms. -/
@[expose]
def comp {A C : T.PseudoAlgebra} {f g h : LaxHom A C}
    (α : Hom₂ f g) (β : Hom₂ g h) : Hom₂ f h where
  cell₂ := α.cell₂ ≫ β.cell₂
  comm := by
    rw [T.map₂_comp, Bicategory.comp_whiskerRight, Category.assoc, β.comm,
      ← Category.assoc, α.comm, Category.assoc, Bicategory.whiskerLeft_comp]

end Hom₂

/-- Category structure on `LaxHom A C` with `Hom₂` as morphisms. -/
instance instCategory {A C : T.PseudoAlgebra} : Category.{w₁, max v₁ w₁} (LaxHom A C) where
  Hom f g := Hom₂ f g
  id f := Hom₂.id f
  comp α β := Hom₂.comp α β
  id_comp _ := Hom₂.ext (Category.id_comp _)
  comp_id _ := Hom₂.ext (Category.comp_id _)
  assoc _ _ _ := Hom₂.ext (Category.assoc _ _ _)

/-- Underlying $2$-cell of the identity $2$-morphism in `LaxHom A C`. -/
@[simp, grind =]
theorem id_cell₂ {A C : T.PseudoAlgebra} (f : LaxHom A C) :
    (𝟙 f : f ⟶ f).cell₂ = 𝟙 f.hom := rfl

/-- Underlying $2$-cell of vertical composition in `LaxHom A C`. -/
@[simp, grind =]
theorem comp_cell₂ {A C : T.PseudoAlgebra} {f g h : LaxHom A C} (α : f ⟶ g) (β : g ⟶ h) :
    (α ≫ β).cell₂ = α.cell₂ ≫ β.cell₂ := rfl

/-- Underlying $2$-cell of `eqToHom` between equal lax morphisms. -/
@[simp]
theorem eqToHom_cell₂ {A C : T.PseudoAlgebra} {f g : LaxHom A C} (p : f = g) :
    (eqToHom p).cell₂ = eqToHom (congrArg LaxHom.hom p) := by
  subst p; rfl

/-- Left whiskering of a $2$-morphism between lax morphisms by a lax morphism. -/
@[expose]
def whiskerLeft {A C D : T.PseudoAlgebra} (f : LaxHom A C) {g h : LaxHom C D} (α : g ⟶ h) :
    f.comp g ⟶ f.comp h where
  cell₂ := f.hom ◁ α.cell₂
  comm := by
    apply eq_of_heq
    refine HEq.trans ?_ (HEq.symm (?_ : HEq _ (T.map f.hom ◁ g.lax ≫
        eqToHom (Bicategory.Strict.assoc (T.map f.hom) C.act g.hom).symm ≫
        f.lax ▷ g.hom ≫ (A.act ≫ f.hom) ◁ α.cell₂)))
    · have hL := heq_comp (by rw [T.map_comp, Bicategory.Strict.assoc])
        (by rw [T.map_comp, Bicategory.Strict.assoc])
        (Bicategory.Strict.assoc A.act f.hom h.hom).symm
        ((heq_whiskerRight (T.map_comp f.hom g.hom) (T.map_comp f.hom h.hom)
          (T.heq_map₂_whiskerLeft f.hom α.cell₂) rfl).trans
          (heq_whisker_assoc (T.map f.hom) (T.map₂ α.cell₂) D.act)) (comp_lax_heq f h)
      have hmid : HEq (T.map f.hom ◁ (T.map₂ α.cell₂ ▷ D.act) ≫ T.map f.hom ◁ h.lax)
          (T.map f.hom ◁ g.lax ≫ T.map f.hom ◁ (C.act ◁ α.cell₂)) :=
        heq_of_eq (by rw [← Bicategory.whiskerLeft_comp, α.comm, Bicategory.whiskerLeft_comp])
      refine (hL.trans (heq_of_eq (Category.assoc _ _ _).symm)).trans
        ((heq_comp rfl rfl rfl hmid HEq.rfl).trans ?_)
      simp only [Category.assoc]
      refine heq_comp rfl rfl rfl HEq.rfl (heq_eqToHom_left_target _ ?_)
      exact (heq_comp_eqToHom_comp _ (Bicategory.Strict.assoc (T.map f.hom) C.act g.hom).symm
        (Bicategory.Strict.assoc (T.map f.hom) C.act h.hom).symm rfl
        (heq_comp_whiskerLeft (T.map f.hom) C.act α.cell₂).symm HEq.rfl).trans
        (heq_of_eq (Bicategory.whisker_exchange f.lax α.cell₂))
    · exact (heq_comp (by rw [comp_hom, T.map_comp, Bicategory.Strict.assoc])
        (Bicategory.Strict.assoc A.act f.hom g.hom).symm
        (Bicategory.Strict.assoc A.act f.hom h.hom).symm
        (comp_lax_heq f g) (heq_comp_whiskerLeft A.act f.hom α.cell₂).symm).trans
        (heq_of_eq (by simp only [Category.assoc]))

/-- Underlying $2$-cell of `LaxHom.whiskerLeft`. -/
@[simp, grind =]
theorem whiskerLeft_cell₂ {A C D : T.PseudoAlgebra} (f : LaxHom A C) {g h : LaxHom C D}
    (α : g ⟶ h) : (whiskerLeft f α).cell₂ = f.hom ◁ α.cell₂ := rfl

/-- Right whiskering of a $2$-morphism between lax morphisms by a lax morphism. -/
@[expose]
def whiskerRight {A C D : T.PseudoAlgebra} {f g : LaxHom A C} (α : f ⟶ g) (h : LaxHom C D) :
    f.comp h ⟶ g.comp h where
  cell₂ := α.cell₂ ▷ h.hom
  comm := by
    apply eq_of_heq
    refine HEq.trans ?_ (HEq.symm (?_ : HEq _ (T.map f.hom ◁ h.lax ≫
        eqToHom (Bicategory.Strict.assoc (T.map f.hom) C.act h.hom).symm ≫
        (f.lax ≫ A.act ◁ α.cell₂) ▷ h.hom)))
    · have hL := heq_comp (by rw [T.map_comp, Bicategory.Strict.assoc])
        (by rw [T.map_comp, Bicategory.Strict.assoc])
        (Bicategory.Strict.assoc A.act g.hom h.hom).symm
        ((heq_whiskerRight (T.map_comp f.hom h.hom) (T.map_comp g.hom h.hom)
          (T.heq_map₂_whiskerRight α.cell₂ h.hom) rfl).trans
          (heq_whiskerRight_comp (T.map₂ α.cell₂) (T.map h.hom) D.act).symm)
        (comp_lax_heq g h)
      have hex : T.map₂ α.cell₂ ▷ (T.map h.hom ≫ D.act) ≫ T.map g.hom ◁ h.lax =
          T.map f.hom ◁ h.lax ≫ T.map₂ α.cell₂ ▷ (C.act ≫ h.hom) :=
        (Bicategory.whisker_exchange (T.map₂ α.cell₂) h.lax).symm
      refine (hL.trans (heq_of_eq (Category.assoc _ _ _).symm)).trans
        ((heq_comp rfl rfl rfl (heq_of_eq hex) HEq.rfl).trans ?_)
      simp only [Category.assoc, Bicategory.comp_whiskerRight]
      refine heq_comp rfl rfl rfl HEq.rfl (heq_eqToHom_left_target _ ?_)
      exact (heq_comp_eqToHom_comp _ (Bicategory.Strict.assoc (T.map f.hom) C.act h.hom).symm
        (Bicategory.Strict.assoc (T.map g.hom) C.act h.hom).symm rfl
        (heq_whiskerRight_comp (T.map₂ α.cell₂) C.act h.hom) HEq.rfl).trans
        (heq_of_eq (by
          simpa only [Bicategory.comp_whiskerRight] using congrArg (· ▷ h.hom) α.comm))
    · exact (heq_comp (by rw [comp_hom, T.map_comp, Bicategory.Strict.assoc])
        (Bicategory.Strict.assoc A.act f.hom h.hom).symm
        (Bicategory.Strict.assoc A.act g.hom h.hom).symm
        (comp_lax_heq f h) (heq_whisker_assoc A.act α.cell₂ h.hom).symm).trans
        (heq_of_eq (by simp only [Category.assoc]; rw [← Bicategory.comp_whiskerRight]))

/-- Underlying $2$-cell of `LaxHom.whiskerRight`. -/
@[simp, grind =]
theorem whiskerRight_cell₂ {A C D : T.PseudoAlgebra} {f g : LaxHom A C} (α : f ⟶ g)
    (h : LaxHom C D) : (whiskerRight α h).cell₂ = α.cell₂ ▷ h.hom := rfl

/-- Horizontal composition of $2$-morphisms between lax morphisms. -/
@[expose]
def hcomp {A C D : T.PseudoAlgebra} {f₁ f₂ : LaxHom A C} {g₁ g₂ : LaxHom C D}
    (α : f₁ ⟶ f₂) (β : g₁ ⟶ g₂) : f₁.comp g₁ ⟶ f₂.comp g₂ :=
  whiskerRight α g₁ ≫ whiskerLeft f₂ β

/-- Underlying $2$-cell of `LaxHom.hcomp`. -/
@[simp, grind =]
theorem hcomp_cell₂ {A C D : T.PseudoAlgebra} {f₁ f₂ : LaxHom A C} {g₁ g₂ : LaxHom C D}
    (α : f₁ ⟶ f₂) (β : g₁ ⟶ g₂) :
    (hcomp α β).cell₂ = α.cell₂ ▷ g₁.hom ≫ f₂.hom ◁ β.cell₂ := rfl

/-- Alternative factorization of horizontal composition of $2$-morphisms via interchange. -/
theorem hcomp_eq {A C D : T.PseudoAlgebra} {f₁ f₂ : LaxHom A C} {g₁ g₂ : LaxHom C D}
    (α : f₁ ⟶ f₂) (β : g₁ ⟶ g₂) :
    hcomp α β = whiskerLeft f₁ β ≫ whiskerRight α g₂ :=
  Hom₂.ext (Bicategory.whisker_exchange α.cell₂ β.cell₂).symm

end LaxHom

end LaxHom

/-! ### Strict Bicategory of Pseudo-Algebras and Forgetful Strict Pseudofunctor -/

namespace PseudoAlgebra

section Bicategory

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] [Bicategory.Strict B] {T : TwoMonad B}

/-- Strict bicategory structure on `T.PseudoAlgebra` with lax morphisms as $1$-cells and
`LaxHom.Hom₂` as $2$-cells. -/
instance instBicategory : Bicategory.{w₁, max v₁ w₁} T.PseudoAlgebra where
  Hom A C := T.LaxHom A C
  id A := LaxHom.id A
  comp f g := f.comp g
  homCategory _ _ := LaxHom.instCategory
  whiskerLeft f _ _ α := LaxHom.whiskerLeft f α
  whiskerRight α h := LaxHom.whiskerRight α h
  associator f g h := eqToIso (LaxHom.comp_assoc f g h)
  leftUnitor f := eqToIso (LaxHom.id_comp f)
  rightUnitor f := eqToIso (LaxHom.comp_id f)
  whiskerLeft_id f g := LaxHom.Hom₂.ext (Bicategory.whiskerLeft_id f.hom g.hom)
  whiskerLeft_comp f g h i η θ :=
    LaxHom.Hom₂.ext (Bicategory.whiskerLeft_comp f.hom η.cell₂ θ.cell₂)
  id_whiskerLeft {A C f g} η := LaxHom.Hom₂.ext <| by
    simp only [LaxHom.comp_cell₂, LaxHom.whiskerLeft_cell₂, LaxHom.id_hom, eqToIso.hom,
      eqToIso.inv, LaxHom.eqToHom_cell₂]
    exact (Bicategory.id_whiskerLeft η.cell₂).trans
      (by simp [Bicategory.Strict.leftUnitor_eqToIso])
  comp_whiskerLeft {a b c d} f g {h h'} η := LaxHom.Hom₂.ext <| by
    simp only [LaxHom.comp_cell₂, LaxHom.whiskerLeft_cell₂, LaxHom.comp_hom, eqToIso.hom,
      eqToIso.inv, LaxHom.eqToHom_cell₂]
    exact (Bicategory.comp_whiskerLeft f.hom g.hom η.cell₂).trans
      (by simp [Bicategory.Strict.associator_eqToIso])
  id_whiskerRight f g := LaxHom.Hom₂.ext (Bicategory.id_whiskerRight f.hom g.hom)
  comp_whiskerRight η θ i := LaxHom.Hom₂.ext (Bicategory.comp_whiskerRight η.cell₂ θ.cell₂ i.hom)
  whiskerRight_id {A C f g} η := LaxHom.Hom₂.ext <| by
    simp only [LaxHom.comp_cell₂, LaxHom.whiskerRight_cell₂, LaxHom.id_hom, eqToIso.hom,
      eqToIso.inv, LaxHom.eqToHom_cell₂]
    exact (Bicategory.whiskerRight_id η.cell₂).trans
      (by simp [Bicategory.Strict.rightUnitor_eqToIso])
  whiskerRight_comp η g h := LaxHom.Hom₂.ext <| by
    simp only [LaxHom.comp_cell₂, LaxHom.whiskerRight_cell₂, LaxHom.comp_hom, eqToIso.hom,
      eqToIso.inv, LaxHom.eqToHom_cell₂]
    exact (Bicategory.whiskerRight_comp η.cell₂ g.hom h.hom).trans
      (by simp [Bicategory.Strict.associator_eqToIso])
  whisker_assoc {a b c d} f {g g'} η h := LaxHom.Hom₂.ext <| by
    simp only [LaxHom.comp_cell₂, LaxHom.whiskerRight_cell₂, LaxHom.whiskerLeft_cell₂,
      eqToIso.hom, eqToIso.inv, LaxHom.eqToHom_cell₂]
    exact (Bicategory.whisker_assoc f.hom η.cell₂ h.hom).trans
      (by simp [Bicategory.Strict.associator_eqToIso])
  whisker_exchange η θ := LaxHom.Hom₂.ext (Bicategory.whisker_exchange η.cell₂ θ.cell₂)
  pentagon f g h i := LaxHom.Hom₂.ext <| by
    simp only [LaxHom.eqToHom_cell₂, eqToIso.hom, LaxHom.whiskerRight_cell₂,
      LaxHom.whiskerLeft_cell₂, LaxHom.comp_cell₂]
    erw [Bicategory.eqToHom_whiskerRight, Bicategory.whiskerLeft_eqToHom, eqToHom_trans,
      eqToHom_trans, eqToHom_trans]
  triangle f g := LaxHom.Hom₂.ext <| by
    simp only [LaxHom.eqToHom_cell₂, eqToIso.hom, LaxHom.whiskerRight_cell₂,
      LaxHom.whiskerLeft_cell₂, LaxHom.comp_cell₂]
    erw [Bicategory.whiskerLeft_eqToHom, Bicategory.eqToHom_whiskerRight, eqToHom_trans]; rfl

/-- The bicategory `T.PseudoAlgebra` of pseudo-algebras, lax morphisms, and $2$-cells is
strict. -/
instance instStrictBicategory : Bicategory.Strict T.PseudoAlgebra where
  id_comp f := LaxHom.id_comp f
  comp_id f := LaxHom.comp_id f
  assoc f g h := LaxHom.comp_assoc f g h
  leftUnitor_eqToIso _ := rfl
  rightUnitor_eqToIso _ := rfl
  associator_eqToIso _ _ _ := rfl

/-- The strict forgetful pseudofunctor from `T.PseudoAlgebra` to `B`. -/
@[expose]
def forget (T : TwoMonad B) : StrictPseudofunctor T.PseudoAlgebra B :=
  StrictPseudofunctor.mk''
    { obj := fun A ↦ A.carrier, map := fun f ↦ f.hom, map₂ := fun α ↦ α.cell₂
      map₂_id := fun _ ↦ rfl, map₂_comp := fun _ _ ↦ rfl
      map_id := fun _ ↦ rfl, map_comp := fun _ _ ↦ rfl
      map₂_whisker_left := fun f _ _ η ↦ by
        change f.hom ◁ η.cell₂ = eqToHom rfl ≫ f.hom ◁ η.cell₂ ≫ eqToHom rfl; simp
      map₂_whisker_right := fun η g ↦ by
        change η.cell₂ ▷ g.hom = eqToHom rfl ≫ η.cell₂ ▷ g.hom ≫ eqToHom rfl; simp }

/-- Object action of the forgetful strict pseudofunctor `PseudoAlgebra.forget`. -/
@[simp, grind =]
theorem forget_obj (A : T.PseudoAlgebra) : (forget T).obj A = A.carrier := rfl

/-- $1$-morphism action of the forgetful strict pseudofunctor `PseudoAlgebra.forget`. -/
@[simp, grind =]
theorem forget_map {A C : T.PseudoAlgebra} (f : A ⟶ C) : (forget T).map f = f.hom := rfl

/-- $2$-morphism action of the forgetful strict pseudofunctor `PseudoAlgebra.forget`. -/
@[simp, grind =]
theorem forget_map₂ {A C : T.PseudoAlgebra} {f g : A ⟶ C} (α : f ⟶ g) :
    (forget T).map₂ α = α.cell₂ := rfl

end Bicategory

end PseudoAlgebra

/-! ### Identity 2-Monad Classification and Concrete Cat Witnesses -/

section IdMonadTheorems

/-- Every pseudo-algebra for the identity $2$-monad `TwoMonad.id B` carries a $2$-isomorphism
between the identity $1$-morphism `𝟙 A.carrier` and its action `A.act`. -/
@[expose]
def PseudoAlgebra.idUnitIsoAct {B : Type u₁} [Bicategory.{w₁, v₁} B] [Bicategory.Strict B]
    (A : (TwoMonad.id B).PseudoAlgebra) : 𝟙 A.carrier ≅ A.act :=
  A.unit ≪≫ eqToIso (Bicategory.Strict.id_comp A.act)

/-- A strict algebra for the identity $2$-monad `TwoMonad.id B` has an invertible action
$1$-morphism. -/
theorem PseudoAlgebra.id_isIso_act_of_strict {B : Type u₁} [Bicategory.{w₁, v₁} B]
    [Bicategory.Strict B] (A : (TwoMonad.id B).PseudoAlgebra)
    (hstrict : (TwoMonad.id B).η.app A.carrier ≫ A.act = 𝟙 A.carrier) : IsIso A.act := by
  have h : A.act = 𝟙 A.carrier := (Bicategory.Strict.id_comp A.act).symm.trans hstrict
  rw [h]; change IsIso (𝟙 A.carrier); infer_instance

private lemma codiscrete_hom₂_subsingleton {D : Cat.{0, 0}} {A : Type}
    {F G : D ⟶ Cat.of (Codiscrete A)} (α β : F ⟶ G) : α = β := by
  apply Cat.Hom₂.ext; ext x
  let u := Codiscrete.uniqueHom (A := A) (F.toFunctor.obj x) (G.toFunctor.obj x)
  exact (u.uniq (α.toNatTrans.app x)).trans (u.uniq (β.toNatTrans.app x)).symm

/-- A pseudo-algebra for `TwoMonad.id Cat.{0, 0}` on the codiscrete category `Codiscrete (Fin 2)`
whose action functor is constant at `0`. -/
def codiscreteConstPseudoAlgebra : (TwoMonad.id Cat.{0, 0}).PseudoAlgebra where
  carrier := Cat.of (Codiscrete (Fin 2))
  act := (Codiscrete.functorOfFun (fun _ : Fin 2 ↦ (0 : Fin 2))).toCatHom
  unit := Cat.Hom.isoMk (Codiscrete.natIso :
    Cat.Hom.toFunctor (𝟙 (Cat.of (Codiscrete (Fin 2)))) ≅ _)
  mul := Cat.Hom.isoMk (Codiscrete.natIso :
    ((Codiscrete.functorOfFun (fun _ : Fin 2 ↦ (0 : Fin 2))).toCatHom ≫
      (Codiscrete.functorOfFun (fun _ : Fin 2 ↦ (0 : Fin 2))).toCatHom).toFunctor ≅ _)
  unit_left_coherence := codiscrete_hom₂_subsingleton _ _
  unit_right_coherence := codiscrete_hom₂_subsingleton _ _
  assoc_coherence := codiscrete_hom₂_subsingleton _ _

/-- The constant-`0` action functor of `codiscreteConstPseudoAlgebra` is not strictly invertible
in `Cat.{0, 0}`, refuting `∀ A, IsIso A.act` for `TwoMonad.id Cat.{0, 0}`. -/
theorem not_isIso_codiscreteConstPseudoAlgebra_act :
    ¬ IsIso codiscreteConstPseudoAlgebra.act := by
  rintro ⟨⟨g, _, hg⟩⟩
  have h1 := congrArg (fun (f : Cat.of (Codiscrete (Fin 2)) ⟶ Cat.of (Codiscrete (Fin 2))) ↦
    (f.toFunctor.obj (Codiscrete.mk 1)).as)
    (hg : g ≫ codiscreteConstPseudoAlgebra.act = 𝟙 _)
  change (0 : Fin 2) = 1 at h1; exact absurd h1 (by decide)

/-- Sharpness refutation: not every pseudo-algebra for `TwoMonad.id Cat.{0, 0}` has a strictly
invertible $1$-morphism action (only an internal $2$-isomorphism `𝟙 carrier ≅ act`). -/
theorem not_forall_isIso_act_id_cat :
    ¬ ∀ A : (TwoMonad.id Cat.{0, 0}).PseudoAlgebra, IsIso A.act :=
  fun h ↦ not_isIso_codiscreteConstPseudoAlgebra_act (h codiscreteConstPseudoAlgebra)

/-- A pseudo-algebra for `TwoMonad.id Cat.{0, 0}` on `Codiscrete (Fin 2)` whose action functor
swaps `0` and `1`: it is strictly invertible (`IsIso act`), yet `act ≠ 𝟙 carrier`. -/
def codiscreteSwapPseudoAlgebra : (TwoMonad.id Cat.{0, 0}).PseudoAlgebra where
  carrier := Cat.of (Codiscrete (Fin 2))
  act := (Codiscrete.functorOfFun (Equiv.swap (0 : Fin 2) 1)).toCatHom
  unit := Cat.Hom.isoMk (Codiscrete.natIso :
    Cat.Hom.toFunctor (𝟙 (Cat.of (Codiscrete (Fin 2)))) ≅ _)
  mul := Cat.Hom.isoMk (Codiscrete.natIso :
    ((Codiscrete.functorOfFun (Equiv.swap (0 : Fin 2) 1)).toCatHom ≫
      (Codiscrete.functorOfFun (Equiv.swap (0 : Fin 2) 1)).toCatHom).toFunctor ≅ _)
  unit_left_coherence := codiscrete_hom₂_subsingleton _ _
  unit_right_coherence := codiscrete_hom₂_subsingleton _ _
  assoc_coherence := codiscrete_hom₂_subsingleton _ _

/-- The swap action functor of `codiscreteSwapPseudoAlgebra` is strictly invertible in
`Cat.{0, 0}`. -/
theorem isIso_codiscreteSwapPseudoAlgebra_act : IsIso codiscreteSwapPseudoAlgebra.act := by
  refine ⟨⟨codiscreteSwapPseudoAlgebra.act, ?_, ?_⟩⟩ <;>
  · refine Cat.ext (Functor.ext
      (fun x ↦ congrArg Codiscrete.mk (Equiv.swap_apply_self (0 : Fin 2) 1 x.as)) fun x y _ ↦ ?_)
    let u := Codiscrete.uniqueHom (A := Fin 2)
      ((codiscreteSwapPseudoAlgebra.act ≫ codiscreteSwapPseudoAlgebra.act).toFunctor.obj x)
      ((codiscreteSwapPseudoAlgebra.act ≫ codiscreteSwapPseudoAlgebra.act).toFunctor.obj y)
    exact (u.uniq _).trans (u.uniq _).symm

/-- The swap action functor of `codiscreteSwapPseudoAlgebra` is not equal to the identity
functor. -/
theorem codiscreteSwapPseudoAlgebra_act_ne_id :
    codiscreteSwapPseudoAlgebra.act ≠ 𝟙 codiscreteSwapPseudoAlgebra.carrier := by
  intro h
  have h0 := congrArg (fun (f : Cat.of (Codiscrete (Fin 2)) ⟶ Cat.of (Codiscrete (Fin 2))) ↦
    (f.toFunctor.obj (Codiscrete.mk 0)).as) (h : codiscreteSwapPseudoAlgebra.act = 𝟙 _)
  change (1 : Fin 2) = 0 at h0; exact absurd h0 (by decide)

private def singleObjIntAut (n : ℤ) :
    (𝟭 (SingleObj (Multiplicative ℤ))) ≅ (𝟭 (SingleObj (Multiplicative ℤ))) where
  hom := { app := fun _ ↦ Multiplicative.ofAdd n, naturality := fun {_ _} f ↦ (by
    simp only [Functor.id_obj, Functor.id_map, SingleObj.comp_as_mul]
    exact mul_comm (G := Multiplicative ℤ) _ f) }
  inv := { app := fun _ ↦ Multiplicative.ofAdd (-n), naturality := fun {_ _} f ↦ (by
    simp only [Functor.id_obj, Functor.id_map, SingleObj.comp_as_mul]
    exact mul_comm (G := Multiplicative ℤ) _ f) }
  hom_inv_id := by
    ext; simp only [NatTrans.comp_app, NatTrans.id_app, SingleObj.comp_as_mul, SingleObj.id_as_one]
    exact (ofAdd_add (-n) n).symm.trans (by rw [neg_add_cancel, ofAdd_zero])
  inv_hom_id := by
    ext; simp only [NatTrans.comp_app, NatTrans.id_app, SingleObj.comp_as_mul, SingleObj.id_as_one]
    exact (ofAdd_add n (-n)).symm.trans (by rw [add_neg_cancel, ofAdd_zero])

/-- A nontrivial pseudo-algebra for `TwoMonad.id Cat.{0, 0}` on the one-object category
`SingleObj (Multiplicative ℤ)` with identity action functor, unit $2$-isomorphism `+1`, and
multiplication $2$-isomorphism `-1`. -/
def singleObjIntPseudoAlgebra : (TwoMonad.id Cat.{0, 0}).PseudoAlgebra where
  carrier := Cat.of (SingleObj (Multiplicative ℤ))
  act := 𝟙 (Cat.of (SingleObj (Multiplicative ℤ)))
  unit := Cat.Hom.isoMk (singleObjIntAut 1)
  mul := Cat.Hom.isoMk (singleObjIntAut (-1))
  unit_left_coherence := by apply Cat.Hom₂.ext; ext x; rfl
  unit_right_coherence := by apply Cat.Hom₂.ext; ext x; rfl
  assoc_coherence := by apply Cat.Hom₂.ext; ext x; rfl

/-- The action functor of `singleObjIntPseudoAlgebra` equals the identity $1$-morphism. -/
theorem singleObjIntPseudoAlgebra_act :
    singleObjIntPseudoAlgebra.act = 𝟙 singleObjIntPseudoAlgebra.carrier := by rfl

/-- The strict pseudo-algebra on `SingleObj (Multiplicative ℤ)` with trivial action, unit `0`, and
multiplication `0`. -/
def singleObjIntZeroPseudoAlgebra : (TwoMonad.id Cat.{0, 0}).PseudoAlgebra :=
  PseudoAlgebra.ofStrict (Cat.of (SingleObj (Multiplicative ℤ)))
    (𝟙 (Cat.of (SingleObj (Multiplicative ℤ))))
    (Bicategory.Strict.id_comp _) (Bicategory.Strict.id_comp _)

/-- `singleObjIntZeroPseudoAlgebra` and `singleObjIntPseudoAlgebra` have the same carrier. -/
theorem singleObjIntZeroPseudoAlgebra_carrier :
    singleObjIntZeroPseudoAlgebra.carrier = singleObjIntPseudoAlgebra.carrier := by rfl

/-- The action functor of `singleObjIntZeroPseudoAlgebra` equals the identity $1$-morphism. -/
theorem singleObjIntZeroPseudoAlgebra_act :
    singleObjIntZeroPseudoAlgebra.act = 𝟙 singleObjIntZeroPseudoAlgebra.carrier := by rfl

private lemma singleObjInt_ne_one {e : Multiplicative ℤ}
    (hl : e = Multiplicative.ofAdd (1 : ℤ)) (hr : e = 1) : False := by
  have h1 : (1 : ℤ) = 0 := Multiplicative.ofAdd.injective (hl.symm.trans hr); omega

/-- The unit $2$-isomorphism of `singleObjIntPseudoAlgebra` is not the identity $2$-isomorphism
`Iso.refl (𝟙 _)`. -/
theorem singleObjIntPseudoAlgebra_unit_ne_refl :
    PseudoAlgebra.idUnitIsoAct singleObjIntPseudoAlgebra ≠
      eqToIso singleObjIntPseudoAlgebra_act.symm := by
  intro h
  have happ := congrArg (fun e ↦ (e.hom.toNatTrans.app (SingleObj.star (Multiplicative ℤ) :
    singleObjIntPseudoAlgebra.carrier) : Multiplicative ℤ)) h
  exact singleObjInt_ne_one rfl (happ.trans (by
    change (eqToHom singleObjIntPseudoAlgebra_act.symm).toNatTrans.app _ = _
    erw [Cat.eqToHom_app, eqToHom_refl]; rfl))

/-- The type of pseudo-algebras for `TwoMonad.id Cat.{0, 0}` is nontrivial. -/
instance instNontrivialPseudoAlgebraIdCat :
    Nontrivial (TwoMonad.id Cat.{0, 0}).PseudoAlgebra := by
  refine ⟨⟨singleObjIntPseudoAlgebra, singleObjIntZeroPseudoAlgebra, fun h ↦ ?_⟩⟩
  have hu : HEq singleObjIntPseudoAlgebra.unit singleObjIntZeroPseudoAlgebra.unit := by rw [h]
  have happ := congrArg (fun e ↦ (e.hom.toNatTrans.app (SingleObj.star (Multiplicative ℤ) :
    singleObjIntPseudoAlgebra.carrier) : Multiplicative ℤ)) (eq_of_heq hu)
  exact singleObjInt_ne_one rfl (happ.trans (by
    dsimp [singleObjIntZeroPseudoAlgebra, PseudoAlgebra.ofStrict]
    erw [Cat.eqToHom_app _ _ (Bicategory.Strict.id_comp _).symm, eqToHom_refl]; rfl))

/-- A lax morphism from `singleObjIntPseudoAlgebra` to `singleObjIntZeroPseudoAlgebra` with
identity underlying functor and non-identity lax $2$-cell `+1`. -/
def singleObjIntNonIdLaxHom :
    LaxHom singleObjIntPseudoAlgebra singleObjIntZeroPseudoAlgebra where
  hom := 𝟙 (Cat.of (SingleObj (Multiplicative ℤ)))
  lax := (singleObjIntAut 1).hom.toCatHom₂
  unit_coh := by apply Cat.Hom₂.ext; ext x; rfl
  mul_coh := by apply Cat.Hom₂.ext; ext x; rfl

/-- The underlying $1$-morphism of `singleObjIntNonIdLaxHom` equals the transport of the
identity functor along `singleObjIntZeroPseudoAlgebra_carrier`. -/
theorem singleObjIntNonIdLaxHom_hom :
    singleObjIntNonIdLaxHom.hom = eqToHom singleObjIntZeroPseudoAlgebra_carrier.symm := by rfl

/-- The lax compatibility $2$-cell of `singleObjIntNonIdLaxHom` is not an equality-induced
identity $2$-cell. -/
theorem singleObjIntNonIdLaxHom_lax_ne_id :
    ¬ HEq singleObjIntNonIdLaxHom.lax (𝟙 singleObjIntPseudoAlgebra.act) := by
  intro h
  have hp : (TwoMonad.id Cat.{0, 0}).map singleObjIntNonIdLaxHom.hom ≫
      singleObjIntZeroPseudoAlgebra.act =
      singleObjIntPseudoAlgebra.act ≫ singleObjIntNonIdLaxHom.hom := rfl
  have hc : (TwoMonad.id Cat.{0, 0}).map singleObjIntNonIdLaxHom.hom ≫
      singleObjIntZeroPseudoAlgebra.act = singleObjIntPseudoAlgebra.act := by
    dsimp [singleObjIntZeroPseudoAlgebra, singleObjIntPseudoAlgebra, singleObjIntNonIdLaxHom]
    exact Bicategory.Strict.id_comp _
  have h' : singleObjIntNonIdLaxHom.lax = eqToHom hp :=
    eq_of_heq (h.trans (heq_eqToHom_id hp hc).symm)
  have happ := congrArg (fun α ↦ (α.toNatTrans.app (SingleObj.star (Multiplicative ℤ) :
    (TwoMonad.id Cat.{0, 0}).obj singleObjIntPseudoAlgebra.carrier) : Multiplicative ℤ)) h'
  exact singleObjInt_ne_one rfl (happ.trans (by erw [Cat.eqToHom_app, eqToHom_refl]; rfl))

/-- A non-identity $2$-cell on `singleObjIntNonIdLaxHom` in
`(TwoMonad.id Cat.{0, 0}).PseudoAlgebra`. -/
def singleObjIntNonIdHom₂ : singleObjIntNonIdLaxHom ⟶ singleObjIntNonIdLaxHom where
  cell₂ := (singleObjIntAut 1).hom.toCatHom₂
  comm := by apply Cat.Hom₂.ext; ext x; rfl

/-- The algebra $2$-cell `singleObjIntNonIdHom₂` is distinct from the identity $2$-cell on
`singleObjIntNonIdLaxHom`. -/
theorem singleObjIntNonIdHom₂_ne_id : singleObjIntNonIdHom₂ ≠ 𝟙 singleObjIntNonIdLaxHom := by
  intro h
  have happ := congrArg (fun (α : singleObjIntNonIdLaxHom ⟶ singleObjIntNonIdLaxHom) ↦
    (α.cell₂.toNatTrans.app (SingleObj.star (Multiplicative ℤ) :
      singleObjIntPseudoAlgebra.carrier) : Multiplicative ℤ)) h
  exact singleObjInt_ne_one rfl (happ.trans (by erw [Cat.Hom₂.id_app]; rfl))

end IdMonadTheorems

end TwoMonad

end CategoryTheory
