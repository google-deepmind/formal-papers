/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Order.Category.LinOrd
public import Mathlib.Order.Prod.Lex.Basic

import Mathlib.Order.Extension.Linear

/-!
# Szpilrajn's Separation and Order-Intersection Principle

This module develops Szpilrajn's one-step extension lemma, separation theorem, and
order-intersection theorem for partially ordered sets:

1. **One-step partial order extension**: given a partial order $r$ on $\alpha$ and elements
   $x, y \in \alpha$ with $\neg r(x, y)$, the relation `fun a b ↦ r a b ∨ (r a y ∧ r x b)`
   satisfies `IsPartialOrder α`, extends $r$, and relates $y$ to $x$.
2. **Unbundled and `LinearOrder` separation & intersection**: using `extend_partialOrder`, we prove
   that every non-related pair $x \not\le y$ is reversed in some linear extension
   (`Order.exists_isLinearOrder_extension_and_not_le`,
   `Order.exists_linearOrder_extension_and_not_le`), and that any partial order is the intersection
   of all its linear extensions (`Order.le_iff_forall_isLinearOrder_extension`,
   `Order.sInf_isLinearOrder_extension_eq`, `Order.le_iff_forall_linearOrder_extension`).
3. **Bundled `PartOrd` / `LinOrd` separation and order reflection**: categorical formulations via
   bijective morphisms into `PartOrd.of L` for `L : LinOrd.{u}`
   (`PartOrd.exists_linOrd_hom_bijective_and_not_le`,
   `PartOrd.le_iff_forall_linOrd_hom_bijective`, `PartOrd.le_iff_forall_linOrd_hom`), order
   reflection from factorization through linear extensions
   (`PartOrd.reflects_le_of_forall_factor`, `OrderHom.reflects_le_of_forall_factor`),
   and linearity from a single order-reflecting map into a linear order
   (`Order.isTotal_of_reflectsLe`, `Order.linearOrderOfReflectsLe`,
   `PartOrd.linearOrderOfReflectsLe`).
4. **Explicit examples and counterexample**: lexicographic `LinearOrder (Bool × Bool)` extensions
   ordering `(true, false)` and `(false, true)` oppositely whose intersection recovers the product
   partial order and leaves `(true, false)` and `(false, true)` incomparable, together with a
   counterexample on `Bool` showing that omitting `¬ r x y` breaks antisymmetry when adding
   `true ≤ false`.

## Main definitions

- `Order.linearOrderOfReflectsLe`, `PartOrd.linearOrderOfReflectsLe`: linear orders induced by an
  order-reflecting monotone map into a linear order.
- `Order.boolProdLexFst`, `Order.boolProdLexSnd`: lexicographic linear orders on `Bool × Bool`
  prioritizing the first and second coordinate, respectively.

## Main results

- `Order.isPartialOrder_or_and_of_not_rel`, `Order.le_or_and`, `Order.or_and_self`:
  one-step partial order extension adjoining $y \le x$ when $\neg r(x, y)$.
- `Order.exists_isLinearOrder_extension_and_not_le`,
  `Order.le_iff_forall_isLinearOrder_extension`, `Order.sInf_isLinearOrder_extension_eq`:
  unbundled Szpilrajn separation and order-intersection theorem.
- `Order.exists_linearOrder_extension_and_not_le`, `Order.le_iff_forall_linearOrder_extension`:
  bundled `LinearOrder α` separation and order-intersection theorem.
- `PartOrd.exists_linOrd_hom_bijective_and_not_le`,
  `PartOrd.le_iff_forall_linOrd_hom_bijective`, `PartOrd.le_iff_forall_linOrd_hom`,
  `PartOrd.reflects_le_of_forall_factor`, `OrderHom.reflects_le_of_forall_factor`:
  categorical `PartOrd`/`LinOrd` intersection and factorization order-reflection theorems.
- `Order.isTotal_of_reflectsLe`, `PartOrd.isTotal_of_reflectsLe`:
  totality from an order-reflecting monotone map into a linear order.
- `Order.boolProd_incomparable`, `Order.sInf_boolProdLex_eq`, `Order.not_sInf_boolProdLex_rel`,
  `Order.not_antisymm_bool_add_true_le_false`, `Order.not_isPartialOrder_bool_add_true_le_false`:
  explicit examples on `Bool × Bool` and a counterexample on `Bool`.

## References

- Edward Szpilrajn, *Sur l'extension de l'ordre partiel*, Fundamenta Mathematicae 16 (1930),
  386–389, `doi:10.4064/fm-16-1-386-389`
- Ben Dushnik and E. W. Miller, *Partially Ordered Sets*, American Journal of Mathematics 63
  (1941), `doi:10.2307/2371374`
- William T. Trotter, *Combinatorics and Partially Ordered Sets*, Johns Hopkins University Press,
  2001, `doi:10.56021/9780801844256`
- B. A. Davey and H. A. Priestley, *Introduction to Lattices and Order*, 2nd ed., Cambridge
  University Press, New York, 2002, ISBN `0-521-78451-4`, `doi:10.1017/cbo9780511809088`,
  `MR1902334`
* Calin Tataru, *Partial orders are the free conservative cocompletion of total orders*,
  arXiv:2404.12924 (2024) (source licensed under CC BY 4.0).
-/

public section

open CategoryTheory

universe u v

/-- Private wrapper type isolating a linear order extension on `α` from any preexisting
`PartialOrder α` instance during typeclass synthesis. -/
private def Order.LinearWrap (α : Type u) : Type u :=
  α

namespace Order

section OneStepExtension

/-- Extending a partial order `r` on `α` by `fun a b ↦ r a b ∨ (r a y ∧ r x b)` yields a
partial order whenever `¬ r x y`. -/
theorem isPartialOrder_or_and_of_not_rel {α : Type*} (r : α → α → Prop) [IsPartialOrder α r]
    {x y : α} (hxy : ¬ r x y) :
    IsPartialOrder α (fun a b ↦ r a b ∨ (r a y ∧ r x b)) where
  refl a := Or.inl (refl a)
  trans := by
    rintro a b c (hab | ⟨hay, hxb⟩) (hbc | ⟨hby, hxc⟩)
    · exact Or.inl (_root_.trans hab hbc)
    · exact Or.inr ⟨_root_.trans hab hby, hxc⟩
    · exact Or.inr ⟨hay, _root_.trans hxb hbc⟩
    · exact Or.inr ⟨hay, hxc⟩
  antisymm := by
    rintro a b (hab | ⟨hay, hxb⟩) (hba | ⟨hby, hxa⟩)
    · exact antisymm hab hba
    · exact False.elim (hxy (_root_.trans hxa (_root_.trans hab hby)))
    · exact False.elim (hxy (_root_.trans hxb (_root_.trans hba hay)))
    · exact False.elim (hxy (_root_.trans hxb hby))

/-- The one-step relation `fun a b ↦ r a b ∨ (r a y ∧ r x b)` extends `r`. -/
theorem le_or_and {α : Type*} (r : α → α → Prop) (x y : α) :
    r ≤ fun a b ↦ r a b ∨ (r a y ∧ r x b) :=
  fun _ _ h ↦ Or.inl h

/-- Whenever `r` is reflexive, the one-step extension `fun a b ↦ r a b ∨ (r a y ∧ r x b)`
relates `y` to `x`. -/
theorem or_and_self {α : Type*} (r : α → α → Prop) [Std.Refl r] (x y : α) :
    (fun a b ↦ r a b ∨ (r a y ∧ r x b)) y x :=
  Or.inr ⟨refl y, refl x⟩

end OneStepExtension

section UnbundledIntersection

/-- **Szpilrajn's separation theorem** (unbundled): given a partial order `r` on `α` and elements
`x, y : α` with `¬ r x y`, there exists a linear order `s` on `α` extending `r` such that `s y x`
and `¬ s x y`. -/
theorem exists_isLinearOrder_extension_and_not_le {α : Type*}
    (r : α → α → Prop) [IsPartialOrder α r] {x y : α} (hxy : ¬ r x y) :
    ∃ s : α → α → Prop, IsLinearOrder α s ∧ r ≤ s ∧ s y x ∧ ¬ s x y := by
  have hpo : IsPartialOrder α (fun a b ↦ r a b ∨ (r a y ∧ r x b)) :=
    isPartialOrder_or_and_of_not_rel r hxy
  obtain ⟨s, hs, hrs'⟩ := extend_partialOrder (fun a b ↦ r a b ∨ (r a y ∧ r x b))
  have hrs : r ≤ s := fun a b hab ↦ hrs' a b (le_or_and r x y a b hab)
  have hyx : s y x := hrs' y x (or_and_self r x y)
  have hnxy : ¬ s x y := by
    intro hsxy
    have hantisymm : Std.Antisymm s := hs.toIsPartialOrder.toAntisymm
    exact hxy (antisymm (r := s) hsxy hyx ▸ refl x)
  exact ⟨s, hs, hrs, hyx, hnxy⟩

/-- **Szpilrajn's order-intersection theorem** (unbundled): in any partial order `α`, `x ≤ y`
holds if and only if `s x y` holds for every unbundled linear order `s` extending `(· ≤ ·)`. -/
theorem le_iff_forall_isLinearOrder_extension {α : Type*} [PartialOrder α] {x y : α} :
    x ≤ y ↔ ∀ s : α → α → Prop, IsLinearOrder α s → (· ≤ ·) ≤ s → s x y := by
  refine ⟨fun hxy s _ hrs ↦ hrs x y hxy, fun h ↦ ?_⟩
  by_contra hxy
  obtain ⟨s, hs, hrs, -, hnxy⟩ := exists_isLinearOrder_extension_and_not_le (· ≤ ·) hxy
  exact hnxy (h s hs hrs)

/-- **Szpilrajn's order-intersection identity**: in any partial order `α`, the infimum of all
unbundled linear orders extending `(· ≤ ·)` equals `(· ≤ ·)`. -/
theorem sInf_isLinearOrder_extension_eq {α : Type*} [PartialOrder α] :
    sInf { s : α → α → Prop | IsLinearOrder α s ∧ (· ≤ ·) ≤ s } = (· ≤ ·) := by
  ext x y
  rw [binary_relation_sInf_iff]
  simp only [Set.mem_ofPred_eq, and_imp]
  exact le_iff_forall_isLinearOrder_extension.symm

/-- **Szpilrajn's separation theorem** (bundled `LinearOrder`): given `[PartialOrder α]` and
`x, y : α` with `¬ x ≤ y`, there exists `L : LinearOrder α` extending `(· ≤ ·)` with `L.le y x`
and `¬ L.le x y`. -/
theorem exists_linearOrder_extension_and_not_le {α : Type*} [PartialOrder α] {x y : α}
    (hxy : ¬ x ≤ y) :
    ∃ L : LinearOrder α, (∀ a b : α, a ≤ b → L.le a b) ∧ L.le y x ∧ ¬ L.le x y := by
  classical
  obtain ⟨s, hs, hrs, hyx, hnxy⟩ := exists_isLinearOrder_extension_and_not_le (· ≤ ·) hxy
  let L : LinearOrder α :=
    { le := s
      lt := fun a b ↦ s a b ∧ ¬ s b a
      le_refl := hs.refl
      le_trans := @hs.trans
      lt_iff_le_not_ge := fun _ _ ↦ Iff.rfl
      le_antisymm := @hs.antisymm
      le_total := hs.total
      toDecidableLE := Classical.decRel s }
  exact ⟨L, hrs, hyx, hnxy⟩

/-- **Szpilrajn's order-intersection theorem** (bundled `LinearOrder`): in any partial order `α`,
`x ≤ y` holds if and only if `L.le x y` holds for every `L : LinearOrder α` extending
`(· ≤ ·)`. -/
theorem le_iff_forall_linearOrder_extension {α : Type*} [PartialOrder α] {x y : α} :
    x ≤ y ↔ ∀ L : LinearOrder α, (∀ a b : α, a ≤ b → L.le a b) → L.le x y := by
  refine ⟨fun hxy L hL ↦ hL x y hxy, fun h ↦ ?_⟩
  by_contra hxy
  obtain ⟨L, hL, -, hnxy⟩ := exists_linearOrder_extension_and_not_le hxy
  exact hnxy (h L hL)

end UnbundledIntersection

section ReflectsLe

/-- If a monotone map `u : P →o T` into a linear order `T` reflects `≤`, then `P` is total. -/
theorem isTotal_of_reflectsLe {P T : Type*} [Preorder P] [LinearOrder T] (u : P →o T)
    (hu : ∀ x y : P, u x ≤ u y → x ≤ y) :
    @Std.Total P (· ≤ ·) :=
  ⟨fun x y ↦ (le_total (u x) (u y)).imp (hu x y) (hu y x)⟩

/-- A partial order `P` admitting an order-reflecting monotone map `u : P →o T` into a linear
order `T` carries a `LinearOrder` structure with the same underlying partial order. -/
@[expose, instance_reducible]
def linearOrderOfReflectsLe {P T : Type*} [PartialOrder P] [LinearOrder T] (u : P →o T)
    (hu : ∀ x y : P, u x ≤ u y → x ≤ y) :
    LinearOrder P where
  toPartialOrder := ‹PartialOrder P›
  le_total := (isTotal_of_reflectsLe u hu).total
  toDecidableLE x y := decidable_of_iff (u x ≤ u y) ⟨hu x y, fun h ↦ u.monotone h⟩

/-- The `≤` relation of `Order.linearOrderOfReflectsLe u hu` coincides with `(· ≤ ·)` on `P`. -/
@[simp]
theorem linearOrderOfReflectsLe_le {P T : Type*} [PartialOrder P] [LinearOrder T] (u : P →o T)
    (hu : ∀ x y : P, u x ≤ u y → x ≤ y) :
    (linearOrderOfReflectsLe u hu).le = (· ≤ ·) :=
  rfl

end ReflectsLe

end Order

namespace PartOrd

/-- **Bundled Szpilrajn separation**: for `P : PartOrd.{u}` and `x, y : P` with `¬ x ≤ y`, there
exist `L : LinOrd.{u}` and a bijective morphism `i : P ⟶ PartOrd.of L` with `¬ i x ≤ i y`. -/
theorem exists_linOrd_hom_bijective_and_not_le (P : PartOrd.{u}) {x y : P} (hxy : ¬ x ≤ y) :
    ∃ (L : LinOrd.{u}) (i : P ⟶ PartOrd.of L), Function.Bijective i ∧ ¬ i x ≤ i y := by
  obtain ⟨lin, hmono, -, hnxy⟩ := Order.exists_linearOrder_extension_and_not_le hxy
  let instLin : LinearOrder (Order.LinearWrap P) := lin
  let L : LinOrd.{u} := LinOrd.of (Order.LinearWrap P)
  let i : P ⟶ PartOrd.of L := ConcreteCategory.ofHom (C := PartOrd)
    (⟨fun a ↦ (a : Order.LinearWrap P), hmono⟩ :
      @OrderHom P (PartOrd.of L) P.str.toPreorder (PartOrd.of L).str.toPreorder)
  exact ⟨L, i, Function.bijective_id, hnxy⟩

/-- **Bundled Szpilrajn intersection (bijective morphisms)**: in `P : PartOrd.{u}`, `x ≤ y` holds
if and only if `i x ≤ i y` for every `L : LinOrd.{u}` and every bijective morphism
`i : P ⟶ PartOrd.of L`. -/
theorem le_iff_forall_linOrd_hom_bijective {P : PartOrd.{u}} {x y : P} :
    x ≤ y ↔ ∀ (L : LinOrd.{u}) (i : P ⟶ PartOrd.of L), Function.Bijective i → i x ≤ i y := by
  refine ⟨fun hxy L i _ ↦ i.hom.monotone hxy, fun h ↦ ?_⟩
  by_contra hxy
  obtain ⟨L, i, hbij, hnxy⟩ := exists_linOrd_hom_bijective_and_not_le P hxy
  exact hnxy (h L i hbij)

/-- **Bundled Szpilrajn intersection (all morphisms)**: in `P : PartOrd.{u}`, `x ≤ y` holds if
and only if `i x ≤ i y` for every `L : LinOrd.{u}` and every morphism `i : P ⟶ PartOrd.of L`. -/
theorem le_iff_forall_linOrd_hom {P : PartOrd.{u}} {x y : P} :
    x ≤ y ↔ ∀ (L : LinOrd.{u}) (i : P ⟶ PartOrd.of L), i x ≤ i y :=
  ⟨fun hxy _ i ↦ i.hom.monotone hxy,
    fun h ↦ le_iff_forall_linOrd_hom_bijective.mpr fun L i _ ↦ h L i⟩

/-- **Bundled factorization order reflection**: if `u : P ⟶ Q` in `PartOrd.{u}` satisfies that
every bijective `i : P ⟶ PartOrd.of L` (`L : LinOrd.{u}`) factors as `i = u ≫ v` for some
`v : Q ⟶ PartOrd.of L`, then `u` reflects `≤`. -/
theorem reflects_le_of_forall_factor {P Q : PartOrd.{u}} (u : P ⟶ Q)
    (hfac : ∀ (L : LinOrd.{u}) (i : P ⟶ PartOrd.of L),
      Function.Bijective i → ∃ v : Q ⟶ PartOrd.of L, i = u ≫ v) :
    ∀ x y : P, u x ≤ u y → x ≤ y := by
  intro x y hxy
  refine le_iff_forall_linOrd_hom_bijective.mpr fun L i hbij ↦ ?_
  obtain ⟨v, rfl⟩ := hfac L i hbij
  exact v.hom.monotone hxy

/-- If a morphism `u : P ⟶ PartOrd.of T` into a linear order `T` reflects `≤`, then `P` is
total. -/
theorem isTotal_of_reflectsLe {P : PartOrd.{u}} {T : Type u} [LinearOrder T]
    (u : P ⟶ PartOrd.of T) (hu : ∀ x y : P, u x ≤ u y → x ≤ y) :
    @Std.Total P (· ≤ ·) :=
  Order.isTotal_of_reflectsLe u.hom hu

/-- A morphism `u : P ⟶ PartOrd.of T` into a linear order `T` that reflects `≤` endows `P`
with a `LinearOrder` extending its partial order. -/
@[expose, instance_reducible]
def linearOrderOfReflectsLe {P : PartOrd.{u}} {T : Type u} [LinearOrder T]
    (u : P ⟶ PartOrd.of T) (hu : ∀ x y : P, u x ≤ u y → x ≤ y) :
    LinearOrder P :=
  Order.linearOrderOfReflectsLe u.hom hu

/-- The `≤` relation of `PartOrd.linearOrderOfReflectsLe u hu` coincides with `(· ≤ ·)` on
`P`. -/
@[simp]
theorem linearOrderOfReflectsLe_le {P : PartOrd.{u}} {T : Type u} [LinearOrder T]
    (u : P ⟶ PartOrd.of T) (hu : ∀ x y : P, u x ≤ u y → x ≤ y) :
    (linearOrderOfReflectsLe u hu).le = (· ≤ ·) :=
  rfl

end PartOrd

/-- **Unbundled factorization order reflection**: if `u : P →o Q` satisfies that every bijective
monotone map `i : P →o T` into a linear order `T : Type u` factors as `v.comp u = i` for some
`v : Q →o T`, then `u` reflects `≤`. -/
theorem OrderHom.reflects_le_of_forall_factor {P : Type u} {Q : Type v}
    [PartialOrder P] [PartialOrder Q] (u : P →o Q)
    (hfac : ∀ (T : Type u) [LinearOrder T] (i : P →o T),
      Function.Bijective i → ∃ v : Q →o T, v.comp u = i) :
    ∀ x y : P, u x ≤ u y → x ≤ y := by
  intro x y hxy
  refine Order.le_iff_forall_linearOrder_extension.mpr fun L hL ↦ ?_
  let instLin : LinearOrder (Order.LinearWrap P) := L
  let i : P →o Order.LinearWrap P := ⟨fun a ↦ (a : Order.LinearWrap P), hL⟩
  obtain ⟨v, hv⟩ := hfac (Order.LinearWrap P) i Function.bijective_id
  have hmono : L.le (v (u x)) (v (u y)) := v.monotone hxy
  have hvx : v (u x) = x := DFunLike.congr_fun hv x
  have hvy : v (u y) = y := DFunLike.congr_fun hv y
  rwa [hvx, hvy] at hmono

namespace Order

section Examples

/-- On `Bool × Bool`, `(true, false)` and `(false, true)` are incomparable. -/
theorem boolProd_incomparable :
    ¬ ((true, false) : Bool × Bool) ≤ (false, true) ∧
    ¬ ((false, true) : Bool × Bool) ≤ (true, false) :=
  ⟨by decide, by decide⟩

/-- Explicit lexicographic linear order on `Bool × Bool` prioritizing the first coordinate. -/
@[expose, instance_reducible]
def boolProdLexFst : LinearOrder (Bool × Bool) :=
  LinearOrder.lift' toLex toLex.injective

/-- Characterization of `≤` in `Order.boolProdLexFst`. -/
@[simp]
theorem boolProdLexFst_le_iff (a b : Bool × Bool) :
    boolProdLexFst.le a b ↔ toLex a ≤ toLex b :=
  Iff.rfl

/-- Explicit lexicographic linear order on `Bool × Bool` prioritizing the second coordinate. -/
@[expose, instance_reducible]
def boolProdLexSnd : LinearOrder (Bool × Bool) :=
  LinearOrder.lift' (fun p : Bool × Bool ↦ toLex (p.2, p.1))
    (toLex.injective.comp (Equiv.prodComm Bool Bool).injective)

/-- Characterization of `≤` in `Order.boolProdLexSnd`. -/
@[simp]
theorem boolProdLexSnd_le_iff (a b : Bool × Bool) :
    boolProdLexSnd.le a b ↔ toLex (a.2, a.1) ≤ toLex (b.2, b.1) :=
  Iff.rfl

/-- `Order.boolProdLexFst` extends the product partial order on `Bool × Bool`. -/
theorem le_boolProdLexFst : (· ≤ ·) ≤ boolProdLexFst.le :=
  fun _ _ h ↦ Prod.Lex.toLex_mono h

/-- `Order.boolProdLexSnd` extends the product partial order on `Bool × Bool`. -/
theorem le_boolProdLexSnd : (· ≤ ·) ≤ boolProdLexSnd.le :=
  fun _ _ h ↦ Prod.Lex.toLex_mono ⟨h.2, h.1⟩

/-- `Order.boolProdLexFst` orders `(false, true)` strictly before `(true, false)`. -/
theorem boolProdLexFst_false_true_le : boolProdLexFst.le (false, true) (true, false) :=
  Prod.Lex.toLex_le_toLex.mpr (Or.inl Bool.false_lt_true)

/-- `Order.boolProdLexFst` does not relate `(true, false)` below `(false, true)`. -/
theorem not_boolProdLexFst_true_false_le : ¬ boolProdLexFst.le (true, false) (false, true) := by
  simp only [boolProdLexFst_le_iff, Prod.Lex.toLex_le_toLex]
  decide

/-- `Order.boolProdLexSnd` orders `(true, false)` strictly before `(false, true)`. -/
theorem boolProdLexSnd_true_false_le : boolProdLexSnd.le (true, false) (false, true) :=
  Prod.Lex.toLex_le_toLex.mpr (Or.inl Bool.false_lt_true)

/-- `Order.boolProdLexSnd` does not relate `(false, true)` below `(true, false)`. -/
theorem not_boolProdLexSnd_false_true_le : ¬ boolProdLexSnd.le (false, true) (true, false) := by
  simp only [boolProdLexSnd_le_iff, Prod.Lex.toLex_le_toLex]
  decide

/-- The intersection of `Order.boolProdLexFst.le` and `Order.boolProdLexSnd.le` equals the
product partial order on `Bool × Bool`. -/
theorem sInf_boolProdLex_eq :
    sInf {boolProdLexFst.le, boolProdLexSnd.le} = (· ≤ ·) := by
  ext a b
  rw [binary_relation_sInf_iff]
  refine ⟨fun h ↦ ?_, fun hab s hs ↦ ?_⟩
  · have h1 : toLex a ≤ toLex b := h boolProdLexFst.le (Set.mem_insert _ _)
    have h2 : toLex (a.2, a.1) ≤ toLex (b.2, b.1) :=
      h boolProdLexSnd.le (Set.mem_insert_of_mem _ rfl)
    exact ⟨Prod.Lex.monotone_fst _ _ h1, Prod.Lex.monotone_fst _ _ h2⟩
  · rcases hs with rfl | rfl
    · exact le_boolProdLexFst a b hab
    · exact le_boolProdLexSnd a b hab

/-- The intersection of `Order.boolProdLexFst.le` and `Order.boolProdLexSnd.le` does not relate
`(true, false)` and `(false, true)` in either direction. -/
theorem not_sInf_boolProdLex_rel :
    ¬ sInf {boolProdLexFst.le, boolProdLexSnd.le} (true, false) (false, true) ∧
    ¬ sInf {boolProdLexFst.le, boolProdLexSnd.le} (false, true) (true, false) := by
  rw [sInf_boolProdLex_eq]
  exact boolProd_incomparable

/-- Counterexample on `Bool`: taking `(x, y) = (false, true)` where `false ≤ true` (violating
`¬ x ≤ y`), adding `true ≤ false` via `fun a b ↦ a ≤ b ∨ (a ≤ true ∧ false ≤ b)` breaks
antisymmetry. -/
theorem not_antisymm_bool_add_true_le_false :
    ¬ Std.Antisymm (fun a b : Bool ↦ a ≤ b ∨ (a ≤ true ∧ false ≤ b)) := fun h ↦
  Bool.noConfusion <|
    h.antisymm true false (Or.inr ⟨le_rfl, le_rfl⟩) (Or.inl (Bool.false_le true))

/-- Counterexample on `Bool`: without `¬ x ≤ y`, the one-step extension adding `true ≤ false`
is not a partial order on `Bool`. -/
theorem not_isPartialOrder_bool_add_true_le_false :
    ¬ IsPartialOrder Bool (fun a b : Bool ↦ a ≤ b ∨ (a ≤ true ∧ false ≤ b)) :=
  fun h ↦ not_antisymm_bool_add_true_le_false h.toAntisymm

end Examples

end Order
