/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.Fin.Rev
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Order.Hom.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Interval Orders, $(2+2)$-Free Posets, Levels, and Order Duality

Foundational order-theoretic theory of $(2+2)$-free posets (interval orders):
the canonical `2 + 2` obstruction poset `PaperLib.Order.TwoPlusTwo`, characterizations of
`PaperLib.Order.IsTwoPlusTwoFree` via the chain condition on strict down-sets and strict up-sets,
equivalence with interval representations (`PaperLib.Order.IsIntervalOrder`) for finite posets,
equality of strict down-set and strict up-set counts (`PaperLib.Order.magnitude`), canonical
`PaperLib.Order.level` and `PaperLib.Order.uplevel` maps satisfying
`x < y ↔ uplevel x < level y`, and order-dual symmetry.

## Main definitions

- `PaperLib.Order.TwoPlusTwo`: the four-element poset `2 + 2` (disjoint union of two `2`-element
  chains).
- `PaperLib.Order.IsTwoPlusTwoFree`: absence of an order embedding `PaperLib.Order.TwoPlusTwo ↪o α`.
- `PaperLib.Order.IsIntervalOrder`, `PaperLib.Order.IsSelfDualPoset`: representability by closed
  intervals `[ℓ x, r x]` in a linear order and self-duality `Nonempty (α ≃o αᵒᵈ)`.
- `PaperLib.Order.strictDownSet`, `PaperLib.Order.strictUpSet`, `PaperLib.Order.finStrictDownSet`,
  `PaperLib.Order.finStrictUpSet`, `PaperLib.Order.magnitude`, `PaperLib.Order.level`,
  `PaperLib.Order.uplevel`: strict down-sets/up-sets, magnitude, levels, and up-levels.

## Main results

- `PaperLib.Order.isTwoPlusTwoFree_iff_forall`,
  `PaperLib.Order.isTwoPlusTwoFree_iff_strictDownSet_chain`,
  `PaperLib.Order.isTwoPlusTwoFree_iff_strictUpSet_chain`,
  `PaperLib.Order.isTwoPlusTwoFree_dual_iff`: characterizations and duality of $(2+2)$-free posets.
- `PaperLib.Order.IsIntervalOrder.isTwoPlusTwoFree`,
  `PaperLib.Order.isIntervalOrder_iff_isTwoPlusTwoFree`: Fishburn's theorem for finite posets.
- `PaperLib.Order.card_strictDownSets_eq_card_strictUpSets`, `PaperLib.Order.level_le_uplevel`,
  `PaperLib.Order.lt_iff_uplevel_lt_level`, `PaperLib.Order.level_toDual`,
  `PaperLib.Order.uplevel_toDual`: magnitude equality, canonical interval representation, and
  order-duality reversal of levels.

## References

- P. C. Fishburn, *Intransitive indifference with unequal indifference intervals*,
  J. Math. Psych. **7** (1970), 144–149, doi:10.1016/0022-2496(70)90062-3.
- M. Bousquet-Mélou, A. Claesson, M. Dukes, and S. Kitaev, *$(2+2)$-free posets, ascent
  sequences and pattern avoiding permutations*, J. Combin. Theory Ser. A **117** (2010),
  884–909, doi:10.1016/j.jcta.2009.12.007.
- W. T. Trotter, *Combinatorics and Partially Ordered Sets*, Johns Hopkins University Press,
  Baltimore, MD, 2001, doi:10.56021/9780801844256.
- R. P. Stanley, *Enumerative Combinatorics*, Vol. 1, Cambridge University Press, 1997,
  doi:10.1017/cbo9780511805967.
* Sherry H. F. Yan, Yuexiao Xu, *Self-dual interval orders and row-Fishburn matrices*,
  arXiv:1111.4723 (2011) (source licensed under CC BY 3.0).
-/

public section

open Finset OrderDual

universe u

namespace PaperLib.Order

section TwoPlusTwo

/-- The four-element poset `2 + 2`, formed as the disjoint union of two `2`-element chains. -/
@[ext]
structure TwoPlusTwo where
  /-- Underlying tagged element in `Fin 2 ⊕ Fin 2`. -/
  val : Fin 2 ⊕ Fin 2
  deriving DecidableEq

instance : Fintype TwoPlusTwo :=
  Fintype.ofEquiv (Fin 2 ⊕ Fin 2)
    { toFun := TwoPlusTwo.mk, invFun := TwoPlusTwo.val,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }

/-- Boolean comparison for `PaperLib.Order.TwoPlusTwo`. -/
def twoPlusTwoLE (a b : TwoPlusTwo) : Bool :=
  match a.val, b.val with
  | .inl x, .inl y => decide (x ≤ y)
  | .inr x, .inr y => decide (x ≤ y)
  | _, _ => false

instance : PartialOrder TwoPlusTwo where
  le a b := twoPlusTwoLE a b = true
  le_refl a := by
    rcases a with ⟨x | x⟩ <;> simp [twoPlusTwoLE]
  le_trans a b c hab hbc := by
    rcases a with ⟨x | x⟩ <;> rcases b with ⟨y | y⟩ <;> rcases c with ⟨z | z⟩ <;>
      simp only [twoPlusTwoLE, decide_eq_true_eq, Bool.false_eq_true] at hab hbc ⊢
    · exact le_trans hab hbc
    · exact le_trans hab hbc
  le_antisymm a b hab hba := by
    rcases a with ⟨x | x⟩ <;> rcases b with ⟨y | y⟩ <;>
      simp only [twoPlusTwoLE, decide_eq_true_eq, Bool.false_eq_true] at hab hba
    · exact congrArg TwoPlusTwo.mk (congrArg Sum.inl (le_antisymm hab hba))
    · exact congrArg TwoPlusTwo.mk (congrArg Sum.inr (le_antisymm hab hba))

instance : DecidableRel (α := TwoPlusTwo) (· ≤ ·) :=
  fun a b ↦ inferInstanceAs (Decidable (twoPlusTwoLE a b = true))

instance : DecidableRel (α := TwoPlusTwo) (· < ·) :=
  fun a b ↦ decidable_of_iff (a ≤ b ∧ ¬ b ≤ a) lt_iff_le_not_ge.symm

theorem twoPlusTwo_le_iff (a b : TwoPlusTwo) :
    a ≤ b ↔ (∃ x y, a.val = .inl x ∧ b.val = .inl y ∧ x ≤ y) ∨
      (∃ x y, a.val = .inr x ∧ b.val = .inr y ∧ x ≤ y) := by
  change twoPlusTwoLE a b = true ↔ _
  rcases a with ⟨x | x⟩ <;> rcases b with ⟨y | y⟩ <;> simp [twoPlusTwoLE]

/-- A poset `α` is **$(2+2)$-free** if it admits no order embedding of
`PaperLib.Order.TwoPlusTwo`. -/
def IsTwoPlusTwoFree (α : Type*) [PartialOrder α] : Prop :=
  IsEmpty (TwoPlusTwo ↪o α)

/-- Definitional unfolding of `PaperLib.Order.IsTwoPlusTwoFree`. -/
theorem isTwoPlusTwoFree_def (α : Type*) [PartialOrder α] :
    IsTwoPlusTwoFree α = IsEmpty (TwoPlusTwo ↪o α) := by
  rfl

/-- Characterization of `PaperLib.Order.IsTwoPlusTwoFree`. -/
@[simp, grind =]
theorem isTwoPlusTwoFree_iff (α : Type*) [PartialOrder α] :
    IsTwoPlusTwoFree α ↔ IsEmpty (TwoPlusTwo ↪o α) :=
  Iff.rfl

/-- Elementwise four-point characterization of `PaperLib.Order.IsTwoPlusTwoFree`: whenever `a < b`
and `c < d`, either `a ≤ d` or `c ≤ b`. -/
theorem isTwoPlusTwoFree_iff_forall (α : Type*) [PartialOrder α] :
    IsTwoPlusTwoFree α ↔ ∀ a b c d : α, a < b → c < d → a ≤ d ∨ c ≤ b := by
  constructor
  · intro h a b c d hab hcd
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨hnad, hncb⟩
    let fn : TwoPlusTwo → α := fun x ↦ match x.val with
      | .inl 0 => a | .inl 1 => b | .inr 0 => c | .inr 1 => d
    have hmap : ∀ u v : TwoPlusTwo, fn u ≤ fn v ↔ u ≤ v := by
      intro u v
      rcases u with ⟨x | x⟩ <;> rcases v with ⟨y | y⟩
      · fin_cases x <;> fin_cases y
        · exact iff_of_true le_rfl (by simp)
        · exact iff_of_true hab.le (by simp [twoPlusTwo_le_iff])
        · exact iff_of_false hab.not_ge (by simp [twoPlusTwo_le_iff])
        · exact iff_of_true le_rfl (by simp)
      · fin_cases x <;> fin_cases y
        · exact iff_of_false (fun h ↦ hnad (h.trans hcd.le)) (by simp [twoPlusTwo_le_iff])
        · exact iff_of_false hnad (by simp [twoPlusTwo_le_iff])
        · exact iff_of_false (fun h ↦ hnad ((hab.le.trans h).trans hcd.le))
            (by simp [twoPlusTwo_le_iff])
        · exact iff_of_false (fun h ↦ hnad (hab.le.trans h)) (by simp [twoPlusTwo_le_iff])
      · fin_cases x <;> fin_cases y
        · exact iff_of_false (fun h ↦ hncb (h.trans hab.le)) (by simp [twoPlusTwo_le_iff])
        · exact iff_of_false hncb (by simp [twoPlusTwo_le_iff])
        · exact iff_of_false (fun h ↦ hncb ((hcd.le.trans h).trans hab.le))
            (by simp [twoPlusTwo_le_iff])
        · exact iff_of_false (fun h ↦ hncb (hcd.le.trans h)) (by simp [twoPlusTwo_le_iff])
      · fin_cases x <;> fin_cases y
        · exact iff_of_true le_rfl (by simp)
        · exact iff_of_true hcd.le (by simp [twoPlusTwo_le_iff])
        · exact iff_of_false hcd.not_ge (by simp [twoPlusTwo_le_iff])
        · exact iff_of_true le_rfl (by simp)
    have hinj : Function.Injective fn := fun u v huv ↦ by
      have h1 : u ≤ v := (hmap u v).mp huv.le
      have h2 : v ≤ u := (hmap v u).mp huv.symm.le
      exact le_antisymm h1 h2
    exact h.false ⟨⟨fn, hinj⟩, hmap _ _⟩
  · intro h
    refine ⟨fun f ↦ ?_⟩
    have h1 : f ⟨.inl 0⟩ < f ⟨.inl 1⟩ :=
      f.lt_iff_lt.mpr (by simp [lt_iff_le_not_ge, twoPlusTwo_le_iff])
    have h2 : f ⟨.inr 0⟩ < f ⟨.inr 1⟩ :=
      f.lt_iff_lt.mpr (by simp [lt_iff_le_not_ge, twoPlusTwo_le_iff])
    rcases h _ _ _ _ h1 h2 with hle | hle
    · have hle' : (⟨.inl 0⟩ : TwoPlusTwo) ≤ ⟨.inr 1⟩ := f.le_iff_le.mp hle
      simp [twoPlusTwo_le_iff] at hle'
    · have hle' : (⟨.inr 0⟩ : TwoPlusTwo) ≤ ⟨.inl 1⟩ := f.le_iff_le.mp hle
      simp [twoPlusTwo_le_iff] at hle'

/-- Strict down-set `D(x) = {y | y < x}` of an element `x`. -/
def strictDownSet {α : Type*} [LT α] (x : α) : Set α := {y | y < x}

/-- Strict up-set `U(x) = {y | x < y}` of an element `x`. -/
def strictUpSet {α : Type*} [LT α] (x : α) : Set α := {y | x < y}

@[simp, grind =]
theorem mem_strictDownSet {α : Type*} [LT α] {x y : α} : y ∈ strictDownSet x ↔ y < x :=
  Iff.rfl

@[simp, grind =]
theorem mem_strictUpSet {α : Type*} [LT α] {x y : α} : y ∈ strictUpSet x ↔ x < y :=
  Iff.rfl

/-- A poset is $(2+2)$-free if and only if its strict down-sets are totally ordered by inclusion. -/
theorem isTwoPlusTwoFree_iff_strictDownSet_chain (α : Type*) [PartialOrder α] :
    IsTwoPlusTwoFree α ↔ ∀ x y : α, strictDownSet x ⊆ strictDownSet y ∨
      strictDownSet y ⊆ strictDownSet x := by
  rw [isTwoPlusTwoFree_iff_forall]
  constructor
  · intro h x y
    by_contra hnot
    rw [not_or, Set.not_subset, Set.not_subset] at hnot
    obtain ⟨⟨a, hax, hay⟩, ⟨c, hcy, hcx⟩⟩ := hnot
    rcases h a x c y hax hcy with had | hcb
    · rcases eq_or_lt_of_le had with rfl | hlt
      · exact hcx (hcy.trans hax)
      · exact hay hlt
    · rcases eq_or_lt_of_le hcb with rfl | hlt
      · exact hay (hax.trans hcy)
      · exact hcx hlt
  · intro h a b c d hab hcd
    rcases h b d with hbd | hdb
    · exact Or.inl (hbd hab).le
    · exact Or.inr (hdb hcd).le

/-- A poset is $(2+2)$-free if and only if its strict up-sets are totally ordered by inclusion. -/
theorem isTwoPlusTwoFree_iff_strictUpSet_chain (α : Type*) [PartialOrder α] :
    IsTwoPlusTwoFree α ↔ ∀ x y : α, strictUpSet x ⊆ strictUpSet y ∨
      strictUpSet y ⊆ strictUpSet x := by
  rw [isTwoPlusTwoFree_iff_forall]
  constructor
  · intro h x y
    by_contra hnot
    rw [not_or, Set.not_subset, Set.not_subset] at hnot
    obtain ⟨⟨b, hxb, hyb⟩, ⟨d, hyd, hxd⟩⟩ := hnot
    rcases h x b y d hxb hyd with hxd' | hyb'
    · rcases eq_or_lt_of_le hxd' with rfl | hlt
      · exact hyb (hyd.trans hxb)
      · exact hxd hlt
    · rcases eq_or_lt_of_le hyb' with rfl | hlt
      · exact hxd (hxb.trans hyd)
      · exact hyb hlt
  · intro h a b c d hab hcd
    rcases h a c with hac | hca
    · exact Or.inr (hac hab).le
    · exact Or.inl (hca hcd).le

/-- Order isomorphism preserves the $(2+2)$-free property. -/
theorem isTwoPlusTwoFree_iff_of_orderIso {α β : Type*} [PartialOrder α] [PartialOrder β]
    (e : α ≃o β) : IsTwoPlusTwoFree α ↔ IsTwoPlusTwoFree β := by
  simp only [isTwoPlusTwoFree_iff_forall]
  constructor
  · intro h a b c d hab hcd
    rcases h (e.symm a) (e.symm b) (e.symm c) (e.symm d)
        (e.symm.lt_iff_lt.mpr hab) (e.symm.lt_iff_lt.mpr hcd) with h1 | h2
    · exact Or.inl (by simpa using e.le_iff_le.mpr h1)
    · exact Or.inr (by simpa using e.le_iff_le.mpr h2)
  · intro h a b c d hab hcd
    rcases h (e a) (e b) (e c) (e d)
        (e.lt_iff_lt.mpr hab) (e.lt_iff_lt.mpr hcd) with h1 | h2
    · exact Or.inl (e.le_iff_le.mp h1)
    · exact Or.inr (e.le_iff_le.mp h2)

/-- Order duality preserves the $(2+2)$-free property. -/
theorem isTwoPlusTwoFree_dual_iff (α : Type*) [PartialOrder α] :
    IsTwoPlusTwoFree αᵒᵈ ↔ IsTwoPlusTwoFree α := by
  simp only [isTwoPlusTwoFree_iff_forall]
  constructor
  · intro h a b c d hab hcd
    rcases h (toDual b) (toDual a) (toDual d) (toDual c) hab hcd with h1 | h2
    · exact Or.inr h1
    · exact Or.inl h2
  · intro h a b c d hab hcd
    rcases h (ofDual b) (ofDual a) (ofDual d) (ofDual c) hab hcd with h1 | h2
    · exact Or.inr h1
    · exact Or.inl h2

/-- A poset is an **interval order** if it admits a representation by closed intervals `[ℓ x, r x]`
in a linear order `L` such that `x < y ↔ r x < ℓ y`. -/
def IsIntervalOrder (α : Type u) [PartialOrder α] : Prop :=
  ∃ (L : Type u) (_ : LinearOrder L) (ℓ r : α → L),
    (∀ x, ℓ x ≤ r x) ∧ (∀ x y, x < y ↔ r x < ℓ y)

theorem isIntervalOrder_def (α : Type u) [PartialOrder α] :
    IsIntervalOrder α = ∃ (L : Type u) (_ : LinearOrder L) (ℓ r : α → L),
      (∀ x, ℓ x ≤ r x) ∧ (∀ x y, x < y ↔ r x < ℓ y) := by
  rfl

/-- Every interval order is $(2+2)$-free. -/
theorem IsIntervalOrder.isTwoPlusTwoFree {α : Type u} [PartialOrder α] (h : IsIntervalOrder α) :
    IsTwoPlusTwoFree α := by
  rw [isTwoPlusTwoFree_iff_forall]
  obtain ⟨L, _, ℓ, r, _, hlt⟩ := h
  intro a b c d hab hcd
  have h1 : r a < ℓ b := (hlt a b).mp hab
  have h2 : r c < ℓ d := (hlt c d).mp hcd
  rcases lt_or_ge (r a) (ℓ d) with hlt' | hge
  · exact Or.inl ((hlt a d).mpr hlt').le
  · exact Or.inr ((hlt c b).mpr ((h2.trans_le hge).trans h1)).le

/-- A poset `α` is **self-dual** if it is order-isomorphic to its dual `αᵒᵈ`. -/
def IsSelfDualPoset (α : Type*) [Preorder α] : Prop :=
  Nonempty (α ≃o αᵒᵈ)

theorem isSelfDualPoset_def (α : Type*) [Preorder α] :
    IsSelfDualPoset α = Nonempty (α ≃o αᵒᵈ) := by
  rfl

@[simp, grind =]
theorem isSelfDualPoset_iff (α : Type*) [Preorder α] :
    IsSelfDualPoset α ↔ Nonempty (α ≃o αᵒᵈ) :=
  Iff.rfl

theorem isSelfDualPoset_iff_of_orderIso {α β : Type*} [Preorder α] [Preorder β] (e : α ≃o β) :
    IsSelfDualPoset α ↔ IsSelfDualPoset β :=
  ⟨fun ⟨f⟩ ↦ ⟨(e.symm.trans f).trans e.dual⟩, fun ⟨f⟩ ↦ ⟨(e.trans f).trans e.symm.dual⟩⟩

end TwoPlusTwo

section FiniteLevelsBasic

variable {α : Type*} [Fintype α] [PartialOrder α] [DecidableLT α]

/-- Finite strict down-set of `x`. -/
def finStrictDownSet (x : α) : Finset α :=
  Finset.univ.filter (· < x)

/-- Finite strict up-set of `x`. -/
def finStrictUpSet (x : α) : Finset α :=
  Finset.univ.filter (x < ·)

@[simp, grind =]
theorem mem_finStrictDownSet {x y : α} : y ∈ finStrictDownSet x ↔ y < x := by
  simp [finStrictDownSet]

@[simp, grind =]
theorem mem_finStrictUpSet {x y : α} : y ∈ finStrictUpSet x ↔ x < y := by
  simp [finStrictUpSet]

theorem coe_finStrictDownSet (x : α) : (finStrictDownSet x : Set α) = strictDownSet x := by
  ext y; simp

theorem coe_finStrictUpSet (x : α) : (finStrictUpSet x : Set α) = strictUpSet x := by
  ext y; simp

private lemma exists_empty_finStrictDownSet_of_nonempty (hne : Nonempty α) :
    ∃ m₀ : α, finStrictDownSet m₀ = ∅ := by
  obtain ⟨m₀, _, hm₀⟩ := (Finset.univ : Finset α).exists_min_image
    (fun a ↦ (finStrictDownSet a).card) ⟨hne.some, Finset.mem_univ _⟩
  refine ⟨m₀, Finset.eq_empty_iff_forall_notMem.mpr fun z hz ↦ ?_⟩
  rw [mem_finStrictDownSet] at hz
  have hsub : finStrictDownSet z ⊂ finStrictDownSet m₀ := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨fun u hu ↦ ?_, fun heq ↦ ?_⟩
    · exact mem_finStrictDownSet.mpr ((mem_finStrictDownSet.mp hu).trans hz)
    · have hzmem : z ∈ finStrictDownSet z := heq ▸ mem_finStrictDownSet.mpr hz
      exact lt_irrefl z (mem_finStrictDownSet.mp hzmem)
  exact (Finset.card_lt_card hsub).not_ge (hm₀ z (Finset.mem_univ z))

end FiniteLevelsBasic

section FiniteLevels

/-- Finset of all distinct strict down-sets of `α`. -/
def strictDownSetsFinset (α : Type*) [Fintype α] [DecidableEq α] [PartialOrder α]
    [DecidableLT α] : Finset (Finset α) :=
  Finset.univ.image finStrictDownSet

/-- Finset of all distinct strict up-sets of `α`. -/
def strictUpSetsFinset (α : Type*) [Fintype α] [DecidableEq α] [PartialOrder α]
    [DecidableLT α] : Finset (Finset α) :=
  Finset.univ.image finStrictUpSet

/-- The **magnitude** of a finite poset `α` is the number of distinct strict down-sets. -/
def magnitude (α : Type*) [Fintype α] [DecidableEq α] [PartialOrder α] [DecidableLT α] : ℕ :=
  (strictDownSetsFinset α).card

theorem magnitude_def (α : Type*) [Fintype α] [DecidableEq α] [PartialOrder α] [DecidableLT α] :
    magnitude α = (strictDownSetsFinset α).card := by
  rfl

@[simp]
theorem finStrictDownSet_mem_strictDownSetsFinset {α : Type*} [Fintype α] [DecidableEq α]
    [PartialOrder α] [DecidableLT α] (x : α) :
    finStrictDownSet x ∈ strictDownSetsFinset α :=
  Finset.mem_image_of_mem _ (Finset.mem_univ x)

@[simp]
theorem finStrictUpSet_mem_strictUpSetsFinset {α : Type*} [Fintype α] [DecidableEq α]
    [PartialOrder α] [DecidableLT α] (x : α) :
    finStrictUpSet x ∈ strictUpSetsFinset α :=
  Finset.mem_image_of_mem _ (Finset.mem_univ x)

theorem mem_strictDownSetsFinset {α : Type*} [Fintype α] [DecidableEq α] [PartialOrder α]
    [DecidableLT α] {s : Finset α} :
    s ∈ strictDownSetsFinset α ↔ ∃ x : α, finStrictDownSet x = s := by
  simp [strictDownSetsFinset]

theorem mem_strictUpSetsFinset {α : Type*} [Fintype α] [DecidableEq α] [PartialOrder α]
    [DecidableLT α] {s : Finset α} :
    s ∈ strictUpSetsFinset α ↔ ∃ x : α, finStrictUpSet x = s := by
  simp [strictUpSetsFinset]

private lemma finStrictDownSet_total {α : Type*} [Fintype α] [DecidableEq α] [PartialOrder α]
    [DecidableLT α] (hα : IsTwoPlusTwoFree α) :
    ∀ s ∈ strictDownSetsFinset α, ∀ t ∈ strictDownSetsFinset α, s ⊆ t ∨ t ⊆ s := by
  intro s hs t ht
  simp only [strictDownSetsFinset, Finset.mem_image, Finset.mem_univ, true_and] at hs ht
  obtain ⟨x, rfl⟩ := hs
  obtain ⟨y, rfl⟩ := ht
  have hc := (isTwoPlusTwoFree_iff_strictDownSet_chain α).mp hα x y
  simpa only [← coe_finStrictDownSet, Finset.coe_subset] using hc

private lemma finStrictUpSet_total {α : Type*} [Fintype α] [DecidableEq α] [PartialOrder α]
    [DecidableLT α] (hα : IsTwoPlusTwoFree α) :
    ∀ s ∈ strictUpSetsFinset α, ∀ t ∈ strictUpSetsFinset α, s ⊆ t ∨ t ⊆ s := by
  intro s hs t ht
  simp only [strictUpSetsFinset, Finset.mem_image, Finset.mem_univ, true_and] at hs ht
  obtain ⟨x, rfl⟩ := hs
  obtain ⟨y, rfl⟩ := ht
  have hc := (isTwoPlusTwoFree_iff_strictUpSet_chain α).mp hα x y
  simpa only [← coe_finStrictUpSet, Finset.coe_subset] using hc

private lemma finset_ssubset_or_eq_of_subset {β : Type*} {s t : Finset β} (h : s ⊆ t) :
    s ⊂ t ∨ s = t := by
  by_cases heq : s = t
  · exact Or.inr heq
  · exact Or.inl (Finset.ssubset_iff_subset_ne.mpr ⟨h, heq⟩)

theorem finset_chain_card_strict_lt_bounds {β : Type*} [DecidableEq β]
    (C : Finset (Finset β)) (s : Finset β) (hs : s ∈ C) :
    (C.filter (fun t ↦ t ⊂ s)).card < C.card := by
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
    ⟨Finset.filter_subset _ _, fun heq ↦ ?_⟩)
  rw [← heq] at hs
  exact (Finset.mem_filter.mp hs).2.false

theorem finset_chain_card_strict_gt_bounds {β : Type*} [DecidableEq β]
    (C : Finset (Finset β)) (s : Finset β) (hs : s ∈ C) :
    (C.filter (fun t ↦ s ⊂ t)).card < C.card := by
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
    ⟨Finset.filter_subset _ _, fun heq ↦ ?_⟩)
  rw [← heq] at hs
  exact (Finset.mem_filter.mp hs).2.false

/-- The **level** of `x : α` in a finite poset: the number of distinct strict down-sets strictly
contained in `finStrictDownSet x`, lying in `Fin (magnitude α)`. -/
def level (α : Type*) [Fintype α] [DecidableEq α] [PartialOrder α] [DecidableLT α] (x : α) :
    Fin (magnitude α) :=
  ⟨((strictDownSetsFinset α).filter (fun s ↦ s ⊂ finStrictDownSet x)).card,
    finset_chain_card_strict_lt_bounds (strictDownSetsFinset α) (finStrictDownSet x)
      (finStrictDownSet_mem_strictDownSetsFinset x)⟩

/-- The raw up-level of `x : α`: the number of distinct strict up-sets strictly containing
`finStrictUpSet x`, lying in `Fin (strictUpSetsFinset α).card`. -/
def upLevelRaw (α : Type*) [Fintype α] [DecidableEq α] [PartialOrder α] [DecidableLT α]
    (x : α) : Fin (strictUpSetsFinset α).card :=
  ⟨((strictUpSetsFinset α).filter (fun s ↦ finStrictUpSet x ⊂ s)).card,
    finset_chain_card_strict_gt_bounds (strictUpSetsFinset α) (finStrictUpSet x)
      (finStrictUpSet_mem_strictUpSetsFinset x)⟩

section
variable {α : Type*} [Fintype α] [DecidableEq α] [PartialOrder α] [DecidableLT α]

theorem level_val_eq (x : α) :
    (level α x).val = ((strictDownSetsFinset α).filter (fun s ↦ s ⊂ finStrictDownSet x)).card := by
  rfl

theorem upLevelRaw_val_eq (x : α) :
    (upLevelRaw α x).val =
      ((strictUpSetsFinset α).filter (fun s ↦ finStrictUpSet x ⊂ s)).card := by
  rfl

theorem level_lt_level_iff (hα : IsTwoPlusTwoFree α) {x y : α} :
    level α x < level α y ↔ finStrictDownSet x ⊂ finStrictDownSet y := by
  rw [Fin.lt_def, level_val_eq, level_val_eq]
  constructor
  · intro hlt
    rcases finStrictDownSet_total hα _ (finStrictDownSet_mem_strictDownSetsFinset x) _
        (finStrictDownSet_mem_strictDownSetsFinset y) with hsub | hsub
    · refine Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq ↦ ?_⟩
      rw [heq] at hlt
      exact lt_irrefl _ hlt
    · exfalso
      have hfilt : (strictDownSetsFinset α).filter (fun s ↦ s ⊂ finStrictDownSet y) ⊆
          (strictDownSetsFinset α).filter (fun s ↦ s ⊂ finStrictDownSet x) := fun s hs ↦ by
        rw [Finset.mem_filter] at hs ⊢
        exact ⟨hs.1, lt_of_lt_of_le hs.2 hsub⟩
      exact (Finset.card_le_card hfilt).not_gt hlt
  · intro hssub
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, fun heq ↦ ?_⟩)
    · intro s hs
      rw [Finset.mem_filter] at hs ⊢
      exact ⟨hs.1, hs.2.trans hssub⟩
    · have hmem : finStrictDownSet x ∈
          (strictDownSetsFinset α).filter (fun s ↦ s ⊂ finStrictDownSet y) :=
        Finset.mem_filter.mpr ⟨finStrictDownSet_mem_strictDownSetsFinset x, hssub⟩
      rw [← heq] at hmem
      exact (Finset.mem_filter.mp hmem).2.false

theorem level_le_level_iff (hα : IsTwoPlusTwoFree α) {x y : α} :
    level α x ≤ level α y ↔ finStrictDownSet x ⊆ finStrictDownSet y := by
  constructor
  · intro hle
    rcases finStrictDownSet_total hα _ (finStrictDownSet_mem_strictDownSetsFinset x) _
        (finStrictDownSet_mem_strictDownSetsFinset y) with hsub | hsub
    · exact hsub
    · rcases finset_ssubset_or_eq_of_subset hsub with hss | heq
      · exact absurd ((level_lt_level_iff hα).mpr hss) hle.not_gt
      · rw [heq]
  · intro hsub
    rcases finset_ssubset_or_eq_of_subset hsub with hss | heq
    · exact ((level_lt_level_iff hα).mpr hss).le
    · rw [Fin.le_def, level_val_eq, level_val_eq, heq]

theorem upLevelRaw_lt_iff (hα : IsTwoPlusTwoFree α) {x y : α} :
    upLevelRaw α x < upLevelRaw α y ↔ finStrictUpSet y ⊂ finStrictUpSet x := by
  rw [Fin.lt_def, upLevelRaw_val_eq, upLevelRaw_val_eq]
  constructor
  · intro hlt
    rcases finStrictUpSet_total hα _ (finStrictUpSet_mem_strictUpSetsFinset x) _
        (finStrictUpSet_mem_strictUpSetsFinset y) with hsub | hsub
    · exfalso
      have hfilt : (strictUpSetsFinset α).filter (fun s ↦ finStrictUpSet y ⊂ s) ⊆
          (strictUpSetsFinset α).filter (fun s ↦ finStrictUpSet x ⊂ s) := fun s hs ↦ by
        rw [Finset.mem_filter] at hs ⊢
        exact ⟨hs.1, lt_of_le_of_lt hsub hs.2⟩
      exact (Finset.card_le_card hfilt).not_gt hlt
    · refine Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq ↦ ?_⟩
      rw [heq] at hlt
      exact lt_irrefl _ hlt
  · intro hssub
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, fun heq ↦ ?_⟩)
    · intro s hs
      rw [Finset.mem_filter] at hs ⊢
      exact ⟨hs.1, hssub.trans hs.2⟩
    · have hmem : finStrictUpSet x ∈
          (strictUpSetsFinset α).filter (fun s ↦ finStrictUpSet y ⊂ s) :=
        Finset.mem_filter.mpr ⟨finStrictUpSet_mem_strictUpSetsFinset x, hssub⟩
      rw [← heq] at hmem
      exact (Finset.mem_filter.mp hmem).2.false

theorem upLevelRaw_le_iff (hα : IsTwoPlusTwoFree α) {x y : α} :
    upLevelRaw α x ≤ upLevelRaw α y ↔ finStrictUpSet y ⊆ finStrictUpSet x := by
  constructor
  · intro hle
    rcases finStrictUpSet_total hα _ (finStrictUpSet_mem_strictUpSetsFinset x) _
        (finStrictUpSet_mem_strictUpSetsFinset y) with hsub | hsub
    · rcases finset_ssubset_or_eq_of_subset hsub with hss | heq
      · exact absurd ((upLevelRaw_lt_iff hα).mpr hss) hle.not_gt
      · rw [heq]
    · exact hsub
  · intro hsub
    rcases finset_ssubset_or_eq_of_subset hsub with hss | heq
    · exact ((upLevelRaw_lt_iff hα).mpr hss).le
    · rw [Fin.le_def, upLevelRaw_val_eq, upLevelRaw_val_eq, heq]

private noncomputable def downSetRank (s : Finset α) : ℕ :=
  ((strictDownSetsFinset α).filter (fun t ↦ t ⊂ s)).card

private lemma downSetRank_injOn (hα : IsTwoPlusTwoFree α) :
    Set.InjOn (downSetRank (α := α)) (strictDownSetsFinset α) := by
  intro s₁ hs₁ s₂ hs₂ heq
  rcases finStrictDownSet_total hα s₁ hs₁ s₂ hs₂ with hsub | hsub
  · rcases finset_ssubset_or_eq_of_subset hsub with hss | rfl
    · exfalso
      have hlt : downSetRank s₁ < downSetRank s₂ := by
        refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, fun heq' ↦ ?_⟩)
        · intro t ht
          rw [Finset.mem_filter] at ht ⊢
          exact ⟨ht.1, ht.2.trans hss⟩
        · have hmem : s₁ ∈ (strictDownSetsFinset α).filter (fun t ↦ t ⊂ s₂) :=
            Finset.mem_filter.mpr ⟨hs₁, hss⟩
          rw [← heq'] at hmem
          exact (Finset.mem_filter.mp hmem).2.false
      omega
    · rfl
  · rcases finset_ssubset_or_eq_of_subset hsub with hss | rfl
    · exfalso
      have hlt : downSetRank s₂ < downSetRank s₁ := by
        refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, fun heq' ↦ ?_⟩)
        · intro t ht
          rw [Finset.mem_filter] at ht ⊢
          exact ⟨ht.1, ht.2.trans hss⟩
        · have hmem : s₂ ∈ (strictDownSetsFinset α).filter (fun t ↦ t ⊂ s₁) :=
            Finset.mem_filter.mpr ⟨hs₂, hss⟩
          rw [← heq'] at hmem
          exact (Finset.mem_filter.mp hmem).2.false
      omega
    · rfl

theorem exists_level_eq (hα : IsTwoPlusTwoFree α) (i : Fin (magnitude α)) :
    ∃ x : α, level α x = i := by
  let f : { s : Finset α // s ∈ strictDownSetsFinset α } → Fin (magnitude α) :=
    fun s ↦ ⟨downSetRank s.val,
      finset_chain_card_strict_lt_bounds (strictDownSetsFinset α) s.val s.property⟩
  have hinj : Function.Injective f := fun s₁ s₂ h ↦
    Subtype.ext (downSetRank_injOn hα s₁.property s₂.property (congrArg Fin.val h))
  have hcard : Fintype.card { s : Finset α // s ∈ strictDownSetsFinset α } =
      Fintype.card (Fin (magnitude α)) := by
    rw [Fintype.card_coe, Fintype.card_fin, magnitude_def]
  have hbij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, hcard⟩
  obtain ⟨⟨s, hs⟩, hfs⟩ := hbij.2 i
  simp only [strictDownSetsFinset, Finset.mem_image, Finset.mem_univ, true_and] at hs
  obtain ⟨x, rfl⟩ := hs
  exact ⟨x, Fin.ext (congrArg Fin.val hfs)⟩

private noncomputable def upSetRank (s : Finset α) : ℕ :=
  ((strictUpSetsFinset α).filter (fun t ↦ s ⊂ t)).card

private lemma upSetRank_injOn (hα : IsTwoPlusTwoFree α) :
    Set.InjOn (upSetRank (α := α)) (strictUpSetsFinset α) := by
  intro s₁ hs₁ s₂ hs₂ heq
  rcases finStrictUpSet_total hα s₁ hs₁ s₂ hs₂ with hsub | hsub
  · rcases finset_ssubset_or_eq_of_subset hsub with hss | rfl
    · exfalso
      have hlt : upSetRank s₂ < upSetRank s₁ := by
        refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, fun heq' ↦ ?_⟩)
        · intro t ht
          rw [Finset.mem_filter] at ht ⊢
          exact ⟨ht.1, hss.trans ht.2⟩
        · have hmem : s₂ ∈ (strictUpSetsFinset α).filter (fun t ↦ s₁ ⊂ t) :=
            Finset.mem_filter.mpr ⟨hs₂, hss⟩
          rw [← heq'] at hmem
          exact (Finset.mem_filter.mp hmem).2.false
      omega
    · rfl
  · rcases finset_ssubset_or_eq_of_subset hsub with hss | rfl
    · exfalso
      have hlt : upSetRank s₁ < upSetRank s₂ := by
        refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, fun heq' ↦ ?_⟩)
        · intro t ht
          rw [Finset.mem_filter] at ht ⊢
          exact ⟨ht.1, hss.trans ht.2⟩
        · have hmem : s₁ ∈ (strictUpSetsFinset α).filter (fun t ↦ s₂ ⊂ t) :=
            Finset.mem_filter.mpr ⟨hs₁, hss⟩
          rw [← heq'] at hmem
          exact (Finset.mem_filter.mp hmem).2.false
      omega
    · rfl

theorem exists_upLevelRaw_eq (hα : IsTwoPlusTwoFree α)
    (j : Fin (strictUpSetsFinset α).card) :
    ∃ x : α, upLevelRaw α x = j := by
  let f : { s : Finset α // s ∈ strictUpSetsFinset α } → Fin (strictUpSetsFinset α).card :=
    fun s ↦ ⟨upSetRank s.val,
      finset_chain_card_strict_gt_bounds (strictUpSetsFinset α) s.val s.property⟩
  have hinj : Function.Injective f := fun s₁ s₂ h ↦
    Subtype.ext (upSetRank_injOn hα s₁.property s₂.property (congrArg Fin.val h))
  have hcard : Fintype.card { s : Finset α // s ∈ strictUpSetsFinset α } =
      Fintype.card (Fin (strictUpSetsFinset α).card) := by
    simp [Fintype.card_coe]
  have hbij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, hcard⟩
  obtain ⟨⟨s, hs⟩, hfs⟩ := hbij.2 j
  simp only [strictUpSetsFinset, Finset.mem_image, Finset.mem_univ, true_and] at hs
  obtain ⟨x, rfl⟩ := hs
  exact ⟨x, Fin.ext (congrArg Fin.val hfs)⟩

private lemma card_filter_pos_lt {n : ℕ} (k : Fin n) (hk : 0 < k.val) :
    (Finset.univ.filter (fun m : Fin n ↦ 0 < m.val ∧ m < k)).card = k.val - 1 := by
  have himg : (Finset.univ.filter (fun m : Fin n ↦ 0 < m.val ∧ m < k)).image Fin.val =
      (Finset.range k.val).erase 0 := by
    ext x
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_erase, Finset.mem_range, Fin.lt_def]
    constructor
    · rintro ⟨m, ⟨hm0, hmk⟩, rfl⟩
      exact ⟨hm0.ne', hmk⟩
    · rintro ⟨hx0, hxk⟩
      exact ⟨⟨x, hxk.trans k.isLt⟩, ⟨Nat.pos_of_ne_zero hx0, hxk⟩, rfl⟩
  rw [← Finset.card_image_of_injective _ Fin.val_injective, himg,
    Finset.card_erase_of_mem (Finset.mem_range.mpr hk), Finset.card_range]

private lemma card_filter_lt_fin {n : ℕ} (k : Fin n) :
    (Finset.univ.filter (fun m : Fin n ↦ m < k)).card = k.val := by
  have himg : (Finset.univ.filter (fun m : Fin n ↦ m < k)).image Fin.val = Finset.range k.val := by
    ext m
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_range, Fin.lt_def]
    exact ⟨fun ⟨_, ha, ham⟩ ↦ ham ▸ ha, fun hm ↦ ⟨⟨m, hm.trans k.isLt⟩, hm, rfl⟩⟩
  rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, Finset.card_range]

/-- Shared extraction: given a strict bound `k < (strictUpSetsFinset α).card`, produces `k`
elements whose strict down-sets form a strictly increasing chain of nonempty strict down-sets. -/
private lemma exists_upChain_witnesses (hα : IsTwoPlusTwoFree α) {k : ℕ}
    (hk : k < (strictUpSetsFinset α).card) :
    ∃ v : Fin k → α,
      (∀ t : Fin k, (finStrictDownSet (v t)).Nonempty) ∧
      StrictMono (fun t : Fin k ↦ level α (v t)) ∧
      (∀ (t : Fin k) (z : α), k ≤ (upLevelRaw α z).val → ¬ (z < v t)) := by
  have hup_rep : ∀ j : Fin (strictUpSetsFinset α).card, ∃ u : α, upLevelRaw α u = j :=
    exists_upLevelRaw_eq hα
  choose u hu using hup_rep
  have hwitness : ∀ t : Fin k,
      ∃ v : α, v ∈ finStrictUpSet (u ⟨t.val, by omega⟩) ∧
        v ∉ finStrictUpSet (u ⟨t.val + 1, by omega⟩) := by
    intro t
    have hlt : upLevelRaw α (u ⟨t.val, by omega⟩) < upLevelRaw α (u ⟨t.val + 1, by omega⟩) := by
      rw [hu, hu]; exact Fin.mk_lt_mk.mpr (Nat.lt_succ_self t.val)
    exact Finset.exists_of_ssubset ((upLevelRaw_lt_iff hα).mp hlt)
  choose v hv1 hv2 using hwitness
  refine ⟨v, fun t ↦
      ⟨u ⟨t.val, by omega⟩, mem_finStrictDownSet.mpr (mem_finStrictUpSet.mp (hv1 t))⟩, ?_, ?_⟩
  · intro s t hst
    have hle : upLevelRaw α (u ⟨s.val + 1, by omega⟩) ≤ upLevelRaw α (u ⟨t.val, by omega⟩) := by
      rw [hu, hu]; exact Fin.mk_le_mk.mpr (by omega)
    have hsub_st : finStrictUpSet (u ⟨t.val, by omega⟩) ⊆
        finStrictUpSet (u ⟨s.val + 1, by omega⟩) := (upLevelRaw_le_iff hα).mp hle
    have hwt : u ⟨t.val, by omega⟩ < v t := mem_finStrictUpSet.mp (hv1 t)
    have hnot_ws : ¬ (u ⟨t.val, by omega⟩ < v s) := fun hlt ↦
      hv2 s (hsub_st (mem_finStrictUpSet.mpr hlt))
    rcases finStrictDownSet_total hα _ (finStrictDownSet_mem_strictDownSetsFinset (v s)) _
        (finStrictDownSet_mem_strictDownSetsFinset (v t)) with hsub | hsub
    · refine (level_lt_level_iff hα).mpr (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq ↦ ?_⟩)
      exact hnot_ws (mem_finStrictDownSet.mp (heq ▸ mem_finStrictDownSet.mpr hwt))
    · exfalso
      exact hnot_ws (mem_finStrictDownSet.mp (hsub (mem_finStrictDownSet.mpr hwt)))
  · intro t z hz hlt
    have hle : upLevelRaw α (u ⟨t.val + 1, by omega⟩) ≤ upLevelRaw α z := by
      rw [Fin.le_def, hu]
      exact Nat.succ_le_of_lt (lt_of_lt_of_le t.isLt hz)
    exact hv2 t ((upLevelRaw_le_iff hα).mp hle (mem_finStrictUpSet.mpr hlt))

/-- Shared extraction: given a strict bound `k < magnitude α`, produces `k` elements whose strict
up-sets form a strictly decreasing chain (`StrictMono` in `upLevelRaw`) of strict up-sets. -/
private lemma exists_downChain_witnesses (hα : IsTwoPlusTwoFree α) {k : ℕ}
    (hk : k < magnitude α) :
    ∃ z : Fin k → α,
      StrictMono (fun t : Fin k ↦ upLevelRaw α (z t)) ∧
      (∀ t : Fin k, ∀ w : α, k ≤ (level α w).val → z t < w) := by
  have hdown_rep : ∀ j : Fin (magnitude α), ∃ w : α, level α w = j := exists_level_eq hα
  choose w hw using hdown_rep
  have hwitness : ∀ t : Fin k,
      ∃ z : α, z ∈ finStrictDownSet (w ⟨t.val + 1, by omega⟩) ∧
        z ∉ finStrictDownSet (w ⟨t.val, by omega⟩) := by
    intro t
    have hlt : level α (w ⟨t.val, by omega⟩) < level α (w ⟨t.val + 1, by omega⟩) := by
      rw [hw, hw]; exact Fin.mk_lt_mk.mpr (Nat.lt_succ_self t.val)
    exact Finset.exists_of_ssubset ((level_lt_level_iff hα).mp hlt)
  choose z hz1 hz2 using hwitness
  refine ⟨z, ?_, ?_⟩
  · intro s t hst
    have hle : level α (w ⟨s.val + 1, by omega⟩) ≤ level α (w ⟨t.val, by omega⟩) := by
      rw [hw, hw]; exact Fin.mk_le_mk.mpr (by omega)
    have hsub_st : finStrictDownSet (w ⟨s.val + 1, by omega⟩) ⊆
        finStrictDownSet (w ⟨t.val, by omega⟩) := (level_le_level_iff hα).mp hle
    have hzs_w : z s < w ⟨s.val + 1, by omega⟩ := mem_finStrictDownSet.mp (hz1 s)
    have hnot_zt_w : ¬ (z t < w ⟨s.val + 1, by omega⟩) := fun hlt ↦
      hz2 t (hsub_st (mem_finStrictDownSet.mpr hlt))
    rcases finStrictUpSet_total hα _ (finStrictUpSet_mem_strictUpSetsFinset (z s)) _
        (finStrictUpSet_mem_strictUpSetsFinset (z t)) with hsub | hsub
    · exfalso
      exact hnot_zt_w (mem_finStrictUpSet.mp (hsub (mem_finStrictUpSet.mpr hzs_w)))
    · refine (upLevelRaw_lt_iff hα).mpr (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq ↦ ?_⟩)
      exact hnot_zt_w (mem_finStrictUpSet.mp (heq ▸ mem_finStrictUpSet.mpr hzs_w))
  · intro t u hu
    have hle : level α (w ⟨t.val + 1, by omega⟩) ≤ level α u := by
      rw [Fin.le_def, hw]
      exact Nat.succ_le_of_lt (lt_of_lt_of_le t.isLt hu)
    exact mem_finStrictDownSet.mp ((level_le_level_iff hα).mp hle (hz1 t))

/-- Key bridge lemma: if `x < y`, then `(upLevelRaw α x).val < (level α y).val`. -/
theorem upLevelRaw_val_lt_level_val_of_lt (hα : IsTwoPlusTwoFree α) {x y : α} (hxy : x < y) :
    (upLevelRaw α x).val < (level α y).val := by
  obtain ⟨v, hv_ne, hv_mono, hv_not⟩ :=
    exists_upChain_witnesses hα (upLevelRaw α x).isLt
  obtain ⟨m₀, hm₀⟩ := exists_empty_finStrictDownSet_of_nonempty ⟨x⟩
  have hlv_m₀ : level α m₀ < level α y := by
    rw [level_lt_level_iff hα, hm₀]
    exact Finset.ssubset_iff_subset_ne.mpr ⟨Finset.empty_subset _, fun heq ↦ by
      have : x ∈ (∅ : Finset α) := heq ▸ mem_finStrictDownSet.mpr hxy; simp at this⟩
  have hlv_pos : ∀ t, 0 < (level α (v t)).val := fun t ↦ by
    have h0 : level α m₀ < level α (v t) := by
      rw [level_lt_level_iff hα, hm₀]
      exact Finset.ssubset_iff_subset_ne.mpr ⟨Finset.empty_subset _, fun heq ↦ by
        obtain ⟨w, hw⟩ := hv_ne t; rw [← heq] at hw; simp at hw⟩
    exact lt_of_le_of_lt (Nat.zero_le _) h0
  have hlv_lt : ∀ t, level α (v t) < level α y := fun t ↦ by
    rcases finStrictDownSet_total hα _ (finStrictDownSet_mem_strictDownSetsFinset (v t)) _
        (finStrictDownSet_mem_strictDownSetsFinset y) with hsub | hsub
    · exact (level_lt_level_iff hα).mpr (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq ↦
        hv_not t x le_rfl (mem_finStrictDownSet.mp (heq ▸ mem_finStrictDownSet.mpr hxy))⟩)
    · exfalso
      exact hv_not t x le_rfl (mem_finStrictDownSet.mp (hsub (mem_finStrictDownSet.mpr hxy)))
  let S : Finset (Fin (magnitude α)) := Finset.univ.image fun t ↦ level α (v t)
  have hS_sub : S ⊆ Finset.univ.filter (fun m : Fin (magnitude α) ↦
      0 < m.val ∧ m < level α y) := fun m hm ↦ by
    simp only [S, Finset.mem_image, Finset.mem_univ, true_and] at hm
    obtain ⟨t, rfl⟩ := hm
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlv_pos t, hlv_lt t⟩
  have hpos_y : 0 < (level α y).val := lt_of_le_of_lt (Nat.zero_le _) hlv_m₀
  have hcard := Finset.card_le_card hS_sub
  rw [Finset.card_image_of_injective _ hv_mono.injective, Finset.card_fin,
    card_filter_pos_lt (level α y) hpos_y] at hcard
  omega

private lemma card_strictUpSets_le_magnitude (hα : IsTwoPlusTwoFree α) :
    (strictUpSetsFinset α).card ≤ magnitude α := by
  by_cases hne : IsEmpty α
  · have h1 : strictUpSetsFinset α = ∅ := by simp [strictUpSetsFinset]
    have h2 : strictDownSetsFinset α = ∅ := by simp [strictDownSetsFinset]
    simp [magnitude, h1, h2]
  · rw [not_isEmpty_iff] at hne
    let r := (strictUpSetsFinset α).card
    have hr_pos : 0 < r := Finset.card_pos.mpr ⟨finStrictUpSet hne.some,
      finStrictUpSet_mem_strictUpSetsFinset _⟩
    obtain ⟨v, hv_ne, hv_mono, _⟩ := exists_upChain_witnesses hα (Nat.sub_lt hr_pos zero_lt_one)
    obtain ⟨m₀, hm₀⟩ := exists_empty_finStrictDownSet_of_nonempty hne
    have hm₀_lt : ∀ t, level α m₀ < level α (v t) := fun t ↦ by
      rw [level_lt_level_iff hα, hm₀]
      exact Finset.ssubset_iff_subset_ne.mpr ⟨Finset.empty_subset _, fun heq ↦ by
        obtain ⟨w, hw⟩ := hv_ne t; rw [← heq] at hw; simp at hw⟩
    let S : Finset (Fin (magnitude α)) :=
      insert (level α m₀) (Finset.univ.image fun t ↦ level α (v t))
    have hnotmem : level α m₀ ∉ Finset.univ.image (fun t ↦ level α (v t)) := by
      simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      intro t ht; exact (hm₀_lt t).ne ht.symm
    have hcard : S.card = r := by
      rw [Finset.card_insert_of_notMem hnotmem,
        Finset.card_image_of_injective _ hv_mono.injective, Finset.card_fin]
      omega
    have hle : S.card ≤ Fintype.card (Fin (magnitude α)) := Finset.card_le_univ S
    simpa [hcard] using hle

/-- In any finite $(2+2)$-free poset, the number of distinct strict down-sets equals the number of
distinct strict up-sets. -/
theorem card_strictDownSets_eq_card_strictUpSets (hα : IsTwoPlusTwoFree α) :
    (strictDownSetsFinset α).card = (strictUpSetsFinset α).card := by
  have h1 : (strictUpSetsFinset α).card ≤ (strictDownSetsFinset α).card :=
    card_strictUpSets_le_magnitude hα
  have hdual : IsTwoPlusTwoFree αᵒᵈ := (isTwoPlusTwoFree_dual_iff α).mpr hα
  have h2 := card_strictUpSets_le_magnitude hdual
  have hdown_eq : ∀ y : α, finStrictDownSet (toDual y) = (finStrictUpSet y).image toDual := by
    intro y; ext z
    simp only [Finset.mem_image, mem_finStrictDownSet, mem_finStrictUpSet]
    exact ⟨fun hz ↦ ⟨ofDual z, hz, rfl⟩, by rintro ⟨a, ha, rfl⟩; exact ha⟩
  have hup_eq : ∀ y : α, finStrictUpSet (toDual y) = (finStrictDownSet y).image toDual := by
    intro y; ext z
    simp only [Finset.mem_image, mem_finStrictUpSet, mem_finStrictDownSet]
    exact ⟨fun hz ↦ ⟨ofDual z, hz, rfl⟩, by rintro ⟨a, ha, rfl⟩; exact ha⟩
  have hcard_down : (strictDownSetsFinset αᵒᵈ).card = (strictUpSetsFinset α).card := by
    have himg : strictDownSetsFinset αᵒᵈ =
        (strictUpSetsFinset α).image (Finset.image toDual) := by
      ext s
      simp only [strictDownSetsFinset, strictUpSetsFinset, Finset.mem_image, Finset.mem_univ,
        true_and]
      exact ⟨fun ⟨x, hx⟩ ↦ ⟨finStrictUpSet (ofDual x), ⟨ofDual x, rfl⟩, hx ▸ (hdown_eq _).symm⟩,
        fun ⟨_, ⟨x, rfl⟩, hs⟩ ↦ ⟨toDual x, hs ▸ hdown_eq x⟩⟩
    rw [himg, Finset.card_image_of_injective]
    intro a b hab; ext x
    have hx : toDual x ∈ a.image toDual ↔ toDual x ∈ b.image toDual := by rw [hab]
    simpa using hx
  have hcard_up : (strictUpSetsFinset αᵒᵈ).card = (strictDownSetsFinset α).card := by
    have himg : strictUpSetsFinset αᵒᵈ =
        (strictDownSetsFinset α).image (Finset.image toDual) := by
      ext s
      simp only [strictUpSetsFinset, strictDownSetsFinset, Finset.mem_image, Finset.mem_univ,
        true_and]
      exact ⟨fun ⟨x, hx⟩ ↦ ⟨finStrictDownSet (ofDual x), ⟨ofDual x, rfl⟩, hx ▸ (hup_eq _).symm⟩,
        fun ⟨_, ⟨x, rfl⟩, hs⟩ ↦ ⟨toDual x, hs ▸ hup_eq x⟩⟩
    rw [himg, Finset.card_image_of_injective]
    intro a b hab; ext x
    have hx : toDual x ∈ a.image toDual ↔ toDual x ∈ b.image toDual := by rw [hab]
    simpa using hx
  rw [magnitude_def, hcard_down, hcard_up] at h2
  omega

/-- Magnitude of the dual poset equals magnitude of `α` for finite $(2+2)$-free posets. -/
theorem magnitude_dual (hα : IsTwoPlusTwoFree α) : magnitude αᵒᵈ = magnitude α := by
  have hdown_eq : ∀ y : α, finStrictDownSet (toDual y) = (finStrictUpSet y).image toDual := by
    intro y; ext z
    simp only [Finset.mem_image, mem_finStrictDownSet, mem_finStrictUpSet]
    exact ⟨fun hz ↦ ⟨ofDual z, hz, rfl⟩, by rintro ⟨a, ha, rfl⟩; exact ha⟩
  have himg : strictDownSetsFinset αᵒᵈ =
      (strictUpSetsFinset α).image (Finset.image toDual) := by
    ext s
    simp only [strictDownSetsFinset, strictUpSetsFinset, Finset.mem_image, Finset.mem_univ,
      true_and]
    exact ⟨fun ⟨x, hx⟩ ↦ ⟨finStrictUpSet (ofDual x), ⟨ofDual x, rfl⟩, hx ▸ (hdown_eq _).symm⟩,
      fun ⟨_, ⟨x, rfl⟩, hs⟩ ↦ ⟨toDual x, hs ▸ hdown_eq x⟩⟩
  rw [magnitude_def, himg, Finset.card_image_of_injective]
  · exact (card_strictDownSets_eq_card_strictUpSets hα).symm
  · intro a b hab; ext x
    have hx : toDual x ∈ a.image toDual ↔ toDual x ∈ b.image toDual := by rw [hab]
    simpa using hx

/-- The **up-level** of `x : α` in a finite $(2+2)$-free poset, indexed in `Fin (magnitude α)`. -/
def uplevel (hα : IsTwoPlusTwoFree α) (x : α) : Fin (magnitude α) :=
  (upLevelRaw α x).cast (card_strictDownSets_eq_card_strictUpSets hα).symm

@[simp]
theorem uplevel_val (hα : IsTwoPlusTwoFree α) (x : α) :
    (uplevel hα x).val = (upLevelRaw α x).val := by
  rfl

theorem uplevel_lt_uplevel_iff (hα : IsTwoPlusTwoFree α) {x y : α} :
    uplevel hα x < uplevel hα y ↔ finStrictUpSet y ⊂ finStrictUpSet x := by
  simp only [Fin.lt_def, uplevel_val]
  exact upLevelRaw_lt_iff hα

theorem uplevel_le_uplevel_iff (hα : IsTwoPlusTwoFree α) {x y : α} :
    uplevel hα x ≤ uplevel hα y ↔ finStrictUpSet y ⊆ finStrictUpSet x := by
  simp only [Fin.le_def, uplevel_val]
  exact upLevelRaw_le_iff hα

theorem exists_uplevel_eq (hα : IsTwoPlusTwoFree α) (j : Fin (magnitude α)) :
    ∃ x : α, uplevel hα x = j := by
  obtain ⟨x, hx⟩ := exists_upLevelRaw_eq hα (j.cast (card_strictDownSets_eq_card_strictUpSets hα))
  have hv : (upLevelRaw α x).val = (j.cast (card_strictDownSets_eq_card_strictUpSets hα)).val :=
    congrArg Fin.val hx
  exact ⟨x, Fin.ext hv⟩

/-- Every element satisfies `level x ≤ uplevel x` (the Fishburn matrix is upper triangular). -/
theorem level_le_uplevel (hα : IsTwoPlusTwoFree α) (x : α) :
    level α x ≤ uplevel hα x := by
  obtain ⟨z, hz_mono, hz_lt⟩ := exists_downChain_witnesses hα (level α x).isLt
  have hz_lt_ux : ∀ t, upLevelRaw α (z t) < upLevelRaw α x := fun t ↦ by
    have hx_in : x ∈ finStrictUpSet (z t) := mem_finStrictUpSet.mpr (hz_lt t x le_rfl)
    have hx_notin : x ∉ finStrictUpSet x := by simp
    rcases finStrictUpSet_total hα _ (finStrictUpSet_mem_strictUpSetsFinset x) _
        (finStrictUpSet_mem_strictUpSetsFinset (z t)) with hsub | hsub
    · refine (upLevelRaw_lt_iff hα).mpr (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq ↦ ?_⟩)
      rw [heq] at hx_notin; exact hx_notin hx_in
    · exfalso; exact hx_notin (hsub hx_in)
  let S : Finset (Fin (strictUpSetsFinset α).card) := Finset.univ.image fun t ↦ upLevelRaw α (z t)
  have hS_sub : S ⊆ Finset.univ.filter (· < upLevelRaw α x) := fun k hk ↦ by
    simp only [S, Finset.mem_image, Finset.mem_univ, true_and] at hk
    obtain ⟨t, rfl⟩ := hk
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz_lt_ux t⟩
  have hcard := Finset.card_le_card hS_sub
  rw [Finset.card_image_of_injective _ hz_mono.injective, Finset.card_fin,
    card_filter_lt_fin (upLevelRaw α x)] at hcard
  exact Fin.le_def.mpr hcard

/-- Fundamental order characterization: `x < y ↔ uplevel x < level y`. -/
theorem lt_iff_uplevel_lt_level (hα : IsTwoPlusTwoFree α) (x y : α) :
    x < y ↔ (uplevel hα x).val < (level α y).val := by
  constructor
  · intro hxy
    simpa [uplevel_val] using upLevelRaw_val_lt_level_val_of_lt hα hxy
  · intro hlt
    by_contra hnot
    obtain ⟨z, hz_mono, hz_lt⟩ := exists_downChain_witnesses hα (level α y).isLt
    have hz_lt_ux : ∀ t, upLevelRaw α (z t) < upLevelRaw α x := fun t ↦ by
      have hy_in : y ∈ finStrictUpSet (z t) := mem_finStrictUpSet.mpr (hz_lt t y le_rfl)
      have hy_notin : y ∉ finStrictUpSet x := by simpa [mem_finStrictUpSet] using hnot
      rcases finStrictUpSet_total hα _ (finStrictUpSet_mem_strictUpSetsFinset x) _
          (finStrictUpSet_mem_strictUpSetsFinset (z t)) with hsub | hsub
      · refine (upLevelRaw_lt_iff hα).mpr (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq ↦ ?_⟩)
        rw [heq] at hy_notin; exact hy_notin hy_in
      · exfalso; exact hy_notin (hsub hy_in)
    let S : Finset (Fin (strictUpSetsFinset α).card) :=
      Finset.univ.image fun t ↦ upLevelRaw α (z t)
    have hS_sub : S ⊆ Finset.univ.filter (· < upLevelRaw α x) := fun k hk ↦ by
      simp only [S, Finset.mem_image, Finset.mem_univ, true_and] at hk
      obtain ⟨t, rfl⟩ := hk
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz_lt_ux t⟩
    have hcard := Finset.card_le_card hS_sub
    rw [Finset.card_image_of_injective _ hz_mono.injective, Finset.card_fin,
      card_filter_lt_fin (upLevelRaw α x)] at hcard
    rw [uplevel_val] at hlt
    omega

end

/-- A finite poset is an interval order if and only if it is $(2+2)$-free. -/
theorem isIntervalOrder_iff_isTwoPlusTwoFree {α : Type u} [Finite α] [PartialOrder α] :
    IsIntervalOrder α ↔ IsTwoPlusTwoFree α := by
  refine ⟨IsIntervalOrder.isTwoPlusTwoFree, fun hα ↦ ?_⟩
  have := Fintype.ofFinite α
  classical
  refine ⟨ULift.{u} ℕ, inferInstance,
    fun x ↦ ULift.up (level α x).val,
    fun x ↦ ULift.up (uplevel hα x).val,
    fun x ↦ level_le_uplevel hα x,
    fun x y ↦ lt_iff_uplevel_lt_level hα x y⟩

private lemma image_ssubset_image_iff {γ₁ γ₂ : Type*} [DecidableEq γ₂] {f : γ₁ → γ₂}
    (hf : Function.Injective f) {s t : Finset γ₁} :
    s.image f ⊂ t.image f ↔ s ⊂ t := by
  simp only [Finset.ssubset_iff_subset_ne, Finset.image_subset_image_iff hf,
    ne_eq, (Finset.image_injective hf).eq_iff]

/-- Order-isomorphism preserves `magnitude`. -/
theorem magnitude_eq_of_orderIso {α β : Type*} [Fintype α] [DecidableEq α] [PartialOrder α]
    [DecidableLT α] [Fintype β] [DecidableEq β] [PartialOrder β] [DecidableLT β]
    (e : α ≃o β) : magnitude α = magnitude β := by
  rw [magnitude_def, magnitude_def]
  have himg : strictDownSetsFinset β =
      (strictDownSetsFinset α).image (Finset.image e) := by
    ext s
    simp only [strictDownSetsFinset, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨y, rfl⟩
      refine ⟨finStrictDownSet (e.symm y), ⟨e.symm y, rfl⟩, ?_⟩
      ext z
      simp only [Finset.mem_image, mem_finStrictDownSet]
      exact ⟨by rintro ⟨a, ha, rfl⟩; exact (e.lt_iff_lt.mpr ha).trans_eq (e.apply_symm_apply y),
        fun hz ↦ ⟨e.symm z, e.symm.lt_iff_lt.mpr hz, e.apply_symm_apply z⟩⟩
    · rintro ⟨t, ⟨x, rfl⟩, rfl⟩
      refine ⟨e x, ?_⟩
      ext z
      simp only [Finset.mem_image, mem_finStrictDownSet]
      exact ⟨fun hz ↦ ⟨e.symm z, by simpa using e.symm.lt_iff_lt.mpr hz, e.apply_symm_apply z⟩,
        by rintro ⟨a, ha, rfl⟩; exact e.lt_iff_lt.mpr ha⟩
  rw [himg, Finset.card_image_of_injective]
  intro a b hab
  ext x
  have hx : e x ∈ a.image e ↔ e x ∈ b.image e := by rw [hab]
  simpa [e.injective.eq_iff] using hx

private lemma image_finStrictDownSet {α β : Type*} [Fintype α] [PartialOrder α] [DecidableLT α]
    [Fintype β] [DecidableEq β] [PartialOrder β] [DecidableLT β]
    (e : α ≃o β) (a : α) :
    (finStrictDownSet a).image e = finStrictDownSet (e a) := by
  ext z
  simp only [Finset.mem_image, mem_finStrictDownSet]
  exact ⟨by rintro ⟨u, hu, rfl⟩; exact e.lt_iff_lt.mpr hu,
    fun hz ↦ ⟨e.symm z, by simpa using e.symm.lt_iff_lt.mpr hz, e.apply_symm_apply z⟩⟩

private lemma image_finStrictUpSet {α β : Type*} [Fintype α] [PartialOrder α] [DecidableLT α]
    [Fintype β] [DecidableEq β] [PartialOrder β] [DecidableLT β]
    (e : α ≃o β) (a : α) :
    (finStrictUpSet a).image e = finStrictUpSet (e a) := by
  ext z
  simp only [Finset.mem_image, mem_finStrictUpSet]
  exact ⟨by rintro ⟨u, hu, rfl⟩; exact e.lt_iff_lt.mpr hu,
    fun hz ↦ ⟨e.symm z, by simpa using e.symm.lt_iff_lt.mpr hz, e.apply_symm_apply z⟩⟩

/-- Order-isomorphism preserves `level`. -/
theorem level_orderIso {α β : Type*} [Fintype α] [DecidableEq α] [PartialOrder α]
    [DecidableLT α] [Fintype β] [DecidableEq β] [PartialOrder β] [DecidableLT β]
    (e : α ≃o β) (x : α) :
    (level β (e x)).val = (level α x).val := by
  rw [level_val_eq, level_val_eq]
  have himg : (strictDownSetsFinset β).filter (fun s ↦ s ⊂ finStrictDownSet (e x)) =
      ((strictDownSetsFinset α).filter (fun s ↦ s ⊂ finStrictDownSet x)).image
        (Finset.image e) := by
    ext s
    simp only [Finset.mem_image, Finset.mem_filter, strictDownSetsFinset, Finset.mem_univ,
      true_and]
    constructor
    · rintro ⟨⟨a, rfl⟩, hsub⟩
      refine ⟨finStrictDownSet (e.symm a), ⟨⟨e.symm a, rfl⟩, ?_⟩, ?_⟩
      · have heq1 : finStrictDownSet a = (finStrictDownSet (e.symm a)).image e := by
          rw [image_finStrictDownSet e (e.symm a), e.apply_symm_apply]
        have heq2 : finStrictDownSet (e x) = (finStrictDownSet x).image e :=
          (image_finStrictDownSet e x).symm
        rw [heq1, heq2] at hsub
        exact (image_ssubset_image_iff e.injective).mp hsub
      · rw [image_finStrictDownSet e (e.symm a), e.apply_symm_apply]
    · rintro ⟨t, ⟨⟨a, rfl⟩, hsub⟩, rfl⟩
      refine ⟨⟨e a, (image_finStrictDownSet e a).symm⟩, ?_⟩
      rw [← image_finStrictDownSet e x]
      exact (image_ssubset_image_iff e.injective).mpr hsub
  rw [himg, Finset.card_image_of_injective]
  intro s₁ s₂ hs
  ext u
  have hu : e u ∈ s₁.image e ↔ e u ∈ s₂.image e := by rw [hs]
  simpa [e.injective.eq_iff] using hu

/-- Order-isomorphism preserves `uplevel`. -/
theorem uplevel_orderIso {α β : Type*} [Fintype α] [DecidableEq α] [PartialOrder α]
    [DecidableLT α] [Fintype β] [DecidableEq β] [PartialOrder β] [DecidableLT β]
    (e : α ≃o β) (hα : IsTwoPlusTwoFree α) (x : α) :
    (uplevel ((isTwoPlusTwoFree_iff_of_orderIso e).mp hα) (e x)).val = (uplevel hα x).val := by
  simp only [uplevel_val, upLevelRaw_val_eq]
  have himg : (strictUpSetsFinset β).filter (fun s ↦ finStrictUpSet (e x) ⊂ s) =
      ((strictUpSetsFinset α).filter (fun s ↦ finStrictUpSet x ⊂ s)).image
        (Finset.image e) := by
    ext s
    simp only [Finset.mem_image, Finset.mem_filter, strictUpSetsFinset, Finset.mem_univ,
      true_and]
    constructor
    · rintro ⟨⟨a, rfl⟩, hsub⟩
      refine ⟨finStrictUpSet (e.symm a), ⟨⟨e.symm a, rfl⟩, ?_⟩, ?_⟩
      · have heq1 : finStrictUpSet a = (finStrictUpSet (e.symm a)).image e := by
          rw [image_finStrictUpSet e (e.symm a), e.apply_symm_apply]
        have heq2 : finStrictUpSet (e x) = (finStrictUpSet x).image e :=
          (image_finStrictUpSet e x).symm
        rw [heq1, heq2] at hsub
        exact (image_ssubset_image_iff e.injective).mp hsub
      · rw [image_finStrictUpSet e (e.symm a), e.apply_symm_apply]
    · rintro ⟨t, ⟨⟨a, rfl⟩, hsub⟩, rfl⟩
      refine ⟨⟨e a, (image_finStrictUpSet e a).symm⟩, ?_⟩
      rw [← image_finStrictUpSet e x]
      exact (image_ssubset_image_iff e.injective).mpr hsub
  rw [himg, Finset.card_image_of_injective]
  intro s₁ s₂ hs
  ext u
  have hu : e u ∈ s₁.image e ↔ e u ∈ s₂.image e := by rw [hs]
  simpa [e.injective.eq_iff] using hu

private lemma chain_trichotomy_card {β : Type*} [DecidableEq β]
    (C : Finset (Finset β)) (htot : ∀ s ∈ C, ∀ t ∈ C, s ⊆ t ∨ t ⊆ s)
    {U : Finset β} (hU : U ∈ C) :
    (C.filter (· ⊂ U)).card + 1 + (C.filter (U ⊂ ·)).card = C.card := by
  have hdisj1 : Disjoint (C.filter (· ⊂ U)) {U} :=
    Finset.disjoint_singleton_right.mpr (fun h ↦ (Finset.mem_filter.mp h).2.false)
  have hdisj2 : Disjoint (C.filter (· ⊂ U) ∪ {U}) (C.filter (U ⊂ ·)) := by
    rw [Finset.disjoint_left]
    intro s hs1 hs2
    have hUs : U ⊂ s := (Finset.mem_filter.mp hs2).2
    rcases Finset.mem_union.mp hs1 with hs' | hs'
    · exact (Finset.mem_filter.mp hs').2.not_gt hUs
    · rw [Finset.mem_singleton.mp hs'] at hUs; exact hUs.false
  have hunion : (C.filter (· ⊂ U) ∪ {U}) ∪ C.filter (U ⊂ ·) = C := by
    ext s
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ((⟨hs, _⟩ | rfl) | ⟨hs, _⟩) <;> assumption
    · intro hs
      rcases htot s hs U hU with hsub | hsub
      · rcases finset_ssubset_or_eq_of_subset hsub with hss | rfl
        · exact Or.inl (Or.inl ⟨hs, hss⟩)
        · exact Or.inl (Or.inr rfl)
      · rcases finset_ssubset_or_eq_of_subset hsub with hss | heq
        · exact Or.inr ⟨hs, hss⟩
        · exact Or.inl (Or.inr heq.symm)
  calc (C.filter (· ⊂ U)).card + 1 + (C.filter (U ⊂ ·)).card
      = (C.filter (· ⊂ U) ∪ {U}).card + (C.filter (U ⊂ ·)).card := by
        rw [Finset.card_union_of_disjoint hdisj1, Finset.card_singleton]
    _ = ((C.filter (· ⊂ U) ∪ {U}) ∪ C.filter (U ⊂ ·)).card :=
        (Finset.card_union_of_disjoint hdisj2).symm
    _ = C.card := by rw [hunion]

section
variable {α : Type*} [Fintype α] [DecidableEq α] [PartialOrder α] [DecidableLT α]

/-- In the dual poset `αᵒᵈ`, the level of `toDual x` equals `(uplevel x).rev`. -/
theorem level_toDual (hα : IsTwoPlusTwoFree α) (x : α) :
    (level αᵒᵈ (toDual x)).val = (uplevel hα x).rev.val := by
  rw [level_val_eq]
  have hdown_eq : ∀ y : α, finStrictDownSet (toDual y) = (finStrictUpSet y).image toDual := by
    intro y; ext z
    simp only [Finset.mem_image, mem_finStrictDownSet, mem_finStrictUpSet]
    exact ⟨fun hz ↦ ⟨ofDual z, hz, rfl⟩, by rintro ⟨a, ha, rfl⟩; exact ha⟩
  have hbij : (strictDownSetsFinset αᵒᵈ).filter (fun s ↦ s ⊂ finStrictDownSet (toDual x)) =
      ((strictUpSetsFinset α).filter (fun t ↦ t ⊂ finStrictUpSet x)).image
        (Finset.image toDual) := by
    ext s
    simp only [Finset.mem_image, Finset.mem_filter, strictDownSetsFinset, strictUpSetsFinset,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨a, rfl⟩, hsub⟩
      refine ⟨finStrictUpSet (ofDual a), ⟨⟨ofDual a, rfl⟩, ?_⟩, (hdown_eq (ofDual a)).symm⟩
      rw [show a = toDual (ofDual a) from rfl, hdown_eq, hdown_eq] at hsub
      exact (image_ssubset_image_iff toDual.injective).mp hsub
    · rintro ⟨t, ⟨⟨a, rfl⟩, hsub⟩, rfl⟩
      refine ⟨⟨toDual a, hdown_eq a⟩, ?_⟩
      rw [hdown_eq x]
      exact (image_ssubset_image_iff toDual.injective).mpr hsub
  rw [hbij, Finset.card_image_of_injective]
  swap
  · intro s₁ s₂ hs; ext u
    have hu : toDual u ∈ s₁.image toDual ↔ toDual u ∈ s₂.image toDual := by rw [hs]
    simpa using hu
  have hpart := chain_trichotomy_card (strictUpSetsFinset α) (finStrictUpSet_total hα)
    (finStrictUpSet_mem_strictUpSetsFinset x)
  have hup_val : ((strictUpSetsFinset α).filter (finStrictUpSet x ⊂ ·)).card =
      (uplevel hα x).val := by
    rw [uplevel_val, upLevelRaw_val_eq]
  have hmag : magnitude α = (strictUpSetsFinset α).card :=
    card_strictDownSets_eq_card_strictUpSets hα
  rw [Fin.val_rev]
  omega

/-- In the dual poset `αᵒᵈ`, the up-level of `toDual x` equals `(level x).rev`. -/
theorem uplevel_toDual (hα : IsTwoPlusTwoFree α) (x : α) :
    (uplevel ((isTwoPlusTwoFree_dual_iff α).mpr hα) (toDual x)).val = (level α x).rev.val := by
  rw [uplevel_val, upLevelRaw_val_eq]
  have hup_eq : ∀ y : α, finStrictUpSet (toDual y) = (finStrictDownSet y).image toDual := by
    intro y; ext z
    simp only [Finset.mem_image, mem_finStrictUpSet, mem_finStrictDownSet]
    exact ⟨fun hz ↦ ⟨ofDual z, hz, rfl⟩, by rintro ⟨a, ha, rfl⟩; exact ha⟩
  have hbij : (strictUpSetsFinset αᵒᵈ).filter (fun s ↦ finStrictUpSet (toDual x) ⊂ s) =
      ((strictDownSetsFinset α).filter (fun t ↦ finStrictDownSet x ⊂ t)).image
        (Finset.image toDual) := by
    ext s
    simp only [Finset.mem_image, Finset.mem_filter, strictUpSetsFinset, strictDownSetsFinset,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨a, rfl⟩, hsub⟩
      refine ⟨finStrictDownSet (ofDual a), ⟨⟨ofDual a, rfl⟩, ?_⟩, (hup_eq (ofDual a)).symm⟩
      rw [show a = toDual (ofDual a) from rfl, hup_eq, hup_eq] at hsub
      exact (image_ssubset_image_iff toDual.injective).mp hsub
    · rintro ⟨t, ⟨⟨a, rfl⟩, hsub⟩, rfl⟩
      refine ⟨⟨toDual a, hup_eq a⟩, ?_⟩
      rw [hup_eq x]
      exact (image_ssubset_image_iff toDual.injective).mpr hsub
  rw [hbij, Finset.card_image_of_injective]
  swap
  · intro s₁ s₂ hs; ext u
    have hu : toDual u ∈ s₁.image toDual ↔ toDual u ∈ s₂.image toDual := by rw [hs]
    simpa using hu
  have hpart := chain_trichotomy_card (strictDownSetsFinset α) (finStrictDownSet_total hα)
    (finStrictDownSet_mem_strictDownSetsFinset x)
  rw [Fin.val_rev, level_val_eq, magnitude_def]
  omega

end

end FiniteLevels

section Witnesses

/-- The canonical obstruction `PaperLib.Order.TwoPlusTwo` is not $(2+2)$-free. -/
theorem not_isTwoPlusTwoFree_twoPlusTwo : ¬ IsTwoPlusTwoFree TwoPlusTwo := by
  simp only [isTwoPlusTwoFree_iff, not_isEmpty_iff]
  exact ⟨RelEmbedding.refl _⟩

/-- Any linear order (such as `Fin 3`) is $(2+2)$-free. -/
theorem isTwoPlusTwoFree_of_linearOrder (α : Type*) [LinearOrder α] :
    IsTwoPlusTwoFree α := by
  rw [isTwoPlusTwoFree_iff_forall]
  intro a b c d hab hcd
  rcases le_total a d with had | hda
  · exact Or.inl had
  · exact Or.inr ((hcd.le.trans hda).trans hab.le)

/-- `Fin 3` is a self-dual $(2+2)$-free poset. -/
theorem isSelfDualPoset_fin_three : IsSelfDualPoset (Fin 3) := by
  refine ⟨⟨⟨fun i ↦ toDual i.rev, fun i ↦ (ofDual i).rev, fun i ↦ by simp,
    fun i ↦ by simp⟩, fun {i j} ↦ by simp [Fin.rev_le_rev]⟩⟩

end Witnesses

end PaperLib.Order
