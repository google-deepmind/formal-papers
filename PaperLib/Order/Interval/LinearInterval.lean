/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Order.Interval.Finset.Basic
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Data.Set.Card
import TauCeti.Order.Chain

/-!
# Linear Intervals in Partial Orders

This module develops the general order-theoretic theory of linear intervals `[a, b]` of finite
length `ℓ` (`Order.IsLinearInterval`) in a partial order `α`, i.e., intervals `Set.Icc a b` that
are nonempty (`a ≤ b`), totally ordered (`IsChain (· ≤ ·) (Set.Icc a b)`), and of cardinality
`ℓ + 1`. All results are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions

* `Order.IsLinearInterval`: predicate stating that `[a, b]` is a chain of cardinality `ℓ + 1`.
* `Order.instDecidableIsLinearInterval`: computable decidability in locally finite partial orders
  with decidable `(· ≤ ·)`.
* `Order.linearIntervalsFinset`: finset of pairs `(a, b)` in a finite partial order forming a
  linear interval of length `ℓ`.
* `OrderIso.linearIntervalsEquiv`: equivalence on linear intervals of length `ℓ` induced by an
  order isomorphism `α ≃o β`.

## Main results

* `Order.isLinearInterval_zero_iff`, `Order.isLinearInterval_one_iff`,
  `Order.isLinearInterval_two_iff`: characterizations of linear intervals of length `0` (`a = b`),
  `1` (`a ⋖ b`), and `2` (`a ⋖ c ⋖ b` with unique intermediate element `c`).
* `Order.exists_covBy_and_isLinearInterval_of_isLinearInterval_succ`,
  `Order.isLinearInterval_of_covBy_of_isLinearInterval`, `Order.isLinearInterval_succ_iff`:
  unique predecessor-cover decomposition and inductive characterization for successor lengths
  `ℓ + 1`.
* `Order.isLinearInterval_iff_finset`, `Order.mem_linearIntervalsFinset`,
  `Order.card_linearIntervalsFinset`: `Finset.Icc` characterization and finite enumeration counts.
* `OrderIso.isLinearInterval_iff`, `OrderIso.natCard_linearIntervals_eq`,
  `OrderIso.card_linearIntervals_eq`: invariance of linear intervals and their cardinalities under
  order isomorphisms.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Vol. 1, 2nd ed., Cambridge Studies in Advanced
  Mathematics 49, Cambridge University Press, 2012, `ISBN 978-1-107-60262-5`.
* B. A. Davey and H. A. Priestley, *Introduction to Lattices and Order*, 2nd ed., Cambridge
  University Press, New York, 2002, `doi:10.1017/cbo9780511809088`, `ISBN 0-521-78451-4`,
  `MR1902334`.
* G. Grätzer, *Lattice Theory: Foundation*, Springer, Basel, 2011,
  `doi:10.1007/978-3-0348-0018-1`, `ISBN 978-3-0348-0018-1`, `MR2768581`.
* Cesar Ceballos, Clément Chenevière, *On linear intervals in the alt $ν$-Tamari lattices*,
  arXiv:2305.02250 (2023) (source licensed under CC BY 4.0).

## Tags

linear interval, partial order, covering relation, chain, order isomorphism
-/

public section

namespace Order

section LinearIntervalDef

variable {α : Type*} [PartialOrder α] {a b b' : α} {ℓ : ℕ}

/-- A closed interval `[a, b]` in a partial order `α` is a *linear interval of length `ℓ`* if
`a ≤ b`, `Set.Icc a b` is a chain, and `Nat.card (Set.Icc a b) = ℓ + 1`. -/
@[expose]
def IsLinearInterval (a b : α) (ℓ : ℕ) : Prop :=
  a ≤ b ∧ IsChain (· ≤ ·) (Set.Icc a b) ∧ Nat.card (Set.Icc a b) = ℓ + 1

/-- Definitional equality for `Order.IsLinearInterval`. -/
theorem isLinearInterval_def (a b : α) (ℓ : ℕ) :
    IsLinearInterval a b ℓ =
      (a ≤ b ∧ IsChain (· ≤ ·) (Set.Icc a b) ∧ Nat.card (Set.Icc a b) = ℓ + 1) := rfl

/-- Logical expansion of `Order.IsLinearInterval`. -/
@[grind =] theorem isLinearInterval_iff (a b : α) (ℓ : ℕ) :
    IsLinearInterval a b ℓ ↔
      a ≤ b ∧ IsChain (· ≤ ·) (Set.Icc a b) ∧ Nat.card (Set.Icc a b) = ℓ + 1 := Iff.rfl

/-- Endpoint inequality from `Order.IsLinearInterval`. -/
theorem IsLinearInterval.le (h : IsLinearInterval a b ℓ) : a ≤ b := h.1

/-- Chain property on `Set.Icc a b` from `Order.IsLinearInterval`. -/
theorem IsLinearInterval.isChain (h : IsLinearInterval a b ℓ) :
    IsChain (· ≤ ·) (Set.Icc a b) := h.2.1

/-- Cardinality of `Set.Icc a b` from `Order.IsLinearInterval`. -/
theorem IsLinearInterval.natCard_Icc (h : IsLinearInterval a b ℓ) :
    Nat.card (Set.Icc a b) = ℓ + 1 := h.2.2

/-- Finiteness of `Set.Icc a b` from `Order.IsLinearInterval`. -/
theorem IsLinearInterval.finite_Icc (h : IsLinearInterval a b ℓ) : (Set.Icc a b).Finite :=
  Nat.finite_of_card_ne_zero (h.natCard_Icc ▸ Nat.succ_ne_zero ℓ)

private lemma ne_of_ncard_Icc_ge_two (hcard : 2 ≤ (Set.Icc a b).ncard) : a ≠ b := by
  rintro rfl
  rw [Set.Icc_self, Set.ncard_singleton] at hcard
  omega

/-- Linear intervals of length `0` are precisely singleton intervals `a = b`. -/
@[simp, grind =] theorem isLinearInterval_zero_iff :
    IsLinearInterval a b 0 ↔ a = b := by
  constructor
  · rintro ⟨hab, _, hcard⟩
    rw [zero_add, Nat.card_eq_one_iff_unique] at hcard
    have hsub : Subsingleton (Set.Icc a b) := hcard.1
    exact congrArg Subtype.val
      (hsub.elim ⟨a, Set.left_mem_Icc.mpr hab⟩ ⟨b, Set.right_mem_Icc.mpr hab⟩)
  · rintro rfl
    refine ⟨le_rfl, ?_, ?_⟩
    · rw [Set.Icc_self]; exact IsChain.singleton
    · rw [Set.Icc_self, Nat.card_coe_set_eq, Set.ncard_singleton]

/-- Linear intervals of length `1` are precisely covering relations `a ⋖ b`. -/
theorem isLinearInterval_one_iff : IsLinearInterval a b 1 ↔ a ⋖ b := by
  constructor
  · rintro ⟨hab, _, hcard⟩
    rw [Nat.card_coe_set_eq] at hcard
    have hfin : (Set.Icc a b).Finite := Set.finite_of_ncard_ne_zero (by omega)
    have hne : a ≠ b := ne_of_ncard_Icc_ge_two (by omega)
    refine ⟨lt_of_le_of_ne hab hne, fun z haz hzb ↦ ?_⟩
    have hsub : ({a, z, b} : Set α) ⊆ Set.Icc a b := fun w hw ↦ by
      rcases hw with rfl | rfl | rfl
      · exact Set.left_mem_Icc.mpr hab
      · exact ⟨haz.le, hzb.le⟩
      · exact Set.right_mem_Icc.mpr hab
    have hle := Set.ncard_le_ncard hsub hfin
    rw [Set.ncard_insert_of_notMem (by simp [haz.ne, hne]), Set.ncard_pair hzb.ne] at hle
    omega
  · intro hcov
    have hset : Set.Icc a b = {a, b} := by
      ext x
      simp only [Set.mem_Icc, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hax, hxb⟩
        exact (eq_or_lt_of_le hax).elim (fun h ↦ Or.inl h.symm) fun hlt ↦
          Or.inr ((hcov.eq_or_eq hax hxb).resolve_left hlt.ne')
      · rintro (rfl | rfl) <;> [exact ⟨le_rfl, hcov.le⟩; exact ⟨hcov.le, le_rfl⟩]
    refine ⟨hcov.le, hset ▸ IsChain.pair hcov.le, ?_⟩
    rw [hset, Nat.card_coe_set_eq, Set.ncard_pair hcov.ne]

/-- Linear intervals of length `2` are precisely intervals `a ⋖ c ⋖ b` with unique intermediate
element `c`. -/
theorem isLinearInterval_two_iff :
    IsLinearInterval a b 2 ↔ ∃ c, a ⋖ c ∧ c ⋖ b ∧ ∀ z, a < z → z < b → z = c := by
  constructor
  · rintro ⟨hab, _, hcard⟩
    rw [Nat.card_coe_set_eq] at hcard
    have hne : a ≠ b := ne_of_ncard_Icc_ge_two (by omega)
    -- Step 1: Remove `a` and `b` from `[a, b]` to isolate the unique middle element `c`.
    have hIoo : (Set.Ioo a b).ncard = 1 := by
      have hsplit : Set.Ioo a b = (Set.Icc a b \ {a}) \ {b} := by
        rw [Set.Icc_sdiff_left, Set.Ioc_sdiff_right]
      have ha_mem : a ∈ Set.Icc a b := Set.left_mem_Icc.mpr hab
      have hb_mem : b ∈ Set.Icc a b \ {a} := ⟨Set.right_mem_Icc.mpr hab, hne.symm⟩
      rw [hsplit, Set.ncard_sdiff_singleton_of_mem hb_mem,
        Set.ncard_sdiff_singleton_of_mem ha_mem, hcard]
    obtain ⟨c, hc⟩ := Set.ncard_eq_one.mp hIoo
    have hc_mem : c ∈ Set.Ioo a b := hc ▸ Set.mem_singleton c
    have huniq : ∀ z, a < z → z < b → z = c := fun z haz hzb ↦ by
      have hz : z ∈ Set.Ioo a b := ⟨haz, hzb⟩
      rwa [hc, Set.mem_singleton_iff] at hz
    -- Step 2: Deduce `a ⋖ c` and `c ⋖ b` from uniqueness inside `(a, b)`.
    exact ⟨c, ⟨hc_mem.1, fun z haz hzc ↦ hzc.ne (huniq z haz (hzc.trans hc_mem.2))⟩,
      ⟨hc_mem.2, fun z hcz hzb ↦ hcz.ne' (huniq z (hc_mem.1.trans hcz) hzb)⟩, huniq⟩
  · rintro ⟨c, hac, hcb, huniq⟩
    have hab_lt : a < b := hac.lt.trans hcb.lt
    have hset : Set.Icc a b = {a, c, b} := by
      ext z
      simp only [Set.mem_Icc, Set.mem_insert_iff, Set.mem_singleton_iff]
      refine ⟨fun ⟨haz, hzb⟩ ↦ ?_, fun hz ↦ ?_⟩
      · by_cases hza : z = a
        · exact Or.inl hza
        · by_cases hzb' : z = b
          · exact Or.inr (Or.inr hzb')
          · exact Or.inr (Or.inl (huniq z (lt_of_le_of_ne haz (Ne.symm hza))
              (lt_of_le_of_ne hzb hzb')))
      · rcases hz with rfl | rfl | rfl
        · exact ⟨le_rfl, hab_lt.le⟩
        · exact ⟨hac.le, hcb.le⟩
        · exact ⟨hab_lt.le, le_rfl⟩
    have hchain : IsChain (· ≤ ·) ({a, c, b} : Set α) :=
      (IsChain.pair hcb.le).insert fun x hx _ ↦
        hx.elim (fun h ↦ Or.inl (h ▸ hac.le)) (fun h ↦ Or.inl (h ▸ hab_lt.le))
    have hcard : ({a, c, b} : Set α).ncard = 3 := by
      rw [Set.ncard_insert_of_notMem (by simp [hac.ne, hab_lt.ne]), Set.ncard_pair hcb.ne]
    refine ⟨hab_lt.le, hset ▸ hchain, ?_⟩
    rw [hset, Nat.card_coe_set_eq, hcard]

/-- Every linear interval `[a, b]` of successor length `ℓ + 1` admits a unique predecessor
`b' ⋖ b` in `[a, b]` such that `[a, b']` is a linear interval of length `ℓ`. -/
theorem exists_covBy_and_isLinearInterval_of_isLinearInterval_succ
    (h : IsLinearInterval a b (ℓ + 1)) :
    ∃! b' : α, IsLinearInterval a b' ℓ ∧ b' ⋖ b := by
  have hfin := h.finite_Icc
  have hc := h.natCard_Icc
  rw [Nat.card_coe_set_eq] at hc
  have hne : a ≠ b := ne_of_ncard_Icc_ge_two (by omega)
  -- Step 1: Take the greatest element `b'` of `[a, b] \ {b}`, giving `b' ⋖ b`.
  set s : Set α := Set.Icc a b \ {b}
  have hs_chain : IsChain (· ≤ ·) s := h.isChain.mono Set.sdiff_subset
  obtain ⟨b', hb'_mem, hb'_max⟩ := hs_chain.exists_isGreatest (hfin.subset Set.sdiff_subset)
    ⟨a, Set.left_mem_Icc.mpr h.le, hne⟩
  have hb'_lt : b' < b := lt_of_le_of_ne hb'_mem.1.2 hb'_mem.2
  have hb'_cov : b' ⋖ b := ⟨hb'_lt, fun z hbz hzb ↦
    hbz.not_ge (hb'_max ⟨⟨hb'_mem.1.1.trans hbz.le, hzb.le⟩, hzb.ne⟩)⟩
  -- Step 2: Identify `[a, b'] = [a, b] \ {b}` to deduce `[a, b']` is linear of length `ℓ`.
  have hIcc_eq : Set.Icc a b' = s := by
    ext z
    simp only [Set.mem_Icc, s, Set.mem_sdiff, Set.mem_singleton_iff]
    exact ⟨fun ⟨haz, hzb'⟩ ↦ ⟨⟨haz, hzb'.trans hb'_lt.le⟩, (hzb'.trans_lt hb'_lt).ne⟩,
      fun ⟨⟨haz, hzb⟩, hne_b⟩ ↦ ⟨haz, hb'_max ⟨⟨haz, hzb⟩, hne_b⟩⟩⟩
  have hlin' : IsLinearInterval a b' ℓ := by
    refine ⟨hb'_mem.1.1, hIcc_eq ▸ hs_chain, ?_⟩
    rw [hIcc_eq, Nat.card_coe_set_eq]
    have hadd := Set.ncard_sdiff_singleton_add_one (Set.right_mem_Icc.mpr h.le) hfin
    change s.ncard + 1 = (Set.Icc a b).ncard at hadd
    omega
  -- Step 3: Uniqueness follows because any lower cover `b₁ ⋖ b` in `[a, b]` bounds `b₁ ≤ b'`.
  refine ⟨b', ⟨hlin', hb'_cov⟩, fun b₁ ⟨hlin₁, hcov₁⟩ ↦ ?_⟩
  have hb₁_le : b₁ ≤ b' := hb'_max ⟨⟨hlin₁.le, hcov₁.le⟩, hcov₁.ne⟩
  exact (lt_or_eq_of_le hb₁_le).resolve_left fun hlt ↦ hcov₁.2 hlt hb'_lt

/-- Extending a linear interval `[a, b']` of length `ℓ` by a cover `b' ⋖ b` that bounds every
strict predecessor of `b` in `[a, b]` yields a linear interval `[a, b]` of length `ℓ + 1`. -/
theorem isLinearInterval_of_covBy_of_isLinearInterval
    (hlin : IsLinearInterval a b' ℓ) (hcov : b' ⋖ b)
    (hmax : ∀ z, a ≤ z → z < b → z ≤ b') :
    IsLinearInterval a b (ℓ + 1) := by
  have hset : Set.Icc a b = insert b (Set.Icc a b') := by
    ext z
    simp only [Set.mem_Icc, Set.mem_insert_iff]
    constructor
    · rintro ⟨haz, hzb⟩
      exact (eq_or_lt_of_le hzb).elim Or.inl fun hlt ↦ Or.inr ⟨haz, hmax z haz hlt⟩
    · rintro (rfl | ⟨haz, hzb'⟩)
      · exact ⟨hlin.le.trans hcov.le, le_rfl⟩
      · exact ⟨haz, hzb'.trans hcov.le⟩
  have hb_notMem : b ∉ Set.Icc a b' := fun hmem ↦ hcov.lt.not_ge hmem.2
  refine ⟨hlin.le.trans hcov.le, ?_, ?_⟩
  · rw [hset]; exact hlin.isChain.insert fun z hz _ ↦ Or.inr (hz.2.trans hcov.le)
  · rw [hset, Nat.card_coe_set_eq, Set.ncard_insert_of_notMem hb_notMem hlin.finite_Icc]
    have hc := hlin.natCard_Icc
    rw [Nat.card_coe_set_eq] at hc
    omega

/-- Inductive characterization of linear intervals of successor length `ℓ + 1`. -/
theorem isLinearInterval_succ_iff :
    IsLinearInterval a b (ℓ + 1) ↔
      ∃ b', IsLinearInterval a b' ℓ ∧ b' ⋖ b ∧ ∀ z, a ≤ z → z < b → z ≤ b' := by
  constructor
  · intro h
    obtain ⟨b', ⟨hlin', hcov'⟩, _⟩ := exists_covBy_and_isLinearInterval_of_isLinearInterval_succ h
    refine ⟨b', hlin', hcov', fun z haz hzb ↦ ?_⟩
    rcases h.isChain.total ⟨haz, hzb.le⟩ ⟨hlin'.le, hcov'.le⟩ with hle | hge
    · exact hle
    · exact (eq_or_lt_of_le hge).elim (fun e ↦ e ▸ le_rfl) fun hlt ↦ (hcov'.2 hlt hzb).elim
  · rintro ⟨b', hlin', hcov', hmax⟩
    exact isLinearInterval_of_covBy_of_isLinearInterval hlin' hcov' hmax

end LinearIntervalDef

section DecidableAndFinset

/-- Finset-based characterization of `Order.IsLinearInterval` in a locally finite partial order. -/
theorem isLinearInterval_iff_finset {α : Type*} [PartialOrder α] [LocallyFiniteOrder α]
    (a b : α) (ℓ : ℕ) :
    IsLinearInterval a b ℓ ↔
      a ≤ b ∧ (∀ x ∈ Finset.Icc a b, ∀ y ∈ Finset.Icc a b, x ≤ y ∨ y ≤ x) ∧
        (Finset.Icc a b).card = ℓ + 1 := by
  rw [isLinearInterval_iff, ← Finset.coe_Icc a b, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  exact and_congr_right fun _ ↦ and_congr_left fun _ ↦
    ⟨fun h x hx y hy ↦ h.total hx hy, fun h x hx y hy _ ↦ h x hx y hy⟩

/-- Computable decidability of `Order.IsLinearInterval` in a locally finite partial order with
decidable `≤`. -/
instance instDecidableIsLinearInterval {α : Type*} [PartialOrder α] [LocallyFiniteOrder α]
    [DecidableLE α] (a b : α) (ℓ : ℕ) : Decidable (IsLinearInterval a b ℓ) :=
  decidable_of_iff _ (isLinearInterval_iff_finset a b ℓ).symm

private lemma isLinearInterval_iff_filter_univ {α : Type*} [Fintype α] [PartialOrder α]
    [DecidableLE α] (a b : α) (ℓ : ℕ) :
    IsLinearInterval a b ℓ ↔
      a ≤ b ∧ (∀ x y : α, a ≤ x → x ≤ b → a ≤ y → y ≤ b → x ≤ y ∨ y ≤ x) ∧
        (Finset.univ.filter fun z : α ↦ a ≤ z ∧ z ≤ b).card = ℓ + 1 := by
  have hset : (Finset.univ.filter (fun z : α ↦ a ≤ z ∧ z ≤ b) : Set α) = Set.Icc a b := by
    ext z
    simp [Set.mem_Icc]
  rw [isLinearInterval_iff, ← hset, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  refine and_congr_right fun _ ↦ and_congr_left fun _ ↦ ?_
  refine ⟨fun h x y hax hxb hay hyb ↦ ?_, fun h x hx y hy _ ↦ ?_⟩
  · exact h.total (hset ▸ ⟨hax, hxb⟩) (hset ▸ ⟨hay, hyb⟩)
  · rw [hset] at hx hy
    exact h x y hx.1 hx.2 hy.1 hy.2

/-- Finset of all pairs `(a, b)` in a finite partial order forming a linear interval of length
`ℓ`. -/
@[expose]
def linearIntervalsFinset (α : Type*) [Fintype α] [PartialOrder α] [DecidableLE α]
    (ℓ : ℕ) : Finset (α × α) :=
  Finset.univ.filter fun p : α × α ↦
    p.1 ≤ p.2 ∧ (∀ x y : α, p.1 ≤ x → x ≤ p.2 → p.1 ≤ y → y ≤ p.2 → x ≤ y ∨ y ≤ x) ∧
      (Finset.univ.filter fun z : α ↦ p.1 ≤ z ∧ z ≤ p.2).card = ℓ + 1

/-- Membership characterization of `Order.linearIntervalsFinset`. -/
@[simp, grind =] theorem mem_linearIntervalsFinset {α : Type*} [Fintype α] [PartialOrder α]
    [DecidableLE α] {ℓ : ℕ} {p : α × α} :
    p ∈ linearIntervalsFinset α ℓ ↔ IsLinearInterval p.1 p.2 ℓ := by
  simp only [linearIntervalsFinset, Finset.mem_filter, Finset.mem_univ, true_and]
  exact (isLinearInterval_iff_filter_univ p.1 p.2 ℓ).symm

/-- Cardinality of `Order.linearIntervalsFinset α ℓ` equals `Nat.card` of linear intervals of
length `ℓ`. -/
theorem card_linearIntervalsFinset (α : Type*) [Fintype α] [PartialOrder α] [DecidableLE α]
    (ℓ : ℕ) :
    (linearIntervalsFinset α ℓ).card =
      Nat.card {p : α × α // IsLinearInterval p.1 p.2 ℓ} := by
  rw [← Nat.card_eq_finsetCard]
  exact Nat.card_congr
    { toFun p := ⟨p.val, mem_linearIntervalsFinset.mp p.property⟩
      invFun p := ⟨p.val, mem_linearIntervalsFinset.mpr p.property⟩
      left_inv _ := rfl
      right_inv _ := rfl }

end DecidableAndFinset

section OrderIsoTransport

private theorem orderIso_image_Icc {α β : Type*} [Preorder α] [Preorder β] (e : α ≃o β)
    (a b : α) : e '' Set.Icc a b = Set.Icc (e a) (e b) := by
  ext y
  simp only [Set.mem_image, Set.mem_Icc]
  constructor
  · rintro ⟨x, ⟨hax, hxb⟩, rfl⟩
    exact ⟨e.le_iff_le.mpr hax, e.le_iff_le.mpr hxb⟩
  · rintro ⟨hay, hyb⟩
    exact ⟨e.symm y, ⟨e.le_symm_apply.mpr hay, e.symm_apply_le.mpr hyb⟩, e.apply_symm_apply y⟩

/-- Order isomorphisms preserve and reflect `Order.IsLinearInterval`. -/
@[simp, grind =] theorem _root_.OrderIso.isLinearInterval_iff {α β : Type*} [PartialOrder α]
    [PartialOrder β] (e : α ≃o β) (a b : α) (ℓ : ℕ) :
    IsLinearInterval (e a) (e b) ℓ ↔ IsLinearInterval a b ℓ := by
  rw [Order.isLinearInterval_iff, Order.isLinearInterval_iff, e.le_iff_le,
    ← orderIso_image_Icc e a b, IsChain.image_iso_iff, Nat.card_image_of_injective e.injective]

/-- An order isomorphism `e : α ≃o β` induces an equivalence between linear intervals of length
`ℓ` in `α` and in `β`. -/
@[expose]
def _root_.OrderIso.linearIntervalsEquiv {α β : Type*} [PartialOrder α] [PartialOrder β]
    (e : α ≃o β) (ℓ : ℕ) :
    {p : α × α // IsLinearInterval p.1 p.2 ℓ} ≃
      {q : β × β // IsLinearInterval q.1 q.2 ℓ} where
  toFun p := ⟨(e p.val.1, e p.val.2), (e.isLinearInterval_iff p.val.1 p.val.2 ℓ).mpr p.property⟩
  invFun q := ⟨(e.symm q.val.1, e.symm q.val.2), by
    refine (e.isLinearInterval_iff (e.symm q.val.1) (e.symm q.val.2) ℓ).mp ?_
    simp only [OrderIso.apply_symm_apply]
    exact q.property⟩
  left_inv p := Subtype.ext (Prod.ext (e.symm_apply_apply p.val.1) (e.symm_apply_apply p.val.2))
  right_inv q := Subtype.ext (Prod.ext (e.apply_symm_apply q.val.1) (e.apply_symm_apply q.val.2))

/-- Forward evaluation of `OrderIso.linearIntervalsEquiv` on the underlying endpoint pair. -/
@[simp, grind =] theorem _root_.OrderIso.linearIntervalsEquiv_apply {α β : Type*}
    [PartialOrder α] [PartialOrder β] (e : α ≃o β) (ℓ : ℕ)
    (p : {p : α × α // IsLinearInterval p.1 p.2 ℓ}) :
    (e.linearIntervalsEquiv ℓ p).val = (e p.val.1, e p.val.2) := rfl

/-- Inverse evaluation of `OrderIso.linearIntervalsEquiv` on the underlying endpoint pair. -/
@[simp, grind =] theorem _root_.OrderIso.linearIntervalsEquiv_symm_apply {α β : Type*}
    [PartialOrder α] [PartialOrder β] (e : α ≃o β) (ℓ : ℕ)
    (q : {q : β × β // IsLinearInterval q.1 q.2 ℓ}) :
    ((e.linearIntervalsEquiv ℓ).symm q).val = (e.symm q.val.1, e.symm q.val.2) := rfl

/-- Order-isomorphic partial orders have the same `Nat.card` of linear intervals of length `ℓ`. -/
theorem _root_.OrderIso.natCard_linearIntervals_eq {α β : Type*} [PartialOrder α] [PartialOrder β]
    (e : α ≃o β) (ℓ : ℕ) :
    Nat.card {p : α × α // IsLinearInterval p.1 p.2 ℓ} =
      Nat.card {q : β × β // IsLinearInterval q.1 q.2 ℓ} :=
  Nat.card_congr (e.linearIntervalsEquiv ℓ)

/-- Order-isomorphic finite partial orders have the same number of linear intervals of length
`ℓ`. -/
theorem _root_.OrderIso.card_linearIntervals_eq {α β : Type*} [Fintype α] [Fintype β]
    [PartialOrder α] [PartialOrder β] [DecidableLE α] [DecidableLE β]
    (e : α ≃o β) (ℓ : ℕ) :
    (linearIntervalsFinset α ℓ).card = (linearIntervalsFinset β ℓ).card := by
  rw [card_linearIntervalsFinset, card_linearIntervalsFinset]
  exact e.natCard_linearIntervals_eq ℓ

end OrderIsoTransport

section SanityChecks

private example : IsLinearInterval (0 : Fin 3) 2 2 :=
  mem_linearIntervalsFinset.mp (by decide : ((0 : Fin 3), 2) ∈ linearIntervalsFinset (Fin 3) 2)

private example : ¬ IsLinearInterval ((0, 0) : Fin 2 × Fin 2) (1, 1) 3 := by
  intro h
  have htot := h.isChain.total
    ⟨show ((0, 0) : Fin 2 × Fin 2) ≤ (0, 1) by decide,
      show ((0, 1) : Fin 2 × Fin 2) ≤ (1, 1) by decide⟩
    ⟨show ((0, 0) : Fin 2 × Fin 2) ≤ (1, 0) by decide,
      show ((1, 0) : Fin 2 × Fin 2) ≤ (1, 1) by decide⟩
  revert htot
  decide

private example : (linearIntervalsFinset (Fin 3) 1).card = 2 := by decide

end SanityChecks

end Order
