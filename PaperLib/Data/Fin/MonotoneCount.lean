/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Data.Fin.DescendingSort
public import Mathlib.Data.Multiset.Sort
public import Mathlib.Data.Sym.Basic

import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Sym.Card

/-!
# Stars-and-Bars Enumeration of Monotone and Antitone Tuples and Rearrangement Uniqueness

This module establishes the order-reversal bijection between antitone and monotone finite tuples
over a preorder, constructs the canonical stars-and-bars bijections between monotone (and antitone)
$n$-tuples over a linear order and the $n$-th symmetric power `Sym α n`, derives the closed-form
binomial counts $\binom{|\alpha| + n - 1}{n}$ (and $\binom{k + n - 1}{n}$ for `Fin n → Fin k`),
characterizes equality of `Tuple.descendingSort` rearrangements via index permutations, list
permutations, and multisets, and provides concrete benchmark and separation examples on `Fin 2`.
All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `Tuple.antitoneEquivMonotone`: order-reversal equivalence
  `{ f : Fin n → α // Antitone f } ≃ { f : Fin n → α // Monotone f }` sending `f` to `f ∘ Fin.rev`.
* `Tuple.monotoneEquivSym`: canonical stars-and-bars equivalence
  `{ f : Fin n → α // Monotone f } ≃ Sym α n` via multiset formation and sorted-list indexing.
* `Tuple.antitoneEquivSym`: composed stars-and-bars equivalence
  `{ f : Fin n → α // Antitone f } ≃ Sym α n`.

## Main results

* `Tuple.antitoneEquivMonotone_def`, `Tuple.antitoneEquivMonotone_apply`,
  `Tuple.antitoneEquivMonotone_symm_apply`: definitional characterization and pointwise evaluation
  lemmas for `Tuple.antitoneEquivMonotone`.
* `Tuple.coe_monotoneEquivSym`, `Tuple.monotoneEquivSym_symm_apply`,
  `Tuple.ofFn_monotoneEquivSym_symm`, `Tuple.antitoneEquivSym_def`, `Tuple.coe_antitoneEquivSym`,
  `Tuple.antitoneEquivSym_symm_apply`: multiset coercions, sorted-list characterizations, and
  inverse evaluation lemmas for `Tuple.monotoneEquivSym` and `Tuple.antitoneEquivSym`.
* `Tuple.card_antitone_eq_card_monotone`, `Tuple.card_monotone_eq_choose`,
  `Tuple.card_antitone_eq_choose`, `Tuple.card_monotone_fin_eq_choose`,
  `Tuple.card_antitone_fin_eq_choose`: preorder cardinality equality and stars-and-bars binomial
  formulas $\binom{|\alpha| + n - 1}{n}$ and $\binom{k + n - 1}{n}$.
* `Tuple.antitone_eq_of_comp_perm`, `Tuple.monotone_eq_of_comp_perm`,
  `Tuple.descendingSort_eq_iff_exists_perm`, `Tuple.descendingSort_eq_iff_list_perm`,
  `Tuple.descendingSort_eq_iff_multiset_eq`: permutation uniqueness for antitone and monotone
  tuples and characterization of `Tuple.descendingSort` equality via index permutations,
  `List.Perm`, and multisets.
* `Tuple.card_antitone_fin_two_three`, `Tuple.card_antitone_fin_two_three_lt`,
  `Tuple.exists_descendingSort_ne_fin_two`: concrete benchmark cardinality $6 < 9$ on
  `Fin 2 → Fin 3` and permutation/non-permutation separation examples on `Fin 2 → ℕ`.

## References

* [R. P. Stanley, *Enumerative Combinatorics, Volume 1*][stanley2012] (2012), 2nd ed., Cambridge
  Studies in Advanced Mathematics 49, Cambridge University Press, Ch. 1 (§1.2, The Twelvefold Way),
  ISBN 978-1-107-60262-5.
* [M. Aigner, *Combinatorial Theory*][aigner1997] (1997), Classics in Mathematics,
  Springer-Verlag, Berlin, Ch. I–II, doi:10.1007/978-3-642-59101-3, ISBN 3-540-61787-6,
  MR1434477.
* Suat Evren, *Social Surplus Maximization in Sponsored Search Auctions Requires Communication*,
  arXiv:2305.07729 (2023) (source licensed under CC BY 4.0).

## Tags

Fin, monotone tuple, antitone tuple, stars and bars, symmetric power, descending sort
-/

public section

namespace Tuple

section OrderReversal

variable (n : ℕ) (α : Type*) [Preorder α]

/-- Order-reversal equivalence between antitone and monotone $n$-tuples over a preorder, sending
$f$ to $f \circ \mathrm{Fin.rev}$. -/
@[expose] def antitoneEquivMonotone :
    { f : Fin n → α // Antitone f } ≃ { f : Fin n → α // Monotone f } where
  toFun f := ⟨f.val ∘ Fin.rev, f.property.comp Fin.rev_anti⟩
  invFun f := ⟨f.val ∘ Fin.rev, f.property.comp_antitone Fin.rev_anti⟩
  left_inv f := Subtype.ext <| by
    ext i
    simp
  right_inv f := Subtype.ext <| by
    ext i
    simp

/-- Definitional equality for `Tuple.antitoneEquivMonotone`. -/
lemma antitoneEquivMonotone_def :
    antitoneEquivMonotone n α =
      { toFun := fun f ↦ ⟨f.val ∘ Fin.rev, f.property.comp Fin.rev_anti⟩
        invFun := fun f ↦ ⟨f.val ∘ Fin.rev, f.property.comp_antitone Fin.rev_anti⟩
        left_inv := fun f ↦ Subtype.ext <| by ext i; simp
        right_inv := fun f ↦ Subtype.ext <| by ext i; simp } :=
  rfl

/-- Pointwise evaluation of `Tuple.antitoneEquivMonotone` at index $i \in \mathrm{Fin}\,n$. -/
@[simp, grind =]
lemma antitoneEquivMonotone_apply (f : { f : Fin n → α // Antitone f }) (i : Fin n) :
    (antitoneEquivMonotone n α f).val i = f.val i.rev :=
  rfl

/-- Pointwise evaluation of `(Tuple.antitoneEquivMonotone n α).symm` at index
$i \in \mathrm{Fin}\,n$. -/
@[simp, grind =]
lemma antitoneEquivMonotone_symm_apply (f : { f : Fin n → α // Monotone f }) (i : Fin n) :
    ((antitoneEquivMonotone n α).symm f).val i = f.val i.rev :=
  rfl

end OrderReversal

section StarsAndBarsEquiv

open Finset

private lemma ofFn_get_cast {n : ℕ} {α : Type*} {l : List α} (hlen : l.length = n) :
    List.ofFn (fun i : Fin n ↦ l.get (Fin.cast hlen.symm i)) = l :=
  (List.ofFn_congr hlen l.get).symm.trans (List.ofFn_get l)

private lemma ofFn_comp_rev {n : ℕ} {α : Type*} (f : Fin n → α) :
    List.ofFn (f ∘ Fin.rev) = (List.ofFn f).reverse := by
  refine List.ext_getElem (by simp) fun i hi1 hi2 ↦ ?_
  simp only [List.getElem_ofFn, Function.comp_apply, List.getElem_reverse, List.length_ofFn]
  congr 1
  ext
  simp only [Fin.val_rev]
  omega

variable (n : ℕ) (α : Type*) [LinearOrder α]

/-- Canonical stars-and-bars equivalence between monotone $n$-tuples over a linear order $\alpha$
and `Sym α n`, mapping a monotone tuple $f$ to the multiset of its entries and recovering a
monotone tuple from a multiset $s \in \mathrm{Sym}\,\alpha\,n$ via `Multiset.sort`. -/
@[expose] def monotoneEquivSym :
    { f : Fin n → α // Monotone f } ≃ Sym α n where
  toFun f := ⟨Multiset.ofList (List.ofFn f.val), by simp⟩
  invFun s :=
    ⟨fun i ↦ (s.val.sort (· ≤ ·)).get (Fin.cast ((Multiset.length_sort _).trans s.property).symm i),
      fun _ _ hij ↦ (Multiset.pairwise_sort s.val (· ≤ ·)).sortedLE.monotone_get hij⟩
  left_inv f := by
    apply Subtype.ext
    apply List.ofFn_injective
    rw [ofFn_get_cast (by simp)]
    exact (Multiset.coe_eq_coe.mp (Multiset.sort_eq _ (· ≤ ·))).eq_of_sortedLE
      (Multiset.pairwise_sort _ (· ≤ ·)).sortedLE f.property.sortedLE_ofFn
  right_inv s := by
    apply Sym.ext
    change Multiset.ofList (List.ofFn fun i : Fin n ↦
      (s.val.sort (· ≤ ·)).get (Fin.cast ((Multiset.length_sort _).trans s.property).symm i)) =
        s.val
    rw [ofFn_get_cast ((Multiset.length_sort _).trans s.property), Multiset.sort_eq]

/-- Underlying multiset coercion of `Tuple.monotoneEquivSym`. -/
@[simp, grind =]
lemma coe_monotoneEquivSym (f : { f : Fin n → α // Monotone f }) :
    (monotoneEquivSym n α f : Multiset α) = Multiset.ofList (List.ofFn f.val) :=
  rfl

/-- Pointwise evaluation of `(Tuple.monotoneEquivSym n α).symm` at index $i \in \mathrm{Fin}\,n$
as the $i$-th entry of the sorted list `s.1.sort (· ≤ ·)`. -/
@[simp, grind =]
lemma monotoneEquivSym_symm_apply (s : Sym α n) (i : Fin n) :
    ((monotoneEquivSym n α).symm s).val i =
      (s.val.sort (· ≤ ·)).get (Fin.cast ((Multiset.length_sort _).trans s.property).symm i) :=
  rfl

/-- The list of entries of `(Tuple.monotoneEquivSym n α).symm s` is the sorted list
`s.1.sort (· ≤ ·)`. -/
@[simp, grind =]
theorem ofFn_monotoneEquivSym_symm (s : Sym α n) :
    List.ofFn ((monotoneEquivSym n α).symm s).val = s.val.sort (· ≤ ·) :=
  ofFn_get_cast ((Multiset.length_sort _).trans s.property)

/-- Canonical stars-and-bars equivalence between antitone $n$-tuples over a linear order $\alpha$
and `Sym α n`, obtained by composing `Tuple.antitoneEquivMonotone` with
`Tuple.monotoneEquivSym`. -/
@[expose] def antitoneEquivSym :
    { f : Fin n → α // Antitone f } ≃ Sym α n :=
  (antitoneEquivMonotone n α).trans (monotoneEquivSym n α)

/-- Definitional factorization of `Tuple.antitoneEquivSym`. -/
lemma antitoneEquivSym_def :
    antitoneEquivSym n α = (antitoneEquivMonotone n α).trans (monotoneEquivSym n α) :=
  rfl

/-- Underlying multiset coercion of `Tuple.antitoneEquivSym`. -/
@[simp, grind =]
lemma coe_antitoneEquivSym (f : { f : Fin n → α // Antitone f }) :
    (antitoneEquivSym n α f : Multiset α) = Multiset.ofList (List.ofFn f.val) := by
  change (monotoneEquivSym n α (antitoneEquivMonotone n α f) : Multiset α) = _
  rw [coe_monotoneEquivSym]
  have hcoe : (antitoneEquivMonotone n α f).val = f.val ∘ Fin.rev := rfl
  rw [hcoe, ofFn_comp_rev]
  exact Quot.sound (List.reverse_perm _)

/-- Pointwise evaluation of `(Tuple.antitoneEquivSym n α).symm` at index $i \in \mathrm{Fin}\,n$
as the reversed-index entry of `s.1.sort (· ≤ ·)`. -/
@[simp, grind =]
lemma antitoneEquivSym_symm_apply (s : Sym α n) (i : Fin n) :
    ((antitoneEquivSym n α).symm s).val i =
      (s.val.sort (· ≤ ·)).get (Fin.cast ((Multiset.length_sort _).trans s.property).symm i.rev) :=
  rfl

end StarsAndBarsEquiv

section Cardinality

/-- Over any finite preorder with decidable order comparison, antitone and monotone $n$-tuples
have equal cardinality. -/
theorem card_antitone_eq_card_monotone {n : ℕ} {α : Type*} [Fintype α] [Preorder α]
    [DecidableLE α] :
    Fintype.card { f : Fin n → α // Antitone f } = Fintype.card { f : Fin n → α // Monotone f } :=
  Fintype.card_congr (antitoneEquivMonotone n α)

/-- Stars-and-bars formula for monotone $n$-tuples over a finite linear order $\alpha$: there are
$\binom{|\alpha| + n - 1}{n}$ monotone tuples $\mathrm{Fin}\,n \to \alpha$. -/
theorem card_monotone_eq_choose {n : ℕ} {α : Type*} [Fintype α] [LinearOrder α] :
    Fintype.card { f : Fin n → α // Monotone f } = (Fintype.card α + n - 1).choose n := by
  rw [Fintype.card_congr (monotoneEquivSym n α), Sym.card_sym_eq_choose]

/-- Stars-and-bars formula for antitone $n$-tuples over a finite linear order $\alpha$: there are
$\binom{|\alpha| + n - 1}{n}$ antitone tuples $\mathrm{Fin}\,n \to \alpha$. -/
theorem card_antitone_eq_choose {n : ℕ} {α : Type*} [Fintype α] [LinearOrder α] :
    Fintype.card { f : Fin n → α // Antitone f } = (Fintype.card α + n - 1).choose n := by
  rw [Fintype.card_congr (antitoneEquivSym n α), Sym.card_sym_eq_choose]

/-- Stars-and-bars formula on finite intervals: there are $\binom{k + n - 1}{n}$ monotone tuples
$\mathrm{Fin}\,n \to \mathrm{Fin}\,k$. -/
theorem card_monotone_fin_eq_choose (n k : ℕ) :
    Fintype.card { f : Fin n → Fin k // Monotone f } = (k + n - 1).choose n := by
  simpa using card_monotone_eq_choose (n := n) (α := Fin k)

/-- Stars-and-bars formula on finite intervals: there are $\binom{k + n - 1}{n}$ antitone tuples
$\mathrm{Fin}\,n \to \mathrm{Fin}\,k$. -/
theorem card_antitone_fin_eq_choose (n k : ℕ) :
    Fintype.card { f : Fin n → Fin k // Antitone f } = (k + n - 1).choose n := by
  simpa using card_antitone_eq_choose (n := n) (α := Fin k)

end Cardinality

section PermutationCharacterizations

variable {n : ℕ} {α : Type*} [LinearOrder α]

/-- Two antitone tuples related by a permutation $\sigma \in \mathrm{Perm}(\mathrm{Fin}\,n)$ are
equal. -/
theorem antitone_eq_of_comp_perm {f g : Fin n → α} (hf : Antitone f) (hg : Antitone g)
    {σ : Equiv.Perm (Fin n)} (hfg : f = g ∘ σ) : f = g := by
  rw [← descendingSort_eq_self_iff_antitone.mpr hf,
    ← descendingSort_eq_self_iff_antitone.mpr hg, hfg, descendingSort_comp_perm]

/-- Two monotone tuples related by a permutation $\sigma \in \mathrm{Perm}(\mathrm{Fin}\,n)$ are
equal. -/
theorem monotone_eq_of_comp_perm {f g : Fin n → α} (hf : Monotone f) (hg : Monotone g)
    {σ : Equiv.Perm (Fin n)} (hfg : f = g ∘ σ) : f = g := by
  rw [hfg]
  exact Tuple.unique_monotone (σ := σ) (τ := Equiv.refl _) (hfg ▸ hf) hg

/-- Two tuples $f, g : \mathrm{Fin}\,n \to \alpha$ have the same descending rearrangement
`Tuple.descendingSort` if and only if $f = g \circ \sigma$ for some permutation
$\sigma \in \mathrm{Perm}(\mathrm{Fin}\,n)$. -/
theorem descendingSort_eq_iff_exists_perm {f g : Fin n → α} :
    descendingSort f = descendingSort g ↔ ∃ σ : Equiv.Perm (Fin n), f = g ∘ σ := by
  constructor
  · intro h
    refine ⟨Tuple.sortDesc g * (Tuple.sortDesc f)⁻¹, funext fun i ↦ ?_⟩
    calc
      f i = descendingSort f ((Tuple.sortDesc f).symm i) := (descendingSort_symm_apply f i).symm
      _ = descendingSort g ((Tuple.sortDesc f).symm i) := congrFun h _
      _ = g ((Tuple.sortDesc g * (Tuple.sortDesc f)⁻¹) i) := rfl
  · rintro ⟨σ, rfl⟩
    exact descendingSort_comp_perm g σ

/-- Two tuples $f, g : \mathrm{Fin}\,n \to \alpha$ have the same descending rearrangement
`Tuple.descendingSort` if and only if `List.ofFn f` and `List.ofFn g` are list permutations of
each other. -/
theorem descendingSort_eq_iff_list_perm {f g : Fin n → α} :
    descendingSort f = descendingSort g ↔ List.Perm (List.ofFn f) (List.ofFn g) := by
  have hperm (u : Fin n → α) : List.Perm (List.ofFn (descendingSort u)) (List.ofFn u) := by
    rw [descendingSort_def]
    exact (Tuple.sortDesc u).ofFn_comp_perm u
  constructor
  · intro h
    have h1 := (hperm f).symm
    rw [h] at h1
    exact h1.trans (hperm g)
  · intro hp
    have hsort : List.Perm (List.ofFn (descendingSort f)) (List.ofFn (descendingSort g)) :=
      (hperm f).trans (hp.trans (hperm g).symm)
    exact List.ofFn_injective (hsort.eq_of_sortedGE
      (antitone_descendingSort f).sortedGE_ofFn (antitone_descendingSort g).sortedGE_ofFn)

/-- Two tuples $f, g : \mathrm{Fin}\,n \to \alpha$ have the same descending rearrangement
`Tuple.descendingSort` if and only if the multisets of their entries agree. -/
theorem descendingSort_eq_iff_multiset_eq {f g : Fin n → α} :
    descendingSort f = descendingSort g ↔
      Multiset.ofList (List.ofFn f) = Multiset.ofList (List.ofFn g) := by
  rw [descendingSort_eq_iff_list_perm]
  exact Multiset.coe_eq_coe.symm

end PermutationCharacterizations

section Benchmarks

/-- Concrete stars-and-bars benchmark on $\mathrm{Fin}\,2 \to \mathrm{Fin}\,3$: there are exactly
$\binom{3 + 2 - 1}{2} = 6$ antitone pairs in $\mathrm{Fin}\,3$. -/
theorem card_antitone_fin_two_three :
    Fintype.card { f : Fin 2 → Fin 3 // Antitone f } = 6 := by
  rw [card_antitone_fin_eq_choose]
  decide

/-- Strict separation benchmark: the $6$ antitone pairs in $\mathrm{Fin}\,2 \to \mathrm{Fin}\,3$
form a proper subset of all $3^2 = 9$ pairs. -/
theorem card_antitone_fin_two_three_lt :
    Fintype.card { f : Fin 2 → Fin 3 // Antitone f } < Fintype.card (Fin 2 → Fin 3) := by
  rw [card_antitone_fin_two_three]
  decide

/-- Concrete separation witness on `Fin 2 → ℕ`: the distinct tuples `![1, 4]` and `![4, 1]` share
the same descending rearrangement, and there exists a tuple `h : Fin 2 → ℕ` (such as `![1, 3]`)
with a distinct descending rearrangement. -/
theorem exists_descendingSort_ne_fin_two :
    (![1, 4] : Fin 2 → ℕ) ≠ ![4, 1] ∧
      descendingSort (![1, 4] : Fin 2 → ℕ) = descendingSort (![4, 1] : Fin 2 → ℕ) ∧
      ∃ h : Fin 2 → ℕ, descendingSort (![1, 4] : Fin 2 → ℕ) ≠ descendingSort h := by
  refine ⟨?_, ?_, ![1, 3], ?_⟩
  · exact fun h ↦ absurd (congrFun h 0) (by decide)
  · rw [descendingSort_eq_iff_exists_perm]
    refine ⟨Equiv.swap 0 1, ?_⟩
    ext i
    revert i
    decide
  · intro h
    rw [descendingSort_eq_iff_multiset_eq] at h
    have h4 : (4 : ℕ) ∉ Multiset.ofList (List.ofFn (![1, 3] : Fin 2 → ℕ)) := by simp
    exact h4 (h ▸ by simp)

end Benchmarks

end Tuple
