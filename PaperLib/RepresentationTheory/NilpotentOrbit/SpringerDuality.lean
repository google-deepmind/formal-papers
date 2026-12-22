/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.NilpotentOrbit.Partition

import Mathlib.Data.List.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Springer Duality Bijection for Classical Nilpotent Orbit Partitions

This module develops the Spaltenstein–Kraft–Procesi Springer duality bijection
$S : \mathcal{P}_{-1}^{\mathrm{sp}}(2n) \xrightarrow{\sim} \mathcal{P}_1^{\mathrm{sp}}(2n+1)$
between special nilpotent orbit partitions of types $C_n$ ($\mathfrak{sp}_{2n}$) and $B_n$
($\mathfrak{so}_{2n+1}$), together with its explicit closed-form entry formulas `springerDualFun`
and `springerDualInvFun`.

## Main declarations

- **Top-increment and bottom-decrement operations**:
  `Nat.Partition.addTopOneList`, `Nat.Partition.subBottomOneList`,
  `Nat.Partition.addTopOne`, `Nat.Partition.subBottomOne`,
  `Nat.Partition.addTopOne_sort`, `Nat.Partition.subBottomOne_sort`.
- **Springer dual and inverse Springer dual maps**:
  `Nat.Partition.springerDual`, `Nat.Partition.springerDualInv`,
  `Nat.Partition.springerDualFun`, `Nat.Partition.springerDualInvFun`.
- **Closed-form evaluation and bijection theorem**:
  `Nat.Partition.springerDual_getD`, `Nat.Partition.springerDualInv_getD`,
  `Nat.Partition.springerDual_isSpecialTypeB`, `Nat.Partition.springerDualInv_isSpecialTypeC`,
  `Nat.Partition.springerDual_leftInverse`, `Nat.Partition.springerDual_rightInverse`,
  `Nat.Partition.springerDualEquiv`.
-/

public section

namespace Nat.Partition

/-! ### Internal helpers on sorted parts and parity sums -/

private lemma sorted_parts_pos {n : ℕ} (μ : n.Partition) {x : ℕ}
    (hx : x ∈ μ.parts.sort (· ≥ ·)) : 0 < x :=
  μ.parts_pos ((Multiset.mem_sort (· ≥ ·)).mp hx)

private lemma sorted_parts_sortedGE {n : ℕ} (μ : n.Partition) :
    (μ.parts.sort (· ≥ ·)).SortedGE :=
  (Multiset.pairwise_sort μ.parts (· ≥ ·)).sortedGE

private lemma count_sort_parts {n : ℕ} (μ : n.Partition) (k : ℕ) :
    (μ.parts.sort (· ≥ ·)).count k = μ.parts.count k := by
  rw [← Multiset.coe_count, Multiset.sort_eq]

private lemma getD_sort_antitone {n : ℕ} (μ : n.Partition) :
    Antitone (fun i : ℕ ↦ (μ.parts.sort (· ≥ ·)).getD i 0) := by
  intro i j hij; dsimp only
  rw [← YoungDiagram.rowLen_ofPartition, ← YoungDiagram.rowLen_ofPartition]
  exact (YoungDiagram.ofPartition μ).rowLen_anti i j hij

private lemma getD_eq_zero_of_length_le {l : List ℕ} {i : ℕ} (hi : l.length ≤ i) :
    l.getD i 0 = 0 := by
  simp [List.getD, List.getElem?_eq_none hi]

private lemma getD_eq_getElem {l : List ℕ} {i : ℕ} (hi : i < l.length) :
    l.getD i 0 = l[i] := by
  simp [List.getD, hi]

private lemma sum_take_eq_range_sum (l : List ℕ) (k : ℕ) :
    (l.take k).sum = ∑ i ∈ Finset.range k, l.getD i 0 := by
  induction k generalizing l with
  | zero => simp
  | succ k ih =>
    cases l with
    | nil => simp
    | cons a t =>
      rw [List.take_succ_cons, List.sum_cons, ih, Finset.sum_range_succ']; simp [add_comm]

private lemma filter_ne_zero_getD_of_sortedGE {l : List ℕ} (hsort : l.SortedGE) (i : ℕ) :
    (l.filter (· ≠ 0)).getD i 0 = l.getD i 0 := by
  induction l generalizing i with
  | nil => simp
  | cons a t ih =>
    have ht : t.SortedGE := hsort.pairwise.tail.sortedGE
    by_cases ha : a = 0
    · subst ha
      have ht0 : t.filter (· ≠ 0) = [] := List.filter_eq_nil_iff.mpr fun x hx ↦ by
        have := (List.pairwise_cons.mp hsort.pairwise).1 x hx; simp [Nat.eq_zero_of_le_zero this]
      rw [List.filter_cons_of_neg (by simp), ht0]
      cases i with
      | zero => simp
      | succ i => simp only [List.getD_nil, List.getD_cons_succ]; rw [← ih ht i, ht0]; simp
    · rw [List.filter_cons_of_pos (by simpa using ha)]
      cases i with | zero => simp | succ i => exact ih ht i

private def ofFnPart {n m : ℕ} (f : ℕ → ℕ) (hanti : Antitone f)
    (hsum : ∑ i ∈ Finset.range m, f i = n) : n.Partition :=
  ofList ((List.ofFn (fun i : Fin m ↦ f i)).filter (· ≠ 0))
    (by
      have hof : (List.ofFn (fun i : Fin m ↦ f i)).SortedGE := by
        rw [List.sortedGE_iff_pairwise, List.pairwise_iff_getElem]
        intro i j hi hj hij; simp only [List.getElem_ofFn]; exact hanti hij.le
      have hlen : ((List.ofFn (fun i : Fin m ↦ f i)).filter (· ≠ 0)).length ≤ m :=
        (List.length_filter_le _ _).trans_eq List.length_ofFn
      rw [← List.take_of_length_le hlen, sum_take_eq_range_sum]
      refine (Finset.sum_congr rfl fun i hi ↦ ?_).trans hsum
      rw [filter_ne_zero_getD_of_sortedGE hof,
        getD_eq_getElem (by simpa using Finset.mem_range.mp hi), List.getElem_ofFn])

private lemma ofFnPart_getD {n m : ℕ} (f : ℕ → ℕ) (hanti : Antitone f)
    (hzero : ∀ i ≥ m, f i = 0) (hsum : ∑ i ∈ Finset.range m, f i = n) (i : ℕ) :
    ((ofFnPart f hanti hsum).parts.sort (· ≥ ·)).getD i 0 = f i := by
  have hof : (List.ofFn (fun j : Fin m ↦ f j)).SortedGE := by
    rw [List.sortedGE_iff_pairwise, List.pairwise_iff_getElem]
    intro a b ha hb hab; simp only [List.getElem_ofFn]; exact hanti hab.le
  have hpos : ∀ x ∈ (List.ofFn (fun j : Fin m ↦ f j)).filter (· ≠ 0), 0 < x := fun x hx ↦
    Nat.pos_of_ne_zero (by simpa using (List.mem_filter.mp hx).2)
  rw [ofFnPart, sort_ofList_of_sortedGE_pos _ hpos (hof.pairwise.filter _).sortedGE _,
    filter_ne_zero_getD_of_sortedGE hof]
  by_cases hi : i < m
  · rw [getD_eq_getElem (by simpa using hi), List.getElem_ofFn]
  · rw [getD_eq_zero_of_length_le (by simp; omega), hzero i (not_lt.mp hi)]

private lemma partition_ext_getD {n : ℕ} {μ ν : n.Partition}
    (h : ∀ i : ℕ, (μ.parts.sort (· ≥ ·)).getD i 0 = (ν.parts.sort (· ≥ ·)).getD i 0) :
    μ = ν := by
  apply sort_parts_injective
  have hlen : (μ.parts.sort (· ≥ ·)).length = (ν.parts.sort (· ≥ ·)).length := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h0 := h (μ.parts.sort (· ≥ ·)).length
      rw [getD_eq_zero_of_length_le le_rfl, getD_eq_getElem hlt] at h0
      have := sorted_parts_pos ν (List.getElem_mem hlt); omega
    · have h0 := h (ν.parts.sort (· ≥ ·)).length
      rw [getD_eq_zero_of_length_le le_rfl, getD_eq_getElem hgt] at h0
      have := sorted_parts_pos μ (List.getElem_mem hgt); omega
  refine List.ext_getElem hlen fun i h1 h2 ↦ ?_
  have hi := h i; rwa [getD_eq_getElem h1, getD_eq_getElem h2] at hi

private lemma count_range_getD {n : ℕ} (μ : n.Partition) {v m : ℕ} (hv : 0 < v)
    (hm : (μ.parts.sort (· ≥ ·)).length ≤ m) :
    ((Finset.range m).filter fun i ↦ (μ.parts.sort (· ≥ ·)).getD i 0 = v).card =
      μ.parts.count v := by
  rw [← count_sort_parts]
  set l := μ.parts.sort (· ≥ ·)
  have hsplit : (Finset.range m).filter (fun i ↦ l.getD i 0 = v) =
      (Finset.range l.length).filter (fun i ↦ l.getD i 0 = v) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_range]
    refine ⟨fun ⟨_, hi⟩ ↦ ⟨?_, hi⟩, fun ⟨hi, h2⟩ ↦ ⟨lt_of_lt_of_le hi hm, h2⟩⟩
    by_contra hge; rw [getD_eq_zero_of_length_le (not_lt.mp hge)] at hi; omega
  rw [hsplit]
  have hcard : ∀ r ≤ l.length,
      ((Finset.range r).filter fun i ↦ l.getD i 0 = v).card = (l.take r).count v := by
    intro r hr; induction r with
    | zero => simp
    | succ r ih =>
      rw [Finset.range_add_one, Finset.filter_insert,
        List.take_succ_eq_append_getElem (by omega), List.count_append, List.count_singleton,
        getD_eq_getElem (by omega)]
      by_cases heq : l[r]'(by omega) = v
      · rw [ite_eq_left heq, Finset.card_insert_of_notMem (by simp), ih (by omega)]; simp [heq]
      · rw [ite_eq_right heq, ih (by omega)]; simp [heq]
  rw [hcard l.length le_rfl, List.take_length]

private lemma card_filter_even_of_pairs (m : ℕ) (P : ℕ → Prop) [DecidablePred P]
    (h : ∀ j < m, P (2 * j) ↔ P (2 * j + 1)) :
    Even ((Finset.range (2 * m)).filter P).card := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hprev := ih fun j hj ↦ h j (Nat.lt_succ_of_lt hj)
    have hsplit : (Finset.range (2 * (m + 1))).filter P =
        (Finset.range (2 * m)).filter P ∪ (if P (2 * m) then {2 * m, 2 * m + 1} else ∅) := by
      ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range]
      by_cases hp : P (2 * m)
      · have hp1 := (h m (Nat.lt_succ_self m)).mp hp
        simp only [ite_eq_left hp, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun ⟨hi, hPi⟩ ↦ if hlt : i < 2 * m then Or.inl ⟨hlt, hPi⟩ else Or.inr (by omega),
          by rintro (⟨hlt, hPi⟩ | rfl | rfl) <;> exact ⟨by omega, by assumption⟩⟩
      · have hp1 : ¬ P (2 * m + 1) := fun h1 ↦ hp ((h m (Nat.lt_succ_self m)).mpr h1)
        simp only [ite_eq_right hp, Finset.notMem_empty, or_false]
        refine ⟨fun ⟨hi, hPi⟩ ↦ ⟨?_, hPi⟩, fun ⟨hlt, hPi⟩ ↦ ⟨by omega, hPi⟩⟩
        by_contra hge
        rcases (by omega : i = 2 * m ∨ i = 2 * m + 1) with rfl | rfl <;> contradiction
    rw [hsplit]
    by_cases hp : P (2 * m)
    · rw [ite_eq_left hp, Finset.card_union_of_disjoint, Finset.card_pair (by omega)]
      · exact hprev.add ⟨1, rfl⟩
      · rw [Finset.disjoint_left]; intro i h1 h2
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert,
          Finset.mem_singleton] at h1 h2; omega
    · rw [ite_eq_right hp, Finset.union_empty]; exact hprev

private lemma card_filter_shift_one (m : ℕ) (P : ℕ → Prop) [DecidablePred P] (h0 : ¬ P 0) :
    ((Finset.range (m + 1)).filter P).card =
      ((Finset.range m).filter fun i ↦ P (i + 1)).card := by
  refine Finset.card_bij (fun i _ ↦ i - 1) ?_ ?_ ?_
  · intro i hi; simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
    have hi0 : 0 < i := Nat.pos_of_ne_zero fun h ↦ h0 (h ▸ hi.2)
    exact ⟨by omega, by rw [Nat.sub_add_cancel hi0]; exact hi.2⟩
  · intro a ha b hb hab; simp only [Finset.mem_filter, Finset.mem_range] at ha hb
    have ha0 : 0 < a := Nat.pos_of_ne_zero fun h ↦ h0 (h ▸ ha.2)
    have hb0 : 0 < b := Nat.pos_of_ne_zero fun h ↦ h0 (h ▸ hb.2); omega
  · intro b hb; simp only [Finset.mem_filter, Finset.mem_range] at hb
    exact ⟨b + 1, by simp only [Finset.mem_filter, Finset.mem_range]; exact ⟨by omega, hb.2⟩,
      by omega⟩

private lemma sum_take_mod_two_of_parity {n p : ℕ} {ξ : n.Partition}
    (hξ : ∀ v, v % 2 = p % 2 → Even (ξ.parts.count v)) {k : ℕ}
    (hdrop : (ξ.parts.sort (· ≥ ·)).getD k 0 < (ξ.parts.sort (· ≥ ·)).getD (k - 1) 0) :
    ((ξ.parts.sort (· ≥ ·)).take k).sum % 2 = if p % 2 = 0 then k % 2 else 0 := by
  set l := ξ.parts.sort (· ≥ ·)
  have hanti : ∀ {a b}, a ≤ b → l.getD b 0 ≤ l.getD a 0 := fun hab ↦ getD_sort_antitone ξ hab
  have hk_pos : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp at hdrop
    · exact hk
  have hsum_mod : (l.take k).sum % 2 =
      ((Finset.range k).filter fun i ↦ l.getD i 0 % 2 = 1).card % 2 := by
    rw [sum_take_eq_range_sum]; clear hdrop hk_pos
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, Finset.range_add_one, Finset.filter_insert]
      by_cases hodd : l.getD k 0 % 2 = 1
      · rw [ite_eq_left hodd, Finset.card_insert_of_notMem (by simp)]; omega
      · rw [ite_eq_right hodd]; omega
  have hpar_card : Even ((Finset.range k).filter fun i ↦ l.getD i 0 % 2 = p % 2).card := by
    set S := (Finset.range k).filter fun i ↦ l.getD i 0 % 2 = p % 2
    rw [Finset.card_eq_sum_card_fiberwise (f := fun i ↦ l.getD i 0) (t := S.image _)
      (fun i hi ↦ Finset.mem_image_of_mem _ hi)]
    refine Finset.sum_induction _ (fun x ↦ Even x) (fun _ _ ha hb ↦ ha.add hb) Even.zero
      fun v hv ↦ ?_
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
    simp only [S, Finset.mem_filter, Finset.mem_range] at hj
    have hv_pos : 0 < l.getD j 0 := by have := hanti (show j ≤ k - 1 by omega); omega
    have hfib : (S.filter fun i ↦ l.getD i 0 = l.getD j 0) =
        (Finset.range (max k l.length)).filter fun i ↦ l.getD i 0 = l.getD j 0 := by
      ext i; simp only [S, Finset.mem_filter, Finset.mem_range]
      refine ⟨fun ⟨⟨hi, _⟩, heq⟩ ↦ ⟨lt_of_lt_of_le hi (le_max_left _ _), heq⟩, fun ⟨_, heq⟩ ↦ ?_⟩
      have hilt : i < k := by
        by_contra hge
        have h1 := hanti (not_lt.mp hge); have h2 := hanti (show j ≤ k - 1 by omega); omega
      exact ⟨⟨hilt, by rw [heq]; exact hj.2⟩, heq⟩
    rw [hfib, count_range_getD ξ hv_pos (le_max_right _ _)]
    exact hξ (l.getD j 0) hj.2
  have hpart : ((Finset.range k).filter fun i ↦ l.getD i 0 % 2 = 1).card +
      ((Finset.range k).filter fun i ↦ l.getD i 0 % 2 = 0).card = k := by
    have hu : ((Finset.range k).filter fun i ↦ l.getD i 0 % 2 = 1) ∪
        ((Finset.range k).filter fun i ↦ l.getD i 0 % 2 = 0) = Finset.range k := by
      ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range]
      exact ⟨by rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h, fun h ↦ by
        rcases Nat.mod_two_eq_zero_or_one (l.getD i 0) with h0 | h1
        · exact Or.inr ⟨h, h0⟩
        · exact Or.inl ⟨h, h1⟩⟩
    rw [← Finset.card_union_of_disjoint, hu, Finset.card_range]
    rw [Finset.disjoint_left]; intro i h1 h2; simp only [Finset.mem_filter] at h1 h2; omega
  rw [hsum_mod]
  have hev := Nat.even_iff.mp hpar_card
  rcases Nat.mod_two_eq_zero_or_one p with hp0 | hp1
  · simp only [hp0, ↓reduceIte] at hev ⊢; omega
  · simp only [hp1] at hev ⊢; simp only [Nat.one_ne_zero, ↓reduceIte]; omega

/-! ### Top-increment, bottom-decrement, and Springer dual maps -/

/-- Increment the largest part of a decreasing list by `1`, or return `[1]` on the empty list. -/
@[expose] def addTopOneList : List ℕ → List ℕ
  | [] => [1]
  | a :: t => (a + 1) :: t

@[simp] theorem addTopOneList_nil : addTopOneList [] = [1] := rfl

@[simp] theorem addTopOneList_cons (a : ℕ) (t : List ℕ) :
    addTopOneList (a :: t) = (a + 1) :: t := rfl

/-- Decrement the last positive part of a decreasing list by `1`, dropping it if it becomes `0`. -/
@[expose] def subBottomOneList : List ℕ → List ℕ
  | [] => []
  | [a] => if a ≤ 1 then [] else [a - 1]
  | a :: b :: t => a :: subBottomOneList (b :: t)

@[simp] theorem subBottomOneList_nil : subBottomOneList [] = [] := rfl

@[simp] theorem subBottomOneList_singleton (a : ℕ) :
    subBottomOneList [a] = if a ≤ 1 then [] else [a - 1] := rfl

@[simp] theorem subBottomOneList_cons_cons (a b : ℕ) (t : List ℕ) :
    subBottomOneList (a :: b :: t) = a :: subBottomOneList (b :: t) := rfl

/-- The sum of `addTopOneList l` is `l.sum + 1`. -/
theorem addTopOneList_sum (l : List ℕ) : (addTopOneList l).sum = l.sum + 1 := by
  cases l with | nil => simp [addTopOneList] | cons a t => simp [addTopOneList]; omega

/-- The sum of `subBottomOneList l` on a nonempty positive list is `l.sum - 1`. -/
theorem subBottomOneList_sum {l : List ℕ} (hne : l ≠ []) (hpos : ∀ x ∈ l, 0 < x) :
    (subBottomOneList l).sum + 1 = l.sum := by
  match l with
  | [] => exact (hne rfl).elim
  | [a] => have := hpos a (by simp); simp only [subBottomOneList]; split_ifs <;> simp <;> omega
  | a :: b :: t =>
    have ih := subBottomOneList_sum (l := b :: t) (by simp)
      (fun x hx ↦ hpos x (List.mem_cons_of_mem a hx))
    simp only [subBottomOneList, List.sum_cons] at ih ⊢; omega

private lemma addTopOneList_pos_sorted {l : List ℕ} (hpos : ∀ x ∈ l, 0 < x) (hsort : l.SortedGE) :
    (∀ x ∈ addTopOneList l, 0 < x) ∧ (addTopOneList l).SortedGE := by
  cases l with
  | nil => simp [addTopOneList, List.sortedGE_iff_pairwise]
  | cons a t =>
    simp only [addTopOneList, List.sortedGE_iff_pairwise, List.pairwise_cons] at hsort ⊢
    refine ⟨fun x hx ↦ ?_, fun y hy ↦ (hsort.1 y hy).trans (Nat.le_succ a), hsort.2⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact Nat.succ_pos a
    · exact hpos x (List.mem_cons_of_mem a hx)

private lemma subBottomOneList_mem_le {a : ℕ} :
    ∀ {xs : List ℕ}, (∀ x ∈ xs, x ≤ a) → ∀ x ∈ subBottomOneList xs, x ≤ a
  | [], _ => by simp [subBottomOneList]
  | [c], hxs => by
    intro x hx; simp only [subBottomOneList] at hx; split_ifs at hx
    · simp at hx
    · simp only [List.mem_singleton] at hx; have := hxs c (by simp); omega
  | c :: d :: rest, hxs => by
    intro x hx; simp only [subBottomOneList, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact hxs x (by simp)
    · exact subBottomOneList_mem_le (fun y hy ↦ hxs y (List.mem_cons_of_mem c hy)) x hx

private lemma subBottomOneList_props {l : List ℕ} (hpos : ∀ x ∈ l, 0 < x) (hsort : l.SortedGE) :
    (∀ x ∈ subBottomOneList l, 0 < x) ∧ (subBottomOneList l).SortedGE ∧
      (subBottomOneList l).length ≤ l.length := by
  match l with
  | [] => simp [subBottomOneList, List.sortedGE_iff_pairwise]
  | [a] => simp only [subBottomOneList, List.sortedGE_iff_pairwise]; split_ifs <;> simp; omega
  | a :: b :: t =>
    have htail := subBottomOneList_props (fun x hx ↦ hpos x (List.mem_cons_of_mem a hx))
      hsort.pairwise.tail.sortedGE
    refine ⟨fun x hx ↦ ?_, ?_, Nat.succ_le_succ htail.2.2⟩
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact hpos x (by simp)
      · exact htail.1 x hx
    · simp only [subBottomOneList, List.sortedGE_iff_pairwise, List.pairwise_cons]
      exact ⟨subBottomOneList_mem_le (List.pairwise_cons.mp hsort.pairwise).1, htail.2.1.pairwise⟩

private lemma subBottomOneList_take_of_lt :
    ∀ {l : List ℕ} {r : ℕ}, r < l.length → (subBottomOneList l).take r = l.take r
  | _, 0, _ => by simp
  | [], _ + 1, hr => by simp at hr
  | [_], _ + 1, hr => by simp at hr
  | a :: b :: t, r + 1, hr => by
    simp only [subBottomOneList, List.take_succ_cons, List.cons.injEq, true_and]
    exact subBottomOneList_take_of_lt (l := b :: t) (by simp at hr ⊢; omega)

/-- Increment the largest part of `μ` by `1` (producing `[1]` when `n = 0`), denoted $\mu^+$ in
the nilpotent-orbit literature. -/
@[expose] def addTopOne {n : ℕ} (μ : n.Partition) : (n + 1).Partition :=
  ofList (addTopOneList (μ.parts.sort (· ≥ ·)))
    ((addTopOneList_sum _).trans (by rw [μ.sum_sort_parts]))

theorem addTopOne_def {n : ℕ} (μ : n.Partition) :
    μ.addTopOne = ofList (addTopOneList (μ.parts.sort (· ≥ ·)))
      ((addTopOneList_sum _).trans (by rw [μ.sum_sort_parts])) := rfl

theorem addTopOne_parts {n : ℕ} (μ : n.Partition) :
    μ.addTopOne.parts = (addTopOneList (μ.parts.sort (· ≥ ·)) : Multiset ℕ) :=
  ofList_parts_of_pos _
    (addTopOneList_pos_sorted (fun _ hx ↦ sorted_parts_pos μ hx) (sorted_parts_sortedGE μ)).1 _

theorem addTopOne_sort {n : ℕ} (μ : n.Partition) :
    μ.addTopOne.parts.sort (· ≥ ·) = addTopOneList (μ.parts.sort (· ≥ ·)) :=
  have h := addTopOneList_pos_sorted (fun _ hx ↦ sorted_parts_pos μ hx) (sorted_parts_sortedGE μ)
  sort_ofList_of_sortedGE_pos _ h.1 h.2 _

private lemma addTopOne_sum_take {n : ℕ} (μ : n.Partition) {k : ℕ} (hk : 1 ≤ k) :
    ((μ.addTopOne.parts.sort (· ≥ ·)).take k).sum = ((μ.parts.sort (· ≥ ·)).take k).sum + 1 := by
  rw [addTopOne_sort]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  cases μ.parts.sort (· ≥ ·) with
  | nil => simp [addTopOneList]
  | cons a t => simp only [addTopOneList, List.take_succ_cons, List.sum_cons]; omega

/-- Decrement the smallest positive part of `ν` by `1` (dropping it if it becomes `0`), denoted
$\nu^-$ in the nilpotent-orbit literature. -/
@[expose] def subBottomOne {n : ℕ} (ν : (n + 1).Partition) : n.Partition :=
  ofList (subBottomOneList (ν.parts.sort (· ≥ ·)))
    (by
      have hne : ν.parts.sort (· ≥ ·) ≠ [] := fun h ↦ by
        have hsum := ν.sum_sort_parts; rw [h, List.sum_nil] at hsum; omega
      have h1 := subBottomOneList_sum hne
        (fun _ hx ↦ ν.parts_pos ((Multiset.mem_sort (· ≥ ·)).mp hx))
      rw [ν.sum_sort_parts] at h1; omega)

theorem subBottomOne_def {n : ℕ} (ν : (n + 1).Partition) :
    ν.subBottomOne = ofList (subBottomOneList (ν.parts.sort (· ≥ ·)))
      (by
        have hne : ν.parts.sort (· ≥ ·) ≠ [] := fun h ↦ by
          have hsum := ν.sum_sort_parts; rw [h, List.sum_nil] at hsum; omega
        have h1 := subBottomOneList_sum hne
          (fun _ hx ↦ ν.parts_pos ((Multiset.mem_sort (· ≥ ·)).mp hx))
        rw [ν.sum_sort_parts] at h1; omega) := rfl

theorem subBottomOne_parts {n : ℕ} (ν : (n + 1).Partition) :
    ν.subBottomOne.parts = (subBottomOneList (ν.parts.sort (· ≥ ·)) : Multiset ℕ) :=
  ofList_parts_of_pos _
    (subBottomOneList_props (fun _ hx ↦ sorted_parts_pos ν hx) (sorted_parts_sortedGE ν)).1 _

theorem subBottomOne_sort {n : ℕ} (ν : (n + 1).Partition) :
    ν.subBottomOne.parts.sort (· ≥ ·) = subBottomOneList (ν.parts.sort (· ≥ ·)) :=
  have h := subBottomOneList_props (fun _ hx ↦ sorted_parts_pos ν hx) (sorted_parts_sortedGE ν)
  sort_ofList_of_sortedGE_pos _ h.1 h.2.1 _

private lemma subBottomOne_sum_take {n : ℕ} (ν : (n + 1).Partition) (k : ℕ) :
    ((ν.subBottomOne.parts.sort (· ≥ ·)).take k).sum =
      if k < (ν.parts.sort (· ≥ ·)).length then ((ν.parts.sort (· ≥ ·)).take k).sum else n := by
  by_cases hk : k < (ν.parts.sort (· ≥ ·)).length
  · rw [ite_eq_left hk, subBottomOne_sort, subBottomOneList_take_of_lt hk]
  · rw [ite_eq_right hk, subBottomOne_sort]
    have hlen := (subBottomOneList_props (fun _ hx ↦ sorted_parts_pos ν hx)
      (sorted_parts_sortedGE ν)).2.2
    rw [List.take_of_length_le (hlen.trans (not_lt.mp hk)), ← subBottomOne_sort, sum_sort_parts]

/-- The **Springer dual map** $S : \mathcal{P}(2n) \to \mathcal{P}_1(2n+1)$, sending
$\mu \mapsto (\mu^+)_B$. -/
@[expose] noncomputable def springerDual {n : ℕ} (μ : (2 * n).Partition) : (2 * n + 1).Partition :=
  μ.addTopOne.bCollapse

theorem springerDual_def {n : ℕ} (μ : (2 * n).Partition) :
    μ.springerDual = μ.addTopOne.bCollapse := rfl

/-- The **inverse Springer dual map** $S^{-1} : \mathcal{P}(2n+1) \to \mathcal{P}_{-1}(2n)$,
sending $\nu \mapsto (\nu^-)_C$. -/
@[expose] noncomputable def springerDualInv {n : ℕ} (ν : (2 * n + 1).Partition) :
    (2 * n).Partition :=
  ν.subBottomOne.cCollapse (even_two_mul n)

theorem springerDualInv_def {n : ℕ} (ν : (2 * n + 1).Partition) :
    ν.springerDualInv = ν.subBottomOne.cCollapse (even_two_mul n) := rfl

/-! ### Closed-form Springer dual and bijection theorem -/

private lemma isSpecialTypeC_odd_pair_eq {n : ℕ} {μ : n.Partition} (hμ : μ.IsSpecialTypeC) :
    ∀ j : ℕ, (μ.parts.sort (· ≥ ·)).getD (2 * j) 0 % 2 = 1 →
      (μ.parts.sort (· ≥ ·)).getD (2 * j) 0 = (μ.parts.sort (· ≥ ·)).getD (2 * j + 1) 0 := by
  obtain ⟨_, hodd_mult, hpair⟩ := (isSpecialTypeC_iff_pairedParity μ).mp hμ
  set l := μ.parts.sort (· ≥ ·)
  have hanti : ∀ {a b}, a ≤ b → l.getD b 0 ≤ l.getD a 0 := fun hab ↦ getD_sort_antitone μ hab
  intro j; induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hodd; set v := l.getD (2 * j) 0; have hv_pos : 0 < v := by omega
    have hpre : Even ((Finset.range (2 * j)).filter fun i ↦ l.getD i 0 = v).card :=
      card_filter_even_of_pairs j (fun i ↦ l.getD i 0 = v) fun t ht ↦
        ⟨fun h1 ↦ by rw [← ih t ht (h1.symm ▸ hodd), h1],
         fun h2 ↦ by rw [ih t ht (by rw [hpair t, h2]; exact hodd), h2]⟩
    have htot : Even ((Finset.range (max (2 * j + 2) l.length)).filter
        fun i ↦ l.getD i 0 = v).card := by
      rw [count_range_getD μ hv_pos (le_max_right _ _)]; exact hodd_mult v (Nat.odd_iff.mpr hodd)
    by_contra hne
    have hgt : l.getD (2 * j + 1) 0 < v := lt_of_le_of_ne (hanti (by omega)) (Ne.symm hne)
    have hset : (Finset.range (max (2 * j + 2) l.length)).filter (fun i ↦ l.getD i 0 = v) =
        insert (2 * j) ((Finset.range (2 * j)).filter fun i ↦ l.getD i 0 = v) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert]
      exact ⟨fun ⟨_, hi⟩ ↦ if hlt : i < 2 * j then Or.inr ⟨hlt, hi⟩
        else if heq : i = 2 * j then Or.inl heq
        else by have := hanti (show 2 * j + 1 ≤ i by omega); omega,
        fun h ↦ h.elim (fun heq ↦ ⟨by omega, heq ▸ rfl⟩) (fun ⟨hlt, hi⟩ ↦ ⟨by omega, hi⟩)⟩
    rw [hset, Finset.card_insert_of_notMem (by simp)] at htot
    have := Nat.even_iff.mp hpre; have := Nat.even_iff.mp htot; omega

private lemma isSpecialTypeB_odd_zero {n : ℕ} {ν : n.Partition} (hν : ν.IsSpecialTypeB) :
    (ν.parts.sort (· ≥ ·)).getD 0 0 % 2 = 1 := by
  obtain ⟨hn_odd, heven_mult, hpair⟩ := (isSpecialTypeB_iff_pairedParity ν).mp hν
  set l := ν.parts.sort (· ≥ ·)
  have hanti : ∀ {a b}, a ≤ b → l.getD b 0 ≤ l.getD a 0 := fun hab ↦ getD_sort_antitone ν hab
  have hex_odd : ∃ i, l.getD i 0 % 2 = 1 := by
    by_contra hall; push Not at hall
    have hsum_ev : l.sum % 2 = 0 := by
      rw [← List.take_length (l := l), sum_take_eq_range_sum, Finset.sum_nat_mod,
        Finset.sum_eq_zero (fun i _ ↦ by have := hall i; omega)]; simp
    rw [ν.sum_sort_parts] at hsum_ev; have := Nat.odd_iff.mp hn_odd; omega
  classical
  let k := Nat.find hex_odd
  have hk_odd : l.getD k 0 % 2 = 1 := Nat.find_spec hex_odd
  by_contra h0_ne
  have hk_pos : 0 < k := by
    refine Nat.pos_of_ne_zero fun hk_eq ↦ h0_ne ?_
    rwa [hk_eq] at hk_odd
  have hlt_even : ∀ i < k, l.getD i 0 % 2 = 0 := fun i hi ↦ by
    have := Nat.find_min hex_odd hi; omega
  rcases Nat.mod_two_eq_zero_or_one k with hke | hko
  · have hp := hpair (k / 2) (by omega)
    rw [show 2 * (k / 2) - 1 = k - 1 by omega, show 2 * (k / 2) = k by omega] at hp
    have := hlt_even (k - 1) (by omega); omega
  · have hdrop : l.getD k 0 < l.getD (k - 1) 0 := by
      have := hanti (show k - 1 ≤ k by omega); have := hlt_even (k - 1) (by omega); omega
    have hmod := sum_take_mod_two_of_parity (p := 0)
      (fun v hv ↦ heven_mult v (Nat.even_iff.mpr hv)) hdrop
    have htake_ev : ((ν.parts.sort (· ≥ ·)).take k).sum % 2 = 0 := by
      rw [sum_take_eq_range_sum, Finset.sum_nat_mod,
        Finset.sum_eq_zero (fun i hi ↦ hlt_even i (Finset.mem_range.mp hi))]; simp
    simp only [Nat.zero_mod, ↓reduceIte] at hmod; omega

private lemma isSpecialTypeB_even_pair_eq {n : ℕ} {ν : n.Partition} (hν : ν.IsSpecialTypeB) :
    ∀ j : ℕ, 1 ≤ j → (ν.parts.sort (· ≥ ·)).getD (2 * j - 1) 0 % 2 = 0 →
      (ν.parts.sort (· ≥ ·)).getD (2 * j - 1) 0 = (ν.parts.sort (· ≥ ·)).getD (2 * j) 0 := by
  have h0_odd := isSpecialTypeB_odd_zero hν
  obtain ⟨_, heven_mult, hpair⟩ := (isSpecialTypeB_iff_pairedParity ν).mp hν
  set l := ν.parts.sort (· ≥ ·)
  have hanti : ∀ {a b}, a ≤ b → l.getD b 0 ≤ l.getD a 0 := fun hab ↦ getD_sort_antitone ν hab
  intro j; induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hj hev; set v := l.getD (2 * j - 1) 0
    rcases Nat.eq_zero_or_pos v with hv0 | hv_pos
    · have := hanti (show 2 * j - 1 ≤ 2 * j by omega); omega
    · have h0ne : l.getD 0 0 ≠ v := fun heq ↦ by rw [heq] at h0_odd; omega
      have hpre : Even ((Finset.range (2 * j - 1)).filter fun i ↦ l.getD i 0 = v).card := by
        rw [show 2 * j - 1 = 2 * (j - 1) + 1 by omega,
          card_filter_shift_one (2 * (j - 1)) (fun i ↦ l.getD i 0 = v) h0ne]
        refine card_filter_even_of_pairs (j - 1) (fun i ↦ l.getD (i + 1) 0 = v) fun t ht ↦ ?_
        rw [show 2 * t + 1 = 2 * (t + 1) - 1 by omega,
          show 2 * (t + 1) - 1 + 1 = 2 * (t + 1) by omega]
        exact ⟨fun h1 ↦ by rw [← ih (t + 1) (by omega) (by omega) (h1.symm ▸ hev), h1],
          fun h2 ↦ by
            rw [ih (t + 1) (by omega) (by omega) (by rw [hpair (t + 1) (by omega), h2]; exact hev),
              h2]⟩
      have htot : Even ((Finset.range (max (2 * j + 1) l.length)).filter
          fun i ↦ l.getD i 0 = v).card := by
        rw [count_range_getD ν hv_pos (le_max_right _ _)]; exact heven_mult v (Nat.even_iff.mpr hev)
      by_contra hne
      have hgt : l.getD (2 * j) 0 < v := lt_of_le_of_ne (hanti (by omega)) (Ne.symm hne)
      have hset : (Finset.range (max (2 * j + 1) l.length)).filter (fun i ↦ l.getD i 0 = v) =
          insert (2 * j - 1) ((Finset.range (2 * j - 1)).filter fun i ↦ l.getD i 0 = v) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert]
        exact ⟨fun ⟨_, hi⟩ ↦ if hlt : i < 2 * j - 1 then Or.inr ⟨hlt, hi⟩
          else if heq : i = 2 * j - 1 then Or.inl heq
          else by have := hanti (show 2 * j ≤ i by omega); omega,
          fun h ↦ h.elim (fun heq ↦ heq ▸ ⟨by omega, rfl⟩) (fun ⟨hlt, hi⟩ ↦ ⟨by omega, hi⟩)⟩
      rw [hset, Finset.card_insert_of_notMem (by simp)] at htot
      have := Nat.even_iff.mp hpre; have := Nat.even_iff.mp htot; omega

private lemma isSpecialTypeB_length_odd {n : ℕ} {ν : n.Partition} (hν : ν.IsSpecialTypeB) :
    (ν.parts.sort (· ≥ ·)).length % 2 = 1 := by
  have h0_odd := isSpecialTypeB_odd_zero hν
  have hlen_pos : 0 < (ν.parts.sort (· ≥ ·)).length := by
    by_contra h; have hnil : ν.parts.sort (· ≥ ·) = [] := List.eq_nil_of_length_eq_zero (by omega)
    rw [hnil] at h0_odd; simp at h0_odd
  by_contra hne
  have hj : 1 ≤ (ν.parts.sort (· ≥ ·)).length / 2 := by omega
  have hp := ((isSpecialTypeB_iff_pairedParity ν).mp hν).2.2 ((ν.parts.sort (· ≥ ·)).length / 2) hj
  have h1 : 2 * ((ν.parts.sort (· ≥ ·)).length / 2) - 1 = (ν.parts.sort (· ≥ ·)).length - 1 := by
    omega
  have h2 : 2 * ((ν.parts.sort (· ≥ ·)).length / 2) = (ν.parts.sort (· ≥ ·)).length := by omega
  have hlast0 : (ν.parts.sort (· ≥ ·)).getD (ν.parts.sort (· ≥ ·)).length 0 = 0 :=
    getD_eq_zero_of_length_le le_rfl
  rw [h1, h2, hlast0] at hp
  have heq := isSpecialTypeB_even_pair_eq hν ((ν.parts.sort (· ≥ ·)).length / 2) hj
    (by rw [h1]; omega)
  rw [h1, h2, hlast0, getD_eq_getElem (by omega)] at heq
  have := sorted_parts_pos ν (List.getElem_mem (by omega : (ν.parts.sort (· ≥ ·)).length - 1 <
    (ν.parts.sort (· ≥ ·)).length)); omega

/-- Explicit closed-form entry function for the Springer dual of a special type-$C$ partition,
acting on the 0-indexed padded decreasing part sequence `d`. -/
@[expose] def springerDualFun (d : ℕ → ℕ) (i : ℕ) : ℕ :=
  if d i % 2 = 1 then d i
  else if i = 0 then d 0 + 1
  else if i % 2 = 1 then if d i = d (i + 1) then d i else d i - 1
  else if d (i - 1) = d i then d i else d i + 1

theorem springerDualFun_def (d : ℕ → ℕ) (i : ℕ) :
    springerDualFun d i =
      if d i % 2 = 1 then d i
      else if i = 0 then d 0 + 1
      else if i % 2 = 1 then if d i = d (i + 1) then d i else d i - 1
      else if d (i - 1) = d i then d i else d i + 1 := rfl

/-- Explicit closed-form entry function for the inverse Springer dual of a special type-$B$
partition, acting on the 0-indexed padded decreasing part sequence `e`. -/
@[expose] def springerDualInvFun (e : ℕ → ℕ) (i : ℕ) : ℕ :=
  if e i % 2 = 0 then e i
  else if i % 2 = 0 then if e i = e (i + 1) then e i else e i - 1
  else if e (i - 1) = e i then e i else e i + 1

theorem springerDualInvFun_def (e : ℕ → ℕ) (i : ℕ) :
    springerDualInvFun e i =
      if e i % 2 = 0 then e i
      else if i % 2 = 0 then if e i = e (i + 1) then e i else e i - 1
      else if e (i - 1) = e i then e i else e i + 1 := rfl

private lemma springerDualFun_zero (d : ℕ → ℕ) :
    springerDualFun d 0 = if d 0 % 2 = 1 then d 0 else d 0 + 1 := by simp [springerDualFun]

private lemma springerDualFun_odd (d : ℕ → ℕ) {i : ℕ} (hi : i % 2 = 1) :
    springerDualFun d i =
      if d i % 2 = 1 then d i else if d i = d (i + 1) then d i else d i - 1 := by
  have hi0 : i ≠ 0 := by omega
  simp [springerDualFun, hi0, hi]

private lemma springerDualFun_even_pos (d : ℕ → ℕ) {i : ℕ} (hi0 : i ≠ 0) (hi : i % 2 = 0) :
    springerDualFun d i =
      if d i % 2 = 1 then d i else if d (i - 1) = d i then d i else d i + 1 := by
  have hne : i % 2 ≠ 1 := by omega
  simp [springerDualFun, hi0, hne]

private lemma springerDualInvFun_even (e : ℕ → ℕ) {i : ℕ} (hi : i % 2 = 0) :
    springerDualInvFun e i =
      if e i % 2 = 0 then e i else if e i = e (i + 1) then e i else e i - 1 := by
  simp [springerDualInvFun, hi]

private lemma springerDualInvFun_odd (e : ℕ → ℕ) {i : ℕ} (hi : i % 2 = 1) :
    springerDualInvFun e i =
      if e i % 2 = 0 then e i else if e (i - 1) = e i then e i else e i + 1 := by
  have hne : i % 2 ≠ 0 := by omega
  simp [springerDualInvFun, hne]

private lemma springerDualFun_antitone {d : ℕ → ℕ} (hanti : Antitone d)
    (hpair : ∀ j, d (2 * j) % 2 = d (2 * j + 1) % 2)
    (hodd : ∀ j, d (2 * j) % 2 = 1 → d (2 * j) = d (2 * j + 1)) :
    Antitone (springerDualFun d) := by
  refine antitone_nat_of_succ_le fun i ↦ ?_
  have hle1 : d (i + 1) ≤ d i := hanti (Nat.le_succ i)
  have hle2 : d (i + 2) ≤ d (i + 1) := hanti (Nat.le_succ (i + 1))
  rcases Nat.mod_two_eq_zero_or_one i with hi0 | hi1
  · have hp : d i % 2 = d (i + 1) % 2 := by
      have := hpair (i / 2); rwa [show 2 * (i / 2) = i by omega] at this
    have ho : d i % 2 = 1 → d i = d (i + 1) := by
      have := hodd (i / 2); rwa [show 2 * (i / 2) = i by omega] at this
    rw [springerDualFun_odd d (by omega)]
    rcases Nat.eq_zero_or_pos i with rfl | hipos
    · rw [springerDualFun_zero]; split_ifs <;> omega
    · have := hanti (Nat.sub_le i 1)
      rw [springerDualFun_even_pos d (by omega) hi0]; split_ifs <;> omega
  · rw [springerDualFun_odd d hi1, springerDualFun_even_pos d (by omega) (by omega),
      Nat.add_sub_cancel]
    split_ifs <;> omega

private lemma springerDualInvFun_antitone {e : ℕ → ℕ} (hanti : Antitone e)
    (hpair : ∀ j, 1 ≤ j → e (2 * j - 1) % 2 = e (2 * j) % 2)
    (hev : ∀ j, 1 ≤ j → e (2 * j - 1) % 2 = 0 → e (2 * j - 1) = e (2 * j)) :
    Antitone (springerDualInvFun e) := by
  refine antitone_nat_of_succ_le fun i ↦ ?_
  have hle1 : e (i + 1) ≤ e i := hanti (Nat.le_succ i)
  have hle2 : e (i + 2) ≤ e (i + 1) := hanti (Nat.le_succ (i + 1))
  rcases Nat.mod_two_eq_zero_or_one i with hi0 | hi1
  · rw [springerDualInvFun_even e hi0, springerDualInvFun_odd e (by omega), Nat.add_sub_cancel]
    split_ifs <;> omega
  · have hp : e i % 2 = e (i + 1) % 2 := by
      have := hpair ((i + 1) / 2) (by omega)
      rwa [show 2 * ((i + 1) / 2) - 1 = i by omega, show 2 * ((i + 1) / 2) = i + 1 by omega] at this
    have he : e i % 2 = 0 → e i = e (i + 1) := by
      have := hev ((i + 1) / 2) (by omega)
      rwa [show 2 * ((i + 1) / 2) - 1 = i by omega, show 2 * ((i + 1) / 2) = i + 1 by omega] at this
    have := hanti (Nat.sub_le i 1)
    rw [springerDualInvFun_odd e hi1, springerDualInvFun_even e (by omega)]; split_ifs <;> omega

private lemma springerDualFun_sum_range {d : ℕ → ℕ} (hanti : Antitone d)
    (hpair : ∀ j, d (2 * j) % 2 = d (2 * j + 1) % 2) (k : ℕ) :
    ∑ i ∈ Finset.range k, springerDualFun d i =
      (∑ i ∈ Finset.range k, d i) +
        if k = 0 then 0
        else if k % 2 = 1 then (if d (k - 1) % 2 = 0 then 1 else 0)
        else if d (k - 1) % 2 = 0 ∧ d (k - 1) = d k then 1 else 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih, Nat.add_sub_cancel]
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · rw [springerDualFun_zero]
      simp only [↓reduceIte, Nat.add_zero, Nat.add_eq_zero_iff, one_ne_zero, and_false]
      split_ifs <;> omega
    · rw [ite_eq_right (by omega : ¬ k = 0), ite_eq_right (by omega : ¬ k + 1 = 0)]
      rcases Nat.mod_two_eq_zero_or_one k with hk0 | hk1
      · have := hanti (Nat.sub_le k 1)
        rw [ite_eq_right (by omega : ¬ k % 2 = 1), ite_eq_left (by omega : (k + 1) % 2 = 1),
          springerDualFun_even_pos d (by omega) hk0]; split_ifs <;> omega
      · have hp : d (k - 1) % 2 = d k % 2 := by
          have := hpair ((k - 1) / 2)
          rwa [show 2 * ((k - 1) / 2) = k - 1 by omega, show k - 1 + 1 = k by omega] at this
        have := hanti (Nat.sub_le k 1)
        have hle2 : d (k + 1) ≤ d k := hanti (Nat.le_succ k)
        rw [ite_eq_left hk1, ite_eq_right (by omega : ¬ (k + 1) % 2 = 1), springerDualFun_odd d hk1]
        by_cases h0 : d (k - 1) % 2 = 0
        · rw [ite_eq_left h0, ite_eq_right (by omega : ¬ d k % 2 = 1)]
          by_cases heq : d k = d (k + 1)
          · rw [ite_eq_left heq, ite_eq_left ⟨by omega, heq⟩]; omega
          · rw [ite_eq_right heq, ite_eq_right (fun h ↦ heq h.2)]
            have hdk_pos : 1 ≤ d k := by omega
            omega
        · rw [ite_eq_right h0, ite_eq_left (by omega : d k % 2 = 1),
            ite_eq_right (fun h ↦ h0 (by omega))]; omega

private lemma springerDualInvFun_sum_range {e : ℕ → ℕ} (hanti : Antitone e)
    (h0_odd : e 0 % 2 = 1) (hpair : ∀ j, 1 ≤ j → e (2 * j - 1) % 2 = e (2 * j) % 2) (k : ℕ) :
    (∑ i ∈ Finset.range k, springerDualInvFun e i) +
      (if k = 0 then 0
       else if k % 2 = 0 then (if e (k - 1) % 2 = 0 then 1 else 0)
       else if e (k - 1) % 2 = 0 ∨ e (k - 1) ≠ e k then 1 else 0) =
      ∑ i ∈ Finset.range k, e i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Nat.add_sub_cancel]
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · rw [springerDualInvFun_even e (by simp)]
      simp only [Finset.range_zero, Finset.sum_empty, zero_add, one_ne_zero, ↓reduceIte,
        Nat.one_mod]
      split_ifs <;> omega
    · rw [ite_eq_right (by omega : ¬ k = 0)] at ih
      rw [ite_eq_right (by omega : ¬ k + 1 = 0)]
      rcases Nat.mod_two_eq_zero_or_one k with hk0 | hk1
      · have hp : e (k - 1) % 2 = e k % 2 := by
          have := hpair (k / 2) (by omega)
          rwa [show 2 * (k / 2) - 1 = k - 1 by omega, show 2 * (k / 2) = k by omega] at this
        have := hanti (show k ≤ k + 1 by omega)
        rw [ite_eq_left hk0] at ih
        rw [ite_eq_right (by omega : ¬ (k + 1) % 2 = 0), springerDualInvFun_even e hk0]
        split_ifs at ih ⊢ <;> omega
      · have := hanti (Nat.sub_le k 1)
        rw [ite_eq_right (by omega : ¬ k % 2 = 0)] at ih
        rw [ite_eq_left (by omega : (k + 1) % 2 = 0), springerDualInvFun_odd e hk1]
        split_ifs at ih ⊢ <;> omega

private lemma springerDualFun_isSpecialTypeB_aux {n : ℕ} {μ : (2 * n).Partition}
    (ν : (2 * n + 1).Partition)
    (hν : ∀ i, (ν.parts.sort (· ≥ ·)).getD i 0 =
      springerDualFun (fun j ↦ (μ.parts.sort (· ≥ ·)).getD j 0) i) :
    ν.IsSpecialTypeB := by
  set d : ℕ → ℕ := fun j ↦ (μ.parts.sort (· ≥ ·)).getD j 0
  have h0_odd : (ν.parts.sort (· ≥ ·)).getD 0 0 % 2 = 1 := by
    rw [hν 0, springerDualFun_zero]; split_ifs <;> omega
  have hpair_eq : ∀ j : ℕ, 1 ≤ j →
      (ν.parts.sort (· ≥ ·)).getD (2 * j - 1) 0 % 2 = (ν.parts.sort (· ≥ ·)).getD (2 * j) 0 % 2 ∧
      ((ν.parts.sort (· ≥ ·)).getD (2 * j - 1) 0 % 2 = 0 →
        (ν.parts.sort (· ≥ ·)).getD (2 * j - 1) 0 = (ν.parts.sort (· ≥ ·)).getD (2 * j) 0) := by
    intro j hj
    rw [hν (2 * j - 1), hν (2 * j),
      springerDualFun_odd d (by omega), springerDualFun_even_pos d (by omega) (by omega),
      show 2 * j - 1 + 1 = 2 * j by omega]
    have : d (2 * j) ≤ d (2 * j - 1) := getD_sort_antitone μ (by omega)
    split_ifs <;> omega
  rw [isSpecialTypeB_iff_pairedParity]
  refine ⟨⟨n, rfl⟩, ?_, fun j hj ↦ (hpair_eq j hj).1⟩
  intro v hv
  rcases Nat.eq_zero_or_pos v with rfl | hv_pos
  · rw [count_parts_zero]; exact Even.zero
  · set m := (ν.parts.sort (· ≥ ·)).length
    rw [← count_range_getD ν hv_pos (show m ≤ 2 * m + 1 by omega),
      card_filter_shift_one (2 * m) (fun i ↦ (ν.parts.sort (· ≥ ·)).getD i 0 = v)
        (fun heq ↦ by rw [heq] at h0_odd; have := Nat.even_iff.mp hv; omega)]
    refine card_filter_even_of_pairs m (fun i ↦ (ν.parts.sort (· ≥ ·)).getD (i + 1) 0 = v)
      fun t _ ↦ ?_
    have hpe := hpair_eq (t + 1) (by omega)
    rw [show 2 * (t + 1) - 1 = 2 * t + 1 by omega,
      show 2 * (t + 1) = 2 * t + 1 + 1 by omega] at hpe
    have hv0 : v % 2 = 0 := Nat.even_iff.mp hv
    exact ⟨fun ha ↦ by rw [← hpe.2 (ha.symm ▸ hv0), ha],
      fun hb ↦ by rw [hpe.2 (by rw [hpe.1, hb]; exact hv0), hb]⟩

private lemma springerDualInvFun_isSpecialTypeC_aux {n : ℕ} {ν : (2 * n + 1).Partition}
    (μ : (2 * n).Partition)
    (hμ : ∀ i, (μ.parts.sort (· ≥ ·)).getD i 0 =
      springerDualInvFun (fun j ↦ (ν.parts.sort (· ≥ ·)).getD j 0) i) :
    μ.IsSpecialTypeC := by
  set e : ℕ → ℕ := fun j ↦ (ν.parts.sort (· ≥ ·)).getD j 0
  have hpair_eq : ∀ j : ℕ,
      (μ.parts.sort (· ≥ ·)).getD (2 * j) 0 % 2 = (μ.parts.sort (· ≥ ·)).getD (2 * j + 1) 0 % 2 ∧
      ((μ.parts.sort (· ≥ ·)).getD (2 * j) 0 % 2 = 1 →
        (μ.parts.sort (· ≥ ·)).getD (2 * j) 0 = (μ.parts.sort (· ≥ ·)).getD (2 * j + 1) 0) := by
    intro j
    rw [hμ (2 * j), hμ (2 * j + 1),
      springerDualInvFun_even e (by omega), springerDualInvFun_odd e (by omega), Nat.add_sub_cancel]
    have : e (2 * j + 1) ≤ e (2 * j) := getD_sort_antitone ν (Nat.le_succ _)
    split_ifs <;> omega
  rw [isSpecialTypeC_iff_pairedParity]
  refine ⟨even_two_mul n, ?_, fun j ↦ (hpair_eq j).1⟩
  intro v hv
  have hv_pos : 0 < v := Nat.pos_of_ne_zero fun h ↦ by subst h; simp at hv
  set m := (μ.parts.sort (· ≥ ·)).length
  rw [← count_range_getD μ hv_pos (show m ≤ 2 * m by omega)]
  refine card_filter_even_of_pairs m (fun i ↦ (μ.parts.sort (· ≥ ·)).getD i 0 = v) fun t _ ↦ ?_
  have hpe := hpair_eq t; have hv1 : v % 2 = 1 := Nat.odd_iff.mp hv
  exact ⟨fun ha ↦ by rw [← hpe.2 (ha.symm ▸ hv1), ha],
    fun hb ↦ by rw [hpe.2 (by rw [hpe.1, hb]; exact hv1), hb]⟩

private lemma sum_range_specialC_mod_two {n : ℕ} {μ : n.Partition} (hμ : μ.IsSpecialTypeC) (k : ℕ) :
    (∑ i ∈ Finset.range k, (μ.parts.sort (· ≥ ·)).getD i 0) % 2 =
      if k % 2 = 0 then 0 else (μ.parts.sort (· ≥ ·)).getD (k - 1) 0 % 2 := by
  have hpair := ((isSpecialTypeC_iff_pairedParity μ).mp hμ).2.2
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Nat.add_sub_cancel]
    rcases Nat.mod_two_eq_zero_or_one k with hk0 | hk1
    · simp only [hk0, ↓reduceIte] at ih
      rw [ite_eq_right (by omega : ¬ (k + 1) % 2 = 0)]; omega
    · have hp : (μ.parts.sort (· ≥ ·)).getD (k - 1) 0 % 2 =
          (μ.parts.sort (· ≥ ·)).getD k 0 % 2 := by
        have := hpair ((k - 1) / 2)
        rwa [show 2 * ((k - 1) / 2) = k - 1 by omega, show k - 1 + 1 = k by omega] at this
      rw [ite_eq_left (by omega : (k + 1) % 2 = 0)]
      simp only [hk1, Nat.one_ne_zero, ↓reduceIte] at ih; omega

private lemma sum_range_specialB_mod_two {n : ℕ} {ν : n.Partition} (hν : ν.IsSpecialTypeB)
    {k : ℕ} (hk : 1 ≤ k) :
    (∑ i ∈ Finset.range k, (ν.parts.sort (· ≥ ·)).getD i 0) % 2 =
      if k % 2 = 1 then 1 else (1 + (ν.parts.sort (· ≥ ·)).getD (k - 1) 0) % 2 := by
  have h0 := isSpecialTypeB_odd_zero hν
  have hpair := ((isSpecialTypeB_iff_pairedParity ν).mp hν).2.2
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  induction m with
  | zero =>
    rw [show 0 + 1 = 1 by rfl, Finset.range_one, Finset.sum_singleton]
    simpa only [Nat.one_mod, ↓reduceIte] using h0
  | succ m ih =>
    rw [show m + 1 + 1 = (m + 1) + 1 by rfl, Finset.sum_range_succ, Nat.add_sub_cancel]
    rcases Nat.mod_two_eq_zero_or_one (m + 1) with hm0 | hm1
    · have hp : (ν.parts.sort (· ≥ ·)).getD m 0 % 2 =
          (ν.parts.sort (· ≥ ·)).getD (m + 1) 0 % 2 := by
        have := hpair ((m + 1) / 2) (by omega)
        rwa [show 2 * ((m + 1) / 2) - 1 = m by omega,
          show 2 * ((m + 1) / 2) = m + 1 by omega] at this
      rw [ite_eq_left (by omega : (m + 1 + 1) % 2 = 1)]
      rw [ite_eq_right (by omega : ¬ (m + 1) % 2 = 1), Nat.add_sub_cancel] at ih; omega
    · rw [ite_eq_right (by omega : ¬ (m + 1 + 1) % 2 = 1)]
      rw [ite_eq_left hm1] at ih; omega

private lemma springerDual_walk_false {n : ℕ} {μ : (2 * n).Partition} {ξ : (2 * n + 1).Partition}
    (hξ : ξ.IsEvenPartEvenMult)
    (hdom : ∀ k ≥ 1, ∑ j ∈ Finset.range k, (ξ.parts.sort (· ≥ ·)).getD j 0 ≤
      (∑ j ∈ Finset.range k, (μ.parts.sort (· ≥ ·)).getD j 0) + 1) :
    ∀ (m r : ℕ), (ξ.parts.sort (· ≥ ·)).length - r = m → 1 ≤ r →
      ∑ j ∈ Finset.range r, (ξ.parts.sort (· ≥ ·)).getD j 0 =
        (∑ j ∈ Finset.range r, (μ.parts.sort (· ≥ ·)).getD j 0) + 1 →
      (∑ j ∈ Finset.range r, (ξ.parts.sort (· ≥ ·)).getD j 0) % 2 ≠ r % 2 →
      ((μ.parts.sort (· ≥ ·)).getD (r - 1) 0 % 2 = 1 ∨
        (μ.parts.sort (· ≥ ·)).getD (r - 1) 0 ≠ (μ.parts.sort (· ≥ ·)).getD r 0) → False := by
  intro m; induction m with
  | zero =>
    intro r hm hr heqr hpar_r hcond
    have hxr : (ξ.parts.sort (· ≥ ·)).getD r 0 = 0 := getD_eq_zero_of_length_le (by omega)
    rcases Nat.eq_zero_or_pos ((ξ.parts.sort (· ≥ ·)).getD (r - 1) 0) with hxr1 | hxr1
    · have hsum_x : ∑ j ∈ Finset.range r, (ξ.parts.sort (· ≥ ·)).getD j 0 = 2 * n + 1 := by
        rw [← sum_take_eq_range_sum, List.take_of_length_le (by omega), ξ.sum_sort_parts]
      have hsum_d : ∑ j ∈ Finset.range r, (μ.parts.sort (· ≥ ·)).getD j 0 ≤ 2 * n := by
        rw [← sum_take_eq_range_sum]
        exact ((List.take_sublist r _).sum_le_sum fun _ _ ↦ Nat.zero_le _).trans_eq μ.sum_sort_parts
      have hr2 : 2 ≤ r := by
        by_contra h
        have hr1 : r = 1 := by omega
        subst hr1; rw [Finset.range_one, Finset.sum_singleton] at hsum_x
        rw [show 1 - 1 = 0 by rfl] at hxr1; omega
      have hle_rm1 := hdom (r - 1) (by omega)
      have hsx := Finset.sum_range_succ (fun j ↦ (ξ.parts.sort (· ≥ ·)).getD j 0) (r - 1)
      have hsd := Finset.sum_range_succ (fun j ↦ (μ.parts.sort (· ≥ ·)).getD j 0) (r - 1)
      rw [Nat.sub_add_cancel hr] at hsx hsd
      have hanti_d : (μ.parts.sort (· ≥ ·)).getD r 0 ≤ (μ.parts.sort (· ≥ ·)).getD (r - 1) 0 :=
        getD_sort_antitone μ (by omega)
      omega
    · have hmod := sum_take_mod_two_of_parity (p := 0)
        (fun v hv ↦ hξ v (Nat.even_iff.mpr hv)) (show (ξ.parts.sort (· ≥ ·)).getD r 0 <
          (ξ.parts.sort (· ≥ ·)).getD (r - 1) 0 by omega)
      rw [sum_take_eq_range_sum] at hmod; simp only [Nat.zero_mod, ↓reduceIte] at hmod
      exact hpar_r hmod
  | succ m ih =>
    intro r hm hr heqr hpar_r hcond
    have hanti_x : (ξ.parts.sort (· ≥ ·)).getD r 0 ≤ (ξ.parts.sort (· ≥ ·)).getD (r - 1) 0 :=
      getD_sort_antitone ξ (show r - 1 ≤ r by omega)
    rcases lt_or_eq_of_le hanti_x with hdrop | hsame
    · have hmod := sum_take_mod_two_of_parity (p := 0)
        (fun v hv ↦ hξ v (Nat.even_iff.mpr hv)) hdrop
      rw [sum_take_eq_range_sum] at hmod; simp only [Nat.zero_mod, ↓reduceIte] at hmod
      exact hpar_r hmod
    · have hle_r1 := hdom (r + 1) (by omega)
      rw [Finset.sum_range_succ, Finset.sum_range_succ] at hle_r1
      have hanti_d : (μ.parts.sort (· ≥ ·)).getD r 0 ≤ (μ.parts.sort (· ≥ ·)).getD (r - 1) 0 :=
        getD_sort_antitone μ (show r - 1 ≤ r by omega)
      have hdr1_le_x : (μ.parts.sort (· ≥ ·)).getD (r - 1) 0 ≤
          (ξ.parts.sort (· ≥ ·)).getD (r - 1) 0 := by
        rcases eq_or_lt_of_le hr with rfl | hr2
        · simp only [Finset.range_one, Finset.sum_singleton] at heqr
          rw [show 1 - 1 = 0 by rfl]; omega
        · have hle_rm1 := hdom (r - 1) (by omega)
          have hsx := Finset.sum_range_succ (fun j ↦ (ξ.parts.sort (· ≥ ·)).getD j 0) (r - 1)
          have hsd := Finset.sum_range_succ (fun j ↦ (μ.parts.sort (· ≥ ·)).getD j 0) (r - 1)
          rw [Nat.sub_add_cancel hr] at hsx hsd; omega
      refine ih (r + 1) (by omega) (by omega) ?_ ?_ (Or.inl (by rw [Nat.add_sub_cancel]; omega))
      · rw [Finset.sum_range_succ, Finset.sum_range_succ]; omega
      · rw [Finset.sum_range_succ]; omega

/-- **Closed-form formula for the Springer dual of a special type-$C$ partition**:
every 0-indexed sorted part of `μ.springerDual` is given by `springerDualFun`. -/
theorem springerDual_getD {n : ℕ} {μ : (2 * n).Partition} (hμ : μ.IsSpecialTypeC) (i : ℕ) :
    (μ.springerDual.parts.sort (· ≥ ·)).getD i 0 =
      springerDualFun (fun j ↦ (μ.parts.sort (· ≥ ·)).getD j 0) i := by
  let d : ℕ → ℕ := fun j ↦ (μ.parts.sort (· ≥ ·)).getD j 0
  let f : ℕ → ℕ := springerDualFun d
  have hanti_d : Antitone d := getD_sort_antitone μ
  have hpair_d := ((isSpecialTypeC_iff_pairedParity μ).mp hμ).2.2
  have hf_anti : Antitone f :=
    springerDualFun_antitone hanti_d hpair_d (isSpecialTypeC_odd_pair_eq hμ)
  have hlen_μ : (μ.parts.sort (· ≥ ·)).length ≤ 2 * n := by
    rw [Multiset.length_sort]; exact μ.card_parts_le
  have hf_zero : ∀ j ≥ 2 * n + 1, f j = 0 := fun j hj ↦ by
    have h1 : d j = 0 := getD_eq_zero_of_length_le (by omega)
    have h2 : d (j + 1) = 0 := getD_eq_zero_of_length_le (by omega)
    have h3 : d (j - 1) = 0 := getD_eq_zero_of_length_le (by omega)
    simp only [f, springerDualFun, h1, h2, h3]; split_ifs <;> omega
  have hf_sum : ∑ j ∈ Finset.range (2 * n + 1), f j = 2 * n + 1 := by
    rw [springerDualFun_sum_range hanti_d hpair_d (2 * n + 1)]
    have hsum_d : ∑ j ∈ Finset.range (2 * n + 1), d j = 2 * n := by
      rw [← sum_take_eq_range_sum, List.take_of_length_le (by omega), μ.sum_sort_parts]
    have hd_last : d (2 * n) = 0 := getD_eq_zero_of_length_le hlen_μ
    rw [hsum_d, show (2 * n + 1) - 1 = 2 * n by omega, hd_last]; simp
  let ν : (2 * n + 1).Partition := ofFnPart f hf_anti hf_sum
  have hν_getD : ∀ j, (ν.parts.sort (· ≥ ·)).getD j 0 = f j :=
    ofFnPart_getD f hf_anti hf_zero hf_sum
  have hμ_eq : μ.springerDual = ν := by
    rw [springerDual_def, bCollapse_eq_iff]
    refine ⟨(springerDualFun_isSpecialTypeB_aux ν hν_getD).2.1, ?_, ?_⟩
    · rw [dominates_iff]; intro k
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · simp
      · rw [addTopOne_sum_take μ hkpos, sum_take_eq_range_sum, sum_take_eq_range_sum,
          Finset.sum_congr rfl fun j _ ↦ hν_getD j]
        change ∑ j ∈ Finset.range k, f j ≤ (∑ j ∈ Finset.range k, d j) + 1
        rw [springerDualFun_sum_range hanti_d hpair_d k]; split_ifs <;> omega
    · intro ξ hξ hdom
      rw [dominates_iff] at hdom ⊢
      have hdom_sum : ∀ k ≥ 1, ∑ j ∈ Finset.range k, (ξ.parts.sort (· ≥ ·)).getD j 0 ≤
          (∑ j ∈ Finset.range k, d j) + 1 := fun k hk ↦ by
        have h := hdom k
        rwa [addTopOne_sum_take μ hk, sum_take_eq_range_sum, sum_take_eq_range_sum] at h
      intro k
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · simp
      · rw [sum_take_eq_range_sum, sum_take_eq_range_sum]
        have hsum_eq : ∑ j ∈ Finset.range k, (ν.parts.sort (· ≥ ·)).getD j 0 =
            ∑ j ∈ Finset.range k, f j := Finset.sum_congr rfl fun j _ ↦ hν_getD j
        rw [hsum_eq, springerDualFun_sum_range hanti_d hpair_d k,
          ite_eq_right (by omega : ¬ k = 0)]
        have hle := hdom_sum k hkpos; by_contra hlt
        have heq_k : ∑ j ∈ Finset.range k, (ξ.parts.sort (· ≥ ·)).getD j 0 =
            (∑ j ∈ Finset.range k, d j) + 1 := by split_ifs at hlt <;> omega
        have hE0 : (k % 2 = 1 → d (k - 1) % 2 = 1) ∧
            (k % 2 = 0 → d (k - 1) % 2 = 1 ∨ d (k - 1) ≠ d k) := by
          constructor <;> intro hk
          · rw [ite_eq_left hk] at hlt; split_ifs at hlt <;> omega
          · rw [ite_eq_right (by omega : ¬ k % 2 = 1)] at hlt
            by_contra hc; push Not at hc
            rw [ite_eq_left ⟨by omega, hc.2⟩] at hlt; omega
        have hpar_k : (∑ j ∈ Finset.range k, (ξ.parts.sort (· ≥ ·)).getD j 0) % 2 ≠ k % 2 := by
          rw [heq_k]; have hmod := sum_range_specialC_mod_two hμ k
          change (∑ i ∈ Finset.range k, d i) % 2 = if k % 2 = 0 then 0 else d (k - 1) % 2 at hmod
          rcases Nat.mod_two_eq_zero_or_one k with hk0 | hk1
          · rw [ite_eq_left hk0] at hmod; omega
          · rw [ite_eq_right (by omega : ¬ k % 2 = 0)] at hmod; have := hE0.1 hk1; omega
        refine springerDual_walk_false hξ hdom_sum ((ξ.parts.sort (· ≥ ·)).length - k) k rfl hkpos
          heq_k hpar_k ?_
        rcases Nat.mod_two_eq_zero_or_one k with hk0 | hk1
        · exact hE0.2 hk0
        · exact Or.inl (hE0.1 hk1)
  rw [hμ_eq]; exact hν_getD i

private lemma springerDualInv_walk_false {n : ℕ} {ν : (2 * n + 1).Partition}
    {ξ : (2 * n).Partition} (hξ : ξ.IsOddPartEvenMult)
    (hdom_lt : ∀ k < (ν.parts.sort (· ≥ ·)).length,
      ∑ j ∈ Finset.range k, (ξ.parts.sort (· ≥ ·)).getD j 0 ≤
        ∑ j ∈ Finset.range k, (ν.parts.sort (· ≥ ·)).getD j 0)
    (hsum_L : ∑ j ∈ Finset.range (ν.parts.sort (· ≥ ·)).length,
      (ξ.parts.sort (· ≥ ·)).getD j 0 ≤ 2 * n) :
    ∀ (m r : ℕ), (ν.parts.sort (· ≥ ·)).length - r = m → 1 ≤ r →
      r < (ν.parts.sort (· ≥ ·)).length →
      ∑ j ∈ Finset.range r, (ξ.parts.sort (· ≥ ·)).getD j 0 =
        ∑ j ∈ Finset.range r, (ν.parts.sort (· ≥ ·)).getD j 0 →
      (∑ j ∈ Finset.range r, (ν.parts.sort (· ≥ ·)).getD j 0) % 2 = 1 →
      ((ν.parts.sort (· ≥ ·)).getD (r - 1) 0 % 2 = 0 ∨
        (ν.parts.sort (· ≥ ·)).getD (r - 1) 0 ≠ (ν.parts.sort (· ≥ ·)).getD r 0) → False := by
  intro m; induction m with
  | zero => intro r hm _ hrL _ _ _; omega
  | succ m ih =>
    intro r hm hr hrL heqr hpar_r hcond
    have hanti_x : (ξ.parts.sort (· ≥ ·)).getD r 0 ≤ (ξ.parts.sort (· ≥ ·)).getD (r - 1) 0 :=
      getD_sort_antitone ξ (show r - 1 ≤ r by omega)
    rcases lt_or_eq_of_le hanti_x with hdrop | hsame
    · have hmod := sum_take_mod_two_of_parity (p := 1)
        (fun v hv ↦ hξ v (Nat.odd_iff.mpr hv)) hdrop
      rw [sum_take_eq_range_sum, heqr] at hmod
      simp only [Nat.one_mod, Nat.one_ne_zero, ↓reduceIte] at hmod; omega
    · have hanti_e : (ν.parts.sort (· ≥ ·)).getD r 0 ≤ (ν.parts.sort (· ≥ ·)).getD (r - 1) 0 :=
        getD_sort_antitone ν (show r - 1 ≤ r by omega)
      have her1_le_x : (ν.parts.sort (· ≥ ·)).getD (r - 1) 0 ≤
          (ξ.parts.sort (· ≥ ·)).getD (r - 1) 0 := by
        have hle_rm1 := hdom_lt (r - 1) (by omega)
        have hsx := Finset.sum_range_succ (fun j ↦ (ξ.parts.sort (· ≥ ·)).getD j 0) (r - 1)
        have hse := Finset.sum_range_succ (fun j ↦ (ν.parts.sort (· ≥ ·)).getD j 0) (r - 1)
        rw [Nat.sub_add_cancel hr] at hsx hse; omega
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hrL) with hr1L | hr1_lt
      · have hsum_eL : ∑ j ∈ Finset.range (ν.parts.sort (· ≥ ·)).length,
            (ν.parts.sort (· ≥ ·)).getD j 0 = 2 * n + 1 := by
          rw [← sum_take_eq_range_sum, List.take_length, ν.sum_sort_parts]
        have hsx := Finset.sum_range_succ (fun j ↦ (ξ.parts.sort (· ≥ ·)).getD j 0) r
        have hse := Finset.sum_range_succ (fun j ↦ (ν.parts.sort (· ≥ ·)).getD j 0) r
        have hreq : r + 1 = (ν.parts.sort (· ≥ ·)).length := hr1L
        rw [hreq] at hsx hse; omega
      · have hle_r1 := hdom_lt (r + 1) hr1_lt
        rw [Finset.sum_range_succ, Finset.sum_range_succ] at hle_r1
        refine ih (r + 1) (by omega) (by omega) hr1_lt ?_ ?_
          (Or.inl (by rw [Nat.add_sub_cancel]; omega))
        · rw [Finset.sum_range_succ, Finset.sum_range_succ]; omega
        · rw [Finset.sum_range_succ]; omega

/-- **Closed-form formula for the inverse Springer dual of a special type-$B$ partition**:
every 0-indexed sorted part of `ν.springerDualInv` is given by `springerDualInvFun`. -/
theorem springerDualInv_getD {n : ℕ} {ν : (2 * n + 1).Partition} (hν : ν.IsSpecialTypeB) (i : ℕ) :
    (ν.springerDualInv.parts.sort (· ≥ ·)).getD i 0 =
      springerDualInvFun (fun j ↦ (ν.parts.sort (· ≥ ·)).getD j 0) i := by
  let e : ℕ → ℕ := fun j ↦ (ν.parts.sort (· ≥ ·)).getD j 0
  let g : ℕ → ℕ := springerDualInvFun e
  have hanti_e : Antitone e := getD_sort_antitone ν
  have h0_odd : e 0 % 2 = 1 := isSpecialTypeB_odd_zero hν
  have hpair_e := ((isSpecialTypeB_iff_pairedParity ν).mp hν).2.2
  have hg_anti : Antitone g :=
    springerDualInvFun_antitone hanti_e hpair_e (isSpecialTypeB_even_pair_eq hν)
  have hlen_ν : (ν.parts.sort (· ≥ ·)).length ≤ 2 * n + 1 := by
    rw [Multiset.length_sort]; exact ν.card_parts_le
  have hlen_odd : (ν.parts.sort (· ≥ ·)).length % 2 = 1 := isSpecialTypeB_length_odd hν
  have hg_zero : ∀ j ≥ 2 * n + 1, g j = 0 := fun j hj ↦ by
    have h1 : e j = 0 := getD_eq_zero_of_length_le (by omega)
    simp only [g, springerDualInvFun, h1]; split_ifs <;> omega
  have hg_sum : ∑ j ∈ Finset.range (2 * n + 1), g j = 2 * n := by
    have hs := springerDualInvFun_sum_range hanti_e h0_odd hpair_e (2 * n + 1)
    have hsum_e : ∑ j ∈ Finset.range (2 * n + 1), e j = 2 * n + 1 := by
      rw [← sum_take_eq_range_sum, List.take_of_length_le hlen_ν, ν.sum_sort_parts]
    have he_2n1 : e (2 * n + 1) = 0 := getD_eq_zero_of_length_le hlen_ν
    have he_2n : e (2 * n) % 2 = 0 ∨ e (2 * n) ≠ e (2 * n + 1) := by
      rw [he_2n1]; rcases Nat.eq_zero_or_pos (e (2 * n)) with h0 | hp <;> [left; right] <;> omega
    rw [hsum_e, show 2 * n + 1 - 1 = 2 * n by omega,
      ite_eq_right (by omega : ¬ 2 * n + 1 = 0),
      ite_eq_right (by omega : ¬ (2 * n + 1) % 2 = 0), ite_eq_left he_2n] at hs
    exact Nat.add_right_cancel hs
  let μ : (2 * n).Partition := ofFnPart g hg_anti hg_sum
  have hμ_getD : ∀ j, (μ.parts.sort (· ≥ ·)).getD j 0 = g j :=
    ofFnPart_getD g hg_anti hg_zero hg_sum
  have hν_eq : ν.springerDualInv = μ := by
    rw [springerDualInv_def, cCollapse_eq_iff]
    refine ⟨(springerDualInvFun_isSpecialTypeC_aux μ hμ_getD).2.1, ?_, ?_⟩
    · rw [dominates_iff]; intro k
      rw [subBottomOne_sum_take, sum_take_eq_range_sum]
      have hsum_eq : ∑ j ∈ Finset.range k, (μ.parts.sort (· ≥ ·)).getD j 0 =
          ∑ j ∈ Finset.range k, g j := Finset.sum_congr rfl fun j _ ↦ hμ_getD j
      rw [hsum_eq]
      by_cases hk : k < (ν.parts.sort (· ≥ ·)).length
      · rw [ite_eq_left hk, sum_take_eq_range_sum]
        exact Nat.le_of_add_right_le (springerDualInvFun_sum_range hanti_e h0_odd hpair_e k).le
      · rw [ite_eq_right hk, ← hsum_eq, ← sum_take_eq_range_sum]
        exact ((List.take_sublist k _).sum_le_sum fun _ _ ↦ Nat.zero_le _).trans_eq μ.sum_sort_parts
    · intro ξ hξ hdom
      rw [dominates_iff] at hdom ⊢
      let L := (ν.parts.sort (· ≥ ·)).length
      have hdom_lt : ∀ k < L, ∑ j ∈ Finset.range k, (ξ.parts.sort (· ≥ ·)).getD j 0 ≤
          ∑ j ∈ Finset.range k, e j := fun k hk ↦ by
        have h := hdom k
        rwa [subBottomOne_sum_take, ite_eq_left hk, sum_take_eq_range_sum,
          sum_take_eq_range_sum] at h
      have hsum_L : ∑ j ∈ Finset.range L, (ξ.parts.sort (· ≥ ·)).getD j 0 ≤ 2 * n := by
        have h := hdom L; rwa [subBottomOne_sum_take, ite_eq_right (lt_irrefl L),
          sum_take_eq_range_sum] at h
      intro k
      rw [sum_take_eq_range_sum, sum_take_eq_range_sum]
      have hsum_eq : ∑ j ∈ Finset.range k, (μ.parts.sort (· ≥ ·)).getD j 0 =
          ∑ j ∈ Finset.range k, g j := Finset.sum_congr rfl fun j _ ↦ hμ_getD j
      rw [hsum_eq]
      have hs : (∑ j ∈ Finset.range k, g j) +
          (if k = 0 then 0
           else if k % 2 = 0 then (if e (k - 1) % 2 = 0 then 1 else 0)
           else if e (k - 1) % 2 = 0 ∨ e (k - 1) ≠ e k then 1 else 0) =
          ∑ j ∈ Finset.range k, e j :=
        springerDualInvFun_sum_range hanti_e h0_odd hpair_e k
      by_cases hkL : k < L
      · have hle := hdom_lt k hkL
        rcases Nat.eq_zero_or_pos k with rfl | hkpos
        · simp
        · by_contra hlt
          rw [ite_eq_right (by omega : ¬ k = 0)] at hs
          have hdelta : (if k % 2 = 0 then (if e (k - 1) % 2 = 0 then 1 else 0)
              else if e (k - 1) % 2 = 0 ∨ e (k - 1) ≠ e k then 1 else 0) = 1 := by
            split_ifs at hs hlt ⊢ <;> omega
          have heq_k : ∑ j ∈ Finset.range k, (ξ.parts.sort (· ≥ ·)).getD j 0 =
              ∑ j ∈ Finset.range k, e j := by omega
          have hE0 : e (k - 1) % 2 = 0 ∨ e (k - 1) ≠ e k := by split_ifs at hdelta <;> tauto
          have hpar_k : (∑ j ∈ Finset.range k, e j) % 2 = 1 := by
            have hmod := sum_range_specialB_mod_two hν hkpos
            change (∑ j ∈ Finset.range k, e j) % 2 =
              if k % 2 = 1 then 1 else (1 + e (k - 1)) % 2 at hmod
            rw [hmod]
            rcases Nat.mod_two_eq_zero_or_one k with hk0 | hk1
            · rw [ite_eq_right (by omega : ¬ k % 2 = 1)]; rw [ite_eq_left hk0] at hdelta
              split_ifs at hdelta; omega
            · rw [ite_eq_left hk1]
          exact springerDualInv_walk_false hξ hdom_lt hsum_L (L - k) k rfl hkpos hkL heq_k hpar_k
            hE0
      · have hsum_e : ∑ j ∈ Finset.range k, e j = 2 * n + 1 := by
          rw [← sum_take_eq_range_sum, List.take_of_length_le (not_lt.mp hkL), ν.sum_sort_parts]
        have hsum_x : ∑ j ∈ Finset.range k, (ξ.parts.sort (· ≥ ·)).getD j 0 ≤ 2 * n := by
          rw [← sum_take_eq_range_sum]
          exact ((List.take_sublist k _).sum_le_sum fun _ _ ↦ Nat.zero_le _).trans_eq
            ξ.sum_sort_parts
        have hdelta : (if k = 0 then 0
            else if k % 2 = 0 then (if e (k - 1) % 2 = 0 then 1 else 0)
            else if e (k - 1) % 2 = 0 ∨ e (k - 1) ≠ e k then 1 else 0) = 1 := by
          have hk_ge : L ≤ k := not_lt.mp hkL
          rw [ite_eq_right (by omega : ¬ k = 0)]
          rcases eq_or_lt_of_le hk_ge with rfl | hgt
          · rw [ite_eq_right (by omega : ¬ L % 2 = 0)]
            have hlast_pos : 0 < e (L - 1) := by
              rw [show e (L - 1) = (ν.parts.sort (· ≥ ·))[L - 1]'(by omega) from
                getD_eq_getElem (by omega)]
              exact sorted_parts_pos ν (List.getElem_mem (by omega))
            have hlast0 : e L = 0 := getD_eq_zero_of_length_le le_rfl
            rw [ite_eq_left (Or.inr (by omega))]
          · have h0 : e (k - 1) = 0 := getD_eq_zero_of_length_le (by omega)
            by_cases hke : k % 2 = 0
            · rw [ite_eq_left hke, ite_eq_left (by omega)]
            · rw [ite_eq_right hke, ite_eq_left (Or.inl (by omega))]
        rw [hdelta, hsum_e] at hs; omega
  rw [hν_eq]; exact hμ_getD i

/-- The Springer dual of a special type-$C$ partition is special of type $B$. -/
theorem springerDual_isSpecialTypeB {n : ℕ} {μ : (2 * n).Partition} (hμ : μ.IsSpecialTypeC) :
    μ.springerDual.IsSpecialTypeB :=
  springerDualFun_isSpecialTypeB_aux μ.springerDual (springerDual_getD hμ)

/-- The inverse Springer dual of a special type-$B$ partition is special of type $C$. -/
theorem springerDualInv_isSpecialTypeC {n : ℕ} {ν : (2 * n + 1).Partition} (hν : ν.IsSpecialTypeB) :
    ν.springerDualInv.IsSpecialTypeC :=
  springerDualInvFun_isSpecialTypeC_aux ν.springerDualInv (springerDualInv_getD hν)

private lemma springerDualInvFun_springerDualFun {d : ℕ → ℕ} (hanti : Antitone d)
    (hpair : ∀ j, d (2 * j) % 2 = d (2 * j + 1) % 2)
    (hodd : ∀ j, d (2 * j) % 2 = 1 → d (2 * j) = d (2 * j + 1)) (i : ℕ) :
    springerDualInvFun (springerDualFun d) i = d i := by
  rcases Nat.mod_two_eq_zero_or_one i with hi0 | hi1
  · have hp : d i % 2 = d (i + 1) % 2 := by
      have := hpair (i / 2); rwa [show 2 * (i / 2) = i by omega] at this
    have ho : d i % 2 = 1 → d i = d (i + 1) := by
      have := hodd (i / 2); rwa [show 2 * (i / 2) = i by omega] at this
    have := hanti (show i ≤ i + 1 by omega); have := hanti (show i + 1 ≤ i + 2 by omega)
    rw [springerDualInvFun_even _ hi0, springerDualFun_odd d (i := i + 1) (by omega)]
    rcases Nat.eq_zero_or_pos i with rfl | hipos
    · rw [springerDualFun_zero]; split_ifs <;> omega
    · have := hanti (Nat.sub_le i 1)
      rw [springerDualFun_even_pos d (by omega) hi0]; split_ifs <;> omega
  · have hp : d (i - 1) % 2 = d i % 2 := by
      have := hpair ((i - 1) / 2)
      rwa [show 2 * ((i - 1) / 2) = i - 1 by omega, show i - 1 + 1 = i by omega] at this
    have ho : d (i - 1) % 2 = 1 → d (i - 1) = d i := by
      have := hodd ((i - 1) / 2)
      rwa [show 2 * ((i - 1) / 2) = i - 1 by omega, show i - 1 + 1 = i by omega] at this
    have hle0 := hanti (Nat.sub_le i 1); have := hanti (show i ≤ i + 1 by omega)
    rw [springerDualInvFun_odd _ hi1, springerDualFun_odd d (i := i) hi1]
    rcases eq_or_lt_of_le (show 1 ≤ i by omega) with rfl | hi2
    · rw [show 1 - 1 = 0 by rfl] at hp ho hle0 ⊢; rw [springerDualFun_zero]; split_ifs <;> omega
    · have := hanti (Nat.sub_le (i - 1) 1)
      rw [springerDualFun_even_pos d (i := i - 1) (by omega) (by omega)]; split_ifs <;> omega

private lemma springerDualFun_springerDualInvFun {e : ℕ → ℕ} (hanti : Antitone e)
    (h0_odd : e 0 % 2 = 1)
    (hpair : ∀ j, 1 ≤ j → e (2 * j - 1) % 2 = e (2 * j) % 2)
    (hev : ∀ j, 1 ≤ j → e (2 * j - 1) % 2 = 0 → e (2 * j - 1) = e (2 * j)) (i : ℕ) :
    springerDualFun (springerDualInvFun e) i = e i := by
  rcases Nat.eq_zero_or_pos i with rfl | hipos
  · have := hanti (show 0 ≤ 1 by omega)
    rw [springerDualFun_zero, springerDualInvFun_even e (by simp)]; split_ifs <;> omega
  · rcases Nat.mod_two_eq_zero_or_one i with hi0 | hi1
    · have hp : e (i - 1) % 2 = e i % 2 := by
        have := hpair (i / 2) (by omega)
        rwa [show 2 * (i / 2) - 1 = i - 1 by omega, show 2 * (i / 2) = i by omega] at this
      have he : e (i - 1) % 2 = 0 → e (i - 1) = e i := by
        have := hev (i / 2) (by omega)
        rwa [show 2 * (i / 2) - 1 = i - 1 by omega, show 2 * (i / 2) = i by omega] at this
      have := hanti (Nat.sub_le i 1); have := hanti (show i ≤ i + 1 by omega)
      have := hanti (Nat.sub_le (i - 1) 1)
      rw [springerDualFun_even_pos _ (by omega) hi0, springerDualInvFun_even e (i := i) hi0,
        springerDualInvFun_odd e (i := i - 1) (by omega)]; split_ifs <;> omega
    · have hp : e i % 2 = e (i + 1) % 2 := by
        have := hpair ((i + 1) / 2) (by omega)
        rwa [show 2 * ((i + 1) / 2) - 1 = i by omega,
          show 2 * ((i + 1) / 2) = i + 1 by omega] at this
      have he : e i % 2 = 0 → e i = e (i + 1) := by
        have := hev ((i + 1) / 2) (by omega)
        rwa [show 2 * ((i + 1) / 2) - 1 = i by omega,
          show 2 * ((i + 1) / 2) = i + 1 by omega] at this
      have := hanti (Nat.sub_le i 1); have := hanti (show i ≤ i + 1 by omega)
      have := hanti (show i + 1 ≤ i + 2 by omega)
      rw [springerDualFun_odd _ hi1, springerDualInvFun_odd e (i := i) hi1,
        springerDualInvFun_even e (i := i + 1) (by omega)]; split_ifs <;> omega

/-- Left inverse identity: `S⁻¹ (S μ) = μ` for every special type-$C$ partition `μ`. -/
theorem springerDual_leftInverse {n : ℕ} {μ : (2 * n).Partition} (hμ : μ.IsSpecialTypeC) :
    μ.springerDual.springerDualInv = μ := by
  apply partition_ext_getD; intro i
  rw [springerDualInv_getD (springerDual_isSpecialTypeB hμ),
    show (fun j ↦ (μ.springerDual.parts.sort (· ≥ ·)).getD j 0) =
      springerDualFun (fun j ↦ (μ.parts.sort (· ≥ ·)).getD j 0) from funext (springerDual_getD hμ)]
  exact springerDualInvFun_springerDualFun (getD_sort_antitone μ)
    ((isSpecialTypeC_iff_pairedParity μ).mp hμ).2.2 (isSpecialTypeC_odd_pair_eq hμ) i

/-- Right inverse identity: `S (S⁻¹ ν) = ν` for every special type-$B$ partition `ν`. -/
theorem springerDual_rightInverse {n : ℕ} {ν : (2 * n + 1).Partition} (hν : ν.IsSpecialTypeB) :
    ν.springerDualInv.springerDual = ν := by
  apply partition_ext_getD; intro i
  rw [springerDual_getD (springerDualInv_isSpecialTypeC hν),
    show (fun j ↦ (ν.springerDualInv.parts.sort (· ≥ ·)).getD j 0) =
      springerDualInvFun (fun j ↦ (ν.parts.sort (· ≥ ·)).getD j 0) from
      funext (springerDualInv_getD hν)]
  exact springerDualFun_springerDualInvFun (getD_sort_antitone ν) (isSpecialTypeB_odd_zero hν)
    ((isSpecialTypeB_iff_pairedParity ν).mp hν).2.2 (isSpecialTypeB_even_pair_eq hν) i

/-- **Springer duality bijection** between special nilpotent orbit partitions of type $C_n$
($\mathcal{P}_{-1}^{\mathrm{sp}}(2n)$) and type $B_n$ ($\mathcal{P}_1^{\mathrm{sp}}(2n+1)$). -/
@[expose] noncomputable def springerDualEquiv (n : ℕ) :
    {μ : (2 * n).Partition // μ.IsSpecialTypeC} ≃
      {ν : (2 * n + 1).Partition // ν.IsSpecialTypeB} where
  toFun μ := ⟨μ.val.springerDual, springerDual_isSpecialTypeB μ.property⟩
  invFun ν := ⟨ν.val.springerDualInv, springerDualInv_isSpecialTypeC ν.property⟩
  left_inv μ := Subtype.ext (springerDual_leftInverse μ.property)
  right_inv ν := Subtype.ext (springerDual_rightInverse ν.property)

@[simp]
theorem springerDualEquiv_apply {n : ℕ} (μ : {μ : (2 * n).Partition // μ.IsSpecialTypeC}) :
    (springerDualEquiv n μ).val = μ.val.springerDual := rfl

@[simp]
theorem springerDualEquiv_symm_apply {n : ℕ} (ν : {ν : (2 * n + 1).Partition // ν.IsSpecialTypeB}) :
    ((springerDualEquiv n).symm ν).val = ν.val.springerDualInv := rfl

end Nat.Partition
