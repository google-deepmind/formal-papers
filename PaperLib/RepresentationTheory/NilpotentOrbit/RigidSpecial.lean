/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.NilpotentOrbit.SpringerDuality
public import PaperLib.RepresentationTheory.NilpotentOrbit.SommersQuotient

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Rigid-Special Partitions and Springer Duality Invariance of Lusztig's Canonical Quotient

This module establishes:
1. The odd-prefix $B$-collapse shift lemma (`bCollapse_addTopOne_eq_of_odd_prefix`).
2. Springer duality invariance of Lusztig's canonical quotient rank
   (`lusztigQuotientRankB_springerDual`, `lusztigQuotientRankC_springerDualInv`).
3. Collingwood–McGovern rigid and rigid-special partitions (`IsRigidTypeB`, `IsRigidTypeC`,
   `IsRigidSpecialTypeB`, `IsRigidSpecialTypeC`), their block-multiplicity characterizations
   (`isRigidSpecialTypeC_iff`, `isRigidSpecialTypeB_iff`), Springer duality preservation
   (`springerDualRigidSpecialEquiv`), and the coincidence $\pi_1 = A = \overline{A}$ on
   rigid-special orbits.

## Main declarations

- **Odd-prefix shift trick (`lem:nilp-odd-prefix-trick`)**:
  `Nat.Partition.addAtIdx`, `Nat.Partition.addAtIdx_sort`,
  `Nat.Partition.bCollapse_addTopOne_eq_of_odd_prefix`.
- **Springer duality invariance of Lusztig's canonical quotient
  (`thm:nilp-springer-canonical-quotient`)**:
  `Nat.Partition.lusztigQuotientRankB_springerDual`,
  `Nat.Partition.lusztigQuotientRankC_springerDualInv`.
- **Rigid and rigid-special partitions (`def:nilp-rigid`, `prop:nilp-rigid-special-duality`,
  `prop:nilp-rigid-special-quotient`)**:
  `Nat.Partition.IsRigidTypeB`, `Nat.Partition.IsRigidTypeC`,
  `Nat.Partition.IsRigidSpecialTypeB`, `Nat.Partition.IsRigidSpecialTypeC`,
  `Nat.Partition.isRigidSpecialTypeC_iff`, `Nat.Partition.isRigidSpecialTypeB_iff`,
  `Nat.Partition.springerDual_isRigidSpecialTypeB`,
  `Nat.Partition.springerDualInv_isRigidSpecialTypeC`,
  `Nat.Partition.springerDualRigidSpecialEquiv`,
  `Nat.Partition.lusztigQuotientRankC_of_isRigidSpecialTypeC`,
  `Nat.Partition.lusztigQuotientRankB_of_isRigidSpecialTypeB`,
  `Nat.Partition.adjointComponentRankC_of_isRigidSpecialTypeC`,
  `Nat.Partition.not_isRatherOdd_of_isRigidSpecialTypeB_of_pos`.
-/

public section

namespace Nat.Partition

/-! ### Internal helpers -/

private lemma getD_sort_anti {n : ℕ} (μ : n.Partition) :
    Antitone (fun i : ℕ ↦ (μ.parts.sort (· ≥ ·)).getD i 0) := by
  intro i j hij; dsimp only
  rw [← YoungDiagram.rowLen_ofPartition, ← YoungDiagram.rowLen_ofPartition]
  exact (YoungDiagram.ofPartition μ).rowLen_anti i j hij

private lemma getD_eq_zero_of_le {l : List ℕ} {i : ℕ} (hi : l.length ≤ i) :
    l.getD i 0 = 0 := by
  simp [List.getD, List.getElem?_eq_none hi]

private lemma getD_eq_getElem' {l : List ℕ} {i : ℕ} (hi : i < l.length) :
    l.getD i 0 = l[i] := by
  simp [List.getD, hi]

private lemma count_sort_parts' {n : ℕ} (μ : n.Partition) (k : ℕ) :
    (μ.parts.sort (· ≥ ·)).count k = μ.parts.count k := by
  rw [← Multiset.coe_count, Multiset.sort_eq]

private lemma mem_sort_parts' {n : ℕ} (μ : n.Partition) (k : ℕ) :
    k ∈ μ.parts.sort (· ≥ ·) ↔ k ∈ μ.parts :=
  Multiset.mem_sort (· ≥ ·)

private lemma le_head_of_mem_parts {n : ℕ} (μ : n.Partition) {a : ℕ} (ha : a ∈ μ.parts) :
    a ≤ (μ.parts.sort (· ≥ ·)).getD 0 0 := by
  obtain ⟨i, hi, heq⟩ := List.getElem_of_mem ((mem_sort_parts' μ a).mpr ha)
  have h1 := getD_sort_anti μ (Nat.zero_le i)
  dsimp only at h1; rwa [getD_eq_getElem' hi, heq] at h1

private lemma sum_take_range (l : List ℕ) (k : ℕ) :
    (l.take k).sum = ∑ i ∈ Finset.range k, l.getD i 0 := by
  induction k generalizing l with
  | zero => simp
  | succ k ih =>
    cases l with
    | nil => simp
    | cons a t =>
      rw [List.take_succ_cons, List.sum_cons, ih, Finset.sum_range_succ']
      simp [add_comm]

private lemma sum_sort_eq {n : ℕ} (μ : n.Partition) :
    (μ.parts.sort (· ≥ ·)).sum = n := by
  rw [← Multiset.sum_coe, Multiset.sort_eq, μ.parts_sum]

private lemma addTopOne_sum_take_pos {n : ℕ} (μ : n.Partition) {m : ℕ} (hm : 0 < m) :
    ((μ.addTopOne.parts.sort (· ≥ ·)).take m).sum = ((μ.parts.sort (· ≥ ·)).take m).sum + 1 := by
  rw [addTopOne_sort]
  rcases m with _ | m'
  · omega
  · cases μ.parts.sort (· ≥ ·) with
    | nil => simp [addTopOneList_nil]
    | cons a t => simp [addTopOneList_cons]; omega

private lemma list_card_filter_getD_eq_count (l : List ℕ) (v : ℕ) :
    ((Finset.range l.length).filter fun i ↦ l.getD i 0 = v).card = l.count v := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.length_cons, List.count_cons, Finset.range_add_one', Finset.filter_insert]
    have hshift :
        ((Finset.range t.length).map ⟨Nat.succ, Nat.succ_injective⟩).filter
          (fun i ↦ (a :: t).getD i 0 = v) =
        ((Finset.range t.length).filter (fun i ↦ t.getD i 0 = v)).map
          ⟨Nat.succ, Nat.succ_injective⟩ := by
      ext x; simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_range,
        Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨⟨y, hy, rfl⟩, hx⟩; exact ⟨y, ⟨hy, by simpa using hx⟩, rfl⟩
      · rintro ⟨y, ⟨hy, hx⟩, rfl⟩; exact ⟨⟨y, hy, rfl⟩, by simpa using hx⟩
    rw [hshift, List.getD_cons_zero]
    by_cases hav : a = v
    · rw [ite_eq_left hav, beq_iff_eq.mpr hav, Finset.card_insert_of_notMem (by simp),
        Finset.card_map, ih]; simp
    · rw [ite_eq_right hav, beq_eq_false_iff_ne.mpr hav, Finset.card_map, ih]; simp

private lemma count_eq_card_filter_getD {n : ℕ} (μ : n.Partition) {v : ℕ} (hv : 0 < v)
    {M : ℕ} (hM : (μ.parts.sort (· ≥ ·)).length ≤ M) :
    ((Finset.range M).filter fun i ↦ (μ.parts.sort (· ≥ ·)).getD i 0 = v).card =
      μ.parts.count v := by
  rw [← count_sort_parts']
  have hsub : (Finset.range M).filter (fun i ↦ (μ.parts.sort (· ≥ ·)).getD i 0 = v) =
      (Finset.range (μ.parts.sort (· ≥ ·)).length).filter
        (fun i ↦ (μ.parts.sort (· ≥ ·)).getD i 0 = v) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_range]
    refine ⟨fun ⟨_, hi⟩ ↦ ⟨?_, hi⟩, fun ⟨hi, hv'⟩ ↦ ⟨lt_of_lt_of_le hi hM, hv'⟩⟩
    by_contra hge
    rw [getD_eq_zero_of_le (not_lt.mp hge)] at hi; omega
  rw [hsub]
  exact list_card_filter_getD_eq_count _ v

private lemma mem_parts_of_getD_pos {n : ℕ} (μ : n.Partition) {i : ℕ}
    (hpos : 0 < (μ.parts.sort (· ≥ ·)).getD i 0) :
    (μ.parts.sort (· ≥ ·)).getD i 0 ∈ μ.parts := by
  have hi : i < (μ.parts.sort (· ≥ ·)).length := by
    by_contra hge; rw [getD_eq_zero_of_le (not_lt.mp hge)] at hpos; omega
  rw [getD_eq_getElem' hi]
  exact (mem_sort_parts' μ _).mp (List.getElem_mem hi)

private lemma list_sum_set_add_one (l : List ℕ) {k : ℕ} (hk : k < l.length) :
    (l.set k (l.getD k 0 + 1)).sum = l.sum + 1 := by
  induction l generalizing k with
  | nil => simp at hk
  | cons a t ih =>
    cases k with
    | zero => simp; omega
    | succ k =>
      simp only [List.set_cons_succ, List.sum_cons, List.getD_cons_succ]
      rw [ih (by simp at hk; omega)]; omega

private lemma sum_range_mod_two_eq_card_odd (f : ℕ → ℕ) (k : ℕ) :
    (∑ i ∈ Finset.range k, f i) % 2 = ((Finset.range k).filter fun i ↦ f i % 2 = 1).card % 2 := by
  induction k with
  | zero => simp
  | succ t iht =>
    rw [Finset.sum_range_succ, Finset.range_add_one, Finset.filter_insert]
    by_cases h1 : f t % 2 = 1
    · rw [ite_eq_left h1, Finset.card_insert_of_notMem (by simp)]; omega
    · rw [ite_eq_right h1]; omega

private lemma sum_range_mod_two_of_all_odd (f : ℕ → ℕ) (k : ℕ) (hodd : ∀ i < k, f i % 2 = 1) :
    (∑ i ∈ Finset.range k, f i) % 2 = k % 2 := by
  induction k with
  | zero => simp
  | succ t iht =>
    rw [Finset.sum_range_succ]
    have h1 := iht (fun i hi ↦ hodd i (Nat.lt_succ_of_lt hi))
    have h2 := hodd t (Nat.lt_succ_self t)
    omega

private lemma card_filter_even_of_pairs' (m : ℕ) (P : ℕ → Prop) [DecidablePred P]
    (hpair : ∀ t < m, P (2 * t) ↔ P (2 * t + 1)) :
    Even ((Finset.range (2 * m)).filter P).card := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hprev := ih fun t ht ↦ hpair t (Nat.lt_succ_of_lt ht)
    have hstep : (Finset.range (2 * (m + 1))).filter P =
        (Finset.range (2 * m)).filter P ∪ if P (2 * m) then {2 * m, 2 * m + 1} else ∅ := by
      ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union]
      by_cases hp : P (2 * m)
      · have hp1 : P (2 * m + 1) := (hpair m (Nat.lt_succ_self m)).mp hp
        rw [ite_eq_left hp]; simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hi, hpi⟩
          by_cases hlt : i < 2 * m
          · exact Or.inl ⟨hlt, hpi⟩
          · exact Or.inr (by omega)
        · rintro (⟨hlt, hpi⟩ | rfl | rfl)
          · exact ⟨by omega, hpi⟩
          · exact ⟨by omega, hp⟩
          · exact ⟨by omega, hp1⟩
      · have hp1 : ¬ P (2 * m + 1) := fun h ↦ hp ((hpair m (Nat.lt_succ_self m)).mpr h)
        rw [ite_eq_right hp]; simp only [Finset.notMem_empty, or_false]
        constructor
        · rintro ⟨hi, hpi⟩
          refine ⟨?_, hpi⟩
          by_contra hge
          rcases (show i = 2 * m ∨ i = 2 * m + 1 by omega) with rfl | rfl
          · exact hp hpi
          · exact hp1 hpi
        · rintro ⟨hlt, hpi⟩; exact ⟨by omega, hpi⟩
    rw [hstep]
    by_cases hp : P (2 * m)
    · rw [ite_eq_left hp, Finset.card_union_of_disjoint, Finset.card_pair (by omega)]
      · exact hprev.add ⟨1, rfl⟩
      · rw [Finset.disjoint_left]; intro x hx1 hx2
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert,
          Finset.mem_singleton] at hx1 hx2; omega
    · rw [ite_eq_right hp, Finset.union_empty]; exact hprev

/-! ### 1. Odd-prefix $B$-collapse shift lemma (`lem:nilp-odd-prefix-trick`) -/

/-- Increment the `k`-th entry (0-indexed) of a partition `μ` by `1` (appending `1` if
`k ≥ length`). -/
@[expose] def addAtIdx {n : ℕ} (μ : n.Partition) (k : ℕ) : (n + 1).Partition :=
  let l := μ.parts.sort (· ≥ ·)
  ofList (if k < l.length then l.set k (l.getD k 0 + 1) else l ++ [1])
    (by
      split_ifs with hk
      · rw [list_sum_set_add_one _ hk, sum_sort_eq]
      · rw [List.sum_append, List.sum_singleton, sum_sort_eq])

/-- The sorted parts of `μ.addAtIdx k` when `k = 0` or `μ_k < μ_{k-1}`. -/
theorem addAtIdx_sort {n : ℕ} (μ : n.Partition) (k : ℕ)
    (hstep : k = 0 ∨ (μ.parts.sort (· ≥ ·)).getD k 0 < (μ.parts.sort (· ≥ ·)).getD (k - 1) 0) :
    (μ.addAtIdx k).parts.sort (· ≥ ·) =
      let l := μ.parts.sort (· ≥ ·)
      if k < l.length then l.set k (l.getD k 0 + 1) else l ++ [1] := by
  set l := μ.parts.sort (· ≥ ·)
  have hsort : l.SortedGE := (Multiset.pairwise_sort μ.parts (· ≥ ·)).sortedGE
  have hpos : ∀ x ∈ l, 0 < x := fun x hx ↦ μ.parts_pos ((mem_sort_parts' μ x).mp hx)
  rw [addAtIdx]
  apply sort_ofList_of_sortedGE_pos
  · split_ifs with hk
    · intro x hx
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
      rw [List.length_set] at hi
      by_cases hik : i = k
      · subst hik; rw [List.getElem_set_self]; omega
      · rw [List.getElem_set_ne (Ne.symm hik)]; exact hpos _ (List.getElem_mem hi)
    · intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact hpos x hx
      · simp at hx; omega
  · split_ifs with hk
    · rw [List.sortedGE_iff_pairwise, List.pairwise_iff_getElem]
      intro i j hi hj hij
      have hi' : i < l.length := by simpa [l] using hi
      have hj' : j < l.length := by simpa [l] using hj
      have hle_ij : l[j] ≤ l[i] := (List.pairwise_iff_getElem.mp hsort.pairwise) i j hi' hj' hij
      by_cases hik : i = k
      · subst hik; rw [List.getElem_set_self, List.getElem_set_ne (by omega : i ≠ j)]
        have hgi : l.getD i 0 = l[i] := getD_eq_getElem' hi'
        change l[j] ≤ l.getD i 0 + 1; omega
      · by_cases hjk : j = k
        · subst hjk; rw [List.getElem_set_ne (Ne.symm hik), List.getElem_set_self]
          rcases hstep with rfl | hlt
          · omega
          · have h1 : l.getD (j - 1) 0 ≤ l[i] := by
              rw [getD_eq_getElem' (by omega)]
              by_cases hieq : i = j - 1
              · subst hieq; exact le_rfl
              · exact (List.pairwise_iff_getElem.mp hsort.pairwise) i (j - 1) hi' (by omega)
                  (by omega)
            have h2 : l.getD j 0 < l.getD (j - 1) 0 := hlt
            change l.getD j 0 + 1 ≤ l[i]
            omega
        · rw [List.getElem_set_ne (Ne.symm hik), List.getElem_set_ne (Ne.symm hjk)]; exact hle_ij
    · rw [List.sortedGE_iff_pairwise, List.pairwise_append]
      exact ⟨hsort.pairwise, by simp, fun a ha b hb ↦ by
        simp only [List.mem_singleton] at hb; subst hb; exact hpos a ha⟩

private lemma addAtIdx_sum_take {n : ℕ} (μ : n.Partition) (k : ℕ)
    (hstep : k = 0 ∨ (μ.parts.sort (· ≥ ·)).getD k 0 < (μ.parts.sort (· ≥ ·)).getD (k - 1) 0)
    (m : ℕ) :
    (((μ.addAtIdx k).parts.sort (· ≥ ·)).take m).sum =
      ((μ.parts.sort (· ≥ ·)).take m).sum +
        if (k < (μ.parts.sort (· ≥ ·)).length ∧ k < m) ∨
            ((μ.parts.sort (· ≥ ·)).length ≤ k ∧ (μ.parts.sort (· ≥ ·)).length < m) then 1
        else 0 := by
  rw [addAtIdx_sort μ k hstep]
  dsimp only
  set l := μ.parts.sort (· ≥ ·)
  by_cases hk : k < l.length
  · rw [ite_eq_left hk]
    by_cases hkm : k < m
    · rw [ite_eq_left (Or.inl ⟨hk, hkm⟩), sum_take_range, sum_take_range]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hkm),
        ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hkm)]
      have hself : (l.set k (l.getD k 0 + 1)).getD k 0 = l.getD k 0 + 1 := by
        rw [getD_eq_getElem' (by simpa using hk), List.getElem_set_self]
      have hrest : ∑ i ∈ (Finset.range m).erase k, (l.set k (l.getD k 0 + 1)).getD i 0 =
          ∑ i ∈ (Finset.range m).erase k, l.getD i 0 := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hne : i ≠ k := (Finset.mem_erase.mp hi).1
        by_cases hil : i < l.length
        · rw [getD_eq_getElem' (by simpa using hil), getD_eq_getElem' hil,
            List.getElem_set_ne (Ne.symm hne)]
        · rw [getD_eq_zero_of_le (by simp; omega), getD_eq_zero_of_le (by omega)]
      rw [hself, hrest]; omega
    · rw [ite_eq_right (by omega), add_zero, sum_take_range, sum_take_range]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have him : i < m := Finset.mem_range.mp hi
      by_cases hil : i < l.length
      · rw [getD_eq_getElem' (by simpa using hil), getD_eq_getElem' hil,
          List.getElem_set_ne (by omega : k ≠ i)]
      · rw [getD_eq_zero_of_le (by simp; omega), getD_eq_zero_of_le (by omega)]
  · rw [ite_eq_right hk]
    by_cases hlm : l.length < m
    · rw [ite_eq_left (Or.inr ⟨by omega, hlm⟩), List.take_of_length_le (by simp; omega),
        List.take_of_length_le (by omega), List.sum_append, List.sum_singleton]
    · rw [ite_eq_right (by omega), add_zero, List.take_append_of_le_length (by omega)]

/-- **Odd-prefix $B$-collapse shift lemma** (`lem:nilp-odd-prefix-trick`, `l.trick`):
if the first `k` parts of `μ` are all odd and `k = 0 ∨ μ_k < μ_{k-1}`, then
`(μ^+)_B = (addAtIdx μ k)_B`. -/
theorem bCollapse_addTopOne_eq_of_odd_prefix {n : ℕ} (μ : n.Partition) (k : ℕ)
    (hodd : ∀ i < k, (μ.parts.sort (· ≥ ·)).getD i 0 % 2 = 1)
    (hdrop : k = 0 ∨ (μ.parts.sort (· ≥ ·)).getD k 0 < (μ.parts.sort (· ≥ ·)).getD (k - 1) 0) :
    μ.addTopOne.bCollapse = (μ.addAtIdx k).bCollapse := by
  have hk_le_len : k ≤ (μ.parts.sort (· ≥ ·)).length := by
    by_contra hgt
    have h1 := hodd (μ.parts.sort (· ≥ ·)).length (by omega)
    rw [getD_eq_zero_of_le le_rfl] at h1; omega
  have hdom1 : μ.addTopOne.Dominates (μ.addAtIdx k) := by
    rw [dominates_iff]; intro m
    rw [addAtIdx_sum_take μ k hdrop m]
    rcases Nat.eq_zero_or_pos m with rfl | hmpos
    · simp
    · rw [addTopOne_sum_take_pos μ hmpos]; split_ifs <;> omega
  apply Dominates.antisymm
  · exact bCollapse_dominates_of_isEvenPartEvenMult (hdom1.trans (dominates_bCollapse _))
      (bCollapse_isEvenPartEvenMult _)
  · refine bCollapse_dominates_of_isEvenPartEvenMult ?_ (bCollapse_isEvenPartEvenMult _)
    set ξ := μ.addTopOne.bCollapse
    have hξ_even : ξ.IsEvenPartEvenMult := bCollapse_isEvenPartEvenMult _
    have hξ_dom : μ.addTopOne.Dominates ξ := dominates_bCollapse _
    rw [dominates_iff] at hξ_dom ⊢
    intro m
    rw [addAtIdx_sum_take μ k hdrop m]
    rcases Nat.eq_zero_or_pos m with rfl | hmpos
    · simp
    · have hle_m := hξ_dom m; rw [addTopOne_sum_take_pos μ hmpos] at hle_m
      by_cases hkm : k < m
      · rw [ite_eq_left (by omega)]; exact hle_m
      · rw [ite_eq_right (by omega), add_zero]
        suffices hmain : ∀ j ≤ k, ((ξ.parts.sort (· ≥ ·)).take j).sum ≤
            ((μ.parts.sort (· ≥ ·)).take j).sum from hmain m (by omega)
        intro j hj
        induction j using Nat.strong_induction_on with
        | ind j ih =>
          rcases Nat.eq_zero_or_pos j with rfl | hjpos
          · simp
          · have hle_j : ((ξ.parts.sort (· ≥ ·)).take j).sum ≤
                ((μ.parts.sort (· ≥ ·)).take j).sum + 1 := by
              have h1 := hξ_dom j; rwa [addTopOne_sum_take_pos μ hjpos] at h1
            by_contra hlt_j
            have heq_j : ((ξ.parts.sort (· ≥ ·)).take j).sum =
                ((μ.parts.sort (· ≥ ·)).take j).sum + 1 := by omega
            have hprev := ih (j - 1) (by omega) (by omega)
            have hsum_j_ξ : ((ξ.parts.sort (· ≥ ·)).take j).sum =
                ((ξ.parts.sort (· ≥ ·)).take (j - 1)).sum +
                  (ξ.parts.sort (· ≥ ·)).getD (j - 1) 0 := by
              rw [sum_take_range, sum_take_range, ← Finset.sum_range_succ, Nat.sub_add_cancel hjpos]
            have hsum_j_μ : ((μ.parts.sort (· ≥ ·)).take j).sum =
                ((μ.parts.sort (· ≥ ·)).take (j - 1)).sum +
                  (μ.parts.sort (· ≥ ·)).getD (j - 1) 0 := by
              rw [sum_take_range, sum_take_range, ← Finset.sum_range_succ, Nat.sub_add_cancel hjpos]
            have hge_val : (μ.parts.sort (· ≥ ·)).getD (j - 1) 0 + 1 ≤
                (ξ.parts.sort (· ≥ ·)).getD (j - 1) 0 := by omega
            have hle_j1 : ((ξ.parts.sort (· ≥ ·)).take (j + 1)).sum ≤
                ((μ.parts.sort (· ≥ ·)).take (j + 1)).sum + 1 := by
              have h1 := hξ_dom (j + 1); rwa [addTopOne_sum_take_pos μ (Nat.succ_pos j)] at h1
            have hsum_j1_ξ : ((ξ.parts.sort (· ≥ ·)).take (j + 1)).sum =
                ((ξ.parts.sort (· ≥ ·)).take j).sum + (ξ.parts.sort (· ≥ ·)).getD j 0 := by
              rw [sum_take_range, sum_take_range, Finset.sum_range_succ]
            have hsum_j1_μ : ((μ.parts.sort (· ≥ ·)).take (j + 1)).sum =
                ((μ.parts.sort (· ≥ ·)).take j).sum + (μ.parts.sort (· ≥ ·)).getD j 0 := by
              rw [sum_take_range, sum_take_range, Finset.sum_range_succ]
            have hξ_le_μ : (ξ.parts.sort (· ≥ ·)).getD j 0 ≤ (μ.parts.sort (· ≥ ·)).getD j 0 := by
              omega
            have hμ_anti : (μ.parts.sort (· ≥ ·)).getD j 0 ≤
                (μ.parts.sort (· ≥ ·)).getD (j - 1) 0 := getD_sort_anti μ (by omega)
            have hdrop_ξ : (ξ.parts.sort (· ≥ ·)).getD j 0 <
                (ξ.parts.sort (· ≥ ·)).getD (j - 1) 0 := by omega
            have hξ_mod : ((ξ.parts.sort (· ≥ ·)).take j).sum % 2 = j % 2 := by
              set lξ := ξ.parts.sort (· ≥ ·)
              have hsum_mod : (lξ.take j).sum % 2 =
                  ((Finset.range j).filter fun i ↦ lξ.getD i 0 % 2 = 1).card % 2 := by
                rw [sum_take_range]; exact sum_range_mod_two_eq_card_odd _ j
              have hev_card : Even ((Finset.range j).filter fun i ↦ lξ.getD i 0 % 2 = 0).card := by
                set S := (Finset.range j).filter fun i ↦ lξ.getD i 0 % 2 = 0
                have hfiber : S.card = ∑ v ∈ S.image (fun i ↦ lξ.getD i 0),
                    (S.filter fun i ↦ lξ.getD i 0 = v).card := Finset.card_eq_sum_card_image _ _
                rw [hfiber]
                refine Finset.even_sum _ fun v hv ↦ ?_
                obtain ⟨i₀, hi₀, rfl⟩ := Finset.mem_image.mp hv
                have hi₀_lt : i₀ < j := (Finset.mem_filter.mp hi₀).1 |> Finset.mem_range.mp
                have hi₀_ev : lξ.getD i₀ 0 % 2 = 0 := (Finset.mem_filter.mp hi₀).2
                have hv_pos : 0 < lξ.getD i₀ 0 := by
                  have h1 : lξ.getD (j - 1) 0 ≤ lξ.getD i₀ 0 := getD_sort_anti ξ (by omega)
                  omega
                have hEqSet : S.filter (fun i ↦ lξ.getD i 0 = lξ.getD i₀ 0) =
                    (Finset.range (max j lξ.length)).filter
                      (fun i ↦ lξ.getD i 0 = lξ.getD i₀ 0) := by
                  ext i; simp only [S, Finset.mem_filter, Finset.mem_range]
                  refine ⟨fun ⟨⟨hi, _⟩, heq⟩ ↦ ⟨lt_of_lt_of_le hi (le_max_left _ _), heq⟩,
                    fun ⟨_, heq⟩ ↦ ⟨⟨?_, heq.symm ▸ hi₀_ev⟩, heq⟩⟩
                  by_contra hge
                  have h1 : lξ.getD i 0 ≤ lξ.getD j 0 := getD_sort_anti ξ (not_lt.mp hge)
                  have h2 : lξ.getD (j - 1) 0 ≤ lξ.getD i₀ 0 := getD_sort_anti ξ (by omega)
                  omega
                rw [hEqSet, count_eq_card_filter_getD ξ hv_pos (le_max_right _ _)]
                exact hξ_even _ (Nat.even_iff.mpr hi₀_ev)
              have hpart : ((Finset.range j).filter fun i ↦ lξ.getD i 0 % 2 = 1).card +
                  ((Finset.range j).filter fun i ↦ lξ.getD i 0 % 2 = 0).card = j := by
                have hdisj : Disjoint ((Finset.range j).filter fun i ↦ lξ.getD i 0 % 2 = 1)
                    ((Finset.range j).filter fun i ↦ lξ.getD i 0 % 2 = 0) := by
                  rw [Finset.disjoint_filter]; intro _ _ h1 h0; omega
                rw [← Finset.card_union_of_disjoint hdisj]
                have hunion : ((Finset.range j).filter fun i ↦ lξ.getD i 0 % 2 = 1) ∪
                    ((Finset.range j).filter fun i ↦ lξ.getD i 0 % 2 = 0) = Finset.range j := by
                  ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range]
                  exact ⟨fun h ↦ h.elim And.left And.left, fun hi ↦ by
                    rcases Nat.mod_two_eq_zero_or_one (lξ.getD i 0) with h0 | h1
                    · exact Or.inr ⟨hi, h0⟩
                    · exact Or.inl ⟨hi, h1⟩⟩
                rw [hunion, Finset.card_range]
              rw [hsum_mod]; have := Nat.even_iff.mp hev_card; omega
            have hμ_mod : ((μ.parts.sort (· ≥ ·)).take j).sum % 2 = j % 2 := by
              rw [sum_take_range]
              exact sum_range_mod_two_of_all_odd _ j (fun i hi ↦ hodd i (lt_of_lt_of_le hi hj))
            omega

/-! ### 2. Springer duality invariance of Lusztig's canonical quotient -/

private lemma springerDualFun_even_val {d : ℕ → ℕ} {i : ℕ} (hi0 : i % 2 = 0) :
    springerDualFun d i =
      if i = 0 then (if d 0 % 2 = 0 then d 0 + 1 else d 0)
      else if d i % 2 = 1 then d i
      else if d (i - 1) % 2 = 0 ∧ d (i - 1) = d i then d i
      else d i + 1 := by
  rw [springerDualFun_def]
  by_cases hd : d i % 2 = 1
  · rw [ite_eq_left hd]; by_cases iz : i = 0
    · subst iz; rw [ite_eq_left rfl, ite_eq_right (by omega)]
    · rw [ite_eq_right iz, ite_eq_left hd]
  · rw [ite_eq_right hd]; by_cases iz : i = 0
    · subst iz; rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_left (by omega)]
    · rw [ite_eq_right iz, ite_eq_right iz, ite_eq_right (by omega : ¬ i % 2 = 1), ite_eq_right hd]
      by_cases heq : d (i - 1) = d i
      · rw [ite_eq_left heq, ite_eq_left ⟨by omega, heq⟩]
      · rw [ite_eq_right heq, ite_eq_right (fun h ↦ heq h.2)]

private lemma springerDualFun_odd_val {d : ℕ → ℕ} {i : ℕ} (hi1 : i % 2 = 1) :
    springerDualFun d i =
      if d i % 2 = 1 then d i
      else if d i = d (i + 1) then d i
      else d i - 1 := by
  rw [springerDualFun_def]
  by_cases hd : d i % 2 = 1
  · rw [ite_eq_left hd, ite_eq_left hd]
  · rw [ite_eq_right hd, ite_eq_right (by omega : ¬ i = 0), ite_eq_left hi1, ite_eq_right hd]

private lemma lusztigResidualList_springerDualFun_length (d : ℕ → ℕ) (hanti : Antitone d)
    (hpair : ∀ j, d (2 * j) % 2 = d (2 * j + 1) % 2)
    (hodd : ∀ j, d (2 * j) % 2 = 1 → d (2 * j) = d (2 * j + 1)) :
    ∀ (m k : ℕ),
      (k = 0 ∨ k % 2 = 1 ∨ d (k - 1) % 2 = 1 ∨ d (k - 1) ≠ d k) →
      (lusztigResidualList (if k % 2 = 0 then 1 else 0)
        (List.ofFn fun i : Fin m ↦ springerDualFun d (k + i))).length =
      (lusztigResidualList (if k % 2 = 0 then 1 else 0)
        (List.ofFn fun i : Fin m ↦ d (k + i))).length := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro k hkcond
    rcases m with _ | _ | m'
    · simp [lusztigResidualList_nil]
    · simp [List.ofFn_succ, lusztigResidualList_singleton]
    · have hof : ∀ g : ℕ → ℕ,
          (List.ofFn fun i : Fin (m' + 2) ↦ g (k + i)) =
            g k :: g (k + 1) :: (List.ofFn fun i : Fin m' ↦ g (k + 2 + i)) := fun g ↦ by
        rw [List.ofFn_succ, List.ofFn_succ]
        simp only [Fin.val_zero, add_zero, Fin.val_succ, List.cons.injEq, true_and]
        congr 1; ext i; congr 1; omega
      have hof1 : ∀ g : ℕ → ℕ,
          g (k + 1) :: (List.ofFn fun i : Fin m' ↦ g (k + 2 + i)) =
            List.ofFn fun i : Fin (m' + 1) ↦ g (k + 1 + i) := fun g ↦ by
        rw [List.ofFn_succ]
        simp only [Fin.val_zero, add_zero, Fin.val_succ, List.cons.injEq, true_and]
        congr 1; ext i; congr 1; omega
      rw [hof (springerDualFun d), hof d]
      rcases Nat.mod_two_eq_zero_or_one k with hk0 | hk1
      · rw [ite_eq_left hk0, lusztigResidualList_cons_cons, lusztigResidualList_cons_cons]
        have hpk : d k % 2 = d (k + 1) % 2 := by
          have := hpair (k / 2); rwa [show 2 * (k / 2) = k by omega] at this
        have hok : d k % 2 = 1 → d k = d (k + 1) := by
          have := hodd (k / 2); rwa [show 2 * (k / 2) = k by omega] at this
        have hf0 : springerDualFun d k = if d k % 2 = 0 then d k + 1 else d k := by
          rw [springerDualFun_even_val hk0]
          rcases hkcond with rfl | h1 | h2 | h3
          · simp
          · omega
          · by_cases hk_zero : k = 0
            · subst hk_zero; simp
            · rw [ite_eq_right hk_zero]
              by_cases hd : d k % 2 = 1
              · rw [ite_eq_left hd, ite_eq_right (by omega)]
              · rw [ite_eq_right hd, ite_eq_right (fun h ↦ by omega), ite_eq_left (by omega)]
          · by_cases hk_zero : k = 0
            · subst hk_zero; simp
            · rw [ite_eq_right hk_zero]
              by_cases hd : d k % 2 = 1
              · rw [ite_eq_left hd, ite_eq_right (by omega)]
              · rw [ite_eq_right hd, ite_eq_right (fun h ↦ h3 h.2), ite_eq_left (by omega)]
        have hf1 : springerDualFun d (k + 1) =
            if d (k + 1) % 2 = 1 then d (k + 1)
            else if d (k + 1) = d (k + 2) then d (k + 1) else d (k + 1) - 1 :=
          springerDualFun_odd_val (by omega)
        by_cases hdk : d k % 2 = 1
        · have heq : d k = d (k + 1) := hok hdk
          have hfk0 : springerDualFun d k = d k := by rw [hf0, ite_eq_right (by omega)]
          have hfk1 : springerDualFun d (k + 1) = d (k + 1) := by
            rw [hf1, ite_eq_left (by omega)]
          rw [ite_eq_left ⟨by rw [hfk0, hfk1, heq], by rw [hfk0]; exact hdk⟩,
            ite_eq_left ⟨heq, hdk⟩]
          have hcond2 : k + 2 = 0 ∨ (k + 2) % 2 = 1 ∨ d (k + 2 - 1) % 2 = 1 ∨
              d (k + 2 - 1) ≠ d (k + 2) :=
            Or.inr (Or.inr (Or.inl (by rw [show k + 2 - 1 = k + 1 by omega]; omega)))
          have hih := ih m' (by omega) (k + 2) hcond2
          rw [ite_eq_left (by omega : (k + 2) % 2 = 0)] at hih; exact hih
        · have hdk0 : d k % 2 = 0 := by omega
          have hfk0 : springerDualFun d k = d k + 1 := by rw [hf0, ite_eq_left hdk0]
          have hfk1_lt : springerDualFun d (k + 1) ≤ d (k + 1) := by
            rw [hf1]; split_ifs <;> omega
          have hle01 : d (k + 1) ≤ d k := hanti (Nat.le_succ k)
          rw [ite_eq_right (fun h ↦ by omega : ¬ (springerDualFun d k = springerDualFun d (k + 1) ∧
              springerDualFun d k % 2 = 1 % 2)),
            ite_eq_right (fun h ↦ by omega : ¬ (d k = d (k + 1) ∧ d k % 2 = 1 % 2)),
            List.length_cons, List.length_cons]
          congr 1
          rw [hof1 (springerDualFun d), hof1 d]
          have hih := ih (m' + 1) (by omega) (k + 1) (Or.inr (Or.inl (by omega)))
          rw [ite_eq_right (by omega : ¬ (k + 1) % 2 = 0)] at hih; exact hih
      · rw [ite_eq_right (by omega : ¬ k % 2 = 0),
          lusztigResidualList_cons_cons, lusztigResidualList_cons_cons]
        have hf0 : springerDualFun d k =
            if d k % 2 = 1 then d k
            else if d k = d (k + 1) then d k else d k - 1 := springerDualFun_odd_val hk1
        have hf1 : springerDualFun d (k + 1) =
            if d (k + 1) % 2 = 1 then d (k + 1)
            else if d k % 2 = 0 ∧ d k = d (k + 1) then d (k + 1)
            else d (k + 1) + 1 := by
          rw [springerDualFun_even_val (by omega), ite_eq_right (by omega : ¬ k + 1 = 0)]; simp
        by_cases hstrip : d k = d (k + 1) ∧ d k % 2 = 0
        · have hfk0 : springerDualFun d k = d k := by
            rw [hf0, ite_eq_right (by omega), ite_eq_left hstrip.1]
          have hfk1 : springerDualFun d (k + 1) = d (k + 1) := by
            rw [hf1, ite_eq_right (by omega), ite_eq_left ⟨hstrip.2, hstrip.1⟩]
          rw [ite_eq_left ⟨by rw [hfk0, hfk1, hstrip.1], by rw [hfk0]; exact hstrip.2⟩,
            ite_eq_left hstrip]
          have hih := ih m' (by omega) (k + 2) (Or.inr (Or.inl (by omega)))
          rw [ite_eq_right (by omega : ¬ (k + 2) % 2 = 0)] at hih; exact hih
        · have hnot_f : ¬ (springerDualFun d k = springerDualFun d (k + 1) ∧
              springerDualFun d k % 2 = 0 % 2) := by
            intro ⟨_, hevenf⟩
            by_cases hdk1 : d k % 2 = 1
            · rw [hf0, ite_eq_left hdk1] at hevenf; omega
            · have hdk0 : d k % 2 = 0 := by omega
              have hne : d k ≠ d (k + 1) := fun h ↦ hstrip ⟨h, hdk0⟩
              have hle : d (k + 1) ≤ d k := hanti (Nat.le_succ k)
              rw [hf0, ite_eq_right (by omega), ite_eq_right hne] at hevenf; omega
          rw [ite_eq_right hnot_f, ite_eq_right hstrip, List.length_cons, List.length_cons]
          congr 1
          rw [hof1 (springerDualFun d), hof1 d]
          have hcond_next : k + 1 = 0 ∨ (k + 1) % 2 = 1 ∨ d (k + 1 - 1) % 2 = 1 ∨
              d (k + 1 - 1) ≠ d (k + 1) := by
            rw [Nat.add_sub_cancel]
            by_cases hdk1 : d k % 2 = 1
            · exact Or.inr (Or.inr (Or.inl hdk1))
            · exact Or.inr (Or.inr (Or.inr fun h ↦ hstrip ⟨h, by omega⟩))
          have hih := ih (m' + 1) (by omega) (k + 1) hcond_next
          rw [ite_eq_left (by omega : (k + 1) % 2 = 0)] at hih; exact hih

private lemma lusztigResidualList_append_zeros_even (p : ℕ) (l : List ℕ) (t : ℕ)
    (hp : p % 2 = 1) (hlen : l.length % 2 = 1) :
    (lusztigResidualList p (l ++ List.replicate (2 * t) 0)).length =
      (lusztigResidualList p l).length := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hstep : l ++ List.replicate (2 * (t + 1)) 0 =
        (l ++ List.replicate (2 * t) 0) ++ [0, 0] := by
      rw [show 2 * (t + 1) = 2 * t + 2 by omega, List.replicate_add, List.append_assoc]; rfl
    rw [hstep, ← ih]
    set xs := l ++ List.replicate (2 * t) 0
    have hxslen : xs.length % 2 = 1 := by simp [xs, hlen]
    suffices ∀ (q : ℕ) (ys : List ℕ), (ys.length + q) % 2 = 0 →
        (lusztigResidualList q (ys ++ [0, 0])).length = (lusztigResidualList q ys).length by
      exact this p xs (by omega)
    intro q ys
    induction hn : ys.length using Nat.strong_induction_on generalizing q ys with
    | ind len ihy =>
      intro hpar
      match ys with
      | [] =>
        have hq0 : q % 2 = 0 := by
          rw [List.length_nil] at hn; subst hn; omega
        simp only [List.nil_append, lusztigResidualList_nil, lusztigResidualList_cons_cons]
        rw [ite_eq_left ⟨trivial, by omega⟩]
      | [a] =>
        have hq1 : q % 2 = 1 := by
          rw [List.length_singleton] at hn; subst hn; omega
        simp only [List.cons_append, List.nil_append, lusztigResidualList_singleton,
          lusztigResidualList_cons_cons]
        by_cases ha : a = 0 ∧ a % 2 = q % 2
        · omega
        · rw [ite_eq_right ha, List.length_cons, ite_eq_left ⟨trivial, by omega⟩]; rfl
      | a :: b :: rest =>
        have hlen2 : rest.length + 2 = len := by
          simpa only [List.length_cons] using hn
        simp only [List.cons_append, lusztigResidualList_cons_cons]
        by_cases hab : a = b ∧ a % 2 = q % 2
        · rw [ite_eq_left hab, ite_eq_left hab]
          exact ihy rest.length (by omega) q rest rfl (by omega)
        · rw [ite_eq_right hab, ite_eq_right hab, List.length_cons, List.length_cons]
          congr 1
          exact ihy (b :: rest).length (by simp only [List.length_cons]; omega)
            (1 - q % 2) (b :: rest) rfl (by simp only [List.length_cons]; omega)

private lemma isSpecialTypeC_odd_pair_eq' {n : ℕ} {μ : n.Partition} (hμ : μ.IsSpecialTypeC) :
    ∀ j, (μ.parts.sort (· ≥ ·)).getD (2 * j) 0 % 2 = 1 →
      (μ.parts.sort (· ≥ ·)).getD (2 * j) 0 = (μ.parts.sort (· ≥ ·)).getD (2 * j + 1) 0 := by
  obtain ⟨_, hodd, hpair⟩ := (isSpecialTypeC_iff_pairedParity μ).mp hμ
  set l := μ.parts.sort (· ≥ ·)
  have hanti : ∀ {a b}, a ≤ b → l.getD b 0 ≤ l.getD a 0 := fun hab ↦ getD_sort_anti μ hab
  intro j; induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro h1; set v := l.getD (2 * j) 0; have hv_pos : 0 < v := by omega
    have hpre : Even ((Finset.range (2 * j)).filter fun t ↦ l.getD t 0 = v).card :=
      card_filter_even_of_pairs' j (fun t ↦ l.getD t 0 = v) fun t ht ↦
        ⟨fun h1' ↦ by rw [← ih t ht (h1'.symm ▸ h1), h1'],
         fun h2' ↦ by rw [ih t ht (by rw [hpair t, h2']; exact h1), h2']⟩
    have htot : Even ((Finset.range (max (2 * j + 2) l.length)).filter
        fun t ↦ l.getD t 0 = v).card := by
      rw [count_eq_card_filter_getD μ hv_pos (le_max_right _ _)]
      exact hodd v (Nat.odd_iff.mpr h1)
    by_contra hne
    have hgt : l.getD (2 * j + 1) 0 < v := lt_of_le_of_ne (hanti (by omega)) (Ne.symm hne)
    have hset : (Finset.range (max (2 * j + 2) l.length)).filter (fun t ↦ l.getD t 0 = v) =
        insert (2 * j) ((Finset.range (2 * j)).filter fun t ↦ l.getD t 0 = v) := by
      ext t; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert]
      exact ⟨fun ⟨_, ht⟩ ↦ if hlt : t < 2 * j then Or.inr ⟨hlt, ht⟩
        else if heq : t = 2 * j then Or.inl heq
        else by have := hanti (show 2 * j + 1 ≤ t by omega); omega,
        fun h ↦ h.elim (fun heq ↦ ⟨by omega, heq ▸ rfl⟩) (fun ⟨hlt, ht⟩ ↦ ⟨by omega, ht⟩)⟩
    rw [hset, Finset.card_insert_of_notMem (by simp)] at htot
    have := Nat.even_iff.mp hpre; have := Nat.even_iff.mp htot; omega

private lemma ofFn_getD_eq_append_replicate (l : List ℕ) (M : ℕ) (hM : l.length ≤ M) :
    (List.ofFn fun i : Fin M ↦ l.getD i 0) = l ++ List.replicate (M - l.length) 0 := by
  apply List.ext_getElem
  · simp; omega
  · intro i hi1 hi2
    simp only [List.getElem_ofFn]
    by_cases hil : i < l.length
    · rw [getD_eq_getElem' hil, List.getElem_append_left hil]
    · rw [getD_eq_zero_of_le (not_lt.mp hil), List.getElem_append_right (not_lt.mp hil),
        List.getElem_replicate]

private lemma getD_padOddLength (l : List ℕ) (i : ℕ) :
    (padOddLength l).getD i 0 = l.getD i 0 := by
  rw [padOddLength_def]
  split_ifs
  · by_cases hi : i < l.length
    · rw [getD_eq_getElem' (by simp; omega), List.getElem_append_left hi, getD_eq_getElem' hi]
    · by_cases hieq : i = l.length
      · subst hieq; rw [getD_eq_getElem' (by simp), List.getElem_append_right le_rfl,
          getD_eq_zero_of_le le_rfl]; simp
      · rw [getD_eq_zero_of_le (by simp; omega), getD_eq_zero_of_le (by omega)]
  · rfl

/-- **Springer duality invariance of Lusztig's canonical quotient rank**
(`thm:nilp-springer-canonical-quotient`, `equiv-canonical-quotient`):
for every special type-$C$ partition `μ`, `q_B(S(μ)) = q_C(μ)`. -/
theorem lusztigQuotientRankB_springerDual {n : ℕ} {μ : (2 * n).Partition}
    (hμ : μ.IsSpecialTypeC) :
    μ.springerDual.lusztigQuotientRankB = μ.lusztigQuotientRankC := by
  set d := fun i ↦ (μ.parts.sort (· ≥ ·)).getD i 0
  set lC := padOddLength (μ.parts.sort (· ≥ ·))
  set lB := μ.springerDual.parts.sort (· ≥ ·)
  have hBsp : μ.springerDual.IsSpecialTypeB := springerDual_isSpecialTypeB hμ
  have hlB_odd : lB.length % 2 = 1 :=
    length_sort_parts_odd_of_isEvenPartEvenMult μ.springerDual hBsp.2.1
  have hlC_odd : lC.length % 2 = 1 := padOddLength_length_odd _
  set M := max lC.length lB.length with hM_def
  have hM_odd : M % 2 = 1 := by
    rcases le_total lC.length lB.length with h | h
    · rw [hM_def, max_eq_right h]; exact hlB_odd
    · rw [hM_def, max_eq_left h]; exact hlC_odd
  have hB_getD : ∀ i, lB.getD i 0 = springerDualFun d i := springerDual_getD hμ
  have hC_getD : ∀ i, lC.getD i 0 = d i := fun i ↦ getD_padOddLength _ i
  have hofB : (List.ofFn fun i : Fin M ↦ springerDualFun d i) =
      lB ++ List.replicate (M - lB.length) 0 := by
    rw [show (fun i : Fin M ↦ springerDualFun d i) = (fun i : Fin M ↦ lB.getD i 0) from
      funext fun i ↦ (hB_getD i).symm]
    exact ofFn_getD_eq_append_replicate lB M (le_max_right _ _)
  have hofC : (List.ofFn fun i : Fin M ↦ d i) = lC ++ List.replicate (M - lC.length) 0 := by
    rw [show (fun i : Fin M ↦ d i) = (fun i : Fin M ↦ lC.getD i 0) from
      funext fun i ↦ (hC_getD i).symm]
    exact ofFn_getD_eq_append_replicate lC M (le_max_left _ _)
  have hlen_eq : (lusztigResidualList 1 (List.ofFn fun i : Fin M ↦ springerDualFun d i)).length =
      (lusztigResidualList 1 (List.ofFn fun i : Fin M ↦ d i)).length := by
    have h := lusztigResidualList_springerDualFun_length d (getD_sort_anti μ)
      ((isSpecialTypeC_iff_pairedParity μ).mp hμ).2.2 (isSpecialTypeC_odd_pair_eq' hμ) M 0
      (Or.inl rfl)
    simpa using h
  rw [hofB, hofC, show M - lB.length = 2 * ((M - lB.length) / 2) by omega,
    show M - lC.length = 2 * ((M - lC.length) / 2) by omega,
    lusztigResidualList_append_zeros_even 1 lB _ rfl hlB_odd,
    lusztigResidualList_append_zeros_even 1 lC _ rfl hlC_odd] at hlen_eq
  rw [lusztigQuotientRankB_def, lusztigResidualB_def,
    lusztigQuotientRankC_def, lusztigResidualC_def]
  exact congrArg (· / 2) hlen_eq

/-- Inverse form of Springer duality invariance of Lusztig's canonical quotient rank. -/
theorem lusztigQuotientRankC_springerDualInv {n : ℕ} {ν : (2 * n + 1).Partition}
    (hν : ν.IsSpecialTypeB) :
    ν.springerDualInv.lusztigQuotientRankC = ν.lusztigQuotientRankB := by
  have h := lusztigQuotientRankB_springerDual (springerDualInv_isSpecialTypeC hν)
  rw [springerDual_rightInverse hν] at h
  exact h.symm

/-! ### 3. Rigid and rigid-special partitions (`def:nilp-rigid`, `prop:nilp-rigid-special-duality`,
`prop:nilp-rigid-special-quotient`) -/

/-- A partition `ν` of `2 * n + 1` is **rigid of type $B_n$** (`def:nilp-rigid`) if `ν ∈ P_1(2n+1)`,
adjacent parts differ by at most `1` (no gaps), and no odd part has multiplicity `2`. -/
@[expose] def IsRigidTypeB {n : ℕ} (ν : (2 * n + 1).Partition) : Prop :=
  ν.IsEvenPartEvenMult ∧
    (∀ i : ℕ, (ν.parts.sort (· ≥ ·)).getD i 0 ≤ (ν.parts.sort (· ≥ ·)).getD (i + 1) 0 + 1) ∧
    (∀ a : ℕ, Odd a → ν.parts.count a ≠ 2)

theorem isRigidTypeB_def {n : ℕ} (ν : (2 * n + 1).Partition) :
    ν.IsRigidTypeB ↔ ν.IsEvenPartEvenMult ∧
      (∀ i : ℕ, (ν.parts.sort (· ≥ ·)).getD i 0 ≤ (ν.parts.sort (· ≥ ·)).getD (i + 1) 0 + 1) ∧
      (∀ a : ℕ, Odd a → ν.parts.count a ≠ 2) := Iff.rfl

/-- A partition `μ` of `2 * n` is **rigid of type $C_n$** (`def:nilp-rigid`) if `μ ∈ P_{-1}(2n)`,
adjacent parts differ by at most `1` (no gaps), and no even part has multiplicity `2`. -/
@[expose] def IsRigidTypeC {n : ℕ} (μ : (2 * n).Partition) : Prop :=
  μ.IsOddPartEvenMult ∧
    (∀ i : ℕ, (μ.parts.sort (· ≥ ·)).getD i 0 ≤ (μ.parts.sort (· ≥ ·)).getD (i + 1) 0 + 1) ∧
    (∀ a : ℕ, Even a → μ.parts.count a ≠ 2)

theorem isRigidTypeC_def {n : ℕ} (μ : (2 * n).Partition) :
    μ.IsRigidTypeC ↔ μ.IsOddPartEvenMult ∧
      (∀ i : ℕ, (μ.parts.sort (· ≥ ·)).getD i 0 ≤ (μ.parts.sort (· ≥ ·)).getD (i + 1) 0 + 1) ∧
      (∀ a : ℕ, Even a → μ.parts.count a ≠ 2) := Iff.rfl

/-- A partition `ν` of `2 * n + 1` is **rigid special of type $B_n$** if it is both rigid and
special. -/
@[expose] def IsRigidSpecialTypeB {n : ℕ} (ν : (2 * n + 1).Partition) : Prop :=
  ν.IsRigidTypeB ∧ ν.IsSpecialTypeB

theorem isRigidSpecialTypeB_def {n : ℕ} (ν : (2 * n + 1).Partition) :
    ν.IsRigidSpecialTypeB ↔ ν.IsRigidTypeB ∧ ν.IsSpecialTypeB := Iff.rfl

/-- A partition `μ` of `2 * n` is **rigid special of type $C_n$** if it is both rigid and
special. -/
@[expose] def IsRigidSpecialTypeC {n : ℕ} (μ : (2 * n).Partition) : Prop :=
  μ.IsRigidTypeC ∧ μ.IsSpecialTypeC

theorem isRigidSpecialTypeC_def {n : ℕ} (μ : (2 * n).Partition) :
    μ.IsRigidSpecialTypeC ↔ μ.IsRigidTypeC ∧ μ.IsSpecialTypeC := Iff.rfl

private lemma no_gaps_iff_forall_mem {n : ℕ} (μ : n.Partition) :
    (∀ i : ℕ, (μ.parts.sort (· ≥ ·)).getD i 0 ≤ (μ.parts.sort (· ≥ ·)).getD (i + 1) 0 + 1) ↔
      ∀ a : ℕ, 1 ≤ a → a ≤ (μ.parts.sort (· ≥ ·)).getD 0 0 → a ∈ μ.parts := by
  set l := μ.parts.sort (· ≥ ·)
  have hanti : ∀ {i j}, i ≤ j → l.getD j 0 ≤ l.getD i 0 := fun h ↦ getD_sort_anti μ h
  constructor
  · intro hstep a ha1 hale
    have hex : ∃ i, l.getD i 0 ≤ a := ⟨l.length, by rw [getD_eq_zero_of_le le_rfl]; omega⟩
    classical
    let i := Nat.find hex
    have hi_le : l.getD i 0 ≤ a := Nat.find_spec hex
    rcases Nat.eq_zero_or_pos i with hi0 | hipos
    · have h0 : l.getD 0 0 = a := by rw [hi0] at hi_le; omega
      have hpos : 0 < l.getD 0 0 := by omega
      rw [← h0]; exact mem_parts_of_getD_pos μ hpos
    · have hprev : a < l.getD (i - 1) 0 := not_le.mp (Nat.find_min hex (by omega))
      have hs : l.getD (i - 1) 0 ≤ l.getD (i - 1 + 1) 0 + 1 := hstep (i - 1)
      rw [Nat.sub_add_cancel hipos] at hs
      have heq : l.getD i 0 = a := by omega
      have hpos : 0 < l.getD i 0 := by omega
      rw [← heq]; exact mem_parts_of_getD_pos μ hpos
  · intro hmem i
    by_contra hgt
    set a := l.getD i 0 - 1
    have ha1 : 1 ≤ a := by omega
    have hale : a ≤ l.getD 0 0 := by have := hanti (Nat.zero_le i); omega
    obtain ⟨j, hj, hlj⟩ := List.getElem_of_mem ((mem_sort_parts' μ a).mpr (hmem a ha1 hale))
    have hlj' : l.getD j 0 = a := by rw [getD_eq_getElem' hj, hlj]
    by_cases hji : j ≤ i
    · have := hanti hji; omega
    · have := hanti (show i + 1 ≤ j by omega); omega

private lemma block_count_even_of_pairedParity_step {n : ℕ} (μ : n.Partition)
    (hstep : ∀ i : ℕ, (μ.parts.sort (· ≥ ·)).getD i 0 ≤ (μ.parts.sort (· ≥ ·)).getD (i + 1) 0 + 1)
    (hpair : ∀ j : ℕ, (μ.parts.sort (· ≥ ·)).getD (2 * j) 0 % 2 =
      (μ.parts.sort (· ≥ ·)).getD (2 * j + 1) 0 % 2)
    (a : ℕ) (ha : 1 ≤ a) : Even (μ.parts.count a) := by
  set l := μ.parts.sort (· ≥ ·)
  have hanti : ∀ {i j}, i ≤ j → l.getD j 0 ≤ l.getD i 0 := fun h ↦ getD_sort_anti μ h
  have hpair_eq : ∀ j, l.getD (2 * j) 0 = a ↔ l.getD (2 * j + 1) 0 = a := fun j ↦ by
    have hp := hpair j; have hs := hstep (2 * j)
    have ha' : l.getD (2 * j + 1) 0 ≤ l.getD (2 * j) 0 := hanti (show 2 * j ≤ 2 * j + 1 by omega)
    constructor <;> intro h <;> omega
  rw [← count_eq_card_filter_getD μ (by omega) (show l.length ≤ 2 * l.length by omega)]
  exact card_filter_even_of_pairs' l.length (fun i ↦ l.getD i 0 = a) fun t _ ↦ hpair_eq t

/-- **Block-multiplicity characterization of rigid special partitions in type $C_n$**
(`prop:nilp-rigid-special-duality`(1)). -/
theorem isRigidSpecialTypeC_iff {n : ℕ} (μ : (2 * n).Partition) :
    μ.IsRigidSpecialTypeC ↔
      ∀ a : ℕ, 1 ≤ a → a ≤ (μ.parts.sort (· ≥ ·)).getD 0 0 →
        Even (μ.parts.count a) ∧ 2 ≤ μ.parts.count a ∧ (Even a → 4 ≤ μ.parts.count a) := by
  set l := μ.parts.sort (· ≥ ·)
  set k := l.getD 0 0
  have hanti : ∀ {i j}, i ≤ j → l.getD j 0 ≤ l.getD i 0 := fun h ↦ getD_sort_anti μ h
  constructor
  · rintro ⟨⟨_, hstep, hne2⟩, hsp⟩ a ha1 hak
    have hpair := ((isSpecialTypeC_iff_pairedParity μ).mp hsp).2.2
    have hmem : a ∈ μ.parts := (no_gaps_iff_forall_mem μ).mp hstep a ha1 hak
    have hev : Even (μ.parts.count a) := block_count_even_of_pairedParity_step μ hstep hpair a ha1
    have hpos : 0 < μ.parts.count a := Multiset.count_pos.mpr hmem
    have h2 : 2 ≤ μ.parts.count a := by obtain ⟨m, hm⟩ := hev; omega
    refine ⟨hev, h2, fun hae ↦ ?_⟩
    have hne := hne2 a hae; obtain ⟨m, hm⟩ := hev; omega
  · intro hblk
    have hmem_all : ∀ a, 1 ≤ a → a ≤ k → a ∈ μ.parts := fun a ha1 hak ↦
      Multiset.count_pos.mp (by have := (hblk a ha1 hak).2.1; omega)
    have hstep : ∀ i, l.getD i 0 ≤ l.getD (i + 1) 0 + 1 := (no_gaps_iff_forall_mem μ).mpr hmem_all
    have hcount_even : ∀ a, 1 ≤ a → Even (μ.parts.count a) := fun a ha1 ↦ by
      by_cases hak : a ≤ k
      · exact (hblk a ha1 hak).1
      · rw [Multiset.count_eq_zero.mpr (fun hm ↦ hak (le_head_of_mem_parts μ hm))]; exact Even.zero
    have hodd_mult : μ.IsOddPartEvenMult := fun a ha ↦
      hcount_even a (by obtain ⟨m, rfl⟩ := ha; omega)
    have hne2 : ∀ a, Even a → μ.parts.count a ≠ 2 := fun a hae ↦ by
      by_cases ha0 : a = 0
      · subst ha0; rw [Multiset.count_eq_zero.mpr (fun h ↦ by have := μ.parts_pos h; omega)]; omega
      · by_cases hak : a ≤ k
        · have := (hblk a (by omega) hak).2.2 hae; omega
        · rw [Multiset.count_eq_zero.mpr (fun hm ↦ hak (le_head_of_mem_parts μ hm))]; omega
    have hpair : ∀ j, l.getD (2 * j) 0 % 2 = l.getD (2 * j + 1) 0 % 2 := by
      intro j
      rcases Nat.eq_zero_or_pos (l.getD (2 * j) 0) with h0 | hpos
      · have hle : l.getD (2 * j + 1) 0 ≤ l.getD (2 * j) 0 :=
          hanti (show 2 * j ≤ 2 * j + 1 by omega)
        rw [show l.getD (2 * j + 1) 0 = 0 by omega, h0]
      · set v := l.getD (2 * j) 0
        have hgt_even : Even ((Finset.range l.length).filter fun i ↦ v < l.getD i 0).card := by
          set S := (Finset.range l.length).filter fun i ↦ v < l.getD i 0
          rw [Finset.card_eq_sum_card_image (fun i ↦ l.getD i 0) S]
          refine Finset.even_sum _ fun a ha ↦ ?_
          obtain ⟨i₀, hi₀, rfl⟩ := Finset.mem_image.mp ha
          have hva : v < l.getD i₀ 0 := (Finset.mem_filter.mp hi₀).2
          have hEq : S.filter (fun i ↦ l.getD i 0 = l.getD i₀ 0) =
              (Finset.range l.length).filter (fun i ↦ l.getD i 0 = l.getD i₀ 0) := by
            ext i; simp only [S, Finset.mem_filter, Finset.mem_range]
            exact ⟨fun ⟨⟨hi, _⟩, heq⟩ ↦ ⟨hi, heq⟩, fun ⟨hi, heq⟩ ↦ ⟨⟨hi, by omega⟩, heq⟩⟩
          rw [hEq, list_card_filter_getD_eq_count, count_sort_parts']
          exact hcount_even _ (by omega)
        have hge_even : Even ((Finset.range l.length).filter fun i ↦ v ≤ l.getD i 0).card := by
          have hdisj : Disjoint ((Finset.range l.length).filter fun i ↦ v < l.getD i 0)
              ((Finset.range l.length).filter fun i ↦ l.getD i 0 = v) := by
            rw [Finset.disjoint_filter]; intro _ _ h1 h2; omega
          have hunion : ((Finset.range l.length).filter fun i ↦ v < l.getD i 0) ∪
              ((Finset.range l.length).filter fun i ↦ l.getD i 0 = v) =
              (Finset.range l.length).filter fun i ↦ v ≤ l.getD i 0 := by
            ext i; simp only [Finset.mem_union, Finset.mem_filter]
            constructor
            · rintro (⟨hi, h⟩ | ⟨hi, h⟩) <;> exact ⟨hi, by omega⟩
            · rintro ⟨hi, h⟩
              rcases lt_or_eq_of_le h with hlt | heq
              · exact Or.inl ⟨hi, hlt⟩
              · exact Or.inr ⟨hi, heq.symm⟩
          rw [← hunion, Finset.card_union_of_disjoint hdisj, list_card_filter_getD_eq_count,
            count_sort_parts']
          exact hgt_even.add (hcount_even v hpos)
        have hsub : Finset.range (2 * j + 1) ⊆
            (Finset.range l.length).filter fun i ↦ v ≤ l.getD i 0 := by
          intro i hi; simp only [Finset.mem_range, Finset.mem_filter] at hi ⊢
          have hil : i < l.length := by
            by_contra hge
            have h1 : v ≤ l.getD i 0 := hanti (by omega)
            rw [getD_eq_zero_of_le (not_lt.mp hge)] at h1; omega
          exact ⟨hil, hanti (by omega)⟩
        have hcard_ge :
            2 * j + 1 ≤ ((Finset.range l.length).filter fun i ↦ v ≤ l.getD i 0).card := by
          simpa using Finset.card_le_card hsub
        have hcard_ge2 :
            2 * j + 2 ≤ ((Finset.range l.length).filter fun i ↦ v ≤ l.getD i 0).card := by
          obtain ⟨m, hm⟩ := hge_even; omega
        have hv_le : v ≤ l.getD (2 * j + 1) 0 := by
          by_contra hlt
          have hsub2 : (Finset.range l.length).filter (fun i ↦ v ≤ l.getD i 0) ⊆
              Finset.range (2 * j + 1) := by
            intro i hi; simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
            by_contra hge; have := hanti (show 2 * j + 1 ≤ i by omega); omega
          have hc2 := Finset.card_le_card hsub2
          rw [Finset.card_range] at hc2; omega
        have heq : l.getD (2 * j + 1) 0 = v := le_antisymm (hanti (Nat.le_succ (2 * j))) hv_le
        rw [heq]
    exact ⟨⟨hodd_mult, hstep, hne2⟩,
      (isSpecialTypeC_iff_pairedParity μ).mpr ⟨even_two_mul n, hodd_mult, hpair⟩⟩

/-- **Block-multiplicity characterization of rigid special partitions in type $B_n$**
(`prop:nilp-rigid-special-duality`(2)). -/
theorem isRigidSpecialTypeB_iff {n : ℕ} (ν : (2 * n + 1).Partition) :
    ν.IsRigidSpecialTypeB ↔
      Odd ((ν.parts.sort (· ≥ ·)).getD 0 0) ∧
      Odd (ν.parts.count ((ν.parts.sort (· ≥ ·)).getD 0 0)) ∧
        ∀ a : ℕ, 1 ≤ a → a < (ν.parts.sort (· ≥ ·)).getD 0 0 →
          Even (ν.parts.count a) ∧ 2 ≤ ν.parts.count a ∧ (Odd a → 4 ≤ ν.parts.count a) := by
  set l := ν.parts.sort (· ≥ ·) with hl_def
  set k := l.getD 0 0 with hk_def
  have hanti : ∀ {i j}, i ≤ j → l.getD j 0 ≤ l.getD i 0 := fun h ↦ getD_sort_anti ν h
  have hk_pos : 0 < k := by
    by_contra h0
    have hnil : l = [] := by
      cases hle : l with
      | nil => rfl
      | cons a t =>
        have ha : 0 < a := ν.parts_pos ((mem_sort_parts' ν a).mp (by rw [← hl_def, hle]; simp))
        simp only [hk_def, hle, List.getD_cons_zero] at h0; omega
    have hsum := sum_sort_eq ν; rw [← hl_def, hnil] at hsum; simp at hsum
  constructor
  · rintro ⟨⟨_, hstep, hne2⟩, hsp⟩
    have hpair := ((isSpecialTypeB_iff_pairedParity ν).mp hsp).2.2
    have hk_odd : Odd k := by
      have hspC := springerDualInv_isSpecialTypeC hsp
      have h0 := springerDual_getD hspC 0
      rw [springerDual_rightInverse hsp, springerDualFun_def] at h0
      simp only [↓reduceIte] at h0
      by_cases h : ((ν.springerDualInv.parts.sort (· ≥ ·)).getD 0 0) % 2 = 1
      · rw [ite_eq_left h] at h0; exact Nat.odd_iff.mpr (by rw [hk_def, hl_def, h0]; exact h)
      · rw [ite_eq_right h] at h0; exact Nat.odd_iff.mpr (by rw [hk_def, hl_def, h0]; omega)
    have hpair_eq : ∀ j ≥ 1, l.getD (2 * j - 1) 0 = l.getD (2 * j) 0 := fun j hj ↦ by
      have hp : l.getD (2 * j - 1) 0 % 2 = l.getD (2 * j) 0 % 2 := hpair j hj
      have hs : l.getD (2 * j - 1) 0 ≤ l.getD (2 * j - 1 + 1) 0 + 1 := hstep (2 * j - 1)
      rw [show 2 * j - 1 + 1 = 2 * j by omega] at hs
      have ha := hanti (show 2 * j - 1 ≤ 2 * j by omega); omega
    have hcnt_parity : ∀ a, 1 ≤ a →
        (ν.parts.count a) % 2 = if a = k then 1 else 0 := fun a ha1 ↦ by
      rw [← count_eq_card_filter_getD ν ha1 (show l.length ≤ 2 * l.length + 1 by omega)]
      have hsplit : (Finset.range (2 * l.length + 1)).filter (fun i ↦ l.getD i 0 = a) =
          (if k = a then {0} else ∅) ∪
            ((Finset.range (2 * l.length)).filter fun i ↦ l.getD (i + 1) 0 = a).map
              ⟨Nat.succ, Nat.succ_injective⟩ := by
        ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_map,
          Function.Embedding.coeFn_mk]
        cases i with
        | zero =>
          simp only [Nat.succ_ne_zero, and_false, exists_false, or_false]
          change (0 < 2 * l.length + 1 ∧ k = a) ↔ 0 ∈ if k = a then ({0} : Finset ℕ) else ∅
          by_cases hka : k = a
          · rw [ite_eq_left hka]; simp [hka]
          · rw [ite_eq_right hka]; simp [hka]
        | succ i =>
          have h0 : i + 1 ∉ (if k = a then ({0} : Finset ℕ) else ∅) := by
            split_ifs <;> simp
          simp only [h0, false_or]
          constructor
          · rintro ⟨hi, hia⟩; exact ⟨i, ⟨by omega, hia⟩, rfl⟩
          · rintro ⟨j, ⟨hj, hja⟩, heq⟩; have : j = i := Nat.succ.inj heq; subst this
            exact ⟨by omega, hja⟩
      rw [hsplit, Finset.card_union_of_disjoint, Finset.card_map]
      · have hev_tail : Even ((Finset.range (2 * l.length)).filter
            fun i ↦ l.getD (i + 1) 0 = a).card :=
          card_filter_even_of_pairs' l.length (fun i ↦ l.getD (i + 1) 0 = a) fun t _ ↦ by
            have hpe := hpair_eq (t + 1) (by omega)
            rw [show 2 * (t + 1) - 1 = 2 * t + 1 by omega,
              show 2 * (t + 1) = 2 * t + 1 + 1 by omega] at hpe
            rw [hpe]
        obtain ⟨c, hc⟩ := hev_tail
        by_cases hak : a = k
        · rw [ite_eq_left hak.symm, ite_eq_left hak, Finset.card_singleton]; omega
        · rw [ite_eq_right (Ne.symm hak), ite_eq_right hak, Finset.card_empty]; omega
      · rw [Finset.disjoint_left]; intro x hx1 hx2
        simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hx2
        obtain ⟨y, _, rfl⟩ := hx2
        split_ifs at hx1 <;> simp at hx1
    refine ⟨hk_odd, Nat.odd_iff.mpr (by simpa using hcnt_parity k hk_pos), fun a ha1 hak ↦ ?_⟩
    have hmem : a ∈ ν.parts := (no_gaps_iff_forall_mem ν).mp hstep a ha1 (le_of_lt hak)
    have hpos : 0 < ν.parts.count a := Multiset.count_pos.mpr hmem
    have hev : Even (ν.parts.count a) :=
      Nat.even_iff.mpr (by simpa [ne_of_lt hak] using hcnt_parity a ha1)
    have h2 : 2 ≤ ν.parts.count a := by obtain ⟨m, hm⟩ := hev; omega
    refine ⟨hev, h2, fun hao ↦ ?_⟩
    have hne := hne2 a hao; obtain ⟨m, hm⟩ := hev; omega
  · rintro ⟨hk_odd, hk_cnt_odd, hblk⟩
    have hmem_all : ∀ a, 1 ≤ a → a ≤ k → a ∈ ν.parts := fun a ha1 hak ↦ by
      rcases eq_or_lt_of_le hak with rfl | hlt
      · exact Multiset.count_pos.mp (by obtain ⟨m, hm⟩ := hk_cnt_odd; omega)
      · exact Multiset.count_pos.mp (by have := (hblk a ha1 hlt).2.1; omega)
    have hstep : ∀ i, l.getD i 0 ≤ l.getD (i + 1) 0 + 1 := (no_gaps_iff_forall_mem ν).mpr hmem_all
    have heven_mult : ν.IsEvenPartEvenMult := fun a hae ↦ by
      by_cases ha0 : a = 0
      · subst ha0; rw [Multiset.count_eq_zero.mpr (fun h ↦ by have := ν.parts_pos h; omega)]
        exact Even.zero
      · by_cases hak : a < k
        · exact (hblk a (by omega) hak).1
        · have hne : a ≠ k := fun h ↦ by subst h; exact (Nat.not_even_iff_odd.mpr hk_odd) hae
          rw [Multiset.count_eq_zero.mpr (fun hm ↦ by
            have hle : a ≤ k := le_head_of_mem_parts ν hm; omega)]
          exact Even.zero
    have hne2 : ∀ a, Odd a → ν.parts.count a ≠ 2 := fun a hao ↦ by
      by_cases hak : a < k
      · have := (hblk a (by obtain ⟨m, rfl⟩ := hao; omega) hak).2.2 hao; omega
      · by_cases heq : a = k
        · subst heq; obtain ⟨m, hm⟩ := hk_cnt_odd; omega
        · rw [Multiset.count_eq_zero.mpr (fun hm ↦ by
            have hle : a ≤ k := le_head_of_mem_parts ν hm; omega)]
          omega
    have hpair : ∀ j, 1 ≤ j → l.getD (2 * j - 1) 0 % 2 = l.getD (2 * j) 0 % 2 := fun j hj ↦ by
      rcases Nat.eq_zero_or_pos (l.getD (2 * j - 1) 0) with h0 | hpos
      · have hle := hanti (show 2 * j - 1 ≤ 2 * j by omega)
        rw [show l.getD (2 * j) 0 = 0 by omega, h0]
      · set v := l.getD (2 * j - 1) 0 with hv_def
        have hge_odd : Odd ((Finset.range l.length).filter fun i ↦ v ≤ l.getD i 0).card := by
          set S := (Finset.range l.length).filter fun i ↦ v ≤ l.getD i 0
          rw [Finset.card_eq_sum_card_image (fun i ↦ l.getD i 0) S]
          have hk_mem : k ∈ S.image (fun i ↦ l.getD i 0) := by
            refine Finset.mem_image.mpr ⟨0, ?_, rfl⟩
            simp only [S, Finset.mem_filter, Finset.mem_range]
            have h0len : 0 < l.length := by
              by_contra h
              have hv0 : v = 0 := by rw [hv_def, getD_eq_zero_of_le (by omega)]
              omega
            exact ⟨h0len, hanti (Nat.zero_le _)⟩
          rw [← Finset.add_sum_erase _ _ hk_mem]
          have hcard_a : ∀ a ∈ S.image (fun i ↦ l.getD i 0),
              (S.filter fun i ↦ l.getD i 0 = a).card = ν.parts.count a := fun a ha ↦ by
            obtain ⟨i₀, hi₀, rfl⟩ := Finset.mem_image.mp ha
            have hva : v ≤ l.getD i₀ 0 := (Finset.mem_filter.mp hi₀).2
            have hEq : S.filter (fun i ↦ l.getD i 0 = l.getD i₀ 0) =
                (Finset.range l.length).filter (fun i ↦ l.getD i 0 = l.getD i₀ 0) := by
              ext i; simp only [S, Finset.mem_filter, Finset.mem_range]
              exact ⟨fun ⟨⟨hi, _⟩, heq⟩ ↦ ⟨hi, heq⟩, fun ⟨hi, heq⟩ ↦ ⟨⟨hi, by omega⟩, heq⟩⟩
            rw [hEq, list_card_filter_getD_eq_count, count_sort_parts']
          rw [hcard_a k hk_mem]
          have hrest_even : Even (∑ a ∈ (S.image fun i ↦ l.getD i 0).erase k,
              (S.filter fun i ↦ l.getD i 0 = a).card) := by
            refine Finset.even_sum _ fun a ha ↦ ?_
            have hne : a ≠ k := (Finset.mem_erase.mp ha).1
            have hmem : a ∈ S.image (fun i ↦ l.getD i 0) := (Finset.mem_erase.mp ha).2
            rw [hcard_a a hmem]
            obtain ⟨i₀, hi₀, rfl⟩ := Finset.mem_image.mp hmem
            have hle' : l.getD i₀ 0 ≤ k := hanti (Nat.zero_le _)
            have hv' : v ≤ l.getD i₀ 0 := (Finset.mem_filter.mp hi₀).2
            exact (hblk _ (by omega) (lt_of_le_of_ne hle' hne)).1
          exact hk_cnt_odd.add_even hrest_even
        have hsub : Finset.range (2 * j) ⊆
            (Finset.range l.length).filter fun i ↦ v ≤ l.getD i 0 := by
          intro i hi; simp only [Finset.mem_range, Finset.mem_filter] at hi ⊢
          have hil : i < l.length := by
            by_contra hge
            have h1 : v ≤ l.getD i 0 := hanti (by omega)
            rw [getD_eq_zero_of_le (not_lt.mp hge)] at h1; omega
          exact ⟨hil, hanti (by omega)⟩
        have hcard_ge : 2 * j ≤ ((Finset.range l.length).filter fun i ↦ v ≤ l.getD i 0).card := by
          simpa using Finset.card_le_card hsub
        have hcard_ge1 :
            2 * j + 1 ≤ ((Finset.range l.length).filter fun i ↦ v ≤ l.getD i 0).card := by
          obtain ⟨m, hm⟩ := hge_odd; omega
        have hv_le : v ≤ l.getD (2 * j) 0 := by
          by_contra hlt
          have hsub2 : (Finset.range l.length).filter (fun i ↦ v ≤ l.getD i 0) ⊆
              Finset.range (2 * j) := by
            intro i hi; simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
            by_contra hge; have := hanti (show 2 * j ≤ i by omega); omega
          have hc2 := Finset.card_le_card hsub2
          rw [Finset.card_range] at hc2; omega
        have heq : l.getD (2 * j) 0 = v := le_antisymm (hanti (by omega)) hv_le
        rw [heq]
    exact ⟨⟨heven_mult, hstep, hne2⟩,
      (isSpecialTypeB_iff_pairedParity ν).mpr ⟨odd_two_mul_add_one n, heven_mult, hpair⟩⟩

/-- The Springer dual of a rigid special type-$C$ partition is rigid special of type $B_n$
(`prop:nilp-rigid-special-duality`(3)). -/
theorem springerDual_isRigidSpecialTypeB {n : ℕ} {μ : (2 * n).Partition}
    (hμ : μ.IsRigidSpecialTypeC) : μ.springerDual.IsRigidSpecialTypeB := by
  have hspC : μ.IsSpecialTypeC := hμ.2
  have hspB : μ.springerDual.IsSpecialTypeB := springerDual_isSpecialTypeB hspC
  have hblk := (isRigidSpecialTypeC_iff μ).mp hμ
  set d := fun i ↦ (μ.parts.sort (· ≥ ·)).getD i 0
  set f := fun i ↦ (μ.springerDual.parts.sort (· ≥ ·)).getD i 0
  have hf : ∀ i, f i = springerDualFun d i := springerDual_getD hspC
  have hstepC : ∀ i, d i ≤ d (i + 1) + 1 := hμ.1.2.1
  have hantiC : Antitone d := getD_sort_anti μ
  have hstepB : ∀ i, f i ≤ f (i + 1) + 1 := by
    intro i; rw [hf i, hf (i + 1)]
    have h1 := hstepC i; have h2 : d (i + 1) ≤ d i := hantiC (show i ≤ i + 1 by omega)
    have h3 : d (i + 2) ≤ d (i + 1) := hantiC (show i + 1 ≤ i + 2 by omega)
    have h4 : d (i + 1) ≤ d (i + 2) + 1 := hstepC (i + 1)
    rcases Nat.mod_two_eq_zero_or_one i with hi0 | hi1
    · rw [springerDualFun_even_val hi0, springerDualFun_odd_val (by omega)]
      have hpair_eq : d i = d (i + 1) := by
        by_contra hne
        have hpar : d i % 2 = d (i + 1) % 2 := by
          have := ((isSpecialTypeC_iff_pairedParity μ).mp hspC).2.2 (i / 2)
          rwa [show 2 * (i / 2) = i by omega] at this
        omega
      by_cases hdi0 : d i = 0
      · have hdi1 : d (i + 1) = 0 := by omega
        have hdi2 : d (i + 2) = 0 := by omega
        by_cases iz : i = 0
        · subst iz; simp [hdi0, hdi1, hdi2]
        · rw [ite_eq_right iz, hdi0, hdi1, hdi2]; split_ifs <;> omega
      · by_cases hdie : d i % 2 = 0
        · have hge4 : 4 ≤ μ.parts.count (d i) :=
            (hblk (d i) (by omega) (hantiC (Nat.zero_le i))).2.2 (Nat.even_iff.mpr hdie)
          have hfirst : (i = 0 ∨ d (i - 1) ≠ d i) → d (i + 1) = d (i + 2) := fun hfst ↦ by
            by_contra hne2
            have hsub : (Finset.range (μ.parts.sort (· ≥ ·)).length).filter (fun t ↦ d t = d i) ⊆
                {i, i + 1} := by
              intro t ht; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert,
                Finset.mem_singleton] at ht ⊢
              by_cases htl : t < i
              · rcases hfst with rfl | hne1
                · omega
                · have h1' : d (i - 1) ≤ d t := hantiC (by omega)
                  have h2' : d i ≤ d (i - 1) := hantiC (by omega); omega
              · by_cases htg : i + 2 ≤ t
                · have := hantiC htg; omega
                · omega
            have hc := Finset.card_le_card hsub
            rw [list_card_filter_getD_eq_count, count_sort_parts'] at hc
            have hc2 : ({i, i + 1} : Finset ℕ).card ≤ 2 := Finset.card_le_two
            omega
          by_cases iz : i = 0
          · subst iz
            have heq12 : d 1 = d 2 := hfirst (Or.inl rfl)
            rw [ite_eq_left rfl, ite_eq_left hdie, ite_eq_right (by omega),
              ite_eq_left heq12]; omega
          · rw [ite_eq_right iz, ite_eq_right (by omega : ¬ d i % 2 = 1),
              ite_eq_right (by omega : ¬ d (i + 1) % 2 = 1)]
            by_cases hprev : d (i - 1) % 2 = 0 ∧ d (i - 1) = d i
            · rw [ite_eq_left hprev]; split_ifs <;> omega
            · have heq12 : d (i + 1) = d (i + 2) := hfirst (Or.inr fun h ↦ hprev ⟨by omega, h⟩)
              rw [ite_eq_right hprev, ite_eq_left heq12]; omega
        · by_cases iz : i = 0
          · subst iz; rw [ite_eq_left rfl, ite_eq_right (by omega), ite_eq_left (by omega)]; omega
          · rw [ite_eq_right iz, ite_eq_left (by omega), ite_eq_left (by omega)]; omega
    · rw [springerDualFun_odd_val hi1, springerDualFun_even_val (by omega),
        ite_eq_right (by omega : ¬ i + 1 = 0)]
      split_ifs <;> omega
  refine ⟨⟨hspB.2.1, hstepB, ?_⟩, hspB⟩
  intro a hao hcnt2
  have ha_pos : 0 < a := by obtain ⟨m, rfl⟩ := hao; omega
  have ha_mod : a % 2 = 1 := Nat.odd_iff.mp hao
  by_cases had0 : a ≤ d 0
  · have hcnta : 2 ≤ μ.parts.count a := (hblk a ha_pos had0).2.1
    set M := max (μ.parts.sort (· ≥ ·)).length (μ.springerDual.parts.sort (· ≥ ·)).length + 1
    have hA_sub : (Finset.range M).filter (fun i ↦ d i = a) ⊆
        (Finset.range M).filter (fun i ↦ f i = a) := by
      intro i hi; simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
      refine ⟨hi.1, ?_⟩
      rw [hf i, springerDualFun_def, ite_eq_left (by omega), hi.2]
    have hex_lt : ∃ j, d j < a :=
      ⟨(μ.parts.sort (· ≥ ·)).length, by simp only [d]; rw [getD_eq_zero_of_le le_rfl]; omega⟩
    classical
    let j := Nat.find hex_lt
    have hj_lt : d j < a := Nat.find_spec hex_lt
    have hj_pos : 0 < j := Nat.pos_of_ne_zero fun hj0 ↦ by rw [hj0] at hj_lt; omega
    have hj_prev : a ≤ d (j - 1) := not_lt.mp (Nat.find_min hex_lt (by omega))
    have hj_step := hstepC (j - 1); rw [Nat.sub_add_cancel hj_pos] at hj_step
    have hdj : d j = a - 1 := by omega
    have hdj_prev : d (j - 1) = a := by omega
    have hj_even : j % 2 = 0 := by
      by_contra hj1
      have hp : d (j - 1) % 2 = d j % 2 := by
        have := ((isSpecialTypeC_iff_pairedParity μ).mp hspC).2.2 ((j - 1) / 2)
        rwa [show 2 * ((j - 1) / 2) = j - 1 by omega, show j - 1 + 1 = j by omega] at this
      omega
    have hfj : f j = a := by
      rw [hf j, springerDualFun_even_val hj_even, ite_eq_right (by omega : ¬ j = 0),
        ite_eq_right (by omega), ite_eq_right (fun h ↦ by omega)]
      omega
    have hj_lt_M : j < M := by
      have : j ≤ (μ.parts.sort (· ≥ ·)).length := Nat.find_min' hex_lt (by
        simp only [d]; rw [getD_eq_zero_of_le le_rfl]; omega)
      omega
    have hj_not : j ∉ (Finset.range M).filter (fun i ↦ d i = a) := by
      simp only [Finset.mem_filter]; omega
    have hss : insert j ((Finset.range M).filter fun i ↦ d i = a) ⊆
        (Finset.range M).filter fun i ↦ f i = a := by
      rw [Finset.insert_subset_iff]
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj_lt_M, hfj⟩, hA_sub⟩
    have hc := Finset.card_le_card hss
    rw [Finset.card_insert_of_notMem hj_not,
      count_eq_card_filter_getD μ ha_pos (by omega),
      count_eq_card_filter_getD μ.springerDual ha_pos (by omega)] at hc
    omega
  · have hfi_lt : ∀ i ≥ 1, f i < a := by
      intro i hi
      have h1 : f i ≤ f 1 := getD_sort_anti μ.springerDual hi
      have hf1 : f 1 ≤ d 0 := by
        rw [hf 1, springerDualFun_odd_val (by decide)]
        have := hantiC (show 0 ≤ 1 by omega)
        split_ifs <;> omega
      omega
    have hsub : (Finset.range (μ.springerDual.parts.sort (· ≥ ·)).length).filter
        (fun i ↦ f i = a) ⊆ {0} := by
      intro i hi; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton] at hi ⊢
      by_contra h0; have := hfi_lt i (by omega); omega
    have hc := Finset.card_le_card hsub
    rw [list_card_filter_getD_eq_count, count_sort_parts', Finset.card_singleton] at hc
    omega

/-- The inverse Springer dual of a rigid special type-$B$ partition is rigid special of type $C_n$
(`prop:nilp-rigid-special-duality`(4)). -/
theorem springerDualInv_isRigidSpecialTypeC {n : ℕ} {ν : (2 * n + 1).Partition}
    (hν : ν.IsRigidSpecialTypeB) : ν.springerDualInv.IsRigidSpecialTypeC := by
  have hspB : ν.IsSpecialTypeB := hν.2
  have hspC : ν.springerDualInv.IsSpecialTypeC := springerDualInv_isSpecialTypeC hspB
  obtain ⟨hk_odd, _, hblk⟩ := (isRigidSpecialTypeB_iff ν).mp hν
  set e := fun i ↦ (ν.parts.sort (· ≥ ·)).getD i 0
  set g := fun i ↦ (ν.springerDualInv.parts.sort (· ≥ ·)).getD i 0
  have hg : ∀ i, g i = springerDualInvFun e i := springerDualInv_getD hspB
  have hstepB : ∀ i, e i ≤ e (i + 1) + 1 := hν.1.2.1
  have hantiB : Antitone e := getD_sort_anti ν
  have hpairB := ((isSpecialTypeB_iff_pairedParity ν).mp hspB).2.2
  have hpair_eq : ∀ j ≥ 1, e (2 * j - 1) = e (2 * j) := fun j hj ↦ by
    have hp : e (2 * j - 1) % 2 = e (2 * j) % 2 := hpairB j hj
    have hs := hstepB (2 * j - 1); rw [show 2 * j - 1 + 1 = 2 * j by omega] at hs
    have ha := hantiB (show 2 * j - 1 ≤ 2 * j by omega); omega
  have hstepC : ∀ i, g i ≤ g (i + 1) + 1 := by
    intro i; rw [hg i, hg (i + 1)]
    have h1 := hstepB i; have h2 : e (i + 1) ≤ e i := hantiB (show i ≤ i + 1 by omega)
    have h3 : e (i + 2) ≤ e (i + 1) := hantiB (show i + 1 ≤ i + 2 by omega)
    have h4 : e (i + 1) ≤ e (i + 2) + 1 := hstepB (i + 1)
    rcases Nat.mod_two_eq_zero_or_one i with hi0 | hi1
    · rw [springerDualInvFun_def, ite_eq_left hi0,
        springerDualInvFun_def, ite_eq_right (by omega : ¬ (i + 1) % 2 = 0)]
      split_ifs <;> omega
    · rw [springerDualInvFun_def, ite_eq_right (by omega : ¬ i % 2 = 0),
        springerDualInvFun_def, ite_eq_left (by omega : (i + 1) % 2 = 0)]
      have heq : e i = e (i + 1) := by
        have := hpair_eq ((i + 1) / 2) (by omega)
        rwa [show 2 * ((i + 1) / 2) - 1 = i by omega,
          show 2 * ((i + 1) / 2) = i + 1 by omega] at this
      by_cases heie : e i % 2 = 0
      · split_ifs <;> omega
      · by_cases hlt0 : e i < e 0
        · have hge4 : 4 ≤ ν.parts.count (e i) :=
            (hblk (e i) (by omega) hlt0).2.2 (Nat.odd_iff.mpr (by omega))
          have hfirst : e (i - 1) ≠ e i → e (i + 1) = e (i + 2) := fun hne1 ↦ by
            by_contra hne2
            have hsub : (Finset.range (ν.parts.sort (· ≥ ·)).length).filter (fun t ↦ e t = e i) ⊆
                {i, i + 1} := by
              intro t ht; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert,
                Finset.mem_singleton] at ht ⊢
              by_cases htl : t < i
              · have := hantiB (show t ≤ i - 1 by omega); have := hantiB (Nat.sub_le i 1); omega
              · by_cases htg : i + 2 ≤ t
                · have := hantiB htg; omega
                · omega
            have hc := Finset.card_le_card hsub
            rw [list_card_filter_getD_eq_count, count_sort_parts'] at hc
            have hc2 : ({i, i + 1} : Finset ℕ).card ≤ 2 := Finset.card_le_two
            omega
          by_cases hprev : e (i - 1) = e i
          · split_ifs <;> omega
          · have := hfirst hprev; split_ifs <;> omega
        · have hprev : e (i - 1) = e i := by
            have := hantiB (Nat.zero_le (i - 1)); have := hantiB (Nat.sub_le i 1); omega
          split_ifs <;> omega
  refine ⟨⟨hspC.2.1, hstepC, ?_⟩, hspC⟩
  intro a hae hcnt2
  by_cases ha0 : a = 0
  · subst ha0
    rw [Multiset.count_eq_zero.mpr (fun h ↦ by have := ν.springerDualInv.parts_pos h; omega)]
      at hcnt2
    omega
  · have ha_pos : 0 < a := Nat.pos_of_ne_zero ha0
    have ha_mod : a % 2 = 0 := Nat.even_iff.mp hae
    by_cases hae0 : a < e 0
    · have hcnta : 2 ≤ ν.parts.count a := (hblk a ha_pos hae0).2.1
      set M := max (ν.parts.sort (· ≥ ·)).length (ν.springerDualInv.parts.sort (· ≥ ·)).length + 1
      have hA_sub : (Finset.range M).filter (fun i ↦ e i = a) ⊆
          (Finset.range M).filter (fun i ↦ g i = a) := by
        intro i hi; simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
        refine ⟨hi.1, ?_⟩
        rw [hg i, springerDualInvFun_def]; split_ifs <;> omega
      have hex_le : ∃ j, e j ≤ a :=
        ⟨(ν.parts.sort (· ≥ ·)).length, by simp only [e]; rw [getD_eq_zero_of_le le_rfl]; omega⟩
      classical
      let j := Nat.find hex_le
      have hj_le : e j ≤ a := Nat.find_spec hex_le
      have hj_pos : 0 < j := Nat.pos_of_ne_zero fun hj0 ↦ by rw [hj0] at hj_le; omega
      have hj_prev : a < e (j - 1) := not_le.mp (Nat.find_min hex_le (by omega))
      have hj_step := hstepB (j - 1); rw [Nat.sub_add_cancel hj_pos] at hj_step
      have hej : e j = a := by omega
      have hej_prev : e (j - 1) = a + 1 := by omega
      have hj_odd : (j - 1) % 2 = 0 := by
        by_contra h1
        have hp := hpair_eq (j / 2) (by omega)
        rw [show 2 * (j / 2) - 1 = j - 1 by omega, show 2 * (j / 2) = j by omega] at hp
        omega
      have hgj1 : g (j - 1) = a := by
        rw [hg (j - 1), springerDualInvFun_def, ite_eq_left hj_odd,
          ite_eq_right (by omega), ite_eq_right (by rw [Nat.sub_add_cancel hj_pos]; omega)]
        omega
      have hj1_lt_M : j - 1 < M := by
        have : j ≤ (ν.parts.sort (· ≥ ·)).length := Nat.find_min' hex_le (by
          simp only [e]; rw [getD_eq_zero_of_le le_rfl]; omega)
        omega
      have hj1_not : j - 1 ∉ (Finset.range M).filter (fun i ↦ e i = a) := by
        simp only [Finset.mem_filter]; omega
      have hss : insert (j - 1) ((Finset.range M).filter fun i ↦ e i = a) ⊆
          (Finset.range M).filter fun i ↦ g i = a := by
        rw [Finset.insert_subset_iff]
        exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj1_lt_M, hgj1⟩, hA_sub⟩
      have hc := Finset.card_le_card hss
      rw [Finset.card_insert_of_notMem hj1_not,
        count_eq_card_filter_getD ν ha_pos (by omega),
        count_eq_card_filter_getD ν.springerDualInv ha_pos (by omega)] at hc
      omega
    · have he0_odd : e 0 % 2 = 1 := Nat.odd_iff.mp hk_odd
      have hgi_lt : ∀ i, g i < a := fun i ↦ by
        rw [hg i, springerDualInvFun_def]
        have h1 : e i ≤ e 0 := hantiB (Nat.zero_le i)
        split_ifs <;> try omega
        · have : e i < e 0 := by
            have := hantiB (Nat.zero_le (i - 1)); have := hantiB (Nat.sub_le i 1); omega
          omega
      have hemp : (Finset.range (ν.springerDualInv.parts.sort (· ≥ ·)).length).filter
          (fun i ↦ g i = a) = ∅ := Finset.filter_eq_empty_iff.mpr fun i _ ↦ (hgi_lt i).ne
      have hc := congrArg Finset.card hemp
      rw [list_card_filter_getD_eq_count, count_sort_parts', Finset.card_empty] at hc
      omega

/-- **Springer duality bijection on rigid special partitions** (`prop:nilp-rigid-special-duality`,
`rigid-special-under-Springer-dual`). -/
@[expose] noncomputable def springerDualRigidSpecialEquiv (n : ℕ) :
    {μ : (2 * n).Partition // μ.IsRigidSpecialTypeC} ≃
      {ν : (2 * n + 1).Partition // ν.IsRigidSpecialTypeB} where
  toFun μ := ⟨μ.val.springerDual, springerDual_isRigidSpecialTypeB μ.property⟩
  invFun ν := ⟨ν.val.springerDualInv, springerDualInv_isRigidSpecialTypeC ν.property⟩
  left_inv μ := Subtype.ext (springerDual_leftInverse μ.property.2)
  right_inv ν := Subtype.ext (springerDual_rightInverse ν.property.2)

@[simp]
theorem springerDualRigidSpecialEquiv_apply {n : ℕ}
    (μ : {μ : (2 * n).Partition // μ.IsRigidSpecialTypeC}) :
    (springerDualRigidSpecialEquiv n μ).val = μ.val.springerDual := rfl

@[simp]
theorem springerDualRigidSpecialEquiv_symm_apply {n : ℕ}
    (ν : {ν : (2 * n + 1).Partition // ν.IsRigidSpecialTypeB}) :
    ((springerDualRigidSpecialEquiv n).symm ν).val = ν.val.springerDualInv := rfl

/-- **Canonical quotient of a rigid special type-$C$ orbit** (`prop:nilp-rigid-special-quotient`,
`canonical-quotient-rigid-special`): `q_C(μ) = |distinctEvenParts μ|`. -/
theorem lusztigQuotientRankC_of_isRigidSpecialTypeC {n : ℕ} {μ : (2 * n).Partition}
    (hμ : μ.IsRigidSpecialTypeC) :
    μ.lusztigQuotientRankC = μ.distinctEvenParts.card := by
  have hblk := (isRigidSpecialTypeC_iff μ).mp hμ
  rw [lusztigQuotientRankC_eq_interval_card μ hμ.2]
  have hSodd : μ.evenPartsOddMult = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]; intro e he
    rw [mem_evenPartsOddMult] at he
    have hev : Even (μ.parts.count e) :=
      (hblk e (μ.parts_pos he.1) (le_head_of_mem_parts μ he.1)).1
    exact (Nat.not_odd_iff_even.mpr hev) he.2.2
  have hSeven : μ.evenPartsEvenMult = μ.distinctEvenParts := by
    ext e; simp only [mem_evenPartsEvenMult, mem_distinctEvenParts]
    exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩,
      fun ⟨h1, h2⟩ ↦ ⟨h1, h2, (hblk e (μ.parts_pos h1) (le_head_of_mem_parts μ h1)).1⟩⟩
  rw [hSodd, hSeven]; simp

/-- For a rigid special type-$C$ orbit, `adjointComponentRankC = distinctEvenParts.card`,
giving `π_1(O) = A(O) = Ā(O)`. -/
theorem adjointComponentRankC_of_isRigidSpecialTypeC {n : ℕ} {μ : (2 * n).Partition}
    (hμ : μ.IsRigidSpecialTypeC) :
    μ.adjointComponentRankC = μ.distinctEvenParts.card := by
  have hblk := (isRigidSpecialTypeC_iff μ).mp hμ
  rw [adjointComponentRankC_def]
  have hve : μ.IsVeryEven := fun a _ ↦ by
    by_cases hmem : a ∈ μ.parts
    · exact (hblk a (μ.parts_pos hmem) (le_head_of_mem_parts μ hmem)).1
    · rw [Multiset.count_eq_zero.mpr hmem]; exact Even.zero
  rw [ite_eq_left hve]

/-- **Canonical quotient of a rigid special type-$B$ orbit** (`prop:nilp-rigid-special-quotient`,
`canonical-quotient-rigid-special`): `q_B(ν) = |distinctOddParts ν| - 1`. -/
theorem lusztigQuotientRankB_of_isRigidSpecialTypeB {n : ℕ} {ν : (2 * n + 1).Partition}
    (hν : ν.IsRigidSpecialTypeB) :
    ν.lusztigQuotientRankB = ν.distinctOddParts.card - 1 := by
  obtain ⟨hk_odd, hk_cnt_odd, hblk⟩ := (isRigidSpecialTypeB_iff ν).mp hν
  set k := (ν.parts.sort (· ≥ ·)).getD 0 0
  have hk_mem : k ∈ ν.parts := Multiset.count_pos.mp (by obtain ⟨m, hm⟩ := hk_cnt_odd; omega)
  rw [lusztigQuotientRankB_eq_interval_card ν hν.2]
  have hSodd : ν.oddPartsOddMult = {k} := by
    ext o; simp only [mem_oddPartsOddMult, Finset.mem_singleton]
    constructor
    · rintro ⟨hm, _, hoc⟩
      rcases eq_or_lt_of_le (le_head_of_mem_parts ν hm) with rfl | hlt
      · rfl
      · exact ((Nat.not_odd_iff_even.mpr (hblk o (ν.parts_pos hm) hlt).1) hoc).elim
    · rintro rfl; exact ⟨hk_mem, hk_odd, hk_cnt_odd⟩
  have hSeven : ν.oddPartsEvenMult = ν.distinctOddParts.erase k := by
    ext o; simp only [mem_oddPartsEvenMult, Finset.mem_erase, mem_distinctOddParts]
    constructor
    · rintro ⟨hm, ho, hec⟩
      refine ⟨fun h ↦ by subst h; exact (Nat.not_odd_iff_even.mpr hec) hk_cnt_odd, hm, ho⟩
    · rintro ⟨hne, hm, ho⟩
      exact ⟨hm, ho, (hblk o (ν.parts_pos hm) (lt_of_le_of_ne (le_head_of_mem_parts ν hm) hne)).1⟩
  have hfilt : (ν.oddPartsEvenMult.filter fun o ↦ Odd (ν.oddPartsOddMult.filter (o < ·)).card) =
      ν.oddPartsEvenMult := by
    refine Finset.filter_eq_self.mpr fun o ho ↦ ?_
    rw [hSeven, Finset.mem_erase] at ho
    have hlt : o < k := lt_of_le_of_ne (le_head_of_mem_parts ν ((mem_distinctOddParts ν).mp ho.2).1)
      ho.1
    rw [hSodd, Finset.filter_singleton, ite_eq_left hlt, Finset.card_singleton]
    exact odd_one
  rw [hfilt, hSodd, Finset.card_singleton, hSeven,
    Finset.card_erase_of_mem ((mem_distinctOddParts ν).mpr ⟨hk_mem, hk_odd⟩)]
  simp

/-- A rigid special type-$B$ orbit of positive rank (`n ≥ 1`) is never rather odd
(`prop:nilp-rigid-special-quotient`), so `π_1(O) = A(O) = Ā(O)`. -/
theorem not_isRatherOdd_of_isRigidSpecialTypeB_of_pos {n : ℕ} (hn : 1 ≤ n)
    {ν : (2 * n + 1).Partition} (hν : ν.IsRigidSpecialTypeB) : ¬ ν.IsRatherOdd := by
  intro hro
  obtain ⟨_, hk_cnt_odd, hblk⟩ := (isRigidSpecialTypeB_iff ν).mp hν
  set k := (ν.parts.sort (· ≥ ·)).getD 0 0
  by_cases hk1 : k = 1
  · have h1mem : 1 ∈ ν.parts := by
      have hk_mem : k ∈ ν.parts := Multiset.count_pos.mp (by obtain ⟨m, hm⟩ := hk_cnt_odd; omega)
      rwa [hk1] at hk_mem
    have hcnt1 : ν.parts.count 1 ≤ 1 := hro 1 odd_one
    have hall1 : ∀ x ∈ ν.parts, x = 1 := fun x hx ↦ by
      have hpos := ν.parts_pos hx
      have hle := le_head_of_mem_parts ν hx; omega
    have hsum : ν.parts.sum = ν.parts.count 1 := by
      have hrep : ν.parts = Multiset.replicate (ν.parts.count 1) 1 := by
        ext x; rw [Multiset.count_replicate]
        by_cases hx : x = 1
        · subst hx; simp
        · rw [ite_eq_right (Ne.symm hx), Multiset.count_eq_zero.mpr (fun hm ↦ hx (hall1 x hm))]
      conv_lhs => rw [hrep]; simp
    rw [ν.parts_sum] at hsum; omega
  · have hk_pos : 0 < k := by
      have hk_mem : k ∈ ν.parts := Multiset.count_pos.mp (by obtain ⟨m, hm⟩ := hk_cnt_odd; omega)
      exact ν.parts_pos hk_mem
    have hge4 : 4 ≤ ν.parts.count 1 := (hblk 1 le_rfl (by omega)).2.2 odd_one
    have hcnt1 : ν.parts.count 1 ≤ 1 := hro 1 odd_one
    omega

end Nat.Partition
