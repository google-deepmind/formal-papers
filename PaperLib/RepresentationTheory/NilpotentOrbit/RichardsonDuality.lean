/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.NilpotentOrbit.Richardson

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Richardson Polarization Lifting and Springer Duality Bijection

This module proves that every Richardson partition in type $C_n$ or $B_n$ arises as the
$\varepsilon$-collapse of a pre-collapse polarization partition
(`exists_polarizationC_of_isRichardsonTypeC`, `exists_polarizationB_of_isRichardsonTypeB`), and
deduces that Springer duality restricts to a bijection `springerDualRichardsonEquiv` between
Richardson partitions of types $C_n$ and $B_n$.

Declarations live in `Nat.Partition` to provide dot-notation extensions alongside the rest of
`PaperLib.RepresentationTheory.NilpotentOrbit`.

## Main declarations

- `Nat.Partition.exists_polarizationC_of_isRichardsonTypeC`
- `Nat.Partition.exists_polarizationB_of_isRichardsonTypeB`
- `Nat.Partition.springerDual_isRichardsonTypeB`
- `Nat.Partition.springerDualInv_isRichardsonTypeC`
- `Nat.Partition.springerDualRichardsonEquiv`
-/

public section

namespace Nat.Partition

private lemma getD_eq_getElem'' {l : List ℕ} {i : ℕ} (hi : i < l.length) :
    l.getD i 0 = l[i] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

private lemma getD_eq_zero_of_le' {l : List ℕ} {i : ℕ} (hi : l.length ≤ i) :
    l.getD i 0 = 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hi]

private lemma getD_sort_anti' {n : ℕ} (μ : n.Partition) {i j : ℕ} (hij : i ≤ j) :
    (μ.parts.sort (· ≥ ·)).getD j 0 ≤ (μ.parts.sort (· ≥ ·)).getD i 0 := by
  set l := μ.parts.sort (· ≥ ·)
  have hsort : l.SortedGE := (Multiset.pairwise_sort μ.parts (· ≥ ·)).sortedGE
  by_cases hj : j < l.length
  · have hi : i < l.length := lt_of_le_of_lt hij hj
    rw [getD_eq_getElem'' hi, getD_eq_getElem'' hj]
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact (List.pairwise_iff_getElem.mp hsort.pairwise) i j hi hj hlt
  · rw [getD_eq_zero_of_le' (not_lt.mp hj)]; exact Nat.zero_le _

private lemma count_eq_card_filter_getD' {n : ℕ} (μ : n.Partition) {a M : ℕ}
    (ha : 0 < a) (hM : (μ.parts.sort (· ≥ ·)).length ≤ M) :
    ((Finset.range M).filter fun i ↦ (μ.parts.sort (· ≥ ·)).getD i 0 = a).card =
      μ.parts.count a := by
  set l := μ.parts.sort (· ≥ ·)
  have hEq : (Finset.range M).filter (fun i ↦ l.getD i 0 = a) =
      (Finset.range l.length).filter (fun i ↦ l.getD i 0 = a) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨_, hget⟩
      have hi : i < l.length := by
        by_contra hge; rw [getD_eq_zero_of_le' (not_lt.mp hge)] at hget; omega
      exact ⟨hi, hget⟩
    · rintro ⟨hi, hget⟩; exact ⟨lt_of_lt_of_le hi hM, hget⟩
  rw [hEq]
  have hcnt : ∀ l : List ℕ,
      ((Finset.range l.length).filter fun i ↦ l.getD i 0 = a).card = l.count a := by
    intro l; induction l with
    | nil => simp
    | cons x t ih =>
      rw [List.length_cons, List.count_cons, Finset.range_add_one', Finset.filter_insert]
      have hshift :
          ((Finset.range t.length).map ⟨Nat.succ, Nat.succ_injective⟩).filter
            (fun i ↦ (x :: t).getD i 0 = a) =
          ((Finset.range t.length).filter (fun i ↦ t.getD i 0 = a)).map
            ⟨Nat.succ, Nat.succ_injective⟩ := by
        ext y; simp only [Finset.mem_filter, Finset.mem_map, Function.Embedding.coeFn_mk]
        constructor
        · rintro ⟨⟨k, hk, rfl⟩, hget⟩; exact ⟨k, ⟨hk, by simpa using hget⟩, rfl⟩
        · rintro ⟨k, ⟨hk, hget⟩, rfl⟩; exact ⟨⟨k, hk, rfl⟩, by simpa using hget⟩
      rw [hshift, List.getD_cons_zero]
      by_cases hxa : x = a
      · rw [ite_eq_left hxa, beq_iff_eq.mpr hxa, Finset.card_insert_of_notMem (by simp),
          Finset.card_map, ih]; simp
      · rw [ite_eq_right hxa, beq_eq_false_iff_ne.mpr hxa, Finset.card_map, ih]; simp
  rw [hcnt l]
  simpa only [l, Multiset.coe_count] using
    congrArg (Multiset.count a) (Multiset.sort_eq μ.parts (· ≥ ·))

private lemma sum_take_range' (l : List ℕ) (m : ℕ) :
    (l.take m).sum = ∑ i ∈ Finset.range m, l.getD i 0 := by
  induction m generalizing l with
  | zero => simp
  | succ m ih =>
    cases l with
    | nil => simp
    | cons a t =>
      rw [List.take_succ_cons, List.sum_cons, ih, Finset.sum_range_succ']; simp [add_comm]

private lemma partition_ext_getD' {n : ℕ} {μ ν : n.Partition}
    (h : ∀ i, (μ.parts.sort (· ≥ ·)).getD i 0 = (ν.parts.sort (· ≥ ·)).getD i 0) : μ = ν := by
  ext a
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · rw [Multiset.count_eq_zero.mpr (fun h0 ↦ by have := μ.parts_pos h0; omega),
      Multiset.count_eq_zero.mpr (fun h0 ↦ by have := ν.parts_pos h0; omega)]
  · set M := max (μ.parts.sort (· ≥ ·)).length (ν.parts.sort (· ≥ ·)).length
    rw [← count_eq_card_filter_getD' μ ha (le_max_left _ (ν.parts.sort (· ≥ ·)).length),
      ← count_eq_card_filter_getD' ν ha (le_max_right (μ.parts.sort (· ≥ ·)).length _)]
    congr 1; ext i; simp only [Finset.mem_filter, h i]

private lemma card_filter_even_of_pairs'' (m : ℕ) (P : ℕ → Prop) [DecidablePred P]
    (hpair : ∀ j < m, P (2 * j) ↔ P (2 * j + 1)) :
    Even ((Finset.range (2 * m)).filter P).card := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hih := ih fun j hj ↦ hpair j (Nat.lt_succ_of_lt hj)
    have hsplit : Finset.range (2 * (m + 1)) =
        insert (2 * m + 1) (insert (2 * m) (Finset.range (2 * m))) := by
      rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Finset.range_add_one,
        Finset.range_add_one]
    rw [hsplit, Finset.filter_insert, Finset.filter_insert]
    have hnot1 : 2 * m ∉ (Finset.range (2 * m)).filter P := by simp
    have hnot2 : 2 * m + 1 ∉ insert (2 * m) ((Finset.range (2 * m)).filter P) := by simp
    by_cases h0 : P (2 * m)
    · have h1 : P (2 * m + 1) := (hpair m (Nat.lt_succ_self m)).mp h0
      rw [ite_eq_left h0, ite_eq_left h1, Finset.card_insert_of_notMem hnot2,
        Finset.card_insert_of_notMem hnot1]
      obtain ⟨k, hk⟩ := hih; exact ⟨k + 1, by omega⟩
    · have h1 : ¬ P (2 * m + 1) := mt (hpair m (Nat.lt_succ_self m)).mpr h0
      rw [ite_eq_right h0, ite_eq_right h1]; exact hih

private lemma filter_ne_zero_getD_of_sortedGE' {l : List ℕ} (hsort : l.SortedGE) (i : ℕ) :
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

/-- Every Richardson partition `μ` of type $C_n$ is the $C$-collapse of a type-$C_n$ pre-collapse
polarization partition `μ'`. -/
theorem exists_polarizationC_of_isRichardsonTypeC {n : ℕ} {μ : (2 * n).Partition}
    (hμ : μ.IsRichardsonTypeC) :
    ∃ (k : ℕ) (μ' : (2 * n).Partition),
      μ'.IsPolarizationC k ∧ μ'.cCollapse (even_two_mul n) = μ := by
  have hsp : μ.IsSpecialTypeC := hμ.isSpecialTypeC
  obtain ⟨hodd_mult, k₀, hsuf₀, hpair₀, hgap₀⟩ := hμ
  classical
  set l := μ.parts.sort (· ≥ ·)
  have hex : ∃ k, (∀ i ≥ 2 * k, l.getD i 0 % 2 = 0) ∧
      (∀ j < k, l.getD (2 * j) 0 % 2 = l.getD (2 * j + 1) 0 % 2) ∧
      (∀ j, j + 1 < k → l.getD (2 * j + 1) 0 % 2 = 0 → l.getD (2 * j + 2) 0 % 2 = 0 →
        l.getD (2 * j + 2) 0 + 2 ≤ l.getD (2 * j + 1) 0) :=
    ⟨k₀, hsuf₀, hpair₀, hgap₀⟩
  let k := Nat.find hex
  have hspec := Nat.find_spec hex
  have hsuf : ∀ i ≥ 2 * k, l.getD i 0 % 2 = 0 := hspec.1
  have hpair : ∀ j < k, l.getD (2 * j) 0 % 2 = l.getD (2 * j + 1) 0 % 2 := hspec.2.1
  have hgap : ∀ j, j + 1 < k → l.getD (2 * j + 1) 0 % 2 = 0 → l.getD (2 * j + 2) 0 % 2 = 0 →
      l.getD (2 * j + 2) 0 + 2 ≤ l.getD (2 * j + 1) 0 := hspec.2.2
  have hanti : ∀ {a b}, a ≤ b → l.getD b 0 ≤ l.getD a 0 := fun hab ↦ getD_sort_anti' μ hab
  have hlast_odd : k > 0 → l.getD (2 * k - 1) 0 % 2 = 1 := by
    intro hk_pos
    by_contra hne
    have hev1 : l.getD (2 * k - 1) 0 % 2 = 0 := by omega
    have hev0 : l.getD (2 * (k - 1)) 0 % 2 = 0 := by
      have hp := hpair (k - 1) (by omega)
      rw [show 2 * (k - 1) + 1 = 2 * k - 1 by omega] at hp; omega
    have hlt := Nat.find_min hex (show k - 1 < k by omega)
    exact hlt ⟨fun i hi ↦ by
      have hi_split : i = 2 * (k - 1) ∨ i = 2 * k - 1 ∨ 2 * k ≤ i := by omega
      rcases hi_split with rfl | rfl | hi'
      · exact hev0
      · exact hev1
      · exact hsuf i hi',
      fun j hj ↦ hpair j (by omega),
      fun j hj ↦ hgap j (by omega)⟩
  have hpos_pre : ∀ i < 2 * k, 0 < l.getD i 0 := fun i hi ↦ by
    have hk_pos : 0 < k := by omega
    have h1 : l.getD (2 * k - 1) 0 ≤ l.getD i 0 := hanti (by omega)
    have h2 := hlast_odd hk_pos; omega
  let g : ℕ → ℕ := fun i ↦
    if i < 2 * k ∧ l.getD i 0 % 2 = 0 then
      if i % 2 = 0 then l.getD i 0 + 1 else l.getD i 0 - 1
    else l.getD i 0
  have hg_pos : ∀ i < l.length, 0 < g i := by
    intro i hi
    have hli : 0 < l.getD i 0 := by
      rw [getD_eq_getElem'' hi]
      exact μ.parts_pos ((Multiset.mem_sort (· ≥ ·)).mp (List.getElem_mem hi))
    dsimp only [g]
    by_cases hc : i < 2 * k ∧ l.getD i 0 % 2 = 0
    · rw [ite_eq_left hc]; have hevi := hc.2; split_ifs <;> omega
    · rw [ite_eq_right hc]; exact hli
  have hg_zero : ∀ i ≥ l.length, g i = 0 := by
    intro i hi
    have hk_le : 2 * k ≤ l.length := by
      by_contra hlt; have := hpos_pre l.length (by omega)
      rw [getD_eq_zero_of_le' le_rfl] at this; omega
    have hnc : ¬ (i < 2 * k ∧ l.getD i 0 % 2 = 0) := by omega
    have h0 : l.getD i 0 = 0 := getD_eq_zero_of_le' hi
    dsimp only [g]; rw [ite_eq_right hnc, h0]
  have hg_anti : ∀ i, g (i + 1) ≤ g i := by
    intro i
    have hle : l.getD (i + 1) 0 ≤ l.getD i 0 := hanti (Nat.le_succ i)
    dsimp only [g]
    rcases Nat.mod_two_eq_zero_or_one i with hi0 | hi1
    · rw [ite_eq_left hi0, ite_eq_right (by omega : ¬ (i + 1) % 2 = 0)]
      by_cases hc1 : i < 2 * k ∧ l.getD i 0 % 2 = 0
      · rw [ite_eq_left hc1]
        by_cases hc2 : i + 1 < 2 * k ∧ l.getD (i + 1) 0 % 2 = 0
        · rw [ite_eq_left hc2]; omega
        · rw [ite_eq_right hc2]; omega
      · rw [ite_eq_right hc1]
        have hnc2 : ¬ (i + 1 < 2 * k ∧ l.getD (i + 1) 0 % 2 = 0) := fun hc2 ↦ by
          have hp := hpair (i / 2) (by omega)
          rw [show 2 * (i / 2) = i by omega] at hp
          exact hc1 ⟨by omega, by omega⟩
        rw [ite_eq_right hnc2]; exact hle
    · rw [ite_eq_right (by omega : ¬ i % 2 = 0), ite_eq_left (by omega : (i + 1) % 2 = 0)]
      by_cases hc1 : i < 2 * k ∧ l.getD i 0 % 2 = 0
      · rw [ite_eq_left hc1]
        by_cases hc2 : i + 1 < 2 * k ∧ l.getD (i + 1) 0 % 2 = 0
        · rw [ite_eq_left hc2]
          have hj : i / 2 + 1 < k := by omega
          have h1' : l.getD (2 * (i / 2) + 1) 0 % 2 = 0 := by
            rw [show 2 * (i / 2) + 1 = i by omega]; exact hc1.2
          have h2' : l.getD (2 * (i / 2) + 2) 0 % 2 = 0 := by
            rw [show 2 * (i / 2) + 2 = i + 1 by omega]; exact hc2.2
          have hgp := hgap (i / 2) hj h1' h2'
          rw [show 2 * (i / 2) + 1 = i by omega, show 2 * (i / 2) + 2 = i + 1 by omega] at hgp
          omega
        · rw [ite_eq_right hc2]
          by_cases hlt : i + 1 < 2 * k
          · have hodd_n : ¬ l.getD (i + 1) 0 % 2 = 0 := fun hev ↦ hc2 ⟨hlt, hev⟩
            have hevi := hc1.2
            omega
          · have hlo := hlast_odd (by omega)
            have hieq : 2 * k - 1 = i := by omega
            rw [hieq] at hlo
            have hevi := hc1.2; omega
      · rw [ite_eq_right hc1]
        by_cases hc2 : i + 1 < 2 * k ∧ l.getD (i + 1) 0 % 2 = 0
        · rw [ite_eq_left hc2]
          have hodd_i : ¬ l.getD i 0 % 2 = 0 := fun hev ↦ hc1 ⟨by omega, hev⟩
          have hev_i1 := hc2.2
          omega
        · rw [ite_eq_right hc2]; exact hle
  let xs : List ℕ := List.ofFn fun i : Fin l.length ↦ g i
  have hxs_pos : ∀ x ∈ xs, 0 < x := fun x hx ↦ by
    obtain ⟨⟨i, hi⟩, rfl⟩ := List.mem_ofFn.mp hx; exact hg_pos i hi
  have hxs_sort : xs.SortedGE := by
    rw [List.sortedGE_iff_pairwise, List.pairwise_iff_getElem]
    intro i j hi hj hij; simp only [xs, List.getElem_ofFn]
    have hrec : ∀ d, g (i + d) ≤ g i := fun d ↦ by
      induction d with | zero => exact le_rfl | succ d ihd => exact le_trans (hg_anti (i + d)) ihd
    simpa [Nat.add_sub_cancel' (le_of_lt hij)] using hrec (j - i)
  have hxs_sum : xs.sum = 2 * n := by
    have hsum_pair : ∀ j, g (2 * j) + g (2 * j + 1) = l.getD (2 * j) 0 + l.getD (2 * j + 1) 0 := by
      intro j; dsimp only [g]
      rw [ite_eq_left (by omega : (2 * j) % 2 = 0),
        ite_eq_right (by omega : ¬ (2 * j + 1) % 2 = 0)]
      by_cases hjk : j < k
      · have hp := hpair j hjk
        have hpos1 := hpos_pre (2 * j + 1) (by omega)
        by_cases hev : l.getD (2 * j) 0 % 2 = 0
        · rw [ite_eq_left ⟨by omega, hev⟩, ite_eq_left ⟨by omega, by omega⟩]; omega
        · rw [ite_eq_right (fun hc ↦ hev hc.2),
            ite_eq_right (by omega : ¬ (2 * j + 1 < 2 * k ∧ _))]
      · rw [ite_eq_right (by omega : ¬ (2 * j < 2 * k ∧ _)),
          ite_eq_right (by omega : ¬ (2 * j + 1 < 2 * k ∧ _))]
    have hsum_even : ∀ M, (∑ i ∈ Finset.range (2 * M), g i) =
        ∑ i ∈ Finset.range (2 * M), l.getD i 0 := fun M ↦ by
      induction M with
      | zero => simp
      | succ M ih =>
        rw [show 2 * (M + 1) = (2 * M + 1) + 1 by omega,
          Finset.sum_range_succ, Finset.sum_range_succ,
          Finset.sum_range_succ, Finset.sum_range_succ, ih, add_assoc, add_assoc, hsum_pair M]
    have h1 : xs.sum = ∑ i ∈ Finset.range (2 * l.length), g i := by
      have hlen : xs.sum = ∑ i ∈ Finset.range l.length, g i := by
        have hxs_len : xs.length ≤ l.length := by simp [xs]
        rw [← List.take_of_length_le hxs_len, sum_take_range' xs l.length]
        apply Finset.sum_congr rfl; intro i hi
        rw [Finset.mem_range] at hi; rw [getD_eq_getElem'' (by simp [xs, hi])]; simp [xs]
      rw [hlen, ← Finset.sum_subset (Finset.range_mono (by omega : l.length ≤ 2 * l.length))]
      intro i _ hi; rw [Finset.mem_range] at hi; exact hg_zero i (not_lt.mp hi)
    rw [h1, hsum_even l.length, ← sum_take_range' l (2 * l.length),
      List.take_of_length_le (by omega), ← Multiset.sum_coe, Multiset.sort_eq, μ.parts_sum]
  let μ' : (2 * n).Partition := ofList xs hxs_sum
  have hμ'_sort : μ'.parts.sort (· ≥ ·) = xs :=
    sort_ofList_of_sortedGE_pos xs hxs_pos hxs_sort hxs_sum
  have hμ'_getD : ∀ i, (μ'.parts.sort (· ≥ ·)).getD i 0 = g i := fun i ↦ by
    rw [hμ'_sort]
    by_cases hi : i < l.length
    · rw [getD_eq_getElem'' (by simp [xs, hi])]; simp [xs]
    · rw [getD_eq_zero_of_le' (by simp [xs]; omega), hg_zero i (not_lt.mp hi)]
  have hpol : μ'.IsPolarizationC k := by
    constructor
    · intro i hi; rw [hμ'_getD i]; dsimp only [g]
      have hposi := hpos_pre i hi
      by_cases hc : i < 2 * k ∧ l.getD i 0 % 2 = 0
      · rw [ite_eq_left hc]; have hevi := hc.2; split_ifs <;> omega
      · rw [ite_eq_right hc]
        have hnot0 : ¬ l.getD i 0 % 2 = 0 := fun h0 ↦ hc ⟨hi, h0⟩
        omega
    · intro i hi; rw [hμ'_getD i]; dsimp only [g]; rw [ite_eq_right (by omega)]; exact hsuf i hi
  refine ⟨k, μ', hpol, ?_⟩
  apply partition_ext_getD'
  intro i
  rw [cCollapse_of_isPolarizationC_getD hpol i, hμ'_getD (2 * (i / 2)),
    hμ'_getD (2 * (i / 2) + 1), hμ'_getD i]
  change (if i < 2 * k ∧ g (2 * (i / 2) + 1) < g (2 * (i / 2)) then
      if i % 2 = 0 then g i - 1 else g i + 1
    else g i) = l.getD i 0
  by_cases hik : i < 2 * k
  · have hp := hpair (i / 2) (by omega)
    have hle := hanti (show 2 * (i / 2) ≤ 2 * (i / 2) + 1 by omega)
    have hpos1 := hpos_pre (2 * (i / 2) + 1) (by omega)
    by_cases hev : l.getD (2 * (i / 2)) 0 % 2 = 0
    · have hev1 : l.getD (2 * (i / 2) + 1) 0 % 2 = 0 := by omega
      have hg0 : g (2 * (i / 2)) = l.getD (2 * (i / 2)) 0 + 1 := by
        dsimp only [g]; rw [ite_eq_left ⟨by omega, hev⟩, ite_eq_left (by omega)]
      have hg1 : g (2 * (i / 2) + 1) = l.getD (2 * (i / 2) + 1) 0 - 1 := by
        dsimp only [g]; rw [ite_eq_left ⟨by omega, hev1⟩, ite_eq_right (by omega)]
      have hev_i : l.getD i 0 % 2 = 0 := by
        have hi_sp : i = 2 * (i / 2) ∨ i = 2 * (i / 2) + 1 := by omega
        rcases hi_sp with hi_eq | hi_eq <;> rw [hi_eq] <;> omega
      have hcond : i < 2 * k ∧ g (2 * (i / 2) + 1) < g (2 * (i / 2)) := by
        refine ⟨hik, ?_⟩; rw [hg0, hg1]; omega
      rw [ite_eq_left hcond]
      have hi_sp : i = 2 * (i / 2) ∨ i = 2 * (i / 2) + 1 := by omega
      rcases hi_sp with hi_eq | hi_eq
      · rw [ite_eq_left (by omega : i % 2 = 0), hi_eq, hg0]; omega
      · rw [ite_eq_right (by omega : ¬ i % 2 = 0), hi_eq, hg1]; omega
    · have heq_odd : l.getD (2 * (i / 2)) 0 = l.getD (2 * (i / 2) + 1) 0 := by
        have hodd_pair : ∀ j, l.getD (2 * j) 0 % 2 = 1 →
            l.getD (2 * j) 0 = l.getD (2 * j + 1) 0 := by
          intro j; induction j using Nat.strong_induction_on with
          | ind j ihj =>
            intro h1; set v := l.getD (2 * j) 0; have hv : 0 < v := by omega
            have hpre : Even ((Finset.range (2 * j)).filter fun t ↦ l.getD t 0 = v).card :=
              card_filter_even_of_pairs'' j (fun t ↦ l.getD t 0 = v) fun t ht ↦ by
                have hpt := ((isSpecialTypeC_iff_pairedParity μ).mp hsp).2.2 t
                exact ⟨fun h' ↦ by rw [← ihj t ht (h'.symm ▸ h1), h'],
                  fun h' ↦ by rw [ihj t ht (by rw [hpt, h']; exact h1), h']⟩
            have htot : Even ((Finset.range (max (2 * j + 2) l.length)).filter
                fun t ↦ l.getD t 0 = v).card := by
              rw [count_eq_card_filter_getD' μ hv (le_max_right (2 * j + 2) _)]
              exact hodd_mult v (Nat.odd_iff.mpr h1)
            by_contra hne
            have hlt_v : l.getD (2 * j + 1) 0 < v :=
              lt_of_le_of_ne (hanti (by omega)) (Ne.symm hne)
            have hEq : (Finset.range (max (2 * j + 2) l.length)).filter
                (fun t ↦ l.getD t 0 = v) =
                insert (2 * j) ((Finset.range (2 * j)).filter (fun t ↦ l.getD t 0 = v)) := by
              ext t; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert]
              constructor
              · rintro ⟨_, htv⟩
                by_cases ht : t < 2 * j
                · exact Or.inr ⟨ht, htv⟩
                · by_cases ht' : t = 2 * j
                  · exact Or.inl ht'
                  · have := hanti (show 2 * j + 1 ≤ t by omega); omega
              · rintro (rfl | ⟨ht, htv⟩)
                · exact ⟨lt_of_lt_of_le (by omega) (le_max_left _ l.length), rfl⟩
                · exact ⟨lt_of_lt_of_le (by omega) (le_max_left _ l.length), htv⟩
            rw [hEq, Finset.card_insert_of_notMem (by simp)] at htot
            obtain ⟨r1, hr1⟩ := hpre; obtain ⟨r2, hr2⟩ := htot; omega
        exact hodd_pair (i / 2) (by omega)
      have hg0 : g (2 * (i / 2)) = l.getD (2 * (i / 2)) 0 := by
        dsimp only [g]; rw [ite_eq_right (fun hc ↦ hev hc.2)]
      have hg1 : g (2 * (i / 2) + 1) = l.getD (2 * (i / 2) + 1) 0 := by
        dsimp only [g]; rw [ite_eq_right (by omega : ¬ (2 * (i / 2) + 1 < 2 * k ∧ _))]
      have hnot_i : ¬ (i < 2 * k ∧ l.getD i 0 % 2 = 0) := by
        have hi_sp : i = 2 * (i / 2) ∨ i = 2 * (i / 2) + 1 := by omega
        rcases hi_sp with hi_eq | hi_eq <;> rw [hi_eq] <;> omega
      rw [hg0, hg1, ite_eq_right (fun hc ↦ by omega)]
      dsimp only [g]; rw [ite_eq_right hnot_i]
  · rw [ite_eq_right (by omega)]; dsimp only [g]; rw [ite_eq_right (by omega)]

/-- Every Richardson partition `ν` of type $B_n$ is the $B$-collapse of a type-$B_n$ pre-collapse
polarization partition `ν'`. -/
theorem exists_polarizationB_of_isRichardsonTypeB {n : ℕ} {ν : (2 * n + 1).Partition}
    (hν : ν.IsRichardsonTypeB) :
    ∃ (k : ℕ) (ν' : (2 * n + 1).Partition), ν'.IsPolarizationB k ∧ ν'.bCollapse = ν := by
  have hsp : ν.IsSpecialTypeB := hν.isSpecialTypeB
  obtain ⟨hev_mult, k, hpre, hkev, hpair, hgap⟩ := hν
  set l := ν.parts.sort (· ≥ ·)
  have hanti : ∀ {a b}, a ≤ b → l.getD b 0 ≤ l.getD a 0 := fun hab ↦ getD_sort_anti' ν hab
  have hev_pair : ∀ j, l.getD (2 * j + 1) 0 % 2 = 0 →
      l.getD (2 * j + 1) 0 = l.getD (2 * j + 2) 0 := by
    intro j; induction j using Nat.strong_induction_on with
    | ind j ihj =>
      intro h0; set v := l.getD (2 * j + 1) 0
      rcases Nat.eq_zero_or_pos v with hv0 | hv
      · have := hanti (show 2 * j + 1 ≤ 2 * j + 2 by omega); omega
      · have h0_ne : l.getD 0 0 ≠ v := by have := hpre 0 (by omega); omega
        have hpre_ev : Even ((Finset.range (2 * j + 1)).filter fun t ↦ l.getD t 0 = v).card := by
          rw [Finset.range_add_one', Finset.filter_insert, ite_eq_right h0_ne]
          have hmap : ((Finset.range (2 * j)).map ⟨Nat.succ, Nat.succ_injective⟩).filter
              (fun t ↦ l.getD t 0 = v) =
              ((Finset.range (2 * j)).filter fun t ↦ l.getD (t + 1) 0 = v).map
                ⟨Nat.succ, Nat.succ_injective⟩ := by
            ext x; simp only [Finset.mem_filter, Finset.mem_map, Function.Embedding.coeFn_mk]
            constructor
            · rintro ⟨⟨t, ht, rfl⟩, h'⟩; exact ⟨t, ⟨ht, h'⟩, rfl⟩
            · rintro ⟨t, ⟨ht, h'⟩, rfl⟩; exact ⟨⟨t, ht, rfl⟩, h'⟩
          rw [hmap, Finset.card_map]
          exact card_filter_even_of_pairs'' j (fun t ↦ l.getD (t + 1) 0 = v) fun t ht ↦ by
            have hpt := ((isSpecialTypeB_iff_pairedParity ν).mp hsp).2.2 (t + 1) (by omega)
            rw [show 2 * (t + 1) - 1 = 2 * t + 1 by omega,
              show 2 * (t + 1) = 2 * t + 2 by omega] at hpt
            exact ⟨fun h' ↦ by rw [← ihj t ht (h'.symm ▸ h0), h'],
              fun h' ↦ by rw [ihj t ht (by rw [hpt, h']; exact h0), h']⟩
        have htot : Even ((Finset.range (max (2 * j + 3) l.length)).filter
            fun t ↦ l.getD t 0 = v).card := by
          rw [count_eq_card_filter_getD' ν hv (le_max_right (2 * j + 3) _)]
          exact hev_mult v (Nat.even_iff.mpr h0)
        by_contra hne
        have hlt_v : l.getD (2 * j + 2) 0 < v := lt_of_le_of_ne (hanti (by omega)) (Ne.symm hne)
        have hEq : (Finset.range (max (2 * j + 3) l.length)).filter (fun t ↦ l.getD t 0 = v) =
            insert (2 * j + 1) ((Finset.range (2 * j + 1)).filter (fun t ↦ l.getD t 0 = v)) := by
          ext t; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert]
          constructor
          · rintro ⟨_, htv⟩
            by_cases ht : t < 2 * j + 1
            · exact Or.inr ⟨ht, htv⟩
            · by_cases ht' : t = 2 * j + 1
              · exact Or.inl ht'
              · have := hanti (show 2 * j + 2 ≤ t by omega); omega
          · rintro (rfl | ⟨ht, htv⟩)
            · exact ⟨lt_of_lt_of_le (by omega) (le_max_left _ l.length), rfl⟩
            · exact ⟨lt_of_lt_of_le (by omega) (le_max_left _ l.length), htv⟩
        rw [hEq, Finset.card_insert_of_notMem (by simp)] at htot
        obtain ⟨r1, hr1⟩ := hpre_ev; obtain ⟨r2, hr2⟩ := htot; omega
  let g : ℕ → ℕ := fun i ↦
    if 2 * k + 1 ≤ i ∧ l.getD i 0 % 2 = 1 then
      if i % 2 = 1 then l.getD i 0 + 1 else l.getD i 0 - 1
    else l.getD i 0
  have hg_zero : ∀ i ≥ l.length, g i = 0 := fun i hi ↦ by
    have h0 := getD_eq_zero_of_le' hi
    dsimp only [g]
    rw [h0, ite_eq_right (by omega : ¬ (2 * k + 1 ≤ i ∧ 0 % 2 = 1))]
  have hg_anti : ∀ i, g (i + 1) ≤ g i := by
    intro i; have hle : l.getD (i + 1) 0 ≤ l.getD i 0 := hanti (Nat.le_succ i)
    dsimp only [g]
    rcases Nat.mod_two_eq_zero_or_one i with hi0 | hi1
    · rw [ite_eq_right (by omega : ¬ i % 2 = 1), ite_eq_left (by omega : (i + 1) % 2 = 1)]
      by_cases hc1 : 2 * k + 1 ≤ i ∧ l.getD i 0 % 2 = 1
      · rw [ite_eq_left hc1]
        by_cases hc2 : 2 * k + 1 ≤ i + 1 ∧ l.getD (i + 1) 0 % 2 = 1
        · rw [ite_eq_left hc2]
          have hj : i / 2 > k := by omega
          have h1' : l.getD (2 * (i / 2)) 0 % 2 = 1 := by
            rw [show 2 * (i / 2) = i by omega]; exact hc1.2
          have h2' : l.getD (2 * (i / 2) + 1) 0 % 2 = 1 := by
            rw [show 2 * (i / 2) + 1 = i + 1 by omega]; exact hc2.2
          have hgp := hgap (i / 2) hj h1' h2'
          rw [show 2 * (i / 2) = i by omega] at hgp; omega
        · rw [ite_eq_right hc2]
          have hnot_odd : ¬ l.getD (i + 1) 0 % 2 = 1 := fun ho ↦ hc2 ⟨by omega, ho⟩
          have hoddi := hc1.2; omega
      · rw [ite_eq_right hc1]
        by_cases hc2 : 2 * k + 1 ≤ i + 1 ∧ l.getD (i + 1) 0 % 2 = 1
        · rw [ite_eq_left hc2]
          by_cases hlt : 2 * k + 1 ≤ i
          · have hev_i : ¬ l.getD i 0 % 2 = 1 := fun ho ↦ hc1 ⟨hlt, ho⟩
            have hodd_i1 := hc2.2; omega
          · have hieq : i + 1 = 2 * k + 1 := by omega
            have hodd_i1 := hc2.2
            rw [hieq] at hodd_i1; omega
        · rw [ite_eq_right hc2]; exact hle
    · rw [ite_eq_left hi1, ite_eq_right (by omega : ¬ (i + 1) % 2 = 1)]
      by_cases hc1 : 2 * k + 1 ≤ i ∧ l.getD i 0 % 2 = 1
      · rw [ite_eq_left hc1]
        by_cases hc2 : 2 * k + 1 ≤ i + 1 ∧ l.getD (i + 1) 0 % 2 = 1
        · rw [ite_eq_left hc2]; omega
        · rw [ite_eq_right hc2]; omega
      · rw [ite_eq_right hc1]
        have hnc2 : ¬ (2 * k + 1 ≤ i + 1 ∧ l.getD (i + 1) 0 % 2 = 1) := fun hc2 ↦ by
          have hp := hpair ((i - 1) / 2) (by omega)
          rw [show 2 * ((i - 1) / 2) + 1 = i by omega,
            show 2 * ((i - 1) / 2) + 2 = i + 1 by omega] at hp
          exact hc1 ⟨by omega, by omega⟩
        rw [ite_eq_right hnc2]; exact hle
  let xs : List ℕ := (List.ofFn fun i : Fin l.length ↦ g i).filter (· ≠ 0)
  have hxs_pos : ∀ x ∈ xs, 0 < x := fun x hx ↦
    Nat.pos_of_ne_zero (by simpa [xs] using (List.mem_filter.mp hx).2)
  have hof_sort : (List.ofFn fun i : Fin l.length ↦ g i).SortedGE := by
    rw [List.sortedGE_iff_pairwise, List.pairwise_iff_getElem]
    intro i j hi hj hij; simp only [List.getElem_ofFn]
    have hrec : ∀ d, g (i + d) ≤ g i := fun d ↦ by
      induction d with | zero => exact le_rfl | succ d ihd => exact le_trans (hg_anti (i + d)) ihd
    simpa [Nat.add_sub_cancel' (le_of_lt hij)] using hrec (j - i)
  have hxs_sort : xs.SortedGE := (hof_sort.pairwise.sublist List.filter_sublist).sortedGE
  have hxs_getD : ∀ j, xs.getD j 0 = g j := fun j ↦ by
    rw [filter_ne_zero_getD_of_sortedGE' hof_sort j]
    by_cases hj : j < l.length
    · have hj' : j < (List.ofFn fun i : Fin l.length ↦ g i).length := by
        rw [List.length_ofFn]; exact hj
      rw [getD_eq_getElem'' hj', List.getElem_ofFn]
    · rw [getD_eq_zero_of_le' (by rw [List.length_ofFn]; omega), hg_zero j (not_lt.mp hj)]
  have hxs_sum : xs.sum = 2 * n + 1 := by
    have hsum_pair : ∀ j, g (2 * j + 1) + g (2 * j + 2) =
        l.getD (2 * j + 1) 0 + l.getD (2 * j + 2) 0 := fun j ↦ by
      dsimp only [g]
      rw [ite_eq_left (by omega : (2 * j + 1) % 2 = 1),
        ite_eq_right (by omega : ¬ (2 * j + 2) % 2 = 1)]
      by_cases hjk : k ≤ j
      · have hp := hpair j hjk
        by_cases hodd1 : l.getD (2 * j + 1) 0 % 2 = 1
        · rw [ite_eq_left ⟨by omega, hodd1⟩, ite_eq_left ⟨by omega, by omega⟩]; omega
        · rw [ite_eq_right (fun hc ↦ hodd1 hc.2),
            ite_eq_right (by omega : ¬ (2 * k + 1 ≤ 2 * j + 2 ∧ _))]
      · rw [ite_eq_right (by omega : ¬ (2 * k + 1 ≤ 2 * j + 1 ∧ _)),
          ite_eq_right (by omega : ¬ (2 * k + 1 ≤ 2 * j + 2 ∧ _))]
    have hsum_odd : ∀ M, (∑ i ∈ Finset.range (2 * M + 1), g i) =
        ∑ i ∈ Finset.range (2 * M + 1), l.getD i 0 := fun M ↦ by
      induction M with
      | zero => simp [g]
      | succ M ih =>
        have hstep : 2 * (M + 1) + 1 = (2 * M + 1) + 1 + 1 := by omega
        have hsplit : ∀ f : ℕ → ℕ, (∑ i ∈ Finset.range (2 * (M + 1) + 1), f i) =
            (∑ i ∈ Finset.range (2 * M + 1), f i) + (f (2 * M + 1) + f (2 * M + 2)) := fun f ↦ by
          rw [hstep, Finset.sum_range_succ, Finset.sum_range_succ, add_assoc]
        rw [hsplit g, hsplit (fun i ↦ l.getD i 0), ih, hsum_pair M]
    have hlen_le : xs.length ≤ 2 * l.length + 1 := by
      have : xs.length ≤ l.length := by
        simpa [xs] using List.length_filter_le (fun x : ℕ ↦ decide (x ≠ 0))
          (List.ofFn fun i : Fin l.length ↦ g i)
      omega
    rw [← List.take_of_length_le hlen_le, sum_take_range']
    have h1 : (∑ i ∈ Finset.range (2 * l.length + 1), xs.getD i 0) =
        ∑ i ∈ Finset.range (2 * l.length + 1), g i := Finset.sum_congr rfl fun j _ ↦ hxs_getD j
    rw [h1, hsum_odd l.length, ← sum_take_range' l (2 * l.length + 1),
      List.take_of_length_le (by omega), ← Multiset.sum_coe, Multiset.sort_eq, ν.parts_sum]
  let ν' : (2 * n + 1).Partition := ofList xs hxs_sum
  have hν'_sort : ν'.parts.sort (· ≥ ·) = xs :=
    sort_ofList_of_sortedGE_pos xs hxs_pos hxs_sort hxs_sum
  have hν'_getD : ∀ i, (ν'.parts.sort (· ≥ ·)).getD i 0 = g i := fun i ↦ by
    rw [hν'_sort, hxs_getD i]
  have hpol : ν'.IsPolarizationB k := by
    constructor
    · intro i hi; rw [hν'_getD i]; dsimp only [g]; rw [ite_eq_right (by omega)]; exact hpre i hi
    · intro i hi; rw [hν'_getD i]; dsimp only [g]
      by_cases hc : 2 * k + 1 ≤ i ∧ l.getD i 0 % 2 = 1
      · rw [ite_eq_left hc]; have hoddi := hc.2; split_ifs <;> omega
      · rw [ite_eq_right hc]
        have hnot1 : ¬ l.getD i 0 % 2 = 1 := fun h1 ↦ hc ⟨hi, h1⟩
        omega
  refine ⟨k, ν', hpol, ?_⟩
  apply partition_ext_getD'
  intro i
  rw [bCollapse_of_isPolarizationB_getD hpol i, hν'_getD (2 * ((i - 1) / 2) + 1),
    hν'_getD (2 * ((i - 1) / 2) + 2), hν'_getD i]
  change (if 2 * k + 1 ≤ i ∧ g (2 * ((i - 1) / 2) + 2) < g (2 * ((i - 1) / 2) + 1) then
      if i % 2 = 1 then g i - 1 else g i + 1
    else g i) = l.getD i 0
  by_cases hik : 2 * k + 1 ≤ i
  · set j := (i - 1) / 2
    have hjk : k ≤ j := by omega
    have hp := hpair j hjk
    have hle := hanti (show 2 * j + 1 ≤ 2 * j + 2 by omega)
    by_cases hodd1 : l.getD (2 * j + 1) 0 % 2 = 1
    · have hodd2 : l.getD (2 * j + 2) 0 % 2 = 1 := by omega
      have hg1 : g (2 * j + 1) = l.getD (2 * j + 1) 0 + 1 := by
        dsimp only [g]; rw [ite_eq_left ⟨by omega, hodd1⟩, ite_eq_left (by omega)]
      have hg2 : g (2 * j + 2) = l.getD (2 * j + 2) 0 - 1 := by
        dsimp only [g]; rw [ite_eq_left ⟨by omega, hodd2⟩, ite_eq_right (by omega)]
      have hcond : 2 * k + 1 ≤ i ∧ g (2 * j + 2) < g (2 * j + 1) := by
        refine ⟨hik, ?_⟩; rw [hg1, hg2]; omega
      rw [ite_eq_left hcond]
      have hi_sp : i = 2 * j + 1 ∨ i = 2 * j + 2 := by omega
      rcases hi_sp with hi_eq | hi_eq
      · rw [ite_eq_left (by omega : i % 2 = 1), hi_eq, hg1]; omega
      · rw [ite_eq_right (by omega : ¬ i % 2 = 1), hi_eq, hg2]; omega
    · have heq := hev_pair j (by omega)
      have hg1 : g (2 * j + 1) = l.getD (2 * j + 1) 0 := by
        dsimp only [g]; rw [ite_eq_right (fun hc ↦ hodd1 hc.2)]
      have hg2 : g (2 * j + 2) = l.getD (2 * j + 2) 0 := by
        dsimp only [g]; rw [ite_eq_right (fun hc ↦ by omega)]
      have hnot_i : ¬ (2 * k + 1 ≤ i ∧ l.getD i 0 % 2 = 1) := by
        have hi_sp : i = 2 * j + 1 ∨ i = 2 * j + 2 := by omega
        rcases hi_sp with hi_eq | hi_eq <;> rw [hi_eq] <;> omega
      rw [hg1, hg2, ite_eq_right (fun hc ↦ by omega)]
      dsimp only [g]; rw [ite_eq_right hnot_i]
  · rw [ite_eq_right (by omega)]; dsimp only [g]; rw [ite_eq_right (by omega)]

/-- Springer duality maps Richardson partitions of type $C_n$ to Richardson partitions of type
$B_n$. -/
theorem springerDual_isRichardsonTypeB {n : ℕ} {μ : (2 * n).Partition}
    (hμ : μ.IsRichardsonTypeC) : μ.springerDual.IsRichardsonTypeB := by
  obtain ⟨k, μ', hpol, rfl⟩ := exists_polarizationC_of_isRichardsonTypeC hμ
  rw [springerDual_cCollapse_of_isPolarizationC hpol]
  exact isRichardsonTypeB_bCollapse_of_isPolarizationB (isPolarizationB_dualPolarizationC hpol)

/-- Inverse Springer duality maps Richardson partitions of type $B_n$ to Richardson partitions of
type $C_n$. -/
theorem springerDualInv_isRichardsonTypeC {n : ℕ} {ν : (2 * n + 1).Partition}
    (hν : ν.IsRichardsonTypeB) : ν.springerDualInv.IsRichardsonTypeC := by
  obtain ⟨k, ν', hpol, rfl⟩ := exists_polarizationB_of_isRichardsonTypeB hν
  set l := ν'.parts.sort (· ≥ ·)
  have h1_odd : ∀ t < 2 * k + 1, l.getD t 0 % 2 = 1 := hpol.1
  have h2_ev : ∀ t ≥ 2 * k + 1, l.getD t 0 % 2 = 0 := hpol.2
  have hanti : ∀ {a b}, a ≤ b → l.getD b 0 ≤ l.getD a 0 := fun hab ↦ getD_sort_anti' ν' hab
  have hodd_k := h1_odd (2 * k) (by omega)
  have hev_k1 := h2_ev (2 * k + 1) le_rfl
  let g : ℕ → ℕ := fun i ↦ if i = 2 * k then l.getD (2 * k) 0 - 1 else l.getD i 0
  have hg_anti : ∀ i, g (i + 1) ≤ g i := by
    intro i; have hle : l.getD (i + 1) 0 ≤ l.getD i 0 := hanti (Nat.le_succ i); dsimp only [g]
    by_cases h1 : i + 1 = 2 * k
    · rw [ite_eq_left h1, ite_eq_right (by omega)]
      have hodd_i := h1_odd i (by omega)
      have hle_k : l.getD (2 * k) 0 ≤ l.getD i 0 := h1 ▸ hle
      omega
    · rw [ite_eq_right h1]
      by_cases h2 : i = 2 * k
      · subst h2; rw [ite_eq_left rfl]; omega
      · rw [ite_eq_right h2]; exact hle
  have hg_zero : ∀ i ≥ l.length, g i = 0 := fun i hi ↦ by
    have hk_lt : 2 * k < l.length := by
      by_contra hge; rw [getD_eq_zero_of_le' (not_lt.mp hge)] at hodd_k; omega
    have h0 := getD_eq_zero_of_le' hi
    dsimp only [g]; rw [ite_eq_right (by omega : ¬ i = 2 * k), h0]
  let xs : List ℕ := (List.ofFn fun i : Fin l.length ↦ g i).filter (· ≠ 0)
  have hof_sort : (List.ofFn fun i : Fin l.length ↦ g i).SortedGE := by
    rw [List.sortedGE_iff_pairwise, List.pairwise_iff_getElem]
    intro i j hi hj hij; simp only [List.getElem_ofFn]
    have hrec : ∀ d, g (i + d) ≤ g i := fun d ↦ by
      induction d with | zero => exact le_rfl | succ d ihd => exact le_trans (hg_anti (i + d)) ihd
    simpa [Nat.add_sub_cancel' (le_of_lt hij)] using hrec (j - i)
  have hxs_sort : xs.SortedGE := (hof_sort.pairwise.sublist List.filter_sublist).sortedGE
  have hxs_pos : ∀ x ∈ xs, 0 < x := fun x hx ↦
    Nat.pos_of_ne_zero (by simpa [xs] using (List.mem_filter.mp hx).2)
  have hxs_getD : ∀ j, xs.getD j 0 = g j := fun j ↦ by
    rw [filter_ne_zero_getD_of_sortedGE' hof_sort j]
    by_cases hj : j < l.length
    · have hj' : j < (List.ofFn fun i : Fin l.length ↦ g i).length := by
        rw [List.length_ofFn]; exact hj
      rw [getD_eq_getElem'' hj', List.getElem_ofFn]
    · rw [getD_eq_zero_of_le' (by rw [List.length_ofFn]; omega), hg_zero j (not_lt.mp hj)]
  have hk_lt : 2 * k < l.length := by
    by_contra hge; rw [getD_eq_zero_of_le' (not_lt.mp hge)] at hodd_k; omega
  have hxs_sum : xs.sum = 2 * n := by
    have hlen_le : xs.length ≤ l.length := by
      simpa [xs] using List.length_filter_le (fun x : ℕ ↦ decide (x ≠ 0))
        (List.ofFn fun i : Fin l.length ↦ g i)
    rw [← List.take_of_length_le hlen_le, sum_take_range']
    have h1 : (∑ i ∈ Finset.range l.length, xs.getD i 0) =
        ∑ i ∈ Finset.range l.length, g i := Finset.sum_congr rfl fun j _ ↦ hxs_getD j
    rw [h1, ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hk_lt)]
    have h2 : (∑ i ∈ (Finset.range l.length).erase (2 * k), g i) =
        ∑ i ∈ (Finset.range l.length).erase (2 * k), l.getD i 0 :=
      Finset.sum_congr rfl fun j hj ↦ by
        simp only [g, ite_eq_right (Finset.ne_of_mem_erase hj)]
    have h3 : l.getD (2 * k) 0 + (∑ i ∈ (Finset.range l.length).erase (2 * k), l.getD i 0) =
        2 * n + 1 := by
      rw [Finset.add_sum_erase (Finset.range l.length) (fun i ↦ l.getD i 0)
        (Finset.mem_range.mpr hk_lt), ← sum_take_range',
        List.take_of_length_le le_rfl, ← Multiset.sum_coe, Multiset.sort_eq, ν'.parts_sum]
    rw [h2]; dsimp only [g]; rw [ite_eq_left rfl]; omega
  let μ' : (2 * n).Partition := ofList xs hxs_sum
  have hμ'_sort : μ'.parts.sort (· ≥ ·) = xs :=
    sort_ofList_of_sortedGE_pos xs hxs_pos hxs_sort hxs_sum
  have hμ'_getD : ∀ i, (μ'.parts.sort (· ≥ ·)).getD i 0 = g i := fun i ↦ by
    rw [hμ'_sort, hxs_getD i]
  have hpolC : μ'.IsPolarizationC k := by
    constructor
    · intro i hi; rw [hμ'_getD i]; dsimp only [g]; rw [ite_eq_right (by omega)]
      exact h1_odd i (by omega)
    · intro i hi; rw [hμ'_getD i]; dsimp only [g]
      by_cases heq : i = 2 * k
      · subst heq; rw [ite_eq_left rfl]; omega
      · rw [ite_eq_right heq]; exact h2_ev i (by omega)
  have hdual : dualPolarizationC μ' k = ν' := by
    apply partition_ext_getD'
    intro i; rw [dualPolarizationC_getD hpolC i, hμ'_getD (2 * k), hμ'_getD i]
    dsimp only [g]
    by_cases heq : i = 2 * k
    · subst heq; rw [ite_eq_left rfl, ite_eq_left rfl]
      change l.getD (2 * k) 0 - 1 + 1 = l.getD (2 * k) 0
      omega
    · rw [ite_eq_right heq, ite_eq_right heq]
  have hS : (μ'.cCollapse (even_two_mul n)).springerDual = ν'.bCollapse := by
    rw [springerDual_cCollapse_of_isPolarizationC hpolC, hdual]
  have hCsp : (μ'.cCollapse (even_two_mul n)).IsSpecialTypeC :=
    (isRichardsonTypeC_cCollapse_of_isPolarizationC hpolC).isSpecialTypeC
  rw [← hS, springerDual_leftInverse hCsp]
  exact isRichardsonTypeC_cCollapse_of_isPolarizationC hpolC

/-- Springer duality restricts to a bijection between Richardson partitions of type $C_n$ and
Richardson partitions of type $B_n$. -/
@[expose] noncomputable def springerDualRichardsonEquiv (n : ℕ) :
    { μ : (2 * n).Partition // μ.IsRichardsonTypeC } ≃
      { ν : (2 * n + 1).Partition // ν.IsRichardsonTypeB } where
  toFun x := ⟨x.val.springerDual, springerDual_isRichardsonTypeB x.property⟩
  invFun y := ⟨y.val.springerDualInv, springerDualInv_isRichardsonTypeC y.property⟩
  left_inv x := Subtype.ext (springerDual_leftInverse x.property.isSpecialTypeC)
  right_inv y := Subtype.ext (springerDual_rightInverse y.property.isSpecialTypeB)

end Nat.Partition
