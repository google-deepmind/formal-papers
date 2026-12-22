/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Data.PNat.Basic
public import PaperLib.Combinatorics.Plactic.Centralizer

/-!
# Plactic Centralizers of Decreasing Words and Row-Bound Conditions

This module proves the remaining two Sagan--Wilson (2025) plactic centralizer foundations needed
for studying permutation powers and staircase words:

- **Row-bound condition** (`[SW:cpm, Lemma 3.3]`):
  `Plactic.forall_mem_row_le_of_mem_centralizer_of_sublist` and
  `Plactic.forall_mem_row_le_of_mem_centralizer_of_decreasingWord`, showing that if `w ∈ C(u)`
  and `u` has maximum `≤ m` and contains a consecutive decreasing subsequence `m, m - 1, …,
  m - k + 1`, then the first `k` rows of `P(w)` contain only entries `≤ m`.
- **Staircase centralizer** (`[SW:cpm, Theorem 5.3]`): `Plactic.decreasingWord` (`δ_m = [m, …, 1]`)
  and `Plactic.mem_centralizer_decreasingWord_iff`, proving `w ∈ C(δ_m)` iff the first `m` rows
  of `P(w)` contain only entries `≤ m`.

## References

* B. E. Sagan and A. N. Wilson, *Centralizers in the plactic monoid*, Semigroup Forum 110(3)
  (2025), 724--744.
* Bruce E. Sagan, Chenchen Zhao, *Properties of plactic monoid centralizers*, arXiv:2512.21401
  (2025) (source licensed under CC BY 4.0).
-/

public section

namespace Plactic

open TauCeti

/-! ### Row-bound condition (`[SW:cpm, Lemma 3.3]`) -/

section RowCondition

variable {α : Type*} [LinearOrder α]

private theorem mem_rowBump_fst_self (x : α) (row : List α) : x ∈ (rowBump x row).1 := by
  induction row with
  | nil => simp [rowBump_nil]
  | cons y row ih =>
    by_cases h : x < y
    · simp [rowBump_cons_of_lt row h]
    · simp [rowBump_cons_of_le row (not_lt.mp h), ih]

private theorem mem_getD_of_rowInsertTrace_eq_some {x y : α} {T : List (List α)} {i : ℕ}
    (htrace : rowInsertTrace x T i = some y) : y ∈ (rowInsert x T).getD i [] := by
  induction T generalizing x i with
  | nil =>
    cases i with
    | zero =>
      rw [rowInsertTrace_zero] at htrace
      obtain rfl := Option.some.inj htrace
      simp [rowInsert_nil]
    | succ i => simp at htrace
  | cons row rows ih =>
    cases i with
    | zero =>
      rw [rowInsertTrace_zero] at htrace
      have hxy : x = y := Option.some.inj htrace
      rw [← hxy]
      cases hb : (rowBump x row).2 with
      | none =>
        rw [rowInsert_cons_of_eq_none rows hb, List.getD_cons_zero]
        exact mem_rowBump_fst_self x row
      | some z =>
        rw [rowInsert_cons_of_eq_some rows hb, List.getD_cons_zero]
        exact mem_rowBump_fst_self x row
    | succ i =>
      cases hb : (rowBump x row).2 with
      | none => simp [rowInsertTrace_succ_cons_of_eq_none rows hb] at htrace
      | some z =>
        rw [rowInsertTrace_succ_cons_of_eq_some rows hb] at htrace
        rw [rowInsert_cons_of_eq_some rows hb, List.getD_cons_succ]
        exact ih htrace

private theorem mem_getD_or_trace_succ_of_mem_getD (x : α) (T : List (List α)) (i : ℕ) {a : α}
    (ha : a ∈ T.getD i []) :
    a ∈ (rowInsert x T).getD i [] ∨ rowInsertTrace x T (i + 1) = some a := by
  induction T generalizing x i with
  | nil => simp at ha
  | cons row rows ih =>
    cases i with
    | zero =>
      rw [List.getD_cons_zero] at ha
      cases hb : (rowBump x row).2 with
      | none =>
        rw [rowInsert_cons_of_eq_none rows hb, List.getD_cons_zero]
        have hp := (rowBump_perm x row).symm.subset (List.mem_cons_of_mem x ha)
        rw [hb, Option.toList_none, List.append_nil] at hp
        exact Or.inl hp
      | some z =>
        rw [rowInsert_cons_of_eq_some rows hb, List.getD_cons_zero]
        have hp := (rowBump_perm x row).symm.subset (List.mem_cons_of_mem x ha)
        rw [hb, Option.toList_some] at hp
        rcases List.mem_append.mp hp with hfst | hsnd
        · exact Or.inl hfst
        · rw [List.mem_singleton] at hsnd
          subst hsnd
          exact Or.inr (by simp [rowInsertTrace_succ_cons_of_eq_some rows hb])
    | succ i =>
      rw [List.getD_cons_succ] at ha
      cases hb : (rowBump x row).2 with
      | none =>
        rw [rowInsert_cons_of_eq_none rows hb, List.getD_cons_succ]
        exact Or.inl ha
      | some z =>
        rw [rowInsert_cons_of_eq_some rows hb, List.getD_cons_succ,
          rowInsertTrace_succ_cons_of_eq_some rows hb]
        exact ih z i ha

private theorem rowBump_snd_eq_some_of_cover {a b : α} {row : List α} (hrow : row.SortedLE)
    (hb : b ∈ row) (hab : a < b) (hcov : ∀ z : α, a < z → b ≤ z) :
    (rowBump a row).2 = some b := by
  have hne : (rowBump a row).2 ≠ none := by
    rw [ne_eq, rowBump_snd_eq_none_iff]
    exact fun hall ↦ absurd (hall b hb) (not_le.mpr hab)
  obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.mp hne
  obtain ⟨before, after, hrow_eq, _, hle, hay⟩ :=
    (rowBump_eq_some_iff a y row (rowBump a row).1).mp (Prod.ext rfl hy)
  have hby : b ≤ y := hcov y hay
  have hyb : y ≤ b := by
    rw [hrow_eq] at hrow hb
    rcases List.mem_append.mp hb with hbef | htail
    · exact absurd (hle b hbef) (not_le.mpr hab)
    · rcases List.mem_cons.mp htail with rfl | haft
      · exact le_rfl
      · have hp := (List.pairwise_append.mp (List.sortedLE_iff_pairwise.mp hrow)).2.1
        exact (List.pairwise_cons.mp hp).1 b haft
  rw [hy, le_antisymm hyb hby]

private theorem sum_count_foldl_rowInsert_le {b : α} {p : List α} (hb : b ∉ p)
    (T : List (List α)) (k : ℕ) :
    ∑ i ∈ Finset.range k, ((p.foldl (fun V x ↦ rowInsert x V) T).getD i []).count b ≤
      ∑ i ∈ Finset.range k, (T.getD i []).count b := by
  induction p generalizing T with
  | nil => simp
  | cons x p ih =>
    have hxb : x ≠ b := fun h ↦ hb (h ▸ List.mem_cons_self)
    exact (ih (fun h ↦ hb (List.mem_cons_of_mem _ h)) (rowInsert x T)).trans
      (sum_count_rowInsert_le hxb T k)

private theorem count_foldl_eq_of_mem_centralizer {u w : List α} (hw : w ∈ centralizer u)
    {m : α} (hm : ∀ z ∈ u, z ≤ m) {p q : List α} (hpq : p ++ q = u) {b : α} (hb : m < b)
    (i : ℕ) :
    ((p.foldl (fun V x ↦ rowInsert x V) (insertionTableau w)).getD i []).count b =
      ((insertionTableau w).getD i []).count b := by
  have hbu : b ∉ u := fun h ↦ absurd (hm b h) (not_le.mpr hb)
  have hbp : b ∉ p := fun h ↦ hbu (hpq ▸ List.mem_append_left q h)
  have hbq : b ∉ q := fun h ↦ hbu (hpq ▸ List.mem_append_right p h)
  have hsum (k : ℕ) :
      ∑ r ∈ Finset.range k,
          ((p.foldl (fun V x ↦ rowInsert x V) (insertionTableau w)).getD r []).count b =
        ∑ r ∈ Finset.range k, ((insertionTableau w).getD r []).count b := by
    have hcomm := count_getD_insertionTableau_eq_of_knuthEquiv_comm hw hbu
    have heq : ∑ r ∈ Finset.range k, ((insertionTableau (w ++ u)).getD r []).count b =
        ∑ r ∈ Finset.range k, ((insertionTableau w).getD r []).count b :=
      Finset.sum_congr rfl fun r _ ↦ (hcomm r).1
    have hsplit : insertionTableau (w ++ u) =
        q.foldl (fun V x ↦ rowInsert x V)
          (p.foldl (fun V x ↦ rowInsert x V) (insertionTableau w)) := by
      rw [← hpq, ← List.append_assoc, insertionTableau_append, insertionTableau_append]
    have hle1 : ∑ r ∈ Finset.range k, ((insertionTableau (w ++ u)).getD r []).count b ≤
        ∑ r ∈ Finset.range k,
          ((p.foldl (fun V x ↦ rowInsert x V) (insertionTableau w)).getD r []).count b := by
      rw [hsplit]
      exact sum_count_foldl_rowInsert_le hbq _ k
    have hle2 := sum_count_foldl_rowInsert_le hbp (insertionTableau w) k
    omega
  have h1 := hsum (i + 1)
  have h0 := hsum i
  rw [Finset.sum_range_succ, Finset.sum_range_succ, h0] at h1
  omega

private theorem isTableauRows_foldl_rowInsert (p : List α) {T : List (List α)}
    (hT : T.IsTableauRows) : (p.foldl (fun V x ↦ rowInsert x V) T).IsTableauRows := by
  induction p generalizing T with
  | nil => exact hT
  | cons x p ih => exact ih (hT.rowInsert x)

private theorem sortedLE_getD_of_isTableauRows {T : List (List α)} (hT : T.IsTableauRows) (i : ℕ) :
    (T.getD i []).SortedLE := by
  by_cases hi : i < T.length
  · rw [List.getD_eq_getElem _ _ hi]; exact hT.sortedLE _ (List.getElem_mem hi)
  · rw [List.getD_eq_default _ _ (not_lt.mp hi)]; exact List.sortedLE_nil

private theorem not_rowInsertTrace_m_of_count_eq {V : List (List α)} {r : ℕ} {m b x : α}
    (hmb : m < b) (hbV : b ∈ V.getD r [])
    (hpres : ∀ b', m < b' →
      ∑ i ∈ Finset.range (r + 1), ((rowInsert x V).getD i []).count b' =
        ∑ i ∈ Finset.range (r + 1), (V.getD i []).count b') :
    rowInsertTrace x V r ≠ some m := by
  intro htrace
  have hne : (rowBump m (V.getD r [])).2 ≠ none := by
    rw [ne_eq, rowBump_snd_eq_none_iff]
    exact fun hall ↦ absurd (hall b hbV) (not_le.mpr hmb)
  obtain ⟨b', hb'⟩ := Option.ne_none_iff_exists'.mp hne
  have htrace' : rowInsertTrace x V (r + 1) = some b' := by
    rw [rowInsertTrace_succ, htrace, Option.bind_some, hb']
  have hmb' : m < b' := rowInsertTrace_strictMono htrace htrace'
  have hdrop := (sum_count_rowInsert_lt_of_rowInsertTrace_succ htrace').2
  have heq := hpres b' hmb'
  omega

private theorem step_chain_of_rowInsert {d : List α} {m b x : α} {r : ℕ}
    (V : List (List α)) (hV : V.IsTableauRows) (hmb : m < b) (hbV : b ∈ V.getD r [])
    (hd_head : d ≠ [] → d.head? = some m)
    (hd_step : ∀ (j : ℕ) (hj : j + 1 < d.length),
      d[j + 1] < d[j] ∧ ∀ z : α, d[j + 1] < z → d[j] ≤ z)
    (hpres : ∀ b', m < b' →
      ∑ i ∈ Finset.range (r + 1), ((rowInsert x V).getD i []).count b' =
        ∑ i ∈ Finset.range (r + 1), (V.getD i []).count b')
    {j : ℕ} (hj : j < d.length)
    (f : Fin (j + 1) → ℕ) (hf_mono : StrictMono f) (hf_lt : ∀ t, f t < r)
    (hf_mem : ∀ t : Fin (j + 1), d[j - t.val] ∈ V.getD (f t) []) :
    ∃ f' : Fin (j + 1) → ℕ, StrictMono f' ∧ (∀ t, f' t < r) ∧
      (∀ t, f t ≤ f' t) ∧
      (∀ t : Fin (j + 1), d[j - t.val] ∈ (rowInsert x V).getD (f' t) []) ∧
      (∀ hj1 : j + 1 < d.length,
        f 0 = 0 → rowInsertTrace x V 0 = some d[j + 1] → 1 ≤ f' 0) := by
  let f' : Fin (j + 1) → ℕ := fun t ↦
    if rowInsertTrace x V (f t + 1) = some d[j - t.val] then f t + 1 else f t
  have hnot_m : rowInsertTrace x V r ≠ some m :=
    not_rowInsertTrace_m_of_count_eq hmb hbV hpres
  have hf'_lt : ∀ t, f' t < r := by
    intro t
    dsimp only [f']
    split_ifs with htr
    · by_cases ht : t.val < j
      · have hlt : f t < f ⟨t.val + 1, by omega⟩ := hf_mono (by simp [Fin.lt_def])
        have hlt_r := hf_lt ⟨t.val + 1, by omega⟩
        omega
      · have htj : t.val = j := by omega
        have hd0 : d[j - t.val] = m := by
          have hdne : d ≠ [] := List.ne_nil_of_length_pos (Nat.zero_lt_of_lt hj)
          have hhead := hd_head hdne
          obtain ⟨d0, ds, hdeq⟩ := List.exists_cons_of_ne_nil hdne
          simp only [hdeq, List.head?_cons, Option.some.injEq] at hhead
          have hz : j - t.val = 0 := by omega
          simp [hz, hdeq, hhead]
        by_contra hge
        have hreq : f t + 1 = r := by have := hf_lt t; omega
        rw [hreq, hd0] at htr
        exact hnot_m htr
    · exact hf_lt t
  have hf'_ge : ∀ t, f t ≤ f' t := fun t ↦ by
    dsimp only [f']; split_ifs <;> omega
  have hf'_mem : ∀ t : Fin (j + 1), d[j - t.val] ∈ (rowInsert x V).getD (f' t) [] := by
    intro t
    dsimp only [f']
    split_ifs with htr
    · exact mem_getD_of_rowInsertTrace_eq_some htr
    · exact (mem_getD_or_trace_succ_of_mem_getD x V (f t) (hf_mem t)).resolve_right htr
  have hf'_mono : StrictMono f' := by
    refine Fin.strictMono_iff_lt_succ.mpr fun i ↦ ?_
    let t : Fin (j + 1) := i.castSucc
    let t1 : Fin (j + 1) := i.succ
    change f' t < f' t1
    have hft : f t < f t1 := hf_mono (Fin.castSucc_lt_succ (i := i))
    by_cases hgap : f t + 1 < f t1
    · have h1 : f' t ≤ f t + 1 := by dsimp only [f']; split_ifs <;> omega
      have h2 := hf'_ge t1
      omega
    · have heq : f t + 1 = f t1 := by omega
      by_cases htr : rowInsertTrace x V (f t + 1) = some d[j - t.val]
      · have hstep_j : (j - t1.val) + 1 < d.length := by
          have := i.isLt; dsimp [t1]; omega
        have hcov := hd_step (j - t1.val) hstep_j
        have hidx : (j - t1.val) + 1 = j - t.val := by
          have := i.isLt; dsimp [t, t1]; omega
        have hd_eq : d[(j - t1.val) + 1]'hstep_j = d[j - t.val]'(by omega) := by
          congr 1
        rw [hd_eq] at hcov
        have htr_t1 : rowInsertTrace x V (f t1) = some d[j - t.val] := heq ▸ htr
        have hbump := rowBump_snd_eq_some_of_cover (sortedLE_getD_of_isTableauRows hV (f t1))
          (hf_mem t1) hcov.1 hcov.2
        have htr_succ : rowInsertTrace x V (f t1 + 1) = some d[j - t1.val] := by
          rw [rowInsertTrace_succ, htr_t1, Option.bind_some, hbump]
        have hf't : f' t = f t + 1 := by simp [f', htr]
        have hf't1 : f' t1 = f t1 + 1 := by simp [f', htr_succ]
        rw [hf't, hf't1, heq]
        omega
      · have hf't : f' t = f t := by simp [f', htr]
        have h2 := hf'_ge t1
        omega
  have hzero : ∀ hj1 : j + 1 < d.length,
      f 0 = 0 → rowInsertTrace x V 0 = some d[j + 1] → 1 ≤ f' 0 := by
    intro hj1 hf0 htr0
    have hcov := hd_step j hj1
    have hbump := rowBump_snd_eq_some_of_cover (sortedLE_getD_of_isTableauRows hV 0)
      (hf0 ▸ hf_mem 0) hcov.1 hcov.2
    have htr1 : rowInsertTrace x V 1 = some d[j] := by
      have h0 : rowInsertTrace x V (0 + 1) = some d[j] := by
        rw [rowInsertTrace_succ, htr0, Option.bind_some, hbump]
      simpa only [Nat.zero_add] using h0
    simp [f', hf0, htr1]
  exact ⟨f', hf'_mono, hf'_lt, hf'_ge, hf'_mem, hzero⟩

omit [LinearOrder α] in
private theorem sublist_append_singleton_not_left {a : α} {p u' : List α} {x : α}
    (h : (p ++ [a]).Sublist (u' ++ [x])) (hnot : ¬ (p ++ [a]).Sublist u') :
    p.Sublist u' ∧ a = x := by
  rw [← List.reverse_sublist] at h
  simp only [List.reverse_append, List.reverse_singleton, List.singleton_append] at h
  rcases List.sublist_cons_iff.mp h with hleft | ⟨l', hl, hsub⟩
  · have hleft' : (p ++ [a]).reverse.Sublist u'.reverse := by
      simpa [List.reverse_append] using hleft
    exact absurd (List.reverse_sublist.mp hleft') hnot
  · cases hl
    rw [List.reverse_sublist] at hsub
    exact ⟨hsub, rfl⟩

private theorem exist_chain_along_sublist {d : List α} {m b : α} {r : ℕ}
    (V : List (List α)) (hV : V.IsTableauRows) (hmb : m < b)
    (hd_head : d ≠ [] → d.head? = some m)
    (hd_step : ∀ (j : ℕ) (hj : j + 1 < d.length),
      d[j + 1] < d[j] ∧ ∀ z : α, d[j + 1] < z → d[j] ≤ z)
    (u' : List α)
    (hbV : ∀ (p q : List α), p ++ q = u' →
      b ∈ (p.foldl (fun T x ↦ rowInsert x T) V).getD r [])
    (hpres : ∀ (p q : List α) (x : α), p ++ x :: q = u' → ∀ b', m < b' →
      ∑ i ∈ Finset.range (r + 1),
          (((rowInsert x (p.foldl (fun T y ↦ rowInsert y T) V)).getD i []).count b') =
        ∑ i ∈ Finset.range (r + 1),
          ((p.foldl (fun T y ↦ rowInsert y T) V).getD i []).count b')
    {j : ℕ} (hj : j < d.length) (hsub : (d.take (j + 1)).Sublist u') :
    ∃ f : Fin (j + 1) → ℕ, StrictMono f ∧ (∀ t, f t < r) ∧
      ∀ t : Fin (j + 1),
        d[j - t.val] ∈ (u'.foldl (fun T x ↦ rowInsert x T) V).getD (f t) [] := by
  induction u' using List.reverseRecOn generalizing j with
  | nil =>
    have hle := hsub.length_le
    simp only [List.length_nil, List.length_take] at hle
    omega
  | append_singleton u' x ih =>
    have hV' := isTableauRows_foldl_rowInsert u' hV
    have hb_u' : b ∈ (u'.foldl (fun T y ↦ rowInsert y T) V).getD r [] :=
      hbV u' [x] rfl
    have hpres_x : ∀ b', m < b' →
        ∑ i ∈ Finset.range (r + 1),
            ((rowInsert x (u'.foldl (fun T y ↦ rowInsert y T) V)).getD i []).count b' =
          ∑ i ∈ Finset.range (r + 1),
            ((u'.foldl (fun T y ↦ rowInsert y T) V).getD i []).count b' :=
      hpres u' [] x rfl
    have hbV' (p q : List α) (hpq : p ++ q = u') :
        b ∈ (p.foldl (fun T y ↦ rowInsert y T) V).getD r [] :=
      hbV p (q ++ [x]) (by rw [← List.append_assoc, hpq])
    have hpres' (p q : List α) (y : α) (hpq : p ++ y :: q = u') :
        ∀ b', m < b' →
          ∑ i ∈ Finset.range (r + 1),
              ((rowInsert y (p.foldl (fun T z ↦ rowInsert z T) V)).getD i []).count b' =
            ∑ i ∈ Finset.range (r + 1),
              ((p.foldl (fun T z ↦ rowInsert z T) V).getD i []).count b' :=
      hpres p (q ++ [x]) y (by rw [← List.cons_append, ← List.append_assoc, hpq])
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    by_cases hsub_old : (d.take (j + 1)).Sublist u'
    · obtain ⟨f, hf_mono, hf_lt, hf_mem⟩ := ih hbV' hpres' hj hsub_old
      obtain ⟨f', hf'_mono, hf'_lt, _, hf'_mem, _⟩ :=
        step_chain_of_rowInsert (u'.foldl (fun T y ↦ rowInsert y T) V) hV' hmb hb_u'
          hd_head hd_step hpres_x hj f hf_mono hf_lt hf_mem
      exact ⟨f', hf'_mono, hf'_lt, hf'_mem⟩
    · rw [List.take_succ_eq_append_getElem hj] at hsub hsub_old
      obtain ⟨hsub_j', hd_eq⟩ := sublist_append_singleton_not_left hsub hsub_old
      subst hd_eq
      cases j with
      | zero =>
        by_cases hr0 : r = 0
        · subst hr0
          have hxm : d[0] = m := by
            have hdne : d ≠ [] := List.ne_nil_of_length_pos (Nat.zero_lt_of_lt hj)
            have hhead := hd_head hdne
            obtain ⟨d0, ds, hdeq⟩ := List.exists_cons_of_ne_nil hdne
            simp only [hdeq, List.head?_cons, Option.some.injEq] at hhead
            simp [hdeq, hhead]
          have hnot_m := not_rowInsertTrace_m_of_count_eq hmb hb_u' hpres_x
          exact absurd (by rw [← hxm]; exact rowInsertTrace_zero d[0] _) hnot_m
        · refine ⟨fun _ ↦ 0, fun a b hab ↦ absurd hab (by omega),
            fun _ ↦ Nat.pos_of_ne_zero hr0, fun t ↦ ?_⟩
          have ht0 : t = 0 := Fin.eq_zero t
          subst ht0
          exact mem_getD_of_rowInsertTrace_eq_some (rowInsertTrace_zero d[0] _)
      | succ j =>
        obtain ⟨f, hf_mono, hf_lt, hf_mem⟩ := ih hbV' hpres' (Nat.lt_of_succ_lt hj) hsub_j'
        obtain ⟨f', hf'_mono, hf'_lt, hf'_ge, hf'_mem, hzero⟩ :=
          step_chain_of_rowInsert (u'.foldl (fun T y ↦ rowInsert y T) V) hV' hmb hb_u'
            hd_head hd_step hpres_x (Nat.lt_of_succ_lt hj) f hf_mono hf_lt hf_mem
        have hf0_lt : 0 < f' 0 := by
          by_cases hf0 : f 0 = 0
          · exact hzero hj hf0 (rowInsertTrace_zero d[j + 1] _)
          · exact Nat.lt_of_lt_of_le (Nat.pos_of_ne_zero hf0) (hf'_ge 0)
        refine ⟨Fin.cons 0 f', ?_, ?_, ?_⟩
        · refine Fin.strictMono_iff_lt_succ.mpr fun i ↦ ?_
          cases i using Fin.cases with
          | zero => simpa using hf0_lt
          | succ i => exact hf'_mono (Fin.castSucc_lt_succ (i := i))
        · intro t
          cases t using Fin.cases with
          | zero => exact lt_trans hf0_lt (hf'_lt 0)
          | succ t => exact hf'_lt t
        · intro t
          cases t using Fin.cases with
          | zero =>
            simpa using mem_getD_of_rowInsertTrace_eq_some (rowInsertTrace_zero d[j + 1] _)
          | succ t =>
            have hidx : (j + 1) - (t.val + 1) = j - t.val := by omega
            simpa [hidx] using hf'_mem t

/-- **Sagan--Wilson row-bound condition (`[SW:cpm, Lemma 3.3]`)**:
if `w ∈ C(u)`, every letter of `u` is at most `m`, and `u` contains a decreasing sublist `d`
starting at `m` with consecutive step coverings (`∀ z, d[j + 1] < z → d[j] ≤ z`), then every
entry of the first `d.length` rows of `P(w)` is at most `m`. -/
theorem forall_mem_row_le_of_mem_centralizer_of_sublist {u w d : List α}
    (hw : w ∈ centralizer u) {m : α} (hm : ∀ x ∈ u, x ≤ m) (hd_sub : d.Sublist u)
    (hd_head : d ≠ [] → d.head? = some m)
    (hd_step : ∀ (j : ℕ) (hj : j + 1 < d.length),
      d[j + 1] < d[j] ∧ ∀ z : α, d[j + 1] < z → d[j] ≤ z) :
    ∀ i < d.length, ∀ x ∈ (insertionTableau w).getD i [], x ≤ m := by
  intro r hr b hb
  by_contra hmb'
  have hmb : m < b := lt_of_not_ge hmb'
  have hbV : ∀ (p q : List α), p ++ q = u →
      b ∈ (p.foldl (fun T x ↦ rowInsert x T) (insertionTableau w)).getD r [] := by
    intro p q hpq
    rw [← List.count_pos_iff, count_foldl_eq_of_mem_centralizer hw hm hpq hmb r,
      List.count_pos_iff]
    exact hb
  have hpres : ∀ (p q : List α) (x : α), p ++ x :: q = u → ∀ b', m < b' →
      ∑ i ∈ Finset.range (r + 1), (((rowInsert x
          (p.foldl (fun T y ↦ rowInsert y T) (insertionTableau w))).getD i []).count b') =
        ∑ i ∈ Finset.range (r + 1),
          ((p.foldl (fun T y ↦ rowInsert y T) (insertionTableau w)).getD i []).count b' := by
    intro p q x hpq b' hb'
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h1 : p ++ x :: q = (p ++ [x]) ++ q := by simp
    have hlhs := count_foldl_eq_of_mem_centralizer hw hm (h1 ▸ hpq) hb' i
    have hrhs := count_foldl_eq_of_mem_centralizer hw hm hpq hb' i
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil] at hlhs
    exact hlhs.trans hrhs.symm
  cases hlen : d.length with
  | zero => omega
  | succ k =>
    have hk : k < d.length := by omega
    have hsub : (d.take (k + 1)).Sublist u := by
      have : d.take (k + 1) = d := List.take_of_length_le (by omega)
      rwa [this]
    obtain ⟨f, hf_mono, hf_lt, _⟩ :=
      exist_chain_along_sublist (insertionTableau w) (isTableauRows_insertionTableau w) hmb
        hd_head hd_step u hbV hpres hk hsub
    have hcard : k + 1 ≤ r := by
      have hinj : Function.Injective fun t : Fin (k + 1) ↦ (⟨f t, hf_lt t⟩ : Fin r) :=
        fun t₁ t₂ heq ↦ hf_mono.injective (congrArg Fin.val heq)
      simpa using Fintype.card_le_of_injective _ hinj
    omega

end RowCondition

/-! ### Decreasing staircase words and `C(δ_m)` (`[SW:cpm, Theorem 5.3]`) -/

section StaircaseWord

/-- The decreasing staircase permutation word `δ_m = [m, m - 1, …, 1]` over `ℕ+`. -/
@[expose] def decreasingWord (m : ℕ) : List ℕ+ :=
  (List.range m).reverse.map Nat.succPNat

/-- Definitional unfolding of `Plactic.decreasingWord`. -/
theorem decreasingWord_def (m : ℕ) :
    decreasingWord m = (List.range m).reverse.map Nat.succPNat := rfl

@[simp]
theorem decreasingWord_zero : decreasingWord 0 = [] := rfl

@[simp]
theorem decreasingWord_succ (m : ℕ) :
    decreasingWord (m + 1) = Nat.succPNat m :: decreasingWord m := by
  rw [decreasingWord, List.range_succ, List.reverse_append, List.reverse_singleton,
    List.singleton_append, List.map_cons]
  rfl

@[simp]
theorem length_decreasingWord (m : ℕ) : (decreasingWord m).length = m := by
  simp [decreasingWord]

@[simp]
theorem mem_decreasingWord_iff {m : ℕ} {x : ℕ+} :
    x ∈ decreasingWord m ↔ (x : ℕ) ≤ m := by
  simp only [decreasingWord, List.mem_map, List.mem_reverse, List.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩
    simp only [Nat.succPNat_coe]
    omega
  · intro h
    refine ⟨(x : ℕ) - 1, by have := x.pos; omega, ?_⟩
    exact PNat.coe_injective (by rw [Nat.succPNat_coe]; have := x.pos; omega)

private theorem getElem_decreasingWord (m i : ℕ) (hi : i < m) :
    ((decreasingWord m)[i]'(by simp [hi]) : ℕ) = m - i := by
  simp only [decreasingWord, List.getElem_map, List.getElem_reverse, List.length_range,
    List.getElem_range, Nat.succPNat_coe]
  omega

/-- **Row-bound condition specialized to `decreasingWord`**: if `w ∈ C(u)`, every entry of `u`
is at most `m`, and `u` contains `[m, m - 1, …, m - k + 1]` (`1 ≤ k ≤ m`), then the first `k`
rows of `P(w)` contain only entries `≤ m`. -/
theorem forall_mem_row_le_of_mem_centralizer_of_decreasingWord {u w : List ℕ+} {m k : ℕ}
    (hw : w ∈ centralizer u) (hm : ∀ x ∈ u, (x : ℕ) ≤ m) (hk : 1 ≤ k) (hkm : k ≤ m)
    (hsub : ((List.range k).reverse.map fun i ↦ Nat.succPNat (m - k + i)).Sublist u) :
    ∀ i < k, ∀ x ∈ (insertionTableau w).getD i [], (x : ℕ) ≤ m := by
  let d : List ℕ+ := (List.range k).reverse.map fun i ↦ Nat.succPNat (m - k + i)
  have hd_len : d.length = k := by simp [d]
  have hd_get : ∀ i (hi : i < d.length), ((d[i] : ℕ+) : ℕ) = m - i := by
    intro i hi
    have hik : i < k := hd_len ▸ hi
    simp only [d, List.getElem_map, List.getElem_reverse, List.length_range, List.getElem_range,
      Nat.succPNat_coe]
    omega
  let mPN : ℕ+ := ⟨m, by omega⟩
  have hm' : ∀ x ∈ u, x ≤ mPN := fun x hx ↦ hm x hx
  have hd_head : d ≠ [] → d.head? = some mPN := by
    intro hdne
    obtain ⟨d0, ds, hdeq⟩ := List.exists_cons_of_ne_nil hdne
    have h0 : d[0]'(hd_len ▸ hk) = d0 := by simp [hdeq]
    have hval : ((d[0]'(hd_len ▸ hk) : ℕ+) : ℕ) = m := by simpa using hd_get 0 (hd_len ▸ hk)
    rw [hdeq, List.head?_cons]
    exact congrArg some (Subtype.ext (by change (d0 : ℕ) = m; rw [← h0, hval]))
  have hd_step : ∀ j (hj : j + 1 < d.length),
      d[j + 1] < d[j] ∧ ∀ z : ℕ+, d[j + 1] < z → d[j] ≤ z := by
    intro j hj
    have hj0 : j < d.length := Nat.lt_of_succ_lt hj
    have h1 := hd_get (j + 1) hj
    have h0 := hd_get j hj0
    have hjk : j + 1 < k := hd_len ▸ hj
    refine ⟨?_, fun z hz ↦ ?_⟩
    · change ((d[j + 1] : ℕ+) : ℕ) < ((d[j] : ℕ+) : ℕ); omega
    · change ((d[j] : ℕ+) : ℕ) ≤ (z : ℕ)
      have hz' : ((d[j + 1] : ℕ+) : ℕ) < (z : ℕ) := hz
      omega
  have hres := forall_mem_row_le_of_mem_centralizer_of_sublist hw hm' hsub hd_head hd_step
  intro i hi x hx
  have hi_d : i < d.length := by rw [hd_len]; exact hi
  exact hres i hi_d x hx

private theorem knuthEquiv_pair_append_decreasingWord :
    ∀ (n : ℕ) (y : ℕ+), n + 1 ≤ (y : ℕ) →
      KnuthEquiv ([Nat.succPNat n, y] ++ decreasingWord n)
        (decreasingWord (n + 1) ++ [y])
  | 0, _, _ => knuthEquiv_refl _
  | r + 1, y, hy => by
    have hlt : Nat.succPNat r < Nat.succPNat (r + 1) :=
      Nat.succPNat_lt_succPNat.mpr (Nat.lt_succ_self r)
    have hle : Nat.succPNat (r + 1) ≤ y := by
      change (Nat.succPNat (r + 1) : ℕ) ≤ (y : ℕ)
      rw [Nat.succPNat_coe]
      exact hy
    have hbac := knuthEquiv_symm (knuthEquiv_bac_bca ([] : List ℕ+) (decreasingWord r)
      (a := Nat.succPNat r) (b := Nat.succPNat (r + 1)) (c := y) hlt hle)
    have ih := (knuthEquiv_pair_append_decreasingWord r y (by omega)).append_left
      [Nat.succPNat (r + 1)]
    have hres := knuthEquiv_trans hbac ih
    simpa only [decreasingWord_succ, List.nil_append, List.cons_append, List.append_assoc] using
      hres

/-- Every letter `x ≤ m` Knuth-commutes with the staircase word `δ_m = decreasingWord m`. -/
theorem knuthEquiv_cons_decreasingWord :
    ∀ (m : ℕ) {x : ℕ+}, (x : ℕ) ≤ m →
      KnuthEquiv (x :: decreasingWord m) (decreasingWord m ++ [x])
  | 0, x, hx => by have := x.pos; omega
  | n + 1, x, hx => by
    rcases eq_or_lt_of_le hx with heq | hlt
    · have hx' : x = Nat.succPNat n := PNat.coe_injective (by
        rw [Nat.succPNat_coe]; exact heq.trans (Nat.succ_eq_add_one n).symm)
      subst hx'
      have hres := knuthEquiv_pair_append_decreasingWord n (Nat.succPNat n) (by
        rw [Nat.succPNat_coe])
      simpa only [decreasingWord_succ, List.cons_append, List.nil_append, List.append_assoc] using
        hres
    · cases n with
      | zero => have := x.pos; omega
      | succ r =>
        have hxr : (x : ℕ) ≤ r + 1 := Nat.lt_succ_iff.mp hlt
        have hxle : x ≤ Nat.succPNat r := by
          change (x : ℕ) ≤ (Nat.succPNat r : ℕ); rw [Nat.succPNat_coe]; exact hxr
        have hlt_r : Nat.succPNat r < Nat.succPNat (r + 1) :=
          Nat.succPNat_lt_succPNat.mpr (Nat.lt_succ_self r)
        have hacb := knuthEquiv_acb_cab ([] : List ℕ+) (decreasingWord r)
          (a := x) (b := Nat.succPNat r) (c := Nat.succPNat (r + 1)) hxle hlt_r
        have ih := (knuthEquiv_cons_decreasingWord (r + 1) hxr).append_left
          [Nat.succPNat (r + 1)]
        simp only [List.nil_append, List.cons_append] at hacb
        simp only [decreasingWord_succ, List.cons_append, List.nil_append] at ih ⊢
        exact knuthEquiv_trans hacb ih

private theorem knuthEquiv_decreasingWord_append_of_le (m : ℕ) {v : List ℕ+}
    (hv : ∀ x ∈ v, (x : ℕ) ≤ m) :
    KnuthEquiv (decreasingWord m ++ v) (v ++ decreasingWord m) := by
  induction v with
  | nil => simp
  | cons x v ih =>
    have h1 := (knuthEquiv_symm (knuthEquiv_cons_decreasingWord m
      (hv x List.mem_cons_self))).append_right v
    have h2 := (ih fun y hy ↦ hv y (List.mem_cons_of_mem _ hy)).append_left [x]
    simpa only [List.cons_append, List.nil_append, List.singleton_append, List.append_assoc] using
      knuthEquiv_trans h1 h2

private def insertSorted {α : Type*} [LinearOrder α] (x : α) : List α → List α
  | [] => [x]
  | y :: ys => if y ≤ x then y :: insertSorted x ys else x :: y :: ys

private theorem insertSorted_of_forall_le {α : Type*} [LinearOrder α] (x : α) :
    ∀ {row : List α}, (∀ z ∈ row, z ≤ x) → insertSorted x row = row ++ [x]
  | [], _ => rfl
  | y :: ys, h => by
    have hyx : y ≤ x := h y List.mem_cons_self
    simp [insertSorted, hyx,
      insertSorted_of_forall_le x fun z hz ↦ h z (List.mem_cons_of_mem _ hz)]

private theorem insertSorted_of_forall_ge {α : Type*} [LinearOrder α] (x : α) :
    ∀ {row : List α}, (∀ z ∈ row, x ≤ z) → insertSorted x row = x :: row
  | [], _ => rfl
  | y :: ys, h => by
    have hxy : x ≤ y := h y List.mem_cons_self
    rcases eq_or_lt_of_le hxy with rfl | hlt
    · simp [insertSorted,
        insertSorted_of_forall_ge x fun z hz ↦ h z (List.mem_cons_of_mem _ hz)]
    · simp [insertSorted, not_le.mpr hlt]

private theorem rowBump_insertSorted_succ (a : ℕ+) :
    ∀ {row : List ℕ+}, row.SortedLE →
      rowBump a (insertSorted (a + 1) row) = (insertSorted a row, some (a + 1))
  | [], _ => by
    have ha1 : a < a + 1 := show (a : ℕ) < (a : ℕ) + 1 by omega
    simp only [insertSorted]
    exact rowBump_cons_of_lt [] ha1
  | y :: ys, hrow => by
    have hys : ys.SortedLE := (List.sortedLE_cons.mp hrow).2
    have ha1 : a < a + 1 := show (a : ℕ) < (a : ℕ) + 1 by omega
    by_cases hya : y ≤ a
    · have hya1 : y ≤ a + 1 := hya.trans ha1.le
      simp only [insertSorted, hya, hya1, ↓reduceIte, rowBump_cons_of_le _ hya,
        rowBump_insertSorted_succ a hys]
    · have hay : a < y := lt_of_not_ge hya
      have ha1y : a + 1 ≤ y := by
        change (a : ℕ) + 1 ≤ (y : ℕ)
        have hay' : (a : ℕ) < (y : ℕ) := hay
        omega
      rcases eq_or_lt_of_le ha1y with heq | hlt
      · have hy_ge : ∀ z ∈ ys, a + 1 ≤ z := by
          rw [heq]; exact (List.sortedLE_cons.mp hrow).1
        rw [← heq] at hay ⊢
        simp only [insertSorted, le_rfl, ↓reduceIte, not_le.mpr hay]
        rw [insertSorted_of_forall_ge (a + 1) hy_ge, rowBump_cons_of_lt _ hay]
      · simp only [insertSorted, not_le.mpr hlt, not_le.mpr hay, ↓reduceIte]
        exact rowBump_cons_of_lt (y :: ys) ha1

private theorem le_of_mem_getD_isTableauRows {T : List (List ℕ+)} (hT : T.IsTableauRows) :
    ∀ (i : ℕ) {z : ℕ+}, z ∈ T.getD i [] → i + 1 ≤ (z : ℕ)
  | 0, z, _ => z.pos
  | i + 1, z, hz => by
    by_cases hi : i + 1 < T.length
    · rw [List.getD_eq_getElem _ _ hi] at hz
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hz
      have hi0 : i < T.length := Nat.lt_of_succ_lt hi
      have habove : T[i].IsRowAbove T[i + 1] :=
        (List.pairwise_iff_getElem.mp hT.isChain.pairwise) i (i + 1) hi0 hi (Nat.lt_succ_self i)
      have hj0 : j < T[i].length := hj.trans_le habove.length_le
      have hz0 : T[i][j] ∈ T.getD i [] := by
        rw [List.getD_eq_getElem _ _ hi0]; exact List.getElem_mem hj0
      have hlt : T[i][j] < T[i + 1][j] := habove.getElem_lt j hj0 hj
      have ih := le_of_mem_getD_isTableauRows hT i hz0
      have hlt' : ((T[i][j] : ℕ+) : ℕ) < ((T[i + 1][j] : ℕ+) : ℕ) := hlt
      change i + 1 + 1 ≤ ((T[i + 1][j] : ℕ+) : ℕ)
      omega
    · rw [List.getD_eq_default _ _ (not_lt.mp hi)] at hz
      simp at hz

private noncomputable def prependStep (m : ℕ) (T : List (List ℕ+)) : List (List ℕ+) :=
  (List.range m).map (fun i ↦ Nat.succPNat i :: T.getD i []) ++ T.drop m

private def tailInsertStep (a s j : ℕ) (T : List (List ℕ+)) : List (List ℕ+) :=
  (List.range (s - j)).map
      (fun i ↦ insertSorted (Nat.succPNat (a + j + i)) (T.getD (j + i) [])) ++
    T.drop s

private theorem rowInsert_tailInsertStep {T : List (List ℕ+)} (hT : T.IsTableauRows)
    {m a s j : ℕ} (has : a + s + 1 = m) (hjs : j ≤ s) (hsm : s < m)
    (hrow : ∀ i < m, ∀ x ∈ T.getD i [], (x : ℕ) ≤ m) :
    rowInsert (Nat.succPNat (a + j)) (tailInsertStep (a + 1) s j T) =
      (List.range (s + 1 - j)).map
          (fun i ↦ insertSorted (Nat.succPNat (a + j + i)) (T.getD (j + i) [])) ++
        T.drop (s + 1) := by
  have hn : ∀ d, s - j = d →
      rowInsert (Nat.succPNat (a + j)) (tailInsertStep (a + 1) s j T) =
        (List.range (s + 1 - j)).map
            (fun i ↦ insertSorted (Nat.succPNat (a + j + i)) (T.getD (j + i) [])) ++
          T.drop (s + 1) := by
    intro d hd
    induction d generalizing j with
    | zero =>
      have hjs_eq : j = s := by omega
      subst hjs_eq
      simp only [tailInsertStep, Nat.sub_self, List.range_zero, List.map_nil, List.nil_append,
        show j + 1 - j = 1 by omega, List.range_one, List.map_singleton, Nat.add_zero,
        List.singleton_append]
      cases hdrop : T.drop j with
      | nil =>
        have hj_ge : T.length ≤ j := List.drop_eq_nil_iff.mp hdrop
        have hj_def : T.getD j [] = [] := List.getD_eq_default T [] hj_ge
        have hj1_def : T.drop (j + 1) = [] := List.drop_eq_nil_iff.mpr (by omega)
        rw [hj_def, hj1_def, insertSorted, rowInsert_nil]
      | cons rs rest =>
        have hget : T.getD j [] = rs := by
          have hj_lt : j < T.length := by
            by_contra hge
            rw [List.drop_eq_nil_iff.mpr (not_lt.mp hge)] at hdrop
            simp at hdrop
          rw [List.getD_eq_getElem _ _ hj_lt]
          have h0 : (T.drop j)[0]? = some rs := by rw [hdrop]; rfl
          rw [List.getElem?_drop, Nat.add_zero, List.getElem?_eq_getElem hj_lt] at h0
          exact Option.some.inj h0
        have hdrop1 : T.drop (j + 1) = rest := by
          rw [← List.drop_drop (i := 1) (j := j), hdrop, List.drop_one, List.tail_cons]
        have hle_rs : ∀ z ∈ rs, z ≤ Nat.succPNat (a + j) := fun z hz ↦ by
          change (z : ℕ) ≤ (Nat.succPNat (a + j) : ℕ)
          rw [Nat.succPNat_coe]
          have hzm := hrow j hsm z (hget ▸ hz)
          omega
        rw [hget, hdrop1, insertSorted_of_forall_le _ hle_rs,
          rowInsert_of_forall_le (by simpa using hle_rs), appendToRow_zero_cons]
    | succ d ih =>
      have hj_lt : j < s := by omega
      have hss : s - (j + 1) = d := by omega
      have hrange : List.range (s - j) = 0 :: (List.range d).map (· + 1) := by
        rw [show s - j = d + 1 by omega, List.range_succ_eq_map]
      have htail_eq : tailInsertStep (a + 1) s j T =
          insertSorted (Nat.succPNat (a + j) + 1) (T.getD j []) ::
            tailInsertStep (a + 1) s (j + 1) T := by
        rw [tailInsertStep, hrange, List.map_cons, List.cons_append, tailInsertStep,
          List.map_map, hss]
        simp only [Nat.add_zero, Function.comp_def]
        have hhead : Nat.succPNat (a + 1 + j) = Nat.succPNat (a + j) + 1 := PNat.coe_injective (by
          rw [PNat.add_coe, Nat.succPNat_coe, Nat.succPNat_coe]
          change (a + 1 + j).succ = (a + j).succ + 1
          omega)
        have hmap : (List.range d).map
            (fun x ↦ insertSorted (Nat.succPNat (a + 1 + j + (x + 1)))
              (T.getD (j + (x + 1)) [])) =
            (List.range d).map
              (fun i ↦ insertSorted (Nat.succPNat (a + 1 + (j + 1) + i))
                (T.getD ((j + 1) + i) [])) := by
          refine List.map_congr_left fun i _ ↦ ?_
          rw [show a + 1 + j + (i + 1) = a + 1 + (j + 1) + i by omega,
              show j + (i + 1) = (j + 1) + i by omega]
        rw [hhead, hmap]
      have hsort_j : (T.getD j []).SortedLE := by
        by_cases hjT : j < T.length
        · rw [List.getD_eq_getElem _ _ hjT]; exact hT.sortedLE _ (List.getElem_mem hjT)
        · rw [List.getD_eq_default _ _ (not_lt.mp hjT)]; exact List.sortedLE_nil
      have hbump := rowBump_insertSorted_succ (Nat.succPNat (a + j)) hsort_j
      rw [htail_eq, rowInsert_cons_of_eq_some _ (congrArg Prod.snd hbump),
        congrArg Prod.fst hbump]
      have ih' := ih (j := j + 1) (by omega) hss
      have harg : Nat.succPNat (a + j) + 1 = Nat.succPNat (a + (j + 1)) := PNat.coe_injective (by
        rw [PNat.add_coe, Nat.succPNat_coe, Nat.succPNat_coe]
        change (a + j).succ + 1 = (a + (j + 1)).succ
        omega)
      rw [harg, ih']
      have hrange2 : List.range (s + 1 - j) =
          0 :: (List.range (s + 1 - (j + 1))).map (· + 1) := by
        rw [show s + 1 - j = (s + 1 - (j + 1)) + 1 by omega, List.range_succ_eq_map]
      rw [hrange2, List.map_cons, List.cons_append, List.map_map]
      simp only [Nat.add_zero, Function.comp_def]
      have hmap2 : (List.range (s + 1 - (j + 1))).map
          (fun i ↦ insertSorted (Nat.succPNat (a + (j + 1) + i)) (T.getD ((j + 1) + i) [])) =
          (List.range (s + 1 - (j + 1))).map
            (fun x ↦ insertSorted (Nat.succPNat (a + j + (x + 1))) (T.getD (j + (x + 1)) [])) := by
        refine List.map_congr_left fun i _ ↦ ?_
        rw [show a + (j + 1) + i = a + j + (i + 1) by omega,
            show (j + 1) + i = j + (i + 1) by omega]
      rw [hmap2]
  exact hn (s - j) rfl

private theorem foldl_rowInsert_decreasingWord (m : ℕ) {T : List (List ℕ+)} (hT : T.IsTableauRows)
    (hrow : ∀ i < m, ∀ x ∈ T.getD i [], (x : ℕ) ≤ m) :
    (decreasingWord m).foldl (fun U x ↦ rowInsert x U) T = prependStep m T := by
  have hs : ∀ s ≤ m,
      ((List.range s).reverse.map fun i ↦ Nat.succPNat (m - s + i)).foldl
          (fun U x ↦ rowInsert x U) T =
        tailInsertStep (m - s) s 0 T := by
    intro s hsm
    induction s with
    | zero =>
      simp only [List.range_zero, List.reverse_nil, List.map_nil, tailInsertStep,
        Nat.sub_self, List.nil_append, List.drop_zero]
      rfl
    | succ s ih =>
      have ih' := ih (Nat.le_of_succ_le hsm)
      have hword : (List.range (s + 1)).reverse.map (fun i ↦ Nat.succPNat (m - (s + 1) + i)) =
          (List.range s).reverse.map (fun i ↦ Nat.succPNat (m - s + i)) ++
            [Nat.succPNat (m - (s + 1))] := by
        rw [List.range_succ_eq_map, List.reverse_cons, List.map_append, List.map_singleton,
          ← List.map_reverse, List.map_map]
        simp only [Nat.add_zero, Function.comp_def]
        refine congrArg (· ++ [Nat.succPNat (m - (s + 1))]) (List.map_congr_left fun i _ ↦ ?_)
        rw [show m - (s + 1) + (i + 1) = m - s + i by omega]
      rw [hword, List.foldl_append, List.foldl_cons, List.foldl_nil, ih']
      have htail : tailInsertStep (m - s) s 0 T = tailInsertStep (m - (s + 1) + 1) s 0 T := by
        rw [show m - s = m - (s + 1) + 1 by omega]
      rw [htail]
      have hstep := rowInsert_tailInsertStep hT (a := m - (s + 1)) (s := s) (j := 0)
        (by omega) (Nat.zero_le s) (by omega) hrow
      rw [Nat.add_zero] at hstep
      rw [hstep]
      simp only [tailInsertStep, Nat.add_zero, show s + 1 - 0 = s + 1 by omega]
  have hfinal := hs m le_rfl
  simp only [Nat.sub_self, Nat.zero_add] at hfinal
  change List.foldl (fun U x ↦ rowInsert x U) T (decreasingWord m) = prependStep m T
  rw [decreasingWord, hfinal, tailInsertStep, prependStep, Nat.sub_zero]
  refine congrArg (· ++ _) (List.map_congr_left fun i _ ↦ ?_)
  simp only [Nat.zero_add]
  exact insertSorted_of_forall_ge _ fun z hz ↦ by
    change (Nat.succPNat i : ℕ) ≤ (z : ℕ)
    rw [Nat.succPNat_coe]
    exact le_of_mem_getD_isTableauRows hT i hz

private theorem take_eq_range_of_col {m : ℕ} {col : List ℕ+} (hcol : col.SortedLT)
    (hlen : m ≤ col.length) (hle : ∀ i (hi : i < m), (col[i]'(hi.trans_le hlen) : ℕ) ≤ m) :
    ∀ (i : ℕ) (hi : i < m), ((col[i]'(hi.trans_le hlen) : ℕ+) : ℕ) = i + 1 := by
  have hlow : ∀ (i : ℕ) (hi : i < col.length), i + 1 ≤ (col[i] : ℕ) := by
    intro i hi
    induction i with
    | zero => exact col[0].pos
    | succ i ih =>
      have hi0 : i < col.length := Nat.lt_of_succ_lt hi
      have hlt : col[i] < col[i + 1] :=
        (List.pairwise_iff_getElem.mp (List.sortedLT_iff_pairwise.mp hcol)) i (i + 1) hi0 hi
          (Nat.lt_succ_self i)
      have hlt' : (col[i] : ℕ) < (col[i + 1] : ℕ) := hlt
      have ih' := ih hi0
      omega
  have hup : ∀ (d : ℕ) (i : ℕ) (hi : i < m), m - 1 - i = d →
      ((col[i]'(hi.trans_le hlen) : ℕ+) : ℕ) ≤ i + 1 := by
    intro d
    induction d with
    | zero =>
      intro i hi hd
      have him : i = m - 1 := by omega
      have := hle i hi
      omega
    | succ d ih =>
      intro i hi hd
      have hi1 : i + 1 < m := by omega
      have hlt : col[i] < col[i + 1] :=
        (List.pairwise_iff_getElem.mp (List.sortedLT_iff_pairwise.mp hcol)) i (i + 1)
          (hi.trans_le hlen) (hi1.trans_le hlen) (Nat.lt_succ_self i)
      have hlt' : (col[i] : ℕ) < (col[i + 1] : ℕ) := hlt
      have ih' := ih (i + 1) hi1 (by omega)
      omega
  intro i hi
  exact le_antisymm (hup (m - 1 - i) i hi rfl) (hlow i (hi.trans_le hlen))

private theorem colInsertCols_append_of_mem_local {α : Type*} [LinearOrder α] {a : α} :
    ∀ {P S : List (List α)}, (P ++ S).IsTableauCols → (∀ col ∈ P, a ∈ col) →
      colInsertCols a (P ++ S) = P ++ colInsertCols a S
  | [], _, _, _ => rfl
  | col :: P, S, hPS, hP => by
    rw [List.cons_append, colInsertCols_cons_of_mem _
        (hPS.sortedLT col (List.mem_append_left S List.mem_cons_self)) (hP col List.mem_cons_self),
      colInsertCols_append_of_mem_local hPS.tail fun c hc ↦ hP c (List.mem_cons_of_mem _ hc)]
    rfl

private theorem isTableauCols_foldr_colInsertCols {α : Type*} [LinearOrder α] (u : List α)
    {C : List (List α)} (hC : C.IsTableauCols) : (u.foldr colInsertCols C).IsTableauCols := by
  induction u with
  | nil => exact hC
  | cons z u ih =>
    rw [List.foldr_cons]
    exact ih.colInsertCols z

private theorem foldr_colInsertCols_append_of_mem {P S : List (List ℕ+)} {u : List ℕ+}
    (hPS : (P ++ S).IsTableauCols) (hP : ∀ x ∈ u, ∀ col ∈ P, x ∈ col) :
    u.foldr colInsertCols (P ++ S) = P ++ u.foldr colInsertCols S := by
  induction u with
  | nil => rfl
  | cons x u ih =>
    rw [List.foldr_cons, List.foldr_cons, ih fun y hy ↦ hP y (List.mem_cons_of_mem _ hy)]
    have htab : (P ++ u.foldr colInsertCols S).IsTableauCols := by
      rw [← ih fun y hy ↦ hP y (List.mem_cons_of_mem _ hy)]
      exact isTableauCols_foldr_colInsertCols u hPS
    exact colInsertCols_append_of_mem_local htab (hP x List.mem_cons_self)

private theorem sortedGE_map_length_dropWhile {C : List (List ℕ+)}
    (hC : (C.map List.length).SortedGE) (m : ℕ) :
    ∀ col ∈ C.dropWhile (fun col ↦ decide (m ≤ col.length)), col.length < m := by
  induction C with
  | nil => intro col hc; simp at hc
  | cons col0 cols ih =>
    have hcols : (cols.map List.length).SortedGE := by
      rw [List.map_cons, List.sortedGE_iff_pairwise, List.pairwise_cons] at hC
      exact List.sortedGE_iff_pairwise.mpr hC.2
    by_cases hm : m ≤ col0.length
    · simp only [List.dropWhile_cons, decide_eq_true hm, ↓reduceIte]
      exact ih hcols
    · simp only [List.dropWhile_cons, decide_eq_false hm, Bool.false_eq_true, ↓reduceIte]
      intro col hc
      rcases List.mem_cons.mp hc with rfl | hc_tail
      · exact Nat.lt_of_not_le hm
      · rw [List.map_cons, List.sortedGE_iff_pairwise, List.pairwise_cons] at hC
        have hle : col.length ≤ col0.length := hC.1 col.length (List.mem_map_of_mem hc_tail)
        omega

private theorem isTableauCols_of_append_right_local {P S : List (List ℕ+)}
    (h : (P ++ S).IsTableauCols) : S.IsTableauCols := by
  induction P with
  | nil => simpa using h
  | cons _ _ ih => exact ih h.tail

private theorem eq_of_getD_eq_of_nil_notMem_local {α : Type*} {A B : List (List α)}
    (hA : [] ∉ A) (hB : [] ∉ B) (hget : ∀ j i : ℕ, (A.getD j [])[i]? = (B.getD j [])[i]?) :
    A = B := by
  have hcol (j : ℕ) : A.getD j [] = B.getD j [] := List.ext_getElem? (hget j)
  have hlen : A.length = B.length := by
    by_contra hne
    rcases lt_trichotomy A.length B.length with hlt | heq | hlt
    · have hi := hcol A.length
      rw [List.getD_eq_default _ _ le_rfl, List.getD_eq_getElem _ _ hlt] at hi
      exact hB (hi.symm ▸ List.getElem_mem hlt)
    · exact hne heq
    · have hi := hcol B.length
      rw [List.getD_eq_getElem _ _ hlt, List.getD_eq_default _ _ le_rfl] at hi
      exact hA (hi ▸ List.getElem_mem hlt)
  refine List.ext_getElem hlen fun j hj₁ hj₂ ↦ ?_
  rw [← List.getD_eq_getElem _ [] hj₁, ← List.getD_eq_getElem _ [] hj₂]
  exact hcol j

private theorem getD_append_left {α : Type*} {l₁ l₂ : List α} {i : ℕ} {d : α}
    (hi : i < l₁.length) : (l₁ ++ l₂).getD i d = l₁.getD i d := by
  change (l₁ ++ l₂)[i]?.getD d = l₁[i]?.getD d
  rw [List.getElem?_append_left hi]

private theorem getD_append_right {α : Type*} {l₁ l₂ : List α} {i : ℕ} {d : α}
    (hi : l₁.length ≤ i) : (l₁ ++ l₂).getD i d = l₂.getD (i - l₁.length) d := by
  change (l₁ ++ l₂)[i]?.getD d = l₂[i - l₁.length]?.getD d
  rw [List.getElem?_append_right hi]

/-- **Sagan--Wilson staircase centralizer characterization (`[SW:cpm, Theorem 5.3]`)**:
`w ∈ C(δ_m)` if and only if every entry in the first `m` rows of `P(w)` is at most `m`. -/
theorem mem_centralizer_decreasingWord_iff {m : ℕ} {w : List ℕ+} :
    w ∈ centralizer (decreasingWord m) ↔
      ∀ i < m, ∀ x ∈ (insertionTableau w).getD i [], (x : ℕ) ≤ m := by
  constructor
  · intro hw
    cases m with
    | zero => intro i hi; omega
    | succ k =>
      have hk1 : 1 ≤ k + 1 := Nat.succ_pos k
      have hm_all : ∀ x ∈ decreasingWord (k + 1), (x : ℕ) ≤ k + 1 := fun x hx ↦
        mem_decreasingWord_iff.mp hx
      have hsub : ((List.range (k + 1)).reverse.map
          fun i ↦ Nat.succPNat ((k + 1) - (k + 1) + i)).Sublist (decreasingWord (k + 1)) := by
        simp only [Nat.sub_self, Nat.zero_add, decreasingWord]
        exact List.Sublist.refl _
      exact forall_mem_row_le_of_mem_centralizer_of_decreasingWord hw hm_all hk1 le_rfl hsub
  · intro hrow
    set T := insertionTableau w
    have hT : T.IsTableauRows := isTableauRows_insertionTableau w
    rw [mem_centralizer_iff_insertionTableau, insertionTableau_append_left, insertionTableau_append,
      foldl_rowInsert_decreasingWord m hT hrow]
    change (decreasingWord m).foldr colInsert T = prependStep m T
    have hU_tab : (prependStep m T).IsTableauRows := by
      rw [← foldl_rowInsert_decreasingWord m hT hrow]
      exact isTableauRows_foldl_rowInsert _ hT
    have hC : (transposeTableau T).IsTableauCols := isTableauCols_transposeTableau hT
    let P := (transposeTableau T).takeWhile fun col ↦ decide (m ≤ col.length)
    let S := (transposeTableau T).dropWhile fun col ↦ decide (m ≤ col.length)
    have hPS : transposeTableau T = P ++ S := (List.takeWhile_append_dropWhile).symm
    have hS_tab : S.IsTableauCols := isTableauCols_of_append_right_local (hPS ▸ hC)
    have hP_cols : ∀ col ∈ P, m ≤ col.length := by
      have htw : ∀ (L : List (List ℕ+)) (col : List ℕ+),
          col ∈ L.takeWhile (fun c ↦ decide (m ≤ c.length)) → m ≤ col.length := by
        intro L col hc
        induction L with
        | nil => simp at hc
        | cons c0 cs ih =>
          by_cases hm : m ≤ c0.length
          · simp only [List.takeWhile_cons, decide_eq_true hm, ↓reduceIte, List.mem_cons] at hc
            rcases hc with rfl | hc'
            · exact hm
            · exact ih hc'
          · simp only [List.takeWhile_cons, decide_eq_false hm, Bool.false_eq_true, ↓reduceIte,
              List.not_mem_nil] at hc
      exact htw (transposeTableau T)
    have hS_cols : ∀ col ∈ S, col.length < m :=
      sortedGE_map_length_dropWhile hC.sortedGE_map_length m
    have hP_vals : ∀ col (hcol : col ∈ P), ∀ (i : ℕ) (hi : i < m),
        ((col[i]'(hi.trans_le (hP_cols col hcol)) : ℕ+) : ℕ) = i + 1 := by
      intro col hcol i hi
      have hmemC : col ∈ transposeTableau T := hPS ▸ List.mem_append_left S hcol
      obtain ⟨j, hjC, hcol_eq⟩ := List.getElem_of_mem hmemC
      subst hcol_eq
      refine take_eq_range_of_col (hC.sortedLT _ hmemC) (hP_cols _ hcol) (fun i' hi' ↦ ?_) i hi
      have hq := getElem?_getD_transposeTableau hT.sortedGE_map_length j i'
      have hi'_len : i' < (transposeTableau T)[j].length := hi'.trans_le (hP_cols _ hcol)
      rw [List.getD_eq_getElem _ _ hjC, List.getElem?_eq_getElem hi'_len] at hq
      obtain ⟨hjT, hv⟩ := List.getElem?_eq_some_iff.mp hq.symm
      exact hrow i' hi' _ (hv ▸ List.getElem_mem hjT)
    have hP_mem : ∀ x ∈ decreasingWord m, ∀ col ∈ P, x ∈ col := by
      intro x hx col hcol
      rw [mem_decreasingWord_iff] at hx
      have hcol_len := hP_cols col hcol
      have hx1 : (x : ℕ) - 1 < m := by have := x.pos; omega
      have hget := hP_vals col hcol ((x : ℕ) - 1) hx1
      have hx_eq : col[(x : ℕ) - 1]'(hx1.trans_le hcol_len) = x :=
        PNat.coe_injective (by rw [hget]; have := x.pos; omega)
      exact hx_eq ▸ List.getElem_mem _
    have hleft_trans : transposeTableau ((decreasingWord m).foldr colInsert T) =
        P ++ (decreasingWord m).foldr colInsertCols S := by
      have hstep : ∀ (u : List ℕ+) (A : List (List ℕ+)), A.IsTableauRows →
          transposeTableau (u.foldr colInsert A) = u.foldr colInsertCols (transposeTableau A) := by
        intro u A hA
        induction u with
        | nil => rfl
        | cons x u ih =>
          have hAu : (u.foldr colInsert A).IsTableauRows := by
            clear ih
            induction u with
            | nil => exact hA
            | cons z u ihu => exact ihu.colInsert z
          rw [List.foldr_cons, List.foldr_cons, transposeTableau_colInsert hAu x, ih]
      rw [hstep (decreasingWord m) T hT, hPS]
      exact foldr_colInsertCols_append_of_mem (hPS ▸ hC) hP_mem
    let V := transposeTableau S
    have hV_tab : V.IsTableauRows := isTableauRows_transposeTableau hS_tab
    have hV_le : ∀ x ∈ rowReadingWord V, (x : ℕ) ≤ m := by
      intro x hx
      rw [mem_rowReadingWord_iff] at hx
      obtain ⟨row, hrow_mem, hx_mem⟩ := hx
      obtain ⟨i, hiV, rfl⟩ := List.getElem_of_mem hrow_mem
      have hiS : i < m := by
        have hlenV : V.length = (S.headD []).length := length_transposeTableau S
        rw [hlenV] at hiV
        cases hS : S with
        | nil => rw [hS] at hiV; simp at hiV
        | cons c0 _ =>
          rw [hS] at hiV
          exact hiV.trans (hS_cols c0 (hS ▸ List.mem_cons_self))
      obtain ⟨j, hjV, hxj⟩ := List.getElem_of_mem hx_mem
      have hq := getElem?_getD_transposeTableau hS_tab.sortedGE_map_length i j
      rw [List.getD_eq_getElem _ _ hiV, List.getElem?_eq_getElem hjV] at hq
      have hjS : j < S.length := by
        by_contra hge
        rw [List.getD_eq_default _ _ (not_lt.mp hge)] at hq
        simp at hq
      rw [List.getD_eq_getElem _ _ hjS] at hq
      obtain ⟨hi_col, hv⟩ := List.getElem?_eq_some_iff.mp hq.symm
      have hjC : P.length + j < (transposeTableau T).length := by
        rw [hPS, List.length_append]; omega
      have hqT := getElem?_getD_transposeTableau hT.sortedGE_map_length (P.length + j) i
      have hcol_eq : (transposeTableau T)[P.length + j] = S[j] := by
        simp [hPS]
      rw [List.getD_eq_getElem _ _ hjC, hcol_eq, List.getElem?_eq_getElem hi_col] at hqT
      obtain ⟨hPj_len, hvT⟩ := List.getElem?_eq_some_iff.mp hqT.symm
      rw [← hxj, ← hv, ← hvT]
      exact hrow i hiS _ (List.getElem_mem hPj_len)
    have hV_row : ∀ i < m, ∀ x ∈ V.getD i [], (x : ℕ) ≤ m := fun i _ x hx ↦
      hV_le x (mem_rowReadingWord_iff.mpr ⟨V.getD i [], by
        by_cases hi : i < V.length
        · rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
        · rw [List.getD_eq_default _ _ (not_lt.mp hi)] at hx; simp at hx, hx⟩)
    have hS_fold : (decreasingWord m).foldr colInsertCols S =
        transposeTableau (prependStep m V) := by
      have htab_pre : (decreasingWord m).foldr colInsert V = prependStep m V := by
        rw [← insertionTableau_rowReadingWord hV_tab, ← insertionTableau_append_left,
          knuthEquiv_imp_insertionTableau_eq (knuthEquiv_decreasingWord_append_of_le m hV_le),
          insertionTableau_append, insertionTableau_rowReadingWord hV_tab,
          foldl_rowInsert_decreasingWord m hV_tab hV_row]
      have htrans_pre : transposeTableau ((decreasingWord m).foldr colInsert V) =
          (decreasingWord m).foldr colInsertCols (transposeTableau V) := by
        clear htab_pre
        induction decreasingWord m with
        | nil => rfl
        | cons x u ih =>
          have hVu : (u.foldr colInsert V).IsTableauRows := by
            clear ih
            induction u with
            | nil => exact hV_tab
            | cons z u ihu => exact ihu.colInsert z
          rw [List.foldr_cons, List.foldr_cons, transposeTableau_colInsert hVu x, ih]
      rw [← htab_pre, htrans_pre, transposeTableau_transposeTableau_of_cols hS_tab]
    have hpreV_tab : (prependStep m V).IsTableauRows := by
      rw [← foldl_rowInsert_decreasingWord m hV_tab hV_row]
      exact isTableauRows_foldl_rowInsert _ hV_tab
    have hnil_PS : [] ∉ P ++ transposeTableau (prependStep m V) := by
      intro hmem
      rcases List.mem_append.mp hmem with hP | hV
      · exact nil_notMem_transposeTableau T (hPS ▸ List.mem_append_left S hP)
      · exact nil_notMem_transposeTableau (prependStep m V) hV
    have hcols_eq : P ++ transposeTableau (prependStep m V) =
        transposeTableau (prependStep m T) := by
      refine eq_of_getD_eq_of_nil_notMem_local hnil_PS (nil_notMem_transposeTableau _) fun j i ↦ ?_
      rw [getElem?_getD_transposeTableau hU_tab.sortedGE_map_length]
      have hpreT_get (i' : ℕ) : (prependStep m T).getD i' [] =
          if hi' : i' < m then Nat.succPNat i' :: T.getD i' [] else T.getD i' [] := by
        simp only [prependStep]
        by_cases hi' : i' < m
        · simp only [hi', ↓reduceDIte]
          rw [getD_append_left (by simp [hi']),
            List.getD_eq_getElem _ _ (by simp [hi']), List.getElem_map, List.getElem_range]
        · simp only [hi', ↓reduceDIte]
          rw [getD_append_right (by simp; omega)]
          simp only [List.length_map, List.length_range]
          change (List.drop m T)[i' - m]?.getD [] = T[i']?.getD []
          rw [List.getElem?_drop, show m + (i' - m) = i' by omega]
      have hpreV_get (i' : ℕ) : (prependStep m V).getD i' [] =
          if hi' : i' < m then Nat.succPNat i' :: V.getD i' [] else [] := by
        simp only [prependStep]
        by_cases hi' : i' < m
        · simp only [hi', ↓reduceDIte]
          rw [getD_append_left (by simp [hi']),
            List.getD_eq_getElem _ _ (by simp [hi']), List.getElem_map, List.getElem_range]
        · simp only [hi', ↓reduceDIte]
          have hV_len : V.length ≤ m := by
            rw [length_transposeTableau]
            cases hS : S with
            | nil => simp
            | cons c0 _ => exact (hS_cols c0 (hS ▸ List.mem_cons_self)).le
          rw [List.drop_eq_nil_iff.mpr hV_len, List.append_nil,
            List.getD_eq_default _ _ (by simp; omega)]
      by_cases hjP : j < P.length
      · rw [getD_append_left hjP, hpreT_get i]
        have hP_get : P.getD j [] = (transposeTableau T).getD j [] := by
          rw [hPS, getD_append_left hjP]
        rw [hP_get]
        by_cases hi : i < m
        · simp only [hi, ↓reduceDIte]
          have hPji : ((transposeTableau T).getD j [])[i]? = some (Nat.succPNat i) := by
            have hjT : j < (transposeTableau T).length := by rw [hPS, List.length_append]; omega
            rw [List.getD_eq_getElem _ _ hjT]
            have hcolj : (transposeTableau T)[j] = P[j] := by simp [hPS, hjP]
            have hi_col := hi.trans_le (hP_cols P[j] (List.getElem_mem hjP))
            rw [hcolj, List.getElem?_eq_getElem hi_col]
            exact congrArg some (PNat.coe_injective (by
              rw [hP_vals P[j] (List.getElem_mem hjP) i hi, Nat.succPNat_coe]))
          rw [hPji]
          cases j with
          | zero => simp
          | succ j' =>
            simp only [List.getElem?_cons_succ]
            rw [← getElem?_getD_transposeTableau hT.sortedGE_map_length j' i]
            have hj'P : j' < P.length := Nat.lt_of_succ_lt hjP
            have hj'T : j' < (transposeTableau T).length := by
              rw [hPS, List.length_append]; omega
            rw [List.getD_eq_getElem _ _ hj'T]
            have hcolj' : (transposeTableau T)[j'] = P[j'] := by simp [hPS, hj'P]
            have hi_col := hi.trans_le (hP_cols P[j'] (List.getElem_mem hj'P))
            rw [hcolj', List.getElem?_eq_getElem hi_col]
            exact (congrArg some (PNat.coe_injective (by
              rw [hP_vals P[j'] (List.getElem_mem hj'P) i hi, Nat.succPNat_coe]))).symm
        · simp only [hi, ↓reduceDIte]
          exact getElem?_getD_transposeTableau hT.sortedGE_map_length j i
      · rw [getD_append_right (not_lt.mp hjP),
          getElem?_getD_transposeTableau hpreV_tab.sortedGE_map_length, hpreV_get i, hpreT_get i]
        by_cases hi : i < m
        · simp only [hi, ↓reduceDIte]
          cases hq : j - P.length with
          | zero =>
            have hj_eq : j = P.length := by omega
            simp only [List.getElem?_cons_zero]
            cases hPlen : P.length with
            | zero => simp [hj_eq, hPlen]
            | succ p =>
              rw [hj_eq, hPlen, List.getElem?_cons_succ,
                ← getElem?_getD_transposeTableau hT.sortedGE_map_length p i]
              have hpP : p < P.length := by omega
              have hpT : p < (transposeTableau T).length := by rw [hPS, List.length_append]; omega
              rw [List.getD_eq_getElem _ _ hpT]
              have hcolp : (transposeTableau T)[p] = P[p] := by simp [hPS, hpP]
              have hi_col := hi.trans_le (hP_cols P[p] (List.getElem_mem hpP))
              rw [hcolp, List.getElem?_eq_getElem hi_col]
              exact (congrArg some (PNat.coe_injective (by
                rw [hP_vals P[p] (List.getElem_mem hpP) i hi, Nat.succPNat_coe]))).symm
          | succ q =>
            have hj_eq : j = P.length + q + 1 := by omega
            rw [hj_eq]
            simp only [List.getElem?_cons_succ]
            dsimp only [V]
            rw [getElem?_getD_transposeTableau hS_tab.sortedGE_map_length i q,
              ← getElem?_getD_transposeTableau hT.sortedGE_map_length (P.length + q) i, hPS,
              getD_append_right (by omega), Nat.add_sub_cancel_left]
        · simp only [hi, ↓reduceDIte, List.getElem?_nil]
          symm
          rw [← getElem?_getD_transposeTableau hT.sortedGE_map_length j i, hPS,
            getD_append_right (not_lt.mp hjP), List.getElem?_eq_none_iff]
          by_cases hS_lt : j - P.length < S.length
          · rw [List.getD_eq_getElem _ _ hS_lt]
            exact (hS_cols S[j - P.length] (List.getElem_mem hS_lt)).le.trans (not_lt.mp hi)
          · rw [List.getD_eq_default _ _ (not_lt.mp hS_lt)]; simp
    have htrans_all : transposeTableau ((decreasingWord m).foldr colInsert T) =
        transposeTableau (prependStep m T) := by
      rw [hleft_trans, hS_fold, hcols_eq]
    have htab_left : ((decreasingWord m).foldr colInsert T).IsTableauRows := by
      induction decreasingWord m with
      | nil => exact hT
      | cons x u ih => exact ih.colInsert x
    rw [← transposeTableau_transposeTableau_of_rows htab_left, htrans_all,
      transposeTableau_transposeTableau_of_rows hU_tab]

end StaircaseWord

/-! ### Concrete witnesses -/

section Witnesses

/-- Non-degenerate staircase centralizer witness (`[SW:cpm, Theorem 5.3]` for `m = 2`):
`[1, 2, 3, 2, 1] ∈ C([2, 1])` since `P([1, 2, 3, 2, 1]) = [[1, 1, 2], [2], [3]]` has entries `≤ 2`
in rows `0, 1`, whereas `[1, 3, 2] ∉ C([2, 1])` since `P([1, 3, 2]) = [[1, 2], [3]]` has `3 > 2` in
row `1`. -/
theorem decreasingWord_centralizer_witness :
    ([1, 2, 3, 2, 1] : List ℕ+) ∈ centralizer (decreasingWord 2) ∧
      ([1, 3, 2] : List ℕ+) ∉ centralizer (decreasingWord 2) := by
  have h12 : (1 : ℕ+) < 2 := by decide
  have h23 : (2 : ℕ+) < 3 := by decide
  have h13 : (1 : ℕ+) < 3 := by decide
  have hb12 : rowBump (2 : ℕ+) [1] = ([1, 2], none) :=
    rowBump_of_forall_le 2 [1] fun z hz ↦ by
      simp only [List.mem_singleton] at hz; subst hz; exact h12.le
  have hb123 : rowBump (3 : ℕ+) [1, 2] = ([1, 2, 3], none) :=
    rowBump_of_forall_le 3 [1, 2] fun z hz ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl <;> [exact h13.le; exact h23.le]
  have hb1232 : rowBump (2 : ℕ+) [1, 2, 3] = ([1, 2, 2], some 3) := by
    rw [rowBump_cons_of_le [2, 3] h12.le, rowBump_cons_of_le [3] le_rfl,
      rowBump_cons_of_lt [] h23]
  have hb12321 : rowBump (1 : ℕ+) [1, 2, 2] = ([1, 1, 2], some 2) := by
    rw [rowBump_cons_of_le [2, 2] le_rfl, rowBump_cons_of_lt [2] h12]
  have hb23 : rowBump (2 : ℕ+) [3] = ([2], some 3) := by
    rw [rowBump_cons_of_lt [] h23]
  have hb132 : rowBump (2 : ℕ+) [1, 3] = ([1, 2], some 3) := by
    rw [rowBump_cons_of_le [3] h12.le, rowBump_cons_of_lt [] h23]
  have hP1 : insertionTableau ([1, 2, 3, 2, 1] : List ℕ+) = [[1, 1, 2], [2], [3]] := by
    rw [show ([1, 2, 3, 2, 1] : List ℕ+) = (((([1] ++ [2]) ++ [3]) ++ [2]) ++ [1]) by rfl]
    simp only [insertionTableau_append_singleton, insertionTableau_singleton]
    rw [rowInsert_cons_of_eq_none [] (congrArg Prod.snd hb12), congrArg Prod.fst hb12,
      rowInsert_cons_of_eq_none [] (congrArg Prod.snd hb123), congrArg Prod.fst hb123,
      rowInsert_cons_of_eq_some [] (congrArg Prod.snd hb1232), congrArg Prod.fst hb1232,
      rowInsert_nil,
      rowInsert_cons_of_eq_some [[3]] (congrArg Prod.snd hb12321), congrArg Prod.fst hb12321,
      rowInsert_cons_of_eq_some [] (congrArg Prod.snd hb23), congrArg Prod.fst hb23,
      rowInsert_nil]
  have hP2 : insertionTableau ([1, 3, 2] : List ℕ+) = [[1, 2], [3]] := by
    rw [show ([1, 3, 2] : List ℕ+) = (([1] ++ [3]) ++ [2]) by rfl]
    simp only [insertionTableau_append_singleton, insertionTableau_singleton]
    have hb13 : rowBump (3 : ℕ+) [1] = ([1, 3], none) :=
      rowBump_of_forall_le 3 [1] fun z hz ↦ by
        simp only [List.mem_singleton] at hz; subst hz; exact h13.le
    rw [rowInsert_cons_of_eq_none [] (congrArg Prod.snd hb13), congrArg Prod.fst hb13,
      rowInsert_cons_of_eq_some [] (congrArg Prod.snd hb132), congrArg Prod.fst hb132,
      rowInsert_nil]
  constructor
  · rw [mem_centralizer_decreasingWord_iff, hP1]
    intro i hi x hx
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · simp only [List.getD_cons_zero, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> decide
    · simp only [List.getD_cons_succ, List.getD_cons_zero, List.mem_singleton] at hx
      subst hx
      decide
  · rw [mem_centralizer_decreasingWord_iff, hP2]
    intro h
    have h3 : ((3 : ℕ+) : ℕ) ≤ 2 := h 1 (by omega) 3 (by simp)
    exact absurd h3 (by decide)

end Witnesses

end Plactic
