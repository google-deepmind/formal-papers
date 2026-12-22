/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.Plactic.ColumnInsertion
public import TauCeti.Combinatorics.Young.Schensted.Basic

/-!
# Tableau Transposition and Schensted Column Insertion

This module develops tableau row-list transposition (`RobinsonSchensted.transposeRows`) and
Schensted column insertion (`RobinsonSchensted.colInsert`, `RobinsonSchensted.colInsertIndex`,
`RobinsonSchensted.colInsertRow`) on `List (List α)`, factored onto the canonical
`Plactic.transposeTableau` and `Plactic.colInsert` from
`PaperLib.Combinatorics.Plactic.ColumnInsertion` on valid tableaux, together with their shape,
entry, involutivity, and `TauCeti.appendToRow` commutation properties.

## Main declarations

- `RobinsonSchensted.transposeRows`, `RobinsonSchensted.transposeRows_eq_transposeTableau`,
  `RobinsonSchensted.length_transposeRows`, `RobinsonSchensted.getElem?_getD_transposeRows`,
  `RobinsonSchensted.length_getD_transposeRows`, `RobinsonSchensted.flatten_transposeRows_perm`,
  `RobinsonSchensted.isTableauRows_transposeRows`, `RobinsonSchensted.transposeRows_transposeRows`,
  `RobinsonSchensted.transposeRows_appendToRow`: row-list transposition and its basic tableau API.
- `RobinsonSchensted.colInsert`, `RobinsonSchensted.colInsertIndex`,
  `RobinsonSchensted.colInsertRow`, `RobinsonSchensted.colInsert_eq_plactic_colInsert`,
  `RobinsonSchensted.flatten_colInsert_perm`, `RobinsonSchensted.isTableauRows_colInsert`,
  `RobinsonSchensted.transposeRows_colInsert`, `RobinsonSchensted.colInsert_transposeRows`,
  `RobinsonSchensted.length_getD_colInsert`, `RobinsonSchensted.colInsert_of_forall_lt`,
  `RobinsonSchensted.colInsertIndex_appendToRow`, `RobinsonSchensted.colInsert_appendToRow`:
  Schensted column insertion via transposed row insertion.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 2*, Cambridge University Press (1999),
  Appendix 1, Section A1.1.
* B. E. Sagan, *The Symmetric Group*, 2nd ed., Springer GTM 203 (2001), Sections 3.1--3.2.
* W. Fulton, *Young Tableaux*, Cambridge University Press (1997), Section 1.1 and Appendix A.1.
* Stephan Pfannerer, Joshua P. Swanson, *Promotion permutations and the Robinson--Schensted
  correspondence*, arXiv:2510.07744 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace RobinsonSchensted

open List TauCeti

/-! ### Row-list transposition -/

section TransposeRows

variable {α : Type*}

/-- Transpose a list of rows into its list of columns: entry `j` of row `i` moves to entry `i`
of column `j`. For tableaux whose row lengths weakly decrease and whose flattening has no
duplicates, this is an involution preserving `List.IsTableauRows`. -/
def transposeRows (rows : List (List α)) : List (List α) :=
  (List.range ((rows.map List.length).foldr max 0)).map fun j => rows.filterMap (·[j]?)

/-- The defining formula for `RobinsonSchensted.transposeRows`. -/
theorem transposeRows_def (rows : List (List α)) :
    transposeRows rows =
      (List.range ((rows.map List.length).foldr max 0)).map fun j => rows.filterMap (·[j]?) :=
  (rfl)

/-- Transposing the empty list of rows yields the empty list. -/
@[simp]
theorem transposeRows_nil : transposeRows ([] : List (List α)) = [] := (rfl)

private theorem filterMap_getElem?_map {β : Type*} (f : α → β) (rows : List (List α))
    (j : ℕ) : (rows.map (List.map f)).filterMap (·[j]?) = (rows.filterMap (·[j]?)).map f := by
  induction rows with
  | nil => simp
  | cons row rows ih =>
    simp only [List.map_cons, List.filterMap_cons, List.getElem?_map]
    cases row[j]? <;> simp [ih]

/-- Transposing commutes with mapping a function over every cell. -/
theorem transposeRows_map {β : Type*} (f : α → β) (rows : List (List α)) :
    transposeRows (rows.map (List.map f)) = (transposeRows rows).map (List.map f) := by
  simp only [transposeRows_def, List.map_map, Function.comp_def, List.length_map]
  exact List.map_congr_left fun j _ => filterMap_getElem?_map f rows j

private theorem length_le_foldr_max {rows : List (List α)} {r : List α} (hr : r ∈ rows) :
    r.length ≤ (rows.map List.length).foldr max 0 := by
  induction rows with
  | nil => simp at hr
  | cons a rs ih =>
    simp only [List.map_cons, List.foldr_cons]
    rcases List.mem_cons.mp hr with rfl | hrs
    · exact le_max_left _ _
    · exact (ih hrs).trans (le_max_right _ _)

/-- In a tableau, every row has length at most the length of the first row. -/
theorem length_getD_le_headD [Preorder α] {rows : List (List α)} (h : rows.IsTableauRows)
    (i : ℕ) : (rows.getD i []).length ≤ (rows.headD []).length := by
  induction i with
  | zero => cases rows <;> simp [List.getD_eq_getElem?_getD]
  | succ i ih => exact (h.length_getD_succ_le i).trans ih

private theorem foldr_max_map_length_eq_headD [Preorder α] {rows : List (List α)}
    (h : rows.IsTableauRows) : (rows.map List.length).foldr max 0 = (rows.headD []).length := by
  induction rows with
  | nil => simp
  | cons row rows ih =>
    simp only [List.map_cons, List.foldr_cons, List.headD_cons]
    have hle : (rows.map List.length).foldr max 0 ≤ row.length := by
      cases rows with
      | nil => simp
      | cons lower rest => rw [ih h.tail]; exact (List.isTableauRows_cons.mp h).2.2.1.length_le
    exact max_eq_left hle

/-- On valid semistandard row tableaux, `RobinsonSchensted.transposeRows` agrees with the canonical
`Plactic.transposeTableau`. -/
theorem transposeRows_eq_transposeTableau [Preorder α] {rows : List (List α)}
    (h : rows.IsTableauRows) : transposeRows rows = Plactic.transposeTableau rows := by
  rw [transposeRows_def, Plactic.transposeTableau_def, foldr_max_map_length_eq_headD h]

/-- The number of rows of `transposeRows rows` equals the length of the first row of `rows`
whenever `rows` satisfies `List.IsTableauRows`. -/
@[simp]
theorem length_transposeRows [Preorder α] {rows : List (List α)} (h : rows.IsTableauRows) :
    (transposeRows rows).length = (rows.headD []).length := by
  rw [transposeRows_eq_transposeTableau h, Plactic.length_transposeTableau]

/-- Looking up cell `(j, i)` in `transposeRows rows` agrees with cell `(i, j)` in `rows`
whenever `rows` satisfies `List.IsTableauRows`. -/
theorem getElem?_getD_transposeRows [Preorder α] {rows : List (List α)} (h : rows.IsTableauRows)
    (i j : ℕ) : ((transposeRows rows).getD j [])[i]? = (rows.getD i [])[j]? := by
  rw [transposeRows_eq_transposeTableau h,
    Plactic.getElem?_getD_transposeTableau h.sortedGE_map_length j i]

/-- Each row `j` of `transposeRows rows` has length equal to the number of rows of `rows` of
length strictly greater than `j`. -/
theorem length_getD_transposeRows [Preorder α] {rows : List (List α)} (h : rows.IsTableauRows)
    (j : ℕ) : ((transposeRows rows).getD j []).length = rows.countP (fun r => j < r.length) := by
  rw [transposeRows_eq_transposeTableau h,
    Plactic.length_getD_transposeTableau h.sortedGE_map_length j]

private theorem flatten_take_append_filterMap_perm (rows : List (List α)) (k : ℕ) :
    ((rows.map (·.take k)).flatten ++ rows.filterMap (·[k]?)).Perm
      (rows.map (·.take (k + 1))).flatten := by
  induction rows with
  | nil => simp
  | cons row rows ihr =>
    simp only [List.map_cons, List.flatten_cons, List.filterMap_cons, List.take_add_one,
      List.append_assoc]
    refine List.Perm.append_left _ ?_
    cases row[k]? with
    | none =>
      simpa only [Option.toList_none, List.nil_append, ← List.take_add_one] using ihr
    | some a =>
      simp only [Option.toList_some, List.cons_append, List.nil_append]
      refine List.perm_middle.trans (List.Perm.cons a ?_)
      simpa only [← List.take_add_one] using ihr

private theorem flatten_map_take_perm (rows : List (List α)) (k : ℕ) :
    ((List.range k).map fun j => rows.filterMap (·[j]?)).flatten.Perm
      (rows.map (·.take k)).flatten := by
  induction k with
  | zero =>
    have hnil : (rows.map (List.take 0)).flatten = [] := by induction rows <;> simp [*]
    rw [List.range_zero, List.map_nil, List.flatten_nil, hnil]
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.flatten_append, List.map_singleton,
      List.flatten_singleton]
    exact (ih.append_right _).trans (flatten_take_append_filterMap_perm rows k)

/-- Transposing any list of rows preserves the multiset of its entries. -/
theorem flatten_transposeRows_perm (rows : List (List α)) :
    (transposeRows rows).flatten.Perm rows.flatten := by
  have hperm := flatten_map_take_perm rows ((rows.map List.length).foldr max 0)
  have htake : rows.map (·.take ((rows.map List.length).foldr max 0)) = rows :=
    (List.map_congr_left fun r hr => List.take_of_length_le (length_le_foldr_max hr)).trans
      (List.map_id rows)
  rwa [htake] at hperm

/-- Transposing a strict tableau yields a tableau satisfying `List.IsTableauRows`. -/
theorem isTableauRows_transposeRows [LinearOrder α] {rows : List (List α)}
    (h : rows.IsTableauRows) (hnodup : rows.flatten.Nodup) :
    (transposeRows rows).IsTableauRows := by
  rw [transposeRows_eq_transposeTableau h]
  have hC := Plactic.isTableauCols_transposeTableau h
  have hndC : (Plactic.transposeTableau rows).flatten.Nodup :=
    (Plactic.flatten_transposeTableau_perm h.sortedGE_map_length).nodup_iff.mpr hnodup
  refine ⟨hC.nil_notMem, fun col hcol => (hC.sortedLT col hcol).sortedLE, ?_⟩
  rw [List.isChain_iff_getElem]
  intro j hj
  have hleft := (List.isChain_iff_getElem.mp hC.isChain) j hj
  refine ⟨hleft.length_le, fun i hu hl => lt_of_le_of_ne (hleft.getElem_le i hu hl) ?_⟩
  intro heq
  have hdisj : List.Disjoint (Plactic.transposeTableau rows)[j]
      (Plactic.transposeTableau rows)[j + 1] :=
    (List.pairwise_iff_getElem.mp (List.nodup_flatten.mp hndC).2) j (j + 1)
      (Nat.lt_of_succ_lt hj) hj (Nat.lt_succ_self j)
  exact hdisj (List.getElem_mem hu) (heq ▸ List.getElem_mem hl)

/-- Two tableaux whose cells agree everywhere are equal. -/
theorem eq_of_getElem?_getD_eq [Preorder α] {A B : List (List α)} (hA : A.IsTableauRows)
    (hB : B.IsTableauRows) (h : ∀ i j : ℕ, (A.getD i [])[j]? = (B.getD i [])[j]?) : A = B := by
  have h0 : ∀ R : List (List α), R.IsTableauRows →
      ∀ i : ℕ, i < R.length ↔ ((R.getD i [])[0]?).isSome := fun R hR i => by
    by_cases hi : i < R.length
    · have hpos : 0 < R[i].length :=
        List.length_pos_iff.mpr fun hnil => hR.nil_notMem (hnil ▸ List.getElem_mem hi)
      simp [hi, List.getElem?_eq_getElem hpos]
    · simp [hi]
  have hlen : A.length = B.length := le_antisymm
    (not_lt.mp fun hlt => Nat.lt_irrefl B.length <| by
      have h1 := (h0 A hA B.length).mp hlt
      rwa [h B.length 0, ← h0 B hB B.length] at h1)
    (not_lt.mp fun hlt => Nat.lt_irrefl A.length <| by
      have h1 := (h0 B hB A.length).mp hlt
      rwa [← h A.length 0, ← h0 A hA A.length] at h1)
  refine List.ext_getElem hlen fun i hi₁ hi₂ => List.ext_getElem? fun j => ?_
  have hij := h i j
  rwa [List.getD_eq_getElem _ _ hi₁, List.getD_eq_getElem _ _ hi₂] at hij

/-- Transposing a strict tableau twice recovers the original tableau. -/
theorem transposeRows_transposeRows [LinearOrder α] {rows : List (List α)}
    (h : rows.IsTableauRows) (hnodup : rows.flatten.Nodup) :
    transposeRows (transposeRows rows) = rows := by
  rw [transposeRows_eq_transposeTableau (isTableauRows_transposeRows h hnodup),
    transposeRows_eq_transposeTableau h, Plactic.transposeTableau_transposeTableau_of_rows h]

/-- A lower bound on `countP` when the first `m` rows are strictly longer than `k`. -/
theorem le_countP_length_of_forall {l : List (List α)} {m k : ℕ}
    (hm : ∀ i < m, k < (l.getD i []).length) :
    m ≤ l.countP (fun row => decide (k < row.length)) := by
  induction l generalizing m with
  | nil =>
    cases m with
    | zero => simp
    | succ m => have := hm 0 (Nat.zero_lt_succ m); simp at this
  | cons row rs ih =>
    cases m with
    | zero => simp
    | succ m =>
      have hm0 : k < row.length := hm 0 (Nat.zero_lt_succ m)
      simp only [List.countP_cons, decide_eq_true_eq, ite_eq_left hm0]
      have hsub := ih fun i hi => by simpa using hm (i + 1) (Nat.succ_lt_succ hi)
      omega

private theorem countP_lt_length_eq [Preorder α] {rows : List (List α)} (h : rows.IsTableauRows)
    {x : α} {s : ℕ} (hs : s ≤ rows.length) (happ : (appendToRow x s rows).IsTableauRows) :
    rows.countP (fun r => decide ((rows.getD s []).length < r.length)) = s := by
  induction rows generalizing s with
  | nil => obtain rfl : s = 0 := Nat.eq_zero_of_le_zero (by simpa using hs); simp
  | cons r rs ih =>
    cases s with
    | zero =>
      simp only [List.getD_cons_zero, List.countP_cons, lt_irrefl, decide_false, Bool.false_eq_true,
        ↓reduceIte, Nat.add_zero]
      rw [List.countP_eq_zero]
      intro r' hr' hlt
      rw [decide_eq_true_eq] at hlt
      have := (length_le_foldr_max hr').trans
        ((foldr_max_map_length_eq_headD h.tail).symm ▸
          (List.isTableauRows_cons.mp h).2.2.1.length_le)
      omega
    | succ s =>
      simp only [List.getD_cons_succ, List.countP_cons, decide_eq_true_eq]
      have hs' : s ≤ rs.length := by simpa using hs
      rw [appendToRow_succ_cons] at happ
      have hlt : (rs.getD s []).length < r.length := by
        have hab := (List.isTableauRows_cons.mp happ).2.2.1.length_le
        have hle := antitone_nat_of_succ_le (f := fun i => ((appendToRow x s rs).getD i []).length)
          happ.tail.length_getD_succ_le (Nat.zero_le s)
        dsimp only at hle
        rw [getD_appendToRow x hs' s, ite_eq_left rfl, List.length_append, List.length_singleton]
          at hle
        rw [List.headD_eq_getD] at hab
        omega
      rw [ite_eq_left hlt, ih h.tail hs' happ.tail, Nat.add_comm]

/-- Transposing after appending a letter to row `s` appends that letter to the column at index
`(rows.getD s []).length`. -/
theorem transposeRows_appendToRow [LinearOrder α] {rows : List (List α)}
    (h : rows.IsTableauRows) (hnodup : rows.flatten.Nodup) {x : α} (hx : x ∉ rows.flatten)
    {s : ℕ} (hs : s ≤ rows.length) (happ : (appendToRow x s rows).IsTableauRows) :
    transposeRows (appendToRow x s rows) =
      appendToRow x (rows.getD s []).length (transposeRows rows) := by
  set c := (rows.getD s []).length
  have ht : (transposeRows rows).IsTableauRows := isTableauRows_transposeRows h hnodup
  have hc_le : c ≤ (transposeRows rows).length := by
    rw [length_transposeRows h]; exact length_getD_le_headD h s
  have hcount : ((transposeRows rows).getD c []).length = s := by
    rw [length_getD_transposeRows h c]; exact countP_lt_length_eq h hs happ
  have hnd_app : (appendToRow x s rows).flatten.Nodup :=
    (flatten_appendToRow_perm x s rows).nodup_iff.mpr (List.nodup_append.mpr
      ⟨hnodup, List.nodup_singleton x, fun a ha b hb eq =>
        hx ((List.mem_singleton.mp hb) ▸ eq ▸ ha)⟩)
  have hget_app_eq : ∀ j i, ((appendToRow x s rows).getD j [])[i]? =
      if j = s ∧ i = c then some x else (rows.getD j [])[i]? := fun j i => by
    rw [getD_appendToRow x hs j]
    by_cases hjs : j = s
    · subst hjs
      by_cases hic : i = c
      · subst hic; simp [c]
      · simp only [↓reduceIte, true_and, hic]
        by_cases hi_lt : i < c
        · rw [List.getElem?_append_left (by omega)]
        · have hi_gt : c + 1 ≤ i := by omega
          have hlen_app : (rows.getD j [] ++ [x]).length ≤ i := by
            rw [List.length_append, List.length_singleton]; exact hi_gt
          rw [List.getElem?_eq_none hlen_app, List.getElem?_eq_none (not_lt.mp hi_lt)]
    · simp [hjs]
  have happ_t : (appendToRow x c (transposeRows rows)).IsTableauRows := by
    refine ht.appendToRow ?_ ?_
    · intro z hz
      rw [List.mem_iff_getElem] at hz
      obtain ⟨i, hi, rfl⟩ := hz
      have his : i < s := hcount ▸ hi
      have hget := getElem?_getD_transposeRows h i c
      rw [List.getElem?_eq_getElem hi] at hget
      have hlen_app : s < (appendToRow x s rows).length := by rw [length_appendToRow x hs]; omega
      have habove := List.pairwise_iff_getElem.mp happ.isChain.pairwise i s
        (his.trans hlen_app) hlen_app his
      have hsi : c < ((appendToRow x s rows)[s]'hlen_app).length := by
        rw [← List.getD_eq_getElem _ _ hlen_app, getD_appendToRow x hs s, ite_eq_left rfl,
          List.length_append, List.length_singleton]
        omega
      have hlt := habove.getElem_lt c (hsi.trans_le habove.length_le) hsi
      have h1 : ((appendToRow x s rows)[i]'(his.trans hlen_app))[c]? = (rows.getD i [])[c]? := by
        rw [← List.getD_eq_getElem _ _ (his.trans hlen_app), hget_app_eq,
          ite_eq_right (fun hh => his.ne hh.1)]
      have h2 : ((appendToRow x s rows)[s]'hlen_app)[c]? = some x := by
        rw [← List.getD_eq_getElem _ _ hlen_app, hget_app_eq, ite_eq_left ⟨rfl, rfl⟩]
      have hv1 : ((appendToRow x s rows)[i]'(his.trans hlen_app))[c]'(
          hsi.trans_le habove.length_le) = ((transposeRows rows).getD c [])[i] :=
        Option.some.inj ((List.getElem?_eq_getElem (hsi.trans_le habove.length_le)).symm.trans
          (h1.trans hget.symm))
      have hv2 : ((appendToRow x s rows)[s]'hlen_app)[c]'hsi = x :=
        Option.some.inj ((List.getElem?_eq_getElem hsi).symm.trans h2)
      exact (hv1 ▸ hv2 ▸ hlt).le
    · intro k hk
      have hk_lt : k < c := by omega
      have hk_len : s < ((transposeRows rows).getD k []).length := by
        rw [length_getD_transposeRows h k]
        have hslen : s < rows.length := lt_of_not_ge fun hge => by
          have hc0 : c = 0 := by rw [show c = (rows.getD s []).length from rfl,
            List.getD_eq_default _ _ hge, List.length_nil]
          omega
        refine le_countP_length_of_forall fun i hi => lt_of_lt_of_le hk_lt ?_
        exact antitone_nat_of_succ_le (f := fun j => (rows.getD j []).length)
          h.length_getD_succ_le (Nat.le_of_lt_succ hi)
      have hval : ((transposeRows rows).getD k [])[s] = (rows.getD s [])[k] :=
        Option.some.inj ((List.getElem?_eq_getElem hk_len).symm.trans
          ((getElem?_getD_transposeRows h s k).trans (List.getElem?_eq_getElem hk_lt)))
      have hs_app : s < (appendToRow x s rows).length := by rw [length_appendToRow x hs]; omega
      have hsorted := (happ.sortedLE _ (List.getElem_mem hs_app)).sortedLT_of_nodup
        ((List.nodup_flatten.mp hnd_app).1 _ (List.getElem_mem hs_app))
      have hrow_s : (appendToRow x s rows)[s] = rows.getD s [] ++ [x] := by
        rw [← List.getD_eq_getElem _ _ hs_app, getD_appendToRow x hs s, ite_eq_left rfl]
      have hk_len_s : k < (appendToRow x s rows)[s].length := by
        rw [hrow_s, List.length_append, List.length_singleton]; omega
      have hc_len_s : c < (appendToRow x s rows)[s].length := by
        rw [hrow_s, List.length_append, List.length_singleton]; omega
      have hlt := List.pairwise_iff_getElem.mp hsorted.pairwise k c hk_len_s hc_len_s hk_lt
      have hlhs : (appendToRow x s rows)[s][k]'hk_len_s = (rows.getD s [])[k] := by
        simp only [hrow_s, List.getElem_append_left hk_lt]
      have hrhs : (appendToRow x s rows)[s][c]'hc_len_s = x := by
        simp [hrow_s, c]
      refine ⟨by rw [hcount]; exact hk_len, ?_⟩
      simpa only [hcount, hval, hlhs, hrhs] using hlt
  refine eq_of_getElem?_getD_eq (isTableauRows_transposeRows happ hnd_app) happ_t fun i j => ?_
  rw [getElem?_getD_transposeRows happ j i, hget_app_eq j i, getD_appendToRow x hc_le i]
  by_cases hi : i = c
  · subst hi
    rw [ite_eq_left rfl]
    rcases lt_trichotomy j s with hj | rfl | hj
    · rw [List.getElem?_append_left (hcount ▸ hj), getElem?_getD_transposeRows h j c,
        ite_eq_right (fun hh => hj.ne hh.1)]
    · simp only [and_self, ↓reduceIte, ← hcount, List.getElem?_append_right le_rfl, Nat.sub_self,
        List.getElem?_cons_zero]
    · have hlen_app : ((transposeRows rows).getD c [] ++ [x]).length ≤ j := by
        rw [List.length_append, List.length_singleton, hcount]; exact hj
      rw [ite_eq_right (fun hh => hj.ne' hh.1), List.getElem?_eq_none hlen_app]
      have hlen_j : (rows.getD j []).length ≤ c :=
        antitone_nat_of_succ_le (f := fun m => (rows.getD m []).length)
          h.length_getD_succ_le hj.le
      exact List.getElem?_eq_none hlen_j
  · rw [ite_eq_right (fun hh => hi hh.2), ite_eq_right hi, getElem?_getD_transposeRows h j i]

end TransposeRows

/-! ### Column insertion -/

section ColInsert

variable {α : Type*} [LinearOrder α]

/-- Schensted column insertion `x → rows`, defined via transposed row insertion. -/
def colInsert (x : α) (rows : List (List α)) : List (List α) :=
  transposeRows (rowInsert x (transposeRows rows))

/-- Column index of the new cell added by `RobinsonSchensted.colInsert`. -/
def colInsertIndex (x : α) (rows : List (List α)) : ℕ :=
  rowInsertIndex x (transposeRows rows)

/-- Row index of the new cell added by `RobinsonSchensted.colInsert`. -/
def colInsertRow (x : α) (rows : List (List α)) : ℕ :=
  ((transposeRows rows).getD (colInsertIndex x rows) []).length

/-- Unfolding lemma for `RobinsonSchensted.colInsert`. -/
theorem colInsert_def (x : α) (rows : List (List α)) :
    colInsert x rows = transposeRows (rowInsert x (transposeRows rows)) := (rfl)

/-- Unfolding lemma for `RobinsonSchensted.colInsertIndex`. -/
theorem colInsertIndex_def (x : α) (rows : List (List α)) :
    colInsertIndex x rows = rowInsertIndex x (transposeRows rows) := (rfl)

/-- Unfolding lemma for `RobinsonSchensted.colInsertRow`. -/
theorem colInsertRow_def (x : α) (rows : List (List α)) :
    colInsertRow x rows = ((transposeRows rows).getD (colInsertIndex x rows) []).length := (rfl)

/-- Column insertion into the empty tableau gives a one-cell tableau. -/
@[simp]
theorem colInsert_nil (x : α) : colInsert x ([] : List (List α)) = [[x]] := by
  simp [colInsert_def, transposeRows_def]

/-- Column-inserting into the empty tableau places the new cell at column `0`. -/
@[simp]
theorem colInsertIndex_nil (x : α) : colInsertIndex x ([] : List (List α)) = 0 := by
  simp [colInsertIndex_def, transposeRows_def]

/-- Column-inserting into the empty tableau places the new cell at row `0`. -/
@[simp]
theorem colInsertRow_nil (x : α) : colInsertRow x ([] : List (List α)) = 0 := by
  simp [colInsertRow_def]

/-- Column insertion preserves the multiset of tableau entries. -/
theorem flatten_colInsert_perm (x : α) (rows : List (List α)) :
    (colInsert x rows).flatten.Perm (x :: rows.flatten) :=
  (flatten_transposeRows_perm _).trans
    ((flatten_rowInsert_perm x _).trans ((flatten_transposeRows_perm rows).cons x))

private theorem rowBump_eq_colBump_of_notMem {x : α} {col : List α} (hx : x ∉ col) :
    rowBump x col = Plactic.colBump x col := by
  induction col with
  | nil => simp
  | cons y col ih =>
    have hxy : x ≠ y := fun h => hx (h ▸ List.mem_cons_self)
    have hlt : x < y ↔ x ≤ y := ⟨le_of_lt, fun h => lt_of_le_of_ne h hxy⟩
    simp only [rowBump_cons, Plactic.colBump_cons, hlt,
      ih (fun h => hx (List.mem_cons_of_mem y h))]

private theorem rowInsert_eq_colInsertCols_of_nodup {x : α} {cols : List (List α)}
    (hnd : cols.flatten.Nodup) (hx : x ∉ cols.flatten) :
    rowInsert x cols = Plactic.colInsertCols x cols := by
  induction cols generalizing x with
  | nil => simp
  | cons col cols ih =>
    have hx_col : x ∉ col := fun h => hx (List.mem_flatten_of_mem List.mem_cons_self h)
    have hnd_cols : cols.flatten.Nodup := (List.nodup_append.mp (by simpa using hnd)).2.1
    have hdisj : ∀ a ∈ col, ∀ b ∈ cols.flatten, a ≠ b :=
      (List.nodup_append.mp (by simpa using hnd)).2.2
    have hbump : rowBump x col = Plactic.colBump x col := rowBump_eq_colBump_of_notMem hx_col
    cases hb : (Plactic.colBump x col).2 with
    | none =>
      have hrb : (rowBump x col).2 = none := hbump ▸ hb
      rw [rowInsert_cons_of_eq_none cols hrb, Plactic.colInsertCols_cons_of_eq_none cols hb, hbump]
    | some y =>
      have hrb : (rowBump x col).2 = some y := hbump ▸ hb
      have hy_col : y ∈ col := Plactic.mem_of_colBump_snd_eq_some hb
      have hy_not : y ∉ cols.flatten := fun hy => hdisj y hy_col y hy rfl
      rw [rowInsert_cons_of_eq_some cols hrb, Plactic.colInsertCols_cons_of_eq_some cols hb,
        hbump, ih hnd_cols hy_not]

/-- On duplicate-free semistandard tableaux with a fresh letter `x ∉ rows.flatten`,
`RobinsonSchensted.colInsert` coincides with the canonical `Plactic.colInsert`. -/
theorem colInsert_eq_plactic_colInsert (x : α) {rows : List (List α)} (h : rows.IsTableauRows)
    (hnodup : rows.flatten.Nodup) (hx : x ∉ rows.flatten) :
    colInsert x rows = Plactic.colInsert x rows := by
  have hperm := Plactic.flatten_transposeTableau_perm h.sortedGE_map_length
  have hnd' : (Plactic.transposeTableau rows).flatten.Nodup := hperm.nodup_iff.mpr hnodup
  have hx' : x ∉ (Plactic.transposeTableau rows).flatten := fun hm => hx (hperm.subset hm)
  have hT := isTableauRows_transposeRows h hnodup
  rw [colInsert_def, transposeRows_eq_transposeTableau h,
    rowInsert_eq_colInsertCols_of_nodup hnd' hx',
    transposeRows_eq_transposeTableau
      (by rw [← rowInsert_eq_colInsertCols_of_nodup hnd' hx', ← transposeRows_eq_transposeTableau h]
          exact hT.rowInsert x),
    Plactic.colInsert_def]

/-- Column insertion into a strict tableau yields a strict tableau. -/
theorem isTableauRows_colInsert (x : α) {rows : List (List α)} (h : rows.IsTableauRows)
    (hnodup : rows.flatten.Nodup) (hx : x ∉ rows.flatten) :
    (colInsert x rows).IsTableauRows :=
  colInsert_eq_plactic_colInsert x h hnodup hx ▸ h.colInsert x

/-- Transposing a column insertion yields row insertion on the transposed tableau. -/
theorem transposeRows_colInsert (x : α) {rows : List (List α)} (h : rows.IsTableauRows)
    (hnodup : rows.flatten.Nodup) (hx : x ∉ rows.flatten) :
    transposeRows (colInsert x rows) = rowInsert x (transposeRows rows) := by
  have hperm := Plactic.flatten_transposeTableau_perm h.sortedGE_map_length
  rw [colInsert_eq_plactic_colInsert x h hnodup hx,
    transposeRows_eq_transposeTableau (h.colInsert x), Plactic.transposeTableau_colInsert h x,
    transposeRows_eq_transposeTableau h,
    rowInsert_eq_colInsertCols_of_nodup (hperm.nodup_iff.mpr hnodup)
      (fun hm => hx (hperm.subset hm))]

/-- Column-inserting into a transposed tableau transposes row insertion. -/
theorem colInsert_transposeRows (x : α) {rows : List (List α)} (h : rows.IsTableauRows)
    (hnodup : rows.flatten.Nodup) :
    colInsert x (transposeRows rows) = transposeRows (rowInsert x rows) := by
  rw [colInsert_def, transposeRows_transposeRows h hnodup]

/-- Counting rows of `rowInsert x rows` strictly longer than `i`. -/
theorem countP_rowInsert (x : α) (rows : List (List α)) (i : ℕ) :
    (rowInsert x rows).countP (fun r => decide (i < r.length)) =
      rows.countP (fun r => decide (i < r.length)) +
        if i = (rows.getD (rowInsertIndex x rows) []).length then 1 else 0 := by
  induction rows generalizing x with
  | nil => simp [Nat.lt_one_iff, eq_comm]
  | cons row rows ih =>
    have hlen := length_rowBump x row
    cases hb : (rowBump x row).2 with
    | none =>
      rw [hb, Option.toList_none, List.length_nil, Nat.add_zero] at hlen
      rw [rowInsert_cons_of_eq_none _ hb, rowInsertIndex_cons_of_eq_none _ hb, List.getD_cons_zero]
      simp only [List.countP_cons, decide_eq_true_eq, hlen]
      by_cases h1 : i < row.length <;> by_cases h2 : i = row.length <;> simp [h1, h2] <;> omega
    | some y =>
      rw [hb, Option.toList_some, List.length_singleton] at hlen
      have hlen' : (rowBump x row).1.length = row.length := Nat.add_right_cancel hlen
      rw [rowInsert_cons_of_eq_some _ hb, rowInsertIndex_cons_of_eq_some _ hb, List.getD_cons_succ]
      simp only [List.countP_cons, decide_eq_true_eq, hlen']
      rw [ih y]; omega

/-- Each row `i` of `colInsert x rows` gains one entry iff `i = colInsertRow x rows`. -/
theorem length_getD_colInsert (x : α) {rows : List (List α)} (h : rows.IsTableauRows)
    (hnodup : rows.flatten.Nodup) (i : ℕ) :
    ((colInsert x rows).getD i []).length =
      (rows.getD i []).length + if i = colInsertRow x rows then 1 else 0 := by
  have ht := isTableauRows_transposeRows h hnodup
  rw [colInsert_def, length_getD_transposeRows (ht.rowInsert x) i,
    countP_rowInsert x (transposeRows rows) i, colInsertRow_def, colInsertIndex_def]
  have hr : ((transposeRows rows).countP fun r => decide (i < r.length)) =
      (rows.getD i []).length := by
    rw [← length_getD_transposeRows ht i, transposeRows_transposeRows h hnodup]
  rw [hr]

/-- Column-inserting a strictly largest element `k` places it at the bottom of column `0`. -/
theorem colInsert_of_forall_lt {k : α} {rows : List (List α)} (h : rows.IsTableauRows)
    (hnodup : rows.flatten.Nodup) (hk : ∀ z ∈ rows.flatten, z < k) :
    colInsert k rows = appendToRow k rows.length rows := by
  have ht := isTableauRows_transposeRows h hnodup
  have hnd_t : (transposeRows rows).flatten.Nodup :=
    (flatten_transposeRows_perm rows).nodup_iff.mpr hnodup
  have hhead : ∀ z ∈ (transposeRows rows).headD [], z ≤ k := fun z hz => by
    cases htr : transposeRows rows with
    | nil => simp [htr] at hz
    | cons r rs =>
      rw [htr, List.headD_cons] at hz
      exact (hk z ((flatten_transposeRows_perm rows).subset
        (htr ▸ List.mem_flatten_of_mem List.mem_cons_self hz))).le
  have hins : rowInsert k (transposeRows rows) = appendToRow k 0 (transposeRows rows) :=
    rowInsert_of_forall_le hhead
  have hnot_t : k ∉ (transposeRows rows).flatten := fun hm =>
    lt_irrefl k (hk k ((flatten_transposeRows_perm rows).subset hm))
  have happ : (appendToRow k 0 (transposeRows rows)).IsTableauRows := by
    rw [← hins]; exact ht.rowInsert k
  rw [colInsert_def, hins, transposeRows_appendToRow ht hnd_t hnot_t (Nat.zero_le _) happ,
    transposeRows_transposeRows h hnodup, length_getD_transposeRows h 0,
    List.countP_eq_length.mpr fun r hr => decide_eq_true_eq.mpr
      (List.length_pos_iff.mpr fun h0 => h.nil_notMem (h0 ▸ hr))]

/-- Computing `colInsertIndex x` after appending a strictly larger element `k` at row `s`. -/
theorem colInsertIndex_appendToRow {x k : α} {s : ℕ} {rows : List (List α)}
    (h : rows.IsTableauRows) (hnodup : rows.flatten.Nodup) (hxk : x < k)
    (hk : ∀ z ∈ rows.flatten, z < k) (hs : s ≤ rows.length)
    (happ : (appendToRow k s rows).IsTableauRows) :
    colInsertIndex x (appendToRow k s rows) =
      if colInsertIndex x rows = (rows.getD s []).length then
        (rows.getD s []).length + 1
      else colInsertIndex x rows := by
  have hnot : k ∉ rows.flatten := fun hm => lt_irrefl k (hk k hm)
  have hc_le : (rows.getD s []).length ≤ (transposeRows rows).length := by
    rw [length_transposeRows h]; exact length_getD_le_headD h s
  have hz_t : ∀ z ∈ (transposeRows rows).flatten, z < k := fun z hz =>
    hk z ((flatten_transposeRows_perm rows).subset hz)
  rw [colInsertIndex_def, transposeRows_appendToRow h hnodup hnot hs happ,
    rowInsertIndex_appendToRow hxk hz_t hc_le]
  rfl

/-- Column-inserting `x < k` commutes with appending a maximal element `k` at a corner `s`. -/
theorem colInsert_appendToRow {x k : α} {s : ℕ} {rows : List (List α)}
    (h : rows.IsTableauRows) (hnodup : rows.flatten.Nodup) (hx : x ∉ rows.flatten)
    (hxk : x < k) (hk : ∀ z ∈ rows.flatten, z < k) (hs : s ≤ rows.length)
    (happ : (appendToRow k s rows).IsTableauRows) :
    colInsert x (appendToRow k s rows) =
      appendToRow k
        ((rowInsert x (transposeRows rows)).getD
          (if colInsertIndex x rows = (rows.getD s []).length then
            (rows.getD s []).length + 1
          else (rows.getD s []).length) []).length
        (colInsert x rows) := by
  have hnot : k ∉ rows.flatten := fun hm => lt_irrefl k (hk k hm)
  have htr := transposeRows_appendToRow h hnodup hnot hs happ
  have hc_le : (rows.getD s []).length ≤ (transposeRows rows).length := by
    rw [length_transposeRows h]; exact length_getD_le_headD h s
  have hz_t : ∀ z ∈ (transposeRows rows).flatten, z < k := fun z hz =>
    hk z ((flatten_transposeRows_perm rows).subset hz)
  have ht := isTableauRows_transposeRows h hnodup
  have hnd_t : (transposeRows rows).flatten.Nodup :=
    (flatten_transposeRows_perm rows).nodup_iff.mpr hnodup
  have hR_nd : (rowInsert x (transposeRows rows)).flatten.Nodup :=
    (flatten_rowInsert_perm x _).nodup_iff.mpr
      (List.nodup_cons.mpr ⟨fun xm => hx ((flatten_transposeRows_perm rows).subset xm), hnd_t⟩)
  have hk_R : k ∉ (rowInsert x (transposeRows rows)).flatten := by
    rw [(flatten_rowInsert_perm x _).mem_iff, List.mem_cons]
    rintro (rfl | hz)
    · exact hxk.ne rfl
    · exact lt_irrefl k (hz_t k hz)
  have hnd_app : (appendToRow k s rows).flatten.Nodup :=
    (flatten_appendToRow_perm k s rows).nodup_iff.mpr
      (List.nodup_append.mpr ⟨hnodup, List.nodup_singleton k, fun a ha b hb eq =>
        hnot ((List.mem_singleton.mp hb) ▸ eq ▸ ha)⟩)
  have happ' : (appendToRow k
      (if rowInsertIndex x (transposeRows rows) = (rows.getD s []).length then
        (rows.getD s []).length + 1
      else (rows.getD s []).length) (rowInsert x (transposeRows rows))).IsTableauRows := by
    rw [← rowInsert_appendToRow hxk hz_t, ← htr]
    exact (isTableauRows_transposeRows happ hnd_app).rowInsert x
  rw [colInsert_def, htr, rowInsert_appendToRow hxk hz_t]
  exact transposeRows_appendToRow (ht.rowInsert x) hR_nd hk_R (le_length_rowInsert x hc_le) happ'

end ColInsert

end RobinsonSchensted
