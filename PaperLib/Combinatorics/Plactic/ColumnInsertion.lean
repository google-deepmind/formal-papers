/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import TauCeti.Combinatorics.Young.RobinsonSchensted

/-!
# Schensted Column Insertion and Row-Count Dominance

This module develops Schensted column insertion (left insertion `x → T`) on semistandard Young
tableaux together with the transpose bridge between row-list and column-list tableau encodings,
the column reading word identity, and partial-sum dominance inequalities for letter multiplicities
across rows under both row insertion and column insertion.

## Main declarations

- `Plactic.colBump`: local column-bumping step replacing the first entry weakly greater than `x`
  in a column (or appending `x` when all entries are strictly smaller).
- `List.IsColLeft`, `List.IsTableauCols`: column-list encoding of a semistandard tableau (nonempty
  strictly increasing columns with weakly decreasing lengths and weakly increasing rows).
- `Plactic.transposeTableau`: matrix transpose of Ferrers-shaped lists of rows or columns, giving
  mutual inverses between `List.IsTableauRows` and `List.IsTableauCols`.
- `Plactic.colInsertCols`, `Plactic.colInsert`: Schensted column insertion on column lists and on
  row-list tableaux, preserving semistandardness and letter content.
- `Plactic.colReadingWord`, `Plactic.robinsonSchensted_fst_colReadingWord`: bottom-to-top,
  left-to-right column reading word and proof that its Robinson--Schensted insertion tableau
  recovers `transposeTableau cols`.
- `Plactic.sum_count_rowInsert_le`, `Plactic.sum_count_colInsert_ge`: for any `b ≠ a` and cutoff
  `k`, row insertion `rowInsert a T` weakly decreases the count of `b` in the top `k` rows, whereas
  column insertion `colInsert a T` weakly increases it.

## References

* C. Schensted, *Longest increasing and decreasing subsequences*, Canad. J. Math. 13 (1961),
  179--191.
* W. Fulton, *Young Tableaux*, Cambridge University Press (1997), Section 1.2 and Appendix A.2.
* B. E. Sagan, *The Symmetric Group*, 2nd ed., Springer GTM 203 (2001), Sections 3.2 and 3.3.
* Bruce E. Sagan, Alexander N. Wilson, *Centralizers in the plactic monoid*, arXiv:2410.20460
  (2024) (source licensed under CC BY 4.0).
-/

public section

namespace List

section ColumnPredicates

variable {α : Type*}

/-- Column `left` can sit immediately to the left of column `right` in a semistandard tableau:
`right` is no longer than `left`, and each entry of `right` is at least the entry to its left. -/
structure IsColLeft [LE α] (left right : List α) : Prop where
  /-- The right column is no longer than the left column. -/
  length_le : right.length ≤ left.length
  /-- Each entry of the right column is at least the entry in the same row of the left column. -/
  getElem_le : ∀ (i : ℕ) (hl : i < left.length) (hr : i < right.length), left[i] ≤ right[i]

/-- Any column can sit to the left of the empty column. -/
@[simp]
theorem isColLeft_nil [LE α] (left : List α) : left.IsColLeft [] :=
  ⟨by simp, fun _ _ hr ↦ absurd hr (Nat.not_lt_zero _)⟩

/-- Lengthening the left column preserves `List.IsColLeft`. -/
theorem IsColLeft.append_right [LE α] {left right : List α} (h : left.IsColLeft right)
    (extra : List α) : (left ++ extra).IsColLeft right := by
  refine ⟨by simpa using h.length_le.trans (Nat.le_add_right _ _), fun i hl hr ↦ ?_⟩
  rw [getElem_append_left (hr.trans_le h.length_le)]
  exact h.getElem_le i _ hr

/-- `List.IsColLeft` is transitive over any preordered alphabet. -/
theorem IsColLeft.trans [Preorder α] {c₁ c₂ c₃ : List α}
    (h₁ : c₁.IsColLeft c₂) (h₂ : c₂.IsColLeft c₃) : c₁.IsColLeft c₃ :=
  ⟨h₂.length_le.trans h₁.length_le, fun i h₁i h₃i ↦
    (h₁.getElem_le i h₁i (h₃i.trans_le h₂.length_le)).trans (h₂.getElem_le i _ h₃i)⟩

instance [Preorder α] : IsTrans (List α) IsColLeft :=
  ⟨fun _ _ _ ↦ IsColLeft.trans⟩

/-- The columns, listed from left to right, of a semistandard tableau: every column is nonempty
and strictly increasing, and each column sits to the left of the next via `List.IsColLeft`. -/
structure IsTableauCols [Preorder α] (cols : List (List α)) : Prop where
  /-- No column is empty. -/
  nil_notMem : [] ∉ cols
  /-- Every column is strictly increasing from top to bottom. -/
  sortedLT : ∀ col ∈ cols, col.SortedLT
  /-- Each column sits to the left of the next one. -/
  isChain : cols.IsChain IsColLeft

end ColumnPredicates

section PreorderCols

variable {α : Type*} [Preorder α]

/-- The empty list of columns forms a valid column tableau. -/
@[simp]
theorem isTableauCols_nil : IsTableauCols ([] : List (List α)) :=
  ⟨by simp, by simp, .nil⟩

/-- Recursive characterization of `List.IsTableauCols` on `col :: cols`. -/
theorem isTableauCols_cons {col : List α} {cols : List (List α)} :
    IsTableauCols (col :: cols) ↔ col ≠ [] ∧ col.SortedLT ∧ col.IsColLeft (cols.headD []) ∧
      IsTableauCols cols := by
  constructor
  · rintro ⟨hne, hs, hc⟩
    rw [isChain_cons] at hc
    refine ⟨fun h ↦ hne (h ▸ mem_cons_self), hs _ mem_cons_self, ?_,
      ⟨fun h ↦ hne (mem_cons_of_mem _ h), fun c hc' ↦ hs c (mem_cons_of_mem _ hc'), hc.2⟩⟩
    cases cols with
    | nil => exact isColLeft_nil col
    | cons right cols => exact hc.1 right rfl
  · rintro ⟨hne, hs, hleft, hcols⟩
    refine ⟨?_, ?_, isChain_cons.mpr ⟨?_, hcols.isChain⟩⟩
    · intro h
      rcases mem_cons.mp h with h | h
      · exact hne h.symm
      · exact hcols.nil_notMem h
    · simpa using ⟨hs, hcols.sortedLT⟩
    · cases cols with
      | nil => simp
      | cons right cols => simpa using hleft

/-- Deleting the leftmost column of a column tableau leaves a column tableau. -/
theorem IsTableauCols.tail {col : List α} {cols : List (List α)}
    (h : IsTableauCols (col :: cols)) : IsTableauCols cols :=
  (isTableauCols_cons.mp h).2.2.2

/-- The column lengths of a column tableau form a weakly decreasing list. -/
theorem IsTableauCols.sortedGE_map_length {cols : List (List α)} (h : IsTableauCols cols) :
    (cols.map List.length).SortedGE :=
  (isChain_map_of_isChain List.length (fun _ _ hleft ↦ hleft.length_le) h.isChain).sortedGE

/-- Each column of a column tableau sits to the left of the next column (reading out-of-range
columns as empty). -/
theorem IsTableauCols.isColLeft_getD {cols : List (List α)} (h : IsTableauCols cols) (j : ℕ) :
    (cols.getD j []).IsColLeft (cols.getD (j + 1) []) := by
  induction cols generalizing j with
  | nil => simp
  | cons col cols ih =>
    obtain ⟨-, -, hleft, hcols⟩ := isTableauCols_cons.mp h
    cases j with
    | zero =>
      cases cols with
      | nil => simp
      | cons right cols => simpa using hleft
    | succ j => simpa using ih hcols j

end PreorderCols

end List

namespace Plactic

open TauCeti

open List

/-! ### Local column bumping -/

section ColBump

variable {α : Type*} [LinearOrder α]

/-- Insert `x` into a strictly increasing column `col`, replacing and bumping the first entry
weakly greater than `x`, or appending `x` at the bottom when all entries are strictly smaller. -/
@[expose] def colBump (x : α) : List α → List α × Option α
  | [] => ([x], none)
  | y :: col => if x ≤ y then (x :: col, some y) else
      let result := colBump x col
      (y :: result.1, result.2)

/-- Definitional unfolding of `Plactic.colBump`. -/
theorem colBump_def (x : α) (col : List α) :
    colBump x col = match col with
      | [] => ([x], none)
      | y :: col => if x ≤ y then (x :: col, some y) else
          let result := colBump x col
          (y :: result.1, result.2) := by
  cases col <;> rfl

@[simp]
theorem colBump_nil (x : α) : colBump x [] = ([x], none) := rfl

theorem colBump_cons (x y : α) (col : List α) :
    colBump x (y :: col) = if x ≤ y then (x :: col, some y) else
      (y :: (colBump x col).1, (colBump x col).2) := rfl

@[simp]
theorem colBump_cons_of_le {x y : α} (col : List α) (h : x ≤ y) :
    colBump x (y :: col) = (x :: col, some y) := by
  simp [colBump_cons, h]

@[simp]
theorem colBump_cons_of_lt {x y : α} (col : List α) (h : y < x) :
    colBump x (y :: col) = (y :: (colBump x col).1, (colBump x col).2) := by
  simp [colBump_cons, not_le.mpr h]

/-- A prefix whose entries are strictly smaller than `x` is passed unchanged by `colBump`. -/
theorem colBump_append (x : α) (before col : List α) (h : ∀ z ∈ before, z < x) :
    colBump x (before ++ col) = (before ++ (colBump x col).1, (colBump x col).2) := by
  induction before with
  | nil => simp
  | cons z before ih => simp_all

/-- Column bumping appends without bumping precisely when every entry is strictly less than `x`. -/
@[simp]
theorem colBump_snd_eq_none_iff (x : α) (col : List α) :
    (colBump x col).2 = none ↔ ∀ z ∈ col, z < x := by
  induction col with
  | nil => simp
  | cons y col ih =>
    by_cases h : x ≤ y
    · simp [colBump_cons_of_le col h, not_lt.mpr h]
    · simp [colBump_cons_of_lt col (not_le.mp h), ih, not_le.mp h]

/-- When every entry of `col` is strictly less than `x`, `colBump` appends `x` at the bottom. -/
theorem colBump_of_forall_lt (x : α) (col : List α) (h : ∀ z ∈ col, z < x) :
    colBump x col = (col ++ [x], none) := by
  simpa using colBump_append x col [] h

/-- Split characterization of a column bump: a prefix strictly less than `x` is followed by the
first entry `y ≥ x`, which is replaced by `x` and bumped. -/
theorem colBump_eq_some_iff (x y : α) (col result : List α) :
    colBump x col = (result, some y) ↔
      ∃ before after, col = before ++ y :: after ∧ result = before ++ x :: after ∧
        (∀ z ∈ before, z < x) ∧ x ≤ y := by
  constructor
  · induction col generalizing result with
    | nil => simp
    | cons z col ih =>
      intro h
      rcases le_or_gt x z with hxz | hxz
      · simp only [colBump_cons_of_le col hxz, Prod.mk.injEq, Option.some.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨[], col, rfl, rfl, by simp, hxz⟩
      · simp only [colBump_cons_of_lt col hxz, Prod.mk.injEq] at h
        obtain ⟨before, after, hp, hr, hlt, hxy⟩ := ih _ (Prod.ext rfl h.2)
        exact ⟨z :: before, after, by simp [hp], by simp [← h.1, hr],
          forall_mem_cons.mpr ⟨hxz, hlt⟩, hxy⟩
  · rintro ⟨before, after, rfl, rfl, hlt, hxy⟩
    rw [colBump_append x before _ hlt, colBump_cons_of_le after hxy]

/-- A letter bumped from `col` belonged to `col`. -/
theorem mem_of_colBump_snd_eq_some {x y : α} {col : List α}
    (h : (colBump x col).2 = some y) : y ∈ col := by
  obtain ⟨before, after, rfl, _, _, _⟩ :=
    (colBump_eq_some_iff x y col (colBump x col).1).mp (Prod.ext rfl h)
  simp

/-- A letter bumped from `col` is at least the inserted letter `x`. -/
theorem le_of_colBump_snd_eq_some {x y : α} {col : List α}
    (h : (colBump x col).2 = some y) : x ≤ y := by
  obtain ⟨_, _, _, _, _, hxy⟩ :=
    (colBump_eq_some_iff x y col (colBump x col).1).mp (Prod.ext rfl h)
  exact hxy

/-- Index form of a column bump: `x` replaces `col[r] = y` at the unique index `r` where all
earlier entries are `< x` and `x ≤ col[r]`. -/
theorem exists_set_of_colBump_snd_eq_some {x y : α} {col : List α}
    (h : (colBump x col).2 = some y) :
    ∃ r, ∃ hr : r < col.length, (colBump x col).1 = col.set r x ∧ col[r] = y ∧
      (∀ (i : ℕ) (hi : i < r), col[i] < x) ∧ x ≤ y := by
  obtain ⟨before, after, hcol, hres, hlt, hxy⟩ :=
    (colBump_eq_some_iff x y col (colBump x col).1).mp (Prod.ext rfl h)
  rw [hres]
  subst hcol
  refine ⟨before.length, by simp, by simp, by simp, fun i hi ↦ ?_, hxy⟩
  rw [getElem_append_left hi]
  exact hlt _ (getElem_mem _)

/-- Column bumping conserves letter content. -/
theorem colBump_perm (x : α) (col : List α) :
    ((colBump x col).1 ++ (colBump x col).2.toList).Perm (x :: col) := by
  induction col with
  | nil => simp
  | cons y col ih =>
    by_cases h : x ≤ y
    · rw [colBump_cons_of_le col h]
      simp
    · rw [colBump_cons_of_lt col (not_le.mp h)]
      exact (ih.cons y).trans (Perm.swap x y col)

/-- A bump preserves column length; appending increases it by one. -/
theorem length_colBump (x : α) (col : List α) :
    (colBump x col).1.length + (colBump x col).2.toList.length = col.length + 1 := by
  simpa using (colBump_perm x col).length_eq

/-- The output of `colBump` is never empty. -/
theorem colBump_fst_ne_nil (x : α) (col : List α) : (colBump x col).1 ≠ [] := by
  have hlen := length_colBump x col
  intro h0
  rw [h0] at hlen
  cases hb : (colBump x col).2 <;> simp_all

/-- Inserting any letter into a strictly increasing column preserves strict increase. -/
theorem sortedLT_colBump (x : α) {col : List α} (hcol : col.SortedLT) :
    (colBump x col).1.SortedLT := by
  cases hs : (colBump x col).2 with
  | none =>
    have hlt := (colBump_snd_eq_none_iff x col).mp hs
    rw [colBump_of_forall_lt x col hlt]
    rw [sortedLT_iff_pairwise] at hcol ⊢
    exact pairwise_append.mpr ⟨hcol, pairwise_singleton _ x,
      fun z hz w hw ↦ (mem_singleton.mp hw) ▸ hlt z hz⟩
  | some y =>
    obtain ⟨before, after, rfl, hout, hlt, hxy⟩ :=
      (colBump_eq_some_iff x y _ (colBump x _).1).mp (Prod.ext rfl hs)
    rw [hout]
    rw [sortedLT_iff_pairwise, pairwise_append, pairwise_cons] at hcol ⊢
    refine ⟨hcol.1, ⟨fun z hz ↦ hxy.trans_lt (hcol.2.1.1 z hz), hcol.2.1.2⟩, fun z hz w hw ↦ ?_⟩
    rcases mem_cons.mp hw with rfl | hw
    · exact hlt z hz
    · exact (hlt z hz).trans (hxy.trans_lt (hcol.2.1.1 w hw))

/-- If `x` already belongs to a strictly increasing column `col`, then `colBump x col` leaves `col`
unchanged and bumps `x` itself. -/
theorem colBump_eq_self_of_mem {x : α} {col : List α} (hcol : col.SortedLT) (hx : x ∈ col) :
    colBump x col = (col, some x) := by
  obtain ⟨before, after, rfl⟩ := append_of_mem hx
  rw [sortedLT_iff_pairwise, pairwise_append, pairwise_cons] at hcol
  exact (colBump_eq_some_iff x x _ _).mpr
    ⟨before, after, rfl, rfl, fun z hz ↦ hcol.2.2 z hz x mem_cons_self, le_rfl⟩

/-- The inserted letter `x` always belongs to `(colBump x col).1`. -/
theorem mem_colBump_fst_self (x : α) (col : List α) : x ∈ (colBump x col).1 := by
  induction col with
  | nil => simp
  | cons y col ih =>
    by_cases h : x ≤ y
    · simp [colBump_cons_of_le col h]
    · simp [colBump_cons_of_lt col (not_le.mp h), ih]

/-- Any existing entry strictly less than `z` remains in `(colBump z col).1`. -/
theorem mem_colBump_fst_of_lt {a z : α} {col : List α} (haz : a < z) (ha : a ∈ col) :
    a ∈ (colBump z col).1 := by
  induction col with
  | nil => simp at ha
  | cons y col ih =>
    rcases mem_cons.mp ha with rfl | ha
    · simp [colBump_cons_of_lt col haz]
    · by_cases hzy : z ≤ y
      · simp [colBump_cons_of_le col hzy, ha]
      · simp [colBump_cons_of_lt col (not_le.mp hzy), ih ha]

/-- Column bumping never decreases column length. -/
theorem length_le_length_colBump_fst (x : α) (col : List α) :
    col.length ≤ (colBump x col).1.length := by
  have h := length_colBump x col
  cases hb : (colBump x col).2 <;> simp [hb] at h <;> omega

/-- In a strictly increasing column `col`, a bump places `x` at row index `col.countP (· < x)`. -/
theorem set_countP_of_colBump_snd_eq_some {x y : α} {col : List α} (hcol : col.SortedLT)
    (hb : (colBump x col).2 = some y) :
    col.countP (· < x) < col.length ∧ (colBump x col).1 = col.set (col.countP (· < x)) x ∧
      col[col.countP (· < x)]? = some y := by
  obtain ⟨before, after, hcol_eq, hout, hlt, hxy⟩ :=
    (colBump_eq_some_iff x y col (colBump x col).1).mp (Prod.ext rfl hb)
  subst hcol_eq
  rw [sortedLT_iff_pairwise, pairwise_append, pairwise_cons] at hcol
  have hbefore : before.countP (· < x) = before.length :=
    countP_eq_length.mpr fun z hz ↦ decide_eq_true (hlt z hz)
  have hafter : (y :: after).countP (· < x) = 0 := by
    rw [countP_eq_zero]
    intro z hz
    rcases mem_cons.mp hz with rfl | hz
    · exact decide_eq_true_iff.not.mpr (not_lt.mpr hxy)
    · exact decide_eq_true_iff.not.mpr (not_lt.mpr (hxy.trans (hcol.2.1.1 z hz).le))
  have hidx : (before ++ y :: after).countP (· < x) = before.length := by
    rw [countP_append, hbefore, hafter, add_zero]
  rw [hidx, hout]
  exact ⟨by simp, by simp, by simp⟩

end ColBump

/-! ### Transpose between row-list and column-list tableaux -/

section Transpose

variable {α : Type*}

/-- Transpose a Ferrers-shaped list of lists (rows to columns, or columns to rows) by collecting
the `j`-th entries of all lists for `0 ≤ j < (M.headD []).length`. -/
@[expose] def transposeTableau (M : List (List α)) : List (List α) :=
  (List.range (M.headD []).length).map fun j ↦ M.filterMap fun r ↦ r[j]?

/-- Definitional unfolding of `Plactic.transposeTableau`. -/
theorem transposeTableau_def (M : List (List α)) :
    transposeTableau M =
      (List.range (M.headD []).length).map fun j ↦ M.filterMap fun r ↦ r[j]? := rfl

@[simp]
theorem transposeTableau_nil : transposeTableau ([] : List (List α)) = [] := rfl

@[simp]
theorem length_transposeTableau (M : List (List α)) :
    (transposeTableau M).length = (M.headD []).length := by
  simp [transposeTableau]

@[simp]
theorem getElem_transposeTableau (M : List (List α)) (j : ℕ)
    (hj : j < (transposeTableau M).length) :
    (transposeTableau M)[j] = M.filterMap fun r ↦ r[j]? := by
  simp [transposeTableau]

private theorem filterMap_getElem?_eq_nil_of_sortedGE {M : List (List α)}
    (hM : (M.map List.length).SortedGE) {j : ℕ} (hj : (M.headD []).length ≤ j) :
    M.filterMap (fun r ↦ r[j]?) = [] := by
  cases M with
  | nil => rfl
  | cons r rs =>
    simp only [headD_cons] at hj
    rw [filterMap_eq_nil_iff]
    intro row hrow
    rcases mem_cons.mp hrow with rfl | hrow
    · exact getElem?_eq_none hj
    · rw [map_cons, sortedGE_iff_pairwise, pairwise_cons] at hM
      have hlen : row.length ≤ r.length := hM.1 row.length (mem_map_of_mem hrow)
      exact getElem?_eq_none (hlen.trans hj)

private theorem getD_transposeTableau_cons {r : List α} {rs : List (List α)}
    (hrs : ((r :: rs).map List.length).SortedGE) (j : ℕ) :
    (transposeTableau (r :: rs)).getD j [] =
      if hj : j < r.length then r[j] :: (transposeTableau rs).getD j [] else [] := by
  have hrs' : (rs.map List.length).SortedGE := by
    rw [map_cons, sortedGE_iff_pairwise, pairwise_cons] at hrs
    exact sortedGE_iff_pairwise.mpr hrs.2
  by_cases hj : j < r.length
  · simp only [hj, ↓reduceDIte]
    have hj' : j < (transposeTableau (r :: rs)).length := by simpa using hj
    rw [getD_eq_getElem _ _ hj', getElem_transposeTableau]
    simp only [filterMap_cons, getElem?_eq_getElem hj]
    by_cases hjrs : j < (rs.headD []).length
    · have hjrs' : j < (transposeTableau rs).length := by rwa [length_transposeTableau]
      rw [getD_eq_getElem _ _ hjrs', getElem_transposeTableau]
    · have hjrs' : (transposeTableau rs).length ≤ j := by
        rw [length_transposeTableau]
        exact not_lt.mp hjrs
      rw [getD_eq_default _ _ hjrs',
        filterMap_getElem?_eq_nil_of_sortedGE hrs' (not_lt.mp hjrs)]
  · simp only [hj, ↓reduceDIte]
    refine getD_eq_default _ _ ?_
    rw [length_transposeTableau, headD_cons]
    exact not_lt.mp hj

/-- For any list of lists `M` with weakly decreasing lengths, transposing swaps the two coordinates
of `(·.getD _ [])[_]?`. -/
theorem getElem?_getD_transposeTableau {M : List (List α)}
    (hM : (M.map List.length).SortedGE) (j i : ℕ) :
    ((transposeTableau M).getD j [])[i]? = (M.getD i [])[j]? := by
  induction M generalizing i with
  | nil => simp
  | cons r rs ih =>
    have hrs' : (rs.map List.length).SortedGE := by
      rw [map_cons, sortedGE_iff_pairwise, pairwise_cons] at hM
      exact sortedGE_iff_pairwise.mpr hM.2
    rw [getD_transposeTableau_cons hM j]
    by_cases hj : j < r.length
    · simp only [hj, ↓reduceDIte]
      cases i with
      | zero => simp [getElem?_eq_getElem hj]
      | succ i => simpa using ih hrs' i
    · simp only [hj, ↓reduceDIte, getElem?_nil]
      symm
      rw [getElem?_eq_none_iff]
      cases i with
      | zero => simpa using not_lt.mp hj
      | succ i =>
        by_cases hi : i < rs.length
        · rw [getD_cons_succ, getD_eq_getElem _ _ hi]
          rw [map_cons, sortedGE_iff_pairwise, pairwise_cons] at hM
          exact (hM.1 rs[i].length (mem_map_of_mem (getElem_mem hi))).trans (not_lt.mp hj)
        · rw [getD_cons_succ, getD_eq_default _ _ (not_lt.mp hi)]
          simp

/-- For any list of lists `M` with weakly decreasing lengths, the `j`-th list of
`transposeTableau M` has length equal to the number of lists in `M` strictly longer than `j`. -/
theorem length_getD_transposeTableau {M : List (List α)}
    (hM : (M.map List.length).SortedGE) (j : ℕ) :
    ((transposeTableau M).getD j []).length = M.countP (fun r ↦ decide (j < r.length)) := by
  induction M with
  | nil => simp
  | cons r rs ih =>
    have hrs' : (rs.map List.length).SortedGE := by
      rw [map_cons, sortedGE_iff_pairwise, pairwise_cons] at hM
      exact sortedGE_iff_pairwise.mpr hM.2
    rw [getD_transposeTableau_cons hM j, countP_cons]
    by_cases hj : j < r.length
    · simpa [hj] using ih hrs'
    · have hzero : rs.countP (fun r' ↦ decide (j < r'.length)) = 0 := by
        rw [countP_eq_zero]
        intro r' hr'
        rw [map_cons, sortedGE_iff_pairwise, pairwise_cons] at hM
        have hlen := (hM.1 r'.length (mem_map_of_mem hr')).trans (not_lt.mp hj)
        simp [not_lt.mpr hlen]
      simp [hj, hzero]

/-- No list in `transposeTableau M` is empty, for any `M`. -/
theorem nil_notMem_transposeTableau (M : List (List α)) : [] ∉ transposeTableau M := by
  cases M with
  | nil => simp
  | cons r rs =>
    simp only [transposeTableau, headD_cons, mem_map, mem_range]
    rintro ⟨j, hj, hnil⟩
    simp [getElem?_eq_getElem hj] at hnil

/-- If `M` has weakly decreasing lengths, then `transposeTableau M` also has weakly decreasing
lengths. -/
theorem sortedGE_map_length_transposeTableau {M : List (List α)}
    (hM : (M.map List.length).SortedGE) :
    ((transposeTableau M).map List.length).SortedGE := by
  induction M with
  | nil => exact sortedGE_nil
  | cons r rs ih =>
    have hrs' : (rs.map List.length).SortedGE := by
      rw [map_cons, sortedGE_iff_pairwise, pairwise_cons] at hM
      exact sortedGE_iff_pairwise.mpr hM.2
    have ih' := ih hrs'
    rw [sortedGE_iff_pairwise, pairwise_iff_getElem]
    intro j₁ j₂ hj₁ hj₂ hj₁₂
    simp only [length_map, length_transposeTableau, headD_cons] at hj₁ hj₂
    simp only [getElem_map]
    have h₁ := getD_transposeTableau_cons hM j₁
    have h₂ := getD_transposeTableau_cons hM j₂
    rw [getD_eq_getElem _ _ (by rw [length_transposeTableau]; exact hj₁)] at h₁
    rw [getD_eq_getElem _ _ (by rw [length_transposeTableau]; exact hj₂)] at h₂
    simp only [hj₁, hj₂, ↓reduceDIte] at h₁ h₂
    rw [h₁, h₂, length_cons, length_cons]
    apply Nat.add_le_add_right
    have hanti : Antitone fun j ↦ ((transposeTableau rs).getD j []).length := by
      refine antitone_nat_of_succ_le fun j ↦ ?_
      by_cases hj : j + 1 < (transposeTableau rs).length
      · have hj₀ : j < (transposeTableau rs).length := Nat.lt_of_succ_lt hj
        rw [getD_eq_getElem _ _ hj, getD_eq_getElem _ _ hj₀]
        have hstep := (pairwise_iff_getElem.mp (sortedGE_iff_pairwise.mp ih')) j (j + 1)
          (by simpa using hj₀) (by simpa using hj) (Nat.lt_succ_self j)
        simpa only [getElem_map] using hstep
      · rw [getD_eq_default _ _ (not_lt.mp hj)]
        simp
    exact hanti hj₁₂.le

private theorem eq_of_getD_eq_of_nil_notMem {A B : List (List α)}
    (hA : [] ∉ A) (hB : [] ∉ B) (hget : ∀ i, A.getD i [] = B.getD i []) : A = B := by
  have hlen : A.length = B.length := by
    by_contra hcon
    rcases lt_trichotomy A.length B.length with hlt | heq | hlt
    · have hi := hget A.length
      rw [getD_eq_default _ _ le_rfl, getD_eq_getElem _ _ hlt] at hi
      exact hB (hi.symm ▸ getElem_mem hlt)
    · exact hcon heq
    · have hi := hget B.length
      rw [getD_eq_getElem _ _ hlt, getD_eq_default _ _ le_rfl] at hi
      exact hA (hi ▸ getElem_mem hlt)
  refine List.ext_getElem hlen fun i hi₁ hi₂ ↦ ?_
  rw [← getD_eq_getElem _ [] hi₁, ← getD_eq_getElem _ [] hi₂]
  exact hget i

private theorem exists_getElem_of_lt_transposeTableau {M : List (List α)}
    (hM : (M.map List.length).SortedGE) {j i : ℕ}
    (hj : j < (transposeTableau M).length) (hi : i < (transposeTableau M)[j].length) :
    ∃ (hiM : i < M.length) (hjM : j < M[i].length), (transposeTableau M)[j][i] = M[i][j] := by
  have hq := getElem?_getD_transposeTableau hM j i
  rw [getD_eq_getElem _ _ hj, getElem?_eq_getElem hi] at hq
  have hiM : i < M.length := by
    by_contra hge
    rw [getD_eq_default _ _ (not_lt.mp hge)] at hq
    simp at hq
  rw [getD_eq_getElem _ _ hiM] at hq
  obtain ⟨hjM, hv⟩ := List.getElem?_eq_some_iff.mp hq.symm
  exact ⟨hiM, hjM, hv.symm⟩

/-- Double transpose identity for any list of nonempty lists with weakly decreasing lengths. -/
theorem transposeTableau_transposeTableau {M : List (List α)}
    (hne : [] ∉ M) (hM : (M.map List.length).SortedGE) :
    transposeTableau (transposeTableau M) = M := by
  have hT_sort := sortedGE_map_length_transposeTableau hM
  refine eq_of_getD_eq_of_nil_notMem (nil_notMem_transposeTableau _) hne fun i ↦
    List.ext_getElem? fun j ↦ ?_
  rw [getElem?_getD_transposeTableau hT_sort, getElem?_getD_transposeTableau hM]

/-- Flattening `transposeTableau M` is a permutation of flattening `M` whenever row lengths weakly
decrease. -/
theorem flatten_transposeTableau_perm {M : List (List α)}
    (hM : (M.map List.length).SortedGE) :
    (transposeTableau M).flatten.Perm M.flatten := by
  induction M with
  | nil => simp
  | cons r rs ih =>
    have hrs' : (rs.map List.length).SortedGE := by
      rw [map_cons, sortedGE_iff_pairwise, pairwise_cons] at hM
      exact sortedGE_iff_pairwise.mpr hM.2
    have hhead : (transposeTableau rs).length ≤ r.length := by
      rw [length_transposeTableau]
      cases rs with
      | nil => simp
      | cons r' rs' =>
        rw [map_cons, map_cons, sortedGE_iff_pairwise, pairwise_cons] at hM
        exact hM.1 r'.length mem_cons_self
    have hcols : transposeTableau (r :: rs) =
        (List.range r.length).map fun j ↦ r[j]?.toList ++ (transposeTableau rs).getD j [] := by
      refine List.ext_getElem (by simp) fun j hj₁ hj₂ ↦ ?_
      have hjr : j < r.length := by simpa using hj₁
      have hd := getD_transposeTableau_cons hM j
      rw [getD_eq_getElem _ _ (by rw [length_transposeTableau]; exact hjr)] at hd
      simp [hd, hjr]
    suffices haux : ∀ (u : List α) (C : List (List α)), C.length ≤ u.length →
        ((List.range u.length).map fun j ↦ u[j]?.toList ++ C.getD j []).flatten.Perm
          (u ++ C.flatten) by
      rw [hcols, flatten_cons]
      exact (haux r (transposeTableau rs) hhead).trans ((ih hrs').append_left r)
    intro u C hCu
    induction u generalizing C with
    | nil =>
      obtain rfl : C = [] := length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hCu)
      simp
    | cons a u ihu =>
      rw [length_cons, range_succ_eq_map, map_cons, flatten_cons]
      cases C with
      | nil =>
        have htail : ((List.range u.length).map (· + 1)).map
            (fun j ↦ (a :: u)[j]?.toList ++ ([] : List (List α)).getD j []) =
            (List.range u.length).map fun j ↦ u[j]?.toList ++ ([] : List (List α)).getD j [] := by
          rw [map_map]
          rfl
        rw [htail]
        simpa using (ihu [] (Nat.zero_le _)).cons a
      | cons c cs =>
        have htail : ((List.range u.length).map (· + 1)).map
            (fun j ↦ (a :: u)[j]?.toList ++ (c :: cs).getD j []) =
            (List.range u.length).map fun j ↦ u[j]?.toList ++ cs.getD j [] := by
          rw [map_map]
          rfl
        rw [htail]
        simp only [getElem?_cons_zero, Option.toList_some, getD_cons_zero, cons_append,
          flatten_cons]
        apply Perm.cons a
        refine ((ihu cs (by simpa using hCu)).append_left c).trans ?_
        rw [← append_assoc, ← append_assoc]
        exact (perm_append_comm (l₁ := c) (l₂ := u)).append_right cs.flatten

end Transpose

section TransposeTableau

variable {α : Type*} [Preorder α]

/-- Transposing a semistandard row-list tableau produces a semistandard column-list tableau. -/
theorem isTableauCols_transposeTableau {T : List (List α)} (hT : T.IsTableauRows) :
    (transposeTableau T).IsTableauCols := by
  have hM := hT.sortedGE_map_length
  refine ⟨nil_notMem_transposeTableau T, ?_, Pairwise.isChain (pairwise_iff_getElem.mpr ?_)⟩
  · intro col hcol
    obtain ⟨j, hj, rfl⟩ := getElem_of_mem hcol
    refine sortedLT_iff_pairwise.mpr (pairwise_iff_getElem.mpr fun i₁ i₂ hi₁ hi₂ hi₁₂ ↦ ?_)
    obtain ⟨hi₁T, hj₁T, hv₁⟩ := exists_getElem_of_lt_transposeTableau hM hj hi₁
    obtain ⟨hi₂T, hj₂T, hv₂⟩ := exists_getElem_of_lt_transposeTableau hM hj hi₂
    rw [hv₁, hv₂]
    exact ((pairwise_iff_getElem.mp hT.isChain.pairwise) i₁ i₂ hi₁T hi₂T hi₁₂).getElem_lt
      j hj₁T hj₂T
  · intro j₁ j₂ hj₁ hj₂ hj₁₂
    have hsort := sortedGE_map_length_transposeTableau hM
    have hlen : (transposeTableau T)[j₂].length ≤ (transposeTableau T)[j₁].length := by
      have hstep := (pairwise_iff_getElem.mp (sortedGE_iff_pairwise.mp hsort)) j₁ j₂
        (by rw [length_map]; exact hj₁) (by rw [length_map]; exact hj₂) hj₁₂
      rwa [getElem_map, getElem_map] at hstep
    refine ⟨hlen, fun i hi₁ hi₂ ↦ ?_⟩
    obtain ⟨hiT, hj₁T, hv₁⟩ := exists_getElem_of_lt_transposeTableau hM hj₁ hi₁
    obtain ⟨_, hj₂T, hv₂⟩ := exists_getElem_of_lt_transposeTableau hM hj₂ hi₂
    rw [hv₁, hv₂]
    exact (pairwise_iff_getElem.mp (sortedLE_iff_pairwise.mp (hT.sortedLE _ (getElem_mem hiT))))
      j₁ j₂ hj₁T hj₂T hj₁₂

/-- Transposing a semistandard column-list tableau produces a semistandard row-list tableau. -/
theorem isTableauRows_transposeTableau {C : List (List α)} (hC : C.IsTableauCols) :
    (transposeTableau C).IsTableauRows := by
  have hM := hC.sortedGE_map_length
  refine ⟨nil_notMem_transposeTableau C, ?_, Pairwise.isChain (pairwise_iff_getElem.mpr ?_)⟩
  · intro row hrow
    obtain ⟨i, hi, rfl⟩ := getElem_of_mem hrow
    refine sortedLE_iff_pairwise.mpr (pairwise_iff_getElem.mpr fun j₁ j₂ hj₁ hj₂ hj₁₂ ↦ ?_)
    obtain ⟨hj₁C, hi₁C, hv₁⟩ := exists_getElem_of_lt_transposeTableau hM hi hj₁
    obtain ⟨hj₂C, hi₂C, hv₂⟩ := exists_getElem_of_lt_transposeTableau hM hi hj₂
    rw [hv₁, hv₂]
    exact ((pairwise_iff_getElem.mp hC.isChain.pairwise) j₁ j₂ hj₁C hj₂C hj₁₂).getElem_le
      i hi₁C hi₂C
  · intro i₁ i₂ hi₁ hi₂ hi₁₂
    have hsort := sortedGE_map_length_transposeTableau hM
    have hlen : (transposeTableau C)[i₂].length ≤ (transposeTableau C)[i₁].length := by
      have hstep := (pairwise_iff_getElem.mp (sortedGE_iff_pairwise.mp hsort)) i₁ i₂
        (by rw [length_map]; exact hi₁) (by rw [length_map]; exact hi₂) hi₁₂
      rwa [getElem_map, getElem_map] at hstep
    refine ⟨hlen, fun j hj₁ hj₂ ↦ ?_⟩
    obtain ⟨hjC, hi₁C, hv₁⟩ := exists_getElem_of_lt_transposeTableau hM hi₁ hj₁
    obtain ⟨_, hi₂C, hv₂⟩ := exists_getElem_of_lt_transposeTableau hM hi₂ hj₂
    rw [hv₁, hv₂]
    exact (pairwise_iff_getElem.mp (sortedLT_iff_pairwise.mp (hC.sortedLT _ (getElem_mem hjC))))
      i₁ i₂ hi₁C hi₂C hi₁₂

/-- Double transpose recovers any row-list tableau. -/
@[simp]
theorem transposeTableau_transposeTableau_of_rows {T : List (List α)} (hT : T.IsTableauRows) :
    transposeTableau (transposeTableau T) = T :=
  transposeTableau_transposeTableau hT.nil_notMem hT.sortedGE_map_length

/-- Double transpose recovers any column-list tableau. -/
@[simp]
theorem transposeTableau_transposeTableau_of_cols {C : List (List α)} (hC : C.IsTableauCols) :
    transposeTableau (transposeTableau C) = C :=
  transposeTableau_transposeTableau hC.nil_notMem hC.sortedGE_map_length

end TransposeTableau

/-! ### Schensted column insertion -/

section ColInsert

variable {α : Type*} [LinearOrder α]

/-- Schensted column insertion `x → C` on a list of columns `C`: insert `x` into the first column
via `Plactic.colBump`, propagate any bumped letter to the next column, and stop when a letter is
appended at the bottom of a column (possibly starting a new rightmost singleton column). -/
@[expose] def colInsertCols (x : α) : List (List α) → List (List α)
  | [] => [[x]]
  | col :: cols => (colBump x col).1 :: (colBump x col).2.elim cols (colInsertCols · cols)

/-- Definitional unfolding of `Plactic.colInsertCols`. -/
theorem colInsertCols_def (x : α) (cols : List (List α)) :
    colInsertCols x cols = match cols with
      | [] => [[x]]
      | col :: cols => (colBump x col).1 :: (colBump x col).2.elim cols (colInsertCols · cols) := by
  cases cols <;> rfl

@[simp]
theorem colInsertCols_nil (x : α) : colInsertCols x [] = [[x]] := rfl

theorem colInsertCols_cons_of_eq_none {x : α} {col : List α} (cols : List (List α))
    (h : (colBump x col).2 = none) :
    colInsertCols x (col :: cols) = (colBump x col).1 :: cols := by
  simp [colInsertCols, h]

theorem colInsertCols_cons_of_eq_some {x y : α} {col : List α} (cols : List (List α))
    (h : (colBump x col).2 = some y) :
    colInsertCols x (col :: cols) = (colBump x col).1 :: colInsertCols y cols := by
  simp [colInsertCols, h]

theorem headD_colInsertCols (x : α) (cols : List (List α)) :
    (colInsertCols x cols).headD [] = (colBump x (cols.headD [])).1 := by
  cases cols with
  | nil => simp
  | cons col cols => cases h : (colBump x col).2 <;> simp [colInsertCols, h]

/-- Column insertion on column lists conserves letter content. -/
theorem flatten_colInsertCols_perm (x : α) (cols : List (List α)) :
    (colInsertCols x cols).flatten.Perm (x :: cols.flatten) := by
  induction cols generalizing x with
  | nil => simp
  | cons col cols ih =>
    have hp := colBump_perm x col
    cases h : (colBump x col).2 with
    | none =>
      rw [colInsertCols_cons_of_eq_none cols h, flatten_cons, flatten_cons, ← cons_append]
      exact Perm.append_right _ (by simpa [h] using hp)
    | some y =>
      rw [colInsertCols_cons_of_eq_some cols h, flatten_cons, flatten_cons, ← cons_append]
      refine ((ih y).append_left _).trans ?_
      rw [h] at hp
      simpa using hp.append_right cols.flatten

/-- If `x` already belongs to the strictly increasing column `col`, then `colInsertCols` leaves
`col` untouched and passes `x` directly to `cols`. -/
theorem colInsertCols_cons_of_mem {x : α} {col : List α} (cols : List (List α))
    (hcol : col.SortedLT) (hx : x ∈ col) :
    colInsertCols x (col :: cols) = col :: colInsertCols x cols := by
  have hb := colBump_eq_self_of_mem hcol hx
  rw [colInsertCols_cons_of_eq_some cols (congrArg Prod.snd hb), congrArg Prod.fst hb]

/-- If every column of `cols` is strictly increasing and contains `x`, then `colInsertCols x cols`
leaves all existing columns unchanged and appends a new singleton column `[x]` on the right. -/
theorem colInsertCols_of_forall_mem {x : α} {cols : List (List α)}
    (hs : ∀ col ∈ cols, col.SortedLT) (hmem : ∀ col ∈ cols, x ∈ col) :
    colInsertCols x cols = cols ++ [[x]] := by
  induction cols with
  | nil => simp
  | cons col cols ih =>
    rw [colInsertCols_cons_of_mem cols (hs col mem_cons_self) (hmem col mem_cons_self),
      ih (fun c hc ↦ hs c (mem_cons_of_mem _ hc)) (fun c hc ↦ hmem c (mem_cons_of_mem _ hc)),
      cons_append]

/-- Column insertion never decreases the length of any column. -/
theorem length_getD_le_colInsertCols (x : α) (cols : List (List α)) (j : ℕ) :
    (cols.getD j []).length ≤ ((colInsertCols x cols).getD j []).length := by
  induction cols generalizing x j with
  | nil => cases j <;> simp
  | cons col cols ih =>
    cases hb : (colBump x col).2 with
    | none =>
      rw [colInsertCols_cons_of_eq_none cols hb]
      cases j with
      | zero => exact length_le_length_colBump_fst x col
      | succ j => exact le_rfl
    | some y =>
      rw [colInsertCols_cons_of_eq_some cols hb]
      cases j with
      | zero => exact length_le_length_colBump_fst x col
      | succ j => exact ih y j

private theorem isColLeft_colBump {x y : α} {left right : List α}
    (h : left.IsColLeft right) (hbump : (colBump x left).2 = some y) :
    (colBump x left).1.IsColLeft (colBump y right).1 := by
  obtain ⟨r, hr, hL', hLr, hpre, hxy⟩ := exists_set_of_colBump_snd_eq_some hbump
  rw [hL']
  cases hright : (colBump y right).2 with
  | none =>
    have hlt := (colBump_snd_eq_none_iff y right).mp hright
    rw [colBump_of_forall_lt y right hlt]
    have hlen : right.length ≤ r := by
      by_contra hcon
      have hle := h.getElem_le r hr (by omega)
      exact absurd (hlt _ (getElem_mem (by omega))) (not_lt.mpr (hLr ▸ hle))
    refine ⟨by simp; omega, fun i hl hr' ↦ ?_⟩
    simp only [length_append, length_cons, length_nil] at hr'
    rw [getElem_set]
    by_cases hi : i < right.length
    · rw [getElem_append_left hi, ite_eq_right (by omega)]
      exact h.getElem_le i (by simpa using hl) hi
    · have hi' : i = right.length := by omega
      subst hi'
      rw [getElem_append_right (by omega)]
      simp only [Nat.sub_self, getElem_cons_zero]
      split_ifs with hri
      · exact hxy
      · exact ((hpre _ (by omega)).trans_le hxy).le
  | some w =>
    obtain ⟨r', hr', hR', -, hpre', -⟩ := exists_set_of_colBump_snd_eq_some hright
    rw [hR']
    have hrr : r' ≤ r := by
      by_contra hcon
      have hle := h.getElem_le r hr (by omega)
      exact absurd (hpre' r (by omega)) (not_lt.mpr (hLr ▸ hle))
    refine ⟨by simpa using h.length_le, fun i hl hr_i ↦ ?_⟩
    simp only [List.length_set] at hl hr_i
    rw [getElem_set, getElem_set]
    split_ifs with h1 h2 h2
    · exact hxy
    · subst h1
      exact hxy.trans (hLr ▸ h.getElem_le _ hr hr_i)
    · exact ((hpre i (by omega)).trans_le hxy).le
    · exact h.getElem_le i hl hr_i

/-- Column insertion preserves column-list semistandard tableaux. -/
theorem _root_.List.IsTableauCols.colInsertCols {cols : List (List α)} (h : cols.IsTableauCols)
    (x : α) : (colInsertCols x cols).IsTableauCols := by
  induction cols generalizing x with
  | nil => simp [isTableauCols_cons, sortedLT_nil]
  | cons col cols ih =>
    obtain ⟨-, hs, hleft, hcols⟩ := isTableauCols_cons.mp h
    have hs' := sortedLT_colBump x hs
    have hne' := colBump_fst_ne_nil x col
    cases hb : (colBump x col).2 with
    | none =>
      rw [colInsertCols_cons_of_eq_none cols hb]
      refine isTableauCols_cons.mpr ⟨hne', hs', ?_, hcols⟩
      rw [colBump_of_forall_lt x col ((colBump_snd_eq_none_iff x col).mp hb)]
      exact hleft.append_right _
    | some y =>
      rw [colInsertCols_cons_of_eq_some cols hb]
      refine isTableauCols_cons.mpr ⟨hne', hs', ?_, ih hcols y⟩
      rw [headD_colInsertCols]
      exact isColLeft_colBump hleft hb

/-- **Schensted column insertion** `x → T` on a tableau `T` given by its rows: transpose `T` to
its columns, apply `Plactic.colInsertCols x`, and transpose back to rows. -/
@[expose] def colInsert (x : α) (T : List (List α)) : List (List α) :=
  transposeTableau (colInsertCols x (transposeTableau T))

/-- Definitional unfolding of `Plactic.colInsert`. -/
theorem colInsert_def (x : α) (T : List (List α)) :
    colInsert x T = transposeTableau (colInsertCols x (transposeTableau T)) := rfl

@[simp]
theorem colInsert_nil (x : α) : colInsert x [] = [[x]] := rfl

/-- Column insertion preserves semistandard row-list tableaux. -/
theorem _root_.List.IsTableauRows.colInsert {T : List (List α)} (hT : T.IsTableauRows) (x : α) :
    (colInsert x T).IsTableauRows :=
  isTableauRows_transposeTableau ((isTableauCols_transposeTableau hT).colInsertCols x)

/-- Transposing `colInsert x T` recovers `colInsertCols x (transposeTableau T)`. -/
@[simp]
theorem transposeTableau_colInsert {T : List (List α)} (hT : T.IsTableauRows) (x : α) :
    transposeTableau (colInsert x T) = colInsertCols x (transposeTableau T) :=
  transposeTableau_transposeTableau_of_cols ((isTableauCols_transposeTableau hT).colInsertCols x)

/-- Column insertion conserves letter content on any tableau `T`. -/
theorem flatten_colInsert_perm {T : List (List α)} (hT : T.IsTableauRows) (x : α) :
    (colInsert x T).flatten.Perm (x :: T.flatten) := by
  have hC := isTableauCols_transposeTableau hT
  have hC' := hC.colInsertCols x
  exact (flatten_transposeTableau_perm hC'.sortedGE_map_length).trans
    ((flatten_colInsertCols_perm x (transposeTableau T)).trans
      ((flatten_transposeTableau_perm hT.sortedGE_map_length).cons x))

/-- When every column of a tableau `T` contains `x`, column insertion `colInsert x T` appends `x`
to the end of row `0` (and therefore equals `rowInsert x T`). -/
theorem colInsert_of_forall_mem_transposeTableau {T : List (List α)} {x : α} (hT : T.IsTableauRows)
    (hmem : ∀ col ∈ transposeTableau T, x ∈ col) :
    colInsert x T = appendToRow x 0 T := by
  have hC := isTableauCols_transposeTableau hT
  rw [colInsert_def, colInsertCols_of_forall_mem hC.sortedLT hmem]
  cases T with
  | nil => simp [transposeTableau]
  | cons row rows =>
    obtain ⟨-, -, habove, hrows⟩ := isTableauRows_cons.mp hT
    have hle_row : ∀ z ∈ row, z ≤ x := by
      intro z hz
      obtain ⟨j, hj, rfl⟩ := getElem_of_mem hz
      have hjC : j < (transposeTableau (row :: rows)).length := by
        simpa [length_transposeTableau] using hj
      obtain ⟨i, hi, hxi⟩ := getElem_of_mem (hmem _ (getElem_mem hjC))
      have hsort := hC.sortedLT _ (getElem_mem hjC)
      have hq := getElem?_getD_transposeTableau hT.sortedGE_map_length j 0
      have hi0 : 0 < (transposeTableau (row :: rows))[j].length := Nat.zero_lt_of_lt hi
      rw [getD_eq_getElem _ _ hjC, getElem?_eq_getElem hi0, getD_cons_zero,
        getElem?_eq_getElem hj] at hq
      rw [← Option.some.inj hq, ← hxi]
      rcases Nat.eq_zero_or_pos i with rfl | hipos
      · exact le_rfl
      · exact ((pairwise_iff_getElem.mp (sortedLT_iff_pairwise.mp hsort)) 0 i hi0 hi hipos).le
    have hT' : (appendToRow x 0 (row :: rows)).IsTableauRows :=
      hT.appendToRow (by simpa using hle_row) (fun _ hk ↦ by omega)
    have hC_app : transposeTableau (appendToRow x 0 (row :: rows)) =
        transposeTableau (row :: rows) ++ [[x]] := by
      rw [appendToRow_zero_cons, transposeTableau_def, headD_cons, length_append, length_singleton,
        range_succ, map_append, map_singleton]
      congr 1
      · rw [transposeTableau_def, headD_cons]
        refine map_congr_left fun j hj ↦ ?_
        have hj' : j < row.length := mem_range.mp hj
        simp [filterMap_cons, getElem?_append_left hj']
      · have hhead : (rows.headD []).length ≤ row.length := by
          cases rows with
          | nil => simp
          | cons lower _ => exact habove.length_le
        simp [filterMap_getElem?_eq_nil_of_sortedGE hrows.sortedGE_map_length hhead]
    rw [← hC_app, transposeTableau_transposeTableau_of_rows hT']

end ColInsert

/-! ### Column reading word -/

section ColReadingWordDefs

variable {α : Type*}

/-- The **column reading word** of a list of columns: read each column from bottom to top,
scanning columns from left to right. -/
@[expose] def colReadingWord (cols : List (List α)) : List α :=
  (cols.map List.reverse).flatten

/-- Definitional unfolding of `Plactic.colReadingWord`. -/
theorem colReadingWord_def (cols : List (List α)) :
    colReadingWord cols = (cols.map List.reverse).flatten := rfl

@[simp]
theorem colReadingWord_nil : colReadingWord ([] : List (List α)) = [] := rfl

@[simp]
theorem colReadingWord_cons (col : List α) (cols : List (List α)) :
    colReadingWord (col :: cols) = col.reverse ++ colReadingWord cols := rfl

@[simp]
theorem colReadingWord_append (c₁ c₂ : List (List α)) :
    colReadingWord (c₁ ++ c₂) = colReadingWord c₁ ++ colReadingWord c₂ := by
  simp [colReadingWord]

end ColReadingWordDefs

section ColReadingWord

variable {α : Type*} [LinearOrder α]

private theorem robinsonSchensted_fst_append (u v : List α) :
    (robinsonSchensted (u ++ v)).1 = v.foldl (fun P x ↦ rowInsert x P) (robinsonSchensted u).1 := by
  induction v using reverseRecOn with
  | nil => simp
  | append_singleton v x ih =>
    rw [← append_assoc, robinsonSchensted_append_singleton, foldl_append, foldl_cons, foldl_nil, ih]

private theorem foldr_rowInsert_cons_of_sortedLT {c : α} {cs : List α} {U : List (List α)}
    (hs : (c :: cs).SortedLT)
    (hU : ∀ (i : ℕ) (hi : i < (c :: cs).length), ∀ z ∈ U.getD i [], z ≤ (c :: cs)[i]) :
    (c :: cs).foldr rowInsert U = (U.headD [] ++ [c]) :: cs.foldr rowInsert U.tail := by
  induction cs generalizing c with
  | nil =>
    have hc : ∀ z ∈ U.headD [], z ≤ c := by
      cases U with
      | nil => simp
      | cons r rs => exact hU 0 (by simp)
    rw [foldr_cons, foldr_nil, rowInsert_of_forall_le hc]
    cases U <;> simp [appendToRow_zero_cons]
  | cons d ds ih =>
    have hcd : c < d := (pairwise_cons.mp (sortedLT_iff_pairwise.mp hs)).1 d mem_cons_self
    have hds : (d :: ds).SortedLT :=
      sortedLT_iff_pairwise.mpr (pairwise_cons.mp (sortedLT_iff_pairwise.mp hs)).2
    have hU_d : ∀ (i : ℕ) (hi : i < (d :: ds).length), ∀ z ∈ U.getD i [], z ≤ (d :: ds)[i] := by
      intro i hi z hz
      have hi1 : i + 1 < (c :: d :: ds).length := Nat.succ_lt_succ hi
      have hlt : (c :: d :: ds)[i]'(Nat.lt_of_succ_lt hi1) < (c :: d :: ds)[i + 1] :=
        (pairwise_iff_getElem.mp (sortedLT_iff_pairwise.mp hs)) i (i + 1)
          (Nat.lt_of_succ_lt hi1) hi1 (Nat.lt_succ_self i)
      exact (hU i (Nat.lt_of_succ_lt hi1) z hz).trans hlt.le
    have hc : ∀ z ∈ U.headD [], z ≤ c := by
      cases U with
      | nil => simp
      | cons r rs => exact hU 0 (by simp)
    have hb : rowBump c (U.headD [] ++ [d]) = (U.headD [] ++ [c], some d) := by
      rw [rowBump_append c (U.headD []) [d] hc, rowBump_cons_of_lt [] hcd]
    rw [foldr_cons, ih hds hU_d, rowInsert_cons_of_eq_some _ (congrArg Prod.snd hb),
      congrArg Prod.fst hb]
    rfl

private theorem getD_foldr_rowInsert_of_sortedLT {s : List α} {U : List (List α)}
    (hs : s.SortedLT)
    (hU : ∀ (i : ℕ) (hi : i < s.length), ∀ z ∈ U.getD i [], z ≤ s[i]) (i : ℕ) :
    (s.foldr rowInsert U).getD i [] =
      if hi : i < s.length then U.getD i [] ++ [s[i]] else U.getD i [] := by
  induction s generalizing U i with
  | nil => simp
  | cons c cs ih =>
    rw [foldr_rowInsert_cons_of_sortedLT hs hU]
    have hcs : cs.SortedLT :=
      sortedLT_iff_pairwise.mpr (pairwise_cons.mp (sortedLT_iff_pairwise.mp hs)).2
    have hU_tail : ∀ (k : ℕ) (hk : k < cs.length), ∀ z ∈ U.tail.getD k [], z ≤ cs[k] := by
      intro k hk z hz
      have hz' : z ∈ U.getD (k + 1) [] := by cases U <;> simp_all
      exact hU (k + 1) (Nat.succ_lt_succ hk) z hz'
    cases i with
    | zero =>
      cases U <;> simp
    | succ i =>
      rw [getD_cons_succ, ih hcs hU_tail i]
      have htail_eq : U.tail.getD i [] = U.getD (i + 1) [] := by cases U <;> simp
      rw [htail_eq]
      by_cases hi : i < cs.length
      · simp [hi]
      · simp [hi]

/-- **The Robinson--Schensted insertion tableau of `colReadingWord cols` recovers the tableau**:
for any valid column-list tableau `cols`, inserting its column reading word produces
`transposeTableau cols`. -/
theorem robinsonSchensted_fst_colReadingWord {cols : List (List α)} (hC : cols.IsTableauCols) :
    (robinsonSchensted (colReadingWord cols)).1 = transposeTableau cols := by
  induction cols using reverseRecOn with
  | nil => simp
  | append_singleton cols col ih =>
    have hcols : cols.IsTableauCols := by
      refine ⟨fun h ↦ hC.nil_notMem (mem_append_left _ h),
        fun c hc ↦ hC.sortedLT c (mem_append_left _ hc), ?_⟩
      exact hC.isChain.prefix (prefix_append cols [col])
    have hcol_sort : col.SortedLT := hC.sortedLT col (by simp)
    have hleft_all : ∀ j (hj : j < cols.length), cols[j].IsColLeft col := by
      intro j hj
      have hpw := pairwise_iff_getElem.mp hC.isChain.pairwise
      have hj' : j < (cols ++ [col]).length := by simp; omega
      have hlast : cols.length < (cols ++ [col]).length := by simp
      have hrel := hpw j cols.length hj' hlast hj
      simpa [getElem_append_left hj] using hrel
    rw [colReadingWord_append, colReadingWord_cons, colReadingWord_nil, append_nil,
      robinsonSchensted_fst_append, ih hcols, foldl_reverse]
    have hfold_eq : col.foldr (fun x P ↦ rowInsert x P) (transposeTableau cols) =
        col.foldr rowInsert (transposeTableau cols) := rfl
    rw [hfold_eq]
    have hU_le : ∀ (i : ℕ) (hi : i < col.length),
        ∀ z ∈ (transposeTableau cols).getD i [], z ≤ col[i] := by
      intro i hi z hz
      obtain ⟨j, hj, hzj⟩ := getElem_of_mem hz
      have hiT : i < (transposeTableau cols).length := by
        by_contra hge
        rw [getD_eq_default _ _ (not_lt.mp hge)] at hj
        simp at hj
      have hj' : j < (transposeTableau cols)[i].length := by
        rwa [getD_eq_getElem _ _ hiT] at hj
      have hzeq : (transposeTableau cols)[i][j] = z := by
        rw [← hzj]
        exact (congrArg (fun l : List α ↦ l[j]?) (getD_eq_getElem (transposeTableau cols) [] hiT)
          |> fun h ↦ by
            rw [getElem?_eq_getElem hj, getElem?_eq_getElem hj'] at h
            exact (Option.some.inj h).symm)
      obtain ⟨hj_lt, hi_cj, hv⟩ :=
        exists_getElem_of_lt_transposeTableau hcols.sortedGE_map_length hiT hj'
      rw [← hzeq, hv]
      exact (hleft_all j hj_lt).getElem_le i hi_cj hi
    have hP_tab : (col.foldr rowInsert (transposeTableau cols)).IsTableauRows := by
      rw [← hfold_eq, ← foldl_reverse, ← ih hcols, ← robinsonSchensted_fst_append]
      exact isTableauRows_robinsonSchensted_fst _
    refine eq_of_getD_eq_of_nil_notMem hP_tab.nil_notMem (nil_notMem_transposeTableau _) fun i ↦ ?_
    rw [getD_foldr_rowInsert_of_sortedLT hcol_sort hU_le i]
    refine List.ext_getElem? fun j ↦ ?_
    rw [getElem?_getD_transposeTableau hC.sortedGE_map_length]
    by_cases hi : i < col.length
    · simp only [hi, ↓reduceDIte]
      have hlen_Ui : ((transposeTableau cols).getD i []).length = cols.length := by
        by_contra hne
        rcases lt_trichotomy ((transposeTableau cols).getD i []).length cols.length with
            hlt | heq | hlt
        · have hq := getElem?_getD_transposeTableau hcols.sortedGE_map_length
            i ((transposeTableau cols).getD i []).length
          rw [getElem?_eq_none le_rfl, getD_eq_getElem _ _ hlt] at hq
          have hi_c : i < cols[((transposeTableau cols).getD i []).length].length :=
            hi.trans_le (hleft_all _ hlt).length_le
          rw [getElem?_eq_getElem hi_c] at hq
          cases hq
        · exact hne heq
        · have hq := getElem?_getD_transposeTableau hcols.sortedGE_map_length i cols.length
          rw [getElem?_eq_getElem hlt, getD_eq_default _ _ le_rfl] at hq
          simp at hq
      rcases lt_trichotomy j cols.length with hj | rfl | hj
      · have hj_app : j < (cols ++ [col]).length := by rw [length_append]; omega
        rw [getElem?_append_left (by omega),
          getElem?_getD_transposeTableau hcols.sortedGE_map_length,
          getD_eq_getElem _ _ hj_app, getD_eq_getElem _ _ hj, getElem_append_left hj]
      · rw [getElem?_append_right (by omega), hlen_Ui, Nat.sub_self, getElem?_singleton,
          getD_eq_getElem _ _ (show cols.length < (cols ++ [col]).length by simp)]
        simp [getElem?_eq_getElem hi]
      · rw [getElem?_eq_none (by rw [length_append, hlen_Ui]; simp; omega),
          getD_eq_default _ _ (by simp; omega), getElem?_nil]
    · simp only [hi, ↓reduceDIte]
      rw [getElem?_getD_transposeTableau hcols.sortedGE_map_length]
      by_cases hj : j < cols.length
      · rw [getD_eq_getElem _ _ hj, getD_eq_getElem _ _ (by simp; omega), getElem_append_left hj]
      · rw [getD_eq_default _ _ (not_lt.mp hj), getElem?_nil]
        symm
        by_cases hj' : j = cols.length
        · subst hj'
          rw [getD_eq_getElem _ _ (by simp)]
          simp [getElem?_eq_none (not_lt.mp hi)]
        · rw [getD_eq_default _ _ (by simp; omega), getElem?_nil]

end ColReadingWord

/-! ### Row-multiplicity dominance under row and column insertion -/

section TakeSetHelpers

variable {α : Type*}

private theorem set_append_singleton_perm {L : List α} {r : ℕ} (hr : r < L.length) (x : α) :
    (L.set r x ++ [L[r]]).Perm (x :: L) := by
  induction L generalizing r with
  | nil => simp at hr
  | cons y ys ih =>
    cases r with
    | zero => simp
    | succ r =>
      simp only [set_cons_succ, getElem_cons_succ, cons_append]
      exact ((ih (Nat.lt_of_succ_lt_succ hr)).cons y).trans (Perm.swap x y _)

private theorem take_set_of_le {col : List α} {r k : ℕ} (hkr : k ≤ r) (x : α) :
    (col.set r x).take k = col.take k := by
  refine List.ext_getElem? fun i ↦ ?_
  rw [getElem?_take, getElem?_take]
  split_ifs with hi
  · exact getElem?_set_ne (by omega)
  · rfl

private theorem take_set_of_lt {col : List α} {r k : ℕ} (hrk : r < k) (x : α) :
    (col.set r x).take k = (col.take k).set r x := by
  induction col generalizing r k with
  | nil => simp
  | cons c cs ih =>
    cases k with
    | zero => omega
    | succ k =>
      cases r with
      | zero => simp
      | succ r => simp [ih (Nat.lt_of_succ_lt_succ hrk)]

end TakeSetHelpers

section RowCountDominance

variable {α : Type*} [LinearOrder α]

private theorem count_singleton_eq_ite (x b : α) :
    [x].count b = if x = b then 1 else 0 := by
  by_cases h : x = b
  · subst h; simp
  · simp [h]

private theorem count_cons_eq_ite (x b : α) (l : List α) :
    (x :: l).count b = l.count b + if x = b then 1 else 0 := by
  by_cases h : x = b
  · subst h; simp
  · simp [h]

private theorem sum_count_rowInsert_le_aux (x b : α) (T : List (List α)) (k : ℕ) :
    ∑ i ∈ Finset.range k, ((rowInsert x T).getD i []).count b ≤
      (∑ i ∈ Finset.range k, (T.getD i []).count b) + if x = b ∧ 0 < k then 1 else 0 := by
  induction k generalizing x T with
  | zero => simp
  | succ k ih =>
    cases T with
    | nil =>
      rw [Finset.sum_range_succ', Finset.sum_range_succ']
      simp only [rowInsert_nil, getD_cons_succ, getD_nil, count_nil, Finset.sum_const_zero,
        zero_add, getD_cons_zero, count_singleton_eq_ite, Nat.zero_lt_succ, and_true]
      exact le_rfl
    | cons row rows =>
      have hp := (rowBump_perm x row).count_eq b
      rw [count_append, count_cons_eq_ite] at hp
      cases hb : (rowBump x row).2 with
      | none =>
        rw [hb] at hp
        rw [rowInsert_cons_of_eq_none rows hb, Finset.sum_range_succ', Finset.sum_range_succ']
        simp only [getD_cons_succ, getD_cons_zero]
        simp only [Option.toList_none, count_nil, add_zero] at hp
        have hkpos : 0 < k + 1 := Nat.zero_lt_succ k
        by_cases hxb : x = b <;> simp only [hxb, hkpos, and_self, false_and, ↓reduceIte] at hp ⊢ <;>
          omega
      | some y =>
        rw [hb] at hp
        rw [rowInsert_cons_of_eq_some rows hb, Finset.sum_range_succ', Finset.sum_range_succ']
        simp only [getD_cons_succ, getD_cons_zero]
        have ih' := ih y rows
        simp only [Option.toList_some, count_singleton_eq_ite] at hp
        have hkpos : 0 < k + 1 := Nat.zero_lt_succ k
        by_cases hxb : x = b <;> by_cases hyb : y = b <;> by_cases hk0 : 0 < k <;>
          simp only [hxb, hyb, hkpos, hk0, and_self, and_false, false_and, ↓reduceIte]
            at hp ih' ⊢ <;> omega

/-- **Row-insertion row-count dominance**: for any distinct letters `a ≠ b`, any list of rows `T`,
and any cutoff `k`, row insertion `rowInsert a T` weakly decreases the total multiplicity of `b`
in the top `k` rows. -/
theorem sum_count_rowInsert_le {a b : α} (hab : a ≠ b) (T : List (List α)) (k : ℕ) :
    ∑ i ∈ Finset.range k, ((rowInsert a T).getD i []).count b ≤
      ∑ i ∈ Finset.range k, (T.getD i []).count b := by
  simpa [hab] using sum_count_rowInsert_le_aux a b T k

private theorem sum_range_count_toList_getElem? (c : List α) (b : α) (k : ℕ) :
    ∑ i ∈ Finset.range k, c[i]?.toList.count b = (c.take k).count b := by
  induction k generalizing c with
  | zero => simp
  | succ k ih =>
    cases c with
    | nil => simp
    | cons x xs =>
      rw [Finset.sum_range_succ', take_succ_cons, count_cons_eq_ite]
      simp only [getElem?_cons_succ, getElem?_cons_zero, Option.toList_some,
        count_singleton_eq_ite, ih xs]

private theorem sum_count_transposeTableau_eq {C : List (List α)}
    (hC : (C.map List.length).SortedGE) (b : α) (k : ℕ) :
    ∑ i ∈ Finset.range k, ((transposeTableau C).getD i []).count b =
      (C.map fun col ↦ (col.take k).count b).sum := by
  induction C with
  | nil => simp
  | cons c cs ih =>
    have hcs : (cs.map List.length).SortedGE := by
      rw [map_cons, sortedGE_iff_pairwise, pairwise_cons] at hC
      exact sortedGE_iff_pairwise.mpr hC.2
    have hstep (i : ℕ) :
        ((transposeTableau (c :: cs)).getD i []).count b =
          c[i]?.toList.count b + ((transposeTableau cs).getD i []).count b := by
      rw [getD_transposeTableau_cons hC i]
      by_cases hi : i < c.length
      · simp only [hi, ↓reduceDIte, count_cons_eq_ite, getElem?_eq_getElem hi,
          Option.toList_some, count_nil]
        omega
      · have hhead : (transposeTableau cs).length ≤ i := by
          rw [length_transposeTableau]
          cases cs with
          | nil => simp
          | cons c' _ =>
            rw [map_cons, map_cons, sortedGE_iff_pairwise, pairwise_cons] at hC
            exact (hC.1 c'.length mem_cons_self).trans (not_lt.mp hi)
        simp only [hi, ↓reduceDIte, count_nil, getElem?_eq_none (not_lt.mp hi),
          Option.toList_none, getD_eq_default _ _ hhead, add_zero]
    simp_rw [hstep]
    rw [Finset.sum_add_distrib, sum_range_count_toList_getElem?, ih hcs, map_cons, sum_cons]

private theorem count_take_set_of_lt {col : List α} {r k : ℕ} (hr : r < col.length) (hrk : r < k)
    (x b : α) :
    ((col.set r x).take k).count b + (if col[r] = b then 1 else 0) =
      (col.take k).count b + (if x = b then 1 else 0) := by
  have hrt : r < (col.take k).length := by simp [hr, hrk]
  have hp := (set_append_singleton_perm hrt x).count_eq b
  rw [← take_set_of_lt hrk, count_append, count_singleton_eq_ite, count_cons_eq_ite,
    getElem_take] at hp
  exact hp

private theorem sum_take_count_colInsertCols {C : List (List α)} (hC : C.IsTableauCols)
    (x b : α) (k : ℕ) :
    (C.map fun col ↦ (col.take (k + 1)).count b).sum ≤
      ((colInsertCols x C).map fun col ↦ (col.take (k + 1)).count b).sum ∧
    ((∀ hk : k < (C.headD []).length, x ≤ (C.headD [])[k]) →
      (C.map fun col ↦ (col.take (k + 1)).count b).sum + (if x = b then 1 else 0) ≤
        ((colInsertCols x C).map fun col ↦ (col.take (k + 1)).count b).sum) := by
  induction C generalizing x with
  | nil =>
    simp only [map_nil, sum_nil, colInsertCols_nil, map_cons, take_succ_cons, take_nil,
      count_singleton_eq_ite, sum_cons, add_zero, zero_add]
    exact ⟨Nat.zero_le _, fun _ ↦ le_rfl⟩
  | cons col cols ih =>
    obtain ⟨-, hs, hleft, hcols⟩ := isTableauCols_cons.mp hC
    have hclaimB (hx : ∀ hk : k < col.length, x ≤ col[k]) :
        ((col :: cols).map fun c ↦ (c.take (k + 1)).count b).sum + (if x = b then 1 else 0) ≤
          ((colInsertCols x (col :: cols)).map fun c ↦ (c.take (k + 1)).count b).sum := by
      cases hb : (colBump x col).2 with
      | none =>
        have hlt := (colBump_snd_eq_none_iff x col).mp hb
        have hlen : col.length ≤ k := by
          by_contra hgt
          exact absurd (hx (not_le.mp hgt)) (not_le.mpr (hlt _ (getElem_mem (not_le.mp hgt))))
        rw [colInsertCols_cons_of_eq_none cols hb, colBump_of_forall_lt x col hlt]
        dsimp only
        rw [map_cons, sum_cons, map_cons, sum_cons, take_of_length_le (by omega),
          take_of_length_le (by rw [length_append, length_singleton]; omega), count_append,
          count_singleton_eq_ite]
        omega
      | some y =>
        obtain ⟨r, hr, hcol', hcolr, hpre, -⟩ := exists_set_of_colBump_snd_eq_some hb
        have hrk : r < k + 1 := by
          by_contra hgt
          have hklt : k < r := by omega
          exact absurd (hx (hklt.trans hr)) (not_le.mpr (hpre k hklt))
        have hy_cond : ∀ hk : k < (cols.headD []).length, y ≤ (cols.headD [])[k] := by
          intro hk
          have hkc : k < col.length := hk.trans_le hleft.length_le
          have hy_le : y ≤ col[k] := by
            rw [← hcolr]
            rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hrk) with rfl | hrlt
            · exact le_rfl
            · exact ((pairwise_iff_getElem.mp (sortedLT_iff_pairwise.mp hs)) r k hr hkc hrlt).le
          exact hy_le.trans (hleft.getElem_le k hkc hk)
        have hc_eq := count_take_set_of_lt hr hrk x b
        rw [hcolr] at hc_eq
        have ihB := (ih hcols y).2 hy_cond
        rw [colInsertCols_cons_of_eq_some cols hb, hcol', map_cons, sum_cons, map_cons, sum_cons]
        omega
    refine ⟨?_, fun hx ↦ hclaimB (by simpa using hx)⟩
    by_cases hx : ∀ hk : k < col.length, x ≤ col[k]
    · have hB := hclaimB hx
      omega
    · push Not at hx
      obtain ⟨hkc, hlt_k⟩ := hx
      cases hb : (colBump x col).2 with
      | none =>
        have hlt := (colBump_snd_eq_none_iff x col).mp hb
        rw [colInsertCols_cons_of_eq_none cols hb, colBump_of_forall_lt x col hlt,
          map_cons, sum_cons, map_cons, sum_cons, take_append_of_le_length (Nat.succ_le_of_lt hkc)]
      | some y =>
        obtain ⟨r, hr, hcol', hcolr, -, hxy⟩ := exists_set_of_colBump_snd_eq_some hb
        have hkr : k + 1 ≤ r := by
          by_contra hlt_r
          have hrle : r ≤ k := by omega
          have hcr_le : col[r] ≤ col[k] := by
            rcases eq_or_lt_of_le hrle with rfl | hrlt
            · exact le_rfl
            · exact ((pairwise_iff_getElem.mp (sortedLT_iff_pairwise.mp hs)) r k hr hkc hrlt).le
          rw [hcolr] at hcr_le
          exact absurd (hlt_k.trans_le hxy) (not_lt.mpr hcr_le)
        have ihA := (ih hcols y).1
        rw [colInsertCols_cons_of_eq_some cols hb, hcol', map_cons, sum_cons, map_cons, sum_cons,
          take_set_of_le hkr x]
        omega

/-- **Column-insertion row-count dominance**: for any semistandard tableau `T`, any letters
`a, b : α`, and any cutoff `k`, column insertion `colInsert a T` weakly increases the total
multiplicity of `b` in the top `k` rows. -/
theorem sum_count_colInsert_ge {T : List (List α)} (hT : T.IsTableauRows) (a b : α) (k : ℕ) :
    ∑ i ∈ Finset.range k, (T.getD i []).count b ≤
      ∑ i ∈ Finset.range k, ((colInsert a T).getD i []).count b := by
  cases k with
  | zero => simp
  | succ k =>
    have hC := isTableauCols_transposeTableau hT
    have hC' := hC.colInsertCols a
    conv_lhs => rw [← transposeTableau_transposeTableau_of_rows hT]
    rw [colInsert_def, sum_count_transposeTableau_eq hC.sortedGE_map_length,
      sum_count_transposeTableau_eq hC'.sortedGE_map_length]
    exact (sum_take_count_colInsertCols hC a b k).1

end RowCountDominance

/-! ### Concrete witnesses -/

section Witnesses

/-- Non-degenerate column insertion witness on `T = [[1, 2], [2, 3]]` with repeated letters:
inserting `1` on the left produces `[[1, 1, 2], [2, 3]]` and satisfies `List.IsTableauRows`. -/
theorem colInsert_example_tableau :
    colInsert 1 ([[1, 2], [2, 3]] : List (List ℕ)) = [[1, 1, 2], [2, 3]] ∧
      (colInsert 1 ([[1, 2], [2, 3]] : List (List ℕ))).IsTableauRows := by
  have hval : colInsert 1 ([[1, 2], [2, 3]] : List (List ℕ)) = [[1, 1, 2], [2, 3]] := by decide
  refine ⟨hval, ?_⟩
  rw [hval]
  refine isTableauRows_cons.mpr ⟨by simp, by decide, ⟨by decide, by decide⟩,
    isTableauRows_cons.mpr ⟨by simp, by decide, isRowAbove_nil _, isTableauRows_nil⟩⟩

/-- Concrete commutation witness for row insertion and column insertion on a semistandard tableau
with repeated entries:
`rowInsert 1 (colInsert 2 [[1, 2], [3]]) = colInsert 2 (rowInsert 1 [[1, 2], [3]])`. -/
theorem rowInsert_colInsert_comm_example :
    rowInsert 1 (colInsert 2 ([[1, 2], [3]] : List (List ℕ))) =
      colInsert 2 (rowInsert 1 ([[1, 2], [3]] : List (List ℕ))) := by
  have hc : colInsert 2 ([[1, 2], [3]] : List (List ℕ)) = [[1, 2], [2, 3]] := by decide
  have hr1 : rowInsert 1 ([[1, 2], [2, 3]] : List (List ℕ)) = [[1, 1], [2, 2], [3]] := by
    rw [rowInsert_cons_of_eq_some [[2, 3]] (y := 2) (by simp),
      rowInsert_cons_of_eq_some [] (y := 3) (by simp)]
    simp
  have hr2 : rowInsert 1 ([[1, 2], [3]] : List (List ℕ)) = [[1, 1], [2], [3]] := by
    rw [rowInsert_cons_of_eq_some [[3]] (y := 2) (by simp),
      rowInsert_cons_of_eq_some [] (y := 3) (by simp)]
    simp
  have hc2 : colInsert 2 ([[1, 1], [2], [3]] : List (List ℕ)) = [[1, 1], [2, 2], [3]] := by
    decide
  rw [hc, hr1, hr2, hc2]

end Witnesses

end Plactic
