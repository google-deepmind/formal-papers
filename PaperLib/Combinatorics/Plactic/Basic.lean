/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.Plactic.ColumnInsertion
public import PaperLib.Combinatorics.Plactic.Knuth

/-!
# Plactic Bridge: Column Insertion, Left-Right Commutativity, and Trace Dominance

This module bridges `PaperLib.Combinatorics.Plactic.Knuth` and
`PaperLib.Combinatorics.Plactic.ColumnInsertion` over any `[LinearOrder α]`, proving the
fundamental identities relating Schensted column insertion, row insertion, Knuth equivalence, and
exact row-multiplicity tracking along bumping paths.

## Main declarations

- **Column bumping and Knuth equivalence**: `Plactic.knuthEquiv_cons_reverse_colBump`,
  `Plactic.knuthEquiv_cons_colReadingWord_colInsertCols`,
  `Plactic.knuthEquiv_colReadingWord_rowReadingWord`.
- **Left insertion and commutativity**: `Plactic.insertionTableau_cons`,
  `Plactic.insertionTableau_append_left`, `Plactic.knuthEquiv_rowReadingWord_colInsert`,
  `Plactic.rowInsert_colInsert_comm`.
- **Word-level dominance**: `Plactic.sum_count_insertionTableau_append_singleton_le`,
  `Plactic.sum_count_insertionTableau_cons_ge`,
  `Plactic.sum_count_insertionTableau_append_right_le`,
  `Plactic.sum_count_insertionTableau_append_left_ge`,
  `Plactic.count_getD_insertionTableau_eq_of_knuthEquiv_comm`.
- **Row-insertion trace and exact bump detection**: `Plactic.rowInsertTrace`,
  `Plactic.rowInsertTrace_zero`, `Plactic.rowInsertTrace_succ_cons`, `Plactic.rowInsertTrace_succ`,
  `Plactic.rowInsertTrace_strictMono`, `Plactic.sum_count_rowInsert_lt_of_rowInsertTrace_succ`,
  `Plactic.le_of_mem_getD_of_rowInsertTrace_eq_some_of_no_bump`,
  `Plactic.rowInsertTrace_succ_eq_some_of_mem`, `Plactic.rowInsert_lt_row_of_count_eq`,
  `Plactic.foldl_rowInsert_lt_row_of_sum_count_eq`.
- **Concrete witnesses**: `Plactic.insertionTableau_cons_two_one_three_two`,
  `Plactic.rowInsert_two_colInsert_one_comm_witness`,
  `Plactic.rowInsertTrace_one_two_three_witness`.

## References

* D. E. Knuth, *Permutations, matrices, and generalized Young tableaux*, Pacific J. Math. 34
  (1970), 709--727.
* W. Fulton, *Young Tableaux*, Cambridge University Press (1997), Section 2.1 and Appendix A.2.
* Bruce E. Sagan, Alexander N. Wilson, *Centralizers in the plactic monoid*, arXiv:2410.20460
  (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Plactic

open TauCeti

open List

/-! ### Column bumping and Knuth equivalence -/

section ColBumpKnuth

variable {α : Type*} [LinearOrder α]

private theorem knuthEquiv_cons_append_singleton_of_pairwise_gt {a y : α} (hay : a ≤ y) :
    ∀ {u : List α}, u.Pairwise (· > ·) → (∀ z ∈ u, y < z) →
      KnuthEquiv (a :: u ++ [y]) (u ++ [a, y])
  | [], _, _ => knuthEquiv_refl _
  | [c], _, hy => by simpa using knuthEquiv_acb_cab [] [] hay (hy c mem_cons_self)
  | c :: b :: u, hpw, hy => by
    have h1 := knuthEquiv_acb_cab [] (u ++ [y])
      (hay.trans (hy b (mem_cons_of_mem _ mem_cons_self)).le)
      ((pairwise_cons.mp hpw).1 b mem_cons_self)
    have h2 := (knuthEquiv_cons_append_singleton_of_pairwise_gt hay (pairwise_cons.mp hpw).2
      fun z hz ↦ hy z (mem_cons_of_mem _ hz)).append_left [c]
    simpa [List.append_assoc] using knuthEquiv_trans h1 h2

private theorem knuthEquiv_pair_append_of_pairwise_gt {y : α} :
    ∀ (x : α) {v : List α}, x ≤ y → v.Pairwise (· > ·) → (∀ z ∈ v, z < x) →
      KnuthEquiv ([x, y] ++ v) (x :: v ++ [y])
  | _, [], _, _, _ => knuthEquiv_refl _
  | x, w :: v, hxy, hpw, hzx => by
    have hwx : w < x := hzx w mem_cons_self
    have h1 := knuthEquiv_symm (knuthEquiv_bac_bca [] v hwx hxy)
    have h2 := (knuthEquiv_pair_append_of_pairwise_gt w (hwx.le.trans hxy)
      (pairwise_cons.mp hpw).2 fun z hz ↦ (pairwise_cons.mp hpw).1 z hz).append_left [x]
    simpa [List.append_assoc] using knuthEquiv_trans h1 h2

/-- Prepending `a` to the reversed strictly increasing column `col` is Knuth-equivalent to the
reversed updated column followed by any bumped letter. -/
theorem knuthEquiv_cons_reverse_colBump {col : List α} (hcol : col.SortedLT) (a : α) :
    KnuthEquiv (a :: col.reverse) ((colBump a col).1.reverse ++ (colBump a col).2.toList) := by
  cases hb : (colBump a col).2 with
  | none =>
    rw [colBump_of_forall_lt a col ((colBump_snd_eq_none_iff a col).mp hb)]
    simp
  | some y =>
    obtain ⟨before, after, hcol_eq, hout, hlt, hay⟩ :=
      (colBump_eq_some_iff a y col (colBump a col).1).mp (Prod.ext rfl hb)
    subst hcol_eq
    rw [hout, Option.toList_some]
    rw [sortedLT_iff_pairwise, pairwise_append, pairwise_cons] at hcol
    have hstep1 := (knuthEquiv_cons_append_singleton_of_pairwise_gt hay
      (pairwise_reverse.mpr (hcol.2.1.2.imp fun h ↦ h))
      fun z hz ↦ hcol.2.1.1 z (mem_reverse.mp hz)).append_right before.reverse
    have hstep2 : KnuthEquiv ((after.reverse ++ [a, y]) ++ before.reverse)
        (after.reverse ++ (a :: before.reverse ++ [y])) := by
      simpa only [List.append_assoc] using (knuthEquiv_pair_append_of_pairwise_gt a hay
        (pairwise_reverse.mpr (hcol.1.imp fun h ↦ h))
        fun z hz ↦ hlt z (mem_reverse.mp hz)).append_left after.reverse
    simpa [List.reverse_append, List.append_assoc] using knuthEquiv_trans hstep1 hstep2

/-- Prepending `a` to the column reading word of a column-list tableau `C` is Knuth-equivalent to
the column reading word of `colInsertCols a C`. -/
theorem knuthEquiv_cons_colReadingWord_colInsertCols {C : List (List α)} (hC : C.IsTableauCols)
    (a : α) : KnuthEquiv (a :: colReadingWord C) (colReadingWord (colInsertCols a C)) := by
  induction C generalizing a with
  | nil => simp
  | cons col cols ih =>
    have h1 := (knuthEquiv_cons_reverse_colBump (hC.sortedLT col mem_cons_self) a).append_right
      (colReadingWord cols)
    rw [colReadingWord_cons]
    cases hb : (colBump a col).2 with
    | none =>
      rw [colInsertCols_cons_of_eq_none cols hb, colReadingWord_cons]
      simpa [hb] using h1
    | some y =>
      rw [hb, Option.toList_some, List.append_assoc] at h1
      rw [colInsertCols_cons_of_eq_some cols hb, colReadingWord_cons]
      exact knuthEquiv_trans h1 ((ih hC.tail y).append_left (colBump a col).1.reverse)

/-- For every semistandard tableau `T`, its column reading word is Knuth-equivalent to its row
reading word. -/
theorem knuthEquiv_colReadingWord_rowReadingWord {T : List (List α)} (hT : T.IsTableauRows) :
    KnuthEquiv (colReadingWord (transposeTableau T)) (rowReadingWord T) := by
  rw [knuthEquiv_iff_insertionTableau_eq, insertionTableau_def,
    robinsonSchensted_fst_colReadingWord (isTableauCols_transposeTableau hT),
    transposeTableau_transposeTableau_of_rows hT, insertionTableau_rowReadingWord hT]

end ColBumpKnuth

/-! ### Left insertion equals column insertion and left-right commutativity -/

section LeftInsertionComm

variable {α : Type*} [LinearOrder α]

/-- **Left insertion equals column insertion**: prepending a letter `a` to a word `w` applies
`Plactic.colInsert a` to `insertionTableau w`. -/
theorem insertionTableau_cons (a : α) (w : List α) :
    insertionTableau (a :: w) = colInsert a (insertionTableau w) := by
  have hT := isTableauRows_insertionTableau w
  have hC := isTableauCols_transposeTableau hT
  have hw := knuthEquiv_trans (knuthEquiv_rowReadingWord_insertionTableau w)
    (knuthEquiv_symm (knuthEquiv_colReadingWord_rowReadingWord hT))
  have hc : KnuthEquiv (a :: w)
      (colReadingWord (colInsertCols a (transposeTableau (insertionTableau w)))) :=
    knuthEquiv_trans (hw.append_left [a])
      (knuthEquiv_cons_colReadingWord_colInsertCols hC a)
  rw [knuthEquiv_imp_insertionTableau_eq hc, insertionTableau_def,
    robinsonSchensted_fst_colReadingWord (hC.colInsertCols a), colInsert_def]

/-- Prepending a prefix `u` to `w` folds `Plactic.colInsert` from the right over `u` starting at
`insertionTableau w`. -/
theorem insertionTableau_append_left (u w : List α) :
    insertionTableau (u ++ w) = u.foldr colInsert (insertionTableau w) := by
  induction u with
  | nil => simp
  | cons a u ih => rw [List.cons_append, insertionTableau_cons, List.foldr_cons, ih]

/-- Column insertion of `a` preserves Knuth equivalence on the row reading word with `a` prepended:
`a :: rowReadingWord T ≡ rowReadingWord (colInsert a T)`. -/
theorem knuthEquiv_rowReadingWord_colInsert {T : List (List α)} (hT : T.IsTableauRows) (a : α) :
    KnuthEquiv (a :: rowReadingWord T) (rowReadingWord (colInsert a T)) := by
  rw [knuthEquiv_iff_insertionTableau_eq, insertionTableau_cons, insertionTableau_rowReadingWord hT,
    insertionTableau_rowReadingWord (hT.colInsert a)]

/-- **Left-right insertion commutativity**: row insertion and column insertion commute on every
semistandard tableau `T`. -/
theorem rowInsert_colInsert_comm {T : List (List α)} (hT : T.IsTableauRows) (a b : α) :
    rowInsert b (colInsert a T) = colInsert a (rowInsert b T) := by
  rw [← insertionTableau_rowReadingWord hT, ← insertionTableau_cons,
    ← insertionTableau_append_singleton, List.cons_append, insertionTableau_cons,
    insertionTableau_append_singleton, insertionTableau_rowReadingWord hT]

end LeftInsertionComm

/-! ### Word-level row-multiplicity dominance -/

section WordDominance

variable {α : Type*} [LinearOrder α]

/-- Appending a letter `a ≠ b` weakly decreases the total multiplicity of `b` in the top `k` rows
of the insertion tableau. -/
theorem sum_count_insertionTableau_append_singleton_le {a b : α} (hab : a ≠ b) (w : List α)
    (k : ℕ) :
    ∑ i ∈ Finset.range k, ((insertionTableau (w ++ [a])).getD i []).count b ≤
      ∑ i ∈ Finset.range k, ((insertionTableau w).getD i []).count b := by
  rw [insertionTableau_append_singleton]; exact sum_count_rowInsert_le hab (insertionTableau w) k

/-- Prepending any letter `a` weakly increases the total multiplicity of any letter `b` in the top
`k` rows of the insertion tableau (in particular when `a ≠ b`). -/
theorem sum_count_insertionTableau_cons_ge (a b : α) (w : List α) (k : ℕ) :
    ∑ i ∈ Finset.range k, ((insertionTableau w).getD i []).count b ≤
      ∑ i ∈ Finset.range k, ((insertionTableau (a :: w)).getD i []).count b := by
  rw [insertionTableau_cons]; exact sum_count_colInsert_ge (isTableauRows_insertionTableau w) a b k

/-- Appending a word `u` not containing `b` weakly decreases the total multiplicity of `b` in the
top `k` rows of the insertion tableau. -/
theorem sum_count_insertionTableau_append_right_le {b : α} {u : List α} (hb : b ∉ u) (w : List α)
    (k : ℕ) :
    ∑ i ∈ Finset.range k, ((insertionTableau (w ++ u)).getD i []).count b ≤
      ∑ i ∈ Finset.range k, ((insertionTableau w).getD i []).count b := by
  induction u using List.reverseRecOn with
  | nil => simp
  | append_singleton u a ih =>
    rw [← List.append_assoc]
    exact (sum_count_insertionTableau_append_singleton_le (fun h ↦ hb (by simp [h])) (w ++ u) k)
      |>.trans (ih fun h ↦ hb (mem_append_left _ h))

/-- Prepending any word `u` weakly increases the total multiplicity of any letter `b` in the top
`k` rows of the insertion tableau (in particular when `b ∉ u`). -/
theorem sum_count_insertionTableau_append_left_ge (u w : List α) (b : α) (k : ℕ) :
    ∑ i ∈ Finset.range k, ((insertionTableau w).getD i []).count b ≤
      ∑ i ∈ Finset.range k, ((insertionTableau (u ++ w)).getD i []).count b := by
  induction u with
  | nil => simp
  | cons a u ih =>
    rw [List.cons_append]
    exact ih.trans (sum_count_insertionTableau_cons_ge a b (u ++ w) k)

/-- If `u ++ w ≡ w ++ u` and `b ∉ u`, then `insertionTableau (w ++ u)` and
`insertionTableau (u ++ w)` have the exact same multiplicity of `b` in every row `i` as
`insertionTableau w`. -/
theorem count_getD_insertionTableau_eq_of_knuthEquiv_comm {u w : List α}
    (hcomm : KnuthEquiv (u ++ w) (w ++ u)) {b : α} (hb : b ∉ u) (i : ℕ) :
    ((insertionTableau (w ++ u)).getD i []).count b = ((insertionTableau w).getD i []).count b ∧
      ((insertionTableau (u ++ w)).getD i []).count b =
        ((insertionTableau w).getD i []).count b := by
  have htab : insertionTableau (u ++ w) = insertionTableau (w ++ u) :=
    knuthEquiv_imp_insertionTableau_eq hcomm
  have hsum (k : ℕ) :
      ∑ r ∈ Finset.range k, ((insertionTableau (w ++ u)).getD r []).count b =
        ∑ r ∈ Finset.range k, ((insertionTableau w).getD r []).count b :=
    le_antisymm (sum_count_insertionTableau_append_right_le hb w k)
      (htab ▸ sum_count_insertionTableau_append_left_ge u w b k)
  have hsucc := hsum (i + 1)
  have hcur := hsum i
  rw [Finset.sum_range_succ, Finset.sum_range_succ, hcur] at hsucc
  have heq : ((insertionTableau (w ++ u)).getD i []).count b =
      ((insertionTableau w).getD i []).count b := by omega
  exact ⟨heq, htab ▸ heq⟩

end WordDominance

/-! ### Row-insertion trace and exact bump detection -/

section RowInsertTrace

variable {α : Type*} [LinearOrder α]

/-- The letter entering row `i` during Schensted row insertion `Plactic.rowInsert x T`, returning
`some x` at row `0` and propagating the bumped letter row by row (`none` once insertion ends). -/
def rowInsertTrace (x : α) (T : List (List α)) : ℕ → Option α
  | 0 => some x
  | i + 1 => (rowInsertTrace x T i).bind fun z ↦ (rowBump z (T.getD i [])).2

/-- Definitional unfolding of `Plactic.rowInsertTrace`. -/
theorem rowInsertTrace_def (x : α) (T : List (List α)) (i : ℕ) :
    rowInsertTrace x T i = match i with
      | 0 => some x
      | i + 1 => (rowInsertTrace x T i).bind fun z ↦ (rowBump z (T.getD i [])).2 := by
  cases i <;> rfl

/-- The letter entering row `0` during `rowInsert x T` is `some x`. -/
@[simp]
theorem rowInsertTrace_zero (x : α) (T : List (List α)) : rowInsertTrace x T 0 = some x := rfl

/-- Row-index recursion for `Plactic.rowInsertTrace`: the letter entering row `i + 1` is obtained
by bumping the letter entering row `i` into row `i` of `T`. -/
theorem rowInsertTrace_succ (x : α) (T : List (List α)) (i : ℕ) :
    rowInsertTrace x T (i + 1) =
      (rowInsertTrace x T i).bind fun z ↦ (rowBump z (T.getD i [])).2 := rfl

/-- Beyond row `0`, no letter is passed down when inserting into the empty tableau. -/
@[simp]
theorem rowInsertTrace_nil_succ (x : α) (i : ℕ) : rowInsertTrace x [] (i + 1) = none := by
  induction i <;> simp [rowInsertTrace_succ, *]

/-- Recursive step of `Plactic.rowInsertTrace` on a nonempty tableau `row :: rows`. -/
theorem rowInsertTrace_succ_cons (x : α) (row : List α) (rows : List (List α)) (i : ℕ) :
    rowInsertTrace x (row :: rows) (i + 1) =
      (rowBump x row).2.elim none (rowInsertTrace · rows i) := by
  induction i with
  | zero =>
    rw [rowInsertTrace_succ, rowInsertTrace_zero, Option.bind_some, getD_cons_zero]
    cases (rowBump x row).2 <;> simp
  | succ i ih =>
    rw [rowInsertTrace_succ, ih]
    cases (rowBump x row).2 <;> simp [rowInsertTrace_succ]

/-- When nothing is bumped from the top row, `rowInsertTrace` vanishes on all positive rows. -/
theorem rowInsertTrace_succ_cons_of_eq_none {x : α} {row : List α} (rows : List (List α))
    (h : (rowBump x row).2 = none) (i : ℕ) :
    rowInsertTrace x (row :: rows) (i + 1) = none := by simp [rowInsertTrace_succ_cons, h]

/-- When `y` is bumped from the top row, `rowInsertTrace` at row `i + 1` shifts to `y` on `rows`
at row `i`. -/
theorem rowInsertTrace_succ_cons_of_eq_some {x y : α} {row : List α} (rows : List (List α))
    (h : (rowBump x row).2 = some y) (i : ℕ) :
    rowInsertTrace x (row :: rows) (i + 1) = rowInsertTrace y rows i := by
  simp [rowInsertTrace_succ_cons, h]

/-- Successive letters along the bumping path of `rowInsert` strictly increase. -/
theorem rowInsertTrace_strictMono {x : α} {T : List (List α)} {i : ℕ} {a b : α}
    (ha : rowInsertTrace x T i = some a) (hb : rowInsertTrace x T (i + 1) = some b) :
    a < b := by
  rw [rowInsertTrace_succ, ha, Option.bind_some] at hb
  exact lt_of_rowBump_snd_eq_some hb

/-- Every letter appearing at step `i + 1` of `rowInsertTrace` belonged to row `i` of `T`. -/
theorem mem_getD_of_rowInsertTrace_succ {x b : α} {T : List (List α)} {i : ℕ}
    (h : rowInsertTrace x T (i + 1) = some b) : b ∈ T.getD i [] := by
  rw [rowInsertTrace_succ] at h
  cases hcur : rowInsertTrace x T i with
  | none => simp [hcur] at h
  | some z => rw [hcur, Option.bind_some] at h; exact mem_of_rowBump_snd_eq_some h

/-- Any letter in row `r` of `rowInsert x T` either was already in row `r` of `T` or entered row
`r` along `rowInsertTrace x T`. -/
theorem mem_getD_rowInsert {x a : α} {T : List (List α)} {r : ℕ}
    (ha : a ∈ (rowInsert x T).getD r []) :
    a ∈ T.getD r [] ∨ rowInsertTrace x T r = some a := by
  induction T generalizing x r with
  | nil =>
    cases r with
    | zero =>
      simp only [rowInsert_nil, getD_cons_zero, mem_singleton] at ha
      exact Or.inr (by simp [ha])
    | succ r => simp at ha
  | cons row rows ih =>
    cases r with
    | zero =>
      have h0 : a ∈ (rowBump x row).1 := by
        cases hb : (rowBump x row).2 with
        | none => simpa [rowInsert_cons_of_eq_none rows hb] using ha
        | some y => simpa [rowInsert_cons_of_eq_some rows hb] using ha
      exact (mem_cons.mp ((rowBump_perm x row).subset (mem_append_left _ h0))).elim
        (fun h ↦ Or.inr (by simp [h])) Or.inl
    | succ r =>
      cases hb : (rowBump x row).2 with
      | none => rw [rowInsert_cons_of_eq_none rows hb, getD_cons_succ] at ha; exact Or.inl ha
      | some y =>
        rw [rowInsert_cons_of_eq_some rows hb, getD_cons_succ] at ha
        rw [rowInsertTrace_succ_cons_of_eq_some rows hb r]
        simpa using ih ha

private theorem count_rowBump_fst_of_snd_eq_some {x y : α} {row : List α}
    (hb : (rowBump x row).2 = some y) (b : α) :
    ((rowBump x row).1).count b + (if y = b then 1 else 0) =
      row.count b + (if x = b then 1 else 0) := by
  have hp := (rowBump_perm x row).count_eq b
  rw [hb, count_append, Option.toList_some] at hp
  by_cases h1 : x = b <;> by_cases h2 : y = b <;>
    simp [h1, h2, eq_comm] at hp ⊢ <;> omega

/-- **Strict drop when bumping a letter**: if `b` is bumped out of row `i` during `rowInsert x T`
(`rowInsertTrace x T (i + 1) = some b`), then `x < b` and the total multiplicity of `b` in the top
`i + 1` rows drops by exactly `1`. -/
theorem sum_count_rowInsert_lt_of_rowInsertTrace_succ {x b : α} {T : List (List α)} {i : ℕ}
    (h : rowInsertTrace x T (i + 1) = some b) :
    x < b ∧
      ∑ r ∈ Finset.range (i + 1), ((rowInsert x T).getD r []).count b + 1 =
        ∑ r ∈ Finset.range (i + 1), (T.getD r []).count b := by
  induction T generalizing x i with
  | nil => simp at h
  | cons row rows ih =>
    cases hb : (rowBump x row).2 with
    | none => simp [rowInsertTrace_succ_cons_of_eq_none, hb] at h
    | some y =>
      have hxy : x < y := lt_of_rowBump_snd_eq_some hb
      rw [rowInsertTrace_succ_cons_of_eq_some rows hb] at h
      cases i with
      | zero =>
        rw [rowInsertTrace_zero] at h
        obtain rfl : y = b := Option.some.inj h
        refine ⟨hxy, ?_⟩
        rw [rowInsert_cons_of_eq_some rows hb, Finset.sum_range_one, Finset.sum_range_one,
          getD_cons_zero, getD_cons_zero]
        simpa [hxy.ne] using count_rowBump_fst_of_snd_eq_some hb y
      | succ i =>
        obtain ⟨hyb, hsum⟩ := ih h
        have hxb : x < b := hxy.trans hyb
        refine ⟨hxb, ?_⟩
        rw [rowInsert_cons_of_eq_some rows hb]
        conv_lhs => rw [Finset.sum_range_succ']
        conv_rhs => rw [Finset.sum_range_succ']
        simp only [getD_cons_zero, getD_cons_succ]
        have hc := count_rowBump_fst_of_snd_eq_some hb b
        rw [ite_eq_right hyb.ne, ite_eq_right hxb.ne, add_zero, add_zero] at hc
        omega

/-- **Exact bump-detection corollary**: if `z` enters row `i` during `rowInsert x T`, and no
letter `b > z` suffers a drop in partial multiplicity across the top `i + 1` rows, then every entry
of row `i` of `T` is at most `z`. -/
theorem le_of_mem_getD_of_rowInsertTrace_eq_some_of_no_bump {x z : α} {T : List (List α)} {i : ℕ}
    (htrace : rowInsertTrace x T i = some z)
    (hno : ∀ b, z < b →
      ∑ r ∈ Finset.range (i + 1), ((rowInsert x T).getD r []).count b =
        ∑ r ∈ Finset.range (i + 1), (T.getD r []).count b) :
    ∀ c ∈ T.getD i [], c ≤ z := by
  intro c hc
  by_contra hcz
  have hne : (rowBump z (T.getD i [])).2 ≠ none := by
    rw [ne_eq, rowBump_snd_eq_none_iff]
    exact fun hall ↦ absurd (hall c hc) hcz
  obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp hne
  have htrace' : rowInsertTrace x T (i + 1) = some b := by
    rw [rowInsertTrace_succ, htrace, Option.bind_some, hb]
  have hdrop := (sum_count_rowInsert_lt_of_rowInsertTrace_succ htrace').2
  have heq := hno b (rowInsertTrace_strictMono htrace htrace')
  omega

private theorem sortedLE_getD_of_isTableauRows {T : List (List α)} (hT : T.IsTableauRows) (i : ℕ) :
    (T.getD i []).SortedLE := by
  by_cases hi : i < T.length
  · rw [getD_eq_getElem _ _ hi]; exact hT.sortedLE _ (getElem_mem hi)
  · rw [getD_eq_default _ _ (not_lt.mp hi)]; exact sortedLE_nil

/-- If `a` enters row `i` of a tableau `T`, and `b > a` lies in row `i` of `T` with no entry
strictly between `a` and `b` in row `i`, then `a` bumps `b` out to row `i + 1`. -/
theorem rowInsertTrace_succ_eq_some_of_mem {x a b : α} {T : List (List α)} {i : ℕ}
    (hT : T.IsTableauRows) (htrace : rowInsertTrace x T i = some a) (hb : b ∈ T.getD i [])
    (hab : a < b) (hmin : ∀ c ∈ T.getD i [], a < c → b ≤ c) :
    rowInsertTrace x T (i + 1) = some b := by
  have hne : (rowBump a (T.getD i [])).2 ≠ none := by
    rw [ne_eq, rowBump_snd_eq_none_iff]
    exact fun hall ↦ absurd (hall b hb) (not_le.mpr hab)
  obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.mp hne
  obtain ⟨before, after, hrow_eq, _, hle, hay⟩ :=
    (rowBump_eq_some_iff a y (T.getD i []) (rowBump a (T.getD i [])).1).mp (Prod.ext rfl hy)
  have hsort := sortedLE_getD_of_isTableauRows hT i
  rw [hrow_eq, sortedLE_iff_pairwise, pairwise_append, pairwise_cons] at hsort
  have hyb : y ≤ b := by
    rcases mem_append.mp (hrow_eq ▸ hb) with hbef | htail
    · exact absurd (hle b hbef) (not_le.mpr hab)
    · rcases mem_cons.mp htail with rfl | haft
      · exact le_rfl
      · exact hsort.2.1.1 b haft
  rw [rowInsertTrace_succ, htrace, Option.bind_some, hy,
    le_antisymm hyb (hmin y (mem_of_rowBump_snd_eq_some hy) hay)]

/-- **Preservation of relative row order under row insertion**: if every `a` in `T` lies strictly
above every `b` in `T` (`a < b`), row insertion `rowInsert x T` preserves the row counts of `b`,
and no entry in a `b`-row lies strictly between `a` and `b`, then every `a` in `rowInsert x T`
still lies strictly above every `b`. -/
theorem rowInsert_lt_row_of_count_eq {T : List (List α)} (hT : T.IsTableauRows) {a b : α}
    (hab : a < b) (x : α)
    (hcount : ∀ r, ((rowInsert x T).getD r []).count b = (T.getD r []).count b)
    (hrel : ∀ r₁ r₂, a ∈ T.getD r₁ [] → b ∈ T.getD r₂ [] → r₁ < r₂)
    (hno : ∀ r, b ∈ T.getD r [] → ∀ c ∈ T.getD r [], a < c → b ≤ c) :
    ∀ r₁ r₂, a ∈ (rowInsert x T).getD r₁ [] → b ∈ (rowInsert x T).getD r₂ [] → r₁ < r₂ := by
  intro r₁ r₂ ha' hb'
  have hb_orig : b ∈ T.getD r₂ [] :=
    List.count_pos_iff.mp (hcount r₂ ▸ List.count_pos_iff.mpr hb')
  have hnot_trace : rowInsertTrace x T r₂ ≠ some a := fun htrace ↦ by
    have hdrop := (sum_count_rowInsert_lt_of_rowInsertTrace_succ
      (rowInsertTrace_succ_eq_some_of_mem hT htrace hb_orig hab (hno r₂ hb_orig))).2
    have heq : ∑ r ∈ Finset.range (r₂ + 1), ((rowInsert x T).getD r []).count b =
        ∑ r ∈ Finset.range (r₂ + 1), (T.getD r []).count b :=
      Finset.sum_congr rfl fun r _ ↦ hcount r
    omega
  rcases mem_getD_rowInsert ha' with ha_orig | htrace
  · exact hrel r₁ r₂ ha_orig hb_orig
  · cases r₁ with
    | zero => exact Nat.pos_of_ne_zero fun h0 ↦ hnot_trace (h0 ▸ htrace)
    | succ s =>
      exact Nat.lt_of_le_of_ne (hrel s r₂ (mem_getD_of_rowInsertTrace_succ htrace) hb_orig)
        fun heq ↦ hnot_trace (heq ▸ htrace)

private theorem sum_count_foldl_rowInsert_le {b : α} {u : List α} (hbu : b ∉ u)
    (T : List (List α)) (k : ℕ) :
    ∑ r ∈ Finset.range k, ((u.foldl (fun V x ↦ rowInsert x V) T).getD r []).count b ≤
      ∑ r ∈ Finset.range k, (T.getD r []).count b := by
  induction u generalizing T with
  | nil => simp
  | cons x u ih =>
    exact (ih (fun h ↦ hbu (mem_cons_of_mem _ h)) (rowInsert x T)).trans
      (sum_count_rowInsert_le (fun h ↦ hbu (by subst h; exact mem_cons_self)) T k)

/-- Iterated row insertion of a word `u` avoiding `b` preserves the relative row order `r₁ < r₂`
between `a` and `b` (`a < b`) whenever the partial `b`-counts agree and neither `T` nor `u`
contains any letter strictly between `a` and `b`. -/
theorem foldl_rowInsert_lt_row_of_sum_count_eq {T : List (List α)} (hT : T.IsTableauRows)
    {a b : α} (hab : a < b) {u : List α} (hbu : b ∉ u)
    (hsum : ∀ k,
      ∑ r ∈ Finset.range k, ((u.foldl (fun V x ↦ rowInsert x V) T).getD r []).count b =
        ∑ r ∈ Finset.range k, (T.getD r []).count b)
    (hrel : ∀ r₁ r₂, a ∈ T.getD r₁ [] → b ∈ T.getD r₂ [] → r₁ < r₂)
    (hnoT : ∀ c ∈ T.flatten, a < c → b ≤ c) (hnou : ∀ x ∈ u, a < x → b ≤ x) :
    ∀ r₁ r₂, a ∈ (u.foldl (fun V x ↦ rowInsert x V) T).getD r₁ [] →
      b ∈ (u.foldl (fun V x ↦ rowInsert x V) T).getD r₂ [] → r₁ < r₂ := by
  induction u generalizing T with
  | nil => simpa using hrel
  | cons x u ih =>
    have hxb : x ≠ b := fun h ↦ hbu (h ▸ mem_cons_self)
    have hbu' : b ∉ u := fun h ↦ hbu (mem_cons_of_mem _ h)
    have hsum_step (k : ℕ) :
        ∑ r ∈ Finset.range k, ((rowInsert x T).getD r []).count b =
          ∑ r ∈ Finset.range k, (T.getD r []).count b :=
      le_antisymm (sum_count_rowInsert_le hxb T k)
        ((hsum k).symm.trans_le (sum_count_foldl_rowInsert_le hbu' (rowInsert x T) k))
    have hcount_step (r : ℕ) :
        ((rowInsert x T).getD r []).count b = (T.getD r []).count b := by
      have h1 := hsum_step (r + 1); have h0 := hsum_step r
      rw [Finset.sum_range_succ, Finset.sum_range_succ, h0] at h1; omega
    have hrel' := rowInsert_lt_row_of_count_eq hT hab x hcount_step hrel
      fun r _ c hc hac ↦ hnoT c (mem_flatten_of_mem_getD hc) hac
    have hnoT' : ∀ c ∈ (rowInsert x T).flatten, a < c → b ≤ c := by
      intro c hc hac
      rcases mem_cons.mp ((flatten_rowInsert_perm x T).subset hc) with rfl | hmem
      · exact hnou c mem_cons_self hac
      · exact hnoT c hmem hac
    exact ih (hT.rowInsert x) hbu' (fun k ↦ (hsum k).trans (hsum_step k).symm) hrel' hnoT'
      fun y hy ↦ hnou y (mem_cons_of_mem _ hy)

end RowInsertTrace

/-! ### Concrete witnesses -/

section Witnesses

/-- Non-degenerate witness of `Plactic.insertionTableau_cons` on `2 :: [1, 3, 2] : List ℕ`,
computing both `insertionTableau [2, 1, 3, 2]` and `colInsert 2 (insertionTableau [1, 3, 2])` to
`[[1, 2], [2, 3]]`. -/
theorem insertionTableau_cons_two_one_three_two :
    insertionTableau (2 :: [1, 3, 2] : List ℕ) = [[1, 2], [2, 3]] ∧
      colInsert 2 (insertionTableau ([1, 3, 2] : List ℕ)) = [[1, 2], [2, 3]] := by
  have h132 : insertionTableau ([1, 3, 2] : List ℕ) = [[1, 2], [3]] := by
    rw [show ([1, 3, 2] : List ℕ) = ([1] ++ [3]) ++ [2] by rfl,
      insertionTableau_append_singleton, insertionTableau_append_singleton,
      insertionTableau_singleton, rowInsert_cons_of_eq_none [] (by simp),
      rowBump_of_forall_le _ _ (by simp), rowInsert_cons_of_eq_some [] (y := 3) (by simp)]
    simp
  have hcol : colInsert (2 : ℕ) [[1, 2], [3]] = [[1, 2], [2, 3]] := by decide
  exact ⟨by rw [insertionTableau_cons, h132, hcol], h132 ▸ hcol⟩

/-- Non-degenerate witness of `Plactic.rowInsert_colInsert_comm` on `[[1, 2], [2, 3]]` with
repeated entries and a multi-column bump chain. -/
theorem rowInsert_two_colInsert_one_comm_witness :
    rowInsert 2 (colInsert 1 ([[1, 2], [2, 3]] : List (List ℕ))) = [[1, 1, 2, 2], [2, 3]] ∧
      colInsert 1 (rowInsert 2 ([[1, 2], [2, 3]] : List (List ℕ))) = [[1, 1, 2, 2], [2, 3]] := by
  have hc1 : colInsert 1 ([[1, 2], [2, 3]] : List (List ℕ)) = [[1, 1, 2], [2, 3]] := by decide
  have hr1 : rowInsert (2 : ℕ) [[1, 1, 2], [2, 3]] = [[1, 1, 2, 2], [2, 3]] := by
    rw [rowInsert_cons_of_eq_none [[2, 3]] (by simp), rowBump_of_forall_le _ _ (by simp)]; simp
  have hr2 : rowInsert (2 : ℕ) [[1, 2], [2, 3]] = [[1, 2, 2], [2, 3]] := by
    rw [rowInsert_cons_of_eq_none [[2, 3]] (by simp), rowBump_of_forall_le _ _ (by simp)]; simp
  have hc2 : colInsert 1 ([[1, 2, 2], [2, 3]] : List (List ℕ)) = [[1, 1, 2, 2], [2, 3]] := by
    decide
  rw [hc1, hr1, hr2, hc2]
  exact ⟨rfl, rfl⟩

/-- Concrete witness of `Plactic.rowInsertTrace` and
`Plactic.sum_count_rowInsert_lt_of_rowInsertTrace_succ` on inserting `1` into `[[1, 2], [2, 3]]`,
bumping `2` to row `1` and `3` to row `2`. -/
theorem rowInsertTrace_one_two_three_witness :
    rowInsertTrace 1 ([[1, 2], [2, 3]] : List (List ℕ)) 1 = some 2 ∧
      rowInsertTrace 1 ([[1, 2], [2, 3]] : List (List ℕ)) 2 = some 3 ∧
      ∑ r ∈ Finset.range 2,
          ((rowInsert 1 ([[1, 2], [2, 3]] : List (List ℕ))).getD r []).count 3 + 1 =
        ∑ r ∈ Finset.range 2, (([[1, 2], [2, 3]] : List (List ℕ)).getD r []).count 3 := by
  have ht1 : rowInsertTrace (1 : ℕ) [[1, 2], [2, 3]] 1 = some 2 := by
    rw [rowInsertTrace_succ_cons_of_eq_some [[2, 3]] (y := 2) (by simp), rowInsertTrace_zero]
  have ht2 : rowInsertTrace (1 : ℕ) [[1, 2], [2, 3]] 2 = some 3 := by
    rw [rowInsertTrace_succ_cons_of_eq_some [[2, 3]] (y := 2) (by simp),
      rowInsertTrace_succ_cons_of_eq_some [] (y := 3) (by simp), rowInsertTrace_zero]
  exact ⟨ht1, ht2, by simpa using (sum_count_rowInsert_lt_of_rowInsertTrace_succ ht2).2⟩

end Witnesses

end Plactic
