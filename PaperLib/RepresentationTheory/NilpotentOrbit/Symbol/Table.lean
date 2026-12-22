/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.RepresentationTheory.NilpotentOrbit.Symbol.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Column-Peeling Recurrences and Table Formula for Classical Lusztig Symbols

This module establishes the column-peeling and zero-padding recurrences for `symbolOfList`, the
prefix odd/even parity invariant on shifted $\beta$-sequences of classical partitions, the compact
row-length formulas for `classicalSymbolB`, `classicalSymbolC`, and `classicalSymbolD`, and the
closed column-by-column additive table formula.

## Main declarations

- **Row shifting & zero-padding lemmas (`lem:nilp-symbol-peel`)**:
  `Nat.Partition.symbolRowOfVals_cons_zero`, `Nat.Partition.symbolRowOfVals_cons_zero_map_succ`,
  `Nat.Partition.symbolRowOfVals_map_succ`, `Nat.Partition.symbolOfList_append_zero_zero`,
  `Nat.Partition.symbolOfList_map_add_one`, `Nat.Partition.symbolOfList_append_zero`,
  `Nat.Partition.symbolOfList_map_add_two`, `Nat.Partition.symbolOfList_map_sub_one_append_zero`,
  `Nat.Partition.symbolOfList_bot_ge_one_of_pos`,
  `Nat.Partition.symbolOfList_map_add_one_append_zero`,
  `Nat.Partition.symbolOfList_append_replicate_two_mul`,
  `Nat.Partition.symbolOfList_map_add_one_append_replicate_two_mul`,
  `Nat.Partition.symbolOfList_append_replicate_two_mul_add_one_map_add_one`.
- **Prefix parity counts (`prop:nilp-symbol-structure-and-shape`)**:
  `Nat.Partition.shiftedSeq_take_partTailCount_counts_isEvenPartEvenMult`,
  `Nat.Partition.shiftedSeq_take_partTailCount_counts_isOddPartEvenMult`.
- **Compact symbol shapes (`prop:nilp-symbol-structure-and-shape`)**:
  `Nat.Partition.classicalSymbolB_length`, `Nat.Partition.classicalSymbolB_length_parity`,
  `Nat.Partition.classicalSymbolC_length`, `Nat.Partition.classicalSymbolD_length`.
- **Column-by-column table formula (`thm:nilp-symbol-table`)**:
  `Nat.Partition.tableColTerm`, `Nat.Partition.tableColTerm_def`,
  `Nat.Partition.tableColTerm_top_length`, `Nat.Partition.tableColTerm_bot_length`,
  `Nat.Partition.tableSymbol`, `Nat.Partition.tableSymbol_def`,
  `Nat.Partition.tableSymbol_zero`, `Nat.Partition.tableSymbol_top_length`,
  `Nat.Partition.tableSymbol_bot_length`, `Nat.Partition.classicalSymbolB_eq_tableSymbol`,
  `Nat.Partition.classicalSymbolC_eq_tableSymbol`, `Nat.Partition.classicalSymbolD_eq_tableSymbol`.

## References

* Bao Shou, Qiao Wu, *Construction of the Symbol Invariant of Partition*, arXiv:1708.07090
  (2017) (source licensed under CC0 1.0).
-/

@[expose] public section

namespace Nat.Partition

/-! ### Internal helpers -/

private lemma index_le_of_pairwise_lt {vs : List ℕ} (hstrict : vs.Pairwise (· < ·))
    {i : ℕ} (hi : i < vs.length) : i ≤ vs[i] := by
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih =>
    have hlt := (List.pairwise_iff_getElem.mp hstrict) i (i + 1) (by omega) hi (by omega)
    have hle := ih (by omega); omega

private lemma shiftedSeq_strictMono_filter_div_two {l : List ℕ} (hsort : l.SortedGE) (r : ℕ) :
    ((((shiftedSeq l).filter fun x ↦ decide (x % 2 = r)).reverse).map (· / 2)).Pairwise
      (· < ·) := by
  have hanti := shiftedSeq_strictAnti_of_sortedGE hsort
  have hr : ((shiftedSeq l).filter fun x ↦ decide (x % 2 = r)).reverse.Pairwise (· < ·) := by
    rw [List.pairwise_reverse]; simpa [gt_iff_lt] using hanti.filter _
  rw [List.pairwise_iff_getElem] at hr ⊢
  intro i j hi hj hij
  rw [List.length_map] at hi hj
  rw [List.getElem_map, List.getElem_map]
  have hlt := hr i j hi hj hij
  have hri := of_decide_eq_true (List.mem_filter.mp (List.mem_reverse.mp (List.getElem_mem hi))).2
  have hrj := of_decide_eq_true (List.mem_filter.mp (List.mem_reverse.mp (List.getElem_mem hj))).2
  omega

private lemma shiftedSeq_append_zero (l : List ℕ) :
    shiftedSeq (l ++ [0]) = (shiftedSeq l).map (· + 1) ++ [0] := by
  apply List.ext_getElem
  · simp [shiftedSeq_length]
  · intro k hk1 hk2
    have hk1' : k < l.length + 1 := by simpa [shiftedSeq_length] using hk1
    rw [shiftedSeq_getElem (l ++ [0]) (by simpa using hk1')]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk1') with hlt | rfl
    · rw [List.getElem_append_left hlt, List.getElem_append_left (by simp [hlt]),
        List.getElem_map, shiftedSeq_getElem l hlt]
      simp only [List.length_append, List.length_singleton]; omega
    · rw [List.getElem_append_right (by simp), List.getElem_append_right (by simp)]; simp

private lemma shiftedSeq_append_zero_eq_take (l : List ℕ) :
    shiftedSeq (l ++ [0]) = (shiftedSeq (l ++ [0])).take l.length ++ [0] := by
  rw [shiftedSeq_append_zero, List.take_left' (by simp [shiftedSeq_length])]

private lemma shiftedSeq_append_zero_zero (l : List ℕ) :
    shiftedSeq (l ++ [0, 0]) = (shiftedSeq l).map (· + 2) ++ [1, 0] := by
  apply List.ext_getElem
  · simp [shiftedSeq_length]
  · intro k hk1 hk2
    have hk1' : k < l.length + 2 := by simpa [shiftedSeq_length] using hk1
    rw [shiftedSeq_getElem (l ++ [0, 0]) (by simpa using hk1')]
    by_cases hlt : k < l.length
    · rw [List.getElem_append_left hlt, List.getElem_append_left (by simp [hlt]),
        List.getElem_map, shiftedSeq_getElem l hlt]
      simp only [List.length_append, List.length_cons, List.length_nil]; omega
    · rw [List.getElem_append_right (by omega), List.getElem_append_right (by simp; omega)]
      simp only [List.length_map, shiftedSeq_length, List.length_append, List.length_cons,
        List.length_nil]
      rcases show k - l.length = 0 ∨ k - l.length = 1 by omega with h0 | h1
      · simp [h0]; omega
      · simp [h1]; omega

private lemma shiftedSeq_map_add_one (l : List ℕ) :
    shiftedSeq (l.map (· + 1)) = (shiftedSeq l).map (· + 1) := by
  apply List.ext_getElem
  · simp [shiftedSeq_length]
  · intro k hk1 hk2
    have hk1' : k < l.length := by simpa [shiftedSeq_length] using hk1
    rw [shiftedSeq_getElem (l.map (· + 1)) (by simpa using hk1'), List.getElem_map,
      List.getElem_map, shiftedSeq_getElem l hk1']
    simp only [List.length_map]; omega

private lemma shiftedSeq_map_sub_one_append_zero {l : List ℕ} (hpos : ∀ x ∈ l, 0 < x) :
    shiftedSeq (l.map (· - 1) ++ [0]) = shiftedSeq l ++ [0] := by
  apply List.ext_getElem
  · simp [shiftedSeq_length]
  · intro k hk1 hk2
    have hk1' : k < l.length + 1 := by simpa [shiftedSeq_length] using hk1
    rw [shiftedSeq_getElem (l.map (· - 1) ++ [0]) (by simpa using hk1')]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk1') with hlt | rfl
    · rw [List.getElem_append_left (by simp [hlt]), List.getElem_append_left (by simp [hlt]),
        List.getElem_map, shiftedSeq_getElem l hlt]
      have hx := hpos l[k] (List.getElem_mem hlt)
      simp only [List.length_append, List.length_map, List.length_singleton]; omega
    · rw [List.getElem_append_right (by simp), List.getElem_append_right (by simp)]; simp

private lemma filter_map_mod_two (xs : List ℕ) (c s t : ℕ)
    (hm : ∀ x : ℕ, (x + c) % 2 = t ↔ x % 2 = s) :
    ((xs.map (· + c)).filter fun x ↦ decide (x % 2 = t)) =
      (xs.filter fun x ↦ decide (x % 2 = s)).map (· + c) := by
  induction xs with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, List.filter_cons]
    by_cases ha : a % 2 = s
    · rw [ite_eq_left (decide_eq_true ha), ite_eq_left (decide_eq_true ((hm a).mpr ha)),
        List.map_cons, ih]
    · have hne : (a + c) % 2 ≠ t := fun h ↦ ha ((hm a).mp h)
      rw [ite_eq_right (fun h ↦ ha (of_decide_eq_true h)),
        ite_eq_right (fun h ↦ hne (of_decide_eq_true h)), ih]

private lemma map_div_two_add_two_rev (xs : List ℕ) :
    (xs.map (· + 2)).reverse.map (· / 2) = (xs.reverse.map (· / 2)).map (· + 1) := by
  rw [List.map_reverse, List.map_reverse, List.map_reverse]; congr 1
  simp only [List.map_map]; congr 1; ext x; dsimp only [Function.comp_def]; omega

private lemma map_div_two_add_one_rev_even (xs : List ℕ)
    (heven : ∀ x ∈ xs, x % 2 = 0) :
    (xs.map (· + 1)).reverse.map (· / 2) = xs.reverse.map (· / 2) := by
  rw [List.map_reverse, List.map_reverse]; congr 1
  induction xs with
  | nil => simp
  | cons a t ih =>
    have ha := heven a (by simp)
    have ht : ∀ x ∈ t, x % 2 = 0 := fun x hx ↦ heven x (by simp [hx])
    simp only [List.map_cons, ih ht]; congr 1; omega

private lemma map_div_two_add_one_rev_odd (xs : List ℕ)
    (hodd : ∀ x ∈ xs, x % 2 = 1) :
    (xs.map (· + 1)).reverse.map (· / 2) = (xs.reverse.map (· / 2)).map (· + 1) := by
  rw [List.map_reverse, List.map_reverse, List.map_reverse]; congr 1
  induction xs with
  | nil => simp
  | cons a t ih =>
    have ha := hodd a (by simp)
    have ht : ∀ x ∈ t, x % 2 = 1 := fun x hx ↦ hodd x (by simp [hx])
    simp only [List.map_cons, ih ht]; congr 1; omega

private lemma sortedGE_map_add_one {l : List ℕ} (hsort : l.SortedGE) :
    (l.map (· + 1)).SortedGE := by
  rw [List.sortedGE_iff_pairwise, List.pairwise_map]
  exact hsort.pairwise.imp fun hab ↦ Nat.add_le_add_right hab 1

private lemma sortedGE_append_replicate_zero {l : List ℕ} (hsort : l.SortedGE) (k : ℕ) :
    (l ++ List.replicate k 0).SortedGE := by
  rw [List.sortedGE_iff_pairwise, List.pairwise_append]
  refine ⟨hsort.pairwise, List.pairwise_iff_getElem.mpr fun _ _ _ _ _ ↦ by simp,
    fun a _ b hb ↦ ?_⟩
  rw [List.mem_replicate] at hb; omega

/-! ### 1. Column-peeling and zero-padding recurrences (`lem:nilp-symbol-peel`) -/

/-- Prepending `0` to `vs` prepends `0` and decrements every tail entry of `symbolRowOfVals vs`
by `1`. -/
theorem symbolRowOfVals_cons_zero (vs : List ℕ) :
    symbolRowOfVals (0 :: vs) = 0 :: (symbolRowOfVals vs).map (· - 1) := by
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    rw [symbolRowOfVals_length, List.length_cons] at hi1
    rw [symbolRowOfVals_getElem _ (by simp; omega)]
    cases i with
    | zero => simp
    | succ i =>
      simp only [List.getElem_cons_succ, List.getElem_map]
      rw [symbolRowOfVals_getElem _ (by omega)]; omega

/-- Prepending `0` to `vs.map (· + 1)` leaves `0 :: symbolRowOfVals vs` unchanged. -/
theorem symbolRowOfVals_cons_zero_map_succ (vs : List ℕ) :
    symbolRowOfVals (0 :: vs.map (· + 1)) = 0 :: symbolRowOfVals vs := by
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    rw [symbolRowOfVals_length, List.length_cons, List.length_map] at hi1
    rw [symbolRowOfVals_getElem _ (by simp; omega)]
    cases i with
    | zero => simp
    | succ i =>
      simp only [List.getElem_cons_succ, List.getElem_map]
      rw [symbolRowOfVals_getElem _ (by omega)]; omega

/-- On a strictly increasing sequence `vs`, adding `1` to each entry adds `1` to every entry of
`symbolRowOfVals vs`. -/
theorem symbolRowOfVals_map_succ {vs : List ℕ} (hstrict : vs.Pairwise (· < ·)) :
    symbolRowOfVals (vs.map (· + 1)) = (symbolRowOfVals vs).map (· + 1) := by
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    rw [symbolRowOfVals_length, List.length_map] at hi1
    rw [symbolRowOfVals_getElem _ (by simp; omega), List.getElem_map, List.getElem_map,
      symbolRowOfVals_getElem _ hi1]
    have hle := index_le_of_pairwise_lt hstrict hi1; omega

/-- Appending two zeros `[0, 0]` prepends `0` to both rows of `symbolOfList l`. -/
theorem symbolOfList_append_zero_zero (l : List ℕ) :
    symbolOfList (l ++ [0, 0]) = ⟨0 :: (symbolOfList l).top, 0 :: (symbolOfList l).bot⟩ := by
  rw [symbolOfList_def, symbolOfList_def, shiftedSeq_append_zero_zero]
  dsimp only
  rw [List.filter_append, List.filter_append,
    filter_map_mod_two _ 2 1 1 (fun _ ↦ by omega),
    filter_map_mod_two _ 2 0 0 (fun _ ↦ by omega)]
  have hf1 : ([1, 0].filter fun x ↦ decide (x % 2 = 1)) = [1] := by decide
  have hf0 : ([1, 0].filter fun x ↦ decide (x % 2 = 0)) = [0] := by decide
  rw [hf1, hf0, List.reverse_append, List.reverse_append, List.reverse_singleton,
    List.reverse_singleton, List.singleton_append, List.singleton_append,
    List.map_cons, List.map_cons, map_div_two_add_two_rev, map_div_two_add_two_rev]
  simp only [show (1 : ℕ) / 2 = 0 by decide]
  rw [symbolRowOfVals_cons_zero_map_succ, symbolRowOfVals_cons_zero_map_succ]

/-- Adding `1` to every part of a weakly decreasing list `l` swaps rows and increments the new
bottom row by `1`. -/
theorem symbolOfList_map_add_one {l : List ℕ} (hsort : l.SortedGE) :
    symbolOfList (l.map (· + 1)) =
      ⟨(symbolOfList l).bot, (symbolOfList l).top.map (· + 1)⟩ := by
  rw [symbolOfList_def, symbolOfList_def, shiftedSeq_map_add_one]
  dsimp only
  rw [filter_map_mod_two _ 1 0 1 (fun _ ↦ by omega),
    filter_map_mod_two _ 1 1 0 (fun _ ↦ by omega),
    map_div_two_add_one_rev_even _ (fun x hx ↦ of_decide_eq_true (List.mem_filter.mp hx).2),
    map_div_two_add_one_rev_odd _ (fun x hx ↦ of_decide_eq_true (List.mem_filter.mp hx).2),
    symbolRowOfVals_map_succ (shiftedSeq_strictMono_filter_div_two hsort 1)]

/-- Appending a single trailing `0` swaps rows and prepends `0` to the new bottom row. -/
theorem symbolOfList_append_zero (l : List ℕ) :
    symbolOfList (l ++ [0]) = ⟨(symbolOfList l).bot, 0 :: (symbolOfList l).top⟩ := by
  rw [symbolOfList_def, symbolOfList_def, shiftedSeq_append_zero]
  dsimp only
  rw [List.filter_append, List.filter_append,
    filter_map_mod_two _ 1 0 1 (fun _ ↦ by omega),
    filter_map_mod_two _ 1 1 0 (fun _ ↦ by omega)]
  have hf1 : ([0].filter fun x ↦ decide (x % 2 = 1)) = [] := by decide
  have hf0 : ([0].filter fun x ↦ decide (x % 2 = 0)) = [0] := by decide
  rw [hf1, hf0, List.append_nil, List.reverse_append, List.reverse_singleton,
    List.singleton_append, List.map_cons,
    map_div_two_add_one_rev_even _ (fun x hx ↦ of_decide_eq_true (List.mem_filter.mp hx).2),
    map_div_two_add_one_rev_odd _ (fun x hx ↦ of_decide_eq_true (List.mem_filter.mp hx).2)]
  simp only [Nat.zero_div]
  rw [symbolRowOfVals_cons_zero_map_succ]

/-- Adding `2` to every part of a weakly decreasing list `l` increments both rows of
`symbolOfList l` by `1`. -/
theorem symbolOfList_map_add_two {l : List ℕ} (hsort : l.SortedGE) :
    symbolOfList (l.map (· + 2)) =
      ⟨(symbolOfList l).top.map (· + 1), (symbolOfList l).bot.map (· + 1)⟩ := by
  have hmap : l.map (· + 2) = (l.map (· + 1)).map (· + 1) := by simp only [List.map_map]; rfl
  rw [hmap, symbolOfList_map_add_one (sortedGE_map_add_one hsort),
    symbolOfList_map_add_one hsort]

/-- Peeling `1` from every positive part of `l` and appending `[0]` leaves the top row unchanged
and prepends `0` to `(symbolOfList l).bot.map (· - 1)`. -/
theorem symbolOfList_map_sub_one_append_zero {l : List ℕ} (hpos : ∀ x ∈ l, 0 < x) :
    symbolOfList (l.map (· - 1) ++ [0]) =
      ⟨(symbolOfList l).top, 0 :: (symbolOfList l).bot.map (· - 1)⟩ := by
  rw [symbolOfList_def, symbolOfList_def, shiftedSeq_map_sub_one_append_zero hpos]
  dsimp only
  rw [List.filter_append, List.filter_append]
  have hf1 : ([0].filter fun x ↦ decide (x % 2 = 1)) = [] := by decide
  have hf0 : ([0].filter fun x ↦ decide (x % 2 = 0)) = [0] := by decide
  rw [hf1, hf0, List.append_nil, List.reverse_append, List.reverse_singleton,
    List.singleton_append, List.map_cons]
  simp only [Nat.zero_div]
  rw [symbolRowOfVals_cons_zero]

/-- For a weakly decreasing list `l` of positive parts, every entry of `(symbolOfList l).bot` is
at least `1`. -/
theorem symbolOfList_bot_ge_one_of_pos {l : List ℕ} (hsort : l.SortedGE)
    (hpos : ∀ x ∈ l, 0 < x) :
    ∀ b ∈ (symbolOfList l).bot, 1 ≤ b := by
  intro b hb
  rw [symbolOfList_def] at hb; dsimp only at hb
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
  rw [symbolRowOfVals_length] at hi; rw [symbolRowOfVals_getElem _ hi]
  have hstrict := shiftedSeq_strictMono_filter_div_two hsort 0
  have hlen : 0 < (((shiftedSeq l).filter fun x ↦ decide (x % 2 = 0)).reverse).length := by
    rw [List.length_map] at hi; omega
  have h0pos : 0 < ((((shiftedSeq l).filter fun x ↦ decide (x % 2 = 0)).reverse).map
      (· / 2))[0]'(by simpa using hlen) := by
    rw [List.getElem_map]
    have hmem := List.mem_filter.mp (List.mem_reverse.mp (List.getElem_mem hlen))
    have hx_even := of_decide_eq_true hmem.2
    obtain ⟨k, hk, hxk⟩ := List.getElem_of_mem hmem.1
    have hk' : k < l.length := by simpa [shiftedSeq_length] using hk
    rw [shiftedSeq_getElem l hk'] at hxk
    have hlk := hpos l[k] (List.getElem_mem hk'); omega
  have hlt : ∀ j, (hj : j < ((((shiftedSeq l).filter fun x ↦ decide (x % 2 = 0)).reverse).map
      (· / 2)).length) →
      j + 1 ≤ ((((shiftedSeq l).filter fun x ↦ decide (x % 2 = 0)).reverse).map
      (· / 2))[j]'hj := by
    intro j hj
    induction j with
    | zero => exact h0pos
    | succ j ih =>
      have h1 := ih (by omega)
      have h2 := (List.pairwise_iff_getElem.mp hstrict) j (j + 1) (by omega) hj (by omega)
      omega
  have hbi := hlt i hi; omega

/-- Adding `1` to every part of `l` and appending `[0]` increments `(symbolOfList l).top` by `1`
and prepends `0` to `(symbolOfList l).bot`. -/
theorem symbolOfList_map_add_one_append_zero {l : List ℕ} (hsort : l.SortedGE) :
    symbolOfList (l.map (· + 1) ++ [0]) =
      ⟨(symbolOfList l).top.map (· + 1), 0 :: (symbolOfList l).bot⟩ := by
  rw [symbolOfList_append_zero, symbolOfList_map_add_one hsort]

/-- Appending `2 * r` zeros prepends `r` zeros to both rows of `symbolOfList l`. -/
theorem symbolOfList_append_replicate_two_mul (l : List ℕ) (r : ℕ) :
    symbolOfList (l ++ List.replicate (2 * r) 0) =
      ⟨List.replicate r 0 ++ (symbolOfList l).top,
        List.replicate r 0 ++ (symbolOfList l).bot⟩ := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hrep : List.replicate (2 * (r + 1)) 0 = List.replicate (2 * r) 0 ++ [0, 0] := by
      rw [show 2 * (r + 1) = 2 * r + 2 by omega, List.replicate_add]; rfl
    rw [hrep, ← List.append_assoc, symbolOfList_append_zero_zero, ih]
    simp [List.replicate_succ]

/-- Adding `1` to every part of `l` and appending `2 * r` zeros swaps rows, increments the new
bottom row by `1`, and prepends `r` zeros to both rows. -/
theorem symbolOfList_map_add_one_append_replicate_two_mul {l : List ℕ} (hsort : l.SortedGE)
    (r : ℕ) :
    symbolOfList (l.map (· + 1) ++ List.replicate (2 * r) 0) =
      ⟨List.replicate r 0 ++ (symbolOfList l).bot,
        List.replicate r 0 ++ (symbolOfList l).top.map (· + 1)⟩ := by
  rw [symbolOfList_append_replicate_two_mul, symbolOfList_map_add_one hsort]

/-- Appending `2 * r + 1` zeros to `l` and then adding `1` to every entry prepends `r + 1` zeros
to the top row and prepends `r` ones to `(symbolOfList l).bot.map (· + 1)`. -/
theorem symbolOfList_append_replicate_two_mul_add_one_map_add_one {l : List ℕ}
    (hsort : l.SortedGE) (r : ℕ) :
    symbolOfList ((l ++ List.replicate (2 * r + 1) 0).map (· + 1)) =
      ⟨List.replicate (r + 1) 0 ++ (symbolOfList l).top,
        List.replicate r 1 ++ (symbolOfList l).bot.map (· + 1)⟩ := by
  have hrep : List.replicate (2 * r + 1) 0 = List.replicate (2 * r) 0 ++ [0] := by
    rw [List.replicate_add]; rfl
  rw [symbolOfList_map_add_one (sortedGE_append_replicate_zero hsort (2 * r + 1)),
    hrep, ← List.append_assoc, symbolOfList_append_zero, symbolOfList_append_replicate_two_mul]
  simp only [List.map_append, List.map_replicate, Nat.zero_add, List.replicate_succ]
  rw [List.cons_append]

/-! ### 2. Prefix odd/even count invariant (`prop:nilp-symbol-structure-and-shape`) -/

private lemma filter_mod_two_length_add (xs : List ℕ) :
    (xs.filter fun x ↦ decide (x % 2 = 1)).length +
      (xs.filter fun x ↦ decide (x % 2 = 0)).length = xs.length := by
  induction xs with
  | nil => simp
  | cons a t ih =>
    simp only [List.filter_cons, List.length_cons]
    rcases Nat.mod_two_eq_zero_or_one a with hm | hm <;> simp [hm] <;> omega

private lemma filter_ge_length_iff {l : List ℕ} (hsort : l.SortedGE) (m : ℕ) {i : ℕ}
    (hi : i < l.length) :
    m ≤ l[i] ↔ i < (l.filter fun x ↦ decide (m ≤ x)).length := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a t ih =>
    have htsort : t.SortedGE := hsort.pairwise.tail.sortedGE
    rw [List.filter_cons]
    by_cases ha : m ≤ a
    · rw [ite_eq_left (decide_eq_true ha), List.length_cons]
      cases i with
      | zero => simp [ha]
      | succ i =>
        simp only [List.getElem_cons_succ]; rw [Nat.succ_lt_succ_iff]
        exact ih htsort (by simpa using hi)
    · have hnil : t.filter (fun x ↦ decide (m ≤ x)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro x hx; have hxa := (List.pairwise_cons.mp hsort.pairwise).1 x hx
        simp only [decide_eq_true_eq]; omega
      rw [ite_eq_right (by simp [ha]), hnil, List.length_nil]
      cases i with
      | zero => simp [ha]
      | succ i =>
        have hle := (List.pairwise_cons.mp hsort.pairwise).1 _
          (List.getElem_mem (by simpa using hi))
        simp only [List.getElem_cons_succ]; omega

private lemma sort_parts_getElem_eq_of_partTailCount {N : ℕ} (μ : N.Partition) {k j : ℕ}
    (h1 : μ.partTailCount (k + 1) ≤ j) (h2 : j < μ.partTailCount k) :
    (μ.parts.sort (· ≥ ·))[j]'(by
      rw [← partTailCount_one]
      rcases eq_or_ne k 0 with rfl | hk
      · rw [partTailCount_zero] at h2; rw [partTailCount_one, Multiset.length_sort]; exact h2
      · exact lt_of_lt_of_le h2 (μ.partTailCount_anti (by omega))) = k := by
  have hjlen : j < (μ.parts.sort (· ≥ ·)).length := by
    rw [← partTailCount_one]
    rcases eq_or_ne k 0 with rfl | hk
    · rw [partTailCount_zero] at h2; rw [partTailCount_one, Multiset.length_sort]; exact h2
    · exact lt_of_lt_of_le h2 (μ.partTailCount_anti (by omega))
  have hsort : (μ.parts.sort (· ≥ ·)).SortedGE :=
    (Multiset.pairwise_sort μ.parts (· ≥ ·)).sortedGE
  rw [partTailCount_eq_count_ge_list] at h1 h2
  have hge := (filter_ge_length_iff hsort k hjlen).mpr h2
  have hlt : ¬ (k + 1 ≤ (μ.parts.sort (· ≥ ·))[j]'hjlen) :=
    fun h ↦ absurd ((filter_ge_length_iff hsort (k + 1) hjlen).mp h) (by omega)
  omega

private lemma odd_filter_range'_map_two_mul (P k a q : ℕ) (hle : a + 2 * q ≤ P) :
    (((List.range' a (2 * q)).map fun j ↦ P - 1 - j + k).filter
      fun x ↦ decide (x % 2 = 1)).length = q := by
  induction q generalizing a with
  | zero => simp
  | succ q ih =>
    have hsplit : List.range' a (2 * (q + 1)) = a :: (a + 1) :: List.range' (a + 2) (2 * q) := by
      rw [show 2 * (q + 1) = (2 * q + 1) + 1 by omega, List.range'_succ, List.range'_succ]
    rw [hsplit, List.map_cons, List.map_cons, List.filter_cons, List.filter_cons]
    have hih := ih (a + 2) (by omega)
    rcases Nat.mod_two_eq_zero_or_one (P - 1 - a + k) with h0 | h1
    · have h1' : (P - 1 - (a + 1) + k) % 2 = 1 := by omega
      simp [h0, h1', hih]
    · have h0' : (P - 1 - (a + 1) + k) % 2 = 0 := by omega
      simp [h1, h0', hih]

private lemma odd_filter_range'_map_same_parity (P k a c : ℕ) (hle : a + c ≤ P)
    (hpar : k % 2 = P % 2) :
    (((List.range' a c).map fun j ↦ P - 1 - j + k).filter
      fun x ↦ decide (x % 2 = 1)).length =
        if a % 2 = 0 then (c + 1) / 2 else c / 2 := by
  induction c generalizing a with
  | zero => simp
  | succ c ih =>
    rw [List.range'_succ, List.map_cons, List.filter_cons]
    have hih := ih (a + 1) (by omega)
    rcases Nat.mod_two_eq_zero_or_one a with ha | ha
    · have hm1 : (P - 1 - a + k) % 2 = 1 := by omega
      have ha1 : (a + 1) % 2 = 1 := by omega
      rw [ite_eq_left (by simp [hm1]), List.length_cons, hih, ite_eq_right (by omega),
        ite_eq_left ha]
      omega
    · have hm0 : (P - 1 - a + k) % 2 = 0 := by omega
      have ha1 : (a + 1) % 2 = 0 := by omega
      rw [ite_eq_right (by simp [hm0]), hih, ite_eq_left ha1, ite_eq_right (by omega)]

private lemma shiftedSeq_take_add_range' {N : ℕ} (μ : N.Partition) {pad : List ℕ}
    (hpad_len : (μ.parts.sort (· ≥ ·)).length ≤ pad.length)
    (hpad_take : ∀ j, (hj : j < (μ.parts.sort (· ≥ ·)).length) →
      pad[j]'(lt_of_lt_of_le hj hpad_len) = (μ.parts.sort (· ≥ ·))[j]'hj)
    {k : ℕ} (hk : 1 ≤ k) :
    (shiftedSeq pad).take (μ.partTailCount k) =
      (shiftedSeq pad).take (μ.partTailCount (k + 1)) ++
        ((List.range' (μ.partTailCount (k + 1)) (μ.parts.count k)).map
          fun j ↦ pad.length - 1 - j + k) := by
  have hsub := partTailCount_sub_succ μ k
  have hle := partTailCount_succ_le μ k
  have hL_le : μ.partTailCount k ≤ (μ.parts.sort (· ≥ ·)).length := by
    rw [← partTailCount_one]; exact μ.partTailCount_anti hk
  have hLp_le : μ.partTailCount (k + 1) ≤ (μ.parts.sort (· ≥ ·)).length := le_trans hle hL_le
  apply List.ext_getElem
  · simp only [List.length_take, shiftedSeq_length, List.length_append, List.length_map,
      List.length_range']; omega
  · intro j hj1 hj2
    rw [List.length_take, shiftedSeq_length] at hj1
    have hjL : j < μ.partTailCount k := lt_of_lt_of_le hj1 (min_le_left _ _)
    rw [List.getElem_take, shiftedSeq_getElem pad (lt_of_lt_of_le hjL (le_trans hL_le hpad_len))]
    by_cases hj' : j < μ.partTailCount (k + 1)
    · rw [List.getElem_append_left (by simp [shiftedSeq_length]; omega), List.getElem_take,
        shiftedSeq_getElem pad (lt_of_lt_of_le hj' (le_trans hLp_le hpad_len))]
    · have hj_ge : μ.partTailCount (k + 1) ≤ j := not_lt.mp hj'
      rw [List.getElem_append_right (by simp [shiftedSeq_length]; omega), List.getElem_map,
        List.getElem_range']
      have hj_sort : j < (μ.parts.sort (· ≥ ·)).length := lt_of_lt_of_le hjL hL_le
      rw [hpad_take j hj_sort, sort_parts_getElem_eq_of_partTailCount μ hj_ge hjL]
      have hlen_take : ((shiftedSeq pad).take (μ.partTailCount (k + 1))).length =
          μ.partTailCount (k + 1) := by
        rw [List.length_take, shiftedSeq_length]; exact min_eq_left (le_trans hLp_le hpad_len)
      rw [hlen_take, show μ.partTailCount (k + 1) + 1 * (j - μ.partTailCount (k + 1)) = j by
        omega]

private lemma shiftedSeq_take_partTailCount_counts_aux {N : ℕ} (μ : N.Partition) {pad : List ℕ}
    (hpad_len : (μ.parts.sort (· ≥ ·)).length ≤ pad.length)
    (hpad_take : ∀ j, (hj : j < (μ.parts.sort (· ≥ ·)).length) →
      pad[j]'(lt_of_lt_of_le hj hpad_len) = (μ.parts.sort (· ≥ ·))[j]'hj)
    (hpar : ∀ k : ℕ, 1 ≤ k → Even (μ.parts.count k) ∨ k % 2 = pad.length % 2)
    (k : ℕ) :
    (((shiftedSeq pad).take (μ.partTailCount k)).filter fun x ↦ decide (x % 2 = 1)).length =
        (μ.partTailCount k + 1) / 2 ∧
      (((shiftedSeq pad).take (μ.partTailCount k)).filter fun x ↦ decide (x % 2 = 0)).length =
        μ.partTailCount k / 2 := by
  have hsum : ∀ m : ℕ,
      (((shiftedSeq pad).take (μ.partTailCount m)).filter fun x ↦ decide (x % 2 = 1)).length +
        (((shiftedSeq pad).take (μ.partTailCount m)).filter fun x ↦ decide (x % 2 = 0)).length =
          μ.partTailCount m := by
    intro m; rw [filter_mod_two_length_add, List.length_take, shiftedSeq_length]
    have hm_le : μ.partTailCount m ≤ pad.length := by
      rcases eq_or_ne m 0 with rfl | hm0
      · rw [partTailCount_zero, ← Multiset.length_sort (r := (· ≥ ·)) (s := μ.parts)]
        exact hpad_len
      · rw [← partTailCount_one] at hpad_len
        exact le_trans (μ.partTailCount_anti (by omega)) hpad_len
    exact min_eq_left hm_le
  suffices hodd : ∀ m : ℕ, 1 ≤ m →
      (((shiftedSeq pad).take (μ.partTailCount m)).filter fun x ↦ decide (x % 2 = 1)).length =
        (μ.partTailCount m + 1) / 2 by
    rcases eq_or_ne k 0 with rfl | hk0
    · have h01 : μ.partTailCount 0 = μ.partTailCount 1 := by
        rw [partTailCount_zero, partTailCount_one, Multiset.length_sort]
      have h1 := hodd 1 le_rfl; rw [← h01] at h1; have hs := hsum 0; omega
    · have h1 := hodd k (by omega); have hs := hsum k; omega
  intro m hm
  set head := (μ.parts.sort (· ≥ ·)).getD 0 0
  have hdesc : ∀ d m' : ℕ, 1 ≤ m' → head + 1 - m' = d →
      (((shiftedSeq pad).take (μ.partTailCount m')).filter fun x ↦ decide (x % 2 = 1)).length =
        (μ.partTailCount m' + 1) / 2 := by
    intro d
    induction d with
    | zero =>
      intro m' hm' hd
      by_cases hgt : head < m'
      · rw [partTailCount_eq_zero_of_gt_head μ hgt]; simp
      · have heq : m' = head + 1 := by omega
        rw [heq, partTailCount_eq_zero_of_gt_head μ (by omega)]; simp
    | succ d ih =>
      intro m' hm' hd
      by_cases hgt : head < m'
      · rw [partTailCount_eq_zero_of_gt_head μ hgt]; simp
      · have ih' := ih (m' + 1) (by omega) (by omega)
        rw [shiftedSeq_take_add_range' μ hpad_len hpad_take hm', List.filter_append,
          List.length_append, ih']
        have hsub := partTailCount_sub_succ μ m'
        have hle := partTailCount_succ_le μ m'
        have hL_le : μ.partTailCount m' ≤ pad.length := by
          rw [← partTailCount_one] at hpad_len; exact le_trans (μ.partTailCount_anti hm') hpad_len
        have hrange_le : μ.partTailCount (m' + 1) + μ.parts.count m' ≤ pad.length := by omega
        rcases hpar m' hm' with heven | heqpar
        · obtain ⟨q, hq⟩ := heven; have hq' : μ.parts.count m' = 2 * q := by omega
          rw [hq', odd_filter_range'_map_two_mul pad.length m' _ q (by omega)]; omega
        · rcases Nat.lt_or_ge 0 (μ.parts.count m') with hcpos | hc0
          · rw [odd_filter_range'_map_same_parity pad.length m' _ _ hrange_le heqpar]
            split_ifs <;> omega
          · have hc0' : μ.parts.count m' = 0 := by omega
            simp only [hc0', List.range'_zero, List.map_nil, List.filter_nil, List.length_nil]
            omega
  by_cases hgt : head < m
  · rw [partTailCount_eq_zero_of_gt_head μ hgt]; simp
  · exact hdesc (head + 1 - m) m hm rfl

/-- Prefix odd/even count invariant for orthogonal partitions (`IsEvenPartEvenMult`): for any
odd-length padding `pad` equal to `μ.parts.sort (· ≥ ·)` or `μ.parts.sort (· ≥ ·) ++ [0]`, the
first `μ.partTailCount k` entries of `shiftedSeq pad` contain `(μ.partTailCount k + 1) / 2` odd
numbers and `μ.partTailCount k / 2` even numbers. -/
theorem shiftedSeq_take_partTailCount_counts_isEvenPartEvenMult {N : ℕ} {μ : N.Partition}
    (hμ : μ.IsEvenPartEvenMult) {pad : List ℕ}
    (hpad : pad = μ.parts.sort (· ≥ ·) ∨ pad = μ.parts.sort (· ≥ ·) ++ [0])
    (hodd : pad.length % 2 = 1) (k : ℕ) :
    (((shiftedSeq pad).take (μ.partTailCount k)).filter fun x ↦ decide (x % 2 = 1)).length =
        (μ.partTailCount k + 1) / 2 ∧
      (((shiftedSeq pad).take (μ.partTailCount k)).filter fun x ↦ decide (x % 2 = 0)).length =
        μ.partTailCount k / 2 := by
  have hpad_len : (μ.parts.sort (· ≥ ·)).length ≤ pad.length := by
    rcases hpad with rfl | rfl <;> simp
  have hpad_take : ∀ j, (hj : j < (μ.parts.sort (· ≥ ·)).length) →
      pad[j]'(lt_of_lt_of_le hj hpad_len) = (μ.parts.sort (· ≥ ·))[j]'hj := by
    intro j hj
    rcases hpad with rfl | rfl
    · rfl
    · exact List.getElem_append_left hj
  refine shiftedSeq_take_partTailCount_counts_aux μ hpad_len hpad_take ?_ k
  intro m _; rcases Nat.even_or_odd m with hm | hm
  · left; exact hμ m hm
  · right; rw [hodd, Nat.odd_iff.mp hm]

/-- Prefix odd/even count invariant for symplectic partitions (`IsOddPartEvenMult`): taking the
first `μ.partTailCount k` entries of `shiftedSeq (padEvenLength (μ.parts.sort (· ≥ ·)))` yields
`(μ.partTailCount k + 1) / 2` odd numbers and `μ.partTailCount k / 2` even numbers. -/
theorem shiftedSeq_take_partTailCount_counts_isOddPartEvenMult {N : ℕ} {μ : N.Partition}
    (hμ : μ.IsOddPartEvenMult) (k : ℕ) :
    (((shiftedSeq (padEvenLength (μ.parts.sort (· ≥ ·)))).take (μ.partTailCount k)).filter
        fun x ↦ decide (x % 2 = 1)).length = (μ.partTailCount k + 1) / 2 ∧
      (((shiftedSeq (padEvenLength (μ.parts.sort (· ≥ ·)))).take (μ.partTailCount k)).filter
        fun x ↦ decide (x % 2 = 0)).length = μ.partTailCount k / 2 := by
  set l := μ.parts.sort (· ≥ ·)
  set pad := padEvenLength l
  have hpad_len : l.length ≤ pad.length := by
    rw [show pad = padEvenLength l from rfl, padEvenLength_def]; split_ifs <;> simp
  have hpad_take : ∀ j, (hj : j < l.length) →
      pad[j]'(lt_of_lt_of_le hj hpad_len) = l[j]'hj := by
    intro j hj; simp only [pad, padEvenLength_def]
    split_ifs
    · exact List.getElem_append_left hj
    · rfl
  refine shiftedSeq_take_partTailCount_counts_aux μ hpad_len hpad_take ?_ k
  intro m _; rcases Nat.even_or_odd m with hm | hm
  · right; rw [padEvenLength_length_even, Nat.even_iff.mp hm]
  · left; exact hμ m hm

/-! ### 3. Compact symbol shape (`prop:nilp-symbol-structure-and-shape`) -/

private lemma symbolOfList_append_zero_lengths_of_take (l : List ℕ)
    (hcnt : (((shiftedSeq (l ++ [0])).take l.length).filter fun x ↦ decide (x % 2 = 1)).length =
        (l.length + 1) / 2 ∧
      (((shiftedSeq (l ++ [0])).take l.length).filter fun x ↦ decide (x % 2 = 0)).length =
        l.length / 2) :
    (symbolOfList (l ++ [0])).top.length = (l.length + 1) / 2 ∧
      (symbolOfList (l ++ [0])).bot.length = l.length / 2 + 1 := by
  rw [symbolOfList_top_length, symbolOfList_bot_length, shiftedSeq_append_zero_eq_take l,
    List.filter_append, List.filter_append]
  have hf1 : ([0].filter fun x ↦ decide (x % 2 = 1)) = [] := by decide
  have hf0 : ([0].filter fun x ↦ decide (x % 2 = 0)) = [0] := by decide
  rw [hf1, hf0, List.append_nil, List.length_append, List.length_singleton, hcnt.1, hcnt.2]
  exact ⟨rfl, rfl⟩

/-- In type $B_n$, the classical symbol of `ν : (2 * n + 1).Partition` with `ν ∈ P_1(2n + 1)`
has top length `(ν.partTailCount 1 + 1) / 2` and bottom length `(ν.partTailCount 1 - 1) / 2`. -/
theorem classicalSymbolB_length {n : ℕ} {ν : (2 * n + 1).Partition}
    (hν : ν.IsEvenPartEvenMult) :
    ν.classicalSymbolB.top.length = (ν.partTailCount 1 + 1) / 2 ∧
      ν.classicalSymbolB.bot.length = (ν.partTailCount 1 - 1) / 2 := by
  have hodd : (ν.parts.sort (· ≥ ·)).length % 2 = 1 :=
    length_sort_parts_odd_of_isEvenPartEvenMult ν hν
  have hcnt := shiftedSeq_take_partTailCount_counts_isEvenPartEvenMult hν (Or.inl rfl) hodd 1
  have hlen : (shiftedSeq (ν.parts.sort (· ≥ ·))).length = ν.partTailCount 1 := by
    rw [shiftedSeq_length, partTailCount_one]
  rw [← hlen, List.take_length] at hcnt
  rw [classicalSymbolB_def, symbolOfList_top_length, symbolOfList_bot_length, hcnt.1, hcnt.2]
  obtain ⟨m, hm⟩ := odd_partTailCount_one_of_isEvenPartEvenMult hν; omega

/-- Parity-power expression `(r + (1 - (-1)^r) / 2) / 2` for the type-$B_n$ symbol row
lengths. -/
theorem classicalSymbolB_length_parity {n : ℕ} {ν : (2 * n + 1).Partition}
    (hν : ν.IsEvenPartEvenMult) :
    ν.classicalSymbolB.top.length =
        (ν.partTailCount 1 + (1 - (-1 : ℤ) ^ ν.partTailCount 1).toNat / 2) / 2 ∧
      ν.classicalSymbolB.bot.length =
        (ν.partTailCount 1 + (1 - (-1 : ℤ) ^ ν.partTailCount 1).toNat / 2) / 2 - 1 := by
  have hlen := classicalSymbolB_length hν
  have hodd := odd_partTailCount_one_of_isEvenPartEvenMult hν
  rw [hodd.neg_one_pow, show (1 - (-1 : ℤ)).toNat / 2 = 1 by decide]; omega

/-- In type $C_n$, the classical symbol of `μ : (2 * n).Partition` with `μ ∈ P_{-1}(2n)` has
equal top and bottom lengths `(μ.partTailCount 1 + μ.partTailCount 1 % 2) / 2`. -/
theorem classicalSymbolC_length {n : ℕ} {μ : (2 * n).Partition}
    (hμ : μ.IsOddPartEvenMult) :
    μ.classicalSymbolC.top.length = (μ.partTailCount 1 + μ.partTailCount 1 % 2) / 2 ∧
      μ.classicalSymbolC.bot.length = μ.classicalSymbolC.top.length := by
  set l := μ.parts.sort (· ≥ ·)
  have hcnt := shiftedSeq_take_partTailCount_counts_isOddPartEvenMult hμ 1
  have hL : μ.partTailCount 1 = l.length := partTailCount_one μ
  rw [classicalSymbolC_def]
  rcases Nat.mod_two_eq_zero_or_one l.length with heven | hodd
  · have hpad : padEvenLength l = l := by simp [padEvenLength_def, heven]
    rw [hpad, symbolOfList_top_length, symbolOfList_bot_length]
    rw [hpad, hL, ← shiftedSeq_length l, List.take_length, shiftedSeq_length] at hcnt
    rw [hcnt.1, hcnt.2, hL, heven]; omega
  · have hpad : padEvenLength l = l ++ [0] := by simp [padEvenLength_def, hodd]
    rw [hpad] at hcnt ⊢; rw [hL] at hcnt ⊢
    have hlens := symbolOfList_append_zero_lengths_of_take l hcnt
    rw [hlens.1, hlens.2, hodd]; omega

/-- In type $D_n$, the classical symbol of `μ : (2 * n).Partition` with `μ ∈ P_1(2n)` has
top length `μ.partTailCount 1 / 2` and bottom length `μ.partTailCount 1 / 2 + 1`. -/
theorem classicalSymbolD_length {n : ℕ} {μ : (2 * n).Partition}
    (hμ : μ.IsEvenPartEvenMult) :
    μ.classicalSymbolD.top.length = μ.partTailCount 1 / 2 ∧
      μ.classicalSymbolD.bot.length = μ.partTailCount 1 / 2 + 1 := by
  set l := μ.parts.sort (· ≥ ·)
  have heven : l.length % 2 = 0 := length_sort_parts_even_of_isEvenPartEvenMult μ hμ
  have hodd : (l ++ [0]).length % 2 = 1 := by
    simp only [List.length_append, List.length_singleton]; omega
  have hcnt := shiftedSeq_take_partTailCount_counts_isEvenPartEvenMult hμ (Or.inr rfl) hodd 1
  have hL : μ.partTailCount 1 = l.length := partTailCount_one μ
  rw [hL] at hcnt
  have hlens := symbolOfList_append_zero_lengths_of_take l hcnt
  rw [classicalSymbolD_def, hlens.1, hlens.2, hL]; omega

/-! ### 4. Column-by-column Table formula (`thm:nilp-symbol-table`) -/

/-- The `i`-th column contribution $T_i(\lambda)$ of target shape `(tl, bl)` and type offset
`t ∈ {-1, 0, 1}` (`-1` for type $B_n$, `0` for type $C_n$, `1` for type $D_n$) when column `i`
has transposed row length `L = L_\lambda(i)`. -/
def tableColTerm (tl bl L i : ℕ) (t : ℤ) : ClassicalSymbol :=
  if ((i : ℤ) + t + 1) % 2 = 0 then
    if L % 2 = 1 then ⟨rightBlock tl 1 ((L + 1) / 2) 0, List.replicate bl 0⟩
    else ⟨List.replicate tl 0, rightBlock bl 1 (L / 2) 0⟩
  else
    if L % 2 = 1 then ⟨List.replicate tl 0, rightBlock bl 1 ((L - 1) / 2) 0⟩
    else ⟨rightBlock tl 1 (L / 2) 0, List.replicate bl 0⟩

theorem tableColTerm_def (tl bl L i : ℕ) (t : ℤ) :
    tableColTerm tl bl L i t =
      if ((i : ℤ) + t + 1) % 2 = 0 then
        if L % 2 = 1 then ⟨rightBlock tl 1 ((L + 1) / 2) 0, List.replicate bl 0⟩
        else ⟨List.replicate tl 0, rightBlock bl 1 (L / 2) 0⟩
      else
        if L % 2 = 1 then ⟨List.replicate tl 0, rightBlock bl 1 ((L - 1) / 2) 0⟩
        else ⟨rightBlock tl 1 (L / 2) 0, List.replicate bl 0⟩ :=
  rfl

@[simp, grind =]
theorem tableColTerm_top_length (tl bl L i : ℕ) (t : ℤ) (hL : (L + 1) / 2 ≤ tl) :
    (tableColTerm tl bl L i t).top.length = tl := by
  rw [tableColTerm_def]
  split_ifs with hp hl1 hl2
  · exact rightBlock_length (by omega)
  · exact List.length_replicate
  · exact List.length_replicate
  · exact rightBlock_length (by omega)

@[simp, grind =]
theorem tableColTerm_bot_length (tl bl L i : ℕ) (t : ℤ) (hL : L / 2 ≤ bl) :
    (tableColTerm tl bl L i t).bot.length = bl := by
  rw [tableColTerm_def]
  split_ifs with hp hl1 hl2
  · exact List.length_replicate
  · exact rightBlock_length (by omega)
  · exact rightBlock_length (by omega)
  · exact List.length_replicate

/-- The column-by-column table sum $\bigoplus_{i=1}^m T_i(\lambda)$ of shape `(tl, bl)` and
type offset `t`. -/
def tableSymbol (tl bl : ℕ) (t : ℤ) (tailCount : ℕ → ℕ) (m : ℕ) : ClassicalSymbol :=
  ClassicalSymbol.sumList tl bl
    ((List.range' 1 m).map fun i ↦ tableColTerm tl bl (tailCount i) i t)

theorem tableSymbol_def (tl bl : ℕ) (t : ℤ) (tailCount : ℕ → ℕ) (m : ℕ) :
    tableSymbol tl bl t tailCount m =
      ClassicalSymbol.sumList tl bl
        ((List.range' 1 m).map fun i ↦ tableColTerm tl bl (tailCount i) i t) :=
  rfl

@[simp, grind =]
theorem tableSymbol_zero (tl bl : ℕ) (t : ℤ) (tailCount : ℕ → ℕ) :
    tableSymbol tl bl t tailCount 0 = ClassicalSymbol.zeroShape tl bl := by
  simp [tableSymbol_def]

@[simp, grind =]
theorem tableSymbol_top_length (tl bl : ℕ) (t : ℤ) (tailCount : ℕ → ℕ) (m : ℕ)
    (hm : ∀ i ∈ List.range' 1 m, (tailCount i + 1) / 2 ≤ tl) :
    (tableSymbol tl bl t tailCount m).top.length = tl := by
  rw [tableSymbol_def]
  refine ClassicalSymbol.sumList_top_length tl bl _ fun x hx ↦ ?_
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
  exact tableColTerm_top_length tl bl (tailCount i) i t (hm i hi)

@[simp, grind =]
theorem tableSymbol_bot_length (tl bl : ℕ) (t : ℤ) (tailCount : ℕ → ℕ) (m : ℕ)
    (hm : ∀ i ∈ List.range' 1 m, tailCount i / 2 ≤ bl) :
    (tableSymbol tl bl t tailCount m).bot.length = bl := by
  rw [tableSymbol_def]
  refine ClassicalSymbol.sumList_bot_length tl bl _ fun x hx ↦ ?_
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
  exact tableColTerm_bot_length tl bl (tailCount i) i t (hm i hi)

/-! #### Internal column-peeling proof of the Table formula -/

private lemma eq_of_length_and_reverse_getD_lt {a b : List ℕ} (hlen : a.length = b.length)
    (hget : ∀ k < a.length, a.reverse.getD k 0 = b.reverse.getD k 0) : a = b := by
  rw [← List.reverse_inj]
  apply List.ext_getElem
  · simp [hlen]
  · intro k hk1 hk2
    have h := hget k (by simpa using hk1)
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk1,
      List.getElem?_eq_getElem hk2, Option.getD_some] at h
    exact h

private lemma reverse_getD_append_replicate_zero (xs : List ℕ) (r k : ℕ) :
    (List.replicate r 0 ++ xs).reverse.getD k 0 = xs.reverse.getD k 0 := by
  rw [List.reverse_append, List.reverse_replicate]
  by_cases hk : k < xs.reverse.length
  · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hk, List.getElem?_eq_getElem hk,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
  · have hge : xs.reverse.length ≤ k := not_lt.mp hk
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right hge,
      List.getD_eq_getElem?_getD, List.getElem?_eq_none hge, Option.getD_none]
    by_cases hk2 : k - xs.reverse.length < r
    · have hk2' : k - xs.reverse.length < (List.replicate r 0).length := by simpa using hk2
      rw [List.getElem?_eq_getElem hk2', List.getElem_replicate, Option.getD_some]
    · rw [List.getElem?_eq_none (by simp only [List.length_replicate]; exact not_lt.mp hk2),
        Option.getD_none]

private lemma reverse_getD_cons_zero (xs : List ℕ) (k : ℕ) :
    (0 :: xs).reverse.getD k 0 = xs.reverse.getD k 0 := by
  simpa using reverse_getD_append_replicate_zero xs 1 k

private lemma reverse_getD_replicate_one_map_succ (xs : List ℕ) (r k : ℕ)
    (hk : k < r + xs.length) :
    (List.replicate r 1 ++ xs.map (· + 1)).reverse.getD k 0 = 1 + xs.reverse.getD k 0 := by
  rw [List.reverse_append, List.reverse_replicate, ← List.map_reverse]
  have hk_len : k < (xs.reverse.map (· + 1) ++ List.replicate r 1).length := by
    simp only [List.length_append, List.length_map, List.length_reverse, List.length_replicate]
    omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk_len, Option.getD_some]
  by_cases hk1 : k < xs.reverse.length
  · have hk1' : k < (xs.reverse.map (· + 1)).length := by simpa using hk1
    rw [List.getElem_append_left hk1', List.getElem_map,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk1, Option.getD_some]; omega
  · have hge : xs.reverse.length ≤ k := not_lt.mp hk1
    have hge' : (xs.reverse.map (· + 1)).length ≤ k := by simpa using hge
    have hk2 : k - (xs.reverse.map (· + 1)).length < r := by
      simp only [List.length_map, List.length_reverse] at hk1 ⊢; omega
    rw [List.getElem_append_right hge', List.getElem_replicate,
      List.getD_eq_getElem?_getD, List.getElem?_eq_none hge, Option.getD_none]

private lemma sumList_row_reverse_getD (n : ℕ) (rows : List (List ℕ))
    (hrows : ∀ r ∈ rows, r.length = n) (sumRow : List ℕ) (hsum_len : sumRow.length = n)
    (hsum_get : ∀ {i : ℕ} (hi : i < n),
      sumRow[i]'(by rw [hsum_len]; exact hi) = (rows.map fun r ↦ r.getD i 0).sum)
    (k : ℕ) :
    sumRow.reverse.getD k 0 = (rows.map fun r ↦ r.reverse.getD k 0).sum := by
  by_cases hk : k < n
  · have hidx : n - 1 - k < n := by omega
    have hrev_len : k < sumRow.reverse.length := by rw [List.length_reverse, hsum_len]; exact hk
    have hrev : sumRow.reverse.getD k 0 = sumRow[n - 1 - k]'(by rw [hsum_len]; exact hidx) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hrev_len, Option.getD_some,
        List.getElem_reverse]; congr 1; omega
    rw [hrev, hsum_get hidx]; congr 1
    refine List.map_congr_left fun r hr ↦ ?_
    have hrl := hrows r hr
    have hrr : k < r.reverse.length := by rw [List.length_reverse, hrl]; exact hk
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hrr, Option.getD_some,
      List.getElem_reverse]; congr 1; omega
  · have hge : n ≤ k := not_lt.mp hk
    have hrev_ge : sumRow.reverse.length ≤ k := by rw [List.length_reverse, hsum_len]; exact hge
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hrev_ge, Option.getD_none, eq_comm]
    refine List.sum_eq_zero fun y hy ↦ ?_
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hy
    have hrl := hrows r hr
    have hrr : r.reverse.length ≤ k := by rw [List.length_reverse, hrl]; exact hge
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hrr, Option.getD_none]

private lemma sumList_top_reverse_getD (tl bl : ℕ) (xs : List ClassicalSymbol)
    (hxs : ∀ x ∈ xs, x.top.length = tl) (k : ℕ) :
    (ClassicalSymbol.sumList tl bl xs).top.reverse.getD k 0 =
      (xs.map fun x ↦ x.top.reverse.getD k 0).sum := by
  have h := sumList_row_reverse_getD tl (xs.map ClassicalSymbol.top)
    (fun r hr ↦ by obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr; exact hxs x hx)
    (ClassicalSymbol.sumList tl bl xs).top (ClassicalSymbol.sumList_top_length tl bl xs hxs)
    (fun {i} hi ↦ by
      rw [ClassicalSymbol.sumList_top_getElem tl bl xs hxs hi, List.map_map]; rfl) k
  rw [List.map_map] at h; exact h

private lemma sumList_bot_reverse_getD (tl bl : ℕ) (xs : List ClassicalSymbol)
    (hxs : ∀ x ∈ xs, x.bot.length = bl) (k : ℕ) :
    (ClassicalSymbol.sumList tl bl xs).bot.reverse.getD k 0 =
      (xs.map fun x ↦ x.bot.reverse.getD k 0).sum := by
  have h := sumList_row_reverse_getD bl (xs.map ClassicalSymbol.bot)
    (fun r hr ↦ by obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr; exact hxs x hx)
    (ClassicalSymbol.sumList tl bl xs).bot (ClassicalSymbol.sumList_bot_length tl bl xs hxs)
    (fun {i} hi ↦ by
      rw [ClassicalSymbol.sumList_bot_getElem tl bl xs hxs hi, List.map_map]; rfl) k
  rw [List.map_map] at h; exact h

private lemma rightBlock_one_reverse_getD (len w : ℕ) (hw : w ≤ len) (k : ℕ) :
    (rightBlock len 1 w 0).reverse.getD k 0 = if k < w then 1 else 0 := by
  have hlen : (rightBlock len 1 w 0).length = len := rightBlock_length (by omega)
  by_cases hk : k < len
  · have hrev_len : k < (rightBlock len 1 w 0).reverse.length := by
      rw [List.length_reverse, hlen]; exact hk
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hrev_len,
      Option.getD_some, List.getElem_reverse]
    have hidx : len - 1 - k < len := by omega
    have hget := rightBlock_getElem (len := len) (val := 1) (width := w) (offset := 0)
      (by omega) hidx
    have heq : (rightBlock len 1 w 0)[(rightBlock len 1 w 0).length - 1 - k] =
        (rightBlock len 1 w 0)[len - 1 - k] := by congr 1; omega
    rw [heq, hget]; split_ifs <;> omega
  · have hrev_ge : (rightBlock len 1 w 0).reverse.length ≤ k := by
      rw [List.length_reverse, hlen]; omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hrev_ge,
      Option.getD_none, eq_comm, ite_eq_right_iff]
    intro hkw; omega

private lemma replicate_zero_reverse_getD (len k : ℕ) :
    (List.replicate len 0).reverse.getD k 0 = 0 := by
  rw [List.reverse_replicate]
  by_cases hk : k < len
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hk]),
      Option.getD_some, List.getElem_replicate]
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega), Option.getD_none]

private def colTopContrib (L i : ℕ) (t : ℤ) (k : ℕ) : ℕ :=
  if ((i : ℤ) + t + 1) % 2 = 0 then (if L % 2 = 1 ∧ k < (L + 1) / 2 then 1 else 0)
  else if L % 2 = 0 ∧ k < L / 2 then 1 else 0

private def colBotContrib (L i : ℕ) (t : ℤ) (k : ℕ) : ℕ :=
  if ((i : ℤ) + t + 1) % 2 = 0 then (if L % 2 = 0 ∧ k < L / 2 then 1 else 0)
  else if L % 2 = 1 ∧ k < (L - 1) / 2 then 1 else 0

private lemma tableColTerm_top_reverse_getD (tl bl L i : ℕ) (t : ℤ) (hL : (L + 1) / 2 ≤ tl)
    (k : ℕ) : (tableColTerm tl bl L i t).top.reverse.getD k 0 = colTopContrib L i t k := by
  rw [tableColTerm_def, colTopContrib]
  by_cases hp : ((i : ℤ) + t + 1) % 2 = 0 <;> by_cases hl : L % 2 = 1
  · rw [ite_eq_left hp, ite_eq_left hl, ite_eq_left hp]; dsimp only
    rw [rightBlock_one_reverse_getD tl ((L + 1) / 2) hL k]; simp [hl]
  · rw [ite_eq_left hp, ite_eq_right hl, ite_eq_left hp]; dsimp only
    rw [replicate_zero_reverse_getD]; simp [hl]
  · rw [ite_eq_right hp, ite_eq_left hl, ite_eq_right hp]; dsimp only
    rw [replicate_zero_reverse_getD]; simp [hl]
  · rw [ite_eq_right hp, ite_eq_right hl, ite_eq_right hp]; dsimp only
    rw [rightBlock_one_reverse_getD tl (L / 2) (by omega) k]; simp [show L % 2 = 0 by omega]

private lemma tableColTerm_bot_reverse_getD (tl bl L i : ℕ) (t : ℤ) (hL : L / 2 ≤ bl)
    (k : ℕ) : (tableColTerm tl bl L i t).bot.reverse.getD k 0 = colBotContrib L i t k := by
  rw [tableColTerm_def, colBotContrib]
  by_cases hp : ((i : ℤ) + t + 1) % 2 = 0 <;> by_cases hl : L % 2 = 1
  · rw [ite_eq_left hp, ite_eq_left hl, ite_eq_left hp]; dsimp only
    rw [replicate_zero_reverse_getD]; simp [hl]
  · rw [ite_eq_left hp, ite_eq_right hl, ite_eq_left hp]; dsimp only
    rw [rightBlock_one_reverse_getD bl (L / 2) hL k]; simp [show L % 2 = 0 by omega]
  · rw [ite_eq_right hp, ite_eq_left hl, ite_eq_right hp]; dsimp only
    rw [rightBlock_one_reverse_getD bl ((L - 1) / 2) (by omega) k]; simp [hl]
  · rw [ite_eq_right hp, ite_eq_right hl, ite_eq_right hp]; dsimp only
    rw [replicate_zero_reverse_getD]; simp [hl]

private lemma tableSymbol_top_reverse_getD (tl bl : ℕ) (t : ℤ) (tailCount : ℕ → ℕ) (m : ℕ)
    (hm : ∀ i ∈ List.range' 1 m, (tailCount i + 1) / 2 ≤ tl) (k : ℕ) :
    (tableSymbol tl bl t tailCount m).top.reverse.getD k 0 =
      ((List.range' 1 m).map fun i ↦ colTopContrib (tailCount i) i t k).sum := by
  rw [tableSymbol_def, sumList_top_reverse_getD tl bl _ (fun x hx ↦ by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    exact tableColTerm_top_length tl bl (tailCount i) i t (hm i hi)) k, List.map_map]
  congr 1; exact List.map_congr_left fun i hi ↦
    tableColTerm_top_reverse_getD tl bl (tailCount i) i t (hm i hi) k

private lemma tableSymbol_bot_reverse_getD (tl bl : ℕ) (t : ℤ) (tailCount : ℕ → ℕ) (m : ℕ)
    (hm : ∀ i ∈ List.range' 1 m, tailCount i / 2 ≤ bl) (k : ℕ) :
    (tableSymbol tl bl t tailCount m).bot.reverse.getD k 0 =
      ((List.range' 1 m).map fun i ↦ colBotContrib (tailCount i) i t k).sum := by
  rw [tableSymbol_def, sumList_bot_reverse_getD tl bl _ (fun x hx ↦ by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    exact tableColTerm_bot_length tl bl (tailCount i) i t (hm i hi)) k, List.map_map]
  congr 1; exact List.map_congr_left fun i hi ↦
    tableColTerm_bot_reverse_getD tl bl (tailCount i) i t (hm i hi) k

private lemma colTopContrib_shift (L i : ℕ) (t t' : ℤ)
    (ht : ((i + 1 : ℕ) : ℤ) + t + 1 ≡ (i : ℤ) + t' + 1 [ZMOD 2]) (k : ℕ) :
    colTopContrib L (i + 1) t k = colTopContrib L i t' k := by
  have hmod : (((i + 1 : ℕ) : ℤ) + t + 1) % 2 = ((i : ℤ) + t' + 1) % 2 := ht
  simp only [colTopContrib, hmod]

private lemma colBotContrib_shift (L i : ℕ) (t t' : ℤ)
    (ht : ((i + 1 : ℕ) : ℤ) + t + 1 ≡ (i : ℤ) + t' + 1 [ZMOD 2]) (k : ℕ) :
    colBotContrib L (i + 1) t k = colBotContrib L i t' k := by
  have hmod : (((i + 1 : ℕ) : ℤ) + t + 1) % 2 = ((i : ℤ) + t' + 1) % 2 := ht
  simp only [colBotContrib, hmod]

private def peelCol (l : List ℕ) : List ℕ := (l.map (· - 1)).filter fun x ↦ decide (0 < x)

private def listTailCount (l : List ℕ) (j : ℕ) : ℕ := (l.filter fun x ↦ decide (j ≤ x)).length

private def symP1 (l : List ℕ) : ClassicalSymbol :=
  symbolOfList (if l.length % 2 = 1 then l else l ++ [0])

private def symPm1 (l : List ℕ) : ClassicalSymbol := symbolOfList (padEvenLength l)

private def ListIsEvenPartEvenMult (l : List ℕ) : Prop := ∀ k : ℕ, Even k → Even (l.count k)

private def ListIsOddPartEvenMult (l : List ℕ) : Prop := ∀ k : ℕ, Odd k → Even (l.count k)

private def tP1 (len : ℕ) : ℤ := if len % 2 = 1 then -1 else 1

private def tlP1 (len : ℕ) : ℕ := (len + 1) / 2

private def blP1 (len : ℕ) : ℕ := if len % 2 = 1 then (len - 1) / 2 else len / 2 + 1

private def tlPm1 (len : ℕ) : ℕ := (len + len % 2) / 2

private lemma listTailCount_le_length (l : List ℕ) (j : ℕ) : listTailCount l j ≤ l.length :=
  List.length_filter_le _ _

private lemma listTailCount_one_eq_length {l : List ℕ} (hpos : ∀ x ∈ l, 0 < x) :
    listTailCount l 1 = l.length := by
  rw [listTailCount,
    List.filter_eq_self.mpr fun x hx ↦ decide_eq_true (Nat.succ_le_of_lt (hpos x hx))]

private lemma peelCol_sortedGE {l : List ℕ} (hsort : l.SortedGE) : (peelCol l).SortedGE := by
  rw [peelCol, List.sortedGE_iff_pairwise]
  exact (List.pairwise_map.mpr (hsort.pairwise.imp fun hab ↦ Nat.sub_le_sub_right hab 1)).filter _

private lemma peelCol_pos (l : List ℕ) : ∀ x ∈ peelCol l, 0 < x := by
  intro x hx; rw [peelCol, List.mem_filter] at hx; exact of_decide_eq_true hx.2

private lemma peelCol_head_le {l : List ℕ} (hsort : l.SortedGE) (hpos : ∀ x ∈ l, 0 < x)
    {m : ℕ} (hm : l.getD 0 0 ≤ m + 1) : (peelCol l).getD 0 0 ≤ m := by
  cases hp : peelCol l with
  | nil => simp
  | cons a t =>
    have ha : a ∈ peelCol l := by rw [hp]; simp
    rw [peelCol, List.mem_filter, List.mem_map] at ha
    obtain ⟨⟨y, hy, rfl⟩, _⟩ := ha
    have hy0 := hpos y hy
    cases l with
    | nil => simp at hy
    | cons h rest =>
      simp only [List.getD_cons_zero] at hm
      have hyh : y ≤ h := by
        rcases List.mem_cons.mp hy with rfl | hrest
        · exact le_rfl
        · exact (List.pairwise_cons.mp hsort.pairwise).1 y hrest
      simp only [List.getD_cons_zero]; omega

private lemma peelCol_count_succ (l : List ℕ) {k : ℕ} (hk : 1 ≤ k) :
    (peelCol l).count k = l.count (k + 1) := by
  rw [peelCol]
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.filter_cons]
    by_cases ha : 0 < a - 1
    · rw [ite_eq_left (decide_eq_true ha), List.count_cons, List.count_cons, ih]
      rcases eq_or_ne (a - 1) k with h1 | h1
      · rw [h1]; simp [show a = k + 1 by omega]
      · simp [h1, show a ≠ k + 1 by omega]
    · have hne : a ≠ k + 1 := by omega
      rw [ite_eq_right (by simp [ha]), List.count_cons, ite_eq_right (by simp [hne]), ih]; omega

private lemma peelCol_isOddPartEvenMult {l : List ℕ} (hl : ListIsEvenPartEvenMult l) :
    ListIsOddPartEvenMult (peelCol l) := fun k hk ↦ by
  rw [peelCol_count_succ l hk.pos]; exact hl (k + 1) hk.add_one

private lemma peelCol_isEvenPartEvenMult {l : List ℕ} (hl : ListIsOddPartEvenMult l) :
    ListIsEvenPartEvenMult (peelCol l) := by
  intro k hk
  rcases eq_or_ne k 0 with rfl | hk0
  · rw [List.count_eq_zero.mpr fun h0 ↦ absurd (peelCol_pos l 0 h0) (by omega)]; exact Even.zero
  · rw [peelCol_count_succ l (Nat.pos_of_ne_zero hk0)]; exact hl (k + 1) hk.add_one

private lemma listTailCount_peelCol {l : List ℕ} {i : ℕ} (hi : 1 ≤ i) :
    listTailCount (peelCol l) i = listTailCount l (i + 1) := by
  rw [listTailCount, listTailCount, peelCol]
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.filter_cons]
    by_cases ha : 0 < a - 1
    · rw [ite_eq_left (decide_eq_true ha), List.filter_cons]
      by_cases hi1 : i ≤ a - 1
      · rw [ite_eq_left (decide_eq_true hi1), ite_eq_left (decide_eq_true (by omega)),
          List.length_cons, List.length_cons, ih]
      · have hi2 : ¬ (i + 1 ≤ a) := by omega
        rw [ite_eq_right (by simp [hi1]), ite_eq_right (by simp [hi2]), ih]
    · have hi2 : ¬ (i + 1 ≤ a) := by omega
      rw [ite_eq_right (by simp [ha]), ite_eq_right (by simp [hi2]), ih]

private lemma split_sortedGE_eq_peelCol_append_ones {l : List ℕ} (hsort : l.SortedGE)
    (hpos : ∀ x ∈ l, 0 < x) :
    l = (peelCol l ++ List.replicate (l.count 1) 0).map (· + 1) := by
  rw [List.map_append, List.map_replicate, Nat.zero_add, peelCol]
  induction l with
  | nil => simp
  | cons a t ih =>
    have htsort : t.SortedGE := hsort.pairwise.tail.sortedGE
    have htpos : ∀ x ∈ t, 0 < x := fun x hx ↦ hpos x (by simp [hx])
    have ha := hpos a (by simp)
    simp only [List.map_cons, List.filter_cons, List.count_cons]
    by_cases ha1 : a = 1
    · subst ha1
      have ht1 : ∀ x ∈ t, x = 1 := fun x hx ↦ by
        have hle := (List.pairwise_cons.mp hsort.pairwise).1 x hx
        have hx0 := htpos x hx; omega
      have hfil : ((t.map (· - 1)).filter fun x ↦ decide (0 < x)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro x hx; obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx; simp [ht1 y hy]
      have hcnt : t.count 1 = t.length := List.count_eq_length.mpr fun x hx ↦ (ht1 x hx).symm
      have hteq : t = List.replicate t.length 1 := List.eq_replicate_iff.mpr ⟨rfl, ht1⟩
      rw [ite_eq_right (by simp), hfil, hcnt, List.map_nil, List.nil_append,
        show (if (1 == 1) = true then 1 else 0) = 1 by decide, List.replicate_succ]
      exact congrArg (1 :: ·) hteq
    · have ha_gt : 0 < a - 1 := by omega
      have hne : (a == 1) = false := beq_false_of_ne ha1
      rw [ite_eq_left (decide_eq_true ha_gt),
        show (if (a == 1) = true then 1 else 0) = 0 by simp [hne],
        Nat.add_zero, List.map_cons, List.cons_append]
      congr 1
      · omega
      · exact ih htsort htpos

private lemma symP1_length {l : List ℕ} (hsort : l.SortedGE) (hpos : ∀ x ∈ l, 0 < x)
    (hl : ListIsEvenPartEvenMult l) :
    (symP1 l).top.length = tlP1 l.length ∧ (symP1 l).bot.length = blP1 l.length := by
  let μ : l.sum.Partition := ofList l rfl
  have hparts : μ.parts = (l : Multiset ℕ) := ofList_parts_of_pos l hpos rfl
  have hsort_parts : μ.parts.sort (· ≥ ·) = l := sort_ofList_of_sortedGE_pos l hpos hsort rfl
  have hμ : μ.IsEvenPartEvenMult := fun k hk ↦ by rw [hparts, Multiset.coe_count]; exact hl k hk
  have hL : μ.partTailCount 1 = l.length := by rw [partTailCount_one, hsort_parts]
  rw [symP1, tlP1, blP1]
  rcases Nat.mod_two_eq_zero_or_one l.length with heven | hodd
  · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    have hodd' : (l ++ [0]).length % 2 = 1 := by
      simp only [List.length_append, List.length_singleton]; omega
    have hcnt := shiftedSeq_take_partTailCount_counts_isEvenPartEvenMult hμ
      (Or.inr (by rw [hsort_parts])) hodd' 1
    rw [hL] at hcnt
    have hlens := symbolOfList_append_zero_lengths_of_take l hcnt
    rw [hlens.1, hlens.2]; omega
  · rw [ite_eq_left hodd, ite_eq_left hodd]
    have hcnt := shiftedSeq_take_partTailCount_counts_isEvenPartEvenMult hμ
      (Or.inl hsort_parts.symm) hodd 1
    rw [hL, ← shiftedSeq_length l, List.take_length] at hcnt
    rw [symbolOfList_top_length, symbolOfList_bot_length, hcnt.1, hcnt.2, shiftedSeq_length]; omega

private lemma symPm1_length {l : List ℕ} (hsort : l.SortedGE) (hpos : ∀ x ∈ l, 0 < x)
    (hl : ListIsOddPartEvenMult l) :
    (symPm1 l).top.length = tlPm1 l.length ∧ (symPm1 l).bot.length = tlPm1 l.length := by
  let μ : l.sum.Partition := ofList l rfl
  have hparts : μ.parts = (l : Multiset ℕ) := ofList_parts_of_pos l hpos rfl
  have hsort_parts : μ.parts.sort (· ≥ ·) = l := sort_ofList_of_sortedGE_pos l hpos hsort rfl
  have hμ : μ.IsOddPartEvenMult := fun k hk ↦ by rw [hparts, Multiset.coe_count]; exact hl k hk
  have hL : μ.partTailCount 1 = l.length := by rw [partTailCount_one, hsort_parts]
  have hcnt := shiftedSeq_take_partTailCount_counts_isOddPartEvenMult hμ 1
  rw [hsort_parts, hL] at hcnt; rw [symPm1, tlPm1]
  rcases Nat.mod_two_eq_zero_or_one l.length with heven | hodd
  · have hpad : padEvenLength l = l := by simp [padEvenLength_def, heven]
    rw [hpad, ← shiftedSeq_length l, List.take_length] at hcnt
    rw [hpad, symbolOfList_top_length, symbolOfList_bot_length, hcnt.1, hcnt.2,
      shiftedSeq_length, heven]; omega
  · have hpad : padEvenLength l = l ++ [0] := by simp [padEvenLength_def, hodd]
    rw [hpad] at hcnt ⊢
    have hlens := symbolOfList_append_zero_lengths_of_take l hcnt
    rw [hlens.1, hlens.2, hodd]; omega

private lemma symP1_peelCol_reverse_getD {l : List ℕ} (hsort : l.SortedGE)
    (hpos : ∀ x ∈ l, 0 < x) (hl : ListIsEvenPartEvenMult l) :
    (∀ k < tlP1 l.length,
      (symP1 l).top.reverse.getD k 0 =
        colTopContrib l.length 1 (tP1 l.length) k +
          (symPm1 (peelCol l)).top.reverse.getD k 0) ∧
    (∀ k < blP1 l.length,
      (symP1 l).bot.reverse.getD k 0 =
        colBotContrib l.length 1 (tP1 l.length) k +
          (symPm1 (peelCol l)).bot.reverse.getD k 0) := by
  have hpsort := peelCol_sortedGE hsort; have hppos := peelCol_pos l
  have hpl := peelCol_isOddPartEvenMult hl
  have hsplit := split_sortedGE_eq_peelCol_append_ones hsort hpos
  have hlen_eq : l.length = (peelCol l).length + l.count 1 := by conv_lhs => rw [hsplit]; simp
  have hplen := symPm1_length hpsort hppos hpl
  rcases Nat.mod_two_eq_zero_or_one l.length with heven | hodd
  · have ht1 : ∀ k < tlP1 l.length, colTopContrib l.length 1 (tP1 l.length) k = 1 := fun k hk ↦ by
      rw [colTopContrib, tP1, ite_eq_right (show l.length % 2 ≠ 1 by omega),
        ite_eq_right (by decide), ite_eq_left ⟨heven, by rw [tlP1] at hk; omega⟩]
    have hb0 : ∀ k, colBotContrib l.length 1 (tP1 l.length) k = 0 := fun k ↦ by
      rw [colBotContrib, tP1, ite_eq_right (show l.length % 2 ≠ 1 by omega),
        ite_eq_right (by decide), ite_eq_right (show ¬ (l.length % 2 = 1 ∧ _) by omega)]
    rcases Nat.mod_two_eq_zero_or_one (peelCol l).length with hpe | hpo
    · obtain ⟨r, hr⟩ : ∃ r, l.count 1 = 2 * r := ⟨l.count 1 / 2, by omega⟩
      have hsym_l : symP1 l = ⟨List.replicate r 1 ++ (symbolOfList (peelCol l)).top.map (· + 1),
          0 :: (List.replicate r 0 ++ (symbolOfList (peelCol l)).bot)⟩ := by
        rw [symP1, ite_eq_right (show l.length % 2 ≠ 1 by omega)]
        conv_lhs => rw [hsplit, hr]
        rw [symbolOfList_map_add_one_append_zero (sortedGE_append_replicate_zero hpsort (2 * r)),
          symbolOfList_append_replicate_two_mul]
        dsimp only; rw [List.map_append, List.map_replicate, Nat.zero_add]
      have hsym_p : symPm1 (peelCol l) = symbolOfList (peelCol l) := by
        rw [symPm1, padEvenLength_def, ite_eq_right (show (peelCol l).length % 2 ≠ 1 by omega)]
      have hp1 : (symbolOfList (peelCol l)).top.length = (peelCol l).length / 2 := by
        simpa [hsym_p, tlPm1, hpe] using hplen.1
      refine ⟨fun k hk ↦ ?_, fun k _ ↦ ?_⟩
      · rw [ht1 k hk, hsym_l, hsym_p]
        exact reverse_getD_replicate_one_map_succ _ r k (by rw [hp1]; rw [tlP1] at hk; omega)
      · rw [hb0 k, Nat.zero_add, hsym_l, hsym_p, reverse_getD_cons_zero,
          reverse_getD_append_replicate_zero]
    · obtain ⟨r, hr⟩ : ∃ r, l.count 1 = 2 * r + 1 := ⟨l.count 1 / 2, by omega⟩
      have hsym_l : symP1 l = ⟨List.replicate r 1 ++ (symbolOfList (peelCol l)).bot.map (· + 1),
          0 :: (List.replicate (r + 1) 0 ++ (symbolOfList (peelCol l)).top)⟩ := by
        rw [symP1, ite_eq_right (show l.length % 2 ≠ 1 by omega)]
        conv_lhs => rw [hsplit, hr]
        rw [symbolOfList_append_zero,
          symbolOfList_append_replicate_two_mul_add_one_map_add_one hpsort r]
      have hsym_p : symPm1 (peelCol l) =
          ⟨(symbolOfList (peelCol l)).bot, 0 :: (symbolOfList (peelCol l)).top⟩ := by
        rw [symPm1, padEvenLength_def, ite_eq_left hpo, symbolOfList_append_zero]
      have hp1 : (symbolOfList (peelCol l)).bot.length = ((peelCol l).length + 1) / 2 := by
        simpa [hsym_p, tlPm1, hpo] using hplen.1
      refine ⟨fun k hk ↦ ?_, fun k _ ↦ ?_⟩
      · rw [ht1 k hk, hsym_l, hsym_p]
        exact reverse_getD_replicate_one_map_succ _ r k (by rw [hp1]; rw [tlP1] at hk; omega)
      · rw [hb0 k, Nat.zero_add, hsym_l, hsym_p, reverse_getD_cons_zero,
          reverse_getD_append_replicate_zero, reverse_getD_cons_zero]
  · have ht0 : ∀ k, colTopContrib l.length 1 (tP1 l.length) k = 0 := fun k ↦ by
      rw [colTopContrib, tP1, ite_eq_left hodd, ite_eq_right (by decide),
        ite_eq_right (show ¬ (l.length % 2 = 0 ∧ _) by omega)]
    have hb1 : ∀ k < blP1 l.length, colBotContrib l.length 1 (tP1 l.length) k = 1 := fun k hk ↦ by
      rw [colBotContrib, tP1, ite_eq_left hodd, ite_eq_right (by decide),
        ite_eq_left ⟨hodd, by rw [blP1, ite_eq_left hodd] at hk; exact hk⟩]
    rcases Nat.mod_two_eq_zero_or_one (peelCol l).length with hpe | hpo
    · obtain ⟨r, hr⟩ : ∃ r, l.count 1 = 2 * r + 1 := ⟨l.count 1 / 2, by omega⟩
      have hsym_l : symP1 l = ⟨List.replicate (r + 1) 0 ++ (symbolOfList (peelCol l)).top,
          List.replicate r 1 ++ (symbolOfList (peelCol l)).bot.map (· + 1)⟩ := by
        rw [symP1, ite_eq_left hodd]; conv_lhs => rw [hsplit, hr]
        rw [symbolOfList_append_replicate_two_mul_add_one_map_add_one hpsort r]
      have hsym_p : symPm1 (peelCol l) = symbolOfList (peelCol l) := by
        rw [symPm1, padEvenLength_def, ite_eq_right (show (peelCol l).length % 2 ≠ 1 by omega)]
      have hp2 : (symbolOfList (peelCol l)).bot.length = (peelCol l).length / 2 := by
        simpa [hsym_p, tlPm1, hpe] using hplen.2
      refine ⟨fun k _ ↦ ?_, fun k hk ↦ ?_⟩
      · rw [ht0 k, Nat.zero_add, hsym_l, hsym_p, reverse_getD_append_replicate_zero]
      · rw [hb1 k hk, hsym_l, hsym_p]
        exact reverse_getD_replicate_one_map_succ _ r k (by
          rw [hp2]; rw [blP1, ite_eq_left hodd] at hk; omega)
    · obtain ⟨r, hr⟩ : ∃ r, l.count 1 = 2 * r := ⟨l.count 1 / 2, by omega⟩
      have hsym_l : symP1 l = ⟨List.replicate r 0 ++ (symbolOfList (peelCol l)).bot,
          List.replicate r 1 ++ (symbolOfList (peelCol l)).top.map (· + 1)⟩ := by
        rw [symP1, ite_eq_left hodd]; conv_lhs => rw [hsplit, hr]
        rw [symbolOfList_map_add_one (sortedGE_append_replicate_zero hpsort (2 * r)),
          symbolOfList_append_replicate_two_mul]
        dsimp only; rw [List.map_append, List.map_replicate, Nat.zero_add]
      have hsym_p : symPm1 (peelCol l) =
          ⟨(symbolOfList (peelCol l)).bot, 0 :: (symbolOfList (peelCol l)).top⟩ := by
        rw [symPm1, padEvenLength_def, ite_eq_left hpo, symbolOfList_append_zero]
      have hp2 := hplen.2; rw [hsym_p, List.length_cons, tlPm1, hpo] at hp2
      refine ⟨fun k _ ↦ ?_, fun k hk ↦ ?_⟩
      · rw [ht0 k, Nat.zero_add, hsym_l, hsym_p, reverse_getD_append_replicate_zero]
      · rw [hb1 k hk, hsym_l, hsym_p, reverse_getD_cons_zero]
        exact reverse_getD_replicate_one_map_succ _ r k (by
          rw [blP1, ite_eq_left hodd] at hk; omega)

private lemma symPm1_peelCol_reverse_getD {l : List ℕ} (hsort : l.SortedGE)
    (hpos : ∀ x ∈ l, 0 < x) (hl : ListIsOddPartEvenMult l) :
    (∀ k < tlPm1 l.length,
      (symPm1 l).top.reverse.getD k 0 =
        colTopContrib l.length 1 0 k + (symP1 (peelCol l)).top.reverse.getD k 0) ∧
    (∀ k < tlPm1 l.length,
      (symPm1 l).bot.reverse.getD k 0 =
        colBotContrib l.length 1 0 k + (symP1 (peelCol l)).bot.reverse.getD k 0) := by
  have hpsort := peelCol_sortedGE hsort; have hppos := peelCol_pos l
  have hpl := peelCol_isEvenPartEvenMult hl
  have hsplit := split_sortedGE_eq_peelCol_append_ones hsort hpos
  have hlen_eq : l.length = (peelCol l).length + l.count 1 := by conv_lhs => rw [hsplit]; simp
  obtain ⟨r, hr⟩ : ∃ r, l.count 1 = 2 * r := by obtain ⟨q, hq⟩ := hl 1 odd_one; exact ⟨q, by omega⟩
  have hpar : l.length % 2 = (peelCol l).length % 2 := by omega
  have hplen := symP1_length hpsort hppos hpl
  rcases Nat.mod_two_eq_zero_or_one l.length with heven | hodd
  · have hsym_l : symPm1 l = ⟨List.replicate r 0 ++ (symbolOfList (peelCol l)).bot,
        List.replicate r 1 ++ (symbolOfList (peelCol l)).top.map (· + 1)⟩ := by
      rw [symPm1, padEvenLength_def, ite_eq_right (show l.length % 2 ≠ 1 by omega)]
      conv_lhs => rw [hsplit, hr]
      rw [symbolOfList_map_add_one (sortedGE_append_replicate_zero hpsort (2 * r)),
        symbolOfList_append_replicate_two_mul]
      dsimp only; rw [List.map_append, List.map_replicate, Nat.zero_add]
    have hsym_p : symP1 (peelCol l) =
        ⟨(symbolOfList (peelCol l)).bot, 0 :: (symbolOfList (peelCol l)).top⟩ := by
      rw [symP1, ite_eq_right (show (peelCol l).length % 2 ≠ 1 by omega), symbolOfList_append_zero]
    have hp2 := hplen.2
    rw [hsym_p, List.length_cons, blP1,
      ite_eq_right (show (peelCol l).length % 2 ≠ 1 by omega)] at hp2
    refine ⟨fun k _ ↦ ?_, fun k hk ↦ ?_⟩
    · have hcol : colTopContrib l.length 1 0 k = 0 := by
        rw [colTopContrib, ite_eq_left (by decide),
          ite_eq_right (show ¬ (l.length % 2 = 1 ∧ _) by omega)]
      rw [hcol, Nat.zero_add, hsym_l, hsym_p, reverse_getD_append_replicate_zero]
    · have hcol : colBotContrib l.length 1 0 k = 1 := by
        rw [colBotContrib, ite_eq_left (by decide),
          ite_eq_left ⟨heven, by rw [tlPm1, heven] at hk; omega⟩]
      rw [hcol, hsym_l, hsym_p, reverse_getD_cons_zero]
      exact reverse_getD_replicate_one_map_succ _ r k (by rw [tlPm1, heven] at hk; omega)
  · have hpo : (peelCol l).length % 2 = 1 := by omega
    have hsym_l : symPm1 l = ⟨List.replicate r 1 ++ (symbolOfList (peelCol l)).top.map (· + 1),
        0 :: (List.replicate r 0 ++ (symbolOfList (peelCol l)).bot)⟩ := by
      rw [symPm1, padEvenLength_def, ite_eq_left hodd]; conv_lhs => rw [hsplit, hr]
      rw [symbolOfList_map_add_one_append_zero (sortedGE_append_replicate_zero hpsort (2 * r)),
        symbolOfList_append_replicate_two_mul]
      dsimp only; rw [List.map_append, List.map_replicate, Nat.zero_add]
    have hsym_p : symP1 (peelCol l) = symbolOfList (peelCol l) := by rw [symP1, ite_eq_left hpo]
    have hp1 := hplen.1; rw [hsym_p, tlP1] at hp1
    refine ⟨fun k hk ↦ ?_, fun k _ ↦ ?_⟩
    · have hcol : colTopContrib l.length 1 0 k = 1 := by
        rw [colTopContrib, ite_eq_left (by decide),
          ite_eq_left ⟨hodd, by rw [tlPm1, hodd] at hk; exact hk⟩]
      rw [hcol, hsym_l, hsym_p]
      exact reverse_getD_replicate_one_map_succ _ r k (by rw [tlPm1, hodd] at hk; omega)
    · have hcol : colBotContrib l.length 1 0 k = 0 := by
        rw [colBotContrib, ite_eq_left (by decide),
          ite_eq_right (show ¬ (l.length % 2 = 0 ∧ _) by omega)]
      rw [hcol, Nat.zero_add, hsym_l, hsym_p, reverse_getD_cons_zero,
        reverse_getD_append_replicate_zero]

private lemma list_range'_succ_eq_map (s m : ℕ) :
    List.range' (s + 1) m = (List.range' s m).map (· + 1) := by
  induction m generalizing s with
  | zero => simp
  | succ k ih => rw [List.range'_succ, List.range'_succ, List.map_cons, ih]

private lemma tableSymbol_succ_top_shift_sum (l : List ℕ) (hpos : ∀ x ∈ l, 0 < x)
    (tl' bl' : ℕ) (t t' : ℤ) (m : ℕ)
    (ht_mod : ∀ i : ℕ, ((i + 1 : ℕ) : ℤ) + t + 1 ≡ (i : ℤ) + t' + 1 [ZMOD 2])
    (hb' : ∀ i ∈ List.range' 1 m, (listTailCount (peelCol l) i + 1) / 2 ≤ tl')
    (k : ℕ) :
    colTopContrib l.length 1 t k +
        (tableSymbol tl' bl' t' (listTailCount (peelCol l)) m).top.reverse.getD k 0 =
      ((List.range' 1 (m + 1)).map fun i ↦ colTopContrib (listTailCount l i) i t k).sum := by
  rw [tableSymbol_top_reverse_getD _ _ _ _ _ hb' k, List.range'_succ,
    list_range'_succ_eq_map 1 m, List.map_cons, List.sum_cons, listTailCount_one_eq_length hpos]
  congr 1; rw [List.map_map]; congr 1
  refine List.map_congr_left fun i hi ↦ ?_
  obtain ⟨j, _, rfl⟩ := List.mem_range'.mp hi
  dsimp only [Function.comp_def]
  rw [listTailCount_peelCol (by omega), colTopContrib_shift _ _ t t' (ht_mod _)]

private lemma tableSymbol_succ_bot_shift_sum (l : List ℕ) (hpos : ∀ x ∈ l, 0 < x)
    (tl' bl' : ℕ) (t t' : ℤ) (m : ℕ)
    (ht_mod : ∀ i : ℕ, ((i + 1 : ℕ) : ℤ) + t + 1 ≡ (i : ℤ) + t' + 1 [ZMOD 2])
    (hb' : ∀ i ∈ List.range' 1 m, listTailCount (peelCol l) i / 2 ≤ bl')
    (k : ℕ) :
    colBotContrib l.length 1 t k +
        (tableSymbol tl' bl' t' (listTailCount (peelCol l)) m).bot.reverse.getD k 0 =
      ((List.range' 1 (m + 1)).map fun i ↦ colBotContrib (listTailCount l i) i t k).sum := by
  rw [tableSymbol_bot_reverse_getD _ _ _ _ _ hb' k, List.range'_succ,
    list_range'_succ_eq_map 1 m, List.map_cons, List.sum_cons, listTailCount_one_eq_length hpos]
  congr 1; rw [List.map_map]; congr 1
  refine List.map_congr_left fun i hi ↦ ?_
  obtain ⟨j, _, rfl⟩ := List.mem_range'.mp hi
  dsimp only [Function.comp_def]
  rw [listTailCount_peelCol (by omega), colBotContrib_shift _ _ t t' (ht_mod _)]

private lemma symP1_and_symPm1_eq_tableSymbol (m : ℕ) :
    (∀ l : List ℕ, l.SortedGE → (∀ x ∈ l, 0 < x) → l.getD 0 0 ≤ m →
      ListIsEvenPartEvenMult l →
      symP1 l = tableSymbol (tlP1 l.length) (blP1 l.length) (tP1 l.length)
        (listTailCount l) m) ∧
    (∀ l : List ℕ, l.SortedGE → (∀ x ∈ l, 0 < x) → l.getD 0 0 ≤ m →
      ListIsOddPartEvenMult l →
      symPm1 l = tableSymbol (tlPm1 l.length) (tlPm1 l.length) 0 (listTailCount l) m) := by
  induction m with
  | zero =>
    have hnil : ∀ l : List ℕ, (∀ x ∈ l, 0 < x) → l.getD 0 0 ≤ 0 → l = [] := fun l hp hm ↦ by
      cases l with
      | nil => rfl
      | cons a _ => have ha := hp a (by simp); simp only [List.getD_cons_zero] at hm; omega
    refine ⟨fun l _ hp hm _ ↦ ?_, fun l _ hp hm _ ↦ ?_⟩
    · rw [hnil l hp hm, symP1, tableSymbol_zero, tlP1, blP1]; decide
    · rw [hnil l hp hm, symPm1, tableSymbol_zero, tlPm1]; decide
  | succ m ih =>
    have hP1_bounds : ∀ (l : List ℕ) (i : ℕ),
        (listTailCount l i + 1) / 2 ≤ tlP1 l.length ∧ listTailCount l i / 2 ≤ blP1 l.length := by
      intro l i; have hle := listTailCount_le_length l i; rw [tlP1, blP1]
      rcases Nat.mod_two_eq_zero_or_one l.length with heven | hodd
      · rw [ite_eq_right (by omega)]; omega
      · rw [ite_eq_left hodd]; omega
    have hPm1_bounds : ∀ (l : List ℕ) (i : ℕ),
        (listTailCount l i + 1) / 2 ≤ tlPm1 l.length ∧ listTailCount l i / 2 ≤ tlPm1 l.length := by
      intro l i; have hle := listTailCount_le_length l i; rw [tlPm1]; omega
    have ht_mod : ∀ n i : ℕ, ((i + 1 : ℕ) : ℤ) + tP1 n + 1 ≡ (i : ℤ) + 0 + 1 [ZMOD 2] := by
      intro n i; rw [Int.ModEq, tP1]
      rcases Nat.mod_two_eq_zero_or_one n with heven | hodd
      · rw [ite_eq_right (by omega)]; omega
      · rw [ite_eq_left hodd]; omega
    constructor
    · intro l hsort hpos hm hl
      have hlen := symP1_length hsort hpos hl
      have hpeel := symP1_peelCol_reverse_getD hsort hpos hl
      have ih_p := ih.2 (peelCol l) (peelCol_sortedGE hsort) (peelCol_pos l)
        (peelCol_head_le hsort hpos hm) (peelCol_isOddPartEvenMult hl)
      ext1
      · refine eq_of_length_and_reverse_getD_lt ?_ fun k hk ↦ ?_
        · rw [hlen.1, tableSymbol_top_length _ _ _ _ _ fun i _ ↦ (hP1_bounds l i).1]
        · rw [hlen.1] at hk; rw [hpeel.1 k hk, ih_p,
            tableSymbol_top_reverse_getD _ _ _ _ _ (fun i _ ↦ (hP1_bounds l i).1) k,
            tableSymbol_succ_top_shift_sum l hpos _ _ (tP1 l.length) 0 m (ht_mod l.length)
              (fun i _ ↦ (hPm1_bounds (peelCol l) i).1) k]
      · refine eq_of_length_and_reverse_getD_lt ?_ fun k hk ↦ ?_
        · rw [hlen.2, tableSymbol_bot_length _ _ _ _ _ fun i _ ↦ (hP1_bounds l i).2]
        · rw [hlen.2] at hk; rw [hpeel.2 k hk, ih_p,
            tableSymbol_bot_reverse_getD _ _ _ _ _ (fun i _ ↦ (hP1_bounds l i).2) k,
            tableSymbol_succ_bot_shift_sum l hpos _ _ (tP1 l.length) 0 m (ht_mod l.length)
              (fun i _ ↦ (hPm1_bounds (peelCol l) i).2) k]
    · intro l hsort hpos hm hl
      have hlen := symPm1_length hsort hpos hl
      have hpeel := symPm1_peelCol_reverse_getD hsort hpos hl
      have ih_p := ih.1 (peelCol l) (peelCol_sortedGE hsort) (peelCol_pos l)
        (peelCol_head_le hsort hpos hm) (peelCol_isEvenPartEvenMult hl)
      have ht_mod' : ∀ i : ℕ,
          ((i + 1 : ℕ) : ℤ) + 0 + 1 ≡ (i : ℤ) + tP1 (peelCol l).length + 1 [ZMOD 2] := by
        intro i; rw [Int.ModEq, tP1]
        rcases Nat.mod_two_eq_zero_or_one (peelCol l).length with heven | hodd
        · rw [ite_eq_right (by omega)]; omega
        · rw [ite_eq_left hodd]; omega
      ext1
      · refine eq_of_length_and_reverse_getD_lt ?_ fun k hk ↦ ?_
        · rw [hlen.1, tableSymbol_top_length _ _ _ _ _ fun i _ ↦ (hPm1_bounds l i).1]
        · rw [hlen.1] at hk; rw [hpeel.1 k hk, ih_p,
            tableSymbol_top_reverse_getD _ _ _ _ _ (fun i _ ↦ (hPm1_bounds l i).1) k,
            tableSymbol_succ_top_shift_sum l hpos _ _ 0 (tP1 (peelCol l).length) m ht_mod'
              (fun i _ ↦ (hP1_bounds (peelCol l) i).1) k]
      · refine eq_of_length_and_reverse_getD_lt ?_ fun k hk ↦ ?_
        · rw [hlen.2, tableSymbol_bot_length _ _ _ _ _ fun i _ ↦ (hPm1_bounds l i).2]
        · rw [hlen.2] at hk; rw [hpeel.2 k hk, ih_p,
            tableSymbol_bot_reverse_getD _ _ _ _ _ (fun i _ ↦ (hPm1_bounds l i).2) k,
            tableSymbol_succ_bot_shift_sum l hpos _ _ 0 (tP1 (peelCol l).length) m ht_mod'
              (fun i _ ↦ (hP1_bounds (peelCol l) i).2) k]

private lemma list_sort_parts_pos {N : ℕ} (μ : N.Partition) :
    ∀ x ∈ μ.parts.sort (· ≥ ·), 0 < x :=
  fun _ hx ↦ μ.parts_pos ((Multiset.mem_sort (· ≥ ·)).mp hx)

private lemma list_sort_parts_sortedGE {N : ℕ} (μ : N.Partition) :
    (μ.parts.sort (· ≥ ·)).SortedGE := (Multiset.pairwise_sort μ.parts (· ≥ ·)).sortedGE

private lemma listTailCount_sort_parts_eq {N : ℕ} (μ : N.Partition) :
    listTailCount (μ.parts.sort (· ≥ ·)) = μ.partTailCount := by
  ext j; rw [listTailCount, partTailCount_eq_count_ge_list]

/-- **Column-by-column table formula for type $B_n$** (`thm:nilp-symbol-table`): for any
orthogonal partition `ν : (2 * n + 1).Partition` in $\mathcal{P}_1(2n + 1)$ and any column
bound `m` at least the largest part of `ν`, `ν.classicalSymbolB` equals the column-by-column
sum `tableSymbol` with shape `((ν.partTailCount 1 + 1) / 2, (ν.partTailCount 1 - 1) / 2)` and
type offset `t = -1`. -/
theorem classicalSymbolB_eq_tableSymbol {n : ℕ} {ν : (2 * n + 1).Partition}
    (hν : ν.IsEvenPartEvenMult) {m : ℕ} (hm : (ν.parts.sort (· ≥ ·)).getD 0 0 ≤ m) :
    ν.classicalSymbolB =
      tableSymbol ((ν.partTailCount 1 + 1) / 2) ((ν.partTailCount 1 - 1) / 2) (-1)
        ν.partTailCount m := by
  set l := ν.parts.sort (· ≥ ·)
  have hodd : l.length % 2 = 1 := length_sort_parts_odd_of_isEvenPartEvenMult ν hν
  have hl : ListIsEvenPartEvenMult l := fun k hk ↦ by
    rw [← Multiset.coe_count, Multiset.sort_eq]; exact hν k hk
  have hmain := (symP1_and_symPm1_eq_tableSymbol m).1 l (list_sort_parts_sortedGE ν)
    (list_sort_parts_pos ν) hm hl
  rw [symP1, ite_eq_left hodd, ← classicalSymbolB_def] at hmain
  rw [hmain, tlP1, blP1, tP1, ite_eq_left hodd, ite_eq_left hodd, partTailCount_one,
    listTailCount_sort_parts_eq]

/-- **Column-by-column table formula for type $C_n$** (`thm:nilp-symbol-table`): for any
symplectic partition `μ : (2 * n).Partition` in $\mathcal{P}_{-1}(2n)$ and any column bound `m`
at least the largest part of `μ`, `μ.classicalSymbolC` equals the column-by-column sum
`tableSymbol` with equal row lengths `(μ.partTailCount 1 + μ.partTailCount 1 % 2) / 2` and type
offset `t = 0`. -/
theorem classicalSymbolC_eq_tableSymbol {n : ℕ} {μ : (2 * n).Partition}
    (hμ : μ.IsOddPartEvenMult) {m : ℕ} (hm : (μ.parts.sort (· ≥ ·)).getD 0 0 ≤ m) :
    μ.classicalSymbolC =
      tableSymbol ((μ.partTailCount 1 + μ.partTailCount 1 % 2) / 2)
        ((μ.partTailCount 1 + μ.partTailCount 1 % 2) / 2) 0 μ.partTailCount m := by
  set l := μ.parts.sort (· ≥ ·)
  have hl : ListIsOddPartEvenMult l := fun k hk ↦ by
    rw [← Multiset.coe_count, Multiset.sort_eq]; exact hμ k hk
  have hmain := (symP1_and_symPm1_eq_tableSymbol m).2 l (list_sort_parts_sortedGE μ)
    (list_sort_parts_pos μ) hm hl
  rw [symPm1, ← classicalSymbolC_def] at hmain
  rw [hmain, tlPm1, partTailCount_one, listTailCount_sort_parts_eq]

/-- **Column-by-column table formula for type $D_n$** (`thm:nilp-symbol-table`): for any
orthogonal partition `μ : (2 * n).Partition` in $\mathcal{P}_1(2n)$ and any column bound `m` at
least the largest part of `μ`, `μ.classicalSymbolD` equals the column-by-column sum `tableSymbol`
with shape `(μ.partTailCount 1 / 2, μ.partTailCount 1 / 2 + 1)` and type offset `t = 1`. -/
theorem classicalSymbolD_eq_tableSymbol {n : ℕ} {μ : (2 * n).Partition}
    (hμ : μ.IsEvenPartEvenMult) {m : ℕ} (hm : (μ.parts.sort (· ≥ ·)).getD 0 0 ≤ m) :
    μ.classicalSymbolD =
      tableSymbol (μ.partTailCount 1 / 2) (μ.partTailCount 1 / 2 + 1) 1 μ.partTailCount m := by
  set l := μ.parts.sort (· ≥ ·)
  have heven : l.length % 2 = 0 := length_sort_parts_even_of_isEvenPartEvenMult μ hμ
  have hl : ListIsEvenPartEvenMult l := fun k hk ↦ by
    rw [← Multiset.coe_count, Multiset.sort_eq]; exact hμ k hk
  have hmain := (symP1_and_symPm1_eq_tableSymbol m).1 l (list_sort_parts_sortedGE μ)
    (list_sort_parts_pos μ) hm hl
  rw [symP1, ite_eq_right (by omega), ← classicalSymbolD_def] at hmain
  rw [hmain, tlP1, blP1, tP1, ite_eq_right (by omega), ite_eq_right (by omega), partTailCount_one,
    listTailCount_sort_parts_eq]
  have hdiv : (l.length + 1) / 2 = l.length / 2 := by omega
  rw [hdiv]

end Nat.Partition
