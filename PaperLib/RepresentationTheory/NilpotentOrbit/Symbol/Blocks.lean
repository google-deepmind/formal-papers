/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.RepresentationTheory.NilpotentOrbit.Symbol.Defs

/-!
# Box-Addition Building Blocks for Classical Lusztig Symbols

This module formalizes elementary box-addition operations on weakly decreasing lists of parts:
adding $2$ to a single part, adding $1$ to two consecutive equal parts, extended $1^{2m}$ blocks,
combined hooks $2 \cdot 1^{2m}$, and rectangles $(2m)^{2r}$. It proves their right-aligned block
formulas on `Nat.Partition.symbolOfList`.

## Main declarations

- **Range and hook addition**: `Nat.Partition.addConstRange`, `Nat.Partition.addConstRange_def`,
  `Nat.Partition.addConstRange_length`, `Nat.Partition.addConstRange_getElem`,
  `Nat.Partition.addConstRange_zero`, `Nat.Partition.addConstRange_add`,
  `Nat.Partition.addConstRange_sortedGE`, `Nat.Partition.addHookBlock`,
  `Nat.Partition.addHookBlock_def`, `Nat.Partition.addHookBlock_length`,
  `Nat.Partition.addHookBlock_getElem`, `Nat.Partition.addHookBlock_sortedGE`.
- **Parity offsets and block composition**: `Nat.Partition.symbolTopOffset`,
  `Nat.Partition.symbolBotOffset`, `Nat.Partition.symbolTopOffset_add_le`,
  `Nat.Partition.symbolBotOffset_add_le`, `Nat.Partition.rightBlock_zipAdd_top_adjacent`,
  `Nat.Partition.rightBlock_zipAdd_bot_adjacent`, `Nat.Partition.rightBlock_zipAdd_both_add_val`.
- **Five building-block symbol rules**: `Nat.Partition.symbolOfList_addTwoAt`,
  `Nat.Partition.symbolOfList_addPairOne`, `Nat.Partition.symbolOfList_addOneEvenBlock`,
  `Nat.Partition.symbolOfList_addHookBlock`, `Nat.Partition.symbolOfList_addRectBlock`,
  `Nat.Partition.symbolOfList_addRectPair`.

## References

* Bao Shou, Qiao Wu, *Construction of the Symbol Invariant of Partition*, arXiv:1708.07090
  (2017) (source licensed under CC0 1.0).
-/

public section

namespace Nat.Partition

/-! ### Internal helpers -/

private lemma getD_eq_getElem_b {l : List ℕ} {i : ℕ} (hi : i < l.length) :
    l.getD i 0 = l[i] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

private lemma getD_eq_zero_of_le_b {l : List ℕ} {i : ℕ} (hi : l.length ≤ i) :
    l.getD i 0 = 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hi]

private lemma getElem_le_of_sortedGE {l : List ℕ} (hsort : l.SortedGE) {a b : ℕ}
    (ha : a < l.length) (hb : b < l.length) (hab : a ≤ b) :
    l[b] ≤ l[a] := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · exact (List.pairwise_iff_getElem.mp hsort.pairwise) a b ha hb hlt

private lemma getD_le_of_sortedGE {l : List ℕ} (hsort : l.SortedGE) {a b : ℕ} (hab : a ≤ b) :
    l.getD b 0 ≤ l.getD a 0 := by
  by_cases hb : b < l.length
  · rw [getD_eq_getElem_b (lt_of_le_of_lt hab hb), getD_eq_getElem_b hb]
    exact getElem_le_of_sortedGE hsort (lt_of_le_of_lt hab hb) hb hab
  · rw [getD_eq_zero_of_le_b (not_lt.mp hb)]
    exact Nat.zero_le _

private lemma le_getElem_of_pairwise_lt {vals : List ℕ} (hstrict : vals.Pairwise (· < ·))
    {k : ℕ} (hk : k < vals.length) :
    k ≤ vals[k] := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have hk' : k < vals.length := by omega
    have hlt := (List.pairwise_iff_getElem.mp hstrict) k (k + 1) hk' hk (by omega)
    have hprev := ih hk'
    omega

private lemma pairwise_strictMono_half_rev_filter_b {xs : List ℕ} (hanti : xs.Pairwise (· > ·))
    (p : ℕ → Bool) (hmod : ∀ x ∈ xs, p x = true → ∀ y ∈ xs, p y = true → x % 2 = y % 2) :
    (((xs.filter p).reverse).map (· / 2)).Pairwise (· < ·) := by
  have hf : (xs.filter p).Pairwise (· > ·) := hanti.filter p
  have hr : (xs.filter p).reverse.Pairwise (· < ·) := by
    rw [List.pairwise_reverse]
    simpa [gt_iff_lt] using hf
  rw [List.pairwise_iff_getElem] at hr ⊢
  intro i j hi hj hij
  rw [List.length_map] at hi hj
  rw [List.getElem_map, List.getElem_map]
  have hlt := hr i j hi hj hij
  have hmi : (xs.filter p).reverse[i] ∈ xs.filter p :=
    List.mem_reverse.mp (List.getElem_mem hi)
  have hmj : (xs.filter p).reverse[j] ∈ xs.filter p :=
    List.mem_reverse.mp (List.getElem_mem hj)
  rw [List.mem_filter] at hmi hmj
  have heq := hmod _ hmi.1 hmi.2 _ hmj.1 hmj.2
  omega

/-! ### 1. Range addition, hook addition, and parity offsets -/

/-- Add `d` to every entry of `l` at 0-based indices `k ∈ [i, i + len)`. -/
@[expose]
def addConstRange (l : List ℕ) (i len d : ℕ) : List ℕ :=
  l.mapIdx fun k x ↦ if i ≤ k ∧ k < i + len then x + d else x

theorem addConstRange_def (l : List ℕ) (i len d : ℕ) :
    addConstRange l i len d = l.mapIdx fun k x ↦ if i ≤ k ∧ k < i + len then x + d else x :=
  rfl

@[simp, grind =]
theorem addConstRange_length (l : List ℕ) (i len d : ℕ) :
    (addConstRange l i len d).length = l.length := by
  simp [addConstRange_def]

@[simp, grind =]
theorem addConstRange_getElem (l : List ℕ) (i len d : ℕ) {k : ℕ} (hk : k < l.length) :
    (addConstRange l i len d)[k]'(by rw [addConstRange_length]; exact hk) =
      if i ≤ k ∧ k < i + len then l[k] + d else l[k] := by
  simp [addConstRange_def]

/-- Totalized lookup on `addConstRange l i len d` with default `0`. -/
theorem addConstRange_getD (l : List ℕ) (i len d k : ℕ) :
    (addConstRange l i len d).getD k 0 =
      if k < l.length then
        if i ≤ k ∧ k < i + len then l.getD k 0 + d else l.getD k 0
      else 0 := by
  by_cases hk : k < l.length
  · rw [getD_eq_getElem_b (by rw [addConstRange_length]; exact hk),
      addConstRange_getElem l i len d hk, getD_eq_getElem_b hk, ite_eq_left hk]
  · rw [getD_eq_zero_of_le_b (by rw [addConstRange_length]; exact not_lt.mp hk), ite_eq_right hk]

@[simp, grind =]
theorem addConstRange_zero (l : List ℕ) (i len : ℕ) :
    addConstRange l i len 0 = l :=
  List.ext_getElem (addConstRange_length l i len 0) fun _ _ hk2 ↦ by
    rw [addConstRange_getElem l i len 0 hk2]; split_ifs <;> simp

@[simp, grind =]
theorem addConstRange_zero_len (l : List ℕ) (i d : ℕ) :
    addConstRange l i 0 d = l :=
  List.ext_getElem (addConstRange_length l i 0 d) fun _ _ hk2 ↦ by
    rw [addConstRange_getElem l i 0 d hk2]; split_ifs <;> omega

/-- Iterated `addConstRange` on the same slice adds the increments. -/
theorem addConstRange_add (l : List ℕ) (i len d₁ d₂ : ℕ) :
    addConstRange (addConstRange l i len d₁) i len d₂ = addConstRange l i len (d₁ + d₂) := by
  apply List.ext_getElem (by simp)
  intro k _ hk2
  rw [addConstRange_length] at hk2
  rw [addConstRange_getElem _ i len d₂ (by rw [addConstRange_length]; exact hk2),
    addConstRange_getElem l i len d₁ hk2, addConstRange_getElem l i len (d₁ + d₂) hk2]
  split_ifs <;> omega

/-- Composing `addConstRange` on adjacent slices merges their lengths. -/
theorem addConstRange_add_len (l : List ℕ) (i len₁ len₂ d : ℕ) :
    addConstRange (addConstRange l i len₁ d) (i + len₁) len₂ d =
      addConstRange l i (len₁ + len₂) d := by
  apply List.ext_getElem (by simp)
  intro k _ hk2
  rw [addConstRange_length] at hk2
  rw [addConstRange_getElem _ (i + len₁) len₂ d (by rw [addConstRange_length]; exact hk2),
    addConstRange_getElem l i len₁ d hk2, addConstRange_getElem l i (len₁ + len₂) d hk2]
  split_ifs <;> omega

/-- Adding `d` to `l` on `[i, i + len)` preserves `SortedGE` whenever `i = 0` or the gap
`l[i - 1] ≥ l[i] + d` holds. -/
theorem addConstRange_sortedGE {l : List ℕ} (hsort : l.SortedGE) (i len d : ℕ)
    (hgap : i = 0 ∨ l.getD i 0 + d ≤ l.getD (i - 1) 0) :
    (addConstRange l i len d).SortedGE := by
  rw [List.sortedGE_iff_pairwise, List.pairwise_iff_getElem]
  intro a b ha hb hab
  rw [addConstRange_length] at ha hb
  rw [addConstRange_getElem l i len d ha, addConstRange_getElem l i len d hb]
  have hle : l[b] ≤ l[a] := getElem_le_of_sortedGE hsort ha hb hab.le
  split_ifs with h1 h2 h2
  · omega
  · omega
  · rcases hgap with rfl | hgap'
    · omega
    · have hbi : l[b] ≤ l.getD i 0 := by
        rw [← getD_eq_getElem_b hb]; exact getD_le_of_sortedGE hsort h2.1
      have hia : l.getD (i - 1) 0 ≤ l[a] := by
        rw [← getD_eq_getElem_b ha]; exact getD_le_of_sortedGE hsort (by omega)
      omega
  · exact hle

/-- Hook block addition $2 \cdot 1^{2m}$ starting at index `i`: adds `2` at `i` and `1` at
`i + 1, ..., i + 2 * m`. -/
@[expose]
def addHookBlock (l : List ℕ) (i m : ℕ) : List ℕ :=
  addConstRange (addConstRange l i (2 * m + 1) 1) i 1 1

theorem addHookBlock_def (l : List ℕ) (i m : ℕ) :
    addHookBlock l i m = addConstRange (addConstRange l i (2 * m + 1) 1) i 1 1 :=
  rfl

@[simp, grind =]
theorem addHookBlock_length (l : List ℕ) (i m : ℕ) :
    (addHookBlock l i m).length = l.length := by
  simp [addHookBlock_def]

/-- Entrywise formula for `addHookBlock l i m`. -/
theorem addHookBlock_getElem (l : List ℕ) (i m : ℕ) {k : ℕ} (hk : k < l.length) :
    (addHookBlock l i m)[k]'(by rw [addHookBlock_length]; exact hk) =
      if k = i then l[k] + 2
      else if i < k ∧ k < i + (2 * m + 1) then l[k] + 1
      else l[k] := by
  simp only [addHookBlock_def, addConstRange_def, List.getElem_mapIdx]
  split_ifs <;> omega

/-- Equivalence between `addHookBlock` and adding `2` at `i` followed by `1` on
`[i + 1, i + 1 + 2 * m)`. -/
theorem addHookBlock_eq_addTwo_addOne (l : List ℕ) (i m : ℕ) :
    addHookBlock l i m = addConstRange (addConstRange l i 1 2) (i + 1) (2 * m) 1 := by
  apply List.ext_getElem (by simp)
  intro k _ hk2
  rw [addConstRange_length, addConstRange_length] at hk2
  rw [addHookBlock_getElem l i m hk2,
    addConstRange_getElem _ (i + 1) (2 * m) 1 (by rw [addConstRange_length]; exact hk2),
    addConstRange_getElem l i 1 2 hk2]
  split_ifs <;> omega

/-- Hook addition preserves `SortedGE` whenever `i = 0` or `l[i - 1] ≥ l[i] + 2`. -/
theorem addHookBlock_sortedGE {l : List ℕ} (hsort : l.SortedGE) (i m : ℕ)
    (hgap : i = 0 ∨ l.getD i 0 + 2 ≤ l.getD (i - 1) 0) :
    (addHookBlock l i m).SortedGE := by
  rw [addHookBlock_eq_addTwo_addOne]
  have h1 : (addConstRange l i 1 2).SortedGE := addConstRange_sortedGE hsort i 1 2 hgap
  by_cases hi0 : i < l.length
  · apply addConstRange_sortedGE h1 (i + 1) (2 * m) 1
    right
    rw [addConstRange_getD, addConstRange_getD, Nat.add_sub_cancel i 1,
      ite_eq_left hi0, ite_eq_left (by omega : i ≤ i ∧ i < i + 1)]
    by_cases hi : i + 1 < l.length
    · rw [ite_eq_left hi, ite_eq_right (by omega : ¬ (i ≤ i + 1 ∧ i + 1 < i + 1)),
        getD_eq_getElem_b hi, getD_eq_getElem_b hi0]
      have hle : l[i + 1] ≤ l[i] := getElem_le_of_sortedGE hsort hi0 hi (by omega)
      omega
    · rw [ite_eq_right hi]; omega
  · have hnoop :
        addConstRange (addConstRange l i 1 2) (i + 1) (2 * m) 1 = addConstRange l i 1 2 :=
      List.ext_getElem (by simp) fun k _ hk2 ↦ by
        rw [addConstRange_length] at hk2
        rw [addConstRange_getElem _ (i + 1) (2 * m) 1 (by rw [addConstRange_length]; exact hk2),
          ite_eq_right (by omega)]
    rw [hnoop]; exact h1

/-- Number of odd entries among the first `i` entries of `shiftedSeq l`, giving the right offset
in `(symbolOfList l).top` for edits at index `i`. -/
@[expose]
def symbolTopOffset (l : List ℕ) (i : ℕ) : ℕ :=
  (((shiftedSeq l).take i).filter fun x ↦ decide (x % 2 = 1)).length

theorem symbolTopOffset_def (l : List ℕ) (i : ℕ) :
    symbolTopOffset l i = (((shiftedSeq l).take i).filter fun x ↦ decide (x % 2 = 1)).length :=
  rfl

/-- Number of even entries among the first `i` entries of `shiftedSeq l`, giving the right offset
in `(symbolOfList l).bot` for edits at index `i`. -/
@[expose]
def symbolBotOffset (l : List ℕ) (i : ℕ) : ℕ :=
  (((shiftedSeq l).take i).filter fun x ↦ decide (x % 2 = 0)).length

theorem symbolBotOffset_def (l : List ℕ) (i : ℕ) :
    symbolBotOffset l i = (((shiftedSeq l).take i).filter fun x ↦ decide (x % 2 = 0)).length :=
  rfl

@[simp, grind =]
theorem symbolTopOffset_zero (l : List ℕ) : symbolTopOffset l 0 = 0 := by
  simp [symbolTopOffset_def]

@[simp, grind =]
theorem symbolBotOffset_zero (l : List ℕ) : symbolBotOffset l 0 = 0 := by
  simp [symbolBotOffset_def]

/-- Decomposition of `(symbolOfList l).top.length` into `symbolTopOffset l i` plus the odd tail
count from index `i`. -/
theorem symbolOfList_top_length_eq_offset_add (l : List ℕ) (i : ℕ) :
    (symbolOfList l).top.length =
      symbolTopOffset l i +
        (((shiftedSeq l).drop i).filter fun x ↦ decide (x % 2 = 1)).length := by
  rw [symbolOfList_top_length, symbolTopOffset_def]
  conv_lhs => rw [← List.take_append_drop i (shiftedSeq l)]
  rw [List.filter_append, List.length_append]

/-- Decomposition of `(symbolOfList l).bot.length` into `symbolBotOffset l i` plus the even tail
count from index `i`. -/
theorem symbolOfList_bot_length_eq_offset_add (l : List ℕ) (i : ℕ) :
    (symbolOfList l).bot.length =
      symbolBotOffset l i +
        (((shiftedSeq l).drop i).filter fun x ↦ decide (x % 2 = 0)).length := by
  rw [symbolOfList_bot_length, symbolBotOffset_def]
  conv_lhs => rw [← List.take_append_drop i (shiftedSeq l)]
  rw [List.filter_append, List.length_append]

/-- `symbolTopOffset l i` never exceeds `(symbolOfList l).top.length`. -/
theorem symbolTopOffset_le (l : List ℕ) (i : ℕ) :
    symbolTopOffset l i ≤ (symbolOfList l).top.length := by
  rw [symbolOfList_top_length_eq_offset_add l i]; exact Nat.le_add_right _ _

/-- `symbolBotOffset l i` never exceeds `(symbolOfList l).bot.length`. -/
theorem symbolBotOffset_le (l : List ℕ) (i : ℕ) :
    symbolBotOffset l i ≤ (symbolOfList l).bot.length := by
  rw [symbolOfList_bot_length_eq_offset_add l i]; exact Nat.le_add_right _ _

/-- Any block width bounded by the count of odd tail entries fits with `symbolTopOffset l i`
inside `(symbolOfList l).top.length`. -/
theorem symbolTopOffset_add_le (l : List ℕ) (i width : ℕ)
    (hw : width ≤ (((shiftedSeq l).drop i).filter fun x ↦ decide (x % 2 = 1)).length) :
    width + symbolTopOffset l i ≤ (symbolOfList l).top.length := by
  rw [symbolOfList_top_length_eq_offset_add l i]; omega

/-- Any block width bounded by the count of even tail entries fits with `symbolBotOffset l i`
inside `(symbolOfList l).bot.length`. -/
theorem symbolBotOffset_add_le (l : List ℕ) (i width : ℕ)
    (hw : width ≤ (((shiftedSeq l).drop i).filter fun x ↦ decide (x % 2 = 0)).length) :
    width + symbolBotOffset l i ≤ (symbolOfList l).bot.length := by
  rw [symbolOfList_bot_length_eq_offset_add l i]; omega

/-- Stepping `symbolTopOffset` from `i` to `i + 1`. -/
theorem symbolTopOffset_succ {l : List ℕ} {i : ℕ} (hi : i < l.length) :
    symbolTopOffset l (i + 1) =
      symbolTopOffset l i +
        if (shiftedSeq l)[i]'(by rw [shiftedSeq_length]; exact hi) % 2 = 1 then 1 else 0 := by
  have his : i < (shiftedSeq l).length := by rw [shiftedSeq_length]; exact hi
  rw [symbolTopOffset_def, symbolTopOffset_def, List.take_add_one,
    List.getElem?_eq_getElem his, Option.toList_some, List.filter_append, List.length_append]
  by_cases hm : (shiftedSeq l)[i]'his % 2 = 1 <;> simp [hm]

/-- Stepping `symbolBotOffset` from `i` to `i + 1`. -/
theorem symbolBotOffset_succ {l : List ℕ} {i : ℕ} (hi : i < l.length) :
    symbolBotOffset l (i + 1) =
      symbolBotOffset l i +
        if (shiftedSeq l)[i]'(by rw [shiftedSeq_length]; exact hi) % 2 = 0 then 1 else 0 := by
  have his : i < (shiftedSeq l).length := by rw [shiftedSeq_length]; exact hi
  rw [symbolBotOffset_def, symbolBotOffset_def, List.take_add_one,
    List.getElem?_eq_getElem his, Option.toList_some, List.filter_append, List.length_append]
  by_cases hm : (shiftedSeq l)[i]'his % 2 = 0 <;> simp [hm]

/-- Sum of `symbolTopOffset` and `symbolBotOffset` at `i` equals `min i l.length`. -/
theorem symbolTopOffset_add_botOffset (l : List ℕ) (i : ℕ) :
    symbolTopOffset l i + symbolBotOffset l i = min i l.length := by
  rw [symbolTopOffset_def, symbolBotOffset_def]
  have hsum : ∀ xs : List ℕ,
      (xs.filter fun x ↦ decide (x % 2 = 1)).length +
        (xs.filter fun x ↦ decide (x % 2 = 0)).length = xs.length := by
    intro xs
    induction xs with
    | nil => simp
    | cons a t ih =>
      simp only [List.filter_cons, List.length_cons]
      rcases Nat.mod_two_eq_zero_or_one a with hm | hm <;> simp [hm] <;> omega
  rw [hsum, List.length_take, shiftedSeq_length]

private lemma shiftedSeq_addConstRange_getElem_eq (l : List ℕ) (i len d : ℕ) {k : ℕ}
    (hk1 : k < (shiftedSeq (addConstRange l i len d)).length) (hk2 : k < l.length) :
    (shiftedSeq (addConstRange l i len d))[k]'hk1 =
      l.length - 1 - k + if i ≤ k ∧ k < i + len then l[k] + d else l[k] := by
  have hk_add : k < (addConstRange l i len d).length := by rw [addConstRange_length]; exact hk2
  have hlen : (addConstRange l i len d).length = l.length := addConstRange_length l i len d
  rw [shiftedSeq_getElem _ hk_add, addConstRange_getElem l i len d hk2, hlen]

private lemma take_shiftedSeq_addConstRange (l : List ℕ) (i len d : ℕ) :
    (shiftedSeq (addConstRange l i len d)).take i = (shiftedSeq l).take i := by
  apply List.ext_getElem (by simp)
  intro k _ hk2
  rw [List.length_take, shiftedSeq_length] at hk2
  have hki : k < i := lt_of_lt_of_le hk2 (Nat.min_le_left i l.length)
  have hkl : k < l.length := lt_of_lt_of_le hk2 (Nat.min_le_right i l.length)
  rw [List.getElem_take, List.getElem_take,
    shiftedSeq_addConstRange_getElem_eq l i len d (by rw [shiftedSeq_length]; simp [hkl]) hkl,
    shiftedSeq_getElem l hkl, ite_eq_right (by omega)]

/-- `addConstRange l i len d` leaves `symbolTopOffset` at `i` unchanged. -/
theorem symbolTopOffset_addConstRange_self (l : List ℕ) (i len d : ℕ) :
    symbolTopOffset (addConstRange l i len d) i = symbolTopOffset l i := by
  rw [symbolTopOffset_def, symbolTopOffset_def, take_shiftedSeq_addConstRange]

/-- `addConstRange l i len d` leaves `symbolBotOffset` at `i` unchanged. -/
theorem symbolBotOffset_addConstRange_self (l : List ℕ) (i len d : ℕ) :
    symbolBotOffset (addConstRange l i len d) i = symbolBotOffset l i := by
  rw [symbolBotOffset_def, symbolBotOffset_def, take_shiftedSeq_addConstRange]

private lemma shiftedSeq_addConstRange_even_map (l : List ℕ) (i len r j : ℕ) :
    ((shiftedSeq (addConstRange l i len (2 * r))).take j).map (· % 2) =
      ((shiftedSeq l).take j).map (· % 2) := by
  apply List.ext_getElem (by simp)
  intro k _ hk2
  rw [List.length_map, List.length_take, shiftedSeq_length] at hk2
  have hkl : k < l.length := lt_of_lt_of_le hk2 (Nat.min_le_right j l.length)
  rw [List.getElem_map, List.getElem_map, List.getElem_take, List.getElem_take,
    shiftedSeq_addConstRange_getElem_eq l i len (2 * r)
      (by rw [shiftedSeq_length]; simp [hkl]) hkl,
    shiftedSeq_getElem l hkl]
  split_ifs <;> omega

private lemma filter_mod_eq_of_map_mod {p : ℕ → Bool} {xs ys : List ℕ}
    (hp : ∀ a b, a % 2 = b % 2 → p a = p b) (hmap : xs.map (· % 2) = ys.map (· % 2)) :
    (xs.filter p).length = (ys.filter p).length := by
  induction xs generalizing ys with
  | nil => cases ys with | nil => rfl | cons _ _ => simp at hmap
  | cons a xs ih =>
    cases ys with
    | nil => simp at hmap
    | cons b ys =>
      simp only [List.map_cons, List.cons.injEq] at hmap
      simp only [List.filter_cons, hp a b hmap.1]
      cases p b <;> simp [ih hmap.2]

/-- Adding an even increment `2 * r` preserves `symbolTopOffset` at every index `j`. -/
theorem symbolTopOffset_addConstRange_even (l : List ℕ) (i len r j : ℕ) :
    symbolTopOffset (addConstRange l i len (2 * r)) j = symbolTopOffset l j := by
  rw [symbolTopOffset_def, symbolTopOffset_def]
  exact filter_mod_eq_of_map_mod (fun a b h ↦ by simp [h])
    (shiftedSeq_addConstRange_even_map l i len r j)

/-- Adding an even increment `2 * r` preserves `symbolBotOffset` at every index `j`. -/
theorem symbolBotOffset_addConstRange_even (l : List ℕ) (i len r j : ℕ) :
    symbolBotOffset (addConstRange l i len (2 * r)) j = symbolBotOffset l j := by
  rw [symbolBotOffset_def, symbolBotOffset_def]
  exact filter_mod_eq_of_map_mod (fun a b h ↦ by simp [h])
    (shiftedSeq_addConstRange_even_map l i len r j)

/-! ### 2. `rightBlock` and `zipAdd` composition helpers -/

/-- Adding two `rightBlock`s of the same width and offset sums their values. -/
theorem rightBlock_zipWith_add_val {len v₁ v₂ w offset : ℕ} (hle : w + offset ≤ len) :
    List.zipWith (· + ·) (rightBlock len v₁ w offset) (rightBlock len v₂ w offset) =
      rightBlock len (v₁ + v₂) w offset := by
  apply List.ext_getElem
  · simp [rightBlock_length hle]
  · intro k hk1 hk2
    rw [rightBlock_length hle] at hk2
    rw [List.getElem_zipWith, rightBlock_getElem hle hk2, rightBlock_getElem hle hk2,
      rightBlock_getElem hle hk2]
    split_ifs <;> omega

/-- Adding two adjacent `rightBlock`s with the same value merges their widths. -/
theorem rightBlock_zipWith_adjacent {len v w₁ w₂ offset : ℕ}
    (hle : w₁ + w₂ + offset ≤ len) :
    List.zipWith (· + ·) (rightBlock len v w₁ offset) (rightBlock len v w₂ (offset + w₁)) =
      rightBlock len v (w₁ + w₂) offset := by
  apply List.ext_getElem
  · simp [rightBlock_length (by omega : w₁ + offset ≤ len),
      rightBlock_length (by omega : w₂ + (offset + w₁) ≤ len),
      rightBlock_length (by omega : w₁ + w₂ + offset ≤ len)]
  · intro k hk1 hk2
    rw [rightBlock_length (by omega : w₁ + w₂ + offset ≤ len)] at hk2
    rw [List.getElem_zipWith, rightBlock_getElem (by omega) hk2,
      rightBlock_getElem (by omega) hk2, rightBlock_getElem (by omega) hk2]
    split_ifs <;> omega

private lemma zipWith_replicate_zero_right (xs : List ℕ) :
    List.zipWith (· + ·) xs (List.replicate xs.length 0) = xs :=
  List.ext_getElem (by simp) fun _ _ _ ↦ by simp

private lemma zipWith_replicate_zero_left (xs : List ℕ) :
    List.zipWith (· + ·) (List.replicate xs.length 0) xs = xs :=
  List.ext_getElem (by simp) fun _ _ _ ↦ by simp

private lemma zipWith_replicate_zero_self (n : ℕ) :
    List.zipWith (· + ·) (List.replicate n 0) (List.replicate n 0) = List.replicate n 0 :=
  List.ext_getElem (by simp) fun _ _ _ ↦ by simp

/-- Composing two adjacent top-row `rightBlock` additions via `ClassicalSymbol.zipAdd`. -/
theorem rightBlock_zipAdd_top_adjacent (s : ClassicalSymbol) {v w₁ w₂ offset : ℕ}
    (hle : w₁ + w₂ + offset ≤ s.top.length) :
    (s.zipAdd ⟨rightBlock s.top.length v w₁ offset, List.replicate s.bot.length 0⟩).zipAdd
        ⟨rightBlock s.top.length v w₂ (offset + w₁), List.replicate s.bot.length 0⟩ =
      s.zipAdd ⟨rightBlock s.top.length v (w₁ + w₂) offset, List.replicate s.bot.length 0⟩ := by
  rw [ClassicalSymbol.zipAdd_assoc]; congr 1
  ext1
  · exact rightBlock_zipWith_adjacent hle
  · exact zipWith_replicate_zero_self _

/-- Composing two adjacent bottom-row `rightBlock` additions via `ClassicalSymbol.zipAdd`. -/
theorem rightBlock_zipAdd_bot_adjacent (s : ClassicalSymbol) {v w₁ w₂ offset : ℕ}
    (hle : w₁ + w₂ + offset ≤ s.bot.length) :
    (s.zipAdd ⟨List.replicate s.top.length 0, rightBlock s.bot.length v w₁ offset⟩).zipAdd
        ⟨List.replicate s.top.length 0, rightBlock s.bot.length v w₂ (offset + w₁)⟩ =
      s.zipAdd ⟨List.replicate s.top.length 0, rightBlock s.bot.length v (w₁ + w₂) offset⟩ := by
  rw [ClassicalSymbol.zipAdd_assoc]; congr 1
  ext1
  · exact zipWith_replicate_zero_self _
  · exact rightBlock_zipWith_adjacent hle

/-- Composing two `rightBlock` additions on the top row with matching width and offset. -/
theorem rightBlock_zipAdd_top_add_val (s : ClassicalSymbol) {v₁ v₂ w offset : ℕ}
    (hle : w + offset ≤ s.top.length) :
    (s.zipAdd ⟨rightBlock s.top.length v₁ w offset, List.replicate s.bot.length 0⟩).zipAdd
        ⟨rightBlock s.top.length v₂ w offset, List.replicate s.bot.length 0⟩ =
      s.zipAdd ⟨rightBlock s.top.length (v₁ + v₂) w offset, List.replicate s.bot.length 0⟩ := by
  rw [ClassicalSymbol.zipAdd_assoc]; congr 1
  ext1
  · exact rightBlock_zipWith_add_val hle
  · exact zipWith_replicate_zero_self _

/-- Composing two `rightBlock` additions on the bottom row with matching width and offset. -/
theorem rightBlock_zipAdd_bot_add_val (s : ClassicalSymbol) {v₁ v₂ w offset : ℕ}
    (hle : w + offset ≤ s.bot.length) :
    (s.zipAdd ⟨List.replicate s.top.length 0, rightBlock s.bot.length v₁ w offset⟩).zipAdd
        ⟨List.replicate s.top.length 0, rightBlock s.bot.length v₂ w offset⟩ =
      s.zipAdd ⟨List.replicate s.top.length 0, rightBlock s.bot.length (v₁ + v₂) w offset⟩ := by
  rw [ClassicalSymbol.zipAdd_assoc]; congr 1
  ext1
  · exact zipWith_replicate_zero_self _
  · exact rightBlock_zipWith_add_val hle

/-- Composing two simultaneous top-and-bottom `rightBlock` additions of matching widths and
offsets. -/
theorem rightBlock_zipAdd_both_add_val (s : ClassicalSymbol) {v₁ v₂ w₁ o₁ w₂ o₂ : ℕ}
    (ht : w₁ + o₁ ≤ s.top.length) (hb : w₂ + o₂ ≤ s.bot.length) :
    (s.zipAdd ⟨rightBlock s.top.length v₁ w₁ o₁, rightBlock s.bot.length v₁ w₂ o₂⟩).zipAdd
        ⟨rightBlock s.top.length v₂ w₁ o₁, rightBlock s.bot.length v₂ w₂ o₂⟩ =
      s.zipAdd ⟨rightBlock s.top.length (v₁ + v₂) w₁ o₁,
        rightBlock s.bot.length (v₁ + v₂) w₂ o₂⟩ := by
  rw [ClassicalSymbol.zipAdd_assoc]; congr 1
  ext1
  · exact rightBlock_zipWith_add_val ht
  · exact rightBlock_zipWith_add_val hb

/-- Merging a top-only `zipAdd` and a bottom-only `zipAdd` into a single `zipAdd`. -/
theorem rightBlock_zipAdd_split_rows (s : ClassicalSymbol) {btop bbot : List ℕ}
    (ht : btop.length = s.top.length) (hb : bbot.length = s.bot.length) :
    (s.zipAdd ⟨btop, List.replicate s.bot.length 0⟩).zipAdd
        ⟨List.replicate s.top.length 0, bbot⟩ =
      s.zipAdd ⟨btop, bbot⟩ := by
  rw [ClassicalSymbol.zipAdd_assoc]; congr 1
  ext1
  · simp only [ClassicalSymbol.zipAdd_top]; rw [← ht]; exact zipWith_replicate_zero_right btop
  · simp only [ClassicalSymbol.zipAdd_bot]; rw [← hb]; exact zipWith_replicate_zero_left bbot

/-! ### 3. Unified `symbolRowOfVals` and descending-block filter helpers -/

private lemma getElem_three_append (A B C : List ℕ) {k : ℕ} (hk : k < (A ++ B ++ C).length) :
    (A ++ B ++ C)[k]'hk =
      if h1 : k < A.length then A[k]'h1
      else if h2 : k < A.length + B.length then
        B[k - A.length]'(by omega)
      else C[k - (A.length + B.length)]'(by simp at hk; omega) := by
  split_ifs with h1 h2
  · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left h1]
  · rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by omega)]
  · rw [List.getElem_append_right (by simp; omega)]
    congr 1
    rw [List.length_append]

private lemma symbolRowOfVals_add_block (R M L : List ℕ) (c : ℕ)
    (hstrict : (R ++ M ++ L).Pairwise (· < ·)) :
    symbolRowOfVals (R ++ M.map (· + c) ++ L) =
      List.zipWith (· + ·) (symbolRowOfVals (R ++ M ++ L))
        (rightBlock (R ++ M ++ L).length c M.length L.length) := by
  have hle : M.length + L.length ≤ (R ++ M ++ L).length := by
    simp only [List.length_append]
    omega
  apply List.ext_getElem
  · simp
  · intro k hk1 hk2
    rw [symbolRowOfVals_length] at hk1
    rw [List.length_zipWith, symbolRowOfVals_length, rightBlock_length hle, min_self] at hk2
    rw [symbolRowOfVals_getElem _ hk1, List.getElem_zipWith, symbolRowOfVals_getElem _ hk2,
      rightBlock_getElem hle hk2]
    have hlen_eq : (R ++ M ++ L).length - L.length - M.length = R.length := by
      simp only [List.length_append]
      omega
    have hlen_eq2 : (R ++ M ++ L).length - L.length = R.length + M.length := by
      simp only [List.length_append]
      omega
    rw [hlen_eq, hlen_eq2]
    have hge := le_getElem_of_pairwise_lt hstrict hk2
    rw [getElem_three_append R M L hk2] at hge ⊢
    rw [getElem_three_append R (M.map (· + c)) L hk1]
    by_cases hkR : k < R.length
    · rw [dite_eq_left hkR, dite_eq_left hkR, ite_eq_right (by omega), Nat.add_zero]
    · rw [dite_eq_right hkR] at hge ⊢
      rw [dite_eq_right hkR]
      by_cases hkM : k < R.length + M.length
      · have hkM' : k < R.length + (M.map (· + c)).length := by simp [hkM]
        rw [dite_eq_left hkM] at hge ⊢
        rw [dite_eq_left hkM', List.getElem_map, ite_eq_left (by omega)]
        omega
      · have hkM' : ¬ k < R.length + (M.map (· + c)).length := by simp [hkM]
        rw [dite_eq_right hkM, dite_eq_right hkM', ite_eq_right (by omega), Nat.add_zero]
        simp only [List.length_map]

private lemma seq_split_slice (seq : List ℕ) (i len : ℕ) :
    seq = seq.take i ++ (seq.drop i).take len ++ seq.drop (i + len) := by
  have h1 : seq.drop i = (seq.drop i).take len ++ (seq.drop i).drop len :=
    (List.take_append_drop len (seq.drop i)).symm
  rw [List.drop_drop] at h1
  conv_lhs => rw [← List.take_append_drop i seq, h1, ← List.append_assoc]

private lemma row_eq_zipWith_of_slice_map (l l' : List ℕ) (i len c w : ℕ) (p : ℕ → Bool)
    (hstrict : ((((shiftedSeq l).filter p).reverse).map (· / 2)).Pairwise (· < ·))
    (hseq' : shiftedSeq l' =
      (shiftedSeq l).take i ++ ((shiftedSeq l').drop i).take len ++ (shiftedSeq l).drop (i + len))
    (hS' : (((((shiftedSeq l').drop i).take len).filter p).reverse).map (· / 2) =
      ((((((shiftedSeq l).drop i).take len).filter p).reverse).map (· / 2)).map (· + c))
    (hw : ((((shiftedSeq l).drop i).take len).filter p).length = w) :
    symbolRowOfVals ((((shiftedSeq l').filter p).reverse).map (· / 2)) =
      List.zipWith (· + ·) (symbolRowOfVals ((((shiftedSeq l).filter p).reverse).map (· / 2)))
        (rightBlock (((shiftedSeq l).filter p).length) c w
          (((shiftedSeq l).take i).filter p).length) := by
  have hsplit := seq_split_slice (shiftedSeq l) i len
  let R := ((((shiftedSeq l).drop (i + len)).filter p).reverse).map (· / 2)
  let M := (((((shiftedSeq l).drop i).take len).filter p).reverse).map (· / 2)
  let L := ((((shiftedSeq l).take i).filter p).reverse).map (· / 2)
  have hvals : (((shiftedSeq l).filter p).reverse).map (· / 2) = R ++ M ++ L := by
    conv_lhs => rw [hsplit]
    rw [List.filter_append, List.filter_append, List.reverse_append, List.reverse_append,
      List.map_append, List.map_append, List.append_assoc]
  have hvals' : (((shiftedSeq l').filter p).reverse).map (· / 2) = R ++ M.map (· + c) ++ L := by
    conv_lhs => rw [hseq']
    rw [List.filter_append, List.filter_append, List.reverse_append, List.reverse_append,
      List.map_append, List.map_append, List.append_assoc, hS']
  have hstrict' : (R ++ M ++ L).Pairwise (· < ·) := by rwa [← hvals]
  have hlen : (R ++ M ++ L).length = ((shiftedSeq l).filter p).length := by
    rw [← hvals, List.length_map, List.length_reverse]
  have hM : M.length = w := by simp [M, hw]
  have hL : L.length = (((shiftedSeq l).take i).filter p).length := by simp [L]
  rw [hvals', symbolRowOfVals_add_block R M L c hstrict', hlen, hM, hL, ← hvals]

private lemma row_eq_self_of_slice_eq (l l' : List ℕ) (i len : ℕ) (p : ℕ → Bool)
    (hseq' : shiftedSeq l' =
      (shiftedSeq l).take i ++ ((shiftedSeq l').drop i).take len ++ (shiftedSeq l).drop (i + len))
    (hS' : (((((shiftedSeq l').drop i).take len).filter p).reverse).map (· / 2) =
      (((((shiftedSeq l).drop i).take len).filter p).reverse).map (· / 2)) :
    symbolRowOfVals ((((shiftedSeq l').filter p).reverse).map (· / 2)) =
      List.zipWith (· + ·) (symbolRowOfVals ((((shiftedSeq l).filter p).reverse).map (· / 2)))
        (List.replicate (((shiftedSeq l).filter p).length) 0) := by
  have hsplit := seq_split_slice (shiftedSeq l) i len
  have heq :
      (((shiftedSeq l').filter p).reverse).map (· / 2) =
        (((shiftedSeq l).filter p).reverse).map (· / 2) := by
    conv_lhs => rw [hseq']
    conv_rhs => rw [hsplit]
    rw [List.filter_append, List.filter_append, List.reverse_append, List.reverse_append,
      List.map_append, List.map_append, hS', List.filter_append, List.filter_append,
      List.reverse_append, List.reverse_append, List.map_append, List.map_append]
  rw [heq]
  have hlen :
      (symbolRowOfVals ((((shiftedSeq l).filter p).reverse).map (· / 2))).length =
        ((shiftedSeq l).filter p).length := by simp
  rw [← hlen, zipWith_replicate_zero_right]

private lemma drop_take_middle (A B C : List ℕ) {i len : ℕ}
    (hA : A.length = i) (hB : B.length = len) :
    ((A ++ B ++ C).drop i).take len = B := by
  apply List.ext_getElem
  · simp [hA, hB]
  · intro k hk1 hk2
    rw [hB] at hk2
    rw [List.getElem_take, List.getElem_drop]
    have hik : i + k < (A ++ B ++ C).length := by simp [hA, hB]; omega
    rw [getElem_three_append A B C hik, dite_eq_right (by omega), dite_eq_left (by omega)]
    congr 1; omega

private lemma shiftedSeq_addConstRange_split (l : List ℕ) (i len d : ℕ)
    (hle : i + len ≤ l.length) :
    shiftedSeq (addConstRange l i len d) =
      (shiftedSeq l).take i ++ (((shiftedSeq l).drop i).take len).map (· + d) ++
        (shiftedSeq l).drop (i + len) := by
  have hlen : (shiftedSeq (addConstRange l i len d)).length = l.length := by
    rw [shiftedSeq_length, addConstRange_length]
  have hlen_rhs :
      ((shiftedSeq l).take i ++ (((shiftedSeq l).drop i).take len).map (· + d) ++
          (shiftedSeq l).drop (i + len)).length = l.length := by
    simp only [List.length_append, List.length_take, List.length_map, List.length_drop,
      shiftedSeq_length]
    omega
  apply List.ext_getElem (by rw [hlen, hlen_rhs])
  intro k hk1 hk2
  have hk_l : k < l.length := by rwa [hlen] at hk1
  rw [shiftedSeq_addConstRange_getElem_eq l i len d hk1 hk_l, getElem_three_append _ _ _ hk2]
  have hlen_take : ((shiftedSeq l).take i).length = i := by
    simp only [List.length_take, shiftedSeq_length]; omega
  have hlen_mid : ((((shiftedSeq l).drop i).take len).map (· + d)).length = len := by
    simp only [List.length_map, List.length_take, List.length_drop, shiftedSeq_length]; omega
  by_cases h1 : k < i
  · have h1' : k < ((shiftedSeq l).take i).length := by omega
    rw [ite_eq_right (by omega), dite_eq_left h1', List.getElem_take, shiftedSeq_getElem l hk_l]
  · have h1' : ¬ k < ((shiftedSeq l).take i).length := by omega
    rw [dite_eq_right h1']
    by_cases h2 : k < i + len
    · have h2' : k < ((shiftedSeq l).take i).length +
          ((((shiftedSeq l).drop i).take len).map (· + d)).length := by omega
      rw [ite_eq_left (by omega), dite_eq_left h2', List.getElem_map, List.getElem_take,
        List.getElem_drop]
      have hk_eq : i + (k - ((shiftedSeq l).take i).length) = k := by omega
      simp only [hk_eq, shiftedSeq_getElem l hk_l]
      omega
    · have h2' : ¬ k < ((shiftedSeq l).take i).length +
          ((((shiftedSeq l).drop i).take len).map (· + d)).length := by omega
      rw [ite_eq_right (by omega), dite_eq_right h2', List.getElem_drop]
      have hk_eq : i + len + (k - (((shiftedSeq l).take i).length +
          ((((shiftedSeq l).drop i).take len).map (· + d)).length)) = k := by omega
      simp only [hk_eq, shiftedSeq_getElem l hk_l]

private lemma slice_addConstRange_eq (l : List ℕ) (i len d : ℕ) (hle : i + len ≤ l.length) :
    ((shiftedSeq (addConstRange l i len d)).drop i).take len =
      (((shiftedSeq l).drop i).take len).map (· + d) := by
  rw [shiftedSeq_addConstRange_split l i len d hle]
  exact drop_take_middle _ _ _
    (by simp only [List.length_take, shiftedSeq_length]; omega)
    (by simp only [List.length_map, List.length_take, List.length_drop, shiftedSeq_length]; omega)

private lemma symbolOfList_odd_strictMono {l : List ℕ} (hsort : l.SortedGE) :
    ((((shiftedSeq l).filter fun x ↦ decide (x % 2 = 1)).reverse).map (· / 2)).Pairwise
      (· < ·) :=
  pairwise_strictMono_half_rev_filter_b (shiftedSeq_strictAnti_of_sortedGE hsort)
    (fun x ↦ decide (x % 2 = 1)) fun x _ hx y _ hy ↦ by simp_all

private lemma symbolOfList_even_strictMono {l : List ℕ} (hsort : l.SortedGE) :
    ((((shiftedSeq l).filter fun x ↦ decide (x % 2 = 0)).reverse).map (· / 2)).Pairwise
      (· < ·) :=
  pairwise_strictMono_half_rev_filter_b (shiftedSeq_strictAnti_of_sortedGE hsort)
    (fun x ↦ decide (x % 2 = 0)) fun x _ hx y _ hy ↦ by simp_all

/-- Descending range `[a + k - 1, ..., a]`. -/
private def descRange (a k : ℕ) : List ℕ :=
  (List.range k).map fun t ↦ a + (k - 1 - t)

private lemma descRange_def (a k : ℕ) :
    descRange a k = (List.range k).map fun t ↦ a + (k - 1 - t) := rfl

private lemma descRange_zero (a : ℕ) : descRange a 0 = [] := rfl

private lemma descRange_length (a k : ℕ) : (descRange a k).length = k := by simp [descRange_def]

private lemma descRange_getElem (a k : ℕ) {t : ℕ} (ht : t < k) :
    (descRange a k)[t]'(by rw [descRange_length]; exact ht) = a + (k - 1 - t) := by
  simp [descRange_def]

private lemma descRange_add_two (a k : ℕ) :
    descRange a (k + 2) = [a + k + 1, a + k] ++ descRange a k := by
  apply List.ext_getElem (by simp [descRange_length])
  intro t ht1 ht2
  rw [descRange_length] at ht1
  rw [descRange_getElem a (k + 2) ht1]
  rcases t with _ | _ | t'
  · simp only [List.cons_append, List.getElem_cons_zero]; omega
  · simp only [List.cons_append, List.getElem_cons_succ, List.getElem_cons_zero]; omega
  · simp only [List.cons_append, List.nil_append, List.getElem_cons_succ]
    rw [descRange_getElem a k (by omega)]; omega

private lemma slice_shiftedSeq_eq_descRange {l : List ℕ} {i len : ℕ}
    (hi : i + len ≤ l.length)
    (heq : ∀ k, i ≤ k → k < i + len → l.getD k 0 = l.getD i 0) :
    ((shiftedSeq l).drop i).take len = descRange (l.length - (i + len) + l.getD i 0) len := by
  have hlen1 : (((shiftedSeq l).drop i).take len).length = len := by
    simp only [List.length_take, List.length_drop, shiftedSeq_length]; omega
  apply List.ext_getElem (by rw [hlen1, descRange_length])
  intro t ht1 ht2
  rw [hlen1] at ht1
  rw [List.getElem_take, List.getElem_drop, shiftedSeq_getElem l (by omega),
    descRange_getElem _ len ht1, ← getD_eq_getElem_b (by omega : i + t < l.length),
    heq (i + t) (by omega) (by omega)]
  omega

private lemma descRange_even_odd_filter_length (a m : ℕ) :
    ((descRange a (2 * m)).filter fun x ↦ decide (x % 2 = 1)).length = m := by
  induction m with
  | zero => simp [descRange_zero]
  | succ m ih =>
    have h2 : 2 * (m + 1) = 2 * m + 2 := by omega
    rw [h2, descRange_add_two, List.filter_append, List.length_append, ih]
    rcases Nat.mod_two_eq_zero_or_one (a + 2 * m) with hm | hm
    · have hm1 : (a + 2 * m + 1) % 2 = 1 := by omega
      have hn : ¬ ((a + 2 * m) % 2 = 1) := by omega
      simp only [List.filter_cons, List.filter_nil, hm1, hn, decide_true, decide_false,
        Bool.false_eq_true, ↓reduceIte, List.length_singleton]
      omega
    · have hn1 : ¬ ((a + 2 * m + 1) % 2 = 1) := by omega
      simp only [List.filter_cons, List.filter_nil, hm, hn1, decide_true, decide_false,
        Bool.false_eq_true, ↓reduceIte, List.length_singleton]
      omega

private lemma descRange_even_even_filter_length (a m : ℕ) :
    ((descRange a (2 * m)).filter fun x ↦ decide (x % 2 = 0)).length = m := by
  induction m with
  | zero => simp [descRange_zero]
  | succ m ih =>
    have h2 : 2 * (m + 1) = 2 * m + 2 := by omega
    rw [h2, descRange_add_two, List.filter_append, List.length_append, ih]
    rcases Nat.mod_two_eq_zero_or_one (a + 2 * m) with hm | hm
    · have hn1 : ¬ ((a + 2 * m + 1) % 2 = 0) := by omega
      simp only [List.filter_cons, List.filter_nil, hm, hn1, decide_true, decide_false,
        Bool.false_eq_true, ↓reduceIte, List.length_singleton]
      omega
    · have hm1 : (a + 2 * m + 1) % 2 = 0 := by omega
      have hn : ¬ ((a + 2 * m) % 2 = 0) := by omega
      simp only [List.filter_cons, List.filter_nil, hm1, hn, decide_true, decide_false,
        Bool.false_eq_true, ↓reduceIte, List.length_singleton]
      omega

private lemma descRange_map_add_one_odd_even_a (a m : ℕ) (ha : a % 2 = 0) :
    ((((descRange a (2 * m)).map (· + 1)).filter fun x ↦ decide (x % 2 = 1)).reverse).map
        (· / 2) =
      (((descRange a (2 * m)).filter fun x ↦ decide (x % 2 = 1)).reverse).map (· / 2) := by
  induction m with
  | zero => simp [descRange_zero]
  | succ m ih =>
    have h2 : 2 * (m + 1) = 2 * m + 2 := by omega
    rw [h2, descRange_add_two, List.map_append, List.filter_append, List.filter_append,
      List.reverse_append, List.reverse_append, List.map_append, List.map_append, ih]
    congr 1
    have hmod1 : (a + 2 * m + 1) % 2 = 1 := by omega
    have hmod2 : (a + 2 * m) % 2 = 0 := by omega
    have hmod3 : (a + 2 * m + 1 + 1) % 2 = 0 := by omega
    simp [hmod1, hmod2, hmod3]

private lemma descRange_map_add_one_even_even_a (a m : ℕ) (ha : a % 2 = 0) :
    ((((descRange a (2 * m)).map (· + 1)).filter fun x ↦ decide (x % 2 = 0)).reverse).map
        (· / 2) =
      ((((descRange a (2 * m)).filter fun x ↦ decide (x % 2 = 0)).reverse).map (· / 2)).map
        (· + 1) := by
  induction m with
  | zero => simp [descRange_zero]
  | succ m ih =>
    have h2 : 2 * (m + 1) = 2 * m + 2 := by omega
    rw [h2, descRange_add_two, List.map_append, List.filter_append, List.filter_append,
      List.reverse_append, List.reverse_append, List.map_append, List.map_append, List.map_append,
      ih]
    congr 1
    have hmod1 : (a + 2 * m + 1) % 2 = 1 := by omega
    have hmod2 : (a + 2 * m) % 2 = 0 := by omega
    have hmod3 : (a + 2 * m + 1 + 1) % 2 = 0 := by omega
    have hdiv : (a + 2 * m + 1 + 1) / 2 = (a + 2 * m) / 2 + 1 := by omega
    simp [hmod1, hmod2, hmod3, hdiv]

private lemma descRange_map_add_one_even_odd_a (a m : ℕ) (ha : a % 2 = 1) :
    ((((descRange a (2 * m)).map (· + 1)).filter fun x ↦ decide (x % 2 = 0)).reverse).map
        (· / 2) =
      (((descRange a (2 * m)).filter fun x ↦ decide (x % 2 = 0)).reverse).map (· / 2) := by
  induction m with
  | zero => simp [descRange_zero]
  | succ m ih =>
    have h2 : 2 * (m + 1) = 2 * m + 2 := by omega
    rw [h2, descRange_add_two, List.map_append, List.filter_append, List.filter_append,
      List.reverse_append, List.reverse_append, List.map_append, List.map_append, ih]
    congr 1
    have hmod1 : (a + 2 * m + 1) % 2 = 0 := by omega
    have hmod2 : (a + 2 * m) % 2 = 1 := by omega
    have hmod3 : (a + 2 * m + 1 + 1) % 2 = 1 := by omega
    simp [hmod1, hmod2, hmod3]

private lemma descRange_map_add_one_odd_odd_a (a m : ℕ) (ha : a % 2 = 1) :
    ((((descRange a (2 * m)).map (· + 1)).filter fun x ↦ decide (x % 2 = 1)).reverse).map
        (· / 2) =
      ((((descRange a (2 * m)).filter fun x ↦ decide (x % 2 = 1)).reverse).map (· / 2)).map
        (· + 1) := by
  induction m with
  | zero => simp [descRange_zero]
  | succ m ih =>
    have h2 : 2 * (m + 1) = 2 * m + 2 := by omega
    rw [h2, descRange_add_two, List.map_append, List.filter_append, List.filter_append,
      List.reverse_append, List.reverse_append, List.map_append, List.map_append, List.map_append,
      ih]
    congr 1
    have hmod1 : (a + 2 * m + 1) % 2 = 0 := by omega
    have hmod2 : (a + 2 * m) % 2 = 1 := by omega
    have hmod3 : (a + 2 * m + 1 + 1) % 2 = 1 := by omega
    have hdiv : (a + 2 * m + 1 + 1) / 2 = (a + 2 * m) / 2 + 1 := by omega
    simp [hmod1, hmod2, hmod3, hdiv]

private lemma map_add_even_half_rev_filter (xs : List ℕ) (p : ℕ → Bool)
    (hp : ∀ a b, a % 2 = b % 2 → p a = p b) (r : ℕ) :
    ((((xs.map (· + 2 * r)).filter p).reverse).map (· / 2)) =
      (((xs.filter p).reverse).map (· / 2)).map (· + r) := by
  induction xs with
  | nil => simp
  | cons a t ih =>
    have hpa : p (a + 2 * r) = p a := hp (a + 2 * r) a (by omega)
    rw [List.map_cons, List.filter_cons, List.filter_cons, hpa]
    cases p a with
    | false =>
      simpa using ih
    | true =>
      have hdiv : (a + 2 * r) / 2 = a / 2 + r := by omega
      simp [ih, hdiv]

/-- When `(shiftedSeq l)[i]` is odd, a block of width `1` at `symbolTopOffset l i` fits in
`(symbolOfList l).top`. -/
theorem symbolTopOffset_add_one_le_of_odd {l : List ℕ} {i : ℕ} (hi : i < l.length)
    (hodd : (shiftedSeq l)[i]'(by rw [shiftedSeq_length]; exact hi) % 2 = 1) :
    1 + symbolTopOffset l i ≤ (symbolOfList l).top.length := by
  apply symbolTopOffset_add_le
  have his : i < (shiftedSeq l).length := by rw [shiftedSeq_length]; exact hi
  rw [List.drop_eq_getElem_cons his, List.filter_cons]; simp [hodd]

/-- When `(shiftedSeq l)[i]` is even, a block of width `1` at `symbolBotOffset l i` fits in
`(symbolOfList l).bot`. -/
theorem symbolBotOffset_add_one_le_of_even {l : List ℕ} {i : ℕ} (hi : i < l.length)
    (heven : (shiftedSeq l)[i]'(by rw [shiftedSeq_length]; exact hi) % 2 = 0) :
    1 + symbolBotOffset l i ≤ (symbolOfList l).bot.length := by
  apply symbolBotOffset_add_le
  have his : i < (shiftedSeq l).length := by rw [shiftedSeq_length]; exact hi
  rw [List.drop_eq_getElem_cons his, List.filter_cons]; simp [heven]

/-- On `2 * m` equal consecutive parts starting at `i`, a block of width `m` at
`symbolTopOffset l i` fits in `(symbolOfList l).top`. -/
theorem symbolTopOffset_add_le_of_const {l : List ℕ} {i m : ℕ} (hi : i + 2 * m ≤ l.length)
    (heq : ∀ k, i ≤ k → k < i + 2 * m → l.getD k 0 = l.getD i 0) :
    m + symbolTopOffset l i ≤ (symbolOfList l).top.length := by
  apply symbolTopOffset_add_le
  have hsub :
      ((((shiftedSeq l).drop i).take (2 * m)).filter fun x ↦ decide (x % 2 = 1)).length ≤
        (((shiftedSeq l).drop i).filter fun x ↦ decide (x % 2 = 1)).length :=
    ((List.take_sublist (2 * m) ((shiftedSeq l).drop i)).filter _).length_le
  rw [slice_shiftedSeq_eq_descRange hi heq, descRange_even_odd_filter_length] at hsub
  exact hsub

/-- On `2 * m` equal consecutive parts starting at `i`, a block of width `m` at
`symbolBotOffset l i` fits in `(symbolOfList l).bot`. -/
theorem symbolBotOffset_add_le_of_const {l : List ℕ} {i m : ℕ} (hi : i + 2 * m ≤ l.length)
    (heq : ∀ k, i ≤ k → k < i + 2 * m → l.getD k 0 = l.getD i 0) :
    m + symbolBotOffset l i ≤ (symbolOfList l).bot.length := by
  apply symbolBotOffset_add_le
  have hsub :
      ((((shiftedSeq l).drop i).take (2 * m)).filter fun x ↦ decide (x % 2 = 0)).length ≤
        (((shiftedSeq l).drop i).filter fun x ↦ decide (x % 2 = 0)).length :=
    ((List.take_sublist (2 * m) ((shiftedSeq l).drop i)).filter _).length_le
  rw [slice_shiftedSeq_eq_descRange hi heq, descRange_even_even_filter_length] at hsub
  exact hsub

/-! ### 4. Five building-block symbol rules -/

/-- Adding `2` to `l[i]` when `(shiftedSeq l)[i]` is odd increments the top-row entry at
`symbolTopOffset l i` by `1` and leaves the bottom row unchanged. -/
theorem symbolOfList_addTwoAt_odd {l : List ℕ} (hsort : l.SortedGE) {i : ℕ} (hi : i < l.length)
    (hodd : (shiftedSeq l)[i]'(by rw [shiftedSeq_length]; exact hi) % 2 = 1) :
    symbolOfList (addConstRange l i 1 2) =
      (symbolOfList l).zipAdd
        ⟨rightBlock (symbolOfList l).top.length 1 1 (symbolTopOffset l i),
         List.replicate (symbolOfList l).bot.length 0⟩ := by
  have hi1 : i + 1 ≤ l.length := by omega
  have his : i < (shiftedSeq l).length := by rw [shiftedSeq_length]; exact hi
  have hslice : ((shiftedSeq l).drop i).take 1 = [(shiftedSeq l)[i]'his] := by
    rw [List.drop_eq_getElem_cons his, List.take_succ_cons, List.take_zero]
  have hsplit' :
      shiftedSeq (addConstRange l i 1 2) =
        (shiftedSeq l).take i ++ ((shiftedSeq (addConstRange l i 1 2)).drop i).take 1 ++
          (shiftedSeq l).drop (i + 1) := by
    rw [slice_addConstRange_eq l i 1 2 hi1]
    exact shiftedSeq_addConstRange_split l i 1 2 hi1
  ext1
  · rw [ClassicalSymbol.zipAdd_top, symbolOfList_top_length, symbolTopOffset_def]
    simp only [symbolOfList_def]
    refine row_eq_zipWith_of_slice_map l (addConstRange l i 1 2) i 1 1 1
      (fun x ↦ decide (x % 2 = 1)) (symbolOfList_odd_strictMono hsort) hsplit' ?_ ?_
    · rw [slice_addConstRange_eq l i 1 2 hi1, hslice]
      have hdiv : ((shiftedSeq l)[i]'his + 2) / 2 = (shiftedSeq l)[i]'his / 2 + 1 := by omega
      have hmod : ((shiftedSeq l)[i]'his + 2) % 2 = 1 := by omega
      simp [hodd, hmod, hdiv]
    · rw [hslice]; simp [hodd]
  · rw [ClassicalSymbol.zipAdd_bot, symbolOfList_bot_length]
    simp only [symbolOfList_def]
    refine row_eq_self_of_slice_eq l (addConstRange l i 1 2) i 1
      (fun x ↦ decide (x % 2 = 0)) hsplit' ?_
    rw [slice_addConstRange_eq l i 1 2 hi1, hslice]
    have hn0 : ¬ ((shiftedSeq l)[i]'his % 2 = 0) := by omega
    have hn2 : ¬ (((shiftedSeq l)[i]'his + 2) % 2 = 0) := by omega
    simp only [List.map_cons, List.map_nil, List.filter_cons, List.filter_nil,
      hn0, hn2, decide_false, Bool.false_eq_true, ↓reduceIte]

/-- Adding `2` to `l[i]` when `(shiftedSeq l)[i]` is even increments the bottom-row entry at
`symbolBotOffset l i` by `1` and leaves the top row unchanged. -/
theorem symbolOfList_addTwoAt_even {l : List ℕ} (hsort : l.SortedGE) {i : ℕ} (hi : i < l.length)
    (heven : (shiftedSeq l)[i]'(by rw [shiftedSeq_length]; exact hi) % 2 = 0) :
    symbolOfList (addConstRange l i 1 2) =
      (symbolOfList l).zipAdd
        ⟨List.replicate (symbolOfList l).top.length 0,
         rightBlock (symbolOfList l).bot.length 1 1 (symbolBotOffset l i)⟩ := by
  have hi1 : i + 1 ≤ l.length := by omega
  have his : i < (shiftedSeq l).length := by rw [shiftedSeq_length]; exact hi
  have hslice : ((shiftedSeq l).drop i).take 1 = [(shiftedSeq l)[i]'his] := by
    rw [List.drop_eq_getElem_cons his, List.take_succ_cons, List.take_zero]
  have hsplit' :
      shiftedSeq (addConstRange l i 1 2) =
        (shiftedSeq l).take i ++ ((shiftedSeq (addConstRange l i 1 2)).drop i).take 1 ++
          (shiftedSeq l).drop (i + 1) := by
    rw [slice_addConstRange_eq l i 1 2 hi1]
    exact shiftedSeq_addConstRange_split l i 1 2 hi1
  ext1
  · rw [ClassicalSymbol.zipAdd_top, symbolOfList_top_length]
    simp only [symbolOfList_def]
    refine row_eq_self_of_slice_eq l (addConstRange l i 1 2) i 1
      (fun x ↦ decide (x % 2 = 1)) hsplit' ?_
    rw [slice_addConstRange_eq l i 1 2 hi1, hslice]
    have hn0 : ¬ ((shiftedSeq l)[i]'his % 2 = 1) := by omega
    have hn2 : ¬ (((shiftedSeq l)[i]'his + 2) % 2 = 1) := by omega
    simp only [List.map_cons, List.map_nil, List.filter_cons, List.filter_nil,
      hn0, hn2, decide_false, Bool.false_eq_true, ↓reduceIte]
  · rw [ClassicalSymbol.zipAdd_bot, symbolOfList_bot_length, symbolBotOffset_def]
    simp only [symbolOfList_def]
    refine row_eq_zipWith_of_slice_map l (addConstRange l i 1 2) i 1 1 1
      (fun x ↦ decide (x % 2 = 0)) (symbolOfList_even_strictMono hsort) hsplit' ?_ ?_
    · rw [slice_addConstRange_eq l i 1 2 hi1, hslice]
      have hdiv : ((shiftedSeq l)[i]'his + 2) / 2 = (shiftedSeq l)[i]'his / 2 + 1 := by omega
      have hmod : ((shiftedSeq l)[i]'his + 2) % 2 = 0 := by omega
      simp [heven, hmod, hdiv]
    · rw [hslice]; simp [heven]

/-- Adding `2` to `l[i]` increments the single entry of `symbolOfList l` corresponding to
`(shiftedSeq l)[i]` by `1` (on `top` if odd, on `bot` if even) while leaving all other entries
unchanged. -/
theorem symbolOfList_addTwoAt {l : List ℕ} (hsort : l.SortedGE) {i : ℕ} (hi : i < l.length) :
    symbolOfList (addConstRange l i 1 2) =
      if (shiftedSeq l)[i]'(by rw [shiftedSeq_length]; exact hi) % 2 = 1 then
        (symbolOfList l).zipAdd
          ⟨rightBlock (symbolOfList l).top.length 1 1 (symbolTopOffset l i),
           List.replicate (symbolOfList l).bot.length 0⟩
      else
        (symbolOfList l).zipAdd
          ⟨List.replicate (symbolOfList l).top.length 0,
           rightBlock (symbolOfList l).bot.length 1 1 (symbolBotOffset l i)⟩ := by
  rcases Nat.mod_two_eq_zero_or_one ((shiftedSeq l)[i]'(by rw [shiftedSeq_length]; exact hi)) with
    hm | hm
  · rw [ite_eq_right (by omega)]; exact symbolOfList_addTwoAt_even hsort hi hm
  · rw [ite_eq_left hm]; exact symbolOfList_addTwoAt_odd hsort hi hm

/-- Adding `1` to `2 * m` equal parts starting at `i` (a $1^{2m}$ block) when
`(shiftedSeq l).getD i 0` is odd increments `m` bottom entries at offset `symbolBotOffset l i` by
`1` and leaves the top row unchanged. -/
theorem symbolOfList_addOneEvenBlock_odd {l : List ℕ} (hsort : l.SortedGE) {i m : ℕ}
    (hi : i + 2 * m ≤ l.length)
    (heq : ∀ k, i ≤ k → k < i + 2 * m → l.getD k 0 = l.getD i 0)
    (hodd : (shiftedSeq l).getD i 0 % 2 = 1) :
    symbolOfList (addConstRange l i (2 * m) 1) =
      (symbolOfList l).zipAdd
        ⟨List.replicate (symbolOfList l).top.length 0,
         rightBlock (symbolOfList l).bot.length 1 m (symbolBotOffset l i)⟩ := by
  rcases m with _ | m
  · simp only [Nat.mul_zero, addConstRange_zero_len]
    symm
    rw [rightBlock_zero_width _ 1 _ (symbolBotOffset_le l i)]
    exact ClassicalSymbol.zipAdd_zeroShape_right rfl rfl
  · have hi_lt : i < l.length := by omega
    have his : i < (shiftedSeq l).length := by rw [shiftedSeq_length]; exact hi_lt
    let a := l.length - (i + 2 * (m + 1)) + l.getD i 0
    have ha_even : a % 2 = 0 := by
      have hsi : (shiftedSeq l).getD i 0 = (shiftedSeq l)[i]'his := getD_eq_getElem_b his
      rw [hsi, shiftedSeq_getElem l hi_lt, ← getD_eq_getElem_b hi_lt] at hodd
      dsimp only [a]; omega
    have hslice := slice_shiftedSeq_eq_descRange hi heq
    change ((shiftedSeq l).drop i).take (2 * (m + 1)) = descRange a (2 * (m + 1)) at hslice
    have hsplit' :
        shiftedSeq (addConstRange l i (2 * (m + 1)) 1) =
          (shiftedSeq l).take i ++
            ((shiftedSeq (addConstRange l i (2 * (m + 1)) 1)).drop i).take (2 * (m + 1)) ++
            (shiftedSeq l).drop (i + 2 * (m + 1)) := by
      rw [slice_addConstRange_eq l i (2 * (m + 1)) 1 hi]
      exact shiftedSeq_addConstRange_split l i (2 * (m + 1)) 1 hi
    ext1
    · rw [ClassicalSymbol.zipAdd_top, symbolOfList_top_length]
      simp only [symbolOfList_def]
      refine row_eq_self_of_slice_eq l (addConstRange l i (2 * (m + 1)) 1) i (2 * (m + 1))
        (fun x ↦ decide (x % 2 = 1)) hsplit' ?_
      rw [slice_addConstRange_eq l i (2 * (m + 1)) 1 hi, hslice]
      exact descRange_map_add_one_odd_even_a a (m + 1) ha_even
    · rw [ClassicalSymbol.zipAdd_bot, symbolOfList_bot_length, symbolBotOffset_def]
      simp only [symbolOfList_def]
      refine row_eq_zipWith_of_slice_map l (addConstRange l i (2 * (m + 1)) 1) i (2 * (m + 1)) 1
        (m + 1) (fun x ↦ decide (x % 2 = 0)) (symbolOfList_even_strictMono hsort) hsplit'
        ?_ ?_
      · rw [slice_addConstRange_eq l i (2 * (m + 1)) 1 hi, hslice]
        exact descRange_map_add_one_even_even_a a (m + 1) ha_even
      · rw [hslice]; exact descRange_even_even_filter_length a (m + 1)

/-- **Extended Rule B** ($1^{2m}$, even start): adding `1` to `2 * m` equal parts starting at `i`
when `(shiftedSeq l).getD i 0` is even increments `m` top entries at offset `symbolTopOffset l i`
by `1` and leaves the bottom row unchanged. -/
theorem symbolOfList_addOneEvenBlock_even {l : List ℕ} (hsort : l.SortedGE) {i m : ℕ}
    (hi : i + 2 * m ≤ l.length)
    (heq : ∀ k, i ≤ k → k < i + 2 * m → l.getD k 0 = l.getD i 0)
    (heven : (shiftedSeq l).getD i 0 % 2 = 0) :
    symbolOfList (addConstRange l i (2 * m) 1) =
      (symbolOfList l).zipAdd
        ⟨rightBlock (symbolOfList l).top.length 1 m (symbolTopOffset l i),
         List.replicate (symbolOfList l).bot.length 0⟩ := by
  rcases m with _ | m
  · simp only [Nat.mul_zero, addConstRange_zero_len]
    symm
    rw [rightBlock_zero_width _ 1 _ (symbolTopOffset_le l i)]
    exact ClassicalSymbol.zipAdd_zeroShape_right rfl rfl
  · have hi_lt : i < l.length := by omega
    have his : i < (shiftedSeq l).length := by rw [shiftedSeq_length]; exact hi_lt
    let a := l.length - (i + 2 * (m + 1)) + l.getD i 0
    have ha_odd : a % 2 = 1 := by
      have hsi : (shiftedSeq l).getD i 0 = (shiftedSeq l)[i]'his := getD_eq_getElem_b his
      rw [hsi, shiftedSeq_getElem l hi_lt, ← getD_eq_getElem_b hi_lt] at heven
      dsimp only [a]; omega
    have hslice := slice_shiftedSeq_eq_descRange hi heq
    change ((shiftedSeq l).drop i).take (2 * (m + 1)) = descRange a (2 * (m + 1)) at hslice
    have hsplit' :
        shiftedSeq (addConstRange l i (2 * (m + 1)) 1) =
          (shiftedSeq l).take i ++
            ((shiftedSeq (addConstRange l i (2 * (m + 1)) 1)).drop i).take (2 * (m + 1)) ++
            (shiftedSeq l).drop (i + 2 * (m + 1)) := by
      rw [slice_addConstRange_eq l i (2 * (m + 1)) 1 hi]
      exact shiftedSeq_addConstRange_split l i (2 * (m + 1)) 1 hi
    ext1
    · rw [ClassicalSymbol.zipAdd_top, symbolOfList_top_length, symbolTopOffset_def]
      simp only [symbolOfList_def]
      refine row_eq_zipWith_of_slice_map l (addConstRange l i (2 * (m + 1)) 1) i (2 * (m + 1)) 1
        (m + 1) (fun x ↦ decide (x % 2 = 1)) (symbolOfList_odd_strictMono hsort) hsplit'
        ?_ ?_
      · rw [slice_addConstRange_eq l i (2 * (m + 1)) 1 hi, hslice]
        exact descRange_map_add_one_odd_odd_a a (m + 1) ha_odd
      · rw [hslice]; exact descRange_even_odd_filter_length a (m + 1)
    · rw [ClassicalSymbol.zipAdd_bot, symbolOfList_bot_length]
      simp only [symbolOfList_def]
      refine row_eq_self_of_slice_eq l (addConstRange l i (2 * (m + 1)) 1) i (2 * (m + 1))
        (fun x ↦ decide (x % 2 = 0)) hsplit' ?_
      rw [slice_addConstRange_eq l i (2 * (m + 1)) 1 hi, hslice]
      exact descRange_map_add_one_even_odd_a a (m + 1) ha_odd

/-- **Extended Rule B** ($1^{2m}$): adding `1` to `2 * m` equal consecutive parts increments `m`
bottom entries by `1` if `(shiftedSeq l).getD i 0` is odd, or `m` top entries by `1` if
`(shiftedSeq l).getD i 0` is even. -/
theorem symbolOfList_addOneEvenBlock {l : List ℕ} (hsort : l.SortedGE) {i m : ℕ}
    (hi : i + 2 * m ≤ l.length)
    (heq : ∀ k, i ≤ k → k < i + 2 * m → l.getD k 0 = l.getD i 0) :
    symbolOfList (addConstRange l i (2 * m) 1) =
      if (shiftedSeq l).getD i 0 % 2 = 1 then
        (symbolOfList l).zipAdd
          ⟨List.replicate (symbolOfList l).top.length 0,
           rightBlock (symbolOfList l).bot.length 1 m (symbolBotOffset l i)⟩
      else
        (symbolOfList l).zipAdd
          ⟨rightBlock (symbolOfList l).top.length 1 m (symbolTopOffset l i),
           List.replicate (symbolOfList l).bot.length 0⟩ := by
  rcases Nat.mod_two_eq_zero_or_one ((shiftedSeq l).getD i 0) with hm | hm
  · rw [ite_eq_right (by omega)]; exact symbolOfList_addOneEvenBlock_even hsort hi heq hm
  · rw [ite_eq_left hm]; exact symbolOfList_addOneEvenBlock_odd hsort hi heq hm

/-- **Rule B**: adding `1` to an equal pair `l[i] = l[i + 1]` increments the bottom-row entry at
`symbolBotOffset l i` by `1` if `(shiftedSeq l)[i]` is odd, or the top-row entry at
`symbolTopOffset l i` by `1` if `(shiftedSeq l)[i]` is even. -/
theorem symbolOfList_addPairOne {l : List ℕ} (hsort : l.SortedGE) {i : ℕ}
    (hi : i + 1 < l.length) (heq : l[i] = l[i + 1]) :
    symbolOfList (addConstRange l i 2 1) =
      if (shiftedSeq l)[i]'(by rw [shiftedSeq_length]; omega) % 2 = 1 then
        (symbolOfList l).zipAdd
          ⟨List.replicate (symbolOfList l).top.length 0,
           rightBlock (symbolOfList l).bot.length 1 1 (symbolBotOffset l i)⟩
      else
        (symbolOfList l).zipAdd
          ⟨rightBlock (symbolOfList l).top.length 1 1 (symbolTopOffset l i),
           List.replicate (symbolOfList l).bot.length 0⟩ := by
  have hi2 : i + 2 * 1 ≤ l.length := by omega
  have heq' : ∀ k, i ≤ k → k < i + 2 * 1 → l.getD k 0 = l.getD i 0 := by
    intro k hk1 hk2
    rcases (show k = i ∨ k = i + 1 by omega) with rfl | rfl
    · rfl
    · rw [getD_eq_getElem_b (by omega), getD_eq_getElem_b (by omega), heq]
  have his : i < (shiftedSeq l).length := by rw [shiftedSeq_length]; omega
  simpa only [Nat.mul_one, getD_eq_getElem_b his] using
    symbolOfList_addOneEvenBlock hsort hi2 heq'

private lemma shiftedSeq_addHookBlock_split (l : List ℕ) (i m : ℕ)
    (hi : i + (2 * m + 1) ≤ l.length)
    (heq : ∀ k, i ≤ k → k < i + (2 * m + 1) → l.getD k 0 = l.getD i 0) :
    let a := l.length - (i + (2 * m + 1)) + l.getD i 0
    shiftedSeq (addHookBlock l i m) =
      (shiftedSeq l).take i ++
        ((a + 2 * m + 2) :: (descRange a (2 * m)).map (· + 1)) ++
        (shiftedSeq l).drop (i + (2 * m + 1)) := by
  intro a
  have hlen1 : (shiftedSeq (addHookBlock l i m)).length = l.length := by
    rw [shiftedSeq_length, addHookBlock_length]
  have hlen2 :
      ((shiftedSeq l).take i ++ ((a + 2 * m + 2) :: (descRange a (2 * m)).map (· + 1)) ++
          (shiftedSeq l).drop (i + (2 * m + 1))).length = l.length := by
    simp only [List.length_append, List.length_take, List.length_cons, List.length_map,
      descRange_length, List.length_drop, shiftedSeq_length]
    omega
  apply List.ext_getElem (by rw [hlen1, hlen2])
  intro k hk1 hk2
  have hk_l : k < l.length := by rwa [hlen1] at hk1
  have hk_hb : k < (addHookBlock l i m).length := by rw [addHookBlock_length]; exact hk_l
  rw [shiftedSeq_getElem _ hk_hb]
  have hlen_hb : (addHookBlock l i m).length = l.length := addHookBlock_length l i m
  have hlhs :
      (addHookBlock l i m).length - 1 - k + (addHookBlock l i m)[k]'hk_hb =
        l.length - 1 - k +
          (if k = i then l[k] + 2
           else if i < k ∧ k < i + (2 * m + 1) then l[k] + 1
           else l[k]) := by
    rw [addHookBlock_getElem l i m hk_l, hlen_hb]
  rw [hlhs, getElem_three_append _ _ _ hk2]
  have hlen_take : ((shiftedSeq l).take i).length = i := by
    simp only [List.length_take, shiftedSeq_length]; omega
  have hlen_mid : ((a + 2 * m + 2) :: (descRange a (2 * m)).map (· + 1)).length = 2 * m + 1 := by
    simp [descRange_length]
  by_cases h1 : k < i
  · have h1' : k < ((shiftedSeq l).take i).length := by omega
    rw [ite_eq_right (by omega), ite_eq_right (by omega), dite_eq_left h1', List.getElem_take,
      shiftedSeq_getElem l hk_l]
  · have h1' : ¬ k < ((shiftedSeq l).take i).length := by omega
    rw [dite_eq_right h1']
    by_cases h2 : k = i
    · subst h2
      have h2' : k < ((shiftedSeq l).take k).length +
          ((a + 2 * m + 2) :: (descRange a (2 * m)).map (· + 1)).length := by omega
      rw [ite_eq_left rfl, dite_eq_left h2']
      have hk0 : k - ((shiftedSeq l).take k).length = 0 := by omega
      simp only [hk0, List.getElem_cons_zero]
      rw [← getD_eq_getElem_b hk_l]; dsimp only [a]; omega
    · by_cases h3 : k < i + (2 * m + 1)
      · have h3' : k < ((shiftedSeq l).take i).length +
            ((a + 2 * m + 2) :: (descRange a (2 * m)).map (· + 1)).length := by omega
        rw [ite_eq_right h2, ite_eq_left (by omega), dite_eq_left h3']
        have hpos : k - ((shiftedSeq l).take i).length = (k - i - 1) + 1 := by omega
        simp only [hpos, List.getElem_cons_succ, List.getElem_map]
        rw [descRange_getElem a (2 * m) (by omega), ← getD_eq_getElem_b hk_l, heq k (by omega) h3]
        dsimp only [a]; omega
      · have h3' : ¬ k < ((shiftedSeq l).take i).length +
            ((a + 2 * m + 2) :: (descRange a (2 * m)).map (· + 1)).length := by omega
        rw [ite_eq_right h2, ite_eq_right (by omega), dite_eq_right h3', List.getElem_drop]
        have hk_eq : i + (2 * m + 1) + (k - (((shiftedSeq l).take i).length +
            ((a + 2 * m + 2) :: (descRange a (2 * m)).map (· + 1)).length)) = k := by omega
        simp only [hk_eq, shiftedSeq_getElem l hk_l]

private lemma slice_addHookBlock_eq (l : List ℕ) (i m : ℕ)
    (hi : i + (2 * m + 1) ≤ l.length)
    (heq : ∀ k, i ≤ k → k < i + (2 * m + 1) → l.getD k 0 = l.getD i 0) :
    let a := l.length - (i + (2 * m + 1)) + l.getD i 0
    ((shiftedSeq (addHookBlock l i m)).drop i).take (2 * m + 1) =
      (a + 2 * m + 2) :: (descRange a (2 * m)).map (· + 1) := by
  intro a
  have h1 := shiftedSeq_addHookBlock_split l i m hi heq
  change shiftedSeq (addHookBlock l i m) =
    (shiftedSeq l).take i ++ ((a + 2 * m + 2) :: (descRange a (2 * m)).map (· + 1)) ++
      (shiftedSeq l).drop (i + (2 * m + 1)) at h1
  rw [h1]
  exact drop_take_middle _ _ _
    (by simp only [List.length_take, shiftedSeq_length]; omega)
    (by simp [descRange_length])

private lemma slice_shiftedSeq_hook_eq (l : List ℕ) (i m : ℕ)
    (hi : i + (2 * m + 1) ≤ l.length)
    (heq : ∀ k, i ≤ k → k < i + (2 * m + 1) → l.getD k 0 = l.getD i 0) :
    let a := l.length - (i + (2 * m + 1)) + l.getD i 0
    ((shiftedSeq l).drop i).take (2 * m + 1) = (a + 2 * m) :: descRange a (2 * m) := by
  intro a
  have hs := slice_shiftedSeq_eq_descRange hi heq
  change ((shiftedSeq l).drop i).take (2 * m + 1) = descRange a (2 * m + 1) at hs
  rw [hs]
  apply List.ext_getElem (by simp [descRange_length])
  intro t ht1 _
  rw [descRange_length] at ht1
  rw [descRange_getElem a (2 * m + 1) ht1]
  rcases t with _ | t'
  · simp only [List.getElem_cons_zero]; omega
  · simp only [List.getElem_cons_succ]; rw [descRange_getElem a (2 * m) (by omega)]; omega

/-- **Combined hook $2 \cdot 1^{2m}$** (odd start): applying `addHookBlock l i m` to `2 * m + 1`
equal parts starting at `i` when `(shiftedSeq l).getD i 0` is odd increments `m + 1` top entries
at `symbolTopOffset l i` by `1` and leaves `bot` unchanged. -/
theorem symbolOfList_addHookBlock_odd {l : List ℕ} (hsort : l.SortedGE) {i m : ℕ}
    (hi : i + (2 * m + 1) ≤ l.length)
    (heq : ∀ k, i ≤ k → k < i + (2 * m + 1) → l.getD k 0 = l.getD i 0)
    (hodd : (shiftedSeq l).getD i 0 % 2 = 1) :
    symbolOfList (addHookBlock l i m) =
      (symbolOfList l).zipAdd
        ⟨rightBlock (symbolOfList l).top.length 1 (m + 1) (symbolTopOffset l i),
         List.replicate (symbolOfList l).bot.length 0⟩ := by
  have hi_lt : i < l.length := by omega
  have his : i < (shiftedSeq l).length := by rw [shiftedSeq_length]; exact hi_lt
  let a := l.length - (i + (2 * m + 1)) + l.getD i 0
  have ha_odd : a % 2 = 1 := by
    have hsi : (shiftedSeq l).getD i 0 = (shiftedSeq l)[i]'his := getD_eq_getElem_b his
    rw [hsi, shiftedSeq_getElem l hi_lt, ← getD_eq_getElem_b hi_lt] at hodd
    dsimp only [a]; omega
  have hslice := slice_shiftedSeq_hook_eq l i m hi heq
  have hslice' := slice_addHookBlock_eq l i m hi heq
  change ((shiftedSeq l).drop i).take (2 * m + 1) = (a + 2 * m) :: descRange a (2 * m) at hslice
  change ((shiftedSeq (addHookBlock l i m)).drop i).take (2 * m + 1) =
    (a + 2 * m + 2) :: (descRange a (2 * m)).map (· + 1) at hslice'
  have hsplit' := shiftedSeq_addHookBlock_split l i m hi heq
  change shiftedSeq (addHookBlock l i m) =
    (shiftedSeq l).take i ++ ((a + 2 * m + 2) :: (descRange a (2 * m)).map (· + 1)) ++
      (shiftedSeq l).drop (i + (2 * m + 1)) at hsplit'
  rw [← hslice'] at hsplit'
  have hm1 : (a + 2 * m) % 2 = 1 := by omega
  have hm2 : (a + 2 * m + 2) % 2 = 1 := by omega
  ext1
  · rw [ClassicalSymbol.zipAdd_top, symbolOfList_top_length, symbolTopOffset_def]
    simp only [symbolOfList_def]
    refine row_eq_zipWith_of_slice_map l (addHookBlock l i m) i (2 * m + 1) 1 (m + 1)
      (fun x ↦ decide (x % 2 = 1)) (symbolOfList_odd_strictMono hsort) hsplit' ?_ ?_
    · rw [hslice', hslice]
      have hdiv : (a + 2 * m + 2) / 2 = (a + 2 * m) / 2 + 1 := by omega
      simp [hm2, hm1, descRange_map_add_one_odd_odd_a a m ha_odd, hdiv]
    · rw [hslice]
      simp only [List.filter_cons, hm1, decide_true, ↓reduceIte, List.length_cons,
        descRange_even_odd_filter_length]
  · rw [ClassicalSymbol.zipAdd_bot, symbolOfList_bot_length]
    simp only [symbolOfList_def]
    refine row_eq_self_of_slice_eq l (addHookBlock l i m) i (2 * m + 1)
      (fun x ↦ decide (x % 2 = 0)) hsplit' ?_
    rw [hslice', hslice]
    have hn1 : ¬ ((a + 2 * m + 2) % 2 = 0) := by omega
    have hn2 : ¬ ((a + 2 * m) % 2 = 0) := by omega
    simp only [List.filter_cons, hn1, hn2, decide_false, Bool.false_eq_true, ↓reduceIte]
    exact descRange_map_add_one_even_odd_a a m ha_odd

/-- **Combined hook $2 \cdot 1^{2m}$** (even start): applying `addHookBlock l i m` to `2 * m + 1`
equal parts starting at `i` when `(shiftedSeq l).getD i 0` is even increments `m + 1` bottom
entries at `symbolBotOffset l i` by `1` and leaves `top` unchanged. -/
theorem symbolOfList_addHookBlock_even {l : List ℕ} (hsort : l.SortedGE) {i m : ℕ}
    (hi : i + (2 * m + 1) ≤ l.length)
    (heq : ∀ k, i ≤ k → k < i + (2 * m + 1) → l.getD k 0 = l.getD i 0)
    (heven : (shiftedSeq l).getD i 0 % 2 = 0) :
    symbolOfList (addHookBlock l i m) =
      (symbolOfList l).zipAdd
        ⟨List.replicate (symbolOfList l).top.length 0,
         rightBlock (symbolOfList l).bot.length 1 (m + 1) (symbolBotOffset l i)⟩ := by
  have hi_lt : i < l.length := by omega
  have his : i < (shiftedSeq l).length := by rw [shiftedSeq_length]; exact hi_lt
  let a := l.length - (i + (2 * m + 1)) + l.getD i 0
  have ha_even : a % 2 = 0 := by
    have hsi : (shiftedSeq l).getD i 0 = (shiftedSeq l)[i]'his := getD_eq_getElem_b his
    rw [hsi, shiftedSeq_getElem l hi_lt, ← getD_eq_getElem_b hi_lt] at heven
    dsimp only [a]; omega
  have hslice := slice_shiftedSeq_hook_eq l i m hi heq
  have hslice' := slice_addHookBlock_eq l i m hi heq
  change ((shiftedSeq l).drop i).take (2 * m + 1) = (a + 2 * m) :: descRange a (2 * m) at hslice
  change ((shiftedSeq (addHookBlock l i m)).drop i).take (2 * m + 1) =
    (a + 2 * m + 2) :: (descRange a (2 * m)).map (· + 1) at hslice'
  have hsplit' := shiftedSeq_addHookBlock_split l i m hi heq
  change shiftedSeq (addHookBlock l i m) =
    (shiftedSeq l).take i ++ ((a + 2 * m + 2) :: (descRange a (2 * m)).map (· + 1)) ++
      (shiftedSeq l).drop (i + (2 * m + 1)) at hsplit'
  rw [← hslice'] at hsplit'
  have hm1 : (a + 2 * m) % 2 = 0 := by omega
  have hm2 : (a + 2 * m + 2) % 2 = 0 := by omega
  ext1
  · rw [ClassicalSymbol.zipAdd_top, symbolOfList_top_length]
    simp only [symbolOfList_def]
    refine row_eq_self_of_slice_eq l (addHookBlock l i m) i (2 * m + 1)
      (fun x ↦ decide (x % 2 = 1)) hsplit' ?_
    rw [hslice', hslice]
    have hn1 : ¬ ((a + 2 * m + 2) % 2 = 1) := by omega
    have hn2 : ¬ ((a + 2 * m) % 2 = 1) := by omega
    simp only [List.filter_cons, hn1, hn2, decide_false, Bool.false_eq_true, ↓reduceIte]
    exact descRange_map_add_one_odd_even_a a m ha_even
  · rw [ClassicalSymbol.zipAdd_bot, symbolOfList_bot_length, symbolBotOffset_def]
    simp only [symbolOfList_def]
    refine row_eq_zipWith_of_slice_map l (addHookBlock l i m) i (2 * m + 1) 1 (m + 1)
      (fun x ↦ decide (x % 2 = 0)) (symbolOfList_even_strictMono hsort) hsplit' ?_ ?_
    · rw [hslice', hslice]
      have hdiv : (a + 2 * m + 2) / 2 = (a + 2 * m) / 2 + 1 := by omega
      simp [hm2, hm1, descRange_map_add_one_even_even_a a m ha_even, hdiv]
    · rw [hslice]
      simp only [List.filter_cons, hm1, decide_true, ↓reduceIte, List.length_cons,
        descRange_even_even_filter_length]

/-- **Combined hook $2 \cdot 1^{2m}$**: applying `addHookBlock l i m` to `2 * m + 1` equal parts
increments `m + 1` top entries by `1` if `(shiftedSeq l).getD i 0` is odd, or `m + 1` bottom
entries by `1` if `(shiftedSeq l).getD i 0` is even. -/
theorem symbolOfList_addHookBlock {l : List ℕ} (hsort : l.SortedGE) {i m : ℕ}
    (hi : i + (2 * m + 1) ≤ l.length)
    (heq : ∀ k, i ≤ k → k < i + (2 * m + 1) → l.getD k 0 = l.getD i 0) :
    symbolOfList (addHookBlock l i m) =
      if (shiftedSeq l).getD i 0 % 2 = 1 then
        (symbolOfList l).zipAdd
          ⟨rightBlock (symbolOfList l).top.length 1 (m + 1) (symbolTopOffset l i),
           List.replicate (symbolOfList l).bot.length 0⟩
      else
        (symbolOfList l).zipAdd
          ⟨List.replicate (symbolOfList l).top.length 0,
           rightBlock (symbolOfList l).bot.length 1 (m + 1) (symbolBotOffset l i)⟩ := by
  rcases Nat.mod_two_eq_zero_or_one ((shiftedSeq l).getD i 0) with hm | hm
  · rw [ite_eq_right (by omega)]; exact symbolOfList_addHookBlock_even hsort hi heq hm
  · rw [ite_eq_left hm]; exact symbolOfList_addHookBlock_odd hsort hi heq hm

/-- **Rectangle rule $(2m)^{2r}$**: adding `2 * r` to `2 * m` equal consecutive parts starting at
`i` adds `r` to `m` top entries at `symbolTopOffset l i` and `r` to `m` bottom entries at
`symbolBotOffset l i`. -/
theorem symbolOfList_addRectBlock {l : List ℕ} (hsort : l.SortedGE) {i m r : ℕ}
    (hi : i + 2 * m ≤ l.length)
    (heq : ∀ k, i ≤ k → k < i + 2 * m → l.getD k 0 = l.getD i 0) :
    symbolOfList (addConstRange l i (2 * m) (2 * r)) =
      (symbolOfList l).zipAdd
        ⟨rightBlock (symbolOfList l).top.length r m (symbolTopOffset l i),
         rightBlock (symbolOfList l).bot.length r m (symbolBotOffset l i)⟩ := by
  have hslice := slice_shiftedSeq_eq_descRange hi heq
  have hsplit' :
      shiftedSeq (addConstRange l i (2 * m) (2 * r)) =
        (shiftedSeq l).take i ++
          ((shiftedSeq (addConstRange l i (2 * m) (2 * r))).drop i).take (2 * m) ++
          (shiftedSeq l).drop (i + 2 * m) := by
    rw [slice_addConstRange_eq l i (2 * m) (2 * r) hi]
    exact shiftedSeq_addConstRange_split l i (2 * m) (2 * r) hi
  ext1
  · rw [ClassicalSymbol.zipAdd_top, symbolOfList_top_length, symbolTopOffset_def]
    simp only [symbolOfList_def]
    refine row_eq_zipWith_of_slice_map l (addConstRange l i (2 * m) (2 * r)) i (2 * m) r m
      (fun x ↦ decide (x % 2 = 1)) (symbolOfList_odd_strictMono hsort) hsplit' ?_ ?_
    · rw [slice_addConstRange_eq l i (2 * m) (2 * r) hi]
      exact map_add_even_half_rev_filter _ _ (fun a b h ↦ by simp [h]) r
    · rw [hslice]; exact descRange_even_odd_filter_length _ m
  · rw [ClassicalSymbol.zipAdd_bot, symbolOfList_bot_length, symbolBotOffset_def]
    simp only [symbolOfList_def]
    refine row_eq_zipWith_of_slice_map l (addConstRange l i (2 * m) (2 * r)) i (2 * m) r m
      (fun x ↦ decide (x % 2 = 0)) (symbolOfList_even_strictMono hsort) hsplit' ?_ ?_
    · rw [slice_addConstRange_eq l i (2 * m) (2 * r) hi]
      exact map_add_even_half_rev_filter _ _ (fun a b h ↦ by simp [h]) r
    · rw [hslice]; exact descRange_even_even_filter_length _ m

/-- **Square $2^2$ rule** (`r = 1`, `m = 1` specialization of `symbolOfList_addRectBlock`):
adding `2` to an equal pair `l[i] = l[i + 1]` adds `1` to one top entry at `symbolTopOffset l i`
and `1` to one bottom entry at `symbolBotOffset l i`. -/
theorem symbolOfList_addRectPair {l : List ℕ} (hsort : l.SortedGE) {i : ℕ}
    (hi : i + 1 < l.length) (heq : l[i] = l[i + 1]) :
    symbolOfList (addConstRange l i 2 2) =
      (symbolOfList l).zipAdd
        ⟨rightBlock (symbolOfList l).top.length 1 1 (symbolTopOffset l i),
         rightBlock (symbolOfList l).bot.length 1 1 (symbolBotOffset l i)⟩ := by
  have hi2 : i + 2 * 1 ≤ l.length := by omega
  have heq' : ∀ k, i ≤ k → k < i + 2 * 1 → l.getD k 0 = l.getD i 0 := by
    intro k hk1 hk2
    rcases (show k = i ∨ k = i + 1 by omega) with rfl | rfl
    · rfl
    · rw [getD_eq_getElem_b (by omega), getD_eq_getElem_b (by omega), heq]
  have hrect := symbolOfList_addRectBlock hsort (i := i) (m := 1) (r := 1) hi2 heq'
  have htwo : 2 * 1 = 2 := rfl
  rw [htwo] at hrect
  exact hrect

/-- Concrete verification assembling the $D_4$ rigid symbol `([2, 2], [0, 0, 0])` of
`[3, 2, 2, 1, 0]` from `[0, 0, 0, 0, 0]` via a $2 \cdot 1^2$ hook at `0` followed by $1^4$ at
`0`. -/
theorem symbolOfList_d4_rigid_from_blocks :
    addConstRange (addHookBlock [0, 0, 0, 0, 0] 0 1) 0 4 1 = [3, 2, 2, 1, 0] ∧
      symbolOfList [3, 2, 2, 1, 0] = ⟨[2, 2], [0, 0, 0]⟩ := by
  decide

end Nat.Partition
