/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.Young.EdelmanGreene.Bump

/-!
# Edelman--Greene Row Insertion and Reverse Row Insertion

This module develops Edelman--Greene row insertion (`EdelmanGreene.egRowInsert`,
`EdelmanGreene.egRowInsertIndex`), row-reading words (`EdelmanGreene.egRowWord`,
`EdelmanGreene.egFinRowWord`), and
reverse row insertion (`EdelmanGreene.egReverseRowInsert`):

1. **Row-reading words (`EdelmanGreene.egRowWord`, `EdelmanGreene.egFinRowWord`)**: `egRowWord T =
   T.reverse.flatten` reads rows from bottom to top and left to right; `egFinRowWord n T` lifts it
   to `List (Fin (n - 1))`.
2. **Forward Edelman--Greene row insertion (`EdelmanGreene.egRowInsert`,
`EdelmanGreene.egRowInsertIndex`)**:
   iterates `EdelmanGreene.egRowBump` down the rows of a tableau, adding one cell in row
   `egRowInsertIndex x T`. Preserves `List.IsEGTableauRows`, multiplies `wordProd` of `egFinRowWord`
   on the right by `s_x`, and preserves Coxeter reducedness whenever appending `x` is reduced.
3. **Reverse Edelman--Greene row insertion (`EdelmanGreene.egReverseRowInsert`)**: removes the last
   entry of a corner row `k` and bumps it upward via `EdelmanGreene.egReverseRowBump`. Proven to
   invert
   `egRowInsert` on all strictly increasing row lists
   (`EdelmanGreene.egReverseRowInsert_egRowInsert`)
   and to invert from any corner of a reduced `IsEGTableauRows`
   (`EdelmanGreene.exists_egReverseRowInsert_of_isEGTableauRows`).

## Main declarations

- `EdelmanGreene.egRowWord`, `EdelmanGreene.egFinRowWord`, `EdelmanGreene.egRowWord_perm_flatten`,
  `EdelmanGreene.length_egFinRowWord`: row-reading words and bounded lifts.
- `EdelmanGreene.egRowInsert`, `EdelmanGreene.egRowInsertIndex`,
  `EdelmanGreene.length_getD_egRowInsert`,
  `EdelmanGreene.wordProd_egFinRowWord_egRowInsert`,
  `EdelmanGreene.isReduced_egFinRowWord_egRowInsert`,
  `EdelmanGreene.isEGTableauRows_egRowInsert`: forward row insertion and preservation theorems.
- `EdelmanGreene.egReverseRowInsert`, `EdelmanGreene.egReverseRowInsert_egRowInsert`,
  `EdelmanGreene.exists_egReverseRowInsert_of_isEGTableauRows`: reverse row insertion and exact
  corner inversion.

## References

* P. Edelman and C. Greene, *Balanced tableaux*, Adv. Math. 63 (1987), 42--99.
* R. P. Stanley, *On the number of reduced decompositions of elements of Coxeter groups*,
  European J. Combin. 5 (1984), 359--372.
* Alex Bouquet, Andrés R. Vindas-Meléndez, *Combinatorial Results on Barcode Lattices*,
  arXiv:2312.08705 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace EdelmanGreene

open TauCeti

open List

/-! ### Row Word -/

section RowWord

/-- The **row-reading word** of a tableau `T` (from bottom row to top row, left to right within
each row): `T.reverse.flatten`. -/
@[expose]
def egRowWord (T : List (List ℕ)) : List ℕ := T.reverse.flatten

/-- Defining equation for `EdelmanGreene.egRowWord`. -/
theorem egRowWord_def (T : List (List ℕ)) : egRowWord T = T.reverse.flatten := (rfl)

@[simp, grind =]
theorem egRowWord_nil : egRowWord [] = [] := (rfl)

@[simp, grind =]
theorem egRowWord_cons (row : List ℕ) (rows : List (List ℕ)) :
    egRowWord (row :: rows) = egRowWord rows ++ row := by
  simp [egRowWord]

/-- `egRowWord T` is a permutation of `T.flatten`. -/
theorem egRowWord_perm_flatten (T : List (List ℕ)) : (egRowWord T).Perm T.flatten := by
  rw [egRowWord_def]
  induction T with
  | nil => simp
  | cons row rows ih => simpa [flatten_cons] using (ih.append_right row).trans perm_append_comm

/-- Bounded lift of `egRowWord T` to `List (Fin (n - 1))`. -/
@[expose]
def egFinRowWord (n : ℕ) (T : List (List ℕ)) : List (Fin (n - 1)) :=
  toFinWord n (egRowWord T)

/-- Defining equation for `EdelmanGreene.egFinRowWord`. -/
theorem egFinRowWord_def (n : ℕ) (T : List (List ℕ)) :
    egFinRowWord n T = toFinWord n (egRowWord T) := (rfl)

@[simp, grind =] theorem egFinRowWord_nil (n : ℕ) : egFinRowWord n [] = [] := (rfl)

@[simp, grind =]
theorem egFinRowWord_cons (n : ℕ) (row : List ℕ) (rows : List (List ℕ)) :
    egFinRowWord n (row :: rows) = egFinRowWord n rows ++ toFinWord n row := by simp [egFinRowWord]

/-- The length of `egFinRowWord n T` equals `T.flatten.length` when all entries are `< n - 1`. -/
theorem length_egFinRowWord {n : ℕ} {T : List (List ℕ)} (hbound : ∀ x ∈ T.flatten, x < n - 1) :
    (egFinRowWord n T).length = T.flatten.length := by
  rw [egFinRowWord_def, length_toFinWord, (egRowWord_perm_flatten T).length_eq]
  exact fun x hx ↦ hbound x ((egRowWord_perm_flatten T).subset hx)

end RowWord

/-! ### Forward Edelman--Greene Row Insertion -/

section ForwardInsert

/-- **Edelman--Greene row insertion** of `x` into `T`: insert `x` into the first row via
`egRowBump`, and recursively insert any bumped letter into the remaining rows. -/
@[expose]
def egRowInsert (x : ℕ) : List (List ℕ) → List (List ℕ)
  | [] => [[x]]
  | row :: rows => (egRowBump x row).1 :: (egRowBump x row).2.elim rows (egRowInsert · rows)

/-- Defining equation for `EdelmanGreene.egRowInsert`. -/
theorem egRowInsert_def (x : ℕ) (T : List (List ℕ)) :
    egRowInsert x T = match T with
      | [] => [[x]]
      | row :: rows =>
        (egRowBump x row).1 :: (egRowBump x row).2.elim rows (egRowInsert · rows) := by
  cases T <;> rfl

/-- The `0`-indexed row in which `egRowInsert x T` adds its new cell. -/
@[expose]
def egRowInsertIndex (x : ℕ) : List (List ℕ) → ℕ
  | [] => 0
  | row :: rows => (egRowBump x row).2.elim 0 (egRowInsertIndex · rows + 1)

/-- Defining equation for `EdelmanGreene.egRowInsertIndex`. -/
theorem egRowInsertIndex_def (x : ℕ) (T : List (List ℕ)) :
    egRowInsertIndex x T = match T with
      | [] => 0
      | row :: rows =>
        (egRowBump x row).2.elim 0 (egRowInsertIndex · rows + 1) := by cases T <;> rfl

@[simp, grind =]
theorem egRowInsert_nil (x : ℕ) : egRowInsert x [] = [[x]] := (rfl)

@[simp, grind =]
theorem egRowInsertIndex_nil (x : ℕ) : egRowInsertIndex x [] = 0 := (rfl)

/-- If nothing is bumped from the first row, `egRowInsert` stops there. -/
theorem egRowInsert_cons_of_eq_none {x : ℕ} {row : List ℕ} (rows : List (List ℕ))
    (h : (egRowBump x row).2 = none) :
    egRowInsert x (row :: rows) = (egRowBump x row).1 :: rows := by
  rw [egRowInsert_def]; dsimp only; rw [h]; rfl

/-- A letter bumped from the first row is inserted into the remaining rows. -/
theorem egRowInsert_cons_of_eq_some {x y : ℕ} {row : List ℕ} (rows : List (List ℕ))
    (h : (egRowBump x row).2 = some y) :
    egRowInsert x (row :: rows) = (egRowBump x row).1 :: egRowInsert y rows := by
  rw [egRowInsert_def]; dsimp only; rw [h]; rfl

/-- If nothing is bumped from the first row, the new cell is in row `0`. -/
theorem egRowInsertIndex_cons_of_eq_none {x : ℕ} {row : List ℕ} (rows : List (List ℕ))
    (h : (egRowBump x row).2 = none) : egRowInsertIndex x (row :: rows) = 0 := by
  rw [egRowInsertIndex_def]; dsimp only; rw [h]; rfl

/-- If a letter is bumped from the first row, the new cell is one row below its position in the
remaining rows. -/
theorem egRowInsertIndex_cons_of_eq_some {x y : ℕ} {row : List ℕ} (rows : List (List ℕ))
    (h : (egRowBump x row).2 = some y) :
    egRowInsertIndex x (row :: rows) = egRowInsertIndex y rows + 1 := by
  rw [egRowInsertIndex_def]; dsimp only; rw [h]; rfl

/-- The first row of `egRowInsert x T` is `(egRowBump x (T.headD [])).1`. -/
theorem headD_egRowInsert (x : ℕ) (rows : List (List ℕ)) :
    (egRowInsert x rows).headD [] = (egRowBump x (rows.headD [])).1 := by
  cases rows with
  | nil => simp
  | cons row rows =>
    cases h : (egRowBump x row).2 with
    | none => rw [egRowInsert_cons_of_eq_none rows h]; rfl
    | some y => rw [egRowInsert_cons_of_eq_some rows h]; rfl

/-- The new cell is in an existing row or in the row just below the last one. -/
theorem egRowInsertIndex_le_length (x : ℕ) (rows : List (List ℕ)) :
    egRowInsertIndex x rows ≤ rows.length := by
  induction rows generalizing x with
  | nil => simp
  | cons row rows ih =>
    cases h : (egRowBump x row).2 with
    | none => simp [egRowInsertIndex_cons_of_eq_none rows h]
    | some y => simpa [egRowInsertIndex_cons_of_eq_some rows h] using ih y

/-- **Shape update under `egRowInsert`**: row `egRowInsertIndex x rows` gains one cell and all
other rows keep their lengths. -/
theorem length_getD_egRowInsert (x : ℕ) (rows : List (List ℕ)) (i : ℕ) :
    ((egRowInsert x rows).getD i []).length =
      (rows.getD i []).length + if i = egRowInsertIndex x rows then 1 else 0 := by
  induction rows generalizing x i with
  | nil => cases i <;> simp
  | cons row rows ih =>
    have hl := length_egRowBump x row
    cases h : (egRowBump x row).2 with
    | none =>
      rw [h] at hl
      rw [egRowInsert_cons_of_eq_none rows h, egRowInsertIndex_cons_of_eq_none rows h]
      cases i <;> simp_all
    | some y =>
      rw [h] at hl
      rw [egRowInsert_cons_of_eq_some rows h, egRowInsertIndex_cons_of_eq_some rows h]
      cases i with
      | zero => simp_all
      | succ i => simpa using ih y i

/-- The number of cells in `egRowInsert x rows` is one more than in `rows`. -/
theorem length_flatten_egRowInsert (x : ℕ) (rows : List (List ℕ)) :
    (egRowInsert x rows).flatten.length = rows.flatten.length + 1 := by
  induction rows generalizing x with
  | nil => simp
  | cons row rows ih =>
    have hl := length_egRowBump x row
    cases h : (egRowBump x row).2 with
    | none =>
      rw [h] at hl
      rw [egRowInsert_cons_of_eq_none rows h, flatten_cons, flatten_cons, length_append,
        length_append]
      simp only [Option.toList_none, length_nil, Nat.add_zero] at hl; omega
    | some y =>
      rw [h] at hl
      rw [egRowInsert_cons_of_eq_some rows h, flatten_cons, flatten_cons, length_append,
        length_append, ih y]
      simp only [Option.toList_some, length_singleton] at hl; omega

/-- Every entry of `(egRowInsert x rows).flatten` equals `x` or belongs to `rows.flatten`. -/
theorem mem_flatten_egRowInsert_subset {x a : ℕ} {rows : List (List ℕ)}
    (ha : a ∈ (egRowInsert x rows).flatten) : a = x ∨ a ∈ rows.flatten := by
  induction rows generalizing x with
  | nil => simpa using ha
  | cons row rows ih =>
    cases hb : (egRowBump x row).2 with
    | none =>
      rw [egRowInsert_cons_of_eq_none rows hb, flatten_cons, mem_append] at ha
      rcases ha with ha | ha
      · exact (mem_egRowBump_fst_subset ha).imp_right fun h ↦ mem_flatten_of_mem mem_cons_self h
      · exact Or.inr (by simp [ha])
    | some y =>
      rw [egRowInsert_cons_of_eq_some rows hb, flatten_cons, mem_append] at ha
      rcases ha with ha | ha
      · exact (mem_egRowBump_fst_subset ha).imp_right fun h ↦ mem_flatten_of_mem mem_cons_self h
      · rcases ih ha with rfl | hy
        · exact Or.inr (mem_flatten_of_mem mem_cons_self (mem_of_egRowBump_snd_eq_some hb))
        · exact Or.inr (by simp [hy])

/-- **Word-product preservation under `egRowInsert`**: inserting `x` into a tableau with strictly
increasing rows multiplies the Coxeter word product of `egFinRowWord` on the right by `s_x`. -/
theorem wordProd_egFinRowWord_egRowInsert {n x : ℕ} (hx : x < n - 1) {rows : List (List ℕ)}
    (hpw : ∀ row ∈ rows, row.Pairwise (· < ·)) (hbound : ∀ a ∈ rows.flatten, a < n - 1) :
    (permCoxeterSystem n).wordProd (egFinRowWord n (egRowInsert x rows)) =
      (permCoxeterSystem n).wordProd (egFinRowWord n rows ++ [⟨x, hx⟩]) := by
  induction rows generalizing x with
  | nil => simp [toFinWord_cons_of_lt hx]
  | cons row rows ih =>
    have hrow : row.Pairwise (· < ·) := hpw row mem_cons_self
    have hrow_b : ∀ a ∈ row, a < n - 1 := fun a ha ↦
      hbound a (mem_flatten_of_mem mem_cons_self ha)
    have hrows_pw : ∀ r ∈ rows, r.Pairwise (· < ·) := fun r hr ↦
      hpw r (mem_cons_of_mem _ hr)
    have hrows_b : ∀ a ∈ rows.flatten, a < n - 1 := fun a ha ↦
      hbound a (by simp [ha])
    cases hb : (egRowBump x row).2 with
    | none =>
      have hle := (egRowBump_snd_eq_none_iff x row).mp hb
      rw [egRowInsert_cons_of_eq_none rows hb, egRowBump_of_forall_le x row hle]
      simp [append_assoc, toFinWord_cons_of_lt hx]
    | some y =>
      have hy : y < n - 1 := hrow_b y (mem_of_egRowBump_snd_eq_some hb)
      have hwp_row := wordProd_toFinWord_cons_egRowBump hx hrow hrow_b hb
      have ih' := ih hy hrows_pw hrows_b
      rw [egRowInsert_cons_of_eq_some rows hb, egFinRowWord_cons,
        (permCoxeterSystem n).wordProd_append, ih',
        (permCoxeterSystem n).wordProd_append, (permCoxeterSystem n).wordProd_singleton,
        mul_assoc, ← (permCoxeterSystem n).wordProd_cons, ← toFinWord_cons_of_lt hy,
        hwp_row, toFinWord_append, (permCoxeterSystem n).wordProd_append, ← mul_assoc,
        ← (permCoxeterSystem n).wordProd_append, ← egFinRowWord_cons,
        toFinWord_cons_of_lt hx, toFinWord_nil, ← (permCoxeterSystem n).wordProd_append]

/-- `egRowInsert` preserves reducedness of `egFinRowWord` when appending `⟨x, hx⟩` is reduced. -/
theorem isReduced_egFinRowWord_egRowInsert {n x : ℕ} (hx : x < n - 1) {rows : List (List ℕ)}
    (hpw : ∀ row ∈ rows, row.Pairwise (· < ·)) (hbound : ∀ a ∈ rows.flatten, a < n - 1)
    (hred : (permCoxeterSystem n).IsReduced (egFinRowWord n rows ++ [⟨x, hx⟩])) :
    (permCoxeterSystem n).IsReduced (egFinRowWord n (egRowInsert x rows)) := by
  have hbound' : ∀ a ∈ (egRowInsert x rows).flatten, a < n - 1 := fun a ha ↦ by
    rcases mem_flatten_egRowInsert_subset ha with rfl | ha
    · exact hx
    · exact hbound a ha
  refine isReduced_of_wordProd_eq_of_length_eq (permCoxeterSystem n) hred
    (wordProd_egFinRowWord_egRowInsert hx hpw hbound) ?_
  rw [length_egFinRowWord hbound', length_flatten_egRowInsert, length_append, length_singleton,
    length_egFinRowWord hbound]

private theorem getElem_of_eq_list {α : Type*} {l₁ l₂ : List α} (h : l₁ = l₂) {i : ℕ}
    (h₁ : i < l₁.length) : l₁[i] = l₂[i]'(h ▸ h₁) := by
  subst h
  rfl

private theorem egRowBump_upper_props {x y : ℕ} {upper : List ℕ} (hu : upper.Pairwise (· < ·))
    (hbump : (egRowBump x upper).2 = some y) :
    ∃ before after, upper = before ++ y :: after ∧ (∀ z ∈ before, z ≤ x) ∧ x < y ∧
      (egRowBump x upper).1 = (if y = x + 1 ∧ x ∈ upper then upper else before ++ x :: after) ∧
      (egRowBump x upper).1.length = upper.length ∧
      (∀ (c : ℕ) (hc : c < (egRowBump x upper).1.length) (hcu : c < upper.length),
        (egRowBump x upper).1[c] ≤ upper[c]) ∧
      (y = x + 1 ∧ x ∈ upper →
        0 < before.length ∧
          ∀ hlen : before.length - 1 < upper.length, upper[before.length - 1]'hlen = x) := by
  obtain ⟨before, after, hu_eq, hbef, hxy, huout⟩ :=
    (egRowBump_eq_some_iff x y upper (egRowBump x upper).1).mp (Prod.ext rfl hbump)
  have hu_pw := hu
  rw [hu_eq, pairwise_append, pairwise_cons] at hu_pw
  have hlen_u' : (egRowBump x upper).1.length = upper.length := by
    have := length_egRowBump x upper
    rw [hbump] at this
    simpa using this
  refine ⟨before, after, hu_eq, hbef, hxy, huout, hlen_u', ?_, ?_⟩
  · intro c hc hcu
    rw [getElem_of_eq_list huout hc]
    split_ifs
    · exact le_rfl
    · rw [getElem_of_eq_list hu_eq hcu]
      rcases lt_trichotomy c before.length with hcj | rfl | hcj
      · rw [getElem_append_left hcj, getElem_append_left hcj]
      · simp [hxy.le]
      · rw [getElem_append_right (by omega), getElem_append_right (by omega)]
        obtain ⟨k, hk_eq⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : c - before.length ≠ 0)
        simp only [hk_eq, getElem_cons_succ, le_rfl]
  · rintro ⟨hy_eq, hxmem⟩
    subst hy_eq
    have hxbef : x ∈ before := by
      rw [hu_eq, mem_append, mem_cons] at hxmem
      rcases hxmem with hx' | heq | hx'
      · exact hx'
      · omega
      · exact absurd (hu_pw.2.1.1 x hx') (by omega)
    obtain ⟨b₁, b₂, hbeq⟩ := append_of_mem hxbef
    have hbpw := hu_pw.1
    rw [hbeq, pairwise_append, pairwise_cons] at hbpw
    have hb₂ : b₂ = [] := by
      cases b₂ with
      | nil => rfl
      | cons z zs =>
        have h1 := hbpw.2.1.1 z mem_cons_self
        have h2 := hbef z (by simp [hbeq])
        omega
    subst hb₂
    refine ⟨by simp [hbeq], fun hlen ↦ ?_⟩
    rw [getElem_of_eq_list hu_eq hlen]
    simp [hbeq]

private theorem isRowAbove_egRowBump_none {n x y : ℕ} {upper lower : List ℕ}
    (h : upper.IsRowAbove lower) (hu : upper.Pairwise (· < ·)) (hl : lower.Pairwise (· < ·))
    (hy : y < n - 1)
    (hredl : (permCoxeterSystem n).IsReduced (toFinWord n (lower ++ [y])))
    (hbump : (egRowBump x upper).2 = some y)
    (hlow : (egRowBump y lower).2 = none) :
    (egRowBump x upper).1.IsRowAbove (egRowBump y lower).1 := by
  obtain ⟨before, after, hu_eq, _, hxy, huout, hlen_u', hlt_u', hx_pred⟩ :=
    egRowBump_upper_props hu hbump
  let j := before.length
  have hj : j < upper.length := by simp [j, hu_eq]
  have huj : upper[j] = y := by simp [j, hu_eq]
  have hle := (egRowBump_snd_eq_none_iff y lower).mp hlow
  have hynot := notMem_of_forall_le_of_isReduced hy hl hredl hle
  have hlt_low : ∀ z ∈ lower, z < y := fun z hz ↦
    lt_of_le_of_ne (hle z hz) (fun hzy ↦ hynot (hzy ▸ hz))
  rw [egRowBump_of_forall_le y lower hle]
  have hlen_lj : lower.length ≤ j := by
    by_contra hcon
    have := h.getElem_lt j hj (by omega)
    exact absurd (hlt_low _ (getElem_mem (by omega))) (not_lt.mpr (huj ▸ this).le)
  have hstrict_lj : y = x + 1 ∧ x ∈ upper → lower.length < j := fun hc ↦ by
    rcases eq_or_lt_of_le hlen_lj with heq | hlt
    · obtain ⟨hjpos, hprev_fn⟩ := hx_pred hc
      have hprev : upper[j - 1]'(by omega) = x := hprev_fn (by omega)
      have hc1 : j - 1 < lower.length := by omega
      have hcol := h.getElem_lt (j - 1) (by omega) hc1
      have hl1 := hlt_low _ (getElem_mem hc1)
      rcases hc with ⟨rfl, _⟩
      omega
    · exact hlt
  refine ⟨by simp [hlen_u']; omega, fun c hu' hl' ↦ ?_⟩
  simp only [length_append, length_singleton] at hl'
  by_cases hc : c < lower.length
  · rw [getElem_append_left hc]
    exact (hlt_u' c hu' (hlen_u' ▸ hu')).trans_lt (h.getElem_lt c (hlen_u' ▸ hu') hc)
  · have hceq : c = lower.length := by omega
    subst hceq
    simp only [getElem_append_right le_rfl, Nat.sub_self, getElem_singleton]
    rw [getElem_of_eq_list huout hu']
    split_ifs with hcond
    · have hltj := hstrict_lj hcond
      have h1 : upper[lower.length]'(by omega) < upper[j] :=
        (sortedLT_iff_pairwise.mpr hu).getElem_lt_getElem_iff.mpr hltj
      exact huj ▸ h1
    · rcases eq_or_lt_of_le hlen_lj with heq | hlt
      · simp [j, heq, hxy]
      · rw [getElem_append_left hlt]
        have h1 : upper[lower.length]'(by omega) < upper[j] :=
          (sortedLT_iff_pairwise.mpr hu).getElem_lt_getElem_iff.mpr hlt
        simpa [j, hu_eq, getElem_append_left hlt, huj] using h1

private theorem isRowAbove_egRowBump_some {n x y w : ℕ} {upper lower : List ℕ}
    (h : upper.IsRowAbove lower) (hu : upper.Pairwise (· < ·)) (hl : lower.Pairwise (· < ·))
    (hy : y < n - 1) (hlb : ∀ a ∈ lower, a < n - 1)
    (hredl : (permCoxeterSystem n).IsReduced (toFinWord n (lower ++ [y])))
    (hbump : (egRowBump x upper).2 = some y)
    (hlow : (egRowBump y lower).2 = some w) :
    (egRowBump x upper).1.IsRowAbove (egRowBump y lower).1 := by
  obtain ⟨before, after, hu_eq, _, hxy, huout, hlen_u', hlt_u', hx_pred⟩ :=
    egRowBump_upper_props hu hbump
  let j := before.length
  have hj : j < upper.length := by simp [j, hu_eq]
  have huj : upper[j] = y := by simp [j, hu_eq]
  obtain ⟨befL, aftL, hl_eq, hbefL, hyw, hlout⟩ :=
    (egRowBump_eq_some_iff y w lower (egRowBump y lower).1).mp (Prod.ext rfl hlow)
  rw [hlout]
  split_ifs with hcL
  · refine ⟨by simpa [hlen_u'] using h.length_le, fun c hu' hl' ↦ ?_⟩
    exact (hlt_u' c hu' (hlen_u' ▸ hu')).trans_lt (h.getElem_lt c (hlen_u' ▸ hu') hl')
  · have hynotL : y ∉ lower := fun hymem ↦
      hcL ⟨eq_succ_of_mem_of_isReduced hy hl hlb hredl hl_eq hbefL hyw hymem, hymem⟩
    let j' := befL.length
    have hj' : j' < lower.length := by simp [j', hl_eq]
    have hlen_l' : (befL ++ y :: aftL).length = lower.length := by simp [hl_eq]
    have hjj' : j' ≤ j := by
      by_contra hcon
      have h1 := h.getElem_lt j hj (by omega)
      have h2 : lower[j] ≤ y := by
        have : j < befL.length := by omega
        simpa [hl_eq, getElem_append_left this] using hbefL _ (getElem_mem this)
      omega
    have hstrict_jj' : y = x + 1 ∧ x ∈ upper → j' < j := fun hc ↦ by
      rcases eq_or_lt_of_le hjj' with heq | hlt
      · obtain ⟨hjpos, hprev_fn⟩ := hx_pred hc
        have hprev : upper[j - 1]'(by omega) = x := hprev_fn (by omega)
        have hcol := h.getElem_lt (j - 1) (by omega) (by omega)
        have hl1 : lower[j - 1] < y := by
          have : j - 1 < befL.length := by omega
          have hle1 := hbefL _ (getElem_mem this)
          have hne1 : befL[j - 1] ≠ y := fun heq1 ↦ hynotL (by simp [hl_eq, ← heq1])
          simpa [hl_eq, getElem_append_left this] using lt_of_le_of_ne hle1 hne1
        rcases hc with ⟨rfl, _⟩
        omega
      · exact hlt
    refine ⟨by simp [hlen_u', hlen_l', h.length_le], fun c hu' hl' ↦ ?_⟩
    have hl'' : c < lower.length := hlen_l' ▸ hl'
    by_cases hcj' : c = j'
    · subst hcj'
      have hres : (befL ++ y :: aftL)[j'] = y := by
        simp only [j', getElem_append_right le_rfl, Nat.sub_self, getElem_cons_zero]
      rw [hres, getElem_of_eq_list huout hu']
      split_ifs with hcond
      · have hltj := hstrict_jj' hcond
        have h1 : upper[j']'(by omega) < upper[j] :=
          (sortedLT_iff_pairwise.mpr hu).getElem_lt_getElem_iff.mpr hltj
        exact huj ▸ h1
      · rcases eq_or_lt_of_le hjj' with heq | hlt
        · simp [j, heq, hxy]
        · rw [getElem_append_left hlt]
          have h1 : upper[j']'(by omega) < upper[j] :=
            (sortedLT_iff_pairwise.mpr hu).getElem_lt_getElem_iff.mpr hlt
          simpa [j, hu_eq, getElem_append_left hlt, huj] using h1
    · have hl_eq_c : (befL ++ y :: aftL)[c] = lower[c] := by
        rw [getElem_of_eq_list hl_eq hl'']
        rcases lt_or_gt_of_ne hcj' with hlt | hgt
        · rw [getElem_append_left hlt, getElem_append_left hlt]
        · rw [getElem_append_right (by omega), getElem_append_right (by omega)]
          obtain ⟨k, hk_eq⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : c - befL.length ≠ 0)
          simp only [hk_eq, getElem_cons_succ]
      rw [hl_eq_c]
      exact (hlt_u' c hu' (hlen_u' ▸ hu')).trans_lt (h.getElem_lt c (hlen_u' ▸ hu') hl'')

private theorem isRowAbove_egRowBump_singleton {x y : ℕ} {upper : List ℕ}
    (hu : upper.Pairwise (· < ·)) (hbump : (egRowBump x upper).2 = some y) :
    (egRowBump x upper).1.IsRowAbove [y] := by
  obtain ⟨before, after, hu_eq, _, hxy, huout, hlen_u', _, hx_pred⟩ :=
    egRowBump_upper_props hu hbump
  let j := before.length
  have hj : j < upper.length := by simp [j, hu_eq]
  have huj : upper[j] = y := by simp [j, hu_eq]
  have hpos : 0 < (egRowBump x upper).1.length := by rw [hlen_u']; omega
  refine ⟨by simpa using Nat.succ_le_of_lt hpos, fun c hu' hl' ↦ ?_⟩
  have hc : c = 0 := by simpa using hl'
  subst hc
  simp only [getElem_singleton]
  rw [getElem_of_eq_list huout hu']
  split_ifs with hcond
  · obtain ⟨hjpos, _⟩ := hx_pred hcond
    have h1 : upper[0]'(by omega) < upper[j] :=
      (sortedLT_iff_pairwise.mpr hu).getElem_lt_getElem_iff.mpr hjpos
    exact huj ▸ h1
  · rcases Nat.eq_zero_or_pos j with hj0 | hjpos
    · have hbnil : before = [] := length_eq_zero_iff.mp hj0
      simp [hbnil, hxy]
    · have h1 : upper[0]'(by omega) < upper[j] :=
        (sortedLT_iff_pairwise.mpr hu).getElem_lt_getElem_iff.mpr hjpos
      have hu0 : (before ++ x :: after)[0]'(by simp) = upper[0]'(by omega) := by
        rw [getElem_append_left hjpos, getElem_of_eq_list hu_eq (by omega),
          getElem_append_left hjpos]
      rw [hu0]
      exact huj ▸ h1

/-- **Edelman--Greene row insertion preserves `IsEGTableauRows`** whenever inserting `x` leaves
`egFinRowWord n rows ++ [⟨x, hx⟩]` reduced. -/
theorem isEGTableauRows_egRowInsert {n x : ℕ} (hx : x < n - 1) {rows : List (List ℕ)}
    (h : rows.IsEGTableauRows) (hbound : ∀ a ∈ rows.flatten, a < n - 1)
    (hred : (permCoxeterSystem n).IsReduced (egFinRowWord n rows ++ [⟨x, hx⟩])) :
    (egRowInsert x rows).IsEGTableauRows := by
  induction rows generalizing x with
  | nil => simp [isEGTableauRows_cons]
  | cons row rows ih =>
    obtain ⟨hne, hu, habove, hrows⟩ := isEGTableauRows_cons.mp h
    have hub : ∀ a ∈ row, a < n - 1 := fun a ha ↦
      hbound a (mem_flatten_of_mem mem_cons_self ha)
    have hrows_b : ∀ a ∈ rows.flatten, a < n - 1 := fun a ha ↦
      hbound a (by simp [ha])
    have hred_row : (permCoxeterSystem n).IsReduced (toFinWord n (row ++ [x])) := by
      rw [egFinRowWord_cons, append_assoc] at hred
      simpa [toFinWord_cons_of_lt hx] using hred.drop (egFinRowWord n rows).length
    have hpw' := pairwise_lt_egRowBump_of_isReduced hx hu hub hred_row
    have hne' : (egRowBump x row).1 ≠ [] := by
      have hl := length_egRowBump x row
      intro h0
      rw [h0] at hl
      cases hb : (egRowBump x row).2 with
      | none => rw [hb] at hl; simp at hl
      | some w =>
        rw [hb] at hl
        have hlen0 : row.length = 0 := by simpa using hl
        exact absurd (length_eq_zero_iff.mp hlen0) hne
    cases hb : (egRowBump x row).2 with
    | none =>
      rw [egRowInsert_cons_of_eq_none rows hb]
      refine isEGTableauRows_cons.mpr ⟨hne', hpw', ?_, hrows⟩
      rw [egRowBump_of_forall_le x row ((egRowBump_snd_eq_none_iff x row).mp hb)]
      exact habove.append_right _
    | some y =>
      have hy : y < n - 1 := hub y (mem_of_egRowBump_snd_eq_some hb)
      have hwp := wordProd_toFinWord_cons_egRowBump hx hu hub hb
      have hswap_red : (permCoxeterSystem n).IsReduced
          (egFinRowWord n rows ++ toFinWord n (y :: (egRowBump x row).1)) := by
        refine isReduced_of_wordProd_eq_of_length_eq (permCoxeterSystem n) hred ?_ ?_
        · rw [egFinRowWord_cons, append_assoc, (permCoxeterSystem n).wordProd_append,
            (permCoxeterSystem n).wordProd_append]
          congr 1
          rw [hwp, toFinWord_append, toFinWord_cons_of_lt hx, toFinWord_nil]
        · have hl := length_egRowBump x row
          rw [hb] at hl
          have hb1 : ∀ a ∈ y :: (egRowBump x row).1, a < n - 1 := fun a ha ↦ by
            rcases mem_cons.mp ha with rfl | ha
            · exact hy
            · rcases mem_egRowBump_fst_subset ha with rfl | ha
              · exact hx
              · exact hub a ha
          rw [length_append, length_toFinWord hb1, length_cons, egFinRowWord_cons, length_append,
            length_append, length_toFinWord hub, length_singleton]
          simp only [Option.toList_some, length_singleton] at hl
          omega
      have hred_tail : (permCoxeterSystem n).IsReduced
          (egFinRowWord n rows ++ [⟨y, hy⟩]) := by
        rw [toFinWord_cons_of_lt hy, ← singleton_append, ← append_assoc] at hswap_red
        have ht := hswap_red.take (egFinRowWord n rows ++ [(⟨y, hy⟩ : Fin (n - 1))]).length
        rwa [take_left] at ht
      rw [egRowInsert_cons_of_eq_some rows hb]
      refine isEGTableauRows_cons.mpr ⟨hne', hpw', ?_, ih hy hrows hrows_b hred_tail⟩
      cases rows with
      | nil =>
        rw [egRowInsert_nil, headD_cons]
        exact isRowAbove_egRowBump_singleton hu hb
      | cons lower rest =>
        rw [headD_egRowInsert, headD_cons]
        have hlb : ∀ a ∈ lower, a < n - 1 := fun a ha ↦
          hrows_b a (mem_flatten_of_mem mem_cons_self ha)
        have hredl : (permCoxeterSystem n).IsReduced (toFinWord n (lower ++ [y])) := by
          rw [egFinRowWord_cons, append_assoc] at hred_tail
          simpa [toFinWord_cons_of_lt hy] using hred_tail.drop (egFinRowWord n rest).length
        cases hlow : (egRowBump y lower).2 with
        | none =>
          exact isRowAbove_egRowBump_none habove hu (hrows.pairwise_lt lower mem_cons_self)
            hy hredl hb hlow
        | some w =>
          exact isRowAbove_egRowBump_some habove hu (hrows.pairwise_lt lower mem_cons_self)
            hy hlb hredl hb hlow

/-- If `egRowInsert x rows` adds a cell in row `i + 1`, then row `i + 1` of `rows` is strictly
shorter than row `i`. -/
theorem length_getD_succ_lt_of_egRowInsertIndex_eq_succ {x : ℕ} {rows : List (List ℕ)}
    (hres : (egRowInsert x rows).IsEGTableauRows) {i : ℕ} (hi : egRowInsertIndex x rows = i + 1) :
    (rows.getD (i + 1) []).length < (rows.getD i []).length := by
  have := hres.isTableauRows.length_getD_succ_le i
  rw [length_getD_egRowInsert, length_getD_egRowInsert, hi] at this
  split_ifs at this <;> omega

/-- The row below the new cell of `egRowInsert x rows` is strictly shorter than the row gaining
the cell. -/
theorem length_getD_succ_egRowInsertIndex_lt {rows : List (List ℕ)}
    (h : (rows.map List.length).SortedGE) (x : ℕ) :
    ((egRowInsert x rows).getD (egRowInsertIndex x rows + 1) []).length <
      ((egRowInsert x rows).getD (egRowInsertIndex x rows) []).length := by
  rw [length_getD_egRowInsert, length_getD_egRowInsert, ite_eq_right (by omega), ite_eq_left rfl]
  simp only [Nat.add_zero]
  apply Nat.lt_succ_of_le
  by_cases hi : egRowInsertIndex x rows + 1 < rows.length
  · have hj : egRowInsertIndex x rows < rows.length := by omega
    rw [List.getD_eq_getElem rows [] hi, List.getD_eq_getElem rows [] hj]
    have hlen := h.getElem_ge_getElem_of_le (hi := by simpa using hi)
      (hj := by simpa using hj) (Nat.le_succ _)
    rw [List.getElem_map, List.getElem_map] at hlen
    exact hlen
  · rw [List.getD_eq_default rows [] (Nat.le_of_not_gt hi)]
    simp

end ForwardInsert

/-! ### Reverse Edelman--Greene Row Insertion -/

section ReverseInsert

/-- **Edelman--Greene reverse row insertion** from the end of row `k`: remove the last entry of
row `k` (deleting the row if it becomes empty) and move it upward row by row via
`egReverseRowBump`, returning the resulting tableau and the letter ejected from the top row. -/
@[expose]
def egReverseRowInsert : ℕ → List (List ℕ) → List (List ℕ) × ℕ
  | _, [] => ([], 0)
  | 0, row :: rows =>
    (if row.dropLast = [] then rows else row.dropLast :: rows, row.getLast?.getD 0)
  | k + 1, row :: rows =>
    let res := egReverseRowInsert k rows
    let bump := egReverseRowBump res.2 row
    (bump.1 :: res.1, bump.2)

/-- Defining equation for `EdelmanGreene.egReverseRowInsert`. -/
theorem egReverseRowInsert_def (k : ℕ) (T : List (List ℕ)) :
    egReverseRowInsert k T = match k, T with
      | _, [] => ([], 0)
      | 0, row :: rows =>
        (if row.dropLast = [] then rows else row.dropLast :: rows, row.getLast?.getD 0)
      | k + 1, row :: rows =>
        let res := egReverseRowInsert k rows
        let bump := egReverseRowBump res.2 row
        (bump.1 :: res.1, bump.2) := by cases k <;> cases T <;> rfl

@[simp, grind =]
theorem egReverseRowInsert_nil (k : ℕ) : egReverseRowInsert k [] = ([], 0) := by cases k <;> rfl

theorem egReverseRowInsert_zero_cons (row : List ℕ) (rows : List (List ℕ)) :
    egReverseRowInsert 0 (row :: rows) =
      (if row.dropLast = [] then rows else row.dropLast :: rows, row.getLast?.getD 0) := (rfl)

theorem egReverseRowInsert_succ_cons (k : ℕ) (row : List ℕ) (rows : List (List ℕ)) :
    egReverseRowInsert (k + 1) (row :: rows) =
      ((egReverseRowBump (egReverseRowInsert k rows).2 row).1 :: (egReverseRowInsert k rows).1,
        (egReverseRowBump (egReverseRowInsert k rows).2 row).2) := (rfl)

/-- **Reverse Edelman--Greene insertion undoes forward insertion** on any list of nonempty strictly
increasing rows. -/
theorem egReverseRowInsert_egRowInsert (x : ℕ) {rows : List (List ℕ)} (hne : [] ∉ rows)
    (hpw : ∀ row ∈ rows, row.Pairwise (· < ·)) :
    egReverseRowInsert (egRowInsertIndex x rows) (egRowInsert x rows) = (rows, x) := by
  induction rows generalizing x with
  | nil => simp [egReverseRowInsert_zero_cons]
  | cons row rows ih =>
    have hrow : row ≠ [] := fun h ↦ hne (h ▸ mem_cons_self)
    cases hb : (egRowBump x row).2 with
    | none =>
      rw [egRowInsert_cons_of_eq_none rows hb, egRowInsertIndex_cons_of_eq_none rows hb,
        egRowBump_of_forall_le x row ((egRowBump_snd_eq_none_iff x row).mp hb),
        egReverseRowInsert_zero_cons]
      simp [hrow]
    | some y =>
      have ih' := ih y (fun h ↦ hne (mem_cons_of_mem _ h))
        (fun r hr ↦ hpw r (mem_cons_of_mem _ hr))
      rw [egRowInsert_cons_of_eq_some rows hb, egRowInsertIndex_cons_of_eq_some rows hb,
        egReverseRowInsert_succ_cons, ih']
      dsimp only
      rw [egReverseRowBump_egRowBump (hpw row mem_cons_self) hb]

private structure EGReverseStep (L L' : List ℕ) (c : ℕ) (hc : c < L.length) : Prop where
  length_le : L'.length ≤ L.length
  getElem_le : ∀ (j : ℕ) (h₁ : j < L.length) (h₂ : j < L'.length), L[j] ≤ L'[j]
  step_cond :
    (∀ (j : ℕ) (h₂ : j < L'.length), c ≤ j → L[c] < L'[j]) ∨
      (L' = L ∧ ∃ hc1 : c + 1 < L.length, L[c + 1] = L[c] + 1)

private theorem egReverseStep_egReverseRowBump {n : ℕ} {U L L' : List ℕ} {c : ℕ}
    {hc : c < L.length} (hUL : U.IsRowAbove L) (hU : U.Pairwise (· < ·))
    (hL : L.Pairwise (· < ·)) (hUb : ∀ a ∈ U, a < n - 1) (hLb : ∀ a ∈ L, a < n - 1)
    (hred : (permCoxeterSystem n).IsReduced (toFinWord n (L[c] :: U)))
    (hstep : EGReverseStep L L' c hc) :
    ∃ d, ∃ hd : d < U.length, (egReverseRowBump L[c] U).2 = U[d] ∧
      (egReverseRowBump L[c] U).1.Pairwise (· < ·) ∧
      (egReverseRowBump L[c] U).1.IsRowAbove L' ∧
      EGReverseStep U (egReverseRowBump L[c] U).1 d hd := by
  have hcU : c < U.length := hc.trans_le hUL.length_le
  have hex : ∃ z ∈ U, z < L[c] := ⟨U[c], getElem_mem hcU, hUL.getElem_lt c hcU hc⟩
  have hLc_b : L[c] < n - 1 := hLb _ (getElem_mem hc)
  have hUpw' := pairwise_lt_egReverseRowBump_of_isReduced hLc_b hU hUb hex hred
  have hne : (reverseRowBump L[c] U).2 ≠ none := by
    rw [ne_eq, reverseRowBump_snd_eq_none_iff]
    push Not
    exact hex
  obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.mp hne
  obtain ⟨d, hd, hU', hUd, hpost, hxy⟩ := exists_set_of_reverseRowBump_snd_eq_some hx
  have hcd : c ≤ d := by
    by_contra hcon
    exact absurd (hpost c hcU (by omega)) (not_le.mpr (hUL.getElem_lt c hcU hc))
  have hrb_eq : reverseRowBump L[c] U = (U.set d L[c], some x) := Prod.ext hU' hx
  have heg_eq : egReverseRowBump L[c] U =
      if L[c] = x + 1 ∧ L[c] ∈ U then (U, x) else (U.set d L[c], x) := by
    rw [egReverseRowBump_def, hrb_eq]
  refine ⟨d, hd, by rw [heg_eq]; split_ifs <;> exact hUd.symm, hUpw', ?_, ?_⟩
  · rw [heg_eq]
    split_ifs with hcond
    · refine ⟨hstep.length_le.trans hUL.length_le, fun j hu hl ↦ ?_⟩
      exact (hUL.getElem_lt j hu (hl.trans_le hstep.length_le)).trans_le
        (hstep.getElem_le j (hl.trans_le hstep.length_le) hl)
    · refine ⟨by simpa using hstep.length_le.trans hUL.length_le, fun j hu hl ↦ ?_⟩
      simp only [List.length_set] at hu
      rw [getElem_set]
      split_ifs with hdj
      · subst hdj
        rcases hstep.step_cond with hlt | ⟨rfl, hc1, hLc1⟩
        · exact hlt d hl hcd
        · have hc1_U : c + 1 < U.length := hc1.trans_le hUL.length_le
          have hU1 : U[c + 1] < L'[c + 1] := hUL.getElem_lt (c + 1) hc1_U hc1
          have hU1_le : U[c + 1] ≤ L'[c] := by omega
          rcases lt_or_eq_of_le hU1_le with hU1_lt | hU1_eq
          · have hcd_lt : c + 1 ≤ d := by
              by_contra hcon
              have hpost1 := hpost (c + 1) hc1_U (by omega)
              omega
            exact (sortedLT_iff_pairwise.mpr hL).getElem_lt_getElem_iff.mpr (by omega)
          · exfalso
            have h_lt : d < c + 1 := (sortedLT_iff_pairwise.mpr hU).getElem_lt_getElem_iff.mp
              (by rw [hUd, hU1_eq]; exact hxy)
            have heg_eq' : (egReverseRowBump L'[c] U).1 = U.set d L'[c] := by
              rw [heg_eq, ite_eq_right (fun hc ↦ absurd hc hcond)]
            have hpw_set : (U.set d L'[c]).Pairwise (· < ·) := heg_eq' ▸ hUpw'
            have hbad : (U.set d L'[c])[d]'(by simpa using hd) <
                (U.set d L'[c])[c + 1]'(by simpa using hc1_U) :=
              (sortedLT_iff_pairwise.mpr hpw_set).getElem_lt_getElem_iff.mpr h_lt
            rw [getElem_set_self, getElem_set_ne (by omega : d ≠ c + 1), hU1_eq] at hbad
            exact lt_irrefl _ hbad
      · exact (hUL.getElem_lt j hu (hl.trans_le hstep.length_le)).trans_le
          (hstep.getElem_le j (hl.trans_le hstep.length_le) hl)
  · rw [heg_eq]
    split_ifs with hcond
    · refine ⟨le_rfl, fun _ _ _ ↦ le_rfl, Or.inr ⟨rfl, ?_⟩⟩
      rcases hcond with ⟨hx1, hymem⟩
      obtain ⟨d', hd', hUd'⟩ := getElem_of_mem hymem
      have hd_lt : d < d' := (sortedLT_iff_pairwise.mpr hU).getElem_lt_getElem_iff.mp
        (by rw [hUd, hUd']; exact hxy)
      have hd'_le : d' ≤ d + 1 := by
        by_contra hcon
        have hpost1 := hpost (d + 1) (by omega) (by omega)
        have hlt1 : U[d + 1]'(by omega) < U[d']'hd' :=
          (sortedLT_iff_pairwise.mpr hU).getElem_lt_getElem_iff.mpr (by omega)
        omega
      have : d' = d + 1 := by omega
      subst this
      exact ⟨hd', by rw [hUd', hx1, hUd]⟩
    · refine ⟨by simp, fun j _ _ ↦ ?_, Or.inl fun j h₂ hdj ↦ ?_⟩
      · rw [getElem_set]
        split_ifs with hdj
        · subst hdj; exact hUd ▸ hxy.le
        · exact le_rfl
      · simp only [List.length_set] at h₂
        rw [getElem_set]
        split_ifs with hdj'
        · exact hUd ▸ hxy
        · exact hUd ▸ hxy.trans_le (hpost j h₂ (by omega))

private theorem exists_egReverseRowInsert_zero {n : ℕ} {row : List ℕ} {rows : List (List ℕ)}
    (h : (row :: rows).IsEGTableauRows) (hbound : ∀ a ∈ (row :: rows).flatten, a < n - 1)
    (hred : (permCoxeterSystem n).IsReduced (egFinRowWord n (row :: rows)))
    (hk : (rows.headD []).length < row.length) :
    ∃ c, ∃ hc : c < row.length, ∃ hx : (egReverseRowInsert 0 (row :: rows)).2 < n - 1,
      (egReverseRowInsert 0 (row :: rows)).2 = row[c] ∧
        (egReverseRowInsert 0 (row :: rows)).1.IsEGTableauRows ∧
        (∀ a ∈ (egReverseRowInsert 0 (row :: rows)).1.flatten, a < n - 1) ∧
        EGReverseStep row ((egReverseRowInsert 0 (row :: rows)).1.headD []) c hc ∧
        egRowInsert (egReverseRowInsert 0 (row :: rows)).2
          (egReverseRowInsert 0 (row :: rows)).1 = row :: rows ∧
        egRowInsertIndex (egReverseRowInsert 0 (row :: rows)).2
          (egReverseRowInsert 0 (row :: rows)).1 = 0 ∧
        (egReverseRowInsert 0 (row :: rows)).1.flatten.length + 1 =
          (row :: rows).flatten.length ∧
        (permCoxeterSystem n).wordProd (egFinRowWord n (egReverseRowInsert 0 (row :: rows)).1 ++
          [⟨(egReverseRowInsert 0 (row :: rows)).2, hx⟩]) =
          (permCoxeterSystem n).wordProd (egFinRowWord n (row :: rows)) ∧
        (permCoxeterSystem n).IsReduced
          (egFinRowWord n (egReverseRowInsert 0 (row :: rows)).1) := by
  obtain ⟨hne, hpw, habove, hrows⟩ := isEGTableauRows_cons.mp h
  have hrow_b : ∀ a ∈ row, a < n - 1 := fun a ha ↦ hbound a (mem_flatten_of_mem mem_cons_self ha)
  have hrows_b : ∀ a ∈ rows.flatten, a < n - 1 := fun a ha ↦ hbound a (by simp [ha])
  have hlen : 0 < row.length := length_pos_iff.mpr hne
  have hlast : row.dropLast ++ [row[row.length - 1]] = row := by
    simpa only [getLast_eq_getElem] using dropLast_concat_getLast hne
  have hx_b : row[row.length - 1] < n - 1 := hrow_b _ (getElem_mem _)
  have hlt_drop : ∀ z ∈ row.dropLast, z ≤ row[row.length - 1] := by
    have hpw' := hpw; rw [← hlast, pairwise_append] at hpw'
    exact fun z hz ↦ (hpw'.2.2 z hz _ mem_cons_self).le
  have hgetLast : row.getLast?.getD 0 = row[row.length - 1] := by
    rw [getLast?_eq_getElem?, getElem?_eq_getElem (by omega), Option.getD_some]
  have hx_rev : (egReverseRowInsert 0 (row :: rows)).2 < n - 1 := by
    rw [egReverseRowInsert_zero_cons, hgetLast]; exact hx_b
  have hk0 : (rows.getD 0 []).length < row.length := by cases rows <;> simpa using hk
  refine ⟨row.length - 1, by omega, hx_rev, by rw [egReverseRowInsert_zero_cons, hgetLast], ?_⟩
  by_cases hd : row.dropLast = []
  · obtain rfl := h.isTableauRows.eq_nil_of_dropLast_eq_nil hk0 hd
    have hrow1 : row = [row[row.length - 1]] := by simpa [hd] using hlast.symm
    have hsingle : egFinRowWord n [row] = [⟨row[row.length - 1], hx_b⟩] := by
      rw [egFinRowWord_cons, egFinRowWord_nil, nil_append]
      conv_lhs => rw [hrow1]
      rw [toFinWord_cons_of_lt hx_b, toFinWord_nil]
    simp only [egReverseRowInsert_zero_cons, ite_eq_left hd, hgetLast, headD_nil]
    refine ⟨isEGTableauRows_nil, by simp,
      ⟨by simp, fun _ _ h₂ ↦ absurd h₂ (by simp), Or.inl fun _ h₂ _ ↦ absurd h₂ (by simp)⟩,
      by simpa using congrArg (fun r ↦ [r]) hrow1.symm, by simp, by rw [hrow1]; simp,
      by rw [hsingle]; simp, by simp [CoxeterSystem.IsReduced]⟩
  · simp only [egReverseRowInsert_zero_cons, ite_eq_right hd, hgetLast]
    have htab' : (row.dropLast :: rows).IsEGTableauRows := by
      refine isEGTableauRows_cons.mpr ⟨hd, hpw.sublist (dropLast_sublist _), ?_, hrows⟩
      cases rows with
      | nil => exact isRowAbove_nil _
      | cons lower rest =>
        simp only [headD_cons] at hk ⊢
        refine ⟨by rw [length_dropLast]; omega, fun j hu hl ↦ ?_⟩
        rw [getElem_dropLast]; exact habove.getElem_lt j (by omega) hl
    have hb' : ∀ a ∈ (row.dropLast :: rows).flatten, a < n - 1 := fun a ha ↦ by
      rw [flatten_cons, mem_append] at ha
      exact ha.elim (fun h ↦ hrow_b a ((dropLast_sublist _).mem h)) (hrows_b a)
    have hfin_eq : egFinRowWord n (row.dropLast :: rows) ++
        [⟨row[row.length - 1], hx_b⟩] = egFinRowWord n (row :: rows) := by
      rw [egFinRowWord_cons, egFinRowWord_cons, append_assoc]
      congr 1; conv_rhs => rw [← hlast]
      rw [toFinWord_append, toFinWord_cons_of_lt hx_b, toFinWord_nil]
    have hred' : (permCoxeterSystem n).IsReduced (egFinRowWord n (row.dropLast :: rows)) := by
      rw [← hfin_eq] at hred
      have ht := hred.take (egFinRowWord n (row.dropLast :: rows)).length
      rwa [take_left] at ht
    refine ⟨htab', hb', ⟨by simp, fun _ _ _ ↦ by simp [getElem_dropLast],
      Or.inl fun j h₂ _ ↦ by simp at h₂; omega⟩, ?_, ?_, ?_, by rw [hfin_eq], hred'⟩
    · rw [egRowInsert_cons_of_eq_none rows ((egRowBump_snd_eq_none_iff _ _).mpr hlt_drop),
        egRowBump_of_forall_le _ _ hlt_drop, hlast]
    · exact egRowInsertIndex_cons_of_eq_none rows ((egRowBump_snd_eq_none_iff _ _).mpr hlt_drop)
    · have hflat : row.dropLast.length + 1 = row.length := by
        simpa using congrArg List.length hlast
      simp only [flatten_cons, length_append]; omega

private theorem exists_egReverseRowInsert_invariant {n k : ℕ} {rows : List (List ℕ)}
    (h : rows.IsEGTableauRows) (hbound : ∀ a ∈ rows.flatten, a < n - 1)
    (hred : (permCoxeterSystem n).IsReduced (egFinRowWord n rows))
    (hk : (rows.getD (k + 1) []).length < (rows.getD k []).length) :
    ∃ c, ∃ hc : c < (rows.headD []).length, ∃ hx : (egReverseRowInsert k rows).2 < n - 1,
      (egReverseRowInsert k rows).2 = (rows.headD [])[c] ∧
        (egReverseRowInsert k rows).1.IsEGTableauRows ∧
        (∀ a ∈ (egReverseRowInsert k rows).1.flatten, a < n - 1) ∧
        EGReverseStep (rows.headD []) ((egReverseRowInsert k rows).1.headD []) c hc ∧
        egRowInsert (egReverseRowInsert k rows).2 (egReverseRowInsert k rows).1 = rows ∧
        egRowInsertIndex (egReverseRowInsert k rows).2 (egReverseRowInsert k rows).1 = k ∧
        (egReverseRowInsert k rows).1.flatten.length + 1 = rows.flatten.length ∧
        (permCoxeterSystem n).wordProd (egFinRowWord n (egReverseRowInsert k rows).1 ++
          [⟨(egReverseRowInsert k rows).2, hx⟩]) =
          (permCoxeterSystem n).wordProd (egFinRowWord n rows) ∧
        (permCoxeterSystem n).IsReduced (egFinRowWord n (egReverseRowInsert k rows).1) := by
  induction rows generalizing k with
  | nil => simp at hk
  | cons row rows ih =>
    cases k with
    | zero =>
      have hk0 : (rows.headD []).length < row.length := by cases rows <;> simpa using hk
      exact exists_egReverseRowInsert_zero h hbound hred hk0
    | succ k =>
      obtain ⟨hne, hpw, habove, hrows⟩ := isEGTableauRows_cons.mp h
      have hrow_b : ∀ a ∈ row, a < n - 1 := fun a ha ↦
        hbound a (mem_flatten_of_mem mem_cons_self ha)
      have hrows_b : ∀ a ∈ rows.flatten, a < n - 1 := fun a ha ↦ hbound a (by simp [ha])
      have hred_rows : (permCoxeterSystem n).IsReduced (egFinRowWord n rows) := by
        rw [egFinRowWord_cons] at hred
        simpa using hred.take (egFinRowWord n rows).length
      obtain ⟨c, hc, hy_rev, hret, htab, hb_rows, hstep, hins, hidx, hlen_flat, hwp_rows,
          hred_rows'⟩ := ih hrows hrows_b hred_rows (by simpa using hk)
      have hred_y_row : (permCoxeterSystem n).IsReduced
          (toFinWord n ((rows.headD [])[c] :: row)) := by
        have hswap_red : (permCoxeterSystem n).IsReduced
            (egFinRowWord n (egReverseRowInsert k rows).1 ++
              toFinWord n ((egReverseRowInsert k rows).2 :: row)) := by
          refine isReduced_of_wordProd_eq_of_length_eq (permCoxeterSystem n) hred ?_ ?_
          · rw [egFinRowWord_cons, (permCoxeterSystem n).wordProd_append,
              (permCoxeterSystem n).wordProd_append, ← hwp_rows,
              (permCoxeterSystem n).wordProd_append, mul_assoc]
            congr 1
            rw [toFinWord_cons_of_lt hy_rev, ← singleton_append,
              (permCoxeterSystem n).wordProd_append]
          · have hb1 : ∀ a ∈ (egReverseRowInsert k rows).2 :: row, a < n - 1 := fun a ha ↦
              (mem_cons.mp ha).elim (· ▸ hy_rev) (hrow_b a)
            rw [length_append, length_toFinWord hb1, length_cons, length_egFinRowWord hb_rows,
              egFinRowWord_cons, length_append, length_egFinRowWord hrows_b,
              length_toFinWord hrow_b]; omega
        rw [hret] at hswap_red
        simpa using hswap_red.drop (egFinRowWord n (egReverseRowInsert k rows).1).length
      have hLpw : (rows.headD []).Pairwise (· < ·) := by
        cases rows with
        | nil => simp at hc
        | cons lower _ => exact hrows.pairwise_lt lower mem_cons_self
      have hLb : ∀ a ∈ rows.headD [], a < n - 1 := fun a ha ↦ hrows_b a (by
        cases rows with | nil => simp at hc | cons _ _ => exact mem_flatten_of_mem mem_cons_self ha)
      obtain ⟨d, hd, hx, hUpw', hU, hstep'⟩ :=
        egReverseStep_egReverseRowBump habove hpw hLpw hrow_b hLb hred_y_row hstep
      have hex_row : ∃ z ∈ row, z < (rows.headD [])[c] :=
        ⟨row[c]'(hc.trans_le habove.length_le), getElem_mem _, habove.getElem_lt c _ hc⟩
      have hfwd := egRowBump_egReverseRowBump hpw hex_row
      rw [← hret] at hx hUpw' hU hstep' hfwd
      have hx_b : (egReverseRowBump (egReverseRowInsert k rows).2 row).2 < n - 1 :=
        hrow_b _ (hx ▸ getElem_mem hd)
      have hx_b' : (egReverseRowInsert (k + 1) (row :: rows)).2 < n - 1 := by
        rw [egReverseRowInsert_succ_cons]; exact hx_b
      have hb_row' : ∀ a ∈ (egReverseRowBump (egReverseRowInsert k rows).2 row).1, a < n - 1 :=
        fun a ha ↦ (mem_egReverseRowBump_fst_subset ha).elim (· ▸ hy_rev) (hrow_b a)
      have hwp_row := wordProd_toFinWord_egReverseRowBump_append hy_rev hpw hrow_b
        (hret ▸ hex_row) (hret ▸ hred_y_row)
      have hval : (egReverseRowInsert (k + 1) (row :: rows)).2 =
          (egReverseRowBump (egReverseRowInsert k rows).2 row).2 := by
        rw [egReverseRowInsert_succ_cons]
      have hfst : (egReverseRowInsert (k + 1) (row :: rows)).1 =
          (egReverseRowBump (egReverseRowInsert k rows).2 row).1 ::
            (egReverseRowInsert k rows).1 := by rw [egReverseRowInsert_succ_cons]
      have hfin_eq : (⟨(egReverseRowInsert (k + 1) (row :: rows)).2, hx_b'⟩ : Fin (n - 1)) =
          ⟨(egReverseRowBump (egReverseRowInsert k rows).2 row).2, hx_b⟩ := Fin.ext hval
      have hwp_all :
          (permCoxeterSystem n).wordProd
              (egFinRowWord n (egReverseRowInsert (k + 1) (row :: rows)).1 ++
                [⟨(egReverseRowInsert (k + 1) (row :: rows)).2, hx_b'⟩]) =
            (permCoxeterSystem n).wordProd (egFinRowWord n (row :: rows)) := by
        rw [hfst, hfin_eq, egFinRowWord_cons, append_assoc, (permCoxeterSystem n).wordProd_append,
          ← toFinWord_nil (n := n), ← toFinWord_cons_of_lt hx_b, ← toFinWord_append, hwp_row,
          toFinWord_cons_of_lt hy_rev, ← singleton_append, (permCoxeterSystem n).wordProd_append,
          ← mul_assoc, ← (permCoxeterSystem n).wordProd_append, hwp_rows,
          ← (permCoxeterSystem n).wordProd_append, ← egFinRowWord_cons]
      have hred_new :
          (permCoxeterSystem n).IsReduced
            (egFinRowWord n (egReverseRowInsert (k + 1) (row :: rows)).1) := by
        have hb_all : ∀ a ∈ (egReverseRowInsert (k + 1) (row :: rows)).1.flatten, a < n - 1 := by
          intro a ha; rw [hfst, flatten_cons, mem_append] at ha
          exact ha.elim (hb_row' a) (hb_rows a)
        have hfull : (permCoxeterSystem n).IsReduced
            (egFinRowWord n (egReverseRowInsert (k + 1) (row :: rows)).1 ++
              [⟨(egReverseRowInsert (k + 1) (row :: rows)).2, hx_b'⟩]) := by
          refine isReduced_of_wordProd_eq_of_length_eq (permCoxeterSystem n) hred hwp_all ?_
          rw [length_append, length_singleton, length_egFinRowWord hb_all,
            length_egFinRowWord hbound, hfst, flatten_cons, flatten_cons, length_append,
            length_append, length_egReverseRowBump, ← hlen_flat]; omega
        simpa using hfull.take (egFinRowWord n (egReverseRowInsert (k + 1) (row :: rows)).1).length
      refine ⟨d, hd, hx_b', hval.trans hx, ?_, fun a ha ↦ ?_, hstep', ?_, ?_, ?_, hwp_all, hred_new⟩
      · rw [hfst]
        refine isEGTableauRows_cons.mpr ⟨?_, hUpw', hU, htab⟩
        intro h0; have := length_egReverseRowBump (egReverseRowInsert k rows).2 row
        rw [h0] at this; exact hne (length_eq_zero_iff.mp (by simpa using this.symm))
      · rw [hfst, flatten_cons, mem_append] at ha; exact ha.elim (hb_row' a) (hb_rows a)
      · rw [hfst, hval, egRowInsert_cons_of_eq_some _ (congrArg Prod.snd hfwd),
          congrArg Prod.fst hfwd, hins]
      · rw [hfst, hval, egRowInsertIndex_cons_of_eq_some _ (congrArg Prod.snd hfwd), hidx]
      · rw [hfst, flatten_cons, flatten_cons, length_append, length_append, length_egReverseRowBump]
        omega

/-- **Forward insertion undoes reverse insertion at a corner**: if `rows` is a reduced
`IsEGTableauRows` and row `k + 1` is strictly shorter than row `k`, then `egReverseRowInsert k rows`
returns a reduced `IsEGTableauRows` `rows'` and a letter `x < n - 1` whose forward insertion
recovers `rows` at row `k` and preserves `wordProd` of `egFinRowWord`. -/
theorem exists_egReverseRowInsert_of_isEGTableauRows {n k : ℕ} {rows : List (List ℕ)}
    (h : rows.IsEGTableauRows) (hbound : ∀ a ∈ rows.flatten, a < n - 1)
    (hred : (permCoxeterSystem n).IsReduced (egFinRowWord n rows))
    (hk : (rows.getD (k + 1) []).length < (rows.getD k []).length) :
    ∃ hx : (egReverseRowInsert k rows).2 < n - 1,
      (egReverseRowInsert k rows).1.IsEGTableauRows ∧
      (∀ a ∈ (egReverseRowInsert k rows).1.flatten, a < n - 1) ∧
      egRowInsert (egReverseRowInsert k rows).2 (egReverseRowInsert k rows).1 = rows ∧
      egRowInsertIndex (egReverseRowInsert k rows).2 (egReverseRowInsert k rows).1 = k ∧
      (egReverseRowInsert k rows).1.flatten.length + 1 = rows.flatten.length ∧
      (permCoxeterSystem n).wordProd (egFinRowWord n (egReverseRowInsert k rows).1 ++
        [⟨(egReverseRowInsert k rows).2, hx⟩]) =
        (permCoxeterSystem n).wordProd (egFinRowWord n rows) ∧
      (permCoxeterSystem n).IsReduced (egFinRowWord n (egReverseRowInsert k rows).1) := by
  obtain ⟨_, _, hx, _, htab, hb', -, hins, hidx, hlen_flat, hwp, hred'⟩ :=
    exists_egReverseRowInsert_invariant h hbound hred hk
  exact ⟨hx, htab, hb', hins, hidx, hlen_flat, hwp, hred'⟩

end ReverseInsert
end EdelmanGreene
