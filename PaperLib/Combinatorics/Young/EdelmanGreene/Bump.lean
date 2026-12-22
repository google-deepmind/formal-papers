/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Combinatorics.Young.Schensted.Basic
public import TauCeti.GroupTheory.Perm.Coxeter

/-!
# Strictly Increasing Tableaux and Edelman--Greene Row Bumping

This module develops strictly increasing tableau rows (`List.IsEGTableauRows`), Edelman--Greene
forward and reverse row bumping (`EdelmanGreene.egRowBump`, `EdelmanGreene.egReverseRowBump`),
bounded
lifts to `Fin (n - 1)` (`EdelmanGreene.toFinWord`), and the one-row Coxeter invariance and
strict-increase preservation theorems in `TauCeti.permCoxeterSystem n`:

1. **Strictly increasing tableaux (`List.IsEGTableauRows`)**: rows are nonempty and strictly
   increasing (`row.Pairwise (· < ·)`), and consecutive rows satisfy `List.IsRowAbove`, so
   `IsEGTableauRows` refines `List.IsTableauRows`.
2. **Edelman--Greene row bumping (`EdelmanGreene.egRowBump`, `EdelmanGreene.egReverseRowBump`)**: if
`y` is
   the first entry `> x` in `row`, `egRowBump` returns `(row, some (x + 1))` when `y = x + 1` and
   `x ∈ row`, and otherwise replaces `y` with `x`; `egReverseRowBump` performs the inverse
   operation from the right. Both are proven two-sided inverses on strictly increasing rows
   (`EdelmanGreene.egReverseRowBump_egRowBump`, `EdelmanGreene.egRowBump_egReverseRowBump`).
3. **One-row Coxeter invariance**: via `EdelmanGreene.toFinWord`, `egRowBump` and `egReverseRowBump`
   preserve strict increase when the relevant word is reduced in `TauCeti.permCoxeterSystem n`,
   and preserve the permutation product in `Equiv.Perm (Fin n)`.

## Main declarations

- `List.IsEGTableauRows`, `List.isEGTableauRows_def`, `List.IsEGTableauRows.isTableauRows`,
  `List.isEGTableauRows_cons`, `List.IsEGTableauRows.tail`: strictly increasing tableau rows.
- `EdelmanGreene.egRowBump`, `EdelmanGreene.egReverseRowBump`,
  `EdelmanGreene.egRowBump_eq_some_iff`,
  `EdelmanGreene.egReverseRowBump_eq_iff_of_exists_lt`, `EdelmanGreene.egReverseRowBump_egRowBump`,
  `EdelmanGreene.egRowBump_egReverseRowBump`: Edelman--Greene forward and reverse row bumping.
- `EdelmanGreene.toFinWord`, `EdelmanGreene.pairwise_lt_egRowBump_of_isReduced`,
  `EdelmanGreene.wordProd_toFinWord_cons_egRowBump`,
  `EdelmanGreene.pairwise_lt_egReverseRowBump_of_isReduced`,
  `EdelmanGreene.wordProd_toFinWord_egReverseRowBump_append`: bounded Coxeter word bridge and one-
  row
  invariance theorems.

## References

* P. Edelman and C. Greene, *Balanced tableaux*, Adv. Math. 63 (1987), 42--99.
* R. P. Stanley, *On the number of reduced decompositions of elements of Coxeter groups*,
  European J. Combin. 5 (1984), 359--372.
* Alex Bouquet, Andrés R. Vindas-Meléndez, *Combinatorial Results on Barcode Lattices*,
  arXiv:2312.08705 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace List

/-- The rows, listed from top to bottom, of an Edelman--Greene (strictly increasing) tableau:
every row is nonempty and strictly increasing, and every row sits on top of the next one in the
sense of `List.IsRowAbove` (row lengths weakly decrease and columns strictly increase). -/
structure IsEGTableauRows (rows : List (List ℕ)) : Prop where
  /-- No row is empty. -/
  nil_notMem : [] ∉ rows
  /-- Every row is strictly increasing. -/
  pairwise_lt : ∀ row ∈ rows, row.Pairwise (· < ·)
  /-- Every row sits on top of the next one. -/
  isChain : rows.IsChain IsRowAbove

/-- Defining conjunction for `List.IsEGTableauRows`. -/
theorem isEGTableauRows_def (rows : List (List ℕ)) :
    rows.IsEGTableauRows ↔
      [] ∉ rows ∧ (∀ row ∈ rows, row.Pairwise (· < ·)) ∧ rows.IsChain IsRowAbove :=
  ⟨fun h ↦ ⟨h.nil_notMem, h.pairwise_lt, h.isChain⟩, fun h ↦ ⟨h.1, h.2.1, h.2.2⟩⟩

/-- Every strictly increasing tableau is in particular a semistandard tableau
(`List.IsTableauRows`). -/
theorem IsEGTableauRows.isTableauRows {rows : List (List ℕ)} (h : rows.IsEGTableauRows) :
    rows.IsTableauRows :=
  ⟨h.nil_notMem, fun row hrow ↦ (sortedLT_iff_pairwise.mpr (h.pairwise_lt row hrow)).sortedLE,
    h.isChain⟩

/-- Every row of an Edelman--Greene tableau is strictly increasing (`List.SortedLT`). -/
theorem IsEGTableauRows.sortedLT {rows : List (List ℕ)} (h : rows.IsEGTableauRows)
    {row : List ℕ} (hrow : row ∈ rows) : row.SortedLT :=
  sortedLT_iff_pairwise.mpr (h.pairwise_lt row hrow)

/-- Every row of an Edelman--Greene tableau has no duplicate entries. -/
theorem IsEGTableauRows.nodup {rows : List (List ℕ)} (h : rows.IsEGTableauRows)
    {row : List ℕ} (hrow : row ∈ rows) : row.Nodup :=
  (h.sortedLT hrow).nodup

/-- The empty list of rows is an Edelman--Greene tableau. -/
@[simp]
theorem isEGTableauRows_nil : IsEGTableauRows [] :=
  ⟨by simp, by simp, .nil⟩

/-- A list `row :: rows` is an Edelman--Greene tableau iff `row` is nonempty and strictly
increasing, sits above `rows.headD []`, and `rows` is an Edelman--Greene tableau. -/
theorem isEGTableauRows_cons {row : List ℕ} {rows : List (List ℕ)} :
    IsEGTableauRows (row :: rows) ↔
      row ≠ [] ∧ row.Pairwise (· < ·) ∧ row.IsRowAbove (rows.headD []) ∧
        IsEGTableauRows rows := by
  constructor
  · intro h
    obtain ⟨hne, -, hab, hrows⟩ := isTableauRows_cons.mp h.isTableauRows
    exact ⟨hne, h.pairwise_lt row mem_cons_self, hab,
      ⟨fun hm ↦ h.nil_notMem (mem_cons_of_mem _ hm),
        fun r hr ↦ h.pairwise_lt r (mem_cons_of_mem _ hr),
        (isChain_cons.mp h.isChain).2⟩⟩
  · rintro ⟨hne, hpw, hab, hrows⟩
    have htab : (row :: rows).IsTableauRows :=
      isTableauRows_cons.mpr ⟨hne, (sortedLT_iff_pairwise.mpr hpw).sortedLE, hab,
        hrows.isTableauRows⟩
    refine ⟨htab.nil_notMem, fun r hr ↦ ?_, htab.isChain⟩
    rcases mem_cons.mp hr with rfl | hr
    · exact hpw
    · exact hrows.pairwise_lt r hr

/-- Deleting the first row of an Edelman--Greene tableau leaves an Edelman--Greene tableau. -/
theorem IsEGTableauRows.tail {row : List ℕ} {rows : List (List ℕ)}
    (h : IsEGTableauRows (row :: rows)) : IsEGTableauRows rows :=
  (isEGTableauRows_cons.mp h).2.2.2

end List

namespace EdelmanGreene

open TauCeti

open List

/-! ### Edelman--Greene Row Bumping and Reverse Row Bumping -/

section RowBump

/-- **Edelman--Greene row bumping** of `x` into `row`:
if `y` is the first entry of `row` strictly greater than `x`, then if `y = x + 1` and `x ∈ row`,
return `(row, some (x + 1))`; otherwise replace `y` with `x` and return `(..., some y)`.
If no entry of `row` exceeds `x`, append `x` and return `(row ++ [x], none)`. -/
@[expose]
def egRowBump (x : ℕ) (row : List ℕ) : List ℕ × Option ℕ :=
  match rowBump x row with
  | (row', some y) => if y = x + 1 ∧ x ∈ row then (row, some (x + 1)) else (row', some y)
  | (_, none) => (row ++ [x], none)

/-- Defining equation for `EdelmanGreene.egRowBump`. -/
theorem egRowBump_def (x : ℕ) (row : List ℕ) :
    egRowBump x row =
      match rowBump x row with
      | (row', some y) => if y = x + 1 ∧ x ∈ row then (row, some (x + 1)) else (row', some y)
      | (_, none) => (row ++ [x], none) := (rfl)

@[simp, grind =]
theorem egRowBump_nil (x : ℕ) : egRowBump x [] = ([x], none) := by
  rw [egRowBump_def, rowBump_nil]
  rfl

@[simp, grind =]
theorem egRowBump_snd (x : ℕ) (row : List ℕ) : (egRowBump x row).2 = (rowBump x row).2 := by
  rw [egRowBump_def]
  cases rowBump x row with
  | mk row' o =>
    cases o with
    | none => simp
    | some y =>
      by_cases hc : y = x + 1 ∧ x ∈ row
      · simp [hc]
      · simp [hc]

@[grind =]
theorem egRowBump_snd_eq_none_iff (x : ℕ) (row : List ℕ) :
    (egRowBump x row).2 = none ↔ ∀ z ∈ row, z ≤ x := by
  rw [egRowBump_snd, rowBump_snd_eq_none_iff]

/-- If no entry of `row` exceeds `x`, `egRowBump` appends `x` and bumps `none`. -/
theorem egRowBump_of_forall_le (x : ℕ) (row : List ℕ) (h : ∀ z ∈ row, z ≤ x) :
    egRowBump x row = (row ++ [x], none) := by
  have hb : (rowBump x row).2 = none := (rowBump_snd_eq_none_iff x row).mpr h
  rw [egRowBump_def]
  cases hrb : rowBump x row with
  | mk row' o =>
    cases o with
    | none => rfl
    | some y => simp [hrb] at hb

/-- If `(egRowBump x row).2 = some y`, then `y` belonged to `row`. -/
theorem mem_of_egRowBump_snd_eq_some {x y : ℕ} {row : List ℕ}
    (h : (egRowBump x row).2 = some y) : y ∈ row :=
  mem_of_rowBump_snd_eq_some ((egRowBump_snd x row).symm.trans h)

/-- If `(egRowBump x row).2 = some y`, then `x < y`. -/
theorem lt_of_egRowBump_snd_eq_some {x y : ℕ} {row : List ℕ}
    (h : (egRowBump x row).2 = some y) : x < y :=
  lt_of_rowBump_snd_eq_some ((egRowBump_snd x row).symm.trans h)

/-- Every entry of `(egRowBump x row).1` either equals `x` or already belonged to `row`. -/
theorem mem_egRowBump_fst_subset {x a : ℕ} {row : List ℕ} (ha : a ∈ (egRowBump x row).1) :
    a = x ∨ a ∈ row := by
  rw [egRowBump_def] at ha
  cases hrb : rowBump x row with
  | mk row' o =>
    rw [hrb] at ha
    cases o with
    | none =>
      simp only [mem_append, mem_singleton] at ha
      exact ha.elim Or.inr Or.inl
    | some y =>
      dsimp only at ha
      split_ifs at ha with hc
      · exact Or.inr ha
      · have hp := (rowBump_perm x row).subset
        have hmem : a ∈ (rowBump x row).1 ++ (rowBump x row).2.toList :=
          mem_append_left _ (hrb ▸ ha)
        simpa [mem_cons] using hp hmem

/-- The length of `(egRowBump x row).1` equals `row.length` when bumping, and `row.length + 1`
when appending. -/
theorem length_egRowBump (x : ℕ) (row : List ℕ) :
    (egRowBump x row).1.length + (egRowBump x row).2.toList.length = row.length + 1 := by
  rw [egRowBump_snd]
  cases hrb : (rowBump x row).2 with
  | none =>
    have hle := (rowBump_snd_eq_none_iff x row).mp hrb
    rw [egRowBump_of_forall_le x row hle]
    simp
  | some y =>
    have hl := length_rowBump x row
    rw [hrb] at hl
    rw [egRowBump_def]
    cases hpair : rowBump x row with
    | mk row' o =>
      rw [hpair] at hrb hl
      dsimp only at hrb hl
      subst o
      dsimp only
      split_ifs <;> simp_all

/-- Full split characterization of `egRowBump` when a letter `y` is bumped. -/
theorem egRowBump_eq_some_iff (x y : ℕ) (row result : List ℕ) :
    egRowBump x row = (result, some y) ↔
      ∃ before after, row = before ++ y :: after ∧ (∀ z ∈ before, z ≤ x) ∧ x < y ∧
        result = if y = x + 1 ∧ x ∈ row then row else before ++ x :: after := by
  constructor
  · intro h
    have hs : (rowBump x row).2 = some y := (egRowBump_snd x row).symm.trans (congrArg Prod.snd h)
    obtain ⟨before, after, hrow, hout, hpre, hxy⟩ :=
      (rowBump_eq_some_iff x y row (rowBump x row).1).mp (Prod.ext rfl hs)
    refine ⟨before, after, hrow, hpre, hxy, ?_⟩
    have hf := congrArg Prod.fst h
    rw [egRowBump_def] at hf
    cases hpair : rowBump x row with
    | mk r' o =>
      rw [hpair] at hf hs hout
      dsimp only at hs hout
      subst o
      dsimp only at hf
      rw [← hf]
      split_ifs <;> simp [hout]
  · rintro ⟨before, after, hrow, hpre, hxy, rfl⟩
    have hrb : rowBump x row = (before ++ x :: after, some y) :=
      (rowBump_eq_some_iff x y row (before ++ x :: after)).mpr ⟨before, after, hrow, rfl, hpre, hxy⟩
    rw [egRowBump_def, hrb]
    dsimp only
    split_ifs with hc
    · simp [hc.1]
    · rfl

/-- **Edelman--Greene reverse row bumping** of `y` into `row`:
find the rightmost entry `x < y`; if `y = x + 1` and `y ∈ row`, return `(row, x)`; otherwise
replace that entry `x` with `y` and return `(..., x)`. If no entry of `row` is `< y`, return
`(row, y)`. -/
@[expose]
def egReverseRowBump (y : ℕ) (row : List ℕ) : List ℕ × ℕ :=
  match reverseRowBump y row with
  | (row', some x) => if y = x + 1 ∧ y ∈ row then (row, x) else (row', x)
  | (_, none) => (row, y)

/-- Defining equation for `EdelmanGreene.egReverseRowBump`. -/
theorem egReverseRowBump_def (y : ℕ) (row : List ℕ) :
    egReverseRowBump y row =
      match reverseRowBump y row with
      | (row', some x) => if y = x + 1 ∧ y ∈ row then (row, x) else (row', x)
      | (_, none) => (row, y) := (rfl)

private theorem exists_egReverseRowBump_of_exists_lt {y : ℕ} {row : List ℕ}
    (hex : ∃ z ∈ row, z < y) :
    ∃ before after x, row = before ++ x :: after ∧ (∀ z ∈ after, y ≤ z) ∧ x < y ∧
      egReverseRowBump y row =
        (if y = x + 1 ∧ y ∈ row then row else before ++ y :: after, x) := by
  have hne : (reverseRowBump y row).2 ≠ none := by
    rw [ne_eq, reverseRowBump_snd_eq_none_iff]
    push Not
    exact hex
  obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.mp hne
  obtain ⟨before, after, hrow, hout, hpost, hxy⟩ :=
    (reverseRowBump_eq_some_iff x y row (reverseRowBump y row).1).mp (Prod.ext rfl hx)
  refine ⟨before, after, x, hrow, hpost, hxy, ?_⟩
  rw [egReverseRowBump_def]
  cases hpair : reverseRowBump y row with
  | mk r' o =>
    rw [hpair] at hx hout
    dsimp only at hx hout
    subst o
    dsimp only
    split_ifs
    · rfl
    · exact Prod.ext hout rfl

/-- Split characterization of `egReverseRowBump` when `row` contains an entry strictly less than
`y`. -/
theorem egReverseRowBump_eq_iff_of_exists_lt {y : ℕ} {row : List ℕ} (hex : ∃ z ∈ row, z < y)
    {result : List ℕ} {x : ℕ} :
    egReverseRowBump y row = (result, x) ↔
      ∃ before after, row = before ++ x :: after ∧ (∀ z ∈ after, y ≤ z) ∧ x < y ∧
        result = if y = x + 1 ∧ y ∈ row then row else before ++ y :: after := by
  obtain ⟨before₀, after₀, x₀, hrow₀, hpost₀, hx₀y, heq₀⟩ :=
    exists_egReverseRowBump_of_exists_lt hex
  constructor
  · intro h
    rw [heq₀] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. |>.mp h
    exact ⟨before₀, after₀, hrow₀, hpost₀, hx₀y, rfl⟩
  · rintro ⟨before, after, hrow, hpost, hxy, rfl⟩
    have hrb : reverseRowBump y row = (before ++ y :: after, some x) :=
      (reverseRowBump_eq_some_iff x y row (before ++ y :: after)).mpr
        ⟨before, after, hrow, rfl, hpost, hxy⟩
    rw [egReverseRowBump_def, hrb]
    dsimp only
    split_ifs <;> rfl

/-- The letter returned by `egReverseRowBump y row` is strictly less than `y` whenever `row`
contains an entry strictly less than `y`. -/
theorem lt_of_egReverseRowBump {y : ℕ} {row : List ℕ} (hex : ∃ z ∈ row, z < y) :
    (egReverseRowBump y row).2 < y := by
  obtain ⟨_, _, _, _, _, hxy, heq⟩ := exists_egReverseRowBump_of_exists_lt hex
  rw [heq]
  exact hxy

/-- The letter returned by `egReverseRowBump y row` belonged to `row` whenever `row` contains an
entry strictly less than `y`. -/
theorem mem_of_egReverseRowBump {y : ℕ} {row : List ℕ} (hex : ∃ z ∈ row, z < y) :
    (egReverseRowBump y row).2 ∈ row := by
  obtain ⟨before, after, x, hrow, _, _, heq⟩ := exists_egReverseRowBump_of_exists_lt hex
  rw [heq]
  simp [hrow]

/-- Every entry of `(egReverseRowBump y row).1` either equals `y` or already belonged to `row`. -/
theorem mem_egReverseRowBump_fst_subset {y a : ℕ} {row : List ℕ}
    (ha : a ∈ (egReverseRowBump y row).1) : a = y ∨ a ∈ row := by
  rw [egReverseRowBump_def] at ha
  cases hrb : reverseRowBump y row with
  | mk row' o =>
    rw [hrb] at ha
    cases o with
    | none => exact Or.inr ha
    | some x =>
      dsimp only at ha
      split_ifs at ha with hc
      · exact Or.inr ha
      · have hp := (reverseRowBump_perm y row).subset
        have hmem : a ∈ (reverseRowBump y row).1 ++ (reverseRowBump y row).2.toList :=
          mem_append_left _ (hrb ▸ ha)
        simpa [mem_cons] using hp hmem

/-- `egReverseRowBump` preserves row length. -/
theorem length_egReverseRowBump (y : ℕ) (row : List ℕ) :
    (egReverseRowBump y row).1.length = row.length := by
  rw [egReverseRowBump_def]
  cases hrb : reverseRowBump y row with
  | mk row' o =>
    cases o with
    | none => rfl
    | some x =>
      dsimp only
      split_ifs with hc
      · rfl
      · have hl := length_reverseRowBump y row
        rw [hrb] at hl
        simpa using hl

/-- Reverse Edelman--Greene bumping recovers forward bumping on any strictly increasing row. -/
theorem egReverseRowBump_egRowBump {x y : ℕ} {row : List ℕ}
    (hrow : row.Pairwise (· < ·)) (hbump : (egRowBump x row).2 = some y) :
    egReverseRowBump y (egRowBump x row).1 = (row, x) := by
  have hlt : row.SortedLT := sortedLT_iff_pairwise.mpr hrow
  obtain ⟨before, after, hrow_eq, hout, hpre, hxy⟩ :=
    (rowBump_eq_some_iff x y row (rowBump x row).1).mp
      (Prod.ext rfl ((egRowBump_snd x row).symm.trans hbump))
  have hb_eg : egRowBump x row =
      (if y = x + 1 ∧ x ∈ row then row else before ++ x :: after, some y) :=
    (egRowBump_eq_some_iff x y row _).mpr ⟨before, after, hrow_eq, hpre, hxy, rfl⟩
  rw [hb_eg]
  dsimp only
  split_ifs with hc
  · rcases hc with ⟨hy_eq, hxmem⟩
    subst hy_eq
    have hbef_lt : ∀ z ∈ before, z ≤ x := hpre
    have hy_after : ∀ z ∈ after, x + 1 < z := by
      have hp := hrow
      rw [hrow_eq, pairwise_append, pairwise_cons] at hp
      exact hp.2.1.1
    have hxbef : x ∈ before := by
      rw [hrow_eq, mem_append, mem_cons] at hxmem
      rcases hxmem with hx | heq | hx
      · exact hx
      · omega
      · exact absurd (hy_after x hx) (by omega)
    have hbef_pw : before.Pairwise (· < ·) := by
      have hp := hrow
      rw [hrow_eq, pairwise_append] at hp
      exact hp.1
    obtain ⟨before', rfl⟩ : ∃ before', before = before' ++ [x] := by
      obtain ⟨b₁, b₂, hbeq⟩ := append_of_mem hxbef
      rw [hbeq, pairwise_append, pairwise_cons] at hbef_pw
      have hb₂ : b₂ = [] := by
        cases b₂ with
        | nil => rfl
        | cons z zs =>
          have h1 := hbef_pw.2.1.1 z mem_cons_self
          have h2 := hbef_lt z (by simp [hbeq])
          omega
      subst hb₂
      exact ⟨b₁, by simpa using hbeq⟩
    have hrb : reverseRowBump (x + 1) row =
        (before' ++ (x + 1) :: ((x + 1) :: after), some x) := by
      refine (reverseRowBump_eq_some_iff x (x + 1) row _).mpr
        ⟨before', (x + 1) :: after, by simpa [append_assoc] using hrow_eq, by simp, ?_, by omega⟩
      intro z hz
      rcases mem_cons.mp hz with rfl | hz
      · exact le_rfl
      · exact (hy_after z hz).le
    have hymem : x + 1 ∈ row := by simp [hrow_eq]
    rw [egReverseRowBump_def, hrb]
    simp [hymem]
  · have hrb_eq : (rowBump x row).1 = before ++ x :: after := hout
    have hrb_snd : (rowBump x row).2 = some y := (egRowBump_snd x row).symm.trans hbump
    have hrev : reverseRowBump y (before ++ x :: after) = (row, some x) := by
      rw [← hrb_eq]
      exact reverseRowBump_rowBump_of_sortedLE x y hlt.sortedLE hrb_snd
    have hynot : y ∉ before ++ x :: after := by
      intro hmem
      have hnodup := hlt.nodup
      rw [hrow_eq, nodup_append, nodup_cons] at hnodup
      simp only [mem_append, mem_cons] at hmem
      rcases hmem with hy | rfl | hy
      · exact hnodup.2.2 y hy y mem_cons_self rfl
      · omega
      · exact hnodup.2.1.1 hy
    rw [egReverseRowBump_def, hrev]
    simp [hynot]

/-- Forward Edelman--Greene bumping recovers reverse bumping on any strictly increasing row
containing at least one entry `< y`. -/
theorem egRowBump_egReverseRowBump {y : ℕ} {row : List ℕ}
    (hrow : row.Pairwise (· < ·)) (hex : ∃ z ∈ row, z < y) :
    egRowBump (egReverseRowBump y row).2 (egReverseRowBump y row).1 = (row, some y) := by
  have hlt : row.SortedLT := sortedLT_iff_pairwise.mpr hrow
  have hne : (reverseRowBump y row).2 ≠ none := by
    rw [ne_eq, reverseRowBump_snd_eq_none_iff]
    push Not
    exact hex
  obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.mp hne
  obtain ⟨before, after, hrow_eq, hout, hpost, hxy⟩ :=
    (reverseRowBump_eq_some_iff x y row (reverseRowBump y row).1).mp (Prod.ext rfl hx)
  have hrev_eg : egReverseRowBump y row =
      (if y = x + 1 ∧ y ∈ row then row else before ++ y :: after, x) :=
    (egReverseRowBump_eq_iff_of_exists_lt hex).mpr ⟨before, after, hrow_eq, hpost, hxy, rfl⟩
  rw [hrev_eg]
  dsimp only
  split_ifs with hc
  · rcases hc with ⟨hy_eq, hymem⟩
    subst hy_eq
    have hbef_lt : ∀ z ∈ before, z < x := by
      have hp := hrow
      rw [hrow_eq, pairwise_append] at hp
      exact fun z hz ↦ hp.2.2 z hz x mem_cons_self
    have hafter_pw : after.Pairwise (· < ·) := by
      have hp := hrow
      rw [hrow_eq, pairwise_append, pairwise_cons] at hp
      exact hp.2.1.2
    have hyafter : x + 1 ∈ after := by
      rw [hrow_eq, mem_append, mem_cons] at hymem
      rcases hymem with hy | heq | hy
      · exact absurd (hbef_lt (x + 1) hy) (by omega)
      · omega
      · exact hy
    obtain ⟨after', rfl⟩ : ∃ after', after = (x + 1) :: after' := by
      obtain ⟨a₁, a₂, haeq⟩ := append_of_mem hyafter
      rw [haeq, pairwise_append] at hafter_pw
      have ha₁ : a₁ = [] := by
        cases a₁ with
        | nil => rfl
        | cons z zs =>
          have h1 := hpost z (by simp [haeq])
          have h2 := hafter_pw.2.2 z mem_cons_self (x + 1) mem_cons_self
          omega
      subst ha₁
      exact ⟨a₂, haeq⟩
    have hrb : rowBump x row = (before ++ x :: x :: after', some (x + 1)) := by
      refine (rowBump_eq_some_iff x (x + 1) row _).mpr
        ⟨before ++ [x], after', by simp [hrow_eq, append_assoc], by simp [append_assoc], ?_,
          by omega⟩
      intro z hz
      simp only [mem_append, mem_singleton] at hz
      rcases hz with hz | rfl
      · exact (hbef_lt z hz).le
      · exact le_rfl
    have hxmem : x ∈ row := by simp [hrow_eq]
    rw [egRowBump_def, hrb]
    simp [hxmem]
  · have hfwd : rowBump x (before ++ y :: after) = (row, some y) := by
      rw [← hout]
      exact rowBump_reverseRowBump_of_sortedLE x y hlt.sortedLE hx
    have hxnot : x ∉ before ++ y :: after := by
      intro hmem
      have hnodup := hlt.nodup
      rw [hrow_eq, nodup_append, nodup_cons] at hnodup
      simp only [mem_append, mem_cons] at hmem
      rcases hmem with hx' | rfl | hx'
      · exact hnodup.2.2 x hx' x mem_cons_self rfl
      · omega
      · exact hnodup.2.1.1 hx'
    rw [egRowBump_def, hfwd]
    simp [hxnot]

end RowBump

/-! ### Bounded Lifting to `Fin (n - 1)` and Coxeter Word Products -/

section CoxeterBridge

/-- Lift a list of natural-number generator indices to `List (Fin (n - 1))` by filtering entries
strictly less than `n - 1`. When every entry lies below `n - 1`, this is exact. -/
@[expose]
def toFinWord (n : ℕ) (w : List ℕ) : List (Fin (n - 1)) :=
  w.filterMap fun i ↦ if h : i < n - 1 then some ⟨i, h⟩ else none

/-- Defining equation for `EdelmanGreene.toFinWord`. -/
theorem toFinWord_def (n : ℕ) (w : List ℕ) :
    toFinWord n w = w.filterMap fun i ↦ if h : i < n - 1 then some ⟨i, h⟩ else none := (rfl)

@[simp, grind =]
theorem toFinWord_nil (n : ℕ) : toFinWord n [] = [] := (rfl)

@[simp, grind =]
theorem toFinWord_append (n : ℕ) (u v : List ℕ) :
    toFinWord n (u ++ v) = toFinWord n u ++ toFinWord n v := by
  simp [toFinWord]

/-- Prepending a bounded letter `i < n - 1` to `w` prepends `⟨i, hi⟩` to `toFinWord n w`. -/
@[simp, grind =]
theorem toFinWord_cons_of_lt {n i : ℕ} (hi : i < n - 1) (w : List ℕ) :
    toFinWord n (i :: w) = ⟨i, hi⟩ :: toFinWord n w := by
  simp [toFinWord, hi]

/-- `toFinWord` commutes with `List.reverse`. -/
theorem toFinWord_reverse (n : ℕ) (w : List ℕ) :
    toFinWord n w.reverse = (toFinWord n w).reverse := by
  simp [toFinWord, List.filterMap_reverse]

/-- Mapping `Fin.val` over `toFinWord n w` recovers `w` when all entries are `< n - 1`. -/
theorem map_val_toFinWord {n : ℕ} {w : List ℕ} (hw : ∀ i ∈ w, i < n - 1) :
    (toFinWord n w).map Fin.val = w := by
  induction w with
  | nil => simp
  | cons a w ih =>
    have ha : a < n - 1 := hw a mem_cons_self
    simp [toFinWord_cons_of_lt ha, ih fun i hi ↦ hw i (mem_cons_of_mem _ hi)]

/-- `toFinWord n w` has the same length as `w` when all entries are `< n - 1`. -/
theorem length_toFinWord {n : ℕ} {w : List ℕ} (hw : ∀ i ∈ w, i < n - 1) :
    (toFinWord n w).length = w.length := by
  simpa using congrArg List.length (map_val_toFinWord hw)

@[simp, grind =]
theorem toFinWord_map_val {n : ℕ} (ω : List (Fin (n - 1))) :
    toFinWord n (ω.map Fin.val) = ω := by
  induction ω with
  | nil => simp
  | cons a ω ih => simp [toFinWord_cons_of_lt a.isLt, ih]

/-- Transfer `IsReduced` across words with equal `wordProd` and equal length. -/
theorem isReduced_of_wordProd_eq_of_length_eq {B W : Type*} [Group W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) {u v : List B}
    (hu : cs.IsReduced u) (hprod : cs.wordProd v = cs.wordProd u) (hlen : v.length = u.length) :
    cs.IsReduced v := by
  rw [CoxeterSystem.IsReduced, hprod, hlen]
  exact hu

private theorem isReduced_append_left {B W : Type*} [Group W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) {u v : List B}
    (h : cs.IsReduced (u ++ v)) : cs.IsReduced u := by
  simpa using h.take u.length

private theorem isReduced_append_right {B W : Type*} [Group W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) {u v : List B}
    (h : cs.IsReduced (u ++ v)) : cs.IsReduced v := by
  simpa using h.drop u.length

private theorem wordProd_toFinWord_cons_comm_append {n x : ℕ} (hx : x < n - 1)
    {l : List ℕ} (hl : ∀ z ∈ l, z < n - 1)
    (hcomm : ∀ z ∈ l, z + 2 ≤ x ∨ x + 2 ≤ z) :
    (permCoxeterSystem n).wordProd (toFinWord n (x :: l)) =
      (permCoxeterSystem n).wordProd (toFinWord n (l ++ [x])) := by
  induction l with
  | nil => simp
  | cons z l ih =>
    have hz : z < n - 1 := hl z mem_cons_self
    have hzc := hcomm z mem_cons_self
    have ih' := ih (fun w hw ↦ hl w (mem_cons_of_mem _ hw))
      (fun w hw ↦ hcomm w (mem_cons_of_mem _ hw))
    simp only [toFinWord_cons_of_lt hx, toFinWord_cons_of_lt hz, cons_append,
      (permCoxeterSystem n).wordProd_cons, ← mul_assoc, permCoxeterSystem_simple]
    rw [TauCeti.BraidGroup.transposition_mul_transposition_comm hzc.symm, mul_assoc]
    congr 1
    simpa [toFinWord_cons_of_lt hx] using ih'

private theorem wordProd_toFinWord_braid_adj {n x : ℕ} (hx : x < n - 1) (hx1 : x + 1 < n - 1) :
    (permCoxeterSystem n).wordProd (toFinWord n [x + 1, x, x + 1]) =
      (permCoxeterSystem n).wordProd (toFinWord n [x, x + 1, x]) := by
  simp only [toFinWord_cons_of_lt hx, toFinWord_cons_of_lt hx1, toFinWord_nil,
    permCoxeterSystem_wordProd, map_cons, map_nil, prod_cons, prod_nil, mul_one, ← mul_assoc]
  exact TauCeti.BraidGroup.transposition_braid (Or.inr rfl)

private theorem not_isReduced_toFinWord_append_same {n x : ℕ} (hx : x < n - 1)
    (u v : List ℕ) :
    ¬ (permCoxeterSystem n).IsReduced (toFinWord n (u ++ [x, x] ++ v)) := by
  intro hred
  have hprod :
      (permCoxeterSystem n).wordProd (toFinWord n (u ++ [x, x] ++ v)) =
        (permCoxeterSystem n).wordProd (toFinWord n (u ++ v)) := by
    simp only [toFinWord_append, toFinWord_cons_of_lt hx, toFinWord_nil,
      (permCoxeterSystem n).wordProd_append, permCoxeterSystem_wordProd, map_cons, map_nil,
      prod_cons, prod_nil, mul_one, TauCeti.BraidGroup.transposition_mul_self]
  have hle := (permCoxeterSystem n).length_wordProd_le (toFinWord n (u ++ v))
  rw [← hprod, hred.eq] at hle
  simp only [toFinWord_append, toFinWord_cons_of_lt hx, toFinWord_nil, length_append,
    length_cons, length_nil] at hle
  omega

/-- If every entry of a strictly increasing row `row` is `≤ x` and `row ++ [x]` is reduced, then
`x ∉ row`. -/
theorem notMem_of_forall_le_of_isReduced {n x : ℕ} (hx : x < n - 1) {row : List ℕ}
    (hrow : row.Pairwise (· < ·))
    (hred : (permCoxeterSystem n).IsReduced (toFinWord n (row ++ [x])))
    (hle : ∀ z ∈ row, z ≤ x) : x ∉ row := by
  intro hxmem
  obtain ⟨before, after, hrow_eq⟩ := append_of_mem hxmem
  rw [hrow_eq, pairwise_append, pairwise_cons] at hrow
  have hafter : after = [] := by
    cases after with
    | nil => rfl
    | cons w ws =>
      have h1 := hrow.2.1.1 w mem_cons_self
      have h2 := hle w (by simp [hrow_eq])
      omega
  subst hafter
  rw [hrow_eq, append_assoc] at hred
  exact not_isReduced_toFinWord_append_same hx before [] (by simpa using hred)

/-- If `y` is the first entry `> x` in a strictly increasing row `row`, `x ∈ row`, and
`row ++ [x]` is reduced, then `y = x + 1`. -/
theorem eq_succ_of_mem_of_isReduced {n x y : ℕ} (hx : x < n - 1) {row before after : List ℕ}
    (hrow : row.Pairwise (· < ·)) (hbound : ∀ a ∈ row, a < n - 1)
    (hred : (permCoxeterSystem n).IsReduced (toFinWord n (row ++ [x])))
    (hrow_eq : row = before ++ y :: after) (hbef : ∀ z ∈ before, z ≤ x) (hxy : x < y)
    (hxmem : x ∈ row) : y = x + 1 := by
  have hy_after : ∀ z ∈ after, y < z := by
    have hp := hrow
    rw [hrow_eq, pairwise_append, pairwise_cons] at hp
    exact hp.2.1.1
  have hxbef : x ∈ before := by
    rw [hrow_eq, mem_append, mem_cons] at hxmem
    rcases hxmem with hx' | rfl | hx'
    · exact hx'
    · omega
    · exact absurd (hxy.trans (hy_after x hx')) (lt_irrefl _)
  have hbef_pw : before.Pairwise (· < ·) := by
    have hp := hrow
    rw [hrow_eq, pairwise_append] at hp
    exact hp.1
  obtain ⟨before', rfl⟩ : ∃ before', before = before' ++ [x] := by
    obtain ⟨b₁, b₂, hbeq⟩ := append_of_mem hxbef
    rw [hbeq, pairwise_append, pairwise_cons] at hbef_pw
    have hb₂ : b₂ = [] := by
      cases b₂ with
      | nil => rfl
      | cons z zs =>
        have h1 := hbef_pw.2.1.1 z mem_cons_self
        have h2 := hbef z (by simp [hbeq])
        omega
    subst hb₂
    exact ⟨b₁, by simpa using hbeq⟩
  by_contra hne
  have hx2 : x + 2 ≤ y := by omega
  have hcomm : ∀ z ∈ y :: after, z + 2 ≤ x ∨ x + 2 ≤ z := fun z hz ↦ by
    rcases mem_cons.mp hz with rfl | hz
    · exact Or.inr hx2
    · exact Or.inr (hx2.trans (hy_after z hz).le)
  have hya_bound : ∀ z ∈ y :: after, z < n - 1 := fun z hz ↦
    hbound z (by simp [hrow_eq, hz])
  have hswap := (wordProd_toFinWord_cons_comm_append hx hya_bound hcomm).symm
  have hprod :
      (permCoxeterSystem n).wordProd (toFinWord n (before' ++ [x, x] ++ (y :: after))) =
        (permCoxeterSystem n).wordProd (toFinWord n (row ++ [x])) := by
    rw [hrow_eq]
    simp only [toFinWord_append, (permCoxeterSystem n).wordProd_append, mul_assoc] at hswap ⊢
    rw [hswap]
    simp [toFinWord_cons_of_lt hx, (permCoxeterSystem n).wordProd_cons, ← mul_assoc,
      TauCeti.BraidGroup.transposition_mul_self]
  have hlen :
      (toFinWord n (before' ++ [x, x] ++ (y :: after))).length =
        (toFinWord n (row ++ [x])).length := by
    have hb' : ∀ u ∈ before' ++ [x, x] ++ (y :: after), u < n - 1 := by
      intro u hu
      rw [mem_append, mem_append] at hu
      rcases hu with (hu | hu) | hu
      · exact hbound u (by rw [hrow_eq]; exact mem_append_left _ (mem_append_left _ hu))
      · simp only [mem_cons] at hu
        rcases hu with rfl | rfl | hu
        · exact hx
        · exact hx
        · simp at hu
      · rcases mem_cons.mp hu with huy | hu
        · rw [huy]
          exact hbound y (by simp [hrow_eq])
        · exact hbound u (by simp [hrow_eq, hu])
    have hr' : ∀ z ∈ row ++ [x], z < n - 1 := fun z hz ↦ by
      rcases mem_append.mp hz with hz | hz
      · exact hbound z hz
      · simpa [mem_singleton.mp hz] using hx
    rw [length_toFinWord hb', length_toFinWord hr', hrow_eq]
    simp
  exact not_isReduced_toFinWord_append_same hx before' (y :: after)
    (isReduced_of_wordProd_eq_of_length_eq (permCoxeterSystem n) hred hprod hlen)

/-- Edelman--Greene row bumping preserves strict row increase whenever `row ++ [x]` is reduced. -/
theorem pairwise_lt_egRowBump_of_isReduced {n x : ℕ} (hx : x < n - 1) {row : List ℕ}
    (hrow : row.Pairwise (· < ·)) (hbound : ∀ a ∈ row, a < n - 1)
    (hred : (permCoxeterSystem n).IsReduced (toFinWord n (row ++ [x]))) :
    (egRowBump x row).1.Pairwise (· < ·) := by
  cases hb : (egRowBump x row).2 with
  | none =>
    have hle := (egRowBump_snd_eq_none_iff x row).mp hb
    have hxnot := notMem_of_forall_le_of_isReduced hx hrow hred hle
    rw [egRowBump_of_forall_le x row hle, pairwise_append]
    exact ⟨hrow, pairwise_singleton _ _, fun z hz w hw ↦ by
      rw [mem_singleton.mp hw]
      exact lt_of_le_of_ne (hle z hz) (fun hzx ↦ hxnot (hzx ▸ hz))⟩
  | some y =>
    obtain ⟨before, after, hrow_eq, hbef, hxy, hout⟩ :=
      (egRowBump_eq_some_iff x y row (egRowBump x row).1).mp (Prod.ext rfl hb)
    rw [hout]
    split_ifs with hc
    · exact hrow
    · have hxnot : x ∉ row := fun hxmem ↦
        hc ⟨eq_succ_of_mem_of_isReduced hx hrow hbound hred hrow_eq hbef hxy hxmem, hxmem⟩
      have hp := hrow
      rw [hrow_eq, pairwise_append, pairwise_cons] at hp
      rw [pairwise_append, pairwise_cons]
      refine ⟨hp.1, ⟨fun w hw ↦ hxy.trans (hp.2.1.1 w hw), hp.2.1.2⟩, fun z hz w hw ↦ ?_⟩
      rcases mem_cons.mp hw with rfl | hw
      · exact lt_of_le_of_ne (hbef z hz) fun hzx ↦ hxnot (by simp [hrow_eq, ← hzx, hz])
      · exact (hbef z hz).trans_lt (hxy.trans (hp.2.1.1 w hw))

/-- **One-row Coxeter word product invariance for `egRowBump`**:
if `row` is strictly increasing and `egRowBump x row` bumps `y` yielding `row'`, then `y :: row'`
and `row ++ [x]` evaluate to the same permutation in `Equiv.Perm (Fin n)`. -/
theorem wordProd_toFinWord_cons_egRowBump {n x y : ℕ} (hx : x < n - 1) {row : List ℕ}
    (hrow : row.Pairwise (· < ·)) (hbound : ∀ a ∈ row, a < n - 1)
    (hbump : (egRowBump x row).2 = some y) :
    (permCoxeterSystem n).wordProd (toFinWord n (y :: (egRowBump x row).1)) =
      (permCoxeterSystem n).wordProd (toFinWord n (row ++ [x])) := by
  obtain ⟨before, after, hrow_eq, hbef, hxy, hout⟩ :=
    (egRowBump_eq_some_iff x y row (egRowBump x row).1).mp (Prod.ext rfl hbump)
  have hy_bound : y < n - 1 := hbound y (by simp [hrow_eq])
  have hp := hrow
  rw [hrow_eq, pairwise_append, pairwise_cons] at hp
  have hafter_bound : ∀ w ∈ after, w < n - 1 := fun w hw ↦ hbound w (by simp [hrow_eq, hw])
  have hcomm_after : ∀ w ∈ after, w + 2 ≤ x ∨ x + 2 ≤ w := fun w hw ↦
    Or.inr (by have := hp.2.1.1 w hw; omega)
  have hafter_swap := (wordProd_toFinWord_cons_comm_append hx hafter_bound hcomm_after).symm
  rw [hout]
  split_ifs with hc
  · rcases hc with ⟨hy_eq, hxmem⟩
    subst hy_eq
    have hxbef : x ∈ before := by
      rw [hrow_eq, mem_append, mem_cons] at hxmem
      rcases hxmem with hx' | heq | hx'
      · exact hx'
      · omega
      · exact absurd (hp.2.1.1 x hx') (by omega)
    obtain ⟨before', rfl⟩ : ∃ before', before = before' ++ [x] := by
      obtain ⟨b₁, b₂, hbeq⟩ := append_of_mem hxbef
      have hbpw := hp.1
      rw [hbeq, pairwise_append, pairwise_cons] at hbpw
      have hb₂ : b₂ = [] := by
        cases b₂ with
        | nil => rfl
        | cons z zs =>
          have h1 := hbpw.2.1.1 z mem_cons_self
          have h2 := hbef z (by simp [hbeq])
          omega
      subst hb₂
      exact ⟨b₁, by simpa using hbeq⟩
    have hbef'_bound : ∀ z ∈ before', z < n - 1 := fun z hz ↦
      hbound z (by simp [hrow_eq, hz])
    have hcomm_bef' : ∀ z ∈ before', z + 2 ≤ x + 1 ∨ (x + 1) + 2 ≤ z := fun z hz ↦ by
      have hpw := hp.1
      rw [pairwise_append] at hpw
      have := hpw.2.2 z hz x mem_cons_self
      exact Or.inl (by omega)
    have hbef'_swap := wordProd_toFinWord_cons_comm_append hy_bound hbef'_bound hcomm_bef'
    have hbraid := wordProd_toFinWord_braid_adj hx hy_bound
    have hrow_eq' : row = before' ++ [x, x + 1] ++ after := by
      simpa [append_assoc] using hrow_eq
    calc
      (permCoxeterSystem n).wordProd (toFinWord n ((x + 1) :: row))
          = (permCoxeterSystem n).wordProd
              (toFinWord n (((x + 1) :: before') ++ ([x, x + 1] ++ after))) := by
        rw [hrow_eq']
        simp [append_assoc]
      _ = (permCoxeterSystem n).wordProd
            (toFinWord n ((before' ++ [x + 1]) ++ ([x, x + 1] ++ after))) := by
        simp only [toFinWord_append, (permCoxeterSystem n).wordProd_append, hbef'_swap]
      _ = (permCoxeterSystem n).wordProd
            (toFinWord n (before' ++ ([x + 1, x, x + 1] ++ after))) := by
        simp [append_assoc]
      _ = (permCoxeterSystem n).wordProd
            (toFinWord n (before' ++ ([x, x + 1, x] ++ after))) := by
        simp only [toFinWord_append, (permCoxeterSystem n).wordProd_append, hbraid]
      _ = (permCoxeterSystem n).wordProd
            (toFinWord n ((before' ++ [x, x + 1]) ++ (x :: after))) := by
        simp [append_assoc]
      _ = (permCoxeterSystem n).wordProd
            (toFinWord n ((before' ++ [x, x + 1]) ++ (after ++ [x]))) := by
        conv_rhs => rw [toFinWord_append, (permCoxeterSystem n).wordProd_append, hafter_swap]
        rw [toFinWord_append, (permCoxeterSystem n).wordProd_append]
      _ = (permCoxeterSystem n).wordProd (toFinWord n (row ++ [x])) := by
        rw [hrow_eq']
        simp [append_assoc]
  · have hbef_bound : ∀ z ∈ before, z < n - 1 := fun z hz ↦
      hbound z (by simp [hrow_eq, hz])
    have hcomm_bef : ∀ z ∈ before, z + 2 ≤ y ∨ y + 2 ≤ z := fun z hz ↦ by
      have hzx := hbef z hz
      by_cases hxy1 : y = x + 1
      · have hxnot : x ∉ before := fun hxmem ↦ hc ⟨hxy1, by simp [hrow_eq, hxmem]⟩
        have hlt : z < x := lt_of_le_of_ne hzx (fun h ↦ hxnot (h ▸ hz))
        exact Or.inl (by omega)
      · exact Or.inl (by omega)
    have hbef_swap := wordProd_toFinWord_cons_comm_append hy_bound hbef_bound hcomm_bef
    calc
      (permCoxeterSystem n).wordProd (toFinWord n (y :: (before ++ x :: after)))
          = (permCoxeterSystem n).wordProd (toFinWord n ((y :: before) ++ (x :: after))) := by
        simp [cons_append]
      _ = (permCoxeterSystem n).wordProd (toFinWord n ((before ++ [y]) ++ (x :: after))) := by
        simp only [toFinWord_append, (permCoxeterSystem n).wordProd_append, hbef_swap]
      _ = (permCoxeterSystem n).wordProd (toFinWord n ((before ++ [y]) ++ (after ++ [x]))) := by
        conv_rhs => rw [toFinWord_append, (permCoxeterSystem n).wordProd_append, hafter_swap]
        rw [toFinWord_append, (permCoxeterSystem n).wordProd_append]
      _ = (permCoxeterSystem n).wordProd (toFinWord n (row ++ [x])) := by
        rw [hrow_eq]
        simp [append_assoc]

/-- Reverse Edelman--Greene bumping preserves strict row increase whenever `y :: row` is reduced
and `row` contains an entry strictly less than `y`. -/
theorem pairwise_lt_egReverseRowBump_of_isReduced {n y : ℕ} (hy : y < n - 1) {row : List ℕ}
    (hrow : row.Pairwise (· < ·)) (hbound : ∀ a ∈ row, a < n - 1)
    (hex : ∃ z ∈ row, z < y)
    (hred : (permCoxeterSystem n).IsReduced (toFinWord n (y :: row))) :
    (egReverseRowBump y row).1.Pairwise (· < ·) := by
  obtain ⟨before, after, x, hrow_eq, hpost, hxy, heq⟩ :=
    exists_egReverseRowBump_of_exists_lt hex
  rw [heq]
  dsimp only
  split_ifs with hc
  · exact hrow
  · have hynot : y ∉ row := by
      intro hymem
      have hyafter : y ∈ after := by
        have hp := hrow
        rw [hrow_eq, pairwise_append] at hp
        rw [hrow_eq, mem_append, mem_cons] at hymem
        rcases hymem with hy' | rfl | hy'
        · exact absurd ((hp.2.2 y hy' _ mem_cons_self).trans hxy) (lt_irrefl _)
        · omega
        · exact hy'
      obtain ⟨mid, after', haeq⟩ := append_of_mem hyafter
      have ha_pw : after.Pairwise (· < ·) := by
        have hp := hrow
        rw [hrow_eq, pairwise_append, pairwise_cons] at hp
        exact hp.2.1.2
      have hmid : mid = [] := by
        cases mid with
        | nil => rfl
        | cons z zs =>
          rw [haeq, pairwise_append] at ha_pw
          have h1 := hpost z (by simp [haeq])
          have h2 := ha_pw.2.2 z mem_cons_self y mem_cons_self
          omega
      subst hmid
      have hrow_eq' : row = (before ++ [x]) ++ y :: after' := by
        simpa [haeq, append_assoc] using hrow_eq
      have hxy2 : x + 2 ≤ y := by
        have hne : y ≠ x + 1 := fun heq ↦ hc ⟨heq, hymem⟩
        omega
      have hcomm : ∀ z ∈ before ++ [x], z + 2 ≤ y ∨ y + 2 ≤ z := fun z hz ↦ by
        rcases mem_append.mp hz with hz | hz
        · have hp := hrow
          rw [hrow_eq, pairwise_append] at hp
          have hzx := hp.2.2 z hz x mem_cons_self
          exact Or.inl (by omega)
        · rw [mem_singleton.mp hz]
          exact Or.inl hxy2
      have hb_bound : ∀ z ∈ before ++ [x], z < n - 1 := fun z hz ↦
        hbound z (by rw [hrow_eq']; exact mem_append_left _ hz)
      have hswap := wordProd_toFinWord_cons_comm_append hy hb_bound hcomm
      have hprod :
          (permCoxeterSystem n).wordProd (toFinWord n ((before ++ [x]) ++ [y, y] ++ after')) =
            (permCoxeterSystem n).wordProd (toFinWord n (y :: row)) := by
        rw [hrow_eq']
        simp only [← cons_append, toFinWord_append, (permCoxeterSystem n).wordProd_append]
          at hswap ⊢
        rw [hswap]
        simp [toFinWord_cons_of_lt hy, (permCoxeterSystem n).wordProd_cons, ← mul_assoc,
          TauCeti.BraidGroup.transposition_mul_self]
      have hlen :
          (toFinWord n ((before ++ [x]) ++ [y, y] ++ after')).length =
            (toFinWord n (y :: row)).length := by
        have hb1 : ∀ z ∈ (before ++ [x]) ++ [y, y] ++ after', z < n - 1 := fun z hz ↦ by
          rw [mem_append, mem_append] at hz
          rcases hz with (hz | hz) | hz
          · exact hbound z (by rw [hrow_eq']; exact mem_append_left _ hz)
          · simp only [mem_cons] at hz
            rcases hz with rfl | rfl | hz
            · exact hy
            · exact hy
            · simp at hz
          · exact hbound z (by simp [hrow_eq', hz])
        have hb2 : ∀ z ∈ y :: row, z < n - 1 := fun z hz ↦ by
          rcases mem_cons.mp hz with rfl | hz
          · exact hy
          · exact hbound z hz
        rw [length_toFinWord hb1, length_toFinWord hb2, hrow_eq']
        simp
        omega
      exact not_isReduced_toFinWord_append_same hy (before ++ [x]) after'
        (isReduced_of_wordProd_eq_of_length_eq (permCoxeterSystem n) hred hprod hlen)
    have hp := hrow
    rw [hrow_eq, pairwise_append, pairwise_cons] at hp
    have hy_after : ∀ w ∈ after, y < w := fun w hw ↦
      lt_of_le_of_ne (hpost w hw) fun hwy ↦ hynot (by rw [hrow_eq, hwy]; simp [hw])
    rw [pairwise_append, pairwise_cons]
    refine ⟨hp.1, ⟨hy_after, hp.2.1.2⟩, fun z hz w hw ↦ ?_⟩
    rcases mem_cons.mp hw with rfl | hw
    · exact (hp.2.2 z hz x mem_cons_self).trans hxy
    · exact (hp.2.2 z hz x mem_cons_self).trans (hxy.trans (hy_after w hw))

/-- Reverse Edelman--Greene bumping preserves Coxeter word products when `y :: row` is reduced
and `row` contains an entry strictly less than `y`. -/
theorem wordProd_toFinWord_egReverseRowBump_append {n y : ℕ} (hy : y < n - 1) {row : List ℕ}
    (hrow : row.Pairwise (· < ·)) (hbound : ∀ a ∈ row, a < n - 1)
    (hex : ∃ z ∈ row, z < y)
    (hred : (permCoxeterSystem n).IsReduced (toFinWord n (y :: row))) :
    (permCoxeterSystem n).wordProd
        (toFinWord n ((egReverseRowBump y row).1 ++ [(egReverseRowBump y row).2])) =
      (permCoxeterSystem n).wordProd (toFinWord n (y :: row)) := by
  have hpw' := pairwise_lt_egReverseRowBump_of_isReduced hy hrow hbound hex hred
  have hx_lt : (egReverseRowBump y row).2 < n - 1 :=
    hbound _ (mem_of_egReverseRowBump hex)
  have hbound' : ∀ a ∈ (egReverseRowBump y row).1, a < n - 1 := fun a ha ↦ by
    rcases mem_egReverseRowBump_fst_subset ha with rfl | ha
    · exact hy
    · exact hbound a ha
  have hfwd := egRowBump_egReverseRowBump hrow hex
  have hwp := wordProd_toFinWord_cons_egRowBump hx_lt hpw' hbound' (congrArg Prod.snd hfwd)
  rw [hfwd] at hwp
  exact hwp.symm

end CoxeterBridge

end EdelmanGreene
