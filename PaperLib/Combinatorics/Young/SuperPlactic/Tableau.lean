/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.Young.SuperPlactic.Alphabet
public import PaperLib.Combinatorics.Young.SuperTableau
public import Mathlib.Combinatorics.Young.SemistandardTableau
public import TauCeti.Combinatorics.Young.Schensted.Shape
public import TauCeti.Combinatorics.Young.StandardTableau.Rows

import Mathlib.Data.List.OfFn

/-!
# Super Young Tableaux and Row-List Representations

This module formalizes straight super-semistandard Young tableaux over an arbitrary signed
totally ordered alphabet $(\alpha, \varepsilon)$:

1. **Row-list tableaux (`List.IsSuperRow`, `List.IsSuperRowAbove`, `List.IsSuperTableauRows`)**:
   list-of-rows representation suited to Schensted insertion and shape extraction, reducing to
   `List.IsTableauRows` when $\varepsilon \equiv 0$.
2. **Straight super tableaux (`SuperPlactic.SuperTableau ε μ`)**: fillings of a `YoungDiagram`
   $\mu$ by `Option α` (`some` inside $\mu$, `none` outside $\mu$) satisfying `superRowRel ε` along
   rows and `superColRel ε` down columns. We provide `FunLike`, `@[ext]`, `DecidableEq`, `Fintype`,
   row-list equivalence (`rowsEquiv`), transpose duality into parity `flipParity ε` (`transpose`,
   `transposeEquiv`), bottom-to-top left-to-right column reading word (`colWord`, `colReading`),
   multiset content (`content`), canonical bijections with `SuperYoungTableau m n μ` and
   `SemistandardYoungTableau μ`, and an injective embedding from `StandardYoungTableau μ`.

## Main declarations

- `List.IsSuperRow`, `List.IsSuperRowAbove`, `List.IsSuperTableauRows`,
  `List.IsSuperTableauRows.shape`: row-list super tableau predicates and shape extraction.
- `SuperPlactic.SuperTableau`, `SuperPlactic.SuperTableau.get`,
  `SuperPlactic.SuperTableau.rowsEquiv`, `SuperPlactic.SuperTableau.transposeEquiv`,
  `SuperPlactic.SuperTableau.colReading`, `SuperPlactic.SuperTableau.content`: diagram-indexed
  straight super tableaux.
- `SuperPlactic.SuperTableau.equivSuperYoungTableau`,
  `SuperPlactic.SuperTableau.equivSemistandardYoungTableau`,
  `SuperPlactic.SuperTableau.ofStandardYoungTableau`: bridges to canonical tableau types
  (`SuperYoungTableau`, `SemistandardYoungTableau`, `StandardYoungTableau`).

## References

* Nohra Hage, *A super Robinson-Schensted-Knuth correspondence with symmetry and the super
  Littlewood-Richardson rule*, arXiv:2206.15451 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

/-! ### Row-list super tableau predicates -/

namespace List

section SuperRowPredicates

open SuperPlactic TauCeti

variable {α : Type*} [LinearOrder α]

/-- A list `row` is a valid super tableau row if all ordered pairs satisfy `superRowRel ε`. -/
def IsSuperRow (ε : α → ZMod 2) (row : List α) : Prop :=
  row.Pairwise (superRowRel ε)

theorem isSuperRow_def (ε : α → ZMod 2) (row : List α) :
    IsSuperRow ε row ↔ row.Pairwise (superRowRel ε) :=
  Iff.rfl

instance instDecidableIsSuperRow (ε : α → ZMod 2) (row : List α) :
    Decidable (IsSuperRow ε row) :=
  inferInstanceAs (Decidable (row.Pairwise (superRowRel ε)))

@[simp]
theorem isSuperRow_nil (ε : α → ZMod 2) : IsSuperRow ε ([] : List α) :=
  List.Pairwise.nil

@[simp]
theorem isSuperRow_singleton (ε : α → ZMod 2) (x : α) : IsSuperRow ε [x] :=
  List.pairwise_singleton _ _

theorem isSuperRow_cons {ε : α → ZMod 2} {x : α} {row : List α} :
    IsSuperRow ε (x :: row) ↔ (∀ y ∈ row, superRowRel ε x y) ∧ IsSuperRow ε row :=
  List.pairwise_cons

theorem IsSuperRow.sublist {ε : α → ZMod 2} {u v : List α} (huv : u.Sublist v)
    (hv : IsSuperRow ε v) : IsSuperRow ε u :=
  List.Pairwise.sublist huv hv

theorem IsSuperRow.sortedLE {ε : α → ZMod 2} {row : List α} (h : IsSuperRow ε row) :
    row.SortedLE :=
  List.sortedLE_iff_pairwise.mpr (h.imp fun hxy ↦ hxy.le)

/-- Adjacent links suffice for `IsSuperRow` by transitivity of `superRowRel`. -/
theorem isSuperRow_of_isChain {ε : α → ZMod 2} {row : List α}
    (h : row.IsChain (superRowRel ε)) : IsSuperRow ε row :=
  have : IsTrans α (superRowRel ε) := ⟨fun _ _ _ h₁ h₂ ↦ h₁.trans h₂⟩
  h.pairwise

theorem isSuperRow_iff_isChain {ε : α → ZMod 2} {row : List α} :
    IsSuperRow ε row ↔ row.IsChain (superRowRel ε) :=
  ⟨fun h ↦ h.isChain, isSuperRow_of_isChain⟩

theorem isSuperRow_zero_iff_sortedLE (row : List α) :
    IsSuperRow (fun _ ↦ (0 : ZMod 2)) row ↔ row.SortedLE := by
  rw [isSuperRow_def, List.sortedLE_iff_pairwise]
  exact ⟨fun h ↦ h.imp fun hxy ↦ hxy.le, fun h ↦ h.imp fun hxy ↦
    (superRowRel_iff_le_of_eq_zero (ε := fun _ : α ↦ (0 : ZMod 2)) rfl).mpr hxy⟩

/-- `upper` can sit directly on top of `lower` in a super tableau: `lower.length ≤ upper.length`,
and `superColRel ε upper[j] lower[j]` holds in every shared column `j`. -/
structure IsSuperRowAbove (ε : α → ZMod 2) (upper lower : List α) : Prop where
  /-- The lower row is no longer than the upper row. -/
  length_le : lower.length ≤ upper.length
  /-- Each column entry of `upper` satisfies `superColRel ε` with the entry below it. -/
  getElem_colRel :
    ∀ (j : ℕ) (hu : j < upper.length) (hl : j < lower.length), superColRel ε upper[j] lower[j]

@[simp]
theorem isSuperRowAbove_nil (ε : α → ZMod 2) (upper : List α) :
    IsSuperRowAbove ε upper [] :=
  ⟨Nat.zero_le _, fun _ _ hl ↦ absurd hl (Nat.not_lt_zero _)⟩

theorem IsSuperRowAbove.append_right {ε : α → ZMod 2} {upper lower : List α}
    (h : IsSuperRowAbove ε upper lower) (extra : List α) :
    IsSuperRowAbove ε (upper ++ extra) lower := by
  refine ⟨h.length_le.trans (by simp), fun j hu hl ↦ ?_⟩
  rw [getElem_append_left (hl.trans_le h.length_le)]
  exact h.getElem_colRel j (hl.trans_le h.length_le) hl

theorem IsSuperRowAbove.append_singleton {ε : α → ZMod 2} {upper lower : List α}
    (h : IsSuperRowAbove ε upper lower) {a : α} (hlen : lower.length < upper.length)
    (ha : superColRel ε upper[lower.length] a) :
    IsSuperRowAbove ε upper (lower ++ [a]) := by
  refine ⟨by simpa using Nat.succ_le_of_lt hlen, fun j hu hl ↦ ?_⟩
  simp only [length_append, length_singleton] at hl
  rcases Nat.lt_succ_iff_lt_or_eq.mp hl with hl | rfl
  · rw [getElem_append_left hl]
    exact h.getElem_colRel j hu hl
  · simpa using ha

theorem IsSuperRowAbove.trans {ε : α → ZMod 2} {upper middle lower : List α}
    (h₁ : IsSuperRowAbove ε upper middle) (h₂ : IsSuperRowAbove ε middle lower) :
    IsSuperRowAbove ε upper lower :=
  ⟨h₂.length_le.trans h₁.length_le, fun j hu hl ↦
    (h₁.getElem_colRel j hu (hl.trans_le h₂.length_le)).trans
      (h₂.getElem_colRel j (hl.trans_le h₂.length_le) hl)⟩

instance instIsTransIsSuperRowAbove (ε : α → ZMod 2) :
    IsTrans (List α) (IsSuperRowAbove ε) :=
  ⟨fun _ _ _ ↦ IsSuperRowAbove.trans⟩

theorem isSuperRowAbove_zero_iff (upper lower : List α) :
    IsSuperRowAbove (fun _ ↦ (0 : ZMod 2)) upper lower ↔ upper.IsRowAbove lower := by
  constructor <;> rintro ⟨hle, hrel⟩ <;> refine ⟨hle, fun j hu hl ↦ ?_⟩
  · exact (superColRel_iff_lt_of_eq_zero (ε := fun _ : α ↦ (0 : ZMod 2)) rfl).mp (hrel j hu hl)
  · exact (superColRel_iff_lt_of_eq_zero (ε := fun _ : α ↦ (0 : ZMod 2)) rfl).mpr (hrel j hu hl)

/-- The rows, from top to bottom, of a super tableau: every row is nonempty and `IsSuperRow ε`,
and every adjacent pair of rows satisfies `IsSuperRowAbove ε`. -/
structure IsSuperTableauRows (ε : α → ZMod 2) (rows : List (List α)) : Prop where
  /-- No row is empty. -/
  nil_notMem : [] ∉ rows
  /-- Every row satisfies `IsSuperRow ε`. -/
  isSuperRow : ∀ row ∈ rows, IsSuperRow ε row
  /-- Adjacent rows satisfy `IsSuperRowAbove ε`. -/
  isChain : rows.IsChain (IsSuperRowAbove ε)

@[simp]
theorem isSuperTableauRows_nil (ε : α → ZMod 2) :
    IsSuperTableauRows ε ([] : List (List α)) :=
  ⟨by simp, by simp, .nil⟩

theorem isSuperTableauRows_cons {ε : α → ZMod 2} {row : List α} {rows : List (List α)} :
    IsSuperTableauRows ε (row :: rows) ↔
      row ≠ [] ∧ IsSuperRow ε row ∧ IsSuperRowAbove ε row (rows.headD []) ∧
        IsSuperTableauRows ε rows := by
  constructor
  · rintro ⟨hne, hr, hc⟩
    rw [isChain_cons] at hc
    refine ⟨fun h ↦ hne (h ▸ mem_cons_self), hr _ mem_cons_self, ?_,
      ⟨fun h ↦ hne (mem_cons_of_mem _ h), fun r hr' ↦ hr r (mem_cons_of_mem _ hr'), hc.2⟩⟩
    cases rows with
    | nil => exact isSuperRowAbove_nil ε row
    | cons lower _ => exact hc.1 lower rfl
  · rintro ⟨hne, hr, habove, hrows⟩
    refine ⟨?_, ?_, isChain_cons.mpr ⟨?_, hrows.isChain⟩⟩
    · intro h
      rcases mem_cons.mp h with h | h
      · exact hne h.symm
      · exact hrows.nil_notMem h
    · simpa using ⟨hr, hrows.isSuperRow⟩
    · cases rows with
      | nil => simp
      | cons lower _ => simpa using habove

theorem IsSuperTableauRows.tail {ε : α → ZMod 2} {row : List α} {rows : List (List α)}
    (h : IsSuperTableauRows ε (row :: rows)) : IsSuperTableauRows ε rows :=
  (isSuperTableauRows_cons.mp h).2.2.2

theorem IsSuperTableauRows.sortedGE_map_length {ε : α → ZMod 2} {rows : List (List α)}
    (h : IsSuperTableauRows ε rows) : (rows.map length).SortedGE :=
  (isChain_map_of_isChain length (fun _ _ habove ↦ habove.length_le) h.isChain).sortedGE

theorem IsSuperTableauRows.length_getD_succ_le {ε : α → ZMod 2} {rows : List (List α)}
    (h : IsSuperTableauRows ε rows) (i : ℕ) :
    (rows.getD (i + 1) []).length ≤ (rows.getD i []).length := by
  induction rows generalizing i with
  | nil => simp
  | cons row rows ih =>
    obtain ⟨-, -, habove, hrows⟩ := isSuperTableauRows_cons.mp h
    cases i with
    | zero =>
      cases rows with
      | nil => simp
      | cons _ _ => simpa using habove.length_le
    | succ i => simpa using ih hrows i

theorem IsSuperTableauRows.length_getD_eq_zero_of_le {ε : α → ZMod 2} {rows : List (List α)}
    (h : IsSuperTableauRows ε rows) {k i : ℕ} (hk : (rows.getD k []).length = 0)
    (hki : k ≤ i) : (rows.getD i []).length = 0 :=
  Nat.eq_zero_of_le_zero <| hk ▸
    antitone_nat_of_succ_le (f := fun i ↦ (rows.getD i []).length) h.length_getD_succ_le hki

theorem IsSuperTableauRows.isSuperRowAbove_getD {ε : α → ZMod 2} {rows : List (List α)}
    (h : IsSuperTableauRows ε rows) (i : ℕ) :
    IsSuperRowAbove ε (rows.getD i []) (rows.getD (i + 1) []) := by
  induction rows generalizing i with
  | nil => simp
  | cons row rows ih =>
    obtain ⟨-, -, habove, hrows⟩ := isSuperTableauRows_cons.mp h
    cases i with
    | zero =>
      cases rows with
      | nil => simp
      | cons _ _ => simpa using habove
    | succ i => simpa using ih hrows i

/-- The Young diagram determined by the row lengths of `rows : List (List α)`. -/
def IsSuperTableauRows.shape {ε : α → ZMod 2} {rows : List (List α)}
    (hrows : IsSuperTableauRows ε rows) : YoungDiagram :=
  YoungDiagram.ofRowLens (rows.map length) hrows.sortedGE_map_length

@[simp]
theorem IsSuperTableauRows.rowLens_shape {ε : α → ZMod 2} {rows : List (List α)}
    (hrows : IsSuperTableauRows ε rows) :
    hrows.shape.rowLens = rows.map length := by
  apply YoungDiagram.rowLens_ofRowLens_eq_self
  intro k hk
  obtain ⟨row, hrow, rfl⟩ := mem_map.mp hk
  exact length_pos_iff.mpr fun hnil ↦ hrows.nil_notMem (hnil ▸ hrow)

@[simp]
theorem IsSuperTableauRows.card_shape {ε : α → ZMod 2} {rows : List (List α)}
    (hrows : IsSuperTableauRows ε rows) :
    hrows.shape.card = rows.flatten.length := by
  rw [← YoungDiagram.sum_rowLens_eq_card, rowLens_shape, length_flatten]

theorem isSuperTableauRows_zero_iff_isTableauRows (rows : List (List α)) :
    IsSuperTableauRows (fun _ ↦ (0 : ZMod 2)) rows ↔ rows.IsTableauRows := by
  constructor <;> rintro ⟨hne, hrow, hc⟩
  · refine ⟨hne, fun r hr ↦ (isSuperRow_zero_iff_sortedLE r).mp (hrow r hr), ?_⟩
    exact hc.imp fun {a b} h ↦ (isSuperRowAbove_zero_iff a b).mp h
  · refine ⟨hne, fun r hr ↦ (isSuperRow_zero_iff_sortedLE r).mpr (hrow r hr), ?_⟩
    exact hc.imp fun {a b} h ↦ (isSuperRowAbove_zero_iff a b).mpr h

end SuperRowPredicates

end List

namespace SuperPlactic

open TauCeti

section FilterMapHelpers

private theorem count_filterMap_eq_countP {α β : Type*} [BEq β] [LawfulBEq β]
    (f : α → Option β) (L : List α) (b : β) :
    (L.filterMap f).count b = L.countP (fun a ↦ f a == some b) := by
  induction L with
  | nil => simp
  | cons a L ih =>
    cases h : f a with
    | none => simp [h, ih]
    | some v =>
      by_cases hv : v = b
      · subst hv; simp [h, ih]
      · simp [h, ih, hv]

private theorem length_filterMap_eq_countP {α β : Type*} (f : α → Option β) (L : List α) :
    (L.filterMap f).length = L.countP (fun a ↦ (f a).isSome) := by
  induction L with
  | nil => simp
  | cons a L ih =>
    cases h : f a <;> simp [h, ih]

private theorem sum_map_range (n : ℕ) (f : ℕ → ℕ) :
    ((List.range n).map f).sum = ∑ j ∈ Finset.range n, f j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
    simp

private theorem countP_range_eq_card_filter {N : ℕ} (p : ℕ → Bool) :
    (List.range N).countP p = ((Finset.range N).filter (fun i ↦ p i = true)).card := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.countP_append, List.countP_cons, List.countP_nil,
      Finset.range_add_one, Finset.filter_insert]
    split_ifs with hp <;> simp [ih, hp, Finset.mem_range]

private theorem card_filter_cells_col (μ : YoungDiagram) (p : ℕ × ℕ → Prop) [DecidablePred p]
    {M : ℕ} (hM : μ.rowLen 0 ≤ M) :
    (μ.cells.filter p).card =
      ∑ j ∈ Finset.range M, ((Finset.range (μ.colLen j)).filter fun i ↦ p (i, j)).card := by
  have hswap : (μ.cells.filter p).card =
      (μ.transpose.cells.filter fun c ↦ p c.swap).card := by
    refine Finset.card_bij (fun c _ ↦ c.swap) (fun c hc ↦ ?_)
      (fun a _ b _ h ↦ Prod.swap_injective h) fun c hc ↦ ?_
    · simp only [Finset.mem_filter, YoungDiagram.mem_cells, YoungDiagram.mem_transpose,
        Prod.swap_swap] at hc ⊢
      exact hc
    · simp only [Finset.mem_filter, YoungDiagram.mem_cells, YoungDiagram.mem_transpose] at hc
      exact ⟨c.swap, Finset.mem_filter.mpr ⟨hc.1, by simpa using hc.2⟩, by simp⟩
  rw [hswap, YoungDiagram.card_filter_cells μ.transpose (fun c ↦ p c.swap)
    (by simpa [YoungDiagram.colLen_transpose] using hM)]
  simp only [YoungDiagram.rowLen_transpose, Prod.swap]

end FilterMapHelpers

/-! ### Diagram-indexed straight super tableaux -/

/-- A straight super tableau of shape `μ` over a signed totally ordered alphabet `(α, ε)`: a filling
of the cells of `μ` by `Option α` (`some` inside `μ`, `none` outside `μ`) satisfying
`superRowRel ε` along rows and `superColRel ε` down columns. -/
structure SuperTableau {α : Type*} [LinearOrder α] (ε : α → ZMod 2) (μ : YoungDiagram) where
  /-- `entry i j` holds `some a` inside `μ` and `none` outside `μ`. -/
  entry : ℕ → ℕ → Option α
  /-- Every cell of `μ` carries a `some` entry. -/
  isSome' : ∀ {i j : ℕ}, (i, j) ∈ μ → (entry i j).isSome
  /-- Every cell outside `μ` carries `none`. -/
  zeros' : ∀ {i j : ℕ}, (i, j) ∉ μ → entry i j = none
  /-- Row entries satisfy `superRowRel ε`. -/
  row_rel' : ∀ {i j₁ j₂ : ℕ} {x y : α},
    j₁ < j₂ → (i, j₂) ∈ μ → entry i j₁ = some x → entry i j₂ = some y → superRowRel ε x y
  /-- Column entries satisfy `superColRel ε`. -/
  col_rel' : ∀ {i₁ i₂ j : ℕ} {x y : α},
    i₁ < i₂ → (i₂, j) ∈ μ → entry i₁ j = some x → entry i₂ j = some y → superColRel ε x y

namespace SuperTableau

section Core

variable {α : Type*} [LinearOrder α] {ε : α → ZMod 2} {μ : YoungDiagram}

@[macro_inline]
instance instFunLike : FunLike (SuperTableau ε μ) ℕ (ℕ → Option α) where
  coe := SuperTableau.entry
  coe_injective T T' h := by
    cases T
    cases T'
    congr

@[simp, grind =]
theorem to_fun_eq_coe (T : SuperTableau ε μ) : T.entry = (T : ℕ → ℕ → Option α) :=
  rfl

@[simp, grind =]
theorem mk_apply (entry : ℕ → ℕ → Option α)
    (h₁ : ∀ {i j : ℕ}, (i, j) ∈ μ → (entry i j).isSome)
    (h₂ : ∀ {i j : ℕ}, (i, j) ∉ μ → entry i j = none)
    (h₃ : ∀ {i j₁ j₂ : ℕ} {x y : α},
      j₁ < j₂ → (i, j₂) ∈ μ → entry i j₁ = some x → entry i j₂ = some y → superRowRel ε x y)
    (h₄ : ∀ {i₁ i₂ j : ℕ} {x y : α},
      i₁ < i₂ → (i₂, j) ∈ μ → entry i₁ j = some x → entry i₂ j = some y → superColRel ε x y)
    (i j : ℕ) :
    (⟨entry, h₁, h₂, h₃, h₄⟩ : SuperTableau ε μ) i j = entry i j :=
  rfl

@[ext]
theorem ext {T T' : SuperTableau ε μ} (h : ∀ i j, T i j = T' i j) : T = T' :=
  DFunLike.ext T T' fun _ ↦ funext (h _)

/-- Copy of a `SuperTableau ε μ` with a new `entry` function equal to the old one. -/
protected def copy (T : SuperTableau ε μ) (entry' : ℕ → ℕ → Option α) (h : entry' = T) :
    SuperTableau ε μ where
  entry := entry'
  isSome' := h.symm ▸ T.isSome'
  zeros' := h.symm ▸ T.zeros'
  row_rel' := h.symm ▸ T.row_rel'
  col_rel' := h.symm ▸ T.col_rel'

@[simp]
theorem coe_copy (T : SuperTableau ε μ) (entry' : ℕ → ℕ → Option α) (h : entry' = T) :
    ⇑(T.copy entry' h) = entry' :=
  rfl

theorem copy_eq (T : SuperTableau ε μ) (entry' : ℕ → ℕ → Option α) (h : entry' = T) :
    T.copy entry' h = T :=
  DFunLike.ext' h

theorem isSome (T : SuperTableau ε μ) {i j : ℕ} (h : (i, j) ∈ μ) : (T i j).isSome :=
  T.isSome' h

@[simp]
theorem zeros (T : SuperTableau ε μ) {i j : ℕ} (h : (i, j) ∉ μ) : T i j = none :=
  T.zeros' h

@[simp]
theorem isSome_iff (T : SuperTableau ε μ) {i j : ℕ} : (T i j).isSome ↔ (i, j) ∈ μ := by
  by_cases h : (i, j) ∈ μ
  · simp [h, T.isSome h]
  · simp [h, T.zeros h]

/-- Total value in `α` of `T` at an interior cell `(i, j) ∈ μ`. -/
def get (T : SuperTableau ε μ) (i j : ℕ) (h : (i, j) ∈ μ) : α :=
  (T i j).get (T.isSome h)

@[simp, grind =]
theorem some_get (T : SuperTableau ε μ) {i j : ℕ} (h : (i, j) ∈ μ) :
    some (T.get i j h) = T i j :=
  Option.some_get (T.isSome h)

theorem eq_some_get (T : SuperTableau ε μ) {i j : ℕ} (h : (i, j) ∈ μ) :
    T i j = some (T.get i j h) :=
  (T.some_get h).symm

theorem get_eq_of_eq_some (T : SuperTableau ε μ) {i j : ℕ} (h : (i, j) ∈ μ) {x : α}
    (hx : T i j = some x) : T.get i j h = x :=
  Option.some.inj (by rw [T.some_get h, hx])

theorem rowRel (T : SuperTableau ε μ) {i j₁ j₂ : ℕ} (hj : j₁ < j₂) (h₂ : (i, j₂) ∈ μ) :
    superRowRel ε (T.get i j₁ (μ.up_left_mem le_rfl hj.le h₂)) (T.get i j₂ h₂) :=
  T.row_rel' hj h₂ (T.eq_some_get _) (T.eq_some_get h₂)

theorem colRel (T : SuperTableau ε μ) {i₁ i₂ j : ℕ} (hi : i₁ < i₂) (h₂ : (i₂, j) ∈ μ) :
    superColRel ε (T.get i₁ j (μ.up_left_mem hi.le le_rfl h₂)) (T.get i₂ j h₂) :=
  T.col_rel' hi h₂ (T.eq_some_get _) (T.eq_some_get h₂)

theorem get_le_of_le (T : SuperTableau ε μ) {i₁ i₂ j₁ j₂ : ℕ}
    (hi : i₁ ≤ i₂) (hj : j₁ ≤ j₂) (h₂ : (i₂, j₂) ∈ μ) :
    T.get i₁ j₁ (μ.up_left_mem hi hj h₂) ≤ T.get i₂ j₂ h₂ := by
  have hmid : (i₁, j₂) ∈ μ := μ.up_left_mem hi le_rfl h₂
  have h1 : T.get i₁ j₁ (μ.up_left_mem hi hj h₂) ≤ T.get i₁ j₂ hmid := by
    rcases hj.lt_or_eq with hj | rfl
    · exact (T.rowRel hj hmid).le
    · exact le_rfl
  have h2 : T.get i₁ j₂ hmid ≤ T.get i₂ j₂ h₂ := by
    rcases hi.lt_or_eq with hi | rfl
    · exact (T.colRel hi h₂).le
    · exact le_rfl
  exact h1.trans h2

theorem ext_iff_cells {T T' : SuperTableau ε μ} :
    T = T' ↔ ∀ c : μ.cells, T c.val.1 c.val.2 = T' c.val.1 c.val.2 := by
  refine ⟨fun h c ↦ by rw [h], fun h ↦ ext fun i j ↦ ?_⟩
  by_cases hij : (i, j) ∈ μ
  · exact h ⟨(i, j), hij⟩
  · rw [T.zeros hij, T'.zeros hij]

@[instance_reducible]
def instDecidableEq (ε : α → ZMod 2) (μ : YoungDiagram) : DecidableEq (SuperTableau ε μ) :=
  fun T T' ↦ decidable_of_iff (∀ c : μ.cells, T c.val.1 c.val.2 =
      T' c.val.1 c.val.2) ext_iff_cells.symm

attribute [instance] instDecidableEq

/-- Predicate characterizing valid super cell fillings `μ.cells → α`. -/
def IsSuperCellFilling (ε : α → ZMod 2) (μ : YoungDiagram) (f : μ.cells → α) : Prop :=
  (∀ c₁ c₂ : μ.cells, c₁.val.1 = c₂.val.1 → c₁.val.2 < c₂.val.2 → superRowRel ε (f c₁) (f c₂)) ∧
    (∀ c₁ c₂ : μ.cells, c₁.val.2 = c₂.val.2 → c₁.val.1 < c₂.val.1 → superColRel ε (f c₁) (f c₂))

instance instDecidablePredIsSuperCellFilling (ε : α → ZMod 2) (μ : YoungDiagram) :
    DecidablePred (IsSuperCellFilling ε μ) := fun f ↦
  inferInstanceAs (Decidable
    ((∀ c₁ c₂ : μ.cells, c₁.val.1 = c₂.val.1 → c₁.val.2 < c₂.val.2 → superRowRel ε (f c₁) (f c₂)) ∧
      (∀ c₁ c₂ : μ.cells, c₁.val.2 = c₂.val.2 → c₁.val.1 < c₂.val.1 → superColRel ε (f c₁) (f c₂))))

/-- Equivalence between `SuperTableau ε μ` and valid cell fillings `μ.cells → α`. -/
def cellFillingEquiv (ε : α → ZMod 2) (μ : YoungDiagram) :
    SuperTableau ε μ ≃ { f : μ.cells → α // IsSuperCellFilling ε μ f } where
  toFun T :=
    ⟨fun c ↦ T.get c.val.1 c.val.2 c.property,
      ⟨fun ⟨⟨i₁, j₁⟩, hc₁⟩ ⟨⟨i₂, j₂⟩, hc₂⟩ hrow hcol ↦ by
        dsimp at hrow hcol
        subst hrow
        exact T.rowRel hcol hc₂,
      fun ⟨⟨i₁, j₁⟩, hc₁⟩ ⟨⟨i₂, j₂⟩, hc₂⟩ hcol hrow ↦ by
        dsimp at hrow hcol
        subst hcol
        exact T.colRel hrow hc₂⟩⟩
  invFun f :=
    { entry := fun i j ↦ if h : (i, j) ∈ μ then some (f.val ⟨(i, j), h⟩) else none
      isSome' := fun h ↦ by simp [h]
      zeros' := fun h ↦ by simp [h]
      row_rel' := fun hj h₂ hx hy ↦ by
        have h₁ := μ.up_left_mem le_rfl hj.le h₂
        rw [dite_eq_left h₁] at hx
        rw [dite_eq_left h₂] at hy
        cases hx
        cases hy
        exact f.property.1 ⟨(_, _), h₁⟩ ⟨(_, _), h₂⟩ rfl hj
      col_rel' := fun hi h₂ hx hy ↦ by
        have h₁ := μ.up_left_mem hi.le le_rfl h₂
        rw [dite_eq_left h₁] at hx
        rw [dite_eq_left h₂] at hy
        cases hx
        cases hy
        exact f.property.2 ⟨(_, _), h₁⟩ ⟨(_, _), h₂⟩ rfl hi }
  left_inv T := ext fun i j ↦ by
    change (if h : (i, j) ∈ μ then some (T.get i j h) else none) = T i j
    split_ifs with h
    · exact T.eq_some_get h |>.symm
    · exact (T.zeros h).symm
  right_inv f := Subtype.ext <| funext fun ⟨⟨i, j⟩, hc⟩ ↦ by
    apply Option.some.inj
    rw [SuperTableau.some_get _ hc]
    change (if h : (i, j) ∈ μ then some (f.val ⟨(i, j), h⟩) else none) = some (f.val ⟨(i, j), hc⟩)
    rw [dite_eq_left (by simpa using hc)]

instance instFintype [Fintype α] (ε : α → ZMod 2) (μ : YoungDiagram) :
    Fintype (SuperTableau ε μ) :=
  Fintype.ofEquiv _ (cellFillingEquiv ε μ).symm

/-- Transpose a super tableau over `ε` into one of shape `μ.transpose` over `flipParity ε`. -/
def transpose (T : SuperTableau ε μ) : SuperTableau (flipParity ε) μ.transpose where
  entry i j := T j i
  isSome' h := T.isSome (YoungDiagram.mem_transpose.mp h)
  zeros' h := T.zeros fun hc ↦ h (YoungDiagram.mem_transpose.mpr hc)
  row_rel' hj h₂ hx hy := by
    rw [superRowRel_flipParity_iff]
    exact T.col_rel' hj (YoungDiagram.mem_transpose.mp h₂) hx hy
  col_rel' hi h₂ hx hy := by
    rw [superColRel_flipParity_iff]
    exact T.row_rel' hi (YoungDiagram.mem_transpose.mp h₂) hx hy

@[simp]
theorem transpose_apply (T : SuperTableau ε μ) (i j : ℕ) :
    T.transpose i j = T j i :=
  rfl

@[simp]
theorem transpose_get (T : SuperTableau ε μ) {i j : ℕ} (h : (i, j) ∈ μ.transpose) :
    T.transpose.get i j h = T.get j i (YoungDiagram.mem_transpose.mp h) :=
  rfl

/-- Transpose involution on straight super tableaux across `flipParity` and `μ.transpose`. -/
def transposeEquiv (ε : α → ZMod 2) (μ : YoungDiagram) :
    SuperTableau ε μ ≃ SuperTableau (flipParity ε) μ.transpose where
  toFun := transpose
  invFun T :=
    { entry := fun i j ↦ T j i
      isSome' := fun h ↦ T.isSome (YoungDiagram.mem_transpose.mpr h)
      zeros' := fun h ↦ T.zeros fun hc ↦ h (YoungDiagram.mem_transpose.mp hc)
      row_rel' := fun hj h₂ hx hy ↦ by
        rw [← superColRel_flipParity_iff]
        exact T.col_rel' hj (YoungDiagram.mem_transpose.mpr h₂) hx hy
      col_rel' := fun hi h₂ hx hy ↦ by
        rw [← superRowRel_flipParity_iff]
        exact T.row_rel' hi (YoungDiagram.mem_transpose.mpr h₂) hx hy }
  left_inv _ := ext fun _ _ ↦ rfl
  right_inv _ := ext fun _ _ ↦ rfl

@[simp]
theorem transposeEquiv_apply (T : SuperTableau ε μ) :
    transposeEquiv ε μ T = T.transpose :=
  rfl

@[simp]
theorem transposeEquiv_symm_apply (T : SuperTableau (flipParity ε) μ.transpose) (i j : ℕ) :
    (transposeEquiv ε μ).symm T i j = T j i :=
  rfl

/-! ### Row-list representation, column reading word, and content -/

/-- The rows of `T : SuperTableau ε μ`, listed from top to bottom and left to right. -/
def toRows (T : SuperTableau ε μ) : List (List α) :=
  List.ofFn fun i : Fin (μ.colLen 0) ↦
    List.ofFn fun j : Fin (μ.rowLen i) ↦
      T.get i j (YoungDiagram.mem_iff_lt_rowLen.mpr j.isLt)

@[simp]
theorem length_toRows (T : SuperTableau ε μ) : T.toRows.length = μ.colLen 0 := by
  simp [toRows]

@[simp]
theorem map_length_toRows (T : SuperTableau ε μ) :
    T.toRows.map List.length = μ.rowLens := by
  simp [toRows, YoungDiagram.rowLens, ← List.ofFn_getElem_eq_map]

@[simp]
theorem getElem_toRows (T : SuperTableau ε μ) (i : ℕ) (hi : i < T.toRows.length) :
    T.toRows[i] = List.ofFn fun j : Fin (μ.rowLen i) ↦
      T.get i j (YoungDiagram.mem_iff_lt_rowLen.mpr j.isLt) := by
  simp [toRows]

theorem getElem_getElem_toRows (T : SuperTableau ε μ) {i j : ℕ}
    (hi : i < T.toRows.length) (hj : j < T.toRows[i].length) :
    T.toRows[i][j] = T.get i j (YoungDiagram.mem_iff_lt_rowLen.mpr (by simpa using hj)) := by
  simp [getElem_toRows T i hi]

theorem isSuperTableauRows_toRows (T : SuperTableau ε μ) :
    T.toRows.IsSuperTableauRows ε := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [toRows, List.mem_ofFn]
    rintro ⟨i, hi⟩
    have hpos : 0 < μ.rowLen i :=
      YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr i.isLt)
    have hlen := congrArg List.length hi
    simp only [List.length_ofFn, List.length_nil] at hlen
    omega
  · simp only [toRows, List.forall_mem_ofFn_iff]
    intro i
    rw [List.isSuperRow_def, List.pairwise_ofFn]
    intro j₁ j₂ hj
    exact T.rowRel (Fin.lt_def.mp hj) (YoungDiagram.mem_iff_lt_rowLen.mpr j₂.isLt)
  · apply List.Pairwise.isChain
    simp only [toRows, List.pairwise_ofFn]
    intro i₁ i₂ hi
    refine ⟨by simpa using μ.rowLen_anti i₁ i₂ (Fin.le_def.mp hi.le), fun j _ hl ↦ ?_⟩
    simp only [List.length_ofFn] at hl
    simpa using T.colRel (Fin.lt_def.mp hi) (YoungDiagram.mem_iff_lt_rowLen.mpr hl)

theorem toRows_injective : Function.Injective (toRows (α := α) (ε := ε) (μ := μ)) := by
  intro T T' h
  rw [ext_iff_cells]
  intro ⟨⟨i, j⟩, hij⟩
  have hi : i < μ.colLen 0 := μ.lt_colLen_zero_of_mem hij
  have hj : j < μ.rowLen i := YoungDiagram.mem_iff_lt_rowLen.mp hij
  have hget := congrArg (fun rs ↦ (rs[i]?.getD [])[j]?) h
  have aux (U : SuperTableau ε μ) : (U.toRows[i]?.getD [])[j]? = some (U.get i j hij) := by
    have hiU : i < U.toRows.length := by simpa using hi
    have hjU : j < U.toRows[i].length := by simpa [U.getElem_toRows i hiU] using hj
    rw [List.getElem?_eq_getElem hiU, Option.getD_some, List.getElem?_eq_getElem hjU,
      U.getElem_getElem_toRows hiU hjU]
  rw [aux T, aux T', Option.some.injEq] at hget
  rw [T.eq_some_get hij, T'.eq_some_get hij, hget]

omit [LinearOrder α] in
private theorem length_getElem_of_shape {rows : List (List α)}
    (hshape : rows.map List.length = μ.rowLens) {i : ℕ} (hi : i < rows.length) :
    rows[i].length = μ.rowLen i := by
  rw [← YoungDiagram.getD_rowLens, ← hshape, List.getD_eq_getElem _ _ (by simpa using hi),
    List.getElem_map]

/-- Construct a `SuperTableau ε μ` from a valid list of rows of shape `μ.rowLens`. -/
def ofRows {rows : List (List α)} (hrows : rows.IsSuperTableauRows ε)
    (hshape : rows.map List.length = μ.rowLens) : SuperTableau ε μ where
  entry i j := rows[i]?.bind (·[j]?)
  isSome' {i j} hij := by
    have hi : i < rows.length := by
      simpa [← List.length_map (f := List.length), hshape] using μ.lt_colLen_zero_of_mem hij
    have hj : j < rows[i].length := by
      rw [length_getElem_of_shape hshape hi]
      exact YoungDiagram.mem_iff_lt_rowLen.mp hij
    simp [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj]
  zeros' {i j} hij := by
    by_cases hi : i < rows.length
    · have hj : rows[i].length ≤ j := by
        rw [length_getElem_of_shape hshape hi, ← not_lt, ← YoungDiagram.mem_iff_lt_rowLen]
        exact hij
      simp [List.getElem?_eq_getElem hi, List.getElem?_eq_none hj]
    · simp [List.getElem?_eq_none (not_lt.mp hi)]
  row_rel' {i j₁ j₂ x y} hj h₂ hx hy := by
    have hi : i < rows.length := by
      simpa [← List.length_map (f := List.length), hshape] using μ.lt_colLen_zero_of_mem h₂
    have hj₂ : j₂ < rows[i].length := by
      rw [length_getElem_of_shape hshape hi]
      exact YoungDiagram.mem_iff_lt_rowLen.mp h₂
    have hj₁ : j₁ < rows[i].length := hj.trans hj₂
    rw [List.getElem?_eq_getElem hi, Option.bind_some, List.getElem?_eq_getElem hj₁,
      Option.some.injEq] at hx
    rw [List.getElem?_eq_getElem hi, Option.bind_some, List.getElem?_eq_getElem hj₂,
      Option.some.injEq] at hy
    subst hx hy
    have hpair := hrows.isSuperRow _ (List.getElem_mem hi)
    rw [List.isSuperRow_def, List.pairwise_iff_getElem] at hpair
    exact hpair j₁ j₂ hj₁ hj₂ hj
  col_rel' {i₁ i₂ j x y} hi h₂ hx hy := by
    have hi₂ : i₂ < rows.length := by
      simpa [← List.length_map (f := List.length), hshape] using μ.lt_colLen_zero_of_mem h₂
    have hi₁ : i₁ < rows.length := hi.trans hi₂
    have hj₂ : j < rows[i₂].length := by
      rw [length_getElem_of_shape hshape hi₂]
      exact YoungDiagram.mem_iff_lt_rowLen.mp h₂
    have hj₁ : j < rows[i₁].length := by
      have h₁ : (i₁, j) ∈ μ := μ.up_left_mem hi.le le_rfl h₂
      rw [length_getElem_of_shape hshape hi₁]
      exact YoungDiagram.mem_iff_lt_rowLen.mp h₁
    rw [List.getElem?_eq_getElem hi₁, Option.bind_some, List.getElem?_eq_getElem hj₁,
      Option.some.injEq] at hx
    rw [List.getElem?_eq_getElem hi₂, Option.bind_some, List.getElem?_eq_getElem hj₂,
      Option.some.injEq] at hy
    subst hx hy
    have hab := (List.pairwise_iff_getElem.mp hrows.isChain.pairwise)
      (i := i₁) (j := i₂) hi₁ hi₂ hi
    exact hab.getElem_colRel j hj₁ hj₂

@[simp]
theorem ofRows_apply {rows : List (List α)} (hrows : rows.IsSuperTableauRows ε)
    (hshape : rows.map List.length = μ.rowLens) (i j : ℕ) :
    ofRows hrows hshape i j = rows[i]?.bind (·[j]?) :=
  rfl

@[simp]
theorem toRows_ofRows {rows : List (List α)} (hrows : rows.IsSuperTableauRows ε)
    (hshape : rows.map List.length = μ.rowLens) :
    (ofRows hrows hshape).toRows = rows := by
  have hlen : rows.length = μ.colLen 0 := by
    have h := congrArg List.length hshape
    simpa using h
  refine List.ext_getElem (by simp [hlen]) fun i hi₁ hi₂ ↦ ?_
  rw [getElem_toRows]
  refine List.ext_getElem (by simp [length_getElem_of_shape hshape hi₂]) fun j hj₁ hj₂ ↦ ?_
  rw [List.getElem_ofFn]
  refine get_eq_of_eq_some _ _ ?_
  change rows[i]?.bind (·[j]?) = some rows[i][j]
  rw [List.getElem?_eq_getElem hi₂, Option.bind_some, List.getElem?_eq_getElem hj₂]

/-- Equivalence between `SuperTableau ε μ` and valid `List (List α)` row representations of shape
`μ.rowLens`. -/
def rowsEquiv (ε : α → ZMod 2) (μ : YoungDiagram) :
    SuperTableau ε μ ≃
      { rows : List (List α) // rows.IsSuperTableauRows ε ∧ rows.map List.length = μ.rowLens } where
  toFun T := ⟨T.toRows, T.isSuperTableauRows_toRows, T.map_length_toRows⟩
  invFun r := ofRows r.property.1 r.property.2
  left_inv T := toRows_injective (toRows_ofRows T.isSuperTableauRows_toRows T.map_length_toRows)
  right_inv r := Subtype.ext (toRows_ofRows r.property.1 r.property.2)

@[simp]
theorem rowsEquiv_apply_coe (T : SuperTableau ε μ) :
    (rowsEquiv ε μ T : List (List α)) = T.toRows :=
  rfl

@[simp]
theorem toRows_rowsEquiv_symm
    (r : { rows : List (List α) //
      rows.IsSuperTableauRows ε ∧ rows.map List.length = μ.rowLens }) :
    ((rowsEquiv ε μ).symm r).toRows = r.val :=
  toRows_ofRows r.property.1 r.property.2

/-- The `j`-th column reading word of `T`, read from bottom to top. -/
def colWord (T : SuperTableau ε μ) (j : ℕ) : List α :=
  (List.range (μ.colLen 0)).reverse.filterMap fun i ↦ T i j

/-- Explicit unfolding of `SuperPlactic.SuperTableau.colWord`. -/
theorem colWord_def (T : SuperTableau ε μ) (j : ℕ) :
    T.colWord j = (List.range (μ.colLen 0)).reverse.filterMap fun i ↦ T i j :=
  rfl

/-- The column reading word `\R(T)`, reading columns left to right and each column from bottom
to top. -/
def colReading (T : SuperTableau ε μ) : List α :=
  (List.range (μ.rowLen 0)).flatMap T.colWord

/-- Explicit unfolding of `SuperPlactic.SuperTableau.colReading`. -/
theorem colReading_def (T : SuperTableau ε μ) :
    T.colReading = (List.range (μ.rowLen 0)).flatMap T.colWord :=
  rfl

/-- The multiset content of a straight super tableau `T`. -/
def content (T : SuperTableau ε μ) : Multiset α :=
  ↑T.colReading

theorem coe_colReading (T : SuperTableau ε μ) : (T.colReading : Multiset α) = T.content :=
  rfl

theorem colWord_eq_nil_of_rowLen_le (T : SuperTableau ε μ) {j : ℕ} (hj : μ.rowLen 0 ≤ j) :
    T.colWord j = [] := by
  rw [colWord, List.filterMap_eq_nil_iff]
  intro i _
  exact T.zeros fun hc ↦ absurd (YoungDiagram.mem_iff_lt_rowLen.mp hc)
    (not_lt.mpr (hj.trans' (μ.rowLen_anti 0 i (Nat.zero_le _))))

theorem mem_colWord_iff (T : SuperTableau ε μ) {j : ℕ} {a : α} :
    a ∈ T.colWord j ↔ ∃ i, ∃ h : (i, j) ∈ μ, T.get i j h = a := by
  simp only [colWord, List.mem_filterMap, List.mem_reverse, List.mem_range]
  constructor
  · rintro ⟨i, _, hi⟩
    have hmem : (i, j) ∈ μ := (T.isSome_iff).mp (Option.isSome_iff_exists.mpr ⟨a, hi⟩)
    exact ⟨i, hmem, T.get_eq_of_eq_some hmem hi⟩
  · rintro ⟨i, hmem, rfl⟩
    exact ⟨i, μ.lt_colLen_zero_of_mem hmem, T.eq_some_get hmem⟩

@[simp]
theorem count_colReading (T : SuperTableau ε μ) (a : α) :
    T.colReading.count a = (μ.cells.filter fun c ↦ T c.1 c.2 = some a).card := by
  rw [colReading, List.count_flatMap, sum_map_range]
  dsimp only [Function.comp_def]
  have hrow : ∀ j ∈ Finset.range (μ.rowLen 0),
      (T.colWord j).count a = ((Finset.range (μ.colLen j)).filter fun i ↦ T i j = some a).card := by
    intro j _
    rw [colWord, count_filterMap_eq_countP, List.countP_reverse, countP_range_eq_card_filter]
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, beq_iff_eq]
    constructor
    · rintro ⟨_, hij⟩
      have hmem : (i, j) ∈ μ := (T.isSome_iff).mp (Option.isSome_iff_exists.mpr ⟨a, hij⟩)
      exact ⟨YoungDiagram.mem_iff_lt_colLen.mp hmem, hij⟩
    · rintro ⟨hi, hij⟩
      have hmem : (i, j) ∈ μ := YoungDiagram.mem_iff_lt_colLen.mpr hi
      exact ⟨(YoungDiagram.mem_iff_lt_colLen.mp hmem).trans_le (μ.colLen_anti 0 j (Nat.zero_le _)),
        hij⟩
  rw [Finset.sum_congr rfl hrow, ← card_filter_cells_col μ (fun c ↦ T c.1 c.2 = some a) le_rfl]

@[simp]
theorem count_content (T : SuperTableau ε μ) (a : α) :
    T.content.count a = (μ.cells.filter fun c ↦ T c.1 c.2 = some a).card := by
  rw [content, Multiset.coe_count, count_colReading]

@[simp]
theorem length_colReading (T : SuperTableau ε μ) : T.colReading.length = μ.card := by
  rw [colReading, List.length_flatMap, sum_map_range]
  have hrow : ∀ j ∈ Finset.range (μ.rowLen 0),
      (T.colWord j).length = ((Finset.range (μ.colLen j)).filter fun _ ↦ True).card := by
    intro j _
    rw [colWord, length_filterMap_eq_countP, List.countP_reverse, countP_range_eq_card_filter]
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, isSome_iff, and_true]
    exact ⟨fun ⟨_, hij⟩ ↦ YoungDiagram.mem_iff_lt_colLen.mp hij,
      fun hi ↦ ⟨(hi.trans_le (μ.colLen_anti 0 j (Nat.zero_le _))),
        YoungDiagram.mem_iff_lt_colLen.mpr hi⟩⟩
  rw [Finset.sum_congr rfl hrow, ← card_filter_cells_col μ (fun _ ↦ True) le_rfl]
  simp [YoungDiagram.card]

@[simp]
theorem card_content (T : SuperTableau ε μ) : T.content.card = μ.card := by
  rw [content, Multiset.coe_card, length_colReading]

theorem mem_colReading_iff (T : SuperTableau ε μ) {a : α} :
    a ∈ T.colReading ↔ ∃ i j, ∃ h : (i, j) ∈ μ, T.get i j h = a := by
  rw [colReading, List.mem_flatMap]
  constructor
  · rintro ⟨j, _, ha⟩
    obtain ⟨i, hmem, rfl⟩ := (T.mem_colWord_iff).mp ha
    exact ⟨i, j, hmem, rfl⟩
  · rintro ⟨i, j, hmem, rfl⟩
    refine ⟨j, List.mem_range.mpr ?_, (T.mem_colWord_iff).mpr ⟨i, hmem, rfl⟩⟩
    exact (YoungDiagram.mem_iff_lt_rowLen.mp hmem).trans_le (μ.rowLen_anti 0 i (Nat.zero_le _))

theorem count_toRows_flatten (T : SuperTableau ε μ) (a : α) :
    T.toRows.flatten.count a = (μ.cells.filter fun c ↦ T c.1 c.2 = some a).card := by
  rw [List.count_flatten, sum_map_range_eq_toRows_sum a]
  rw [YoungDiagram.card_filter_cells μ (fun c ↦ T c.1 c.2 = some a) le_rfl]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi' : i < T.toRows.length := by simpa using Finset.mem_range.mp hi
  rw [List.getElem?_eq_getElem hi', Option.getD_some, T.getElem_toRows i hi',
    count_ofFn_eq_card_filter]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hj, _, heq⟩
    exact ⟨hj, by simp [← heq]⟩
  · rintro ⟨hj, heq⟩
    exact ⟨hj, hj, T.get_eq_of_eq_some (YoungDiagram.mem_iff_lt_rowLen.mpr hj) heq⟩
where
  sum_map_range_eq_toRows_sum (a : α) :
      (T.toRows.map (List.count a)).sum =
        ∑ i ∈ Finset.range (μ.colLen 0), (T.toRows[i]?.getD []).count a := by
    conv_lhs => rw [toRows]
    simp only [List.map_ofFn, List.sum_ofFn, Finset.sum_fin_eq_sum_range]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi' : i < μ.colLen 0 := Finset.mem_range.mp hi
    have hi'' : i < T.toRows.length := by simpa using hi'
    rw [dite_eq_left hi', List.getElem?_eq_getElem hi'', Option.getD_some,
      T.getElem_toRows i hi'']
    rfl
  count_ofFn_eq_card_filter {n : ℕ} (f : Fin n → α) (a : α) :
      (List.ofFn f).count a =
        ((Finset.range n).filter fun j ↦ ∃ hj : j < n, f ⟨j, hj⟩ = a).card := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.ofFn_succ', List.concat_eq_append, List.count_append, List.count_singleton, ih,
        Finset.range_add_one, Finset.filter_insert]
      have hlast : f (Fin.last n) = f ⟨n, Nat.lt_succ_self n⟩ := rfl
      rw [hlast]
      by_cases hf : f ⟨n, Nat.lt_succ_self n⟩ = a
      · have hmem : (∃ h : n < n + 1, f ⟨n, h⟩ = a) := ⟨Nat.lt_succ_self n, hf⟩
        rw [ite_eq_left hmem, Finset.card_insert_of_notMem (by simp), beq_iff_eq.mpr hf,
          ite_eq_left (rfl : true = true)]
        refine congrArg (· + 1) (congrArg Finset.card ?_)
        ext j
        simp only [Finset.mem_filter, Finset.mem_range]
        exact ⟨fun ⟨hj, _, hfa⟩ ↦ ⟨hj, hj.trans (Nat.lt_succ_self n), hfa⟩,
          fun ⟨hj, _, hfa⟩ ↦ ⟨hj, hj, hfa⟩⟩
      · have hnot : ¬ (∃ h : n < n + 1, f ⟨n, h⟩ = a) := fun ⟨_, h⟩ ↦ hf h
        rw [ite_eq_right hnot, beq_eq_false_iff_ne.mpr hf, ite_eq_right Bool.false_ne_true,
          Nat.add_zero]
        refine congrArg Finset.card ?_
        ext j
        simp only [Finset.mem_filter, Finset.mem_range]
        exact ⟨fun ⟨hj, _, hfa⟩ ↦ ⟨hj, hj.trans (Nat.lt_succ_self n), hfa⟩,
          fun ⟨hj, _, hfa⟩ ↦ ⟨hj, hj, hfa⟩⟩

/-- The column reading word is a permutation of the row-concatenated entries of `T`. -/
theorem colReading_perm_toRows_flatten (T : SuperTableau ε μ) :
    T.colReading.Perm T.toRows.flatten := by
  rw [List.perm_iff_count]
  intro a
  rw [count_colReading, count_toRows_flatten]

/-- Every column word of `T`, read from top to bottom, is pairwise related by `superColRel ε`. -/
theorem pairwise_reverse_colWord (T : SuperTableau ε μ) (j : ℕ) :
    (T.colWord j).reverse.Pairwise (superColRel ε) := by
  rw [colWord, List.filterMap_reverse, List.reverse_reverse]
  have hr : (List.range (μ.colLen 0)).Pairwise (· < ·) :=
    List.pairwise_iff_getElem.mpr fun _ _ _ _ h ↦ by simpa using h
  have aux : ∀ L : List ℕ, L.Pairwise (· < ·) →
      (L.filterMap fun i ↦ T i j).Pairwise (superColRel ε) := by
    intro L hL
    induction L with
    | nil => simp
    | cons i L ih =>
      rw [List.pairwise_cons] at hL
      cases hi : T i j with
      | none =>
        simp only [List.filterMap_cons, hi]
        exact ih hL.2
      | some x =>
        simp only [List.filterMap_cons, hi, List.pairwise_cons]
        refine ⟨fun y hy ↦ ?_, ih hL.2⟩
        obtain ⟨i₂, hi₂L, hy₂⟩ := List.mem_filterMap.mp hy
        have hmem₂ : (i₂, j) ∈ μ := T.isSome_iff.mp (Option.isSome_iff_exists.mpr ⟨y, hy₂⟩)
        exact T.col_rel' (hL.1 i₂ hi₂L) hmem₂ hi hy₂
  exact aux _ hr

/-! ### Bridges to `SuperYoungTableau`, `SemistandardYoungTableau`, and `StandardYoungTableau` -/

/-- Convert a `(hookParity m n)`-super tableau to a `SuperYoungTableau m n μ`. -/
def toSuperYoungTableau {m n : ℕ} {μ : YoungDiagram}
    (T : SuperTableau (hookParity m n) μ) : SuperYoungTableau m n μ where
  entry i j := match T i j with | some a => a.val | none => 0
  entry_lt' h := by
    simp only [T.eq_some_get h]
    exact (T.get _ _ h).isLt
  row_weak' hj h₂ := by
    have h₁ := μ.up_left_mem le_rfl hj.le h₂
    simp only [T.eq_some_get h₁, T.eq_some_get h₂]
    exact Fin.le_iff_val_le_val.mp (T.rowRel hj h₂).le
  col_weak' hi h₂ := by
    have h₁ := μ.up_left_mem hi.le le_rfl h₂
    simp only [T.eq_some_get h₁, T.eq_some_get h₂]
    exact Fin.le_iff_val_le_val.mp (T.colRel hi h₂).le
  row_strict_odd' hj h₂ hodd := by
    have h₁ := μ.up_left_mem le_rfl hj.le h₂
    simp only [T.eq_some_get h₁, T.eq_some_get h₂] at hodd ⊢
    have hrel := T.rowRel hj h₂
    rw [superRowRel_iff_lt_of_eq_one (by simp [hookParity_apply, not_lt.mpr hodd])] at hrel
    exact hrel
  col_strict_even' hi h₂ heven := by
    have h₁ := μ.up_left_mem hi.le le_rfl h₂
    simp only [T.eq_some_get h₁, T.eq_some_get h₂] at heven ⊢
    have hrel := T.colRel hi h₂
    have heven₁ : (T.get _ _ h₁).val < m :=
      (Fin.le_iff_val_le_val.mp hrel.le).trans_lt heven
    rw [superColRel_iff_lt_of_eq_zero (by simp [hookParity_apply, heven₁])] at hrel
    exact hrel
  zeros' h := by simp [T.zeros h]

@[simp]
theorem toSuperYoungTableau_apply {m n : ℕ} {μ : YoungDiagram}
    (T : SuperTableau (hookParity m n) μ) (i j : ℕ) :
    T.toSuperYoungTableau i j = match T i j with | some a => a.val | none => 0 :=
  rfl

/-- Convert a `SuperYoungTableau m n μ` to a `SuperTableau (hookParity m n) μ`. -/
def ofSuperYoungTableau {m n : ℕ} {μ : YoungDiagram}
    (S : SuperYoungTableau m n μ) : SuperTableau (hookParity m n) μ where
  entry i j := if h : (i, j) ∈ μ then some ⟨S i j, S.entry_lt h⟩ else none
  isSome' h := by simp [h]
  zeros' h := by simp [h]
  row_rel' {i j₁ j₂ _ _} hj h₂ hx hy := by
    have h₁ := μ.up_left_mem le_rfl hj.le h₂
    rw [dite_eq_left h₁] at hx
    rw [dite_eq_left h₂] at hy
    cases hx
    cases hy
    by_cases hxm : S i j₁ < m
    · rw [superRowRel_iff_le_of_eq_zero (by simp [hookParity_apply, hxm])]
      exact S.row_weak hj h₂
    · rw [superRowRel_iff_lt_of_eq_one (by simp [hookParity_apply, hxm])]
      exact S.row_strict_odd hj h₂ (not_lt.mp hxm)
  col_rel' {i₁ i₂ j _ _} hi h₂ hx hy := by
    have h₁ := μ.up_left_mem hi.le le_rfl h₂
    rw [dite_eq_left h₁] at hx
    rw [dite_eq_left h₂] at hy
    cases hx
    cases hy
    by_cases hxm : S i₁ j < m
    · rw [superColRel_iff_lt_of_eq_zero (by simp [hookParity_apply, hxm])]
      by_cases hym : S i₂ j < m
      · exact S.col_strict_even hi h₂ hym
      · exact Fin.lt_def.mpr (lt_of_lt_of_le hxm (not_lt.mp hym))
    · rw [superColRel_iff_le_of_eq_one (by simp [hookParity_apply, hxm])]
      exact S.col_weak hi h₂

@[simp]
theorem ofSuperYoungTableau_apply {m n : ℕ} {μ : YoungDiagram}
    (S : SuperYoungTableau m n μ) (i j : ℕ) :
    ofSuperYoungTableau S i j =
      if h : (i, j) ∈ μ then some ⟨S i j, S.entry_lt h⟩ else none :=
  rfl

/-- Equivalence between `SuperTableau (hookParity m n) μ` over `Fin (m + n)` and
`SuperYoungTableau m n μ`. -/
def equivSuperYoungTableau (m n : ℕ) (μ : YoungDiagram) :
    SuperTableau (hookParity m n) μ ≃ SuperYoungTableau m n μ where
  toFun := toSuperYoungTableau
  invFun := ofSuperYoungTableau
  left_inv T := ext fun i j ↦ by
    rw [ofSuperYoungTableau_apply]
    by_cases h : (i, j) ∈ μ
    · rw [dite_eq_left h, ← T.some_get h]
      congr 1
      apply Fin.ext
      simp only [toSuperYoungTableau_apply, T.eq_some_get h]
    · rw [dite_eq_right h, T.zeros h]
  right_inv S := SuperYoungTableau.ext fun i j ↦ by
    rw [toSuperYoungTableau_apply, ofSuperYoungTableau_apply]
    by_cases h : (i, j) ∈ μ
    · rw [dite_eq_left h]
    · rw [dite_eq_right h]; exact (S.zeros h).symm

@[simp]
theorem equivSuperYoungTableau_apply {m n : ℕ} {μ : YoungDiagram}
    (T : SuperTableau (hookParity m n) μ) {i j : ℕ} (h : (i, j) ∈ μ) :
    equivSuperYoungTableau m n μ T i j = (T.get i j h).val := by
  change T.toSuperYoungTableau i j = (T.get i j h).val
  rw [toSuperYoungTableau_apply, T.eq_some_get h]

/-- If `μ` is not an `(m | n)`-hook partition, there are no `SuperTableau (hookParity m n) μ`. -/
theorem isEmpty_of_not_isHookPartition {m n : ℕ} {μ : YoungDiagram}
    (h : ¬ μ.IsHookPartition m n) : IsEmpty (SuperTableau (hookParity m n) μ) :=
  ⟨fun T ↦ (SuperYoungTableau.isEmpty_of_not_isHookPartition h).false
    (equivSuperYoungTableau m n μ T)⟩

/-- Equivalence between purely even super tableaux (`ε ≡ 0`) over `ℕ` and Mathlib's
`SemistandardYoungTableau μ`. -/
def equivSemistandardYoungTableau (μ : YoungDiagram) :
    SuperTableau (fun _ : ℕ ↦ (0 : ZMod 2)) μ ≃ SemistandardYoungTableau μ where
  toFun T :=
    { entry := fun i j ↦ (T i j).getD 0
      row_weak' := fun hj h₂ ↦ by
        have h₁ := μ.up_left_mem le_rfl hj.le h₂
        have hrel := (superRowRel_iff_le_of_eq_zero (ε := fun _ : ℕ ↦ (0 : ZMod 2)) rfl).mp
          (T.rowRel hj h₂)
        change (T _ _).getD 0 ≤ (T _ _).getD 0
        rw [← T.some_get h₁, ← T.some_get h₂]
        exact hrel
      col_strict' := fun hi h₂ ↦ by
        have h₁ := μ.up_left_mem hi.le le_rfl h₂
        have hrel := (superColRel_iff_lt_of_eq_zero (ε := fun _ : ℕ ↦ (0 : ZMod 2)) rfl).mp
          (T.colRel hi h₂)
        change (T _ _).getD 0 < (T _ _).getD 0
        rw [← T.some_get h₁, ← T.some_get h₂]
        exact hrel
      zeros' := fun h ↦ by simp [T.zeros h] }
  invFun S :=
    { entry := fun i j ↦ if (i, j) ∈ μ then some (S i j) else none
      isSome' := fun h ↦ by simp [h]
      zeros' := fun h ↦ by simp [h]
      row_rel' := fun hj h₂ hx hy ↦ by
        have h₁ := μ.up_left_mem le_rfl hj.le h₂
        rw [ite_eq_left h₁] at hx
        rw [ite_eq_left h₂] at hy
        cases hx
        cases hy
        exact (superRowRel_iff_le_of_eq_zero (ε := fun _ : ℕ ↦ (0 : ZMod 2)) rfl).mpr
          (S.row_weak hj h₂)
      col_rel' := fun hi h₂ hx hy ↦ by
        have h₁ := μ.up_left_mem hi.le le_rfl h₂
        rw [ite_eq_left h₁] at hx
        rw [ite_eq_left h₂] at hy
        cases hx
        cases hy
        exact (superColRel_iff_lt_of_eq_zero (ε := fun _ : ℕ ↦ (0 : ZMod 2)) rfl).mpr
          (S.col_strict hi h₂) }
  left_inv T := ext fun i j ↦ by
    change (if (i, j) ∈ μ then some ((T i j).getD 0) else none) = T i j
    by_cases h : (i, j) ∈ μ
    · rw [ite_eq_left h, ← T.some_get h, Option.getD_some]
    · rw [ite_eq_right h, T.zeros h]
  right_inv S := SemistandardYoungTableau.ext fun i j ↦ by
    change (if (i, j) ∈ μ then some (S i j) else none).getD 0 = S i j
    by_cases h : (i, j) ∈ μ
    · rw [ite_eq_left h, Option.getD_some]
    · rw [ite_eq_right h, Option.getD_none]; exact (S.zeros h).symm

/-- Embed a `StandardYoungTableau μ` into `SuperTableau ε μ` for any parity
`ε : Fin μ.card → ZMod 2`. -/
def ofStandardYoungTableau (ε : Fin μ.card → ZMod 2) (T : StandardYoungTableau μ) :
    SuperTableau ε μ where
  entry i j := if h : (i, j) ∈ μ then some (T ⟨(i, j), h⟩) else none
  isSome' h := by simp [h]
  zeros' h := by simp [h]
  row_rel' hj h₂ hx hy := by
    have h₁ := μ.up_left_mem le_rfl hj.le h₂
    rw [dite_eq_left h₁] at hx
    rw [dite_eq_left h₂] at hy
    cases hx
    cases hy
    exact superRowRel_of_lt (T.row_strict hj h₂)
  col_rel' hi h₂ hx hy := by
    have h₁ := μ.up_left_mem hi.le le_rfl h₂
    rw [dite_eq_left h₁] at hx
    rw [dite_eq_left h₂] at hy
    cases hx
    cases hy
    exact superColRel_of_lt (T.col_strict hi h₂)

theorem ofStandardYoungTableau_injective (ε : Fin μ.card → ZMod 2) :
    Function.Injective (ofStandardYoungTableau (μ := μ) ε) := by
  intro T U h
  apply StandardYoungTableau.ext
  intro ⟨⟨i, j⟩, hij⟩
  have hij' : (i, j) ∈ μ := hij
  have heq : (if h : (i, j) ∈ μ then some (T ⟨(i, j), h⟩) else none) =
      if h : (i, j) ∈ μ then some (U ⟨(i, j), h⟩) else none :=
    congrArg (fun S : SuperTableau ε μ ↦ S i j) h
  rw [dite_eq_left hij', dite_eq_left hij', Option.some.injEq] at heq
  exact heq

/-- Nontriviality witness for `SuperTableau` on the single-box diagram at grading `(1 | 1)`. -/
theorem exists_nontrivial :
    ∃ (m n : ℕ) (μ : YoungDiagram), Nontrivial (SuperTableau (hookParity m n) μ) := by
  obtain ⟨μ, hnt⟩ := SuperYoungTableau.exists_nontrivial
  obtain ⟨T₁, T₂, hne⟩ := hnt
  let S := equivSuperYoungTableau 1 1 μ
  exact ⟨1, 1, μ, ⟨S.symm T₁, S.symm T₂, S.symm.injective.ne hne⟩⟩

end Core

end SuperTableau

end SuperPlactic
