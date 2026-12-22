/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.Young.SuperPlactic.Tableau
public import TauCeti.Combinatorics.Young.RowInsertion
public import TauCeti.Combinatorics.Young.Schensted.Basic

/-!
# Super Row Insertion, Reverse Insertion, and the Row-Bumping Lemma

This module formalizes super Schensted single-row bumping, tableau row insertion, reverse row
insertion, the two-sided corner bijection, and the super Row-Bumping Lemma over any signed
totally ordered alphabet $(\alpha, \varepsilon)$:

1. **Single-row forward and reverse bumping (`superRowBump`, `superRevRowBump`)**: forward bumping
   replaces the leftmost entry `y` satisfying `superColRel ε x y` (equivalently
   `¬ superRowRel ε y x`), reducing to `TauCeti.rowBump` at $\varepsilon \equiv 0$. Reverse
   bumping dualizes via `dualParity ε` on `OrderDual α` and inverts forward bumping on
   `List.IsSuperRow ε`.
2. **Tableau row insertion and reverse insertion (`superRowInsert`, `superRowInsertIndex`,
   `superRevRowInsert`)**: iterated row bumping preserves `List.IsSuperTableauRows ε`
   (`isSuperTableauRows_superRowInsert`), adds a single outer corner box at
   `superRowInsertIndex ε x rows`, establishes the two-sided corner bijection
   `superRowInsertEquiv`, and reduces to `TauCeti.rowInsert`, `TauCeti.rowInsertIndex`, and
   `TauCeti.reverseRowInsert` when $\varepsilon \equiv 0$.
3. **Super Row-Bumping Lemma (`superRowInsertIndex_le_iff`, `superRowInsert_column_lt_iff`)**:
   compares the bumping paths and new corners of two successive insertions `x` then `y` according
   to `superRowRel ε x y` versus `superColRel ε y x`.

## Main declarations

- `SuperPlactic.superRowBump`, `SuperPlactic.superRevRowBump`: single-row forward and reverse
  bumping.
- `SuperPlactic.superRowInsert`, `SuperPlactic.superRowInsertIndex`,
  `SuperPlactic.superRevRowInsert`, `SuperPlactic.superRowInsertEquiv`: super tableau row
  insertion, reverse insertion, and corner bijection.
- `SuperPlactic.isSuperTableauRows_superRowInsert`: row insertion preserves
  `List.IsSuperTableauRows ε`.
- `SuperPlactic.superRowInsertIndex_le_iff`, `SuperPlactic.superRowInsert_column_lt_iff`: super
  Row-Bumping Lemma.

## References

* Nohra Hage, *A super Robinson-Schensted-Knuth correspondence with symmetry and the super
  Littlewood-Richardson rule*, arXiv:2206.15451 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SuperPlactic

open TauCeti List

section SuperRowBumping

variable {α : Type*} [LinearOrder α]

/-! ### Single-row forward and reverse bumping -/

/-- Forward super row bump of `x` into `row`: replaces the leftmost entry `y` satisfying
`superColRel ε x y` (equivalently `¬ superRowRel ε y x`) by `x` and emits `some y`; appends `x`
and emits `none` if every entry of `row` satisfies `superRowRel ε z x`. -/
def superRowBump (ε : α → ZMod 2) (x : α) : List α → List α × Option α
  | [] => ([x], none)
  | y :: row =>
    if superColRel ε x y then (x :: row, some y)
    else
      let res := superRowBump ε x row
      (y :: res.1, res.2)

@[simp]
theorem superRowBump_nil (ε : α → ZMod 2) (x : α) : superRowBump ε x [] = ([x], none) :=
  rfl

theorem superRowBump_cons (ε : α → ZMod 2) (x y : α) (row : List α) :
    superRowBump ε x (y :: row) =
      if superColRel ε x y then (x :: row, some y)
      else (y :: (superRowBump ε x row).1, (superRowBump ε x row).2) :=
  rfl

@[simp]
theorem superRowBump_cons_of_rowRel {ε : α → ZMod 2} {x y : α} (row : List α)
    (h : superRowRel ε y x) :
    superRowBump ε x (y :: row) =
      (y :: (superRowBump ε x row).1, (superRowBump ε x row).2) := by
  have hc : ¬ superColRel ε x y := (not_superColRel_iff ε y x).mpr h
  rw [superRowBump_cons, ite_eq_right hc]

@[simp]
theorem superRowBump_cons_of_colRel {ε : α → ZMod 2} {x y : α} (row : List α)
    (h : superColRel ε x y) :
    superRowBump ε x (y :: row) = (x :: row, some y) := by
  rw [superRowBump_cons, ite_eq_left h]

theorem superRowBump_append (ε : α → ZMod 2) (x : α) (before row : List α)
    (h : ∀ z ∈ before, superRowRel ε z x) :
    superRowBump ε x (before ++ row) =
      (before ++ (superRowBump ε x row).1, (superRowBump ε x row).2) := by
  induction before with
  | nil => simp
  | cons z before ih =>
    simp only [cons_append]
    rw [superRowBump_cons_of_rowRel _ (h z mem_cons_self),
      ih (fun w hw ↦ h w (mem_cons_of_mem _ hw))]

theorem superRowBump_append_of_snd_eq_some {ε : α → ZMod 2} {x y : α} {row : List α}
    (h : (superRowBump ε x row).2 = some y) (t : List α) :
    superRowBump ε x (row ++ t) = ((superRowBump ε x row).1 ++ t, some y) := by
  induction row with
  | nil => simp at h
  | cons z row ih =>
    by_cases hxz : superColRel ε x z
    · rw [superRowBump_cons_of_colRel row hxz] at h
      simp only [Option.some.injEq] at h
      subst h
      simp [hxz]
    · have hz : superRowRel ε z x := (not_superColRel_iff ε z x).mp hxz
      rw [superRowBump_cons_of_rowRel row hz] at h
      simp only [cons_append, superRowBump_cons_of_rowRel _ hz, ih h]

@[simp]
theorem superRowBump_snd_eq_none_iff (ε : α → ZMod 2) (x : α) (row : List α) :
    (superRowBump ε x row).2 = none ↔ ∀ z ∈ row, superRowRel ε z x := by
  induction row with
  | nil => simp
  | cons y row ih =>
    by_cases h : superColRel ε x y
    · have hn : ¬ superRowRel ε y x := by
        intro hy
        exact (not_superColRel_iff ε y x).mpr hy h
      simp [superRowBump_cons_of_colRel row h, hn]
    · have hy : superRowRel ε y x := (not_superColRel_iff ε y x).mp h
      simp [superRowBump_cons_of_rowRel row hy, ih, hy]

theorem superRowBump_of_forall_rowRel (ε : α → ZMod 2) (x : α) (row : List α)
    (h : ∀ z ∈ row, superRowRel ε z x) :
    superRowBump ε x row = (row ++ [x], none) := by
  simpa using superRowBump_append ε x row [] h

theorem superRowBump_eq_some_iff (ε : α → ZMod 2) (x y : α) (row result : List α) :
    superRowBump ε x row = (result, some y) ↔
      ∃ before after, row = before ++ y :: after ∧ result = before ++ x :: after ∧
        (∀ z ∈ before, superRowRel ε z x) ∧ superColRel ε x y := by
  constructor
  · induction row generalizing result with
    | nil => simp
    | cons z row ih =>
      intro h
      by_cases hxz : superColRel ε x z
      · rw [superRowBump_cons_of_colRel row hxz, Prod.mk.injEq, Option.some.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨[], row, rfl, rfl, by simp, hxz⟩
      · have hz : superRowRel ε z x := (not_superColRel_iff ε z x).mp hxz
        rw [superRowBump_cons_of_rowRel row hz, Prod.mk.injEq] at h
        obtain ⟨before, after, hp, hr, hrel, hxy⟩ := ih _ (Prod.ext rfl h.2)
        exact ⟨z :: before, after, by simp [hp], by simp [← h.1, hr],
          forall_mem_cons.mpr ⟨hz, hrel⟩, hxy⟩
  · rintro ⟨before, after, rfl, rfl, hrel, hxy⟩
    rw [superRowBump_append ε x before _ hrel, superRowBump_cons_of_colRel after hxy]

theorem mem_of_superRowBump_snd_eq_some {ε : α → ZMod 2} {x y : α} {row : List α}
    (h : (superRowBump ε x row).2 = some y) : y ∈ row := by
  obtain ⟨before, after, rfl, _, _, _⟩ :=
    (superRowBump_eq_some_iff ε x y row (superRowBump ε x row).1).mp (Prod.ext rfl h)
  simp

theorem colRel_of_superRowBump_snd_eq_some {ε : α → ZMod 2} {x y : α} {row : List α}
    (h : (superRowBump ε x row).2 = some y) : superColRel ε x y := by
  obtain ⟨_, _, _, _, _, hxy⟩ :=
    (superRowBump_eq_some_iff ε x y row (superRowBump ε x row).1).mp (Prod.ext rfl h)
  exact hxy

theorem exists_set_of_superRowBump_snd_eq_some {ε : α → ZMod 2} {x y : α} {row : List α}
    (h : (superRowBump ε x row).2 = some y) :
    ∃ j, ∃ _ : j < row.length, (superRowBump ε x row).1 = row.set j x ∧ row[j] = y ∧
      (∀ (i : ℕ) (hi : i < j), superRowRel ε row[i] x) ∧ superColRel ε x y := by
  obtain ⟨before, after, hrow, hres, hrel, hxy⟩ :=
    (superRowBump_eq_some_iff ε x y row (superRowBump ε x row).1).mp (Prod.ext rfl h)
  rw [hres]
  subst hrow
  refine ⟨before.length, by simp, by simp, by simp, fun i hi ↦ ?_, hxy⟩
  rw [getElem_append_left hi]
  exact hrel _ (getElem_mem _)

theorem superRowBump_perm (ε : α → ZMod 2) (x : α) (row : List α) :
    ((superRowBump ε x row).1 ++ (superRowBump ε x row).2.toList).Perm (x :: row) := by
  induction row with
  | nil => simp
  | cons y row ih =>
    by_cases h : superColRel ε x y
    · rw [superRowBump_cons_of_colRel row h]
      simp
    · rw [superRowBump_cons_of_rowRel row ((not_superColRel_iff ε y x).mp h)]
      exact (ih.cons y).trans (Perm.swap x y row)

theorem length_superRowBump (ε : α → ZMod 2) (x : α) (row : List α) :
    (superRowBump ε x row).1.length + (superRowBump ε x row).2.toList.length =
      row.length + 1 := by
  simpa using (superRowBump_perm ε x row).length_eq

theorem isSuperRow_superRowBump (ε : α → ZMod 2) (x : α) {row : List α}
    (hrow : row.IsSuperRow ε) : (superRowBump ε x row).1.IsSuperRow ε := by
  rw [isSuperRow_def] at hrow ⊢
  cases hs : (superRowBump ε x row).2 with
  | none =>
    have hrel := (superRowBump_snd_eq_none_iff ε x row).mp hs
    rw [superRowBump_of_forall_rowRel ε x row hrel, pairwise_append]
    exact ⟨hrow, pairwise_singleton _ _, fun z hz _ hmem ↦ (mem_singleton.mp hmem) ▸ hrel z hz⟩
  | some y =>
    obtain ⟨before, after, rfl, hout, hrel, hxy⟩ :=
      (superRowBump_eq_some_iff ε x y _ (superRowBump ε x _).1).mp (Prod.ext rfl hs)
    rw [hout]
    rw [pairwise_append, pairwise_cons] at hrow
    refine pairwise_append.mpr ⟨hrow.1, pairwise_cons.mpr ⟨fun z hz ↦ ?_, hrow.2.1.2⟩,
      fun z hz w hw ↦ ?_⟩
    · exact superRowRel_of_lt (lt_of_superColRel_of_superRowRel hxy (hrow.2.1.1 z hz))
    · rcases mem_cons.mp hw with rfl | hw
      · exact hrel z hz
      · exact (hrel z hz).trans (superRowRel_of_lt (lt_of_superColRel_of_superRowRel hxy
          (hrow.2.1.1 w hw)))

theorem superRowBump_bumped_rowRel_of_rowRel {ε : α → ZMod 2} {x x' y y' : α} {row : List α}
    (hrow : row.IsSuperRow ε) (hxx' : superRowRel ε x x')
    (hfirst : (superRowBump ε x row).2 = some y)
    (hsecond : (superRowBump ε x' (superRowBump ε x row).1).2 = some y') :
    superRowRel ε y y' := by
  obtain ⟨before, after, rfl, hout, hrel, _⟩ :=
    (superRowBump_eq_some_iff ε x y _ (superRowBump ε x _).1).mp (Prod.ext rfl hfirst)
  rw [isSuperRow_def, pairwise_append, pairwise_cons] at hrow
  rw [hout, ← singleton_append, ← append_assoc,
    superRowBump_append ε x' _ _ (forall_mem_append.mpr
      ⟨fun z hz ↦ (hrel z hz).trans hxx', by simpa using hxx'⟩)] at hsecond
  exact hrow.2.1.1 y' (mem_of_superRowBump_snd_eq_some hsecond)

theorem exists_superRowBump_snd_eq_some_colRel_of_colRel {ε : α → ZMod 2} {x x' : α}
    (hxx' : superColRel ε x' x) (row : List α) :
    ∃ b, (superRowBump ε x' (superRowBump ε x row).1).2 = some b ∧
      ∀ a, (superRowBump ε x row).2 = some a → superColRel ε b a := by
  induction row with
  | nil => exact ⟨x, by simp [hxx'], fun a ha ↦ by simp at ha⟩
  | cons z row ih =>
    by_cases hxz : superColRel ε x z
    · simp only [superRowBump_cons_of_colRel row hxz, superRowBump_cons_of_colRel row hxx',
        Option.some.injEq]
      exact ⟨x, rfl, fun a ha ↦ ha ▸ hxz⟩
    · have hzx : superRowRel ε z x := (not_superColRel_iff ε z x).mp hxz
      rw [superRowBump_cons_of_rowRel row hzx]
      by_cases hx'z : superColRel ε x' z
      · refine ⟨z, by simp [hx'z], fun a ha ↦ ?_⟩
        exact superColRel_of_lt (lt_of_superRowRel_of_superColRel hzx
          (colRel_of_superRowBump_snd_eq_some ha))
      · have hzx' : superRowRel ε z x' := (not_superColRel_iff ε z x').mp hx'z
        simpa [superRowBump_cons_of_rowRel _ hzx'] using ih

/-- Reverse super row bump of `y` into `row`: dualizes `superRowBump` via `dualParity ε` on
`OrderDual α`, replacing the rightmost entry `x` satisfying `superColRel ε x y` by `y` and
returning `some x`; prepends `y` and returns `none` if every entry satisfies `superRowRel ε y z`. -/
def superRevRowBump (ε : α → ZMod 2) (y : α) (row : List α) : List α × Option α :=
  let res := superRowBump (dualParity ε) (OrderDual.toDual y) (row.reverse.map OrderDual.toDual)
  ((res.1.map OrderDual.ofDual).reverse, res.2.map OrderDual.ofDual)

@[simp]
theorem superRevRowBump_nil (ε : α → ZMod 2) (y : α) : superRevRowBump ε y [] = ([y], none) := by
  simp [superRevRowBump]

theorem superRevRowBump_append (ε : α → ZMod 2) (y : α) (row after : List α)
    (h : ∀ z ∈ after, superRowRel ε y z) :
    superRevRowBump ε y (row ++ after) =
      ((superRevRowBump ε y row).1 ++ after, (superRevRowBump ε y row).2) := by
  have hd : ∀ z ∈ after.reverse.map OrderDual.toDual,
      superRowRel (dualParity ε) z (OrderDual.toDual y) := by
    intro z hz
    obtain ⟨w, hw, rfl⟩ := mem_map.mp hz
    exact (superRowRel_dualParity_iff ε w y).mpr (h w (mem_reverse.mp hw))
  dsimp only [superRevRowBump]
  simp only [reverse_append, map_append]
  rw [superRowBump_append _ _ _ _ hd]
  simp [map_reverse, reverse_append]

@[simp]
theorem superRevRowBump_snd_eq_none_iff (ε : α → ZMod 2) (y : α) (row : List α) :
    (superRevRowBump ε y row).2 = none ↔ ∀ z ∈ row, superRowRel ε y z := by
  simp only [superRevRowBump, Option.map_eq_none_iff, superRowBump_snd_eq_none_iff,
    mem_map, mem_reverse, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
    superRowRel_dualParity_iff]

theorem superRevRowBump_of_forall_rowRel (ε : α → ZMod 2) (y : α) (row : List α)
    (h : ∀ z ∈ row, superRowRel ε y z) :
    superRevRowBump ε y row = (y :: row, none) := by
  have hd : ∀ z ∈ row.reverse.map OrderDual.toDual,
      superRowRel (dualParity ε) z (OrderDual.toDual y) := by
    intro z hz
    obtain ⟨w, hw, rfl⟩ := mem_map.mp hz
    exact (superRowRel_dualParity_iff ε w y).mpr (h w (mem_reverse.mp hw))
  dsimp only [superRevRowBump]
  rw [superRowBump_of_forall_rowRel _ _ _ hd]
  simp [map_reverse]

theorem superRevRowBump_eq_some_iff (ε : α → ZMod 2) (x y : α) (row result : List α) :
    superRevRowBump ε y row = (result, some x) ↔
      ∃ before after, row = before ++ x :: after ∧ result = before ++ y :: after ∧
        (∀ z ∈ after, superRowRel ε y z) ∧ superColRel ε x y := by
  constructor
  · intro h
    have hs : (superRowBump (dualParity ε) (OrderDual.toDual y)
        (row.reverse.map OrderDual.toDual)).2 = some (OrderDual.toDual x) := by
      simpa [superRevRowBump] using congrArg Prod.snd h
    obtain ⟨after, before, hr, hout, hrel, hxy⟩ :=
      (superRowBump_eq_some_iff (dualParity ε) (OrderDual.toDual y)
        (OrderDual.toDual x) _ _).mp (Prod.ext rfl hs)
    refine ⟨before.reverse.map OrderDual.ofDual, after.reverse.map OrderDual.ofDual, ?_, ?_, ?_,
      (superColRel_dualParity_iff ε y x).mp hxy⟩
    · simpa [map_reverse, reverse_append, reverse_cons, append_assoc]
        using congrArg (fun l : List αᵒᵈ ↦ (l.map OrderDual.ofDual).reverse) hr
    · have hf := congrArg Prod.fst h
      dsimp only [superRevRowBump] at hf
      have he := congrArg (fun l : List αᵒᵈ ↦ (l.map OrderDual.ofDual).reverse) hout
      simpa [map_reverse, reverse_append, reverse_cons, append_assoc] using hf.symm.trans he
    · intro z hz
      obtain ⟨w, hw, rfl⟩ := mem_map.mp hz
      exact (superRowRel_dualParity_iff ε _ _).mp (hrel w (mem_reverse.mp hw))
  · rintro ⟨before, after, rfl, rfl, hrel, hxy⟩
    have hd : ∀ z ∈ after.reverse.map OrderDual.toDual,
        superRowRel (dualParity ε) z (OrderDual.toDual y) := by
      intro z hz
      obtain ⟨w, hw, rfl⟩ := mem_map.mp hz
      exact (superRowRel_dualParity_iff ε w y).mpr (hrel w (mem_reverse.mp hw))
    simp only [superRevRowBump, reverse_append, reverse_cons, map_append, map_cons,
      singleton_append, append_assoc]
    rw [superRowBump_append _ _ _ _ hd,
      superRowBump_cons_of_colRel (ε := dualParity ε) (x := OrderDual.toDual y)
        (y := OrderDual.toDual x) _ ((superColRel_dualParity_iff ε y x).mpr hxy)]
    simp [map_reverse, reverse_append, reverse_cons, append_assoc]

theorem exists_set_of_superRevRowBump_snd_eq_some {ε : α → ZMod 2} {x y : α} {row : List α}
    (h : (superRevRowBump ε y row).2 = some x) :
    ∃ d, ∃ _ : d < row.length, (superRevRowBump ε y row).1 = row.set d y ∧ row[d] = x ∧
      (∀ (i : ℕ) (hi : i < row.length), d < i → superRowRel ε y row[i]) ∧
        superColRel ε x y := by
  obtain ⟨before, after, hrow, hres, hrel, hxy⟩ :=
    (superRevRowBump_eq_some_iff ε x y row (superRevRowBump ε y row).1).mp (Prod.ext rfl h)
  rw [hres]
  subst hrow
  refine ⟨before.length, by simp, by simp, by simp, fun i hi hdi ↦ ?_, hxy⟩
  rw [getElem_append_right hdi.le]
  simp only [getElem_cons, show i - before.length ≠ 0 by omega, ↓reduceDIte]
  exact hrel _ (getElem_mem _)

theorem superRevRowBump_perm (ε : α → ZMod 2) (y : α) (row : List α) :
    ((superRevRowBump ε y row).1 ++ (superRevRowBump ε y row).2.toList).Perm (y :: row) := by
  dsimp only [superRevRowBump]
  refine ((reverse_perm _).append_right _).trans
    (Perm.trans ?_ ((reverse_perm row).cons y))
  simpa [Option.toList_map] using (superRowBump_perm (dualParity ε) (OrderDual.toDual y)
    (row.reverse.map OrderDual.toDual)).map OrderDual.ofDual

theorem length_superRevRowBump (ε : α → ZMod 2) (y : α) (row : List α) :
    (superRevRowBump ε y row).1.length + (superRevRowBump ε y row).2.toList.length =
      row.length + 1 := by
  simpa using (superRevRowBump_perm ε y row).length_eq

theorem isSuperRow_superRevRowBump (ε : α → ZMod 2) (y : α) {row : List α}
    (hrow : row.IsSuperRow ε) : (superRevRowBump ε y row).1.IsSuperRow ε := by
  have hd : (row.reverse.map OrderDual.toDual).IsSuperRow (dualParity ε) := by
    rw [isSuperRow_def, pairwise_map, pairwise_reverse]
    exact hrow.imp fun {a b} hab ↦ (superRowRel_dualParity_iff ε b a).mpr hab
  have hs := isSuperRow_superRowBump (dualParity ε) (OrderDual.toDual y) hd
  rw [isSuperRow_def] at hs
  dsimp only [superRevRowBump]
  rw [isSuperRow_def, pairwise_reverse, pairwise_map]
  exact hs.imp fun {a b} hab ↦ (superRowRel_dualParity_iff ε _ _).mp hab

theorem superRevRowBump_superRowBump_of_isSuperRow (ε : α → ZMod 2) (x y : α) {row : List α}
    (hrow : row.IsSuperRow ε) (hbump : (superRowBump ε x row).2 = some y) :
    superRevRowBump ε y (superRowBump ε x row).1 = (row, some x) := by
  obtain ⟨before, after, rfl, hout, -, hxy⟩ :=
    (superRowBump_eq_some_iff ε x y _ (superRowBump ε x _).1).mp (Prod.ext rfl hbump)
  rw [isSuperRow_def, pairwise_append, pairwise_cons] at hrow
  exact (superRevRowBump_eq_some_iff ε x y _ _).mpr ⟨before, after, hout, rfl, hrow.2.1.1, hxy⟩

theorem superRowBump_superRevRowBump_of_isSuperRow (ε : α → ZMod 2) (x y : α) {row : List α}
    (hrow : row.IsSuperRow ε) (hbump : (superRevRowBump ε y row).2 = some x) :
    superRowBump ε x (superRevRowBump ε y row).1 = (row, some y) := by
  obtain ⟨before, after, rfl, hout, -, hxy⟩ :=
    (superRevRowBump_eq_some_iff ε x y _ (superRevRowBump ε y _).1).mp (Prod.ext rfl hbump)
  rw [isSuperRow_def, pairwise_append] at hrow
  exact (superRowBump_eq_some_iff ε x y _ _).mpr
    ⟨before, after, hout, rfl, fun z hz ↦ hrow.2.2 z hz x (by simp), hxy⟩

/-- On an all-even alphabet (`ε ≡ 0`), `superRowBump` reduces to `TauCeti.rowBump`. -/
@[simp]
theorem superRowBump_zero (x : α) (row : List α) :
    superRowBump (fun _ ↦ (0 : ZMod 2)) x row = rowBump x row := by
  induction row with
  | nil => simp [rowBump_nil]
  | cons y row ih =>
    rw [superRowBump_cons, rowBump_cons]
    have hlt : superColRel (fun _ : α ↦ (0 : ZMod 2)) x y ↔ x < y :=
      superColRel_iff_lt_of_eq_zero (ε := fun _ : α ↦ (0 : ZMod 2)) rfl
    by_cases hxy : x < y
    · have hc : superColRel (fun _ : α ↦ (0 : ZMod 2)) x y := hlt.mpr hxy
      simp [hc, hxy]
    · have hc : ¬ superColRel (fun _ : α ↦ (0 : ZMod 2)) x y := fun h ↦ hxy (hlt.mp h)
      simp [hc, hxy, ih]

/-- On an all-even alphabet (`ε ≡ 0`), `superRevRowBump` reduces to `TauCeti.reverseRowBump`. -/
@[simp]
theorem superRevRowBump_zero (y : α) (row : List α) :
    superRevRowBump (fun _ ↦ (0 : ZMod 2)) y row = reverseRowBump y row := by
  cases hr : (reverseRowBump y row).2 with
  | none =>
    have hle := (reverseRowBump_snd_eq_none_iff y row).mp hr
    have hrel : ∀ z ∈ row, superRowRel (fun _ : α ↦ (0 : ZMod 2)) y z := fun z hz ↦
      (superRowRel_iff_le_of_eq_zero (ε := fun _ : α ↦ (0 : ZMod 2)) rfl).mpr (hle z hz)
    rw [reverseRowBump_of_forall_le y row hle, superRevRowBump_of_forall_rowRel _ y row hrel]
  | some x =>
    have hpair : reverseRowBump y row = ((reverseRowBump y row).1, some x) := Prod.ext rfl hr
    obtain ⟨before, after, hrow, hres, hle, hxy⟩ :=
      (reverseRowBump_eq_some_iff x y row (reverseRowBump y row).1).mp hpair
    have hsup : superRevRowBump (fun _ ↦ (0 : ZMod 2)) y row =
        ((reverseRowBump y row).1, some x) :=
      (superRevRowBump_eq_some_iff _ x y row _).mpr ⟨before, after, hrow, hres, fun z hz ↦
        (superRowRel_iff_le_of_eq_zero (ε := fun _ : α ↦ (0 : ZMod 2)) rfl).mpr (hle z hz),
        (superColRel_iff_lt_of_eq_zero (ε := fun _ : α ↦ (0 : ZMod 2)) rfl).mpr hxy⟩
    exact hsup.trans hpair.symm

end SuperRowBumping

section SuperRowInsert

variable {α : Type*} [LinearOrder α]

/-! ### Super row insertion and reverse insertion on row lists -/

/-- Super Schensted row insertion `T ← x` into a list of super tableau rows `rows`. -/
def superRowInsert (ε : α → ZMod 2) (x : α) : List (List α) → List (List α)
  | [] => [[x]]
  | row :: rows =>
    (superRowBump ε x row).1 :: (superRowBump ε x row).2.elim rows (superRowInsert ε · rows)

/-- The row index of the new box added by `superRowInsert ε x rows`. -/
def superRowInsertIndex (ε : α → ZMod 2) (x : α) : List (List α) → ℕ
  | [] => 0
  | row :: rows => (superRowBump ε x row).2.elim 0 (superRowInsertIndex ε · rows + 1)

@[simp]
theorem superRowInsert_nil (ε : α → ZMod 2) (x : α) : superRowInsert ε x [] = [[x]] :=
  rfl

@[simp]
theorem superRowInsertIndex_nil (ε : α → ZMod 2) (x : α) : superRowInsertIndex ε x [] = 0 :=
  rfl

theorem superRowInsert_cons_of_eq_none (ε : α → ZMod 2) {x : α} {row : List α}
    (rows : List (List α)) (h : (superRowBump ε x row).2 = none) :
    superRowInsert ε x (row :: rows) = (superRowBump ε x row).1 :: rows := by
  simp [superRowInsert, h]

theorem superRowInsert_cons_of_eq_some (ε : α → ZMod 2) {x y : α} {row : List α}
    (rows : List (List α)) (h : (superRowBump ε x row).2 = some y) :
    superRowInsert ε x (row :: rows) =
      (superRowBump ε x row).1 :: superRowInsert ε y rows := by
  simp [superRowInsert, h]

theorem superRowInsertIndex_cons_of_eq_none (ε : α → ZMod 2) {x : α} {row : List α}
    (rows : List (List α)) (h : (superRowBump ε x row).2 = none) :
    superRowInsertIndex ε x (row :: rows) = 0 := by
  simp [superRowInsertIndex, h]

theorem superRowInsertIndex_cons_of_eq_some (ε : α → ZMod 2) {x y : α} {row : List α}
    (rows : List (List α)) (h : (superRowBump ε x row).2 = some y) :
    superRowInsertIndex ε x (row :: rows) = superRowInsertIndex ε y rows + 1 := by
  simp [superRowInsertIndex, h]

theorem headD_superRowInsert (ε : α → ZMod 2) (x : α) (rows : List (List α)) :
    (superRowInsert ε x rows).headD [] = (superRowBump ε x (rows.headD [])).1 := by
  cases rows with
  | nil => simp
  | cons row rows => cases h : (superRowBump ε x row).2 <;> simp [superRowInsert, h]

theorem flatten_superRowInsert_perm (ε : α → ZMod 2) (x : α) (rows : List (List α)) :
    (superRowInsert ε x rows).flatten.Perm (x :: rows.flatten) := by
  induction rows generalizing x with
  | nil => simp
  | cons row rows ih =>
    have hp := superRowBump_perm ε x row
    cases h : (superRowBump ε x row).2 with
    | none =>
      rw [superRowInsert_cons_of_eq_none ε rows h, flatten_cons, flatten_cons, ← cons_append]
      exact Perm.append_right _ (by simpa [h] using hp)
    | some y =>
      rw [superRowInsert_cons_of_eq_some ε rows h, flatten_cons, flatten_cons, ← cons_append]
      refine ((ih y).append_left _).trans ?_
      rw [h] at hp
      simpa using hp.append_right rows.flatten

theorem superRowInsertIndex_le_length (ε : α → ZMod 2) (x : α) (rows : List (List α)) :
    superRowInsertIndex ε x rows ≤ rows.length := by
  induction rows generalizing x with
  | nil => simp
  | cons row rows ih =>
    cases h : (superRowBump ε x row).2 with
    | none => simp [superRowInsertIndex_cons_of_eq_none ε rows h]
    | some y => simpa [superRowInsertIndex_cons_of_eq_some ε rows h] using ih y

theorem length_getD_superRowInsert (ε : α → ZMod 2) (x : α) (rows : List (List α)) (i : ℕ) :
    ((superRowInsert ε x rows).getD i []).length =
      (rows.getD i []).length + if i = superRowInsertIndex ε x rows then 1 else 0 := by
  induction rows generalizing x i with
  | nil => cases i <;> simp
  | cons row rows ih =>
    have hl := length_superRowBump ε x row
    cases h : (superRowBump ε x row).2 with
    | none =>
      rw [h] at hl
      rw [superRowInsert_cons_of_eq_none ε rows h, superRowInsertIndex_cons_of_eq_none ε rows h]
      cases i <;> simp_all
    | some y =>
      rw [h] at hl
      rw [superRowInsert_cons_of_eq_some ε rows h, superRowInsertIndex_cons_of_eq_some ε rows h]
      cases i with
      | zero => simp_all
      | succ i => simpa using ih y i

theorem length_superRowInsert (ε : α → ZMod 2) (x : α) (rows : List (List α)) :
    (superRowInsert ε x rows).length = max rows.length (superRowInsertIndex ε x rows + 1) := by
  induction rows generalizing x with
  | nil => simp
  | cons row rows ih =>
    cases h : (superRowBump ε x row).2 with
    | none =>
      simp [superRowInsert_cons_of_eq_none ε rows h, superRowInsertIndex_cons_of_eq_none ε rows h]
    | some y =>
      simp only [superRowInsert_cons_of_eq_some ε rows h,
        superRowInsertIndex_cons_of_eq_some ε rows h, length_cons, ih y]
      omega

private theorem isSuperRowAbove_superRowBump {ε : α → ZMod 2} {x y : α} {upper lower : List α}
    (h : IsSuperRowAbove ε upper lower) (hbump : (superRowBump ε x upper).2 = some y) :
    IsSuperRowAbove ε (superRowBump ε x upper).1 (superRowBump ε y lower).1 := by
  obtain ⟨j, hj, hU', hUj, hpre, hxy⟩ := exists_set_of_superRowBump_snd_eq_some hbump
  rw [hU']
  cases hlow : (superRowBump ε y lower).2 with
  | none =>
    have hrel := (superRowBump_snd_eq_none_iff ε y lower).mp hlow
    rw [superRowBump_of_forall_rowRel ε y lower hrel]
    have hlen : lower.length ≤ j := by
      by_contra hcon
      have := h.getElem_colRel j hj (by omega)
      have hbad := hrel lower[j] (getElem_mem (by omega))
      exact (not_superColRel_iff ε lower[j] y).mpr hbad (hUj ▸ this)
    refine ⟨by simp; omega, fun c hu hl ↦ ?_⟩
    simp only [length_append, length_cons, length_nil] at hl
    rw [getElem_set]
    by_cases hc : c < lower.length
    · rw [getElem_append_left hc, ite_eq_right (by omega)]
      exact h.getElem_colRel c (by simpa using hu) hc
    · have hc' : c = lower.length := by omega
      subst hc'
      rw [getElem_append_right (by omega)]
      simp only [Nat.sub_self, getElem_cons_zero]
      split_ifs with hjc
      · exact hxy
      · exact superColRel_of_lt (lt_of_superRowRel_of_superColRel (hpre _ (by omega)) hxy)
  | some w =>
    obtain ⟨j', hj', hL', _, hpre', _⟩ := exists_set_of_superRowBump_snd_eq_some hlow
    rw [hL']
    have hjj : j' ≤ j := by
      by_contra hcon
      have := h.getElem_colRel j hj (by omega)
      have hbad := hpre' j (by omega)
      exact (not_superColRel_iff ε lower[j] y).mpr hbad (hUj ▸ this)
    refine ⟨by simpa using h.length_le, fun c hu hl ↦ ?_⟩
    simp only [length_set] at hu hl
    rw [getElem_set, getElem_set]
    split_ifs with h1 h2 h2
    · exact hxy
    · subst h1
      exact hxy.trans (hUj ▸ h.getElem_colRel _ hj hl)
    · exact superColRel_of_lt (lt_of_superRowRel_of_superColRel (hpre c (by omega)) hxy)
    · exact h.getElem_colRel c hu hl

/-- **Row insertion preserves super tableaux.** -/
theorem isSuperTableauRows_superRowInsert (ε : α → ZMod 2) {rows : List (List α)}
    (h : rows.IsSuperTableauRows ε) (x : α) :
    (superRowInsert ε x rows).IsSuperTableauRows ε := by
  induction rows generalizing x with
  | nil => simp [isSuperTableauRows_cons]
  | cons row rows ih =>
    obtain ⟨hne, hs, habove, hrows⟩ := isSuperTableauRows_cons.mp h
    have hs' := isSuperRow_superRowBump ε x hs
    have hne' : (superRowBump ε x row).1 ≠ [] := by
      have := length_superRowBump ε x row
      intro h0
      rw [h0] at this
      cases hb : (superRowBump ε x row).2 <;> simp_all
    cases hb : (superRowBump ε x row).2 with
    | none =>
      rw [superRowInsert_cons_of_eq_none ε rows hb]
      refine isSuperTableauRows_cons.mpr ⟨hne', hs', ?_, hrows⟩
      rw [superRowBump_of_forall_rowRel ε x row ((superRowBump_snd_eq_none_iff ε x row).mp hb)]
      exact habove.append_right _
    | some y =>
      rw [superRowInsert_cons_of_eq_some ε rows hb]
      refine isSuperTableauRows_cons.mpr ⟨hne', hs', ?_, ih hrows y⟩
      rw [headD_superRowInsert]
      exact isSuperRowAbove_superRowBump habove hb

theorem length_getD_succ_superRowInsertIndex_lt (ε : α → ZMod 2) {rows : List (List α)}
    (h : (rows.map length).SortedGE) (x : α) :
    ((superRowInsert ε x rows).getD (superRowInsertIndex ε x rows + 1) []).length <
      ((superRowInsert ε x rows).getD (superRowInsertIndex ε x rows) []).length := by
  rw [length_getD_superRowInsert, length_getD_superRowInsert, ite_eq_right (by omega),
    ite_eq_left rfl, Nat.add_zero]
  apply Nat.lt_succ_of_le
  by_cases hi : superRowInsertIndex ε x rows + 1 < rows.length
  · have hj : superRowInsertIndex ε x rows < rows.length := by omega
    rw [getD_eq_getElem rows [] hi, getD_eq_getElem rows [] hj]
    have hlen := h.getElem_ge_getElem_of_le (hi := by simpa using hi)
      (hj := by simpa using hj) (Nat.le_succ _)
    simpa [getElem_map] using hlen
  · rw [getD_eq_default rows [] (Nat.le_of_not_gt hi)]
    simp

theorem length_getD_succ_lt_of_superRowInsertIndex_eq_succ {ε : α → ZMod 2}
    {rows : List (List α)} (h : rows.IsSuperTableauRows ε) {x : α} {i : ℕ}
    (hi : superRowInsertIndex ε x rows = i + 1) :
    (rows.getD (i + 1) []).length < (rows.getD i []).length := by
  have hlen := (isSuperTableauRows_superRowInsert ε h x).length_getD_succ_le i
  rw [length_getD_superRowInsert, length_getD_superRowInsert, hi] at hlen
  split_ifs at hlen <;> omega

/-! ### Super Row-Bumping Lemma -/

theorem superRowInsertIndex_le_of_rowRel (ε : α → ZMod 2) {rows : List (List α)}
    (hrows : ∀ row ∈ rows, row.IsSuperRow ε) {x y : α} (hxy : superRowRel ε x y) :
    superRowInsertIndex ε y (superRowInsert ε x rows) ≤ superRowInsertIndex ε x rows := by
  induction rows generalizing x y with
  | nil =>
    simp [superRowInsertIndex_cons_of_eq_none ε []
      ((superRowBump_snd_eq_none_iff ε y [x]).mpr (by simpa using hxy))]
  | cons row rows ih =>
    cases hx : (superRowBump ε x row).2 with
    | none =>
      have hrel := (superRowBump_snd_eq_none_iff ε x row).mp hx
      have hy : (superRowBump ε y (superRowBump ε x row).1).2 = none := by
        rw [superRowBump_of_forall_rowRel ε x row hrel]
        refine (superRowBump_snd_eq_none_iff _ _ _).mpr fun z hz ↦ ?_
        rcases mem_append.mp hz with hz | hz
        · exact (hrel z hz).trans hxy
        · exact (mem_singleton.mp hz) ▸ hxy
      simp [superRowInsert_cons_of_eq_none ε rows hx,
        superRowInsertIndex_cons_of_eq_none ε rows hx,
        superRowInsertIndex_cons_of_eq_none ε rows hy]
    | some a =>
      rw [superRowInsert_cons_of_eq_some ε rows hx, superRowInsertIndex_cons_of_eq_some ε rows hx]
      cases hy : (superRowBump ε y (superRowBump ε x row).1).2 with
      | none => simp [superRowInsertIndex_cons_of_eq_none ε _ hy]
      | some b =>
        rw [superRowInsertIndex_cons_of_eq_some ε _ hy]
        exact Nat.add_le_add_right (ih (fun r hr ↦ hrows r (mem_cons_of_mem _ hr))
          (superRowBump_bumped_rowRel_of_rowRel (hrows row mem_cons_self) hxy hx hy)) 1

theorem superRowInsertIndex_lt_of_colRel (ε : α → ZMod 2) {rows : List (List α)} {x y : α}
    (hyx : superColRel ε y x) :
    superRowInsertIndex ε x rows < superRowInsertIndex ε y (superRowInsert ε x rows) := by
  induction rows generalizing x y with
  | nil =>
    rw [superRowInsert_nil, superRowInsertIndex_nil,
      superRowInsertIndex_cons_of_eq_some (y := x) ε [] (by simp [hyx])]
    simp
  | cons row rows ih =>
    obtain ⟨b, hy, hcol⟩ := exists_superRowBump_snd_eq_some_colRel_of_colRel hyx row
    cases hx : (superRowBump ε x row).2 with
    | none =>
      simp [superRowInsert_cons_of_eq_none ε rows hx,
        superRowInsertIndex_cons_of_eq_none ε rows hx,
        superRowInsertIndex_cons_of_eq_some ε rows hy]
    | some a =>
      rw [superRowInsert_cons_of_eq_some ε rows hx, superRowInsertIndex_cons_of_eq_some ε rows hx,
        superRowInsertIndex_cons_of_eq_some ε _ hy]
      exact Nat.add_lt_add_right (ih (hcol a hx)) 1

/-- **Super Row-Bumping Lemma (row index form)**: inserting `x` then `y` terminates weakly higher
if and only if `superRowRel ε x y`. -/
theorem superRowInsertIndex_le_iff (ε : α → ZMod 2) {rows : List (List α)}
    (hrows : ∀ row ∈ rows, row.IsSuperRow ε) (x y : α) :
    superRowInsertIndex ε y (superRowInsert ε x rows) ≤ superRowInsertIndex ε x rows ↔
      superRowRel ε x y := by
  constructor
  · intro h
    by_contra hxy
    exact (not_lt_of_ge h) (superRowInsertIndex_lt_of_colRel ε ((not_superRowRel_iff ε y x).mp hxy))
  · exact superRowInsertIndex_le_of_rowRel ε hrows

/-- **Super Row-Bumping Lemma (strict deeper row form)**: inserting `x` then `y` terminates strictly
deeper if and only if `superColRel ε y x`. -/
theorem superRowInsertIndex_lt_iff (ε : α → ZMod 2) {rows : List (List α)}
    (hrows : ∀ row ∈ rows, row.IsSuperRow ε) (x y : α) :
    superRowInsertIndex ε x rows < superRowInsertIndex ε y (superRowInsert ε x rows) ↔
      superColRel ε y x := by
  rw [← not_superRowRel_iff, ← superRowInsertIndex_le_iff ε hrows x y, not_le]

theorem superRowInsert_column_lt_of_rowRel (ε : α → ZMod 2) {rows : List (List α)}
    (hrows : rows.IsSuperTableauRows ε) {x y : α} (hxy : superRowRel ε x y) :
    (rows.getD (superRowInsertIndex ε x rows) []).length <
      ((superRowInsert ε x rows).getD
        (superRowInsertIndex ε y (superRowInsert ε x rows)) []).length := by
  have hrow := superRowInsertIndex_le_of_rowRel ε hrows.isSuperRow hxy
  have hanti : Antitone fun i ↦ ((superRowInsert ε x rows).getD i []).length :=
    antitone_nat_of_succ_le (isSuperTableauRows_superRowInsert ε hrows x).length_getD_succ_le
  have hlen := hanti hrow
  dsimp only at hlen
  rw [length_getD_superRowInsert, ite_eq_left rfl] at hlen
  omega

theorem superRowInsert_column_le_of_colRel (ε : α → ZMod 2) {rows : List (List α)}
    (hshape : Antitone fun i ↦ (rows.getD i []).length) {x y : α} (hyx : superColRel ε y x) :
    ((superRowInsert ε x rows).getD
        (superRowInsertIndex ε y (superRowInsert ε x rows)) []).length ≤
      (rows.getD (superRowInsertIndex ε x rows) []).length := by
  have hrow := superRowInsertIndex_lt_of_colRel ε (rows := rows) hyx
  rw [length_getD_superRowInsert, ite_eq_right (Ne.symm (Nat.ne_of_lt hrow)), Nat.add_zero]
  exact hshape hrow.le

/-- **Super Row-Bumping Lemma (column index form)**: the new cell of `y` lies strictly to the right
of the new cell of `x` if and only if `superRowRel ε x y`. -/
@[simp]
theorem superRowInsert_column_lt_iff (ε : α → ZMod 2) {rows : List (List α)}
    (hrows : rows.IsSuperTableauRows ε) (x y : α) :
    (rows[superRowInsertIndex ε x rows]?.getD []).length <
      ((superRowInsert ε x rows)[superRowInsertIndex ε y (superRowInsert ε x rows)]?.getD
        []).length ↔
      superRowRel ε x y := by
  simp only [← getD_eq_getElem?_getD]
  constructor
  · intro h
    by_contra hxy
    exact (not_lt_of_ge (superRowInsert_column_le_of_colRel ε
      (antitone_nat_of_succ_le hrows.length_getD_succ_le)
      ((not_superRowRel_iff ε y x).mp hxy))) h
  · exact superRowInsert_column_lt_of_rowRel ε hrows

/-! ### Reverse row insertion on row lists -/

/-- Reverse super row insertion starting from the last entry of row `k`. -/
def superRevRowInsert (ε : α → ZMod 2) : ℕ → List (List α) → List (List α) × Option α
  | _, [] => ([], none)
  | 0, row :: rows => (if row.dropLast = [] then rows else row.dropLast :: rows, row.getLast?)
  | k + 1, row :: rows =>
    (superRevRowInsert ε k rows).2.elim (row :: (superRevRowInsert ε k rows).1, none) fun y ↦
      ((superRevRowBump ε y row).1 :: (superRevRowInsert ε k rows).1,
        (superRevRowBump ε y row).2)

@[simp]
theorem superRevRowInsert_nil (ε : α → ZMod 2) (k : ℕ) :
    superRevRowInsert ε k ([] : List (List α)) = ([], none) := by
  cases k <;> rfl

theorem superRevRowInsert_zero_cons (ε : α → ZMod 2) (row : List α) (rows : List (List α)) :
    superRevRowInsert ε 0 (row :: rows) =
      (if row.dropLast = [] then rows else row.dropLast :: rows, row.getLast?) :=
  rfl

theorem superRevRowInsert_succ_cons_of_eq_some (ε : α → ZMod 2) {k : ℕ} {y : α} (row : List α)
    {rows : List (List α)} (h : (superRevRowInsert ε k rows).2 = some y) :
    superRevRowInsert ε (k + 1) (row :: rows) =
      ((superRevRowBump ε y row).1 :: (superRevRowInsert ε k rows).1,
        (superRevRowBump ε y row).2) := by
  simp [superRevRowInsert, h]

theorem superRevRowInsert_superRowInsert (ε : α → ZMod 2) (x : α) {rows : List (List α)}
    (hne : [] ∉ rows) (hs : ∀ row ∈ rows, row.IsSuperRow ε) :
    superRevRowInsert ε (superRowInsertIndex ε x rows) (superRowInsert ε x rows) =
      (rows, some x) := by
  induction rows generalizing x with
  | nil => simp [superRevRowInsert_zero_cons]
  | cons row rows ih =>
    have hrow : row ≠ [] := fun h ↦ hne (h ▸ mem_cons_self)
    cases hb : (superRowBump ε x row).2 with
    | none =>
      rw [superRowInsert_cons_of_eq_none ε rows hb,
        superRowInsertIndex_cons_of_eq_none ε rows hb,
        superRowBump_of_forall_rowRel ε x row ((superRowBump_snd_eq_none_iff ε x row).mp hb),
        superRevRowInsert_zero_cons]
      simp [hrow]
    | some y =>
      have ih' := ih y (fun h ↦ hne (mem_cons_of_mem _ h))
        (fun r hr ↦ hs r (mem_cons_of_mem _ hr))
      rw [superRowInsert_cons_of_eq_some ε rows hb,
        superRowInsertIndex_cons_of_eq_some ε rows hb,
        superRevRowInsert_succ_cons_of_eq_some ε _ (by rw [ih']), ih',
        superRevRowBump_superRowBump_of_isSuperRow ε x y (hs row mem_cons_self) hb]

private theorem eq_nil_of_dropLast_eq_nil {ε : α → ZMod 2} {row : List α} {rows : List (List α)}
    (h : IsSuperTableauRows ε (row :: rows)) (hk : (rows.getD 0 []).length < row.length)
    (hd : row.dropLast = []) : rows = [] := by
  obtain ⟨-, -, -, hrows⟩ := isSuperTableauRows_cons.mp h
  cases rows with
  | nil => rfl
  | cons lower _ =>
    have h1 := congrArg length hd
    rw [length_dropLast, length_nil] at h1
    have hpos := length_pos_iff.mpr (isSuperTableauRows_cons.mp hrows).1
    simp at hk
    omega

private theorem dropLast_isSuperTableauRows {ε : α → ZMod 2} {k : ℕ} {rows : List (List α)}
    (h : rows.IsSuperTableauRows ε)
    (hk : (rows.getD (k + 1) []).length < (rows.getD k []).length) :
    (dropLastOfRow k rows).IsSuperTableauRows ε := by
  induction rows generalizing k with
  | nil => simp at hk
  | cons row rows ih =>
    obtain ⟨hne, hs, hab, hrows⟩ := isSuperTableauRows_cons.mp h
    cases k with
    | zero =>
      by_cases hd : row.dropLast = []
      · simpa [dropLastOfRow_zero_cons, hd] using hrows
      · simp only [dropLastOfRow_zero_cons, hd, ite_false]
        have hk' : (rows.headD []).length ≤ row.dropLast.length := by
          cases rows with
          | nil => simp
          | cons lower _ => simp at hk ⊢; omega
        refine isSuperTableauRows_cons.mpr ⟨hd, hs.sublist (dropLast_sublist _),
          ⟨hk', fun j hu hl ↦ ?_⟩, hrows⟩
        rw [getElem_dropLast]
        exact hab.getElem_colRel j (by simp at hu; omega) hl
    | succ k =>
      rw [dropLastOfRow_succ_cons]
      refine isSuperTableauRows_cons.mpr ⟨hne, hs, ?_, ih hrows (by simpa using hk)⟩
      cases k with
      | zero =>
        cases rows with
        | nil => simp [dropLastOfRow_nil]
        | cons lower rows =>
          by_cases hd : lower.dropLast = []
          · obtain rfl := eq_nil_of_dropLast_eq_nil hrows (by simpa using hk) hd
            simp [dropLastOfRow_zero_cons, hd]
          · simp only [dropLastOfRow_zero_cons, hd, ite_false, headD_cons]
            refine ⟨by rw [length_dropLast]; exact (Nat.sub_le _ _).trans hab.length_le,
              fun j hu hl ↦ ?_⟩
            rw [getElem_dropLast]
            exact hab.getElem_colRel j hu _
      | succ k =>
        cases rows with
        | nil => simp [dropLastOfRow_nil]
        | cons lower _ => simpa [dropLastOfRow_succ_cons] using hab

private structure SuperReverseStep (ε : α → ZMod 2) (L L' : List α) (c : ℕ)
    (hc : c < L.length) : Prop where
  length_le : L'.length ≤ L.length
  getElem_le : ∀ (j : ℕ) (h₁ : j < L.length) (h₂ : j < L'.length), L[j] ≤ L'[j]
  getElem_colRel : ∀ (j : ℕ) (h₂ : j < L'.length), c ≤ j → superColRel ε L[c] L'[j]

private theorem superReverseStep_superRevRowBump {ε : α → ZMod 2} {U L L' : List α} {c : ℕ}
    {hc : c < L.length} (hUL : IsSuperRowAbove ε U L) (hstep : SuperReverseStep ε L L' c hc) :
    ∃ d, ∃ hd : d < U.length, (superRevRowBump ε L[c] U).2 = some U[d] ∧
      IsSuperRowAbove ε (superRevRowBump ε L[c] U).1 L' ∧
        SuperReverseStep ε U (superRevRowBump ε L[c] U).1 d hd := by
  have hcU : c < U.length := hc.trans_le hUL.length_le
  have hsome : (superRevRowBump ε L[c] U).2 ≠ none := by
    rw [ne_eq, superRevRowBump_snd_eq_none_iff]
    exact fun hall ↦ absurd (hall _ (getElem_mem hcU))
      ((not_superRowRel_iff ε _ _).mpr (hUL.getElem_colRel c hcU hc))
  obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.mp hsome
  obtain ⟨d, hd, hU', hUd, hpost, hxy⟩ := exists_set_of_superRevRowBump_snd_eq_some hx
  have hcd : c ≤ d := by
    by_contra hcon
    exact absurd (hpost c hcU (by omega))
      ((not_superRowRel_iff ε _ _).mpr (hUL.getElem_colRel c hcU hc))
  refine ⟨d, hd, by rw [hx, hUd], ?_, ?_⟩
  · rw [hU']
    refine ⟨by simpa using hstep.length_le.trans hUL.length_le, fun j hu hl ↦ ?_⟩
    simp only [length_set] at hu
    rw [getElem_set]
    split_ifs with hdj
    · subst hdj
      exact hstep.getElem_colRel d hl hcd
    · have hjL := hl.trans_le hstep.length_le
      rcases (hstep.getElem_le j hjL hl).lt_or_eq with hlt | heq
      · exact superColRel_of_lt (lt_of_le_of_lt (hUL.getElem_colRel j hu hjL).le hlt)
      · rw [← heq]
        exact hUL.getElem_colRel j hu hjL
  · rw [hU']
    refine ⟨by simp, fun j h₁ h₂ ↦ ?_, fun j h₂ hdj ↦ ?_⟩
    · rw [getElem_set]
      split_ifs with hdj
      · subst hdj
        exact hUd ▸ hxy.le
      · exact le_rfl
    · simp only [length_set] at h₂
      rw [getElem_set]
      split_ifs with hdj'
      · exact hUd ▸ hxy
      · exact hUd ▸ superColRel_of_lt (lt_of_superColRel_of_superRowRel hxy
          (hpost j h₂ (by omega)))

private theorem exists_superRevRowInsert_of_isSuperTableauRows {ε : α → ZMod 2} {k : ℕ}
    {rows : List (List α)} (h : rows.IsSuperTableauRows ε)
    (hk : (rows.getD (k + 1) []).length < (rows.getD k []).length) :
    ∃ c, ∃ hc : c < (rows.headD []).length,
      (superRevRowInsert ε k rows).2 = some (rows.headD [])[c] ∧
        (superRevRowInsert ε k rows).1.IsSuperTableauRows ε ∧
        SuperReverseStep ε (rows.headD []) ((superRevRowInsert ε k rows).1.headD []) c hc ∧
        superRowInsert ε (rows.headD [])[c] (superRevRowInsert ε k rows).1 = rows ∧
        superRowInsertIndex ε (rows.headD [])[c] (superRevRowInsert ε k rows).1 = k := by
  induction rows generalizing k with
  | nil => simp at hk
  | cons row rows ih =>
    obtain ⟨hne, hs, habove, hrows⟩ := isSuperTableauRows_cons.mp h
    simp only [headD_cons]
    cases k with
    | zero =>
      have hlen : 0 < row.length := length_pos_iff.mpr hne
      have hlast : row.dropLast ++ [row[row.length - 1]] = row := by
        simpa only [getLast_eq_getElem] using dropLast_concat_getLast hne
      have hrel : ∀ z ∈ row.dropLast, superRowRel ε z row[row.length - 1] := by
        have hs' := hs
        rw [isSuperRow_def, ← hlast, pairwise_append] at hs'
        exact fun z hz ↦ hs'.2.2 z hz _ mem_cons_self
      refine ⟨row.length - 1, by omega, by simp [superRevRowInsert_zero_cons, getLast?_eq_getElem?],
        ?_, ?_⟩
      · rw [superRevRowInsert_zero_cons, ← dropLastOfRow_zero_cons]
        exact dropLast_isSuperTableauRows h hk
      · by_cases hd : row.dropLast = []
        · obtain rfl := eq_nil_of_dropLast_eq_nil h (by simpa using hk) hd
          refine ⟨?_, ?_, ?_⟩
          · simp only [superRevRowInsert_zero_cons, ite_eq_left hd, headD_nil]
            exact ⟨by simp, fun _ _ h₂ ↦ absurd h₂ (by simp), fun _ h₂ _ ↦ absurd h₂ (by simp)⟩
          · simpa [superRevRowInsert_zero_cons, hd] using congrArg (fun r ↦ [r]) hlast
          · simp [superRevRowInsert_zero_cons, hd]
        · simp only [superRevRowInsert_zero_cons, ite_eq_right hd]
          refine ⟨⟨by simp, fun j h₁ h₂ ↦ ?_, fun j h₂ hj ↦ ?_⟩, ?_, ?_⟩
          · simp [getElem_dropLast]
          · simp at h₂; omega
          · have hnone := (superRowBump_snd_eq_none_iff _ _ _).mpr hrel
            rw [superRowInsert_cons_of_eq_none ε rows hnone,
              superRowBump_of_forall_rowRel _ _ _ hrel, hlast]
          · exact superRowInsertIndex_cons_of_eq_none ε rows
              ((superRowBump_snd_eq_none_iff _ _ _).mpr hrel)
    | succ k =>
      obtain ⟨c, hc, hret, htab, hstep, hins, hidx⟩ := ih hrows (by simpa using hk)
      obtain ⟨d, hd, hx, hU, hstep'⟩ := superReverseStep_superRevRowBump habove hstep
      have hb := superRowBump_superRevRowBump_of_isSuperRow ε _ _ hs hx
      rw [superRevRowInsert_succ_cons_of_eq_some ε row hret]
      refine ⟨d, hd, hx, isSuperTableauRows_cons.mpr ⟨?_, ?_, hU, htab⟩, hstep', ?_, ?_⟩
      · intro h0
        have := length_superRevRowBump ε (rows.headD [])[c] row
        rw [h0, hx] at this
        simp only [length_nil, Option.toList_some, length_singleton, Nat.zero_add] at this
        exact hne (length_eq_zero_iff.mp (by omega))
      · exact isSuperRow_superRevRowBump ε _ hs
      · rw [superRowInsert_cons_of_eq_some ε _ (by rw [hb]), hb, hins]
      · rw [superRowInsertIndex_cons_of_eq_some ε _ (by rw [hb]), hidx]

/-- Reverse row insertion from a corner of a super tableau yields a valid super tableau. -/
theorem isSuperTableauRows_superRevRowInsert (ε : α → ZMod 2) {k : ℕ} {rows : List (List α)}
    (h : rows.IsSuperTableauRows ε)
    (hk : (rows.getD (k + 1) []).length < (rows.getD k []).length) :
    (superRevRowInsert ε k rows).1.IsSuperTableauRows ε := by
  obtain ⟨-, -, -, htab, -⟩ := exists_superRevRowInsert_of_isSuperTableauRows h hk
  exact htab

/-- Forward insertion of the letter ejected by reverse row insertion recovers the tableau and
corner row index. -/
theorem superRowInsert_superRevRowInsert (ε : α → ZMod 2) {k : ℕ} {rows : List (List α)}
    (h : rows.IsSuperTableauRows ε)
    (hk : (rows.getD (k + 1) []).length < (rows.getD k []).length) :
    ∃ x, (superRevRowInsert ε k rows).2 = some x ∧
      superRowInsert ε x (superRevRowInsert ε k rows).1 = rows ∧
        superRowInsertIndex ε x (superRevRowInsert ε k rows).1 = k := by
  obtain ⟨c, hc, hret, -, -, hins, hidx⟩ := exists_superRevRowInsert_of_isSuperTableauRows h hk
  exact ⟨_, hret, hins, hidx⟩

/-- Bijection between `(T, x)` (a super tableau row-list and a letter) and `(T', k)` (a super
tableau row-list with a distinguished outer corner in row `k`). -/
def superRowInsertEquiv (ε : α → ZMod 2) :
    { rows : List (List α) // rows.IsSuperTableauRows ε } × α ≃
      { p : List (List α) × ℕ //
        p.1.IsSuperTableauRows ε ∧ (p.1.getD (p.2 + 1) []).length < (p.1.getD p.2 []).length } where
  toFun p := ⟨(superRowInsert ε p.2 p.1.val, superRowInsertIndex ε p.2 p.1.val),
    isSuperTableauRows_superRowInsert ε p.1.property p.2,
    length_getD_succ_superRowInsertIndex_lt ε p.1.property.sortedGE_map_length p.2⟩
  invFun p := (⟨(superRevRowInsert ε p.val.2 p.val.1).1,
      isSuperTableauRows_superRevRowInsert ε p.property.1 p.property.2⟩,
    (superRevRowInsert ε p.val.2 p.val.1).2.get
      (Option.isSome_iff_exists.mpr
        ((superRowInsert_superRevRowInsert ε p.property.1 p.property.2).imp fun _ h ↦ h.1)))
  left_inv p := by
    have h := superRevRowInsert_superRowInsert ε p.2 p.1.property.nil_notMem p.1.property.isSuperRow
    refine Prod.ext (Subtype.ext ?_) ?_
    · simp [h]
    · simp [h]
  right_inv p := by
    obtain ⟨x, hx, hins, hidx⟩ := superRowInsert_superRevRowInsert ε p.property.1 p.property.2
    refine Subtype.ext (Prod.ext ?_ ?_)
    · simpa [hx] using hins
    · simpa [hx] using hidx

@[simp]
theorem superRowInsertEquiv_apply_coe (ε : α → ZMod 2)
    (rows : { rows : List (List α) // rows.IsSuperTableauRows ε }) (x : α) :
    (superRowInsertEquiv ε (rows, x) : List (List α) × ℕ) =
      (superRowInsert ε x rows.val, superRowInsertIndex ε x rows.val) :=
  rfl

/-- On an all-even alphabet (`ε ≡ 0`), `superRowInsert` reduces to `TauCeti.rowInsert`. -/
@[simp]
theorem superRowInsert_zero (x : α) (rows : List (List α)) :
    superRowInsert (fun _ ↦ (0 : ZMod 2)) x rows = rowInsert x rows := by
  induction rows generalizing x with
  | nil => simp [rowInsert_nil]
  | cons row rows ih =>
    have hb := superRowBump_zero x row
    cases h : (rowBump x row).2 with
    | none =>
      have hbs : (superRowBump (fun _ ↦ (0 : ZMod 2)) x row).2 = none := by rw [hb, h]
      rw [superRowInsert_cons_of_eq_none _ rows hbs, rowInsert_cons_of_eq_none rows h, hb]
    | some y =>
      have hbs : (superRowBump (fun _ ↦ (0 : ZMod 2)) x row).2 = some y := by rw [hb, h]
      rw [superRowInsert_cons_of_eq_some _ rows hbs, rowInsert_cons_of_eq_some rows h, hb, ih y]

/-- On an all-even alphabet (`ε ≡ 0`), `superRowInsertIndex` reduces to
`TauCeti.rowInsertIndex`. -/
@[simp]
theorem superRowInsertIndex_zero (x : α) (rows : List (List α)) :
    superRowInsertIndex (fun _ ↦ (0 : ZMod 2)) x rows = rowInsertIndex x rows := by
  induction rows generalizing x with
  | nil => simp [rowInsertIndex_nil]
  | cons row rows ih =>
    have hb := superRowBump_zero x row
    cases h : (rowBump x row).2 with
    | none =>
      have hbs : (superRowBump (fun _ ↦ (0 : ZMod 2)) x row).2 = none := by rw [hb, h]
      rw [superRowInsertIndex_cons_of_eq_none _ rows hbs,
        rowInsertIndex_cons_of_eq_none rows h]
    | some y =>
      have hbs : (superRowBump (fun _ ↦ (0 : ZMod 2)) x row).2 = some y := by rw [hb, h]
      rw [superRowInsertIndex_cons_of_eq_some _ rows hbs,
        rowInsertIndex_cons_of_eq_some rows h, ih y]

/-- On an all-even alphabet (`ε ≡ 0`), `superRevRowInsert` reduces to `TauCeti.reverseRowInsert`. -/
@[simp]
theorem superRevRowInsert_zero (k : ℕ) (rows : List (List α)) :
    superRevRowInsert (fun _ ↦ (0 : ZMod 2)) k rows = reverseRowInsert k rows := by
  induction rows generalizing k with
  | nil => simp
  | cons row rows ih =>
    cases k with
    | zero => rw [superRevRowInsert_zero_cons, reverseRowInsert_zero_cons]
    | succ k =>
      cases h : (reverseRowInsert k rows).2 with
      | none =>
        have hs : (superRevRowInsert (fun _ ↦ (0 : ZMod 2)) k rows).2 = none := by
          rw [ih k, h]
        rw [reverseRowInsert_succ_cons_of_eq_none row h]
        simpa [superRevRowInsert, hs] using congrArg Prod.fst (ih k)
      | some y =>
        have hs : (superRevRowInsert (fun _ ↦ (0 : ZMod 2)) k rows).2 = some y := by
          rw [ih k, h]
        rw [superRevRowInsert_succ_cons_of_eq_some _ row hs,
          reverseRowInsert_succ_cons_of_eq_some row h, superRevRowBump_zero, ih k]

end SuperRowInsert

end SuperPlactic
