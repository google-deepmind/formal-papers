/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.Young.ColumnInsertion
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import TauCeti.Combinatorics.Young.Corner
public import TauCeti.Combinatorics.Young.SkewTableau

/-!
# Lattice Deletion, Skew Extraction, and Two-Column Bumping Comparison

Formalizes descending first-occurrence lattice-word deletion, rightmost skew-tableau corner
extraction (`TauCeti.SkewSemistandardYoungTableau.rightmostCell`), and the forward and backward
two-column bumping comparison theorems (`Plactic.colInsertColsCell_le_of_le`,
`Plactic.le_of_colInsertColsCell_snd_lt`, `Plactic.colInsertCell_le_of_le`,
`Plactic.le_of_colInsertCell_snd_lt`), under standard Lean axioms.

## References

* Ernesto Vallejo, Pedro David Sánchez Salazar, *On the computation of Kronecker coefficients I:
  column-row polytopes*, arXiv:2510.16278 (2025) (source licensed under CC BY 4.0).
-/

public section

/-! ### 1. Lattice-Word First-Occurrence Deletion and Rightmost Skew Cell Extraction -/

namespace List
open Finset (Ico erase_insert_of_ne mem_erase mem_Ico)

/-- Every letter appearing before the first occurrence of `i` in a lattice word is `< i`. -/
theorem IsLatticeWord.lt_of_prefix_notMem {w p : List ℕ} {i : ℕ} (hw : w.IsLatticeWord)
    (hp : p <+: w) (hi : i ∉ p) {x : ℕ} (hx : x ∈ p) : x < i := by
  by_contra hle; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp hle)
  have hz : ∀ k, p.count (i + k) = 0 := fun k ↦ by induction k with
    | zero => simpa using count_eq_zero_of_not_mem hi
    | succ k ih => have := isLatticeWord_iff.mp hw p hp (i + k); rw [← Nat.add_assoc]; omega
  exact absurd (hz d) (Nat.ne_of_gt (count_pos_iff.mpr hx))

private def efs (S : Finset ℕ) : List ℕ → List ℕ
  | [] => [] | x :: xs => if x ∈ S then efs (S.erase x) xs else x :: efs S xs

private theorem efs_ins {S : Finset ℕ} {a : ℕ} (ha : a ∉ S) (w : List ℕ) :
    efs (insert a S) w = (efs S w).erase a := by
  induction w generalizing S with | nil => rfl | cons x _ ih =>
    by_cases hxa : x = a; · subst hxa; simp [efs, ha]
    by_cases hxS : x ∈ S
    · simp [efs, hxS, erase_insert_of_ne (Ne.symm hxa), ih fun h ↦ ha (Finset.mem_of_mem_erase h)]
    · simp [efs, hxa, hxS, ih ha, erase_cons_tail fun h ↦ hxa (beq_iff_eq.mp h)]

private theorem fe_add (w : List ℕ) (i n : ℕ) :
    (range' i n).foldr (fun x l ↦ l.erase x) w = efs (Ico i (i + n)) w := by
  induction n generalizing i with
  | zero => have h0 : ∀ l, efs ∅ l = l := fun l ↦ by induction l <;> simp_all [efs]
            simpa using (h0 w).symm
  | succ n ih =>
    have hico : Ico i (i + 1 + n) = insert i (Ico (i + 1) (i + 1 + n)) := by ext; simp; omega
    rw [range'_succ, foldr_cons, show i + (n + 1) = i + 1 + n by omega, ih (i + 1), hico,
      efs_ins (by simp)]

private theorem pre_efs (S : Finset ℕ) (w : List ℕ) {p : List ℕ} (hp : p <+: efs S w) :
    ∃ q, q <+: w ∧ ∀ m, p.count m = if m ∈ S ∧ m ∈ q then q.count m - 1 else q.count m := by
  induction w generalizing S p with
  | nil => simp only [efs, prefix_nil] at hp; subst hp; exact ⟨[], nil_prefix, by simp⟩
  | cons x _ ih =>
    by_cases hx : x ∈ S
    · rw [efs, ite_eq_left hx] at hp; obtain ⟨q, hq, hc⟩ := ih (S.erase x) hp
      refine ⟨x :: q, cons_prefix_cons.mpr ⟨rfl, hq⟩, fun m ↦ ?_⟩
      by_cases hmx : m = x
      · subst hmx; simp [hc m, hx, mem_erase]
      · simp [hc m, hmx, mem_erase, count_cons_of_ne (Ne.symm hmx)]
    · rw [efs, ite_eq_right hx] at hp; rcases prefix_cons_iff.mp hp with rfl | ⟨_, rfl, hp'⟩
      · exact ⟨[], nil_prefix, by simp⟩
      · obtain ⟨q, hq, hc⟩ := ih S hp'; refine ⟨x :: q, cons_prefix_cons.mpr ⟨rfl, hq⟩, fun m ↦ ?_⟩
        by_cases hmx : m = x
        · subst hmx; simp [hc m, hx]
        · simp [hc m, hmx, count_cons_of_ne (Ne.symm hmx)]

/-- Descending first-occurrence deletion of `h - 1, ..., i` preserves `IsLatticeWord`. -/
theorem isLatticeWord_foldr_erase_range {w : List ℕ} {h : ℕ} (hw : w.IsLatticeWord)
    (hlt : ∀ x ∈ w, x < h) (i : ℕ) :
    ((List.range' i (h - i)).foldr (fun x l ↦ l.erase x) w).IsLatticeWord := by
  rcases le_or_gt i h with hih | hhi
  · rw [fe_add, Nat.add_sub_of_le hih]; refine isLatticeWord_iff.mpr fun p hp m ↦ ?_
    obtain ⟨q, hq, hcnt⟩ := pre_efs (Ico i h) w hp
    have hql := isLatticeWord_iff.mp hw q hq m; rw [hcnt (m + 1), hcnt m]
    by_cases hm1 : m + 1 ∈ q
    · have hmm := count_pos_iff.mp (Nat.lt_of_lt_of_le (count_pos_iff.mpr hm1) hql)
      have hm1h := hlt _ (hq.mem hm1)
      simp only [mem_Ico, hm1, hm1h, hmm, and_true, show m < h by omega]; split_ifs <;> omega
    · simp [count_eq_zero_of_not_mem hm1]
  · simp [Nat.sub_eq_zero_of_le hhi.le, hw]

/-- One step of descending first-occurrence deletion preserves `IsLatticeWord`. -/
theorem IsLatticeWord.erase_of_foldr_erase_range {w : List ℕ} {h i : ℕ} (hw : w.IsLatticeWord)
    (hlt : ∀ x ∈ w, x < h) (hi : i < h) : (((List.range' (i + 1) (h - (i + 1))).foldr
      (fun x l ↦ l.erase x) w).erase i).IsLatticeWord := by
  simpa [show h - i = (h - (i + 1)) + 1 by omega, range'_succ, foldr_cons] using
    isLatticeWord_foldr_erase_range hw hlt i

private theorem cnt_efs (S : Finset ℕ) (w : List ℕ) (a : ℕ) :
    (efs S w).count a = w.count a - if a ∈ S ∧ a ∈ w then 1 else 0 := by
  induction w generalizing S with | nil => simp [efs] | cons x _ ih =>
    by_cases hx : x ∈ S <;> by_cases hax : a = x <;>
      [subst hax; skip; subst hax; skip] <;> simp [efs, *, Ne.symm, count_cons_of_ne]

/-- Counting occurrences after descending first-occurrence deletion of `i, ..., h - 1`. -/
@[simp] theorem count_foldr_erase_range (w : List ℕ) (i h a : ℕ) :
    ((List.range' i (h - i)).foldr (fun x l ↦ l.erase x) w).count a =
      w.count a - if i ≤ a ∧ a < h then 1 else 0 := by
  rcases le_or_gt i h with hih | hhi
  · rw [fe_add, Nat.add_sub_of_le hih, cnt_efs]
    by_cases haw : a ∈ w <;> simp [haw, count_eq_zero_of_not_mem]
  · simp [Nat.sub_eq_zero_of_le hhi.le, show ¬ (i ≤ a ∧ a < h) by omega]
end List

namespace TauCeti.SkewSemistandardYoungTableau
open YoungDiagram (mem_iff_lt_rowLen up_left_mem isCorner_def colLen_le_of_le mem_cells)
open Finset (mem_filter mem_sdiff card_pos erase_sdiff_comm mem_erase card_erase_of_mem
  erase_eq_of_notMem exists_max_image card_le_card)
open List (range' range_eq_range' range'_append_1 range'_concat range'_one flatMap_append
  flatMap_singleton flatMap_congr map_append reverse_append cons_append append_assoc
  erase_append_right erase_cons_head mem_range mem_range'_1 mem_flatMap mem_map mem_reverse
  mem_append)
private abbrev Skew := SkewSemistandardYoungTableau
variable {inner outer : YoungDiagram}
private theorem msdiff {a b : YoungDiagram} {c : ℕ × ℕ} :
    c ∈ a.cells \ b.cells ↔ c ∈ a ∧ c ∉ b := by simp [mem_sdiff, mem_cells]

/-- In any skew semistandard Young tableau, strictly lower rows with equal entry lie strictly
left. -/
theorem col_lt_of_row_lt_of_eq (T : SkewSemistandardYoungTableau inner outer) {r₁ c₁ r₂ c₂ : ℕ}
    (h₁ : (r₁, c₁) ∈ outer.cells \ inner.cells) (h₂ : (r₂, c₂) ∈ outer.cells \ inner.cells)
    (hr : r₁ < r₂) (heq : T r₁ c₁ = T r₂ c₂) : c₂ < c₁ := by
  rw [msdiff] at h₁ h₂; by_contra hle; have hle := not_lt.mp hle
  have := T.row_weak_of_le hle (up_left_mem outer hr.le le_rfl h₂.1)
  have := T.col_strict hr (fun h ↦ h₁.2 (up_left_mem inner le_rfl hle h)) h₂.1; omega

/-- Remove a corner cell `rc` of `outer` outside `inner` from a skew semistandard tableau. -/
def eraseCorner (T : SkewSemistandardYoungTableau inner outer) {rc : ℕ × ℕ}
    (hnot : rc ∉ inner) (hcorner : outer.IsCorner rc) :
    SkewSemistandardYoungTableau inner (outer.erase rc) where
  entry i j := if (i, j) = rc then 0 else T i j
  le _ hd := hcorner.mem_erase_iff.mpr ⟨T.le hd, fun heq ↦ hnot (heq ▸ hd)⟩
  row_weak' {i j₁ j₂} hj _ h₂ := by
    obtain ⟨h₂o, h₂n⟩ := hcorner.mem_erase_iff.mp h₂
    simp only [show (i, j₁) ≠ rc from fun h ↦ hcorner.right_notMem
      (h ▸ up_left_mem outer le_rfl hj h₂o), h₂n, ↓reduceIte]; exact T.row_weak' hj ‹_› h₂o
  col_strict' {i₁ i₂ j} hi _ h₂ := by
    obtain ⟨h₂o, h₂n⟩ := hcorner.mem_erase_iff.mp h₂
    simp only [show (i₁, j) ≠ rc from fun h ↦ hcorner.below_notMem
      (h ▸ up_left_mem outer hi le_rfl h₂o), h₂n, ↓reduceIte]; exact T.col_strict' hi ‹_› h₂o
  zeros_inner' h := by split_ifs <;> [rfl; exact T.zeros_of_mem_inner h]
  zeros' h := by
    split_ifs with heq <;> [rfl; exact T.zeros fun h' ↦ h (hcorner.mem_erase_iff.mpr ⟨h', heq⟩)]

/-- Definitional unfolding of `TauCeti.SkewSemistandardYoungTableau.eraseCorner`. -/
theorem eraseCorner_def (T : SkewSemistandardYoungTableau inner outer) {rc : ℕ × ℕ}
    (hnot : rc ∉ inner) (hcorner : outer.IsCorner rc) :
    ⇑(T.eraseCorner hnot hcorner) = fun i j ↦ if (i, j) = rc then 0 else T i j := by
  rw [← entry_eq_coe]; rfl

@[simp, grind =] theorem eraseCorner_apply (T : SkewSemistandardYoungTableau inner outer)
    {rc : ℕ × ℕ} (hnot : rc ∉ inner) (hcorner : outer.IsCorner rc) (i j : ℕ) :
    T.eraseCorner hnot hcorner i j = if (i, j) = rc then 0 else T i j := by
  rw [← entry_eq_coe]; rfl

/-- Erasing a corner reduces the content of `T rc.1 rc.2` by `1`. -/
@[simp] theorem content_eraseCorner (T : SkewSemistandardYoungTableau inner outer) {rc : ℕ × ℕ}
    (hnot : rc ∉ inner) (hcorner : outer.IsCorner rc) (a : ℕ) :
    (T.eraseCorner hnot hcorner).content a = T.content a - if a = T rc.1 rc.2 then 1 else 0 := by
  rw [content_apply, content_apply, hcorner.cells_erase, erase_sdiff_comm]
  have hf : ((outer.cells \ inner.cells).erase rc).filter
      (fun c ↦ T.eraseCorner hnot hcorner c.1 c.2 = a) =
      ((outer.cells \ inner.cells).filter fun c ↦ T c.1 c.2 = a).erase rc := by
    ext ⟨i, j⟩; by_cases h : (i, j) = rc <;> simp [mem_filter, mem_erase, h]
  rw [hf]; split_ifs with ha
  · exact card_erase_of_mem (mem_filter.mpr ⟨msdiff.mpr ⟨hcorner.mem, hnot⟩, ha.symm⟩)
  · rw [erase_eq_of_notMem fun h ↦ ha (mem_filter.mp h).2.symm, Nat.sub_zero]

/-- Erasing a corner whose entry is absent in higher rows deletes its first occurrence from
`T.readingWord`. -/
theorem readingWord_eraseCorner (T : SkewSemistandardYoungTableau inner outer) {rc : ℕ × ℕ}
    (hnot : rc ∉ inner) (hcorner : outer.IsCorner rc)
    (hfirst : ∀ r < rc.1, ∀ c, (r, c) ∈ outer.cells \ inner.cells → T r c ≠ T rc.1 rc.2) :
    (T.eraseCorner hnot hcorner).readingWord = T.readingWord.erase (T rc.1 rc.2) := by
  let E := T.eraseCorner hnot hcorner
  have hne : ∀ i ≠ rc.1, E.rowReadingWord i = T.rowReadingWord i := fun i hi ↦ by
    rw [rowReadingWord_def, rowReadingWord_def, hcorner.rowLen_erase, ite_eq_right hi.symm]
    exact congrArg List.reverse <| List.map_congr_left fun j _ ↦ by
      simp [E, show (i, j) ≠ rc from fun h ↦ hi (congrArg Prod.fst h)]
  have heq : T.rowReadingWord rc.1 = T rc.1 rc.2 :: E.rowReadingWord rc.1 := by
    have hle := not_lt.mp fun h ↦ hnot (mem_iff_lt_rowLen.mpr h)
    rw [rowReadingWord_def, rowReadingWord_def, hcorner.rowLen_erase, ite_eq_left rfl,
      hcorner.rowLen_eq_snd_add_one, Nat.add_sub_cancel,
      show rc.2 + 1 - inner.rowLen rc.1 = (rc.2 - inner.rowLen rc.1) + 1 by omega,
      range'_concat, map_append, reverse_append]
    simp only [List.map_cons, List.map_nil, List.reverse_singleton, cons_append, List.nil_append,
      show inner.rowLen rc.1 + 1 * (rc.2 - inner.rowLen rc.1) = rc.2 by omega,
      List.cons.injEq, true_and]
    exact congrArg List.reverse <| List.map_congr_left fun j hj ↦ by
      rw [mem_range'_1] at hj
      simp [E, show (rc.1, j) ≠ rc from fun h ↦ by have := congrArg Prod.snd h; omega]
  set N := outer.colLen 0; have hrc_lt : rc.1 < N := hcorner.fst_lt_colLen_zero
  have hsp : List.range N = List.range rc.1 ++ [rc.1] ++ range' (rc.1 + 1) (N - (rc.1 + 1)) := by
    rw [range_eq_range', range_eq_range']
    conv_lhs => rw [show N = rc.1 + (1 + (N - (rc.1 + 1))) by omega,
      ← range'_append_1, ← range'_append_1]
    simp [range'_one, append_assoc]
  have hpre : T rc.1 rc.2 ∉ (List.range rc.1).flatMap T.rowReadingWord := fun hm ↦ by
    obtain ⟨r, hr, hrm⟩ := mem_flatMap.mp hm; obtain ⟨c, hi, ho, he⟩ := T.mem_rowReadingWord.mp hrm
    exact hfirst r (mem_range.mp hr) c (msdiff.mpr ⟨ho, hi⟩) he
  rw [← T.flatMap_range_rowReadingWord le_rfl, ← E.flatMap_range_rowReadingWord
    (colLen_le_of_le (outer.erase_le rc) 0), hsp, flatMap_append, flatMap_append, flatMap_singleton,
    flatMap_append, flatMap_append, flatMap_singleton,
    flatMap_congr (fun r hr ↦ hne r (mem_range.mp hr).ne),
    flatMap_congr (fun r hr ↦ hne r (by rw [mem_range'_1] at hr; omega)),
    heq, append_assoc, append_assoc, erase_append_right _ hpre, cons_append, erase_cons_head]

/-- Uniqueness of the rightmost skew cell carrying `k`. -/
theorem exists_unique_rightmostCell (T : SkewSemistandardYoungTableau inner outer) {k : ℕ}
    (hk : 0 < T.content k) : ∃! rc ∈ outer.cells \ inner.cells, T rc.1 rc.2 = k ∧
      ∀ rc' ∈ outer.cells \ inner.cells, T rc'.1 rc'.2 = k → rc'.2 ≤ rc.2 := by
  obtain ⟨rc, hrc, hmax⟩ := exists_max_image ((outer.cells \ inner.cells).filter fun c ↦
    T c.1 c.2 = k) Prod.snd (card_pos.mp (T.content_apply k ▸ hk)); rw [mem_filter] at hrc
  refine ⟨rc, ⟨hrc.1, hrc.2, fun rc' hrc' heq' ↦ hmax rc' (mem_filter.mpr ⟨hrc', heq'⟩)⟩,
    fun rc' ⟨hrc', heq', hmax'⟩ ↦ ?_⟩
  have hcol := le_antisymm (hmax rc' (mem_filter.mpr ⟨hrc', heq'⟩)) (hmax' rc hrc.1 hrc.2)
  refine Prod.ext ?_ hcol; rcases lt_trichotomy rc'.1 rc.1 with hlt | heq | hlt
  · exact absurd (T.col_lt_of_row_lt_of_eq hrc' hrc.1 hlt (heq'.trans hrc.2.symm)) (by omega)
  · exact heq
  · exact absurd (T.col_lt_of_row_lt_of_eq hrc.1 hrc' hlt (hrc.2.trans heq'.symm)) (by omega)

/-- The unique rightmost skew cell of `T` holding `k` (assuming `0 < T.content k`). -/
noncomputable def rightmostCell (T : SkewSemistandardYoungTableau inner outer) (k : ℕ)
    (hk : 0 < T.content k) : ℕ × ℕ := (T.exists_unique_rightmostCell hk).choose

/-- Defining specification of `TauCeti.SkewSemistandardYoungTableau.rightmostCell`. -/
theorem rightmostCell_spec (T : SkewSemistandardYoungTableau inner outer) (k : ℕ)
    (hk : 0 < T.content k) : T.rightmostCell k hk ∈ outer.cells \ inner.cells ∧
      T (T.rightmostCell k hk).1 (T.rightmostCell k hk).2 = k ∧
      ∀ rc' ∈ outer.cells \ inner.cells, T rc'.1 rc'.2 = k → rc'.2 ≤ (T.rightmostCell k hk).2 :=
  (T.exists_unique_rightmostCell hk).choose_spec.1

/-- The rightmost cell carrying `k` lies in `outer.cells \ inner.cells`. -/
theorem rightmostCell_mem (T : SkewSemistandardYoungTableau inner outer) {k : ℕ}
    (hk : 0 < T.content k) : T.rightmostCell k hk ∈ outer.cells \ inner.cells :=
  (T.rightmostCell_spec k hk).1

@[simp, grind =] theorem apply_rightmostCell (T : SkewSemistandardYoungTableau inner outer) {k : ℕ}
    (hk : 0 < T.content k) : T (T.rightmostCell k hk).1 (T.rightmostCell k hk).2 = k :=
  (T.rightmostCell_spec k hk).2.1

/-- Every cell carrying `k` has column index at most that of `T.rightmostCell k hk`. -/
theorem snd_le_rightmostCell (T : SkewSemistandardYoungTableau inner outer) {k : ℕ}
    (hk : 0 < T.content k) {rc' : ℕ × ℕ} (hrc' : rc' ∈ outer.cells \ inner.cells)
    (heq : T rc'.1 rc'.2 = k) : rc'.2 ≤ (T.rightmostCell k hk).2 :=
  (T.rightmostCell_spec k hk).2.2 rc' hrc' heq

theorem eq_rightmostCell_iff (T : SkewSemistandardYoungTableau inner outer) {k : ℕ}
    (hk : 0 < T.content k) {rc : ℕ × ℕ} : rc = T.rightmostCell k hk ↔
      rc ∈ outer.cells \ inner.cells ∧ T rc.1 rc.2 = k ∧
      ∀ rc' ∈ outer.cells \ inner.cells, T rc'.1 rc'.2 = k → rc'.2 ≤ rc.2 :=
  ⟨fun h ↦ h ▸ T.rightmostCell_spec k hk,
    fun h ↦ (T.exists_unique_rightmostCell hk).choose_spec.2 rc h⟩

/-- The rightmost cell carrying `k` has minimal row index among all cells carrying `k`. -/
theorem rightmostCell_fst_le (T : SkewSemistandardYoungTableau inner outer) {k : ℕ}
    (hk : 0 < T.content k) {rc' : ℕ × ℕ} (hrc' : rc' ∈ outer.cells \ inner.cells)
    (heq : T rc'.1 rc'.2 = k) : (T.rightmostCell k hk).1 ≤ rc'.1 := by
  by_contra hlt; exact absurd (T.col_lt_of_row_lt_of_eq hrc' (T.rightmostCell_mem hk)
    (not_le.mp hlt) (heq.trans (T.apply_rightmostCell hk).symm))
    (not_lt.mpr (T.snd_le_rightmostCell hk hrc' heq))

/-- When `o₁ ≤ o₂` and every cell in `o₂ \ o₁` avoids `k`, the rightmost cell carrying `k`
coincides in `T₁` and `T₂`. -/
theorem rightmostCell_eq_of_le {o₁ o₂ : YoungDiagram} (T₁ : SkewSemistandardYoungTableau inner o₁)
    (T₂ : SkewSemistandardYoungTableau inner o₂)
    (hle : o₁ ≤ o₂) (hag : ∀ i j, (i, j) ∈ o₁ → T₁ i j = T₂ i j) {k : ℕ} (hk₁ : 0 < T₁.content k)
    (hk₂ : 0 < T₂.content k) (hd : ∀ c ∈ o₂.cells \ o₁.cells, T₂ c.1 c.2 ≠ k) :
    T₁.rightmostCell k hk₁ = T₂.rightmostCell k hk₂ := by
  obtain ⟨hm1, hm2⟩ := msdiff.mp (T₁.rightmostCell_mem hk₁)
  refine (T₂.eq_rightmostCell_iff hk₂).mpr ⟨msdiff.mpr ⟨hle hm1, hm2⟩,
    (hag _ _ hm1).symm.trans (T₁.apply_rightmostCell hk₁), fun c' hc' heq' ↦ ?_⟩
  obtain ⟨hc1, hc2⟩ := msdiff.mp hc'
  have hco : c' ∈ o₁ := by_contra fun hn ↦ hd c' (msdiff.mpr ⟨hc1, hn⟩) heq'
  exact T₁.snd_le_rightmostCell hk₁ (msdiff.mpr ⟨hco, hc2⟩) ((hag _ _ hco).trans heq')

/-- Every skew cell carrying `k` other than `T.rightmostCell k hk` lies strictly to the left. -/
theorem snd_lt_rightmostCell_of_ne (T : SkewSemistandardYoungTableau inner outer) {k : ℕ}
    (hk : 0 < T.content k) {c : ℕ × ℕ}
    (hc : c ∈ outer.cells \ inner.cells) (hcv : T c.1 c.2 = k) (hne : c ≠ T.rightmostCell k hk) :
    c.2 < (T.rightmostCell k hk).2 := by
  refine lt_of_le_of_ne (T.snd_le_rightmostCell hk hc hcv) fun hcol ↦ hne ?_
  rcases lt_trichotomy c.1 (T.rightmostCell k hk).1 with hr | hr | hr
  · exact absurd hcol (Nat.ne_of_gt (T.col_lt_of_row_lt_of_eq hc (T.rightmostCell_mem hk) hr
      (hcv.trans (T.apply_rightmostCell hk).symm)))
  · exact Prod.ext hr hcol
  · exact absurd hcol (Nat.ne_of_lt (T.col_lt_of_row_lt_of_eq (T.rightmostCell_mem hk) hc hr
      ((T.apply_rightmostCell hk).trans hcv.symm)))

private theorem lt_bef (T : Skew inner outer) (hlat : T.readingWord.IsLatticeWord) {k : ℕ}
    (hk : 0 < T.content k) {r c : ℕ} (hc : (r, c) ∈ outer.cells \ inner.cells)
    (hord : r < (T.rightmostCell k hk).1 ∨
      r = (T.rightmostCell k hk).1 ∧ (T.rightmostCell k hk).2 < c) : T r c < k := by
  obtain ⟨rc, hrc_def⟩ : ∃ rc, rc = T.rightmostCell k hk := ⟨_, rfl⟩
  obtain ⟨hrc_o, hrc_ni⟩ := msdiff.mp (hrc_def ▸ T.rightmostCell_mem hk)
  obtain ⟨hc_o, hc_ni⟩ := msdiff.mp hc
  have hrc_in : inner.rowLen rc.1 ≤ rc.2 := not_lt.mp fun h ↦ hrc_ni (mem_iff_lt_rowLen.mpr h)
  have hrc_out : rc.2 < outer.rowLen rc.1 := mem_iff_lt_rowLen.mp hrc_o
  let pre := (List.range rc.1).flatMap T.rowReadingWord ++
    ((range' (rc.2 + 1) (outer.rowLen rc.1 - (rc.2 + 1))).map (T rc.1)).reverse
  have hpre : pre <+: T.readingWord := T.flatMap_range_append_prefix_readingWord_of_prefix <| by
    have hsp : range' (inner.rowLen rc.1) (outer.rowLen rc.1 - inner.rowLen rc.1) =
        range' (inner.rowLen rc.1) (rc.2 + 1 - inner.rowLen rc.1) ++
          range' (rc.2 + 1) (outer.rowLen rc.1 - (rc.2 + 1)) := by
      nth_rw 2 [← show inner.rowLen rc.1 + (rc.2 + 1 - inner.rowLen rc.1) = rc.2 + 1 by omega]
      rw [range'_append_1]; congr 1; omega
    rw [T.rowReadingWord_def, hsp, map_append, reverse_append]; exact List.prefix_append _ _
  have hnot : k ∉ pre := fun hm ↦ by
    rcases mem_append.mp hm with h1 | h2
    · obtain ⟨r', hr', hrm⟩ := mem_flatMap.mp h1
      obtain ⟨c', hi, ho, heq⟩ := T.mem_rowReadingWord.mp hrm
      have hfst := T.rightmostCell_fst_le hk (msdiff.mpr ⟨ho, hi⟩) heq
      rw [← hrc_def] at hfst; rw [mem_range] at hr'; omega
    · obtain ⟨j, hj, heq⟩ := mem_map.mp (mem_reverse.mp h2); rw [mem_range'_1] at hj
      have hj_le := T.snd_le_rightmostCell hk (msdiff.mpr ⟨mem_iff_lt_rowLen.mpr (by omega),
        fun h ↦ hrc_ni (up_left_mem inner le_rfl (Nat.le_of_succ_le hj.1) h)⟩) heq
      rw [← hrc_def] at hj_le; omega
  refine List.IsLatticeWord.lt_of_prefix_notMem hlat hpre hnot ?_
  rw [← hrc_def] at hord
  rcases hord with hr | ⟨hr, hcol⟩
  · exact List.mem_append_left _
      (mem_flatMap.mpr ⟨r, mem_range.mpr hr, T.mem_rowReadingWord.mpr ⟨c, hc_ni, hc_o, rfl⟩⟩)
  · have hco : c < outer.rowLen rc.1 := hr ▸ mem_iff_lt_rowLen.mp hc_o
    exact List.mem_append_right _
      (mem_reverse.mpr (mem_map.mpr ⟨c, mem_range'_1.mpr ⟨hcol, by omega⟩, hr ▸ rfl⟩))

/-- In a lattice skew tableau, any cell carrying `j > i` lies strictly below
`T.rightmostCell i hi`. -/
theorem rightmostCell_fst_lt_of_lt (T : SkewSemistandardYoungTableau inner outer)
    (hlat : T.readingWord.IsLatticeWord) {i j : ℕ}
    (hi : 0 < T.content i) (_hij : i < j) {c : ℕ × ℕ} (hc : c ∈ outer.cells \ inner.cells)
    (hcv : T c.1 c.2 = j) : (T.rightmostCell i hi).1 < c.1 := by
  by_contra hle; rcases (not_lt.mp hle).eq_or_lt with hr | hr
  · have hcc : (T.rightmostCell i hi).2 < c.2 := by_contra fun hc' ↦ by
      have := T.row_weak_of_le (i := (T.rightmostCell i hi).1) (not_lt.mp hc')
        (msdiff.mp (T.rightmostCell_mem hi)).1
      rw [T.apply_rightmostCell hi, ← hr, hcv] at this; omega
    have := lt_bef T hlat hi hc (Or.inr ⟨hr, hcc⟩); omega
  · have := lt_bef T hlat hi hc (Or.inl hr); omega

/-- At each step of descending column extraction from a lattice skew tableau `T_top`, the
rightmost cell carrying `k` in `T` is a corner of `T`'s outer shape. -/
theorem isCorner_rightmostCell {outer_top : YoungDiagram}
    (T : SkewSemistandardYoungTableau inner outer)
    (T_top : SkewSemistandardYoungTableau inner outer_top)
    (hle : outer ≤ outer_top) (hagree : ∀ i j, (i, j) ∈ outer → T i j = T_top i j)
    (hlat : T.readingWord.IsLatticeWord) (hlat_top : T_top.readingWord.IsLatticeWord)
    {k : ℕ} (hk : 0 < T.content k)
    (hdel : ∀ d ∈ outer_top.cells \ outer.cells, k < T_top d.1 d.2 ∧
      ∀ c' ∈ outer_top.cells \ inner.cells, T_top c'.1 c'.2 = T_top d.1 d.2 → c'.2 ≤ d.2)
    (hgt : ∀ a, k < a → 0 < T.content a → T.content a < T_top.content a) :
    outer.IsCorner (T.rightmostCell k hk) := by
  set rc := T.rightmostCell k hk; obtain ⟨hrc_o, hrc_ni⟩ := msdiff.mp (T.rightmostCell_mem hk)
  have hrc_k : T rc.1 rc.2 = k := T.apply_rightmostCell hk
  have hni : ∀ {r' c'}, rc.1 ≤ r' → rc.2 ≤ c' → (r', c') ∉ inner :=
    fun hr hc h ↦ hrc_ni (up_left_mem inner hr hc h)
  refine (isCorner_def outer rc).mpr ⟨hrc_o, fun hr ↦ ?_, fun hb ↦ ?_⟩
  · have := lt_bef T hlat hk (msdiff.mpr ⟨hr, hni le_rfl (Nat.le_succ _)⟩)
      (Or.inr ⟨rfl, Nat.lt_succ_self _⟩)
    have := T.row_weak (i := rc.1) (lt_add_one rc.2) hr; omega
  · set a := T (rc.1 + 1) rc.2
    have hka : k < a := hrc_k ▸ T.col_strict (Nat.lt_succ_self rc.1) hrc_ni hb
    have ha_pos : 0 < T.content a := T.content_apply a ▸ card_pos.mpr
      ⟨(rc.1 + 1, rc.2), mem_filter.mpr ⟨msdiff.mpr ⟨hb, hni (Nat.le_succ _) le_rfl⟩, rfl⟩⟩
    obtain ⟨d, hd_mem, hd_eq⟩ : ∃ d ∈ outer_top.cells \ outer.cells, T_top d.1 d.2 = a := by
      by_contra hnone; push Not at hnone
      have hsub : (outer_top.cells \ inner.cells).filter (fun c ↦ T_top c.1 c.2 = a) ⊆
          (outer.cells \ inner.cells).filter (fun c ↦ T c.1 c.2 = a) := fun c hc ↦ by
        rw [mem_filter, msdiff] at hc
        have hco : c ∈ outer := by_contra fun hn ↦ hnone c (msdiff.mpr ⟨hc.1.1, hn⟩) hc.2
        exact mem_filter.mpr ⟨msdiff.mpr ⟨hco, hc.1.2⟩, (hagree c.1 c.2 hco).trans hc.2⟩
      have := hgt a hka ha_pos; rw [T.content_apply, T_top.content_apply] at this
      exact (card_le_card hsub).not_gt this
    obtain ⟨hd_top, hd_nout⟩ := msdiff.mp hd_mem
    have hk_top : 0 < T_top.content k := T_top.content_apply k ▸ card_pos.mpr ⟨rc,
      mem_filter.mpr ⟨msdiff.mpr ⟨hle hrc_o, hrc_ni⟩, (hagree rc.1 rc.2 hrc_o).symm.trans hrc_k⟩⟩
    have hrc_top : rc = T_top.rightmostCell k hk_top :=
      rightmostCell_eq_of_le T T_top hle hagree hk hk_top fun c hc _ ↦ by
        have := (hdel c hc).1; omega
    have hd_cells := msdiff.mpr ⟨hd_top, fun h ↦ hd_nout (T.le h)⟩
    have hb_top := msdiff.mpr ⟨hle hb, hni (Nat.le_succ _) le_rfl⟩
    have hdc :=
      (hdel d hd_mem).2 (rc.1 + 1, rc.2) hb_top ((hagree (rc.1 + 1) rc.2 hb).symm.trans hd_eq.symm)
    have hnot_le : rc.1 < d.1 := by_contra fun hle_r ↦ by
      have hord : d.1 < rc.1 ∨ d.1 = rc.1 ∧ rc.2 < d.2 := (not_lt.mp hle_r).lt_or_eq.imp_right
        fun hdeq ↦ ⟨hdeq, lt_of_le_of_ne hdc fun heq ↦ hd_nout
          ((Prod.ext hdeq heq.symm : d = rc) ▸ hrc_o)⟩
      have := lt_bef T_top hlat_top hk_top hd_cells (hrc_top ▸ hord)
      have := (hdel d hd_mem).1; omega
    have hle_r : d.1 ≤ rc.1 + 1 := by_contra fun hgt_r ↦ by
      have := T_top.col_lt_of_row_lt_of_eq hb_top hd_cells (not_le.mp hgt_r)
        ((hagree (rc.1 + 1) rc.2 hb).symm.trans hd_eq.symm); omega
    have hdc_lt : rc.2 < d.2 := lt_of_le_of_ne hdc fun heq ↦
      hd_nout ((Prod.ext (by omega : d.1 = rc.1 + 1) heq.symm : d = (rc.1 + 1, rc.2)) ▸ hb)
    have h21_out : (rc.1, rc.2 + 1) ∈ outer_top := up_left_mem outer_top (by omega) hdc_lt hd_top
    have := lt_bef T_top hlat_top hk_top (msdiff.mpr ⟨h21_out, hni le_rfl (Nat.le_succ _)⟩)
      (hrc_top ▸ Or.inr ⟨rfl, Nat.lt_succ_self _⟩)
    have := T_top.row_weak (by omega : rc.2 < rc.2 + 1) h21_out
    have := (hagree rc.1 rc.2 hrc_o).symm.trans hrc_k; omega
end TauCeti.SkewSemistandardYoungTableau

/-! ### 2. Two-Column Bumping Comparison Theorem -/

namespace Plactic
section TwoColumnComparison
variable {α : Type*} [LinearOrder α]
open List (sortedLT_iff_pairwise pairwise_cons pairwise_iff_getElem length_take length_cons
  length_nil take_succ_cons getElem_take getElem_cons_succ getElem_cons_zero getD_eq_getElem
  getD_cons_zero getD_cons_succ mem_cons mem_append mem_singleton mem_iff_getElem foldl_cons
  getElem_set_ne getElem_set_self take_take append_assoc range'_succ getElem_append_left
  getElem_append_right mem_cons_self sortedLT_nil)
open Nat (lt_of_succ_lt_succ le_of_succ_le_succ succ_lt_succ succ_le_succ lt_succ_iff)
open Finset (Ico mem_Ico exists_max_image)

/-- The `(row, col)` coordinates of the cell added by column-inserting `x` into `C`. -/
def colInsertColsCell (x : α) (C : List (List α)) : ℕ × ℕ :=
  ((C.getD (colInsertColsIndex x C) []).length, colInsertColsIndex x C)

/-- Definitional unfolding of `Plactic.colInsertColsCell`. -/
theorem colInsertColsCell_def (x : α) (C : List (List α)) : colInsertColsCell x C =
    ((C.getD (colInsertColsIndex x C) []).length, colInsertColsIndex x C) := by rfl

@[simp, grind =] theorem colInsertColsCell_nil (x : α) :
    colInsertColsCell x ([] : List (List α)) = (0, 0) := by simp [colInsertColsCell]

@[simp, grind =] theorem colInsertColsCell_fst (x : α) (C : List (List α)) :
    (colInsertColsCell x C).1 = (C.getD (colInsertColsIndex x C) []).length := by rfl

@[simp, grind =] theorem colInsertColsCell_snd (x : α) (C : List (List α)) :
    (colInsertColsCell x C).2 = colInsertColsIndex x C := by rfl

/-- `Plactic.colInsertCell` on row tableaux agrees with `Plactic.colInsertColsCell` on transposed
column tableaux. -/
theorem colInsertCell_eq_colInsertColsCell (x : α) (T : List (List α)) :
    colInsertCell x T = colInsertColsCell x (transposeTableau T) := by
  rw [colInsertCell_def, colInsertColsCell_def]

private abbrev cCC (x : α) (C : List (List α)) := colInsertColsCell x C

private abbrev insC (w : List α) (C : List (List α)) := w.foldl (fun D x ↦ colInsertCols x D) C

private theorem insC_cons (x : α) (xs : List α) (C : List (List α)) :
    insC (x :: xs) C = insC xs (colInsertCols x C) := rfl

private theorem insC_append (u v : List α) (C : List (List α)) :
    insC (u ++ v) C = insC v (insC u C) := List.foldl_append

private def bIdx (x : α) : List α → ℕ
  | [] => 0 | z :: zs => if x ≤ z then 0 else bIdx x zs + 1

private theorem bSpec (x : α) (col : List α) :
    ((colBump x col).2 = none → bIdx x col = col.length ∧ (colBump x col).1 = col ++ [x]) ∧
    (∀ y, (colBump x col).2 = some y → ∃ hlt : bIdx x col < col.length,
      (colBump x col).1 = col.set (bIdx x col) x ∧ col[bIdx x col]'hlt = y ∧ x ≤ y) ∧
    (∀ j, j < bIdx x col → (hj : j < col.length) → col[j]'hj < x) := by
  induction col with
  | nil => exact ⟨fun _ ↦ ⟨rfl, rfl⟩, by simp [colBump_nil], by simp [bIdx]⟩
  | cons z zs ih =>
    by_cases hxz : x ≤ z
    · refine ⟨by simp [colBump_cons_of_le zs hxz], fun y hy ↦ ?_, by simp [bIdx, hxz]⟩
      rw [colBump_cons_of_le zs hxz] at hy; cases hy; simp [bIdx, hxz, colBump_cons_of_le zs hxz]
    · have hzx := lt_of_not_ge hxz; refine ⟨fun hn ↦ ?_, fun y hy ↦ ?_, fun j hj hjl ↦ ?_⟩
      · rw [colBump_cons_of_lt zs hzx] at hn; obtain ⟨h1, h2⟩ := ih.1 hn
        simp [bIdx, hxz, colBump_cons_of_lt zs hzx, h1, h2]
      · rw [colBump_cons_of_lt zs hzx] at hy; obtain ⟨hlt, h1, h2, h3⟩ := ih.2.1 y hy
        exact ⟨by simp [bIdx, hxz, hlt], by simp [bIdx, hxz, colBump_cons_of_lt zs hzx, h1],
          by simp [bIdx, hxz, h2], h3⟩
      · simp only [bIdx, hxz, ↓reduceIte] at hj
        cases j with | zero => exact hzx | succ j' =>
          exact ih.2.2 j' (lt_of_succ_lt_succ hj) (lt_of_succ_lt_succ hjl)

private theorem lt_bIdx {u : α} {col : List α} {r : ℕ} (hr : r < col.length)
    (h : ∀ j ≤ r, (hj : j < col.length) → col[j]'hj < u) : r < bIdx u col := by
  induction col generalizing r with | nil => exact absurd hr (Nat.not_lt_zero _) | cons z zs ih =>
    have hnu : ¬ u ≤ z := not_le.mpr (h 0 (Nat.zero_le r) (Nat.zero_lt_succ _))
    cases r with | zero => simp [bIdx, hnu] | succ r' =>
      simp only [bIdx, hnu, ↓reduceIte]
      exact succ_lt_succ (ih (lt_of_succ_lt_succ hr) fun j hj hjl ↦
        h (j + 1) (succ_le_succ hj) (succ_lt_succ hjl))

private def cP : List α → List α → List α × List α × List ℕ
  | [], col => (col, [], [])
  | x :: xs, col => let b := colBump x col; let r := cP xs b.1
    (r.1, b.2.elim r.2.1 (· :: r.2.1), bIdx x col :: r.2.2)

private theorem insC_cc (w col : List α) (cols : List (List α)) :
    insC w (col :: cols) = (cP w col).1 :: insC (cP w col).2.1 cols := by
  induction w generalizing col cols with | nil => rfl | cons x _ ih =>
    cases hb : (colBump x col).2 <;>
      simp [insC, colInsertCols_cons_of_eq_none, colInsertCols_cons_of_eq_some, hb, ih, cP]

private theorem pLt {l : List α} (hl : l.SortedLT) {i j : ℕ} (hi : i < l.length)
    (hj : j < l.length) (hij : i < j) : l[i] < l[j] :=
  (pairwise_iff_getElem.mp hl.pairwise) i j hi hj hij

private theorem pLe {l : List α} (hl : l.SortedLT) {i j : ℕ} (hi : i < l.length)
    (hj : j < l.length) (hij : i ≤ j) : l[i] ≤ l[j] :=
  hij.eq_or_lt.elim (fun h ↦ h ▸ le_rfl) fun h ↦ (pLt hl hi hj h).le

private theorem pTk {l : List α} (hl : l.SortedLT) (n : ℕ) : (l.take n).SortedLT :=
  sortedLT_iff_pairwise.mpr (hl.pairwise.sublist (List.take_sublist n l))

private theorem pAdd {l : List ℕ} (hl : l.SortedLT) {a b : ℕ} (hab : a ≤ b) (hb : b < l.length) :
    l[a]'(hab.trans_lt hb) + (b - a) ≤ l[b]'hb := by
  induction b with | zero => obtain rfl := Nat.le_zero.mp hab; simp | succ b ih =>
    rcases hab.eq_or_lt with rfl | hlt; · simp
    · have := pLt hl (by omega) hb (Nat.lt_succ_self b); have := ih (lt_succ_iff.mp hlt) (by omega)
      omega

private theorem cPLt {w col : List α} (hw : w.SortedLT) (h : ∀ x ∈ w, ∀ z ∈ col, z < x) :
    cP w col = (col ++ w, [], List.range' col.length w.length) := by
  induction w generalizing col with | nil => simp [cP] | cons x _ ih =>
    have hn := (colBump_snd_eq_none_iff x col).mpr (h x mem_cons_self)
    obtain ⟨hidx, hfst⟩ := (bSpec x col).1 hn; rw [sortedLT_iff_pairwise, pairwise_cons] at hw
    have hr := ih (sortedLT_iff_pairwise.mpr hw.2) fun u hu z hz ↦ (mem_append.mp hz).elim
      (h u (List.mem_cons_of_mem x hu) z) fun hzx ↦ (mem_singleton.mp hzx) ▸ hw.1 u hu
    simp only [cP, hn, Option.elim_none, hidx, hfst, hr]
    exact Prod.ext (by simp [append_assoc]) (Prod.ext rfl (by simp [range'_succ]))

private theorem cConsLt {w col : List α} (cols : List (List α)) (hw : w.SortedLT)
    (h : ∀ x ∈ w, ∀ z ∈ col, z < x) {m : ℕ} (hm : m < w.length) :
    cCC w[m] (insC (w.take m) (col :: cols)) = (col.length + m, 0) := by
  rw [insC_cc, cPLt (pTk hw m) fun x hx ↦ h x (List.mem_of_mem_take hx), insC]
  have hall : ∀ z ∈ col ++ w.take m, z < w[m] := fun z hz ↦ (mem_append.mp hz).elim
    (h w[m] (List.getElem_mem hm) z) fun hzt ↦ by
      obtain ⟨j, hj, rfl⟩ := mem_iff_getElem.mp hzt; rw [getElem_take]; rw [length_take] at hj
      exact pLt hw (by omega) hm (by omega)
  simp [cCC, colInsertColsCell, colInsertColsIndex_cons_of_eq_none cols
    ((colBump_snd_eq_none_iff _ _).mpr hall), length_take, Nat.min_eq_left hm.le]

private structure PI (w col : List α) (r : List α × List α × List ℕ) : Prop where
  c1S : r.1.SortedLT
  bS : r.2.1.SortedLT
  rS : r.2.2.SortedLT
  bLe : r.2.1.length ≤ w.length
  rLen : r.2.2.length = w.length
  c1Len : r.1.length = col.length + (w.length - r.2.1.length)
  rLt : ∀ m, m < r.2.1.length → r.2.2.getD m 0 < col.length
  bGet : ∀ m (hm : m < r.2.1.length), r.2.1[m]'hm = col[r.2.2.getD m 0]'(rLt m hm)
  leB : ∀ m (hm : m < r.2.1.length), w[m]'(hm.trans_le bLe) ≤ r.2.1[m]'hm
  c1B : ∀ m (hm : m < r.2.1.length),
    r.1[r.2.2.getD m 0]'(by have := rLt m hm; have := c1Len; omega) = w[m]'(hm.trans_le bLe)
  c1A : ∀ m (hm₁ : r.2.1.length ≤ m) (hm₂ : m < w.length),
    r.1[col.length + (m - r.2.1.length)]'(by have := c1Len; omega) = w[m]'hm₂
  c1U : ∀ j (hj : j < col.length), (∀ m, m < r.2.1.length → j ≠ r.2.2.getD m 0) →
    r.1[j]'(by have := c1Len; omega) = col[j]'hj
  tkLen : (cP (w.take r.2.1.length) col).1.length = col.length
  tkEq : (cP (w.take r.2.1.length) col).2.1 = r.2.1
  cell : ∀ (cols : List (List α)) m (hm : m < w.length),
    cCC w[m] (insC (w.take m) (col :: cols)) = if hmk : m < r.2.1.length then
      let c := cCC (r.2.1[m]'hmk) (insC (r.2.1.take m) cols); (c.1, c.2 + 1)
    else (col.length + (m - r.2.1.length), 0)

private theorem rLtD {w col : List α} {r} (h : PI w col r) {a b : ℕ}
    (hab : a < b) (hb : b < r.2.2.length) : r.2.2.getD a 0 < r.2.2.getD b 0 := by
  rw [getD_eq_getElem _ _ (hab.trans hb), getD_eq_getElem _ _ hb]
  exact pLt h.rS (hab.trans hb) hb hab

private theorem mkPI {w col : List α} (hw : w.SortedLT) (hcol : col.SortedLT) :
    PI w col (cP w col) := by
  induction w generalizing col with
  | nil => exact ⟨hcol, sortedLT_nil, sortedLT_nil, le_rfl, rfl, rfl, by simp [cP], by simp [cP],
      by simp [cP], by simp [cP], by simp [cP], fun _ _ _ ↦ rfl, rfl, rfl, by simp⟩
  | cons x xs ih =>
    have hw_pw := pairwise_cons.mp (sortedLT_iff_pairwise.mp hw)
    cases hb : (colBump x col).2 with
    | none =>
      have hall := (colBump_snd_eq_none_iff x col).mp hb
      have hx_all : ∀ u ∈ x :: xs, ∀ z ∈ col, z < u := fun u hu z hz ↦
        (mem_cons.mp hu).elim (· ▸ hall z hz) fun hux ↦ (hall z hz).trans (hw_pw.1 u hux)
      rw [cPLt hw hx_all]; refine ⟨sortedLT_iff_pairwise.mpr (List.pairwise_append.mpr
          ⟨hcol.pairwise, hw.pairwise, fun a ha b hb' ↦ hx_all b hb' a ha⟩), sortedLT_nil,
        sortedLT_iff_pairwise.mpr List.pairwise_lt_range', by simp, by simp, by simp, by simp,
        by simp, by simp, by simp, fun m hm₁ _ ↦ by
          simp only [length_nil, Nat.sub_zero] at hm₁ ⊢
          rw [getElem_append_right (by omega)]; congr 1; omega,
        fun r hr _ ↦ getElem_append_left hr, by simp [cP], by simp [cP],
        fun cols m hm ↦ by rw [cConsLt cols hw hx_all hm]; simp⟩
    | some y =>
      obtain ⟨r_lt, hfst, hget, hxy⟩ := (bSpec x col).2.1 y hb
      let b := colBump x col; let P := cP xs b.1
      have ih_xs : PI xs b.1 P := ih (sortedLT_iff_pairwise.mpr hw_pw.2) (sortedLT_colBump x hcol)
      have hb_len : b.1.length = col.length := by simp [b, hfst]
      have hrr : ∀ m < xs.length, bIdx x col < P.2.2.getD m 0 := fun m hm ↦ by
        obtain ⟨u, us, hxs⟩ :=
          List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos (Nat.zero_lt_of_lt hm))
        have hig : bIdx x col < bIdx u b.1 := lt_bIdx (hb_len ▸ r_lt) fun j hj hjl ↦ by
          have hxu := hw_pw.1 u (hxs ▸ mem_cons_self); simp only [b, hfst] at hjl ⊢
          rcases lt_or_eq_of_le hj with hjr | rfl
          · rw [getElem_set_ne hjr.ne.symm]
            exact ((bSpec x col).2.2 j hjr (by simpa using hjl)).trans hxu
          · rw [getElem_set_self]; exact hxu
        have h0 : bIdx x col < (cP (u :: us) b.1).2.2.getD 0 0 := by
          cases hbu : (colBump u b.1).2 <;> simp [cP, hbu, hig]
        have he : P.2.2 = (cP (u :: us) b.1).2.2 := by simp [P, hxs]
        rcases Nat.eq_zero_or_pos m with rfl | hp; · rwa [he]
        · rw [← he] at h0; exact h0.trans (rLtD ih_xs hp (ih_xs.rLen ▸ hm))
      have hbg : ∀ k (hk : k < b.1.length), bIdx x col < k → b.1[k]'hk = col[k]'(by omega) :=
        fun k _ hrk ↦ by simp only [b, hfst]; rw [getElem_set_ne hrk.ne]
      have hrows_s : (bIdx x col :: P.2.2).SortedLT := sortedLT_iff_pairwise.mpr <|
        pairwise_cons.mpr ⟨fun a ha ↦ by
          obtain ⟨m, hm, rfl⟩ := mem_iff_getElem.mp ha
          have := hrr m (ih_xs.rLen ▸ hm); rwa [getD_eq_getElem _ _ hm] at this, ih_xs.rS.pairwise⟩
      have hbumped_s : (y :: P.2.1).SortedLT := sortedLT_iff_pairwise.mpr <|
        pairwise_cons.mpr ⟨fun a ha ↦ by
          obtain ⟨m, hm, rfl⟩ := mem_iff_getElem.mp ha; rw [ih_xs.bGet m hm]
          have hrm := hrr m (hm.trans_le ih_xs.bLe); rw [hbg _ (ih_xs.rLt m hm) hrm, ← hget]
          exact pLt hcol r_lt ((ih_xs.rLt m hm).trans_eq hb_len) hrm, ih_xs.bS.pairwise⟩
      have hpass : cP (x :: xs) col = (P.1, y :: P.2.1, bIdx x col :: P.2.2) := by
        simp [cP, b, P, hb]
      rw [hpass]; refine ⟨ih_xs.c1S, hbumped_s, hrows_s, succ_le_succ ih_xs.bLe,
        congrArg (· + 1) ih_xs.rLen,
        by rw [ih_xs.c1Len, hb_len, length_cons, length_cons, Nat.succ_sub_succ],
        (fun m hm ↦ by
          cases m with
          | zero => exact r_lt
          | succ m' => exact (ih_xs.rLt m' (lt_of_succ_lt_succ hm)).trans_le hb_len.le),
        (fun m hm ↦ by
          cases m with
          | zero => exact hget.symm
          | succ m' =>
            have hm' := lt_of_succ_lt_succ hm; simp only [getElem_cons_succ, getD_cons_succ]
            rw [ih_xs.bGet m' hm', hbg _ (ih_xs.rLt m' hm') (hrr m' (hm'.trans_le ih_xs.bLe))]),
        (fun m hm ↦ by
          cases m with
          | zero => exact hxy
          | succ m' => exact ih_xs.leB m' (lt_of_succ_lt_succ hm)),
        (fun m hm ↦ by
          cases m with
          | zero =>
            simpa [b, hfst] using ih_xs.c1U (bIdx x col) (by omega)
              fun t ht ↦ (hrr t (ht.trans_le ih_xs.bLe)).ne
          | succ m' => exact ih_xs.c1B m' (lt_of_succ_lt_succ hm)),
        (fun m hm₁ hm₂ ↦ by
          cases m with
          | zero => simp at hm₁
          | succ m' =>
            simpa [hb_len] using ih_xs.c1A m' (le_of_succ_le_succ hm₁) (lt_of_succ_lt_succ hm₂)),
        (fun r' hr' hne ↦ by
          have hr'r : r' ≠ bIdx x col := by simpa using hne 0 (by simp)
          simpa [b, hfst, getElem_set_ne hr'r.symm] using ih_xs.c1U r' (by omega)
            fun m hm ↦ by simpa using hne (m + 1) (succ_lt_succ hm)),
        by simp [take_succ_cons, cP, b, hb, hb_len, ih_xs.tkLen],
        by simp [take_succ_cons, cP, b, hb, ih_xs.tkEq], fun cols m hm ↦ by
          cases m with
          | zero => simp [cCC, colInsertColsCell, colInsertColsIndex_cons_of_eq_some cols hb]
          | succ t =>
            have htake : insC ((x :: xs).take (t + 1)) (col :: cols) =
                insC (xs.take t) (b.1 :: colInsertCols y cols) := by
              rw [take_succ_cons, insC, foldl_cons, colInsertCols_cons_of_eq_some cols hb]
            have hcell := ih_xs.cell (colInsertCols y cols) t (lt_of_succ_lt_succ hm)
            rw [htake]; dsimp only; by_cases htk : t < P.2.1.length
            · rw [dite_eq_left htk] at hcell
              rw [dite_eq_left (show t + 1 < (y :: P.2.1).length by simp [htk])]
              simpa [take_succ_cons, insC] using hcell
            · rw [dite_eq_right (show ¬ t + 1 < (y :: P.2.1).length by simp [htk])]
              rw [dite_eq_right htk] at hcell; simpa [hb_len] using hcell⟩

private theorem isTableauRows_foldl_colInsert {T : List (List α)} (hT : T.IsTableauRows)
    (w : List α) : (w.foldl (fun V x ↦ colInsert x V) T).IsTableauRows := by
  induction w generalizing T with | nil => exact hT | cons x _ ih => exact ih (hT.colInsert x)

private theorem isTabC_insC {C : List (List α)} (hC : C.IsTableauCols) (w : List α) :
    (insC w C).IsTableauCols := by
  induction w generalizing C with | nil => exact hC | cons x _ ih => exact ih (hC.colInsertCols x)

private theorem lenLe (w : List α) (D : List (List α)) (c : ℕ) :
    (D.getD c []).length ≤ ((insC w D).getD c []).length := by
  induction w generalizing D with
  | nil => exact le_rfl | cons y _ ih => exact (length_getD_le_colInsertCols y D c).trans (ih _)

private theorem lenAdd (v : List α) (D₀ : List (List α)) (c : ℕ) :
    ((insC v D₀).getD c []).length ≤ (D₀.getD c []).length + v.length := by
  induction v generalizing D₀ with | nil => simp | cons x _ ih =>
    rw [insC_cons, length_cons]; have h1 := ih (colInsertCols x D₀)
    rw [length_getD_colInsertCols] at h1; split_ifs at h1 <;> omega

private theorem lenTk (u : List α) (D : List (List α)) {k i : ℕ} (hki : k ≤ i) (c : ℕ) :
    ((insC (u.take i) D).getD c []).length ≤
      ((insC (u.take k) D).getD c []).length + (i - k) := by
  rw [show u.take i = u.take k ++ (u.drop k).take (i - k) by
      simpa [Nat.add_sub_of_le hki] using List.take_add (l := u) (i := k) (j := i - k), insC_append]
  exact (lenAdd _ _ c).trans (by have := List.length_take_le (i - k) (u.drop k); omega)

private theorem lenLeL (u : List α) (D₀ : List (List α)) (L : ℕ)
    (hD₀ : ∀ c, (D₀.getD c []).length ≤ L)
    (hstep : ∀ m (hm : m < u.length), (cCC u[m] (insC (u.take m) D₀)).1 < L) (c : ℕ) :
    ((insC u D₀).getD c []).length ≤ L := by
  induction u using List.reverseRecOn with | nil => exact hD₀ c | append_singleton u' a ih =>
    have ih' := ih fun m hm ↦ by
      have hsm := hstep m (by simp; omega)
      rwa [List.take_append_of_le_length hm.le, getElem_append_left hm] at hsm
    have ha := hstep u'.length (by simp)
    simp only [getElem_append_right le_rfl, Nat.sub_self, getElem_cons_zero,
      show (u' ++ [a]).take u'.length = u' by simp] at ha
    rw [insC, List.foldl_concat, length_getD_colInsertCols]
    split_ifs with hc <;> [exact hc ▸ ha; exact ih']

private theorem lenLe0 {C : List (List α)} (hC : C.IsTableauCols) (j : ℕ) :
    (C.getD j []).length ≤ (C.getD 0 []).length := by
  induction j with
  | zero => exact le_rfl | succ j ih => exact (hC.isColLeft_getD j).length_le.trans ih

private theorem rSelf {xs ys : List α} {r} (hinv : PI xs ys r) {k : ℕ} (hk : k ≤ xs.length)
    (hlt : ∀ s < k, r.2.2.getD s 0 < k) {t : ℕ} (ht : t < k) : r.2.2.getD t 0 = t := by
  have hk_l := hk.trans_eq hinv.rLen.symm; have htl := ht.trans_le hk_l
  rw [getD_eq_getElem _ _ htl]; have := pAdd hinv.rS (Nat.zero_le t) htl
  have := pAdd hinv.rS (show t ≤ k - 1 by omega) (by omega : k - 1 < r.2.2.length)
  have hlt1 := hlt (k - 1) (by omega); rw [getD_eq_getElem _ _ (by omega)] at hlt1; omega

private theorem insNil {w : List α} (hw : w.SortedLT) (hne : w ≠ []) :
    insC w [] = [w] ∧ ∀ m (hm : m < w.length), cCC w[m] (insC (w.take m) []) = (m, 0) := by
  cases w with | nil => exact absurd rfl hne | cons y ys =>
    have hw_pw := pairwise_cons.mp (sortedLT_iff_pairwise.mp hw)
    have hys := sortedLT_iff_pairwise.mpr hw_pw.2
    have hall : ∀ u ∈ ys, ∀ z ∈ ([y] : List α), z < u :=
      fun u hu z hz ↦ (mem_singleton.mp hz) ▸ hw_pw.1 u hu
    refine ⟨by rw [insC_cons, colInsertCols_nil, insC_cc, cPLt hys hall]; simp, fun m hm ↦ ?_⟩
    cases m with | zero => simp [cCC] | succ m' =>
      rw [take_succ_cons, insC_cons, colInsertCols_nil]
      simpa [Nat.add_comm] using cConsLt ([] : List (List α)) hys hall (lt_of_succ_lt_succ hm)

private theorem pBump {ys xs col : List α} (hys : ys.SortedLT) (hxs : xs.SortedLT)
    (hcol : col.SortedLT) {i : ℕ} (hiy : i < ys.length) (hix : i < xs.length)
    (hle : ∀ m (hmy : m < ys.length) (hmx : m < xs.length), m ≤ i → xs[m] ≤ ys[m]) :
    ∃ hkx : i < (cP xs (cP ys col).1).2.1.length,
      (∀ t ≤ i, (cP xs (cP ys col).1).2.2.getD t 0 ≤
        if t < (cP ys col).2.1.length then (cP ys col).2.2.getD t 0
        else col.length + (t - (cP ys col).2.1.length)) ∧
      (∀ m (hm : m < (cP ys col).2.1.length) (hmi : m ≤ i),
        (cP xs (cP ys col).1).2.1[m]'(hmi.trans_lt hkx) ≤ (cP ys col).2.1[m]'hm) := by
  let py := cP ys col; let px := cP xs py.1
  have hyI : PI ys col py := mkPI hys hcol; have hxI : PI xs py.1 px := mkPI hxs hyI.c1S
  let tgt : ℕ → ℕ := fun m ↦
    if m < py.2.1.length then py.2.2.getD m 0 else col.length + (m - py.2.1.length)
  have htgt_lt : ∀ m < ys.length, tgt m < py.1.length := fun m hm ↦ by
    dsimp only [tgt]; split_ifs with hmk
    · exact (hyI.rLt m hmk).trans_le (hyI.c1Len ▸ Nat.le_add_right _ _)
    · rw [hyI.c1Len]; omega
  have htgt_m : ∀ {a b}, a < b → b < ys.length → tgt a < tgt b := fun {a b} hab hb ↦ by
    dsimp only [tgt]; split_ifs with ha _
    · exact rLtD hyI hab (hyI.rLen ▸ hb)
    · exact (hyI.rLt a ha).trans_le (Nat.le_add_right _ _)
    · omega
    · omega
  have hcol₁ : ∀ m (hm : m < ys.length), py.1[tgt m]'(htgt_lt m hm) = ys[m]'hm := fun m hm ↦ by
    dsimp only [tgt]; split_ifs with hmk; exacts [hyI.c1B m hmk, hyI.c1A m (not_lt.mp hmk) hm]
  have hqt : ∀ t (htx : t < px.2.1.length), t ≤ i → px.2.2.getD t 0 ≤ tgt t := fun t ↦ by
    induction t using Nat.strong_induction_on with | _ t iht =>
      intro htx hti; by_contra hgt; rw [not_le] at hgt
      have hnot : ∀ s, s < px.2.1.length → tgt t ≠ px.2.2.getD s 0 := fun s hs hts ↦ by
        rcases lt_trichotomy s t with hst | rfl | hts'
        · have := iht s hst (hst.trans htx) (hst.le.trans hti)
          have := htgt_m hst (hti.trans_lt hiy); omega
        · exact hgt.ne hts
        · have := rLtD hxI hts' (hxI.rLen ▸ hs.trans_le hxI.bLe); omega
      have ht_ys := hti.trans_lt hiy
      have hlt := pLt hxI.c1S (by have := hxI.c1Len; have := htgt_lt t ht_ys; omega)
        (by have := hxI.c1Len; have := hxI.rLt t htx; omega) hgt
      rw [hxI.c1U (tgt t) (htgt_lt t ht_ys) hnot, hcol₁ t ht_ys, hxI.c1B t htx] at hlt
      exact absurd (hle t ht_ys (hti.trans_lt hix) hti) (not_le.mpr hlt)
  have hkx : i < px.2.1.length := by
    by_contra hle_kx; rw [not_lt] at hle_kx
    have hnot : ∀ s, s < px.2.1.length → tgt px.2.1.length ≠ px.2.2.getD s 0 := fun s hs _ ↦ by
      have := hqt s hs (hs.le.trans hle_kx); have := htgt_m hs (hle_kx.trans_lt hiy); omega
    have hkx_ys := hle_kx.trans_lt hiy; have hkx_xs := hle_kx.trans_lt hix
    have hlt := pLt hxI.c1S (by have := hxI.c1Len; have := htgt_lt _ hkx_ys; omega)
      (by have := hxI.c1Len; omega) (htgt_lt _ hkx_ys)
    have happ := hxI.c1A px.2.1.length le_rfl hkx_xs; simp only [Nat.sub_self, Nat.add_zero] at happ
    rw [hxI.c1U (tgt _) (htgt_lt _ hkx_ys) hnot, hcol₁ _ hkx_ys, happ] at hlt
    exact absurd (hle _ hkx_ys hkx_xs hle_kx) (not_le.mpr hlt)
  refine ⟨hkx, fun t hti ↦ hqt t (hti.trans_lt hkx) hti, fun m hm_ky hm_i ↦ ?_⟩
  have hqm := hqt m (hm_i.trans_lt hkx) hm_i; dsimp only [tgt] at hqm
  rw [ite_eq_left (show m < py.2.1.length from hm_ky)] at hqm
  rw [hxI.bGet m (hm_i.trans_lt hkx), hyI.bGet m hm_ky]
  have hmy := hyI.rLt m hm_ky; have hml := hyI.c1Len; have h2 := hyI.leB m hm_ky
  rw [hyI.bGet m hm_ky] at h2
  exact (pLe hyI.c1S (by omega) (by omega) hqm).trans ((hyI.c1B m hm_ky).symm ▸ h2)

private theorem cCC_le_of_le {C₀ : List (List α)} (hC₀ : C₀.IsTableauCols) {ys xs : List α}
    (hys : ys.SortedLT) (hxs : xs.SortedLT) {i : ℕ} (hiy : i < ys.length) (hix : i < xs.length)
    (hle : ∀ m (hmy : m < ys.length) (hmx : m < xs.length), m ≤ i → xs[m] ≤ ys[m]) :
    (cCC xs[i] (insC (xs.take i) (insC ys C₀))).1 ≤
      (cCC ys[i] (insC (ys.take i) C₀)).1 ∧
    (cCC ys[i] (insC (ys.take i) C₀)).2 <
      (cCC xs[i] (insC (xs.take i) (insC ys C₀))).2 := by
  induction C₀ generalizing ys xs i with
  | nil =>
    obtain ⟨hC₁, hcy⟩ := insNil hys (List.ne_nil_of_length_pos (by omega))
    have hpn : cP ys ([] : List α) = (ys, [], List.range' 0 ys.length) :=
      cPLt hys fun _ _ _ hz ↦ nomatch hz
    obtain ⟨hkx, hqt, _⟩ := pBump hys hxs sortedLT_nil hiy hix hle
    let px := cP xs ys; have hxI : PI xs ys px := mkPI hxs hys
    have hkx' : i < px.2.1.length := by simpa [px, hpn] using hkx
    have hq_eq : ∀ t ≤ i, px.2.2.getD t 0 = t := fun t ht ↦ rSelf hxI (by omega)
      (fun s hs ↦ by have : px.2.2.getD s 0 ≤ s := by simpa [px, hpn] using hqt s (by omega)
                     omega) (Nat.lt_succ_of_le ht)
    have htake : px.2.1.take i = ys.take i := List.ext_getElem (by simp [hkx'.le, hiy.le])
      fun m hm₁ _ ↦ by have hmi : m < i := by rw [length_take] at hm₁; omega
                       rw [getElem_take, getElem_take, hxI.bGet m (hmi.trans hkx')]
                       congr 1; exact hq_eq m hmi.le
    have hbi : px.2.1[i]'hkx' = ys[i]'hiy := by rw [hxI.bGet i hkx']; congr 1; exact hq_eq i le_rfl
    have hcx := hxI.cell ([] : List (List α)) i hix; rw [dite_eq_left hkx'] at hcx
    rw [hC₁, hcx, htake, hbi, hcy i hiy]; exact ⟨le_rfl, Nat.zero_lt_one⟩
  | cons col cols ih =>
    let py := cP ys col; let px := cP xs py.1; let cols₁ := insC py.2.1 cols
    have hyI : PI ys col py := mkPI hys (hC₀.sortedLT col mem_cons_self)
    have hxI : PI xs py.1 px := mkPI hxs hyI.c1S
    obtain ⟨hkx, _, hxb_le⟩ := pBump hys hxs (hC₀.sortedLT col mem_cons_self) hiy hix hle
    have hkx' : i < px.2.1.length := hkx
    have hcy := hyI.cell cols i hiy; have hcx := hxI.cell cols₁ i hix
    rw [dite_eq_left hkx'] at hcx; dsimp only at hcx
    rw [insC_cc ys col cols, hcx, hcy]; by_cases hiky : i < py.2.1.length
    · rw [dite_eq_left hiky]
      have hih := ih hC₀.tail hyI.bS hxI.bS hiky hkx' fun m hmy _ hmi ↦ hxb_le m hmy hmi
      exact ⟨hih.1, succ_lt_succ hih.2⟩
    · rw [dite_eq_right hiky]; refine ⟨?_, Nat.zero_lt_succ _⟩; have hky_le := not_lt.mp hiky
      have hc1_len : ∀ c, (cols₁.getD c []).length ≤ col.length := fun c ↦ by
        have htab := isTabC_insC hC₀ (ys.take py.2.1.length); rw [insC_cc, hyI.tkEq] at htab
        simpa only [cols₁, getD_cons_succ, getD_cons_zero, hyI.tkLen] using lenLe0 htab (c + 1)
      have hxb_tk := hky_le.trans hkx'.le
      have hky_len := lenLeL (px.2.1.take py.2.1.length) cols₁ col.length hc1_len fun m hm ↦ by
        rw [length_take, Nat.min_eq_left hxb_tk] at hm
        have hih := ih hC₀.tail hyI.bS (pTk hxI.bS py.2.1.length) hm
          (by rw [length_take, Nat.min_eq_left hxb_tk]; exact hm) fun t hty _ htm ↦ by
            rw [getElem_take]; exact hxb_le t hty ((htm.trans hm.le).trans hky_le)
        simp only [take_take, Nat.min_eq_left hm.le, getElem_take] at hih ⊢
        let cy_m := cCC (py.2.1[m]'hm) (insC (py.2.1.take m) cols)
        refine hih.1.trans_lt (Nat.le_trans ?_ (hc1_len cy_m.2))
        have h1 : cols₁ = insC (py.2.1.drop (m + 1))
            (colInsertCols (py.2.1[m]'hm) (insC (py.2.1.take m) cols)) := by
          dsimp only [cols₁]
          conv_lhs => rw [← List.take_append_drop m py.2.1, List.drop_eq_getElem_cons hm,
            insC_append, insC_cons]
        have hd := h1 ▸ lenLe (py.2.1.drop (m + 1))
          (colInsertCols (py.2.1[m]'hm) (insC (py.2.1.take m) cols)) cy_m.2
        rwa [length_getD_colInsertCols, show cy_m.2 = colInsertColsIndex _ _ from rfl,
          ite_eq_left rfl] at hd
      exact (lenTk px.2.1 cols₁ hky_le _).trans (Nat.add_le_add (hky_len _) le_rfl)

/-- **Two-column bumping comparison (forward)**: if `ys` and `xs` are strictly increasing columns
inserted successively into a valid column tableau `C₀` (first `ys`, then `xs`), and `xs[m] ≤ ys[m]`
for all `m ≤ i`, then the insertion cell of `xs[i]` lies weakly above and strictly right of that
of `ys[i]`. -/
theorem colInsertColsCell_le_of_le {C₀ : List (List α)} (hC₀ : C₀.IsTableauCols)
    {ys xs : List α} (hys : ys.SortedLT) (hxs : xs.SortedLT) {i : ℕ}
    (hiy : i < ys.length) (hix : i < xs.length)
    (hle : ∀ m (hmy : m < ys.length) (hmx : m < xs.length), m ≤ i → xs[m] ≤ ys[m]) :
    let C₁ := ys.foldl (fun C y ↦ colInsertCols y C) C₀
    let cy := colInsertColsCell ys[i] ((ys.take i).foldl (fun C y ↦ colInsertCols y C) C₀)
    let cx := colInsertColsCell xs[i] ((xs.take i).foldl (fun C x ↦ colInsertCols x C) C₁)
    cx.1 ≤ cy.1 ∧ cy.2 < cx.2 :=
  cCC_le_of_le hC₀ hys hxs hiy hix hle

private theorem le_of_cCC_snd_lt {C₀ : List (List α)} (hC₀ : C₀.IsTableauCols) {ys xs : List α}
    (hys : ys.SortedLT) (hxs : xs.SortedLT) (hlen : ys.length ≤ xs.length) {i : ℕ}
    (hi : i < ys.length) (hlt : ∀ m (hmy : m < ys.length) (hmx : m < xs.length), i ≤ m →
      (cCC ys[m] (insC (ys.take m) C₀)).2 < (cCC xs[m] (insC (xs.take m) (insC ys C₀))).2) :
    xs[i] ≤ ys[i] := by
  induction C₀ generalizing ys xs i with
  | nil =>
    obtain ⟨hC₁, _⟩ := insNil hys (List.ne_nil_of_length_pos (by omega))
    let px := cP xs ys; have hxI : PI xs ys px := mkPI hxs hys
    have hlast := hlt (ys.length - 1) (by omega) (by omega) (by omega)
    rw [hC₁, hxI.cell ([] : List (List α)) (ys.length - 1) (by omega)] at hlast
    have hkx : ys.length ≤ px.2.1.length := by_contra fun hnkx ↦ by
      rw [dite_eq_right (by rw [not_le] at hnkx; omega)] at hlast; exact Nat.not_lt_zero _ hlast
    have hself := rSelf hxI hlen (fun s hs ↦ hxI.rLt s (hs.trans_le hkx)) hi
    have hget := hxI.bGet i (hi.trans_le hkx); simp_rw [hself] at hget
    exact (hxI.leB i (hi.trans_le hkx)).trans_eq hget
  | cons col cols ih =>
    let py := cP ys col; let px := cP xs py.1; let cols₁ := insC py.2.1 cols
    have hcol_s := hC₀.sortedLT col mem_cons_self
    have hyI : PI ys col py := mkPI hys hcol_s; have hxI : PI xs py.1 px := mkPI hxs hyI.c1S
    have hlast := hlt (ys.length - 1) (by omega) (by omega) (by omega)
    rw [insC_cc ys col cols, hxI.cell cols₁ (ys.length - 1) (by omega)] at hlast
    have hkx : ys.length ≤ px.2.1.length := by_contra fun hnkx ↦ by
      rw [dite_eq_right (by rw [not_le] at hnkx; omega)] at hlast; exact Nat.not_lt_zero _ hlast
    have htail : ∀ t < ys.length, px.2.2.getD t 0 ≤ col.length + (t - py.2.1.length) :=
      fun t htb ↦ by
        have hxr := hxI.rLen; have hlt_c := hxI.rLt (ys.length - 1) (by omega)
        have := pAdd hxI.rS (show t ≤ ys.length - 1 by omega)
          (by omega : ys.length - 1 < px.2.2.length)
        rw [hyI.c1Len, getD_eq_getElem _ _ (by omega)] at hlt_c
        rw [getD_eq_getElem _ _ (by omega)]; omega
    by_cases hiky : i < py.2.1.length
    · have hlt_col : ∀ m < py.2.1.length, px.2.2.getD m 0 < col.length := fun m hm ↦ by
        have hbl := hyI.bLe; have hxr := hxI.rLen
        by_cases hkyb : py.2.1.length < ys.length
        · have := rLtD hxI hm (by omega); have := htail py.2.1.length hkyb; omega
        · have := hxI.rLt m (hm.trans_le (hbl.trans hkx))
          rw [hyI.c1Len, show ys.length - py.2.1.length = 0 by omega] at this; omega
      have hxb_le : ∀ m (hmy : m < py.2.1.length), i ≤ m →
          px.2.1[m]'(Nat.lt_of_lt_of_le (hmy.trans_le hyI.bLe) hkx) ≤ py.2.1[m]'hmy :=
        fun m hmy him ↦ ih hC₀.tail hyI.bS hxI.bS (hyI.bLe.trans hkx) hmy fun t hty _ hmt ↦ by
          have htb := hty.trans_le hyI.bLe
          have hlt_t := hlt t htb (htb.trans_le hlen) (him.trans hmt)
          have hcy_t := hyI.cell cols t htb; have hcx_t := hxI.cell cols₁ t (htb.trans_le hlen)
          rw [dite_eq_left hty] at hcy_t; rw [dite_eq_left (htb.trans_le hkx)] at hcx_t
          rw [insC_cc ys col cols, hcx_t, hcy_t] at hlt_t; exact lt_of_succ_lt_succ hlt_t
      have hri_le : px.2.2.getD i 0 ≤ py.2.2.getD i 0 := by
        by_contra hgt_i; rw [not_le] at hgt_i
        let S := (Ico i py.2.1.length).filter fun m ↦ py.2.2.getD m 0 < px.2.2.getD m 0
        obtain ⟨m, hm_mem, hm_max⟩ := exists_max_image S id
          ⟨i, Finset.mem_filter.mpr ⟨mem_Ico.mpr ⟨le_rfl, hiky⟩, hgt_i⟩⟩
        obtain ⟨hm_ico, hgt⟩ := Finset.mem_filter.mp hm_mem; obtain ⟨him, hmy⟩ := mem_Ico.mp hm_ico
        have hnot : ∀ t < py.2.1.length, px.2.2.getD m 0 ≠ py.2.2.getD t 0 := fun t ht htm ↦ by
          have hyr := hyI.rLen; have hxr := hxI.rLen; have hbl := hyI.bLe
          rcases lt_trichotomy t m with htm' | rfl | hmt
          · have := rLtD hyI htm' (by omega); omega
          · exact hgt.ne' htm
          · have hle_t : px.2.2.getD t 0 ≤ py.2.2.getD t 0 := by_contra fun hlt_t ↦
              (hm_max t (Finset.mem_filter.mpr ⟨mem_Ico.mpr ⟨him.trans hmt.le, ht⟩,
                not_le.mp hlt_t⟩)).not_gt hmt
            have := rLtD hxI hmt (by omega); omega
        have hunt := hyI.c1U (px.2.2.getD m 0) (hlt_col m hmy) hnot
        have hcol_lt := pLt hcol_s (hyI.rLt m hmy) (hlt_col m hmy) hgt
        have hle_m := hxb_le m hmy him
        rw [hxI.bGet m ((hmy.trans_le hyI.bLe).trans_le hkx), hyI.bGet m hmy, hunt] at hle_m
        exact absurd hcol_lt (not_lt.mpr hle_m)
      have h1 := hlt_col i hiky; have h2 := hyI.rLt i hiky; have h3 := hyI.c1Len
      have hcol1_le := pLe hyI.c1S (by omega) (by omega) hri_le
      have hxi := hxI.leB i (hi.trans_le hkx); rw [hxI.bGet i (hi.trans_le hkx)] at hxi
      exact hxi.trans (hcol1_le.trans (hyI.c1B i hiky).le)
    · have hky_le := not_lt.mp hiky; have h1 := hxI.rLt i (hi.trans_le hkx); have h2 := hyI.c1Len
      have hcol1_le := pLe hyI.c1S h1 (by omega) (htail i hi)
      have hxi := hxI.leB i (hi.trans_le hkx); rw [hxI.bGet i (hi.trans_le hkx)] at hxi
      exact hxi.trans (hcol1_le.trans (hyI.c1A i hky_le hi).le)

/-- **Two-column bumping comparison (backward)**: if `ys` and `xs` are strictly increasing columns
with `ys.length ≤ xs.length` inserted successively into a valid column tableau `C₀` (first `ys`,
then `xs`), and every insertion cell of `xs[m]` for `i ≤ m < ys.length` lies strictly right of
that of `ys[m]`, then `xs[i] ≤ ys[i]`. -/
theorem le_of_colInsertColsCell_snd_lt {C₀ : List (List α)} (hC₀ : C₀.IsTableauCols)
    {ys xs : List α} (hys : ys.SortedLT) (hxs : xs.SortedLT) (hlen : ys.length ≤ xs.length)
    {i : ℕ} (hi : i < ys.length)
    (hlt : ∀ m (hmy : m < ys.length) (hmx : m < xs.length), i ≤ m →
      (colInsertColsCell ys[m] ((ys.take m).foldl (fun C y ↦ colInsertCols y C) C₀)).2 <
        (colInsertColsCell xs[m] ((xs.take m).foldl (fun C x ↦ colInsertCols x C)
          (ys.foldl (fun C y ↦ colInsertCols y C) C₀))).2) :
    xs[i] ≤ ys[i] :=
  le_of_cCC_snd_lt hC₀ hys hxs hlen hi hlt

private theorem tr_foldl_ins {T : List (List α)} (hT : T.IsTableauRows) (w : List α) :
    transposeTableau (w.foldl (fun V x ↦ colInsert x V) T) = insC w (transposeTableau T) := by
  induction w generalizing T with | nil => rfl | cons x _ ih =>
    rw [foldl_cons, insC_cons, ih (hT.colInsert x), transposeTableau_colInsert hT]

/-- **Two-column bumping comparison (forward, row tableaux)**: if `ys` and `xs` are strictly
increasing columns inserted successively into a valid row tableau `T₀` (first `ys`, then `xs`), and
`xs[m] ≤ ys[m]` for all `m ≤ i`, then the insertion cell of `xs[i]` lies weakly above and
strictly right of that of `ys[i]`. -/
theorem colInsertCell_le_of_le {T₀ : List (List α)} (hT₀ : T₀.IsTableauRows)
    {ys xs : List α} (hys : ys.SortedLT) (hxs : xs.SortedLT) {i : ℕ}
    (hiy : i < ys.length) (hix : i < xs.length)
    (hle : ∀ m (hmy : m < ys.length) (hmx : m < xs.length), m ≤ i → xs[m] ≤ ys[m]) :
    let T₁ := ys.foldl (fun T y ↦ colInsert y T) T₀
    let cy := colInsertCell ys[i] ((ys.take i).foldl (fun T y ↦ colInsert y T) T₀)
    let cx := colInsertCell xs[i] ((xs.take i).foldl (fun T x ↦ colInsert x T) T₁)
    cx.1 ≤ cy.1 ∧ cy.2 < cx.2 := by
  simpa only [colInsertCell_eq_colInsertColsCell, tr_foldl_ins hT₀,
    tr_foldl_ins (isTableauRows_foldl_colInsert hT₀ ys)] using
    colInsertColsCell_le_of_le (isTableauCols_transposeTableau hT₀) hys hxs hiy hix hle

/-- **Two-column bumping comparison (backward, row tableaux)**: if `ys` and `xs` are strictly
increasing columns with `ys.length ≤ xs.length` inserted successively into a valid row tableau
`T₀`, and every insertion cell of `xs[m]` for `i ≤ m < ys.length` lies strictly right of that
of `ys[m]`, then `xs[i] ≤ ys[i]`. -/
theorem le_of_colInsertCell_snd_lt {T₀ : List (List α)} (hT₀ : T₀.IsTableauRows)
    {ys xs : List α} (hys : ys.SortedLT) (hxs : xs.SortedLT) (hlen : ys.length ≤ xs.length)
    {i : ℕ} (hi : i < ys.length)
    (hlt : ∀ m (hmy : m < ys.length) (hmx : m < xs.length), i ≤ m →
      (colInsertCell ys[m] ((ys.take m).foldl (fun T y ↦ colInsert y T) T₀)).2 <
        (colInsertCell xs[m] ((xs.take m).foldl (fun T x ↦ colInsert x T)
          (ys.foldl (fun T y ↦ colInsert y T) T₀))).2) :
    xs[i] ≤ ys[i] := by
  refine le_of_colInsertColsCell_snd_lt (isTableauCols_transposeTableau hT₀) hys hxs hlen hi
    fun m hmy hmx him ↦ ?_
  simpa only [colInsertCell_eq_colInsertColsCell, tr_foldl_ins hT₀,
    tr_foldl_ins (isTableauRows_foldl_colInsert hT₀ ys)] using hlt m hmy hmx him
end TwoColumnComparison
end Plactic

