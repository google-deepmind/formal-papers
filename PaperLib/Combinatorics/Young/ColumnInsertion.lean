/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.Plactic.Basic
public import PaperLib.Combinatorics.Plactic.TableauEquiv
public import TauCeti.Combinatorics.Young.Corner
public import TauCeti.Combinatorics.Young.Kostka
public import TauCeti.Combinatorics.Young.LittlewoodRichardson.Basic
public import TauCeti.Combinatorics.Young.RobinsonSchensted

/-!
# Canonical Highest-Weight Tableaux, Reverse Lattice Words, and Schensted Column Insertion

Develops `YoungDiagram.canonicalRows`, `SemistandardYoungTableau.colWord`, Fulton's reverse
lattice word characterization (`YoungDiagram.insertionTableau_eq_canonicalRows_iff`), cell
tracking (`Plactic.colInsertColsIndex`, `Plactic.colInsertCell`), `Plactic.colInsertEquiv`, and
column-bumping monotonicity on `PaperLib.Combinatorics.Plactic`, under standard Lean axioms.

## References

* Ernesto Vallejo, Pedro David Sánchez Salazar, *On the computation of Kronecker coefficients I:
  column-row polytopes*, arXiv:2510.16278 (2025) (source licensed under CC BY 4.0).
-/

public section

/-! ### 1. Canonical Rows, Highest-Weight Tableaux, and Column Reading Words -/

namespace YoungDiagram
/-- Canonical highest-weight row list of `μ`, with `μ.rowLen i` copies of `i` in row `i`. -/
def canonicalRows (μ : YoungDiagram) : List (List ℕ) :=
  (List.range (μ.colLen 0)).map fun i ↦ List.replicate (μ.rowLen i) i

theorem canonicalRows_def (μ : YoungDiagram) : μ.canonicalRows =
    (List.range (μ.colLen 0)).map fun i ↦ List.replicate (μ.rowLen i) i := by rfl

@[simp] theorem length_canonicalRows (μ : YoungDiagram) :
    μ.canonicalRows.length = μ.colLen 0 := by simp [canonicalRows]

@[simp] theorem getD_getElem?_canonicalRows (μ : YoungDiagram) (i : ℕ) :
    μ.canonicalRows[i]?.getD [] = List.replicate (μ.rowLen i) i := by
  by_cases hi : i < μ.colLen 0
  · simp [canonicalRows, hi]
  · rw [List.getElem?_eq_none (by simp [canonicalRows]; omega),
      μ.rowLen_eq_zero_iff.mpr (Nat.le_of_not_lt hi)]; rfl

theorem getD_canonicalRows (μ : YoungDiagram) (i : ℕ) :
    μ.canonicalRows.getD i [] = List.replicate (μ.rowLen i) i := by simp

theorem length_getD_canonicalRows (μ : YoungDiagram) (i : ℕ) :
    (μ.canonicalRows.getD i []).length = μ.rowLen i := by simp
end YoungDiagram

namespace SemistandardYoungTableau
@[simp] theorem toRows_highestWeight (μ : YoungDiagram) :
    (highestWeight μ).toRows = μ.canonicalRows := by
  refine List.ext_getElem (by simp) fun i _ _ ↦ ?_; rw [getElem_toRows]
  refine List.ext_getElem (by simp [YoungDiagram.canonicalRows]) fun j hj₁ _ ↦ ?_
  simp only [List.length_ofFn] at hj₁
  simp [YoungDiagram.canonicalRows, μ.mem_iff_lt_rowLen.mpr hj₁]

theorem eq_highestWeight_iff_toRows_eq {μ : YoungDiagram} (T : SemistandardYoungTableau μ) :
    T = highestWeight μ ↔ T.toRows = μ.canonicalRows :=
  ⟨(· ▸ toRows_highestWeight μ), (toRows_injective <| ·.trans (toRows_highestWeight μ).symm)⟩
end SemistandardYoungTableau

namespace YoungDiagram
theorem isTableauRows_canonicalRows (μ : YoungDiagram) : μ.canonicalRows.IsTableauRows :=
  SemistandardYoungTableau.toRows_highestWeight μ ▸
    (SemistandardYoungTableau.highestWeight μ).isTableauRows_toRows

@[simp] theorem tableauShape_canonicalRows (μ : YoungDiagram) :
    μ.canonicalRows.tableauShape μ.isTableauRows_canonicalRows = μ := by
  simpa only [SemistandardYoungTableau.toRows_highestWeight] using
    (SemistandardYoungTableau.highestWeight μ).tableauShape_toRows

@[simp] theorem count_flatten_canonicalRows (μ : YoungDiagram) (v : ℕ) :
    μ.canonicalRows.flatten.count v = μ.rowLen v := by
  rw [← SemistandardYoungTableau.toRows_highestWeight,
    SemistandardYoungTableau.count_flatten_toRows, SemistandardYoungTableau.content_highestWeight]
end YoungDiagram

namespace SemistandardYoungTableau
/-- Column reading word of `T`, reading `Plactic.transposeTableau T.toRows` bottom-to-top. -/
def colWord {μ : YoungDiagram} (T : SemistandardYoungTableau μ) : List ℕ :=
  Plactic.colReadingWord (Plactic.transposeTableau T.toRows)

theorem colWord_def {μ : YoungDiagram} (T : SemistandardYoungTableau μ) :
    T.colWord = Plactic.colReadingWord (Plactic.transposeTableau T.toRows) := by rfl

private theorem colReadingWord_perm_flatten {α : Type*} (cols : List (List α)) :
    (Plactic.colReadingWord cols).Perm cols.flatten := by
  induction cols with | nil => simp | cons _ _ ih =>
    simpa [Plactic.colReadingWord_cons] using (List.reverse_perm _).append ih

theorem colWord_perm_flatten {μ : YoungDiagram} (T : SemistandardYoungTableau μ) :
    T.colWord.Perm T.toRows.flatten := (colReadingWord_perm_flatten _).trans
  (Plactic.flatten_transposeTableau_perm T.isTableauRows_toRows.sortedGE_map_length)

@[simp] theorem count_colWord {μ : YoungDiagram} (T : SemistandardYoungTableau μ) (a : ℕ) :
    T.colWord.count a = T.content a :=
  (T.colWord_perm_flatten.count_eq a).trans (T.count_flatten_toRows a)

@[simp] theorem length_colWord {μ : YoungDiagram} (T : SemistandardYoungTableau μ) :
    T.colWord.length = μ.card := T.colWord_perm_flatten.length_eq.trans T.length_flatten_toRows

theorem knuthEquiv_colWord_rowReadingWord {μ : YoungDiagram} (T : SemistandardYoungTableau μ) :
    Plactic.KnuthEquiv T.colWord (Plactic.rowReadingWord T.toRows) :=
  Plactic.knuthEquiv_colReadingWord_rowReadingWord T.isTableauRows_toRows
end SemistandardYoungTableau

namespace Plactic
open TauCeti
@[simp] theorem insertionTableau_colWord {μ : YoungDiagram} (T : SemistandardYoungTableau μ) :
    insertionTableau T.colWord = T.toRows := by
  rw [T.colWord_def, insertionTableau_def,
    robinsonSchensted_fst_colReadingWord (isTableauCols_transposeTableau T.isTableauRows_toRows),
    transposeTableau_transposeTableau_of_rows T.isTableauRows_toRows]

theorem toRows_wordRSKEquiv_snd_fst_colWord {μ : YoungDiagram} (T : SemistandardYoungTableau μ) :
    (wordRSKEquiv T.colWord).2.1.toRows = T.toRows := by
  rw [toRows_wordRSKEquiv_snd_fst, ← insertionTableau_def, insertionTableau_colWord]

theorem wordRSKEquiv_fst_colWord {μ : YoungDiagram} (T : SemistandardYoungTableau μ) :
    (wordRSKEquiv T.colWord).1 = μ :=
  SemistandardYoungTableau.eq_of_toRows_eq (toRows_wordRSKEquiv_snd_fst_colWord T)

theorem wordRSKEquiv_snd_fst_colWord {μ : YoungDiagram} (T : SemistandardYoungTableau μ) :
    (wordRSKEquiv T.colWord).1 = μ ∧ HEq (wordRSKEquiv T.colWord).2.1 T := by
  have hμ := wordRSKEquiv_fst_colWord T; have hr := toRows_wordRSKEquiv_snd_fst_colWord T
  refine ⟨hμ, ?_⟩; rcases h : wordRSKEquiv T.colWord with ⟨ν, P, Q⟩
  rw [h] at hμ hr; cases hμ; exact heq_of_eq (SemistandardYoungTableau.toRows_injective hr)
end Plactic

/-! ### 2. Knuth Equivalence Preserves Reverse Lattice Words -/

namespace Plactic
private theorem lw_pre {l r : List ℕ} (m s : List ℕ)
    (h : (l ++ (m ++ s) ++ r).IsLatticeWord) (i : ℕ) :
    (l ++ m).count (i + 1) ≤ (l ++ m).count i :=
  List.isLatticeWord_iff.mp h (l ++ m) ⟨s ++ r, by simp [List.append_assoc]⟩ i

private theorem lw_swap {l r : List ℕ} {x y : ℕ} (h : (l ++ [x, y] ++ r).IsLatticeWord)
    (hstep : ∀ i, y = i + 1 → l.count (i + 1) + 1 ≤ l.count i) :
    (l ++ [y, x] ++ r).IsLatticeWord := by
  refine List.isLatticeWord_iff.mpr fun p hp i ↦ ?_
  obtain ⟨s, hs⟩ := by simpa [List.append_assoc] using hp
  rcases List.append_eq_append_iff.mp hs with ⟨c, rfl, _⟩ | ⟨t, rfl, hbc⟩
  · exact List.isLatticeWord_iff.mp h p ⟨c ++ [x, y] ++ r, by simp [List.append_assoc]⟩ i
  · rcases t with _ | ⟨a, _ | ⟨b, u⟩⟩
    · simpa using lw_pre [] [x, y] h i
    · rcases (by simpa [List.cons_append] using hbc : y = a ∧ x :: r = s) with ⟨rfl, _⟩
      by_cases hy : y = i + 1
      · simpa [hy] using hstep i hy
      · have h0 := lw_pre (l := l) [] [x, y] h i
        simp only [List.append_nil, List.count_append, List.count_cons, List.count_nil,
          beq_iff_eq] at h0 ⊢; split_ifs <;> omega
    · rcases (by simpa [List.cons_append] using hbc : y = a ∧ x = b ∧ r = u ++ s) with
        ⟨rfl, rfl, hsu⟩
      have hl := List.isLatticeWord_iff.mp h (l ++ [x, y] ++ u)
        ⟨s, by simp [List.append_assoc, hsu]⟩ i
      simp only [List.append_assoc, List.count_append,
        (List.Perm.swap x y []).symm.count_eq] at hl
      simpa only [show y :: x :: u = [y, x] ++ u from rfl, List.count_append] using hl

private theorem lw_swap_gt {l r : List ℕ} {x y : ℕ} (hxy : y < x)
    (h : (l ++ [x, y] ++ r).IsLatticeWord) : (l ++ [y, x] ++ r).IsLatticeWord :=
  lw_swap h fun i hy ↦ by
    have h2 := lw_pre [x, y] [] h i; subst hy
    simp only [List.count_append, List.count_cons, List.count_nil, beq_iff_eq] at h2 ⊢
    split_ifs at h2 ⊢ <;> omega

/-- Knuth elementary transposition preserves reverse lattice words. -/
theorem KnuthStep.isLatticeWord_reverse_iff {u v : List ℕ} (h : KnuthStep u v) :
    u.reverse.IsLatticeWord ↔ v.reverse.IsLatticeWord := by
  cases h with
  | acb_cab x y hab hbc =>
    rename_i a b c
    suffices ((y.reverse ++ [b]) ++ [c, a] ++ x.reverse).IsLatticeWord ↔
        ((y.reverse ++ [b]) ++ [a, c] ++ x.reverse).IsLatticeWord by
      simpa [List.append_assoc] using this
    refine ⟨lw_swap_gt (hab.trans_lt hbc), fun h ↦ lw_swap h fun i hc ↦ ?_⟩
    have h0 := lw_pre (l := y.reverse) [] [b, a, c] (by simpa [List.append_assoc] using h) i
    have h3 := lw_pre (l := y.reverse ++ [b]) [a, c] [] h i; subst hc
    simp only [List.count_append, List.count_cons, List.count_nil, beq_iff_eq] at h0 h3 ⊢
    split_ifs at h3 ⊢ <;> omega
  | bac_bca x y hab hbc =>
    rename_i a b c
    suffices (y.reverse ++ [c, a] ++ (b :: x.reverse)).IsLatticeWord ↔
        (y.reverse ++ [a, c] ++ (b :: x.reverse)).IsLatticeWord by
      simpa [List.append_assoc] using this
    refine ⟨lw_swap_gt (hab.trans_le hbc), fun h ↦ lw_swap h fun i hc ↦ ?_⟩
    have h2 := lw_pre (l := y.reverse) [a, c] [b] (by simpa [List.append_assoc] using h) i
    have h3 := lw_pre (l := y.reverse) [a, c, b] [] (by simpa [List.append_assoc] using h) i
    subst hc; simp only [List.count_append, List.count_cons, List.count_nil, beq_iff_eq] at h2 h3 ⊢
    split_ifs at h2 h3 <;> omega

/-- Knuth equivalence preserves reverse lattice words. -/
theorem KnuthEquiv.isLatticeWord_reverse_iff {u v : List ℕ} (h : KnuthEquiv u v) :
    u.reverse.IsLatticeWord ↔ v.reverse.IsLatticeWord :=
  h.rec (fun _ _ hs ↦ hs.isLatticeWord_reverse_iff) (fun _ ↦ Iff.rfl)
    (fun _ _ _ ih ↦ ih.symm) (fun _ _ _ _ _ ih₁ ih₂ ↦ ih₁.trans ih₂)
end Plactic

namespace YoungDiagram
theorem isLatticeWord_reverse_rowReadingWord_canonicalRows (μ : YoungDiagram) :
    (Plactic.rowReadingWord μ.canonicalRows).reverse.IsLatticeWord := by
  have hrev : (Plactic.rowReadingWord μ.canonicalRows).reverse = μ.canonicalRows.flatten := by
    rw [Plactic.rowReadingWord_def, List.reverse_flatten]; simp [canonicalRows, Function.comp_def]
  rw [hrev]; refine List.isLatticeWord_of_pairwise_le ?_ (by simp [μ.rowLen_anti])
  rw [canonicalRows, ← List.flatMap_id, List.flatMap_map, List.pairwise_flatMap]
  exact ⟨fun _ _ ↦ List.pairwise_replicate.mpr (Or.inr le_rfl),
    List.pairwise_lt_range.imp_of_mem fun {_ _} _ _ hij _ hx _ hy ↦
      (List.mem_replicate.mp hx).2 ▸ (List.mem_replicate.mp hy).2 ▸ hij.le⟩

theorem isLatticeWord_reverse_colWord_highestWeight (μ : YoungDiagram) :
    (SemistandardYoungTableau.highestWeight μ).colWord.reverse.IsLatticeWord := by
  have hke := (SemistandardYoungTableau.highestWeight μ).knuthEquiv_colWord_rowReadingWord
  rw [SemistandardYoungTableau.toRows_highestWeight] at hke
  exact (Plactic.KnuthEquiv.isLatticeWord_reverse_iff hke).mpr
    (isLatticeWord_reverse_rowReadingWord_canonicalRows μ)

private theorem forall_mem_getD_eq_row_of_isLatticeWord_reverse {T : List (List ℕ)}
    (hT : T.IsTableauRows) (hlat : (Plactic.rowReadingWord T).reverse.IsLatticeWord) (r : ℕ) :
    ∀ a ∈ T.getD r [], a = r := by
  rw [Plactic.rowReadingWord_def, List.reverse_flatten, List.map_reverse,
    List.reverse_reverse] at hlat
  induction r using Nat.strong_induction_on with | _ r ih =>
    intro a ha; have hr : r < T.length := by_contra fun h ↦ by
      have := List.getD_eq_default T [] (Nat.le_of_not_lt h); simp_all
    have har : r ≤ a := by cases r with | zero => exact Nat.zero_le a | succ k =>
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha; have hab := hT.isRowAbove_getD k
      have hj' := hj.trans_le hab.length_le; have hlt := hab.getElem_lt j hj' hj
      rw [ih k (Nat.lt_succ_self k) _ (List.getElem_mem hj')] at hlt; omega
    rw [List.getD_eq_getElem _ _ hr] at ha
    obtain ⟨init, M, hTr⟩ :=
      T[r].eq_nil_or_concat'.resolve_left fun h ↦ hT.nil_notMem (h ▸ List.getElem_mem hr)
    have haM : a ≤ M := (List.mem_append.mp (hTr ▸ ha)).elim
      (fun h ↦ (List.sortedLE_append.mp (hTr ▸ hT.sortedLE _ (List.getElem_mem hr))).2.2
        a h M List.mem_cons_self) fun h ↦ (List.mem_singleton.mp h).le
    have hMr : M ≤ r := by
      by_contra hlt; rw [not_le] at hlt
      have hp : ((T.take r).map List.reverse).flatten ++ [M] <+:
          (T.map List.reverse).flatten := by
        refine ⟨init.reverse ++ ((T.drop (r + 1)).map List.reverse).flatten, ?_⟩
        conv_rhs => rw [← T.take_append_drop r, List.drop_eq_getElem_cons hr]
        simp [List.map_append, List.flatten_append, hTr, List.append_assoc]
      have hsmall : ∀ x ∈ ((T.take r).map List.reverse).flatten, x < r := by
        simp only [List.mem_flatten, List.mem_map, forall_exists_index, and_imp]
        rintro x _ row' hr' rfl hx'; obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hr'
        simp only [List.length_take] at hk; rw [List.getElem_take] at hget
        rw [ih k (by omega) x (by rw [List.getD_eq_getElem _ _ (by omega), hget]; simpa using hx')]
        omega
      have hcnt := List.isLatticeWord_iff.mp hlat _ hp (M - 1)
      rw [show M - 1 + 1 = M by omega] at hcnt
      simp only [List.count_append, List.count_cons, List.count_nil, beq_iff_eq,
        List.count_eq_zero_of_not_mem fun hx ↦ by have := hsmall (M - 1) hx; omega,
        List.count_eq_zero_of_not_mem fun hx ↦ by have := hsmall M hx; omega] at hcnt
      split_ifs at hcnt <;> omega
    omega

/-- **Characterization of canonical insertion tableau** for words with prescribed content. -/
theorem insertionTableau_eq_canonicalRows_iff_of_count {μ : YoungDiagram} {w : List ℕ}
    (hcount : ∀ a, w.count a = μ.rowLen a) :
    Plactic.insertionTableau w = μ.canonicalRows ↔ w.reverse.IsLatticeWord := by
  constructor
  · intro hT; have hke := Plactic.knuthEquiv_rowReadingWord_insertionTableau w; rw [hT] at hke
    exact (Plactic.KnuthEquiv.isLatticeWord_reverse_iff hke).mpr
      (isLatticeWord_reverse_rowReadingWord_canonicalRows μ)
  · intro hw; set T := Plactic.insertionTableau w
    have hT := Plactic.isTableauRows_insertionTableau w
    have hrow := forall_mem_getD_eq_row_of_isLatticeWord_reverse hT
      ((Plactic.KnuthEquiv.isLatticeWord_reverse_iff
        (Plactic.knuthEquiv_rowReadingWord_insertionTableau w)).mp hw)
    set P := SemistandardYoungTableau.ofRows T hT
    have hP : P = SemistandardYoungTableau.highestWeight (T.tableauShape hT) := by
      refine SemistandardYoungTableau.ext fun i j ↦ ?_
      rw [SemistandardYoungTableau.highestWeight_apply]; split_ifs with hij
      · rw [SemistandardYoungTableau.ofRows_apply]
        have hj : j < (T.getD i []).length := by
          have := P.length_getD_toRows i; rw [SemistandardYoungTableau.toRows_ofRows] at this
          exact this ▸ YoungDiagram.mem_iff_lt_rowLen.mp hij
        rw [List.getD_eq_getElem _ _ hj]; exact hrow i _ (List.getElem_mem hj)
      · exact P.zeros hij
    have hsh : T.tableauShape hT = μ := YoungDiagram.rowLen_injective <| funext fun a ↦ by
      rw [← SemistandardYoungTableau.content_highestWeight (T.tableauShape hT), ← hP,
        ← SemistandardYoungTableau.count_flatten_toRows, SemistandardYoungTableau.toRows_ofRows,
        (Plactic.flatten_insertionTableau_perm w).count_eq a, hcount a]
    exact (SemistandardYoungTableau.toRows_ofRows T hT).symm.trans
      ((congrArg SemistandardYoungTableau.toRows hP).trans
        ((SemistandardYoungTableau.toRows_highestWeight _).trans
          (congrArg YoungDiagram.canonicalRows hsh)))

/-- **Full characterization of canonical insertion tableau**. -/
theorem insertionTableau_eq_canonicalRows_iff (μ : YoungDiagram) (w : List ℕ) :
    Plactic.insertionTableau w = μ.canonicalRows ↔
      w.reverse.IsLatticeWord ∧ ∀ a, w.count a = μ.rowLen a :=
  ⟨fun hT ↦ by
    have hc : ∀ a, w.count a = μ.rowLen a := fun a ↦ by
      rw [← (Plactic.flatten_insertionTableau_perm w).count_eq a, hT, count_flatten_canonicalRows]
    exact ⟨(insertionTableau_eq_canonicalRows_iff_of_count hc).mp hT, hc⟩,
   fun ⟨hw, hc⟩ ↦ (insertionTableau_eq_canonicalRows_iff_of_count hc).mpr hw⟩
end YoungDiagram

/-! ### 3. Column-Insertion Cell Index, Reverse Column Insertion, and Monotonicity -/

namespace Plactic
open TauCeti

section ColInsertCell
variable {α : Type*} [LinearOrder α]
/-- The column index in which `Plactic.colInsertCols x cols` adds its new cell. -/
def colInsertColsIndex (x : α) : List (List α) → ℕ
  | [] => 0 | col :: cols => (colBump x col).2.elim 0 (colInsertColsIndex · cols + 1)

theorem colInsertColsIndex_def (x : α) (cols : List (List α)) : colInsertColsIndex x cols =
    match cols with
    | [] => 0 | col :: cols => (colBump x col).2.elim 0 (colInsertColsIndex · cols + 1) := by
  cases cols <;> rfl

@[simp] theorem colInsertColsIndex_nil (x : α) : colInsertColsIndex x [] = 0 := by rfl

theorem colInsertColsIndex_cons_of_eq_none {x : α} {col : List α} (cols : List (List α))
    (h : (colBump x col).2 = none) : colInsertColsIndex x (col :: cols) = 0 := by
  simp [colInsertColsIndex, h]

theorem colInsertColsIndex_cons_of_eq_some {x y : α} {col : List α} (cols : List (List α))
    (h : (colBump x col).2 = some y) :
    colInsertColsIndex x (col :: cols) = colInsertColsIndex y cols + 1 := by
  simp [colInsertColsIndex, h]

theorem colInsertColsIndex_le_length (x : α) (cols : List (List α)) :
    colInsertColsIndex x cols ≤ cols.length := by
  induction cols generalizing x with | nil => simp | cons col cols ih =>
    cases h : (colBump x col).2 with
    | none => simp [colInsertColsIndex_cons_of_eq_none cols h]
    | some y => simpa [colInsertColsIndex_cons_of_eq_some cols h] using ih y

theorem length_getD_colInsertCols (x : α) (cols : List (List α)) (j : ℕ) :
    ((colInsertCols x cols).getD j []).length =
      (cols.getD j []).length + if j = colInsertColsIndex x cols then 1 else 0 := by
  induction cols generalizing x j with | nil => cases j <;> simp | cons col cols ih =>
    have hl := length_colBump x col; cases h : (colBump x col).2 with
    | none => rw [h] at hl; rw [colInsertCols_cons_of_eq_none cols h,
        colInsertColsIndex_cons_of_eq_none cols h]; cases j <;> simp_all
    | some y => rw [h] at hl; rw [colInsertCols_cons_of_eq_some cols h,
        colInsertColsIndex_cons_of_eq_some cols h]; cases j with
        | zero => simp_all | succ j => simpa using ih y j

omit [LinearOrder α] in
private theorem sortedGE_getD_length_le {cols : List (List α)}
    (h : (cols.map List.length).SortedGE) {i j : ℕ} (hij : i ≤ j) :
    (cols.getD j []).length ≤ (cols.getD i []).length := by
  by_cases hj : j < cols.length
  · have hi : i < cols.length := hij.trans_lt hj
    rw [List.getD_eq_getElem cols [] hj, List.getD_eq_getElem cols [] hi]
    have hl := h.getElem_ge_getElem_of_le (hi := by simpa using hj) (hj := by simpa using hi) hij
    rwa [List.getElem_map, List.getElem_map] at hl
  · rw [List.getD_eq_default cols [] (Nat.le_of_not_gt hj)]; simp

theorem length_getD_succ_colInsertColsIndex_lt {cols : List (List α)}
    (h : (cols.map List.length).SortedGE) (x : α) :
    ((colInsertCols x cols).getD (colInsertColsIndex x cols + 1) []).length <
      ((colInsertCols x cols).getD (colInsertColsIndex x cols) []).length := by
  rw [length_getD_colInsertCols, length_getD_colInsertCols, ite_eq_right (by omega),
    ite_eq_left rfl, Nat.add_zero]
  exact Nat.lt_succ_of_le (sortedGE_getD_length_le h (Nat.le_succ _))

/-- The `(row, col)` cell added by `Plactic.colInsert x T`. -/
def colInsertCell (x : α) (T : List (List α)) : ℕ × ℕ :=
  (((transposeTableau T).getD (colInsertColsIndex x (transposeTableau T)) []).length,
    colInsertColsIndex x (transposeTableau T))

theorem colInsertCell_def (x : α) (T : List (List α)) : colInsertCell x T =
    (((transposeTableau T).getD (colInsertColsIndex x (transposeTableau T)) []).length,
      colInsertColsIndex x (transposeTableau T)) := by rfl

@[simp] theorem colInsertCell_nil (x : α) : colInsertCell x ([] : List (List α)) = (0, 0) := by
  rfl

@[simp] theorem colInsertCell_fst (x : α) (T : List (List α)) : (colInsertCell x T).1 =
    ((transposeTableau T).getD (colInsertColsIndex x (transposeTableau T)) []).length := by rfl

@[simp] theorem colInsertCell_snd (x : α) (T : List (List α)) :
    (colInsertCell x T).2 = colInsertColsIndex x (transposeTableau T) := by rfl

private theorem mem_tableauShape_iff_lt_transposeTableau {T : List (List α)}
    (hT : T.IsTableauRows) {i j : ℕ} :
    (i, j) ∈ T.tableauShape hT ↔ i < ((transposeTableau T).getD j []).length := by
  rw [YoungDiagram.mem_iff_lt_rowLen, ← YoungDiagram.getD_rowLens, List.rowLens_tableauShape,
    show (0 : ℕ) = ([] : List α).length from rfl, List.getD_map, ← not_le, ← not_le,
    ← List.getElem?_eq_none_iff, ← List.getElem?_eq_none_iff,
    getElem?_getD_transposeTableau hT.sortedGE_map_length]

theorem mem_tableauShape_colInsert_iff {T : List (List α)} (hT : T.IsTableauRows) (x : α)
    (i j : ℕ) : (i, j) ∈ (colInsert x T).tableauShape (hT.colInsert x) ↔
      (i, j) ∈ T.tableauShape hT ∨ (i, j) = colInsertCell x T := by
  rw [mem_tableauShape_iff_lt_transposeTableau (hT.colInsert x),
    mem_tableauShape_iff_lt_transposeTableau hT, transposeTableau_colInsert hT x,
    length_getD_colInsertCols]
  split_ifs with hj
  · subst hj; simp only [colInsertCell_def, Prod.ext_iff, and_true]; omega
  · simp [colInsertCell_def, hj]

theorem isCorner_tableauShape_iff {T : List (List α)} (hT : T.IsTableauRows) {rc : ℕ × ℕ} :
    YoungDiagram.IsCorner (T.tableauShape hT) rc ↔
      ((transposeTableau T).getD (rc.2 + 1) []).length <
        ((transposeTableau T).getD rc.2 []).length ∧
        rc.1 + 1 = ((transposeTableau T).getD rc.2 []).length := by
  simp only [YoungDiagram.isCorner_def, mem_tableauShape_iff_lt_transposeTableau hT, not_lt]; omega

theorem isCorner_colInsertCell {T : List (List α)} (hT : T.IsTableauRows) (x : α) :
    YoungDiagram.IsCorner ((colInsert x T).tableauShape (hT.colInsert x)) (colInsertCell x T) := by
  rw [isCorner_tableauShape_iff (hT.colInsert x), transposeTableau_colInsert hT x]
  refine ⟨?_, by rw [colInsertCell_fst, colInsertCell_snd, length_getD_colInsertCols,
    ite_eq_left rfl]⟩
  simpa [colInsertCell_def] using length_getD_succ_colInsertColsIndex_lt
    (isTableauCols_transposeTableau hT).sortedGE_map_length x
end ColInsertCell

section ReverseColBump
variable {α : Type*} [LinearOrder α]
/-- Reverse column bump: replaces and returns the rightmost entry `x ≤ y` in `col`, or prepends
`y` and returns `none`. -/
def reverseColBump (y : α) (col : List α) : List α × Option α :=
  let res := colBump (α := OrderDual α) (OrderDual.toDual y) (col.reverse.map OrderDual.toDual)
  ((res.1.map OrderDual.ofDual).reverse, res.2.map OrderDual.ofDual)

theorem reverseColBump_def (y : α) (col : List α) : reverseColBump y col =
    let res := colBump (α := OrderDual α) (OrderDual.toDual y) (col.reverse.map OrderDual.toDual)
    ((res.1.map OrderDual.ofDual).reverse, res.2.map OrderDual.ofDual) := by rfl

@[simp] theorem reverseColBump_nil (y : α) :
    reverseColBump y [] = ([y], none) := by simp [reverseColBump]

@[simp] theorem reverseColBump_snd_eq_none_iff (y : α) (col : List α) :
    (reverseColBump y col).2 = none ↔ ∀ z ∈ col, y < z := by
  simp [reverseColBump, colBump_snd_eq_none_iff]

theorem reverseColBump_eq_some_iff (x y : α) (col result : List α) :
    reverseColBump y col = (result, some x) ↔
      ∃ before after, col = before ++ x :: after ∧ result = before ++ y :: after ∧
        (∀ z ∈ after, y < z) ∧ x ≤ y := by
  have hiff : reverseColBump y col = (result, some x) ↔
      colBump (α := OrderDual α) (OrderDual.toDual y) (col.reverse.map OrderDual.toDual) =
        (result.reverse.map OrderDual.toDual, some (OrderDual.toDual x)) :=
    ⟨fun h ↦ Prod.ext
      (by simpa [reverseColBump, List.map_reverse] using
        congrArg (fun p : List α × Option α ↦ p.1.reverse.map OrderDual.toDual) h)
      (by simpa [reverseColBump] using
        congrArg (fun p : List α × Option α ↦ p.2.map OrderDual.toDual) h),
     fun h ↦ by rw [reverseColBump_def, h]; simp [List.map_reverse]⟩
  rw [hiff, colBump_eq_some_iff]; constructor
  · rintro ⟨after, before, h1, h2, hlt, hxy⟩
    refine ⟨before.reverse.map OrderDual.ofDual, after.reverse.map OrderDual.ofDual,
      ?_, ?_, by simpa using hlt, hxy⟩
    · simpa [List.map_reverse, List.reverse_append, List.reverse_cons, List.append_assoc] using
        congrArg (fun l : List (OrderDual α) ↦ (l.map OrderDual.ofDual).reverse) h1
    · simpa [List.map_reverse, List.reverse_append, List.reverse_cons, List.append_assoc] using
        congrArg (fun l : List (OrderDual α) ↦ (l.map OrderDual.ofDual).reverse) h2
  · rintro ⟨before, after, rfl, rfl, hlt, hxy⟩
    exact ⟨after.reverse.map OrderDual.toDual, before.reverse.map OrderDual.toDual,
      by simp [List.map_reverse, List.reverse_append, List.reverse_cons, List.append_assoc],
      by simp [List.map_reverse, List.reverse_append, List.reverse_cons, List.append_assoc],
      by simpa using hlt, hxy⟩

private theorem exists_set_of_reverseColBump_snd_eq_some {x y : α} {col : List α}
    (h : (reverseColBump y col).2 = some x) :
    ∃ d, ∃ _ : d < col.length, (reverseColBump y col).1 = col.set d y ∧ col[d] = x ∧
      (∀ (i : ℕ) (_ : i < col.length), d < i → y < col[i]) ∧ x ≤ y := by
  obtain ⟨before, after, hcol, hres, hlt, hxy⟩ :=
    (reverseColBump_eq_some_iff x y col (reverseColBump y col).1).mp (Prod.ext rfl h)
  rw [hres]; subst hcol; refine ⟨before.length, by simp, by simp, by simp, fun i hi hdi ↦ ?_, hxy⟩
  rw [List.getElem_append_right hdi.le]
  simp only [List.getElem_cons, show i - before.length ≠ 0 by omega, ↓reduceDIte]
  exact hlt _ (List.getElem_mem _)

theorem reverseColBump_perm (y : α) (col : List α) :
    ((reverseColBump y col).1 ++ (reverseColBump y col).2.toList).Perm (y :: col) := by
  dsimp only [reverseColBump]
  refine ((List.reverse_perm _).append_right _).trans
    (List.Perm.trans ?_ ((List.reverse_perm col).cons y))
  simpa [Option.toList_map] using (colBump_perm (OrderDual.toDual y)
    (col.reverse.map OrderDual.toDual)).map OrderDual.ofDual

theorem sortedLT_reverseColBump (y : α) {col : List α} (hcol : col.SortedLT) :
    (reverseColBump y col).1.SortedLT := by
  have hd : (col.reverse.map OrderDual.toDual).SortedLT := by
    rw [List.sortedLT_iff_pairwise, List.pairwise_map, List.pairwise_reverse]; exact hcol.pairwise
  have hs := sortedLT_colBump (OrderDual.toDual y) hd; dsimp only [reverseColBump]
  rw [List.sortedLT_iff_pairwise, List.pairwise_reverse, List.pairwise_map]; exact hs.pairwise

theorem reverseColBump_colBump_of_sortedLT (x y : α) {col : List α} (hcol : col.SortedLT)
    (hbump : (colBump x col).2 = some y) : reverseColBump y (colBump x col).1 = (col, some x) := by
  obtain ⟨before, after, rfl, hout, -, hxy⟩ :=
    (colBump_eq_some_iff x y _ (colBump x _).1).mp (Prod.ext rfl hbump)
  rw [List.sortedLT_iff_pairwise, List.pairwise_append, List.pairwise_cons] at hcol
  exact (reverseColBump_eq_some_iff x y _ _).mpr ⟨before, after, hout, rfl, hcol.2.1.1, hxy⟩

theorem colBump_reverseColBump_of_sortedLT (x y : α) {col : List α} (hcol : col.SortedLT)
    (hbump : (reverseColBump y col).2 = some x) :
    colBump x (reverseColBump y col).1 = (col, some y) := by
  obtain ⟨before, after, rfl, hout, -, hxy⟩ :=
    (reverseColBump_eq_some_iff x y _ (reverseColBump y _).1).mp (Prod.ext rfl hbump)
  rw [List.sortedLT_iff_pairwise, List.pairwise_append] at hcol
  exact (colBump_eq_some_iff x y _ _).mpr
    ⟨before, after, hout, rfl, fun z hz ↦ hcol.2.2 z hz x (by simp), hxy⟩
end ReverseColBump

section ReverseColInsertCols
variable {α : Type*} [LinearOrder α]
/-- Reverse column insertion from the bottom of column `c` of a column list `C`. -/
def reverseColInsertCols : ℕ → List (List α) → List (List α) × Option α
  | _, [] => ([], none)
  | 0, col :: cols => (if col.dropLast = [] then cols else col.dropLast :: cols, col.getLast?)
  | c + 1, col :: cols => (reverseColInsertCols c cols).2.elim
      (col :: (reverseColInsertCols c cols).1, none)
      fun y ↦ ((reverseColBump y col).1 :: (reverseColInsertCols c cols).1,
        (reverseColBump y col).2)

theorem reverseColInsertCols_def (c : ℕ) (cols : List (List α)) : reverseColInsertCols c cols =
    match c, cols with
    | _, [] => ([], none)
    | 0, col :: cols => (if col.dropLast = [] then cols else col.dropLast :: cols, col.getLast?)
    | c + 1, col :: cols => (reverseColInsertCols c cols).2.elim
        (col :: (reverseColInsertCols c cols).1, none)
        fun y ↦ ((reverseColBump y col).1 :: (reverseColInsertCols c cols).1,
          (reverseColBump y col).2) := by cases c <;> cases cols <;> rfl

@[simp] theorem reverseColInsertCols_nil (c : ℕ) :
    reverseColInsertCols c ([] : List (List α)) = ([], none) := by cases c <;> rfl

theorem reverseColInsertCols_zero_cons (col : List α) (cols : List (List α)) :
    reverseColInsertCols 0 (col :: cols) =
      (if col.dropLast = [] then cols else col.dropLast :: cols, col.getLast?) := by rfl

theorem reverseColInsertCols_succ_cons_of_eq_some {c : ℕ} {y : α} (col : List α)
    {cols : List (List α)} (h : (reverseColInsertCols c cols).2 = some y) :
    reverseColInsertCols (c + 1) (col :: cols) = ((reverseColBump y col).1 ::
      (reverseColInsertCols c cols).1, (reverseColBump y col).2) := by
  simp [reverseColInsertCols, h]

theorem reverseColInsertCols_succ_cons_of_eq_none {c : ℕ} (col : List α) {cols : List (List α)}
    (h : (reverseColInsertCols c cols).2 = none) : reverseColInsertCols (c + 1) (col :: cols) =
      (col :: (reverseColInsertCols c cols).1, none) := by simp [reverseColInsertCols, h]

theorem reverseColInsertCols_colInsertCols (x : α) {cols : List (List α)} (hne : [] ∉ cols)
    (hs : ∀ col ∈ cols, col.SortedLT) :
    reverseColInsertCols (colInsertColsIndex x cols) (colInsertCols x cols) = (cols, some x) := by
  induction cols generalizing x with
  | nil => simp [reverseColInsertCols_zero_cons]
  | cons c cs ih => cases hb : (colBump x c).2 with
    | none =>
      rw [colInsertCols_cons_of_eq_none cs hb, colInsertColsIndex_cons_of_eq_none cs hb,
        colBump_of_forall_lt x c ((colBump_snd_eq_none_iff x c).mp hb),
        reverseColInsertCols_zero_cons]
      simp [show c ≠ [] from fun h ↦ hne (h ▸ List.mem_cons_self)]
    | some y =>
      have ih' := ih y (fun h ↦ hne (List.mem_cons_of_mem _ h))
        fun d hd ↦ hs d (List.mem_cons_of_mem _ hd)
      rw [colInsertCols_cons_of_eq_some cs hb, colInsertColsIndex_cons_of_eq_some cs hb,
        reverseColInsertCols_succ_cons_of_eq_some _ (by rw [ih']), ih',
        reverseColBump_colBump_of_sortedLT x y (hs c List.mem_cons_self) hb]

private structure ReverseColStep (L L' : List α) (r : ℕ) (hr : r < L.length) : Prop where
  length_le : L'.length ≤ L.length
  getElem_le : ∀ (i : ℕ) (h₁ : i < L.length) (h₂ : i < L'.length), L[i] ≤ L'[i]
  getElem_le_ejected : ∀ (i : ℕ) (h₂ : i < L'.length), r ≤ i → L[r] ≤ L'[i]

private theorem reverseColStep_reverseColBump {U L L' : List α} {r : ℕ} {hr : r < L.length}
    (hUL : U.IsColLeft L) (hstep : ReverseColStep L L' r hr) :
    ∃ d, ∃ hd : d < U.length, (reverseColBump L[r] U).2 = some U[d] ∧
      (reverseColBump L[r] U).1.IsColLeft L' ∧
      ReverseColStep U (reverseColBump L[r] U).1 d hd := by
  have hrU : r < U.length := hr.trans_le hUL.length_le
  have hsome : (reverseColBump L[r] U).2 ≠ none := by
    rw [ne_eq, reverseColBump_snd_eq_none_iff]
    exact fun hall ↦ absurd (hall _ (List.getElem_mem hrU)) (not_lt.mpr (hUL.getElem_le r hrU hr))
  obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.mp hsome
  obtain ⟨d, hd, hU', hUd, hpost, hxy⟩ := exists_set_of_reverseColBump_snd_eq_some hx
  have hrd : r ≤ d := by_contra fun hcon ↦
    absurd (hpost r hrU (by omega)) (not_lt.mpr (hUL.getElem_le r hrU hr))
  refine ⟨d, hd, by rw [hx, hUd], ?_, ?_⟩
  · rw [hU']; refine ⟨by simpa using hstep.length_le.trans hUL.length_le, fun i hu hl ↦ ?_⟩
    simp only [List.length_set] at hu; rw [List.getElem_set]; split_ifs with hdi
    · subst hdi; exact hstep.getElem_le_ejected d hl hrd
    · exact (hUL.getElem_le i hu (hl.trans_le hstep.length_le)).trans (hstep.getElem_le i _ hl)
  · rw [hU']; refine ⟨by simp, fun i _ _ ↦ by rw [List.getElem_set]; split_ifs <;> simp_all,
      fun i h₂ _ ↦ by
        rw [List.getElem_set]; split_ifs
        · exact hUd ▸ hxy
        · rw [List.length_set] at h₂; exact (hUd ▸ hxy).trans (hpost i h₂ (by omega)).le⟩

private theorem exists_reverseColInsertCols_of_isTableauCols {c : ℕ} {cols : List (List α)}
    (h : cols.IsTableauCols) (hc : (cols.getD (c + 1) []).length < (cols.getD c []).length) :
    ∃ r, ∃ hr : r < (cols.headD []).length,
      (reverseColInsertCols c cols).2 = some (cols.headD [])[r] ∧
      (reverseColInsertCols c cols).1.IsTableauCols ∧
      ReverseColStep (cols.headD []) ((reverseColInsertCols c cols).1.headD []) r hr ∧
      colInsertCols (cols.headD [])[r] (reverseColInsertCols c cols).1 = cols ∧
      colInsertColsIndex (cols.headD [])[r] (reverseColInsertCols c cols).1 = c := by
  induction cols generalizing c with | nil => simp at hc | cons col cols ih =>
    obtain ⟨hne, hs, hleft, hcols⟩ := List.isTableauCols_cons.mp h; simp only [List.headD_cons]
    cases c with
    | zero =>
      have hlen : 0 < col.length := List.length_pos_iff.mpr hne
      have hlast : col.dropLast ++ [col[col.length - 1]] = col := by
        simpa only [List.getLast_eq_getElem] using List.dropLast_concat_getLast hne
      have hlt : ∀ z ∈ col.dropLast, z < col[col.length - 1] := fun z hz ↦
        (List.pairwise_append.mp (List.sortedLT_iff_pairwise.mp (hlast ▸ hs))).2.2 z hz _
          List.mem_cons_self
      have hcb := (colBump_snd_eq_none_iff col[col.length - 1] col.dropLast).mpr hlt
      refine ⟨col.length - 1, by omega,
        by simp [reverseColInsertCols_zero_cons, List.getLast?_eq_getElem?], ?_⟩
      by_cases hd : col.dropLast = []
      · have hcols0 : cols = [] := by cases cols with | nil => rfl | cons _ _ =>
          have := List.length_pos_iff.mpr (List.isTableauCols_cons.mp hcols).1
          have h1 := congrArg List.length hd
          simp only [List.length_dropLast, List.length_nil, List.getD_cons_zero,
            List.getD_cons_succ] at h1 hc; omega
        subst hcols0; simp only [reverseColInsertCols_zero_cons, hd, ↓reduceIte]
        exact ⟨hcols, ⟨by simp, by simp, by simp⟩, by simpa [hd] using hlast, by simp⟩
      · simp only [reverseColInsertCols_zero_cons, hd, ↓reduceIte]
        refine ⟨List.isTableauCols_cons.mpr ⟨hd, List.sortedLT_iff_pairwise.mpr
            ((List.sortedLT_iff_pairwise.mp hs).sublist (List.dropLast_sublist _)),
            ⟨?_, fun i hi hl ↦ by
              rw [List.getElem_dropLast]; exact hleft.getElem_le i (by simp at hi; omega) hl⟩,
            hcols⟩,
          ⟨by simp, fun _ _ _ ↦ by simp [List.getElem_dropLast], fun _ h₂ _ ↦ by simp at h₂; omega⟩,
          by rw [colInsertCols_cons_of_eq_none cols hcb, colBump_of_forall_lt _ _ hlt, hlast],
          colInsertColsIndex_cons_of_eq_none cols hcb⟩
        cases cols with | nil => simp | cons _ _ =>
          simp only [List.length_dropLast, List.getD_cons_zero, List.getD_cons_succ,
            List.headD_cons] at hc ⊢; omega
    | succ c =>
      obtain ⟨r, hr, hret, htab, hstep, hins, hidx⟩ := ih hcols (by simpa using hc)
      obtain ⟨d, hd, hx, hU, hstep'⟩ := reverseColStep_reverseColBump hleft hstep
      have hb := colBump_reverseColBump_of_sortedLT _ _ hs hx
      rw [reverseColInsertCols_succ_cons_of_eq_some col hret]
      refine ⟨d, hd, hx, List.isTableauCols_cons.mpr ⟨?_, sortedLT_reverseColBump _ hs, hU, htab⟩,
        hstep', by rw [colInsertCols_cons_of_eq_some _ (by rw [hb]), hb, hins],
        by rw [colInsertColsIndex_cons_of_eq_some _ (by rw [hb]), hidx]⟩
      intro h0; have hlen := (reverseColBump_perm (cols.headD [])[r] col).length_eq
      rw [h0, hx] at hlen
      simp only [List.length_nil, List.length_append, Option.toList_some, List.length_cons] at hlen
      exact hne (List.length_eq_zero_iff.mp (by omega))

theorem isTableauCols_reverseColInsertCols {c : ℕ} {cols : List (List α)} (h : cols.IsTableauCols)
    (hc : (cols.getD (c + 1) []).length < (cols.getD c []).length) :
    (reverseColInsertCols c cols).1.IsTableauCols :=
  (exists_reverseColInsertCols_of_isTableauCols h hc).choose_spec.choose_spec.2.1

theorem colInsertCols_reverseColInsertCols {c : ℕ} {cols : List (List α)} (h : cols.IsTableauCols)
    (hc : (cols.getD (c + 1) []).length < (cols.getD c []).length) :
    ∃ x, (reverseColInsertCols c cols).2 = some x ∧
      colInsertCols x (reverseColInsertCols c cols).1 = cols ∧
      colInsertColsIndex x (reverseColInsertCols c cols).1 = c := by
  obtain ⟨_, _, h1, -, -, h2, h3⟩ := exists_reverseColInsertCols_of_isTableauCols h hc
  exact ⟨_, h1, h2, h3⟩

/-- **Column insertion on column tableaux as a bijection** onto pairs `(C', c)` ending in a
corner of `C'`. -/
def colInsertColsEquiv : {C : List (List α) // C.IsTableauCols} × α ≃
    {p : List (List α) × ℕ //
      p.1.IsTableauCols ∧ (p.1.getD (p.2 + 1) []).length < (p.1.getD p.2 []).length} where
  toFun p := ⟨(colInsertCols p.2 p.1.val, colInsertColsIndex p.2 p.1.val),
    p.1.property.colInsertCols p.2,
    length_getD_succ_colInsertColsIndex_lt p.1.property.sortedGE_map_length p.2⟩
  invFun p := (⟨(reverseColInsertCols p.val.2 p.val.1).1,
    isTableauCols_reverseColInsertCols p.property.1 p.property.2⟩,
    (reverseColInsertCols p.val.2 p.val.1).2.get (Option.isSome_iff_exists.mpr
      ((colInsertCols_reverseColInsertCols p.property.1 p.property.2).imp fun _ h ↦ h.1)))
  left_inv p := by
    have h := reverseColInsertCols_colInsertCols p.2 p.1.property.nil_notMem p.1.property.sortedLT
    exact Prod.ext (Subtype.ext (by simp [h])) (by simp [h])
  right_inv p := by
    obtain ⟨x, hx, hins, hidx⟩ := colInsertCols_reverseColInsertCols p.property.1 p.property.2
    exact Subtype.ext (Prod.ext (by simpa [hx] using hins) (by simpa [hx] using hidx))

@[simp] theorem colInsertColsEquiv_apply_coe (C : {C : List (List α) // C.IsTableauCols})
    (x : α) : (colInsertColsEquiv (C, x) : List (List α) × ℕ) =
      (colInsertCols x C.val, colInsertColsIndex x C.val) := by rfl

@[simp] theorem colInsertColsEquiv_symm_apply_fst_coe (p : {p : List (List α) × ℕ //
    p.1.IsTableauCols ∧ (p.1.getD (p.2 + 1) []).length < (p.1.getD p.2 []).length}) :
    ((colInsertColsEquiv.symm p).1 : List (List α)) =
      (reverseColInsertCols p.val.2 p.val.1).1 := by
  rfl

theorem some_colInsertColsEquiv_symm_apply_snd (p : {p : List (List α) × ℕ //
    p.1.IsTableauCols ∧ (p.1.getD (p.2 + 1) []).length < (p.1.getD p.2 []).length}) :
    some (colInsertColsEquiv.symm p).2 = (reverseColInsertCols p.val.2 p.val.1).2 := by
  simp [colInsertColsEquiv]

/-- **Schensted column insertion as a bijection** onto `(T', (r, c))` with `(r, c)` a corner. -/
def colInsertEquiv : {T : List (List α) // T.IsTableauRows} × α ≃
    {p : List (List α) × ℕ × ℕ // p.1.IsTableauRows ∧
      ((transposeTableau p.1).getD (p.2.2 + 1) []).length <
        ((transposeTableau p.1).getD p.2.2 []).length ∧
      p.2.1 + 1 = ((transposeTableau p.1).getD p.2.2 []).length} :=
  ((Equiv.prodCongr ⟨fun T ↦ ⟨transposeTableau T.val, isTableauCols_transposeTableau T.property⟩,
      fun C ↦ ⟨transposeTableau C.val, isTableauRows_transposeTableau C.property⟩,
      fun T ↦ Subtype.ext (transposeTableau_transposeTableau_of_rows T.property),
      fun C ↦ Subtype.ext (transposeTableau_transposeTableau_of_cols C.property)⟩
      (Equiv.refl α)).trans colInsertColsEquiv).trans
    ⟨fun q ↦ ⟨(transposeTableau q.val.1, ((q.val.1.getD q.val.2 []).length - 1, q.val.2)),
      isTableauRows_transposeTableau q.property.1,
      by simpa [transposeTableau_transposeTableau_of_cols q.property.1] using q.property.2,
      by
        have := q.property.2; dsimp only
        rw [transposeTableau_transposeTableau_of_cols q.property.1]; omega⟩,
     fun p ↦ ⟨(transposeTableau p.val.1, p.val.2.2),
       isTableauCols_transposeTableau p.property.1, p.property.2.1⟩,
     fun q ↦ Subtype.ext (Prod.ext (transposeTableau_transposeTableau_of_cols q.property.1) rfl),
     fun p ↦ Subtype.ext (Prod.ext (transposeTableau_transposeTableau_of_rows p.property.1)
       (Prod.ext (by have := p.property.2.2; dsimp only; omega) rfl))⟩

@[simp] theorem colInsertEquiv_apply_coe (T : {T : List (List α) // T.IsTableauRows}) (x : α) :
    (colInsertEquiv (T, x) : List (List α) × ℕ × ℕ) =
      (colInsert x T.val, colInsertCell x T.val) := by
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  simp only [colInsertEquiv, colInsertColsEquiv, colInsertCell, Equiv.trans_apply,
    Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply, Equiv.coe_fn_mk]
  rw [length_getD_colInsertCols, ite_eq_left rfl]; omega
end ReverseColInsertCols

section Monotonicity
variable {α : Type*} [LinearOrder α]
private theorem colBump_bumped_lt_of_lt {x x' y y' : α} {col : List α} (hcol : col.SortedLT)
    (hxx' : x < x') (h1 : (colBump x col).2 = some y)
    (h2 : (colBump x' (colBump x col).1).2 = some y') : y < y' := by
  obtain ⟨_, _, rfl, hout, hlt, _⟩ :=
    (colBump_eq_some_iff x y _ (colBump x _).1).mp (Prod.ext rfl h1)
  rw [List.sortedLT_iff_pairwise, List.pairwise_append, List.pairwise_cons] at hcol
  rw [hout, ← List.singleton_append, ← List.append_assoc, colBump_append x' _ _
    (List.forall_mem_append.mpr ⟨fun z hz ↦ (hlt z hz).trans hxx', by simpa⟩)] at h2
  exact hcol.2.1.1 y' (mem_of_colBump_snd_eq_some h2)

private theorem exists_colBump_snd_eq_some_le_of_le {x x' : α} (hxx' : x' ≤ x) (col : List α) :
    ∃ y, (colBump x' (colBump x col).1).2 = some y ∧ y ≤ x := by
  induction col with
  | nil => exact ⟨x, by simp [colBump_cons_of_le [] hxx'], le_rfl⟩
  | cons z c ih =>
    by_cases hxz : x ≤ z
    · exact ⟨x, by simp [colBump_cons_of_le c hxz, colBump_cons_of_le c hxx'], le_rfl⟩
    · rw [colBump_cons_of_lt c (not_le.mp hxz)]; by_cases hx'z : x' ≤ z
      · exact ⟨z, by simp [colBump_cons_of_le _ hx'z], (not_le.mp hxz).le⟩
      · simpa only [colBump_cons_of_lt _ (not_le.mp hx'z)] using ih

theorem colInsertColsIndex_le_of_lt {C : List (List α)} (hC : ∀ col ∈ C, col.SortedLT)
    {x y : α} (hxy : x < y) :
    colInsertColsIndex y (colInsertCols x C) ≤ colInsertColsIndex x C := by
  induction C generalizing x y with
  | nil => simp [colInsertColsIndex_cons_of_eq_none []
      ((colBump_snd_eq_none_iff y [x]).mpr (by simpa using hxy))]
  | cons col cols ih => cases hx : (colBump x col).2 with
    | none =>
      have hlt := (colBump_snd_eq_none_iff x col).mp hx
      have hy : (colBump y (colBump x col).1).2 = none := by
        rw [colBump_of_forall_lt x col hlt]; exact (colBump_snd_eq_none_iff _ _).mpr fun z hz ↦
          (List.mem_append.mp hz).elim (fun h ↦ (hlt z h).trans hxy) (List.mem_singleton.mp · ▸ hxy)
      simp [colInsertCols_cons_of_eq_none cols hx, colInsertColsIndex_cons_of_eq_none cols hx,
        colInsertColsIndex_cons_of_eq_none cols hy]
    | some a =>
      rw [colInsertCols_cons_of_eq_some cols hx, colInsertColsIndex_cons_of_eq_some cols hx]
      cases hy : (colBump y (colBump x col).1).2 with
      | none => simp [colInsertColsIndex_cons_of_eq_none _ hy]
      | some b =>
        rw [colInsertColsIndex_cons_of_eq_some _ hy]
        exact Nat.add_le_add_right (ih (fun c hc ↦ hC c (List.mem_cons_of_mem _ hc))
          (colBump_bumped_lt_of_lt (hC col List.mem_cons_self) hxy hx hy)) 1

theorem colInsertColsIndex_lt_of_le {C : List (List α)} {x y : α} (hyx : y ≤ x) :
    colInsertColsIndex x C < colInsertColsIndex y (colInsertCols x C) := by
  induction C generalizing x y with
  | nil => rw [colInsertCols_nil, colInsertColsIndex_nil,
      colInsertColsIndex_cons_of_eq_some (y := x) [] (by simp [colBump_cons_of_le [] hyx])]; omega
  | cons col cols ih =>
    obtain ⟨b, hy, hbx⟩ := exists_colBump_snd_eq_some_le_of_le hyx col
    cases hx : (colBump x col).2 with
    | none => simp [colInsertCols_cons_of_eq_none cols hx,
        colInsertColsIndex_cons_of_eq_none cols hx, colInsertColsIndex_cons_of_eq_some cols hy]
    | some a =>
      rw [colInsertCols_cons_of_eq_some cols hx, colInsertColsIndex_cons_of_eq_some cols hx,
        colInsertColsIndex_cons_of_eq_some _ hy]
      exact Nat.add_lt_add_right (ih (hbx.trans (le_of_colBump_snd_eq_some hx))) 1

theorem colInsertColsIndex_le_iff {C : List (List α)} (hC : ∀ col ∈ C, col.SortedLT) (x y : α) :
    colInsertColsIndex y (colInsertCols x C) ≤ colInsertColsIndex x C ↔ x < y :=
  ⟨fun h ↦ by_contra fun hxy ↦ not_lt_of_ge h (colInsertColsIndex_lt_of_le (not_lt.mp hxy)),
    colInsertColsIndex_le_of_lt hC⟩

theorem colInsertCols_row_lt_of_lt {C : List (List α)} (hC : C.IsTableauCols) {x y : α}
    (hxy : x < y) : (C.getD (colInsertColsIndex x C) []).length <
      ((colInsertCols x C).getD (colInsertColsIndex y (colInsertCols x C)) []).length := by
  have hlen := sortedGE_getD_length_le (hC.colInsertCols x).sortedGE_map_length
    (colInsertColsIndex_le_of_lt hC.sortedLT hxy)
  rw [length_getD_colInsertCols, ite_eq_left rfl] at hlen; omega

theorem colInsertCols_row_le_of_le {C : List (List α)}
    (hshape : Antitone fun j ↦ (C.getD j []).length) {x y : α} (hyx : y ≤ x) :
    ((colInsertCols x C).getD (colInsertColsIndex y (colInsertCols x C)) []).length ≤
      (C.getD (colInsertColsIndex x C) []).length := by
  have hcol := colInsertColsIndex_lt_of_le (C := C) hyx
  rw [length_getD_colInsertCols, ite_eq_right (Ne.symm (Nat.ne_of_lt hcol)), Nat.add_zero]
  exact hshape hcol.le

@[simp] theorem colInsertCols_row_lt_iff {C : List (List α)} (hC : C.IsTableauCols) (x y : α) :
    (C[colInsertColsIndex x C]?.getD []).length <
      ((colInsertCols x C)[colInsertColsIndex y (colInsertCols x C)]?.getD []).length ↔
      x < y := by
  simp only [← List.getD_eq_getElem?_getD]; refine ⟨fun h ↦ ?_, colInsertCols_row_lt_of_lt hC⟩
  by_contra hxy; exact not_lt_of_ge (colInsertCols_row_le_of_le
    (fun _ _ hij ↦ sortedGE_getD_length_le hC.sortedGE_map_length hij) (not_lt.mp hxy)) h

theorem colInsertCell_snd_le_of_lt {T : List (List α)} (hT : T.IsTableauRows) {x y : α}
    (hxy : x < y) : (colInsertCell y (colInsert x T)).2 ≤ (colInsertCell x T).2 := by
  simpa [colInsertCell_snd, transposeTableau_colInsert hT x] using
    colInsertColsIndex_le_of_lt (isTableauCols_transposeTableau hT).sortedLT hxy

theorem colInsertCell_fst_lt_of_lt {T : List (List α)} (hT : T.IsTableauRows) {x y : α}
    (hxy : x < y) : (colInsertCell x T).1 < (colInsertCell y (colInsert x T)).1 := by
  simpa [colInsertCell_fst, transposeTableau_colInsert hT x] using
    colInsertCols_row_lt_of_lt (isTableauCols_transposeTableau hT) hxy

theorem colInsertCell_snd_lt_of_le {T : List (List α)} (hT : T.IsTableauRows) {x y : α}
    (hyx : y ≤ x) : (colInsertCell x T).2 < (colInsertCell y (colInsert x T)).2 := by
  simpa [colInsertCell_snd, transposeTableau_colInsert hT x] using colInsertColsIndex_lt_of_le hyx

theorem colInsertCell_fst_le_of_le {T : List (List α)} (hT : T.IsTableauRows) {x y : α}
    (hyx : y ≤ x) : (colInsertCell y (colInsert x T)).1 ≤ (colInsertCell x T).1 := by
  simpa [colInsertCell_fst, transposeTableau_colInsert hT x] using colInsertCols_row_le_of_le
    (fun _ _ hij ↦ sortedGE_getD_length_le
      (isTableauCols_transposeTableau hT).sortedGE_map_length hij) hyx
end Monotonicity

/-! ### 4. Concrete Non-Vacuity Witnesses -/

section Witnesses
private theorem canonicalRows_ofRowLens {l : List ℕ} (hl : l.SortedGE) (hpos : ∀ x ∈ l, 0 < x) :
    (YoungDiagram.ofRowLens l hl).canonicalRows =
      (List.range l.length).map fun i ↦ List.replicate (l.getD i 0) i := by
  have hlens : (YoungDiagram.ofRowLens l hl).rowLens = l :=
    YoungDiagram.rowLens_ofRowLens_eq_self hpos
  simp [YoungDiagram.canonicalRows, show (YoungDiagram.ofRowLens l hl).colLen 0 = l.length by
    simpa using congrArg List.length hlens, fun i ↦ show (YoungDiagram.ofRowLens l hl).rowLen i =
      l.getD i 0 by rw [← YoungDiagram.getD_rowLens, hlens]]

private theorem isTab2 (r₁ r₂ : List ℕ) (h₁ : r₁ ≠ []) (hs₁ : r₁.SortedLE) (h₂ : r₂ ≠ [])
    (hs₂ : r₂.SortedLE) (hab : r₁.IsRowAbove r₂) : ([r₁, r₂]).IsTableauRows :=
  List.isTableauRows_cons.mpr ⟨h₁, hs₁, hab, List.isTableauRows_cons.mpr
    ⟨h₂, hs₂, List.isRowAbove_nil _, List.isTableauRows_nil⟩⟩

theorem insertionTableau_eq_canonicalRows_witness :
    let μ := YoungDiagram.ofRowLens [2, 2, 1] (by decide)
    insertionTableau ([1, 0, 2, 1, 0] : List ℕ) = μ.canonicalRows ∧
      insertionTableau ([0, 1, 1, 0] : List ℕ) ≠
        (YoungDiagram.ofRowLens [2, 2] (by decide)).canonicalRows := by
  have hc₁ : (YoungDiagram.ofRowLens [2, 2, 1] (by decide)).canonicalRows = [[0, 0], [1, 1], [2]] :=
    by rw [canonicalRows_ofRowLens (by decide) (by decide)]; decide
  refine ⟨by rw [hc₁, insertionTableau_eq_foldl]; simp [rowInsert_nil, rowInsert_cons_of_eq_none,
    rowInsert_cons_of_eq_some, rowBump_cons_of_le, rowBump_cons_of_lt, rowBump_nil], fun h ↦ ?_⟩
  have hlat := ((YoungDiagram.insertionTableau_eq_canonicalRows_iff _ _).mp h).1
  have hcnt := List.isLatticeWord_iff.mp hlat [0, 1, 1] ⟨[0], by decide⟩ 0; simp at hcnt

theorem colInsertEquiv_witness :
    ∃ hT : (([[1, 2], [2, 3]] : List (List ℕ))).IsTableauRows,
      let res := colInsertEquiv (⟨[[1, 2], [2, 3]], hT⟩, (1 : ℕ))
      (res : List (List ℕ) × ℕ × ℕ) = ([[1, 1, 2], [2, 3]], (0, 2)) ∧
        (colInsertEquiv.symm res).1.val = [[1, 2], [2, 3]] ∧ (colInsertEquiv.symm res).2 = 1 := by
  have hT := isTab2 [1, 2] [2, 3] (by simp) (by decide) (by simp) (by decide) ⟨by decide, by decide⟩
  have hsymm := colInsertEquiv.symm_apply_apply (⟨[[1, 2], [2, 3]], hT⟩, (1 : ℕ))
  exact ⟨hT, by simp [colInsertEquiv_apply_coe, show colInsert (1 : ℕ) [[1, 2], [2, 3]] =
    [[1, 1, 2], [2, 3]] from by decide, show colInsertCell (1 : ℕ) [[1, 2], [2, 3]] = (0, 2)
    from by decide], congrArg (fun p ↦ p.1.val) hsymm, congrArg Prod.snd hsymm⟩

theorem colInsertCell_monotone_witness :
    let T : List (List ℕ) := [[1, 3], [2]]
    colInsertCell 1 T = (0, 2) ∧ colInsertCell 2 (colInsert 1 T) = (1, 1) ∧
      colInsertCell 0 (colInsert 1 T) = (0, 3) ∧
      (colInsertCell 2 (colInsert 1 T)).2 ≤ (colInsertCell 1 T).2 ∧
      (colInsertCell 1 T).1 < (colInsertCell 2 (colInsert 1 T)).1 ∧
      (colInsertCell 1 T).2 < (colInsertCell 0 (colInsert 1 T)).2 ∧
      (colInsertCell 0 (colInsert 1 T)).1 ≤ (colInsertCell 1 T).1 := by
  have hT := isTab2 [1, 3] [2] (by simp) (by decide) (by simp) (by decide) ⟨by decide, by decide⟩
  exact ⟨by decide, by decide, by decide, colInsertCell_snd_le_of_lt hT (by decide : (1 : ℕ) < 2),
    colInsertCell_fst_lt_of_lt hT (by decide : (1 : ℕ) < 2),
    colInsertCell_snd_lt_of_le hT (by decide : (0 : ℕ) ≤ 1),
    colInsertCell_fst_le_of_le hT (by decide : (0 : ℕ) ≤ 1)⟩
end Witnesses

end Plactic
