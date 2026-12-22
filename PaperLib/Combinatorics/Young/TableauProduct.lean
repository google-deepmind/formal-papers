/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.Young.TwoColumnBumping
public import TauCeti.Combinatorics.Young.LittlewoodRichardson.Basic
import TauCeti.Combinatorics.Young.Addable

/-!
# Littlewood--Richardson Product Bijection via Column Insertion

Formalizes the explicit column-insertion Littlewood--Richardson product bijection
`SemistandardYoungTableau.prodLREquiv`:
`SemistandardYoungTableau β₀ × SemistandardYoungTableau β₁ ≃`
`Σ γ : YoungDiagram, SemistandardYoungTableau γ × TauCeti.LRTableau β₀ γ β₁`,
together with its row-list, insertion-tableau, content, and cardinality identities, under standard
Lean axioms.

## References

* Ernesto Vallejo, Pedro David Sánchez Salazar, *On the computation of Kronecker coefficients I:
  column-row polytopes*, arXiv:2510.16278 (2025) (source licensed under CC BY 4.0).
-/

public section

/-! ### 3. Explicit Column-Insertion Littlewood--Richardson Product Bijection -/

namespace SemistandardYoungTableau
private abbrev SSYT := SemistandardYoungTableau

private abbrev Skew := TauCeti.SkewSemistandardYoungTableau

private abbrev LR := TauCeti.LRTableau
open Plactic (colInsert colInsertCell colInsertEquiv colInsertEquiv_apply_coe
  isCorner_tableauShape_iff colInsertCell_fst_lt_of_lt
  colInsertCell_snd_le_of_lt colInsertCell_fst_le_of_le colInsertCell_le_of_le
  le_of_colInsertCell_snd_lt flatten_colInsert_perm)
open TauCeti.SkewSemistandardYoungTableau (rowCount_def isLatticeWord_readingWord_iff
  eraseCorner_apply content_eraseCorner readingWord_eraseCorner)
open YoungDiagram (mem_iff_lt_rowLen mem_iff_lt_colLen up_left_mem mem_cells colLen_le_of_le
  rowLen_eq_zero_iff erase_le ofRowLens rowLen_ofRowLens rowLens_ofRowLens_eq_self
  length_rowLens)
open Finset (mem_filter mem_range Ico mem_Ico mem_insert mem_sdiff)
open List (getD_eq_getElem getElem_take getElem_ofFn length_ofFn length_take take_length
  foldr_cons foldr_append foldr_reverse length_cons range'_succ)
private abbrev Tab := {T : List (List ℕ) // T.IsTableauRows}

private abbrev sh (T : Tab) := T.val.tableauShape T.property

private abbrev insR (w : List ℕ) (T : List (List ℕ)) := w.foldl (fun V x ↦ colInsert x V) T

section ColumnShift
private theorem msd {a b : YoungDiagram} {c : ℕ × ℕ} :
    c ∈ a.cells \ b.cells ↔ c ∈ a ∧ c ∉ b := by simp [mem_sdiff, mem_cells]

private def shC (β : YoungDiagram) : YoungDiagram where
  cells := β.cells.filter fun c ↦ (c.1, c.2 + 1) ∈ β
  isLowerSet _ _ h hb := by
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, mem_cells] at hb ⊢
    exact ⟨β.isLowerSet h hb.1, β.isLowerSet (Prod.mk_le_mk.mpr ⟨h.1, Nat.succ_le_succ h.2⟩) hb.2⟩

private theorem mShC {β : YoungDiagram} {i j : ℕ} : (i, j) ∈ shC β ↔ (i, j + 1) ∈ β := by
  rw [← mem_cells]; simp only [shC, mem_filter, mem_cells, and_iff_right_iff_imp]
  exact fun h ↦ β.up_left_mem le_rfl (Nat.le_succ j) h

private theorem shC_rL (β : YoungDiagram) (i : ℕ) : (shC β).rowLen i = β.rowLen i - 1 :=
  eq_of_forall_lt_iff fun _ ↦ by rw [← mem_iff_lt_rowLen, mShC, mem_iff_lt_rowLen]; omega

private theorem shC_cL (β : YoungDiagram) : (shC β).colLen 0 ≤ β.colLen 0 :=
  colLen_le_of_le (fun ⟨_, _⟩ h ↦ β.up_left_mem le_rfl (Nat.le_succ _) (mShC.mp h)) 0

private theorem bot_rL0 {β : YoungDiagram} (h : β.rowLen 0 = 0) : β = ⊥ := by
  ext ⟨i, j⟩; simp only [mem_cells, YoungDiagram.notMem_bot, iff_false]; intro hm
  have := (mem_iff_lt_rowLen.mp hm).trans_le (β.rowLen_anti 0 i (Nat.zero_le i)); omega

private def c0 {β : YoungDiagram} (P : SSYT β) : List ℕ :=
  List.ofFn fun i : Fin (β.colLen 0) ↦ P i 0

private theorem len_c0 {β : YoungDiagram} (P : SSYT β) : (c0 P).length = β.colLen 0 := by simp [c0]

private theorem get_c0 {β : YoungDiagram} (P : SSYT β) {i : ℕ} (hi : i < (c0 P).length) :
    (c0 P)[i]'hi = P i 0 := by simp [c0]

private theorem sLT_c0 {β : YoungDiagram} (P : SSYT β) : (c0 P).SortedLT :=
  List.sortedLT_iff_pairwise.mpr <| List.pairwise_ofFn.mpr fun _ j hij ↦
    P.col_strict hij (mem_iff_lt_colLen.mpr j.isLt)

private def shT {β : YoungDiagram} (P : SSYT β) : SSYT (shC β) where
  entry i j := if (i, j) ∈ shC β then P i (j + 1) else 0
  row_weak' {i j₁ j₂} hj h2 := by
    simp only [(shC β).up_left_mem le_rfl hj.le h2, h2, ↓reduceIte]
    exact P.row_weak (Nat.succ_lt_succ hj) (mShC.mp h2)
  col_strict' {i₁ i₂ j} hi h2 := by
    simp only [(shC β).up_left_mem hi.le le_rfl h2, h2, ↓reduceIte]
    exact P.col_strict hi (mShC.mp h2)
  zeros' h := ite_eq_right fun hm ↦ absurd hm h

private theorem shT_ap {β : YoungDiagram} (P : SSYT β) (i j : ℕ) :
    shT P i j = if (i, j) ∈ shC β then P i (j + 1) else 0 := rfl

private theorem c0_le_shT {β : YoungDiagram} (P : SSYT β) (i : ℕ) (hi : i < (shC β).colLen 0) :
    (c0 P)[i]'(by rw [len_c0]; exact hi.trans_le (shC_cL β)) ≤
      (c0 (shT P))[i]'(by rw [len_c0]; exact hi) := by
  have hm : (i, 0) ∈ shC β := mem_iff_lt_colLen.mpr hi
  rw [get_c0, get_c0, shT_ap, ite_eq_left hm]; exact P.row_weak Nat.zero_lt_one (mShC.mp hm)

private def csT (β : YoungDiagram) (col : List ℕ) (hl : col.length = β.colLen 0) (hs : col.SortedLT)
    (P' : SSYT (shC β)) (hr0 : ∀ i (hi : i < (shC β).colLen 0),
      col[i]'(hi.trans_le ((shC_cL β).trans_eq hl.symm)) ≤ P' i 0) : SSYT β where
  entry i j := if (i, j) ∈ β then match j with | 0 => col.getD i 0 | j + 1 => P' i j else 0
  row_weak' {i j₁ j₂} hj h2 := by
    simp only [β.up_left_mem le_rfl hj.le h2, h2, ↓reduceIte]; rcases j₂ with _ | j₂; · omega
    have h2s := mShC.mpr h2; rcases j₁ with _ | j₁
    · have hi := mem_iff_lt_colLen.mp ((shC β).up_left_mem le_rfl (Nat.zero_le j₂) h2s)
      rw [getD_eq_getElem _ _ (hi.trans_le ((shC_cL β).trans_eq hl.symm))]
      exact (hr0 i hi).trans (P'.row_weak_of_le (Nat.zero_le j₂) h2s)
    · exact P'.row_weak (Nat.lt_of_succ_lt_succ hj) h2s
  col_strict' {i₁ i₂ j} hi h2 := by
    simp only [β.up_left_mem hi.le le_rfl h2, h2, ↓reduceIte]; rcases j with _ | j
    · have hi2 : i₂ < col.length := hl ▸ mem_iff_lt_colLen.mp h2
      rw [getD_eq_getElem _ _ (hi.trans hi2), getD_eq_getElem _ _ hi2]
      exact (List.pairwise_iff_getElem.mp hs.pairwise) i₁ i₂ (hi.trans hi2) hi2 hi
    · exact P'.col_strict hi (mShC.mpr h2)
  zeros' h := ite_eq_right fun hm ↦ absurd hm h

private theorem csT_ap {β : YoungDiagram} (col : List ℕ) (hl : col.length = β.colLen 0)
    (hs : col.SortedLT) (P' : SSYT (shC β)) (hr0) (i j : ℕ) : csT β col hl hs P' hr0 i j =
      if (i, j) ∈ β then match j with | 0 => col.getD i 0 | j + 1 => P' i j else 0 := rfl

private theorem c0_csT {β : YoungDiagram} (col : List ℕ) (hl : col.length = β.colLen 0)
    (hs : col.SortedLT) (P' : SSYT (shC β)) (hr0) : c0 (csT β col hl hs P' hr0) = col :=
  List.ext_getElem (by rw [len_c0, hl]) fun i _ hi₂ ↦ by
    rw [get_c0, csT_ap, ite_eq_left (mem_iff_lt_colLen.mpr (hl ▸ hi₂)), getD_eq_getElem _ _ hi₂]

private theorem shT_csT {β : YoungDiagram} (col : List ℕ) (hl : col.length = β.colLen 0)
    (hs : col.SortedLT) (P' : SSYT (shC β)) (hr0) : shT (csT β col hl hs P' hr0) = P' :=
  ext fun i j ↦ by by_cases hm : (i, j) ∈ shC β <;> simp [shT_ap, csT_ap, hm, P'.zeros, mShC.mp]

private theorem len_tr {β : YoungDiagram} (P : SSYT β) :
    (Plactic.transposeTableau P.toRows).length = β.rowLen 0 := by
  rw [Plactic.length_transposeTableau]; rcases Nat.eq_zero_or_pos (β.rowLen 0) with h0 | hp
  · obtain rfl := bot_rL0 h0; simp
  · have hc0 : 0 < P.toRows.length := P.length_toRows.symm ▸ mem_iff_lt_colLen.mp
      (mem_iff_lt_rowLen.mpr hp)
    obtain ⟨_, _, hrs⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos hc0)
    rw [show P.toRows.headD [] = P.toRows.getD 0 [] from by rw [hrs]; rfl, P.length_getD_toRows 0]

private theorem tr_pos {β : YoungDiagram} (hp : 0 < β.rowLen 0) (P : SSYT β) :
    Plactic.transposeTableau P.toRows = c0 P :: Plactic.transposeTableau (shT P).toRows := by
  have hl : (Plactic.transposeTableau P.toRows).length =
      (c0 P :: Plactic.transposeTableau (shT P).toRows).length := by
    rw [len_tr, length_cons, len_tr, shC_rL]; omega
  refine List.ext_getElem hl fun k hk₁ hk₂ ↦ ?_
  rw [← getD_eq_getElem _ [] hk₁, ← getD_eq_getElem _ [] hk₂]; cases k with
  | zero =>
    rw [List.getD_cons_zero]; refine List.ext_getElem? fun i ↦ ?_
    rw [Plactic.getElem?_getD_transposeTableau P.isTableauRows_toRows.sortedGE_map_length,
      P.getElem?_getD_toRows]
    by_cases hi : i < β.colLen 0
    · simp [mem_iff_lt_colLen.mpr hi, len_c0, hi, get_c0]
    · rw [ite_eq_right fun h ↦ hi (mem_iff_lt_colLen.mp h),
        List.getElem?_eq_none (by rw [len_c0]; exact not_lt.mp hi)]
  | succ k =>
    rw [List.getD_cons_succ]; refine List.ext_getElem? fun i ↦ ?_
    rw [Plactic.getElem?_getD_transposeTableau P.isTableauRows_toRows.sortedGE_map_length,
      Plactic.getElem?_getD_transposeTableau (shT P).isTableauRows_toRows.sortedGE_map_length,
      P.getElem?_getD_toRows, (shT P).getElem?_getD_toRows]
    by_cases hm : (i, k + 1) ∈ β <;>
      simp [hm, mShC.mpr, show (i, k) ∈ shC β ↔ (i, k + 1) ∈ β from mShC, shT_ap]

private theorem cw_pos {β : YoungDiagram} (hp : 0 < β.rowLen 0) (P : SSYT β) :
    P.colWord = (c0 P).reverse ++ (shT P).colWord := by
  rw [colWord_def, colWord_def, tr_pos hp P, Plactic.colReadingWord_cons]
end ColumnShift

section SkewAndInsertHelpers
private def skC {inner o₁ o₂ : YoungDiagram} (h : o₁ = o₂) (T : Skew inner o₁) : Skew inner o₂ where
  entry := T; le := h ▸ T.le; row_weak' hj h₁ h₂ := T.row_weak' hj h₁ (h ▸ h₂)
  col_strict' hi h₁ h₂ := T.col_strict' hi h₁ (h ▸ h₂)
  zeros_inner' h₁ := T.zeros_of_mem_inner h₁; zeros' h₁ := T.zeros (h ▸ h₁)

private theorem skC_ap {inner o₁ o₂ : YoungDiagram} (h : o₁ = o₂) (T : Skew inner o₁) (i j : ℕ) :
    skC h T i j = T i j := rfl

private theorem skC_cnt {inner o₁ o₂ : YoungDiagram} (h : o₁ = o₂) (T : Skew inner o₁) (a : ℕ) :
    (skC h T).content a = T.content a := by subst h; congr 1

private theorem skC_rw {inner o₁ o₂ : YoungDiagram} (h : o₁ = o₂) (T : Skew inner o₁) :
    (skC h T).readingWord = T.readingWord := by subst h; congr 1

private theorem skC_rm {inner o₁ o₂ : YoungDiagram} (h : o₁ = o₂) (T : Skew inner o₁) {k : ℕ}
    (hk₁ : 0 < T.content k) (hk₂ : 0 < (skC h T).content k) :
    (skC h T).rightmostCell k hk₂ = T.rightmostCell k hk₁ := by subst h; rfl

private def lrC {β₀ β₁ γ₁ γ₂ : YoungDiagram} (h : γ₁ = γ₂) (S : LR β₀ γ₁ β₁) : LR β₀ γ₂ β₁ :=
  ⟨skC h S.val, by subst h; exact S.property.1, by subst h; exact S.property.2⟩

private theorem isTR_l {T : List (List ℕ)} (hT : T.IsTableauRows) (w : List ℕ) :
    (insR w T).IsTableauRows := by
  induction w generalizing T with | nil => exact hT | cons x _ ih => exact ih (hT.colInsert x)

private theorem isTR_r {T : List (List ℕ)} (hT : T.IsTableauRows) (w : List ℕ) :
    (w.foldr colInsert T).IsTableauRows := by
  induction w with | nil => exact hT | cons x _ ih => exact ih.colInsert x

private theorem ins_tk (T₀ : List (List ℕ)) {col : List ℕ} {k : ℕ} (hk : k < col.length) :
    insR (col.take (k + 1)) T₀ = colInsert col[k] (insR (col.take k) T₀) := by
  rw [insR, List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, List.foldl_concat]

private theorem addCell_eq {T : List (List ℕ)} (hT : T.IsTableauRows) (x : ℕ) :
    (T.tableauShape hT).IsAddable (colInsertCell x T) ∧
      (T.tableauShape hT).addCell (colInsertCell x T) =
        (colInsert x T).tableauShape (hT.colInsert x) := by
  set γ' := (colInsert x T).tableauShape (hT.colInsert x); set rc := colInsertCell x T
  have hc : γ'.IsCorner rc := Plactic.isCorner_colInsertCell hT x
  have hn : rc ∉ T.tableauShape hT := fun hm ↦ by
    have hs : γ' = T.tableauShape hT := by
      ext ⟨a, b⟩; simp only [mem_cells]
      rw [show γ' = _ from rfl, Plactic.mem_tableauShape_colInsert_iff hT x]
      exact ⟨fun h ↦ h.elim id (· ▸ hm), Or.inl⟩
    have hcd := congrArg YoungDiagram.card hs
    rw [List.card_tableauShape, List.card_tableauShape, (flatten_colInsert_perm hT x).length_eq,
      length_cons] at hcd; omega
  have he : T.tableauShape hT = γ'.erase rc := by
    ext ⟨a, b⟩; simp only [mem_cells]
    rw [hc.mem_erase_iff, show γ' = _ from rfl, Plactic.mem_tableauShape_colInsert_iff hT x]
    exact ⟨fun h ↦ ⟨Or.inl h, fun heq ↦ hn (heq ▸ h)⟩, fun ⟨h, hne⟩ ↦ h.resolve_right hne⟩
  exact ⟨he ▸ hc.isAddable_erase, he ▸ hc.addCell_erase⟩

private theorem cFst_lt {T₀ : List (List ℕ)} (hT₀ : T₀.IsTableauRows) {col : List ℕ}
    (hc : col.SortedLT) {i k : ℕ} (hik : i < k) (hk : k < col.length) :
    (colInsertCell (col[i]'(hik.trans hk)) (insR (col.take i) T₀)).1 <
      (colInsertCell (col[k]'hk) (insR (col.take k) T₀)).1 := by
  induction k with | zero => omega | succ k ih =>
    have hlt := colInsertCell_fst_lt_of_lt (isTR_l hT₀ (col.take k))
      ((List.pairwise_iff_getElem.mp hc.pairwise) k (k + 1) (Nat.lt_of_succ_lt hk) hk
        (Nat.lt_succ_self k))
    rw [← ins_tk T₀ (Nat.lt_of_succ_lt hk)] at hlt
    rcases (Nat.lt_succ_iff.mp hik).eq_or_lt with rfl | hi
    · exact hlt
    · exact (ih hi (Nat.lt_of_succ_lt hk)).trans hlt

private theorem cSnd_le {T₀ : List (List ℕ)} (hT₀ : T₀.IsTableauRows) {col : List ℕ}
    (hc : col.SortedLT) {i k : ℕ} (hik : i ≤ k) (hk : k < col.length) :
    (colInsertCell (col[k]'hk) (insR (col.take k) T₀)).2 ≤
      (colInsertCell (col[i]'(hik.trans_lt hk)) (insR (col.take i) T₀)).2 := by
  induction k with | zero => obtain rfl := Nat.le_zero.mp hik; exact le_rfl | succ k ih =>
    rcases hik.eq_or_lt with rfl | hi
    · exact le_rfl
    · have hle := colInsertCell_snd_le_of_lt (isTR_l hT₀ (col.take k))
        ((List.pairwise_iff_getElem.mp hc.pairwise) k (k + 1) (Nat.lt_of_succ_lt hk) hk
          (Nat.lt_succ_self k))
      rw [← ins_tk T₀ (Nat.lt_of_succ_lt hk)] at hle
      exact hle.trans (ih (Nat.lt_succ_iff.mp hi) (Nat.lt_of_succ_lt hk))
end SkewAndInsertHelpers

section ForwardConstruction
private def pRows {β₀ β₁ : YoungDiagram} (P₀ : SSYT β₀) (P₁ : SSYT β₁) : List (List ℕ) :=
  P₁.colWord.foldr colInsert P₀.toRows

private theorem isTR_pR {β₀ β₁ : YoungDiagram} (P₀ : SSYT β₀) (P₁ : SSYT β₁) :
    (pRows P₀ P₁).IsTableauRows := isTR_r P₀.isTableauRows_toRows _

private def pSh {β₀ β₁ : YoungDiagram} (P₀ : SSYT β₀) (P₁ : SSYT β₁) : YoungDiagram :=
  (pRows P₀ P₁).tableauShape (isTR_pR P₀ P₁)

private theorem pR_c0 {β₀ β₁ : YoungDiagram} (hp : 0 < β₁.rowLen 0) (P₀ : SSYT β₀)
    (P₁ : SSYT β₁) : pRows P₀ P₁ = insR (c0 P₁) (pRows P₀ (shT P₁)) := by
  rw [pRows, cw_pos hp P₁, foldr_append, foldr_reverse]; rfl

private abbrev BaseD (β₀ β₁ : YoungDiagram) (Tb : List (List ℕ)) (hTb : Tb.IsTableauRows)
    (Sb : LR β₀ (Tb.tableauShape hTb) (shC β₁)) (c₀ : List ℕ) (hl0 : c₀.length = β₁.colLen 0) :=
  0 < (shC β₁).colLen 0 →
    ∃ (Tp : List (List ℕ)) (c1 : List ℕ) (hl1 : c1.length = (shC β₁).colLen 0),
    Tp.IsTableauRows ∧ c1.SortedLT ∧ Tb = insR c1 Tp ∧
    (∀ m (hm : m < c1.length), c₀[m]'(hm.trans_le (hl1 ▸ (shC_cL β₁).trans_eq hl0.symm)) ≤
      c1[m]'hm) ∧ ∀ m (hm : m < c1.length), ∃ hS : 0 < Sb.val.content m,
        Sb.val.rightmostCell m hS = colInsertCell (c1[m]'hm) (insR (c1.take m) Tp)

private abbrev sT (Tb : List (List ℕ)) (col₀ : List ℕ) (k : ℕ) := insR (col₀.take k) Tb

private abbrev sS {Tb : List (List ℕ)} (hTb : Tb.IsTableauRows) (col₀ : List ℕ) (k : ℕ) :=
  (sT Tb col₀ k).tableauShape (isTR_l hTb _)

private abbrev sC (Tb : List (List ℕ)) (col₀ : List ℕ) (m : ℕ) (hm : m < col₀.length) :=
  colInsertCell (col₀[m]'hm) (sT Tb col₀ m)

private theorem sS_add {Tb : List (List ℕ)} (hTb : Tb.IsTableauRows) (col₀ : List ℕ) {k : ℕ}
    (hk : k < col₀.length) : (sS hTb col₀ k).IsAddable (sC Tb col₀ k hk) ∧
      (sS hTb col₀ k).addCell (sC Tb col₀ k hk) = sS hTb col₀ (k + 1) := by
  have h := addCell_eq (isTR_l hTb (col₀.take k)) col₀[k]
  exact ⟨h.1, by simpa only [sS, sT, ins_tk Tb hk] using h.2⟩

private theorem sS_le {Tb : List (List ℕ)} (hTb : Tb.IsTableauRows) (col₀ : List ℕ) {a b : ℕ}
    (hab : a ≤ b) (hb : b ≤ col₀.length) : sS hTb col₀ a ≤ sS hTb col₀ b := by
  induction b with | zero => obtain rfl := Nat.le_zero.mp hab; exact le_rfl | succ b ih =>
    rcases hab.eq_or_lt with rfl | hlt; · exact le_rfl
    obtain ⟨ha, he⟩ := sS_add hTb col₀ hb
    exact (ih (Nat.lt_succ_iff.mp hlt) (Nat.le_of_succ_le hb)).trans
      (he ▸ fun _ hc ↦ ha.mem_addCell_iff.mpr (Or.inl hc))

private theorem sC_nmem {β₀ : YoungDiagram} {Tb : List (List ℕ)} {hTb : Tb.IsTableauRows}
    (Sb : Skew β₀ (Tb.tableauShape hTb)) (col₀ : List ℕ) {k : ℕ} (hk : k < col₀.length) :
    sC Tb col₀ k hk ∉ β₀ := fun h ↦
  (sS_add hTb col₀ hk).1.notMem (sS_le hTb col₀ (Nat.zero_le k) hk.le (Sb.le h))

private theorem mem_sS {Tb : List (List ℕ)} (hTb : Tb.IsTableauRows) (col₀ : List ℕ) {k : ℕ}
    (hk : k ≤ col₀.length) (c : ℕ × ℕ) : c ∈ sS hTb col₀ k ↔ c ∈ Tb.tableauShape hTb ∨
      ∃ m, ∃ hm : m < k, c = sC Tb col₀ m (hm.trans_le hk) := by
  induction k with | zero => simp [sS, sT] | succ k ih =>
    obtain ⟨ha, he⟩ := sS_add hTb col₀ hk; rw [← he, ha.mem_addCell_iff, ih (Nat.le_of_succ_le hk)]
    exact ⟨by rintro ((h | ⟨m, hm, rfl⟩) | rfl); exacts [Or.inl h,
        Or.inr ⟨m, Nat.lt_succ_of_lt hm, rfl⟩, Or.inr ⟨k, Nat.lt_succ_self k, rfl⟩],
      by rintro (h | ⟨m, hm, rfl⟩); · exact Or.inl (Or.inl h)
         rcases (Nat.lt_succ_iff.mp hm).eq_or_lt with rfl | hmk
         exacts [Or.inr rfl, Or.inl (Or.inr ⟨m, hmk, rfl⟩)]⟩

private theorem base_cmp {β₀ β₁ : YoungDiagram} {Tb : List (List ℕ)} {hTb : Tb.IsTableauRows}
    {Sb : LR β₀ (Tb.tableauShape hTb) (shC β₁)} {col₀ : List ℕ}
    {hl0 : col₀.length = β₁.colLen 0} (hs0 : col₀.SortedLT)
    (hb : BaseD β₀ β₁ Tb hTb Sb col₀ hl0) {i : ℕ} (hi : i < col₀.length) {c : ℕ × ℕ}
    (hc : c ∈ (Tb.tableauShape hTb).cells \ β₀.cells) (hik : i ≤ Sb.val c.1 c.2) :
    c.2 < (sC Tb col₀ i hi).2 ∧ (i < Sb.val c.1 c.2 → (sC Tb col₀ i hi).1 < c.1) := by
  set k := Sb.val c.1 c.2
  have hk_pos : 0 < Sb.val.content k :=
    Sb.val.content_apply k ▸ Finset.card_pos.mpr ⟨c, mem_filter.mpr ⟨hc, rfl⟩⟩
  rw [congrFun Sb.property.1 k] at hk_pos
  have hk_col := mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr hk_pos)
  obtain ⟨Tp, c1, hl1, hTp, hs1, hTb_eq, hcle, hrm⟩ := hb (Nat.zero_lt_of_lt hk_col)
  have hk_len : k < c1.length := hl1 ▸ hk_col
  have hcmp : (sC Tb col₀ i hi).1 ≤ (colInsertCell c1[i] (insR (c1.take i) Tp)).1 ∧
      (colInsertCell c1[i] (insR (c1.take i) Tp)).2 < (sC Tb col₀ i hi).2 := by
    simpa [sT, hTb_eq] using colInsertCell_le_of_le hTp hs1 hs0 (hik.trans_lt hk_len) hi
      fun m hmy _ _ ↦ hcle m hmy
  obtain ⟨hkS, hk_rm⟩ := hrm k hk_len; refine ⟨?_, fun hlt ↦ ?_⟩
  · have := cSnd_le hTp hs1 hik hk_len; have := Sb.val.snd_le_rightmostCell hkS hc rfl
    rw [← hk_rm] at *; omega
  · have := cFst_lt hTp hs1 hlt hk_len; have := Sb.val.rightmostCell_fst_le hkS hc rfl
    rw [← hk_rm] at *; omega

private def ov (Tb : List (List ℕ)) (col₀ : List ℕ) (Sb : ℕ → ℕ → ℕ) (i j : ℕ) : ℕ → ℕ
  | 0 => Sb i j
  | k + 1 => if h : k < col₀.length then
      if (i, j) = sC Tb col₀ k h then k else ov Tb col₀ Sb i j k
    else ov Tb col₀ Sb i j k

private theorem ov_mem {Tb : List (List ℕ)} (hTb : Tb.IsTableauRows) (col₀ : List ℕ)
    (Sb : ℕ → ℕ → ℕ) {k n : ℕ} (hkn : k ≤ n) (hn : n ≤ col₀.length) {i j : ℕ}
    (hm : (i, j) ∈ sS hTb col₀ k) : ov Tb col₀ Sb i j n = ov Tb col₀ Sb i j k := by
  induction n with | zero => obtain rfl := Nat.le_zero.mp hkn; rfl | succ n ih =>
    rcases hkn.eq_or_lt with rfl | hlt; · rfl
    have hne : (i, j) ≠ sC Tb col₀ n hn := fun h ↦ (sS_add hTb col₀ hn).1.notMem
      (h ▸ sS_le hTb col₀ (Nat.lt_succ_iff.mp hlt) (Nat.le_of_succ_le hn) hm)
    simp only [ov, dite_eq_left (show n < col₀.length from hn), ite_eq_right hne]
    exact ih (Nat.lt_succ_iff.mp hlt) (Nat.le_of_succ_le hn)

private theorem ov_sC {Tb : List (List ℕ)} (hTb : Tb.IsTableauRows) (col₀ : List ℕ)
    (Sb : ℕ → ℕ → ℕ) {m n : ℕ} (hm : m < n) (hn : n ≤ col₀.length) :
    ov Tb col₀ Sb (sC Tb col₀ m (hm.trans_le hn)).1
      (sC Tb col₀ m (hm.trans_le hn)).2 n = m := by
  rw [ov_mem hTb col₀ Sb hm hn ((mem_sS hTb col₀ (hm.trans_le hn) _).mpr
    (Or.inr ⟨m, Nat.lt_succ_self m, rfl⟩)), ov, dite_eq_left (hm.trans_le hn), ite_eq_left rfl]

private theorem ov_nmem (Tb : List (List ℕ)) (hTb : Tb.IsTableauRows) (col₀ : List ℕ)
    (Sb : ℕ → ℕ → ℕ) {k i j : ℕ} (hk : k ≤ col₀.length) (hnot : (i, j) ∉ sS hTb col₀ k) :
    ov Tb col₀ Sb i j k = Sb i j := by
  induction k with | zero => rfl | succ k ih =>
    have hne : (i, j) ≠ sC Tb col₀ k hk := fun h ↦
      hnot ((mem_sS hTb col₀ hk _).mpr (Or.inr ⟨k, Nat.lt_succ_self k, h⟩))
    simp only [ov, dite_eq_left (show k < col₀.length from hk), ite_eq_right hne]
    exact ih (Nat.le_of_succ_le hk) fun h ↦ hnot (sS_le hTb col₀ (Nat.le_succ k) hk h)

private theorem ov_base {Tb : List (List ℕ)} (hTb : Tb.IsTableauRows) (col₀ : List ℕ)
    (Sb : ℕ → ℕ → ℕ) {n i j : ℕ} (hn : n ≤ col₀.length) (hm : (i, j) ∈ Tb.tableauShape hTb) :
    ov Tb col₀ Sb i j n = Sb i j := ov_mem hTb col₀ Sb (Nat.zero_le n) hn hm

private theorem ov_rCnt {β₀ : YoungDiagram} {Tb : List (List ℕ)} (hTb : Tb.IsTableauRows)
    (Sb : Skew β₀ (Tb.tableauShape hTb)) (col₀ : List ℕ) (k : ℕ) (hk : k ≤ col₀.length)
    (r m : ℕ) : ((Ico (β₀.rowLen r) ((sS hTb col₀ k).rowLen r)).filter fun j ↦
      ov Tb col₀ (⇑Sb) r j k = m).card = Sb.rowCount r m +
      if hm : m < k then if r = (sC Tb col₀ m (hm.trans_le hk)).1 then 1 else 0 else 0 := by
  induction k with | zero => simp [rowCount_def, ov, sS, sT]; rfl | succ k ih =>
    have hk' := Nat.le_of_succ_le hk; obtain ⟨hadd, heq⟩ := sS_add hTb col₀ hk
    let rc := sC Tb col₀ k hk; let A := Ico (β₀.rowLen r) ((sS hTb col₀ k).rowLen r)
    have hfilt : A.filter (fun j ↦ ov Tb col₀ (⇑Sb) r j (k + 1) = m) =
        A.filter (fun j ↦ ov Tb col₀ (⇑Sb) r j k = m) := Finset.filter_congr fun j hj ↦ by
      have hne : (r, j) ≠ rc := fun h ↦ hadd.notMem <| by
        dsimp only [rc] at h; rw [← h]; exact mem_iff_lt_rowLen.mpr (mem_Ico.mp hj).2
      rw [ov, dite_eq_left (show k < col₀.length from hk), ite_eq_right hne]
    rw [← heq, hadd.rowLen_addCell]; by_cases hr : rc.1 = r
    · rcases hr with rfl; have hrow := hadd.snd_eq_rowLen.symm
      have hle_in : β₀.rowLen rc.1 ≤ (sS hTb col₀ k).rowLen rc.1 :=
        hrow ▸ not_lt.mp fun h ↦ sC_nmem Sb col₀ hk (mem_iff_lt_rowLen.mpr h)
      have hsplit : Ico (β₀.rowLen rc.1) ((sS hTb col₀ k).rowLen rc.1 + 1) =
          insert ((sS hTb col₀ k).rowLen rc.1) A := by
        ext; simp only [A, mem_Ico, mem_insert]; omega
      have hrc_eq : (rc.1, (sS hTb col₀ k).rowLen rc.1) = sC Tb col₀ k hk := Prod.ext rfl hrow
      have hval : ov Tb col₀ (⇑Sb) rc.1 ((sS hTb col₀ k).rowLen rc.1) (k + 1) = k := by
        rw [ov, dite_eq_left (show k < col₀.length from hk), ite_eq_left hrc_eq]
      rw [ite_eq_left rfl, hsplit, Finset.filter_insert, hfilt]
      rcases lt_trichotomy m k with hmk | rfl | hmk
      · rw [hval, ite_eq_right hmk.ne', ih hk', dite_eq_left hmk,
          dite_eq_left (hmk.trans (Nat.lt_succ_self k))]
      · rw [hval, ite_eq_left rfl, Finset.card_insert_of_notMem (by simp [A]), ih hk',
          dite_eq_right (Nat.lt_irrefl m), dite_eq_left (Nat.lt_succ_self m),
          ite_eq_left rfl, Nat.add_zero]
      · rw [hval, ite_eq_right hmk.ne, ih hk', dite_eq_right (not_lt.mpr hmk.le),
          dite_eq_right (by omega)]
    · rw [ite_eq_right hr, hfilt, ih hk']; rcases lt_trichotomy m k with hmk | rfl | hmk
      · simp [hmk, hmk.trans (Nat.lt_succ_self k)]
      · rw [dite_eq_right (Nat.lt_irrefl m), dite_eq_left (Nat.lt_succ_self m),
          ite_eq_right (Ne.symm hr)]
      · simp [not_lt.mpr hmk.le, show ¬ m < k + 1 by omega]

private def insSk {β₀ β₁ : YoungDiagram} (Tb : List (List ℕ)) (hTb : Tb.IsTableauRows)
    (Sb : LR β₀ (Tb.tableauShape hTb) (shC β₁)) (col₀ : List ℕ) (hl0 : col₀.length = β₁.colLen 0)
    (hs0 : col₀.SortedLT) (hb : BaseD β₀ β₁ Tb hTb Sb col₀ hl0) :
    Skew β₀ (sS hTb col₀ col₀.length) where
  entry i j := ov Tb col₀ (⇑Sb.val) i j col₀.length
  le := Sb.val.le.trans (sS_le hTb col₀ (Nat.zero_le _) le_rfl)
  row_weak' {i j₁ j₂} hj h1 h2 := by
    rcases (mem_sS hTb col₀ le_rfl (i, j₂)).mp h2 with h2b | ⟨m, hm, heq2⟩
    · have h1b := (Tb.tableauShape hTb).up_left_mem le_rfl hj.le h2b
      simpa only [ov_base hTb col₀ (⇑Sb.val) le_rfl h1b,
        ov_base hTb col₀ (⇑Sb.val) le_rfl h2b] using
        Sb.val.row_weak hj h2b
    · have hv2 : ov Tb col₀ (⇑Sb.val) i j₂ col₀.length = m := by
        have h := ov_sC hTb col₀ (⇑Sb.val) hm le_rfl; rwa [← heq2] at h
      rcases (mem_sS hTb col₀ le_rfl (i, j₁)).mp ((sS hTb col₀ col₀.length).up_left_mem
          le_rfl hj.le h2) with h1b | ⟨m', hm', heq1⟩
      · rw [ov_base hTb col₀ (⇑Sb.val) le_rfl h1b, hv2]; by_contra hlt; rw [not_le] at hlt
        exact absurd ((base_cmp hs0 hb hm (msd.mpr ⟨h1b, h1⟩) hlt.le).2 hlt)
          (by rw [congrArg Prod.fst heq2.symm]; exact Nat.lt_irrefl _)
      · have hi_eq : (sC Tb col₀ m' hm').1 = (sC Tb col₀ m hm).1 := by
          rw [← congrArg Prod.fst heq1, ← congrArg Prod.fst heq2]
        rcases lt_trichotomy m' m with hlt | rfl | hgt
        · exact absurd hi_eq (cFst_lt hTb hs0 hlt hm).ne
        · have := congrArg Prod.snd heq1; have := congrArg Prod.snd heq2; omega
        · exact absurd hi_eq (cFst_lt hTb hs0 hgt hm').ne'
  col_strict' {i₁ i₂ j} hi h1 h2 := by
    rcases (mem_sS hTb col₀ le_rfl (i₂, j)).mp h2 with h2b | ⟨m, hm, heq2⟩
    · have h1b := (Tb.tableauShape hTb).up_left_mem hi.le le_rfl h2b
      simpa only [ov_base hTb col₀ (⇑Sb.val) le_rfl h1b,
        ov_base hTb col₀ (⇑Sb.val) le_rfl h2b] using
        Sb.val.col_strict hi h1 h2b
    · have hv2 : ov Tb col₀ (⇑Sb.val) i₂ j col₀.length = m := by
        have h := ov_sC hTb col₀ (⇑Sb.val) hm le_rfl; rwa [← heq2] at h
      rcases (mem_sS hTb col₀ le_rfl (i₁, j)).mp ((sS hTb col₀ col₀.length).up_left_mem
          hi.le le_rfl h2) with h1b | ⟨m', hm', heq1⟩
      · rw [ov_base hTb col₀ (⇑Sb.val) le_rfl h1b, hv2]; by_contra hge; rw [not_lt] at hge
        exact (base_cmp hs0 hb hm (msd.mpr ⟨h1b, h1⟩) hge).1.ne (congrArg Prod.snd heq2.symm).symm
      · have hv1 : ov Tb col₀ (⇑Sb.val) i₁ j col₀.length = m' := by
          have h := ov_sC hTb col₀ (⇑Sb.val) hm' le_rfl; rwa [← heq1] at h
        rw [hv1, hv2]; have hi_lt : (sC Tb col₀ m' hm').1 < (sC Tb col₀ m hm).1 := by
          rw [← congrArg Prod.fst heq1, ← congrArg Prod.fst heq2]; exact hi
        by_contra hge; rcases (not_lt.mp hge).eq_or_lt with rfl | hgt
        · exact Nat.lt_irrefl _ hi_lt
        · exact (cFst_lt hTb hs0 hgt hm').asymm hi_lt
  zeros_inner' h :=
    (ov_base hTb col₀ (⇑Sb.val) le_rfl (Sb.val.le h)).trans (Sb.val.zeros_of_mem_inner h)
  zeros' h := (ov_nmem Tb hTb col₀ (⇑Sb.val) le_rfl h).trans
    (Sb.val.zeros fun hm ↦ h (sS_le hTb col₀ (Nat.zero_le _) le_rfl hm))

private def insLR {β₀ β₁ : YoungDiagram} (_hp : 0 < β₁.rowLen 0) (Tb : List (List ℕ))
    (hTb : Tb.IsTableauRows) (Sb : LR β₀ (Tb.tableauShape hTb) (shC β₁)) (col₀ : List ℕ)
    (hl0 : col₀.length = β₁.colLen 0) (hs0 : col₀.SortedLT) (hb : BaseD β₀ β₁ Tb hTb Sb col₀ hl0) :
    {S : LR β₀ (sS hTb col₀ col₀.length) β₁ //
      (∀ k (hk : k < col₀.length), ∃ hS : 0 < S.val.content k,
        S.val.rightmostCell k hS = sC Tb col₀ k hk) ∧
      (∀ i j, (i, j) ∈ Tb.tableauShape hTb → S.val i j = Sb.val i j) ∧
      (∀ a b, (a, b) ∈ (sS hTb col₀ col₀.length).cells \ β₀.cells →
        (∃ k, ∃ hk : k < col₀.length, (a, b) = sC Tb col₀ k hk ∧ S.val a b = k) ∨
        ((a, b) ∈ (Tb.tableauShape hTb).cells \ β₀.cells ∧ S.val a b = Sb.val a b))} :=
  let Sk := insSk Tb hTb Sb col₀ hl0 hs0 hb
  have hrc : ∀ r m, Sk.rowCount r m = Sb.val.rowCount r m +
      if hm : m < col₀.length then if r = (sC Tb col₀ m hm).1 then 1 else 0 else 0 :=
    fun r m ↦ (rowCount_def _ r m).trans (ov_rCnt hTb Sb.val col₀ col₀.length le_rfl r m)
  have hcnt : ⇑Sk.content = β₁.rowLen := funext fun a ↦ by
    set N := (sS hTb col₀ col₀.length).colLen 0
    have hNb := colLen_le_of_le (sS_le hTb col₀ (Nat.zero_le _) le_rfl) 0
    rw [← Sk.sum_range_rowCount_eq_content a le_rfl]; by_cases ha : a < col₀.length
    · simp_rw [hrc, dite_eq_left ha, Finset.sum_add_distrib, Finset.sum_ite_eq', mem_range]
      rw [Sb.val.sum_range_rowCount_eq_content a hNb, congrFun Sb.property.1 a, shC_rL]
      have hltN : (sC Tb col₀ a ha).1 < N := mem_iff_lt_colLen.mp
        ((sS hTb col₀ col₀.length).up_left_mem le_rfl (Nat.zero_le _)
          ((mem_sS hTb col₀ le_rfl _).mpr (Or.inr ⟨a, ha, rfl⟩)))
      have := mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr (hl0 ▸ ha)); rw [ite_eq_left hltN]; omega
    · simp_rw [hrc, dite_eq_right ha, Nat.add_zero]
      rw [Sb.val.sum_range_rowCount_eq_content a hNb, congrFun Sb.property.1 a, shC_rL,
        rowLen_eq_zero_iff.mpr (hl0 ▸ not_lt.mp ha)]
  have hlat : Sk.readingWord.IsLatticeWord := by
    rw [isLatticeWord_readingWord_iff]; intro k x; by_cases hk1 : k + 1 < col₀.length
    · have hk := (Nat.lt_succ_self k).trans hk1
      have hlt : (sC Tb col₀ k hk).1 < (sC Tb col₀ (k + 1) hk1).1 := by
        simpa [sC, sT, ins_tk _ hk] using cFst_lt hTb hs0 (Nat.lt_succ_self k) hk1
      have hbl := (isLatticeWord_readingWord_iff Sb.val).mp Sb.property.2 k x
      have hsum (u v : ℕ) (hv : v < col₀.length) : ∑ r ∈ Finset.range u, Sk.rowCount r v =
          (∑ r ∈ Finset.range u, Sb.val.rowCount r v) +
            if (sC Tb col₀ v hv).1 < u then 1 else 0 := by
        simp_rw [hrc, dite_eq_left hv, Finset.sum_add_distrib, Finset.sum_ite_eq', mem_range]
      rw [hsum (x + 1) (k + 1) hk1, hsum x k hk]; split_ifs <;> omega
    · have hz : ∀ r, Sk.rowCount r (k + 1) = 0 := fun r ↦ by
        have hs := Sk.sum_range_rowCount_eq_content (k + 1)
          (N := max (r + 1) ((sS hTb col₀ col₀.length).colLen 0)) (le_max_right _ _)
        rw [hcnt, rowLen_eq_zero_iff.mpr (hl0 ▸ not_lt.mp hk1), Finset.sum_eq_zero_iff] at hs
        exact hs r (mem_range.mpr (lt_of_lt_of_le (Nat.lt_succ_self r) (le_max_left _ _)))
      simp [hz]
  have hagree : ∀ i j, (i, j) ∈ Tb.tableauShape hTb → Sk i j = Sb.val i j :=
    fun i j hij ↦ ov_base hTb col₀ (⇑Sb.val) le_rfl hij
  ⟨⟨Sk, hcnt, hlat⟩, fun k hk ↦ by
    have hkS : 0 < Sk.content k := hcnt ▸ mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr (hl0 ▸ hk))
    refine ⟨hkS, ((Sk.eq_rightmostCell_iff hkS).mpr ⟨msd.mpr
        ⟨(mem_sS hTb col₀ le_rfl _).mpr (Or.inr ⟨k, hk, rfl⟩), sC_nmem Sb.val col₀ hk⟩,
      ov_sC hTb col₀ (⇑Sb.val) hk le_rfl, fun c' hc' heq' ↦ ?_⟩).symm⟩
    obtain ⟨hc'1, hc'2⟩ := msd.mp hc'
    rcases (mem_sS hTb col₀ le_rfl c').mp hc'1 with hc'b | ⟨m, hm, heqm⟩
    · exact (base_cmp hs0 hb hk (msd.mpr ⟨hc'b, hc'2⟩)
        ((hagree c'.1 c'.2 hc'b).symm.trans heq').ge).1.le
    · have hv : Sk c'.1 c'.2 = m := by
        have h := ov_sC hTb col₀ (⇑Sb.val) hm le_rfl; rwa [← heqm] at h
      obtain rfl : m = k := hv.symm.trans heq'; rw [heqm], hagree, fun a b hab ↦ by
    obtain ⟨hab1, hab2⟩ := msd.mp hab
    rcases (mem_sS hTb col₀ le_rfl (a, b)).mp hab1 with hb' | ⟨k, hk, heq⟩
    · exact Or.inr ⟨msd.mpr ⟨hb', hab2⟩, hagree a b hb'⟩
    · have hv : Sk a b = k := by have h := ov_sC hTb col₀ (⇑Sb.val) hk le_rfl; rwa [← heq] at h
      exact Or.inl ⟨k, hk, heq, hv⟩⟩

private abbrev pCell {β₀ β₁ : YoungDiagram} (P₀ : SSYT β₀) (P₁ : SSYT β₁) (k : ℕ)
    (hk : k < β₁.colLen 0) :=
  colInsertCell ((c0 P₁)[k]'(by rw [len_c0]; exact hk)) (insR ((c0 P₁).take k) (pRows P₀ (shT P₁)))

private abbrev FwdRM {β₀ β₁ : YoungDiagram} (P₀ : SSYT β₀) (P₁ : SSYT β₁)
    (S : LR β₀ (pSh P₀ P₁) β₁) := 0 < β₁.rowLen 0 → ∀ k (hk : k < β₁.colLen 0),
  ∃ hkS : 0 < S.val.content k, S.val.rightmostCell k hkS = pCell P₀ P₁ k hk

private noncomputable def fwdStep {β₀ β₁ : YoungDiagram} (hp : 0 < β₁.rowLen 0) (P₀ : SSYT β₀)
    (P₁ : SSYT β₁) (ih : {S : LR β₀ (pSh P₀ (shT P₁)) (shC β₁) // FwdRM P₀ (shT P₁) S}) :
    {S : LR β₀ (pSh P₀ P₁) β₁ // FwdRM P₀ P₁ S ∧
      (∀ i j, (i, j) ∈ pSh P₀ (shT P₁) → S.val i j = ih.val.val i j) ∧
      (∀ a b, (a, b) ∈ (pSh P₀ P₁).cells \ β₀.cells →
        (∃ k, ∃ hk : k < β₁.colLen 0, (a, b) = pCell P₀ P₁ k hk ∧ S.val a b = k) ∨
        ((a, b) ∈ (pSh P₀ (shT P₁)).cells \ β₀.cells ∧ S.val a b = ih.val.val a b))} :=
  have hTb := isTR_pR P₀ (shT P₁)
  have hb : BaseD β₀ β₁ _ hTb ih.val (c0 P₁) (len_c0 P₁) := fun hp₁ ↦
    have hr₁ := mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr hp₁)
    ⟨pRows P₀ (shT (shT P₁)), c0 (shT P₁), len_c0 _, isTR_pR _ _, sLT_c0 _, pR_c0 hr₁ P₀ _,
      fun m hm ↦ c0_le_shT P₁ m (len_c0 _ ▸ hm), fun m hm ↦ ih.property hr₁ m (len_c0 _ ▸ hm)⟩
  let res := insLR hp _ hTb ih.val (c0 P₁) (len_c0 P₁) (sLT_c0 P₁) hb
  have hsh : sS hTb (c0 P₁) (c0 P₁).length = pSh P₀ P₁ := by
    simp only [sS, pSh, sT, take_length, pR_c0 hp]
  ⟨lrC hsh res.val, fun _ k hk ↦ by
      obtain ⟨hkS, hrc⟩ := res.property.1 k ((len_c0 P₁) ▸ hk)
      have hkS' : 0 < (skC hsh res.val.val).content k := by rwa [skC_cnt]
      exact ⟨hkS', (skC_rm _ res.val.val hkS hkS').trans hrc⟩,
    res.property.2.1, fun a b hab ↦ by
      rcases res.property.2.2 a b (hsh ▸ hab) with ⟨k, hk, heq, hval⟩ | ⟨hm, hval⟩
      exacts [Or.inl ⟨k, len_c0 P₁ ▸ hk, heq, hval⟩, Or.inr ⟨hm, hval⟩]⟩

private noncomputable def fwdAux {β₀ : YoungDiagram} :
    ∀ (n : ℕ) (β₁ : YoungDiagram), β₁.rowLen 0 = n → ∀ (P₀ : SSYT β₀) (P₁ : SSYT β₁),
      {S : LR β₀ (pSh P₀ P₁) β₁ // FwdRM P₀ P₁ S}
  | 0 => fun β₁ hn P₀ P₁ ↦
    have hb : β₁ = ⊥ := bot_rL0 hn
    have hs : pSh P₀ P₁ = β₀ := by
      have hr : pRows P₀ P₁ = P₀.toRows := by subst hb; simp [pRows, toRows_bot, colWord_def]
      simp only [pSh, hr, tableauShape_toRows]
    ⟨lrC hs.symm (by rw [hb]; exact default), fun hp ↦ absurd hp (by omega)⟩
  | n + 1 => fun β₁ hn P₀ P₁ ↦
    let r := fwdStep (by omega) P₀ P₁ (fwdAux n (shC β₁) (by rw [shC_rL, hn]; omega) P₀ (shT P₁))
    ⟨r.val, r.property.1⟩

private noncomputable def pSke {β₀ β₁ : YoungDiagram} (P₀ : SSYT β₀) (P₁ : SSYT β₁) :
    LR β₀ (pSh P₀ P₁) β₁ := (fwdAux (β₁.rowLen 0) β₁ rfl P₀ P₁).val

private theorem rm_pSke {β₀ β₁ : YoungDiagram} (hp : 0 < β₁.rowLen 0) (P₀ : SSYT β₀)
    (P₁ : SSYT β₁) {k : ℕ} (hk : k < β₁.colLen 0) :
    ∃ hkS : 0 < (pSke P₀ P₁).val.content k,
      (pSke P₀ P₁).val.rightmostCell k hkS = pCell P₀ P₁ k hk :=
  (fwdAux (β₁.rowLen 0) β₁ rfl P₀ P₁).property hp k hk

private theorem fwdAux_eq {β₀ β₁ : YoungDiagram} {n₁ n₂ : ℕ} (h : n₁ = n₂) (h₁ : β₁.rowLen 0 = n₁)
    (h₂ : β₁.rowLen 0 = n₂) (P₀ : SSYT β₀) (P₁ : SSYT β₁) :
    (fwdAux n₁ β₁ h₁ P₀ P₁).val = (fwdAux n₂ β₁ h₂ P₀ P₁).val := by subst h; rfl

private theorem pSke_spec {β₀ β₁ : YoungDiagram} (hp : 0 < β₁.rowLen 0) (P₀ : SSYT β₀)
    (P₁ : SSYT β₁) :
    (∀ i j, (i, j) ∈ pSh P₀ (shT P₁) → (pSke P₀ P₁).val i j = (pSke P₀ (shT P₁)).val i j) ∧
    (∀ a b, (a, b) ∈ (pSh P₀ P₁).cells \ β₀.cells →
      (∃ k, ∃ hk : k < β₁.colLen 0, (a, b) = pCell P₀ P₁ k hk ∧ (pSke P₀ P₁).val a b = k) ∨
      ((a, b) ∈ (pSh P₀ (shT P₁)).cells \ β₀.cells ∧
        (pSke P₀ P₁).val a b = (pSke P₀ (shT P₁)).val a b)) := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  have hn' : (shC β₁).rowLen 0 = n := by rw [shC_rL, hn]; omega
  rw [pSke, fwdAux_eq hn rfl hn, fwdAux, pSke, fwdAux_eq hn' rfl hn']
  exact (fwdStep (by omega) P₀ P₁ (fwdAux n (shC β₁) hn' P₀ (shT P₁))).property.2
end ForwardConstruction

section InverseConstruction
section Extract
variable {β₀ β₁ : YoungDiagram}
private structure ExSt (T₀ : Tab) (S₀ : LR β₀ (sh T₀) β₁) (d : ℕ) where
  T : Tab
  S : Skew β₀ (sh T)
  hle : sh T ≤ sh T₀
  agree : ∀ i j, (i, j) ∈ sh T → S i j = S₀.val i j
  rw_eq : S.readingWord = (List.range' (β₁.colLen 0 - d)
    (β₁.colLen 0 - (β₁.colLen 0 - d))).foldr (fun x l ↦ l.erase x) S₀.val.readingWord
  lat : S.readingWord.IsLatticeWord
  cnt : ∀ a, S.content a = β₁.rowLen a - if β₁.colLen 0 - d ≤ a ∧ a < β₁.colLen 0 then 1 else 0
  del : ∀ c ∈ (sh T₀).cells \ (sh T).cells, β₁.colLen 0 - d ≤ S₀.val c.1 c.2 ∧
    ∀ c' ∈ (sh T₀).cells \ β₀.cells, S₀.val c'.1 c'.2 = S₀.val c.1 c.2 → c'.2 ≤ c.2

private structure Ex1 (T₀ : Tab) (S₀ : LR β₀ (sh T₀) β₁) (d : ℕ) (hd : d + 1 ≤ β₁.colLen 0)
    (st : ExSt T₀ S₀ d) where
  next : ExSt T₀ S₀ (d + 1)
  x : ℕ
  rc : ℕ × ℕ
  hk_pos : 0 < st.S.content (β₁.colLen 0 - (d + 1))
  hrc_def : rc = st.S.rightmostCell (β₁.colLen 0 - (d + 1)) hk_pos
  hcorner : (sh st.T).IsCorner rc
  hins : colInsert x next.T.val = st.T.val
  hcell : colInsertCell x next.T.val = rc
  hshape : sh next.T = (sh st.T).erase rc
  hsymm : colInsertEquiv.symm
    ⟨(st.T.val, rc), st.T.property, (isCorner_tableauShape_iff st.T.property).mp
    hcorner⟩ = (next.T, x)

private noncomputable def ex1 (T₀ : Tab) (S₀ : LR β₀ (sh T₀) β₁) (d : ℕ)
    (hd : d + 1 ≤ β₁.colLen 0) (st : ExSt T₀ S₀ d) : Ex1 T₀ S₀ d hd st :=
  let k := β₁.colLen 0 - (d + 1); have hsk : β₁.colLen 0 - d = k + 1 := by omega
  have hkp : 0 < st.S.content k := by
    rw [st.cnt, hsk, ite_eq_right (by omega), Nat.sub_zero]
    exact mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr (by omega))
  let rc := st.S.rightmostCell k hkp
  have hc : (sh st.T).IsCorner rc :=
    st.S.isCorner_rightmostCell S₀.val st.hle st.agree st.lat S₀.property.2
    hkp (fun c hc ↦ ⟨by have := (st.del c hc).1; omega, (st.del c hc).2⟩) fun a _ ha ↦ by
      rw [st.cnt] at ha ⊢; rw [congrFun S₀.property.1 a]
      have halt : a < β₁.colLen 0 := by_contra fun h ↦ by
        have := rowLen_eq_zero_iff.mpr (not_lt.mp h); omega
      rw [ite_eq_left ⟨by omega, halt⟩]; omega
  let p : _ := ⟨(st.T.val, rc), st.T.property, (isCorner_tableauShape_iff st.T.property).mp hc⟩
  let q := colInsertEquiv.symm p
  have hcoe : (colInsert q.2 q.1.val, colInsertCell q.2 q.1.val) = (st.T.val, rc) := by
    have h := congrArg (fun z : {p : List (List ℕ) × ℕ × ℕ // _} ↦ (z : List (List ℕ) × ℕ × ℕ))
      (colInsertEquiv.apply_symm_apply p)
    rwa [colInsertEquiv_apply_coe] at h
  have hins : colInsert q.2 q.1.val = st.T.val := (Prod.ext_iff.mp hcoe).1
  have hcell : colInsertCell q.2 q.1.val = rc := (Prod.ext_iff.mp hcoe).2
  have hadd := addCell_eq q.1.property q.2
  have hsh : sh q.1 = (sh st.T).erase rc := by
    have h1 : (sh q.1).addCell rc = sh st.T := hcell ▸ hadd.2.trans (by simp only [hins])
    rw [← h1, (hcell ▸ hadd.1 : (sh q.1).IsAddable rc).erase_addCell]
  have hni : rc ∉ β₀ := (msd.mp (st.S.rightmostCell_mem hkp)).2
  have hrv : st.S rc.1 rc.2 = k := st.S.apply_rightmostCell hkp
  have hfst : ∀ r < rc.1, ∀ c, (r, c) ∈ (sh st.T).cells \ β₀.cells → st.S r c ≠ st.S rc.1 rc.2 :=
    fun r hr c h he ↦ by
      have := st.S.rightmostCell_fst_le hkp h (he.trans hrv); dsimp only [rc] at hr; omega
  have hrw : (skC hsh.symm (st.S.eraseCorner hni hc)).readingWord =
      ((List.range' k (β₁.colLen 0 - k)).foldr (fun x l ↦ l.erase x) S₀.val.readingWord) := by
    rw [skC_rw, st.S.readingWord_eraseCorner hni hc hfst, hrv, st.rw_eq, hsk,
      show β₁.colLen 0 - k = (β₁.colLen 0 - (k + 1)) + 1 by omega, range'_succ, foldr_cons]
  have hdel : ∀ c ∈ (sh T₀).cells \ (sh q.1).cells, k ≤ S₀.val c.1 c.2 ∧
      ∀ c' ∈ (sh T₀).cells \ β₀.cells,
        S₀.val c'.1 c'.2 = S₀.val c.1 c.2 → c'.2 ≤ c.2 := fun c hc' ↦ by
    rw [msd, hsh, hc.mem_erase_iff] at hc'; by_cases hco : c ∈ sh st.T
    · obtain rfl : c = rc := by_contra fun h ↦ hc'.2 ⟨hco, h⟩
      have hre : S₀.val rc.1 rc.2 = k := (st.agree rc.1 rc.2 hc.mem).symm.trans hrv
      refine ⟨hre.ge, fun c' hc' he' ↦ ?_⟩; obtain ⟨hc'o, hc'n⟩ := msd.mp hc'
      have hc'i : c' ∈ sh st.T := by_contra fun hn ↦ by
        have := (st.del c' (msd.mpr ⟨hc'o, hn⟩)).1; rw [he', hre, hsk] at this; omega
      exact st.S.snd_le_rightmostCell hkp (msd.mpr ⟨hc'i, hc'n⟩)
        ((st.agree c'.1 c'.2 hc'i).trans (he'.trans hre))
    · have h := st.del c (msd.mpr ⟨hc'.1, hco⟩); exact ⟨by omega, h.2⟩
  ⟨{T := q.1, S := skC hsh.symm (st.S.eraseCorner hni hc)
    hle := (hsh ▸ (sh st.T).erase_le rc).trans st.hle
    agree := fun i j hij ↦ by
      have hne : (i, j) ≠ rc := fun h ↦ (hc.mem_erase_iff.mp (hsh ▸ hij)).2 h
      rw [skC_ap, eraseCorner_apply, ite_eq_right hne]
      exact st.agree i j ((hsh ▸ (sh st.T).erase_le rc) hij)
    rw_eq := hrw
    lat := by
      rw [hrw, show β₁.colLen 0 - k = (β₁.colLen 0 - (k + 1)) + 1 by omega, range'_succ, foldr_cons]
      refine List.IsLatticeWord.erase_of_foldr_erase_range S₀.property.2 (fun x hx ↦ ?_) (by omega)
      have hp := List.count_pos_iff.mpr hx
      rw [S₀.val.count_readingWord, congrFun S₀.property.1] at hp
      exact mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr hp)
    cnt := fun a ↦ by
      rw [skC_cnt, st.S.content_eraseCorner, hrv, st.cnt, hsk,
        show β₁.colLen 0 - (d + 1) = k from rfl]
      by_cases hak : a = k; · subst hak; simp [show k < β₁.colLen 0 by omega]
      · simp [hak]; split_ifs <;> omega
    del := hdel}, q.2, rc, hkp, rfl, hc, hins, hcell, hsh, rfl⟩

private noncomputable def exSt (T₀ : Tab) (S₀ : LR β₀ (sh T₀) β₁) :
    ∀ d, d ≤ β₁.colLen 0 → ExSt T₀ S₀ d
  | 0, _ => { T := T₀, S := S₀.val, hle := le_rfl, agree := fun _ _ _ ↦ rfl, rw_eq := (by simp)
              lat := S₀.property.2, del := fun _ hc ↦ (by simp at hc)
              cnt := fun a ↦ by simp [congrFun S₀.property.1 a]; split_ifs <;> omega }
  | d + 1, hd => (ex1 T₀ S₀ d hd (exSt T₀ S₀ d (by omega))).next

private theorem exSt_T (T₀ : Tab) (S₀ : LR β₀ (sh T₀) β₁) {d₁ d₂ : ℕ} (hd : d₁ = d₂)
    (h₁ : d₁ ≤ β₁.colLen 0) (h₂ : d₂ ≤ β₁.colLen 0) :
    (exSt T₀ S₀ d₁ h₁).T.val = (exSt T₀ S₀ d₂ h₂).T.val := by subst hd; rfl

private noncomputable def exStep (T₀ : Tab) (S₀ : LR β₀ (sh T₀) β₁) (i : ℕ)
    (hi : i < β₁.colLen 0) :=
  ex1 T₀ S₀ (β₁.colLen 0 - (i + 1)) (by omega) (exSt T₀ S₀ _ (by omega))

private noncomputable def exCol (T₀ : Tab) (S₀ : LR β₀ (sh T₀) β₁) : List ℕ :=
  List.ofFn fun i : Fin (β₁.colLen 0) ↦ (exStep T₀ S₀ i.val i.isLt).x

private theorem exSt_cnt (T₀ : Tab) (S₀ : LR β₀ (sh T₀) β₁) :
    ⇑(exSt T₀ S₀ (β₁.colLen 0) le_rfl).S.content = (shC β₁).rowLen := funext fun a ↦ by
  rw [(exSt T₀ S₀ (β₁.colLen 0) le_rfl).cnt, shC_rL, Nat.sub_self]
  by_cases ha : a < β₁.colLen 0; · simp [ha]
  · simp [ha, rowLen_eq_zero_iff.mpr (not_lt.mp ha)]

private theorem exSt_foldl (T₀ : Tab) (S₀ : LR β₀ (sh T₀) β₁) (k : ℕ) (hk : k ≤ β₁.colLen 0) :
    (exSt T₀ S₀ (β₁.colLen 0 - k) (by omega)).T.val =
      insR ((exCol T₀ S₀).take k) (exSt T₀ S₀ (β₁.colLen 0) le_rfl).T.val := by
  induction k with | zero => simp | succ i ih =>
    rw [ins_tk _ (by simp [exCol]; omega), ← ih (Nat.le_of_succ_le hk),
      exSt_T T₀ S₀ (show β₁.colLen 0 - i = (β₁.colLen 0 - (i + 1)) + 1 by omega)
        (by omega) (by omega), exSt]
    simpa [exCol, exStep] using (exStep T₀ S₀ i hk).hins.symm

private theorem exSt_hle (T₀ : Tab) (S₀ : LR β₀ (sh T₀) β₁) {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂)
    (h₁ : d₁ ≤ β₁.colLen 0) (h₂ : d₂ ≤ β₁.colLen 0) :
    sh (exSt T₀ S₀ d₂ h₂).T ≤ sh (exSt T₀ S₀ d₁ h₁).T := by
  induction d₂ with | zero => obtain rfl := Nat.le_zero.mp hd; exact le_rfl | succ d₂ ih =>
    rcases hd.eq_or_lt with rfl | hlt; · exact le_rfl
    have hle : sh (exSt T₀ S₀ (d₂ + 1) h₂).T ≤ sh (exSt T₀ S₀ d₂ (by omega)).T := by
      change sh (ex1 T₀ S₀ d₂ h₂ (exSt T₀ S₀ d₂ (by omega))).next.T ≤ _
      rw [(ex1 T₀ S₀ d₂ h₂ _).hshape]; exact erase_le _ _
    exact hle.trans (ih (Nat.lt_succ_iff.mp hlt) (Nat.le_of_succ_le h₂))

private theorem ex1_eq (T₀ : Tab) (S₀ : LR β₀ (sh T₀) β₁) {d₁ d₂ : ℕ} (hd : d₁ = d₂)
    (h₁ : d₁ + 1 ≤ β₁.colLen 0) (h₂ : d₂ + 1 ≤ β₁.colLen 0) :
    (ex1 T₀ S₀ d₁ h₁ (exSt T₀ S₀ d₁ (by omega))).x =
      (ex1 T₀ S₀ d₂ h₂ (exSt T₀ S₀ d₂ (by omega))).x ∧
    (ex1 T₀ S₀ d₁ h₁ (exSt T₀ S₀ d₁ (by omega))).rc =
      (ex1 T₀ S₀ d₂ h₂ (exSt T₀ S₀ d₂ (by omega))).rc := by subst hd; exact ⟨rfl, rfl⟩

private theorem exStep_rc (T₀ : Tab) (S₀ : LR β₀ (sh T₀) β₁) {i : ℕ} (hi : i < β₁.colLen 0) :
    (exStep T₀ S₀ i hi).rc = colInsertCell ((exCol T₀ S₀)[i]'(by simp [exCol, hi]))
      (insR ((exCol T₀ S₀).take i) (exSt T₀ S₀ (β₁.colLen 0) le_rfl).T.val) := by
  have hT := (exSt_T T₀ S₀ (show β₁.colLen 0 - i = (β₁.colLen 0 - (i + 1)) + 1 by omega)
    (by omega) (by omega)).symm
  rw [← (exStep T₀ S₀ i hi).hcell, show (exStep T₀ S₀ i hi).next.T.val = _ from hT,
    exSt_foldl T₀ S₀ i hi.le]; simp [exCol, exStep]

private theorem exStep_spec (T₀ : Tab) (S₀ : LR β₀ (sh T₀) β₁) {i : ℕ} (hi : i < β₁.colLen 0) :
    let st := exSt T₀ S₀ (β₁.colLen 0 - (i + 1)) (by omega)
    ∃ hk : 0 < st.S.content i, (exStep T₀ S₀ i hi).rc = st.S.rightmostCell i hk ∧
      (exStep T₀ S₀ i hi).rc ∈ (sh st.T).cells \ β₀.cells ∧
      st.S (exStep T₀ S₀ i hi).rc.1 (exStep T₀ S₀ i hi).rc.2 = i := by
  intro st; set s := exStep T₀ S₀ i hi
  have hke : β₁.colLen 0 - (β₁.colLen 0 - (i + 1) + 1) = i := by omega
  have hmem := st.S.rightmostCell_mem s.hk_pos
  have hval := (st.S.apply_rightmostCell s.hk_pos).trans hke; rw [← s.hrc_def] at hmem hval
  have hk : 0 < st.S.content i :=
    st.S.content_apply i ▸ Finset.card_pos.mpr ⟨s.rc, mem_filter.mpr ⟨hmem, hval⟩⟩
  exact ⟨hk, (st.S.eq_rightmostCell_iff hk).mpr ⟨hmem, hval, fun c' hc' he ↦ s.hrc_def ▸
    st.S.snd_le_rightmostCell s.hk_pos hc' (he.trans hke.symm)⟩, hmem, hval⟩

private theorem exStep_lt (T₀ : Tab) (S₀ : LR β₀ (sh T₀) β₁) {i : ℕ} (hi1 : i + 1 < β₁.colLen 0) :
    (exStep T₀ S₀ i (Nat.lt_of_succ_lt hi1)).rc.1 < (exStep T₀ S₀ (i + 1) hi1).rc.1 := by
  set h₀ := β₁.colLen 0; set d₁ := h₀ - (i + 2); set st₁ := exSt T₀ S₀ d₁ (by omega)
  set e₁ := ex1 T₀ S₀ d₁ (by omega) st₁; set e₀ := ex1 T₀ S₀ (d₁ + 1) (by omega) e₁.next
  have heq0 : (exStep T₀ S₀ i (Nat.lt_of_succ_lt hi1)).rc = e₀.rc :=
    (ex1_eq T₀ S₀ (by omega) (by omega) (by omega)).2
  have hi1' : 0 < st₁.S.content i := by
    rw [st₁.cnt, ite_eq_right (by omega), Nat.sub_zero]
    exact mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr (by omega))
  have hke : h₀ - (d₁ + 1 + 1) = i := by omega
  have h0_eq : e₀.rc = st₁.S.rightmostCell i hi1' :=
    (e₀.hrc_def ▸ e₁.next.S.rightmostCell_eq_of_le st₁.S
    (e₁.hshape ▸ erase_le _ _) (fun a b hab ↦ (e₁.next.agree a b hab).trans
      (st₁.agree a b ((e₁.hshape ▸ erase_le _ _) hab)).symm)
    e₀.hk_pos (hke ▸ hi1') fun c hc he ↦ by
      rw [msd, e₁.hshape, e₁.hcorner.mem_erase_iff] at hc
      obtain rfl : c = e₁.rc := by_contra fun h ↦ hc.2 ⟨hc.1, h⟩
      have h1 : st₁.S e₁.rc.1 e₁.rc.2 = i + 1 := by
        rw [e₁.hrc_def, st₁.S.apply_rightmostCell e₁.hk_pos]; omega
      rw [he] at h1; omega).trans (by congr 1)
  rw [heq0, show (exStep T₀ S₀ (i + 1) hi1).rc = e₁.rc from rfl, h0_eq, e₁.hrc_def]
  exact st₁.S.rightmostCell_fst_lt_of_lt st₁.lat hi1' (Nat.lt_succ_self i)
    (st₁.S.rightmostCell_mem e₁.hk_pos) ((st₁.S.apply_rightmostCell e₁.hk_pos).trans (by omega))

private theorem sLT_exCol (T₀ : Tab) (S₀ : LR β₀ (sh T₀) β₁) : (exCol T₀ S₀).SortedLT := by
  set col := exCol T₀ S₀; have hlen : col.length = β₁.colLen 0 := by simp [col, exCol]
  have hsucc : ∀ i (hi1 : i + 1 < col.length), col[i]'(by omega) < col[i + 1]'hi1 := fun i hi1 ↦ by
    have hlt := exStep_lt T₀ S₀ (hlen ▸ hi1)
    rw [exStep_rc T₀ S₀ (Nat.lt_of_succ_lt (hlen ▸ hi1)), exStep_rc T₀ S₀ (hlen ▸ hi1)] at hlt
    by_contra hle; rw [not_lt] at hle
    have hTi := isTR_l (exSt T₀ S₀ (β₁.colLen 0) le_rfl).T.property (col.take i)
    have hmono := colInsertCell_fst_le_of_le hTi hle
    have hs := ins_tk (exSt T₀ S₀ (β₁.colLen 0) le_rfl).T.val
      (show i < (exCol T₀ S₀).length by simp [exCol]; omega)
    dsimp only [col, insR] at hTi hmono hlt hs ⊢; rw [hs] at hlt; omega
  rw [List.sortedLT_iff_pairwise, List.pairwise_iff_getElem]; intro i j hi hj hij
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  induction d with | zero => exact hsucc i hj | succ d ih =>
    exact (ih (by omega) (by omega)).trans (hsucc (i + 1 + d) hj)

private theorem inv_hrow0 (T₀ : Tab) (S₀ : LR β₀ (sh T₀) β₁) (P₀ : SSYT β₀)
    (P₁' : SSYT (shC β₁)) (hbr : pRows P₀ P₁' = (exSt T₀ S₀ (β₁.colLen 0) le_rfl).T.val)
    (hbS : ∀ i j, (pSke P₀ P₁').val i j = (exSt T₀ S₀ (β₁.colLen 0) le_rfl).S i j) :
    ∀ i (hi : i < (shC β₁).colLen 0),
      (exCol T₀ S₀)[i]'(by simp only [exCol, length_ofFn]; exact hi.trans_le (shC_cL β₁)) ≤
        P₁' i 0 := by
  intro i hi; set h₀ := β₁.colLen 0; set sb := exSt T₀ S₀ h₀ le_rfl
  set col := exCol T₀ S₀; have hlen : col.length = h₀ := by simp [col, exCol, h₀]
  have hp₁ : 0 < (shC β₁).rowLen 0 := mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr (by omega))
  have hTb : sb.T.val = insR (c0 P₁') (pRows P₀ (shT P₁')) := by rw [← hbr, pR_c0 hp₁ P₀ P₁']
  dsimp only [insR] at hTb; have hi1 : i < (c0 P₁').length := (len_c0 P₁').symm ▸ hi
  rw [← get_c0 P₁' hi1]
  refine le_of_colInsertCell_snd_lt (isTR_pR P₀ (shT P₁')) (sLT_c0 P₁') (sLT_exCol T₀ S₀)
    (by rw [len_c0, hlen]; exact shC_cL β₁) hi1 fun m hmy hmx _ ↦ ?_
  rw [← hTb]; have hml := hlen ▸ hmx
  obtain ⟨hmp, hmrc1⟩ := rm_pSke hp₁ P₀ P₁' ((len_c0 P₁') ▸ hmy)
  dsimp only [pCell, insR] at hmrc1; rw [← hmrc1, ← exStep_rc T₀ S₀ hml]
  set rc₁ := (pSke P₀ P₁').val.rightmostCell m hmp
  have hbsh : pSh P₀ P₁' = sh sb.T := by simp only [pSh, hbr]
  have hmem1 : rc₁ ∈ (sh sb.T).cells \ β₀.cells := by
    simpa [hbsh] using (pSke P₀ P₁').val.rightmostCell_mem hmp
  obtain ⟨hmm, hstep_rc, _, _⟩ := exStep_spec T₀ S₀ hml
  set hm := exSt T₀ S₀ (h₀ - (m + 1)) (by omega)
  have hin : rc₁ ∈ sh hm.T :=
    exSt_hle T₀ S₀ (by omega : h₀ - (m + 1) ≤ h₀) (by omega) le_rfl (msd.mp hmem1).1
  have hval : hm.S rc₁.1 rc₁.2 = m := (hm.agree rc₁.1 rc₁.2 hin).trans
    ((sb.agree rc₁.1 rc₁.2 (msd.mp hmem1).1).symm.trans <| by
      have := (pSke P₀ P₁').val.apply_rightmostCell hmp; rwa [hbS rc₁.1 rc₁.2] at this)
  have hne : rc₁ ≠ (exStep T₀ S₀ m hml).rc := fun he ↦ by
    have h2 : (exStep T₀ S₀ m hml).rc ∈ sh (exStep T₀ S₀ m hml).next.T := exSt_hle T₀ S₀
      (by omega : (β₁.colLen 0 - (m + 1)) + 1 ≤ h₀) (by omega) le_rfl (he ▸ (msd.mp hmem1).1)
    rw [(exStep T₀ S₀ m hml).hshape, (exStep T₀ S₀ m hml).hcorner.mem_erase_iff] at h2
    exact h2.2 rfl
  rw [hstep_rc] at hne ⊢
  exact hm.S.snd_lt_rightmostCell_of_ne hmm (msd.mpr ⟨hin, (msd.mp hmem1).2⟩) hval hne

private theorem inv_Seq (T₀ : Tab) (S₀ : LR β₀ (sh T₀) β₁) (hp : 0 < β₁.rowLen 0)
    (P₀ : SSYT β₀) (P₁' : SSYT (shC β₁)) (hlc : (exCol T₀ S₀).length = β₁.colLen 0)
    (hsc0 : (exCol T₀ S₀).SortedLT) (hr0)
    (hbr : pRows P₀ P₁' = (exSt T₀ S₀ (β₁.colLen 0) le_rfl).T.val)
    (hbS : ∀ i j, (pSke P₀ P₁').val i j = (exSt T₀ S₀ (β₁.colLen 0) le_rfl).S i j)
    (hpe : pRows P₀ (csT β₁ (exCol T₀ S₀) hlc hsc0 P₁' hr0) = T₀.val) :
    ∀ i j, (pSke P₀ (csT β₁ (exCol T₀ S₀) hlc hsc0 P₁' hr0)).val i j = S₀.val i j := by
  intro i j; let sb := exSt T₀ S₀ (β₁.colLen 0) le_rfl
  let P₁ := csT β₁ (exCol T₀ S₀) hlc hsc0 P₁' hr0
  have hsh : pSh P₀ P₁ = sh T₀ := by simp only [pSh, P₁, hpe]
  have hsc : shT P₁ = P₁' := shT_csT _ _ _ _ _
  by_cases ho : (i, j) ∈ sh T₀
  · by_cases hi : (i, j) ∈ β₀
    · rw [(pSke P₀ P₁).val.zeros_of_mem_inner hi, S₀.val.zeros_of_mem_inner hi]
    · rcases (pSke_spec hp P₀ P₁).2 i j (msd.mpr ⟨hsh ▸ ho, hi⟩) with
        ⟨k, hk, heqc, hval⟩ | ⟨hm, hval⟩
      · have hcz : c0 P₁ = exCol T₀ S₀ := c0_csT _ _ _ _ _
        simp only [pCell, hcz, hsc, hbr] at heqc; rw [← exStep_rc T₀ S₀ hk] at heqc
        obtain ⟨_, _, hmk, hvk⟩ := exStep_spec T₀ S₀ hk; set rc := (exStep T₀ S₀ k hk).rc
        have hSk := ((exSt T₀ S₀ (β₁.colLen 0 - (k + 1)) (by omega)).agree rc.1 rc.2
          (msd.mp hmk).1).symm.trans hvk
        obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp heqc; rw [hval, hSk]
      · rw [hval, hsc, hbS i j]
        exact sb.agree i j (by
          have := (msd.mp hm).1
          rwa [hsc, show pSh P₀ P₁' = sh sb.T by simp [pSh, sb, hbr]] at this)
  · rw [(pSke P₀ P₁).val.zeros (hsh ▸ ho), S₀.val.zeros ho]
end Extract
private noncomputable def invAux {β₀ : YoungDiagram} :
    ∀ (n : ℕ) (β₁ : YoungDiagram), β₁.rowLen 0 = n → ∀ (T₀ : Tab) (S₀ : LR β₀ (sh T₀) β₁),
      {p : SSYT β₀ × SSYT β₁ //
        pRows p.1 p.2 = T₀.val ∧ ∀ i j, (pSke p.1 p.2).val i j = S₀.val i j}
  | 0 => fun β₁ hn T₀ S₀ ↦
    have hb : β₁ = ⊥ := bot_rL0 hn
    have hs : sh T₀ = β₀ := by subst hb; exact S₀.outer_eq_inner
    let P₀ : SSYT β₀ := ofRowsOfShape β₀ T₀.val T₀.property
      (by
        rw [← List.rowLens_tableauShape T₀.val T₀.property]
        exact congrArg YoungDiagram.rowLens hs)
    ⟨(P₀, highestWeight β₁),
      by subst hb; simp [pRows, colWord_def, toRows_bot, P₀, toRows_ofRowsOfShape],
      fun i j ↦ by
        subst hb; have hps : pSh P₀ (highestWeight ⊥) = β₀ := (pSke P₀ _).outer_eq_inner
        by_cases h : (i, j) ∈ β₀ <;>
          [rw [(pSke P₀ _).val.zeros_of_mem_inner h, S₀.val.zeros_of_mem_inner h];
           rw [(pSke P₀ _).val.zeros (hps.symm ▸ h), S₀.val.zeros (hs.symm ▸ h)]]⟩
  | n + 1 => fun β₁ hn T₀ S₀ ↦
    have hp : 0 < β₁.rowLen 0 := by omega
    have hn' : (shC β₁).rowLen 0 = n := by rw [shC_rL, hn]; omega
    let h₀ := β₁.colLen 0; let st := exSt T₀ S₀ h₀ le_rfl
    let ih := invAux n (shC β₁) hn' st.T ⟨st.S, exSt_cnt T₀ S₀, st.lat⟩
    let col := exCol T₀ S₀; have hc : col.length = h₀ := by simp [col, exCol, h₀]
    have hs : col.SortedLT := sLT_exCol T₀ S₀
    have hr0 := inv_hrow0 T₀ S₀ ih.val.1 ih.val.2 ih.property.1 ih.property.2
    let P₁ := csT β₁ col hc hs ih.val.2 hr0
    have hpe : pRows ih.val.1 P₁ = T₀.val := by
      rw [pR_c0 hp, c0_csT, shT_csT, ih.property.1]; have h0 := exSt_foldl T₀ S₀ h₀ le_rfl
      rwa [exSt_T T₀ S₀ (Nat.sub_self h₀) (by omega) (Nat.zero_le _),
        show col.take h₀ = col by rw [← hc, take_length], eq_comm] at h0
    ⟨(ih.val.1, P₁), hpe,
      inv_Seq T₀ S₀ hp ih.val.1 ih.val.2 hc hs hr0 ih.property.1 ih.property.2 hpe⟩

private noncomputable def pSSYT {β₀ β₁ : YoungDiagram} (P₀ : SSYT β₀) (P₁ : SSYT β₁) :
    SSYT (pSh P₀ P₁) :=
  ofRowsOfShape _ (pRows P₀ P₁) (isTR_pR P₀ P₁) (List.rowLens_tableauShape _ _).symm

private noncomputable def pLRInv (β₀ β₁ : YoungDiagram)
    (p : Σ γ : YoungDiagram, SSYT γ × LR β₀ γ β₁) : SSYT β₀ × SSYT β₁ :=
  (invAux (β₁.rowLen 0) β₁ rfl ⟨p.2.1.toRows, p.2.1.isTableauRows_toRows⟩
    (lrC p.2.1.tableauShape_toRows.symm p.2.2)).val

private theorem sigHeq {β₀ β₁ γ₁ γ₂ : YoungDiagram} (h : γ₁ = γ₂) {P₁ : SSYT γ₁} {P₂ : SSYT γ₂}
    {S₁ : LR β₀ γ₁ β₁} {S₂ : LR β₀ γ₂ β₁} (hP : P₁.toRows = P₂.toRows)
    (hS : ∀ i j, S₁.val i j = S₂.val i j) :
    (⟨γ₁, (P₁, S₁)⟩ : Σ γ, SSYT γ × LR β₀ γ β₁) = ⟨γ₂, (P₂, S₂)⟩ := by
  subst h; exact Sigma.ext rfl (heq_of_eq (Prod.ext (toRows_injective hP)
    (Subtype.ext (TauCeti.SkewSemistandardYoungTableau.ext hS))))

private theorem pLR_right (β₀ β₁ : YoungDiagram) (p : Σ γ : YoungDiagram, SSYT γ × LR β₀ γ β₁) :
    (⟨pSh (pLRInv β₀ β₁ p).1 (pLRInv β₀ β₁ p).2, (pSSYT (pLRInv β₀ β₁ p).1 (pLRInv β₀ β₁ p).2,
      pSke (pLRInv β₀ β₁ p).1 (pLRInv β₀ β₁ p).2)⟩ :
      Σ γ : YoungDiagram, SSYT γ × LR β₀ γ β₁) = p := by
  rcases p with ⟨γ, P, S⟩
  have h := (invAux (β₁.rowLen 0) β₁ rfl ⟨P.toRows, P.isTableauRows_toRows⟩
    (lrC P.tableauShape_toRows.symm S)).property
  exact sigHeq (by rw [pSh]; simp only [pLRInv, h.1, P.tableauShape_toRows])
    ((toRows_ofRowsOfShape _ _ _ _).trans h.1) h.2

private theorem inv_fwd {β₀ : YoungDiagram} :
    ∀ (n : ℕ) (β₁ : YoungDiagram) (hn : β₁.rowLen 0 = n) (P₀ : SSYT β₀) (P₁ : SSYT β₁)
      (T₀ : Tab) (S : LR β₀ (sh T₀) β₁), T₀.val = pRows P₀ P₁ →
      (∀ i j, S.val i j = (pSke P₀ P₁).val i j) → (invAux n β₁ hn T₀ S).val = (P₀, P₁)
  | 0 => fun β₁ hn P₀ P₁ ⟨_, hT⟩ S hTeq _ ↦ by
    dsimp only at hTeq; subst hTeq; have hb := bot_rL0 hn; subst hb; rw [invAux]
    exact Prod.ext (toRows_injective (by simp [pRows, toRows_bot, colWord_def]))
      (ext fun _ _ ↦ by simp [zeros])
  | n + 1 => fun β₁ hn P₀ P₁ ⟨_, hT⟩ S hTeq hS ↦ by
    dsimp only at hTeq; subst hTeq; have hp : 0 < β₁.rowLen 0 := by omega
    have hn' : (shC β₁).rowLen 0 = n := by rw [shC_rL, hn]; omega
    let T₀ : Tab := ⟨_, hT⟩; let Tb := pRows P₀ (shT P₁); let h₀ := β₁.colLen 0
    have hds : ∀ d (hd : d ≤ h₀), (exSt T₀ S d hd).T.val = insR ((c0 P₁).take (h₀ - d)) Tb ∧
        ∀ m, h₀ - d ≤ m → (hm : m < h₀) →
          (exStep T₀ S m hm).x = (c0 P₁)[m]'(by rw [len_c0]; exact hm) := fun d ↦ by
      induction d with
      | zero =>
        refine fun _ ↦ ⟨?_, fun _ _ _ ↦ by omega⟩
        change pRows P₀ P₁ = insR ((c0 P₁).take (h₀ - 0)) Tb
        rw [show h₀ - 0 = (c0 P₁).length by simp [h₀, len_c0], take_length]; exact pR_c0 hp P₀ P₁
      | succ d ih =>
        intro hd; obtain ⟨ihT, ihX⟩ := ih (Nat.le_of_succ_le hd); set k := h₀ - (d + 1)
        have hk : k < h₀ := by omega
        set Tk := insR ((c0 P₁).take k) Tb
        have hTk := isTR_l (isTR_pR P₀ (shT P₁)) ((c0 P₁).take k)
        have hstT : (exSt T₀ S d (Nat.le_of_succ_le hd)).T.val =
            colInsert ((c0 P₁)[k]'(by rw [len_c0]; exact hk)) Tk := by
          rw [ihT, show h₀ - d = k + 1 by omega, ins_tk]
        let st := exSt T₀ S d (Nat.le_of_succ_le hd); let s := ex1 T₀ S d hd st
        have hrc : s.rc = colInsertCell ((c0 P₁)[k]'(by rw [len_c0]; exact hk)) Tk := by
          obtain ⟨hkp, hrcp⟩ := rm_pSke hp P₀ P₁ hk; dsimp only [pCell] at hrcp
          rw [← hrcp, s.hrc_def]; exact st.S.rightmostCell_eq_of_le (pSke P₀ P₁).val st.hle
            (fun a b hab ↦ (st.agree a b hab).trans (hS a b)) s.hk_pos hkp fun c hc he ↦ by
              have := (st.del c hc).1; rw [hS c.1 c.2, he] at this; omega
        have hsym : (s.next.T, s.x) = (⟨Tk, hTk⟩, (c0 P₁)[k]'(by rw [len_c0]; exact hk)) := by
          rw [← s.hsymm, show (⟨(st.T.val, s.rc), st.T.property,
                (isCorner_tableauShape_iff st.T.property).mp s.hcorner⟩ :
                {p : List (List ℕ) × ℕ × ℕ // _}) = colInsertEquiv (⟨Tk, hTk⟩,
                (c0 P₁)[k]'(by rw [len_c0]; exact hk)) from Subtype.ext <| by
              rw [colInsertEquiv_apply_coe]; exact Prod.ext hstT hrc,
            colInsertEquiv.symm_apply_apply]
        exact ⟨by simpa [exSt, s] using congrArg (fun z ↦ z.1.val) hsym, fun m hm hlt ↦
          hm.eq_or_lt.elim (fun hmk ↦ hmk ▸ (ex1_eq T₀ S (show h₀ - (k + 1) = d by omega)
            (by omega) (by omega)).1.trans (congrArg Prod.snd hsym)) fun _ ↦ ihX m (by omega) hlt⟩
    obtain ⟨hbotT, hbotX⟩ := hds h₀ le_rfl; let sb := exSt T₀ S h₀ le_rfl
    have hTb : sb.T.val = Tb := by simpa [Nat.sub_self] using hbotT
    let Sb : LR β₀ (sh sb.T) (shC β₁) := ⟨sb.S, exSt_cnt T₀ S, sb.lat⟩
    have hSb : ∀ i j, Sb.val i j = (pSke P₀ (shT P₁)).val i j := fun i j ↦ by
      have hm : (i, j) ∈ sh sb.T ↔ (i, j) ∈ pSh P₀ (shT P₁) := by
        dsimp only [sh]; simp only [pSh, hTb, Tb]
      by_cases hij : (i, j) ∈ sh sb.T
      · exact (sb.agree i j hij).trans <|
          (hS i j).trans ((pSke_spec hp P₀ P₁).1 _ _ (hm.mp hij))
      · exact (sb.S.zeros hij).trans ((pSke P₀ (shT P₁)).val.zeros (mt hm.mpr hij)).symm
    have hrec := inv_fwd n (shC β₁) hn' P₀ (shT P₁) sb.T Sb hTb hSb
    have hfst := congrArg Prod.fst hrec; have hsnd := congrArg Prod.snd hrec
    rw [invAux]; dsimp only
    change (Prod.mk (invAux n (shC β₁) hn' sb.T Sb).val.1
      (csT β₁ (exCol T₀ S) _ _ (invAux n (shC β₁) hn' sb.T Sb).val.2 _)) = (P₀, P₁)
    refine Prod.ext hfst (ext fun i j ↦ ?_); rw [csT_ap]
    by_cases hij : (i, j) ∈ β₁
    · rw [ite_eq_left hij]; rcases j with _ | j
      · have hi := mem_iff_lt_colLen.mp hij; rw [getD_eq_getElem _ _ (by simp [exCol, hi])]
        simp only [exCol, getElem_ofFn]; rw [hbotX i (by omega) hi, get_c0]
      · dsimp only; rw [hsnd, shT_ap, ite_eq_left (mShC.mpr hij)]
    · rw [ite_eq_right hij, P₁.zeros hij]

private theorem pLR_left (β₀ β₁ : YoungDiagram) (p : SSYT β₀ × SSYT β₁) :
    pLRInv β₀ β₁ ⟨pSh p.1 p.2, (pSSYT p.1 p.2, pSke p.1 p.2)⟩ = p :=
  inv_fwd (β₁.rowLen 0) β₁ rfl p.1 p.2
    ⟨(pSSYT p.1 p.2).toRows, (pSSYT p.1 p.2).isTableauRows_toRows⟩
    (lrC (pSSYT p.1 p.2).tableauShape_toRows.symm (pSke p.1 p.2))
    (toRows_ofRowsOfShape _ _ _ _) fun _ _ ↦ rfl
end InverseConstruction

/-- **Fulton's explicit column-insertion Littlewood--Richardson product bijection**:
bijects pairs `(P₀, P₁)` of semistandard Young tableaux of shapes `β₀` and `β₁` with triples
`(γ, P, S)` consisting of a Young diagram `γ`, a semistandard Young tableau `P` of shape `γ`, and
a Littlewood--Richardson skew tableau `S` of shape `γ / β₀` and content `β₁`. -/
noncomputable def prodLREquiv (β₀ β₁ : YoungDiagram) :
    SemistandardYoungTableau β₀ × SemistandardYoungTableau β₁ ≃
      Σ γ : YoungDiagram, SemistandardYoungTableau γ × TauCeti.LRTableau β₀ γ β₁ where
  toFun p := ⟨pSh p.1 p.2, (pSSYT p.1 p.2, pSke p.1 p.2)⟩
  invFun := pLRInv β₀ β₁
  left_inv := pLR_left β₀ β₁
  right_inv := pLR_right β₀ β₁

/-- The row list of the insertion tableau produced by `SemistandardYoungTableau.prodLREquiv` equals
successive column insertion of `P₁.colWord` from right to left into `P₀.toRows`. -/
@[simp, grind =] theorem prodLREquiv_snd_fst_toRows {β₀ β₁ : YoungDiagram}
    (P₀ : SemistandardYoungTableau β₀) (P₁ : SemistandardYoungTableau β₁) :
    (prodLREquiv β₀ β₁ (P₀, P₁)).2.1.toRows = P₁.colWord.foldr Plactic.colInsert P₀.toRows := by
  change (pSSYT P₀ P₁).toRows = pRows P₀ P₁
  exact toRows_ofRowsOfShape _ _ _ _

/-- The insertion tableau produced by `SemistandardYoungTableau.prodLREquiv` coincides with
Schensted insertion of `P₁.colWord ++ Plactic.rowReadingWord P₀.toRows`. -/
theorem prodLREquiv_snd_fst_eq_insertionTableau {β₀ β₁ : YoungDiagram}
    (P₀ : SemistandardYoungTableau β₀) (P₁ : SemistandardYoungTableau β₁) :
    (prodLREquiv β₀ β₁ (P₀, P₁)).2.1.toRows =
      Plactic.insertionTableau (P₁.colWord ++ Plactic.rowReadingWord P₀.toRows) := by
  rw [prodLREquiv_snd_fst_toRows, Plactic.insertionTableau_append_left,
    Plactic.insertionTableau_rowReadingWord P₀.isTableauRows_toRows]

/-- The content of the product tableau equals the sum of the contents of `P₀` and `P₁`. -/
@[simp, grind =] theorem content_prodLREquiv_snd_fst {β₀ β₁ : YoungDiagram}
    (P₀ : SemistandardYoungTableau β₀) (P₁ : SemistandardYoungTableau β₁) (a : ℕ) :
    (prodLREquiv β₀ β₁ (P₀, P₁)).2.1.content a = P₀.content a + P₁.content a := by
  rw [← count_flatten_toRows, prodLREquiv_snd_fst_toRows, ← count_flatten_toRows, ← count_colWord]
  induction P₁.colWord with | nil => simp | cons x xs ih =>
    rw [foldr_cons, (flatten_colInsert_perm (isTR_r P₀.isTableauRows_toRows xs) x).count_eq a,
      List.count_cons, List.count_cons, ih]; omega

/-- The shape of the product tableau has cardinality `β₀.card + β₁.card`. -/
@[simp, grind =] theorem card_prodLREquiv_fst {β₀ β₁ : YoungDiagram}
    (P₀ : SemistandardYoungTableau β₀) (P₁ : SemistandardYoungTableau β₁) :
    (prodLREquiv β₀ β₁ (P₀, P₁)).1.card = β₀.card + β₁.card :=
  (prodLREquiv β₀ β₁ (P₀, P₁)).2.2.card_eq

/-- Concrete non-trivial witness for `SemistandardYoungTableau.prodLREquiv` on `β₀ = (1)` and
`β₁ = (2, 2)`, checking both the forward and inverse images. -/
theorem prodLREquiv_witness :
    let β₀ := YoungDiagram.ofRowLens [1] (by decide)
    let β₁ := YoungDiagram.ofRowLens [2, 2] (by decide)
    let γ := YoungDiagram.ofRowLens [3, 2] (by decide)
    let P₀ : SemistandardYoungTableau β₀ := ofRowsOfShape β₀ [[2]]
      (List.isTableauRows_cons.mpr ⟨by simp, by decide, List.isRowAbove_nil _,
        List.isTableauRows_nil⟩) (by rw [rowLens_ofRowLens_eq_self (by decide)]; rfl)
    let P₁ : SemistandardYoungTableau β₁ := ofRowsOfShape β₁ [[1, 2], [3, 4]]
      (List.isTableauRows_cons.mpr ⟨by simp, by decide, ⟨by decide, by decide⟩,
        List.isTableauRows_cons.mpr ⟨by simp, by decide, List.isRowAbove_nil _,
          List.isTableauRows_nil⟩⟩)
      (by rw [rowLens_ofRowLens_eq_self (by decide)]; rfl)
    let P : SemistandardYoungTableau γ := ofRowsOfShape γ [[1, 2, 2], [3, 4]]
      (List.isTableauRows_cons.mpr ⟨by simp, by decide, ⟨by decide, by decide⟩,
        List.isTableauRows_cons.mpr ⟨by simp, by decide, List.isRowAbove_nil _,
          List.isTableauRows_nil⟩⟩)
      (by rw [rowLens_ofRowLens_eq_self (by decide)]; rfl)
    ∃ S : TauCeti.LRTableau β₀ γ β₁,
      S.val 0 1 = 0 ∧ S.val 0 2 = 0 ∧ S.val 1 0 = 1 ∧ S.val 1 1 = 1 ∧
      prodLREquiv β₀ β₁ (P₀, P₁) = ⟨γ, P, S⟩ ∧
      (prodLREquiv β₀ β₁).symm ⟨γ, P, S⟩ = (P₀, P₁) := by
  intro β₀ β₁ γ P₀ P₁ P; set res := prodLREquiv β₀ β₁ (P₀, P₁)
  have hrows : res.2.1.toRows = [[1, 2, 2], [3, 4]] := by
    have hc1 : P₁.colWord = [3, 1, 4, 2] := by
      simp only [colWord_def, P₁, toRows_ofRowsOfShape]; decide
    rw [show res = prodLREquiv β₀ β₁ (P₀, P₁) from rfl, prodLREquiv_snd_fst_toRows, hc1]
    simp only [P₀, toRows_ofRowsOfShape]; decide
  have hPto : P.toRows = [[1, 2, 2], [3, 4]] := toRows_ofRowsOfShape _ _ _ _
  have hγ : res.1 = γ := eq_of_toRows_eq (hrows.trans hPto.symm)
  let S : LR β₀ γ β₁ := lrC hγ res.2.2
  have hγ0 : γ.rowLen 0 = 3 := rowLen_ofRowLens ⟨0, by simp⟩
  have hrw : S.val.readingWord = [S.val 0 2, S.val 0 1, S.val 1 1, S.val 1 0] := by
    have hγ1 : γ.rowLen 1 = 2 := rowLen_ofRowLens ⟨1, by simp⟩
    have hβ0 : β₀.rowLen 0 = 1 := rowLen_ofRowLens ⟨0, by simp⟩
    have hβ1 : β₀.rowLen 1 = 0 := rowLen_eq_zero_iff.mpr (by
      rw [← length_rowLens, rowLens_ofRowLens_eq_self (by decide)]; simp)
    rw [S.val.readingWord_def, show γ.colLen 0 = 2 by
      rw [← length_rowLens, rowLens_ofRowLens_eq_self (by decide)]; rfl, List.range_succ,
      List.range_one]
    simp [TauCeti.SkewSemistandardYoungTableau.rowReadingWord_def, hγ0, hγ1, hβ0, hβ1,
      List.range'_succ]
  have h02 : S.val 0 2 = 0 := by_contra fun hne ↦ by
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hne
    have hc := List.isLatticeWord_iff.mp S.property.2 [S.val 0 2] (hrw ▸ ⟨_, rfl⟩) k
    rw [hk] at hc; simp at hc
  have h01 : S.val 0 1 = 0 := by
    have := S.val.row_weak (i := 0) (j₁ := 1) (j₂ := 2) (by omega)
      (mem_iff_lt_rowLen.mpr (hγ0 ▸ by decide)); omega
  have hc1 : [0, 0, S.val 1 1, S.val 1 0].count 1 = 2 := by
    have hb1 : β₁.rowLen 1 = 2 := rowLen_ofRowLens ⟨1, by simp⟩
    have hc := S.val.count_readingWord 1; rwa [hrw, h02, h01, congrFun S.property.1 1, hb1] at hc
  have h11 : S.val 1 1 = 1 := by_contra fun hne ↦ by
    by_cases h10 : S.val 1 0 = 1 <;> simp [hne, h10] at hc1
  have h10 : S.val 1 0 = 1 := by_contra fun hne ↦ by simp [h11, hne] at hc1
  have hres : res = ⟨γ, (P, S)⟩ := sigHeq hγ (hrows.trans hPto.symm) fun _ _ ↦ rfl
  exact ⟨S, h01, h02, h10, h11, hres, by rw [← hres]; exact (prodLREquiv β₀ β₁).symm_apply_apply _⟩
end SemistandardYoungTableau
