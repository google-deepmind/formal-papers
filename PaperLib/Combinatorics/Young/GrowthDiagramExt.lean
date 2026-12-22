module

public import PaperLib.Combinatorics.PermutationPattern.FerrersWilf
public import PaperLib.Combinatorics.Young.RectangularGrowth
public import TauCeti.Combinatorics.Young.RSK

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Perm
import Mathlib.SetTheory.Cardinal.Finite
import PaperLib.Combinatorics.Young.DecreasingSubsequence

/-!
# Fomin Growth Diagrams and Longest Decreasing Subsequences

This module develops **Fomin growth diagrams** on `YoungDiagram`, longest strictly decreasing
subsequences, and Ferrers-board boundary predicates, factored onto the canonical carriers in
`PaperLib.Combinatorics.Young.GrowthLocalRule` and `PaperLib.Combinatorics.Young.RectangularGrowth`:

1. **Longest strictly decreasing subsequence (`List.lds`)**: extremal characterizations, recurrence,
   and `List.lds_eq_length_robinsonSchensted_fst` equating `w.lds` with
   `(TauCeti.robinsonSchensted w).1.length`.
2. **Fomin's forward and backward local rules (`YoungDiagram.fominForward`,
   `YoungDiagram.fominBackward`)**: containment, cardinality conservation, and exact mutual-inverse
   theorems on valid local squares, delegated to `YoungDiagram.growthForward` and
   `YoungDiagram.growthBackward`.
3. **Growth diagrams (`Equiv.Perm.growthDiagram`)**: monotonicity, cell counts, boundary conditions,
   forward local rule (`Equiv.Perm.growthDiagram_succ_succ`), Ferrers-board vertex predicates
   (`Equiv.Perm.IsBoardVertex`, `Equiv.Perm.IsNEBoundaryVertex`), and northeast boundary extension
   (`Equiv.Perm.exists_isNEBoundaryVertex_ge`), delegated to `YoungDiagram.rectGrowth`.

## References

* S. Fomin, *Schensted algorithms for dual graded graphs*, J. Algebraic Combin. 4 (1995), 5–45.
* C. Krattenthaler, *Growth diagrams, increasing and decreasing chains in fillings of Ferrers
  shapes, and a new proof of a theorem of Backelin, West, and Xin*, Adv. in Appl. Math. 37
  (2006), 404–431.
* W. Y. C. Chen, E. Y. P. Deng, R. R. X. Du, R. P. Stanley, and C. H. Yan, *Crossings and
  nestings of matchings and partitions*, Trans. Amer. Math. Soc. 359 (2007), 1555–1575.
* Miklós Bóna, *Long increasing subsequences and non-algebraicity*, arXiv:2310.13649 (2023)
  (source licensed under CC BY 4.0).
-/

public section

/-! ### 1. Longest Strictly Decreasing Subsequence (`List.lds`) -/

namespace List

private lemma exists_strictMono_of_sublist {α : Type*} :
    ∀ {s w : List α}, s <+ w →
      ∃ f : Fin s.length → Fin w.length, StrictMono f ∧ ∀ k, w[(f k).val] = s[k.val]
  | _, _, .slnil => ⟨Fin.elim0, fun k ↦ k.elim0, fun k ↦ k.elim0⟩
  | _, _ :: _, .cons _ h => by
    obtain ⟨f, hf, hval⟩ := exists_strictMono_of_sublist h
    exact ⟨fun k ↦ (f k).succ, fun _ _ hk ↦ Fin.succ_lt_succ_iff.mpr (hf hk),
      fun k ↦ by simpa using hval k⟩
  | _ :: _, _ :: _, .cons_cons _ h => by
    obtain ⟨f, hf, hval⟩ := exists_strictMono_of_sublist h
    refine ⟨Fin.cases 0 (fun k ↦ (f k).succ), Fin.cases
      (Fin.cases (fun hk ↦ absurd hk (lt_irrefl _)) fun _ _ ↦ Fin.succ_pos _)
      (fun _ ↦ Fin.cases (fun hk ↦ absurd hk (Fin.not_lt_zero _))
        fun _ hk ↦ Fin.succ_lt_succ_iff.mpr (hf (Fin.succ_lt_succ_iff.mp hk))),
      Fin.cases rfl fun j ↦ by simpa using hval j⟩

private lemma sublist_map_of_finset {α : Type*} {w : List α} (S : Finset (Fin w.length)) :
    (S.sort (· ≤ ·)).map (fun i ↦ w[i.val]) <+ w := by
  have hsub : S.sort (· ≤ ·) <+ finRange w.length :=
    sublist_of_subperm_of_sortedLE
      ((Finset.sort_nodup S (· ≤ ·)).subperm fun x _ ↦ mem_finRange x)
      (Finset.sortedLT_sort S).sortedLE (sortedLT_finRange w.length).sortedLE
  have hmap := hsub.map (fun i : Fin w.length ↦ w[i.val])
  rwa [← List.ofFn_eq_map, ofFn_getElem] at hmap

private lemma sublist_filter_of_forall {α : Type*} {s w : List α} (p : α → Bool) (hs : s <+ w)
    (hp : ∀ x ∈ s, p x = true) : s <+ w.filter p := by
  induction hs with
  | slnil => simp
  | cons a _ ih => rw [filter_cons]; split_ifs <;> [exact .cons a (ih hp); exact ih hp]
  | cons_cons a _ ih =>
    rw [filter_cons, hp a mem_cons_self]
    exact .cons_cons a (ih fun x hx ↦ hp x (mem_cons_of_mem a hx))

section Lds

variable {α : Type*} [LinearOrder α]

/-- Length of a longest strictly decreasing (`SortedGT`) subsequence of `w : List α`. -/
@[expose] def lds (w : List α) : ℕ :=
  (Finset.univ.filter fun S : Finset (Fin w.length) ↦
    ∀ i ∈ S, ∀ j ∈ S, i < j → w[j.val] < w[i.val]).sup Finset.card

/-- Defining formula for `List.lds`. -/
theorem lds_def (w : List α) :
    w.lds = (Finset.univ.filter fun S : Finset (Fin w.length) ↦
      ∀ i ∈ S, ∀ j ∈ S, i < j → w[j.val] < w[i.val]).sup Finset.card := by rfl

private lemma sortedGT_sublist_iff_exists_decSet {w : List α} {m : ℕ} :
    (∃ s, s <+ w ∧ s.SortedGT ∧ m ≤ s.length) ↔
      ∃ S : Finset (Fin w.length),
        (∀ i ∈ S, ∀ j ∈ S, i < j → w[j.val] < w[i.val]) ∧ m ≤ S.card := by
  constructor
  · rintro ⟨s, hs, hgt, hm⟩
    obtain ⟨f, hf, hval⟩ := exists_strictMono_of_sublist hs
    refine ⟨Finset.univ.image f, fun i hi j hj hij ↦ ?_, ?_⟩
    · obtain ⟨k₁, -, rfl⟩ := Finset.mem_image.mp hi; obtain ⟨k₂, -, rfl⟩ := Finset.mem_image.mp hj
      rw [hval k₁, hval k₂]; exact hgt.getElem_gt_getElem_of_lt (hf.lt_iff_lt.mp hij)
    · rwa [Finset.card_image_of_injective _ hf.injective, Finset.card_univ, Fintype.card_fin]
  · rintro ⟨S, hS, hm⟩
    have hgt : ((S.sort (· ≤ ·)).map (fun i ↦ w[i.val])).SortedGT := by
      rw [sortedGT_iff_pairwise, pairwise_map, pairwise_iff_getElem]
      have hp := pairwise_iff_getElem.mp (Finset.sortedLT_sort S).pairwise
      intro a b ha hb hab
      exact hS _ ((Finset.mem_sort (r := (· ≤ ·))).mp (getElem_mem ha)) _
        ((Finset.mem_sort (r := (· ≤ ·))).mp (getElem_mem hb)) (hp a b ha hb hab)
    exact ⟨_, sublist_map_of_finset S, hgt, by simpa [Finset.length_sort] using hm⟩

/-- Lower-bound characterization of `List.lds`. -/
theorem le_lds_iff {w : List α} {m : ℕ} :
    m ≤ w.lds ↔ ∃ s, s <+ w ∧ s.SortedGT ∧ m ≤ s.length := by
  rw [sortedGT_sublist_iff_exists_decSet]
  refine ⟨fun hm ↦ ?_, fun ⟨S, hS, hm⟩ ↦ ?_⟩
  · by_cases hm0 : m = 0
    · exact ⟨∅, fun _ hi ↦ absurd hi (Finset.notMem_empty _), by omega⟩
    · by_contra hno; push Not at hno
      have hsup : w.lds ≤ m - 1 := by
        rw [lds_def]
        exact Finset.sup_le fun S hS ↦ Nat.le_sub_one_of_lt (hno S (Finset.mem_filter.mp hS).2)
      omega
  · rw [lds_def]
    exact hm.trans
      (Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_univ S, hS⟩))

/-- Any strictly decreasing sublist of `w` has length at most `w.lds`. -/
theorem sublist_length_le_lds {w s : List α} (hs : s <+ w) (hgt : s.SortedGT) :
    s.length ≤ w.lds :=
  le_lds_iff.mpr ⟨s, hs, hgt, le_rfl⟩

/-- Upper-bound characterization of `List.lds`. -/
theorem lds_le_iff {w : List α} {m : ℕ} :
    w.lds ≤ m ↔ ∀ s, s <+ w → s.SortedGT → s.length ≤ m := by
  refine ⟨fun h s hs hgt ↦ (sublist_length_le_lds hs hgt).trans h, fun h ↦ ?_⟩
  rw [lds_def]
  refine Finset.sup_le fun S hS ↦ ?_
  obtain ⟨s, hs, hgt, hlen⟩ :=
    sortedGT_sublist_iff_exists_decSet.mpr ⟨S, (Finset.mem_filter.mp hS).2, le_rfl⟩
  exact hlen.trans (h s hs hgt)

/-- Existence of a strictly decreasing sublist of exact length `m` iff `m ≤ w.lds`. -/
theorem exists_sortedGT_sublist_length_eq_iff_le_lds {w : List α} {m : ℕ} :
    (∃ s, s <+ w ∧ s.SortedGT ∧ s.length = m) ↔ m ≤ w.lds := by
  refine ⟨by rintro ⟨s, hs, hgt, rfl⟩; exact sublist_length_le_lds hs hgt, fun hm ↦ ?_⟩
  obtain ⟨s, hs, hgt, hslen⟩ := le_lds_iff.mp hm
  refine ⟨s.take m, (take_sublist m s).trans hs, ?_, by simp [hslen]⟩
  rw [sortedGT_iff_pairwise] at hgt ⊢; exact hgt.sublist (take_sublist m s)

/-- `List.lds` vanishes on the empty list. -/
@[simp] theorem lds_nil : ([] : List α).lds = 0 :=
  Nat.eq_zero_of_le_zero <| lds_le_iff.mpr fun _ hs _ ↦ by rw [eq_nil_of_sublist_nil hs]; simp

/-- A singleton list has `lds` equal to `1`. -/
@[simp] theorem lds_singleton (a : α) : [a].lds = 1 :=
  le_antisymm (lds_le_iff.mpr fun s hs _ ↦ by simpa using hs.length_le)
    (sublist_length_le_lds (Sublist.refl [a]) (by simp [sortedGT_iff_pairwise]))

/-- Recurrence for `List.lds` on `a :: w`. -/
theorem lds_cons (a : α) (w : List α) :
    (a :: w).lds = max w.lds ((w.filter fun b ↦ decide (b < a)).lds + 1) := by
  refine le_antisymm (lds_le_iff.mpr fun s hs hgt ↦ ?_) ?_
  · cases hs with
    | cons _ hsw => exact le_max_of_le_left (sublist_length_le_lds hsw hgt)
    | cons_cons _ hsw =>
      obtain ⟨hlt, hgt'⟩ := sortedGT_cons.mp hgt
      have hfilt := sublist_filter_of_forall (fun b ↦ decide (b < a)) hsw
        fun b hb ↦ decide_eq_true (hlt b hb)
      exact le_max_of_le_right (by simpa using Nat.succ_le_succ (sublist_length_le_lds hfilt hgt'))
  · refine max_le (lds_le_iff.mpr fun s hs hgt ↦ sublist_length_le_lds (.cons a hs) hgt) ?_
    obtain ⟨s, hs, hgt, hslen⟩ := exists_sortedGT_sublist_length_eq_iff_le_lds.mpr
      (le_refl (w.filter fun b ↦ decide (b < a)).lds)
    have hlt : ∀ b ∈ s, b < a := fun b hb ↦ by simpa using (mem_filter.mp (hs.subset hb)).2
    simpa [hslen] using sublist_length_le_lds (.cons_cons a (hs.trans filter_sublist))
      (sortedGT_cons.mpr ⟨hlt, hgt⟩)

/-- Dropping the head does not increase `List.lds`. -/
theorem le_lds_cons (a : α) (w : List α) : w.lds ≤ (a :: w).lds := by
  rw [lds_cons]; exact le_max_left _ _

/-- Adding a single element increases `List.lds` by at most `1`. -/
theorem lds_cons_le (a : α) (w : List α) : (a :: w).lds ≤ w.lds + 1 := by
  rw [lds_cons]; exact max_le (Nat.le_succ _) (Nat.succ_le_succ
    (lds_le_iff.mpr fun s hs hgt ↦ sublist_length_le_lds (hs.trans filter_sublist) hgt))

/-- `List.lds` is monotone under taking sublists. -/
theorem lds_mono_sublist {u v : List α} (h : u <+ v) : u.lds ≤ v.lds :=
  lds_le_iff.mpr fun _ hs hgt ↦ sublist_length_le_lds (hs.trans h) hgt

/-- `List.lds` is at most the length of the list. -/
theorem lds_le_length (w : List α) : w.lds ≤ w.length :=
  lds_le_iff.mpr fun _ hs _ ↦ hs.length_le

/-- `0 < w.lds` if and only if `w ≠ []`. -/
theorem lds_pos_iff {w : List α} : 0 < w.lds ↔ w ≠ [] := by
  cases w with
  | nil => simp
  | cons a w =>
    simp only [ne_eq, reduceCtorEq, not_false_eq_true, iff_true]
    rw [lds_cons]; exact lt_max_of_lt_right (Nat.succ_pos _)

/-- **Schensted's dual theorem (`lds` = tableau height)**: the length of a longest strictly
decreasing subsequence of `w` equals the number of rows of `(TauCeti.robinsonSchensted w).1`. -/
theorem lds_eq_length_robinsonSchensted_fst (w : List α) :
    w.lds = (TauCeti.robinsonSchensted w).1.length := by
  have hiff (m : ℕ) : m ≤ w.lds ↔ m ≤ (TauCeti.robinsonSchensted w).1.length := by
    rw [← exists_sortedGT_sublist_length_eq_iff_le_lds,
      exists_sortedGT_sublist_length_iff_le_length_robinsonSchensted_fst']
  exact le_antisymm ((hiff w.lds).mp le_rfl) ((hiff _).mpr le_rfl)

end Lds

end List

/-! ### 2. Fomin's Forward and Backward Local Rules on `YoungDiagram` -/

namespace YoungDiagram

private lemma cells_eq_iff (μ ν : YoungDiagram) : μ.cells = ν.cells ↔ μ = ν :=
  ⟨YoungDiagram.ext, fun h ↦ h ▸ rfl⟩

/-- Validity predicate for `(bl, br, tl, b)` in Fomin's forward local rule. -/
@[expose] def IsFominForwardSquare (bl br tl : YoungDiagram) (b : Bool) : Prop :=
  (bl ≤ br ∧ br.card ≤ bl.card + 1) ∧
    (bl ≤ tl ∧ tl.card ≤ bl.card + 1) ∧ (b = true → bl = br ∧ bl = tl)

/-- Defining formula for `YoungDiagram.IsFominForwardSquare`. -/
theorem isFominForwardSquare_def (bl br tl : YoungDiagram) (b : Bool) :
    IsFominForwardSquare bl br tl b ↔
      (bl ≤ br ∧ br.card ≤ bl.card + 1) ∧
        (bl ≤ tl ∧ tl.card ≤ bl.card + 1) ∧ (b = true → bl = br ∧ bl = tl) := Iff.rfl

@[simp, grind =]
theorem isFominForwardSquare_iff (bl br tl : YoungDiagram) (b : Bool) :
    IsFominForwardSquare bl br tl b ↔
      (bl ≤ br ∧ br.card ≤ bl.card + 1) ∧
        (bl ≤ tl ∧ tl.card ≤ bl.card + 1) ∧ (b = true → bl = br ∧ bl = tl) := Iff.rfl

/-- Validity predicate for `(br, tl, tr)` in Fomin's backward local rule. -/
@[expose] def IsFominBackwardSquare (br tl tr : YoungDiagram) : Prop :=
  (br ≤ tr ∧ tr.card ≤ br.card + 1) ∧ (tl ≤ tr ∧ tr.card ≤ tl.card + 1)

/-- Defining formula for `YoungDiagram.IsFominBackwardSquare`. -/
theorem isFominBackwardSquare_def (br tl tr : YoungDiagram) :
    IsFominBackwardSquare br tl tr ↔
      (br ≤ tr ∧ tr.card ≤ br.card + 1) ∧ (tl ≤ tr ∧ tr.card ≤ tl.card + 1) := Iff.rfl

@[simp, grind =]
theorem isFominBackwardSquare_iff (br tl tr : YoungDiagram) :
    IsFominBackwardSquare br tl tr ↔
      (br ≤ tr ∧ tr.card ≤ br.card + 1) ∧ (tl ≤ tr ∧ tr.card ≤ tl.card + 1) := Iff.rfl

/-- Covered-pair factorization on `YoungDiagram`: if `μ < ν` and `ν.card ≤ μ.card + 1`, then `ν`
is obtained from `μ` by adding a unique addable cell `c`. -/
theorem exists_isAddable_eq_addCell_of_le_card_le {μ ν : YoungDiagram} (hle : μ ≤ ν)
    (hcard : ν.card ≤ μ.card + 1) (hne : μ ≠ ν) :
    ∃ c : ℕ × ℕ, IsAddable μ c ∧ ν = μ.addCell c :=
  exists_isAddable_of_le_card_le hle hcard hne

/-- Unique row index where `ν.rowLen r = μ.rowLen r + 1` for a covered pair `μ < ν`. -/
theorem existsUnique_rowLen_succ_of_le_card_le {μ ν : YoungDiagram} (hle : μ ≤ ν)
    (hcard : ν.card ≤ μ.card + 1) (hne : μ ≠ ν) :
    ∃! r : ℕ, ν.rowLen r = μ.rowLen r + 1 := by
  obtain ⟨c, hadd, rfl⟩ := exists_isAddable_of_le_card_le hle hcard hne
  refine ⟨c.1, by simp [hadd.rowLen_addCell], fun r hr ↦ ?_⟩
  have hr' : (μ.addCell c).rowLen r = μ.rowLen r + 1 := hr
  rw [hadd.rowLen_addCell] at hr'; split_ifs at hr' with hcr <;> [exact hcr.symm; omega]

private lemma diffRow_addCell {μ : YoungDiagram} {c : ℕ × ℕ} (hadd : IsAddable μ c) :
    ((List.range ((μ.addCell c).colLen 0)).find?
      fun i ↦ decide ((μ.addCell c).rowLen i ≠ μ.rowLen i)).getD 0 = c.1 := by
  have hc_lt : c.1 < (μ.addCell c).colLen 0 := lt_colLen_zero_of_mem (mem_addCell_self μ c)
  have hfind : (List.range ((μ.addCell c).colLen 0)).find?
      (fun i ↦ decide ((μ.addCell c).rowLen i ≠ μ.rowLen i)) = some c.1 := by
    rw [List.find?_eq_some_iff_getElem]
    exact ⟨by simp [hadd.rowLen_addCell], c.1, by simpa using hc_lt, by simp, fun j hj ↦ by
      simp [hadd.rowLen_addCell, show c.1 ≠ j by omega]⟩
  simp only [hfind, Option.getD_some]

/-- Fomin's forward local rule on `YoungDiagram`: computes `tr` from `(bl, br, tl, b)`. -/
@[expose] def fominForward (bl br tl : YoungDiagram) (b : Bool) : YoungDiagram :=
  if b then bl.addCell (0, bl.rowLen 0)
  else if br.cells ≠ tl.cells then br ⊔ tl
  else if bl.cells = br.cells then bl
  else let r := ((List.range (br.colLen 0)).find?
      fun i ↦ decide (br.rowLen i ≠ bl.rowLen i)).getD 0
    br.addCell (r + 1, br.rowLen (r + 1))

/-- Fomin's backward local rule on `YoungDiagram`: recovers `(bl, b)` from `(br, tl, tr)`. -/
@[expose] def fominBackward (br tl tr : YoungDiagram) : YoungDiagram × Bool :=
  if br.cells ≠ tl.cells then (br ⊓ tl, false)
  else if tr.cells = br.cells then (br, false)
  else
    let r := ((List.range (tr.colLen 0)).find?
      fun i ↦ decide (tr.rowLen i ≠ br.rowLen i)).getD 0
    if r = 0 then (br, true) else (br.erase (r - 1, br.rowLen (r - 1) - 1), false)

/-- Defining formula for `YoungDiagram.fominForward`. -/
theorem fominForward_def (bl br tl : YoungDiagram) (b : Bool) :
    fominForward bl br tl b =
      if b then bl.addCell (0, bl.rowLen 0)
      else if br.cells ≠ tl.cells then br ⊔ tl
      else if bl.cells = br.cells then bl
      else let r := ((List.range (br.colLen 0)).find?
          fun i ↦ decide (br.rowLen i ≠ bl.rowLen i)).getD 0
        br.addCell (r + 1, br.rowLen (r + 1)) := by rfl

/-- Defining formula for `YoungDiagram.fominBackward`. -/
theorem fominBackward_def (br tl tr : YoungDiagram) :
    fominBackward br tl tr =
      if br.cells ≠ tl.cells then (br ⊓ tl, false)
      else if tr.cells = br.cells then (br, false)
      else let r := ((List.range (tr.colLen 0)).find?
          fun i ↦ decide (tr.rowLen i ≠ br.rowLen i)).getD 0
        if r = 0 then (br, true)
        else (br.erase (r - 1, br.rowLen (r - 1) - 1), false) := by rfl

/-- On every valid forward square, `fominForward` equals `GrowthLocalRule.growthForward`. -/
theorem fominForward_eq_growthForward {bl br tl : YoungDiagram} {b : Bool}
    (h : IsFominForwardSquare bl br tl b) :
    fominForward bl br tl b = growthForward bl br tl (if b then 1 else 0) := by
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases hne : br = tl
    · subst hne
      by_cases hbl : bl = br
      · subst hbl; simp [fominForward, growthForward_eq_right_of_eq_left rfl le_rfl]
      · obtain ⟨c, hadd, rfl⟩ := exists_isAddable_of_le_card_le h.1.1 h.1.2 hbl
        have hnec : bl.cells ≠ (bl.addCell c).cells := fun h' ↦ hadd.notMem (by
          have := mem_addCell_self bl c; rwa [← mem_cells, ← h'] at this)
        simp only [fominForward, Bool.false_eq_true, ↓reduceIte, ne_eq, not_true_eq_false, hnec,
          diffRow_addCell hadd, growthForward_addCell_self hadd]
    · have hnec : br.cells ≠ tl.cells := fun h' ↦ hne (YoungDiagram.ext h')
      simp [fominForward, hnec,
        growthForward_eq_sup_of_le_card_le h.1.1 h.1.2 h.2.1.1 h.2.1.2 hne]
  · obtain ⟨rfl, rfl⟩ := h.2.2 rfl
    simp [fominForward, growthForward_self_one]

/-- On every valid backward square, `fominBackward` equals `GrowthLocalRule.growthBackward`. -/
theorem fominBackward_eq_growthBackward {br tl tr : YoungDiagram}
    (h : IsFominBackwardSquare br tl tr) :
    fominBackward br tl tr =
      let res := growthBackward br tl tr
      (res.1, decide (res.2 = 1)) := by
  by_cases hne : br = tl
  · subst hne
    by_cases htr : tr = br
    · subst htr; simp [fominBackward, growthBackward_self]
    · obtain ⟨c, hadd, rfl⟩ := exists_isAddable_of_le_card_le h.1.1 h.1.2 (Ne.symm htr)
      have hnec : (br.addCell c).cells ≠ br.cells := fun h' ↦ hadd.notMem (by
        have := mem_addCell_self br c; rwa [← mem_cells, h'] at this)
      simp only [fominBackward, ne_eq, not_true_eq_false, ↓reduceIte, hnec, diffRow_addCell hadd]
      cases hc0 : c.1 with
      | zero =>
        have hceq : c = (0, br.rowLen 0) := Prod.ext hc0 (by rw [hadd.snd_eq_rowLen, hc0])
        subst hceq; simp [growthBackward_addCell_zero]
      | succ k =>
        have hcpos : 0 < c.1 := by omega
        rw [growthBackward_addCell_succ hadd hcpos, show c.1 - 1 = k by omega]; simp
  · have hnec : br.cells ≠ tl.cells := fun h' ↦ hne (YoungDiagram.ext h')
    simp [fominBackward, hnec, growthBackward_eq_of_ne h.1.1 h.1.2 h.2.1 h.2.2 hne]

/-- `fominForward` is symmetric in `br` and `tl`. -/
theorem fominForward_symm (bl br tl : YoungDiagram) (b : Bool) :
    fominForward bl br tl b = fominForward bl tl br b := by
  cases b
  · dsimp only [fominForward]
    by_cases h : br.cells = tl.cells
    · obtain rfl : br = tl := YoungDiagram.ext h; simp
    · have hrev : tl.cells ≠ br.cells := fun h' ↦ h h'.symm
      simp [ne_eq, h, hrev, sup_comm]
  · simp [fominForward]

/-- `fominBackward` is symmetric in `br` and `tl`. -/
theorem fominBackward_symm (br tl tr : YoungDiagram) :
    fominBackward br tl tr = fominBackward tl br tr := by
  dsimp only [fominBackward]
  by_cases h : br.cells = tl.cells
  · obtain rfl : br = tl := YoungDiagram.ext h; simp
  · have hrev : tl.cells ≠ br.cells := fun h' ↦ h h'.symm
    simp [ne_eq, h, hrev, inf_comm]

/-- When `b = true`, `fominForward` adds a cell to row `0` of `bl`. -/
theorem fominForward_true (bl br tl : YoungDiagram) :
    fominForward bl br tl true = bl.addCell (0, bl.rowLen 0) := by
  simp [fominForward]

/-- When `br ≠ tl` and `b = false`, `fominForward` returns `br ⊔ tl`. -/
theorem fominForward_of_ne (bl : YoungDiagram) {br tl : YoungDiagram} (hne : br ≠ tl) :
    fominForward bl br tl false = br ⊔ tl := by
  have hc : br.cells ≠ tl.cells := fun h ↦ hne (YoungDiagram.ext h)
  simp [fominForward, ne_eq, hc]

/-- When `br = bl ≤ tl` and `b = false`, `fominForward` returns `tl`. -/
theorem fominForward_eq_of_br_eq_bl {bl tl : YoungDiagram} (hle : bl ≤ tl) :
    fominForward bl bl tl false = tl := by
  by_cases h : bl = tl <;> [subst h; rw [fominForward_of_ne bl h, sup_eq_right.mpr hle]]
  simp [fominForward]

/-- When `tl = bl ≤ br` and `b = false`, `fominForward` returns `br`. -/
theorem fominForward_eq_of_tl_eq_bl {bl br : YoungDiagram} (hle : bl ≤ br) :
    fominForward bl br bl false = br := by
  rw [fominForward_symm]; exact fominForward_eq_of_br_eq_bl hle

/-- When `br = tl = bl.addCell c` for an addable cell `c`, `fominForward` adds a cell at row
`c.1 + 1`. -/
theorem fominForward_addCell {bl : YoungDiagram} {c : ℕ × ℕ} (hadd : IsAddable bl c) :
    fominForward bl (bl.addCell c) (bl.addCell c) false =
      (bl.addCell c).addCell (c.1 + 1, (bl.addCell c).rowLen (c.1 + 1)) := by
  have hne : bl.cells ≠ (bl.addCell c).cells := fun h ↦ hadd.notMem (by
    have := mem_addCell_self bl c; rwa [← mem_cells, ← h] at this)
  simp only [fominForward, Bool.false_eq_true, ↓reduceIte, ne_eq, not_true_eq_false, hne,
    diffRow_addCell hadd]

/-- On a valid forward square, `br ≤ fominForward bl br tl b`. -/
theorem br_le_fominForward {bl br tl : YoungDiagram} {b : Bool}
    (h : IsFominForwardSquare bl br tl b) : br ≤ fominForward bl br tl b := by
  rw [fominForward_eq_growthForward h]
  exact (isVerticalStrip_growthForward (interlacedBy_of_le_card_le h.1.1 h.1.2)
    (isVerticalStrip_of_le_card_le h.2.1.1 h.2.1.2) (by cases b <;> simp)).le

/-- On a valid forward square, `tl ≤ fominForward bl br tl b`. -/
theorem tl_le_fominForward {bl br tl : YoungDiagram} {b : Bool}
    (h : IsFominForwardSquare bl br tl b) : tl ≤ fominForward bl br tl b := by
  rw [fominForward_eq_growthForward h]
  exact (interlacedBy_growthForward _ (interlacedBy_of_le_card_le h.1.1 h.1.2)
    (isVerticalStrip_of_le_card_le h.2.1.1 h.2.1.2)).le

/-- On a valid forward square, `bl ≤ fominForward bl br tl b`. -/
theorem bl_le_fominForward {bl br tl : YoungDiagram} {b : Bool}
    (h : IsFominForwardSquare bl br tl b) : bl ≤ fominForward bl br tl b :=
  h.1.1.trans (br_le_fominForward h)

/-- Cell-count conservation for `fominForward` in additive form. -/
theorem card_fominForward_add {bl br tl : YoungDiagram} {b : Bool}
    (h : IsFominForwardSquare bl br tl b) :
    (fominForward bl br tl b).card + bl.card = br.card + tl.card + if b then 1 else 0 := by
  rw [fominForward_eq_growthForward h]
  exact card_growthForward _ (interlacedBy_of_le_card_le h.1.1 h.1.2)
    (isVerticalStrip_of_le_card_le h.2.1.1 h.2.1.2)

/-- Row-step cell-count conservation for `fominForward`. -/
theorem card_fominForward_sub {bl br tl : YoungDiagram} {b : Bool}
    (h : IsFominForwardSquare bl br tl b) :
    (fominForward bl br tl b).card - br.card = (tl.card - bl.card) + if b then 1 else 0 := by
  have h1 := card_fominForward_add h
  have h2 : bl.card ≤ tl.card := Finset.card_le_card h.2.1.1
  have h3 : br.card ≤ (fominForward bl br tl b).card := Finset.card_le_card (br_le_fominForward h)
  omega

/-- Column-step cell-count conservation for `fominForward`. -/
theorem card_fominForward_sub_tl {bl br tl : YoungDiagram} {b : Bool}
    (h : IsFominForwardSquare bl br tl b) :
    (fominForward bl br tl b).card - tl.card = (br.card - bl.card) + if b then 1 else 0 := by
  rw [fominForward_symm]; exact card_fominForward_sub ⟨h.2.1, h.1, fun hb ↦ (h.2.2 hb).symm⟩

/-- The output of `fominForward` on a valid forward square forms a valid backward square. -/
theorem isFominBackwardSquare_fominForward {bl br tl : YoungDiagram} {b : Bool}
    (h : IsFominForwardSquare bl br tl b) :
    IsFominBackwardSquare br tl (fominForward bl br tl b) := by
  have hadd := card_fominForward_add h
  have h1 := h.2.1.2; have h2 := h.1.2
  have h3 : bl.card ≤ tl.card := Finset.card_le_card h.2.1.1
  have h4 : bl.card ≤ br.card := Finset.card_le_card h.1.1
  refine ⟨⟨br_le_fominForward h, ?_⟩, ⟨tl_le_fominForward h, ?_⟩⟩ <;>
    (cases b; · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hadd; omega
     · simp only [↓reduceIte] at hadd; obtain ⟨rfl, rfl⟩ := h.2.2 rfl; omega)

/-- On any backward triple, `(fominBackward br tl tr).1 ≤ br`. -/
theorem fominBackward_le_br (br tl tr : YoungDiagram) : (fominBackward br tl tr).1 ≤ br := by
  dsimp only [fominBackward]
  split_ifs <;> [exact inf_le_left; exact le_rfl; exact le_rfl; exact erase_le _ _]

/-- On any backward triple, `(fominBackward br tl tr).1 ≤ tl`. -/
theorem fominBackward_le_tl (br tl tr : YoungDiagram) : (fominBackward br tl tr).1 ≤ tl := by
  rw [fominBackward_symm]; exact fominBackward_le_br tl br tr

/-- On a valid backward square, `(fominBackward br tl tr).1 ≤ tr`. -/
theorem fominBackward_le_tr {br tl tr : YoungDiagram} (h : IsFominBackwardSquare br tl tr) :
    (fominBackward br tl tr).1 ≤ tr :=
  (fominBackward_le_br br tl tr).trans h.1.1

/-- Cell-count conservation for `fominBackward` in additive form. -/
theorem fominBackward_card_conservation {br tl tr : YoungDiagram}
    (h : IsFominBackwardSquare br tl tr) :
    tr.card + (fominBackward br tl tr).1.card =
      br.card + tl.card + if (fominBackward br tl tr).2 then 1 else 0 := by
  have hvs := isVerticalStrip_of_le_card_le h.1.1 h.1.2
  have hint := interlacedBy_of_le_card_le h.2.1 h.2.2
  have hfwd := growthForward_growthBackward hvs hint
  have hcard := card_growthForward (growthBackward br tl tr).2
    (interlacedBy_fst_growthBackward hvs hint) (isVerticalStrip_fst_growthBackward hvs hint)
  rw [hfwd] at hcard
  rw [fominBackward_eq_growthBackward h]
  dsimp only
  rw [hcard]
  have hsnd := snd_growthBackward_le_one tl hvs
  split_ifs with h1
  · rw [of_decide_eq_true h1]
  · simp only [Bool.not_eq_true, decide_eq_false_iff_not] at h1
    omega

/-- Row-step cell-count conservation for `fominBackward`. -/
theorem fominBackward_card_sub_br {br tl tr : YoungDiagram}
    (h : IsFominBackwardSquare br tl tr) :
    tr.card - br.card =
      (tl.card - (fominBackward br tl tr).1.card) +
        if (fominBackward br tl tr).2 then 1 else 0 := by
  have h1 := fominBackward_card_conservation h
  have h2 : br.card ≤ tr.card := Finset.card_le_card h.1.1
  have h3 : (fominBackward br tl tr).1.card ≤ tl.card :=
    Finset.card_le_card (fominBackward_le_tl br tl tr)
  omega

/-- Column-step cell-count conservation for `fominBackward`. -/
theorem fominBackward_card_sub_tl {br tl tr : YoungDiagram}
    (h : IsFominBackwardSquare br tl tr) :
    tr.card - tl.card =
      (br.card - (fominBackward br tl tr).1.card) +
        if (fominBackward br tl tr).2 then 1 else 0 := by
  rw [fominBackward_symm]; exact fominBackward_card_sub_br ⟨h.2, h.1⟩

/-- The output of `fominBackward` on a valid backward square forms a valid forward square. -/
theorem isFominForwardSquare_fominBackward {br tl tr : YoungDiagram}
    (h : IsFominBackwardSquare br tl tr) :
    IsFominForwardSquare (fominBackward br tl tr).1 br tl (fominBackward br tl tr).2 := by
  have hbc := fominBackward_eq_growthBackward h
  have h1 : br.card ≤ (growthBackward br tl tr).1.card + 1 :=
    card_le_fst_growthBackward_stepCover_left h.1.1 h.1.2 h.2.1 h.2.2
  have h2 : tl.card ≤ (growthBackward br tl tr).1.card + 1 :=
    card_le_fst_growthBackward_stepCover_right h.1.1 h.1.2 h.2.1 h.2.2
  refine ⟨⟨fominBackward_le_br br tl tr, ?_⟩, ⟨fominBackward_le_tl br tl tr, ?_⟩, fun hb ↦ ?_⟩
  · rw [hbc]; exact h1
  · rw [hbc]; exact h2
  · rw [hbc] at hb ⊢
    exact fst_growthBackward_stepCover_eq_of_snd_eq_one h.1.1 h.1.2 h.2.1 h.2.2
      (decide_eq_true_eq.mp hb)

/-- **Mutual inverse property (forward then backward)**: on every valid forward square,
`fominBackward` recovers `(bl, b)` from `(br, tl, fominForward bl br tl b)`. -/
theorem fominBackward_fominForward {bl br tl : YoungDiagram} {b : Bool}
    (h : IsFominForwardSquare bl br tl b) :
    fominBackward br tl (fominForward bl br tl b) = (bl, b) := by
  rw [fominBackward_eq_growthBackward (isFominBackwardSquare_fominForward h),
    fominForward_eq_growthForward h,
    growthBackward_growthForward (interlacedBy_of_le_card_le h.1.1 h.1.2)
      (isVerticalStrip_of_le_card_le h.2.1.1 h.2.1.2) (by cases b <;> simp)]
  cases b <;> rfl

/-- **Mutual inverse property (backward then forward)**: on every valid backward square,
`fominForward` recovers `tr` from `(fominBackward br tl tr).1`, `br`, `tl`, and
`(fominBackward br tl tr).2`. -/
theorem fominForward_fominBackward {br tl tr : YoungDiagram}
    (h : IsFominBackwardSquare br tl tr) :
    fominForward (fominBackward br tl tr).1 br tl (fominBackward br tl tr).2 = tr := by
  rw [fominForward_eq_growthForward (isFominForwardSquare_fominBackward h),
    fominBackward_eq_growthBackward h]
  dsimp only
  have hsnd := snd_growthBackward_le_one tl (isVerticalStrip_of_le_card_le h.1.1 h.1.2)
  have heq : (if decide ((growthBackward br tl tr).2 = 1) = true then 1 else 0) =
      (growthBackward br tl tr).2 := by
    cases hb : (growthBackward br tl tr).2 with
    | zero => simp
    | succ k => have : k = 0 := by omega
                subst this; simp
  rw [heq]
  exact growthForward_growthBackward (isVerticalStrip_of_le_card_le h.1.1 h.1.2)
    (interlacedBy_of_le_card_le h.2.1 h.2.2)

end YoungDiagram

/-! ### 3. Growth Diagrams of Permutations and Ferrers-Board Vertices -/

namespace Equiv.Perm

open List TauCeti

private def growthWord {n : ℕ} (ω : Equiv.Perm (Fin n)) (i k : ℕ) : List (Fin n) :=
  ((List.ofFn ω).take i).filter fun x : Fin n ↦ decide ((x : ℕ) < k)

/-- The `(i, k)` Young diagram in Fomin's growth diagram of `ω : Equiv.Perm (Fin n)`: the shape of
the Robinson--Schensted insertion tableau of the first `i` values of `ω` that are strictly below
`k`. -/
@[expose] def growthDiagram {n : ℕ} (ω : Equiv.Perm (Fin n)) (i k : ℕ) : YoungDiagram :=
  List.tableauShape
    (TauCeti.robinsonSchensted
      (((List.ofFn ω).take i).filter fun x : Fin n ↦ decide ((x : ℕ) < k))).1
    (TauCeti.isTableauRows_robinsonSchensted_fst _)

/-- Defining row-length list formula for `Equiv.Perm.growthDiagram`. -/
theorem growthDiagram_def {n : ℕ} (ω : Equiv.Perm (Fin n)) (i k : ℕ) :
    (growthDiagram ω i k).rowLens =
      (TauCeti.robinsonSchensted
        (((List.ofFn ω).take i).filter fun x : Fin n ↦ decide ((x : ℕ) < k))).1.map
          List.length := by
  simp [growthDiagram, List.rowLens_tableauShape]

/-- Row length `r` of `growthDiagram ω i k` equals the length of row `r` of the insertion
tableau of the filtered prefix word. -/
theorem rowLen_growthDiagram {n : ℕ} (ω : Equiv.Perm (Fin n)) (i k r : ℕ) :
    (growthDiagram ω i k).rowLen r =
      ((TauCeti.robinsonSchensted
        (((List.ofFn ω).take i).filter fun x : Fin n ↦ decide ((x : ℕ) < k))).1.getD r
          []).length := by
  have h : ∀ L : List (List (Fin n)), (L.map List.length).getD r 0 = (L.getD r []).length :=
    fun L ↦ by cases hL : L[r]? <;> simp [List.getD_eq_getElem?_getD, hL]
  rw [← YoungDiagram.getD_rowLens, growthDiagram_def, h]

private lemma rowLen_growthDiagram_word {n : ℕ} (ω : Equiv.Perm (Fin n)) (i k r : ℕ) :
    (growthDiagram ω i k).rowLen r =
      ((TauCeti.robinsonSchensted (growthWord ω i k)).1.getD r []).length :=
  rowLen_growthDiagram ω i k r

private lemma growthDiagram_eq_of_rows_eq {n : ℕ} {ω : Equiv.Perm (Fin n)} {i₁ k₁ i₂ k₂ : ℕ}
    (h : (TauCeti.robinsonSchensted (growthWord ω i₁ k₁)).1 =
      (TauCeti.robinsonSchensted (growthWord ω i₂ k₂)).1) :
    growthDiagram ω i₁ k₁ = growthDiagram ω i₂ k₂ :=
  YoungDiagram.rowLen_injective (funext fun r ↦ by
    rw [rowLen_growthDiagram_word, rowLen_growthDiagram_word, h])

/-- Height `colLen 0` of `growthDiagram ω i k` equals `List.lds` of the filtered prefix word. -/
theorem colLen_zero_growthDiagram {n : ℕ} (ω : Equiv.Perm (Fin n)) (i k : ℕ) :
    (growthDiagram ω i k).colLen 0 =
      (((List.ofFn ω).take i).filter fun x : Fin n ↦ decide ((x : ℕ) < k)).lds := by
  rw [← YoungDiagram.length_rowLens, growthDiagram_def, List.length_map,
    ← List.lds_eq_length_robinsonSchensted_fst]

/-- Cell count of `growthDiagram ω i k`. -/
theorem card_growthDiagram {n : ℕ} (ω : Equiv.Perm (Fin n)) (i k : ℕ) :
    (growthDiagram ω i k).card =
      (((List.ofFn ω).take i).filter fun x : Fin n ↦ decide ((x : ℕ) < k)).length := by
  simp only [growthDiagram, List.card_tableauShape]
  exact (TauCeti.flatten_robinsonSchensted_fst_perm _).length_eq

/-- Finset cell-count formula for `growthDiagram ω i k`. -/
theorem card_growthDiagram_eq_finset {n : ℕ} (ω : Equiv.Perm (Fin n)) (i k : ℕ) :
    (growthDiagram ω i k).card =
      (Finset.univ.filter fun a : Fin n ↦ a.val < i ∧ (ω a : ℕ) < k).card := by
  rw [card_growthDiagram]
  induction i with
  | zero => simp
  | succ i ih =>
    by_cases hi : i < n
    · rw [show (List.ofFn ω).take (i + 1) = (List.ofFn ω).take i ++ [ω ⟨i, hi⟩] by
        simp [List.take_succ_eq_append_getElem, hi], List.filter_append, List.length_append, ih]
      simp only [Finset.card_filter]
      have hstep (a : Fin n) : (if a.val < i + 1 ∧ (ω a : ℕ) < k then 1 else 0) =
          (if a.val < i ∧ (ω a : ℕ) < k then 1 else 0) +
            if a = ⟨i, hi⟩ then (if (ω ⟨i, hi⟩ : ℕ) < k then 1 else 0) else 0 := by
        by_cases ha : a = ⟨i, hi⟩
        · subst ha; simp
        · have hne : a.val ≠ i := fun h ↦ ha (Fin.ext h)
          simp [ha, le_iff_lt_or_eq, hne]
      simp only [hstep, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      by_cases hlt : (ω ⟨i, hi⟩ : ℕ) < k <;> simp [hlt]
    · rw [List.take_of_length_le (by simp; omega)] at ih
      rw [List.take_of_length_le (by simp; omega), ih]
      congr 1; ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega

private def permGrid {n : ℕ} (ω : Equiv.Perm (Fin n)) (x y : ℕ) : ℕ :=
  if hy : y < n then if (ω ⟨y, hy⟩ : ℕ) = x then 1 else 0 else 0

private lemma permGrid_le_one {n : ℕ} (ω : Equiv.Perm (Fin n)) (x y : ℕ) : permGrid ω x y ≤ 1 := by
  dsimp [permGrid]; split_ifs <;> omega

private lemma range_filter_decide_eq (k a : ℕ) :
    (List.range k).filter (fun x ↦ decide (x = a)) = if a < k then [a] else [] := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.filter_append, ih]
    by_cases h : a < k
    · have hne : k ≠ a := by omega
      have hlt : a < k + 1 := by omega
      simp [h, hne, hlt]
    · by_cases heq : k = a
      · subst heq; simp
      · have hlt : ¬ a < k + 1 := by omega
        simp [h, heq, hlt]

private lemma rectRowWord_permGrid {n : ℕ} (ω : Equiv.Perm (Fin n)) (k i : ℕ) :
    YoungDiagram.rectRowWord (permGrid ω) k i = (growthWord ω i k).map Fin.val := by
  induction i with
  | zero => simp [growthWord]
  | succ i ih =>
    rw [YoungDiagram.rectRowWord_succ_right, ih]
    by_cases hi : i < n
    · have htake : (List.ofFn ω).take (i + 1) = (List.ofFn ω).take i ++ [ω ⟨i, hi⟩] := by
        simp [List.take_succ_eq_append_getElem, hi]
      rw [growthWord, growthWord, htake, List.filter_append, List.map_append]
      congr 1
      have hflt : ((List.range k).reverse.filter fun x ↦ permGrid ω x i = 1) =
          if (ω ⟨i, hi⟩ : ℕ) < k then [(ω ⟨i, hi⟩ : ℕ)] else [] := by
        have hcongr : ((List.range k).reverse.filter fun x ↦ decide (permGrid ω x i = 1)) =
            (List.range k).reverse.filter (fun x ↦ decide (x = (ω ⟨i, hi⟩ : ℕ))) := by
          refine List.filter_congr fun x _ ↦ ?_
          simp [permGrid, hi, eq_comm]
        change ((List.range k).reverse.filter fun x ↦ decide (permGrid ω x i = 1)) = _
        rw [hcongr, List.filter_reverse, range_filter_decide_eq]
        split_ifs <;> rfl
      rw [hflt]
      by_cases hlt : (ω ⟨i, hi⟩ : ℕ) < k <;> simp [hlt]
    · have hle : (List.ofFn ω).length ≤ i := by simp; omega
      have hnil : ((List.range k).reverse.filter fun x ↦ permGrid ω x i = 1) = [] :=
        List.filter_eq_nil_iff.mpr fun x _ ↦ by simp [permGrid, hi]
      rw [hnil, List.append_nil, growthWord, growthWord, List.take_of_length_le hle,
        List.take_of_length_le (by omega)]

private lemma growthDiagram_eq_rectGrowth {n : ℕ} (ω : Equiv.Perm (Fin n)) (i k : ℕ) :
    growthDiagram ω i k = YoungDiagram.rectGrowth (permGrid ω) k i := by
  rw [YoungDiagram.rectGrowth_eq_tableauShape_robinsonSchensted (permGrid_le_one ω) k i,
    rectRowWord_permGrid]
  have hmap := congrArg Prod.fst
    (Schensted.robinsonSchensted_map_of_strictMono Fin.val_strictMono (growthWord ω i k))
  refine YoungDiagram.rowLen_injective (funext fun r ↦ ?_)
  rw [rowLen_growthDiagram_word, List.rowLen_tableauShape, hmap]
  cases hL : (TauCeti.robinsonSchensted (growthWord ω i k)).1[r]? <;>
    simp [List.getD_eq_getElem?_getD, hL]

/-- Left boundary of `growthDiagram`. -/
@[simp] theorem growthDiagram_zero_left {n : ℕ} (ω : Equiv.Perm (Fin n)) (k : ℕ) :
    growthDiagram ω 0 k = ⊥ := by
  rw [growthDiagram_eq_rectGrowth, YoungDiagram.rectGrowth_zero_right]

/-- Bottom boundary of `growthDiagram`. -/
@[simp] theorem growthDiagram_zero_right {n : ℕ} (ω : Equiv.Perm (Fin n)) (i : ℕ) :
    growthDiagram ω i 0 = ⊥ := by
  rw [growthDiagram_eq_rectGrowth, YoungDiagram.rectGrowth_zero_left]

/-- Full `(n, n)` diagram equals the RSK shape of `ω`. -/
theorem growthDiagram_n_n {n : ℕ} (ω : Equiv.Perm (Fin n)) :
    growthDiagram ω n n = YoungDiagram.ofPartition (TauCeti.rsk n ω).1 := by
  have hrow : (growthDiagram ω n n).rowLens =
      (YoungDiagram.ofPartition (TauCeti.rsk n ω).1).rowLens := by
    rw [growthDiagram_def, Equiv.Perm.rowLens_ofPartition_rsk_apply,
      List.take_of_length_le (by simp),
      List.filter_eq_self.mpr fun x _ ↦ decide_eq_true x.isLt]
  exact YoungDiagram.rowLen_injective (funext fun r ↦ by
    rw [← YoungDiagram.getD_rowLens, ← YoungDiagram.getD_rowLens, hrow])

/-- Horizontal monotonicity of `growthDiagram`. -/
theorem growthDiagram_mono_left {n : ℕ} (ω : Equiv.Perm (Fin n)) (i k : ℕ) :
    growthDiagram ω i k ≤ growthDiagram ω (i + 1) k := by
  rw [growthDiagram_eq_rectGrowth, growthDiagram_eq_rectGrowth]
  exact (YoungDiagram.isVerticalStrip_rectGrowth (permGrid_le_one ω) k i).le

/-- Vertical monotonicity of `growthDiagram`. -/
theorem growthDiagram_mono_right {n : ℕ} (ω : Equiv.Perm (Fin n)) (i k : ℕ) :
    growthDiagram ω i k ≤ growthDiagram ω i (k + 1) := by
  rw [growthDiagram_eq_rectGrowth, growthDiagram_eq_rectGrowth]
  exact (YoungDiagram.interlacedBy_rectGrowth (permGrid_le_one ω) k i).le

/-- Adding one column increases the size of `growthDiagram` by at most `1`. -/
theorem card_growthDiagram_succ_left_le {n : ℕ} (ω : Equiv.Perm (Fin n)) (i k : ℕ) :
    (growthDiagram ω (i + 1) k).card ≤ (growthDiagram ω i k).card + 1 := by
  rw [card_growthDiagram_eq_finset, card_growthDiagram_eq_finset]
  by_cases hi : i < n
  · exact (Finset.card_le_card (Finset.subset_iff.mpr fun a ha ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff] at ha ⊢; omega)).trans (Finset.card_insert_le ⟨i, hi⟩ _)
  · exact (Finset.card_le_card fun a ha ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢; omega).trans
      (Nat.le_succ _)

/-- Raising the value threshold by one increases the size of `growthDiagram` by at most `1`. -/
theorem card_growthDiagram_succ_right_le {n : ℕ} (ω : Equiv.Perm (Fin n)) (i k : ℕ) :
    (growthDiagram ω i (k + 1)).card ≤ (growthDiagram ω i k).card + 1 := by
  rw [card_growthDiagram_eq_finset, card_growthDiagram_eq_finset]
  by_cases hk : k < n
  · refine (Finset.card_le_card fun a ha ↦ ?_).trans (Finset.card_insert_le (ω.symm ⟨k, hk⟩) _)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert] at ha ⊢
    exact (Nat.lt_succ_iff_lt_or_eq.mp ha.2).elim (fun h1 ↦ Or.inr ⟨ha.1, h1⟩)
      fun h1 ↦ Or.inl (ω.eq_symm_apply.mpr (Fin.ext h1))
  · exact (Finset.card_le_card fun a ha ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      exact ⟨ha.1, by omega⟩).trans (Nat.le_succ _)

/-- Every unit square `(i, k)` of `growthDiagram ω` is a valid forward square. -/
theorem isFominForwardSquare_growthDiagram {n : ℕ} (ω : Equiv.Perm (Fin n))
    {i k : ℕ} (hi : i < n) (hk : k < n) :
    YoungDiagram.IsFominForwardSquare (growthDiagram ω i k) (growthDiagram ω (i + 1) k)
      (growthDiagram ω i (k + 1)) (decide (ω ⟨i, hi⟩ = ⟨k, hk⟩)) := by
  refine ⟨⟨growthDiagram_mono_left ω i k, card_growthDiagram_succ_left_le ω i k⟩,
    ⟨growthDiagram_mono_right ω i k, card_growthDiagram_succ_right_le ω i k⟩, fun hb ↦ ?_⟩
  have hval : ω ⟨i, hi⟩ = ⟨k, hk⟩ := of_decide_eq_true hb
  have hw : (List.ofFn ω).Nodup := List.nodup_ofFn.mpr ω.injective
  have htake : (List.ofFn ω).take (i + 1) = (List.ofFn ω).take i ++ [ω ⟨i, hi⟩] := by
    simp [List.take_succ_eq_append_getElem, hi]
  have hbr : growthWord ω (i + 1) k = growthWord ω i k := by
    rw [growthWord, growthWord, htake, List.filter_append]
    simp [hval]
  have htl : growthWord ω i (k + 1) = growthWord ω i k := by
    refine List.filter_congr fun x hx ↦ ?_
    have hne : x ≠ ω ⟨i, hi⟩ := fun heq ↦ List.disjoint_take_drop hw le_rfl (heq ▸ hx)
      (List.mem_drop_iff_getElem.mpr ⟨0, by simp [hi], by simp⟩)
    have hnev : (x : ℕ) ≠ k := fun h ↦ hne (Fin.ext (h.trans (congrArg Fin.val hval).symm))
    simp only [decide_eq_decide]
    omega
  exact ⟨(growthDiagram_eq_of_rows_eq (by rw [hbr])).symm,
    (growthDiagram_eq_of_rows_eq (by rw [htl])).symm⟩

/-- **Fomin's forward local rule holds at every unit square of `Equiv.Perm.growthDiagram`.** -/
theorem growthDiagram_succ_succ {n : ℕ} (ω : Equiv.Perm (Fin n)) {i k : ℕ}
    (hi : i < n) (hk : k < n) :
    growthDiagram ω (i + 1) (k + 1) =
      YoungDiagram.fominForward (growthDiagram ω i k) (growthDiagram ω (i + 1) k)
        (growthDiagram ω i (k + 1)) (decide (ω ⟨i, hi⟩ = ⟨k, hk⟩)) := by
  have hsq := isFominForwardSquare_growthDiagram ω hi hk
  rw [YoungDiagram.fominForward_eq_growthForward hsq,
    growthDiagram_eq_rectGrowth, growthDiagram_eq_rectGrowth,
    growthDiagram_eq_rectGrowth, growthDiagram_eq_rectGrowth,
    YoungDiagram.rectGrowth_succ_succ]
  have hbit : permGrid ω k i = if decide (ω ⟨i, hi⟩ = ⟨k, hk⟩) then 1 else 0 := by
    simp only [permGrid, hi, ↓reduceDIte]
    by_cases heq : ω ⟨i, hi⟩ = ⟨k, hk⟩
    · simp [heq]
    · have hne : (ω ⟨i, hi⟩ : ℕ) ≠ k := fun h ↦ heq (Fin.ext h)
      simp [heq, hne]
  rw [hbit]
  exact YoungDiagram.growthForward_stepCover_symm
    (by rw [← growthDiagram_eq_rectGrowth, ← growthDiagram_eq_rectGrowth]; exact hsq.2.1.1)
    (by rw [← growthDiagram_eq_rectGrowth, ← growthDiagram_eq_rectGrowth]; exact hsq.2.1.2)
    (by rw [← growthDiagram_eq_rectGrowth, ← growthDiagram_eq_rectGrowth]; exact hsq.1.1)
    (by rw [← growthDiagram_eq_rectGrowth, ← growthDiagram_eq_rectGrowth]; exact hsq.1.2)
    fun hb ↦ by
      rw [← growthDiagram_eq_rectGrowth, ← growthDiagram_eq_rectGrowth,
        ← growthDiagram_eq_rectGrowth]
      exact (hsq.2.2 hb).symm

/-- A grid point `(i, k) : ℕ × ℕ` is a vertex of the Ferrers board `F : Fin n → Fin n → Prop`
when `i ≤ n`, `k ≤ n`, and every unit square `(a, b)` with `a < i` and `b < k` belongs to `F`. -/
@[expose] def IsBoardVertex {n : ℕ} (F : Fin n → Fin n → Prop) (i k : ℕ) : Prop :=
  i ≤ n ∧ k ≤ n ∧ ∀ a : Fin n, a.val < i → ∀ b : Fin n, b.val < k → F a b

/-- Defining formula for `Equiv.Perm.IsBoardVertex`. -/
theorem isBoardVertex_def {n : ℕ} (F : Fin n → Fin n → Prop) (i k : ℕ) :
    IsBoardVertex F i k ↔ i ≤ n ∧ k ≤ n ∧ ∀ a : Fin n, a.val < i → ∀ b : Fin n, b.val < k → F a b :=
  Iff.rfl

@[simp, grind =]
theorem isBoardVertex_iff {n : ℕ} (F : Fin n → Fin n → Prop) (i k : ℕ) :
    IsBoardVertex F i k ↔ i ≤ n ∧ k ≤ n ∧ ∀ a : Fin n, a.val < i → ∀ b : Fin n, b.val < k → F a b :=
  Iff.rfl

/-- A grid point `(i, k)` lies on the northeast boundary of `F` when it is a board vertex that
is not the bottom-left corner of any square in `F`. -/
@[expose] def IsNEBoundaryVertex {n : ℕ} (F : Fin n → Fin n → Prop) (i k : ℕ) : Prop :=
  IsBoardVertex F i k ∧ ¬ ∃ (hi : i < n) (hk : k < n), F ⟨i, hi⟩ ⟨k, hk⟩

/-- Defining formula for `Equiv.Perm.IsNEBoundaryVertex`. -/
theorem isNEBoundaryVertex_def {n : ℕ} (F : Fin n → Fin n → Prop) (i k : ℕ) :
    IsNEBoundaryVertex F i k ↔
      IsBoardVertex F i k ∧ ¬ ∃ (hi : i < n) (hk : k < n), F ⟨i, hi⟩ ⟨k, hk⟩ :=
  Iff.rfl

@[simp, grind =]
theorem isNEBoundaryVertex_iff {n : ℕ} (F : Fin n → Fin n → Prop) (i k : ℕ) :
    IsNEBoundaryVertex F i k ↔
      IsBoardVertex F i k ∧ ¬ ∃ (hi : i < n) (hk : k < n), F ⟨i, hi⟩ ⟨k, hk⟩ :=
  Iff.rfl

private lemma isBoardVertex_succ_succ_of_mem {n : ℕ} {F : Fin n → Fin n → Prop}
    (hF : IsFerrersBoard F) {i k : ℕ} (hi : i < n) (hk : k < n) (hFik : F ⟨i, hi⟩ ⟨k, hk⟩) :
    IsBoardVertex F (i + 1) (k + 1) :=
  ⟨hi, hk, fun a ha b hb ↦ hF (show a ≤ ⟨i, hi⟩ from Nat.lt_succ_iff.mp ha)
    (show b ≤ ⟨k, hk⟩ from Nat.lt_succ_iff.mp hb) hFik⟩

/-- Any board vertex `(i, k)` can be extended diagonally northeast to an `IsNEBoundaryVertex`
`(i', k')` with `growthDiagram ω i k ≤ growthDiagram ω i' k'`. -/
theorem exists_isNEBoundaryVertex_ge {n : ℕ} {F : Fin n → Fin n → Prop} (hF : IsFerrersBoard F)
    (ω : Equiv.Perm (Fin n)) {i k : ℕ} (hik : IsBoardVertex F i k) :
    ∃ i' k', i ≤ i' ∧ k ≤ k' ∧ IsNEBoundaryVertex F i' k' ∧
      growthDiagram ω i k ≤ growthDiagram ω i' k' := by
  classical
  have aux : ∀ d' i k, (n - i) + (n - k) = d' → IsBoardVertex F i k →
      ∃ i' k', i ≤ i' ∧ k ≤ k' ∧ IsNEBoundaryVertex F i' k' ∧
        growthDiagram ω i k ≤ growthDiagram ω i' k' := fun d' ↦ by
    induction d' using Nat.strong_induction_on with
    | ind d' ih =>
      intro i k hd hik
      by_cases hmem : ∃ (hi : i < n) (hk : k < n), F ⟨i, hi⟩ ⟨k, hk⟩
      · obtain ⟨hi, hk, hFik⟩ := hmem
        obtain ⟨i', k', hi', hk', hne, hle⟩ := ih ((n - (i + 1)) + (n - (k + 1)))
          (by omega) (i + 1) (k + 1) rfl (isBoardVertex_succ_succ_of_mem hF hi hk hFik)
        exact ⟨i', k', by omega, by omega, hne,
          ((growthDiagram_mono_left ω i k).trans (growthDiagram_mono_right ω (i + 1) k)).trans hle⟩
      · exact ⟨i, k, le_rfl, le_rfl, ⟨hik, hmem⟩, le_rfl⟩
  exact aux ((n - i) + (n - k)) i k rfl hik

-- Concrete `Fin 3` witness verifying `growthDiagram` on `213` (`Equiv.swap 0 1`) at `(3, 3)`.
example :
    (growthDiagram (Equiv.swap (0 : Fin 3) 1) 3 3).card = 3 ∧
      (growthDiagram (Equiv.swap (0 : Fin 3) 1) 3 3).colLen 0 = 2 := by
  have hcard : (growthDiagram (Equiv.swap (0 : Fin 3) 1) 3 3).card = 3 := by
    rw [card_growthDiagram_eq_finset]
    decide
  refine ⟨hcard, ?_⟩
  rw [colLen_zero_growthDiagram]
  have hw : ((List.ofFn (Equiv.swap (0 : Fin 3) 1)).take 3).filter
      (fun x : Fin 3 ↦ decide ((x : ℕ) < 3)) = [1, 0, 2] := by
    decide
  rw [hw]
  refine le_antisymm (List.lds_le_iff.mpr fun s hs hgt ↦ ?_) ?_
  · by_contra hlt
    have hlen : s.length = 3 := by
      have := hs.length_le
      simp at this
      omega
    have hseq : s = [1, 0, 2] := hs.eq_of_length hlen
    subst hseq
    have hp := List.sortedGT_iff_pairwise.mp hgt
    simp at hp
  · refine List.sublist_length_le_lds (s := [(1 : Fin 3), 0]) (by decide) ?_
    simp [List.sortedGT_iff_pairwise]

end Equiv.Perm

namespace YoungDiagram

-- Concrete witness for Fomin's forward/backward local rules on a nontrivial `2`-box square.
example :
    let bl : YoungDiagram := ⊥
    let br : YoungDiagram := bl.addCell (0, 0)
    IsFominForwardSquare bl br br false ∧
      fominForward bl br br false = br.addCell (1, 0) ∧
      fominBackward br br (br.addCell (1, 0)) = (bl, false) := by
  intro bl br
  have hadd0 : IsAddable bl (0, 0) :=
    isAddable_iff_rowLen.mpr ⟨by simp [bl], fun _ hi' ↦ by omega⟩
  have hsq : IsFominForwardSquare bl br br false := by
    refine ⟨⟨le_addCell _ _, ?_⟩, ⟨le_addCell _ _, ?_⟩, fun h ↦ by cases h⟩ <;>
      simp [br, hadd0.card_addCell]
  have hrow1 : br.rowLen 1 = 0 := by
    simp [br, hadd0.rowLen_addCell, bl]
  have hfwd : fominForward bl br br false = br.addCell (1, 0) := by
    rw [show br = bl.addCell (0, 0) from rfl, fominForward_addCell hadd0, hrow1]
  refine ⟨hsq, hfwd, ?_⟩
  rw [← hfwd]
  exact fominBackward_fominForward hsq

end YoungDiagram
