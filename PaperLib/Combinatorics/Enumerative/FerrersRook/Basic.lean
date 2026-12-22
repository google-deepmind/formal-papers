module

public import PaperLib.Combinatorics.Enumerative.Stirling
public import PaperLib.RingTheory.HabiroRing.QAnalogue

import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.OfFn

/-!
# Finite Boards, File Placements, and Garsia--Remmel $q$-Rook Theory

This module develops the enumerative and $q$-enumerative rook theory of finite boards
`B : Finset (ℕ × ℕ)` in the right-to-left column, top-to-bottom row coordinate convention:
a cell `c = (c.1, c.2)` has column index `c.1 : ℕ` (ordered from right to left) and row index
`c.2 : ℕ` (ordered from top to bottom).

## Main declarations

- **Slices, skyline boards, and right-flushedness**: `PaperLib.RookBoard.colSlice`,
  `PaperLib.RookBoard.rowSlice`, `PaperLib.RookBoard.colCount`, `PaperLib.RookBoard.rowCount`,
  `PaperLib.RookBoard.columnBoard`, `PaperLib.RookBoard.IsRightFlushedOn`,
  `PaperLib.RookBoard.isRightFlushedOn_columnBoard`.
- **File placements and $q$-file numbers**: `PaperLib.RookBoard.IsFilePlacement`,
  `PaperLib.RookBoard.filePlacements`, `PaperLib.RookBoard.filePlacementsOfCard`,
  `PaperLib.RookBoard.fileNumber`, `PaperLib.RookBoard.fileUncancelled`,
  `PaperLib.RookBoard.fileWeight`, `PaperLib.RookBoard.qFileNumber`,
  `PaperLib.RookBoard.qFileNumber_eq_of_colCount_eq`,
  `PaperLib.RookBoard.fileNumber_eq_of_colCount_eq`,
  `PaperLib.RookBoard.fileNumber_columnBoard_concat_succ`,
  `PaperLib.RookBoard.qFileNumber_columnBoard_concat_zero`,
  `PaperLib.RookBoard.qFileNumber_columnBoard_concat_succ`.
- **Rook placements, rook equivalence, and $q$-rook numbers**: `PaperLib.RookBoard.IsRookPlacement`,
  `PaperLib.RookBoard.rookPlacements`, `PaperLib.RookBoard.rookPlacementsOfCard`,
  `PaperLib.RookBoard.rookNumber`, `PaperLib.RookBoard.RookEquiv`,
  `PaperLib.RookBoard.rookEquiv_image_prodMap`, `PaperLib.RookBoard.rookEquiv_image_perm`,
  `PaperLib.RookBoard.sortedRowLengths`,
  `PaperLib.RookBoard.card_filter_rowCount_eq_of_isRightFlushedOn`,
  `PaperLib.RookBoard.sortedRowLengths_eq_of_isRightFlushedOn`,
  `PaperLib.RookBoard.exists_rowPerm_image_eq_of_isRightFlushedOn`,
  `PaperLib.RookBoard.rookEquiv_of_isRightFlushedOn`, `PaperLib.RookBoard.rookUncancelled`,
  `PaperLib.RookBoard.rookWeight`, `PaperLib.RookBoard.qRookNumber`,
  `PaperLib.RookBoard.rookNumber_columnBoard_concat_succ`,
  `PaperLib.RookBoard.qRookNumber_columnBoard_concat_zero`,
  `PaperLib.RookBoard.qRookNumber_columnBoard_concat_succ`.
- **Classical specializations and sharpness**: `PaperLib.RookBoard.staircaseCols`,
  `PaperLib.RookBoard.doubledStaircaseCols`,
  `PaperLib.RookBoard.fileNumber_columnBoard_staircaseCols`,
  `PaperLib.RookBoard.rookNumber_columnBoard_staircaseCols`,
  `PaperLib.RookBoard.rookNumber_columnBoard_doubledStaircaseCols`,
  `PaperLib.RookBoard.rookNumber_nonFerrers_concat_sharpness`.

## References

- A. M. Garsia and J. B. Remmel, *Q-counting rook configurations and a formula of Frobenius*,
  *Journal of Combinatorial Theory, Series A* (1986), DOI `10.1016/0097-3165(86)90083-x`.
- J. R. Goldman, J. T. Joichi, and D. E. White, *Rook Theory. I: Rook Equivalence of Ferrers
  Boards*, *Proceedings of the American Mathematical Society* (1975),
  DOI `10.1090/s0002-9939-1975-0429578-4`.
- R. P. Stanley, *Enumerative Combinatorics*, Cambridge University Press, 1997,
  DOI `10.1017/cbo9780511805967`.
- L. Comtet, *Advanced Combinatorics*, D. Reidel Publishing Company, Dordrecht, 1974,
  DOI `10.1007/978-94-010-2196-8`.
* Ken Joffaniel Gonzales, *Cyclic and Linear Graph Partitions and Normal Ordering*,
  arXiv:2106.08069 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.RookBoard

open Finset

/-! ### 1. Board slices, column-height boards, and right-flushed boards -/

section BoardSlices

/-- The `i`-th column slice of `B`, consisting of all cells with column `c.1 = i`. -/
def colSlice (B : Finset (ℕ × ℕ)) (i : ℕ) : Finset (ℕ × ℕ) := B.filter fun c ↦ c.1 = i
lemma colSlice_def (B : Finset (ℕ × ℕ)) (i : ℕ) :
    colSlice B i = B.filter fun c ↦ c.1 = i := by rfl
@[grind =] lemma mem_colSlice {B : Finset (ℕ × ℕ)} {i : ℕ} {c : ℕ × ℕ} :
    c ∈ colSlice B i ↔ c ∈ B ∧ c.1 = i := Finset.mem_filter
@[simp] lemma colSlice_empty (i : ℕ) : colSlice ∅ i = ∅ := by simp [colSlice_def]

/-- The `j`-th row slice of `B`, consisting of all cells with row `c.2 = j`. -/
def rowSlice (B : Finset (ℕ × ℕ)) (j : ℕ) : Finset (ℕ × ℕ) := B.filter fun c ↦ c.2 = j
lemma rowSlice_def (B : Finset (ℕ × ℕ)) (j : ℕ) :
    rowSlice B j = B.filter fun c ↦ c.2 = j := by rfl
@[grind =] lemma mem_rowSlice {B : Finset (ℕ × ℕ)} {j : ℕ} {c : ℕ × ℕ} :
    c ∈ rowSlice B j ↔ c ∈ B ∧ c.2 = j := Finset.mem_filter
@[simp] lemma rowSlice_empty (j : ℕ) : rowSlice ∅ j = ∅ := by simp [rowSlice_def]

/-- The number of cells in column `i` of `B`. -/
def colCount (B : Finset (ℕ × ℕ)) (i : ℕ) : ℕ := #(colSlice B i)
lemma colCount_def (B : Finset (ℕ × ℕ)) (i : ℕ) : colCount B i = #(colSlice B i) := by rfl
@[simp] lemma colCount_empty (i : ℕ) : colCount ∅ i = 0 := by simp [colCount_def]

/-- The number of cells in row `j` of `B`. -/
def rowCount (B : Finset (ℕ × ℕ)) (j : ℕ) : ℕ := #(rowSlice B j)
lemma rowCount_def (B : Finset (ℕ × ℕ)) (j : ℕ) : rowCount B j = #(rowSlice B j) := by rfl
@[simp] lemma rowCount_empty (j : ℕ) : rowCount ∅ j = 0 := by simp [rowCount_def]

lemma rowCount_pos_iff_mem_image_snd {B : Finset (ℕ × ℕ)} {j : ℕ} :
    0 < rowCount B j ↔ j ∈ B.image Prod.snd := by
  rw [rowCount_def, Finset.card_pos, Finset.Nonempty]; simp only [mem_rowSlice, Finset.mem_image]

lemma card_image_snd_colSlice (B : Finset (ℕ × ℕ)) (i : ℕ) :
    #((colSlice B i).image Prod.snd) = colCount B i := by
  rw [colCount_def]
  exact Finset.card_image_of_injOn fun c₁ hc₁ c₂ hc₂ h ↦
    Prod.ext ((mem_colSlice.mp hc₁).2.trans (mem_colSlice.mp hc₂).2.symm) h

lemma card_image_fst_rowSlice (B : Finset (ℕ × ℕ)) (j : ℕ) :
    #((rowSlice B j).image Prod.fst) = rowCount B j := by
  rw [rowCount_def]
  exact Finset.card_image_of_injOn fun c₁ hc₁ c₂ hc₂ h ↦
    Prod.ext h ((mem_rowSlice.mp hc₁).2.trans (mem_rowSlice.mp hc₂).2.symm)

/-- The column-height skyline board `columnBoard b` with column `i < b.length` containing
`(i, 0), ..., (i, b[i] - 1)`. -/
def columnBoard (b : List ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range b.length).biUnion fun i ↦ (Finset.range (b.getD i 0)).image fun j ↦ (i, j)

lemma columnBoard_def (b : List ℕ) : columnBoard b =
    (Finset.range b.length).biUnion fun i ↦ (Finset.range (b.getD i 0)).image fun j ↦ (i, j) :=
  by rfl
/-- Membership characterization of `PaperLib.RookBoard.columnBoard`. -/
@[grind =] lemma mem_columnBoard {b : List ℕ} {c : ℕ × ℕ} :
    c ∈ columnBoard b ↔ ∃ hi : c.1 < b.length, c.2 < b[c.1] := by
  rw [columnBoard_def, Finset.mem_biUnion]; constructor
  · rintro ⟨i, hi, hc⟩
    rw [Finset.mem_range] at hi; rw [Finset.mem_image] at hc; obtain ⟨j, hj, rfl⟩ := hc
    exact ⟨hi, by simpa [List.getD_eq_getElem?_getD, hi] using Finset.mem_range.mp hj⟩
  · rintro ⟨hi, hj⟩
    refine ⟨c.1, Finset.mem_range.mpr hi, Finset.mem_image.mpr ⟨c.2, Finset.mem_range.mpr ?_, ?_⟩⟩
    · simpa [List.getD_eq_getElem?_getD, hi] using hj
    · exact Prod.ext rfl rfl
lemma mem_columnBoard_iff_getD {b : List ℕ} {c : ℕ × ℕ} :
    c ∈ columnBoard b ↔ c.1 < b.length ∧ c.2 < b.getD c.1 0 := by
  rw [mem_columnBoard]
  exact ⟨fun ⟨hi, hj⟩ ↦ ⟨hi, by simpa [List.getD_eq_getElem?_getD, hi] using hj⟩,
    fun ⟨hi, hj⟩ ↦ ⟨hi, by simpa [List.getD_eq_getElem?_getD, hi] using hj⟩⟩
/-- The empty column list gives the empty board. -/
@[simp] lemma columnBoard_nil : columnBoard [] = ∅ := by ext c; simp [mem_columnBoard]
/-- Column `i` of `columnBoard b` has height `b.getD i 0`. -/
@[simp] lemma colCount_columnBoard (b : List ℕ) (i : ℕ) :
    colCount (columnBoard b) i = b.getD i 0 := by
  by_cases hi : i < b.length
  · have hslice :
        colSlice (columnBoard b) i = (Finset.range (b.getD i 0)).image fun j ↦ (i, j) := by
      ext ⟨i', j'⟩; simp only [mem_colSlice, mem_columnBoard_iff_getD, Finset.mem_image,
        Finset.mem_range, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨_, hj⟩, rfl⟩; exact ⟨j', hj, rfl, rfl⟩
      · rintro ⟨j, hj, rfl, rfl⟩; exact ⟨⟨hi, hj⟩, rfl⟩
    rw [colCount_def, hslice, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2),
      Finset.card_range]
  · have hslice : colSlice (columnBoard b) i = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun c hc ↦
      hi ((mem_colSlice.mp hc).2 ▸ (mem_columnBoard.mp (mem_colSlice.mp hc).1).1)
    rw [colCount_def, hslice, Finset.card_empty]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hi)]
/-- Restricting `columnBoard b` to columns `< m` yields `columnBoard (b.take m)`. -/
lemma filter_fst_lt_columnBoard (b : List ℕ) (m : ℕ) :
    (columnBoard b).filter (fun c ↦ c.1 < m) = columnBoard (b.take m) := by
  ext ⟨i, j⟩; simp only [Finset.mem_filter, mem_columnBoard, List.length_take, lt_min_iff]
  exact ⟨fun ⟨⟨hi, hj⟩, him⟩ ↦ ⟨⟨him, hi⟩, by simpa [List.getElem_take] using hj⟩,
    fun ⟨⟨him, hi⟩, hj⟩ ↦ ⟨⟨hi, by simpa [List.getElem_take] using hj⟩, him⟩⟩
lemma columnBoard_concat (b : List ℕ) (h : ℕ) :
    columnBoard (b ++ [h]) = columnBoard b ∪ (Finset.range h).image fun j ↦ (b.length, j) := by
  ext ⟨i, j⟩; simp only [mem_columnBoard, List.length_append, List.length_singleton,
    Finset.mem_union, Finset.mem_image, Finset.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨hi, hj⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
    · exact Or.inl ⟨hlt, by simpa [List.getElem_append_left hlt] using hj⟩
    · exact Or.inr ⟨j, by simpa using hj, rfl, rfl⟩
  · rintro (⟨hlt, hj⟩ | ⟨j', hj', rfl, rfl⟩)
    · exact ⟨Nat.lt_succ_of_lt hlt, by simpa [List.getElem_append_left hlt] using hj⟩
    · exact ⟨Nat.lt_succ_self _, by simpa using hj'⟩
private lemma disjoint_columnBoard_newCol (b : List ℕ) (h : ℕ) :
    Disjoint (columnBoard b) ((Finset.range h).image fun j ↦ (b.length, j)) := by
  rw [Finset.disjoint_left]; intro c hc hnew; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hnew
  exact (Nat.lt_irrefl b.length) (mem_columnBoard.mp hc).1
@[simp] lemma card_columnBoard_concat (b : List ℕ) (h : ℕ) :
    #(columnBoard (b ++ [h])) = #(columnBoard b) + h := by
  rw [columnBoard_concat, Finset.card_union_of_disjoint (disjoint_columnBoard_newCol b h),
    Finset.card_image_of_injective _ (fun _ _ heq ↦ (Prod.mk.inj heq).2), Finset.card_range]
lemma card_columnBoard (b : List ℕ) : #(columnBoard b) = b.sum := by
  induction b using List.reverseRecOn with
  | nil => simp
  | append_singleton b h ih => simp [ih]

/-- A board `B` is **right-flushed on `n` columns** (`0, ..., n - 1` ordered from right to left)
if every cell has column `< n` and rows are upward-closed in the column index `< n` (flushed
toward the leftmost column `n - 1`). -/
def IsRightFlushedOn (n : ℕ) (B : Finset (ℕ × ℕ)) : Prop :=
  (∀ c ∈ B, c.1 < n) ∧ ∀ ⦃i₁ i₂ j : ℕ⦄, (i₁, j) ∈ B → i₁ ≤ i₂ → i₂ < n → (i₂, j) ∈ B
lemma isRightFlushedOn_def (n : ℕ) (B : Finset (ℕ × ℕ)) : IsRightFlushedOn n B ↔
    (∀ c ∈ B, c.1 < n) ∧ ∀ ⦃i₁ i₂ j : ℕ⦄, (i₁, j) ∈ B → i₁ ≤ i₂ → i₂ < n → (i₂, j) ∈ B :=
  Iff.rfl
@[grind =] lemma isRightFlushedOn_iff {n : ℕ} {B : Finset (ℕ × ℕ)} :
    IsRightFlushedOn n B ↔
      (∀ c ∈ B, c.1 < n) ∧ ∀ ⦃i₁ i₂ j : ℕ⦄, (i₁, j) ∈ B → i₁ ≤ i₂ → i₂ < n → (i₂, j) ∈ B :=
  Iff.rfl
lemma isRightFlushedOn_iff_bounded (n : ℕ) (B : Finset (ℕ × ℕ)) :
    IsRightFlushedOn n B ↔
      (∀ c ∈ B, c.1 < n) ∧ ∀ c ∈ B, ∀ i₂ ∈ Finset.Ico c.1 n, (i₂, c.2) ∈ B :=
  ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun _ hc _ hi₂ ↦ h2 hc (Finset.mem_Ico.mp hi₂).1 (Finset.mem_Ico.mp hi₂).2⟩,
    fun ⟨h1, h2⟩ ↦
      ⟨h1, fun i₁ i₂ j hij hle hi₂ ↦ h2 (i₁, j) hij i₂ (Finset.mem_Ico.mpr ⟨hle, hi₂⟩)⟩⟩
/-- Decidability of `PaperLib.RookBoard.IsRightFlushedOn`. -/
instance instDecidableIsRightFlushedOn (n : ℕ) (B : Finset (ℕ × ℕ)) :
    Decidable (IsRightFlushedOn n B) := decidable_of_iff' _ (isRightFlushedOn_iff_bounded n B)
@[simp] lemma isRightFlushedOn_empty (n : ℕ) : IsRightFlushedOn n ∅ := by
  simp [isRightFlushedOn_iff]

/-- Any column board with weakly increasing column heights `b.Pairwise (· ≤ ·)` is right-flushed
on `b.length` columns. -/
theorem isRightFlushedOn_columnBoard {b : List ℕ} (hb : b.Pairwise (· ≤ ·)) :
    IsRightFlushedOn b.length (columnBoard b) := by
  refine ⟨fun c hc ↦ (mem_columnBoard.mp hc).1, fun i₁ i₂ j hmem hle hi₂ ↦ ?_⟩
  obtain ⟨hi₁, hj⟩ := mem_columnBoard.mp hmem
  refine mem_columnBoard.mpr ⟨hi₂, ?_⟩
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact hj
  · exact lt_of_lt_of_le hj ((List.pairwise_iff_getElem.mp hb) i₁ i₂ hi₁ hi₂ hlt)

private lemma IsRightFlushedOn.rowCount_le {n : ℕ} {B : Finset (ℕ × ℕ)}
    (hB : IsRightFlushedOn n B) (j : ℕ) : rowCount B j ≤ n := by
  rw [← card_image_fst_rowSlice B j]
  calc #((rowSlice B j).image Prod.fst) ≤ #(Finset.range n) := Finset.card_le_card fun a ha ↦ by
        obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp ha
        exact Finset.mem_range.mpr (hB.1 c (mem_rowSlice.mp hc).1)
    _ = n := Finset.card_range n

/-- On a right-flushed board `B` on `n` columns, `(i, j) ∈ B` iff `n - rowCount B j ≤ i` (for
`i < n`). -/
lemma IsRightFlushedOn.mem_iff_sub_rowCount_le {n : ℕ} {B : Finset (ℕ × ℕ)}
    (hB : IsRightFlushedOn n B) {i j : ℕ} (hi : i < n) :
    (i, j) ∈ B ↔ n - rowCount B j ≤ i := by
  let cols : Finset ℕ := (rowSlice B j).image Prod.fst
  have hcard : cols.card = rowCount B j := card_image_fst_rowSlice B j
  have hsub : cols ⊆ Finset.range n := fun a ha ↦ by
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp ha
    exact Finset.mem_range.mpr (hB.1 c (mem_rowSlice.mp hc).1)
  have himem : i ∈ cols ↔ (i, j) ∈ B := by
    simp only [cols, Finset.mem_image, mem_rowSlice, Prod.exists]
    exact ⟨fun ⟨_, _, ⟨hab, hbj⟩, ha⟩ ↦ ha ▸ hbj ▸ hab, fun hij ↦ ⟨i, j, ⟨hij, rfl⟩, rfl⟩⟩
  rw [← himem]
  by_cases hne : cols.Nonempty
  · have hmin_mem : cols.min' hne ∈ cols := cols.min'_mem hne
    have hIco : cols = Finset.Ico (cols.min' hne) n := by
      ext a; rw [Finset.mem_Ico]
      refine ⟨fun ha ↦ ⟨cols.min'_le a ha, Finset.mem_range.mp (hsub ha)⟩, fun ⟨hle, han⟩ ↦ ?_⟩
      obtain ⟨c, hc, hcfst⟩ := Finset.mem_image.mp hmin_mem
      obtain ⟨hcB, hcj⟩ := mem_rowSlice.mp hc
      exact Finset.mem_image.mpr ⟨(a, j), mem_rowSlice.mpr
        ⟨hB.2 ((Prod.ext hcfst.symm hcj.symm : (cols.min' hne, j) = c) ▸ hcB) hle han, rfl⟩, rfl⟩
    have hcard_ico : cols.card = (Finset.Ico (cols.min' hne) n).card := congrArg Finset.card hIco
    have hmin_lt : cols.min' hne < n := Finset.mem_range.mp (hsub hmin_mem)
    rw [hcard, Nat.card_Ico] at hcard_ico
    have hmin_eq : cols.min' hne = n - rowCount B j := by omega
    rw [hIco, hmin_eq, Finset.mem_Ico]; exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hi⟩⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hzero : rowCount B j = 0 := by rw [← hcard, hne, Finset.card_empty]
    rw [hne, hzero, Nat.sub_zero]
    exact ⟨fun h ↦ False.elim (Finset.notMem_empty i h), fun h ↦ False.elim (by omega)⟩

/-- On a right-flushed board `B` on `n` columns, `(i, j) ∈ B` iff `n - i ≤ rowCount B j` (for
`i < n`). -/
lemma IsRightFlushedOn.mem_iff_le_rowCount {n : ℕ} {B : Finset (ℕ × ℕ)}
    (hB : IsRightFlushedOn n B) {i j : ℕ} (hi : i < n) : (i, j) ∈ B ↔ n - i ≤ rowCount B j := by
  rw [hB.mem_iff_sub_rowCount_le hi]; have hle := hB.rowCount_le j; omega

end BoardSlices

/-! ### 2. File placements and $q$-file numbers -/

section FilePlacements

/-- A subset `φ ⊆ B` is a **file placement** on `B` if at most one rook lies in each column. -/
def IsFilePlacement (B φ : Finset (ℕ × ℕ)) : Prop :=
  φ ⊆ B ∧ ∀ c₁ ∈ φ, ∀ c₂ ∈ φ, c₁.1 = c₂.1 → c₁ = c₂
/-- Decidability of `PaperLib.RookBoard.IsFilePlacement`. -/
instance instDecidableIsFilePlacement (B φ : Finset (ℕ × ℕ)) : Decidable (IsFilePlacement B φ) :=
  inferInstanceAs (Decidable (φ ⊆ B ∧ ∀ c₁ ∈ φ, ∀ c₂ ∈ φ, c₁.1 = c₂.1 → c₁ = c₂))
lemma isFilePlacement_def (B φ : Finset (ℕ × ℕ)) :
    IsFilePlacement B φ ↔ φ ⊆ B ∧ ∀ c₁ ∈ φ, ∀ c₂ ∈ φ, c₁.1 = c₂.1 → c₁ = c₂ := Iff.rfl
@[grind =] lemma isFilePlacement_iff {B φ : Finset (ℕ × ℕ)} :
    IsFilePlacement B φ ↔ φ ⊆ B ∧ ∀ c₁ ∈ φ, ∀ c₂ ∈ φ, c₁.1 = c₂.1 → c₁ = c₂ := Iff.rfl
@[simp] lemma isFilePlacement_empty (B : Finset (ℕ × ℕ)) : IsFilePlacement B ∅ := by
  simp [isFilePlacement_iff]
lemma IsFilePlacement.subset {B φ τ : Finset (ℕ × ℕ)} (h : IsFilePlacement B φ) (hsub : τ ⊆ φ) :
    IsFilePlacement B τ :=
  ⟨hsub.trans h.1, fun c₁ hc₁ c₂ hc₂ hcol ↦ h.2 c₁ (hsub hc₁) c₂ (hsub hc₂) hcol⟩
lemma IsFilePlacement.mono_board {B₁ B₂ φ : Finset (ℕ × ℕ)} (h : IsFilePlacement B₁ φ)
    (hsub : B₁ ⊆ B₂) : IsFilePlacement B₂ φ := ⟨h.1.trans hsub, h.2⟩

/-- The finite set of all file placements on `B`. -/
def filePlacements (B : Finset (ℕ × ℕ)) : Finset (Finset (ℕ × ℕ)) :=
  B.powerset.filter (IsFilePlacement B)
lemma filePlacements_def (B : Finset (ℕ × ℕ)) :
    filePlacements B = B.powerset.filter (IsFilePlacement B) := by rfl
@[simp, grind =] lemma mem_filePlacements {B φ : Finset (ℕ × ℕ)} :
    φ ∈ filePlacements B ↔ IsFilePlacement B φ := by
  rw [filePlacements_def, Finset.mem_filter, Finset.mem_powerset]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.1, h⟩⟩

/-- The finite set of all `k`-rook file placements on `B`. -/
def filePlacementsOfCard (B : Finset (ℕ × ℕ)) (k : ℕ) : Finset (Finset (ℕ × ℕ)) :=
  (filePlacements B).filter fun φ ↦ #φ = k
lemma filePlacementsOfCard_def (B : Finset (ℕ × ℕ)) (k : ℕ) :
    filePlacementsOfCard B k = (filePlacements B).filter fun φ ↦ #φ = k := by rfl
@[grind =] lemma mem_filePlacementsOfCard {B φ : Finset (ℕ × ℕ)} {k : ℕ} :
    φ ∈ filePlacementsOfCard B k ↔ IsFilePlacement B φ ∧ #φ = k := by
  rw [filePlacementsOfCard_def, Finset.mem_filter, mem_filePlacements]
@[simp] lemma filePlacementsOfCard_zero (B : Finset (ℕ × ℕ)) :
    filePlacementsOfCard B 0 = {∅} := by
  ext φ; simp only [mem_filePlacementsOfCard, Finset.card_eq_zero, Finset.mem_singleton]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ isFilePlacement_empty B, h⟩⟩
@[simp] lemma filePlacementsOfCard_empty_succ (k : ℕ) : filePlacementsOfCard ∅ (k + 1) = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]; intro φ hφ
  rcases mem_filePlacementsOfCard.mp hφ with ⟨⟨hsub, _⟩, hcard⟩
  rw [Finset.subset_empty] at hsub; simp [hsub] at hcard

/-- The `k`-th **file number** $f_k(B)$: the number of `k`-rook file placements on `B`. -/
def fileNumber (B : Finset (ℕ × ℕ)) (k : ℕ) : ℕ := #(filePlacementsOfCard B k)
lemma fileNumber_def (B : Finset (ℕ × ℕ)) (k : ℕ) :
    fileNumber B k = #(filePlacementsOfCard B k) := by rfl
/-- Every board has a unique `0`-rook file placement, namely `∅`, so $f_0(B) = 1$. -/
@[simp] lemma fileNumber_zero (B : Finset (ℕ × ℕ)) : fileNumber B 0 = 1 := by
  rw [fileNumber_def, filePlacementsOfCard_zero, Finset.card_singleton]
@[simp] lemma fileNumber_empty_succ (k : ℕ) : fileNumber ∅ (k + 1) = 0 := by
  rw [fileNumber_def, filePlacementsOfCard_empty_succ, Finset.card_empty]

/-- The subset of cells in `B` that are **file-uncancelled** by `φ`: a rook at `(i, r)` cancels
itself and all cells above it (`c.2 ≤ r`) in column `i`, leaving cells with `r.2 < c.2`. -/
def fileUncancelled (B φ : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) :=
  B.filter fun c ↦ ∀ r ∈ φ, r.1 = c.1 → r.2 < c.2
lemma fileUncancelled_def (B φ : Finset (ℕ × ℕ)) :
    fileUncancelled B φ = B.filter fun c ↦ ∀ r ∈ φ, r.1 = c.1 → r.2 < c.2 := by rfl
@[grind =] lemma mem_fileUncancelled {B φ : Finset (ℕ × ℕ)} {c : ℕ × ℕ} :
    c ∈ fileUncancelled B φ ↔ c ∈ B ∧ ∀ r ∈ φ, r.1 = c.1 → r.2 < c.2 := Finset.mem_filter
@[simp] lemma fileUncancelled_empty (B : Finset (ℕ × ℕ)) : fileUncancelled B ∅ = B := by
  ext c; simp [mem_fileUncancelled]

/-- The **file weight** of `φ` on `B`: the number of file-uncancelled cells of `B`. -/
def fileWeight (B φ : Finset (ℕ × ℕ)) : ℕ := #(fileUncancelled B φ)
lemma fileWeight_def (B φ : Finset (ℕ × ℕ)) : fileWeight B φ = #(fileUncancelled B φ) := by rfl
@[simp] lemma fileWeight_empty (B : Finset (ℕ × ℕ)) : fileWeight B ∅ = #B := by
  simp [fileWeight_def]

/-- The $k$-th **$q$-file number** $f_{k; q}(B) = \sum_{\varphi} q^{\mathrm{wt}(\varphi)}$ over any
semiring `R`. -/
def qFileNumber {R : Type*} [Semiring R] (q : R) (B : Finset (ℕ × ℕ)) (k : ℕ) : R :=
  ∑ φ ∈ filePlacementsOfCard B k, q ^ fileWeight B φ
lemma qFileNumber_def {R : Type*} [Semiring R] (q : R) (B : Finset (ℕ × ℕ)) (k : ℕ) :
    qFileNumber q B k = ∑ φ ∈ filePlacementsOfCard B k, q ^ fileWeight B φ := by rfl
/-- Specializing $q = 1$ in `PaperLib.RookBoard.qFileNumber` recovers
`PaperLib.RookBoard.fileNumber`. -/
@[simp] lemma qFileNumber_one {R : Type*} [Semiring R] (B : Finset (ℕ × ℕ)) (k : ℕ) :
    qFileNumber (1 : R) B k = (fileNumber B k : R) := by simp [qFileNumber_def, fileNumber_def]
@[simp] lemma qFileNumber_zero {R : Type*} [Semiring R] (q : R) (B : Finset (ℕ × ℕ)) :
    qFileNumber q B 0 = q ^ #B := by
  rw [qFileNumber_def, filePlacementsOfCard_zero, Finset.sum_singleton, fileWeight_empty]
@[simp] lemma qFileNumber_empty_succ {R : Type*} [Semiring R] (q : R) (k : ℕ) :
    qFileNumber q ∅ (k + 1) = 0 := by
  rw [qFileNumber_def, filePlacementsOfCard_empty_succ, Finset.sum_empty]
lemma map_qFileNumber {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) (q : R)
    (B : Finset (ℕ × ℕ)) (k : ℕ) : f (qFileNumber q B k) = qFileNumber (f q) B k := by
  simp [qFileNumber_def, map_sum, map_pow]

private lemma sum_pow_card_filter_lt {R : Type*} [Semiring R] (q : R) (S : Finset ℕ) :
    ∑ j ∈ S, q ^ #(S.filter fun j' ↦ j < j') = QAnalogue.qInt q #S := by
  induction hn : #S generalizing S with
  | zero => rw [Finset.card_eq_zero.mp hn, Finset.sum_empty, QAnalogue.qInt_zero]
  | succ n ih =>
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    let m : ℕ := S.max' hne; let S' : Finset ℕ := S.erase m
    have hm : m ∈ S := S.max'_mem hne
    have hS'_card : #S' = n := by dsimp [S']; have := Finset.card_erase_add_one hm; omega
    have hsplit := (Finset.add_sum_erase S (fun j ↦ q ^ #(S.filter fun j' ↦ j < j')) hm).symm
    have hm_zero : S.filter (fun j' ↦ m < j') = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun j' hj' ↦ not_lt.mpr (S.le_max' j' hj')
    have hterm : ∀ j ∈ S', #(S.filter fun j' ↦ j < j') = #(S'.filter fun j' ↦ j < j') + 1 :=
      fun j hj ↦ by
        have hj_lt : j < m := lt_of_le_of_ne (S.le_max' j (Finset.mem_erase.mp hj).2)
          (Finset.mem_erase.mp hj).1
        have hins : S.filter (fun j' ↦ j < j') = insert m (S'.filter fun j' ↦ j < j') := by
          ext j'; simp only [Finset.mem_filter, Finset.mem_insert, S', Finset.mem_erase]
          constructor
          · rintro ⟨h1, h2⟩
            by_cases h : j' = m <;> [exact Or.inl h; exact Or.inr ⟨⟨h, h1⟩, h2⟩]
          · rintro (rfl | ⟨⟨_, h1⟩, h2⟩) <;> [exact ⟨hm, hj_lt⟩; exact ⟨h1, h2⟩]
        rw [hins, Finset.card_insert_of_notMem (by simp [S'])]
    rw [hsplit, hm_zero, Finset.card_empty, pow_zero]
    have hsum_eq : ∑ j ∈ S', q ^ #(S.filter fun j' ↦ j < j') =
        q * ∑ j ∈ S', q ^ #(S'.filter fun j' ↦ j < j') := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j hj ↦ by rw [hterm j hj, pow_succ']
    rw [hsum_eq, ih S' hS'_card, QAnalogue.qInt_succ']

/-- **Column-size invariance of $q$-file numbers**: if two finite boards `B₁` and `B₂` have the
same column heights `colCount B₁ i = colCount B₂ i` for all `i`, then `qFileNumber q B₁ k =
qFileNumber q B₂ k` for every `q` and `k`. -/
theorem qFileNumber_eq_of_colCount_eq {R : Type*} [Semiring R] (q : R)
    {B₁ B₂ : Finset (ℕ × ℕ)} (hcol : ∀ i : ℕ, colCount B₁ i = colCount B₂ i) (k : ℕ) :
    qFileNumber q B₁ k = qFileNumber q B₂ k := by
  classical
  let s₁ : ℕ → Finset ℕ := fun i ↦ (colSlice B₁ i).image Prod.snd
  let s₂ : ℕ → Finset ℕ := fun i ↦ (colSlice B₂ i).image Prod.snd
  have hs_card : ∀ i, (s₁ i).card = (s₂ i).card := fun i ↦ by
    simp only [s₁, s₂, card_image_snd_colSlice, hcol i]
  let eCol : ∀ i, s₁ i ≃o s₂ i := fun i ↦ ((s₁ i).orderIsoOfFin rfl).symm.trans
    ((Fin.castOrderIso (hs_card i)).trans ((s₂ i).orderIsoOfFin rfl))
  have hm₁ : ∀ {c : ℕ × ℕ}, c ∈ B₁ → c.2 ∈ s₁ c.1 := fun {c} hc ↦
    Finset.mem_image.mpr ⟨c, mem_colSlice.mpr ⟨hc, rfl⟩, rfl⟩
  have hm₂ : ∀ {d : ℕ × ℕ}, d ∈ B₂ → d.2 ∈ s₂ d.1 := fun {d} hd ↦
    Finset.mem_image.mpr ⟨d, mem_colSlice.mpr ⟨hd, rfl⟩, rfl⟩
  let mapCell : ℕ × ℕ → ℕ × ℕ := fun c ↦
    if hc : c ∈ B₁ then (c.1, (eCol c.1 ⟨c.2, hm₁ hc⟩).val) else c
  let invCell : ℕ × ℕ → ℕ × ℕ := fun d ↦
    if hd : d ∈ B₂ then (d.1, ((eCol d.1).symm ⟨d.2, hm₂ hd⟩).val) else d
  have hmap_mem : ∀ {c}, c ∈ B₁ → mapCell c ∈ B₂ := fun {c} hc ↦ by
    simp only [mapCell, hc, ↓reduceDIte]
    obtain ⟨d, hd, hdeq⟩ := Finset.mem_image.mp (eCol c.1 ⟨c.2, hm₁ hc⟩).property
    rw [← hdeq, ← (mem_colSlice.mp hd).2]; exact (mem_colSlice.mp hd).1
  have hinv_mem : ∀ {d}, d ∈ B₂ → invCell d ∈ B₁ := fun {d} hd ↦ by
    simp only [invCell, hd, ↓reduceDIte]
    obtain ⟨c, hc, hceq⟩ := Finset.mem_image.mp ((eCol d.1).symm ⟨d.2, hm₂ hd⟩).property
    rw [← hceq, ← (mem_colSlice.mp hc).2]; exact (mem_colSlice.mp hc).1
  have hmap_fst : ∀ c, (mapCell c).1 = c.1 := fun c ↦ by dsimp [mapCell]; split_ifs <;> rfl
  have hinv_fst : ∀ d, (invCell d).1 = d.1 := fun d ↦ by dsimp [invCell]; split_ifs <;> rfl
  have hinv_map : ∀ {c}, c ∈ B₁ → invCell (mapCell c) = c := by
    rintro ⟨i, j⟩ hc; simp [mapCell, invCell, hc, by simpa [mapCell, hc] using hmap_mem hc]
  have hmap_inv : ∀ {d}, d ∈ B₂ → mapCell (invCell d) = d := by
    rintro ⟨i, j⟩ hd; simp [mapCell, invCell, hd, by simpa [invCell, hd] using hinv_mem hd]
  have hmono : ∀ {c₁ c₂}, c₁ ∈ B₁ → c₂ ∈ B₁ → c₁.1 = c₂.1 →
      ((mapCell c₁).2 < (mapCell c₂).2 ↔ c₁.2 < c₂.2) := by
    rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ hc₁ hc₂ hfst; dsimp at hfst; subst hfst
    simp [mapCell, hc₁, hc₂, (eCol i₁).lt_iff_lt]
  have hmap_inj : Set.InjOn mapCell B₁ := fun c₁ hc₁ c₂ hc₂ h ↦ by
    have := congrArg invCell h; rwa [hinv_map hc₁, hinv_map hc₂] at this
  have hinv_inj : Set.InjOn invCell B₂ := fun d₁ hd₁ d₂ hd₂ h ↦ by
    have := congrArg mapCell h; rwa [hmap_inv hd₁, hmap_inv hd₂] at this
  rw [qFileNumber_def, qFileNumber_def]
  refine Finset.sum_nbij' (fun φ ↦ φ.image mapCell) (fun ψ ↦ ψ.image invCell) ?_ ?_ ?_ ?_ ?_
  · intro φ hφ; rcases mem_filePlacementsOfCard.mp hφ with ⟨⟨hsub, hcolφ⟩, hcard⟩
    refine mem_filePlacementsOfCard.mpr ⟨⟨fun d hd ↦ ?_, fun d₁ hd₁ d₂ hd₂ hf ↦ ?_⟩,
      by rw [Finset.card_image_of_injOn (hmap_inj.mono hsub), hcard]⟩
    · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hd; exact hmap_mem (hsub hc)
    · obtain ⟨c₁, hc₁, rfl⟩ := Finset.mem_image.mp hd₁
      obtain ⟨c₂, hc₂, rfl⟩ := Finset.mem_image.mp hd₂
      rw [hmap_fst, hmap_fst] at hf; rw [hcolφ c₁ hc₁ c₂ hc₂ hf]
  · intro ψ hψ; rcases mem_filePlacementsOfCard.mp hψ with ⟨⟨hsub, hcolψ⟩, hcard⟩
    refine mem_filePlacementsOfCard.mpr ⟨⟨fun c hc ↦ ?_, fun c₁ hc₁ c₂ hc₂ hf ↦ ?_⟩,
      by rw [Finset.card_image_of_injOn (hinv_inj.mono hsub), hcard]⟩
    · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hc; exact hinv_mem (hsub hd)
    · obtain ⟨d₁, hd₁, rfl⟩ := Finset.mem_image.mp hc₁
      obtain ⟨d₂, hd₂, rfl⟩ := Finset.mem_image.mp hc₂
      rw [hinv_fst, hinv_fst] at hf; rw [hcolψ d₁ hd₁ d₂ hd₂ hf]
  · intro φ hφ; have hsub := (mem_filePlacementsOfCard.mp hφ).1.1
    ext c; simp only [Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, hy⟩; rw [← hy, hinv_map (hsub hx)]; exact hx
    · intro hc; exact ⟨mapCell c, ⟨c, hc, rfl⟩, hinv_map (hsub hc)⟩
  · intro ψ hψ; have hsub := (mem_filePlacementsOfCard.mp hψ).1.1
    ext d; simp only [Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, hy⟩; rw [← hy, hmap_inv (hsub hx)]; exact hx
    · intro hd; exact ⟨invCell d, ⟨d, hd, rfl⟩, hmap_inv (hsub hd)⟩
  · intro φ hφ; have hsub := (mem_filePlacementsOfCard.mp hφ).1.1
    have hunc : fileUncancelled B₂ (φ.image mapCell) = (fileUncancelled B₁ φ).image mapCell := by
      ext d; simp only [mem_fileUncancelled]
      constructor
      · rintro ⟨hdB₂, hcond⟩
        refine Finset.mem_image.mpr ⟨invCell d, mem_fileUncancelled.mpr
          ⟨hinv_mem hdB₂, fun r hr hfst ↦ ?_⟩, hmap_inv hdB₂⟩
        have hlt := hcond (mapCell r) (Finset.mem_image.mpr ⟨r, hr, rfl⟩)
          (by rw [hmap_fst, hfst, hinv_fst])
        rw [← hmap_inv hdB₂] at hlt
        exact (hmono (hsub hr) (hinv_mem hdB₂) (by rw [hfst, hinv_fst])).mp hlt
      · intro hd; obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hd
        obtain ⟨hcB₁, hcond⟩ := mem_fileUncancelled.mp hc
        refine ⟨hmap_mem hcB₁, fun s hs hfst ↦ ?_⟩
        obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hs; rw [hmap_fst, hmap_fst] at hfst
        exact (hmono (hsub hr) hcB₁ hfst).mpr (hcond r hr hfst)
    rw [fileWeight_def, fileWeight_def, hunc]
    exact congrArg (q ^ ·)
      (Finset.card_image_of_injOn (hmap_inj.mono (Finset.filter_subset _ _))).symm

/-- **Column-size invariance of file numbers**: if `colCount B₁ i = colCount B₂ i` for all `i`,
then `fileNumber B₁ k = fileNumber B₂ k` for all `k`. -/
theorem fileNumber_eq_of_colCount_eq {B₁ B₂ : Finset (ℕ × ℕ)}
    (hcol : ∀ i : ℕ, colCount B₁ i = colCount B₂ i) (k : ℕ) :
    fileNumber B₁ k = fileNumber B₂ k := by
  simpa [qFileNumber_one] using qFileNumber_eq_of_colCount_eq (1 : ℕ) hcol k

/-- Base case $f_0(\varnothing) = 1$ on the empty column list. -/
lemma fileNumber_columnBoard_nil_zero : fileNumber (columnBoard []) 0 = 1 := by simp
/-- Base case $f_{k+1}(\varnothing) = 0$ on the empty column list. -/
lemma fileNumber_columnBoard_nil_succ (k : ℕ) :
    fileNumber (columnBoard []) (k + 1) = 0 := by simp
/-- Base case $f_{0; q}(\varnothing) = 1$ on the empty column list. -/
lemma qFileNumber_columnBoard_nil_zero {R : Type*} [Semiring R] (q : R) :
    qFileNumber q (columnBoard []) 0 = 1 := by simp
/-- Base case $f_{k+1; q}(\varnothing) = 0$ on the empty column list. -/
lemma qFileNumber_columnBoard_nil_succ {R : Type*} [Semiring R] (q : R) (k : ℕ) :
    qFileNumber q (columnBoard []) (k + 1) = 0 := by simp

/-- Zero-rook column-extension recurrence for $q$-file numbers:
$f_{0; q}(b \mathbin{++} [h]) = q^h f_{0; q}(b)$. -/
lemma qFileNumber_columnBoard_concat_zero {R : Type*} [Semiring R] (q : R) (b : List ℕ)
    (h : ℕ) :
    qFileNumber q (columnBoard (b ++ [h])) 0 = q ^ h * qFileNumber q (columnBoard b) 0 := by
  rw [qFileNumber_zero, qFileNumber_zero, card_columnBoard_concat, add_comm, pow_add]

private lemma mem_columnBoard_concat_last (b : List ℕ) (h j : ℕ) :
    (b.length, j) ∈ columnBoard (b ++ [h]) ↔ j < h := by
  rw [columnBoard_concat]
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro (hc | ⟨j', hj', heq⟩)
    · exact False.elim ((Nat.lt_irrefl _) (mem_columnBoard.mp hc).1)
    · exact (Prod.mk.inj heq).2 ▸ hj'
  · intro hj; exact Or.inr ⟨j, hj, rfl⟩

private lemma subset_columnBoard_concat_iff_lt {b : List ℕ} {h : ℕ} {ψ : Finset (ℕ × ℕ)} :
    (ψ ⊆ columnBoard (b ++ [h]) ∧ ∀ c ∈ ψ, c.1 < b.length) ↔ ψ ⊆ columnBoard b := by
  refine ⟨fun ⟨hsub, hall⟩ c hc ↦ ?_,
    fun hsub ↦ ⟨hsub.trans (by rw [columnBoard_concat]; exact Finset.subset_union_left),
      fun c hc ↦ (mem_columnBoard.mp (hsub hc)).1⟩⟩
  have hmem := hsub hc
  rw [columnBoard_concat, Finset.mem_union, Finset.mem_image] at hmem
  exact hmem.elim id fun ⟨_, _, heq⟩ ↦ by
    have hlt := hall c hc; rw [← heq] at hlt; exact False.elim ((Nat.lt_irrefl b.length) hlt)

private lemma concat_hit_erase_subset {b : List ℕ} {h : ℕ} {ψ : Finset (ℕ × ℕ)} {j : ℕ}
    (hsub : ψ ⊆ columnBoard (b ++ [h])) (hcol : ∀ r ∈ ψ, r ≠ (b.length, j) → r.1 ≠ b.length) :
    ψ.erase (b.length, j) ⊆ columnBoard b := by
  refine subset_columnBoard_concat_iff_lt.mp ⟨(Finset.erase_subset _ _).trans hsub, fun r hr ↦ ?_⟩
  have hlt : r.1 < b.length + 1 := by
    simpa using (mem_columnBoard.mp (hsub (Finset.mem_of_mem_erase hr))).1
  have hne := hcol r (Finset.mem_of_mem_erase hr) (Finset.mem_erase.mp hr).1
  omega

private lemma filter_fst_lt_insert_eq {b : List ℕ} {ψ : Finset (ℕ × ℕ)} (hsub : ψ ⊆ columnBoard b)
    (j : ℕ) : (insert (b.length, j) ψ).filter (fun c ↦ c.1 < b.length) = ψ := by
  ext c; simp only [Finset.mem_filter, Finset.mem_insert]
  exact ⟨fun ⟨h, hlt⟩ ↦ h.resolve_left (fun heq ↦ by rw [heq] at hlt; exact (Nat.lt_irrefl _) hlt),
    fun hc ↦ ⟨Or.inr hc, (mem_columnBoard.mp (hsub hc)).1⟩⟩

private lemma insert_concat_injOn {b : List ℕ} {ψ : Finset (ℕ × ℕ)} (hsub : ψ ⊆ columnBoard b)
    (S : Finset ℕ) : Set.InjOn (fun j ↦ insert (b.length, j) ψ) S := by
  intro j₁ _ j₂ _ heq; dsimp only at heq
  have hmem : (b.length, j₁) ∈ insert (b.length, j₂) ψ := heq ▸ Finset.mem_insert_self _ _
  rcases Finset.mem_insert.mp hmem with h_eq | h_in
  · exact (Prod.mk.inj h_eq).2
  · exact False.elim ((Nat.lt_irrefl b.length) (mem_columnBoard.mp (hsub h_in)).1)

private lemma concat_fiber_disjoint {b : List ℕ} {P : Finset (Finset (ℕ × ℕ))}
    (hsubP : ∀ ψ ∈ P, ψ ⊆ columnBoard b) (S : Finset (ℕ × ℕ) → Finset ℕ) :
    Set.PairwiseDisjoint (P : Set (Finset (ℕ × ℕ)))
      (fun ψ₀ ↦ (S ψ₀).image fun j ↦ insert (b.length, j) ψ₀) := by
  intro ψ₁ hψ₁ ψ₂ hψ₂ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]; intro ψ h1 h2
  obtain ⟨j₁, _, rfl⟩ := Finset.mem_image.mp h1
  obtain ⟨j₂, _, heq⟩ := Finset.mem_image.mp h2
  have hfl := congrArg (fun τ : Finset (ℕ × ℕ) ↦ τ.filter fun c ↦ c.1 < b.length) heq
  rw [filter_fst_lt_insert_eq (hsubP ψ₂ hψ₂) j₂, filter_fst_lt_insert_eq (hsubP ψ₁ hψ₁) j₁] at hfl
  exact hne hfl.symm

private lemma split_concat_placements (b : List ℕ) (h : ℕ)
    (P : Finset (Finset (ℕ × ℕ))) (hsubP : ∀ ψ ∈ P, ψ ⊆ columnBoard (b ++ [h])) :
    P = P.filter (fun ψ ↦ ∀ c ∈ ψ, c.1 < b.length) ∪
        P.filter (fun ψ ↦ ∃ c ∈ ψ, c.1 = b.length) ∧
      Disjoint (P.filter fun ψ ↦ ∀ c ∈ ψ, c.1 < b.length)
        (P.filter fun ψ ↦ ∃ c ∈ ψ, c.1 = b.length) := by
  refine ⟨?_, ?_⟩
  · ext ψ; simp only [Finset.mem_union, Finset.mem_filter]
    refine ⟨fun hψ ↦ ?_, fun hψ ↦ hψ.elim (fun x ↦ x.1) (fun x ↦ x.1)⟩
    by_cases hall : ∀ c ∈ ψ, c.1 < b.length
    · exact Or.inl ⟨hψ, hall⟩
    · push Not at hall; obtain ⟨c, hc, hge⟩ := hall
      have hlt : c.1 < b.length + 1 := by simpa using (mem_columnBoard.mp (hsubP ψ hψ hc)).1
      exact Or.inr ⟨hψ, c, hc, by omega⟩
  · rw [Finset.disjoint_filter]; rintro ψ _ hall ⟨c, hc, heq⟩
    exact (Nat.lt_irrefl b.length) (heq ▸ hall c hc)

private lemma fileUncancelled_columnBoard_concat_avoid (b : List ℕ) (h : ℕ)
    {φ : Finset (ℕ × ℕ)} (hsub : φ ⊆ columnBoard b) :
    fileUncancelled (columnBoard (b ++ [h])) φ =
      fileUncancelled (columnBoard b) φ ∪ (Finset.range h).image fun j ↦ (b.length, j) := by
  rw [columnBoard_concat]; ext c
  simp only [mem_fileUncancelled, Finset.mem_union, Finset.mem_image, Finset.mem_range]
  refine ⟨fun ⟨hc, hcond⟩ ↦ hc.elim (fun h1 ↦ Or.inl ⟨h1, hcond⟩) Or.inr, fun h1 ↦ ?_⟩
  rcases h1 with ⟨hc, hcond⟩ | ⟨j, hj, rfl⟩
  · exact ⟨Or.inl hc, hcond⟩
  · refine ⟨Or.inr ⟨j, hj, rfl⟩, fun r hr hfst ↦ ?_⟩
    have hlt := (mem_columnBoard.mp (hsub hr)).1; dsimp at hfst; omega

private lemma fileUncancelled_columnBoard_concat_hit (b : List ℕ) (h : ℕ)
    {φ₀ : Finset (ℕ × ℕ)} (hsub : φ₀ ⊆ columnBoard b) :
    ∀ {j : ℕ}, fileUncancelled (columnBoard (b ++ [h])) (insert (b.length, j) φ₀) =
      fileUncancelled (columnBoard b) φ₀ ∪
        ((Finset.range h).filter fun j' ↦ j < j').image fun j' ↦ (b.length, j') := by
  intro j; rw [columnBoard_concat]; ext c
  simp only [mem_fileUncancelled, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
    Finset.mem_range, Finset.mem_insert]
  constructor
  · rintro ⟨hc | ⟨j', hj', rfl⟩, hcond⟩
    · exact Or.inl ⟨hc, fun r hr hfst ↦ hcond r (Or.inr hr) hfst⟩
    · exact Or.inr ⟨j', ⟨hj', hcond (b.length, j) (Or.inl rfl) rfl⟩, rfl⟩
  · rintro (⟨hc, hcond⟩ | ⟨j', ⟨hj', hjj'⟩, rfl⟩)
    · refine ⟨Or.inl hc, fun r hr hfst ↦ hr.elim (fun heq ↦ ?_) (fun hr₀ ↦ hcond r hr₀ hfst)⟩
      have hlt := (mem_columnBoard.mp hc).1; rw [heq] at hfst; dsimp at hfst; omega
    · refine ⟨Or.inr ⟨j', hj', rfl⟩, fun r hr hfst ↦ hr.elim (fun heq ↦ heq ▸ hjj') fun hr₀ ↦ ?_⟩
      have hlt := (mem_columnBoard.mp (hsub hr₀)).1; dsimp at hfst; omega

/-- Column-extension recurrence for $q$-file numbers over any semiring `R`:
$f_{k+1; q}(b \mathbin{++} [h]) = q^h f_{k+1; q}(b) + [h]_q f_{k; q}(b)$. -/
theorem qFileNumber_columnBoard_concat_succ {R : Type*} [Semiring R] (q : R) (b : List ℕ)
    (h k : ℕ) :
    qFileNumber q (columnBoard (b ++ [h])) (k + 1) =
      q ^ h * qFileNumber q (columnBoard b) (k + 1) +
        QAnalogue.qInt q h * qFileNumber q (columnBoard b) k := by
  let B : Finset (ℕ × ℕ) := columnBoard b
  let P : Finset (Finset (ℕ × ℕ)) := filePlacementsOfCard (columnBoard (b ++ [h])) (k + 1)
  obtain ⟨hsplit, hdisj_split⟩ := split_concat_placements b h P
    (fun φ hφ ↦ (mem_filePlacementsOfCard.mp hφ).1.1)
  have havoid_eq :
      P.filter (fun φ ↦ ∀ c ∈ φ, c.1 < b.length) = filePlacementsOfCard B (k + 1) := by
    ext φ; simp only [Finset.mem_filter, P, mem_filePlacementsOfCard, isFilePlacement_iff]
    exact ⟨fun ⟨⟨⟨hsub, hcol⟩, hcard⟩, hall⟩ ↦
        ⟨⟨subset_columnBoard_concat_iff_lt.mp ⟨hsub, hall⟩, hcol⟩, hcard⟩,
      fun ⟨⟨hsub, hcol⟩, hcard⟩ ↦ let ⟨h1, h2⟩ := subset_columnBoard_concat_iff_lt.mpr hsub
        ⟨⟨⟨h1, hcol⟩, hcard⟩, h2⟩⟩
  have hsum_avoid : ∑ φ ∈ P.filter (fun φ ↦ ∀ c ∈ φ, c.1 < b.length),
      q ^ fileWeight (columnBoard (b ++ [h])) φ = q ^ h * qFileNumber q B (k + 1) := by
    rw [havoid_eq, qFileNumber_def, Finset.mul_sum]; refine Finset.sum_congr rfl fun φ hφ ↦ ?_
    have hdisj : Disjoint (fileUncancelled B φ) ((Finset.range h).image fun j ↦ (b.length, j)) :=
      (disjoint_columnBoard_newCol b h).mono_left (Finset.filter_subset _ _)
    rw [fileWeight_def,
      fileUncancelled_columnBoard_concat_avoid b h (mem_filePlacementsOfCard.mp hφ).1.1,
      Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ (fun _ _ heq ↦ (Prod.mk.inj heq).2),
      Finset.card_range, add_comm, pow_add, ← fileWeight_def]
  let fiber : Finset (ℕ × ℕ) → Finset (Finset (ℕ × ℕ)) := fun φ₀ ↦
    (Finset.range h).image fun j ↦ insert (b.length, j) φ₀
  have hhit_eq :
      P.filter (fun φ ↦ ∃ c ∈ φ, c.1 = b.length) = (filePlacementsOfCard B k).biUnion fiber := by
    ext φ; simp only [Finset.mem_filter, Finset.mem_biUnion, P, mem_filePlacementsOfCard, fiber,
      Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨⟨⟨hsub, hcol⟩, hcard⟩, c, hc, hcfst⟩
      have hc_mem : (b.length, c.2) ∈ φ := (Prod.ext hcfst rfl : c = (b.length, c.2)) ▸ hc
      refine ⟨φ.erase (b.length, c.2), ⟨⟨concat_hit_erase_subset hsub
          (fun r hr hne hf ↦ hne (hcol r hr (b.length, c.2) hc_mem hf)), fun r₁ hr₁ r₂ hr₂ ↦
            hcol r₁ (Finset.mem_of_mem_erase hr₁) r₂ (Finset.mem_of_mem_erase hr₂)⟩,
          by have := Finset.card_erase_add_one hc_mem; omega⟩,
        c.2, (mem_columnBoard_concat_last b h c.2).mp (hsub hc_mem), Finset.insert_erase hc_mem⟩
    · rintro ⟨φ₀, ⟨⟨hsub, hcol⟩, hcard⟩, j, hj, rfl⟩
      have hj_not : (b.length, j) ∉ φ₀ := fun hm ↦
        (Nat.lt_irrefl b.length) (mem_columnBoard.mp (hsub hm)).1
      refine ⟨⟨⟨Finset.insert_subset ((mem_columnBoard_concat_last b h j).mpr hj)
          (subset_columnBoard_concat_iff_lt.mpr hsub).1, fun c₁ hc₁ c₂ hc₂ hfst ↦ ?_⟩,
          by rw [Finset.card_insert_of_notMem hj_not, hcard]⟩,
        (b.length, j), Finset.mem_insert_self _ _, rfl⟩
      rcases Finset.mem_insert.mp hc₁ with rfl | h1 <;>
          rcases Finset.mem_insert.mp hc₂ with rfl | h2
      · rfl
      · have hlt := (mem_columnBoard.mp (hsub h2)).1; dsimp at hfst; omega
      · have hlt := (mem_columnBoard.mp (hsub h1)).1; dsimp at hfst; omega
      · exact hcol c₁ h1 c₂ h2 hfst
  have hsum_hit : ∑ φ ∈ P.filter (fun φ ↦ ∃ c ∈ φ, c.1 = b.length),
      q ^ fileWeight (columnBoard (b ++ [h])) φ = QAnalogue.qInt q h * qFileNumber q B k := by
    rw [hhit_eq, Finset.sum_biUnion (concat_fiber_disjoint
      (fun φ₀ hφ₀ ↦ (mem_filePlacementsOfCard.mp hφ₀).1.1) _), qFileNumber_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun φ₀ hφ₀ ↦ ?_
    have hsub := (mem_filePlacementsOfCard.mp hφ₀).1.1
    rw [Finset.sum_image (fun j₁ hj₁ j₂ hj₂ ↦ insert_concat_injOn hsub (Finset.range h) hj₁ hj₂)]
    have hterm : ∀ j ∈ Finset.range h,
        q ^ fileWeight (columnBoard (b ++ [h])) (insert (b.length, j) φ₀) =
          q ^ #((Finset.range h).filter fun j' ↦ j < j') * q ^ fileWeight B φ₀ := fun j _ ↦ by
      have hdisj : Disjoint (fileUncancelled B φ₀)
          (((Finset.range h).filter fun j' ↦ j < j').image fun j' ↦ (b.length, j')) :=
        (disjoint_columnBoard_newCol b h).mono (Finset.filter_subset _ _)
          (Finset.image_subset_image (Finset.filter_subset _ _))
      rw [fileWeight_def, fileUncancelled_columnBoard_concat_hit b h hsub,
        Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _ (fun _ _ heq ↦ (Prod.mk.inj heq).2),
        add_comm, pow_add, ← fileWeight_def]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
    congr 1; simpa [Finset.card_range] using sum_pow_card_filter_lt q (Finset.range h)
  rw [qFileNumber_def, show filePlacementsOfCard (columnBoard (b ++ [h])) (k + 1) = P from rfl,
    hsplit, Finset.sum_union hdisj_split, hsum_avoid, hsum_hit]

/-- Column-extension recurrence for file numbers:
$f_{k+1}(b \mathbin{++} [h]) = f_{k+1}(b) + h\, f_k(b)$. -/
theorem fileNumber_columnBoard_concat_succ (b : List ℕ) (h k : ℕ) :
    fileNumber (columnBoard (b ++ [h])) (k + 1) =
      fileNumber (columnBoard b) (k + 1) + h * fileNumber (columnBoard b) k := by
  simpa [qFileNumber_one] using qFileNumber_columnBoard_concat_succ (1 : ℕ) b h k

end FilePlacements

/-! ### 3. Non-attacking rook placements, rook equivalence, and Garsia--Remmel $q$-rook numbers -/

section RookPlacements

/-- A subset `ψ ⊆ B` is a **non-attacking rook placement** if no two distinct rooks share a column
or a row. -/
def IsRookPlacement (B ψ : Finset (ℕ × ℕ)) : Prop :=
  ψ ⊆ B ∧ ∀ c₁ ∈ ψ, ∀ c₂ ∈ ψ, c₁ ≠ c₂ → c₁.1 ≠ c₂.1 ∧ c₁.2 ≠ c₂.2
/-- Decidability of `PaperLib.RookBoard.IsRookPlacement`. -/
instance instDecidableIsRookPlacement (B ψ : Finset (ℕ × ℕ)) : Decidable (IsRookPlacement B ψ) :=
  inferInstanceAs
    (Decidable (ψ ⊆ B ∧ ∀ c₁ ∈ ψ, ∀ c₂ ∈ ψ, c₁ ≠ c₂ → c₁.1 ≠ c₂.1 ∧ c₁.2 ≠ c₂.2))
lemma isRookPlacement_def (B ψ : Finset (ℕ × ℕ)) : IsRookPlacement B ψ ↔
    ψ ⊆ B ∧ ∀ c₁ ∈ ψ, ∀ c₂ ∈ ψ, c₁ ≠ c₂ → c₁.1 ≠ c₂.1 ∧ c₁.2 ≠ c₂.2 := Iff.rfl
@[grind =] lemma isRookPlacement_iff {B ψ : Finset (ℕ × ℕ)} : IsRookPlacement B ψ ↔
    ψ ⊆ B ∧ ∀ c₁ ∈ ψ, ∀ c₂ ∈ ψ, c₁ ≠ c₂ → c₁.1 ≠ c₂.1 ∧ c₁.2 ≠ c₂.2 := Iff.rfl
@[simp] lemma isRookPlacement_empty (B : Finset (ℕ × ℕ)) : IsRookPlacement B ∅ := by
  simp [isRookPlacement_iff]
lemma IsRookPlacement.subset {B ψ τ : Finset (ℕ × ℕ)} (h : IsRookPlacement B ψ) (hsub : τ ⊆ ψ) :
    IsRookPlacement B τ :=
  ⟨hsub.trans h.1, fun c₁ hc₁ c₂ hc₂ hne ↦ h.2 c₁ (hsub hc₁) c₂ (hsub hc₂) hne⟩
lemma IsRookPlacement.mono_board {B₁ B₂ ψ : Finset (ℕ × ℕ)} (h : IsRookPlacement B₁ ψ)
    (hsub : B₁ ⊆ B₂) : IsRookPlacement B₂ ψ := ⟨h.1.trans hsub, h.2⟩
/-- Every non-attacking rook placement is in particular a file placement. -/
lemma IsRookPlacement.isFilePlacement {B ψ : Finset (ℕ × ℕ)} (h : IsRookPlacement B ψ) :
    IsFilePlacement B ψ :=
  ⟨h.1, fun c₁ hc₁ c₂ hc₂ hcol ↦ by_contra fun hne ↦ (h.2 c₁ hc₁ c₂ hc₂ hne).1 hcol⟩

/-- The finite set of all non-attacking rook placements on `B`. -/
def rookPlacements (B : Finset (ℕ × ℕ)) : Finset (Finset (ℕ × ℕ)) :=
  B.powerset.filter (IsRookPlacement B)
lemma rookPlacements_def (B : Finset (ℕ × ℕ)) :
    rookPlacements B = B.powerset.filter (IsRookPlacement B) := by rfl
@[simp, grind =] lemma mem_rookPlacements {B ψ : Finset (ℕ × ℕ)} :
    ψ ∈ rookPlacements B ↔ IsRookPlacement B ψ := by
  rw [rookPlacements_def, Finset.mem_filter, Finset.mem_powerset]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.1, h⟩⟩

/-- The finite set of all `k`-rook non-attacking placements on `B`. -/
def rookPlacementsOfCard (B : Finset (ℕ × ℕ)) (k : ℕ) : Finset (Finset (ℕ × ℕ)) :=
  (rookPlacements B).filter fun ψ ↦ #ψ = k
lemma rookPlacementsOfCard_def (B : Finset (ℕ × ℕ)) (k : ℕ) :
    rookPlacementsOfCard B k = (rookPlacements B).filter fun ψ ↦ #ψ = k := by rfl
@[grind =] lemma mem_rookPlacementsOfCard {B ψ : Finset (ℕ × ℕ)} {k : ℕ} :
    ψ ∈ rookPlacementsOfCard B k ↔ IsRookPlacement B ψ ∧ #ψ = k := by
  rw [rookPlacementsOfCard_def, Finset.mem_filter, mem_rookPlacements]
@[simp] lemma rookPlacementsOfCard_zero (B : Finset (ℕ × ℕ)) :
    rookPlacementsOfCard B 0 = {∅} := by
  ext ψ; simp only [mem_rookPlacementsOfCard, Finset.card_eq_zero, Finset.mem_singleton]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ isRookPlacement_empty B, h⟩⟩
@[simp] lemma rookPlacementsOfCard_empty_succ (k : ℕ) : rookPlacementsOfCard ∅ (k + 1) = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]; intro ψ hψ
  rcases mem_rookPlacementsOfCard.mp hψ with ⟨⟨hsub, _⟩, hcard⟩
  rw [Finset.subset_empty] at hsub; simp [hsub] at hcard

/-- The `k`-th **rook number** $r_k(B)$: the number of placements of `k` non-attacking rooks on
`B`. -/
def rookNumber (B : Finset (ℕ × ℕ)) (k : ℕ) : ℕ := #(rookPlacementsOfCard B k)
lemma rookNumber_def (B : Finset (ℕ × ℕ)) (k : ℕ) :
    rookNumber B k = #(rookPlacementsOfCard B k) := by rfl
/-- Every board has a unique `0`-rook placement, namely `∅`, so $r_0(B) = 1$. -/
@[simp] lemma rookNumber_zero (B : Finset (ℕ × ℕ)) : rookNumber B 0 = 1 := by
  rw [rookNumber_def, rookPlacementsOfCard_zero, Finset.card_singleton]
@[simp] lemma rookNumber_empty_succ (k : ℕ) : rookNumber ∅ (k + 1) = 0 := by
  rw [rookNumber_def, rookPlacementsOfCard_empty_succ, Finset.card_empty]

/-- Two boards `B₁` and `B₂` are **rook equivalent** (`RookEquiv B₁ B₂`) if $r_k(B_1) = r_k(B_2)$
for every `k : ℕ`. -/
def RookEquiv (B₁ B₂ : Finset (ℕ × ℕ)) : Prop := ∀ k : ℕ, rookNumber B₁ k = rookNumber B₂ k
lemma rookEquiv_def (B₁ B₂ : Finset (ℕ × ℕ)) :
    RookEquiv B₁ B₂ ↔ ∀ k : ℕ, rookNumber B₁ k = rookNumber B₂ k := Iff.rfl
@[refl] lemma rookEquiv_refl (B : Finset (ℕ × ℕ)) : RookEquiv B B := fun _ ↦ rfl
@[symm] lemma rookEquiv_symm {B₁ B₂ : Finset (ℕ × ℕ)} (h : RookEquiv B₁ B₂) : RookEquiv B₂ B₁ :=
  fun k ↦ (h k).symm
@[trans] lemma rookEquiv_trans {B₁ B₂ B₃ : Finset (ℕ × ℕ)} (h₁ : RookEquiv B₁ B₂)
    (h₂ : RookEquiv B₂ B₃) : RookEquiv B₁ B₃ := fun k ↦ (h₁ k).trans (h₂ k)
lemma equivalence_rookEquiv : Equivalence RookEquiv :=
  ⟨rookEquiv_refl, @rookEquiv_symm, @rookEquiv_trans⟩

/-- Coordinate maps `Prod.map f g` injective on the column and row projections of `B` preserve
every rook number $r_k(B)$. -/
theorem rookNumber_image_prodMap (B : Finset (ℕ × ℕ)) {f g : ℕ → ℕ}
    (hf : Set.InjOn f (B.image Prod.fst)) (hg : Set.InjOn g (B.image Prod.snd)) (k : ℕ) :
    rookNumber (B.image (Prod.map f g)) k = rookNumber B k := by
  have hinj : Set.InjOn (Prod.map f g) B := fun c₁ hc₁ c₂ hc₂ heq ↦ Prod.ext
    (hf (Finset.mem_image_of_mem Prod.fst hc₁) (Finset.mem_image_of_mem Prod.fst hc₂)
      (Prod.mk.inj heq).1)
    (hg (Finset.mem_image_of_mem Prod.snd hc₁) (Finset.mem_image_of_mem Prod.snd hc₂)
      (Prod.mk.inj heq).2)
  rw [rookNumber_def, rookNumber_def]; symm
  refine Finset.card_nbij' (fun ψ ↦ ψ.image (Prod.map f g))
      (fun τ ↦ B.filter fun c ↦ Prod.map f g c ∈ τ) ?_ ?_ ?_ ?_
  · intro ψ hψ; rcases mem_rookPlacementsOfCard.mp hψ with ⟨⟨hsub, hna⟩, hcard⟩
    refine mem_rookPlacementsOfCard.mpr ⟨⟨Finset.image_subset_image hsub, ?_⟩,
      by rw [Finset.card_image_of_injOn (hinj.mono hsub), hcard]⟩
    intro d₁ hd₁ d₂ hd₂ hne
    obtain ⟨c₁, hc₁, rfl⟩ := Finset.mem_image.mp hd₁
    obtain ⟨c₂, hc₂, rfl⟩ := Finset.mem_image.mp hd₂
    have hna_c := hna c₁ hc₁ c₂ hc₂ (fun h ↦ hne (congrArg (Prod.map f g) h))
    exact ⟨fun heq ↦ hna_c.1 (hf (Finset.mem_image_of_mem Prod.fst (hsub hc₁))
        (Finset.mem_image_of_mem Prod.fst (hsub hc₂)) heq),
      fun heq ↦ hna_c.2 (hg (Finset.mem_image_of_mem Prod.snd (hsub hc₁))
        (Finset.mem_image_of_mem Prod.snd (hsub hc₂)) heq)⟩
  · intro τ hτ; rcases mem_rookPlacementsOfCard.mp hτ with ⟨⟨hsub, hna⟩, hcard⟩
    have him : (B.filter fun c ↦ Prod.map f g c ∈ τ).image (Prod.map f g) = τ := by
      ext d; simp only [Finset.mem_image, Finset.mem_filter]
      exact ⟨fun ⟨_, ⟨_, hcτ⟩, h⟩ ↦ h ▸ hcτ,
        fun hdτ ↦ let ⟨c, hcB, h⟩ := Finset.mem_image.mp (hsub hdτ); ⟨c, ⟨hcB, h ▸ hdτ⟩, h⟩⟩
    have hcard_eq : #(B.filter fun c ↦ Prod.map f g c ∈ τ) = #τ := by
      conv_rhs => rw [← him]
      exact (Finset.card_image_of_injOn (hinj.mono (Finset.filter_subset _ _))).symm
    refine mem_rookPlacementsOfCard.mpr ⟨⟨Finset.filter_subset _ _, fun c₁ hc₁ c₂ hc₂ hcne ↦ ?_⟩,
      hcard_eq.trans hcard⟩
    have hc₁' := Finset.mem_filter.mp hc₁; have hc₂' := Finset.mem_filter.mp hc₂
    have hna_d := hna _ hc₁'.2 _ hc₂'.2 (fun h ↦ hcne (hinj hc₁'.1 hc₂'.1 h))
    exact ⟨fun h ↦ hna_d.1 (congrArg f h), fun h ↦ hna_d.2 (congrArg g h)⟩
  · intro ψ hψ; have hsub := (mem_rookPlacementsOfCard.mp hψ).1.1
    ext c; simp only [Finset.mem_filter, Finset.mem_image]
    exact ⟨fun ⟨hcB, x, hx, hxeq⟩ ↦ (hinj (hsub hx) hcB hxeq) ▸ hx, fun hc ↦ ⟨hsub hc, c, hc, rfl⟩⟩
  · intro τ hτ; have hsub := (mem_rookPlacementsOfCard.mp hτ).1.1
    ext d; simp only [Finset.mem_image, Finset.mem_filter]
    exact ⟨fun ⟨_, ⟨_, hcτ⟩, h⟩ ↦ h ▸ hcτ,
      fun hdτ ↦ let ⟨c, hcB, h⟩ := Finset.mem_image.mp (hsub hdτ); ⟨c, ⟨hcB, h ▸ hdτ⟩, h⟩⟩
/-- Coordinate maps injective on projections of `B` induce rook-equivalent image boards. -/
theorem rookEquiv_image_prodMap (B : Finset (ℕ × ℕ)) {f g : ℕ → ℕ}
    (hf : Set.InjOn f (B.image Prod.fst)) (hg : Set.InjOn g (B.image Prod.snd)) :
    RookEquiv (B.image (Prod.map f g)) B := fun k ↦ rookNumber_image_prodMap B hf hg k
/-- Column and row permutations preserve rook equivalence. -/
theorem rookEquiv_image_perm (B : Finset (ℕ × ℕ)) (f g : Equiv.Perm ℕ) :
    RookEquiv (B.image (Prod.map f g)) B :=
  rookEquiv_image_prodMap B f.injective.injOn g.injective.injOn
/-- The multiset of non-empty row lengths of `B`, sorted in weakly decreasing order. -/
def sortedRowLengths (B : Finset (ℕ × ℕ)) : List ℕ :=
  ((B.image Prod.snd).val.map (rowCount B)).sort (· ≥ ·)
lemma sortedRowLengths_def (B : Finset (ℕ × ℕ)) :
    sortedRowLengths B = ((B.image Prod.snd).val.map (rowCount B)).sort (· ≥ ·) := by rfl
lemma pairwise_sortedRowLengths (B : Finset (ℕ × ℕ)) :
    (sortedRowLengths B).Pairwise (· ≥ ·) := Multiset.pairwise_sort _ _

private lemma count_ge_rowCount_eq_colCount {n : ℕ} {B : Finset (ℕ × ℕ)}
    (hB : IsRightFlushedOn n B) {s : ℕ} (hs1 : 1 ≤ s) (hsn : s ≤ n) :
    #((B.image Prod.snd).filter fun j ↦ s ≤ rowCount B j) = colCount B (n - s) := by
  have hi : n - s < n := by omega
  have hnis : n - (n - s) = s := by omega
  have hbij : (B.image Prod.snd).filter (fun j ↦ s ≤ rowCount B j) =
      (colSlice B (n - s)).image Prod.snd := by
    ext j; simp only [Finset.mem_filter, Finset.mem_image, mem_colSlice]; constructor
    · rintro ⟨⟨c, _, rfl⟩, hle⟩
      exact ⟨(n - s, c.2), ⟨(hB.mem_iff_le_rowCount hi).mpr (hnis.symm ▸ hle), rfl⟩, rfl⟩
    · rintro ⟨c, ⟨hcB, hcfst⟩, rfl⟩
      exact ⟨⟨c, hcB, rfl⟩, hnis ▸ (hB.mem_iff_le_rowCount hi).mp (hcfst ▸ hcB)⟩
  rw [hbij, card_image_snd_colSlice]

private lemma card_filter_rowCount_eq_sub (B : Finset (ℕ × ℕ)) (t : ℕ) :
    #((B.image Prod.snd).filter fun j ↦ rowCount B j = t) =
      #((B.image Prod.snd).filter fun j ↦ t ≤ rowCount B j) -
        #((B.image Prod.snd).filter fun j ↦ t + 1 ≤ rowCount B j) := by
  have hpart : (B.image Prod.snd).filter (fun j ↦ t ≤ rowCount B j) =
      (B.image Prod.snd).filter (fun j ↦ rowCount B j = t) ∪
        (B.image Prod.snd).filter (fun j ↦ t + 1 ≤ rowCount B j) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_union]
    by_cases hj : j ∈ B.image Prod.snd
    · simp [hj]; omega
    · simp [hj]
  have hdisj : Disjoint ((B.image Prod.snd).filter fun j ↦ rowCount B j = t)
      ((B.image Prod.snd).filter fun j ↦ t + 1 ≤ rowCount B j) := by
    rw [Finset.disjoint_filter]; intro j _ h1 h2; omega
  rw [hpart, Finset.card_union_of_disjoint hdisj, Nat.add_sub_cancel]

/-- **Right-flushed row-length multiplicity invariance**: if `B₁` and `B₂` are right-flushed on
`n` columns and have equal column counts, then for every `t ≥ 1` they have the same number of
rows of length `t`. -/
theorem card_filter_rowCount_eq_of_isRightFlushedOn {n : ℕ} {B₁ B₂ : Finset (ℕ × ℕ)}
    (h₁ : IsRightFlushedOn n B₁) (h₂ : IsRightFlushedOn n B₂)
    (hcol : ∀ i < n, colCount B₁ i = colCount B₂ i) {t : ℕ} (ht : 1 ≤ t) :
    #((B₁.image Prod.snd).filter fun j ↦ rowCount B₁ j = t) =
      #((B₂.image Prod.snd).filter fun j ↦ rowCount B₂ j = t) := by
  have hge : ∀ s : ℕ, 1 ≤ s → #((B₁.image Prod.snd).filter fun j ↦ s ≤ rowCount B₁ j) =
      #((B₂.image Prod.snd).filter fun j ↦ s ≤ rowCount B₂ j) := fun s hs ↦ by
    by_cases hsn : s ≤ n
    · rw [count_ge_rowCount_eq_colCount h₁ hs hsn, count_ge_rowCount_eq_colCount h₂ hs hsn,
        hcol (n - s) (by omega)]
    · have h0 : ∀ {B : Finset (ℕ × ℕ)}, IsRightFlushedOn n B →
          (B.image Prod.snd).filter (fun j ↦ s ≤ rowCount B j) = ∅ := fun hB ↦
        Finset.filter_eq_empty_iff.mpr fun j _ ↦
          not_le.mpr (lt_of_le_of_lt (hB.rowCount_le j) (by omega))
      rw [h0 h₁, h0 h₂]
  rw [card_filter_rowCount_eq_sub B₁ t, card_filter_rowCount_eq_sub B₂ t, hge t ht,
    hge (t + 1) (by omega)]

/-- Bounded `Finset.range m` formulation of row-length multiplicity invariance for right-flushed
boards. -/
theorem card_range_filter_rowCount_eq_of_isRightFlushedOn {n m : ℕ} {B₁ B₂ : Finset (ℕ × ℕ)}
    (h₁ : IsRightFlushedOn n B₁) (h₂ : IsRightFlushedOn n B₂)
    (hcol : ∀ i < n, colCount B₁ i = colCount B₂ i)
    (hm : ∀ c ∈ B₁ ∪ B₂, c.2 < m) {t : ℕ} (ht : 1 ≤ t) :
    #((Finset.range m).filter fun j ↦ rowCount B₁ j = t) =
      #((Finset.range m).filter fun j ↦ rowCount B₂ j = t) := by
  have heq : ∀ {B : Finset (ℕ × ℕ)}, (∀ c ∈ B, c.2 < m) →
      (Finset.range m).filter (fun j ↦ rowCount B j = t) =
        (B.image Prod.snd).filter (fun j ↦ rowCount B j = t) := by
    intro B hBm; ext j; simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨fun ⟨_, hrt⟩ ↦ ⟨rowCount_pos_iff_mem_image_snd.mp (hrt.symm ▸ ht), hrt⟩,
      fun ⟨hj, hrt⟩ ↦ let ⟨c, hc, h⟩ := Finset.mem_image.mp hj; ⟨h ▸ hBm c hc, hrt⟩⟩
  rw [heq (fun c hc ↦ hm c (Finset.mem_union_left B₂ hc)),
    heq (fun c hc ↦ hm c (Finset.mem_union_right B₁ hc))]
  exact card_filter_rowCount_eq_of_isRightFlushedOn h₁ h₂ hcol ht

/-- **Sorted non-empty row-length invariance**: two right-flushed boards on `n` columns with the
same column counts have identical decreasing lists of non-empty row lengths. -/
theorem sortedRowLengths_eq_of_isRightFlushedOn {n : ℕ} {B₁ B₂ : Finset (ℕ × ℕ)}
    (h₁ : IsRightFlushedOn n B₁) (h₂ : IsRightFlushedOn n B₂)
    (hcol : ∀ i < n, colCount B₁ i = colCount B₂ i) :
    sortedRowLengths B₁ = sortedRowLengths B₂ := by
  rw [sortedRowLengths_def, sortedRowLengths_def]; congr 1; rw [Multiset.ext]; intro t
  have hcount : ∀ (B : Finset (ℕ × ℕ)),
      ((B.image Prod.snd).val.map (rowCount B)).count t =
        #((B.image Prod.snd).filter fun j ↦ rowCount B j = t) := fun B ↦ by
    rw [Multiset.count_map]; simp_rw [eq_comm (a := t)]; rfl
  rw [hcount B₁, hcount B₂]
  by_cases ht : t = 0
  · subst ht
    have h0 : ∀ B : Finset (ℕ × ℕ),
        (B.image Prod.snd).filter (fun j ↦ rowCount B j = 0) = ∅ := fun B ↦
      Finset.filter_eq_empty_iff.mpr fun j hj ↦ (rowCount_pos_iff_mem_image_snd.mpr hj).ne'
    rw [h0 B₁, h0 B₂]
  · exact card_filter_rowCount_eq_of_isRightFlushedOn h₁ h₂ hcol (Nat.pos_of_ne_zero ht)

private lemma exists_perm_of_fiber_card_eq (w₁ w₂ : ℕ → ℕ) :
    ∀ (m : ℕ) (S₁ S₂ : Finset ℕ), #S₁ = m →
      (∀ t, #(S₁.filter fun j ↦ w₁ j = t) = #(S₂.filter fun j ↦ w₂ j = t)) →
      ∃ π : Equiv.Perm ℕ, (∀ j, j ∈ S₁ ↔ π j ∈ S₂) ∧ ∀ j ∈ S₁, w₂ (π j) = w₁ j
  | 0, S₁, S₂, hm, hfib => by
    obtain rfl : S₁ = ∅ := Finset.card_eq_zero.mp hm
    have hS₂ : S₂ = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun b hb ↦ by
      have hpos : 0 < #(S₂.filter fun j ↦ w₂ j = w₂ b) :=
        Finset.card_pos.mpr ⟨b, Finset.mem_filter.mpr ⟨hb, rfl⟩⟩
      rw [← hfib (w₂ b)] at hpos; simp at hpos
    subst hS₂; exact ⟨Equiv.refl ℕ, fun _ ↦ Iff.rfl, fun _ h ↦ False.elim (Finset.notMem_empty _ h)⟩
  | m + 1, S₁, S₂, hm, hfib => by
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < #S₁)
    have hpos : 0 < #(S₂.filter fun j ↦ w₂ j = w₁ a) := by
      rw [← hfib (w₁ a)]; exact Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, rfl⟩⟩
    obtain ⟨b, hb_mem⟩ := Finset.card_pos.mp hpos
    obtain ⟨hb, hwb⟩ := Finset.mem_filter.mp hb_mem
    have hfib' : ∀ t, #((S₁.erase a).filter fun j ↦ w₁ j = t) =
        #((S₂.erase b).filter fun j ↦ w₂ j = t) := fun t ↦ by
      have h1 : (S₁.erase a).filter (fun j ↦ w₁ j = t) = (S₁.filter fun j ↦ w₁ j = t).erase a := by
        ext j; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
      have h2 : (S₂.erase b).filter (fun j ↦ w₂ j = t) = (S₂.filter fun j ↦ w₂ j = t).erase b := by
        ext j; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
      rw [h1, h2]
      by_cases ht : w₁ a = t
      · have ha' : a ∈ S₁.filter fun j ↦ w₁ j = t := Finset.mem_filter.mpr ⟨ha, ht⟩
        have hb' : b ∈ S₂.filter fun j ↦ w₂ j = t := Finset.mem_filter.mpr ⟨hb, hwb.trans ht⟩
        rw [Finset.card_erase_of_mem ha', Finset.card_erase_of_mem hb', hfib t]
      · have ha' : a ∉ S₁.filter fun j ↦ w₁ j = t := fun h ↦ ht (Finset.mem_filter.mp h).2
        have hb' : b ∉ S₂.filter fun j ↦ w₂ j = t :=
          fun h ↦ ht (hwb.symm.trans (Finset.mem_filter.mp h).2)
        rw [Finset.erase_eq_self.mpr ha', Finset.erase_eq_self.mpr hb', hfib t]
    have hm' : #(S₁.erase a) = m := by have := Finset.card_erase_add_one ha; omega
    obtain ⟨π', hmem', hw'⟩ :=
      exists_perm_of_fiber_card_eq w₁ w₂ m (S₁.erase a) (S₂.erase b) hm' hfib'
    let π : Equiv.Perm ℕ := π'.trans (Equiv.swap (π' a) b)
    have hπa : π a = b := by simp [π]
    have hpa_case : π' a = b ∨ π' a ∉ S₂ := em (π' a = b) |>.imp_right fun heq h ↦
      Finset.notMem_erase a S₁ ((hmem' a).mpr (Finset.mem_erase.mpr ⟨heq, h⟩))
    refine ⟨π, fun j ↦ ?_, fun j hj ↦ ?_⟩
    · by_cases hja : j = a
      · subst hja; simp [ha, hb, hπa]
      · have hne1 : π' j ≠ π' a := fun h ↦ hja (π'.injective h)
        constructor
        · intro hjS₁
          have hj' : π' j ∈ S₂.erase b := (hmem' j).mp (Finset.mem_erase.mpr ⟨hja, hjS₁⟩)
          simpa [π, Equiv.swap_apply_of_ne_of_ne hne1 (Finset.mem_erase.mp hj').1] using
            (Finset.mem_erase.mp hj').2
        · intro hπS₂; by_contra hj_not
          have hne_er : π' j ∉ S₂.erase b := fun hm ↦
            hj_not (Finset.mem_erase.mp ((hmem' j).mpr hm)).2
          rcases hpa_case with heq | hnotS₂
          · have hneb : π' j ≠ b := heq ▸ hne1
            exact hne_er (Finset.mem_erase.mpr ⟨hneb,
              (by simp [π, Equiv.swap_apply_of_ne_of_ne hne1 hneb] : π j = π' j) ▸ hπS₂⟩)
          · by_cases hjb : π' j = b
            · exact hnotS₂ ((by simp [π, hjb] : π j = π' a) ▸ hπS₂)
            · exact hne_er (Finset.mem_erase.mpr ⟨hjb,
                (by simp [π, Equiv.swap_apply_of_ne_of_ne hne1 hjb] : π j = π' j) ▸ hπS₂⟩)
    · by_cases hja : j = a
      · subst hja; rw [hπa, hwb]
      · have hj' : π' j ∈ S₂.erase b := (hmem' j).mp (Finset.mem_erase.mpr ⟨hja, hj⟩)
        rw [(by simp [π, Equiv.swap_apply_of_ne_of_ne (fun h ↦ hja (π'.injective h))
          (Finset.mem_erase.mp hj').1] : π j = π' j)]
        exact hw' j (Finset.mem_erase.mpr ⟨hja, hj⟩)

/-- **Row-permutation realization**: any two right-flushed boards `B₁, B₂` on `n` columns with
equal column counts differ by a row permutation `π : Equiv.Perm ℕ`. -/
theorem exists_rowPerm_image_eq_of_isRightFlushedOn {n : ℕ} {B₁ B₂ : Finset (ℕ × ℕ)}
    (h₁ : IsRightFlushedOn n B₁) (h₂ : IsRightFlushedOn n B₂)
    (hcol : ∀ i < n, colCount B₁ i = colCount B₂ i) :
    ∃ π : Equiv.Perm ℕ, B₁.image (Prod.map id π) = B₂ := by
  let S₁ : Finset ℕ := B₁.image Prod.snd; let S₂ : Finset ℕ := B₂.image Prod.snd
  have hfib : ∀ t, #(S₁.filter fun j ↦ rowCount B₁ j = t) =
      #(S₂.filter fun j ↦ rowCount B₂ j = t) := fun t ↦ by
    by_cases ht : t = 0
    · subst ht
      have h0 : ∀ B : Finset (ℕ × ℕ),
          (B.image Prod.snd).filter (fun j ↦ rowCount B j = 0) = ∅ := fun B ↦
        Finset.filter_eq_empty_iff.mpr fun j hj ↦ (rowCount_pos_iff_mem_image_snd.mpr hj).ne'
      change (S₁.filter fun j ↦ rowCount B₁ j = 0).card =
        (S₂.filter fun j ↦ rowCount B₂ j = 0).card; rw [h0 B₁, h0 B₂]
    · exact card_filter_rowCount_eq_of_isRightFlushedOn h₁ h₂ hcol (Nat.pos_of_ne_zero ht)
  obtain ⟨π, hmem, hrc⟩ :=
    exists_perm_of_fiber_card_eq (rowCount B₁) (rowCount B₂) (#S₁) S₁ S₂ rfl hfib
  refine ⟨π, ?_⟩; ext ⟨i, j'⟩
  have hrc_eq : rowCount B₁ (π.symm j') = rowCount B₂ j' := by
    by_cases hj2 : j' ∈ S₂
    · simpa using (hrc (π.symm j') ((hmem (π.symm j')).mpr (by simpa using hj2))).symm
    · have hj1 : π.symm j' ∉ S₁ := fun hm ↦ hj2 (by simpa using (hmem (π.symm j')).mp hm)
      rw [Nat.eq_zero_of_not_pos (fun h ↦ hj1 (rowCount_pos_iff_mem_image_snd.mp h)),
        Nat.eq_zero_of_not_pos (fun h ↦ hj2 (rowCount_pos_iff_mem_image_snd.mp h))]
  rw [Finset.mem_image]; constructor
  · rintro ⟨⟨i₁, j₁⟩, hm, heq⟩
    simp only [Prod.map_apply, id_eq, Prod.mk.injEq] at heq; obtain ⟨rfl, rfl⟩ := heq
    have hi : i₁ < n := h₁.1 (i₁, j₁) hm
    exact (h₂.mem_iff_le_rowCount hi).mpr
      (hrc_eq ▸ (h₁.mem_iff_le_rowCount hi).mp (by simpa using hm))
  · intro hm₂; have hi : i < n := h₂.1 (i, j') hm₂
    exact ⟨(i, π.symm j'), (h₁.mem_iff_le_rowCount hi).mpr
      (hrc_eq.symm ▸ (h₂.mem_iff_le_rowCount hi).mp hm₂), by simp⟩

/-- **Right-flushed rook-equivalence theorem**: any two right-flushed boards `B₁, B₂` on `n`
columns with equal column counts are rook equivalent (`RookEquiv B₁ B₂`). -/
theorem rookEquiv_of_isRightFlushedOn {n : ℕ} {B₁ B₂ : Finset (ℕ × ℕ)}
    (h₁ : IsRightFlushedOn n B₁) (h₂ : IsRightFlushedOn n B₂)
    (hcol : ∀ i < n, colCount B₁ i = colCount B₂ i) : RookEquiv B₁ B₂ := by
  obtain ⟨π, hπ⟩ := exists_rowPerm_image_eq_of_isRightFlushedOn h₁ h₂ hcol
  rw [← hπ]; exact rookEquiv_symm (by simpa using rookEquiv_image_perm B₁ (Equiv.refl ℕ) π)

/-- The subset of cells in `B` that are **rook-uncancelled** by `ψ`: cells strictly below every
rook in their column (`r.1 = c.1 → r.2 < c.2`) and strictly to the right of every rook in their
row (`r.2 = c.2 → c.1 < r.1`). -/
def rookUncancelled (B ψ : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) :=
  B.filter fun c ↦ (∀ r ∈ ψ, r.1 = c.1 → r.2 < c.2) ∧ (∀ r ∈ ψ, r.2 = c.2 → c.1 < r.1)
lemma rookUncancelled_def (B ψ : Finset (ℕ × ℕ)) : rookUncancelled B ψ =
    B.filter fun c ↦ (∀ r ∈ ψ, r.1 = c.1 → r.2 < c.2) ∧ (∀ r ∈ ψ, r.2 = c.2 → c.1 < r.1) := by rfl
@[grind =] lemma mem_rookUncancelled {B ψ : Finset (ℕ × ℕ)} {c : ℕ × ℕ} :
    c ∈ rookUncancelled B ψ ↔
      c ∈ B ∧ (∀ r ∈ ψ, r.1 = c.1 → r.2 < c.2) ∧ (∀ r ∈ ψ, r.2 = c.2 → c.1 < r.1) :=
  Finset.mem_filter
@[simp] lemma rookUncancelled_empty (B : Finset (ℕ × ℕ)) : rookUncancelled B ∅ = B := by
  ext c; simp [mem_rookUncancelled]

/-- The Garsia--Remmel **rook weight** of `ψ` on `B`: the number of rook-uncancelled cells of `B`.
-/
def rookWeight (B ψ : Finset (ℕ × ℕ)) : ℕ := #(rookUncancelled B ψ)
lemma rookWeight_def (B ψ : Finset (ℕ × ℕ)) : rookWeight B ψ = #(rookUncancelled B ψ) := by rfl
@[simp] lemma rookWeight_empty (B : Finset (ℕ × ℕ)) : rookWeight B ∅ = #B := by
  simp [rookWeight_def]

/-- The $k$-th Garsia--Remmel **$q$-rook number**
$r_{k; q}(B) = \sum_{\psi} q^{\mathrm{wt}^*(\psi)}$ over any semiring `R`. -/
def qRookNumber {R : Type*} [Semiring R] (q : R) (B : Finset (ℕ × ℕ)) (k : ℕ) : R :=
  ∑ ψ ∈ rookPlacementsOfCard B k, q ^ rookWeight B ψ
lemma qRookNumber_def {R : Type*} [Semiring R] (q : R) (B : Finset (ℕ × ℕ)) (k : ℕ) :
    qRookNumber q B k = ∑ ψ ∈ rookPlacementsOfCard B k, q ^ rookWeight B ψ := by rfl
/-- Specializing $q = 1$ in `PaperLib.RookBoard.qRookNumber` recovers
`PaperLib.RookBoard.rookNumber`. -/
@[simp] lemma qRookNumber_one {R : Type*} [Semiring R] (B : Finset (ℕ × ℕ)) (k : ℕ) :
    qRookNumber (1 : R) B k = (rookNumber B k : R) := by simp [qRookNumber_def, rookNumber_def]
@[simp] lemma qRookNumber_zero {R : Type*} [Semiring R] (q : R) (B : Finset (ℕ × ℕ)) :
    qRookNumber q B 0 = q ^ #B := by
  rw [qRookNumber_def, rookPlacementsOfCard_zero, Finset.sum_singleton, rookWeight_empty]
@[simp] lemma qRookNumber_empty_succ {R : Type*} [Semiring R] (q : R) (k : ℕ) :
    qRookNumber q ∅ (k + 1) = 0 := by
  rw [qRookNumber_def, rookPlacementsOfCard_empty_succ, Finset.sum_empty]

/-- If every column of `b` has height at most `h`, then any non-attacking rook placement on
`columnBoard b` has at most `h` rooks. -/
theorem card_le_of_isRookPlacement_columnBoard {b : List ℕ} {h : ℕ} (hb : ∀ x ∈ b, x ≤ h)
    {ψ : Finset (ℕ × ℕ)} (hψ : IsRookPlacement (columnBoard b) ψ) : #ψ ≤ h := by
  have hinj : Set.InjOn Prod.snd ψ := fun c₁ hc₁ c₂ hc₂ hrow ↦
    by_contra fun hne ↦ (hψ.2 c₁ hc₁ c₂ hc₂ hne).2 hrow
  have hsub : ψ.image Prod.snd ⊆ Finset.range h := fun j hj ↦ by
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨hi, hcj⟩ := mem_columnBoard.mp (hψ.1 hc)
    exact Finset.mem_range.mpr (lt_of_lt_of_le hcj (hb b[c.1] (List.getElem_mem hi)))
  calc #ψ = #(ψ.image Prod.snd) := (Finset.card_image_of_injOn hinj).symm
    _ ≤ #(Finset.range h) := Finset.card_le_card hsub
    _ = h := Finset.card_range h

lemma rookPlacementsOfCard_columnBoard_eq_empty_of_lt {b : List ℕ} {h k : ℕ}
    (hb : ∀ x ∈ b, x ≤ h) (hk : h < k) : rookPlacementsOfCard (columnBoard b) k = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]; intro ψ hψ
  rcases mem_rookPlacementsOfCard.mp hψ with ⟨hrook, hcard⟩
  have hle := card_le_of_isRookPlacement_columnBoard hb hrook; omega
lemma rookNumber_columnBoard_eq_zero_of_lt {b : List ℕ} {h k : ℕ} (hb : ∀ x ∈ b, x ≤ h)
    (hk : h < k) : rookNumber (columnBoard b) k = 0 := by
  rw [rookNumber_def, rookPlacementsOfCard_columnBoard_eq_empty_of_lt hb hk, Finset.card_empty]
lemma qRookNumber_columnBoard_eq_zero_of_lt {R : Type*} [Semiring R] (q : R) {b : List ℕ}
    {h k : ℕ} (hb : ∀ x ∈ b, x ≤ h) (hk : h < k) : qRookNumber q (columnBoard b) k = 0 := by
  rw [qRookNumber_def, rookPlacementsOfCard_columnBoard_eq_empty_of_lt hb hk, Finset.sum_empty]
/-- Base case $r_0(\varnothing) = 1$ on the empty column list. -/
lemma rookNumber_columnBoard_nil_zero : rookNumber (columnBoard []) 0 = 1 := by simp
/-- Base case $r_{k+1}(\varnothing) = 0$ on the empty column list. -/
lemma rookNumber_columnBoard_nil_succ (k : ℕ) :
    rookNumber (columnBoard []) (k + 1) = 0 := by simp
/-- Base case $r_{0; q}(\varnothing) = 1$ on the empty column list. -/
lemma qRookNumber_columnBoard_nil_zero {R : Type*} [Semiring R] (q : R) :
    qRookNumber q (columnBoard []) 0 = 1 := by simp
/-- Base case $r_{k+1; q}(\varnothing) = 0$ on the empty column list. -/
lemma qRookNumber_columnBoard_nil_succ {R : Type*} [Semiring R] (q : R) (k : ℕ) :
    qRookNumber q (columnBoard []) (k + 1) = 0 := by simp
/-- Zero-rook column-extension recurrence $r_{0; q}(b \mathbin{++} [h]) = q^h r_{0; q}(b)$. -/
lemma qRookNumber_columnBoard_concat_zero {R : Type*} [Semiring R] (q : R) (b : List ℕ)
    (h : ℕ) :
    qRookNumber q (columnBoard (b ++ [h])) 0 = q ^ h * qRookNumber q (columnBoard b) 0 := by
  rw [qRookNumber_zero, qRookNumber_zero, card_columnBoard_concat, add_comm, pow_add]

private lemma rookUncancelled_columnBoard_concat_avoid (b : List ℕ) (h : ℕ)
    {ψ : Finset (ℕ × ℕ)} (hsub : ψ ⊆ columnBoard b) :
    rookUncancelled (columnBoard (b ++ [h])) ψ =
      rookUncancelled (columnBoard b) ψ ∪
        ((Finset.range h).filter fun j ↦ j ∉ ψ.image Prod.snd).image fun j ↦ (b.length, j) := by
  rw [columnBoard_concat]; ext c
  simp only [mem_rookUncancelled, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
    Finset.mem_range]
  constructor
  · rintro ⟨hc | ⟨j, hj, rfl⟩, hcol, hrow⟩
    · exact Or.inl ⟨hc, hcol, hrow⟩
    · exact Or.inr ⟨j, ⟨hj, fun ⟨r, hr, hrej⟩ ↦
        (Nat.lt_irrefl b.length) (lt_trans (hrow r hr hrej) (mem_columnBoard.mp (hsub hr)).1)⟩, rfl⟩
  · rintro (⟨hc, hcol, hrow⟩ | ⟨j, ⟨hj, hnot⟩, rfl⟩)
    · exact ⟨Or.inl hc, hcol, hrow⟩
    · refine ⟨Or.inr ⟨j, hj, rfl⟩, fun r hr hfst ↦ ?_,
        fun r hr hsnd ↦ False.elim (hnot ⟨r, hr, hsnd⟩)⟩
      have hlt := (mem_columnBoard.mp (hsub hr)).1; dsimp at hfst; omega

private lemma rookUncancelled_columnBoard_concat_hit (b : List ℕ) (h : ℕ)
    {ψ₀ : Finset (ℕ × ℕ)} (hsub : ψ₀ ⊆ columnBoard b) :
    ∀ {j : ℕ}, rookUncancelled (columnBoard (b ++ [h])) (insert (b.length, j) ψ₀) =
      rookUncancelled (columnBoard b) ψ₀ ∪
        (((Finset.range h).filter fun j' ↦ j' ∉ ψ₀.image Prod.snd).filter fun j' ↦ j < j').image
          fun j' ↦ (b.length, j') := by
  intro j; rw [columnBoard_concat]; ext c
  simp only [mem_rookUncancelled, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
    Finset.mem_range, Finset.mem_insert]
  constructor
  · rintro ⟨hc | ⟨j', hj', rfl⟩, hcol, hrow⟩
    · exact Or.inl ⟨hc, fun r hr hfst ↦ hcol r (Or.inr hr) hfst,
        fun r hr hsnd ↦ hrow r (Or.inr hr) hsnd⟩
    · refine Or.inr ⟨j', ⟨⟨hj', fun ⟨r, hr, hrej⟩ ↦ (Nat.lt_irrefl b.length)
        (lt_trans (hrow r (Or.inr hr) hrej) (mem_columnBoard.mp (hsub hr)).1)⟩,
        hcol (b.length, j) (Or.inl rfl) rfl⟩, rfl⟩
  · rintro (⟨hc, hcol, hrow⟩ | ⟨j', ⟨⟨hj', hnot⟩, hjj'⟩, rfl⟩)
    · refine ⟨Or.inl hc, fun r hr hfst ↦ hr.elim (fun heq ↦ ?_) (fun hr₀ ↦ hcol r hr₀ hfst),
        fun r hr hsnd ↦ hr.elim (fun heq ↦ ?_) (fun hr₀ ↦ hrow r hr₀ hsnd)⟩
      · have hlt := (mem_columnBoard.mp hc).1; rw [heq] at hfst; dsimp at hfst; omega
      · rw [heq]; exact (mem_columnBoard.mp hc).1
    · refine ⟨Or.inr ⟨j', hj', rfl⟩,
        fun r hr hfst ↦ hr.elim (fun heq ↦ heq ▸ hjj') fun hr₀ ↦ ?_,
        fun r hr hsnd ↦ hr.elim (fun heq ↦ ?_) fun hr₀ ↦ False.elim (hnot ⟨r, hr₀, hsnd⟩)⟩
      · have hlt := (mem_columnBoard.mp (hsub hr₀)).1; dsimp at hfst; omega
      · rw [heq] at hsnd; dsimp at hsnd; exact False.elim (hjj'.ne hsnd)

private lemma card_filter_notMem_image_snd {b : List ℕ} {h : ℕ} (hb : ∀ x ∈ b, x ≤ h)
    {ψ : Finset (ℕ × ℕ)} (hψ : IsRookPlacement (columnBoard b) ψ) :
    #((Finset.range h).filter fun j ↦ j ∉ ψ.image Prod.snd) = h - #ψ := by
  have hinj : Set.InjOn Prod.snd ψ := fun c₁ hc₁ c₂ hc₂ hrow ↦
    by_contra fun hne ↦ (hψ.2 c₁ hc₁ c₂ hc₂ hne).2 hrow
  have hsub : ψ.image Prod.snd ⊆ Finset.range h := fun j hj ↦ by
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨hi, hcj⟩ := mem_columnBoard.mp (hψ.1 hc)
    exact Finset.mem_range.mpr (lt_of_lt_of_le hcj (hb b[c.1] (List.getElem_mem hi)))
  have hsdiff : (Finset.range h).filter (fun j ↦ j ∉ ψ.image Prod.snd) =
      Finset.range h \ ψ.image Prod.snd := by ext j; simp [Finset.mem_sdiff]
  rw [hsdiff, Finset.card_sdiff_of_subset hsub, Finset.card_range, Finset.card_image_of_injOn hinj]

/-- **Column-extension recurrence for Garsia--Remmel $q$-rook numbers**: when every column of `b`
has height at most `h`,
$r_{k+1; q}(b \mathbin{++} [h]) = q^{h - (k + 1)} r_{k+1; q}(b) + [h - k]_q r_{k; q}(b)$
over any semiring `R`. -/
theorem qRookNumber_columnBoard_concat_succ {R : Type*} [Semiring R] (q : R) {b : List ℕ}
    {h : ℕ} (hb : ∀ x ∈ b, x ≤ h) (k : ℕ) :
    qRookNumber q (columnBoard (b ++ [h])) (k + 1) =
      q ^ (h - (k + 1)) * qRookNumber q (columnBoard b) (k + 1) +
        QAnalogue.qInt q (h - k) * qRookNumber q (columnBoard b) k := by
  let B : Finset (ℕ × ℕ) := columnBoard b
  let P : Finset (Finset (ℕ × ℕ)) := rookPlacementsOfCard (columnBoard (b ++ [h])) (k + 1)
  obtain ⟨hsplit, hdisj_split⟩ := split_concat_placements b h P
    (fun ψ hψ ↦ (mem_rookPlacementsOfCard.mp hψ).1.1)
  have havoid_eq :
      P.filter (fun ψ ↦ ∀ c ∈ ψ, c.1 < b.length) = rookPlacementsOfCard B (k + 1) := by
    ext ψ; simp only [Finset.mem_filter, P, mem_rookPlacementsOfCard, isRookPlacement_iff]
    exact ⟨fun ⟨⟨⟨hsub, hna⟩, hcard⟩, hall⟩ ↦
        ⟨⟨subset_columnBoard_concat_iff_lt.mp ⟨hsub, hall⟩, hna⟩, hcard⟩,
      fun ⟨⟨hsub, hna⟩, hcard⟩ ↦ let ⟨h1, h2⟩ := subset_columnBoard_concat_iff_lt.mpr hsub
        ⟨⟨⟨h1, hna⟩, hcard⟩, h2⟩⟩
  have hsum_avoid : ∑ ψ ∈ P.filter (fun ψ ↦ ∀ c ∈ ψ, c.1 < b.length),
      q ^ rookWeight (columnBoard (b ++ [h])) ψ = q ^ (h - (k + 1)) * qRookNumber q B (k + 1) := by
    rw [havoid_eq, qRookNumber_def, Finset.mul_sum]; refine Finset.sum_congr rfl fun ψ hψ ↦ ?_
    rcases mem_rookPlacementsOfCard.mp hψ with ⟨hrook, hcard⟩
    have hdisj : Disjoint (rookUncancelled B ψ)
        (((Finset.range h).filter fun j ↦ j ∉ ψ.image Prod.snd).image fun j ↦ (b.length, j)) :=
      (disjoint_columnBoard_newCol b h).mono (Finset.filter_subset _ _)
        (Finset.image_subset_image (Finset.filter_subset _ _))
    rw [rookWeight_def, rookUncancelled_columnBoard_concat_avoid b h hrook.1,
      Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ (fun _ _ heq ↦ (Prod.mk.inj heq).2),
      card_filter_notMem_image_snd hb hrook, hcard, add_comm, pow_add, ← rookWeight_def]
  let avail : Finset (ℕ × ℕ) → Finset ℕ := fun ψ₀ ↦
    (Finset.range h).filter fun j ↦ j ∉ ψ₀.image Prod.snd
  let fiber : Finset (ℕ × ℕ) → Finset (Finset (ℕ × ℕ)) := fun ψ₀ ↦
    (avail ψ₀).image fun j ↦ insert (b.length, j) ψ₀
  have hhit_eq :
      P.filter (fun ψ ↦ ∃ c ∈ ψ, c.1 = b.length) = (rookPlacementsOfCard B k).biUnion fiber := by
    ext ψ; simp only [Finset.mem_filter, Finset.mem_biUnion, P, mem_rookPlacementsOfCard, fiber,
      Finset.mem_image, avail, Finset.mem_range]
    constructor
    · rintro ⟨⟨⟨hsub, hna⟩, hcard⟩, c, hc, hcfst⟩
      have hc_mem : (b.length, c.2) ∈ ψ := (Prod.ext hcfst rfl : c = (b.length, c.2)) ▸ hc
      refine ⟨ψ.erase (b.length, c.2), ⟨⟨concat_hit_erase_subset hsub
          (fun r hr hne ↦ (hna r hr (b.length, c.2) hc_mem hne).1), fun r₁ hr₁ r₂ hr₂ ↦
            hna r₁ (Finset.mem_of_mem_erase hr₁) r₂ (Finset.mem_of_mem_erase hr₂)⟩,
          by have := Finset.card_erase_add_one hc_mem; omega⟩,
        c.2, ⟨(mem_columnBoard_concat_last b h c.2).mp (hsub hc_mem), fun ⟨r, hr, hrsnd⟩ ↦
          (hna r (Finset.mem_of_mem_erase hr) (b.length, c.2) hc_mem
            (Finset.mem_erase.mp hr).1).2 hrsnd⟩, Finset.insert_erase hc_mem⟩
    · rintro ⟨ψ₀, ⟨⟨hsub, hna⟩, hcard⟩, j, ⟨hj, hnot⟩, rfl⟩
      have hj_not : (b.length, j) ∉ ψ₀ := fun hm ↦
        (Nat.lt_irrefl b.length) (mem_columnBoard.mp (hsub hm)).1
      refine ⟨⟨⟨Finset.insert_subset ((mem_columnBoard_concat_last b h j).mpr hj)
          (subset_columnBoard_concat_iff_lt.mpr hsub).1, fun c₁ hc₁ c₂ hc₂ hne ↦ ?_⟩,
          by rw [Finset.card_insert_of_notMem hj_not, hcard]⟩,
        (b.length, j), Finset.mem_insert_self _ _, rfl⟩
      rcases Finset.mem_insert.mp hc₁ with rfl | h1 <;>
          rcases Finset.mem_insert.mp hc₂ with rfl | h2
      · exact False.elim (hne rfl)
      · have hlt := (mem_columnBoard.mp (hsub h2)).1
        exact ⟨fun hf ↦ by dsimp at hf; omega, fun hs ↦ hnot ⟨c₂, h2, hs.symm⟩⟩
      · have hlt := (mem_columnBoard.mp (hsub h1)).1
        exact ⟨fun hf ↦ by dsimp at hf; omega, fun hs ↦ hnot ⟨c₁, h1, hs⟩⟩
      · exact hna c₁ h1 c₂ h2 hne
  have hsum_hit : ∑ ψ ∈ P.filter (fun ψ ↦ ∃ c ∈ ψ, c.1 = b.length),
      q ^ rookWeight (columnBoard (b ++ [h])) ψ = QAnalogue.qInt q (h - k) * qRookNumber q B k := by
    rw [hhit_eq, Finset.sum_biUnion (concat_fiber_disjoint
      (fun ψ₀ hψ₀ ↦ (mem_rookPlacementsOfCard.mp hψ₀).1.1) _), qRookNumber_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ψ₀ hψ₀ ↦ ?_
    rcases mem_rookPlacementsOfCard.mp hψ₀ with ⟨hrook₀, hcard₀⟩
    rw [Finset.sum_image (fun j₁ hj₁ j₂ hj₂ ↦ insert_concat_injOn hrook₀.1 (avail ψ₀) hj₁ hj₂)]
    have hterm : ∀ j ∈ avail ψ₀,
        q ^ rookWeight (columnBoard (b ++ [h])) (insert (b.length, j) ψ₀) =
          q ^ #((avail ψ₀).filter fun j' ↦ j < j') * q ^ rookWeight B ψ₀ := fun j _ ↦ by
      have hdisj : Disjoint (rookUncancelled B ψ₀)
          (((avail ψ₀).filter fun j' ↦ j < j').image fun j' ↦ (b.length, j')) :=
        (disjoint_columnBoard_newCol b h).mono (Finset.filter_subset _ _)
          (Finset.image_subset_image ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)))
      rw [rookWeight_def, rookUncancelled_columnBoard_concat_hit b h hrook₀.1,
        Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _ (fun _ _ heq ↦ (Prod.mk.inj heq).2),
        add_comm, pow_add, ← rookWeight_def]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]; congr 1
    rw [sum_pow_card_filter_lt q (avail ψ₀), card_filter_notMem_image_snd hb hrook₀, hcard₀]
  rw [qRookNumber_def, show rookPlacementsOfCard (columnBoard (b ++ [h])) (k + 1) = P from rfl,
    hsplit, Finset.sum_union hdisj_split, hsum_avoid, hsum_hit]

/-- Guarded `if k + 1 ≤ h` form of `PaperLib.RookBoard.qRookNumber_columnBoard_concat_succ`. -/
theorem qRookNumber_columnBoard_concat_succ_ite {R : Type*} [Semiring R] (q : R) {b : List ℕ}
    {h : ℕ} (hb : ∀ x ∈ b, x ≤ h) (k : ℕ) :
    qRookNumber q (columnBoard (b ++ [h])) (k + 1) =
      (if k + 1 ≤ h then q ^ (h - (k + 1)) * qRookNumber q (columnBoard b) (k + 1) else 0) +
        QAnalogue.qInt q (h - k) * qRookNumber q (columnBoard b) k := by
  rw [qRookNumber_columnBoard_concat_succ q hb k]; split_ifs with hle
  · rfl
  · rw [qRookNumber_columnBoard_eq_zero_of_lt q hb (Nat.lt_of_not_ge hle), mul_zero]

/-- Column-extension recurrence for rook numbers when `∀ x ∈ b, x ≤ h`:
$r_{k+1}(b \mathbin{++} [h]) = r_{k+1}(b) + (h - k) r_k(b)$. -/
theorem rookNumber_columnBoard_concat_succ {b : List ℕ} {h : ℕ} (hb : ∀ x ∈ b, x ≤ h)
    (k : ℕ) :
    rookNumber (columnBoard (b ++ [h])) (k + 1) =
      rookNumber (columnBoard b) (k + 1) + (h - k) * rookNumber (columnBoard b) k := by
  simpa [qRookNumber_one] using qRookNumber_columnBoard_concat_succ (1 : ℕ) hb k

end RookPlacements

/-! ### 4. Classical specializations and sharpness witnesses -/

section SpecializationsAndWitnesses

/-- The staircase column-height list `[0, 1, ..., n - 1]`. -/
def staircaseCols (n : ℕ) : List ℕ := List.ofFn fun i : Fin n ↦ (i : ℕ)
lemma staircaseCols_def (n : ℕ) :
    staircaseCols n = List.ofFn fun i : Fin n ↦ (i : ℕ) := by rfl
@[simp] lemma staircaseCols_zero : staircaseCols 0 = [] := by simp [staircaseCols_def]
lemma staircaseCols_succ (n : ℕ) : staircaseCols (n + 1) = staircaseCols n ++ [n] := by
  rw [staircaseCols_def, List.ofFn_succ', List.concat_eq_append]; rfl
@[simp] lemma length_staircaseCols (n : ℕ) : (staircaseCols n).length = n := by
  simp [staircaseCols_def]
lemma mem_staircaseCols_le {n x : ℕ} (hx : x ∈ staircaseCols n) : x ≤ n := by
  rw [staircaseCols_def, List.mem_ofFn] at hx; obtain ⟨i, rfl⟩ := hx; exact i.isLt.le
lemma isRightFlushedOn_staircaseCols (n : ℕ) :
    IsRightFlushedOn n (columnBoard (staircaseCols n)) := by
  nth_rw 1 [← length_staircaseCols n]
  exact isRightFlushedOn_columnBoard (by
    rw [staircaseCols_def, List.pairwise_ofFn]; exact fun i j hij ↦ hij.le)

private lemma fileNumber_eq_zero_of_col0_empty {b : List ℕ} (h0 : b.getD 0 0 = 0)
    (hlen : 1 ≤ b.length) : fileNumber (columnBoard b) b.length = 0 := by
  rw [fileNumber_def, filePlacementsOfCard_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro φ hφ hcard; have hfile := mem_filePlacements.mp hφ
  have hinj : Set.InjOn Prod.fst φ := fun c₁ hc₁ c₂ hc₂ hfst ↦ hfile.2 c₁ hc₁ c₂ hc₂ hfst
  have hsub : φ.image Prod.fst ⊆ Finset.Ico 1 b.length := by
    intro i hi; obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨hi_lt, hcj⟩ := mem_columnBoard_iff_getD.mp (hfile.1 hc)
    have hpos : 1 ≤ c.1 := by
      by_contra hlt; have hc0 : c.1 = 0 := by omega
      rw [hc0, h0] at hcj; omega
    exact Finset.mem_Ico.mpr ⟨hpos, hi_lt⟩
  have hle : #φ ≤ b.length - 1 := by
    calc #φ = #(φ.image Prod.fst) := (Finset.card_image_of_injOn hinj).symm
      _ ≤ #(Finset.Ico 1 b.length) := Finset.card_le_card hsub
      _ = b.length - 1 := Nat.card_Ico 1 b.length
  omega

/-- **Stirling numbers of the first kind from staircase file placements**: for `k ≤ n`,
$f_{n - k}(\mathrm{columnBoard}([0, 1, \dots, n - 1])) = \genfrac{[}{]}{0pt}{}{n}{k}$. -/
theorem fileNumber_columnBoard_staircaseCols {n k : ℕ} (hk : k ≤ n) :
    fileNumber (columnBoard (staircaseCols n)) (n - k) = n.stirlingFirst k := by
  induction n generalizing k with
  | zero => obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hk; simp
  | succ n ih =>
    cases k with
    | zero =>
      rw [Nat.sub_zero, Nat.stirlingFirst_succ_zero]; nth_rw 2 [← length_staircaseCols (n + 1)]
      refine fileNumber_eq_zero_of_col0_empty ?_ (by simp)
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp)]; simp [staircaseCols_def]
    | succ k =>
      have hkn : k ≤ n := Nat.le_of_succ_le_succ hk
      rcases eq_or_lt_of_le hkn with rfl | hklt
      · rw [Nat.sub_self, fileNumber_zero, Nat.stirlingFirst_self]
      · rw [show n + 1 - (k + 1) = (n - (k + 1)) + 1 by omega, staircaseCols_succ,
          fileNumber_columnBoard_concat_succ, show n - (k + 1) + 1 = n - k by omega,
          ih hkn, ih hklt, Nat.stirlingFirst_succ_succ, add_comm]

/-- **Stirling numbers of the second kind from staircase rook placements**: for `k ≤ n`,
$r_{n - k}(\mathrm{columnBoard}([0, 1, \dots, n - 1])) = \genfrac{\{}{\}}{0pt}{}{n}{k}$. -/
theorem rookNumber_columnBoard_staircaseCols {n k : ℕ} (hk : k ≤ n) :
    rookNumber (columnBoard (staircaseCols n)) (n - k) = n.stirlingSecond k := by
  induction n generalizing k with
  | zero => obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hk; simp
  | succ n ih =>
    cases k with
    | zero =>
      rw [Nat.sub_zero, Nat.stirlingSecond_succ_zero, staircaseCols_succ]
      exact rookNumber_columnBoard_eq_zero_of_lt (fun x hx ↦ by
        rcases List.mem_append.mp hx with h1 | h2
        · exact mem_staircaseCols_le h1
        · rw [List.mem_singleton] at h2; omega) (Nat.lt_succ_self n)
    | succ k =>
      have hkn : k ≤ n := Nat.le_of_succ_le_succ hk
      rcases eq_or_lt_of_le hkn with rfl | hklt
      · rw [Nat.sub_self, rookNumber_zero, Nat.stirlingSecond_self]
      · rw [show n + 1 - (k + 1) = (n - (k + 1)) + 1 by omega, staircaseCols_succ,
          rookNumber_columnBoard_concat_succ (fun _ hx ↦ mem_staircaseCols_le hx),
          show n - (k + 1) + 1 = n - k by omega, show n - (n - (k + 1)) = k + 1 by omega,
          ih hkn, ih hklt, Nat.stirlingSecond_succ_succ, add_comm]

/-- The doubled staircase column-height list `[0, 2, 4, ..., 2 * (n - 1)]`. -/
def doubledStaircaseCols (n : ℕ) : List ℕ := List.ofFn fun i : Fin n ↦ 2 * (i : ℕ)
lemma doubledStaircaseCols_def (n : ℕ) :
    doubledStaircaseCols n = List.ofFn fun i : Fin n ↦ 2 * (i : ℕ) := by rfl
@[simp] lemma doubledStaircaseCols_zero : doubledStaircaseCols 0 = [] := by
  simp [doubledStaircaseCols_def]
lemma doubledStaircaseCols_succ (n : ℕ) :
    doubledStaircaseCols (n + 1) = doubledStaircaseCols n ++ [2 * n] := by
  rw [doubledStaircaseCols_def, List.ofFn_succ', List.concat_eq_append]; rfl
@[simp] lemma length_doubledStaircaseCols (n : ℕ) : (doubledStaircaseCols n).length = n := by
  simp [doubledStaircaseCols_def]
lemma mem_doubledStaircaseCols_le {n x : ℕ} (hx : x ∈ doubledStaircaseCols n) : x ≤ 2 * n := by
  rw [doubledStaircaseCols_def, List.mem_ofFn] at hx; obtain ⟨i, rfl⟩ := hx; omega
lemma isRightFlushedOn_doubledStaircaseCols (n : ℕ) :
    IsRightFlushedOn n (columnBoard (doubledStaircaseCols n)) := by
  nth_rw 1 [← length_doubledStaircaseCols n]
  exact isRightFlushedOn_columnBoard (by
    rw [doubledStaircaseCols_def, List.pairwise_ofFn]
    intro i j hij; have : (i : ℕ) < j := hij; omega)

private lemma rookNumber_le_fileNumber (B : Finset (ℕ × ℕ)) (k : ℕ) :
    rookNumber B k ≤ fileNumber B k := by
  rw [rookNumber_def, fileNumber_def]
  exact Finset.card_le_card fun ψ hψ ↦
    mem_filePlacementsOfCard.mpr ⟨(mem_rookPlacementsOfCard.mp hψ).1.isFilePlacement,
      (mem_rookPlacementsOfCard.mp hψ).2⟩

/-- **Unsigned Lah numbers from doubled-staircase rook placements**: for `k ≤ n`,
$r_{n - k}(\mathrm{columnBoard}([0, 2, \dots, 2(n - 1)])) = L(n, k)$. -/
theorem rookNumber_columnBoard_doubledStaircaseCols {n k : ℕ} (hk : k ≤ n) :
    rookNumber (columnBoard (doubledStaircaseCols n)) (n - k) = Nat.lahNumber n k := by
  induction n generalizing k with
  | zero => obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hk; simp
  | succ n ih =>
    cases k with
    | zero =>
      rw [Nat.sub_zero, Nat.lahNumber_succ_zero]
      have hle := rookNumber_le_fileNumber (columnBoard (doubledStaircaseCols (n + 1))) (n + 1)
      have h0 : fileNumber (columnBoard (doubledStaircaseCols (n + 1))) (n + 1) = 0 := by
        nth_rw 2 [← length_doubledStaircaseCols (n + 1)]
        refine fileNumber_eq_zero_of_col0_empty ?_ (by simp)
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp)]
        simp [doubledStaircaseCols_def]
      omega
    | succ k =>
      have hkn : k ≤ n := Nat.le_of_succ_le_succ hk
      rcases eq_or_lt_of_le hkn with rfl | hklt
      · rw [Nat.sub_self, rookNumber_zero, Nat.lahNumber_self]
      · rw [show n + 1 - (k + 1) = (n - (k + 1)) + 1 by omega, doubledStaircaseCols_succ,
          rookNumber_columnBoard_concat_succ (fun _ hx ↦ mem_doubledStaircaseCols_le hx),
          show n - (k + 1) + 1 = n - k by omega,
          show 2 * n - (n - (k + 1)) = n + k + 1 by omega,
          ih hkn, ih hklt, Nat.lahNumber_succ_succ, add_comm]

/-- **Sharpness counterexample for the Ferrers column-height hypothesis**: for `b = [2]`, `h = 1`,
and `k = 1`, `rookNumber (columnBoard ([2] ++ [1])) 2 = 1 ≠ 0 =
rookNumber (columnBoard [2]) 2 + (1 - 1) * rookNumber (columnBoard [2]) 1`. -/
theorem rookNumber_nonFerrers_concat_sharpness :
    rookNumber (columnBoard ([2] ++ [1])) 2 = 1 ∧
      rookNumber (columnBoard [2]) 2 + (1 - 1) * rookNumber (columnBoard [2]) 1 = 0 ∧
      rookNumber (columnBoard ([2] ++ [1])) 2 ≠
        rookNumber (columnBoard [2]) 2 + (1 - 1) * rookNumber (columnBoard [2]) 1 := by
  have h1 : rookNumber (columnBoard ([2] ++ [1])) 2 = 1 := by
    have hboard : columnBoard ([2] ++ [1]) = ({(0, 0), (0, 1), (1, 0)} : Finset (ℕ × ℕ)) := by
      decide
    rw [hboard, rookNumber_def]
    have hset : rookPlacementsOfCard ({(0, 0), (0, 1), (1, 0)} : Finset (ℕ × ℕ)) 2 =
        {{(0, 1), (1, 0)}} := by
      ext ψ; simp only [mem_rookPlacementsOfCard, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨hsub, hna⟩, hcard⟩
        exact (by decide : ∀ τ ∈ ({(0, 0), (0, 1), (1, 0)} : Finset (ℕ × ℕ)).powerset,
          #τ = 2 → (∀ c₁ ∈ τ, ∀ c₂ ∈ τ, c₁ ≠ c₂ → c₁.1 ≠ c₂.1 ∧ c₁.2 ≠ c₂.2) →
            τ = {(0, 1), (1, 0)}) ψ (Finset.mem_powerset.mpr hsub) hcard hna
      · rintro rfl; decide
    rw [hset, Finset.card_singleton]
  have h2 : rookNumber (columnBoard [2]) 2 = 0 := by
    have hboard : columnBoard [2] = ({(0, 0), (0, 1)} : Finset (ℕ × ℕ)) := by decide
    rw [hboard, rookNumber_def, rookPlacementsOfCard_def, Finset.card_eq_zero,
      Finset.filter_eq_empty_iff]
    intro ψ hψ
    exact (by decide : ∀ τ ∈ ({(0, 0), (0, 1)} : Finset (ℕ × ℕ)).powerset,
      (∀ c₁ ∈ τ, ∀ c₂ ∈ τ, c₁ ≠ c₂ → c₁.1 ≠ c₂.1 ∧ c₁.2 ≠ c₂.2) → #τ ≠ 2)
      ψ (Finset.mem_powerset.mpr (mem_rookPlacements.mp hψ).1) (mem_rookPlacements.mp hψ).2
  refine ⟨h1, ?_, ?_⟩ <;> omega

-- Positive and negative witnesses for `PaperLib.RookBoard.IsRightFlushedOn` together with a
-- nontrivial right-flushed `PaperLib.RookBoard.RookEquiv` witness.
example :
    IsRightFlushedOn 3 ({(1, 1), (2, 0), (2, 1)} : Finset (ℕ × ℕ)) ∧
      ¬ IsRightFlushedOn 2 (columnBoard [2, 1]) ∧
      RookEquiv ({(1, 1), (2, 0), (2, 1)} : Finset (ℕ × ℕ)) (columnBoard (staircaseCols 3)) := by
  have hrf : IsRightFlushedOn 3 ({(1, 1), (2, 0), (2, 1)} : Finset (ℕ × ℕ)) := by decide
  have hnrf : ¬ IsRightFlushedOn 2 (columnBoard [2, 1]) := by
    intro h; have hmem : (1, 1) ∈ columnBoard [2, 1] :=
      h.2 (by decide : (0, 1) ∈ columnBoard [2, 1]) (by omega) (by omega)
    revert hmem; decide
  have heq : RookEquiv ({(1, 1), (2, 0), (2, 1)} : Finset (ℕ × ℕ))
      (columnBoard (staircaseCols 3)) := by
    refine rookEquiv_of_isRightFlushedOn hrf (isRightFlushedOn_staircaseCols 3) fun i hi ↦ ?_
    have hi' : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hi' with rfl | rfl | rfl <;> decide
  exact ⟨hrf, hnrf, heq⟩

end SpecializationsAndWitnesses

end PaperLib.RookBoard

