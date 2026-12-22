module

public import PaperLib.Combinatorics.Young.FerrersGrowthDiagram
public import PaperLib.Combinatorics.Young.FrobeniusSymbol
public import TauCeti.Combinatorics.Young.Addable

/-!
# Ferrers Growth Step Conservation, Boundary Chains, and Staircases

This module develops three foundational bridges on top of
`PaperLib.Combinatorics.Young.FerrersGrowthDiagram` and
`PaperLib.Combinatorics.Young.FrobeniusSymbol`:

1. **Single-square additions (`YoungDiagram.IsSingleSquareAdd`)** and **unconditional cell-count
   conservation** along rectangular and Ferrers boundary growth diagrams
   (`YoungDiagram.card_ferrersGrowthBoundary_succ_of_right`,
   `YoungDiagram.card_ferrersGrowthBoundary_castSucc_of_down`), showing that a boundary step adds
   or removes a single square if and only if the corresponding column or row contains a unique `1`.
2. **North-east and south-east chain characterizations (`YoungDiagram.IsFerrersNEChain`,
   `YoungDiagram.IsFerrersSEChain`)** along Ferrers boundary corners, including the global Ferrers
   characterization `YoungDiagram.exists_isFerrersNEChain_length_iff` and the rectangular-box
   SE-chain characterization `YoungDiagram.exists_isFerrersSEChain_box_length_iff`.
3. **Staircase Ferrers geometry (`YoungDiagram.staircase`)** identifying the alternating
   `(right, down)^n` boundary word (`YoungDiagram.length_ferrersWord_staircase`,
   `YoungDiagram.ferrersWord_staircase_even`, `YoungDiagram.ferrersWord_staircase_odd`) and explicit
   staircase corners.

All results are proved under standard Lean axioms.

## Main declarations

* `YoungDiagram.IsSingleSquareAdd`, `YoungDiagram.isSingleSquareAdd_iff_exists_erase`,
  `YoungDiagram.isSingleSquareAdd_iff_exists_addCell`,
  `YoungDiagram.isSingleSquareAdd_transpose_iff`.
* `YoungDiagram.card_rectGrowth_succ_left`, `YoungDiagram.card_rectGrowth_succ_right`,
  `YoungDiagram.card_ferrersGrowthBoundary_succ_of_right`,
  `YoungDiagram.card_ferrersGrowthBoundary_castSucc_of_down`,
  `YoungDiagram.isSingleSquareAdd_ferrersGrowthBoundary_of_right_iff`,
  `YoungDiagram.ferrersGrowthBoundary_succ_eq_castSucc_of_right_iff`,
  `YoungDiagram.isSingleSquareAdd_ferrersGrowthBoundary_of_down_iff`,
  `YoungDiagram.ferrersGrowthBoundary_succ_eq_castSucc_of_down_iff`.
* `YoungDiagram.IsFerrersNEChain`, `YoungDiagram.IsFerrersSEChain`,
  `YoungDiagram.exists_isRectNEChain_ferrersBoundaryCorner_iff`,
  `YoungDiagram.exists_isRectSEChain_ferrersBoundaryCorner_iff`,
  `YoungDiagram.exists_isFerrersNEChain_length_iff`,
  `YoungDiagram.exists_isFerrersSEChain_box_length_iff`.
* `YoungDiagram.mem_staircase`, `YoungDiagram.rowLen_staircase_eq`,
  `YoungDiagram.colLen_staircase_eq`, `YoungDiagram.transpose_staircase`,
  `YoungDiagram.length_ferrersWord_staircase`, `YoungDiagram.ferrersBoundaryCorners_staircase_even`,
  `YoungDiagram.ferrersBoundaryCorners_staircase_odd`, `YoungDiagram.ferrersWord_staircase_even`,
  `YoungDiagram.ferrersWord_staircase_odd`.

## References

* Sherry H. F. Yan, *Ascent sequences and 3-nonnesting set partitions*, arXiv:1208.1915 (2012)
  (source licensed under CC BY 3.0).
-/

public section

namespace YoungDiagram

section SingleSquareAdd

/-- Single-square addition relation on Young diagrams: `next` contains `prev` and has exactly one
more square than `prev`. -/
def IsSingleSquareAdd (prev next : YoungDiagram) : Prop :=
  prev ≤ next ∧ next.card = prev.card + 1

/-- Definitional characterization of `YoungDiagram.IsSingleSquareAdd`. -/
theorem isSingleSquareAdd_def (prev next : YoungDiagram) :
    IsSingleSquareAdd prev next = (prev ≤ next ∧ next.card = prev.card + 1) := by rfl

/-- Characterization of `YoungDiagram.IsSingleSquareAdd`. -/
@[simp, grind =]
theorem isSingleSquareAdd_iff {prev next : YoungDiagram} :
    IsSingleSquareAdd prev next ↔ prev ≤ next ∧ next.card = prev.card + 1 := Iff.rfl

/-- Containment of Young diagrams from `IsSingleSquareAdd`. -/
theorem IsSingleSquareAdd.le {prev next : YoungDiagram} (h : IsSingleSquareAdd prev next) :
    prev ≤ next := h.1

/-- Cardinality equation from `IsSingleSquareAdd`. -/
theorem IsSingleSquareAdd.card_eq {prev next : YoungDiagram} (h : IsSingleSquareAdd prev next) :
    next.card = prev.card + 1 := h.2

/-- `next` is obtained from `prev` by adding a single square if and only if erasing a corner of
`next` yields `prev`. -/
theorem isSingleSquareAdd_iff_exists_erase {prev next : YoungDiagram} :
    IsSingleSquareAdd prev next ↔ ∃ c, next.IsCorner c ∧ next.erase c = prev := by
  constructor
  · rintro ⟨hle, hcard⟩
    have hsub : prev.cells ⊆ next.cells := hle
    have hcard_cells : next.cells.card = prev.cells.card + 1 := hcard
    have hsdiff_card : (next.cells \ prev.cells).card = 1 := by
      rw [Finset.card_sdiff_of_subset hsub]
      omega
    obtain ⟨c, hc⟩ := Finset.card_eq_one.mp hsdiff_card
    have hc_mem : c ∈ next.cells \ prev.cells := by rw [hc]; simp
    rw [Finset.mem_sdiff, mem_cells, mem_cells] at hc_mem
    have hcorner : next.IsCorner c := by
      refine (isCorner_def _ _).mpr ⟨hc_mem.1, fun hr ↦ ?_, fun hb ↦ ?_⟩
      · have hne : (c.1, c.2 + 1) ≠ c := by simp [Prod.ext_iff]
        have hnot : (c.1, c.2 + 1) ∉ next.cells \ prev.cells := by
          rw [hc, Finset.mem_singleton]; exact hne
        rw [Finset.mem_sdiff, mem_cells, mem_cells] at hnot
        have hmem_prev : (c.1, c.2 + 1) ∈ prev := by tauto
        exact hc_mem.2 (prev.up_left_mem le_rfl (Nat.le_succ _) hmem_prev)
      · have hne : (c.1 + 1, c.2) ≠ c := by simp [Prod.ext_iff]
        have hnot : (c.1 + 1, c.2) ∉ next.cells \ prev.cells := by
          rw [hc, Finset.mem_singleton]; exact hne
        rw [Finset.mem_sdiff, mem_cells, mem_cells] at hnot
        have hmem_prev : (c.1 + 1, c.2) ∈ prev := by tauto
        exact hc_mem.2 (prev.up_left_mem (Nat.le_succ _) le_rfl hmem_prev)
    refine ⟨c, hcorner, YoungDiagram.ext ?_⟩
    ext d
    rw [mem_cells, hcorner.mem_erase_iff]
    constructor
    · rintro ⟨hd_next, hd_ne⟩
      have hnot : d ∉ next.cells \ prev.cells := by rw [hc, Finset.mem_singleton]; exact hd_ne
      rw [Finset.mem_sdiff, mem_cells, mem_cells] at hnot
      tauto
    · intro hd_prev
      exact ⟨hle hd_prev, fun hdc ↦ hc_mem.2 (hdc ▸ hd_prev)⟩
  · rintro ⟨c, hc, rfl⟩
    exact ⟨erase_le _ _, hc.card_erase.symm⟩

/-- Equivalently, `next` is obtained from `prev` by adding a single square if and only if adding an
addable cell to `prev` yields `next`. -/
theorem isSingleSquareAdd_iff_exists_addCell {prev next : YoungDiagram} :
    IsSingleSquareAdd prev next ↔ ∃ c, prev.IsAddable c ∧ prev.addCell c = next := by
  rw [isSingleSquareAdd_iff_exists_erase]
  constructor
  · rintro ⟨c, hc, rfl⟩
    exact ⟨c, hc.isAddable_erase, hc.addCell_erase⟩
  · rintro ⟨c, hc, rfl⟩
    exact ⟨c, hc.isCorner_addCell, hc.erase_addCell⟩

/-- Diagram transposition preserves `IsSingleSquareAdd`. -/
theorem isSingleSquareAdd_transpose_iff {prev next : YoungDiagram} :
    IsSingleSquareAdd prev.transpose next.transpose ↔ IsSingleSquareAdd prev next := by
  simp [isSingleSquareAdd_iff, transpose_le_iff, card_transpose]

/-- Adding a single square forms a vertical strip. -/
theorem IsSingleSquareAdd.isVerticalStrip {prev next : YoungDiagram}
    (h : IsSingleSquareAdd prev next) : next.IsVerticalStrip prev := by
  obtain ⟨c, hc, rfl⟩ := isSingleSquareAdd_iff_exists_erase.mp h
  rw [isVerticalStrip_iff]
  intro i
  rw [hc.rowLen_erase]
  split_ifs <;> omega

/-- Adding a single square forms a horizontal strip (interlacing). -/
theorem IsSingleSquareAdd.interlacedBy {prev next : YoungDiagram}
    (h : IsSingleSquareAdd prev next) : next.InterlacedBy prev := by
  rw [← transpose_transpose next, ← transpose_transpose prev]
  exact isVerticalStrip_iff_interlacedBy_transpose.mp
    (isSingleSquareAdd_transpose_iff.mpr h).isVerticalStrip

/-- If `IsSingleSquareAdd prev next`, there is a unique row where `next` is strictly longer than
`prev`. -/
theorem IsSingleSquareAdd.exists_unique_rowLen_lt {prev next : YoungDiagram}
    (h : IsSingleSquareAdd prev next) : ∃! i : ℕ, prev.rowLen i < next.rowLen i := by
  obtain ⟨c, hc, rfl⟩ := isSingleSquareAdd_iff_exists_erase.mp h
  refine ⟨c.1, ?_, fun i hi ↦ ?_⟩
  · have hmem : 0 < next.rowLen c.1 := by rw [hc.rowLen_eq_snd_add_one]; omega
    change (next.erase c).rowLen c.1 < next.rowLen c.1
    rw [hc.rowLen_erase]
    split_ifs <;> omega
  · change (next.erase c).rowLen i < next.rowLen i at hi
    rw [hc.rowLen_erase] at hi
    split_ifs at hi with hci
    · exact hci.symm
    · exact (lt_irrefl _ hi).elim

/-- If `IsSingleSquareAdd prev next` and `prev.rowLen r < next.rowLen r`, then `next` extends row
`r` by `1` and leaves every other row unchanged. -/
theorem IsSingleSquareAdd.rowLen_eq_add_ite {prev next : YoungDiagram}
    (h : IsSingleSquareAdd prev next) {r : ℕ} (hr : prev.rowLen r < next.rowLen r) (i : ℕ) :
    next.rowLen i = prev.rowLen i + if i = r then 1 else 0 := by
  obtain ⟨c, hc, rfl⟩ := isSingleSquareAdd_iff_exists_erase.mp h
  have hcr : c.1 = r := by
    by_contra hne
    have hrow := hc.rowLen_erase (i := r)
    simp only [hne, ↓reduceIte] at hrow
    omega
  subst hcr
  have hpos : 0 < next.rowLen c.1 := by rw [hc.rowLen_eq_snd_add_one]; omega
  by_cases hi : c.1 = i
  · subst hi
    rw [hc.rowLen_erase]
    simp only [↓reduceIte]
    omega
  · rw [hc.rowLen_erase]
    have hi' : i ≠ c.1 := Ne.symm hi
    simp only [hi, hi', ↓reduceIte, add_zero]

/-- If `next` has one extra square at row `r` compared to `prev`, then
`IsSingleSquareAdd prev next`. -/
theorem isSingleSquareAdd_of_rowLen_eq_add_ite {prev next : YoungDiagram} (r : ℕ)
    (h : ∀ i, next.rowLen i = prev.rowLen i + if i = r then 1 else 0) :
    IsSingleSquareAdd prev next := by
  refine ⟨le_of_forall_rowLen_le fun i ↦ by rw [h i]; omega, ?_⟩
  let N := max (next.colLen 0) (r + 1)
  have hN_next : next.colLen 0 ≤ N := le_max_left _ _
  have hN_prev : prev.colLen 0 ≤ N :=
    (colLen_le_of_le (le_of_forall_rowLen_le fun i ↦ by rw [h i]; omega) 0).trans hN_next
  rw [card_eq_sum_range_rowLen next hN_next, card_eq_sum_range_rowLen prev hN_prev]
  have hsum : ∑ i ∈ Finset.range N, next.rowLen i =
      (∑ i ∈ Finset.range N, prev.rowLen i) + ∑ i ∈ Finset.range N, if i = r then 1 else 0 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ h i
  rw [hsum, Finset.sum_ite_eq']
  split_ifs with hr
  · rfl
  · exact absurd (Finset.mem_range.mpr (by omega)) hr

/-- When `IsSingleSquareAdd prev next` and `prev.rowLen r < next.rowLen r`, `(r, prev.rowLen r)`
is a corner of `next` whose erasure is `prev`. -/
theorem IsSingleSquareAdd.isCorner_of_rowLen_lt {prev next : YoungDiagram}
    (h : IsSingleSquareAdd prev next) {r : ℕ} (hr : prev.rowLen r < next.rowLen r) :
    next.IsCorner (r, prev.rowLen r) ∧ next.erase (r, prev.rowLen r) = prev := by
  obtain ⟨c, hc, h_erase⟩ := isSingleSquareAdd_iff_exists_erase.mp h
  have hcr : c.1 = r := by
    by_contra hne
    have hrow := hc.rowLen_erase (i := r)
    rw [h_erase] at hrow
    simp only [hne, ↓reduceIte] at hrow
    omega
  have hcs : c.2 = prev.rowLen r := by
    have hrow := hc.rowLen_erase (i := r)
    have hlen := hc.rowLen_eq_snd_add_one
    rw [h_erase] at hrow
    simp only [hcr, ↓reduceIte] at hrow
    rw [hcr] at hlen
    omega
  have hc_eq : c = (r, prev.rowLen r) := Prod.ext hcr hcs
  exact ⟨hc_eq ▸ hc, hc_eq ▸ h_erase⟩

/-- When `IsSingleSquareAdd prev next` and `prev.rowLen r < next.rowLen r`, row `r + 1` of `next`
is strictly shorter than row `r` of `next`. -/
theorem IsSingleSquareAdd.rowLen_succ_lt_of_rowLen_lt {prev next : YoungDiagram}
    (h : IsSingleSquareAdd prev next) {r : ℕ} (hr : prev.rowLen r < next.rowLen r) :
    next.rowLen (r + 1) < next.rowLen r := by
  obtain ⟨hc, -⟩ := h.isCorner_of_rowLen_lt hr
  have hnot := hc.below_notMem
  dsimp only at hnot
  rw [mem_iff_lt_rowLen] at hnot
  omega

end SingleSquareAdd

section StepConservation

/-- Unconditional column cell-count conservation for `rectGrowth`: moving right by one column
increases cardinality by the sum of entries in column `x` below height `y`. -/
theorem card_rectGrowth_succ_left {M : ℕ → ℕ → ℕ} (hM : ∀ x y, M x y ≤ 1) (x y : ℕ) :
    (rectGrowth M (x + 1) y).card = (rectGrowth M x y).card + ∑ y' ∈ Finset.range y, M x y' := by
  induction y with
  | zero => simp [rectGrowth_zero_right]
  | succ y ih =>
    have hcard := card_growthForward (M x y) (interlacedBy_rectGrowth hM x y)
      (isVerticalStrip_rectGrowth hM x y)
    rw [← rectGrowth_succ_succ] at hcard
    rw [Finset.sum_range_succ]
    omega

/-- Unconditional row cell-count conservation for `rectGrowth`: moving up by one row increases
cardinality by the sum of entries in row `y` to the left of `x`. -/
theorem card_rectGrowth_succ_right {M : ℕ → ℕ → ℕ} (hM : ∀ x y, M x y ≤ 1) (x y : ℕ) :
    (rectGrowth M x (y + 1)).card = (rectGrowth M x y).card + ∑ x' ∈ Finset.range x, M x' y := by
  induction x with
  | zero => simp [rectGrowth_zero_left]
  | succ x ih =>
    have hcard := card_growthForward (M x y) (interlacedBy_rectGrowth hM x y)
      (isVerticalStrip_rectGrowth hM x y)
    rw [← rectGrowth_succ_succ] at hcard
    rw [Finset.sum_range_succ]
    omega

/-- Along a `.right` step at `i`, the cardinality of the Ferrers boundary growth diagram increases
by the sum of the filling entries in the corresponding column of `F`. -/
theorem card_ferrersGrowthBoundary_succ_of_right {F : YoungDiagram} {M : ℕ → ℕ → ℕ}
    (hM : ∀ x y, M x y ≤ 1) {i : Fin (ferrersWord F).length}
    (hi : (ferrersWord F)[i] = .right) :
    let x := ((ferrersBoundaryCorners F)[i.val]'(Nat.lt_succ_of_lt i.isLt |>.trans_eq
      (by rw [length_ferrersBoundaryCorners, length_ferrersWord]))).1
    (ferrersGrowthBoundary F M i.succ).card =
      (ferrersGrowthBoundary F M i.castSucc).card + ∑ y' ∈ Finset.range (F.colLen x), M x y' := by
  have hr := ferrersStep_right i hi
  dsimp only at hr
  have h1 : (i.castSucc : Fin ((ferrersWord F).length + 1)).val = i.val := rfl
  have h2 : (i.succ : Fin ((ferrersWord F).length + 1)).val = i.val + 1 := rfl
  rw [ferrersGrowthBoundary_apply, ferrersGrowthBoundary_apply]
  simp only [h1, h2, hr.1, ← hr.2]
  exact card_rectGrowth_succ_left hM _ _

/-- Along a `.down` step at `i`, the cardinality of the Ferrers boundary growth diagram decreases by
the sum of the filling entries in the corresponding row of `F`. -/
theorem card_ferrersGrowthBoundary_castSucc_of_down {F : YoungDiagram} {M : ℕ → ℕ → ℕ}
    (hM : ∀ x y, M x y ≤ 1) {i : Fin (ferrersWord F).length}
    (hi : (ferrersWord F)[i] = .down) :
    let y := ((ferrersBoundaryCorners F)[i.val]'(Nat.lt_succ_of_lt i.isLt |>.trans_eq
      (by rw [length_ferrersBoundaryCorners, length_ferrersWord]))).2 - 1
    (ferrersGrowthBoundary F M i.castSucc).card =
      (ferrersGrowthBoundary F M i.succ).card + ∑ x' ∈ Finset.range (F.rowLen y), M x' y := by
  have hd := ferrersStep_down i hi
  dsimp only at hd
  have h1 : (i.castSucc : Fin ((ferrersWord F).length + 1)).val = i.val := rfl
  have h2 : (i.succ : Fin ((ferrersWord F).length + 1)).val = i.val + 1 := rfl
  rw [ferrersGrowthBoundary_apply, ferrersGrowthBoundary_apply]
  simp only [h1, h2, hd.1, ← hd.2.2]
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hd.2.1)
  rw [hk, Nat.succ_sub_one]
  exact card_rectGrowth_succ_right hM _ k

private theorem eq_of_le_of_card_eq {μ ν : YoungDiagram} (hle : μ ≤ ν) (hcard : ν.card = μ.card) :
    ν = μ :=
  YoungDiagram.ext (Finset.eq_of_subset_of_card_le hle hcard.le).symm

/-- Along a `.right` step at `i`, a single square is added if and only if the column below the
step contains exactly one `1`. -/
theorem isSingleSquareAdd_ferrersGrowthBoundary_of_right_iff {F : YoungDiagram} {M : ℕ → ℕ → ℕ}
    (hM : ∀ x y, M x y ≤ 1) {i : Fin (ferrersWord F).length}
    (hi : (ferrersWord F)[i] = .right) :
    let x := ((ferrersBoundaryCorners F)[i.val]'(Nat.lt_succ_of_lt i.isLt |>.trans_eq
      (by rw [length_ferrersBoundaryCorners, length_ferrersWord]))).1
    IsSingleSquareAdd (ferrersGrowthBoundary F M i.castSucc) (ferrersGrowthBoundary F M i.succ) ↔
      ∑ y' ∈ Finset.range (F.colLen x), M x y' = 1 := by
  have hseq := (isFerrersGrowthSeq_iff.mp (isFerrersGrowthSeq_ferrersGrowthBoundary hM)).2.2 i
  rw [hi] at hseq
  have hle : ferrersGrowthBoundary F M i.castSucc ≤ ferrersGrowthBoundary F M i.succ := hseq.le
  have hcard := card_ferrersGrowthBoundary_succ_of_right hM hi
  dsimp only at hcard ⊢
  rw [isSingleSquareAdd_iff]
  exact ⟨fun ⟨_, h⟩ ↦ by omega, fun h ↦ ⟨hle, by omega⟩⟩

/-- Along a `.right` step at `i`, the boundary shape is unchanged if and only if the column below
the step sums to `0`. -/
theorem ferrersGrowthBoundary_succ_eq_castSucc_of_right_iff {F : YoungDiagram} {M : ℕ → ℕ → ℕ}
    (hM : ∀ x y, M x y ≤ 1) {i : Fin (ferrersWord F).length}
    (hi : (ferrersWord F)[i] = .right) :
    let x := ((ferrersBoundaryCorners F)[i.val]'(Nat.lt_succ_of_lt i.isLt |>.trans_eq
      (by rw [length_ferrersBoundaryCorners, length_ferrersWord]))).1
    ferrersGrowthBoundary F M i.succ = ferrersGrowthBoundary F M i.castSucc ↔
      ∑ y' ∈ Finset.range (F.colLen x), M x y' = 0 := by
  have hseq := (isFerrersGrowthSeq_iff.mp (isFerrersGrowthSeq_ferrersGrowthBoundary hM)).2.2 i
  rw [hi] at hseq
  have hle : ferrersGrowthBoundary F M i.castSucc ≤ ferrersGrowthBoundary F M i.succ := hseq.le
  have hcard := card_ferrersGrowthBoundary_succ_of_right hM hi
  dsimp only at hcard ⊢
  constructor
  · intro heq; rw [heq] at hcard; omega
  · intro hsum; exact eq_of_le_of_card_eq hle (by omega)

/-- Along a `.down` step at `i`, a single square is deleted if and only if the row to the left of
the step contains exactly one `1`. -/
theorem isSingleSquareAdd_ferrersGrowthBoundary_of_down_iff {F : YoungDiagram} {M : ℕ → ℕ → ℕ}
    (hM : ∀ x y, M x y ≤ 1) {i : Fin (ferrersWord F).length}
    (hi : (ferrersWord F)[i] = .down) :
    let y := ((ferrersBoundaryCorners F)[i.val]'(Nat.lt_succ_of_lt i.isLt |>.trans_eq
      (by rw [length_ferrersBoundaryCorners, length_ferrersWord]))).2 - 1
    IsSingleSquareAdd (ferrersGrowthBoundary F M i.succ) (ferrersGrowthBoundary F M i.castSucc) ↔
      ∑ x' ∈ Finset.range (F.rowLen y), M x' y = 1 := by
  have hseq := (isFerrersGrowthSeq_iff.mp (isFerrersGrowthSeq_ferrersGrowthBoundary hM)).2.2 i
  rw [hi] at hseq
  have hle : ferrersGrowthBoundary F M i.succ ≤ ferrersGrowthBoundary F M i.castSucc := hseq.le
  have hcard := card_ferrersGrowthBoundary_castSucc_of_down hM hi
  dsimp only at hcard ⊢
  rw [isSingleSquareAdd_iff]
  exact ⟨fun ⟨_, h⟩ ↦ by omega, fun h ↦ ⟨hle, by omega⟩⟩

/-- Along a `.down` step at `i`, the boundary shape is unchanged if and only if the row to the left
of the step sums to `0`. -/
theorem ferrersGrowthBoundary_succ_eq_castSucc_of_down_iff {F : YoungDiagram} {M : ℕ → ℕ → ℕ}
    (hM : ∀ x y, M x y ≤ 1) {i : Fin (ferrersWord F).length}
    (hi : (ferrersWord F)[i] = .down) :
    let y := ((ferrersBoundaryCorners F)[i.val]'(Nat.lt_succ_of_lt i.isLt |>.trans_eq
      (by rw [length_ferrersBoundaryCorners, length_ferrersWord]))).2 - 1
    ferrersGrowthBoundary F M i.succ = ferrersGrowthBoundary F M i.castSucc ↔
      ∑ x' ∈ Finset.range (F.rowLen y), M x' y = 0 := by
  have hseq := (isFerrersGrowthSeq_iff.mp (isFerrersGrowthSeq_ferrersGrowthBoundary hM)).2.2 i
  rw [hi] at hseq
  have hle : ferrersGrowthBoundary F M i.succ ≤ ferrersGrowthBoundary F M i.castSucc := hseq.le
  have hcard := card_ferrersGrowthBoundary_castSucc_of_down hM hi
  dsimp only at hcard ⊢
  constructor
  · intro heq; rw [heq] at hcard; omega
  · intro hsum; exact (eq_of_le_of_card_eq hle (by omega)).symm

end StepConservation

section BoundaryChains

/-- A **north-east chain** (NE-chain) in a `01`-filling `M` of a Ferrers shape `F` is a list of
`1`-cells `(x, y)` inside `F` (`(y, x) ∈ F`) such that each entry is strictly above (`p.2 < q.2`)
and weakly to the right (`p.1 ≤ q.1`) of its predecessor. -/
def IsFerrersNEChain (F : YoungDiagram) (M : ℕ → ℕ → ℕ) (c : List (ℕ × ℕ)) : Prop :=
  (∀ p ∈ c, (p.2, p.1) ∈ F ∧ M p.1 p.2 = 1) ∧ c.IsChain fun p q ↦ p.1 ≤ q.1 ∧ p.2 < q.2

/-- Explicit formula for `YoungDiagram.IsFerrersNEChain`. -/
theorem isFerrersNEChain_def (F : YoungDiagram) (M : ℕ → ℕ → ℕ) (c : List (ℕ × ℕ)) :
    IsFerrersNEChain F M c =
      ((∀ p ∈ c, (p.2, p.1) ∈ F ∧ M p.1 p.2 = 1) ∧
        c.IsChain fun p q ↦ p.1 ≤ q.1 ∧ p.2 < q.2) := by rfl

/-- Characterization of `YoungDiagram.IsFerrersNEChain`. -/
@[simp]
theorem isFerrersNEChain_iff {F : YoungDiagram} {M : ℕ → ℕ → ℕ} {c : List (ℕ × ℕ)} :
    IsFerrersNEChain F M c ↔
      (∀ p ∈ c, (p.2, p.1) ∈ F ∧ M p.1 p.2 = 1) ∧ c.IsChain fun p q ↦ p.1 ≤ q.1 ∧ p.2 < q.2 :=
  Iff.rfl

/-- A **south-east chain** (SE-chain) in a `01`-filling `M` of a Ferrers shape `F` is a list of
`1`-cells `(x, y)` inside `F` (`(y, x) ∈ F`) such that each entry is weakly below (`q.2 ≤ p.2`) and
strictly to the right (`p.1 < q.1`) of its predecessor. -/
def IsFerrersSEChain (F : YoungDiagram) (M : ℕ → ℕ → ℕ) (c : List (ℕ × ℕ)) : Prop :=
  (∀ p ∈ c, (p.2, p.1) ∈ F ∧ M p.1 p.2 = 1) ∧ c.IsChain fun p q ↦ p.1 < q.1 ∧ q.2 ≤ p.2

/-- Explicit formula for `YoungDiagram.IsFerrersSEChain`. -/
theorem isFerrersSEChain_def (F : YoungDiagram) (M : ℕ → ℕ → ℕ) (c : List (ℕ × ℕ)) :
    IsFerrersSEChain F M c =
      ((∀ p ∈ c, (p.2, p.1) ∈ F ∧ M p.1 p.2 = 1) ∧
        c.IsChain fun p q ↦ p.1 < q.1 ∧ q.2 ≤ p.2) := by rfl

/-- Characterization of `YoungDiagram.IsFerrersSEChain`. -/
@[simp]
theorem isFerrersSEChain_iff {F : YoungDiagram} {M : ℕ → ℕ → ℕ} {c : List (ℕ × ℕ)} :
    IsFerrersSEChain F M c ↔
      (∀ p ∈ c, (p.2, p.1) ∈ F ∧ M p.1 p.2 = 1) ∧ c.IsChain fun p q ↦ p.1 < q.1 ∧ q.2 ≤ p.2 :=
  Iff.rfl

/-- At any boundary corner `i` of `F`, the first row length of `ferrersGrowthBoundary F M i`
bounds the lengths of NE-chains in the rectangle strictly south-west of that corner. -/
theorem exists_isRectNEChain_ferrersBoundaryCorner_iff (F : YoungDiagram) {M : ℕ → ℕ → ℕ}
    (hM : ∀ x y, M x y ≤ 1) (i : Fin ((ferrersWord F).length + 1)) (k : ℕ) :
    let p := (ferrersBoundaryCorners F)[i.val]'(i.isLt.trans_eq
      (by rw [length_ferrersBoundaryCorners, length_ferrersWord]))
    (∃ c, IsRectNEChain M p.1 p.2 c ∧ c.length = k) ↔
      k ≤ (ferrersGrowthBoundary F M i).rowLen 0 := by
  rw [ferrersGrowthBoundary_apply]
  exact exists_isRectNEChain_length_iff_le_rowLen_rectGrowth hM _ _ k

/-- At any boundary corner `i` of `F`, the first column height of `ferrersGrowthBoundary F M i`
bounds the lengths of SE-chains in the rectangle strictly south-west of that corner. -/
theorem exists_isRectSEChain_ferrersBoundaryCorner_iff (F : YoungDiagram) {M : ℕ → ℕ → ℕ}
    (hM : ∀ x y, M x y ≤ 1) (i : Fin ((ferrersWord F).length + 1)) (k : ℕ) :
    let p := (ferrersBoundaryCorners F)[i.val]'(i.isLt.trans_eq
      (by rw [length_ferrersBoundaryCorners, length_ferrersWord]))
    (∃ c, IsRectSEChain M p.1 p.2 c ∧ c.length = k) ↔
      k ≤ (ferrersGrowthBoundary F M i).colLen 0 := by
  rw [ferrersGrowthBoundary_apply]
  exact exists_isRectSEChain_length_iff_le_colLen_rectGrowth hM _ _ k

private lemma neChain_le_getLast {c : List (ℕ × ℕ)} (hc : c.IsChain fun p q ↦ p.1 ≤ q.1 ∧ p.2 < q.2)
    (hne : c ≠ []) {u : ℕ × ℕ} (hu : u ∈ c) :
    u.1 ≤ (c.getLast hne).1 ∧ u.2 ≤ (c.getLast hne).2 := by
  induction c generalizing u with
  | nil => contradiction
  | cons a t ih =>
    cases t with
    | nil =>
      simp only [List.mem_singleton] at hu
      subst hu
      exact ⟨le_rfl, le_rfl⟩
    | cons b t' =>
      have ht_ne : b :: t' ≠ [] := List.cons_ne_nil _ _
      have hab : a.1 ≤ b.1 ∧ a.2 < b.2 := (List.isChain_cons_cons.mp hc).1
      have htail : (b :: t').IsChain fun p q ↦ p.1 ≤ q.1 ∧ p.2 < q.2 := hc.tail
      have hlast : (a :: b :: t').getLast hne = (b :: t').getLast ht_ne := rfl
      rw [hlast]
      rcases List.mem_cons.mp hu with rfl | hu'
      · have hbt := ih htail ht_ne List.mem_cons_self
        omega
      · exact ih htail ht_ne hu'

private lemma seChain_le_head_getLast {c : List (ℕ × ℕ)}
    (hc : c.IsChain fun p q ↦ p.1 < q.1 ∧ q.2 ≤ p.2)
    (hne : c ≠ []) {u : ℕ × ℕ} (hu : u ∈ c) :
    u.1 ≤ (c.getLast hne).1 ∧ u.2 ≤ (c.head hne).2 := by
  induction c generalizing u with
  | nil => contradiction
  | cons a t ih =>
    cases t with
    | nil =>
      simp only [List.mem_singleton] at hu
      subst hu
      exact ⟨le_rfl, le_rfl⟩
    | cons b t' =>
      have ht_ne : b :: t' ≠ [] := List.cons_ne_nil _ _
      have hab : a.1 < b.1 ∧ b.2 ≤ a.2 := (List.isChain_cons_cons.mp hc).1
      have htail : (b :: t').IsChain fun p q ↦ p.1 < q.1 ∧ q.2 ≤ p.2 := hc.tail
      have hlast : (a :: b :: t').getLast hne = (b :: t').getLast ht_ne := rfl
      have hhead : (a :: b :: t').head hne = a := rfl
      rw [hlast, hhead]
      rcases List.mem_cons.mp hu with rfl | hu'
      · have hbt := ih htail ht_ne List.mem_cons_self
        change b.1 ≤ ((b :: t').getLast ht_ne).1 ∧ b.2 ≤ b.2 at hbt
        omega
      · have hbt := ih htail ht_ne hu'
        change u.1 ≤ ((b :: t').getLast ht_ne).1 ∧ u.2 ≤ b.2 at hbt
        omega

/-- A Ferrers filling of `F` admits an NE-chain of length `k` if and only if some boundary
growth shape has first row length at least `k`. -/
theorem exists_isFerrersNEChain_length_iff {F : YoungDiagram} {M : ℕ → ℕ → ℕ}
    (hM : IsFerrersFilling F M) (k : ℕ) :
    (∃ c, IsFerrersNEChain F M c ∧ c.length = k) ↔
      ∃ i : Fin ((ferrersWord F).length + 1), k ≤ (ferrersGrowthBoundary F M i).rowLen 0 := by
  constructor
  · rintro ⟨c, hc, rfl⟩
    cases c with
    | nil => exact ⟨0, Nat.zero_le _⟩
    | cons p t =>
      let c' := p :: t
      have hne : c' ≠ [] := List.cons_ne_nil p t
      have hc' : IsFerrersNEChain F M c' := hc
      rw [isFerrersNEChain_iff] at hc'
      have hq := hc'.1 (c'.getLast hne) (List.getLast_mem hne)
      obtain ⟨hmem, hqx, hqy⟩ := exists_ferrersBoundaryCorner_gt_of_mem hq.1
      obtain ⟨hidx, hget⟩ := ferrersBoundaryCorners_getElem_of_mem hmem
      have hlen_eq : (ferrersBoundaryCorners F).length = (ferrersWord F).length + 1 := by
        rw [length_ferrersBoundaryCorners, length_ferrersWord]
      let i : Fin ((ferrersWord F).length + 1) :=
        ⟨F.rowLen (c'.getLast hne).2 + (F.colLen 0 - ((c'.getLast hne).2 + 1)),
          hidx.trans_eq hlen_eq⟩
      refine ⟨i, (exists_isRectNEChain_ferrersBoundaryCorner_iff F hM.le_one i _).mp
        ⟨c', ?_, rfl⟩⟩
      refine (isRectNEChain_iff).mpr ⟨fun u hu ↦ ?_, hc'.2⟩
      have hle := neChain_le_getLast hc'.2 hne hu
      dsimp only [i]
      rw [hget]
      exact ⟨by omega, by omega, (hc'.1 u hu).2⟩
  · rintro ⟨i, hi⟩
    obtain ⟨c, hc, hlen⟩ :=
      (exists_isRectNEChain_ferrersBoundaryCorner_iff F hM.le_one i k).mpr hi
    rw [isRectNEChain_iff] at hc
    refine ⟨c, ?_, hlen⟩
    refine isFerrersNEChain_iff.mpr ⟨fun p hp ↦ ?_, hc.2⟩
    have hmem_corner : (ferrersBoundaryCorners F)[i.val]'(i.isLt.trans_eq
        (by rw [length_ferrersBoundaryCorners, length_ferrersWord])) ∈
        ferrersBoundaryCorners F :=
      List.getElem_mem _
    obtain ⟨hx, hy, hm⟩ := hc.1 p hp
    exact ⟨mem_of_mem_ferrersBoundaryCorners hmem_corner hx hy, hm⟩

/-- A Ferrers filling of `F` admits an SE-chain of length `k` whose bounding box lies inside `F`
if and only if some boundary growth shape has first column height at least `k`. -/
theorem exists_isFerrersSEChain_box_length_iff {F : YoungDiagram} {M : ℕ → ℕ → ℕ}
    (hM : IsFerrersFilling F M) (k : ℕ) :
    (∃ c, IsFerrersSEChain F M c ∧ (∀ p ∈ c, ∀ q ∈ c, (p.2, q.1) ∈ F) ∧ c.length = k) ↔
      ∃ i : Fin ((ferrersWord F).length + 1), k ≤ (ferrersGrowthBoundary F M i).colLen 0 := by
  constructor
  · rintro ⟨c, hc, hbox, rfl⟩
    cases c with
    | nil => exact ⟨0, Nat.zero_le _⟩
    | cons p t =>
      let c' := p :: t
      have hne : c' ≠ [] := List.cons_ne_nil p t
      have hc' : IsFerrersSEChain F M c' := hc
      rw [isFerrersSEChain_iff] at hc'
      have hbox_hl : ((c'.head hne).2, (c'.getLast hne).1) ∈ F :=
        hbox (c'.head hne) (List.head_mem hne) (c'.getLast hne) (List.getLast_mem hne)
      obtain ⟨hmem, hbx, hby⟩ := exists_ferrersBoundaryCorner_gt_of_mem hbox_hl
      obtain ⟨hidx, hget⟩ := ferrersBoundaryCorners_getElem_of_mem hmem
      let i : Fin ((ferrersWord F).length + 1) :=
        ⟨F.rowLen (c'.head hne).2 + (F.colLen 0 - ((c'.head hne).2 + 1)),
          hidx.trans_eq (by rw [length_ferrersBoundaryCorners, length_ferrersWord])⟩
      refine ⟨i, (exists_isRectSEChain_ferrersBoundaryCorner_iff F hM.le_one i _).mp
        ⟨c', ?_, rfl⟩⟩
      refine (isRectSEChain_iff).mpr ⟨fun u hu ↦ ?_, hc'.2⟩
      have hle := seChain_le_head_getLast hc'.2 hne hu
      dsimp only [i]
      rw [hget]
      exact ⟨by omega, by omega, (hc'.1 u hu).2⟩
  · rintro ⟨i, hi⟩
    obtain ⟨c, hc, hlen⟩ :=
      (exists_isRectSEChain_ferrersBoundaryCorner_iff F hM.le_one i k).mpr hi
    rw [isRectSEChain_iff] at hc
    have hmem_corner : (ferrersBoundaryCorners F)[i.val]'(i.isLt.trans_eq
        (by rw [length_ferrersBoundaryCorners, length_ferrersWord])) ∈
        ferrersBoundaryCorners F :=
      List.getElem_mem _
    refine ⟨c, isFerrersSEChain_iff.mpr ⟨fun p hp ↦ ?_, hc.2⟩, fun p hp q hq ↦ ?_, hlen⟩
    · obtain ⟨hx, hy, hm⟩ := hc.1 p hp
      exact ⟨mem_of_mem_ferrersBoundaryCorners hmem_corner hx hy, hm⟩
    · exact mem_of_mem_ferrersBoundaryCorners hmem_corner (hc.1 q hq).1 (hc.1 p hp).2.1

end BoundaryChains

section StaircaseGeometry

/-- Row-length formula for the staircase diagram `staircase n`. -/
theorem rowLen_staircase_eq (n i : ℕ) : (staircase n).rowLen i = n - i := by
  rw [staircase_def, rowLen_shiftedStaircase, zero_add]
  split_ifs with hi
  · rfl
  · omega

/-- Membership characterization for `staircase n`. -/
theorem mem_staircase {n : ℕ} {c : ℕ × ℕ} : c ∈ staircase n ↔ c.1 + c.2 < n := by
  rw [mem_iff_lt_rowLen, rowLen_staircase_eq]
  omega

/-- Column-height formula for `staircase n`. -/
theorem colLen_staircase_eq (n j : ℕ) : (staircase n).colLen j = n - j := by
  rw [← rowLen_transpose]
  have htr : (staircase n).transpose = staircase n := by
    ext ⟨i, k⟩
    simp [mem_staircase, Nat.add_comm]
  rw [htr, rowLen_staircase_eq]

/-- `staircase n` is symmetric under transposition. -/
theorem transpose_staircase (n : ℕ) : (staircase n).transpose = staircase n := by
  ext ⟨i, j⟩
  simp [mem_staircase, Nat.add_comm]

/-- The boundary word of `staircase n` has length `2 * n`. -/
theorem length_ferrersWord_staircase (n : ℕ) : (ferrersWord (staircase n)).length = 2 * n := by
  rw [length_ferrersWord, colLen_zero_staircase, rowLen_staircase_eq, Nat.sub_zero]
  omega

/-- Even-indexed boundary corners of `staircase n` lie on the main diagonal `x + y = n`. -/
theorem ferrersBoundaryCorners_staircase_even (n k : ℕ) (hk : k ≤ n) :
    (ferrersBoundaryCorners (staircase n))[2 * k]'(by
      rw [length_ferrersBoundaryCorners, colLen_zero_staircase, rowLen_staircase_eq]
      omega) = (k, n - k) := by
  have hmem : (k, n - k) ∈ ferrersBoundaryCorners (staircase n) := by
    rw [mem_ferrersBoundaryCorners_iff]
    refine ⟨by rw [colLen_zero_staircase]; omega, by rw [rowLen_staircase_eq]; omega,
      by rw [rowLen_staircase_eq]; omega, fun hnk ↦ by rw [rowLen_staircase_eq]; omega⟩
  obtain ⟨hidx, hget⟩ := ferrersBoundaryCorners_getElem_of_mem hmem
  have heq : k + ((staircase n).colLen 0 - (n - k)) = 2 * k := by
    rw [colLen_zero_staircase]; omega
  convert hget using 2
  exact heq.symm

/-- Odd-indexed boundary corners of `staircase n` lie at `(k + 1, n - k)`. -/
theorem ferrersBoundaryCorners_staircase_odd (n k : ℕ) (hk : k < n) :
    (ferrersBoundaryCorners (staircase n))[2 * k + 1]'(by
      rw [length_ferrersBoundaryCorners, colLen_zero_staircase, rowLen_staircase_eq]
      omega) = (k + 1, n - k) := by
  have hmem : (k + 1, n - k) ∈ ferrersBoundaryCorners (staircase n) := by
    rw [mem_ferrersBoundaryCorners_iff]
    refine ⟨by rw [colLen_zero_staircase]; omega, by rw [rowLen_staircase_eq]; omega,
      by rw [rowLen_staircase_eq]; omega, fun hnk ↦ by rw [rowLen_staircase_eq]; omega⟩
  obtain ⟨hidx, hget⟩ := ferrersBoundaryCorners_getElem_of_mem hmem
  have heq : k + 1 + ((staircase n).colLen 0 - (n - k)) = 2 * k + 1 := by
    rw [colLen_zero_staircase]; omega
  convert hget using 2
  exact heq.symm

/-- Even-indexed boundary steps of `staircase n` move `.right`. -/
theorem ferrersWord_staircase_even (n k : ℕ) (hk : k < n) :
    (ferrersWord (staircase n))[2 * k]'(by rw [length_ferrersWord_staircase]; omega) = .right := by
  let i : Fin (ferrersWord (staircase n)).length :=
    ⟨2 * k, by rw [length_ferrersWord_staircase]; omega⟩
  change (ferrersWord (staircase n))[i] = .right
  cases h : (ferrersWord (staircase n))[i]
  · exfalso
    have hd := (ferrersStep_down i h).2.2
    dsimp only [i] at hd
    rw [ferrersBoundaryCorners_staircase_even n k hk.le, rowLen_staircase_eq] at hd
    dsimp only at hd
    omega
  · rfl

/-- Odd-indexed boundary steps of `staircase n` move `.down`. -/
theorem ferrersWord_staircase_odd (n k : ℕ) (hk : k < n) :
    (ferrersWord (staircase n))[2 * k + 1]'(by
      rw [length_ferrersWord_staircase]; omega) = .down := by
  let i : Fin (ferrersWord (staircase n)).length :=
    ⟨2 * k + 1, by rw [length_ferrersWord_staircase]; omega⟩
  change (ferrersWord (staircase n))[i] = .down
  cases h : (ferrersWord (staircase n))[i]
  · rfl
  · exfalso
    have hr := (ferrersStep_right i h).1
    dsimp only [i] at hr
    rw [ferrersBoundaryCorners_staircase_odd n k hk] at hr
    have hr2 : (ferrersBoundaryCorners (staircase n))[2 * (k + 1)]'(by
        rw [length_ferrersBoundaryCorners, colLen_zero_staircase, rowLen_staircase_eq]; omega) =
        (k + 2, n - k) := by
      convert hr using 2
    rw [ferrersBoundaryCorners_staircase_even n (k + 1) hk] at hr2
    have hfst := congrArg Prod.fst hr2
    dsimp only at hfst
    omega

/-- Concrete non-vacuity witness on `staircase 3`: filling cells `(0, 0)` and `(0, 1)` in column
`0` makes `ferrersGrowthBoundary (staircase 3) M 1` jump by `2` squares in a single `.right` step
(showing that a general `01`-filling can add more than one square in one boundary step). -/
theorem ferrersGrowthBoundary_staircase_column_sum_witness :
    let M : ℕ → ℕ → ℕ := fun x y ↦ if x = 0 ∧ y < 2 then 1 else 0
    IsFerrersFilling (staircase 3) M ∧
      (ferrersGrowthBoundary (staircase 3) M 1).card =
        (ferrersGrowthBoundary (staircase 3) M 0).card + 2 := by
  intro M
  have hM : IsFerrersFilling (staircase 3) M := by
    rw [isFerrersFilling_iff]
    refine ⟨fun x y ↦ ?_, fun x y h ↦ ?_, fun x y hnot ↦ ?_⟩
    · dsimp only [M]; split_ifs <;> omega
    · dsimp only [M] at h; split_ifs at h with hxy
      exact mem_staircase.mpr (by omega)
    · dsimp only [M]; split_ifs with hxy
      · exfalso; exact hnot (mem_staircase.mpr (by omega))
      · rfl
  refine ⟨hM, ?_⟩
  have hr := ferrersWord_staircase_even 3 0 (by omega)
  let i : Fin (ferrersWord (staircase 3)).length :=
    ⟨0, by rw [length_ferrersWord_staircase]; omega⟩
  have hc := card_ferrersGrowthBoundary_succ_of_right hM.le_one (i := i) hr
  have h0_eq : ((ferrersBoundaryCorners (staircase 3))[0]'(by
      rw [length_ferrersBoundaryCorners, colLen_zero_staircase, rowLen_staircase_eq]
      omega)) = (0, 3) := by
    exact ferrersBoundaryCorners_staircase_even 3 0 (Nat.zero_le 3)
  have hcast : i.castSucc = (0 : Fin ((ferrersWord (staircase 3)).length + 1)) := by ext; rfl
  have hsucc : i.succ = (1 : Fin ((ferrersWord (staircase 3)).length + 1)) := by
    ext
    change 1 = 1 % ((ferrersWord (staircase 3)).length + 1)
    rw [length_ferrersWord_staircase]
  dsimp only [i] at hc
  rw [h0_eq, colLen_staircase_eq, Nat.sub_zero] at hc
  have hsum : ∑ y' ∈ Finset.range 3, M 0 y' = 2 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp [M]
  rw [hsum] at hc
  rw [← hcast, ← hsucc]
  exact hc

end StaircaseGeometry

end YoungDiagram
