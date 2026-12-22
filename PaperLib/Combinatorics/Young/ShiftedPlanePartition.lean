module

public import PaperLib.Combinatorics.Young.NearBalanced

/-!
# Shifted Young Diagrams, Column-Strict, Class-`k`, and Row-Strict Shifted Plane Partitions

Shifted Young diagrams of strict partitions (`ShiftedYoungDiagram`), column-strict shifted plane
partitions (`ColumnStrictShiftedPP`), class-`k` CSSPPs (`IsClassCSSPP`), row-strict shifted plane
partitions (`RowStrictShiftedPP`), and their bounded finite-type table equivalences (`BoundedCSSPP`,
`BoundedClassCSSPP`, `BoundedRSSPP`) following Fischer–Konvalinka.

## Main declarations

- `ShiftedYoungDiagram`: shifted Young diagrams of strict partitions (`SetLike`, `PartialOrder`,
  `OrderBot`, `mem_iff`, `numRows`, `rowLen`, `colLen`, `mem_iff_lt_colLen`, `card`,
  `ofRowLensFin`).
- `ColumnStrictShiftedPP`: column-strict shifted plane partitions, `IsBounded`, `IsClassCSSPP`,
  `IsDescendingPP`, `infinite_isBounded_one`.
- `BoundedCSSPP`, `BoundedClassCSSPP`: bounded CSSPP and class-`k` CSSPP types with constructive
  `DecidableEq` and `Fintype` instances via `BoundedCSSPP.equivTable`.
- `RowStrictShiftedPP`, `BoundedRSSPP`: row-strict shifted plane partitions and their bounded
  `Fintype` table equivalence `BoundedRSSPP.equivTable`.
-/

public section

/-! ### Shifted Young diagrams of strict partitions -/

/-- The **shifted Young diagram** associated to a strict partition `μ` (`μ.IsStrictPartition`),
whose cells are the grid points `(i, j) ∈ ℕ × ℕ` with `i ≤ j` and `j < i + μ.rowLen i`. -/
@[ext]
structure ShiftedYoungDiagram where
  /-- Underlying unshifted Young diagram `shape : YoungDiagram`. -/
  shape : YoungDiagram
  /-- Strict decrease of the positive row lengths of `shape`. -/
  isStrictPartition : shape.IsStrictPartition

namespace ShiftedYoungDiagram

/-- Canonical equivalence between `ShiftedYoungDiagram` and
`{μ : YoungDiagram // μ.IsStrictPartition}`. -/
def equivStrictPartition : ShiftedYoungDiagram ≃ {μ : YoungDiagram // μ.IsStrictPartition} where
  toFun S := ⟨S.shape, S.isStrictPartition⟩
  invFun μ := ⟨μ.val, μ.property⟩
  left_inv S := by cases S; rfl
  right_inv μ := by cases μ; rfl

@[simp, grind =] theorem coe_equivStrictPartition_apply (S : ShiftedYoungDiagram) :
    (equivStrictPartition S).val = S.shape := (rfl)

@[simp, grind =] theorem equivStrictPartition_symm_shape
    (μ : {μ : YoungDiagram // μ.IsStrictPartition}) :
    (equivStrictPartition.symm μ).shape = μ.val := (rfl)

/-- Embedding `(i, k) ↦ (i, i + k)` shifting each row `i` rightward by `i` columns. -/
def shiftCellEmb : (ℕ × ℕ) ↪ (ℕ × ℕ) :=
  ⟨fun c ↦ (c.1, c.1 + c.2), fun ⟨_, _⟩ ⟨_, _⟩ h ↦
    Prod.ext (Prod.mk.inj h).1 (Nat.add_left_cancel ((Prod.mk.inj h).1 ▸ (Prod.mk.inj h).2))⟩

@[simp] theorem shiftCellEmb_apply (c : ℕ × ℕ) : shiftCellEmb c = (c.1, c.1 + c.2) := (rfl)

/-- Finite set of shifted cells `(i, i + k)` for `(i, k) ∈ S.shape`. -/
def cells (S : ShiftedYoungDiagram) : Finset (ℕ × ℕ) := S.shape.cells.map shiftCellEmb

theorem cells_def (S : ShiftedYoungDiagram) : S.cells = S.shape.cells.map shiftCellEmb := (rfl)

/-- `SetLike` membership of grid coordinates `(i, j) ∈ ℕ × ℕ` in a `ShiftedYoungDiagram`. -/
instance instSetLike : SetLike ShiftedYoungDiagram (ℕ × ℕ) where
  coe S := (S.cells : Set (ℕ × ℕ))
  coe_injective S₁ S₂ h := by
    have hc : S₁.cells = S₂.cells := Finset.coe_inj.mp h; rw [cells_def, cells_def] at hc
    exact ShiftedYoungDiagram.ext (YoungDiagram.ext (Finset.map_injective shiftCellEmb hc))

/-- Inclusion partial order on `ShiftedYoungDiagram` induced by `SetLike`. -/
instance instPartialOrder : PartialOrder ShiftedYoungDiagram := .ofSetLike ShiftedYoungDiagram

/-- Empty shifted Young diagram `⊥`. -/
instance instOrderBot : OrderBot ShiftedYoungDiagram where
  bot := ⟨⊥, YoungDiagram.isStrictPartition_bot⟩
  bot_le _ _ hx := by
    change _ ∈ (⟨⊥, YoungDiagram.isStrictPartition_bot⟩ : ShiftedYoungDiagram).cells at hx
    simp [cells_def] at hx

@[simp] theorem shape_bot : (⊥ : ShiftedYoungDiagram).shape = ⊥ := (rfl)

@[simp] theorem cells_bot : (⊥ : ShiftedYoungDiagram).cells = ∅ := by simp [cells_def]

@[simp] theorem notMem_bot (c : ℕ × ℕ) : c ∉ (⊥ : ShiftedYoungDiagram) := by
  change c ∉ (⊥ : ShiftedYoungDiagram).cells; simp

/-- `ShiftedYoungDiagram` is inhabited by `⊥`. -/
instance instInhabited : Inhabited ShiftedYoungDiagram := ⟨⊥⟩

@[simp, grind =] theorem mem_cells {S : ShiftedYoungDiagram} {c : ℕ × ℕ} :
    c ∈ S.cells ↔ c ∈ S := Finset.mem_coe.symm

/-- Constructive decidability of cell membership in a `ShiftedYoungDiagram`. -/
instance decidableMem (S : ShiftedYoungDiagram) (c : ℕ × ℕ) : Decidable (c ∈ S) :=
  decidable_of_iff (c ∈ S.cells) mem_cells

/-- Membership characterization for `ShiftedYoungDiagram`: `(i, j) ∈ S` iff `i ≤ j` and
`j < i + S.shape.rowLen i`. -/
@[simp, grind =] theorem mem_iff {S : ShiftedYoungDiagram} {i j : ℕ} :
    (i, j) ∈ S ↔ i ≤ j ∧ j < i + S.shape.rowLen i := by
  rw [← mem_cells, cells_def, Finset.mem_map]
  refine ⟨fun ⟨⟨r, k⟩, hrk, heq⟩ ↦ ?_, fun ⟨hij, hj⟩ ↦ ?_⟩
  · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
    rw [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen] at hrk
    exact ⟨Nat.le_add_right r k, Nat.add_lt_add_left hrk r⟩
  · refine ⟨(i, j - i), ?_, Prod.ext rfl (Nat.add_sub_of_le hij)⟩
    rw [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen]; omega

/-- Up-left closure within the shifted region `{(i, j) | i ≤ j}`: if `i₁ ≤ i₂`, `i₁ ≤ j₁ ≤ j₂`,
and `(i₂, j₂) ∈ S`, then `(i₁, j₁) ∈ S`. -/
theorem up_left_mem (S : ShiftedYoungDiagram) {i₁ i₂ j₁ j₂ : ℕ}
    (hi : i₁ ≤ i₂) (hdiag : i₁ ≤ j₁) (hj : j₁ ≤ j₂) (hmem : (i₂, j₂) ∈ S) : (i₁, j₁) ∈ S := by
  rcases mem_iff.mp hmem with ⟨_, hj₂_lt⟩
  have hbound := S.isStrictPartition.add_rowLen_le_of_le hi (by omega : 0 < S.shape.rowLen i₂)
  exact mem_iff.mpr ⟨hdiag, by omega⟩

/-- Number of non-empty rows of `S`. -/
def numRows (S : ShiftedYoungDiagram) : ℕ := S.shape.colLen 0

theorem numRows_def (S : ShiftedYoungDiagram) : S.numRows = S.shape.colLen 0 := (rfl)

@[simp] theorem numRows_bot : (⊥ : ShiftedYoungDiagram).numRows = 0 := by
  rw [numRows_def, shape_bot, YoungDiagram.colLen_bot]

/-- Number of cells in row `i` of `S`. -/
def rowLen (S : ShiftedYoungDiagram) (i : ℕ) : ℕ := S.shape.rowLen i

theorem rowLen_def (S : ShiftedYoungDiagram) (i : ℕ) : S.rowLen i = S.shape.rowLen i := (rfl)

@[simp] theorem rowLen_bot (i : ℕ) : (⊥ : ShiftedYoungDiagram).rowLen i = 0 := by
  rw [rowLen_def, shape_bot, YoungDiagram.rowLen_bot]

theorem mem_iff_lt_add_rowLen {S : ShiftedYoungDiagram} {i j : ℕ} :
    (i, j) ∈ S ↔ i ≤ j ∧ j < i + S.rowLen i := mem_iff

theorem diag_mem_iff_lt_numRows {S : ShiftedYoungDiagram} {i : ℕ} :
    (i, i) ∈ S ↔ i < S.numRows := by
  rw [mem_iff, numRows_def, ← YoungDiagram.mem_iff_lt_colLen, YoungDiagram.mem_iff_lt_rowLen]; omega

theorem diag_mem_iff_rowLen_pos {S : ShiftedYoungDiagram} {i : ℕ} :
    (i, i) ∈ S ↔ 0 < S.rowLen i := by rw [mem_iff_lt_add_rowLen]; omega

theorem rowLen_pos_iff_lt_numRows {S : ShiftedYoungDiagram} {i : ℕ} :
    0 < S.rowLen i ↔ i < S.numRows := by rw [← diag_mem_iff_rowLen_pos, diag_mem_iff_lt_numRows]

theorem rowLen_eq_zero_of_numRows_le {S : ShiftedYoungDiagram} {i : ℕ} (hi : S.numRows ≤ i) :
    S.rowLen i = 0 := YoungDiagram.rowLen_eq_zero_iff.mpr hi

theorem rowLen_strictAnti {S : ShiftedYoungDiagram} {i₁ i₂ : ℕ} (hi : i₁ < i₂)
    (hpos : 0 < S.rowLen i₁) : S.rowLen i₂ < S.rowLen i₁ :=
  YoungDiagram.isStrictPartition_iff.mp S.isStrictPartition i₁ i₂ hi hpos

theorem rowLen_anti (S : ShiftedYoungDiagram) {i₁ i₂ : ℕ} (hi : i₁ ≤ i₂) :
    S.rowLen i₂ ≤ S.rowLen i₁ := S.shape.rowLen_anti i₁ i₂ hi

theorem rowLen_eq_card_filter (S : ShiftedYoungDiagram) (i : ℕ) :
    S.rowLen i = (S.cells.filter fun c ↦ c.1 = i).card := by
  rw [rowLen_def, S.shape.rowLen_eq_card, YoungDiagram.row]
  refine Finset.card_bij (fun c _ ↦ (c.1, c.1 + c.2))
    (fun c hc ↦ Finset.mem_filter.mpr ⟨Finset.mem_map.mpr ⟨c, (Finset.mem_filter.mp hc).1, rfl⟩,
      (Finset.mem_filter.mp hc).2⟩)
    (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h ↦ Prod.ext (Prod.mk.inj h).1
      (Nat.add_left_cancel ((Prod.mk.inj h).1 ▸ (Prod.mk.inj h).2)))
    fun ⟨r, j⟩ hrj ↦ by
      rcases Finset.mem_filter.mp hrj with ⟨hmem, rfl⟩
      rcases mem_iff.mp (mem_cells.mp hmem) with ⟨hrj_le, hj_lt⟩
      refine ⟨(r, j - r), Finset.mem_filter.mpr ⟨?_, rfl⟩, Prod.ext rfl (Nat.add_sub_of_le hrj_le)⟩
      rw [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen]; omega

/-- Number of cells in column `j` of `S`. -/
def colLen (S : ShiftedYoungDiagram) (j : ℕ) : ℕ := (S.cells.filter fun c ↦ c.2 = j).card

theorem colLen_def (S : ShiftedYoungDiagram) (j : ℕ) :
    S.colLen j = (S.cells.filter fun c ↦ c.2 = j).card := (rfl)

@[simp] theorem colLen_bot (j : ℕ) : (⊥ : ShiftedYoungDiagram).colLen j = 0 := by
  rw [colLen_def, cells_bot, Finset.filter_empty, Finset.card_empty]

/-- Because `S` is downward-closed in the row index within each column, the cells of `S` in column
`j` are exact initial segments `{0, …, colLen j - 1} × {j}`. -/
theorem mem_iff_lt_colLen {S : ShiftedYoungDiagram} {i j : ℕ} :
    (i, j) ∈ S ↔ i < S.colLen j := by
  let C := (Finset.range (j + 1)).filter fun r ↦ (r, j) ∈ S
  have hcard : S.colLen j = C.card := by
    rw [colLen_def]
    refine Finset.card_bij (fun c _ ↦ c.1) (fun c hc ↦ ?_) (fun c₁ hc₁ c₂ hc₂ h ↦ ?_) fun r hr ↦ ?_
    · rcases Finset.mem_filter.mp hc with ⟨hmem, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
        (Nat.lt_succ_of_le (mem_iff.mp (mem_cells.mp hmem)).1), mem_cells.mp hmem⟩
    · exact Prod.ext h ((Finset.mem_filter.mp hc₁).2.trans (Finset.mem_filter.mp hc₂).2.symm)
    · exact ⟨(r, j), Finset.mem_filter.mpr ⟨mem_cells.mpr (Finset.mem_filter.mp hr).2, rfl⟩, rfl⟩
  have hC : C = Finset.range (S.colLen j) := by
    rw [hcard]; refine Finset.eq_of_subset_of_card_le (fun r hr ↦ ?_) (by rw [Finset.card_range])
    rw [Finset.mem_range]; by_contra hge
    have hsub : Finset.range (r + 1) ⊆ C := fun k hk ↦ by
      have hkr := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rcases Finset.mem_filter.mp hr with ⟨hr_lt, hmem_r⟩
      have hkj : k ≤ j := hkr.trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr_lt))
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hkj),
        S.up_left_mem hkr hkj le_rfl hmem_r⟩
    have := Finset.card_le_card hsub; rw [Finset.card_range] at this; omega
  have hm := Finset.ext_iff.mp hC i; simp only [C, Finset.mem_filter, Finset.mem_range] at hm
  rw [← hm]; exact ⟨fun hmem ↦ ⟨Nat.lt_succ_of_le (mem_iff.mp hmem).1, hmem⟩, And.right⟩

theorem colLen_le_succ (S : ShiftedYoungDiagram) (j : ℕ) : S.colLen j ≤ j + 1 := by
  rcases Nat.eq_zero_or_pos (S.colLen j) with h0 | hpos; · omega
  have := (mem_iff.mp (mem_iff_lt_colLen.mpr (Nat.sub_lt hpos Nat.one_pos))).1; omega

/-- Total number of cells `|S|` of a `ShiftedYoungDiagram`. -/
def card (S : ShiftedYoungDiagram) : ℕ := S.cells.card

theorem card_def (S : ShiftedYoungDiagram) : S.card = S.cells.card := (rfl)

@[simp] theorem card_eq_shape_card (S : ShiftedYoungDiagram) : S.card = S.shape.card := by
  rw [card_def, cells_def, Finset.card_map]

theorem card_bot : (⊥ : ShiftedYoungDiagram).card = 0 := by
  rw [card_def, cells_bot, Finset.card_empty]

theorem le_iff_shape_le {S₁ S₂ : ShiftedYoungDiagram} : S₁ ≤ S₂ ↔ S₁.shape ≤ S₂.shape := by
  refine ⟨fun h ⟨i, k⟩ hik ↦ ?_, fun h ⟨i, j⟩ hij ↦ ?_⟩
  · have hmem₂ : (i, i + k) ∈ S₂ := h (mem_iff.mpr ⟨Nat.le_add_right i k,
      Nat.add_lt_add_left (YoungDiagram.mem_iff_lt_rowLen.mp hik) i⟩)
    exact YoungDiagram.mem_iff_lt_rowLen.mpr (Nat.lt_of_add_lt_add_left (mem_iff.mp hmem₂).2)
  · rcases mem_iff.mp hij with ⟨hij_le, hj_lt⟩
    have hik₂ := YoungDiagram.mem_iff_lt_rowLen.mp
      (h (YoungDiagram.mem_iff_lt_rowLen.mpr (by omega : j - i < S₁.shape.rowLen i)))
    exact mem_iff.mpr ⟨hij_le, by omega⟩

theorem rowLen_injective : Function.Injective rowLen := fun _ _ h ↦
  ShiftedYoungDiagram.ext (YoungDiagram.rowLen_injective h)

/-- Construct a `ShiftedYoungDiagram` from row lengths `f : Fin m → ℕ` whose positive entries
strictly decrease. -/
def ofRowLensFin {m : ℕ} (f : Fin m → ℕ) (hf_anti : Antitone f)
    (hf_strict : ∀ i j : Fin m, i < j → 0 < f i → f j < f i) : ShiftedYoungDiagram where
  shape := YoungDiagram.ofRowLensFin f hf_anti
  isStrictPartition := YoungDiagram.isStrictPartition_iff_rowLen_succ_lt.mpr fun i hi ↦ by
    by_cases him : i < m
    · rw [YoungDiagram.rowLen_ofRowLensFin f hf_anti ⟨i, him⟩] at hi ⊢
      by_cases hi1 : i + 1 < m
      · rw [YoungDiagram.rowLen_ofRowLensFin f hf_anti ⟨i + 1, hi1⟩]
        exact hf_strict ⟨i, him⟩ ⟨i + 1, hi1⟩ (Nat.lt_succ_self i) hi
      · rw [YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le f hf_anti (not_lt.mp hi1)]; exact hi
    · rw [YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le f hf_anti (not_lt.mp him)] at hi; omega

@[simp] theorem rowLen_ofRowLensFin {m : ℕ} (f : Fin m → ℕ) (hf_anti : Antitone f)
    (hf_strict : ∀ i j : Fin m, i < j → 0 < f i → f j < f i) (i : Fin m) :
    (ofRowLensFin f hf_anti hf_strict).rowLen i.val = f i :=
  YoungDiagram.rowLen_ofRowLensFin f hf_anti i

@[simp] theorem rowLen_ofRowLensFin_eq_zero_of_le {m : ℕ} (f : Fin m → ℕ) (hf_anti : Antitone f)
    (hf_strict : ∀ i j : Fin m, i < j → 0 < f i → f j < f i) {i : ℕ} (hi : m ≤ i) :
    (ofRowLensFin f hf_anti hf_strict).rowLen i = 0 :=
  YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le f hf_anti hi

/-- Single-cell shifted Young diagram `{(0, 0)}` of shape `(1)`. -/
def singleCell : ShiftedYoungDiagram :=
  ofRowLensFin (m := 1) ![1] (Subsingleton.antitone _) (fun i j hij _ ↦ absurd hij (by simp))

theorem singleCell_rowLen_zero : singleCell.rowLen 0 = 1 :=
  rowLen_ofRowLensFin (m := 1) ![1] _ _ 0

theorem singleCell_numRows : singleCell.numRows = 1 := by
  apply le_antisymm (YoungDiagram.colLen_zero_ofRowLensFin_le _ _)
  exact Nat.succ_le_of_lt (rowLen_pos_iff_lt_numRows.mp (by rw [singleCell_rowLen_zero]; omega))

theorem card_singleCell : singleCell.card = 1 := by
  rw [card_eq_shape_card, singleCell, ofRowLensFin, YoungDiagram.card_ofRowLensFin]; simp

/-- `ShiftedYoungDiagram` is nontrivial (`⊥ ≠ singleCell`). -/
instance instNontrivial : Nontrivial ShiftedYoungDiagram :=
  ⟨⟨⊥, singleCell, fun h ↦ by
    have hc := congrArg card h; rw [card_bot, card_singleCell] at hc; omega⟩⟩

end ShiftedYoungDiagram

/-! ### Column-strict shifted plane partitions, class-`k` CSSPPs, and descending plane partitions -/

/-- A **column-strict shifted plane partition** (`ColumnStrictShiftedPP`, or CSSPP) is a filling of
a `ShiftedYoungDiagram` by positive integers (`0 < entry i j` for `(i, j) ∈ shape`, vanishing
outside `shape` for extensionality) that decreases weakly along each row and strictly down each
column. -/
@[ext]
structure ColumnStrictShiftedPP where
  /-- Underlying shifted Young diagram `shape : ShiftedYoungDiagram`. -/
  shape : ShiftedYoungDiagram
  /-- Entry function `ℕ → ℕ → ℕ`, vanishing outside `shape`. -/
  entry : ℕ → ℕ → ℕ
  /-- Every cell inside `shape` carries a positive integer entry. -/
  entry_pos' : ∀ ⦃i j : ℕ⦄, (i, j) ∈ shape → 0 < entry i j
  /-- Entries decrease weakly from left to right along each row. -/
  row_weak' : ∀ ⦃i j₁ j₂ : ℕ⦄, i ≤ j₁ → j₁ < j₂ → (i, j₂) ∈ shape → entry i j₂ ≤ entry i j₁
  /-- Entries decrease strictly from top to bottom down each column. -/
  col_strict' : ∀ ⦃i₁ i₂ j : ℕ⦄, i₁ < i₂ → (i₂, j) ∈ shape → entry i₂ j < entry i₁ j
  /-- Entries vanish outside `shape`. -/
  zeros' : ∀ ⦃i j : ℕ⦄, (i, j) ∉ shape → entry i j = 0

namespace ColumnStrictShiftedPP

/-- Empty CSSPP `empty` on `⊥ : ShiftedYoungDiagram`. -/
def empty : ColumnStrictShiftedPP :=
  ⟨⊥, fun _ _ ↦ 0, fun _ _ h ↦ absurd h (ShiftedYoungDiagram.notMem_bot _),
    fun _ _ _ _ _ h ↦ absurd h (ShiftedYoungDiagram.notMem_bot _),
    fun _ _ _ _ h ↦ absurd h (ShiftedYoungDiagram.notMem_bot _), fun _ _ _ ↦ rfl⟩

/-- `ColumnStrictShiftedPP` is inhabited by `empty`. -/
instance instInhabited : Inhabited ColumnStrictShiftedPP := ⟨empty⟩

@[simp] theorem empty_shape : empty.shape = ⊥ := (rfl)

@[simp] theorem empty_entry (i j : ℕ) : empty.entry i j = 0 := (rfl)

theorem entry_pos (P : ColumnStrictShiftedPP) {i j : ℕ} (h : (i, j) ∈ P.shape) :
    0 < P.entry i j := P.entry_pos' h

theorem zeros (P : ColumnStrictShiftedPP) {i j : ℕ} (h : (i, j) ∉ P.shape) :
    P.entry i j = 0 := P.zeros' h

@[simp, grind =] theorem entry_pos_iff {P : ColumnStrictShiftedPP} {i j : ℕ} :
    0 < P.entry i j ↔ (i, j) ∈ P.shape :=
  ⟨fun hpos ↦ by by_contra hnot; rw [P.zeros hnot] at hpos; omega, P.entry_pos⟩

@[simp] theorem entry_eq_zero_iff {P : ColumnStrictShiftedPP} {i j : ℕ} :
    P.entry i j = 0 ↔ (i, j) ∉ P.shape :=
  ⟨fun h0 hmem ↦ by have := P.entry_pos hmem; omega, P.zeros⟩

/-- Two CSSPPs are equal if and only if they have the same entry function everywhere. -/
theorem ext_entry {P₁ P₂ : ColumnStrictShiftedPP} (h : ∀ i j, P₁.entry i j = P₂.entry i j) :
    P₁ = P₂ :=
  ColumnStrictShiftedPP.ext
    (SetLike.ext fun ⟨i, j⟩ ↦ by rw [← entry_pos_iff, ← entry_pos_iff, h i j])
    (funext fun i ↦ funext (h i))

theorem row_weak (P : ColumnStrictShiftedPP) {i j₁ j₂ : ℕ} (hi : i ≤ j₁) (hj : j₁ ≤ j₂)
    (hmem : (i, j₂) ∈ P.shape) : P.entry i j₂ ≤ P.entry i j₁ :=
  (eq_or_lt_of_le hj).elim (fun h ↦ h ▸ le_rfl) fun hlt ↦ P.row_weak' hi hlt hmem

theorem col_strict (P : ColumnStrictShiftedPP) {i₁ i₂ j : ℕ} (hi : i₁ < i₂)
    (hmem : (i₂, j) ∈ P.shape) : P.entry i₂ j < P.entry i₁ j := P.col_strict' hi hmem

/-- Number of non-empty rows of `P`. -/
def numRows (P : ColumnStrictShiftedPP) : ℕ := P.shape.numRows

theorem numRows_def (P : ColumnStrictShiftedPP) : P.numRows = P.shape.numRows := (rfl)

@[simp] theorem empty_numRows : empty.numRows = 0 := by
  rw [numRows_def, empty_shape, ShiftedYoungDiagram.numRows_bot]

/-- Length of row `i` of `P`. -/
def rowLen (P : ColumnStrictShiftedPP) (i : ℕ) : ℕ := P.shape.rowLen i

theorem rowLen_def (P : ColumnStrictShiftedPP) (i : ℕ) : P.rowLen i = P.shape.rowLen i := (rfl)

@[simp] theorem empty_rowLen (i : ℕ) : empty.rowLen i = 0 := by
  rw [rowLen_def, empty_shape, ShiftedYoungDiagram.rowLen_bot]

/-- First (diagonal) entry `P.entry i i` of row `i` of `P`. -/
def firstPart (P : ColumnStrictShiftedPP) (i : ℕ) : ℕ := P.entry i i

theorem firstPart_def (P : ColumnStrictShiftedPP) (i : ℕ) : P.firstPart i = P.entry i i := (rfl)

@[simp] theorem empty_firstPart (i : ℕ) : empty.firstPart i = 0 := by
  rw [firstPart_def, empty_entry]

@[simp] theorem firstPart_pos_iff {P : ColumnStrictShiftedPP} {i : ℕ} :
    0 < P.firstPart i ↔ i < P.numRows := by
  rw [firstPart_def, entry_pos_iff, ShiftedYoungDiagram.diag_mem_iff_lt_numRows, numRows_def]

theorem entry_le_firstPart (P : ColumnStrictShiftedPP) (i j : ℕ) :
    P.entry i j ≤ P.firstPart i := by
  by_cases hmem : (i, j) ∈ P.shape
  · exact P.row_weak le_rfl (ShiftedYoungDiagram.mem_iff.mp hmem).1 hmem
  · rw [P.zeros hmem]; exact Nat.zero_le _

/-- Strict decrease of diagonal entries along non-empty rows: if `i + 1 < P.numRows`, then
`P.firstPart (i + 1) < P.firstPart i`. -/
theorem firstPart_succ_lt (P : ColumnStrictShiftedPP) {i : ℕ} (hi : i + 1 < P.numRows) :
    P.firstPart (i + 1) < P.firstPart i := by
  have hmem₁ : (i + 1, i + 1) ∈ P.shape := ShiftedYoungDiagram.diag_mem_iff_lt_numRows.mpr hi
  have hcol : P.entry (i + 1) (i + 1) < P.entry i (i + 1) :=
    P.col_strict (Nat.lt_succ_self i) hmem₁
  have hrow : P.entry i (i + 1) ≤ P.entry i i := P.row_weak le_rfl (Nat.le_succ i)
    (P.shape.up_left_mem (Nat.le_succ i) (Nat.le_succ i) le_rfl hmem₁)
  rw [firstPart_def, firstPart_def]; omega

theorem firstPart_strictAnti {P : ColumnStrictShiftedPP} {i₁ i₂ : ℕ} (h : i₁ < i₂)
    (h₂ : i₂ < P.numRows) : P.firstPart i₂ < P.firstPart i₁ := by
  suffices ∀ m, i₁ + 1 ≤ m → m < P.numRows → P.firstPart m < P.firstPart i₁ from
    this i₂ (Nat.succ_le_of_lt h) h₂
  intro m hm; induction m, hm using Nat.le_induction with
  | base => exact P.firstPart_succ_lt
  | succ m _ ih => intro hm'; exact (P.firstPart_succ_lt hm').trans (ih (Nat.lt_of_succ_lt hm'))

/-- In any CSSPP `P`, every cell has entry bounded by `P.firstPart 0`. -/
theorem entry_le_firstPart_zero (P : ColumnStrictShiftedPP) (i j : ℕ) :
    P.entry i j ≤ P.firstPart 0 := by
  by_cases hmem : (i, j) ∈ P.shape
  · have hi_lt : i < P.numRows := ShiftedYoungDiagram.diag_mem_iff_lt_numRows.mp
      (P.shape.up_left_mem le_rfl le_rfl (ShiftedYoungDiagram.mem_iff.mp hmem).1 hmem)
    rcases Nat.eq_zero_or_pos i with rfl | hipos
    · exact P.entry_le_firstPart 0 j
    · exact (P.entry_le_firstPart i j).trans (P.firstPart_strictAnti hipos hi_lt).le
  · rw [P.zeros hmem]; exact Nat.zero_le _

/-- Every entry of `P` is at most `n`. -/
def IsBounded (n : ℕ) (P : ColumnStrictShiftedPP) : Prop := ∀ i j : ℕ, P.entry i j ≤ n

@[simp, grind =] theorem isBounded_iff {n : ℕ} {P : ColumnStrictShiftedPP} :
    P.IsBounded n ↔ ∀ i j : ℕ, P.entry i j ≤ n := Iff.rfl

theorem isBounded_iff_firstPart_zero_le {n : ℕ} {P : ColumnStrictShiftedPP} :
    P.IsBounded n ↔ P.firstPart 0 ≤ n :=
  ⟨fun h ↦ h 0 0, fun h0 i j ↦ (P.entry_le_firstPart_zero i j).trans h0⟩

/-- Constructive decidability of `ColumnStrictShiftedPP.IsBounded`. -/
instance instDecidableIsBounded (n : ℕ) (P : ColumnStrictShiftedPP) : Decidable (P.IsBounded n) :=
  decidable_of_iff (P.firstPart 0 ≤ n) isBounded_iff_firstPart_zero_le.symm

/-- If `P` has entries `≤ n`, then `P` has at most `n` non-empty rows. -/
theorem numRows_le_of_isBounded {n : ℕ} {P : ColumnStrictShiftedPP} (hP : P.IsBounded n) :
    P.numRows ≤ n := by
  rcases Nat.eq_zero_or_pos P.numRows with h0 | hpos; · omega
  have hstep : ∀ r : ℕ, r < P.numRows → P.numRows - r ≤ P.firstPart r := by
    intro r; induction hdiff : P.numRows - r generalizing r with
    | zero => intro _; omega
    | succ d ih =>
      intro hr; by_cases hr1 : r + 1 < P.numRows
      · have := P.firstPart_succ_lt hr1; have := ih (r := r + 1) (by omega) hr1; omega
      · obtain rfl : d = 0 := by omega
        exact firstPart_pos_iff.mpr hr
  have h0 := hstep 0 hpos; have hb := isBounded_iff_firstPart_zero_le.mp hP; omega

/-- A CSSPP is of **class `k`** (`k : ℤ`) if for every non-empty row `i < P.numRows`, its first
part exceeds its row length by `k`: `(P.firstPart i : ℤ) = (P.rowLen i : ℤ) + k`. -/
def IsClassCSSPP (k : ℤ) (P : ColumnStrictShiftedPP) : Prop :=
  ∀ i : ℕ, i < P.numRows → (P.firstPart i : ℤ) = (P.rowLen i : ℤ) + k

@[simp, grind =] theorem isClassCSSPP_iff {k : ℤ} {P : ColumnStrictShiftedPP} :
    P.IsClassCSSPP k ↔ ∀ i : ℕ, i < P.numRows → (P.firstPart i : ℤ) = (P.rowLen i : ℤ) + k :=
  Iff.rfl

/-- Constructive decidability of `ColumnStrictShiftedPP.IsClassCSSPP`. -/
instance instDecidableIsClassCSSPP (k : ℤ) (P : ColumnStrictShiftedPP) :
    Decidable (P.IsClassCSSPP k) :=
  decidable_of_iff (∀ i ∈ Finset.range P.numRows, (P.firstPart i : ℤ) = (P.rowLen i : ℤ) + k)
    (by simp [isClassCSSPP_iff])

theorem isClassCSSPP_empty (k : ℤ) : empty.IsClassCSSPP k := fun _ hi ↦ by
  rw [empty_numRows] at hi; omega

/-- For a class-`k` CSSPP `P` bounded by `n`, its top row length satisfies
`P.rowLen 0 ≤ (n - k).toNat`. -/
theorem rowLen_zero_le_of_isClassCSSPP_of_isBounded {n : ℕ} {k : ℤ} {P : ColumnStrictShiftedPP}
    (hk : P.IsClassCSSPP k) (hn : P.IsBounded n) : P.rowLen 0 ≤ (n - k).toNat := by
  rcases Nat.eq_zero_or_pos P.numRows with h0 | hpos
  · rw [rowLen_def, P.shape.rowLen_eq_zero_of_numRows_le (by rw [← numRows_def]; omega)]
    exact Nat.zero_le _
  · have hc := hk 0 hpos; have hb := isBounded_iff_firstPart_zero_le.mp hn; omega

/-- Predicate characterizing **descending plane partitions** among CSSPPs: for every non-empty row
`i < P.numRows`, `P.rowLen i < P.firstPart i`, and for every `i` with `i + 1 < P.numRows`,
`P.firstPart (i + 1) ≤ P.rowLen i`. -/
def IsDescendingPP (P : ColumnStrictShiftedPP) : Prop :=
  (∀ i : ℕ, i < P.numRows → P.rowLen i < P.firstPart i) ∧
    (∀ i : ℕ, i + 1 < P.numRows → P.firstPart (i + 1) ≤ P.rowLen i)

@[simp, grind =] theorem isDescendingPP_iff {P : ColumnStrictShiftedPP} :
    P.IsDescendingPP ↔
      (∀ i : ℕ, i < P.numRows → P.rowLen i < P.firstPart i) ∧
        (∀ i : ℕ, i + 1 < P.numRows → P.firstPart (i + 1) ≤ P.rowLen i) := Iff.rfl

/-- Constructive decidability of `ColumnStrictShiftedPP.IsDescendingPP`. -/
instance instDecidableIsDescendingPP (P : ColumnStrictShiftedPP) : Decidable P.IsDescendingPP :=
  decidable_of_iff
    ((∀ i : Fin P.numRows, P.rowLen i.val < P.firstPart i.val) ∧
      (∀ i : Fin (P.numRows - 1), P.firstPart (i.val + 1) ≤ P.rowLen i.val)) <| by
    rw [isDescendingPP_iff]
    exact and_congr ⟨fun h i hi ↦ h ⟨i, hi⟩, fun h i ↦ h i.val i.isLt⟩
      ⟨fun h i hi ↦ h ⟨i, by omega⟩, fun h i ↦ h i.val (by have := i.isLt; omega)⟩

theorem isDescendingPP_empty : empty.IsDescendingPP :=
  ⟨fun _ hi ↦ by rw [empty_numRows] at hi; omega, fun _ hi ↦ by rw [empty_numRows] at hi; omega⟩

theorem rowLen_zero_le_pred_of_isDescendingPP_of_isBounded {n : ℕ} {P : ColumnStrictShiftedPP}
    (hP : P.IsDescendingPP) (hn : P.IsBounded n) : P.rowLen 0 ≤ n - 1 := by
  rcases Nat.eq_zero_or_pos P.numRows with h0 | hpos
  · rw [rowLen_def, P.shape.rowLen_eq_zero_of_numRows_le (by rw [← numRows_def]; omega)]; omega
  · have hlt := hP.1 0 hpos; have hb := isBounded_iff_firstPart_zero_le.mp hn; omega

/-- Single-cell CSSPP with entry `v + 1` at `(0, 0)`. -/
def singleEntry (v : ℕ) : ColumnStrictShiftedPP where
  shape := ShiftedYoungDiagram.singleCell
  entry i j := if (i, j) ∈ ShiftedYoungDiagram.singleCell then v + 1 else 0
  entry_pos' _ _ h := by rw [ite_eq_left h]; exact Nat.succ_pos v
  row_weak' i _ _ _ _ hj₂ := by
    rcases ShiftedYoungDiagram.mem_iff_lt_add_rowLen.mp hj₂ with ⟨_, hlt⟩
    rcases Nat.eq_zero_or_pos i with rfl | hipos
    · rw [ShiftedYoungDiagram.singleCell_rowLen_zero] at hlt; omega
    · rw [ShiftedYoungDiagram.rowLen_eq_zero_of_numRows_le
        (by rw [ShiftedYoungDiagram.singleCell_numRows]; omega)] at hlt; omega
  col_strict' _ i₂ _ hi₁₂ hi₂ := by
    rcases ShiftedYoungDiagram.mem_iff_lt_add_rowLen.mp hi₂ with ⟨_, hlt⟩
    rw [ShiftedYoungDiagram.rowLen_eq_zero_of_numRows_le
      (by rw [ShiftedYoungDiagram.singleCell_numRows]; omega)] at hlt; omega
  zeros' _ _ h := ite_eq_right h

@[simp] theorem singleEntry_rowLen_zero (v : ℕ) : (singleEntry v).rowLen 0 = 1 :=
  ShiftedYoungDiagram.singleCell_rowLen_zero

@[simp] theorem singleEntry_numRows (v : ℕ) : (singleEntry v).numRows = 1 :=
  ShiftedYoungDiagram.singleCell_numRows

@[simp] theorem singleEntry_firstPart_zero (v : ℕ) : (singleEntry v).firstPart 0 = v + 1 := by
  have hmem : (0, 0) ∈ ShiftedYoungDiagram.singleCell :=
    ShiftedYoungDiagram.diag_mem_iff_lt_numRows.mpr
      (by rw [ShiftedYoungDiagram.singleCell_numRows]; exact Nat.one_pos)
  exact ite_eq_left hmem

/-- `ColumnStrictShiftedPP` is nontrivial (`empty ≠ singleEntry 0`). -/
instance instNontrivial : Nontrivial ColumnStrictShiftedPP :=
  ⟨⟨empty, singleEntry 0, fun h ↦ by
    have hc := congrArg (fun P ↦ P.firstPart 0) h
    rw [empty_firstPart, singleEntry_firstPart_zero] at hc; omega⟩⟩

theorem isDescendingPP_singleEntry_succ (v : ℕ) : (singleEntry (v + 1)).IsDescendingPP :=
  ⟨fun i hi ↦ by
    rw [singleEntry_numRows] at hi; obtain rfl : i = 0 := by omega
    rw [singleEntry_firstPart_zero, singleEntry_rowLen_zero]; omega,
   fun _ hi ↦ by rw [singleEntry_numRows] at hi; omega⟩

/-- Positive and negative non-vacuity witnesses for `IsClassCSSPP 2`. -/
theorem exists_and_not_isClassCSSPP_two :
    (∃ P : ColumnStrictShiftedPP, P ≠ empty ∧ P.IsClassCSSPP 2) ∧
      (∃ Q : ColumnStrictShiftedPP, ¬ Q.IsClassCSSPP 2) := by
  refine ⟨⟨singleEntry 2, fun h ↦ by
      have hc := congrArg (fun P ↦ P.firstPart 0) h
      rw [empty_firstPart, singleEntry_firstPart_zero] at hc; omega,
    fun i hi ↦ ?_⟩, ⟨singleEntry 0, fun h ↦ ?_⟩⟩
  · rw [singleEntry_numRows] at hi; obtain rfl : i = 0 := by omega
    rw [singleEntry_firstPart_zero, singleEntry_rowLen_zero]; norm_num
  · have h0 := h 0 (by rw [singleEntry_numRows]; exact Nat.one_pos)
    rw [singleEntry_firstPart_zero, singleEntry_rowLen_zero] at h0; omega

/-- Positive and negative non-vacuity witnesses for `IsDescendingPP`. -/
theorem exists_and_not_isDescendingPP :
    (∃ P : ColumnStrictShiftedPP, P ≠ empty ∧ P.IsDescendingPP) ∧
      (∃ Q : ColumnStrictShiftedPP, ¬ Q.IsDescendingPP) := by
  refine ⟨⟨singleEntry 1, fun h ↦ by
      have hc := congrArg (fun P ↦ P.firstPart 0) h
      rw [empty_firstPart, singleEntry_firstPart_zero] at hc; omega,
    isDescendingPP_singleEntry_succ 0⟩, ⟨singleEntry 0, fun h ↦ ?_⟩⟩
  have h0 := h.1 0 (by rw [singleEntry_numRows]; exact Nat.one_pos)
  rw [singleEntry_firstPart_zero, singleEntry_rowLen_zero] at h0; omega

/-- Constant-`1` single-row CSSPP of arbitrary positive length `m + 1`, showing that bounding CSSPP
entries by `1` alone leaves infinitely many CSSPPs unless top row length or class/DPP constraints
are imposed. -/
def onesRow (m : ℕ) : ColumnStrictShiftedPP where
  shape := ShiftedYoungDiagram.ofRowLensFin (m := 1) ![m + 1] (Subsingleton.antitone _)
    (fun i j hij _ ↦ absurd hij (by simp))
  entry i j := if (i, j) ∈ ShiftedYoungDiagram.ofRowLensFin (m := 1) ![m + 1]
      (Subsingleton.antitone _) (fun i j hij _ ↦ absurd hij (by simp)) then 1 else 0
  entry_pos' _ _ h := by rw [ite_eq_left h]; exact Nat.one_pos
  row_weak' i j₁ j₂ hij₁ hj₁₂ hj₂ := by
    have hj₁_mem := ShiftedYoungDiagram.up_left_mem _ le_rfl hij₁ hj₁₂.le hj₂
    rw [ite_eq_left hj₂, ite_eq_left hj₁_mem]
  col_strict' _ i₂ _ hi₁₂ hi₂ := by
    rcases ShiftedYoungDiagram.mem_iff_lt_add_rowLen.mp hi₂ with ⟨_, hlt⟩
    rw [ShiftedYoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ _
      (Nat.succ_le_of_lt (Nat.zero_lt_of_lt hi₁₂))] at hlt; omega
  zeros' _ _ h := ite_eq_right h

@[simp] theorem onesRow_rowLen_zero (m : ℕ) : (onesRow m).rowLen 0 = m + 1 := by
  rw [rowLen_def, onesRow]
  exact ShiftedYoungDiagram.rowLen_ofRowLensFin (m := 1) ![m + 1] (Subsingleton.antitone _)
    (fun i j hij _ ↦ absurd hij (by simp)) 0

/-- Infinitely many CSSPPs have all entries `≤ 1` (witnessed by `onesRow m` for `m : ℕ`). -/
theorem infinite_isBounded_one : Infinite {P : ColumnStrictShiftedPP // P.IsBounded 1} :=
  Infinite.of_injective
    (fun m : ℕ ↦ ⟨onesRow m, fun i j ↦ by dsimp [onesRow]; split_ifs <;> omega⟩)
    fun m₁ m₂ h ↦ by
      have hr := congrArg (fun x : {P : ColumnStrictShiftedPP // P.IsBounded 1} ↦ x.val.rowLen 0) h
      dsimp at hr; rw [onesRow_rowLen_zero, onesRow_rowLen_zero] at hr; omega

end ColumnStrictShiftedPP


/-- Column-strict shifted plane partitions with top row length `≤ m` and entries `≤ n`. -/
abbrev BoundedCSSPP (m n : ℕ) : Type :=
  {P : ColumnStrictShiftedPP // P.rowLen 0 ≤ m ∧ P.IsBounded n}

namespace BoundedCSSPP

/-- Grid predicate characterizing `Fin m → Fin m → Fin (n + 1)` tables arising from
`BoundedCSSPP m n`. -/
def IsCSSPPTable (m n : ℕ) (g : Fin m → Fin m → Fin (n + 1)) : Prop :=
  (∀ i j : Fin m, j.val < i.val → (g i j).val = 0) ∧
  (∀ i j₁ j₂ : Fin m, i.val ≤ j₁.val → j₁.val < j₂.val → 0 < (g i j₂).val →
    (g i j₂).val ≤ (g i j₁).val ∧ 0 < (g i j₁).val) ∧
  (∀ i₁ i₂ j : Fin m, i₁.val < i₂.val → i₁.val ≤ j.val → 0 < (g i₂ j).val →
    (g i₂ j).val < (g i₁ j).val)

theorem isCSSPPTable_iff {m n : ℕ} {g : Fin m → Fin m → Fin (n + 1)} :
    IsCSSPPTable m n g ↔
      (∀ i j : Fin m, j.val < i.val → (g i j).val = 0) ∧
      (∀ i j₁ j₂ : Fin m, i.val ≤ j₁.val → j₁.val < j₂.val → 0 < (g i j₂).val →
        (g i j₂).val ≤ (g i j₁).val ∧ 0 < (g i j₁).val) ∧
      (∀ i₁ i₂ j : Fin m, i₁.val < i₂.val → i₁.val ≤ j.val → 0 < (g i₂ j).val →
        (g i₂ j).val < (g i₁ j).val) := Iff.rfl

/-- Constructive decidability of `BoundedCSSPP.IsCSSPPTable`. -/
instance instDecidableIsCSSPPTable (m n : ℕ) (g : Fin m → Fin m → Fin (n + 1)) :
    Decidable (IsCSSPPTable m n g) := decidable_of_iff _ isCSSPPTable_iff.symm

theorem cell_lt_of_rowLen_zero_le {m : ℕ} {P : ColumnStrictShiftedPP} (hm : P.rowLen 0 ≤ m)
    {i j : ℕ} (h : (i, j) ∈ P.shape) : i < m ∧ j < m := by
  rcases ShiftedYoungDiagram.mem_iff.mp h with ⟨hij, hj_lt⟩
  have hsum := P.shape.isStrictPartition.add_rowLen_le_of_le (Nat.zero_le i)
    (by omega : 0 < P.shape.shape.rowLen i)
  rw [ColumnStrictShiftedPP.rowLen_def, ShiftedYoungDiagram.rowLen_def] at hm; omega

/-- Equivalence between `BoundedCSSPP m n` and valid `Fin m → Fin m → Fin (n + 1)` tables. -/
def equivTable (m n : ℕ) :
    BoundedCSSPP m n ≃ {g : Fin m → Fin m → Fin (n + 1) // IsCSSPPTable m n g} where
  toFun P := ⟨fun i j ↦ ⟨P.val.entry i.val j.val, Nat.lt_succ_of_le (P.property.2 i.val j.val)⟩,
    ⟨fun i j hji ↦ P.val.zeros fun hm ↦ by have := (ShiftedYoungDiagram.mem_iff.mp hm).1; omega,
     fun i j₁ j₂ hij₁ hj₁₂ hpos ↦ by
       have hm₂ := ColumnStrictShiftedPP.entry_pos_iff.mp hpos
       exact ⟨P.val.row_weak hij₁ hj₁₂.le hm₂,
         P.val.entry_pos (P.val.shape.up_left_mem le_rfl hij₁ hj₁₂.le hm₂)⟩,
     fun i₁ i₂ j hi₁₂ _ hpos ↦
       P.val.col_strict hi₁₂ (ColumnStrictShiftedPP.entry_pos_iff.mp hpos)⟩⟩
  invFun g :=
    let rowSet (i : Fin m) : Finset (Fin m) :=
      Finset.univ.filter fun j : Fin m ↦ i.val ≤ j.val ∧ 0 < (g.val i j).val
    have hpref : ∀ i j₁ j₂ : Fin m, i.val ≤ j₁.val → j₁.val ≤ j₂.val →
        j₂ ∈ rowSet i → j₁ ∈ rowSet i := fun i j₁ j₂ hij₁ hj₁₂ hj₂ ↦ by
      rcases Finset.mem_filter.mp hj₂ with ⟨_, _, hpos₂⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij₁, ?_⟩
      exact (eq_or_lt_of_le hj₁₂).elim (fun h ↦ Fin.ext h ▸ hpos₂)
        fun hlt ↦ (g.property.2.1 i j₁ j₂ hij₁ hlt hpos₂).2
    have hmem_iff : ∀ i j : Fin m, i.val ≤ j.val →
        (0 < (g.val i j).val ↔ j.val < i.val + (rowSet i).card) := fun i j hij ↦ by
      have hcard : (rowSet i).card =
          ((Finset.Ico i.val m).filter fun k ↦ ∃ hk : k < m, 0 < (g.val i ⟨k, hk⟩).val).card :=
        Finset.card_bij (fun x _ ↦ x.val)
          (fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hx).2.1,
            x.isLt⟩, x.isLt, (Finset.mem_filter.mp hx).2.2⟩)
          (fun _ _ _ _ h ↦ Fin.ext h)
          fun k hk ↦ by
            rcases Finset.mem_filter.mp hk with ⟨hk_ico, hk_m, hpos⟩
            exact ⟨⟨k, hk_m⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (Finset.mem_Ico.mp hk_ico).1, hpos⟩, rfl⟩
      refine ⟨fun hpos ↦ ?_, fun hlt ↦ ?_⟩
      · have hsub : Finset.Ico i.val (j.val + 1) ⊆
            (Finset.Ico i.val m).filter fun k ↦ ∃ hk : k < m, 0 < (g.val i ⟨k, hk⟩).val :=
          fun k hk ↦ by
          rcases Finset.mem_Ico.mp hk with ⟨hik, hkj⟩
          have hk_m : k < m := (Nat.lt_succ_iff.mp hkj).trans_lt j.isLt
          have hkj_mem := hpref i ⟨k, hk_m⟩ j hik (Nat.lt_succ_iff.mp hkj)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij, hpos⟩)
          exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hik, hk_m⟩, hk_m,
            (Finset.mem_filter.mp hkj_mem).2.2⟩
        have hc := Finset.card_le_card hsub; rw [Nat.card_Ico, ← hcard] at hc; omega
      · by_contra hzero
        have hsub : rowSet i ⊆ Finset.univ.filter fun x : Fin m ↦ i.val ≤ x.val ∧ x.val < j.val :=
          fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2.1, by
            by_contra hge
            exact hzero (Finset.mem_filter.mp (hpref i j x hij (not_lt.mp hge) hx)).2.2⟩
        have hc := Finset.card_le_card hsub
        have hc2 : (Finset.univ.filter fun x : Fin m ↦ i.val ≤ x.val ∧ x.val < j.val).card ≤
            (Finset.Ico i.val j.val).card := by
          rw [← Finset.card_image_of_injective _ Fin.val_injective]
          exact Finset.card_le_card fun k hk ↦ by
            rcases Finset.mem_image.mp hk with ⟨x, hx, rfl⟩
            exact Finset.mem_Ico.mpr (Finset.mem_filter.mp hx).2
        rw [Nat.card_Ico] at hc2; omega
    have hstrict : ∀ i₁ i₂ : Fin m, i₁ < i₂ → 0 < (rowSet i₁).card →
        (rowSet i₂).card < (rowSet i₁).card := fun i₁ i₂ hi₁₂ _ ↦ by
      rcases Nat.eq_zero_or_pos (rowSet i₂).card with h0 | hpos₂; · omega
      have hsub : (rowSet i₂).card ≤ (rowSet i₁ \ {i₁}).card := Finset.card_le_card fun x hx ↦ by
        rcases Finset.mem_filter.mp hx with ⟨_, hi₂x, hpos⟩
        have hi₁x : i₁.val < x.val := (show i₁.val < i₂.val from hi₁₂).trans_le hi₂x
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₁x.le,
          hpos.trans (g.property.2.2 i₁ i₂ x hi₁₂ hi₁x.le hpos)⟩,
          Finset.notMem_singleton.mpr (Fin.ne_of_gt hi₁x)⟩
      have hi₁_mem : i₁ ∈ rowSet i₁ := by
        obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos₂
        rcases Finset.mem_filter.mp hx with ⟨_, hi₂x, hpos⟩
        have hi₁x : i₁.val ≤ x.val := (show i₁.val < i₂.val from hi₁₂).le.trans hi₂x
        exact hpref i₁ i₁ x le_rfl hi₁x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₁x,
          hpos.trans (g.property.2.2 i₁ i₂ x hi₁₂ hi₁x hpos)⟩)
      have := Finset.card_sdiff_add_card_eq_card (Finset.singleton_subset_iff.mpr hi₁_mem)
      rw [Finset.card_singleton] at this; omega
    have hanti : Antitone (fun i : Fin m ↦ (rowSet i).card) := fun i₁ i₂ hi₁₂ ↦ by
      rcases eq_or_lt_of_le hi₁₂ with rfl | hlt; · exact le_rfl
      rcases Nat.eq_zero_or_pos (rowSet i₁).card with h0 | hpos
      · by_contra hgt; push Not at hgt
        obtain ⟨x, hx⟩ := Finset.card_pos.mp (h0 ▸ hgt)
        rcases Finset.mem_filter.mp hx with ⟨_, hi₂x, hp⟩
        have hi₁x : i₁.val ≤ x.val := (show i₁.val < i₂.val from hlt).le.trans hi₂x
        have hx₁ : x ∈ rowSet i₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₁x,
          hp.trans (g.property.2.2 i₁ i₂ x hlt hi₁x hp)⟩
        have := Finset.card_pos.mpr ⟨x, hx₁⟩; omega
      · exact (hstrict i₁ i₂ hlt hpos).le
    let S := ShiftedYoungDiagram.ofRowLensFin (fun i : Fin m ↦ (rowSet i).card) hanti hstrict
    have hmS : ∀ i j : ℕ, (i, j) ∈ S ↔
        ∃ hi : i < m, ∃ hj : j < m, 0 < (g.val ⟨i, hi⟩ ⟨j, hj⟩).val :=
      fun i j ↦ by
        rw [ShiftedYoungDiagram.mem_iff_lt_add_rowLen]
        by_cases hi : i < m
        · rw [ShiftedYoungDiagram.rowLen_ofRowLensFin _ _ _ ⟨i, hi⟩]
          refine ⟨fun ⟨hij, hj_lt⟩ ↦ ?_, fun ⟨_, hj, hpos⟩ ↦ ?_⟩
          · have hmax : i + (rowSet ⟨i, hi⟩).card ≤ m := by
              have hsub : rowSet ⟨i, hi⟩ ⊆ Finset.univ.filter fun x : Fin m ↦ i ≤ x.val :=
                fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  (Finset.mem_filter.mp hx).2.1⟩
              have h1 := Finset.card_le_card hsub
              have h2 : (Finset.univ.filter fun x : Fin m ↦ i ≤ x.val).card ≤
                  (Finset.Ico i m).card := by
                rw [← Finset.card_image_of_injective _ Fin.val_injective]
                exact Finset.card_le_card fun k hk ↦ by
                  rcases Finset.mem_image.mp hk with ⟨x, hx, rfl⟩
                  exact Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hx).2, x.isLt⟩
              rw [Nat.card_Ico] at h2; omega
            have hj : j < m := hj_lt.trans_le hmax
            exact ⟨hi, hj, (hmem_iff ⟨i, hi⟩ ⟨j, hj⟩ hij).mpr hj_lt⟩
          · have hij : i ≤ j := by
              by_contra hlt; rw [g.property.1 ⟨i, hi⟩ ⟨j, hj⟩ (not_le.mp hlt)] at hpos; omega
            exact ⟨hij, (hmem_iff ⟨i, hi⟩ ⟨j, hj⟩ hij).mp hpos⟩
        · rw [ShiftedYoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ _ (not_lt.mp hi)]
          exact ⟨fun ⟨_, hj_lt⟩ ↦ by omega, fun ⟨hi', _, _⟩ ↦ absurd hi' hi⟩
    ⟨{ shape := S
       entry := fun i j ↦ if hi : i < m then if hj : j < m then (g.val ⟨i, hi⟩ ⟨j, hj⟩).val else 0
         else 0
       entry_pos' := fun i j hm ↦ by
         rcases (hmS i j).mp hm with ⟨hi, hj, hpos⟩
         rw [dite_eq_left hi, dite_eq_left hj]; exact hpos
       row_weak' := fun i j₁ j₂ hij₁ hj₁₂ hm₂ ↦ by
         rcases (hmS i j₂).mp hm₂ with ⟨hi, hj₂, hpos₂⟩
         have hj₁ : j₁ < m := hj₁₂.trans hj₂
         rw [dite_eq_left hi, dite_eq_left hj₂, dite_eq_left hi, dite_eq_left hj₁]
         exact (g.property.2.1 ⟨i, hi⟩ ⟨j₁, hj₁⟩ ⟨j₂, hj₂⟩ hij₁ hj₁₂ hpos₂).1
       col_strict' := fun i₁ i₂ j hi₁₂ hm₂ ↦ by
         rcases (hmS i₂ j).mp hm₂ with ⟨hi₂, hj, hpos₂⟩
         have hi₁ : i₁ < m := hi₁₂.trans hi₂
         have hi₁j : i₁ ≤ j := hi₁₂.le.trans (ShiftedYoungDiagram.mem_iff.mp hm₂).1
         rw [dite_eq_left hi₂, dite_eq_left hj, dite_eq_left hi₁, dite_eq_left hj]
         exact g.property.2.2 ⟨i₁, hi₁⟩ ⟨i₂, hi₂⟩ ⟨j, hj⟩ hi₁₂ hi₁j hpos₂
       zeros' := fun i j hm ↦ by
         by_cases hi : i < m
         · rw [dite_eq_left hi]
           by_cases hj : j < m
           · rw [dite_eq_left hj]; by_contra hnz
             exact hm ((hmS i j).mpr ⟨hi, hj, Nat.pos_of_ne_zero hnz⟩)
           · exact dite_eq_right hj
         · exact dite_eq_right hi },
     ⟨by
        rcases Nat.eq_zero_or_pos m with rfl | hmpos
        · change S.rowLen 0 ≤ 0
          rw [ShiftedYoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ _ le_rfl]
        · change S.rowLen 0 ≤ m
          rw [ShiftedYoungDiagram.rowLen_ofRowLensFin _ _ _ ⟨0, hmpos⟩]
          exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin m),
      ColumnStrictShiftedPP.isBounded_iff.mpr fun i j ↦ by
        dsimp only; split_ifs with hi hj
        · exact Nat.lt_succ_iff.mp (g.val ⟨i, hi⟩ ⟨j, hj⟩).isLt
        · exact Nat.zero_le n
        · exact Nat.zero_le n⟩⟩
  left_inv P := Subtype.ext <| ColumnStrictShiftedPP.ext_entry fun i j ↦ by
    dsimp only; split_ifs with hi hj
    · rfl
    · symm; exact P.val.zeros fun hm ↦ hj (cell_lt_of_rowLen_zero_le P.property.1 hm).2
    · symm; exact P.val.zeros fun hm ↦ hi (cell_lt_of_rowLen_zero_le P.property.1 hm).1
  right_inv g := Subtype.ext <| funext fun i ↦ funext fun j ↦ Fin.ext <| by
    dsimp only; rw [dite_eq_left i.isLt, dite_eq_left j.isLt]

@[simp] theorem equivTable_apply_val {m n : ℕ} (P : BoundedCSSPP m n) (i j : Fin m) :
    ((equivTable m n P).val i j).val = P.val.entry i.val j.val := (rfl)

/-- Decidable equality on `BoundedCSSPP m n`. -/
instance instDecidableEq (m n : ℕ) : DecidableEq (BoundedCSSPP m n) :=
  Equiv.decidableEq (equivTable m n)

/-- Finite-type instance on `BoundedCSSPP m n`. -/
instance instFintype (m n : ℕ) : Fintype (BoundedCSSPP m n) :=
  Fintype.ofEquiv _ (equivTable m n).symm

end BoundedCSSPP

/-- Class-`k` column-strict shifted plane partitions with entries bounded by `n`. -/
abbrev BoundedClassCSSPP (n : ℕ) (k : ℤ) : Type :=
  {P : ColumnStrictShiftedPP // P.IsBounded n ∧ P.IsClassCSSPP k}

namespace BoundedClassCSSPP

/-- Embedding of `BoundedClassCSSPP n k` into `BoundedCSSPP (n - k).toNat n`. -/
def equivBoundedCSSPPSub (n : ℕ) (k : ℤ) :
    BoundedClassCSSPP n k ≃
      {Q : BoundedCSSPP (n - k).toNat n // Q.val.IsClassCSSPP k} where
  toFun P := ⟨⟨P.val, P.val.rowLen_zero_le_of_isClassCSSPP_of_isBounded P.property.2 P.property.1,
      P.property.1⟩, P.property.2⟩
  invFun Q := ⟨Q.val.val, Q.val.property.2, Q.property⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext (Subtype.ext rfl)

/-- Decidable equality on `BoundedClassCSSPP n k`. -/
instance instDecidableEq (n : ℕ) (k : ℤ) : DecidableEq (BoundedClassCSSPP n k) :=
  Equiv.decidableEq (equivBoundedCSSPPSub n k)

/-- Finite-type instance on `BoundedClassCSSPP n k`. -/
instance instFintype (n : ℕ) (k : ℤ) : Fintype (BoundedClassCSSPP n k) :=
  Fintype.ofEquiv _ (equivBoundedCSSPPSub n k).symm

end BoundedClassCSSPP


/-! ### Row-strict shifted plane partitions and set-valued RSSPPs -/

/-- A **row-strict shifted plane partition** (`RowStrictShiftedPP`, or RSSPP) is a filling of a
`ShiftedYoungDiagram` by positive integers (`0 < entry i j` for `(i, j) ∈ shape`, vanishing outside
`shape`) that decreases strictly along each row and weakly down each column. -/
@[ext]
structure RowStrictShiftedPP where
  /-- Underlying shifted Young diagram `shape : ShiftedYoungDiagram`. -/
  shape : ShiftedYoungDiagram
  /-- Entry function `ℕ → ℕ → ℕ`, vanishing outside `shape`. -/
  entry : ℕ → ℕ → ℕ
  /-- Every cell inside `shape` carries a positive integer entry. -/
  entry_pos' : ∀ ⦃i j : ℕ⦄, (i, j) ∈ shape → 0 < entry i j
  /-- Entries decrease strictly from left to right along each row. -/
  row_strict' : ∀ ⦃i j₁ j₂ : ℕ⦄, i ≤ j₁ → j₁ < j₂ → (i, j₂) ∈ shape → entry i j₂ < entry i j₁
  /-- Entries decrease weakly from top to bottom down each column. -/
  col_weak' : ∀ ⦃i₁ i₂ j : ℕ⦄, i₁ < i₂ → (i₂, j) ∈ shape → entry i₂ j ≤ entry i₁ j
  /-- Entries vanish outside `shape`. -/
  zeros' : ∀ ⦃i j : ℕ⦄, (i, j) ∉ shape → entry i j = 0

namespace RowStrictShiftedPP

/-- Empty RSSPP on `⊥ : ShiftedYoungDiagram`. -/
def empty : RowStrictShiftedPP :=
  ⟨⊥, fun _ _ ↦ 0, fun _ _ h ↦ absurd h (ShiftedYoungDiagram.notMem_bot _),
    fun _ _ _ _ _ h ↦ absurd h (ShiftedYoungDiagram.notMem_bot _),
    fun _ _ _ _ h ↦ absurd h (ShiftedYoungDiagram.notMem_bot _), fun _ _ _ ↦ rfl⟩

/-- `RowStrictShiftedPP` is inhabited by `empty`. -/
instance instInhabited : Inhabited RowStrictShiftedPP := ⟨empty⟩

@[simp] theorem empty_shape : empty.shape = ⊥ := (rfl)

@[simp] theorem empty_entry (i j : ℕ) : empty.entry i j = 0 := (rfl)

theorem entry_pos (L : RowStrictShiftedPP) {i j : ℕ} (h : (i, j) ∈ L.shape) :
    0 < L.entry i j := L.entry_pos' h

theorem zeros (L : RowStrictShiftedPP) {i j : ℕ} (h : (i, j) ∉ L.shape) :
    L.entry i j = 0 := L.zeros' h

@[simp, grind =] theorem entry_pos_iff {L : RowStrictShiftedPP} {i j : ℕ} :
    0 < L.entry i j ↔ (i, j) ∈ L.shape :=
  ⟨fun hpos ↦ by by_contra hnot; rw [L.zeros hnot] at hpos; omega, L.entry_pos⟩

/-- Two RSSPPs are equal if and only if they have the same entry function everywhere. -/
theorem ext_entry {L₁ L₂ : RowStrictShiftedPP} (h : ∀ i j, L₁.entry i j = L₂.entry i j) :
    L₁ = L₂ :=
  RowStrictShiftedPP.ext
    (SetLike.ext fun ⟨i, j⟩ ↦ by rw [← entry_pos_iff, ← entry_pos_iff, h i j])
    (funext fun i ↦ funext (h i))

theorem row_strict (L : RowStrictShiftedPP) {i j₁ j₂ : ℕ} (hi : i ≤ j₁) (hj : j₁ < j₂)
    (hmem : (i, j₂) ∈ L.shape) : L.entry i j₂ < L.entry i j₁ := L.row_strict' hi hj hmem

theorem col_weak (L : RowStrictShiftedPP) {i₁ i₂ j : ℕ} (hi : i₁ ≤ i₂)
    (hmem : (i₂, j) ∈ L.shape) : L.entry i₂ j ≤ L.entry i₁ j :=
  (eq_or_lt_of_le hi).elim (fun h ↦ h ▸ le_rfl) fun hlt ↦ L.col_weak' hlt hmem

/-- Every entry of `L` is bounded by `L.entry 0 0`. -/
theorem entry_le_top_left (L : RowStrictShiftedPP) (i j : ℕ) : L.entry i j ≤ L.entry 0 0 := by
  by_cases hmem : (i, j) ∈ L.shape
  · have hcol : L.entry i j ≤ L.entry 0 j := L.col_weak (Nat.zero_le i) hmem
    have hmem₀ : (0, j) ∈ L.shape := L.shape.up_left_mem (Nat.zero_le i) (Nat.zero_le j) le_rfl hmem
    exact (Nat.eq_zero_or_pos j).elim (fun hj0 ↦ hj0 ▸ hcol) fun hjpos ↦
      hcol.trans (L.row_strict (Nat.zero_le 0) hjpos hmem₀).le
  · rw [L.zeros hmem]; exact Nat.zero_le _

/-- Every entry of `L` is at most `n`. -/
def IsBounded (n : ℕ) (L : RowStrictShiftedPP) : Prop := ∀ i j : ℕ, L.entry i j ≤ n

@[simp, grind =] theorem isBounded_iff {n : ℕ} {L : RowStrictShiftedPP} :
    L.IsBounded n ↔ ∀ i j : ℕ, L.entry i j ≤ n := Iff.rfl

/-- Constructive decidability of `RowStrictShiftedPP.IsBounded`. -/
instance instDecidableIsBounded (n : ℕ) (L : RowStrictShiftedPP) : Decidable (L.IsBounded n) :=
  decidable_of_iff (L.entry 0 0 ≤ n) <| by
    rw [isBounded_iff]
    exact ⟨fun h0 i j ↦ (L.entry_le_top_left i j).trans h0, fun h ↦ h 0 0⟩

/-- Strict decrease along row `0` forces `L.shape.rowLen 0 ≤ n` whenever `L.IsBounded n`. -/
theorem rowLen_zero_le_of_isBounded {n : ℕ} {L : RowStrictShiftedPP} (hL : L.IsBounded n) :
    L.shape.rowLen 0 ≤ n := by
  rcases Nat.eq_zero_or_pos (L.shape.rowLen 0) with h0 | hpos; · omega
  have hstep : ∀ k : ℕ, k < L.shape.rowLen 0 → L.shape.rowLen 0 - k ≤ L.entry 0 k := by
    intro k; induction hd : L.shape.rowLen 0 - k generalizing k with
    | zero => intro _; omega
    | succ d ih =>
      intro hk; by_cases hk1 : k + 1 < L.shape.rowLen 0
      · have hlt : L.entry 0 (k + 1) < L.entry 0 k := L.row_strict (Nat.zero_le k)
          (Nat.lt_succ_self k) (ShiftedYoungDiagram.mem_iff_lt_add_rowLen.mpr
            ⟨Nat.zero_le _, by omega⟩)
        have hih := ih (k := k + 1) (by omega) hk1; omega
      · obtain rfl : d = 0 := by omega
        exact L.entry_pos (ShiftedYoungDiagram.mem_iff_lt_add_rowLen.mpr ⟨Nat.zero_le _, by omega⟩)
  have h0 := hstep 0 hpos; have hb := isBounded_iff.mp hL 0 0; omega

/-- Every cell `(i, j) ∈ L.shape` of an `n`-bounded RSSPP satisfies `i < n` and `j < n`. -/
theorem cell_lt_of_isBounded {n : ℕ} {L : RowStrictShiftedPP} (hL : L.IsBounded n) {i j : ℕ}
    (h : (i, j) ∈ L.shape) : i < n ∧ j < n := by
  rcases ShiftedYoungDiagram.mem_iff.mp h with ⟨hij, hj_lt⟩
  have hr0 := L.rowLen_zero_le_of_isBounded hL
  rw [ShiftedYoungDiagram.rowLen_def] at hr0
  have hsum := L.shape.isStrictPartition.add_rowLen_le_of_le (Nat.zero_le i)
    (by omega : 0 < L.shape.shape.rowLen i)
  omega

/-- Single-cell RSSPP with entry `1` at `(0, 0)`. -/
def singleOne : RowStrictShiftedPP where
  shape := ShiftedYoungDiagram.singleCell
  entry i j := if (i, j) ∈ ShiftedYoungDiagram.singleCell then 1 else 0
  entry_pos' _ _ h := by rw [ite_eq_left h]; exact Nat.one_pos
  row_strict' i _ _ _ _ hj₂ := by
    rcases ShiftedYoungDiagram.mem_iff_lt_add_rowLen.mp hj₂ with ⟨_, hlt⟩
    rcases Nat.eq_zero_or_pos i with rfl | hipos
    · rw [ShiftedYoungDiagram.singleCell_rowLen_zero] at hlt; omega
    · rw [ShiftedYoungDiagram.rowLen_eq_zero_of_numRows_le
        (by rw [ShiftedYoungDiagram.singleCell_numRows]; omega)] at hlt; omega
  col_weak' _ i₂ _ hi₁₂ hi₂ := by
    rcases ShiftedYoungDiagram.mem_iff_lt_add_rowLen.mp hi₂ with ⟨_, hlt⟩
    rw [ShiftedYoungDiagram.rowLen_eq_zero_of_numRows_le
      (by rw [ShiftedYoungDiagram.singleCell_numRows]; omega)] at hlt; omega
  zeros' _ _ h := ite_eq_right h

@[simp] theorem singleOne_shape : singleOne.shape = ShiftedYoungDiagram.singleCell := (rfl)

/-- `RowStrictShiftedPP` is nontrivial (`empty ≠ singleOne`). -/
instance instNontrivial : Nontrivial RowStrictShiftedPP :=
  ⟨⟨empty, singleOne, fun h ↦ by
    have hc := congrArg (fun L ↦ L.shape.card) h
    simp only [empty_shape, singleOne_shape, ShiftedYoungDiagram.card_bot,
      ShiftedYoungDiagram.card_singleCell] at hc
    omega⟩⟩

/-- Every `RowStrictShiftedPP` with entries `≤ n` becomes a `ColumnStrictShiftedPP` with top row
`≤ n` and entries `≤ n + 1` after reversing entries `(v ↦ n + 1 - v)` and transposing across the
anti-diagonal, or directly via row-prefix filtering on `Fin n → Fin n → Fin (n + 1)`. -/
def ofTableAux {n : ℕ} (g : Fin n → Fin n → Fin (n + 1))
    (hzero : ∀ i j : Fin n, j.val < i.val → (g i j).val = 0)
    (hrow : ∀ i j₁ j₂ : Fin n, i.val ≤ j₁.val → j₁.val < j₂.val → 0 < (g i j₂).val →
      (g i j₂).val < (g i j₁).val)
    (hcol : ∀ i₁ i₂ j : Fin n, i₁.val < i₂.val → i₁.val ≤ j.val → 0 < (g i₂ j).val →
      (g i₂ j).val ≤ (g i₁ j).val) : RowStrictShiftedPP :=
  let rowSet (i : Fin n) : Finset (Fin n) :=
    Finset.univ.filter fun j : Fin n ↦ i.val ≤ j.val ∧ 0 < (g i j).val
  have hpref : ∀ i j₁ j₂ : Fin n, i.val ≤ j₁.val → j₁.val ≤ j₂.val →
      j₂ ∈ rowSet i → j₁ ∈ rowSet i := fun i j₁ j₂ hij₁ hj₁₂ hj₂ ↦ by
    rcases Finset.mem_filter.mp hj₂ with ⟨_, _, hpos₂⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij₁, ?_⟩
    exact (eq_or_lt_of_le hj₁₂).elim (fun h ↦ Fin.ext h ▸ hpos₂)
      fun hlt ↦ hpos₂.trans (hrow i j₁ j₂ hij₁ hlt hpos₂)
  have hmem_iff : ∀ i j : Fin n, i.val ≤ j.val →
      (0 < (g i j).val ↔ j.val < i.val + (rowSet i).card) := fun i j hij ↦ by
    have hcard : (rowSet i).card =
        ((Finset.Ico i.val n).filter fun k ↦ ∃ hk : k < n, 0 < (g i ⟨k, hk⟩).val).card :=
      Finset.card_bij (fun x _ ↦ x.val)
        (fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hx).2.1,
          x.isLt⟩, x.isLt, (Finset.mem_filter.mp hx).2.2⟩)
        (fun _ _ _ _ h ↦ Fin.ext h) fun k hk ↦ by
          rcases Finset.mem_filter.mp hk with ⟨hk_ico, hk_n, hpos⟩
          exact ⟨⟨k, hk_n⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (Finset.mem_Ico.mp hk_ico).1, hpos⟩, rfl⟩
    refine ⟨fun hpos ↦ ?_, fun hlt ↦ ?_⟩
    · have hsub : Finset.Ico i.val (j.val + 1) ⊆
          (Finset.Ico i.val n).filter fun k ↦ ∃ hk : k < n, 0 < (g i ⟨k, hk⟩).val := fun k hk ↦ by
        rcases Finset.mem_Ico.mp hk with ⟨hik, hkj⟩
        have hk_n : k < n := (Nat.lt_succ_iff.mp hkj).trans_lt j.isLt
        have hkj_mem := hpref i ⟨k, hk_n⟩ j hik (Nat.lt_succ_iff.mp hkj)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij, hpos⟩)
        exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hik, hk_n⟩, hk_n,
          (Finset.mem_filter.mp hkj_mem).2.2⟩
      have hc := Finset.card_le_card hsub; rw [Nat.card_Ico, ← hcard] at hc; omega
    · by_contra hzero'
      have hsub : rowSet i ⊆ Finset.univ.filter fun x : Fin n ↦ i.val ≤ x.val ∧ x.val < j.val :=
        fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2.1, by
          by_contra hge
          exact hzero' (Finset.mem_filter.mp (hpref i j x hij (not_lt.mp hge) hx)).2.2⟩
      have hc := Finset.card_le_card hsub
      have hc2 : (Finset.univ.filter fun x : Fin n ↦ i.val ≤ x.val ∧ x.val < j.val).card ≤
          (Finset.Ico i.val j.val).card := by
        rw [← Finset.card_image_of_injective _ Fin.val_injective]
        exact Finset.card_le_card fun k hk ↦ by
          rcases Finset.mem_image.mp hk with ⟨x, hx, rfl⟩
          exact Finset.mem_Ico.mpr (Finset.mem_filter.mp hx).2
      rw [Nat.card_Ico] at hc2; omega
  have hstrict : ∀ i₁ i₂ : Fin n, i₁ < i₂ → 0 < (rowSet i₁).card →
      (rowSet i₂).card < (rowSet i₁).card := fun i₁ i₂ hi₁₂ _ ↦ by
    rcases Nat.eq_zero_or_pos (rowSet i₂).card with h0 | hpos₂; · omega
    have hsub : (rowSet i₂).card ≤ (rowSet i₁ \ {i₁}).card := Finset.card_le_card fun x hx ↦ by
      rcases Finset.mem_filter.mp hx with ⟨_, hi₂x, hpos⟩
      have hi₁x : i₁.val < x.val := (show i₁.val < i₂.val from hi₁₂).trans_le hi₂x
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₁x.le,
        hpos.trans_le (hcol i₁ i₂ x hi₁₂ hi₁x.le hpos)⟩,
        Finset.notMem_singleton.mpr (Fin.ne_of_gt hi₁x)⟩
    have hi₁_mem : i₁ ∈ rowSet i₁ := by
      obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos₂
      rcases Finset.mem_filter.mp hx with ⟨_, hi₂x, hpos⟩
      have hi₁x : i₁.val ≤ x.val := (show i₁.val < i₂.val from hi₁₂).le.trans hi₂x
      exact hpref i₁ i₁ x le_rfl hi₁x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₁x,
        hpos.trans_le (hcol i₁ i₂ x hi₁₂ hi₁x hpos)⟩)
    have := Finset.card_sdiff_add_card_eq_card (Finset.singleton_subset_iff.mpr hi₁_mem)
    rw [Finset.card_singleton] at this; omega
  have hanti : Antitone (fun i : Fin n ↦ (rowSet i).card) := fun i₁ i₂ hi₁₂ ↦ by
    rcases eq_or_lt_of_le hi₁₂ with rfl | hlt; · exact le_rfl
    rcases Nat.eq_zero_or_pos (rowSet i₁).card with h0 | hpos
    · by_contra hgt; push Not at hgt
      obtain ⟨x, hx⟩ := Finset.card_pos.mp (h0 ▸ hgt)
      rcases Finset.mem_filter.mp hx with ⟨_, hi₂x, hp⟩
      have hi₁x : i₁.val ≤ x.val := (show i₁.val < i₂.val from hlt).le.trans hi₂x
      have hx₁ : x ∈ rowSet i₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₁x,
        hp.trans_le (hcol i₁ i₂ x hlt hi₁x hp)⟩
      have := Finset.card_pos.mpr ⟨x, hx₁⟩; omega
    · exact (hstrict i₁ i₂ hlt hpos).le
  let S := ShiftedYoungDiagram.ofRowLensFin (fun i : Fin n ↦ (rowSet i).card) hanti hstrict
  have hmS : ∀ i j : ℕ, (i, j) ∈ S ↔ ∃ hi : i < n, ∃ hj : j < n, 0 < (g ⟨i, hi⟩ ⟨j, hj⟩).val :=
    fun i j ↦ by
      rw [ShiftedYoungDiagram.mem_iff_lt_add_rowLen]
      by_cases hi : i < n
      · rw [ShiftedYoungDiagram.rowLen_ofRowLensFin _ _ _ ⟨i, hi⟩]
        refine ⟨fun ⟨hij, hj_lt⟩ ↦ ?_, fun ⟨_, hj, hpos⟩ ↦ ?_⟩
        · have hmax : i + (rowSet ⟨i, hi⟩).card ≤ n := by
            have h1 := Finset.card_le_card (show rowSet ⟨i, hi⟩ ⊆ Finset.univ.filter
              (fun x : Fin n ↦ i ≤ x.val) from fun x hx ↦ Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2.1⟩)
            have h2 : (Finset.univ.filter fun x : Fin n ↦ i ≤ x.val).card ≤
                (Finset.Ico i n).card := by
              rw [← Finset.card_image_of_injective _ Fin.val_injective]
              exact Finset.card_le_card fun k hk ↦ by
                rcases Finset.mem_image.mp hk with ⟨x, hx, rfl⟩
                exact Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hx).2, x.isLt⟩
            rw [Nat.card_Ico] at h2; omega
          have hj : j < n := hj_lt.trans_le hmax
          exact ⟨hi, hj, (hmem_iff ⟨i, hi⟩ ⟨j, hj⟩ hij).mpr hj_lt⟩
        · have hij : i ≤ j := by
            by_contra hlt; rw [hzero ⟨i, hi⟩ ⟨j, hj⟩ (not_le.mp hlt)] at hpos; omega
          exact ⟨hij, (hmem_iff ⟨i, hi⟩ ⟨j, hj⟩ hij).mp hpos⟩
      · rw [ShiftedYoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ _ (not_lt.mp hi)]
        exact ⟨fun ⟨_, hj_lt⟩ ↦ by omega, fun ⟨hi', _, _⟩ ↦ absurd hi' hi⟩
  { shape := S
    entry := fun i j ↦ if hi : i < n then if hj : j < n then (g ⟨i, hi⟩ ⟨j, hj⟩).val else 0 else 0
    entry_pos' := fun i j hm ↦ by
      rcases (hmS i j).mp hm with ⟨hi, hj, hpos⟩; rw [dite_eq_left hi, dite_eq_left hj]; exact hpos
    row_strict' := fun i j₁ j₂ hij₁ hj₁₂ hm₂ ↦ by
      rcases (hmS i j₂).mp hm₂ with ⟨hi, hj₂, hpos₂⟩; have hj₁ := hj₁₂.trans hj₂
      rw [dite_eq_left hi, dite_eq_left hj₂, dite_eq_left hi, dite_eq_left hj₁]
      exact hrow ⟨i, hi⟩ ⟨j₁, hj₁⟩ ⟨j₂, hj₂⟩ hij₁ hj₁₂ hpos₂
    col_weak' := fun i₁ i₂ j hi₁₂ hm₂ ↦ by
      rcases (hmS i₂ j).mp hm₂ with ⟨hi₂, hj, hpos₂⟩
      have hi₁ := hi₁₂.trans hi₂; have hi₁j := hi₁₂.le.trans (ShiftedYoungDiagram.mem_iff.mp hm₂).1
      rw [dite_eq_left hi₂, dite_eq_left hj, dite_eq_left hi₁, dite_eq_left hj]
      exact hcol ⟨i₁, hi₁⟩ ⟨i₂, hi₂⟩ ⟨j, hj⟩ hi₁₂ hi₁j hpos₂
    zeros' := fun i j hm ↦ by
      by_cases hi : i < n
      · rw [dite_eq_left hi]; by_cases hj : j < n
        · rw [dite_eq_left hj]; by_contra hnz
          exact hm ((hmS i j).mpr ⟨hi, hj, Nat.pos_of_ne_zero hnz⟩)
        · exact dite_eq_right hj
      · exact dite_eq_right hi }

end RowStrictShiftedPP

/-- Row-strict shifted plane partitions with all entries bounded by `n`. -/
abbrev BoundedRSSPP (n : ℕ) : Type := {L : RowStrictShiftedPP // L.IsBounded n}

namespace BoundedRSSPP

/-- Grid predicate characterizing `Fin n × Fin n → Fin (n + 1)` tables arising from
`BoundedRSSPP n`. -/
def IsRSSPPTable (n : ℕ) (g : Fin n → Fin n → Fin (n + 1)) : Prop :=
  (∀ i j : Fin n, j.val < i.val → (g i j).val = 0) ∧
  (∀ i j₁ j₂ : Fin n, i.val ≤ j₁.val → j₁.val < j₂.val → 0 < (g i j₂).val →
    (g i j₂).val < (g i j₁).val) ∧
  (∀ i₁ i₂ j : Fin n, i₁.val < i₂.val → i₁.val ≤ j.val → 0 < (g i₂ j).val →
    (g i₂ j).val ≤ (g i₁ j).val)

theorem isRSSPPTable_iff {n : ℕ} {g : Fin n → Fin n → Fin (n + 1)} :
    IsRSSPPTable n g ↔
      (∀ i j : Fin n, j.val < i.val → (g i j).val = 0) ∧
      (∀ i j₁ j₂ : Fin n, i.val ≤ j₁.val → j₁.val < j₂.val → 0 < (g i j₂).val →
        (g i j₂).val < (g i j₁).val) ∧
      (∀ i₁ i₂ j : Fin n, i₁.val < i₂.val → i₁.val ≤ j.val → 0 < (g i₂ j).val →
        (g i₂ j).val ≤ (g i₁ j).val) := Iff.rfl

/-- Constructive decidability of `BoundedRSSPP.IsRSSPPTable`. -/
instance instDecidableIsRSSPPTable (n : ℕ) (g : Fin n → Fin n → Fin (n + 1)) :
    Decidable (IsRSSPPTable n g) := decidable_of_iff _ isRSSPPTable_iff.symm

/-- Equivalence between `BoundedRSSPP n` and valid `Fin n → Fin n → Fin (n + 1)` tables. -/
def equivTable (n : ℕ) :
    BoundedRSSPP n ≃ {g : Fin n → Fin n → Fin (n + 1) // IsRSSPPTable n g} where
  toFun L := ⟨fun i j ↦ ⟨L.val.entry i.val j.val, Nat.lt_succ_of_le (L.property i.val j.val)⟩,
    ⟨fun i j hji ↦ L.val.zeros fun hm ↦ by have := (ShiftedYoungDiagram.mem_iff.mp hm).1; omega,
     fun i j₁ j₂ hij₁ hj₁₂ hpos ↦
       L.val.row_strict hij₁ hj₁₂ (RowStrictShiftedPP.entry_pos_iff.mp hpos),
     fun i₁ i₂ j hi₁₂ _ hpos ↦
       L.val.col_weak hi₁₂.le (RowStrictShiftedPP.entry_pos_iff.mp hpos)⟩⟩
  invFun g := ⟨RowStrictShiftedPP.ofTableAux g.val g.property.1 g.property.2.1 g.property.2.2,
    RowStrictShiftedPP.isBounded_iff.mpr fun i j ↦ by
      dsimp only [RowStrictShiftedPP.ofTableAux]; split_ifs with hi hj
      · exact Nat.lt_succ_iff.mp (g.val ⟨i, hi⟩ ⟨j, hj⟩).isLt
      · exact Nat.zero_le n
      · exact Nat.zero_le n⟩
  left_inv L := Subtype.ext <| RowStrictShiftedPP.ext_entry fun i j ↦ by
    dsimp only [RowStrictShiftedPP.ofTableAux]; split_ifs with hi hj
    · rfl
    · symm; exact L.val.zeros fun hm ↦ hj (L.val.cell_lt_of_isBounded L.property hm).2
    · symm; exact L.val.zeros fun hm ↦ hi (L.val.cell_lt_of_isBounded L.property hm).1
  right_inv g := Subtype.ext <| funext fun i ↦ funext fun j ↦ Fin.ext <| by
    dsimp only [RowStrictShiftedPP.ofTableAux]; rw [dite_eq_left i.isLt, dite_eq_left j.isLt]

@[simp] theorem equivTable_symm_entry {n : ℕ}
    (g : {g : Fin n → Fin n → Fin (n + 1) // IsRSSPPTable n g}) (i j : ℕ) :
    ((equivTable n).symm g).val.entry i j =
      if hi : i < n then if hj : j < n then (g.val ⟨i, hi⟩ ⟨j, hj⟩).val else 0 else 0 := (rfl)

/-- Decidable equality on `BoundedRSSPP n`. -/
instance instDecidableEq (n : ℕ) : DecidableEq (BoundedRSSPP n) :=
  Equiv.decidableEq (equivTable n)

/-- Finite-type instance on `BoundedRSSPP n`. -/
instance instFintype (n : ℕ) : Fintype (BoundedRSSPP n) :=
  Fintype.ofEquiv _ (equivTable n).symm

end BoundedRSSPP

end
