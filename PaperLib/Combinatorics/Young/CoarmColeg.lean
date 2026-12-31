module

public import PaperLib.Combinatorics.SymmetricFunction.HookContent
public import TauCeti.Combinatorics.Young.OfRowLens

import PaperLib.Combinatorics.Young.HookSum

/-!
# Coarms, Colegs, and Coarm/Coleg Length Geometry on Young Diagrams

This module develops the coarm and coleg statistics of a cell in a `YoungDiagram`, dual to
`YoungDiagram.arm`, `YoungDiagram.leg`, `YoungDiagram.armLength`, and `YoungDiagram.legLength`:

1. **Coarm and coleg cell sets (`YoungDiagram.coarm`, `YoungDiagram.coleg`)**: the cells of `μ`
   strictly to the left of `c` in row `c.1` and strictly above `c` in column `c.2`, with
   definitional APIs, membership characterizations, cell-subset inclusions, self-non-membership, and
   pairwise disjointness (`disjoint_coarm_coleg`, `disjoint_coarm_arm`, `disjoint_coleg_leg`).
2. **Coarm and coleg lengths (`YoungDiagram.coarmLength`, `YoungDiagram.colegLength`)**: the
   cardinalities `min c.2 (μ.rowLen c.1)` and `min c.1 (μ.colLen c.2)`, recovering `c.2` and `c.1`
   on cells `c ∈ μ`, partitioning row and column lengths via `coarmLength + armLength + 1` and
   `colegLength + legLength + 1`, expressing `YoungDiagram.cellContent c` as
   `(μ.coarmLength c : ℤ) - (μ.colegLength c : ℤ)` alongside
   `hookLength_eq_armLength_add_legLength_add_one`, vanishing characterizations, and transposition
   duality.
3. **Row, column, and global cell-sum evaluations**: row coarm-length and column coleg-length
   binomial evaluations (`sum_row_coarmLength`, `sum_col_colegLength`), global sums equal to
   `μ.transpose.rowWeight` and `μ.rowWeight`, and the content-sum coincidence across all cells of
   `μ`.
4. **Concrete witnesses on `(5, 4, 4, 3, 2)`**: exact evaluation of coarm, coleg, arm, leg, hook
   length, content, and row weights at `(1, 2) ∈ μ`, together with a negative boundary witness at
   `(3, 4) ∉ μ` where `coarmLength`, `colegLength`, and their difference deviate from `(3, 4)`.

## Main declarations

- `YoungDiagram.coarm`, `YoungDiagram.coarm_def`, `YoungDiagram.mem_coarm`,
  `YoungDiagram.coarm_subset_cells`, `YoungDiagram.notMem_coarm_self`, `YoungDiagram.card_coarm`,
  `YoungDiagram.coarm_transpose`: coarm cell set and its membership, containment, cardinality, and
  transposition properties.
- `YoungDiagram.coleg`, `YoungDiagram.coleg_def`, `YoungDiagram.mem_coleg`,
  `YoungDiagram.coleg_subset_cells`, `YoungDiagram.notMem_coleg_self`, `YoungDiagram.card_coleg`,
  `YoungDiagram.coleg_transpose`: coleg cell set and its membership, containment, cardinality, and
  transposition properties.
- `YoungDiagram.disjoint_coarm_coleg`, `YoungDiagram.disjoint_coarm_arm`,
  `YoungDiagram.disjoint_coleg_leg`: pairwise disjointness of coarms, colegs, arms, and legs.
- `YoungDiagram.coarmLength`, `YoungDiagram.coarmLength_def`, `YoungDiagram.colegLength`,
  `YoungDiagram.colegLength_def`, `YoungDiagram.coarmLength_eq_snd`,
  `YoungDiagram.colegLength_eq_fst`, `YoungDiagram.coarmLength_add_armLength_add_one`,
  `YoungDiagram.colegLength_add_legLength_add_one`,
  `YoungDiagram.cellContent_eq_coarmLength_sub_colegLength`,
  `YoungDiagram.hookLength_eq_armLength_add_legLength_add_one`,
  `YoungDiagram.coarmLength_transpose`, `YoungDiagram.colegLength_transpose`,
  `YoungDiagram.coarmLength_eq_zero_iff`, `YoungDiagram.colegLength_eq_zero_iff`,
  `YoungDiagram.coarmLength_eq_zero_iff_of_mem`, `YoungDiagram.colegLength_eq_zero_iff_of_mem`:
  coarm and coleg lengths, row/column decompositions, content and hook-length formulas,
  transposition invariance, and vanishing criteria.
- `YoungDiagram.sum_row_coarmLength`, `YoungDiagram.sum_col_colegLength`,
  `YoungDiagram.sum_cells_coarmLength`, `YoungDiagram.sum_cells_colegLength`,
  `YoungDiagram.sum_cells_coarmLength_sub_colegLength`,
  `YoungDiagram.sum_cells_coarmLength_sub_colegLength_eq_rowWeight_sub`:
  row, column, and diagram-wide coarm/coleg sum identities.
- `YoungDiagram.coarmLength_colegLength_fiveFourFourThreeTwo_witness`,
  `YoungDiagram.coarmLength_ne_snd_of_notMem_witness`:
  concrete positive and negative witnesses on `ofRowLensFin ![5, 4, 4, 3, 2]`.

## References

* I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, 2nd ed. (1995), Chapter VI.
* R. P. Stanley, *Enumerative Combinatorics*, Vol. 2 (1999), Chapter 7.
* Gypsy Akhyar, Yifan Guo, Lihexuan Yuan, *From boxes to polynomials: a story of
  generalisation*, arXiv:2203.00223 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace YoungDiagram

/-! ### Coarm and coleg cell sets and lengths -/

/-- The **coarm** of a cell `c` in a Young diagram `μ`: the finite set of cells of `μ` lying
strictly to the left of `c` in row `c.1`. -/
def coarm (μ : YoungDiagram) (c : ℕ × ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (min c.2 (μ.rowLen c.1))).map
    ⟨fun j ↦ (c.1, j), fun _ _ h ↦ by simpa using h⟩

/-- The **coleg** of a cell `c` in a Young diagram `μ`: the finite set of cells of `μ` lying
strictly above `c` in column `c.2`. -/
def coleg (μ : YoungDiagram) (c : ℕ × ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (min c.1 (μ.colLen c.2))).map
    ⟨fun i ↦ (i, c.2), fun _ _ h ↦ by simpa using h⟩

/-- The **coarm length** of a cell `c` in a Young diagram `μ`: the number of cells of `μ`
strictly to the left of `c` in row `c.1`. -/
def coarmLength (μ : YoungDiagram) (c : ℕ × ℕ) : ℕ :=
  min c.2 (μ.rowLen c.1)

/-- The **coleg length** of a cell `c` in a Young diagram `μ`: the number of cells of `μ`
strictly above `c` in column `c.2`. -/
def colegLength (μ : YoungDiagram) (c : ℕ × ℕ) : ℕ :=
  min c.1 (μ.colLen c.2)

/-- Definitional formula for `YoungDiagram.coarm`. -/
theorem coarm_def (μ : YoungDiagram) (c : ℕ × ℕ) :
    μ.coarm c = (Finset.range (min c.2 (μ.rowLen c.1))).map
      ⟨fun j ↦ (c.1, j), fun _ _ h ↦ by simpa using h⟩ :=
  (rfl)

/-- Definitional formula for `YoungDiagram.coleg`. -/
theorem coleg_def (μ : YoungDiagram) (c : ℕ × ℕ) :
    μ.coleg c = (Finset.range (min c.1 (μ.colLen c.2))).map
      ⟨fun i ↦ (i, c.2), fun _ _ h ↦ by simpa using h⟩ :=
  (rfl)

/-- Definitional formula for `YoungDiagram.coarmLength`. -/
theorem coarmLength_def (μ : YoungDiagram) (c : ℕ × ℕ) :
    μ.coarmLength c = min c.2 (μ.rowLen c.1) :=
  (rfl)

/-- Definitional formula for `YoungDiagram.colegLength`. -/
theorem colegLength_def (μ : YoungDiagram) (c : ℕ × ℕ) :
    μ.colegLength c = min c.1 (μ.colLen c.2) :=
  (rfl)

/-- Membership in `μ.coarm c`: `d` lies in `μ.coarm c` if and only if `d ∈ μ`, `d` lies in row
`c.1`, and `d.2 < c.2`. -/
@[simp, grind =]
theorem mem_coarm {μ : YoungDiagram} {c d : ℕ × ℕ} :
    d ∈ μ.coarm c ↔ d ∈ μ ∧ d.1 = c.1 ∧ d.2 < c.2 := by
  obtain ⟨a, b⟩ := d
  simp only [coarm_def, Finset.mem_map, Finset.mem_range, lt_min_iff,
    _root_.YoungDiagram.mem_iff_lt_rowLen]
  constructor
  · rintro ⟨j, ⟨hj₁, hj₂⟩, hEq⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
    exact ⟨hj₂, rfl, hj₁⟩
  · rintro ⟨hb, rfl, hc⟩
    exact ⟨b, ⟨hc, hb⟩, rfl⟩

/-- Membership in `μ.coleg c`: `d` lies in `μ.coleg c` if and only if `d ∈ μ`, `d` lies in
column `c.2`, and `d.1 < c.1`. -/
@[simp, grind =]
theorem mem_coleg {μ : YoungDiagram} {c d : ℕ × ℕ} :
    d ∈ μ.coleg c ↔ d ∈ μ ∧ d.2 = c.2 ∧ d.1 < c.1 := by
  obtain ⟨a, b⟩ := d
  simp only [coleg_def, Finset.mem_map, Finset.mem_range, lt_min_iff,
    _root_.YoungDiagram.mem_iff_lt_colLen]
  constructor
  · rintro ⟨i, ⟨hi₁, hi₂⟩, hEq⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
    exact ⟨hi₂, rfl, hi₁⟩
  · rintro ⟨ha, rfl, hc⟩
    exact ⟨a, ⟨hc, ha⟩, rfl⟩

/-- Every cell in the coarm of `c` belongs to `μ`. -/
theorem coarm_subset_cells {μ : YoungDiagram} {c : ℕ × ℕ} : μ.coarm c ⊆ μ.cells :=
  fun _ hd ↦ (mem_coarm.mp hd).1

/-- Every cell in the coleg of `c` belongs to `μ`. -/
theorem coleg_subset_cells {μ : YoungDiagram} {c : ℕ × ℕ} : μ.coleg c ⊆ μ.cells :=
  fun _ hd ↦ (mem_coleg.mp hd).1

/-- No cell belongs to its own coarm. -/
theorem notMem_coarm_self {μ : YoungDiagram} {c : ℕ × ℕ} : c ∉ μ.coarm c := by
  simp

/-- No cell belongs to its own coleg. -/
theorem notMem_coleg_self {μ : YoungDiagram} {c : ℕ × ℕ} : c ∉ μ.coleg c := by
  simp

/-- The coarm and coleg of any cell are disjoint. -/
theorem disjoint_coarm_coleg {μ : YoungDiagram} {c : ℕ × ℕ} :
    Disjoint (μ.coarm c) (μ.coleg c) :=
  Finset.disjoint_left.mpr fun _ hd hd' ↦ by
    simp only [mem_coarm, mem_coleg] at hd hd'
    omega

/-- The coarm and arm of any cell are disjoint. -/
theorem disjoint_coarm_arm {μ : YoungDiagram} {c : ℕ × ℕ} :
    Disjoint (μ.coarm c) (μ.arm c) :=
  Finset.disjoint_left.mpr fun _ hd hd' ↦ by
    simp only [mem_coarm, mem_arm] at hd hd'
    omega

/-- The coleg and leg of any cell are disjoint. -/
theorem disjoint_coleg_leg {μ : YoungDiagram} {c : ℕ × ℕ} :
    Disjoint (μ.coleg c) (μ.leg c) :=
  Finset.disjoint_left.mpr fun _ hd hd' ↦ by
    simp only [mem_coleg, mem_leg] at hd hd'
    omega

/-- The cardinality of `μ.coarm c` equals `μ.coarmLength c`. -/
@[simp, grind =]
theorem card_coarm (μ : YoungDiagram) (c : ℕ × ℕ) : (μ.coarm c).card = μ.coarmLength c := by
  simp only [coarm_def, Finset.card_map, Finset.card_range, coarmLength_def]

/-- The cardinality of `μ.coleg c` equals `μ.colegLength c`. -/
@[simp, grind =]
theorem card_coleg (μ : YoungDiagram) (c : ℕ × ℕ) : (μ.coleg c).card = μ.colegLength c := by
  simp only [coleg_def, Finset.card_map, Finset.card_range, colegLength_def]

/-! ### Identities on diagram cells, content, hook length, and transposition -/

/-- For any cell `c ∈ μ`, `μ.coarmLength c` equals the column coordinate `c.2`. -/
theorem coarmLength_eq_snd {μ : YoungDiagram} {c : ℕ × ℕ} (hc : c ∈ μ) :
    μ.coarmLength c = c.2 := by
  rw [coarmLength_def, Nat.min_eq_left (mem_iff_lt_rowLen.mp hc).le]

open Finset in
/-- In any labelling of a Young diagram, the labels strictly to the left of a given
cell in its row are counted by the column index of the cell. -/
theorem card_filter_row_eq_col_lt {μ : YoungDiagram}
    {ι : Type*} [Fintype ι] (e : ι ≃ ↥μ.cells) (u : ↥μ.cells) :
    (univ.filter fun j ↦ (e j).val.1 = u.val.1 ∧ (e j).val.2 < u.val.2).card = u.val.2 := by
  have he : μ.coarm u.val = μ.cells.filter fun d ↦
      d.1 = u.val.1 ∧ d.2 < u.val.2 := by ext; simp [mem_coarm]
  conv_rhs => rw [← coarmLength_eq_snd u.property, ← card_coarm, he]
  rw [card_filter, card_filter, ← sum_coe_sort μ.cells]
  exact e.sum_comp (fun j ↦ if j.val.1 = u.val.1 ∧ j.val.2 < u.val.2 then 1 else 0)

/-- For any cell `c ∈ μ`, `μ.colegLength c` equals the row coordinate `c.1`. -/
theorem colegLength_eq_fst {μ : YoungDiagram} {c : ℕ × ℕ} (hc : c ∈ μ) :
    μ.colegLength c = c.1 := by
  rw [colegLength_def, Nat.min_eq_left (mem_iff_lt_colLen.mp hc).le]

/-- For any cell `c ∈ μ`, its coarm length, arm length, and `1` sum to the row length
`μ.rowLen c.1`. -/
theorem coarmLength_add_armLength_add_one {μ : YoungDiagram} {c : ℕ × ℕ} (hc : c ∈ μ) :
    μ.coarmLength c + μ.armLength c + 1 = μ.rowLen c.1 := by
  have hrow : c.2 < μ.rowLen c.1 := mem_iff_lt_rowLen.mp hc
  rw [coarmLength_eq_snd hc, armLength_def]
  omega

/-- For any cell `c ∈ μ`, its coleg length, leg length, and `1` sum to the column length
`μ.colLen c.2`. -/
theorem colegLength_add_legLength_add_one {μ : YoungDiagram} {c : ℕ × ℕ} (hc : c ∈ μ) :
    μ.colegLength c + μ.legLength c + 1 = μ.colLen c.2 := by
  have hcol : c.1 < μ.colLen c.2 := mem_iff_lt_colLen.mp hc
  rw [colegLength_eq_fst hc, legLength_def]
  omega

/-- For any cell `c ∈ μ`, `cellContent c` equals
`(μ.coarmLength c : ℤ) - (μ.colegLength c : ℤ)`. -/
theorem cellContent_eq_coarmLength_sub_colegLength {μ : YoungDiagram} {c : ℕ × ℕ} (hc : c ∈ μ) :
    cellContent c = (μ.coarmLength c : ℤ) - (μ.colegLength c : ℤ) := by
  rw [cellContent_def, coarmLength_eq_snd hc, colegLength_eq_fst hc]

/-- The hook length of any cell `c` in `μ` equals `μ.armLength c + μ.legLength c + 1`. -/
theorem hookLength_eq_armLength_add_legLength_add_one (μ : YoungDiagram) (c : ℕ × ℕ) :
    μ.hookLength c = μ.armLength c + μ.legLength c + 1 :=
  hookLength_def μ c

/-- Transposition exchanges coarms with colegs: the coarm of `c` in `μ.transpose` is the
coordinate swap of the coleg of `c.swap` in `μ`. -/
@[simp, grind =]
theorem coarm_transpose (μ : YoungDiagram) (c : ℕ × ℕ) :
    μ.transpose.coarm c = (μ.coleg c.swap).map (Equiv.prodComm ℕ ℕ).toEmbedding := by
  ext d
  rw [Finset.mem_map_equiv]
  simp [_root_.YoungDiagram.mem_transpose]

/-- Transposition exchanges colegs with coarms: the coleg of `c` in `μ.transpose` is the
coordinate swap of the coarm of `c.swap` in `μ`. -/
@[simp, grind =]
theorem coleg_transpose (μ : YoungDiagram) (c : ℕ × ℕ) :
    μ.transpose.coleg c = (μ.coarm c.swap).map (Equiv.prodComm ℕ ℕ).toEmbedding := by
  ext d
  rw [Finset.mem_map_equiv]
  simp [_root_.YoungDiagram.mem_transpose]

/-- Transposition exchanges coarm lengths with coleg lengths. -/
@[simp, grind =]
theorem coarmLength_transpose (μ : YoungDiagram) (c : ℕ × ℕ) :
    μ.transpose.coarmLength c = μ.colegLength c.swap := by
  simp [coarmLength_def, colegLength_def]

/-- Transposition exchanges coleg lengths with coarm lengths. -/
@[simp, grind =]
theorem colegLength_transpose (μ : YoungDiagram) (c : ℕ × ℕ) :
    μ.transpose.colegLength c = μ.coarmLength c.swap := by
  simp [coarmLength_def, colegLength_def]

/-- A cell `c` has coarm length `0` in `μ` if and only if `c.2 = 0` or row `c.1` is empty
(`(c.1, 0) ∉ μ`). -/
theorem coarmLength_eq_zero_iff {μ : YoungDiagram} {c : ℕ × ℕ} :
    μ.coarmLength c = 0 ↔ c.2 = 0 ∨ (c.1, 0) ∉ μ := by
  rw [coarmLength_def, _root_.YoungDiagram.mem_iff_lt_rowLen]
  omega

/-- A cell `c` has coleg length `0` in `μ` if and only if `c.1 = 0` or column `c.2` is empty
(`(0, c.2) ∉ μ`). -/
theorem colegLength_eq_zero_iff {μ : YoungDiagram} {c : ℕ × ℕ} :
    μ.colegLength c = 0 ↔ c.1 = 0 ∨ (0, c.2) ∉ μ := by
  rw [colegLength_def, _root_.YoungDiagram.mem_iff_lt_colLen]
  omega

/-- For a cell `c ∈ μ`, `μ.coarmLength c = 0` if and only if `c.2 = 0`. -/
theorem coarmLength_eq_zero_iff_of_mem {μ : YoungDiagram} {c : ℕ × ℕ} (hc : c ∈ μ) :
    μ.coarmLength c = 0 ↔ c.2 = 0 := by
  rw [coarmLength_eq_snd hc]

/-- For a cell `c ∈ μ`, `μ.colegLength c = 0` if and only if `c.1 = 0`. -/
theorem colegLength_eq_zero_iff_of_mem {μ : YoungDiagram} {c : ℕ × ℕ} (hc : c ∈ μ) :
    μ.colegLength c = 0 ↔ c.1 = 0 := by
  rw [colegLength_eq_fst hc]

/-! ### Row, column, and global coarm/coleg sum identities -/

/-- Summing the coarm lengths across row `i` of `μ` yields `(μ.rowLen i).choose 2`. -/
@[simp, grind =]
theorem sum_row_coarmLength (μ : YoungDiagram) (i : ℕ) :
    ∑ j ∈ Finset.range (μ.rowLen i), μ.coarmLength (i, j) = (μ.rowLen i).choose 2 := by
  have hcongr : ∑ j ∈ Finset.range (μ.rowLen i), μ.coarmLength (i, j) =
      ∑ j ∈ Finset.range (μ.rowLen i), j :=
    Finset.sum_congr rfl fun j hj ↦
      coarmLength_eq_snd (mem_iff_lt_rowLen.mpr (Finset.mem_range.mp hj))
  rw [hcongr, Finset.sum_range_id, Nat.choose_two_right]

/-- Summing the coleg lengths down column `j` of `μ` yields `(μ.colLen j).choose 2`. -/
@[simp, grind =]
theorem sum_col_colegLength (μ : YoungDiagram) (j : ℕ) :
    ∑ i ∈ Finset.range (μ.colLen j), μ.colegLength (i, j) = (μ.colLen j).choose 2 := by
  rw [← μ.rowLen_transpose j, ← μ.transpose.sum_row_coarmLength j]
  exact Finset.sum_congr rfl fun i _ ↦ (μ.coarmLength_transpose (j, i)).symm

/-- The sum of coarm lengths over all cells of `μ` equals `μ.transpose.rowWeight`. -/
theorem sum_cells_coarmLength (μ : YoungDiagram) :
    ∑ c ∈ μ.cells, μ.coarmLength c = μ.transpose.rowWeight := by
  rw [μ.sum_cells_eq_sum_range le_rfl, μ.transpose.rowWeight_eq_sum_range_rowLen_zero,
    rowLen_transpose]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [sum_row_coarmLength, colLen_transpose]

/-- The sum of coleg lengths over all cells of `μ` equals `μ.rowWeight`. -/
theorem sum_cells_colegLength (μ : YoungDiagram) :
    ∑ c ∈ μ.cells, μ.colegLength c = μ.rowWeight := by
  rw [μ.sum_cells_eq_sum_range_col le_rfl, μ.rowWeight_eq_sum_range_rowLen_zero]
  exact Finset.sum_congr rfl fun j _ ↦ μ.sum_col_colegLength j

/-- Over `ℤ`, the total difference between coarm length and coleg length across `μ.cells` equals
the sum of cell contents `cellContent c`. -/
theorem sum_cells_coarmLength_sub_colegLength (μ : YoungDiagram) :
    ∑ c ∈ μ.cells, ((μ.coarmLength c : ℤ) - (μ.colegLength c : ℤ)) =
      ∑ c ∈ μ.cells, cellContent c :=
  Finset.sum_congr rfl fun _ hc ↦
    (cellContent_eq_coarmLength_sub_colegLength ((mem_cells _).mp hc)).symm

/-- Over `ℤ`, the total difference between coarm length and coleg length across `μ.cells` equals
`(μ.transpose.rowWeight : ℤ) - (μ.rowWeight : ℤ)`. -/
theorem sum_cells_coarmLength_sub_colegLength_eq_rowWeight_sub (μ : YoungDiagram) :
    ∑ c ∈ μ.cells, ((μ.coarmLength c : ℤ) - (μ.colegLength c : ℤ)) =
      (μ.transpose.rowWeight : ℤ) - (μ.rowWeight : ℤ) := by
  rw [sum_cells_coarmLength_sub_colegLength, sum_cellContent_cells]

/-! ### Concrete witnesses on `(5, 4, 4, 3, 2)` -/

/-- Concrete positive witness on `μ = ofRowLensFin ![5, 4, 4, 3, 2]` at cell `(1, 2)`: verifies
membership, `coarmLength = 2`, `colegLength = 1`, `armLength = 1`, `legLength = 2`,
`hookLength = 4`, `cellContent = 1 = coarmLength - colegLength`, `card = 18`, `rowWeight = 29`, and
`transpose.rowWeight = 26`. -/
theorem coarmLength_colegLength_fiveFourFourThreeTwo_witness :
    let μ := ofRowLensFin ![5, 4, 4, 3, 2] (Fin.antitone_iff_succ_le.mpr (by decide))
    (1, 2) ∈ μ ∧
      μ.coarmLength (1, 2) = 2 ∧
      μ.colegLength (1, 2) = 1 ∧
      μ.armLength (1, 2) = 1 ∧
      μ.legLength (1, 2) = 2 ∧
      μ.hookLength (1, 2) = 4 ∧
      cellContent (1, 2) = 1 ∧
      (μ.coarmLength (1, 2) : ℤ) - (μ.colegLength (1, 2) : ℤ) = cellContent (1, 2) ∧
      μ.card = 18 ∧
      μ.rowWeight = 29 ∧
      μ.transpose.rowWeight = 26 := by
  dsimp only
  set μ := ofRowLensFin ![5, 4, 4, 3, 2] (Fin.antitone_iff_succ_le.mpr (by decide))
  have hrow : ∀ k : Fin 5, μ.rowLen k = ![5, 4, 4, 3, 2] k := rowLen_ofRowLensFin _ _
  have hrow1 : μ.rowLen 1 = 4 := hrow 1
  have hmem : (1, 2) ∈ μ := by
    rw [mem_iff_lt_rowLen, hrow1]
    decide
  have hcol2 : μ.colLen 2 = 4 := by
    refine eq_of_forall_lt_iff fun i ↦ ?_
    rw [← mem_iff_lt_colLen, mem_iff_lt_rowLen]
    rcases Nat.lt_or_ge i 5 with hi | hi
    · rw [show μ.rowLen i = ![5, 4, 4, 3, 2] ⟨i, hi⟩ from hrow ⟨i, hi⟩]
      exact (by decide : ∀ k : Fin 5, 2 < ![5, 4, 4, 3, 2] k ↔ (k : ℕ) < 4) ⟨i, hi⟩
    · rw [show μ.rowLen i = 0 from rowLen_ofRowLensFin_eq_zero_of_le _ _ hi]
      omega
  have hcoarm : μ.coarmLength (1, 2) = 2 := coarmLength_eq_snd hmem
  have hcoleg : μ.colegLength (1, 2) = 1 := colegLength_eq_fst hmem
  have harm : μ.armLength (1, 2) = 1 := by
    rw [armLength_def, hrow1]
    decide
  have hleg : μ.legLength (1, 2) = 2 := by
    rw [legLength_def, hcol2]
    decide
  have hhook : μ.hookLength (1, 2) = 4 := by
    rw [hookLength_eq_armLength_add_legLength_add_one, harm, hleg]
  have hcont : cellContent (1, 2) = 1 := by
    rw [cellContent_mk]
    norm_num
  have hdiff : (μ.coarmLength (1, 2) : ℤ) - (μ.colegLength (1, 2) : ℤ) = cellContent (1, 2) :=
    (cellContent_eq_coarmLength_sub_colegLength hmem).symm
  have hcard : μ.card = 18 := by
    rw [card_ofRowLensFin]
    decide
  have hcol0 : μ.colLen 0 ≤ 5 := colLen_zero_ofRowLensFin_le _ _
  have hrw : μ.rowWeight = 29 := by
    rw [rowWeight_eq_sum_mul_rowLen hcol0,
      ← Fin.sum_univ_eq_sum_range (fun i ↦ i * μ.rowLen i) 5]
    simp_rw [hrow]
    decide
  have htrw : μ.transpose.rowWeight = 26 := by
    rw [rowWeight_eq_sum_choose_colLen (by simpa [rowLen_transpose] using hcol0),
      ← Fin.sum_univ_eq_sum_range (fun j ↦ (μ.transpose.colLen j).choose 2) 5]
    simp_rw [colLen_transpose, hrow]
    decide
  exact ⟨hmem, hcoarm, hcoleg, harm, hleg, hhook, hcont, hdiff, hcard, hrw, htrw⟩

/-- Concrete negative witness on `μ = ofRowLensFin ![5, 4, 4, 3, 2]` at `(3, 4) ∉ μ`: outside the
diagram, `μ.coarmLength (3, 4) = 3 ≠ (3, 4).2`, `μ.colegLength (3, 4) = 1 ≠ (3, 4).1`, and
`(μ.coarmLength (3, 4) : ℤ) - (μ.colegLength (3, 4) : ℤ) ≠ cellContent (3, 4)`. -/
theorem coarmLength_ne_snd_of_notMem_witness :
    let μ := ofRowLensFin ![5, 4, 4, 3, 2] (Fin.antitone_iff_succ_le.mpr (by decide))
    (3, 4) ∉ μ ∧
      μ.coarmLength (3, 4) = 3 ∧
      μ.coarmLength (3, 4) ≠ (3, 4).2 ∧
      μ.colegLength (3, 4) = 1 ∧
      μ.colegLength (3, 4) ≠ (3, 4).1 ∧
      (μ.coarmLength (3, 4) : ℤ) - (μ.colegLength (3, 4) : ℤ) ≠ cellContent (3, 4) := by
  dsimp only
  set μ := ofRowLensFin ![5, 4, 4, 3, 2] (Fin.antitone_iff_succ_le.mpr (by decide))
  have hrow : ∀ k : Fin 5, μ.rowLen k = ![5, 4, 4, 3, 2] k := rowLen_ofRowLensFin _ _
  have hrow3 : μ.rowLen 3 = 3 := hrow 3
  have hnmem : (3, 4) ∉ μ := by
    rw [mem_iff_lt_rowLen, hrow3]
    omega
  have hcol4 : μ.colLen 4 = 1 := by
    refine eq_of_forall_lt_iff fun i ↦ ?_
    rw [← mem_iff_lt_colLen, mem_iff_lt_rowLen]
    rcases Nat.lt_or_ge i 5 with hi | hi
    · rw [show μ.rowLen i = ![5, 4, 4, 3, 2] ⟨i, hi⟩ from hrow ⟨i, hi⟩]
      exact (by decide : ∀ k : Fin 5, 4 < ![5, 4, 4, 3, 2] k ↔ (k : ℕ) < 1) ⟨i, hi⟩
    · rw [show μ.rowLen i = 0 from rowLen_ofRowLensFin_eq_zero_of_le _ _ hi]
      omega
  have hcoarm : μ.coarmLength (3, 4) = 3 := by
    rw [coarmLength_def, hrow3]
    decide
  have hcoleg : μ.colegLength (3, 4) = 1 := by
    rw [colegLength_def, hcol4]
    decide
  have hdiff : (μ.coarmLength (3, 4) : ℤ) - (μ.colegLength (3, 4) : ℤ) ≠ cellContent (3, 4) := by
    rw [hcoarm, hcoleg, cellContent_mk]
    norm_num
  exact ⟨hnmem, hcoarm, by omega, hcoleg, by omega, hdiff⟩

end YoungDiagram
