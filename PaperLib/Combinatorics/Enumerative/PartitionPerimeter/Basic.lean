module

public import PaperLib.Combinatorics.Enumerative.PartitionStats

/-!
# Perimeter of Young Diagrams and Integer Partitions

This module defines the perimeter of a Young diagram and of an integer partition and establishes
their fundamental extremal, conjugation, and quadratic size properties:

1. **Young diagram perimeter (`YoungDiagram.perimeter`)**: Defined as `0` for the empty diagram
   `⊥` and `μ.rowLen 0 + μ.colLen 0 - 1` otherwise (the length of the boundary walk along the
   bounding rectangle, or the hook length of `(0, 0)`). Proves zero/positivity characterizations,
   transposition invariance (`μ.transpose.perimeter = μ.perimeter`), bounding-rectangle upper
   bounds on `μ.rowLen 0` and `μ.colLen 0`, and `μ.card ≤ μ.perimeter ^ 2`.
2. **Partition perimeter (`Nat.Partition.perimeter`)**: Defined as
   `(YoungDiagram.ofPartition p).perimeter`. Expresses `p.perimeter` in terms of
   `p.largestPart + p.parts.card - 1`, proves conjugation invariance
   (`p.conjugate.perimeter = p.perimeter`), compatibility with `TauCeti.shapePartition`,
   and the quadratic bound `n ≤ p.perimeter ^ 2` for `p : n.Partition`.

## Main declarations

- `YoungDiagram.perimeter`, `YoungDiagram.perimeter_def`, `YoungDiagram.perimeter_eq_ite`,
  `YoungDiagram.perimeter_bot`, `YoungDiagram.perimeter_of_ne_bot`: definition and basic
  unfoldings of Young diagram perimeter.
- `YoungDiagram.perimeter_pos_iff`, `YoungDiagram.perimeter_eq_zero_iff`,
  `YoungDiagram.perimeter_transpose`, `YoungDiagram.perimeter_add_one_of_ne_bot`,
  `YoungDiagram.rowLen_zero_le_perimeter`, `YoungDiagram.colLen_zero_le_perimeter`,
  `YoungDiagram.card_le_perimeter_sq`: positivity, transposition invariance, bounding-rectangle
  inequalities, and quadratic cell bound.
- `Nat.Partition.perimeter`, `Nat.Partition.perimeter_def`, `Nat.Partition.perimeter_zero`:
  definition and empty-partition evaluation of partition perimeter.
- `Nat.Partition.perimeter_eq_largestPart_add_card_sub_one`, `Nat.Partition.perimeter_add_one`,
  `Nat.Partition.perimeter_eq_zero_iff`, `Nat.Partition.perimeter_pos`,
  `Nat.Partition.perimeter_pos_iff`, `Nat.Partition.largestPart_le_perimeter`,
  `Nat.Partition.card_parts_le_perimeter`, `Nat.Partition.perimeter_conjugate`,
  `Nat.Partition.perimeter_shapePartition`, `Nat.Partition.le_perimeter_sq`: partition perimeter
  formulas, conjugation invariance, and quadratic size bound.

## References

* Hunter Waldron, *A combinatorial proof of a partition perimeter inequality*, arXiv:2302.00645
  (2023) (source licensed under CC BY 4.0).
-/

public section

namespace YoungDiagram

private theorem cells_eq_empty_iff {μ : YoungDiagram} : μ.cells = ∅ ↔ μ = ⊥ := by
  constructor
  · intro h
    exact YoungDiagram.ext h
  · rintro rfl
    rfl

private theorem rowLen_zero_pos_of_ne_bot {μ : YoungDiagram} (hμ : μ ≠ ⊥) :
    0 < μ.rowLen 0 := by
  have hne : μ.cells.Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty]
    exact mt cells_eq_empty_iff.mp hμ
  obtain ⟨⟨i, j⟩, hij⟩ := hne
  exact mem_iff_lt_rowLen.mp (μ.up_left_mem (Nat.zero_le i) (Nat.zero_le j) hij)

private theorem colLen_zero_pos_of_ne_bot {μ : YoungDiagram} (hμ : μ ≠ ⊥) :
    0 < μ.colLen 0 := by
  have hne : μ.cells.Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty]
    exact mt cells_eq_empty_iff.mp hμ
  obtain ⟨⟨i, j⟩, hij⟩ := hne
  exact mem_iff_lt_colLen.mp (μ.up_left_mem (Nat.zero_le i) (Nat.zero_le j) hij)

private theorem transpose_eq_bot_iff {μ : YoungDiagram} : μ.transpose = ⊥ ↔ μ = ⊥ := by
  constructor
  · intro h
    have hcard : μ.card = 0 := by
      rw [← card_transpose, h]
      rfl
    exact YoungDiagram.ext (Finset.card_eq_zero.mp hcard)
  · rintro rfl
    ext c
    simp

/-- The perimeter of a Young diagram `μ`, equal to `0` if `μ = ⊥` and
`μ.rowLen 0 + μ.colLen 0 - 1` otherwise. -/
def perimeter (μ : YoungDiagram) : ℕ :=
  if μ.cells = ∅ then 0 else μ.rowLen 0 + μ.colLen 0 - 1

/-- Definitional unfolding of `YoungDiagram.perimeter`. -/
theorem perimeter_def (μ : YoungDiagram) :
    μ.perimeter = if μ.cells = ∅ then 0 else μ.rowLen 0 + μ.colLen 0 - 1 := by
  rfl

/-- Conditional unfolding of `YoungDiagram.perimeter` in terms of `μ = ⊥`. -/
theorem perimeter_eq_ite (μ : YoungDiagram) [Decidable (μ = ⊥)] :
    μ.perimeter = if μ = ⊥ then 0 else μ.rowLen 0 + μ.colLen 0 - 1 := by
  rw [perimeter_def]
  by_cases h : μ = ⊥
  · simp [h]
  · simp [h, (cells_eq_empty_iff.not.mpr h)]

/-- The empty Young diagram has perimeter `0`. -/
@[simp]
theorem perimeter_bot : (⊥ : YoungDiagram).perimeter = 0 := by
  rw [perimeter_def]
  simp

/-- For a nonempty Young diagram `μ`, `μ.perimeter = μ.rowLen 0 + μ.colLen 0 - 1`. -/
theorem perimeter_of_ne_bot {μ : YoungDiagram} (hμ : μ ≠ ⊥) :
    μ.perimeter = μ.rowLen 0 + μ.colLen 0 - 1 := by
  rw [perimeter_def, ite_eq_right_iff.mpr fun h ↦ absurd (cells_eq_empty_iff.mp h) hμ]

/-- A Young diagram has positive perimeter if and only if it is nonempty. -/
theorem perimeter_pos_iff {μ : YoungDiagram} : 0 < μ.perimeter ↔ μ ≠ ⊥ := by
  by_cases h : μ = ⊥
  · subst h
    simp
  · rw [perimeter_of_ne_bot h]
    have hr := rowLen_zero_pos_of_ne_bot h
    have hc := colLen_zero_pos_of_ne_bot h
    simp only [ne_eq, h, not_false_eq_true, iff_true]
    omega

/-- A Young diagram has perimeter zero if and only if it is empty. -/
theorem perimeter_eq_zero_iff {μ : YoungDiagram} : μ.perimeter = 0 ↔ μ = ⊥ := by
  constructor
  · intro h
    by_contra hne
    have hpos := perimeter_pos_iff.mpr hne
    omega
  · rintro rfl
    exact perimeter_bot

/-- Transposing a Young diagram preserves its perimeter. -/
@[simp]
theorem perimeter_transpose (μ : YoungDiagram) : μ.transpose.perimeter = μ.perimeter := by
  by_cases h : μ = ⊥
  · subst h
    have ht : (⊥ : YoungDiagram).transpose = ⊥ := transpose_eq_bot_iff.mpr rfl
    rw [ht]
  · have ht : μ.transpose ≠ ⊥ := mt transpose_eq_bot_iff.mp h
    rw [perimeter_of_ne_bot ht, perimeter_of_ne_bot h, rowLen_transpose, colLen_transpose,
      add_comm]

/-- For a nonempty Young diagram `μ`, `μ.perimeter + 1 = μ.rowLen 0 + μ.colLen 0`. -/
theorem perimeter_add_one_of_ne_bot {μ : YoungDiagram} (hμ : μ ≠ ⊥) :
    μ.perimeter + 1 = μ.rowLen 0 + μ.colLen 0 := by
  rw [perimeter_of_ne_bot hμ]
  have hr := rowLen_zero_pos_of_ne_bot hμ
  have hc := colLen_zero_pos_of_ne_bot hμ
  omega

/-- The length of the first row of a Young diagram is at most its perimeter. -/
theorem rowLen_zero_le_perimeter (μ : YoungDiagram) : μ.rowLen 0 ≤ μ.perimeter := by
  by_cases hμ : μ = ⊥
  · subst hμ
    simp
  · rw [perimeter_of_ne_bot hμ]
    have hc := colLen_zero_pos_of_ne_bot hμ
    omega

/-- The length of the first column of a Young diagram is at most its perimeter. -/
theorem colLen_zero_le_perimeter (μ : YoungDiagram) : μ.colLen 0 ≤ μ.perimeter := by
  by_cases hμ : μ = ⊥
  · subst hμ
    simp
  · rw [perimeter_of_ne_bot hμ]
    have hr := rowLen_zero_pos_of_ne_bot hμ
    omega

/-- The number of cells in a Young diagram is at most the square of its perimeter. -/
theorem card_le_perimeter_sq (μ : YoungDiagram) : μ.card ≤ μ.perimeter ^ 2 := by
  have hsub : μ.cells ⊆ Finset.range (μ.colLen 0) ×ˢ Finset.range (μ.rowLen 0) := by
    rintro ⟨i, j⟩ hij
    rw [mem_cells] at hij
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
    exact ⟨mem_iff_lt_colLen.mp (μ.up_left_mem le_rfl (Nat.zero_le j) hij),
      mem_iff_lt_rowLen.mp (μ.up_left_mem (Nat.zero_le i) le_rfl hij)⟩
  calc
    μ.card ≤ (Finset.range (μ.colLen 0) ×ˢ Finset.range (μ.rowLen 0)).card :=
      Finset.card_le_card hsub
    _ = μ.colLen 0 * μ.rowLen 0 := by simp
    _ ≤ μ.perimeter * μ.perimeter :=
      Nat.mul_le_mul (colLen_zero_le_perimeter μ) (rowLen_zero_le_perimeter μ)
    _ = μ.perimeter ^ 2 := (sq μ.perimeter).symm

end YoungDiagram

namespace Nat.Partition

private theorem ofPartition_eq_bot_iff {n : ℕ} (p : n.Partition) :
    YoungDiagram.ofPartition p = ⊥ ↔ n = 0 := by
  constructor
  · intro h
    have hcard : (YoungDiagram.ofPartition p).card = 0 := by
      rw [h]
      rfl
    simpa [YoungDiagram.card_ofPartition] using hcard
  · rintro rfl
    exact YoungDiagram.ext (Finset.card_eq_zero.mp (YoungDiagram.card_ofPartition p))

/-- The perimeter of an integer partition `p`, defined as the perimeter of its Young diagram. -/
def perimeter {n : ℕ} (p : n.Partition) : ℕ :=
  (YoungDiagram.ofPartition p).perimeter

/-- Definitional unfolding of `Nat.Partition.perimeter`. -/
theorem perimeter_def {n : ℕ} (p : n.Partition) :
    p.perimeter = (YoungDiagram.ofPartition p).perimeter := by
  rfl

/-- Every partition of `0` has perimeter `0`. -/
@[simp]
theorem perimeter_zero (p : Partition 0) : p.perimeter = 0 := by
  rw [perimeter_def, (ofPartition_eq_bot_iff p).mpr rfl, YoungDiagram.perimeter_bot]

/-- The perimeter of a partition `p` equals `p.largestPart + p.parts.card - 1`. -/
theorem perimeter_eq_largestPart_add_card_sub_one {n : ℕ} (p : n.Partition) :
    p.perimeter = p.largestPart + p.parts.card - 1 := by
  rw [perimeter_def]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [(ofPartition_eq_bot_iff p).mpr rfl]
  · rw [YoungDiagram.perimeter_of_ne_bot ((ofPartition_eq_bot_iff p).not.mpr hn.ne'),
      largestPart_eq_rowLen_zero, YoungDiagram.colLen_zero_ofPartition]

/-- For a nonempty partition (`0 < n`), `p.perimeter + 1 = p.largestPart + p.parts.card`. -/
theorem perimeter_add_one {n : ℕ} (hn : 0 < n) (p : n.Partition) :
    p.perimeter + 1 = p.largestPart + p.parts.card := by
  rw [perimeter_def,
    YoungDiagram.perimeter_add_one_of_ne_bot ((ofPartition_eq_bot_iff p).not.mpr hn.ne'),
    largestPart_eq_rowLen_zero, YoungDiagram.colLen_zero_ofPartition]

/-- A partition has perimeter zero if and only if it is a partition of `0`. -/
theorem perimeter_eq_zero_iff {n : ℕ} {p : n.Partition} : p.perimeter = 0 ↔ n = 0 := by
  rw [perimeter_def, YoungDiagram.perimeter_eq_zero_iff, ofPartition_eq_bot_iff]

/-- Every partition of a positive integer has positive perimeter. -/
theorem perimeter_pos {n : ℕ} (hn : 0 < n) (p : n.Partition) : 0 < p.perimeter := by
  rw [perimeter_def, YoungDiagram.perimeter_pos_iff]
  exact (ofPartition_eq_bot_iff p).not.mpr hn.ne'

/-- A partition has positive perimeter if and only if its sum `n` is positive. -/
theorem perimeter_pos_iff {n : ℕ} {p : n.Partition} : 0 < p.perimeter ↔ 0 < n := by
  rw [perimeter_def, YoungDiagram.perimeter_pos_iff, ne_eq, ofPartition_eq_bot_iff,
    Nat.pos_iff_ne_zero]

/-- The largest part of a partition is at most its perimeter. -/
theorem largestPart_le_perimeter {n : ℕ} (p : n.Partition) : p.largestPart ≤ p.perimeter := by
  rw [largestPart_eq_rowLen_zero, perimeter_def]
  exact YoungDiagram.rowLen_zero_le_perimeter _

/-- The number of parts of a partition is at most its perimeter. -/
theorem card_parts_le_perimeter {n : ℕ} (p : n.Partition) : p.parts.card ≤ p.perimeter := by
  rw [← YoungDiagram.colLen_zero_ofPartition p, perimeter_def]
  exact YoungDiagram.colLen_zero_le_perimeter _

/-- Conjugating a partition preserves its perimeter. -/
@[simp]
theorem perimeter_conjugate {n : ℕ} (p : n.Partition) : p.conjugate.perimeter = p.perimeter := by
  rw [perimeter_def, perimeter_def, YoungDiagram.ofPartition_conjugate,
    YoungDiagram.perimeter_transpose]

/-- The shape partition of a Young diagram has the same perimeter as the diagram. -/
@[simp]
theorem perimeter_shapePartition (μ : YoungDiagram) :
    (TauCeti.shapePartition μ).perimeter = μ.perimeter := by
  rw [perimeter_def, TauCeti.ofPartition_shapePartition]

/-- The size of a partition is at most the square of its perimeter. -/
theorem le_perimeter_sq {n : ℕ} (p : n.Partition) : n ≤ p.perimeter ^ 2 :=
  calc
    n = (YoungDiagram.ofPartition p).card := (YoungDiagram.card_ofPartition p).symm
    _ ≤ (YoungDiagram.ofPartition p).perimeter ^ 2 := YoungDiagram.card_le_perimeter_sq _
    _ = p.perimeter ^ 2 := by rw [perimeter_def]

end Nat.Partition
