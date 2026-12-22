module

public import PaperLib.AlgebraicGeometry.Enumerative.PfaffianDegree
public import Mathlib.Basic.Real.Basic

/-!
# Non-Nesting Rook Placements, Skew Boards, and Column Deletion

Foundational constructions on `YoungDiagram` and finite boards `B : Finset (ℕ × ℕ)` for
non-nesting rook placements and non-nesting rook polynomials:

1. **Young diagram operations**: extending `YoungDiagram.staircase` (imported from
   `PaperLib.AlgebraicGeometry.Enumerative.PfaffianDegree`) with
   `PaperLib.YoungDiagram.prefixTruncate`, `PaperLib.YoungDiagram.colDelete`,
   `PaperLib.YoungDiagram.truncatedStaircase`, and `PaperLib.YoungDiagram.skewCells`.
2. **Outer/inner corners and squarecase boards**: `PaperLib.Combinatorics.IsOuterCorner`,
   `PaperLib.Combinatorics.IsInnerCorner`, and `PaperLib.Combinatorics.IsSquarecaseBoard` on
   0-indexed boards, with constructive decidability instances and positive/negative witnesses.
3. **Non-attacking and non-nesting rook placements and polynomials**:
   `PaperLib.Combinatorics.IsNonAttackingRookPlacement`, `PaperLib.Combinatorics.IsNestingPair`,
   `PaperLib.Combinatorics.IsRookCompatible`, `PaperLib.Combinatorics.IsNonNestingRookPlacement`,
   `PaperLib.Combinatorics.nonNestingRookPlacements`,
   `PaperLib.Combinatorics.nonNestingRookNumber`, and `PaperLib.Combinatorics.nonNestingRookPoly`.
4. **Board symmetries, shifts, NE/SW factorization, and single-cell deletion**: transpose
   (`PaperLib.Combinatorics.transposeBoard`), $180^\circ$ rotation
   (`PaperLib.Combinatorics.rotateCell`, `PaperLib.Combinatorics.rotateBoard`), coordinate shift
   (`PaperLib.Combinatorics.shiftBoard`), NE/SW product factorization
   (`PaperLib.Combinatorics.nonNestingRookPoly_union_eq_mul`), single-cell deletion
   (`PaperLib.Combinatorics.nonNestingRookPoly_eq_erase_add_X_mul_filter`), and computable list
   evaluator (`PaperLib.Combinatorics.rookCoeffList`, `PaperLib.Combinatorics.polyOfNatList`).
5. **Column deletion recurrence**: exact decomposition of `nonNestingRookPoly lam.cells` via
   `PaperLib.YoungDiagram.colDelete` and `PaperLib.YoungDiagram.prefixTruncate`, together with
   rook-number, truncated staircase, and staircase specializations.

## Main declarations

- `PaperLib.YoungDiagram.prefixTruncate`, `PaperLib.YoungDiagram.colDelete`,
  `PaperLib.YoungDiagram.truncatedStaircase`, `PaperLib.YoungDiagram.skewCells`,
  `PaperLib.YoungDiagram.skewCells_transpose`.
- `PaperLib.Combinatorics.IsOuterCorner`, `PaperLib.Combinatorics.IsInnerCorner`,
  `PaperLib.Combinatorics.IsSquarecaseBoard`, `PaperLib.Combinatorics.isSquarecaseBoard_staircase`.
- `PaperLib.Combinatorics.IsNonAttackingRookPlacement`, `PaperLib.Combinatorics.IsNestingPair`,
  `PaperLib.Combinatorics.IsRookCompatible`, `PaperLib.Combinatorics.IsNonNestingRookPlacement`,
  `PaperLib.Combinatorics.isNonNestingRookPlacement_iff_strictAnti_col`,
  `PaperLib.Combinatorics.nonNestingRookPlacements`, `PaperLib.Combinatorics.nonNestingRookNumber`,
  `PaperLib.Combinatorics.nonNestingRookPoly`,
  `PaperLib.Combinatorics.nonNestingRookPoly_eq_sum_nonNestingRookNumber`,
  `PaperLib.Combinatorics.coeff_nonNestingRookPoly`.
- `PaperLib.Combinatorics.transposeBoard`,
  `PaperLib.Combinatorics.nonNestingRookPlacementsTransposeEquiv`,
  `PaperLib.Combinatorics.nonNestingRookPoly_transposeBoard`,
  `PaperLib.Combinatorics.nonNestingRookPoly_skewCells_transpose`,
  `PaperLib.Combinatorics.rotateCell`, `PaperLib.Combinatorics.rotateBoard`,
  `PaperLib.Combinatorics.nonNestingRookPlacementsRotateEquiv`,
  `PaperLib.Combinatorics.nonNestingRookPoly_rotateBoard`, `PaperLib.Combinatorics.shiftBoard`,
  `PaperLib.Combinatorics.nonNestingRookPoly_shiftBoard`,
  `PaperLib.Combinatorics.nonNestingRookPlacementsUnionEquivProd`,
  `PaperLib.Combinatorics.nonNestingRookPoly_union_eq_mul`.
- `PaperLib.Combinatorics.nonNestingRookPoly_eq_erase_add_X_mul_filter`,
  `PaperLib.Combinatorics.addNatList`, `PaperLib.Combinatorics.rookCoeffList`,
  `PaperLib.Combinatorics.polyOfNatList`,
  `PaperLib.Combinatorics.nonNestingRookPoly_toFinset_eq_polyOfNatList`.
- `PaperLib.Combinatorics.nonNestingRookPoly_cells_eq_colDelete_add_sum_prefixTruncate`,
  `PaperLib.Combinatorics.nonNestingRookNumber_cells_succ`,
  `PaperLib.Combinatorics.nonNestingRookPoly_truncatedStaircase_succ`,
  `PaperLib.Combinatorics.nonNestingRookPoly_staircase_succ`.

## References

- R. P. Stanley, *Enumerative Combinatorics*, Vol. 1, Cambridge University Press, 2011,
  DOI `10.1017/cbo9781139058520`.
- R. P. Stanley and S. Fomin, *Enumerative Combinatorics*, Vol. 2, Cambridge University Press, 1999,
  DOI `10.1017/cbo9780511609589`.
- I. Kaplansky and J. Riordan, *The problem of the rooks and its applications*, Duke Math. J.
  **13** (1946), no. 2, 259–268, DOI `10.1215/s0012-7094-46-01324-5`.
- W. Y. C. Chen, E. Y. P. Deng, R. R. X. Du, R. P. Stanley, and C. H. Yan, *Crossings and
  nestings of matchings and partitions*, Trans. Amer. Math. Soc. **359** (2007), no. 4, 1555–1575,
  DOI `10.1090/s0002-9947-06-04210-3`.
-/

public section

open scoped Polynomial

namespace PaperLib

/-! ### Section 1: Canonical `YoungDiagram` constructions -/

namespace YoungDiagram

open _root_.YoungDiagram

private theorem nat_eq_of_lt_iff_lt {a b : ℕ} (h : ∀ j, j < a ↔ j < b) : a = b := by
  rcases lt_trichotomy a b with hab | rfl | hba
  · exact absurd ((h a).mpr hab) (lt_irrefl a)
  · rfl
  · exact absurd ((h b).mp hba) (lt_irrefl b)

/-- Truncate a Young diagram `μ` to its first `k` rows (indices `i < k`). -/
@[expose] def prefixTruncate (μ : YoungDiagram) (k : ℕ) : YoungDiagram where
  cells := μ.cells.filter fun c ↦ c.1 < k
  isLowerSet := by
    rintro ⟨i₂, j₂⟩ ⟨i₁, j₁⟩ ⟨hi, hj⟩ hcell
    simp only [Finset.mem_coe, Finset.mem_filter, mem_cells] at hcell ⊢
    exact ⟨μ.up_left_mem hi hj hcell.1, lt_of_le_of_lt hi hcell.2⟩

/-- Explicit filtered-finset formula for the cells of `PaperLib.YoungDiagram.prefixTruncate`. -/
theorem cells_prefixTruncate (μ : YoungDiagram) (k : ℕ) :
    (prefixTruncate μ k).cells = μ.cells.filter fun c ↦ c.1 < k :=
  rfl

@[simp, grind =]
theorem mem_prefixTruncate {μ : YoungDiagram} {k : ℕ} {c : ℕ × ℕ} :
    c ∈ prefixTruncate μ k ↔ c.1 < k ∧ c ∈ μ := by
  rw [← mem_cells, cells_prefixTruncate, Finset.mem_filter, mem_cells, and_comm]

@[simp]
theorem prefixTruncate_zero (μ : YoungDiagram) : prefixTruncate μ 0 = ⊥ := by ext c; simp

@[simp]
theorem prefixTruncate_bot (k : ℕ) : prefixTruncate (⊥ : YoungDiagram) k = ⊥ := by ext c; simp

/-- Row-prefix truncation produces a sub-diagram of `μ`. -/
theorem prefixTruncate_le (μ : YoungDiagram) (k : ℕ) : prefixTruncate μ k ≤ μ :=
  fun _ hc ↦ (mem_prefixTruncate.mp hc).2

/-- Truncating `μ` at `k ≥ μ.colLen 0` leaves `μ` unchanged. -/
theorem prefixTruncate_eq_self_of_colLen_le {μ : YoungDiagram} {k : ℕ} (hk : μ.colLen 0 ≤ k) :
    prefixTruncate μ k = μ := by
  ext ⟨i, j⟩
  simp only [mem_cells, mem_prefixTruncate, and_iff_right_iff_imp]
  exact fun hmem ↦ (lt_colLen_zero_of_mem hmem).trans_le hk

@[simp, grind =]
theorem rowLen_prefixTruncate (μ : YoungDiagram) (k i : ℕ) :
    (prefixTruncate μ k).rowLen i = if i < k then μ.rowLen i else 0 := by
  refine nat_eq_of_lt_iff_lt fun j ↦ ?_
  rw [← mem_iff_lt_rowLen, mem_prefixTruncate]
  split_ifs with hik <;> simp [hik, mem_iff_lt_rowLen]

@[simp, grind =]
theorem colLen_prefixTruncate (μ : YoungDiagram) (k j : ℕ) :
    (prefixTruncate μ k).colLen j = min k (μ.colLen j) := by
  refine nat_eq_of_lt_iff_lt fun i ↦ ?_
  rw [← mem_iff_lt_colLen, mem_prefixTruncate, lt_min_iff, mem_iff_lt_colLen]

/-- The number of rows of `prefixTruncate μ k` is `min k (μ.colLen 0)`. -/
theorem colLen_zero_prefixTruncate (μ : YoungDiagram) (k : ℕ) :
    (prefixTruncate μ k).colLen 0 = min k (μ.colLen 0) :=
  colLen_prefixTruncate μ k 0

@[simp]
theorem prefixTruncate_prefixTruncate (μ : YoungDiagram) (k m : ℕ) :
    prefixTruncate (prefixTruncate μ k) m = prefixTruncate μ (min k m) := by
  ext c; simp only [mem_cells, mem_prefixTruncate, lt_min_iff]; tauto

/-- Delete column `0` from a Young diagram `μ`, shifting remaining columns left by one
(subtracting `1` from each positive row length). -/
@[expose] def colDelete (μ : YoungDiagram) : YoungDiagram where
  cells := (μ.cells.filter fun c ↦ 0 < c.2).image fun c ↦ (c.1, c.2 - 1)
  isLowerSet := by
    rintro ⟨i₂, j₂⟩ ⟨i₁, j₁⟩ ⟨hi, hj⟩ hcell
    simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_filter, mem_cells,
      Prod.mk.injEq] at hcell ⊢
    obtain ⟨⟨a, b⟩, ⟨hab, hb⟩, rfl, hjb⟩ := hcell
    exact ⟨(i₁, j₁ + 1), ⟨μ.up_left_mem hi (by omega) hab, Nat.succ_pos _⟩, rfl, by simp⟩

/-- Explicit image-of-filter formula for the cells of `PaperLib.YoungDiagram.colDelete`. -/
theorem cells_colDelete (μ : YoungDiagram) :
    (colDelete μ).cells = (μ.cells.filter fun c ↦ 0 < c.2).image fun c ↦ (c.1, c.2 - 1) :=
  rfl

@[simp, grind =]
theorem mem_colDelete {μ : YoungDiagram} {c : ℕ × ℕ} :
    c ∈ colDelete μ ↔ (c.1, c.2 + 1) ∈ μ := by
  rw [← mem_cells, cells_colDelete, Finset.mem_image]
  constructor
  · rintro ⟨⟨a, b⟩, hmem, heq⟩
    simp only [Finset.mem_filter, mem_cells] at hmem
    obtain ⟨rfl, hc2⟩ := Prod.mk.inj heq
    have hb : b = c.2 + 1 := by omega
    simpa [hb] using hmem.1
  · intro hmem
    exact ⟨(c.1, c.2 + 1), by simp [hmem], by simp⟩

@[simp]
theorem colDelete_bot : colDelete (⊥ : YoungDiagram) = ⊥ := by ext c; simp

@[simp, grind =]
theorem rowLen_colDelete (μ : YoungDiagram) (i : ℕ) :
    (colDelete μ).rowLen i = μ.rowLen i - 1 := by
  refine nat_eq_of_lt_iff_lt fun j ↦ ?_
  rw [← mem_iff_lt_rowLen, mem_colDelete]; dsimp only; rw [mem_iff_lt_rowLen]; omega

@[simp, grind =]
theorem colLen_colDelete (μ : YoungDiagram) (j : ℕ) :
    (colDelete μ).colLen j = μ.colLen (j + 1) := by
  refine nat_eq_of_lt_iff_lt fun i ↦ ?_
  rw [← mem_iff_lt_colLen, mem_colDelete]; dsimp only; rw [mem_iff_lt_colLen]

/-- Column deletion commutes with row-prefix truncation. -/
theorem colDelete_prefixTruncate (μ : YoungDiagram) (k : ℕ) :
    colDelete (prefixTruncate μ k) = prefixTruncate (colDelete μ) k := by ext c; simp

@[simp]
theorem colDelete_staircase_succ (n : ℕ) : colDelete (staircase (n + 1)) = staircase n := by
  ext c; simp only [mem_cells, mem_colDelete, mem_staircase_iff]; omega

/-- The **truncated staircase** Young diagram $\mu_{n, k} = (n, n - 1, \dots, n - k + 1)$,
obtained by restricting `YoungDiagram.staircase n` to its first `k` rows. -/
@[expose] def truncatedStaircase (n k : ℕ) : YoungDiagram :=
  prefixTruncate (staircase n) k

/-- Definitional unfolding of `PaperLib.YoungDiagram.truncatedStaircase`. -/
theorem truncatedStaircase_def (n k : ℕ) :
    truncatedStaircase n k = prefixTruncate (staircase n) k :=
  rfl

@[simp, grind =]
theorem mem_truncatedStaircase {n k : ℕ} {c : ℕ × ℕ} :
    c ∈ truncatedStaircase n k ↔ c.1 < k ∧ c.1 + c.2 < n := by
  rw [truncatedStaircase_def, mem_prefixTruncate, mem_staircase_iff]

@[simp]
theorem truncatedStaircase_zero_left (k : ℕ) : truncatedStaircase 0 k = ⊥ := by ext c; simp

@[simp]
theorem truncatedStaircase_zero (n : ℕ) : truncatedStaircase n 0 = ⊥ := by ext c; simp

@[simp]
theorem truncatedStaircase_self (n : ℕ) : truncatedStaircase n n = staircase n := by
  ext c; simp only [mem_cells, mem_truncatedStaircase, mem_staircase_iff]; omega

/-- Truncating `YoungDiagram.staircase n` at any `k ≥ n` recovers `YoungDiagram.staircase n`. -/
theorem truncatedStaircase_eq_staircase_of_le {n k : ℕ} (h : n ≤ k) :
    truncatedStaircase n k = staircase n := by
  ext c; simp only [mem_cells, mem_truncatedStaircase, mem_staircase_iff]; omega

@[simp]
theorem rowLen_truncatedStaircase (n k i : ℕ) :
    (truncatedStaircase n k).rowLen i = if i < k then n - i else 0 := by
  rw [truncatedStaircase_def, rowLen_prefixTruncate, rowLen_staircase]

@[simp]
theorem colLen_zero_truncatedStaircase (n k : ℕ) :
    (truncatedStaircase n k).colLen 0 = min k n := by
  rw [truncatedStaircase_def, colLen_prefixTruncate, colLen_staircase, Nat.sub_zero]

@[simp]
theorem colDelete_truncatedStaircase_succ (n k : ℕ) :
    colDelete (truncatedStaircase (n + 1) k) = truncatedStaircase n k := by
  rw [truncatedStaircase_def, colDelete_prefixTruncate, colDelete_staircase_succ,
    ← truncatedStaircase_def]

/-- Truncating `colDelete (truncatedStaircase (n + 1) k)` to `i` rows yields
`truncatedStaircase n (min k i)`. -/
theorem prefixTruncate_colDelete_truncatedStaircase (n k i : ℕ) :
    prefixTruncate (colDelete (truncatedStaircase (n + 1) k)) i =
      truncatedStaircase n (min k i) := by
  rw [colDelete_truncatedStaircase_succ, truncatedStaircase_def, prefixTruncate_prefixTruncate,
    ← truncatedStaircase_def]

/-- The **skew board** `lam / μ`, formed by the cells in `lam` outside `μ`. -/
@[expose] def skewCells (μ lam : YoungDiagram) : Finset (ℕ × ℕ) :=
  lam.cells \ μ.cells

/-- Definitional unfolding of `PaperLib.YoungDiagram.skewCells`. -/
theorem skewCells_def (μ lam : YoungDiagram) : skewCells μ lam = lam.cells \ μ.cells := rfl

@[simp, grind =]
theorem mem_skewCells {μ lam : YoungDiagram} {c : ℕ × ℕ} :
    c ∈ skewCells μ lam ↔ c ∈ lam ∧ c ∉ μ := by
  rw [skewCells_def, Finset.mem_sdiff, mem_cells, mem_cells]

@[simp]
theorem skewCells_bot (lam : YoungDiagram) : skewCells ⊥ lam = lam.cells := by ext c; simp

@[simp]
theorem skewCells_self (lam : YoungDiagram) : skewCells lam lam = ∅ := by ext c; simp

/-- When `μ ≤ lam`, the skew board `skewCells μ lam` has `lam.card - μ.card` cells. -/
theorem card_skewCells_of_le {μ lam : YoungDiagram} (h : μ ≤ lam) :
    (skewCells μ lam).card = lam.card - μ.card := by
  rw [skewCells_def, Finset.card_sdiff, Finset.inter_eq_left.mpr (cells_subset_iff.mpr h)]

end YoungDiagram

/-! ### Section 2: Outer/inner corners and squarecase boards -/

namespace Combinatorics

/-- A cell `c ∉ B` is an **outer corner** of a 0-indexed board `B : Finset (ℕ × ℕ)` if `0 < c.1`,
`0 < c.2`, and both `(c.1, c.2 - 1)` and `(c.1 - 1, c.2)` lie in `B`. -/
@[expose] def IsOuterCorner (B : Finset (ℕ × ℕ)) (c : ℕ × ℕ) : Prop :=
  c ∉ B ∧ 0 < c.1 ∧ 0 < c.2 ∧ (c.1, c.2 - 1) ∈ B ∧ (c.1 - 1, c.2) ∈ B

/-- Definitional unfolding of `PaperLib.Combinatorics.IsOuterCorner`. -/
theorem isOuterCorner_def (B : Finset (ℕ × ℕ)) (c : ℕ × ℕ) :
    IsOuterCorner B c ↔
      c ∉ B ∧ 0 < c.1 ∧ 0 < c.2 ∧ (c.1, c.2 - 1) ∈ B ∧ (c.1 - 1, c.2) ∈ B :=
  Iff.rfl

@[grind =]
theorem isOuterCorner_iff {B : Finset (ℕ × ℕ)} {c : ℕ × ℕ} :
    IsOuterCorner B c ↔
      c ∉ B ∧ 0 < c.1 ∧ 0 < c.2 ∧ (c.1, c.2 - 1) ∈ B ∧ (c.1 - 1, c.2) ∈ B :=
  Iff.rfl

/-- Decidability of `PaperLib.Combinatorics.IsOuterCorner`. -/
instance instDecidableIsOuterCorner (B : Finset (ℕ × ℕ)) (c : ℕ × ℕ) :
    Decidable (IsOuterCorner B c) :=
  inferInstanceAs
    (Decidable (c ∉ B ∧ 0 < c.1 ∧ 0 < c.2 ∧ (c.1, c.2 - 1) ∈ B ∧ (c.1 - 1, c.2) ∈ B))

/-- A cell `c ∉ B` is an **inner corner** of a 0-indexed board `B : Finset (ℕ × ℕ)` if both
`(c.1, c.2 + 1)` and `(c.1 + 1, c.2)` lie in `B`. -/
@[expose] def IsInnerCorner (B : Finset (ℕ × ℕ)) (c : ℕ × ℕ) : Prop :=
  c ∉ B ∧ (c.1, c.2 + 1) ∈ B ∧ (c.1 + 1, c.2) ∈ B

/-- Definitional unfolding of `PaperLib.Combinatorics.IsInnerCorner`. -/
theorem isInnerCorner_def (B : Finset (ℕ × ℕ)) (c : ℕ × ℕ) :
    IsInnerCorner B c ↔ c ∉ B ∧ (c.1, c.2 + 1) ∈ B ∧ (c.1 + 1, c.2) ∈ B :=
  Iff.rfl

@[grind =]
theorem isInnerCorner_iff {B : Finset (ℕ × ℕ)} {c : ℕ × ℕ} :
    IsInnerCorner B c ↔ c ∉ B ∧ (c.1, c.2 + 1) ∈ B ∧ (c.1 + 1, c.2) ∈ B :=
  Iff.rfl

/-- Decidability of `PaperLib.Combinatorics.IsInnerCorner`. -/
instance instDecidableIsInnerCorner (B : Finset (ℕ × ℕ)) (c : ℕ × ℕ) :
    Decidable (IsInnerCorner B c) :=
  inferInstanceAs (Decidable (c ∉ B ∧ (c.1, c.2 + 1) ∈ B ∧ (c.1 + 1, c.2) ∈ B))

/-- A 0-indexed board `B : Finset (ℕ × ℕ)` is a **squarecase board** of index `n` if every inner
corner satisfies `c.1 + c.2 + 2 = n` and every outer corner satisfies `c.1 + c.2 = n`. -/
@[expose] def IsSquarecaseBoard (n : ℕ) (B : Finset (ℕ × ℕ)) : Prop :=
  (∀ c, IsInnerCorner B c → c.1 + c.2 + 2 = n) ∧ (∀ c, IsOuterCorner B c → c.1 + c.2 = n)

/-- Definitional unfolding of `PaperLib.Combinatorics.IsSquarecaseBoard`. -/
theorem isSquarecaseBoard_def (n : ℕ) (B : Finset (ℕ × ℕ)) :
    IsSquarecaseBoard n B ↔
      (∀ c, IsInnerCorner B c → c.1 + c.2 + 2 = n) ∧ (∀ c, IsOuterCorner B c → c.1 + c.2 = n) :=
  Iff.rfl

theorem isSquarecaseBoard_iff {n : ℕ} {B : Finset (ℕ × ℕ)} :
    IsSquarecaseBoard n B ↔
      (∀ c, IsInnerCorner B c → c.1 + c.2 + 2 = n) ∧ (∀ c, IsOuterCorner B c → c.1 + c.2 = n) :=
  Iff.rfl

/-- Bounded characterization of `PaperLib.Combinatorics.IsSquarecaseBoard` on the coordinate
bounding box `(B.image Prod.fst) ×ˢ (B.image Prod.snd)`. -/
theorem isSquarecaseBoard_iff_mem_box {n : ℕ} {B : Finset (ℕ × ℕ)} :
    IsSquarecaseBoard n B ↔
      (∀ c ∈ (B.image Prod.fst) ×ˢ (B.image Prod.snd), IsInnerCorner B c → c.1 + c.2 + 2 = n) ∧
        (∀ c ∈ (B.image Prod.fst) ×ˢ (B.image Prod.snd), IsOuterCorner B c → c.1 + c.2 = n) := by
  refine ⟨fun ⟨hi, ho⟩ ↦ ⟨fun c _ hc ↦ hi c hc, fun c _ hc ↦ ho c hc⟩, fun ⟨hi, ho⟩ ↦ ⟨?_, ?_⟩⟩
  · intro c hc
    refine hi c (Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨(c.1, c.2 + 1), hc.2.1, rfl⟩,
      Finset.mem_image.mpr ⟨(c.1 + 1, c.2), hc.2.2, rfl⟩⟩) hc
  · intro c hc
    refine ho c (Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨(c.1, c.2 - 1), hc.2.2.2.1, rfl⟩,
      Finset.mem_image.mpr ⟨(c.1 - 1, c.2), hc.2.2.2.2, rfl⟩⟩) hc

/-- Decidability of `PaperLib.Combinatorics.IsSquarecaseBoard`. -/
instance instDecidableIsSquarecaseBoard (n : ℕ) (B : Finset (ℕ × ℕ)) :
    Decidable (IsSquarecaseBoard n B) :=
  decidable_of_iff' _ isSquarecaseBoard_iff_mem_box

/-- Every staircase diagram `YoungDiagram.staircase n` is a squarecase board of index `n`. -/
theorem isSquarecaseBoard_staircase (n : ℕ) :
    IsSquarecaseBoard n (YoungDiagram.staircase n).cells := by
  refine ⟨fun c ⟨hnot, hright, _⟩ ↦ ?_, fun c ⟨hnot, _, hc2, hleft, _⟩ ↦ ?_⟩
  · simp only [YoungDiagram.mem_cells, YoungDiagram.mem_staircase_iff] at hnot hright; omega
  · simp only [YoungDiagram.mem_cells, YoungDiagram.mem_staircase_iff] at hnot hleft; omega

/-- Positive witness for `PaperLib.Combinatorics.IsOuterCorner`. -/
theorem exists_isOuterCorner : ∃ B c, IsOuterCorner B c :=
  ⟨(YoungDiagram.staircase 2).cells, (1, 1), by simp [isOuterCorner_iff]⟩

/-- Negative witness for `PaperLib.Combinatorics.IsOuterCorner`. -/
theorem exists_not_isOuterCorner : ∃ B c, ¬ IsOuterCorner B c :=
  ⟨(YoungDiagram.staircase 2).cells, (0, 0), by simp [isOuterCorner_iff]⟩

/-- Positive witness for `PaperLib.Combinatorics.IsInnerCorner`. -/
theorem exists_isInnerCorner : ∃ B c, IsInnerCorner B c :=
  ⟨{(0, 1), (1, 0)}, (0, 0), by decide⟩

/-- Negative witness for `PaperLib.Combinatorics.IsInnerCorner`. -/
theorem exists_not_isInnerCorner : ∃ B c, ¬ IsInnerCorner B c :=
  ⟨(YoungDiagram.staircase 2).cells, (0, 0), by simp [isInnerCorner_iff]⟩

/-- Positive squarecase witness possessing both an inner corner `(0, 0)` and an outer corner
`(1, 1)`. -/
theorem isSquarecaseBoard_antidiag_two :
    IsSquarecaseBoard 2 ({(0, 1), (1, 0)} : Finset (ℕ × ℕ)) := by
  decide

/-- The 4-cell board `{(0, 1), (1, 0), (1, 2), (2, 1)}` has inner corner `(0, 0)` and outer corner
`(2, 2)`, so it is not a squarecase board for any `n`. -/
private theorem not_isSquarecaseBoard_witness (n : ℕ) :
    ¬ IsSquarecaseBoard n ({(0, 1), (1, 0), (1, 2), (2, 1)} : Finset (ℕ × ℕ)) := by
  rintro ⟨hin, hout⟩
  have h1 : (0 : ℕ) + 0 + 2 = n := hin (0, 0) (by decide)
  have h2 : (2 : ℕ) + 2 = n := hout (2, 2) (by decide)
  omega

/-- Negative witness for `PaperLib.Combinatorics.IsSquarecaseBoard`. -/
theorem exists_not_isSquarecaseBoard : ∃ n B, ¬ IsSquarecaseBoard n B :=
  ⟨2, {(0, 1), (1, 0), (1, 2), (2, 1)}, not_isSquarecaseBoard_witness 2⟩

/-! ### Section 3: Non-attacking, nesting, and non-nesting rook placements and polynomials -/

/-- A subset `ρ ⊆ B` is a **non-attacking rook placement** if no two distinct cells in `ρ` share a
row or column index. -/
@[expose] def IsNonAttackingRookPlacement (B ρ : Finset (ℕ × ℕ)) : Prop :=
  ρ ⊆ B ∧ ∀ c₁ ∈ ρ, ∀ c₂ ∈ ρ, c₁ ≠ c₂ → c₁.1 ≠ c₂.1 ∧ c₁.2 ≠ c₂.2

@[grind =]
theorem isNonAttackingRookPlacement_iff {B ρ : Finset (ℕ × ℕ)} :
    IsNonAttackingRookPlacement B ρ ↔
      ρ ⊆ B ∧ ∀ c₁ ∈ ρ, ∀ c₂ ∈ ρ, c₁ ≠ c₂ → c₁.1 ≠ c₂.1 ∧ c₁.2 ≠ c₂.2 :=
  Iff.rfl

/-- Decidability of `PaperLib.Combinatorics.IsNonAttackingRookPlacement`. -/
instance instDecidableIsNonAttackingRookPlacement (B ρ : Finset (ℕ × ℕ)) :
    Decidable (IsNonAttackingRookPlacement B ρ) :=
  inferInstanceAs
    (Decidable (ρ ⊆ B ∧ ∀ c₁ ∈ ρ, ∀ c₂ ∈ ρ, c₁ ≠ c₂ → c₁.1 ≠ c₂.1 ∧ c₁.2 ≠ c₂.2))

/-- The empty set is a non-attacking rook placement on any board `B`. -/
theorem isNonAttackingRookPlacement_empty (B : Finset (ℕ × ℕ)) :
    IsNonAttackingRookPlacement B ∅ := by simp [isNonAttackingRookPlacement_iff]

/-- Any subset of a non-attacking rook placement is non-attacking. -/
theorem IsNonAttackingRookPlacement.subset {B ρ τ : Finset (ℕ × ℕ)}
    (h : IsNonAttackingRookPlacement B ρ) (hsub : τ ⊆ ρ) :
    IsNonAttackingRookPlacement B τ :=
  ⟨hsub.trans h.1, fun c₁ hc₁ c₂ hc₂ hne ↦ h.2 c₁ (hsub hc₁) c₂ (hsub hc₂) hne⟩

/-- Monotonicity of `PaperLib.Combinatorics.IsNonAttackingRookPlacement` in the ambient board. -/
theorem IsNonAttackingRookPlacement.mono_board {B₁ B₂ ρ : Finset (ℕ × ℕ)}
    (h : IsNonAttackingRookPlacement B₁ ρ) (hsub : B₁ ⊆ B₂) :
    IsNonAttackingRookPlacement B₂ ρ :=
  ⟨h.1.trans hsub, h.2⟩

/-- Two cells `c₁, c₂ : ℕ × ℕ` form a **nesting pair** if one lies strictly below and strictly to
the right of the other. -/
@[expose] def IsNestingPair (c₁ c₂ : ℕ × ℕ) : Prop :=
  (c₁.1 < c₂.1 ∧ c₁.2 < c₂.2) ∨ (c₂.1 < c₁.1 ∧ c₂.2 < c₁.2)

@[simp, grind =]
theorem isNestingPair_iff {c₁ c₂ : ℕ × ℕ} :
    IsNestingPair c₁ c₂ ↔ (c₁.1 < c₂.1 ∧ c₁.2 < c₂.2) ∨ (c₂.1 < c₁.1 ∧ c₂.2 < c₁.2) :=
  Iff.rfl

/-- Decidability of `PaperLib.Combinatorics.IsNestingPair`. -/
instance instDecidableIsNestingPair (c₁ c₂ : ℕ × ℕ) : Decidable (IsNestingPair c₁ c₂) :=
  inferInstanceAs (Decidable ((c₁.1 < c₂.1 ∧ c₁.2 < c₂.2) ∨ (c₂.1 < c₁.1 ∧ c₂.2 < c₁.2)))

/-- Irreflexivity of `PaperLib.Combinatorics.IsNestingPair`. -/
theorem isNestingPair_irrefl (c : ℕ × ℕ) : ¬ IsNestingPair c c := by simp

/-- Symmetry of `PaperLib.Combinatorics.IsNestingPair`. -/
theorem isNestingPair_symm {c₁ c₂ : ℕ × ℕ} : IsNestingPair c₁ c₂ ↔ IsNestingPair c₂ c₁ := by
  simp [or_comm]

/-- Two cells `c, d : ℕ × ℕ` are **rook-compatible** if they occupy distinct rows and columns and
do not form a nesting pair. -/
@[expose] def IsRookCompatible (c d : ℕ × ℕ) : Prop :=
  c.1 ≠ d.1 ∧ c.2 ≠ d.2 ∧ ¬ IsNestingPair c d

@[grind =]
theorem isRookCompatible_iff {c d : ℕ × ℕ} :
    IsRookCompatible c d ↔ c.1 ≠ d.1 ∧ c.2 ≠ d.2 ∧ ¬ IsNestingPair c d :=
  Iff.rfl

/-- Decidability of `PaperLib.Combinatorics.IsRookCompatible`. -/
instance instDecidableIsRookCompatible (c d : ℕ × ℕ) : Decidable (IsRookCompatible c d) :=
  inferInstanceAs (Decidable (c.1 ≠ d.1 ∧ c.2 ≠ d.2 ∧ ¬ IsNestingPair c d))

/-- Irreflexivity of `PaperLib.Combinatorics.IsRookCompatible`. -/
theorem isRookCompatible_irrefl (c : ℕ × ℕ) : ¬ IsRookCompatible c c := by
  simp [isRookCompatible_iff]

/-- Symmetry of `PaperLib.Combinatorics.IsRookCompatible`. -/
theorem isRookCompatible_symm {c d : ℕ × ℕ} : IsRookCompatible c d ↔ IsRookCompatible d c := by
  simp only [isRookCompatible_iff, ne_comm, isNestingPair_symm]

/-- A subset `ρ ⊆ B` is a **non-nesting rook placement** if it is non-attacking and no two cells
of `ρ` form a nesting pair. -/
@[expose] def IsNonNestingRookPlacement (B ρ : Finset (ℕ × ℕ)) : Prop :=
  IsNonAttackingRookPlacement B ρ ∧ ∀ c₁ ∈ ρ, ∀ c₂ ∈ ρ, ¬ IsNestingPair c₁ c₂

@[grind =]
theorem isNonNestingRookPlacement_iff {B ρ : Finset (ℕ × ℕ)} :
    IsNonNestingRookPlacement B ρ ↔
      IsNonAttackingRookPlacement B ρ ∧ ∀ c₁ ∈ ρ, ∀ c₂ ∈ ρ, ¬ IsNestingPair c₁ c₂ :=
  Iff.rfl

/-- Decidability of `PaperLib.Combinatorics.IsNonNestingRookPlacement`. -/
instance instDecidableIsNonNestingRookPlacement (B ρ : Finset (ℕ × ℕ)) :
    Decidable (IsNonNestingRookPlacement B ρ) :=
  inferInstanceAs
    (Decidable (IsNonAttackingRookPlacement B ρ ∧ ∀ c₁ ∈ ρ, ∀ c₂ ∈ ρ, ¬ IsNestingPair c₁ c₂))

/-- Pairwise compatibility characterization of `PaperLib.Combinatorics.IsNonNestingRookPlacement`.
-/
theorem isNonNestingRookPlacement_iff_isRookCompatible {B ρ : Finset (ℕ × ℕ)} :
    IsNonNestingRookPlacement B ρ ↔
      ρ ⊆ B ∧ ∀ c₁ ∈ ρ, ∀ c₂ ∈ ρ, c₁ ≠ c₂ → IsRookCompatible c₁ c₂ := by
  constructor
  · rintro ⟨⟨hsub, hna⟩, hnn⟩
    exact ⟨hsub, fun c₁ hc₁ c₂ hc₂ hne ↦ ⟨(hna c₁ hc₁ c₂ hc₂ hne).1,
      (hna c₁ hc₁ c₂ hc₂ hne).2, hnn c₁ hc₁ c₂ hc₂⟩⟩
  · rintro ⟨hsub, hcomp⟩
    refine ⟨⟨hsub, fun c₁ hc₁ c₂ hc₂ hne ↦ ⟨(hcomp c₁ hc₁ c₂ hc₂ hne).1,
      (hcomp c₁ hc₁ c₂ hc₂ hne).2.1⟩⟩, fun c₁ hc₁ c₂ hc₂ ↦ ?_⟩
    by_cases h : c₁ = c₂
    · subst h; exact isNestingPair_irrefl c₁
    · exact (hcomp c₁ hc₁ c₂ hc₂ h).2.2

/-- Characterization of non-nesting rook placements by distinct rows with strictly decreasing
column indices. -/
theorem isNonNestingRookPlacement_iff_strictAnti_col {B ρ : Finset (ℕ × ℕ)} :
    IsNonNestingRookPlacement B ρ ↔
      ρ ⊆ B ∧ (∀ c₁ ∈ ρ, ∀ c₂ ∈ ρ, c₁.1 = c₂.1 → c₁ = c₂) ∧
        (∀ c₁ ∈ ρ, ∀ c₂ ∈ ρ, c₁.1 < c₂.1 → c₂.2 < c₁.2) := by
  constructor
  · rintro ⟨⟨hsub, hna⟩, hnn⟩
    refine ⟨hsub, fun c₁ hc₁ c₂ hc₂ hrow ↦ by_contra fun hne ↦ (hna c₁ hc₁ c₂ hc₂ hne).1 hrow,
      fun c₁ hc₁ c₂ hc₂ hlt ↦ ?_⟩
    have hcol : c₁.2 ≠ c₂.2 := (hna c₁ hc₁ c₂ hc₂ (fun h ↦ (h ▸ hlt).false)).2
    have hnest := hnn c₁ hc₁ c₂ hc₂
    simp only [isNestingPair_iff, not_or, not_and] at hnest
    have hnotlt : ¬ c₁.2 < c₂.2 := hnest.1 hlt
    omega
  · rintro ⟨hsub, hrow, hanti⟩
    refine ⟨⟨hsub, fun c₁ hc₁ c₂ hc₂ hne ↦ ?_⟩, fun c₁ hc₁ c₂ hc₂ hnest ↦ ?_⟩
    · have hr : c₁.1 ≠ c₂.1 := fun h ↦ hne (hrow c₁ hc₁ c₂ hc₂ h)
      rcases lt_or_gt_of_ne hr with hlt | hgt
      · exact ⟨hr, (hanti c₁ hc₁ c₂ hc₂ hlt).ne'⟩
      · exact ⟨hr, (hanti c₂ hc₂ c₁ hc₁ hgt).ne⟩
    · rcases hnest with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact absurd h2 (not_lt.mpr (hanti c₁ hc₁ c₂ hc₂ h1).le)
      · exact absurd h2 (not_lt.mpr (hanti c₂ hc₂ c₁ hc₁ h1).le)

/-- The empty set is a non-nesting rook placement on any board `B`. -/
theorem isNonNestingRookPlacement_empty (B : Finset (ℕ × ℕ)) :
    IsNonNestingRookPlacement B ∅ := by
  simp [isNonNestingRookPlacement_iff, isNonAttackingRookPlacement_empty]

/-- Any subset of a non-nesting rook placement is non-nesting. -/
theorem IsNonNestingRookPlacement.subset {B ρ τ : Finset (ℕ × ℕ)}
    (h : IsNonNestingRookPlacement B ρ) (hsub : τ ⊆ ρ) :
    IsNonNestingRookPlacement B τ :=
  ⟨h.1.subset hsub, fun c₁ hc₁ c₂ hc₂ ↦ h.2 c₁ (hsub hc₁) c₂ (hsub hc₂)⟩

/-- Monotonicity of `PaperLib.Combinatorics.IsNonNestingRookPlacement` in the ambient board. -/
theorem IsNonNestingRookPlacement.mono_board {B₁ B₂ ρ : Finset (ℕ × ℕ)}
    (h : IsNonNestingRookPlacement B₁ ρ) (hsub : B₁ ⊆ B₂) :
    IsNonNestingRookPlacement B₂ ρ :=
  ⟨h.1.mono_board hsub, h.2⟩

/-- Positive witness: a 2-rook non-nesting placement on `YoungDiagram.staircase 2`. -/
theorem exists_isNonNestingRookPlacement_two :
    ∃ B ρ, ρ.card = 2 ∧ IsNonNestingRookPlacement B ρ := by
  refine ⟨(YoungDiagram.staircase 2).cells, {(0, 1), (1, 0)}, by decide, ?_⟩
  rw [isNonNestingRookPlacement_iff_strictAnti_col]
  refine ⟨fun c hc ↦ ?_, by decide, by decide⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hc
  rcases hc with rfl | rfl <;> simp

/-- Separating witness: a 2-rook placement that is non-attacking yet nesting. -/
theorem exists_isNonAttacking_not_isNonNesting :
    ∃ B ρ, IsNonAttackingRookPlacement B ρ ∧ ¬ IsNonNestingRookPlacement B ρ :=
  ⟨{(0, 0), (1, 1)}, {(0, 0), (1, 1)}, by decide, by decide⟩

/-- Negative witness for `PaperLib.Combinatorics.IsNonAttackingRookPlacement`: two rooks in
row `0`. -/
theorem exists_not_isNonAttackingRookPlacement :
    ∃ B ρ, ¬ IsNonAttackingRookPlacement B ρ :=
  ⟨{(0, 0), (0, 1)}, {(0, 0), (0, 1)}, by decide⟩

/-- The finite set of all non-nesting rook placements on a board `B : Finset (ℕ × ℕ)`. -/
@[expose] def nonNestingRookPlacements (B : Finset (ℕ × ℕ)) : Finset (Finset (ℕ × ℕ)) :=
  B.powerset.filter (IsNonNestingRookPlacement B)

/-- Definitional unfolding of `PaperLib.Combinatorics.nonNestingRookPlacements`. -/
theorem nonNestingRookPlacements_def (B : Finset (ℕ × ℕ)) :
    nonNestingRookPlacements B = B.powerset.filter (IsNonNestingRookPlacement B) :=
  rfl

@[simp, grind =]
theorem mem_nonNestingRookPlacements {B ρ : Finset (ℕ × ℕ)} :
    ρ ∈ nonNestingRookPlacements B ↔ IsNonNestingRookPlacement B ρ := by
  rw [nonNestingRookPlacements_def, Finset.mem_filter, Finset.mem_powerset]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨(isNonNestingRookPlacement_iff.mp h).1.1, h⟩⟩

/-- The `k`-th **non-nesting rook number** of `B`: the count of `k`-rook non-nesting placements. -/
@[expose] def nonNestingRookNumber (B : Finset (ℕ × ℕ)) (k : ℕ) : ℕ :=
  ((nonNestingRookPlacements B).filter fun ρ ↦ ρ.card = k).card

/-- Definitional unfolding of `PaperLib.Combinatorics.nonNestingRookNumber`. -/
theorem nonNestingRookNumber_def (B : Finset (ℕ × ℕ)) (k : ℕ) :
    nonNestingRookNumber B k = ((nonNestingRookPlacements B).filter fun ρ ↦ ρ.card = k).card :=
  rfl

/-- The **non-nesting rook polynomial** $M_B(t) = \sum_{\rho \in \mathrm{NN}(B)} t^{|\rho|}$. -/
@[expose] noncomputable def nonNestingRookPoly (B : Finset (ℕ × ℕ)) : ℝ[X] :=
  ∑ ρ ∈ nonNestingRookPlacements B, Polynomial.X ^ ρ.card

/-- Definitional unfolding of `PaperLib.Combinatorics.nonNestingRookPoly`. -/
theorem nonNestingRookPoly_def (B : Finset (ℕ × ℕ)) :
    nonNestingRookPoly B = ∑ ρ ∈ nonNestingRookPlacements B, Polynomial.X ^ ρ.card :=
  rfl

/-- Expansion of `nonNestingRookPoly B` in the monomial basis by rook cardinality. -/
theorem nonNestingRookPoly_eq_sum_nonNestingRookNumber (B : Finset (ℕ × ℕ)) :
    nonNestingRookPoly B =
      ∑ k ∈ Finset.range (B.card + 1),
        (nonNestingRookNumber B k : ℝ[X]) * Polynomial.X ^ k := by
  rw [nonNestingRookPoly_def]
  have hmaps : ∀ ρ ∈ nonNestingRookPlacements B, ρ.card ∈ Finset.range (B.card + 1) := fun ρ hρ ↦
    Finset.mem_range.mpr
      (Nat.lt_succ_iff.mpr (Finset.card_le_card (mem_nonNestingRookPlacements.mp hρ).1.1))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  calc
    ∑ ρ ∈ (nonNestingRookPlacements B).filter (fun ρ ↦ ρ.card = k), Polynomial.X ^ ρ.card
      = ∑ _ρ ∈ (nonNestingRookPlacements B).filter (fun ρ ↦ ρ.card = k), Polynomial.X ^ k :=
        Finset.sum_congr rfl fun ρ hρ ↦ by rw [(Finset.mem_filter.mp hρ).2]
    _ = (nonNestingRookNumber B k : ℝ[X]) * Polynomial.X ^ k := by
        rw [Finset.sum_const, nsmul_eq_mul, nonNestingRookNumber_def]

@[simp]
theorem coeff_nonNestingRookPoly (B : Finset (ℕ × ℕ)) (k : ℕ) :
    (nonNestingRookPoly B).coeff k = nonNestingRookNumber B k := by
  rw [nonNestingRookPoly_def]
  change Polynomial.lcoeff ℝ k (∑ ρ ∈ nonNestingRookPlacements B, Polynomial.X ^ ρ.card) = _
  rw [map_sum]
  have hsum :
      ∑ ρ ∈ nonNestingRookPlacements B, Polynomial.lcoeff ℝ k (Polynomial.X ^ ρ.card) =
        ∑ ρ ∈ nonNestingRookPlacements B, if ρ.card = k then (1 : ℝ) else 0 := by
    refine Finset.sum_congr rfl fun ρ _ ↦ ?_
    change (Polynomial.X ^ ρ.card : ℝ[X]).coeff k = _
    rw [Polynomial.coeff_X_pow]
    by_cases h : k = ρ.card
    · subst h; simp
    · simp [h, Ne.symm h]
  rw [hsum, Finset.sum_boole, nonNestingRookNumber_def]

@[simp]
theorem nonNestingRookNumber_zero (B : Finset (ℕ × ℕ)) : nonNestingRookNumber B 0 = 1 := by
  rw [nonNestingRookNumber_def]
  have h : (nonNestingRookPlacements B).filter (fun ρ ↦ ρ.card = 0) = {∅} := by
    ext ρ
    simp only [Finset.mem_filter, mem_nonNestingRookPlacements, Finset.card_eq_zero,
      Finset.mem_singleton]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ isNonNestingRookPlacement_empty B, h⟩⟩
  rw [h, Finset.card_singleton]

/-- There are no non-nesting placements of more than `B.card` rooks on `B`. -/
theorem nonNestingRookNumber_eq_zero_of_card_lt {B : Finset (ℕ × ℕ)} {k : ℕ}
    (hk : B.card < k) :
    nonNestingRookNumber B k = 0 := by
  rw [nonNestingRookNumber_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro ρ hρ hcard
  have hle := Finset.card_le_card (mem_nonNestingRookPlacements.mp hρ).1.1
  omega

/-- The constant term of `nonNestingRookPoly B` is `1`. -/
theorem coeff_nonNestingRookPoly_zero (B : Finset (ℕ × ℕ)) :
    (nonNestingRookPoly B).coeff 0 = 1 := by
  rw [coeff_nonNestingRookPoly, nonNestingRookNumber_zero, Nat.cast_one]

@[simp]
theorem nonNestingRookPoly_empty : nonNestingRookPoly ∅ = 1 := by
  rw [nonNestingRookPoly_def]
  have h : nonNestingRookPlacements ∅ = {∅} := by
    ext ρ
    simp only [mem_nonNestingRookPlacements, Finset.mem_singleton]
    exact ⟨fun h ↦ Finset.subset_empty.mp h.1.1, fun h ↦ h ▸ isNonNestingRookPlacement_empty ∅⟩
  rw [h, Finset.sum_singleton, Finset.card_empty, pow_zero]

/-- Every non-nesting rook polynomial is nonzero (its constant term is `1`). -/
theorem nonNestingRookPoly_ne_zero (B : Finset (ℕ × ℕ)) : nonNestingRookPoly B ≠ 0 := by
  intro h
  have h0 := congrArg (fun p : ℝ[X] ↦ p.coeff 0) h
  simp at h0

/-- Every coefficient of `nonNestingRookPoly B` is nonnegative. -/
theorem coeff_nonNestingRookPoly_nonneg (B : Finset (ℕ × ℕ)) (k : ℕ) :
    0 ≤ (nonNestingRookPoly B).coeff k := by
  rw [coeff_nonNestingRookPoly]; exact Nat.cast_nonneg _

@[simp]
theorem nonNestingRookPoly_singleton (c : ℕ × ℕ) :
    nonNestingRookPoly {c} = 1 + Polynomial.X := by
  rw [nonNestingRookPoly_def]
  have h : nonNestingRookPlacements {c} = {∅, {c}} := by
    ext ρ
    simp only [mem_nonNestingRookPlacements, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun hρ ↦ Finset.subset_singleton_iff.mp hρ.1.1, ?_⟩
    rintro (rfl | rfl)
    · exact isNonNestingRookPlacement_empty _
    · refine ⟨⟨Finset.Subset.refl _, ?_⟩, ?_⟩ <;> simp
  rw [h, Finset.sum_pair (by simp), Finset.card_empty, pow_zero, Finset.card_singleton, pow_one]

/-! ### Section 4: Board symmetries, shifts, NE/SW factorization, and cell deletion -/

/-- A cardinality-preserving equivalence between non-nesting rook placements yields identical
non-nesting rook polynomials. -/
theorem nonNestingRookPoly_eq_of_equiv {B₁ B₂ : Finset (ℕ × ℕ)}
    (e : {ρ // ρ ∈ nonNestingRookPlacements B₁} ≃ {ρ // ρ ∈ nonNestingRookPlacements B₂})
    (hcard : ∀ x, (e x).val.card = x.val.card) :
    nonNestingRookPoly B₁ = nonNestingRookPoly B₂ := by
  rw [nonNestingRookPoly_def, nonNestingRookPoly_def,
    ← Finset.sum_coe_sort (nonNestingRookPlacements B₁),
    ← Finset.sum_coe_sort (nonNestingRookPlacements B₂)]
  exact Fintype.sum_equiv e (fun x ↦ Polynomial.X ^ x.val.card) (fun x ↦ Polynomial.X ^ x.val.card)
    fun x ↦ by rw [hcard x]

/-- Mapping a board by a compatibility-preserving function preserves non-nesting placements. -/
theorem isNonNestingRookPlacement_image {B ρ : Finset (ℕ × ℕ)} {f : ℕ × ℕ → ℕ × ℕ}
    (hf : ∀ c₁ ∈ B, ∀ c₂ ∈ B, IsRookCompatible c₁ c₂ → IsRookCompatible (f c₁) (f c₂))
    (hρ : IsNonNestingRookPlacement B ρ) :
    IsNonNestingRookPlacement (B.image f) (ρ.image f) := by
  rw [isNonNestingRookPlacement_iff_isRookCompatible] at hρ ⊢
  refine ⟨Finset.image_subset_image hρ.1, fun d₁ hd₁ d₂ hd₂ hne ↦ ?_⟩
  obtain ⟨c₁, hc₁, rfl⟩ := Finset.mem_image.mp hd₁
  obtain ⟨c₂, hc₂, rfl⟩ := Finset.mem_image.mp hd₂
  exact hf c₁ (hρ.1 hc₁) c₂ (hρ.1 hc₂) (hρ.2 c₁ hc₁ c₂ hc₂ fun h ↦ hne (congrArg f h))

/-- A pair of mutually inverse compatibility-preserving board maps induces an equivalence on
non-nesting rook placements. -/
@[expose] def nonNestingRookPlacementsImageEquiv (B : Finset (ℕ × ℕ)) (f g : ℕ × ℕ → ℕ × ℕ)
    (hf : ∀ c₁ ∈ B, ∀ c₂ ∈ B, IsRookCompatible c₁ c₂ → IsRookCompatible (f c₁) (f c₂))
    (hg : ∀ d₁ ∈ B.image f, ∀ d₂ ∈ B.image f, IsRookCompatible d₁ d₂ →
      IsRookCompatible (g d₁) (g d₂))
    (hfg : ∀ c ∈ B, g (f c) = c) (hgf : ∀ d ∈ B.image f, f (g d) = d) :
    {ρ // ρ ∈ nonNestingRookPlacements B} ≃
      {ρ // ρ ∈ nonNestingRookPlacements (B.image f)} where
  toFun ρ := ⟨ρ.val.image f, mem_nonNestingRookPlacements.mpr
    (isNonNestingRookPlacement_image hf (mem_nonNestingRookPlacements.mp ρ.property))⟩
  invFun τ := ⟨τ.val.image g, by
    have hB : (B.image f).image g = B := by
      rw [Finset.image_image]; exact Finset.image_congr hfg |>.trans Finset.image_id
    have hτ := isNonNestingRookPlacement_image hg (mem_nonNestingRookPlacements.mp τ.property)
    rw [hB] at hτ
    exact mem_nonNestingRookPlacements.mpr hτ⟩
  left_inv ρ := Subtype.ext <| by
    have hsub := (isNonNestingRookPlacement_iff.mp (mem_nonNestingRookPlacements.mp ρ.property)).1.1
    dsimp only
    rw [Finset.image_image]
    exact (Finset.image_congr fun c hc ↦ hfg c (hsub hc)).trans Finset.image_id
  right_inv τ := Subtype.ext <| by
    have hsub := (isNonNestingRookPlacement_iff.mp (mem_nonNestingRookPlacements.mp τ.property)).1.1
    dsimp only
    rw [Finset.image_image]
    exact (Finset.image_congr fun d hd ↦ hgf d (hsub hd)).trans Finset.image_id

/-- Transpose a finite board `B : Finset (ℕ × ℕ)` by swapping row and column coordinates. -/
@[expose] def transposeBoard (B : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) :=
  B.image Prod.swap

/-- Definitional unfolding of `PaperLib.Combinatorics.transposeBoard`. -/
theorem transposeBoard_def (B : Finset (ℕ × ℕ)) : transposeBoard B = B.image Prod.swap := rfl

@[simp, grind =]
theorem mem_transposeBoard {B : Finset (ℕ × ℕ)} {c : ℕ × ℕ} :
    c ∈ transposeBoard B ↔ c.swap ∈ B := by
  rw [transposeBoard_def, Finset.mem_image]
  exact ⟨fun ⟨p, hp, hpeq⟩ ↦ by simpa [← hpeq] using hp, fun hc ↦ ⟨c.swap, hc, Prod.swap_swap c⟩⟩

@[simp]
theorem transposeBoard_transposeBoard (B : Finset (ℕ × ℕ)) :
    transposeBoard (transposeBoard B) = B := by ext c; simp

@[simp]
theorem card_transposeBoard (B : Finset (ℕ × ℕ)) : (transposeBoard B).card = B.card :=
  Finset.card_image_of_injective B Prod.swap_injective

/-- Swapping coordinates preserves `PaperLib.Combinatorics.IsRookCompatible`. -/
theorem isRookCompatible_swap {c₁ c₂ : ℕ × ℕ} (h : IsRookCompatible c₁ c₂) :
    IsRookCompatible c₁.swap c₂.swap := by
  simp only [isRookCompatible_iff, isNestingPair_iff, Prod.fst_swap, Prod.snd_swap] at h ⊢
  tauto

/-- Bijection between non-nesting rook placements on `B` and on `transposeBoard B`. -/
@[expose] def nonNestingRookPlacementsTransposeEquiv (B : Finset (ℕ × ℕ)) :
    {ρ // ρ ∈ nonNestingRookPlacements B} ≃
      {ρ // ρ ∈ nonNestingRookPlacements (transposeBoard B)} :=
  nonNestingRookPlacementsImageEquiv B Prod.swap Prod.swap
    (fun _ _ _ _ h ↦ isRookCompatible_swap h) (fun _ _ _ _ h ↦ isRookCompatible_swap h)
    (fun c _ ↦ Prod.swap_swap c) (fun d _ ↦ Prod.swap_swap d)

@[simp]
theorem nonNestingRookPlacementsTransposeEquiv_apply (B : Finset (ℕ × ℕ))
    (ρ : {ρ // ρ ∈ nonNestingRookPlacements B}) :
    (nonNestingRookPlacementsTransposeEquiv B ρ).val = transposeBoard ρ.val :=
  rfl

@[simp]
theorem nonNestingRookPlacementsTransposeEquiv_symm_apply (B : Finset (ℕ × ℕ))
    (ρ : {ρ // ρ ∈ nonNestingRookPlacements (transposeBoard B)}) :
    ((nonNestingRookPlacementsTransposeEquiv B).symm ρ).val = transposeBoard ρ.val :=
  rfl

@[simp]
theorem nonNestingRookPoly_transposeBoard (B : Finset (ℕ × ℕ)) :
    nonNestingRookPoly (transposeBoard B) = nonNestingRookPoly B :=
  (nonNestingRookPoly_eq_of_equiv (nonNestingRookPlacementsTransposeEquiv B) fun ρ ↦
    card_transposeBoard ρ.val).symm

end Combinatorics

namespace YoungDiagram

/-- Transposing both diagrams of a skew shape transposes its skew board. -/
theorem skewCells_transpose (μ lam : YoungDiagram) :
    skewCells μ.transpose lam.transpose =
      Combinatorics.transposeBoard (skewCells μ lam) := by ext c; simp

end YoungDiagram

namespace Combinatorics

@[simp]
theorem nonNestingRookPoly_skewCells_transpose (μ lam : YoungDiagram) :
    nonNestingRookPoly (YoungDiagram.skewCells μ.transpose lam.transpose) =
      nonNestingRookPoly (YoungDiagram.skewCells μ lam) := by
  rw [YoungDiagram.skewCells_transpose, nonNestingRookPoly_transposeBoard]

/-- Rotate a cell `p` by $180^\circ$ inside the `r × c` bounding rectangle. -/
@[expose] def rotateCell (r c : ℕ) (p : ℕ × ℕ) : ℕ × ℕ :=
  (r - 1 - p.1, c - 1 - p.2)

/-- Definitional unfolding of `PaperLib.Combinatorics.rotateCell`. -/
theorem rotateCell_def (r c : ℕ) (p : ℕ × ℕ) :
    rotateCell r c p = (r - 1 - p.1, c - 1 - p.2) :=
  rfl

/-- `rotateCell r c` is an involution on cells inside the `r × c` rectangle. -/
theorem rotateCell_rotateCell {r c : ℕ} {p : ℕ × ℕ} (hp1 : p.1 < r) (hp2 : p.2 < c) :
    rotateCell r c (rotateCell r c p) = p := by
  rcases p with ⟨i, j⟩; simp only [rotateCell_def, Prod.mk.injEq]; omega

/-- Rotate a board `B : Finset (ℕ × ℕ)` by $180^\circ$ inside the `r × c` rectangle. -/
@[expose] def rotateBoard (r c : ℕ) (B : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) :=
  B.image (rotateCell r c)

/-- Definitional unfolding of `PaperLib.Combinatorics.rotateBoard`. -/
theorem rotateBoard_def (r c : ℕ) (B : Finset (ℕ × ℕ)) :
    rotateBoard r c B = B.image (rotateCell r c) :=
  rfl

/-- Membership in `rotateBoard r c B` when `B` fits in the `r × c` rectangle. -/
theorem mem_rotateBoard_of_bounds {r c : ℕ} {B : Finset (ℕ × ℕ)}
    (hB : ∀ p ∈ B, p.1 < r ∧ p.2 < c) {q : ℕ × ℕ} :
    q ∈ rotateBoard r c B ↔ q.1 < r ∧ q.2 < c ∧ rotateCell r c q ∈ B := by
  rw [rotateBoard_def, Finset.mem_image]
  constructor
  · rintro ⟨p, hp, rfl⟩
    have ⟨hp1, hp2⟩ := hB p hp
    refine ⟨by dsimp [rotateCell]; omega, by dsimp [rotateCell]; omega, ?_⟩
    rwa [rotateCell_rotateCell hp1 hp2]
  · rintro ⟨hq1, hq2, hmem⟩
    exact ⟨rotateCell r c q, hmem, rotateCell_rotateCell hq1 hq2⟩

/-- Rotating a bounded board preserves its cardinality. -/
theorem card_rotateBoard {r c : ℕ} {B : Finset (ℕ × ℕ)}
    (hB : ∀ p ∈ B, p.1 < r ∧ p.2 < c) :
    (rotateBoard r c B).card = B.card := by
  refine Finset.card_image_of_injOn fun p₁ hp₁ p₂ hp₂ heq ↦ ?_
  have h1 := hB p₁ hp₁; have h2 := hB p₂ hp₂
  have h := congrArg (rotateCell r c) heq
  rwa [rotateCell_rotateCell h1.1 h1.2, rotateCell_rotateCell h2.1 h2.2] at h

/-- Half-circle rotation preserves `PaperLib.Combinatorics.IsRookCompatible` on bounded cells. -/
theorem isRookCompatible_rotateCell {r c : ℕ} {p₁ p₂ : ℕ × ℕ}
    (h1 : p₁.1 < r ∧ p₁.2 < c) (h2 : p₂.1 < r ∧ p₂.2 < c) (hc : IsRookCompatible p₁ p₂) :
    IsRookCompatible (rotateCell r c p₁) (rotateCell r c p₂) := by
  simp only [isRookCompatible_iff, isNestingPair_iff, rotateCell_def] at hc ⊢
  omega

/-- Bijection between non-nesting rook placements on a bounded board `B` and on
`rotateBoard r c B`. -/
@[expose] def nonNestingRookPlacementsRotateEquiv {r c : ℕ} {B : Finset (ℕ × ℕ)}
    (hB : ∀ p ∈ B, p.1 < r ∧ p.2 < c) :
    {ρ // ρ ∈ nonNestingRookPlacements B} ≃
      {ρ // ρ ∈ nonNestingRookPlacements (rotateBoard r c B)} :=
  nonNestingRookPlacementsImageEquiv B (rotateCell r c) (rotateCell r c)
    (fun p₁ hp₁ p₂ hp₂ hc ↦ isRookCompatible_rotateCell (hB p₁ hp₁) (hB p₂ hp₂) hc)
    (fun _ hq₁ _ hq₂ hc ↦
      have h1 := (mem_rotateBoard_of_bounds hB).mp hq₁
      have h2 := (mem_rotateBoard_of_bounds hB).mp hq₂
      isRookCompatible_rotateCell ⟨h1.1, h1.2.1⟩ ⟨h2.1, h2.2.1⟩ hc)
    (fun p hp ↦ rotateCell_rotateCell (hB p hp).1 (hB p hp).2)
    (fun _ hq ↦
      have h := (mem_rotateBoard_of_bounds hB).mp hq
      rotateCell_rotateCell h.1 h.2.1)

@[simp]
theorem nonNestingRookPlacementsRotateEquiv_apply {r c : ℕ} {B : Finset (ℕ × ℕ)}
    (hB : ∀ p ∈ B, p.1 < r ∧ p.2 < c) (ρ : {ρ // ρ ∈ nonNestingRookPlacements B}) :
    (nonNestingRookPlacementsRotateEquiv hB ρ).val = rotateBoard r c ρ.val :=
  rfl

@[simp]
theorem nonNestingRookPlacementsRotateEquiv_symm_apply {r c : ℕ} {B : Finset (ℕ × ℕ)}
    (hB : ∀ p ∈ B, p.1 < r ∧ p.2 < c)
    (ρ : {ρ // ρ ∈ nonNestingRookPlacements (rotateBoard r c B)}) :
    ((nonNestingRookPlacementsRotateEquiv hB).symm ρ).val = rotateBoard r c ρ.val :=
  rfl

/-- Half-circle ($180^\circ$) rotation preserves the non-nesting rook polynomial of a bounded
board. -/
theorem nonNestingRookPoly_rotateBoard {r c : ℕ} {B : Finset (ℕ × ℕ)}
    (hB : ∀ p ∈ B, p.1 < r ∧ p.2 < c) :
    nonNestingRookPoly (rotateBoard r c B) = nonNestingRookPoly B :=
  (nonNestingRookPoly_eq_of_equiv (nonNestingRookPlacementsRotateEquiv hB) fun ρ ↦
    card_rotateBoard fun p hp ↦ hB p ((mem_nonNestingRookPlacements.mp ρ.property).1.1 hp)).symm

/-- Translate a board `B : Finset (ℕ × ℕ)` by `(dr, dc)`. -/
@[expose] def shiftBoard (dr dc : ℕ) (B : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) :=
  B.image fun p ↦ (p.1 + dr, p.2 + dc)

/-- Definitional unfolding of `PaperLib.Combinatorics.shiftBoard`. -/
theorem shiftBoard_def (dr dc : ℕ) (B : Finset (ℕ × ℕ)) :
    shiftBoard dr dc B = B.image fun p ↦ (p.1 + dr, p.2 + dc) :=
  rfl

@[grind =]
theorem mem_shiftBoard_iff {dr dc : ℕ} {B : Finset (ℕ × ℕ)} {q : ℕ × ℕ} :
    q ∈ shiftBoard dr dc B ↔ dr ≤ q.1 ∧ dc ≤ q.2 ∧ (q.1 - dr, q.2 - dc) ∈ B := by
  rw [shiftBoard_def, Finset.mem_image]
  constructor
  · rintro ⟨⟨a, b⟩, hab, rfl⟩; simp [hab]
  · rintro ⟨h1, h2, hmem⟩
    refine ⟨(q.1 - dr, q.2 - dc), hmem, ?_⟩
    rcases q with ⟨i, j⟩; simp only [Prod.mk.injEq]; omega

@[simp]
theorem card_shiftBoard (dr dc : ℕ) (B : Finset (ℕ × ℕ)) :
    (shiftBoard dr dc B).card = B.card := by
  refine Finset.card_image_of_injective B fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h ↦ ?_
  simp only [Prod.mk.injEq] at h
  exact Prod.ext (Nat.add_right_cancel h.1) (Nat.add_right_cancel h.2)

/-- Bijection between non-nesting rook placements on `B` and on `shiftBoard dr dc B`. -/
@[expose] def nonNestingRookPlacementsShiftEquiv (dr dc : ℕ) (B : Finset (ℕ × ℕ)) :
    {ρ // ρ ∈ nonNestingRookPlacements B} ≃
      {ρ // ρ ∈ nonNestingRookPlacements (shiftBoard dr dc B)} :=
  nonNestingRookPlacementsImageEquiv B
    (fun p ↦ (p.1 + dr, p.2 + dc)) (fun q ↦ (q.1 - dr, q.2 - dc))
    (fun _ _ _ _ h ↦ by simp only [isRookCompatible_iff, isNestingPair_iff] at h ⊢; omega)
    (fun q₁ hq₁ q₂ hq₂ h ↦ by
      have h1 := mem_shiftBoard_iff.mp hq₁; have h2 := mem_shiftBoard_iff.mp hq₂
      simp only [isRookCompatible_iff, isNestingPair_iff] at h ⊢; omega)
    (fun ⟨a, b⟩ _ ↦ by simp)
    (fun ⟨a, b⟩ hq ↦ by
      have h := mem_shiftBoard_iff.mp hq; simp only [Prod.mk.injEq]; omega)

@[simp]
theorem nonNestingRookPlacementsShiftEquiv_apply (dr dc : ℕ) (B : Finset (ℕ × ℕ))
    (ρ : {ρ // ρ ∈ nonNestingRookPlacements B}) :
    (nonNestingRookPlacementsShiftEquiv dr dc B ρ).val = shiftBoard dr dc ρ.val :=
  rfl

@[simp]
theorem nonNestingRookPlacementsShiftEquiv_symm_apply (dr dc : ℕ) (B : Finset (ℕ × ℕ))
    (ρ : {ρ // ρ ∈ nonNestingRookPlacements (shiftBoard dr dc B)}) :
    ((nonNestingRookPlacementsShiftEquiv dr dc B).symm ρ).val =
      ρ.val.image fun q ↦ (q.1 - dr, q.2 - dc) :=
  rfl

@[simp]
theorem nonNestingRookPoly_shiftBoard (dr dc : ℕ) (B : Finset (ℕ × ℕ)) :
    nonNestingRookPoly (shiftBoard dr dc B) = nonNestingRookPoly B :=
  (nonNestingRookPoly_eq_of_equiv (nonNestingRookPlacementsShiftEquiv dr dc B) fun ρ ↦
    card_shiftBoard dr dc ρ.val).symm

/-- Bijection factoring non-nesting rook placements on a NE/SW-separated union `B₁ ∪ B₂` into
independent pairs of placements on `B₁` and `B₂`. -/
@[expose] def nonNestingRookPlacementsUnionEquivProd {B₁ B₂ : Finset (ℕ × ℕ)}
    (hsep : ∀ p₁ ∈ B₁, ∀ p₂ ∈ B₂, p₁.1 < p₂.1 ∧ p₂.2 < p₁.2) :
    {ρ // ρ ∈ nonNestingRookPlacements (B₁ ∪ B₂)} ≃
      {ρ₁ // ρ₁ ∈ nonNestingRookPlacements B₁} × {ρ₂ // ρ₂ ∈ nonNestingRookPlacements B₂} where
  toFun ρ :=
    (⟨ρ.val ∩ B₁, by
        have hρ := isNonNestingRookPlacement_iff_isRookCompatible.mp
          (mem_nonNestingRookPlacements.mp ρ.property)
        exact mem_nonNestingRookPlacements.mpr
          (isNonNestingRookPlacement_iff_isRookCompatible.mpr
            ⟨Finset.inter_subset_right, fun c₁ hc₁ c₂ hc₂ hne ↦
              hρ.2 c₁ (Finset.mem_of_mem_inter_left hc₁)
                c₂ (Finset.mem_of_mem_inter_left hc₂) hne⟩)⟩,
      ⟨ρ.val ∩ B₂, by
        have hρ := isNonNestingRookPlacement_iff_isRookCompatible.mp
          (mem_nonNestingRookPlacements.mp ρ.property)
        exact mem_nonNestingRookPlacements.mpr
          (isNonNestingRookPlacement_iff_isRookCompatible.mpr
            ⟨Finset.inter_subset_right, fun c₁ hc₁ c₂ hc₂ hne ↦
              hρ.2 c₁ (Finset.mem_of_mem_inter_left hc₁)
                c₂ (Finset.mem_of_mem_inter_left hc₂) hne⟩)⟩)
  invFun p :=
    ⟨p.1.val ∪ p.2.val, by
      have h₁ := isNonNestingRookPlacement_iff_isRookCompatible.mp
        (mem_nonNestingRookPlacements.mp p.1.property)
      have h₂ := isNonNestingRookPlacement_iff_isRookCompatible.mp
        (mem_nonNestingRookPlacements.mp p.2.property)
      refine mem_nonNestingRookPlacements.mpr (isNonNestingRookPlacement_iff_isRookCompatible.mpr
        ⟨Finset.union_subset_union h₁.1 h₂.1, fun c₁ hc₁ c₂ hc₂ hne ↦ ?_⟩)
      rcases Finset.mem_union.mp hc₁ with h1 | h1 <;> rcases Finset.mem_union.mp hc₂ with h2 | h2
      · exact h₁.2 c₁ h1 c₂ h2 hne
      · have hs := hsep c₁ (h₁.1 h1) c₂ (h₂.1 h2)
        simp only [isRookCompatible_iff, isNestingPair_iff]; omega
      · have hs := hsep c₂ (h₁.1 h2) c₁ (h₂.1 h1)
        simp only [isRookCompatible_iff, isNestingPair_iff]; omega
      · exact h₂.2 c₁ h1 c₂ h2 hne⟩
  left_inv ρ := Subtype.ext <| by
    dsimp only
    rw [← Finset.inter_union_distrib_left]
    exact Finset.inter_eq_left.mpr
      (isNonNestingRookPlacement_iff_isRookCompatible.mp
          (mem_nonNestingRookPlacements.mp ρ.property)).1
  right_inv p := by
    have hdisj : Disjoint B₁ B₂ := Finset.disjoint_left.mpr fun c hc₁ hc₂ ↦
      (hsep c hc₁ c hc₂).1.false
    have h₁ := (isNonNestingRookPlacement_iff_isRookCompatible.mp
      (mem_nonNestingRookPlacements.mp p.1.property)).1
    have h₂ := (isNonNestingRookPlacement_iff_isRookCompatible.mp
      (mem_nonNestingRookPlacements.mp p.2.property)).1
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · dsimp only
      rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr h₁,
        Finset.disjoint_iff_inter_eq_empty.mp (hdisj.symm.mono_left h₂), Finset.union_empty]
    · dsimp only
      rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr h₂,
        Finset.disjoint_iff_inter_eq_empty.mp (hdisj.mono_left h₁), Finset.empty_union]

@[simp]
theorem nonNestingRookPlacementsUnionEquivProd_apply {B₁ B₂ : Finset (ℕ × ℕ)}
    (hsep : ∀ p₁ ∈ B₁, ∀ p₂ ∈ B₂, p₁.1 < p₂.1 ∧ p₂.2 < p₁.2)
    (ρ : {ρ // ρ ∈ nonNestingRookPlacements (B₁ ∪ B₂)}) :
    ((nonNestingRookPlacementsUnionEquivProd hsep ρ).1.val,
      (nonNestingRookPlacementsUnionEquivProd hsep ρ).2.val) = (ρ.val ∩ B₁, ρ.val ∩ B₂) :=
  rfl

@[simp]
theorem nonNestingRookPlacementsUnionEquivProd_symm_apply {B₁ B₂ : Finset (ℕ × ℕ)}
    (hsep : ∀ p₁ ∈ B₁, ∀ p₂ ∈ B₂, p₁.1 < p₂.1 ∧ p₂.2 < p₁.2)
    (p : {ρ₁ // ρ₁ ∈ nonNestingRookPlacements B₁} × {ρ₂ // ρ₂ ∈ nonNestingRookPlacements B₂}) :
    ((nonNestingRookPlacementsUnionEquivProd hsep).symm p).val = p.1.val ∪ p.2.val :=
  rfl

/-- Disjoint NE/SW factorization of non-nesting rook polynomials: if every cell of `B₁` lies
strictly above and to the right of every cell of `B₂`, then
`nonNestingRookPoly (B₁ ∪ B₂) = nonNestingRookPoly B₁ * nonNestingRookPoly B₂`. -/
theorem nonNestingRookPoly_union_eq_mul {B₁ B₂ : Finset (ℕ × ℕ)}
    (hsep : ∀ p₁ ∈ B₁, ∀ p₂ ∈ B₂, p₁.1 < p₂.1 ∧ p₂.2 < p₁.2) :
    nonNestingRookPoly (B₁ ∪ B₂) = nonNestingRookPoly B₁ * nonNestingRookPoly B₂ := by
  have hdisj : Disjoint B₁ B₂ := Finset.disjoint_left.mpr fun c hc₁ hc₂ ↦
    (hsep c hc₁ c hc₂).1.false
  rw [nonNestingRookPoly_def, nonNestingRookPoly_def, nonNestingRookPoly_def,
    ← Finset.sum_coe_sort (nonNestingRookPlacements (B₁ ∪ B₂)),
    ← Finset.sum_coe_sort (nonNestingRookPlacements B₁),
    ← Finset.sum_coe_sort (nonNestingRookPlacements B₂),
    Fintype.sum_mul_sum, ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (nonNestingRookPlacementsUnionEquivProd hsep) _ _ fun ρ ↦ ?_
  have hsub := (mem_nonNestingRookPlacements.mp ρ.property).1.1
  have hcard : ρ.val.card = (ρ.val ∩ B₁).card + (ρ.val ∩ B₂).card := by
    rw [← Finset.card_union_of_disjoint
        (hdisj.mono Finset.inter_subset_right Finset.inter_subset_right),
      ← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hsub]
  simp only [nonNestingRookPlacementsUnionEquivProd, Equiv.coe_fn_mk, hcard, pow_add]

private theorem sum_filter_mem_nonNestingRookPlacements {B : Finset (ℕ × ℕ)} {c : ℕ × ℕ}
    (hc : c ∈ B) :
    ∑ ρ ∈ (nonNestingRookPlacements B).filter (fun ρ ↦ c ∈ ρ), (Polynomial.X : ℝ[X]) ^ ρ.card =
      Polynomial.X * nonNestingRookPoly (B.filter (IsRookCompatible c)) := by
  rw [nonNestingRookPoly_def, Finset.mul_sum]
  refine Finset.sum_nbij' (fun ρ ↦ ρ.erase c) (fun τ ↦ insert c τ) ?_ ?_ ?_ ?_ ?_
  · intro ρ hρ
    rw [Finset.mem_filter, mem_nonNestingRookPlacements,
      isNonNestingRookPlacement_iff_isRookCompatible] at hρ
    rw [mem_nonNestingRookPlacements, isNonNestingRookPlacement_iff_isRookCompatible]
    refine ⟨fun d hd ↦ ?_, fun d₁ hd₁ d₂ hd₂ hne ↦
      hρ.1.2 d₁ (Finset.mem_of_mem_erase hd₁) d₂ (Finset.mem_of_mem_erase hd₂) hne⟩
    have ⟨hne, hdρ⟩ := Finset.mem_erase.mp hd
    exact Finset.mem_filter.mpr ⟨hρ.1.1 hdρ, hρ.1.2 c hρ.2 d hdρ hne.symm⟩
  · intro τ hτ
    rw [mem_nonNestingRookPlacements, isNonNestingRookPlacement_iff_isRookCompatible] at hτ
    rw [Finset.mem_filter, mem_nonNestingRookPlacements,
      isNonNestingRookPlacement_iff_isRookCompatible]
    refine ⟨⟨Finset.insert_subset hc (hτ.1.trans (Finset.filter_subset _ _)),
      fun c₁ hc₁ c₂ hc₂ hne ↦ ?_⟩, Finset.mem_insert_self c τ⟩
    rcases Finset.mem_insert.mp hc₁ with rfl | h1 <;> rcases Finset.mem_insert.mp hc₂ with rfl | h2
    · exact (hne rfl).elim
    · exact (Finset.mem_filter.mp (hτ.1 h2)).2
    · exact isRookCompatible_symm.mp (Finset.mem_filter.mp (hτ.1 h1)).2
    · exact hτ.2 c₁ h1 c₂ h2 hne
  · intro ρ hρ; exact Finset.insert_erase (Finset.mem_filter.mp hρ).2
  · intro τ hτ
    have hcnot : c ∉ τ := fun hcτ ↦
      isRookCompatible_irrefl c
        (Finset.mem_filter.mp ((mem_nonNestingRookPlacements.mp hτ).1.1 hcτ)).2
    exact Finset.erase_insert hcnot
  · intro ρ hρ
    rw [← Finset.card_erase_add_one (Finset.mem_filter.mp hρ).2, pow_succ']

/-- Single-cell deletion recurrence: for any cell `c ∈ B`, placements on `B` split into those
avoiding `c` and those placing a rook at `c`. -/
theorem nonNestingRookPoly_eq_erase_add_X_mul_filter {B : Finset (ℕ × ℕ)} {c : ℕ × ℕ}
    (hc : c ∈ B) :
    nonNestingRookPoly B =
      nonNestingRookPoly (B.erase c) +
        Polynomial.X * nonNestingRookPoly (B.filter (IsRookCompatible c)) := by
  rw [nonNestingRookPoly_def, ← Finset.sum_filter_add_sum_filter_not _ (fun ρ ↦ c ∈ ρ),
    add_comm, sum_filter_mem_nonNestingRookPlacements hc]
  congr 1
  rw [nonNestingRookPoly_def]
  congr 1
  ext ρ
  simp only [Finset.mem_filter, mem_nonNestingRookPlacements,
    isNonNestingRookPlacement_iff_isRookCompatible, Finset.subset_erase]
  exact ⟨fun ⟨⟨hsub, hcomp⟩, hnot⟩ ↦ ⟨⟨hsub, hnot⟩, hcomp⟩,
    fun ⟨⟨hsub, hnot⟩, hcomp⟩ ↦ ⟨⟨hsub, hcomp⟩, hnot⟩⟩

/-- Pointwise addition of natural-number coefficient lists, zero-padded on the right. -/
@[expose] def addNatList : List ℕ → List ℕ → List ℕ
  | [], bs => bs
  | as, [] => as
  | a :: as, b :: bs => (a + b) :: addNatList as bs

@[simp]
theorem addNatList_nil_left (bs : List ℕ) : addNatList [] bs = bs := rfl

@[simp]
theorem addNatList_nil_right (as : List ℕ) : addNatList as [] = as := by cases as <;> rfl

@[simp]
theorem addNatList_cons_cons (a b : ℕ) (as bs : List ℕ) :
    addNatList (a :: as) (b :: bs) = (a + b) :: addNatList as bs := rfl

/-- Computable coefficient list of the non-nesting rook polynomial of a board given as a list of
cells `l : List (ℕ × ℕ)` (duplicates are ignored). -/
@[expose] def rookCoeffList : List (ℕ × ℕ) → List ℕ
  | [] => [1]
  | c :: cs =>
    addNatList
      (rookCoeffList (cs.filter fun d ↦ decide (d ≠ c)))
      (0 :: rookCoeffList (cs.filter fun d ↦ decide (IsRookCompatible c d)))
termination_by l => l.length
decreasing_by
  all_goals
    simp only [List.length_unattach]
    exact Nat.lt_succ_of_le ((List.length_filter_le _ _).trans_eq List.length_attach)

/-- Evaluate a list of natural-number coefficients `[a₀, a₁, …]` as the real polynomial
`∑ k, a_k X^k`. -/
@[expose] noncomputable def polyOfNatList : List ℕ → ℝ[X]
  | [] => 0
  | a :: as => (a : ℝ[X]) + Polynomial.X * polyOfNatList as

@[simp]
theorem polyOfNatList_nil : polyOfNatList [] = 0 := rfl

@[simp]
theorem polyOfNatList_cons (a : ℕ) (as : List ℕ) :
    polyOfNatList (a :: as) = (a : ℝ[X]) + Polynomial.X * polyOfNatList as := rfl

/-- `polyOfNatList` converts `addNatList` into polynomial addition. -/
theorem polyOfNatList_addNatList :
    ∀ as bs : List ℕ, polyOfNatList (addNatList as bs) = polyOfNatList as + polyOfNatList bs
  | [], _ => by simp
  | _ :: _, [] => by simp
  | _ :: as, _ :: bs => by
    simp only [addNatList_cons_cons, polyOfNatList_cons, Nat.cast_add,
      polyOfNatList_addNatList as bs]
    ring

/-- Correctness of the computable evaluator `rookCoeffList`: for every cell list `l`, the
non-nesting rook polynomial of `l.toFinset` equals `polyOfNatList (rookCoeffList l)`. -/
theorem nonNestingRookPoly_toFinset_eq_polyOfNatList (l : List (ℕ × ℕ)) :
    nonNestingRookPoly l.toFinset = polyOfNatList (rookCoeffList l) := by
  induction hn : l.length using Nat.strong_induction_on generalizing l with
  | ind n ih =>
    cases l with
    | nil => simp [rookCoeffList]
    | cons c cs =>
      have hlen : cs.length < n := by simp [← hn]
      have hc : c ∈ (c :: cs).toFinset := by simp
      rw [nonNestingRookPoly_eq_erase_add_X_mul_filter hc, rookCoeffList,
        polyOfNatList_addNatList, polyOfNatList_cons, Nat.cast_zero, zero_add]
      have hrest :
          (c :: cs).toFinset.erase c = (cs.filter fun d ↦ decide (d ≠ c)).toFinset := by
        ext d
        simp only [Finset.mem_erase, List.mem_toFinset, List.mem_cons, List.mem_filter,
          decide_eq_true_eq]
        tauto
      have hcompat :
          (c :: cs).toFinset.filter (IsRookCompatible c) =
            (cs.filter fun d ↦ decide (IsRookCompatible c d)).toFinset := by
        ext d
        simp only [Finset.mem_filter, List.mem_toFinset, List.mem_cons, List.mem_filter,
          decide_eq_true_eq]
        exact ⟨fun ⟨h, hc⟩ ↦ ⟨h.resolve_left fun heq ↦ isRookCompatible_irrefl d (heq ▸ hc), hc⟩,
          fun ⟨hd, hc⟩ ↦ ⟨Or.inr hd, hc⟩⟩
      rw [hrest, hcompat,
        ih _ (Nat.lt_of_le_of_lt (List.length_filter_le _ _) hlen) _ rfl,
        ih _ (Nat.lt_of_le_of_lt (List.length_filter_le _ _) hlen) _ rfl]

/-! ### Section 5: Column deletion recurrence for Young diagrams -/

private theorem shiftBoard_colDelete_cells (lam : YoungDiagram) :
    shiftBoard 0 1 (YoungDiagram.colDelete lam).cells = lam.cells.filter fun c ↦ 0 < c.2 := by
  ext ⟨i, j⟩
  simp only [mem_shiftBoard_iff, Nat.zero_le, Nat.sub_zero, true_and, YoungDiagram.mem_cells,
    YoungDiagram.mem_colDelete, Finset.mem_filter]
  refine ⟨fun ⟨hj, h⟩ ↦ ⟨(show j - 1 + 1 = j by omega) ▸ h, by omega⟩,
    fun ⟨h, hj⟩ ↦ ⟨by omega, (show j - 1 + 1 = j by omega).symm ▸ h⟩⟩

private theorem shiftBoard_colDelete_prefixTruncate_cells (lam : YoungDiagram) (i : ℕ) :
    shiftBoard 0 1 (YoungDiagram.prefixTruncate (YoungDiagram.colDelete lam) i).cells =
      lam.cells.filter (IsRookCompatible (i, 0)) := by
  ext ⟨r, c⟩
  simp only [mem_shiftBoard_iff, Nat.zero_le, Nat.sub_zero, true_and, YoungDiagram.mem_cells,
    YoungDiagram.mem_prefixTruncate, YoungDiagram.mem_colDelete, Finset.mem_filter,
    isRookCompatible_iff, isNestingPair_iff]
  refine ⟨fun ⟨hc, hri, h⟩ ↦ ⟨(show c - 1 + 1 = c by omega) ▸ h, by omega, by omega, by omega⟩,
    fun ⟨h, hne1, hne2, hnot⟩ ↦ ⟨by omega, by omega, (show c - 1 + 1 = c by omega).symm ▸ h⟩⟩

/-- **Column deletion recurrence for Young diagrams**: deleting column `0` from `lam` decomposes its
non-nesting rook polynomial into placements avoiding column `0` (`PaperLib.YoungDiagram.colDelete`)
and placements with a rook in column `0` at row `i < lam.colLen 0`
(`PaperLib.YoungDiagram.prefixTruncate (PaperLib.YoungDiagram.colDelete lam) i`). -/
theorem nonNestingRookPoly_cells_eq_colDelete_add_sum_prefixTruncate (lam : YoungDiagram) :
    nonNestingRookPoly lam.cells =
      nonNestingRookPoly (YoungDiagram.colDelete lam).cells +
        Polynomial.X * ∑ i ∈ Finset.range (lam.colLen 0),
          nonNestingRookPoly
            (YoungDiagram.prefixTruncate (YoungDiagram.colDelete lam) i).cells := by
  rw [nonNestingRookPoly_def,
    ← Finset.sum_filter_add_sum_filter_not _ (fun ρ ↦ ∀ c ∈ ρ, 0 < c.2)]
  congr 1
  · rw [← nonNestingRookPoly_shiftBoard 0 1 (YoungDiagram.colDelete lam).cells,
      shiftBoard_colDelete_cells, nonNestingRookPoly_def]
    congr 1
    ext ρ
    simp only [Finset.mem_filter, mem_nonNestingRookPlacements,
      isNonNestingRookPlacement_iff_isRookCompatible]
    exact ⟨fun ⟨⟨hsub, hcomp⟩, hpos⟩ ↦
        ⟨fun c hc ↦ Finset.mem_filter.mpr ⟨hsub hc, hpos c hc⟩, hcomp⟩,
      fun ⟨hsub, hcomp⟩ ↦ ⟨⟨hsub.trans (Finset.filter_subset _ _), hcomp⟩,
        fun c hc ↦ (Finset.mem_filter.mp (hsub hc)).2⟩⟩
  · have hpart :
        (nonNestingRookPlacements lam.cells).filter (fun ρ ↦ ¬ ∀ c ∈ ρ, 0 < c.2) =
          (Finset.range (lam.colLen 0)).biUnion fun i ↦
            (nonNestingRookPlacements lam.cells).filter fun ρ ↦ (i, 0) ∈ ρ := by
      ext ρ
      simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range,
        mem_nonNestingRookPlacements, not_forall, not_lt, Nat.le_zero]
      exact ⟨fun ⟨hρ, ⟨i, j⟩, hij, hj⟩ ↦ ⟨i, YoungDiagram.mem_iff_lt_colLen.mp
          ((YoungDiagram.mem_cells _).mp (hρ.1.1 (hj ▸ hij))), hρ, hj ▸ hij⟩,
        fun ⟨i, _, hρ, hi0⟩ ↦ ⟨hρ, (i, 0), hi0, rfl⟩⟩
    have hdisj :
        Set.PairwiseDisjoint (Finset.range (lam.colLen 0) : Set ℕ) fun i ↦
          (nonNestingRookPlacements lam.cells).filter fun ρ ↦ (i, 0) ∈ ρ := by
      intro i₁ _ i₂ _ hne
      dsimp [Function.onFun]
      rw [Finset.disjoint_left]
      intro ρ h₁ h₂
      rw [Finset.mem_filter, mem_nonNestingRookPlacements] at h₁ h₂
      exact (h₁.1.1.2 (i₁, 0) h₁.2 (i₂, 0) h₂.2 fun h ↦ hne (Prod.mk.inj h).1).2 rfl
    rw [hpart, Finset.sum_biUnion hdisj, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi0 : (i, 0) ∈ lam.cells :=
      (YoungDiagram.mem_cells _).mpr (YoungDiagram.mem_iff_lt_colLen.mpr (Finset.mem_range.mp hi))
    rw [sum_filter_mem_nonNestingRookPlacements hi0,
      ← shiftBoard_colDelete_prefixTruncate_cells lam i, nonNestingRookPoly_shiftBoard]

/-- Column deletion recurrence at the level of non-nesting rook numbers. -/
theorem nonNestingRookNumber_cells_succ (lam : YoungDiagram) (k : ℕ) :
    nonNestingRookNumber lam.cells (k + 1) =
      nonNestingRookNumber (YoungDiagram.colDelete lam).cells (k + 1) +
        ∑ i ∈ Finset.range (lam.colLen 0),
          nonNestingRookNumber
            (YoungDiagram.prefixTruncate (YoungDiagram.colDelete lam) i).cells k := by
  have h := congrArg (fun p : ℝ[X] ↦ p.coeff (k + 1))
    (nonNestingRookPoly_cells_eq_colDelete_add_sum_prefixTruncate lam)
  rw [Polynomial.coeff_add, Polynomial.coeff_X_mul] at h
  have hsum :
      (∑ i ∈ Finset.range (lam.colLen 0),
        nonNestingRookPoly
          (YoungDiagram.prefixTruncate (YoungDiagram.colDelete lam) i).cells).coeff k =
        ∑ i ∈ Finset.range (lam.colLen 0),
          (nonNestingRookNumber
            (YoungDiagram.prefixTruncate (YoungDiagram.colDelete lam) i).cells k : ℝ) := by
    change Polynomial.lcoeff ℝ k _ = _
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ coeff_nonNestingRookPoly _ k
  rw [coeff_nonNestingRookPoly, coeff_nonNestingRookPoly, hsum] at h
  exact_mod_cast h

/-- Column deletion recurrence specialized to truncated staircases. -/
theorem nonNestingRookPoly_truncatedStaircase_succ (n k : ℕ) :
    nonNestingRookPoly (YoungDiagram.truncatedStaircase (n + 1) k).cells =
      nonNestingRookPoly (YoungDiagram.truncatedStaircase n k).cells +
        Polynomial.X * ∑ i ∈ Finset.range (min k (n + 1)),
          nonNestingRookPoly (YoungDiagram.truncatedStaircase n i).cells := by
  rw [nonNestingRookPoly_cells_eq_colDelete_add_sum_prefixTruncate,
    YoungDiagram.colDelete_truncatedStaircase_succ, YoungDiagram.colLen_zero_truncatedStaircase]
  congr 2
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hik : i < k := (lt_min_iff.mp (Finset.mem_range.mp hi)).1
  rw [YoungDiagram.truncatedStaircase_def, YoungDiagram.prefixTruncate_prefixTruncate,
    min_eq_right hik.le, ← YoungDiagram.truncatedStaircase_def]

/-- Column deletion recurrence specialized to full staircases:
$M_{\delta_{n+1}}(t) = (1 + t) M_{\delta_n}(t) + t \sum_{i = 0}^{n - 1} M_{\mu_{n, i}}(t)$. -/
theorem nonNestingRookPoly_staircase_succ (n : ℕ) :
    nonNestingRookPoly (YoungDiagram.staircase (n + 1)).cells =
      (1 + Polynomial.X) * nonNestingRookPoly (YoungDiagram.staircase n).cells +
        Polynomial.X * ∑ i ∈ Finset.range n,
          nonNestingRookPoly (YoungDiagram.truncatedStaircase n i).cells := by
  rw [nonNestingRookPoly_cells_eq_colDelete_add_sum_prefixTruncate,
    YoungDiagram.colDelete_staircase_succ, YoungDiagram.colLen_staircase, Nat.sub_zero,
    Finset.sum_range_succ]
  simp only [← YoungDiagram.truncatedStaircase_def, YoungDiagram.truncatedStaircase_self]
  ring

end Combinatorics

end PaperLib
