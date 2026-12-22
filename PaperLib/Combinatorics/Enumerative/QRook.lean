module

public import Mathlib.Algebra.Polynomial.Degree.TrailingDegree
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic.FinCases

/-!
# Top-Right-Aligned Ferrers Boards and Garsia–Remmel $q$-Rook Polynomials

This module develops foundational combinatorics for top-right-aligned Ferrers boards on
`Fin n × Fin m` (rows `0` to `n - 1` top-to-bottom, columns `0` to `m - 1` left-to-right),
non-attacking rook placements, Garsia–Remmel crossing-out and inversion counts, and the
$q$-rook polynomial $R_r(B; q) \in \mathbb{Z}[X]$:

1. **Ferrers boards (`Combinatorics.FerrersBoard`)**: top- and right-aligned subsets of
   `Fin n × Fin m` with `SetLike`, `DecidablePred`, `Fintype`, `⊥`, `FerrersBoard.full`,
   column heights (`FerrersBoard.colHeight`) and `FerrersBoard.ofColHeights`, anti-diagonal
   transposition (`FerrersBoard.transpose`), and rightmost-column deletion
   (`FerrersBoard.dropLastCol`).
2. **Non-attacking rooks and $q$-rook inversion (`Combinatorics.IsNonAttacking`,
   `Combinatorics.nonAttackingRooks`, `Combinatorics.rookInv`)**: non-attacking $r$-rook
   subsets, Garsia–Remmel crossing-out (upward in the same column, rightward in the same row),
   and cardinality bounds.
3. **Garsia–Remmel $q$-rook polynomial (`Combinatorics.qRookPoly`)**: base evaluations,
   nonnegativity of coefficients, nonvanishing characterization, trailing-degree minimum-inversion
   formula, the rightmost-column deletion recurrence (`Combinatorics.qRookPoly_succ_col`), and
   a concrete computation on the $5 \times 5$ board $[1, 3, 3, 4, 5]$.

## Main declarations

- `Combinatorics.FerrersBoard`, `Combinatorics.FerrersBoard.mem_cells`,
  `Combinatorics.FerrersBoard.full`, `Combinatorics.FerrersBoard.colHeight`,
  `Combinatorics.FerrersBoard.mem_iff_lt_colHeight`, `Combinatorics.FerrersBoard.colHeight_mono`,
  `Combinatorics.FerrersBoard.colHeight_le`,
  `Combinatorics.FerrersBoard.card_cells_eq_sum_colHeight`,
  `Combinatorics.FerrersBoard.ofColHeights`, `Combinatorics.FerrersBoard.colHeight_ofColHeights`,
  `Combinatorics.FerrersBoard.transpose`, `Combinatorics.FerrersBoard.transpose_transpose`,
  `Combinatorics.FerrersBoard.card_cells_transpose`, `Combinatorics.FerrersBoard.dropLastCol`,
  `Combinatorics.FerrersBoard.colHeight_dropLastCol`,
  `Combinatorics.FerrersBoard.card_cells_dropLastCol_add`,
  `Combinatorics.FerrersBoard.lt_last_colHeight_of_mem_dropLastCol`.
- `Combinatorics.IsNonAttacking`, `Combinatorics.nonAttackingRooks`,
  `Combinatorics.mem_nonAttackingRooks`, `Combinatorics.nonAttackingRooks_zero`,
  `Combinatorics.nonAttackingRooks_eq_empty_of_lt`, `Combinatorics.rookCrossedOut`,
  `Combinatorics.rookUncrossed`, `Combinatorics.rookInv`, `Combinatorics.subset_rookCrossedOut`,
  `Combinatorics.rookInv_add_card_le`.
- `Combinatorics.qRookPoly`, `Combinatorics.qRookPoly_zero`,
  `Combinatorics.eval_one_qRookPoly`, `Combinatorics.coeff_qRookPoly_nonneg`,
  `Combinatorics.qRookPoly_ne_zero_iff`, `Combinatorics.natTrailingDegree_qRookPoly_eq_inf'`,
  `Combinatorics.qRookPoly_succ_col`.

## References

* Anina Gruica, Alberto Ravagnani, *Rook Theory of the Etzion-Silberstein Conjecture*,
  arXiv:2209.05114 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Polynomial

namespace Combinatorics

/-! ### Section 1: Top-right-aligned Ferrers boards -/

/-- A top-right-aligned **Ferrers board** in `Fin n × Fin m`, where row `0` is top and column `0`
is leftmost: membership is closed upward (`i' ≤ i`) and rightward (`j ≤ j'`). -/
@[ext]
structure FerrersBoard (n m : ℕ) where
  /-- The finite set of cells belonging to the board. -/
  cells : Finset (Fin n × Fin m)
  /-- Top-alignment: cells above any cell in the same column also belong to the board. -/
  up_mem : ∀ {i i' : Fin n} {j : Fin m}, i' ≤ i → (i, j) ∈ cells → (i', j) ∈ cells
  /-- Right-alignment: cells to the right of any cell in the same row also belong to the board. -/
  right_mem : ∀ {i : Fin n} {j j' : Fin m}, j ≤ j' → (i, j) ∈ cells → (i, j') ∈ cells

namespace FerrersBoard

section Basics

variable {n m : ℕ}

instance : SetLike (FerrersBoard n m) (Fin n × Fin m) where
  coe B := B.cells
  coe_injective _ _ h := by rwa [FerrersBoard.ext_iff, ← Finset.coe_inj]

@[simp, grind =]
theorem mem_cells {B : FerrersBoard n m} {p : Fin n × Fin m} : p ∈ B.cells ↔ p ∈ B :=
  Iff.rfl

/-- Decidable membership on `FerrersBoard n m`. -/
instance decidableMem (B : FerrersBoard n m) : DecidablePred (· ∈ B) :=
  inferInstanceAs (DecidablePred (· ∈ B.cells))

instance : PartialOrder (FerrersBoard n m) := .ofSetLike (FerrersBoard n m)

noncomputable instance : Fintype (FerrersBoard n m) :=
  Fintype.ofInjective (fun B ↦ B.cells) fun _ _ h ↦ FerrersBoard.ext h

instance : Bot (FerrersBoard n m) where
  bot :=
    { cells := ∅
      up_mem := fun _ h ↦ False.elim (Finset.notMem_empty _ h)
      right_mem := fun _ h ↦ False.elim (Finset.notMem_empty _ h) }

instance : OrderBot (FerrersBoard n m) where
  bot_le _ _ h := False.elim (Finset.notMem_empty _ h)

instance : Inhabited (FerrersBoard n m) := ⟨⊥⟩

@[simp]
theorem cells_bot : (⊥ : FerrersBoard n m).cells = ∅ := rfl

@[simp]
theorem notMem_bot (p : Fin n × Fin m) : p ∉ (⊥ : FerrersBoard n m) := Finset.notMem_empty p

/-- The full `n × m` rectangular Ferrers board containing every cell of `Fin n × Fin m`. -/
def full (n m : ℕ) : FerrersBoard n m where
  cells := Finset.univ
  up_mem _ _ := Finset.mem_univ _
  right_mem _ _ := Finset.mem_univ _

@[simp]
theorem cells_full (n m : ℕ) : (full n m).cells = Finset.univ := rfl

@[simp]
theorem mem_full (n m : ℕ) (p : Fin n × Fin m) : p ∈ full n m := Finset.mem_univ p

/-- The full `n × m` Ferrers board contains `n * m` cells. -/
theorem card_cells_full (n m : ℕ) : (full n m).cells.card = n * m := by
  simp [Finset.card_univ]

@[simp]
theorem cells_eq_empty_of_col_zero (B : FerrersBoard n 0) : B.cells = ∅ :=
  Finset.eq_empty_of_isEmpty _

@[simp]
theorem cells_eq_empty_of_row_zero (B : FerrersBoard 0 m) : B.cells = ∅ :=
  Finset.eq_empty_of_isEmpty _

end Basics

section ColHeight

variable {n m : ℕ}

/-- The height of column `j` in a Ferrers board `B`, i.e., the number of cells `(i, j) ∈ B`. -/
def colHeight (B : FerrersBoard n m) (j : Fin m) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ (i, j) ∈ B).card

/-- Definitional unfolding of `Combinatorics.FerrersBoard.colHeight`. -/
theorem colHeight_def (B : FerrersBoard n m) (j : Fin m) :
    B.colHeight j = (Finset.univ.filter fun i : Fin n ↦ (i, j) ∈ B).card := rfl

private theorem card_filter_lt_fin {k : ℕ} (hk : k ≤ n) :
    (Finset.univ.filter fun i : Fin n ↦ i.val < k).card = k := by
  have hbij : (Finset.univ.filter fun i : Fin n ↦ i.val < k) =
      Finset.univ.map (Fin.castLEEmb hk) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Fin.castLEEmb_apply]
    exact ⟨fun hi ↦ ⟨⟨i.val, hi⟩, rfl⟩, fun ⟨a, ha⟩ ↦ ha ▸ a.isLt⟩
  rw [hbij, Finset.card_map, Finset.card_fin]

@[simp, grind =]
theorem mem_iff_lt_colHeight {B : FerrersBoard n m} {i : Fin n} {j : Fin m} :
    (i, j) ∈ B ↔ i.val < B.colHeight j := by
  let S : Finset (Fin n) := Finset.univ.filter fun i' : Fin n ↦ (i', j) ∈ B
  change (i, j) ∈ B ↔ i.val < S.card
  constructor
  · intro hij
    have hsub : (Finset.univ.filter fun i' : Fin n ↦ i'.val < i.val + 1) ⊆ S := by
      intro i' hi'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi'
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ i', mem_cells.mp (B.up_mem (Nat.lt_succ_iff.mp hi') hij)⟩
    have hle := Finset.card_le_card hsub
    rw [card_filter_lt_fin (Nat.succ_le_of_lt i.isLt)] at hle
    exact hle
  · intro hlt
    by_contra hnot
    have hsub : S ⊆ Finset.univ.filter fun i' : Fin n ↦ i'.val < i.val := by
      intro i' hi'
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi' ⊢
      by_contra hge
      exact hnot (B.up_mem (Fin.le_def.mpr (Nat.le_of_not_lt hge)) hi')
    have hle := Finset.card_le_card hsub
    rw [card_filter_lt_fin i.isLt.le] at hle
    omega

/-- Column heights of a top-right-aligned Ferrers board are weakly increasing from left to
right. -/
theorem colHeight_mono (B : FerrersBoard n m) : Monotone B.colHeight := by
  intro j j' hj
  refine Finset.card_le_card fun i hi ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact B.right_mem hj hi

/-- Every column height of `B : FerrersBoard n m` is at most `n`. -/
theorem colHeight_le (B : FerrersBoard n m) (j : Fin m) : B.colHeight j ≤ n := by
  calc B.colHeight j
      ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
    _ = n := Finset.card_fin n

/-- The total number of cells of `B` equals the sum of its column heights. -/
theorem card_cells_eq_sum_colHeight (B : FerrersBoard n m) :
    B.cells.card = ∑ j : Fin m, B.colHeight j := by
  rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to (g := Prod.snd) (t := Finset.univ)
    (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_const, smul_eq_mul, mul_one, colHeight_def]
  refine Finset.card_nbij' (fun p ↦ p.1) (fun i ↦ (i, j)) ?_ ?_ ?_ ?_
  · intro ⟨i, j'⟩ hp
    rcases Finset.mem_filter.mp hp with ⟨hpB, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, mem_cells.mp hpB⟩
  · intro i hi
    rcases Finset.mem_filter.mp hi with ⟨_, hiB⟩
    exact Finset.mem_filter.mpr ⟨mem_cells.mpr hiB, rfl⟩
  · intro ⟨i, j'⟩ hp
    rcases Finset.mem_filter.mp hp with ⟨_, rfl⟩
    rfl
  · intro _ _; rfl

/-- Two Ferrers boards with identical column heights are equal. -/
theorem ext_colHeight {B₁ B₂ : FerrersBoard n m} (h : ∀ j, B₁.colHeight j = B₂.colHeight j) :
    B₁ = B₂ := by
  ext ⟨i, j⟩
  simp [mem_cells, mem_iff_lt_colHeight, h j]

@[simp]
theorem colHeight_bot (j : Fin m) : (⊥ : FerrersBoard n m).colHeight j = 0 := by
  simp only [colHeight_def, notMem_bot, Finset.filter_false, Finset.card_empty]

@[simp]
theorem colHeight_full (j : Fin m) : (full n m).colHeight j = n := by
  simp only [colHeight_def, mem_full, Finset.filter_true, Finset.card_univ, Fintype.card_fin]

/-- Construct a `FerrersBoard n m` from a monotone tuple of column heights `c : Fin m → ℕ`
bounded above by `n`. -/
def ofColHeights (c : Fin m → ℕ) (hc_mono : Monotone c) (hc_le : ∀ j, c j ≤ n) :
    FerrersBoard n m where
  cells := (Finset.univ : Finset (Fin m)).biUnion fun j ↦
    (Finset.univ : Finset (Fin (c j))).map
      ⟨fun i ↦ (Fin.castLE (hc_le j) i, j),
        fun _ _ h ↦ Fin.ext (by simpa using congrArg (fun p : Fin n × Fin m ↦ p.1.val) h)⟩
  up_mem {i i' j} hi hp := by
    simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_map, true_and] at hp ⊢
    obtain ⟨j₀, a, ha⟩ := hp
    obtain ⟨h1, rfl⟩ := Prod.mk.inj ha
    have hlt : i'.val < c j₀ := lt_of_le_of_lt hi (by
      have hv : i.val = a.val := by simpa using congrArg Fin.val h1.symm
      exact hv ▸ a.isLt)
    exact ⟨j₀, ⟨i'.val, hlt⟩, Prod.ext (Fin.ext rfl) rfl⟩
  right_mem {i j j'} hj hp := by
    simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_map, true_and] at hp ⊢
    obtain ⟨j₀, a, ha⟩ := hp
    obtain ⟨h1, rfl⟩ := Prod.mk.inj ha
    have hlt : i.val < c j' := lt_of_lt_of_le (by
      have hv : i.val = a.val := by simpa using congrArg Fin.val h1.symm
      exact hv ▸ a.isLt) (hc_mono hj)
    exact ⟨j', ⟨i.val, hlt⟩, Prod.ext (Fin.ext rfl) rfl⟩

@[simp, grind =]
theorem mem_ofColHeights (c : Fin m → ℕ) (hc_mono : Monotone c) (hc_le : ∀ j, c j ≤ n)
    (p : Fin n × Fin m) :
    p ∈ ofColHeights c hc_mono hc_le ↔ p.1.val < c p.2 := by
  simp only [← mem_cells, ofColHeights, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_map,
    true_and]
  constructor
  · rintro ⟨j, a, ha⟩
    obtain ⟨h1, h2⟩ := Prod.mk.inj ha
    have hv : p.1.val = a.val := by simpa using congrArg Fin.val h1.symm
    rw [← h2, hv]
    exact a.isLt
  · intro hlt
    exact ⟨p.2, ⟨p.1.val, hlt⟩, Prod.ext (Fin.ext rfl) rfl⟩

@[simp]
theorem colHeight_ofColHeights (c : Fin m → ℕ) (hc_mono : Monotone c) (hc_le : ∀ j, c j ≤ n)
    (j : Fin m) :
    (ofColHeights c hc_mono hc_le).colHeight j = c j := by
  rw [colHeight_def]
  simp_rw [mem_ofColHeights]
  exact card_filter_lt_fin (hc_le j)

end ColHeight

section Operations

variable {n m : ℕ}

/-- Anti-diagonal transposition of a Ferrers board `B : FerrersBoard n m` to `FerrersBoard m n`,
sending `(i, j) : Fin n × Fin m` to `(m - 1 - j, n - 1 - i)`. -/
def transpose (B : FerrersBoard n m) : FerrersBoard m n where
  cells := Finset.univ.filter fun q : Fin m × Fin n ↦ (q.2.rev, q.1.rev) ∈ B
  up_mem {_ _ _} hi hq := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
    exact B.right_mem (Fin.rev_le_rev.mpr hi) hq
  right_mem {_ _ _} hj hq := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
    exact B.up_mem (Fin.rev_le_rev.mpr hj) hq

@[simp, grind =]
theorem mem_transpose {B : FerrersBoard n m} {q : Fin m × Fin n} :
    q ∈ B.transpose ↔ (q.2.rev, q.1.rev) ∈ B := by
  simp [← mem_cells, transpose]

/-- Coordinate characterization of `B.transpose` using explicit `n - 1 - i` and `m - 1 - j`
indices. -/
theorem mem_transpose_val {B : FerrersBoard n m} {i : Fin n} {j : Fin m} :
    (⟨m - 1 - j.val, by omega⟩, ⟨n - 1 - i.val, by omega⟩) ∈ B.transpose ↔ (i, j) ∈ B := by
  have hj : (⟨m - 1 - j.val, by omega⟩ : Fin m) = j.rev := by
    ext; simp [Fin.val_rev]; omega
  have hi : (⟨n - 1 - i.val, by omega⟩ : Fin n) = i.rev := by
    ext; simp [Fin.val_rev]; omega
  rw [hj, hi, mem_transpose, Fin.rev_rev, Fin.rev_rev]

@[simp]
theorem transpose_transpose (B : FerrersBoard n m) : B.transpose.transpose = B := by
  ext ⟨i, j⟩
  simp only [mem_cells, mem_transpose, Fin.rev_rev]

/-- Transposing a Ferrers board preserves its number of cells. -/
@[simp]
theorem card_cells_transpose (B : FerrersBoard n m) : B.transpose.cells.card = B.cells.card := by
  refine Finset.card_nbij' (fun q ↦ (q.2.rev, q.1.rev)) (fun p ↦ (p.2.rev, p.1.rev))
    ?_ ?_ ?_ ?_
  · intro q hq
    exact mem_cells.mpr (mem_transpose.mp (mem_cells.mp hq))
  · intro p hp
    rw [Finset.mem_coe, mem_cells, mem_transpose, Fin.rev_rev, Fin.rev_rev]
    exact mem_cells.mp (Finset.mem_coe.mp hp)
  · intro ⟨a, b⟩ _; simp
  · intro ⟨a, b⟩ _; simp

/-- Delete the rightmost column `Fin.last m` from `B : FerrersBoard n (m + 1)`. -/
def dropLastCol (B : FerrersBoard n (m + 1)) : FerrersBoard n m where
  cells := Finset.univ.filter fun p : Fin n × Fin m ↦ (p.1, p.2.castSucc) ∈ B
  up_mem {_ _ _} hi hp := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact B.up_mem hi hp
  right_mem {_ _ _} hj hp := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact B.right_mem (Fin.castSucc_le_castSucc_iff.mpr hj) hp

@[simp, grind =]
theorem mem_dropLastCol {B : FerrersBoard n (m + 1)} {p : Fin n × Fin m} :
    p ∈ B.dropLastCol ↔ (p.1, p.2.castSucc) ∈ B := by
  simp [← mem_cells, dropLastCol]

@[simp]
theorem colHeight_dropLastCol (B : FerrersBoard n (m + 1)) (j : Fin m) :
    B.dropLastCol.colHeight j = B.colHeight j.castSucc := by
  simp only [colHeight_def, mem_dropLastCol]

/-- Removing the rightmost column reduces the cell count by `B.colHeight (Fin.last m)`. -/
theorem card_cells_dropLastCol_add (B : FerrersBoard n (m + 1)) :
    B.dropLastCol.cells.card + B.colHeight (Fin.last m) = B.cells.card := by
  rw [B.dropLastCol.card_cells_eq_sum_colHeight, B.card_cells_eq_sum_colHeight,
    Fin.sum_univ_castSucc]
  simp only [colHeight_dropLastCol]

/-- Every cell in `B.dropLastCol` has row index strictly smaller than the last column height
`B.colHeight (Fin.last m)`. -/
theorem lt_last_colHeight_of_mem_dropLastCol {B : FerrersBoard n (m + 1)} {i : Fin n} {j : Fin m}
    (h : (i, j) ∈ B.dropLastCol) :
    i.val < B.colHeight (Fin.last m) := by
  have hi : i.val < B.colHeight j.castSucc := mem_iff_lt_colHeight.mp (mem_dropLastCol.mp h)
  exact lt_of_lt_of_le hi (B.colHeight_mono (Fin.le_last j.castSucc))

end Operations

end FerrersBoard

/-! ### Section 2: Non-attacking rooks and Garsia–Remmel crossing-out -/

section NonAttackingRooks

variable {n m : ℕ}

/-- A finite set of cells `C : Finset (Fin n × Fin m)` is **non-attacking** if no two distinct
cells in `C` lie in the same row or the same column. -/
def IsNonAttacking (C : Finset (Fin n × Fin m)) : Prop :=
  ∀ p ∈ C, ∀ q ∈ C, p ≠ q → p.1 ≠ q.1 ∧ p.2 ≠ q.2

/-- Definitional unfolding of `Combinatorics.IsNonAttacking`. -/
theorem isNonAttacking_def (C : Finset (Fin n × Fin m)) :
    IsNonAttacking C ↔ ∀ p ∈ C, ∀ q ∈ C, p ≠ q → p.1 ≠ q.1 ∧ p.2 ≠ q.2 := Iff.rfl

@[simp, grind =]
theorem isNonAttacking_iff {C : Finset (Fin n × Fin m)} :
    IsNonAttacking C ↔ ∀ p ∈ C, ∀ q ∈ C, p ≠ q → p.1 ≠ q.1 ∧ p.2 ≠ q.2 := Iff.rfl

/-- Decidability of `Combinatorics.IsNonAttacking`. -/
instance instDecidableIsNonAttacking (C : Finset (Fin n × Fin m)) :
    Decidable (IsNonAttacking C) :=
  inferInstanceAs (Decidable (∀ p ∈ C, ∀ q ∈ C, p ≠ q → p.1 ≠ q.1 ∧ p.2 ≠ q.2))

/-- The empty placement is non-attacking. -/
theorem isNonAttacking_empty : IsNonAttacking (∅ : Finset (Fin n × Fin m)) := by simp

/-- Every singleton placement is non-attacking. -/
theorem isNonAttacking_singleton (p : Fin n × Fin m) : IsNonAttacking ({p} : Finset _) := by
  simp

/-- Any subset of a non-attacking rook placement is non-attacking. -/
theorem IsNonAttacking.subset {C₁ C₂ : Finset (Fin n × Fin m)} (h : IsNonAttacking C₂)
    (hsub : C₁ ⊆ C₂) :
    IsNonAttacking C₁ :=
  fun p hp q hq hpq ↦ h p (hsub hp) q (hsub hq) hpq

/-- A non-attacking placement has pairwise distinct row indices. -/
theorem IsNonAttacking.card_image_fst {C : Finset (Fin n × Fin m)} (h : IsNonAttacking C) :
    (C.image Prod.fst).card = C.card :=
  Finset.card_image_of_injOn fun p hp q hq hpq ↦
    by_contra fun hne ↦ (h p hp q hq hne).1 hpq

/-- A non-attacking placement has pairwise distinct column indices. -/
theorem IsNonAttacking.card_image_snd {C : Finset (Fin n × Fin m)} (h : IsNonAttacking C) :
    (C.image Prod.snd).card = C.card :=
  Finset.card_image_of_injOn fun p hp q hq hpq ↦
    by_contra fun hne ↦ (h p hp q hq hne).2 hpq

/-- A non-attacking placement on `Fin n × Fin m` has at most `n` rooks. -/
theorem IsNonAttacking.card_le_left {C : Finset (Fin n × Fin m)} (h : IsNonAttacking C) :
    C.card ≤ n := by
  rw [← h.card_image_fst]
  exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)

/-- A non-attacking placement on `Fin n × Fin m` has at most `m` rooks. -/
theorem IsNonAttacking.card_le_right {C : Finset (Fin n × Fin m)} (h : IsNonAttacking C) :
    C.card ≤ m := by
  rw [← h.card_image_snd]
  exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin m)

/-- The finite set of all non-attacking placements of `r` rooks on the Ferrers board `B`. -/
def nonAttackingRooks (B : FerrersBoard n m) (r : ℕ) : Finset (Finset (Fin n × Fin m)) :=
  (B.cells.powersetCard r).filter IsNonAttacking

/-- Definitional unfolding of `Combinatorics.nonAttackingRooks`. -/
theorem nonAttackingRooks_def (B : FerrersBoard n m) (r : ℕ) :
    nonAttackingRooks B r = (B.cells.powersetCard r).filter IsNonAttacking := rfl

@[simp, grind =]
theorem mem_nonAttackingRooks {B : FerrersBoard n m} {r : ℕ}
    {C : Finset (Fin n × Fin m)} :
    C ∈ nonAttackingRooks B r ↔ C ⊆ B.cells ∧ C.card = r ∧ IsNonAttacking C := by
  simp only [nonAttackingRooks_def, Finset.mem_filter, Finset.mem_powersetCard, and_assoc]

@[simp]
theorem nonAttackingRooks_zero (B : FerrersBoard n m) : nonAttackingRooks B 0 = {∅} := by
  ext C
  simp only [mem_nonAttackingRooks, Finset.card_eq_zero, Finset.mem_singleton]
  refine ⟨fun ⟨_, h, _⟩ ↦ h, ?_⟩
  rintro rfl
  exact ⟨Finset.empty_subset _, rfl, isNonAttacking_empty⟩

/-- There are no non-attacking `r`-rook placements on `B` when `B.cells.card < r`, `n < r`, or
`m < r`. -/
theorem nonAttackingRooks_eq_empty_of_lt {B : FerrersBoard n m} {r : ℕ}
    (h : B.cells.card < r ∨ n < r ∨ m < r) :
    nonAttackingRooks B r = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro C hC
  obtain ⟨hsub, hcard, hna⟩ := mem_nonAttackingRooks.mp hC
  rcases h with h1 | h2 | h3
  · have := Finset.card_le_card hsub; omega
  · have := hna.card_le_left; omega
  · have := hna.card_le_right; omega

/-- There are no non-attacking `r`-rook placements on `B : FerrersBoard n (m + 1)` when
`B.colHeight (Fin.last m) < r`. -/
theorem nonAttackingRooks_eq_empty_of_last_colHeight_lt {B : FerrersBoard n (m + 1)} {r : ℕ}
    (h : B.colHeight (Fin.last m) < r) :
    nonAttackingRooks B r = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro C hC
  obtain ⟨hsub, hcard, hna⟩ := mem_nonAttackingRooks.mp hC
  have himg : C.image Prod.fst ⊆
      Finset.univ.filter fun i : Fin n ↦ i.val < B.colHeight (Fin.last m) := by
    intro i hi
    obtain ⟨⟨i', j'⟩, hpC, rfl⟩ := Finset.mem_image.mp hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hpB : (i', j') ∈ B := FerrersBoard.mem_cells.mp (hsub hpC)
    exact lt_of_lt_of_le (FerrersBoard.mem_iff_lt_colHeight.mp hpB)
      (B.colHeight_mono (Fin.le_last j'))
  have hle : r ≤ B.colHeight (Fin.last m) := by
    calc r = (C.image Prod.fst).card := by rw [hna.card_image_fst, hcard]
      _ ≤ (Finset.univ.filter fun i : Fin n ↦ i.val < B.colHeight (Fin.last m)).card :=
        Finset.card_le_card himg
      _ ≤ B.colHeight (Fin.last m) := by
        by_cases hcn : B.colHeight (Fin.last m) ≤ n
        · rw [FerrersBoard.card_filter_lt_fin hcn]
        · exact (Finset.card_filter_le _ _).trans
            ((Finset.card_fin n).le.trans (le_of_not_ge hcn))
  omega

/-- The cells of `B` **crossed out** by a rook placement `C`: every cell of `B` lying at or
above a rook in the same column, or at or to the right of a rook in the same row. -/
def rookCrossedOut (B : FerrersBoard n m) (C : Finset (Fin n × Fin m)) :
    Finset (Fin n × Fin m) :=
  B.cells.filter fun p ↦ ∃ q ∈ C, (p.1 ≤ q.1 ∧ p.2 = q.2) ∨ (p.1 = q.1 ∧ q.2 ≤ p.2)

/-- Definitional unfolding of `Combinatorics.rookCrossedOut`. -/
theorem rookCrossedOut_def (B : FerrersBoard n m) (C : Finset (Fin n × Fin m)) :
    rookCrossedOut B C =
      B.cells.filter fun p ↦ ∃ q ∈ C, (p.1 ≤ q.1 ∧ p.2 = q.2) ∨ (p.1 = q.1 ∧ q.2 ≤ p.2) := rfl

@[simp, grind =]
theorem mem_rookCrossedOut {B : FerrersBoard n m} {C : Finset (Fin n × Fin m)}
    {p : Fin n × Fin m} :
    p ∈ rookCrossedOut B C ↔
      p ∈ B ∧ ∃ q ∈ C, (p.1 ≤ q.1 ∧ p.2 = q.2) ∨ (p.1 = q.1 ∧ q.2 ≤ p.2) := by
  simp [rookCrossedOut_def]

/-- The cells of `B` remaining uncrossed after removing `rookCrossedOut B C`. -/
def rookUncrossed (B : FerrersBoard n m) (C : Finset (Fin n × Fin m)) :
    Finset (Fin n × Fin m) :=
  B.cells \ rookCrossedOut B C

/-- Definitional unfolding of `Combinatorics.rookUncrossed`. -/
theorem rookUncrossed_def (B : FerrersBoard n m) (C : Finset (Fin n × Fin m)) :
    rookUncrossed B C = B.cells \ rookCrossedOut B C := rfl

@[simp, grind =]
theorem mem_rookUncrossed {B : FerrersBoard n m} {C : Finset (Fin n × Fin m)}
    {p : Fin n × Fin m} :
    p ∈ rookUncrossed B C ↔
      p ∈ B ∧ ∀ q ∈ C, ¬ (p.1 ≤ q.1 ∧ p.2 = q.2) ∧ ¬ (p.1 = q.1 ∧ q.2 ≤ p.2) := by
  simp only [rookUncrossed_def, Finset.mem_sdiff, FerrersBoard.mem_cells, mem_rookCrossedOut,
    not_and, not_exists, not_or]
  exact ⟨fun ⟨hp, h⟩ ↦ ⟨hp, fun q hq ↦ h hp q hq⟩,
    fun ⟨hp, h⟩ ↦ ⟨hp, fun _ q hq ↦ h q hq⟩⟩

/-- The Garsia–Remmel **inversion count** `rookInv B C`: the number of uncrossed cells of `B`
relative to `C`. -/
def rookInv (B : FerrersBoard n m) (C : Finset (Fin n × Fin m)) : ℕ :=
  (rookUncrossed B C).card

/-- Definitional unfolding of `Combinatorics.rookInv`. -/
theorem rookInv_def (B : FerrersBoard n m) (C : Finset (Fin n × Fin m)) :
    rookInv B C = (rookUncrossed B C).card := rfl

@[simp]
theorem rookCrossedOut_empty (B : FerrersBoard n m) : rookCrossedOut B ∅ = ∅ := by ext; simp

@[simp]
theorem rookUncrossed_empty (B : FerrersBoard n m) : rookUncrossed B ∅ = B.cells := by
  simp [rookUncrossed_def]

@[simp]
theorem rookInv_empty (B : FerrersBoard n m) : rookInv B ∅ = B.cells.card := by
  simp [rookInv_def]

theorem rookCrossedOut_subset (B : FerrersBoard n m) (C : Finset (Fin n × Fin m)) :
    rookCrossedOut B C ⊆ B.cells := Finset.filter_subset _ _

/-- Every rook placed in `B` crosses out at least itself. -/
theorem subset_rookCrossedOut {B : FerrersBoard n m} {C : Finset (Fin n × Fin m)}
    (h : C ⊆ B.cells) :
    C ⊆ rookCrossedOut B C := by
  intro p hp
  exact mem_rookCrossedOut.mpr ⟨FerrersBoard.mem_cells.mp (h hp), p, hp, Or.inl ⟨le_rfl, rfl⟩⟩

/-- For any placement `C ⊆ B.cells`, the uncrossed count plus `C.card` cannot exceed `B.cells.card`.
-/
theorem rookInv_add_card_le {B : FerrersBoard n m} {C : Finset (Fin n × Fin m)}
    (h : C ⊆ B.cells) :
    rookInv B C + C.card ≤ B.cells.card := by
  rw [rookInv_def, rookUncrossed_def, Finset.card_sdiff_of_subset (rookCrossedOut_subset B C)]
  have hle₁ : (rookCrossedOut B C).card ≤ B.cells.card :=
    Finset.card_le_card (rookCrossedOut_subset B C)
  have hle₂ : C.card ≤ (rookCrossedOut B C).card :=
    Finset.card_le_card (subset_rookCrossedOut h)
  omega

/-- Every `C ∈ nonAttackingRooks B r` satisfies `rookInv B C ≤ B.cells.card - r`. -/
theorem rookInv_le_card_sub {B : FerrersBoard n m} {r : ℕ} {C : Finset (Fin n × Fin m)}
    (h : C ∈ nonAttackingRooks B r) :
    rookInv B C ≤ B.cells.card - r := by
  obtain ⟨hsub, hcard, _⟩ := mem_nonAttackingRooks.mp h
  have hle := rookInv_add_card_le hsub
  omega

end NonAttackingRooks

/-! ### Section 3: Garsia–Remmel $q$-rook polynomial and column recurrence -/

section QRookPoly

variable {n m : ℕ}

/-- The Garsia–Remmel **$q$-rook polynomial**
`qRookPoly B r = ∑ C ∈ nonAttackingRooks B r, X ^ rookInv B C`. -/
noncomputable def qRookPoly (B : FerrersBoard n m) (r : ℕ) : ℤ[X] :=
  ∑ C ∈ nonAttackingRooks B r, Polynomial.X ^ rookInv B C

/-- Definitional unfolding of `Combinatorics.qRookPoly`. -/
theorem qRookPoly_def (B : FerrersBoard n m) (r : ℕ) :
    qRookPoly B r = ∑ C ∈ nonAttackingRooks B r, Polynomial.X ^ rookInv B C := rfl

@[simp]
theorem qRookPoly_zero (B : FerrersBoard n m) :
    qRookPoly B 0 = Polynomial.X ^ B.cells.card := by
  simp [qRookPoly_def]

/-- When `nonAttackingRooks B r` is empty, `qRookPoly B r = 0`. -/
theorem qRookPoly_eq_zero_of_eq_empty {B : FerrersBoard n m} {r : ℕ}
    (h : nonAttackingRooks B r = ∅) :
    qRookPoly B r = 0 := by
  simp [qRookPoly_def, h]

@[simp]
theorem qRookPoly_col_zero_succ (B : FerrersBoard n 0) (r : ℕ) :
    qRookPoly B (r + 1) = 0 :=
  qRookPoly_eq_zero_of_eq_empty (nonAttackingRooks_eq_empty_of_lt (Or.inr (Or.inr (by omega))))

/-- Evaluating `qRookPoly B r` at `1` recovers the classical `r`-th rook number of `B`. -/
theorem eval_one_qRookPoly (B : FerrersBoard n m) (r : ℕ) :
    (qRookPoly B r).eval 1 = (nonAttackingRooks B r).card := by
  rw [qRookPoly_def, ← Polynomial.coe_evalRingHom, map_sum]
  simp

/-- Explicit coefficient formula for `qRookPoly B r`: the coefficient of `X^k` counts the
placements in `nonAttackingRooks B r` with inversion number `k`. -/
theorem coeff_qRookPoly (B : FerrersBoard n m) (r k : ℕ) :
    (qRookPoly B r).coeff k =
      ((nonAttackingRooks B r).filter fun C ↦ rookInv B C = k).card := by
  rw [qRookPoly_def, Polynomial.finsetSum_coeff]
  have hsum : ∑ C ∈ nonAttackingRooks B r, (Polynomial.X ^ rookInv B C : ℤ[X]).coeff k =
      ∑ C ∈ nonAttackingRooks B r, if rookInv B C = k then (1 : ℤ) else 0 := by
    refine Finset.sum_congr rfl fun C _ ↦ ?_
    rw [Polynomial.coeff_X_pow]
    by_cases hk : rookInv B C = k
    · simp [hk]
    · simp [hk, Ne.symm hk]
  rw [hsum, Finset.sum_boole]

/-- Every coefficient of `qRookPoly B r` is nonnegative. -/
theorem coeff_qRookPoly_nonneg (B : FerrersBoard n m) (r k : ℕ) :
    0 ≤ (qRookPoly B r).coeff k := by
  rw [coeff_qRookPoly]
  exact Nat.cast_nonneg _

/-- `qRookPoly B r` is nonzero if and only if `B` admits a non-attacking `r`-rook placement. -/
theorem qRookPoly_ne_zero_iff (B : FerrersBoard n m) (r : ℕ) :
    qRookPoly B r ≠ 0 ↔ (nonAttackingRooks B r).Nonempty := by
  constructor
  · intro hne
    rw [← Finset.ne_empty_iff_nonempty]
    intro heq
    exact hne (qRookPoly_eq_zero_of_eq_empty heq)
  · intro hne heq
    have heval := congrArg (Polynomial.eval 1) heq
    rw [eval_one_qRookPoly, Polynomial.eval_zero] at heval
    have hpos : (0 : ℤ) < (nonAttackingRooks B r).card :=
      Nat.cast_pos.mpr hne.card_pos
    omega

/-- Upper bound on the degree of `qRookPoly B r`: `(qRookPoly B r).natDegree ≤ B.cells.card - r`.
-/
theorem natDegree_qRookPoly_le (B : FerrersBoard n m) (r : ℕ) :
    (qRookPoly B r).natDegree ≤ B.cells.card - r := by
  rw [qRookPoly_def]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun C hC ↦ ?_
  rw [Polynomial.natDegree_X_pow]
  exact rookInv_le_card_sub hC

/-- When `nonAttackingRooks B r` is nonempty, the trailing degree of `qRookPoly B r` equals the
minimum inversion count `rookInv B C` over all `C ∈ nonAttackingRooks B r`. -/
theorem natTrailingDegree_qRookPoly_eq_inf' {B : FerrersBoard n m} {r : ℕ}
    (h : (nonAttackingRooks B r).Nonempty) :
    (qRookPoly B r).natTrailingDegree = (nonAttackingRooks B r).inf' h (rookInv B) := by
  set m₀ := (nonAttackingRooks B r).inf' h (rookInv B)
  have hne : qRookPoly B r ≠ 0 := (qRookPoly_ne_zero_iff B r).mpr h
  apply le_antisymm
  · obtain ⟨C₀, hC₀, hinv⟩ := Finset.exists_mem_eq_inf' h (rookInv B)
    refine Polynomial.natTrailingDegree_le_of_ne_zero ?_
    rw [coeff_qRookPoly]
    have hmem : C₀ ∈ (nonAttackingRooks B r).filter (fun C ↦ rookInv B C = m₀) :=
      Finset.mem_filter.mpr ⟨hC₀, hinv.symm⟩
    exact Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨C₀, hmem⟩).ne'
  · by_contra hlt
    have hlt' : (qRookPoly B r).natTrailingDegree < m₀ := Nat.lt_of_not_ge hlt
    have hcoeff_ne : (qRookPoly B r).coeff (qRookPoly B r).natTrailingDegree ≠ 0 :=
      Polynomial.coeff_natTrailingDegree_ne_zero.mpr hne
    rw [coeff_qRookPoly, Nat.cast_ne_zero, Finset.card_ne_zero] at hcoeff_ne
    obtain ⟨C, hC⟩ := hcoeff_ne
    rw [Finset.mem_filter] at hC
    have hle : m₀ ≤ rookInv B C := Finset.inf'_le (rookInv B) hC.1
    omega

/-- When `qRookPoly B r ≠ 0`, its trailing coefficient is strictly positive. -/
theorem coeff_natTrailingDegree_qRookPoly_pos {B : FerrersBoard n m} {r : ℕ}
    (h : qRookPoly B r ≠ 0) :
    0 < (qRookPoly B r).coeff (qRookPoly B r).natTrailingDegree :=
  lt_of_le_of_ne (coeff_qRookPoly_nonneg B r _)
    (Polynomial.coeff_natTrailingDegree_ne_zero.mpr h).symm

/-! #### Rightmost-column deletion recurrence -/

private def liftCell {n m : ℕ} (p : Fin n × Fin m) : Fin n × Fin (m + 1) :=
  (p.1, p.2.castSucc)

private theorem liftCell_injective (n m : ℕ) : Function.Injective (@liftCell n m) := by
  intro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h
  simp only [liftCell, Prod.mk.injEq, Fin.castSucc_inj] at h
  exact Prod.ext h.1 h.2

private def liftPlacement {n m : ℕ} (C : Finset (Fin n × Fin m)) : Finset (Fin n × Fin (m + 1)) :=
  C.image liftCell

private theorem mem_liftPlacement {n m : ℕ} {C : Finset (Fin n × Fin m)}
    {p : Fin n × Fin (m + 1)} :
    p ∈ liftPlacement C ↔ ∃ j : Fin m, (p.1, j) ∈ C ∧ p.2 = j.castSucc := by
  simp only [liftPlacement, Finset.mem_image, liftCell]
  constructor
  · rintro ⟨⟨i, j⟩, hij, h⟩
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    exact ⟨j, h1 ▸ hij, h2.symm⟩
  · rintro ⟨j, hij, h2⟩
    exact ⟨(p.1, j), hij, Prod.ext rfl h2.symm⟩

private theorem isNonAttacking_liftPlacement {n m : ℕ} {C : Finset (Fin n × Fin m)} :
    IsNonAttacking (liftPlacement C) ↔ IsNonAttacking C := by
  simp only [isNonAttacking_iff, mem_liftPlacement]
  constructor
  · intro h p hp q hq hpq
    have hpq' : liftCell p ≠ liftCell q := fun heq ↦ hpq (liftCell_injective n m heq)
    have := h (liftCell p) ⟨p.2, hp, rfl⟩ (liftCell q) ⟨q.2, hq, rfl⟩ hpq'
    simpa [liftCell, Fin.castSucc_inj] using this
  · rintro h ⟨i₁, _⟩ ⟨j₁, h₁, rfl⟩ ⟨i₂, _⟩ ⟨j₂, h₂, rfl⟩ hpq
    have hne : (i₁, j₁) ≠ (i₂, j₂) := fun heq ↦ hpq (by simp [Prod.mk.inj heq])
    simpa [Fin.castSucc_inj] using h (i₁, j₁) h₁ (i₂, j₂) h₂ hne

private theorem mem_rookUncrossed_liftCell {B : FerrersBoard n (m + 1)}
    {C' : Finset (Fin n × Fin m)} {i : Fin n} {j : Fin m} :
    (i, j.castSucc) ∈ rookUncrossed B (liftPlacement C') ↔
      (i, j) ∈ rookUncrossed B.dropLastCol C' := by
  simp only [mem_rookUncrossed, FerrersBoard.mem_dropLastCol, mem_liftPlacement]
  constructor
  · intro ⟨hB, hnc⟩
    refine ⟨hB, fun ⟨i', j'⟩ h' ↦ ?_⟩
    have h := hnc (i', j'.castSucc) ⟨j', h', rfl⟩
    dsimp only at h
    exact ⟨fun ⟨ha, hb⟩ ↦ h.1 ⟨ha, congrArg Fin.castSucc hb⟩,
      fun ⟨ha, hb⟩ ↦ h.2 ⟨ha, Fin.castSucc_le_castSucc_iff.mpr hb⟩⟩
  · intro ⟨hB, hnc⟩
    refine ⟨hB, ?_⟩
    rintro ⟨i', _⟩ ⟨j', h', rfl⟩
    have h := hnc (i', j') h'
    dsimp only at h ⊢
    exact ⟨fun ⟨ha, hb⟩ ↦ h.1 ⟨ha, Fin.castSucc_inj.mp hb⟩,
      fun ⟨ha, hb⟩ ↦ h.2 ⟨ha, Fin.castSucc_le_castSucc_iff.mp hb⟩⟩

private theorem mem_rookUncrossed_last_lift {B : FerrersBoard n (m + 1)}
    {C' : Finset (Fin n × Fin m)} {i : Fin n} :
    (i, Fin.last m) ∈ rookUncrossed B (liftPlacement C') ↔
      i.val < B.colHeight (Fin.last m) ∧ i ∉ C'.image Prod.fst := by
  simp only [mem_rookUncrossed, FerrersBoard.mem_iff_lt_colHeight, mem_liftPlacement,
    Finset.mem_image, not_exists, not_and]
  constructor
  · intro ⟨hi, hnc⟩
    refine ⟨hi, fun ⟨i', j'⟩ h' heq ↦ ?_⟩
    exact (hnc (i', j'.castSucc) ⟨j', h', rfl⟩).2 heq.symm (Fin.le_last j'.castSucc)
  · intro ⟨hi, hnot⟩
    refine ⟨hi, ?_⟩
    rintro ⟨i', _⟩ ⟨j', h', rfl⟩
    exact ⟨fun _ h ↦ Fin.castSucc_ne_last j' h.symm, fun h _ ↦ hnot (i', j') h' h.symm⟩

private theorem card_filter_ne_last_eq {B : FerrersBoard n (m + 1)}
    {C : Finset (Fin n × Fin (m + 1))} {C' : Finset (Fin n × Fin m)}
    (hiff : ∀ i j, (i, j.castSucc) ∈ rookUncrossed B C ↔ (i, j) ∈ rookUncrossed B.dropLastCol C') :
    ((rookUncrossed B C).filter fun p ↦ p.2 ≠ Fin.last m).card =
      (rookUncrossed B.dropLastCol C').card := by
  symm
  refine Finset.card_bij (fun p _ ↦ liftCell p) ?_ ?_ ?_
  · intro ⟨i, j⟩ hp
    exact Finset.mem_filter.mpr ⟨(hiff i j).mpr hp, Fin.castSucc_ne_last j⟩
  · intro p₁ _ p₂ _ h
    exact liftCell_injective n m h
  · intro ⟨i, j⟩ hp
    rcases Finset.mem_filter.mp hp with ⟨hpU, hjne⟩
    obtain ⟨j', rfl⟩ := Fin.exists_castSucc_eq.mpr hjne
    exact ⟨(i, j'), (hiff i j').mp hpU, rfl⟩

private theorem rookInv_liftPlacement {B : FerrersBoard n (m + 1)} {r : ℕ}
    {C' : Finset (Fin n × Fin m)} (hC' : C' ∈ nonAttackingRooks B.dropLastCol r) :
    rookInv B (liftPlacement C') = rookInv B.dropLastCol C' + (B.colHeight (Fin.last m) - r) := by
  obtain ⟨hsub, hcard, hna⟩ := mem_nonAttackingRooks.mp hC'
  have hpart :
      (rookUncrossed B (liftPlacement C')).card =
        ((rookUncrossed B (liftPlacement C')).filter fun p ↦ p.2 ≠ Fin.last m).card +
          ((rookUncrossed B (liftPlacement C')).filter fun p ↦ p.2 = Fin.last m).card := by
    rw [← Finset.card_filter_add_card_filter_not
      (s := rookUncrossed B (liftPlacement C')) (fun p ↦ p.2 = Fin.last m), add_comm]
  rw [rookInv_def, hpart, rookInv_def]
  congr 1
  · exact card_filter_ne_last_eq fun _ _ ↦ mem_rookUncrossed_liftCell
  · let avail : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦
      i.val < B.colHeight (Fin.last m) ∧ i ∉ C'.image Prod.fst
    have hcard_avail : avail.card = B.colHeight (Fin.last m) - r := by
      let rows : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦
        i.val < B.colHeight (Fin.last m)
      have hsub_rows : C'.image Prod.fst ⊆ rows := by
        intro i hi
        obtain ⟨⟨i', j'⟩, hp, rfl⟩ := Finset.mem_image.mp hi
        simp only [rows, Finset.mem_filter, Finset.mem_univ, true_and]
        exact B.lt_last_colHeight_of_mem_dropLastCol (FerrersBoard.mem_cells.mp (hsub hp))
      have havail_eq : avail = rows \ C'.image Prod.fst := by
        ext i; simp [avail, rows]
      have hrows_card : rows.card = B.colHeight (Fin.last m) :=
        FerrersBoard.card_filter_lt_fin (B.colHeight_le (Fin.last m))
      rw [havail_eq, Finset.card_sdiff_of_subset hsub_rows, hrows_card, hna.card_image_fst, hcard]
    rw [← hcard_avail]
    refine Finset.card_nbij' Prod.fst (fun i ↦ (i, Fin.last m)) ?_ ?_ ?_ ?_
    · intro ⟨i, j⟩ hp
      rcases Finset.mem_filter.mp hp with ⟨hpU, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, mem_rookUncrossed_last_lift.mp hpU⟩
    · intro i hi
      rcases Finset.mem_filter.mp hi with ⟨_, hiA⟩
      exact Finset.mem_filter.mpr ⟨mem_rookUncrossed_last_lift.mpr hiA, rfl⟩
    · intro ⟨i, j⟩ hp
      rcases Finset.mem_filter.mp hp with ⟨_, rfl⟩
      rfl
    · intro _ _; rfl

private theorem rookInv_insert_last_lift {B : FerrersBoard n (m + 1)}
    {C' : Finset (Fin n × Fin m)} {u : Fin n} :
    rookInv B (insert (u, Fin.last m) (liftPlacement C')) =
      rookInv B.dropLastCol C' +
        (Finset.univ.filter fun i : Fin n ↦
          u < i ∧ i.val < B.colHeight (Fin.last m) ∧ i ∉ C'.image Prod.fst).card := by
  let C := insert (u, Fin.last m) (liftPlacement C')
  have hpart :
      (rookUncrossed B C).card =
        ((rookUncrossed B C).filter fun p ↦ p.2 ≠ Fin.last m).card +
          ((rookUncrossed B C).filter fun p ↦ p.2 = Fin.last m).card := by
    rw [← Finset.card_filter_add_card_filter_not
      (s := rookUncrossed B C) (fun p ↦ p.2 = Fin.last m), add_comm]
  rw [rookInv_def, hpart, rookInv_def]
  have hnc_last_lift : ∀ i : Fin n, ∀ j : Fin m,
      ¬ (i ≤ u ∧ j.castSucc = Fin.last m) ∧ ¬ (i = u ∧ Fin.last m ≤ j.castSucc) := fun _ j ↦
    ⟨fun h ↦ Fin.castSucc_ne_last j h.2,
      fun h ↦ absurd h.2 (not_le_of_gt (Fin.castSucc_lt_last j))⟩
  congr 1
  · refine card_filter_ne_last_eq fun i j ↦ ?_
    rw [← mem_rookUncrossed_liftCell (B := B) (C' := C')]
    simp only [C, mem_rookUncrossed, Finset.mem_insert, forall_eq_or_imp]
    exact ⟨fun ⟨hB, _, hnc⟩ ↦ ⟨hB, hnc⟩, fun ⟨hB, hnc⟩ ↦ ⟨hB, hnc_last_lift i j, hnc⟩⟩
  · have hmem_last : ∀ i : Fin n,
        (i, Fin.last m) ∈ rookUncrossed B C ↔
          u < i ∧ i.val < B.colHeight (Fin.last m) ∧ i ∉ C'.image Prod.fst := by
      intro i
      simp only [C, mem_rookUncrossed, Finset.mem_insert, forall_eq_or_imp]
      have hl := mem_rookUncrossed_last_lift (B := B) (C' := C') (i := i)
      simp only [mem_rookUncrossed] at hl
      constructor
      · intro ⟨hB, ⟨h1, _⟩, hlift⟩
        have hlt : u < i := lt_of_not_ge fun hle ↦ h1 ⟨hle, trivial⟩
        have h2 := hl.mp ⟨hB, hlift⟩
        exact ⟨hlt, h2.1, h2.2⟩
      · intro ⟨hlt, hic, hnot⟩
        have h2 := hl.mpr ⟨hic, hnot⟩
        exact ⟨h2.1, ⟨fun h ↦ absurd h.1 (not_le_of_gt hlt), fun h ↦ hlt.ne' h.1⟩, h2.2⟩
    refine Finset.card_nbij' Prod.fst (fun i ↦ (i, Fin.last m)) ?_ ?_ ?_ ?_
    · intro ⟨i, j⟩ hp
      rcases Finset.mem_filter.mp hp with ⟨hpU, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, (hmem_last i).mp hpU⟩
    · intro i hi
      rcases Finset.mem_filter.mp hi with ⟨_, hiA⟩
      exact Finset.mem_filter.mpr ⟨(hmem_last i).mpr hiA, rfl⟩
    · intro ⟨i, j⟩ hp
      rcases Finset.mem_filter.mp hp with ⟨_, rfl⟩
      rfl
    · intro _ _; rfl

private theorem sum_pow_card_filter_gt {α M : Type*} [LinearOrder α] [AddCommMonoid M]
    (A : Finset α) (f : ℕ → M) :
    ∑ u ∈ A, f (A.filter (u < ·)).card = ∑ k ∈ Finset.range A.card, f k := by
  induction hn : A.card generalizing A f with
  | zero =>
    rw [Finset.card_eq_zero.mp hn, Finset.sum_empty, Finset.range_zero, Finset.sum_empty]
  | succ k ih =>
    have hne : A.Nonempty := Finset.card_pos.mp (hn ▸ Nat.succ_pos k)
    set m := A.max' hne
    have hm : m ∈ A := Finset.max'_mem A hne
    have hcard_erase : (A.erase m).card = k := by
      rw [Finset.card_erase_of_mem hm, hn, Nat.add_sub_cancel]
    have hsum_split := Finset.add_sum_erase A (fun u ↦ f (A.filter (u < ·)).card) hm
    rw [← hsum_split]
    have hm_empty : A.filter (m < ·) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro x hx
      rw [Finset.mem_filter] at hx
      exact absurd hx.2 (not_lt_of_ge (Finset.le_max' A x hx.1))
    rw [hm_empty, Finset.card_empty]
    have hrest : ∑ u ∈ A.erase m, f (A.filter (u < ·)).card =
        ∑ u ∈ A.erase m, f (((A.erase m).filter (u < ·)).card + 1) := by
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      have hum : u ≠ m := (Finset.mem_erase.mp hu).1
      have hult : u < m := lt_of_le_of_ne (Finset.le_max' A u (Finset.mem_of_mem_erase hu)) hum
      have hfilt : A.filter (u < ·) = insert m ((A.erase m).filter (u < ·)) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro ⟨hx, hux⟩
          by_cases hxm : x = m
          · exact Or.inl hxm
          · exact Or.inr ⟨⟨hxm, hx⟩, hux⟩
        · rintro (rfl | ⟨⟨_, hx⟩, hux⟩)
          · exact ⟨hm, hult⟩
          · exact ⟨hx, hux⟩
      have hmnot : m ∉ (A.erase m).filter (u < ·) := by simp
      rw [hfilt, Finset.card_insert_of_notMem hmnot]
    rw [hrest, ih (A.erase m) (fun j ↦ f (j + 1)) hcard_erase, Finset.sum_range_succ', add_comm]

private theorem qRookPoly_succ_col_unocc (B : FerrersBoard n (m + 1)) (r : ℕ) :
    ∑ C ∈ (nonAttackingRooks B (r + 1)).filter (fun C ↦ ∀ i : Fin n, (i, Fin.last m) ∉ C),
        (Polynomial.X : ℤ[X]) ^ rookInv B C =
      Polynomial.X ^ (B.colHeight (Fin.last m) - (r + 1)) * qRookPoly B.dropLastCol (r + 1) := by
  set B' := B.dropLastCol
  rw [qRookPoly_def, Finset.mul_sum]
  refine Finset.sum_nbij' (fun C ↦ C.preimage liftCell (liftCell_injective n m).injOn)
    liftPlacement ?_ ?_ ?_ ?_ ?_
  · intro C hC
    rw [Finset.mem_filter, mem_nonAttackingRooks] at hC
    obtain ⟨⟨hsub, hcard, hna⟩, hno⟩ := hC
    have himg : liftPlacement (C.preimage liftCell (liftCell_injective n m).injOn) = C := by
      ext ⟨i, j⟩
      simp only [mem_liftPlacement]
      constructor
      · rintro ⟨j', hj', rfl⟩
        change liftCell (i, j') ∈ C
        exact Finset.mem_preimage.mp hj'
      · intro hij
        have hjne : j ≠ Fin.last m := fun h ↦ hno i (h ▸ hij)
        obtain ⟨j', rfl⟩ := Fin.exists_castSucc_eq.mpr hjne
        exact ⟨j', Finset.mem_preimage.mpr hij, rfl⟩
    rw [mem_nonAttackingRooks]
    refine ⟨?_, ?_, ?_⟩
    · intro ⟨i, j⟩ hp
      have hp' : liftCell (i, j) ∈ C := Finset.mem_preimage.mp hp
      exact FerrersBoard.mem_cells.mpr (FerrersBoard.mem_dropLastCol.mpr
        (FerrersBoard.mem_cells.mp (hsub hp')))
    · rw [← Finset.card_image_of_injective _ (liftCell_injective n m)]
      change (liftPlacement (C.preimage liftCell (liftCell_injective n m).injOn)).card = r + 1
      rw [himg, hcard]
    · rw [← isNonAttacking_liftPlacement, himg]
      exact hna
  · intro C' hC'
    obtain ⟨hsub, hcard, hna⟩ := mem_nonAttackingRooks.mp hC'
    rw [Finset.mem_filter, mem_nonAttackingRooks]
    refine ⟨⟨?_, ?_, isNonAttacking_liftPlacement.mpr hna⟩, ?_⟩
    · intro ⟨i, j'⟩ hp
      obtain ⟨j, hj, h⟩ := mem_liftPlacement.mp hp
      dsimp at h; subst h
      exact FerrersBoard.mem_cells.mpr
        (FerrersBoard.mem_dropLastCol.mp (FerrersBoard.mem_cells.mp (hsub hj)))
    · rw [liftPlacement, Finset.card_image_of_injective _ (liftCell_injective n m), hcard]
    · intro i hi
      obtain ⟨j, _, hj⟩ := mem_liftPlacement.mp hi
      exact Fin.castSucc_ne_last j hj.symm
  · intro C hC
    rw [Finset.mem_filter] at hC
    ext ⟨i, j⟩
    simp only [mem_liftPlacement, Finset.mem_preimage, liftCell]
    exact ⟨fun ⟨j', hj', heq⟩ ↦ heq ▸ hj', fun hij ↦ by
      obtain ⟨j', rfl⟩ := Fin.exists_castSucc_eq.mpr (fun h ↦ hC.2 i (h ▸ hij))
      exact ⟨j', hij, rfl⟩⟩
  · intro C' _
    ext ⟨i, j⟩
    simp [liftPlacement, liftCell, Fin.castSucc_inj]
  · intro C hC
    rw [Finset.mem_filter] at hC
    have himg : liftPlacement (C.preimage liftCell (liftCell_injective n m).injOn) = C := by
      ext ⟨i, j⟩
      simp only [mem_liftPlacement, Finset.mem_preimage, liftCell]
      exact ⟨fun ⟨j', hj', heq⟩ ↦ heq ▸ hj', fun hij ↦ by
        obtain ⟨j', rfl⟩ := Fin.exists_castSucc_eq.mpr (fun h ↦ hC.2 i (h ▸ hij))
        exact ⟨j', hij, rfl⟩⟩
    have hC' : C.preimage liftCell (liftCell_injective n m).injOn ∈
        nonAttackingRooks B' (r + 1) := by
      obtain ⟨hC_na, _⟩ := hC
      rw [mem_nonAttackingRooks] at hC_na
      obtain ⟨hsub, hcard, hna⟩ := hC_na
      rw [mem_nonAttackingRooks]
      refine ⟨fun ⟨i, j⟩ hp ↦ ?_, ?_, ?_⟩
      · have hp' : liftCell (i, j) ∈ C := Finset.mem_preimage.mp hp
        dsimp only [B']
        exact FerrersBoard.mem_cells.mpr (FerrersBoard.mem_dropLastCol.mpr
          (FerrersBoard.mem_cells.mp (hsub hp')))
      · rw [← Finset.card_image_of_injective _ (liftCell_injective n m)]
        change (liftPlacement (C.preimage liftCell (liftCell_injective n m).injOn)).card = r + 1
        rw [himg, hcard]
      · rw [← isNonAttacking_liftPlacement, himg]
        exact hna
    conv_lhs => rw [← himg, rookInv_liftPlacement hC']
    rw [pow_add, mul_comm]

private theorem qRookPoly_occ_sigma_sum (B : FerrersBoard n (m + 1)) (r : ℕ) :
    ∑ x ∈ (nonAttackingRooks B.dropLastCol r).sigma (fun C' ↦
        Finset.univ.filter fun u : Fin n ↦
          u.val < B.colHeight (Fin.last m) ∧ u ∉ C'.image Prod.fst),
        (Polynomial.X : ℤ[X]) ^ rookInv B (insert (x.2, Fin.last m) (liftPlacement x.1)) =
      (∑ k ∈ Finset.range (B.colHeight (Fin.last m) - r), Polynomial.X ^ k) *
        qRookPoly B.dropLastCol r := by
  set c := B.colHeight (Fin.last m)
  set B' := B.dropLastCol
  let avail : Finset (Fin n × Fin m) → Finset (Fin n) := fun C' ↦
    Finset.univ.filter fun u : Fin n ↦ u.val < c ∧ u ∉ C'.image Prod.fst
  rw [Finset.sum_sigma, qRookPoly_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun C' hC' ↦ ?_
  obtain ⟨hsub, hcard, hna⟩ := mem_nonAttackingRooks.mp hC'
  have hcard_avail : (avail C').card = c - r := by
    let rows := Finset.univ.filter fun i : Fin n ↦ i.val < c
    have hsub_rows : C'.image Prod.fst ⊆ rows := by
      intro i hi
      obtain ⟨⟨i', j'⟩, hp, rfl⟩ := Finset.mem_image.mp hi
      simp only [rows, Finset.mem_filter, Finset.mem_univ, true_and]
      exact B.lt_last_colHeight_of_mem_dropLastCol (FerrersBoard.mem_cells.mp (hsub hp))
    have hav_eq : avail C' = rows \ C'.image Prod.fst := by ext i; simp [avail, rows]
    have hrows_card : rows.card = c := FerrersBoard.card_filter_lt_fin (B.colHeight_le _)
    rw [hav_eq, Finset.card_sdiff_of_subset hsub_rows, hrows_card, hna.card_image_fst, hcard]
  have hterm : ∑ u ∈ avail C',
      (Polynomial.X : ℤ[X]) ^ rookInv B (insert (u, Fin.last m) (liftPlacement C')) =
      ∑ u ∈ avail C',
        (Polynomial.X : ℤ[X]) ^ ((avail C').filter (u < ·)).card *
          (Polynomial.X : ℤ[X]) ^ rookInv B' C' := by
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    rw [rookInv_insert_last_lift, pow_add, mul_comm]
    have hfilt : (Finset.univ.filter fun i : Fin n ↦
        u < i ∧ i.val < B.colHeight (Fin.last m) ∧ i ∉ C'.image Prod.fst) =
        (avail C').filter (u < ·) := by
      ext i; simp only [avail, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
    rw [hfilt]
  rw [hterm, ← Finset.sum_mul, sum_pow_card_filter_gt (avail C') (fun k ↦ Polynomial.X ^ k),
    hcard_avail]

private theorem insert_last_lift_preimage {B : FerrersBoard n (m + 1)} {r : ℕ}
    {C : Finset (Fin n × Fin (m + 1))} (hC : C ∈ nonAttackingRooks B (r + 1))
    {u : Fin n} (huC : (u, Fin.last m) ∈ C) :
    C = insert (u, Fin.last m)
      (liftPlacement ((C.filter fun p ↦ p.2 ≠ Fin.last m).preimage liftCell
        (liftCell_injective n m).injOn)) := by
  ext ⟨i, j⟩
  simp only [Finset.mem_insert, Prod.mk.injEq, mem_liftPlacement, Finset.mem_preimage,
    Finset.mem_filter, liftCell]
  constructor
  · intro hij
    by_cases hj : j = Fin.last m
    · refine Or.inl ⟨?_, hj⟩
      by_contra hne
      have hna := (mem_nonAttackingRooks.mp hC).2.2
      exact (hna _ hij _ huC (fun h ↦ hne (Prod.mk.inj h).1)).2 hj
    · obtain ⟨j', rfl⟩ := Fin.exists_castSucc_eq.mpr hj
      exact Or.inr ⟨j', ⟨hij, hj⟩, rfl⟩
  · rintro (⟨rfl, rfl⟩ | ⟨j', ⟨hij', _⟩, rfl⟩)
    · exact huC
    · exact hij'

private theorem qRookPoly_succ_col_occ (B : FerrersBoard n (m + 1)) (r : ℕ) :
    ∑ C ∈ (nonAttackingRooks B (r + 1)).filter (fun C ↦ ¬ ∀ i : Fin n, (i, Fin.last m) ∉ C),
        (Polynomial.X : ℤ[X]) ^ rookInv B C =
      (∑ k ∈ Finset.range (B.colHeight (Fin.last m) - r), Polynomial.X ^ k) *
        qRookPoly B.dropLastCol r := by
  rw [← qRookPoly_occ_sigma_sum]
  set c := B.colHeight (Fin.last m)
  set B' := B.dropLastCol
  let avail : Finset (Fin n × Fin m) → Finset (Fin n) := fun C' ↦
    Finset.univ.filter fun u : Fin n ↦ u.val < c ∧ u ∉ C'.image Prod.fst
  refine Finset.sum_bij'
    (fun C hC ↦ ⟨(C.filter fun p ↦ p.2 ≠ Fin.last m).preimage liftCell
      (liftCell_injective n m).injOn,
      Classical.choose (not_forall.mp (Finset.mem_filter.mp hC).2)⟩)
    (fun x _ ↦ insert (x.2, Fin.last m) (liftPlacement x.1)) ?_ ?_ ?_ ?_ ?_
  · intro C hC
    rw [Finset.mem_filter, mem_nonAttackingRooks] at hC
    obtain ⟨⟨hsub, hcard, hna⟩, hex⟩ := hC
    set u := Classical.choose (not_forall.mp hex)
    have huC : (u, Fin.last m) ∈ C := not_not.mp (Classical.choose_spec (not_forall.mp hex))
    have hu_uniq : ∀ i : Fin n, (i, Fin.last m) ∈ C → i = u := by
      intro i hi
      by_contra hne
      have hne_cell : (i, Fin.last m) ≠ (u, Fin.last m) := fun h ↦ hne (Prod.mk.inj h).1
      exact (hna _ hi _ huC hne_cell).2 rfl
    set C0 := C.filter fun p ↦ p.2 ≠ Fin.last m
    set C' := C0.preimage liftCell (liftCell_injective n m).injOn
    have himg : liftPlacement C' = C0 := by
      ext ⟨i, j⟩
      simp only [C', C0, mem_liftPlacement, Finset.mem_preimage, Finset.mem_filter, liftCell]
      constructor
      · rintro ⟨j', ⟨hij', _⟩, rfl⟩
        exact ⟨hij', Fin.castSucc_ne_last j'⟩
      · rintro ⟨hij, hjne⟩
        obtain ⟨j', rfl⟩ := Fin.exists_castSucc_eq.mpr hjne
        exact ⟨j', ⟨hij, hjne⟩, rfl⟩
    have hC0_eq : C0 = C.erase (u, Fin.last m) := by
      ext ⟨i, j⟩
      simp only [C0, Finset.mem_filter, Finset.mem_erase]
      exact ⟨fun ⟨hij, hj⟩ ↦ ⟨fun h ↦ hj (congrArg Prod.snd h), hij⟩,
        fun ⟨hne, hij⟩ ↦ ⟨hij, fun h ↦ hne (Prod.ext (hu_uniq i (h ▸ hij)) h)⟩⟩
    rw [Finset.mem_sigma, mem_nonAttackingRooks]
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · intro ⟨i, j⟩ hp
      rw [Finset.mem_preimage, Finset.mem_filter, liftCell] at hp
      exact FerrersBoard.mem_cells.mpr (FerrersBoard.mem_dropLastCol.mpr
        (FerrersBoard.mem_cells.mp (hsub hp.1)))
    · rw [← Finset.card_image_of_injective C' (liftCell_injective n m)]
      change (liftPlacement C').card = r
      rw [himg, hC0_eq, Finset.card_erase_of_mem huC, hcard, Nat.add_sub_cancel]
    · rw [← isNonAttacking_liftPlacement, himg]
      exact hna.subset (Finset.filter_subset _ _)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        not_exists, not_and]
      refine ⟨FerrersBoard.mem_iff_lt_colHeight.mp (FerrersBoard.mem_cells.mp (hsub huC)), ?_⟩
      intro ⟨i', j'⟩ hp heq
      rw [Finset.mem_preimage, Finset.mem_filter, liftCell] at hp
      have hne_cell : (i', j'.castSucc) ≠ (u, Fin.last m) :=
        fun h ↦ Fin.castSucc_ne_last j' (Prod.mk.inj h).2
      exact (hna _ hp.1 _ huC hne_cell).1 heq
  · intro ⟨C', u⟩ hx
    rw [Finset.mem_sigma, mem_nonAttackingRooks] at hx
    obtain ⟨⟨hsub, hcard, hna⟩, hu⟩ := hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    have hunot_cell : (u, Fin.last m) ∉ liftPlacement C' := by
      intro hmem
      obtain ⟨j', _, hj'⟩ := mem_liftPlacement.mp hmem
      exact Fin.castSucc_ne_last j' hj'.symm
    rw [Finset.mem_filter, mem_nonAttackingRooks]
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · rw [Finset.insert_subset_iff]
      refine ⟨FerrersBoard.mem_cells.mpr (FerrersBoard.mem_iff_lt_colHeight.mpr hu.1), ?_⟩
      intro ⟨i, j'⟩ hp
      obtain ⟨j, hj, h⟩ := mem_liftPlacement.mp hp
      dsimp at h; subst h
      exact FerrersBoard.mem_cells.mpr
        (FerrersBoard.mem_dropLastCol.mp (FerrersBoard.mem_cells.mp (hsub hj)))
    · rw [Finset.card_insert_of_notMem hunot_cell, liftPlacement,
        Finset.card_image_of_injective _ (liftCell_injective n m), hcard]
    · intro p hp q hq hpq
      rcases Finset.mem_insert.mp hp with rfl | hp' <;>
        rcases Finset.mem_insert.mp hq with rfl | hq'
      · exact (hpq rfl).elim
      · obtain ⟨j', hj', h⟩ := mem_liftPlacement.mp hq'
        exact ⟨fun h1 ↦ hu.2 (Finset.mem_image.mpr ⟨(q.1, j'), hj', h1.symm⟩),
          by rw [h]; exact (Fin.castSucc_ne_last j').symm⟩
      · obtain ⟨j', hj', h⟩ := mem_liftPlacement.mp hp'
        exact ⟨fun h1 ↦ hu.2 (Finset.mem_image.mpr ⟨(p.1, j'), hj', h1⟩),
          by rw [h]; exact Fin.castSucc_ne_last j'⟩
      · exact (isNonAttacking_liftPlacement.mpr hna) p hp' q hq' hpq
    · push Not
      exact ⟨u, Finset.mem_insert_self _ _⟩
  · intro C hC
    dsimp only
    rw [Finset.mem_filter] at hC
    exact (insert_last_lift_preimage hC.1
      (not_not.mp (Classical.choose_spec (not_forall.mp hC.2)))).symm
  · intro ⟨C', u⟩ hx
    rw [Finset.mem_sigma] at hx
    have hu_uniq : ∀ i : Fin n, (i, Fin.last m) ∈ insert (u, Fin.last m) (liftPlacement C') →
        i = u := by
      intro i hi
      rcases Finset.mem_insert.mp hi with h | h
      · exact (Prod.mk.inj h).1
      · obtain ⟨j', _, hj'⟩ := mem_liftPlacement.mp h
        exact False.elim (Fin.castSucc_ne_last j' hj'.symm)
    set C1 := insert (u, Fin.last m) (liftPlacement C')
    have hex1 : ¬ ∀ i : Fin n, (i, Fin.last m) ∉ C1 := by
      push Not; exact ⟨u, Finset.mem_insert_self _ _⟩
    set u' := Classical.choose (not_forall.mp hex1)
    have hu' : u' = u := hu_uniq u' (not_not.mp (Classical.choose_spec (not_forall.mp hex1)))
    refine Sigma.ext ?_ (heq_of_eq hu')
    ext ⟨i, j⟩
    simp only [Finset.mem_preimage, Finset.mem_filter, Finset.mem_insert, liftCell,
      Prod.mk.injEq, mem_liftPlacement]
    constructor
    · rintro ⟨(⟨_, hfl⟩ | ⟨j', hj', heq⟩), _⟩
      · exact False.elim (Fin.castSucc_ne_last j hfl)
      · exact (Fin.castSucc_inj.mp heq) ▸ hj'
    · intro hij
      exact ⟨Or.inr ⟨j, hij, rfl⟩, Fin.castSucc_ne_last j⟩
  · intro C hC
    dsimp only
    rw [Finset.mem_filter] at hC
    conv_lhs =>
      rw [insert_last_lift_preimage hC.1
        (not_not.mp (Classical.choose_spec (not_forall.mp hC.2)))]

/-- **Rightmost-column deletion recurrence for `qRookPoly`**: deleting column `Fin.last m` from
`B : FerrersBoard n (m + 1)` splits `(r + 1)`-rook placements according to whether column
`Fin.last m` is unoccupied or occupied. -/
theorem qRookPoly_succ_col (B : FerrersBoard n (m + 1)) (r : ℕ) :
    qRookPoly B (r + 1) =
      Polynomial.X ^ (B.colHeight (Fin.last m) - (r + 1)) * qRookPoly B.dropLastCol (r + 1) +
        (∑ k ∈ Finset.range (B.colHeight (Fin.last m) - r), Polynomial.X ^ k) *
          qRookPoly B.dropLastCol r := by
  rw [qRookPoly_def,
    ← Finset.sum_filter_add_sum_filter_not (nonAttackingRooks B (r + 1))
      (fun C ↦ ∀ i : Fin n, (i, Fin.last m) ∉ C),
    qRookPoly_succ_col_unocc, qRookPoly_succ_col_occ]

end QRookPoly

/-! ### Section 4: Concrete $5 \times 5$ non-vacuity and benchmark witness -/

section ConcreteExample

/-- The $5 \times 5$ top-right-aligned Ferrers board with column heights `[1, 3, 3, 4, 5]`. -/
def exampleFiveBoard : FerrersBoard 5 5 :=
  FerrersBoard.ofColHeights ![1, 3, 3, 4, 5] (by decide) (by decide)

/-- On the $5 \times 5$ Ferrers board $B = [1, 3, 3, 4, 5]$, the placement
`{(1, 3), (2, 1), (3, 4)}` is a non-attacking $3$-rook placement with `rookInv = 5`. -/
theorem rookInv_example_five_three :
    ({(1, 3), (2, 1), (3, 4)} : Finset (Fin 5 × Fin 5)) ∈ nonAttackingRooks exampleFiveBoard 3 ∧
      rookInv exampleFiveBoard {(1, 3), (2, 1), (3, 4)} = 5 := by
  rw [mem_nonAttackingRooks]
  decide

private theorem qRookPoly_col1_eval (r : ℕ) :
    qRookPoly (FerrersBoard.ofColHeights ![1] (by decide) (by decide) : FerrersBoard 5 1) r =
      match r with
      | 0 => Polynomial.X
      | 1 => 1
      | _ => 0 := by
  let B1 : FerrersBoard 5 1 := FerrersBoard.ofColHeights ![1] (by decide) (by decide)
  have hc : B1.colHeight (Fin.last 0) = 1 := by
    rw [FerrersBoard.colHeight_ofColHeights]; decide
  have hcells : B1.cells.card = 1 := by
    rw [FerrersBoard.card_cells_eq_sum_colHeight]
    simp only [B1, FerrersBoard.colHeight_ofColHeights]; decide
  rcases r with _ | _ | k
  · rw [qRookPoly_zero, hcells, pow_one]; rfl
  · rw [qRookPoly_succ_col, hc, qRookPoly_zero]; simp
  · exact qRookPoly_eq_zero_of_eq_empty
      (nonAttackingRooks_eq_empty_of_lt (Or.inr (Or.inr (by omega))))

private theorem qRookPoly_col2_eval (r : ℕ) :
    qRookPoly (FerrersBoard.ofColHeights ![1, 3] (by decide) (by decide) : FerrersBoard 5 2) r =
      match r with
      | 0 => Polynomial.X ^ 4
      | 1 => Polynomial.X + 2 * Polynomial.X ^ 2 + Polynomial.X ^ 3
      | 2 => 1 + Polynomial.X
      | _ => 0 := by
  let B2 : FerrersBoard 5 2 := FerrersBoard.ofColHeights ![1, 3] (by decide) (by decide)
  let B1 : FerrersBoard 5 1 := FerrersBoard.ofColHeights ![1] (by decide) (by decide)
  have hdrop : B2.dropLastCol = B1 := FerrersBoard.ext_colHeight fun j ↦ by
    rw [FerrersBoard.colHeight_dropLastCol, FerrersBoard.colHeight_ofColHeights,
      FerrersBoard.colHeight_ofColHeights]
    fin_cases j; rfl
  have hc : B2.colHeight (Fin.last 1) = 3 := by
    rw [FerrersBoard.colHeight_ofColHeights]; decide
  have hcells : B2.cells.card = 4 := by
    rw [FerrersBoard.card_cells_eq_sum_colHeight]
    simp only [B2, FerrersBoard.colHeight_ofColHeights]; decide
  rcases r with _ | _ | _ | k
  · rw [qRookPoly_zero, hcells]; rfl
  · rw [qRookPoly_succ_col, hc, hdrop, qRookPoly_col1_eval 1, qRookPoly_col1_eval 0]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]; ring
  · rw [qRookPoly_succ_col, hc, hdrop, qRookPoly_col1_eval 2, qRookPoly_col1_eval 1]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]; ring
  · exact qRookPoly_eq_zero_of_eq_empty
      (nonAttackingRooks_eq_empty_of_lt (Or.inr (Or.inr (by omega))))

private theorem qRookPoly_col3_eval (r : ℕ) :
    qRookPoly
        (FerrersBoard.ofColHeights ![1, 3, 3] (by decide) (by decide) : FerrersBoard 5 3) r =
      match r with
      | 0 => Polynomial.X ^ 7
      | 1 => Polynomial.X ^ 3 + 3 * Polynomial.X ^ 4 + 2 * Polynomial.X ^ 5 + Polynomial.X ^ 6
      | 2 => 2 * Polynomial.X + 4 * Polynomial.X ^ 2 + 3 * Polynomial.X ^ 3 + Polynomial.X ^ 4
      | 3 => 1 + Polynomial.X
      | _ => 0 := by
  let B3 : FerrersBoard 5 3 := FerrersBoard.ofColHeights ![1, 3, 3] (by decide) (by decide)
  let B2 : FerrersBoard 5 2 := FerrersBoard.ofColHeights ![1, 3] (by decide) (by decide)
  have hdrop : B3.dropLastCol = B2 := FerrersBoard.ext_colHeight fun j ↦ by
    rw [FerrersBoard.colHeight_dropLastCol, FerrersBoard.colHeight_ofColHeights,
      FerrersBoard.colHeight_ofColHeights]
    fin_cases j <;> rfl
  have hc : B3.colHeight (Fin.last 2) = 3 := by
    rw [FerrersBoard.colHeight_ofColHeights]; decide
  have hcells : B3.cells.card = 7 := by
    rw [FerrersBoard.card_cells_eq_sum_colHeight]
    simp only [B3, FerrersBoard.colHeight_ofColHeights]; decide
  rcases r with _ | _ | _ | _ | k
  · rw [qRookPoly_zero, hcells]; rfl
  · rw [qRookPoly_succ_col, hc, hdrop, qRookPoly_col2_eval 1, qRookPoly_col2_eval 0]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]; ring
  · rw [qRookPoly_succ_col, hc, hdrop, qRookPoly_col2_eval 2, qRookPoly_col2_eval 1]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]; ring
  · rw [qRookPoly_succ_col, hc, hdrop, qRookPoly_col2_eval 3, qRookPoly_col2_eval 2]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]; ring
  · exact qRookPoly_eq_zero_of_eq_empty
      (nonAttackingRooks_eq_empty_of_lt (Or.inr (Or.inr (by omega))))

private theorem qRookPoly_col4_eval (r : ℕ) :
    qRookPoly
        (FerrersBoard.ofColHeights ![1, 3, 3, 4] (by decide) (by decide) : FerrersBoard 5 4) r =
      match r with
      | 0 => Polynomial.X ^ 11
      | 1 => Polynomial.X ^ 6 + 4 * Polynomial.X ^ 7 + 3 * Polynomial.X ^ 8 +
          2 * Polynomial.X ^ 9 + Polynomial.X ^ 10
      | 2 => 3 * Polynomial.X ^ 3 + 8 * Polynomial.X ^ 4 + 9 * Polynomial.X ^ 5 +
          7 * Polynomial.X ^ 6 + 3 * Polynomial.X ^ 7 + Polynomial.X ^ 8
      | 3 => 3 * Polynomial.X + 7 * Polynomial.X ^ 2 + 7 * Polynomial.X ^ 3 +
          4 * Polynomial.X ^ 4 + Polynomial.X ^ 5
      | 4 => 1 + Polynomial.X
      | _ => 0 := by
  let B4 : FerrersBoard 5 4 := FerrersBoard.ofColHeights ![1, 3, 3, 4] (by decide) (by decide)
  let B3 : FerrersBoard 5 3 := FerrersBoard.ofColHeights ![1, 3, 3] (by decide) (by decide)
  have hdrop : B4.dropLastCol = B3 := FerrersBoard.ext_colHeight fun j ↦ by
    rw [FerrersBoard.colHeight_dropLastCol, FerrersBoard.colHeight_ofColHeights,
      FerrersBoard.colHeight_ofColHeights]
    fin_cases j <;> rfl
  have hc : B4.colHeight (Fin.last 3) = 4 := by
    rw [FerrersBoard.colHeight_ofColHeights]; decide
  have hcells : B4.cells.card = 11 := by
    rw [FerrersBoard.card_cells_eq_sum_colHeight]
    simp only [B4, FerrersBoard.colHeight_ofColHeights]; decide
  rcases r with _ | _ | _ | _ | _ | k
  · rw [qRookPoly_zero, hcells]; rfl
  · rw [qRookPoly_succ_col, hc, hdrop, qRookPoly_col3_eval 1, qRookPoly_col3_eval 0]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]; ring
  · rw [qRookPoly_succ_col, hc, hdrop, qRookPoly_col3_eval 2, qRookPoly_col3_eval 1]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]; ring
  · rw [qRookPoly_succ_col, hc, hdrop, qRookPoly_col3_eval 3, qRookPoly_col3_eval 2]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]; ring
  · rw [qRookPoly_succ_col, hc, hdrop, qRookPoly_col3_eval 4, qRookPoly_col3_eval 3]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]; ring
  · exact qRookPoly_eq_zero_of_eq_empty
      (nonAttackingRooks_eq_empty_of_lt (Or.inr (Or.inr (by omega))))

/-- Concrete $q$-rook polynomial benchmark on the $5 \times 5$ board $B = [1, 3, 3, 4, 5]$ at
$r = 3$: $R_3(B; X) = 6 X^3 + 18 X^4 + 27 X^5 + 28 X^6 + 20 X^7 + 11 X^8 + 4 X^9 + X^{10}$. -/
theorem qRookPoly_example_five_three :
    qRookPoly exampleFiveBoard 3 =
      6 * Polynomial.X ^ 3 + 18 * Polynomial.X ^ 4 + 27 * Polynomial.X ^ 5 +
        28 * Polynomial.X ^ 6 + 20 * Polynomial.X ^ 7 + 11 * Polynomial.X ^ 8 +
        4 * Polynomial.X ^ 9 + Polynomial.X ^ 10 := by
  let B4 : FerrersBoard 5 4 := FerrersBoard.ofColHeights ![1, 3, 3, 4] (by decide) (by decide)
  have hdrop : exampleFiveBoard.dropLastCol = B4 := FerrersBoard.ext_colHeight fun j ↦ by
    rw [FerrersBoard.colHeight_dropLastCol, exampleFiveBoard, FerrersBoard.colHeight_ofColHeights,
      FerrersBoard.colHeight_ofColHeights]
    fin_cases j <;> rfl
  have hc : exampleFiveBoard.colHeight (Fin.last 4) = 5 := by
    rw [exampleFiveBoard, FerrersBoard.colHeight_ofColHeights]; decide
  rw [qRookPoly_succ_col, hc, hdrop, qRookPoly_col4_eval 3, qRookPoly_col4_eval 2]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  ring

end ConcreteExample

end Combinatorics
