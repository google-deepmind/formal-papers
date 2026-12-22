module

public import PaperLib.Combinatorics.Enumerative.HaglundRank
public import PaperLib.InformationTheory.Coding.RankMetric
public import Mathlib.Basic.Real.Basic
public import Mathlib.FieldTheory.Finite.GaloisField

import Mathlib.FieldTheory.IsRealClosed.Real
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Ferrers Diagram Rank-Metric Spaces and the Etzion–Silberstein Bound

This module formalizes proper Ferrers diagrams, Ferrers diagram rank-metric spaces
(`[B, d]`-spaces), the Etzion–Silberstein dimension bound, and the Etzion–Silberstein conjecture
together with unconditional base cases and a real-field counterexample showing necessity of the
finite-field hypothesis:

1. **Proper Ferrers diagrams (`Combinatorics.FerrersBoard.IsProper`,
   `Combinatorics.FerrersDiagram`)**: non-degenerate top-right-aligned Ferrers boards with no empty
   rows or columns (`0 < n`, `0 < m`, `(0, 0) ∈ B`, `(n - 1, m - 1) ∈ B`), column-height
   characterization `1 ≤ B.colHeight j` and `B.colHeight (m - 1) = n`, decidability, and invariance
   under `FerrersBoard.full` and anti-diagonal transposition `FerrersBoard.transpose`.
2. **Line-deletion sets and the Etzion–Silberstein bound (`Combinatorics.FerrersBoard.kappaCells`,
   `Combinatorics.FerrersBoard.kappaAt`, `Combinatorics.FerrersBoard.etzionSilbersteinBound`)**:
   combinatorial deletion subsets, exact cell-count identity `(B.kappaCells d j).card =
   B.kappaAt d j`, boundary evaluations (`d = 0, 1`), antitonicity in `d ≥ 1`, parameter bound
   `d ≤ min n m` when positive, anti-diagonal transpose symmetry, and Delsarte's Singleton formula
   `max n m * (min n m + 1 - d)` on `FerrersBoard.full n m`.
3. **Ferrers rank-metric spaces and the Etzion–Silberstein dimension bound
   (`RankMetric.IsFerrersRankSpace`, `RankMetric.IsOptimalFerrersRankSpace`,
   `RankMetric.finrank_le_etzionSilbersteinBound`)**: `[B, d]`-spaces over division rings and
   fields, transport along ring equivalences, and the Etzion–Silberstein upper bound
   `Module.finrank F C ≤ B.etzionSilbersteinBound d` over any field `F` for `d ≥ 1`.
4. **The Etzion–Silberstein conjecture, base cases, and real-field counterexample
   (`RankMetric.EtzionSilbersteinConjectureAt`, `RankMetric.EtzionSilbersteinBoardConjecture`,
   `RankMetric.etzionSilbersteinBoardConjecture_iff_forall_fintype`)**: equivalence between the
   prime power `GaloisField p e` formulation and quantification over all finite fields,
   unconditional optimality at `d = 1`, when `κ(B, d) = 0`, and on `(FerrersBoard.full 2 2, 2)`
   over `ZMod 2`, and Gorla–Ravagnani's odd-degree characteristic-polynomial obstruction refuting
   optimality on `(FerrersBoard.full 3 3, 3)` over `ℝ`.

## Main declarations

- `Combinatorics.FerrersBoard.IsProper`, `Combinatorics.FerrersBoard.isProper_iff`,
  `Combinatorics.FerrersBoard.instDecidableIsProper`,
  `Combinatorics.FerrersBoard.IsProper.top_row_mem`,
  `Combinatorics.FerrersBoard.IsProper.last_col_mem`,
  `Combinatorics.FerrersBoard.IsProper.colHeight_pos`,
  `Combinatorics.FerrersBoard.IsProper.colHeight_last`,
  `Combinatorics.FerrersBoard.isProper_iff_colHeight`,
  `Combinatorics.FerrersBoard.isProper_ofColHeights_iff`,
  `Combinatorics.FerrersDiagram`.
- `Combinatorics.FerrersBoard.kappaCells`, `Combinatorics.FerrersBoard.mem_kappaCells`,
  `Combinatorics.FerrersBoard.kappaAt`, `Combinatorics.FerrersBoard.card_kappaCells_eq_kappaAt`,
  `Combinatorics.FerrersBoard.etzionSilbersteinBound`,
  `Combinatorics.FerrersBoard.etzionSilbersteinBound_one`,
  `Combinatorics.FerrersBoard.etzionSilbersteinBound_anti`,
  `Combinatorics.FerrersBoard.le_min_of_etzionSilbersteinBound_pos`,
  `Combinatorics.FerrersBoard.etzionSilbersteinBound_transpose`,
  `Combinatorics.FerrersBoard.etzionSilbersteinBound_full`.
- `RankMetric.IsFerrersRankSpace`, `RankMetric.isFerrersRankSpace_iff`,
  `RankMetric.mapMatrixSubmodule`, `RankMetric.IsFerrersRankSpace.map_ringEquiv`,
  `RankMetric.IsOptimalFerrersRankSpace`, `RankMetric.isOptimalFerrersRankSpace_iff`,
  `RankMetric.finrank_le_etzionSilbersteinBound`.
- `RankMetric.EtzionSilbersteinConjectureAt`, `RankMetric.EtzionSilbersteinBoardConjecture`,
  `RankMetric.etzionSilbersteinBoardConjecture_iff_forall_fintype`,
  `RankMetric.etzionSilbersteinConjectureAt_one`,
  `RankMetric.etzionSilbersteinConjectureAt_of_etzionSilbersteinBound_eq_zero`,
  `RankMetric.etzionSilbersteinConjectureAt_zmod_two_full_two`,
  `RankMetric.finrank_le_one_of_isFerrersRankSpace_real_full_three`,
  `RankMetric.not_etzionSilbersteinConjectureAt_real_full_three`.

## References

* Anina Gruica, Alberto Ravagnani, *Rook Theory of the Etzion-Silberstein Conjecture*,
  arXiv:2209.05114 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Matrix Polynomial

namespace Combinatorics

namespace FerrersBoard

/-! ### Section 1: Proper Ferrers diagrams -/

section Proper

variable {n m : ℕ}

/-- A top-right-aligned Ferrers board `B : FerrersBoard n m` is **proper** (an `n × m` Ferrers
diagram with no empty rows or columns) if `0 < n`, `0 < m`, `(0, 0) ∈ B`, and
`(n - 1, m - 1) ∈ B`. -/
class IsProper (B : FerrersBoard n m) : Prop where
  /-- The board has at least one row. -/
  row_pos : 0 < n
  /-- The board has at least one column. -/
  col_pos : 0 < m
  /-- The top-left cell `(0, 0)` belongs to `B`. -/
  top_left_mem : (⟨0, row_pos⟩, ⟨0, col_pos⟩) ∈ B
  /-- The bottom-right cell `(n - 1, m - 1)` belongs to `B`. -/
  bot_right_mem :
    (⟨n - 1, Nat.sub_lt row_pos Nat.one_pos⟩, ⟨m - 1, Nat.sub_lt col_pos Nat.one_pos⟩) ∈ B

/-- Dot-notation projection `B.row_pos` for a proper Ferrers board `B : FerrersBoard n m`. -/
theorem row_pos (B : FerrersBoard n m) [h : B.IsProper] : 0 < n := h.row_pos

/-- Dot-notation projection `B.col_pos` for a proper Ferrers board `B : FerrersBoard n m`. -/
theorem col_pos (B : FerrersBoard n m) [h : B.IsProper] : 0 < m := h.col_pos

/-- Unfolding characterization of `Combinatorics.FerrersBoard.IsProper`. -/
@[grind =]
theorem isProper_iff {B : FerrersBoard n m} :
    B.IsProper ↔
      ∃ (hn : 0 < n) (hm : 0 < m),
        (⟨0, hn⟩, ⟨0, hm⟩) ∈ B ∧
          (⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩, ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩) ∈ B :=
  ⟨fun h ↦ ⟨h.row_pos, h.col_pos, h.top_left_mem, h.bot_right_mem⟩,
    fun ⟨hn, hm, htl, hbr⟩ ↦ ⟨hn, hm, htl, hbr⟩⟩

/-- Decidability of `Combinatorics.FerrersBoard.IsProper`. -/
instance instDecidableIsProper (B : FerrersBoard n m) : Decidable B.IsProper :=
  if hn : 0 < n then
    if hm : 0 < m then
      decidable_of_iff
        ((⟨0, hn⟩, ⟨0, hm⟩) ∈ B ∧
          (⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩, ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩) ∈ B)
        ⟨fun ⟨h1, h2⟩ ↦ ⟨hn, hm, h1, h2⟩, fun h ↦ ⟨h.top_left_mem, h.bot_right_mem⟩⟩
    else
      isFalse fun h ↦ hm h.col_pos
  else
    isFalse fun h ↦ hn h.row_pos

/-- Every cell `(0, j)` in the top row of a proper Ferrers board `B` belongs to `B`. -/
theorem IsProper.top_row_mem {B : FerrersBoard n m} [h : B.IsProper] (j : Fin m) :
    (⟨0, B.row_pos⟩, j) ∈ B :=
  B.right_mem (Fin.le_def.mpr (Nat.zero_le j.val)) h.top_left_mem

/-- Every cell `(i, m - 1)` in the rightmost column of a proper Ferrers board `B` belongs to `B`. -/
theorem IsProper.last_col_mem {B : FerrersBoard n m} [h : B.IsProper] (i : Fin n) :
    (i, ⟨m - 1, Nat.sub_lt B.col_pos Nat.one_pos⟩) ∈ B :=
  B.up_mem (Fin.le_def.mpr (Nat.le_sub_one_of_lt i.isLt)) h.bot_right_mem

/-- Every column of a proper Ferrers board `B` has positive height `1 ≤ B.colHeight j`. -/
theorem IsProper.colHeight_pos {B : FerrersBoard n m} [h : B.IsProper] (j : Fin m) :
    1 ≤ B.colHeight j :=
  Nat.succ_le_of_lt (mem_iff_lt_colHeight.mp (h.top_row_mem j))

/-- The rightmost column of a proper Ferrers board `B : FerrersBoard n m` has height `n`. -/
theorem IsProper.colHeight_last {B : FerrersBoard n m} [h : B.IsProper] :
    B.colHeight ⟨m - 1, Nat.sub_lt B.col_pos Nat.one_pos⟩ = n := by
  have hlt : n - 1 < B.colHeight ⟨m - 1, Nat.sub_lt B.col_pos Nat.one_pos⟩ :=
    mem_iff_lt_colHeight.mp h.bot_right_mem
  have hle : B.colHeight ⟨m - 1, Nat.sub_lt B.col_pos Nat.one_pos⟩ ≤ n := B.colHeight_le _
  have hn : 0 < n := h.row_pos
  omega

/-- Column-height characterization of `Combinatorics.FerrersBoard.IsProper`: `B` is proper iff
`0 < n`, `0 < m`, every column height is at least `1`, and the last column height equals `n`. -/
theorem isProper_iff_colHeight {B : FerrersBoard n m} :
    B.IsProper ↔ 0 < n ∧ ∃ hm : 0 < m,
      (∀ j : Fin m, 1 ≤ B.colHeight j) ∧
        B.colHeight ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ = n := by
  refine ⟨fun h ↦ ⟨h.row_pos, h.col_pos, fun j ↦ h.colHeight_pos j, h.colHeight_last⟩, ?_⟩
  rintro ⟨hn, hm, hpos, hlast⟩
  exact ⟨hn, hm, mem_iff_lt_colHeight.mpr (hpos ⟨0, hm⟩),
    mem_iff_lt_colHeight.mpr (by rw [hlast]; omega)⟩

/-- Characterization of `IsProper` for `FerrersBoard.ofColHeights`. -/
@[grind =]
theorem isProper_ofColHeights_iff (c : Fin m → ℕ) (hc_mono : Monotone c) (hc_le : ∀ j, c j ≤ n) :
    (ofColHeights c hc_mono hc_le).IsProper ↔
      ∃ hm : 0 < m, 1 ≤ c ⟨0, hm⟩ ∧ c ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ = n := by
  rw [isProper_iff_colHeight]
  simp only [colHeight_ofColHeights]
  constructor
  · rintro ⟨_, hm, hpos, hlast⟩
    exact ⟨hm, hpos ⟨0, hm⟩, hlast⟩
  · rintro ⟨hm, h0, hlast⟩
    have hle : c ⟨0, hm⟩ ≤ c ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ :=
      hc_mono (Fin.le_def.mpr (Nat.zero_le _))
    have hn : 0 < n := by omega
    refine ⟨hn, hm, fun j ↦ ?_, hlast⟩
    exact h0.trans (hc_mono (Fin.le_def.mpr (Nat.zero_le j.val)))

/-- The full `n × m` Ferrers board is proper whenever `n` and `m` are nonzero. -/
instance instIsProperFull (n m : ℕ) [NeZero n] [NeZero m] : (full n m).IsProper where
  row_pos := NeZero.pos n
  col_pos := NeZero.pos m
  top_left_mem := mem_full n m _
  bot_right_mem := mem_full n m _

/-- Anti-diagonal transposition preserves properness of Ferrers boards. -/
instance instIsProperTranspose (B : FerrersBoard n m) [h : B.IsProper] : B.transpose.IsProper where
  row_pos := h.col_pos
  col_pos := h.row_pos
  top_left_mem := by
    rw [mem_transpose]
    have h1 : (⟨0, h.row_pos⟩ : Fin n).rev = ⟨n - 1, Nat.sub_lt h.row_pos Nat.one_pos⟩ := by
      ext; simp [Fin.val_rev]
    have h2 : (⟨0, h.col_pos⟩ : Fin m).rev = ⟨m - 1, Nat.sub_lt h.col_pos Nat.one_pos⟩ := by
      ext; simp [Fin.val_rev]
    rw [h1, h2]
    exact h.bot_right_mem
  bot_right_mem := by
    rw [mem_transpose]
    have h1 : (⟨n - 1, Nat.sub_lt h.row_pos Nat.one_pos⟩ : Fin n).rev = ⟨0, h.row_pos⟩ := by
      ext; simp [Fin.val_rev]; have := h.row_pos; omega
    have h2 : (⟨m - 1, Nat.sub_lt h.col_pos Nat.one_pos⟩ : Fin m).rev = ⟨0, h.col_pos⟩ := by
      ext; simp [Fin.val_rev]; have := h.col_pos; omega
    rw [h1, h2]
    exact h.top_left_mem

end Proper

end FerrersBoard

/-- Bundled type of proper `n × m` Ferrers diagrams `{B : FerrersBoard n m // B.IsProper}`. -/
abbrev FerrersDiagram (n m : ℕ) := {B : FerrersBoard n m // B.IsProper}

namespace FerrersBoard

/-! ### Section 2: Line-deletion cell sets and the Etzion–Silberstein bound -/

section EtzionSilbersteinBound

variable {n m : ℕ}

/-- The finite set of cells of `B` remaining after deleting the top `j` rows (`p.1.1 < j`) and the
rightmost columns `t` with `m + 1 + j ≤ t.1 + d`. -/
def kappaCells (B : FerrersBoard n m) (d j : ℕ) : Finset (Fin n × Fin m) :=
  B.cells.filter fun p ↦ j ≤ p.1.val ∧ p.2.val + d < m + 1 + j

/-- Definitional unfolding of `Combinatorics.FerrersBoard.kappaCells`. -/
theorem kappaCells_def (B : FerrersBoard n m) (d j : ℕ) :
    B.kappaCells d j = B.cells.filter fun p ↦ j ≤ p.1.val ∧ p.2.val + d < m + 1 + j := rfl

@[simp, grind =]
theorem mem_kappaCells {B : FerrersBoard n m} {d j : ℕ} {p : Fin n × Fin m} :
    p ∈ B.kappaCells d j ↔ p ∈ B ∧ j ≤ p.1.val ∧ p.2.val + d < m + 1 + j := by
  simp [kappaCells_def]

/-- The `j`-th Etzion–Silberstein column-height deletion sum
`∑_{t : t + d < m + 1 + j} (B.colHeight t - j)`. -/
def kappaAt (B : FerrersBoard n m) (d j : ℕ) : ℕ :=
  ∑ t ∈ Finset.univ.filter (fun t : Fin m ↦ t.val + d < m + 1 + j), (B.colHeight t - j)

/-- Definitional unfolding of `Combinatorics.FerrersBoard.kappaAt`. -/
theorem kappaAt_def (B : FerrersBoard n m) (d j : ℕ) :
    B.kappaAt d j =
      ∑ t ∈ Finset.univ.filter (fun t : Fin m ↦ t.val + d < m + 1 + j), (B.colHeight t - j) := rfl

private theorem card_filter_ge_lt_fin {c j : ℕ} (hc : c ≤ n) :
    (Finset.univ.filter fun i : Fin n ↦ j ≤ i.val ∧ i.val < c).card = c - j := by
  rw [← Finset.card_fin (c - j)]
  refine Finset.card_bij
    (fun i hi ↦ ⟨i.val - j, by simp only [Finset.mem_filter] at hi; omega⟩)
    (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
  · intro i₁ hi₁ i₂ hi₂ h
    simp only [Finset.mem_filter] at hi₁ hi₂
    have hv : i₁.val - j = i₂.val - j := congrArg Fin.val h
    exact Fin.ext (by omega)
  · intro k _
    refine ⟨⟨j + k.val, by omega⟩, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    · ext; dsimp only; omega

/-- The cardinality of `B.kappaCells d j` equals the column-height deletion sum `B.kappaAt d j`. -/
theorem card_kappaCells_eq_kappaAt (B : FerrersBoard n m) (d j : ℕ) :
    (B.kappaCells d j).card = B.kappaAt d j := by
  let T : Finset (Fin m) := Finset.univ.filter fun t : Fin m ↦ t.val + d < m + 1 + j
  rw [Finset.card_eq_sum_ones,
    ← Finset.sum_fiberwise_of_maps_to (g := Prod.snd) (t := T)
      (fun p hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ p.2, (mem_kappaCells.mp hp).2.2⟩),
    kappaAt_def]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  have ht_lt : t.val + d < m + 1 + j := (Finset.mem_filter.mp ht).2
  rw [Finset.sum_const, smul_eq_mul, mul_one, ← card_filter_ge_lt_fin (B.colHeight_le t)]
  refine Finset.card_nbij' Prod.fst (fun i ↦ (i, t)) ?_ ?_ ?_ ?_
  · intro ⟨i, t'⟩ hp
    rcases Finset.mem_filter.mp hp with ⟨hpK, rfl⟩
    rcases mem_kappaCells.mp hpK with ⟨hpB, hij, _⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hij, mem_iff_lt_colHeight.mp hpB⟩
  · intro i hi
    rcases Finset.mem_filter.mp hi with ⟨_, hij, hic⟩
    exact Finset.mem_filter.mpr
      ⟨mem_kappaCells.mpr ⟨mem_iff_lt_colHeight.mpr hic, hij, ht_lt⟩, rfl⟩
  · intro ⟨i, t'⟩ hp
    rcases Finset.mem_filter.mp hp with ⟨_, rfl⟩
    rfl
  · intro _ _; rfl

/-- The **Etzion–Silberstein dimension bound** `κ(B, d)`: for `d ≥ 1`, the minimum of
`B.kappaAt d j` over `0 ≤ j < d`; for `d = 0`, `B.cells.card`. -/
def etzionSilbersteinBound (B : FerrersBoard n m) (d : ℕ) : ℕ :=
  if hd : 1 ≤ d then
    (Finset.range d).inf' (show (Finset.range d).Nonempty from ⟨0, Finset.mem_range.mpr hd⟩)
      (B.kappaAt d)
  else B.cells.card

/-- Definitional unfolding of `Combinatorics.FerrersBoard.etzionSilbersteinBound`. -/
theorem etzionSilbersteinBound_def (B : FerrersBoard n m) (d : ℕ) :
    B.etzionSilbersteinBound d =
      if hd : 1 ≤ d then
        (Finset.range d).inf' (show (Finset.range d).Nonempty from ⟨0, Finset.mem_range.mpr hd⟩)
          (B.kappaAt d)
      else B.cells.card := rfl

/-- Explicit `Finset.inf'` presentation of `B.etzionSilbersteinBound d` for `1 ≤ d`. -/
theorem etzionSilbersteinBound_eq_inf' (B : FerrersBoard n m) {d : ℕ} (hd : 1 ≤ d) :
    B.etzionSilbersteinBound d =
      (Finset.range d).inf' ⟨0, Finset.mem_range.mpr hd⟩ (B.kappaAt d) := by
  simp only [etzionSilbersteinBound_def, hd, ↓reduceDIte]

@[simp]
theorem etzionSilbersteinBound_zero (B : FerrersBoard n m) :
    B.etzionSilbersteinBound 0 = B.cells.card := rfl

/-- At minimum rank `d = 1`, `B.etzionSilbersteinBound 1` equals the total cell count
`B.cells.card`. -/
@[simp]
theorem etzionSilbersteinBound_one (B : FerrersBoard n m) :
    B.etzionSilbersteinBound 1 = B.cells.card := by
  rw [B.etzionSilbersteinBound_eq_inf' le_rfl]
  have h1 : Finset.range 1 = {0} := rfl
  simp only [h1, Finset.inf'_singleton, ← card_kappaCells_eq_kappaAt]
  congr 1; ext ⟨i, t⟩
  simp only [mem_kappaCells, mem_cells, zero_le, true_and, add_zero]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by omega⟩⟩

/-- For every `j < d`, `B.etzionSilbersteinBound d ≤ B.kappaAt d j`. -/
theorem etzionSilbersteinBound_le_kappaAt (B : FerrersBoard n m) {d j : ℕ} (hj : j < d) :
    B.etzionSilbersteinBound d ≤ B.kappaAt d j := by
  have hd : 1 ≤ d := by omega
  simp only [etzionSilbersteinBound_def, hd, ↓reduceDIte]
  exact Finset.inf'_le _ (Finset.mem_range.mpr hj)

/-- For `1 ≤ d`, `B.etzionSilbersteinBound d` is attained at some `j < d`. -/
theorem exists_lt_etzionSilbersteinBound_eq_kappaAt (B : FerrersBoard n m) {d : ℕ} (hd : 1 ≤ d) :
    ∃ j < d, B.etzionSilbersteinBound d = B.kappaAt d j := by
  simp only [etzionSilbersteinBound_def, hd, ↓reduceDIte]
  obtain ⟨j, hj, heq⟩ := Finset.exists_mem_eq_inf'
    (show (Finset.range d).Nonempty from ⟨0, Finset.mem_range.mpr hd⟩) (B.kappaAt d)
  exact ⟨j, Finset.mem_range.mp hj, heq⟩

/-- Universal property of `B.etzionSilbersteinBound d` as a greatest lower bound for `1 ≤ d`. -/
theorem le_etzionSilbersteinBound_iff (B : FerrersBoard n m) {d k : ℕ} (hd : 1 ≤ d) :
    k ≤ B.etzionSilbersteinBound d ↔ ∀ j < d, k ≤ B.kappaAt d j := by
  simp only [etzionSilbersteinBound_def, hd, ↓reduceDIte, Finset.le_inf'_iff, Finset.mem_range]

/-- Antitonicity of `B.etzionSilbersteinBound d` for `1 ≤ d₁ ≤ d₂`. -/
theorem etzionSilbersteinBound_anti (B : FerrersBoard n m) {d₁ d₂ : ℕ}
    (hd₁ : 1 ≤ d₁) (hdd : d₁ ≤ d₂) :
    B.etzionSilbersteinBound d₂ ≤ B.etzionSilbersteinBound d₁ := by
  rw [B.le_etzionSilbersteinBound_iff hd₁]
  intro j hj
  calc B.etzionSilbersteinBound d₂
      ≤ B.kappaAt d₂ j := B.etzionSilbersteinBound_le_kappaAt (lt_of_lt_of_le hj hdd)
    _ ≤ B.kappaAt d₁ j := by
        rw [← card_kappaCells_eq_kappaAt, ← card_kappaCells_eq_kappaAt]
        refine Finset.card_le_card fun p hp ↦ ?_
        rcases mem_kappaCells.mp hp with ⟨hpB, hij, htd⟩
        exact mem_kappaCells.mpr ⟨hpB, hij, by omega⟩

/-- Whenever `1 ≤ d` and `1 ≤ B.etzionSilbersteinBound d`, the rank parameter satisfies
`d ≤ min n m`. -/
theorem le_min_of_etzionSilbersteinBound_pos (B : FerrersBoard n m) {d : ℕ}
    (hd : 1 ≤ d) (hpos : 1 ≤ B.etzionSilbersteinBound d) :
    d ≤ min n m := by
  refine le_min ?_ ?_
  · have h1 : 1 ≤ (B.kappaCells d (d - 1)).card := by
      rw [card_kappaCells_eq_kappaAt]
      exact hpos.trans (B.etzionSilbersteinBound_le_kappaAt (by omega))
    obtain ⟨⟨i, _⟩, hp⟩ := Finset.card_pos.mp h1
    have hi := (mem_kappaCells.mp hp).2.1
    have hlt := i.isLt
    omega
  · have h2 : 1 ≤ (B.kappaCells d 0).card := by
      rw [card_kappaCells_eq_kappaAt]
      exact hpos.trans (B.etzionSilbersteinBound_le_kappaAt (by omega))
    obtain ⟨⟨_, t⟩, hq⟩ := Finset.card_pos.mp h2
    have ht := (mem_kappaCells.mp hq).2.2
    omega

/-- Anti-diagonal transposition maps `B.kappaCells d j` bijectively onto
`B.transpose.kappaCells d (d - 1 - j)` for `j < d`. -/
theorem kappaAt_transpose_sub (B : FerrersBoard n m) {d j : ℕ} (hj : j < d) :
    B.transpose.kappaAt d (d - 1 - j) = B.kappaAt d j := by
  rw [← card_kappaCells_eq_kappaAt, ← card_kappaCells_eq_kappaAt]
  refine Finset.card_nbij' (fun q ↦ (q.2.rev, q.1.rev)) (fun p ↦ (p.2.rev, p.1.rev))
    ?_ ?_ ?_ ?_
  · intro ⟨i', t'⟩ hq
    rcases mem_kappaCells.mp (Finset.mem_coe.mp hq) with ⟨hqB, hi', ht'⟩
    dsimp only at hi' ht'
    rw [Finset.mem_coe, mem_kappaCells]
    refine ⟨mem_transpose.mp hqB, ?_, ?_⟩
    · dsimp only; simp only [Fin.val_rev]; have := t'.isLt; omega
    · dsimp only; simp only [Fin.val_rev]; have := i'.isLt; omega
  · intro ⟨i, t⟩ hp
    rcases mem_kappaCells.mp (Finset.mem_coe.mp hp) with ⟨hpB, hi, ht⟩
    dsimp only at hi ht
    rw [Finset.mem_coe, mem_kappaCells, mem_transpose, Fin.rev_rev, Fin.rev_rev]
    refine ⟨hpB, ?_, ?_⟩
    · dsimp only; simp only [Fin.val_rev]; have := t.isLt; omega
    · dsimp only; simp only [Fin.val_rev]; have := i.isLt; omega
  · intro ⟨_, _⟩ _; simp
  · intro ⟨_, _⟩ _; simp

/-- Anti-diagonal transpose symmetry of the Etzion–Silberstein bound:
`B.transpose.etzionSilbersteinBound d = B.etzionSilbersteinBound d`. -/
@[simp]
theorem etzionSilbersteinBound_transpose (B : FerrersBoard n m) (d : ℕ) :
    B.transpose.etzionSilbersteinBound d = B.etzionSilbersteinBound d := by
  by_cases hd : 1 ≤ d
  · apply le_antisymm
    · rw [B.le_etzionSilbersteinBound_iff hd]
      intro j hj
      rw [← B.kappaAt_transpose_sub hj]
      exact B.transpose.etzionSilbersteinBound_le_kappaAt (by omega)
    · rw [B.transpose.le_etzionSilbersteinBound_iff hd]
      intro j hj
      have hj' : d - 1 - j < d := by omega
      have hrev : d - 1 - (d - 1 - j) = j := by omega
      rw [← hrev, B.kappaAt_transpose_sub hj']
      exact B.etzionSilbersteinBound_le_kappaAt hj'
  · have hd0 : d = 0 := by omega
    subst hd0
    simp

/-- Delsarte's Singleton-type formula on the full `n × m` rectangular Ferrers board: for
`1 ≤ d ≤ min n m`, `(FerrersBoard.full n m).etzionSilbersteinBound d =
max n m * (min n m + 1 - d)`. -/
theorem etzionSilbersteinBound_full {n m d : ℕ} (hd : 1 ≤ d) (hmin : d ≤ min n m) :
    (full n m).etzionSilbersteinBound d = max n m * (min n m + 1 - d) := by
  have hn : d ≤ n := le_trans hmin (min_le_left n m)
  have hm : d ≤ m := le_trans hmin (min_le_right n m)
  have hkappa : ∀ j < d, (full n m).kappaAt d j = (m + 1 + j - d) * (n - j) := by
    intro j hj
    rw [kappaAt_def]
    simp only [colHeight_full, Finset.sum_const, smul_eq_mul]
    congr 1
    have hM : m + 1 + j - d ≤ m := by omega
    have hbij : (Finset.univ.filter fun t : Fin m ↦ t.val + d < m + 1 + j) =
        Finset.univ.map (Fin.castLEEmb hM) := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Fin.castLEEmb_apply]
      refine ⟨fun ht ↦ ⟨⟨t.val, by omega⟩, rfl⟩, fun ⟨a, ha⟩ ↦ ?_⟩
      have hval : a.val = t.val := by simpa only [Fin.val_castLE] using congrArg Fin.val ha
      have := a.isLt; omega
    rw [hbij, Finset.card_map, Finset.card_fin]
  apply le_antisymm
  · rcases le_total n m with hnm | hmn
    · rw [max_eq_right hnm, min_eq_left hnm]
      calc (full n m).etzionSilbersteinBound d
          ≤ (full n m).kappaAt d (d - 1) :=
            (full n m).etzionSilbersteinBound_le_kappaAt (by omega)
        _ = (m + 1 + (d - 1) - d) * (n - (d - 1)) := hkappa (d - 1) (by omega)
        _ = m * (n + 1 - d) := by congr 1 <;> omega
    · rw [max_eq_left hmn, min_eq_right hmn]
      calc (full n m).etzionSilbersteinBound d
          ≤ (full n m).kappaAt d 0 :=
            (full n m).etzionSilbersteinBound_le_kappaAt (by omega)
        _ = (m + 1 + 0 - d) * (n - 0) := hkappa 0 (by omega)
        _ = n * (m + 1 - d) := by rw [Nat.sub_zero, Nat.add_zero, mul_comm]
  · rw [(full n m).le_etzionSilbersteinBound_iff hd]
    intro j hj
    rw [hkappa j hj]
    set a := m + 1 - d
    set b := n + 1 - d
    set k := d - 1 - j
    have ha : m + 1 + j - d = a + j := by omega
    have hb : n - j = b + k := by omega
    rw [ha, hb]
    rcases le_total n m with hnm | hmn
    · rw [max_eq_right hnm, min_eq_left hnm]
      have hm_eq : m = a + j + k := by omega
      have hba : k * b ≤ k * a := Nat.mul_le_mul_left k (by omega)
      rw [hm_eq]
      calc (a + j + k) * b = a * b + j * b + k * b := by ring
        _ ≤ a * b + j * b + k * a := by omega
        _ ≤ a * b + k * a + j * b + j * k := by omega
        _ = (a + j) * (b + k) := by ring
    · rw [max_eq_left hmn, min_eq_right hmn]
      have hn_eq : n = b + j + k := by omega
      have hab : j * a ≤ j * b := Nat.mul_le_mul_left j (by omega)
      rw [hn_eq]
      calc (b + j + k) * a = a * b + j * a + k * a := by ring
        _ ≤ a * b + j * b + k * a := by omega
        _ ≤ a * b + j * b + k * a + j * k := by omega
        _ = (a + j) * (b + k) := by ring

end EtzionSilbersteinBound

end FerrersBoard

end Combinatorics

namespace RankMetric

/-! ### Section 3: Ferrers rank-metric spaces and the Etzion–Silberstein dimension bound -/

section DivisionRingDefs

/-- An `F`-submodule `C ≤ M_{n × m}(F)` over a division ring `F` is a **`[B, d]`-space** (Ferrers
diagram rank-metric space) if `C ≤ B.supportedMatrices F` and every nonzero matrix `M ∈ C` has
column-space rank `d ≤ M.cRank.toNat` (which equals `M.rank` when `F` is a field). -/
def IsFerrersRankSpace (F : Type*) [DivisionRing F] {n m : ℕ}
    (B : Combinatorics.FerrersBoard n m) (d : ℕ)
    (C : Submodule F (Matrix (Fin n) (Fin m) F)) : Prop :=
  C ≤ B.supportedMatrices F ∧ ∀ M ∈ C, M ≠ 0 → d ≤ M.cRank.toNat

/-- Definitional unfolding of `RankMetric.IsFerrersRankSpace` over a division ring. -/
theorem isFerrersRankSpace_def {F : Type*} [DivisionRing F] {n m : ℕ}
    (B : Combinatorics.FerrersBoard n m) (d : ℕ)
    (C : Submodule F (Matrix (Fin n) (Fin m) F)) :
    IsFerrersRankSpace F B d C ↔
      C ≤ B.supportedMatrices F ∧ ∀ M ∈ C, M ≠ 0 → d ≤ M.cRank.toNat := Iff.rfl

/-- The zero subspace `⊥` is a `[B, d]`-space for every Ferrers board `B` and parameter `d`. -/
theorem isFerrersRankSpace_bot (F : Type*) [DivisionRing F] {n m : ℕ}
    (B : Combinatorics.FerrersBoard n m) (d : ℕ) : IsFerrersRankSpace F B d ⊥ :=
  ⟨bot_le, fun _ hM hne ↦ False.elim (hne (by simpa only [Submodule.mem_bot] using hM))⟩

/-- A `[B, d]`-space `C` is **optimal** if its `F`-dimension attains the Etzion–Silberstein bound
`B.etzionSilbersteinBound d`. -/
def IsOptimalFerrersRankSpace (F : Type*) [DivisionRing F] {n m : ℕ}
    (B : Combinatorics.FerrersBoard n m) (d : ℕ)
    (C : Submodule F (Matrix (Fin n) (Fin m) F)) : Prop :=
  IsFerrersRankSpace F B d C ∧ Module.finrank F C = B.etzionSilbersteinBound d

/-- Definitional unfolding of `RankMetric.IsOptimalFerrersRankSpace`. -/
theorem isOptimalFerrersRankSpace_def {F : Type*} [DivisionRing F] {n m : ℕ}
    (B : Combinatorics.FerrersBoard n m) (d : ℕ) (C : Submodule F (Matrix (Fin n) (Fin m) F)) :
    IsOptimalFerrersRankSpace F B d C ↔
      IsFerrersRankSpace F B d C ∧ Module.finrank F C = B.etzionSilbersteinBound d := Iff.rfl

theorem isOptimalFerrersRankSpace_iff {F : Type*} [DivisionRing F] {n m : ℕ}
    {B : Combinatorics.FerrersBoard n m} {d : ℕ} {C : Submodule F (Matrix (Fin n) (Fin m) F)} :
    IsOptimalFerrersRankSpace F B d C ↔
      IsFerrersRankSpace F B d C ∧ Module.finrank F C = B.etzionSilbersteinBound d := Iff.rfl

/-- Pointwise **Etzion–Silberstein optimality predicate** at `(F, B, d)`: there exists an optimal
`[B, d]`-space over `F` of dimension `B.etzionSilbersteinBound d`. -/
def EtzionSilbersteinConjectureAt (F : Type*) [DivisionRing F] {n m : ℕ}
    (B : Combinatorics.FerrersBoard n m) (d : ℕ) : Prop :=
  ∃ C : Submodule F (Matrix (Fin n) (Fin m) F), IsOptimalFerrersRankSpace F B d C

/-- Definitional unfolding of `RankMetric.EtzionSilbersteinConjectureAt`. -/
theorem etzionSilbersteinConjectureAt_def {F : Type*} [DivisionRing F] {n m : ℕ}
    (B : Combinatorics.FerrersBoard n m) (d : ℕ) :
    EtzionSilbersteinConjectureAt F B d ↔
      ∃ C : Submodule F (Matrix (Fin n) (Fin m) F), IsOptimalFerrersRankSpace F B d C := Iff.rfl

theorem etzionSilbersteinConjectureAt_iff {F : Type*} [DivisionRing F] {n m : ℕ}
    {B : Combinatorics.FerrersBoard n m} {d : ℕ} :
    EtzionSilbersteinConjectureAt F B d ↔
      ∃ C : Submodule F (Matrix (Fin n) (Fin m) F), IsOptimalFerrersRankSpace F B d C := Iff.rfl

end DivisionRingDefs

section MatrixSubmoduleTransport

/-- Entrywise pushforward of an `R₁`-submodule of `n × m` matrices along a ring equivalence
`e : R₁ ≃+* R₂`. -/
def mapMatrixSubmodule {R₁ R₂ : Type*} [Semiring R₁] [Semiring R₂] (e : R₁ ≃+* R₂) {n m : ℕ}
    (C : Submodule R₁ (Matrix (Fin n) (Fin m) R₁)) :
    Submodule R₂ (Matrix (Fin n) (Fin m) R₂) where
  carrier := { M | M.map e.symm ∈ C }
  zero_mem' := by
    have h0 : (0 : Matrix (Fin n) (Fin m) R₂).map e.symm = 0 := by ext i j; simp
    simpa only [Set.mem_ofPred_eq, h0] using C.zero_mem
  add_mem' {A B} hA hB := by
    have h : (A + B).map e.symm = A.map e.symm + B.map e.symm := by ext i j; simp
    simpa only [Set.mem_ofPred_eq, h] using C.add_mem hA hB
  smul_mem' r A hA := by
    have h : (r • A).map e.symm = e.symm r • A.map e.symm := by ext i j; simp
    simpa only [Set.mem_ofPred_eq, h] using C.smul_mem (e.symm r) hA

@[simp, grind =]
theorem mem_mapMatrixSubmodule {R₁ R₂ : Type*} [Semiring R₁] [Semiring R₂] (e : R₁ ≃+* R₂)
    {n m : ℕ} {C : Submodule R₁ (Matrix (Fin n) (Fin m) R₁)} {M : Matrix (Fin n) (Fin m) R₂} :
    M ∈ mapMatrixSubmodule e C ↔ M.map e.symm ∈ C := Iff.rfl

/-- `Module.finrank` is preserved under `RankMetric.mapMatrixSubmodule` along any ring equivalence
`e : R₁ ≃+* R₂`. -/
theorem finrank_mapMatrixSubmodule {R₁ R₂ : Type*} [Semiring R₁] [Semiring R₂] (e : R₁ ≃+* R₂)
    {n m : ℕ} (C : Submodule R₁ (Matrix (Fin n) (Fin m) R₁)) :
    Module.finrank R₂ (mapMatrixSubmodule e C) = Module.finrank R₁ C := by
  let ψ : C ≃+ mapMatrixSubmodule e C :=
    { toFun M := ⟨M.val.map e, by
        have h : (M.val.map e).map e.symm = M.val := by ext i j; simp
        simpa only [mem_mapMatrixSubmodule, h] using M.property⟩
      invFun N := ⟨N.val.map e.symm, N.property⟩
      left_inv M := Subtype.ext <| by ext i j; simp
      right_inv N := Subtype.ext <| by ext i j; simp
      map_add' A B := Subtype.ext <| by ext i j; simp }
  have hcard := _root_.lift_rank_eq_of_equiv_equiv e ψ e.bijective
    (fun r x ↦ Subtype.ext <| by ext i j; simp [ψ])
  simpa only [Cardinal.toNat_lift, Module.finrank] using (congrArg Cardinal.toNat hcard).symm

end MatrixSubmoduleTransport

section FieldTheory

/-- Over a field `F`, `IsFerrersRankSpace F B d C` holds iff `C ≤ B.supportedMatrices F` and every
nonzero `M ∈ C` satisfies `d ≤ M.rank`. -/
theorem isFerrersRankSpace_iff {F : Type*} [Field F] {n m d : ℕ}
    {B : Combinatorics.FerrersBoard n m} {C : Submodule F (Matrix (Fin n) (Fin m) F)} :
    IsFerrersRankSpace F B d C ↔
      C ≤ B.supportedMatrices F ∧ ∀ M ∈ C, M ≠ 0 → d ≤ M.rank := by
  simp only [isFerrersRankSpace_def, Matrix.cRank_toNat_eq_rank]

/-- Over any field `F`, the full supported space `B.supportedMatrices F` is a `[B, 1]`-space. -/
theorem isFerrersRankSpace_supportedMatrices_one (F : Type*) [Field F] {n m : ℕ}
    (B : Combinatorics.FerrersBoard n m) :
    IsFerrersRankSpace F B 1 (B.supportedMatrices F) := by
  rw [isFerrersRankSpace_iff]
  refine ⟨le_rfl, fun M _ hne ↦ ?_⟩
  by_contra hlt
  exact hne (Matrix.rank_eq_zero_iff.mp (by omega))

/-- Transport of `IsFerrersRankSpace` along a field isomorphism `e : F₁ ≃+* F₂`. -/
theorem IsFerrersRankSpace.map_ringEquiv {F₁ F₂ : Type*} [Field F₁] [Field F₂] (e : F₁ ≃+* F₂)
    {n m d : ℕ} {B : Combinatorics.FerrersBoard n m}
    {C : Submodule F₁ (Matrix (Fin n) (Fin m) F₁)} (hC : IsFerrersRankSpace F₁ B d C) :
    IsFerrersRankSpace F₂ B d (mapMatrixSubmodule e C) := by
  rw [isFerrersRankSpace_iff] at hC ⊢
  refine ⟨fun N hN i j hij ↦ ?_, fun N hN hne ↦ ?_⟩
  · have h0 := (Combinatorics.FerrersBoard.mem_supportedMatrices.mp (hC.1 hN)) i j hij
    exact e.symm.injective (by simpa [Matrix.map_apply] using h0)
  · have hNne : N.map e.symm ≠ 0 := fun h0 ↦ hne <| Matrix.ext fun i j ↦ by
      have hij := congr_fun (congr_fun h0 i) j
      exact e.symm.injective (by simpa [Matrix.map_apply] using hij)
    have hrank : (N.map e.symm).rank = N.rank := Matrix.rank_map N e.symm.toRingHom
    rw [← hrank]
    exact hC.2 (N.map e.symm) hN hNne

/-- Transport of `IsOptimalFerrersRankSpace` along a field isomorphism `e : F₁ ≃+* F₂`. -/
theorem IsOptimalFerrersRankSpace.map_ringEquiv {F₁ F₂ : Type*} [Field F₁] [Field F₂]
    (e : F₁ ≃+* F₂) {n m d : ℕ} {B : Combinatorics.FerrersBoard n m}
    {C : Submodule F₁ (Matrix (Fin n) (Fin m) F₁)} (hC : IsOptimalFerrersRankSpace F₁ B d C) :
    IsOptimalFerrersRankSpace F₂ B d (mapMatrixSubmodule e C) :=
  ⟨hC.1.map_ringEquiv e, (finrank_mapMatrixSubmodule e C).trans hC.2⟩

/-- Invariance of `EtzionSilbersteinConjectureAt` under field isomorphisms `e : F₁ ≃+* F₂`. -/
theorem etzionSilbersteinConjectureAt_congr_ringEquiv {F₁ F₂ : Type*} [Field F₁] [Field F₂]
    (e : F₁ ≃+* F₂) {n m d : ℕ} {B : Combinatorics.FerrersBoard n m} :
    EtzionSilbersteinConjectureAt F₁ B d ↔ EtzionSilbersteinConjectureAt F₂ B d :=
  ⟨fun ⟨_, hC⟩ ↦ ⟨_, IsOptimalFerrersRankSpace.map_ringEquiv e hC⟩,
    fun ⟨_, hC⟩ ↦ ⟨_, IsOptimalFerrersRankSpace.map_ringEquiv e.symm hC⟩⟩

/-- **Etzion–Silberstein Dimension Bound** (Etzion–Silberstein 2009, Theorem 1): over any field
`F`, for every Ferrers board `B`, integer `1 ≤ d`, and `[B, d]`-space `C ≤ M_{n × m}(F)`,
`Module.finrank F C ≤ B.etzionSilbersteinBound d`. -/
theorem finrank_le_etzionSilbersteinBound {F : Type*} [Field F] {n m d : ℕ}
    {B : Combinatorics.FerrersBoard n m} {C : Submodule F (Matrix (Fin n) (Fin m) F)} (hd : 1 ≤ d)
    (hC : IsFerrersRankSpace F B d C) :
    Module.finrank F C ≤ B.etzionSilbersteinBound d := by
  rw [isFerrersRankSpace_iff] at hC
  rw [B.le_etzionSilbersteinBound_iff hd]
  intro j hj
  rw [← B.card_kappaCells_eq_kappaAt]
  let res : C →ₗ[F] (B.kappaCells d j → F) :=
    { toFun M p := M.val p.val.1 p.val.2, map_add' _ _ := rfl, map_smul' _ _ := rfl }
  have hinj : Function.Injective res := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro M hker
    by_contra hMne
    have hM0 : M.val ≠ 0 := fun h0 ↦ hMne (Subtype.ext h0)
    have hsupp : ∀ i t, (i, t) ∉ B → M.val i t = 0 :=
      Combinatorics.FerrersBoard.mem_supportedMatrices.mp (hC.1 M.property)
    have hdrank : d ≤ M.val.rank := hC.2 M.val M.property hM0
    let Mtop : Matrix (Fin n) (Fin m) F := Matrix.of fun i t ↦ if i.val < j then M.val i t else 0
    let Mright : Matrix (Fin n) (Fin m) F := Matrix.of fun i t ↦ if i.val < j then 0 else M.val i t
    have hsplit : M.val = Mtop + Mright := by
      ext i t
      simp only [Mtop, Mright, Matrix.add_apply, Matrix.of_apply]
      split_ifs <;> simp
    let Stop : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ i.val < j
    have htop_supp : Function.support Mtop.row ⊆ (Stop : Set (Fin n)) := by
      intro i hi
      rw [Function.mem_support] at hi
      refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩)
      by_contra hge
      apply hi
      ext t
      simp [Mtop, hge]
    have htop_card : Stop.card ≤ j := by
      have hinj_top : Function.Injective
          (fun x : Stop ↦ (⟨x.val.val, (Finset.mem_filter.mp x.property).2⟩ : Fin j)) := by
        intro x₁ x₂ h
        dsimp only at h
        have hval : x₁.val.val = x₂.val.val := congrArg (Fin.val (n := j)) h
        exact Subtype.ext (Fin.ext hval)
      simpa only [Fintype.card_coe, Fintype.card_fin] using Fintype.card_le_of_injective _ hinj_top
    have htop_rank : Mtop.rank ≤ j :=
      (Matrix.rank_le_card_of_support_subset Mtop Stop htop_supp).trans htop_card
    let Sright : Finset (Fin m) := Finset.univ.filter fun t : Fin m ↦ m + 1 + j ≤ t.val + d
    have hright_supp : Function.support Mrightᵀ.row ⊆ (Sright : Set (Fin m)) := by
      intro t ht
      rw [Function.mem_support] at ht
      refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ t, ?_⟩)
      by_contra hlt
      have hlt' : t.val + d < m + 1 + j := Nat.lt_of_not_ge hlt
      apply ht
      ext i
      simp only [Matrix.row_apply, Matrix.transpose_apply, Mright, Matrix.of_apply, Pi.zero_apply]
      split_ifs with hij
      · rfl
      · by_cases hpB : (i, t) ∈ B
        · have hpK : (i, t) ∈ B.kappaCells d j :=
            Combinatorics.FerrersBoard.mem_kappaCells.mpr ⟨hpB, Nat.le_of_not_lt hij, hlt'⟩
          exact congrFun hker ⟨(i, t), hpK⟩
        · exact hsupp i t hpB
    have hright_card : Sright.card ≤ d - 1 - j := by
      have hinj_right : Function.Injective
          (fun x : Sright ↦
            (⟨m - 1 - x.val.val, by
              have h1 := x.val.isLt
              have h2 := (Finset.mem_filter.mp x.property).2
              omega⟩ : Fin (d - 1 - j))) := by
        intro x₁ x₂ h
        dsimp only at h
        have hval : m - 1 - x₁.val.val = m - 1 - x₂.val.val := congrArg Fin.val h
        have h1 := x₁.val.isLt
        have h2 := x₂.val.isLt
        exact Subtype.ext (Fin.ext (by omega))
      simpa only [Fintype.card_coe, Fintype.card_fin] using
        Fintype.card_le_of_injective _ hinj_right
    have hright_rank : Mright.rank ≤ d - 1 - j := by
      rw [← Matrix.rank_transpose]
      exact (Matrix.rank_le_card_of_support_subset Mrightᵀ Sright hright_supp).trans hright_card
    have hsum_rank : M.val.rank ≤ j + (d - 1 - j) := by
      rw [hsplit]
      exact (Matrix.rank_add_le Mtop Mright).trans (Nat.add_le_add htop_rank hright_rank)
    omega
  calc Module.finrank F C
      = Module.finrank F (LinearMap.range res) := (LinearMap.finrank_range_of_inj hinj).symm
    _ ≤ Module.finrank F (B.kappaCells d j → F) := Submodule.finrank_le _
    _ = (B.kappaCells d j).card := by
        rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe]

end FieldTheory

/-! ### Section 4: The Etzion–Silberstein conjecture, base cases, and failure over `ℝ` -/

section ConjectureAndWitnesses

/-- **Etzion–Silberstein Conjecture for Ferrers Boards** (Etzion–Silberstein 2009, Conjecture 1):
for every prime `p`, positive exponent `0 < e`, proper `n × m` Ferrers diagram `B`, and integer
`1 ≤ d ≤ min n m`, there exists an optimal `[B, d]`-space over `GaloisField p e` of dimension
`B.etzionSilbersteinBound d`. -/
def EtzionSilbersteinBoardConjecture : Prop :=
  ∀ (p e : ℕ) [Fact p.Prime], 0 < e →
    ∀ {n m d : ℕ} (B : Combinatorics.FerrersBoard n m) [B.IsProper],
      1 ≤ d → d ≤ min n m → EtzionSilbersteinConjectureAt (GaloisField p e) B d

/-- Definitional unfolding of `RankMetric.EtzionSilbersteinBoardConjecture`. -/
theorem etzionSilbersteinBoardConjecture_def :
    EtzionSilbersteinBoardConjecture ↔
      ∀ (p e : ℕ) [Fact p.Prime], 0 < e →
        ∀ {n m d : ℕ} (B : Combinatorics.FerrersBoard n m) [B.IsProper],
          1 ≤ d → d ≤ min n m → EtzionSilbersteinConjectureAt (GaloisField p e) B d := Iff.rfl

/-- Conditional universe-polymorphic application of `EtzionSilbersteinBoardConjecture` to any
finite field `F`. -/
theorem EtzionSilbersteinBoardConjecture.for_finite (h : EtzionSilbersteinBoardConjecture)
    (F : Type*) [Field F] [Finite F] {n m d : ℕ}
    (B : Combinatorics.FerrersBoard n m) [B.IsProper] (hd : 1 ≤ d) (hmin : d ≤ min n m) :
    EtzionSilbersteinConjectureAt F B d := by
  let _ : Fintype F := Fintype.ofFinite F
  obtain ⟨p, _⟩ := CharP.exists F
  obtain ⟨e, hp, hcard⟩ := FiniteField.card F p
  have : Fact p.Prime := ⟨hp⟩
  let _ : Fintype (GaloisField p e) := Fintype.ofFinite (GaloisField p e)
  have hcardG : Fintype.card (GaloisField p e) = p ^ (e : ℕ) := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p e e.ne_zero]
  let φ : F ≃+* GaloisField p e := FiniteField.ringEquivOfCardEq (hcard.trans hcardG.symm)
  exact (etzionSilbersteinConjectureAt_congr_ringEquiv φ).mpr (h p e e.pos B hd hmin)

/-- Equivalence between `EtzionSilbersteinBoardConjecture` (stated on `GaloisField p e`) and
universal validity over all finite fields `F : Type`. -/
theorem etzionSilbersteinBoardConjecture_iff_forall_fintype :
    EtzionSilbersteinBoardConjecture ↔
      ∀ (F : Type) [Field F] [Fintype F] {n m d : ℕ}
        (B : Combinatorics.FerrersBoard n m) [B.IsProper],
        1 ≤ d → d ≤ min n m → EtzionSilbersteinConjectureAt F B d := by
  refine ⟨fun h F _ _ _ _ _ B _ hd hmin ↦ h.for_finite F B hd hmin, ?_⟩
  intro h p e _ _ _ _ _ B _ hd hmin
  let _ : Fintype (GaloisField p e) := Fintype.ofFinite (GaloisField p e)
  exact h (GaloisField p e) B hd hmin

/-- Unconditional base case `d = 1`: over any field `F`, `B.supportedMatrices F` is an optimal
`[B, 1]`-space. -/
theorem etzionSilbersteinConjectureAt_one (F : Type*) [Field F] {n m : ℕ}
    (B : Combinatorics.FerrersBoard n m) :
    EtzionSilbersteinConjectureAt F B 1 :=
  ⟨B.supportedMatrices F, isFerrersRankSpace_supportedMatrices_one F B,
    (B.finrank_supportedMatrices F).trans B.etzionSilbersteinBound_one.symm⟩

/-- Unconditional base case `κ(B, d) = 0`: over any field `F`, `⊥` is an optimal `[B, d]`-space
whenever `B.etzionSilbersteinBound d = 0`. -/
theorem etzionSilbersteinConjectureAt_of_etzionSilbersteinBound_eq_zero (F : Type*) [Field F]
    {n m d : ℕ} {B : Combinatorics.FerrersBoard n m} (h : B.etzionSilbersteinBound d = 0) :
    EtzionSilbersteinConjectureAt F B d :=
  ⟨⊥, isFerrersRankSpace_bot F B d, (finrank_bot F (Matrix (Fin n) (Fin m) F)).trans h.symm⟩

/-- Explicit `2`-dimensional optimal `[full 2 2, 2]`-space over `ZMod 2`. -/
theorem etzionSilbersteinConjectureAt_zmod_two_full_two :
    EtzionSilbersteinConjectureAt (ZMod 2) (Combinatorics.FerrersBoard.full 2 2) 2 := by
  let A₀ : Matrix (Fin 2) (Fin 2) (ZMod 2) := 1
  let A₁ : Matrix (Fin 2) (Fin 2) (ZMod 2) :=
    Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 0 else 1
  let C : Submodule (ZMod 2) (Matrix (Fin 2) (Fin 2) (ZMod 2)) :=
    Submodule.span (ZMod 2) {A₀, A₁}
  refine ⟨C, ?_, ?_⟩
  · rw [isFerrersRankSpace_iff]
    refine ⟨fun _ _ _ _ hmem ↦ False.elim (hmem (Combinatorics.FerrersBoard.mem_full 2 2 _)), ?_⟩
    intro M hM hne
    rw [Submodule.mem_span_pair] at hM
    obtain ⟨a, b, rfl⟩ := hM
    have hdet : (a • A₀ + b • A₁).det ≠ 0 := by
      fin_cases a <;> fin_cases b
      · exact False.elim (hne (by ext i j; fin_cases i <;> fin_cases j <;> decide))
      · decide
      · decide
      · decide
    have hrank : (a • A₀ + b • A₁).rank = 2 := by
      simpa using Matrix.rank_of_det_ne_zero hdet
    omega
  · rw [Combinatorics.FerrersBoard.etzionSilbersteinBound_full (by omega) (by omega)]
    have hli : LinearIndependent (ZMod 2) ![A₀, A₁] := by
      rw [Fintype.linearIndependent_iff]
      intro g hg i
      have h00 := congr_fun (congr_fun hg 0) 0
      have h01 := congr_fun (congr_fun hg 0) 1
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.add_apply,
        Matrix.smul_apply, Matrix.zero_apply, A₀, A₁, Matrix.one_apply, Matrix.of_apply,
        smul_eq_mul] at h00 h01
      fin_cases i
      · simpa using h00
      · simpa using h01
    have hrange : Set.range ![A₀, A₁] = {A₀, A₁} := by
      ext X
      simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Set.mem_insert_iff, Set.mem_singleton_iff, eq_comm]
    change Module.finrank (ZMod 2) (Submodule.span (ZMod 2) {A₀, A₁}) = _
    rw [← hrange, finrank_span_eq_card hli, Fintype.card_fin]
    decide

private theorem isUnit_of_rank_eq_three {M : Matrix (Fin 3) (Fin 3) ℝ} (hr : M.rank = 3) :
    IsUnit M := by
  have hr' : M.rank = Fintype.card (Fin 3) := by rw [Fintype.card_fin]; exact hr
  have hsurj : Function.Surjective M.mulVecLin :=
    Matrix.mulVec_surjective_iff_rank_eq_card.mpr hr'
  have hinj : Function.Injective M.mulVec :=
    LinearMap.injective_iff_surjective.mpr hsurj
  exact Matrix.mulVec_injective_iff_isUnit.mp hinj

/-- Over `ℝ`, every `[full 3 3, 3]`-space has `ℝ`-dimension at most `1` (since any `2`-dimensional
subspace of `M_3(ℝ)` contains a nonzero singular matrix via real roots of degree-`3` characteristic
polynomials). -/
theorem finrank_le_one_of_isFerrersRankSpace_real_full_three
    {C : Submodule ℝ (Matrix (Fin 3) (Fin 3) ℝ)}
    (hC : IsFerrersRankSpace ℝ (Combinatorics.FerrersBoard.full 3 3) 3 C) :
    Module.finrank ℝ C ≤ 1 := by
  rw [isFerrersRankSpace_iff] at hC
  by_contra hgt
  have h2 : 2 ≤ Module.finrank ℝ C := by omega
  let b := Module.finBasis ℝ C
  let i₀ : Fin (Module.finrank ℝ C) := ⟨0, by omega⟩
  let i₁ : Fin (Module.finrank ℝ C) := ⟨1, by omega⟩
  let A : Matrix (Fin 3) (Fin 3) ℝ := (b i₀).val
  let N : Matrix (Fin 3) (Fin 3) ℝ := (b i₁).val
  have hA_ne : A ≠ 0 := fun h0 ↦ b.ne_zero i₀ (Subtype.ext h0)
  have hA_rank : A.rank = 3 := by
    have hge := hC.2 A (b i₀).property hA_ne
    have hle := Matrix.rank_le_width A
    omega
  obtain ⟨u, hu⟩ := isUnit_of_rank_eq_three hA_rank
  let M : Matrix (Fin 3) (Fin 3) ℝ := (↑u⁻¹ : Matrix (Fin 3) (Fin 3) ℝ) * N
  have hodd : Odd M.charpoly.natDegree := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
    exact ⟨1, rfl⟩
  obtain ⟨t, ht⟩ := IsRealClosed.exists_isRoot_of_odd_natDegree hodd
  have hdetM : (Matrix.scalar (Fin 3) t - M).det = 0 := by
    rw [← Matrix.eval_charpoly]
    exact ht
  let dSub : C := t • b i₀ - b i₁
  have hdSub_ne : dSub ≠ 0 := by
    intro h0
    have hrepr := congr_fun (congrArg (fun x ↦ (b.repr x : Fin _ → ℝ)) h0) i₁
    have hne01 : i₀ ≠ i₁ := by
      intro heq
      have hval : (0 : ℕ) = 1 := congrArg Fin.val heq
      omega
    simp only [dSub, map_sub, map_smul, map_zero, FunLike.coe_sub, FunLike.coe_smul,
      FunLike.coe_zero, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, b.repr_self,
      Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne01.symm, smul_zero, zero_sub,
      neg_eq_zero] at hrepr
    exact one_ne_zero hrepr
  have hD_ne : dSub.val ≠ 0 := fun h0 ↦ hdSub_ne (Subtype.ext h0)
  have hD_eq : dSub.val = (↑u : Matrix (Fin 3) (Fin 3) ℝ) * (Matrix.scalar (Fin 3) t - M) := by
    have hscalar : (↑u : Matrix (Fin 3) (Fin 3) ℝ) * Matrix.scalar (Fin 3) t = t • A := by
      ext r s
      simp [Matrix.scalar_apply, hu, mul_comm]
    have hmulM : (↑u : Matrix (Fin 3) (Fin 3) ℝ) * M = N := by
      dsimp only [M]; rw [← mul_assoc, Units.mul_inv, one_mul]
    change t • A - N = _
    rw [mul_sub, hscalar, hmulM]
  have hD_det : dSub.val.det = 0 := by rw [hD_eq, Matrix.det_mul, hdetM, mul_zero]
  have hD_rank : dSub.val.rank = 3 := by
    have hge := hC.2 dSub.val dSub.property hD_ne
    have hle := Matrix.rank_le_width dSub.val
    omega
  have hD_unit : IsUnit dSub.val.det :=
    (Matrix.isUnit_iff_isUnit_det dSub.val).mp (isUnit_of_rank_eq_three hD_rank)
  exact isUnit_iff_ne_zero.mp hD_unit hD_det

/-- **Failure of the Etzion–Silberstein Conjecture over `ℝ`** (Gorla–Ravagnani 2017): over `ℝ`,
`(FerrersBoard.full 3 3).etzionSilbersteinBound 3 = 3`, yet no optimal `[full 3 3, 3]`-space
exists over `ℝ`, showing the necessity of the finite-field hypothesis. -/
theorem not_etzionSilbersteinConjectureAt_real_full_three :
    ¬ EtzionSilbersteinConjectureAt ℝ (Combinatorics.FerrersBoard.full 3 3) 3 := by
  rintro ⟨C, hC, hdim⟩
  have hle : Module.finrank ℝ C ≤ 1 := finrank_le_one_of_isFerrersRankSpace_real_full_three hC
  have hbound : (Combinatorics.FerrersBoard.full 3 3).etzionSilbersteinBound 3 = 3 := by
    rw [Combinatorics.FerrersBoard.etzionSilbersteinBound_full (by omega) (by omega)]
    decide
  omega

end ConjectureAndWitnesses

end RankMetric
