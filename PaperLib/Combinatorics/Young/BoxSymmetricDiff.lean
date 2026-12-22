/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.AlgebraicGeometry.FlagVarieties.GrassmannianCell
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.Finset.SymmDiff
public import TauCeti.Combinatorics.Young.Addable
public import TauCeti.Combinatorics.Young.Diagram

import PaperLib.Combinatorics.Young.RowLens
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases

/-!
# Symmetric Differences, Box-Lattice Distances, and Rectangular Distance Sums

This module develops the symmetric-difference geometry and combinatorics of Young diagrams
fitting inside rectangular bounding boxes `YoungDiagram.BoxDiagram a b`:

- **Symmetric difference cardinality (`YoungDiagram.symmDiffCard`)**:
  basic properties (`symmDiffCard_self`, `symmDiffCard_comm`, `symmDiffCard_transpose`,
  `symmDiffCard_add_two_mul_inter`, `symmDiffCard_triangle`), addable-cell unit step, row-length
  and column-length absolute-difference formulas, top-row stripping
  (`symmDiffCard_eq_add_dropRows_one`), and the concrete `(6, 5, 2, 2, 1)` vs `(4, 4, 4, 3)`
  benchmark (`symmDiffCard_sixFiveTwoTwoOne_fourFourFourThree = 7`).
- **Hasse diagram of `BoxDiagram a b`**:
  bounds `BoxDiagram.boxBot`, `BoxDiagram.transpose`, the covering
  relation `BoxDiagram.covBy_iff`, connectivity `preconnected_hasse_boxDiagram` and
  `connected_hasse_boxDiagram`, and the exact Hasse-metric identification
  `dist_hasse_boxDiagram : (hasse (BoxDiagram a b)).dist lam mu = lam.1.symmDiffCard mu.1`.
- **Total symmetric difference sums (`YoungDiagram.symmDiffSum`, `YoungDiagram.symmDiffSumDiag`)**:
  conjugate/transpose symmetry (`symmDiffSum_transpose`), boundary evaluations, monotonicity, the
  inclusion–exclusion recurrence (`symmDiffSum_add_rec` and `symmDiffSum_rec`), and exact `n = 4`
  witnesses (`symmDiffSumDiag_one_three = 20`, `symmDiffSumDiag_two_two = 56`,
  `symmDiffSumDiag_three_one = 20`).

## Main declarations

- `YoungDiagram.symmDiffCard`, `YoungDiagram.symmDiffCard_def`, `YoungDiagram.symmDiffCard_self`,
  `YoungDiagram.symmDiffCard_comm`, `YoungDiagram.symmDiffCard_transpose`,
  `YoungDiagram.symmDiffCard_add_two_mul_inter`,
  `YoungDiagram.symmDiffCard_eq_add_sub_two_mul_inter`, `YoungDiagram.symmDiffCard_of_le`,
  `YoungDiagram.symmDiffCard_triangle`, `YoungDiagram.symmDiffCard_addCell_of_isAddable`,
  `YoungDiagram.symmDiffCard_eq_sum_range_rowLen_abs`,
  `YoungDiagram.symmDiffCard_eq_sum_range_colLen_abs`,
  `YoungDiagram.symmDiffCard_eq_add_dropRows_one`.
- `YoungDiagram.BoxDiagram.boxBot`, `YoungDiagram.BoxDiagram.instNonempty`,
  `YoungDiagram.BoxDiagram.transpose`, `YoungDiagram.BoxDiagram.transpose_transpose`,
  `YoungDiagram.BoxDiagram.le_iff_forall_rowLen_le`, `YoungDiagram.BoxDiagram.covBy_iff`,
  `YoungDiagram.preconnected_hasse_boxDiagram`, `YoungDiagram.connected_hasse_boxDiagram`,
  `YoungDiagram.dist_hasse_boxDiagram`, `YoungDiagram.edist_hasse_boxDiagram`.
- `YoungDiagram.symmDiffSum`, `YoungDiagram.symmDiffSum_def`, `YoungDiagram.symmDiffSumDiag`,
  `YoungDiagram.symmDiffSumDiag_def`, `YoungDiagram.symmDiffSum_comm`,
  `YoungDiagram.symmDiffSum_transpose`, `YoungDiagram.symmDiffSum_zero_fst`,
  `YoungDiagram.symmDiffSum_zero_snd`, `YoungDiagram.symmDiffSumDiag_zero_left`,
  `YoungDiagram.symmDiffSumDiag_zero_right`, `YoungDiagram.symmDiffSum_mono_right`,
  `YoungDiagram.symmDiffSum_mono_left_snd`, `YoungDiagram.symmDiffSum_add_rec`,
  `YoungDiagram.symmDiffSum_rec`.
- `YoungDiagram.symmDiffCard_sixFiveTwoTwoOne_fourFourFourThree`,
  `YoungDiagram.symmDiffSumDiag_one_one`, `YoungDiagram.symmDiffSumDiag_one_three`,
  `YoungDiagram.symmDiffSumDiag_two_two`, `YoungDiagram.symmDiffSumDiag_three_one`.

## References

* Rebecca Bourn, William Q. Erickson, *Palindromicity of the numerator of a statistical
  generating function*, arXiv:2307.02652 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped symmDiff Finset

namespace YoungDiagram

/-! ### Symmetric difference cardinality on Young diagrams -/

/-- Number of cells in the symmetric difference `lam.cells ∆ mu.cells` of two Young diagrams. -/
def symmDiffCard (lam mu : YoungDiagram) : ℕ :=
  (lam.cells ∆ mu.cells).card

/-- Definitional unfolding of `YoungDiagram.symmDiffCard`. -/
theorem symmDiffCard_def (lam mu : YoungDiagram) :
    lam.symmDiffCard mu = (lam.cells ∆ mu.cells).card := (rfl)

/-- Every Young diagram has zero symmetric difference with itself. -/
@[simp]
theorem symmDiffCard_self (lam : YoungDiagram) : lam.symmDiffCard lam = 0 := by
  simp [symmDiffCard_def]

/-- Symmetric difference cardinality is symmetric in the two Young diagrams. -/
theorem symmDiffCard_comm (lam mu : YoungDiagram) :
    lam.symmDiffCard mu = mu.symmDiffCard lam := by
  simp [symmDiffCard_def, _root_.symmDiff_comm]

/-- Symmetric difference with the empty Young diagram `⊥` on the left equals `mu.card`. -/
@[simp]
theorem symmDiffCard_bot_left (mu : YoungDiagram) :
    (⊥ : YoungDiagram).symmDiffCard mu = mu.card := by
  have h : (∅ : Finset (ℕ × ℕ)) ∆ mu.cells = mu.cells := by
    ext c; simp [Finset.mem_symmDiff]
  simp [symmDiffCard_def, YoungDiagram.card, h]

/-- Symmetric difference with the empty Young diagram `⊥` on the right equals `lam.card`. -/
@[simp]
theorem symmDiffCard_bot_right (lam : YoungDiagram) :
    lam.symmDiffCard (⊥ : YoungDiagram) = lam.card := by
  have h : lam.cells ∆ (∅ : Finset (ℕ × ℕ)) = lam.cells := by
    ext c; simp [Finset.mem_symmDiff]
  simp [symmDiffCard_def, YoungDiagram.card, h]

/-- Symmetric difference cardinality vanishes iff the two Young diagrams are equal. -/
@[simp]
theorem symmDiffCard_eq_zero_iff {lam mu : YoungDiagram} :
    lam.symmDiffCard mu = 0 ↔ lam = mu := by
  simp [symmDiffCard_def, YoungDiagram.ext_iff]

/-- Symmetric difference cardinality is positive iff the two Young diagrams are distinct. -/
theorem symmDiffCard_pos_iff {lam mu : YoungDiagram} :
    0 < lam.symmDiffCard mu ↔ lam ≠ mu := by
  rw [Nat.pos_iff_ne_zero, ne_eq, symmDiffCard_eq_zero_iff]

/-- Reflecting both diagrams across the main diagonal preserves symmetric difference size. -/
@[simp]
theorem symmDiffCard_transpose (lam mu : YoungDiagram) :
    lam.transpose.symmDiffCard mu.transpose = lam.symmDiffCard mu := by
  rw [symmDiffCard_def, symmDiffCard_def]
  refine Finset.card_bij (fun c _ ↦ c.swap) (fun c hc ↦ ?_) (fun c₁ _ c₂ _ h ↦ ?_)
    (fun c hc ↦ ?_)
  · simp only [Finset.mem_symmDiff, mem_cells, mem_transpose] at hc ⊢
    exact hc
  · exact Prod.swap_inj.mp h
  · refine ⟨c.swap, ?_, Prod.swap_swap c⟩
    simp only [Finset.mem_symmDiff, mem_cells, mem_transpose, Prod.swap_swap] at hc ⊢
    exact hc

/-- Inclusion–exclusion relation between symmetric difference and intersection sizes. -/
theorem symmDiffCard_add_two_mul_inter (lam mu : YoungDiagram) :
    lam.symmDiffCard mu + 2 * (lam.cells ∩ mu.cells).card = lam.card + mu.card := by
  rw [symmDiffCard_def, Finset.symmDiff_def]
  have hdisj : Disjoint (lam.cells \ mu.cells) (mu.cells \ lam.cells) :=
    Finset.disjoint_left.mpr fun _ h1 h2 ↦ (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
  have hcard : (lam.cells \ mu.cells ∪ mu.cells \ lam.cells).card =
      (lam.cells \ mu.cells).card + (mu.cells \ lam.cells).card :=
    Finset.card_union_of_disjoint hdisj
  have h1 := Finset.card_sdiff_add_card_inter lam.cells mu.cells
  have h2 := Finset.card_sdiff_add_card_inter mu.cells lam.cells
  rw [Finset.inter_comm] at h2
  change _ + 2 * (lam.cells ∩ mu.cells).card = lam.cells.card + mu.cells.card
  omega

/-- Symmetric difference size in terms of diagram cardinalities and their intersection size. -/
theorem symmDiffCard_eq_add_sub_two_mul_inter (lam mu : YoungDiagram) :
    lam.symmDiffCard mu = lam.card + mu.card - 2 * (lam.cells ∩ mu.cells).card := by
  have h := symmDiffCard_add_two_mul_inter lam mu
  omega

/-- When `lam ≤ mu`, `lam.symmDiffCard mu` equals `mu.card - lam.card`. -/
theorem symmDiffCard_of_le {lam mu : YoungDiagram} (h : lam ≤ mu) :
    lam.symmDiffCard mu = mu.card - lam.card := by
  have hinter : lam.cells ∩ mu.cells = lam.cells :=
    Finset.inter_eq_left.mpr h
  have hcard := symmDiffCard_add_two_mul_inter lam mu
  rw [hinter] at hcard
  change _ + 2 * lam.card = lam.card + mu.card at hcard
  omega

/-- Triangle inequality for `YoungDiagram.symmDiffCard`. -/
theorem symmDiffCard_triangle (lam nu mu : YoungDiagram) :
    lam.symmDiffCard mu ≤ lam.symmDiffCard nu + nu.symmDiffCard mu := by
  rw [symmDiffCard_def, symmDiffCard_def, symmDiffCard_def]
  have hsub : lam.cells ∆ mu.cells ⊆ (lam.cells ∆ nu.cells) ∪ (nu.cells ∆ mu.cells) := by
    intro c hc
    simp only [Finset.mem_symmDiff, Finset.mem_union] at hc ⊢
    by_cases hnu : c ∈ nu.cells
    · rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inr (Or.inl ⟨hnu, h2⟩)
      · exact Or.inl (Or.inr ⟨hnu, h2⟩)
    · rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl (Or.inl ⟨h1, hnu⟩)
      · exact Or.inr (Or.inr ⟨h1, hnu⟩)
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

/-- Adding a single addable cell changes a diagram by symmetric difference cardinality `1`. -/
@[simp]
theorem symmDiffCard_addCell_of_isAddable {lam : YoungDiagram} {c : ℕ × ℕ} (hc : lam.IsAddable c) :
    lam.symmDiffCard (lam.addCell c) = 1 := by
  rw [symmDiffCard_of_le (le_addCell lam c), hc.card_addCell]
  omega

private theorem card_symmDiff_range (a b : ℕ) :
    (Finset.range a ∆ Finset.range b).card = Int.natAbs ((a : ℤ) - b) := by
  have hinter : Finset.range a ∩ Finset.range b = Finset.range (min a b) := by
    ext j; simp [lt_min_iff]
  have hdisj : Disjoint (Finset.range a \ Finset.range b) (Finset.range b \ Finset.range a) :=
    Finset.disjoint_left.mpr fun _ h1 h2 ↦ (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
  have hsum : (Finset.range a ∆ Finset.range b).card + 2 * (Finset.range a ∩ Finset.range b).card =
      a + b := by
    rw [Finset.symmDiff_def, Finset.card_union_of_disjoint hdisj]
    have h1 := Finset.card_sdiff_add_card_inter (Finset.range a) (Finset.range b)
    have h2 := Finset.card_sdiff_add_card_inter (Finset.range b) (Finset.range a)
    rw [Finset.inter_comm] at h2
    simp only [Finset.card_range] at h1 h2
    omega
  rw [hinter, Finset.card_range] at hsum
  omega

/-- Row-wise formula for `symmDiffCard`: for any `N ≥ max (lam.colLen 0) (mu.colLen 0)`,
`lam.symmDiffCard mu = ∑ i ∈ Finset.range N, |lam.rowLen i - mu.rowLen i|`. -/
theorem symmDiffCard_eq_sum_range_rowLen_abs {lam mu : YoungDiagram} {N : ℕ}
    (hlam : lam.colLen 0 ≤ N) (hmu : mu.colLen 0 ≤ N) :
    lam.symmDiffCard mu =
      ∑ i ∈ Finset.range N, Int.natAbs ((lam.rowLen i : ℤ) - mu.rowLen i) := by
  rw [symmDiffCard_def]
  have hmaps : ∀ c ∈ lam.cells ∆ mu.cells, c.1 ∈ Finset.range N := by
    intro c hc
    simp only [Finset.mem_symmDiff, mem_cells] at hc
    rw [Finset.mem_range]
    rcases hc with ⟨hc1, _⟩ | ⟨hc2, _⟩
    · exact (lt_of_lt_of_le (mem_iff_lt_colLen.mp hc1)
        (lam.colLen_anti 0 c.2 c.2.zero_le)).trans_le hlam
    · exact (lt_of_lt_of_le (mem_iff_lt_colLen.mp hc2)
        (mu.colLen_anti 0 c.2 c.2.zero_le)).trans_le hmu
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← card_symmDiff_range (lam.rowLen i) (mu.rowLen i)]
  refine Finset.card_bij (fun c _ ↦ c.2) (fun c hc ↦ ?_) (fun c₁ hc₁ c₂ hc₂ h ↦ ?_)
    (fun j hj ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_symmDiff, mem_cells] at hc
    simp only [Finset.mem_symmDiff, Finset.mem_range, ← mem_iff_lt_rowLen]
    rcases c with ⟨c1, c2⟩
    rcases hc with ⟨hcell, hi⟩
    dsimp only at hi
    subst hi
    exact hcell
  · simp only [Finset.mem_filter] at hc₁ hc₂
    exact Prod.ext (hc₁.2.trans hc₂.2.symm) h
  · refine ⟨(i, j), ?_, rfl⟩
    simp only [Finset.mem_symmDiff, Finset.mem_range, ← mem_iff_lt_rowLen] at hj
    rw [Finset.mem_filter, Finset.mem_symmDiff, mem_cells, mem_cells]
    exact ⟨hj, rfl⟩

/-- Column-wise formula for `symmDiffCard`: for any `M ≥ max (lam.rowLen 0) (mu.rowLen 0)`,
`lam.symmDiffCard mu = ∑ j ∈ Finset.range M, |lam.colLen j - mu.colLen j|`. -/
theorem symmDiffCard_eq_sum_range_colLen_abs {lam mu : YoungDiagram} {M : ℕ}
    (hlam : lam.rowLen 0 ≤ M) (hmu : mu.rowLen 0 ≤ M) :
    lam.symmDiffCard mu =
      ∑ j ∈ Finset.range M, Int.natAbs ((lam.colLen j : ℤ) - mu.colLen j) := by
  rw [← symmDiffCard_transpose]
  have hlam' : lam.transpose.colLen 0 ≤ M := by rwa [colLen_transpose]
  have hmu' : mu.transpose.colLen 0 ≤ M := by rwa [colLen_transpose]
  rw [symmDiffCard_eq_sum_range_rowLen_abs hlam' hmu']
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [rowLen_transpose, rowLen_transpose]

/-- Splitting off row `0` decomposes `lam.symmDiffCard mu` into the top-row length difference plus
the symmetric difference size of `lam.dropRows 1` and `mu.dropRows 1`. -/
theorem symmDiffCard_eq_add_dropRows_one (lam mu : YoungDiagram) :
    lam.symmDiffCard mu =
      Int.natAbs ((lam.rowLen 0 : ℤ) - mu.rowLen 0) +
        (lam.dropRows 1).symmDiffCard (mu.dropRows 1) := by
  let N := max (lam.colLen 0) (mu.colLen 0) + 1
  have hNlam : lam.colLen 0 ≤ N := (le_max_left _ _).trans (Nat.le_succ _)
  have hNmu : mu.colLen 0 ≤ N := (le_max_right _ _).trans (Nat.le_succ _)
  have hNe_lam : (lam.dropRows 1).colLen 0 ≤ N - 1 := by
    rw [colLen_dropRows]; omega
  have hNe_mu : (mu.dropRows 1).colLen 0 ≤ N - 1 := by
    rw [colLen_dropRows]; omega
  rw [symmDiffCard_eq_sum_range_rowLen_abs hNlam hNmu,
    symmDiffCard_eq_sum_range_rowLen_abs hNe_lam hNe_mu]
  have hsplit : N = 1 + (N - 1) := by omega
  conv_lhs => rw [hsplit, Finset.sum_range_add]
  simp only [Finset.sum_range_one]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [rowLen_dropRows, rowLen_dropRows]

/-! ### Box diagrams: bounds, transpose, covers, and Hasse distance -/

namespace BoxDiagram

/-- The empty diagram inside `BoxDiagram k m`. -/
def boxBot (k m : ℕ) : BoxDiagram k m :=
  ⟨⊥, fitsInBox_bot k m⟩

/-- Every `BoxDiagram k m` is inhabited by the empty diagram `boxBot k m`. -/
instance instNonempty (k m : ℕ) : Nonempty (BoxDiagram k m) :=
  ⟨boxBot k m⟩

/-- Definitional unfolding of `BoxDiagram.boxBot`. -/
theorem boxBot_def (k m : ℕ) : (boxBot k m).val = ⊥ := (rfl)

/-- Coercion of `BoxDiagram.boxBot` to `YoungDiagram` is `⊥`. -/
@[simp]
theorem coe_boxBot (k m : ℕ) : (boxBot k m).val = ⊥ := (rfl)

/-- `boxBot k m` lies below every element of `BoxDiagram k m`. -/
theorem boxBot_le {k m : ℕ} (lam : BoxDiagram k m) : boxBot k m ≤ lam :=
  show (⊥ : YoungDiagram) ≤ lam.val from bot_le

/-- Every element of `BoxDiagram k m` lies below `boxTop k m`. -/
theorem le_boxTop_val {k m : ℕ} (lam : BoxDiagram k m) : lam ≤ boxTop k m :=
  lam.le_boxTop

/-- Containment in `BoxDiagram k m` is pointwise row-length inequality. -/
theorem le_iff_forall_rowLen_le {k m : ℕ} {lam mu : BoxDiagram k m} :
    lam ≤ mu ↔ ∀ i, lam.val.rowLen i ≤ mu.val.rowLen i :=
  YoungDiagram.le_iff_forall_rowLen_le

/-- Reflection across the main diagonal sends `BoxDiagram k m` into `BoxDiagram m k`. -/
def transpose {k m : ℕ} (lam : BoxDiagram k m) : BoxDiagram m k :=
  ⟨lam.val.transpose, fitsInBox_iff.mpr
    ⟨by simpa only [colLen_transpose] using lam.rowLen_le 0,
     by simpa only [rowLen_transpose] using lam.colLen_zero_le⟩⟩

/-- Definitional unfolding of `BoxDiagram.transpose`. -/
theorem transpose_def {k m : ℕ} (lam : BoxDiagram k m) :
    lam.transpose.val = lam.val.transpose := (rfl)

/-- The underlying `YoungDiagram` of `lam.transpose` is `lam.1.transpose`. -/
@[simp]
theorem coe_transpose {k m : ℕ} (lam : BoxDiagram k m) :
    lam.transpose.val = lam.val.transpose := (rfl)

/-- Transposition on `BoxDiagram` is involutive. -/
@[simp]
theorem transpose_transpose {k m : ℕ} (lam : BoxDiagram k m) :
    lam.transpose.transpose = lam :=
  Subtype.ext lam.val.transpose_transpose

private lemma exists_addable_le_of_lt {k m : ℕ} {lam mu : BoxDiagram k m} (h : lam < mu) :
    ∃ c, lam.val.IsAddable c ∧ c ∈ (boxTop k m).val ∧ lam.val.addCell c ≤ mu.val := by
  have hne : (mu.val.cells \ lam.val.cells).Nonempty := by
    rw [Finset.sdiff_nonempty]
    intro hsub
    exact h.not_ge hsub
  obtain ⟨c, hc_mem, hc_min⟩ :=
    (mu.val.cells \ lam.val.cells).exists_min_image (fun x : ℕ × ℕ ↦ x.1 + x.2) hne
  have hc_mu : c ∈ mu.val := (Finset.mem_sdiff.mp hc_mem).1
  have hc_nlam : c ∉ lam.val := (Finset.mem_sdiff.mp hc_mem).2
  have hc_add : lam.val.IsAddable c := by
    refine (isAddable_def lam.val c).mpr ⟨hc_nlam, fun d hdc ↦ ?_⟩
    have hd_mu : d ∈ mu.val := mu.val.isLowerSet hdc.le hc_mu
    by_contra hd_nlam
    have hmin := hc_min d (Finset.mem_sdiff.mpr ⟨hd_mu, hd_nlam⟩)
    rcases Prod.lt_iff.mp hdc with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  have hc_box : c ∈ (boxTop k m).val := mu.le_boxTop hc_mu
  have hle : lam.val.addCell c ≤ mu.val := addCell_le_iff.mpr ⟨h.le, hc_mu⟩
  exact ⟨c, hc_add, hc_box, hle⟩

private lemma fitsInBox_addCell {k m : ℕ} {lam : BoxDiagram k m} {c : ℕ × ℕ}
    (hbox : c ∈ (boxTop k m).val) :
    (lam.val.addCell c).FitsInBox k m := by
  have hle : lam.val.addCell c ≤ (boxTop k m).val := addCell_le_iff.mpr ⟨lam.le_boxTop, hbox⟩
  exact fitsInBox_iff.mpr
    ⟨(YoungDiagram.colLen_le_of_le hle 0).trans (boxTop k m).colLen_zero_le,
     (YoungDiagram.rowLen_le_of_le hle 0).trans ((boxTop k m).rowLen_le 0)⟩

/-- Covering characterization in `BoxDiagram k m`: `lam ⋖ mu` iff `mu` is obtained from `lam` by
adding a single addable cell inside the `k × m` rectangle. -/
theorem covBy_iff {k m : ℕ} {lam mu : BoxDiagram k m} :
    lam ⋖ mu ↔ ∃ c, lam.val.IsAddable c ∧ c ∈ (boxTop k m).val ∧ mu.val = lam.val.addCell c := by
  constructor
  · intro hcov
    obtain ⟨c, hc_add, hc_box, hle⟩ := exists_addable_le_of_lt hcov.lt
    let nu : BoxDiagram k m := ⟨lam.val.addCell c, fitsInBox_addCell hc_box⟩
    have hlt : lam < nu :=
      lt_of_le_of_ne (show lam.val ≤ nu.val from le_addCell lam.val c) fun heq ↦ by
        have hcard := congrArg (fun x : BoxDiagram k m ↦ x.val.card) heq
        dsimp only [nu] at hcard
        rw [hc_add.card_addCell] at hcard
        omega
    have hnu_eq : nu = mu := (hcov.eq_or_eq hlt.le hle).resolve_left hlt.ne'
    exact ⟨c, hc_add, hc_box, congrArg Subtype.val hnu_eq.symm⟩
  · rintro ⟨c, hc_add, _, hmu⟩
    refine ⟨lt_of_le_of_ne (by change lam.val ≤ mu.val; rw [hmu]; exact le_addCell lam.val c)
      fun heq ↦ ?_, fun nu h1 h2 ↦ ?_⟩
    · have hcard := congrArg (fun x : BoxDiagram k m ↦ x.val.card) heq
      change lam.val.card = mu.val.card at hcard
      rw [hmu, hc_add.card_addCell] at hcard
      omega
    · have hcard1 : lam.val.card < nu.val.card := Finset.card_lt_card h1
      have hcard2 : nu.val.card < mu.val.card := Finset.card_lt_card h2
      rw [hmu, hc_add.card_addCell] at hcard2
      omega

end BoxDiagram

private lemma exists_walk_hasse_of_le {a b : ℕ} :
    ∀ n : ℕ, ∀ {xi nu : BoxDiagram a b}, xi ≤ nu → nu.val.card - xi.val.card = n →
      ∃ w : (SimpleGraph.hasse (BoxDiagram a b)).Walk xi nu, w.length = n := by
  intro n
  induction n with
  | zero =>
    intro xi nu hle hcard
    have heq : xi = nu := by
      refine Subtype.ext (YoungDiagram.ext (Finset.eq_of_subset_of_card_le hle ?_))
      have hle_card : xi.val.card ≤ nu.val.card := Finset.card_le_card hle
      change nu.val.card ≤ xi.val.card; omega
    subst heq
    exact ⟨.nil, rfl⟩
  | succ n ih =>
    intro xi nu hle hcard
    have hlt : xi < nu := lt_of_le_of_ne hle fun heq ↦ by subst heq; simp at hcard
    obtain ⟨c, hc_add, hc_box, hstep_le⟩ := BoxDiagram.exists_addable_le_of_lt hlt
    let xi' : BoxDiagram a b := ⟨xi.val.addCell c, BoxDiagram.fitsInBox_addCell hc_box⟩
    have hcov : xi ⋖ xi' := BoxDiagram.covBy_iff.mpr ⟨c, hc_add, hc_box, rfl⟩
    have hadj : (SimpleGraph.hasse (BoxDiagram a b)).Adj xi xi' :=
      SimpleGraph.hasse_adj.mpr (Or.inl hcov)
    have hsub : nu.val.card - xi'.val.card = n := by
      change nu.val.card - (xi.val.addCell c).card = n
      rw [hc_add.card_addCell]
      have hle_card : xi.val.card + 1 ≤ nu.val.card := by
        rw [← hc_add.card_addCell]
        exact Finset.card_le_card hstep_le
      omega
    obtain ⟨w, hw⟩ := ih hstep_le hsub
    exact ⟨.cons hadj w, by simp [hw]⟩

/-- The Hasse diagram `SimpleGraph.hasse (BoxDiagram a b)` is preconnected. -/
theorem preconnected_hasse_boxDiagram (a b : ℕ) :
    (SimpleGraph.hasse (BoxDiagram a b)).Preconnected := by
  intro lam mu
  let meet : BoxDiagram a b :=
    ⟨lam.val ⊓ mu.val, fitsInBox_iff.mpr
      ⟨(YoungDiagram.colLen_le_of_le inf_le_left 0).trans lam.colLen_zero_le,
       (YoungDiagram.rowLen_le_of_le inf_le_left 0).trans (lam.rowLen_le 0)⟩⟩
  obtain ⟨w1, _⟩ := exists_walk_hasse_of_le (lam.val.card - meet.val.card)
    (show meet.val ≤ lam.val from inf_le_left) rfl
  obtain ⟨w2, _⟩ := exists_walk_hasse_of_le (mu.val.card - meet.val.card)
    (show meet.val ≤ mu.val from inf_le_right) rfl
  exact ⟨w1.reverse.append w2⟩

/-- The Hasse diagram `SimpleGraph.hasse (BoxDiagram a b)` is connected. -/
theorem connected_hasse_boxDiagram (a b : ℕ) :
    (SimpleGraph.hasse (BoxDiagram a b)).Connected :=
  ⟨preconnected_hasse_boxDiagram a b⟩

/-- Shortest-path graph distance in the Hasse diagram `SimpleGraph.hasse (BoxDiagram a b)` equals
symmetric difference cardinality `lam.1.symmDiffCard mu.1`. -/
theorem dist_hasse_boxDiagram (a b : ℕ) (lam mu : BoxDiagram a b) :
    (SimpleGraph.hasse (BoxDiagram a b)).dist lam mu = lam.val.symmDiffCard mu.val := by
  have hle : (SimpleGraph.hasse (BoxDiagram a b)).dist lam mu ≤ lam.val.symmDiffCard mu.val := by
    let meet : BoxDiagram a b :=
      ⟨lam.val ⊓ mu.val, fitsInBox_iff.mpr
        ⟨(YoungDiagram.colLen_le_of_le inf_le_left 0).trans lam.colLen_zero_le,
         (YoungDiagram.rowLen_le_of_le inf_le_left 0).trans (lam.rowLen_le 0)⟩⟩
    obtain ⟨w1, hw1⟩ := exists_walk_hasse_of_le (lam.val.card - meet.val.card)
      (show meet.val ≤ lam.val from inf_le_left) rfl
    obtain ⟨w2, hw2⟩ := exists_walk_hasse_of_le (mu.val.card - meet.val.card)
      (show meet.val ≤ mu.val from inf_le_right) rfl
    have hwalk : (w1.reverse.append w2).length = lam.val.symmDiffCard mu.val := by
      rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse, hw1, hw2]
      have hinter : (lam.val.cells ∩ mu.val.cells).card = meet.val.card := rfl
      have hsum := symmDiffCard_add_two_mul_inter lam.val mu.val
      have hm1 : meet.val.card ≤ lam.val.card := Finset.card_le_card inf_le_left
      have hm2 : meet.val.card ≤ mu.val.card := Finset.card_le_card inf_le_right
      omega
    exact hwalk ▸ SimpleGraph.dist_le (w1.reverse.append w2)
  have hge : lam.val.symmDiffCard mu.val ≤ (SimpleGraph.hasse (BoxDiagram a b)).dist lam mu := by
    obtain ⟨w, hw⟩ := (connected_hasse_boxDiagram a b).exists_walk_length_eq_dist lam mu
    rw [← hw]
    clear hw hle
    induction w with
    | nil => simp
    | @cons x y z hadj w ih =>
      have hadj1 : x.val.symmDiffCard y.val = 1 := by
        rw [SimpleGraph.hasse_adj] at hadj
        rcases hadj with hxy | hyx
        · obtain ⟨c, hc, _, hy⟩ := BoxDiagram.covBy_iff.mp hxy
          rw [hy, symmDiffCard_addCell_of_isAddable hc]
        · obtain ⟨c, hc, _, hx⟩ := BoxDiagram.covBy_iff.mp hyx
          rw [symmDiffCard_comm, hx, symmDiffCard_addCell_of_isAddable hc]
      have htri := symmDiffCard_triangle x.val y.val z.val
      simp only [SimpleGraph.Walk.length_cons]
      omega
  exact le_antisymm hle hge

/-- Extended distance in the Hasse diagram `SimpleGraph.hasse (BoxDiagram a b)` equals
`lam.1.symmDiffCard mu.1` coerced to `ℕ∞`. -/
@[simp]
theorem edist_hasse_boxDiagram (a b : ℕ) (lam mu : BoxDiagram a b) :
    (SimpleGraph.hasse (BoxDiagram a b)).edist lam mu = lam.val.symmDiffCard mu.val := by
  rw [← (connected_hasse_boxDiagram a b lam mu).coe_dist_eq_edist, dist_hasse_boxDiagram]

/-! ### Total symmetric difference sums, symmetry, and inclusion–exclusion recurrence -/

/-- Total symmetric difference size `S_⊖(a, b | c, d)` summed over all ordered pairs
`(λ, μ) ∈ BoxDiagram a b × BoxDiagram c d`. -/
def symmDiffSum (a b c d : ℕ) : ℕ :=
  ∑ lam : BoxDiagram a b, ∑ mu : BoxDiagram c d, lam.val.symmDiffCard mu.val

/-- Definitional unfolding of `YoungDiagram.symmDiffSum`. -/
theorem symmDiffSum_def (a b c d : ℕ) :
    symmDiffSum a b c d =
        ∑ lam : BoxDiagram a b, ∑ mu : BoxDiagram c d, lam.val.symmDiffCard mu.val :=
  (rfl)

/-- Diagonal symmetric difference sum `S_⊖(a, b) = S_⊖(a, b | a, b)` over ordered pairs in
`BoxDiagram a b`. -/
def symmDiffSumDiag (a b : ℕ) : ℕ :=
  symmDiffSum a b a b

/-- Definitional unfolding of `YoungDiagram.symmDiffSumDiag`. -/
theorem symmDiffSumDiag_def (a b : ℕ) :
    symmDiffSumDiag a b = symmDiffSum a b a b := (rfl)

/-- Swapping `(a, b)` and `(c, d)` leaves `symmDiffSum` unchanged. -/
theorem symmDiffSum_comm (a b c d : ℕ) :
    symmDiffSum a b c d = symmDiffSum c d a b := by
  rw [symmDiffSum_def, symmDiffSum_def, Finset.sum_comm]
  refine Finset.sum_congr rfl fun mu _ ↦ Finset.sum_congr rfl fun lam _ ↦ symmDiffCard_comm _ _

/-- Conjugate symmetry `symmDiffSum a b c d = symmDiffSum b a d c` under diagram transposition. -/
theorem symmDiffSum_transpose (a b c d : ℕ) :
    symmDiffSum a b c d = symmDiffSum b a d c := by
  rw [symmDiffSum_def, symmDiffSum_def]
  let e₁ : BoxDiagram a b ≃ BoxDiagram b a :=
    ⟨BoxDiagram.transpose, BoxDiagram.transpose,
      BoxDiagram.transpose_transpose, BoxDiagram.transpose_transpose⟩
  let e₂ : BoxDiagram c d ≃ BoxDiagram d c :=
    ⟨BoxDiagram.transpose, BoxDiagram.transpose,
      BoxDiagram.transpose_transpose, BoxDiagram.transpose_transpose⟩
  refine Fintype.sum_equiv e₁ _ _ fun lam ↦ ?_
  refine Fintype.sum_equiv e₂ _ _ fun mu ↦ ?_
  change lam.val.symmDiffCard mu.val = lam.transpose.val.symmDiffCard mu.transpose.val
  simp only [BoxDiagram.coe_transpose]
  exact (symmDiffCard_transpose lam.val mu.val).symm

private lemma eq_boxBot_of_fits_zero_left {b : ℕ} (lam : BoxDiagram 0 b) :
    lam = BoxDiagram.boxBot 0 b := by
  refine Subtype.ext (rowLen_injective (funext fun i ↦ ?_))
  rw [BoxDiagram.coe_boxBot, YoungDiagram.rowLen_bot]
  exact YoungDiagram.rowLen_eq_zero_iff.mpr (lam.colLen_zero_le.trans (Nat.zero_le i))

private lemma eq_boxBot_of_fits_zero_right {a : ℕ} (lam : BoxDiagram a 0) :
    lam = BoxDiagram.boxBot a 0 := by
  refine Subtype.ext (rowLen_injective (funext fun i ↦ ?_))
  rw [BoxDiagram.coe_boxBot, YoungDiagram.rowLen_bot]
  exact Nat.eq_zero_of_le_zero (lam.rowLen_le i)

/-- When the first box has height `0`, `symmDiffSum 0 b c d` sums `mu.1.card` over
`BoxDiagram c d`. -/
@[simp]
theorem symmDiffSum_zero_fst (b c d : ℕ) :
    symmDiffSum 0 b c d = ∑ mu : BoxDiagram c d, mu.val.card := by
  rw [symmDiffSum_def]
  have huniq : (Finset.univ : Finset (BoxDiagram 0 b)) = {BoxDiagram.boxBot 0 b} := by
    ext lam; simp [eq_boxBot_of_fits_zero_left]
  rw [huniq, Finset.sum_singleton]
  simp

/-- When the first box has width `0`, `symmDiffSum a 0 c d` sums `mu.1.card` over
`BoxDiagram c d`. -/
@[simp]
theorem symmDiffSum_zero_snd (a c d : ℕ) :
    symmDiffSum a 0 c d = ∑ mu : BoxDiagram c d, mu.val.card := by
  rw [symmDiffSum_def]
  have huniq : (Finset.univ : Finset (BoxDiagram a 0)) = {BoxDiagram.boxBot a 0} := by
    ext lam; simp [eq_boxBot_of_fits_zero_right]
  rw [huniq, Finset.sum_singleton]
  simp

/-- The diagonal symmetric difference sum vanishes when height is `0`. -/
@[simp]
theorem symmDiffSumDiag_zero_left (b : ℕ) : symmDiffSumDiag 0 b = 0 := by
  rw [symmDiffSumDiag_def, symmDiffSum_zero_fst]
  exact Finset.sum_eq_zero fun mu _ ↦ by rw [eq_boxBot_of_fits_zero_left mu]; simp

/-- The diagonal symmetric difference sum vanishes when width is `0`. -/
@[simp]
theorem symmDiffSumDiag_zero_right (a : ℕ) : symmDiffSumDiag a 0 = 0 := by
  rw [symmDiffSumDiag_def, symmDiffSum_zero_snd]
  exact Finset.sum_eq_zero fun mu _ ↦ by rw [eq_boxBot_of_fits_zero_right mu]; simp

/-- A diagram fitting in `k × l₁` embeds canonically into `BoxDiagram k l₂` when `l₁ ≤ l₂`. -/
private def castWidthUp (k : ℕ) {l₁ l₂ : ℕ} (hl : l₁ ≤ l₂) (lam : BoxDiagram k l₁) :
    BoxDiagram k l₂ :=
  ⟨lam.val, fitsInBox_iff.mpr ⟨lam.colLen_zero_le, (lam.rowLen_le 0).trans hl⟩⟩

private lemma castWidthUp_injective (k : ℕ) {l₁ l₂ : ℕ} (hl : l₁ ≤ l₂) :
    Function.Injective (castWidthUp k hl) := fun _ _ h ↦
  Subtype.ext (congrArg (fun z : BoxDiagram k l₂ ↦ z.val) h)

/-- Monotonicity of `symmDiffSum` in the second box width `d`. -/
theorem symmDiffSum_mono_right (a b c : ℕ) {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) :
    symmDiffSum a b c d₁ ≤ symmDiffSum a b c d₂ := by
  rw [symmDiffSum_def, symmDiffSum_def]
  refine Finset.sum_le_sum fun lam _ ↦ ?_
  have himg : ∑ mu : BoxDiagram c d₁, lam.val.symmDiffCard mu.val =
      ∑ mu ∈ (Finset.univ : Finset (BoxDiagram c d₁)).image (castWidthUp c hd),
        lam.val.symmDiffCard mu.val := by
    rw [Finset.sum_image (fun _ _ _ _ h ↦ castWidthUp_injective c hd h)]
    rfl
  rw [himg]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

/-- Monotonicity of `symmDiffSum` in the first box width `b`. -/
theorem symmDiffSum_mono_left_snd (a : ℕ) {b₁ b₂ : ℕ} (hb : b₁ ≤ b₂) (c d : ℕ) :
    symmDiffSum a b₁ c d ≤ symmDiffSum a b₂ c d := by
  rw [symmDiffSum_comm a b₁ c d, symmDiffSum_comm a b₂ c d]
  exact symmDiffSum_mono_right c d a hb

private def eraseTopRowBox {k l : ℕ} (_hk : 0 < k) (lam : BoxDiagram k l) :
    BoxDiagram (k - 1) l :=
  ⟨lam.val.dropRows 1, fitsInBox_iff.mpr ⟨by
    rw [colLen_dropRows]
    have := lam.colLen_zero_le
    omega,
    by
      rw [rowLen_dropRows]
      exact lam.rowLen_le 1⟩⟩

private def consTopRowBox {k l : ℕ} (_hk : 0 < k) (nu : BoxDiagram (k - 1) l) :
    BoxDiagram k l :=
  let yd : YoungDiagram :=
    { cells := ({0} ×ˢ Finset.range l) ∪ (nu.val.cells.image fun c ↦ (c.1 + 1, c.2))
      isLowerSet := by
        intro a b hba ha
        simp only [Finset.mem_coe, Finset.mem_union, Finset.mem_product, Finset.mem_singleton,
          Finset.mem_range, Finset.mem_image, mem_cells] at ha ⊢
        rcases ha with ⟨ha0, hj⟩ | ⟨c, ⟨hc, rfl⟩⟩
        · have hb0 : b.1 = 0 := by have := hba.1; omega
          exact Or.inl ⟨hb0, lt_of_le_of_lt hba.2 hj⟩
        · rcases Nat.eq_zero_or_pos b.1 with hb0 | hbpos
          · refine Or.inl ⟨hb0, ?_⟩
            have hcn := mem_iff_lt_rowLen.mp hc
            have hle := hcn.trans_le (nu.rowLen_le c.1)
            exact lt_of_le_of_lt hba.2 hle
          · refine Or.inr ⟨(b.1 - 1, b.2), ⟨nu.val.isLowerSet (Prod.mk_le_mk.mpr ⟨?_, hba.2⟩) hc,
              Prod.ext (by omega) rfl⟩⟩
            have := hba.1
            omega }
  ⟨yd, fitsInBox_iff.mpr ⟨by
      by_contra! hgt
      have hmem : (k, 0) ∈ yd := mem_iff_lt_colLen.mpr hgt
      change (k, 0) ∈ ({0} ×ˢ Finset.range l) ∪ (nu.val.cells.image fun c ↦ (c.1 + 1, c.2)) at hmem
      simp only [Finset.mem_union, Finset.mem_product, Finset.mem_singleton, Finset.mem_range,
        Finset.mem_image, mem_cells] at hmem
      rcases hmem with ⟨hk0, _⟩ | ⟨c, ⟨hc, hc1⟩⟩
      · omega
      · have hclt := mem_iff_lt_colLen.mp hc
        have hcle := nu.colLen_le c.2
        have hfst := (Prod.ext_iff.mp hc1).1
        omega,
    by
      by_contra! hgt
      have hmem : (0, l) ∈ yd := mem_iff_lt_rowLen.mpr hgt
      change (0, l) ∈ ({0} ×ˢ Finset.range l) ∪ (nu.val.cells.image fun c ↦ (c.1 + 1, c.2)) at hmem
      simp only [Finset.mem_union, Finset.mem_product, Finset.mem_singleton, Finset.mem_range,
        Finset.mem_image, mem_cells] at hmem
      rcases hmem with ⟨_, hl⟩ | ⟨c, ⟨_, hc⟩⟩
      · exact lt_irrefl l hl
      · exact Nat.succ_ne_zero c.1 (Prod.ext_iff.mp hc).1⟩⟩

private lemma rowLen_zero_consTopRowBox {k l : ℕ} (hk : 0 < k) (nu : BoxDiagram (k - 1) l) :
    (consTopRowBox hk nu).val.rowLen 0 = l := by
  refine eq_of_forall_lt_iff fun j ↦ ?_
  rw [← mem_iff_lt_rowLen]
  change (0, j) ∈ ({0} ×ˢ Finset.range l) ∪ (nu.val.cells.image fun c ↦ (c.1 + 1, c.2)) ↔ j < l
  simp

private lemma eraseTopRowBox_consTopRowBox {k l : ℕ} (hk : 0 < k) (nu : BoxDiagram (k - 1) l) :
    eraseTopRowBox hk (consTopRowBox hk nu) = nu := by
  refine Subtype.ext (YoungDiagram.ext (Finset.ext fun ⟨i, j⟩ ↦ ?_))
  rw [mem_cells, mem_cells]
  change (i, j) ∈ (consTopRowBox hk nu).val.dropRows 1 ↔ (i, j) ∈ nu.val
  rw [mem_dropRows, Nat.add_comm 1 i]
  change (i + 1, j) ∈ ({0} ×ˢ Finset.range l) ∪ (nu.val.cells.image fun c ↦ (c.1 + 1, c.2)) ↔
    (i, j) ∈ nu.val
  simp [Finset.mem_image, mem_cells]

private lemma consTopRowBox_injective {k l : ℕ} (hk : 0 < k) :
    Function.Injective (consTopRowBox (l := l) hk) := fun nu₁ nu₂ h ↦ by
  have := congrArg (eraseTopRowBox hk) h
  rwa [eraseTopRowBox_consTopRowBox, eraseTopRowBox_consTopRowBox] at this

private lemma consTopRowBox_eraseTopRowBox {k l : ℕ} (hk : 0 < k) (lam : BoxDiagram k l)
    (hfull : lam.val.rowLen 0 = l) : consTopRowBox hk (eraseTopRowBox hk lam) = lam := by
  refine Subtype.ext (YoungDiagram.ext (Finset.ext fun ⟨i, j⟩ ↦ ?_))
  rw [mem_cells, mem_cells]
  change (i, j) ∈ ({0} ×ˢ Finset.range l) ∪
    ((eraseTopRowBox hk lam).val.cells.image fun c ↦ (c.1 + 1, c.2)) ↔ (i, j) ∈ lam.val
  simp only [Finset.mem_union, Finset.mem_product, Finset.mem_singleton, Finset.mem_range,
    Finset.mem_image, mem_cells]
  cases i with
  | zero =>
    constructor
    · rintro (⟨_, hj⟩ | ⟨c, ⟨_, hc'⟩⟩)
      · exact mem_iff_lt_rowLen.mpr (by omega)
      · exfalso; exact Nat.succ_ne_zero c.1 (Prod.ext_iff.mp hc').1
    · intro hmem
      have h0 := mem_iff_lt_rowLen.mp hmem
      exact Or.inl ⟨rfl, by omega⟩
  | succ i' =>
    constructor
    · rintro (⟨h0, _⟩ | ⟨⟨c1, c2⟩, ⟨hc, hc'⟩⟩)
      · exact absurd h0 (Nat.succ_ne_zero i')
      · rcases Prod.ext_iff.mp hc' with ⟨h1, h2⟩
        dsimp only at h1 h2
        have hci : c1 = i' := by omega
        change (c1, c2) ∈ lam.val.dropRows 1 at hc
        rw [hci, h2] at hc
        simpa [Nat.add_comm] using mem_dropRows.mp hc
    · intro hmem
      refine Or.inr ⟨(i', j), ?_, rfl⟩
      exact mem_dropRows.mpr (by simpa [Nat.add_comm] using hmem)

/-- Addition-form inclusion–exclusion recurrence for `symmDiffSum k l k m` when `k, l, m ≥ 1`,
written without `ℕ` subtraction truncation. -/
theorem symmDiffSum_add_rec (k l m : ℕ) (hk : 0 < k) (hl : 0 < l) (hm : 0 < m) :
    symmDiffSum k l k m + symmDiffSum k (l - 1) k (m - 1) =
      symmDiffSum k (l - 1) k m + symmDiffSum k l k (m - 1) +
        symmDiffSum (k - 1) l (k - 1) m +
          Int.natAbs ((l : ℤ) - m) *
            Fintype.card (BoxDiagram (k - 1) l) * Fintype.card (BoxDiagram (k - 1) m) := by
  let f : BoxDiagram k l × BoxDiagram k m → ℕ := fun p ↦ p.1.val.symmDiffCard p.2.val
  let U : Finset (BoxDiagram k l × BoxDiagram k m) := Finset.univ
  let S₁ : Finset (BoxDiagram k l × BoxDiagram k m) := U.filter fun p ↦ p.1.val.rowLen 0 ≤ l - 1
  let S₂ : Finset (BoxDiagram k l × BoxDiagram k m) := U.filter fun p ↦ p.2.val.rowLen 0 ≤ m - 1
  let Q : Finset (BoxDiagram k l × BoxDiagram k m) :=
    U.filter fun p ↦ p.1.val.rowLen 0 = l ∧ p.2.val.rowLen 0 = m
  have hQ_compl : U \ Q = S₁ ∪ S₂ := by
    ext p
    simp only [U, Q, S₁, S₂, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter,
      Finset.mem_union, true_and, not_and]
    have h1 := p.1.rowLen_le 0
    have h2 := p.2.rowLen_le 0
    omega
  have hU_split : ∑ p ∈ U, f p = ∑ p ∈ U \ Q, f p + ∑ p ∈ Q, f p :=
    (Finset.sum_sdiff (Finset.subset_univ Q)).symm
  let g₁ : BoxDiagram k (l - 1) × BoxDiagram k m → BoxDiagram k l × BoxDiagram k m :=
    fun q ↦ (castWidthUp k (Nat.sub_le l 1) q.1, q.2)
  have hg₁_inj : Function.Injective g₁ := by
    rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
    rw [Prod.mk.injEq] at h
    exact Prod.ext (castWidthUp_injective k _ h.1) h.2
  have hS₁_img : S₁ = Finset.univ.image g₁ := by
    ext p
    simp only [S₁, U, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hp
      refine ⟨(⟨p.1.val, fitsInBox_iff.mpr ⟨p.1.colLen_zero_le, hp⟩⟩, p.2), ?_⟩
      exact Prod.ext (Subtype.ext rfl) rfl
    · rintro ⟨q, _, rfl⟩
      exact q.1.rowLen_le 0
  have hS₁_eq : ∑ p ∈ S₁, f p = symmDiffSum k (l - 1) k m := by
    rw [hS₁_img, Finset.sum_image (fun _ _ _ _ h ↦ hg₁_inj h), symmDiffSum_def,
      ← Fintype.sum_prod_type']
    rfl
  let g₂ : BoxDiagram k l × BoxDiagram k (m - 1) → BoxDiagram k l × BoxDiagram k m :=
    fun q ↦ (q.1, castWidthUp k (Nat.sub_le m 1) q.2)
  have hg₂_inj : Function.Injective g₂ := by
    rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
    rw [Prod.mk.injEq] at h
    exact Prod.ext h.1 (castWidthUp_injective k _ h.2)
  have hS₂_img : S₂ = Finset.univ.image g₂ := by
    ext p
    simp only [S₂, U, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hp
      refine ⟨(p.1, ⟨p.2.val, fitsInBox_iff.mpr ⟨p.2.colLen_zero_le, hp⟩⟩), ?_⟩
      exact Prod.ext rfl (Subtype.ext rfl)
    · rintro ⟨q, _, rfl⟩
      exact q.2.rowLen_le 0
  have hS₂_eq : ∑ p ∈ S₂, f p = symmDiffSum k l k (m - 1) := by
    rw [hS₂_img, Finset.sum_image (fun _ _ _ _ h ↦ hg₂_inj h), symmDiffSum_def,
      ← Fintype.sum_prod_type']
    rfl
  let g₁₂ : BoxDiagram k (l - 1) × BoxDiagram k (m - 1) → BoxDiagram k l × BoxDiagram k m :=
    fun q ↦ (castWidthUp k (Nat.sub_le l 1) q.1, castWidthUp k (Nat.sub_le m 1) q.2)
  have hg₁₂_inj : Function.Injective g₁₂ := by
    rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
    rw [Prod.mk.injEq] at h
    exact Prod.ext (castWidthUp_injective k _ h.1) (castWidthUp_injective k _ h.2)
  have hS₁₂_img : S₁ ∩ S₂ = Finset.univ.image g₁₂ := by
    ext p
    simp only [S₁, S₂, U, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_image]
    constructor
    · rintro ⟨hp1, hp2⟩
      refine ⟨(⟨p.1.val, fitsInBox_iff.mpr ⟨p.1.colLen_zero_le, hp1⟩⟩,
        ⟨p.2.val, fitsInBox_iff.mpr ⟨p.2.colLen_zero_le, hp2⟩⟩), ?_⟩
      exact Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)
    · rintro ⟨q, _, rfl⟩
      exact ⟨q.1.rowLen_le 0, q.2.rowLen_le 0⟩
  have hS₁₂_eq : ∑ p ∈ S₁ ∩ S₂, f p = symmDiffSum k (l - 1) k (m - 1) := by
    rw [hS₁₂_img, Finset.sum_image (fun _ _ _ _ h ↦ hg₁₂_inj h), symmDiffSum_def,
      ← Fintype.sum_prod_type']
    rfl
  have hIE : ∑ p ∈ U \ Q, f p + symmDiffSum k (l - 1) k (m - 1) =
      symmDiffSum k (l - 1) k m + symmDiffSum k l k (m - 1) := by
    rw [hQ_compl, ← hS₁₂_eq, ← hS₁_eq, ← hS₂_eq]
    exact Finset.sum_union_inter
  let cQ : BoxDiagram (k - 1) l × BoxDiagram (k - 1) m → BoxDiagram k l × BoxDiagram k m :=
    fun q ↦ (consTopRowBox hk q.1, consTopRowBox hk q.2)
  have hcQ_inj : Function.Injective cQ := by
    rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
    rw [Prod.mk.injEq] at h
    exact Prod.ext (consTopRowBox_injective hk h.1) (consTopRowBox_injective hk h.2)
  have hQ_img : Q = Finset.univ.image cQ := by
    ext p
    simp only [Q, U, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨(eraseTopRowBox hk p.1, eraseTopRowBox hk p.2),
        Prod.ext (consTopRowBox_eraseTopRowBox hk p.1 h1)
          (consTopRowBox_eraseTopRowBox hk p.2 h2)⟩
    · rintro ⟨q, _, rfl⟩
      exact ⟨rowLen_zero_consTopRowBox hk q.1, rowLen_zero_consTopRowBox hk q.2⟩
  have hQ_eq : ∑ p ∈ Q, f p =
      Int.natAbs ((l : ℤ) - m) *
        Fintype.card (BoxDiagram (k - 1) l) * Fintype.card (BoxDiagram (k - 1) m) +
      symmDiffSum (k - 1) l (k - 1) m := by
    rw [hQ_img, Finset.sum_image (fun _ _ _ _ h ↦ hcQ_inj h)]
    have hterm : ∀ q : BoxDiagram (k - 1) l × BoxDiagram (k - 1) m,
        f (cQ q) = Int.natAbs ((l : ℤ) - m) + q.1.val.symmDiffCard q.2.val := fun q ↦ by
      dsimp only [f, cQ]
      rw [symmDiffCard_eq_add_dropRows_one, rowLen_zero_consTopRowBox, rowLen_zero_consTopRowBox]
      have h1 : (consTopRowBox hk q.1).val.dropRows 1 = q.1.val :=
        congrArg Subtype.val (eraseTopRowBox_consTopRowBox hk q.1)
      have h2 : (consTopRowBox hk q.2).val.dropRows 1 = q.2.val :=
        congrArg Subtype.val (eraseTopRowBox_consTopRowBox hk q.2)
      rw [h1, h2]
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_prod, smul_eq_mul]
    rw [symmDiffSum_def, ← Fintype.sum_prod_type']
    ring
  have hU_eq : ∑ p ∈ U, f p = symmDiffSum k l k m := by
    dsimp only [U, f]
    rw [symmDiffSum_def, ← Fintype.sum_prod_type']
  omega

/-- Exact inclusion–exclusion recurrence for `symmDiffSum k l k m` when `k, l, m ≥ 1`. -/
theorem symmDiffSum_rec (k l m : ℕ) (hk : 0 < k) (hl : 0 < l) (hm : 0 < m) :
    symmDiffSum k l k m =
      symmDiffSum k (l - 1) k m + symmDiffSum k l k (m - 1) -
        symmDiffSum k (l - 1) k (m - 1) + symmDiffSum (k - 1) l (k - 1) m +
          Int.natAbs ((l : ℤ) - m) *
            Fintype.card (BoxDiagram (k - 1) l) * Fintype.card (BoxDiagram (k - 1) m) := by
  have hmono : symmDiffSum k (l - 1) k (m - 1) ≤ symmDiffSum k (l - 1) k m :=
    symmDiffSum_mono_right k (l - 1) k (Nat.sub_le m 1)
  have hadd := symmDiffSum_add_rec k l m hk hl hm
  omega

/-! ### Concrete witnesses -/

/-- Concrete benchmark evaluation: the symmetric difference between the Young diagrams with
row lengths `(6, 5, 2, 2, 1)` and `(4, 4, 4, 3)` has cardinality `7`. -/
theorem symmDiffCard_sixFiveTwoTwoOne_fourFourFourThree :
    (ofRowLensFin ![6, 5, 2, 2, 1]
        (Fin.antitone_iff_succ_le.mpr (by decide))).symmDiffCard
      (ofRowLensFin ![4, 4, 4, 3]
        (Fin.antitone_iff_succ_le.mpr (by decide))) = 7 := by
  let hlam : Antitone ![6, 5, 2, 2, 1] := Fin.antitone_iff_succ_le.mpr (by decide)
  let hmu : Antitone ![4, 4, 4, 3] := Fin.antitone_iff_succ_le.mpr (by decide)
  rw [symmDiffCard_eq_sum_range_rowLen_abs (colLen_zero_ofRowLensFin_le _ hlam)
    ((colLen_zero_ofRowLensFin_le _ hmu).trans (by decide : 4 ≤ 5))]
  have hl0 : (ofRowLensFin ![6, 5, 2, 2, 1] hlam).rowLen 0 = 6 :=
    (rowLen_ofRowLensFin _ hlam ⟨0, by decide⟩).trans (by decide)
  have hl1 : (ofRowLensFin ![6, 5, 2, 2, 1] hlam).rowLen 1 = 5 :=
    (rowLen_ofRowLensFin _ hlam ⟨1, by decide⟩).trans (by decide)
  have hl2 : (ofRowLensFin ![6, 5, 2, 2, 1] hlam).rowLen 2 = 2 :=
    (rowLen_ofRowLensFin _ hlam ⟨2, by decide⟩).trans (by decide)
  have hl3 : (ofRowLensFin ![6, 5, 2, 2, 1] hlam).rowLen 3 = 2 :=
    (rowLen_ofRowLensFin _ hlam ⟨3, by decide⟩).trans (by decide)
  have hl4 : (ofRowLensFin ![6, 5, 2, 2, 1] hlam).rowLen 4 = 1 :=
    (rowLen_ofRowLensFin _ hlam ⟨4, by decide⟩).trans (by decide)
  have hm0 : (ofRowLensFin ![4, 4, 4, 3] hmu).rowLen 0 = 4 :=
    (rowLen_ofRowLensFin _ hmu ⟨0, by decide⟩).trans (by decide)
  have hm1 : (ofRowLensFin ![4, 4, 4, 3] hmu).rowLen 1 = 4 :=
    (rowLen_ofRowLensFin _ hmu ⟨1, by decide⟩).trans (by decide)
  have hm2 : (ofRowLensFin ![4, 4, 4, 3] hmu).rowLen 2 = 4 :=
    (rowLen_ofRowLensFin _ hmu ⟨2, by decide⟩).trans (by decide)
  have hm3 : (ofRowLensFin ![4, 4, 4, 3] hmu).rowLen 3 = 3 :=
    (rowLen_ofRowLensFin _ hmu ⟨3, by decide⟩).trans (by decide)
  have hm4 : (ofRowLensFin ![4, 4, 4, 3] hmu).rowLen 4 = 0 :=
    rowLen_ofRowLensFin_eq_zero_of_le _ hmu (by decide)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, hl0, hl1, hl2, hl3, hl4, hm0, hm1, hm2,
    hm3, hm4]
  decide

private def boxOneEquivFin (b : ℕ) : BoxDiagram 1 b ≃ Fin (b + 1) where
  toFun lam := ⟨lam.val.rowLen 0, Nat.lt_succ_of_le (lam.rowLen_le 0)⟩
  invFun x :=
    ⟨ofRowLensFin (fun _ : Fin 1 ↦ x.val) antitone_const, fitsInBox_iff.mpr
      ⟨colLen_zero_ofRowLensFin_le _ _, by
        rw [rowLen_ofRowLensFin _ antitone_const ⟨0, Nat.one_pos⟩]
        exact Nat.lt_succ_iff.mp x.isLt⟩⟩
  left_inv lam := Subtype.ext (rowLen_injective (funext fun i ↦ by
    cases i with
    | zero => exact rowLen_ofRowLensFin _ antitone_const ⟨0, Nat.one_pos⟩
    | succ i =>
      rw [rowLen_ofRowLensFin_eq_zero_of_le _ antitone_const (Nat.succ_le_succ (Nat.zero_le i)),
        YoungDiagram.rowLen_eq_zero_iff.mpr
          (lam.colLen_zero_le.trans (Nat.succ_le_succ (Nat.zero_le i)))]))
  right_inv x := Fin.ext (rowLen_ofRowLensFin _ antitone_const ⟨0, Nat.one_pos⟩)

private lemma symmDiffSumDiag_one (b : ℕ) :
    symmDiffSumDiag 1 b =
      ∑ x ∈ Finset.range (b + 1), ∑ y ∈ Finset.range (b + 1), Int.natAbs ((x : ℤ) - y) := by
  rw [symmDiffSumDiag_def, symmDiffSum_def]
  rw [Fintype.sum_equiv (boxOneEquivFin b) _
    (fun x : Fin (b + 1) ↦ ∑ y : Fin (b + 1), Int.natAbs (((x : ℕ) : ℤ) - (y : ℕ)))
    (fun lam ↦ Fintype.sum_equiv (boxOneEquivFin b) _
      (fun y : Fin (b + 1) ↦ Int.natAbs ((lam.val.rowLen 0 : ℤ) - (y : ℕ)))
      (fun mu ↦ by
        rw [symmDiffCard_eq_sum_range_rowLen_abs lam.colLen_zero_le mu.colLen_zero_le,
          Finset.sum_range_one]
        rfl))]
  rw [Fin.sum_univ_eq_sum_range (fun x : ℕ ↦ ∑ y : Fin (b + 1), Int.natAbs ((x : ℤ) - (y : ℕ)))]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Fin.sum_univ_eq_sum_range (fun y : ℕ ↦ Int.natAbs ((x : ℤ) - y))]

/-- Exact evaluation `symmDiffSumDiag 1 1 = 2` (coefficient `[t^1] N_2(t)`). -/
theorem symmDiffSumDiag_one_one : symmDiffSumDiag 1 1 = 2 := by
  rw [symmDiffSumDiag_one]
  decide

/-- Exact evaluation `symmDiffSumDiag 1 3 = 20` (coefficient `[t^1] N_4(t)`). -/
theorem symmDiffSumDiag_one_three : symmDiffSumDiag 1 3 = 20 := by
  rw [symmDiffSumDiag_one]
  decide

/-- Exact evaluation `symmDiffSumDiag 3 1 = 20` (coefficient `[t^3] N_4(t)`). -/
theorem symmDiffSumDiag_three_one : symmDiffSumDiag 3 1 = 20 := by
  rw [symmDiffSumDiag_def, ← symmDiffSum_transpose, ← symmDiffSumDiag_def,
    symmDiffSumDiag_one_three]

/-- Exact evaluation `symmDiffSumDiag 2 2 = 56` (coefficient `[t^2] N_4(t)`). -/
theorem symmDiffSumDiag_two_two : symmDiffSumDiag 2 2 = 56 := by
  rw [symmDiffSumDiag_def, symmDiffSum_def]
  let S22 : Finset (ℕ × ℕ) := (Finset.range 3 ×ˢ Finset.range 3).filter fun p ↦ p.2 ≤ p.1
  let fn2 : ℕ × ℕ → Fin 2 → ℕ := fun p ↦ ![p.1, p.2]
  have hanti : ∀ p ∈ S22, Antitone (fn2 p) := fun p hp ↦
    Fin.antitone_iff_succ_le.mpr fun i ↦ by
      fin_cases i
      exact (Finset.mem_filter.mp hp).2
  let inv22 : S22 → BoxDiagram 2 2 := fun p ↦
    ⟨ofRowLensFin (fn2 p.val)
        (hanti p.val p.property), fitsInBox_iff.mpr ⟨colLen_zero_ofRowLensFin_le _ _, by
      change (ofRowLensFin (fn2 p.val) (hanti p.val p.property)).rowLen (0 : Fin 2).val ≤ 2
      rw [rowLen_ofRowLensFin]
      have hp : p.val.1 < 3 :=
        Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_filter.mp p.property).1).1
      change p.val.1 ≤ 2
      omega⟩⟩
  let equiv22 : BoxDiagram 2 2 ≃ S22 :=
    { toFun := fun lam ↦ ⟨(lam.val.rowLen 0, lam.val.rowLen 1), Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (lam.rowLen_le 0)),
          Finset.mem_range.mpr (Nat.lt_succ_of_le (lam.rowLen_le 1))⟩,
         lam.val.rowLen_anti 0 1 (Nat.zero_le 1)⟩⟩
      invFun := inv22
      left_inv := fun lam ↦ Subtype.ext (rowLen_injective (funext fun i ↦ by
        rcases i with _ | _ | i
        · change (ofRowLensFin _ _).rowLen (0 : Fin 2).val = lam.val.rowLen 0
          rw [rowLen_ofRowLensFin]; rfl
        · change (ofRowLensFin _ _).rowLen (1 : Fin 2).val = lam.val.rowLen 1
          rw [rowLen_ofRowLensFin]; rfl
        · rw [rowLen_ofRowLensFin_eq_zero_of_le _ _ (by omega),
            YoungDiagram.rowLen_eq_zero_iff.mpr (lam.colLen_zero_le.trans (by omega))]))
      right_inv := fun p ↦ Subtype.ext (Prod.ext
        (by
          change (ofRowLensFin _ _).rowLen (0 : Fin 2).val = p.val.1
          rw [rowLen_ofRowLensFin]; rfl)
        (by
          change (ofRowLensFin _ _).rowLen (1 : Fin 2).val = p.val.2
          rw [rowLen_ofRowLensFin]; rfl)) }
  let g : ℕ × ℕ → ℕ × ℕ → ℕ :=
    fun p q ↦ Int.natAbs ((p.1 : ℤ) - q.1) + Int.natAbs ((p.2 : ℤ) - q.2)
  rw [Fintype.sum_equiv equiv22 _ (fun p : S22 ↦ ∑ q : S22, g p.val q.val) (fun lam ↦ by
    refine Fintype.sum_equiv equiv22 _ (fun q : S22 ↦ g (equiv22 lam).val q.val) (fun mu ↦ ?_)
    rw [symmDiffCard_eq_sum_range_rowLen_abs lam.colLen_zero_le mu.colLen_zero_le,
      Finset.sum_range_succ, Finset.sum_range_one]
    rfl)]
  rw [Finset.sum_coe_sort S22 (fun p ↦ ∑ q : S22, g p q.val)]
  have hinner : (∑ p ∈ S22, ∑ q : S22, g p q.val) = ∑ p ∈ S22, ∑ q ∈ S22, g p q :=
    Finset.sum_congr rfl fun p _ ↦ Finset.sum_coe_sort S22 (fun q ↦ g p q)
  rw [hinner]
  decide

end YoungDiagram
