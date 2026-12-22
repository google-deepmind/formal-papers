module

public import PaperLib.Combinatorics.BoardTiling.AztecDiamond.Pyramid
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Ring.Hom.Defs
public import Mathlib.Algebra.Ring.Parity

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases

/-!
# Aztec Diamond Pyramid Statistics, Conservation Laws, and Generating Functions

This module develops the 2-color and 4-color statistics, sharp stone-difference and remaining-stone
inequalities, simplicity characterizations, row-length conservation laws, and generating functions
of finite **Aztec diamond pyramids** `AD_k` over arbitrary commutative semirings.

## Main declarations

* `Combinatorics.AztecPyramidPartition.whiteRemovedCount`,
  `Combinatorics.AztecPyramidPartition.yellowRemovedCount`,
  `Combinatorics.AztecPyramidPartition.blackRemovedCount`,
  `Combinatorics.AztecPyramidPartition.blueRemovedCount`,
  `Combinatorics.AztecPyramidPartition.alteredRows`,
  `Combinatorics.AztecPyramidPartition.alteredRowsEven`,
  `Combinatorics.AztecPyramidPartition.alteredRowsOdd`, and
  `Combinatorics.AztecPyramidPartition.IsSimple`: parity-refined 4-color stone counts, altered row
  sets, and simple Aztec diamond pyramid partitions.
* `Combinatorics.AztecPyramidPartition.oddRemoved_card_add_alteredRows_card_le`,
  `Combinatorics.AztecPyramidPartition.evenRemoved_card_eq_add_alteredRows_card_iff`,
  `Combinatorics.AztecPyramidPartition.isSimple_iff_white_and_yellow`,
  `Combinatorics.AztecPyramidPartition.remainingWhiteInAltered_le_remainingBlackInAltered`,
  `Combinatorics.AztecPyramidPartition.remainingWhiteInAltered_eq_remainingBlackInAltered_iff`, and
  `Combinatorics.AztecPyramidPartition.remainingWhiteInAltered_add_height_add_evenRemoved_card`:
  sharp stone-difference and remaining-stone characterizations of simplicity and exact row-length
  conservation laws (along with even-height and odd-height parity refinements).
* `Combinatorics.aztecGenFun2`, `Combinatorics.aztecGenFun4`, `Combinatorics.map_aztecGenFun2`,
  `Combinatorics.map_aztecGenFun4`, `Combinatorics.aztecGenFun4_fold`,
  `Combinatorics.aztecGenFun4_zero`, `Combinatorics.aztecGenFun2_zero`,
  `Combinatorics.aztecGenFun4_one`, and `Combinatorics.aztecGenFun2_one`: 2-color and 4-color Aztec
  diamond pyramid generating functions, functoriality, variable folding, and base evaluations.

## References

* Grace Zhang, *Stable Cluster Variables*, arXiv:1810.03699 (2018) (source licensed under CC BY
  4.0).
-/

public section

namespace Combinatorics

namespace AztecPyramidPartition

/-- Number of removed white stones in the 4-color grading (even-layer stones at even height). -/
def whiteRemovedCount {k : ℕ} (P : AztecPyramidPartition k) : ℕ :=
  (P.evenRemoved.filter fun s ↦ Even s.1.1.val).card

theorem whiteRemovedCount_def {k : ℕ} (P : AztecPyramidPartition k) :
    P.whiteRemovedCount = (P.evenRemoved.filter fun s ↦ Even s.1.1.val).card := by rfl

/-- Number of removed yellow stones in the 4-color grading (even-layer stones at odd height). -/
def yellowRemovedCount {k : ℕ} (P : AztecPyramidPartition k) : ℕ :=
  (P.evenRemoved.filter fun s ↦ Odd s.1.1.val).card

theorem yellowRemovedCount_def {k : ℕ} (P : AztecPyramidPartition k) :
    P.yellowRemovedCount = (P.evenRemoved.filter fun s ↦ Odd s.1.1.val).card := by rfl

/-- Number of removed black stones in the 4-color grading (odd-layer stones at even height). -/
def blackRemovedCount {k : ℕ} (P : AztecPyramidPartition k) : ℕ :=
  (P.oddRemoved.filter fun s ↦ Even s.1.val).card

theorem blackRemovedCount_def {k : ℕ} (P : AztecPyramidPartition k) :
    P.blackRemovedCount = (P.oddRemoved.filter fun s ↦ Even s.1.val).card := by rfl

/-- Number of removed blue stones in the 4-color grading (odd-layer stones at odd height). -/
def blueRemovedCount {k : ℕ} (P : AztecPyramidPartition k) : ℕ :=
  (P.oddRemoved.filter fun s ↦ Odd s.1.val).card

theorem blueRemovedCount_def {k : ℕ} (P : AztecPyramidPartition k) :
    P.blueRemovedCount = (P.oddRemoved.filter fun s ↦ Odd s.1.val).card := by rfl

@[simp, grind =]
theorem empty_whiteRemovedCount (k : ℕ) : (empty k).whiteRemovedCount = 0 := by
  simp only [whiteRemovedCount_def, empty_evenRemoved, Finset.filter_empty, Finset.card_empty]

@[simp, grind =]
theorem empty_yellowRemovedCount (k : ℕ) : (empty k).yellowRemovedCount = 0 := by
  simp only [yellowRemovedCount_def, empty_evenRemoved, Finset.filter_empty, Finset.card_empty]

@[simp, grind =]
theorem empty_blackRemovedCount (k : ℕ) : (empty k).blackRemovedCount = 0 := by
  simp only [blackRemovedCount_def, empty_oddRemoved, Finset.filter_empty, Finset.card_empty]

@[simp, grind =]
theorem empty_blueRemovedCount (k : ℕ) : (empty k).blueRemovedCount = 0 := by
  simp only [blueRemovedCount_def, empty_oddRemoved, Finset.filter_empty, Finset.card_empty]

/-- White and yellow removed stone counts sum to `evenRemoved.card`. -/
theorem whiteRemovedCount_add_yellowRemovedCount {k : ℕ} (P : AztecPyramidPartition k) :
    P.whiteRemovedCount + P.yellowRemovedCount = P.evenRemoved.card := by
  simp only [whiteRemovedCount_def, yellowRemovedCount_def, ← Nat.not_even_iff_odd]
  exact Finset.card_filter_add_card_filter_not _

/-- Black and blue removed stone counts sum to `oddRemoved.card`. -/
theorem blackRemovedCount_add_blueRemovedCount {k : ℕ} (P : AztecPyramidPartition k) :
    P.blackRemovedCount + P.blueRemovedCount = P.oddRemoved.card := by
  simp only [blackRemovedCount_def, blueRemovedCount_def, ← Nat.not_even_iff_odd]
  exact Finset.card_filter_add_card_filter_not _

private lemma evenRemoved_filter_height_card_eq_simplex {k : ℕ} (P : AztecPyramidPartition k)
    (p : ℕ → Prop) [DecidablePred p] :
    (P.evenRemoved.filter fun s ↦ p s.1.1.val).card =
      ((simplexEquiv k P).val.1.filter fun t ↦ p (heightOfSimplex t.val)).card := by
  refine Finset.card_bij (fun s _ ↦ aztecEvenSimplexEquiv k s) ?_
    (fun _ _ _ _ h ↦ (aztecEvenSimplexEquiv k).injective h) ?_
  · intro s hs; rcases Finset.mem_filter.mp hs with ⟨hsE, hps⟩
    refine Finset.mem_filter.mpr ⟨(mem_simplexEquiv_fst P _).mpr ?_,
      by rwa [heightOfSimplex_aztecEvenSimplexEquiv]⟩
    simpa only [Equiv.symm_apply_apply] using hsE
  · intro t ht; rcases Finset.mem_filter.mp ht with ⟨htX, hpt⟩
    refine ⟨(aztecEvenSimplexEquiv k).symm t,
      Finset.mem_filter.mpr ⟨(mem_simplexEquiv_fst P t).mp htX, ?_⟩,
      (aztecEvenSimplexEquiv k).apply_symm_apply t⟩
    rwa [← heightOfSimplex_aztecEvenSimplexEquiv k ((aztecEvenSimplexEquiv k).symm t),
      Equiv.apply_symm_apply]

private lemma oddRemoved_filter_height_card_eq_simplex {k : ℕ} (P : AztecPyramidPartition k)
    (p : ℕ → Prop) [DecidablePred p] :
    (P.oddRemoved.filter fun s ↦ p s.1.val).card =
      ((simplexEquiv k P).val.2.filter fun t ↦ p (heightOfSimplex t.val)).card := by
  refine Finset.card_bij (fun s _ ↦ aztecOddSimplexEquiv k s) ?_
    (fun _ _ _ _ h ↦ (aztecOddSimplexEquiv k).injective h) ?_
  · intro s hs; rcases Finset.mem_filter.mp hs with ⟨hsO, hps⟩
    refine Finset.mem_filter.mpr ⟨(mem_simplexEquiv_snd P _).mpr ?_,
      by rwa [heightOfSimplex_aztecOddSimplexEquiv]⟩
    simpa only [Equiv.symm_apply_apply] using hsO
  · intro t ht; rcases Finset.mem_filter.mp ht with ⟨htY, hpt⟩
    refine ⟨(aztecOddSimplexEquiv k).symm t,
      Finset.mem_filter.mpr ⟨(mem_simplexEquiv_snd P t).mp htY, ?_⟩,
      (aztecOddSimplexEquiv k).apply_symm_apply t⟩
    rwa [← heightOfSimplex_aztecOddSimplexEquiv k ((aztecOddSimplexEquiv k).symm t),
      Equiv.apply_symm_apply]

/-- Simplex-coordinate expression for `whiteRemovedCount` (even-height triples in `X`). -/
theorem whiteRemovedCount_eq_card_simplex {k : ℕ} (P : AztecPyramidPartition k) :
    P.whiteRemovedCount =
      ((simplexEquiv k P).val.1.filter fun t ↦ Even (heightOfSimplex t.val)).card := by
  rw [whiteRemovedCount_def]; exact evenRemoved_filter_height_card_eq_simplex P Even

/-- Simplex-coordinate expression for `yellowRemovedCount` (odd-height triples in `X`). -/
theorem yellowRemovedCount_eq_card_simplex {k : ℕ} (P : AztecPyramidPartition k) :
    P.yellowRemovedCount =
      ((simplexEquiv k P).val.1.filter fun t ↦ Odd (heightOfSimplex t.val)).card := by
  rw [yellowRemovedCount_def]; exact evenRemoved_filter_height_card_eq_simplex P Odd

/-- Simplex-coordinate expression for `blackRemovedCount` (even-height triples in `Y`). -/
theorem blackRemovedCount_eq_card_simplex {k : ℕ} (P : AztecPyramidPartition k) :
    P.blackRemovedCount =
      ((simplexEquiv k P).val.2.filter fun t ↦ Even (heightOfSimplex t.val)).card := by
  rw [blackRemovedCount_def]; exact oddRemoved_filter_height_card_eq_simplex P Even

/-- Simplex-coordinate expression for `blueRemovedCount` (odd-height triples in `Y`). -/
theorem blueRemovedCount_eq_card_simplex {k : ℕ} (P : AztecPyramidPartition k) :
    P.blueRemovedCount =
      ((simplexEquiv k P).val.2.filter fun t ↦ Odd (heightOfSimplex t.val)).card := by
  rw [blueRemovedCount_def]; exact oddRemoved_filter_height_card_eq_simplex P Odd

private def rowOddEquiv (k : ℕ) :
    (Σ r : AztecRowIndex k, Fin (k - r.1.val - 1)) ≃ AztecOddStone k where
  toFun s := ⟨⟨s.1.1.val, by have := s.1.1.isLt; have := s.2.isLt; omega⟩,
    ⟨s.1.2.val, by dsimp only; exact s.1.2.isLt⟩,
    ⟨s.2.val, by dsimp only; have := s.2.isLt; omega⟩⟩
  invFun t := ⟨⟨⟨t.1.val, by have := t.1.isLt; omega⟩,
    ⟨t.2.1.val, by dsimp only; exact t.2.1.isLt⟩⟩,
    ⟨t.2.2.val, by dsimp only; have := t.2.2.isLt; omega⟩⟩
  left_inv := fun ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, ⟨_, _⟩⟩ ↦ rfl
  right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl

private lemma filter_evenRemoved_card_eq_sum {k : ℕ} (P : AztecPyramidPartition k)
    (q : AztecRowIndex k → Prop) [DecidablePred q] :
    (P.evenRemoved.filter fun s ↦ q s.1).card =
      ∑ r ∈ Finset.univ.filter q, (P.rowRestriction r).whiteRemoved.card := by
  have hbij : P.evenRemoved.filter (fun s ↦ q s.1) =
      (Finset.univ.filter q).sigma (fun r ↦ (P.rowRestriction r).whiteRemoved) := by
    ext ⟨r, x⟩; simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_univ, true_and,
      mem_rowRestriction_whiteRemoved, and_comm]
  rw [hbij, Finset.card_sigma]

private lemma filter_oddRemoved_card_eq_sum {k : ℕ} (P : AztecPyramidPartition k)
    (q : ℕ → Prop) [DecidablePred q] :
    (P.oddRemoved.filter fun s ↦ q s.1.val).card =
      ∑ r ∈ Finset.univ.filter (fun r : AztecRowIndex k ↦ q r.1.val),
        (P.rowRestriction r).blackRemoved.card := by
  symm; rw [← Finset.card_sigma]
  refine Finset.card_bij (fun s _ ↦ rowOddEquiv k s) ?_
    (fun _ _ _ _ h ↦ (rowOddEquiv k).injective h) ?_
  · rintro ⟨r, i⟩ hs
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and,
      mem_rowRestriction_blackRemoved] at hs
    exact Finset.mem_filter.mpr ⟨hs.2, hs.1⟩
  · intro t ht
    rcases Finset.mem_filter.mp ht with ⟨ht1, ht2⟩
    refine ⟨(rowOddEquiv k).symm t, ?_, (rowOddEquiv k).apply_symm_apply t⟩
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and,
      mem_rowRestriction_blackRemoved]
    exact ⟨ht2, ht1⟩

/-- Total removed even stones equal the sum of row-restricted removed white stones. -/
theorem evenRemoved_card_eq_sum {k : ℕ} (P : AztecPyramidPartition k) :
    P.evenRemoved.card = ∑ r : AztecRowIndex k, (P.rowRestriction r).whiteRemoved.card := by
  simpa only [Finset.filter_true] using filter_evenRemoved_card_eq_sum P (fun _ ↦ True)

/-- Total removed odd stones equal the sum of row-restricted removed black stones. -/
theorem oddRemoved_card_eq_sum {k : ℕ} (P : AztecPyramidPartition k) :
    P.oddRemoved.card = ∑ r : AztecRowIndex k, (P.rowRestriction r).blackRemoved.card := by
  simpa only [Finset.filter_true] using filter_oddRemoved_card_eq_sum P (fun _ ↦ True)

/-- Parity-refined row-sum formula for `whiteRemovedCount` (even-height rows). -/
theorem whiteRemovedCount_eq_sum {k : ℕ} (P : AztecPyramidPartition k) :
    P.whiteRemovedCount = ∑ r ∈ Finset.univ.filter (fun r : AztecRowIndex k ↦ Even r.1.val),
      (P.rowRestriction r).whiteRemoved.card := by
  rw [whiteRemovedCount_def]; exact filter_evenRemoved_card_eq_sum P (fun r ↦ Even r.1.val)

/-- Parity-refined row-sum formula for `yellowRemovedCount` (odd-height rows). -/
theorem yellowRemovedCount_eq_sum {k : ℕ} (P : AztecPyramidPartition k) :
    P.yellowRemovedCount = ∑ r ∈ Finset.univ.filter (fun r : AztecRowIndex k ↦ Odd r.1.val),
      (P.rowRestriction r).whiteRemoved.card := by
  rw [yellowRemovedCount_def]; exact filter_evenRemoved_card_eq_sum P (fun r ↦ Odd r.1.val)

/-- Parity-refined row-sum formula for `blackRemovedCount` (even-height rows). -/
theorem blackRemovedCount_eq_sum {k : ℕ} (P : AztecPyramidPartition k) :
    P.blackRemovedCount = ∑ r ∈ Finset.univ.filter (fun r : AztecRowIndex k ↦ Even r.1.val),
      (P.rowRestriction r).blackRemoved.card := by
  rw [blackRemovedCount_def]; exact filter_oddRemoved_card_eq_sum P Even

/-- Parity-refined row-sum formula for `blueRemovedCount` (odd-height rows). -/
theorem blueRemovedCount_eq_sum {k : ℕ} (P : AztecPyramidPartition k) :
    P.blueRemovedCount = ∑ r ∈ Finset.univ.filter (fun r : AztecRowIndex k ↦ Odd r.1.val),
      (P.rowRestriction r).blackRemoved.card := by
  rw [blueRemovedCount_def]; exact filter_oddRemoved_card_eq_sum P Odd

/-- Rows of `AD_k` altered by `P` (having at least one stone removed). -/
def alteredRows {k : ℕ} (P : AztecPyramidPartition k) : Finset (AztecRowIndex k) :=
  Finset.univ.filter fun r ↦ (P.rowRestriction r).IsAltered

theorem alteredRows_def {k : ℕ} (P : AztecPyramidPartition k) :
    P.alteredRows = Finset.univ.filter fun r ↦ (P.rowRestriction r).IsAltered := by rfl

@[simp, grind =]
theorem mem_alteredRows_iff {k : ℕ} (P : AztecPyramidPartition k) (r : AztecRowIndex k) :
    r ∈ P.alteredRows ↔ (P.rowRestriction r).IsAltered := by
  simp only [alteredRows_def, Finset.mem_filter, Finset.mem_univ, true_and]

@[simp, grind =]
theorem empty_alteredRows (k : ℕ) : (empty k).alteredRows = ∅ := by
  ext r; simp only [mem_alteredRows_iff, rowRestriction_empty, RowPyramidPartition.isAltered_iff,
    RowPyramidPartition.empty_whiteRemoved, Finset.not_nonempty_empty, Finset.notMem_empty]

/-- Altered even-height rows `R₁(P)` (black/white rows in the 4-color pyramid). -/
def alteredRowsEven {k : ℕ} (P : AztecPyramidPartition k) : Finset (AztecRowIndex k) :=
  P.alteredRows.filter fun r ↦ Even r.1.val

theorem alteredRowsEven_def {k : ℕ} (P : AztecPyramidPartition k) :
    P.alteredRowsEven = P.alteredRows.filter fun r ↦ Even r.1.val := by rfl

/-- Altered odd-height rows `R₂(P)` (blue/yellow rows in the 4-color pyramid). -/
def alteredRowsOdd {k : ℕ} (P : AztecPyramidPartition k) : Finset (AztecRowIndex k) :=
  P.alteredRows.filter fun r ↦ Odd r.1.val

theorem alteredRowsOdd_def {k : ℕ} (P : AztecPyramidPartition k) :
    P.alteredRowsOdd = P.alteredRows.filter fun r ↦ Odd r.1.val := by rfl

/-- Even-height and odd-height altered row counts sum to `alteredRows.card`. -/
theorem alteredRowsEven_card_add_alteredRowsOdd_card {k : ℕ} (P : AztecPyramidPartition k) :
    P.alteredRowsEven.card + P.alteredRowsOdd.card = P.alteredRows.card := by
  simp only [alteredRowsEven_def, alteredRowsOdd_def, ← Nat.not_even_iff_odd]
  exact Finset.card_filter_add_card_filter_not _

/-- A partition `P` of `AD_k` is **simple** if its restriction to every row pyramid is simple. -/
def IsSimple {k : ℕ} (P : AztecPyramidPartition k) : Prop :=
  ∀ r : AztecRowIndex k, (P.rowRestriction r).IsSimple

theorem isSimple_def {k : ℕ} (P : AztecPyramidPartition k) :
    P.IsSimple = ∀ r : AztecRowIndex k, (P.rowRestriction r).IsSimple := by rfl

@[simp, grind =]
theorem isSimple_iff {k : ℕ} (P : AztecPyramidPartition k) :
    P.IsSimple ↔ ∀ r : AztecRowIndex k, (P.rowRestriction r).IsSimple := by rfl

/-- `ofRowPartitions P hP` is simple if and only if every row partition `P r` is simple. -/
@[grind =]
theorem isSimple_ofRowPartitions {k : ℕ}
    (P : ∀ r : AztecRowIndex k, RowPyramidPartition (k - r.1.val)) (hP : IsInterRowStable P) :
    (ofRowPartitions P hP).IsSimple ↔ ∀ r : AztecRowIndex k, (P r).IsSimple := by
  simp only [isSimple_iff, rowRestriction_ofRowPartitions]

/-- Decidability of `AztecPyramidPartition.IsSimple`. -/
instance instDecidablePredIsSimple (k : ℕ) : DecidablePred (@IsSimple k) :=
  fun P ↦ decidable_of_iff _ (isSimple_iff P).symm

/-- The trivial partition `empty k` of `AD_k` is simple. -/
theorem isSimple_empty (k : ℕ) : (empty k).IsSimple := by
  rw [isSimple_iff]; intro r; rw [rowRestriction_empty]; exact RowPyramidPartition.isSimple_empty _

private lemma sum_over_altered_eq {k : ℕ} (P : AztecPyramidPartition k)
    (q : AztecRowIndex k → Prop) [DecidablePred q] (g : AztecRowIndex k → ℕ)
    (hg : ∀ r, ¬ (P.rowRestriction r).IsAltered → g r = 0) :
    ∑ r ∈ Finset.univ.filter q, g r = ∑ r ∈ P.alteredRows.filter q, g r := by
  have hsub : P.alteredRows.filter q =
      (Finset.univ.filter q).filter (fun r ↦ (P.rowRestriction r).IsAltered) := by
    ext r; simp only [Finset.mem_filter, mem_alteredRows_iff, Finset.mem_univ, true_and, and_comm]
  rw [hsub, ← Finset.sum_filter_add_sum_filter_not (Finset.univ.filter q)
    (fun r ↦ (P.rowRestriction r).IsAltered)]
  suffices h0 : (∑ r ∈ (Finset.univ.filter q).filter (fun r ↦ ¬ (P.rowRestriction r).IsAltered),
      g r) = 0 by omega
  exact Finset.sum_eq_zero fun r hr ↦ hg r (Finset.mem_filter.mp hr).2

private lemma sum_white_over_altered {k : ℕ} (P : AztecPyramidPartition k)
    (q : AztecRowIndex k → Prop) [DecidablePred q] :
    (∑ r ∈ Finset.univ.filter q, (P.rowRestriction r).whiteRemoved.card) =
      ∑ r ∈ P.alteredRows.filter q, (P.rowRestriction r).whiteRemoved.card :=
  sum_over_altered_eq P q (g := fun r ↦ (P.rowRestriction r).whiteRemoved.card) fun r hna ↦ by
    rw [RowPyramidPartition.isAltered_iff_ne_empty, not_not] at hna
    simp only [hna, RowPyramidPartition.empty_whiteRemoved, Finset.card_empty]

private lemma sum_black_over_altered {k : ℕ} (P : AztecPyramidPartition k)
    (q : AztecRowIndex k → Prop) [DecidablePred q] :
    (∑ r ∈ Finset.univ.filter q, (P.rowRestriction r).blackRemoved.card) =
      ∑ r ∈ P.alteredRows.filter q, (P.rowRestriction r).blackRemoved.card :=
  sum_over_altered_eq P q (g := fun r ↦ (P.rowRestriction r).blackRemoved.card) fun r hna ↦ by
    rw [RowPyramidPartition.isAltered_iff_ne_empty, not_not] at hna
    simp only [hna, RowPyramidPartition.empty_blackRemoved, Finset.card_empty]

private lemma sum_black_add_altered_le_white {k : ℕ} (P : AztecPyramidPartition k)
    (q : AztecRowIndex k → Prop) [DecidablePred q] :
    (∑ r ∈ Finset.univ.filter q, (P.rowRestriction r).blackRemoved.card) +
      (P.alteredRows.filter q).card ≤
      ∑ r ∈ Finset.univ.filter q, (P.rowRestriction r).whiteRemoved.card := by
  rw [sum_black_over_altered, sum_white_over_altered, Finset.card_eq_sum_ones,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun r hr ↦ RowPyramidPartition.blackRemoved_card_lt_of_isAltered
    ((mem_alteredRows_iff P r).mp (Finset.mem_filter.mp hr).1)

private lemma sum_white_eq_black_add_altered_iff {k : ℕ} (P : AztecPyramidPartition k)
    (q : AztecRowIndex k → Prop) [DecidablePred q] :
    (∑ r ∈ Finset.univ.filter q, (P.rowRestriction r).whiteRemoved.card) =
      (∑ r ∈ Finset.univ.filter q, (P.rowRestriction r).blackRemoved.card) +
        (P.alteredRows.filter q).card ↔
      ∀ r : AztecRowIndex k, q r → (P.rowRestriction r).IsSimple := by
  rw [sum_black_over_altered, sum_white_over_altered, Finset.card_eq_sum_ones,
    ← Finset.sum_add_distrib, eq_comm,
    Finset.sum_eq_sum_iff_of_le (fun r hr ↦ RowPyramidPartition.blackRemoved_card_lt_of_isAltered
      ((mem_alteredRows_iff P r).mp (Finset.mem_filter.mp hr).1))]
  refine ⟨fun heq r hqr ↦ ?_, fun hs r hr ↦ ?_⟩
  · by_cases ha : (P.rowRestriction r).IsAltered
    · exact ((RowPyramidPartition.whiteRemoved_card_eq_succ_iff _).mp
        (heq r (Finset.mem_filter.mpr ⟨(mem_alteredRows_iff P r).mpr ha, hqr⟩)).symm).1
    · rw [RowPyramidPartition.isAltered_iff_ne_empty, not_not] at ha
      exact ha ▸ RowPyramidPartition.isSimple_empty _
  · rcases Finset.mem_filter.mp hr with ⟨hal, hqr⟩
    exact ((RowPyramidPartition.whiteRemoved_card_eq_succ_iff _).mpr
      ⟨hs r hqr, (mem_alteredRows_iff P r).mp hal⟩).symm

/-- Sharp Aztec stone-difference inequality: `|oddRemoved| + |alteredRows| ≤ |evenRemoved|`. -/
theorem oddRemoved_card_add_alteredRows_card_le {k : ℕ} (P : AztecPyramidPartition k) :
    P.oddRemoved.card + P.alteredRows.card ≤ P.evenRemoved.card := by
  rw [oddRemoved_card_eq_sum, evenRemoved_card_eq_sum]
  simpa only [Finset.filter_true] using sum_black_add_altered_le_white P (fun _ ↦ True)

/-- Characterization of simple Aztec partitions by
`|evenRemoved| = |oddRemoved| + |alteredRows|`. -/
theorem evenRemoved_card_eq_add_alteredRows_card_iff {k : ℕ} (P : AztecPyramidPartition k) :
    P.evenRemoved.card = P.oddRemoved.card + P.alteredRows.card ↔ P.IsSimple := by
  rw [oddRemoved_card_eq_sum, evenRemoved_card_eq_sum, isSimple_iff]
  simpa only [Finset.filter_true, true_implies] using
    sum_white_eq_black_add_altered_iff P (fun _ ↦ True)

/-- Parity-refined stone-difference inequality on even-height (white/black) rows `R₁`. -/
theorem blackRemovedCount_add_alteredRowsEven_card_le {k : ℕ} (P : AztecPyramidPartition k) :
    P.blackRemovedCount + P.alteredRowsEven.card ≤ P.whiteRemovedCount := by
  rw [blackRemovedCount_eq_sum, whiteRemovedCount_eq_sum, alteredRowsEven_def]
  exact sum_black_add_altered_le_white P (fun r ↦ Even r.1.val)

/-- Parity-refined simplicity characterization on even-height (white/black) rows `R₁`. -/
theorem whiteRemovedCount_eq_add_alteredRowsEven_card_iff {k : ℕ} (P : AztecPyramidPartition k) :
    P.whiteRemovedCount = P.blackRemovedCount + P.alteredRowsEven.card ↔
      ∀ r : AztecRowIndex k, Even r.1.val → (P.rowRestriction r).IsSimple := by
  rw [blackRemovedCount_eq_sum, whiteRemovedCount_eq_sum, alteredRowsEven_def]
  exact sum_white_eq_black_add_altered_iff P (fun r ↦ Even r.1.val)

/-- Parity-refined stone-difference inequality on odd-height (yellow/blue) rows `R₂`. -/
theorem blueRemovedCount_add_alteredRowsOdd_card_le {k : ℕ} (P : AztecPyramidPartition k) :
    P.blueRemovedCount + P.alteredRowsOdd.card ≤ P.yellowRemovedCount := by
  rw [blueRemovedCount_eq_sum, yellowRemovedCount_eq_sum, alteredRowsOdd_def]
  exact sum_black_add_altered_le_white P (fun r ↦ Odd r.1.val)

/-- Parity-refined simplicity characterization on odd-height (yellow/blue) rows `R₂`. -/
theorem yellowRemovedCount_eq_add_alteredRowsOdd_card_iff {k : ℕ} (P : AztecPyramidPartition k) :
    P.yellowRemovedCount = P.blueRemovedCount + P.alteredRowsOdd.card ↔
      ∀ r : AztecRowIndex k, Odd r.1.val → (P.rowRestriction r).IsSimple := by
  rw [blueRemovedCount_eq_sum, yellowRemovedCount_eq_sum, alteredRowsOdd_def]
  exact sum_white_eq_black_add_altered_iff P (fun r ↦ Odd r.1.val)

/-- Joint 4-color stone-difference characterization of `AztecPyramidPartition.IsSimple`. -/
theorem isSimple_iff_white_and_yellow {k : ℕ} (P : AztecPyramidPartition k) :
    P.IsSimple ↔
      P.whiteRemovedCount = P.blackRemovedCount + P.alteredRowsEven.card ∧
      P.yellowRemovedCount = P.blueRemovedCount + P.alteredRowsOdd.card := by
  rw [whiteRemovedCount_eq_add_alteredRowsEven_card_iff,
    yellowRemovedCount_eq_add_alteredRowsOdd_card_iff, isSimple_iff]
  exact ⟨fun h ↦ ⟨fun r _ ↦ h r, fun r _ ↦ h r⟩,
    fun ⟨he, ho⟩ r ↦ (Nat.even_or_odd r.1.val).elim (he r) (ho r)⟩

/-- Height `h(P) = ∑_{r ∈ alteredRows} h(r)` of an Aztec diamond pyramid partition. -/
def height {k : ℕ} (P : AztecPyramidPartition k) : ℕ := ∑ r ∈ P.alteredRows, r.1.val

theorem height_def {k : ℕ} (P : AztecPyramidPartition k) :
    P.height = ∑ r ∈ P.alteredRows, r.1.val := by rfl

/-- Even-row height `h₁(P) = ∑_{r ∈ R₁(P)} h(r)`. -/
def heightEven {k : ℕ} (P : AztecPyramidPartition k) : ℕ := ∑ r ∈ P.alteredRowsEven, r.1.val

theorem heightEven_def {k : ℕ} (P : AztecPyramidPartition k) :
    P.heightEven = ∑ r ∈ P.alteredRowsEven, r.1.val := by rfl

/-- Odd-row height `h₂(P) = ∑_{r ∈ R₂(P)} h(r)`. -/
def heightOdd {k : ℕ} (P : AztecPyramidPartition k) : ℕ := ∑ r ∈ P.alteredRowsOdd, r.1.val

theorem heightOdd_def {k : ℕ} (P : AztecPyramidPartition k) :
    P.heightOdd = ∑ r ∈ P.alteredRowsOdd, r.1.val := by rfl

/-- `heightEven` and `heightOdd` sum to `height`. -/
theorem heightEven_add_heightOdd {k : ℕ} (P : AztecPyramidPartition k) :
    P.heightEven + P.heightOdd = P.height := by
  simp only [heightEven_def, heightOdd_def, height_def, alteredRowsEven_def, alteredRowsOdd_def,
    ← Nat.not_even_iff_odd]
  exact Finset.sum_filter_add_sum_filter_not _ _ _

/-- Total remaining even-layer stones across all altered rows (`x(P)`). -/
def remainingWhiteInAltered {k : ℕ} (P : AztecPyramidPartition k) : ℕ :=
  ∑ r ∈ P.alteredRows, (P.rowRestriction r).remainingWhite

theorem remainingWhiteInAltered_def {k : ℕ} (P : AztecPyramidPartition k) :
    P.remainingWhiteInAltered = ∑ r ∈ P.alteredRows, (P.rowRestriction r).remainingWhite := by rfl

/-- Total remaining odd-layer stones across all altered rows. -/
def remainingBlackInAltered {k : ℕ} (P : AztecPyramidPartition k) : ℕ :=
  ∑ r ∈ P.alteredRows, (P.rowRestriction r).remainingBlack

theorem remainingBlackInAltered_def {k : ℕ} (P : AztecPyramidPartition k) :
    P.remainingBlackInAltered = ∑ r ∈ P.alteredRows, (P.rowRestriction r).remainingBlack := by rfl

/-- Total remaining white stones across altered even-height rows `R₁(P)` (`x₁(P)`). -/
def remainingWhiteEven {k : ℕ} (P : AztecPyramidPartition k) : ℕ :=
  ∑ r ∈ P.alteredRowsEven, (P.rowRestriction r).remainingWhite

theorem remainingWhiteEven_def {k : ℕ} (P : AztecPyramidPartition k) :
    P.remainingWhiteEven = ∑ r ∈ P.alteredRowsEven, (P.rowRestriction r).remainingWhite := by rfl

/-- Total remaining black stones across altered even-height rows `R₁(P)`. -/
def remainingBlackEven {k : ℕ} (P : AztecPyramidPartition k) : ℕ :=
  ∑ r ∈ P.alteredRowsEven, (P.rowRestriction r).remainingBlack

theorem remainingBlackEven_def {k : ℕ} (P : AztecPyramidPartition k) :
    P.remainingBlackEven = ∑ r ∈ P.alteredRowsEven, (P.rowRestriction r).remainingBlack := by rfl

/-- Total remaining yellow stones across altered odd-height rows `R₂(P)` (`x₂(P)`). -/
def remainingYellowOdd {k : ℕ} (P : AztecPyramidPartition k) : ℕ :=
  ∑ r ∈ P.alteredRowsOdd, (P.rowRestriction r).remainingWhite

theorem remainingYellowOdd_def {k : ℕ} (P : AztecPyramidPartition k) :
    P.remainingYellowOdd = ∑ r ∈ P.alteredRowsOdd, (P.rowRestriction r).remainingWhite := by rfl

/-- Total remaining blue stones across altered odd-height rows `R₂(P)`. -/
def remainingBlueOdd {k : ℕ} (P : AztecPyramidPartition k) : ℕ :=
  ∑ r ∈ P.alteredRowsOdd, (P.rowRestriction r).remainingBlack

theorem remainingBlueOdd_def {k : ℕ} (P : AztecPyramidPartition k) :
    P.remainingBlueOdd = ∑ r ∈ P.alteredRowsOdd, (P.rowRestriction r).remainingBlack := by rfl

private lemma sum_remainingWhite_le_remainingBlack {k : ℕ} (P : AztecPyramidPartition k)
    (q : AztecRowIndex k → Prop) [DecidablePred q] :
    (∑ r ∈ P.alteredRows.filter q, (P.rowRestriction r).remainingWhite) ≤
      ∑ r ∈ P.alteredRows.filter q, (P.rowRestriction r).remainingBlack :=
  Finset.sum_le_sum fun r hr ↦ RowPyramidPartition.remainingWhite_le_remainingBlack_of_isAltered
    ((mem_alteredRows_iff P r).mp (Finset.mem_filter.mp hr).1)

private lemma sum_remainingWhite_eq_remainingBlack_iff {k : ℕ} (P : AztecPyramidPartition k)
    (q : AztecRowIndex k → Prop) [DecidablePred q] :
    (∑ r ∈ P.alteredRows.filter q, (P.rowRestriction r).remainingWhite) =
      (∑ r ∈ P.alteredRows.filter q, (P.rowRestriction r).remainingBlack) ↔
      ∀ r : AztecRowIndex k, q r → (P.rowRestriction r).IsSimple := by
  rw [Finset.sum_eq_sum_iff_of_le fun r hr ↦
    RowPyramidPartition.remainingWhite_le_remainingBlack_of_isAltered
      ((mem_alteredRows_iff P r).mp (Finset.mem_filter.mp hr).1)]
  refine ⟨fun heq r hqr ↦ ?_, fun hs r hr ↦ ?_⟩
  · by_cases ha : (P.rowRestriction r).IsAltered
    · exact (RowPyramidPartition.remainingWhite_eq_remainingBlack_iff_of_isAltered ha).mp
        (heq r (Finset.mem_filter.mpr ⟨(mem_alteredRows_iff P r).mpr ha, hqr⟩))
    · rw [RowPyramidPartition.isAltered_iff_ne_empty, not_not] at ha
      exact ha ▸ RowPyramidPartition.isSimple_empty _
  · rcases Finset.mem_filter.mp hr with ⟨hal, hqr⟩
    exact (RowPyramidPartition.remainingWhite_eq_remainingBlack_iff_of_isAltered
      ((mem_alteredRows_iff P r).mp hal)).mpr (hs r hqr)

/-- Remaining even-layer stones in altered rows are at most remaining odd-layer stones in altered
rows. -/
theorem remainingWhiteInAltered_le_remainingBlackInAltered {k : ℕ} (P : AztecPyramidPartition k) :
    P.remainingWhiteInAltered ≤ P.remainingBlackInAltered := by
  rw [remainingWhiteInAltered_def, remainingBlackInAltered_def]
  simpa only [Finset.filter_true] using sum_remainingWhite_le_remainingBlack P (fun _ ↦ True)

/-- Remaining even-layer and odd-layer stone counts across altered rows coincide if and only if `P`
is simple. -/
theorem remainingWhiteInAltered_eq_remainingBlackInAltered_iff {k : ℕ}
    (P : AztecPyramidPartition k) :
    P.remainingWhiteInAltered = P.remainingBlackInAltered ↔ P.IsSimple := by
  rw [remainingWhiteInAltered_def, remainingBlackInAltered_def, isSimple_iff]
  simpa only [Finset.filter_true, true_implies] using
    sum_remainingWhite_eq_remainingBlack_iff P (fun _ ↦ True)

/-- For any simple partition `P`, remaining even- and odd-layer stone counts in altered rows
coincide. -/
theorem remainingWhiteInAltered_eq_remainingBlackInAltered_of_isSimple {k : ℕ}
    {P : AztecPyramidPartition k} (hP : P.IsSimple) :
    P.remainingWhiteInAltered = P.remainingBlackInAltered :=
  (remainingWhiteInAltered_eq_remainingBlackInAltered_iff P).mpr hP

/-- Remaining white stones in `R₁(P)` are at most remaining black stones in `R₁(P)`. -/
theorem remainingWhiteEven_le_remainingBlackEven {k : ℕ} (P : AztecPyramidPartition k) :
    P.remainingWhiteEven ≤ P.remainingBlackEven := by
  rw [remainingWhiteEven_def, remainingBlackEven_def, alteredRowsEven_def]
  exact sum_remainingWhite_le_remainingBlack P (fun r ↦ Even r.1.val)

/-- Remaining white and black stone counts in `R₁(P)` coincide if and only if every even-height row
restriction is simple. -/
theorem remainingWhiteEven_eq_remainingBlackEven_iff {k : ℕ} (P : AztecPyramidPartition k) :
    P.remainingWhiteEven = P.remainingBlackEven ↔
      ∀ r : AztecRowIndex k, Even r.1.val → (P.rowRestriction r).IsSimple := by
  rw [remainingWhiteEven_def, remainingBlackEven_def, alteredRowsEven_def]
  exact sum_remainingWhite_eq_remainingBlack_iff P (fun r ↦ Even r.1.val)

/-- For any simple partition `P`, remaining white and black stone counts in `R₁(P)` coincide. -/
theorem remainingWhiteEven_eq_remainingBlackEven_of_isSimple {k : ℕ}
    {P : AztecPyramidPartition k} (hP : P.IsSimple) :
    P.remainingWhiteEven = P.remainingBlackEven :=
  (remainingWhiteEven_eq_remainingBlackEven_iff P).mpr fun r _ ↦ (isSimple_iff P).mp hP r

/-- Remaining yellow stones in `R₂(P)` are at most remaining blue stones in `R₂(P)`. -/
theorem remainingYellowOdd_le_remainingBlueOdd {k : ℕ} (P : AztecPyramidPartition k) :
    P.remainingYellowOdd ≤ P.remainingBlueOdd := by
  rw [remainingYellowOdd_def, remainingBlueOdd_def, alteredRowsOdd_def]
  exact sum_remainingWhite_le_remainingBlack P (fun r ↦ Odd r.1.val)

/-- Remaining yellow and blue stone counts in `R₂(P)` coincide if and only if every odd-height row
restriction is simple. -/
theorem remainingYellowOdd_eq_remainingBlueOdd_iff {k : ℕ} (P : AztecPyramidPartition k) :
    P.remainingYellowOdd = P.remainingBlueOdd ↔
      ∀ r : AztecRowIndex k, Odd r.1.val → (P.rowRestriction r).IsSimple := by
  rw [remainingYellowOdd_def, remainingBlueOdd_def, alteredRowsOdd_def]
  exact sum_remainingWhite_eq_remainingBlack_iff P (fun r ↦ Odd r.1.val)

/-- For any simple partition `P`, remaining yellow and blue stone counts in `R₂(P)` coincide. -/
theorem remainingYellowOdd_eq_remainingBlueOdd_of_isSimple {k : ℕ}
    {P : AztecPyramidPartition k} (hP : P.IsSimple) :
    P.remainingYellowOdd = P.remainingBlueOdd :=
  (remainingYellowOdd_eq_remainingBlueOdd_iff P).mpr fun r _ ↦ (isSimple_iff P).mp hP r

private lemma row_conservation {k : ℕ} (P : AztecPyramidPartition k)
    (q : AztecRowIndex k → Prop) [DecidablePred q] :
    (∑ r ∈ P.alteredRows.filter q, (P.rowRestriction r).remainingWhite) +
      (∑ r ∈ P.alteredRows.filter q, r.1.val) +
      (∑ r ∈ Finset.univ.filter q, (P.rowRestriction r).whiteRemoved.card) =
      (P.alteredRows.filter q).card * k := by
  rw [sum_white_over_altered, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_const_nat (f := fun _ ↦ k) (fun _ _ ↦ rfl)]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hle := (P.rowRestriction r).whiteRemoved_card_le; have hr := r.1.isLt
  rw [RowPyramidPartition.remainingWhite_def]; omega

/-- Exact row-length conservation law:
`remainingWhiteInAltered + height + |evenRemoved| = |alteredRows| * k`. -/
theorem remainingWhiteInAltered_add_height_add_evenRemoved_card {k : ℕ}
    (P : AztecPyramidPartition k) :
    P.remainingWhiteInAltered + P.height + P.evenRemoved.card = P.alteredRows.card * k := by
  rw [remainingWhiteInAltered_def, height_def, evenRemoved_card_eq_sum]
  simpa only [Finset.filter_true] using row_conservation P (fun _ ↦ True)

/-- Parity-refined conservation law on even-height rows `R₁(P)`. -/
theorem remainingWhiteEven_add_heightEven_add_whiteRemovedCount {k : ℕ}
    (P : AztecPyramidPartition k) :
    P.remainingWhiteEven + P.heightEven + P.whiteRemovedCount = P.alteredRowsEven.card * k := by
  rw [remainingWhiteEven_def, heightEven_def, whiteRemovedCount_eq_sum, alteredRowsEven_def]
  exact row_conservation P (fun r ↦ Even r.1.val)

/-- Parity-refined conservation law on odd-height rows `R₂(P)`. -/
theorem remainingYellowOdd_add_heightOdd_add_yellowRemovedCount {k : ℕ}
    (P : AztecPyramidPartition k) :
    P.remainingYellowOdd + P.heightOdd + P.yellowRemovedCount = P.alteredRowsOdd.card * k := by
  rw [remainingYellowOdd_def, heightOdd_def, yellowRemovedCount_eq_sum, alteredRowsOdd_def]
  exact row_conservation P (fun r ↦ Odd r.1.val)

/-- Upper bound `|evenRemoved| ≤ |alteredRows| * k` on stones removed across altered rows. -/
theorem evenRemoved_card_le_alteredRows_card_mul {k : ℕ} (P : AztecPyramidPartition k) :
    P.evenRemoved.card ≤ P.alteredRows.card * k := by
  have := P.remainingWhiteInAltered_add_height_add_evenRemoved_card; omega

/-- Parity-refined upper bound `whiteRemovedCount ≤ |R₁(P)| * k`. -/
theorem whiteRemovedCount_le_alteredRowsEven_card_mul {k : ℕ} (P : AztecPyramidPartition k) :
    P.whiteRemovedCount ≤ P.alteredRowsEven.card * k := by
  have := P.remainingWhiteEven_add_heightEven_add_whiteRemovedCount; omega

/-- Parity-refined upper bound `yellowRemovedCount ≤ |R₂(P)| * k`. -/
theorem yellowRemovedCount_le_alteredRowsOdd_card_mul {k : ℕ} (P : AztecPyramidPartition k) :
    P.yellowRemovedCount ≤ P.alteredRowsOdd.card * k := by
  have := P.remainingYellowOdd_add_heightOdd_add_yellowRemovedCount; omega

end AztecPyramidPartition

/-! ### 2-Color and 4-Color Aztec Diamond Generating Functions -/

/-- 2-color Aztec diamond pyramid generating function
`∑_P y₀^{|evenRemoved|} y₁^{|oddRemoved|}`. -/
def aztecGenFun2 {R : Type*} [CommSemiring R] (k : ℕ) (y₀ y₁ : R) : R :=
  ∑ P : AztecPyramidPartition k, y₀ ^ P.evenRemoved.card * y₁ ^ P.oddRemoved.card

theorem aztecGenFun2_def {R : Type*} [CommSemiring R] (k : ℕ) (y₀ y₁ : R) :
    aztecGenFun2 k y₀ y₁ =
      ∑ P : AztecPyramidPartition k, y₀ ^ P.evenRemoved.card * y₁ ^ P.oddRemoved.card := by rfl

/-- 4-color Aztec diamond pyramid generating function
`∑_P y₀^{yellow} y₁^{white} y₂^{blue} y₃^{black}`. -/
def aztecGenFun4 {R : Type*} [CommSemiring R] (k : ℕ) (y₀ y₁ y₂ y₃ : R) : R :=
  ∑ P : AztecPyramidPartition k,
    y₀ ^ P.yellowRemovedCount * y₁ ^ P.whiteRemovedCount *
      y₂ ^ P.blueRemovedCount * y₃ ^ P.blackRemovedCount

theorem aztecGenFun4_def {R : Type*} [CommSemiring R] (k : ℕ) (y₀ y₁ y₂ y₃ : R) :
    aztecGenFun4 k y₀ y₁ y₂ y₃ =
      ∑ P : AztecPyramidPartition k,
        y₀ ^ P.yellowRemovedCount * y₁ ^ P.whiteRemovedCount *
          y₂ ^ P.blueRemovedCount * y₃ ^ P.blackRemovedCount := by rfl

/-- Ring homomorphisms commute with `aztecGenFun2`. -/
theorem map_aztecGenFun2 {R S F : Type*} [CommSemiring R] [CommSemiring S]
    [FunLike F R S] [RingHomClass F R S] (f : F) (k : ℕ) (y₀ y₁ : R) :
    f (aztecGenFun2 k y₀ y₁) = aztecGenFun2 k (f y₀) (f y₁) := by
  simp only [aztecGenFun2_def, map_sum, map_mul, map_pow]

/-- Ring homomorphisms commute with `aztecGenFun4`. -/
theorem map_aztecGenFun4 {R S F : Type*} [CommSemiring R] [CommSemiring S]
    [FunLike F R S] [RingHomClass F R S] (f : F) (k : ℕ) (y₀ y₁ y₂ y₃ : R) :
    f (aztecGenFun4 k y₀ y₁ y₂ y₃) = aztecGenFun4 k (f y₀) (f y₁) (f y₂) (f y₃) := by
  simp only [aztecGenFun4_def, map_sum, map_mul, map_pow]

/-- Folding variables `(y₀, y₀, y₁, y₁)` collapses the 4-color generating function `aztecGenFun4`
to the 2-color generating function `aztecGenFun2`. -/
theorem aztecGenFun4_fold {R : Type*} [CommSemiring R] (k : ℕ) (y₀ y₁ : R) :
    aztecGenFun4 k y₀ y₀ y₁ y₁ = aztecGenFun2 k y₀ y₁ := by
  rw [aztecGenFun4_def, aztecGenFun2_def]
  refine Finset.sum_congr rfl fun P _ ↦ ?_
  rw [← pow_add, add_comm P.yellowRemovedCount, P.whiteRemovedCount_add_yellowRemovedCount,
    mul_assoc, ← pow_add, add_comm P.blueRemovedCount, P.blackRemovedCount_add_blueRemovedCount]

@[simp, grind =]
theorem aztecGenFun4_zero {R : Type*} [CommSemiring R] (y₀ y₁ y₂ y₃ : R) :
    aztecGenFun4 0 y₀ y₁ y₂ y₃ = 1 := by
  rw [aztecGenFun4_def, Fintype.sum_unique]
  simp only [AztecPyramidPartition.default_eq_empty,
    AztecPyramidPartition.empty_yellowRemovedCount, AztecPyramidPartition.empty_whiteRemovedCount,
    AztecPyramidPartition.empty_blueRemovedCount, AztecPyramidPartition.empty_blackRemovedCount,
    pow_zero, mul_one]

@[simp, grind =]
theorem aztecGenFun2_zero {R : Type*} [CommSemiring R] (y₀ y₁ : R) :
    aztecGenFun2 0 y₀ y₁ = 1 := by rw [← aztecGenFun4_fold, aztecGenFun4_zero]

private def singleTopAztec1 : AztecPyramidPartition 1 where
  evenRemoved := Finset.univ
  oddRemoved := ∅
  is_intra_stable h := Fin.elim0 h
  is_inter_stable h := Fin.elim0 h

@[simp, grind =]
theorem aztecGenFun4_one {R : Type*} [CommSemiring R] (y₀ y₁ y₂ y₃ : R) :
    aztecGenFun4 1 y₀ y₁ y₂ y₃ = 1 + y₁ := by
  have huniv : (Finset.univ : Finset (AztecPyramidPartition 1)) =
      {AztecPyramidPartition.empty 1, singleTopAztec1} := by
    ext P; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    by_cases hs : (⟨⟨0, 0⟩, 0⟩ : AztecEvenStone 1) ∈ P.evenRemoved
    · right; ext s
      · rcases s with ⟨⟨h, j⟩, i⟩; fin_cases h; fin_cases j; fin_cases i
        exact iff_of_true hs (Finset.mem_univ _)
      · exact Fin.elim0 s.1
    · left; rw [AztecPyramidPartition.eq_empty_iff_evenRemoved_eq_empty,
        Finset.eq_empty_iff_forall_notMem]
      rintro ⟨⟨h, j⟩, i⟩; fin_cases h; fin_cases j; fin_cases i; exact hs
  have hne : AztecPyramidPartition.empty 1 ≠ singleTopAztec1 := fun h ↦ by
    have hm := congrArg (fun P ↦ (⟨⟨0, 0⟩, 0⟩ : AztecEvenStone 1) ∈ P.evenRemoved) h
    simp only [AztecPyramidPartition.empty_evenRemoved, Finset.notMem_empty, singleTopAztec1,
      Finset.mem_univ, eq_iff_iff, false_iff, not_true_eq_false] at hm
  have hunivE : (Finset.univ : Finset (AztecEvenStone 1)) = {⟨⟨0, 0⟩, 0⟩} := by
    ext ⟨⟨h, j⟩, i⟩; fin_cases h; fin_cases j; fin_cases i; simp
  have hw : singleTopAztec1.whiteRemovedCount = 1 := by
    simp [AztecPyramidPartition.whiteRemovedCount_def, singleTopAztec1, hunivE]
  have hy : singleTopAztec1.yellowRemovedCount = 0 := by
    simp [AztecPyramidPartition.yellowRemovedCount_def, singleTopAztec1, hunivE]
  have hbl : singleTopAztec1.blueRemovedCount = 0 := by
    simp [AztecPyramidPartition.blueRemovedCount_def, singleTopAztec1]
  have hbk : singleTopAztec1.blackRemovedCount = 0 := by
    simp [AztecPyramidPartition.blackRemovedCount_def, singleTopAztec1]
  rw [aztecGenFun4_def, huniv, Finset.sum_pair hne]
  simp only [AztecPyramidPartition.empty_yellowRemovedCount,
    AztecPyramidPartition.empty_whiteRemovedCount, AztecPyramidPartition.empty_blueRemovedCount,
    AztecPyramidPartition.empty_blackRemovedCount, hw, hy, hbl, hbk, pow_zero, pow_one, mul_one,
    one_mul]

@[simp, grind =]
theorem aztecGenFun2_one {R : Type*} [CommSemiring R] (y₀ y₁ : R) :
    aztecGenFun2 1 y₀ y₁ = 1 + y₀ := by rw [← aztecGenFun4_fold, aztecGenFun4_one]

end Combinatorics
