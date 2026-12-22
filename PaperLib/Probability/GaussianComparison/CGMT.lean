module

public import PaperLib.Optimization.GameTheory.ZeroSum
public import PaperLib.Probability.GaussianComparison.Gordon

import PaperLib.Optimization.Minimax.SionMinimax
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Gaussian.Symmetry

/-!
# The Convex Gaussian Min-Max Theorem and Nonconvex Sharpness

This module establishes the Convex Gaussian Min-Max Theorem (CGMT) for `gordonPrimalVal` and
`gordonAuxVal` on nonempty compact convex sets, global Lipschitz bounds and continuity, and a
$1 \times 1$ nonconvex counterexample to upper-tail CGMT.

## Main declarations

* `ProbabilityTheory.gordonMinMax_eq_minimaxValue`,
  `ProbabilityTheory.gordonMinMax_weak_swap`,
  `ProbabilityTheory.gordonMinMax_weak_swap_of_isCompact`,
  `ProbabilityTheory.gordonMinMax_eq_maximinValue_of_convexOn_concaveOn`,
  `ProbabilityTheory.gordonMinMax_eq_iSup_iInf_of_convexOn_concaveOn`,
  `ProbabilityTheory.neg_gordonMinMax_eq_swap_of_convexOn_concaveOn`: weak and convex--concave
  compact minimax duality for `gordonMinMax`.
* `ProbabilityTheory.abs_gordonPrimalVal_sub_le`,
  `ProbabilityTheory.lipschitzWith_gordonPrimalVal`,
  `ProbabilityTheory.abs_gordonAuxVal_sub_le`,
  `ProbabilityTheory.lipschitzWith_gordonAuxVal`,
  `ProbabilityTheory.continuous_gordonPrimalVal_of_isCompact`,
  `ProbabilityTheory.continuous_gordonAuxVal_of_isCompact`: global Frobenius and Euclidean
  Lipschitz bounds and continuity for `gordonPrimalVal` and `gordonAuxVal`.
* `ProbabilityTheory.cgmt_measureReal_gt_le`,
  `ProbabilityTheory.cgmt_measureReal_ge_le`,
  `ProbabilityTheory.cgmt_measureReal_abs_sub_gt_le`,
  `ProbabilityTheory.cgmt_measureReal_abs_sub_ge_le`: Convex Gaussian Min-Max Theorem for upper
  tails and two-sided concentration transfer.
* `ProbabilityTheory.cgmt_nonconvex_upper_tail_counterexample`: $1 \times 1$ nonconvex
  sharpness counterexample showing failure of the upper-tail CGMT bound when `Convex ℝ S_x` is
  dropped.

## References

* Mihailo Stojnic, *Exact objectives of random linear programs and mean widths of random
  polyhedrons*, arXiv:2403.03637 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators Matrix NNReal RealInnerProductSpace Topology

namespace ProbabilityTheory

/-! ### Compact minimax duality for `gordonMinMax` -/

section MinimaxDuality

private lemma iSup_subtype_eq_sSup_image {β : Type*} (S_y : Set β) (f : β → ℝ) :
    (⨆ y : S_y, f y.val) = sSup (f '' S_y) := by
  rw [iSup]; congr 1; ext r; simp

private lemma iInf_subtype_eq_sInf_image {α : Type*} (S_x : Set α) (g : α → ℝ) :
    (⨅ x : S_x, g x.val) = sInf (g '' S_x) := by
  rw [iInf]; congr 1; ext r; simp

/-- `gordonMinMax S_x S_y L` coincides unconditionally with `GameTheory.minimaxValue S_x S_y L`. -/
theorem gordonMinMax_eq_minimaxValue {α β : Type*} (S_x : Set α) (S_y : Set β)
    (L : α → β → ℝ) :
    gordonMinMax S_x S_y L = GameTheory.minimaxValue S_x S_y L := by
  rw [gordonMinMax_def, GameTheory.minimaxValue_def, iInf]
  congr 1; ext r
  simp only [Set.mem_range, Subtype.exists, Set.mem_image, exists_prop]
  refine ⟨fun ⟨x, hx, h⟩ ↦ ⟨x, hx, (iSup_subtype_eq_sSup_image S_y (L x)).symm.trans h⟩,
    fun ⟨x, hx, h⟩ ↦ ⟨x, hx, (iSup_subtype_eq_sSup_image S_y (L x)).trans h⟩⟩

private lemma maximinValue_eq_iSup_iInf {α β : Type*} (S_x : Set α) (S_y : Set β)
    (L : α → β → ℝ) :
    GameTheory.maximinValue S_x S_y L = ⨆ y : S_y, ⨅ x : S_x, L x.val y.val := by
  rw [GameTheory.maximinValue_def, iSup]
  congr 1; ext r
  simp only [Set.mem_image, Set.mem_range, Subtype.exists, exists_prop]
  refine ⟨fun ⟨y, hy, h⟩ ↦ ⟨y, hy, (iInf_subtype_eq_sInf_image S_x (fun x ↦ L x y)).trans h⟩,
    fun ⟨y, hy, h⟩ ↦ ⟨y, hy, (iInf_subtype_eq_sInf_image S_x (fun x ↦ L x y)).symm.trans h⟩⟩

private lemma neg_sSup_image {α : Type*} {S : Set α} (hS : S.Nonempty) {f : α → ℝ}
    (hf : BddAbove (f '' S)) :
    -sSup (f '' S) = sInf ((fun x ↦ -f x) '' S) := by
  have hne_neg : ((fun x ↦ -f x) '' S).Nonempty := hS.image _
  have hbdd_neg : BddBelow ((fun x ↦ -f x) '' S) := by
    obtain ⟨B, hB⟩ := hf
    refine ⟨-B, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact neg_le_neg (hB ⟨x, hx, rfl⟩)
  refine le_antisymm ?_ ?_
  · refine le_csInf hne_neg ?_
    rintro _ ⟨x, hx, rfl⟩
    exact neg_le_neg (le_csSup hf ⟨x, hx, rfl⟩)
  · rw [le_neg]
    refine csSup_le (hS.image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    exact le_neg.mp (csInf_le hbdd_neg ⟨x, hx, rfl⟩)

private lemma neg_sInf_image {α : Type*} {S : Set α} (hS : S.Nonempty) {f : α → ℝ}
    (hf : BddBelow (f '' S)) :
    -sInf (f '' S) = sSup ((fun x ↦ -f x) '' S) := by
  have hne_neg : ((fun x ↦ -f x) '' S).Nonempty := hS.image _
  have hbdd_neg : BddAbove ((fun x ↦ -f x) '' S) := by
    obtain ⟨b, hb⟩ := hf
    refine ⟨-b, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact neg_le_neg (hb ⟨x, hx, rfl⟩)
  refine le_antisymm ?_ ?_
  · rw [neg_le]
    refine le_csInf (hS.image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    exact neg_le.mp (le_csSup hbdd_neg ⟨x, hx, rfl⟩)
  · refine csSup_le hne_neg ?_
    rintro _ ⟨x, hx, rfl⟩
    exact neg_le_neg (csInf_le hf ⟨x, hx, rfl⟩)

private lemma neg_gordonMinMax_eq_maximinValue {α β : Type*}
    {S_x : Set α} {S_y : Set β} (hSx : S_x.Nonempty) (hSy : S_y.Nonempty)
    (L : α → β → ℝ)
    (hbdd_below : ∀ y ∈ S_y, BddBelow ((fun x ↦ L x y) '' S_x))
    (hbdd_above : ∀ x ∈ S_x, BddAbove ((fun y ↦ L x y) '' S_y)) :
    -gordonMinMax S_x S_y L = GameTheory.maximinValue S_y S_x (fun y x ↦ -L x y) := by
  have ⟨y₀, hy₀⟩ := hSy
  have houter : BddBelow ((fun x ↦ sSup ((fun y ↦ L x y) '' S_y)) '' S_x) := by
    refine ⟨sInf ((fun x ↦ L x y₀) '' S_x), ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact (csInf_le (hbdd_below y₀ hy₀) ⟨x, hx, rfl⟩).trans
      (le_csSup (hbdd_above x hx) ⟨y₀, hy₀, rfl⟩)
  rw [gordonMinMax_eq_minimaxValue, GameTheory.minimaxValue_def,
    neg_sInf_image hSx houter, GameTheory.maximinValue_def]
  congr 1; ext r
  simp only [Set.mem_image]
  constructor
  · rintro ⟨x, hx, h⟩
    exact ⟨x, hx, (neg_sSup_image hSy (hbdd_above x hx)).symm.trans h⟩
  · rintro ⟨x, hx, h⟩
    exact ⟨x, hx, (neg_sSup_image hSy (hbdd_above x hx)).trans h⟩

private lemma neg_maximinValue_eq_gordonMinMax {α β : Type*}
    {S_x : Set α} {S_y : Set β} (hSx : S_x.Nonempty) (hSy : S_y.Nonempty)
    (L : α → β → ℝ)
    (hbdd_below : ∀ y ∈ S_y, BddBelow ((fun x ↦ L x y) '' S_x))
    (hbdd_above : ∀ x ∈ S_x, BddAbove ((fun y ↦ L x y) '' S_y)) :
    -GameTheory.maximinValue S_x S_y L = gordonMinMax S_y S_x (fun y x ↦ -L x y) := by
  have ⟨x₀, hx₀⟩ := hSx
  have houter : BddAbove ((fun y ↦ sInf ((fun x ↦ L x y) '' S_x)) '' S_y) := by
    refine ⟨sSup ((fun y ↦ L x₀ y) '' S_y), ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact (csInf_le (hbdd_below y hy) ⟨x₀, hx₀, rfl⟩).trans
      (le_csSup (hbdd_above x₀ hx₀) ⟨y, hy, rfl⟩)
  rw [GameTheory.maximinValue_def, neg_sSup_image hSy houter,
    gordonMinMax_eq_minimaxValue, GameTheory.minimaxValue_def]
  congr 1; ext r
  simp only [Set.mem_image]
  constructor
  · rintro ⟨y, hy, h⟩
    exact ⟨y, hy, (neg_sInf_image hSx (hbdd_below y hy)).symm.trans h⟩
  · rintro ⟨y, hy, h⟩
    exact ⟨y, hy, (neg_sInf_image hSx (hbdd_below y hy)).trans h⟩

private lemma bdd_of_continuousOn_compact {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    {S_x : Set α} {S_y : Set β} (hSx : IsCompact S_x) (hSy : IsCompact S_y)
    {L : α → β → ℝ} (hcont_x : ∀ y ∈ S_y, ContinuousOn (fun x ↦ L x y) S_x)
    (hcont_y : ∀ x ∈ S_x, ContinuousOn (fun y ↦ L x y) S_y) :
    (∀ y ∈ S_y, BddBelow ((fun x ↦ L x y) '' S_x)) ∧
      (∀ x ∈ S_x, BddAbove ((fun y ↦ L x y) '' S_y)) :=
  ⟨fun y hy ↦ (hSx.image_of_continuousOn (hcont_x y hy)).bddBelow,
    fun x hx ↦ (hSy.image_of_continuousOn (hcont_y x hx)).bddAbove⟩

/-- Weak minimax swap inequality for `gordonMinMax`: under column lower boundedness and row
upper boundedness on nonempty sets, `GameTheory.maximinValue S_x S_y L ≤ gordonMinMax S_x S_y L`. -/
theorem gordonMinMax_weak_swap {α β : Type*} {S_x : Set α} {S_y : Set β}
    (hSx : S_x.Nonempty) (hSy : S_y.Nonempty) {L : α → β → ℝ}
    (hbdd_below : ∀ y ∈ S_y, BddBelow ((fun x ↦ L x y) '' S_x))
    (hbdd_above : ∀ x ∈ S_x, BddAbove ((fun y ↦ L x y) '' S_y)) :
    GameTheory.maximinValue S_x S_y L ≤ gordonMinMax S_x S_y L :=
  (GameTheory.maximinValue_le_minimaxValue hSx hSy hbdd_below hbdd_above).trans_eq
    (gordonMinMax_eq_minimaxValue S_x S_y L).symm

/-- Weak minimax swap inequality for `gordonMinMax` on nonempty compact sets with separately
continuous kernels. -/
theorem gordonMinMax_weak_swap_of_isCompact {α β : Type*}
    [TopologicalSpace α] [TopologicalSpace β] {S_x : Set α} {S_y : Set β}
    (hSx_ne : S_x.Nonempty) (hSx : IsCompact S_x)
    (hSy_ne : S_y.Nonempty) (hSy : IsCompact S_y) {L : α → β → ℝ}
    (hcont_x : ∀ y ∈ S_y, ContinuousOn (fun x ↦ L x y) S_x)
    (hcont_y : ∀ x ∈ S_x, ContinuousOn (fun y ↦ L x y) S_y) :
    GameTheory.maximinValue S_x S_y L ≤ gordonMinMax S_x S_y L := by
  obtain ⟨hbdd_below, hbdd_above⟩ := bdd_of_continuousOn_compact hSx hSy hcont_x hcont_y
  exact gordonMinMax_weak_swap hSx_ne hSy_ne hbdd_below hbdd_above

private lemma neg_gordonMinMax_le_swap_of_isCompact {α β : Type*}
    [TopologicalSpace α] [TopologicalSpace β] {S_x : Set α} {S_y : Set β}
    (hSx_ne : S_x.Nonempty) (hSx : IsCompact S_x)
    (hSy_ne : S_y.Nonempty) (hSy : IsCompact S_y) {L : α → β → ℝ}
    (hcont_x : ∀ y ∈ S_y, ContinuousOn (fun x ↦ L x y) S_x)
    (hcont_y : ∀ x ∈ S_x, ContinuousOn (fun y ↦ L x y) S_y) :
    -gordonMinMax S_x S_y L ≤ gordonMinMax S_y S_x (fun y x ↦ -L x y) := by
  obtain ⟨hbdd_below, hbdd_above⟩ := bdd_of_continuousOn_compact hSx hSy hcont_x hcont_y
  rw [neg_gordonMinMax_eq_maximinValue hSx_ne hSy_ne L hbdd_below hbdd_above]
  refine gordonMinMax_weak_swap_of_isCompact hSy_ne hSy hSx_ne hSx
    (fun x hx ↦ (hcont_y x hx).neg) (fun y hy ↦ (hcont_x y hy).neg)

/-- **Compact convex--concave minimax equality for `gordonMinMax`**: on nonempty compact sets
$S_x \subseteq E$ and $S_y \subseteq F$ in real topological vector spaces, any separately
continuous convex--concave kernel $L$ satisfies
`gordonMinMax S_x S_y L = GameTheory.maximinValue S_x S_y L`. -/
theorem gordonMinMax_eq_maximinValue_of_convexOn_concaveOn
    {E F : Type*}
    [TopologicalSpace E] [AddCommGroup E] [Module ℝ E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E]
    [TopologicalSpace F] [AddCommGroup F] [Module ℝ F] [IsTopologicalAddGroup F]
    [ContinuousSMul ℝ F]
    {S_x : Set E} {S_y : Set F}
    (hSx_ne : S_x.Nonempty) (hSx : IsCompact S_x)
    (hSy_ne : S_y.Nonempty) (hSy : IsCompact S_y) {L : E → F → ℝ}
    (hcont_x : ∀ y ∈ S_y, ContinuousOn (fun x ↦ L x y) S_x)
    (hconv : ∀ y ∈ S_y, ConvexOn ℝ S_x (fun x ↦ L x y))
    (hcont_y : ∀ x ∈ S_x, ContinuousOn (fun y ↦ L x y) S_y)
    (hconc : ∀ x ∈ S_x, ConcaveOn ℝ S_y (fun y ↦ L x y)) :
    gordonMinMax S_x S_y L = GameTheory.maximinValue S_x S_y L := by
  obtain ⟨hbdd_below, _⟩ := bdd_of_continuousOn_compact hSx hSy hcont_x hcont_y
  rw [gordonMinMax_eq_minimaxValue]
  exact (Optimization.maximinValue_eq_minimaxValue_of_convexOn_concaveOn
    hSx_ne hSy_ne hSy hbdd_below hcont_x hconv hcont_y hconc).symm

/-- **Compact convex--concave minimax equality for `gordonMinMax` in subtype `⨆`/`⨅` form**. -/
theorem gordonMinMax_eq_iSup_iInf_of_convexOn_concaveOn
    {E F : Type*}
    [TopologicalSpace E] [AddCommGroup E] [Module ℝ E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E]
    [TopologicalSpace F] [AddCommGroup F] [Module ℝ F] [IsTopologicalAddGroup F]
    [ContinuousSMul ℝ F]
    {S_x : Set E} {S_y : Set F}
    (hSx_ne : S_x.Nonempty) (hSx : IsCompact S_x)
    (hSy_ne : S_y.Nonempty) (hSy : IsCompact S_y) {L : E → F → ℝ}
    (hcont_x : ∀ y ∈ S_y, ContinuousOn (fun x ↦ L x y) S_x)
    (hconv : ∀ y ∈ S_y, ConvexOn ℝ S_x (fun x ↦ L x y))
    (hcont_y : ∀ x ∈ S_x, ContinuousOn (fun y ↦ L x y) S_y)
    (hconc : ∀ x ∈ S_x, ConcaveOn ℝ S_y (fun y ↦ L x y)) :
    gordonMinMax S_x S_y L = ⨆ y : S_y, ⨅ x : S_x, L x.val y.val :=
  (gordonMinMax_eq_maximinValue_of_convexOn_concaveOn
    hSx_ne hSx hSy_ne hSy hcont_x hconv hcont_y hconc).trans
    (maximinValue_eq_iSup_iInf S_x S_y L)

/-- **Negated minimax order-reversal identity**: under compact convex--concave minimax duality,
`-gordonMinMax S_x S_y L = gordonMinMax S_y S_x (fun y x ↦ -L x y)`. -/
theorem neg_gordonMinMax_eq_swap_of_convexOn_concaveOn
    {E F : Type*}
    [TopologicalSpace E] [AddCommGroup E] [Module ℝ E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E]
    [TopologicalSpace F] [AddCommGroup F] [Module ℝ F] [IsTopologicalAddGroup F]
    [ContinuousSMul ℝ F]
    {S_x : Set E} {S_y : Set F}
    (hSx_ne : S_x.Nonempty) (hSx : IsCompact S_x)
    (hSy_ne : S_y.Nonempty) (hSy : IsCompact S_y) {L : E → F → ℝ}
    (hcont_x : ∀ y ∈ S_y, ContinuousOn (fun x ↦ L x y) S_x)
    (hconv : ∀ y ∈ S_y, ConvexOn ℝ S_x (fun x ↦ L x y))
    (hcont_y : ∀ x ∈ S_x, ContinuousOn (fun y ↦ L x y) S_y)
    (hconc : ∀ x ∈ S_x, ConcaveOn ℝ S_y (fun y ↦ L x y)) :
    -gordonMinMax S_x S_y L = gordonMinMax S_y S_x (fun y x ↦ -L x y) := by
  obtain ⟨hbdd_below, hbdd_above⟩ := bdd_of_continuousOn_compact hSx hSy hcont_x hcont_y
  rw [gordonMinMax_eq_maximinValue_of_convexOn_concaveOn
    hSx_ne hSx hSy_ne hSy hcont_x hconv hcont_y hconc]
  exact neg_maximinValue_eq_gordonMinMax hSx_ne hSy_ne L hbdd_below hbdd_above

end MinimaxDuality

/-! ### Global Lipschitz continuity and regularity of `gordonPrimalVal` and `gordonAuxVal` -/

section GlobalLipschitz

private lemma bdd_of_abs_le' {α β : Type*} {S_x : Set α} {S_y : Set β}
    (hSy : S_y.Nonempty) {L : α → β → ℝ} {M : ℝ}
    (hM : ∀ x ∈ S_x, ∀ y ∈ S_y, |L x y| ≤ M) :
    (∀ x ∈ S_x, BddAbove (Set.range fun y : S_y ↦ L x y)) ∧
      BddBelow (Set.range fun x : S_x ↦ ⨆ y : S_y, L x y) := by
  have hb : ∀ x ∈ S_x, BddAbove (Set.range fun y : S_y ↦ L x y) := fun x hx ↦
    ⟨M, Set.forall_mem_range.mpr fun y ↦ (abs_le.mp (hM x hx y.val y.property)).2⟩
  obtain ⟨y₀, hy₀⟩ := hSy
  refine ⟨hb, ⟨-M, Set.forall_mem_range.mpr fun x ↦ ?_⟩⟩
  exact (abs_le.mp (hM x.val x.property y₀ hy₀)).1.trans (le_ciSup (hb x.val x.property) ⟨y₀, hy₀⟩)

private lemma abs_gordonMinMax_sub_le' {α β : Type*} {S_x : Set α} {S_y : Set β}
    (hSx : S_x.Nonempty) (hSy : S_y.Nonempty) {L₁ L₂ : α → β → ℝ}
    {M₁ M₂ δ : ℝ} (hM1 : ∀ x ∈ S_x, ∀ y ∈ S_y, |L₁ x y| ≤ M₁)
    (hM2 : ∀ x ∈ S_x, ∀ y ∈ S_y, |L₂ x y| ≤ M₂)
    (hδ : ∀ x ∈ S_x, ∀ y ∈ S_y, |L₁ x y - L₂ x y| ≤ δ) :
    |gordonMinMax S_x S_y L₁ - gordonMinMax S_x S_y L₂| ≤ δ := by
  have : Nonempty S_x := hSx.to_subtype; have : Nonempty S_y := hSy.to_subtype
  obtain ⟨hb1, hl1⟩ := bdd_of_abs_le' hSy hM1; obtain ⟨hb2, hl2⟩ := bdd_of_abs_le' hSy hM2
  have hle : ∀ {A B : α → β → ℝ},
      (∀ x ∈ S_x, BddAbove (Set.range fun y : S_y ↦ B x y)) →
      BddBelow (Set.range fun x : S_x ↦ ⨆ y : S_y, A x y) →
      (∀ x ∈ S_x, ∀ y ∈ S_y, A x y ≤ B x y + δ) →
      gordonMinMax S_x S_y A - gordonMinMax S_x S_y B ≤ δ := by
    intro A B hB hlA hAB
    have hlow : gordonMinMax S_x S_y A - δ ≤ gordonMinMax S_x S_y B :=
      le_ciInf fun x ↦ sub_le_iff_le_add.mpr <| (ciInf_le hlA x).trans <|
        ciSup_le fun y ↦ (hAB x.val x.property y.val y.property).trans <| by
          have := le_ciSup (hB x.val x.property) y; linarith
    linarith
  refine abs_sub_le_iff.mpr ⟨hle hb2 hl1 fun x hx y hy ↦ ?_, hle hb1 hl2 fun x hx y hy ↦ ?_⟩
  · linarith [(abs_le.mp (hδ x hx y hy)).2]
  · linarith [(abs_le.mp (hδ x hx y hy)).1]

private lemma continuous_primalInner {m n : ℕ} (G : Matrix (Fin m) (Fin n) ℝ) :
    Continuous (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
      ⟪q.2, WithLp.toLp 2 (G *ᵥ q.1.ofLp)⟫) := by
  have heq : (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
      ⟪q.2, WithLp.toLp 2 (G *ᵥ q.1.ofLp)⟫) =
      fun q ↦ ∑ i : Fin m, (∑ j : Fin n, G i j * q.1 j) * q.2 i := by
    ext q; simp [PiLp.inner_apply, Matrix.mulVec, dotProduct]
  rw [heq]; fun_prop

private lemma continuous_auxInner {m n : ℕ} (g : Fin m → ℝ) (h : Fin n → ℝ) :
    Continuous (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
      ‖q.1‖ * ⟪q.2, WithLp.toLp 2 g⟫ + ‖q.2‖ * ⟪q.1, WithLp.toLp 2 h⟫) := by
  have heq : (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
      ‖q.1‖ * ⟪q.2, WithLp.toLp 2 g⟫ + ‖q.2‖ * ⟪q.1, WithLp.toLp 2 h⟫) =
      fun q ↦ ‖q.1‖ * ∑ i : Fin m, g i * q.2 i + ‖q.2‖ * ∑ j : Fin n, h j * q.1 j := by
    ext q; simp [PiLp.inner_apply]
  rw [heq]; fun_prop

private lemma abs_primalKernel_sub_frob_le {m n : ℕ}
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    {R_x R_y : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R_x)
    {y : EuclideanSpace ℝ (Fin m)} (hy : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) R_y)
    (G G' : Matrix (Fin m) (Fin n) ℝ) :
    |gordonPrimalKernel ψ G x y - gordonPrimalKernel ψ G' x y| ≤
      R_x * R_y * √(∑ i : Fin m, ∑ j : Fin n, (G i j - G' i j) ^ 2) := by
  let u : EuclideanSpace ℝ (Fin m × Fin n) := WithLp.toLp 2 fun p : Fin m × Fin n ↦ y p.1 * x p.2
  let v : EuclideanSpace ℝ (Fin m × Fin n) :=
    WithLp.toLp 2 fun p : Fin m × Fin n ↦ G p.1 p.2 - G' p.1 p.2
  have hdiff : gordonPrimalKernel ψ G x y - gordonPrimalKernel ψ G' x y = ⟪u, v⟫ := by
    simp only [gordonPrimalKernel_def, add_sub_add_right_eq_sub, PiLp.inner_apply,
      RCLike.inner_apply, starRingEnd_apply, star_trivial, u, v, Matrix.mulVec, dotProduct,
      Fintype.sum_prod_type]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hu_norm : ‖u‖ = ‖x‖ * ‖y‖ := by
    have hsq : ‖u‖ ^ 2 = (‖x‖ * ‖y‖) ^ 2 := by
      simp only [u, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, Fintype.sum_prod_type,
        mul_pow]
      rw [← Finset.sum_mul_sum, mul_comm (∑ i : Fin m, y i ^ 2)]
    exact sq_eq_sq₀ (norm_nonneg u) (mul_nonneg (norm_nonneg x) (norm_nonneg y)) |>.mp hsq
  have hv_norm : ‖v‖ = √(∑ i : Fin m, ∑ j : Fin n, (G i j - G' i j) ^ 2) := by
    simp only [v, EuclideanSpace.norm_eq, Real.norm_eq_abs, sq_abs, Fintype.sum_prod_type]
  have hx_le : ‖x‖ ≤ R_x := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
  have hy_le : ‖y‖ ≤ R_y := by simpa [Metric.mem_closedBall, dist_zero_right] using hy
  have hxy_le : ‖x‖ * ‖y‖ ≤ R_x * R_y :=
    mul_le_mul hx_le hy_le (norm_nonneg y) ((norm_nonneg x).trans hx_le)
  rw [hdiff]
  calc |⟪u, v⟫| ≤ ‖u‖ * ‖v‖ := abs_real_inner_le_norm u v
    _ = (‖x‖ * ‖y‖) * √(∑ i : Fin m, ∑ j : Fin n, (G i j - G' i j) ^ 2) := by
        rw [hu_norm, hv_norm]
    _ ≤ R_x * R_y * √(∑ i : Fin m, ∑ j : Fin n, (G i j - G' i j) ^ 2) :=
        mul_le_mul_of_nonneg_right hxy_le (Real.sqrt_nonneg _)

private lemma abs_auxKernel_sub_eucl_le {m n : ℕ}
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    {R_x R_y : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R_x)
    {y : EuclideanSpace ℝ (Fin m)} (hy : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) R_y)
    (g g' : Fin m → ℝ) (h h' : Fin n → ℝ) :
    |gordonAuxKernel ψ g h x y - gordonAuxKernel ψ g' h' x y| ≤
      √2 * R_x * R_y * √((∑ i : Fin m, (g i - g' i) ^ 2) + ∑ j : Fin n, (h j - h' j) ^ 2) := by
  let u : EuclideanSpace ℝ (Fin m ⊕ Fin n) :=
    WithLp.toLp 2 (Sum.elim (fun i ↦ ‖x‖ * y i) (fun j ↦ ‖y‖ * x j))
  let v : EuclideanSpace ℝ (Fin m ⊕ Fin n) :=
    WithLp.toLp 2 (Sum.elim (fun i ↦ g i - g' i) (fun j ↦ h j - h' j))
  have hdiff : gordonAuxKernel ψ g h x y - gordonAuxKernel ψ g' h' x y = ⟪u, v⟫ := by
    simp only [gordonAuxKernel_def, add_sub_add_right_eq_sub, PiLp.inner_apply,
      RCLike.inner_apply, starRingEnd_apply, star_trivial, u, v, Fintype.sum_sum_type,
      Sum.elim_inl, Sum.elim_inr]
    simp_rw [Finset.mul_sum]
    rw [add_sub_add_comm, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun i _ ↦ by ring) (Finset.sum_congr rfl fun j _ ↦ by ring)
  have hu_norm : ‖u‖ = √2 * ‖x‖ * ‖y‖ := by
    have hsq : ‖u‖ ^ 2 = (√2 * ‖x‖ * ‖y‖) ^ 2 := by
      have hx2 : ‖x‖ ^ 2 = ∑ j : Fin n, x j ^ 2 := by
        simp [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
      have hy2 : ‖y‖ ^ 2 = ∑ i : Fin m, y i ^ 2 := by
        simp [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
      simp only [u, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, Fintype.sum_sum_type,
        Sum.elim_inl, Sum.elim_inr, mul_pow, ← Finset.mul_sum]
      rw [← hy2, ← hx2, Real.sq_sqrt zero_le_two]
      ring
    exact sq_eq_sq₀ (norm_nonneg u) (by positivity) |>.mp hsq
  have hv_norm : ‖v‖ = √((∑ i : Fin m, (g i - g' i) ^ 2) + ∑ j : Fin n, (h j - h' j) ^ 2) := by
    simp only [v, EuclideanSpace.norm_eq, Real.norm_eq_abs, sq_abs, Fintype.sum_sum_type,
      Sum.elim_inl, Sum.elim_inr]
  have hx_le : ‖x‖ ≤ R_x := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
  have hy_le : ‖y‖ ≤ R_y := by simpa [Metric.mem_closedBall, dist_zero_right] using hy
  have hxy_le : √2 * ‖x‖ * ‖y‖ ≤ √2 * R_x * R_y := by
    rw [mul_assoc √2, mul_assoc √2]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul hx_le hy_le (norm_nonneg y) ((norm_nonneg x).trans hx_le)) (Real.sqrt_nonneg 2)
  rw [hdiff]
  calc |⟪u, v⟫| ≤ ‖u‖ * ‖v‖ := abs_real_inner_le_norm u v
    _ = (√2 * ‖x‖ * ‖y‖) *
          √((∑ i : Fin m, (g i - g' i) ^ 2) + ∑ j : Fin n, (h j - h' j) ^ 2) := by
        rw [hu_norm, hv_norm]
    _ ≤ √2 * R_x * R_y *
          √((∑ i : Fin m, (g i - g' i) ^ 2) + ∑ j : Fin n, (h j - h' j) ^ 2) :=
        mul_le_mul_of_nonneg_right hxy_le (Real.sqrt_nonneg _)

/-- **Global Frobenius Lipschitz bound for `gordonPrimalVal`**: for compact nonempty sets
$S_x \subseteq \overline{B}(0, R_x)$ and $S_y \subseteq \overline{B}(0, R_y)$ and jointly
continuous $\psi$,
$|\Phi(G) - \Phi(G')| \le R_x R_y \|G - G'\|_F$. -/
theorem abs_gordonPrimalVal_sub_le {m n : ℕ}
    {S_x : Set (EuclideanSpace ℝ (Fin n))} {S_y : Set (EuclideanSpace ℝ (Fin m))}
    (hSx : IsCompact S_x) (hSx_ne : S_x.Nonempty)
    (hSy : IsCompact S_y) (hSy_ne : S_y.Nonempty)
    {ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    (hψ : ContinuousOn (Function.uncurry ψ) (S_x ×ˢ S_y))
    {R_x R_y : ℝ} (hRx : S_x ⊆ Metric.closedBall 0 R_x) (hRy : S_y ⊆ Metric.closedBall 0 R_y)
    (G G' : Matrix (Fin m) (Fin n) ℝ) :
    |gordonPrimalVal S_x S_y ψ G - gordonPrimalVal S_x S_y ψ G'| ≤
      R_x * R_y * √(∑ i : Fin m, ∑ j : Fin n, (G i j - G' i j) ^ 2) := by
  obtain ⟨M₁, hM₁⟩ := (hSx.prod hSy).exists_bound_of_continuousOn
    ((continuous_primalInner G).continuousOn.add hψ)
  obtain ⟨M₂, hM₂⟩ := (hSx.prod hSy).exists_bound_of_continuousOn
    ((continuous_primalInner G').continuousOn.add hψ)
  rw [gordonPrimalVal_def, gordonPrimalVal_def]
  exact abs_gordonMinMax_sub_le' hSx_ne hSy_ne
    (fun x hx y hy ↦ by
      simpa [gordonPrimalKernel_def, Real.norm_eq_abs] using hM₁ (x, y) ⟨hx, hy⟩)
    (fun x hx y hy ↦ by
      simpa [gordonPrimalKernel_def, Real.norm_eq_abs] using hM₂ (x, y) ⟨hx, hy⟩)
    (fun x hx y hy ↦ abs_primalKernel_sub_frob_le ψ (hRx hx) (hRy hy) G G')

/-- **`LipschitzWith` bound for `gordonPrimalVal`** viewed on the Frobenius Euclidean space
`EuclideanSpace ℝ (Fin m × Fin n)`. -/
theorem lipschitzWith_gordonPrimalVal {m n : ℕ}
    {S_x : Set (EuclideanSpace ℝ (Fin n))} {S_y : Set (EuclideanSpace ℝ (Fin m))}
    (hSx : IsCompact S_x) (hSx_ne : S_x.Nonempty)
    (hSy : IsCompact S_y) (hSy_ne : S_y.Nonempty)
    {ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    (hψ : ContinuousOn (Function.uncurry ψ) (S_x ×ˢ S_y))
    {R_x R_y : ℝ≥0} (hRx : S_x ⊆ Metric.closedBall 0 R_x) (hRy : S_y ⊆ Metric.closedBall 0 R_y) :
    LipschitzWith (R_x * R_y)
      (fun W : EuclideanSpace ℝ (Fin m × Fin n) ↦
        gordonPrimalVal S_x S_y ψ (Matrix.of fun i j ↦ W (i, j))) := by
  refine LipschitzWith.of_dist_le_mul fun W₁ W₂ ↦ ?_
  rw [Real.dist_eq, dist_eq_norm, NNReal.coe_mul]
  have hnorm : ‖W₁ - W₂‖ =
      √(∑ i : Fin m, ∑ j : Fin n, (W₁ (i, j) - W₂ (i, j)) ^ 2) := by
    simp only [EuclideanSpace.norm_eq, PiLp.sub_apply, Real.norm_eq_abs, sq_abs,
      Fintype.sum_prod_type]
  rw [hnorm]
  exact abs_gordonPrimalVal_sub_le hSx hSx_ne hSy hSy_ne hψ hRx hRy _ _

/-- **Global Euclidean Lipschitz bound for `gordonAuxVal`**: for compact nonempty sets
$S_x \subseteq \overline{B}(0, R_x)$ and $S_y \subseteq \overline{B}(0, R_y)$ and jointly
continuous $\psi$,
$|\varphi(g, h) - \varphi(g', h')| \le \sqrt{2}\,R_x R_y \|(g, h) - (g', h')\|_2$. -/
theorem abs_gordonAuxVal_sub_le {m n : ℕ}
    {S_x : Set (EuclideanSpace ℝ (Fin n))} {S_y : Set (EuclideanSpace ℝ (Fin m))}
    (hSx : IsCompact S_x) (hSx_ne : S_x.Nonempty)
    (hSy : IsCompact S_y) (hSy_ne : S_y.Nonempty)
    {ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    (hψ : ContinuousOn (Function.uncurry ψ) (S_x ×ˢ S_y))
    {R_x R_y : ℝ} (hRx : S_x ⊆ Metric.closedBall 0 R_x) (hRy : S_y ⊆ Metric.closedBall 0 R_y)
    (g g' : Fin m → ℝ) (h h' : Fin n → ℝ) :
    |gordonAuxVal S_x S_y ψ g h - gordonAuxVal S_x S_y ψ g' h'| ≤
      √2 * R_x * R_y * √((∑ i : Fin m, (g i - g' i) ^ 2) + ∑ j : Fin n, (h j - h' j) ^ 2) := by
  obtain ⟨M₁, hM₁⟩ := (hSx.prod hSy).exists_bound_of_continuousOn
    ((continuous_auxInner g h).continuousOn.add hψ)
  obtain ⟨M₂, hM₂⟩ := (hSx.prod hSy).exists_bound_of_continuousOn
    ((continuous_auxInner g' h').continuousOn.add hψ)
  rw [gordonAuxVal_def, gordonAuxVal_def]
  exact abs_gordonMinMax_sub_le' hSx_ne hSy_ne
    (fun x hx y hy ↦ by
      simpa [gordonAuxKernel_def, Real.norm_eq_abs] using hM₁ (x, y) ⟨hx, hy⟩)
    (fun x hx y hy ↦ by
      simpa [gordonAuxKernel_def, Real.norm_eq_abs] using hM₂ (x, y) ⟨hx, hy⟩)
    (fun x hx y hy ↦ abs_auxKernel_sub_eucl_le ψ (hRx hx) (hRy hy) g g' h h')

/-- **`LipschitzWith` bound for `gordonAuxVal`** viewed on `EuclideanSpace ℝ (Fin m ⊕ Fin n)`. -/
theorem lipschitzWith_gordonAuxVal {m n : ℕ}
    {S_x : Set (EuclideanSpace ℝ (Fin n))} {S_y : Set (EuclideanSpace ℝ (Fin m))}
    (hSx : IsCompact S_x) (hSx_ne : S_x.Nonempty)
    (hSy : IsCompact S_y) (hSy_ne : S_y.Nonempty)
    {ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    (hψ : ContinuousOn (Function.uncurry ψ) (S_x ×ˢ S_y))
    {R_x R_y : ℝ≥0} (hRx : S_x ⊆ Metric.closedBall 0 R_x) (hRy : S_y ⊆ Metric.closedBall 0 R_y) :
    LipschitzWith (NNReal.sqrt 2 * R_x * R_y)
      (fun W : EuclideanSpace ℝ (Fin m ⊕ Fin n) ↦
        gordonAuxVal S_x S_y ψ (fun i ↦ W (Sum.inl i)) (fun j ↦ W (Sum.inr j))) := by
  refine LipschitzWith.of_dist_le_mul fun W₁ W₂ ↦ ?_
  have hsqrt2 : ((NNReal.sqrt 2 : ℝ≥0) : ℝ) = √2 := by
    refine sq_eq_sq₀ (by positivity) (by positivity) |>.mp ?_
    rw [← NNReal.coe_pow, NNReal.sq_sqrt, Real.sq_sqrt zero_le_two]
    norm_cast
  rw [Real.dist_eq, dist_eq_norm, NNReal.coe_mul, NNReal.coe_mul, hsqrt2]
  have hnorm : ‖W₁ - W₂‖ =
      √((∑ i : Fin m, (W₁ (Sum.inl i) - W₂ (Sum.inl i)) ^ 2) +
        ∑ j : Fin n, (W₁ (Sum.inr j) - W₂ (Sum.inr j)) ^ 2) := by
    simp only [EuclideanSpace.norm_eq, PiLp.sub_apply, Real.norm_eq_abs, sq_abs,
      Fintype.sum_sum_type]
  rw [hnorm]
  exact abs_gordonAuxVal_sub_le hSx hSx_ne hSy hSy_ne hψ hRx hRy _ _ _ _

/-- Continuity of `gordonPrimalVal S_x S_y ψ` on `Matrix (Fin m) (Fin n) ℝ` for nonempty compact
sets and continuous `ψ`. -/
theorem continuous_gordonPrimalVal_of_isCompact {m n : ℕ}
    {S_x : Set (EuclideanSpace ℝ (Fin n))} {S_y : Set (EuclideanSpace ℝ (Fin m))}
    (hSx : IsCompact S_x) (hSx_ne : S_x.Nonempty)
    (hSy : IsCompact S_y) (hSy_ne : S_y.Nonempty)
    {ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    (hψ : ContinuousOn (Function.uncurry ψ) (S_x ×ˢ S_y)) :
    Continuous (gordonPrimalVal S_x S_y ψ) := by
  obtain ⟨R_x, hRx⟩ := hSx.isBounded.subset_closedBall 0
  obtain ⟨R_y, hRy⟩ := hSy.isBounded.subset_closedBall 0
  refine continuous_iff_continuousAt.mpr fun G₀ ↦ Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  have hcont : Continuous (fun G : Matrix (Fin m) (Fin n) ℝ ↦
      R_x * R_y * √(∑ i : Fin m, ∑ j : Fin n, (G i j - G₀ i j) ^ 2)) := by fun_prop
  refine ((hcont.tendsto G₀).eventually (by simpa using gt_mem_nhds hε)).mono fun G hG ↦ ?_
  rw [Real.dist_eq]
  exact (abs_gordonPrimalVal_sub_le hSx hSx_ne hSy hSy_ne hψ hRx hRy G G₀).trans_lt hG

/-- Continuity of `(g, h) ↦ gordonAuxVal S_x S_y ψ g h` for nonempty compact sets and
continuous `ψ`. -/
theorem continuous_gordonAuxVal_of_isCompact {m n : ℕ}
    {S_x : Set (EuclideanSpace ℝ (Fin n))} {S_y : Set (EuclideanSpace ℝ (Fin m))}
    (hSx : IsCompact S_x) (hSx_ne : S_x.Nonempty)
    (hSy : IsCompact S_y) (hSy_ne : S_y.Nonempty)
    {ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    (hψ : ContinuousOn (Function.uncurry ψ) (S_x ×ˢ S_y)) :
    Continuous (fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦ gordonAuxVal S_x S_y ψ p.1 p.2) := by
  obtain ⟨R_x, hRx⟩ := hSx.isBounded.subset_closedBall 0
  obtain ⟨R_y, hRy⟩ := hSy.isBounded.subset_closedBall 0
  refine continuous_iff_continuousAt.mpr fun p₀ ↦ Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  have hcont : Continuous (fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦
      √2 * R_x * R_y *
        √((∑ i : Fin m, (p.1 i - p₀.1 i) ^ 2) + ∑ j : Fin n, (p.2 j - p₀.2 j) ^ 2)) := by
    fun_prop
  refine ((hcont.tendsto p₀).eventually (by simpa using gt_mem_nhds hε)).mono fun p hp ↦ ?_
  rw [Real.dist_eq]
  exact (abs_gordonAuxVal_sub_le hSx hSx_ne hSy hSy_ne hψ hRx hRy p.1 p₀.1 p.2 p₀.2).trans_lt hp

end GlobalLipschitz

/-! ### The Convex Gaussian Min-Max Theorem (CGMT) -/

section CGMT

private lemma neg_gordonPrimalKernel_eq {m n : ℕ}
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (G : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    -gordonPrimalKernel ψ G x y = gordonPrimalKernel (fun y x ↦ -ψ x y) (-Gᵀ) y x := by
  simp only [gordonPrimalKernel_def, neg_add_rev, add_comm]
  congr 1
  simp only [PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial,
    Matrix.mulVec, dotProduct, Matrix.neg_apply, Matrix.transpose_apply, neg_mul,
    Finset.sum_neg_distrib, neg_inj]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma neg_gordonAuxKernel_eq {m n : ℕ}
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (g : Fin m → ℝ) (h : Fin n → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    -gordonAuxKernel ψ (-g) (-h) x y = gordonAuxKernel (fun y x ↦ -ψ x y) h g y x := by
  simp only [gordonAuxKernel_def, PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply,
    star_trivial, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, mul_neg]
  ring

private lemma gordonPrimalKernel_convexOn {m n : ℕ}
    {S_x : Set (EuclideanSpace ℝ (Fin n))} {S_y : Set (EuclideanSpace ℝ (Fin m))}
    {ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    (hψ_conv : ∀ y ∈ S_y, ConvexOn ℝ S_x (fun x ↦ ψ x y))
    (G : Matrix (Fin m) (Fin n) ℝ) {y : EuclideanSpace ℝ (Fin m)} (hy : y ∈ S_y) :
    ConvexOn ℝ S_x (fun x ↦ gordonPrimalKernel ψ G x y) := by
  let L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ :=
    { toFun := fun x ↦ ⟪y, WithLp.toLp 2 (G *ᵥ x.ofLp)⟫
      map_add' := fun x₁ x₂ ↦ by
        simp only [WithLp.ofLp_add, Matrix.mulVec_add, WithLp.toLp_add, inner_add_right]
      map_smul' := fun r x ↦ by
        simp only [WithLp.ofLp_smul, Matrix.mulVec_smul, WithLp.toLp_smul, inner_smul_right,
          smul_eq_mul, RingHom.id_apply] }
  have heq : (fun x ↦ gordonPrimalKernel ψ G x y) = fun x ↦ L x + ψ x y := by
    ext x; simp [L, gordonPrimalKernel_def]
  rw [heq]
  exact (L.convexOn (hψ_conv y hy).1).add (hψ_conv y hy)

private lemma gordonPrimalKernel_concaveOn {m n : ℕ}
    {S_x : Set (EuclideanSpace ℝ (Fin n))} {S_y : Set (EuclideanSpace ℝ (Fin m))}
    {ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    (hψ_conc : ∀ x ∈ S_x, ConcaveOn ℝ S_y (fun y ↦ ψ x y))
    (G : Matrix (Fin m) (Fin n) ℝ) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ S_x) :
    ConcaveOn ℝ S_y (fun y ↦ gordonPrimalKernel ψ G x y) := by
  let L : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] ℝ :=
    { toFun := fun y ↦ ⟪y, WithLp.toLp 2 (G *ᵥ x.ofLp)⟫
      map_add' := fun y₁ y₂ ↦ inner_add_left _ _ _
      map_smul' := fun r y ↦ by simp [inner_smul_left] }
  have heq : (fun y ↦ gordonPrimalKernel ψ G x y) = fun y ↦ L y + ψ x y := by
    ext y; simp [L, gordonPrimalKernel_def]
  rw [heq]
  exact (L.concaveOn (hψ_conc x hx).1).add (hψ_conc x hx)

private lemma measurePreserving_negTranspose_stdGaussianMatrix (m n : ℕ) :
    MeasurePreserving (fun G : Matrix (Fin m) (Fin n) ℝ ↦ -Gᵀ)
      (TauCeti.Probability.stdGaussianMatrix m n)
      (TauCeti.Probability.stdGaussianMatrix n m) := by
  have hneg : MeasurePreserving (fun H : Matrix (Fin n) (Fin m) ℝ ↦ -H)
      (TauCeti.Probability.stdGaussianMatrix n m)
      (TauCeti.Probability.stdGaussianMatrix n m) := by
    refine ⟨continuous_neg.measurable, ?_⟩
    have hsmul : (fun H : Matrix (Fin n) (Fin m) ℝ ↦ -H) = fun H ↦ (-1 : ℝ) • H := by
      ext H i j; simp
    rw [hsmul, ← TauCeti.Probability.scaledGaussianMatrix_def,
      TauCeti.Probability.scaledGaussianMatrix_neg,
      TauCeti.Probability.scaledGaussianMatrix_one]
  exact hneg.comp ⟨by fun_prop, TauCeti.Probability.map_transpose_stdGaussianMatrix m n⟩

private lemma measurePreserving_neg_pi_gaussianReal (d : ℕ) :
    MeasurePreserving (fun v : Fin d → ℝ ↦ -v)
      (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1)
      (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) := by
  have hf : ∀ _ : Fin d, MeasurePreserving (fun z : ℝ ↦ -z) (gaussianReal 0 1) (gaussianReal 0 1) :=
    fun _ ↦ ⟨measurable_neg, IsGaussian.map_neg_eq_self (gaussianReal 0 1) (by simp)⟩
  convert MeasureTheory.measurePreserving_pi (fun _ : Fin d ↦ gaussianReal 0 1)
    (fun _ : Fin d ↦ gaussianReal 0 1) hf

private lemma measurePreserving_neg_swap_aux (m n : ℕ) :
    MeasurePreserving (fun q : (Fin n → ℝ) × (Fin m → ℝ) ↦ (-q.2, -q.1))
      ((Measure.pi fun _ : Fin n ↦ gaussianReal 0 1).prod
        (Measure.pi fun _ : Fin m ↦ gaussianReal 0 1))
      ((Measure.pi fun _ : Fin m ↦ gaussianReal 0 1).prod
        (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)) :=
  ((measurePreserving_neg_pi_gaussianReal m).prod
    (measurePreserving_neg_pi_gaussianReal n)).comp Measure.measurePreserving_swap

private lemma neg_gordonPrimalVal_eq_swap {m n : ℕ}
    {S_x : Set (EuclideanSpace ℝ (Fin n))} {S_y : Set (EuclideanSpace ℝ (Fin m))}
    (hSx : IsCompact S_x) (hSx_ne : S_x.Nonempty)
    (hSy : IsCompact S_y) (hSy_ne : S_y.Nonempty)
    {ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    (hψ : ContinuousOn (Function.uncurry ψ) (S_x ×ˢ S_y))
    (hψ_conv : ∀ y ∈ S_y, ConvexOn ℝ S_x (fun x ↦ ψ x y))
    (hψ_conc : ∀ x ∈ S_x, ConcaveOn ℝ S_y (fun y ↦ ψ x y))
    (G : Matrix (Fin m) (Fin n) ℝ) :
    -gordonPrimalVal S_x S_y ψ G = gordonPrimalVal S_y S_x (fun y x ↦ -ψ x y) (-Gᵀ) := by
  have hcont_x : ∀ y ∈ S_y, ContinuousOn (fun x ↦ gordonPrimalKernel ψ G x y) S_x := by
    intro y hy
    have heq : (fun x ↦ gordonPrimalKernel ψ G x y) =
        fun x ↦ ⟪y, WithLp.toLp 2 (G *ᵥ x.ofLp)⟫ + ψ x y := rfl
    rw [heq]
    have hc1 : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦
        ⟪y, WithLp.toLp 2 (G *ᵥ x.ofLp)⟫) := by
      have hc' : (fun x : EuclideanSpace ℝ (Fin n) ↦ ⟪y, WithLp.toLp 2 (G *ᵥ x.ofLp)⟫) =
          fun x ↦ ∑ i : Fin m, (∑ j : Fin n, G i j * x j) * y i := by
        ext x; simp [PiLp.inner_apply, Matrix.mulVec, dotProduct]
      rw [hc']; fun_prop
    exact hc1.continuousOn.add
      (hψ.comp (continuousOn_id.prodMk continuousOn_const) fun _ hx ↦ ⟨hx, hy⟩)
  have hcont_y : ∀ x ∈ S_x, ContinuousOn (fun y ↦ gordonPrimalKernel ψ G x y) S_y := by
    intro x hx
    have heq : (fun y ↦ gordonPrimalKernel ψ G x y) =
        fun y ↦ ⟪y, WithLp.toLp 2 (G *ᵥ x.ofLp)⟫ + ψ x y := rfl
    rw [heq]
    have hc1 : Continuous (fun y : EuclideanSpace ℝ (Fin m) ↦
        ⟪y, WithLp.toLp 2 (G *ᵥ x.ofLp)⟫) := by
      have hc' : (fun y : EuclideanSpace ℝ (Fin m) ↦ ⟪y, WithLp.toLp 2 (G *ᵥ x.ofLp)⟫) =
          fun y ↦ ∑ i : Fin m, (∑ j : Fin n, G i j * x j) * y i := by
        ext y; simp [PiLp.inner_apply, Matrix.mulVec, dotProduct]
      rw [hc']; fun_prop
    exact hc1.continuousOn.add
      (hψ.comp (continuousOn_const.prodMk continuousOn_id) fun _ hy ↦ ⟨hx, hy⟩)
  have hneg := neg_gordonMinMax_eq_swap_of_convexOn_concaveOn hSx_ne hSx hSy_ne hSy
    hcont_x (fun y hy ↦ gordonPrimalKernel_convexOn hψ_conv G hy)
    hcont_y (fun x hx ↦ gordonPrimalKernel_concaveOn hψ_conc G hx)
  have hfun : (fun y x ↦ -gordonPrimalKernel ψ G x y) =
      gordonPrimalKernel (fun y x ↦ -ψ x y) (-Gᵀ) := by
    ext y x; exact neg_gordonPrimalKernel_eq ψ G x y
  rw [hfun] at hneg
  simpa only [gordonPrimalVal_def] using hneg

private lemma neg_gordonAuxVal_le_swap {m n : ℕ}
    {S_x : Set (EuclideanSpace ℝ (Fin n))} {S_y : Set (EuclideanSpace ℝ (Fin m))}
    (hSx : IsCompact S_x) (hSx_ne : S_x.Nonempty)
    (hSy : IsCompact S_y) (hSy_ne : S_y.Nonempty)
    {ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    (hψ : ContinuousOn (Function.uncurry ψ) (S_x ×ˢ S_y))
    (g : Fin m → ℝ) (h : Fin n → ℝ) :
    -gordonAuxVal S_x S_y ψ (-g) (-h) ≤ gordonAuxVal S_y S_x (fun y x ↦ -ψ x y) h g := by
  have hcont_x : ∀ y ∈ S_y, ContinuousOn (fun x ↦ gordonAuxKernel ψ (-g) (-h) x y) S_x := by
    intro y hy
    have heq : (fun x ↦ gordonAuxKernel ψ (-g) (-h) x y) =
        fun x ↦ (‖x‖ * ⟪y, WithLp.toLp 2 (-g)⟫ + ‖y‖ * ⟪x, WithLp.toLp 2 (-h)⟫) + ψ x y := rfl
    rw [heq]
    have hc1 : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦
        ‖x‖ * ⟪y, WithLp.toLp 2 (-g)⟫ + ‖y‖ * ⟪x, WithLp.toLp 2 (-h)⟫) := by
      have hc' : (fun x : EuclideanSpace ℝ (Fin n) ↦
          ‖x‖ * ⟪y, WithLp.toLp 2 (-g)⟫ + ‖y‖ * ⟪x, WithLp.toLp 2 (-h)⟫) =
          fun x ↦ ‖x‖ * ⟪y, WithLp.toLp 2 (-g)⟫ + ‖y‖ * ∑ j : Fin n, (-h) j * x j := by
        ext x; simp [PiLp.inner_apply]
      rw [hc']; fun_prop
    exact hc1.continuousOn.add
      (hψ.comp (continuousOn_id.prodMk continuousOn_const) fun _ hx ↦ ⟨hx, hy⟩)
  have hcont_y : ∀ x ∈ S_x, ContinuousOn (fun y ↦ gordonAuxKernel ψ (-g) (-h) x y) S_y := by
    intro x hx
    have heq : (fun y ↦ gordonAuxKernel ψ (-g) (-h) x y) =
        fun y ↦ (‖x‖ * ⟪y, WithLp.toLp 2 (-g)⟫ + ‖y‖ * ⟪x, WithLp.toLp 2 (-h)⟫) + ψ x y := rfl
    rw [heq]
    have hc1 : Continuous (fun y : EuclideanSpace ℝ (Fin m) ↦
        ‖x‖ * ⟪y, WithLp.toLp 2 (-g)⟫ + ‖y‖ * ⟪x, WithLp.toLp 2 (-h)⟫) := by
      have hc' : (fun y : EuclideanSpace ℝ (Fin m) ↦
          ‖x‖ * ⟪y, WithLp.toLp 2 (-g)⟫ + ‖y‖ * ⟪x, WithLp.toLp 2 (-h)⟫) =
          fun y ↦ ‖x‖ * ∑ i : Fin m, (-g) i * y i + ‖y‖ * ⟪x, WithLp.toLp 2 (-h)⟫ := by
        ext y; simp [PiLp.inner_apply]
      rw [hc']; fun_prop
    exact hc1.continuousOn.add
      (hψ.comp (continuousOn_const.prodMk continuousOn_id) fun _ hy ↦ ⟨hx, hy⟩)
  have hle := neg_gordonMinMax_le_swap_of_isCompact hSx_ne hSx hSy_ne hSy hcont_x hcont_y
  have hfun : (fun y x ↦ -gordonAuxKernel ψ (-g) (-h) x y) =
      gordonAuxKernel (fun y x ↦ -ψ x y) h g := by
    ext y x; exact neg_gordonAuxKernel_eq ψ g h x y
  rw [hfun] at hle
  simpa only [gordonAuxVal_def] using hle

/-- **Convex Gaussian Min-Max Theorem (strict upper tail)**: for nonempty compact convex sets
$S_x \subseteq \mathbb{R}^n$ and $S_y \subseteq \mathbb{R}^m$ and a jointly continuous
convex--concave function $\psi$,
$\mathbb{P}_G(\Phi(G) > c) \le
2\,\mathbb{P}_{g, h}(\varphi(g, h) > c)$ for every $c \in \mathbb{R}$.
-/
theorem cgmt_measureReal_gt_le {m n : ℕ}
    {S_x : Set (EuclideanSpace ℝ (Fin n))} {S_y : Set (EuclideanSpace ℝ (Fin m))}
    (hSx : IsCompact S_x) (hSx_ne : S_x.Nonempty)
    (hSy : IsCompact S_y) (hSy_ne : S_y.Nonempty)
    {ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    (hψ : ContinuousOn (Function.uncurry ψ) (S_x ×ˢ S_y))
    (hψ_conv : ∀ y ∈ S_y, ConvexOn ℝ S_x (fun x ↦ ψ x y))
    (hψ_conc : ∀ x ∈ S_x, ConcaveOn ℝ S_y (fun y ↦ ψ x y))
    (c : ℝ) :
    (TauCeti.Probability.stdGaussianMatrix m n).real
        {G | c < gordonPrimalVal S_x S_y ψ G} ≤
      2 * ((Measure.pi fun _ : Fin m ↦ gaussianReal 0 1).prod
          (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)).real
        {p | c < gordonAuxVal S_x S_y ψ p.1 p.2} := by
  let ψ' : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ := fun y x ↦ -ψ x y
  have hψ' : ContinuousOn (Function.uncurry ψ') (S_y ×ˢ S_x) :=
    continuous_neg.comp_continuousOn
      (hψ.comp continuous_swap.continuousOn fun ⟨y, x⟩ hyx ↦ ⟨hyx.2, hyx.1⟩)
  have hΦ'_meas : Measurable (gordonPrimalVal S_y S_x ψ') :=
    (continuous_gordonPrimalVal_of_isCompact hSy hSy_ne hSx hSx_ne hψ').measurable
  have hφ_meas : Measurable (fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦
      gordonAuxVal S_x S_y ψ p.1 p.2) :=
    (continuous_gordonAuxVal_of_isCompact hSx hSx_ne hSy hSy_ne hψ).measurable
  have hpre₁ : {G : Matrix (Fin m) (Fin n) ℝ | c < gordonPrimalVal S_x S_y ψ G} =
      (fun G ↦ -Gᵀ) ⁻¹' ((gordonPrimalVal S_y S_x ψ') ⁻¹' Set.Iio (-c)) := by
    ext G
    simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_ofPred_eq]
    have hswap := neg_gordonPrimalVal_eq_swap hSx hSx_ne hSy hSy_ne hψ hψ_conv hψ_conc G
    constructor <;> intro h <;> linarith
  have hmp₁ := measurePreserving_negTranspose_stdGaussianMatrix m n
  have hmp₂ := measurePreserving_neg_swap_aux m n
  have hsub₂ : {q : (Fin n → ℝ) × (Fin m → ℝ) | gordonAuxVal S_y S_x ψ' q.1 q.2 < -c} ⊆
      (fun q ↦ (-q.2, -q.1)) ⁻¹'
        ((fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦ gordonAuxVal S_x S_y ψ p.1 p.2) ⁻¹' Set.Ioi c) := by
    rintro ⟨h, g⟩ hq
    simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_ofPred_eq] at hq ⊢
    linarith [neg_gordonAuxVal_le_swap hSx hSx_ne hSy hSy_ne hψ g h]
  calc (TauCeti.Probability.stdGaussianMatrix m n).real
        {G | c < gordonPrimalVal S_x S_y ψ G}
      = (TauCeti.Probability.stdGaussianMatrix n m).real
          {H | gordonPrimalVal S_y S_x ψ' H < -c} := by
        rw [hpre₁]
        exact hmp₁.measureReal_preimage (hΦ'_meas measurableSet_Iio).nullMeasurableSet
    _ ≤ 2 * ((Measure.pi fun _ : Fin n ↦ gaussianReal 0 1).prod
          (Measure.pi fun _ : Fin m ↦ gaussianReal 0 1)).real
          {q | gordonAuxVal S_y S_x ψ' q.1 q.2 < -c} :=
        gordon_compact_measureReal_lt_le hSy hSy_ne hSx hSx_ne hψ' (-c)
    _ ≤ 2 * ((Measure.pi fun _ : Fin n ↦ gaussianReal 0 1).prod
          (Measure.pi fun _ : Fin m ↦ gaussianReal 0 1)).real
          ((fun q ↦ (-q.2, -q.1)) ⁻¹'
            ((fun p ↦ gordonAuxVal S_x S_y ψ p.1 p.2) ⁻¹' Set.Ioi c)) :=
        mul_le_mul_of_nonneg_left (measureReal_mono hsub₂) two_pos.le
    _ = 2 * ((Measure.pi fun _ : Fin m ↦ gaussianReal 0 1).prod
          (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)).real
          {p | c < gordonAuxVal S_x S_y ψ p.1 p.2} := by
        rw [hmp₂.measureReal_preimage (hφ_meas measurableSet_Ioi).nullMeasurableSet]; rfl

/-- **Convex Gaussian Min-Max Theorem (closed upper tail)**: for nonempty compact convex sets
$S_x \subseteq \mathbb{R}^n$ and $S_y \subseteq \mathbb{R}^m$ and a jointly continuous
convex--concave function $\psi$,
$\mathbb{P}_G(\Phi(G) \ge c) \le
2\,\mathbb{P}_{g, h}(\varphi(g, h) \ge c)$ for every $c \in \mathbb{R}$.
-/
theorem cgmt_measureReal_ge_le {m n : ℕ}
    {S_x : Set (EuclideanSpace ℝ (Fin n))} {S_y : Set (EuclideanSpace ℝ (Fin m))}
    (hSx : IsCompact S_x) (hSx_ne : S_x.Nonempty)
    (hSy : IsCompact S_y) (hSy_ne : S_y.Nonempty)
    {ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    (hψ : ContinuousOn (Function.uncurry ψ) (S_x ×ˢ S_y))
    (hψ_conv : ∀ y ∈ S_y, ConvexOn ℝ S_x (fun x ↦ ψ x y))
    (hψ_conc : ∀ x ∈ S_x, ConcaveOn ℝ S_y (fun y ↦ ψ x y))
    (c : ℝ) :
    (TauCeti.Probability.stdGaussianMatrix m n).real
        {G | c ≤ gordonPrimalVal S_x S_y ψ G} ≤
      2 * ((Measure.pi fun _ : Fin m ↦ gaussianReal 0 1).prod
          (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)).real
        {p | c ≤ gordonAuxVal S_x S_y ψ p.1 p.2} := by
  let ψ' : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ := fun y x ↦ -ψ x y
  have hψ' : ContinuousOn (Function.uncurry ψ') (S_y ×ˢ S_x) :=
    continuous_neg.comp_continuousOn
      (hψ.comp continuous_swap.continuousOn fun ⟨y, x⟩ hyx ↦ ⟨hyx.2, hyx.1⟩)
  have hΦ'_meas : Measurable (gordonPrimalVal S_y S_x ψ') :=
    (continuous_gordonPrimalVal_of_isCompact hSy hSy_ne hSx hSx_ne hψ').measurable
  have hφ_meas : Measurable (fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦
      gordonAuxVal S_x S_y ψ p.1 p.2) :=
    (continuous_gordonAuxVal_of_isCompact hSx hSx_ne hSy hSy_ne hψ).measurable
  have hpre₁ : {G : Matrix (Fin m) (Fin n) ℝ | c ≤ gordonPrimalVal S_x S_y ψ G} =
      (fun G ↦ -Gᵀ) ⁻¹' ((gordonPrimalVal S_y S_x ψ') ⁻¹' Set.Iic (-c)) := by
    ext G
    simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_ofPred_eq]
    have hswap := neg_gordonPrimalVal_eq_swap hSx hSx_ne hSy hSy_ne hψ hψ_conv hψ_conc G
    constructor <;> intro h <;> linarith
  have hmp₁ := measurePreserving_negTranspose_stdGaussianMatrix m n
  have hmp₂ := measurePreserving_neg_swap_aux m n
  have hsub₂ : {q : (Fin n → ℝ) × (Fin m → ℝ) | gordonAuxVal S_y S_x ψ' q.1 q.2 ≤ -c} ⊆
      (fun q ↦ (-q.2, -q.1)) ⁻¹'
        ((fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦ gordonAuxVal S_x S_y ψ p.1 p.2) ⁻¹' Set.Ici c) := by
    rintro ⟨h, g⟩ hq
    simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_ofPred_eq] at hq ⊢
    linarith [neg_gordonAuxVal_le_swap hSx hSx_ne hSy hSy_ne hψ g h]
  calc (TauCeti.Probability.stdGaussianMatrix m n).real
        {G | c ≤ gordonPrimalVal S_x S_y ψ G}
      = (TauCeti.Probability.stdGaussianMatrix n m).real
          {H | gordonPrimalVal S_y S_x ψ' H ≤ -c} := by
        rw [hpre₁]
        exact hmp₁.measureReal_preimage (hΦ'_meas measurableSet_Iic).nullMeasurableSet
    _ ≤ 2 * ((Measure.pi fun _ : Fin n ↦ gaussianReal 0 1).prod
          (Measure.pi fun _ : Fin m ↦ gaussianReal 0 1)).real
          {q | gordonAuxVal S_y S_x ψ' q.1 q.2 ≤ -c} :=
        gordon_compact_measureReal_le_le hSy hSy_ne hSx hSx_ne hψ' (-c)
    _ ≤ 2 * ((Measure.pi fun _ : Fin n ↦ gaussianReal 0 1).prod
          (Measure.pi fun _ : Fin m ↦ gaussianReal 0 1)).real
          ((fun q ↦ (-q.2, -q.1)) ⁻¹'
            ((fun p ↦ gordonAuxVal S_x S_y ψ p.1 p.2) ⁻¹' Set.Ici c)) :=
        mul_le_mul_of_nonneg_left (measureReal_mono hsub₂) two_pos.le
    _ = 2 * ((Measure.pi fun _ : Fin m ↦ gaussianReal 0 1).prod
          (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)).real
          {p | c ≤ gordonAuxVal S_x S_y ψ p.1 p.2} := by
        rw [hmp₂.measureReal_preimage (hφ_meas measurableSet_Ici).nullMeasurableSet]; rfl

/-- **Convex Gaussian Min-Max Theorem (strict two-sided concentration transfer)**: for every
center $\mu_0 \in \mathbb{R}$ and radius $\varepsilon \in \mathbb{R}$,
$\mathbb{P}_G(|\Phi(G) - \mu_0| > \varepsilon) \le
2\,\mathbb{P}_{g, h}(|\varphi(g, h) - \mu_0| > \varepsilon)$.
-/
theorem cgmt_measureReal_abs_sub_gt_le {m n : ℕ}
    {S_x : Set (EuclideanSpace ℝ (Fin n))} {S_y : Set (EuclideanSpace ℝ (Fin m))}
    (hSx : IsCompact S_x) (hSx_ne : S_x.Nonempty)
    (hSy : IsCompact S_y) (hSy_ne : S_y.Nonempty)
    {ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    (hψ : ContinuousOn (Function.uncurry ψ) (S_x ×ˢ S_y))
    (hψ_conv : ∀ y ∈ S_y, ConvexOn ℝ S_x (fun x ↦ ψ x y))
    (hψ_conc : ∀ x ∈ S_x, ConcaveOn ℝ S_y (fun y ↦ ψ x y))
    (μ₀ ε : ℝ) :
    (TauCeti.Probability.stdGaussianMatrix m n).real
        {G | ε < |gordonPrimalVal S_x S_y ψ G - μ₀|} ≤
      2 * ((Measure.pi fun _ : Fin m ↦ gaussianReal 0 1).prod
          (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)).real
        {p | ε < |gordonAuxVal S_x S_y ψ p.1 p.2 - μ₀|} := by
  let μG := TauCeti.Probability.stdGaussianMatrix m n
  let μV := (Measure.pi fun _ : Fin m ↦ gaussianReal 0 1).prod
    (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)
  have hμV_prob : IsProbabilityMeasure μV := inferInstance
  rcases lt_or_ge ε 0 with hε | hε
  · have h1 : {G | ε < |gordonPrimalVal S_x S_y ψ G - μ₀|} = Set.univ :=
      Set.eq_univ_iff_forall.mpr fun _ ↦ hε.trans_le (abs_nonneg _)
    have h2 : {p : (Fin m → ℝ) × (Fin n → ℝ) | ε < |gordonAuxVal S_x S_y ψ p.1 p.2 - μ₀|} =
        Set.univ :=
      Set.eq_univ_iff_forall.mpr fun _ ↦ hε.trans_le (abs_nonneg _)
    change μG.real _ ≤ 2 * μV.real _
    rw [h1, h2, probReal_univ, probReal_univ]; norm_num
  · have hΦ_meas : Measurable (gordonPrimalVal S_x S_y ψ) :=
      (continuous_gordonPrimalVal_of_isCompact hSx hSx_ne hSy hSy_ne hψ).measurable
    have hφ_meas : Measurable (fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦
        gordonAuxVal S_x S_y ψ p.1 p.2) :=
      (continuous_gordonAuxVal_of_isCompact hSx hSx_ne hSy hSy_ne hψ).measurable
    have hsplit {Ω : Type} (f : Ω → ℝ) :
        {ω | ε < |f ω - μ₀|} = {ω | f ω < μ₀ - ε} ∪ {ω | μ₀ + ε < f ω} := by
      ext ω; simp only [Set.mem_union, Set.mem_ofPred_eq, lt_abs]
      constructor
      · rintro (h | h) <;> [exact Or.inr (by linarith); exact Or.inl (by linarith)]
      · rintro (h | h) <;> [exact Or.inr (by linarith); exact Or.inl (by linarith)]
    have hdisj {Ω : Type} (f : Ω → ℝ) :
        Disjoint {ω | f ω < μ₀ - ε} {ω | μ₀ + ε < f ω} :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦
        by linarith [Set.mem_ofPred_eq.mp h1, Set.mem_ofPred_eq.mp h2]
    change μG.real {G | ε < |gordonPrimalVal S_x S_y ψ G - μ₀|} ≤
      2 * μV.real {p | ε < |gordonAuxVal S_x S_y ψ p.1 p.2 - μ₀|}
    rw [hsplit (gordonPrimalVal S_x S_y ψ),
      hsplit (fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦ gordonAuxVal S_x S_y ψ p.1 p.2),
      measureReal_union (hdisj _) (hΦ_meas measurableSet_Ioi),
      measureReal_union (hdisj _) (hφ_meas measurableSet_Ioi),
      mul_add]
    exact add_le_add
      (gordon_compact_measureReal_lt_le hSx hSx_ne hSy hSy_ne hψ (μ₀ - ε))
      (cgmt_measureReal_gt_le hSx hSx_ne hSy hSy_ne hψ hψ_conv hψ_conc (μ₀ + ε))

/-- **Convex Gaussian Min-Max Theorem (closed two-sided concentration transfer)**: for every
center $\mu_0 \in \mathbb{R}$ and radius $\varepsilon \in \mathbb{R}$,
$\mathbb{P}_G(|\Phi(G) - \mu_0| \ge \varepsilon) \le
2\,\mathbb{P}_{g, h}(|\varphi(g, h) - \mu_0| \ge \varepsilon)$.
-/
theorem cgmt_measureReal_abs_sub_ge_le {m n : ℕ}
    {S_x : Set (EuclideanSpace ℝ (Fin n))} {S_y : Set (EuclideanSpace ℝ (Fin m))}
    (hSx : IsCompact S_x) (hSx_ne : S_x.Nonempty)
    (hSy : IsCompact S_y) (hSy_ne : S_y.Nonempty)
    {ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    (hψ : ContinuousOn (Function.uncurry ψ) (S_x ×ˢ S_y))
    (hψ_conv : ∀ y ∈ S_y, ConvexOn ℝ S_x (fun x ↦ ψ x y))
    (hψ_conc : ∀ x ∈ S_x, ConcaveOn ℝ S_y (fun y ↦ ψ x y))
    (μ₀ ε : ℝ) :
    (TauCeti.Probability.stdGaussianMatrix m n).real
        {G | ε ≤ |gordonPrimalVal S_x S_y ψ G - μ₀|} ≤
      2 * ((Measure.pi fun _ : Fin m ↦ gaussianReal 0 1).prod
          (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)).real
        {p | ε ≤ |gordonAuxVal S_x S_y ψ p.1 p.2 - μ₀|} := by
  let μG := TauCeti.Probability.stdGaussianMatrix m n
  let μV := (Measure.pi fun _ : Fin m ↦ gaussianReal 0 1).prod
    (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)
  have hμV_prob : IsProbabilityMeasure μV := inferInstance
  rcases le_or_gt ε 0 with hε | hε
  · have h1 : {G | ε ≤ |gordonPrimalVal S_x S_y ψ G - μ₀|} = Set.univ :=
      Set.eq_univ_iff_forall.mpr fun _ ↦ hε.trans (abs_nonneg _)
    have h2 : {p : (Fin m → ℝ) × (Fin n → ℝ) | ε ≤ |gordonAuxVal S_x S_y ψ p.1 p.2 - μ₀|} =
        Set.univ :=
      Set.eq_univ_iff_forall.mpr fun _ ↦ hε.trans (abs_nonneg _)
    change μG.real _ ≤ 2 * μV.real _
    rw [h1, h2, probReal_univ, probReal_univ]; norm_num
  · have hΦ_meas : Measurable (gordonPrimalVal S_x S_y ψ) :=
      (continuous_gordonPrimalVal_of_isCompact hSx hSx_ne hSy hSy_ne hψ).measurable
    have hφ_meas : Measurable (fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦
        gordonAuxVal S_x S_y ψ p.1 p.2) :=
      (continuous_gordonAuxVal_of_isCompact hSx hSx_ne hSy hSy_ne hψ).measurable
    have hsplit {Ω : Type} (f : Ω → ℝ) :
        {ω | ε ≤ |f ω - μ₀|} = {ω | f ω ≤ μ₀ - ε} ∪ {ω | μ₀ + ε ≤ f ω} := by
      ext ω; simp only [Set.mem_union, Set.mem_ofPred_eq, le_abs]
      constructor
      · rintro (h | h) <;> [exact Or.inr (by linarith); exact Or.inl (by linarith)]
      · rintro (h | h) <;> [exact Or.inr (by linarith); exact Or.inl (by linarith)]
    have hdisj {Ω : Type} (f : Ω → ℝ) :
        Disjoint {ω | f ω ≤ μ₀ - ε} {ω | μ₀ + ε ≤ f ω} :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦
        by linarith [Set.mem_ofPred_eq.mp h1, Set.mem_ofPred_eq.mp h2]
    change μG.real {G | ε ≤ |gordonPrimalVal S_x S_y ψ G - μ₀|} ≤
      2 * μV.real {p | ε ≤ |gordonAuxVal S_x S_y ψ p.1 p.2 - μ₀|}
    rw [hsplit (gordonPrimalVal S_x S_y ψ),
      hsplit (fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦ gordonAuxVal S_x S_y ψ p.1 p.2),
      measureReal_union (hdisj _) (hΦ_meas measurableSet_Ici),
      measureReal_union (hdisj _) (hφ_meas measurableSet_Ici),
      mul_add]
    exact add_le_add
      (gordon_compact_measureReal_le_le hSx hSx_ne hSy hSy_ne hψ (μ₀ - ε))
      (cgmt_measureReal_ge_le hSx hSx_ne hSy hSy_ne hψ hψ_conv hψ_conc (μ₀ + ε))

end CGMT

/-! ### Nonconvex $1 \times 1$ sharpness counterexample for upper-tail CGMT -/

section Witness

private lemma norm_single_finOne :
    ‖(EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 1))‖ = 1 := by
  have hsq : ‖(EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 1))‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]; simp
  nlinarith [norm_nonneg (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 1))]

private lemma abs_sub_abs_eq_min_abs_add_sub (u v : ℝ) :
    |(|u| - |v|)| = min |u + v| |u - v| := by
  refine sq_eq_sq₀ (abs_nonneg _) (le_min (abs_nonneg _) (abs_nonneg _)) |>.mp ?_
  have hmin : min |u + v| |u - v| ^ 2 = min (|u + v| ^ 2) (|u - v| ^ 2) := by
    rcases le_total |u + v| |u - v| with h | h
    · rw [min_eq_left h, min_eq_left ((sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).mpr h)]
    · rw [min_eq_right h, min_eq_right ((sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).mpr h)]
  rw [sq_abs, sub_sq, sq_abs, sq_abs, mul_assoc 2 |u| |v|, ← abs_mul, hmin, sq_abs, sq_abs]
  rcases le_total 0 (u * v) with h | h
  · rw [abs_of_nonneg h, min_eq_right (by linarith)]
    ring
  · rw [abs_of_nonpos h, min_eq_left (by linarith)]
    ring

private lemma measurePreserving_entry00_cgmt :
    MeasurePreserving (fun G : Matrix (Fin 1) (Fin 1) ℝ ↦ G 0 0)
      (TauCeti.Probability.stdGaussianMatrix 1 1) (gaussianReal 0 1) :=
  (measurePreserving_eval (fun _ : Fin 1 × Fin 1 ↦ gaussianReal 0 1) (0, 0)).comp
    (TauCeti.Probability.measurePreserving_entry_stdGaussianMatrix 1 1)

private lemma measurePreserving_pair0_cgmt :
    MeasurePreserving (fun p : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ (p.1 0, p.2 0))
      ((Measure.pi fun _ : Fin 1 ↦ gaussianReal 0 1).prod
        (Measure.pi fun _ : Fin 1 ↦ gaussianReal 0 1))
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
  (measurePreserving_piUnique (fun _ : Fin 1 ↦ gaussianReal 0 1)).prod
    (measurePreserving_piUnique (fun _ : Fin 1 ↦ gaussianReal 0 1))

private lemma gaussianReal_abs_gt_eq_two_mul_gaussianQ {r : ℝ} (hr : 0 ≤ r) :
    (gaussianReal 0 1).real {z : ℝ | r < |z|} = 2 * gaussianQ r := by
  have hsplit : {z : ℝ | r < |z|} = Set.Iio (-r) ∪ Set.Ioi r := by
    ext z; simp only [Set.mem_union, Set.mem_Iio, Set.mem_Ioi, Set.mem_ofPred_eq, lt_abs]
    constructor
    · rintro (h | h) <;> [exact Or.inr h; exact Or.inl (by linarith)]
    · rintro (h | h) <;> [exact Or.inr (by linarith); exact Or.inl h]
  have hdisj : Disjoint (Set.Iio (-r)) (Set.Ioi r) := by
    rw [Set.disjoint_left]
    intro z h1 h2
    linarith [Set.mem_Iio.mp h1, Set.mem_Ioi.mp h2]
  have hneg : (gaussianReal 0 1).real (Set.Iio (-r)) = gaussianQ r := by
    have hmp : MeasurePreserving (fun z : ℝ ↦ -z) (gaussianReal 0 1) (gaussianReal 0 1) :=
      ⟨measurable_neg, IsGaussian.map_neg_eq_self (gaussianReal 0 1) (by simp)⟩
    have hpre : Set.Iio (-r) = (fun z : ℝ ↦ -z) ⁻¹' Set.Ioi r := by ext z; simp
    rw [hpre, hmp.measureReal_preimage measurableSet_Ioi.nullMeasurableSet,
      ← gaussianQ_eq_measureReal_Ioi]
  rw [hsplit, measureReal_union hdisj measurableSet_Ioi, hneg, ← gaussianQ_eq_measureReal_Ioi]
  ring

private lemma closedBall_finOne_mem_iff (y : EuclideanSpace ℝ (Fin 1)) (R : ℝ) :
    y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) R ↔ |y 0| ≤ R := by
  simp only [Metric.mem_closedBall, dist_zero_right]
  have hnorm : ‖y‖ = |y 0| := by
    have hsq : ‖y‖ ^ 2 = |y 0| ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs]
    exact sq_eq_sq₀ (norm_nonneg y) (abs_nonneg _) |>.mp hsq
  rw [hnorm]

private lemma witness_primal_eq_abs (G : Matrix (Fin 1) (Fin 1) ℝ) :
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
    gordonPrimalVal ({-e₀, e₀} : Set (EuclideanSpace ℝ (Fin 1))) (Metric.closedBall 0 1)
      (fun _ _ ↦ 0) G = |G 0 0| := by
  intro e₀
  let S_x : Set (EuclideanSpace ℝ (Fin 1)) := {-e₀, e₀}
  let S_y : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 1
  let ψ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ _ ↦ 0
  have he₀_0 : e₀ 0 = 1 := by simp [e₀]
  have hsup_x (x : S_x) :
      (⨆ y : S_y, gordonPrimalKernel ψ G x.val y.val) = |G 0 0| := by
    have hx_abs : |x.val 0| = 1 := by
      rcases x.property with h | h
      · simp [h, e₀]
      · simp [Set.mem_singleton_iff.mp h, e₀]
    have hkern (y : EuclideanSpace ℝ (Fin 1)) :
        gordonPrimalKernel ψ G x.val y = y 0 * (G 0 0 * x.val 0) := by
      simp only [gordonPrimalKernel_def, ψ, add_zero, PiLp.inner_apply, RCLike.inner_apply,
        starRingEnd_apply, star_trivial, Fin.sum_univ_one, Matrix.mulVec, dotProduct]
      ring
    have hub : ∀ y : S_y, gordonPrimalKernel ψ G x.val y.val ≤ |G 0 0| := fun y ↦ by
      rw [hkern y.val]
      calc y.val 0 * (G 0 0 * x.val 0) ≤ |y.val 0 * (G 0 0 * x.val 0)| := le_abs_self _
        _ = |y.val 0| * |G 0 0| * |x.val 0| := by rw [abs_mul, abs_mul, mul_assoc]
        _ ≤ 1 * |G 0 0| * 1 := by
            rw [hx_abs]; exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right ((closedBall_finOne_mem_iff y.val 1).mp y.property)
                (abs_nonneg _)) zero_le_one
        _ = |G 0 0| := by ring
    let s : ℝ := if 0 ≤ G 0 0 * x.val 0 then 1 else -1
    have hs_abs : |s| = 1 := by by_cases h : 0 ≤ G 0 0 * x.val 0 <;> simp [s, h]
    have hs_mul : s * (G 0 0 * x.val 0) = |G 0 0| := by
      have habs : |G 0 0| = |G 0 0 * x.val 0| := by rw [abs_mul, hx_abs, mul_one]
      rw [habs]
      by_cases h : 0 ≤ G 0 0 * x.val 0
      · simp [s, h, abs_of_nonneg h]
      · simp [s, h, abs_of_neg (lt_of_not_ge h)]
    have hy₀ : s • e₀ ∈ S_y := (closedBall_finOne_mem_iff _ 1).mpr (by simp [he₀_0, hs_abs])
    have hval : gordonPrimalKernel ψ G x.val (s • e₀) = |G 0 0| := by
      rw [hkern]; simp [he₀_0, hs_mul]
    refine le_antisymm (ciSup_le hub) ?_
    rw [← hval]
    exact le_ciSup ⟨|G 0 0|, Set.forall_mem_range.mpr hub⟩ ⟨s • e₀, hy₀⟩
  have : Nonempty S_x := ⟨e₀, Set.mem_insert_of_mem _ rfl⟩
  have hfun : (fun x : S_x ↦ ⨆ y : S_y, gordonPrimalKernel ψ G x.val y.val) = fun _ ↦ |G 0 0| :=
    funext hsup_x
  rw [gordonPrimalVal_def, gordonMinMax_def]
  exact (congrArg iInf hfun).trans ciInf_const

private lemma witness_aux_eq_max (p : (Fin 1 → ℝ) × (Fin 1 → ℝ)) :
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
    gordonAuxVal ({-e₀, e₀} : Set (EuclideanSpace ℝ (Fin 1))) (Metric.closedBall 0 1)
      (fun _ _ ↦ 0) p.1 p.2 = max 0 (|p.1 0| - |p.2 0|) := by
  intro e₀
  let S_x : Set (EuclideanSpace ℝ (Fin 1)) := {-e₀, e₀}
  let S_y : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 1
  let ψ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ _ ↦ 0
  have he₀_0 : e₀ 0 = 1 := by simp [e₀]
  have hnorm_e₀ : ‖e₀‖ = 1 := norm_single_finOne
  have hsup_x (x : EuclideanSpace ℝ (Fin 1)) (hx : x ∈ S_x) :
      (⨆ y : S_y, gordonAuxKernel ψ p.1 p.2 x y) = max 0 (|p.1 0| + p.2 0 * x 0) := by
    have hx_norm : ‖x‖ = 1 := by rcases hx with rfl | rfl <;> simp [norm_neg, hnorm_e₀]
    have hy_norm (y : EuclideanSpace ℝ (Fin 1)) : ‖y‖ = |y 0| := by
      have hsq : ‖y‖ ^ 2 = |y 0| ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs]
      exact sq_eq_sq₀ (norm_nonneg y) (abs_nonneg _) |>.mp hsq
    have hkern (y : EuclideanSpace ℝ (Fin 1)) :
        gordonAuxKernel ψ p.1 p.2 x y = p.1 0 * y 0 + |y 0| * (p.2 0 * x 0) := by
      simp [gordonAuxKernel_def, ψ, PiLp.inner_apply, hx_norm, hy_norm, mul_comm]
    have hub :
        ∀ y : S_y, gordonAuxKernel ψ p.1 p.2 x y ≤ max 0 (|p.1 0| + p.2 0 * x 0) := fun y ↦ by
      rw [hkern y.val]
      have hy1 := (closedBall_finOne_mem_iff y.val 1).mp y.property
      calc p.1 0 * y.val 0 + |y.val 0| * (p.2 0 * x 0)
          ≤ |p.1 0 * y.val 0| + |y.val 0| * (p.2 0 * x 0) := add_le_add (le_abs_self _) le_rfl
        _ = |y.val 0| * (|p.1 0| + p.2 0 * x 0) := by rw [abs_mul]; ring
        _ ≤ |y.val 0| * max 0 (|p.1 0| + p.2 0 * x 0) :=
            mul_le_mul_of_nonneg_left (le_max_right _ _) (abs_nonneg _)
        _ ≤ 1 * max 0 (|p.1 0| + p.2 0 * x 0) :=
            mul_le_mul_of_nonneg_right hy1 (le_max_left _ _)
        _ = max 0 (|p.1 0| + p.2 0 * x 0) := one_mul _
    refine le_antisymm (ciSup_le hub) ?_
    rcases le_or_gt (|p.1 0| + p.2 0 * x 0) 0 with hle | hpos
    · rw [max_eq_left hle]
      have h0 : gordonAuxKernel ψ p.1 p.2 x 0 = 0 := by rw [hkern]; simp
      rw [← h0]
      exact le_ciSup ⟨max 0 (|p.1 0| + p.2 0 * x 0), Set.forall_mem_range.mpr hub⟩
        ⟨0, Metric.mem_closedBall_self zero_le_one⟩
    · rw [max_eq_right hpos.le]
      let s : ℝ := if 0 ≤ p.1 0 then 1 else -1
      have hs_abs : |s| = 1 := by by_cases h : 0 ≤ p.1 0 <;> simp [s, h]
      have hs_mul : p.1 0 * s = |p.1 0| := by
        by_cases h : 0 ≤ p.1 0
        · simp [s, h, abs_of_nonneg h]
        · simp [s, h, abs_of_neg (lt_of_not_ge h)]
      have hy₀ : s • e₀ ∈ S_y := (closedBall_finOne_mem_iff _ 1).mpr (by simp [he₀_0, hs_abs])
      have hval : gordonAuxKernel ψ p.1 p.2 x (s • e₀) = |p.1 0| + p.2 0 * x 0 := by
        rw [hkern]; simp [he₀_0, hs_abs, hs_mul]
      rw [← hval]
      exact le_ciSup ⟨max 0 (|p.1 0| + p.2 0 * x 0), Set.forall_mem_range.mpr hub⟩ ⟨s • e₀, hy₀⟩
  have hmin_eq : min (max 0 (|p.1 0| + p.2 0)) (max 0 (|p.1 0| - p.2 0)) =
      max 0 (|p.1 0| - |p.2 0|) := by
    rcases le_total (p.2 0) 0 with hle | hge
    · rw [abs_of_nonpos hle, sub_neg_eq_add]
      exact min_eq_left (max_le_max_left 0 (by linarith))
    · rw [abs_of_nonneg hge]
      exact min_eq_right (max_le_max_left 0 (by linarith))
  have : Nonempty S_x := ⟨e₀, Set.mem_insert_of_mem _ rfl⟩
  rw [gordonAuxVal_def, gordonMinMax_def]
  refine le_antisymm ?_ (le_ciInf fun x ↦ ?_)
  · rw [← hmin_eq]
    refine le_min ?_ ?_
    · exact (ciInf_le (Finite.bddBelow_range _) ⟨e₀, Set.mem_insert_of_mem _ rfl⟩).trans_eq
        (by rw [hsup_x e₀ (Set.mem_insert_of_mem _ rfl), he₀_0, mul_one])
    · exact (ciInf_le (Finite.bddBelow_range _) ⟨-e₀, Set.mem_insert _ _⟩).trans_eq
        (by rw [hsup_x (-e₀) (Set.mem_insert _ _)]; simp [he₀_0, sub_eq_add_neg])
  · rw [hsup_x x.val x.property, ← hmin_eq]
    rcases x.property with h1 | h1
    · rw [h1]; simp [he₀_0, sub_eq_add_neg]
    · rw [h1]; simp [he₀_0]

private lemma witness_aux_tail_prob :
    ((Measure.pi fun _ : Fin 1 ↦ gaussianReal 0 1).prod
      (Measure.pi fun _ : Fin 1 ↦ gaussianReal 0 1)).real
        {p | 4 < max 0 (|p.1 0| - |p.2 0|)} = 2 * gaussianQ (2 * √2) ^ 2 := by
  let ν := (gaussianReal 0 1).prod (gaussianReal 0 1)
  let A₁ : Set (ℝ × ℝ) := {w | 4 < |w.1| - |w.2|}
  let A₂ : Set (ℝ × ℝ) := {w | 4 < |w.2| - |w.1|}
  let B : Set (ℝ × ℝ) := {w | 4 < |(|w.1| - |w.2|)|}
  have hA1_meas : MeasurableSet A₁ :=
    ((continuous_abs.comp continuous_fst).sub
      (continuous_abs.comp continuous_snd)).measurable measurableSet_Ioi
  have hA2_meas : MeasurableSet A₂ :=
    ((continuous_abs.comp continuous_snd).sub
      (continuous_abs.comp continuous_fst)).measurable measurableSet_Ioi
  have hB_eq : B = A₁ ∪ A₂ := by
    ext w
    simp only [B, A₁, A₂, Set.mem_union, Set.mem_ofPred_eq, lt_abs]
    constructor
    · rintro (h | h) <;> [exact Or.inl h; exact Or.inr (by linarith)]
    · rintro (h | h) <;> [exact Or.inl h; exact Or.inr (by linarith)]
  have hdisj : Disjoint A₁ A₂ := Set.disjoint_left.mpr fun _ h1 h2 ↦
    by linarith [Set.mem_ofPred_eq.mp h1, Set.mem_ofPred_eq.mp h2]
  have hswap_eq : ν.real A₂ = ν.real A₁ := by
    have hpre : A₂ = Prod.swap ⁻¹' A₁ := by ext w; simp [A₁, A₂]
    rw [hpre]
    exact (Measure.measurePreserving_swap (μ := gaussianReal 0 1)
      (ν := gaussianReal 0 1)).measureReal_preimage hA1_meas.nullMeasurableSet
  have hB_prod : ν.real B = 4 * gaussianQ (2 * √2) ^ 2 := by
    let S : Set ℝ := {z : ℝ | 2 * √2 < |z|}
    have hS_meas : MeasurableSet S := continuous_abs.measurable measurableSet_Ioi
    let R : ℝ × ℝ → ℝ × ℝ := fun w ↦
      (cos (Real.pi / 4) * w.1 + sin (Real.pi / 4) * w.2,
        sin (Real.pi / 4) * w.1 - cos (Real.pi / 4) * w.2)
    have hmpR : MeasurePreserving R ν ν :=
      TauCeti.Probability.measurePreserving_reflection_gaussianReal (Real.pi / 4)
    have hpreB : B = R ⁻¹' (S ×ˢ S) := by
      ext w
      simp only [B, Set.mem_preimage, Set.mem_prod, S, Set.mem_ofPred_eq,
        abs_sub_abs_eq_min_abs_add_sub, lt_min_iff, R, Real.cos_pi_div_four, Real.sin_pi_div_four]
      have h2 : 0 < √2 := Real.sqrt_pos.mpr two_pos
      have hr1 : (√2 / 2) * w.1 + (√2 / 2) * w.2 = (w.1 + w.2) / √2 := by
        calc (√2 / 2) * w.1 + (√2 / 2) * w.2 = (w.1 + w.2) * (√2 / (√2 * √2)) := by
              rw [Real.mul_self_sqrt two_pos.le]; ring
          _ = (w.1 + w.2) / √2 := by field_simp
      have hr2 : (√2 / 2) * w.1 - (√2 / 2) * w.2 = (w.1 - w.2) / √2 := by
        calc (√2 / 2) * w.1 - (√2 / 2) * w.2 = (w.1 - w.2) * (√2 / (√2 * √2)) := by
              rw [Real.mul_self_sqrt two_pos.le]; ring
          _ = (w.1 - w.2) / √2 := by field_simp
      rw [hr1, hr2, abs_div, abs_div, abs_of_pos h2, lt_div_iff₀ h2, lt_div_iff₀ h2]
      have h4 : 2 * √2 * √2 = 4 := by
        rw [mul_assoc, Real.mul_self_sqrt two_pos.le]; norm_num
      rw [h4]
    rw [hpreB, hmpR.measureReal_preimage (hS_meas.prod hS_meas).nullMeasurableSet]
    have hprod : ν.real (S ×ˢ S) = ((gaussianReal 0 1).real S) ^ 2 := by
      simp [ν, Measure.real_def, Measure.prod_prod, ENNReal.toReal_mul, sq]
    rw [hprod, gaussianReal_abs_gt_eq_two_mul_gaussianQ (by positivity)]
    ring
  have hA1_eq : ν.real A₁ = 2 * gaussianQ (2 * √2) ^ 2 := by
    have hunion := measureReal_union (μ := ν) hdisj hA2_meas
    rw [← hB_eq, hswap_eq, hB_prod] at hunion
    linarith
  have hpre_φ : {p : (Fin 1 → ℝ) × (Fin 1 → ℝ) | 4 < max 0 (|p.1 0| - |p.2 0|)} =
      (fun p : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ (p.1 0, p.2 0)) ⁻¹' A₁ := by
    ext p
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, A₁]
    exact ⟨fun h ↦ (lt_max_iff.mp h).resolve_left (by norm_num), fun h ↦ lt_max_of_lt_right h⟩
  rw [hpre_φ, measurePreserving_pair0_cgmt.measureReal_preimage hA1_meas.nullMeasurableSet, hA1_eq]

private lemma witness_gaussianQ_strict :
    2 * (2 * gaussianQ (2 * √2) ^ 2) < 2 * gaussianQ 4 := by
  have hbirn := two_mul_gaussianPDFReal_div_sqrt_add_lt_gaussianQ 4
  have hrad : Real.sqrt ((4 : ℝ) ^ 2 + 4) + 4 < 17 / 2 := by
    have hsqrt : Real.sqrt ((4 : ℝ) ^ 2 + 4) < 9 / 2 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    linarith
  have hpdf4 : gaussianPDFReal 0 1 4 = (√(2 * Real.pi))⁻¹ * Real.exp (-8) := by
    rw [TauCeti.Probability.gaussianPDFReal_zero_one]; congr 1; norm_num
  have hQ4_lb : (8 / (17 * √(2 * Real.pi))) * Real.exp (-8) < 2 * gaussianQ 4 := by
    have hpos : 0 < 2 * gaussianPDFReal 0 1 4 :=
      mul_pos two_pos (gaussianPDFReal_pos 0 1 4 one_ne_zero)
    have hdiv : 4 * gaussianPDFReal 0 1 4 / 17 <
        2 * gaussianPDFReal 0 1 4 / (Real.sqrt ((4 : ℝ) ^ 2 + 4) + 4) := by
      rw [show 4 * gaussianPDFReal 0 1 4 / 17 = 2 * gaussianPDFReal 0 1 4 / (17 / 2) by ring]
      exact div_lt_div_of_pos_left hpos (by positivity) hrad
    have hlt : 4 * gaussianPDFReal 0 1 4 / 17 < gaussianQ 4 := hdiv.trans hbirn
    rw [hpdf4, inv_eq_one_div] at hlt
    have heq : (8 / (17 * √(2 * Real.pi))) * Real.exp (-8) =
        2 * (4 * (1 / √(2 * Real.pi) * Real.exp (-8)) / 17) := by ring
    linarith
  have hgord := mul_gaussianQ_lt_gaussianPDFReal (2 * √2)
  have hpdf8 : gaussianPDFReal 0 1 (2 * √2) = (√(2 * Real.pi))⁻¹ * Real.exp (-4) := by
    rw [TauCeti.Probability.gaussianPDFReal_zero_one]
    congr 2
    rw [mul_pow, Real.sq_sqrt two_pos.le]; norm_num
  have hQ2_ub : gaussianQ (2 * √2) < Real.exp (-4) / (2 * √2 * √(2 * Real.pi)) := by
    rw [hpdf8] at hgord
    rw [lt_div_iff₀ (by positivity)]
    calc gaussianQ (2 * √2) * (2 * √2 * √(2 * Real.pi))
        = (2 * √2 * gaussianQ (2 * √2)) * √(2 * Real.pi) := by ring
      _ < ((√(2 * Real.pi))⁻¹ * Real.exp (-4)) * √(2 * Real.pi) :=
          mul_lt_mul_of_pos_right hgord (Real.sqrt_pos.mpr (by positivity))
      _ = Real.exp (-4) := by
          rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.mpr (by positivity)).ne',
            one_mul]
  have hQ2_sq_ub : 4 * gaussianQ (2 * √2) ^ 2 < Real.exp (-8) / (4 * Real.pi) := by
    have hsq : gaussianQ (2 * √2) ^ 2 <
        (Real.exp (-4) / (2 * √2 * √(2 * Real.pi))) ^ 2 :=
      pow_lt_pow_left₀ hQ2_ub (gaussianQ_nonneg _) two_ne_zero
    have hrhs : 4 * (Real.exp (-4) / (2 * √2 * √(2 * Real.pi))) ^ 2 =
        Real.exp (-8) / (4 * Real.pi) := by
      rw [div_pow, ← exp_natCast_mul, show (2 : ℕ) * (-4 : ℝ) = -8 by norm_num,
        mul_pow, mul_pow, Real.sq_sqrt two_pos.le, Real.sq_sqrt (by positivity)]
      ring
    linarith
  have hpi_cmp : Real.exp (-8) / (4 * Real.pi) <
      (8 / (17 * √(2 * Real.pi))) * Real.exp (-8) := by
    have h8sqrt : 17 < 16 * √(2 * Real.pi) := by
      have hlt : (17 / 16 : ℝ) < √(2 * Real.pi) := by
        rw [Real.lt_sqrt (by norm_num)]; linarith [Real.pi_gt_three]
      linarith
    have hfrac : 1 / (4 * Real.pi) < 8 / (17 * √(2 * Real.pi)) := by
      have h2p : 2 * Real.pi = √(2 * Real.pi) * √(2 * Real.pi) :=
        (Real.mul_self_sqrt (by positivity)).symm
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      calc 1 * (17 * √(2 * Real.pi)) = 17 * √(2 * Real.pi) := by ring
        _ < (16 * √(2 * Real.pi)) * √(2 * Real.pi) :=
            mul_lt_mul_of_pos_right h8sqrt (Real.sqrt_pos.mpr (by positivity))
        _ = 8 * (4 * Real.pi) := by rw [mul_assoc, ← h2p]; ring
    calc Real.exp (-8) / (4 * Real.pi) = (1 / (4 * Real.pi)) * Real.exp (-8) := by ring
      _ < (8 / (17 * √(2 * Real.pi))) * Real.exp (-8) :=
          mul_lt_mul_of_pos_right hfrac (Real.exp_pos _)
  linarith

/-- **Nonconvex sharpness witness for CGMT ($m = n = 1$)**: taking compact nonconvex
$S_x = \{-e_0, e_0\} \subseteq \mathbb{R}^1$, compact convex
$S_y = \overline{B}(0, 1) \subseteq \mathbb{R}^1$, and $\psi = 0$, we have
$\mathbb{P}_G(\Phi(G) > 4) = 2 Q(4)$ and
$\mathbb{P}_{g, h}(\varphi(g, h) > 4) = 2 Q(2\sqrt{2})^2$, and the upper-tail CGMT bound fails
strictly: $\mathbb{P}_G(\Phi(G) > 4) > 2\,\mathbb{P}_{g, h}(\varphi(g, h) > 4)$. -/
theorem cgmt_nonconvex_upper_tail_counterexample :
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
    let S_x : Set (EuclideanSpace ℝ (Fin 1)) := {-e₀, e₀}
    let S_y : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 1
    let ψ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ _ ↦ 0
    let Φ := gordonPrimalVal S_x S_y ψ
    let φ := fun p : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ gordonAuxVal S_x S_y ψ p.1 p.2
    IsCompact S_x ∧ S_x.Nonempty ∧ ¬ Convex ℝ S_x ∧
      IsCompact S_y ∧ S_y.Nonempty ∧ Convex ℝ S_y ∧
      (TauCeti.Probability.stdGaussianMatrix 1 1).real {G | 4 < Φ G} = 2 * gaussianQ 4 ∧
      ((Measure.pi fun _ : Fin 1 ↦ gaussianReal 0 1).prod
          (Measure.pi fun _ : Fin 1 ↦ gaussianReal 0 1)).real {p | 4 < φ p} =
        2 * gaussianQ (2 * √2) ^ 2 ∧
      2 * ((Measure.pi fun _ : Fin 1 ↦ gaussianReal 0 1).prod
          (Measure.pi fun _ : Fin 1 ↦ gaussianReal 0 1)).real {p | 4 < φ p} <
        (TauCeti.Probability.stdGaussianMatrix 1 1).real {G | 4 < Φ G} := by
  intro e₀ S_x S_y ψ Φ φ
  have hSx_c : IsCompact S_x := (isCompact_singleton (x := e₀)).insert (-e₀)
  have hSy_c : IsCompact S_y := isCompact_closedBall 0 1
  have hnorm_e₀ : ‖e₀‖ = 1 := norm_single_finOne
  have hSx_nc : ¬ Convex ℝ S_x := by
    intro hconv
    have hmem : (1 / 2 : ℝ) • (-e₀) + (1 / 2 : ℝ) • e₀ ∈ S_x :=
      hconv (Set.mem_insert _ _) (Set.mem_insert_of_mem _ rfl) (by norm_num) (by norm_num)
        (by norm_num)
    have hzero : (0 : EuclideanSpace ℝ (Fin 1)) ∈ S_x := by
      simpa [smul_neg, add_neg_cancel] using hmem
    rcases hzero with h | h
    · have := congrArg norm h
      simp [norm_neg, hnorm_e₀] at this
    · have := congrArg norm h
      simp [hnorm_e₀] at this
  have hP1 : (TauCeti.Probability.stdGaussianMatrix 1 1).real {G | 4 < Φ G} = 2 * gaussianQ 4 := by
    have hpre : {G : Matrix (Fin 1) (Fin 1) ℝ | 4 < Φ G} =
        (fun G : Matrix (Fin 1) (Fin 1) ℝ ↦ G 0 0) ⁻¹' {z : ℝ | 4 < |z|} := by
      ext G; simp [Φ, S_x, S_y, ψ, e₀, witness_primal_eq_abs G]
    have hS_meas : MeasurableSet {z : ℝ | 4 < |z|} := continuous_abs.measurable measurableSet_Ioi
    rw [hpre, measurePreserving_entry00_cgmt.measureReal_preimage hS_meas.nullMeasurableSet,
      gaussianReal_abs_gt_eq_two_mul_gaussianQ (by norm_num)]
  have hP2 : ((Measure.pi fun _ : Fin 1 ↦ gaussianReal 0 1).prod
      (Measure.pi fun _ : Fin 1 ↦ gaussianReal 0 1)).real {p | 4 < φ p} =
      2 * gaussianQ (2 * √2) ^ 2 := by
    have hset : {p : (Fin 1 → ℝ) × (Fin 1 → ℝ) | 4 < φ p} =
        {p | 4 < max 0 (|p.1 0| - |p.2 0|)} := by
      ext p; simp [φ, S_x, S_y, ψ, e₀, witness_aux_eq_max p]
    rw [hset, witness_aux_tail_prob]
  exact ⟨hSx_c, ⟨e₀, Set.mem_insert_of_mem _ rfl⟩, hSx_nc,
    hSy_c, ⟨0, Metric.mem_closedBall_self zero_le_one⟩, convex_closedBall 0 1,
    hP1, hP2, hP1.symm ▸ hP2.symm ▸ witness_gaussianQ_strict⟩

end Witness

end ProbabilityTheory

end
