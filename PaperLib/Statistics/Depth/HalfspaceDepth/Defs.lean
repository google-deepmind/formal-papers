module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Real

/-!
# Halfspace Depth, Closed Halfspaces, and Central Regions

This module develops the foundational definitions and basic geometric, measure-theoretic, and
convexity API for Tukey's halfspace depth in real inner product spaces:

1. **Closed halfspaces (`PaperLib.ProbabilityTheory.IsClosedHalfspace`)**: halfspaces
   `{y : E | ⟪y, u⟫_ℝ ≤ c}` with nonzero outer normal `u ≠ 0`, closedness, Borel measurability,
   convexity, exact interior `{y : E | ⟪y, u⟫_ℝ < c}`, exact frontier `{y : E | ⟪y, u⟫_ℝ = c}`,
   and nonemptiness of the frontier.
2. **Boundary-containing closed halfspaces
   (`PaperLib.ProbabilityTheory.closedHalfspacesThrough`)**: the family
   `{y : E | ⟪y - x, u⟫_ℝ ≤ 0}` (`u ≠ 0`) of closed halfspaces containing `x` in their frontier,
   characterization via `IsClosedHalfspace H ∧ x ∈ frontier H`, nonemptiness in nontrivial spaces,
   point containment, and Borel measurability.
3. **Touching halfspaces (`PaperLib.ProbabilityTheory.IsTouchingHalfspace`)**: closed halfspaces
   `H` meeting a set `A` while keeping `interior H` disjoint from `A`, and nonemptiness of
   `frontier H ∩ A`.
4. **Halfspace depth (`PaperLib.ProbabilityTheory.halfspaceDepth`)**: Tukey's depth
   `sInf (Measure.real μ '' closedHalfspacesThrough x)`, nonnegativity, upper bound by
   `μ.real Set.univ`, lower bound by `μ.real {x}`, infimum characterization, measure monotonicity,
   point-mass perturbation bound, translation invariance, and orthogonal invariance under linear
   isometric equivalences.
5. **Minimizing halfspaces and central regions
   (`PaperLib.ProbabilityTheory.IsMinimizingHalfspace`,
   `PaperLib.ProbabilityTheory.centralRegion`,
   `PaperLib.ProbabilityTheory.strictCentralRegion`)**: upper level sets
   `{x : E | α ≤ halfspaceDepth μ x}` and strict upper level sets
   `{x : E | α < halfspaceDepth μ x}`, antitonicity in `α`, convexity, and closedness of
   `centralRegion μ α` for finite Borel measures via continuity from above.
6. **Concrete `EuclideanSpace ℝ (Fin 2)` witnesses**: exact depth values, central region at level
   `1 / 2`, minimizing halfspace witness, and touching halfspace witness for `Measure.dirac 0`.

## Main declarations

* `PaperLib.ProbabilityTheory.IsClosedHalfspace`,
  `PaperLib.ProbabilityTheory.isClosedHalfspace_def`,
  `PaperLib.ProbabilityTheory.isClosedHalfspace_iff`,
  `PaperLib.ProbabilityTheory.isClosedHalfspace_iff_ge`,
  `PaperLib.ProbabilityTheory.IsClosedHalfspace.isClosed`,
  `PaperLib.ProbabilityTheory.IsClosedHalfspace.measurableSet`,
  `PaperLib.ProbabilityTheory.IsClosedHalfspace.convex`,
  `PaperLib.ProbabilityTheory.IsClosedHalfspace.interior_eq`,
  `PaperLib.ProbabilityTheory.IsClosedHalfspace.frontier_eq`,
  `PaperLib.ProbabilityTheory.IsClosedHalfspace.nonempty_frontier`,
  `PaperLib.ProbabilityTheory.IsClosedHalfspace.frontier_nonempty`.
* `PaperLib.ProbabilityTheory.closedHalfspacesThrough`,
  `PaperLib.ProbabilityTheory.closedHalfspacesThrough_def`,
  `PaperLib.ProbabilityTheory.mem_closedHalfspacesThrough_iff`,
  `PaperLib.ProbabilityTheory.mem_closedHalfspacesThrough_of_inner_nonneg`,
  `PaperLib.ProbabilityTheory.mem_closedHalfspacesThrough_iff_isClosedHalfspace_frontier`,
  `PaperLib.ProbabilityTheory.closedHalfspacesThrough_nonempty`,
  `PaperLib.ProbabilityTheory.mem_self_of_mem_closedHalfspacesThrough`,
  `PaperLib.ProbabilityTheory.measurableSet_of_mem_closedHalfspacesThrough`.
* `PaperLib.ProbabilityTheory.IsTouchingHalfspace`,
  `PaperLib.ProbabilityTheory.isTouchingHalfspace_def`,
  `PaperLib.ProbabilityTheory.isTouchingHalfspace_iff`,
  `PaperLib.ProbabilityTheory.IsTouchingHalfspace.frontier_inter_nonempty`.
* `PaperLib.ProbabilityTheory.halfspaceDepth`,
  `PaperLib.ProbabilityTheory.halfspaceDepth_def`,
  `PaperLib.ProbabilityTheory.halfspaceDepth_eq_sInf_isClosedHalfspace`,
  `PaperLib.ProbabilityTheory.halfspaceDepth_eq_sInf_sphere`,
  `PaperLib.ProbabilityTheory.halfspaceDepth_nonneg`,
  `PaperLib.ProbabilityTheory.halfspaceDepth_le_measureReal_univ`,
  `PaperLib.ProbabilityTheory.halfspaceDepth_le_of_mem`,
  `PaperLib.ProbabilityTheory.le_halfspaceDepth_iff`,
  `PaperLib.ProbabilityTheory.exists_mem_closedHalfspacesThrough_lt`,
  `PaperLib.ProbabilityTheory.measureReal_singleton_le_halfspaceDepth`,
  `PaperLib.ProbabilityTheory.halfspaceDepth_mono`,
  `PaperLib.ProbabilityTheory.halfspaceDepth_add_dirac_le`,
  `PaperLib.ProbabilityTheory.halfspaceDepth_map_add_const`,
  `PaperLib.ProbabilityTheory.halfspaceDepth_map_linearIsometryEquiv`.
* `PaperLib.ProbabilityTheory.IsMinimizingHalfspace`,
  `PaperLib.ProbabilityTheory.isMinimizingHalfspace_def`,
  `PaperLib.ProbabilityTheory.isMinimizingHalfspace_iff`,
  `PaperLib.ProbabilityTheory.centralRegion`,
  `PaperLib.ProbabilityTheory.centralRegion_def`,
  `PaperLib.ProbabilityTheory.mem_centralRegion_iff`,
  `PaperLib.ProbabilityTheory.strictCentralRegion`,
  `PaperLib.ProbabilityTheory.strictCentralRegion_def`,
  `PaperLib.ProbabilityTheory.mem_strictCentralRegion_iff`,
  `PaperLib.ProbabilityTheory.strictCentralRegion_subset_centralRegion`,
  `PaperLib.ProbabilityTheory.centralRegion_antitone`,
  `PaperLib.ProbabilityTheory.strictCentralRegion_antitone`,
  `PaperLib.ProbabilityTheory.convex_centralRegion`,
  `PaperLib.ProbabilityTheory.convex_strictCentralRegion`,
  `PaperLib.ProbabilityTheory.isClosed_centralRegion`.
* `PaperLib.ProbabilityTheory.halfspaceDepth_dirac_zero_self`,
  `PaperLib.ProbabilityTheory.halfspaceDepth_dirac_zero_of_ne`,
  `PaperLib.ProbabilityTheory.centralRegion_dirac_zero_half`,
  `PaperLib.ProbabilityTheory.isMinimizingHalfspace_dirac_zero`,
  `PaperLib.ProbabilityTheory.isTouchingHalfspace_centralRegion_dirac_zero`.

## References

* Petra Laketa, Stanislav Nagy, *Partial reconstruction of measures from halfspace depth*,
  arXiv:2208.03959 (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory
open scoped ENNReal InnerProductSpace NNReal Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. Closed Halfspaces -/

section ClosedHalfspace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A closed halfspace in a real inner product space `E` is a set of the form
`{y : E | ⟪y, u⟫_ℝ ≤ c}` for some nonzero outer normal `u ≠ 0` and threshold `c : ℝ`. -/
@[expose] def IsClosedHalfspace (H : Set E) : Prop :=
  ∃ u : E, u ≠ 0 ∧ ∃ c : ℝ, H = {y : E | ⟪y, u⟫_ℝ ≤ c}

/-- Definitional characterization of `IsClosedHalfspace`. -/
theorem isClosedHalfspace_def (H : Set E) :
    IsClosedHalfspace H ↔ ∃ u : E, u ≠ 0 ∧ ∃ c : ℝ, H = {y : E | ⟪y, u⟫_ℝ ≤ c} :=
  Iff.rfl

/-- Grind characterization of `IsClosedHalfspace`. -/
@[grind =]
theorem isClosedHalfspace_iff {H : Set E} :
    IsClosedHalfspace H ↔ ∃ u : E, u ≠ 0 ∧ ∃ c : ℝ, H = {y : E | ⟪y, u⟫_ℝ ≤ c} :=
  Iff.rfl

/-- Lower-bound characterization of `IsClosedHalfspace`: `H` is a closed halfspace if and only if
`H = {y : E | c ≤ ⟪u, y⟫_ℝ}` for some nonzero inward normal `u ≠ 0` and threshold `c : ℝ`. -/
theorem isClosedHalfspace_iff_ge {H : Set E} :
    IsClosedHalfspace H ↔ ∃ u : E, u ≠ 0 ∧ ∃ c : ℝ, H = {y : E | c ≤ ⟪u, y⟫_ℝ} := by
  constructor
  · rintro ⟨u, hu, c, rfl⟩
    refine ⟨-u, neg_ne_zero.mpr hu, -c, ?_⟩
    ext y
    simp only [Set.mem_ofPred_eq, inner_neg_left, real_inner_comm, neg_le_neg_iff]
  · rintro ⟨u, hu, c, rfl⟩
    refine ⟨-u, neg_ne_zero.mpr hu, -c, ?_⟩
    ext y
    simp only [Set.mem_ofPred_eq, inner_neg_right, real_inner_comm, neg_le_neg_iff]

/-- Every closed halfspace is topologically closed. -/
theorem IsClosedHalfspace.isClosed {H : Set E} (hH : IsClosedHalfspace H) : IsClosed H := by
  obtain ⟨u, _, c, rfl⟩ := hH
  exact isClosed_le (continuous_id.inner continuous_const) continuous_const

/-- Every closed halfspace is Borel measurable. -/
theorem IsClosedHalfspace.measurableSet [MeasurableSpace E] [BorelSpace E]
    {H : Set E} (hH : IsClosedHalfspace H) : MeasurableSet H :=
  hH.isClosed.measurableSet

/-- Every closed halfspace is convex over `ℝ`. -/
theorem IsClosedHalfspace.convex {H : Set E} (hH : IsClosedHalfspace H) : Convex ℝ H := by
  obtain ⟨u, _, c, rfl⟩ := hH
  intro x hx y hy a b ha hb hab
  simp only [Set.mem_ofPred_eq, inner_add_left, real_inner_smul_left] at hx hy ⊢
  calc a * ⟪x, u⟫_ℝ + b * ⟪y, u⟫_ℝ
      ≤ a * c + b * c :=
        add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
    _ = c := by linear_combination c * hab

/-- The topological interior of `{y : E | ⟪y, u⟫_ℝ ≤ c}` is `{y : E | ⟪y, u⟫_ℝ < c}` whenever
`u ≠ 0`. -/
theorem IsClosedHalfspace.interior_eq {u : E} (hu : u ≠ 0) (c : ℝ) :
    interior {y : E | ⟪y, u⟫_ℝ ≤ c} = {y : E | ⟪y, u⟫_ℝ < c} := by
  apply Set.Subset.antisymm
  · intro y hy
    have hy_le : ⟪y, u⟫_ℝ ≤ c := interior_subset hy
    rcases lt_or_eq_of_le hy_le with hlt | heq
    · exact hlt
    · exfalso
      rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hy
      obtain ⟨r, hr_pos, hr_sub⟩ := hy
      let z : E := y + (r / (2 * ‖u‖)) • u
      have hz_ball : z ∈ Metric.ball y r := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg
          (by positivity)]
        have hmul : r / (2 * ‖u‖) * ‖u‖ = r / 2 := by
          field_simp
        linarith
      have hz_le : ⟪z, u⟫_ℝ ≤ c := hr_sub hz_ball
      have hz_gt : c < ⟪z, u⟫_ℝ := by
        have hinner : ⟪z, u⟫_ℝ = ⟪y, u⟫_ℝ + (r / (2 * ‖u‖)) * ⟪u, u⟫_ℝ := by
          simp only [z, inner_add_left, real_inner_smul_left]
        rw [hinner, heq, real_inner_self_eq_norm_sq]
        have hpos : 0 < (r / (2 * ‖u‖)) * ‖u‖ ^ 2 := by positivity
        linarith
      linarith
  · refine interior_maximal (fun y (hy : ⟪y, u⟫_ℝ < c) ↦ le_of_lt hy) ?_
    exact isOpen_lt (continuous_id.inner continuous_const) continuous_const

/-- The topological frontier of `{y : E | ⟪y, u⟫_ℝ ≤ c}` is `{y : E | ⟪y, u⟫_ℝ = c}` whenever
`u ≠ 0`. -/
theorem IsClosedHalfspace.frontier_eq {u : E} (hu : u ≠ 0) (c : ℝ) :
    frontier {y : E | ⟪y, u⟫_ℝ ≤ c} = {y : E | ⟪y, u⟫_ℝ = c} := by
  have hclosed : IsClosed {y : E | ⟪y, u⟫_ℝ ≤ c} :=
    isClosed_le (continuous_id.inner continuous_const) continuous_const
  rw [← closure_sdiff_interior, hclosed.closure_eq, IsClosedHalfspace.interior_eq hu c]
  ext y
  simp only [Set.mem_sdiff, Set.mem_ofPred_eq, not_lt]
  exact le_antisymm_iff.symm

/-- The frontier of `{y : E | ⟪y, u⟫_ℝ ≤ c}` is nonempty whenever `u ≠ 0`. -/
theorem IsClosedHalfspace.nonempty_frontier {u : E} (hu : u ≠ 0) (c : ℝ) :
    (frontier {y : E | ⟪y, u⟫_ℝ ≤ c}).Nonempty := by
  rw [IsClosedHalfspace.frontier_eq hu c]
  refine ⟨(c / ⟪u, u⟫_ℝ) • u, ?_⟩
  have huu : ⟪u, u⟫_ℝ ≠ 0 := inner_self_ne_zero.mpr hu
  simp only [Set.mem_ofPred_eq, real_inner_smul_left]
  exact div_mul_cancel₀ c huu

/-- Every closed halfspace has a nonempty frontier. -/
theorem IsClosedHalfspace.frontier_nonempty {H : Set E} (hH : IsClosedHalfspace H) :
    (frontier H).Nonempty := by
  obtain ⟨u, hu, c, rfl⟩ := hH
  exact IsClosedHalfspace.nonempty_frontier hu c

end ClosedHalfspace

/-! ### 2. Boundary-Containing Closed Halfspaces Through a Point -/

section ClosedHalfspacesThrough

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The collection of all closed halfspaces in `E` containing `x` in their boundary hyperplane:
`{H : Set E | ∃ u : E, u ≠ 0 ∧ H = {y : E | ⟪y - x, u⟫_ℝ ≤ 0}}`. -/
@[expose] def closedHalfspacesThrough (x : E) : Set (Set E) :=
  {H : Set E | ∃ u : E, u ≠ 0 ∧ H = {y : E | ⟪y - x, u⟫_ℝ ≤ 0}}

/-- Definitional characterization of `closedHalfspacesThrough`. -/
theorem closedHalfspacesThrough_def (x : E) :
    closedHalfspacesThrough x = {H : Set E | ∃ u : E, u ≠ 0 ∧ H = {y : E | ⟪y - x, u⟫_ℝ ≤ 0}} :=
  rfl

/-- Membership characterization for `closedHalfspacesThrough`. -/
@[grind =]
theorem mem_closedHalfspacesThrough_iff {x : E} {H : Set E} :
    H ∈ closedHalfspacesThrough x ↔ ∃ u : E, u ≠ 0 ∧ H = {y : E | ⟪y - x, u⟫_ℝ ≤ 0} :=
  Iff.rfl

/-- For every nonzero inward normal `u ≠ 0`, the closed halfspace `{y : E | 0 ≤ ⟪u, y - x⟫_ℝ}`
belongs to `closedHalfspacesThrough x`. -/
theorem mem_closedHalfspacesThrough_of_inner_nonneg {x u : E} (hu : u ≠ 0) :
    {y : E | 0 ≤ ⟪u, y - x⟫_ℝ} ∈ closedHalfspacesThrough x := by
  refine ⟨-u, neg_ne_zero.mpr hu, ?_⟩
  ext y
  simp only [Set.mem_ofPred_eq, inner_neg_right, real_inner_comm, Left.neg_nonpos_iff]

/-- A set `H` belongs to `closedHalfspacesThrough x` if and only if `H` is a closed halfspace
whose frontier contains `x`. -/
theorem mem_closedHalfspacesThrough_iff_isClosedHalfspace_frontier {x : E} {H : Set E} :
    H ∈ closedHalfspacesThrough x ↔ IsClosedHalfspace H ∧ x ∈ frontier H := by
  constructor
  · rintro ⟨u, hu, rfl⟩
    have heq : {y : E | ⟪y - x, u⟫_ℝ ≤ 0} = {y : E | ⟪y, u⟫_ℝ ≤ ⟪x, u⟫_ℝ} := by
      ext y
      simp only [Set.mem_ofPred_eq, inner_sub_left, sub_nonpos]
    refine ⟨⟨u, hu, ⟪x, u⟫_ℝ, heq⟩, ?_⟩
    rw [heq, IsClosedHalfspace.frontier_eq hu ⟪x, u⟫_ℝ]
    rfl
  · rintro ⟨⟨u, hu, c, rfl⟩, hx⟩
    rw [IsClosedHalfspace.frontier_eq hu c] at hx
    change ⟪x, u⟫_ℝ = c at hx
    refine ⟨u, hu, ?_⟩
    ext y
    simp only [Set.mem_ofPred_eq, inner_sub_left, sub_nonpos, hx]

/-- In a nontrivial real inner product space, `closedHalfspacesThrough x` is nonempty for every
point `x`. -/
theorem closedHalfspacesThrough_nonempty [Nontrivial E] (x : E) :
    (closedHalfspacesThrough x).Nonempty := by
  obtain ⟨u, hu⟩ := exists_ne (0 : E)
  exact ⟨{y : E | ⟪y - x, u⟫_ℝ ≤ 0}, u, hu, rfl⟩

/-- Every halfspace in `closedHalfspacesThrough x` contains `x`. -/
theorem mem_self_of_mem_closedHalfspacesThrough {x : E} {H : Set E}
    (hH : H ∈ closedHalfspacesThrough x) : x ∈ H := by
  obtain ⟨u, _, rfl⟩ := hH
  rw [Set.mem_ofPred_eq, sub_self, inner_zero_left]

/-- Every halfspace in `closedHalfspacesThrough x` is Borel measurable. -/
theorem measurableSet_of_mem_closedHalfspacesThrough [MeasurableSpace E] [BorelSpace E]
    {x : E} {H : Set E} (hH : H ∈ closedHalfspacesThrough x) : MeasurableSet H :=
  (mem_closedHalfspacesThrough_iff_isClosedHalfspace_frontier.mp hH).1.measurableSet

end ClosedHalfspacesThrough

/-! ### 3. Touching Halfspaces -/

section TouchingHalfspace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A closed halfspace `H` is a touching halfspace of a set `A` if `H` is a closed halfspace,
`H ∩ A` is nonempty, and `interior H` is disjoint from `A`. -/
@[expose] def IsTouchingHalfspace (H A : Set E) : Prop :=
  IsClosedHalfspace H ∧ (H ∩ A).Nonempty ∧ Disjoint (interior H) A

/-- Definitional characterization of `IsTouchingHalfspace`. -/
theorem isTouchingHalfspace_def (H A : Set E) :
    IsTouchingHalfspace H A ↔
      IsClosedHalfspace H ∧ (H ∩ A).Nonempty ∧ Disjoint (interior H) A :=
  Iff.rfl

/-- Grind characterization of `IsTouchingHalfspace`. -/
@[grind =]
theorem isTouchingHalfspace_iff {H A : Set E} :
    IsTouchingHalfspace H A ↔
      IsClosedHalfspace H ∧ (H ∩ A).Nonempty ∧ Disjoint (interior H) A :=
  Iff.rfl

/-- If `H` is a touching halfspace of `A`, then `frontier H ∩ A` is nonempty. -/
theorem IsTouchingHalfspace.frontier_inter_nonempty {H A : Set E}
    (h : IsTouchingHalfspace H A) : (frontier H ∩ A).Nonempty := by
  obtain ⟨hH, ⟨y, hyH, hyA⟩, hdisj⟩ := h
  refine ⟨y, ?_, hyA⟩
  rw [← closure_sdiff_interior, hH.isClosed.closure_eq]
  exact ⟨hyH, Set.disjoint_right.mp hdisj hyA⟩

end TouchingHalfspace

/-! ### 4. Halfspace Depth (Tukey Depth) -/

section HalfspaceDepth

/-- Tukey's halfspace depth of `x : E` with respect to a measure `μ : Measure E`, defined as
`sInf (Measure.real μ '' closedHalfspacesThrough x)`. -/
@[expose] noncomputable def halfspaceDepth {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] (μ : Measure E) (x : E) : ℝ :=
  sInf (Measure.real μ '' closedHalfspacesThrough x)

/-- Definitional characterization of `halfspaceDepth`. -/
theorem halfspaceDepth_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] (μ : Measure E) (x : E) :
    halfspaceDepth μ x = sInf (Measure.real μ '' closedHalfspacesThrough x) :=
  rfl

private lemma bddBelow_image_measureReal_closedHalfspacesThrough {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    (μ : Measure E) (x : E) :
    BddBelow (Measure.real μ '' closedHalfspacesThrough x) :=
  ⟨0, fun _ hr ↦ by rcases hr with ⟨_, _, rfl⟩; exact measureReal_nonneg⟩

/-- Halfspace depth is always nonnegative. -/
theorem halfspaceDepth_nonneg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] (μ : Measure E) (x : E) : 0 ≤ halfspaceDepth μ x :=
  Real.sInf_nonneg fun _ hr ↦ by rcases hr with ⟨_, _, rfl⟩; exact measureReal_nonneg

/-- Halfspace depth at `x` is bounded above by the total `Measure.real` mass of `μ`. -/
theorem halfspaceDepth_le_measureReal_univ {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Nontrivial E] [MeasurableSpace E] (μ : Measure E)
    [IsFiniteMeasure μ] (x : E) : halfspaceDepth μ x ≤ μ.real Set.univ := by
  obtain ⟨H, hH⟩ := closedHalfspacesThrough_nonempty x
  exact (csInf_le (bddBelow_image_measureReal_closedHalfspacesThrough μ x)
    (Set.mem_image_of_mem (Measure.real μ) hH)).trans (measureReal_mono (Set.subset_univ H))

/-- Halfspace depth at `x` is at most `μ.real H` for any `H ∈ closedHalfspacesThrough x`. -/
theorem halfspaceDepth_le_of_mem {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] {μ : Measure E} {x : E} {H : Set E}
    (hH : H ∈ closedHalfspacesThrough x) : halfspaceDepth μ x ≤ μ.real H :=
  csInf_le (bddBelow_image_measureReal_closedHalfspacesThrough μ x)
    (Set.mem_image_of_mem (Measure.real μ) hH)

/-- Lower-bound characterization of `halfspaceDepth`: `α ≤ halfspaceDepth μ x` if and only if
`α ≤ μ.real H` for all `H ∈ closedHalfspacesThrough x`. -/
theorem le_halfspaceDepth_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Nontrivial E] [MeasurableSpace E] {μ : Measure E} {x : E} {α : ℝ} :
    α ≤ halfspaceDepth μ x ↔ ∀ H ∈ closedHalfspacesThrough x, α ≤ μ.real H := by
  obtain ⟨H₀, hH₀⟩ := closedHalfspacesThrough_nonempty x
  rw [halfspaceDepth_def, le_csInf_iff (bddBelow_image_measureReal_closedHalfspacesThrough μ x)
    ⟨μ.real H₀, Set.mem_image_of_mem (Measure.real μ) hH₀⟩]
  simp only [Set.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]

/-- Strict upper-bound witness for `halfspaceDepth`: if `halfspaceDepth μ x < β`, there exists
`H ∈ closedHalfspacesThrough x` with `μ.real H < β`. -/
theorem exists_mem_closedHalfspacesThrough_lt {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Nontrivial E] [MeasurableSpace E] {μ : Measure E} {x : E} {β : ℝ}
    (h : halfspaceDepth μ x < β) : ∃ H ∈ closedHalfspacesThrough x, μ.real H < β := by
  obtain ⟨H₀, hH₀⟩ := closedHalfspacesThrough_nonempty x
  rw [halfspaceDepth_def, csInf_lt_iff (bddBelow_image_measureReal_closedHalfspacesThrough μ x)
    ⟨μ.real H₀, Set.mem_image_of_mem (Measure.real μ) hH₀⟩] at h
  obtain ⟨_, ⟨H, hH, rfl⟩, hlt⟩ := h
  exact ⟨H, hH, hlt⟩

/-- The point mass `μ.real {x}` is at most `halfspaceDepth μ x`. -/
theorem measureReal_singleton_le_halfspaceDepth {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Nontrivial E] [MeasurableSpace E] (μ : Measure E)
    [IsFiniteMeasure μ] (x : E) : μ.real {x} ≤ halfspaceDepth μ x := by
  rw [le_halfspaceDepth_iff]
  intro H hH
  exact measureReal_mono (Set.singleton_subset_iff.mpr (mem_self_of_mem_closedHalfspacesThrough hH))

private lemma halfspaceDepth_eq_zero_of_not_nontrivial {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] (μ : Measure E)
    (hE : ¬ Nontrivial E) (x : E) : halfspaceDepth μ x = 0 := by
  rw [not_nontrivial_iff_subsingleton] at hE
  have hempty : closedHalfspacesThrough x = ∅ := by
    ext H
    simp only [mem_closedHalfspacesThrough_iff, Set.mem_empty_iff_false, iff_false, not_exists,
      not_and]
    intro u hu
    exact False.elim (hu (Subsingleton.elim u 0))
  simp [halfspaceDepth_def, hempty]

private lemma exists_mem_closedHalfspacesThrough_measureReal_eq_zero_of_not_isFiniteMeasure
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Nontrivial E]
    [MeasurableSpace E] (μ : Measure E) (hfin : ¬ IsFiniteMeasure μ) (x : E) :
    ∃ H ∈ closedHalfspacesThrough x, μ.real H = 0 := by
  rw [not_isFiniteMeasure_iff] at hfin
  obtain ⟨u, hu⟩ := exists_ne (0 : E)
  let H₁ : Set E := {y : E | ⟪y - x, u⟫_ℝ ≤ 0}
  let H₂ : Set E := {y : E | ⟪y - x, -u⟫_ℝ ≤ 0}
  have hH₁ : H₁ ∈ closedHalfspacesThrough x := ⟨u, hu, rfl⟩
  have hH₂ : H₂ ∈ closedHalfspacesThrough x := ⟨-u, neg_ne_zero.mpr hu, rfl⟩
  have huniv : Set.univ ⊆ H₁ ∪ H₂ := by
    intro y _
    rcases le_total ⟪y - x, u⟫_ℝ 0 with h | h
    · exact Or.inl h
    · right
      simp only [H₂, Set.mem_ofPred_eq, inner_neg_right, neg_nonpos]
      exact h
  have htop : ⊤ ≤ μ H₁ + μ H₂ := by
    calc (⊤ : ℝ≥0∞) = μ Set.univ := hfin.symm
      _ ≤ μ (H₁ ∪ H₂) := measure_mono huniv
      _ ≤ μ H₁ + μ H₂ := measure_union_le H₁ H₂
  have hor : μ H₁ = ⊤ ∨ μ H₂ = ⊤ := by
    by_contra hnot
    push Not at hnot
    exact absurd (top_le_iff.mp htop) (ENNReal.add_ne_top.mpr hnot)
  rcases hor with h1 | h2
  · exact ⟨H₁, hH₁, by simp [Measure.real, h1]⟩
  · exact ⟨H₂, hH₂, by simp [Measure.real, h2]⟩

private lemma halfspaceDepth_eq_zero_of_not_isFiniteMeasure {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Nontrivial E] [MeasurableSpace E] (μ : Measure E)
    (hfin : ¬ IsFiniteMeasure μ) (x : E) : halfspaceDepth μ x = 0 := by
  obtain ⟨H, hH, h0⟩ :=
    exists_mem_closedHalfspacesThrough_measureReal_eq_zero_of_not_isFiniteMeasure μ hfin x
  exact le_antisymm ((halfspaceDepth_le_of_mem hH).trans_eq h0) (halfspaceDepth_nonneg μ x)

/-- Equivalence of boundary-containing and point-containing closed-halfspace definitions of
`halfspaceDepth`: `halfspaceDepth μ x` equals the infimum of `μ.real H` over all closed halfspaces
`H` containing `x`. -/
theorem halfspaceDepth_eq_sInf_isClosedHalfspace {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] (μ : Measure E) (x : E) :
    halfspaceDepth μ x = sInf (Measure.real μ '' {H : Set E | IsClosedHalfspace H ∧ x ∈ H}) := by
  have hbdd : BddBelow (Measure.real μ '' {H : Set E | IsClosedHalfspace H ∧ x ∈ H}) :=
    ⟨0, by rintro _ ⟨_, _, rfl⟩; exact measureReal_nonneg⟩
  have hsub : Measure.real μ '' closedHalfspacesThrough x ⊆
      Measure.real μ '' {H : Set E | IsClosedHalfspace H ∧ x ∈ H} := by
    rintro _ ⟨H, hH, rfl⟩
    exact ⟨H, ⟨(mem_closedHalfspacesThrough_iff_isClosedHalfspace_frontier.mp hH).1,
      mem_self_of_mem_closedHalfspacesThrough hH⟩, rfl⟩
  by_cases hE : Nontrivial E
  · by_cases hfin : IsFiniteMeasure μ
    · obtain ⟨H₀, hH₀⟩ := closedHalfspacesThrough_nonempty x
      have hne₁ : (Measure.real μ '' closedHalfspacesThrough x).Nonempty :=
        ⟨μ.real H₀, Set.mem_image_of_mem (Measure.real μ) hH₀⟩
      apply le_antisymm
      · refine le_csInf (hne₁.mono hsub) ?_
        rintro _ ⟨H, ⟨⟨u, hu, c, rfl⟩, hxH⟩, rfl⟩
        simp only [Set.mem_ofPred_eq] at hxH
        let H' : Set E := {y : E | ⟪y - x, u⟫_ℝ ≤ 0}
        have hH' : H' ∈ closedHalfspacesThrough x := ⟨u, hu, rfl⟩
        have hH'sub : H' ⊆ {y : E | ⟪y, u⟫_ℝ ≤ c} := by
          intro y hy
          simp only [H', Set.mem_ofPred_eq, inner_sub_left, sub_nonpos] at hy ⊢
          exact hy.trans hxH
        exact (halfspaceDepth_le_of_mem hH').trans (measureReal_mono hH'sub)
      · rw [halfspaceDepth_def]
        exact csInf_le_csInf hbdd hne₁ hsub
    · rw [halfspaceDepth_eq_zero_of_not_isFiniteMeasure μ hfin x]
      obtain ⟨H, hH, h0⟩ :=
        exists_mem_closedHalfspacesThrough_measureReal_eq_zero_of_not_isFiniteMeasure μ hfin x
      have h0mem : (0 : ℝ) ∈ Measure.real μ '' {H : Set E | IsClosedHalfspace H ∧ x ∈ H} :=
        h0 ▸ hsub ⟨H, hH, rfl⟩
      exact (le_antisymm (csInf_le hbdd h0mem)
        (Real.sInf_nonneg fun _ hr ↦ by rcases hr with ⟨_, _, rfl⟩; exact measureReal_nonneg)).symm
  · rw [halfspaceDepth_eq_zero_of_not_nontrivial μ hE x]
    rw [not_nontrivial_iff_subsingleton] at hE
    have hempty : {H : Set E | IsClosedHalfspace H ∧ x ∈ H} = ∅ := by
      ext H
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      rintro ⟨u, hu, -⟩
      exact False.elim (hu (Subsingleton.elim u 0))
    simp [hempty]

/-- Unit-sphere representation of `halfspaceDepth`: `halfspaceDepth μ x` equals the infimum of
`μ.real {y : E | 0 ≤ ⟪u, y - x⟫_ℝ}` as `u` ranges over the unit sphere `Metric.sphere 0 1`. -/
theorem halfspaceDepth_eq_sInf_sphere {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] (μ : Measure E) (x : E) :
    halfspaceDepth μ x =
      sInf ((fun u : Metric.sphere (0 : E) 1 ↦
        μ.real {y : E | 0 ≤ ⟪(u : E), y - x⟫_ℝ}) '' Set.univ) := by
  rw [halfspaceDepth_def]
  congr 1
  ext r
  constructor
  · rintro ⟨H, ⟨u, hu, rfl⟩, rfl⟩
    have hnorm : 0 < ‖u‖ := norm_pos_iff.mpr hu
    refine ⟨⟨‖u‖⁻¹ • (-u), by simp [norm_smul, inv_mul_cancel₀ hnorm.ne']⟩, Set.mem_univ _, ?_⟩
    refine congrArg μ.real ?_
    ext y
    simp only [Set.mem_ofPred_eq]
    rw [real_inner_smul_left, inner_neg_left, real_inner_comm]
    constructor
    · intro h
      have h' : 0 ≤ -(⟪y - x, u⟫_ℝ) := nonneg_of_mul_nonneg_right h (inv_pos.mpr hnorm)
      linarith
    · intro h
      exact mul_nonneg (inv_nonneg.mpr hnorm.le) (neg_nonneg.mpr h)
  · rintro ⟨u, -, rfl⟩
    have hu : (u : E) ≠ 0 := by
      intro h0
      have h1 : ‖(u : E)‖ = 1 := by simp
      simp [h0] at h1
    exact ⟨{y : E | 0 ≤ ⟪(u : E), y - x⟫_ℝ},
      mem_closedHalfspacesThrough_of_inner_nonneg hu, rfl⟩

/-- Monotonicity of `halfspaceDepth` with respect to measure domination `μ ≤ ν` when `ν` is
finite. -/
theorem halfspaceDepth_mono {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] {μ ν : Measure E} [IsFiniteMeasure ν] (hμν : μ ≤ ν) (x : E) :
    halfspaceDepth μ x ≤ halfspaceDepth ν x := by
  by_cases hE : Nontrivial E
  · rw [le_halfspaceDepth_iff]
    intro H hH
    exact (halfspaceDepth_le_of_mem hH).trans
      (ENNReal.toReal_mono (measure_ne_top ν H) (hμν H))
  · rw [halfspaceDepth_eq_zero_of_not_nontrivial μ hE,
      halfspaceDepth_eq_zero_of_not_nontrivial ν hE]

/-- Adding a point mass of weight `δ ≥ 0` at `a` increases the halfspace depth at `x` by at most
`δ`. -/
theorem halfspaceDepth_add_dirac_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Nontrivial E] [MeasurableSpace E] (ν : Measure E) [IsFiniteMeasure ν]
    (a x : E) {δ : ℝ} (hδ : 0 ≤ δ) :
    halfspaceDepth (ν + ENNReal.ofReal δ • Measure.dirac a) x ≤ halfspaceDepth ν x + δ := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨H, hH, hlt⟩ :=
    exists_mem_closedHalfspacesThrough_lt (lt_add_of_pos_right (halfspaceDepth ν x) hε)
  have h1 : ν H ≠ ⊤ := measure_ne_top ν H
  have hdirac_le : (Measure.dirac a : Measure E) H ≤ 1 :=
    (measure_mono (Set.subset_univ H)).trans_eq measure_univ
  have h2 : (ENNReal.ofReal δ • Measure.dirac a) H ≠ ⊤ := by
    rw [smul_apply, smul_eq_mul]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ne_top_of_le_ne_top ENNReal.one_ne_top hdirac_le)
  have hmeas : (ν + ENNReal.ofReal δ • Measure.dirac a).real H =
      ν.real H + (ENNReal.ofReal δ • Measure.dirac a).real H := by
    simp only [Measure.real, add_apply]
    exact ENNReal.toReal_add h1 h2
  have hdirac : (ENNReal.ofReal δ • Measure.dirac a).real H ≤ δ := by
    rw [Measure.real, smul_apply, smul_eq_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hδ]
    have hle1 : ((Measure.dirac a : Measure E) H).toReal ≤ 1 := by
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top hdirac_le
    nlinarith
  have hle : halfspaceDepth (ν + ENNReal.ofReal δ • Measure.dirac a) x ≤
      (ν + ENNReal.ofReal δ • Measure.dirac a).real H :=
    halfspaceDepth_le_of_mem hH
  linarith

/-- Translation invariance of `halfspaceDepth`: pushing forward `μ` by `y ↦ y + v` preserves the
halfspace depth at `x + v`. -/
theorem halfspaceDepth_map_add_const {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) (x v : E) :
    halfspaceDepth (μ.map (fun y ↦ y + v)) (x + v) = halfspaceDepth μ x := by
  have hset : Measure.real (μ.map (fun y ↦ y + v)) '' closedHalfspacesThrough (x + v) =
      Measure.real μ '' closedHalfspacesThrough x := by
    ext r
    constructor
    · rintro ⟨H, ⟨u, hu, rfl⟩, rfl⟩
      let H₀ : Set E := {y : E | ⟪y - x, u⟫_ℝ ≤ 0}
      have hH₀ : H₀ ∈ closedHalfspacesThrough x := ⟨u, hu, rfl⟩
      have hpre : (fun y : E ↦ y + v) ⁻¹' {y : E | ⟪y - (x + v), u⟫_ℝ ≤ 0} = H₀ := by
        ext y
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, H₀, add_sub_add_right_eq_sub]
      have hmeas_set : MeasurableSet {y : E | ⟪y - (x + v), u⟫_ℝ ≤ 0} :=
        measurableSet_of_mem_closedHalfspacesThrough ⟨u, hu, rfl⟩
      refine ⟨H₀, hH₀, ?_⟩
      simp only [Measure.real]
      rw [Measure.map_apply (measurable_add_const v) hmeas_set, hpre]
    · rintro ⟨H₀, ⟨u, hu, rfl⟩, rfl⟩
      let H : Set E := {y : E | ⟪y - (x + v), u⟫_ℝ ≤ 0}
      have hH : H ∈ closedHalfspacesThrough (x + v) := ⟨u, hu, rfl⟩
      have hpre : (fun y : E ↦ y + v) ⁻¹' H = {y : E | ⟪y - x, u⟫_ℝ ≤ 0} := by
        ext y
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, H, add_sub_add_right_eq_sub]
      have hmeas_set : MeasurableSet H := measurableSet_of_mem_closedHalfspacesThrough hH
      refine ⟨H, hH, ?_⟩
      simp only [Measure.real]
      rw [Measure.map_apply (measurable_add_const v) hmeas_set, hpre]
  rw [halfspaceDepth_def, hset, halfspaceDepth_def]

/-- Orthogonal invariance of `halfspaceDepth`: pushing forward `μ` by a linear isometric
equivalence `T : E ≃ₗᵢ[ℝ] E` preserves the halfspace depth at `T x`. -/
theorem halfspaceDepth_map_linearIsometryEquiv {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    (T : E ≃ₗᵢ[ℝ] E) (x : E) :
    halfspaceDepth (μ.map T) (T x) = halfspaceDepth μ x := by
  have hset : Measure.real (μ.map T) '' closedHalfspacesThrough (T x) =
      Measure.real μ '' closedHalfspacesThrough x := by
    ext r
    constructor
    · rintro ⟨H, ⟨v, hv, rfl⟩, rfl⟩
      have hu : T.symm v ≠ 0 := fun h ↦ hv (by simpa using congrArg T h)
      let H₀ : Set E := {y : E | ⟪y - x, T.symm v⟫_ℝ ≤ 0}
      have hH₀ : H₀ ∈ closedHalfspacesThrough x := ⟨T.symm v, hu, rfl⟩
      have hpre : (T : E → E) ⁻¹' {z : E | ⟪z - T x, v⟫_ℝ ≤ 0} = H₀ := by
        ext y
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, H₀, ← map_sub]
        rw [← T.apply_symm_apply v, T.inner_map_map, T.apply_symm_apply]
      have hmeas_set : MeasurableSet {z : E | ⟪z - T x, v⟫_ℝ ≤ 0} :=
        measurableSet_of_mem_closedHalfspacesThrough ⟨v, hv, rfl⟩
      refine ⟨H₀, hH₀, ?_⟩
      simp only [Measure.real]
      rw [Measure.map_apply T.continuous.measurable hmeas_set, hpre]
    · rintro ⟨H₀, ⟨u, hu, rfl⟩, rfl⟩
      have hv : T u ≠ 0 := by simpa using T.injective.ne hu
      let H : Set E := {z : E | ⟪z - T x, T u⟫_ℝ ≤ 0}
      have hH : H ∈ closedHalfspacesThrough (T x) := ⟨T u, hv, rfl⟩
      have hpre : (T : E → E) ⁻¹' H = {y : E | ⟪y - x, u⟫_ℝ ≤ 0} := by
        ext y
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, H, ← map_sub, T.inner_map_map]
      have hmeas_set : MeasurableSet H := measurableSet_of_mem_closedHalfspacesThrough hH
      refine ⟨H, hH, ?_⟩
      simp only [Measure.real]
      rw [Measure.map_apply T.continuous.measurable hmeas_set, hpre]
  rw [halfspaceDepth_def, hset, halfspaceDepth_def]

end HalfspaceDepth

/-! ### 5. Minimizing Halfspaces and Central Regions -/

section CentralRegions

/-- A closed halfspace `H` is a minimizing halfspace for `μ` at `x` if
`H ∈ closedHalfspacesThrough x` and `μ.real H = halfspaceDepth μ x`. -/
@[expose] def IsMinimizingHalfspace {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] (μ : Measure E) (x : E) (H : Set E) : Prop :=
  H ∈ closedHalfspacesThrough x ∧ μ.real H = halfspaceDepth μ x

/-- Definitional characterization of `IsMinimizingHalfspace`. -/
theorem isMinimizingHalfspace_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] (μ : Measure E) (x : E) (H : Set E) :
    IsMinimizingHalfspace μ x H ↔
      H ∈ closedHalfspacesThrough x ∧ μ.real H = halfspaceDepth μ x :=
  Iff.rfl

/-- Simp and grind characterization of `IsMinimizingHalfspace`. -/
@[simp, grind =]
theorem isMinimizingHalfspace_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] {μ : Measure E} {x : E} {H : Set E} :
    IsMinimizingHalfspace μ x H ↔
      H ∈ closedHalfspacesThrough x ∧ μ.real H = halfspaceDepth μ x :=
  Iff.rfl

/-- The halfspace depth central region (upper level set) at level `α : ℝ`:
`{x : E | α ≤ halfspaceDepth μ x}`. -/
@[expose] def centralRegion {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] (μ : Measure E) (α : ℝ) : Set E :=
  {x : E | α ≤ halfspaceDepth μ x}

/-- Definitional characterization of `centralRegion`. -/
theorem centralRegion_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] (μ : Measure E) (α : ℝ) :
    centralRegion μ α = {x : E | α ≤ halfspaceDepth μ x} :=
  rfl

/-- Membership characterization for `centralRegion`. -/
@[simp, grind =]
theorem mem_centralRegion_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] {μ : Measure E} {α : ℝ} {x : E} :
    x ∈ centralRegion μ α ↔ α ≤ halfspaceDepth μ x :=
  Iff.rfl

/-- The strict halfspace depth central region at level `α : ℝ`:
`{x : E | α < halfspaceDepth μ x}`. -/
@[expose] def strictCentralRegion {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] (μ : Measure E) (α : ℝ) : Set E :=
  {x : E | α < halfspaceDepth μ x}

/-- Definitional characterization of `strictCentralRegion`. -/
theorem strictCentralRegion_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] (μ : Measure E) (α : ℝ) :
    strictCentralRegion μ α = {x : E | α < halfspaceDepth μ x} :=
  rfl

/-- Membership characterization for `strictCentralRegion`. -/
@[simp, grind =]
theorem mem_strictCentralRegion_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] {μ : Measure E} {α : ℝ} {x : E} :
    x ∈ strictCentralRegion μ α ↔ α < halfspaceDepth μ x :=
  Iff.rfl

/-- Every strict central region is contained in the corresponding central region. -/
theorem strictCentralRegion_subset_centralRegion {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] (μ : Measure E) (α : ℝ) :
    strictCentralRegion μ α ⊆ centralRegion μ α :=
  fun _ hx ↦ mem_centralRegion_iff.mpr (le_of_lt (mem_strictCentralRegion_iff.mp hx))

/-- Central regions are antitone in the depth level `α`: if `β ≤ α`, then
`centralRegion μ α ⊆ centralRegion μ β`. -/
theorem centralRegion_antitone {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] (μ : Measure E) : Antitone (centralRegion μ) :=
  fun _ _ h _ hx ↦ mem_centralRegion_iff.mpr (h.trans (mem_centralRegion_iff.mp hx))

/-- Strict central regions are antitone in the depth level `α`: if `β ≤ α`, then
`strictCentralRegion μ α ⊆ strictCentralRegion μ β`. -/
theorem strictCentralRegion_antitone {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] (μ : Measure E) : Antitone (strictCentralRegion μ) :=
  fun _ _ h _ hx ↦ mem_strictCentralRegion_iff.mpr
    (lt_of_le_of_lt h (mem_strictCentralRegion_iff.mp hx))

private lemma exists_closedHalfspacesThrough_subset_of_convexComb {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x y : E} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    {H : Set E} (hH : H ∈ closedHalfspacesThrough (a • x + b • y)) :
    (∃ Hx ∈ closedHalfspacesThrough x, Hx ⊆ H) ∨
      (∃ Hy ∈ closedHalfspacesThrough y, Hy ⊆ H) := by
  obtain ⟨u, hu, rfl⟩ := hH
  let z : E := a • x + b • y
  have hcomb : a * ⟪x - z, u⟫_ℝ + b * ⟪y - z, u⟫_ℝ = 0 := by
    calc a * ⟪x - z, u⟫_ℝ + b * ⟪y - z, u⟫_ℝ
        = ⟪a • (x - z) + b • (y - z), u⟫_ℝ := by
          rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
      _ = ⟪0, u⟫_ℝ := by
          congr 1
          simp only [z, smul_sub, sub_add_sub_comm, ← add_smul, hab, one_smul, sub_self]
      _ = 0 := inner_zero_left u
  have hor : ⟪x - z, u⟫_ℝ ≤ 0 ∨ ⟪y - z, u⟫_ℝ ≤ 0 := by
    by_contra hnot
    push Not at hnot
    obtain ⟨hx_pos, hy_pos⟩ := hnot
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      rw [hb1] at hcomb
      linarith
    · have ha_mul : 0 < a * ⟪x - z, u⟫_ℝ := mul_pos ha_pos hx_pos
      have hb_mul : 0 ≤ b * ⟪y - z, u⟫_ℝ := mul_nonneg hb (le_of_lt hy_pos)
      linarith
  rcases hor with hxz | hyz
  · left
    refine ⟨{w : E | ⟪w - x, u⟫_ℝ ≤ 0}, ⟨u, hu, rfl⟩, fun w hw ↦ ?_⟩
    simp only [Set.mem_ofPred_eq] at hw ⊢
    have hsplit : w - z = (w - x) + (x - z) := by abel
    rw [hsplit, inner_add_left]
    linarith
  · right
    refine ⟨{w : E | ⟪w - y, u⟫_ℝ ≤ 0}, ⟨u, hu, rfl⟩, fun w hw ↦ ?_⟩
    simp only [Set.mem_ofPred_eq] at hw ⊢
    have hsplit : w - z = (w - y) + (y - z) := by abel
    rw [hsplit, inner_add_left]
    linarith

/-- Every halfspace depth central region `centralRegion μ α` is convex. -/
theorem convex_centralRegion {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] (μ : Measure E) (α : ℝ) : Convex ℝ (centralRegion μ α) := by
  intro x hx y hy a b ha hb hab
  rw [mem_centralRegion_iff] at hx hy ⊢
  by_cases hE : Nontrivial E
  · by_cases hfin : IsFiniteMeasure μ
    · rw [le_halfspaceDepth_iff]
      intro H hH
      rcases exists_closedHalfspacesThrough_subset_of_convexComb ha hb hab hH with
        ⟨Hx, hHx, hsub⟩ | ⟨Hy, hHy, hsub⟩
      · exact hx.trans ((halfspaceDepth_le_of_mem hHx).trans (measureReal_mono hsub))
      · exact hy.trans ((halfspaceDepth_le_of_mem hHy).trans (measureReal_mono hsub))
    · have hzero : ∀ w : E, halfspaceDepth μ w = 0 :=
        halfspaceDepth_eq_zero_of_not_isFiniteMeasure μ hfin
      rwa [hzero, ← hzero x]
  · have hzero : ∀ w : E, halfspaceDepth μ w = 0 :=
      halfspaceDepth_eq_zero_of_not_nontrivial μ hE
    rwa [hzero, ← hzero x]

/-- Every strict halfspace depth central region `strictCentralRegion μ α` is convex in a
nontrivial space. -/
theorem convex_strictCentralRegion {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Nontrivial E] [MeasurableSpace E] (μ : Measure E) (α : ℝ) :
    Convex ℝ (strictCentralRegion μ α) := by
  intro x hx y hy a b ha hb hab
  rw [mem_strictCentralRegion_iff] at hx hy ⊢
  by_cases hfin : IsFiniteMeasure μ
  · let m : ℝ := min (halfspaceDepth μ x) (halfspaceDepth μ y)
    have hm : α < m := lt_min hx hy
    have hle : m ≤ halfspaceDepth μ (a • x + b • y) := by
      rw [le_halfspaceDepth_iff]
      intro H hH
      rcases exists_closedHalfspacesThrough_subset_of_convexComb ha hb hab hH with
        ⟨Hx, hHx, hsub⟩ | ⟨Hy, hHy, hsub⟩
      · exact (min_le_left _ _).trans
          ((halfspaceDepth_le_of_mem hHx).trans (measureReal_mono hsub))
      · exact (min_le_right _ _).trans
          ((halfspaceDepth_le_of_mem hHy).trans (measureReal_mono hsub))
    exact lt_of_lt_of_le hm hle
  · have hzero : ∀ w : E, halfspaceDepth μ w = 0 :=
      halfspaceDepth_eq_zero_of_not_isFiniteMeasure μ hfin
    rwa [hzero, ← hzero x]

/-- Every halfspace depth central region `centralRegion μ α` of a finite Borel measure is
topologically closed. -/
theorem isClosed_centralRegion {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [IsFiniteMeasure μ] (α : ℝ) :
    IsClosed (centralRegion μ α) := by
  by_cases hE : Nontrivial E
  · rw [← isOpen_compl_iff, Metric.isOpen_iff]
    intro x hx
    simp only [Set.mem_compl_iff, mem_centralRegion_iff, not_le] at hx
    obtain ⟨H, hH, hlt⟩ := exists_mem_closedHalfspacesThrough_lt hx
    obtain ⟨u, hu, rfl⟩ := hH
    let Hn : ℕ → Set E := fun n ↦ {y : E | ⟪y - x, u⟫_ℝ ≤ 1 / ((n : ℝ) + 1)}
    have hanti : Antitone Hn := by
      intro m n hmn y hy
      simp only [Hn, Set.mem_ofPred_eq] at hy ⊢
      have hdiv : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) := by
        gcongr
      exact hy.trans hdiv
    have hinter : (⋂ n : ℕ, Hn n) = {y : E | ⟪y - x, u⟫_ℝ ≤ 0} := by
      ext y
      simp only [Set.mem_iInter, Hn, Set.mem_ofPred_eq]
      constructor
      · intro hy
        apply le_of_forall_pos_le_add
        intro ε hε
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
        have hyn := hy n
        linarith
      · intro hy n
        have hpos : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
        linarith
    have hmeas : ∀ n : ℕ, MeasurableSet (Hn n) := fun n ↦
      (isClosed_le ((continuous_id.sub continuous_const).inner continuous_const)
        continuous_const).measurableSet
    have htend_enn : Tendsto (fun n : ℕ ↦ μ (Hn n)) atTop
        (𝓝 (μ {y : E | ⟪y - x, u⟫_ℝ ≤ 0})) := by
      rw [← hinter]
      exact tendsto_measure_iInter_atTop (fun n ↦ (hmeas n).nullMeasurableSet) hanti
        ⟨0, measure_ne_top μ (Hn 0)⟩
    have htend : Tendsto (fun n : ℕ ↦ μ.real (Hn n)) atTop
        (𝓝 (μ.real {y : E | ⟪y - x, u⟫_ℝ ≤ 0})) :=
      (ENNReal.continuousAt_toReal (measure_ne_top μ _)).tendsto.comp htend_enn
    obtain ⟨N, hN⟩ := (tendsto_order.1 htend).2 α hlt |>.exists
    have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
    refine ⟨1 / (((N : ℝ) + 1) * ‖u‖), by positivity, fun z hz ↦ ?_⟩
    simp only [Set.mem_compl_iff, mem_centralRegion_iff, not_le]
    let Hz : Set E := {y : E | ⟪y - z, u⟫_ℝ ≤ 0}
    have hHz : Hz ∈ closedHalfspacesThrough z := ⟨u, hu, rfl⟩
    have hsub : Hz ⊆ Hn N := by
      intro y hy
      simp only [Hz, Hn, Set.mem_ofPred_eq] at hy ⊢
      have hdist : ‖z - x‖ < 1 / (((N : ℝ) + 1) * ‖u‖) := by
        simpa [Metric.mem_ball, dist_eq_norm] using hz
      have hcs : ⟪z - x, u⟫_ℝ ≤ ‖z - x‖ * ‖u‖ := real_inner_le_norm (z - x) u
      have hmul : ‖z - x‖ * ‖u‖ < (1 / (((N : ℝ) + 1) * ‖u‖)) * ‖u‖ :=
        mul_lt_mul_of_pos_right hdist hu_pos
      have hcancel : (1 / (((N : ℝ) + 1) * ‖u‖)) * ‖u‖ = 1 / ((N : ℝ) + 1) := by
        field_simp
      have hsplit : y - x = (y - z) + (z - x) := by abel
      rw [hsplit, inner_add_left]
      linarith
    exact (halfspaceDepth_le_of_mem hHz).trans_lt
      ((measureReal_mono hsub (measure_ne_top μ (Hn N))).trans_lt hN)
  · have heq : centralRegion μ α = Set.ofPred (fun _ : E ↦ α ≤ 0) := by
      ext x
      simp [mem_centralRegion_iff, halfspaceDepth_eq_zero_of_not_nontrivial μ hE x]
    rw [heq]
    exact isClosed_const

end CentralRegions

/-! ### 6. Concrete `EuclideanSpace ℝ (Fin 2)` Witnesses -/

section Witnesses

private lemma single_zero_one_ne_zero :
    EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ≠ 0 := by
  intro h
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
  simp at h0

/-- For the Dirac measure at `0` in `EuclideanSpace ℝ (Fin 2)`, the halfspace depth at `0` equals
`1`. -/
theorem halfspaceDepth_dirac_zero_self :
    halfspaceDepth (Measure.dirac (0 : EuclideanSpace ℝ (Fin 2))) 0 = 1 := by
  let μ : Measure (EuclideanSpace ℝ (Fin 2)) := Measure.dirac 0
  have hle : halfspaceDepth μ 0 ≤ 1 := by
    simpa [μ] using halfspaceDepth_le_measureReal_univ μ 0
  have hge : 1 ≤ halfspaceDepth μ 0 := by
    have hsing : μ.real {(0 : EuclideanSpace ℝ (Fin 2))} = 1 := by
      simp [μ, Measure.real]
    simpa [hsing] using measureReal_singleton_le_halfspaceDepth μ 0
  exact le_antisymm hle hge

/-- For the Dirac measure at `0` in `EuclideanSpace ℝ (Fin 2)`, the halfspace depth at any nonzero
point `x ≠ 0` equals `0`. -/
theorem halfspaceDepth_dirac_zero_of_ne {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    halfspaceDepth (Measure.dirac (0 : EuclideanSpace ℝ (Fin 2))) x = 0 := by
  let μ : Measure (EuclideanSpace ℝ (Fin 2)) := Measure.dirac 0
  let H : Set (EuclideanSpace ℝ (Fin 2)) := {y | ⟪y - x, -x⟫_ℝ ≤ 0}
  have hH : H ∈ closedHalfspacesThrough x := ⟨-x, neg_ne_zero.mpr hx, rfl⟩
  have hnot : (0 : EuclideanSpace ℝ (Fin 2)) ∉ H := by
    simp only [H, Set.mem_ofPred_eq, zero_sub, inner_neg_left, inner_neg_right, neg_neg,
      real_inner_self_eq_norm_sq, not_le]
    exact sq_pos_of_pos (norm_pos_iff.mpr hx)
  have hzero : μ.real H = 0 := by
    rw [Measure.real, Measure.dirac_apply' 0 (measurableSet_of_mem_closedHalfspacesThrough hH),
      Set.indicator_of_notMem hnot, ENNReal.toReal_zero]
  exact le_antisymm ((halfspaceDepth_le_of_mem hH).trans_eq hzero) (halfspaceDepth_nonneg μ x)

/-- For the Dirac measure at `0` in `EuclideanSpace ℝ (Fin 2)`, the central region at level
`1 / 2` is the singleton `{0}`. -/
theorem centralRegion_dirac_zero_half :
    centralRegion (Measure.dirac (0 : EuclideanSpace ℝ (Fin 2))) (1 / 2) = {0} := by
  ext x
  rw [mem_centralRegion_iff, Set.mem_singleton_iff]
  by_cases hx : x = 0
  · subst hx
    rw [halfspaceDepth_dirac_zero_self]
    norm_num
  · rw [halfspaceDepth_dirac_zero_of_ne hx]
    norm_num [hx]

/-- Concrete minimizing halfspace witness in `EuclideanSpace ℝ (Fin 2)`: the closed halfspace
`{y | ⟪y, EuclideanSpace.single 0 1⟫_ℝ ≤ 0}` is a minimizing halfspace for `Measure.dirac 0` at
`0`. -/
theorem isMinimizingHalfspace_dirac_zero :
    IsMinimizingHalfspace (Measure.dirac (0 : EuclideanSpace ℝ (Fin 2))) 0
      {y : EuclideanSpace ℝ (Fin 2) | ⟪y, EuclideanSpace.single 0 (1 : ℝ)⟫_ℝ ≤ 0} := by
  let u : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  let H : Set (EuclideanSpace ℝ (Fin 2)) := {y | ⟪y, u⟫_ℝ ≤ 0}
  have hH : H ∈ closedHalfspacesThrough (0 : EuclideanSpace ℝ (Fin 2)) := by
    refine ⟨u, single_zero_one_ne_zero, ?_⟩
    ext y
    simp [H]
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ H := by
    simp [H]
  have hmass : (Measure.dirac (0 : EuclideanSpace ℝ (Fin 2))).real H = 1 := by
    rw [Measure.real, Measure.dirac_apply' 0 (measurableSet_of_mem_closedHalfspacesThrough hH),
      Set.indicator_of_mem h0_mem, Pi.one_apply, ENNReal.toReal_one]
  exact ⟨hH, hmass.trans halfspaceDepth_dirac_zero_self.symm⟩

/-- Concrete touching-halfspace witness in `EuclideanSpace ℝ (Fin 2)`: the closed halfspace
`{y | ⟪y, EuclideanSpace.single 0 1⟫_ℝ ≤ 0}` touches `centralRegion (Measure.dirac 0) (1 / 2)`. -/
theorem isTouchingHalfspace_centralRegion_dirac_zero :
    IsTouchingHalfspace
      {y : EuclideanSpace ℝ (Fin 2) | ⟪y, EuclideanSpace.single 0 (1 : ℝ)⟫_ℝ ≤ 0}
      (centralRegion (Measure.dirac (0 : EuclideanSpace ℝ (Fin 2))) (1 / 2)) := by
  let u : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  rw [centralRegion_dirac_zero_half, isTouchingHalfspace_iff]
  refine ⟨⟨u, single_zero_one_ne_zero, 0, rfl⟩, ⟨0, by simp, rfl⟩, ?_⟩
  rw [IsClosedHalfspace.interior_eq single_zero_one_ne_zero 0]
  simp [Set.disjoint_singleton_right]

end Witnesses

end PaperLib.ProbabilityTheory

end
