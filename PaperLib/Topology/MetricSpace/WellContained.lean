module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.lpSpace

/-!
# Metric Complements and Well-Contained Sets in Pseudometric Spaces

For a subset $S$ of a pseudometric space $(X, d)$, the *metric complement* (`Metric.metricCompl`)
$$-S := \{x \in X \mid \exists \alpha > 0,\ \forall y \in S,\ \alpha \le d(x, y)\}$$
isolates the points separated from $S$ by a strictly positive uniform distance margin. Formulating
$-S$ directly with an existential margin avoids any nonemptiness precondition on $S$ (giving
$-\emptyset = X$), while agreeing with $\{x \in X \mid 0 < \mathrm{infDist}(x, S)\}$ whenever $S$
is nonempty. Classically, $-S = (\overline{S})^c = \mathrm{int}(S^c)$, so double complementation
$-(-S) = \mathrm{int}(\overline{S})$ extracts the regular-open core of $\overline{S}$, triple
complementation stabilizes on open sets ($-(-(-S)) = -S$), quadruple complementation stabilizes on
all subsets ($-(-(-(-S))) = -(-S)$), and convexity restores exact involutivity $-(-S) = S$ for open
convex subsets of real seminormed spaces.

For two subsets $K, S \subseteq X$, *well-containedness* $K \Subset S$ (`Metric.IsWellContained`)
asserts the existence of a uniform margin $r > 0$ such that every point within distance $< r$ of
some point of $K$ belongs to $S$ (equivalently, `thickening r K ⊆ S`). This relation sits strictly
between the topological condition $\overline{K} \subseteq \mathrm{int}(S)$ and compact interior
containment: when $K$ is compact, $K \Subset S \iff K \subseteq \mathrm{int}(S)$, whereas in
infinite-dimensional spaces concentric balls satisfy $\overline{B}(x, r) \Subset B(x, R)$ for all
$r < R$ without compactness.

## Main declarations

- `Metric.metricCompl`, `Metric.metricCompl_def`, `Metric.mem_metricCompl_iff`,
  `Metric.metricCompl_eq_compl_closure`, `Metric.metricCompl_eq_interior_compl`,
  `Metric.mem_metricCompl_iff_exists_ball_subset_compl`,
  `Metric.mem_metricCompl_iff_exists_closedBall_subset_compl`,
  `Metric.mem_metricCompl_iff_infDist_pos`:
  metric complement $-S$ and topological, ball, and nonempty infimal-distance characterizations.
- `Metric.metricCompl_empty`, `Metric.metricCompl_univ`, `Metric.metricCompl_closure`,
  `Metric.metricCompl_anti`, `Metric.metricCompl_union`, `Metric.union_metricCompl_subset`,
  `Metric.dense_union_metricCompl`, `Metric.metricCompl_metricCompl_eq_interior_closure`,
  `IsOpen.metricCompl_metricCompl_metricCompl`,
  `Metric.metricCompl_metricCompl_metricCompl_metricCompl`:
  Boolean calculus, classical density of $S \cup (-S)$, and Kuratowski stabilization of iterated
  metric complements.
- `Metric.mem_metricCompl_iff_norm`, `Convex.metricCompl_metricCompl_eq_self`,
  `Bornology.IsBounded.metricCompl_nonempty`,
  `Metric.metricCompl_metricCompl_metricCompl_singleton_zero_ne`,
  `Metric.metricCompl_metricCompl_compl_singleton_zero_ne`,
  `Metric.union_metricCompl_ssubset_metricCompl_inter_real`:
  seminormed and normed space exactness, exterior witnesses for bounded sets, and sharpness
  counterexamples on $\mathbb{R}$.
- `Metric.IsWellContained`, `Metric.isWellContained_def`,
  `Metric.isWellContained_iff_exists_thickening_subset`,
  `Metric.isWellContained_iff_exists_forall_ball_subset`,
  `Metric.isWellContained_iff_exists_forall_closedBall_subset`,
  `Metric.isWellContained_iff_exists_cthickening_subset`,
  `Metric.isWellContained_iff_exists_infDist_le_subset`,
  `Metric.isWellContained_iff_compl_separation`:
  well-containedness $K \Subset S$ and uniform neighborhood and separation characterizations.
- `Metric.IsWellContained.closure_subset_interior`, `Metric.isWellContained_closure_left`,
  `Metric.isWellContained_interior_right`, `Metric.union_isWellContained_iff`,
  `Metric.isWellContained_inter_iff`, `Set.Finite.biUnion_isWellContained_iff`,
  `Set.Finite.isWellContained_biInter_iff`, `IsCompact.isWellContained_of_subset_open`,
  `IsCompact.isWellContained_iff_subset_interior`, `Metric.closedBall_isWellContained_ball`,
  `Metric.ball_isWellContained_ball`, `LipschitzWith.isWellContained_preimage`:
  permanence laws, compactness equivalence, concentric ball inclusions, and Lipschitz pullbacks.
- `Metric.closedBall_zero_one_isWellContained_ball_two_lp_two`,
  `Metric.not_isCompact_closedBall_zero_one_lp_two`,
  `Metric.planarHorizontalAxis`, `Metric.planarHyperbolicStrip`,
  `Metric.closure_planarHorizontalAxis_subset_interior_planarHyperbolicStrip`,
  `Metric.not_isWellContained_planarHorizontalAxis_planarHyperbolicStrip`:
  infinite-dimensional Hilbert-space positive non-compact witness in
  $\ell^2(\mathbb{N}, \mathbb{R})$ and planar Euclidean closed-axis-in-hyperbolic-strip negative
  witness in $\mathbb{R}^2$.

## References

* Douglas S. Bridges, *Uniform Continuity of Boundary Crossing for Convex Sets*,
  arXiv:2610.34039 (2026) (source licensed under CC BY 4.0).
-/

public section

open Bornology Set
open scoped NNReal ENNReal

namespace Metric

/-! ### Metric Complements and Topological Characterizations -/

section MetricCompl

variable {X : Type*} [PseudoMetricSpace X]

/-- The metric complement `-s` of a subset `s` of a pseudometric space `X`: the set of points at
strictly positive uniform distance from every point of `s`. Unlike `{x | 0 < infDist x s}`, this
quantifier formulation requires no nonemptiness guard and satisfies `metricCompl ∅ = univ`. -/
def metricCompl (s : Set X) : Set X :=
  {x : X | ∃ α > 0, ∀ y ∈ s, α ≤ dist x y}

/-- Equational unfolding of `Metric.metricCompl`. -/
theorem metricCompl_def (s : Set X) :
    metricCompl s = {x : X | ∃ α > 0, ∀ y ∈ s, α ≤ dist x y} := by
  rfl

/-- Membership in `Metric.metricCompl s` means uniform positive distance from every element of
`s`. -/
theorem mem_metricCompl_iff {s : Set X} {x : X} :
    x ∈ metricCompl s ↔ ∃ α > 0, ∀ y ∈ s, α ≤ dist x y := by
  rfl

/-- A point belongs to the metric complement of `s` if and only if it does not belong to the
topological closure of `s`. -/
theorem mem_metricCompl_iff_notMem_closure {s : Set X} {x : X} :
    x ∈ metricCompl s ↔ x ∉ closure s := by
  rw [mem_metricCompl_iff, Metric.mem_closure_iff]
  push Not
  rfl

/-- In any pseudometric space, the metric complement of `s` equals the complement of `closure s`. -/
theorem metricCompl_eq_compl_closure (s : Set X) :
    metricCompl s = (closure s)ᶜ :=
  Set.ext fun _ ↦ mem_metricCompl_iff_notMem_closure

/-- In any pseudometric space, the metric complement of `s` equals the topological interior of the
set-theoretic complement `sᶜ`. -/
theorem metricCompl_eq_interior_compl (s : Set X) :
    metricCompl s = interior sᶜ := by
  rw [metricCompl_eq_compl_closure, interior_compl]

/-- A point belongs to `metricCompl s` if and only if some open ball of positive radius around it
lies entirely in `sᶜ`. -/
theorem mem_metricCompl_iff_exists_ball_subset_compl {s : Set X} {x : X} :
    x ∈ metricCompl s ↔ ∃ r > 0, ball x r ⊆ sᶜ := by
  rw [mem_metricCompl_iff]
  refine exists_congr fun r ↦ and_congr_right fun _ ↦
    ⟨fun h y hy hys ↦ ?_, fun h y hys ↦ ?_⟩
  · exact (mem_ball.mp hy).not_ge (dist_comm x y ▸ h y hys)
  · exact le_of_not_gt fun hxy ↦ h (mem_ball.mpr (dist_comm x y ▸ hxy)) hys

/-- A point belongs to `metricCompl s` if and only if some closed ball of positive radius around it
lies entirely in `sᶜ`. -/
theorem mem_metricCompl_iff_exists_closedBall_subset_compl {s : Set X} {x : X} :
    x ∈ metricCompl s ↔ ∃ r > 0, closedBall x r ⊆ sᶜ := by
  rw [mem_metricCompl_iff_exists_ball_subset_compl]
  constructor
  · rintro ⟨r, hr, h⟩
    exact ⟨r / 2, half_pos hr, (closedBall_subset_ball (half_lt_self hr)).trans h⟩
  · rintro ⟨r, hr, h⟩
    exact ⟨r, hr, ball_subset_closedBall.trans h⟩

/-- The metric complement of any subset of a pseudometric space is open. -/
theorem isOpen_metricCompl (s : Set X) : IsOpen (metricCompl s) :=
  metricCompl_eq_compl_closure s ▸ isClosed_closure.isOpen_compl

/-- Every open subset disjoint from `s` (i.e., contained in `sᶜ`) lies in `metricCompl s`. -/
theorem subset_metricCompl_of_isOpen_subset_compl {U s : Set X} (hU : IsOpen U) (hUs : U ⊆ sᶜ) :
    U ⊆ metricCompl s :=
  metricCompl_eq_interior_compl s ▸ interior_maximal hUs hU

/-- Every open ball contained in `sᶜ` is contained in `metricCompl s`. -/
theorem ball_subset_metricCompl_of_subset_compl {s : Set X} {x : X} {r : ℝ}
    (h : ball x r ⊆ sᶜ) : ball x r ⊆ metricCompl s :=
  subset_metricCompl_of_isOpen_subset_compl isOpen_ball h

/-- If an open ball of positive radius around `x` is contained in `sᶜ`, then `x ∈ metricCompl s`. -/
theorem mem_metricCompl_of_ball_subset_compl {s : Set X} {x : X} {r : ℝ} (hr : 0 < r)
    (h : ball x r ⊆ sᶜ) : x ∈ metricCompl s :=
  ball_subset_metricCompl_of_subset_compl h (mem_ball_self hr)

/-- The metric complement of `s` is contained in the set-theoretic complement `sᶜ`. -/
theorem metricCompl_subset_compl (s : Set X) : metricCompl s ⊆ sᶜ :=
  metricCompl_eq_interior_compl s ▸ interior_subset

/-- A point in `metricCompl s` does not belong to `s`. -/
theorem notMem_of_mem_metricCompl {s : Set X} {x : X} (hx : x ∈ metricCompl s) : x ∉ s :=
  metricCompl_subset_compl s hx

/-- Every subset `s` is disjoint from its metric complement `metricCompl s`. -/
theorem disjoint_metricCompl_right (s : Set X) : Disjoint s (metricCompl s) :=
  disjoint_compl_right.mono_right (metricCompl_subset_compl s)

/-- The metric complement `metricCompl s` is disjoint from `s`. -/
theorem disjoint_metricCompl_left (s : Set X) : Disjoint (metricCompl s) s :=
  (disjoint_metricCompl_right s).symm

/-- The closure of `s` is disjoint from `metricCompl s`. -/
theorem disjoint_closure_metricCompl (s : Set X) : Disjoint (closure s) (metricCompl s) :=
  metricCompl_eq_compl_closure s ▸ disjoint_compl_right

/-- The topological frontier of `s` is disjoint from `metricCompl s`. -/
theorem disjoint_frontier_metricCompl (s : Set X) : Disjoint (frontier s) (metricCompl s) :=
  (disjoint_closure_metricCompl s).mono_left frontier_subset_closure

/-- For a nonempty subset `s`, membership in `metricCompl s` is equivalent to strictly positive
infimal distance `0 < infDist x s`. -/
theorem mem_metricCompl_iff_infDist_pos {s : Set X} (hs : s.Nonempty) {x : X} :
    x ∈ metricCompl s ↔ 0 < infDist x s := by
  rw [mem_metricCompl_iff]
  exact ⟨fun ⟨α, hα, h⟩ ↦ hα.trans_le ((le_infDist hs).mpr h),
    fun h ↦ ⟨infDist x s, h, fun y hy ↦ infDist_le_dist_of_mem hy⟩⟩

/-- For a nonempty subset `s`, `metricCompl s` coincides with `{x | 0 < infDist x s}`. -/
theorem metricCompl_eq_setOf_infDist_pos {s : Set X} (hs : s.Nonempty) :
    metricCompl s = {x : X | 0 < infDist x s} :=
  Set.ext fun _ ↦ mem_metricCompl_iff_infDist_pos hs

/-! ### Boolean Calculus and Iterated Metric Complements -/

/-- The metric complement of the empty set is the whole space `Set.univ`. -/
@[simp, grind =]
theorem metricCompl_empty : metricCompl (∅ : Set X) = Set.univ := by
  rw [metricCompl_eq_compl_closure, closure_empty, compl_empty]

/-- The metric complement of the whole space `Set.univ` is empty. -/
@[simp, grind =]
theorem metricCompl_univ : metricCompl (Set.univ : Set X) = ∅ := by
  rw [metricCompl_eq_compl_closure, closure_univ, compl_univ]

/-- Taking the metric complement is invariant under replacing `s` by `closure s`. -/
@[simp, grind =]
theorem metricCompl_closure (s : Set X) : metricCompl (closure s) = metricCompl s := by
  rw [metricCompl_eq_compl_closure, closure_closure, ← metricCompl_eq_compl_closure]

/-- Metric complementation is antitone with respect to set inclusion. -/
theorem metricCompl_anti {s t : Set X} (hst : s ⊆ t) : metricCompl t ⊆ metricCompl s := by
  rw [metricCompl_eq_compl_closure, metricCompl_eq_compl_closure]
  exact compl_subset_compl.mpr (closure_mono hst)

/-- De Morgan law for binary unions: `metricCompl (s ∪ t) = metricCompl s ∩ metricCompl t`. -/
@[simp]
theorem metricCompl_union (s t : Set X) :
    metricCompl (s ∪ t) = metricCompl s ∩ metricCompl t := by
  simp only [metricCompl_eq_compl_closure, closure_union, compl_union]

/-- One-way De Morgan inclusion for binary intersections:
`metricCompl s ∪ metricCompl t ⊆ metricCompl (s ∩ t)`. -/
theorem union_metricCompl_subset (s t : Set X) :
    metricCompl s ∪ metricCompl t ⊆ metricCompl (s ∩ t) :=
  union_subset (metricCompl_anti inter_subset_left) (metricCompl_anti inter_subset_right)

/-- For every subset `s`, the union `s ∪ metricCompl s` is dense in the ambient space `X`. -/
theorem dense_union_metricCompl (s : Set X) : Dense (s ∪ metricCompl s) := by
  intro x
  by_cases hx : x ∈ closure s
  · exact closure_mono subset_union_left hx
  · exact subset_closure (Or.inr (mem_metricCompl_iff_notMem_closure.mpr hx))

/-- The double metric complement `metricCompl (metricCompl s)` equals the regular-open core
`interior (closure s)`. -/
theorem metricCompl_metricCompl_eq_interior_closure (s : Set X) :
    metricCompl (metricCompl s) = interior (closure s) := by
  rw [metricCompl_eq_interior_compl, metricCompl_eq_compl_closure, compl_compl]

/-- Every open subset `s` is contained in its double metric complement
`metricCompl (metricCompl s)`. -/
theorem subset_metricCompl_metricCompl_of_isOpen {s : Set X} (hs : IsOpen s) :
    s ⊆ metricCompl (metricCompl s) :=
  metricCompl_metricCompl_eq_interior_closure s ▸ interior_maximal subset_closure hs

/-- For every subset `s`, `metricCompl s` is contained in the triple metric complement
`metricCompl (metricCompl (metricCompl s))`. -/
theorem subset_metricCompl_metricCompl_metricCompl (s : Set X) :
    metricCompl s ⊆ metricCompl (metricCompl (metricCompl s)) :=
  subset_metricCompl_metricCompl_of_isOpen (isOpen_metricCompl s)

/-- For an open subset `s`, the triple metric complement equals the single metric complement:
`metricCompl (metricCompl (metricCompl s)) = metricCompl s`. -/
theorem _root_.IsOpen.metricCompl_metricCompl_metricCompl {s : Set X} (hs : IsOpen s) :
    metricCompl (metricCompl (metricCompl s)) = metricCompl s :=
  Subset.antisymm (metricCompl_anti (subset_metricCompl_metricCompl_of_isOpen hs))
    (subset_metricCompl_metricCompl_metricCompl s)

/-- Unconditional Kuratowski quadruple stabilization of metric complements:
`metricCompl⁴ s = metricCompl² s` for every subset `s` of a pseudometric space. -/
@[simp]
theorem metricCompl_metricCompl_metricCompl_metricCompl (s : Set X) :
    metricCompl (metricCompl (metricCompl (metricCompl s))) = metricCompl (metricCompl s) :=
  (isOpen_metricCompl s).metricCompl_metricCompl_metricCompl

end MetricCompl

/-! ### Seminormed and Normed Space Exactness and Sharpness on `ℝ` -/

section MetricComplNormed

/-- Norm characterization of `Metric.metricCompl` in a seminormed additive commutative group. -/
theorem mem_metricCompl_iff_norm {E : Type*} [SeminormedAddCommGroup E] {s : Set E} {x : E} :
    x ∈ metricCompl s ↔ ∃ α > 0, ∀ y ∈ s, α ≤ ‖x - y‖ := by
  simp only [mem_metricCompl_iff, dist_eq_norm]

/-- Every open convex subset `s` of a real seminormed vector space equals its own double metric
complement: `metricCompl (metricCompl s) = s`. -/
theorem _root_.Convex.metricCompl_metricCompl_eq_self {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {s : Set E} (hs_open : IsOpen s) (hs_conv : Convex ℝ s) :
    metricCompl (metricCompl s) = s := by
  rcases s.eq_empty_or_nonempty with rfl | hs_ne
  · rw [metricCompl_empty, metricCompl_univ]
  · rw [metricCompl_metricCompl_eq_interior_closure,
      hs_conv.interior_closure_eq_interior_of_nonempty_interior (hs_open.interior_eq.symm ▸ hs_ne),
      hs_open.interior_eq]

/-- Every metrically bounded subset of a nontrivial real normed vector space has nonempty metric
complement. -/
theorem _root_.Bornology.IsBounded.metricCompl_nonempty {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Nontrivial E] {s : Set E} (hs : Bornology.IsBounded s) :
    (metricCompl s).Nonempty := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  obtain ⟨R, hR⟩ := hs.subset_closedBall (0 : E)
  set M : ℝ := max R 0 + 1
  have hM_pos : 0 < M := by positivity
  refine ⟨(M / ‖v‖) • v, mem_metricCompl_iff_norm.mpr ⟨1, one_pos, fun y hy ↦ ?_⟩⟩
  have hx_norm : ‖(M / ‖v‖) • v‖ = M := by
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hM_pos.le hv_pos.le),
      div_mul_cancel₀ M hv_pos.ne']
  have hy_norm : ‖y‖ ≤ R := by simpa using mem_closedBall.mp (hR hy)
  have h_rev : ‖(M / ‖v‖) • v‖ - ‖y‖ ≤ ‖(M / ‖v‖) • v - y‖ := norm_sub_norm_le _ _
  linarith [le_max_left R 0]

/-- On `ℝ`, the metric complement of `{0}` is the punctured line `{0}ᶜ`. -/
theorem metricCompl_singleton_zero_real :
    metricCompl ({0} : Set ℝ) = ({0} : Set ℝ)ᶜ := by
  rw [metricCompl_eq_compl_closure, isClosed_singleton.closure_eq]

/-- On `ℝ`, the punctured line `{0}ᶜ` is dense, so its metric complement is empty. -/
theorem metricCompl_compl_singleton_zero_real :
    metricCompl (({0} : Set ℝ)ᶜ) = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  rintro x ⟨α, hα, h⟩
  by_cases hx : x = 0
  · subst hx
    have hmem : α / 2 ∈ ({0} : Set ℝ)ᶜ := ne_of_gt (half_pos hα)
    have hle := h (α / 2) hmem
    rw [Real.dist_eq, zero_sub, abs_neg, abs_of_pos (half_pos hα)] at hle
    linarith
  · have hle := h x hx
    rw [dist_self] at hle
    linarith

/-- Sharpness of openness in `IsOpen.metricCompl_metricCompl_metricCompl`: for the closed non-open
singleton `{0} ⊆ ℝ`, the triple metric complement equals `Set.univ` rather than `{0}ᶜ`. -/
theorem metricCompl_metricCompl_metricCompl_singleton_zero_ne :
    metricCompl (metricCompl (metricCompl ({0} : Set ℝ))) ≠ metricCompl ({0} : Set ℝ) := by
  rw [metricCompl_singleton_zero_real, metricCompl_compl_singleton_zero_real, metricCompl_empty]
  intro h
  have h0 : (0 : ℝ) ∈ ({0} : Set ℝ)ᶜ := h ▸ mem_univ (0 : ℝ)
  exact h0 rfl

/-- Sharpness of convexity in `Convex.metricCompl_metricCompl_eq_self`: the open non-convex
punctured line `{0}ᶜ ⊆ ℝ` satisfies `metricCompl (metricCompl {0}ᶜ) = univ ≠ {0}ᶜ`. -/
theorem metricCompl_metricCompl_compl_singleton_zero_ne :
    metricCompl (metricCompl (({0} : Set ℝ)ᶜ)) ≠ ({0} : Set ℝ)ᶜ := by
  rw [metricCompl_compl_singleton_zero_real, metricCompl_empty]
  intro h
  have h0 : (0 : ℝ) ∈ ({0} : Set ℝ)ᶜ := h ▸ mem_univ (0 : ℝ)
  exact h0 rfl

/-- Sharpness of `Metric.union_metricCompl_subset`: for the disjoint open half-lines `(-∞, 0)` and
`(0, ∞)` in `ℝ`, the union of their metric complements is strictly contained in the metric
complement of their intersection. -/
theorem union_metricCompl_ssubset_metricCompl_inter_real :
    metricCompl (Iio (0 : ℝ)) ∪ metricCompl (Ioi (0 : ℝ)) ⊂
      metricCompl (Iio (0 : ℝ) ∩ Ioi (0 : ℝ)) := by
  refine ssubset_iff_subset_ne.mpr ⟨union_metricCompl_subset _ _, fun h ↦ ?_⟩
  have h_inter : Iio (0 : ℝ) ∩ Ioi (0 : ℝ) = ∅ := by
    ext x
    simp only [mem_inter_iff, mem_Iio, mem_Ioi, mem_empty_iff_false, iff_false, not_and]
    intro hx
    linarith
  have h0_rhs : (0 : ℝ) ∈ metricCompl (Iio (0 : ℝ) ∩ Ioi (0 : ℝ)) := by
    rw [h_inter, metricCompl_empty]
    exact mem_univ 0
  have h0_lhs : (0 : ℝ) ∈ metricCompl (Iio (0 : ℝ)) ∪ metricCompl (Ioi (0 : ℝ)) := h.symm ▸ h0_rhs
  rcases h0_lhs with ⟨α, hα, hneg⟩ | ⟨α, hα, hpos⟩
  · have hmem : -α / 2 ∈ Iio (0 : ℝ) := mem_Iio.mpr (by linarith)
    have hle := hneg (-α / 2) hmem
    rw [Real.dist_eq, zero_sub, neg_div, neg_neg, abs_of_pos (half_pos hα)] at hle
    linarith
  · have hmem : α / 2 ∈ Ioi (0 : ℝ) := mem_Ioi.mpr (half_pos hα)
    have hle := hpos (α / 2) hmem
    rw [Real.dist_eq, zero_sub, abs_neg, abs_of_pos (half_pos hα)] at hle
    linarith

end MetricComplNormed

/-! ### Well-Contained Sets and Uniform Neighborhood Characterizations -/

section WellContained

variable {X : Type*} [PseudoMetricSpace X]

/-- A subset `K` of a pseudometric space `X` is *well contained* in `S` if there exists a uniform
margin `r > 0` such that every point within distance `< r` of some point of `K` lies in `S`
(equivalently, `thickening r K ⊆ S`). -/
def IsWellContained (K S : Set X) : Prop :=
  ∃ r > 0, ∀ x, (∃ y ∈ K, dist x y < r) → x ∈ S

/-- Unfolding characterization of `Metric.IsWellContained`. -/
theorem isWellContained_def (K S : Set X) :
    IsWellContained K S ↔ ∃ r > 0, ∀ x, (∃ y ∈ K, dist x y < r) → x ∈ S := by
  rfl

/-- `K` is well contained in `S` if and only if some positive open `r`-thickening of `K` is
contained in `S`. -/
theorem isWellContained_iff_exists_thickening_subset {K S : Set X} :
    IsWellContained K S ↔ ∃ r > 0, thickening r K ⊆ S := by
  simp_rw [isWellContained_def, subset_def, mem_thickening_iff]

/-- `K` is well contained in `S` if and only if there exists `r > 0` such that every open ball
`ball y r` centered at `y ∈ K` is contained in `S`. -/
theorem isWellContained_iff_exists_forall_ball_subset {K S : Set X} :
    IsWellContained K S ↔ ∃ r > 0, ∀ y ∈ K, ball y r ⊆ S := by
  simp_rw [isWellContained_iff_exists_thickening_subset, thickening_eq_biUnion_ball,
    iUnion₂_subset_iff]

/-- `K` is well contained in `S` if and only if there exists `r > 0` such that every closed ball
`closedBall y r` centered at `y ∈ K` is contained in `S`. -/
theorem isWellContained_iff_exists_forall_closedBall_subset {K S : Set X} :
    IsWellContained K S ↔ ∃ r > 0, ∀ y ∈ K, closedBall y r ⊆ S := by
  rw [isWellContained_iff_exists_forall_ball_subset]
  constructor
  · rintro ⟨r, hr, h⟩
    exact ⟨r / 2, half_pos hr,
      fun y hy ↦ (closedBall_subset_ball (half_lt_self hr)).trans (h y hy)⟩
  · rintro ⟨r, hr, h⟩
    exact ⟨r, hr, fun y hy ↦ ball_subset_closedBall.trans (h y hy)⟩

/-- `K` is well contained in `S` if and only if some positive closed `r`-thickening
`cthickening r K` is contained in `S`. -/
theorem isWellContained_iff_exists_cthickening_subset {K S : Set X} :
    IsWellContained K S ↔ ∃ r > 0, cthickening r K ⊆ S := by
  rw [isWellContained_iff_exists_thickening_subset]
  constructor
  · rintro ⟨r, hr, h⟩
    exact ⟨r / 2, half_pos hr, (cthickening_subset_thickening' hr (half_lt_self hr) K).trans h⟩
  · rintro ⟨r, hr, h⟩
    exact ⟨r, hr, (thickening_subset_cthickening r K).trans h⟩

/-- For a nonempty subset `K`, `K` is well contained in `S` if and only if some positive sublevel
set `{x | infDist x K ≤ r}` of the real infimal distance is contained in `S`. -/
theorem isWellContained_iff_exists_infDist_le_subset {K S : Set X} (hK : K.Nonempty) :
    IsWellContained K S ↔ ∃ r > 0, {x : X | infDist x K ≤ r} ⊆ S := by
  rw [isWellContained_iff_exists_thickening_subset]
  constructor
  · rintro ⟨r, hr, hS⟩
    refine ⟨r / 2, half_pos hr, fun x hx ↦ hS ?_⟩
    have hlt : infDist x K < r := lt_of_le_of_lt hx (half_lt_self hr)
    by_contra hnot
    have hle : ∀ y ∈ K, r ≤ dist x y := fun y hy ↦
      le_of_not_gt fun hxy ↦ hnot (mem_thickening_iff.mpr ⟨y, hy, hxy⟩)
    exact hlt.not_ge ((le_infDist hK).mpr hle)
  · rintro ⟨r, hr, hS⟩
    refine ⟨r, hr, fun x hx ↦ hS ?_⟩
    obtain ⟨y, hy, hxy⟩ := mem_thickening_iff.mp hx
    exact (infDist_le_dist_of_mem hy).trans hxy.le

/-- `K` is well contained in `S` if and only if `K` and `Sᶜ` are separated by a uniform positive
distance `r > 0`. -/
theorem isWellContained_iff_compl_separation {K S : Set X} :
    IsWellContained K S ↔ ∃ r > 0, ∀ x ∈ K, ∀ y ∈ Sᶜ, r ≤ dist x y := by
  rw [isWellContained_def]
  refine exists_congr fun r ↦ and_congr_right fun _ ↦
    ⟨fun h x hx y hy ↦ ?_, fun h z ⟨x, hx, hzx⟩ ↦ ?_⟩
  · exact le_of_not_gt fun hxy ↦ hy (h y ⟨x, hx, dist_comm y x ▸ hxy⟩)
  · by_contra hz
    exact hzx.not_ge (dist_comm z x ▸ h x hx z hz)

/-! ### Permanence, Lattice Algebra, Compactness, Balls, and Lipschitz Pullback -/

/-- If `K` is well contained in `S`, then `K ⊆ S`. -/
theorem IsWellContained.subset {K S : Set X} (h : IsWellContained K S) : K ⊆ S := by
  obtain ⟨r, hr, hS⟩ := isWellContained_iff_exists_thickening_subset.mp h
  exact (self_subset_thickening hr K).trans hS

/-- If `K` is well contained in `S`, then `closure K ⊆ interior S`. -/
theorem IsWellContained.closure_subset_interior {K S : Set X} (h : IsWellContained K S) :
    closure K ⊆ interior S := by
  obtain ⟨r, hr, hS⟩ := isWellContained_iff_exists_thickening_subset.mp h
  exact (closure_subset_thickening hr K).trans (interior_maximal hS isOpen_thickening)

/-- If `K` is well contained in `S`, then `K ⊆ interior S`. -/
theorem IsWellContained.subset_interior {K S : Set X} (h : IsWellContained K S) :
    K ⊆ interior S :=
  subset_closure.trans h.closure_subset_interior

/-- Well-containedness in `S` is invariant under replacing `K` by `closure K`. -/
@[simp]
theorem isWellContained_closure_left {K S : Set X} :
    IsWellContained (closure K) S ↔ IsWellContained K S := by
  simp_rw [isWellContained_iff_exists_thickening_subset, thickening_closure]

/-- Well-containedness of `K` in `S` is invariant under replacing `S` by `interior S`. -/
@[simp]
theorem isWellContained_interior_right {K S : Set X} :
    IsWellContained K (interior S) ↔ IsWellContained K S := by
  simp_rw [isWellContained_iff_exists_thickening_subset, isOpen_thickening.subset_interior_iff]

/-- The empty set is well contained in every subset `S`. -/
@[simp, grind ←]
theorem empty_isWellContained (S : Set X) : IsWellContained ∅ S :=
  isWellContained_iff_exists_thickening_subset.mpr ⟨1, one_pos, by simp⟩

/-- Every subset `K` is well contained in the ambient space `Set.univ`. -/
@[simp, grind ←]
theorem isWellContained_univ (K : Set X) : IsWellContained K Set.univ :=
  isWellContained_iff_exists_thickening_subset.mpr ⟨1, one_pos, subset_univ _⟩

/-- A subset `K` is well contained in `∅` if and only if `K = ∅`. -/
@[simp]
theorem isWellContained_empty_iff {K : Set X} : IsWellContained K ∅ ↔ K = ∅ := by
  refine ⟨fun h ↦ eq_empty_of_subset h.subset rfl, ?_⟩
  rintro rfl
  exact empty_isWellContained ∅

/-- A singleton `{x}` is well contained in `S` if and only if `x ∈ interior S`. -/
@[simp]
theorem singleton_isWellContained_iff {x : X} {S : Set X} :
    IsWellContained {x} S ↔ x ∈ interior S := by
  refine ⟨fun h ↦ singleton_subset_iff.mp h.subset_interior, fun hx ↦ ?_⟩
  obtain ⟨U, hUS, hU_open, hxU⟩ := mem_interior.mp hx
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU_open x hxU
  refine isWellContained_iff_exists_thickening_subset.mpr ⟨r, hr, ?_⟩
  rw [thickening_singleton]
  exact hball.trans hUS

/-- For an open set `S`, a singleton `{x}` is well contained in `S` if and only if `x ∈ S`. -/
theorem _root_.IsOpen.singleton_isWellContained_iff {x : X} {S : Set X} (hS : IsOpen S) :
    IsWellContained {x} S ↔ x ∈ S := by
  rw [Metric.singleton_isWellContained_iff, hS.interior_eq]

/-- Left-antitonicity (subset heredity) of `Metric.IsWellContained`. -/
theorem IsWellContained.mono_left {K₁ K₂ S : Set X} (hK : K₁ ⊆ K₂) (h : IsWellContained K₂ S) :
    IsWellContained K₁ S := by
  obtain ⟨r, hr, hS⟩ := isWellContained_iff_exists_thickening_subset.mp h
  exact isWellContained_iff_exists_thickening_subset.mpr
    ⟨r, hr, (thickening_subset_of_subset r hK).trans hS⟩

/-- Right-monotonicity of `Metric.IsWellContained`. -/
theorem IsWellContained.mono_right {K S₁ S₂ : Set X} (h : IsWellContained K S₁) (hS : S₁ ⊆ S₂) :
    IsWellContained K S₂ := by
  obtain ⟨r, hr, hS₁⟩ := isWellContained_iff_exists_thickening_subset.mp h
  exact isWellContained_iff_exists_thickening_subset.mpr ⟨r, hr, hS₁.trans hS⟩

/-- Transitivity of `Metric.IsWellContained`. -/
theorem IsWellContained.trans {K M S : Set X} (hKM : IsWellContained K M)
    (hMS : IsWellContained M S) : IsWellContained K S :=
  hKM.mono_right hMS.subset

/-- If `K₁` and `K₂` are each well contained in `S`, then `K₁ ∪ K₂` is well contained in `S`. -/
theorem IsWellContained.union_left {K₁ K₂ S : Set X} (h₁ : IsWellContained K₁ S)
    (h₂ : IsWellContained K₂ S) : IsWellContained (K₁ ∪ K₂) S := by
  obtain ⟨r₁, hr₁, hS₁⟩ := isWellContained_iff_exists_thickening_subset.mp h₁
  obtain ⟨r₂, hr₂, hS₂⟩ := isWellContained_iff_exists_thickening_subset.mp h₂
  refine isWellContained_iff_exists_thickening_subset.mpr ⟨min r₁ r₂, lt_min hr₁ hr₂, ?_⟩
  rw [thickening_union]
  exact union_subset ((thickening_mono (min_le_left _ _) K₁).trans hS₁)
    ((thickening_mono (min_le_right _ _) K₂).trans hS₂)

/-- Binary union characterization on the left: `K₁ ∪ K₂` is well contained in `S` if and only if
both `K₁` and `K₂` are well contained in `S`. -/
@[simp]
theorem union_isWellContained_iff {K₁ K₂ S : Set X} :
    IsWellContained (K₁ ∪ K₂) S ↔ IsWellContained K₁ S ∧ IsWellContained K₂ S :=
  ⟨fun h ↦ ⟨h.mono_left subset_union_left, h.mono_left subset_union_right⟩,
    fun ⟨h₁, h₂⟩ ↦ h₁.union_left h₂⟩

/-- If `K` is well contained in both `S₁` and `S₂`, then `K` is well contained in `S₁ ∩ S₂`. -/
theorem IsWellContained.inter_right {K S₁ S₂ : Set X} (h₁ : IsWellContained K S₁)
    (h₂ : IsWellContained K S₂) : IsWellContained K (S₁ ∩ S₂) := by
  obtain ⟨r₁, hr₁, hS₁⟩ := isWellContained_iff_exists_thickening_subset.mp h₁
  obtain ⟨r₂, hr₂, hS₂⟩ := isWellContained_iff_exists_thickening_subset.mp h₂
  refine isWellContained_iff_exists_thickening_subset.mpr ⟨min r₁ r₂, lt_min hr₁ hr₂, ?_⟩
  exact subset_inter ((thickening_mono (min_le_left _ _) K).trans hS₁)
    ((thickening_mono (min_le_right _ _) K).trans hS₂)

/-- Binary intersection characterization on the right: `K` is well contained in `S₁ ∩ S₂` if and
only if `K` is well contained in both `S₁` and `S₂`. -/
@[simp]
theorem isWellContained_inter_iff {K S₁ S₂ : Set X} :
    IsWellContained K (S₁ ∩ S₂) ↔ IsWellContained K S₁ ∧ IsWellContained K S₂ :=
  ⟨fun h ↦ ⟨h.mono_right inter_subset_left, h.mono_right inter_subset_right⟩,
    fun ⟨h₁, h₂⟩ ↦ h₁.inter_right h₂⟩

/-- Finite indexed union characterization: for a finite index set `I`, `⋃ i ∈ I, K i` is well
contained in `S` if and only if every `K i` (`i ∈ I`) is well contained in `S`. -/
theorem _root_.Set.Finite.biUnion_isWellContained_iff {ι : Type*} {I : Set ι} (hI : I.Finite)
    {K : ι → Set X} {S : Set X} :
    IsWellContained (⋃ i ∈ I, K i) S ↔ ∀ i ∈ I, IsWellContained (K i) S := by
  refine ⟨fun h i hi ↦ h.mono_left (subset_biUnion_of_mem hi), ?_⟩
  refine Set.Finite.induction_on I hI (by simp) fun {a s} _ _ ih h ↦ ?_
  rw [biUnion_insert, union_isWellContained_iff]
  exact ⟨h a (mem_insert a s), ih fun i hi ↦ h i (mem_insert_of_mem a hi)⟩

/-- Finite indexed intersection characterization: for a finite index set `I`, `K` is well contained
in `⋂ i ∈ I, S i` if and only if `K` is well contained in every `S i` (`i ∈ I`). -/
theorem _root_.Set.Finite.isWellContained_biInter_iff {ι : Type*} {I : Set ι} (hI : I.Finite)
    {K : Set X} {S : ι → Set X} :
    IsWellContained K (⋂ i ∈ I, S i) ↔ ∀ i ∈ I, IsWellContained K (S i) := by
  refine ⟨fun h i hi ↦ h.mono_right (biInter_subset_of_mem hi), ?_⟩
  refine Set.Finite.induction_on I hI (by simp) fun {a s} _ _ ih h ↦ ?_
  rw [biInter_insert, isWellContained_inter_iff]
  exact ⟨h a (mem_insert a s), ih fun i hi ↦ h i (mem_insert_of_mem a hi)⟩

/-- Metric-complement bridge: if `K` is well contained in `S`, then `K` lies in the metric
complement of `Sᶜ`. -/
theorem IsWellContained.subset_metricCompl_compl {K S : Set X} (h : IsWellContained K S) :
    K ⊆ metricCompl Sᶜ := by
  rw [metricCompl_eq_interior_compl, compl_compl]
  exact h.subset_interior

/-- Metric-complement bridge: if `K` is well contained in `S`, then `Sᶜ` lies in the metric
complement of `K`. -/
theorem IsWellContained.compl_subset_metricCompl {K S : Set X} (h : IsWellContained K S) :
    Sᶜ ⊆ metricCompl K := by
  rw [metricCompl_eq_compl_closure]
  exact compl_subset_compl.mpr (h.closure_subset_interior.trans interior_subset)

/-- Every compact subset `K` contained in an open set `S` is well contained in `S`. -/
theorem _root_.IsCompact.isWellContained_of_subset_open {K S : Set X} (hK : IsCompact K)
    (hS : IsOpen S) (hKS : K ⊆ S) : IsWellContained K S :=
  isWellContained_iff_exists_thickening_subset.mpr (hK.exists_thickening_subset_open hS hKS)

/-- For a compact subset `K`, `K` is well contained in `S` if and only if `K ⊆ interior S`. -/
theorem _root_.IsCompact.isWellContained_iff_subset_interior {K S : Set X} (hK : IsCompact K) :
    IsWellContained K S ↔ K ⊆ interior S :=
  ⟨IsWellContained.subset_interior,
    fun h ↦ (hK.isWellContained_of_subset_open isOpen_interior h).mono_right interior_subset⟩

/-- For concentric radii `r < R` in any pseudometric space, `closedBall x r` is well contained in
`ball x R` (with uniform margin `R - r > 0`). -/
theorem closedBall_isWellContained_ball {x : X} {r R : ℝ} (h : r < R) :
    IsWellContained (closedBall x r) (ball x R) := by
  refine ⟨R - r, sub_pos.mpr h, fun z ⟨y, hy, hzy⟩ ↦ mem_ball.mpr ?_⟩
  linarith [dist_triangle z y x, mem_closedBall.mp hy]

/-- For concentric radii `r < R` in any pseudometric space, `ball x r` is well contained in
`ball x R`. -/
theorem ball_isWellContained_ball {x : X} {r R : ℝ} (h : r < R) :
    IsWellContained (ball x r) (ball x R) :=
  (closedBall_isWellContained_ball h).mono_left ball_subset_closedBall

/-- Well-containedness pulls back along any `L`-Lipschitz map `f : X → Y`: if `K` is well
contained in `S` in `Y`, then `f ⁻¹' K` is well contained in `f ⁻¹' S` in `X`. -/
theorem _root_.LipschitzWith.isWellContained_preimage {Y : Type*} [PseudoMetricSpace Y] {f : X → Y}
    {L : ℝ≥0} (hf : LipschitzWith L f) {K S : Set Y} (hKS : IsWellContained K S) :
    IsWellContained (f ⁻¹' K) (f ⁻¹' S) := by
  obtain ⟨r, hr, hsub⟩ := isWellContained_iff_exists_thickening_subset.mp hKS
  rcases eq_or_ne L 0 with rfl | hL
  · refine ⟨1, one_pos, fun x ⟨y, hy, _⟩ ↦ ?_⟩
    have hdist : dist (f x) (f y) ≤ 0 := by simpa using hf.dist_le_mul x y
    exact hsub (mem_thickening_iff.mpr ⟨f y, hy, hdist.trans_lt hr⟩)
  · have hL_pos : (0 : ℝ) < L := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hL)
    refine ⟨r / L, div_pos hr hL_pos, fun x ⟨y, hy, hxy⟩ ↦ ?_⟩
    have hdist : dist (f x) (f y) < r := by
      calc dist (f x) (f y) ≤ L * dist x y := hf.dist_le_mul x y
        _ < L * (r / L) := mul_lt_mul_of_pos_left hxy hL_pos
        _ = r := mul_div_cancel₀ r hL_pos.ne'
    exact hsub (mem_thickening_iff.mpr ⟨f y, hy, hdist⟩)

end WellContained

/-! ### Infinite-Dimensional and Planar Sharpness Witnesses -/

section SharpnessWitnesses

/-- Positive non-compact witness in `ℓ²(ℕ, ℝ)`: the closed unit ball `closedBall 0 1` is well
contained in the open ball `ball 0 2`. -/
theorem closedBall_zero_one_isWellContained_ball_two_lp_two :
    IsWellContained (closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1)
      (ball (0 : lp (fun _ : ℕ ↦ ℝ) 2) 2) :=
  closedBall_isWellContained_ball (by norm_num)

/-- In the infinite-dimensional Hilbert sequence space `ℓ²(ℕ, ℝ)`, the closed unit ball
`closedBall 0 1` is not compact (despite being well contained in `ball 0 2`). -/
theorem not_isCompact_closedBall_zero_one_lp_two :
    ¬ IsCompact (closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1) := by
  intro hc
  let e : ℕ → lp (fun _ : ℕ ↦ ℝ) 2 := fun n ↦ lp.single 2 n (1 : ℝ)
  have he_mem : ∀ n : ℕ, e n ∈ closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1 := fun n ↦ by
    simp [e]
  have he_sep : ∀ {m n : ℕ}, m ≠ n → 1 ≤ dist (e m) (e n) := fun {m n} hmn ↦ by
    have hm_coord : (e m - e n) m = 1 := by
      simp [e, Pi.single_eq_same, Pi.single_eq_of_ne hmn]
    have hle : ‖(e m - e n) m‖ ≤ ‖e m - e n‖ :=
      lp.norm_apply_le_norm (by norm_num) (e m - e n) m
    simpa [hm_coord, dist_eq_norm] using hle
  obtain ⟨t, ht_fin, hcov⟩ := Metric.totallyBounded_iff.mp hc.totallyBounded (1 / 2) (by norm_num)
  have he_cov : ∀ n : ℕ, ∃ y : t, e n ∈ ball (y : lp (fun _ : ℕ ↦ ℝ) 2) (1 / 2) := fun n ↦ by
    obtain ⟨y, hyt, hy⟩ := mem_iUnion₂.mp (hcov (he_mem n))
    exact ⟨⟨y, hyt⟩, hy⟩
  choose c hc_ball using he_cov
  have : Finite t := ht_fin.to_subtype
  obtain ⟨m, n, hmn, hcmn⟩ := Finite.exists_ne_map_eq_of_infinite c
  have hlt1 : dist (e m) (c m : lp (fun _ : ℕ ↦ ℝ) 2) < 1 / 2 := mem_ball.mp (hc_ball m)
  have hlt2 : dist (c m : lp (fun _ : ℕ ↦ ℝ) 2) (e n) < 1 / 2 := by
    rw [hcmn, dist_comm]
    exact mem_ball.mp (hc_ball n)
  linarith [he_sep hmn, dist_triangle (e m) (c m : lp (fun _ : ℕ ↦ ℝ) 2) (e n)]

/-- The horizontal coordinate axis `{(x₁, x₂) ∈ ℝ² | x₂ = 0}` in the Euclidean plane
`EuclideanSpace ℝ (Fin 2)`. -/
def planarHorizontalAxis : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x : EuclideanSpace ℝ (Fin 2) | x 1 = 0}

/-- Equational unfolding of `Metric.planarHorizontalAxis`. -/
theorem planarHorizontalAxis_def :
    planarHorizontalAxis = {x : EuclideanSpace ℝ (Fin 2) | x 1 = 0} := by
  rfl

/-- Coordinate membership characterization for `Metric.planarHorizontalAxis`. -/
@[simp, grind =]
theorem mem_planarHorizontalAxis_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ planarHorizontalAxis ↔ x 1 = 0 := by
  rfl

/-- The open hyperbolic strip `{(x₁, x₂) ∈ ℝ² | |x₂| * (1 + |x₁|) < 1}` in the Euclidean plane
`EuclideanSpace ℝ (Fin 2)`, whose vertical width shrinks at rate `(1 + |x₁|)⁻¹`. -/
def planarHyperbolicStrip : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x : EuclideanSpace ℝ (Fin 2) | |x 1| * (1 + |x 0|) < 1}

/-- Equational unfolding of `Metric.planarHyperbolicStrip`. -/
theorem planarHyperbolicStrip_def :
    planarHyperbolicStrip = {x : EuclideanSpace ℝ (Fin 2) | |x 1| * (1 + |x 0|) < 1} := by
  rfl

/-- Coordinate membership characterization for `Metric.planarHyperbolicStrip`. -/
@[simp, grind =]
theorem mem_planarHyperbolicStrip_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ planarHyperbolicStrip ↔ |x 1| * (1 + |x 0|) < 1 := by
  rfl

/-- The horizontal axis `planarHorizontalAxis` is closed in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isClosed_planarHorizontalAxis : IsClosed planarHorizontalAxis :=
  isClosed_eq (PiLp.continuous_apply 2 _ 1) continuous_const

/-- The hyperbolic strip `planarHyperbolicStrip` is open in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isOpen_planarHyperbolicStrip : IsOpen planarHyperbolicStrip :=
  isOpen_lt ((PiLp.continuous_apply 2 _ 1).abs.mul
    (continuous_const.add (PiLp.continuous_apply 2 _ 0).abs)) continuous_const

/-- The horizontal axis is contained in the open hyperbolic strip in `ℝ²`. -/
theorem planarHorizontalAxis_subset_planarHyperbolicStrip :
    planarHorizontalAxis ⊆ planarHyperbolicStrip := by
  intro x hx
  rw [mem_planarHyperbolicStrip_iff, mem_planarHorizontalAxis_iff.mp hx, abs_zero, zero_mul]
  exact zero_lt_one

/-- Topological sandwiching holds for the planar horizontal axis and hyperbolic strip:
`closure planarHorizontalAxis ⊆ interior planarHyperbolicStrip`. -/
theorem closure_planarHorizontalAxis_subset_interior_planarHyperbolicStrip :
    closure planarHorizontalAxis ⊆ interior planarHyperbolicStrip := by
  rw [isClosed_planarHorizontalAxis.closure_eq, isOpen_planarHyperbolicStrip.interior_eq]
  exact planarHorizontalAxis_subset_planarHyperbolicStrip

/-- Negative non-compact witness in `ℝ²`: although `planarHorizontalAxis` is closed,
`planarHyperbolicStrip` is open, and `closure planarHorizontalAxis` lies inside
`interior planarHyperbolicStrip`, the horizontal axis is not well contained in the strip. -/
theorem not_isWellContained_planarHorizontalAxis_planarHyperbolicStrip :
    ¬ IsWellContained planarHorizontalAxis planarHyperbolicStrip := by
  rintro ⟨r, hr, hS⟩
  let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2 / r, 0]
  let z : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2 / r, r / 2]
  have hy : y ∈ planarHorizontalAxis := rfl
  have hdist : dist z y < r := by
    have hzy : dist z y = r / 2 := by
      rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
      have h0 : (z - y) 0 = 0 := by
        change 2 / r - 2 / r = 0
        ring
      have h1 : (z - y) 1 = r / 2 := by
        change r / 2 - 0 = r / 2
        ring
      rw [h0, h1, Real.norm_eq_abs, Real.norm_eq_abs, abs_zero, abs_of_pos (half_pos hr)]
      have hsq : (0 : ℝ) ^ 2 + (r / 2) ^ 2 = (r / 2) ^ 2 := by ring
      rw [hsq, Real.sqrt_sq (half_pos hr).le]
    linarith
  have hzS : z ∈ planarHyperbolicStrip := hS z ⟨y, hy, hdist⟩
  rw [mem_planarHyperbolicStrip_iff] at hzS
  have hz0 : z 0 = 2 / r := rfl
  have hz1 : z 1 = r / 2 := rfl
  rw [hz0, hz1, abs_of_pos (half_pos hr), abs_of_pos (div_pos zero_lt_two hr)] at hzS
  have hval : r / 2 * (1 + 2 / r) = r / 2 + 1 := by
    field_simp [hr.ne']
  linarith

end SharpnessWitnesses

end Metric
