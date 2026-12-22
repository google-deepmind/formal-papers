module

public import PaperLib.Analysis.Normed.GeneralizedProjection.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Analysis.InnerProductSpace.Convex

/-!
# Hyperplanes, Stripes, and Metric Projections in Hilbert Spaces

This module develops affine hyperplanes, closed stripes (two-sided linear inequality slabs), finite
stripe intersections, explicit closed-form metric projections onto hyperplanes and stripes in real
Hilbert spaces, and coordinatewise nonnegative-orthant projection on `EuclideanSpace ℝ (Fin M)`,
establishing their exact identification with `PaperLib.NormedSpace.generalizedProj`, variational /
quadratic projection inequalities, and `1`-Lipschitz nonexpansiveness.

## Main declarations

* `PaperLib.InnerProductSpace.hyperplane`, `PaperLib.InnerProductSpace.hyperplane_def`,
  `PaperLib.InnerProductSpace.mem_hyperplane_iff`, `PaperLib.InnerProductSpace.hyperplane_neg`,
  `PaperLib.InnerProductSpace.isClosed_hyperplane`,
  `PaperLib.InnerProductSpace.convex_hyperplane`,
  `PaperLib.InnerProductSpace.smul_mem_hyperplane_of_norm_ne_zero`,
  `PaperLib.InnerProductSpace.hyperplane_nonempty_of_ne_zero`: affine hyperplanes
  `{x | ⟪u, x⟫_ℝ = α}` and their symmetry, topological, and convexity properties.
* `PaperLib.InnerProductSpace.stripe`, `PaperLib.InnerProductSpace.stripe_def`,
  `PaperLib.InnerProductSpace.mem_stripe_iff`,
  `PaperLib.InnerProductSpace.mem_stripe_iff_sub_le_and_le_add`,
  `PaperLib.InnerProductSpace.stripe_neg`, `PaperLib.InnerProductSpace.stripe_subset_stripe`,
  `PaperLib.InnerProductSpace.stripe_eq_inter_halfSpaces`,
  `PaperLib.InnerProductSpace.stripe_zero_eq_hyperplane`,
  `PaperLib.InnerProductSpace.stripe_eq_empty_of_neg`,
  `PaperLib.InnerProductSpace.isClosed_stripe`, `PaperLib.InnerProductSpace.convex_stripe`,
  `PaperLib.InnerProductSpace.hyperplane_subset_stripe`,
  `PaperLib.InnerProductSpace.stripe_nonempty_of_ne_zero`,
  `PaperLib.InnerProductSpace.stripe_nonempty_iff`,
  `PaperLib.InnerProductSpace.interior_stripe`,
  `PaperLib.InnerProductSpace.interior_hyperplane_eq_empty`,
  `PaperLib.InnerProductSpace.frontier_hyperplane`,
  `PaperLib.InnerProductSpace.frontier_stripe_disjoint`,
  `PaperLib.InnerProductSpace.frontier_stripe`: closed stripes `{x | |⟪u, x⟫_ℝ - α| ≤ ξ}`,
  degeneracy cases, convexity, closedness, interior, and exact topological frontier as the
  disjoint union of the two bounding hyperplanes when `u ≠ 0` and `0 < ξ`.
* `PaperLib.InnerProductSpace.stripeInter`, `PaperLib.InnerProductSpace.stripeInter_def`,
  `PaperLib.InnerProductSpace.mem_stripeInter_iff`,
  `PaperLib.InnerProductSpace.isClosed_stripeInter`,
  `PaperLib.InnerProductSpace.convex_stripeInter`: finite intersections of stripes.
* `PaperLib.InnerProductSpace.hyperplaneProj`, `PaperLib.InnerProductSpace.hyperplaneProj_def`,
  `PaperLib.InnerProductSpace.hyperplaneProj_zero`,
  `PaperLib.InnerProductSpace.hyperplaneProj_zero_left`,
  `PaperLib.InnerProductSpace.hyperplaneProj_mem`,
  `PaperLib.InnerProductSpace.hyperplaneProj_eq_self`,
  `PaperLib.InnerProductSpace.hyperplaneProj_eq_generalizedProj`,
  `PaperLib.InnerProductSpace.inner_hyperplaneProj_sub_eq_zero`,
  `PaperLib.InnerProductSpace.norm_hyperplaneProj_sub`,
  `PaperLib.InnerProductSpace.norm_hyperplaneProj_sub_sq_add_le`,
  `PaperLib.InnerProductSpace.norm_hyperplaneProj_sub_sq_add_eq`,
  `PaperLib.InnerProductSpace.lipschitzWith_one_hyperplaneProj`: closed-form metric projection onto
  an affine hyperplane, identification with `PaperLib.NormedSpace.generalizedProj`, orthogonality,
  exact Pythagorean identity, displacement norm, and `1`-Lipschitz nonexpansiveness.
* `PaperLib.InnerProductSpace.stripeProj`, `PaperLib.InnerProductSpace.stripeProj_def`,
  `PaperLib.InnerProductSpace.stripeProj_zero`,
  `PaperLib.InnerProductSpace.stripeProj_zero_right`,
  `PaperLib.InnerProductSpace.stripeProj_zero_left`,
  `PaperLib.InnerProductSpace.stripeProj_mem`,
  `PaperLib.InnerProductSpace.stripeProj_eq_self_of_mem`,
  `PaperLib.InnerProductSpace.stripeProj_eq_generalizedProj`,
  `PaperLib.InnerProductSpace.stripeProj_eq_sub_posPart`,
  `PaperLib.InnerProductSpace.norm_stripeProj_sub`,
  `PaperLib.InnerProductSpace.stripeProj_mem_frontier`,
  `PaperLib.InnerProductSpace.norm_stripeProj_sub_sq_add_le`,
  `PaperLib.InnerProductSpace.norm_generalizedProj_sub_sq_le_inner`,
  `PaperLib.InnerProductSpace.lipschitzWith_one_stripeProj`,
  `PaperLib.InnerProductSpace.stripeInter_proj_mem`,
  `PaperLib.InnerProductSpace.norm_generalizedProj_stripeInter_sub_sq_add_le`,
  `PaperLib.InnerProductSpace.generalizedProj_stripeInter_sub_mem_span`: closed-form metric
  projection onto a stripe, firm nonexpansiveness of `PaperLib.NormedSpace.generalizedProj`, and
  generalized-projection properties of finite stripe intersections, including finite-dimensional
  subspace reduction.
* `PaperLib.InnerProductSpace.posOrthant`, `PaperLib.InnerProductSpace.posPart`,
  `PaperLib.InnerProductSpace.posOrthant_def`, `PaperLib.InnerProductSpace.mem_posOrthant_iff`,
  `PaperLib.InnerProductSpace.isClosed_posOrthant`, `PaperLib.InnerProductSpace.convex_posOrthant`,
  `PaperLib.InnerProductSpace.zero_mem_posOrthant`, `PaperLib.InnerProductSpace.posPart_def`,
  `PaperLib.InnerProductSpace.posPart_apply`, `PaperLib.InnerProductSpace.posPart_mem`,
  `PaperLib.InnerProductSpace.posPart_eq_self`,
  `PaperLib.InnerProductSpace.posPart_eq_generalizedProj`,
  `PaperLib.InnerProductSpace.norm_posPart_sub_sq`,
  `PaperLib.InnerProductSpace.norm_posPart_sub_sq_add_le`,
  `PaperLib.InnerProductSpace.lipschitzWith_one_posPart`: nonnegative orthant and coordinatewise
  positive part on `EuclideanSpace ℝ (Fin M)` as the metric projection.
* `PaperLib.InnerProductSpace.frontier_stripe_zero_normal_ne_union`,
  `PaperLib.InnerProductSpace.frontier_stripe_neg_width_ne_union`,
  `PaperLib.InnerProductSpace.not_lipschitzWith_one_stripeProj_neg_width`: sharpness
  counterexamples on `EuclideanSpace ℝ (Fin 2)` for `u ≠ 0`, `0 < ξ`, and `0 ≤ ξ` (alongside
  internal positive verification examples).

## References

* A. Cegielski, *Iterative Methods for Fixed Point Problems in Hilbert Spaces*, Lecture Notes in
  Mathematics 2057, Springer, 2012.
* H. H. Bauschke and P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*, 2nd ed., Springer, 2017.
* S. Agmon, *The relaxation method for linear inequalities*, Canad. J. Math. 6 (1954), 382–392.
* T. S. Motzkin and I. J. Schoenberg, *The relaxation method for linear inequalities*, Canad. J.
  Math. 6 (1954), 393–404.
* F. Schöpfer and T. Schuster, *Fast regularizing sequential subspace optimization in Banach
  spaces*, Inverse Problems 25 (2009), 015013.
* Marius Nitzsche, Bernadette N Hahn, *Dynamic image reconstruction in MPI with
  RESESOP-Kaczmarz*, arXiv:2401.14202 (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter Metric Set
open scoped InnerProductSpace Topology

namespace PaperLib.InnerProductSpace

/-! ### 1. Hyperplanes in real inner product spaces -/

section Hyperplane

variable {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The affine hyperplane `{x : H | ⟪u, x⟫_ℝ = α}` with normal vector `u` and level `α`. -/
@[expose] def hyperplane (u : H) (α : ℝ) : Set H :=
  {x | ⟪u, x⟫_ℝ = α}

/-- Defining formula for `PaperLib.InnerProductSpace.hyperplane`. -/
theorem hyperplane_def (u : H) (α : ℝ) :
    hyperplane u α = {x | ⟪u, x⟫_ℝ = α} :=
  rfl

/-- Membership characterization for `PaperLib.InnerProductSpace.hyperplane`. -/
@[simp, grind =]
theorem mem_hyperplane_iff {u : H} {α : ℝ} {x : H} :
    x ∈ hyperplane u α ↔ ⟪u, x⟫_ℝ = α :=
  Iff.rfl

/-- Negation symmetry `hyperplane (-u) (-α) = hyperplane u α`. -/
theorem hyperplane_neg (u : H) (α : ℝ) :
    hyperplane (-u) (-α) = hyperplane u α := by
  ext x
  simp [inner_neg_left, neg_inj]

/-- Every hyperplane `{x | ⟪u, x⟫_ℝ = α}` is closed. -/
theorem isClosed_hyperplane (u : H) (α : ℝ) : IsClosed (hyperplane u α) :=
  isClosed_eq (continuous_const.inner continuous_id) continuous_const

/-- Every hyperplane `{x | ⟪u, x⟫_ℝ = α}` is convex. -/
theorem convex_hyperplane (u : H) (α : ℝ) : Convex ℝ (hyperplane u α) := by
  intro x hx y hy a b _ _ hab
  simp only [mem_hyperplane_iff] at hx hy ⊢
  rw [inner_add_right, inner_smul_right, inner_smul_right, hx, hy]
  calc
    a * α + b * α = (a + b) * α := (add_mul a b α).symm
    _ = 1 * α := by rw [hab]
    _ = α := one_mul α

/-- When `‖u‖ ≠ 0`, the scaled normal `(α / ‖u‖ ^ 2) • u` belongs to `hyperplane u α`. -/
theorem smul_mem_hyperplane_of_norm_ne_zero {u : H} (hu : ‖u‖ ≠ 0) (α : ℝ) :
    (α / ‖u‖ ^ 2) • u ∈ hyperplane u α := by
  rw [mem_hyperplane_iff, inner_smul_right, real_inner_self_eq_norm_sq]
  exact div_mul_cancel₀ α (pow_ne_zero 2 hu)

end Hyperplane

section HyperplaneNormed

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- In a normed real inner product space, `hyperplane u α` is nonempty whenever `u ≠ 0`. -/
theorem hyperplane_nonempty_of_ne_zero {u : H} (hu : u ≠ 0) (α : ℝ) :
    (hyperplane u α).Nonempty :=
  ⟨(α / ‖u‖ ^ 2) • u, smul_mem_hyperplane_of_norm_ne_zero (norm_ne_zero_iff.mpr hu) α⟩

end HyperplaneNormed

/-! ### 2. Stripes (two-sided linear inequality slabs) -/

section Stripe

variable {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The closed stripe `{x : H | |⟪u, x⟫_ℝ - α| ≤ ξ}` centered at `hyperplane u α` with half-width
`ξ`. -/
@[expose] def stripe (u : H) (α ξ : ℝ) : Set H :=
  {x | |⟪u, x⟫_ℝ - α| ≤ ξ}

/-- Defining formula for `PaperLib.InnerProductSpace.stripe`. -/
theorem stripe_def (u : H) (α ξ : ℝ) :
    stripe u α ξ = {x | |⟪u, x⟫_ℝ - α| ≤ ξ} :=
  rfl

/-- Membership characterization for `PaperLib.InnerProductSpace.stripe`. -/
@[simp, grind =]
theorem mem_stripe_iff {u : H} {α ξ : ℝ} {x : H} :
    x ∈ stripe u α ξ ↔ |⟪u, x⟫_ℝ - α| ≤ ξ :=
  Iff.rfl

/-- Two-sided inequality characterization of membership in `stripe u α ξ`:
`x ∈ stripe u α ξ ↔ α - ξ ≤ ⟪u, x⟫_ℝ ∧ ⟪u, x⟫_ℝ ≤ α + ξ`. -/
theorem mem_stripe_iff_sub_le_and_le_add {u : H} {α ξ : ℝ} {x : H} :
    x ∈ stripe u α ξ ↔ α - ξ ≤ ⟪u, x⟫_ℝ ∧ ⟪u, x⟫_ℝ ≤ α + ξ := by
  rw [mem_stripe_iff, abs_sub_le_iff]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> exact ⟨by linarith, by linarith⟩

/-- Negation symmetry `stripe (-u) (-α) ξ = stripe u α ξ`. -/
theorem stripe_neg (u : H) (α ξ : ℝ) :
    stripe (-u) (-α) ξ = stripe u α ξ := by
  ext x
  simp only [mem_stripe_iff, inner_neg_left]
  rw [show -⟪u, x⟫_ℝ - -α = -(⟪u, x⟫_ℝ - α) by ring, abs_neg]

/-- Monotonicity of stripes with respect to half-width: if `ξ₁ ≤ ξ₂`, then
`stripe u α ξ₁ ⊆ stripe u α ξ₂`. -/
theorem stripe_subset_stripe {u : H} {α ξ₁ ξ₂ : ℝ} (hξ : ξ₁ ≤ ξ₂) :
    stripe u α ξ₁ ⊆ stripe u α ξ₂ :=
  fun _ hx ↦ hx.trans hξ

/-- Half-space intersection representation of a stripe:
`stripe u α ξ = {x | ⟪u, x⟫_ℝ ≤ α + ξ} ∩ {x | α - ξ ≤ ⟪u, x⟫_ℝ}`. -/
theorem stripe_eq_inter_halfSpaces (u : H) (α ξ : ℝ) :
    stripe u α ξ = {x | ⟪u, x⟫_ℝ ≤ α + ξ} ∩ {x | α - ξ ≤ ⟪u, x⟫_ℝ} := by
  ext x
  rw [mem_stripe_iff_sub_le_and_le_add, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_ofPred_eq]
  exact and_comm

/-- A stripe of half-width `0` collapses to the central hyperplane `hyperplane u α`. -/
@[simp]
theorem stripe_zero_eq_hyperplane (u : H) (α : ℝ) :
    stripe u α 0 = hyperplane u α := by
  ext x
  simp [sub_eq_zero]

/-- A stripe of negative half-width `ξ < 0` is empty. -/
theorem stripe_eq_empty_of_neg {u : H} {α ξ : ℝ} (hξ : ξ < 0) :
    stripe u α ξ = ∅ := by
  ext x
  simp only [mem_stripe_iff, mem_empty_iff_false, iff_false]
  intro hle
  linarith [abs_nonneg (⟪u, x⟫_ℝ - α)]

/-- Every stripe `stripe u α ξ` is closed. -/
theorem isClosed_stripe (u : H) (α ξ : ℝ) : IsClosed (stripe u α ξ) :=
  isClosed_le (((continuous_const.inner continuous_id).sub continuous_const).abs) continuous_const

/-- Every stripe `stripe u α ξ` is convex. -/
theorem convex_stripe (u : H) (α ξ : ℝ) : Convex ℝ (stripe u α ξ) := by
  intro x hx y hy a b ha hb hab
  rw [mem_stripe_iff_sub_le_and_le_add] at hx hy ⊢
  rw [inner_add_right, inner_smul_right, inner_smul_right]
  have ha1 : a * (α - ξ) ≤ a * ⟪u, x⟫_ℝ := mul_le_mul_of_nonneg_left hx.1 ha
  have hb1 : b * (α - ξ) ≤ b * ⟪u, y⟫_ℝ := mul_le_mul_of_nonneg_left hy.1 hb
  have ha2 : a * ⟪u, x⟫_ℝ ≤ a * (α + ξ) := mul_le_mul_of_nonneg_left hx.2 ha
  have hb2 : b * ⟪u, y⟫_ℝ ≤ b * (α + ξ) := mul_le_mul_of_nonneg_left hy.2 hb
  refine ⟨?_, ?_⟩
  · calc
      α - ξ = (a + b) * (α - ξ) := by rw [hab, one_mul]
      _ = a * (α - ξ) + b * (α - ξ) := add_mul a b (α - ξ)
      _ ≤ a * ⟪u, x⟫_ℝ + b * ⟪u, y⟫_ℝ := add_le_add ha1 hb1
  · calc
      a * ⟪u, x⟫_ℝ + b * ⟪u, y⟫_ℝ ≤ a * (α + ξ) + b * (α + ξ) := add_le_add ha2 hb2
      _ = (a + b) * (α + ξ) := (add_mul a b (α + ξ)).symm
      _ = α + ξ := by rw [hab, one_mul]

/-- When `0 ≤ ξ`, the central hyperplane `hyperplane u α` is contained in `stripe u α ξ`. -/
theorem hyperplane_subset_stripe {u : H} {α ξ : ℝ} (hξ : 0 ≤ ξ) :
    hyperplane u α ⊆ stripe u α ξ := by
  intro x hx
  rw [mem_hyperplane_iff] at hx
  rw [mem_stripe_iff, hx, sub_self, abs_zero]
  exact hξ

/-- Exact interior of a stripe when `‖u‖ ≠ 0`: `{x | |⟪u, x⟫_ℝ - α| < ξ}`. -/
private theorem interior_stripe_of_norm_ne_zero {u : H} (hu : ‖u‖ ≠ 0) (α ξ : ℝ) :
    interior (stripe u α ξ) = {x : H | |⟪u, x⟫_ℝ - α| < ξ} := by
  apply Subset.antisymm
  · intro x hx
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hx
    obtain ⟨ε, hε, hball⟩ := hx
    rw [Set.mem_ofPred_eq]
    have hu_pos : 0 < ‖u‖ := lt_of_le_of_ne (norm_nonneg u) (Ne.symm hu)
    let δ : ℝ := ε / (2 * ‖u‖)
    have hδ_pos : 0 < δ := div_pos hε (mul_pos zero_lt_two hu_pos)
    have hnorm_lt : ‖δ • u‖ < ε := by
      rw [norm_smul, Real.norm_of_nonneg hδ_pos.le]
      dsimp only [δ]
      calc
        ε / (2 * ‖u‖) * ‖u‖ = ε / 2 := by field_simp
        _ < ε := half_lt_self hε
    have hp_mem : x + δ • u ∈ stripe u α ξ := by
      apply hball
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
      exact hnorm_lt
    have hm_mem : x - δ • u ∈ stripe u α ξ := by
      apply hball
      rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg]
      exact hnorm_lt
    rw [mem_stripe_iff_sub_le_and_le_add] at hp_mem hm_mem
    rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq] at hp_mem
    rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq] at hm_mem
    have hstep_pos : 0 < δ * ‖u‖ ^ 2 := mul_pos hδ_pos (sq_pos_of_pos hu_pos)
    rw [abs_sub_lt_iff]
    exact ⟨by linarith [hp_mem.2], by linarith [hm_mem.1]⟩
  · have hopen : IsOpen {x : H | |⟪u, x⟫_ℝ - α| < ξ} :=
      isOpen_lt (((continuous_const.inner continuous_id).sub continuous_const).abs)
        continuous_const
    exact interior_maximal (fun x hx ↦ mem_stripe_iff.mpr (le_of_lt hx)) hopen

end Stripe

section StripeNormed

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- In a normed real inner product space, `stripe u α ξ` is nonempty whenever `u ≠ 0` and
`0 ≤ ξ`. -/
theorem stripe_nonempty_of_ne_zero {u : H} (hu : u ≠ 0) (α : ℝ) {ξ : ℝ} (hξ : 0 ≤ ξ) :
    (stripe u α ξ).Nonempty :=
  (hyperplane_nonempty_of_ne_zero hu α).mono (hyperplane_subset_stripe hξ)

/-- When `u ≠ 0`, `stripe u α ξ` is nonempty if and only if `0 ≤ ξ`. -/
theorem stripe_nonempty_iff {u : H} (hu : u ≠ 0) (α ξ : ℝ) :
    (stripe u α ξ).Nonempty ↔ 0 ≤ ξ := by
  constructor
  · intro hne
    by_contra hlt
    rw [not_le] at hlt
    rw [stripe_eq_empty_of_neg hlt] at hne
    exact Set.not_nonempty_empty hne
  · exact stripe_nonempty_of_ne_zero hu α

/-- **Exact topological interior of a stripe**: when `u ≠ 0`,
`interior (stripe u α ξ) = {x : H | |⟪u, x⟫_ℝ - α| < ξ}`. -/
theorem interior_stripe {u : H} (hu : u ≠ 0) (α ξ : ℝ) :
    interior (stripe u α ξ) = {x : H | |⟪u, x⟫_ℝ - α| < ξ} :=
  interior_stripe_of_norm_ne_zero (norm_ne_zero_iff.mpr hu) α ξ

/-- A hyperplane with nonzero normal has empty topological interior. -/
theorem interior_hyperplane_eq_empty {u : H} (hu : u ≠ 0) (α : ℝ) :
    interior (hyperplane u α) = ∅ := by
  rw [← stripe_zero_eq_hyperplane, interior_stripe hu α 0]
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
  exact abs_nonneg _

/-- A hyperplane with nonzero normal equals its own topological frontier. -/
theorem frontier_hyperplane {u : H} (hu : u ≠ 0) (α : ℝ) :
    frontier (hyperplane u α) = hyperplane u α := by
  rw [frontier, (isClosed_hyperplane u α).closure_eq, interior_hyperplane_eq_empty hu α,
    Set.sdiff_empty]

/-- For `0 < ξ`, the two bounding hyperplanes `hyperplane u (α + ξ)` and `hyperplane u (α - ξ)`
are disjoint. -/
theorem frontier_stripe_disjoint (u : H) {α ξ : ℝ} (hξ : 0 < ξ) :
    Disjoint (hyperplane u (α + ξ)) (hyperplane u (α - ξ)) := by
  rw [Set.disjoint_left]
  intro x hx1 hx2
  rw [mem_hyperplane_iff] at hx1 hx2
  linarith

/-- **Exact topological frontier of a stripe**: when `u ≠ 0` and `0 < ξ`, the frontier of
`stripe u α ξ` is the union of the two bounding hyperplanes `hyperplane u (α + ξ)` and
`hyperplane u (α - ξ)`. -/
theorem frontier_stripe {u : H} (hu : u ≠ 0) {α ξ : ℝ} (hξ : 0 < ξ) :
    frontier (stripe u α ξ) = hyperplane u (α + ξ) ∪ hyperplane u (α - ξ) := by
  rw [frontier, (isClosed_stripe u α ξ).closure_eq,
    interior_stripe_of_norm_ne_zero (norm_ne_zero_iff.mpr hu) α ξ]
  ext x
  simp only [Set.mem_sdiff, mem_stripe_iff, Set.mem_ofPred_eq, not_lt, mem_union,
    mem_hyperplane_iff]
  constructor
  · rintro ⟨hle, hge⟩
    have habs : |⟪u, x⟫_ℝ - α| = ξ := le_antisymm hle hge
    rcases abs_eq hξ.le |>.mp habs with hpos | hneg
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  · rintro (hpos | hneg)
    · have habs : |⟪u, x⟫_ℝ - α| = ξ := by
        rw [hpos, add_sub_cancel_left, abs_of_pos hξ]
      rw [habs]
      exact ⟨le_rfl, le_rfl⟩
    · have habs : |⟪u, x⟫_ℝ - α| = ξ := by
        rw [show ⟪u, x⟫_ℝ - α = -ξ by linarith, abs_neg, abs_of_pos hξ]
      rw [habs]
      exact ⟨le_rfl, le_rfl⟩

end StripeNormed

/-! ### 3. Finite intersections of stripes -/

section StripeInter

variable {H ι : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The finite intersection `⋂ j ∈ s, stripe (u j) (α j) (ξ j)` of stripes indexed by a finset
`s : Finset ι`. -/
@[expose] def stripeInter (s : Finset ι) (u : ι → H) (α ξ : ι → ℝ) : Set H :=
  ⋂ j ∈ s, stripe (u j) (α j) (ξ j)

/-- Defining formula for `PaperLib.InnerProductSpace.stripeInter`. -/
theorem stripeInter_def (s : Finset ι) (u : ι → H) (α ξ : ι → ℝ) :
    stripeInter s u α ξ = ⋂ j ∈ s, stripe (u j) (α j) (ξ j) :=
  rfl

/-- Membership characterization for `PaperLib.InnerProductSpace.stripeInter`. -/
@[grind =]
theorem mem_stripeInter_iff {s : Finset ι} {u : ι → H} {α ξ : ι → ℝ} {x : H} :
    x ∈ stripeInter s u α ξ ↔ ∀ j ∈ s, |⟪u j, x⟫_ℝ - α j| ≤ ξ j := by
  simp [stripeInter_def]

/-- Every finite intersection of stripes is closed. -/
theorem isClosed_stripeInter (s : Finset ι) (u : ι → H) (α ξ : ι → ℝ) :
    IsClosed (stripeInter s u α ξ) :=
  isClosed_biInter fun j _ ↦ isClosed_stripe (u j) (α j) (ξ j)

/-- Every finite intersection of stripes is convex. -/
theorem convex_stripeInter (s : Finset ι) (u : ι → H) (α ξ : ι → ℝ) :
    Convex ℝ (stripeInter s u α ξ) :=
  convex_iInter₂ fun j _ ↦ convex_stripe (u j) (α j) (ξ j)

end StripeInter

/-! ### 4. Closed-form metric projections onto hyperplanes and stripes in Hilbert spaces -/

section HilbertProjections

/-! #### 4.1 Hyperplane projection -/

section HyperplaneProjDefs

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Explicit closed-form metric projection of `x` onto `hyperplane u α`:
`x - ((⟪u, x⟫_ℝ - α) / ‖u‖ ^ 2) • u` (evaluating to `x` when `u = 0`). -/
@[expose] noncomputable def hyperplaneProj (u : H) (α : ℝ) (x : H) : H :=
  x - ((⟪u, x⟫_ℝ - α) / ‖u‖ ^ 2) • u

/-- Defining formula for `PaperLib.InnerProductSpace.hyperplaneProj`. -/
theorem hyperplaneProj_def (u : H) (α : ℝ) (x : H) :
    hyperplaneProj u α x = x - ((⟪u, x⟫_ℝ - α) / ‖u‖ ^ 2) • u :=
  rfl

/-- When `u = 0`, `hyperplaneProj 0 α x` returns `x`. -/
@[simp]
theorem hyperplaneProj_zero (α : ℝ) (x : H) :
    hyperplaneProj (0 : H) α x = x := by
  simp [hyperplaneProj_def]

/-- When `u = 0`, `hyperplaneProj u α x` returns `x`. -/
theorem hyperplaneProj_zero_left {u : H} (hu : u = 0) (α : ℝ) (x : H) :
    hyperplaneProj u α x = x := by
  simp [hyperplaneProj_def, hu]

/-- When `u ≠ 0`, `hyperplaneProj u α x` lies on `hyperplane u α`. -/
theorem hyperplaneProj_mem {u : H} (hu : u ≠ 0) (α : ℝ) (x : H) :
    hyperplaneProj u α x ∈ hyperplane u α := by
  have hnorm : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)
  rw [mem_hyperplane_iff, hyperplaneProj_def, inner_sub_right, inner_smul_right,
    real_inner_self_eq_norm_sq, div_mul_cancel₀ _ hnorm, sub_sub_cancel]

/-- Every point `x ∈ hyperplane u α` is fixed by `hyperplaneProj u α`. -/
@[simp]
theorem hyperplaneProj_eq_self {u : H} {α : ℝ} {x : H} (hx : x ∈ hyperplane u α) :
    hyperplaneProj u α x = x := by
  rw [mem_hyperplane_iff] at hx
  simp [hyperplaneProj_def, hx]

/-- **Orthogonality characterization for `hyperplaneProj`**: when `u ≠ 0` and
`y ∈ hyperplane u α`, `⟪x - hyperplaneProj u α x, y - hyperplaneProj u α x⟫_ℝ = 0`. -/
theorem inner_hyperplaneProj_sub_eq_zero {u : H} (hu : u ≠ 0) {α : ℝ} (x : H) {y : H}
    (hy : y ∈ hyperplane u α) :
    ⟪x - hyperplaneProj u α x, y - hyperplaneProj u α x⟫_ℝ = 0 := by
  have hp : ⟪u, hyperplaneProj u α x⟫_ℝ = α := hyperplaneProj_mem hu α x
  rw [mem_hyperplane_iff] at hy
  have hdiff : x - hyperplaneProj u α x = ((⟪u, x⟫_ℝ - α) / ‖u‖ ^ 2) • u := by
    rw [hyperplaneProj_def, sub_sub_cancel]
  rw [hdiff, inner_smul_left, RCLike.conj_to_real, inner_sub_right, hy, hp, sub_self, mul_zero]

/-- **Pythagorean projection identity for `hyperplaneProj`**: when `u ≠ 0` and
`y ∈ hyperplane u α`,
`‖hyperplaneProj u α x - y‖ ^ 2 + ‖hyperplaneProj u α x - x‖ ^ 2 = ‖x - y‖ ^ 2`. -/
theorem norm_hyperplaneProj_sub_sq_add_eq {u : H} (hu : u ≠ 0) {α : ℝ} (x : H) {y : H}
    (hy : y ∈ hyperplane u α) :
    ‖hyperplaneProj u α x - y‖ ^ 2 + ‖hyperplaneProj u α x - x‖ ^ 2 = ‖x - y‖ ^ 2 := by
  have hperp : ⟪hyperplaneProj u α x - y, x - hyperplaneProj u α x⟫_ℝ = 0 := by
    rw [real_inner_comm, ← neg_sub y (hyperplaneProj u α x), inner_neg_right,
      inner_hyperplaneProj_sub_eq_zero hu x hy, neg_zero]
  have hdecomp : (hyperplaneProj u α x - y) + (x - hyperplaneProj u α x) = x - y := by abel
  have hsq := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
    (hyperplaneProj u α x - y) (x - hyperplaneProj u α x) hperp
  rw [hdecomp, norm_sub_rev x (hyperplaneProj u α x)] at hsq
  simpa only [sq] using hsq.symm

/-- **Closed-form distance to a hyperplane**: when `u ≠ 0`,
`‖hyperplaneProj u α x - x‖ = |⟪u, x⟫_ℝ - α| / ‖u‖`. -/
theorem norm_hyperplaneProj_sub {u : H} (hu : u ≠ 0) (α : ℝ) (x : H) :
    ‖hyperplaneProj u α x - x‖ = |⟪u, x⟫_ℝ - α| / ‖u‖ := by
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  rw [hyperplaneProj_def, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
    abs_div, abs_sq, sq]
  field_simp [hu_pos.ne']

/-- **Pythagorean projection inequality for `hyperplaneProj`**: when `u ≠ 0` and
`y ∈ hyperplane u α`,
`‖hyperplaneProj u α x - y‖ ^ 2 + ‖hyperplaneProj u α x - x‖ ^ 2 ≤ ‖x - y‖ ^ 2`. -/
theorem norm_hyperplaneProj_sub_sq_add_le {u : H} (hu : u ≠ 0) {α : ℝ} (x : H) {y : H}
    (hy : y ∈ hyperplane u α) :
    ‖hyperplaneProj u α x - y‖ ^ 2 + ‖hyperplaneProj u α x - x‖ ^ 2 ≤ ‖x - y‖ ^ 2 :=
  (norm_hyperplaneProj_sub_sq_add_eq hu x hy).le

end HyperplaneProjDefs

section HyperplaneProjHilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Identification of `hyperplaneProj` with `PaperLib.NormedSpace.generalizedProj`**: for
`u ≠ 0` in a real Hilbert space,
`hyperplaneProj u α x = PaperLib.NormedSpace.generalizedProj (hyperplane u α) x`. -/
theorem hyperplaneProj_eq_generalizedProj {u : H} (hu : u ≠ 0) (α : ℝ) (x : H) :
    hyperplaneProj u α x = PaperLib.NormedSpace.generalizedProj (hyperplane u α) x := by
  refine (PaperLib.InnerProductSpace.eq_generalizedProj_iff_inner
    (hyperplane_nonempty_of_ne_zero hu α) (isClosed_hyperplane u α)
    (convex_hyperplane u α)).mpr ⟨hyperplaneProj_mem hu α x, fun y hy ↦ ?_⟩
  exact (inner_hyperplaneProj_sub_eq_zero hu x hy).le

/-- `hyperplaneProj u α` is globally `1`-Lipschitz (nonexpansive) for every `u : H` and `α : ℝ`. -/
theorem lipschitzWith_one_hyperplaneProj (u : H) (α : ℝ) :
    LipschitzWith 1 (hyperplaneProj u α) := by
  refine LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  by_cases hu : u = 0
  · simp [hu]
  · rw [hyperplaneProj_eq_generalizedProj hu α x₁, hyperplaneProj_eq_generalizedProj hu α x₂]
    exact PaperLib.InnerProductSpace.norm_generalizedProj_sub_le
      (hyperplane_nonempty_of_ne_zero hu α) (isClosed_hyperplane u α)
      (convex_hyperplane u α) x₁ x₂

end HyperplaneProjHilbert

/-! #### 4.2 Stripe projection -/

section StripeProjDefs

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Explicit closed-form metric projection of `x` onto `stripe u α ξ`: leaves `x` unchanged when
`|⟪u, x⟫_ℝ - α| ≤ ξ`, and projects onto the nearer bounding hyperplane otherwise. -/
@[expose] noncomputable def stripeProj (u : H) (α ξ : ℝ) (x : H) : H :=
  if |⟪u, x⟫_ℝ - α| ≤ ξ then x
  else if ξ < ⟪u, x⟫_ℝ - α then x - ((⟪u, x⟫_ℝ - α - ξ) / ‖u‖ ^ 2) • u
  else x - ((⟪u, x⟫_ℝ - α + ξ) / ‖u‖ ^ 2) • u

/-- Defining formula for `PaperLib.InnerProductSpace.stripeProj`. -/
theorem stripeProj_def (u : H) (α ξ : ℝ) (x : H) :
    stripeProj u α ξ x =
      if |⟪u, x⟫_ℝ - α| ≤ ξ then x
      else if ξ < ⟪u, x⟫_ℝ - α then x - ((⟪u, x⟫_ℝ - α - ξ) / ‖u‖ ^ 2) • u
      else x - ((⟪u, x⟫_ℝ - α + ξ) / ‖u‖ ^ 2) • u :=
  rfl

/-- At zero half-width `ξ = 0`, `stripeProj u α 0 x` coincides with `hyperplaneProj u α x`. -/
@[simp]
theorem stripeProj_zero_right (u : H) (α : ℝ) (x : H) :
    stripeProj u α 0 x = hyperplaneProj u α x := by
  rw [stripeProj_def, hyperplaneProj_def]
  split_ifs with h₁ h₂
  · have hzero : ⟪u, x⟫_ℝ - α = 0 := abs_nonpos_iff.mp h₁
    simp [hzero]
  · simp
  · simp

/-- When `u = 0`, `stripeProj 0 α ξ x` returns `x`. -/
@[simp]
theorem stripeProj_zero (α ξ : ℝ) (x : H) :
    stripeProj (0 : H) α ξ x = x := by
  rw [stripeProj_def]
  split_ifs <;> simp

/-- When `u = 0`, `stripeProj u α ξ x` returns `x`. -/
theorem stripeProj_zero_left {u : H} (hu : u = 0) (α ξ : ℝ) (x : H) :
    stripeProj u α ξ x = x := by
  subst hu
  exact stripeProj_zero α ξ x

/-- Every point `x ∈ stripe u α ξ` is fixed by `stripeProj u α ξ`. -/
@[simp]
theorem stripeProj_eq_self_of_mem {u : H} {α ξ : ℝ} {x : H} (hx : x ∈ stripe u α ξ) :
    stripeProj u α ξ x = x := by
  rw [mem_stripe_iff] at hx
  rw [stripeProj_def, ite_eq_left hx]

/-- When `u ≠ 0` and `0 ≤ ξ`, `stripeProj u α ξ x` belongs to `stripe u α ξ`. -/
theorem stripeProj_mem {u : H} (hu : u ≠ 0) (α : ℝ) {ξ : ℝ} (hξ : 0 ≤ ξ) (x : H) :
    stripeProj u α ξ x ∈ stripe u α ξ := by
  have hnorm : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)
  rw [stripeProj_def]
  split_ifs with h₁ h₂
  · exact h₁
  · rw [mem_stripe_iff, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq,
      div_mul_cancel₀ _ hnorm]
    have hval : ⟪u, x⟫_ℝ - (⟪u, x⟫_ℝ - α - ξ) - α = ξ := by ring
    rw [hval, abs_of_nonneg hξ]
  · rw [mem_stripe_iff, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq,
      div_mul_cancel₀ _ hnorm]
    have hval : ⟪u, x⟫_ℝ - (⟪u, x⟫_ℝ - α + ξ) - α = -ξ := by ring
    rw [hval, abs_neg, abs_of_nonneg hξ]

end StripeProjDefs

section StripeProjHilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Identification of `stripeProj` with `PaperLib.NormedSpace.generalizedProj`**: for `u ≠ 0`
and `0 ≤ ξ` in a real Hilbert space,
`stripeProj u α ξ x = PaperLib.NormedSpace.generalizedProj (stripe u α ξ) x`. -/
theorem stripeProj_eq_generalizedProj {u : H} (hu : u ≠ 0) (α : ℝ) {ξ : ℝ} (hξ : 0 ≤ ξ) (x : H) :
    stripeProj u α ξ x = PaperLib.NormedSpace.generalizedProj (stripe u α ξ) x := by
  have hnorm_pos : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu)
  have hnorm_ne : ‖u‖ ^ 2 ≠ 0 := hnorm_pos.ne'
  refine (PaperLib.InnerProductSpace.eq_generalizedProj_iff_inner
    (stripe_nonempty_of_ne_zero hu α hξ) (isClosed_stripe u α ξ) (convex_stripe u α ξ)).mpr
      ⟨stripeProj_mem hu α hξ x, fun y hy ↦ ?_⟩
  rw [mem_stripe_iff_sub_le_and_le_add] at hy
  rw [stripeProj_def]
  split_ifs with h₁ h₂
  · simp
  · let c : ℝ := (⟪u, x⟫_ℝ - α - ξ) / ‖u‖ ^ 2
    have hc_pos : 0 ≤ c := div_nonneg (by linarith) hnorm_pos.le
    have hsub : x - (x - c • u) = c • u := sub_sub_cancel x (c • u)
    have hinner_p : ⟪u, x - c • u⟫_ℝ = α + ξ := by
      rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
      dsimp only [c]
      rw [div_mul_cancel₀ _ hnorm_ne]
      ring
    rw [hsub, inner_smul_left, RCLike.conj_to_real, inner_sub_right, hinner_p]
    exact mul_nonpos_of_nonneg_of_nonpos hc_pos (by linarith [hy.2])
  · have hlt : ⟪u, x⟫_ℝ - α < -ξ := by
      have hgt : ξ < |⟪u, x⟫_ℝ - α| := not_le.mp h₁
      have hle : ⟪u, x⟫_ℝ - α ≤ ξ := not_lt.mp h₂
      rcases lt_or_ge (⟪u, x⟫_ℝ - α) 0 with hneg | hpos
      · rw [abs_of_neg hneg] at hgt
        linarith
      · rw [abs_of_nonneg hpos] at hgt
        linarith
    let c : ℝ := (⟪u, x⟫_ℝ - α + ξ) / ‖u‖ ^ 2
    have hc_neg : c ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hnorm_pos.le
    have hsub : x - (x - c • u) = c • u := sub_sub_cancel x (c • u)
    have hinner_p : ⟪u, x - c • u⟫_ℝ = α - ξ := by
      rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
      dsimp only [c]
      rw [div_mul_cancel₀ _ hnorm_ne]
      ring
    rw [hsub, inner_smul_left, RCLike.conj_to_real, inner_sub_right, hinner_p]
    exact mul_nonpos_of_nonpos_of_nonneg hc_neg (by linarith [hy.1])

/-- **Pythagorean projection inequality for `stripeProj`**: when `u ≠ 0`, `0 ≤ ξ`, and
`y ∈ stripe u α ξ`,
`‖stripeProj u α ξ x - y‖ ^ 2 + ‖stripeProj u α ξ x - x‖ ^ 2 ≤ ‖x - y‖ ^ 2`. -/
theorem norm_stripeProj_sub_sq_add_le {u : H} (hu : u ≠ 0) {α ξ : ℝ} (hξ : 0 ≤ ξ) (x : H)
    {y : H} (hy : y ∈ stripe u α ξ) :
    ‖stripeProj u α ξ x - y‖ ^ 2 + ‖stripeProj u α ξ x - x‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
  rw [stripeProj_eq_generalizedProj hu α hξ x]
  have halber := PaperLib.NormedSpace.lyapunovFunctional_add_generalizedProj_le_of_uniformConvex
    (stripe_nonempty_of_ne_zero hu α hξ) (isClosed_stripe u α ξ) (convex_stripe u α ξ) x hy
  simpa only [PaperLib.InnerProductSpace.lyapunovFunctional_eq, norm_sub_rev y _, norm_sub_rev y x]
    using halber

/-- **Firm nonexpansiveness of metric projection onto closed convex sets**: for any nonempty
closed convex `C : Set H`,
`‖PaperLib.NormedSpace.generalizedProj C x₁ - PaperLib.NormedSpace.generalizedProj C x₂‖ ^ 2 ≤
  ⟪x₁ - x₂, PaperLib.NormedSpace.generalizedProj C x₁ -
    PaperLib.NormedSpace.generalizedProj C x₂⟫_ℝ`. -/
theorem norm_generalizedProj_sub_sq_le_inner {C : Set H} (hne : C.Nonempty) (hclosed : IsClosed C)
    (hconv : Convex ℝ C) (x₁ x₂ : H) :
    ‖PaperLib.NormedSpace.generalizedProj C x₁ - PaperLib.NormedSpace.generalizedProj C x₂‖ ^ 2 ≤
      ⟪x₁ - x₂, PaperLib.NormedSpace.generalizedProj C x₁ -
        PaperLib.NormedSpace.generalizedProj C x₂⟫_ℝ := by
  set p₁ := PaperLib.NormedSpace.generalizedProj C x₁
  set p₂ := PaperLib.NormedSpace.generalizedProj C x₂
  have hp₁ := (PaperLib.InnerProductSpace.eq_generalizedProj_iff_inner hne hclosed hconv
    (x := x₁) (z := p₁)).mp rfl
  have hp₂ := (PaperLib.InnerProductSpace.eq_generalizedProj_iff_inner hne hclosed hconv
    (x := x₂) (z := p₂)).mp rfl
  have h1 : ⟪x₁ - p₁, p₂ - p₁⟫_ℝ ≤ 0 := hp₁.2 p₂ hp₂.1
  have h2 : ⟪x₂ - p₂, p₁ - p₂⟫_ℝ ≤ 0 := hp₂.2 p₁ hp₁.1
  have hsum : ⟪p₁ - p₂, p₁ - p₂⟫_ℝ ≤ ⟪x₁ - x₂, p₁ - p₂⟫_ℝ := by
    have hrewrite : ⟪x₁ - x₂, p₁ - p₂⟫_ℝ - ⟪p₁ - p₂, p₁ - p₂⟫_ℝ =
        -(⟪x₁ - p₁, p₂ - p₁⟫_ℝ + ⟪x₂ - p₂, p₁ - p₂⟫_ℝ) := by
      have hvec : (x₁ - x₂) - (p₁ - p₂) = (x₁ - p₁) - (x₂ - p₂) := by abel
      rw [← inner_sub_left, hvec, inner_sub_left, ← neg_sub p₁ p₂, inner_neg_right,
        neg_add, neg_neg, sub_eq_add_neg]
    linarith
  simpa only [real_inner_self_eq_norm_sq] using hsum

omit [CompleteSpace H] in
/-- **Positive-part closed form for `stripeProj`**: when `0 ≤ ξ`,
`stripeProj u α ξ x = x - ((max (⟪u, x⟫_ℝ - α - ξ) 0 - max (α - ξ - ⟪u, x⟫_ℝ) 0) / ‖u‖ ^ 2) • u`. -/
theorem stripeProj_eq_sub_posPart (u : H) (α : ℝ) {ξ : ℝ} (hξ : 0 ≤ ξ) (x : H) :
    stripeProj u α ξ x =
      x - ((max (⟪u, x⟫_ℝ - α - ξ) 0 - max (α - ξ - ⟪u, x⟫_ℝ) 0) / ‖u‖ ^ 2) • u := by
  rw [stripeProj_def]
  set d : ℝ := ⟪u, x⟫_ℝ - α
  have hα : α - ξ - ⟪u, x⟫_ℝ = -d - ξ := by dsimp only [d]; ring
  have hadd : ⟪u, x⟫_ℝ - α + ξ = d + ξ := rfl
  have hsub : ⟪u, x⟫_ℝ - α - ξ = d - ξ := rfl
  rw [hα, hadd, hsub]
  split_ifs with h₁ h₂
  · rw [abs_le] at h₁
    rw [max_eq_right (by linarith : d - ξ ≤ 0), max_eq_right (by linarith : -d - ξ ≤ 0),
      sub_self, zero_div, zero_smul, sub_zero]
  · rw [max_eq_left (by linarith : 0 ≤ d - ξ), max_eq_right (by linarith : -d - ξ ≤ 0), sub_zero]
  · have hlt : d < -ξ := by
      rw [not_le] at h₁
      rw [not_lt] at h₂
      rcases lt_or_ge d 0 with hd | hd <;>
        [rw [abs_of_neg hd] at h₁; rw [abs_of_nonneg hd] at h₁] <;> linarith
    rw [max_eq_right (by linarith : d - ξ ≤ 0), max_eq_left (by linarith : 0 ≤ -d - ξ), zero_sub,
      neg_div, neg_smul, sub_neg_eq_add, sub_eq_add_neg, ← neg_smul, ← neg_div]
    congr 3
    ring

omit [CompleteSpace H] in
/-- **Closed-form distance to a stripe**: when `u ≠ 0` and `0 ≤ ξ`,
`‖stripeProj u α ξ x - x‖ = max (|⟪u, x⟫_ℝ - α| - ξ) 0 / ‖u‖`. -/
theorem norm_stripeProj_sub {u : H} (hu : u ≠ 0) (α : ℝ) {ξ : ℝ} (hξ : 0 ≤ ξ) (x : H) :
    ‖stripeProj u α ξ x - x‖ = max (|⟪u, x⟫_ℝ - α| - ξ) 0 / ‖u‖ := by
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  rw [stripeProj_def]
  split_ifs with h₁ h₂
  · rw [sub_self, norm_zero, max_eq_right (sub_nonpos.mpr h₁), zero_div]
  · have hpos : 0 < ⟪u, x⟫_ℝ - α - ξ := sub_pos.mpr h₂
    have habs : |⟪u, x⟫_ℝ - α| = ⟪u, x⟫_ℝ - α := abs_of_nonneg (by linarith)
    rw [habs, max_eq_left hpos.le, sub_sub_cancel_left, norm_neg, norm_smul,
      Real.norm_of_nonneg (div_nonneg hpos.le (sq_nonneg _)), sq]
    field_simp [hu_pos.ne']
  · have hlt : ⟪u, x⟫_ℝ - α < -ξ := by
      rw [not_le] at h₁
      rw [not_lt] at h₂
      rcases lt_or_ge (⟪u, x⟫_ℝ - α) 0 with hd | hd <;>
        [rw [abs_of_neg hd] at h₁; rw [abs_of_nonneg hd] at h₁] <;> linarith
    have habs : |⟪u, x⟫_ℝ - α| = -(⟪u, x⟫_ℝ - α) := abs_of_neg (by linarith)
    have hpos : 0 < -(⟪u, x⟫_ℝ - α) - ξ := by linarith
    rw [habs, max_eq_left hpos.le, sub_sub_cancel_left, norm_neg, norm_smul,
      Real.norm_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)), sq]
    field_simp [hu_pos.ne']
    ring

omit [CompleteSpace H] in
/-- When `u ≠ 0`, `0 < ξ`, and `x ∉ stripe u α ξ`, `stripeProj u α ξ x` lies on
`frontier (stripe u α ξ)`. -/
theorem stripeProj_mem_frontier {u : H} (hu : u ≠ 0) {α ξ : ℝ} (hξ : 0 < ξ) {x : H}
    (hx : x ∉ stripe u α ξ) :
    stripeProj u α ξ x ∈ frontier (stripe u α ξ) := by
  have hnorm : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)
  rw [frontier_stripe hu hξ, stripeProj_def]
  rw [mem_stripe_iff] at hx
  rw [ite_eq_right hx]
  split_ifs with h₂
  · refine Or.inl ?_
    rw [mem_hyperplane_iff, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq,
      div_mul_cancel₀ _ hnorm]
    ring
  · refine Or.inr ?_
    rw [mem_hyperplane_iff, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq,
      div_mul_cancel₀ _ hnorm]
    ring

/-- When `0 ≤ ξ`, `stripeProj u α ξ` is globally `1`-Lipschitz (nonexpansive) for every `u : H`
and `α : ℝ`. -/
theorem lipschitzWith_one_stripeProj (u : H) (α : ℝ) {ξ : ℝ} (hξ : 0 ≤ ξ) :
    LipschitzWith 1 (stripeProj u α ξ) := by
  refine LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  by_cases hu : u = 0
  · simp [hu]
  · rw [stripeProj_eq_generalizedProj hu α hξ x₁, stripeProj_eq_generalizedProj hu α hξ x₂]
    exact PaperLib.InnerProductSpace.norm_generalizedProj_sub_le
      (stripe_nonempty_of_ne_zero hu α hξ) (isClosed_stripe u α ξ) (convex_stripe u α ξ) x₁ x₂

end StripeProjHilbert

/-! #### 4.3 Generalized projection onto finite intersections of stripes -/

section StripeInterHilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Whenever a finite stripe intersection `stripeInter s u α ξ` is nonempty, its generalized
projection `PaperLib.NormedSpace.generalizedProj (stripeInter s u α ξ) x` belongs to
`stripeInter s u α ξ`. -/
theorem stripeInter_proj_mem {ι : Type*} {s : Finset ι} {u : ι → H} {α ξ : ι → ℝ}
    (hne : (stripeInter s u α ξ).Nonempty) (x : H) :
    PaperLib.NormedSpace.generalizedProj (stripeInter s u α ξ) x ∈ stripeInter s u α ξ :=
  PaperLib.NormedSpace.generalizedProj_mem_of_uniformConvex hne (isClosed_stripeInter s u α ξ)
    (convex_stripeInter s u α ξ) x

/-- **Pythagorean projection inequality for finite stripe intersections**: for every
`y ∈ stripeInter s u α ξ`,
`‖PaperLib.NormedSpace.generalizedProj (stripeInter s u α ξ) x - y‖ ^ 2 +
  ‖PaperLib.NormedSpace.generalizedProj (stripeInter s u α ξ) x - x‖ ^ 2 ≤ ‖x - y‖ ^ 2`. -/
theorem norm_generalizedProj_stripeInter_sub_sq_add_le {ι : Type*} {s : Finset ι} {u : ι → H}
    {α ξ : ι → ℝ} (x : H) {y : H} (hy : y ∈ stripeInter s u α ξ) :
    ‖PaperLib.NormedSpace.generalizedProj (stripeInter s u α ξ) x - y‖ ^ 2 +
      ‖PaperLib.NormedSpace.generalizedProj (stripeInter s u α ξ) x - x‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
  have halber := PaperLib.NormedSpace.lyapunovFunctional_add_generalizedProj_le_of_uniformConvex
    ⟨y, hy⟩ (isClosed_stripeInter s u α ξ) (convex_stripeInter s u α ξ) x hy
  simpa only [PaperLib.InnerProductSpace.lyapunovFunctional_eq, norm_sub_rev y _, norm_sub_rev y x]
    using halber

/-- **Finite-dimensional subspace reduction for multi-stripe projections**: whenever
`stripeInter s u α ξ` is nonempty,
`PaperLib.NormedSpace.generalizedProj (stripeInter s u α ξ) x - x` belongs to
`Submodule.span ℝ (u '' (s : Set ι))`. -/
theorem generalizedProj_stripeInter_sub_mem_span {ι : Type*} {s : Finset ι} {u : ι → H}
    {α ξ : ι → ℝ} (hne : (stripeInter s u α ξ).Nonempty) (x : H) :
    PaperLib.NormedSpace.generalizedProj (stripeInter s u α ξ) x - x ∈
      Submodule.span ℝ (u '' (s : Set ι)) := by
  let W : Submodule ℝ H := Submodule.span ℝ (u '' (s : Set ι))
  have hW_ne : (W : Set H).Nonempty := ⟨0, W.zero_mem⟩
  have hW_closed : IsClosed (W : Set H) := by
    have : FiniteDimensional ℝ W := FiniteDimensional.span_of_finite ℝ (s.finite_toSet.image u)
    exact W.isClosed_of_finiteDimensional
  have hW_conv : Convex ℝ (W : Set H) := W.convex
  set p : H := PaperLib.NormedSpace.generalizedProj (stripeInter s u α ξ) x
  set w : H := PaperLib.NormedSpace.generalizedProj (W : Set H) (p - x)
  have hw_mem : w ∈ W :=
    PaperLib.NormedSpace.generalizedProj_mem_of_uniformConvex hW_ne hW_closed hW_conv (p - x)
  have hperp : ∀ v ∈ W, ⟪(p - x) - w, v⟫_ℝ = 0 := by
    intro v hv
    have hinner := (PaperLib.InnerProductSpace.eq_generalizedProj_iff_inner
      hW_ne hW_closed hW_conv (x := p - x) (z := w)).mp rfl
    have h1 : ⟪(p - x) - w, (w + v) - w⟫_ℝ ≤ 0 := hinner.2 (w + v) (W.add_mem hw_mem hv)
    have h2 : ⟪(p - x) - w, (w - v) - w⟫_ℝ ≤ 0 := hinner.2 (w - v) (W.sub_mem hw_mem hv)
    rw [add_sub_cancel_left] at h1
    rw [sub_sub_cancel_left, inner_neg_right] at h2
    linarith
  have hxw_mem : x + w ∈ stripeInter s u α ξ := by
    rw [mem_stripeInter_iff]
    intro j hj
    have hp_mem : p ∈ stripeInter s u α ξ := stripeInter_proj_mem hne x
    have hpj : |⟪u j, p⟫_ℝ - α j| ≤ ξ j := mem_stripeInter_iff.mp hp_mem j hj
    have huj_mem : u j ∈ W := Submodule.subset_span ⟨j, Finset.mem_coe.mpr hj, rfl⟩
    have huj_perp : ⟪u j, (p - x) - w⟫_ℝ = 0 := by
      rw [real_inner_comm]
      exact hperp (u j) huj_mem
    have hinner_eq : ⟪u j, x + w⟫_ℝ = ⟪u j, p⟫_ℝ := by
      have hdecomp : p = (x + w) + ((p - x) - w) := by abel
      calc
        ⟪u j, x + w⟫_ℝ = ⟪u j, x + w⟫_ℝ + ⟪u j, (p - x) - w⟫_ℝ := by rw [huj_perp, add_zero]
        _ = ⟪u j, (x + w) + ((p - x) - w)⟫_ℝ := (inner_add_right _ _ _).symm
        _ = ⟪u j, p⟫_ℝ := by rw [← hdecomp]
    simpa [hinner_eq] using hpj
  have hpyth_W : ‖p - x‖ ^ 2 = ‖w‖ ^ 2 + ‖(p - x) - w‖ ^ 2 := by
    have hw_perp : ⟪w, (p - x) - w⟫_ℝ = 0 := by
      rw [real_inner_comm]
      exact hperp w hw_mem
    have hdecomp : p - x = w + ((p - x) - w) := by abel
    have hsq := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero w ((p - x) - w) hw_perp
    rw [← hdecomp] at hsq
    simpa only [sq] using hsq
  have hmin_p : ‖p - x‖ ^ 2 ≤ ‖w‖ ^ 2 := by
    have hlyap := PaperLib.NormedSpace.lyapunovFunctional_generalizedProj_le_of_uniformConvex
      hne (isClosed_stripeInter s u α ξ) (convex_stripeInter s u α ξ) x hxw_mem
    rw [PaperLib.InnerProductSpace.lyapunovFunctional_eq,
      PaperLib.InnerProductSpace.lyapunovFunctional_eq] at hlyap
    simpa only [add_sub_cancel_left] using hlyap
  have hdiff0 : (p - x) - w = 0 := by
    have hsq0 : ‖(p - x) - w‖ ^ 2 ≤ 0 := by linarith
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq0 (sq_nonneg _)))
  have hpeq : p - x = w := sub_eq_zero.mp hdiff0
  simpa only [hpeq] using hw_mem

end StripeInterHilbert

end HilbertProjections

/-! ### 5. Nonnegative orthant projection on `EuclideanSpace ℝ (Fin M)` -/

section PosOrthant

/-- The nonnegative orthant `{x : EuclideanSpace ℝ (Fin M) | ∀ k, 0 ≤ x k}`. -/
@[expose] def posOrthant (M : ℕ) : Set (EuclideanSpace ℝ (Fin M)) :=
  {x | ∀ k, 0 ≤ x k}

/-- Coordinatewise positive-part projection `k ↦ max (x k) 0` on `EuclideanSpace ℝ (Fin M)`. -/
@[expose] def posPart {M : ℕ} (x : EuclideanSpace ℝ (Fin M)) : EuclideanSpace ℝ (Fin M) :=
  (WithLp.equiv 2 (Fin M → ℝ)).symm (fun k ↦ max (x k) 0)

/-- Defining formula for `PaperLib.InnerProductSpace.posOrthant`. -/
theorem posOrthant_def (M : ℕ) :
    posOrthant M = {x : EuclideanSpace ℝ (Fin M) | ∀ k, 0 ≤ x k} :=
  rfl

/-- Membership characterization for `PaperLib.InnerProductSpace.posOrthant`. -/
@[grind =]
theorem mem_posOrthant_iff {M : ℕ} {x : EuclideanSpace ℝ (Fin M)} :
    x ∈ posOrthant M ↔ ∀ k, 0 ≤ x k :=
  Iff.rfl

/-- The nonnegative orthant `posOrthant M` is closed. -/
theorem isClosed_posOrthant (M : ℕ) : IsClosed (posOrthant M) := by
  have heq : posOrthant M = ⋂ k : Fin M, {x : EuclideanSpace ℝ (Fin M) | 0 ≤ x k} := by
    ext x
    simp [mem_posOrthant_iff]
  rw [heq]
  exact isClosed_iInter fun k ↦ isClosed_le continuous_const (PiLp.continuous_apply 2 _ k)

/-- The nonnegative orthant `posOrthant M` is convex. -/
theorem convex_posOrthant (M : ℕ) : Convex ℝ (posOrthant M) := by
  intro x hx y hy a b ha hb _ k
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  exact add_nonneg (mul_nonneg ha (hx k)) (mul_nonneg hb (hy k))

/-- The origin belongs to `posOrthant M`. -/
theorem zero_mem_posOrthant (M : ℕ) : (0 : EuclideanSpace ℝ (Fin M)) ∈ posOrthant M :=
  fun _ ↦ le_rfl

/-- Defining formula for `PaperLib.InnerProductSpace.posPart`. -/
theorem posPart_def {M : ℕ} (x : EuclideanSpace ℝ (Fin M)) :
    posPart x = (WithLp.equiv 2 (Fin M → ℝ)).symm (fun k ↦ max (x k) 0) :=
  rfl

/-- Coordinate evaluation of `PaperLib.InnerProductSpace.posPart`. -/
@[simp, grind =]
theorem posPart_apply {M : ℕ} (x : EuclideanSpace ℝ (Fin M)) (k : Fin M) :
    posPart x k = max (x k) 0 :=
  rfl

/-- `posPart x` always lies in `posOrthant M`. -/
theorem posPart_mem {M : ℕ} (x : EuclideanSpace ℝ (Fin M)) :
    posPart x ∈ posOrthant M :=
  fun k ↦ le_max_right (x k) 0

/-- Every vector `x ∈ posOrthant M` is fixed by `posPart`. -/
@[simp]
theorem posPart_eq_self {M : ℕ} {x : EuclideanSpace ℝ (Fin M)} (hx : x ∈ posOrthant M) :
    posPart x = x := by
  ext k
  exact max_eq_left (hx k)

/-- **Identification of `posPart` with `PaperLib.NormedSpace.generalizedProj` onto
`posOrthant M`**. -/
theorem posPart_eq_generalizedProj {M : ℕ} (x : EuclideanSpace ℝ (Fin M)) :
    posPart x = PaperLib.NormedSpace.generalizedProj (posOrthant M) x := by
  refine (PaperLib.InnerProductSpace.eq_generalizedProj_iff_inner ⟨0, zero_mem_posOrthant M⟩
    (isClosed_posOrthant M) (convex_posOrthant M)).mpr ⟨posPart_mem x, fun y hy ↦ ?_⟩
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  refine Finset.sum_nonpos fun k _ ↦ ?_
  change (y k - max (x k) 0) * (x k - max (x k) 0) ≤ 0
  rcases le_or_gt 0 (x k) with hxk | hxk
  · rw [max_eq_left hxk, sub_self, mul_zero]
  · rw [max_eq_right hxk.le, sub_zero, sub_zero]
    exact mul_nonpos_of_nonneg_of_nonpos (hy k) hxk.le

/-- **Squared displacement formula for `posPart`**:
`‖posPart x - x‖ ^ 2 = ∑ k : Fin M, (min (x k) 0) ^ 2`. -/
theorem norm_posPart_sub_sq {M : ℕ} (x : EuclideanSpace ℝ (Fin M)) :
    ‖posPart x - x‖ ^ 2 = ∑ k : Fin M, (min (x k) 0) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  change (max (x k) 0 - x k) * (max (x k) 0 - x k) = (min (x k) 0) ^ 2
  rcases le_or_gt 0 (x k) with hxk | hxk
  · rw [max_eq_left hxk, min_eq_right hxk, sub_self, mul_zero, sq, mul_zero]
  · rw [max_eq_right hxk.le, min_eq_left hxk.le, zero_sub, neg_mul_neg, sq]

/-- **Pythagorean projection inequality for `posPart`**: for every `y ∈ posOrthant M`,
`‖posPart x - y‖ ^ 2 + ‖posPart x - x‖ ^ 2 ≤ ‖x - y‖ ^ 2`. -/
theorem norm_posPart_sub_sq_add_le {M : ℕ} (x : EuclideanSpace ℝ (Fin M))
    {y : EuclideanSpace ℝ (Fin M)} (hy : y ∈ posOrthant M) :
    ‖posPart x - y‖ ^ 2 + ‖posPart x - x‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
  rw [posPart_eq_generalizedProj x]
  have halber := PaperLib.NormedSpace.lyapunovFunctional_add_generalizedProj_le_of_uniformConvex
    ⟨0, zero_mem_posOrthant M⟩ (isClosed_posOrthant M) (convex_posOrthant M) x hy
  simpa only [PaperLib.InnerProductSpace.lyapunovFunctional_eq, norm_sub_rev y _, norm_sub_rev y x]
    using halber

/-- `posPart` is globally `1`-Lipschitz (nonexpansive) on `EuclideanSpace ℝ (Fin M)`. -/
theorem lipschitzWith_one_posPart (M : ℕ) :
    LipschitzWith 1 (posPart (M := M)) := by
  refine LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm,
    posPart_eq_generalizedProj x₁, posPart_eq_generalizedProj x₂]
  exact PaperLib.InnerProductSpace.norm_generalizedProj_sub_le ⟨0, zero_mem_posOrthant M⟩
    (isClosed_posOrthant M) (convex_posOrthant M) x₁ x₂

end PosOrthant

/-! ### 6. Concrete positive and negative witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

private lemma inner_single_zero_left (y : EuclideanSpace ℝ (Fin 2)) :
    ⟪EuclideanSpace.single (0 : Fin 2) (1 : ℝ), y⟫_ℝ = y 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp

/-- Positive witness on `EuclideanSpace ℝ (Fin 2)`: projecting `(3, 0)` onto the stripe
`{x | |x₀ - 1| ≤ 1}` with normal `e₀ = (1, 0)`, center `α = 1`, and half-width `ξ = 1` yields
`(2, 0)`. -/
private theorem stripeProj_euclidean_fin_two_example :
    stripeProj (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 1 1
      (EuclideanSpace.single (0 : Fin 2) (3 : ℝ)) =
      EuclideanSpace.single (0 : Fin 2) (2 : ℝ) := by
  let u : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) 1
  let x : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) 3
  have hinner : ⟪u, x⟫_ℝ = 3 := by
    dsimp only [u, x]
    rw [inner_single_zero_left]
    simp
  have hnorm : ‖u‖ = 1 := by
    simp [u]
  change stripeProj u 1 1 x = EuclideanSpace.single (0 : Fin 2) 2
  rw [stripeProj_def, hinner, hnorm]
  have h1 : ¬ |(3 : ℝ) - 1| ≤ 1 := by norm_num
  have h2 : (1 : ℝ) < 3 - 1 := by norm_num
  rw [ite_eq_right h1, ite_eq_left h2]
  ext i
  fin_cases i
  · simp [u, x]
    norm_num
  · simp [u, x]

/-- Positive frontier witness on `EuclideanSpace ℝ (Fin 2)`: for the stripe `{x | |x₀ - 1| ≤ 1}`,
`(2, 0)` and `(0, 0)` lie on `frontier (stripe e₀ 1 1)`, whereas the interior center `(1, 0)` does
not. -/
private theorem frontier_stripe_euclidean_fin_two_mem :
    let u : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) 1
    EuclideanSpace.single (0 : Fin 2) (2 : ℝ) ∈ frontier (stripe u 1 1) ∧
      (0 : EuclideanSpace ℝ (Fin 2)) ∈ frontier (stripe u 1 1) ∧
      EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ∉ frontier (stripe u 1 1) := by
  intro u
  have hu : u ≠ 0 := by
    intro h
    have h0 : u 0 = 0 := by rw [h]; rfl
    simp [u] at h0
  rw [frontier_stripe hu zero_lt_one]
  refine ⟨Or.inl ?_, Or.inr ?_, ?_⟩
  · rw [mem_hyperplane_iff]
    dsimp only [u]
    rw [inner_single_zero_left]
    simp
    norm_num
  · simp [u]
  · simp only [mem_union, mem_hyperplane_iff]
    dsimp only [u]
    rw [inner_single_zero_left]
    simp

/-- Sharpness witness for `u ≠ 0` in `frontier_stripe`: when `u = 0` on `EuclideanSpace ℝ (Fin 2)`,
`α = 1`, and `ξ = 1 > 0`, `frontier (stripe 0 1 1) = ∅`, whereas
`hyperplane 0 (1 + 1) ∪ hyperplane 0 (1 - 1) = Set.univ`. -/
theorem frontier_stripe_zero_normal_ne_union :
    frontier (stripe (0 : EuclideanSpace ℝ (Fin 2)) 1 1) ≠
      hyperplane (0 : EuclideanSpace ℝ (Fin 2)) (1 + 1) ∪
        hyperplane (0 : EuclideanSpace ℝ (Fin 2)) (1 - 1) := by
  have hstripe : stripe (0 : EuclideanSpace ℝ (Fin 2)) 1 1 = Set.univ := by
    ext x
    simp
  rw [hstripe, frontier_univ]
  intro heq
  have hmem : (0 : EuclideanSpace ℝ (Fin 2)) ∈
      hyperplane (0 : EuclideanSpace ℝ (Fin 2)) (1 + 1) ∪
        hyperplane (0 : EuclideanSpace ℝ (Fin 2)) (1 - 1) :=
    Or.inr (by simp)
  rw [← heq] at hmem
  exact hmem

/-- Sharpness witness for `0 < ξ` in `frontier_stripe`: on `EuclideanSpace ℝ (Fin 2)` with
`u = e₀ ≠ 0`, `α = 1`, and negative half-width `ξ = -1`, `frontier (stripe u 1 (-1)) = ∅`, whereas
`hyperplane u (1 + (-1)) ∪ hyperplane u (1 - (-1))` is nonempty. -/
theorem frontier_stripe_neg_width_ne_union :
    frontier (stripe (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 1 (-1)) ≠
      hyperplane (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) (1 + (-1)) ∪
        hyperplane (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) (1 - (-1)) := by
  rw [stripe_eq_empty_of_neg (by norm_num : (-1 : ℝ) < 0), frontier_empty]
  intro heq
  have hmem : (0 : EuclideanSpace ℝ (Fin 2)) ∈
      hyperplane (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) (1 + (-1)) ∪
        hyperplane (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) (1 - (-1)) :=
    Or.inl (by simp)
  rw [← heq] at hmem
  exact hmem

/-- Sharpness witness for `0 ≤ ξ` in `lipschitzWith_one_stripeProj`: at negative half-width
`ξ = -1` on `EuclideanSpace ℝ (Fin 2)` with `u = e₀` and `α = 0`, `stripeProj u 0 (-1)` has jump
discontinuity across `x₀ = -1` and fails to be `1`-Lipschitz. -/
theorem not_lipschitzWith_one_stripeProj_neg_width :
    ¬ LipschitzWith 1 (stripeProj (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0 (-1)) := by
  intro hlip
  let u : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) 1
  let x₁ : EuclideanSpace ℝ (Fin 2) := 0
  let x₂ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (-1)
  have hdist := hlip.dist_le_mul x₁ x₂
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm] at hdist
  have hp₁ : stripeProj u 0 (-1) x₁ = -u := by
    have hnorm : ‖u‖ = 1 := by simp [u]
    rw [stripeProj_def, hnorm]
    have hinner : ⟪u, x₁⟫_ℝ = 0 := by simp [x₁]
    rw [hinner]
    have h1 : ¬ |(0 : ℝ) - 0| ≤ -1 := by norm_num
    have h2 : (-1 : ℝ) < 0 - 0 := by norm_num
    rw [ite_eq_right h1, ite_eq_left h2]
    ext i
    fin_cases i <;> simp [u, x₁]
  have hp₂ : stripeProj u 0 (-1) x₂ = u := by
    have hnorm : ‖u‖ = 1 := by simp [u]
    rw [stripeProj_def, hnorm]
    have hinner : ⟪u, x₂⟫_ℝ = -1 := by
      dsimp only [u, x₂]
      rw [inner_single_zero_left]
      simp
    rw [hinner]
    have h1 : ¬ |(-1 : ℝ) - 0| ≤ -1 := by norm_num
    have h2 : ¬ (-1 : ℝ) < -1 - 0 := by norm_num
    rw [ite_eq_right h1, ite_eq_right h2]
    ext i
    fin_cases i <;> simp [u, x₂]
  have hlhs : ‖stripeProj u 0 (-1) x₁ - stripeProj u 0 (-1) x₂‖ = 2 := by
    rw [hp₁, hp₂, ← neg_add', ← two_smul ℝ u, norm_neg, norm_smul]
    have hnorm : ‖u‖ = 1 := by simp [u]
    rw [hnorm]
    norm_num
  have hrhs : ‖x₁ - x₂‖ = 1 := by
    dsimp only [x₁, x₂]
    rw [zero_sub, norm_neg]
    simp
  change ‖stripeProj u 0 (-1) x₁ - stripeProj u 0 (-1) x₂‖ ≤ ‖x₁ - x₂‖ at hdist
  linarith

end Witnesses

end PaperLib.InnerProductSpace
