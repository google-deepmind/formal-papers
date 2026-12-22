/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.Nonconvex.WeaklyConvex

/-!
# Strongly Convex Sets, Ball Intersections, and Smooth Convex Sets

Supporting-ball geometry of `α`-strongly convex sets, `α`-ball-intersection sets, and `β`-smooth
convex sets in real inner product spaces following Vial (1983), Polovinkin (1996), and Goncharov
and Ivanov (2017), together with closed Euclidean ball characterizations and two-dimensional
positive and negative benchmark witnesses.

## Main declarations

* `Optimization.IsStronglyConvexSet`, `Optimization.isStronglyConvexSet_def`,
  `Optimization.isStronglyConvexSet_iff`,
  `Optimization.IsStronglyConvexSet.{pos,nonneg,isClosed,convex,subset_closedBall,mono}`:
  outer supporting-ball definition of `α`-strongly convex sets (`X ⊆ B_α(x - α • n)` for every
  `x ∈ frontier X` and unit normal `n ∈ PaperLib.Optimization.hilbertNormalCone X x`) and
  outer-radius monotonicity.
* `Optimization.IsBallIntersectionSet`, `Optimization.isBallIntersectionSet_def`,
  `Optimization.isBallIntersectionSet_iff`,
  `Optimization.IsBallIntersectionSet.{pos,nonneg,exists_centers,isClosed,convex,
  isStronglyConvexSet}`,
  `Optimization.IsStronglyConvexSet.isBallIntersectionSet`,
  `Optimization.isStronglyConvexSet_iff_isBallIntersectionSet`:
  representation `X = ⋂ c ∈ C, Metric.closedBall c α` (`C.Nonempty`) and Hilbert-projection
  equivalence with bounded `α`-strongly convex sets in nontrivial complete real inner product
  spaces.
* `Optimization.IsSmoothConvexSet`, `Optimization.isSmoothConvexSet_def`,
  `Optimization.isSmoothConvexSet_iff`,
  `Optimization.IsSmoothConvexSet.{pos,nonneg,isClosed,convex,closedBall_subset,anti}`:
  inner supporting-ball definition of `β`-smooth convex sets (`B_β(x - β • n) ⊆ X` for every
  `x ∈ frontier X` and unit normal `n ∈ PaperLib.Optimization.hilbertNormalCone X x`) and
  inner-radius antitonicity.
* `Optimization.norm_sub_sub_smul_sq_sub_sq`, `Optimization.mem_closedBall_sub_smul_iff`:
  quadratic characterization of supporting-ball membership.
* `Optimization.sub_eq_smul_of_mem_sphere_hilbertNormalCone_closedBall`,
  `Optimization.sub_smul_eq_of_mem_sphere_hilbertNormalCone_closedBall`,
  `Optimization.sub_eq_smul_of_mem_frontier_hilbertNormalCone_closedBall`,
  `Optimization.sub_smul_eq_of_mem_frontier_hilbertNormalCone_closedBall`,
  `Optimization.mem_hilbertNormalCone_closedBall_and_norm_eq_one_iff`,
  `Optimization.isStronglyConvexSet_closedBall`, `Optimization.isBallIntersectionSet_closedBall`,
  `Optimization.exists_centers_subset_closedBall`, `Optimization.isSmoothConvexSet_closedBall`,
  `Optimization.diam_closedBall_of_nontrivial`:
  unit-normal uniqueness on spheres, `R`-strong convexity, `R`-ball-intersection representation,
  `R`-smoothness, and diameter `2 * R` of closed Euclidean balls `Metric.closedBall c R`.
* `Optimization.isStronglyConvexSet_unitClosedBall_fin2`,
  `Optimization.isBallIntersectionSet_unitClosedBall_fin2`,
  `Optimization.isSmoothConvexSet_unitClosedBall_fin2`,
  `Optimization.diam_unitClosedBall_fin2`,
  `Optimization.isClosed_unitSquare_fin2`, `Optimization.convex_unitSquare_fin2`,
  `Optimization.isCompact_unitSquare_fin2`, `Optimization.nonempty_unitSquare_fin2`,
  `Optimization.not_isStronglyConvexSet_unitSquare_fin2`,
  `Optimization.not_isSmoothConvexSet_unitSquare_fin2`,
  `Optimization.unitSquare_fin2_not_stronglyConvex_or_smooth`:
  domain-authentic two-dimensional witnesses contrasting `Metric.closedBall 0 1` with the closed
  unit square `[-1, 1]^2` in `EuclideanSpace ℝ (Fin 2)`.

## References

* Jannis Halbey, Daniel Deza, Max Zimmer, Christophe Roux, Bartolomeo Stellato, et al., *Lower
  Bounds for Frank-Wolfe on Strongly Convex Sets*, arXiv:2602.04378 (2026) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open Set
open PaperLib.Optimization (hilbertNormalCone mem_hilbertNormalCone_iff_of_convex)
open scoped RealInnerProductSpace

namespace Optimization

/-! ### Supporting-ball quadratic identity -/

section SupportingBallQuadratic
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- For any unit vector `n` (`‖n‖ = 1`) in a real inner product space,
`‖y - (x - α • n)‖ ^ 2 - α ^ 2 = ‖y - x‖ ^ 2 + 2 * α * ⟪n, y - x⟫`. -/
theorem norm_sub_sub_smul_sq_sub_sq {x y n : E} (hnorm : ‖n‖ = 1) (α : ℝ) :
    ‖y - (x - α • n)‖ ^ 2 - α ^ 2 = ‖y - x‖ ^ 2 + 2 * α * ⟪n, y - x⟫ := by
  have hrew : y - (x - α • n) = (y - x) + α • n := by abel
  rw [hrew, norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, hnorm, mul_one,
    sq_abs, real_inner_comm]
  ring

/-- For `0 < α` and `‖n‖ = 1`, `y ∈ Metric.closedBall (x - α • n) α` holds if and only if
`‖y - x‖ ^ 2 + 2 * α * ⟪n, y - x⟫ ≤ 0`. -/
theorem mem_closedBall_sub_smul_iff {x y n : E} {α : ℝ} (hα : 0 < α) (hnorm : ‖n‖ = 1) :
    y ∈ Metric.closedBall (x - α • n) α ↔ ‖y - x‖ ^ 2 + 2 * α * ⟪n, y - x⟫ ≤ 0 := by
  rw [Metric.mem_closedBall, dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) hα.le, ← sub_nonpos,
    norm_sub_sub_smul_sq_sub_sq hnorm]

end SupportingBallQuadratic

/-! ### Strongly convex sets, ball-intersection sets, and smooth convex sets -/

section StronglyConvexSet
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {α α' : ℝ} {X : Set E}

/-- Outer supporting-ball strong convexity of `X : Set E` with radius `α`: `0 < α`, `X` is closed
and convex, and for every boundary point `x ∈ frontier X` and unit normal
`n ∈ hilbertNormalCone X x`, `X ⊆ Metric.closedBall (x - α • n) α`. -/
def IsStronglyConvexSet (α : ℝ) (X : Set E) : Prop :=
  0 < α ∧ IsClosed X ∧ Convex ℝ X ∧
    ∀ x ∈ frontier X, ∀ n ∈ hilbertNormalCone X x, ‖n‖ = 1 →
      X ⊆ Metric.closedBall (x - α • n) α

/-- Definitional unfolding of `Optimization.IsStronglyConvexSet`. -/
theorem isStronglyConvexSet_def (α : ℝ) (X : Set E) :
    IsStronglyConvexSet α X =
      (0 < α ∧ IsClosed X ∧ Convex ℝ X ∧
        ∀ x ∈ frontier X, ∀ n ∈ hilbertNormalCone X x, ‖n‖ = 1 →
          X ⊆ Metric.closedBall (x - α • n) α) := rfl

@[simp, grind =]
theorem isStronglyConvexSet_iff :
    IsStronglyConvexSet α X ↔
      0 < α ∧ IsClosed X ∧ Convex ℝ X ∧
        ∀ x ∈ frontier X, ∀ n ∈ hilbertNormalCone X x, ‖n‖ = 1 →
          X ⊆ Metric.closedBall (x - α • n) α := Iff.rfl

namespace IsStronglyConvexSet

/-- The outer supporting-ball radius `α` is strictly positive. -/
theorem pos (h : IsStronglyConvexSet α X) : 0 < α := h.1

/-- The outer supporting-ball radius `α` is nonnegative. -/
theorem nonneg (h : IsStronglyConvexSet α X) : 0 ≤ α := h.pos.le

/-- Every `α`-strongly convex set is closed. -/
theorem isClosed (h : IsStronglyConvexSet α X) : IsClosed X := h.2.1

/-- Every `α`-strongly convex set is convex. -/
theorem convex (h : IsStronglyConvexSet α X) : Convex ℝ X := h.2.2.1

/-- Outer supporting-ball inclusion `X ⊆ Metric.closedBall (x - α • n) α` at `x ∈ frontier X` and
unit normal `n ∈ hilbertNormalCone X x`. -/
theorem subset_closedBall (h : IsStronglyConvexSet α X) {x : E} (hx : x ∈ frontier X) {n : E}
    (hn : n ∈ hilbertNormalCone X x) (hnorm : ‖n‖ = 1) :
    X ⊆ Metric.closedBall (x - α • n) α :=
  h.2.2.2 x hx n hn hnorm

/-- Monotonicity of `IsStronglyConvexSet` in the outer radius `α ≤ α'`: enlarging the enclosing
ball radius preserves strong convexity. -/
theorem mono (h : IsStronglyConvexSet α X) (hα : α ≤ α') : IsStronglyConvexSet α' X := by
  have hα' : 0 < α' := h.pos.trans_le hα
  refine ⟨hα', h.isClosed, h.convex, fun x hx n hn hnorm y hy ↦ ?_⟩
  have hmem := (mem_closedBall_sub_smul_iff h.pos hnorm).1 (h.subset_closedBall hx hn hnorm hy)
  have hcone := ((mem_hilbertNormalCone_iff_of_convex h.convex).1 hn).2 y hy
  rw [mem_closedBall_sub_smul_iff hα' hnorm]
  nlinarith

end IsStronglyConvexSet
end StronglyConvexSet

section BallIntersectionSet
variable {E : Type*} [NormedAddCommGroup E]
variable {α : ℝ} {X : Set E}

/-- Representation of `X : Set E` as a nonempty intersection of closed Euclidean balls of radius
`α > 0`. -/
def IsBallIntersectionSet (α : ℝ) (X : Set E) : Prop :=
  0 < α ∧ ∃ C : Set E, C.Nonempty ∧ X = ⋂ c ∈ C, Metric.closedBall c α

/-- Definitional unfolding of `Optimization.IsBallIntersectionSet`. -/
theorem isBallIntersectionSet_def (α : ℝ) (X : Set E) :
    IsBallIntersectionSet α X =
      (0 < α ∧ ∃ C : Set E, C.Nonempty ∧ X = ⋂ c ∈ C, Metric.closedBall c α) := rfl

@[simp, grind =]
theorem isBallIntersectionSet_iff :
    IsBallIntersectionSet α X ↔
      0 < α ∧ ∃ C : Set E, C.Nonempty ∧ X = ⋂ c ∈ C, Metric.closedBall c α := Iff.rfl

namespace IsBallIntersectionSet

/-- The ball radius `α` of an `α`-ball-intersection set is strictly positive. -/
theorem pos (h : IsBallIntersectionSet α X) : 0 < α := h.1

/-- The ball radius `α` of an `α`-ball-intersection set is nonnegative. -/
theorem nonneg (h : IsBallIntersectionSet α X) : 0 ≤ α := h.pos.le

/-- Existence of a nonempty set of centers representing `X` as `⋂ c ∈ C, Metric.closedBall c α`. -/
theorem exists_centers (h : IsBallIntersectionSet α X) :
    ∃ C : Set E, C.Nonempty ∧ X = ⋂ c ∈ C, Metric.closedBall c α := h.2

/-- Every `α`-ball-intersection set is closed. -/
theorem isClosed (h : IsBallIntersectionSet α X) : IsClosed X := by
  obtain ⟨_, _, rfl⟩ := h.exists_centers
  exact isClosed_biInter fun _ _ ↦ Metric.isClosed_closedBall

/-- Every `α`-ball-intersection set in a real normed space is convex. -/
theorem convex [NormedSpace ℝ E] (h : IsBallIntersectionSet α X) : Convex ℝ X := by
  obtain ⟨_, _, rfl⟩ := h.exists_centers
  exact convex_iInter fun c ↦ convex_iInter fun _ ↦ convex_closedBall c α

end IsBallIntersectionSet
end BallIntersectionSet

section SmoothConvexSet
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {β β' : ℝ} {X : Set E}

/-- Inner supporting-ball smoothness of a convex set `X : Set E` with radius `β`: `0 < β`, `X` is
closed and convex, and for every boundary point `x ∈ frontier X` and unit normal
`n ∈ hilbertNormalCone X x`, `Metric.closedBall (x - β • n) β ⊆ X`. -/
def IsSmoothConvexSet (β : ℝ) (X : Set E) : Prop :=
  0 < β ∧ IsClosed X ∧ Convex ℝ X ∧
    ∀ x ∈ frontier X, ∀ n ∈ hilbertNormalCone X x, ‖n‖ = 1 →
      Metric.closedBall (x - β • n) β ⊆ X

/-- Definitional unfolding of `Optimization.IsSmoothConvexSet`. -/
theorem isSmoothConvexSet_def (β : ℝ) (X : Set E) :
    IsSmoothConvexSet β X =
      (0 < β ∧ IsClosed X ∧ Convex ℝ X ∧
        ∀ x ∈ frontier X, ∀ n ∈ hilbertNormalCone X x, ‖n‖ = 1 →
          Metric.closedBall (x - β • n) β ⊆ X) := rfl

@[simp, grind =]
theorem isSmoothConvexSet_iff :
    IsSmoothConvexSet β X ↔
      0 < β ∧ IsClosed X ∧ Convex ℝ X ∧
        ∀ x ∈ frontier X, ∀ n ∈ hilbertNormalCone X x, ‖n‖ = 1 →
          Metric.closedBall (x - β • n) β ⊆ X := Iff.rfl

namespace IsSmoothConvexSet

/-- The inner supporting-ball radius `β` is strictly positive. -/
theorem pos (h : IsSmoothConvexSet β X) : 0 < β := h.1

/-- The inner supporting-ball radius `β` is nonnegative. -/
theorem nonneg (h : IsSmoothConvexSet β X) : 0 ≤ β := h.pos.le

/-- Every `β`-smooth convex set is closed. -/
theorem isClosed (h : IsSmoothConvexSet β X) : IsClosed X := h.2.1

/-- Every `β`-smooth convex set is convex. -/
theorem convex (h : IsSmoothConvexSet β X) : Convex ℝ X := h.2.2.1

/-- Inner supporting-ball inclusion `Metric.closedBall (x - β • n) β ⊆ X` at `x ∈ frontier X` and
unit normal `n ∈ hilbertNormalCone X x`. -/
theorem closedBall_subset (h : IsSmoothConvexSet β X) {x : E} (hx : x ∈ frontier X) {n : E}
    (hn : n ∈ hilbertNormalCone X x) (hnorm : ‖n‖ = 1) :
    Metric.closedBall (x - β • n) β ⊆ X :=
  h.2.2.2 x hx n hn hnorm

/-- Antitonicity of `IsSmoothConvexSet` in the inner radius `0 < β' ≤ β`: shrinking the inscribed
ball radius preserves set smoothness. -/
theorem anti (h : IsSmoothConvexSet β X) (hβ' : 0 < β') (hβ : β' ≤ β) :
    IsSmoothConvexSet β' X := by
  refine ⟨hβ', h.isClosed, h.convex, fun x hx n hn hnorm z hz ↦ h.closedBall_subset hx hn hnorm ?_⟩
  rw [Metric.mem_closedBall, dist_eq_norm] at hz ⊢
  have hsplit : z - (x - β • n) = (z - (x - β' • n)) + (β - β') • n := by
    rw [sub_smul]; abel
  calc
    ‖z - (x - β • n)‖ ≤ ‖z - (x - β' • n)‖ + ‖(β - β') • n‖ :=
      hsplit ▸ norm_add_le (z - (x - β' • n)) ((β - β') • n)
    _ ≤ β' + (β - β') := by
      rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.2 hβ), hnorm, mul_one]
      linarith
    _ = β := by ring

end IsSmoothConvexSet
end SmoothConvexSet

/-! ### Equivalence between ball-intersection sets and strongly convex sets -/

section BallIntersectionEquivalence
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {α : ℝ} {X : Set E}

private lemma norm_combo_sq_eq (u v : E) (t : ℝ) :
    ‖(1 - t) • u + t • v‖ ^ 2 =
      (1 - t) * ‖u‖ ^ 2 + t * ‖v‖ ^ 2 - t * (1 - t) * ‖v - u‖ ^ 2 := by
  have hvu : 2 * ⟪u, v⟫ = ‖u‖ ^ 2 + ‖v‖ ^ 2 - ‖v - u‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_comm]; ring
  rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, norm_smul, norm_smul,
    Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs]
  linear_combination (1 - t) * t * hvu

/-- Every `α`-ball-intersection set in a real inner product space is `α`-strongly convex. -/
theorem IsBallIntersectionSet.isStronglyConvexSet (h : IsBallIntersectionSet α X) :
    IsStronglyConvexSet α X := by
  refine ⟨h.pos, h.isClosed, h.convex, fun x _ n hn hnorm y hy ↦ ?_⟩
  obtain ⟨hxX, hcone⟩ := (mem_hilbertNormalCone_iff_of_convex h.convex).1 hn
  obtain ⟨C, ⟨c₀, hc₀⟩, hXC⟩ := h.exists_centers
  have mem_ball : ∀ w ∈ X, ∀ c ∈ C, ‖w - c‖ ≤ α := fun w hw c hc ↦ by
    have hw' := mem_iInter₂.1 (hXC ▸ hw) c hc
    simpa only [Metric.mem_closedBall, dist_eq_norm] using hw'
  have hyx_le : ‖y - x‖ ≤ 2 * α := by
    have htri : ‖y - x‖ ≤ ‖y - c₀‖ + ‖c₀ - x‖ := by
      simpa only [sub_add_sub_cancel] using norm_add_le (y - c₀) (c₀ - x)
    rw [norm_sub_rev c₀ x] at htri
    linarith [mem_ball y hy c₀ hc₀, mem_ball x hxX c₀ hc₀]
  have hstep : ∀ t : ℝ, 0 < t → t < 1 →
      (1 - t) * ‖y - x‖ ^ 2 + 2 * α * ⟪n, y - x⟫ ≤ 0 := fun t ht0 ht1 ↦ by
    have ht_prod : t * (1 - t) ≤ 1 / 4 := by nlinarith [sq_nonneg (t - 1 / 2)]
    have hrad_nn : 0 ≤ α ^ 2 - t * (1 - t) * ‖y - x‖ ^ 2 := by
      have hsq : ‖y - x‖ ^ 2 ≤ (2 * α) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hyx_le 2
      nlinarith [mul_nonneg ht0.le (sub_pos.2 ht1).le, sq_nonneg ‖y - x‖]
    set s : ℝ := Real.sqrt (α ^ 2 - t * (1 - t) * ‖y - x‖ ^ 2)
    have hs_le : s ≤ α := by
      rw [← Real.sqrt_sq h.pos.le]
      exact Real.sqrt_le_sqrt
        (by nlinarith [mul_nonneg ht0.le (sub_pos.2 ht1).le, sq_nonneg ‖y - x‖])
    set ρ : ℝ := α - s
    have hρ_nn : 0 ≤ ρ := sub_nonneg.2 hs_le
    set z : E := (1 - t) • x + t • y + ρ • n
    have hzX : z ∈ X := by
      rw [hXC, mem_iInter₂]
      intro c hc
      rw [Metric.mem_closedBall, dist_eq_norm]
      have hzc : z - c = ((1 - t) • (x - c) + t • (y - c)) + ρ • n := by
        simp only [z, smul_sub, sub_smul, one_smul]; abel
      have hcomb_sq : ‖(1 - t) • (x - c) + t • (y - c)‖ ^ 2 ≤ s ^ 2 := by
        rw [norm_combo_sq_eq, show (y - c) - (x - c) = y - x by abel, Real.sq_sqrt hrad_nn]
        have hxc : ‖x - c‖ ^ 2 ≤ α ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (mem_ball x hxX c hc) 2
        have hyc : ‖y - c‖ ^ 2 ≤ α ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (mem_ball y hy c hc) 2
        nlinarith [ht0.le, (sub_pos.2 ht1).le]
      have hcomb : ‖(1 - t) • (x - c) + t • (y - c)‖ ≤ s :=
        (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).1 hcomb_sq
      calc
        ‖z - c‖ ≤ ‖(1 - t) • (x - c) + t • (y - c)‖ + ‖ρ • n‖ := hzc ▸ norm_add_le _ _
        _ ≤ s + ρ := by rw [norm_smul, Real.norm_of_nonneg hρ_nn, hnorm, mul_one]; linarith
        _ = α := by simp [ρ]
    have hnz : ⟪n, z - x⟫ ≤ 0 := hcone z hzX
    have hzx : z - x = t • (y - x) + ρ • n := by
      simp only [z, sub_smul, one_smul, smul_sub]; abel
    rw [hzx, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hnorm, one_pow, mul_one] at hnz
    have hρ_lb : t * (1 - t) * ‖y - x‖ ^ 2 ≤ 2 * α * ρ := by
      have hdiff : (α - s) * (α + s) = t * (1 - t) * ‖y - x‖ ^ 2 := by
        rw [show (α - s) * (α + s) = α ^ 2 - s ^ 2 by ring, Real.sq_sqrt hrad_nn]; ring
      nlinarith [hρ_nn, hs_le]
    have hmul : t * ((1 - t) * ‖y - x‖ ^ 2 + 2 * α * ⟪n, y - x⟫) ≤ 0 := by
      nlinarith [h.pos]
    exact nonpos_of_mul_nonpos_right hmul ht0
  rw [mem_closedBall_sub_smul_iff h.pos hnorm]
  by_contra hpos
  push Not at hpos
  rcases eq_or_ne ‖y - x‖ 0 with hyx0 | hyx_ne
  · have h12 := hstep (1 / 2) (by norm_num) (by norm_num)
    rw [hyx0] at hpos h12; linarith
  · have hsq_pos : 0 < ‖y - x‖ ^ 2 := sq_pos_of_ne_zero hyx_ne
    set t : ℝ := min (1 / 2) ((‖y - x‖ ^ 2 + 2 * α * ⟪n, y - x⟫) / (2 * ‖y - x‖ ^ 2))
    have ht0 : 0 < t := lt_min (by norm_num) (div_pos hpos (by positivity))
    have ht1 : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
    have ht_bound : t * ‖y - x‖ ^ 2 ≤ (‖y - x‖ ^ 2 + 2 * α * ⟪n, y - x⟫) / 2 := by
      have hle := mul_le_mul_of_nonneg_right (min_le_right (1 / 2)
        ((‖y - x‖ ^ 2 + 2 * α * ⟪n, y - x⟫) / (2 * ‖y - x‖ ^ 2))) hsq_pos.le
      rwa [div_mul_eq_mul_div, mul_div_mul_right _ _ hsq_pos.ne'] at hle
    linarith [hstep t ht0 ht1]

private lemma exists_separating_closedBall_of_notMem [CompleteSpace E]
    (h : IsStronglyConvexSet α X) (hne : X.Nonempty) {z : E} (hz : z ∉ X) :
    ∃ c : E, X ⊆ Metric.closedBall c α ∧ z ∉ Metric.closedBall c α := by
  obtain ⟨p, hp, hmin⟩ :=
    exists_norm_eq_iInf_of_complete_convex hne h.isClosed.isComplete h.convex z
  have hinner : ∀ w ∈ X, ⟪z - p, w - p⟫ ≤ 0 :=
    (norm_eq_iInf_iff_real_inner_le_zero h.convex hp).1 hmin
  have hzp_ne : z - p ≠ 0 := sub_ne_zero.2 fun hEq ↦ hz (hEq ▸ hp)
  have hr : 0 < ‖z - p‖ := norm_pos_iff.2 hzp_ne
  have hp_not_int : p ∉ interior X := fun hp_int ↦ by
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hp_int)
    set t : ℝ := ε / (2 * ‖z - p‖)
    have ht : 0 < t := div_pos hε (by positivity)
    have hw_mem : p + t • (z - p) ∈ X := hball <| by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le]
      have hmul : t * ‖z - p‖ = ε / 2 := by
        have hne : ‖z - p‖ ≠ 0 := hr.ne'
        dsimp only [t]; field_simp
      linarith
    have hle := hinner (p + t • (z - p)) hw_mem
    rw [add_sub_cancel_left, real_inner_smul_right, real_inner_self_eq_norm_sq] at hle
    nlinarith [mul_pos ht (sq_pos_of_pos hr)]
  have hp_front : p ∈ frontier X := ⟨subset_closure hp, hp_not_int⟩
  set n : E := ‖z - p‖⁻¹ • (z - p)
  have hnorm : ‖n‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr.le), inv_mul_cancel₀ hr.ne']
  have hn_cone : n ∈ hilbertNormalCone X p := by
    rw [mem_hilbertNormalCone_iff_of_convex h.convex]
    refine ⟨hp, fun y hy ↦ ?_⟩
    rw [real_inner_smul_left]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 hr.le) (hinner y hy)
  refine ⟨p - α • n, h.subset_closedBall hp_front hn_cone hnorm, ?_⟩
  rw [Metric.mem_closedBall, dist_eq_norm, not_le]
  have hzn : z - (p - α • n) = (‖z - p‖ + α) • n := by
    have h1 : z - p = ‖z - p‖ • n := by simp [n, smul_smul, mul_inv_cancel₀ hr.ne']
    calc
      z - (p - α • n) = (z - p) + α • n := by abel
      _ = ‖z - p‖ • n + α • n := by nth_rw 1 [h1]
      _ = (‖z - p‖ + α) • n := (add_smul ‖z - p‖ α n).symm
  rw [hzn, norm_smul, Real.norm_of_nonneg (add_pos hr h.pos).le, hnorm, mul_one]
  linarith

/-- **Hilbert-projection ball-intersection theorem:** in a nontrivial complete real inner product
space, every nonempty bounded `α`-strongly convex set is an `α`-ball-intersection set. -/
theorem IsStronglyConvexSet.isBallIntersectionSet [CompleteSpace E] [Nontrivial E]
    (h : IsStronglyConvexSet α X) (hbdd : Bornology.IsBounded X) (hne : X.Nonempty) :
    IsBallIntersectionSet α X := by
  refine ⟨h.pos, {c : E | X ⊆ Metric.closedBall c α}, ?_, ?_⟩
  · obtain ⟨M, hM⟩ := hbdd.subset_closedBall (0 : E)
    obtain ⟨u, hu⟩ := exists_ne (0 : E)
    have hu_pos : 0 < ‖u‖ := norm_pos_iff.2 hu
    set R : ℝ := max M 0 + 1
    have hR_pos : 0 < R := by positivity
    set z₀ : E := (R / ‖u‖) • u
    have hz₀_notMem : z₀ ∉ X := fun hz₀ ↦ by
      have hz₀_le : ‖z₀‖ ≤ M := by
        simpa only [Metric.mem_closedBall, dist_zero_right] using hM hz₀
      have hz₀_eq : ‖z₀‖ = R := by
        rw [norm_smul, Real.norm_of_nonneg (div_pos hR_pos hu_pos).le, div_mul_cancel₀ _ hu_pos.ne']
      linarith [le_max_left M 0]
    obtain ⟨c₀, hc₀, _⟩ := exists_separating_closedBall_of_notMem h hne hz₀_notMem
    exact ⟨c₀, hc₀⟩
  · refine Subset.antisymm (subset_iInter₂ fun c hc ↦ hc) fun z hz ↦ ?_
    by_contra hzX
    obtain ⟨c, hcX, hzc⟩ := exists_separating_closedBall_of_notMem h hne hzX
    exact hzc (mem_iInter₂.1 hz c hcX)

/-- In a nontrivial complete real inner product space, a nonempty bounded set `X` is `α`-strongly
convex if and only if `X` is an `α`-ball-intersection set. -/
theorem isStronglyConvexSet_iff_isBallIntersectionSet [CompleteSpace E] [Nontrivial E]
    (hbdd : Bornology.IsBounded X) (hne : X.Nonempty) :
    IsStronglyConvexSet α X ↔ IsBallIntersectionSet α X :=
  ⟨fun h ↦ h.isBallIntersectionSet hbdd hne, IsBallIntersectionSet.isStronglyConvexSet⟩

end BallIntersectionEquivalence

/-! ### Closed Euclidean balls: normal-cone uniqueness, curvature, smoothness, and diameter -/

section ClosedBall
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- On the sphere `Metric.sphere c R` (`0 < R`), every unit normal
`n ∈ hilbertNormalCone (Metric.closedBall c R) x` satisfies `x - c = R • n`. -/
theorem sub_eq_smul_of_mem_sphere_hilbertNormalCone_closedBall {c x n : E} {R : ℝ} (hR : 0 < R)
    (hx : x ∈ Metric.sphere c R) (hn : n ∈ hilbertNormalCone (Metric.closedBall c R) x)
    (hnorm : ‖n‖ = 1) : x - c = R • n := by
  have hx_norm : ‖x - c‖ = R := by simpa only [Metric.mem_sphere, dist_eq_norm] using hx
  have hcone := ((mem_hilbertNormalCone_iff_of_convex (convex_closedBall c R)).1 hn).2
  have hy_mem : c + R • n ∈ Metric.closedBall c R := by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hR.le, hnorm, mul_one]
  have hle := hcone (c + R • n) hy_mem
  have hrew : c + R • n - x = R • n - (x - c) := by abel
  rw [hrew, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hnorm, one_pow,
    mul_one] at hle
  have hsq : ‖(x - c) - R • n‖ ^ 2 ≤ 0 := by
    rw [norm_sub_sq_real, hx_norm, real_inner_smul_right, norm_smul, Real.norm_of_nonneg hR.le,
      hnorm, mul_one, real_inner_comm]
    nlinarith
  exact sub_eq_zero.1 (by simpa using hsq)

/-- On the sphere `Metric.sphere c R` (`0 < R`), every unit normal
`n ∈ hilbertNormalCone (Metric.closedBall c R) x` satisfies `x - R • n = c`. -/
theorem sub_smul_eq_of_mem_sphere_hilbertNormalCone_closedBall {c x n : E} {R : ℝ} (hR : 0 < R)
    (hx : x ∈ Metric.sphere c R) (hn : n ∈ hilbertNormalCone (Metric.closedBall c R) x)
    (hnorm : ‖n‖ = 1) : x - R • n = c := by
  have h := sub_eq_smul_of_mem_sphere_hilbertNormalCone_closedBall hR hx hn hnorm
  calc
    x - R • n = x - (x - c) := by rw [h]
    _ = c := sub_sub_cancel x c

/-- On `frontier (Metric.closedBall c R)` (`0 < R`), every unit normal
`n ∈ hilbertNormalCone (Metric.closedBall c R) x` satisfies `x - c = R • n`. -/
theorem sub_eq_smul_of_mem_frontier_hilbertNormalCone_closedBall {c x n : E} {R : ℝ} (hR : 0 < R)
    (hx : x ∈ frontier (Metric.closedBall c R))
    (hn : n ∈ hilbertNormalCone (Metric.closedBall c R) x) (hnorm : ‖n‖ = 1) :
    x - c = R • n := by
  rw [frontier_closedBall c hR.ne'] at hx
  exact sub_eq_smul_of_mem_sphere_hilbertNormalCone_closedBall hR hx hn hnorm

/-- On `frontier (Metric.closedBall c R)` (`0 < R`), every unit normal
`n ∈ hilbertNormalCone (Metric.closedBall c R) x` satisfies `x - R • n = c`. -/
theorem sub_smul_eq_of_mem_frontier_hilbertNormalCone_closedBall {c x n : E} {R : ℝ} (hR : 0 < R)
    (hx : x ∈ frontier (Metric.closedBall c R))
    (hn : n ∈ hilbertNormalCone (Metric.closedBall c R) x) (hnorm : ‖n‖ = 1) :
    x - R • n = c := by
  rw [frontier_closedBall c hR.ne'] at hx
  exact sub_smul_eq_of_mem_sphere_hilbertNormalCone_closedBall hR hx hn hnorm

/-- Exact characterization of outward unit normals to `Metric.closedBall c R` (`0 < R`) at
`x ∈ Metric.sphere c R`: `n ∈ hilbertNormalCone (Metric.closedBall c R) x ∧ ‖n‖ = 1`
holds if and only if `n = R⁻¹ • (x - c)`. -/
theorem mem_hilbertNormalCone_closedBall_and_norm_eq_one_iff {c x n : E} {R : ℝ} (hR : 0 < R)
    (hx : x ∈ Metric.sphere c R) :
    (n ∈ hilbertNormalCone (Metric.closedBall c R) x ∧ ‖n‖ = 1) ↔ n = R⁻¹ • (x - c) := by
  refine ⟨fun ⟨hn, hnorm⟩ ↦ ?_, fun hn_eq ↦ ?_⟩
  · rw [sub_eq_smul_of_mem_sphere_hilbertNormalCone_closedBall hR hx hn hnorm,
      inv_smul_smul₀ hR.ne']
  · subst hn_eq
    have hx_norm : ‖x - c‖ = R := by simpa only [Metric.mem_sphere, dist_eq_norm] using hx
    refine ⟨?_, by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hR.le), hx_norm,
      inv_mul_cancel₀ hR.ne']⟩
    rw [mem_hilbertNormalCone_iff_of_convex (convex_closedBall c R)]
    refine ⟨Metric.sphere_subset_closedBall hx, fun y hy ↦ ?_⟩
    have hy_norm : ‖y - c‖ ≤ R := by simpa only [Metric.mem_closedBall, dist_eq_norm] using hy
    have hrew : y - x = (y - c) - (x - c) := by abel
    rw [hrew, real_inner_smul_left, inner_sub_right, real_inner_self_eq_norm_sq, hx_norm]
    have hcs : ⟪x - c, y - c⟫ ≤ R ^ 2 := by
      have h1 := real_inner_le_norm (x - c) (y - c)
      rw [hx_norm] at h1
      nlinarith [hR.le]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 hR.le) (by linarith)

/-- Every closed Euclidean ball `Metric.closedBall c R` of positive radius `0 < R` is `R`-strongly
convex. -/
theorem isStronglyConvexSet_closedBall {c : E} {R : ℝ} (hR : 0 < R) :
    IsStronglyConvexSet R (Metric.closedBall c R) := by
  refine ⟨hR, Metric.isClosed_closedBall, convex_closedBall c R, fun x hx n hn hnorm ↦ ?_⟩
  rw [sub_smul_eq_of_mem_frontier_hilbertNormalCone_closedBall hR hx hn hnorm]

/-- Every closed Euclidean ball `Metric.closedBall c R` of positive radius `0 < R` is an `R`-smooth
convex set. -/
theorem isSmoothConvexSet_closedBall {c : E} {R : ℝ} (hR : 0 < R) :
    IsSmoothConvexSet R (Metric.closedBall c R) := by
  refine ⟨hR, Metric.isClosed_closedBall, convex_closedBall c R, fun x hx n hn hnorm ↦ ?_⟩
  rw [sub_smul_eq_of_mem_frontier_hilbertNormalCone_closedBall hR hx hn hnorm]

end ClosedBall

section ClosedBallCenters
variable {E : Type*} [NormedAddCommGroup E]

/-- Every closed Euclidean ball `Metric.closedBall c R` of nonnegative radius `0 ≤ R` admits a
singleton center family `C ⊆ Metric.closedBall c R` representing it as a ball intersection. -/
theorem exists_centers_subset_closedBall (c : E) {R : ℝ} (hR : 0 ≤ R) :
    ∃ C ⊆ Metric.closedBall c R, C.Nonempty ∧
      Metric.closedBall c R = ⋂ z ∈ C, Metric.closedBall z R :=
  ⟨{c}, singleton_subset_iff.2 (Metric.mem_closedBall_self hR), singleton_nonempty c, by simp⟩

/-- Every closed Euclidean ball `Metric.closedBall c R` of positive radius `0 < R` is an
`R`-ball-intersection set. -/
theorem isBallIntersectionSet_closedBall {c : E} {R : ℝ} (hR : 0 < R) :
    IsBallIntersectionSet R (Metric.closedBall c R) :=
  ⟨hR, {c}, singleton_nonempty c, by simp⟩

end ClosedBallCenters

section ClosedBallDiam
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- In any nontrivial real normed space (in particular any nontrivial real inner product space), the
metric diameter of `Metric.closedBall c R` (`0 ≤ R`) is `2 * R`. -/
theorem diam_closedBall_of_nontrivial [Nontrivial E] {c : E} {R : ℝ} (hR : 0 ≤ R) :
    Metric.diam (Metric.closedBall c R) = 2 * R :=
  Metric.diam_closedBall_eq c hR

end ClosedBallDiam

/-! ### Two-dimensional positive and negative benchmark witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section WitnessesFin2

/-- The closed unit disk `Metric.closedBall 0 1` in `EuclideanSpace ℝ (Fin 2)` is `1`-strongly
convex. -/
theorem isStronglyConvexSet_unitClosedBall_fin2 :
    IsStronglyConvexSet 1 (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
  isStronglyConvexSet_closedBall zero_lt_one

/-- The closed unit disk `Metric.closedBall 0 1` in `EuclideanSpace ℝ (Fin 2)` is a
`1`-ball-intersection set. -/
theorem isBallIntersectionSet_unitClosedBall_fin2 :
    IsBallIntersectionSet 1 (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
  isBallIntersectionSet_closedBall zero_lt_one

/-- The closed unit disk `Metric.closedBall 0 1` in `EuclideanSpace ℝ (Fin 2)` is a `1`-smooth
convex set. -/
theorem isSmoothConvexSet_unitClosedBall_fin2 :
    IsSmoothConvexSet 1 (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
  isSmoothConvexSet_closedBall zero_lt_one

/-- The closed unit disk `Metric.closedBall 0 1` in `EuclideanSpace ℝ (Fin 2)` has diameter `2`. -/
theorem diam_unitClosedBall_fin2 :
    Metric.diam (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) = 2 := by
  simpa using diam_closedBall_of_nontrivial (c := (0 : EuclideanSpace ℝ (Fin 2))) zero_le_one

private lemma norm_sq_fin2 (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

private lemma inner_fin2 (x y : EuclideanSpace ℝ (Fin 2)) :
    ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp [mul_comm]

/-- The closed unit square `{x : EuclideanSpace ℝ (Fin 2) | |x 0| ≤ 1 ∧ |x 1| ≤ 1}` is closed. -/
theorem isClosed_unitSquare_fin2 :
    IsClosed {x : EuclideanSpace ℝ (Fin 2) | |x 0| ≤ 1 ∧ |x 1| ≤ 1} := by
  have h0 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ |x 0| :=
    continuous_abs.comp (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0)
  have h1 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ |x 1| :=
    continuous_abs.comp (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1)
  exact (isClosed_le h0 continuous_const).inter (isClosed_le h1 continuous_const)

/-- The closed unit square `{x : EuclideanSpace ℝ (Fin 2) | |x 0| ≤ 1 ∧ |x 1| ≤ 1}` is convex. -/
theorem convex_unitSquare_fin2 :
    Convex ℝ {x : EuclideanSpace ℝ (Fin 2) | |x 0| ≤ 1 ∧ |x 1| ≤ 1} := by
  intro x hx y hy a b ha hb hab
  simp only [Set.mem_ofPred_eq] at hx hy ⊢
  refine ⟨?_, ?_⟩
  · calc
      |(a • x + b • y) 0| = |a * x 0 + b * y 0| := by simp
      _ ≤ |a * x 0| + |b * y 0| := abs_add_le _ _
      _ = a * |x 0| + b * |y 0| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left hx.1 ha)
        (mul_le_mul_of_nonneg_left hy.1 hb)
      _ = 1 := by linarith
  · calc
      |(a • x + b • y) 1| = |a * x 1 + b * y 1| := by simp
      _ ≤ |a * x 1| + |b * y 1| := abs_add_le _ _
      _ = a * |x 1| + b * |y 1| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left hx.2 ha)
        (mul_le_mul_of_nonneg_left hy.2 hb)
      _ = 1 := by linarith

/-- The closed unit square `{x : EuclideanSpace ℝ (Fin 2) | |x 0| ≤ 1 ∧ |x 1| ≤ 1}` is compact. -/
theorem isCompact_unitSquare_fin2 :
    IsCompact {x : EuclideanSpace ℝ (Fin 2) | |x 0| ≤ 1 ∧ |x 1| ≤ 1} := by
  refine Metric.isCompact_of_isClosed_isBounded isClosed_unitSquare_fin2
    ((Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin 2))) (r := 2)).subset
      fun x hx ↦ ?_)
  rw [Metric.mem_closedBall, dist_zero_right]
  have hsq : ‖x‖ ^ 2 ≤ (2 : ℝ) ^ 2 := by
    rw [norm_sq_fin2]
    have h0 : (x 0) ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one (x 0)).2 hx.1
    have h1 : (x 1) ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one (x 1)).2 hx.2
    linarith
  exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).1 hsq

/-- The closed unit square `{x : EuclideanSpace ℝ (Fin 2) | |x 0| ≤ 1 ∧ |x 1| ≤ 1}` is nonempty. -/
theorem nonempty_unitSquare_fin2 :
    {x : EuclideanSpace ℝ (Fin 2) | |x 0| ≤ 1 ∧ |x 1| ≤ 1}.Nonempty :=
  ⟨0, by simp⟩

/-- The closed unit square `{x : EuclideanSpace ℝ (Fin 2) | |x 0| ≤ 1 ∧ |x 1| ≤ 1}` is not
`α`-strongly convex for any `α : ℝ` (flat facets violate outer supporting-ball inclusion at
adjacent corners). -/
theorem not_isStronglyConvexSet_unitSquare_fin2 (α : ℝ) :
    ¬ IsStronglyConvexSet α {x : EuclideanSpace ℝ (Fin 2) | |x 0| ≤ 1 ∧ |x 1| ≤ 1} := by
  intro h
  set Q : Set (EuclideanSpace ℝ (Fin 2)) := {x | |x 0| ≤ 1 ∧ |x 1| ≤ 1}
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  have hxQ : x ∈ Q := by simp [Q, x]
  have hyQ : y ∈ Q := by simp [Q, y]
  have hx_front : x ∈ frontier Q := by
    refine ⟨subset_closure hxQ, fun hx_int ↦ ?_⟩
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hx_int)
    let w : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 + ε / 2, 0]
    have hw_ball : w ∈ Metric.ball x ε := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hsq : ‖w - x‖ ^ 2 = (ε / 2) ^ 2 := by
        rw [norm_sq_fin2]; simp [w, x]
      have hnorm : ‖w - x‖ = ε / 2 := by
        nlinarith [norm_nonneg (w - x), hε, hsq]
      linarith
    have hwQ := hball hw_ball
    have hw0 : |(1 : ℝ) + ε / 2| ≤ 1 := hwQ.1
    rw [abs_of_pos (by linarith)] at hw0
    linarith
  have hx_norm : ‖x‖ = 1 := by
    have hsq : ‖x‖ ^ 2 = 1 := by rw [norm_sq_fin2]; simp [x]
    nlinarith [norm_nonneg x, hsq]
  have hx_cone : x ∈ hilbertNormalCone Q x := by
    rw [mem_hilbertNormalCone_iff_of_convex convex_unitSquare_fin2]
    refine ⟨hxQ, fun z hz ↦ ?_⟩
    rw [inner_fin2]
    have hz0 : z 0 ≤ 1 := (le_abs_self (z 0)).trans hz.1
    simp only [x, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    linarith
  have hy_ball := h.subset_closedBall hx_front hx_cone hx_norm hyQ
  rw [Metric.mem_closedBall, dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) h.pos.le,
    norm_sq_fin2] at hy_ball
  simp only [x, y, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one] at hy_ball
  nlinarith

/-- The closed unit square `{x : EuclideanSpace ℝ (Fin 2) | |x 0| ≤ 1 ∧ |x 1| ≤ 1}` is not a
`β`-smooth convex set for any `β : ℝ` (corners admit tilted outward unit normals whose inscribed
balls protrude outside the square). -/
theorem not_isSmoothConvexSet_unitSquare_fin2 (β : ℝ) :
    ¬ IsSmoothConvexSet β {x : EuclideanSpace ℝ (Fin 2) | |x 0| ≤ 1 ∧ |x 1| ≤ 1} := by
  intro h
  set Q : Set (EuclideanSpace ℝ (Fin 2)) := {x | |x 0| ≤ 1 ∧ |x 1| ≤ 1}
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  let n : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3 / 5, 4 / 5]
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hxQ : x ∈ Q := by simp [Q, x]
  have hx_front : x ∈ frontier Q := by
    refine ⟨subset_closure hxQ, fun hx_int ↦ ?_⟩
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hx_int)
    let w : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 + ε / 2, 1]
    have hw_ball : w ∈ Metric.ball x ε := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hsq : ‖w - x‖ ^ 2 = (ε / 2) ^ 2 := by
        rw [norm_sq_fin2]; simp [w, x]
      have hnorm : ‖w - x‖ = ε / 2 := by
        nlinarith [norm_nonneg (w - x), hε, hsq]
      linarith
    have hwQ := hball hw_ball
    have hw0 : |(1 : ℝ) + ε / 2| ≤ 1 := hwQ.1
    rw [abs_of_pos (by linarith)] at hw0
    linarith
  have hn_norm : ‖n‖ = 1 := by
    have hsq : ‖n‖ ^ 2 = 1 := by rw [norm_sq_fin2]; norm_num [n]
    nlinarith [norm_nonneg n, hsq]
  have hn_cone : n ∈ hilbertNormalCone Q x := by
    rw [mem_hilbertNormalCone_iff_of_convex convex_unitSquare_fin2]
    refine ⟨hxQ, fun z hz ↦ ?_⟩
    rw [inner_fin2]
    have hz0 : z 0 ≤ 1 := (le_abs_self (z 0)).trans hz.1
    have hz1 : z 1 ≤ 1 := (le_abs_self (z 1)).trans hz.2
    simp only [x, n, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    linarith
  let z : EuclideanSpace ℝ (Fin 2) := (x - β • n) + β • e₀
  have he₀_norm : ‖e₀‖ = 1 := by
    have hsq : ‖e₀‖ ^ 2 = 1 := by rw [norm_sq_fin2]; simp [e₀]
    nlinarith [norm_nonneg e₀, hsq]
  have hz_ball : z ∈ Metric.closedBall (x - β • n) β := by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg h.pos.le, he₀_norm, mul_one]
  have hzQ := h.closedBall_subset hx_front hn_cone hn_norm hz_ball
  have hz0_le : |z 0| ≤ 1 := hzQ.1
  have hz0_eq : z 0 = 1 + 2 / 5 * β := by
    simp only [z, x, n, e₀, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero]
    ring
  rw [hz0_eq, abs_of_pos (by linarith [h.pos])] at hz0_le
  linarith [h.pos]

/-- Combined benchmark witness on `EuclideanSpace ℝ (Fin 2)`: the closed unit square `[-1, 1]^2`
is closed, convex, compact, and nonempty, yet is neither `α`-strongly convex for any `α : ℝ` nor
`β`-smooth for any `β : ℝ`. -/
theorem unitSquare_fin2_not_stronglyConvex_or_smooth :
    let Q : Set (EuclideanSpace ℝ (Fin 2)) := {x | |x 0| ≤ 1 ∧ |x 1| ≤ 1}
    IsClosed Q ∧ Convex ℝ Q ∧ IsCompact Q ∧ Q.Nonempty ∧
      (∀ α : ℝ, ¬ IsStronglyConvexSet α Q) ∧ (∀ β : ℝ, ¬ IsSmoothConvexSet β Q) :=
  ⟨isClosed_unitSquare_fin2, convex_unitSquare_fin2, isCompact_unitSquare_fin2,
    nonempty_unitSquare_fin2, not_isStronglyConvexSet_unitSquare_fin2,
    not_isSmoothConvexSet_unitSquare_fin2⟩

end WitnessesFin2

end Optimization
