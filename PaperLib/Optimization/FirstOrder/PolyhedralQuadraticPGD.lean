/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.Convex.PolyhedralErrorBound

import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# R-Linear Convergence of Polyhedral Quadratic Projected Gradient Descent

Global Q-linear objective convergence and R-linear iterate convergence of constant-stepsize
projected gradient descent for self-adjoint positive semidefinite quadratic programs
`x ↦ (1 / 2) * ⟪Q x, x⟫ - ⟪r, x⟫` over convex polyhedra in finite-dimensional real inner product
spaces, proved under standard Lean axioms:

1. **Quadratic objective, projected gradient step, and iterates**:
   `Optimization.polyhedralQuadObj`, `Optimization.polyhedralQuadOptSet`,
   `Optimization.polyhedralQuadProjGradStep`, `Optimization.polyhedralQuadProjGradIter`,
   feasibility preservation, quadratic expansion, and sufficient decrease
   `Optimization.polyhedralQuadObj_step_le` whenever `0 < α` and `α * ‖Q‖ ≤ 2`.
2. **Polyhedral optimal set structure and Hoffman error bound**:
   First-order optimality `Optimization.inner_grad_nonneg_of_mem_polyhedralQuadOptSet`,
   affine-intersection representation and polyhedrality
   `Optimization.isConvexPolyhedron_polyhedralQuadOptSet`, and sublevel quadratic cost-to-go error
   bound `Optimization.exists_polyhedralQuad_sublevel_costToGo_bound`.
3. **Q-linear objective and R-linear iterate convergence**:
   Geometric contraction `Optimization.exists_polyhedralQuad_qlinear_obj` and Cauchy-sequence
   R-linear convergence `Optimization.exists_mem_polyhedralQuadOptSet_rlinear` and
   `Optimization.exists_mem_polyhedralQuadOptSet_tendsto` to a constrained minimizer for every
   stepsize `0 < α` with `α * ‖Q‖ < 2` and every initial point `x₀ : E`.
4. **Stepsize-threshold sharpness**:
   Divergence `Optimization.not_tendsto_quadProjGradIter_of_two_lt_step` on
   `EuclideanSpace ℝ (Fin 2)` for every stepsize `α > 2 / ‖Q‖`.

## Main declarations

- `Optimization.polyhedralQuadObj`, `Optimization.polyhedralQuadOptSet`,
  `Optimization.mem_polyhedralQuadOptSet_iff`,
  `Optimization.polyhedralQuadProjGradStep`, `Optimization.polyhedralQuadProjGradIter`.
- `Optimization.polyhedralQuadProjGradStep_mem`,
  `Optimization.polyhedralQuadProjGradIter_mem_of_mem`,
  `Optimization.polyhedralQuadProjGradIter_mem_of_pos`,
  `Optimization.polyhedralQuadObj_step_le`, `Optimization.polyhedralQuadObj_step_le_self`,
  `Optimization.polyhedralQuadObj_iter_antitone`.
- `Optimization.isClosed_polyhedralQuadOptSet`, `Optimization.convex_polyhedralQuadOptSet`,
  `Optimization.isConvexPolyhedron_polyhedralQuadOptSet`,
  `Optimization.exists_polyhedralQuad_sublevel_costToGo_bound`.
- `Optimization.exists_polyhedralQuad_qlinear_obj`,
  `Optimization.exists_mem_polyhedralQuadOptSet_rlinear`,
  `Optimization.exists_mem_polyhedralQuadOptSet_tendsto`.
- `Optimization.not_tendsto_quadProjGradIter_of_two_lt_step`.

## References

* Z.-Q. Luo and P. Tseng, *On the linear convergence of descent methods for convex essentially
  smooth minimization*, SIAM Journal on Control and Optimization **30** (1992), no. 2, 408–425,
  doi:10.1137/0330025.
* I. Necoara, Yu. Nesterov, and F. Glineur, *Linear convergence of first order methods for
  non-strongly convex optimization*, Mathematical Programming **175** (2019), 69–107,
  doi:10.1007/s10107-018-1232-1.
* A. Beck, *First-Order Methods in Optimization*, SIAM (2017), doi:10.1137/1.9781611974997.
* S. P. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge University Press (2004),
  doi:10.1017/cbo9780511804441.
* M. S. Bazaraa, H. D. Sherali, and C. M. Shetty, *Nonlinear Programming*, John Wiley & Sons
  (2005), doi:10.1002/0471787779.
* Panagiotis D. Grontas, Anastasios Tsiamis, John Lygeros, *Operator Splitting for Convex
  Constrained Markov Decision Processes*, arXiv:2412.14002 (2024) (source licensed under CC BY
  4.0).
-/

public section

noncomputable section

open Filter Metric Set
open scoped RealInnerProductSpace Topology

namespace Optimization

/-! ### Quadratic objective, projected gradient step, and iterates -/

section Definitions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Convex quadratic objective `x ↦ (1 / 2) * ⟪Q x, x⟫ - ⟪r, x⟫`. -/
@[expose]
def polyhedralQuadObj (Q : E →L[ℝ] E) (r x : E) : ℝ :=
  (1 / 2 : ℝ) * ⟪Q x, x⟫ - ⟪r, x⟫

/-- Definitional unfolding of `Optimization.polyhedralQuadObj`. -/
theorem polyhedralQuadObj_def (Q : E →L[ℝ] E) (r x : E) :
    polyhedralQuadObj Q r x = (1 / 2 : ℝ) * ⟪Q x, x⟫ - ⟪r, x⟫ :=
  rfl

/-- Set of constrained minimizers of `Optimization.polyhedralQuadObj Q r` over `P`. -/
@[expose]
def polyhedralQuadOptSet (Q : E →L[ℝ] E) (r : E) (P : Set E) : Set E :=
  {x ∈ P | ∀ y ∈ P, polyhedralQuadObj Q r x ≤ polyhedralQuadObj Q r y}

/-- Definitional unfolding of `Optimization.polyhedralQuadOptSet`. -/
theorem polyhedralQuadOptSet_def (Q : E →L[ℝ] E) (r : E) (P : Set E) :
    polyhedralQuadOptSet Q r P =
      {x ∈ P | ∀ y ∈ P, polyhedralQuadObj Q r x ≤ polyhedralQuadObj Q r y} :=
  rfl

/-- Membership characterization for `Optimization.polyhedralQuadOptSet`. -/
theorem mem_polyhedralQuadOptSet_iff {Q : E →L[ℝ] E} {r : E} {P : Set E} {x : E} :
    x ∈ polyhedralQuadOptSet Q r P ↔
      x ∈ P ∧ ∀ y ∈ P, polyhedralQuadObj Q r x ≤ polyhedralQuadObj Q r y :=
  Iff.rfl

/-- One step `x ↦ Π_P(x - α • (Q x - r))` of projected gradient descent with constant stepsize
`α` for a symmetric positive semidefinite quadratic objective over a nonempty complete convex set
`P`. -/
@[expose]
def polyhedralQuadProjGradStep (Q : E →L[ℝ] E) (r : E) (P : Set E)
    (hne : P.Nonempty) (hcomp : IsComplete P) (hconv : Convex ℝ P) (α : ℝ) (x : E) : E :=
  GameTheory.hilbertProjection P hne hcomp hconv (x - α • (Q x - r))

/-- Definitional unfolding of `Optimization.polyhedralQuadProjGradStep`. -/
theorem polyhedralQuadProjGradStep_def (Q : E →L[ℝ] E) (r : E) (P : Set E)
    (hne : P.Nonempty) (hcomp : IsComplete P) (hconv : Convex ℝ P) (α : ℝ) (x : E) :
    polyhedralQuadProjGradStep Q r P hne hcomp hconv α x =
      GameTheory.hilbertProjection P hne hcomp hconv (x - α • (Q x - r)) :=
  rfl

/-- The `k`-th iterate of quadratic projected gradient descent with constant stepsize `α`
initialized at `x₀`. -/
@[expose]
def polyhedralQuadProjGradIter (Q : E →L[ℝ] E) (r : E) (P : Set E)
    (hne : P.Nonempty) (hcomp : IsComplete P) (hconv : Convex ℝ P) (α : ℝ) (x₀ : E)
    (k : ℕ) : E :=
  (polyhedralQuadProjGradStep Q r P hne hcomp hconv α)^[k] x₀

/-- Zeroth iterate of `Optimization.polyhedralQuadProjGradIter`. -/
@[simp]
theorem polyhedralQuadProjGradIter_zero (Q : E →L[ℝ] E) (r : E) (P : Set E)
    (hne : P.Nonempty) (hcomp : IsComplete P) (hconv : Convex ℝ P) (α : ℝ) (x₀ : E) :
    polyhedralQuadProjGradIter Q r P hne hcomp hconv α x₀ 0 = x₀ :=
  rfl

/-- One-step recurrence for `Optimization.polyhedralQuadProjGradIter`. -/
@[simp]
theorem polyhedralQuadProjGradIter_succ (Q : E →L[ℝ] E) (r : E) (P : Set E)
    (hne : P.Nonempty) (hcomp : IsComplete P) (hconv : Convex ℝ P) (α : ℝ) (x₀ : E) (k : ℕ) :
    polyhedralQuadProjGradIter Q r P hne hcomp hconv α x₀ (k + 1) =
      polyhedralQuadProjGradStep Q r P hne hcomp hconv α
        (polyhedralQuadProjGradIter Q r P hne hcomp hconv α x₀ k) :=
  Function.iterate_succ_apply' _ _ _

end Definitions

/-! ### Quadratic identities, feasibility, and sufficient decrease -/

section DescentAndIdentities

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Second-order Taylor expansion identity for `Optimization.polyhedralQuadObj` when `Q` is
symmetric. -/
theorem polyhedralQuadObj_sub {Q : E →L[ℝ] E} (hQ_symm : ∀ x y : E, ⟪Q x, y⟫ = ⟪x, Q y⟫)
    (r x y : E) :
    polyhedralQuadObj Q r y - polyhedralQuadObj Q r x =
      ⟪Q x - r, y - x⟫ + (1 / 2 : ℝ) * ⟪Q (y - x), y - x⟫ := by
  simp only [polyhedralQuadObj_def, map_sub, inner_sub_left, inner_sub_right]
  have hsym : ⟪Q y, x⟫ = ⟪Q x, y⟫ := by
    rw [hQ_symm y x, real_inner_comm]
  rw [hsym]
  ring

private lemma norm_apply_sq_le_opNorm_mul_inner {Q : E →L[ℝ] E}
    (hQ_symm : ∀ x y : E, ⟪Q x, y⟫ = ⟪x, Q y⟫) (hQ_psd : ∀ x : E, 0 ≤ ⟪Q x, x⟫) (u : E) :
    ‖Q u‖ ^ 2 ≤ ‖Q‖ * ⟪Q u, u⟫ := by
  by_cases hQ0 : ‖Q‖ = 0
  · have hQ_zero : Q = 0 := norm_eq_zero.mp hQ0
    simp [hQ_zero]
  · have hQ_pos : 0 < ‖Q‖ := lt_of_le_of_ne (norm_nonneg Q) (Ne.symm hQ0)
    let t : ℝ := ‖Q‖⁻¹
    have ht_pos : 0 < t := inv_pos.mpr hQ_pos
    have hquad := hQ_psd (u - t • Q u)
    rw [map_sub, map_smul, inner_sub_left, inner_sub_right, inner_sub_right,
      inner_smul_left, inner_smul_right, inner_smul_right, inner_smul_left,
      conj_trivial, hQ_symm (Q u) u, real_inner_self_eq_norm_sq] at hquad
    have hQQ : ⟪Q (Q u), Q u⟫ ≤ ‖Q‖ * ‖Q u‖ ^ 2 := by
      calc ⟪Q (Q u), Q u⟫
          ≤ ‖Q (Q u)‖ * ‖Q u‖ := real_inner_le_norm _ _
        _ ≤ (‖Q‖ * ‖Q u‖) * ‖Q u‖ :=
          mul_le_mul_of_nonneg_right (Q.le_opNorm (Q u)) (norm_nonneg _)
        _ = ‖Q‖ * ‖Q u‖ ^ 2 := by ring
    have hle : ‖Q u‖ ^ 2 * ‖Q‖⁻¹ ≤ ⟪Q u, u⟫ := by
      have hterm : t * (t * ⟪Q (Q u), Q u⟫) ≤ t * (t * (‖Q‖ * ‖Q u‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hQQ ht_pos.le) ht_pos.le
      have hcancel : t * (t * (‖Q‖ * ‖Q u‖ ^ 2)) = ‖Q u‖ ^ 2 * ‖Q‖⁻¹ := by
        dsimp only [t]
        field_simp [hQ0]
      linarith
    have hmul := mul_le_mul_of_nonneg_left hle hQ_pos.le
    have hsimp : ‖Q‖ * (‖Q u‖ ^ 2 * ‖Q‖⁻¹) = ‖Q u‖ ^ 2 := by
      field_simp [hQ0]
    linarith

/-- Every projected gradient step lands in the constraint set `P`. -/
theorem polyhedralQuadProjGradStep_mem (Q : E →L[ℝ] E) (r : E) {P : Set E}
    (hne : P.Nonempty) (hcomp : IsComplete P) (hconv : Convex ℝ P) (α : ℝ) (x : E) :
    polyhedralQuadProjGradStep Q r P hne hcomp hconv α x ∈ P :=
  GameTheory.hilbertProjection_mem P hne hcomp hconv _

/-- If `x₀ ∈ P`, then every iterate of quadratic projected gradient descent remains in `P`. -/
theorem polyhedralQuadProjGradIter_mem_of_mem (Q : E →L[ℝ] E) (r : E) {P : Set E}
    (hne : P.Nonempty) (hcomp : IsComplete P) (hconv : Convex ℝ P) (α : ℝ) {x₀ : E}
    (hx₀ : x₀ ∈ P) (k : ℕ) :
    polyhedralQuadProjGradIter Q r P hne hcomp hconv α x₀ k ∈ P := by
  induction k with
  | zero => exact hx₀
  | succ k _ =>
    rw [polyhedralQuadProjGradIter_succ]
    exact polyhedralQuadProjGradStep_mem Q r hne hcomp hconv α _

/-- Every positive-index iterate of quadratic projected gradient descent belongs to `P`,
regardless of whether the initial point `x₀` lies in `P`. -/
theorem polyhedralQuadProjGradIter_mem_of_pos (Q : E →L[ℝ] E) (r : E) {P : Set E}
    (hne : P.Nonempty) (hcomp : IsComplete P) (hconv : Convex ℝ P) (α : ℝ) (x₀ : E) {k : ℕ}
    (hk : 0 < k) :
    polyhedralQuadProjGradIter Q r P hne hcomp hconv α x₀ k ∈ P := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [polyhedralQuadProjGradIter_succ]
  exact polyhedralQuadProjGradStep_mem Q r hne hcomp hconv α _

/-- **Sufficient decrease lemma for quadratic projected gradient descent.** For any symmetric
`Q : E →L[ℝ] E`, any nonempty complete convex set `P`, any `x ∈ P`, and any stepsize `α > 0`, the
projected gradient step `y = polyhedralQuadProjGradStep Q r P hne hcomp hconv α x` satisfies
`h(y) + (1 / α - ‖Q‖ / 2) * ‖y - x‖ ^ 2 ≤ h(x)`. -/
theorem polyhedralQuadObj_step_le {Q : E →L[ℝ] E} (hQ_symm : ∀ x y : E, ⟪Q x, y⟫ = ⟪x, Q y⟫)
    (r : E) {P : Set E} (hne : P.Nonempty) (hcomp : IsComplete P) (hconv : Convex ℝ P)
    {α : ℝ} (hα : 0 < α) {x : E} (hx : x ∈ P) :
    polyhedralQuadObj Q r
        (polyhedralQuadProjGradStep Q r P hne hcomp hconv α x) +
      (1 / α - ‖Q‖ / 2) *
        ‖polyhedralQuadProjGradStep Q r P hne hcomp hconv α x - x‖ ^ 2 ≤
      polyhedralQuadObj Q r x := by
  let y := polyhedralQuadProjGradStep Q r P hne hcomp hconv α x
  let g := Q x - r
  have hvi : ⟪(x - α • g) - y, x - y⟫ ≤ 0 :=
    GameTheory.inner_hilbertProjection_le_zero hne hcomp hconv (x - α • g) hx
  have hvi_expand : ‖y - x‖ ^ 2 + α * ⟪g, y - x⟫ ≤ 0 := by
    have h1 : (x - α • g) - y = -(y - x) - α • g := by abel
    have h2 : x - y = -(y - x) := by abel
    rw [h1, h2, inner_sub_left, inner_neg_left, inner_neg_right, neg_neg,
      inner_smul_left, inner_neg_right, real_inner_self_eq_norm_sq] at hvi
    simp only [conj_trivial] at hvi
    linarith
  have hgrad_le : ⟪g, y - x⟫ ≤ -(1 / α) * ‖y - x‖ ^ 2 := by
    have hmul : α * ⟪g, y - x⟫ ≤ α * (-(1 / α) * ‖y - x‖ ^ 2) := by
      have hcancel : α * (-(1 / α) * ‖y - x‖ ^ 2) = -‖y - x‖ ^ 2 := by
        field_simp [hα.ne']
      linarith
    exact le_of_mul_le_mul_left hmul hα
  have hquad_op : ⟪Q (y - x), y - x⟫ ≤ ‖Q‖ * ‖y - x‖ ^ 2 := by
    calc ⟪Q (y - x), y - x⟫
        ≤ ‖Q (y - x)‖ * ‖y - x‖ := real_inner_le_norm _ _
      _ ≤ (‖Q‖ * ‖y - x‖) * ‖y - x‖ :=
        mul_le_mul_of_nonneg_right (Q.le_opNorm (y - x)) (norm_nonneg _)
      _ = ‖Q‖ * ‖y - x‖ ^ 2 := by ring
  have hexp := polyhedralQuadObj_sub hQ_symm r x y
  change polyhedralQuadObj Q r y + (1 / α - ‖Q‖ / 2) * ‖y - x‖ ^ 2 ≤ polyhedralQuadObj Q r x
  linarith

/-- Monotone objective decrease of a single quadratic projected gradient step when `0 < α` and
`α * ‖Q‖ ≤ 2`. -/
theorem polyhedralQuadObj_step_le_self {Q : E →L[ℝ] E} (hQ_symm : ∀ x y : E, ⟪Q x, y⟫ = ⟪x, Q y⟫)
    (r : E) {P : Set E} (hne : P.Nonempty) (hcomp : IsComplete P) (hconv : Convex ℝ P)
    {α : ℝ} (hα_pos : 0 < α) (hα_le : α * ‖Q‖ ≤ 2) {x : E} (hx : x ∈ P) :
    polyhedralQuadObj Q r (polyhedralQuadProjGradStep Q r P hne hcomp hconv α x) ≤
      polyhedralQuadObj Q r x := by
  have hdec := polyhedralQuadObj_step_le hQ_symm r hne hcomp hconv hα_pos hx
  have hcoef : 0 ≤ 1 / α - ‖Q‖ / 2 := by
    have hmul : 0 ≤ α * (1 / α - ‖Q‖ / 2) := by
      have hcancel : α * (1 / α - ‖Q‖ / 2) = (2 - α * ‖Q‖) / 2 := by
        field_simp [hα_pos.ne']
      linarith
    exact nonneg_of_mul_nonneg_right hmul hα_pos
  have hterm :
      0 ≤ (1 / α - ‖Q‖ / 2) * ‖polyhedralQuadProjGradStep Q r P hne hcomp hconv α x - x‖ ^ 2 :=
    mul_nonneg hcoef (sq_nonneg _)
  linarith

/-- Monotone non-increase of `k ↦ polyhedralQuadObj Q r (x k)` along projected gradient
iterates whenever `x₀ ∈ P`, `0 < α`, and `α * ‖Q‖ ≤ 2`. -/
theorem polyhedralQuadObj_iter_antitone {Q : E →L[ℝ] E} (hQ_symm : ∀ x y : E, ⟪Q x, y⟫ = ⟪x, Q y⟫)
    (r : E) {P : Set E} (hne : P.Nonempty) (hcomp : IsComplete P) (hconv : Convex ℝ P)
    {α : ℝ} (hα_pos : 0 < α) (hα_le : α * ‖Q‖ ≤ 2) {x₀ : E} (hx₀ : x₀ ∈ P) :
    Antitone (fun k ↦ polyhedralQuadObj Q r
      (polyhedralQuadProjGradIter Q r P hne hcomp hconv α x₀ k)) := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  rw [polyhedralQuadProjGradIter_succ]
  exact polyhedralQuadObj_step_le_self hQ_symm r hne hcomp hconv hα_pos hα_le
    (polyhedralQuadProjGradIter_mem_of_mem Q r hne hcomp hconv α hx₀ k)

end DescentAndIdentities

/-! ### Optimal set characterization, polyhedrality, and Hoffman error bound -/

section OptimalSetAndErrorBound

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- First-order variational inequality at any constrained minimizer of `polyhedralQuadObj Q r`
over a convex set `P`: `0 ≤ ⟪Q xStar - r, y - xStar⟫` for all `y ∈ P`. -/
theorem inner_grad_nonneg_of_mem_polyhedralQuadOptSet {Q : E →L[ℝ] E}
    (hQ_symm : ∀ x y : E, ⟪Q x, y⟫ = ⟪x, Q y⟫) (r : E) {P : Set E} (hP : Convex ℝ P)
    {xStar : E} (hxStar : xStar ∈ polyhedralQuadOptSet Q r P) {y : E} (hy : y ∈ P) :
    0 ≤ ⟪Q xStar - r, y - xStar⟫ := by
  let t : ℕ → ℝ := fun n ↦ (1 : ℝ) / (n + 2)
  have ht_pos : ∀ n : ℕ, 0 < t n := fun n ↦ by dsimp only [t]; positivity
  have hle : ∀ n : ℕ,
      0 ≤ ⟪Q xStar - r, y - xStar⟫ + (t n / 2) * ⟪Q (y - xStar), y - xStar⟫ := by
    intro n
    have htn_pos := ht_pos n
    have htn_lt : t n < 1 := by
      dsimp only [t]
      rw [div_lt_one (by positivity)]
      linarith
    let z : E := (1 - t n) • xStar + t n • y
    have hzP : z ∈ P := hP hxStar.1 hy (by linarith) htn_pos.le (by ring)
    have hz_sub : z - xStar = t n • (y - xStar) := by
      dsimp only [z]; module
    have hdiff : 0 ≤ polyhedralQuadObj Q r z - polyhedralQuadObj Q r xStar :=
      sub_nonneg.mpr (hxStar.2 z hzP)
    rw [polyhedralQuadObj_sub hQ_symm r xStar z, hz_sub, map_smul, inner_smul_left,
      inner_smul_right, inner_smul_right, conj_trivial] at hdiff
    have hmul : 0 ≤ t n * (⟪Q xStar - r, y - xStar⟫ +
        (t n / 2) * ⟪Q (y - xStar), y - xStar⟫) := by
      linarith
    exact nonneg_of_mul_nonneg_right hmul htn_pos
  have ht_lim : Tendsto t atTop (nhds 0) := by
    dsimp only [t]
    exact tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hrhs_lim :
      Tendsto (fun n : ℕ ↦ ⟪Q xStar - r, y - xStar⟫ + (t n / 2) * ⟪Q (y - xStar), y - xStar⟫)
        atTop (nhds (⟪Q xStar - r, y - xStar⟫ + (0 / 2) * ⟪Q (y - xStar), y - xStar⟫)) :=
    tendsto_const_nhds.add ((ht_lim.div_const 2).mul_const _)
  have hzero : ⟪Q xStar - r, y - xStar⟫ + (0 / 2) * ⟪Q (y - xStar), y - xStar⟫ =
      ⟪Q xStar - r, y - xStar⟫ := by ring
  rw [hzero] at hrhs_lim
  exact ge_of_tendsto hrhs_lim (Eventually.of_forall hle)

/-- Every point `x` in the constrained quadratic optimal set `polyhedralQuadOptSet Q r P` has the
same image `Q x = Q xStar` and linear value `⟪Q xStar - r, x⟫ = ⟪Q xStar - r, xStar⟫`. -/
theorem eq_of_mem_polyhedralQuadOptSet {Q : E →L[ℝ] E}
    (hQ_symm : ∀ x y : E, ⟪Q x, y⟫ = ⟪x, Q y⟫) (hQ_psd : ∀ x : E, 0 ≤ ⟪Q x, x⟫)
    (r : E) {P : Set E} (hP : Convex ℝ P) {xStar x : E}
    (hxStar : xStar ∈ polyhedralQuadOptSet Q r P)
    (hx : x ∈ polyhedralQuadOptSet Q r P) :
    Q x = Q xStar ∧ ⟪Q xStar - r, x⟫ = ⟪Q xStar - r, xStar⟫ := by
  have hobj_eq : polyhedralQuadObj Q r x - polyhedralQuadObj Q r xStar = 0 :=
    le_antisymm (sub_nonpos.mpr (hx.2 xStar hxStar.1)) (sub_nonneg.mpr (hxStar.2 x hx.1))
  rw [polyhedralQuadObj_sub hQ_symm r xStar x] at hobj_eq
  have hlin_nn : 0 ≤ ⟪Q xStar - r, x - xStar⟫ :=
    inner_grad_nonneg_of_mem_polyhedralQuadOptSet hQ_symm r hP hxStar hx.1
  have hquad_nn : 0 ≤ ⟪Q (x - xStar), x - xStar⟫ := hQ_psd (x - xStar)
  have hlin_zero : ⟪Q xStar - r, x - xStar⟫ = 0 := by linarith
  have hquad_zero : ⟪Q (x - xStar), x - xStar⟫ = 0 := by linarith
  have hQ_zero : Q (x - xStar) = 0 := by
    have hsq := norm_apply_sq_le_opNorm_mul_inner hQ_symm hQ_psd (x - xStar)
    rw [hquad_zero, mul_zero] at hsq
    have hn : ‖Q (x - xStar)‖ ≤ 0 := le_of_sq_le_sq (by simpa using hsq) le_rfl
    exact norm_eq_zero.mp (le_antisymm hn (norm_nonneg _))
  rw [map_sub, sub_eq_zero] at hQ_zero
  rw [inner_sub_right, sub_eq_zero] at hlin_zero
  exact ⟨hQ_zero, hlin_zero⟩

/-- Affine-intersection characterization of `Optimization.polyhedralQuadOptSet` around any
optimal point `xStar`. -/
theorem polyhedralQuadOptSet_eq_inter_affine {Q : E →L[ℝ] E}
    (hQ_symm : ∀ x y : E, ⟪Q x, y⟫ = ⟪x, Q y⟫) (hQ_psd : ∀ x : E, 0 ≤ ⟪Q x, x⟫)
    (r : E) {P : Set E} (hP : Convex ℝ P) {xStar : E}
    (hxStar : xStar ∈ polyhedralQuadOptSet Q r P) :
    polyhedralQuadOptSet Q r P =
      {x ∈ P | Q x = Q xStar ∧ ⟪Q xStar - r, x⟫ = ⟪Q xStar - r, xStar⟫} := by
  ext x
  refine ⟨fun hx ↦ ⟨hx.1, eq_of_mem_polyhedralQuadOptSet hQ_symm hQ_psd r hP hxStar hx⟩, ?_⟩
  rintro ⟨hxP, hQ_eq, hlin_eq⟩
  refine ⟨hxP, fun y hyP ↦ ?_⟩
  have hsub : polyhedralQuadObj Q r x - polyhedralQuadObj Q r xStar = 0 := by
    rw [polyhedralQuadObj_sub hQ_symm r xStar x, inner_sub_right, hlin_eq, sub_self,
      map_sub, hQ_eq, sub_self, inner_zero_left, mul_zero, add_zero]
  have hle := hxStar.2 y hyP
  linarith

/-- Closedness of `Optimization.polyhedralQuadOptSet` when `P` is closed. -/
theorem isClosed_polyhedralQuadOptSet (Q : E →L[ℝ] E) (r : E) {P : Set E}
    (hP : IsClosed P) : IsClosed (polyhedralQuadOptSet Q r P) := by
  have heq : polyhedralQuadOptSet Q r P =
      P ∩ ⋂ y ∈ P, {x : E | polyhedralQuadObj Q r x ≤ polyhedralQuadObj Q r y} := by
    ext x
    simp [polyhedralQuadOptSet_def]
  rw [heq]
  refine hP.inter (isClosed_biInter fun y _ ↦ isClosed_le ?_ continuous_const)
  exact (continuous_const.mul (Q.continuous.inner continuous_id)).sub
    (continuous_const.inner continuous_id)

/-- Convexity of `Optimization.polyhedralQuadOptSet` when `Q` is symmetric and positive
semidefinite and `P` is convex. -/
theorem convex_polyhedralQuadOptSet {Q : E →L[ℝ] E}
    (hQ_symm : ∀ x y : E, ⟪Q x, y⟫ = ⟪x, Q y⟫) (hQ_psd : ∀ x : E, 0 ≤ ⟪Q x, x⟫)
    (r : E) {P : Set E} (hP : Convex ℝ P) : Convex ℝ (polyhedralQuadOptSet Q r P) := by
  by_cases hne : (polyhedralQuadOptSet Q r P).Nonempty
  · obtain ⟨xStar, hxStar⟩ := hne
    rw [polyhedralQuadOptSet_eq_inter_affine hQ_symm hQ_psd r hP hxStar]
    intro x hx y hy a b ha hb hab
    rcases hx with ⟨hxP, hQx, hrx⟩
    rcases hy with ⟨hyP, hQy, hry⟩
    refine ⟨hP hxP hyP ha hb hab, ?_, ?_⟩
    · rw [map_add, map_smul, map_smul, hQx, hQy, ← add_smul, hab, one_smul]
    · rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hrx, hry]
      calc a * ⟪Q xStar - r, xStar⟫ + b * ⟪Q xStar - r, xStar⟫
          = (a + b) * ⟪Q xStar - r, xStar⟫ := by ring
        _ = ⟪Q xStar - r, xStar⟫ := by rw [hab, one_mul]
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]
    exact convex_empty

variable [FiniteDimensional ℝ E]

private noncomputable def quadOptAffineMap (Q : E →L[ℝ] E) (r xStar : E) :
    E →L[ℝ] EuclideanSpace ℝ (Unit ⊕ Fin (Module.finrank ℝ E)) :=
  let b := stdOrthonormalBasis ℝ E
  let L : E →ₗ[ℝ] EuclideanSpace ℝ (Unit ⊕ Fin (Module.finrank ℝ E)) :=
    { toFun := fun x ↦
        WithLp.toLp 2 (Sum.elim (fun _ : Unit ↦ ⟪Q xStar - r, x⟫) (fun i ↦ (b.repr (Q x)).ofLp i))
      map_add' := fun x y ↦ by
        ext idx
        rcases idx with ⟨⟩ | i <;> simp [inner_add_right, map_add]
      map_smul' := fun c x ↦ by
        ext idx
        rcases idx with ⟨⟩ | i <;> simp [real_inner_smul_right, map_smul] }
  L.toContinuousLinearMap

private lemma quadOptAffineMap_eq_iff (Q : E →L[ℝ] E) (r xStar x : E) :
    quadOptAffineMap Q r xStar x = quadOptAffineMap Q r xStar xStar ↔
      Q x = Q xStar ∧ ⟪Q xStar - r, x⟫ = ⟪Q xStar - r, xStar⟫ := by
  let b := stdOrthonormalBasis ℝ E
  constructor
  · intro h
    have h0 : (quadOptAffineMap Q r xStar x).ofLp (Sum.inl ()) =
        (quadOptAffineMap Q r xStar xStar).ofLp (Sum.inl ()) :=
      congrArg (fun z ↦ z.ofLp (Sum.inl ())) h
    simp only [quadOptAffineMap, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
      AddHom.coe_mk, WithLp.ofLp_toLp, Sum.elim_inl] at h0
    have h1 : b.repr (Q x) = b.repr (Q xStar) := by
      ext i
      have hi := congrArg (fun z ↦ z.ofLp (Sum.inr i)) h
      simpa only [quadOptAffineMap, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
        AddHom.coe_mk, WithLp.ofLp_toLp, Sum.elim_inr] using hi
    exact ⟨b.repr.injective h1, h0⟩
  · rintro ⟨hQ, hlin⟩
    ext idx
    rcases idx with ⟨⟩ | i
    · simp only [quadOptAffineMap, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
        AddHom.coe_mk, WithLp.ofLp_toLp, Sum.elim_inl]
      exact hlin
    · simp only [quadOptAffineMap, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
        AddHom.coe_mk, WithLp.ofLp_toLp, Sum.elim_inr, hQ]

private lemma norm_quadOptAffineMap_sub_le (Q : E →L[ℝ] E) (r xStar y xOpt : E) :
    ‖quadOptAffineMap Q r xStar y - quadOptAffineMap Q r xStar xOpt‖ ≤
      ‖Q (y - xOpt)‖ + |⟪Q xStar - r, y - xOpt⟫| := by
  let b := stdOrthonormalBasis ℝ E
  let u := y - xOpt
  rw [← map_sub]
  have hnorm_sq :
      ‖quadOptAffineMap Q r xStar u‖ ^ 2 = ⟪Q xStar - r, u⟫ ^ 2 + ‖Q u‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton]
    simp only [quadOptAffineMap, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
      AddHom.coe_mk, WithLp.ofLp_toLp, Sum.elim_inl, Sum.elim_inr, Real.norm_eq_abs, sq_abs]
    have hb_norm :
        ∑ i : Fin (Module.finrank ℝ E), ((b.repr (Q u)).ofLp i) ^ 2 = ‖Q u‖ ^ 2 := by
      have h1 : ‖b.repr (Q u)‖ ^ 2 =
          ∑ i : Fin (Module.finrank ℝ E), ‖(b.repr (Q u)).ofLp i‖ ^ 2 :=
        EuclideanSpace.norm_sq_eq (b.repr (Q u))
      simp only [Real.norm_eq_abs, sq_abs] at h1
      rw [← h1, b.repr.norm_map]
    rw [hb_norm, add_comm]
  have hsq : ‖quadOptAffineMap Q r xStar u‖ ^ 2 ≤ (‖Q u‖ + |⟪Q xStar - r, u⟫|) ^ 2 := by
    rw [hnorm_sq, ← sq_abs ⟪Q xStar - r, u⟫]
    nlinarith [norm_nonneg (Q u), abs_nonneg ⟪Q xStar - r, u⟫]
  exact le_of_sq_le_sq hsq (by positivity)

/-- **Polyhedrality of the constrained quadratic optimal set.** If `P` is a convex polyhedron and
`Q` is symmetric and positive semidefinite, then `polyhedralQuadOptSet Q r P` is a convex
polyhedron. -/
theorem isConvexPolyhedron_polyhedralQuadOptSet {Q : E →L[ℝ] E}
    (hQ_symm : ∀ x y : E, ⟪Q x, y⟫ = ⟪x, Q y⟫) (hQ_psd : ∀ x : E, 0 ≤ ⟪Q x, x⟫)
    (r : E) {P : Set E} (hP : TauCeti.IsConvexPolyhedron P) :
    TauCeti.IsConvexPolyhedron (polyhedralQuadOptSet Q r P) := by
  by_cases hne : (polyhedralQuadOptSet Q r P).Nonempty
  · obtain ⟨xStar, hxStar⟩ := hne
    have heq : polyhedralQuadOptSet Q r P =
        {x ∈ P | quadOptAffineMap Q r xStar x = quadOptAffineMap Q r xStar xStar} := by
      rw [polyhedralQuadOptSet_eq_inter_affine hQ_symm hQ_psd r hP.convex hxStar]
      ext x
      simp only [Set.mem_ofPred_eq, quadOptAffineMap_eq_iff]
    rw [heq]
    exact TauCeti.isConvexPolyhedron_inter_affine hP (quadOptAffineMap Q r xStar)
      (quadOptAffineMap Q r xStar xStar)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]
    exact TauCeti.isConvexPolyhedron_empty

private lemma sqrt_mul_le_half {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a * b) ≤ (a + b) / 2 := by
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  nlinarith [sq_nonneg (a - b)]

/-- **Sublevel quadratic cost-to-go bound for polyhedral quadratic projected gradient descent.**
Suppose `P` is a convex polyhedron, `Q` is symmetric and positive semidefinite,
`xStar ∈ polyhedralQuadOptSet Q r P`, `α > 0`, and `M₀ > 0`. Then there exists a constant `C > 0`
such that for every `x ∈ P` with `h(x) - h(xStar) ≤ M₀`, letting
`y = polyhedralQuadProjGradStep Q r P hne hcomp hconv α x`, one has
`h(y) - h(xStar) ≤ C * ‖x - y‖ ^ 2`. -/
theorem exists_polyhedralQuad_sublevel_costToGo_bound {Q : E →L[ℝ] E}
    (hQ_symm : ∀ x y : E, ⟪Q x, y⟫ = ⟪x, Q y⟫) (hQ_psd : ∀ x : E, 0 ≤ ⟪Q x, x⟫)
    (r : E) {P : Set E} (hP : TauCeti.IsConvexPolyhedron P) (hne : P.Nonempty)
    (hcomp : IsComplete P) (hconv : Convex ℝ P) {xStar : E}
    (hxStar : xStar ∈ polyhedralQuadOptSet Q r P) {α : ℝ} (hα : 0 < α)
    {M₀ : ℝ} (hM₀ : 0 < M₀) :
    ∃ C > 0, ∀ x ∈ P,
      polyhedralQuadObj Q r x - polyhedralQuadObj Q r xStar ≤ M₀ →
      let y := polyhedralQuadProjGradStep Q r P hne hcomp hconv α x
      polyhedralQuadObj Q r y - polyhedralQuadObj Q r xStar ≤ C * ‖x - y‖ ^ 2 := by
  let M := quadOptAffineMap Q r xStar
  have hS_eq : polyhedralQuadOptSet Q r P = {x ∈ P | M x = M xStar} := by
    rw [polyhedralQuadOptSet_eq_inter_affine hQ_symm hQ_psd r hconv hxStar]
    ext x
    simp only [Set.mem_ofPred_eq, M, quadOptAffineMap_eq_iff]
  have hSne : ({x ∈ P | M x = M xStar}).Nonempty := ⟨xStar, hxStar.1, rfl⟩
  obtain ⟨c₁, hc₁_pos, hc₁⟩ := TauCeti.exists_hoffman_bound_inter_affine hP M (M xStar) hSne
  have hS_poly := TauCeti.isConvexPolyhedron_inter_affine hP M (M xStar)
  let A : ℝ := 1 / α + ‖Q‖
  have hA_pos : 0 < A := by positivity
  let δ₀ : ℝ := 1 / (4 * c₁ * A)
  have hδ₀_pos : 0 < δ₀ := by positivity
  let C_loc : ℝ := (16 / 5 : ℝ) * c₁ ^ 2 * ‖Q‖ * A ^ 2
  let C : ℝ := max C_loc (M₀ / δ₀ ^ 2 + ‖Q‖ / 2)
  have hC_pos : 0 < C := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  refine ⟨C, hC_pos, fun x hxP hxM₀ ↦ ?_⟩
  dsimp only
  let y := polyhedralQuadProjGradStep Q r P hne hcomp hconv α x
  have hyP : y ∈ P := polyhedralQuadProjGradStep_mem Q r hne hcomp hconv α x
  by_cases hs : ‖x - y‖ ≤ δ₀
  · let xOpt := GameTheory.hilbertProjection {z ∈ P | M z = M xStar} hSne
      hS_poly.isClosed.isComplete hS_poly.convex y
    have hxOpt_S : xOpt ∈ {z ∈ P | M z = M xStar} :=
      GameTheory.hilbertProjection_mem {z ∈ P | M z = M xStar} hSne
        hS_poly.isClosed.isComplete hS_poly.convex y
    have hxOpt_opt : xOpt ∈ polyhedralQuadOptSet Q r P := by
      rw [hS_eq]; exact hxOpt_S
    have hQxOpt : Q xOpt = Q xStar := (quadOptAffineMap_eq_iff Q r xStar xOpt).mp hxOpt_S.2 |>.1
    have hobjOpt : polyhedralQuadObj Q r xOpt = polyhedralQuadObj Q r xStar :=
      le_antisymm (hxOpt_opt.2 xStar hxStar.1) (hxStar.2 xOpt hxOpt_S.1)
    let ℓ : ℝ := ⟪Q xStar - r, y - xOpt⟫
    let q : ℝ := ⟪Q (y - xOpt), y - xOpt⟫
    have hℓ_nn : 0 ≤ ℓ := by
      have h1 := inner_grad_nonneg_of_mem_polyhedralQuadOptSet hQ_symm r hconv hxOpt_opt hyP
      have hgrad_eq : Q xOpt - r = Q xStar - r := by rw [hQxOpt]
      rwa [hgrad_eq] at h1
    have hq_nn : 0 ≤ q := hQ_psd (y - xOpt)
    have hsum_le : ℓ + q ≤ A * ‖x - y‖ * ‖y - xOpt‖ := by
      have hvi : ⟪(x - α • (Q x - r)) - y, xOpt - y⟫ ≤ 0 :=
        GameTheory.inner_hilbertProjection_le_zero hne hcomp hconv
          (x - α • (Q x - r)) hxOpt_S.1
      have hgrad_vi : ⟪Q x - r, y - xOpt⟫ ≤ (1 / α) * ‖x - y‖ * ‖y - xOpt‖ := by
        have h1 : (x - α • (Q x - r)) - y = (x - y) - α • (Q x - r) := by abel
        have h2 : xOpt - y = -(y - xOpt) := by abel
        rw [h1, h2, inner_neg_right, inner_sub_left, inner_smul_left, conj_trivial] at hvi
        have hcs : ⟪x - y, y - xOpt⟫ ≤ ‖x - y‖ * ‖y - xOpt‖ := real_inner_le_norm _ _
        have hα_mul : α * ⟪Q x - r, y - xOpt⟫ ≤ α * ((1 / α) * ‖x - y‖ * ‖y - xOpt‖) := by
          have hcancel : α * ((1 / α) * ‖x - y‖ * ‖y - xOpt‖) = ‖x - y‖ * ‖y - xOpt‖ := by
            field_simp [hα.ne']
          linarith
        exact le_of_mul_le_mul_left hα_mul hα
      have hid : ℓ + q = ⟪Q x - r, y - xOpt⟫ - ⟪Q (x - y), y - xOpt⟫ := by
        dsimp only [ℓ, q]
        rw [← hQxOpt, ← inner_add_left,
          show (Q xOpt - r) + Q (y - xOpt) = (Q x - r) - Q (x - y) by
            simp only [map_sub]; abel,
          inner_sub_left]
      have hQxy : -⟪Q (x - y), y - xOpt⟫ ≤ ‖Q‖ * ‖x - y‖ * ‖y - xOpt‖ := by
        have hcs : ‖⟪Q (x - y), y - xOpt⟫‖ ≤ ‖Q (x - y)‖ * ‖y - xOpt‖ := norm_inner_le_norm _ _
        have hneg : -⟪Q (x - y), y - xOpt⟫ ≤ ‖⟪Q (x - y), y - xOpt⟫‖ :=
          neg_le_abs ⟪Q (x - y), y - xOpt⟫
        have hop : ‖Q (x - y)‖ * ‖y - xOpt‖ ≤ (‖Q‖ * ‖x - y‖) * ‖y - xOpt‖ :=
          mul_le_mul_of_nonneg_right (Q.le_opNorm (x - y)) (norm_nonneg _)
        linarith
      dsimp only [A]
      linarith
    have hhoff : ‖y - xOpt‖ ≤ c₁ * (Real.sqrt (‖Q‖ * q) + ℓ) := by
      have h1 := hc₁ y hyP
      have hM_eq : M y - M xStar = M y - M xOpt := by rw [hxOpt_S.2]
      have h2 : ‖M y - M xOpt‖ ≤ ‖Q (y - xOpt)‖ + ℓ := by
        have hnorm := norm_quadOptAffineMap_sub_le Q r xStar y xOpt
        rwa [abs_of_nonneg hℓ_nn] at hnorm
      have h3 : ‖Q (y - xOpt)‖ ≤ Real.sqrt (‖Q‖ * q) := by
        refine Real.le_sqrt_of_sq_le ?_
        exact norm_apply_sq_le_opNorm_mul_inner hQ_symm hQ_psd (y - xOpt)
      calc ‖y - xOpt‖ ≤ c₁ * ‖M y - M xStar‖ := h1
        _ = c₁ * ‖M y - M xOpt‖ := by rw [hM_eq]
        _ ≤ c₁ * (‖Q (y - xOpt)‖ + ℓ) := mul_le_mul_of_nonneg_left h2 hc₁_pos.le
        _ ≤ c₁ * (Real.sqrt (‖Q‖ * q) + ℓ) := mul_le_mul_of_nonneg_left (by linarith) hc₁_pos.le
    have hsqrt_bound :
        c₁ * Real.sqrt (‖Q‖ * q) ≤ 2 * c₁ ^ 2 * ‖Q‖ * A * ‖x - y‖ + ‖y - xOpt‖ / 8 := by
      let u : ℝ := 4 * c₁ * ‖Q‖ * A * ‖x - y‖
      let v : ℝ := ‖y - xOpt‖ / (4 * c₁)
      have hu : 0 ≤ u := by positivity
      have hv : 0 ≤ v := by positivity
      have hprod : ‖Q‖ * q ≤ u * v := by
        have hq_le : q ≤ A * ‖x - y‖ * ‖y - xOpt‖ := by linarith
        have hmul : ‖Q‖ * q ≤ ‖Q‖ * (A * ‖x - y‖ * ‖y - xOpt‖) :=
          mul_le_mul_of_nonneg_left hq_le (norm_nonneg Q)
        have heq : u * v = ‖Q‖ * (A * ‖x - y‖ * ‖y - xOpt‖) := by
          dsimp only [u, v]
          field_simp [hc₁_pos.ne']
        linarith
      have hamgm := (Real.sqrt_le_sqrt hprod).trans (sqrt_mul_le_half hu hv)
      have hmul := mul_le_mul_of_nonneg_left hamgm hc₁_pos.le
      have hsimp : c₁ * ((u + v) / 2) = 2 * c₁ ^ 2 * ‖Q‖ * A * ‖x - y‖ + ‖y - xOpt‖ / 8 := by
        dsimp only [u, v]
        field_simp [hc₁_pos.ne']
        ring
      linarith
    have hℓ_bound : c₁ * ℓ ≤ ‖y - xOpt‖ / 4 := by
      have h1 : c₁ * ℓ ≤ c₁ * (A * ‖x - y‖ * ‖y - xOpt‖) :=
        mul_le_mul_of_nonneg_left (by linarith) hc₁_pos.le
      have h2 : c₁ * A * ‖x - y‖ ≤ 1 / 4 := by
        have hmul := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ c₁ * A)
        have hcancel : (c₁ * A) * δ₀ = 1 / 4 := by
          dsimp only [δ₀]
          field_simp [hc₁_pos.ne', hA_pos.ne']
        linarith
      have h3 : (c₁ * A * ‖x - y‖) * ‖y - xOpt‖ ≤ (1 / 4 : ℝ) * ‖y - xOpt‖ :=
        mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
      linarith
    have hd_bound : ‖y - xOpt‖ ≤ (16 / 5 : ℝ) * c₁ ^ 2 * ‖Q‖ * A * ‖x - y‖ := by
      linarith
    have hobj_y : polyhedralQuadObj Q r y - polyhedralQuadObj Q r xStar = ℓ + (1 / 2 : ℝ) * q := by
      rw [← hobjOpt, polyhedralQuadObj_sub hQ_symm r xOpt y, hQxOpt]
    have hloc : polyhedralQuadObj Q r y - polyhedralQuadObj Q r xStar ≤ C_loc * ‖x - y‖ ^ 2 := by
      have h1 : polyhedralQuadObj Q r y - polyhedralQuadObj Q r xStar ≤ ℓ + q := by linarith
      have h2 : A * ‖x - y‖ * ‖y - xOpt‖ ≤
          A * ‖x - y‖ * ((16 / 5 : ℝ) * c₁ ^ 2 * ‖Q‖ * A * ‖x - y‖) :=
        mul_le_mul_of_nonneg_left hd_bound (by positivity)
      have heq : A * ‖x - y‖ * ((16 / 5 : ℝ) * c₁ ^ 2 * ‖Q‖ * A * ‖x - y‖) =
          C_loc * ‖x - y‖ ^ 2 := by
        dsimp only [C_loc]; ring
      linarith
    exact hloc.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
  · push Not at hs
    have hdec := polyhedralQuadObj_step_le hQ_symm r hne hcomp hconv hα hxP
    have hxy_norm : ‖y - x‖ = ‖x - y‖ := norm_sub_rev y x
    have hsub_y : polyhedralQuadObj Q r y ≤
        polyhedralQuadObj Q r x + (‖Q‖ / 2) * ‖x - y‖ ^ 2 := by
      have hinv_nn : 0 ≤ (1 / α) * ‖x - y‖ ^ 2 := by positivity
      have hrew : (1 / α - ‖Q‖ / 2) * ‖y - x‖ ^ 2 =
          (1 / α) * ‖y - x‖ ^ 2 - (‖Q‖ / 2) * ‖y - x‖ ^ 2 := by ring
      change polyhedralQuadObj Q r y + (1 / α - ‖Q‖ / 2) * ‖y - x‖ ^ 2 ≤
        polyhedralQuadObj Q r x at hdec
      rw [hrew, hxy_norm] at hdec
      linarith
    have hsq_ge : δ₀ ^ 2 ≤ ‖x - y‖ ^ 2 := by
      exact pow_le_pow_left₀ hδ₀_pos.le hs.le 2
    have hM_bound : M₀ ≤ (M₀ / δ₀ ^ 2) * ‖x - y‖ ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hsq_ge (by positivity : 0 ≤ M₀ / δ₀ ^ 2)
      have hcancel : (M₀ / δ₀ ^ 2) * δ₀ ^ 2 = M₀ := by field_simp [hδ₀_pos.ne']
      linarith
    have hbound : polyhedralQuadObj Q r y - polyhedralQuadObj Q r xStar ≤
        (M₀ / δ₀ ^ 2 + ‖Q‖ / 2) * ‖x - y‖ ^ 2 := by
      linarith
    exact hbound.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))

end OptimalSetAndErrorBound

/-! ### Q-linear objective and R-linear iterate convergence -/

section LinearConvergence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Q-linear objective convergence for polyhedral quadratic projected gradient descent.**
For any symmetric PSD `Q`, `r : E`, convex polyhedron `P` with nonempty optimal set, stepsize
`0 < α` with `α * ‖Q‖ < 2`, and feasible starting point `x₀ ∈ P`, the suboptimality
`h(x_k) - h(xStar)` contracts geometrically at a rate `q₀ ∈ (0, 1)`. -/
theorem exists_polyhedralQuad_qlinear_obj {Q : E →L[ℝ] E}
    (hQ_symm : ∀ x y : E, ⟪Q x, y⟫ = ⟪x, Q y⟫) (hQ_psd : ∀ x : E, 0 ≤ ⟪Q x, x⟫)
    (r : E) {P : Set E} (hP : TauCeti.IsConvexPolyhedron P) (hne : P.Nonempty)
    (hcomp : IsComplete P) (hconv : Convex ℝ P)
    (hopt : (polyhedralQuadOptSet Q r P).Nonempty)
    {α : ℝ} (hα_pos : 0 < α) (hα_lt : α * ‖Q‖ < 2) {x₀ : E} (hx₀ : x₀ ∈ P) :
    ∃ xStar ∈ polyhedralQuadOptSet Q r P,
      ∃ q ∈ Set.Ioo (0 : ℝ) 1, ∀ k : ℕ,
        polyhedralQuadObj Q r (polyhedralQuadProjGradIter Q r P hne hcomp hconv α x₀ k) -
            polyhedralQuadObj Q r xStar ≤
          q ^ k * (polyhedralQuadObj Q r x₀ - polyhedralQuadObj Q r xStar) := by
  obtain ⟨xStar, hxStar⟩ := hopt
  let M₀ : ℝ := polyhedralQuadObj Q r x₀ - polyhedralQuadObj Q r xStar + 1
  have hM₀_pos : 0 < M₀ := by
    have hmin := hxStar.2 x₀ hx₀
    dsimp only [M₀]; linarith
  obtain ⟨C, hC_pos, hctg⟩ := exists_polyhedralQuad_sublevel_costToGo_bound hQ_symm hQ_psd r hP hne
    hcomp hconv hxStar hα_pos hM₀_pos
  let η : ℝ := 1 / α - ‖Q‖ / 2
  have hη_pos : 0 < η := by
    have hmul : 0 < α * η := by
      have hcancel : α * η = (2 - α * ‖Q‖) / 2 := by
        dsimp only [η]
        field_simp [hα_pos.ne']
      linarith
    exact pos_of_mul_pos_right hmul hα_pos.le
  let q : ℝ := 1 / (1 + η / C)
  have hdenom_gt : 1 < 1 + η / C := by linarith [div_pos hη_pos hC_pos]
  have hq_pos : 0 < q := by dsimp only [q]; positivity
  have hq_lt : q < 1 := by
    dsimp only [q]
    rw [div_lt_one (by positivity)]
    exact hdenom_gt
  have hanti := polyhedralQuadObj_iter_antitone hQ_symm r hne hcomp hconv hα_pos hα_lt.le hx₀
  refine ⟨xStar, hxStar, q, ⟨hq_pos, hq_lt⟩, fun k ↦ ?_⟩
  induction k with
  | zero => simp
  | succ k ih =>
    let xk := polyhedralQuadProjGradIter Q r P hne hcomp hconv α x₀ k
    let xk1 := polyhedralQuadProjGradIter Q r P hne hcomp hconv α x₀ (k + 1)
    have hxk_P : xk ∈ P := polyhedralQuadProjGradIter_mem_of_mem Q r hne hcomp hconv α hx₀ k
    have hxk_M₀ : polyhedralQuadObj Q r xk - polyhedralQuadObj Q r xStar ≤ M₀ := by
      have hle0 := hanti (Nat.zero_le k)
      simp only [polyhedralQuadProjGradIter_zero] at hle0
      dsimp only [M₀]
      linarith
    have hstep_eq : xk1 = polyhedralQuadProjGradStep Q r P hne hcomp hconv α xk :=
      polyhedralQuadProjGradIter_succ Q r P hne hcomp hconv α x₀ k
    have hctg_k := hctg xk hxk_P hxk_M₀
    rw [← hstep_eq] at hctg_k
    have hdec_k := polyhedralQuadObj_step_le hQ_symm r hne hcomp hconv hα_pos hxk_P
    rw [← hstep_eq] at hdec_k
    have hnorm_rev : ‖xk1 - xk‖ = ‖xk - xk1‖ := norm_sub_rev xk1 xk
    rw [hnorm_rev] at hdec_k
    have hsub_le : (η / C) * (polyhedralQuadObj Q r xk1 - polyhedralQuadObj Q r xStar) ≤
        η * ‖xk - xk1‖ ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hctg_k (div_nonneg hη_pos.le hC_pos.le)
      have hcancel : (η / C) * (C * ‖xk - xk1‖ ^ 2) = η * ‖xk - xk1‖ ^ 2 := by
        field_simp [hC_pos.ne']
      linarith
    have hcomb : (1 + η / C) * (polyhedralQuadObj Q r xk1 - polyhedralQuadObj Q r xStar) ≤
        polyhedralQuadObj Q r xk - polyhedralQuadObj Q r xStar := by
      change polyhedralQuadObj Q r xk1 + η * ‖xk - xk1‖ ^ 2 ≤ polyhedralQuadObj Q r xk at hdec_k
      linarith
    have hstep_q : polyhedralQuadObj Q r xk1 - polyhedralQuadObj Q r xStar ≤
        q * (polyhedralQuadObj Q r xk - polyhedralQuadObj Q r xStar) := by
      have hmul := mul_le_mul_of_nonneg_left hcomb hq_pos.le
      have hcancel : q * ((1 + η / C) * (polyhedralQuadObj Q r xk1 - polyhedralQuadObj Q r xStar)) =
          polyhedralQuadObj Q r xk1 - polyhedralQuadObj Q r xStar := by
        dsimp only [q]
        field_simp [(by positivity : 0 < 1 + η / C).ne']
      linarith
    have hmul_ih := mul_le_mul_of_nonneg_left ih hq_pos.le
    rw [pow_succ']
    linarith

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private lemma norm_sub_le_of_step_geom {x : ℕ → E}
    {M r : ℝ} (hr_lt : r < 1)
    (hstep : ∀ k : ℕ, ‖x (k + 1) - x k‖ ≤ M * r ^ k) {k n : ℕ} (hkn : k ≤ n) :
    ‖x n - x k‖ ≤ (M / (1 - r)) * (r ^ k - r ^ n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hkn
  clear hkn
  have h1mr_pos : 0 < 1 - r := sub_pos.mpr hr_lt
  induction m with
  | zero => simp
  | succ m ih =>
    have htri : ‖x (k + (m + 1)) - x k‖ ≤ ‖x (k + m + 1) - x (k + m)‖ + ‖x (k + m) - x k‖ := by
      rw [show x (k + (m + 1)) - x k =
          (x (k + m + 1) - x (k + m)) + (x (k + m) - x k) by
            rw [show k + (m + 1) = k + m + 1 by ring]; abel]
      exact norm_add_le _ _
    have hst := hstep (k + m)
    have hgeom : M * r ^ (k + m) = (M / (1 - r)) * (r ^ (k + m) - r ^ (k + m + 1)) := by
      rw [pow_succ']
      field_simp [h1mr_pos.ne']
    calc ‖x (k + (m + 1)) - x k‖
        ≤ ‖x (k + m + 1) - x (k + m)‖ + ‖x (k + m) - x k‖ := htri
      _ ≤ M * r ^ (k + m) + (M / (1 - r)) * (r ^ k - r ^ (k + m)) := by linarith
      _ = (M / (1 - r)) * (r ^ k - r ^ (k + (m + 1))) := by
        rw [hgeom, show k + m + 1 = k + (m + 1) by ring]; ring

private theorem exists_mem_polyhedralQuadOptSet_rlinear_of_mem {Q : E →L[ℝ] E}
    (hQ_symm : ∀ x y : E, ⟪Q x, y⟫ = ⟪x, Q y⟫) (hQ_psd : ∀ x : E, 0 ≤ ⟪Q x, x⟫)
    (r : E) {P : Set E} (hP : TauCeti.IsConvexPolyhedron P) (hne : P.Nonempty)
    (hcomp : IsComplete P) (hconv : Convex ℝ P)
    (hopt : (polyhedralQuadOptSet Q r P).Nonempty)
    {α : ℝ} (hα_pos : 0 < α) (hα_lt : α * ‖Q‖ < 2) {x₀ : E} (hx₀ : x₀ ∈ P) :
    ∃ xStar ∈ polyhedralQuadOptSet Q r P,
      ∃ C > 0, ∃ rRate ∈ Set.Ioo (0 : ℝ) 1, ∀ k : ℕ,
        ‖polyhedralQuadProjGradIter Q r P hne hcomp hconv α x₀ k - xStar‖ ≤ C * rRate ^ k := by
  obtain ⟨xBar, hxBar_opt, q₀, ⟨hq₀_pos, hq₀_lt⟩, hq₀⟩ :=
    exists_polyhedralQuad_qlinear_obj hQ_symm hQ_psd r hP hne hcomp hconv hopt hα_pos hα_lt hx₀
  let x : ℕ → E := polyhedralQuadProjGradIter Q r P hne hcomp hconv α x₀
  let η : ℝ := 1 / α - ‖Q‖ / 2
  have hη_pos : 0 < η := by
    have hmul : 0 < α * η := by
      have hcancel : α * η = (2 - α * ‖Q‖) / 2 := by
        dsimp only [η]
        field_simp [hα_pos.ne']
      linarith
    exact pos_of_mul_pos_right hmul hα_pos.le
  let Δ₀ : ℝ := polyhedralQuadObj Q r x₀ - polyhedralQuadObj Q r xBar
  have hΔ₀_nn : 0 ≤ Δ₀ := sub_nonneg.mpr (hxBar_opt.2 x₀ hx₀)
  let M : ℝ := Real.sqrt (Δ₀ / η)
  let rRate : ℝ := Real.sqrt q₀
  have hr_pos : 0 < rRate := Real.sqrt_pos.mpr hq₀_pos
  have hr_lt : rRate < 1 := Real.sqrt_lt' one_pos |>.mpr (by simpa using hq₀_lt)
  have hstep : ∀ k : ℕ, ‖x (k + 1) - x k‖ ≤ M * rRate ^ k := by
    intro k
    have hxk_P : x k ∈ P := polyhedralQuadProjGradIter_mem_of_mem Q r hne hcomp hconv α hx₀ k
    have hdec := polyhedralQuadObj_step_le hQ_symm r hne hcomp hconv hα_pos hxk_P
    have hxk1_P : x (k + 1) ∈ P :=
      polyhedralQuadProjGradIter_mem_of_mem Q r hne hcomp hconv α hx₀ (k + 1)
    have hmin_k1 : polyhedralQuadObj Q r xBar ≤ polyhedralQuadObj Q r (x (k + 1)) :=
      hxBar_opt.2 (x (k + 1)) hxk1_P
    have hstep_eq : x (k + 1) = polyhedralQuadProjGradStep Q r P hne hcomp hconv α (x k) :=
      polyhedralQuadProjGradIter_succ Q r P hne hcomp hconv α x₀ k
    rw [← hstep_eq] at hdec
    have hsq_le : ‖x (k + 1) - x k‖ ^ 2 ≤ (Δ₀ / η) * q₀ ^ k := by
      have h1 : η * ‖x (k + 1) - x k‖ ^ 2 ≤
        polyhedralQuadObj Q r (x k) - polyhedralQuadObj Q r xBar := by
        change polyhedralQuadObj Q r (x (k + 1)) + η * ‖x (k + 1) - x k‖ ^ 2 ≤
          polyhedralQuadObj Q r (x k) at hdec
        linarith
      have h2 := hq₀ k
      have h3 : η * ‖x (k + 1) - x k‖ ^ 2 ≤ q₀ ^ k * Δ₀ := by linarith
      have h4 : η⁻¹ * (η * ‖x (k + 1) - x k‖ ^ 2) ≤ η⁻¹ * (q₀ ^ k * Δ₀) :=
        mul_le_mul_of_nonneg_left h3 (inv_nonneg.mpr hη_pos.le)
      have hcancel : η⁻¹ * (η * ‖x (k + 1) - x k‖ ^ 2) = ‖x (k + 1) - x k‖ ^ 2 := by
        field_simp [hη_pos.ne']
      have hrhs : η⁻¹ * (q₀ ^ k * Δ₀) = (Δ₀ / η) * q₀ ^ k := by ring
      linarith
    have hsq_rhs : (M * rRate ^ k) ^ 2 = (Δ₀ / η) * q₀ ^ k := by
      dsimp only [M, rRate]
      rw [mul_pow, Real.sq_sqrt (div_nonneg hΔ₀_nn hη_pos.le), ← pow_mul, mul_comm k 2,
        pow_mul, Real.sq_sqrt hq₀_pos.le]
    exact le_of_sq_le_sq (by linarith) (by positivity)
  have hcauchy : CauchySeq x := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    let B : ℝ := M / (1 - rRate) + 1
    have h1mr_pos : 0 < 1 - rRate := sub_pos.mpr hr_lt
    have hB_pos : 0 < B := by positivity
    have hpow : Tendsto (fun k : ℕ ↦ B * rRate ^ k) atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr_pos.le hr_lt).const_mul B
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hpow ε hε
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have htail : ∀ a b : ℕ, N ≤ a → a ≤ b → dist (x b) (x a) < ε := by
      intro a b ha hab
      rw [dist_eq_norm]
      have hb1 := norm_sub_le_of_step_geom hr_lt hstep hab
      have hb2 : (M / (1 - rRate)) * (rRate ^ a - rRate ^ b) ≤ (M / (1 - rRate)) * rRate ^ a :=
        mul_le_mul_of_nonneg_left (sub_le_self _ (pow_nonneg hr_pos.le b)) (by positivity)
      have hb3 : (M / (1 - rRate)) * rRate ^ a ≤ B * rRate ^ a :=
        mul_le_mul_of_nonneg_right (by dsimp only [B]; linarith) (pow_nonneg hr_pos.le a)
      have hBa : B * rRate ^ a < ε := by
        have hNa := hN a ha
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hB_pos.le (pow_nonneg hr_pos.le a))]
          at hNa
        exact hNa
      linarith
    rcases le_total m n with hmn | hnm
    · rw [dist_comm]; exact htail m n hm hmn
    · exact htail n m hn hnm
  obtain ⟨xStar, hxStar_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hxStar_mem_P : xStar ∈ P :=
    hP.isClosed.mem_of_tendsto hxStar_lim
      (Eventually.of_forall fun k ↦
        polyhedralQuadProjGradIter_mem_of_mem Q r hne hcomp hconv α hx₀ k)
  have hxStar_opt : xStar ∈ polyhedralQuadOptSet Q r P := by
    refine ⟨hxStar_mem_P, fun y hyP ↦ ?_⟩
    have hf_cont : Continuous (polyhedralQuadObj Q r) :=
      (continuous_const.mul (Q.continuous.inner continuous_id)).sub
        (continuous_const.inner continuous_id)
    have hf_lim1 : Tendsto (fun k ↦ polyhedralQuadObj Q r (x k)) atTop
        (nhds (polyhedralQuadObj Q r xStar)) :=
      (hf_cont.tendsto xStar).comp hxStar_lim
    have hq_lim : Tendsto (fun k : ℕ ↦ q₀ ^ k * Δ₀) atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq₀_pos.le hq₀_lt).mul_const Δ₀
    have hf_lim2 : Tendsto (fun k ↦ polyhedralQuadObj Q r (x k)) atTop
        (nhds (polyhedralQuadObj Q r xBar)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun k ↦ norm_nonneg _) (fun k ↦ ?_) hq_lim
      have hxk_mem : x k ∈ P := polyhedralQuadProjGradIter_mem_of_mem Q r hne hcomp hconv α hx₀ k
      have hge0 : 0 ≤ polyhedralQuadObj Q r (x k) - polyhedralQuadObj Q r xBar :=
        sub_nonneg.mpr (hxBar_opt.2 (x k) hxk_mem)
      rw [Real.norm_of_nonneg hge0]
      exact hq₀ k
    have hf_eq : polyhedralQuadObj Q r xStar = polyhedralQuadObj Q r xBar :=
      tendsto_nhds_unique hf_lim1 hf_lim2
    rw [hf_eq]
    exact hxBar_opt.2 y hyP
  let C : ℝ := M / (1 - rRate) + 1
  have h1mr : 0 < 1 - rRate := sub_pos.mpr hr_lt
  have hC_pos : 0 < C := by positivity
  refine ⟨xStar, hxStar_opt, C, hC_pos, rRate, ⟨hr_pos, hr_lt⟩, fun k ↦ ?_⟩
  have hlim_norm : Tendsto (fun n ↦ ‖x n - x k‖) atTop (nhds ‖xStar - x k‖) :=
    (hxStar_lim.sub tendsto_const_nhds).norm
  have hev : ∀ᶠ n in atTop, ‖x n - x k‖ ≤ C * rRate ^ k := by
    rw [eventually_atTop]
    refine ⟨k, fun n hnk ↦ ?_⟩
    have hb1 := norm_sub_le_of_step_geom hr_lt hstep hnk
    have hb2 : (M / (1 - rRate)) * (rRate ^ k - rRate ^ n) ≤ (M / (1 - rRate)) * rRate ^ k :=
      mul_le_mul_of_nonneg_left (sub_le_self _ (pow_nonneg hr_pos.le n)) (by positivity)
    have hb3 : (M / (1 - rRate)) * rRate ^ k ≤ C * rRate ^ k :=
      mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith) (pow_nonneg hr_pos.le k)
    linarith
  rw [norm_sub_rev]
  exact le_of_tendsto hlim_norm hev

/-- **R-linear convergence of polyhedral quadratic projected gradient descent.** For a symmetric
positive semidefinite quadratic objective over a convex polyhedron `P` with nonempty optimal set,
constant stepsize `0 < α` with `α * ‖Q‖ < 2`, and any initial point `x₀ : E`, the iterates converge
R-linearly to a constrained minimizer `xStar ∈ polyhedralQuadOptSet Q r P`. -/
theorem exists_mem_polyhedralQuadOptSet_rlinear {Q : E →L[ℝ] E}
    (hQ_symm : ∀ x y : E, ⟪Q x, y⟫ = ⟪x, Q y⟫) (hQ_psd : ∀ x : E, 0 ≤ ⟪Q x, x⟫)
    (r : E) {P : Set E} (hP : TauCeti.IsConvexPolyhedron P) (hne : P.Nonempty)
    (hcomp : IsComplete P) (hconv : Convex ℝ P)
    (hopt : (polyhedralQuadOptSet Q r P).Nonempty)
    {α : ℝ} (hα_pos : 0 < α) (hα_lt : α * ‖Q‖ < 2) (x₀ : E) :
    ∃ xStar ∈ polyhedralQuadOptSet Q r P,
      ∃ C > 0, ∃ rRate ∈ Set.Ioo (0 : ℝ) 1, ∀ k : ℕ,
        ‖polyhedralQuadProjGradIter Q r P hne hcomp hconv α x₀ k - xStar‖ ≤ C * rRate ^ k := by
  let x₁ := polyhedralQuadProjGradStep Q r P hne hcomp hconv α x₀
  have hx₁ : x₁ ∈ P := polyhedralQuadProjGradStep_mem Q r hne hcomp hconv α x₀
  obtain ⟨xStar, hxStar, C₁, hC₁_pos, rRate, ⟨hr_pos, hr_lt⟩, hbound⟩ :=
    exists_mem_polyhedralQuadOptSet_rlinear_of_mem hQ_symm hQ_psd r hP hne hcomp hconv hopt
      hα_pos hα_lt hx₁
  let C : ℝ := max (‖x₀ - xStar‖ + 1) (C₁ / rRate)
  have hC_pos : 0 < C := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨xStar, hxStar, C, hC_pos, rRate, ⟨hr_pos, hr_lt⟩, fun k ↦ ?_⟩
  cases k with
  | zero =>
    simp only [polyhedralQuadProjGradIter_zero, pow_zero, mul_one]
    exact le_trans (by linarith) (le_max_left _ _)
  | succ m =>
    have hiter : polyhedralQuadProjGradIter Q r P hne hcomp hconv α x₀ (m + 1) =
        polyhedralQuadProjGradIter Q r P hne hcomp hconv α x₁ m :=
      Function.iterate_succ_apply _ _ _
    rw [hiter]
    have h1 := hbound m
    have h2 : C₁ * rRate ^ m = (C₁ / rRate) * rRate ^ (m + 1) := by
      rw [pow_succ']
      field_simp [hr_pos.ne']
    have h3 : (C₁ / rRate) * rRate ^ (m + 1) ≤ C * rRate ^ (m + 1) :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hr_pos.le (m + 1))
    linarith

/-- **Convergence of polyhedral quadratic projected gradient descent.** Under the hypotheses of
`Optimization.exists_mem_polyhedralQuadOptSet_rlinear`, the sequence of iterates converges to a
minimizer in `Optimization.polyhedralQuadOptSet Q r P`. -/
theorem exists_mem_polyhedralQuadOptSet_tendsto {Q : E →L[ℝ] E}
    (hQ_symm : ∀ x y : E, ⟪Q x, y⟫ = ⟪x, Q y⟫) (hQ_psd : ∀ x : E, 0 ≤ ⟪Q x, x⟫)
    (r : E) {P : Set E} (hP : TauCeti.IsConvexPolyhedron P) (hne : P.Nonempty)
    (hcomp : IsComplete P) (hconv : Convex ℝ P)
    (hopt : (polyhedralQuadOptSet Q r P).Nonempty)
    {α : ℝ} (hα_pos : 0 < α) (hα_lt : α * ‖Q‖ < 2) (x₀ : E) :
    ∃ xStar ∈ polyhedralQuadOptSet Q r P,
      Tendsto (polyhedralQuadProjGradIter Q r P hne hcomp hconv α x₀)
        atTop (nhds xStar) := by
  obtain ⟨xStar, hxStar, C, _, rRate, ⟨hr_pos, hr_lt⟩, hbound⟩ :=
    exists_mem_polyhedralQuadOptSet_rlinear hQ_symm hQ_psd r hP hne hcomp hconv hopt
      hα_pos hα_lt x₀
  refine ⟨xStar, hxStar, ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun k : ℕ ↦ C * rRate ^ k) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr_pos.le hr_lt).const_mul C
  exact squeeze_zero (fun _ ↦ norm_nonneg _) hbound hlim

end LinearConvergence

/-! ### Non-degenerate and stepsize-threshold witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

private noncomputable def coordZeroProjCLM :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  ((EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).smulRight
    (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)))

private lemma coordZeroProjCLM_apply (x : EuclideanSpace ℝ (Fin 2)) :
    coordZeroProjCLM x = x.ofLp 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := rfl

private lemma coordZeroProjCLM_symm (x y : EuclideanSpace ℝ (Fin 2)) :
    ⟪coordZeroProjCLM x, y⟫ = ⟪x, coordZeroProjCLM y⟫ := by
  simp only [coordZeroProjCLM_apply, real_inner_smul_left, real_inner_smul_right,
    EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right, conj_trivial,
    one_mul]
  ring

private lemma coordZeroProjCLM_psd (x : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ ⟪coordZeroProjCLM x, x⟫ := by
  simp only [coordZeroProjCLM_apply, real_inner_smul_left,
    EuclideanSpace.inner_single_left, one_mul, conj_trivial]
  exact mul_self_nonneg _

private lemma norm_coordZeroProjCLM : ‖coordZeroProjCLM‖ = 1 := by
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    rw [one_mul, coordZeroProjCLM_apply, norm_smul,
      show ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ = 1 by simp [PiLp.norm_single], mul_one]
    exact PiLp.norm_apply_le x 0
  · have h := coordZeroProjCLM.le_opNorm (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
    simpa [coordZeroProjCLM_apply, PiLp.norm_single] using h

-- Non-degenerate witness with rank-deficient `Q` and `r ∉ range Q`. On the nonnegative orthant
-- `P = Set.Ici (0 : EuclideanSpace ℝ (Fin 2))`, with `Q` projecting onto the first coordinate
-- (`‖Q‖ = 1`) and `r = -e₁` (`r ∉ range Q`), `(0, 0)` is the unique minimizer
-- (`h(x) = x₀²/2 + x₁`), yet `Q` is rank-deficient and `r` lies in `ker Q`; for every `x₀`, the
-- iterates with `α = 1` converge R-linearly to a constrained minimizer.
private theorem exists_orthant_psdQuad_rlinear_witness :
    let P : Set (EuclideanSpace ℝ (Fin 2)) := Set.Ici 0
    let Q : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      ((EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).smulRight
        (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)))
    let r : EuclideanSpace ℝ (Fin 2) := -(EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
    have hP : TauCeti.IsConvexPolyhedron P := by
      have heq : P = {x : EuclideanSpace ℝ (Fin 2) |
          ∀ i : Fin 2, ⟪-(EuclideanSpace.single i (1 : ℝ)), x⟫ ≤ 0} := by
        ext x
        simp only [P, Set.mem_Ici, Set.mem_ofPred_eq, inner_neg_left,
          EuclideanSpace.inner_single_left, one_mul, conj_trivial, neg_nonpos]
        exact ⟨fun h i ↦ h i, fun h i ↦ h i⟩
      rw [heq]
      exact TauCeti.isConvexPolyhedron_halfspaceInter _ _
    have hne : P.Nonempty := ⟨0, show (0 : EuclideanSpace ℝ (Fin 2)) ≤ 0 from le_rfl⟩
    have hcomp : IsComplete P := hP.isClosed.isComplete
    have hconv : Convex ℝ P := hP.convex
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ polyhedralQuadOptSet Q r P ∧
      (∀ x : EuclideanSpace ℝ (Fin 2), Q x ≠ r) ∧
      ∀ x₀ : EuclideanSpace ℝ (Fin 2),
        ∃ xStar ∈ polyhedralQuadOptSet Q r P,
          ∃ C > 0, ∃ rRate ∈ Set.Ioo (0 : ℝ) 1, ∀ k : ℕ,
            ‖polyhedralQuadProjGradIter Q r P hne hcomp hconv 1 x₀ k - xStar‖ ≤
              C * rRate ^ k := by
  intro P Q r hP hne hcomp hconv
  have hQ_eq : Q = coordZeroProjCLM := rfl
  have h0_opt : (0 : EuclideanSpace ℝ (Fin 2)) ∈ polyhedralQuadOptSet Q r P := by
    refine ⟨show (0 : EuclideanSpace ℝ (Fin 2)) ≤ 0 from le_rfl, fun y hy ↦ ?_⟩
    simp only [polyhedralQuadObj_def, map_zero, inner_zero_right, mul_zero, sub_zero, hQ_eq, r,
      coordZeroProjCLM_apply, real_inner_smul_left, inner_neg_left,
      EuclideanSpace.inner_single_left, one_mul, conj_trivial]
    have hy1 : 0 ≤ y.ofLp 1 := hy 1
    have hsq : 0 ≤ y.ofLp 0 * y.ofLp 0 := mul_self_nonneg _
    linarith
  have hnot_range : ∀ x : EuclideanSpace ℝ (Fin 2), Q x ≠ r := by
    intro x hxeq
    have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 1) hxeq
    simp [hQ_eq, r, coordZeroProjCLM_apply, EuclideanSpace.single] at h1
  have hα_lt : (1 : ℝ) * ‖coordZeroProjCLM‖ < 2 := by
    rw [norm_coordZeroProjCLM]; norm_num
  simpa only [hQ_eq] using ⟨h0_opt, hnot_range, fun x₀ ↦
    exists_mem_polyhedralQuadOptSet_rlinear coordZeroProjCLM_symm coordZeroProjCLM_psd r
      hP hne hcomp hconv (by simpa only [hQ_eq] using ⟨0, h0_opt⟩) zero_lt_one hα_lt x₀⟩

/-- **Sharpness witness for the stepsize threshold `α < 2 / ‖Q‖`.** On `P = Set.univ` in
`EuclideanSpace ℝ (Fin 2)` with `Q` projecting onto the first coordinate (`‖Q‖ = 1`), `r = 0`, and
initial point `x₀ = EuclideanSpace.single 0 1`, for every stepsize `α > 2` the quadratic projected
gradient iterates diverge in norm to `+∞` and fail to converge to any limit. -/
theorem not_tendsto_quadProjGradIter_of_two_lt_step {α : ℝ} (hα : 2 < α) :
    let P : Set (EuclideanSpace ℝ (Fin 2)) := Set.univ
    let Q : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      ((EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).smulRight
        (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)))
    let x₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
    have hne : P.Nonempty := Set.univ_nonempty
    have hcomp : IsComplete P := isClosed_univ.isComplete
    have hconv : Convex ℝ P := convex_univ
    (∀ k : ℕ, polyhedralQuadProjGradIter Q 0 P hne hcomp hconv α x₀ k =
        ((1 - α) ^ k) • x₀) ∧
      Tendsto (fun k ↦ ‖polyhedralQuadProjGradIter Q 0 P hne hcomp hconv α x₀ k‖)
        atTop atTop ∧
      ¬ ∃ xStar : EuclideanSpace ℝ (Fin 2),
        Tendsto (polyhedralQuadProjGradIter Q 0 P hne hcomp hconv α x₀)
          atTop (nhds xStar) := by
  intro P Q x₀ hne hcomp hconv
  have hQ_eq : Q = coordZeroProjCLM := rfl
  have hiter : ∀ k : ℕ, polyhedralQuadProjGradIter Q 0 P hne hcomp hconv α x₀ k =
      ((1 - α) ^ k) • x₀ := by
    intro k
    induction k with
    | zero => simp [polyhedralQuadProjGradIter_zero]
    | succ k ih =>
      rw [polyhedralQuadProjGradIter_succ, ih, polyhedralQuadProjGradStep_def,
        GameTheory.hilbertProjection_eq_self hne hcomp hconv (Set.mem_univ _)]
      have hQx : Q (((1 - α) ^ k) • x₀) - 0 = ((1 - α) ^ k) • x₀ := by
        simp [hQ_eq, x₀, coordZeroProjCLM_apply]
      rw [hQx, ← one_smul ℝ (((1 - α) ^ k) • x₀), smul_smul, smul_smul, ← sub_smul, pow_succ']
      congr 1
      ring
  have hnorm_eq : ∀ k : ℕ,
      ‖polyhedralQuadProjGradIter Q 0 P hne hcomp hconv α x₀ k‖ = (α - 1) ^ k := by
    intro k
    rw [hiter k, norm_smul, show ‖x₀‖ = 1 by simp [x₀, PiLp.norm_single], mul_one,
      Real.norm_eq_abs, abs_pow, abs_of_neg (by linarith : 1 - α < 0), neg_sub]
  have hdiv : Tendsto (fun k ↦ ‖polyhedralQuadProjGradIter Q 0 P hne hcomp hconv α x₀ k‖)
      atTop atTop := by
    simp_rw [hnorm_eq]
    exact tendsto_pow_atTop_atTop_of_one_lt (by linarith : 1 < α - 1)
  refine ⟨hiter, hdiv, ?_⟩
  rintro ⟨xStar, hlim⟩
  have hlim_norm :
      Tendsto (fun k ↦ ‖polyhedralQuadProjGradIter Q 0 P hne hcomp hconv α x₀ k‖)
        atTop (nhds ‖xStar‖) :=
    hlim.norm
  exact not_tendsto_atTop_of_tendsto_nhds hlim_norm hdiv

end Witnesses

end Optimization
