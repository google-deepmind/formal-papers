/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Strong.Basic
public import Mathlib.Analysis.Convex.Strong.InnerProductSpace
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Recursive Strongly-Concave Quadratic Surrogates and Ball-Constrained Maximization

Reusable real inner product and Hilbert space infrastructure for recursive strongly-concave
quadratic surrogate functions in Successive Convex/Concave Approximation (SCA / CSSCA):

1. **Recursive quadratic surrogate sequences**:
   Given curvature `ε : ℝ`, averaging weights `τ : ℕ → ℝ`, initial parameters `(p₀, q₀)`,
   iterates `x : ℕ → E`, value estimates `v : ℕ → ℝ`, and gradient estimates `g : ℕ → E`,
   `Optimization.quadSurrogateEval` defines the recursive surrogate sequence `f_r : E → ℝ`
   together with closed-form linear coefficients `Optimization.quadSurrogateCoeff` and
   constant offsets `Optimization.quadSurrogateConst`, satisfying
   `f_r(y) = ε * ‖y‖ ^ 2 + ⟪p_r, y⟫_ℝ + q_r` (`Optimization.quadSurrogateEval_eq_quadratic`)
   and preserving minorization under convex averaging weights `0 < τ r` and `τ r ≤ 1`.
2. **Smoothness, gradient, and strong concavity**:
   Fréchet differentiability (`Optimization.hasFDerivAt_quadSurrogateEval`,
   `Optimization.differentiable_quadSurrogateEval`), Hilbert-space gradient formula
   `∇f_r(y) = (2 * ε) • y + p_r` (`Optimization.hasGradientAt_quadSurrogateEval`,
   `Optimization.gradient_quadSurrogateEval`), `(2 * (-ε))`-Lipschitz gradient continuity for
   `ε < 0` (`Optimization.norm_gradient_quadSurrogateEval_sub_le`,
   `Optimization.lipschitzWith_gradient_quadSurrogateEval`), `(2 * (-ε))`-strong concavity
   (`Optimization.strongConcaveOn_quadSurrogateEval`), and exact quadratic expansion
   (`Optimization.quadSurrogateEval_eq_add_inner_add_sq`,
   `Optimization.quadSurrogateEval_le_add_inner_add_sq`).
3. **Closed-ball level sets, open-set non-attainment, and unique radial-projection maximizer**:
   Square completion for general quadratics `Optimization.qQuad` (`Optimization.qQuad_eq_sub_sq`),
   metric-ball and emptiness characterization of closed level sets
   (`Optimization.mem_levelSet_qQuad_iff_dist_le`, `Optimization.levelSet_qQuad_eq_closedBall`,
   `Optimization.levelSet_qQuad_eq_empty`, `Optimization.nonempty_levelSet_qQuad_iff`),
   non-attainment of maxima on open level sets when the unconstrained center lies outside
   (`Optimization.not_exists_isMaxOn_open_levelSet_qQuad`), explicit closed-form radial-projection
   maximizer `Optimization.qQuadBallMax` on `Metric.closedBall c₁ R` with existence, uniqueness,
   and quadratic growth (`Optimization.qQuadBallMax_mem_closedBall`,
   `Optimization.isMaxOn_qQuadBallMax_closedBall`,
   `Optimization.unique_isMaxOn_qQuadBallMax_closedBall`), specializations to `quadSurrogateEval`
   on closed balls and nonempty closed surrogate level sets
   (`Optimization.existsUnique_isMaxOn_quadSurrogateEval_closedBall`,
   `Optimization.existsUnique_isMaxOn_quadSurrogateEval_levelSet`), and first-order variational
   inequality characterization (`Optimization.inner_gradient_nonpos_of_isMaxOn_convex`,
   `Optimization.isMaxOn_iff_inner_gradient_nonpos_of_concaveOn`).
4. **Concrete `EuclideanSpace ℝ (Fin 2)` witnesses**:
   An explicit `Fin 2` recursive quadratic surrogate witness with `ε = -1` and
   `τ r = 1 / (r + 2)` (`Optimization.quadSurrogate_finTwo_positive_witness`) and an explicit
   `Fin 2` open level-set non-attainment witness
   (`Optimization.quadSurrogate_finTwo_openLevelSet_negative_witness`).

## Main declarations

- **Quadratic forms and recursive surrogates**:
  `Optimization.qQuad`, `Optimization.qQuad_def`, `Optimization.qQuad_apply`,
  `Optimization.quadSurrogateEval`, `Optimization.quadSurrogateEval_def`,
  `Optimization.quadSurrogateEval_zero`, `Optimization.quadSurrogateEval_succ`,
  `Optimization.quadSurrogateCoeff`, `Optimization.quadSurrogateCoeff_def`,
  `Optimization.quadSurrogateCoeff_zero`, `Optimization.quadSurrogateCoeff_succ`,
  `Optimization.quadSurrogateConst`, `Optimization.quadSurrogateConst_def`,
  `Optimization.quadSurrogateConst_zero`, `Optimization.quadSurrogateConst_succ`,
  `Optimization.quadSurrogateEval_eq_quadratic`, `Optimization.quadSurrogateEval_eq_qQuad`,
  `Optimization.quadSurrogateEval_le_of_minorant`,
  `Optimization.quadSurrogateEval_lt_of_strict_minorant`.
- **Smoothness, gradient, and strong concavity**:
  `Optimization.hasFDerivAt_qQuad`, `Optimization.differentiable_qQuad`,
  `Optimization.hasGradientAt_qQuad`, `Optimization.gradient_qQuad`,
  `Optimization.norm_gradient_qQuad_sub_le`, `Optimization.strongConcaveOn_qQuad`,
  `Optimization.strictConcaveOn_qQuad`, `Optimization.qQuad_eq_add_inner_add_sq`,
  `Optimization.qQuad_le_add_inner_add_sq`, `Optimization.hasFDerivAt_quadSurrogateEval`,
  `Optimization.differentiable_quadSurrogateEval`,
  `Optimization.hasGradientAt_quadSurrogateEval`, `Optimization.gradient_quadSurrogateEval`,
  `Optimization.norm_gradient_quadSurrogateEval_sub_le`,
  `Optimization.lipschitzWith_gradient_quadSurrogateEval`,
  `Optimization.strongConcaveOn_quadSurrogateEval`,
  `Optimization.strictConcaveOn_quadSurrogateEval`, `Optimization.concaveOn_quadSurrogateEval`,
  `Optimization.quadSurrogateEval_eq_add_inner_add_sq`,
  `Optimization.quadSurrogateEval_le_add_inner_add_sq`,
  `Optimization.quadSurrogateEval_le_add_inner`.
- **Level sets, non-attainment, radial-projection maximizer, and variational inequality**:
  `Optimization.qQuad_eq_sub_sq`, `Optimization.mem_levelSet_qQuad_iff_dist_le`,
  `Optimization.levelSet_qQuad_eq_closedBall`, `Optimization.levelSet_qQuad_eq_empty`,
  `Optimization.nonempty_levelSet_qQuad_iff`, `Optimization.nonempty_open_levelSet_qQuad_iff`,
  `Optimization.exists_gt_of_mem_open_levelSet_qQuad`,
  `Optimization.not_exists_isMaxOn_open_levelSet_qQuad`, `Optimization.qQuadBallMax`,
  `Optimization.qQuadBallMax_def`, `Optimization.qQuadBallMax_of_norm_sub_le`,
  `Optimization.qQuadBallMax_of_lt_norm_sub`, `Optimization.qQuadBallMax_zero_radius`,
  `Optimization.qQuadBallMax_center`, `Optimization.qQuadBallMax_mem_closedBall`,
  `Optimization.qQuad_le_qQuadBallMax_add_mul_norm_sq`,
  `Optimization.isMaxOn_qQuadBallMax_closedBall`,
  `Optimization.eq_qQuadBallMax_of_isMaxOn_closedBall`,
  `Optimization.unique_isMaxOn_qQuadBallMax_closedBall`,
  `Optimization.isMaxOn_qQuadBallMax_quadSurrogateEval_closedBall`,
  `Optimization.existsUnique_isMaxOn_quadSurrogateEval_closedBall`,
  `Optimization.existsUnique_isMaxOn_quadSurrogateEval_levelSet`,
  `Optimization.inner_gradient_nonpos_of_isMaxOn_convex`,
  `Optimization.isMaxOn_of_concaveOn_of_inner_gradient_nonpos`,
  `Optimization.isMaxOn_iff_inner_gradient_nonpos_of_concaveOn`,
  `Optimization.isMaxOn_quadSurrogateEval_iff_inner_gradient_nonpos`.
- **Concrete `Fin 2` witnesses**:
  `Optimization.quadSurrogate_finTwo_positive_witness`,
  `Optimization.quadSurrogate_finTwo_openLevelSet_negative_witness`.

## References

* Minjie Tang, Photios A. Stavrou, Marios Kountouris, *CSI-Free Low-Complexity Remote State
  Estimation over Wireless MIMO Fading Channels using Semantic Analog Aggregation*,
  arXiv:2501.14358 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set Topology
open scoped InnerProductSpace

namespace Optimization

/-! ### Recursive Quadratic Surrogate Sequences -/

section Surrogates

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Standard quadratic form `y ↦ ε * ‖y‖ ^ 2 + ⟪p, y⟫_ℝ + q` on a real inner product space. -/
def qQuad (ε : ℝ) (p : E) (q : ℝ) (y : E) : ℝ :=
  ε * ‖y‖ ^ 2 + ⟪p, y⟫_ℝ + q

/-- Defining formula for `Optimization.qQuad`. -/
theorem qQuad_def (ε : ℝ) (p : E) (q : ℝ) (y : E) :
    qQuad ε p q y = ε * ‖y‖ ^ 2 + ⟪p, y⟫_ℝ + q := rfl

/-- Pointwise evaluation of `Optimization.qQuad`. -/
@[simp, grind =]
theorem qQuad_apply (ε : ℝ) (p : E) (q : ℝ) (y : E) :
    qQuad ε p q y = ε * ‖y‖ ^ 2 + ⟪p, y⟫_ℝ + q := rfl

/-- Recursive quadratic surrogate sequence `f_r : E → ℝ` generated from initial linear and
constant parameters `(p₀, q₀)`, curvature parameter `ε`, averaging weights `τ`, iterate sequence
`x`, value estimates `v`, and gradient estimates `g`. -/
def quadSurrogateEval (ε : ℝ) (τ : ℕ → ℝ) (p₀ : E) (q₀ : ℝ)
    (x : ℕ → E) (v : ℕ → ℝ) (g : ℕ → E) : ℕ → E → ℝ
  | 0, y => ε * ‖y‖ ^ 2 + ⟪p₀, y⟫_ℝ + q₀
  | r + 1, y =>
      (1 - τ r) * quadSurrogateEval ε τ p₀ q₀ x v g r y +
        τ r * (v r + ⟪g r, y - x r⟫_ℝ + ε * ‖y - x r‖ ^ 2)

/-- Recursive characterization of `Optimization.quadSurrogateEval`. -/
theorem quadSurrogateEval_def (ε : ℝ) (τ : ℕ → ℝ) (p₀ : E) (q₀ : ℝ)
    (x : ℕ → E) (v : ℕ → ℝ) (g : ℕ → E) (r : ℕ) (y : E) :
    quadSurrogateEval ε τ p₀ q₀ x v g r y =
      Nat.casesOn r (ε * ‖y‖ ^ 2 + ⟪p₀, y⟫_ℝ + q₀) fun m ↦
        (1 - τ m) * quadSurrogateEval ε τ p₀ q₀ x v g m y +
          τ m * (v m + ⟪g m, y - x m⟫_ℝ + ε * ‖y - x m‖ ^ 2) := by
  cases r <;> rfl

/-- Initial quadratic surrogate evaluation at `r = 0`. -/
@[simp, grind =]
theorem quadSurrogateEval_zero (ε : ℝ) (τ : ℕ → ℝ) (p₀ : E) (q₀ : ℝ)
    (x : ℕ → E) (v : ℕ → ℝ) (g : ℕ → E) (y : E) :
    quadSurrogateEval ε τ p₀ q₀ x v g 0 y = ε * ‖y‖ ^ 2 + ⟪p₀, y⟫_ℝ + q₀ := rfl

/-- Recursive step evaluation for `Optimization.quadSurrogateEval` at `r + 1`. -/
@[simp, grind =]
theorem quadSurrogateEval_succ (ε : ℝ) (τ : ℕ → ℝ) (p₀ : E) (q₀ : ℝ)
    (x : ℕ → E) (v : ℕ → ℝ) (g : ℕ → E) (r : ℕ) (y : E) :
    quadSurrogateEval ε τ p₀ q₀ x v g (r + 1) y =
      (1 - τ r) * quadSurrogateEval ε τ p₀ q₀ x v g r y +
        τ r * (v r + ⟪g r, y - x r⟫_ℝ + ε * ‖y - x r‖ ^ 2) := rfl

/-- Recursive linear coefficient sequence `p_r ∈ E` of `Optimization.quadSurrogateEval`. -/
def quadSurrogateCoeff (ε : ℝ) (τ : ℕ → ℝ) (p₀ : E) (x g : ℕ → E) : ℕ → E
  | 0 => p₀
  | r + 1 => (1 - τ r) • quadSurrogateCoeff ε τ p₀ x g r + τ r • (g r - (2 * ε) • x r)

/-- Recursive characterization of `Optimization.quadSurrogateCoeff`. -/
theorem quadSurrogateCoeff_def (ε : ℝ) (τ : ℕ → ℝ) (p₀ : E) (x g : ℕ → E) (r : ℕ) :
    quadSurrogateCoeff ε τ p₀ x g r =
      Nat.casesOn r p₀ fun m ↦
        (1 - τ m) • quadSurrogateCoeff ε τ p₀ x g m + τ m • (g m - (2 * ε) • x m) := by
  cases r <;> rfl

/-- Initial linear coefficient `quadSurrogateCoeff ... 0 = p₀`. -/
@[simp, grind =]
theorem quadSurrogateCoeff_zero (ε : ℝ) (τ : ℕ → ℝ) (p₀ : E) (x g : ℕ → E) :
    quadSurrogateCoeff ε τ p₀ x g 0 = p₀ := rfl

/-- Recursive step formula for `Optimization.quadSurrogateCoeff` at `r + 1`. -/
@[simp, grind =]
theorem quadSurrogateCoeff_succ (ε : ℝ) (τ : ℕ → ℝ) (p₀ : E) (x g : ℕ → E) (r : ℕ) :
    quadSurrogateCoeff ε τ p₀ x g (r + 1) =
      (1 - τ r) • quadSurrogateCoeff ε τ p₀ x g r + τ r • (g r - (2 * ε) • x r) := rfl

/-- Recursive constant offset sequence `q_r ∈ ℝ` of `Optimization.quadSurrogateEval`. -/
def quadSurrogateConst (ε : ℝ) (τ : ℕ → ℝ) (q₀ : ℝ)
    (x : ℕ → E) (v : ℕ → ℝ) (g : ℕ → E) : ℕ → ℝ
  | 0 => q₀
  | r + 1 =>
      (1 - τ r) * quadSurrogateConst ε τ q₀ x v g r +
        τ r * (v r - ⟪g r, x r⟫_ℝ + ε * ‖x r‖ ^ 2)

/-- Recursive characterization of `Optimization.quadSurrogateConst`. -/
theorem quadSurrogateConst_def (ε : ℝ) (τ : ℕ → ℝ) (q₀ : ℝ)
    (x : ℕ → E) (v : ℕ → ℝ) (g : ℕ → E) (r : ℕ) :
    quadSurrogateConst ε τ q₀ x v g r =
      Nat.casesOn r q₀ fun m ↦
        (1 - τ m) * quadSurrogateConst ε τ q₀ x v g m +
          τ m * (v m - ⟪g m, x m⟫_ℝ + ε * ‖x m‖ ^ 2) := by
  cases r <;> rfl

/-- Initial constant offset `quadSurrogateConst ... 0 = q₀`. -/
@[simp, grind =]
theorem quadSurrogateConst_zero (ε : ℝ) (τ : ℕ → ℝ) (q₀ : ℝ)
    (x : ℕ → E) (v : ℕ → ℝ) (g : ℕ → E) :
    quadSurrogateConst ε τ q₀ x v g 0 = q₀ := rfl

/-- Recursive step formula for `Optimization.quadSurrogateConst` at `r + 1`. -/
@[simp, grind =]
theorem quadSurrogateConst_succ (ε : ℝ) (τ : ℕ → ℝ) (q₀ : ℝ)
    (x : ℕ → E) (v : ℕ → ℝ) (g : ℕ → E) (r : ℕ) :
    quadSurrogateConst ε τ q₀ x v g (r + 1) =
      (1 - τ r) * quadSurrogateConst ε τ q₀ x v g r +
        τ r * (v r - ⟪g r, x r⟫_ℝ + ε * ‖x r‖ ^ 2) := rfl

/-- Exact closed-form quadratic representation of `Optimization.quadSurrogateEval`:
`f_r(y) = ε * ‖y‖ ^ 2 + ⟪p_r, y⟫_ℝ + q_r`. -/
theorem quadSurrogateEval_eq_quadratic (ε : ℝ) (τ : ℕ → ℝ) (p₀ : E) (q₀ : ℝ)
    (x : ℕ → E) (v : ℕ → ℝ) (g : ℕ → E) (r : ℕ) (y : E) :
    quadSurrogateEval ε τ p₀ q₀ x v g r y =
      ε * ‖y‖ ^ 2 + ⟪quadSurrogateCoeff ε τ p₀ x g r, y⟫_ℝ +
        quadSurrogateConst ε τ q₀ x v g r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [quadSurrogateEval_succ, ih, quadSurrogateCoeff_succ, quadSurrogateConst_succ,
      inner_add_left, real_inner_smul_left, real_inner_smul_left, inner_sub_left,
      real_inner_smul_left, inner_sub_right, norm_sub_sq_real, real_inner_comm (x r) y]
    ring

/-- Function-level identification of `Optimization.quadSurrogateEval` with `Optimization.qQuad`. -/
theorem quadSurrogateEval_eq_qQuad (ε : ℝ) (τ : ℕ → ℝ) (p₀ : E) (q₀ : ℝ)
    (x : ℕ → E) (v : ℕ → ℝ) (g : ℕ → E) (r : ℕ) :
    quadSurrogateEval ε τ p₀ q₀ x v g r =
      qQuad ε (quadSurrogateCoeff ε τ p₀ x g r) (quadSurrogateConst ε τ q₀ x v g r) := by
  ext y
  exact quadSurrogateEval_eq_quadratic ε τ p₀ q₀ x v g r y

/-- Minorization preservation: if `0 < τ k` and `τ k ≤ 1` for all `k`, and if both the initial
surrogate and each local quadratic model minorize `F : E → ℝ`, then
`quadSurrogateEval ... r y ≤ F y` for all `r` and `y`. -/
theorem quadSurrogateEval_le_of_minorant {ε : ℝ} {τ : ℕ → ℝ}
    (hτ_pos : ∀ k : ℕ, 0 < τ k) (hτ_le : ∀ k : ℕ, τ k ≤ 1)
    {p₀ : E} {q₀ : ℝ} {x : ℕ → E} {v : ℕ → ℝ} {g : ℕ → E} {F : E → ℝ}
    (h₀ : ∀ y : E, quadSurrogateEval ε τ p₀ q₀ x v g 0 y ≤ F y)
    (hstep : ∀ (k : ℕ) (y : E), v k + ⟪g k, y - x k⟫_ℝ + ε * ‖y - x k‖ ^ 2 ≤ F y)
    (r : ℕ) (y : E) :
    quadSurrogateEval ε τ p₀ q₀ x v g r y ≤ F y := by
  induction r with
  | zero => exact h₀ y
  | succ r ih =>
    rw [quadSurrogateEval_succ]
    have h1 : 0 ≤ 1 - τ r := sub_nonneg.2 (hτ_le r)
    have h2 : 0 ≤ τ r := (hτ_pos r).le
    calc
      (1 - τ r) * quadSurrogateEval ε τ p₀ q₀ x v g r y +
          τ r * (v r + ⟪g r, y - x r⟫_ℝ + ε * ‖y - x r‖ ^ 2)
        ≤ (1 - τ r) * F y + τ r * F y :=
          add_le_add (mul_le_mul_of_nonneg_left ih h1)
            (mul_le_mul_of_nonneg_left (hstep r y) h2)
      _ = F y := by ring

/-- Strict minorization at step `r + 1`: under `0 < τ k` and `τ k ≤ 1`, if the local model at
step `r` strictly minorizes `F` at `y`, then so does `quadSurrogateEval ... (r + 1)` at `y`. -/
theorem quadSurrogateEval_lt_of_strict_minorant {ε : ℝ} {τ : ℕ → ℝ}
    (hτ_pos : ∀ k : ℕ, 0 < τ k) (hτ_le : ∀ k : ℕ, τ k ≤ 1)
    {p₀ : E} {q₀ : ℝ} {x : ℕ → E} {v : ℕ → ℝ} {g : ℕ → E} {F : E → ℝ}
    (h₀ : ∀ y : E, quadSurrogateEval ε τ p₀ q₀ x v g 0 y ≤ F y)
    (hstep : ∀ (k : ℕ) (y : E), v k + ⟪g k, y - x k⟫_ℝ + ε * ‖y - x k‖ ^ 2 ≤ F y)
    {r : ℕ} {y : E}
    (hstrict : v r + ⟪g r, y - x r⟫_ℝ + ε * ‖y - x r‖ ^ 2 < F y) :
    quadSurrogateEval ε τ p₀ q₀ x v g (r + 1) y < F y := by
  rw [quadSurrogateEval_succ]
  have h1 : 0 ≤ 1 - τ r := sub_nonneg.2 (hτ_le r)
  have ihr := quadSurrogateEval_le_of_minorant hτ_pos hτ_le h₀ hstep r y
  calc
    (1 - τ r) * quadSurrogateEval ε τ p₀ q₀ x v g r y +
        τ r * (v r + ⟪g r, y - x r⟫_ℝ + ε * ‖y - x r‖ ^ 2)
      < (1 - τ r) * F y + τ r * F y :=
        add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left ihr h1)
          (mul_lt_mul_of_pos_left hstrict (hτ_pos r))
    _ = F y := by ring

end Surrogates

/-! ### Smoothness, Gradient, and Strong Concavity -/

section Smoothness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Fréchet derivative of `Optimization.qQuad ε p q` at `y`: `innerSL ℝ ((2 * ε) • y + p)`. -/
theorem hasFDerivAt_qQuad (ε : ℝ) (p : E) (q : ℝ) (y : E) :
    HasFDerivAt (qQuad ε p q) (innerSL ℝ ((2 * ε) • y + p)) y := by
  have h1 : HasFDerivAt (fun z : E ↦ ε * ‖z‖ ^ 2) (ε • (2 • innerSL ℝ y)) y := by
    convert ((hasStrictFDerivAt_norm_sq y).hasFDerivAt).const_smul ε using 1
  have h2 : HasFDerivAt (fun z : E ↦ ⟪p, z⟫_ℝ) (innerSL ℝ p) y :=
    (innerSL ℝ p).hasFDerivAt
  have h3 : HasFDerivAt (fun _ : E ↦ q) (0 : E →L[ℝ] ℝ) y :=
    hasFDerivAt_const q y
  have hsum : HasFDerivAt (qQuad ε p q) ((ε • (2 • innerSL ℝ y) + innerSL ℝ p) + 0) y := by
    convert (h1.add h2).add h3 using 1
    ext z
    simp
  refine hsum.congr_fderiv ?_
  ext v
  simp only [add_apply, zero_apply, smul_apply, innerSL_apply_apply, nsmul_eq_mul, smul_eq_mul,
    inner_add_left, real_inner_smul_left]
  ring

/-- Global Fréchet differentiability of `Optimization.qQuad ε p q`. -/
theorem differentiable_qQuad (ε : ℝ) (p : E) (q : ℝ) :
    Differentiable ℝ (qQuad ε p q) :=
  fun y ↦ (hasFDerivAt_qQuad ε p q y).differentiableAt

/-- Hilbert-space gradient of `Optimization.qQuad ε p q` at `y`. -/
theorem hasGradientAt_qQuad [CompleteSpace E] (ε : ℝ) (p : E) (q : ℝ) (y : E) :
    HasGradientAt (qQuad ε p q) ((2 * ε) • y + p) y := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (hasFDerivAt_qQuad ε p q y).congr_fderiv ?_
  ext v
  rfl

/-- Closed-form gradient evaluation `gradient (qQuad ε p q) y = (2 * ε) • y + p`. -/
theorem gradient_qQuad [CompleteSpace E] (ε : ℝ) (p : E) (q : ℝ) (y : E) :
    gradient (qQuad ε p q) y = (2 * ε) • y + p :=
  (hasGradientAt_qQuad ε p q y).gradient

/-- `(2 * (-ε))`-Lipschitz gradient bound for `Optimization.qQuad ε p q` when `ε < 0`. -/
theorem norm_gradient_qQuad_sub_le [CompleteSpace E] {ε : ℝ} (hε : ε < 0)
    (p : E) (q : ℝ) (y z : E) :
    ‖gradient (qQuad ε p q) y - gradient (qQuad ε p q) z‖ ≤ (2 * (-ε)) * ‖y - z‖ := by
  rw [gradient_qQuad, gradient_qQuad]
  have hdiff : ((2 * ε) • y + p) - ((2 * ε) • z + p) = (2 * ε) • (y - z) := by
    rw [smul_sub]
    abel
  rw [hdiff, norm_smul, Real.norm_of_nonpos (by linarith)]
  ring_nf
  exact le_rfl

/-- `(2 * (-ε))`-strong concavity of `Optimization.qQuad ε p q` on `Set.univ`. -/
theorem strongConcaveOn_qQuad (ε : ℝ) (p : E) (q : ℝ) :
    StrongConcaveOn Set.univ (2 * (-ε)) (qQuad ε p q) := by
  rw [strongConcaveOn_iff_convex]
  refine ⟨convex_univ, fun x _ y _ a b _ _ hab ↦ ?_⟩
  simp only [qQuad_apply, smul_eq_mul, inner_add_right, real_inner_smul_right]
  have hq : (a + b) * q = q := by rw [hab, one_mul]
  linarith

/-- Strict concavity of `Optimization.qQuad ε p q` on `Set.univ` when `ε < 0`. -/
theorem strictConcaveOn_qQuad {ε : ℝ} (hε : ε < 0) (p : E) (q : ℝ) :
    StrictConcaveOn ℝ Set.univ (qQuad ε p q) :=
  (strongConcaveOn_qQuad ε p q).strictConcaveOn (by linarith)

/-- Exact second-order Taylor identity for `Optimization.qQuad ε p q` around any base point `z`:
`qQuad ε p q y = qQuad ε p q z + ⟪gradient (qQuad ε p q) z, y - z⟫_ℝ + ε * ‖y - z‖ ^ 2`. -/
theorem qQuad_eq_add_inner_add_sq [CompleteSpace E] (ε : ℝ) (p : E) (q : ℝ) (y z : E) :
    qQuad ε p q y =
      qQuad ε p q z + ⟪gradient (qQuad ε p q) z, y - z⟫_ℝ + ε * ‖y - z‖ ^ 2 := by
  rw [gradient_qQuad, qQuad_apply, qQuad_apply, inner_add_left, real_inner_smul_left,
    inner_sub_right, inner_sub_right, real_inner_self_eq_norm_sq, norm_sub_sq_real,
    real_inner_comm z y]
  ring

/-- Upper quadratic descent / concavity inequality for `Optimization.qQuad ε p q`. -/
theorem qQuad_le_add_inner_add_sq [CompleteSpace E] (ε : ℝ) (p : E) (q : ℝ) (y z : E) :
    qQuad ε p q y ≤
      qQuad ε p q z + ⟪gradient (qQuad ε p q) z, y - z⟫_ℝ + ε * ‖y - z‖ ^ 2 :=
  le_of_eq (qQuad_eq_add_inner_add_sq ε p q y z)

/-- Fréchet derivative of `Optimization.quadSurrogateEval` at `y`. -/
theorem hasFDerivAt_quadSurrogateEval (ε : ℝ) (τ : ℕ → ℝ) (p₀ : E) (q₀ : ℝ)
    (x : ℕ → E) (v : ℕ → ℝ) (g : ℕ → E) (r : ℕ) (y : E) :
    HasFDerivAt (quadSurrogateEval ε τ p₀ q₀ x v g r)
      (innerSL ℝ ((2 * ε) • y + quadSurrogateCoeff ε τ p₀ x g r)) y := by
  rw [quadSurrogateEval_eq_qQuad]
  exact hasFDerivAt_qQuad ε (quadSurrogateCoeff ε τ p₀ x g r)
    (quadSurrogateConst ε τ q₀ x v g r) y

/-- Global Fréchet differentiability of `Optimization.quadSurrogateEval`. -/
theorem differentiable_quadSurrogateEval (ε : ℝ) (τ : ℕ → ℝ) (p₀ : E) (q₀ : ℝ)
    (x : ℕ → E) (v : ℕ → ℝ) (g : ℕ → E) (r : ℕ) :
    Differentiable ℝ (quadSurrogateEval ε τ p₀ q₀ x v g r) :=
  fun y ↦ (hasFDerivAt_quadSurrogateEval ε τ p₀ q₀ x v g r y).differentiableAt

/-- Hilbert-space gradient relation for `Optimization.quadSurrogateEval` at `y`. -/
theorem hasGradientAt_quadSurrogateEval [CompleteSpace E] (ε : ℝ) (τ : ℕ → ℝ) (p₀ : E) (q₀ : ℝ)
    (x : ℕ → E) (v : ℕ → ℝ) (g : ℕ → E) (r : ℕ) (y : E) :
    HasGradientAt (quadSurrogateEval ε τ p₀ q₀ x v g r)
      ((2 * ε) • y + quadSurrogateCoeff ε τ p₀ x g r) y := by
  rw [quadSurrogateEval_eq_qQuad]
  exact hasGradientAt_qQuad ε (quadSurrogateCoeff ε τ p₀ x g r)
    (quadSurrogateConst ε τ q₀ x v g r) y

/-- Closed-form gradient of `Optimization.quadSurrogateEval`:
`gradient (quadSurrogateEval ε τ p₀ q₀ x v g r) y = (2 * ε) • y + quadSurrogateCoeff ... r`. -/
theorem gradient_quadSurrogateEval [CompleteSpace E] (ε : ℝ) (τ : ℕ → ℝ) (p₀ : E) (q₀ : ℝ)
    (x : ℕ → E) (v : ℕ → ℝ) (g : ℕ → E) (r : ℕ) (y : E) :
    gradient (quadSurrogateEval ε τ p₀ q₀ x v g r) y =
      (2 * ε) • y + quadSurrogateCoeff ε τ p₀ x g r :=
  (hasGradientAt_quadSurrogateEval ε τ p₀ q₀ x v g r y).gradient

/-- `(2 * (-ε))`-Lipschitz gradient bound for `Optimization.quadSurrogateEval` when `ε < 0`. -/
theorem norm_gradient_quadSurrogateEval_sub_le [CompleteSpace E] {ε : ℝ} (hε : ε < 0)
    (τ : ℕ → ℝ) (p₀ : E) (q₀ : ℝ) (x : ℕ → E) (v : ℕ → ℝ) (g : ℕ → E) (r : ℕ) (y z : E) :
    ‖gradient (quadSurrogateEval ε τ p₀ q₀ x v g r) y -
      gradient (quadSurrogateEval ε τ p₀ q₀ x v g r) z‖ ≤ (2 * (-ε)) * ‖y - z‖ := by
  rw [quadSurrogateEval_eq_qQuad]
  exact norm_gradient_qQuad_sub_le hε (quadSurrogateCoeff ε τ p₀ x g r)
    (quadSurrogateConst ε τ q₀ x v g r) y z

/-- Bundled `LipschitzWith` gradient continuity for `Optimization.quadSurrogateEval` when
`ε < 0`. -/
theorem lipschitzWith_gradient_quadSurrogateEval [CompleteSpace E] {ε : ℝ} (hε : ε < 0)
    (τ : ℕ → ℝ) (p₀ : E) (q₀ : ℝ) (x : ℕ → E) (v : ℕ → ℝ) (g : ℕ → E) (r : ℕ) :
    LipschitzWith ⟨2 * (-ε), by linarith⟩ (gradient (quadSurrogateEval ε τ p₀ q₀ x v g r)) := by
  refine LipschitzWith.of_dist_le_mul fun y z ↦ ?_
  simp only [dist_eq_norm]
  exact norm_gradient_quadSurrogateEval_sub_le hε τ p₀ q₀ x v g r y z

/-- `(2 * (-ε))`-strong concavity of `Optimization.quadSurrogateEval` on `Set.univ`. -/
theorem strongConcaveOn_quadSurrogateEval (ε : ℝ) (τ : ℕ → ℝ) (p₀ : E) (q₀ : ℝ)
    (x : ℕ → E) (v : ℕ → ℝ) (g : ℕ → E) (r : ℕ) :
    StrongConcaveOn Set.univ (2 * (-ε)) (quadSurrogateEval ε τ p₀ q₀ x v g r) := by
  rw [quadSurrogateEval_eq_qQuad]
  exact strongConcaveOn_qQuad ε (quadSurrogateCoeff ε τ p₀ x g r)
    (quadSurrogateConst ε τ q₀ x v g r)

/-- Strict concavity of `Optimization.quadSurrogateEval` on `Set.univ` when `ε < 0`. -/
theorem strictConcaveOn_quadSurrogateEval {ε : ℝ} (hε : ε < 0) (τ : ℕ → ℝ) (p₀ : E) (q₀ : ℝ)
    (x : ℕ → E) (v : ℕ → ℝ) (g : ℕ → E) (r : ℕ) :
    StrictConcaveOn ℝ Set.univ (quadSurrogateEval ε τ p₀ q₀ x v g r) :=
  (strongConcaveOn_quadSurrogateEval ε τ p₀ q₀ x v g r).strictConcaveOn (by linarith)

/-- Concavity of `Optimization.quadSurrogateEval` on `Set.univ` when `ε < 0`. -/
theorem concaveOn_quadSurrogateEval {ε : ℝ} (hε : ε < 0) (τ : ℕ → ℝ) (p₀ : E) (q₀ : ℝ)
    (x : ℕ → E) (v : ℕ → ℝ) (g : ℕ → E) (r : ℕ) :
    ConcaveOn ℝ Set.univ (quadSurrogateEval ε τ p₀ q₀ x v g r) :=
  (strongConcaveOn_quadSurrogateEval ε τ p₀ q₀ x v g r).concaveOn fun _ ↦ by
    have : 0 ≤ 2 * (-ε) := by linarith
    positivity

/-- Exact quadratic expansion of `Optimization.quadSurrogateEval` around any point `z`. -/
theorem quadSurrogateEval_eq_add_inner_add_sq [CompleteSpace E] (ε : ℝ) (τ : ℕ → ℝ)
    (p₀ : E) (q₀ : ℝ) (x : ℕ → E) (v : ℕ → ℝ) (g : ℕ → E) (r : ℕ) (y z : E) :
    quadSurrogateEval ε τ p₀ q₀ x v g r y =
      quadSurrogateEval ε τ p₀ q₀ x v g r z +
        ⟪gradient (quadSurrogateEval ε τ p₀ q₀ x v g r) z, y - z⟫_ℝ + ε * ‖y - z‖ ^ 2 := by
  rw [quadSurrogateEval_eq_qQuad]
  exact qQuad_eq_add_inner_add_sq ε (quadSurrogateCoeff ε τ p₀ x g r)
    (quadSurrogateConst ε τ q₀ x v g r) y z

/-- Upper quadratic descent / strong-concavity inequality for `Optimization.quadSurrogateEval`:
`f_r(y) ≤ f_r(z) + ⟪∇f_r(z), y - z⟫_ℝ + ε * ‖y - z‖ ^ 2`. -/
theorem quadSurrogateEval_le_add_inner_add_sq [CompleteSpace E] (ε : ℝ) (τ : ℕ → ℝ)
    (p₀ : E) (q₀ : ℝ) (x : ℕ → E) (v : ℕ → ℝ) (g : ℕ → E) (r : ℕ) (y z : E) :
    quadSurrogateEval ε τ p₀ q₀ x v g r y ≤
      quadSurrogateEval ε τ p₀ q₀ x v g r z +
        ⟪gradient (quadSurrogateEval ε τ p₀ q₀ x v g r) z, y - z⟫_ℝ + ε * ‖y - z‖ ^ 2 :=
  le_of_eq (quadSurrogateEval_eq_add_inner_add_sq ε τ p₀ q₀ x v g r y z)

/-- First-order concave supporting hyperplane inequality for `Optimization.quadSurrogateEval` when
`ε < 0`. -/
theorem quadSurrogateEval_le_add_inner [CompleteSpace E] {ε : ℝ} (hε : ε < 0) (τ : ℕ → ℝ)
    (p₀ : E) (q₀ : ℝ) (x : ℕ → E) (v : ℕ → ℝ) (g : ℕ → E) (r : ℕ) (y z : E) :
    quadSurrogateEval ε τ p₀ q₀ x v g r y ≤
      quadSurrogateEval ε τ p₀ q₀ x v g r z +
        ⟪gradient (quadSurrogateEval ε τ p₀ q₀ x v g r) z, y - z⟫_ℝ := by
  have hle := quadSurrogateEval_le_add_inner_add_sq ε τ p₀ q₀ x v g r y z
  have hneg : ε * ‖y - z‖ ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hε.le (sq_nonneg _)
  linarith

end Smoothness

/-! ### Closed-Ball Level Sets, Open-Set Non-Attainment, and Radial-Projection Maximizer -/

section BallMax

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Completing the square for `Optimization.qQuad ε p q` around the unconstrained stationary
point `c = -(1 / (2 * ε)) • p` for any `ε ≠ 0`. -/
theorem qQuad_eq_sub_sq {ε : ℝ} (hε : ε ≠ 0) (p : E) (q : ℝ) (y : E) :
    qQuad ε p q y = ε * ‖y - (-(1 / (2 * ε)) • p)‖ ^ 2 + (q - ‖p‖ ^ 2 / (4 * ε)) := by
  rw [qQuad_apply, norm_sub_sq_real, norm_smul, norm_neg, Real.norm_eq_abs,
    real_inner_smul_right, real_inner_comm y p]
  have hε2 : 2 * ε ≠ 0 := mul_ne_zero two_ne_zero hε
  have hε4 : 4 * ε ≠ 0 := mul_ne_zero (by norm_num) hε
  have habs : (|1 / (2 * ε)|) ^ 2 = (1 / (2 * ε)) ^ 2 := sq_abs _
  rw [mul_pow, habs]
  field_simp [hε, hε2, hε4]
  ring

/-- Distance characterization of membership in a nonempty closed superlevel set
`{y : E | η ≤ qQuad ε p q y}` when `ε < 0` and `0 ≤ (q - ‖p‖ ^ 2 / (4 * ε) - η) / (-ε)`. -/
theorem mem_levelSet_qQuad_iff_dist_le {ε : ℝ} (hε : ε < 0) (p : E) (q η : ℝ)
    (hΔ : 0 ≤ (q - ‖p‖ ^ 2 / (4 * ε) - η) / (-ε)) (y : E) :
    η ≤ qQuad ε p q y ↔
      dist y (-(1 / (2 * ε)) • p) ≤ Real.sqrt ((q - ‖p‖ ^ 2 / (4 * ε) - η) / (-ε)) := by
  have hpos : 0 < -ε := neg_pos.2 hε
  rw [qQuad_eq_sub_sq hε.ne p q y, dist_eq_norm]
  set Δ := (q - ‖p‖ ^ 2 / (4 * ε) - η) / (-ε)
  have hiff1 : η ≤ ε * ‖y - (-(1 / (2 * ε)) • p)‖ ^ 2 + (q - ‖p‖ ^ 2 / (4 * ε)) ↔
      ‖y - (-(1 / (2 * ε)) • p)‖ ^ 2 ≤ Δ := by
    rw [le_div_iff₀ hpos]
    constructor <;> intro h <;> linarith
  rw [hiff1]
  have hsqrt_sq : (Real.sqrt Δ) ^ 2 = Δ := Real.sq_sqrt hΔ
  constructor
  · intro h
    rw [← hsqrt_sq] at h
    exact le_of_sq_le_sq h (Real.sqrt_nonneg Δ)
  · intro h
    calc
      ‖y - (-(1 / (2 * ε)) • p)‖ ^ 2 ≤ (Real.sqrt Δ) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h 2
      _ = Δ := hsqrt_sq

/-- Closed superlevel sets `{y : E | η ≤ qQuad ε p q y}` of a strictly concave quadratic (`ε < 0`)
equal closed metric balls `Metric.closedBall (-(1 / (2 * ε)) • p) R` whenever
`0 ≤ (q - ‖p‖ ^ 2 / (4 * ε) - η) / (-ε)`. -/
theorem levelSet_qQuad_eq_closedBall {ε : ℝ} (hε : ε < 0) (p : E) (q η : ℝ)
    (hΔ : 0 ≤ (q - ‖p‖ ^ 2 / (4 * ε) - η) / (-ε)) :
    {y : E | η ≤ qQuad ε p q y} =
      Metric.closedBall (-(1 / (2 * ε)) • p) (Real.sqrt ((q - ‖p‖ ^ 2 / (4 * ε) - η) / (-ε))) := by
  ext y
  exact mem_levelSet_qQuad_iff_dist_le hε p q η hΔ y

/-- Closed superlevel sets `{y : E | η ≤ qQuad ε p q y}` are empty when
`(q - ‖p‖ ^ 2 / (4 * ε) - η) / (-ε) < 0` and `ε < 0`. -/
theorem levelSet_qQuad_eq_empty {ε : ℝ} (hε : ε < 0) (p : E) (q η : ℝ)
    (hΔ : (q - ‖p‖ ^ 2 / (4 * ε) - η) / (-ε) < 0) :
    {y : E | η ≤ qQuad ε p q y} = ∅ := by
  ext y
  simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
  have hpos : 0 < -ε := neg_pos.2 hε
  have hlt : q - ‖p‖ ^ 2 / (4 * ε) - η < 0 := by
    by_contra! hge
    exact not_le_of_gt hΔ (div_nonneg hge hpos.le)
  rw [qQuad_eq_sub_sq hε.ne p q y]
  have hsq : ε * ‖y - (-(1 / (2 * ε)) • p)‖ ^ 2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hε.le (sq_nonneg _)
  linarith

/-- Nonemptiness characterization of closed superlevel sets `{y : E | η ≤ qQuad ε p q y}` for
`ε < 0`. -/
theorem nonempty_levelSet_qQuad_iff {ε : ℝ} (hε : ε < 0) (p : E) (q η : ℝ) :
    ({y : E | η ≤ qQuad ε p q y}).Nonempty ↔
      0 ≤ (q - ‖p‖ ^ 2 / (4 * ε) - η) / (-ε) := by
  constructor
  · intro hne
    by_contra! hlt
    rw [levelSet_qQuad_eq_empty hε p q η hlt] at hne
    exact not_nonempty_empty hne
  · intro hΔ
    rw [levelSet_qQuad_eq_closedBall hε p q η hΔ]
    exact Metric.nonempty_closedBall.2 (Real.sqrt_nonneg _)

/-- Nonemptiness characterization of open superlevel sets `{y : E | η < qQuad ε p q y}` for
`ε < 0`. -/
theorem nonempty_open_levelSet_qQuad_iff {ε : ℝ} (hε : ε < 0) (p : E) (q η : ℝ) :
    ({y : E | η < qQuad ε p q y}).Nonempty ↔ η < q - ‖p‖ ^ 2 / (4 * ε) := by
  constructor
  · rintro ⟨y, hy⟩
    simp only [mem_ofPred_eq] at hy
    rw [qQuad_eq_sub_sq hε.ne p q y] at hy
    have hsq : ε * ‖y - (-(1 / (2 * ε)) • p)‖ ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hε.le (sq_nonneg _)
    linarith
  · intro hlt
    refine ⟨-(1 / (2 * ε)) • p, ?_⟩
    simp only [mem_ofPred_eq]
    rw [qQuad_eq_sub_sq hε.ne p q]
    simpa using hlt

private lemma continuous_qQuad (ε : ℝ) (p : E) (q : ℝ) : Continuous (qQuad ε p q) := by
  unfold qQuad
  fun_prop

/-- Strict improvement along the segment toward the unconstrained center `c₀` inside any open
quadratic superlevel set `{y : E | η < qQuad ε₁ p₁ q₁ y}` when `c₀` lies outside
(`qQuad ε₁ p₁ q₁ c₀ ≤ η`). -/
theorem exists_gt_of_mem_open_levelSet_qQuad {ε₀ ε₁ : ℝ} (hε₀ : ε₀ < 0)
    (p₀ p₁ : E) (q₀ q₁ η : ℝ)
    (hc₀ : qQuad ε₁ p₁ q₁ (-(1 / (2 * ε₀)) • p₀) ≤ η)
    {y : E} (hy : y ∈ {y : E | η < qQuad ε₁ p₁ q₁ y}) :
    ∃ y' ∈ {y : E | η < qQuad ε₁ p₁ q₁ y}, qQuad ε₀ p₀ q₀ y < qQuad ε₀ p₀ q₀ y' := by
  set c₀ := -(1 / (2 * ε₀)) • p₀
  have hy_lt : η < qQuad ε₁ p₁ q₁ y := hy
  have hy_ne : y ≠ c₀ := by
    intro h_eq
    rw [h_eq] at hy_lt
    linarith
  let γ : ℝ → E := fun t ↦ (1 - t) • y + t • c₀
  have hγ_cont : Continuous (fun t : ℝ ↦ qQuad ε₁ p₁ q₁ (γ t)) :=
    (continuous_qQuad ε₁ p₁ q₁).comp (by unfold γ; fun_prop)
  have hγ0 : qQuad ε₁ p₁ q₁ (γ 0) = qQuad ε₁ p₁ q₁ y := by simp [γ]
  have hev : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), η < qQuad ε₁ p₁ q₁ (γ t) := by
    have hcat : ContinuousAt (fun t : ℝ ↦ qQuad ε₁ p₁ q₁ (γ t)) 0 := hγ_cont.continuousAt
    rw [ContinuousAt, hγ0] at hcat
    exact hcat.eventually (Ioi_mem_nhds hy_lt)
  have hmem_Ioo : Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT zero_lt_one
  have hev_gt : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t ∈ Ioo (0 : ℝ) 1 ∧ η < qQuad ε₁ p₁ q₁ (γ t) :=
    Filter.inter_mem hmem_Ioo (nhdsWithin_le_nhds hev)
  obtain ⟨t, ht_Ioo, ht_mem⟩ := hev_gt.exists
  refine ⟨γ t, ht_mem, ?_⟩
  rw [qQuad_eq_sub_sq hε₀.ne p₀ q₀ y, qQuad_eq_sub_sq hε₀.ne p₀ q₀ (γ t)]
  have hsub : γ t - c₀ = (1 - t) • (y - c₀) := by
    dsimp only [γ]
    module
  have h1t_pos : 0 < 1 - t := sub_pos.2 ht_Ioo.2
  have h1t_lt : 1 - t < 1 := by linarith [ht_Ioo.1]
  have hnorm_pos : 0 < ‖y - c₀‖ := norm_pos_iff.2 (sub_ne_zero.2 hy_ne)
  have hnorm_sq_lt : ‖γ t - c₀‖ ^ 2 < ‖y - c₀‖ ^ 2 := by
    rw [hsub, norm_smul, Real.norm_of_nonneg h1t_pos.le, mul_pow]
    have hsq_lt : (1 - t) ^ 2 < 1 := by nlinarith
    nlinarith [sq_pos_of_pos hnorm_pos]
  nlinarith

/-- Non-attainment on open superlevel sets: if `ε₀ < 0` and the unconstrained center
`c₀ = -(1 / (2 * ε₀)) • p₀` of `qQuad ε₀ p₀ q₀` satisfies `qQuad ε₁ p₁ q₁ c₀ ≤ η`, then
`qQuad ε₀ p₀ q₀` admits no maximizer on `{y : E | η < qQuad ε₁ p₁ q₁ y}`. -/
theorem not_exists_isMaxOn_open_levelSet_qQuad {ε₀ ε₁ : ℝ} (hε₀ : ε₀ < 0)
    (p₀ p₁ : E) (q₀ q₁ η : ℝ)
    (hc₀ : qQuad ε₁ p₁ q₁ (-(1 / (2 * ε₀)) • p₀) ≤ η) :
    ¬ ∃ y ∈ {y : E | η < qQuad ε₁ p₁ q₁ y},
      IsMaxOn (qQuad ε₀ p₀ q₀) {y : E | η < qQuad ε₁ p₁ q₁ y} y := by
  rintro ⟨y, hy, hmax⟩
  obtain ⟨y', hy', hgt⟩ := exists_gt_of_mem_open_levelSet_qQuad hε₀ p₀ p₁ q₀ q₁ η hc₀ hy
  exact not_le_of_gt hgt (hmax hy')

/-- Explicit closed-form radial-projection maximizer of `y ↦ ε₀ * ‖y‖ ^ 2 + ⟪p₀, y⟫_ℝ + q₀`
(`ε₀ < 0`) over `Metric.closedBall c₁ R` (`0 ≤ R`), obtained by radially projecting the
unconstrained center `c₀ = -(1 / (2 * ε₀)) • p₀` onto `Metric.closedBall c₁ R`. -/
noncomputable def qQuadBallMax (ε₀ : ℝ) (p₀ : E) (c₁ : E) (R : ℝ) : E :=
  let c₀ := -(1 / (2 * ε₀)) • p₀
  if ‖c₀ - c₁‖ ≤ R then c₀ else c₁ + (R / ‖c₀ - c₁‖) • (c₀ - c₁)

/-- Defining formula for `Optimization.qQuadBallMax`. -/
theorem qQuadBallMax_def (ε₀ : ℝ) (p₀ : E) (c₁ : E) (R : ℝ) :
    qQuadBallMax ε₀ p₀ c₁ R =
      let c₀ := -(1 / (2 * ε₀)) • p₀
      if ‖c₀ - c₁‖ ≤ R then c₀ else c₁ + (R / ‖c₀ - c₁‖) • (c₀ - c₁) := rfl

/-- Interior regime of `Optimization.qQuadBallMax`: when `‖-(1 / (2 * ε₀)) • p₀ - c₁‖ ≤ R`, the
constrained maximizer coincides with the unconstrained center `-(1 / (2 * ε₀)) • p₀`. -/
theorem qQuadBallMax_of_norm_sub_le {ε₀ : ℝ} {p₀ c₁ : E} {R : ℝ}
    (h : ‖-(1 / (2 * ε₀)) • p₀ - c₁‖ ≤ R) :
    qQuadBallMax ε₀ p₀ c₁ R = -(1 / (2 * ε₀)) • p₀ := by
  rw [qQuadBallMax_def]
  exact ite_eq_left_iff.2 fun hnot ↦ absurd h hnot

/-- Boundary regime of `Optimization.qQuadBallMax`: when `R < ‖-(1 / (2 * ε₀)) • p₀ - c₁‖`, the
constrained maximizer radially projects onto the sphere of radius `R` around `c₁`. -/
theorem qQuadBallMax_of_lt_norm_sub {ε₀ : ℝ} {p₀ c₁ : E} {R : ℝ}
    (h : R < ‖-(1 / (2 * ε₀)) • p₀ - c₁‖) :
    qQuadBallMax ε₀ p₀ c₁ R =
      c₁ + (R / ‖-(1 / (2 * ε₀)) • p₀ - c₁‖) • (-(1 / (2 * ε₀)) • p₀ - c₁) := by
  rw [qQuadBallMax_def]
  exact ite_eq_right_iff.2 fun hle ↦ absurd hle (not_le.2 h)

/-- On a zero-radius ball `Metric.closedBall c₁ 0`, `Optimization.qQuadBallMax` returns `c₁`. -/
@[simp, grind =]
theorem qQuadBallMax_zero_radius (ε₀ : ℝ) (p₀ c₁ : E) :
    qQuadBallMax ε₀ p₀ c₁ 0 = c₁ := by
  rw [qQuadBallMax_def]
  dsimp only
  split_ifs with h
  · have h0 : ‖-(1 / (2 * ε₀)) • p₀ - c₁‖ = 0 := le_antisymm h (norm_nonneg _)
    exact sub_eq_zero.1 (norm_eq_zero.1 h0)
  · simp

/-- When the ball center equals the unconstrained center `-((ε₀⁻¹ * 2⁻¹) • p₀)`,
`Optimization.qQuadBallMax` returns that common center. -/
@[simp, grind =]
theorem qQuadBallMax_center (ε₀ : ℝ) (p₀ : E) (R : ℝ) :
    qQuadBallMax ε₀ p₀ (-((ε₀⁻¹ * 2⁻¹) • p₀)) R = -((ε₀⁻¹ * 2⁻¹) • p₀) := by
  rw [qQuadBallMax_def]
  dsimp only
  split_ifs <;> simp

/-- Feasibility of `Optimization.qQuadBallMax` in `Metric.closedBall c₁ R` for `0 ≤ R`. -/
theorem qQuadBallMax_mem_closedBall (ε₀ : ℝ) (p₀ c₁ : E) {R : ℝ} (hR : 0 ≤ R) :
    qQuadBallMax ε₀ p₀ c₁ R ∈ Metric.closedBall c₁ R := by
  rw [mem_closedBall_iff_norm, qQuadBallMax_def]
  dsimp only
  split_ifs with h
  · exact h
  · have hlt : R < ‖-(1 / (2 * ε₀)) • p₀ - c₁‖ := not_le.1 h
    have hpos : 0 < ‖-(1 / (2 * ε₀)) • p₀ - c₁‖ := hR.trans_lt hlt
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (div_nonneg hR hpos.le),
      div_mul_cancel₀ _ hpos.ne']

private lemma norm_qQuadBallMax_sub_sq_add_norm_sq_le (ε₀ : ℝ) (p₀ c₁ : E)
    {R : ℝ} (hR : 0 ≤ R) {y : E} (hy : y ∈ Metric.closedBall c₁ R) :
    ‖qQuadBallMax ε₀ p₀ c₁ R - (-(1 / (2 * ε₀)) • p₀)‖ ^ 2 +
      ‖y - qQuadBallMax ε₀ p₀ c₁ R‖ ^ 2 ≤
        ‖y - (-(1 / (2 * ε₀)) • p₀)‖ ^ 2 := by
  rw [mem_closedBall_iff_norm] at hy
  set c₀ := -(1 / (2 * ε₀)) • p₀
  set yStar := qQuadBallMax ε₀ p₀ c₁ R
  by_cases hc : ‖c₀ - c₁‖ ≤ R
  · have hyStar : yStar = c₀ := qQuadBallMax_of_norm_sub_le hc
    rw [hyStar, sub_self, norm_zero]
    ring_nf
    exact le_rfl
  · have hlt : R < ‖c₀ - c₁‖ := not_le.1 hc
    have hpos : 0 < ‖c₀ - c₁‖ := hR.trans_lt hlt
    have hyStar : yStar = c₁ + (R / ‖c₀ - c₁‖) • (c₀ - c₁) := qQuadBallMax_of_lt_norm_sub hlt
    have hc₀_sub : c₀ - yStar = (1 - R / ‖c₀ - c₁‖) • (c₀ - c₁) := by
      rw [hyStar, sub_smul, one_smul]
      abel
    have hcs : ⟪c₀ - c₁, y - yStar⟫_ℝ ≤ 0 := by
      have hy_sub : y - yStar = (y - c₁) - (R / ‖c₀ - c₁‖) • (c₀ - c₁) := by
        rw [hyStar]
        abel
      rw [hy_sub, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, sq,
        ← mul_assoc, div_mul_cancel₀ _ hpos.ne']
      have hin := (real_inner_le_norm (c₀ - c₁) (y - c₁)).trans
        (mul_le_mul_of_nonneg_left hy (norm_nonneg (c₀ - c₁)))
      linarith
    have hvi : ⟪c₀ - yStar, y - yStar⟫_ℝ ≤ 0 := by
      rw [hc₀_sub, real_inner_smul_left]
      exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 ((div_le_one hpos).2 hlt.le)) hcs
    have hexp : ‖y - c₀‖ ^ 2 = ‖y - yStar‖ ^ 2 + 2 * ⟪y - yStar, yStar - c₀⟫_ℝ +
        ‖yStar - c₀‖ ^ 2 := by
      simpa only [sub_add_sub_cancel] using norm_add_sq_real (y - yStar) (yStar - c₀)
    have hvi' : 0 ≤ ⟪y - yStar, yStar - c₀⟫_ℝ := by
      rw [real_inner_comm, show yStar - c₀ = -(c₀ - yStar) by abel, inner_neg_left]
      linarith
    linarith

/-- Quadratic optimality gap on `Metric.closedBall c₁ R`: for `ε₀ < 0` and `0 ≤ R`, every
`y ∈ Metric.closedBall c₁ R` satisfies
`qQuad ε₀ p₀ q₀ y ≤ qQuad ε₀ p₀ q₀ (qQuadBallMax ...) + ε₀ * ‖y - qQuadBallMax ...‖ ^ 2`. -/
theorem qQuad_le_qQuadBallMax_add_mul_norm_sq {ε₀ : ℝ} (hε₀ : ε₀ < 0) (p₀ : E) (q₀ : ℝ)
    (c₁ : E) {R : ℝ} (hR : 0 ≤ R) {y : E} (hy : y ∈ Metric.closedBall c₁ R) :
    qQuad ε₀ p₀ q₀ y ≤
      qQuad ε₀ p₀ q₀ (qQuadBallMax ε₀ p₀ c₁ R) +
        ε₀ * ‖y - qQuadBallMax ε₀ p₀ c₁ R‖ ^ 2 := by
  rw [qQuad_eq_sub_sq hε₀.ne p₀ q₀ y, qQuad_eq_sub_sq hε₀.ne p₀ q₀ (qQuadBallMax ε₀ p₀ c₁ R)]
  have hpyth := norm_qQuadBallMax_sub_sq_add_norm_sq_le ε₀ p₀ c₁ hR hy
  have hmul : ε₀ * ‖y - (-(1 / (2 * ε₀)) • p₀)‖ ^ 2 ≤
      ε₀ * (‖qQuadBallMax ε₀ p₀ c₁ R - (-(1 / (2 * ε₀)) • p₀)‖ ^ 2 +
        ‖y - qQuadBallMax ε₀ p₀ c₁ R‖ ^ 2) :=
    mul_le_mul_of_nonpos_left hpyth hε₀.le
  linarith

/-- Global optimality of `Optimization.qQuadBallMax ε₀ p₀ c₁ R` for `qQuad ε₀ p₀ q₀` on
`Metric.closedBall c₁ R` when `ε₀ < 0` and `0 ≤ R`. -/
theorem isMaxOn_qQuadBallMax_closedBall {ε₀ : ℝ} (hε₀ : ε₀ < 0) (p₀ : E) (q₀ : ℝ)
    (c₁ : E) {R : ℝ} (hR : 0 ≤ R) :
    IsMaxOn (qQuad ε₀ p₀ q₀) (Metric.closedBall c₁ R) (qQuadBallMax ε₀ p₀ c₁ R) := by
  intro y hy
  simp only [mem_ofPred_eq]
  have hgap := qQuad_le_qQuadBallMax_add_mul_norm_sq hε₀ p₀ q₀ c₁ hR hy
  have hneg : ε₀ * ‖y - qQuadBallMax ε₀ p₀ c₁ R‖ ^ 2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hε₀.le (sq_nonneg _)
  linarith

/-- Uniqueness of the closed-ball maximizer: any `y ∈ Metric.closedBall c₁ R` maximizing
`qQuad ε₀ p₀ q₀` (`ε₀ < 0`, `0 ≤ R`) equals `Optimization.qQuadBallMax ε₀ p₀ c₁ R`. -/
theorem eq_qQuadBallMax_of_isMaxOn_closedBall {ε₀ : ℝ} (hε₀ : ε₀ < 0) (p₀ : E) (q₀ : ℝ)
    (c₁ : E) {R : ℝ} (hR : 0 ≤ R) {y : E} (hy : y ∈ Metric.closedBall c₁ R)
    (hmax : IsMaxOn (qQuad ε₀ p₀ q₀) (Metric.closedBall c₁ R) y) :
    y = qQuadBallMax ε₀ p₀ c₁ R := by
  have hgap := qQuad_le_qQuadBallMax_add_mul_norm_sq hε₀ p₀ q₀ c₁ hR hy
  have hle : qQuad ε₀ p₀ q₀ (qQuadBallMax ε₀ p₀ c₁ R) ≤ qQuad ε₀ p₀ q₀ y :=
    hmax (qQuadBallMax_mem_closedBall ε₀ p₀ c₁ hR)
  have hnonneg : 0 ≤ ε₀ * ‖y - qQuadBallMax ε₀ p₀ c₁ R‖ ^ 2 := by linarith
  have hsq_nonpos : ‖y - qQuadBallMax ε₀ p₀ c₁ R‖ ^ 2 ≤ 0 :=
    nonpos_of_mul_nonneg_right hnonneg hε₀
  have h0 : ‖y - qQuadBallMax ε₀ p₀ c₁ R‖ = 0 :=
    le_antisymm (by nlinarith [norm_nonneg (y - qQuadBallMax ε₀ p₀ c₁ R)]) (norm_nonneg _)
  exact sub_eq_zero.1 (norm_eq_zero.1 h0)

/-- Existence and uniqueness of the maximizer of `qQuad ε₀ p₀ q₀` on `Metric.closedBall c₁ R` for
`ε₀ < 0` and `0 ≤ R`. -/
theorem unique_isMaxOn_qQuadBallMax_closedBall {ε₀ : ℝ} (hε₀ : ε₀ < 0) (p₀ : E) (q₀ : ℝ)
    (c₁ : E) {R : ℝ} (hR : 0 ≤ R) :
    ∃! y ∈ Metric.closedBall c₁ R, IsMaxOn (qQuad ε₀ p₀ q₀) (Metric.closedBall c₁ R) y := by
  refine ⟨qQuadBallMax ε₀ p₀ c₁ R,
    ⟨qQuadBallMax_mem_closedBall ε₀ p₀ c₁ hR, isMaxOn_qQuadBallMax_closedBall hε₀ p₀ q₀ c₁ hR⟩,
    ?_⟩
  rintro y ⟨hy, hmax⟩
  exact eq_qQuadBallMax_of_isMaxOn_closedBall hε₀ p₀ q₀ c₁ hR hy hmax

/-- Closed-form maximizer of `Optimization.quadSurrogateEval` over `Metric.closedBall c₁ R`
(`ε < 0`, `0 ≤ R`). -/
theorem isMaxOn_qQuadBallMax_quadSurrogateEval_closedBall {ε : ℝ} (hε : ε < 0)
    (τ : ℕ → ℝ) (p₀ : E) (q₀ : ℝ) (x : ℕ → E) (v : ℕ → ℝ) (g : ℕ → E) (r : ℕ)
    (c₁ : E) {R : ℝ} (hR : 0 ≤ R) :
    IsMaxOn (quadSurrogateEval ε τ p₀ q₀ x v g r) (Metric.closedBall c₁ R)
      (qQuadBallMax ε (quadSurrogateCoeff ε τ p₀ x g r) c₁ R) := by
  rw [quadSurrogateEval_eq_qQuad]
  exact isMaxOn_qQuadBallMax_closedBall hε (quadSurrogateCoeff ε τ p₀ x g r)
    (quadSurrogateConst ε τ q₀ x v g r) c₁ hR

/-- Existence and uniqueness of the maximizer of `Optimization.quadSurrogateEval` over any
nonempty closed ball `Metric.closedBall c₁ R` (`ε < 0`, `0 ≤ R`). -/
theorem existsUnique_isMaxOn_quadSurrogateEval_closedBall {ε : ℝ} (hε : ε < 0)
    (τ : ℕ → ℝ) (p₀ : E) (q₀ : ℝ) (x : ℕ → E) (v : ℕ → ℝ) (g : ℕ → E) (r : ℕ)
    (c₁ : E) {R : ℝ} (hR : 0 ≤ R) :
    ∃! y ∈ Metric.closedBall c₁ R,
      IsMaxOn (quadSurrogateEval ε τ p₀ q₀ x v g r) (Metric.closedBall c₁ R) y := by
  rw [quadSurrogateEval_eq_qQuad]
  exact unique_isMaxOn_qQuadBallMax_closedBall hε (quadSurrogateCoeff ε τ p₀ x g r)
    (quadSurrogateConst ε τ q₀ x v g r) c₁ hR

/-- Existence and uniqueness of the maximizer of `Optimization.quadSurrogateEval` over any
nonempty closed quadratic surrogate superlevel set `{y : E | η ≤ quadSurrogateEval ε₁ ... r₁ y}`
when `ε₀ < 0` and `ε₁ < 0`. -/
theorem existsUnique_isMaxOn_quadSurrogateEval_levelSet {ε₀ ε₁ : ℝ} (hε₀ : ε₀ < 0) (hε₁ : ε₁ < 0)
    (τ₀ τ₁ : ℕ → ℝ) (p₀ p₁ : E) (q₀ q₁ : ℝ)
    (x₀ x₁ : ℕ → E) (v₀ v₁ : ℕ → ℝ) (g₀ g₁ : ℕ → E) (r₀ r₁ : ℕ) (η : ℝ)
    (hne : ({y : E | η ≤ quadSurrogateEval ε₁ τ₁ p₁ q₁ x₁ v₁ g₁ r₁ y}).Nonempty) :
    ∃! y ∈ {y : E | η ≤ quadSurrogateEval ε₁ τ₁ p₁ q₁ x₁ v₁ g₁ r₁ y},
      IsMaxOn (quadSurrogateEval ε₀ τ₀ p₀ q₀ x₀ v₀ g₀ r₀)
        {y : E | η ≤ quadSurrogateEval ε₁ τ₁ p₁ q₁ x₁ v₁ g₁ r₁ y} y := by
  have hset_eq : {y : E | η ≤ quadSurrogateEval ε₁ τ₁ p₁ q₁ x₁ v₁ g₁ r₁ y} =
      {y : E | η ≤ qQuad ε₁ (quadSurrogateCoeff ε₁ τ₁ p₁ x₁ g₁ r₁)
        (quadSurrogateConst ε₁ τ₁ q₁ x₁ v₁ g₁ r₁) y} := by
    rw [quadSurrogateEval_eq_qQuad]
  rw [hset_eq] at hne ⊢
  have hΔ := (nonempty_levelSet_qQuad_iff hε₁ (quadSurrogateCoeff ε₁ τ₁ p₁ x₁ g₁ r₁)
    (quadSurrogateConst ε₁ τ₁ q₁ x₁ v₁ g₁ r₁) η).1 hne
  rw [levelSet_qQuad_eq_closedBall hε₁ (quadSurrogateCoeff ε₁ τ₁ p₁ x₁ g₁ r₁)
    (quadSurrogateConst ε₁ τ₁ q₁ x₁ v₁ g₁ r₁) η hΔ]
  exact existsUnique_isMaxOn_quadSurrogateEval_closedBall hε₀ τ₀ p₀ q₀ x₀ v₀ g₀ r₀ _
    (Real.sqrt_nonneg _)

/-- First-order variational inequality necessity: if `z ∈ s` maximizes a differentiable function
`f : E → ℝ` over a convex set `s` in a real Hilbert space, then `⟪gradient f z, y - z⟫_ℝ ≤ 0`
for all `y ∈ s`. -/
theorem inner_gradient_nonpos_of_isMaxOn_convex [CompleteSpace E]
    {f : E → ℝ} {s : Set E} {z : E}
    (hs : Convex ℝ s) (hz : z ∈ s) (hmax : IsMaxOn f s z)
    (hf : DifferentiableAt ℝ f z) {y : E} (hy : y ∈ s) :
    ⟪gradient f z, y - z⟫_ℝ ≤ 0 := by
  have hloc : IsLocalMaxOn f s z := hmax.isLocalMaxOn
  have hfd : HasFDerivWithinAt f (InnerProductSpace.toDual ℝ E (gradient f z)) s z :=
    hf.hasGradientAt.hasFDerivAt.hasFDerivWithinAt
  have htan : y - z ∈ posTangentConeAt s z :=
    sub_mem_posTangentConeAt_of_segment_subset (hs.segment_subset hz hy)
  exact hloc.hasFDerivWithinAt_nonpos hfd htan

/-- First-order variational inequality sufficiency for concave functions: if `f` is concave on a
convex set `s`, differentiable at `z ∈ s`, and `⟪gradient f z, y - z⟫_ℝ ≤ 0` for all `y ∈ s`,
then `z` maximizes `f` on `s`. -/
theorem isMaxOn_of_concaveOn_of_inner_gradient_nonpos [CompleteSpace E]
    {f : E → ℝ} {s : Set E} {z : E}
    (hf_conc : ConcaveOn ℝ s f) (hz : z ∈ s) (hf_diff : DifferentiableAt ℝ f z)
    (hvi : ∀ y ∈ s, ⟪gradient f z, y - z⟫_ℝ ≤ 0) :
    IsMaxOn f s z := by
  intro y hy
  simp only [mem_ofPred_eq]
  let γ : ℝ → E := fun t ↦ (1 - t) • z + t • y
  have hγ_eq : γ = fun t : ℝ ↦ z + t • (y - z) := by
    ext t
    dsimp only [γ]
    module
  have hγ_deriv : HasDerivAt γ (y - z) 0 := by
    rw [hγ_eq]
    exact ((ContinuousLinearMap.toSpanSingleton ℝ (y - z)).hasFDerivAt
      (x := (0 : ℝ))).const_add z
  have hγ0 : γ 0 = z := by simp [γ]
  have hf_fderiv : HasFDerivAt f (InnerProductSpace.toDual ℝ E (gradient f z)) (γ 0) := by
    rw [hγ0]
    exact hf_diff.hasGradientAt.hasFDerivAt
  have hcomp : HasDerivAt (f ∘ γ) (⟪gradient f z, y - z⟫_ℝ) 0 := by
    simpa [Function.comp_def, InnerProductSpace.toDual_apply_apply] using
      hf_fderiv.comp_hasDerivAt (0 : ℝ) hγ_deriv
  by_contra! hlt
  set δ := (f y - f z - ⟪gradient f z, y - z⟫_ℝ) / 2
  have hvi_z := hvi y hy
  have hδ : 0 < δ := by
    dsimp only [δ]
    linarith
  have htend := hasDerivAt_iff_tendsto.1 hcomp
  have hev1 : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ),
      ‖t‖⁻¹ * ‖(f ∘ γ) t - (f ∘ γ) 0 - t • ⟪gradient f z, y - z⟫_ℝ‖ < δ :=
    htend.eventually (Metric.ball_mem_nhds 0 hδ)
      |>.mono fun t ht ↦ by simpa [Real.dist_eq, abs_mul] using ht
  have hev2 : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      t ∈ Ioo (0 : ℝ) 1 ∧
        ‖t‖⁻¹ * ‖(f ∘ γ) t - (f ∘ γ) 0 - t • ⟪gradient f z, y - z⟫_ℝ‖ < δ :=
    Filter.inter_mem (Ioo_mem_nhdsGT zero_lt_one) (nhdsWithin_le_nhds hev1)
  obtain ⟨t, ht_Ioo, ht_err⟩ := hev2.exists
  have ht_pos : 0 < t := ht_Ioo.1
  have hconc := hf_conc.2 hz hy (sub_nonneg.2 ht_Ioo.2.le) ht_pos.le (sub_add_cancel 1 t)
  rw [smul_eq_mul, smul_eq_mul] at hconc
  rw [Real.norm_of_nonneg ht_pos.le, Real.norm_eq_abs, inv_mul_lt_iff₀ ht_pos] at ht_err
  have habs := (abs_lt.1 ht_err).2
  simp only [Function.comp_apply, hγ0, smul_eq_mul] at habs
  have hstep : t * (f y - f z) ≤ (f ∘ γ) t - f z := by
    simp only [Function.comp_apply]
    dsimp only [γ]
    linarith
  simp only [Function.comp_apply] at hstep
  have hcomb : t * (f y - f z) < t * (⟪gradient f z, y - z⟫_ℝ + δ) := by linarith
  have hlt' : f y - f z < ⟪gradient f z, y - z⟫_ℝ + δ := lt_of_mul_lt_mul_left hcomb ht_pos.le
  have hvi_z := hvi y hy
  dsimp only [δ] at hlt'
  linarith

/-- First-order variational inequality equivalence for differentiable concave functions on a
convex set `s`. -/
theorem isMaxOn_iff_inner_gradient_nonpos_of_concaveOn [CompleteSpace E]
    {f : E → ℝ} {s : Set E} {z : E}
    (hf_conc : ConcaveOn ℝ s f) (hz : z ∈ s) (hf_diff : DifferentiableAt ℝ f z) :
    IsMaxOn f s z ↔ ∀ y ∈ s, ⟪gradient f z, y - z⟫_ℝ ≤ 0 :=
  ⟨fun hmax _ hy ↦ inner_gradient_nonpos_of_isMaxOn_convex hf_conc.1 hz hmax hf_diff hy,
    isMaxOn_of_concaveOn_of_inner_gradient_nonpos hf_conc hz hf_diff⟩

/-- First-order variational inequality characterization of constrained maximizers of
`Optimization.quadSurrogateEval` over a convex set `s` when `ε < 0`. -/
theorem isMaxOn_quadSurrogateEval_iff_inner_gradient_nonpos [CompleteSpace E]
    {ε : ℝ} (hε : ε < 0) (τ : ℕ → ℝ) (p₀ : E) (q₀ : ℝ)
    (x : ℕ → E) (v : ℕ → ℝ) (g : ℕ → E) (r : ℕ) {s : Set E}
    (hs : Convex ℝ s) {z : E} (hz : z ∈ s) :
    IsMaxOn (quadSurrogateEval ε τ p₀ q₀ x v g r) s z ↔
      ∀ y ∈ s, ⟪gradient (quadSurrogateEval ε τ p₀ q₀ x v g r) z, y - z⟫_ℝ ≤ 0 :=
  isMaxOn_iff_inner_gradient_nonpos_of_concaveOn
    ((concaveOn_quadSurrogateEval hε τ p₀ q₀ x v g r).subset (subset_univ s) hs)
    hz ((differentiable_quadSurrogateEval ε τ p₀ q₀ x v g r) z)

end BallMax

/-! ### Concrete `EuclideanSpace ℝ (Fin 2)` Witnesses -/

section Witnesses

private lemma vecCons_zero (a b : ℝ) : (![a, b] : Fin 2 → ℝ) 0 = a := rfl

private lemma vecCons_one (a b : ℝ) : (![a, b] : Fin 2 → ℝ) 1 = b := rfl

private lemma finTwo_ext_iff (u v : EuclideanSpace ℝ (Fin 2)) :
    u = v ↔ u.ofLp 0 = v.ofLp 0 ∧ u.ofLp 1 = v.ofLp 1 := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl⟩
  · rintro ⟨h0, h1⟩
    ext i
    fin_cases i
    · exact h0
    · exact h1

private lemma inner_finTwo (a b : EuclideanSpace ℝ (Fin 2)) :
    ⟪a, b⟫_ℝ = a.ofLp 0 * b.ofLp 0 + a.ofLp 1 * b.ofLp 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [mul_comm]

private lemma norm_sq_finTwo (a : EuclideanSpace ℝ (Fin 2)) :
    ‖a‖ ^ 2 = a.ofLp 0 ^ 2 + a.ofLp 1 ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

private lemma witness_coeff_eq :
    let τ : ℕ → ℝ := fun r ↦ 1 / ((r : ℝ) + 2)
    let p₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
    let x : ℕ → EuclideanSpace ℝ (Fin 2) := fun r ↦ WithLp.toLp 2 ![(r : ℝ) + 1, 2]
    let g : ℕ → EuclideanSpace ℝ (Fin 2) := fun r ↦ WithLp.toLp 2 ![-2 * (r : ℝ) + 2, 0]
    ∀ r : ℕ, quadSurrogateCoeff (-1) τ p₀ x g r =
      WithLp.toLp 2 ![4 - 2 / ((r : ℝ) + 1), 4 - 4 / ((r : ℝ) + 1)] := by
  intro τ p₀ x g r
  induction r with
  | zero =>
    rw [quadSurrogateCoeff_zero, finTwo_ext_iff]
    simp only [p₀, vecCons_zero, vecCons_one, Nat.cast_zero, zero_add]
    norm_num
  | succ r ih =>
    rw [quadSurrogateCoeff_succ, ih, finTwo_ext_iff]
    have hr1 : (r : ℝ) + 1 ≠ 0 := by positivity
    have hr2 : (r : ℝ) + 2 ≠ 0 := by positivity
    simp only [τ, x, g, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      vecCons_zero, vecCons_one, Nat.cast_add, Nat.cast_one]
    constructor
    · field_simp [hr1, hr2]
      ring
    · field_simp [hr1, hr2]
      ring

private lemma witness_const_eq :
    let τ : ℕ → ℝ := fun r ↦ 1 / ((r : ℝ) + 2)
    let x : ℕ → EuclideanSpace ℝ (Fin 2) := fun r ↦ WithLp.toLp 2 ![(r : ℝ) + 1, 2]
    let v : ℕ → ℝ := fun r ↦ -((r : ℝ) ^ 2) + 2 * (r : ℝ) + 3
    let g : ℕ → EuclideanSpace ℝ (Fin 2) := fun r ↦ WithLp.toLp 2 ![-2 * (r : ℝ) + 2, 0]
    ∀ r : ℕ, quadSurrogateConst (-1) τ 0 x v g r = -4 + 4 / ((r : ℝ) + 1) := by
  intro τ x v g r
  induction r with
  | zero => simp
  | succ r ih =>
    rw [quadSurrogateConst_succ, ih, inner_finTwo, norm_sq_finTwo]
    have hr1 : (r : ℝ) + 1 ≠ 0 := by positivity
    have hr2 : (r : ℝ) + 2 ≠ 0 := by positivity
    simp only [τ, x, v, g, vecCons_zero, vecCons_one, Nat.cast_add, Nat.cast_one]
    field_simp [hr1, hr2]
    ring

/-- Positive `EuclideanSpace ℝ (Fin 2)` witness: for `ε = -1`, `τ r = 1 / (r + 2)`, initial
parameters `p₀ = (2, 0)` and `q₀ = 0`, iterates `x r = (r + 1, 2)`, value estimates
`v r = -r ^ 2 + 2 * r + 3`, and gradients `g r = (-2 * r + 2, 0)`, every surrogate `f_r` has
exact closed-form parameters `p_r = (4 - 2 / (r + 1), 4 - 4 / (r + 1))` and
`q_r = -4 + 4 / (r + 1)`, is `2`-strongly concave on `Set.univ`, attains its unique maximizer
over the closed unit ball `Metric.closedBall 0 1` at `qQuadBallMax (-1) p_r 0 1`, and equals
`(1, 0)` at `r = 0` while projecting strictly onto the unit sphere for `r ≥ 1`. -/
theorem quadSurrogate_finTwo_positive_witness :
    let τ : ℕ → ℝ := fun r ↦ 1 / ((r : ℝ) + 2)
    let p₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
    let x : ℕ → EuclideanSpace ℝ (Fin 2) := fun r ↦ WithLp.toLp 2 ![(r : ℝ) + 1, 2]
    let v : ℕ → ℝ := fun r ↦ -((r : ℝ) ^ 2) + 2 * (r : ℝ) + 3
    let g : ℕ → EuclideanSpace ℝ (Fin 2) := fun r ↦ WithLp.toLp 2 ![-2 * (r : ℝ) + 2, 0]
    (∀ r : ℕ, 0 < τ r ∧ τ r ≤ 1) ∧
    (∀ r : ℕ, quadSurrogateCoeff (-1) τ p₀ x g r =
      WithLp.toLp 2 ![4 - 2 / ((r : ℝ) + 1), 4 - 4 / ((r : ℝ) + 1)]) ∧
    (∀ r : ℕ, quadSurrogateConst (-1) τ 0 x v g r = -4 + 4 / ((r : ℝ) + 1)) ∧
    (∀ r : ℕ, StrongConcaveOn Set.univ 2 (quadSurrogateEval (-1) τ p₀ 0 x v g r)) ∧
    (∀ r : ℕ, ∃! y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
      IsMaxOn (quadSurrogateEval (-1) τ p₀ 0 x v g r)
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) y) ∧
    qQuadBallMax (-1) (quadSurrogateCoeff (-1) τ p₀ x g 0) 0 1 = WithLp.toLp 2 ![1, 0] ∧
    (∀ k : ℕ, ‖qQuadBallMax (-1) (quadSurrogateCoeff (-1) τ p₀ x g (k + 1)) 0 1‖ = 1) := by
  intro τ p₀ x v g
  have hε : (-1 : ℝ) < 0 := by norm_num
  have hτ : ∀ r : ℕ, 0 < τ r ∧ τ r ≤ 1 := by
    intro r
    have hr : (0 : ℝ) < (r : ℝ) + 2 := by positivity
    refine ⟨div_pos zero_lt_one hr, ?_⟩
    rw [div_le_one hr]
    linarith [Nat.cast_nonneg (α := ℝ) r]
  have hp := witness_coeff_eq
  have hq := witness_const_eq
  refine ⟨hτ, hp, hq, ?_, ?_, ?_, ?_⟩
  · intro r
    simpa using strongConcaveOn_quadSurrogateEval (-1) τ p₀ 0 x v g r
  · intro r
    exact existsUnique_isMaxOn_quadSurrogateEval_closedBall hε τ p₀ 0 x v g r 0 zero_le_one
  · rw [hp 0]
    have hnorm : ‖-(1 / (2 * (-1 : ℝ))) •
        (WithLp.toLp 2 ![4 - 2 / ((0 : ℕ) + 1), 4 - 4 / ((0 : ℕ) + 1)] :
          EuclideanSpace ℝ (Fin 2)) - 0‖ ≤ 1 := by
      rw [sub_zero, norm_smul, Real.norm_of_nonneg (by norm_num)]
      have hsq : ‖(WithLp.toLp 2 ![4 - 2 / ((0 : ℕ) + 1), 4 - 4 / ((0 : ℕ) + 1)] :
          EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 4 := by
        simp only [norm_sq_finTwo, vecCons_zero, vecCons_one]
        norm_num
      have hn : ‖(WithLp.toLp 2 ![4 - 2 / ((0 : ℕ) + 1), 4 - 4 / ((0 : ℕ) + 1)] :
          EuclideanSpace ℝ (Fin 2))‖ = 2 := by
        nlinarith [norm_nonneg (WithLp.toLp 2 ![4 - 2 / ((0 : ℕ) + 1), 4 - 4 / ((0 : ℕ) + 1)] :
          EuclideanSpace ℝ (Fin 2))]
      linarith
    rw [qQuadBallMax_of_norm_sub_le hnorm, finTwo_ext_iff]
    simp only [PiLp.smul_apply, smul_eq_mul, vecCons_zero, vecCons_one]
    constructor <;> norm_num
  · intro k
    rw [hp (k + 1)]
    set c₀ := -(1 / (2 * (-1 : ℝ))) •
      (WithLp.toLp 2 ![4 - 2 / (((k + 1 : ℕ) : ℝ) + 1),
        4 - 4 / (((k + 1 : ℕ) : ℝ) + 1)] : EuclideanSpace ℝ (Fin 2))
    have hc₀_0 : c₀.ofLp 0 = 2 - 1 / ((k : ℝ) + 2) := by
      dsimp only [c₀]
      simp only [PiLp.smul_apply, smul_eq_mul, vecCons_zero, Nat.cast_add, Nat.cast_one]
      ring
    have hc₀_1 : c₀.ofLp 1 = 2 - 2 / ((k : ℝ) + 2) := by
      dsimp only [c₀]
      simp only [PiLp.smul_apply, smul_eq_mul, vecCons_one, Nat.cast_add, Nat.cast_one]
      ring
    have hk_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have hc₀_0_ge : (3 : ℝ) / 2 ≤ c₀.ofLp 0 := by
      rw [hc₀_0]
      have hdiv : 1 / ((k : ℝ) + 2) ≤ 1 / 2 :=
        one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) k])
      linarith
    have hc₀_1_ge : (1 : ℝ) ≤ c₀.ofLp 1 := by
      rw [hc₀_1]
      have hdiv : 2 / ((k : ℝ) + 2) ≤ 1 := by
        rw [div_le_one hk_pos]
        linarith [Nat.cast_nonneg (α := ℝ) k]
      linarith
    have hsq_gt : 1 < ‖c₀ - 0‖ ^ 2 := by
      rw [sub_zero, norm_sq_finTwo]
      nlinarith
    have hgt : 1 < ‖c₀ - 0‖ := by
      nlinarith [norm_nonneg (c₀ - 0)]
    rw [qQuadBallMax_of_lt_norm_sub hgt, zero_add, sub_zero, norm_smul,
      Real.norm_of_nonneg (div_nonneg zero_le_one (norm_nonneg c₀))]
    have hpos : 0 < ‖c₀‖ := by simpa using zero_lt_one.trans hgt
    exact div_mul_cancel₀ 1 hpos.ne'

/-- Negative `EuclideanSpace ℝ (Fin 2)` open level-set non-attainment witness: for the strictly
concave objective `qQuad (-1) 0 0` (`y ↦ -‖y‖ ^ 2`, unconstrained maximizer `c₀ = 0`) and the
open unit ball `{y | 0 < 1 - ‖y - c₁‖ ^ 2}` centered at `c₁ = (2, 0)`, the open domain is
nonempty (`c₁` belongs to it), `c₀ = 0` lies outside it, and no maximizer exists on it. -/
theorem quadSurrogate_finTwo_openLevelSet_negative_witness :
    let c₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
    let S : Set (EuclideanSpace ℝ (Fin 2)) := {y | 0 < 1 - ‖y - c₁‖ ^ 2}
    c₁ ∈ S ∧
      -(1 / (2 * (-1 : ℝ))) • (0 : EuclideanSpace ℝ (Fin 2)) ∉ S ∧
      ¬ ∃ y ∈ S, IsMaxOn (qQuad (-1) 0 0) S y := by
  intro c₁ S
  have hc₁_mem : c₁ ∈ S := by
    simp [S]
  have hc₀_eq : -(1 / (2 * (-1 : ℝ))) • (0 : EuclideanSpace ℝ (Fin 2)) = 0 := by simp
  have hc₀_not_mem : -(1 / (2 * (-1 : ℝ))) • (0 : EuclideanSpace ℝ (Fin 2)) ∉ S := by
    rw [hc₀_eq]
    simp only [S, mem_ofPred_eq, zero_sub, norm_sq_finTwo, c₁]
    norm_num
  have hS_eq : S = {y : EuclideanSpace ℝ (Fin 2) |
      0 < qQuad (-1) (WithLp.toLp 2 ![4, 0]) (-3) y} := by
    ext y
    simp only [S, mem_ofPred_eq, qQuad_apply, inner_finTwo, norm_sq_finTwo, c₁,
      PiLp.sub_apply, vecCons_zero, vecCons_one]
    constructor <;> intro h <;> linarith
  have hno_max : ¬ ∃ y ∈ S, IsMaxOn (qQuad (-1) 0 0) S y := by
    rw [hS_eq]
    refine not_exists_isMaxOn_open_levelSet_qQuad (by norm_num) 0
      (WithLp.toLp 2 ![4, 0]) 0 (-3) 0 ?_
    rw [hc₀_eq]
    simp [qQuad_apply]
  exact ⟨hc₁_mem, hc₀_not_mem, hno_max⟩

end Witnesses

end Optimization
