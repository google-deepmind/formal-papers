/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic

import Mathlib.Algebra.Field.GeomSum

/-!
# Projected One-Step Time Integration and Contractive Truncation Error Bounds

Under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), this module develops
abstract Banach- and Hilbert-space error propagation theory for projected discrete time-stepping
schemes $x_{k+1} = P(F(x_k))$ (such as rank-truncated matrix product state and low-rank
tensor-network integrators, projected gradient/manifold integrators, and nonlinearly compressed
explicit one-step schemes) compared against their untruncated reference rollouts $y_{k+1} = F(y_k)$.

Starting from the exact one-step decomposition of the global projection-induced truncation error
$e_k = x_k - y_k$, this module derives the affine norm recurrence
$\|e_{k+1}\| \le q \|e_k\| + \varepsilon$, the finite geometric-series envelope across arbitrary
initial discrepancies, and closed-form bounds in the neutral ($q = 1$), contractive ($0 \le q < 1$),
and expansive ($q > 1$) regimes. On any nontrivial normed space, the Lipschitz constant
$1 - \gamma \Delta t$ of a contractive explicit Euler map and the uniform projection tolerance
$\varepsilon$ are automatically nonnegative without auxiliary step-size or tolerance sign
hypotheses, yielding the uniform-in-time horizon bound
$\|e_k\| \le \frac{1 - (1 - \gamma \Delta t)^k}{\gamma \Delta t}\varepsilon
\le \frac{\varepsilon}{\gamma \Delta t}$.
On real inner product spaces, a sharp coercivity/dissipativity condition on $B$ for decomposed
generators $L = -\gamma I + B$ implies $(1 - \gamma \Delta t)$-contractivity of the linear explicit
Euler step $I + \Delta t L$. Scalar attainment theorems and a subsingleton counterexample establish
optimality of both the error envelopes and the nontriviality hypothesis.

## Main definitions

* `PaperLib.NumericalAnalysis.projectedRollout`: projected discrete rollout `x_0 = x₀`,
  `x_{k+1} = P (F x_k)`.
* `PaperLib.NumericalAnalysis.untruncatedRollout`: untruncated reference discrete rollout
  `y_0 = x₀`, `y_{k+1} = F y_k`.
* `PaperLib.NumericalAnalysis.projectedTruncationError`: global projection-induced truncation error
  `e_k = projectedRollout P F x₀ k - untruncatedRollout F y₀ k`.
* `PaperLib.NumericalAnalysis.explicitEulerLinear`: linear explicit Euler one-step operator
  `I + Δt • L` on a real module.

## Main results

* `PaperLib.NumericalAnalysis.projectedRollout_eq_iterate`,
  `PaperLib.NumericalAnalysis.untruncatedRollout_eq_iterate`,
  `PaperLib.NumericalAnalysis.projectedTruncationError_succ_eq`:
  function-iteration characterizations and exact one-step decomposition into local projection defect
  plus propagated map discrepancy.
* `PaperLib.NumericalAnalysis.nonneg_of_forall_norm_proj_sub_le`,
  `PaperLib.NumericalAnalysis.norm_comp_nonexpansive_sub_le`,
  `PaperLib.NumericalAnalysis.norm_projectedTruncationError_succ_le_of_step`,
  `PaperLib.NumericalAnalysis.norm_projectedTruncationError_succ_le`,
  `PaperLib.NumericalAnalysis.norm_projectedTruncationError_le_geom_sum`,
  `PaperLib.NumericalAnalysis.norm_projectedTruncationError_same_le_sum`,
  `PaperLib.NumericalAnalysis.norm_projectedTruncationError_le_sum_of_zero`:
  automatic tolerance nonnegativity, nonexpansive composition Lipschitz bound, one-step norm
  recurrence, and general geometric-sum error bounds on seminormed additive commutative groups.
* `PaperLib.NumericalAnalysis.norm_projectedTruncationError_le_mul_of_eq_one`,
  `PaperLib.NumericalAnalysis.norm_projectedTruncationError_le_mul_of_eq_one_of_zero`,
  `PaperLib.NumericalAnalysis.norm_projectedTruncationError_le_mul_of_nonexpansive`,
  `PaperLib.NumericalAnalysis.norm_projectedTruncationError_le_of_lt_one`,
  `PaperLib.NumericalAnalysis.norm_projectedTruncationError_le_of_lt_one_of_zero`,
  `PaperLib.NumericalAnalysis.div_one_sub_pow_mul_le`,
  `PaperLib.NumericalAnalysis.norm_projectedTruncationError_le_inv_one_sub`,
  `PaperLib.NumericalAnalysis.norm_projectedTruncationError_le_inv_one_sub_of_zero`,
  `PaperLib.NumericalAnalysis.norm_projectedTruncationError_le_of_one_lt`,
  `PaperLib.NumericalAnalysis.norm_projectedTruncationError_le_of_one_lt_of_zero`:
  closed-form linear, contractive, uniform-in-time, and exponential truncation bounds.
* `PaperLib.NumericalAnalysis.lipschitzConst_nonneg_of_nontrivial`,
  `PaperLib.NumericalAnalysis.norm_projectedTruncationError_contractive_euler_le`,
  `PaperLib.NumericalAnalysis.norm_projectedTruncationError_contractive_euler_le_of_zero`,
  `PaperLib.NumericalAnalysis.norm_projectedTruncationError_contractive_euler_le_div`:
  automatic Lipschitz-constant nonnegativity and uniform-in-time truncation error bounds for
  `(1 - γ * Δt)`-contractive explicit Euler maps on nontrivial normed spaces.
* `PaperLib.NumericalAnalysis.norm_explicitEulerLinear_sq`,
  `PaperLib.NumericalAnalysis.norm_explicitEulerLinear_neg_smul_id_add_sq`,
  `PaperLib.NumericalAnalysis.norm_explicitEulerLinear_sub_le_of_dissipative`,
  `PaperLib.NumericalAnalysis.norm_projectedTruncationError_dissipative_euler_le`:
  exact Hilbert-space squared-norm identities, coercive dissipativity contraction criterion for
  `L = -γ I + B`, and resulting uniform projected truncation error bound.
* `PaperLib.NumericalAnalysis.projectedTruncationError_add_const_id`,
  `PaperLib.NumericalAnalysis.norm_projectedTruncationError_add_const_id`,
  `PaperLib.NumericalAnalysis.projectedTruncationError_add_const_mul`,
  `PaperLib.NumericalAnalysis.norm_projectedTruncationError_add_const_mul`,
  `PaperLib.NumericalAnalysis.exists_subsingleton_contractive_euler_counterexample`:
  exact equality attainment on `ℝ` in the neutral and contractive regimes, and a concrete
  subsingleton counterexample demonstrating necessity of `[Nontrivial E]`.

## References

* E. Hairer, C. Lubich, and G. Wanner, *Geometric Numerical Integration: Structure-Preserving
  Algorithms for Ordinary Differential Equations*, Springer Series in Computational Mathematics
  **31**, Springer-Verlag, Berlin, 2002, doi:10.1007/978-3-662-05018-7.
* E. Hairer, S. P. Nørsett, and G. Wanner, *Solving Ordinary Differential Equations I: Nonstiff
  Problems*, 2nd rev. ed., Springer Series in Computational Mathematics **8**, Springer-Verlag,
  Berlin, 1993, doi:10.1007/978-3-540-78862-1.
* E. Kieri, C. Lubich, and H. Walach, *Discretized dynamical low-rank approximation in the presence
  of small singular values*, SIAM J. Numer. Anal. **54** (2016), no. 2, 1020–1038,
  doi:10.1137/15m1026791.
* Nahid Binandeh Dehaghani, Rafal Wisniewski, A. Pedro Aguiar, *Tensor Network Methods for
  Advection-Diffusion-Reaction Systems Using Quantum-Inspired Representations*, arXiv:2607.14150
  (2026) (source licensed under CC BY 4.0).

## Tags

projected time integration, dynamical low-rank approximation, truncation error, explicit Euler,
dissipative contraction
-/

public section

open scoped RealInnerProductSpace

namespace PaperLib.NumericalAnalysis

/-! ### Projected and Untruncated Discrete Rollouts -/

section Rollouts

variable {E : Type*}

/-- Discrete rollout of a one-step map `F : E → E` interleaved at every step with a projection or
compression map `P : E → E`, starting from initial state `x₀ : E`:
`x_0 = x₀` and `x_{k+1} = P (F x_k)`. -/
@[expose] def projectedRollout (P F : E → E) (x₀ : E) : ℕ → E
  | 0 => x₀
  | k + 1 => P (F (projectedRollout P F x₀ k))

/-- Initial state of `projectedRollout` at step `0`. -/
@[simp, grind =]
theorem projectedRollout_zero (P F : E → E) (x₀ : E) :
    projectedRollout P F x₀ 0 = x₀ := rfl

/-- One-step recurrence of `projectedRollout` at step `k + 1`. -/
@[simp, grind =]
theorem projectedRollout_succ (P F : E → E) (x₀ : E) (k : ℕ) :
    projectedRollout P F x₀ (k + 1) = P (F (projectedRollout P F x₀ k)) := rfl

/-- Single-step evaluation of `projectedRollout` at `k = 1`. -/
theorem projectedRollout_one (P F : E → E) (x₀ : E) :
    projectedRollout P F x₀ 1 = P (F x₀) := rfl

/-- Characterization of `projectedRollout` as `k`-fold function iteration of `P ∘ F`. -/
theorem projectedRollout_eq_iterate (P F : E → E) (x₀ : E) (k : ℕ) :
    projectedRollout P F x₀ k = (P ∘ F)^[k] x₀ := by
  induction k with
  | zero => rfl
  | succ k ih => rw [projectedRollout_succ, ih, Function.iterate_succ_apply', Function.comp_apply]

/-- Untruncated reference discrete rollout of a one-step map `F : E → E` starting from `x₀ : E`:
`y_0 = x₀` and `y_{k+1} = F y_k`. -/
@[expose] def untruncatedRollout (F : E → E) (x₀ : E) : ℕ → E
  | 0 => x₀
  | k + 1 => F (untruncatedRollout F x₀ k)

/-- Initial state of `untruncatedRollout` at step `0`. -/
@[simp, grind =]
theorem untruncatedRollout_zero (F : E → E) (x₀ : E) :
    untruncatedRollout F x₀ 0 = x₀ := rfl

/-- One-step recurrence of `untruncatedRollout` at step `k + 1`. -/
@[simp, grind =]
theorem untruncatedRollout_succ (F : E → E) (x₀ : E) (k : ℕ) :
    untruncatedRollout F x₀ (k + 1) = F (untruncatedRollout F x₀ k) := rfl

/-- Single-step evaluation of `untruncatedRollout` at `k = 1`. -/
theorem untruncatedRollout_one (F : E → E) (x₀ : E) :
    untruncatedRollout F x₀ 1 = F x₀ := rfl

/-- Characterization of `untruncatedRollout` as `k`-fold function iteration of `F`. -/
theorem untruncatedRollout_eq_iterate (F : E → E) (x₀ : E) (k : ℕ) :
    untruncatedRollout F x₀ k = F^[k] x₀ := by
  induction k with
  | zero => rfl
  | succ k ih => rw [untruncatedRollout_succ, ih, Function.iterate_succ_apply']

/-- With the identity projection `P = id`, `projectedRollout` coincides with
`untruncatedRollout`. -/
@[simp, grind =]
theorem projectedRollout_id (F : E → E) (x₀ : E) (k : ℕ) :
    projectedRollout id F x₀ k = untruncatedRollout F x₀ k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [projectedRollout_succ, untruncatedRollout_succ, ih, id_eq]

end Rollouts

/-! ### Global Projection-Induced Truncation Error -/

section TruncationError

variable {E : Type*} [AddCommGroup E]

/-- Global projection-induced truncation error at step `k` between the projected rollout starting
at `x₀` and the untruncated reference rollout starting at `y₀`:
`e_k = projectedRollout P F x₀ k - untruncatedRollout F y₀ k`. -/
@[expose] def projectedTruncationError (P F : E → E) (x₀ y₀ : E) (k : ℕ) : E :=
  projectedRollout P F x₀ k - untruncatedRollout F y₀ k

/-- Definitional unfolding of `projectedTruncationError`. -/
theorem projectedTruncationError_def (P F : E → E) (x₀ y₀ : E) (k : ℕ) :
    projectedTruncationError P F x₀ y₀ k =
      projectedRollout P F x₀ k - untruncatedRollout F y₀ k := rfl

/-- Initial truncation error at step `0`, equal to the initial state discrepancy `x₀ - y₀`. -/
@[simp, grind =]
theorem projectedTruncationError_zero (P F : E → E) (x₀ y₀ : E) :
    projectedTruncationError P F x₀ y₀ 0 = x₀ - y₀ := rfl

/-- When both rollouts share the same initial state `x₀`, the initial truncation error vanishes. -/
@[simp high, grind =]
theorem projectedTruncationError_zero_same (P F : E → E) (x₀ : E) :
    projectedTruncationError P F x₀ x₀ 0 = 0 := sub_self x₀

/-- Step `k + 1` expression for `projectedTruncationError` in terms of step-`k` rollout states. -/
theorem projectedTruncationError_succ (P F : E → E) (x₀ y₀ : E) (k : ℕ) :
    projectedTruncationError P F x₀ y₀ (k + 1) =
      P (F (projectedRollout P F x₀ k)) - F (untruncatedRollout F y₀ k) := rfl

/-- Fundamental one-step telescoping decomposition of `projectedTruncationError` into the local
projection defect at `F x_k` plus the propagated one-step difference `F x_k - F y_k`. -/
theorem projectedTruncationError_succ_eq (P F : E → E) (x₀ y₀ : E) (k : ℕ) :
    projectedTruncationError P F x₀ y₀ (k + 1) =
      (P (F (projectedRollout P F x₀ k)) - F (projectedRollout P F x₀ k)) +
        (F (projectedRollout P F x₀ k) - F (untruncatedRollout F y₀ k)) := by
  rw [projectedTruncationError_succ]
  abel

/-- Under the identity projection `P = id` with identical initial state `x₀`, the truncation error
vanishes identically at every step `k`. -/
@[simp, grind =]
theorem projectedTruncationError_id_same (F : E → E) (x₀ : E) (k : ℕ) :
    projectedTruncationError id F x₀ x₀ k = 0 := by
  rw [projectedTruncationError_def, projectedRollout_id, sub_self]

end TruncationError

/-! ### One-Step Error Recurrence and Global Geometric Bounds -/

section SeminormedBounds

variable {E : Type*} [SeminormedAddCommGroup E]

/-- Any uniform upper bound `ε` on the projection defect `‖P v - v‖` over a seminormed additive
commutative group is automatically nonnegative. -/
theorem nonneg_of_forall_norm_proj_sub_le {P : E → E} {ε : ℝ}
    (hP : ∀ v : E, ‖P v - v‖ ≤ ε) : 0 ≤ ε :=
  (norm_nonneg (P 0 - 0)).trans (hP 0)

/-- Composing a nonexpansive map `P` with a `c`-Lipschitz map `F` preserves the Lipschitz bound
with constant `c`. -/
theorem norm_comp_nonexpansive_sub_le {P F : E → E} {c : ℝ}
    (hP : ∀ u v : E, ‖P u - P v‖ ≤ ‖u - v‖)
    (hF : ∀ u v : E, ‖F u - F v‖ ≤ c * ‖u - v‖) (u v : E) :
    ‖P (F u) - P (F v)‖ ≤ c * ‖u - v‖ :=
  (hP (F u) (F v)).trans (hF u v)

/-- Pointwise single-step norm recurrence for `projectedTruncationError` from a local projection
defect bound at `F x_k` and a local Lipschitz bound between `x_k` and `y_k`. -/
theorem norm_projectedTruncationError_succ_le_of_step {P F : E → E} {x₀ y₀ : E} {q ε : ℝ}
    {k : ℕ}
    (hPk : ‖P (F (projectedRollout P F x₀ k)) - F (projectedRollout P F x₀ k)‖ ≤ ε)
    (hFk : ‖F (projectedRollout P F x₀ k) - F (untruncatedRollout F y₀ k)‖ ≤
      q * ‖projectedTruncationError P F x₀ y₀ k‖) :
    ‖projectedTruncationError P F x₀ y₀ (k + 1)‖ ≤
      q * ‖projectedTruncationError P F x₀ y₀ k‖ + ε := by
  calc ‖projectedTruncationError P F x₀ y₀ (k + 1)‖
      = ‖(P (F (projectedRollout P F x₀ k)) - F (projectedRollout P F x₀ k)) +
          (F (projectedRollout P F x₀ k) - F (untruncatedRollout F y₀ k))‖ := by
        rw [projectedTruncationError_succ_eq]
    _ ≤ ‖P (F (projectedRollout P F x₀ k)) - F (projectedRollout P F x₀ k)‖ +
          ‖F (projectedRollout P F x₀ k) - F (untruncatedRollout F y₀ k)‖ :=
        norm_add_le _ _
    _ ≤ ε + q * ‖projectedTruncationError P F x₀ y₀ k‖ := add_le_add hPk hFk
    _ = q * ‖projectedTruncationError P F x₀ y₀ k‖ + ε := add_comm _ _

/-- Uniform one-step norm recurrence `‖e_{k+1}‖ ≤ q * ‖e_k‖ + ε` under uniform projection
tolerance `ε` and `q`-Lipschitz continuity of `F`. -/
theorem norm_projectedTruncationError_succ_le {P F : E → E} {q ε : ℝ} (x₀ y₀ : E)
    (hP : ∀ v : E, ‖P v - v‖ ≤ ε)
    (hF : ∀ u v : E, ‖F u - F v‖ ≤ q * ‖u - v‖) (k : ℕ) :
    ‖projectedTruncationError P F x₀ y₀ (k + 1)‖ ≤
      q * ‖projectedTruncationError P F x₀ y₀ k‖ + ε :=
  norm_projectedTruncationError_succ_le_of_step
    (hP (F (projectedRollout P F x₀ k)))
    (hF (projectedRollout P F x₀ k) (untruncatedRollout F y₀ k))

private lemma sum_range_pow_succ (q : ℝ) (n : ℕ) :
    (∑ j ∈ Finset.range (n + 1), q ^ j) = q * (∑ j ∈ Finset.range n, q ^ j) + 1 := by
  rw [Finset.sum_range_succ', pow_zero, Finset.mul_sum]
  refine congrArg (· + 1) (Finset.sum_congr rfl fun j _ ↦ ?_)
  rw [pow_succ']

/-- Global finite geometric-series error bound for `projectedTruncationError` at step `k` with
arbitrary initial states `x₀, y₀` and nonnegative Lipschitz constant `0 ≤ q`. -/
theorem norm_projectedTruncationError_le_geom_sum {P F : E → E} {q ε : ℝ} (x₀ y₀ : E)
    (hq : 0 ≤ q) (hP : ∀ v : E, ‖P v - v‖ ≤ ε)
    (hF : ∀ u v : E, ‖F u - F v‖ ≤ q * ‖u - v‖) (k : ℕ) :
    ‖projectedTruncationError P F x₀ y₀ k‖ ≤
      q ^ k * ‖x₀ - y₀‖ + (∑ j ∈ Finset.range k, q ^ j) * ε := by
  induction k with
  | zero => simp only [pow_zero, one_mul, Finset.range_zero, Finset.sum_empty, zero_mul, add_zero,
      projectedTruncationError_zero, le_refl]
  | succ k ih =>
    have hstep := norm_projectedTruncationError_succ_le x₀ y₀ hP hF k
    have hmul := mul_le_mul_of_nonneg_left ih hq
    calc ‖projectedTruncationError P F x₀ y₀ (k + 1)‖
        ≤ q * ‖projectedTruncationError P F x₀ y₀ k‖ + ε := hstep
      _ ≤ q * (q ^ k * ‖x₀ - y₀‖ + (∑ j ∈ Finset.range k, q ^ j) * ε) + ε := by linarith
      _ = q ^ (k + 1) * ‖x₀ - y₀‖ + (q * (∑ j ∈ Finset.range k, q ^ j) + 1) * ε := by
        rw [pow_succ']
        ring
      _ = q ^ (k + 1) * ‖x₀ - y₀‖ + (∑ j ∈ Finset.range (k + 1), q ^ j) * ε := by
        rw [sum_range_pow_succ]

/-- Global geometric-sum bound for `projectedTruncationError` when both rollouts start from the
same initial state `x₀`. -/
theorem norm_projectedTruncationError_same_le_sum {P F : E → E} {q ε : ℝ} (x₀ : E)
    (hq : 0 ≤ q) (hP : ∀ v : E, ‖P v - v‖ ≤ ε)
    (hF : ∀ u v : E, ‖F u - F v‖ ≤ q * ‖u - v‖) (k : ℕ) :
    ‖projectedTruncationError P F x₀ x₀ k‖ ≤ (∑ j ∈ Finset.range k, q ^ j) * ε := by
  simpa only [sub_self, norm_zero, mul_zero, zero_add] using
    norm_projectedTruncationError_le_geom_sum x₀ x₀ hq hP hF k

/-- Global geometric-sum bound for `projectedTruncationError` whenever the initial truncation error
vanishes (`e_0 = 0`). -/
theorem norm_projectedTruncationError_le_sum_of_zero {P F : E → E} {x₀ y₀ : E} {q ε : ℝ}
    (he0 : projectedTruncationError P F x₀ y₀ 0 = 0) (hq : 0 ≤ q)
    (hP : ∀ v : E, ‖P v - v‖ ≤ ε)
    (hF : ∀ u v : E, ‖F u - F v‖ ≤ q * ‖u - v‖) (k : ℕ) :
    ‖projectedTruncationError P F x₀ y₀ k‖ ≤ (∑ j ∈ Finset.range k, q ^ j) * ε := by
  have hxy : x₀ = y₀ := sub_eq_zero.mp he0
  subst hxy
  exact norm_projectedTruncationError_same_le_sum x₀ hq hP hF k

/-- Closed-form linear error bound `‖e_k‖ ≤ k * ε` in the neutral Lipschitz regime `q = 1` with
shared initial state `x₀`. -/
theorem norm_projectedTruncationError_le_mul_of_eq_one {P F : E → E} {q ε : ℝ} (x₀ : E)
    (hq1 : q = 1) (hP : ∀ v : E, ‖P v - v‖ ≤ ε)
    (hF : ∀ u v : E, ‖F u - F v‖ ≤ q * ‖u - v‖) (k : ℕ) :
    ‖projectedTruncationError P F x₀ x₀ k‖ ≤ (k : ℝ) * ε := by
  subst hq1
  simpa only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] using
    norm_projectedTruncationError_same_le_sum x₀ zero_le_one hP hF k

/-- Closed-form linear error bound `‖e_k‖ ≤ k * ε` in the neutral Lipschitz regime `q = 1` under
vanishing initial truncation error `e_0 = 0`. -/
theorem norm_projectedTruncationError_le_mul_of_eq_one_of_zero {P F : E → E} {x₀ y₀ : E}
    {q ε : ℝ} (he0 : projectedTruncationError P F x₀ y₀ 0 = 0) (hq1 : q = 1)
    (hP : ∀ v : E, ‖P v - v‖ ≤ ε)
    (hF : ∀ u v : E, ‖F u - F v‖ ≤ q * ‖u - v‖) (k : ℕ) :
    ‖projectedTruncationError P F x₀ y₀ k‖ ≤ (k : ℝ) * ε := by
  have hxy : x₀ = y₀ := sub_eq_zero.mp he0
  subst hxy
  exact norm_projectedTruncationError_le_mul_of_eq_one x₀ hq1 hP hF k

/-- Closed-form linear error bound `‖e_k‖ ≤ k * ε` directly for a nonexpansive one-step map `F`
with shared initial state `x₀`. -/
theorem norm_projectedTruncationError_le_mul_of_nonexpansive {P F : E → E} {ε : ℝ} (x₀ : E)
    (hP : ∀ v : E, ‖P v - v‖ ≤ ε)
    (hF : ∀ u v : E, ‖F u - F v‖ ≤ ‖u - v‖) (k : ℕ) :
    ‖projectedTruncationError P F x₀ x₀ k‖ ≤ (k : ℝ) * ε :=
  norm_projectedTruncationError_le_mul_of_eq_one x₀ rfl hP
    (fun u v ↦ by simpa only [one_mul] using hF u v) k

private lemma geom_sum_eq_one_sub_div {q : ℝ} (hq : q < 1) (k : ℕ) :
    (∑ j ∈ Finset.range k, q ^ j) = (1 - q ^ k) / (1 - q) := by
  rw [geom_sum_eq hq.ne, ← neg_div_neg_eq, neg_sub, neg_sub]

/-- Closed-form contractive error bound `‖e_k‖ ≤ ((1 - q ^ k) / (1 - q)) * ε` for `0 ≤ q < 1`
with shared initial state `x₀`. -/
theorem norm_projectedTruncationError_le_of_lt_one {P F : E → E} {q ε : ℝ} (x₀ : E)
    (hq0 : 0 ≤ q) (hq1 : q < 1) (hP : ∀ v : E, ‖P v - v‖ ≤ ε)
    (hF : ∀ u v : E, ‖F u - F v‖ ≤ q * ‖u - v‖) (k : ℕ) :
    ‖projectedTruncationError P F x₀ x₀ k‖ ≤ ((1 - q ^ k) / (1 - q)) * ε := by
  rw [← geom_sum_eq_one_sub_div hq1 k]
  exact norm_projectedTruncationError_same_le_sum x₀ hq0 hP hF k

/-- Closed-form contractive error bound `‖e_k‖ ≤ ((1 - q ^ k) / (1 - q)) * ε` for `0 ≤ q < 1`
under vanishing initial truncation error `e_0 = 0`. -/
theorem norm_projectedTruncationError_le_of_lt_one_of_zero {P F : E → E} {x₀ y₀ : E}
    {q ε : ℝ} (he0 : projectedTruncationError P F x₀ y₀ 0 = 0) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hP : ∀ v : E, ‖P v - v‖ ≤ ε)
    (hF : ∀ u v : E, ‖F u - F v‖ ≤ q * ‖u - v‖) (k : ℕ) :
    ‖projectedTruncationError P F x₀ y₀ k‖ ≤ ((1 - q ^ k) / (1 - q)) * ε := by
  have hxy : x₀ = y₀ := sub_eq_zero.mp he0
  subst hxy
  exact norm_projectedTruncationError_le_of_lt_one x₀ hq0 hq1 hP hF k

/-- Monotonicity of the contractive geometric factor up to the time-uniform asymptotic envelope:
for `0 ≤ q < 1` and `0 ≤ ε`, `((1 - q ^ k) / (1 - q)) * ε ≤ ε / (1 - q)` for every step `k`. -/
theorem div_one_sub_pow_mul_le {q ε : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (hε : 0 ≤ ε) (k : ℕ) :
    ((1 - q ^ k) / (1 - q)) * ε ≤ ε / (1 - q) := by
  have hden : 0 < 1 - q := sub_pos.mpr hq1
  have hpow : 0 ≤ q ^ k := pow_nonneg hq0 k
  have hdiv : (1 - q ^ k) / (1 - q) ≤ 1 / (1 - q) :=
    div_le_div_of_nonneg_right (by linarith) hden.le
  calc ((1 - q ^ k) / (1 - q)) * ε
      ≤ (1 / (1 - q)) * ε := mul_le_mul_of_nonneg_right hdiv hε
    _ = ε / (1 - q) := one_div_mul_eq_div (1 - q) ε

/-- Uniform-in-time contractive horizon bound `‖e_k‖ ≤ ε / (1 - q)` for `0 ≤ q < 1` with shared
initial state `x₀` (without requiring a separate `0 ≤ ε` assumption). -/
theorem norm_projectedTruncationError_le_inv_one_sub {P F : E → E} {q ε : ℝ} (x₀ : E)
    (hq0 : 0 ≤ q) (hq1 : q < 1) (hP : ∀ v : E, ‖P v - v‖ ≤ ε)
    (hF : ∀ u v : E, ‖F u - F v‖ ≤ q * ‖u - v‖) (k : ℕ) :
    ‖projectedTruncationError P F x₀ x₀ k‖ ≤ ε / (1 - q) :=
  (norm_projectedTruncationError_le_of_lt_one x₀ hq0 hq1 hP hF k).trans
    (div_one_sub_pow_mul_le hq0 hq1 (nonneg_of_forall_norm_proj_sub_le hP) k)

/-- Uniform-in-time contractive horizon bound `‖e_k‖ ≤ ε / (1 - q)` for `0 ≤ q < 1` under
vanishing initial truncation error `e_0 = 0`. -/
theorem norm_projectedTruncationError_le_inv_one_sub_of_zero {P F : E → E} {x₀ y₀ : E}
    {q ε : ℝ} (he0 : projectedTruncationError P F x₀ y₀ 0 = 0) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hP : ∀ v : E, ‖P v - v‖ ≤ ε)
    (hF : ∀ u v : E, ‖F u - F v‖ ≤ q * ‖u - v‖) (k : ℕ) :
    ‖projectedTruncationError P F x₀ y₀ k‖ ≤ ε / (1 - q) := by
  have hxy : x₀ = y₀ := sub_eq_zero.mp he0
  subst hxy
  exact norm_projectedTruncationError_le_inv_one_sub x₀ hq0 hq1 hP hF k

/-- Closed-form exponential error bound `‖e_k‖ ≤ ((q ^ k - 1) / (q - 1)) * ε` in the expansive
Lipschitz regime `1 < q` with shared initial state `x₀`. -/
theorem norm_projectedTruncationError_le_of_one_lt {P F : E → E} {q ε : ℝ} (x₀ : E)
    (hq1 : 1 < q) (hP : ∀ v : E, ‖P v - v‖ ≤ ε)
    (hF : ∀ u v : E, ‖F u - F v‖ ≤ q * ‖u - v‖) (k : ℕ) :
    ‖projectedTruncationError P F x₀ x₀ k‖ ≤ ((q ^ k - 1) / (q - 1)) * ε := by
  rw [← geom_sum_eq hq1.ne']
  exact norm_projectedTruncationError_same_le_sum x₀ (zero_le_one.trans hq1.le) hP hF k

/-- Closed-form exponential error bound `‖e_k‖ ≤ ((q ^ k - 1) / (q - 1)) * ε` in the expansive
Lipschitz regime `1 < q` under vanishing initial truncation error `e_0 = 0`. -/
theorem norm_projectedTruncationError_le_of_one_lt_of_zero {P F : E → E} {x₀ y₀ : E}
    {q ε : ℝ} (he0 : projectedTruncationError P F x₀ y₀ 0 = 0) (hq1 : 1 < q)
    (hP : ∀ v : E, ‖P v - v‖ ≤ ε)
    (hF : ∀ u v : E, ‖F u - F v‖ ≤ q * ‖u - v‖) (k : ℕ) :
    ‖projectedTruncationError P F x₀ y₀ k‖ ≤ ((q ^ k - 1) / (q - 1)) * ε := by
  have hxy : x₀ = y₀ := sub_eq_zero.mp he0
  subst hxy
  exact norm_projectedTruncationError_le_of_one_lt x₀ hq1 hP hF k

end SeminormedBounds

/-! ### Nontrivial Normed-Space Contractive Explicit-Euler Bounds -/

section ContractiveEuler

variable {E : Type*} [NormedAddCommGroup E] [Nontrivial E]

/-- On any nontrivial normed additive commutative group, any Lipschitz constant `c` satisfying
`∀ u v, ‖F u - F v‖ ≤ c * ‖u - v‖` is automatically nonnegative. -/
theorem lipschitzConst_nonneg_of_nontrivial {F : E → E} {c : ℝ}
    (hF : ∀ u v : E, ‖F u - F v‖ ≤ c * ‖u - v‖) : 0 ≤ c := by
  obtain ⟨u, v, huv⟩ := exists_pair_ne E
  have hpos : 0 < ‖u - v‖ := norm_sub_pos_iff.mpr huv
  have hmul : 0 ≤ c * ‖u - v‖ := (norm_nonneg (F u - F v)).trans (hF u v)
  exact (mul_nonneg_iff_of_pos_right hpos).mp hmul

/-- Uniform-in-time contractive explicit-Euler truncation error bound on a nontrivial normed
space: if `0 < Δt`, `0 < γ`, `‖P v - v‖ ≤ ε` for all `v`, and `F` is `(1 - γ * Δt)`-Lipschitz,
then both `0 ≤ ε` and `0 ≤ 1 - γ * Δt < 1` hold automatically and
`‖e_k‖ ≤ ((1 - (1 - γ * Δt) ^ k) / (γ * Δt)) * ε ≤ ε / (γ * Δt)` for every step `k`. -/
theorem norm_projectedTruncationError_contractive_euler_le {P F : E → E} {ε γ Δt : ℝ}
    (x₀ : E) (hΔt : 0 < Δt) (hγ : 0 < γ)
    (hP : ∀ v : E, ‖P v - v‖ ≤ ε)
    (hF : ∀ u v : E, ‖F u - F v‖ ≤ (1 - γ * Δt) * ‖u - v‖) (k : ℕ) :
    ‖projectedTruncationError P F x₀ x₀ k‖ ≤ ((1 - (1 - γ * Δt) ^ k) / (γ * Δt)) * ε ∧
      ((1 - (1 - γ * Δt) ^ k) / (γ * Δt)) * ε ≤ ε / (γ * Δt) := by
  have hq0 : 0 ≤ 1 - γ * Δt := lipschitzConst_nonneg_of_nontrivial hF
  have hq1 : 1 - γ * Δt < 1 := sub_lt_self 1 (mul_pos hγ hΔt)
  have hε : 0 ≤ ε := nonneg_of_forall_norm_proj_sub_le hP
  refine ⟨?_, ?_⟩
  · simpa only [sub_sub_cancel] using
      norm_projectedTruncationError_le_of_lt_one x₀ hq0 hq1 hP hF k
  · simpa only [sub_sub_cancel] using div_one_sub_pow_mul_le hq0 hq1 hε k

/-- Variant of `norm_projectedTruncationError_contractive_euler_le` for rollouts with vanishing
initial truncation error `e_0 = 0`. -/
theorem norm_projectedTruncationError_contractive_euler_le_of_zero {P F : E → E}
    {x₀ y₀ : E} {ε γ Δt : ℝ}
    (he0 : projectedTruncationError P F x₀ y₀ 0 = 0)
    (hΔt : 0 < Δt) (hγ : 0 < γ)
    (hP : ∀ v : E, ‖P v - v‖ ≤ ε)
    (hF : ∀ u v : E, ‖F u - F v‖ ≤ (1 - γ * Δt) * ‖u - v‖) (k : ℕ) :
    ‖projectedTruncationError P F x₀ y₀ k‖ ≤ ((1 - (1 - γ * Δt) ^ k) / (γ * Δt)) * ε ∧
      ((1 - (1 - γ * Δt) ^ k) / (γ * Δt)) * ε ≤ ε / (γ * Δt) := by
  have hxy : x₀ = y₀ := sub_eq_zero.mp he0
  subst hxy
  exact norm_projectedTruncationError_contractive_euler_le x₀ hΔt hγ hP hF k

/-- Direct horizon-independent corollary `‖e_k‖ ≤ ε / (γ * Δt)` of
`norm_projectedTruncationError_contractive_euler_le`. -/
theorem norm_projectedTruncationError_contractive_euler_le_div {P F : E → E} {ε γ Δt : ℝ}
    (x₀ : E) (hΔt : 0 < Δt) (hγ : 0 < γ)
    (hP : ∀ v : E, ‖P v - v‖ ≤ ε)
    (hF : ∀ u v : E, ‖F u - F v‖ ≤ (1 - γ * Δt) * ‖u - v‖) (k : ℕ) :
    ‖projectedTruncationError P F x₀ x₀ k‖ ≤ ε / (γ * Δt) :=
  let h := norm_projectedTruncationError_contractive_euler_le x₀ hΔt hγ hP hF k
  h.1.trans h.2

end ContractiveEuler

/-! ### Hilbert-Space Dissipative Explicit Euler Contraction Criterion -/

section ExplicitEulerLinear

variable {H : Type*} [AddCommMonoid H] [Module ℝ H]

/-- Linear explicit Euler one-step operator `I + Δt • L` associated with a linear evolution
generator `L : H →ₗ[ℝ] H` and step size `Δt : ℝ`. -/
@[expose] def explicitEulerLinear (L : H →ₗ[ℝ] H) (Δt : ℝ) : H →ₗ[ℝ] H :=
  LinearMap.id + Δt • L

/-- Definitional unfolding of `explicitEulerLinear`. -/
theorem explicitEulerLinear_def (L : H →ₗ[ℝ] H) (Δt : ℝ) :
    explicitEulerLinear L Δt = LinearMap.id + Δt • L := rfl

/-- Pointwise evaluation of `explicitEulerLinear`: `(I + Δt • L) w = w + Δt • L w`. -/
@[grind =]
theorem explicitEulerLinear_apply (L : H →ₗ[ℝ] H) (Δt : ℝ) (w : H) :
    explicitEulerLinear L Δt w = w + Δt • L w := rfl

/-- At zero step size `Δt = 0`, `explicitEulerLinear L 0` reduces to the identity operator. -/
@[simp, grind =]
theorem explicitEulerLinear_zero (L : H →ₗ[ℝ] H) :
    explicitEulerLinear L 0 = LinearMap.id := by
  rw [explicitEulerLinear_def, zero_smul, add_zero]

/-- For the zero generator `L = 0`, `explicitEulerLinear 0 Δt` reduces to the identity operator. -/
@[simp, grind =]
theorem explicitEulerLinear_zero_map (Δt : ℝ) :
    explicitEulerLinear (0 : H →ₗ[ℝ] H) Δt = LinearMap.id := by
  rw [explicitEulerLinear_def, smul_zero, add_zero]

end ExplicitEulerLinear

section DissipativeEuler

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Exact real inner-product squared-norm expansion for the linear explicit Euler step
`explicitEulerLinear L Δt w = w + Δt • L w`. -/
theorem norm_explicitEulerLinear_sq (L : H →ₗ[ℝ] H) (Δt : ℝ) (w : H) :
    ‖explicitEulerLinear L Δt w‖ ^ 2 =
      ‖w‖ ^ 2 + 2 * Δt * ⟪w, L w⟫ + Δt ^ 2 * ‖L w‖ ^ 2 := by
  rw [explicitEulerLinear_apply, norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs]
  ring

/-- Exact real inner-product squared-norm expansion for `explicitEulerLinear (-γ • id + B) Δt w`,
isolating the damped identity factor `(1 - γ * Δt)` from the dissipative operator `B`. -/
theorem norm_explicitEulerLinear_neg_smul_id_add_sq (B : H →ₗ[ℝ] H) (γ Δt : ℝ) (w : H) :
    ‖explicitEulerLinear (-γ • LinearMap.id + B) Δt w‖ ^ 2 =
      (1 - γ * Δt) ^ 2 * ‖w‖ ^ 2 + 2 * Δt * (1 - γ * Δt) * ⟪w, B w⟫ + Δt ^ 2 * ‖B w‖ ^ 2 := by
  have hsplit : explicitEulerLinear (-γ • LinearMap.id + B) Δt w =
      (1 - γ * Δt) • w + Δt • B w := by
    rw [explicitEulerLinear_apply, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
      smul_add, smul_smul, sub_smul, one_smul]
    rw [show Δt * -γ = -(γ * Δt) by ring, neg_smul, sub_eq_add_neg, add_assoc]
  rw [hsplit, norm_add_sq_real, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
    norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs]
  ring

/-- Hilbert-space dissipative explicit Euler contraction criterion: if `0 ≤ Δt`,
`0 ≤ 1 - γ * Δt`, and `Δt * ‖B w‖ ^ 2 ≤ -2 * (1 - γ * Δt) * ⟪w, B w⟫` for every `w : H`, then
`explicitEulerLinear (-γ • id + B) Δt` is `(1 - γ * Δt)`-Lipschitz on `H`. -/
theorem norm_explicitEulerLinear_sub_le_of_dissipative {B : H →ₗ[ℝ] H} {γ Δt : ℝ}
    (hΔt : 0 ≤ Δt) (hcfl : 0 ≤ 1 - γ * Δt)
    (hB : ∀ w : H, Δt * ‖B w‖ ^ 2 ≤ -2 * (1 - γ * Δt) * ⟪w, B w⟫) (u v : H) :
    ‖explicitEulerLinear (-γ • LinearMap.id + B) Δt u -
        explicitEulerLinear (-γ • LinearMap.id + B) Δt v‖ ≤
      (1 - γ * Δt) * ‖u - v‖ := by
  rw [← map_sub]
  set w := u - v
  have hstep : Δt * (Δt * ‖B w‖ ^ 2) ≤ Δt * (-2 * (1 - γ * Δt) * ⟪w, B w⟫) :=
    mul_le_mul_of_nonneg_left (hB w) hΔt
  have hsq : ‖explicitEulerLinear (-γ • LinearMap.id + B) Δt w‖ ^ 2 ≤
      ((1 - γ * Δt) * ‖w‖) ^ 2 := by
    rw [norm_explicitEulerLinear_neg_smul_id_add_sq, mul_pow]
    linarith
  have hrhs : 0 ≤ (1 - γ * Δt) * ‖w‖ := mul_nonneg hcfl (norm_nonneg w)
  nlinarith [norm_nonneg (explicitEulerLinear (-γ • LinearMap.id + B) Δt w)]

/-- Uniform-in-time projected truncation error bound for dissipative linear explicit Euler time
stepping `x_{k+1} = P ((I + Δt (-γ I + B)) x_k)` on any nontrivial real inner product space `H`. -/
theorem norm_projectedTruncationError_dissipative_euler_le [Nontrivial H]
    {P : H → H} {B : H →ₗ[ℝ] H} {ε γ Δt : ℝ} (x₀ : H)
    (hΔt : 0 < Δt) (hγ : 0 < γ) (hcfl : 0 ≤ 1 - γ * Δt)
    (hP : ∀ v : H, ‖P v - v‖ ≤ ε)
    (hB : ∀ w : H, Δt * ‖B w‖ ^ 2 ≤ -2 * (1 - γ * Δt) * ⟪w, B w⟫) (k : ℕ) :
    ‖projectedTruncationError P (explicitEulerLinear (-γ • LinearMap.id + B) Δt) x₀ x₀ k‖ ≤
        ((1 - (1 - γ * Δt) ^ k) / (γ * Δt)) * ε ∧
      ((1 - (1 - γ * Δt) ^ k) / (γ * Δt)) * ε ≤ ε / (γ * Δt) :=
  norm_projectedTruncationError_contractive_euler_le x₀ hΔt hγ hP
    (norm_explicitEulerLinear_sub_le_of_dissipative hΔt.le hcfl hB) k

end DissipativeEuler

/-! ### Sharpness Attainment on `ℝ` and Subsingleton Counterexample -/

section Benchmarks

/-- Exact scalar formula `e_k = k * ε` for the constant-shift projection `v ↦ v + ε` and identity
dynamics `F = id` on `ℝ`. -/
theorem projectedTruncationError_add_const_id (ε x₀ : ℝ) (k : ℕ) :
    projectedTruncationError (fun v : ℝ ↦ v + ε) id x₀ x₀ k = (k : ℝ) * ε := by
  have hroll : ∀ n : ℕ,
      projectedRollout (fun v : ℝ ↦ v + ε) id x₀ n = x₀ + (n : ℝ) * ε := by
    intro n
    induction n with
    | zero => simp only [projectedRollout_zero, Nat.cast_zero, zero_mul, add_zero]
    | succ n ih =>
      rw [projectedRollout_succ, id_eq, ih, Nat.cast_add, Nat.cast_one]
      ring
  have huntr : ∀ n : ℕ, untruncatedRollout (id : ℝ → ℝ) x₀ n = x₀ := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [untruncatedRollout_succ, id_eq, ih]
  rw [projectedTruncationError_def, hroll k, huntr k]
  ring

/-- Sharpness of the neutral `q = 1` linear bound `k * ε`: on `ℝ` with `P v = v + ε` (`0 ≤ ε`)
and `F = id`, all hypotheses of `norm_projectedTruncationError_le_mul_of_eq_one` hold and
`‖e_k‖ = k * ε` for every step `k`. -/
theorem norm_projectedTruncationError_add_const_id {ε : ℝ} (hε : 0 ≤ ε) (x₀ : ℝ) (k : ℕ) :
    (∀ v : ℝ, ‖(v + ε) - v‖ ≤ ε) ∧
      (∀ u v : ℝ, ‖(id : ℝ → ℝ) u - (id : ℝ → ℝ) v‖ ≤ 1 * ‖u - v‖) ∧
      ‖projectedTruncationError (fun v : ℝ ↦ v + ε) id x₀ x₀ k‖ = (k : ℝ) * ε := by
  refine ⟨fun v ↦ ?_, fun u v ↦ ?_, ?_⟩
  · rw [add_sub_cancel_left, Real.norm_eq_abs, abs_of_nonneg hε]
  · simp only [id_eq, one_mul, le_refl]
  · rw [projectedTruncationError_add_const_id, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (Nat.cast_nonneg k) hε)]

/-- Exact scalar formula `e_k = (∑ j ∈ range k, q ^ j) * ε` for the constant-shift projection
`v ↦ v + ε` and linear scaling dynamics `F v = q * v` on `ℝ`. -/
theorem projectedTruncationError_add_const_mul (q ε x₀ : ℝ) (k : ℕ) :
    projectedTruncationError (fun v : ℝ ↦ v + ε) (fun v : ℝ ↦ q * v) x₀ x₀ k =
      (∑ j ∈ Finset.range k, q ^ j) * ε := by
  have hroll : ∀ n : ℕ,
      projectedRollout (fun v : ℝ ↦ v + ε) (fun v : ℝ ↦ q * v) x₀ n =
        q ^ n * x₀ + (∑ j ∈ Finset.range n, q ^ j) * ε := by
    intro n
    induction n with
    | zero => simp only [projectedRollout_zero, pow_zero, one_mul, Finset.range_zero,
        Finset.sum_empty, zero_mul, add_zero]
    | succ n ih =>
      rw [projectedRollout_succ, ih, sum_range_pow_succ, pow_succ']
      ring
  have huntr : ∀ n : ℕ, untruncatedRollout (fun v : ℝ ↦ q * v) x₀ n = q ^ n * x₀ := by
    intro n
    induction n with
    | zero => simp only [untruncatedRollout_zero, pow_zero, one_mul]
    | succ n ih =>
      rw [untruncatedRollout_succ, ih, pow_succ']
      ring
  rw [projectedTruncationError_def, hroll k, huntr k]
  ring

/-- Sharpness of the contractive `0 ≤ q < 1` bound `((1 - q ^ k) / (1 - q)) * ε`: on `ℝ` with
`P v = v + ε` (`0 ≤ ε`) and `F v = q * v`, all hypotheses of
`norm_projectedTruncationError_le_of_lt_one` hold and `‖e_k‖ = ((1 - q ^ k) / (1 - q)) * ε` for
every step `k`. -/
theorem norm_projectedTruncationError_add_const_mul {q ε : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hε : 0 ≤ ε) (x₀ : ℝ) (k : ℕ) :
    (∀ v : ℝ, ‖(v + ε) - v‖ ≤ ε) ∧
      (∀ u v : ℝ, ‖q * u - q * v‖ ≤ q * ‖u - v‖) ∧
      ‖projectedTruncationError (fun v : ℝ ↦ v + ε) (fun v : ℝ ↦ q * v) x₀ x₀ k‖ =
        ((1 - q ^ k) / (1 - q)) * ε := by
  refine ⟨fun v ↦ ?_, fun u v ↦ ?_, ?_⟩
  · rw [add_sub_cancel_left, Real.norm_eq_abs, abs_of_nonneg hε]
  · rw [← mul_sub, norm_mul, Real.norm_eq_abs, abs_of_nonneg hq0]
  · have hsum_nonneg : 0 ≤ (∑ j ∈ Finset.range k, q ^ j) * ε :=
      mul_nonneg (Finset.sum_nonneg fun j _ ↦ pow_nonneg hq0 j) hε
    rw [projectedTruncationError_add_const_mul, Real.norm_eq_abs, abs_of_nonneg hsum_nonneg,
      geom_sum_eq_one_sub_div hq1 k]

/-- Hypothesis-sharpness counterexample on the subsingleton normed group `Unit`: when
`[Nontrivial E]` is omitted, `0 < Δt`, `0 < γ`, `∀ v, ‖P v - v‖ ≤ ε`, and
`∀ u v, ‖F u - F v‖ ≤ (1 - γ * Δt) * ‖u - v‖` can all hold simultaneously (e.g. with `ε = 1`,
`γ = 3`, `Δt = 1`, `k = 2`, so `1 - γ * Δt = -2 < 0`) while the bound
`‖e_k‖ ≤ ((1 - (1 - γ * Δt) ^ k) / (γ * Δt)) * ε` of
`norm_projectedTruncationError_contractive_euler_le` is strictly violated (`0 ≤ -1` fails). -/
theorem exists_subsingleton_contractive_euler_counterexample :
    ∃ (P F : Unit → Unit) (x₀ : Unit) (ε γ Δt : ℝ) (k : ℕ),
      0 < Δt ∧ 0 < γ ∧
      (∀ v : Unit, ‖P v - v‖ ≤ ε) ∧
      (∀ u v : Unit, ‖F u - F v‖ ≤ (1 - γ * Δt) * ‖u - v‖) ∧
      ¬ ‖projectedTruncationError P F x₀ x₀ k‖ ≤ ((1 - (1 - γ * Δt) ^ k) / (γ * Δt)) * ε := by
  refine ⟨id, id, (), 1, 3, 1, 2, zero_lt_one, by norm_num, fun _ ↦ ?_, fun _ _ ↦ ?_, ?_⟩
  · simp only [id_eq, sub_self, norm_zero]
    norm_num
  · simp only [id_eq, sub_self, norm_zero, mul_zero, le_refl]
  · rw [projectedTruncationError_id_same, norm_zero]
    norm_num

end Benchmarks

end PaperLib.NumericalAnalysis
