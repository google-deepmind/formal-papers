/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# 1D Immersed Interface Method: One-Sided Jumps, Stencil Weights, and Consistency

One-dimensional Immersed Interface Method (IIM) infrastructure on `ℝ → ℝ`:

1. **One-sided limits and jump operators**: `NumericalAnalysis.rightLimitAt`,
   `NumericalAnalysis.leftLimitAt`, `NumericalAnalysis.jumpAt`,
   `NumericalAnalysis.backwardJumpAt`, `NumericalAnalysis.derivJumpAt`, and
   `NumericalAnalysis.backwardDerivJumpAt` with guarded algebraic rules, congruence,
   continuity vanishing, and derivative-jump evaluation.
2. **Undetermined-coefficients stencil weights**: `NumericalAnalysis.iimForwardWeights`
   and `NumericalAnalysis.iimBackwardWeights`, moment conditions, and unique solvability
   on any nondegenerate step `a < b`.
3. **Jump-corrected difference quotients and $\mathcal{O}(h)$ consistency**:
   `NumericalAnalysis.iimForwardCorrection`,
   `NumericalAnalysis.iimBackwardCorrection`,
   `NumericalAnalysis.iimForwardDiff`, `NumericalAnalysis.iimBackwardDiff`,
   zero-jump reductions, affine and piecewise-affine exactness, regular-interval $\mathcal{O}(h)$
   bounds, and irregular-interval $\mathcal{O}(h)$ bounds for both strict interior interfaces
   `a < α < b` and arbitrary `a ≤ α ≤ b` (`a < b`) when `u` is continuous across `α`.
4. **Sharpness and failure witnesses**: analysis of `u t = max 0 (t - 1 / 2)` on
   `[1 / 2 - h / 2, 1 / 2 + h / 2]` (`0 < h`) showing exact recovery (`0` error) for IIM versus
   constant $\mathcal{O}(1)$ error (`1 / 2` uncorrected, `1` wrong-endpoint), plus a discontinuous
   jump witness.

## Main definitions

* `NumericalAnalysis.rightLimitAt`, `NumericalAnalysis.leftLimitAt`,
  `NumericalAnalysis.jumpAt`, `NumericalAnalysis.backwardJumpAt`,
  `NumericalAnalysis.derivJumpAt`, `NumericalAnalysis.backwardDerivJumpAt`:
  one-sided limits and forward/backward jump operators for a function and its derivative.
* `NumericalAnalysis.iimForwardWeights`,
  `NumericalAnalysis.iimBackwardWeights`: two-point IIM stencil weights (the backward weights
  are oriented from `b` toward `a` and approximate `-u'` rather than `+u'`).
* `NumericalAnalysis.iimForwardCorrection`,
  `NumericalAnalysis.iimBackwardCorrection`,
  `NumericalAnalysis.iimForwardDiff`, `NumericalAnalysis.iimBackwardDiff`:
  jump-correction terms and jump-corrected forward (`+u'`) and backward (`-u'`, directional
  derivative from `b` toward `a`) difference quotients.

## Main results

* `NumericalAnalysis.backwardJumpAt_eq_neg_jumpAt`,
  `NumericalAnalysis.backwardDerivJumpAt_eq_neg_derivJumpAt`,
  `NumericalAnalysis.jumpAt_eq_sub`, `NumericalAnalysis.backwardJumpAt_eq_sub`,
  `NumericalAnalysis.jumpAt_eq_zero_of_continuousAt`,
  `NumericalAnalysis.jumpAt_add`, `NumericalAnalysis.jumpAt_sub`,
  `NumericalAnalysis.jumpAt_const_smul`, `NumericalAnalysis.jumpAt_const`,
  `NumericalAnalysis.derivJumpAt_eq_sub`: algebraic and analytic jump identities.
* `NumericalAnalysis.iimForwardWeights_unique`,
  `NumericalAnalysis.iimBackwardWeights_unique`,
  `NumericalAnalysis.iimForwardDiff_zero_jump`,
  `NumericalAnalysis.iimBackwardDiff_zero_jump`: stencil uniqueness and zero-jump
  reductions.
* `PaperLib.NumericalAnalysis.abs_sub_taylor1_right_le`,
  `PaperLib.NumericalAnalysis.abs_sub_taylor1_left_le`,
  `NumericalAnalysis.abs_forwardDiff_sub_deriv_le`,
  `NumericalAnalysis.abs_backwardDiff_sub_neg_deriv_le`,
  `NumericalAnalysis.abs_iimForwardDiff_sub_derivLeft_le`,
  `NumericalAnalysis.abs_iimBackwardDiff_sub_neg_derivRight_le`,
  `NumericalAnalysis.abs_iimForwardDiff_sub_derivLeft_le_of_continuous`,
  `NumericalAnalysis.abs_iimBackwardDiff_sub_neg_derivRight_le_of_continuous`:
  first-order Taylor remainder bounds and $\mathcal{O}(h)$ consistency bounds on regular and
  irregular intervals.
* `NumericalAnalysis.iimForwardDiff_max_zero_sub_half_eq_zero`,
  `NumericalAnalysis.iimForwardDiff_max_zero_sub_half_uncorrected_eq`,
  `NumericalAnalysis.not_tendsto_iimForwardDiff_max_zero_sub_half_uncorrected`,
  `NumericalAnalysis.iimForwardDiff_max_zero_sub_half_wrong_endpoint_eq`,
  `NumericalAnalysis.not_tendsto_iimForwardDiff_max_zero_sub_half_wrong_endpoint`:
  sharpness and failure witnesses.

## References

* R. J. LeVeque and Z. Li, *The immersed interface method for elliptic equations with
  discontinuous coefficients and singular sources*, SIAM J. Numer. Anal. **31** (1994), no. 4,
  1019–1044, doi:10.1137/0731054.
* R. J. LeVeque, *Finite Difference Methods for Ordinary and Partial Differential Equations:
  Steady-State and Time-Dependent Problems* (2007), SIAM, Philadelphia, PA, Ch. 1 (§§1.1–1.4),
  doi:10.1137/1.9780898717839, ISBN 978-0-89871-629-0.
* Z. Li and K. Ito, *The Immersed Interface Method: Numerical Solutions of PDEs Involving
  Interfaces and Irregular Domains*, Frontiers in Applied Mathematics, Vol. 33, SIAM,
  Philadelphia, PA, 2006, doi:10.1137/1.9780898717464, ISBN 978-0-89871-609-2.
* Ryan H. Vogt, Sarah Strikwerda, *Solving Bang-Bang Problems Using The Immersed Interface
  Method and Integer Programming*, arXiv:2104.08649 (2021) (source licensed under CC BY 4.0).

## Tags

immersed interface method, finite differences, jump operators, truncation error, numerical analysis
-/

public section

open Filter Set
open scoped Topology

namespace NumericalAnalysis

/-! ### 1. One-Sided Limits and Jump Operators -/

section OneSidedJumps

/-- Right-hand limit $\lim_{t \to \alpha^+} u(t)$ at `α` via `Filter.limUnder (𝓝[>] α) u`.
Returns a totalized default when the right limit does not exist; prefer guarded lemmas. -/
@[expose] noncomputable def rightLimitAt (u : ℝ → ℝ) (α : ℝ) : ℝ := limUnder (𝓝[>] α) u

/-- Left-hand limit $\lim_{t \to \alpha^-} u(t)$ at `α` via `Filter.limUnder (𝓝[<] α) u`.
Returns a totalized default when the left limit does not exist; prefer guarded lemmas. -/
@[expose] noncomputable def leftLimitAt (u : ℝ → ℝ) (α : ℝ) : ℝ := limUnder (𝓝[<] α) u

/-- Forward jump $[u]_\alpha = u^+(\alpha) - u^-(\alpha)$ of `u : ℝ → ℝ` at `α`. -/
@[expose] noncomputable def jumpAt (u : ℝ → ℝ) (α : ℝ) : ℝ := rightLimitAt u α - leftLimitAt u α

/-- Backward jump $[u]_\alpha^{\leftarrow} = u^-(\alpha) - u^+(\alpha)$ of `u : ℝ → ℝ` at `α`. -/
@[expose] noncomputable def backwardJumpAt (u : ℝ → ℝ) (α : ℝ) : ℝ :=
  leftLimitAt u α - rightLimitAt u α

/-- Forward derivative jump $[u']_\alpha = (u')^+(\alpha) - (u')^-(\alpha)$ at `α`. -/
@[expose] noncomputable def derivJumpAt (u : ℝ → ℝ) (α : ℝ) : ℝ := jumpAt (deriv u) α

/-- Backward derivative jump $[u']_\alpha^{\leftarrow} = (u')^-(\alpha) - (u')^+(\alpha)$ at
`α`. -/
@[expose] noncomputable def backwardDerivJumpAt (u : ℝ → ℝ) (α : ℝ) : ℝ :=
  backwardJumpAt (deriv u) α

/-- Definitional unfolding of `NumericalAnalysis.rightLimitAt`. -/
theorem rightLimitAt_def (u : ℝ → ℝ) (α : ℝ) : rightLimitAt u α = limUnder (𝓝[>] α) u := rfl

/-- Definitional unfolding of `NumericalAnalysis.leftLimitAt`. -/
theorem leftLimitAt_def (u : ℝ → ℝ) (α : ℝ) : leftLimitAt u α = limUnder (𝓝[<] α) u := rfl

/-- Definitional unfolding of `NumericalAnalysis.jumpAt`. -/
theorem jumpAt_def (u : ℝ → ℝ) (α : ℝ) : jumpAt u α = rightLimitAt u α - leftLimitAt u α := rfl

/-- Definitional unfolding of `NumericalAnalysis.backwardJumpAt`. -/
theorem backwardJumpAt_def (u : ℝ → ℝ) (α : ℝ) :
    backwardJumpAt u α = leftLimitAt u α - rightLimitAt u α := rfl

/-- Definitional unfolding of `NumericalAnalysis.derivJumpAt`. -/
theorem derivJumpAt_def (u : ℝ → ℝ) (α : ℝ) : derivJumpAt u α = jumpAt (deriv u) α := rfl

/-- Definitional unfolding of `NumericalAnalysis.backwardDerivJumpAt`. -/
theorem backwardDerivJumpAt_def (u : ℝ → ℝ) (α : ℝ) :
    backwardDerivJumpAt u α = backwardJumpAt (deriv u) α := rfl

/-- Identifying `rightLimitAt u α` when `u` tends to `y` from the right at `α`. -/
theorem rightLimitAt_eq_of_tendsto {u : ℝ → ℝ} {α y : ℝ}
    (hu : Tendsto u (𝓝[>] α) (𝓝 y)) : rightLimitAt u α = y := hu.limUnder_eq

/-- Identifying `leftLimitAt u α` when `u` tends to `y` from the left at `α`. -/
theorem leftLimitAt_eq_of_tendsto {u : ℝ → ℝ} {α y : ℝ}
    (hu : Tendsto u (𝓝[<] α) (𝓝 y)) : leftLimitAt u α = y := hu.limUnder_eq

/-- Whenever `u` has a right-hand limit at `α`, it tends to `rightLimitAt u α` along `𝓝[>] α`. -/
theorem tendsto_rightLimitAt {u : ℝ → ℝ} {α : ℝ} (hu : ∃ y, Tendsto u (𝓝[>] α) (𝓝 y)) :
    Tendsto u (𝓝[>] α) (𝓝 (rightLimitAt u α)) := tendsto_nhds_limUnder hu

/-- Whenever `u` has a left-hand limit at `α`, it tends to `leftLimitAt u α` along `𝓝[<] α`. -/
theorem tendsto_leftLimitAt {u : ℝ → ℝ} {α : ℝ} (hu : ∃ y, Tendsto u (𝓝[<] α) (𝓝 y)) :
    Tendsto u (𝓝[<] α) (𝓝 (leftLimitAt u α)) := tendsto_nhds_limUnder hu

/-- Congruence of `rightLimitAt` under eventual equality along `𝓝[>] α`. -/
theorem rightLimitAt_congr {u v : ℝ → ℝ} {α : ℝ} (h : u =ᶠ[𝓝[>] α] v) :
    rightLimitAt u α = rightLimitAt v α := by
  simp only [rightLimitAt_def, limUnder, Filter.map_congr h]

/-- Congruence of `leftLimitAt` under eventual equality along `𝓝[<] α`. -/
theorem leftLimitAt_congr {u v : ℝ → ℝ} {α : ℝ} (h : u =ᶠ[𝓝[<] α] v) :
    leftLimitAt u α = leftLimitAt v α := by
  simp only [leftLimitAt_def, limUnder, Filter.map_congr h]

/-- Congruence of `jumpAt` under eventual equality on both one-sided punctured neighborhoods. -/
theorem jumpAt_congr {u v : ℝ → ℝ} {α : ℝ} (hL : u =ᶠ[𝓝[<] α] v) (hR : u =ᶠ[𝓝[>] α] v) :
    jumpAt u α = jumpAt v α := by
  rw [jumpAt_def, jumpAt_def, rightLimitAt_congr hR, leftLimitAt_congr hL]

/-- If `u` is continuous within `Ioi α` at `α`, then `rightLimitAt u α = u α`. -/
theorem rightLimitAt_of_continuousWithinAt {u : ℝ → ℝ} {α : ℝ}
    (hu : ContinuousWithinAt u (Ioi α) α) : rightLimitAt u α = u α :=
  rightLimitAt_eq_of_tendsto hu.tendsto

/-- If `u` is continuous within `Iio α` at `α`, then `leftLimitAt u α = u α`. -/
theorem leftLimitAt_of_continuousWithinAt {u : ℝ → ℝ} {α : ℝ}
    (hu : ContinuousWithinAt u (Iio α) α) : leftLimitAt u α = u α :=
  leftLimitAt_eq_of_tendsto hu.tendsto

/-- If `u` is continuous at `α`, then `rightLimitAt u α = u α`. -/
theorem rightLimitAt_of_continuousAt {u : ℝ → ℝ} {α : ℝ} (hu : ContinuousAt u α) :
    rightLimitAt u α = u α := rightLimitAt_of_continuousWithinAt hu.continuousWithinAt

/-- If `u` is continuous at `α`, then `leftLimitAt u α = u α`. -/
theorem leftLimitAt_of_continuousAt {u : ℝ → ℝ} {α : ℝ} (hu : ContinuousAt u α) :
    leftLimitAt u α = u α := leftLimitAt_of_continuousWithinAt hu.continuousWithinAt

/-- The backward jump is the negation of the forward jump: `backwardJumpAt u α = -jumpAt u α`. -/
theorem backwardJumpAt_eq_neg_jumpAt (u : ℝ → ℝ) (α : ℝ) : backwardJumpAt u α = -jumpAt u α := by
  rw [backwardJumpAt_def, jumpAt_def]; ring

/-- The backward derivative jump is the negation of the forward derivative jump. -/
theorem backwardDerivJumpAt_eq_neg_derivJumpAt (u : ℝ → ℝ) (α : ℝ) :
    backwardDerivJumpAt u α = -derivJumpAt u α := backwardJumpAt_eq_neg_jumpAt (deriv u) α

/-- Explicit difference evaluation `jumpAt u α = uR - uL` from one-sided limits `uL`, `uR`. -/
theorem jumpAt_eq_sub {u : ℝ → ℝ} {α uL uR : ℝ}
    (huL : Tendsto u (𝓝[<] α) (𝓝 uL)) (huR : Tendsto u (𝓝[>] α) (𝓝 uR)) :
    jumpAt u α = uR - uL := by
  rw [jumpAt_def, rightLimitAt_eq_of_tendsto huR, leftLimitAt_eq_of_tendsto huL]

/-- Explicit difference evaluation `backwardJumpAt u α = uL - uR` from one-sided limits. -/
theorem backwardJumpAt_eq_sub {u : ℝ → ℝ} {α uL uR : ℝ}
    (huL : Tendsto u (𝓝[<] α) (𝓝 uL)) (huR : Tendsto u (𝓝[>] α) (𝓝 uR)) :
    backwardJumpAt u α = uL - uR := by
  rw [backwardJumpAt_eq_neg_jumpAt, jumpAt_eq_sub huL huR]; ring

/-- Continuity at `α` forces `jumpAt u α = 0`. -/
theorem jumpAt_eq_zero_of_continuousAt {u : ℝ → ℝ} {α : ℝ} (hu : ContinuousAt u α) :
    jumpAt u α = 0 := by
  rw [jumpAt_def, rightLimitAt_of_continuousAt hu, leftLimitAt_of_continuousAt hu, sub_self]

/-- Continuity at `α` forces `backwardJumpAt u α = 0`. -/
theorem backwardJumpAt_eq_zero_of_continuousAt {u : ℝ → ℝ} {α : ℝ} (hu : ContinuousAt u α) :
    backwardJumpAt u α = 0 := by
  rw [backwardJumpAt_eq_neg_jumpAt, jumpAt_eq_zero_of_continuousAt hu, neg_zero]

/-- Right limit of a constant function equals the constant. -/
@[simp] theorem rightLimitAt_const (c α : ℝ) : rightLimitAt (fun _ ↦ c) α = c :=
  rightLimitAt_eq_of_tendsto tendsto_const_nhds

/-- Left limit of a constant function equals the constant. -/
@[simp] theorem leftLimitAt_const (c α : ℝ) : leftLimitAt (fun _ ↦ c) α = c :=
  leftLimitAt_eq_of_tendsto tendsto_const_nhds

/-- Jump of a constant function vanishes identically. -/
@[simp] theorem jumpAt_const (c α : ℝ) : jumpAt (fun _ ↦ c) α = 0 := by
  rw [jumpAt_def, rightLimitAt_const, leftLimitAt_const, sub_self]

/-- Backward jump of a constant function vanishes identically. -/
@[simp] theorem backwardJumpAt_const (c α : ℝ) : backwardJumpAt (fun _ ↦ c) α = 0 := by
  rw [backwardJumpAt_eq_neg_jumpAt, jumpAt_const, neg_zero]

/-- Derivative jump of a constant function vanishes identically. -/
@[simp] theorem derivJumpAt_const (c α : ℝ) : derivJumpAt (fun _ ↦ c) α = 0 := by
  rw [derivJumpAt_def]; simp only [deriv_const']; exact jumpAt_const 0 α

/-- Backward derivative jump of a constant function vanishes identically. -/
@[simp] theorem backwardDerivJumpAt_const (c α : ℝ) :
    backwardDerivJumpAt (fun _ ↦ c) α = 0 := by
  rw [backwardDerivJumpAt_eq_neg_derivJumpAt, derivJumpAt_const, neg_zero]

/-- Additivity of `rightLimitAt` when both summands possess right-hand limits at `α`. -/
theorem rightLimitAt_add {u v : ℝ → ℝ} {α : ℝ}
    (hu : ∃ y, Tendsto u (𝓝[>] α) (𝓝 y)) (hv : ∃ y, Tendsto v (𝓝[>] α) (𝓝 y)) :
    rightLimitAt (fun t ↦ u t + v t) α = rightLimitAt u α + rightLimitAt v α :=
  rightLimitAt_eq_of_tendsto ((tendsto_rightLimitAt hu).add (tendsto_rightLimitAt hv))

/-- Additivity of `leftLimitAt` when both summands possess left-hand limits at `α`. -/
theorem leftLimitAt_add {u v : ℝ → ℝ} {α : ℝ}
    (hu : ∃ y, Tendsto u (𝓝[<] α) (𝓝 y)) (hv : ∃ y, Tendsto v (𝓝[<] α) (𝓝 y)) :
    leftLimitAt (fun t ↦ u t + v t) α = leftLimitAt u α + leftLimitAt v α :=
  leftLimitAt_eq_of_tendsto ((tendsto_leftLimitAt hu).add (tendsto_leftLimitAt hv))

/-- Additivity of `jumpAt` when both summands possess left- and right-hand limits at `α`. -/
theorem jumpAt_add {u v : ℝ → ℝ} {α : ℝ}
    (huL : ∃ y, Tendsto u (𝓝[<] α) (𝓝 y)) (huR : ∃ y, Tendsto u (𝓝[>] α) (𝓝 y))
    (hvL : ∃ y, Tendsto v (𝓝[<] α) (𝓝 y)) (hvR : ∃ y, Tendsto v (𝓝[>] α) (𝓝 y)) :
    jumpAt (fun t ↦ u t + v t) α = jumpAt u α + jumpAt v α := by
  rw [jumpAt_def, jumpAt_def, jumpAt_def, rightLimitAt_add huR hvR, leftLimitAt_add huL hvL]; ring

/-- Subtractivity of `rightLimitAt` when both terms possess right-hand limits at `α`. -/
theorem rightLimitAt_sub {u v : ℝ → ℝ} {α : ℝ}
    (hu : ∃ y, Tendsto u (𝓝[>] α) (𝓝 y)) (hv : ∃ y, Tendsto v (𝓝[>] α) (𝓝 y)) :
    rightLimitAt (fun t ↦ u t - v t) α = rightLimitAt u α - rightLimitAt v α :=
  rightLimitAt_eq_of_tendsto ((tendsto_rightLimitAt hu).sub (tendsto_rightLimitAt hv))

/-- Subtractivity of `leftLimitAt` when both terms possess left-hand limits at `α`. -/
theorem leftLimitAt_sub {u v : ℝ → ℝ} {α : ℝ}
    (hu : ∃ y, Tendsto u (𝓝[<] α) (𝓝 y)) (hv : ∃ y, Tendsto v (𝓝[<] α) (𝓝 y)) :
    leftLimitAt (fun t ↦ u t - v t) α = leftLimitAt u α - leftLimitAt v α :=
  leftLimitAt_eq_of_tendsto ((tendsto_leftLimitAt hu).sub (tendsto_leftLimitAt hv))

/-- Subtractivity of `jumpAt` when both terms possess left- and right-hand limits at `α`. -/
theorem jumpAt_sub {u v : ℝ → ℝ} {α : ℝ}
    (huL : ∃ y, Tendsto u (𝓝[<] α) (𝓝 y)) (huR : ∃ y, Tendsto u (𝓝[>] α) (𝓝 y))
    (hvL : ∃ y, Tendsto v (𝓝[<] α) (𝓝 y)) (hvR : ∃ y, Tendsto v (𝓝[>] α) (𝓝 y)) :
    jumpAt (fun t ↦ u t - v t) α = jumpAt u α - jumpAt v α := by
  rw [jumpAt_def, jumpAt_def, jumpAt_def, rightLimitAt_sub huR hvR, leftLimitAt_sub huL hvL]; ring

/-- Scalar-multiplication homogeneity of `rightLimitAt` when the right-hand limit exists. -/
theorem rightLimitAt_const_smul (c : ℝ) {u : ℝ → ℝ} {α : ℝ}
    (hu : ∃ y, Tendsto u (𝓝[>] α) (𝓝 y)) :
    rightLimitAt (fun t ↦ c * u t) α = c * rightLimitAt u α :=
  rightLimitAt_eq_of_tendsto ((tendsto_rightLimitAt hu).const_mul c)

/-- Scalar-multiplication homogeneity of `leftLimitAt` when the left-hand limit exists. -/
theorem leftLimitAt_const_smul (c : ℝ) {u : ℝ → ℝ} {α : ℝ}
    (hu : ∃ y, Tendsto u (𝓝[<] α) (𝓝 y)) :
    leftLimitAt (fun t ↦ c * u t) α = c * leftLimitAt u α :=
  leftLimitAt_eq_of_tendsto ((tendsto_leftLimitAt hu).const_mul c)

/-- Scalar-multiplication homogeneity of `jumpAt` when both one-sided limits exist. -/
theorem jumpAt_const_smul (c : ℝ) {u : ℝ → ℝ} {α : ℝ}
    (huL : ∃ y, Tendsto u (𝓝[<] α) (𝓝 y)) (huR : ∃ y, Tendsto u (𝓝[>] α) (𝓝 y)) :
    jumpAt (fun t ↦ c * u t) α = c * jumpAt u α := by
  rw [jumpAt_def, jumpAt_def, rightLimitAt_const_smul c huR, leftLimitAt_const_smul c huL]; ring

/-- Evaluating `derivJumpAt u α = dR - dL` when `u` has derivatives `fL`, `fR` on punctured
one-sided neighborhoods of `α` with one-sided limits `dL`, `dR`. -/
theorem derivJumpAt_eq_sub {u fL fR : ℝ → ℝ} {α dL dR : ℝ}
    (huL : ∀ᶠ t in 𝓝[<] α, HasDerivAt u (fL t) t)
    (huR : ∀ᶠ t in 𝓝[>] α, HasDerivAt u (fR t) t)
    (hfL : Tendsto fL (𝓝[<] α) (𝓝 dL)) (hfR : Tendsto fR (𝓝[>] α) (𝓝 dR)) :
    derivJumpAt u α = dR - dL :=
  jumpAt_eq_sub (hfL.congr' (huL.mono fun _ h ↦ h.deriv.symm))
    (hfR.congr' (huR.mono fun _ h ↦ h.deriv.symm))

/-- Evaluating `backwardDerivJumpAt u α = dL - dR` under one-sided punctured `HasDerivAt`
hypotheses. -/
theorem backwardDerivJumpAt_eq_sub {u fL fR : ℝ → ℝ} {α dL dR : ℝ}
    (huL : ∀ᶠ t in 𝓝[<] α, HasDerivAt u (fL t) t)
    (huR : ∀ᶠ t in 𝓝[>] α, HasDerivAt u (fR t) t)
    (hfL : Tendsto fL (𝓝[<] α) (𝓝 dL)) (hfR : Tendsto fR (𝓝[>] α) (𝓝 dR)) :
    backwardDerivJumpAt u α = dL - dR := by
  rw [backwardDerivJumpAt_eq_neg_derivJumpAt, derivJumpAt_eq_sub huL huR hfL hfR]; ring

/-- Punctured-neighborhood specialization of `derivJumpAt_eq_sub` using a single derivative
function `u'` on `𝓝[≠] α`. -/
theorem derivJumpAt_eq_sub_of_nhdsNE {u u' : ℝ → ℝ} {α dL dR : ℝ}
    (hu : ∀ᶠ t in 𝓝[≠] α, HasDerivAt u (u' t) t)
    (hL : Tendsto u' (𝓝[<] α) (𝓝 dL)) (hR : Tendsto u' (𝓝[>] α) (𝓝 dR)) :
    derivJumpAt u α = dR - dL :=
  derivJumpAt_eq_sub (hu.filter_mono (nhdsWithin_mono α fun _ ht ↦ ne_of_lt ht))
    (hu.filter_mono (nhdsWithin_mono α fun _ ht ↦ ne_of_gt ht)) hL hR

private lemma tendsto_nhdsLT_Icc {f : ℝ → ℝ} {a α : ℝ} (haα : a < α)
    (hf : ContinuousOn f (Icc a α)) : Tendsto f (𝓝[<] α) (𝓝 (f α)) :=
  (hf α ⟨haα.le, le_rfl⟩).tendsto.mono_left
    (nhdsWithin_le_iff.mpr (mem_of_superset (Ioo_mem_nhdsLT haα) Ioo_subset_Icc_self))

private lemma tendsto_nhdsGT_Icc {f : ℝ → ℝ} {α b : ℝ} (hαb : α < b)
    (hf : ContinuousOn f (Icc α b)) : Tendsto f (𝓝[>] α) (𝓝 (f α)) :=
  (hf α ⟨le_rfl, hαb.le⟩).tendsto.mono_left
    (nhdsWithin_le_iff.mpr (mem_of_superset (Ioo_mem_nhdsGT hαb) Ioo_subset_Icc_self))

/-- Evaluating `jumpAt u α = uR α - uL α` when `u` agrees with continuous left/right extensions
`uL` on `[a, α)` and `uR` on `(α, b]` across an interior point `a < α < b`. -/
theorem jumpAt_eq_of_eqOn {u uL uR : ℝ → ℝ} {a α b : ℝ}
    (haα : a < α) (hαb : α < b)
    (huL_eq : EqOn u uL (Ico a α)) (huR_eq : EqOn u uR (Ioc α b))
    (huL : ContinuousOn uL (Icc a α)) (huR : ContinuousOn uR (Icc α b)) :
    jumpAt u α = uR α - uL α := by
  have hL : Tendsto u (𝓝[<] α) (𝓝 (uL α)) :=
    (tendsto_nhdsLT_Icc haα huL).congr'
      (eventually_of_mem (Ioo_mem_nhdsLT haα) fun t ht ↦ (huL_eq ⟨ht.1.le, ht.2⟩).symm)
  have hR : Tendsto u (𝓝[>] α) (𝓝 (uR α)) :=
    (tendsto_nhdsGT_Icc hαb huR).congr'
      (eventually_of_mem (Ioo_mem_nhdsGT hαb) fun t ht ↦ (huR_eq ⟨ht.1, ht.2.le⟩).symm)
  exact jumpAt_eq_sub hL hR

/-- Evaluating `derivJumpAt u α = uR' α - uL' α` when `u` agrees with `C^1` left/right extensions
`uL` on `[a, α)` and `uR` on `(α, b]` across an interior point `a < α < b`. -/
theorem derivJumpAt_eq_of_eqOn {u uL uL' uR uR' : ℝ → ℝ} {a α b : ℝ}
    (haα : a < α) (hαb : α < b)
    (huL_eq : EqOn u uL (Ico a α)) (huR_eq : EqOn u uR (Ioc α b))
    (huL' : ContinuousOn uL' (Icc a α)) (hduL : ∀ t ∈ Ioo a α, HasDerivAt uL (uL' t) t)
    (huR' : ContinuousOn uR' (Icc α b)) (hduR : ∀ t ∈ Ioo α b, HasDerivAt uR (uR' t) t) :
    derivJumpAt u α = uR' α - uL' α := by
  have hdL : ∀ᶠ t in 𝓝[<] α, HasDerivAt u (uL' t) t := by
    filter_upwards [Ioo_mem_nhdsLT haα] with t ht
    exact (hduL t ht).congr_of_eventuallyEq
      (eventually_of_mem (Ioo_mem_nhds ht.1 ht.2) fun s hs ↦ huL_eq ⟨hs.1.le, hs.2⟩)
  have hdR : ∀ᶠ t in 𝓝[>] α, HasDerivAt u (uR' t) t := by
    filter_upwards [Ioo_mem_nhdsGT hαb] with t ht
    exact (hduR t ht).congr_of_eventuallyEq
      (eventually_of_mem (Ioo_mem_nhds ht.1 ht.2) fun s hs ↦ huR_eq ⟨hs.1, hs.2.le⟩)
  exact derivJumpAt_eq_sub hdL hdR (tendsto_nhdsLT_Icc haα huL') (tendsto_nhdsGT_Icc hαb huR')

end OneSidedJumps

/-! ### 2. Undetermined-Coefficients Stencil Weights -/

section StencilWeights

/-- Forward two-point IIM stencil weights `(c₁, c₂) = (1 / h, -1 / h)` for step width `h`. -/
@[expose] noncomputable def iimForwardWeights (h : ℝ) : ℝ × ℝ := (1 / h, -1 / h)

/-- Backward two-point IIM stencil weights `(c₁, c₂) = (-1 / h, 1 / h)` for step width `h`.
Note the sign convention: these weights are oriented from `b` toward `a` (first moment `-1`) and
therefore approximate the backward directional derivative `-u'` rather than the standard
backward-difference convention approximating `+u'`. -/
@[expose] noncomputable def iimBackwardWeights (h : ℝ) : ℝ × ℝ := (-1 / h, 1 / h)

/-- Definitional unfolding of `NumericalAnalysis.iimForwardWeights`. -/
theorem iimForwardWeights_def (h : ℝ) : iimForwardWeights h = (1 / h, -1 / h) := rfl

/-- Definitional unfolding of `NumericalAnalysis.iimBackwardWeights`. -/
theorem iimBackwardWeights_def (h : ℝ) : iimBackwardWeights h = (-1 / h, 1 / h) := rfl

/-- First coordinate of `iimForwardWeights h`. -/
@[simp, grind =] theorem iimForwardWeights_fst (h : ℝ) : (iimForwardWeights h).1 = h⁻¹ := by
  simp [iimForwardWeights]

/-- Second coordinate of `iimForwardWeights h`. -/
@[simp, grind =] theorem iimForwardWeights_snd (h : ℝ) : (iimForwardWeights h).2 = -h⁻¹ := by
  simp [iimForwardWeights, neg_div]

/-- First coordinate of `iimBackwardWeights h`. -/
@[simp, grind =] theorem iimBackwardWeights_fst (h : ℝ) : (iimBackwardWeights h).1 = -h⁻¹ := by
  simp [iimBackwardWeights, neg_div]

/-- Second coordinate of `iimBackwardWeights h`. -/
@[simp, grind =] theorem iimBackwardWeights_snd (h : ℝ) : (iimBackwardWeights h).2 = h⁻¹ := by
  simp [iimBackwardWeights]

/-- Zeroth-moment (sum-to-zero) condition for `iimForwardWeights h`. -/
theorem iimForwardWeights_sum (h : ℝ) : (iimForwardWeights h).1 + (iimForwardWeights h).2 = 0 := by
  simp

/-- Zeroth-moment (sum-to-zero) condition for `iimBackwardWeights h`. -/
theorem iimBackwardWeights_sum (h : ℝ) :
    (iimBackwardWeights h).1 + (iimBackwardWeights h).2 = 0 := by simp

/-- First-moment condition for `iimForwardWeights (b - a)` on any nondegenerate step `a ≠ b`. -/
theorem iimForwardWeights_moment {a b : ℝ} (hab : a ≠ b) (α : ℝ) :
    (iimForwardWeights (b - a)).1 * (b - α) + (iimForwardWeights (b - a)).2 * (a - α) = 1 := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  simp only [iimForwardWeights_fst, iimForwardWeights_snd]; field_simp; ring

/-- First-moment condition for `iimBackwardWeights (b - a)` on any nondegenerate step `a ≠ b`. -/
theorem iimBackwardWeights_moment {a b : ℝ} (hab : a ≠ b) (α : ℝ) :
    (iimBackwardWeights (b - a)).1 * (b - α) + (iimBackwardWeights (b - a)).2 * (a - α) = -1 := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  simp only [iimBackwardWeights_fst, iimBackwardWeights_snd]; field_simp; ring

/-- **Unique solvability of the forward IIM undetermined-coefficients system**: on any step
`a < b`, `c₁ + c₂ = 0 ∧ c₁ * (b - α) + c₂ * (a - α) = 1` holds iff
`c₁ = 1 / (b - a) ∧ c₂ = -(1 / (b - a))`. -/
theorem iimForwardWeights_unique {a b α c₁ c₂ : ℝ} (hab : a < b) :
    c₁ + c₂ = 0 ∧ c₁ * (b - α) + c₂ * (a - α) = 1 ↔
      c₁ = 1 / (b - a) ∧ c₂ = -(1 / (b - a)) := by
  have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  constructor
  · rintro ⟨hsum, hmom⟩
    have hc2 : c₂ = -c₁ := by linarith
    have hmul : c₁ * (b - a) = 1 := by
      calc c₁ * (b - a) = c₁ * (b - α) + (-c₁) * (a - α) := by ring
        _ = c₁ * (b - α) + c₂ * (a - α) := by rw [← hc2]
        _ = 1 := hmom
    have hc1 : c₁ = 1 / (b - a) := eq_div_of_mul_eq hba hmul
    exact ⟨hc1, by rw [hc2, hc1]⟩
  · rintro ⟨rfl, rfl⟩
    refine ⟨by ring, ?_⟩; field_simp; ring

/-- **Unique solvability of the backward IIM undetermined-coefficients system**: on any step
`a < b`, `c₁ + c₂ = 0 ∧ c₁ * (b - α) + c₂ * (a - α) = -1` holds iff
`c₁ = -(1 / (b - a)) ∧ c₂ = 1 / (b - a)`. -/
theorem iimBackwardWeights_unique {a b α c₁ c₂ : ℝ} (hab : a < b) :
    c₁ + c₂ = 0 ∧ c₁ * (b - α) + c₂ * (a - α) = -1 ↔
      c₁ = -(1 / (b - a)) ∧ c₂ = 1 / (b - a) := by
  have h := iimForwardWeights_unique (a := a) (b := b) (α := α) (c₁ := -c₁) (c₂ := -c₂) hab
  constructor
  · rintro ⟨hsum, hmom⟩
    have h' := h.mp ⟨by linarith, by linarith⟩
    exact ⟨by linarith [h'.1], by linarith [h'.2]⟩
  · rintro ⟨hc1, hc2⟩
    have h' := h.mpr ⟨by linarith [hc1], by linarith [hc2]⟩
    exact ⟨by linarith [h'.1], by linarith [h'.2]⟩

/-- Pair-equality equivalence for `iimForwardWeights (b - a)` when `a < b`. -/
theorem iimForwardWeights_eq_iff {a b α c₁ c₂ : ℝ} (hab : a < b) :
    c₁ + c₂ = 0 ∧ c₁ * (b - α) + c₂ * (a - α) = 1 ↔ (c₁, c₂) = iimForwardWeights (b - a) := by
  rw [iimForwardWeights_unique hab, iimForwardWeights_def, Prod.mk.injEq, neg_div]

/-- Pair-equality equivalence for `iimBackwardWeights (b - a)` when `a < b`. -/
theorem iimBackwardWeights_eq_iff {a b α c₁ c₂ : ℝ} (hab : a < b) :
    c₁ + c₂ = 0 ∧ c₁ * (b - α) + c₂ * (a - α) = -1 ↔ (c₁, c₂) = iimBackwardWeights (b - a) := by
  rw [iimBackwardWeights_unique hab, iimBackwardWeights_def, Prod.mk.injEq, neg_div]

end StencilWeights

/-! ### 3. Jump-Corrected Difference Quotients and First-Order Consistency -/

section CorrectionsAndConsistency

/-- Forward IIM jump-correction term `(q + r * (b - α)) / h`. -/
@[expose] noncomputable def iimForwardCorrection (α q r b h : ℝ) : ℝ := (q + r * (b - α)) / h

/-- Backward IIM jump-correction term `(qBack + rBack * (a - α)) / h`, paired with the backward
directional-derivative operator `iimBackwardDiff` approximating `-u'`. -/
@[expose] noncomputable def iimBackwardCorrection (α qBack rBack a h : ℝ) : ℝ :=
  (qBack + rBack * (a - α)) / h

/-- Jump-corrected forward difference quotient `(u b - u a) / (b - a) - C_fwd`. -/
@[expose] noncomputable def iimForwardDiff (u : ℝ → ℝ) (α q r a b : ℝ) : ℝ :=
  (u b - u a) / (b - a) - iimForwardCorrection α q r b (b - a)

/-- Jump-corrected backward difference quotient `-((u b - u a) / (b - a)) - C_bwd`.
Note the sign convention: this operator approximates `-u'` (the directional derivative from `b`
toward `a`, i.e., `(u a - u b) / (b - a)` when jumps vanish) rather than the standard backward
difference approximating `+u'`. -/
@[expose] noncomputable def iimBackwardDiff (u : ℝ → ℝ) (α qBack rBack a b : ℝ) : ℝ :=
  -((u b - u a) / (b - a)) - iimBackwardCorrection α qBack rBack a (b - a)

/-- Definitional unfolding of `NumericalAnalysis.iimForwardCorrection`. -/
theorem iimForwardCorrection_def (α q r b h : ℝ) :
    iimForwardCorrection α q r b h = (q + r * (b - α)) / h := rfl

/-- Definitional unfolding of `NumericalAnalysis.iimBackwardCorrection`. -/
theorem iimBackwardCorrection_def (α qBack rBack a h : ℝ) :
    iimBackwardCorrection α qBack rBack a h = (qBack + rBack * (a - α)) / h := rfl

/-- Definitional unfolding of `NumericalAnalysis.iimForwardDiff`. -/
theorem iimForwardDiff_def (u : ℝ → ℝ) (α q r a b : ℝ) :
    iimForwardDiff u α q r a b = (u b - u a) / (b - a) - iimForwardCorrection α q r b (b - a) :=
  rfl

/-- Definitional unfolding of `NumericalAnalysis.iimBackwardDiff`. -/
theorem iimBackwardDiff_def (u : ℝ → ℝ) (α qBack rBack a b : ℝ) :
    iimBackwardDiff u α qBack rBack a b =
      -((u b - u a) / (b - a)) - iimBackwardCorrection α qBack rBack a (b - a) := rfl

/-- Vanishing of `iimForwardCorrection` when both solution and derivative jumps are zero. -/
@[simp, grind =] theorem iimForwardCorrection_zero (α b h : ℝ) :
    iimForwardCorrection α 0 0 b h = 0 := by simp [iimForwardCorrection]

/-- Vanishing of `iimBackwardCorrection` when both backward jumps are zero. -/
@[simp, grind =] theorem iimBackwardCorrection_zero (α a h : ℝ) :
    iimBackwardCorrection α 0 0 a h = 0 := by simp [iimBackwardCorrection]

/-- Zero-jump reduction of `iimForwardDiff` to the standard forward difference quotient. -/
@[simp, grind =] theorem iimForwardDiff_zero_jump (u : ℝ → ℝ) (α a b : ℝ) :
    iimForwardDiff u α 0 0 a b = (u b - u a) / (b - a) := by simp [iimForwardDiff]

/-- Zero-jump reduction of `iimBackwardDiff` to the negated difference quotient. -/
@[simp, grind =] theorem iimBackwardDiff_zero_jump (u : ℝ → ℝ) (α a b : ℝ) :
    iimBackwardDiff u α 0 0 a b = -((u b - u a) / (b - a)) := by simp [iimBackwardDiff]

/-- Weighted-stencil expansion of `iimForwardDiff` in terms of `iimForwardWeights (b - a)`. -/
theorem iimForwardDiff_eq_weights_sub (u : ℝ → ℝ) (α q r a b : ℝ) :
    iimForwardDiff u α q r a b =
      (iimForwardWeights (b - a)).1 * u b + (iimForwardWeights (b - a)).2 * u a -
        iimForwardCorrection α q r b (b - a) := by
  rw [iimForwardDiff_def, iimForwardWeights_fst, iimForwardWeights_snd]; ring

/-- Weighted-stencil expansion of `iimBackwardDiff` in terms of `iimBackwardWeights (b - a)`. -/
theorem iimBackwardDiff_eq_weights_sub (u : ℝ → ℝ) (α qBack rBack a b : ℝ) :
    iimBackwardDiff u α qBack rBack a b =
      (iimBackwardWeights (b - a)).1 * u b + (iimBackwardWeights (b - a)).2 * u a -
        iimBackwardCorrection α qBack rBack a (b - a) := by
  rw [iimBackwardDiff_def, iimBackwardWeights_fst, iimBackwardWeights_snd]; ring

/-- Additivity of `iimForwardDiff` jointly in the profile and jump parameters. -/
theorem iimForwardDiff_add (u v : ℝ → ℝ) (α q₁ q₂ r₁ r₂ a b : ℝ) :
    iimForwardDiff (fun t ↦ u t + v t) α (q₁ + q₂) (r₁ + r₂) a b =
      iimForwardDiff u α q₁ r₁ a b + iimForwardDiff v α q₂ r₂ a b := by
  simp only [iimForwardDiff_def, iimForwardCorrection_def]; ring

/-- Additivity of `iimBackwardDiff` jointly in the profile and backward jump parameters. -/
theorem iimBackwardDiff_add (u v : ℝ → ℝ) (α q₁ q₂ r₁ r₂ a b : ℝ) :
    iimBackwardDiff (fun t ↦ u t + v t) α (q₁ + q₂) (r₁ + r₂) a b =
      iimBackwardDiff u α q₁ r₁ a b + iimBackwardDiff v α q₂ r₂ a b := by
  simp only [iimBackwardDiff_def, iimBackwardCorrection_def]; ring

/-- Homogeneity of `iimForwardDiff` jointly in the profile and jump parameters. -/
theorem iimForwardDiff_const_mul (c : ℝ) (u : ℝ → ℝ) (α q r a b : ℝ) :
    iimForwardDiff (fun t ↦ c * u t) α (c * q) (c * r) a b = c * iimForwardDiff u α q r a b := by
  simp only [iimForwardDiff_def, iimForwardCorrection_def]; ring

/-- Homogeneity of `iimBackwardDiff` jointly in the profile and backward jump parameters. -/
theorem iimBackwardDiff_const_mul (c : ℝ) (u : ℝ → ℝ) (α qBack rBack a b : ℝ) :
    iimBackwardDiff (fun t ↦ c * u t) α (c * qBack) (c * rBack) a b =
      c * iimBackwardDiff u α qBack rBack a b := by
  simp only [iimBackwardDiff_def, iimBackwardCorrection_def]; ring

/-- Exactness of the uncorrected forward difference quotient on affine functions (`a ≠ b`). -/
theorem iimForwardDiff_affine (c d α : ℝ) {a b : ℝ} (hab : a ≠ b) :
    iimForwardDiff (fun t ↦ c + d * t) α 0 0 a b = d := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  rw [iimForwardDiff_zero_jump]; field_simp; ring

/-- Exactness of the uncorrected backward difference quotient on affine functions (`a ≠ b`). -/
theorem iimBackwardDiff_affine (c d α : ℝ) {a b : ℝ} (hab : a ≠ b) :
    iimBackwardDiff (fun t ↦ c + d * t) α 0 0 a b = -d := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  rw [iimBackwardDiff_zero_jump]; field_simp; ring

/-- Exactness of `iimForwardDiff` on piecewise-affine profiles across `a < α < b`. -/
theorem iimForwardDiff_piecewiseAffine (cL dL cR dR : ℝ) {a α b : ℝ}
    (haα : a < α) (hαb : α < b) :
    iimForwardDiff (fun t ↦ if t < α then cL + dL * (t - α) else cR + dR * (t - α))
      α (cR - cL) (dR - dL) a b = dL := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr (haα.trans hαb).ne'
  simp only [iimForwardDiff_def, iimForwardCorrection_def, haα, ↓reduceIte, not_lt.mpr hαb.le]
  field_simp; ring

/-- Exactness of `iimBackwardDiff` on piecewise-affine profiles across `a < α < b`. -/
theorem iimBackwardDiff_piecewiseAffine (cL dL cR dR : ℝ) {a α b : ℝ}
    (haα : a < α) (hαb : α < b) :
    iimBackwardDiff (fun t ↦ if t < α then cL + dL * (t - α) else cR + dR * (t - α))
      α (cL - cR) (dL - dR) a b = -dR := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr (haα.trans hαb).ne'
  simp only [iimBackwardDiff_def, iimBackwardCorrection_def, haα, ↓reduceIte, not_lt.mpr hαb.le]
  field_simp; ring

end CorrectionsAndConsistency

end NumericalAnalysis

namespace PaperLib.NumericalAnalysis

/-- First-order Taylor remainder bound at the left endpoint `a` on `[a, b]` (`a ≤ b`). -/
theorem abs_sub_taylor1_right_le {u u' u'' : ℝ → ℝ} {a b M : ℝ} (hab : a ≤ b)
    (hu : ContinuousOn u (Icc a b)) (hu' : ContinuousOn u' (Icc a b))
    (hdu : ∀ t ∈ Ioo a b, HasDerivAt u (u' t) t)
    (hdu' : ∀ t ∈ Ioo a b, HasDerivAt u' (u'' t) t) (hM : ∀ t ∈ Ioo a b, |u'' t| ≤ M) :
    |u b - u a - u' a * (b - a)| ≤ (M / 2) * (b - a) ^ 2 := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  let F : ℝ → ℝ := fun t ↦ u b - u t - u' t * (b - t)
  let G : ℝ → ℝ := fun t ↦ (b - t) ^ 2
  have hFc : ContinuousOn F (Icc a b) :=
    (continuousOn_const.sub hu).sub (hu'.mul (continuousOn_const.sub continuousOn_id))
  have hGc : ContinuousOn G (Icc a b) := (continuousOn_const.sub continuousOn_id).pow 2
  have hlin : ∀ t, HasDerivAt (fun s : ℝ ↦ b - s) (-1) t := fun t ↦ by
    simpa using (hasDerivAt_const t b).fun_sub (hasDerivAt_id' t)
  have hFd : ∀ t ∈ Ioo a b, HasDerivAt F (-u'' t * (b - t)) t := fun t ht ↦
    (((hasDerivAt_const t (u b)).fun_sub (hdu t ht)).fun_sub
      ((hdu' t ht).mul (hlin t))).congr_deriv (by ring)
  have hGd : ∀ t ∈ Ioo a b, HasDerivAt G (-2 * (b - t)) t := fun t _ ↦
    ((hlin t).pow 2).congr_deriv (by ring)
  obtain ⟨c, hc, hratio⟩ := exists_ratio_hasDerivAt_eq_ratio_slope F _ hlt hFc hFd G _ hGc hGd
  have hbc : b - c ≠ 0 := sub_ne_zero.mpr hc.2.ne'
  have hid : u b - u a - u' a * (b - a) = (1 / 2) * u'' c * (b - a) ^ 2 := by
    have h1 : (0 - (b - a) ^ 2) * (-u'' c * (b - c)) =
        (0 - (u b - u a - u' a * (b - a))) * (-2 * (b - c)) := by
      simpa only [F, G, sub_self, zero_pow two_ne_zero, mul_zero, sub_zero] using hratio
    have h2 : (b - a) ^ 2 * u'' c = 2 * (u b - u a - u' a * (b - a)) :=
      mul_right_cancel₀ hbc (by linear_combination h1)
    linarith
  rw [hid, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
    abs_of_nonneg (sq_nonneg (b - a))]
  have hcM : |u'' c| ≤ M := hM c hc
  nlinarith [sq_nonneg (b - a)]

/-- First-order Taylor remainder bound at the right endpoint `b` on `[a, b]` (`a ≤ b`). -/
theorem abs_sub_taylor1_left_le {u u' u'' : ℝ → ℝ} {a b M : ℝ} (hab : a ≤ b)
    (hu : ContinuousOn u (Icc a b)) (hu' : ContinuousOn u' (Icc a b))
    (hdu : ∀ t ∈ Ioo a b, HasDerivAt u (u' t) t)
    (hdu' : ∀ t ∈ Ioo a b, HasDerivAt u' (u'' t) t) (hM : ∀ t ∈ Ioo a b, |u'' t| ≤ M) :
    |u a - u b - u' b * (a - b)| ≤ (M / 2) * (b - a) ^ 2 := by
  have hmapIcc : MapsTo Neg.neg (Icc (-b) (-a)) (Icc a b) :=
    fun _ ht ↦ ⟨le_neg.mp ht.2, neg_le.mp ht.1⟩
  have hmapIoo : ∀ {t : ℝ}, t ∈ Ioo (-b) (-a) → -t ∈ Ioo a b :=
    fun ht ↦ ⟨lt_neg.mp ht.2, neg_lt.mp ht.1⟩
  have hrem := abs_sub_taylor1_right_le (u := fun t ↦ u (-t)) (u' := fun t ↦ -u' (-t))
    (u'' := fun t ↦ u'' (-t)) (neg_le_neg hab)
    (hu.comp continuousOn_neg hmapIcc) ((hu'.comp continuousOn_neg hmapIcc).neg)
    (fun t ht ↦ (HasDerivAt.comp t (hdu (-t) (hmapIoo ht)) (hasDerivAt_neg t)).congr_deriv
      (by ring))
    (fun t ht ↦ ((HasDerivAt.comp t (hdu' (-t) (hmapIoo ht))
      (hasDerivAt_neg t)).neg).congr_deriv (by ring))
    (fun t ht ↦ hM (-t) (hmapIoo ht))
  simpa only [neg_neg, show -u' b * (-a - -b) = u' b * (a - b) by ring,
    show (-a - -b) ^ 2 = (b - a) ^ 2 by ring] using hrem

end PaperLib.NumericalAnalysis

namespace NumericalAnalysis

section CorrectionsAndConsistency

private lemma nonneg_of_abs_le_on_Ioo {f : ℝ → ℝ} {a b M : ℝ} (hab : a < b)
    (hM : ∀ t ∈ Ioo a b, |f t| ≤ M) : 0 ≤ M := by
  obtain ⟨t, ht1, ht2⟩ := exists_between hab
  exact (abs_nonneg (f t)).trans (hM t ⟨ht1, ht2⟩)

/-- **Regular-interval $\mathcal{O}(h)$ consistency for forward differences**: if `u` is $C^1$ on
`[a, b]` (`a < b`) with `|u''| ≤ M` on `(a, b)`, then
`|(u b - u a) / (b - a) - u' a| ≤ (M / 2) * (b - a)`. -/
theorem abs_forwardDiff_sub_deriv_le {u u' u'' : ℝ → ℝ} {a b M : ℝ} (hab : a < b)
    (hu : ContinuousOn u (Icc a b)) (hu' : ContinuousOn u' (Icc a b))
    (hdu : ∀ t ∈ Ioo a b, HasDerivAt u (u' t) t)
    (hdu' : ∀ t ∈ Ioo a b, HasDerivAt u' (u'' t) t) (hM : ∀ t ∈ Ioo a b, |u'' t| ≤ M) :
    |(u b - u a) / (b - a) - u' a| ≤ (M / 2) * (b - a) := by
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  have hrem := PaperLib.NumericalAnalysis.abs_sub_taylor1_right_le hab.le hu hu' hdu hdu' hM
  rw [show (u b - u a) / (b - a) - u' a = (u b - u a - u' a * (b - a)) / (b - a) by
    field_simp [hba_pos.ne'], abs_div, abs_of_pos hba_pos, div_le_iff₀ hba_pos]
  calc |u b - u a - u' a * (b - a)| ≤ (M / 2) * (b - a) ^ 2 := hrem
    _ = (M / 2) * (b - a) * (b - a) := by ring

/-- **Regular-interval $\mathcal{O}(h)$ consistency for backward differences**: if `u` is $C^1$ on
`[a, b]` (`a < b`) with `|u''| ≤ M` on `(a, b)`, then
`|-((u b - u a) / (b - a)) - (-u' b)| ≤ (M / 2) * (b - a)`. -/
theorem abs_backwardDiff_sub_neg_deriv_le {u u' u'' : ℝ → ℝ} {a b M : ℝ} (hab : a < b)
    (hu : ContinuousOn u (Icc a b)) (hu' : ContinuousOn u' (Icc a b))
    (hdu : ∀ t ∈ Ioo a b, HasDerivAt u (u' t) t)
    (hdu' : ∀ t ∈ Ioo a b, HasDerivAt u' (u'' t) t) (hM : ∀ t ∈ Ioo a b, |u'' t| ≤ M) :
    |-((u b - u a) / (b - a)) - (-u' b)| ≤ (M / 2) * (b - a) := by
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  have hrem := PaperLib.NumericalAnalysis.abs_sub_taylor1_left_le hab.le hu hu' hdu hdu' hM
  rw [show -((u b - u a) / (b - a)) - (-u' b) = (u a - u b - u' b * (a - b)) / (b - a) by
    field_simp [hba_pos.ne']; ring, abs_div, abs_of_pos hba_pos, div_le_iff₀ hba_pos]
  calc |u a - u b - u' b * (a - b)| ≤ (M / 2) * (b - a) ^ 2 := hrem
    _ = (M / 2) * (b - a) * (b - a) := by ring

private lemma contDiffOn_Icc_two_bridge {u : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hu : ContDiffOn ℝ 2 u (Icc a b)) :
    ContinuousOn (derivWithin u (Icc a b)) (Icc a b) ∧
      (∀ t ∈ Ioo a b, HasDerivAt u (derivWithin u (Icc a b) t) t) ∧
      (∀ t ∈ Ioo a b, HasDerivAt (derivWithin u (Icc a b)) (iteratedDeriv 2 u t) t) := by
  have huniq : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  refine ⟨(hu.continuousOn_iteratedDerivWithin (m := 1) (by norm_num) huniq).congr fun t _ ↦ by
      rw [iteratedDerivWithin_one], fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have hdiff : DifferentiableAt ℝ u t :=
      (hu.differentiableOn (by norm_num) t (Ioo_subset_Icc_self ht)).differentiableAt
        (Icc_mem_nhds ht.1 ht.2)
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]
    exact hdiff.hasDerivAt
  · have hcd1 : ContDiffOn ℝ 1 (deriv u) (Ioo a b) :=
      (hu.mono Ioo_subset_Icc_self).deriv_of_isOpen isOpen_Ioo (by norm_num)
    have hdiff_d : DifferentiableAt ℝ (deriv u) t :=
      (hcd1.differentiableOn (by norm_num) t ht).differentiableAt (Ioo_mem_nhds ht.1 ht.2)
    have hderiv_at : HasDerivAt (deriv u) (iteratedDeriv 2 u t) t := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      exact hdiff_d.hasDerivAt
    refine hderiv_at.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    exact derivWithin_of_mem_nhds (Icc_mem_nhds hs.1 hs.2)

/-- `ContDiffOn ℝ 2` version of `abs_forwardDiff_sub_deriv_le` using `derivWithin u (Icc a b) a`.
-/
theorem abs_forwardDiff_sub_derivWithin_le_of_contDiffOn {u : ℝ → ℝ} {a b M : ℝ} (hab : a < b)
    (hu : ContDiffOn ℝ 2 u (Icc a b))
    (hM : ∀ t ∈ Ioo a b, |iteratedDeriv 2 u t| ≤ M) :
    |(u b - u a) / (b - a) - derivWithin u (Icc a b) a| ≤ (M / 2) * (b - a) := by
  obtain ⟨hu', hdu, hdu'⟩ := contDiffOn_Icc_two_bridge hab hu
  exact abs_forwardDiff_sub_deriv_le hab hu.continuousOn hu' hdu hdu' hM

/-- `ContDiffOn ℝ 2` version of `abs_backwardDiff_sub_neg_deriv_le` using
`derivWithin u (Icc a b) b`. -/
theorem abs_backwardDiff_sub_neg_derivWithin_le_of_contDiffOn {u : ℝ → ℝ} {a b M : ℝ}
    (hab : a < b) (hu : ContDiffOn ℝ 2 u (Icc a b))
    (hM : ∀ t ∈ Ioo a b, |iteratedDeriv 2 u t| ≤ M) :
    |-((u b - u a) / (b - a)) - (-derivWithin u (Icc a b) b)| ≤ (M / 2) * (b - a) := by
  obtain ⟨hu', hdu, hdu'⟩ := contDiffOn_Icc_two_bridge hab hu
  exact abs_backwardDiff_sub_neg_deriv_le hab hu.continuousOn hu' hdu hdu' hM

/-- Shared irregular-interval $\mathcal{O}(h)$ consistency core for `iimForwardDiff` and
`iimBackwardDiff` on `a ≤ α ≤ b` (`a < b`) once endpoint values `u a = uL a`, `u b = uR b` hold. -/
private lemma abs_iimForwardDiff_and_backwardDiff_le_core
    {u uL uL' uL'' uR uR' uR'' : ℝ → ℝ} {a α b M : ℝ}
    (hab : a < b) (haα : a ≤ α) (hαb : α ≤ b)
    (hua : u a = uL a) (hub : u b = uR b)
    (huL : ContinuousOn uL (Icc a α)) (huL' : ContinuousOn uL' (Icc a α))
    (hduL : ∀ t ∈ Ioo a α, HasDerivAt uL (uL' t) t)
    (hduL' : ∀ t ∈ Ioo a α, HasDerivAt uL' (uL'' t) t)
    (hML : ∀ t ∈ Ioo a α, |uL'' t| ≤ M)
    (huR : ContinuousOn uR (Icc α b)) (huR' : ContinuousOn uR' (Icc α b))
    (hduR : ∀ t ∈ Ioo α b, HasDerivAt uR (uR' t) t)
    (hduR' : ∀ t ∈ Ioo α b, HasDerivAt uR' (uR'' t) t)
    (hMR : ∀ t ∈ Ioo α b, |uR'' t| ≤ M) :
    |iimForwardDiff u α (uR α - uL α) (uR' α - uL' α) a b - uL' α| ≤ (M / 2) * (b - a) ∧
      |iimBackwardDiff u α (uL α - uR α) (uL' α - uR' α) a b - (-uR' α)| ≤
        (M / 2) * (b - a) := by
  have hM0 : 0 ≤ M := by
    rcases eq_or_lt_of_le haα with rfl | haα'
    · exact nonneg_of_abs_le_on_Ioo hab hMR
    · exact nonneg_of_abs_le_on_Ioo haα' hML
  have hRL : |uL a - uL α - uL' α * (a - α)| ≤ (M / 2) * (α - a) ^ 2 :=
    PaperLib.NumericalAnalysis.abs_sub_taylor1_left_le haα huL huL' hduL hduL' hML
  have hRR : |uR b - uR α - uR' α * (b - α)| ≤ (M / 2) * (b - α) ^ 2 :=
    PaperLib.NumericalAnalysis.abs_sub_taylor1_right_le hαb huR huR' hduR hduR' hMR
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  have hba_ne : b - a ≠ 0 := hba_pos.ne'
  set RR : ℝ := uR b - uR α - uR' α * (b - α)
  set RL : ℝ := uL a - uL α - uL' α * (a - α)
  have hsq : (b - α) ^ 2 + (α - a) ^ 2 ≤ (b - a) ^ 2 := by
    have h1 : 0 ≤ 2 * (b - α) * (α - a) := by nlinarith [sub_nonneg.mpr haα, sub_nonneg.mpr hαb]
    linarith [show (b - α) ^ 2 + (α - a) ^ 2 + 2 * (b - α) * (α - a) = (b - a) ^ 2 by ring]
  have hbound : |RR - RL| / (b - a) ≤ (M / 2) * (b - a) := by
    rw [div_le_iff₀ hba_pos]
    calc |RR - RL| ≤ |RR| + |RL| := abs_sub RR RL
      _ ≤ (M / 2) * (b - α) ^ 2 + (M / 2) * (α - a) ^ 2 := add_le_add hRR hRL
      _ = (M / 2) * ((b - α) ^ 2 + (α - a) ^ 2) := by ring
      _ ≤ (M / 2) * (b - a) ^ 2 := mul_le_mul_of_nonneg_left hsq (div_nonneg hM0 zero_le_two)
      _ = (M / 2) * (b - a) * (b - a) := by ring
  have hfwd_id : iimForwardDiff u α (uR α - uL α) (uR' α - uL' α) a b - uL' α =
      (RR - RL) / (b - a) := by
    rw [iimForwardDiff_def, iimForwardCorrection_def, hua, hub]
    dsimp only [RR, RL]; field_simp; ring
  have hbwd_id : iimBackwardDiff u α (uL α - uR α) (uL' α - uR' α) a b - (-uR' α) =
      -((RR - RL) / (b - a)) := by
    rw [iimBackwardDiff_def, iimBackwardCorrection_def, hua, hub]
    dsimp only [RR, RL]; field_simp; ring
  refine ⟨?_, ?_⟩
  · rw [hfwd_id, abs_div, abs_of_pos hba_pos]; exact hbound
  · rw [hbwd_id, abs_neg, abs_div, abs_of_pos hba_pos]; exact hbound

/-- **Irregular-interval $\mathcal{O}(h)$ consistency for `iimForwardDiff` across `a < α < b`**:
when `u` agrees with $C^1$ extensions `uL` on `[a, α)` and `uR` on `(α, b]` (`|uL''|, |uR''| ≤ M`),
`iimForwardDiff` with `q = uR α - uL α`, `r = uR' α - uL' α` approximates `uL' α` within
`(M / 2) * (b - a)`. -/
theorem abs_iimForwardDiff_sub_derivLeft_le
    {u uL uL' uL'' uR uR' uR'' : ℝ → ℝ} {a α b M : ℝ} (haα : a < α) (hαb : α < b)
    (huL_eq : EqOn u uL (Ico a α)) (huR_eq : EqOn u uR (Ioc α b))
    (huL : ContinuousOn uL (Icc a α)) (huL' : ContinuousOn uL' (Icc a α))
    (hduL : ∀ t ∈ Ioo a α, HasDerivAt uL (uL' t) t)
    (hduL' : ∀ t ∈ Ioo a α, HasDerivAt uL' (uL'' t) t) (hML : ∀ t ∈ Ioo a α, |uL'' t| ≤ M)
    (huR : ContinuousOn uR (Icc α b)) (huR' : ContinuousOn uR' (Icc α b))
    (hduR : ∀ t ∈ Ioo α b, HasDerivAt uR (uR' t) t)
    (hduR' : ∀ t ∈ Ioo α b, HasDerivAt uR' (uR'' t) t) (hMR : ∀ t ∈ Ioo α b, |uR'' t| ≤ M) :
    |iimForwardDiff u α (uR α - uL α) (uR' α - uL' α) a b - uL' α| ≤ (M / 2) * (b - a) :=
  (abs_iimForwardDiff_and_backwardDiff_le_core (haα.trans hαb) haα.le hαb.le
    (huL_eq (left_mem_Ico.mpr haα)) (huR_eq (right_mem_Ioc.mpr hαb))
    huL huL' hduL hduL' hML huR huR' hduR hduR' hMR).1

/-- **Irregular-interval $\mathcal{O}(h)$ consistency for `iimBackwardDiff` across `a < α < b`**:
under the hypotheses of `abs_iimForwardDiff_sub_derivLeft_le`, `iimBackwardDiff` with
`qBack = uL α - uR α` and `rBack = uL' α - uR' α` approximates `-uR' α` within
`(M / 2) * (b - a)`. -/
theorem abs_iimBackwardDiff_sub_neg_derivRight_le
    {u uL uL' uL'' uR uR' uR'' : ℝ → ℝ} {a α b M : ℝ} (haα : a < α) (hαb : α < b)
    (huL_eq : EqOn u uL (Ico a α)) (huR_eq : EqOn u uR (Ioc α b))
    (huL : ContinuousOn uL (Icc a α)) (huL' : ContinuousOn uL' (Icc a α))
    (hduL : ∀ t ∈ Ioo a α, HasDerivAt uL (uL' t) t)
    (hduL' : ∀ t ∈ Ioo a α, HasDerivAt uL' (uL'' t) t) (hML : ∀ t ∈ Ioo a α, |uL'' t| ≤ M)
    (huR : ContinuousOn uR (Icc α b)) (huR' : ContinuousOn uR' (Icc α b))
    (hduR : ∀ t ∈ Ioo α b, HasDerivAt uR (uR' t) t)
    (hduR' : ∀ t ∈ Ioo α b, HasDerivAt uR' (uR'' t) t) (hMR : ∀ t ∈ Ioo α b, |uR'' t| ≤ M) :
    |iimBackwardDiff u α (uL α - uR α) (uL' α - uR' α) a b - (-uR' α)| ≤
      (M / 2) * (b - a) :=
  (abs_iimForwardDiff_and_backwardDiff_le_core (haα.trans hαb) haα.le hαb.le
    (huL_eq (left_mem_Ico.mpr haα)) (huR_eq (right_mem_Ioc.mpr hαb))
    huL huL' hduL hduL' hML huR huR' hduR hduR' hMR).2

/-- Intrinsic jump-operator version of `abs_iimForwardDiff_sub_derivLeft_le`. -/
theorem abs_iimForwardDiff_jumpAt_sub_derivLeft_le
    {u uL uL' uL'' uR uR' uR'' : ℝ → ℝ} {a α b M : ℝ} (haα : a < α) (hαb : α < b)
    (huL_eq : EqOn u uL (Ico a α)) (huR_eq : EqOn u uR (Ioc α b))
    (huL : ContinuousOn uL (Icc a α)) (huL' : ContinuousOn uL' (Icc a α))
    (hduL : ∀ t ∈ Ioo a α, HasDerivAt uL (uL' t) t)
    (hduL' : ∀ t ∈ Ioo a α, HasDerivAt uL' (uL'' t) t) (hML : ∀ t ∈ Ioo a α, |uL'' t| ≤ M)
    (huR : ContinuousOn uR (Icc α b)) (huR' : ContinuousOn uR' (Icc α b))
    (hduR : ∀ t ∈ Ioo α b, HasDerivAt uR (uR' t) t)
    (hduR' : ∀ t ∈ Ioo α b, HasDerivAt uR' (uR'' t) t) (hMR : ∀ t ∈ Ioo α b, |uR'' t| ≤ M) :
    |iimForwardDiff u α (jumpAt u α) (derivJumpAt u α) a b - uL' α| ≤ (M / 2) * (b - a) := by
  rw [jumpAt_eq_of_eqOn haα hαb huL_eq huR_eq huL huR,
    derivJumpAt_eq_of_eqOn haα hαb huL_eq huR_eq huL' hduL huR' hduR]
  exact abs_iimForwardDiff_sub_derivLeft_le haα hαb huL_eq huR_eq
    huL huL' hduL hduL' hML huR huR' hduR hduR' hMR

/-- Intrinsic backward jump-operator version of `abs_iimBackwardDiff_sub_neg_derivRight_le`. -/
theorem abs_iimBackwardDiff_backwardJumpAt_sub_neg_derivRight_le
    {u uL uL' uL'' uR uR' uR'' : ℝ → ℝ} {a α b M : ℝ} (haα : a < α) (hαb : α < b)
    (huL_eq : EqOn u uL (Ico a α)) (huR_eq : EqOn u uR (Ioc α b))
    (huL : ContinuousOn uL (Icc a α)) (huL' : ContinuousOn uL' (Icc a α))
    (hduL : ∀ t ∈ Ioo a α, HasDerivAt uL (uL' t) t)
    (hduL' : ∀ t ∈ Ioo a α, HasDerivAt uL' (uL'' t) t) (hML : ∀ t ∈ Ioo a α, |uL'' t| ≤ M)
    (huR : ContinuousOn uR (Icc α b)) (huR' : ContinuousOn uR' (Icc α b))
    (hduR : ∀ t ∈ Ioo α b, HasDerivAt uR (uR' t) t)
    (hduR' : ∀ t ∈ Ioo α b, HasDerivAt uR' (uR'' t) t) (hMR : ∀ t ∈ Ioo α b, |uR'' t| ≤ M) :
    |iimBackwardDiff u α (backwardJumpAt u α) (backwardDerivJumpAt u α) a b - (-uR' α)| ≤
      (M / 2) * (b - a) := by
  rw [backwardJumpAt_eq_neg_jumpAt, backwardDerivJumpAt_eq_neg_derivJumpAt,
    jumpAt_eq_of_eqOn haα hαb huL_eq huR_eq huL huR,
    derivJumpAt_eq_of_eqOn haα hαb huL_eq huR_eq huL' hduL huR' hduR, neg_sub, neg_sub]
  exact abs_iimBackwardDiff_sub_neg_derivRight_le haα hαb huL_eq huR_eq
    huL huL' hduL hduL' hML huR huR' hduR hduR' hMR

/-- **Irregular-interval $\mathcal{O}(h)$ consistency for `iimForwardDiff` on `a ≤ α ≤ b`
(`a < b`) when `u` is continuous across `α`**: `u` agrees with `uL` on `[a, α]` and `uR` on
`[α, b]` (`q = 0`), yielding error `≤ (M / 2) * (b - a)` relative to `uL' α`. -/
theorem abs_iimForwardDiff_sub_derivLeft_le_of_continuous
    {u uL uL' uL'' uR uR' uR'' : ℝ → ℝ} {a α b M : ℝ}
    (hab : a < b) (haα : a ≤ α) (hαb : α ≤ b)
    (huL_eq : EqOn u uL (Icc a α)) (huR_eq : EqOn u uR (Icc α b))
    (huL : ContinuousOn uL (Icc a α)) (huL' : ContinuousOn uL' (Icc a α))
    (hduL : ∀ t ∈ Ioo a α, HasDerivAt uL (uL' t) t)
    (hduL' : ∀ t ∈ Ioo a α, HasDerivAt uL' (uL'' t) t) (hML : ∀ t ∈ Ioo a α, |uL'' t| ≤ M)
    (huR : ContinuousOn uR (Icc α b)) (huR' : ContinuousOn uR' (Icc α b))
    (hduR : ∀ t ∈ Ioo α b, HasDerivAt uR (uR' t) t)
    (hduR' : ∀ t ∈ Ioo α b, HasDerivAt uR' (uR'' t) t) (hMR : ∀ t ∈ Ioo α b, |uR'' t| ≤ M) :
    |iimForwardDiff u α 0 (uR' α - uL' α) a b - uL' α| ≤ (M / 2) * (b - a) := by
  have hq : uR α - uL α = 0 := by
    rw [← huR_eq ⟨le_rfl, hαb⟩, ← huL_eq ⟨haα, le_rfl⟩, sub_self]
  simpa only [hq] using (abs_iimForwardDiff_and_backwardDiff_le_core hab haα hαb
    (huL_eq ⟨le_rfl, haα⟩) (huR_eq ⟨hαb, le_rfl⟩)
    huL huL' hduL hduL' hML huR huR' hduR hduR' hMR).1

/-- **Irregular-interval $\mathcal{O}(h)$ consistency for `iimBackwardDiff` on `a ≤ α ≤ b`
(`a < b`) when `u` is continuous across `α`**: `u` agrees with `uL` on `[a, α]` and `uR` on
`[α, b]` (`qBack = 0`), yielding error `≤ (M / 2) * (b - a)` relative to `-uR' α`. -/
theorem abs_iimBackwardDiff_sub_neg_derivRight_le_of_continuous
    {u uL uL' uL'' uR uR' uR'' : ℝ → ℝ} {a α b M : ℝ}
    (hab : a < b) (haα : a ≤ α) (hαb : α ≤ b)
    (huL_eq : EqOn u uL (Icc a α)) (huR_eq : EqOn u uR (Icc α b))
    (huL : ContinuousOn uL (Icc a α)) (huL' : ContinuousOn uL' (Icc a α))
    (hduL : ∀ t ∈ Ioo a α, HasDerivAt uL (uL' t) t)
    (hduL' : ∀ t ∈ Ioo a α, HasDerivAt uL' (uL'' t) t) (hML : ∀ t ∈ Ioo a α, |uL'' t| ≤ M)
    (huR : ContinuousOn uR (Icc α b)) (huR' : ContinuousOn uR' (Icc α b))
    (hduR : ∀ t ∈ Ioo α b, HasDerivAt uR (uR' t) t)
    (hduR' : ∀ t ∈ Ioo α b, HasDerivAt uR' (uR'' t) t) (hMR : ∀ t ∈ Ioo α b, |uR'' t| ≤ M) :
    |iimBackwardDiff u α 0 (uL' α - uR' α) a b - (-uR' α)| ≤ (M / 2) * (b - a) := by
  have hq : uL α - uR α = 0 := by
    rw [← huL_eq ⟨haα, le_rfl⟩, ← huR_eq ⟨le_rfl, hαb⟩, sub_self]
  simpa only [hq] using (abs_iimForwardDiff_and_backwardDiff_le_core hab haα hαb
    (huL_eq ⟨le_rfl, haα⟩) (huR_eq ⟨hαb, le_rfl⟩)
    huL huL' hduL hduL' hML huR huR' hduR hduR' hMR).2

end CorrectionsAndConsistency

/-! ### 4. Sharpness and Failure Witnesses -/

section SharpnessWitnesses

/-- The piecewise-linear kink `t ↦ max 0 (t - 1 / 2)` has solution jump `0` at `1 / 2`. -/
theorem jumpAt_max_zero_sub_half : jumpAt (fun t : ℝ ↦ max 0 (t - 1 / 2)) (1 / 2) = 0 :=
  jumpAt_eq_zero_of_continuousAt (continuousAt_const.max (continuousAt_id.sub continuousAt_const))

/-- The piecewise-linear kink `t ↦ max 0 (t - 1 / 2)` has derivative jump `1` at `1 / 2`. -/
theorem derivJumpAt_max_zero_sub_half :
    derivJumpAt (fun t : ℝ ↦ max 0 (t - 1 / 2)) (1 / 2) = 1 := by
  have h := derivJumpAt_eq_of_eqOn (a := 0) (α := 1 / 2) (b := 1)
    (u := fun t : ℝ ↦ max 0 (t - 1 / 2)) (uL := fun _ ↦ 0) (uL' := fun _ ↦ 0)
    (uR := fun t ↦ t - 1 / 2) (uR' := fun _ ↦ 1) (by norm_num) (by norm_num)
    (fun t ht ↦ max_eq_left (by linarith [ht.2])) (fun t ht ↦ max_eq_right (by linarith [ht.1]))
    continuousOn_const (fun t _ ↦ hasDerivAt_const t 0)
    continuousOn_const (fun t _ ↦ by simpa using (hasDerivAt_id t).sub_const (1 / 2 : ℝ))
  simpa using h

private lemma max_zero_sub_half_endpoints {h : ℝ} (hh : 0 < h) :
    max 0 ((1 / 2 - h / 2) - 1 / 2) = 0 ∧ max 0 ((1 / 2 + h / 2) - 1 / 2) = h / 2 :=
  ⟨max_eq_left (by linarith),
    by rw [show (1 / 2 + h / 2) - 1 / 2 = h / 2 by ring, max_eq_right (by linarith)]⟩

private lemma not_tendsto_nhdsGT_zero_of_eq_const {f : ℝ → ℝ} (c : ℝ) (hc : c ≠ 0)
    (hf : ∀ {h : ℝ}, 0 < h → f h = c) : ¬ Tendsto f (𝓝[>] 0) (𝓝 0) := by
  intro ht
  have ht' : Tendsto (fun _ : ℝ ↦ c) (𝓝[>] 0) (𝓝 0) :=
    ht.congr' (by filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h); exact hf hh)
  exact hc (tendsto_nhds_unique tendsto_const_nhds ht')

/-- **Exact consistency witness for forward IIM**: `iimForwardDiff` on `max 0 (t - 1 / 2)`
over `[1 / 2 - h / 2, 1 / 2 + h / 2]` (`0 < h`) with `q = 0, r = 1` equals `0`. -/
theorem iimForwardDiff_max_zero_sub_half_eq_zero {h : ℝ} (hh : 0 < h) :
    iimForwardDiff (fun t : ℝ ↦ max 0 (t - 1 / 2)) (1 / 2) 0 1
      (1 / 2 - h / 2) (1 / 2 + h / 2) = 0 := by
  obtain ⟨ha, hb⟩ := max_zero_sub_half_endpoints hh
  rw [iimForwardDiff_def, iimForwardCorrection_def, ha, hb]; field_simp [hh.ne']; ring

/-- **Failure witness for uncorrected forward difference**: `q = 0, r = 0` yields `1 / 2`. -/
theorem iimForwardDiff_max_zero_sub_half_uncorrected_eq {h : ℝ} (hh : 0 < h) :
    iimForwardDiff (fun t : ℝ ↦ max 0 (t - 1 / 2)) (1 / 2) 0 0
      (1 / 2 - h / 2) (1 / 2 + h / 2) = 1 / 2 := by
  obtain ⟨ha, hb⟩ := max_zero_sub_half_endpoints hh
  rw [iimForwardDiff_zero_jump, ha, hb]; field_simp [hh.ne']; ring

/-- Non-convergence of the uncorrected forward difference error as `h → 0⁺`. -/
theorem not_tendsto_iimForwardDiff_max_zero_sub_half_uncorrected :
    ¬ Tendsto (fun h : ℝ ↦ |iimForwardDiff (fun t : ℝ ↦ max 0 (t - 1 / 2)) (1 / 2) 0 0
        (1 / 2 - h / 2) (1 / 2 + h / 2) - 0|) (𝓝[>] 0) (𝓝 0) :=
  not_tendsto_nhdsGT_zero_of_eq_const (1 / 2) (by norm_num) fun hh ↦ by
    rw [iimForwardDiff_max_zero_sub_half_uncorrected_eq hh, sub_zero,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]

/-- **Failure witness for wrong-endpoint forward correction**: evaluating `iimForwardCorrection`
at `a = 1 / 2 - h / 2` instead of `b = 1 / 2 + h / 2` yields constant error `1`. -/
theorem iimForwardDiff_max_zero_sub_half_wrong_endpoint_eq {h : ℝ} (hh : 0 < h) :
    ((fun t : ℝ ↦ max 0 (t - 1 / 2)) (1 / 2 + h / 2) -
        (fun t : ℝ ↦ max 0 (t - 1 / 2)) (1 / 2 - h / 2)) /
        ((1 / 2 + h / 2) - (1 / 2 - h / 2)) -
      iimForwardCorrection (1 / 2) 0 1 (1 / 2 - h / 2) ((1 / 2 + h / 2) - (1 / 2 - h / 2)) =
      1 := by
  obtain ⟨ha, hb⟩ := max_zero_sub_half_endpoints hh
  dsimp only; rw [iimForwardCorrection_def, ha, hb]; field_simp [hh.ne']; ring

/-- Non-convergence of the wrong-endpoint forward correction error as `h → 0⁺`. -/
theorem not_tendsto_iimForwardDiff_max_zero_sub_half_wrong_endpoint :
    ¬ Tendsto (fun h : ℝ ↦
        |((fun t : ℝ ↦ max 0 (t - 1 / 2)) (1 / 2 + h / 2) -
            (fun t : ℝ ↦ max 0 (t - 1 / 2)) (1 / 2 - h / 2)) /
            ((1 / 2 + h / 2) - (1 / 2 - h / 2)) -
          iimForwardCorrection (1 / 2) 0 1 (1 / 2 - h / 2) ((1 / 2 + h / 2) - (1 / 2 - h / 2)) -
          0|) (𝓝[>] 0) (𝓝 0) :=
  not_tendsto_nhdsGT_zero_of_eq_const 1 one_ne_zero fun hh ↦ by
    rw [iimForwardDiff_max_zero_sub_half_wrong_endpoint_eq hh, sub_zero, abs_one]

/-- **Exact consistency witness for backward IIM**: `iimBackwardDiff` on `max 0 (t - 1 / 2)`
over `[1 / 2 - h / 2, 1 / 2 + h / 2]` (`0 < h`) with `qBack = 0, rBack = -1` equals `-1`. -/
theorem iimBackwardDiff_max_zero_sub_half_eq_neg_one {h : ℝ} (hh : 0 < h) :
    iimBackwardDiff (fun t : ℝ ↦ max 0 (t - 1 / 2)) (1 / 2) 0 (-1)
      (1 / 2 - h / 2) (1 / 2 + h / 2) = -1 := by
  obtain ⟨ha, hb⟩ := max_zero_sub_half_endpoints hh
  rw [iimBackwardDiff_def, iimBackwardCorrection_def, ha, hb]; field_simp [hh.ne']; ring

/-- **Failure witness for uncorrected backward difference**: `qBack = 0, rBack = 0` yields
`-(1 / 2)`, giving error `1 / 2` relative to `-1`. -/
theorem iimBackwardDiff_max_zero_sub_half_uncorrected_eq {h : ℝ} (hh : 0 < h) :
    iimBackwardDiff (fun t : ℝ ↦ max 0 (t - 1 / 2)) (1 / 2) 0 0
      (1 / 2 - h / 2) (1 / 2 + h / 2) = -(1 / 2) := by
  obtain ⟨ha, hb⟩ := max_zero_sub_half_endpoints hh
  rw [iimBackwardDiff_zero_jump, ha, hb]; field_simp [hh.ne']; ring

/-- Non-convergence of the uncorrected backward difference error relative to `-1` as `h → 0⁺`. -/
theorem not_tendsto_iimBackwardDiff_max_zero_sub_half_uncorrected :
    ¬ Tendsto (fun h : ℝ ↦ |iimBackwardDiff (fun t : ℝ ↦ max 0 (t - 1 / 2)) (1 / 2) 0 0
        (1 / 2 - h / 2) (1 / 2 + h / 2) - (-1)|) (𝓝[>] 0) (𝓝 0) :=
  not_tendsto_nhdsGT_zero_of_eq_const (1 / 2) (by norm_num) fun hh ↦ by
    rw [iimBackwardDiff_max_zero_sub_half_uncorrected_eq hh]; norm_num

/-- **Failure witness for wrong-endpoint backward correction**: evaluating `iimBackwardCorrection`
at `b = 1 / 2 + h / 2` instead of `a = 1 / 2 - h / 2` yields `0` (error `1` relative to `-1`). -/
theorem iimBackwardDiff_max_zero_sub_half_wrong_endpoint_eq {h : ℝ} (hh : 0 < h) :
    -(((fun t : ℝ ↦ max 0 (t - 1 / 2)) (1 / 2 + h / 2) -
        (fun t : ℝ ↦ max 0 (t - 1 / 2)) (1 / 2 - h / 2)) /
        ((1 / 2 + h / 2) - (1 / 2 - h / 2))) -
      iimBackwardCorrection (1 / 2) 0 (-1) (1 / 2 + h / 2) ((1 / 2 + h / 2) - (1 / 2 - h / 2)) =
      0 := by
  obtain ⟨ha, hb⟩ := max_zero_sub_half_endpoints hh
  dsimp only; rw [iimBackwardCorrection_def, ha, hb]; field_simp [hh.ne']; ring

/-- Non-convergence of the wrong-endpoint backward correction error relative to `-1` as `h → 0⁺`.
-/
theorem not_tendsto_iimBackwardDiff_max_zero_sub_half_wrong_endpoint :
    ¬ Tendsto (fun h : ℝ ↦
        |-(((fun t : ℝ ↦ max 0 (t - 1 / 2)) (1 / 2 + h / 2) -
            (fun t : ℝ ↦ max 0 (t - 1 / 2)) (1 / 2 - h / 2)) /
            ((1 / 2 + h / 2) - (1 / 2 - h / 2))) -
          iimBackwardCorrection (1 / 2) 0 (-1) (1 / 2 + h / 2)
            ((1 / 2 + h / 2) - (1 / 2 - h / 2)) - (-1)|) (𝓝[>] 0) (𝓝 0) :=
  not_tendsto_nhdsGT_zero_of_eq_const 1 one_ne_zero fun hh ↦ by
    rw [iimBackwardDiff_max_zero_sub_half_wrong_endpoint_eq hh]; norm_num

/-- Exactness of `iimForwardDiff` on a discontinuous piecewise-affine profile with `[u] = 1`
and `[u'] = 1` at `α = 1 / 2` over `[1 / 2 - h / 2, 1 / 2 + h / 2]` (`0 < h`). -/
theorem iimForwardDiff_discontinuous_eq_zero {h : ℝ} (hh : 0 < h) :
    iimForwardDiff (fun t : ℝ ↦ if t < 1 / 2 then 0 else 1 + (t - 1 / 2)) (1 / 2) 1 1
      (1 / 2 - h / 2) (1 / 2 + h / 2) = 0 := by
  simpa using iimForwardDiff_piecewiseAffine 0 0 1 1
    (a := 1 / 2 - h / 2) (α := 1 / 2) (b := 1 / 2 + h / 2) (by linarith) (by linarith)

/-- Exactness of `iimBackwardDiff` on a discontinuous piecewise-affine profile with `[u]^← = -1`
and `[u']^← = -1` at `α = 1 / 2` over `[1 / 2 - h / 2, 1 / 2 + h / 2]` (`0 < h`). -/
theorem iimBackwardDiff_discontinuous_eq_neg_one {h : ℝ} (hh : 0 < h) :
    iimBackwardDiff (fun t : ℝ ↦ if t < 1 / 2 then 0 else 1 + (t - 1 / 2)) (1 / 2) (-1) (-1)
      (1 / 2 - h / 2) (1 / 2 + h / 2) = -1 := by
  simpa using iimBackwardDiff_piecewiseAffine 0 0 1 1
    (a := 1 / 2 - h / 2) (α := 1 / 2) (b := 1 / 2 + h / 2) (by linarith) (by linarith)

end SharpnessWitnesses

end NumericalAnalysis
