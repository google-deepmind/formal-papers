/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
public import Mathlib.Analysis.SpecialFunctions.Exp

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Analysis.Matrix.QuadraticBounds
import TauCeti.LinearAlgebra.Matrix.ToQuadraticForm

/-!
# Discrete-Time Two-Timescale Coupled Dynamics and Composite Lyapunov Stability

Discrete-time singularly perturbed (two-timescale) coupled iterations on `E₁ × E₂`,
where `E₁` is a real inner product space and `E₂` is a normed additive commutative group:
$$\chi_{t+1} = \chi_t + \gamma \tilde{g}(\chi_t, z_t), \qquad z_{t+1} = h(\chi_t, z_t),$$
with slow-subsystem Lyapunov certificate `W : E₁ → ℝ` around `χStar : E₁` and fast boundary-layer
Lyapunov certificate `U : E₂ → ℝ` around the quasi-steady-state manifold `zEq : E₁ → E₂`.

## Main declarations

- **Coupled dynamics**: `PaperLib.Optimization.twoTimeScaleStep` (`_def`, `_fst`, `_snd`, `_fixed`),
  `PaperLib.Optimization.twoTimeScaleTraj` (`_def`, `_zero`, `_succ`, `_succ_fst`, `_succ_snd`,
  `_eq_iterate`).
- **Subsystem Lyapunov predicates**: `PaperLib.Optimization.IsSlowLyapunov` (`_def`, `_iff` and
  accessors), `PaperLib.Optimization.IsFastLyapunov` (`_def`, `_iff` and accessors).
- **Composite Lyapunov exponential decay**:
  `PaperLib.Optimization.exists_stepsize_twoTimeScale_sq_decay`,
  `PaperLib.Optimization.exists_stepsize_twoTimeScale_exp_decay`.
- **Schur-stable Stein Lyapunov construction**:
  `PaperLib.Optimization.exists_isFastLyapunov_of_isSchurStable`.
- **Non-vacuity and sharpness witnesses**: `PaperLib.Optimization.coupledLinearSlowLyapunov`,
  `PaperLib.Optimization.coupledLinearFastLyapunov`,
  `PaperLib.Optimization.exists_stepsize_coupledLinear_twoTimeScale_exp_decay`,
  `PaperLib.Optimization.exists_coupledSchur_twoTimeScale_exp_decay`,
  `PaperLib.Optimization.twoTimeScaleTraj_scalar_fst`,
  `PaperLib.Optimization.twoTimeScaleTraj_stepsize_sharpness`.

## References

* Mohamed Abdelmouamin Messilem, Guido Carnevale, Ruggero Carli, *Distributed Constraint-Coupled
  Optimization: Harnessing ADMM-consensus for robustness*, arXiv:2502.06763 (2025) (source
  licensed under CC BY 4.0).
-/

public section

open Filter Set Topology
open scoped Matrix InnerProductSpace

namespace PaperLib.Optimization

/-! ### 1. Coupled Two-Timescale Dynamics and Trajectory Rollout -/

section Trajectory

variable {E₁ E₂ : Type*} [AddCommGroup E₁] [Module ℝ E₁]

/-- One step of the discrete-time two-timescale coupled iteration
`(χ, z) ↦ (χ + γ • gTilde χ z, h χ z)` with slow stepsize `γ : ℝ`. -/
@[expose]
def twoTimeScaleStep (gTilde : E₁ → E₂ → E₁) (h : E₁ → E₂ → E₂) (γ : ℝ)
    (p : E₁ × E₂) : E₁ × E₂ :=
  (p.1 + γ • gTilde p.1 p.2, h p.1 p.2)

/-- Definitional unfolding of `PaperLib.Optimization.twoTimeScaleStep`. -/
theorem twoTimeScaleStep_def (gTilde : E₁ → E₂ → E₁) (h : E₁ → E₂ → E₂) (γ : ℝ)
    (p : E₁ × E₂) :
    twoTimeScaleStep gTilde h γ p = (p.1 + γ • gTilde p.1 p.2, h p.1 p.2) := rfl

/-- First coordinate of `PaperLib.Optimization.twoTimeScaleStep`. -/
@[simp, grind =]
theorem twoTimeScaleStep_fst (gTilde : E₁ → E₂ → E₁) (h : E₁ → E₂ → E₂) (γ : ℝ)
    (p : E₁ × E₂) :
    (twoTimeScaleStep gTilde h γ p).1 = p.1 + γ • gTilde p.1 p.2 := rfl

/-- Second coordinate of `PaperLib.Optimization.twoTimeScaleStep`. -/
@[simp, grind =]
theorem twoTimeScaleStep_snd (gTilde : E₁ → E₂ → E₁) (h : E₁ → E₂ → E₂) (γ : ℝ)
    (p : E₁ × E₂) :
    (twoTimeScaleStep gTilde h γ p).2 = h p.1 p.2 := rfl

/-- Discrete-time two-timescale coupled trajectory `t ↦ (χ_t, z_t)` starting at `p₀ : E₁ × E₂`
under slow update `χ_{t+1} = χ_t + γ • gTilde χ_t z_t` and fast update `z_{t+1} = h χ_t z_t`. -/
@[expose]
def twoTimeScaleTraj (gTilde : E₁ → E₂ → E₁) (h : E₁ → E₂ → E₂) (γ : ℝ)
    (p₀ : E₁ × E₂) : ℕ → E₁ × E₂
  | 0 => p₀
  | t + 1 => twoTimeScaleStep gTilde h γ (twoTimeScaleTraj gTilde h γ p₀ t)

/-- Definitional unfolding of `PaperLib.Optimization.twoTimeScaleTraj`. -/
theorem twoTimeScaleTraj_def (gTilde : E₁ → E₂ → E₁) (h : E₁ → E₂ → E₂) (γ : ℝ)
    (p₀ : E₁ × E₂) (t : ℕ) :
    twoTimeScaleTraj gTilde h γ p₀ t = match t with
      | 0 => p₀
      | k + 1 => twoTimeScaleStep gTilde h γ (twoTimeScaleTraj gTilde h γ p₀ k) := by
  cases t <;> rfl

/-- Initial state `t = 0` of `PaperLib.Optimization.twoTimeScaleTraj`. -/
@[simp, grind =]
theorem twoTimeScaleTraj_zero (gTilde : E₁ → E₂ → E₁) (h : E₁ → E₂ → E₂) (γ : ℝ)
    (p₀ : E₁ × E₂) :
    twoTimeScaleTraj gTilde h γ p₀ 0 = p₀ := rfl

/-- One-step recurrence `t + 1` of `PaperLib.Optimization.twoTimeScaleTraj`. -/
@[simp, grind =]
theorem twoTimeScaleTraj_succ (gTilde : E₁ → E₂ → E₁) (h : E₁ → E₂ → E₂) (γ : ℝ)
    (p₀ : E₁ × E₂) (t : ℕ) :
    twoTimeScaleTraj gTilde h γ p₀ (t + 1) =
      twoTimeScaleStep gTilde h γ (twoTimeScaleTraj gTilde h γ p₀ t) := rfl

/-- First coordinate of `PaperLib.Optimization.twoTimeScaleTraj` at step `t + 1`. -/
theorem twoTimeScaleTraj_succ_fst (gTilde : E₁ → E₂ → E₁) (h : E₁ → E₂ → E₂) (γ : ℝ)
    (p₀ : E₁ × E₂) (t : ℕ) :
    (twoTimeScaleTraj gTilde h γ p₀ (t + 1)).1 =
      (twoTimeScaleTraj gTilde h γ p₀ t).1 +
        γ • gTilde (twoTimeScaleTraj gTilde h γ p₀ t).1 (twoTimeScaleTraj gTilde h γ p₀ t).2 :=
  rfl

/-- Second coordinate of `PaperLib.Optimization.twoTimeScaleTraj` at step `t + 1`. -/
theorem twoTimeScaleTraj_succ_snd (gTilde : E₁ → E₂ → E₁) (h : E₁ → E₂ → E₂) (γ : ℝ)
    (p₀ : E₁ × E₂) (t : ℕ) :
    (twoTimeScaleTraj gTilde h γ p₀ (t + 1)).2 =
      h (twoTimeScaleTraj gTilde h γ p₀ t).1 (twoTimeScaleTraj gTilde h γ p₀ t).2 := rfl

/-- Iteration representation of `PaperLib.Optimization.twoTimeScaleTraj`. -/
theorem twoTimeScaleTraj_eq_iterate (gTilde : E₁ → E₂ → E₁) (h : E₁ → E₂ → E₂) (γ : ℝ)
    (p₀ : E₁ × E₂) (t : ℕ) :
    twoTimeScaleTraj gTilde h γ p₀ t = (twoTimeScaleStep gTilde h γ)^[t] p₀ := by
  induction t with
  | zero => rfl
  | succ t ih => rw [twoTimeScaleTraj_succ, ih, Function.iterate_succ_apply']

/-- Joint equilibrium invariance for `PaperLib.Optimization.twoTimeScaleStep`: if
`gTilde χStar zStar = 0` and `h χStar zStar = zStar`, then `(χStar, zStar)` is fixed for every
stepsize `γ`. -/
theorem twoTimeScaleStep_fixed {gTilde : E₁ → E₂ → E₁} {h : E₁ → E₂ → E₂}
    {χStar : E₁} {zStar : E₂} (hg : gTilde χStar zStar = 0) (hh : h χStar zStar = zStar)
    (γ : ℝ) :
    twoTimeScaleStep gTilde h γ (χStar, zStar) = (χStar, zStar) := by
  simp [twoTimeScaleStep_def, hg, hh]

end Trajectory

/-! ### 2. Slow and Fast Subsystem Lyapunov Predicates -/

section LyapunovPredicates

/-- Slow-subsystem Lyapunov certificate `PaperLib.Optimization.IsSlowLyapunov` for `W : E₁ → ℝ` with
gradient `gradW : E₁ → E₁` along the slow drift `g : E₁ → E₁` around equilibrium `χStar : E₁`:
quadratic sandwich `cLo * ‖χ - χStar‖^2 ≤ W χ ≤ cHi * ‖χ - χStar‖^2`, `c₂`-Lipschitz gradient
`TauCeti.HasLipschitzGrad c₂ W gradW`, negative-definite drift
`⟪gradW χ, g χ⟫_ℝ ≤ -c₁ * ‖χ - χStar‖^2`, and gradient-to-drift bound
`‖gradW χ‖ ≤ c₃ * ‖g χ‖`. -/
@[expose]
def IsSlowLyapunov {E₁ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    (W : E₁ → ℝ) (gradW g : E₁ → E₁) (χStar : E₁) (cLo cHi c₁ c₂ c₃ : ℝ) : Prop :=
  0 < cLo ∧ 0 < cHi ∧ 0 < c₁ ∧ 0 ≤ c₂ ∧ 0 ≤ c₃ ∧
    (∀ χ, cLo * ‖χ - χStar‖ ^ 2 ≤ W χ ∧ W χ ≤ cHi * ‖χ - χStar‖ ^ 2) ∧
    TauCeti.HasLipschitzGrad c₂ W gradW ∧
    (∀ χ, ⟪gradW χ, g χ⟫_ℝ ≤ -c₁ * ‖χ - χStar‖ ^ 2) ∧
    (∀ χ, ‖gradW χ‖ ≤ c₃ * ‖g χ‖)

/-- Definitional unfolding of `PaperLib.Optimization.IsSlowLyapunov`. -/
theorem isSlowLyapunov_def {E₁ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    (W : E₁ → ℝ) (gradW g : E₁ → E₁) (χStar : E₁) (cLo cHi c₁ c₂ c₃ : ℝ) :
    IsSlowLyapunov W gradW g χStar cLo cHi c₁ c₂ c₃ =
      (0 < cLo ∧ 0 < cHi ∧ 0 < c₁ ∧ 0 ≤ c₂ ∧ 0 ≤ c₃ ∧
        (∀ χ, cLo * ‖χ - χStar‖ ^ 2 ≤ W χ ∧ W χ ≤ cHi * ‖χ - χStar‖ ^ 2) ∧
        TauCeti.HasLipschitzGrad c₂ W gradW ∧
        (∀ χ, ⟪gradW χ, g χ⟫_ℝ ≤ -c₁ * ‖χ - χStar‖ ^ 2) ∧
        (∀ χ, ‖gradW χ‖ ≤ c₃ * ‖g χ‖)) := rfl

/-- Characterization of `PaperLib.Optimization.IsSlowLyapunov`. -/
theorem isSlowLyapunov_iff {E₁ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    {W : E₁ → ℝ} {gradW g : E₁ → E₁} {χStar : E₁} {cLo cHi c₁ c₂ c₃ : ℝ} :
    IsSlowLyapunov W gradW g χStar cLo cHi c₁ c₂ c₃ ↔
      0 < cLo ∧ 0 < cHi ∧ 0 < c₁ ∧ 0 ≤ c₂ ∧ 0 ≤ c₃ ∧
        (∀ χ, cLo * ‖χ - χStar‖ ^ 2 ≤ W χ ∧ W χ ≤ cHi * ‖χ - χStar‖ ^ 2) ∧
        TauCeti.HasLipschitzGrad c₂ W gradW ∧
        (∀ χ, ⟪gradW χ, g χ⟫_ℝ ≤ -c₁ * ‖χ - χStar‖ ^ 2) ∧
        (∀ χ, ‖gradW χ‖ ≤ c₃ * ‖g χ‖) := Iff.rfl

namespace IsSlowLyapunov

variable {E₁ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
  {W : E₁ → ℝ} {gradW g : E₁ → E₁} {χStar : E₁} {cLo cHi c₁ c₂ c₃ : ℝ}

/-- Lower quadratic coercivity constant `cLo` is strictly positive. -/
theorem cLo_pos (hW : IsSlowLyapunov W gradW g χStar cLo cHi c₁ c₂ c₃) : 0 < cLo := hW.1

/-- Upper quadratic coercivity constant `cHi` is strictly positive. -/
theorem cHi_pos (hW : IsSlowLyapunov W gradW g χStar cLo cHi c₁ c₂ c₃) : 0 < cHi := hW.2.1

/-- Slow Lyapunov decrease constant `c₁` is strictly positive. -/
theorem c₁_pos (hW : IsSlowLyapunov W gradW g χStar cLo cHi c₁ c₂ c₃) : 0 < c₁ := hW.2.2.1

/-- Smoothness constant `c₂` of `W` is nonnegative. -/
theorem c₂_nonneg (hW : IsSlowLyapunov W gradW g χStar cLo cHi c₁ c₂ c₃) : 0 ≤ c₂ := hW.2.2.2.1

/-- Gradient-to-drift ratio `c₃` is nonnegative. -/
theorem c₃_nonneg (hW : IsSlowLyapunov W gradW g χStar cLo cHi c₁ c₂ c₃) : 0 ≤ c₃ := hW.2.2.2.2.1

/-- Quadratic sandwich bounds on `W χ`. -/
theorem quad_bounds (hW : IsSlowLyapunov W gradW g χStar cLo cHi c₁ c₂ c₃) (χ : E₁) :
    cLo * ‖χ - χStar‖ ^ 2 ≤ W χ ∧ W χ ≤ cHi * ‖χ - χStar‖ ^ 2 :=
  hW.2.2.2.2.2.1 χ

/-- `c₂`-Lipschitz gradient property of `W`. -/
theorem hasLipschitzGrad (hW : IsSlowLyapunov W gradW g χStar cLo cHi c₁ c₂ c₃) :
    TauCeti.HasLipschitzGrad c₂ W gradW :=
  hW.2.2.2.2.2.2.1

/-- Slow Lyapunov drift negativity `⟪gradW χ, g χ⟫_ℝ ≤ -c₁ * ‖χ - χStar‖ ^ 2`. -/
theorem inner_grad_le (hW : IsSlowLyapunov W gradW g χStar cLo cHi c₁ c₂ c₃) (χ : E₁) :
    ⟪gradW χ, g χ⟫_ℝ ≤ -c₁ * ‖χ - χStar‖ ^ 2 :=
  hW.2.2.2.2.2.2.2.1 χ

/-- Gradient-to-drift norm bound `‖gradW χ‖ ≤ c₃ * ‖g χ‖`. -/
theorem norm_grad_le (hW : IsSlowLyapunov W gradW g χStar cLo cHi c₁ c₂ c₃) (χ : E₁) :
    ‖gradW χ‖ ≤ c₃ * ‖g χ‖ :=
  hW.2.2.2.2.2.2.2.2 χ

end IsSlowLyapunov

/-- Fast boundary-layer Lyapunov certificate `PaperLib.Optimization.IsFastLyapunov` for
`U : E₂ → ℝ` along the fast transition `h : E₁ → E₂ → E₂` with quasi-steady-state manifold
`zEq : E₁ → E₂`: quadratic sandwich `b₁ * ‖z‖^2 ≤ U z ≤ b₂ * ‖z‖^2`, frozen-`χ` boundary-layer
decrease `U (h χ z - zEq χ) - U (z - zEq χ) ≤ -b₃ * ‖z - zEq χ‖^2`, and quadratic-type Lipschitz
variation `|U z - U z'| ≤ b₄ * ‖z - z'‖ * (‖z‖ + ‖z'‖)`. -/
@[expose]
def IsFastLyapunov {E₁ E₂ : Type*} [NormedAddCommGroup E₂]
    (U : E₂ → ℝ) (h : E₁ → E₂ → E₂) (zEq : E₁ → E₂) (b₁ b₂ b₃ b₄ : ℝ) : Prop :=
  0 < b₁ ∧ 0 < b₂ ∧ 0 < b₃ ∧ 0 ≤ b₄ ∧
    (∀ z, b₁ * ‖z‖ ^ 2 ≤ U z ∧ U z ≤ b₂ * ‖z‖ ^ 2) ∧
    (∀ χ z, U (h χ z - zEq χ) - U (z - zEq χ) ≤ -b₃ * ‖z - zEq χ‖ ^ 2) ∧
    (∀ z z', |U z - U z'| ≤ b₄ * ‖z - z'‖ * (‖z‖ + ‖z'‖))

/-- Definitional unfolding of `PaperLib.Optimization.IsFastLyapunov`. -/
theorem isFastLyapunov_def {E₁ E₂ : Type*} [NormedAddCommGroup E₂]
    (U : E₂ → ℝ) (h : E₁ → E₂ → E₂) (zEq : E₁ → E₂) (b₁ b₂ b₃ b₄ : ℝ) :
    IsFastLyapunov U h zEq b₁ b₂ b₃ b₄ =
      (0 < b₁ ∧ 0 < b₂ ∧ 0 < b₃ ∧ 0 ≤ b₄ ∧
        (∀ z, b₁ * ‖z‖ ^ 2 ≤ U z ∧ U z ≤ b₂ * ‖z‖ ^ 2) ∧
        (∀ χ z, U (h χ z - zEq χ) - U (z - zEq χ) ≤ -b₃ * ‖z - zEq χ‖ ^ 2) ∧
        (∀ z z', |U z - U z'| ≤ b₄ * ‖z - z'‖ * (‖z‖ + ‖z'‖))) := rfl

/-- Characterization of `PaperLib.Optimization.IsFastLyapunov`. -/
theorem isFastLyapunov_iff {E₁ E₂ : Type*} [NormedAddCommGroup E₂]
    {U : E₂ → ℝ} {h : E₁ → E₂ → E₂} {zEq : E₁ → E₂} {b₁ b₂ b₃ b₄ : ℝ} :
    IsFastLyapunov U h zEq b₁ b₂ b₃ b₄ ↔
      0 < b₁ ∧ 0 < b₂ ∧ 0 < b₃ ∧ 0 ≤ b₄ ∧
        (∀ z, b₁ * ‖z‖ ^ 2 ≤ U z ∧ U z ≤ b₂ * ‖z‖ ^ 2) ∧
        (∀ χ z, U (h χ z - zEq χ) - U (z - zEq χ) ≤ -b₃ * ‖z - zEq χ‖ ^ 2) ∧
        (∀ z z', |U z - U z'| ≤ b₄ * ‖z - z'‖ * (‖z‖ + ‖z'‖)) := Iff.rfl

namespace IsFastLyapunov

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₂]
  {U : E₂ → ℝ} {h : E₁ → E₂ → E₂} {zEq : E₁ → E₂} {b₁ b₂ b₃ b₄ : ℝ}

/-- Lower quadratic coercivity constant `b₁` is strictly positive. -/
theorem b₁_pos (hU : IsFastLyapunov U h zEq b₁ b₂ b₃ b₄) : 0 < b₁ := hU.1

/-- Upper quadratic coercivity constant `b₂` is strictly positive. -/
theorem b₂_pos (hU : IsFastLyapunov U h zEq b₁ b₂ b₃ b₄) : 0 < b₂ := hU.2.1

/-- Fast boundary-layer decrease constant `b₃` is strictly positive. -/
theorem b₃_pos (hU : IsFastLyapunov U h zEq b₁ b₂ b₃ b₄) : 0 < b₃ := hU.2.2.1

/-- Quadratic-variation Lipschitz constant `b₄` is nonnegative. -/
theorem b₄_nonneg (hU : IsFastLyapunov U h zEq b₁ b₂ b₃ b₄) : 0 ≤ b₄ := hU.2.2.2.1

/-- Quadratic sandwich bounds on `U z`. -/
theorem quad_bounds (hU : IsFastLyapunov U h zEq b₁ b₂ b₃ b₄) (z : E₂) :
    b₁ * ‖z‖ ^ 2 ≤ U z ∧ U z ≤ b₂ * ‖z‖ ^ 2 :=
  hU.2.2.2.2.1 z

/-- Frozen-`χ` one-step boundary-layer decrease inequality. -/
theorem step_sub_le (hU : IsFastLyapunov U h zEq b₁ b₂ b₃ b₄) (χ : E₁) (z : E₂) :
    U (h χ z - zEq χ) - U (z - zEq χ) ≤ -b₃ * ‖z - zEq χ‖ ^ 2 :=
  hU.2.2.2.2.2.1 χ z

/-- Quadratic-type Lipschitz variation bound for `U`. -/
theorem abs_sub_le (hU : IsFastLyapunov U h zEq b₁ b₂ b₃ b₄) (z z' : E₂) :
    |U z - U z'| ≤ b₄ * ‖z - z'‖ * (‖z‖ + ‖z'‖) :=
  hU.2.2.2.2.2.2 z z'

end IsFastLyapunov

end LyapunovPredicates

/-! ### 3. Composite Lyapunov Stability and Exponential Trajectory Decay -/

section CompositeDecay

private lemma fast_layer_norm_le {E₁ E₂ : Type*} [NormedAddCommGroup E₂]
    {U : E₂ → ℝ} {h : E₁ → E₂ → E₂} {zEq : E₁ → E₂} {b₁ b₂ b₃ b₄ : ℝ}
    (hU : IsFastLyapunov U h zEq b₁ b₂ b₃ b₄) (χ : E₁) (z : E₂) :
    ‖h χ z - zEq χ‖ ≤ Real.sqrt (max ((b₂ - b₃) / b₁) 0) * ‖z - zEq χ‖ := by
  set u := h χ z - zEq χ
  set y := z - zEq χ
  set ρu := Real.sqrt (max ((b₂ - b₃) / b₁) 0)
  have hb1 := (hU.quad_bounds u).1
  have hdec := hU.step_sub_le χ z
  have hb2 := (hU.quad_bounds y).2
  have hdiv : ‖u‖ ^ 2 ≤ ((b₂ - b₃) / b₁) * ‖y‖ ^ 2 := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hU.b₁_pos]
    linarith
  have hsq : ‖u‖ ^ 2 ≤ (ρu * ‖y‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (le_max_right _ _)]
    exact hdiv.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
  exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))

private lemma slow_step_lyapunov_le
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [NormedAddCommGroup E₂]
    {W : E₁ → ℝ} {gradW g : E₁ → E₁} {χStar : E₁} {cLo cHi c₁ c₂ c₃ : ℝ}
    {gTilde : E₁ → E₂ → E₁} {zEq : E₁ → E₂} {Lg Lgt : ℝ}
    (hW : IsSlowLyapunov W gradW g χStar cLo cHi c₁ c₂ c₃)
    (hgStar : g χStar = 0)
    (hLg : 0 ≤ Lg ∧ ∀ χ χ', ‖g χ - g χ'‖ ≤ Lg * ‖χ - χ'‖)
    (hLgt : 0 ≤ Lgt ∧ ∀ χ z, ‖gTilde χ z - g χ‖ ≤ Lgt * ‖z - zEq χ‖)
    {γ : ℝ} (hγ : 0 < γ) (χ : E₁) (z : E₂) :
    let χ' := χ + γ • gTilde χ z
    W χ' - W χ ≤
      -γ * c₁ * ‖χ - χStar‖ ^ 2 +
        γ * (c₃ * Lg * Lgt) * ‖χ - χStar‖ * ‖z - zEq χ‖ +
        γ ^ 2 * (c₂ * Lg ^ 2) * ‖χ - χStar‖ ^ 2 +
        γ ^ 2 * (c₂ * Lgt ^ 2) * ‖z - zEq χ‖ ^ 2 := by
  intro χ'
  set e := χ - χStar
  set y := z - zEq χ
  have hdesc := hW.hasLipschitzGrad.apply_le_add_inner_add_div_norm_sq χ χ'
  have hdiff : χ' - χ = γ • gTilde χ z := add_sub_cancel_left χ (γ • gTilde χ z)
  have hg_norm : ‖g χ‖ ≤ Lg * ‖e‖ := by
    simpa [e, hgStar] using hLg.2 χ χStar
  have hgt_norm : ‖gTilde χ z‖ ≤ Lg * ‖e‖ + Lgt * ‖y‖ := by
    calc ‖gTilde χ z‖ = ‖g χ + (gTilde χ z - g χ)‖ := by abel_nf
      _ ≤ ‖g χ‖ + ‖gTilde χ z - g χ‖ := norm_add_le _ _
      _ ≤ Lg * ‖e‖ + Lgt * ‖y‖ := add_le_add hg_norm (hLgt.2 χ z)
  have hstep_sq : ‖χ' - χ‖ ^ 2 ≤ 2 * γ ^ 2 * (Lg ^ 2 * ‖e‖ ^ 2 + Lgt ^ 2 * ‖y‖ ^ 2) := by
    have hnorm_eq : ‖χ' - χ‖ = γ * ‖gTilde χ z‖ := by
      rw [hdiff, norm_smul, Real.norm_of_nonneg hγ.le]
    have hsum_sq : (Lg * ‖e‖ + Lgt * ‖y‖) ^ 2 ≤ 2 * (Lg ^ 2 * ‖e‖ ^ 2 + Lgt ^ 2 * ‖y‖ ^ 2) := by
      nlinarith [sq_nonneg (Lg * ‖e‖ - Lgt * ‖y‖)]
    calc ‖χ' - χ‖ ^ 2 = γ ^ 2 * ‖gTilde χ z‖ ^ 2 := by rw [hnorm_eq]; ring
      _ ≤ γ ^ 2 * (Lg * ‖e‖ + Lgt * ‖y‖) ^ 2 := by gcongr
      _ ≤ γ ^ 2 * (2 * (Lg ^ 2 * ‖e‖ ^ 2 + Lgt ^ 2 * ‖y‖ ^ 2)) := by gcongr
      _ = 2 * γ ^ 2 * (Lg ^ 2 * ‖e‖ ^ 2 + Lgt ^ 2 * ‖y‖ ^ 2) := by ring
  have hinner : ⟪gradW χ, χ' - χ⟫_ℝ ≤ -γ * c₁ * ‖e‖ ^ 2 + γ * (c₃ * Lg * Lgt) * ‖e‖ * ‖y‖ := by
    have hsplit : χ' - χ = γ • g χ + γ • (gTilde χ z - g χ) := by
      rw [hdiff, ← smul_add, add_sub_cancel]
    rw [hsplit, inner_add_right, real_inner_smul_right, real_inner_smul_right]
    have h1 : γ * ⟪gradW χ, g χ⟫_ℝ ≤ γ * (-c₁ * ‖e‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (hW.inner_grad_le χ) hγ.le
    have hgrad_norm : ‖gradW χ‖ ≤ c₃ * Lg * ‖e‖ := by
      calc ‖gradW χ‖ ≤ c₃ * ‖g χ‖ := hW.norm_grad_le χ
        _ ≤ c₃ * (Lg * ‖e‖) := mul_le_mul_of_nonneg_left hg_norm hW.c₃_nonneg
        _ = c₃ * Lg * ‖e‖ := by ring
    have hcs : ⟪gradW χ, gTilde χ z - g χ⟫_ℝ ≤ (c₃ * Lg * Lgt) * ‖e‖ * ‖y‖ := by
      have hc3 := hW.c₃_nonneg
      have hLg0 := hLg.1
      calc ⟪gradW χ, gTilde χ z - g χ⟫_ℝ
          ≤ ‖gradW χ‖ * ‖gTilde χ z - g χ‖ := real_inner_le_norm _ _
        _ ≤ (c₃ * Lg * ‖e‖) * (Lgt * ‖y‖) :=
            mul_le_mul hgrad_norm (hLgt.2 χ z) (norm_nonneg _) (by positivity)
        _ = (c₃ * Lg * Lgt) * ‖e‖ * ‖y‖ := by ring
    have h2 : γ * ⟪gradW χ, gTilde χ z - g χ⟫_ℝ ≤ γ * ((c₃ * Lg * Lgt) * ‖e‖ * ‖y‖) :=
      mul_le_mul_of_nonneg_left hcs hγ.le
    linarith
  have hquad : c₂ / 2 * ‖χ' - χ‖ ^ 2 ≤
      γ ^ 2 * (c₂ * Lg ^ 2) * ‖e‖ ^ 2 + γ ^ 2 * (c₂ * Lgt ^ 2) * ‖y‖ ^ 2 := by
    calc c₂ / 2 * ‖χ' - χ‖ ^ 2
        ≤ c₂ / 2 * (2 * γ ^ 2 * (Lg ^ 2 * ‖e‖ ^ 2 + Lgt ^ 2 * ‖y‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hstep_sq (div_nonneg hW.c₂_nonneg zero_le_two)
      _ = γ ^ 2 * (c₂ * Lg ^ 2) * ‖e‖ ^ 2 + γ ^ 2 * (c₂ * Lgt ^ 2) * ‖y‖ ^ 2 := by ring
  linarith

private lemma fast_step_lyapunov_le
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂]
    {U : E₂ → ℝ} {h : E₁ → E₂ → E₂} {zEq : E₁ → E₂} {b₁ b₂ b₃ b₄ : ℝ}
    {g : E₁ → E₁} {gTilde : E₁ → E₂ → E₁} {χStar : E₁} {Lg Lgt Leq : ℝ}
    (hU : IsFastLyapunov U h zEq b₁ b₂ b₃ b₄)
    (hgStar : g χStar = 0)
    (hLg : 0 ≤ Lg ∧ ∀ χ χ', ‖g χ - g χ'‖ ≤ Lg * ‖χ - χ'‖)
    (hLgt : 0 ≤ Lgt ∧ ∀ χ z, ‖gTilde χ z - g χ‖ ≤ Lgt * ‖z - zEq χ‖)
    (hLeq : 0 ≤ Leq ∧ ∀ χ χ', ‖zEq χ - zEq χ'‖ ≤ Leq * ‖χ - χ'‖)
    {γ : ℝ} (hγ : 0 < γ) (χ : E₁) (z : E₂) :
    let χ' := χ + γ • gTilde χ z
    let z' := h χ z
    let ρu := Real.sqrt (max ((b₂ - b₃) / b₁) 0)
    U (z' - zEq χ') - U (z - zEq χ) ≤
      -b₃ * ‖z - zEq χ‖ ^ 2 +
        γ * (2 * b₄ * ρu * Leq * Lg) * ‖χ - χStar‖ * ‖z - zEq χ‖ +
        γ * (2 * b₄ * ρu * Leq * Lgt) * ‖z - zEq χ‖ ^ 2 +
        γ ^ 2 * (2 * b₄ * Leq ^ 2 * Lg ^ 2) * ‖χ - χStar‖ ^ 2 +
        γ ^ 2 * (2 * b₄ * Leq ^ 2 * Lgt ^ 2) * ‖z - zEq χ‖ ^ 2 := by
  intro χ' z' ρu
  set e := χ - χStar
  set y := z - zEq χ
  set u := h χ z - zEq χ
  set v := zEq χ - zEq χ'
  set y' := z' - zEq χ'
  have hy' : y' = u + v := by dsimp [y', z', u, v]; abel
  have hu_dec : U u - U y ≤ -b₃ * ‖y‖ ^ 2 := hU.step_sub_le χ z
  have hu_norm : ‖u‖ ≤ ρu * ‖y‖ := fast_layer_norm_le hU χ z
  have hgt_norm : ‖gTilde χ z‖ ≤ Lg * ‖e‖ + Lgt * ‖y‖ := by
    have hg_norm : ‖g χ‖ ≤ Lg * ‖e‖ := by simpa [e, hgStar] using hLg.2 χ χStar
    calc ‖gTilde χ z‖ = ‖g χ + (gTilde χ z - g χ)‖ := by abel_nf
      _ ≤ ‖g χ‖ + ‖gTilde χ z - g χ‖ := norm_add_le _ _
      _ ≤ Lg * ‖e‖ + Lgt * ‖y‖ := add_le_add hg_norm (hLgt.2 χ z)
  have hv_norm : ‖v‖ ≤ γ * Leq * (Lg * ‖e‖ + Lgt * ‖y‖) := by
    have hLeq0 := hLeq.1
    calc ‖v‖ ≤ Leq * ‖χ - χ'‖ := hLeq.2 χ χ'
      _ = Leq * (γ * ‖gTilde χ z‖) := by
          rw [norm_sub_rev χ χ', add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hγ.le]
      _ ≤ Leq * (γ * (Lg * ‖e‖ + Lgt * ‖y‖)) := by gcongr
      _ = γ * Leq * (Lg * ‖e‖ + Lgt * ‖y‖) := by ring
  have hv_sq : ‖v‖ ^ 2 ≤ 2 * γ ^ 2 * Leq ^ 2 * (Lg ^ 2 * ‖e‖ ^ 2 + Lgt ^ 2 * ‖y‖ ^ 2) := by
    have hsum_sq : (Lg * ‖e‖ + Lgt * ‖y‖) ^ 2 ≤ 2 * (Lg ^ 2 * ‖e‖ ^ 2 + Lgt ^ 2 * ‖y‖ ^ 2) := by
      nlinarith [sq_nonneg (Lg * ‖e‖ - Lgt * ‖y‖)]
    calc ‖v‖ ^ 2 ≤ (γ * Leq * (Lg * ‖e‖ + Lgt * ‖y‖)) ^ 2 := by gcongr
      _ = γ ^ 2 * Leq ^ 2 * (Lg * ‖e‖ + Lgt * ‖y‖) ^ 2 := by ring
      _ ≤ γ ^ 2 * Leq ^ 2 * (2 * (Lg ^ 2 * ‖e‖ ^ 2 + Lgt ^ 2 * ‖y‖ ^ 2)) := by gcongr
      _ = 2 * γ ^ 2 * Leq ^ 2 * (Lg ^ 2 * ‖e‖ ^ 2 + Lgt ^ 2 * ‖y‖ ^ 2) := by ring
  have huv_diff : U y' - U u ≤ 2 * b₄ * ‖u‖ * ‖v‖ + b₄ * ‖v‖ ^ 2 := by
    have habs := (le_abs_self (U y' - U u)).trans (hU.abs_sub_le y' u)
    have hyu : y' - u = v := by rw [hy']; abel
    have hnorm_sum : ‖y'‖ + ‖u‖ ≤ 2 * ‖u‖ + ‖v‖ := by
      rw [hy']
      linarith [norm_add_le u v]
    have hb4 := hU.b₄_nonneg
    calc U y' - U u ≤ b₄ * ‖y' - u‖ * (‖y'‖ + ‖u‖) := habs
      _ = b₄ * ‖v‖ * (‖y'‖ + ‖u‖) := by rw [hyu]
      _ ≤ b₄ * ‖v‖ * (2 * ‖u‖ + ‖v‖) := by gcongr
      _ = 2 * b₄ * ‖u‖ * ‖v‖ + b₄ * ‖v‖ ^ 2 := by ring
  have hcross_uv : 2 * b₄ * ‖u‖ * ‖v‖ ≤
      γ * (2 * b₄ * ρu * Leq * Lg) * ‖e‖ * ‖y‖ + γ * (2 * b₄ * ρu * Leq * Lgt) * ‖y‖ ^ 2 := by
    have hb4 := hU.b₄_nonneg
    calc 2 * b₄ * ‖u‖ * ‖v‖
        ≤ 2 * b₄ * (ρu * ‖y‖) * (γ * Leq * (Lg * ‖e‖ + Lgt * ‖y‖)) := by gcongr
      _ = γ * (2 * b₄ * ρu * Leq * Lg) * ‖e‖ * ‖y‖ +
          γ * (2 * b₄ * ρu * Leq * Lgt) * ‖y‖ ^ 2 := by ring
  have hquad_v : b₄ * ‖v‖ ^ 2 ≤
      γ ^ 2 * (2 * b₄ * Leq ^ 2 * Lg ^ 2) * ‖e‖ ^ 2 +
        γ ^ 2 * (2 * b₄ * Leq ^ 2 * Lgt ^ 2) * ‖y‖ ^ 2 := by
    calc b₄ * ‖v‖ ^ 2
        ≤ b₄ * (2 * γ ^ 2 * Leq ^ 2 * (Lg ^ 2 * ‖e‖ ^ 2 + Lgt ^ 2 * ‖y‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hv_sq hU.b₄_nonneg
      _ = γ ^ 2 * (2 * b₄ * Leq ^ 2 * Lg ^ 2) * ‖e‖ ^ 2 +
          γ ^ 2 * (2 * b₄ * Leq ^ 2 * Lgt ^ 2) * ‖y‖ ^ 2 := by ring
  linarith

private lemma composite_step_lyapunov_le
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [NormedAddCommGroup E₂]
    {W : E₁ → ℝ} {gradW g : E₁ → E₁} {χStar : E₁} {cLo cHi c₁ c₂ c₃ : ℝ}
    {U : E₂ → ℝ} {h : E₁ → E₂ → E₂} {zEq : E₁ → E₂} {b₁ b₂ b₃ b₄ : ℝ}
    {gTilde : E₁ → E₂ → E₁}
    (hW : IsSlowLyapunov W gradW g χStar cLo cHi c₁ c₂ c₃)
    (hU : IsFastLyapunov U h zEq b₁ b₂ b₃ b₄)
    (hgStar : g χStar = 0)
    {Lg Lgt Leq : ℝ}
    (hLg : 0 ≤ Lg ∧ ∀ χ χ', ‖g χ - g χ'‖ ≤ Lg * ‖χ - χ'‖)
    (hLgt : 0 ≤ Lgt ∧ ∀ χ z, ‖gTilde χ z - g χ‖ ≤ Lgt * ‖z - zEq χ‖)
    (hLeq : 0 ≤ Leq ∧ ∀ χ χ', ‖zEq χ - zEq χ'‖ ≤ Leq * ‖χ - χ'‖)
    {ρu Kcross Ke Ky1 Ky2 vHi α γ : ℝ}
    (hρu : ρu = Real.sqrt (max ((b₂ - b₃) / b₁) 0))
    (hKcross : Kcross = c₃ * Lg * Lgt + 2 * b₄ * ρu * Leq * Lg)
    (hKe : Ke = c₂ * Lg ^ 2 + 2 * b₄ * Leq ^ 2 * Lg ^ 2)
    (hKy1 : Ky1 = Kcross ^ 2 / (2 * c₁) + 2 * b₄ * ρu * Leq * Lgt)
    (hKy2 : Ky2 = c₂ * Lgt ^ 2 + 2 * b₄ * Leq ^ 2 * Lgt ^ 2)
    (hvHi : 0 < vHi)
    (hVhi_le : ∀ χ z, W χ + U (z - zEq χ) ≤ vHi * (‖χ - χStar‖ ^ 2 + ‖z - zEq χ‖ ^ 2))
    (hγ_pos : 0 < γ) (hγ_le1 : γ ≤ 1)
    (hKe_bound : γ * Ke ≤ c₁ / 4)
    (hKy_bound : γ * Ky1 + γ ^ 2 * Ky2 ≤ b₃ / 2)
    (hα_pos : 0 ≤ α) (hα_c1 : α ≤ c₁ / 4) (hα_b3 : α ≤ b₃ / 2)
    (χ : E₁) (z : E₂) :
    W (χ + γ • gTilde χ z) + U (h χ z - zEq (χ + γ • gTilde χ z)) ≤
      (1 - γ * α / vHi) * (W χ + U (z - zEq χ)) := by
  set e := χ - χStar
  set y := z - zEq χ
  have hc1 := hW.c₁_pos
  have hW_step := slow_step_lyapunov_le hW hgStar hLg hLgt hγ_pos χ z
  have hU_step := fast_step_lyapunov_le hU hgStar hLg hLgt hLeq hγ_pos χ z
  rw [← hρu] at hU_step
  have hyoung : Kcross * ‖e‖ * ‖y‖ ≤ (c₁ / 2) * ‖e‖ ^ 2 + (Kcross ^ 2 / (2 * c₁)) * ‖y‖ ^ 2 := by
    have hdiv := div_nonneg (sq_nonneg (c₁ * ‖e‖ - Kcross * ‖y‖)) (by positivity : 0 ≤ 2 * c₁)
    have heq : (c₁ * ‖e‖ - Kcross * ‖y‖) ^ 2 / (2 * c₁) =
        (c₁ / 2) * ‖e‖ ^ 2 + (Kcross ^ 2 / (2 * c₁)) * ‖y‖ ^ 2 - Kcross * ‖e‖ * ‖y‖ := by
      field_simp
      ring
    linarith
  have hyoung_γ : γ * (Kcross * ‖e‖ * ‖y‖) ≤
      γ * ((c₁ / 2) * ‖e‖ ^ 2 + (Kcross ^ 2 / (2 * c₁)) * ‖y‖ ^ 2) :=
    mul_le_mul_of_nonneg_left hyoung hγ_pos.le
  have hsum :
      (W (χ + γ • gTilde χ z) - W χ) + (U (h χ z - zEq (χ + γ • gTilde χ z)) - U y) ≤
        -γ * c₁ * ‖e‖ ^ 2 - b₃ * ‖y‖ ^ 2 + γ * (Kcross * ‖e‖ * ‖y‖) +
          γ * (2 * b₄ * ρu * Leq * Lgt) * ‖y‖ ^ 2 +
          γ ^ 2 * Ke * ‖e‖ ^ 2 + γ ^ 2 * Ky2 * ‖y‖ ^ 2 := by
    refine (add_le_add hW_step hU_step).trans_eq ?_
    dsimp only [e, y]
    rw [hKcross, hKe, hKy2]
    ring
  have hcomb :
      (W (χ + γ • gTilde χ z) + U (h χ z - zEq (χ + γ • gTilde χ z))) - (W χ + U y) ≤
        -γ * (c₁ / 2 - γ * Ke) * ‖e‖ ^ 2 - (b₃ - γ * Ky1 - γ ^ 2 * Ky2) * ‖y‖ ^ 2 := by
    have h1 :
        (W (χ + γ • gTilde χ z) + U (h χ z - zEq (χ + γ • gTilde χ z))) - (W χ + U y) ≤
          (-γ * c₁ * ‖e‖ ^ 2 - b₃ * ‖y‖ ^ 2 + γ * (Kcross * ‖e‖ * ‖y‖) +
            γ * (2 * b₄ * ρu * Leq * Lgt) * ‖y‖ ^ 2 +
            γ ^ 2 * Ke * ‖e‖ ^ 2 + γ ^ 2 * Ky2 * ‖y‖ ^ 2) +
            (γ * ((c₁ / 2) * ‖e‖ ^ 2 + (Kcross ^ 2 / (2 * c₁)) * ‖y‖ ^ 2) -
              γ * (Kcross * ‖e‖ * ‖y‖)) := by
      linarith
    refine h1.trans_eq ?_
    rw [hKy1]
    ring
  have hce_le : α ≤ c₁ / 2 - γ * Ke := by linarith
  have hα_e : -γ * (c₁ / 2 - γ * Ke) * ‖e‖ ^ 2 ≤ -γ * α * ‖e‖ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_right hce_le (mul_nonneg hγ_pos.le (sq_nonneg ‖e‖))
    linarith
  have hγα_le : γ * α ≤ b₃ - γ * Ky1 - γ ^ 2 * Ky2 := by
    have hγα : γ * α ≤ α := mul_le_of_le_one_left hα_pos hγ_le1
    linarith
  have hα_y : -(b₃ - γ * Ky1 - γ ^ 2 * Ky2) * ‖y‖ ^ 2 ≤ -γ * α * ‖y‖ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_right hγα_le (sq_nonneg ‖y‖)
    linarith
  have hV_diff :
      (W (χ + γ • gTilde χ z) + U (h χ z - zEq (χ + γ • gTilde χ z))) - (W χ + U y) ≤
        -γ * α * (‖e‖ ^ 2 + ‖y‖ ^ 2) := by
    linarith
  have hV_hi := hVhi_le χ z
  have hV_rate : (γ * α / vHi) * (W χ + U y) ≤ γ * α * (‖e‖ ^ 2 + ‖y‖ ^ 2) := by
    have hdiv : (W χ + U y) / vHi ≤ ‖e‖ ^ 2 + ‖y‖ ^ 2 := (div_le_iff₀ hvHi).mpr (by linarith)
    have hmul := mul_le_mul_of_nonneg_left hdiv (mul_nonneg hγ_pos.le hα_pos)
    have heq : (γ * α / vHi) * (W χ + U y) = γ * α * ((W χ + U y) / vHi) := by ring
    linarith
  have hrw : (1 - γ * α / vHi) * (W χ + U y) = (W χ + U y) - (γ * α / vHi) * (W χ + U y) := by
    ring
  linarith

private lemma composite_traj_lyapunov_le
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [Module ℝ E₁]
    (V : E₁ → E₂ → ℝ) (gTilde : E₁ → E₂ → E₁) (h : E₁ → E₂ → E₂) (γ ρ : ℝ)
    (hρ : 0 ≤ ρ)
    (hstep : ∀ χ z, V (χ + γ • gTilde χ z) (h χ z) ≤ ρ * V χ z)
    (p₀ : E₁ × E₂) (t : ℕ) :
    let p := twoTimeScaleTraj gTilde h γ p₀ t
    V p.1 p.2 ≤ ρ ^ t * V p₀.1 p₀.2 := by
  induction t with
  | zero => simp
  | succ t ih =>
    intro p
    have h1 : V p.1 p.2 ≤
        ρ * V (twoTimeScaleTraj gTilde h γ p₀ t).1 (twoTimeScaleTraj gTilde h γ p₀ t).2 := by
      simpa [p, twoTimeScaleTraj_succ, twoTimeScaleStep_def] using
        hstep (twoTimeScaleTraj gTilde h γ p₀ t).1 (twoTimeScaleTraj gTilde h γ p₀ t).2
    calc V p.1 p.2
        ≤ ρ * V (twoTimeScaleTraj gTilde h γ p₀ t).1 (twoTimeScaleTraj gTilde h γ p₀ t).2 := h1
      _ ≤ ρ * (ρ ^ t * V p₀.1 p₀.2) := mul_le_mul_of_nonneg_left ih hρ
      _ = ρ ^ (t + 1) * V p₀.1 p₀.2 := by rw [pow_succ']; ring

/-- **Composite Lyapunov quadratic decay**: under slow and fast Lyapunov certificates
`IsSlowLyapunov` and `IsFastLyapunov`, equilibrium `g χStar = 0`, and global Lipschitz bounds for
`g`, `gTilde - g`, and `zEq`, there exists a stepsize threshold `γBar > 0` such that for every
`γ ∈ Set.Ioo 0 γBar`, the joint squared tracking error `‖χ_t - χStar‖^2 + ‖z_t - zEq χ_t‖^2`
decays exponentially along `twoTimeScaleTraj gTilde h γ p₀ t`. -/
theorem exists_stepsize_twoTimeScale_sq_decay
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [NormedAddCommGroup E₂]
    {W : E₁ → ℝ} {gradW g : E₁ → E₁} {χStar : E₁} {cLo cHi c₁ c₂ c₃ : ℝ}
    {U : E₂ → ℝ} {h : E₁ → E₂ → E₂} {zEq : E₁ → E₂} {b₁ b₂ b₃ b₄ : ℝ}
    {gTilde : E₁ → E₂ → E₁} {Lg Lgt Leq : ℝ}
    (hW : IsSlowLyapunov W gradW g χStar cLo cHi c₁ c₂ c₃)
    (hU : IsFastLyapunov U h zEq b₁ b₂ b₃ b₄)
    (hgStar : g χStar = 0)
    (hLg : ∀ χ χ', ‖g χ - g χ'‖ ≤ Lg * ‖χ - χ'‖)
    (hLgt : ∀ χ z, ‖gTilde χ z - g χ‖ ≤ Lgt * ‖z - zEq χ‖)
    (hLeq : ∀ χ χ', ‖zEq χ - zEq χ'‖ ≤ Leq * ‖χ - χ'‖) :
    ∃ γBar > 0, ∀ γ ∈ Set.Ioo 0 γBar, ∃ a₀ > 0, ∃ a₂ > 0,
      ∀ (p₀ : E₁ × E₂) (t : ℕ),
        let p := twoTimeScaleTraj gTilde h γ p₀ t
        ‖p.1 - χStar‖ ^ 2 + ‖p.2 - zEq p.1‖ ^ 2 ≤
          a₀ * (‖p₀.1 - χStar‖ ^ 2 + ‖p₀.2 - zEq p₀.1‖ ^ 2) * Real.exp (-a₂ * (t : ℝ)) := by
  have hcLo := hW.cLo_pos
  have hcHi := hW.cHi_pos
  have hc1 := hW.c₁_pos
  have hc2 := hW.c₂_nonneg
  have hc3 := hW.c₃_nonneg
  have hb1 := hU.b₁_pos
  have hb2 := hU.b₂_pos
  have hb3 := hU.b₃_pos
  have hb4 := hU.b₄_nonneg
  let Lg' := max Lg 0
  let Lgt' := max Lgt 0
  let Leq' := max Leq 0
  have hLg' : 0 ≤ Lg' ∧ ∀ χ χ', ‖g χ - g χ'‖ ≤ Lg' * ‖χ - χ'‖ :=
    ⟨le_max_right _ _, fun χ χ' ↦
      (hLg χ χ').trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))⟩
  have hLgt' : 0 ≤ Lgt' ∧ ∀ χ z, ‖gTilde χ z - g χ‖ ≤ Lgt' * ‖z - zEq χ‖ :=
    ⟨le_max_right _ _, fun χ z ↦
      (hLgt χ z).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))⟩
  have hLeq' : 0 ≤ Leq' ∧ ∀ χ χ', ‖zEq χ - zEq χ'‖ ≤ Leq' * ‖χ - χ'‖ :=
    ⟨le_max_right _ _, fun χ χ' ↦
      (hLeq χ χ').trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))⟩
  let ρu := Real.sqrt (max ((b₂ - b₃) / b₁) 0)
  have hρu : 0 ≤ ρu := Real.sqrt_nonneg _
  let Kcross := c₃ * Lg' * Lgt' + 2 * b₄ * ρu * Leq' * Lg'
  let Ke := c₂ * Lg' ^ 2 + 2 * b₄ * Leq' ^ 2 * Lg' ^ 2
  let Ky1 := Kcross ^ 2 / (2 * c₁) + 2 * b₄ * ρu * Leq' * Lgt'
  let Ky2 := c₂ * Lgt' ^ 2 + 2 * b₄ * Leq' ^ 2 * Lgt' ^ 2
  have hKe : 0 ≤ Ke := by have := hLg'.1; have := hLeq'.1; positivity
  have hKy1 : 0 ≤ Ky1 := by have := hLg'.1; have := hLgt'.1; have := hLeq'.1; positivity
  have hKy2 : 0 ≤ Ky2 := by have := hLgt'.1; have := hLeq'.1; positivity
  let vLo := min cLo b₁
  let vHi := max cHi b₂
  let α := min (c₁ / 4) (b₃ / 2)
  have hvLo : 0 < vLo := lt_min hcLo hb1
  have hvHi : 0 < vHi := lt_max_of_lt_left hcHi
  have hα : 0 < α := lt_min (by positivity) (by positivity)
  let γ1 := c₁ / (4 * (Ke + 1))
  let γ2 := b₃ / (2 * (Ky1 + Ky2 + 1))
  let γ3 := vHi / (2 * α)
  let γBar := min 1 (min γ1 (min γ2 γ3))
  have hγ1 : 0 < γ1 := by positivity
  have hγ2 : 0 < γ2 := by positivity
  have hγ3 : 0 < γ3 := by positivity
  have hγBar : 0 < γBar := lt_min zero_lt_one (lt_min hγ1 (lt_min hγ2 hγ3))
  refine ⟨γBar, hγBar, fun γ hγ ↦ ?_⟩
  have hγ_pos : 0 < γ := hγ.1
  have hγ_lt1 : γ < 1 := hγ.2.trans_le (min_le_left _ _)
  have hγ_lt_γ1 : γ < γ1 := hγ.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hγ_lt_γ2 : γ < γ2 :=
    hγ.2.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hγ_lt_γ3 : γ < γ3 :=
    hγ.2.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  let ρ := 1 - γ * α / vHi
  have hrate_pos : 0 < γ * α / vHi := by positivity
  have hrate_lt_half : γ * α / vHi < 1 / 2 := by
    rw [div_lt_div_iff₀ hvHi zero_lt_two]
    have hmul : γ * (2 * α) < vHi := (lt_div_iff₀ (by positivity)).mp hγ_lt_γ3
    linarith
  have hρ_pos : 0 < ρ := by dsimp [ρ]; linarith
  have hρ_lt1 : ρ < 1 := by dsimp [ρ]; linarith
  let a₀ := vHi / vLo
  let a₂ := -Real.log ρ
  have ha₀ : 0 < a₀ := div_pos hvHi hvLo
  have ha₂ : 0 < a₂ := neg_pos.mpr (Real.log_neg hρ_pos hρ_lt1)
  refine ⟨a₀, ha₀, a₂, ha₂, fun p₀ t ↦ ?_⟩
  dsimp only
  let V : E₁ → E₂ → ℝ := fun χ z ↦ W χ + U (z - zEq χ)
  have hV_bounds : ∀ χ z,
      vLo * (‖χ - χStar‖ ^ 2 + ‖z - zEq χ‖ ^ 2) ≤ V χ z ∧
        V χ z ≤ vHi * (‖χ - χStar‖ ^ 2 + ‖z - zEq χ‖ ^ 2) := by
    intro χ z
    have hW_b := hW.quad_bounds χ
    have hU_b := hU.quad_bounds (z - zEq χ)
    have hvLo_c : vLo ≤ cLo := min_le_left _ _
    have hvLo_b : vLo ≤ b₁ := min_le_right _ _
    have hvHi_c : cHi ≤ vHi := le_max_left _ _
    have hvHi_b : b₂ ≤ vHi := le_max_right _ _
    refine ⟨?_, ?_⟩
    · calc vLo * (‖χ - χStar‖ ^ 2 + ‖z - zEq χ‖ ^ 2)
          = vLo * ‖χ - χStar‖ ^ 2 + vLo * ‖z - zEq χ‖ ^ 2 := by ring
        _ ≤ cLo * ‖χ - χStar‖ ^ 2 + b₁ * ‖z - zEq χ‖ ^ 2 := by gcongr
        _ ≤ W χ + U (z - zEq χ) := add_le_add hW_b.1 hU_b.1
    · calc W χ + U (z - zEq χ)
          ≤ cHi * ‖χ - χStar‖ ^ 2 + b₂ * ‖z - zEq χ‖ ^ 2 := add_le_add hW_b.2 hU_b.2
        _ ≤ vHi * ‖χ - χStar‖ ^ 2 + vHi * ‖z - zEq χ‖ ^ 2 := by gcongr
        _ = vHi * (‖χ - χStar‖ ^ 2 + ‖z - zEq χ‖ ^ 2) := by ring
  have hKe_bound : γ * Ke ≤ c₁ / 4 := by
    have h1 : γ * (4 * (Ke + 1)) < c₁ := (lt_div_iff₀ (by positivity)).mp hγ_lt_γ1
    have h2 : γ * Ke ≤ γ * (Ke + 1) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hγ_pos.le
    linarith
  have hKy_bound : γ * Ky1 + γ ^ 2 * Ky2 ≤ b₃ / 2 := by
    have h1 : γ * (2 * (Ky1 + Ky2 + 1)) < b₃ := (lt_div_iff₀ (by positivity)).mp hγ_lt_γ2
    have hγsq : γ ^ 2 ≤ γ := by rw [sq]; exact mul_le_of_le_one_left hγ_pos.le hγ_lt1.le
    have h2 : γ ^ 2 * Ky2 ≤ γ * Ky2 := mul_le_mul_of_nonneg_right hγsq hKy2
    have h3 : γ * (Ky1 + Ky2) ≤ γ * (Ky1 + Ky2 + 1) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hγ_pos.le
    linarith
  have hV_step : ∀ χ z, V (χ + γ • gTilde χ z) (h χ z) ≤ ρ * V χ z :=
    composite_step_lyapunov_le hW hU hgStar hLg' hLgt' hLeq'
      rfl rfl rfl rfl rfl hvHi (fun χ z ↦ (hV_bounds χ z).2)
      hγ_pos hγ_lt1.le hKe_bound hKy_bound hα.le (min_le_left _ _) (min_le_right _ _)
  have htraj := composite_traj_lyapunov_le V gTilde h γ ρ hρ_pos.le hV_step p₀ t
  have hexp : ρ ^ t = Real.exp (-a₂ * (t : ℝ)) := by
    have hlog : Real.exp (-a₂) = ρ := by
      dsimp [a₂]
      rw [neg_neg, Real.exp_log hρ_pos]
    calc ρ ^ t = (Real.exp (-a₂)) ^ t := by rw [hlog]
      _ = Real.exp ((t : ℝ) * (-a₂)) := (Real.exp_natCast_mul t (-a₂)).symm
      _ = Real.exp (-a₂ * (t : ℝ)) := by ring_nf
  set p := twoTimeScaleTraj gTilde h γ p₀ t
  have hlo_p := (hV_bounds p.1 p.2).1
  have hhi_p0 := (hV_bounds p₀.1 p₀.2).2
  have hV_chain :
      vLo * (‖p.1 - χStar‖ ^ 2 + ‖p.2 - zEq p.1‖ ^ 2) ≤
        vHi * (‖p₀.1 - χStar‖ ^ 2 + ‖p₀.2 - zEq p₀.1‖ ^ 2) * Real.exp (-a₂ * (t : ℝ)) := by
    calc vLo * (‖p.1 - χStar‖ ^ 2 + ‖p.2 - zEq p.1‖ ^ 2)
        ≤ V p.1 p.2 := hlo_p
      _ ≤ ρ ^ t * V p₀.1 p₀.2 := htraj
      _ ≤ ρ ^ t * (vHi * (‖p₀.1 - χStar‖ ^ 2 + ‖p₀.2 - zEq p₀.1‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hhi_p0 (pow_nonneg hρ_pos.le t)
      _ = vHi * (‖p₀.1 - χStar‖ ^ 2 + ‖p₀.2 - zEq p₀.1‖ ^ 2) * Real.exp (-a₂ * (t : ℝ)) := by
          rw [hexp]; ring
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hvLo]
  linarith

/-- **Composite Lyapunov exponential decay (Euclidean product norm)**: under the hypotheses of
`PaperLib.Optimization.exists_stepsize_twoTimeScale_sq_decay`, there exists `γBar > 0` such that
for every `γ ∈ Set.Ioo 0 γBar`, the Euclidean tracking norm
`√(‖χ_t - χStar‖^2 + ‖z_t - zEq χ_t‖^2)` decays exponentially with rate `a₂ > 0`. -/
theorem exists_stepsize_twoTimeScale_exp_decay
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [NormedAddCommGroup E₂]
    {W : E₁ → ℝ} {gradW g : E₁ → E₁} {χStar : E₁} {cLo cHi c₁ c₂ c₃ : ℝ}
    {U : E₂ → ℝ} {h : E₁ → E₂ → E₂} {zEq : E₁ → E₂} {b₁ b₂ b₃ b₄ : ℝ}
    {gTilde : E₁ → E₂ → E₁} {Lg Lgt Leq : ℝ}
    (hW : IsSlowLyapunov W gradW g χStar cLo cHi c₁ c₂ c₃)
    (hU : IsFastLyapunov U h zEq b₁ b₂ b₃ b₄)
    (hgStar : g χStar = 0)
    (hLg : ∀ χ χ', ‖g χ - g χ'‖ ≤ Lg * ‖χ - χ'‖)
    (hLgt : ∀ χ z, ‖gTilde χ z - g χ‖ ≤ Lgt * ‖z - zEq χ‖)
    (hLeq : ∀ χ χ', ‖zEq χ - zEq χ'‖ ≤ Leq * ‖χ - χ'‖) :
    ∃ γBar > 0, ∀ γ ∈ Set.Ioo 0 γBar, ∃ a₀ > 0, ∃ a₂ > 0,
      ∀ (p₀ : E₁ × E₂) (t : ℕ),
        let p := twoTimeScaleTraj gTilde h γ p₀ t
        Real.sqrt (‖p.1 - χStar‖ ^ 2 + ‖p.2 - zEq p.1‖ ^ 2) ≤
          a₀ * Real.sqrt (‖p₀.1 - χStar‖ ^ 2 + ‖p₀.2 - zEq p₀.1‖ ^ 2) *
            Real.exp (-a₂ * (t : ℝ)) := by
  obtain ⟨γBar, hγBar, hsq⟩ :=
    exists_stepsize_twoTimeScale_sq_decay hW hU hgStar hLg hLgt hLeq
  refine ⟨γBar, hγBar, fun γ hγ ↦ ?_⟩
  obtain ⟨a₀, ha₀, a₂, ha₂, hbound⟩ := hsq γ hγ
  refine ⟨Real.sqrt a₀, Real.sqrt_pos.mpr ha₀, a₂ / 2, half_pos ha₂, fun p₀ t ↦ ?_⟩
  dsimp only
  set p := twoTimeScaleTraj gTilde h γ p₀ t
  set St := ‖p.1 - χStar‖ ^ 2 + ‖p.2 - zEq p.1‖ ^ 2
  set S0 := ‖p₀.1 - χStar‖ ^ 2 + ‖p₀.2 - zEq p₀.1‖ ^ 2
  have hS0_nonneg : 0 ≤ S0 := by positivity
  have hsq_le := hbound p₀ t
  have hexp_sq :
      (Real.sqrt a₀ * Real.sqrt S0 * Real.exp (-(a₂ / 2) * (t : ℝ))) ^ 2 =
        a₀ * S0 * Real.exp (-a₂ * (t : ℝ)) := by
    have hexp2 : (Real.exp (-(a₂ / 2) * (t : ℝ))) ^ 2 = Real.exp (-a₂ * (t : ℝ)) := by
      rw [sq, ← Real.exp_add]
      congr 1
      ring
    calc (Real.sqrt a₀ * Real.sqrt S0 * Real.exp (-(a₂ / 2) * (t : ℝ))) ^ 2
        = (Real.sqrt a₀) ^ 2 * (Real.sqrt S0) ^ 2 * (Real.exp (-(a₂ / 2) * (t : ℝ))) ^ 2 := by
          ring
      _ = a₀ * S0 * Real.exp (-a₂ * (t : ℝ)) := by
          rw [Real.sq_sqrt ha₀.le, Real.sq_sqrt hS0_nonneg, hexp2]
  exact Real.sqrt_le_iff.mpr ⟨by positivity, hsq_le.trans_eq hexp_sq.symm⟩

end CompositeDecay

/-! ### 4. Schur-Stable Linear Boundary-Layer Lyapunov Construction -/

section SchurFastLyapunov

open scoped Matrix.Norms.Frobenius

private lemma inner_toLp_two_eq_dotProduct {n : Type*} [Fintype n] (x y : n → ℝ) :
    ⟪WithLp.toLp 2 x, WithLp.toLp 2 y⟫_ℝ = x ⬝ᵥ y := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]

private lemma norm_toLp_two_mulVec_le {n : Type*} [Fintype n]
    (B : Matrix n n ℝ) (x : n → ℝ) :
    ‖WithLp.toLp 2 (B *ᵥ x)‖ ≤ ‖B‖ * ‖WithLp.toLp 2 x‖ := by
  have hrep : B * Matrix.replicateCol Unit x = Matrix.replicateCol Unit (B *ᵥ x) := by
    ext i u
    simp [Matrix.mulVec, dotProduct, Matrix.mul_apply]
  rw [← Matrix.frobenius_norm_replicateCol (ι := Unit) (B *ᵥ x),
    ← Matrix.frobenius_norm_replicateCol (ι := Unit) x, ← hrep]
  exact Matrix.frobenius_norm_mul B (Matrix.replicateCol Unit x)

private lemma quadForm_sub_quadForm_eq_dotProduct {n : Type*} [Fintype n]
    {P : Matrix n n ℝ} (hP : P.IsSymm) (x y : n → ℝ) :
    x ⬝ᵥ (P *ᵥ x) - y ⬝ᵥ (P *ᵥ y) = (x - y) ⬝ᵥ (P *ᵥ (x + y)) := by
  have hsymm : y ⬝ᵥ (P *ᵥ x) = x ⬝ᵥ (P *ᵥ y) := by
    nth_rw 1 [Matrix.dotProduct_mulVec, ← Matrix.transpose_transpose P, Matrix.vecMul_transpose,
      hP.eq, dotProduct_comm]
  rw [sub_dotProduct, Matrix.mulVec_add, dotProduct_add, dotProduct_add, hsymm]
  ring

/-- **Stein Lyapunov construction for Schur-stable fast linear subsystems**: given a Schur-stable
matrix `Tperp : Matrix n n ℝ` and an affine forcing `gPerp : E₁ → (n → ℝ)` with quasi-steady-state
equilibrium `(1 - Tperp) *ᵥ (zEq χ).ofLp = gPerp χ`, the Stein quadratic form
`U z := z.ofLp ⬝ᵥ (Matrix.steinSeries Tperp 1 *ᵥ z.ofLp)` defines a valid fast Lyapunov certificate
`IsFastLyapunov U (fun χ z ↦ WithLp.toLp 2 (Tperp *ᵥ z.ofLp + gPerp χ)) zEq b₁ b₂ 1 b₄`
with decrease constant `b₃ = 1`. -/
theorem exists_isFastLyapunov_of_isSchurStable
    {n E₁ : Type*} [Fintype n] [DecidableEq n]
    {Tperp : Matrix n n ℝ} (hT : Tperp.IsSchurStable)
    (gPerp : E₁ → (n → ℝ)) (zEq : E₁ → EuclideanSpace ℝ n)
    (hzEq : ∀ χ, (1 - Tperp) *ᵥ (zEq χ).ofLp = gPerp χ) :
    let U : EuclideanSpace ℝ n → ℝ :=
      fun z ↦ z.ofLp ⬝ᵥ (Matrix.steinSeries Tperp 1 *ᵥ z.ofLp)
    ∃ b₁ b₂ b₄,
      IsFastLyapunov U (fun χ z ↦ WithLp.toLp 2 (Tperp *ᵥ z.ofLp + gPerp χ)) zEq b₁ b₂ 1 b₄ := by
  intro U
  set P : Matrix n n ℝ := Matrix.steinSeries Tperp 1
  have hP_posDef : P.PosDef := hT.posDef_steinSeries Matrix.PosDef.one
  have hP_symm : P.IsSymm := hT.isSymm_steinSeries Matrix.isSymm_one
  have hP_stein : Matrix.steinLinearMap Tperp P = 1 := hT.steinLinearMap_steinSeries 1
  obtain ⟨b₁, b₂, hb₁_pos, hb₂_pos, hP_bds⟩ :=
    TauCeti.exists_uniform_quadratic_bounds
      (X := Unit) (fun _ ↦ P) continuous_const fun _ ↦ hP_posDef
  refine ⟨b₁, b₂, ‖P‖, hb₁_pos, hb₂_pos, zero_lt_one, norm_nonneg P, ?_, ?_, ?_⟩
  · intro z
    simpa [U, Matrix.toQuadraticForm'_apply] using hP_bds () z
  · intro χ z
    set w : n → ℝ := (z - zEq χ).ofLp
    have hstep_vec :
        (WithLp.toLp 2 (Tperp *ᵥ z.ofLp + gPerp χ) - zEq χ).ofLp = Tperp *ᵥ w := by
      have hg : gPerp χ = (zEq χ).ofLp - Tperp *ᵥ (zEq χ).ofLp := by
        rw [← hzEq χ, Matrix.sub_mulVec, Matrix.one_mulVec]
      simp only [WithLp.ofLp_sub, w, Matrix.mulVec_sub, hg]
      abel
    have hstein_step :
        U (WithLp.toLp 2 (Tperp *ᵥ z.ofLp + gPerp χ) - zEq χ) - U (z - zEq χ) =
          -(w ⬝ᵥ w) := by
      dsimp only [U]
      rw [hstep_vec]
      have hdiff := Matrix.dotProduct_steinLinearMap_mulVec Tperp P w
      rw [hP_stein, Matrix.one_mulVec] at hdiff
      linarith
    have hnorm_sq : ‖z - zEq χ‖ ^ 2 = w ⬝ᵥ w := by
      simpa [w, dotProduct, sq] using EuclideanSpace.real_norm_sq_eq (z - zEq χ)
    rw [hstein_step, hnorm_sq]
    ring_nf
    exact le_rfl
  · intro z z'
    have hdiff : U z - U z' = (z.ofLp - z'.ofLp) ⬝ᵥ (P *ᵥ (z.ofLp + z'.ofLp)) :=
      quadForm_sub_quadForm_eq_dotProduct hP_symm z.ofLp z'.ofLp
    have hinner :
        U z - U z' =
          ⟪z - z', WithLp.toLp 2 (P *ᵥ (z + z').ofLp)⟫_ℝ := by
      rw [hdiff, inner_toLp_two_eq_dotProduct]
      simp
    rw [hinner]
    calc |⟪z - z', WithLp.toLp 2 (P *ᵥ (z + z').ofLp)⟫_ℝ|
        ≤ ‖z - z'‖ * ‖WithLp.toLp 2 (P *ᵥ (z + z').ofLp)‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖z - z'‖ * (‖P‖ * ‖WithLp.toLp 2 (z + z').ofLp‖) := by
          gcongr
          exact norm_toLp_two_mulVec_le P (z + z').ofLp
      _ = ‖P‖ * ‖z - z'‖ * ‖z + z'‖ := by simp only [WithLp.toLp_ofLp]; ring
      _ ≤ ‖P‖ * ‖z - z'‖ * (‖z‖ + ‖z'‖) := by
          gcongr
          exact norm_add_le z z'

end SchurFastLyapunov

/-! ### 5. Non-Vacuity and Step-Size Sharpness Witnesses -/

section Witnesses

/-- Slow Lyapunov witness on `ℝ` for `W χ = χ ^ 2 / 2`, `gradW χ = χ`, and `g χ = -χ` around
`χStar = 0`. -/
theorem coupledLinearSlowLyapunov :
    IsSlowLyapunov (fun χ : ℝ ↦ χ ^ 2 / 2) id (fun χ : ℝ ↦ -χ) 0 (1 / 2) (1 / 2) 1 1 1 := by
  have hsmooth : TauCeti.HasLipschitzGrad 1 (fun χ : ℝ ↦ χ ^ 2 / 2) id := by
    convert (TauCeti.hasLipschitzGrad_half_norm_sq (E := ℝ)) using 2
    simp
  refine ⟨by norm_num, by norm_num, zero_lt_one, zero_le_one, zero_le_one, ?_, hsmooth, ?_, ?_⟩
  · intro χ
    simp only [sub_zero, Real.norm_eq_abs, sq_abs]
    constructor <;> linarith
  · intro χ
    simp only [id_eq, real_inner_self_eq_norm_sq, inner_neg_right, sub_zero, Real.norm_eq_abs,
      sq_abs]
    linarith
  · intro χ
    simp

/-- Fast boundary-layer Lyapunov witness on `ℝ` for `U z = z ^ 2`, `h χ z = z / 2 + χ`, and
quasi-steady-state manifold `zEq χ = 2 * χ`. -/
theorem coupledLinearFastLyapunov :
    IsFastLyapunov (fun z : ℝ ↦ z ^ 2) (fun χ z : ℝ ↦ z / 2 + χ) (fun χ : ℝ ↦ 2 * χ)
      1 1 (3 / 4) 1 := by
  refine ⟨zero_lt_one, zero_lt_one, by norm_num, zero_le_one, ?_, ?_, ?_⟩
  · intro z
    simp only [Real.norm_eq_abs, sq_abs, one_mul]
    exact ⟨le_rfl, le_rfl⟩
  · intro χ z
    simp only [Real.norm_eq_abs, sq_abs]
    linarith [sq_nonneg (z - 2 * χ)]
  · intro z z'
    have hdiff : z ^ 2 - z' ^ 2 = (z - z') * (z + z') := by ring
    rw [hdiff, abs_mul]
    simp only [Real.norm_eq_abs, one_mul]
    exact mul_le_mul_of_nonneg_left (abs_add_le z z') (abs_nonneg _)

/-- **Non-vacuity witness on `ℝ × ℝ`**: the coupled linear two-timescale iteration
`χ_{t+1} = χ_t + γ (-3 χ_t + z_t)`, `z_{t+1} = (1 / 2) z_t + χ_t` (with slow drift `g χ = -χ` and
quasi-steady-state manifold `zEq χ = 2 χ`) admits `γBar > 0` with global exponential decay for all
`γ ∈ Set.Ioo 0 γBar`. -/
theorem exists_stepsize_coupledLinear_twoTimeScale_exp_decay :
    ∃ γBar > 0, ∀ γ ∈ Set.Ioo 0 γBar, ∃ a₀ > 0, ∃ a₂ > 0,
      ∀ (p₀ : ℝ × ℝ) (t : ℕ),
        let p := twoTimeScaleTraj (fun χ z : ℝ ↦ -χ + (z - 2 * χ)) (fun χ z : ℝ ↦ z / 2 + χ)
          γ p₀ t
        Real.sqrt (‖p.1 - 0‖ ^ 2 + ‖p.2 - 2 * p.1‖ ^ 2) ≤
          a₀ * Real.sqrt (‖p₀.1 - 0‖ ^ 2 + ‖p₀.2 - 2 * p₀.1‖ ^ 2) *
            Real.exp (-a₂ * (t : ℝ)) := by
  refine exists_stepsize_twoTimeScale_exp_decay
    coupledLinearSlowLyapunov coupledLinearFastLyapunov
    (Lg := 1) (Lgt := 1) (Leq := 2) (by norm_num) ?_ ?_ ?_
  · intro χ χ'
    rw [Real.norm_eq_abs, Real.norm_eq_abs, neg_sub_neg, abs_sub_comm, one_mul]
  · intro χ z
    simp [Real.norm_eq_abs]
  · intro χ χ'
    rw [show (2 : ℝ) * χ - 2 * χ' = 2 * (χ - χ') by ring, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]

/-- **Schur-stable Stein + composite Lyapunov witness**: combining
`PaperLib.Optimization.exists_isFastLyapunov_of_isSchurStable` (for `Tperp = (1 / 2) • 1` on `Unit`)
with `PaperLib.Optimization.exists_stepsize_twoTimeScale_exp_decay` yields exponential convergence
for the coupled linear system on `ℝ × EuclideanSpace ℝ Unit`. -/
theorem exists_coupledSchur_twoTimeScale_exp_decay :
    let Tperp : Matrix Unit Unit ℝ := (1 / 2 : ℝ) • 1
    let gPerp : ℝ → (Unit → ℝ) := fun χ _ ↦ χ
    let zEq : ℝ → EuclideanSpace ℝ Unit := fun χ ↦ WithLp.toLp 2 (fun _ ↦ 2 * χ)
    let h : ℝ → EuclideanSpace ℝ Unit → EuclideanSpace ℝ Unit :=
      fun χ z ↦ WithLp.toLp 2 (Tperp *ᵥ z.ofLp + gPerp χ)
    let gTilde : ℝ → EuclideanSpace ℝ Unit → ℝ := fun χ z ↦ -χ + (z.ofLp () - 2 * χ)
    ∃ γBar > 0, ∀ γ ∈ Set.Ioo 0 γBar, ∃ a₀ > 0, ∃ a₂ > 0,
      ∀ (p₀ : ℝ × EuclideanSpace ℝ Unit) (t : ℕ),
        let p := twoTimeScaleTraj gTilde h γ p₀ t
        Real.sqrt (‖p.1 - 0‖ ^ 2 + ‖p.2 - zEq p.1‖ ^ 2) ≤
          a₀ * Real.sqrt (‖p₀.1 - 0‖ ^ 2 + ‖p₀.2 - zEq p₀.1‖ ^ 2) *
            Real.exp (-a₂ * (t : ℝ)) := by
  intro Tperp gPerp zEq h gTilde
  have hT : Tperp.IsSchurStable :=
    Matrix.isSchurStable_smul_one (by norm_num : |(1 / 2 : ℝ)| < 1)
  have hzEq : ∀ χ, (1 - Tperp) *ᵥ (zEq χ).ofLp = gPerp χ := by
    intro χ
    ext i
    simp [Tperp, gPerp, zEq, Matrix.sub_mulVec, Matrix.smul_mulVec]
    ring
  obtain ⟨b₁, b₂, b₄, hU⟩ := exists_isFastLyapunov_of_isSchurStable hT gPerp zEq hzEq
  refine exists_stepsize_twoTimeScale_exp_decay
    coupledLinearSlowLyapunov hU (Lg := 1) (Lgt := 1) (Leq := 2) (by norm_num) ?_ ?_ ?_
  · intro χ χ'
    rw [Real.norm_eq_abs, Real.norm_eq_abs, neg_sub_neg, abs_sub_comm, one_mul]
  · intro χ z
    have hnorm : ‖z - zEq χ‖ = |z.ofLp () - 2 * χ| := by
      rw [EuclideanSpace.norm_eq]
      simp [zEq, Real.sqrt_sq_eq_abs]
    rw [hnorm]
    simp [gTilde, Real.norm_eq_abs]
  · intro χ χ'
    have hnorm : ‖zEq χ - zEq χ'‖ = |2 * χ - 2 * χ'| := by
      rw [EuclideanSpace.norm_eq]
      simp [zEq, Real.sqrt_sq_eq_abs]
    rw [hnorm, show (2 : ℝ) * χ - 2 * χ' = 2 * (χ - χ') by ring, Real.norm_eq_abs, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]

/-- Closed-form slow coordinate `(1 - γ) ^ t * x₀` for the scalar decoupled test system
on `ℝ × ℝ`. -/
theorem twoTimeScaleTraj_scalar_fst (γ x₀ z₀ : ℝ) (t : ℕ) :
    (twoTimeScaleTraj (fun χ (_ : ℝ) ↦ -χ) (fun _ z ↦ z / 2) γ (x₀, z₀) t).1 =
      (1 - γ) ^ t * x₀ := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [twoTimeScaleTraj_succ_fst, ih]
    simp only [smul_eq_mul]
    ring

/-- **Step-size sharpness counterexample on `ℝ`**: for the slow-fast system with slow update
`χ_{t+1} = χ_t + γ (-χ_t) = (1 - γ) χ_t` (satisfying `coupledLinearSlowLyapunov` with
`c₁ = c₂ = 1`), every stepsize `γ > 2` fails to converge to the equilibrium `0`. -/
theorem twoTimeScaleTraj_stepsize_sharpness {γ : ℝ} (hγ : 2 < γ) :
    ¬ Tendsto
      (fun t : ℕ ↦
        (twoTimeScaleTraj (fun χ (_ : ℝ) ↦ -χ) (fun _ z ↦ z / 2) γ ((1 : ℝ), (0 : ℝ)) t).1)
      atTop (𝓝 0) := by
  intro htend
  let x : ℕ → ℝ := fun t ↦
    (twoTimeScaleTraj (fun χ (_ : ℝ) ↦ -χ) (fun _ z ↦ z / 2) γ ((1 : ℝ), (0 : ℝ)) t).1
  have hnorm_tend : Tendsto (fun t : ℕ ↦ ‖x t‖) atTop (𝓝 ‖(0 : ℝ)‖) := htend.norm
  rw [norm_zero] at hnorm_tend
  have hge : ∀ t : ℕ, 1 ≤ ‖x t‖ := by
    intro t
    dsimp only [x]
    rw [twoTimeScaleTraj_scalar_fst, mul_one, Real.norm_eq_abs, abs_pow]
    have habs : 1 ≤ |1 - γ| := by
      rw [abs_of_neg (by linarith)]
      linarith
    exact one_le_pow₀ habs
  have hlim_ge : (1 : ℝ) ≤ 0 := ge_of_tendsto hnorm_tend (Eventually.of_forall hge)
  linarith

end Witnesses

end PaperLib.Optimization

end
