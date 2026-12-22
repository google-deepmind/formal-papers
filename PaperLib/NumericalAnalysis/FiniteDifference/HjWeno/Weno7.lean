/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumericalAnalysis.FiniteDifference.HjWeno.Weights
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Seventh-Order Hamilton–Jacobi WENO7 Derivative Reconstruction

Seventh-order Hamilton–Jacobi WENO7 derivative reconstruction on `ℝ`, `Fin 7 → ℝ`, and
`EuclideanSpace ℝ (Fin d)` built unconditionally under standard Lean axioms on
`wenoWeights`, `wenoRecon`, `fdStencilOp`, `HasDerivOrder`, and `balsaraShuBeta`:

1. **Substencils, optimal weights, and smoothness indicators**: `hjWeno7LinearWeights`,
   `hjWeno7Substencil`, `hjWeno7Linear`, `hjWeno7LinearRight`, `hjWeno7Beta`,
   `hjWeno7Weights`, `hjWeno7Left`, `hjWeno7Right`.
2. **Smoothness indicator theory via `balsaraShuBeta`**: `hjWeno7BasisPoly`,
   `hjWeno7Beta_eq_240_mul_balsaraShuBeta`, `hjWeno7Beta_nonneg`, `hjWeno7Beta_eq_zero_iff`,
   `hjWeno7Weights_eq_linear_of_const`, constant reproduction, and shift equivariance.
3. **1D and multi-D derivative operators**: `hjWeno7DiffLeft`, `hjWeno7DiffRight`,
   `hjWeno7DerivLeft`, `hjWeno7DerivRight`, `hjWeno7LinearDerivLeft`,
   `hjWeno7LinearDerivRight`, `HasDerivOrder 4` substencils, `HasDerivOrder 7` optimal
   stencils, polynomial exactness (`natDegree ≤ 4` / `≤ 7`), $\mathcal{O}(h^7)$ consistency
   (`ContDiff ℝ 8`), and `hjWeno7PartialLeft`, `hjWeno7PartialRight`.
4. **Discontinuity witness**: weight concentration `> 99 / 100` on substencil `0` and
   separation from `hjWeno7Linear` near `(0, 0, 0, 0, 1, 1, 1)` at `ε = 1 / 100`.

## Main definitions

* `NumericalAnalysis.hjWeno7LinearWeights`, `NumericalAnalysis.hjWeno7Substencil`,
  `NumericalAnalysis.hjWeno7Linear`, `NumericalAnalysis.hjWeno7LinearRight`,
  `NumericalAnalysis.hjWeno7Beta`, `NumericalAnalysis.hjWeno7Weights`,
  `NumericalAnalysis.hjWeno7Left`, `NumericalAnalysis.hjWeno7Right`,
  `NumericalAnalysis.hjWeno7BasisPoly`: core WENO7 weights, substencils, Balsara–Shu
  smoothness indicators, reconstructions, and cubic Lagrange basis polynomials.
* `NumericalAnalysis.hjWeno7DiffLeft`, `NumericalAnalysis.hjWeno7DiffRight`,
  `NumericalAnalysis.hjWeno7DerivLeft`, `NumericalAnalysis.hjWeno7DerivRight`,
  `NumericalAnalysis.hjWeno7LinearDerivLeft`, `NumericalAnalysis.hjWeno7LinearDerivRight`,
  `NumericalAnalysis.hjWeno7SubOffs`, `NumericalAnalysis.hjWeno7SubWeights`,
  `NumericalAnalysis.hjWeno7OptOffsLeft`, `NumericalAnalysis.hjWeno7OptWeightsLeft`,
  `NumericalAnalysis.hjWeno7OptOffsRight`, `NumericalAnalysis.hjWeno7OptWeightsRight`,
  `NumericalAnalysis.hjWeno7PartialLeft`, `NumericalAnalysis.hjWeno7PartialRight`:
  1D and multi-dimensional WENO7 difference/derivative operators and finite-difference stencils.

## Main results

* `NumericalAnalysis.hjWeno7LinearWeights_pos`, `NumericalAnalysis.sum_hjWeno7LinearWeights_eq_one`,
  `NumericalAnalysis.hjWeno7Linear_eq`, `NumericalAnalysis.hjWeno7LinearRight_eq`: positivity,
  partition of unity, and explicit closed forms of the optimal linear reconstructions.
* `NumericalAnalysis.hjWeno7Beta_eq_240_mul_balsaraShuBeta`,
  `NumericalAnalysis.hjWeno7Beta_nonneg`, `NumericalAnalysis.hjWeno7Beta_eq_zero_iff`,
  `NumericalAnalysis.hjWeno7Weights_eq_linear_of_const`, `NumericalAnalysis.hjWeno7Left_const`,
  `NumericalAnalysis.hjWeno7Right_const`, `NumericalAnalysis.hjWeno7Left_add_const`:
  Balsara–Shu $L^2(-1, 0)$ representation, nonnegativity, vanishing criterion, constant
  reproduction, and shift equivariance.
* `NumericalAnalysis.hasDerivOrder_hjWeno7Sub`, `NumericalAnalysis.hasDerivOrder_hjWeno7OptLeft`,
  `NumericalAnalysis.hasDerivOrder_hjWeno7OptRight`,
  `NumericalAnalysis.hjWeno7DerivLeft_polynomial_exact`,
  `NumericalAnalysis.hjWeno7DerivRight_polynomial_exact`,
  `NumericalAnalysis.hjWeno7LinearDerivLeft_polynomial_exact`,
  `NumericalAnalysis.hjWeno7LinearDerivRight_polynomial_exact`,
  `NumericalAnalysis.hjWeno7LinearDerivLeft_sub_deriv_isBigO`,
  `NumericalAnalysis.hjWeno7LinearDerivRight_sub_deriv_isBigO`: accuracy orders `4` and `7`,
  polynomial exactness, and seventh-order consistency.
* `NumericalAnalysis.hjWeno7PartialLeft_quadratic`,
  `NumericalAnalysis.hjWeno7PartialRight_quadratic`,
  `NumericalAnalysis.hjWeno7PartialLeft_separable_polynomial`,
  `NumericalAnalysis.hjWeno7PartialRight_separable_polynomial`,
  `NumericalAnalysis.hjWeno7Weights_step_gt`, `NumericalAnalysis.hjWeno7Left_step_ne_linear`:
  multi-dimensional coordinate exactness and step-discontinuity adaptation witness.

## References

* D. S. Balsara and C.-W. Shu, *Monotonicity Preserving Weighted Essentially Non-oscillatory
  Schemes with Increasingly High Order of Accuracy*, J. Comput. Phys. **160** (2000), 405–452,
  `doi:10.1006/jcph.2000.6443`.
* G.-S. Jiang and D. Peng, *Weighted ENO Schemes for Hamilton–Jacobi Equations*, SIAM J. Sci.
  Comput. **21** (2000), 2126–2143, `doi:10.1137/s106482759732455x`.
* J. A. Sethian, *Level Set Methods and Fast Marching Methods*, Cambridge University Press, 1999.
* Yuan Liu, Jianliang Qian, *High-order WENO-based semi-implicit Newton-type fast sweeping
  methods for static Hamilton-Jacobi equations*, arXiv:2608.01304 (2026) (source licensed under
  CC0 1.0).

## Tags

WENO7, Hamilton–Jacobi equations, finite differences, Balsara–Shu smoothness indicators
-/

public section

open scoped Topology

namespace NumericalAnalysis

/-! ### 1. Substencils, Optimal Weights, Smoothness Indicators, and Nonlinear Reconstruction -/

section Weno7Core

/-- Optimal linear WENO7 weights `(1/35, 12/35, 18/35, 4/35)` for the four substencils. -/
@[expose] noncomputable def hjWeno7LinearWeights : Fin 4 → ℝ := fun k ↦
  match k with | 0 => 1 / 35 | 1 => 12 / 35 | 2 => 18 / 35 | 3 => 4 / 35

/-- Definitional expansion of `NumericalAnalysis.hjWeno7LinearWeights`. -/
theorem hjWeno7LinearWeights_def (k : Fin 4) : hjWeno7LinearWeights k =
    match k with | 0 => (1 / 35 : ℝ) | 1 => 12 / 35 | 2 => 18 / 35 | 3 => 4 / 35 := rfl

@[simp, grind =] theorem hjWeno7LinearWeights_zero : hjWeno7LinearWeights 0 = 1 / 35 := rfl

@[simp, grind =] theorem hjWeno7LinearWeights_one : hjWeno7LinearWeights 1 = 12 / 35 := rfl

@[simp, grind =] theorem hjWeno7LinearWeights_two : hjWeno7LinearWeights 2 = 18 / 35 := rfl

@[simp, grind =] theorem hjWeno7LinearWeights_three : hjWeno7LinearWeights 3 = 4 / 35 := rfl

/-- Every optimal WENO7 linear weight is strictly positive. -/
theorem hjWeno7LinearWeights_pos (k : Fin 4) : 0 < hjWeno7LinearWeights k := by
  fin_cases k <;> norm_num

/-- The four optimal WENO7 linear weights sum to `1`. -/
theorem sum_hjWeno7LinearWeights_eq_one : ∑ k : Fin 4, hjWeno7LinearWeights k = 1 := by
  rw [Fin.sum_univ_four]
  norm_num

/-- Fourth-order WENO7 substencil reconstructions from `(D_{-4}, ..., D_2)`. -/
@[expose] noncomputable def hjWeno7Substencil (D : Fin 7 → ℝ) : Fin 4 → ℝ := fun k ↦ match k with
  | 0 => -(1 / 4) * D 0 + (13 / 12) * D 1 - (23 / 12) * D 2 + (25 / 12) * D 3
  | 1 => (1 / 12) * D 1 - (5 / 12) * D 2 + (13 / 12) * D 3 + (1 / 4) * D 4
  | 2 => -(1 / 12) * D 2 + (7 / 12) * D 3 + (7 / 12) * D 4 - (1 / 12) * D 5
  | 3 => (1 / 4) * D 3 + (13 / 12) * D 4 - (5 / 12) * D 5 + (1 / 12) * D 6

@[simp, grind =] theorem hjWeno7Substencil_zero (D : Fin 7 → ℝ) : hjWeno7Substencil D 0 =
    -(1 / 4) * D 0 + (13 / 12) * D 1 - (23 / 12) * D 2 + (25 / 12) * D 3 := rfl

@[simp, grind =] theorem hjWeno7Substencil_one (D : Fin 7 → ℝ) : hjWeno7Substencil D 1 =
    (1 / 12) * D 1 - (5 / 12) * D 2 + (13 / 12) * D 3 + (1 / 4) * D 4 := rfl

@[simp, grind =] theorem hjWeno7Substencil_two (D : Fin 7 → ℝ) : hjWeno7Substencil D 2 =
    -(1 / 12) * D 2 + (7 / 12) * D 3 + (7 / 12) * D 4 - (1 / 12) * D 5 := rfl

@[simp, grind =] theorem hjWeno7Substencil_three (D : Fin 7 → ℝ) : hjWeno7Substencil D 3 =
    (1 / 4) * D 3 + (13 / 12) * D 4 - (5 / 12) * D 5 + (1 / 12) * D 6 := rfl

/-- Branchwise expansion of `NumericalAnalysis.hjWeno7Substencil`. -/
theorem hjWeno7Substencil_def (D : Fin 7 → ℝ) (k : Fin 4) : hjWeno7Substencil D k = match k with
    | 0 => hjWeno7Substencil D 0 | 1 => hjWeno7Substencil D 1
    | 2 => hjWeno7Substencil D 2 | 3 => hjWeno7Substencil D 3 := by
  fin_cases k <;> rfl

/-- Each WENO7 substencil reproduces constant difference vectors. -/
@[simp] theorem hjWeno7Substencil_const (c : ℝ) (k : Fin 4) :
    hjWeno7Substencil (fun _ ↦ c) k = c := by
  fin_cases k <;> dsimp only [hjWeno7Substencil] <;> ring

/-- Shift equivariance of each WENO7 substencil under a constant additive shift `c`. -/
@[simp] theorem hjWeno7Substencil_add_const (D : Fin 7 → ℝ) (c : ℝ) (k : Fin 4) :
    hjWeno7Substencil (fun j ↦ D j + c) k = hjWeno7Substencil D k + c := by
  fin_cases k <;> dsimp only [hjWeno7Substencil] <;> ring

/-- Optimal seventh-order linear left-biased WENO7 reconstruction. -/
@[expose] noncomputable def hjWeno7Linear (D : Fin 7 → ℝ) : ℝ :=
  ∑ k : Fin 4, hjWeno7LinearWeights k * hjWeno7Substencil D k

/-- Definitional expansion of `NumericalAnalysis.hjWeno7Linear`. -/
theorem hjWeno7Linear_def (D : Fin 7 → ℝ) :
    hjWeno7Linear D = ∑ k : Fin 4, hjWeno7LinearWeights k * hjWeno7Substencil D k := rfl

/-- Explicit closed form of `hjWeno7Linear` in terms of `D 0..D 6`. -/
theorem hjWeno7Linear_eq (D : Fin 7 → ℝ) :
    hjWeno7Linear D = -(1 / 140) * D 0 + (5 / 84) * D 1 - (101 / 420) * D 2 + (319 / 420) * D 3 +
        (107 / 210) * D 4 - (19 / 210) * D 5 + (1 / 105) * D 6 := by
  rw [hjWeno7Linear_def, Fin.sum_univ_four]
  simp only [Fin.isValue, hjWeno7LinearWeights_zero, hjWeno7LinearWeights_one,
    hjWeno7LinearWeights_two, hjWeno7LinearWeights_three, hjWeno7Substencil_zero,
    hjWeno7Substencil_one, hjWeno7Substencil_two, hjWeno7Substencil_three]
  ring

/-- Optimal seventh-order linear right-biased WENO7 reconstruction by mirror reversal of `D`. -/
@[expose] noncomputable def hjWeno7LinearRight (D : Fin 7 → ℝ) : ℝ :=
  hjWeno7Linear (fun j ↦ D ⟨6 - j.val, by omega⟩)

/-- Definitional expansion of `NumericalAnalysis.hjWeno7LinearRight`. -/
theorem hjWeno7LinearRight_def (D : Fin 7 → ℝ) :
    hjWeno7LinearRight D = hjWeno7Linear (fun j ↦ D ⟨6 - j.val, by omega⟩) := rfl

/-- Explicit closed form of `hjWeno7LinearRight`. -/
theorem hjWeno7LinearRight_eq (D : Fin 7 → ℝ) :
    hjWeno7LinearRight D = (1 / 105) * D 0 - (19 / 210) * D 1 + (107 / 210) * D 2 +
        (319 / 420) * D 3 - (101 / 420) * D 4 + (5 / 84) * D 5 - (1 / 140) * D 6 := by
  rw [hjWeno7LinearRight_def, hjWeno7Linear_eq]
  trans (-(1 / 140) * D 6 + (5 / 84) * D 5 - (101 / 420) * D 4 + (319 / 420) * D 3 +
    (107 / 210) * D 2 - (19 / 210) * D 1 + (1 / 105) * D 0)
  · rfl
  · ring

/-- Constant reproduction of `hjWeno7Linear`. -/
@[simp] theorem hjWeno7Linear_const (c : ℝ) : hjWeno7Linear (fun _ ↦ c) = c := by
  rw [hjWeno7Linear_eq]
  ring

/-- Constant reproduction of `hjWeno7LinearRight`. -/
@[simp] theorem hjWeno7LinearRight_const (c : ℝ) : hjWeno7LinearRight (fun _ ↦ c) = c := by
  rw [hjWeno7LinearRight_eq]
  ring

/-- Exact Balsara–Shu integer-scaled smoothness indicators `240 * β_k` for WENO7. -/
@[expose] def hjWeno7Beta (D : Fin 7 → ℝ) : Fin 4 → ℝ := fun k ↦ match k with
  | 0 => D 0 * (547 * D 0 - 3882 * D 1 + 4642 * D 2 - 1854 * D 3) +
      D 1 * (7043 * D 1 - 17246 * D 2 + 7042 * D 3) + D 2 * (11003 * D 2 - 9402 * D 3) +
      2107 * D 3 ^ 2
  | 1 => D 1 * (267 * D 1 - 1642 * D 2 + 1602 * D 3 - 494 * D 4) +
      D 2 * (2843 * D 2 - 5966 * D 3 + 1922 * D 4) + D 3 * (3443 * D 3 - 2522 * D 4) +
      547 * D 4 ^ 2
  | 2 => D 2 * (547 * D 2 - 2522 * D 3 + 1922 * D 4 - 494 * D 5) +
      D 3 * (3443 * D 3 - 5966 * D 4 + 1602 * D 5) + D 4 * (2843 * D 4 - 1642 * D 5) +
      267 * D 5 ^ 2
  | 3 => D 3 * (2107 * D 3 - 9402 * D 4 + 7042 * D 5 - 1854 * D 6) +
      D 4 * (11003 * D 4 - 17246 * D 5 + 4642 * D 6) + D 5 * (7043 * D 5 - 3882 * D 6) +
      547 * D 6 ^ 2

@[simp, grind =] theorem hjWeno7Beta_zero (D : Fin 7 → ℝ) : hjWeno7Beta D 0 =
    D 0 * (547 * D 0 - 3882 * D 1 + 4642 * D 2 - 1854 * D 3) +
      D 1 * (7043 * D 1 - 17246 * D 2 + 7042 * D 3) + D 2 * (11003 * D 2 - 9402 * D 3) +
      2107 * D 3 ^ 2 := rfl

@[simp, grind =] theorem hjWeno7Beta_one (D : Fin 7 → ℝ) : hjWeno7Beta D 1 =
    D 1 * (267 * D 1 - 1642 * D 2 + 1602 * D 3 - 494 * D 4) +
      D 2 * (2843 * D 2 - 5966 * D 3 + 1922 * D 4) + D 3 * (3443 * D 3 - 2522 * D 4) +
      547 * D 4 ^ 2 := rfl

@[simp, grind =] theorem hjWeno7Beta_two (D : Fin 7 → ℝ) : hjWeno7Beta D 2 =
    D 2 * (547 * D 2 - 2522 * D 3 + 1922 * D 4 - 494 * D 5) +
      D 3 * (3443 * D 3 - 5966 * D 4 + 1602 * D 5) + D 4 * (2843 * D 4 - 1642 * D 5) +
      267 * D 5 ^ 2 := rfl

@[simp, grind =] theorem hjWeno7Beta_three (D : Fin 7 → ℝ) : hjWeno7Beta D 3 =
    D 3 * (2107 * D 3 - 9402 * D 4 + 7042 * D 5 - 1854 * D 6) +
      D 4 * (11003 * D 4 - 17246 * D 5 + 4642 * D 6) + D 5 * (7043 * D 5 - 3882 * D 6) +
      547 * D 6 ^ 2 := rfl

/-- Branchwise expansion of `NumericalAnalysis.hjWeno7Beta`. -/
theorem hjWeno7Beta_def (D : Fin 7 → ℝ) (k : Fin 4) : hjWeno7Beta D k = match k with
    | 0 => hjWeno7Beta D 0 | 1 => hjWeno7Beta D 1
    | 2 => hjWeno7Beta D 2 | 3 => hjWeno7Beta D 3 := by
  fin_cases k <;> rfl

/-- Constant-shift invariance of `hjWeno7Beta`. -/
@[simp] theorem hjWeno7Beta_add_const (D : Fin 7 → ℝ) (c : ℝ) (k : Fin 4) :
    hjWeno7Beta (fun j ↦ D j + c) k = hjWeno7Beta D k := by
  fin_cases k <;> dsimp only [hjWeno7Beta] <;> ring

/-- Vanishing of `hjWeno7Beta` on constant difference vectors. -/
@[simp] theorem hjWeno7Beta_const (c : ℝ) (k : Fin 4) : hjWeno7Beta (fun _ ↦ c) k = 0 := by
  fin_cases k <;> dsimp only [hjWeno7Beta] <;> ring

/-- Normalized nonlinear WENO7 weights `ω_k` (`k : Fin 4`) via `wenoWeights`. -/
@[expose] noncomputable def hjWeno7Weights (ε : ℝ) (D : Fin 7 → ℝ) : Fin 4 → ℝ :=
  wenoWeights ε hjWeno7LinearWeights (hjWeno7Beta D)

/-- Definitional expansion of `NumericalAnalysis.hjWeno7Weights`. -/
theorem hjWeno7Weights_def (ε : ℝ) (D : Fin 7 → ℝ) :
    hjWeno7Weights ε D = wenoWeights ε hjWeno7LinearWeights (hjWeno7Beta D) := rfl

/-- Left-biased (`∂⁻`) nonlinear HJ-WENO7 reconstruction from divided differences `D`. -/
@[expose] noncomputable def hjWeno7Left (ε : ℝ) (D : Fin 7 → ℝ) : ℝ :=
  wenoRecon ε hjWeno7LinearWeights (hjWeno7Beta D) (hjWeno7Substencil D)

/-- Definitional expansion of `NumericalAnalysis.hjWeno7Left`. -/
theorem hjWeno7Left_def (ε : ℝ) (D : Fin 7 → ℝ) :
    hjWeno7Left ε D = wenoRecon ε hjWeno7LinearWeights (hjWeno7Beta D) (hjWeno7Substencil D) := rfl

/-- Right-biased (`∂⁺`) nonlinear HJ-WENO7 reconstruction by mirror reversal of `D`. -/
@[expose] noncomputable def hjWeno7Right (ε : ℝ) (D : Fin 7 → ℝ) : ℝ :=
  hjWeno7Left ε (fun j ↦ D ⟨6 - j.val, by omega⟩)

/-- Definitional expansion of `NumericalAnalysis.hjWeno7Right`. -/
theorem hjWeno7Right_def (ε : ℝ) (D : Fin 7 → ℝ) :
    hjWeno7Right ε D = hjWeno7Left ε (fun j ↦ D ⟨6 - j.val, by omega⟩) := rfl

/-- Constant-shift invariance of `hjWeno7Weights`. -/
@[simp] theorem hjWeno7Weights_add_const (ε : ℝ) (D : Fin 7 → ℝ) (c : ℝ) (k : Fin 4) :
    hjWeno7Weights ε (fun j ↦ D j + c) k = hjWeno7Weights ε D k := by
  simp only [hjWeno7Weights_def, wenoWeights_apply, hjWeno7Beta_add_const]

end Weno7Core

/-! ### 2. Smoothness Indicator Theorems via `balsaraShuBeta` -/

section BalsaraShuBridge

open Polynomial (C X)

/-- Balsara–Shu cubic basis polynomials `q_{k,u}(x)` on `[-1, 0]` for the four WENO7 substencils.
-/
@[expose] noncomputable def hjWeno7BasisPoly (k u : Fin 4) : Polynomial ℝ := match k, u with
  | 0, 0 => C (-1 / 4) + C (-11 / 12) * X + C (-3 / 4) * X ^ 2 + C (-1 / 6) * X ^ 3
  | 0, 1 => C (13 / 12) + C (15 / 4) * X + C (11 / 4) * X ^ 2 + C (1 / 2) * X ^ 3
  | 0, 2 => C (-23 / 12) + C (-23 / 4) * X + C (-13 / 4) * X ^ 2 + C (-1 / 2) * X ^ 3
  | 0, 3 => C (25 / 12) + C (35 / 12) * X + C (5 / 4) * X ^ 2 + C (1 / 6) * X ^ 3
  | 1, 0 => C (1 / 12) + C (1 / 12) * X + C (-1 / 4) * X ^ 2 + C (-1 / 6) * X ^ 3
  | 1, 1 => C (-5 / 12) + C (-1 / 4) * X + C (5 / 4) * X ^ 2 + C (1 / 2) * X ^ 3
  | 1, 2 => C (13 / 12) + C (-3 / 4) * X + C (-7 / 4) * X ^ 2 + C (-1 / 2) * X ^ 3
  | 1, 3 => C (1 / 4) + C (11 / 12) * X + C (3 / 4) * X ^ 2 + C (1 / 6) * X ^ 3
  | 2, 0 => C (-1 / 12) + C (1 / 12) * X + C (1 / 4) * X ^ 2 + C (-1 / 6) * X ^ 3
  | 2, 1 => C (7 / 12) + C (-5 / 4) * X + C (-1 / 4) * X ^ 2 + C (1 / 2) * X ^ 3
  | 2, 2 => C (7 / 12) + C (5 / 4) * X + C (-1 / 4) * X ^ 2 + C (-1 / 2) * X ^ 3
  | 2, 3 => C (-1 / 12) + C (-1 / 12) * X + C (1 / 4) * X ^ 2 + C (1 / 6) * X ^ 3
  | 3, 0 => C (1 / 4) + C (-11 / 12) * X + C (3 / 4) * X ^ 2 + C (-1 / 6) * X ^ 3
  | 3, 1 => C (13 / 12) + C (3 / 4) * X + C (-7 / 4) * X ^ 2 + C (1 / 2) * X ^ 3
  | 3, 2 => C (-5 / 12) + C (1 / 4) * X + C (5 / 4) * X ^ 2 + C (-1 / 2) * X ^ 3
  | 3, 3 => C (1 / 12) + C (-1 / 12) * X + C (-1 / 4) * X ^ 2 + C (1 / 6) * X ^ 3

private noncomputable def cubicPoly (a₀ a₁ a₂ a₃ : ℝ) : Polynomial ℝ :=
  C a₀ + C a₁ * X + C a₂ * X ^ 2 + C a₃ * X ^ 3

private lemma derivative_iterate_linear_comb_fin {r : ℕ} (q : Fin r → Polynomial ℝ)
    (c : Fin r → ℝ) : ∀ l : ℕ, Polynomial.derivative^[l] (∑ u : Fin r, c u • q u) =
      ∑ u : Fin r, c u • Polynomial.derivative^[l] (q u)
  | 0 => rfl
  | l + 1 => by
      rw [Function.iterate_succ_apply', derivative_iterate_linear_comb_fin q c l, map_sum]
      exact Finset.sum_congr rfl fun u _ ↦ by
        rw [Polynomial.derivative_smul, Function.iterate_succ_apply']

private lemma cubicPoly_deriv1 (a₀ a₁ a₂ a₃ : ℝ) :
    Polynomial.derivative (cubicPoly a₀ a₁ a₂ a₃) = C a₁ + C (2 * a₂) * X + C (3 * a₃) * X ^ 2 := by
  simp only [cubicPoly, Polynomial.derivative_add, Polynomial.derivative_C,
    Polynomial.derivative_mul, Polynomial.derivative_X, mul_one, zero_mul,
    Polynomial.derivative_pow, Nat.cast_ofNat]
  simp only [map_mul, Polynomial.C_ofNat]
  ring

private lemma cubicPoly_deriv1_eval_zero (a₀ a₁ a₂ : ℝ) :
    (Polynomial.derivative (cubicPoly a₀ a₁ a₂ 0)).eval 0 = a₁ := by
  rw [cubicPoly_deriv1]
  simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul,
    Polynomial.eval_X, Polynomial.eval_pow, mul_zero, zero_pow (by decide : 2 ≠ 0), add_zero]

private lemma cubicPoly_deriv2 (a₀ a₁ a₂ a₃ : ℝ) :
    Polynomial.derivative^[2] (cubicPoly a₀ a₁ a₂ a₃) = C (2 * a₂) + C (6 * a₃) * X := by
  rw [Function.iterate_succ_apply', Function.iterate_one, cubicPoly_deriv1]
  simp only [Polynomial.derivative_add, Polynomial.derivative_C, Polynomial.derivative_mul,
    Polynomial.derivative_X, mul_one, zero_mul, Polynomial.derivative_pow, Nat.cast_ofNat]
  simp only [map_mul, Polynomial.C_ofNat]
  ring

private lemma cubicPoly_deriv3 (a₀ a₁ a₂ a₃ : ℝ) :
    Polynomial.derivative^[3] (cubicPoly a₀ a₁ a₂ a₃) = C (6 * a₃) := by
  rw [Function.iterate_succ_apply', cubicPoly_deriv2]
  simp

private lemma integral_quad_sq (a b c : ℝ) :
    ∫ x in (-1 : ℝ)..0, (a + b * x + c * x ^ 2) ^ 2 =
      a ^ 2 - a * b + (b ^ 2 + 2 * a * c) / 3 - b * c / 2 + c ^ 2 / 5 := by
  let P : Polynomial ℝ := C a + C b * X + C c * X ^ 2
  have hP1 : (C a + C b * X).natDegree ≤ 2 :=
    (Polynomial.natDegree_add_le _ _).trans (max_le (by simp)
      ((by simpa using Polynomial.natDegree_C_mul_X_pow_le b 1 : (C b * X).natDegree ≤ 1).trans
        (by decide)))
  have hP : P.natDegree ≤ 2 :=
    (Polynomial.natDegree_add_le _ _).trans (max_le hP1 (Polynomial.natDegree_C_mul_X_pow_le c 2))
  have hdeg : (P * P).natDegree ≤ 4 := Polynomial.natDegree_mul_le.trans (by omega)
  have heval : ∀ x : ℝ, (a + b * x + c * x ^ 2) ^ 2 = P.eval x * P.eval x := fun x ↦ by
    simp [P, sq]
  simp_rw [heval, integral_polynomial_eval_mul_eval]
  have hpad : ∑ k ∈ Finset.range ((P * P).natDegree + 1),
        (P * P).coeff k * (-1 : ℝ) ^ k / (k + 1 : ℝ) =
      ∑ k ∈ Finset.range 5, (P * P).coeff k * (-1 : ℝ) ^ k / (k + 1 : ℝ) := by
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hdeg)) fun k _ hk ↦ ?_
    rw [Finset.mem_range, not_lt] at hk
    simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : (P * P).natDegree < k)]
  have hmul : P * P = C (a ^ 2) + C (2 * a * b) * X + C (b ^ 2 + 2 * a * c) * X ^ 2 +
      C (2 * b * c) * X ^ 3 + C (c ^ 2) * X ^ 4 := by
    simp only [P, map_add, map_mul, map_pow, Polynomial.C_ofNat]
    ring
  rw [hpad, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one]
  simp only [hmul, Polynomial.coeff_add, Polynomial.coeff_C_zero, Polynomial.coeff_mul_X,
    Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_C_succ,
    Polynomial.coeff_X_zero]
  norm_num
  ring

private lemma cubicPoly_integral_deriv_sq (c₀ c₁ c₂ c₃ : ℝ) :
    ∑ l ∈ Finset.Ico 1 4,
      ∫ x in (-1 : ℝ)..0, ((Polynomial.derivative^[l] (cubicPoly c₀ c₁ c₂ c₃)).eval x) ^ 2 =
        c₁ ^ 2 - 2 * c₁ * c₂ + 2 * c₁ * c₃ + (16 / 3) * c₂ ^ 2 -
          15 * c₂ * c₃ + (249 / 5) * c₃ ^ 2 := by
  rw [show (Finset.Ico 1 4 : Finset ℕ) = {1, 2, 3} by decide, Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton, Function.iterate_one, cubicPoly_deriv1,
    cubicPoly_deriv2, cubicPoly_deriv3]
  have hev1 : ∀ x : ℝ, ((C c₁ + C (2 * c₂) * X + C (3 * c₃) * X ^ 2).eval x) ^ 2 =
      (c₁ + 2 * c₂ * x + 3 * c₃ * x ^ 2) ^ 2 := fun x ↦ by
    simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_pow]
  have hev2 : ∀ x : ℝ, ((C (2 * c₂) + C (6 * c₃) * X).eval x) ^ 2 =
      (2 * c₂ + 6 * c₃ * x + 0 * x ^ 2) ^ 2 := fun x ↦ by
    simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X,
      zero_mul, add_zero]
  have hev3 : ∀ x : ℝ, ((C (6 * c₃)).eval x) ^ 2 = (6 * c₃ + 0 * x + 0 * x ^ 2) ^ 2 := fun x ↦ by
    simp only [Polynomial.eval_C, zero_mul, add_zero]
  simp_rw [hev1, hev2, hev3, integral_quad_sq]
  ring

private noncomputable def basisComboC0 (k : Fin 4) (c : Fin 4 → ℝ) : ℝ := match k with
  | 0 => -(1 / 4) * c 0 + (13 / 12) * c 1 - (23 / 12) * c 2 + (25 / 12) * c 3
  | 1 => (1 / 12) * c 0 - (5 / 12) * c 1 + (13 / 12) * c 2 + (1 / 4) * c 3
  | 2 => -(1 / 12) * c 0 + (7 / 12) * c 1 + (7 / 12) * c 2 - (1 / 12) * c 3
  | 3 => (1 / 4) * c 0 + (13 / 12) * c 1 - (5 / 12) * c 2 + (1 / 12) * c 3

private noncomputable def basisComboC1 (k : Fin 4) (c : Fin 4 → ℝ) : ℝ := match k with
  | 0 => -(11 / 12) * c 0 + (15 / 4) * c 1 - (23 / 4) * c 2 + (35 / 12) * c 3
  | 1 => (1 / 12) * c 0 - (1 / 4) * c 1 - (3 / 4) * c 2 + (11 / 12) * c 3
  | 2 => (1 / 12) * c 0 - (5 / 4) * c 1 + (5 / 4) * c 2 - (1 / 12) * c 3
  | 3 => -(11 / 12) * c 0 + (3 / 4) * c 1 + (1 / 4) * c 2 - (1 / 12) * c 3

private noncomputable def basisComboC2 (k : Fin 4) (c : Fin 4 → ℝ) : ℝ := match k with
  | 0 => -(3 / 4) * c 0 + (11 / 4) * c 1 - (13 / 4) * c 2 + (5 / 4) * c 3
  | 1 => -(1 / 4) * c 0 + (5 / 4) * c 1 - (7 / 4) * c 2 + (3 / 4) * c 3
  | 2 => (1 / 4) * c 0 - (1 / 4) * c 1 - (1 / 4) * c 2 + (1 / 4) * c 3
  | 3 => (3 / 4) * c 0 - (7 / 4) * c 1 + (5 / 4) * c 2 - (1 / 4) * c 3

private noncomputable def basisComboC3 (c : Fin 4 → ℝ) : ℝ :=
  -(1 / 6) * c 0 + (1 / 2) * c 1 - (1 / 2) * c 2 + (1 / 6) * c 3

private lemma sum_smul_hjWeno7BasisPoly (k : Fin 4) (c : Fin 4 → ℝ) :
    ∑ u : Fin 4, c u • hjWeno7BasisPoly k u =
      cubicPoly (basisComboC0 k c) (basisComboC1 k c) (basisComboC2 k c) (basisComboC3 c) := by
  fin_cases k <;>
    · dsimp only
      rw [Fin.sum_univ_four]
      simp only [Fin.isValue, hjWeno7BasisPoly, cubicPoly, Polynomial.smul_eq_C_mul,
        basisComboC0, basisComboC1, basisComboC2, basisComboC3, neg_div, map_add, map_sub,
        map_neg, map_mul]
      ring

/-- Exact identity equating `hjWeno7Beta D k` to `240 * balsaraShuBeta (hjWeno7BasisPoly k) ...`.
-/
theorem hjWeno7Beta_eq_240_mul_balsaraShuBeta (D : Fin 7 → ℝ) (k : Fin 4) :
    hjWeno7Beta D k =
      240 * balsaraShuBeta (hjWeno7BasisPoly k) (fun u ↦ D ⟨k.val + u.val, by omega⟩) := by
  let c : Fin 4 → ℝ := fun u ↦ D ⟨k.val + u.val, by omega⟩
  have hb : balsaraShuBeta (hjWeno7BasisPoly k) c = ∑ l ∈ Finset.Ico 1 4, ∫ x in (-1 : ℝ)..0,
      ((Polynomial.derivative^[l] (cubicPoly (basisComboC0 k c) (basisComboC1 k c)
        (basisComboC2 k c) (basisComboC3 c))).eval x) ^ 2 := by
    rw [balsaraShuBeta_def]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp_rw [← derivative_iterate_linear_comb_fin, sum_smul_hjWeno7BasisPoly]
  rw [hb, cubicPoly_integral_deriv_sq]
  fin_cases k
  · rw [show ((fun i : Fin 4 ↦ i) ⟨0, by decide⟩) = 0 from rfl, hjWeno7Beta_zero]
    dsimp only [basisComboC1, basisComboC2, basisComboC3]
    rw [show c 0 = D 0 from rfl, show c 1 = D 1 from rfl, show c 2 = D 2 from rfl,
      show c 3 = D 3 from rfl]
    ring
  · rw [show ((fun i : Fin 4 ↦ i) ⟨1, by decide⟩) = 1 from rfl, hjWeno7Beta_one]
    dsimp only [basisComboC1, basisComboC2, basisComboC3]
    rw [show c 0 = D 1 from rfl, show c 1 = D 2 from rfl, show c 2 = D 3 from rfl,
      show c 3 = D 4 from rfl]
    ring
  · rw [show ((fun i : Fin 4 ↦ i) ⟨2, by decide⟩) = 2 from rfl, hjWeno7Beta_two]
    dsimp only [basisComboC1, basisComboC2, basisComboC3]
    rw [show c 0 = D 2 from rfl, show c 1 = D 3 from rfl, show c 2 = D 4 from rfl,
      show c 3 = D 5 from rfl]
    ring
  · rw [show ((fun i : Fin 4 ↦ i) ⟨3, by decide⟩) = 3 from rfl, hjWeno7Beta_three]
    dsimp only [basisComboC1, basisComboC2, basisComboC3]
    rw [show c 0 = D 3 from rfl, show c 1 = D 4 from rfl, show c 2 = D 5 from rfl,
      show c 3 = D 6 from rfl]
    ring

/-- Unconditional nonnegativity of `hjWeno7Beta D k` for every `D : Fin 7 → ℝ` and `k : Fin 4`. -/
theorem hjWeno7Beta_nonneg (D : Fin 7 → ℝ) (k : Fin 4) : 0 ≤ hjWeno7Beta D k := by
  rw [hjWeno7Beta_eq_240_mul_balsaraShuBeta]
  exact mul_nonneg (by norm_num) (balsaraShuBeta_nonneg _ _)

/-- Exact vanishing characterization of `hjWeno7Beta D k`. -/
theorem hjWeno7Beta_eq_zero_iff (D : Fin 7 → ℝ) (k : Fin 4) :
    hjWeno7Beta D k = 0 ↔ D ⟨k.val, by omega⟩ = D ⟨k.val + 1, by omega⟩ ∧
        D ⟨k.val + 1, by omega⟩ = D ⟨k.val + 2, by omega⟩ ∧
        D ⟨k.val + 2, by omega⟩ = D ⟨k.val + 3, by omega⟩ := by
  set c : Fin 4 → ℝ := fun u ↦ D ⟨k.val + u.val, by omega⟩
  change hjWeno7Beta D k = 0 ↔ c 0 = c 1 ∧ c 1 = c 2 ∧ c 2 = c 3
  rw [hjWeno7Beta_eq_240_mul_balsaraShuBeta, mul_eq_zero,
    or_iff_right (by norm_num : (240 : ℝ) ≠ 0), balsaraShuBeta_eq_zero_iff (by omega : 2 ≤ 4),
    sum_smul_hjWeno7BasisPoly, cubicPoly_deriv1]
  have hderiv : (C (basisComboC1 k c) + C (2 * basisComboC2 k c) * X +
      C (3 * basisComboC3 c) * X ^ 2 = 0) ↔
      (basisComboC1 k c = 0 ∧ basisComboC2 k c = 0 ∧ basisComboC3 c = 0) := by
    refine ⟨fun h ↦ ?_, fun ⟨h1, h2, h3⟩ ↦ by simp [h1, h2, h3]⟩
    have hc0 := congrArg (fun P : Polynomial ℝ ↦ P.coeff 0) h
    have hc1 := congrArg (fun P : Polynomial ℝ ↦ P.coeff 1) h
    have hc2 := congrArg (fun P : Polynomial ℝ ↦ P.coeff 2) h
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_zero, Polynomial.coeff_mul_X,
      Polynomial.coeff_X_pow, Polynomial.coeff_C_mul, Polynomial.coeff_zero,
      Polynomial.coeff_X_zero, mul_zero, add_zero, Polynomial.coeff_C_succ] at hc0 hc1 hc2
    simp only [zero_add] at hc0 hc1 hc2
    norm_num at hc0 hc1 hc2
    exact ⟨hc0, by linarith, by linarith⟩
  rw [hderiv]
  fin_cases k <;>
    · dsimp only [basisComboC1, basisComboC2, basisComboC3]
      exact ⟨fun h ↦ ⟨by linarith, by linarith, by linarith⟩,
        fun h ↦ ⟨by linarith, by linarith, by linarith⟩⟩

/-- For `0 < ε`, every normalized WENO7 weight is strictly positive. -/
theorem hjWeno7Weights_pos {ε : ℝ} (hε : 0 < ε) (D : Fin 7 → ℝ) (k : Fin 4) :
    0 < hjWeno7Weights ε D k :=
  wenoWeights_pos hε hjWeno7LinearWeights_pos (hjWeno7Beta_nonneg D) k

/-- For `0 < ε`, every normalized WENO7 weight is nonnegative. -/
theorem hjWeno7Weights_nonneg {ε : ℝ} (hε : 0 < ε) (D : Fin 7 → ℝ) (k : Fin 4) :
    0 ≤ hjWeno7Weights ε D k := (hjWeno7Weights_pos hε D k).le

/-- Partition of unity for WENO7 weights when `0 < ε`. -/
theorem sum_hjWeno7Weights_eq_one {ε : ℝ} (hε : 0 < ε) (D : Fin 7 → ℝ) :
    ∑ k : Fin 4, hjWeno7Weights ε D k = 1 :=
  sum_wenoWeights_eq_one (by omega) hε hjWeno7LinearWeights_pos (hjWeno7Beta_nonneg D)

/-- For `0 < ε`, every normalized WENO7 weight lies strictly below `1`. -/
theorem hjWeno7Weights_lt_one {ε : ℝ} (hε : 0 < ε) (D : Fin 7 → ℝ) (k : Fin 4) :
    hjWeno7Weights ε D k < 1 :=
  wenoWeights_lt_one (by omega) hε hjWeno7LinearWeights_pos (hjWeno7Beta_nonneg D) k

/-- For `0 < ε`, every normalized WENO7 weight lies in `Set.Ioo 0 1`. -/
theorem hjWeno7Weights_mem_Ioo {ε : ℝ} (hε : 0 < ε) (D : Fin 7 → ℝ) (k : Fin 4) :
    hjWeno7Weights ε D k ∈ Set.Ioo 0 1 :=
  ⟨hjWeno7Weights_pos hε D k, hjWeno7Weights_lt_one hε D k⟩

/-- Recovery of the optimal linear weights on any constant difference vector for `0 < ε`. -/
@[simp] theorem hjWeno7Weights_eq_linear_of_const {ε : ℝ} (hε : 0 < ε) (c : ℝ) (k : Fin 4) :
    hjWeno7Weights ε (fun _ ↦ c) k = hjWeno7LinearWeights k :=
  wenoWeights_eq_of_beta_zero hε sum_hjWeno7LinearWeights_eq_one (hjWeno7Beta_const c) k

/-- Constant reproduction of `hjWeno7Left` for `0 < ε`. -/
@[simp] theorem hjWeno7Left_const {ε : ℝ} (hε : 0 < ε) (c : ℝ) :
    hjWeno7Left ε (fun _ ↦ c) = c := by
  rw [hjWeno7Left_def, show hjWeno7Substencil (fun _ ↦ c) = fun _ ↦ c from
    funext (hjWeno7Substencil_const c)]
  exact wenoRecon_const (by omega) hε hjWeno7LinearWeights_pos
    (fun k ↦ (hjWeno7Beta_const c k).ge) c

/-- Constant reproduction of `hjWeno7Right` for `0 < ε`. -/
@[simp] theorem hjWeno7Right_const {ε : ℝ} (hε : 0 < ε) (c : ℝ) :
    hjWeno7Right ε (fun _ ↦ c) = c := by
  rw [hjWeno7Right_def]
  exact hjWeno7Left_const hε c

/-- Shift equivariance of `hjWeno7Left` under constant additive shift `c` for `0 < ε`. -/
@[simp] theorem hjWeno7Left_add_const {ε : ℝ} (hε : 0 < ε) (D : Fin 7 → ℝ) (c : ℝ) :
    hjWeno7Left ε (fun j ↦ D j + c) = hjWeno7Left ε D + c := by
  rw [hjWeno7Left_def, hjWeno7Left_def, show hjWeno7Substencil (fun j ↦ D j + c) =
      fun k ↦ hjWeno7Substencil D k + c from funext (hjWeno7Substencil_add_const D c),
    show hjWeno7Beta (fun j ↦ D j + c) = hjWeno7Beta D from funext (hjWeno7Beta_add_const D c)]
  exact wenoRecon_add_const (by omega) hε hjWeno7LinearWeights_pos (hjWeno7Beta_nonneg D)
    (hjWeno7Substencil D) c

/-- Shift equivariance of `hjWeno7Right` under constant additive shift `c` for `0 < ε`. -/
@[simp] theorem hjWeno7Right_add_const {ε : ℝ} (hε : 0 < ε) (D : Fin 7 → ℝ) (c : ℝ) :
    hjWeno7Right ε (fun j ↦ D j + c) = hjWeno7Right ε D + c :=
  hjWeno7Left_add_const hε (fun j ↦ D ⟨6 - j.val, by omega⟩) c

end BalsaraShuBridge

/-! ### 3. 1D and Multi-D Derivative Operators and Accuracy -/

section DerivativeOperators

/-- Left-biased 7-difference vector `(D_{-4}, ..., D_2)` of `u` at `x` with spacing `h`. -/
@[expose] noncomputable def hjWeno7DiffLeft (h : ℝ) (u : ℝ → ℝ) (x : ℝ) : Fin 7 → ℝ :=
  fun j ↦ (u (x + ((j.val : ℝ) - 3) * h) - u (x + ((j.val : ℝ) - 4) * h)) / h

/-- Right-biased 7-difference vector `(D_{-3}, ..., D_3)` of `u` at `x` with spacing `h`. -/
@[expose] noncomputable def hjWeno7DiffRight (h : ℝ) (u : ℝ → ℝ) (x : ℝ) : Fin 7 → ℝ :=
  fun j ↦ (u (x + ((j.val : ℝ) - 2) * h) - u (x + ((j.val : ℝ) - 3) * h)) / h

/-- Definitional expansion of `NumericalAnalysis.hjWeno7DiffLeft`. -/
theorem hjWeno7DiffLeft_def (h : ℝ) (u : ℝ → ℝ) (x : ℝ) : hjWeno7DiffLeft h u x =
    fun j ↦ (u (x + ((j.val : ℝ) - 3) * h) - u (x + ((j.val : ℝ) - 4) * h)) / h := rfl

/-- Definitional expansion of `NumericalAnalysis.hjWeno7DiffRight`. -/
theorem hjWeno7DiffRight_def (h : ℝ) (u : ℝ → ℝ) (x : ℝ) : hjWeno7DiffRight h u x =
    fun j ↦ (u (x + ((j.val : ℝ) - 2) * h) - u (x + ((j.val : ℝ) - 3) * h)) / h := rfl

/-- 1D left-biased (`∂⁻`) HJ-WENO7 derivative operator at spacing `h`. -/
@[expose] noncomputable def hjWeno7DerivLeft (ε h : ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  hjWeno7Left ε (hjWeno7DiffLeft h u x)

/-- 1D right-biased (`∂⁺`) HJ-WENO7 derivative operator at spacing `h`. -/
@[expose] noncomputable def hjWeno7DerivRight (ε h : ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  hjWeno7Right ε (hjWeno7DiffRight h u x)

/-- 1D optimal linear left-biased WENO7 derivative operator at spacing `h`. -/
@[expose] noncomputable def hjWeno7LinearDerivLeft (h : ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  hjWeno7Linear (hjWeno7DiffLeft h u x)

/-- 1D optimal linear right-biased WENO7 derivative operator at spacing `h`. -/
@[expose] noncomputable def hjWeno7LinearDerivRight (h : ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  hjWeno7LinearRight (hjWeno7DiffRight h u x)

/-- Definitional expansion of `NumericalAnalysis.hjWeno7DerivLeft`. -/
theorem hjWeno7DerivLeft_def (ε h : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    hjWeno7DerivLeft ε h u x = hjWeno7Left ε (hjWeno7DiffLeft h u x) := rfl

/-- Definitional expansion of `NumericalAnalysis.hjWeno7DerivRight`. -/
theorem hjWeno7DerivRight_def (ε h : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    hjWeno7DerivRight ε h u x = hjWeno7Right ε (hjWeno7DiffRight h u x) := rfl

/-- Definitional expansion of `NumericalAnalysis.hjWeno7LinearDerivLeft`. -/
theorem hjWeno7LinearDerivLeft_def (h : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    hjWeno7LinearDerivLeft h u x = hjWeno7Linear (hjWeno7DiffLeft h u x) := rfl

/-- Definitional expansion of `NumericalAnalysis.hjWeno7LinearDerivRight`. -/
theorem hjWeno7LinearDerivRight_def (h : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    hjWeno7LinearDerivRight h u x = hjWeno7LinearRight (hjWeno7DiffRight h u x) := rfl

private lemma hjWeno7DiffRight_rev_eq (h : ℝ) (u : ℝ → ℝ) (x : ℝ) (j : Fin 7) :
    hjWeno7DiffRight h u x ⟨6 - j.val, by omega⟩ =
      hjWeno7DiffLeft h (fun t ↦ -u (2 * x - t)) x j := by
  have hjle : j.val ≤ 6 := by omega
  simp only [hjWeno7DiffRight_def, hjWeno7DiffLeft_def, Nat.cast_sub hjle, Nat.cast_ofNat]
  congr 1
  rw [show 2 * x - (x + ((j.val : ℝ) - 3) * h) = x + (6 - (j.val : ℝ) - 3) * h by ring,
    show 2 * x - (x + ((j.val : ℝ) - 4) * h) = x + (6 - (j.val : ℝ) - 2) * h by ring]
  ring

/-- Mirror identity expressing `hjWeno7DerivRight` via `hjWeno7DerivLeft` on `t ↦ -u (2 * x - t)`.
-/
theorem hjWeno7DerivRight_eq_left_reflect (ε h : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    hjWeno7DerivRight ε h u x = hjWeno7DerivLeft ε h (fun t ↦ -u (2 * x - t)) x := by
  rw [hjWeno7DerivRight_def, hjWeno7Right_def, hjWeno7DerivLeft_def]
  congr 1
  exact funext (hjWeno7DiffRight_rev_eq h u x)

private lemma hjWeno7DiffLeft_const (h c x : ℝ) : hjWeno7DiffLeft h (fun _ ↦ c) x = 0 :=
  funext fun _ ↦ by simp [hjWeno7DiffLeft_def]

/-- Constant exactness of `hjWeno7DerivLeft` for `0 < ε`. -/
@[simp] theorem hjWeno7DerivLeft_const {ε : ℝ} (hε : 0 < ε) (h c x : ℝ) :
    hjWeno7DerivLeft ε h (fun _ ↦ c) x = 0 := by
  rw [hjWeno7DerivLeft_def, hjWeno7DiffLeft_const]
  exact hjWeno7Left_const hε 0

/-- Constant exactness of `hjWeno7DerivRight` for `0 < ε`. -/
@[simp] theorem hjWeno7DerivRight_const {ε : ℝ} (hε : 0 < ε) (h c x : ℝ) :
    hjWeno7DerivRight ε h (fun _ ↦ c) x = 0 := by
  rw [hjWeno7DerivRight_eq_left_reflect]
  exact hjWeno7DerivLeft_const hε h (-c) x

/-- Constant exactness of `hjWeno7LinearDerivLeft`. -/
@[simp] theorem hjWeno7LinearDerivLeft_const (h c x : ℝ) :
    hjWeno7LinearDerivLeft h (fun _ ↦ c) x = 0 := by
  rw [hjWeno7LinearDerivLeft_def, hjWeno7DiffLeft_const]
  exact hjWeno7Linear_const 0

/-- Constant exactness of `hjWeno7LinearDerivRight`. -/
@[simp] theorem hjWeno7LinearDerivRight_const (h c x : ℝ) :
    hjWeno7LinearDerivRight h (fun _ ↦ c) x = 0 := by
  rw [hjWeno7LinearDerivRight_def, show hjWeno7DiffRight h (fun _ ↦ c) x = 0 from
    funext fun _ ↦ by simp [hjWeno7DiffRight_def]]
  exact hjWeno7LinearRight_const 0

/-- 5-node stencil offsets for the four WENO7 substencils (`k : Fin 4`). -/
@[expose] def hjWeno7SubOffs (k : Fin 4) : Fin 5 → ℝ := fun j ↦ (k.val : ℝ) + (j.val : ℝ) - 4

/-- 5-node finite-difference derivative stencil weights for the four WENO7 substencils. -/
@[expose] noncomputable def hjWeno7SubWeights (k : Fin 4) : Fin 5 → ℝ := fun j ↦ match k, j with
  | 0, 0 => 1 / 4 | 0, 1 => -4 / 3 | 0, 2 => 3 | 0, 3 => -4 | 0, 4 => 25 / 12
  | 1, 0 => -1 / 12 | 1, 1 => 1 / 2 | 1, 2 => -3 / 2 | 1, 3 => 5 / 6 | 1, 4 => 1 / 4
  | 2, 0 => 1 / 12 | 2, 1 => -2 / 3 | 2, 2 => 0 | 2, 3 => 2 / 3 | 2, 4 => -1 / 12
  | 3, 0 => -1 / 4 | 3, 1 => -5 / 6 | 3, 2 => 3 / 2 | 3, 3 => -1 / 2 | 3, 4 => 1 / 12

/-- Expresses each WENO7 substencil on `hjWeno7DiffLeft h u x` as a `fdStencilOp`. -/
theorem hjWeno7Substencil_eq_fdStencilOp (k : Fin 4) (h : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    hjWeno7Substencil (hjWeno7DiffLeft h u x) k =
      fdStencilOp (hjWeno7SubWeights k) (hjWeno7SubOffs k) h u x := by
  rw [hjWeno7Substencil_def, fdStencilOp_def, Fin.sum_univ_five]
  fin_cases k <;>
    · simp only [hjWeno7DiffLeft_def, hjWeno7SubWeights, hjWeno7SubOffs, Fin.isValue]
      norm_num
      simp only [add_div, sub_div, neg_div]
      ring

/-- Every WENO7 substencil satisfies fourth-order derivative accuracy `HasDerivOrder 4`. -/
theorem hasDerivOrder_hjWeno7Sub (k : Fin 4) :
    HasDerivOrder 4 (hjWeno7SubWeights k) (hjWeno7SubOffs k) := by
  rw [hasDerivOrder_iff]
  intro m hm
  rw [Fin.sum_univ_five]
  fin_cases k <;> rcases m with _ | _ | _ | _ | _ | m <;>
    first | omega | norm_num [hjWeno7SubWeights, hjWeno7SubOffs]

/-- 8-node stencil offsets `[-4..3]` for `hjWeno7LinearDerivLeft`. -/
@[expose] def hjWeno7OptOffsLeft : Fin 8 → ℝ := fun j ↦ (j.val : ℝ) - 4

/-- 8-node stencil weights `[1/140, -1/15, 3/10, -1, 1/4, 3/5, -1/10, 1/105]` for left linear. -/
@[expose] noncomputable def hjWeno7OptWeightsLeft : Fin 8 → ℝ := fun j ↦ match j with
  | 0 => 1 / 140 | 1 => -1 / 15 | 2 => 3 / 10 | 3 => -1
  | 4 => 1 / 4 | 5 => 3 / 5 | 6 => -1 / 10 | 7 => 1 / 105

/-- 8-node stencil offsets `[-3..4]` for `hjWeno7LinearDerivRight`. -/
@[expose] def hjWeno7OptOffsRight : Fin 8 → ℝ := fun j ↦ (j.val : ℝ) - 3

/-- 8-node stencil weights for `hjWeno7LinearDerivRight` (negated reversal of left). -/
@[expose] noncomputable def hjWeno7OptWeightsRight : Fin 8 → ℝ := fun j ↦
  -hjWeno7OptWeightsLeft ⟨7 - j.val, by omega⟩

/-- Expresses `hjWeno7LinearDerivLeft` as `fdStencilOp`. -/
theorem hjWeno7LinearDerivLeft_eq_fdStencilOp (h : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    hjWeno7LinearDerivLeft h u x = fdStencilOp hjWeno7OptWeightsLeft hjWeno7OptOffsLeft h u x := by
  rw [hjWeno7LinearDerivLeft_def, hjWeno7Linear_eq, fdStencilOp_def, Fin.sum_univ_eight]
  simp only [hjWeno7DiffLeft_def, hjWeno7OptWeightsLeft, hjWeno7OptOffsLeft, Fin.isValue]
  norm_num
  simp only [add_div, sub_div, neg_div]
  ring

/-- Expresses `hjWeno7LinearDerivRight` as `fdStencilOp`. -/
theorem hjWeno7LinearDerivRight_eq_fdStencilOp (h : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    hjWeno7LinearDerivRight h u x =
      fdStencilOp hjWeno7OptWeightsRight hjWeno7OptOffsRight h u x := by
  rw [hjWeno7LinearDerivRight_def, hjWeno7LinearRight_eq, fdStencilOp_def, Fin.sum_univ_eight]
  simp only [hjWeno7DiffRight_def, hjWeno7OptWeightsRight, hjWeno7OptWeightsLeft,
    hjWeno7OptOffsRight, Fin.isValue]
  norm_num
  simp only [add_div, sub_div, neg_div]
  ring

/-- The optimal linear left-biased WENO7 stencil satisfies `HasDerivOrder 7`. -/
theorem hasDerivOrder_hjWeno7OptLeft :
    HasDerivOrder 7 hjWeno7OptWeightsLeft hjWeno7OptOffsLeft := by
  rw [hasDerivOrder_iff]
  intro m hm
  rw [Fin.sum_univ_eight]
  rcases m with _ | _ | _ | _ | _ | _ | _ | _ | m <;>
    first | omega | norm_num [hjWeno7OptWeightsLeft, hjWeno7OptOffsLeft]

/-- The optimal linear right-biased WENO7 stencil satisfies `HasDerivOrder 7`. -/
theorem hasDerivOrder_hjWeno7OptRight :
    HasDerivOrder 7 hjWeno7OptWeightsRight hjWeno7OptOffsRight := by
  rw [hasDerivOrder_iff]
  intro m hm
  have hterm : ∀ j : Fin 8, hjWeno7OptWeightsRight j * (hjWeno7OptOffsRight j) ^ m =
      (-1 : ℝ) ^ (m + 1) *
        (hjWeno7OptWeightsLeft (Fin.revPerm j) *
          (hjWeno7OptOffsLeft (Fin.revPerm j)) ^ m) := fun j ↦ by
    have hrev : Fin.revPerm j = ⟨7 - j.val, by omega⟩ := by
      apply Fin.ext
      simp only [Fin.revPerm_apply, Fin.val_rev]
      omega
    have hoff : hjWeno7OptOffsRight j = -hjWeno7OptOffsLeft (Fin.revPerm j) := by
      rw [hrev]
      change (j.val : ℝ) - 3 = -(((7 - j.val : ℕ) : ℝ) - 4)
      rw [Nat.cast_sub (by omega)]
      ring
    rw [show hjWeno7OptWeightsRight j = -hjWeno7OptWeightsLeft (Fin.revPerm j) by rw [hrev]; rfl,
      hoff, neg_eq_neg_one_mul (hjWeno7OptOffsLeft (Fin.revPerm j)), mul_pow, pow_succ']
    ring
  simp_rw [hterm, ← Finset.mul_sum]
  rw [Equiv.sum_comp Fin.revPerm (fun j ↦ hjWeno7OptWeightsLeft j * (hjWeno7OptOffsLeft j) ^ m),
    (hasDerivOrder_iff 7 hjWeno7OptWeightsLeft hjWeno7OptOffsLeft).mp
      hasDerivOrder_hjWeno7OptLeft m hm]
  split_ifs with hm1
  · subst hm1
    norm_num
  · ring

/-- Polynomial exactness of `hjWeno7DerivLeft` on all polynomials of degree at most `4`. -/
theorem hjWeno7DerivLeft_polynomial_exact {ε : ℝ} (hε : 0 < ε) {h : ℝ} (hh : h ≠ 0)
    (P : Polynomial ℝ) (hP : P.natDegree ≤ 4) (x : ℝ) :
    hjWeno7DerivLeft ε h (fun t ↦ P.eval t) x = (Polynomial.derivative P).eval x := by
  rw [hjWeno7DerivLeft_def, hjWeno7Left_def]
  have hsub : hjWeno7Substencil (hjWeno7DiffLeft h (fun t ↦ P.eval t) x) =
      fun _ ↦ (Polynomial.derivative P).eval x := funext fun k ↦ by
    rw [hjWeno7Substencil_eq_fdStencilOp]
    exact fdStencilOp_polynomial_exact (hasDerivOrder_hjWeno7Sub k) hh P hP x
  rw [hsub]
  exact wenoRecon_const (by omega) hε hjWeno7LinearWeights_pos
    (hjWeno7Beta_nonneg (hjWeno7DiffLeft h (fun t ↦ P.eval t) x)) _

/-- Polynomial exactness of `hjWeno7DerivRight` on all polynomials of degree at most `4`. -/
theorem hjWeno7DerivRight_polynomial_exact {ε : ℝ} (hε : 0 < ε) {h : ℝ} (hh : h ≠ 0)
    (P : Polynomial ℝ) (hP : P.natDegree ≤ 4) (x : ℝ) :
    hjWeno7DerivRight ε h (fun t ↦ P.eval t) x = (Polynomial.derivative P).eval x := by
  let Q : Polynomial ℝ := -(P.comp (Polynomial.C (2 * x) - Polynomial.X))
  have hQ_eval : ∀ t : ℝ, Q.eval t = -P.eval (2 * x - t) := fun t ↦ by simp [Q]
  have hQ_deg : Q.natDegree ≤ 4 := by
    rw [Polynomial.natDegree_neg]
    exact (Polynomial.natDegree_comp_le).trans (by
      have : (Polynomial.C (2 * x) - Polynomial.X).natDegree ≤ 1 := (Polynomial.natDegree_sub_le
        _ _).trans (max_le (by rw [Polynomial.natDegree_C]; omega) (by simp))
      nlinarith)
  rw [hjWeno7DerivRight_eq_left_reflect]
  simp_rw [← hQ_eval]
  rw [hjWeno7DerivLeft_polynomial_exact hε hh Q hQ_deg x]
  simp [Q, Polynomial.derivative_comp]
  ring_nf

/-- Polynomial exactness of `hjWeno7LinearDerivLeft` on all polynomials of degree at most `7`. -/
theorem hjWeno7LinearDerivLeft_polynomial_exact {h : ℝ} (hh : h ≠ 0)
    (P : Polynomial ℝ) (hP : P.natDegree ≤ 7) (x : ℝ) :
    hjWeno7LinearDerivLeft h (fun t ↦ P.eval t) x = (Polynomial.derivative P).eval x := by
  rw [hjWeno7LinearDerivLeft_eq_fdStencilOp]
  exact fdStencilOp_polynomial_exact hasDerivOrder_hjWeno7OptLeft hh P hP x

/-- Polynomial exactness of `hjWeno7LinearDerivRight` on all polynomials of degree at most `7`. -/
theorem hjWeno7LinearDerivRight_polynomial_exact {h : ℝ} (hh : h ≠ 0)
    (P : Polynomial ℝ) (hP : P.natDegree ≤ 7) (x : ℝ) :
    hjWeno7LinearDerivRight h (fun t ↦ P.eval t) x = (Polynomial.derivative P).eval x := by
  rw [hjWeno7LinearDerivRight_eq_fdStencilOp]
  exact fdStencilOp_polynomial_exact hasDerivOrder_hjWeno7OptRight hh P hP x

/-- Seventh-order $\mathcal{O}(h^7)$ consistency of `hjWeno7LinearDerivLeft` on `ContDiff ℝ 8`. -/
theorem hjWeno7LinearDerivLeft_sub_deriv_isBigO {u : ℝ → ℝ} (hu : ContDiff ℝ 8 u) (x : ℝ) :
    (fun h ↦ hjWeno7LinearDerivLeft h u x - deriv u x) =O[𝓝[≠] 0] (fun h ↦ h ^ 7) := by
  simpa only [hjWeno7LinearDerivLeft_eq_fdStencilOp] using
    fdStencilOp_sub_deriv_isBigO (by omega) hasDerivOrder_hjWeno7OptLeft hu x

/-- Seventh-order $\mathcal{O}(h^7)$ consistency of `hjWeno7LinearDerivRight` on `ContDiff ℝ 8`. -/
theorem hjWeno7LinearDerivRight_sub_deriv_isBigO {u : ℝ → ℝ} (hu : ContDiff ℝ 8 u) (x : ℝ) :
    (fun h ↦ hjWeno7LinearDerivRight h u x - deriv u x) =O[𝓝[≠] 0] (fun h ↦ h ^ 7) := by
  simpa only [hjWeno7LinearDerivRight_eq_fdStencilOp] using
    fdStencilOp_sub_deriv_isBigO (by omega) hasDerivOrder_hjWeno7OptRight hu x

section MultiD

variable {d : ℕ}

/-- Directional left-biased (`∂_k⁻`) HJ-WENO7 partial derivative on `EuclideanSpace ℝ (Fin d)`. -/
@[expose] noncomputable def hjWeno7PartialLeft (ε h : ℝ) (k : Fin d)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  hjWeno7DerivLeft ε h (fun t ↦ u (x + EuclideanSpace.single k t)) 0

/-- Directional right-biased (`∂_k⁺`) HJ-WENO7 partial derivative on `EuclideanSpace ℝ (Fin d)`. -/
@[expose] noncomputable def hjWeno7PartialRight (ε h : ℝ) (k : Fin d)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  hjWeno7DerivRight ε h (fun t ↦ u (x + EuclideanSpace.single k t)) 0

/-- Definitional expansion of `NumericalAnalysis.hjWeno7PartialLeft`. -/
theorem hjWeno7PartialLeft_def (ε h : ℝ) (k : Fin d) (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : hjWeno7PartialLeft ε h k u x =
      hjWeno7DerivLeft ε h (fun t ↦ u (x + EuclideanSpace.single k t)) 0 := rfl

/-- Definitional expansion of `NumericalAnalysis.hjWeno7PartialRight`. -/
theorem hjWeno7PartialRight_def (ε h : ℝ) (k : Fin d) (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : hjWeno7PartialRight ε h k u x =
      hjWeno7DerivRight ε h (fun t ↦ u (x + EuclideanSpace.single k t)) 0 := rfl

/-- Constant exactness of `hjWeno7PartialLeft` for `0 < ε`. -/
@[simp] theorem hjWeno7PartialLeft_const {ε : ℝ} (hε : 0 < ε) (h : ℝ) (k : Fin d)
    (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) : hjWeno7PartialLeft ε h k (fun _ ↦ c) x = 0 :=
  hjWeno7DerivLeft_const hε h c 0

/-- Constant exactness of `hjWeno7PartialRight` for `0 < ε`. -/
@[simp] theorem hjWeno7PartialRight_const {ε : ℝ} (hε : 0 < ε) (h : ℝ) (k : Fin d)
    (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) : hjWeno7PartialRight ε h k (fun _ ↦ c) x = 0 :=
  hjWeno7DerivRight_const hε h c 0

private lemma quadratic_along_axis (c₀ : ℝ) (b : Fin d → ℝ) (A : Fin d → Fin d → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (k : Fin d) (t : ℝ) :
    c₀ + ∑ i : Fin d, b i * (x + EuclideanSpace.single k t) i + ∑ i : Fin d, ∑ j : Fin d,
        A i j * (x + EuclideanSpace.single k t) i * (x + EuclideanSpace.single k t) j =
      (cubicPoly (c₀ + ∑ i : Fin d, b i * x i + ∑ i : Fin d, ∑ j : Fin d, A i j * x i * x j)
        (b k + ∑ j : Fin d, (A k j + A j k) * x j) (A k k) 0).eval t := by
  have hlin : ∑ i : Fin d, b i * (x + EuclideanSpace.single k t) i =
      (∑ i : Fin d, b i * x i) + b k * t := by
    simp only [PiLp.add_apply, PiLp.single_apply, mul_add, Finset.sum_add_distrib, mul_ite,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hsplit : ∀ i j : Fin d,
      A i j * (x + EuclideanSpace.single k t) i * (x + EuclideanSpace.single k t) j =
        A i j * x i * x j + (if i = k then A i j * x j * t else 0) +
        (if j = k then A i j * x i * t else 0) +
        (if i = k then if j = k then A i j * t ^ 2 else 0 else 0) := fun i j ↦ by
    simp only [PiLp.add_apply, PiLp.single_apply]
    split_ifs <;> ring
  have h1 : ∑ i : Fin d, ∑ j : Fin d, (if i = k then A i j * x j * t else 0) =
      (∑ j : Fin d, A k j * x j) * t := by
    rw [Finset.sum_eq_single k (fun _ _ hi ↦ by simp [hi]) (by simp)]
    simp [Finset.sum_mul]
  have h2 : ∑ i : Fin d, ∑ j : Fin d, (if j = k then A i j * x i * t else 0) =
      (∑ i : Fin d, A i k * x i) * t := by
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_mul]
  have h3 : ∑ i : Fin d, ∑ j : Fin d,
      (if i = k then if j = k then A i j * t ^ 2 else 0 else 0) = A k k * t ^ 2 := by
    rw [Finset.sum_eq_single k (fun _ _ hi ↦ by simp [hi]) (by simp)]
    simp
  have hcomb : (∑ j : Fin d, A k j * x j) + ∑ i : Fin d, A i k * x i =
      ∑ j : Fin d, (A k j + A j k) * x j :=
    (Finset.sum_add_distrib.symm).trans (Finset.sum_congr rfl fun _ _ ↦ by ring)
  simp_rw [hsplit, Finset.sum_add_distrib, h1, h2, h3]
  rw [hlin]
  simp only [cubicPoly, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul,
    Polynomial.eval_X, Polynomial.eval_pow, zero_mul, add_zero]
  linear_combination hcomb * t

private lemma cubicPoly_deg_le_two (a₀ a₁ a₂ : ℝ) : (cubicPoly a₀ a₁ a₂ 0).natDegree ≤ 4 := by
  simp only [cubicPoly, map_zero, zero_mul, add_zero]
  exact (Polynomial.natDegree_add_le _ _).trans (max_le ((Polynomial.natDegree_add_le _ _).trans
    (max_le (by simp) ((Polynomial.natDegree_C_mul_le _ _).trans (by simp))))
    ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)))

/-- Multi-dimensional quadratic exactness of `hjWeno7PartialLeft` (`0 < ε`, `h ≠ 0`). -/
theorem hjWeno7PartialLeft_quadratic {ε : ℝ} (hε : 0 < ε) {h : ℝ} (hh : h ≠ 0) (k : Fin d)
    (c₀ : ℝ) (b : Fin d → ℝ) (A : Fin d → Fin d → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    hjWeno7PartialLeft ε h k
        (fun y ↦ c₀ + ∑ i : Fin d, b i * y i + ∑ i : Fin d, ∑ j : Fin d, A i j * y i * y j) x =
      b k + ∑ j : Fin d, (A k j + A j k) * x j := by
  rw [hjWeno7PartialLeft_def, funext (quadratic_along_axis c₀ b A x k),
    hjWeno7DerivLeft_polynomial_exact hε hh _ (cubicPoly_deg_le_two _ _ _) 0,
    cubicPoly_deriv1_eval_zero]

/-- Multi-dimensional quadratic exactness of `hjWeno7PartialRight` (`0 < ε`, `h ≠ 0`). -/
theorem hjWeno7PartialRight_quadratic {ε : ℝ} (hε : 0 < ε) {h : ℝ} (hh : h ≠ 0) (k : Fin d)
    (c₀ : ℝ) (b : Fin d → ℝ) (A : Fin d → Fin d → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    hjWeno7PartialRight ε h k
        (fun y ↦ c₀ + ∑ i : Fin d, b i * y i + ∑ i : Fin d, ∑ j : Fin d, A i j * y i * y j) x =
      b k + ∑ j : Fin d, (A k j + A j k) * x j := by
  rw [hjWeno7PartialRight_def, funext (quadratic_along_axis c₀ b A x k),
    hjWeno7DerivRight_polynomial_exact hε hh _ (cubicPoly_deg_le_two _ _ _) 0,
    cubicPoly_deriv1_eval_zero]

/-- Multi-dimensional affine exactness of `hjWeno7PartialLeft` (`0 < ε`, `h ≠ 0`). -/
theorem hjWeno7PartialLeft_affine {ε : ℝ} (hε : 0 < ε) {h : ℝ} (hh : h ≠ 0) (k : Fin d)
    (c₀ : ℝ) (b : Fin d → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    hjWeno7PartialLeft ε h k (fun y ↦ c₀ + ∑ i : Fin d, b i * y i) x = b k := by
  simpa using hjWeno7PartialLeft_quadratic hε hh k c₀ b (fun _ _ ↦ 0) x

/-- Multi-dimensional affine exactness of `hjWeno7PartialRight` (`0 < ε`, `h ≠ 0`). -/
theorem hjWeno7PartialRight_affine {ε : ℝ} (hε : 0 < ε) {h : ℝ} (hh : h ≠ 0) (k : Fin d)
    (c₀ : ℝ) (b : Fin d → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    hjWeno7PartialRight ε h k (fun y ↦ c₀ + ∑ i : Fin d, b i * y i) x = b k := by
  simpa using hjWeno7PartialRight_quadratic hε hh k c₀ b (fun _ _ ↦ 0) x

private lemma separable_poly_along_axis (P : Fin d → Polynomial ℝ) (k : Fin d)
    (hPk : (P k).natDegree ≤ 4) (x : EuclideanSpace ℝ (Fin d)) :
    let Q : Polynomial ℝ := (P k).comp (Polynomial.C (x k) + Polynomial.X) +
      Polynomial.C (∑ i ∈ Finset.univ.erase k, (P i).eval (x i))
    (∀ t : ℝ, ∑ i : Fin d, (P i).eval ((x + EuclideanSpace.single k t) i) = Q.eval t) ∧
      Q.natDegree ≤ 4 ∧
      (Polynomial.derivative Q).eval 0 = (Polynomial.derivative (P k)).eval (x k) := by
  intro Q
  refine ⟨fun t ↦ ?_, ?_, by simp [Q, Polynomial.derivative_comp]⟩
  · rw [← Finset.add_sum_erase Finset.univ (fun i ↦ (P i).eval ((x + EuclideanSpace.single k t) i))
      (Finset.mem_univ k)]
    have hrest : ∑ i ∈ Finset.univ.erase k, (P i).eval ((x + EuclideanSpace.single k t) i) =
        ∑ i ∈ Finset.univ.erase k, (P i).eval (x i) := Finset.sum_congr rfl fun i hi ↦ by
      simp [PiLp.add_apply, (Finset.mem_erase.mp hi).1]
    rw [hrest]
    simp only [Q, Polynomial.eval_add, Polynomial.eval_comp, Polynomial.eval_C,
      Polynomial.eval_X, PiLp.add_apply, PiLp.single_apply, ↓reduceIte]
  · refine (Polynomial.natDegree_add_le _ _).trans
      (max_le ?_ (by rw [Polynomial.natDegree_C]; omega))
    have : (Polynomial.C (x k) + Polynomial.X).natDegree ≤ 1 := (Polynomial.natDegree_add_le
      _ _).trans (max_le (by rw [Polynomial.natDegree_C]; omega) (by simp))
    exact (Polynomial.natDegree_comp_le).trans (by nlinarith)

/-- Multi-dimensional exactness of `hjWeno7PartialLeft` on separable polynomials whose `k`-th
factor has degree at most `4` (`0 < ε`, `h ≠ 0`). -/
theorem hjWeno7PartialLeft_separable_polynomial {ε : ℝ} (hε : 0 < ε) {h : ℝ} (hh : h ≠ 0)
    (k : Fin d) (P : Fin d → Polynomial ℝ) (hPk : (P k).natDegree ≤ 4)
    (x : EuclideanSpace ℝ (Fin d)) : hjWeno7PartialLeft ε h k
      (fun y ↦ ∑ i : Fin d, (P i).eval (y i)) x = (Polynomial.derivative (P k)).eval (x k) := by
  obtain ⟨heval, hdeg, hderiv⟩ := separable_poly_along_axis P k hPk x
  rw [hjWeno7PartialLeft_def, funext heval,
    hjWeno7DerivLeft_polynomial_exact hε hh _ hdeg 0, hderiv]

/-- Multi-dimensional exactness of `hjWeno7PartialRight` on separable polynomials whose `k`-th
factor has degree at most `4` (`0 < ε`, `h ≠ 0`). -/
theorem hjWeno7PartialRight_separable_polynomial {ε : ℝ} (hε : 0 < ε) {h : ℝ} (hh : h ≠ 0)
    (k : Fin d) (P : Fin d → Polynomial ℝ) (hPk : (P k).natDegree ≤ 4)
    (x : EuclideanSpace ℝ (Fin d)) : hjWeno7PartialRight ε h k
      (fun y ↦ ∑ i : Fin d, (P i).eval (y i)) x = (Polynomial.derivative (P k)).eval (x k) := by
  obtain ⟨heval, hdeg, hderiv⟩ := separable_poly_along_axis P k hPk x
  rw [hjWeno7PartialRight_def, funext heval,
    hjWeno7DerivRight_polynomial_exact hε hh _ hdeg 0, hderiv]

end MultiD

end DerivativeOperators

/-! ### 4. Discontinuity Witness -/

section Witnesses

/-- Non-oscillatory weight concentration near the unit step `(0, 0, 0, 0, 1, 1, 1)` at
`ε = 1 / 100`: the smooth left substencil `0` receives weight `> 99 / 100`. -/
theorem hjWeno7Weights_step_gt :
    let D : Fin 7 → ℝ := fun j ↦ if j.val < 4 then 0 else 1
    (99 / 100 : ℝ) < hjWeno7Weights (1 / 100) D 0 := by
  intro D
  rw [hjWeno7Weights_def, wenoWeights_apply, Fin.sum_univ_four]
  have hb : hjWeno7Beta D 0 = 0 ∧ hjWeno7Beta D 1 = 547 ∧
      hjWeno7Beta D 2 = 1468 ∧ hjWeno7Beta D 3 = 2107 := by
    simp only [hjWeno7Beta_zero, hjWeno7Beta_one, hjWeno7Beta_two, hjWeno7Beta_three, D,
      Fin.isValue]
    norm_num
  simp only [Fin.isValue, wenoRawWeight_def, hjWeno7LinearWeights_zero, hjWeno7LinearWeights_one,
    hjWeno7LinearWeights_two, hjWeno7LinearWeights_three, hb.1, hb.2.1, hb.2.2.1, hb.2.2.2]
  norm_num

/-- Strict separation witness: on `(0, 0, 0, 0, 1, 1, 1)` at `ε = 1 / 100`, nonlinear
`hjWeno7Left` strictly differs from the optimal linear reconstruction `hjWeno7Linear`. -/
theorem hjWeno7Left_step_ne_linear :
    let D : Fin 7 → ℝ := fun j ↦ if j.val < 4 then 0 else 1
    hjWeno7Left (1 / 100) D ≠ hjWeno7Linear D := by
  intro D
  have hlin : hjWeno7Linear D = 3 / 7 := by
    rw [hjWeno7Linear_eq]
    simp only [D, Fin.isValue]
    norm_num
  have hw0 := hjWeno7Weights_step_gt
  have hw_nn := hjWeno7Weights_nonneg (ε := 1 / 100) (by norm_num) D
  have hw_sum := sum_hjWeno7Weights_eq_one (ε := 1 / 100) (by norm_num) D
  have hs0 : hjWeno7Substencil D 0 = 0 := by
    simp only [hjWeno7Substencil_zero, D, Fin.isValue]
    norm_num
  have hs_le : ∀ k : Fin 4, hjWeno7Substencil D k ≤ 3 / 4 := fun k ↦ by
    fin_cases k <;> dsimp only [hjWeno7Substencil] <;> simp only [D, Fin.isValue] <;> norm_num
  have hleft_lt : hjWeno7Left (1 / 100) D < 3 / 7 := by
    rw [hjWeno7Left_def, wenoRecon_def, Fin.sum_univ_four]
    simp_rw [← hjWeno7Weights_def]
    have h1 := mul_le_mul_of_nonneg_left (hs_le 1) (hw_nn 1)
    have h2 := mul_le_mul_of_nonneg_left (hs_le 2) (hw_nn 2)
    have h3 := mul_le_mul_of_nonneg_left (hs_le 3) (hw_nn 3)
    rw [Fin.sum_univ_four] at hw_sum
    rw [hs0, mul_zero]
    linarith
  linarith

end Witnesses

end NumericalAnalysis
