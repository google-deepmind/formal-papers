/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumericalAnalysis.FiniteDifference.HjWeno.Weights
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Ninth-Order Hamilton–Jacobi WENO9 Derivative Reconstruction

Ninth-order Hamilton–Jacobi WENO9 derivative reconstruction (Balsara–Shu 2000; Jiang–Peng 2000) on
`Fin 9 → ℝ`, `ℝ → ℝ`, `Polynomial ℝ`, and `EuclideanSpace ℝ (Fin d)`. All results are proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. Optimal weights, fifth-order substencils, ninth-order linear stencils, and smoothness indicators.
2. Balsara–Shu $L^2(-1, 0)$ quartic polynomial basis, nonnegativity, vanishing characterization,
   constant reproduction, and shift equivariance.
3. 1D and multi-D derivative operators, `fdStencilOp` bridges, `HasDerivOrder 5` / `9`, polynomial
   exactness, $\mathcal{O}(h^9)$ consistency, and multi-D partial exactness and consistency.
4. Non-oscillatory discontinuity weight concentration and linear-stencil separation near
   `(0, 0, 0, 0, 0, 1, 1, 1, 1)` at `ε = 1 / 100`.

## Main definitions

* `NumericalAnalysis.hjWeno9LinearWeights`, `NumericalAnalysis.hjWeno9Substencil`,
  `NumericalAnalysis.hjWeno9Linear`, `NumericalAnalysis.hjWeno9LinearRight`,
  `NumericalAnalysis.hjWeno9Beta`, `NumericalAnalysis.hjWeno9Weights`,
  `NumericalAnalysis.hjWeno9Left`, `NumericalAnalysis.hjWeno9Right`,
  `NumericalAnalysis.hjWeno9BasisPoly`: WENO9 weights, substencils, Balsara–Shu smoothness
  indicators, quartic basis polynomials, and left/right nonlinear reconstructions.
* `NumericalAnalysis.hjWeno9LeftOffs`, `NumericalAnalysis.hjWeno9RightOffs`,
  `NumericalAnalysis.hjWeno9SubstencilLeftWeights`, `NumericalAnalysis.hjWeno9LinearLeftWeights`,
  `NumericalAnalysis.hjWeno9LinearRightWeights`, `NumericalAnalysis.hjWeno9DerivLeft`,
  `NumericalAnalysis.hjWeno9DerivRight`, `NumericalAnalysis.hjWeno9LinearDerivLeft`,
  `NumericalAnalysis.hjWeno9LinearDerivRight`, `NumericalAnalysis.hjWeno9PartialLeft`,
  `NumericalAnalysis.hjWeno9PartialRight`, `NumericalAnalysis.hjWeno9LinearPartialLeft`,
  `NumericalAnalysis.hjWeno9LinearPartialRight`: 1D and multi-D finite-difference derivative
  operators and nodal stencil weights.

## Main results

* `NumericalAnalysis.hjWeno9LinearWeights_pos`, `NumericalAnalysis.sum_hjWeno9LinearWeights_eq_one`,
  `NumericalAnalysis.hjWeno9Linear_eq`, `NumericalAnalysis.hjWeno9Beta_eq_5040_mul_balsaraShuBeta`,
  `NumericalAnalysis.hjWeno9Beta_nonneg`, `NumericalAnalysis.hjWeno9Beta_eq_zero_iff`,
  `NumericalAnalysis.sum_hjWeno9Weights_eq_one`,
  `NumericalAnalysis.hjWeno9Weights_eq_linear_of_const`, `NumericalAnalysis.hjWeno9Left_const`,
  `NumericalAnalysis.hjWeno9Right_const`, `NumericalAnalysis.hjWeno9Left_add_const`,
  `NumericalAnalysis.hjWeno9Right_add_const`: weight bounds, Balsara–Shu integral representation,
  constant reproduction, and shift equivariance.
* `NumericalAnalysis.hjWeno9SubstencilLeft_hasDerivOrder`,
  `NumericalAnalysis.hjWeno9LinearLeft_hasDerivOrder`,
  `NumericalAnalysis.hjWeno9LinearRight_hasDerivOrder`,
  `NumericalAnalysis.hjWeno9DerivLeft_polynomial_exact`,
  `NumericalAnalysis.hjWeno9DerivRight_polynomial_exact`,
  `NumericalAnalysis.hjWeno9LinearDerivLeft_polynomial_exact`,
  `NumericalAnalysis.hjWeno9LinearDerivRight_polynomial_exact`,
  `NumericalAnalysis.hjWeno9DerivLeft_sub_deriv_isBigO`,
  `NumericalAnalysis.hjWeno9LinearDerivLeft_sub_deriv_isBigO`,
  `NumericalAnalysis.hjWeno9LinearDerivRight_sub_deriv_isBigO`,
  `NumericalAnalysis.hjWeno9PartialLeft_polynomial_coord`,
  `NumericalAnalysis.hjWeno9PartialRight_polynomial_coord`,
  `NumericalAnalysis.hjWeno9PartialLeft_separable_polynomial`,
  `NumericalAnalysis.hjWeno9PartialRight_separable_polynomial`,
  `NumericalAnalysis.hjWeno9PartialLeft_quadratic`,
  `NumericalAnalysis.hjWeno9PartialRight_quadratic`,
  `NumericalAnalysis.hjWeno9LinearPartialLeft_sub_fderiv_isBigO`,
  `NumericalAnalysis.hjWeno9LinearPartialRight_sub_fderiv_isBigO`: order conditions, polynomial
  exactness, and $\mathcal{O}(h^5)$ / $\mathcal{O}(h^9)$ consistency.
* `NumericalAnalysis.hjWeno9Weights_step_gt`, `NumericalAnalysis.hjWeno9Left_step_ne_linear`:
  non-oscillatory discontinuity weight concentration and separation from the linear stencil.

## References

* Dinshaw S. Balsara and Chi-Wang Shu, *Monotonicity Preserving Weighted Essentially
  Non-oscillatory Schemes with Increasingly High Order of Accuracy*, Journal of Computational
  Physics **160** (2000), 405–452, doi:10.1006/jcph.2000.6443.
* Guang-Shan Jiang and Danping Peng, *Weighted ENO Schemes for Hamilton–Jacobi Equations*,
  SIAM Journal on Scientific Computing **21** (2000), 2126–2143, doi:10.1137/s106482759732455x.
* J. A. Sethian, *Level Set Methods and Fast Marching Methods*, Cambridge University Press, 1999.
* Yuan Liu, Jianliang Qian, *High-order WENO-based semi-implicit Newton-type fast sweeping
  methods for static Hamilton-Jacobi equations*, arXiv:2608.01304 (2026) (source licensed under
  CC0 1.0).

## Tags

finite difference, Hamilton-Jacobi, WENO9, smoothness indicator, numerical differentiation
-/

public section

open Filter Set
open scoped Asymptotics Topology

namespace NumericalAnalysis

private lemma sum_univ_nine {M : Type*} [AddCommMonoid M] (f : Fin 9 → M) :
    ∑ i, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 := by
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_eight]; rfl

private lemma sum_univ_ten {M : Type*} [AddCommMonoid M] (f : Fin 10 → M) :
    ∑ i, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 := by
  rw [Fin.sum_univ_castSucc, sum_univ_nine]; rfl

/-! ### 1. WENO9 Substencils, Optimal Weights, Smoothness Indicators, and Blending -/

section Weno9Weights

/-- Optimal ninth-order WENO9 linear weights `(1/126, 10/63, 10/21, 20/63, 5/126)`. -/
@[expose] noncomputable def hjWeno9LinearWeights : Fin 5 → ℝ := fun k ↦ match k with
  | 0 => 1 / 126 | 1 => 10 / 63 | 2 => 10 / 21 | 3 => 20 / 63 | 4 => 5 / 126

/-- Five fifth-order WENO9 candidate substencil reconstructions from `(D_{-5}, ..., D_3)`. -/
@[expose] noncomputable def hjWeno9Substencil (D : Fin 9 → ℝ) : Fin 5 → ℝ := fun k ↦ match k with
  | 0 => (1/5)*D 0 - (21/20)*D 1 + (137/60)*D 2 - (163/60)*D 3 + (137/60)*D 4
  | 1 => -(1/20)*D 1 + (17/60)*D 2 - (43/60)*D 3 + (77/60)*D 4 + (1/5)*D 5
  | 2 => (1/30)*D 2 - (13/60)*D 3 + (47/60)*D 4 + (9/20)*D 5 - (1/20)*D 6
  | 3 => -(1/20)*D 3 + (9/20)*D 4 + (47/60)*D 5 - (13/60)*D 6 + (1/30)*D 7
  | 4 => (1/5)*D 4 + (77/60)*D 5 - (43/60)*D 6 + (17/60)*D 7 - (1/20)*D 8

/-- Ideal ninth-order linear left-biased WENO9 derivative combination from `(D_{-5}, ..., D_3)`. -/
@[expose] noncomputable def hjWeno9Linear (D : Fin 9 → ℝ) : ℝ :=
  ∑ k : Fin 5, hjWeno9LinearWeights k * hjWeno9Substencil D k

/-- Ideal ninth-order linear right-biased WENO9 derivative combination by mirror symmetry. -/
@[expose] noncomputable def hjWeno9LinearRight (D : Fin 9 → ℝ) : ℝ :=
  hjWeno9Linear (fun j ↦ D ⟨8 - j.val, by omega⟩)

/-- Balsara–Shu (2000) integer-scaled (factor `5040`) WENO9 smoothness indicators on `Fin 5`. -/
@[expose] def hjWeno9Beta (D : Fin 9 → ℝ) : Fin 5 → ℝ := fun k ↦ match k with
  | 0 => 22658*D 0^2 + 482963*D 1^2 + 1521393*D 2^2 + 1020563*D 3^2 + 107918*D 4^2 -
      2462076*D 2*D 3 + 758823*D 2*D 4 - 649501*D 3*D 4 + D 1*(-1704396*D 2 + 1358458*D 3 -
      411487*D 4) + D 0*(-208501*D 1 + 364863*D 2 - 288007*D 3 + 86329*D 4)
  | 1 => 6908*D 1^2 + 138563*D 2^2 + 406293*D 3^2 + 242723*D 4^2 + 22658*D 5^2 -
      611976*D 3*D 4 + 165153*D 3*D 5 - 140251*D 4*D 5 + D 2*(-464976*D 3 + 337018*D 4 -
      88297*D 5) + D 1*(-60871*D 2 + 99213*D 3 - 70237*D 4 + 18079*D 5)
  | 2 => 6908*D 2^2 + 104963*D 3^2 + 231153*D 4^2 + 104963*D 5^2 + 6908*D 6^2 -
      299076*D 4*D 5 + 67923*D 4*D 6 - 51001*D 5*D 6 + D 3*(-299076*D 4 + 179098*D 5 -
      38947*D 6) + D 2*(-51001*D 3 + 67923*D 4 - 38947*D 5 + 8209*D 6)
  | 3 => 22658*D 3^2 + 242723*D 4^2 + 406293*D 5^2 + 138563*D 6^2 + 6908*D 7^2 -
      464976*D 5*D 6 + 99213*D 5*D 7 - 60871*D 6*D 7 + D 4*(-611976*D 5 + 337018*D 6 -
      70237*D 7) + D 3*(-140251*D 4 + 165153*D 5 - 88297*D 6 + 18079*D 7)
  | 4 => 107918*D 4^2 + 1020563*D 5^2 + 1521393*D 6^2 + 482963*D 7^2 + 22658*D 8^2 -
      1704396*D 6*D 7 + 364863*D 6*D 8 - 208501*D 7*D 8 + D 5*(-2462076*D 6 + 1358458*D 7 -
      288007*D 8) + D 4*(-649501*D 5 + 758823*D 6 - 411487*D 7 + 86329*D 8)

/-- Normalized nonlinear Jiang–Shu WENO9 weights `ω : Fin 5 → ℝ`. -/
@[expose] noncomputable def hjWeno9Weights (ε : ℝ) (D : Fin 9 → ℝ) : Fin 5 → ℝ :=
  wenoWeights ε hjWeno9LinearWeights (hjWeno9Beta D)

/-- Left-biased (`∂⁻`) ninth-order HJ-WENO9 derivative reconstruction from `(D_{-5}, ..., D_3)`. -/
@[expose] noncomputable def hjWeno9Left (ε : ℝ) (D : Fin 9 → ℝ) : ℝ :=
  wenoRecon ε hjWeno9LinearWeights (hjWeno9Beta D) (hjWeno9Substencil D)

/-- Right-biased (`∂⁺`) ninth-order HJ-WENO9 derivative reconstruction by mirror symmetry. -/
@[expose] noncomputable def hjWeno9Right (ε : ℝ) (D : Fin 9 → ℝ) : ℝ :=
  hjWeno9Left ε (fun j ↦ D ⟨8 - j.val, by omega⟩)

/-- Definitional expansion of `hjWeno9LinearWeights`. -/
theorem hjWeno9LinearWeights_def : hjWeno9LinearWeights = fun k : Fin 5 ↦ match k with
    | 0 => (1 / 126 : ℝ) | 1 => 10 / 63 | 2 => 10 / 21 | 3 => 20 / 63 | 4 => 5 / 126 := rfl

/-- Definitional expansion of `hjWeno9Substencil`. -/
theorem hjWeno9Substencil_def (D : Fin 9 → ℝ) (k : Fin 5) :
    hjWeno9Substencil D k = match k with
      | 0 => (1/5)*D 0 - (21/20)*D 1 + (137/60)*D 2 - (163/60)*D 3 + (137/60)*D 4
      | 1 => -(1/20)*D 1 + (17/60)*D 2 - (43/60)*D 3 + (77/60)*D 4 + (1/5)*D 5
      | 2 => (1/30)*D 2 - (13/60)*D 3 + (47/60)*D 4 + (9/20)*D 5 - (1/20)*D 6
      | 3 => -(1/20)*D 3 + (9/20)*D 4 + (47/60)*D 5 - (13/60)*D 6 + (1/30)*D 7
      | 4 => (1/5)*D 4 + (77/60)*D 5 - (43/60)*D 6 + (17/60)*D 7 - (1/20)*D 8 := by
  fin_cases k <;> rfl

/-- Definitional expansion of `hjWeno9Linear`. -/
theorem hjWeno9Linear_def (D : Fin 9 → ℝ) :
    hjWeno9Linear D = ∑ k : Fin 5, hjWeno9LinearWeights k * hjWeno9Substencil D k := rfl

/-- Definitional expansion of `hjWeno9LinearRight`. -/
theorem hjWeno9LinearRight_def (D : Fin 9 → ℝ) :
    hjWeno9LinearRight D = hjWeno9Linear (fun j ↦ D ⟨8 - j.val, by omega⟩) := rfl

/-- Definitional expansion of `hjWeno9Beta`. -/
theorem hjWeno9Beta_def (D : Fin 9 → ℝ) (k : Fin 5) :
    hjWeno9Beta D k = match k with
      | 0 => 22658*D 0^2 + 482963*D 1^2 + 1521393*D 2^2 + 1020563*D 3^2 + 107918*D 4^2 -
          2462076*D 2*D 3 + 758823*D 2*D 4 - 649501*D 3*D 4 + D 1*(-1704396*D 2 +
          1358458*D 3 - 411487*D 4) + D 0*(-208501*D 1 + 364863*D 2 - 288007*D 3 + 86329*D 4)
      | 1 => 6908*D 1^2 + 138563*D 2^2 + 406293*D 3^2 + 242723*D 4^2 + 22658*D 5^2 -
          611976*D 3*D 4 + 165153*D 3*D 5 - 140251*D 4*D 5 + D 2*(-464976*D 3 +
          337018*D 4 - 88297*D 5) + D 1*(-60871*D 2 + 99213*D 3 - 70237*D 4 + 18079*D 5)
      | 2 => 6908*D 2^2 + 104963*D 3^2 + 231153*D 4^2 + 104963*D 5^2 + 6908*D 6^2 -
          299076*D 4*D 5 + 67923*D 4*D 6 - 51001*D 5*D 6 + D 3*(-299076*D 4 + 179098*D 5 -
          38947*D 6) + D 2*(-51001*D 3 + 67923*D 4 - 38947*D 5 + 8209*D 6)
      | 3 => 22658*D 3^2 + 242723*D 4^2 + 406293*D 5^2 + 138563*D 6^2 + 6908*D 7^2 -
          464976*D 5*D 6 + 99213*D 5*D 7 - 60871*D 6*D 7 + D 4*(-611976*D 5 + 337018*D 6 -
          70237*D 7) + D 3*(-140251*D 4 + 165153*D 5 - 88297*D 6 + 18079*D 7)
      | 4 => 107918*D 4^2 + 1020563*D 5^2 + 1521393*D 6^2 + 482963*D 7^2 + 22658*D 8^2 -
          1704396*D 6*D 7 + 364863*D 6*D 8 - 208501*D 7*D 8 + D 5*(-2462076*D 6 +
          1358458*D 7 - 288007*D 8) + D 4*(-649501*D 5 + 758823*D 6 - 411487*D 7 + 86329*D 8) := by
  fin_cases k <;> rfl

/-- Definitional expansion of `hjWeno9Weights`. -/
theorem hjWeno9Weights_def (ε : ℝ) (D : Fin 9 → ℝ) :
    hjWeno9Weights ε D = wenoWeights ε hjWeno9LinearWeights (hjWeno9Beta D) := rfl

/-- Definitional expansion of `hjWeno9Left`. -/
theorem hjWeno9Left_def (ε : ℝ) (D : Fin 9 → ℝ) :
    hjWeno9Left ε D = wenoRecon ε hjWeno9LinearWeights (hjWeno9Beta D) (hjWeno9Substencil D) :=
  rfl

/-- Definitional expansion of `hjWeno9Right`. -/
theorem hjWeno9Right_def (ε : ℝ) (D : Fin 9 → ℝ) :
    hjWeno9Right ε D = hjWeno9Left ε (fun j ↦ D ⟨8 - j.val, by omega⟩) := rfl

/-- Strict positivity of every optimal WENO9 linear weight. -/
theorem hjWeno9LinearWeights_pos (k : Fin 5) : 0 < hjWeno9LinearWeights k := by
  fin_cases k <;> norm_num [hjWeno9LinearWeights_def]

/-- Partition of unity: the optimal WENO9 linear weights sum to `1`. -/
theorem sum_hjWeno9LinearWeights_eq_one : ∑ k : Fin 5, hjWeno9LinearWeights k = 1 := by
  rw [Fin.sum_univ_five]; norm_num [hjWeno9LinearWeights_def]

/-- Constant reproduction of each WENO9 candidate substencil. -/
@[simp] theorem hjWeno9Substencil_const (c : ℝ) (k : Fin 5) :
    hjWeno9Substencil (fun _ ↦ c) k = c := by fin_cases k <;> (rw [hjWeno9Substencil_def]; ring)

/-- Shift equivariance of each WENO9 candidate substencil under an additive constant `c`. -/
@[simp] theorem hjWeno9Substencil_add_const (D : Fin 9 → ℝ) (c : ℝ) (k : Fin 5) :
    hjWeno9Substencil (fun j ↦ D j + c) k = hjWeno9Substencil D k + c := by
  fin_cases k <;> (simp only [hjWeno9Substencil_def]; ring)

/-- Explicit expanded ninth-order linear WENO9 stencil in terms of `(D_{-5}, ..., D_3)`. -/
theorem hjWeno9Linear_eq (D : Fin 9 → ℝ) :
    hjWeno9Linear D = (1 / 630) * D 0 - (41 / 2520) * D 1 + (199 / 2520) * D 2 -
      (641 / 2520) * D 3 + (1879 / 2520) * D 4 + (275 / 504) * D 5 -
      (61 / 504) * D 6 + (11 / 504) * D 7 - (1 / 504) * D 8 := by
  rw [hjWeno9Linear_def, Fin.sum_univ_five]
  simp only [Fin.isValue, hjWeno9LinearWeights, hjWeno9Substencil]; ring

/-- Constant reproduction of the ideal ninth-order linear left-biased WENO9 stencil. -/
@[simp] theorem hjWeno9Linear_const (c : ℝ) : hjWeno9Linear (fun _ ↦ c) = c := by
  rw [hjWeno9Linear_eq]; ring

/-- Shift equivariance of the ideal ninth-order linear left-biased WENO9 stencil. -/
@[simp] theorem hjWeno9Linear_add_const (D : Fin 9 → ℝ) (c : ℝ) :
    hjWeno9Linear (fun j ↦ D j + c) = hjWeno9Linear D + c := by
  rw [hjWeno9Linear_eq, hjWeno9Linear_eq]; ring

/-- Constant reproduction of the ideal ninth-order linear right-biased WENO9 stencil. -/
@[simp] theorem hjWeno9LinearRight_const (c : ℝ) : hjWeno9LinearRight (fun _ ↦ c) = c :=
  hjWeno9Linear_const c

/-- Shift equivariance of the ideal ninth-order linear right-biased WENO9 stencil. -/
@[simp] theorem hjWeno9LinearRight_add_const (D : Fin 9 → ℝ) (c : ℝ) :
    hjWeno9LinearRight (fun j ↦ D j + c) = hjWeno9LinearRight D + c :=
  hjWeno9Linear_add_const (fun j ↦ D ⟨8 - j.val, by omega⟩) c

end Weno9Weights

/-! ### 2. Smoothness Indicator Theorems via `balsaraShuBeta` -/

section BalsaraShuWeno9

open Polynomial (C X)

/-- Five quartic basis polynomial families `hjWeno9BasisPoly k u : Polynomial ℝ` (`k, u : Fin 5`)
generating the Balsara–Shu $L^2(-1, 0)$ smoothness indicators `hjWeno9Beta D k`. -/
@[expose] noncomputable def hjWeno9BasisPoly (k u : Fin 5) : Polynomial ℝ :=
  let c : ℝ × ℝ × ℝ × ℝ × ℝ := match k.val, u.val with
    | 0, 0 => (1 / 5, 5 / 6, 7 / 8, 1 / 3, 1 / 24)
    | 0, 1 => (-21 / 20, -17 / 4, -17 / 4, -3 / 2, -1 / 6)
    | 0, 2 => (137 / 60, 35 / 4, 8, 5 / 2, 1 / 4)
    | 0, 3 => (-163 / 60, -109 / 12, -27 / 4, -11 / 6, -1 / 6)
    | 0, 4 => (137 / 60, 15 / 4, 17 / 8, 1 / 2, 1 / 24)
    | 1, 0 => (-1 / 20, -1 / 12, 1 / 8, 1 / 6, 1 / 24)
    | 1, 1 => (17 / 60, 5 / 12, -3 / 4, -5 / 6, -1 / 6)
    | 1, 2 => (-43 / 60, -3 / 4, 2, 3 / 2, 1 / 4)
    | 1, 3 => (77 / 60, -5 / 12, -9 / 4, -7 / 6, -1 / 6)
    | 1, 4 => (1 / 5, 5 / 6, 7 / 8, 1 / 3, 1 / 24)
    | 2, 0 => (1 / 30, 0, -1 / 8, 0, 1 / 24)
    | 2, 1 => (-13 / 60, 1 / 12, 3 / 4, -1 / 6, -1 / 6)
    | 2, 2 => (47 / 60, -5 / 4, -1, 1 / 2, 1 / 4)
    | 2, 3 => (9 / 20, 5 / 4, 1 / 4, -1 / 2, -1 / 6)
    | 2, 4 => (-1 / 20, -1 / 12, 1 / 8, 1 / 6, 1 / 24)
    | 3, 0 => (-1 / 20, 1 / 12, 1 / 8, -1 / 6, 1 / 24)
    | 3, 1 => (9 / 20, -5 / 4, 1 / 4, 1 / 2, -1 / 6)
    | 3, 2 => (47 / 60, 5 / 4, -1, -1 / 2, 1 / 4)
    | 3, 3 => (-13 / 60, -1 / 12, 3 / 4, 1 / 6, -1 / 6)
    | 3, 4 => (1 / 30, 0, -1 / 8, 0, 1 / 24)
    | 4, 0 => (1 / 5, -5 / 6, 7 / 8, -1 / 3, 1 / 24)
    | 4, 1 => (77 / 60, 5 / 12, -9 / 4, 7 / 6, -1 / 6)
    | 4, 2 => (-43 / 60, 3 / 4, 2, -3 / 2, 1 / 4)
    | 4, 3 => (17 / 60, -5 / 12, -3 / 4, 5 / 6, -1 / 6)
    | 4, 4 => (-1 / 20, 1 / 12, 1 / 8, -1 / 6, 1 / 24)
    | _, _ => (0, 0, 0, 0, 0)
  C c.1 + C c.2.1 * X + C c.2.2.1 * X ^ 2 + C c.2.2.2.1 * X ^ 3 + C c.2.2.2.2 * X ^ 4

private lemma integral_sq_cubic (a₀ a₁ a₂ a₃ : ℝ) :
    ∫ x in (-1 : ℝ)..0, (a₀ + a₁ * x + a₂ * x ^ 2 + a₃ * x ^ 3) ^ 2 =
      a₀ ^ 2 - a₀ * a₁ + (2 * a₀ * a₂ + a₁ ^ 2) / 3 - (a₀ * a₃ + a₁ * a₂) / 2 +
        (2 * a₁ * a₃ + a₂ ^ 2) / 5 - a₂ * a₃ / 3 + a₃ ^ 2 / 7 := by
  let c : Fin 7 → ℝ := fun m ↦ match m with
    | 0 => a₀ ^ 2 | 1 => 2 * a₀ * a₁ | 2 => 2 * a₀ * a₂ + a₁ ^ 2
    | 3 => 2 * a₀ * a₃ + 2 * a₁ * a₂ | 4 => 2 * a₁ * a₃ + a₂ ^ 2
    | 5 => 2 * a₂ * a₃ | 6 => a₃ ^ 2
  have hsum : ∀ x : ℝ, (a₀ + a₁ * x + a₂ * x ^ 2 + a₃ * x ^ 3) ^ 2 =
      ∑ m : Fin 7, c m * x ^ m.val := fun x ↦ by rw [Fin.sum_univ_seven]; dsimp [c]; ring
  simp_rw [hsum]
  rw [intervalIntegral.integral_finsetSum fun m _ ↦
    (continuous_const.mul (continuous_pow m.val)).intervalIntegrable (-1) 0]
  simp only [intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero _)]
  rw [Fin.sum_univ_seven]; dsimp [c]; norm_num; ring

private lemma balsaraShuBeta_fin5_cubic (q : Fin 5 → Polynomial ℝ) (d : Fin 5 → ℝ)
    (a₀ a₁ a₂ a₃ : Fin 4 → ℝ)
    (hl : ∀ (l : Fin 4) (x : ℝ),
      Polynomial.eval x (∑ u : Fin 5, d u • Polynomial.derivative^[l.val + 1] (q u)) =
        a₀ l + a₁ l * x + a₂ l * x ^ 2 + a₃ l * x ^ 3) :
    balsaraShuBeta q d =
      ∑ l : Fin 4, (a₀ l ^ 2 - a₀ l * a₁ l + (2 * a₀ l * a₂ l + a₁ l ^ 2) / 3 -
        (a₀ l * a₃ l + a₁ l * a₂ l) / 2 + (2 * a₁ l * a₃ l + a₂ l ^ 2) / 5 -
        a₂ l * a₃ l / 3 + a₃ l ^ 2 / 7) := by
  have hico : ∀ f : ℕ → ℝ, ∑ l ∈ Finset.Ico 1 5, f l = f 1 + f 2 + f 3 + f 4 := fun f ↦ by
    rw [Finset.sum_Ico_eq_sum_range]; simp [Finset.sum_range_succ]
  have hint (l : Fin 4) : ∫ x in (-1 : ℝ)..0,
      (Polynomial.eval x (∑ u : Fin 5, d u • Polynomial.derivative^[l.val + 1] (q u))) ^ 2 =
      a₀ l ^ 2 - a₀ l * a₁ l + (2 * a₀ l * a₂ l + a₁ l ^ 2) / 3 -
        (a₀ l * a₃ l + a₁ l * a₂ l) / 2 + (2 * a₁ l * a₃ l + a₂ l ^ 2) / 5 -
        a₂ l * a₃ l / 3 + a₃ l ^ 2 / 7 := by
    simp_rw [hl l]; exact integral_sq_cubic (a₀ l) (a₁ l) (a₂ l) (a₃ l)
  rw [balsaraShuBeta_def, hico, Fin.sum_univ_four]
  have h0 := hint 0; have h1 := hint 1; have h2 := hint 2
  have h3 : ∫ x in (-1 : ℝ)..0,
      (Polynomial.eval x (∑ u : Fin 5, d u • Polynomial.derivative^[4] (q u))) ^ 2 = _ := hint 3
  dsimp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, zero_add] at h0 h1 h2
  rw [h0, h1, h2, h3]

private lemma eval_linearComb_derivative (q : Fin 5 → Polynomial ℝ) (d : Fin 5 → ℝ)
    (l : ℕ) (x : ℝ) :
    Polynomial.eval x (∑ u : Fin 5, d u • Polynomial.derivative^[l] (q u)) =
      ∑ u : Fin 5, d u * (Polynomial.derivative^[l] (q u)).eval x := by
  rw [Polynomial.eval_finsetSum]
  exact Finset.sum_congr rfl fun u _ ↦ by rw [Polynomial.eval_smul, smul_eq_mul]

private lemma quartic_add (a₀ a₁ a₂ a₃ a₄ b₀ b₁ b₂ b₃ b₄ : ℝ) :
    (C a₀ + C a₁ * X + C a₂ * X ^ 2 + C a₃ * X ^ 3 + C a₄ * X ^ 4) +
      (C b₀ + C b₁ * X + C b₂ * X ^ 2 + C b₃ * X ^ 3 + C b₄ * X ^ 4) =
      C (a₀ + b₀) + C (a₁ + b₁) * X + C (a₂ + b₂) * X ^ 2 +
        C (a₃ + b₃) * X ^ 3 + C (a₄ + b₄) * X ^ 4 := by simp only [Polynomial.C_add]; ring

private lemma quartic_ext (a₀ a₁ a₂ a₃ a₄ b₀ b₁ b₂ b₃ b₄ : ℝ)
    (h₀ : a₀ = b₀) (h₁ : a₁ = b₁) (h₂ : a₂ = b₂) (h₃ : a₃ = b₃) (h₄ : a₄ = b₄) :
    C a₀ + C a₁ * X + C a₂ * X ^ 2 + C a₃ * X ^ 3 + C a₄ * X ^ 4 =
      C b₀ + C b₁ * X + C b₂ * X ^ 2 + C b₃ * X ^ 3 + C b₄ * X ^ 4 := by subst h₀ h₁ h₂ h₃ h₄; rfl

private lemma quartic_coeffs (a₀ a₁ a₂ a₃ a₄ : ℝ) :
    (C a₀ + C a₁ * X + C a₂ * X ^ 2 + C a₃ * X ^ 3 + C a₄ * X ^ 4).coeff 1 = a₁ ∧
      (C a₀ + C a₁ * X + C a₂ * X ^ 2 + C a₃ * X ^ 3 + C a₄ * X ^ 4).coeff 2 = a₂ ∧
      (C a₀ + C a₁ * X + C a₂ * X ^ 2 + C a₃ * X ^ 3 + C a₄ * X ^ 4).coeff 3 = a₃ ∧
      (C a₀ + C a₁ * X + C a₂ * X ^ 2 + C a₃ * X ^ 3 + C a₄ * X ^ 4).coeff 4 = a₄ := by simp

private lemma quartic_comp_neg_one_sub (a₀ a₁ a₂ a₃ a₄ : ℝ) :
    (C a₀ + C a₁ * X + C a₂ * X ^ 2 + C a₃ * X ^ 3 + C a₄ * X ^ 4).comp (-C 1 - X) =
      C (a₀ - a₁ + a₂ - a₃ + a₄) + C (-a₁ + 2 * a₂ - 3 * a₃ + 4 * a₄) * X +
        C (a₂ - 3 * a₃ + 6 * a₄) * X ^ 2 + C (-a₃ + 4 * a₄) * X ^ 3 + C a₄ * X ^ 4 := by
  simp only [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.C_comp,
    Polynomial.X_comp, Polynomial.C_1, map_sub, map_add, map_neg, map_mul, map_ofNat]; ring

private lemma derivative_iterate_comp_neg_one_sub (P : Polynomial ℝ) :
    ∀ l : ℕ, Polynomial.derivative^[l] (P.comp (-C 1 - X)) =
      (-1 : ℝ) ^ l • ((Polynomial.derivative^[l] P).comp (-C 1 - X))
  | 0 => by simp
  | l + 1 => by
      rw [Function.iterate_succ_apply', derivative_iterate_comp_neg_one_sub P l,
        Polynomial.derivative_smul, Polynomial.derivative_comp, Polynomial.derivative_sub,
        Polynomial.derivative_neg, Polynomial.derivative_C, neg_zero, Polynomial.derivative_X,
        zero_sub, Function.iterate_succ_apply', pow_succ]
      ext m; simp [mul_comm]

private lemma derivative_iterate_smul_sum (l : ℕ) (f : Fin 5 → Polynomial ℝ) (c : Fin 5 → ℝ) :
    Polynomial.derivative^[l] (∑ u : Fin 5, c u • f u) =
      ∑ u : Fin 5, c u • Polynomial.derivative^[l] (f u) := by
  induction l with
  | zero => rfl
  | succ m ihm =>
      rw [Function.iterate_succ_apply', ihm, map_sum]
      exact Finset.sum_congr rfl fun u _ ↦ by
        rw [Polynomial.derivative_smul, Function.iterate_succ_apply']

private lemma balsaraShuBeta_mirror (q q' : Fin 5 → Polynomial ℝ)
    (hq : ∀ u : Fin 5, q' u = (q ⟨4 - u.val, by omega⟩).comp (-C 1 - X)) (d : Fin 5 → ℝ) :
    balsaraShuBeta q' d = balsaraShuBeta q (fun u ↦ d ⟨4 - u.val, by omega⟩) := by
  let d' : Fin 5 → ℝ := fun u ↦ d ⟨4 - u.val, by omega⟩
  have hsum : (∑ u : Fin 5, d u • q' u) = (∑ u : Fin 5, d' u • q u).comp (-C 1 - X) := by
    have hi : (⟨4 - (0 : Fin 5).val, by omega⟩ : Fin 5) = 4 ∧
        (⟨4 - (1 : Fin 5).val, by omega⟩ : Fin 5) = 3 ∧
            (⟨4 - (2 : Fin 5).val, by omega⟩ : Fin 5) = 2 ∧
        (⟨4 - (3 : Fin 5).val, by omega⟩ : Fin 5) = 1 ∧
        (⟨4 - (4 : Fin 5).val, by omega⟩ : Fin 5) = 0 := ⟨rfl, rfl, rfl, rfl, rfl⟩
    rw [Fin.sum_univ_five, Fin.sum_univ_five]
    simp only [Fin.isValue, hq, d', hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2,
      Polynomial.add_comp, Polynomial.smul_comp]; abel
  rw [balsaraShuBeta_def, balsaraShuBeta_def]; refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hev (x : ℝ) : (Polynomial.eval x (∑ u : Fin 5, d u • Polynomial.derivative^[l] (q' u))) ^ 2
      = (Polynomial.eval (-1 - x) (∑ u : Fin 5, d' u • Polynomial.derivative^[l] (q u))) ^ 2 := by
    rw [← derivative_iterate_smul_sum l q' d, hsum, derivative_iterate_comp_neg_one_sub,
      ← derivative_iterate_smul_sum l q d', Polynomial.eval_smul, smul_eq_mul,
      Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_neg, Polynomial.eval_C,
      Polynomial.eval_X, mul_pow, ← pow_mul, mul_comm l 2, pow_mul, neg_one_sq, one_pow, one_mul]
  simp_rw [hev]; simpa using intervalIntegral.integral_comp_sub_left
    (fun y ↦ (Polynomial.eval y (∑ u : Fin 5, d' u • Polynomial.derivative^[l] (q u))) ^ 2)
    (-1 : ℝ) (a := (-1 : ℝ)) (b := (0 : ℝ))

end BalsaraShuWeno9

end NumericalAnalysis

section

open Polynomial (C X)
open NumericalAnalysis

namespace PaperLib.NumericalAnalysis

/-- Mirror symmetry relating quartic basis polynomial families `3, 4` to `1, 0` on `[-1, 0]`. -/
theorem hjWeno9BasisPoly_mirror :
    (∀ u : Fin 5, hjWeno9BasisPoly 4 u =
      (hjWeno9BasisPoly 0 ⟨4 - u.val, by omega⟩).comp (-C 1 - X)) ∧
    (∀ u : Fin 5, hjWeno9BasisPoly 3 u =
      (hjWeno9BasisPoly 1 ⟨4 - u.val, by omega⟩).comp (-C 1 - X)) := by
  constructor <;> intro u <;>
    rcases (by fin_cases u <;> simp : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4) with
      rfl | rfl | rfl | rfl | rfl <;>
    (dsimp only [hjWeno9BasisPoly]; rw [quartic_comp_neg_one_sub]; exact quartic_ext _ _ _ _ _
       _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))

end PaperLib.NumericalAnalysis

end

namespace NumericalAnalysis

section BalsaraShuWeno9

open Polynomial (C X)

private noncomputable def weno9DerivConst (k : Fin 3) (d : Fin 5 → ℝ) (l : ℕ) : ℝ :=
  match k.val, l with
  | 0, 0 => 5 / 6 * d 0 - 17 / 4 * d 1 + 35 / 4 * d 2 - 109 / 12 * d 3 + 15 / 4 * d 4
  | 0, 1 => 7 / 4 * d 0 - 17 / 2 * d 1 + 16 * d 2 - 27 / 2 * d 3 + 17 / 4 * d 4
  | 0, 2 => 2 * d 0 - 9 * d 1 + 15 * d 2 - 11 * d 3 + 3 * d 4
  | 0, 3 => d 0 - 4 * d 1 + 6 * d 2 - 4 * d 3 + d 4
  | 1, 0 => -1 / 12 * d 0 + 5 / 12 * d 1 - 3 / 4 * d 2 - 5 / 12 * d 3 + 5 / 6 * d 4
  | 1, 1 => 1 / 4 * d 0 - 3 / 2 * d 1 + 4 * d 2 - 9 / 2 * d 3 + 7 / 4 * d 4
  | 1, 2 => d 0 - 5 * d 1 + 9 * d 2 - 7 * d 3 + 2 * d 4
  | 1, 3 => d 0 - 4 * d 1 + 6 * d 2 - 4 * d 3 + d 4
  | 2, 0 => 1 / 12 * d 1 - 5 / 4 * d 2 + 5 / 4 * d 3 - 1 / 12 * d 4
  | 2, 1 => -1 / 4 * d 0 + 3 / 2 * d 1 - 2 * d 2 + 1 / 2 * d 3 + 1 / 4 * d 4
  | 2, 2 => -d 1 + 3 * d 2 - 3 * d 3 + d 4
  | 2, 3 => d 0 - 4 * d 1 + 6 * d 2 - 4 * d 3 + d 4
  | _, _ => 0

private lemma balsaraShuBeta_k012 (k : Fin 3) (d : Fin 5 → ℝ) :
    balsaraShuBeta (hjWeno9BasisPoly ⟨k.val, by omega⟩) d =
      ∑ l : Fin 4,
        let a₀ := weno9DerivConst k d l.val; let a₁ := weno9DerivConst k d (l.val + 1)
        let a₂ := (1 / 2) * weno9DerivConst k d (l.val + 2)
        let a₃ := (1 / 6) * weno9DerivConst k d (l.val + 3)
        (a₀ ^ 2 - a₀ * a₁ + (2 * a₀ * a₂ + a₁ ^ 2) / 3 - (a₀ * a₃ + a₁ * a₂) / 2 +
          (2 * a₁ * a₃ + a₂ ^ 2) / 5 - a₂ * a₃ / 3 + a₃ ^ 2 / 7) := by
  refine balsaraShuBeta_fin5_cubic _ d _ _ _ _ fun l x ↦ ?_
  rw [eval_linearComb_derivative, Fin.sum_univ_five]
  fin_cases k <;> fin_cases l <;>
    simp [hjWeno9BasisPoly, weno9DerivConst, Function.iterate_succ_apply'] <;> ring

/-- Exact Balsara–Shu $L^2(-1, 0)$ integral representation of `hjWeno9Beta`. -/
theorem hjWeno9Beta_eq_5040_mul_balsaraShuBeta (D : Fin 9 → ℝ) (k : Fin 5) :
    hjWeno9Beta D k =
      5040 * balsaraShuBeta (hjWeno9BasisPoly k) (fun u ↦ D ⟨k.val + u.val, by omega⟩) := by
  rcases (by fin_cases k <;> simp : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4) with
    rfl | rfl | rfl | rfl | rfl
  · rw [show (0 : Fin 5) = ⟨(0 : Fin 3).val, by omega⟩ from rfl, balsaraShuBeta_k012 0]
    rw [Fin.sum_univ_four, hjWeno9Beta_def]; simp [weno9DerivConst]; ring
  · rw [show (1 : Fin 5) = ⟨(1 : Fin 3).val, by omega⟩ from rfl, balsaraShuBeta_k012 1]
    rw [Fin.sum_univ_four, hjWeno9Beta_def]; simp [weno9DerivConst]; ring
  · rw [show (2 : Fin 5) = ⟨(2 : Fin 3).val, by omega⟩ from rfl, balsaraShuBeta_k012 2]
    rw [Fin.sum_univ_four, hjWeno9Beta_def]; simp [weno9DerivConst]; ring
  · rw [balsaraShuBeta_mirror _ _ PaperLib.NumericalAnalysis.hjWeno9BasisPoly_mirror.2,
      show (1 : Fin 5) = ⟨(1 : Fin 3).val, by omega⟩ from rfl, balsaraShuBeta_k012 1,
      Fin.sum_univ_four, hjWeno9Beta_def]; simp [weno9DerivConst]; ring
  · rw [balsaraShuBeta_mirror _ _ PaperLib.NumericalAnalysis.hjWeno9BasisPoly_mirror.1,
      show (0 : Fin 5) = ⟨(0 : Fin 3).val, by omega⟩ from rfl, balsaraShuBeta_k012 0,
      Fin.sum_univ_four, hjWeno9Beta_def]; simp [weno9DerivConst]; ring

/-- Partition of unity for each quartic basis polynomial family `hjWeno9BasisPoly k`. -/
theorem sum_hjWeno9BasisPoly_eq_one (k : Fin 5) : ∑ u : Fin 5, hjWeno9BasisPoly k u = 1 := by
  rw [Fin.sum_univ_five]
  rcases (by fin_cases k <;> simp : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4) with
    rfl | rfl | rfl | rfl | rfl <;>
    (dsimp only [hjWeno9BasisPoly]; simp only [quartic_add]; exact (quartic_ext _ _ _ _ _ 1 0 0 0 0
       (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans (by simp))

/-- Unconditional nonnegativity of the WENO9 smoothness indicators `hjWeno9Beta D k`. -/
theorem hjWeno9Beta_nonneg (D : Fin 9 → ℝ) (k : Fin 5) : 0 ≤ hjWeno9Beta D k := by
  rw [hjWeno9Beta_eq_5040_mul_balsaraShuBeta]
  exact mul_nonneg (by norm_num) (balsaraShuBeta_nonneg _ _)

/-- Exact vanishing characterization: `hjWeno9Beta D k = 0` iff `D` is constant on `k .. k + 4`. -/
theorem hjWeno9Beta_eq_zero_iff (D : Fin 9 → ℝ) (k : Fin 5) :
    hjWeno9Beta D k = 0 ↔ ∀ u : Fin 5, D ⟨k.val + u.val, by omega⟩ = D ⟨k.val, by omega⟩ := by
  let d : Fin 5 → ℝ := fun u ↦ D ⟨k.val + u.val, by omega⟩
  change hjWeno9Beta D k = 0 ↔ ∀ u : Fin 5, d u = d 0
  rw [hjWeno9Beta_eq_5040_mul_balsaraShuBeta, mul_eq_zero,
    or_iff_right (by norm_num : (5040 : ℝ) ≠ 0), balsaraShuBeta_eq_zero_iff (by omega : 2 ≤ 5)]
  constructor
  · intro hderiv
    have hc (m : Fin 4) : ∑ u : Fin 5, d u * (hjWeno9BasisPoly k u).coeff (m.val + 1) = 0 := by
      have hm := congrArg (fun p : Polynomial ℝ ↦ p.coeff m.val) hderiv
      rw [Polynomial.coeff_derivative, Polynomial.coeff_zero] at hm
      have hcz := (mul_eq_zero.mp hm).resolve_right (by positivity)
      change (∑ u : Fin 5, d u • hjWeno9BasisPoly k u).coeff (m.val + 1) = 0 at hcz
      simpa only [Fin.sum_univ_five, Polynomial.coeff_add, AddMonoidAlgebra.coeff_smul_apply,
        smul_eq_mul] using hcz
    have h1 : ∑ u : Fin 5, d u * (hjWeno9BasisPoly k u).coeff 1 = 0 := hc 0
    have h2 : ∑ u : Fin 5, d u * (hjWeno9BasisPoly k u).coeff 2 = 0 := hc 1
    have h3 : ∑ u : Fin 5, d u * (hjWeno9BasisPoly k u).coeff 3 = 0 := hc 2
    have h4 : ∑ u : Fin 5, d u * (hjWeno9BasisPoly k u).coeff 4 = 0 := hc 3
    rw [Fin.sum_univ_five] at h1 h2 h3 h4
    have hfin : (0 : Fin 5).val = 0 ∧ (1 : Fin 5).val = 1 ∧ (2 : Fin 5).val = 2 ∧
        (3 : Fin 5).val = 3 ∧ (4 : Fin 5).val = 4 := ⟨rfl, rfl, rfl, rfl, rfl⟩
    have hconst : d 1 = d 0 ∧ d 2 = d 0 ∧ d 3 = d 0 ∧ d 4 = d 0 := by
      rcases (by fin_cases k <;> simp : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4) with
        rfl | rfl | rfl | rfl | rfl <;>
        (simp only [hjWeno9BasisPoly, hfin.1, hfin.2.1, hfin.2.2.1, hfin.2.2.2.1, hfin.2.2.2.2,
           (quartic_coeffs _ _ _ _ _).1, (quartic_coeffs _ _ _ _ _).2.1,
           (quartic_coeffs _ _ _ _ _).2.2.1, (quartic_coeffs _ _ _ _ _).2.2.2] at h1 h2 h3 h4
         exact ⟨by linarith, by linarith, by linarith, by linarith⟩)
    intro u; rcases (by fin_cases u <;> simp : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4) with
      rfl | rfl | rfl | rfl | rfl <;> simp [hconst.1, hconst.2.1, hconst.2.2.1, hconst.2.2.2]
  · intro hconst
    have hsum : (∑ u : Fin 5, d u • hjWeno9BasisPoly k u) = C (d 0) := by
      simp_rw [hconst _]; rw [← Finset.smul_sum, sum_hjWeno9BasisPoly_eq_one k]
      simp [Algebra.smul_def]
    rw [hsum, Polynomial.derivative_C]

/-- Vanishing of the WENO9 smoothness indicators on constant data. -/
@[simp] theorem hjWeno9Beta_const (c : ℝ) (k : Fin 5) :
    hjWeno9Beta (fun _ ↦ c) k = 0 := (hjWeno9Beta_eq_zero_iff (fun _ ↦ c) k).mpr fun _ ↦ rfl

private lemma derivative_iterate_C {l : ℕ} (hl : 1 ≤ l) (c : ℝ) :
    Polynomial.derivative^[l] (C c) = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hl
  rw [Function.iterate_succ_apply, Polynomial.derivative_C]; clear hl
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', ih, Polynomial.derivative_zero]

/-- Shift invariance of the WENO9 smoothness indicators under an additive constant `c`. -/
@[simp] theorem hjWeno9Beta_add_const (D : Fin 9 → ℝ) (c : ℝ) (k : Fin 5) :
    hjWeno9Beta (fun j ↦ D j + c) k = hjWeno9Beta D k := by
  rw [hjWeno9Beta_eq_5040_mul_balsaraShuBeta, hjWeno9Beta_eq_5040_mul_balsaraShuBeta]
  congr 1; rw [balsaraShuBeta_def, balsaraShuBeta_def]; refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hlpos : 1 ≤ l := (Finset.mem_Ico.mp hl).1
  have hmap : (∑ u : Fin 5, Polynomial.derivative^[l] (hjWeno9BasisPoly k u)) =
      Polynomial.derivative^[l] (∑ u : Fin 5, hjWeno9BasisPoly k u) := by
    simpa only [one_smul] using
      (derivative_iterate_smul_sum l (hjWeno9BasisPoly k) (fun _ ↦ 1)).symm
  have hzero : (∑ u : Fin 5, c • Polynomial.derivative^[l] (hjWeno9BasisPoly k u)) = 0 := by
    rw [← Finset.smul_sum, hmap, sum_hjWeno9BasisPoly_eq_one k,
      show (1 : Polynomial ℝ) = C 1 by rfl, derivative_iterate_C hlpos 1, smul_zero]
  simp_rw [add_smul, Finset.sum_add_distrib, hzero, add_zero]

/-- Positivity of each nonlinear WENO9 weight when `0 < ε`. -/
theorem hjWeno9Weights_pos {ε : ℝ} (hε : 0 < ε) (D : Fin 9 → ℝ) (k : Fin 5) :
    0 < hjWeno9Weights ε D k := wenoWeights_pos hε hjWeno9LinearWeights_pos (hjWeno9Beta_nonneg D) k

/-- Nonnegativity of each nonlinear WENO9 weight when `0 < ε`. -/
theorem hjWeno9Weights_nonneg {ε : ℝ} (hε : 0 < ε) (D : Fin 9 → ℝ) (k : Fin 5) :
    0 ≤ hjWeno9Weights ε D k := (hjWeno9Weights_pos hε D k).le

/-- Partition of unity for the nonlinear WENO9 weights when `0 < ε`. -/
theorem sum_hjWeno9Weights_eq_one {ε : ℝ} (hε : 0 < ε) (D : Fin 9 → ℝ) :
    ∑ k : Fin 5, hjWeno9Weights ε D k = 1 :=
  sum_wenoWeights_eq_one (by omega) hε hjWeno9LinearWeights_pos (hjWeno9Beta_nonneg D)

/-- Strict upper bound `hjWeno9Weights ε D k < 1` when `0 < ε`. -/
theorem hjWeno9Weights_lt_one {ε : ℝ} (hε : 0 < ε) (D : Fin 9 → ℝ) (k : Fin 5) :
    hjWeno9Weights ε D k < 1 :=
  wenoWeights_lt_one (by omega) hε hjWeno9LinearWeights_pos (hjWeno9Beta_nonneg D) k

/-- Strict open-unit-interval containment `hjWeno9Weights ε D k ∈ (0, 1)` when `0 < ε`. -/
theorem hjWeno9Weights_mem_Ioo {ε : ℝ} (hε : 0 < ε) (D : Fin 9 → ℝ) (k : Fin 5) :
    hjWeno9Weights ε D k ∈ Set.Ioo 0 1 :=
  wenoWeights_mem_Ioo (by omega) hε hjWeno9LinearWeights_pos (hjWeno9Beta_nonneg D) k

/-- On constant data, nonlinear WENO9 weights recover the optimal linear weights (`0 < ε`). -/
@[simp] theorem hjWeno9Weights_eq_linear_of_const {ε : ℝ} (hε : 0 < ε) (c : ℝ) (k : Fin 5) :
    hjWeno9Weights ε (fun _ ↦ c) k = hjWeno9LinearWeights k :=
  wenoWeights_eq_of_beta_zero hε sum_hjWeno9LinearWeights_eq_one (hjWeno9Beta_const c) k

/-- Shift invariance of the nonlinear WENO9 weights under an additive constant `c`. -/
@[simp] theorem hjWeno9Weights_add_const (ε : ℝ) (D : Fin 9 → ℝ) (c : ℝ) (k : Fin 5) :
    hjWeno9Weights ε (fun j ↦ D j + c) k = hjWeno9Weights ε D k := by simp [hjWeno9Weights_def]

/-- Constant reproduction of the nonlinear left-biased WENO9 reconstruction (`0 < ε`). -/
@[simp] theorem hjWeno9Left_const {ε : ℝ} (hε : 0 < ε) (c : ℝ) :
    hjWeno9Left ε (fun _ ↦ c) = c := by
  have hsub : hjWeno9Substencil (fun _ ↦ c) = fun _ ↦ c := funext (hjWeno9Substencil_const c)
  rw [hjWeno9Left_def, hsub]
  exact wenoRecon_const (by omega) hε hjWeno9LinearWeights_pos (hjWeno9Beta_nonneg _) c

/-- Constant reproduction of the nonlinear right-biased WENO9 reconstruction (`0 < ε`). -/
@[simp] theorem hjWeno9Right_const {ε : ℝ} (hε : 0 < ε) (c : ℝ) :
    hjWeno9Right ε (fun _ ↦ c) = c := hjWeno9Left_const hε c

/-- Shift equivariance of the nonlinear left-biased WENO9 reconstruction (`0 < ε`). -/
@[simp] theorem hjWeno9Left_add_const {ε : ℝ} (hε : 0 < ε) (D : Fin 9 → ℝ) (c : ℝ) :
    hjWeno9Left ε (fun j ↦ D j + c) = hjWeno9Left ε D + c := by
  rw [hjWeno9Left_def, hjWeno9Left_def, funext (hjWeno9Substencil_add_const D c),
    funext (hjWeno9Beta_add_const D c)]
  exact wenoRecon_add_const (by omega) hε hjWeno9LinearWeights_pos (hjWeno9Beta_nonneg D)
    (hjWeno9Substencil D) c

/-- Shift equivariance of the nonlinear right-biased WENO9 reconstruction (`0 < ε`). -/
@[simp] theorem hjWeno9Right_add_const {ε : ℝ} (hε : 0 < ε) (D : Fin 9 → ℝ) (c : ℝ) :
    hjWeno9Right ε (fun j ↦ D j + c) = hjWeno9Right ε D + c :=
  hjWeno9Left_add_const hε (fun j ↦ D ⟨8 - j.val, by omega⟩) c

end BalsaraShuWeno9

/-! ### 3. 1D and Multi-D Derivative Operators, Order Conditions, and Accuracy -/

section StencilsAndAccuracy

/-- Dimensionless nodal offsets `[-5, -4, -3, -2, -1, 0, 1, 2, 3, 4]` for left-biased WENO9. -/
@[expose] noncomputable def hjWeno9LeftOffs : Fin 10 → ℝ := fun j ↦ (j : ℝ) - 5

/-- Dimensionless nodal offsets `[-4, -3, -2, -1, 0, 1, 2, 3, 4, 5]` for right-biased WENO9. -/
@[expose] noncomputable def hjWeno9RightOffs : Fin 10 → ℝ := fun j ↦ (j : ℝ) - 4

/-- Ten-point nodal derivative weights for each fifth-order left-biased WENO9 substencil. -/
@[expose] noncomputable def hjWeno9SubstencilLeftWeights (k : Fin 5) : Fin 10 → ℝ :=
    match k.val with
  | 0 => fun j ↦ match j.val with
    | 0 => -1 / 5 | 1 => 5 / 4 | 2 => -10 / 3 | 3 => 5 | 4 => -5 | 5 => 137 / 60 | _ => 0
  | 1 => fun j ↦ match j.val with
    | 1 => 1 / 20 | 2 => -1 / 3 | 3 => 1 | 4 => -2 | 5 => 13 / 12 | 6 => 1 / 5 | _ => 0
  | 2 => fun j ↦ match j.val with
    | 2 => -1 / 30 | 3 => 1 / 4 | 4 => -1 | 5 => 1 / 3 | 6 => 1 / 2 | 7 => -1 / 20 | _ => 0
  | 3 => fun j ↦ match j.val with
    | 3 => 1 / 20 | 4 => -1 / 2 | 5 => -1 / 3 | 6 => 1 | 7 => -1 / 4 | 8 => 1 / 30 | _ => 0
  | _ => fun j ↦ match j.val with
    | 4 => -1 / 5 | 5 => -13 / 12 | 6 => 2 | 7 => -1 | 8 => 1 / 3 | 9 => -1 / 20 | _ => 0

/-- Optimal ninth-order nodal weights for `hjWeno9LinearDerivLeft` at `hjWeno9LeftOffs`. -/
@[expose] noncomputable def hjWeno9LinearLeftWeights : Fin 10 → ℝ := fun j ↦ match j.val with
  | 0 => -1 / 630 | 1 => 1 / 56 | 2 => -2 / 21 | 3 => 1 / 3 | 4 => -1
  | 5 => 1 / 5 | 6 => 2 / 3 | 7 => -1 / 7 | 8 => 1 / 42 | _ => -1 / 504

/-- Optimal ninth-order nodal weights for `hjWeno9LinearDerivRight` at `hjWeno9RightOffs`. -/
@[expose] noncomputable def hjWeno9LinearRightWeights : Fin 10 → ℝ :=
  fun j ↦ -hjWeno9LinearLeftWeights ⟨9 - j.val, by omega⟩

/-- 1D left-biased (`∂⁻`) HJ-WENO9 derivative operator at spacing `h`. -/
@[expose] noncomputable def hjWeno9DerivLeft (ε h : ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  hjWeno9Left ε (fun j : Fin 9 ↦ (u (x + ((j : ℝ) - 4) * h) - u (x + ((j : ℝ) - 5) * h)) / h)

/-- 1D right-biased (`∂⁺`) HJ-WENO9 derivative operator at spacing `h`. -/
@[expose] noncomputable def hjWeno9DerivRight (ε h : ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  hjWeno9Right ε (fun j : Fin 9 ↦ (u (x + ((j : ℝ) - 3) * h) - u (x + ((j : ℝ) - 4) * h)) / h)

/-- 1D ideal ninth-order linear left-biased WENO9 derivative operator at spacing `h`. -/
@[expose] noncomputable def hjWeno9LinearDerivLeft (h : ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  hjWeno9Linear (fun j : Fin 9 ↦ (u (x + ((j : ℝ) - 4) * h) - u (x + ((j : ℝ) - 5) * h)) / h)

/-- 1D ideal ninth-order linear right-biased WENO9 derivative operator at spacing `h`. -/
@[expose] noncomputable def hjWeno9LinearDerivRight (h : ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  hjWeno9LinearRight (fun j : Fin 9 ↦
    (u (x + ((j : ℝ) - 3) * h) - u (x + ((j : ℝ) - 4) * h)) / h)

/-- Definitional expansion of `hjWeno9DerivLeft`. -/
theorem hjWeno9DerivLeft_def (ε h : ℝ) (u : ℝ → ℝ) (x : ℝ) : hjWeno9DerivLeft ε h u x =
    hjWeno9Left ε (fun j : Fin 9 ↦ (u (x + ((j : ℝ) - 4) * h) - u (x + ((j : ℝ) - 5) * h)) / h) :=
  rfl

/-- Definitional expansion of `hjWeno9DerivRight`. -/
theorem hjWeno9DerivRight_def (ε h : ℝ) (u : ℝ → ℝ) (x : ℝ) : hjWeno9DerivRight ε h u x =
    hjWeno9Right ε (fun j : Fin 9 ↦
      (u (x + ((j : ℝ) - 3) * h) - u (x + ((j : ℝ) - 4) * h)) / h) := rfl

/-- Definitional expansion of `hjWeno9LinearDerivLeft`. -/
theorem hjWeno9LinearDerivLeft_def (h : ℝ) (u : ℝ → ℝ) (x : ℝ) : hjWeno9LinearDerivLeft h u x =
    hjWeno9Linear (fun j : Fin 9 ↦ (u (x + ((j : ℝ) - 4) * h) - u (x + ((j : ℝ) - 5) * h)) / h) :=
  rfl

/-- Definitional expansion of `hjWeno9LinearDerivRight`. -/
theorem hjWeno9LinearDerivRight_def (h : ℝ) (u : ℝ → ℝ) (x : ℝ) : hjWeno9LinearDerivRight h u x =
    hjWeno9LinearRight (fun j : Fin 9 ↦
      (u (x + ((j : ℝ) - 3) * h) - u (x + ((j : ℝ) - 4) * h)) / h) := rfl

/-- Expresses each candidate substencil `hjWeno9Substencil ... k` via `fdStencilOp`. -/
theorem hjWeno9Substencil_left_eq_fdStencilOp (k : Fin 5) (h : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    hjWeno9Substencil (fun j : Fin 9 ↦
        (u (x + ((j : ℝ) - 4) * h) - u (x + ((j : ℝ) - 5) * h)) / h) k =
      fdStencilOp (hjWeno9SubstencilLeftWeights k) hjWeno9LeftOffs h u x := by
  rw [fdStencilOp_def, sum_univ_ten]; fin_cases k <;>
    (simp only [hjWeno9Substencil, hjWeno9SubstencilLeftWeights, hjWeno9LeftOffs]; norm_num; ring)

/-- Expresses `hjWeno9LinearDerivLeft` via `fdStencilOp`. -/
theorem hjWeno9LinearDerivLeft_eq_fdStencilOp (h : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    hjWeno9LinearDerivLeft h u x = fdStencilOp hjWeno9LinearLeftWeights hjWeno9LeftOffs h u x := by
  rw [hjWeno9LinearDerivLeft_def, hjWeno9Linear_eq, fdStencilOp_def, sum_univ_ten]
  simp only [hjWeno9LinearLeftWeights, hjWeno9LeftOffs]; norm_num; ring

/-- Expresses `hjWeno9LinearDerivRight` via `fdStencilOp`. -/
theorem hjWeno9LinearDerivRight_eq_fdStencilOp (h : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    hjWeno9LinearDerivRight h u x =
      fdStencilOp hjWeno9LinearRightWeights hjWeno9RightOffs h u x := by
  rw [hjWeno9LinearDerivRight_def, hjWeno9LinearRight_def, hjWeno9Linear_eq, fdStencilOp_def,
    sum_univ_ten]
  simp only [hjWeno9LinearRightWeights, hjWeno9LinearLeftWeights, hjWeno9RightOffs]; norm_num; ring

/-- Mirror-reflection identity connecting `hjWeno9DerivRight` to `hjWeno9DerivLeft`. -/
theorem hjWeno9DerivRight_eq_left_reflect (ε h : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    hjWeno9DerivRight ε h u x = hjWeno9DerivLeft ε h (fun t ↦ -u (x - t)) 0 := by
  rw [hjWeno9DerivRight_def, hjWeno9Right_def, hjWeno9DerivLeft_def]; congr 1; ext j
  have hj1 : ((8 - j.val : ℕ) : ℝ) - 3 = -(((j : ℝ) - 5)) := by
    have := j.isLt; rw [Nat.cast_sub (by omega)]; norm_num; ring
  have hj2 : ((8 - j.val : ℕ) : ℝ) - 4 = -(((j : ℝ) - 4)) := by
    have := j.isLt; rw [Nat.cast_sub (by omega)]; norm_num; ring
  simp only [zero_add, hj1, hj2]; ring_nf

/-- Fifth-order derivative accuracy (`HasDerivOrder 5`) for each WENO9 substencil `k : Fin 5`. -/
theorem hjWeno9SubstencilLeft_hasDerivOrder (k : Fin 5) :
    HasDerivOrder 5 (hjWeno9SubstencilLeftWeights k) hjWeno9LeftOffs := by
  intro m hm; rw [sum_univ_ten]; fin_cases k <;> rcases m with _ | _ | _ | _ | _ | _ | m <;>
    first | omega | norm_num [hjWeno9SubstencilLeftWeights, hjWeno9LeftOffs]

/-- Ninth-order derivative accuracy (`HasDerivOrder 9`) for `hjWeno9LinearDerivLeft`. -/
theorem hjWeno9LinearLeft_hasDerivOrder :
    HasDerivOrder 9 hjWeno9LinearLeftWeights hjWeno9LeftOffs := by
  intro m hm; rw [sum_univ_ten]; rcases m with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | m <;>
    first | omega | norm_num [hjWeno9LinearLeftWeights, hjWeno9LeftOffs]

/-- Ninth-order derivative accuracy (`HasDerivOrder 9`) for `hjWeno9LinearDerivRight`. -/
theorem hjWeno9LinearRight_hasDerivOrder :
    HasDerivOrder 9 hjWeno9LinearRightWeights hjWeno9RightOffs := by
  intro m hm; rw [sum_univ_ten]; rcases m with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | m <;>
    first | omega | norm_num [hjWeno9LinearRightWeights, hjWeno9LinearLeftWeights, hjWeno9RightOffs]

/-- Vanishing of `hjWeno9DerivLeft` on constant functions (`0 < ε`). -/
@[simp] theorem hjWeno9DerivLeft_const {ε : ℝ} (hε : 0 < ε) (h c x : ℝ) :
    hjWeno9DerivLeft ε h (fun _ ↦ c) x = 0 := by simp [hjWeno9DerivLeft_def, hε]

/-- Vanishing of `hjWeno9DerivRight` on constant functions (`0 < ε`). -/
@[simp] theorem hjWeno9DerivRight_const {ε : ℝ} (hε : 0 < ε) (h c x : ℝ) :
    hjWeno9DerivRight ε h (fun _ ↦ c) x = 0 := by simp [hjWeno9DerivRight_def, hε]

/-- Vanishing of `hjWeno9LinearDerivLeft` on constant functions. -/
@[simp] theorem hjWeno9LinearDerivLeft_const (h c x : ℝ) :
    hjWeno9LinearDerivLeft h (fun _ ↦ c) x = 0 := by
  rw [hjWeno9LinearDerivLeft_eq_fdStencilOp]
  exact fdStencilOp_const hjWeno9LinearLeft_hasDerivOrder.sum_weights_eq_zero _ h c x

/-- Vanishing of `hjWeno9LinearDerivRight` on constant functions. -/
@[simp] theorem hjWeno9LinearDerivRight_const (h c x : ℝ) :
    hjWeno9LinearDerivRight h (fun _ ↦ c) x = 0 := by
  rw [hjWeno9LinearDerivRight_eq_fdStencilOp]
  exact fdStencilOp_const hjWeno9LinearRight_hasDerivOrder.sum_weights_eq_zero _ h c x

/-- Fifth-order polynomial exactness of `hjWeno9DerivLeft` (`0 < ε`, `h ≠ 0`, `P.natDegree ≤ 5`). -/
theorem hjWeno9DerivLeft_polynomial_exact {ε h : ℝ} (hε : 0 < ε) (hh : h ≠ 0)
    (P : Polynomial ℝ) (hP : P.natDegree ≤ 5) (x : ℝ) :
    hjWeno9DerivLeft ε h (fun t ↦ P.eval t) x = (Polynomial.derivative P).eval x := by
  let D : Fin 9 → ℝ := fun j ↦
    (P.eval (x + ((j : ℝ) - 4) * h) - P.eval (x + ((j : ℝ) - 5) * h)) / h
  have hsub : hjWeno9Substencil D = fun _ ↦ (Polynomial.derivative P).eval x := by
    ext k; rw [hjWeno9Substencil_left_eq_fdStencilOp k h (fun t ↦ P.eval t) x]
    exact fdStencilOp_polynomial_exact (hjWeno9SubstencilLeft_hasDerivOrder k) hh P hP x
  rw [hjWeno9DerivLeft_def, hjWeno9Left_def]; change wenoRecon _ _ _ (hjWeno9Substencil D) = _
  rw [hsub]; exact wenoRecon_const (by omega) hε hjWeno9LinearWeights_pos (hjWeno9Beta_nonneg D) _

/-- Fifth-order polynomial exactness of `hjWeno9DerivRight` (`0 < ε`, `h ≠ 0`,
`P.natDegree ≤ 5`). -/
theorem hjWeno9DerivRight_polynomial_exact {ε h : ℝ} (hε : 0 < ε) (hh : h ≠ 0)
    (P : Polynomial ℝ) (hP : P.natDegree ≤ 5) (x : ℝ) :
    hjWeno9DerivRight ε h (fun t ↦ P.eval t) x = (Polynomial.derivative P).eval x := by
  let Q : Polynomial ℝ := (-P).comp (Polynomial.C x - Polynomial.X)
  have hQ_eval : (fun t ↦ -P.eval (x - t)) = fun t ↦ Q.eval t := by ext t; simp [Q]
  have hQ_deg : Q.natDegree ≤ 5 := by
    have h1 : (Polynomial.C x - Polynomial.X).natDegree ≤ 1 :=
      (Polynomial.natDegree_sub_le _ _).trans (by simp)
    have h2 := Polynomial.natDegree_comp_le (p := -P) (q := Polynomial.C x - Polynomial.X)
    rw [Polynomial.natDegree_neg] at h2; nlinarith
  have hQ_deriv : (Polynomial.derivative Q).eval 0 = (Polynomial.derivative P).eval x := by
    simp [Q, Polynomial.derivative_comp]
  rw [hjWeno9DerivRight_eq_left_reflect, hQ_eval,
    hjWeno9DerivLeft_polynomial_exact hε hh Q hQ_deg 0, hQ_deriv]

/-- Ninth-order polynomial exactness of `hjWeno9LinearDerivLeft` (`h ≠ 0`, `P.natDegree ≤ 9`). -/
theorem hjWeno9LinearDerivLeft_polynomial_exact {h : ℝ} (hh : h ≠ 0)
    (P : Polynomial ℝ) (hP : P.natDegree ≤ 9) (x : ℝ) :
    hjWeno9LinearDerivLeft h (fun t ↦ P.eval t) x = (Polynomial.derivative P).eval x := by
  rw [hjWeno9LinearDerivLeft_eq_fdStencilOp]
  exact fdStencilOp_polynomial_exact hjWeno9LinearLeft_hasDerivOrder hh P hP x

/-- Ninth-order polynomial exactness of `hjWeno9LinearDerivRight` (`h ≠ 0`, `P.natDegree ≤ 9`). -/
theorem hjWeno9LinearDerivRight_polynomial_exact {h : ℝ} (hh : h ≠ 0)
    (P : Polynomial ℝ) (hP : P.natDegree ≤ 9) (x : ℝ) :
    hjWeno9LinearDerivRight h (fun t ↦ P.eval t) x = (Polynomial.derivative P).eval x := by
  rw [hjWeno9LinearDerivRight_eq_fdStencilOp]
  exact fdStencilOp_polynomial_exact hjWeno9LinearRight_hasDerivOrder hh P hP x

/-- Ninth-order $\mathcal{O}(h^9)$ consistency of `hjWeno9LinearDerivLeft` (`ContDiff ℝ 10`). -/
theorem hjWeno9LinearDerivLeft_sub_deriv_isBigO {u : ℝ → ℝ} (hu : ContDiff ℝ 10 u) (x : ℝ) :
    (fun h ↦ hjWeno9LinearDerivLeft h u x - deriv u x) =O[𝓝[≠] 0] (fun h ↦ h ^ 9) := by
  simpa only [hjWeno9LinearDerivLeft_eq_fdStencilOp] using
    fdStencilOp_sub_deriv_isBigO (by omega : 1 ≤ 9) hjWeno9LinearLeft_hasDerivOrder hu x

/-- Ninth-order $\mathcal{O}(h^9)$ consistency of `hjWeno9LinearDerivRight` (`ContDiff ℝ 10`). -/
theorem hjWeno9LinearDerivRight_sub_deriv_isBigO {u : ℝ → ℝ} (hu : ContDiff ℝ 10 u) (x : ℝ) :
    (fun h ↦ hjWeno9LinearDerivRight h u x - deriv u x) =O[𝓝[≠] 0] (fun h ↦ h ^ 9) := by
  simpa only [hjWeno9LinearDerivRight_eq_fdStencilOp] using
    fdStencilOp_sub_deriv_isBigO (by omega : 1 ≤ 9) hjWeno9LinearRight_hasDerivOrder hu x

/-- Fifth-order $\mathcal{O}(h^5)$ consistency of nonlinear `hjWeno9DerivLeft` (`0 < ε`,
`ContDiff ℝ 6`). -/
theorem hjWeno9DerivLeft_sub_deriv_isBigO {ε : ℝ} (hε : 0 < ε) {u : ℝ → ℝ}
    (hu : ContDiff ℝ 6 u) (x : ℝ) :
    (fun h ↦ hjWeno9DerivLeft ε h u x - deriv u x) =O[𝓝[≠] 0] (fun h ↦ h ^ 5) := by
  let D : ℝ → Fin 9 → ℝ := fun h j ↦
    (u (x + ((j : ℝ) - 4) * h) - u (x + ((j : ℝ) - 5) * h)) / h
  let err : Fin 5 → ℝ → ℝ := fun k h ↦
    fdStencilOp (hjWeno9SubstencilLeftWeights k) hjWeno9LeftOffs h u x - deriv u x
  have hsumO : (fun h ↦ ∑ k : Fin 5, ‖err k h‖) =O[𝓝[≠] 0] (fun h ↦ h ^ 5) :=
    (Asymptotics.IsBigO.sum fun k _ ↦ (fdStencilOp_sub_deriv_isBigO (by omega : 1 ≤ 5)
      (hjWeno9SubstencilLeft_hasDerivOrder k) hu x).norm_left).congr_left
      fun h ↦ Finset.sum_apply h Finset.univ _
  refine (Asymptotics.isBigO_of_le (𝓝[≠] 0) fun h ↦ ?_).trans hsumO
  have hrew : hjWeno9DerivLeft ε h u x - deriv u x =
      ∑ k : Fin 5, hjWeno9Weights ε (D h) k * err k h := by
    rw [hjWeno9DerivLeft_def, hjWeno9Left_def, wenoRecon_def]
    change (∑ k : Fin 5, hjWeno9Weights ε (D h) k * hjWeno9Substencil (D h) k) - deriv u x = _
    rw [← one_mul (deriv u x), ← sum_hjWeno9Weights_eq_one hε (D h), Finset.sum_mul,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [show hjWeno9Substencil (D h) k = fdStencilOp (hjWeno9SubstencilLeftWeights k)
        hjWeno9LeftOffs h u x from hjWeno9Substencil_left_eq_fdStencilOp k h u x]
      simp only [err]; ring
  rw [hrew, Real.norm_eq_abs]
  calc |∑ k : Fin 5, hjWeno9Weights ε (D h) k * err k h|
      ≤ ∑ k : Fin 5, |hjWeno9Weights ε (D h) k * err k h| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k : Fin 5, ‖err k h‖ := Finset.sum_le_sum fun k _ ↦ by
        rw [abs_mul, abs_of_nonneg (hjWeno9Weights_nonneg hε (D h) k), Real.norm_eq_abs]
        exact mul_le_of_le_one_left (abs_nonneg _) (hjWeno9Weights_lt_one hε (D h) k).le
    _ ≤ ‖∑ k : Fin 5, ‖err k h‖‖ := Real.le_norm_self _

section MultiDHj9

variable {d : ℕ}

/-- Directional left-biased (`∂_k⁻`) HJ-WENO9 partial derivative on `EuclideanSpace ℝ (Fin d)`. -/
@[expose] noncomputable def hjWeno9PartialLeft (ε h : ℝ) (k : Fin d)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  hjWeno9DerivLeft ε h (fun t ↦ u (x + EuclideanSpace.single k t)) 0

/-- Directional right-biased (`∂_k⁺`) HJ-WENO9 partial derivative on `EuclideanSpace ℝ (Fin d)`. -/
@[expose] noncomputable def hjWeno9PartialRight (ε h : ℝ) (k : Fin d)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  hjWeno9DerivRight ε h (fun t ↦ u (x + EuclideanSpace.single k t)) 0

/-- Directional ideal ninth-order linear left-biased WENO9 partial derivative. -/
@[expose] noncomputable def hjWeno9LinearPartialLeft (h : ℝ) (k : Fin d)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  hjWeno9LinearDerivLeft h (fun t ↦ u (x + EuclideanSpace.single k t)) 0

/-- Directional ideal ninth-order linear right-biased WENO9 partial derivative. -/
@[expose] noncomputable def hjWeno9LinearPartialRight (h : ℝ) (k : Fin d)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  hjWeno9LinearDerivRight h (fun t ↦ u (x + EuclideanSpace.single k t)) 0

/-- Definitional expansion of `hjWeno9PartialLeft`. -/
theorem hjWeno9PartialLeft_def (ε h : ℝ) (k : Fin d) (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : hjWeno9PartialLeft ε h k u x =
      hjWeno9DerivLeft ε h (fun t ↦ u (x + EuclideanSpace.single k t)) 0 := rfl

/-- Definitional expansion of `hjWeno9PartialRight`. -/
theorem hjWeno9PartialRight_def (ε h : ℝ) (k : Fin d) (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : hjWeno9PartialRight ε h k u x =
      hjWeno9DerivRight ε h (fun t ↦ u (x + EuclideanSpace.single k t)) 0 := rfl

/-- Definitional expansion of `hjWeno9LinearPartialLeft`. -/
theorem hjWeno9LinearPartialLeft_def (h : ℝ) (k : Fin d) (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : hjWeno9LinearPartialLeft h k u x =
      hjWeno9LinearDerivLeft h (fun t ↦ u (x + EuclideanSpace.single k t)) 0 := rfl

/-- Definitional expansion of `hjWeno9LinearPartialRight`. -/
theorem hjWeno9LinearPartialRight_def (h : ℝ) (k : Fin d) (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : hjWeno9LinearPartialRight h k u x =
      hjWeno9LinearDerivRight h (fun t ↦ u (x + EuclideanSpace.single k t)) 0 := rfl

/-- Vanishing of `hjWeno9PartialLeft` on constant functions (`0 < ε`). -/
@[simp] theorem hjWeno9PartialLeft_const {ε : ℝ} (hε : 0 < ε) (h : ℝ) (k : Fin d) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    hjWeno9PartialLeft ε h k (fun _ ↦ c) x = 0 := hjWeno9DerivLeft_const hε h c 0

/-- Vanishing of `hjWeno9PartialRight` on constant functions (`0 < ε`). -/
@[simp] theorem hjWeno9PartialRight_const {ε : ℝ} (hε : 0 < ε) (h : ℝ) (k : Fin d) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    hjWeno9PartialRight ε h k (fun _ ↦ c) x = 0 := hjWeno9DerivRight_const hε h c 0

/-- Vanishing of `hjWeno9LinearPartialLeft` on constant functions. -/
@[simp] theorem hjWeno9LinearPartialLeft_const (h : ℝ) (k : Fin d) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    hjWeno9LinearPartialLeft h k (fun _ ↦ c) x = 0 := hjWeno9LinearDerivLeft_const h c 0

/-- Vanishing of `hjWeno9LinearPartialRight` on constant functions. -/
@[simp] theorem hjWeno9LinearPartialRight_const (h : ℝ) (k : Fin d) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    hjWeno9LinearPartialRight h k (fun _ ↦ c) x = 0 := hjWeno9LinearDerivRight_const h c 0

private lemma coord_poly_slice (k : Fin d) (a : Fin 6 → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d))
    (ha : ∀ m : Fin 6, ∀ t : ℝ, a m (x + EuclideanSpace.single k t) = a m x) :
    let P : Polynomial ℝ := ∑ m : Fin 6,
      Polynomial.C (a m x) * (Polynomial.C (x k) + Polynomial.X) ^ m.val
    (∀ t : ℝ, (∑ m : Fin 6, a m (x + EuclideanSpace.single k t) *
        (x + EuclideanSpace.single k t) k ^ m.val) = P.eval t) ∧ P.natDegree ≤ 5 ∧
      (Polynomial.derivative P).eval 0 =
        ∑ m : Fin 5, ((m.val + 1 : ℕ) : ℝ) * a m.succ x * x k ^ m.val := by
  intro P; refine ⟨fun t ↦ ?_, ?_, ?_⟩
  · simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X]
    exact Finset.sum_congr rfl fun m _ ↦ by simp [ha m t, PiLp.add_apply]
  · refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun m _ ↦ ?_)
    have h1 : (Polynomial.C (x k) + Polynomial.X).natDegree ≤ 1 :=
      (Polynomial.natDegree_add_le _ _).trans (by simp)
    have hm : m.val ≤ 5 := Nat.le_of_lt_succ m.isLt
    exact (Polynomial.natDegree_C_mul_le _ _).trans
      (Polynomial.natDegree_pow_le.trans (by nlinarith))
  · rw [map_sum, Polynomial.eval_finsetSum, Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, mul_one, Polynomial.derivative_C, Polynomial.eval_zero,
      zero_add]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Polynomial.derivative_C_mul, Polynomial.derivative_pow, Polynomial.derivative_add,
      Polynomial.derivative_C, Polynomial.derivative_X, zero_add, mul_one, Fin.val_succ,
      Nat.add_sub_cancel]; simp [mul_assoc, mul_comm, mul_left_comm]

/-- Multi-dimensional degree-5 polynomial exactness of `hjWeno9PartialLeft` (`0 < ε`, `h ≠ 0`). -/
theorem hjWeno9PartialLeft_polynomial_coord {ε h : ℝ} (hε : 0 < ε) (hh : h ≠ 0) (k : Fin d)
    (a : Fin 6 → EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d))
    (ha : ∀ m : Fin 6, ∀ t : ℝ, a m (x + EuclideanSpace.single k t) = a m x) :
    hjWeno9PartialLeft ε h k (fun y ↦ ∑ m : Fin 6, a m y * y k ^ m.val) x =
      ∑ m : Fin 5, ((m.val + 1 : ℕ) : ℝ) * a m.succ x * x k ^ m.val := by
  obtain ⟨heq, hdeg, hderiv⟩ := coord_poly_slice k a x ha
  rw [hjWeno9PartialLeft_def, funext heq, hjWeno9DerivLeft_polynomial_exact hε hh _ hdeg 0, hderiv]

/-- Multi-dimensional degree-5 polynomial exactness of `hjWeno9PartialRight` (`0 < ε`, `h ≠ 0`). -/
theorem hjWeno9PartialRight_polynomial_coord {ε h : ℝ} (hε : 0 < ε) (hh : h ≠ 0) (k : Fin d)
    (a : Fin 6 → EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d))
    (ha : ∀ m : Fin 6, ∀ t : ℝ, a m (x + EuclideanSpace.single k t) = a m x) :
    hjWeno9PartialRight ε h k (fun y ↦ ∑ m : Fin 6, a m y * y k ^ m.val) x =
      ∑ m : Fin 5, ((m.val + 1 : ℕ) : ℝ) * a m.succ x * x k ^ m.val := by
  obtain ⟨heq, hdeg, hderiv⟩ := coord_poly_slice k a x ha
  rw [hjWeno9PartialRight_def, funext heq,
    hjWeno9DerivRight_polynomial_exact hε hh _ hdeg 0, hderiv]

private lemma separable_poly_slice (k : Fin d) (P : Fin d → Polynomial ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    let Q : Polynomial ℝ := (P k).comp (Polynomial.C (x k) + Polynomial.X) +
      Polynomial.C (∑ i ∈ Finset.univ.erase k, (P i).eval (x i))
    (∀ t : ℝ, (∑ i : Fin d, (P i).eval ((x + EuclideanSpace.single k t) i)) = Q.eval t) ∧
      Q.natDegree ≤ (P k).natDegree ∧
      (Polynomial.derivative Q).eval 0 = (Polynomial.derivative (P k)).eval (x k) := by
  intro Q; refine ⟨fun t ↦ ?_, ?_, by simp [Q, Polynomial.derivative_comp]⟩
  · have hsplit := (Finset.add_sum_erase Finset.univ
      (fun i : Fin d ↦ (P i).eval ((x + EuclideanSpace.single k t) i)) (Finset.mem_univ k)).symm
    have hrest : ∑ i ∈ Finset.univ.erase k, (P i).eval ((x + EuclideanSpace.single k t) i) =
        ∑ i ∈ Finset.univ.erase k, (P i).eval (x i) :=
      Finset.sum_congr rfl fun i hi ↦ by simp [PiLp.add_apply, (Finset.mem_erase.mp hi).1]
    rw [hsplit, show (x + EuclideanSpace.single k t) k = x k + t by simp [PiLp.add_apply], hrest]
    simp only [Q, Polynomial.eval_add, Polynomial.eval_comp, Polynomial.eval_C, Polynomial.eval_X]
  · refine (Polynomial.natDegree_add_le _ _).trans ?_; rw [Polynomial.natDegree_C, Nat.max_zero]
    have h1 : (Polynomial.C (x k) + Polynomial.X).natDegree ≤ 1 :=
      (Polynomial.natDegree_add_le _ _).trans (by simp)
    exact Polynomial.natDegree_comp_le.trans (by nlinarith)

/-- Multi-dimensional separable polynomial exactness of `hjWeno9PartialLeft` (`(P k).natDegree ≤ 5`,
`0 < ε`, `h ≠ 0`). -/
theorem hjWeno9PartialLeft_separable_polynomial {ε h : ℝ} (hε : 0 < ε) (hh : h ≠ 0) (k : Fin d)
    (P : Fin d → Polynomial ℝ) (hP : (P k).natDegree ≤ 5) (x : EuclideanSpace ℝ (Fin d)) :
    hjWeno9PartialLeft ε h k (fun y ↦ ∑ i : Fin d, (P i).eval (y i)) x =
      (Polynomial.derivative (P k)).eval (x k) := by
  obtain ⟨heq, hdeg, hderiv⟩ := separable_poly_slice k P x
  rw [hjWeno9PartialLeft_def, funext heq,
    hjWeno9DerivLeft_polynomial_exact hε hh _ (hdeg.trans hP) 0, hderiv]

/-- Multi-dimensional separable polynomial exactness of `hjWeno9PartialRight`. -/
theorem hjWeno9PartialRight_separable_polynomial {ε h : ℝ} (hε : 0 < ε) (hh : h ≠ 0) (k : Fin d)
    (P : Fin d → Polynomial ℝ) (hP : (P k).natDegree ≤ 5) (x : EuclideanSpace ℝ (Fin d)) :
    hjWeno9PartialRight ε h k (fun y ↦ ∑ i : Fin d, (P i).eval (y i)) x =
      (Polynomial.derivative (P k)).eval (x k) := by
  obtain ⟨heq, hdeg, hderiv⟩ := separable_poly_slice k P x
  rw [hjWeno9PartialRight_def, funext heq,
    hjWeno9DerivRight_polynomial_exact hε hh _ (hdeg.trans hP) 0, hderiv]

/-- Multi-dimensional ninth-order separable polynomial exactness of `hjWeno9LinearPartialLeft`. -/
theorem hjWeno9LinearPartialLeft_separable_polynomial {h : ℝ} (hh : h ≠ 0) (k : Fin d)
    (P : Fin d → Polynomial ℝ) (hP : (P k).natDegree ≤ 9) (x : EuclideanSpace ℝ (Fin d)) :
    hjWeno9LinearPartialLeft h k (fun y ↦ ∑ i : Fin d, (P i).eval (y i)) x =
      (Polynomial.derivative (P k)).eval (x k) := by
  obtain ⟨heq, hdeg, hderiv⟩ := separable_poly_slice k P x
  rw [hjWeno9LinearPartialLeft_def, funext heq,
    hjWeno9LinearDerivLeft_polynomial_exact hh _ (hdeg.trans hP) 0, hderiv]

/-- Multi-dimensional ninth-order separable polynomial exactness of `hjWeno9LinearPartialRight`. -/
theorem hjWeno9LinearPartialRight_separable_polynomial {h : ℝ} (hh : h ≠ 0) (k : Fin d)
    (P : Fin d → Polynomial ℝ) (hP : (P k).natDegree ≤ 9) (x : EuclideanSpace ℝ (Fin d)) :
    hjWeno9LinearPartialRight h k (fun y ↦ ∑ i : Fin d, (P i).eval (y i)) x =
      (Polynomial.derivative (P k)).eval (x k) := by
  obtain ⟨heq, hdeg, hderiv⟩ := separable_poly_slice k P x
  rw [hjWeno9LinearPartialRight_def, funext heq,
    hjWeno9LinearDerivRight_polynomial_exact hh _ (hdeg.trans hP) 0, hderiv]

private lemma quadratic_slice (c₀ : ℝ) (b : Fin d → ℝ) (A : Fin d → Fin d → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    let q0 := c₀ + ∑ i : Fin d, b i * x i + ∑ i : Fin d, ∑ j : Fin d, A i j * x i * x j
    let q1 := b k + ∑ j : Fin d, (A k j + A j k) * x j
    let Q : Polynomial ℝ := Polynomial.C q0 + Polynomial.C q1 * Polynomial.X +
      Polynomial.C (A k k) * Polynomial.X ^ 2
    (∀ t : ℝ, c₀ + ∑ i : Fin d, b i * (x + EuclideanSpace.single k t) i +
        ∑ i : Fin d, ∑ j : Fin d,
          A i j * (x + EuclideanSpace.single k t) i * (x + EuclideanSpace.single k t) j =
        Q.eval t) ∧ Q.natDegree ≤ 2 ∧ (Polynomial.derivative Q).eval 0 = q1 := by
  intro q0 q1 Q; refine ⟨fun t ↦ ?_, ?_, by simp [Q]⟩
  · have hlin : ∑ i : Fin d, b i * (x + EuclideanSpace.single k t) i =
        (∑ i : Fin d, b i * x i) + b k * t := by
      simp only [PiLp.add_apply, PiLp.single_apply, mul_add, Finset.sum_add_distrib, mul_ite,
        mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hsplit (i j : Fin d) :
        A i j * (x + EuclideanSpace.single k t) i * (x + EuclideanSpace.single k t) j =
          A i j * x i * x j + (if i = k then A i j * x j * t else 0) +
          (if j = k then A i j * x i * t else 0) +
          (if i = k then if j = k then A i j * t ^ 2 else 0 else 0) := by
      simp only [PiLp.add_apply, PiLp.single_apply]; split_ifs <;> ring
    have h1 : ∑ i : Fin d, ∑ j : Fin d, (if i = k then A i j * x j * t else 0) =
        (∑ j : Fin d, A k j * x j) * t := by
      rw [Finset.sum_eq_single k (fun i _ hi ↦ by simp [hi]) (by simp)]; simp [Finset.sum_mul]
    have h2 : ∑ i : Fin d, ∑ j : Fin d, (if j = k then A i j * x i * t else 0) =
        (∑ i : Fin d, A i k * x i) * t := by simp [Finset.sum_mul]
    have h3 : ∑ i : Fin d, ∑ j : Fin d,
        (if i = k then if j = k then A i j * t ^ 2 else 0 else 0) = A k k * t ^ 2 := by
      rw [Finset.sum_eq_single k (fun i _ hi ↦ by simp [hi]) (by simp)]; simp
    simp_rw [hsplit, Finset.sum_add_distrib, h1, h2, h3]
    have hcomb : (∑ j : Fin d, A k j * x j) + ∑ i : Fin d, A i k * x i =
        ∑ j : Fin d, (A k j + A j k) * x j := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    simp only [Q, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X]
    dsimp only [q0, q1]; rw [hlin]; linear_combination hcomb * t
  · refine (Polynomial.natDegree_add_le _ _).trans (max_le ((Polynomial.natDegree_add_le _ _).trans
      (max_le (by simp) ((Polynomial.natDegree_C_mul_le _ _).trans (by simp))))
      ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)))

/-- Multi-dimensional quadratic exactness of `hjWeno9PartialLeft` (`0 < ε`, `h ≠ 0`). -/
theorem hjWeno9PartialLeft_quadratic {ε h : ℝ} (hε : 0 < ε) (hh : h ≠ 0) (k : Fin d)
    (c₀ : ℝ) (b : Fin d → ℝ) (A : Fin d → Fin d → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    hjWeno9PartialLeft ε h k
        (fun y ↦ c₀ + ∑ i : Fin d, b i * y i + ∑ i : Fin d, ∑ j : Fin d, A i j * y i * y j) x =
      b k + ∑ j : Fin d, (A k j + A j k) * x j := by
  obtain ⟨heq, hdeg, hderiv⟩ := quadratic_slice c₀ b A x k
  rw [hjWeno9PartialLeft_def, funext heq,
    hjWeno9DerivLeft_polynomial_exact hε hh _ (hdeg.trans (by omega)) 0, hderiv]

/-- Multi-dimensional quadratic exactness of `hjWeno9PartialRight` (`0 < ε`, `h ≠ 0`). -/
theorem hjWeno9PartialRight_quadratic {ε h : ℝ} (hε : 0 < ε) (hh : h ≠ 0) (k : Fin d)
    (c₀ : ℝ) (b : Fin d → ℝ) (A : Fin d → Fin d → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    hjWeno9PartialRight ε h k
        (fun y ↦ c₀ + ∑ i : Fin d, b i * y i + ∑ i : Fin d, ∑ j : Fin d, A i j * y i * y j) x =
      b k + ∑ j : Fin d, (A k j + A j k) * x j := by
  obtain ⟨heq, hdeg, hderiv⟩ := quadratic_slice c₀ b A x k
  rw [hjWeno9PartialRight_def, funext heq,
    hjWeno9DerivRight_polynomial_exact hε hh _ (hdeg.trans (by omega)) 0, hderiv]

private lemma line_contDiff_and_deriv {n : ℕ} (hn : n ≠ 0)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiff ℝ n u) (k : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) :
    ContDiff ℝ n (fun t : ℝ ↦ u (x + EuclideanSpace.single k t)) ∧
      deriv (fun t : ℝ ↦ u (x + EuclideanSpace.single k t)) 0 =
        fderiv ℝ u x (EuclideanSpace.single k 1) := by
  let φ : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ x + t • EuclideanSpace.single k (1 : ℝ)
  have hφ_eq : ∀ t : ℝ, x + EuclideanSpace.single k t = φ t := fun t ↦ by
    ext i; simp [φ, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul]
  have hφ_deriv : HasDerivAt φ (EuclideanSpace.single k (1 : ℝ)) 0 := by
    simpa [φ, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const _).const_add x
  have h0 : φ 0 = x := by simp [φ]
  have hcomp_deriv : HasDerivAt (fun t : ℝ ↦ u (φ t))
      ((fderiv ℝ u x) (EuclideanSpace.single k 1)) 0 := by
    rw [← h0]
    exact (hu.differentiable (Nat.cast_ne_zero.mpr hn) (φ 0)).hasFDerivAt.comp_hasDerivAt 0 hφ_deriv
  simp_rw [hφ_eq]
  exact ⟨hu.comp (contDiff_const.add (contDiff_id.smul contDiff_const)), hcomp_deriv.deriv⟩

/-- Ninth-order $\mathcal{O}(h^9)$ directional consistency of `hjWeno9LinearPartialLeft`. -/
theorem hjWeno9LinearPartialLeft_sub_fderiv_isBigO {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : ContDiff ℝ (10 : ℕ) u) (k : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    (fun h ↦ hjWeno9LinearPartialLeft h k u x - fderiv ℝ u x (EuclideanSpace.single k 1))
      =O[𝓝[≠] 0] (fun h ↦ h ^ 9) := by
  obtain ⟨hcd, hd⟩ := line_contDiff_and_deriv (n := 10) (by decide) hu k x
  simp_rw [hjWeno9LinearPartialLeft_def, ← hd]; exact hjWeno9LinearDerivLeft_sub_deriv_isBigO hcd 0

/-- Ninth-order $\mathcal{O}(h^9)$ directional consistency of `hjWeno9LinearPartialRight`. -/
theorem hjWeno9LinearPartialRight_sub_fderiv_isBigO {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : ContDiff ℝ (10 : ℕ) u) (k : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    (fun h ↦ hjWeno9LinearPartialRight h k u x - fderiv ℝ u x (EuclideanSpace.single k 1))
      =O[𝓝[≠] 0] (fun h ↦ h ^ 9) := by
  obtain ⟨hcd, hd⟩ := line_contDiff_and_deriv (n := 10) (by decide) hu k x
  simp_rw [hjWeno9LinearPartialRight_def, ← hd]
  exact hjWeno9LinearDerivRight_sub_deriv_isBigO hcd 0

end MultiDHj9

end StencilsAndAccuracy

/-! ### 4. Non-Oscillatory Discontinuity Witness -/

section Witnesses

private lemma hjWeno9Beta_step :
    hjWeno9Beta (fun j : Fin 9 ↦ if j.val < 5 then 0 else 1) 0 = 0 ∧
      hjWeno9Beta (fun j : Fin 9 ↦ if j.val < 5 then 0 else 1) 1 = 22658 ∧
      hjWeno9Beta (fun j : Fin 9 ↦ if j.val < 5 then 0 else 1) 2 = 60870 ∧
      hjWeno9Beta (fun j : Fin 9 ↦ if j.val < 5 then 0 else 1) 3 = 125130 ∧
      hjWeno9Beta (fun j : Fin 9 ↦ if j.val < 5 then 0 else 1) 4 = 107918 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [hjWeno9Beta_def] <;> norm_num

/-- Non-oscillatory weight concentration near `(0, 0, 0, 0, 0, 1, 1, 1, 1)` (`ε = 1 / 100`). -/
theorem hjWeno9Weights_step_gt :
    let D : Fin 9 → ℝ := fun j ↦ if j.val < 5 then 0 else 1
    (99 / 100 : ℝ) < hjWeno9Weights (1 / 100) D 0 := by
  intro D; obtain ⟨h0, h1, h2, h3, h4⟩ := hjWeno9Beta_step
  rw [hjWeno9Weights_def, wenoWeights_apply, Fin.sum_univ_five]; dsimp only [D]
  rw [h0, h1, h2, h3, h4]
  simp only [Fin.isValue, wenoRawWeight_def, hjWeno9LinearWeights_def]; norm_num

/-- Strict separation witness near `(0, 0, 0, 0, 0, 1, 1, 1, 1)` (`ε = 1 / 100`). -/
theorem hjWeno9Left_step_ne_linear :
    let D : Fin 9 → ℝ := fun j ↦ if j.val < 5 then 0 else 1
    hjWeno9Left (1 / 100) D ≠ hjWeno9Linear D := by
  intro D; obtain ⟨h0, h1, h2, h3, h4⟩ := hjWeno9Beta_step
  have hs : hjWeno9Substencil D 0 = 0 ∧ hjWeno9Substencil D 1 = 1 / 5 ∧
      hjWeno9Substencil D 2 = 2 / 5 ∧ hjWeno9Substencil D 3 = 3 / 5 ∧
      hjWeno9Substencil D 4 = 4 / 5 := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [hjWeno9Substencil_def, D] <;> norm_num
  have hlin : hjWeno9Linear D = 4 / 9 := by rw [hjWeno9Linear_eq]; simp [D]; norm_num
  rw [hjWeno9Left_def, wenoRecon_def, Fin.sum_univ_five, hlin]
  simp only [Fin.isValue, wenoWeights_apply, Fin.sum_univ_five, wenoRawWeight_def,
    hjWeno9LinearWeights_def, hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2]
  dsimp only [D]; rw [h0, h1, h2, h3, h4]; norm_num

end Witnesses

end NumericalAnalysis
