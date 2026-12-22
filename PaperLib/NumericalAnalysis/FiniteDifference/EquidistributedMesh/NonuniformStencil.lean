module

public import PaperLib.Analysis.Calculus.CurvilinearCoordinate.Jacobian
public import PaperLib.NumericalAnalysis.FiniteDifference.DirichletLaplacian
public import PaperLib.NumericalAnalysis.FiniteDifference.Stencil
public import Mathlib.Analysis.Matrix.PosDef

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor
import TauCeti.LinearAlgebra.Matrix.PosDef.Kronecker

/-!
# Variable-Step Three-Point Stencils and Weighted Dirichlet Operators

This module develops the variable-step three-point central finite-difference stencils on arbitrary
nonuniform spacings `hL, hR > 0`, their Fornberg identification, sharp Taylor truncation error
bounds, and the weighted symmetric positive definite factorization of 1D and 2D variable-grid
interior Dirichlet operators:

1. **Three-point uneven stencil weights and operators** (
 ): `varDiff1Left`, `varDiff1Center`, `varDiff1Right`,
   `varDiff2Left`, `varDiff2Center`, `varDiff2Right`, `varCentralDiff1`, `varCentralDiff2`,
   multidimensional coordinate variants `varCoordDiff1`, `varCoordDiff2`, exact Taylor moment
   uniqueness, middle-row identification with `NumericalAnalysis.fornbergDiffMatrix`, quadratic
   polynomial exactness, and uniform specialization (`hL = hR = h`).
2. **Sharp Taylor truncation error estimates**:
   `O(hL * hR)` first-derivative error bound for `C³` functions, `O(max hL hR)` second-derivative
   bound for `C³` functions, `C⁴` skew-expanded bound isolating the `(hR - hL) / 3 * f'''(x)`
   leading term, and multidimensional partial-derivative error bounds via
   `Curvilinear.partialDeriv`.
3. **1D and 2D variable-grid Dirichlet matrices & weighted positivity**
:
   `gridStepVec`, `varGridWeight`, `varGridDiff1Matrix`, `varGridDiff2Matrix`,
   `varGridStiffnessMatrix`, exact bidiagonal factorization
   `-W_x * D_{2,x} = R_m * diagonal (h⁻¹) * R_mᵀ`, `Matrix.PosDef` of `varGridStiffnessMatrix` and
   its symmetrization `W_x^{1/2} (-D_{2,x}) W_x^{-1/2}`, 2D Kronecker-sum Laplacian
   `varGridLaplacian2D`, weighted `PosDef` and eigenvalue positivity of `α (-L_{2D}) + diag V`
   (`V ≥ 0`), and a concrete 4-node nonuniform non-symmetry witness.

## Main declarations

* `PaperLib.NumericalAnalysis.varDiff1Left`, `PaperLib.NumericalAnalysis.varDiff1Center`,
  `PaperLib.NumericalAnalysis.varDiff1Right`, `PaperLib.NumericalAnalysis.varDiff2Left`,
  `PaperLib.NumericalAnalysis.varDiff2Center`, `PaperLib.NumericalAnalysis.varDiff2Right`,
  `PaperLib.NumericalAnalysis.varCentralDiff1`, `PaperLib.NumericalAnalysis.varCentralDiff2`,
  `PaperLib.NumericalAnalysis.varCoordDiff1`, `PaperLib.NumericalAnalysis.varCoordDiff2`.
* `PaperLib.NumericalAnalysis.eq_varDiff1Weights_of_moments`,
  `PaperLib.NumericalAnalysis.eq_varDiff2Weights_of_moments`,
  `PaperLib.NumericalAnalysis.fornbergDiffMatrix_nonuniform3_one_row1`,
  `PaperLib.NumericalAnalysis.fornbergDiffMatrix_nonuniform3_two_row1`,
  `PaperLib.NumericalAnalysis.varCentralDiff1_polynomial`,
  `PaperLib.NumericalAnalysis.varCentralDiff2_polynomial`,
  `PaperLib.NumericalAnalysis.varCentralDiff1_uniform`,
  `PaperLib.NumericalAnalysis.varCentralDiff2_uniform`.
* `PaperLib.NumericalAnalysis.abs_varCentralDiff1_sub_deriv_le`,
  `PaperLib.NumericalAnalysis.abs_varCentralDiff2_sub_deriv2_le_three`,
  `PaperLib.NumericalAnalysis.abs_varCentralDiff2_sub_deriv2_sub_skew_le`,
  `PaperLib.NumericalAnalysis.abs_varCoordDiff1_sub_partialDeriv_le`,
  `PaperLib.NumericalAnalysis.abs_varCoordDiff2_sub_partialDeriv_le`.
* `PaperLib.NumericalAnalysis.gridStepVec`, `PaperLib.NumericalAnalysis.varGridWeight`,
  `PaperLib.NumericalAnalysis.varGridDiff1Matrix`, `PaperLib.NumericalAnalysis.varGridDiff2Matrix`,
  `PaperLib.NumericalAnalysis.varGridStiffnessMatrix`,
  `PaperLib.NumericalAnalysis.varGridStiffnessMatrix_eq_bidiag`,
  `PaperLib.NumericalAnalysis.posDef_varGridStiffnessMatrix`,
  `PaperLib.NumericalAnalysis.posDef_varGridSymmNegDiff2`,
  `PaperLib.NumericalAnalysis.eigenvalue_pos_of_neg_varGridDiff2Matrix`,
  `PaperLib.NumericalAnalysis.varGridLaplacian2D`, `PaperLib.NumericalAnalysis.varGridWeight2D`,
  `PaperLib.NumericalAnalysis.posDef_varGridSchrodinger2D`,
  `PaperLib.NumericalAnalysis.eigenvalue_pos_of_varGridSchrodinger2D`.
* `PaperLib.NumericalAnalysis.varDiff1Center_one_two_ne_zero`,
  `PaperLib.NumericalAnalysis.not_isSymm_neg_varGridDiff2Matrix_fin4`.

## References

* Bengt Fornberg, *Generation of Finite Difference Formulas on Arbitrarily Spaced Grids*,
  Mathematics of Computation **51** (1988), no. 184, 699–706.
  DOI: `10.1090/s0025-5718-1988-0935077-0`.
* Randall J. LeVeque, *Finite Difference Methods for Ordinary and Partial Differential Equations*,
  SIAM, 2007. DOI: `10.1137/1.9780898717839`.
* Weizhang Huang and Robert D. Russell, *Adaptive Moving Mesh Methods*, Applied Mathematical
  Sciences 174, Springer, 2010. DOI: `10.1007/978-1-4419-7916-2`.
* Mário B. Amaro, *A practical recipe for variable-step finite differences via
  equidistribution*, arXiv:2412.05598 (2024) (source licensed under CC BY 4.0).
-/

public section

open PaperLib Set NumericalAnalysis
open scoped Topology ContDiff Kronecker Matrix

namespace PaperLib.NumericalAnalysis

/-! ### 1. Variable-Step Three-Point Stencil Weights and Operators -/

section StencilWeights

/-- Left weight `A₁ = -hR / (hL * (hR + hL))` of the variable-step 3-point first-derivative
stencil. -/
@[expose] noncomputable def varDiff1Left (hL hR : ℝ) : ℝ := -hR / (hL * (hR + hL))

/-- Center weight `B₁ = (hR² - hL²) / (hR * hL * (hR + hL))` of the variable-step 3-point
first-derivative stencil. -/
@[expose] noncomputable def varDiff1Center (hL hR : ℝ) : ℝ :=
  (hR ^ 2 - hL ^ 2) / (hR * hL * (hR + hL))

/-- Right weight `C₁ = hL / (hR * (hR + hL))` of the variable-step 3-point first-derivative
stencil. -/
@[expose] noncomputable def varDiff1Right (hL hR : ℝ) : ℝ := hL / (hR * (hR + hL))

/-- Left weight `A₂ = 2 / (hL * (hL + hR))` of the variable-step 3-point second-derivative
stencil. -/
@[expose] noncomputable def varDiff2Left (hL hR : ℝ) : ℝ := 2 / (hL * (hL + hR))

/-- Center weight `B₂ = -2 / (hL * hR)` of the variable-step 3-point second-derivative
stencil. -/
@[expose] noncomputable def varDiff2Center (hL hR : ℝ) : ℝ := -2 / (hL * hR)

/-- Right weight `C₂ = 2 / (hR * (hL + hR))` of the variable-step 3-point second-derivative
stencil. -/
@[expose] noncomputable def varDiff2Right (hL hR : ℝ) : ℝ := 2 / (hR * (hL + hR))

theorem varDiff1Left_def (hL hR : ℝ) :
    varDiff1Left hL hR = -hR / (hL * (hR + hL)) := rfl

theorem varDiff1Center_def (hL hR : ℝ) :
    varDiff1Center hL hR = (hR ^ 2 - hL ^ 2) / (hR * hL * (hR + hL)) := rfl

theorem varDiff1Right_def (hL hR : ℝ) :
    varDiff1Right hL hR = hL / (hR * (hR + hL)) := rfl

theorem varDiff2Left_def (hL hR : ℝ) :
    varDiff2Left hL hR = 2 / (hL * (hL + hR)) := rfl

theorem varDiff2Center_def (hL hR : ℝ) :
    varDiff2Center hL hR = -2 / (hL * hR) := rfl

theorem varDiff2Right_def (hL hR : ℝ) :
    varDiff2Right hL hR = 2 / (hR * (hL + hR)) := rfl

/-- Simplified center weight formula `varDiff1Center hL hR = (hR - hL) / (hL * hR)` whenever
`hR + hL ≠ 0`. -/
theorem varDiff1Center_eq {hL hR : ℝ} (hsum : hR + hL ≠ 0) :
    varDiff1Center hL hR = (hR - hL) / (hL * hR) := by
  rw [varDiff1Center_def]
  have hfac : hR ^ 2 - hL ^ 2 = (hR - hL) * (hR + hL) := by ring
  rw [hfac, mul_div_mul_right _ _ hsum, mul_comm hR hL]

/-- Zero-th Taylor moment for the first-derivative stencil: `A₁ + B₁ + C₁ = 0`. -/
theorem varDiff1_sum_eq_zero {hL hR : ℝ} (hL0 : hL ≠ 0) (hR0 : hR ≠ 0) (hsum : hR + hL ≠ 0) :
    varDiff1Left hL hR + varDiff1Center hL hR + varDiff1Right hL hR = 0 := by
  rw [varDiff1Left_def, varDiff1Center_def, varDiff1Right_def]
  field_simp [hL0, hR0, hsum]
  ring

/-- First Taylor moment for the first-derivative stencil: `-hL * A₁ + hR * C₁ = 1`. -/
theorem varDiff1_moment_one {hL hR : ℝ} (hL0 : hL ≠ 0) (hR0 : hR ≠ 0) (hsum : hR + hL ≠ 0) :
    -hL * varDiff1Left hL hR + hR * varDiff1Right hL hR = 1 := by
  rw [varDiff1Left_def, varDiff1Right_def]
  field_simp [hL0, hR0, hsum]

/-- Second Taylor moment for the first-derivative stencil:
`(hL² / 2) * A₁ + (hR² / 2) * C₁ = 0`. -/
theorem varDiff1_moment_two {hL hR : ℝ} (hsum : hR + hL ≠ 0) :
    (hL ^ 2 / 2) * varDiff1Left hL hR + (hR ^ 2 / 2) * varDiff1Right hL hR = 0 := by
  rw [varDiff1Left_def, varDiff1Right_def]
  by_cases hL0 : hL = 0
  · simp [hL0]
  · by_cases hR0 : hR = 0
    · simp [hR0]
    · field_simp [hL0, hR0, hsum]
      ring

/-- Zero-th Taylor moment for the second-derivative stencil: `A₂ + B₂ + C₂ = 0`. -/
theorem varDiff2_sum_eq_zero {hL hR : ℝ} (hL0 : hL ≠ 0) (hR0 : hR ≠ 0) (hsum : hL + hR ≠ 0) :
    varDiff2Left hL hR + varDiff2Center hL hR + varDiff2Right hL hR = 0 := by
  rw [varDiff2Left_def, varDiff2Center_def, varDiff2Right_def]
  field_simp [hL0, hR0, hsum]
  ring

/-- First Taylor moment for the second-derivative stencil: `-hL * A₂ + hR * C₂ = 0`. -/
theorem varDiff2_moment_one {hL hR : ℝ} (hL0 : hL ≠ 0) (hR0 : hR ≠ 0) (hsum : hL + hR ≠ 0) :
    -hL * varDiff2Left hL hR + hR * varDiff2Right hL hR = 0 := by
  rw [varDiff2Left_def, varDiff2Right_def]
  field_simp [hL0, hR0, hsum]
  ring

/-- Second Taylor moment for the second-derivative stencil:
`(hL² / 2) * A₂ + (hR² / 2) * C₂ = 1`. -/
theorem varDiff2_moment_two {hL hR : ℝ} (hsum : hL + hR ≠ 0) :
    (hL ^ 2 / 2) * varDiff2Left hL hR + (hR ^ 2 / 2) * varDiff2Right hL hR = 1 := by
  rw [varDiff2Left_def, varDiff2Right_def]
  by_cases hL0 : hL = 0
  · have hR0 : hR ≠ 0 := fun h ↦ hsum (by simp [hL0, h])
    simp [hL0]
    field_simp [hR0]
  · by_cases hR0 : hR = 0
    · simp [hR0]
      field_simp [hL0]
    · field_simp [hL0, hR0, hsum]

/-- **Uniqueness of first-derivative stencil weights**: `(A₁, B₁, C₁)` is the unique solution to
the 3×3 Taylor moment system `A + B + C = 0`, `-hL * A + hR * C = 1`,
`(hL² / 2) * A + (hR² / 2) * C = 0`. -/
theorem eq_varDiff1Weights_of_moments {hL hR A B C : ℝ} (hL0 : hL ≠ 0) (hR0 : hR ≠ 0)
    (hsum : hR + hL ≠ 0) (h0 : A + B + C = 0) (h1 : -hL * A + hR * C = 1)
    (h2 : (hL ^ 2 / 2) * A + (hR ^ 2 / 2) * C = 0) :
    A = varDiff1Left hL hR ∧ B = varDiff1Center hL hR ∧ C = varDiff1Right hL hR := by
  have hA : A = varDiff1Left hL hR := by
    have helim : hL * (hR + hL) * A = -hR := by linear_combination 2 * h2 - hR * h1
    rw [varDiff1Left_def]
    exact eq_div_of_mul_eq (mul_ne_zero hL0 hsum) (by linarith)
  have hC : C = varDiff1Right hL hR := by
    have helim : hR * (hR + hL) * C = hL := by linear_combination 2 * h2 + hL * h1
    rw [varDiff1Right_def]
    exact eq_div_of_mul_eq (mul_ne_zero hR0 hsum) (by linarith)
  have hB : B = varDiff1Center hL hR := by
    have hs := varDiff1_sum_eq_zero hL0 hR0 hsum
    linarith
  exact ⟨hA, hB, hC⟩

/-- **Uniqueness of second-derivative stencil weights**: `(A₂, B₂, C₂)` is the unique solution to
the 3×3 Taylor moment system `A + B + C = 0`, `-hL * A + hR * C = 0`,
`(hL² / 2) * A + (hR² / 2) * C = 1`. -/
theorem eq_varDiff2Weights_of_moments {hL hR A B C : ℝ} (hL0 : hL ≠ 0) (hR0 : hR ≠ 0)
    (hsum : hL + hR ≠ 0) (h0 : A + B + C = 0) (h1 : -hL * A + hR * C = 0)
    (h2 : (hL ^ 2 / 2) * A + (hR ^ 2 / 2) * C = 1) :
    A = varDiff2Left hL hR ∧ B = varDiff2Center hL hR ∧ C = varDiff2Right hL hR := by
  have hA : A = varDiff2Left hL hR := by
    have helim : hL * (hL + hR) * A = 2 := by linear_combination 2 * h2 - hR * h1
    rw [varDiff2Left_def]
    exact eq_div_of_mul_eq (mul_ne_zero hL0 hsum) (by linarith)
  have hC : C = varDiff2Right hL hR := by
    have helim : hR * (hL + hR) * C = 2 := by linear_combination 2 * h2 + hL * h1
    rw [varDiff2Right_def]
    exact eq_div_of_mul_eq (mul_ne_zero hR0 hsum) (by linarith)
  have hB : B = varDiff2Center hL hR := by
    have hs := varDiff2_sum_eq_zero hL0 hR0 hsum
    linarith
  exact ⟨hA, hB, hC⟩

/-- Variable-step three-point central finite difference for the first derivative of `f : ℝ → ℝ` at
`x` with left step `hL` and right step `hR`. -/
@[expose] noncomputable def varCentralDiff1 (hL hR : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  varDiff1Left hL hR * f (x - hL) + varDiff1Center hL hR * f x + varDiff1Right hL hR * f (x + hR)

/-- Variable-step three-point central finite difference for the second derivative of `f : ℝ → ℝ`
at `x` with left step `hL` and right step `hR`. -/
@[expose] noncomputable def varCentralDiff2 (hL hR : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  varDiff2Left hL hR * f (x - hL) + varDiff2Center hL hR * f x + varDiff2Right hL hR * f (x + hR)

theorem varCentralDiff1_def (hL hR : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    varCentralDiff1 hL hR f x =
      varDiff1Left hL hR * f (x - hL) + varDiff1Center hL hR * f x +
        varDiff1Right hL hR * f (x + hR) :=
  rfl

theorem varCentralDiff2_def (hL hR : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    varCentralDiff2 hL hR f x =
      varDiff2Left hL hR * f (x - hL) + varDiff2Center hL hR * f x +
        varDiff2Right hL hR * f (x + hR) :=
  rfl

/-- Variable-step three-point central finite difference for the `k`-th coordinate partial
derivative `∂_k f(x)` on `EuclideanSpace ℝ (Fin d)`. -/
@[expose] noncomputable def varCoordDiff1 {d : ℕ} (k : Fin d) (hL hR : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  varCentralDiff1 hL hR (fun t ↦ f (x + t • EuclideanSpace.single k 1)) 0

/-- Variable-step three-point central finite difference for the `k`-th pure second partial
derivative `∂_k² f(x)` on `EuclideanSpace ℝ (Fin d)`. -/
@[expose] noncomputable def varCoordDiff2 {d : ℕ} (k : Fin d) (hL hR : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  varCentralDiff2 hL hR (fun t ↦ f (x + t • EuclideanSpace.single k 1)) 0

theorem varCoordDiff1_def {d : ℕ} (k : Fin d) (hL hR : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    varCoordDiff1 k hL hR f x =
      varDiff1Left hL hR * f (x - hL • EuclideanSpace.single k 1) +
        varDiff1Center hL hR * f x +
        varDiff1Right hL hR * f (x + hR • EuclideanSpace.single k 1) := by
  simp [varCoordDiff1, varCentralDiff1_def, neg_smul, sub_eq_add_neg]

theorem varCoordDiff2_def {d : ℕ} (k : Fin d) (hL hR : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    varCoordDiff2 k hL hR f x =
      varDiff2Left hL hR * f (x - hL • EuclideanSpace.single k 1) +
        varDiff2Center hL hR * f x +
        varDiff2Right hL hR * f (x + hR • EuclideanSpace.single k 1) := by
  simp [varCoordDiff2, varCentralDiff2_def, neg_smul, sub_eq_add_neg]

/-- Uniform specialization of `varCentralDiff1`: when `hL = hR = h ≠ 0`, recovers
`(f (x + h) - f (x - h)) / (2 * h)`. -/
@[simp]
theorem varCentralDiff1_uniform {h : ℝ} (hh : h ≠ 0) (f : ℝ → ℝ) (x : ℝ) :
    varCentralDiff1 h h f x = (f (x + h) - f (x - h)) / (2 * h) := by
  rw [varCentralDiff1_def, varDiff1Left_def, varDiff1Center_def, varDiff1Right_def]
  have h2 : h + h ≠ 0 := by rw [← two_mul]; exact mul_ne_zero two_ne_zero hh
  field_simp [hh, h2]
  ring

/-- Uniform specialization of `varCentralDiff2`: when `hL = hR = h ≠ 0`, recovers
`(f (x + h) - 2 * f x + f (x - h)) / h²`. -/
@[simp]
theorem varCentralDiff2_uniform {h : ℝ} (hh : h ≠ 0) (f : ℝ → ℝ) (x : ℝ) :
    varCentralDiff2 h h f x = (f (x + h) - 2 * f x + f (x - h)) / h ^ 2 := by
  rw [varCentralDiff2_def, varDiff2Left_def, varDiff2Center_def, varDiff2Right_def]
  have h2 : h + h ≠ 0 := by rw [← two_mul]; exact mul_ne_zero two_ne_zero hh
  field_simp [hh, h2]
  ring

/-- Uniform specialization of `varCoordDiff1`. -/
@[simp]
theorem varCoordDiff1_uniform {d : ℕ} (k : Fin d) {h : ℝ} (hh : h ≠ 0)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    varCoordDiff1 k h h f x =
      (f (x + h • EuclideanSpace.single k 1) - f (x - h • EuclideanSpace.single k 1)) /
        (2 * h) := by
  rw [varCoordDiff1, varCentralDiff1_uniform hh, zero_add, zero_sub, neg_smul,
    show x + -(h • EuclideanSpace.single k 1) = x - h • EuclideanSpace.single k 1 from
      (sub_eq_add_neg _ _).symm]

/-- Uniform specialization of `varCoordDiff2`. -/
@[simp]
theorem varCoordDiff2_uniform {d : ℕ} (k : Fin d) {h : ℝ} (hh : h ≠ 0)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    varCoordDiff2 k h h f x =
      (f (x + h • EuclideanSpace.single k 1) - 2 * f x +
        f (x - h • EuclideanSpace.single k 1)) / h ^ 2 := by
  rw [varCoordDiff2, varCentralDiff2_uniform hh, zero_add, zero_sub, zero_smul, add_zero,
    neg_smul,
    show x + -(h • EuclideanSpace.single k 1) = x - h • EuclideanSpace.single k 1 from
      (sub_eq_add_neg _ _).symm]

end StencilWeights

/-! ### 2. Fornberg Identification and Quadratic Polynomial Exactness -/

section FornbergBridge

/-- Nonuniform three-node stencil `![x - hL, x, x + hR] : Fin 3 → ℝ`. -/
@[expose] def nonuniform3Nodes (x hL hR : ℝ) : Fin 3 → ℝ :=
  ![x - hL, x, x + hR]

theorem nonuniform3Nodes_def (x hL hR : ℝ) :
    nonuniform3Nodes x hL hR = ![x - hL, x, x + hR] := rfl

@[simp, grind =]
theorem nonuniform3Nodes_zero (x hL hR : ℝ) : nonuniform3Nodes x hL hR 0 = x - hL := rfl

@[simp, grind =]
theorem nonuniform3Nodes_one (x hL hR : ℝ) : nonuniform3Nodes x hL hR 1 = x := rfl

@[simp, grind =]
theorem nonuniform3Nodes_two (x hL hR : ℝ) : nonuniform3Nodes x hL hR 2 = x + hR := rfl

/-- When `0 < hL` and `0 < hR`, the three nodes `x - hL < x < x + hR` are pairwise distinct. -/
theorem injective_nonuniform3Nodes (x : ℝ) {hL hR : ℝ} (hLpos : 0 < hL) (hRpos : 0 < hR) :
    Function.Injective (nonuniform3Nodes x hL hR) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    first | rfl | (dsimp [nonuniform3Nodes] at hij; linarith)

/-- **Fornberg identification (order 1)**: row `1` of `fornbergDiffMatrix ![x - hL, x, x + hR] 1`
equals `(A₁, B₁, C₁)`. -/
theorem fornbergDiffMatrix_nonuniform3_one_row1 (x : ℝ) {hL hR : ℝ}
    (hLpos : 0 < hL) (hRpos : 0 < hR) :
    fornbergDiffMatrix (nonuniform3Nodes x hL hR) 1 1 =
      ![varDiff1Left hL hR, varDiff1Center hL hR, varDiff1Right hL hR] := by
  have hx := injective_nonuniform3Nodes x hLpos hRpos
  have hsum : hR + hL ≠ 0 := by linarith
  have hexact : ∀ m < Fintype.card (Fin 3),
      (∑ j : Fin 3, ![varDiff1Left hL hR, varDiff1Center hL hR, varDiff1Right hL hR] j *
        (nonuniform3Nodes x hL hR j) ^ m) =
        (Polynomial.derivative^[1] (Polynomial.X ^ m)).eval (nonuniform3Nodes x hL hR 1) := by
    intro m hm
    rw [Fintype.card_fin] at hm
    rw [Fin.sum_univ_three]
    interval_cases m
    · simp [varDiff1_sum_eq_zero hLpos.ne' hRpos.ne' hsum]
    · simp only [pow_one, Function.iterate_one, Polynomial.derivative_X, Polynomial.eval_one,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        nonuniform3Nodes_zero, nonuniform3Nodes_one, nonuniform3Nodes_two]
      have h0 := varDiff1_sum_eq_zero hLpos.ne' hRpos.ne' hsum
      have h1 := varDiff1_moment_one hLpos.ne' hRpos.ne' hsum
      linear_combination x * h0 + h1
    · simp only [Function.iterate_one, Polynomial.derivative_X_pow, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, Nat.cast_ofNat,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        nonuniform3Nodes_zero, nonuniform3Nodes_one, nonuniform3Nodes_two]
      have h0 := varDiff1_sum_eq_zero hLpos.ne' hRpos.ne' hsum
      have h1 := varDiff1_moment_one hLpos.ne' hRpos.ne' hsum
      have h2 := varDiff1_moment_two hsum
      linear_combination x ^ 2 * h0 + 2 * x * h1 + 2 * h2
  ext j
  have hcol : (Lagrange.basis Finset.univ (nonuniform3Nodes x hL hR) j).degree <
      Fintype.card (Fin 3) := by
    have hp := (lagrangeInterpLinearMap (nonuniform3Nodes x hL hR) (Pi.single j 1)).property
    rw [lagrangeInterpLinearMap_single] at hp
    exact Polynomial.mem_degreeLT.mp hp
  set p := Lagrange.basis Finset.univ (nonuniform3Nodes x hL hR) j
  have hp0 : ∀ c : Fin 3 → ℝ,
      (∑ r : Fin 3, c r * p.eval (nonuniform3Nodes x hL hR r)) = c j := fun c ↦ by
    have hev : ∀ r : Fin 3, p.eval (nonuniform3Nodes x hL hR r) = if r = j then 1 else 0 :=
      fun r ↦ by
        have hs := lagrangeInterpLinearMap_eval_node hx (Pi.single (M := fun _ ↦ ℝ) j 1) r
        rw [lagrangeInterpLinearMap_single] at hs
        change p.eval (nonuniform3Nodes x hL hR r) = Pi.single (M := fun _ ↦ ℝ) j 1 r at hs
        simpa [Pi.single_apply] using hs
    simp [hev]
  have hnat : p.natDegree < 3 := by
    by_cases hpzero : p = 0
    · simp [hpzero]
    · rw [Polynomial.degree_eq_natDegree hpzero, Fintype.card_fin] at hcol
      exact WithBot.coe_lt_coe.mp hcol
  have hp_eq : p = ∑ m ∈ Finset.range 3, Polynomial.C (p.coeff m) * Polynomial.X ^ m :=
    Polynomial.as_sum_range_C_mul_X_pow' p hnat
  have h1 :
      (∑ r : Fin 3, ![varDiff1Left hL hR, varDiff1Center hL hR, varDiff1Right hL hR] r *
        p.eval (nonuniform3Nodes x hL hR r)) =
        (Polynomial.derivative^[1] p).eval (nonuniform3Nodes x hL hR 1) := by
    conv_rhs => rw [hp_eq, Function.iterate_one, Polynomial.derivative_sum]
    simp_rw [Polynomial.derivative_C_mul, Polynomial.eval_finsetSum,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_eq_sum_range' hnat]
    calc
      ∑ r : Fin 3, ![varDiff1Left hL hR, varDiff1Center hL hR, varDiff1Right hL hR] r *
          ∑ m ∈ Finset.range 3, p.coeff m * nonuniform3Nodes x hL hR r ^ m
          = ∑ m ∈ Finset.range 3, p.coeff m *
              ∑ r : Fin 3, ![varDiff1Left hL hR, varDiff1Center hL hR, varDiff1Right hL hR] r *
                nonuniform3Nodes x hL hR r ^ m := by
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun r _ ↦ by ring
      _ = ∑ m ∈ Finset.range 3, p.coeff m *
            (Polynomial.derivative (Polynomial.X ^ m)).eval (nonuniform3Nodes x hL hR 1) := by
            refine Finset.sum_congr rfl fun m hm ↦ ?_
            rw [hexact m (by simpa [Fintype.card_fin] using Finset.mem_range.mp hm),
              Function.iterate_one]
  rw [hp0] at h1
  rw [fornbergDiffMatrix_apply, ← h1]

/-- **Fornberg identification (order 2)**: row `1` of `fornbergDiffMatrix ![x - hL, x, x + hR] 2`
equals `(A₂, B₂, C₂)`. -/
theorem fornbergDiffMatrix_nonuniform3_two_row1 (x : ℝ) {hL hR : ℝ}
    (hLpos : 0 < hL) (hRpos : 0 < hR) :
    fornbergDiffMatrix (nonuniform3Nodes x hL hR) 2 1 =
      ![varDiff2Left hL hR, varDiff2Center hL hR, varDiff2Right hL hR] := by
  have hx := injective_nonuniform3Nodes x hLpos hRpos
  have hsum : hL + hR ≠ 0 := by linarith
  have hexact : ∀ m < Fintype.card (Fin 3),
      (∑ j : Fin 3, ![varDiff2Left hL hR, varDiff2Center hL hR, varDiff2Right hL hR] j *
        (nonuniform3Nodes x hL hR j) ^ m) =
        (Polynomial.derivative^[2] (Polynomial.X ^ m)).eval (nonuniform3Nodes x hL hR 1) := by
    intro m hm
    rw [Fintype.card_fin] at hm
    rw [Fin.sum_univ_three]
    interval_cases m
    · simp [varDiff2_sum_eq_zero hLpos.ne' hRpos.ne' hsum, Function.iterate_succ_apply']
    · simp only [pow_one, Function.iterate_succ_apply', Function.iterate_zero_apply,
        Polynomial.derivative_X, Polynomial.derivative_one, Polynomial.eval_zero,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        nonuniform3Nodes_zero, nonuniform3Nodes_one, nonuniform3Nodes_two]
      have h0 := varDiff2_sum_eq_zero hLpos.ne' hRpos.ne' hsum
      have h1 := varDiff2_moment_one hLpos.ne' hRpos.ne' hsum
      linear_combination x * h0 + h1
    · simp only [Function.iterate_succ_apply', Function.iterate_zero_apply,
        Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul,
        zero_add, Polynomial.derivative_pow, Polynomial.derivative_X, mul_one,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
        Nat.cast_ofNat, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        nonuniform3Nodes_zero, nonuniform3Nodes_one, nonuniform3Nodes_two]
      norm_num
      have h0 := varDiff2_sum_eq_zero hLpos.ne' hRpos.ne' hsum
      have h1 := varDiff2_moment_one hLpos.ne' hRpos.ne' hsum
      have h2 := varDiff2_moment_two hsum
      linear_combination x ^ 2 * h0 + 2 * x * h1 + 2 * h2
  ext j
  have hcol : (Lagrange.basis Finset.univ (nonuniform3Nodes x hL hR) j).degree <
      Fintype.card (Fin 3) := by
    have hp := (lagrangeInterpLinearMap (nonuniform3Nodes x hL hR) (Pi.single j 1)).property
    rw [lagrangeInterpLinearMap_single] at hp
    exact Polynomial.mem_degreeLT.mp hp
  set p := Lagrange.basis Finset.univ (nonuniform3Nodes x hL hR) j
  have hp0 : ∀ c : Fin 3 → ℝ,
      (∑ r : Fin 3, c r * p.eval (nonuniform3Nodes x hL hR r)) = c j := fun c ↦ by
    have hev : ∀ r : Fin 3, p.eval (nonuniform3Nodes x hL hR r) = if r = j then 1 else 0 :=
      fun r ↦ by
        have hs := lagrangeInterpLinearMap_eval_node hx (Pi.single (M := fun _ ↦ ℝ) j 1) r
        rw [lagrangeInterpLinearMap_single] at hs
        change p.eval (nonuniform3Nodes x hL hR r) = Pi.single (M := fun _ ↦ ℝ) j 1 r at hs
        simpa [Pi.single_apply] using hs
    simp [hev]
  have hnat : p.natDegree < 3 := by
    by_cases hpzero : p = 0
    · simp [hpzero]
    · rw [Polynomial.degree_eq_natDegree hpzero, Fintype.card_fin] at hcol
      exact WithBot.coe_lt_coe.mp hcol
  have hp_eq : p = ∑ m ∈ Finset.range 3, Polynomial.C (p.coeff m) * Polynomial.X ^ m :=
    Polynomial.as_sum_range_C_mul_X_pow' p hnat
  have h2 :
      (∑ r : Fin 3, ![varDiff2Left hL hR, varDiff2Center hL hR, varDiff2Right hL hR] r *
        p.eval (nonuniform3Nodes x hL hR r)) =
        (Polynomial.derivative^[2] p).eval (nonuniform3Nodes x hL hR 1) := by
    conv_rhs =>
      rw [hp_eq, Function.iterate_succ_apply', Function.iterate_one, Polynomial.derivative_sum,
        Polynomial.derivative_sum]
    simp_rw [Polynomial.derivative_C_mul, Polynomial.eval_finsetSum, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_eq_sum_range' hnat]
    calc
      ∑ r : Fin 3, ![varDiff2Left hL hR, varDiff2Center hL hR, varDiff2Right hL hR] r *
          ∑ m ∈ Finset.range 3, p.coeff m * nonuniform3Nodes x hL hR r ^ m
          = ∑ m ∈ Finset.range 3, p.coeff m *
              ∑ r : Fin 3, ![varDiff2Left hL hR, varDiff2Center hL hR, varDiff2Right hL hR] r *
                nonuniform3Nodes x hL hR r ^ m := by
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun r _ ↦ by ring
      _ = ∑ m ∈ Finset.range 3, p.coeff m *
            (Polynomial.derivative (Polynomial.derivative (Polynomial.X ^ m))).eval
              (nonuniform3Nodes x hL hR 1) := by
            refine Finset.sum_congr rfl fun m hm ↦ ?_
            rw [hexact m (by simpa [Fintype.card_fin] using Finset.mem_range.mp hm),
              Function.iterate_succ_apply', Function.iterate_one]
  rw [hp0] at h2
  rw [fornbergDiffMatrix_apply, ← h2]

/-- Quadratic polynomial exactness of `varCentralDiff1`: exact for every polynomial of degree
`≤ 2`. -/
theorem varCentralDiff1_polynomial {hL hR : ℝ} (hLpos : 0 < hL) (hRpos : 0 < hR)
    (p : Polynomial ℝ) (hp : p.degree < 3) (x : ℝ) :
    varCentralDiff1 hL hR (fun t ↦ p.eval t) x = p.derivative.eval x := by
  have hx := injective_nonuniform3Nodes x hLpos hRpos
  have heval := fornbergDiffMatrix_mulVec_eval hx 1 p (by simpa using hp) 1
  rw [Matrix.mulVec, dotProduct, fornbergDiffMatrix_nonuniform3_one_row1 x hLpos hRpos,
    Fin.sum_univ_three] at heval
  simpa [varCentralDiff1_def, Function.iterate_one] using heval

/-- Quadratic polynomial exactness of `varCentralDiff2`: exact for every polynomial of degree
`≤ 2`. -/
theorem varCentralDiff2_polynomial {hL hR : ℝ} (hLpos : 0 < hL) (hRpos : 0 < hR)
    (p : Polynomial ℝ) (hp : p.degree < 3) (x : ℝ) :
    varCentralDiff2 hL hR (fun t ↦ p.eval t) x = p.derivative.derivative.eval x := by
  have hx := injective_nonuniform3Nodes x hLpos hRpos
  have heval := fornbergDiffMatrix_mulVec_eval hx 2 p (by simpa using hp) 1
  rw [Matrix.mulVec, dotProduct, fornbergDiffMatrix_nonuniform3_two_row1 x hLpos hRpos,
    Fin.sum_univ_three] at heval
  simpa [varCentralDiff2_def, Function.iterate_succ_apply', Function.iterate_one] using heval

end FornbergBridge

/-! ### 3. Quantitative Taylor Truncation Error Estimates -/

section TruncationError

private theorem taylor_lagrange_order2 {f : ℝ → ℝ} {x y : ℝ} (hxy : x ≠ y)
    (hf : ContDiffOn ℝ 3 f (uIcc x y)) (hx_cd : ContDiffAt ℝ 3 f x) :
    ∃ ξ ∈ uIoo x y,
      f y = f x + deriv f x * (y - x) + iteratedDeriv 2 f x * (y - x) ^ 2 / 2 +
        iteratedDeriv 3 f ξ * (y - x) ^ 3 / 6 := by
  obtain ⟨ξ, hξ, hrem⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 2) hxy hf
  have hpoly : taylorWithinEval f 2 (uIcc x y) x y =
      f x + deriv f x * (y - x) + iteratedDeriv 2 f x * (y - x) ^ 2 / 2 := by
    rw [taylor_within_apply]
    have hi1 : iteratedDerivWithin 1 f (uIcc x y) x = deriv f x := by
      rw [iteratedDerivWithin_eq_iteratedFDerivWithin,
        iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_uIcc hxy) (hx_cd.of_le (by norm_num))
          left_mem_uIcc,
        ← iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_one]
    have hi2 : iteratedDerivWithin 2 f (uIcc x y) x = iteratedDeriv 2 f x := by
      rw [iteratedDerivWithin_eq_iteratedFDerivWithin,
        iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_uIcc hxy) (hx_cd.of_le (by norm_num))
          left_mem_uIcc,
        ← iteratedDeriv_eq_iteratedFDeriv]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, mul_one,
      iteratedDerivWithin_zero, Nat.factorial_one, pow_one, smul_eq_mul,
      Nat.factorial_two, Nat.cast_ofNat, hi1, hi2]
    ring
  rw [hpoly] at hrem
  refine ⟨ξ, hξ, ?_⟩
  have hfac3 : ((Nat.factorial (2 + 1) : ℕ) : ℝ) = 6 := by norm_num [Nat.factorial]
  rw [hfac3] at hrem
  linarith

private theorem taylor_lagrange_order3 {f : ℝ → ℝ} {x y : ℝ} (hxy : x ≠ y)
    (hf : ContDiffOn ℝ 4 f (uIcc x y)) (hx_cd : ContDiffAt ℝ 4 f x) :
    ∃ ξ ∈ uIoo x y,
      f y = f x + deriv f x * (y - x) + iteratedDeriv 2 f x * (y - x) ^ 2 / 2 +
        iteratedDeriv 3 f x * (y - x) ^ 3 / 6 + iteratedDeriv 4 f ξ * (y - x) ^ 4 / 24 := by
  obtain ⟨ξ, hξ, hrem⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 3) hxy hf
  have hpoly : taylorWithinEval f 3 (uIcc x y) x y =
      f x + deriv f x * (y - x) + iteratedDeriv 2 f x * (y - x) ^ 2 / 2 +
        iteratedDeriv 3 f x * (y - x) ^ 3 / 6 := by
    rw [taylor_within_apply]
    have hi1 : iteratedDerivWithin 1 f (uIcc x y) x = deriv f x := by
      rw [iteratedDerivWithin_eq_iteratedFDerivWithin,
        iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_uIcc hxy) (hx_cd.of_le (by norm_num))
          left_mem_uIcc,
        ← iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_one]
    have hi2 : iteratedDerivWithin 2 f (uIcc x y) x = iteratedDeriv 2 f x := by
      rw [iteratedDerivWithin_eq_iteratedFDerivWithin,
        iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_uIcc hxy) (hx_cd.of_le (by norm_num))
          left_mem_uIcc,
        ← iteratedDeriv_eq_iteratedFDeriv]
    have hi3 : iteratedDerivWithin 3 f (uIcc x y) x = iteratedDeriv 3 f x := by
      rw [iteratedDerivWithin_eq_iteratedFDerivWithin,
        iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_uIcc hxy) (hx_cd.of_le (by norm_num))
          left_mem_uIcc,
        ← iteratedDeriv_eq_iteratedFDeriv]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, mul_one,
      iteratedDerivWithin_zero, Nat.factorial_one, pow_one, smul_eq_mul,
      Nat.factorial_two, Nat.cast_ofNat, hi1, hi2, hi3]
    have h3 : ((Nat.factorial 3 : ℕ) : ℝ) = 6 := by norm_num [Nat.factorial]
    rw [h3]
    ring
  rw [hpoly] at hrem
  refine ⟨ξ, hξ, ?_⟩
  have hfac4 : ((Nat.factorial (3 + 1) : ℕ) : ℝ) = 24 := by norm_num [Nat.factorial]
  rw [hfac4] at hrem
  linarith

private lemma uIcc_sub_stencil_left {x hL hR : ℝ} (hLpos : 0 < hL) (hRpos : 0 < hR) :
    uIcc x (x - hL) ⊆ Icc (x - hL) (x + hR) := by
  rw [uIcc_of_ge (by linarith)]
  exact Icc_subset_Icc_right (by linarith)

private lemma uIcc_sub_stencil_right {x hL hR : ℝ} (hLpos : 0 < hL) (hRpos : 0 < hR) :
    uIcc x (x + hR) ⊆ Icc (x - hL) (x + hR) := by
  rw [uIcc_of_le (by linarith)]
  exact Icc_subset_Icc_left (by linarith)

private lemma mem_Ioo_stencil_of_uIoo_left {x hL hR ξ : ℝ} (hLpos : 0 < hL) (hRpos : 0 < hR)
    (hξ : ξ ∈ uIoo x (x - hL)) : ξ ∈ Ioo (x - hL) (x + hR) := by
  rw [uIoo_of_ge (by linarith)] at hξ
  exact ⟨hξ.1, by linarith [hξ.2]⟩

private lemma mem_Ioo_stencil_of_uIoo_right {x hL hR ξ : ℝ} (hLpos : 0 < hL) (hRpos : 0 < hR)
    (hξ : ξ ∈ uIoo x (x + hR)) : ξ ∈ Ioo (x - hL) (x + hR) := by
  rw [uIoo_of_le (by linarith)] at hξ
  exact ⟨by linarith [hξ.1], hξ.2⟩

/-- **Sharp `O(hL * hR)` truncation error bound for `varCentralDiff1`**: for `f ∈ C³` on
`[x - hL, x + hR]` with `|f'''| ≤ M₃` on `(x - hL, x + hR)`,
`|varCentralDiff1 hL hR f x - deriv f x| ≤ (hL * hR / 6) * M₃`. -/
theorem abs_varCentralDiff1_sub_deriv_le {f : ℝ → ℝ} {x hL hR M₃ : ℝ}
    (hLpos : 0 < hL) (hRpos : 0 < hR)
    (hf : ContDiffOn ℝ 3 f (Icc (x - hL) (x + hR)))
    (hM : ∀ t ∈ Ioo (x - hL) (x + hR), |iteratedDeriv 3 f t| ≤ M₃) :
    |varCentralDiff1 hL hR f x - deriv f x| ≤ (hL * hR / 6) * M₃ := by
  have hx_cd : ContDiffAt ℝ 3 f x := hf.contDiffAt (Icc_mem_nhds (by linarith) (by linarith))
  obtain ⟨ξL, hξL, hfL⟩ := taylor_lagrange_order2 (by linarith : x ≠ x - hL)
    (hf.mono (uIcc_sub_stencil_left hLpos hRpos)) hx_cd
  obtain ⟨ξR, hξR, hfR⟩ := taylor_lagrange_order2 (by linarith : x ≠ x + hR)
    (hf.mono (uIcc_sub_stencil_right hLpos hRpos)) hx_cd
  have hξL_mem := mem_Ioo_stencil_of_uIoo_left hLpos hRpos hξL
  have hξR_mem := mem_Ioo_stencil_of_uIoo_right hLpos hRpos hξR
  have hsum : hR + hL ≠ 0 := by linarith
  have h0 := varDiff1_sum_eq_zero hLpos.ne' hRpos.ne' hsum
  have h1 := varDiff1_moment_one hLpos.ne' hRpos.ne' hsum
  have h2 := varDiff1_moment_two hsum
  have hdiff : varCentralDiff1 hL hR f x - deriv f x =
      (hL * hR / (6 * (hR + hL))) *
        (hL * iteratedDeriv 3 f ξL + hR * iteratedDeriv 3 f ξR) := by
    rw [varCentralDiff1_def, hfL, hfR]
    have hA : varDiff1Left hL hR * (-hL) ^ 3 / 6 =
        (hL * hR / (6 * (hR + hL))) * hL := by
      rw [varDiff1Left_def]; field_simp [hLpos.ne', hRpos.ne', hsum]
    have hC : varDiff1Right hL hR * hR ^ 3 / 6 =
        (hL * hR / (6 * (hR + hL))) * hR := by
      rw [varDiff1Right_def]; field_simp [hLpos.ne', hRpos.ne', hsum]
    have hremL : (x - hL) - x = -hL := by ring
    have hremR : (x + hR) - x = hR := by ring
    rw [hremL, hremR]
    linear_combination f x * h0 + deriv f x * h1 + iteratedDeriv 2 f x * h2 +
      iteratedDeriv 3 f ξL * hA + iteratedDeriv 3 f ξR * hC
  rw [hdiff, abs_mul, abs_of_pos (by positivity : 0 < hL * hR / (6 * (hR + hL)))]
  have htri : |hL * iteratedDeriv 3 f ξL + hR * iteratedDeriv 3 f ξR| ≤ (hR + hL) * M₃ := by
    calc
      |hL * iteratedDeriv 3 f ξL + hR * iteratedDeriv 3 f ξR|
          ≤ |hL * iteratedDeriv 3 f ξL| + |hR * iteratedDeriv 3 f ξR| := abs_add_le _ _
      _ = hL * |iteratedDeriv 3 f ξL| + hR * |iteratedDeriv 3 f ξR| := by
          rw [abs_mul, abs_mul, abs_of_pos hLpos, abs_of_pos hRpos]
      _ ≤ hL * M₃ + hR * M₃ := by
          gcongr
          · exact hM ξL hξL_mem
          · exact hM ξR hξR_mem
      _ = (hR + hL) * M₃ := by ring
  calc
    (hL * hR / (6 * (hR + hL))) * |hL * iteratedDeriv 3 f ξL + hR * iteratedDeriv 3 f ξR|
        ≤ (hL * hR / (6 * (hR + hL))) * ((hR + hL) * M₃) := by gcongr
    _ = (hL * hR / 6) * M₃ := by field_simp [hsum]

/-- **`O(max hL hR)` truncation error bound for `varCentralDiff2` on `C³` functions**:
`|varCentralDiff2 hL hR f x - f''(x)| ≤ ((hL² + hR²) / (3 * (hL + hR))) * M₃`. -/
theorem abs_varCentralDiff2_sub_deriv2_le_three {f : ℝ → ℝ} {x hL hR M₃ : ℝ}
    (hLpos : 0 < hL) (hRpos : 0 < hR)
    (hf : ContDiffOn ℝ 3 f (Icc (x - hL) (x + hR)))
    (hM : ∀ t ∈ Ioo (x - hL) (x + hR), |iteratedDeriv 3 f t| ≤ M₃) :
    |varCentralDiff2 hL hR f x - iteratedDeriv 2 f x| ≤
      ((hL ^ 2 + hR ^ 2) / (3 * (hL + hR))) * M₃ := by
  have hx_cd : ContDiffAt ℝ 3 f x := hf.contDiffAt (Icc_mem_nhds (by linarith) (by linarith))
  obtain ⟨ξL, hξL, hfL⟩ := taylor_lagrange_order2 (by linarith : x ≠ x - hL)
    (hf.mono (uIcc_sub_stencil_left hLpos hRpos)) hx_cd
  obtain ⟨ξR, hξR, hfR⟩ := taylor_lagrange_order2 (by linarith : x ≠ x + hR)
    (hf.mono (uIcc_sub_stencil_right hLpos hRpos)) hx_cd
  have hξL_mem := mem_Ioo_stencil_of_uIoo_left hLpos hRpos hξL
  have hξR_mem := mem_Ioo_stencil_of_uIoo_right hLpos hRpos hξR
  have hsum : hL + hR ≠ 0 := by linarith
  have h0 := varDiff2_sum_eq_zero hLpos.ne' hRpos.ne' hsum
  have h1 := varDiff2_moment_one hLpos.ne' hRpos.ne' hsum
  have h2 := varDiff2_moment_two hsum
  have hdiff : varCentralDiff2 hL hR f x - iteratedDeriv 2 f x =
      (hR ^ 2 * iteratedDeriv 3 f ξR - hL ^ 2 * iteratedDeriv 3 f ξL) / (3 * (hL + hR)) := by
    rw [varCentralDiff2_def, hfL, hfR]
    have hA : varDiff2Left hL hR * (-hL) ^ 3 / 6 = -hL ^ 2 / (3 * (hL + hR)) := by
      rw [varDiff2Left_def]; field_simp [hLpos.ne', hRpos.ne', hsum]; ring
    have hC : varDiff2Right hL hR * hR ^ 3 / 6 = hR ^ 2 / (3 * (hL + hR)) := by
      rw [varDiff2Right_def]; field_simp [hLpos.ne', hRpos.ne', hsum]; ring
    have hremL : (x - hL) - x = -hL := by ring
    have hremR : (x + hR) - x = hR := by ring
    rw [hremL, hremR]
    linear_combination f x * h0 + deriv f x * h1 + iteratedDeriv 2 f x * h2 +
      iteratedDeriv 3 f ξL * hA + iteratedDeriv 3 f ξR * hC
  rw [hdiff, abs_div, abs_of_pos (by positivity : 0 < 3 * (hL + hR)), div_mul_eq_mul_div]
  gcongr
  calc
    |hR ^ 2 * iteratedDeriv 3 f ξR - hL ^ 2 * iteratedDeriv 3 f ξL|
        ≤ |hR ^ 2 * iteratedDeriv 3 f ξR| + |hL ^ 2 * iteratedDeriv 3 f ξL| := abs_sub _ _
    _ = hR ^ 2 * |iteratedDeriv 3 f ξR| + hL ^ 2 * |iteratedDeriv 3 f ξL| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg hR), abs_of_nonneg (sq_nonneg hL)]
    _ ≤ hR ^ 2 * M₃ + hL ^ 2 * M₃ := by
        gcongr
        · exact hM ξR hξR_mem
        · exact hM ξL hξL_mem
    _ = (hL ^ 2 + hR ^ 2) * M₃ := by ring

/-- **`C⁴` skew-expanded truncation error bound for `varCentralDiff2`**: isolates the leading
asymmetry error `((hR - hL) / 3) * f'''(x)` and bounds the remainder by
`((hL² - hL * hR + hR²) / 12) * M₄`. When `hL = hR = h`, this gives `(h² / 12) * M₄`. -/
theorem abs_varCentralDiff2_sub_deriv2_sub_skew_le {f : ℝ → ℝ} {x hL hR M₄ : ℝ}
    (hLpos : 0 < hL) (hRpos : 0 < hR)
    (hf : ContDiffOn ℝ 4 f (Icc (x - hL) (x + hR)))
    (hM : ∀ t ∈ Ioo (x - hL) (x + hR), |iteratedDeriv 4 f t| ≤ M₄) :
    |varCentralDiff2 hL hR f x - iteratedDeriv 2 f x -
        ((hR - hL) / 3) * iteratedDeriv 3 f x| ≤
      ((hL ^ 2 - hL * hR + hR ^ 2) / 12) * M₄ := by
  have hx_cd : ContDiffAt ℝ 4 f x := hf.contDiffAt (Icc_mem_nhds (by linarith) (by linarith))
  obtain ⟨ξL, hξL, hfL⟩ := taylor_lagrange_order3 (by linarith : x ≠ x - hL)
    (hf.mono (uIcc_sub_stencil_left hLpos hRpos)) hx_cd
  obtain ⟨ξR, hξR, hfR⟩ := taylor_lagrange_order3 (by linarith : x ≠ x + hR)
    (hf.mono (uIcc_sub_stencil_right hLpos hRpos)) hx_cd
  have hξL_mem := mem_Ioo_stencil_of_uIoo_left hLpos hRpos hξL
  have hξR_mem := mem_Ioo_stencil_of_uIoo_right hLpos hRpos hξR
  have hsum : hL + hR ≠ 0 := by linarith
  have h0 := varDiff2_sum_eq_zero hLpos.ne' hRpos.ne' hsum
  have h1 := varDiff2_moment_one hLpos.ne' hRpos.ne' hsum
  have h2 := varDiff2_moment_two hsum
  have h3 : varDiff2Left hL hR * (-hL) ^ 3 / 6 + varDiff2Right hL hR * hR ^ 3 / 6 =
      (hR - hL) / 3 := by
    rw [varDiff2Left_def, varDiff2Right_def]
    field_simp [hLpos.ne', hRpos.ne', hsum]
    ring
  have hdiff : varCentralDiff2 hL hR f x - iteratedDeriv 2 f x -
      ((hR - hL) / 3) * iteratedDeriv 3 f x =
      (hL ^ 3 * iteratedDeriv 4 f ξL + hR ^ 3 * iteratedDeriv 4 f ξR) / (12 * (hL + hR)) := by
    rw [varCentralDiff2_def, hfL, hfR]
    have hA4 : varDiff2Left hL hR * (-hL) ^ 4 / 24 = hL ^ 3 / (12 * (hL + hR)) := by
      rw [varDiff2Left_def]; field_simp [hLpos.ne', hRpos.ne', hsum]; ring
    have hC4 : varDiff2Right hL hR * hR ^ 4 / 24 = hR ^ 3 / (12 * (hL + hR)) := by
      rw [varDiff2Right_def]; field_simp [hLpos.ne', hRpos.ne', hsum]; ring
    have hremL : (x - hL) - x = -hL := by ring
    have hremR : (x + hR) - x = hR := by ring
    rw [hremL, hremR]
    linear_combination f x * h0 + deriv f x * h1 + iteratedDeriv 2 f x * h2 +
      iteratedDeriv 3 f x * h3 + iteratedDeriv 4 f ξL * hA4 + iteratedDeriv 4 f ξR * hC4
  have hcub : (hL ^ 3 + hR ^ 3) / (12 * (hL + hR)) = (hL ^ 2 - hL * hR + hR ^ 2) / 12 := by
    have hfac : hL ^ 3 + hR ^ 3 = (hL + hR) * (hL ^ 2 - hL * hR + hR ^ 2) := by ring
    rw [hfac]
    field_simp [hsum]
  rw [hdiff, abs_div, abs_of_pos (by positivity : 0 < 12 * (hL + hR)), ← hcub, div_mul_eq_mul_div]
  gcongr
  calc
    |hL ^ 3 * iteratedDeriv 4 f ξL + hR ^ 3 * iteratedDeriv 4 f ξR|
        ≤ |hL ^ 3 * iteratedDeriv 4 f ξL| + |hR ^ 3 * iteratedDeriv 4 f ξR| := abs_add_le _ _
    _ = hL ^ 3 * |iteratedDeriv 4 f ξL| + hR ^ 3 * |iteratedDeriv 4 f ξR| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hLpos.le 3),
          abs_of_nonneg (pow_nonneg hRpos.le 3)]
    _ ≤ hL ^ 3 * M₄ + hR ^ 3 * M₄ := by
        gcongr
        · exact hM ξL hξL_mem
        · exact hM ξR hξR_mem
    _ = (hL ^ 3 + hR ^ 3) * M₄ := by ring

private lemma hasDerivAt_line_partialDeriv {d : ℕ} (k : Fin d)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)} {t : ℝ}
    (hf : DifferentiableAt ℝ f (x + t • EuclideanSpace.single k 1)) :
    HasDerivAt (fun s : ℝ ↦ f (x + s • EuclideanSpace.single k 1))
      (Curvilinear.partialDeriv k f (x + t • EuclideanSpace.single k 1)) t := by
  have hline : HasDerivAt (fun s : ℝ ↦ x + s • EuclideanSpace.single k 1)
      (EuclideanSpace.single k 1) t := by
    simpa using ((hasDerivAt_id t).smul_const (EuclideanSpace.single k (1 : ℝ))).const_add x
  rw [Curvilinear.partialDeriv_eq_fderiv]
  convert hf.hasFDerivAt.comp_hasDerivAt t hline; rfl

private lemma iteratedDeriv_line_eq {d : ℕ} (k : Fin d) :
    ∀ (m : ℕ) {f : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)} {t : ℝ},
      ContDiffAt ℝ m f (x + t • EuclideanSpace.single k 1) →
      iteratedDeriv m (fun s : ℝ ↦ f (x + s • EuclideanSpace.single k 1)) t =
        (Nat.iterate (Curvilinear.partialDeriv k) m f) (x + t • EuclideanSpace.single k 1)
  | 0, f, x, t, _ => by simp
  | m + 1, f, x, t, hf => by
      have hcd1 : ContDiffAt ℝ 1 f (x + t • EuclideanSpace.single k 1) :=
        hf.of_le (by exact_mod_cast Nat.le_add_left 1 m)
      have hcont : ContinuousAt (fun s : ℝ ↦ x + s • EuclideanSpace.single k 1) t := by fun_prop
      have hev : (fun s : ℝ ↦ deriv (fun u : ℝ ↦ f (x + u • EuclideanSpace.single k 1)) s) =ᶠ[𝓝 t]
          fun s : ℝ ↦ Curvilinear.partialDeriv k f (x + s • EuclideanSpace.single k 1) := by
        filter_upwards [hcont.tendsto.eventually (hcd1.eventually (by norm_num))] with s hs
        exact (hasDerivAt_line_partialDeriv k (hs.differentiableAt (by norm_num))).deriv
      have hpf : ContDiffAt ℝ m (Curvilinear.partialDeriv k f)
          (x + t • EuclideanSpace.single k 1) := by
        have hfd : ContDiffAt ℝ m (fderiv ℝ f) (x + t • EuclideanSpace.single k 1) :=
          hf.fderiv_right (m := m) (by norm_cast)
        have hfun : Curvilinear.partialDeriv k f =
            fun y ↦ fderiv ℝ f y (EuclideanSpace.single k 1) := by
          funext y
          exact Curvilinear.partialDeriv_eq_fderiv k f y
        rw [hfun]
        exact hfd.clm_apply contDiffAt_const
      rw [iteratedDeriv_succ', Filter.EventuallyEq.iteratedDeriv_eq m hev,
        iteratedDeriv_line_eq k m hpf, Function.iterate_succ_apply]

/-- Multidimensional first-order coordinate truncation bound for `varCoordDiff1`. -/
theorem abs_varCoordDiff1_sub_partialDeriv_le {d : ℕ} (k : Fin d)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)} {hL hR M₃ : ℝ}
    (hLpos : 0 < hL) (hRpos : 0 < hR)
    (hf : ∀ t ∈ Icc (-hL) hR, ContDiffAt ℝ 3 f (x + t • EuclideanSpace.single k 1))
    (hM : ∀ t ∈ Ioo (-hL) hR,
      |Curvilinear.partialDeriv k (Curvilinear.partialDeriv k (Curvilinear.partialDeriv k f))
        (x + t • EuclideanSpace.single k 1)| ≤ M₃) :
    |varCoordDiff1 k hL hR f x - Curvilinear.partialDeriv k f x| ≤ (hL * hR / 6) * M₃ := by
  let g : ℝ → ℝ := fun t ↦ f (x + t • EuclideanSpace.single k 1)
  have hg_cd : ContDiffOn ℝ 3 g (Icc (0 - hL) (0 + hR)) := fun t ht ↦ by
    rw [zero_sub, zero_add] at ht
    have hline : ContDiffAt ℝ 3 (fun s : ℝ ↦ x + s • EuclideanSpace.single k 1) t :=
      contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const)
    exact ((hf t ht).comp t hline).contDiffWithinAt
  have hg_M : ∀ t ∈ Ioo (0 - hL) (0 + hR), |iteratedDeriv 3 g t| ≤ M₃ := fun t ht ↦ by
    rw [zero_sub, zero_add] at ht
    have hcd3 := hf t (Ioo_subset_Icc_self ht)
    rw [iteratedDeriv_line_eq k 3 hcd3]
    simpa only [Function.iterate_succ_apply, Function.iterate_zero, id_eq] using hM t ht
  have hderiv0 : deriv g 0 = Curvilinear.partialDeriv k f x := by
    have hcd0 := hf 0 ⟨by linarith, by linarith⟩
    simpa [g] using (hasDerivAt_line_partialDeriv k (hcd0.differentiableAt (by norm_num))).deriv
  simpa only [varCoordDiff1, hderiv0] using
    abs_varCentralDiff1_sub_deriv_le hLpos hRpos hg_cd hg_M

/-- Multidimensional second-order coordinate truncation bound for `varCoordDiff2` on `C³`
functions. -/
theorem abs_varCoordDiff2_sub_partialDeriv_le {d : ℕ} (k : Fin d)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)} {hL hR M₃ : ℝ}
    (hLpos : 0 < hL) (hRpos : 0 < hR)
    (hf : ∀ t ∈ Icc (-hL) hR, ContDiffAt ℝ 3 f (x + t • EuclideanSpace.single k 1))
    (hM : ∀ t ∈ Ioo (-hL) hR,
      |Curvilinear.partialDeriv k (Curvilinear.partialDeriv k (Curvilinear.partialDeriv k f))
        (x + t • EuclideanSpace.single k 1)| ≤ M₃) :
    |varCoordDiff2 k hL hR f x -
        Curvilinear.partialDeriv k (Curvilinear.partialDeriv k f) x| ≤
      ((hL ^ 2 + hR ^ 2) / (3 * (hL + hR))) * M₃ := by
  let g : ℝ → ℝ := fun t ↦ f (x + t • EuclideanSpace.single k 1)
  have hg_cd : ContDiffOn ℝ 3 g (Icc (0 - hL) (0 + hR)) := fun t ht ↦ by
    rw [zero_sub, zero_add] at ht
    have hline : ContDiffAt ℝ 3 (fun s : ℝ ↦ x + s • EuclideanSpace.single k 1) t :=
      contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const)
    exact ((hf t ht).comp t hline).contDiffWithinAt
  have hg_M : ∀ t ∈ Ioo (0 - hL) (0 + hR), |iteratedDeriv 3 g t| ≤ M₃ := fun t ht ↦ by
    rw [zero_sub, zero_add] at ht
    have hcd3 := hf t (Ioo_subset_Icc_self ht)
    rw [iteratedDeriv_line_eq k 3 hcd3]
    simpa only [Function.iterate_succ_apply, Function.iterate_zero, id_eq] using hM t ht
  have hderiv2 : iteratedDeriv 2 g 0 =
      Curvilinear.partialDeriv k (Curvilinear.partialDeriv k f) x := by
    have hcd2 : ContDiffAt ℝ (2 : ℕ) f (x + (0 : ℝ) • EuclideanSpace.single k 1) :=
      (hf 0 ⟨by linarith, by linarith⟩).of_le
        (show ((2 : ℕ) : WithTop ℕ∞) ≤ 3 from by exact_mod_cast (by omega : 2 ≤ 3))
    simpa [g] using iteratedDeriv_line_eq k 2 (t := (0 : ℝ)) hcd2
  simpa only [varCoordDiff2, hderiv2] using
    abs_varCentralDiff2_sub_deriv2_le_three hLpos hRpos hg_cd hg_M

end TruncationError

/-! ### 4. Variable-Grid Interior Dirichlet Matrices and Weighted Positive Definiteness -/

section VariableGridMatrices

/-- Grid spacing vector `h_j = x_{j+1} - x_j` for a mesh `x : Fin (m + 2) → ℝ`. -/
@[expose] noncomputable def gridStepVec {m : ℕ} (x : Fin (m + 2) → ℝ) (j : Fin (m + 1)) : ℝ :=
  x j.succ - x j.castSucc

theorem gridStepVec_def {m : ℕ} (x : Fin (m + 2) → ℝ) (j : Fin (m + 1)) :
    gridStepVec x j = x j.succ - x j.castSucc := rfl

/-- Dual cell-width weights `w_i = (h_i + h_{i+1}) / 2` at interior nodes `i : Fin m`. -/
@[expose] noncomputable def varGridWeight {m : ℕ} (x : Fin (m + 2) → ℝ) (i : Fin m) : ℝ :=
  (gridStepVec x i.castSucc + gridStepVec x i.succ) / 2

theorem varGridWeight_def {m : ℕ} (x : Fin (m + 2) → ℝ) (i : Fin m) :
    varGridWeight x i = (gridStepVec x i.castSucc + gridStepVec x i.succ) / 2 := rfl

/-- Every spacing `gridStepVec x j` is strictly positive for a strictly increasing grid `x`. -/
theorem gridStepVec_pos {m : ℕ} {x : Fin (m + 2) → ℝ} (hx : StrictMono x) (j : Fin (m + 1)) :
    0 < gridStepVec x j :=
  sub_pos.mpr (hx (Fin.castSucc_lt_succ (i := j)))

/-- Every dual cell width `varGridWeight x i` is strictly positive for a strictly increasing grid
`x`. -/
theorem varGridWeight_pos {m : ℕ} {x : Fin (m + 2) → ℝ} (hx : StrictMono x) (i : Fin m) :
    0 < varGridWeight x i := by
  have h1 := gridStepVec_pos hx i.castSucc
  have h2 := gridStepVec_pos hx i.succ
  rw [varGridWeight_def]
  linarith

/-- Interior Dirichlet first-derivative finite-difference matrix `D_{1,x} ∈ ℝ^{m × m}` on a
nonuniform grid `x : Fin (m + 2) → ℝ` with homogeneous Dirichlet boundary values at `0` and
`m + 1`. -/
@[expose] noncomputable def varGridDiff1Matrix {m : ℕ} (x : Fin (m + 2) → ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦
    let hL := gridStepVec x i.castSucc
    let hR := gridStepVec x i.succ
    if i.val = j.val then varDiff1Center hL hR
    else if j.val + 1 = i.val then varDiff1Left hL hR
    else if i.val + 1 = j.val then varDiff1Right hL hR
    else 0

theorem varGridDiff1Matrix_def {m : ℕ} (x : Fin (m + 2) → ℝ) :
    varGridDiff1Matrix x =
      Matrix.of fun i j ↦
        let hL := gridStepVec x i.castSucc
        let hR := gridStepVec x i.succ
        if i.val = j.val then varDiff1Center hL hR
        else if j.val + 1 = i.val then varDiff1Left hL hR
        else if i.val + 1 = j.val then varDiff1Right hL hR
        else 0 := rfl

@[simp, grind =]
theorem varGridDiff1Matrix_apply {m : ℕ} (x : Fin (m + 2) → ℝ) (i j : Fin m) :
    varGridDiff1Matrix x i j =
      if i.val = j.val then varDiff1Center (gridStepVec x i.castSucc) (gridStepVec x i.succ)
      else if j.val + 1 = i.val then varDiff1Left (gridStepVec x i.castSucc) (gridStepVec x i.succ)
      else if i.val + 1 = j.val then varDiff1Right (gridStepVec x i.castSucc) (gridStepVec x i.succ)
      else 0 := rfl

/-- Interior Dirichlet second-derivative finite-difference matrix `D_{2,x} ∈ ℝ^{m × m}` on a
nonuniform grid `x : Fin (m + 2) → ℝ` with homogeneous Dirichlet boundary values at `0` and
`m + 1`. -/
@[expose] noncomputable def varGridDiff2Matrix {m : ℕ} (x : Fin (m + 2) → ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦
    let hL := gridStepVec x i.castSucc
    let hR := gridStepVec x i.succ
    if i.val = j.val then varDiff2Center hL hR
    else if j.val + 1 = i.val then varDiff2Left hL hR
    else if i.val + 1 = j.val then varDiff2Right hL hR
    else 0

theorem varGridDiff2Matrix_def {m : ℕ} (x : Fin (m + 2) → ℝ) :
    varGridDiff2Matrix x =
      Matrix.of fun i j ↦
        let hL := gridStepVec x i.castSucc
        let hR := gridStepVec x i.succ
        if i.val = j.val then varDiff2Center hL hR
        else if j.val + 1 = i.val then varDiff2Left hL hR
        else if i.val + 1 = j.val then varDiff2Right hL hR
        else 0 := rfl

@[simp, grind =]
theorem varGridDiff2Matrix_apply {m : ℕ} (x : Fin (m + 2) → ℝ) (i j : Fin m) :
    varGridDiff2Matrix x i j =
      if i.val = j.val then varDiff2Center (gridStepVec x i.castSucc) (gridStepVec x i.succ)
      else if j.val + 1 = i.val then varDiff2Left (gridStepVec x i.castSucc) (gridStepVec x i.succ)
      else if i.val + 1 = j.val then varDiff2Right (gridStepVec x i.castSucc) (gridStepVec x i.succ)
      else 0 := rfl

/-- Zero-extended nodal vector for homogeneous Dirichlet boundary conditions on `Fin m`. -/
@[expose] noncomputable def zeroPadDirichlet {m : ℕ} (u : Fin m → ℝ) (k : ℕ) : ℝ :=
  if k = 0 then 0 else if hk' : k - 1 < m then u ⟨k - 1, hk'⟩ else 0

theorem zeroPadDirichlet_def {m : ℕ} (u : Fin m → ℝ) (k : ℕ) :
    zeroPadDirichlet u k =
      if k = 0 then 0 else if hk' : k - 1 < m then u ⟨k - 1, hk'⟩ else 0 := rfl

/-- Stencil action of `varGridDiff2Matrix x` on an interior vector `u : Fin m → ℝ` with zero
Dirichlet padding at the boundary. -/
theorem varGridDiff2Matrix_mulVec {m : ℕ} (x : Fin (m + 2) → ℝ) (u : Fin m → ℝ) (i : Fin m) :
    (varGridDiff2Matrix x *ᵥ u) i =
      varDiff2Left (gridStepVec x i.castSucc) (gridStepVec x i.succ) *
          zeroPadDirichlet u i.val +
        varDiff2Center (gridStepVec x i.castSucc) (gridStepVec x i.succ) * u i +
        varDiff2Right (gridStepVec x i.castSucc) (gridStepVec x i.succ) *
          zeroPadDirichlet u (i.val + 2) := by
  rw [Matrix.mulVec, dotProduct]
  let wL := varDiff2Left (gridStepVec x i.castSucc) (gridStepVec x i.succ)
  let wC := varDiff2Center (gridStepVec x i.castSucc) (gridStepVec x i.succ)
  let wR := varDiff2Right (gridStepVec x i.castSucc) (gridStepVec x i.succ)
  have hsum : (∑ j : Fin m, varGridDiff2Matrix x i j * u j) =
      (if h : 0 < i.val then wL * u ⟨i.val - 1, by omega⟩ else 0) + wC * u i +
        (if h : i.val + 1 < m then wR * u ⟨i.val + 1, h⟩ else 0) := by
    have hsplit : ∀ j : Fin m,
        varGridDiff2Matrix x i j * u j =
          (if j = i then wC * u j else 0) +
            (if j.val + 1 = i.val then wL * u j else 0) +
            (if i.val + 1 = j.val then wR * u j else 0) := fun j ↦ by
      simp only [varGridDiff2Matrix_apply]
      by_cases hij : i.val = j.val
      · have heq : j = i := Fin.ext hij.symm
        simp [hij, heq, wC]
      · have hne : j ≠ i := fun h ↦ hij (congrArg Fin.val h).symm
        by_cases h1 : j.val + 1 = i.val
        · have h2 : ¬ i.val + 1 = j.val := by omega
          simp [hij, hne, h1, h2, wL]
        · by_cases h2 : i.val + 1 = j.val
          · simp [hij, hne, h1, h2, wR]
          · simp [hij, hne, h1, h2]
    simp_rw [hsplit, Finset.sum_add_distrib]
    have hc : (∑ j : Fin m, if j = i then wC * u j else 0) = wC * u i := by simp
    have hl : (∑ j : Fin m, if j.val + 1 = i.val then wL * u j else 0) =
        if h : 0 < i.val then wL * u ⟨i.val - 1, by omega⟩ else 0 := by
      split_ifs with hi0
      · have hmem : (⟨i.val - 1, by omega⟩ : Fin m) ∈ Finset.univ := Finset.mem_univ _
        rw [Finset.sum_eq_single ⟨i.val - 1, by omega⟩]
        · simp [Nat.sub_add_cancel hi0]
        · intro b _ hb
          have hne : b.val + 1 ≠ i.val := fun heq ↦ hb (Fin.ext (by simp; omega))
          simp [hne]
        · intro h
          exact absurd hmem h
      · exact Finset.sum_eq_zero fun b _ ↦ by
          have hne : b.val + 1 ≠ i.val := by omega
          simp [hne]
    have hr : (∑ j : Fin m, if i.val + 1 = j.val then wR * u j else 0) =
        if h : i.val + 1 < m then wR * u ⟨i.val + 1, h⟩ else 0 := by
      split_ifs with him
      · have hmem : (⟨i.val + 1, him⟩ : Fin m) ∈ Finset.univ := Finset.mem_univ _
        rw [Finset.sum_eq_single ⟨i.val + 1, him⟩]
        · simp
        · intro b _ hb
          have hne : i.val + 1 ≠ b.val := fun heq ↦ hb (Fin.ext heq.symm)
          simp [hne]
        · intro h
          exact absurd hmem h
      · exact Finset.sum_eq_zero fun b _ ↦ by
          have hne : i.val + 1 ≠ b.val := by omega
          simp [hne]
    rw [hc, hl, hr]
    ring
  rw [hsum]
  have hpadL : zeroPadDirichlet u i.val = if h : 0 < i.val then u ⟨i.val - 1, by omega⟩ else 0 := by
    rw [zeroPadDirichlet_def]
    by_cases hi0 : 0 < i.val
    · have hlt : i.val - 1 < m := by omega
      simp [hi0.ne', hlt]
    · have heq0 : i.val = 0 := by omega
      simp [heq0]
  have hpadR : zeroPadDirichlet u (i.val + 2) =
      if h : i.val + 1 < m then u ⟨i.val + 1, h⟩ else 0 := by
    rw [zeroPadDirichlet_def]
    by_cases hlt : i.val + 1 < m <;> simp [hlt]
  rw [hpadL, hpadR]
  split_ifs <;> ring

/-- Cell-width weighted variable-grid stiffness matrix `K_x = -diag(w) * D_{2,x}`. -/
@[expose] noncomputable def varGridStiffnessMatrix {m : ℕ} (x : Fin (m + 2) → ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  -Matrix.diagonal (varGridWeight x) * varGridDiff2Matrix x

theorem varGridStiffnessMatrix_def {m : ℕ} (x : Fin (m + 2) → ℝ) :
    varGridStiffnessMatrix x = -Matrix.diagonal (varGridWeight x) * varGridDiff2Matrix x := rfl

/-- **Bidiagonal stiffness factorization**: for every strictly increasing grid `x`,
`-diag(w) * D_{2,x} = R_m * diag(h_j⁻¹) * R_mᵀ`. -/
theorem varGridStiffnessMatrix_eq_bidiag {m : ℕ} {x : Fin (m + 2) → ℝ} (hx : StrictMono x) :
    varGridStiffnessMatrix x =
      Matrix.diffBidiagMatrix m * Matrix.diagonal (fun j ↦ (gridStepVec x j)⁻¹) *
        (Matrix.diffBidiagMatrix m)ᵀ := by
  ext i k
  rw [varGridStiffnessMatrix_def, Matrix.neg_mul, Matrix.neg_apply, Matrix.diagonal_mul,
    Matrix.mul_assoc, Matrix.mul_apply]
  have hrow : ∀ f : Fin (m + 1) → ℝ,
      (∑ j : Fin (m + 1), Matrix.diffBidiagMatrix m i j * f j) = f i.castSucc - f i.succ := by
    intro f
    have hpt : ∀ j : Fin (m + 1), Matrix.diffBidiagMatrix m i j * f j =
        (if j = i.castSucc then f j else 0) - (if j = i.succ then f j else 0) := fun j ↦ by
      rw [Matrix.diffBidiagMatrix_apply]
      have hjc : j = i.castSucc ↔ i.val = j.val := by simp [Fin.ext_iff, eq_comm]
      have hjs : j = i.succ ↔ i.val + 1 = j.val := by simp [Fin.ext_iff, eq_comm]
      simp_rw [hjc, hjs]
      by_cases h1 : i.val = j.val
      · simp [h1]
      · by_cases h2 : i.val + 1 = j.val <;> simp [h1, h2]
    simp_rw [hpt, Finset.sum_sub_distrib]
    simp
  rw [hrow fun j ↦ (Matrix.diagonal (fun j ↦ (gridStepVec x j)⁻¹) *
      (Matrix.diffBidiagMatrix m)ᵀ) j k]
  rw [Matrix.diagonal_mul, Matrix.diagonal_mul, Matrix.transpose_apply, Matrix.transpose_apply,
    Matrix.diffBidiagMatrix_apply, Matrix.diffBidiagMatrix_apply, varGridDiff2Matrix_apply,
    varGridWeight_def, varDiff2Left_def, varDiff2Center_def, varDiff2Right_def,
    Fin.val_castSucc, Fin.val_succ]
  have hLpos := gridStepVec_pos hx i.castSucc
  have hRpos := gridStepVec_pos hx i.succ
  have hsum : gridStepVec x i.castSucc + gridStepVec x i.succ ≠ 0 := by linarith
  by_cases hik : i.val = k.val
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hik h,
      ite_eq_left_iff.mpr fun h ↦ absurd hik.symm h,
      ite_eq_right_iff.mpr fun h ↦ absurd h (by omega),
      ite_eq_left_iff.mpr fun h ↦ absurd (by omega : k.val + 1 = i.val + 1) h]
    field_simp [hLpos.ne', hRpos.ne']
    ring
  · by_cases h1 : k.val + 1 = i.val
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hik,
        ite_eq_left_iff.mpr fun h ↦ absurd h1 h,
        ite_eq_right_iff.mpr fun h ↦ absurd h (by omega),
        ite_eq_left_iff.mpr fun h ↦ absurd h1 h,
        ite_eq_right_iff.mpr fun h ↦ absurd h (by omega),
        ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
      field_simp [hLpos.ne', hRpos.ne', hsum]
      ring
    · by_cases h2 : i.val + 1 = k.val
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hik,
          ite_eq_right_iff.mpr fun h ↦ absurd h h1,
          ite_eq_left_iff.mpr fun h ↦ absurd h2 h,
          ite_eq_right_iff.mpr fun h ↦ absurd h (by omega),
          ite_eq_right_iff.mpr fun h ↦ absurd h (by omega),
          ite_eq_left_iff.mpr fun h ↦ absurd h2.symm h]
        field_simp [hLpos.ne', hRpos.ne', hsum]
        ring
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hik,
          ite_eq_right_iff.mpr fun h ↦ absurd h h1,
          ite_eq_right_iff.mpr fun h ↦ absurd h h2,
          ite_eq_right_iff.mpr fun h ↦ absurd h (by omega),
          ite_eq_right_iff.mpr fun h ↦ absurd h (by omega),
          ite_eq_right_iff.mpr fun h ↦ absurd h (by omega),
          ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
        ring

/-- **Weighted positive definiteness of 1D variable-grid Dirichlet stiffness**:
`varGridStiffnessMatrix x = -diag(w) * D_{2,x}` is symmetric positive definite. -/
theorem posDef_varGridStiffnessMatrix {m : ℕ} {x : Fin (m + 2) → ℝ} (hx : StrictMono x) :
    (varGridStiffnessMatrix x).PosDef := by
  rw [varGridStiffnessMatrix_eq_bidiag hx]
  exact Matrix.posDef_diffBidiag_mul_diagonal_mul_transpose m fun j ↦
    inv_pos.mpr (gridStepVec_pos hx j)

/-- **Symmetrized positive definiteness**: `W^{1/2} * (-D_{2,x}) * W^{-1/2}` is symmetric positive
definite for every strictly increasing grid `x`. -/
theorem posDef_varGridSymmNegDiff2 {m : ℕ} {x : Fin (m + 2) → ℝ} (hx : StrictMono x) :
    (Matrix.diagonal (fun i ↦ Real.sqrt (varGridWeight x i)) * (-varGridDiff2Matrix x) *
      Matrix.diagonal (fun i ↦ (Real.sqrt (varGridWeight x i))⁻¹)).PosDef := by
  let S : Matrix (Fin m) (Fin m) ℝ :=
    Matrix.diagonal (fun i ↦ (Real.sqrt (varGridWeight x i))⁻¹)
  have hS_inj : Function.Injective S.vecMul := by
    intro u v huv
    ext i
    have hi := congrFun huv i
    simp only [S, Matrix.vecMul_diagonal] at hi
    have hsq_ne : (Real.sqrt (varGridWeight x i))⁻¹ ≠ 0 :=
      inv_ne_zero (Real.sqrt_pos.mpr (varGridWeight_pos hx i)).ne'
    exact mul_right_cancel₀ hsq_ne hi
  have hmul_diag :
      Matrix.diagonal (fun i ↦ Real.sqrt (varGridWeight x i)) =
        S * Matrix.diagonal (varGridWeight x) := by
    dsimp [S]
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    ext i
    have hwpos : 0 < varGridWeight x i := varGridWeight_pos hx i
    have hsq_ne : Real.sqrt (varGridWeight x i) ≠ 0 := (Real.sqrt_pos.mpr hwpos).ne'
    calc
      Real.sqrt (varGridWeight x i)
          = (Real.sqrt (varGridWeight x i))⁻¹ * (Real.sqrt (varGridWeight x i) *
              Real.sqrt (varGridWeight x i)) := by field_simp [hsq_ne]
      _ = (Real.sqrt (varGridWeight x i))⁻¹ * varGridWeight x i := by
          rw [Real.mul_self_sqrt hwpos.le]
  have hcongr :
      Matrix.diagonal (fun i ↦ Real.sqrt (varGridWeight x i)) * (-varGridDiff2Matrix x) * S =
        S * varGridStiffnessMatrix x * Sᴴ := by
    have hS_herm : Sᴴ = S := by
      simp [S, Matrix.conjTranspose_eq_transpose_of_trivial]
    rw [hS_herm, varGridStiffnessMatrix_def, hmul_diag]
    simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
  rw [hcongr]
  exact (posDef_varGridStiffnessMatrix hx).mul_mul_conjTranspose_same hS_inj

/-- Every real eigenvalue `μ` of `-varGridDiff2Matrix x` is strictly positive. -/
theorem eigenvalue_pos_of_neg_varGridDiff2Matrix {m : ℕ} {x : Fin (m + 2) → ℝ} (hx : StrictMono x)
    {v : Fin m → ℝ} (hv : v ≠ 0) {μ : ℝ} (heig : (-varGridDiff2Matrix x) *ᵥ v = μ • v) :
    0 < μ := by
  have hKpos : 0 < v ⬝ᵥ (varGridStiffnessMatrix x *ᵥ v) := by
    simpa [star_trivial] using (posDef_varGridStiffnessMatrix hx).dotProduct_mulVec_pos hv
  have hWpos : 0 < v ⬝ᵥ (Matrix.diagonal (varGridWeight x) *ᵥ v) := by
    have hWpd : (Matrix.diagonal (varGridWeight x)).PosDef :=
      Matrix.PosDef.diagonal (fun i ↦ varGridWeight_pos hx i)
    simpa [star_trivial] using hWpd.dotProduct_mulVec_pos hv
  have hKeq : varGridStiffnessMatrix x *ᵥ v = μ • (Matrix.diagonal (varGridWeight x) *ᵥ v) := by
    rw [varGridStiffnessMatrix_def, Matrix.neg_mul, ← Matrix.mul_neg, ← Matrix.mulVec_mulVec, heig,
      Matrix.mulVec_smul]
  rw [hKeq, dotProduct_smul, smul_eq_mul] at hKpos
  exact pos_of_mul_pos_left hKpos hWpos.le

/-- Two-dimensional variable-grid interior Dirichlet Laplacian
`L_{2D} = D_{2,x} ⊕ D_{2,y} = D_{2,x} ⊗ 1 + 1 ⊗ D_{2,y}` on `Fin mx × Fin my`. -/
@[expose] noncomputable def varGridLaplacian2D {mx my : ℕ} (x : Fin (mx + 2) → ℝ)
    (y : Fin (my + 2) → ℝ) : Matrix (Fin mx × Fin my) (Fin mx × Fin my) ℝ :=
  Matrix.kroneckerSum (varGridDiff2Matrix x) (varGridDiff2Matrix y)

theorem varGridLaplacian2D_def {mx my : ℕ} (x : Fin (mx + 2) → ℝ) (y : Fin (my + 2) → ℝ) :
    varGridLaplacian2D x y =
      Matrix.kroneckerSum (varGridDiff2Matrix x) (varGridDiff2Matrix y) := rfl

/-- Tensor-product dual cell-area weight matrix `W_{2D} = W_x ⊗ W_y` on `Fin mx × Fin my`. -/
@[expose] noncomputable def varGridWeight2D {mx my : ℕ} (x : Fin (mx + 2) → ℝ)
    (y : Fin (my + 2) → ℝ) : Matrix (Fin mx × Fin my) (Fin mx × Fin my) ℝ :=
  Matrix.diagonal (varGridWeight x) ⊗ₖ Matrix.diagonal (varGridWeight y)

theorem varGridWeight2D_def {mx my : ℕ} (x : Fin (mx + 2) → ℝ) (y : Fin (my + 2) → ℝ) :
    varGridWeight2D x y =
      Matrix.diagonal (varGridWeight x) ⊗ₖ Matrix.diagonal (varGridWeight y) := rfl

private lemma posDef_diagonal_kronecker {m n : Type*} [Finite m] [DecidableEq m] [Finite n]
    {w : m → ℝ} (hw : ∀ i, 0 < w i) {B : Matrix n n ℝ} (hB : B.PosDef) :
    (Matrix.diagonal w ⊗ₖ B).PosDef := by
  classical
  have := Fintype.ofFinite m
  have := Fintype.ofFinite n
  let S : Matrix (m × n) (m × n) ℝ :=
    Matrix.diagonal (fun i ↦ Real.sqrt (w i)) ⊗ₖ (1 : Matrix n n ℝ)
  have hS_inj : Function.Injective S.vecMul := by
    intro u v huv
    ext ⟨i, j⟩
    have hij := congrFun huv (i, j)
    have hdiag : S = Matrix.diagonal (fun p : m × n ↦ Real.sqrt (w p.1)) := by
      ext ⟨a, b⟩ ⟨c, d⟩
      simp only [S, Matrix.kronecker_apply, Matrix.diagonal_apply, Matrix.one_apply]
      by_cases hac : a = c <;> by_cases hbd : b = d <;> simp [hac, hbd]
    dsimp only at hij
    rw [hdiag] at hij
    simp_rw [Matrix.vecMul_diagonal] at hij
    exact mul_right_cancel₀ (Real.sqrt_pos.mpr (hw i)).ne' hij
  have hcongr : Matrix.diagonal w ⊗ₖ B = S * ((1 : Matrix m m ℝ) ⊗ₖ B) * Sᴴ := by
    have hSh : Sᴴ = S := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial]
      simp [S]
    rw [hSh, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
      Matrix.one_mul, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
    congr 2
    ext i
    exact (Real.mul_self_sqrt (hw i).le).symm
  rw [hcongr]
  exact (Matrix.PosDef.one_kronecker hB).mul_mul_conjTranspose_same hS_inj

private lemma posDef_kronecker_diagonal {m n : Type*} [Finite m] [Finite n] [DecidableEq n]
    {A : Matrix m m ℝ} (hA : A.PosDef) {w : n → ℝ} (hw : ∀ j, 0 < w j) :
    (A ⊗ₖ Matrix.diagonal w).PosDef := by
  classical
  have := Fintype.ofFinite m
  have := Fintype.ofFinite n
  have hsub : A ⊗ₖ Matrix.diagonal w =
      (Matrix.diagonal w ⊗ₖ A).submatrix (Equiv.prodComm m n) (Equiv.prodComm m n) := by
    ext ⟨a, b⟩ ⟨c, d⟩
    simp [Matrix.submatrix_apply, Matrix.diagonal_apply, mul_comm]
  rw [hsub]
  exact (posDef_diagonal_kronecker hw hA).submatrix (Equiv.prodComm m n).injective

private lemma varGridWeight2D_eq_diagonal {mx my : ℕ} (x : Fin (mx + 2) → ℝ)
    (y : Fin (my + 2) → ℝ) :
    varGridWeight2D x y =
      Matrix.diagonal (fun p : Fin mx × Fin my ↦ varGridWeight x p.1 * varGridWeight y p.2) := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp only [varGridWeight2D_def, Matrix.kronecker_apply, Matrix.diagonal_apply, Prod.mk.injEq]
  by_cases hac : a = c <;> by_cases hbd : b = d <;> simp [hac, hbd]

/-- **Weighted positive definiteness of the 2D variable-grid discrete Schrödinger operator**:
for `α > 0` and any nonnegative potential `V ≥ 0`,
`W_{2D} * (α • (-L_{2D}) + diag V)` is symmetric positive definite. -/
theorem posDef_varGridSchrodinger2D {mx my : ℕ} {x : Fin (mx + 2) → ℝ} {y : Fin (my + 2) → ℝ}
    (hx : StrictMono x) (hy : StrictMono y) {α : ℝ} (hα : 0 < α)
    {V : Fin mx × Fin my → ℝ} (hV : ∀ p, 0 ≤ V p) :
    (varGridWeight2D x y *
      (α • (-varGridLaplacian2D x y) + Matrix.diagonal V)).PosDef := by
  have hL : -varGridWeight2D x y * varGridLaplacian2D x y =
      varGridStiffnessMatrix x ⊗ₖ Matrix.diagonal (varGridWeight y) +
        Matrix.diagonal (varGridWeight x) ⊗ₖ varGridStiffnessMatrix y := by
    have hnk : ∀ (A : Matrix (Fin mx) (Fin mx) ℝ) (B : Matrix (Fin my) (Fin my) ℝ),
        -(A ⊗ₖ B) = (-A) ⊗ₖ B := fun A B ↦ by ext ⟨a, b⟩ ⟨c, d⟩; simp
    have hkn : ∀ (A : Matrix (Fin mx) (Fin mx) ℝ) (B : Matrix (Fin my) (Fin my) ℝ),
        -(A ⊗ₖ B) = A ⊗ₖ (-B) := fun A B ↦ by ext ⟨a, b⟩ ⟨c, d⟩; simp
    rw [varGridWeight2D_def, varGridLaplacian2D_def, Matrix.kroneckerSum_def, Matrix.neg_mul,
      Matrix.mul_add, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      Matrix.mul_one, Matrix.mul_one, _root_.neg_add, hnk, hkn, varGridStiffnessMatrix_def,
      varGridStiffnessMatrix_def, Matrix.neg_mul, Matrix.neg_mul]
  have hLpd : (-varGridWeight2D x y * varGridLaplacian2D x y).PosDef := by
    rw [hL]
    exact (posDef_kronecker_diagonal (posDef_varGridStiffnessMatrix hx) (varGridWeight_pos hy)).add
      (posDef_diagonal_kronecker (varGridWeight_pos hx) (posDef_varGridStiffnessMatrix hy))
  have hVpsd : (varGridWeight2D x y * Matrix.diagonal V).PosSemidef := by
    rw [varGridWeight2D_eq_diagonal, Matrix.diagonal_mul_diagonal]
    exact Matrix.PosSemidef.diagonal fun p ↦
      mul_nonneg (mul_nonneg (varGridWeight_pos hx p.1).le (varGridWeight_pos hy p.2).le) (hV p)
  have hsplit : varGridWeight2D x y * (α • (-varGridLaplacian2D x y) + Matrix.diagonal V) =
      α • (-varGridWeight2D x y * varGridLaplacian2D x y) +
        varGridWeight2D x y * Matrix.diagonal V := by
    rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_neg, Matrix.neg_mul]
  rw [hsplit]
  exact (hLpd.smul hα).add_posSemidef hVpsd

/-- Every real eigenvalue `E` of the 2D variable-grid discrete Schrödinger operator
`α • (-varGridLaplacian2D x y) + diag V` (`α > 0`, `V ≥ 0`) is strictly positive. -/
theorem eigenvalue_pos_of_varGridSchrodinger2D {mx my : ℕ} {x : Fin (mx + 2) → ℝ}
    {y : Fin (my + 2) → ℝ} (hx : StrictMono x) (hy : StrictMono y) {α : ℝ} (hα : 0 < α)
    {V : Fin mx × Fin my → ℝ} (hV : ∀ p, 0 ≤ V p) {ψ : Fin mx × Fin my → ℝ} (hψ : ψ ≠ 0)
    {E : ℝ} (heig : (α • (-varGridLaplacian2D x y) + Matrix.diagonal V) *ᵥ ψ = E • ψ) :
    0 < E := by
  have hpd := posDef_varGridSchrodinger2D hx hy hα hV
  have hnum : 0 < ψ ⬝ᵥ
      ((varGridWeight2D x y * (α • (-varGridLaplacian2D x y) + Matrix.diagonal V)) *ᵥ ψ) := by
    simpa [star_trivial] using hpd.dotProduct_mulVec_pos hψ
  have hWpd : (varGridWeight2D x y).PosDef := by
    rw [varGridWeight2D_eq_diagonal]
    exact Matrix.PosDef.diagonal fun p ↦
      mul_pos (varGridWeight_pos hx p.1) (varGridWeight_pos hy p.2)
  have hden : 0 < ψ ⬝ᵥ (varGridWeight2D x y *ᵥ ψ) := by
    simpa [star_trivial] using hWpd.dotProduct_mulVec_pos hψ
  rw [← Matrix.mulVec_mulVec, heig, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul] at hnum
  exact pos_of_mul_pos_left hnum hden.le

end VariableGridMatrices

/-! ### 5. Non-Vacuity and Non-Symmetry Sharpness Witnesses -/

section Witnesses

/-- Non-uniform center weight witness: for `hL = 1, hR = 2`, the center first-derivative
weight `varDiff1Center 1 2 = 1 / 2 ≠ 0` (unlike uniform stencils where `B₁ = 0`). -/
theorem varDiff1Center_one_two_ne_zero : varDiff1Center 1 2 ≠ 0 := by
  norm_num [varDiff1Center]

/-- Non-uniform grid sharpness witness: on `x = ![0, 1, 3, 6]`, `varGridStiffnessMatrix x` is
symmetric positive definite, yet `-varGridDiff2Matrix x` is not Euclidean-symmetric
(`(-D₂) 0 1 = -1/3 ≠ -1/5 = (-D₂) 1 0`). -/
theorem not_isSymm_neg_varGridDiff2Matrix_fin4 :
    let x : Fin 4 → ℝ := ![0, 1, 3, 6]
    StrictMono x ∧ (varGridStiffnessMatrix x).PosDef ∧ ¬ (-varGridDiff2Matrix x).IsSymm := by
  let x : Fin 4 → ℝ := ![0, 1, 3, 6]
  have hx : StrictMono x := by
    refine Fin.strictMono_iff_lt_succ.mpr fun i ↦ ?_
    fin_cases i <;> norm_num [x]
  have hnot : ¬ (-varGridDiff2Matrix x).IsSymm := by
    intro hsym
    have h01 := congrFun (congrFun hsym.eq 0) 1
    simp only [Matrix.transpose_apply, Matrix.neg_apply, varGridDiff2Matrix_apply,
      gridStepVec_def, varDiff2Right_def, varDiff2Left_def, x] at h01
    norm_num at h01
  exact ⟨hx, posDef_varGridStiffnessMatrix hx, hnot⟩

end Witnesses

end PaperLib.NumericalAnalysis
