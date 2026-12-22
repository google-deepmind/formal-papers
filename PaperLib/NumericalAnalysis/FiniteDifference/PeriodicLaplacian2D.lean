module

public import PaperLib.NumericalAnalysis.FiniteDifference.PeriodicLaplacian
public import Mathlib.LinearAlgebra.Matrix.Kronecker

import Mathlib.Algebra.Order.Star.Real

/-!
# Two-Dimensional Periodic Finite-Difference Operators and Kronecker Laplacian

This module develops two-dimensional periodic finite-difference operators on the discrete torus
`ZMod N × ZMod N` constructed via Kronecker products of the one-dimensional periodic forward
difference matrix `Matrix.periodicDiffMatrix N` and the identity matrix:

1. **Forward and backward 2D periodic finite-difference matrices** (uniform for all `N : ℕ`):
   `Matrix.periodicDiffX N = 1 ⊗ₖ D_N`, `Matrix.periodicDiffY N = D_N ⊗ₖ 1`,
   `Matrix.periodicBackwardDiffX N = 1 ⊗ₖ (-D_Nᵀ)`, and
   `Matrix.periodicBackwardDiffY N = (-D_Nᵀ) ⊗ₖ 1`, together with their entrywise formulas,
   matrix-vector stencil actions, transpose relations, and pairwise commutativity.
2. **2D periodic discrete Laplacian on `ZMod N × ZMod N`** (`[NeZero N]`):
   `Matrix.periodicLaplacian2D N = D_xᵀ * D_x + D_yᵀ * D_y`, its Kronecker-sum representation
   `1 ⊗ₖ L_N + L_N ⊗ₖ 1`, negative backward-forward factorization `-(D_x⁻ D_x⁺ + D_y⁻ D_y⁺)`,
   five-point stencil, symmetry, positive semidefiniteness, discrete Dirichlet energy identity,
   conservation law, exact constant kernel, and positive definiteness and coercivity of the
   implicit shifted operator `1 + α • L_{2D}` for `0 ≤ α`.
3. **Energy and spectral upper bounds**:
   the sharp discrete gradient bounds `∑ p, (D *ᵥ u) p ^ 2 ≤ 4 * ∑ p, u p ^ 2` for all four
   2D difference operators, the Laplacian quadratic-form bound `u ⬝ᵥ (L_{2D} *ᵥ u) ≤ 8 * (u ⬝ᵥ u)`,
   and the 2D Fourier eigenvalues `Matrix.periodicLaplacian2DEig N k = λ_{k₁}(L_N) + λ_{k₂}(L_N)`
   with sharp bounds `0 ≤ λ_k(L_{2D}) ≤ 8` and zero-mode characterization `λ_k(L_{2D}) = 0 ↔ k = 0`.
4. **Non-vacuity and sharpness witnesses** on `ZMod 2 × ZMod 2`:
   singularity and non-positive-definiteness of `L_{2D}`, positive definiteness of
   `1 + (1 / 4) • L_{2D}`, singularity and sign-sharpness failure of the wrong-sign operator
   `1 + (1 / 4) • (D_x⁻ D_x⁺ + D_y⁻ D_y⁺)`, and attainment of the spectral upper bound `8`.

## Main declarations

* `Matrix.periodicDiffX`, `Matrix.periodicDiffY`, `Matrix.periodicBackwardDiffX`,
  `Matrix.periodicBackwardDiffY`, `Matrix.periodicDiffX_mulVec`, `Matrix.periodicDiffY_mulVec`,
  `Matrix.periodicBackwardDiffX_mulVec`, `Matrix.periodicBackwardDiffY_mulVec`,
  `Matrix.periodicBackwardDiffX_eq_neg_transpose`, `Matrix.periodicBackwardDiffY_eq_neg_transpose`,
  `Matrix.periodicDiffX_mul_periodicDiffY_comm`,
  `Matrix.periodicBackwardDiffX_mul_periodicBackwardDiffY_comm`,
  `Matrix.periodicDiffX_mul_periodicBackwardDiffY_comm`,
  `Matrix.periodicBackwardDiffX_mul_periodicDiffY_comm`,
  `Matrix.periodicDiffX_mul_periodicBackwardDiffX_comm`,
  `Matrix.periodicDiffY_mul_periodicBackwardDiffY_comm`.
* `Matrix.periodicLaplacian2D`, `Matrix.periodicLaplacian2D_eq_kroneckerSum`,
  `Matrix.periodicLaplacian2D_eq_neg_backward_forward`, `Matrix.periodicLaplacian2D_apply`,
  `Matrix.periodicLaplacian2D_mulVec`, `Matrix.isSymm_periodicLaplacian2D`,
  `Matrix.posSemidef_periodicLaplacian2D`, `Matrix.dotProduct_periodicLaplacian2D_mulVec`,
  `Matrix.sum_periodicLaplacian2D_mulVec`, `Matrix.periodicLaplacian2D_mulVec_const`,
  `Matrix.periodicLaplacian2D_mulVec_eq_zero_iff`,
  `Matrix.posDef_one_add_smul_periodicLaplacian2D`,
  `Matrix.posDef_one_sub_smul_backward_forward`,
  `Matrix.dotProduct_one_add_smul_periodicLaplacian2D_ge`.
* `Matrix.sum_sq_periodicDiffX_mulVec_le`, `Matrix.sum_sq_periodicDiffY_mulVec_le`,
  `Matrix.sum_sq_periodicBackwardDiffX_mulVec_le`, `Matrix.sum_sq_periodicBackwardDiffY_mulVec_le`,
  `Matrix.dotProduct_periodicLaplacian2D_mulVec_le`, `Matrix.periodicLaplacian2DEig`,
  `Matrix.periodicLaplacian2DEig_zero`, `Matrix.periodicLaplacian2DEig_nonneg`,
  `Matrix.periodicLaplacian2DEig_le_eight`, `Matrix.periodicLaplacian2DEig_pos`,
  `Matrix.periodicLaplacian2DEig_eq_zero_iff`.
* `Matrix.not_posDef_periodicLaplacian2D_two`,
  `Matrix.posDef_one_add_quarter_periodicLaplacian2D_two`,
  `Matrix.not_posDef_one_add_quarter_wrong_sign_two`,
  `Matrix.periodicLaplacian2DEig_two_one_one`.

## References

* Lili Ju, Xiao Li, Zhonghua Qiao, *Stabilized Exponential-SAV Schemes Preserving Energy
  Dissipation Law and Maximum Bound Principle for The Allen–Cahn Type Equations*,
  arXiv:2203.06829 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped BigOperators Kronecker

namespace Matrix

/-! ### 1. Forward and Backward 2D Periodic Finite-Difference Matrices -/

section PeriodicDiff2D

/-- The 2D periodic forward finite-difference matrix in the second (`x`) coordinate on
`ZMod N × ZMod N`, defined as `1 ⊗ₖ periodicDiffMatrix N` uniformly for all `N : ℕ`. -/
def periodicDiffX (N : ℕ) : Matrix (ZMod N × ZMod N) (ZMod N × ZMod N) ℝ :=
  (1 : Matrix (ZMod N) (ZMod N) ℝ) ⊗ₖ periodicDiffMatrix N

/-- Definitional expansion of `Matrix.periodicDiffX`. -/
theorem periodicDiffX_def (N : ℕ) :
    periodicDiffX N = (1 : Matrix (ZMod N) (ZMod N) ℝ) ⊗ₖ periodicDiffMatrix N := by rfl

/-- Entrywise formula for `Matrix.periodicDiffX N`. -/
@[simp, grind =]
theorem periodicDiffX_apply (N : ℕ) (p q : ZMod N × ZMod N) :
    periodicDiffX N p q =
      if p.1 = q.1 then
        (if q.2 = p.2 + 1 then (1 : ℝ) else 0) - (if q.2 = p.2 then 1 else 0)
      else 0 := by
  rw [periodicDiffX_def, kronecker_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul,
    periodicDiffMatrix_apply]

/-- The 2D periodic forward finite-difference matrix in the first (`y`) coordinate on
`ZMod N × ZMod N`, defined as `periodicDiffMatrix N ⊗ₖ 1` uniformly for all `N : ℕ`. -/
def periodicDiffY (N : ℕ) : Matrix (ZMod N × ZMod N) (ZMod N × ZMod N) ℝ :=
  periodicDiffMatrix N ⊗ₖ (1 : Matrix (ZMod N) (ZMod N) ℝ)

/-- Definitional expansion of `Matrix.periodicDiffY`. -/
theorem periodicDiffY_def (N : ℕ) :
    periodicDiffY N = periodicDiffMatrix N ⊗ₖ (1 : Matrix (ZMod N) (ZMod N) ℝ) := by rfl

/-- Entrywise formula for `Matrix.periodicDiffY N`. -/
@[simp, grind =]
theorem periodicDiffY_apply (N : ℕ) (p q : ZMod N × ZMod N) :
    periodicDiffY N p q =
      if p.2 = q.2 then
        (if q.1 = p.1 + 1 then (1 : ℝ) else 0) - (if q.1 = p.1 then 1 else 0)
      else 0 := by
  rw [periodicDiffY_def, kronecker_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero,
    periodicDiffMatrix_apply]

/-- The 2D periodic backward finite-difference matrix in the second (`x`) coordinate on
`ZMod N × ZMod N`, defined as `1 ⊗ₖ (-(periodicDiffMatrix N)ᵀ)` uniformly for all `N : ℕ`. -/
def periodicBackwardDiffX (N : ℕ) : Matrix (ZMod N × ZMod N) (ZMod N × ZMod N) ℝ :=
  (1 : Matrix (ZMod N) (ZMod N) ℝ) ⊗ₖ (-(periodicDiffMatrix N)ᵀ)

/-- Definitional expansion of `Matrix.periodicBackwardDiffX`. -/
theorem periodicBackwardDiffX_def (N : ℕ) :
    periodicBackwardDiffX N =
      (1 : Matrix (ZMod N) (ZMod N) ℝ) ⊗ₖ (-(periodicDiffMatrix N)ᵀ) := by rfl

/-- Entrywise formula for `Matrix.periodicBackwardDiffX N`. -/
@[simp, grind =]
theorem periodicBackwardDiffX_apply (N : ℕ) (p q : ZMod N × ZMod N) :
    periodicBackwardDiffX N p q =
      if p.1 = q.1 then
        (if q.2 = p.2 then (1 : ℝ) else 0) - (if q.2 = p.2 - 1 then 1 else 0)
      else 0 := by
  rw [periodicBackwardDiffX_def, kronecker_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul,
    Matrix.neg_apply, transpose_apply, periodicDiffMatrix_apply, neg_sub]
  have h1 : (p.2 = q.2) ↔ (q.2 = p.2) := eq_comm
  have h2 : (p.2 = q.2 + 1) ↔ (q.2 = p.2 - 1) :=
    ⟨fun h ↦ by rw [h, add_sub_cancel_right], fun h ↦ by rw [h, sub_add_cancel]⟩
  simp only [h1, h2]

/-- The 2D periodic backward finite-difference matrix in the first (`y`) coordinate on
`ZMod N × ZMod N`, defined as `(-(periodicDiffMatrix N)ᵀ) ⊗ₖ 1` uniformly for all `N : ℕ`. -/
def periodicBackwardDiffY (N : ℕ) : Matrix (ZMod N × ZMod N) (ZMod N × ZMod N) ℝ :=
  (-(periodicDiffMatrix N)ᵀ) ⊗ₖ (1 : Matrix (ZMod N) (ZMod N) ℝ)

/-- Definitional expansion of `Matrix.periodicBackwardDiffY`. -/
theorem periodicBackwardDiffY_def (N : ℕ) :
    periodicBackwardDiffY N =
      (-(periodicDiffMatrix N)ᵀ) ⊗ₖ (1 : Matrix (ZMod N) (ZMod N) ℝ) := by rfl

/-- Entrywise formula for `Matrix.periodicBackwardDiffY N`. -/
@[simp, grind =]
theorem periodicBackwardDiffY_apply (N : ℕ) (p q : ZMod N × ZMod N) :
    periodicBackwardDiffY N p q =
      if p.2 = q.2 then
        (if q.1 = p.1 then (1 : ℝ) else 0) - (if q.1 = p.1 - 1 then 1 else 0)
      else 0 := by
  rw [periodicBackwardDiffY_def, kronecker_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero,
    Matrix.neg_apply, transpose_apply, periodicDiffMatrix_apply, neg_sub]
  have h1 : (p.1 = q.1) ↔ (q.1 = p.1) := eq_comm
  have h2 : (p.1 = q.1 + 1) ↔ (q.1 = p.1 - 1) :=
    ⟨fun h ↦ by rw [h, add_sub_cancel_right], fun h ↦ by rw [h, sub_add_cancel]⟩
  simp only [h1, h2]

/-- Negative-transpose identity for `Matrix.periodicBackwardDiffX`:
`periodicBackwardDiffX N = -(periodicDiffX N)ᵀ`. -/
theorem periodicBackwardDiffX_eq_neg_transpose (N : ℕ) :
    periodicBackwardDiffX N = -(periodicDiffX N)ᵀ := by
  ext p q
  rw [periodicBackwardDiffX_def, Matrix.neg_apply, transpose_apply, periodicDiffX_def,
    kronecker_apply, kronecker_apply, Matrix.neg_apply, transpose_apply, Matrix.one_apply,
    Matrix.one_apply]
  by_cases h1 : p.1 = q.1
  · simp [h1]
  · have h1' : q.1 ≠ p.1 := Ne.symm h1
    simp [h1, h1']

/-- Negative-transpose identity for `Matrix.periodicBackwardDiffY`:
`periodicBackwardDiffY N = -(periodicDiffY N)ᵀ`. -/
theorem periodicBackwardDiffY_eq_neg_transpose (N : ℕ) :
    periodicBackwardDiffY N = -(periodicDiffY N)ᵀ := by
  ext p q
  rw [periodicBackwardDiffY_def, Matrix.neg_apply, transpose_apply, periodicDiffY_def,
    kronecker_apply, kronecker_apply, Matrix.neg_apply, transpose_apply, Matrix.one_apply,
    Matrix.one_apply]
  by_cases h2 : p.2 = q.2
  · simp [h2]
  · have h2' : q.2 ≠ p.2 := Ne.symm h2
    simp [h2, h2']

/-- Matrix-vector action of `Matrix.periodicDiffX N`:
`(periodicDiffX N *ᵥ u) (i, j) = u (i, j + 1) - u (i, j)`. -/
theorem periodicDiffX_mulVec (N : ℕ) [NeZero N] (u : ZMod N × ZMod N → ℝ) (i j : ZMod N) :
    (periodicDiffX N *ᵥ u) (i, j) = u (i, j + 1) - u (i, j) := by
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, periodicDiffX_apply, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, sub_mul, Finset.sum_sub_distrib,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq']

/-- Matrix-vector action of `Matrix.periodicDiffY N`:
`(periodicDiffY N *ᵥ u) (i, j) = u (i + 1, j) - u (i, j)`. -/
theorem periodicDiffY_mulVec (N : ℕ) [NeZero N] (u : ZMod N × ZMod N → ℝ) (i j : ZMod N) :
    (periodicDiffY N *ᵥ u) (i, j) = u (i + 1, j) - u (i, j) := by
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, periodicDiffY_apply, ite_mul, zero_mul,
    sub_mul, one_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.sum_ite_eq]

/-- Matrix-vector action of `Matrix.periodicBackwardDiffX N`:
`(periodicBackwardDiffX N *ᵥ u) (i, j) = u (i, j) - u (i, j - 1)`. -/
theorem periodicBackwardDiffX_mulVec (N : ℕ) [NeZero N] (u : ZMod N × ZMod N → ℝ) (i j : ZMod N) :
    (periodicBackwardDiffX N *ᵥ u) (i, j) = u (i, j) - u (i, j - 1) := by
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, periodicBackwardDiffX_apply, ite_mul,
    zero_mul]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, sub_mul, Finset.sum_sub_distrib,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq']

/-- Matrix-vector action of `Matrix.periodicBackwardDiffY N`:
`(periodicBackwardDiffY N *ᵥ u) (i, j) = u (i, j) - u (i - 1, j)`. -/
theorem periodicBackwardDiffY_mulVec (N : ℕ) [NeZero N] (u : ZMod N × ZMod N → ℝ) (i j : ZMod N) :
    (periodicBackwardDiffY N *ᵥ u) (i, j) = u (i, j) - u (i - 1, j) := by
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, periodicBackwardDiffY_apply, ite_mul,
    zero_mul, sub_mul, one_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, Finset.sum_ite_eq]

/-- Commutativity of the 2D forward difference operators in `x` and `y`. -/
theorem periodicDiffX_mul_periodicDiffY_comm (N : ℕ) [NeZero N] :
    periodicDiffX N * periodicDiffY N = periodicDiffY N * periodicDiffX N := by
  rw [periodicDiffX_def, periodicDiffY_def, ← mul_kronecker_mul, ← mul_kronecker_mul,
    Matrix.one_mul, Matrix.mul_one]

/-- Commutativity of the 2D backward difference operators in `x` and `y`. -/
theorem periodicBackwardDiffX_mul_periodicBackwardDiffY_comm (N : ℕ) [NeZero N] :
    periodicBackwardDiffX N * periodicBackwardDiffY N =
      periodicBackwardDiffY N * periodicBackwardDiffX N := by
  rw [periodicBackwardDiffX_def, periodicBackwardDiffY_def, ← mul_kronecker_mul,
    ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

/-- Commutativity of `Matrix.periodicDiffX N` and `Matrix.periodicBackwardDiffY N`. -/
theorem periodicDiffX_mul_periodicBackwardDiffY_comm (N : ℕ) [NeZero N] :
    periodicDiffX N * periodicBackwardDiffY N = periodicBackwardDiffY N * periodicDiffX N := by
  rw [periodicDiffX_def, periodicBackwardDiffY_def, ← mul_kronecker_mul, ← mul_kronecker_mul,
    Matrix.one_mul, Matrix.mul_one, Matrix.mul_one, Matrix.one_mul]

/-- Commutativity of `Matrix.periodicBackwardDiffX N` and `Matrix.periodicDiffY N`. -/
theorem periodicBackwardDiffX_mul_periodicDiffY_comm (N : ℕ) [NeZero N] :
    periodicBackwardDiffX N * periodicDiffY N = periodicDiffY N * periodicBackwardDiffX N := by
  rw [periodicBackwardDiffX_def, periodicDiffY_def, ← mul_kronecker_mul, ← mul_kronecker_mul,
    Matrix.one_mul, Matrix.mul_one, Matrix.mul_one, Matrix.one_mul]

/-- Commutativity of the 2D forward and backward difference operators in the `x` coordinate. -/
theorem periodicDiffX_mul_periodicBackwardDiffX_comm (N : ℕ) [NeZero N] :
    periodicDiffX N * periodicBackwardDiffX N = periodicBackwardDiffX N * periodicDiffX N := by
  refine Matrix.ext fun p q ↦ ?_
  have h := congrFun (show (periodicDiffX N * periodicBackwardDiffX N) *ᵥ Pi.single q (1 : ℝ) =
      (periodicBackwardDiffX N * periodicDiffX N) *ᵥ Pi.single q (1 : ℝ) by
    ext ⟨i, j⟩
    rw [← mulVec_mulVec, ← mulVec_mulVec, periodicDiffX_mulVec, periodicBackwardDiffX_mulVec,
      periodicBackwardDiffX_mulVec, periodicBackwardDiffX_mulVec, periodicDiffX_mulVec,
      periodicDiffX_mulVec, add_sub_cancel_right, sub_add_cancel]) p
  simpa only [mulVec_single_one, col_apply] using h

/-- Commutativity of the 2D forward and backward difference operators in the `y` coordinate. -/
theorem periodicDiffY_mul_periodicBackwardDiffY_comm (N : ℕ) [NeZero N] :
    periodicDiffY N * periodicBackwardDiffY N = periodicBackwardDiffY N * periodicDiffY N := by
  refine Matrix.ext fun p q ↦ ?_
  have h := congrFun (show (periodicDiffY N * periodicBackwardDiffY N) *ᵥ Pi.single q (1 : ℝ) =
      (periodicBackwardDiffY N * periodicDiffY N) *ᵥ Pi.single q (1 : ℝ) by
    ext ⟨i, j⟩
    rw [← mulVec_mulVec, ← mulVec_mulVec, periodicDiffY_mulVec, periodicBackwardDiffY_mulVec,
      periodicBackwardDiffY_mulVec, periodicBackwardDiffY_mulVec, periodicDiffY_mulVec,
      periodicDiffY_mulVec, add_sub_cancel_right, sub_add_cancel]) p
  simpa only [mulVec_single_one, col_apply] using h

end PeriodicDiff2D

/-! ### 2. Two-Dimensional Periodic Discrete Laplacian on `ZMod N × ZMod N` -/

section PeriodicLaplacian2D

/-- The 2D periodic discrete Laplacian on `ZMod N × ZMod N`, factored as
`(periodicDiffX N)ᵀ * periodicDiffX N + (periodicDiffY N)ᵀ * periodicDiffY N`. -/
def periodicLaplacian2D (N : ℕ) [NeZero N] : Matrix (ZMod N × ZMod N) (ZMod N × ZMod N) ℝ :=
  (periodicDiffX N)ᵀ * periodicDiffX N + (periodicDiffY N)ᵀ * periodicDiffY N

/-- Definitional expansion of `Matrix.periodicLaplacian2D`. -/
theorem periodicLaplacian2D_def (N : ℕ) [NeZero N] :
    periodicLaplacian2D N =
      (periodicDiffX N)ᵀ * periodicDiffX N + (periodicDiffY N)ᵀ * periodicDiffY N := by rfl

/-- Kronecker-sum representation of `Matrix.periodicLaplacian2D N`:
`L_{2D} = 1 ⊗ₖ L_N + L_N ⊗ₖ 1`. -/
theorem periodicLaplacian2D_eq_kroneckerSum (N : ℕ) [NeZero N] :
    periodicLaplacian2D N =
      (1 : Matrix (ZMod N) (ZMod N) ℝ) ⊗ₖ periodicLaplacian N +
        periodicLaplacian N ⊗ₖ (1 : Matrix (ZMod N) (ZMod N) ℝ) := by
  have htx : (periodicDiffX N)ᵀ = (1 : Matrix (ZMod N) (ZMod N) ℝ) ⊗ₖ (periodicDiffMatrix N)ᵀ := by
    rw [periodicDiffX_def, ← kroneckerMap_transpose, transpose_one]
  have hty : (periodicDiffY N)ᵀ = (periodicDiffMatrix N)ᵀ ⊗ₖ (1 : Matrix (ZMod N) (ZMod N) ℝ) := by
    rw [periodicDiffY_def, ← kroneckerMap_transpose, transpose_one]
  rw [periodicLaplacian2D_def, htx, hty, periodicDiffX_def, periodicDiffY_def,
    ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, periodicLaplacian_def]

/-- Negative backward-forward factorization of `Matrix.periodicLaplacian2D N`:
`L_{2D} = -(D_x⁻ * D_x⁺ + D_y⁻ * D_y⁺)`. -/
theorem periodicLaplacian2D_eq_neg_backward_forward (N : ℕ) [NeZero N] :
    periodicLaplacian2D N =
      -(periodicBackwardDiffX N * periodicDiffX N +
        periodicBackwardDiffY N * periodicDiffY N) := by
  rw [periodicBackwardDiffX_eq_neg_transpose, periodicBackwardDiffY_eq_neg_transpose,
    Matrix.neg_mul, Matrix.neg_mul, ← neg_add, neg_neg, periodicLaplacian2D_def]

/-- Uniform entrywise formula for `Matrix.periodicLaplacian2D N`, valid for all `[NeZero N]`. -/
@[simp, grind =]
theorem periodicLaplacian2D_apply (N : ℕ) [NeZero N] (p q : ZMod N × ZMod N) :
    periodicLaplacian2D N p q =
      (if p.1 = q.1 then
        (if q.2 = p.2 then (2 : ℝ) else 0) - (if q.2 = p.2 + 1 then 1 else 0) -
          (if q.2 = p.2 - 1 then 1 else 0)
      else 0) +
      (if p.2 = q.2 then
        (if q.1 = p.1 then (2 : ℝ) else 0) - (if q.1 = p.1 + 1 then 1 else 0) -
          (if q.1 = p.1 - 1 then 1 else 0)
      else 0) := by
  rw [periodicLaplacian2D_eq_kroneckerSum, Matrix.add_apply, kronecker_apply, kronecker_apply,
    Matrix.one_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
    periodicLaplacian_apply, periodicLaplacian_apply]

/-- Five-point stencil of `Matrix.periodicLaplacian2D N`:
`(L_{2D} *ᵥ u) (i, j) = 4 u(i, j) - u(i, j + 1) - u(i, j - 1) - u(i + 1, j) - u(i - 1, j)`. -/
theorem periodicLaplacian2D_mulVec (N : ℕ) [NeZero N] (u : ZMod N × ZMod N → ℝ) (i j : ZMod N) :
    (periodicLaplacian2D N *ᵥ u) (i, j) =
      4 * u (i, j) - u (i, j + 1) - u (i, j - 1) - u (i + 1, j) - u (i - 1, j) := by
  rw [periodicLaplacian2D_eq_neg_backward_forward, neg_mulVec, Pi.neg_apply, add_mulVec,
    Pi.add_apply, ← mulVec_mulVec, ← mulVec_mulVec, periodicBackwardDiffX_mulVec,
    periodicBackwardDiffY_mulVec, periodicDiffX_mulVec, periodicDiffX_mulVec,
    periodicDiffY_mulVec, periodicDiffY_mulVec, sub_add_cancel, sub_add_cancel]
  ring

/-- `Matrix.periodicLaplacian2D N` is symmetric. -/
theorem isSymm_periodicLaplacian2D (N : ℕ) [NeZero N] : (periodicLaplacian2D N).IsSymm := by
  rw [IsSymm, periodicLaplacian2D_def, transpose_add, transpose_mul, transpose_mul,
    transpose_transpose, transpose_transpose]

/-- `Matrix.periodicLaplacian2D N` is positive semidefinite. -/
theorem posSemidef_periodicLaplacian2D (N : ℕ) [NeZero N] : (periodicLaplacian2D N).PosSemidef := by
  rw [periodicLaplacian2D_def]
  have hx : ((periodicDiffX N)ᵀ * periodicDiffX N).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      posSemidef_conjTranspose_mul_self (periodicDiffX N)
  have hy : ((periodicDiffY N)ᵀ * periodicDiffY N).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      posSemidef_conjTranspose_mul_self (periodicDiffY N)
  exact hx.add hy

/-- Discrete 2D Dirichlet energy identity:
`u ⬝ᵥ (L_{2D} *ᵥ u) = ∑ p, ((D_x *ᵥ u) p ^ 2 + (D_y *ᵥ u) p ^ 2)`. -/
theorem dotProduct_periodicLaplacian2D_mulVec (N : ℕ) [NeZero N] (u : ZMod N × ZMod N → ℝ) :
    dotProduct u (periodicLaplacian2D N *ᵥ u) =
      ∑ p : ZMod N × ZMod N, ((periodicDiffX N *ᵥ u) p ^ 2 + (periodicDiffY N *ᵥ u) p ^ 2) := by
  have hx : dotProduct u ((periodicDiffX N)ᵀ *ᵥ (periodicDiffX N *ᵥ u)) =
      dotProduct (periodicDiffX N *ᵥ u) (periodicDiffX N *ᵥ u) := by
    rw [dotProduct_mulVec, vecMul_transpose]
  have hy : dotProduct u ((periodicDiffY N)ᵀ *ᵥ (periodicDiffY N *ᵥ u)) =
      dotProduct (periodicDiffY N *ᵥ u) (periodicDiffY N *ᵥ u) := by
    rw [dotProduct_mulVec, vecMul_transpose]
  rw [periodicLaplacian2D_def, add_mulVec, dotProduct_add, ← mulVec_mulVec, ← mulVec_mulVec,
    hx, hy, Finset.sum_add_distrib]
  simp only [dotProduct, sq]

/-- Discrete 2D conservation law: the entries of `periodicLaplacian2D N *ᵥ u` sum to `0`. -/
theorem sum_periodicLaplacian2D_mulVec (N : ℕ) [NeZero N] (u : ZMod N × ZMod N → ℝ) :
    ∑ p : ZMod N × ZMod N, (periodicLaplacian2D N *ᵥ u) p = 0 := by
  rw [Fintype.sum_prod_type]
  simp_rw [periodicLaplacian2D_mulVec, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have h1 : ∀ i : ZMod N, ∑ j : ZMod N, u (i, j + 1) = ∑ j : ZMod N, u (i, j) := fun i ↦
    Equiv.sum_comp (Equiv.addRight (1 : ZMod N)) (fun j ↦ u (i, j))
  have h2 : ∀ i : ZMod N, ∑ j : ZMod N, u (i, j - 1) = ∑ j : ZMod N, u (i, j) := fun i ↦
    Equiv.sum_comp (Equiv.subRight (1 : ZMod N)) (fun j ↦ u (i, j))
  have h3 : ∑ i : ZMod N, ∑ j : ZMod N, u (i + 1, j) = ∑ i : ZMod N, ∑ j : ZMod N, u (i, j) :=
    Equiv.sum_comp (Equiv.addRight (1 : ZMod N)) (fun i ↦ ∑ j : ZMod N, u (i, j))
  have h4 : ∑ i : ZMod N, ∑ j : ZMod N, u (i - 1, j) = ∑ i : ZMod N, ∑ j : ZMod N, u (i, j) :=
    Equiv.sum_comp (Equiv.subRight (1 : ZMod N)) (fun i ↦ ∑ j : ZMod N, u (i, j))
  simp_rw [h1, h2]
  rw [h3, h4]
  ring

/-- Constant grid functions lie in the kernel of `Matrix.periodicLaplacian2D N`. -/
@[simp]
theorem periodicLaplacian2D_mulVec_const (N : ℕ) [NeZero N] (c : ℝ) :
    periodicLaplacian2D N *ᵥ (fun _ ↦ c) = 0 := by
  ext ⟨i, j⟩
  rw [periodicLaplacian2D_mulVec, Pi.zero_apply]
  ring

private lemma eq_of_forall_step_add_one {N : ℕ} [NeZero N] {f : ZMod N → ℝ}
    (hstep : ∀ i : ZMod N, f (i + 1) = f i) (i j : ZMod N) : f i = f j := by
  have hnat : ∀ n : ℕ, f (i + (n : ZMod N)) = f i := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih => push_cast; rw [← add_assoc, hstep, ih]
  have hj : i + ((j - i).val : ZMod N) = j := by rw [ZMod.natCast_zmod_val, add_sub_cancel]
  rw [← hj, hnat]

/-- Exact kernel characterization of `Matrix.periodicLaplacian2D N`:
`L_{2D} *ᵥ u = 0` if and only if `u` is constant on `ZMod N × ZMod N`. -/
theorem periodicLaplacian2D_mulVec_eq_zero_iff (N : ℕ) [NeZero N] (u : ZMod N × ZMod N → ℝ) :
    periodicLaplacian2D N *ᵥ u = 0 ↔ ∀ p q : ZMod N × ZMod N, u p = u q := by
  constructor
  · intro h0
    have henergy :
        ∑ p : ZMod N × ZMod N, ((periodicDiffX N *ᵥ u) p ^ 2 + (periodicDiffY N *ᵥ u) p ^ 2) =
          0 := by
      rw [← dotProduct_periodicLaplacian2D_mulVec, h0, dotProduct_zero]
    have hterm : ∀ p : ZMod N × ZMod N,
        (periodicDiffX N *ᵥ u) p ^ 2 + (periodicDiffY N *ᵥ u) p ^ 2 = 0 := fun p ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)).mp
        henergy p (Finset.mem_univ p)
    have hstepX : ∀ i j : ZMod N, u (i, j + 1) = u (i, j) := fun i j ↦ by
      have hsq : (periodicDiffX N *ᵥ u) (i, j) ^ 2 = 0 := by
        nlinarith [hterm (i, j), sq_nonneg ((periodicDiffY N *ᵥ u) (i, j))]
      rw [periodicDiffX_mulVec] at hsq
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    have hstepY : ∀ i j : ZMod N, u (i + 1, j) = u (i, j) := fun i j ↦ by
      have hsq : (periodicDiffY N *ᵥ u) (i, j) ^ 2 = 0 := by
        nlinarith [hterm (i, j), sq_nonneg ((periodicDiffX N *ᵥ u) (i, j))]
      rw [periodicDiffY_mulVec] at hsq
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    intro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
    exact (eq_of_forall_step_add_one (f := fun j ↦ u (i₁, j)) (hstepX i₁) j₁ j₂).trans
      (eq_of_forall_step_add_one (f := fun i ↦ u (i, j₂)) (fun i ↦ hstepY i j₂) i₁ i₂)
  · intro hconst
    ext ⟨i, j⟩
    rw [periodicLaplacian2D_mulVec, Pi.zero_apply, hconst (i, j + 1) (i, j),
      hconst (i, j - 1) (i, j), hconst (i + 1, j) (i, j), hconst (i - 1, j) (i, j)]
    ring

/-- For every `α ≥ 0`, the shifted 2D periodic Laplacian `1 + α • periodicLaplacian2D N` is
symmetric positive definite. -/
theorem posDef_one_add_smul_periodicLaplacian2D (N : ℕ) [NeZero N] {α : ℝ} (hα : 0 ≤ α) :
    (1 + α • periodicLaplacian2D N).PosDef :=
  PosDef.one.add_posSemidef ((posSemidef_periodicLaplacian2D N).smul hα)

/-- For every `α ≥ 0`, the implicit backward-forward operator
`1 - α • (periodicBackwardDiffX N * periodicDiffX N + periodicBackwardDiffY N * periodicDiffY N)`
is symmetric positive definite. -/
theorem posDef_one_sub_smul_backward_forward (N : ℕ) [NeZero N] {α : ℝ} (hα : 0 ≤ α) :
    (1 - α • (periodicBackwardDiffX N * periodicDiffX N +
      periodicBackwardDiffY N * periodicDiffY N)).PosDef := by
  have heq :
      (1 : Matrix (ZMod N × ZMod N) (ZMod N × ZMod N) ℝ) -
        α • (periodicBackwardDiffX N * periodicDiffX N +
          periodicBackwardDiffY N * periodicDiffY N) =
        1 + α • periodicLaplacian2D N := by
    rw [periodicLaplacian2D_eq_neg_backward_forward, smul_neg, sub_eq_add_neg]
  rw [heq]
  exact posDef_one_add_smul_periodicLaplacian2D N hα

/-- Coercivity of the shifted 2D periodic Laplacian: for `α ≥ 0`,
`u ⬝ᵥ u ≤ u ⬝ᵥ ((1 + α • periodicLaplacian2D N) *ᵥ u)`. -/
theorem dotProduct_one_add_smul_periodicLaplacian2D_ge (N : ℕ) [NeZero N] {α : ℝ} (hα : 0 ≤ α)
    (u : ZMod N × ZMod N → ℝ) :
    dotProduct u u ≤ dotProduct u ((1 + α • periodicLaplacian2D N) *ᵥ u) := by
  rw [add_mulVec, one_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
  have hnn : 0 ≤ dotProduct u (periodicLaplacian2D N *ᵥ u) := by
    simpa only [star_trivial] using (posSemidef_periodicLaplacian2D N).dotProduct_mulVec_nonneg u
  linarith [mul_nonneg hα hnn]

end PeriodicLaplacian2D

/-! ### 3. Energy and Spectral Upper Bounds -/

section EnergyAndSpectrum2D

private lemma sum_sq_sub_equiv_le {α : Type*} [Fintype α] (e : Equiv.Perm α) (u : α → ℝ) :
    ∑ p : α, (u (e p) - u p) ^ 2 ≤ 4 * ∑ p : α, u p ^ 2 := by
  have hpt : ∀ p : α, (u (e p) - u p) ^ 2 ≤ 2 * u (e p) ^ 2 + 2 * u p ^ 2 := fun p ↦ by
    nlinarith [sq_nonneg (u (e p) + u p)]
  calc ∑ p : α, (u (e p) - u p) ^ 2
      ≤ ∑ p : α, (2 * u (e p) ^ 2 + 2 * u p ^ 2) := Finset.sum_le_sum fun p _ ↦ hpt p
    _ = 2 * (∑ p : α, u (e p) ^ 2) + 2 * (∑ p : α, u p ^ 2) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ = 4 * ∑ p : α, u p ^ 2 := by
        rw [Equiv.sum_comp e (fun p ↦ u p ^ 2)]
        ring

/-- Sharp discrete `L²` energy bound for `Matrix.periodicDiffX N`:
`∑ p, (periodicDiffX N *ᵥ u) p ^ 2 ≤ 4 * ∑ p, u p ^ 2`. -/
theorem sum_sq_periodicDiffX_mulVec_le (N : ℕ) [NeZero N] (u : ZMod N × ZMod N → ℝ) :
    ∑ p : ZMod N × ZMod N, (periodicDiffX N *ᵥ u) p ^ 2 ≤
      4 * ∑ p : ZMod N × ZMod N, u p ^ 2 := by
  let e : Equiv.Perm (ZMod N × ZMod N) := Equiv.prodCongr (Equiv.refl _) (Equiv.addRight 1)
  have hcongr : ∀ p : ZMod N × ZMod N, (periodicDiffX N *ᵥ u) p ^ 2 = (u (e p) - u p) ^ 2 := by
    rintro ⟨i, j⟩
    rw [periodicDiffX_mulVec]
    rfl
  simp_rw [hcongr]
  exact sum_sq_sub_equiv_le e u

/-- Sharp discrete `L²` energy bound for `Matrix.periodicDiffY N`:
`∑ p, (periodicDiffY N *ᵥ u) p ^ 2 ≤ 4 * ∑ p, u p ^ 2`. -/
theorem sum_sq_periodicDiffY_mulVec_le (N : ℕ) [NeZero N] (u : ZMod N × ZMod N → ℝ) :
    ∑ p : ZMod N × ZMod N, (periodicDiffY N *ᵥ u) p ^ 2 ≤
      4 * ∑ p : ZMod N × ZMod N, u p ^ 2 := by
  let e : Equiv.Perm (ZMod N × ZMod N) := Equiv.prodCongr (Equiv.addRight 1) (Equiv.refl _)
  have hcongr : ∀ p : ZMod N × ZMod N, (periodicDiffY N *ᵥ u) p ^ 2 = (u (e p) - u p) ^ 2 := by
    rintro ⟨i, j⟩
    rw [periodicDiffY_mulVec]
    rfl
  simp_rw [hcongr]
  exact sum_sq_sub_equiv_le e u

/-- Sharp discrete `L²` energy bound for `Matrix.periodicBackwardDiffX N`:
`∑ p, (periodicBackwardDiffX N *ᵥ u) p ^ 2 ≤ 4 * ∑ p, u p ^ 2`. -/
theorem sum_sq_periodicBackwardDiffX_mulVec_le (N : ℕ) [NeZero N] (u : ZMod N × ZMod N → ℝ) :
    ∑ p : ZMod N × ZMod N, (periodicBackwardDiffX N *ᵥ u) p ^ 2 ≤
      4 * ∑ p : ZMod N × ZMod N, u p ^ 2 := by
  let e : Equiv.Perm (ZMod N × ZMod N) := Equiv.prodCongr (Equiv.refl _) (Equiv.subRight 1)
  have hcongr :
      ∀ p : ZMod N × ZMod N, (periodicBackwardDiffX N *ᵥ u) p ^ 2 = (u (e p) - u p) ^ 2 := by
    rintro ⟨i, j⟩
    rw [periodicBackwardDiffX_mulVec]
    change (u (i, j) - u (i, j - 1)) ^ 2 = (u (i, j - 1) - u (i, j)) ^ 2
    ring
  simp_rw [hcongr]
  exact sum_sq_sub_equiv_le e u

/-- Sharp discrete `L²` energy bound for `Matrix.periodicBackwardDiffY N`:
`∑ p, (periodicBackwardDiffY N *ᵥ u) p ^ 2 ≤ 4 * ∑ p, u p ^ 2`. -/
theorem sum_sq_periodicBackwardDiffY_mulVec_le (N : ℕ) [NeZero N] (u : ZMod N × ZMod N → ℝ) :
    ∑ p : ZMod N × ZMod N, (periodicBackwardDiffY N *ᵥ u) p ^ 2 ≤
      4 * ∑ p : ZMod N × ZMod N, u p ^ 2 := by
  let e : Equiv.Perm (ZMod N × ZMod N) := Equiv.prodCongr (Equiv.subRight 1) (Equiv.refl _)
  have hcongr :
      ∀ p : ZMod N × ZMod N, (periodicBackwardDiffY N *ᵥ u) p ^ 2 = (u (e p) - u p) ^ 2 := by
    rintro ⟨i, j⟩
    rw [periodicBackwardDiffY_mulVec]
    change (u (i, j) - u (i - 1, j)) ^ 2 = (u (i - 1, j) - u (i, j)) ^ 2
    ring
  simp_rw [hcongr]
  exact sum_sq_sub_equiv_le e u

/-- Sharp quadratic-form upper bound for `Matrix.periodicLaplacian2D N`:
`u ⬝ᵥ (L_{2D} *ᵥ u) ≤ 8 * (u ⬝ᵥ u)`. -/
theorem dotProduct_periodicLaplacian2D_mulVec_le (N : ℕ) [NeZero N] (u : ZMod N × ZMod N → ℝ) :
    dotProduct u (periodicLaplacian2D N *ᵥ u) ≤ 8 * dotProduct u u := by
  rw [dotProduct_periodicLaplacian2D_mulVec, Finset.sum_add_distrib]
  have hdot : dotProduct u u = ∑ p : ZMod N × ZMod N, u p ^ 2 := by simp only [dotProduct, sq]
  rw [hdot]
  linarith [sum_sq_periodicDiffX_mulVec_le N u, sum_sq_periodicDiffY_mulVec_le N u]

/-- The `k`-th Fourier eigenvalue of `Matrix.periodicLaplacian2D N`:
`λ_k(L_{2D}) = λ_{k.1}(L_N) + λ_{k.2}(L_N)`. -/
noncomputable def periodicLaplacian2DEig (N : ℕ) (k : ZMod N × ZMod N) : ℝ :=
  periodicLaplacianEig N k.1 + periodicLaplacianEig N k.2

/-- Definitional expansion of `Matrix.periodicLaplacian2DEig`. -/
theorem periodicLaplacian2DEig_def (N : ℕ) (k : ZMod N × ZMod N) :
    periodicLaplacian2DEig N k = periodicLaplacianEig N k.1 + periodicLaplacianEig N k.2 := by rfl

/-- The zero-frequency 2D eigenvalue vanishes: `λ_{(0,0)}(L_{2D}) = 0`. -/
@[simp]
theorem periodicLaplacian2DEig_zero (N : ℕ) : periodicLaplacian2DEig N 0 = 0 := by
  rw [periodicLaplacian2DEig_def, Prod.fst_zero, Prod.snd_zero, periodicLaplacianEig_zero, add_zero]

/-- Every eigenvalue of `Matrix.periodicLaplacian2D N` is nonnegative. -/
theorem periodicLaplacian2DEig_nonneg (N : ℕ) (k : ZMod N × ZMod N) :
    0 ≤ periodicLaplacian2DEig N k := by
  rw [periodicLaplacian2DEig_def]
  exact add_nonneg (periodicLaplacianEig_nonneg N k.1) (periodicLaplacianEig_nonneg N k.2)

/-- Sharp spectral upper bound: every eigenvalue of `Matrix.periodicLaplacian2D N` satisfies
`λ_k(L_{2D}) ≤ 8`. -/
theorem periodicLaplacian2DEig_le_eight (N : ℕ) (k : ZMod N × ZMod N) :
    periodicLaplacian2DEig N k ≤ 8 := by
  rw [periodicLaplacian2DEig_def]
  linarith [periodicLaplacianEig_le_four N k.1, periodicLaplacianEig_le_four N k.2]

/-- Every nonzero 2D frequency mode has a strictly positive eigenvalue:
`k ≠ 0 → 0 < λ_k(L_{2D})`. -/
theorem periodicLaplacian2DEig_pos {N : ℕ} [NeZero N] {k : ZMod N × ZMod N} (hk : k ≠ 0) :
    0 < periodicLaplacian2DEig N k := by
  rw [periodicLaplacian2DEig_def]
  by_cases h1 : k.1 = 0
  · have h2 : k.2 ≠ 0 := fun h2 ↦ hk (Prod.ext h1 h2)
    exact add_pos_of_nonneg_of_pos (periodicLaplacianEig_nonneg N k.1)
      (periodicLaplacianEig_pos h2)
  · exact add_pos_of_pos_of_nonneg (periodicLaplacianEig_pos h1)
      (periodicLaplacianEig_nonneg N k.2)

/-- Characterization of the zero 2D eigenvalue: `λ_k(L_{2D}) = 0 ↔ k = 0`. -/
theorem periodicLaplacian2DEig_eq_zero_iff {N : ℕ} [NeZero N] {k : ZMod N × ZMod N} :
    periodicLaplacian2DEig N k = 0 ↔ k = 0 :=
  ⟨fun h0 ↦ by by_contra hk; exact (periodicLaplacian2DEig_pos hk).ne' h0,
    fun h ↦ h ▸ periodicLaplacian2DEig_zero N⟩

end EnergyAndSpectrum2D

/-! ### 4. Non-Vacuity and Sharpness Witnesses on `ZMod 2 × ZMod 2` -/

section Witnesses2D

/-- Sharpness witness on `ZMod 2 × ZMod 2`: `Matrix.periodicLaplacian2D 2` is positive semidefinite
but NOT positive definite, since the nonzero constant vector `fun _ ↦ 1` lies in its kernel. -/
theorem not_posDef_periodicLaplacian2D_two : ¬ (periodicLaplacian2D 2).PosDef := by
  intro hpd
  have hne : (fun _ : ZMod 2 × ZMod 2 ↦ (1 : ℝ)) ≠ 0 := fun h0 ↦
    one_ne_zero (congrFun h0 (0, 0))
  have hpos := hpd.dotProduct_mulVec_pos hne
  rw [periodicLaplacian2D_mulVec_const, dotProduct_zero] at hpos
  exact lt_irrefl 0 hpos

/-- Non-vacuity witness on `ZMod 2 × ZMod 2`: the implicit shifted operator
`1 + (1 / 4) • periodicLaplacian2D 2` is symmetric positive definite. -/
theorem posDef_one_add_quarter_periodicLaplacian2D_two :
    (1 + (1 / 4 : ℝ) • periodicLaplacian2D 2).PosDef :=
  posDef_one_add_smul_periodicLaplacian2D 2 (by norm_num)

/-- Sign-sharpness witness on `ZMod 2 × ZMod 2`: replacing `-` by `+` in the implicit
backward-forward shift yields the singular matrix
`1 + (1 / 4) • (D_x⁻ D_x⁺ + D_y⁻ D_y⁺)`, which annihilates the nonzero mode
`v p = if p.2 = 0 then 1 else -1` and is therefore NOT positive definite. -/
theorem not_posDef_one_add_quarter_wrong_sign_two :
    let M : Matrix (ZMod 2 × ZMod 2) (ZMod 2 × ZMod 2) ℝ :=
      1 + (1 / 4 : ℝ) •
        (periodicBackwardDiffX 2 * periodicDiffX 2 + periodicBackwardDiffY 2 * periodicDiffY 2)
    let v : ZMod 2 × ZMod 2 → ℝ := fun p ↦ if p.2 = 0 then 1 else -1
    v ≠ 0 ∧ M *ᵥ v = 0 ∧ ¬ M.PosDef := by
  intro M v
  have hne : v ≠ 0 := fun h0 ↦ by
    have := congrFun h0 (0, 0)
    simp [v] at this
  have hLv : periodicLaplacian2D 2 *ᵥ v = (4 : ℝ) • v := by
    ext ⟨i, j⟩
    rw [periodicLaplacian2D_mulVec, Pi.smul_apply, smul_eq_mul]
    have hj01 : (0 : ZMod 2) + 1 = 1 ∧ (0 : ZMod 2) - 1 = 1 ∧
        (1 : ZMod 2) + 1 = 0 ∧ (1 : ZMod 2) - 1 = 0 := by decide
    have h01 : (1 : ZMod 2) ≠ 0 := by decide
    fin_cases j
    · change 4 * v (i, 0) - v (i, (0 : ZMod 2) + 1) - v (i, (0 : ZMod 2) - 1) -
          v (i + 1, 0) - v (i - 1, 0) = 4 * v (i, 0)
      simp only [v, ite_true, hj01.1, hj01.2.1, h01, ite_false]; ring
    · change 4 * v (i, 1) - v (i, (1 : ZMod 2) + 1) - v (i, (1 : ZMod 2) - 1) -
          v (i + 1, 1) - v (i - 1, 1) = 4 * v (i, 1)
      simp only [v, h01, ite_false, hj01.2.2.1, hj01.2.2.2, ite_true]; ring
  have hMv : M *ᵥ v = 0 := by
    have hM : M = 1 - (1 / 4 : ℝ) • periodicLaplacian2D 2 := by
      rw [show M = 1 + (1 / 4 : ℝ) •
          (periodicBackwardDiffX 2 * periodicDiffX 2 +
            periodicBackwardDiffY 2 * periodicDiffY 2) from rfl,
        periodicLaplacian2D_eq_neg_backward_forward, smul_neg, sub_neg_eq_add]
    rw [hM, sub_mulVec, one_mulVec, smul_mulVec, hLv, smul_smul]
    norm_num
  refine ⟨hne, hMv, fun hpd ↦ ?_⟩
  have hpos := hpd.dotProduct_mulVec_pos hne
  rw [hMv, dotProduct_zero] at hpos
  exact lt_irrefl 0 hpos

/-- Sharp spectral upper-bound witness on `ZMod 2 × ZMod 2`: the Nyquist mode `(1, 1)` attains
`periodicLaplacian2DEig 2 (1, 1) = 8`, contrasting with `periodicLaplacian2DEig 2 (0, 0) = 0`. -/
theorem periodicLaplacian2DEig_two_one_one :
    periodicLaplacian2DEig 2 (1, 1) = 8 ∧ periodicLaplacian2DEig 2 (0, 0) = 0 := by
  refine ⟨?_, periodicLaplacian2DEig_zero 2⟩
  rw [periodicLaplacian2DEig_def, periodicLaplacianEig_def]
  have hval : (1 : ZMod 2).val = 1 := rfl
  rw [hval, Nat.cast_one, mul_one, Nat.cast_ofNat, Real.sin_pi_div_two]
  norm_num

end Witnesses2D

end Matrix
