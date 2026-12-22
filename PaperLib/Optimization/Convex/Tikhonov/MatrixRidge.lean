module

import Mathlib.Algebra.Order.Star.Real
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace
public import TauCeti.Analysis.Matrix.Frobenius

/-!
# Column-Weighted Matrix Ridge Objective, Trace Annihilation, and Gram Positivity

This module defines the column-weighted matrix ridge regression objective, Frobenius matrix
gradient, regularized normal matrix, and closed-form estimator on finite-dimensional real matrix
spaces equipped with the Frobenius inner product (`open scoped Matrix.Norms.Frobenius` from
`TauCeti.Analysis.Matrix.Frobenius`), together with trace-annihilation identities and
positive-(semi)definiteness and invertibility results for regularized Gram operators, proved under
standard Lean axioms.

## Main definitions

- `PaperLib.Optimization.matrixColNormSq`: squared Euclidean norm of column `j` of a real matrix.
- `PaperLib.Optimization.weightedRidgeObj`: column-weighted matrix ridge regression objective
  `J_d(W) = (1 / 2) ‖W X - Y‖_F^2 + (1 / 2) ∑ j, d j * ‖W[:, j]‖₂²`.
- `PaperLib.Optimization.weightedRidgeGrad`: Frobenius matrix gradient `(W X - Y) Xᵀ + W diag(d)`.
- `PaperLib.Optimization.weightedRidgeNormal`: regularized normal matrix `X Xᵀ + diag(d)`.
- `PaperLib.Optimization.weightedRidgeSol`: closed-form matrix ridge estimator
  `Y Xᵀ (X Xᵀ + diag(d))⁻¹`.

## Main results

- **Trace identity and bilinear annihilation**:
  `PaperLib.Optimization.frobenius_norm_sq_eq_sum_matrixColNormSq`,
  `PaperLib.Optimization.sum_mul_matrixColNormSq_eq_trace`,
  `PaperLib.Optimization.sum_mul_matrixColNormSq_nonneg`,
  `PaperLib.Optimization.sum_mul_matrixColNormSq_eq_zero_iff`.
- **Regularized Gram positivity and invertibility**:
  `PaperLib.Optimization.isSymm_weightedRidgeNormal`,
  `PaperLib.Optimization.posSemidef_weightedRidgeNormal`,
  `PaperLib.Optimization.posDef_weightedRidgeNormal`,
  `PaperLib.Optimization.isUnit_weightedRidgeNormal`,
  `PaperLib.Optimization.posDef_weightedRidgeNormal_add_smul_one`,
  `PaperLib.Optimization.isUnit_weightedRidgeNormal_add_smul_one`.

## References

- H. W. Engl, M. Hanke, and A. Neubauer, *Regularization of Inverse Problems*, Springer, 1996.
  `doi:10.1007/978-94-009-1740-8`
- A. E. Hoerl and R. W. Kennard, "Ridge Regression: Biased Estimation for Nonorthogonal Problems",
  *Technometrics* 12 (1970), 55–67. `doi:10.1080/00401706.1970.10488634`
- R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2012.
  `doi:10.1017/cbo9781139020411`
- P. Mathé and S. V. Pereverzev, "Geometry of linear ill-posed problems in variable Hilbert
  scales", *Inverse Problems* 19 (2003), 789–803. `doi:10.1088/0266-5611/19/3/319`
* Hanyu Hu, Xiaoming Yuan, *SPAP: Structured Pruning via Alternating Optimization and Penalty
  Methods*, arXiv:2505.03373 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Optimization

open scoped Matrix Matrix.Norms.Frobenius

section WeightedRidgeDefs

/-- Squared Euclidean norm `‖W[:, j]‖₂² = ∑ i, (W i j)^2` of column `j` of a real matrix. -/
def matrixColNormSq {m n : Type*} [Fintype m] (W : Matrix m n ℝ) (j : n) : ℝ :=
  ∑ i : m, W i j ^ 2

/-- Unfolded definition of `PaperLib.Optimization.matrixColNormSq`. -/
theorem matrixColNormSq_def {m n : Type*} [Fintype m] (W : Matrix m n ℝ) (j : n) :
    matrixColNormSq W j = ∑ i : m, W i j ^ 2 := by rfl

@[simp, grind =]
theorem matrixColNormSq_zero {m n : Type*} [Fintype m] (j : n) :
    matrixColNormSq (0 : Matrix m n ℝ) j = 0 := by
  simp [matrixColNormSq_def]

/-- Nonnegativity of `PaperLib.Optimization.matrixColNormSq`. -/
theorem matrixColNormSq_nonneg {m n : Type*} [Fintype m] (W : Matrix m n ℝ) (j : n) :
    0 ≤ matrixColNormSq W j :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Column squared norm vanishes if and only if every entry in column `j` vanishes. -/
theorem matrixColNormSq_eq_zero_iff {m n : Type*} [Fintype m] (W : Matrix m n ℝ) (j : n) :
    matrixColNormSq W j = 0 ↔ ∀ i : m, W i j = 0 := by
  rw [matrixColNormSq_def, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  simp

/-- Squared Frobenius norm expressed as the sum of squared column norms. -/
theorem frobenius_norm_sq_eq_sum_matrixColNormSq {m n : Type*} [Fintype m] [Fintype n]
    (W : Matrix m n ℝ) :
    ‖W‖ ^ 2 = ∑ j : n, matrixColNormSq W j := by
  rw [Matrix.frobenius_norm_def, ← Real.rpow_natCast,
    ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
  norm_num
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [matrixColNormSq_def]

/-- Column-weighted matrix ridge objective
`J_d(W) = (1/2) ‖W X - Y‖_F^2 + (1/2) ∑ j, d j * ‖W[:, j]‖₂²`. -/
noncomputable def weightedRidgeObj {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    (X : Matrix n p ℝ) (Y : Matrix m p ℝ) (d : n → ℝ) (W : Matrix m n ℝ) : ℝ :=
  (1 / 2 : ℝ) * ‖W * X - Y‖ ^ 2 + (1 / 2 : ℝ) * ∑ j : n, d j * matrixColNormSq W j

/-- Unfolded definition of `PaperLib.Optimization.weightedRidgeObj`. -/
theorem weightedRidgeObj_def {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    (X : Matrix n p ℝ) (Y : Matrix m p ℝ) (d : n → ℝ) (W : Matrix m n ℝ) :
    weightedRidgeObj X Y d W =
      (1 / 2 : ℝ) * ‖W * X - Y‖ ^ 2 + (1 / 2 : ℝ) * ∑ j : n, d j * matrixColNormSq W j := by
  rfl

/-- Frobenius matrix gradient `(W X - Y) Xᵀ + W diag(d)` of
`PaperLib.Optimization.weightedRidgeObj`. -/
def weightedRidgeGrad {m n p : Type*} [Fintype n] [Fintype p] [DecidableEq n]
    (X : Matrix n p ℝ) (Y : Matrix m p ℝ) (d : n → ℝ) (W : Matrix m n ℝ) : Matrix m n ℝ :=
  (W * X - Y) * Xᵀ + W * Matrix.diagonal d

/-- Unfolded definition of `PaperLib.Optimization.weightedRidgeGrad`. -/
theorem weightedRidgeGrad_def {m n p : Type*} [Fintype n] [Fintype p] [DecidableEq n]
    (X : Matrix n p ℝ) (Y : Matrix m p ℝ) (d : n → ℝ) (W : Matrix m n ℝ) :
    weightedRidgeGrad X Y d W = (W * X - Y) * Xᵀ + W * Matrix.diagonal d := by rfl

/-- Regularized normal matrix `A_d = X Xᵀ + diag(d)`. -/
def weightedRidgeNormal {n p : Type*} [Fintype p] [DecidableEq n]
    (X : Matrix n p ℝ) (d : n → ℝ) : Matrix n n ℝ :=
  X * Xᵀ + Matrix.diagonal d

/-- Unfolded definition of `PaperLib.Optimization.weightedRidgeNormal`. -/
theorem weightedRidgeNormal_def {n p : Type*} [Fintype p] [DecidableEq n]
    (X : Matrix n p ℝ) (d : n → ℝ) :
    weightedRidgeNormal X d = X * Xᵀ + Matrix.diagonal d := by rfl

/-- Closed-form matrix ridge estimator `W_d^* = Y Xᵀ (X Xᵀ + diag(d))⁻¹`. -/
noncomputable def weightedRidgeSol {m n p : Type*} [Fintype n] [Fintype p] [DecidableEq n]
    (X : Matrix n p ℝ) (Y : Matrix m p ℝ) (d : n → ℝ) : Matrix m n ℝ :=
  Y * Xᵀ * (weightedRidgeNormal X d)⁻¹

/-- Unfolded definition of `PaperLib.Optimization.weightedRidgeSol`. -/
theorem weightedRidgeSol_def {m n p : Type*} [Fintype n] [Fintype p] [DecidableEq n]
    (X : Matrix n p ℝ) (Y : Matrix m p ℝ) (d : n → ℝ) :
    weightedRidgeSol X Y d = Y * Xᵀ * (weightedRidgeNormal X d)⁻¹ := by rfl

end WeightedRidgeDefs

section TraceAndGramPositivity

/-- **Trace identity for weighted column norms**:
`∑ j, d j * ‖W[:, j]‖₂² = tr(Wᵀ W diag(d))`. -/
theorem sum_mul_matrixColNormSq_eq_trace {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (W : Matrix m n ℝ) (d : n → ℝ) :
    ∑ j : n, d j * matrixColNormSq W j = Matrix.trace (Wᵀ * W * Matrix.diagonal d) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply, mul_ite,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, matrixColNormSq_def,
    Finset.mul_sum, Matrix.transpose_apply, sq]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- Nonnegativity of the column-weighted squared norm penalty when `0 ≤ d j` for all `j`. -/
theorem sum_mul_matrixColNormSq_nonneg {m n : Type*} [Fintype m] [Fintype n]
    (W : Matrix m n ℝ) {d : n → ℝ} (hd : ∀ j, 0 ≤ d j) :
    0 ≤ ∑ j : n, d j * matrixColNormSq W j :=
  Finset.sum_nonneg fun j _ ↦ mul_nonneg (hd j) (matrixColNormSq_nonneg W j)

/-- **Bilinear annihilation equivalence**: for nonnegative column weights `d j ≥ 0`, the weighted
penalty sum vanishes if and only if `W * Matrix.diagonal d = 0`. -/
theorem sum_mul_matrixColNormSq_eq_zero_iff {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (W : Matrix m n ℝ) {d : n → ℝ} (hd : ∀ j, 0 ≤ d j) :
    (∑ j : n, d j * matrixColNormSq W j = 0) ↔ W * Matrix.diagonal d = 0 := by
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ mul_nonneg (hd j) (matrixColNormSq_nonneg W j))]
  constructor
  · intro h
    ext i j
    rw [Matrix.mul_diagonal, Matrix.zero_apply]
    rcases mul_eq_zero.mp (h j (Finset.mem_univ j)) with hdj | hcol
    · rw [hdj, mul_zero]
    · rw [(matrixColNormSq_eq_zero_iff W j).mp hcol i, zero_mul]
  · intro h j _
    by_cases hdj : d j = 0
    · rw [hdj, zero_mul]
    · suffices hcol : matrixColNormSq W j = 0 by rw [hcol, mul_zero]
      rw [matrixColNormSq_eq_zero_iff]
      intro i
      have hij : (W * Matrix.diagonal d) i j = 0 := congrArg (fun M ↦ M i j) h
      rw [Matrix.mul_diagonal] at hij
      exact (mul_eq_zero.mp hij).resolve_right hdj

private lemma posSemidef_mul_transpose_self {n p : Type*} [Finite n] [Fintype p]
    (X : Matrix n p ℝ) :
    Matrix.PosSemidef (X * Xᵀ) := by
  have := Fintype.ofFinite n
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_mul_conjTranspose_self X) fun x ↦ ?_
  have hdot : star x ⬝ᵥ ((X * Xᵀ) *ᵥ x) = (Xᵀ *ᵥ x) ⬝ᵥ (Xᵀ *ᵥ x) := by
    rw [star_trivial, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  rw [hdot]
  exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _

/-- Symmetry (Hermitian property over `ℝ`) of the regularized normal matrix
`X * Xᵀ + Matrix.diagonal d`. -/
theorem isSymm_weightedRidgeNormal {n p : Type*} [Fintype p] [DecidableEq n]
    (X : Matrix n p ℝ) (d : n → ℝ) :
    (weightedRidgeNormal X d).IsHermitian := by
  rw [weightedRidgeNormal_def]
  exact (Matrix.isHermitian_mul_conjTranspose_self X).add
    (Matrix.isHermitian_diagonal_of_self_adjoint d (IsSelfAdjoint.all d))

/-- **Positive semidefiniteness of the regularized normal matrix**: if `d j ≥ 0` for all `j`,
then `X * Xᵀ + Matrix.diagonal d` is positive semidefinite. -/
theorem posSemidef_weightedRidgeNormal {n p : Type*} [Finite n] [Fintype p] [DecidableEq n]
    (X : Matrix n p ℝ) {d : n → ℝ} (hd : ∀ j, 0 ≤ d j) :
    (weightedRidgeNormal X d).PosSemidef := by
  rw [weightedRidgeNormal_def]
  exact (posSemidef_mul_transpose_self X).add (Matrix.PosSemidef.diagonal hd)

/-- **Positive definiteness of the regularized normal matrix**: if `d j > 0` for all `j`, then
`X * Xᵀ + Matrix.diagonal d` is strictly positive definite. -/
theorem posDef_weightedRidgeNormal {n p : Type*} [Finite n] [Fintype p] [DecidableEq n]
    (X : Matrix n p ℝ) {d : n → ℝ} (hd : ∀ j, 0 < d j) :
    (weightedRidgeNormal X d).PosDef := by
  rw [weightedRidgeNormal_def]
  exact (Matrix.PosDef.diagonal hd).posSemidef_add (posSemidef_mul_transpose_self X)

/-- **Invertibility of the strictly regularized normal matrix**: if `d j > 0` for all `j`, then
`X * Xᵀ + Matrix.diagonal d` is invertible (`IsUnit`). -/
theorem isUnit_weightedRidgeNormal {n p : Type*} [Fintype n] [Fintype p] [DecidableEq n]
    (X : Matrix n p ℝ) {d : n → ℝ} (hd : ∀ j, 0 < d j) :
    IsUnit (weightedRidgeNormal X d) :=
  (posDef_weightedRidgeNormal X hd).isUnit

/-- **Positive definiteness under Tikhonov stabilization**: if `d j ≥ 0` for all `j` and `δ > 0`,
then `X * Xᵀ + Matrix.diagonal d + δ • 1` is strictly positive definite. -/
theorem posDef_weightedRidgeNormal_add_smul_one {n p : Type*} [Finite n] [Fintype p]
    [DecidableEq n] (X : Matrix n p ℝ) {d : n → ℝ} (hd : ∀ j, 0 ≤ d j)
    {δ : ℝ} (hδ : 0 < δ) :
    (weightedRidgeNormal X d + δ • (1 : Matrix n n ℝ)).PosDef := by
  have hshift : weightedRidgeNormal X d + δ • (1 : Matrix n n ℝ) =
      weightedRidgeNormal X (fun j ↦ d j + δ) := by
    ext i j
    by_cases hij : i = j <;> simp [weightedRidgeNormal_def, hij, add_assoc]
  rw [hshift]
  exact posDef_weightedRidgeNormal X fun j ↦ add_pos_of_nonneg_of_pos (hd j) hδ

/-- **Invertibility under Tikhonov stabilization**: if `d j ≥ 0` for all `j` and `δ > 0`, then
`X * Xᵀ + Matrix.diagonal d + δ • 1` is invertible (`IsUnit`). -/
theorem isUnit_weightedRidgeNormal_add_smul_one {n p : Type*} [Fintype n] [Fintype p]
    [DecidableEq n] (X : Matrix n p ℝ) {d : n → ℝ} (hd : ∀ j, 0 ≤ d j)
    {δ : ℝ} (hδ : 0 < δ) :
    IsUnit (weightedRidgeNormal X d + δ • (1 : Matrix n n ℝ)) :=
  (posDef_weightedRidgeNormal_add_smul_one X hd hδ).isUnit

end TraceAndGramPositivity

end PaperLib.Optimization
