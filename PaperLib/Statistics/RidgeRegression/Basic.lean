module

public import PaperLib.Statistics.LinearModel.MultipleOLS

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Positivity

/-!
# Tikhonov--Ridge Regression

Finite-dimensional Tikhonov--ridge linear regression for a real design matrix `X : Matrix ι κ ℝ`,
response vector `y : ι → ℝ` (or multi-output response matrix `Y : Matrix ι μ ℝ`), and scalar
regularization parameter `lam : ℝ` over arbitrary finite observation and predictor index types
`[Fintype ι]` and `[Fintype κ]`. Extending `PaperLib.Statistics.LinearModel.MultipleOLS`,
adding the isotropic penalty `lam • 1` turns the positive semidefinite Gram matrix `gramMatrix X`
into an unconditionally positive definite and invertible matrix `ridgeMatrix X lam` whenever
`0 < lam`, yielding a unique global minimizer `ridgeEstimate X y lam` without any full-column-rank
assumption on `X`.

## Main declarations

- `ProbabilityTheory.ridgeMatrix`, `ProbabilityTheory.ridgeObjective`,
  `ProbabilityTheory.ridgeEstimate`, `ProbabilityTheory.ridgeResidual`,
  `ProbabilityTheory.ridgeMatrixEstimate`: ridge-regularized Gram matrix
  `gramMatrix X + lam • 1`, penalized sum-of-squared-errors objective, closed-form vector and
  multi-output matrix ridge estimators, and ridge residual vector, with `_def`, `_apply`, and
  zero-regularization APIs.
- `ProbabilityTheory.ridgeMatrix_isSymm`, `ProbabilityTheory.ridgeMatrix_transpose`,
  `ProbabilityTheory.ridgeMatrix_posSemidef`, `ProbabilityTheory.dotProduct_ridgeMatrix_mulVec`,
  `ProbabilityTheory.ridgeMatrix_posDef`, `ProbabilityTheory.isUnit_det_ridgeMatrix`,
  `ProbabilityTheory.ridgeObjective_nonneg`: symmetry, positive semidefiniteness for `0 ≤ lam`,
  quadratic-form identity, unconditional positive definiteness and determinant invertibility for
  `0 < lam` without full-rank hypotheses, and objective nonnegativity for `0 ≤ lam`.
- `ProbabilityTheory.ridgeObjective_eq_add_of_normalEq`,
  `ProbabilityTheory.ridgeObjective_eq_add_dotProduct_of_normalEq`,
  `ProbabilityTheory.isMinOn_ridgeObjective_iff_normalEq`,
  `ProbabilityTheory.ridgeMatrix_mulVec_ridgeEstimate`,
  `ProbabilityTheory.transpose_mulVec_ridgeResidual`,
  `ProbabilityTheory.ridgeObjective_ridgeEstimate_le`,
  `ProbabilityTheory.ridgeObjective_ridgeEstimate_lt_of_ne`,
  `ProbabilityTheory.isMinOn_ridgeObjective_iff_eq_ridgeEstimate`,
  `ProbabilityTheory.ridgeMatrix_mul_ridgeMatrixEstimate`,
  `ProbabilityTheory.ridgeMatrixEstimate_col_eq_ridgeEstimate`: quadratic excess decomposition,
  variational equivalence between global optimality (`IsMinOn ... Set.univ`) and the regularized
  normal equations, residual proportionality
  $X^{\mathsf{T}} e_{\lambda} = \lambda \hat{\beta}_{\lambda}$, strict uniqueness of
  `ridgeEstimate X y lam` for `0 < lam`, and multi-output columnwise consistency.
- `ProbabilityTheory.ridgeEstimate_add`, `ProbabilityTheory.ridgeEstimate_smul`,
  `ProbabilityTheory.ridgeEstimate_zero_response`, `ProbabilityTheory.ridgeEstimate_zero`,
  `ProbabilityTheory.ridgeResidual_zero`,
  `ProbabilityTheory.ridgeObjective_ridgeEstimate_le_sum_sq`,
  `ProbabilityTheory.lam_mul_sum_sq_ridgeEstimate_le`,
  `ProbabilityTheory.lam_sq_mul_sum_sq_ridgeEstimate_le`,
  `ProbabilityTheory.ridge_fin_two_rank_deficient_witness`,
  `ProbabilityTheory.ridge_fin_two_zero_and_neg_sharpness_witness`: response linearity,
  zero-regularization recovery of `multipleOlsEstimate`, three shrinkage norm bounds, and
  concrete `Fin 2 × Fin 2` rank-deficient witnesses demonstrating unique solvability at `lam = 1`
  alongside non-optimality of totalized OLS at `lam = 0` and indefiniteness/unboundedness at
  `lam = -1`.

## References

* Gauri Kale, Rahul Vishwakarma, Holly Diamond, Ava Hedayatipour, Amin Rezaei,
  *Horizon-Constrained Rashomon Sets for Chaotic Forecasting*, arXiv:2605.05218 (2026) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Matrix

namespace ProbabilityTheory

/-! ### Tikhonov--Ridge Definitions and Basic API -/

section RidgeMatrixDefs

variable {ι κ : Type*} [Fintype ι] [DecidableEq κ]

/-- The Tikhonov--ridge regularized Gram matrix
$G_{\lambda}(X) = X^{\mathsf{T}} X + \lambda I_{\kappa}$ for design matrix
`X : Matrix ι κ ℝ` and regularization parameter `lam : ℝ`. -/
def ridgeMatrix (X : Matrix ι κ ℝ) (lam : ℝ) : Matrix κ κ ℝ :=
  gramMatrix X + lam • (1 : Matrix κ κ ℝ)

/-- Unfolding equation for `ProbabilityTheory.ridgeMatrix`. -/
lemma ridgeMatrix_def (X : Matrix ι κ ℝ) (lam : ℝ) :
    ridgeMatrix X lam = gramMatrix X + lam • (1 : Matrix κ κ ℝ) := rfl

/-- Entrywise evaluation of `ProbabilityTheory.ridgeMatrix`. -/
@[simp, grind =]
lemma ridgeMatrix_apply (X : Matrix ι κ ℝ) (lam : ℝ) (j k : κ) :
    ridgeMatrix X lam j k = (∑ i : ι, X i j * X i k) + if j = k then lam else 0 := by
  simp [ridgeMatrix_def, Matrix.one_apply]

/-- At `lam = 0`, `ProbabilityTheory.ridgeMatrix` reduces to `ProbabilityTheory.gramMatrix`. -/
@[simp, grind =]
lemma ridgeMatrix_zero (X : Matrix ι κ ℝ) :
    ridgeMatrix X 0 = gramMatrix X := by
  simp [ridgeMatrix_def]

end RidgeMatrixDefs

section RidgeObjectiveDefs

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Tikhonov--ridge penalized sum-of-squared-errors objective
$\mathcal{L}_{\lambda}(X, y; \beta) =
  \sum_{i \in \iota} (y_i - (X \beta)_i)^2 + \lambda \sum_{j \in \kappa} \beta_j^2$
for design matrix `X : Matrix ι κ ℝ`, response vector `y : ι → ℝ`, regularization parameter
`lam : ℝ`, and parameter vector `β : κ → ℝ`. -/
def ridgeObjective (X : Matrix ι κ ℝ) (y : ι → ℝ) (lam : ℝ) (β : κ → ℝ) : ℝ :=
  olsObjective X y β + lam * ∑ j : κ, β j ^ 2

/-- Unfolding equation for `ProbabilityTheory.ridgeObjective`. -/
lemma ridgeObjective_def (X : Matrix ι κ ℝ) (y : ι → ℝ) (lam : ℝ) (β : κ → ℝ) :
    ridgeObjective X y lam β = olsObjective X y β + lam * ∑ j : κ, β j ^ 2 := rfl

/-- Expanded evaluation of `ProbabilityTheory.ridgeObjective`. -/
@[simp, grind =]
lemma ridgeObjective_apply (X : Matrix ι κ ℝ) (y : ι → ℝ) (lam : ℝ) (β : κ → ℝ) :
    ridgeObjective X y lam β =
      (∑ i : ι, (y i - (X *ᵥ β) i) ^ 2) + lam * ∑ j : κ, β j ^ 2 := rfl

/-- At `lam = 0`, `ProbabilityTheory.ridgeObjective` reduces to
`ProbabilityTheory.olsObjective`. -/
@[grind =]
lemma ridgeObjective_zero (X : Matrix ι κ ℝ) (y : ι → ℝ) (β : κ → ℝ) :
    ridgeObjective X y 0 β = olsObjective X y β := by
  simp

section EstimatorDefs

variable [DecidableEq κ]

/-- Closed-form Tikhonov--ridge parameter estimator
$\hat{\beta}_{\lambda}(X, y) = (X^{\mathsf{T}} X + \lambda I_{\kappa})^{-1} X^{\mathsf{T}} y$,
totalized via Mathlib's nonsingular matrix inverse on `Matrix κ κ ℝ`. -/
noncomputable def ridgeEstimate (X : Matrix ι κ ℝ) (y : ι → ℝ) (lam : ℝ) : κ → ℝ :=
  (ridgeMatrix X lam)⁻¹ *ᵥ (Xᵀ *ᵥ y)

/-- Unfolding equation for `ProbabilityTheory.ridgeEstimate`. -/
lemma ridgeEstimate_def (X : Matrix ι κ ℝ) (y : ι → ℝ) (lam : ℝ) :
    ridgeEstimate X y lam = (ridgeMatrix X lam)⁻¹ *ᵥ (Xᵀ *ᵥ y) := rfl

/-- Coordinatewise evaluation of `ProbabilityTheory.ridgeEstimate`. -/
@[simp, grind =]
lemma ridgeEstimate_apply (X : Matrix ι κ ℝ) (y : ι → ℝ) (lam : ℝ) (j : κ) :
    ridgeEstimate X y lam j = ((ridgeMatrix X lam)⁻¹ *ᵥ (Xᵀ *ᵥ y)) j := rfl

/-- Tikhonov--ridge residual vector
$\hat{e}_{\lambda}(X, y)_i = y_i - (X \hat{\beta}_{\lambda}(X, y))_i$. -/
noncomputable def ridgeResidual (X : Matrix ι κ ℝ) (y : ι → ℝ) (lam : ℝ) (i : ι) : ℝ :=
  y i - (X *ᵥ ridgeEstimate X y lam) i

/-- Unfolding equation for `ProbabilityTheory.ridgeResidual`. -/
lemma ridgeResidual_def (X : Matrix ι κ ℝ) (y : ι → ℝ) (lam : ℝ) :
    ridgeResidual X y lam = fun i ↦ y i - (X *ᵥ ridgeEstimate X y lam) i := rfl

/-- Coordinatewise evaluation of `ProbabilityTheory.ridgeResidual`. -/
@[simp, grind =]
lemma ridgeResidual_apply (X : Matrix ι κ ℝ) (y : ι → ℝ) (lam : ℝ) (i : ι) :
    ridgeResidual X y lam i = y i - (X *ᵥ ridgeEstimate X y lam) i := rfl

/-- Multi-output closed-form Tikhonov--ridge estimator matrix
$\hat{B}_{\lambda}(X, Y) = (X^{\mathsf{T}} X + \lambda I_{\kappa})^{-1} X^{\mathsf{T}} Y$
for a matrix of responses `Y : Matrix ι μ ℝ`. -/
noncomputable def ridgeMatrixEstimate {μ : Type*} (X : Matrix ι κ ℝ) (Y : Matrix ι μ ℝ)
    (lam : ℝ) : Matrix κ μ ℝ :=
  (ridgeMatrix X lam)⁻¹ * (Xᵀ * Y)

/-- Unfolding equation for `ProbabilityTheory.ridgeMatrixEstimate`. -/
lemma ridgeMatrixEstimate_def {μ : Type*} (X : Matrix ι κ ℝ) (Y : Matrix ι μ ℝ) (lam : ℝ) :
    ridgeMatrixEstimate X Y lam = (ridgeMatrix X lam)⁻¹ * (Xᵀ * Y) := rfl

/-- Entrywise evaluation of `ProbabilityTheory.ridgeMatrixEstimate`. -/
@[simp, grind =]
lemma ridgeMatrixEstimate_apply {μ : Type*} (X : Matrix ι κ ℝ) (Y : Matrix ι μ ℝ) (lam : ℝ)
    (j : κ) (m : μ) :
    ridgeMatrixEstimate X Y lam j m = ((ridgeMatrix X lam)⁻¹ * (Xᵀ * Y)) j m := rfl

end EstimatorDefs

end RidgeObjectiveDefs

/-! ### Symmetry and Unconditional Positive Definiteness -/

section RidgeMatrixSymmetry

variable {ι κ : Type*} [Fintype ι] [DecidableEq κ]

/-- The ridge matrix `ridgeMatrix X lam = gramMatrix X + lam • 1` is symmetric for every design
matrix `X` and scalar `lam`. -/
lemma ridgeMatrix_isSymm (X : Matrix ι κ ℝ) (lam : ℝ) :
    (ridgeMatrix X lam).IsSymm := by
  rw [Matrix.IsSymm, ridgeMatrix_def, Matrix.transpose_add, gramMatrix_transpose,
    Matrix.transpose_smul, Matrix.transpose_one]

/-- Transposition invariance of `ProbabilityTheory.ridgeMatrix`. -/
@[simp, grind =]
lemma ridgeMatrix_transpose (X : Matrix ι κ ℝ) (lam : ℝ) :
    (ridgeMatrix X lam)ᵀ = ridgeMatrix X lam :=
  ridgeMatrix_isSymm X lam

end RidgeMatrixSymmetry

section RidgeMatrixPosDef

variable {ι κ : Type*} [Fintype ι] [Finite κ] [DecidableEq κ]

/-- For every design matrix `X` and every nonnegative regularization parameter `0 ≤ lam`,
`ridgeMatrix X lam` is symmetric positive semidefinite. -/
theorem ridgeMatrix_posSemidef (X : Matrix ι κ ℝ) {lam : ℝ} (hlam : 0 ≤ lam) :
    (ridgeMatrix X lam).PosSemidef := by
  rw [ridgeMatrix_def]
  exact (gramMatrix_posSemidef X).add (Matrix.PosSemidef.one.smul hlam)

/-- For every design matrix `X` (without any full-column-rank assumption) and every strictly
positive regularization parameter `0 < lam`, `ridgeMatrix X lam` is positive definite. -/
theorem ridgeMatrix_posDef (X : Matrix ι κ ℝ) {lam : ℝ} (hlam : 0 < lam) :
    (ridgeMatrix X lam).PosDef := by
  rw [ridgeMatrix_def]
  exact Matrix.PosDef.posSemidef_add (gramMatrix_posSemidef X) (Matrix.PosDef.one.smul hlam)

end RidgeMatrixPosDef

section RidgeMatrixQuadraticForm

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The quadratic form of `ridgeMatrix X lam` equals the squared norm of `X *ᵥ v` plus `lam`
times the squared norm of `v`:
$v^{\mathsf{T}} (G_{\lambda}(X) v) =
  \sum_{i \in \iota} (X v)_i^2 + \lambda \sum_{j \in \kappa} v_j^2$. -/
theorem dotProduct_ridgeMatrix_mulVec [DecidableEq κ] (X : Matrix ι κ ℝ) (lam : ℝ)
    (v : κ → ℝ) :
    v ⬝ᵥ (ridgeMatrix X lam *ᵥ v) =
      (∑ i : ι, (X *ᵥ v) i ^ 2) + lam * ∑ j : κ, v j ^ 2 := by
  rw [ridgeMatrix_def, Matrix.add_mulVec, dotProduct_add, dotProduct_gramMatrix_mulVec,
    Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
  simp [dotProduct, sq]

/-- For `0 < lam`, the determinant of `ridgeMatrix X lam` is unconditionally invertible
(a unit in `ℝ`). -/
theorem isUnit_det_ridgeMatrix [DecidableEq κ] (X : Matrix ι κ ℝ) {lam : ℝ} (hlam : 0 < lam) :
    IsUnit (ridgeMatrix X lam).det :=
  isUnit_iff_ne_zero.mpr (ridgeMatrix_posDef X hlam).det_pos.ne'

/-- The Tikhonov--ridge objective `ridgeObjective X y lam β` is unconditionally nonnegative
whenever `0 ≤ lam`. -/
theorem ridgeObjective_nonneg (X : Matrix ι κ ℝ) (y : ι → ℝ) {lam : ℝ} (hlam : 0 ≤ lam)
    (β : κ → ℝ) :
    0 ≤ ridgeObjective X y lam β := by
  rw [ridgeObjective_def]
  exact add_nonneg (olsObjective_nonneg X y β)
    (mul_nonneg hlam (Finset.sum_nonneg fun j _ ↦ sq_nonneg (β j)))

end RidgeMatrixQuadraticForm

/-! ### Regularized Normal Equations and Unique Global Optimality -/

section NormalEquationsAndOptimality

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

private lemma ridgeObjective_add_perturbation (X : Matrix ι κ ℝ) (y : ι → ℝ) (lam : ℝ)
    (β₀ δ : κ → ℝ) :
    ridgeObjective X y lam (β₀ + δ) =
      ridgeObjective X y lam β₀ +
        ((∑ i : ι, (X *ᵥ δ) i ^ 2) + lam * ∑ j : κ, δ j ^ 2) +
        2 * (δ ⬝ᵥ (ridgeMatrix X lam *ᵥ β₀ - Xᵀ *ᵥ y)) := by
  have hterm : ∀ i : ι,
      (y i - (X *ᵥ (β₀ + δ)) i) ^ 2 =
        (y i - (X *ᵥ β₀) i) ^ 2 + (X *ᵥ δ) i ^ 2 +
          2 * ((X *ᵥ δ) i * ((X *ᵥ β₀) i - y i)) := fun i ↦ by
    rw [Matrix.mulVec_add, Pi.add_apply]
    ring
  have hpen : ∀ j : κ,
      lam * (β₀ j + δ j) ^ 2 =
        lam * β₀ j ^ 2 + lam * δ j ^ 2 + 2 * (δ j * (lam * β₀ j)) := fun j ↦ by
    ring
  have hpen_sum :
      lam * ∑ j : κ, (β₀ + δ) j ^ 2 =
        lam * ∑ j : κ, β₀ j ^ 2 + lam * ∑ j : κ, δ j ^ 2 +
          2 * (δ ⬝ᵥ (lam • β₀)) := by
    simp_rw [Finset.mul_sum, Pi.add_apply, hpen, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp [dotProduct, Pi.smul_apply, smul_eq_mul, add_assoc]
  have hcross : (∑ i : ι, (X *ᵥ δ) i * ((X *ᵥ β₀) i - y i)) =
      δ ⬝ᵥ (gramMatrix X *ᵥ β₀ - Xᵀ *ᵥ y) := by
    have hdot : (∑ i : ι, (X *ᵥ δ) i * ((X *ᵥ β₀) i - y i)) =
        (X *ᵥ δ) ⬝ᵥ (X *ᵥ β₀ - y) := by
      simp [dotProduct, Pi.sub_apply]
    rw [hdot, ← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec, Matrix.mulVec_sub,
      Matrix.mulVec_mulVec, ← gramMatrix_def]
  simp_rw [ridgeObjective_def, olsObjective_def, hterm, Finset.sum_add_distrib,
    ← Finset.mul_sum]
  rw [hpen_sum, hcross]
  have hlin : δ ⬝ᵥ (gramMatrix X *ᵥ β₀ - Xᵀ *ᵥ y) + δ ⬝ᵥ (lam • β₀) =
      δ ⬝ᵥ (ridgeMatrix X lam *ᵥ β₀ - Xᵀ *ᵥ y) := by
    rw [← dotProduct_add, ridgeMatrix_def, Matrix.add_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec]
    congr 1
    abel
  linarith

/-- Exact quadratic excess identity around any solution `β₀` of the regularized normal equations
`ridgeMatrix X lam *ᵥ β₀ = Xᵀ *ᵥ y`:
$\mathcal{L}_{\lambda}(X, y; \beta) = \mathcal{L}_{\lambda}(X, y; \beta_0) +
  \sum_{i \in \iota} (X(\beta - \beta_0))_i^2 + \lambda \sum_{j \in \kappa} (\beta - \beta_0)_j^2$.
-/
theorem ridgeObjective_eq_add_of_normalEq {X : Matrix ι κ ℝ} {y : ι → ℝ} {lam : ℝ}
    {β₀ : κ → ℝ} (hβ₀ : ridgeMatrix X lam *ᵥ β₀ = Xᵀ *ᵥ y) (β : κ → ℝ) :
    ridgeObjective X y lam β =
      ridgeObjective X y lam β₀ +
        ((∑ i : ι, (X *ᵥ (β - β₀)) i ^ 2) + lam * ∑ j : κ, (β - β₀) j ^ 2) := by
  have heq : β = β₀ + (β - β₀) := (add_sub_cancel β₀ β).symm
  conv_lhs => rw [heq]
  rw [ridgeObjective_add_perturbation, hβ₀, sub_self, dotProduct_zero, mul_zero, add_zero]

/-- Quadratic-form version of the excess identity around a normal-equation solution `β₀`. -/
theorem ridgeObjective_eq_add_dotProduct_of_normalEq {X : Matrix ι κ ℝ} {y : ι → ℝ} {lam : ℝ}
    {β₀ : κ → ℝ} (hβ₀ : ridgeMatrix X lam *ᵥ β₀ = Xᵀ *ᵥ y) (β : κ → ℝ) :
    ridgeObjective X y lam β =
      ridgeObjective X y lam β₀ + (β - β₀) ⬝ᵥ (ridgeMatrix X lam *ᵥ (β - β₀)) := by
  rw [ridgeObjective_eq_add_of_normalEq hβ₀ β, dotProduct_ridgeMatrix_mulVec]

omit [Fintype ι] [DecidableEq κ] in
private lemma sum_sq_eq_zero_iff_eq_zero (u : κ → ℝ) :
    (∑ j : κ, u j ^ 2) = 0 ↔ u = 0 := by
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg (u j))]
  simp [funext_iff]

/-- Variational characterization of unconstrained Tikhonov--ridge minimizers: when `0 ≤ lam`,
`β₀` minimizes `ridgeObjective X y lam` on `Set.univ` if and only if `β₀` satisfies the
regularized normal equations `ridgeMatrix X lam *ᵥ β₀ = Xᵀ *ᵥ y`. -/
theorem isMinOn_ridgeObjective_iff_normalEq (X : Matrix ι κ ℝ) (y : ι → ℝ)
    {lam : ℝ} (hlam : 0 ≤ lam) (β₀ : κ → ℝ) :
    IsMinOn (ridgeObjective X y lam) Set.univ β₀ ↔
      ridgeMatrix X lam *ᵥ β₀ = Xᵀ *ᵥ y := by
  refine ⟨fun hmin ↦ ?_, fun hnorm β _ ↦ ?_⟩
  · set g : κ → ℝ := ridgeMatrix X lam *ᵥ β₀ - Xᵀ *ᵥ y
    suffices hg : g = 0 from sub_eq_zero.mp hg
    by_contra hg_ne
    have hgnorm : 0 < ∑ j : κ, g j ^ 2 := by
      by_contra hle
      exact hg_ne ((sum_sq_eq_zero_iff_eq_zero g).mp
        (le_antisymm (not_lt.mp hle) (Finset.sum_nonneg fun j _ ↦ sq_nonneg (g j))))
    set S : ℝ := (∑ i : ι, (X *ᵥ g) i ^ 2) + lam * ∑ j : κ, g j ^ 2
    have hS_nonneg : 0 ≤ S :=
      add_nonneg (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
        (mul_nonneg hlam (Finset.sum_nonneg fun j _ ↦ sq_nonneg _))
    have hS1_pos : 0 < S + 1 := by linarith
    set t : ℝ := (∑ j : κ, g j ^ 2) / (S + 1)
    have hstep : ridgeObjective X y lam β₀ ≤ ridgeObjective X y lam (β₀ + (-t) • g) :=
      hmin (Set.mem_univ _)
    rw [ridgeObjective_add_perturbation] at hstep
    have hquad :
        ((∑ i : ι, (X *ᵥ ((-t) • g)) i ^ 2) + lam * ∑ j : κ, ((-t) • g) j ^ 2) =
          t ^ 2 * S := by
      have hsqX : ∀ i : ι, (X *ᵥ ((-t) • g)) i ^ 2 = t ^ 2 * (X *ᵥ g) i ^ 2 := fun i ↦ by
        rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
        ring
      have hsqg : ∀ j : κ, ((-t) • g) j ^ 2 = t ^ 2 * g j ^ 2 := fun j ↦ by
        rw [Pi.smul_apply, smul_eq_mul]
        ring
      simp_rw [hsqX, hsqg, ← Finset.mul_sum]
      dsimp [S]
      ring
    have hdg : ((-t) • g) ⬝ᵥ g = -t * ∑ j : κ, g j ^ 2 := by
      rw [dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    rw [hquad, hdg] at hstep
    have hdiff : 0 ≤ t ^ 2 * S + 2 * (-t * ∑ j : κ, g j ^ 2) := by linarith
    have hcalc : t ^ 2 * S + 2 * (-t * ∑ j : κ, g j ^ 2) =
        -((∑ j : κ, g j ^ 2) ^ 2 * (S + 2)) / (S + 1) ^ 2 := by
      dsimp [t]
      field_simp [hS1_pos.ne']
      ring
    rw [hcalc] at hdiff
    have hneg : -((∑ j : κ, g j ^ 2) ^ 2 * (S + 2)) / (S + 1) ^ 2 < 0 := by
      apply div_neg_of_neg_of_pos
      · nlinarith [sq_pos_of_pos hgnorm]
      · positivity
    linarith
  · change ridgeObjective X y lam β₀ ≤ ridgeObjective X y lam β
    rw [ridgeObjective_eq_add_of_normalEq hnorm β]
    exact le_add_of_nonneg_right
      (add_nonneg (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
        (mul_nonneg hlam (Finset.sum_nonneg fun j _ ↦ sq_nonneg _)))

/-- For `0 < lam`, `ridgeEstimate X y lam` satisfies the regularized normal equations
`ridgeMatrix X lam *ᵥ ridgeEstimate X y lam = Xᵀ *ᵥ y`. -/
theorem ridgeMatrix_mulVec_ridgeEstimate (X : Matrix ι κ ℝ) (y : ι → ℝ)
    {lam : ℝ} (hlam : 0 < lam) :
    ridgeMatrix X lam *ᵥ ridgeEstimate X y lam = Xᵀ *ᵥ y := by
  rw [ridgeEstimate_def, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ (isUnit_det_ridgeMatrix X hlam), Matrix.one_mulVec]

/-- Normal-equation residual proportionality: for `0 < lam`,
$X^{\mathsf{T}} e_{\lambda}(X, y) = \lambda \hat{\beta}_{\lambda}(X, y)$. -/
theorem transpose_mulVec_ridgeResidual (X : Matrix ι κ ℝ) (y : ι → ℝ)
    {lam : ℝ} (hlam : 0 < lam) :
    Xᵀ *ᵥ ridgeResidual X y lam = lam • ridgeEstimate X y lam := by
  have hres : ridgeResidual X y lam = y - X *ᵥ ridgeEstimate X y lam := rfl
  have hnorm := ridgeMatrix_mulVec_ridgeEstimate X y hlam
  rw [ridgeMatrix_def, Matrix.add_mulVec, gramMatrix_def, ← Matrix.mulVec_mulVec,
    Matrix.smul_mulVec, Matrix.one_mulVec] at hnorm
  rw [hres, Matrix.mulVec_sub]
  ext j
  have hj := congrFun hnorm j
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hj ⊢
  linarith

/-- Global optimality of `ridgeEstimate X y lam` whenever `0 < lam`. -/
theorem ridgeObjective_ridgeEstimate_le (X : Matrix ι κ ℝ) (y : ι → ℝ)
    {lam : ℝ} (hlam : 0 < lam) (β : κ → ℝ) :
    ridgeObjective X y lam (ridgeEstimate X y lam) ≤ ridgeObjective X y lam β :=
  (isMinOn_ridgeObjective_iff_normalEq X y hlam.le (ridgeEstimate X y lam)).mpr
    (ridgeMatrix_mulVec_ridgeEstimate X y hlam) (Set.mem_univ β)

/-- Strict uniqueness of the global ridge minimizer for `0 < lam` (without any full-rank
assumption on `X`): `β` minimizes `ridgeObjective X y lam` on `Set.univ` if and only if
`β = ridgeEstimate X y lam`. -/
theorem isMinOn_ridgeObjective_iff_eq_ridgeEstimate (X : Matrix ι κ ℝ) (y : ι → ℝ)
    {lam : ℝ} (hlam : 0 < lam) (β : κ → ℝ) :
    IsMinOn (ridgeObjective X y lam) Set.univ β ↔ β = ridgeEstimate X y lam := by
  rw [isMinOn_ridgeObjective_iff_normalEq X y hlam.le β]
  refine ⟨fun hnorm ↦ ?_, fun hβ ↦ hβ ▸ ridgeMatrix_mulVec_ridgeEstimate X y hlam⟩
  rw [ridgeEstimate_def, ← hnorm, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ (isUnit_det_ridgeMatrix X hlam), Matrix.one_mulVec]

/-- Strict global optimality of `ridgeEstimate X y lam`: for `0 < lam` and any
`β ≠ ridgeEstimate X y lam`,
`ridgeObjective X y lam (ridgeEstimate X y lam) < ridgeObjective X y lam β`. -/
theorem ridgeObjective_ridgeEstimate_lt_of_ne (X : Matrix ι κ ℝ) (y : ι → ℝ)
    {lam : ℝ} (hlam : 0 < lam) {β : κ → ℝ} (hne : β ≠ ridgeEstimate X y lam) :
    ridgeObjective X y lam (ridgeEstimate X y lam) < ridgeObjective X y lam β := by
  have hle := ridgeObjective_ridgeEstimate_le X y hlam β
  refine lt_of_le_of_ne hle ?_
  intro heq
  have hmin : IsMinOn (ridgeObjective X y lam) Set.univ β := fun γ _ ↦ by
    change ridgeObjective X y lam β ≤ ridgeObjective X y lam γ
    rw [← heq]
    exact ridgeObjective_ridgeEstimate_le X y hlam γ
  rw [isMinOn_ridgeObjective_iff_eq_ridgeEstimate X y hlam] at hmin
  exact hne hmin

/-- For `0 < lam`, the multi-output ridge matrix estimator `ridgeMatrixEstimate X Y lam` solves
the matrix normal equations `ridgeMatrix X lam * ridgeMatrixEstimate X Y lam = Xᵀ * Y`. -/
theorem ridgeMatrix_mul_ridgeMatrixEstimate {μ : Type*} (X : Matrix ι κ ℝ) (Y : Matrix ι μ ℝ)
    {lam : ℝ} (hlam : 0 < lam) :
    ridgeMatrix X lam * ridgeMatrixEstimate X Y lam = Xᵀ * Y := by
  rw [ridgeMatrixEstimate_def, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ (isUnit_det_ridgeMatrix X hlam), Matrix.one_mul]

/-- Each column `m : μ` of the multi-output ridge estimator `ridgeMatrixEstimate X Y lam`
coincides with the vector ridge estimator `ridgeEstimate X (fun i ↦ Y i m) lam`. -/
theorem ridgeMatrixEstimate_col_eq_ridgeEstimate {μ : Type*} (X : Matrix ι κ ℝ)
    (Y : Matrix ι μ ℝ) (lam : ℝ) (m : μ) :
    (fun j ↦ ridgeMatrixEstimate X Y lam j m) = ridgeEstimate X (fun i ↦ Y i m) lam := by
  ext j
  simp only [ridgeMatrixEstimate_apply, ridgeEstimate_apply, Matrix.mul_apply, Matrix.mulVec,
    dotProduct, Matrix.transpose_apply]

end NormalEquationsAndOptimality

/-! ### Linearity, Zero-Regularization Recovery, Shrinkage Bounds, and Witnesses -/

section LinearityAndRecovery

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- Additivity of `ridgeEstimate X · lam` in the response vector `y`. -/
theorem ridgeEstimate_add (X : Matrix ι κ ℝ) (y₁ y₂ : ι → ℝ) (lam : ℝ) :
    ridgeEstimate X (y₁ + y₂) lam = ridgeEstimate X y₁ lam + ridgeEstimate X y₂ lam := by
  rw [ridgeEstimate_def, ridgeEstimate_def, ridgeEstimate_def, Matrix.mulVec_add,
    Matrix.mulVec_add]

/-- Scalar homogeneity of `ridgeEstimate X · lam` in the response vector `y`. -/
theorem ridgeEstimate_smul (X : Matrix ι κ ℝ) (a : ℝ) (y : ι → ℝ) (lam : ℝ) :
    ridgeEstimate X (a • y) lam = a • ridgeEstimate X y lam := by
  rw [ridgeEstimate_def, ridgeEstimate_def, Matrix.mulVec_smul, Matrix.mulVec_smul]

/-- Vanishing of `ridgeEstimate` at the zero response vector. -/
@[simp, grind =]
theorem ridgeEstimate_zero_response (X : Matrix ι κ ℝ) (lam : ℝ) :
    ridgeEstimate X 0 lam = 0 := by
  rw [ridgeEstimate_def, Matrix.mulVec_zero, Matrix.mulVec_zero]

/-- Zero-regularization recovery: at `lam = 0`, `ridgeEstimate X y 0` coincides with
`multipleOlsEstimate X y`. -/
theorem ridgeEstimate_zero (X : Matrix ι κ ℝ) (y : ι → ℝ) :
    ridgeEstimate X y 0 = multipleOlsEstimate X y := by
  rw [ridgeEstimate_def, ridgeMatrix_zero, multipleOlsEstimate_def]

/-- Zero-regularization recovery for residuals: at `lam = 0`, `ridgeResidual X y 0` coincides
with `multipleOlsResidual X y`. -/
theorem ridgeResidual_zero (X : Matrix ι κ ℝ) (y : ι → ℝ) :
    ridgeResidual X y 0 = multipleOlsResidual X y := by
  ext i
  rw [ridgeResidual_apply, ridgeEstimate_zero, multipleOlsResidual_apply]

end LinearityAndRecovery

section ShrinkageBounds

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- Null-estimator objective bound: for `0 < lam`, the optimal ridge objective value is at most
the squared norm $\sum_{i \in \iota} y_i^2$ of the response vector. -/
theorem ridgeObjective_ridgeEstimate_le_sum_sq (X : Matrix ι κ ℝ) (y : ι → ℝ)
    {lam : ℝ} (hlam : 0 < lam) :
    ridgeObjective X y lam (ridgeEstimate X y lam) ≤ ∑ i : ι, y i ^ 2 := by
  have hle := ridgeObjective_ridgeEstimate_le X y hlam 0
  simpa [ridgeObjective_apply] using hle

/-- Penalty-term shrinkage bound: for `0 < lam`,
$\lambda \sum_{j \in \kappa} \hat{\beta}_{\lambda}(X, y)_j^2 \le \sum_{i \in \iota} y_i^2$. -/
theorem lam_mul_sum_sq_ridgeEstimate_le (X : Matrix ι κ ℝ) (y : ι → ℝ)
    {lam : ℝ} (hlam : 0 < lam) :
    lam * ∑ j : κ, ridgeEstimate X y lam j ^ 2 ≤ ∑ i : ι, y i ^ 2 := by
  have hobj := ridgeObjective_ridgeEstimate_le_sum_sq X y hlam
  rw [ridgeObjective_def] at hobj
  have hols : 0 ≤ olsObjective X y (ridgeEstimate X y lam) :=
    olsObjective_nonneg X y (ridgeEstimate X y lam)
  linarith

/-- Normal-equation shrinkage bound via Cauchy--Schwarz: for `0 < lam`,
$\lambda^2 \sum_{j \in \kappa} \hat{\beta}_{\lambda}(X, y)_j^2 \le
  \sum_{j \in \kappa} (X^{\mathsf{T}} y)_j^2$. -/
theorem lam_sq_mul_sum_sq_ridgeEstimate_le (X : Matrix ι κ ℝ) (y : ι → ℝ)
    {lam : ℝ} (hlam : 0 < lam) :
    lam ^ 2 * ∑ j : κ, ridgeEstimate X y lam j ^ 2 ≤ ∑ j : κ, (Xᵀ *ᵥ y) j ^ 2 := by
  set β := ridgeEstimate X y lam
  set B : ℝ := ∑ j : κ, β j ^ 2
  set G : ℝ := ∑ j : κ, (Xᵀ *ᵥ y) j ^ 2
  have hB_nonneg : 0 ≤ B := Finset.sum_nonneg fun j _ ↦ sq_nonneg (β j)
  have hG_nonneg : 0 ≤ G := Finset.sum_nonneg fun j _ ↦ sq_nonneg ((Xᵀ *ᵥ y) j)
  have hdot : β ⬝ᵥ (ridgeMatrix X lam *ᵥ β) = β ⬝ᵥ (Xᵀ *ᵥ y) := by
    rw [ridgeMatrix_mulVec_ridgeEstimate X y hlam]
  rw [dotProduct_ridgeMatrix_mulVec] at hdot
  have hfit_nonneg : 0 ≤ ∑ i : ι, (X *ᵥ β) i ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ sq_nonneg ((X *ᵥ β) i)
  have hle : lam * B ≤ ∑ j : κ, β j * (Xᵀ *ᵥ y) j := by
    have hdot' : (∑ i : ι, (X *ᵥ β) i ^ 2) + lam * B = ∑ j : κ, β j * (Xᵀ *ᵥ y) j := hdot
    linarith
  have hcs : (∑ j : κ, β j * (Xᵀ *ᵥ y) j) ^ 2 ≤ B * G :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ β (Xᵀ *ᵥ y)
  have hsq : (lam * B) ^ 2 ≤ B * G := by
    have hlamB_nonneg : 0 ≤ lam * B := mul_nonneg hlam.le hB_nonneg
    have hpow : (lam * B) ^ 2 ≤ (∑ j : κ, β j * (Xᵀ *ᵥ y) j) ^ 2 := by
      nlinarith
    exact hpow.trans hcs
  rcases eq_or_lt_of_le hB_nonneg with hB0 | hB_pos
  · rw [← hB0, mul_zero]
    exact hG_nonneg
  · have hmul : lam ^ 2 * B * B ≤ G * B := by nlinarith
    exact le_of_mul_le_mul_right hmul hB_pos

end ShrinkageBounds

section RidgeWitnesses

/-- Concrete rank-deficient `Fin 2 × Fin 2` witness: for collinear columns
`X = designMatrixTwo ![1, 1] ![1, 1]` and response `y = ![2, 2]`, setting `lam = 1` makes
`ridgeMatrix X 1` positive definite with invertible determinant and unique global minimizer
`ridgeEstimate X y 1 = ![4 / 5, 4 / 5]`, whereas at `lam = 0` positive definiteness fails. -/
theorem ridge_fin_two_rank_deficient_witness :
    let X : Matrix (Fin 2) (Fin 2) ℝ := designMatrixTwo ![1, 1] ![1, 1]
    let y : Fin 2 → ℝ := ![2, 2]
    let βhat : Fin 2 → ℝ := ![4 / 5, 4 / 5]
    (ridgeMatrix X 1).PosDef ∧
      IsUnit (ridgeMatrix X 1).det ∧
      ridgeEstimate X y 1 = βhat ∧
      (∀ β : Fin 2 → ℝ, IsMinOn (ridgeObjective X y 1) Set.univ β ↔ β = βhat) ∧
      ¬ (ridgeMatrix X 0).PosDef := by
  intro X y βhat
  have hpos : (ridgeMatrix X 1).PosDef := ridgeMatrix_posDef X (by norm_num)
  have hunit : IsUnit (ridgeMatrix X 1).det := isUnit_det_ridgeMatrix X (by norm_num)
  have hnorm : ridgeMatrix X 1 *ᵥ βhat = Xᵀ *ᵥ y := by
    ext j
    fin_cases j <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, X, y, βhat] <;>
      norm_num
  have hmin : IsMinOn (ridgeObjective X y 1) Set.univ βhat :=
    (isMinOn_ridgeObjective_iff_normalEq X y (by norm_num) βhat).mpr hnorm
  have hest : ridgeEstimate X y 1 = βhat :=
    ((isMinOn_ridgeObjective_iff_eq_ridgeEstimate X y (by norm_num) βhat).mp hmin).symm
  have hnot_pos : ¬ (ridgeMatrix X 0).PosDef := by
    intro h0
    have hdet_pos : 0 < (ridgeMatrix X 0).det := h0.det_pos
    have hdet_zero : (ridgeMatrix X 0).det = 0 := by
      rw [ridgeMatrix_zero, det_gramMatrix_designMatrixTwo, gramDetTwo_def]
      simp only [Fin.sum_univ_two]
      norm_num
    linarith
  refine ⟨hpos, hunit, hest, fun β ↦ ?_, hnot_pos⟩
  rw [isMinOn_ridgeObjective_iff_eq_ridgeEstimate X y (by norm_num) β, hest]

/-- Concrete sharpness witness at `lam = 0` and `lam = -1`: for
`X = designMatrixTwo ![1, 1] ![1, 1]` and `y = ![2, 2]`, the totalized `lam = 0` estimator equals
`![0, 0]` and fails to minimize `ridgeObjective X y 0`, while at `lam = -1` the regularized Gram
matrix is indefinite (`![1, -1]` has quadratic form `-2 < 0`), `![4 / 3, 4 / 3]` solves the normal
equations, and `ridgeObjective X y (-1)` is unbounded below. -/
theorem ridge_fin_two_zero_and_neg_sharpness_witness :
    let X : Matrix (Fin 2) (Fin 2) ℝ := designMatrixTwo ![1, 1] ![1, 1]
    let y : Fin 2 → ℝ := ![2, 2]
    let v : Fin 2 → ℝ := ![1, -1]
    let βneg : Fin 2 → ℝ := ![4 / 3, 4 / 3]
    ridgeEstimate X y 0 = ![0, 0] ∧
      ¬ IsMinOn (ridgeObjective X y 0) Set.univ (ridgeEstimate X y 0) ∧
      v ⬝ᵥ (ridgeMatrix X (-1) *ᵥ v) = -2 ∧
      ridgeMatrix X (-1) *ᵥ βneg = Xᵀ *ᵥ y ∧
      ∀ M : ℝ, ∃ β : Fin 2 → ℝ, ridgeObjective X y (-1) β < M := by
  intro X y v βneg
  have hdet0 : (ridgeMatrix X 0).det = 0 := by
    rw [ridgeMatrix_zero, det_gramMatrix_designMatrixTwo, gramDetTwo_def]
    simp only [Fin.sum_univ_two]
    norm_num
  have hinv0 : (ridgeMatrix X 0)⁻¹ = 0 :=
    Matrix.nonsing_inv_apply_not_isUnit _ (by rw [isUnit_iff_ne_zero, hdet0]; norm_num)
  have hest0 : ridgeEstimate X y 0 = ![0, 0] := by
    rw [ridgeEstimate_def, hinv0, Matrix.zero_mulVec]
    ext j
    fin_cases j <;> rfl
  have hnotmin0 : ¬ IsMinOn (ridgeObjective X y 0) Set.univ (ridgeEstimate X y 0) := by
    intro hmin
    have hle : ridgeObjective X y 0 (ridgeEstimate X y 0) ≤ ridgeObjective X y 0 ![2, 0] :=
      hmin (Set.mem_univ _)
    rw [hest0] at hle
    have hval0 : ridgeObjective X y 0 ![0, 0] = 8 := by
      rw [ridgeObjective_apply, Fin.sum_univ_two]
      simp [X, y, designMatrixTwo_mulVec]
      norm_num
    have hval1 : ridgeObjective X y 0 ![2, 0] = 0 := by
      rw [ridgeObjective_apply, Fin.sum_univ_two]
      simp [X, y, designMatrixTwo_mulVec]
    linarith
  have hquad : v ⬝ᵥ (ridgeMatrix X (-1) *ᵥ v) = -2 := by
    rw [dotProduct_ridgeMatrix_mulVec, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [X, v, designMatrixTwo_mulVec]
    norm_num
  have hnorm : ridgeMatrix X (-1) *ᵥ βneg = Xᵀ *ᵥ y := by
    ext j
    fin_cases j <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, X, y, βneg] <;>
      norm_num
  have hunb : ∀ M : ℝ, ∃ β : Fin 2 → ℝ, ridgeObjective X y (-1) β < M := by
    intro M
    refine ⟨(max (|M| + 3) 3) • v, ?_⟩
    set t : ℝ := max (|M| + 3) 3
    have ht3 : 3 ≤ t := le_max_right _ _
    have htM : |M| + 3 ≤ t := le_max_left _ _
    have hobj : ridgeObjective X y (-1) (t • v) = 8 - 2 * t ^ 2 := by
      rw [ridgeObjective_apply, Fin.sum_univ_two, Fin.sum_univ_two]
      have hv0 : (X *ᵥ (t • v)) 0 = 0 := by
        rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, designMatrixTwo_mulVec]
        simp [v]
      have hv1 : (X *ᵥ (t • v)) 1 = 0 := by
        rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, designMatrixTwo_mulVec]
        simp [v]
      rw [hv0, hv1]
      simp only [y, v, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
        sub_zero]
      ring
    rw [hobj]
    have ht2 : 9 ≤ t ^ 2 := by nlinarith
    have hMle : -|M| ≤ M := neg_abs_le M
    nlinarith
  refine ⟨hest0, hnotmin0, hquad, hnorm, hunb⟩

end RidgeWitnesses

end ProbabilityTheory
