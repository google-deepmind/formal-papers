module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Algebra.Order.Star.Real

/-!
# Nugget Covariance, Generalized Least Squares, and Universal Kriging

This module formalizes nugget-regularized covariance matrices, generalized least squares (GLS) trend
estimation, profile and concentrated Gaussian log-likelihood optimization, and universal kriging
best linear unbiased prediction (BLUP) mean and Schur-complement variance formulas:

1. **Nugget regularization (`ProbabilityTheory.nuggetMatrix`)**: symmetry, Hermitian preservation,
   and positive definiteness of $\Psi + \tau I_n$ under positive semidefinite $\Psi$ with $\tau > 0$
   or positive definite $\Psi$ with $\tau \ge 0$.
2. **Generalized least squares (`ProbabilityTheory.glsGramMatrix`,
   `ProbabilityTheory.glsDispersionMatrix`, `ProbabilityTheory.glsEstimator`,
   `ProbabilityTheory.krigingDualWeights`, `ProbabilityTheory.glsResidualSq`)**: positive
   definiteness of $F^\top \Psi^{-1} F$ and $(F^\top \Psi^{-1} F)^{-1}$, normal equations, residual
   orthogonality $F^\top \hat{\alpha} = 0$, Mahalanobis Pythagorean decomposition, and unique global
   optimality (`iff`).
3. **Profile maximum likelihood (`ProbabilityTheory.glsVarianceMLE`,
   `ProbabilityTheory.gaussianProfileLogLik`, `ProbabilityTheory.gaussianConcLogLik`)**: closed-form
   evaluation at $\hat{\sigma}^2 = |n|^{-1} q$ and unique global maximization over $\sigma^2 > 0$
   (`iff`).
4. **Universal kriging interpolation and Schur variance (`ProbabilityTheory.krigingDiscrepancy`,
   `ProbabilityTheory.krigingMean`, `ProbabilityTheory.krigingVariance`)**: exact training-site
   interpolation $\mu_{\mathrm{UK}} = y_i$ and $\Sigma_{\mathrm{UK}} = 0$, Schur-complement
   predictive variance nonnegativity via `Matrix.fromBlocks`, and a concrete nontrivial two-node
   witness on `Fin 2`.

## Main declarations

* `ProbabilityTheory.nuggetMatrix`: nugget-regularized matrix $\Psi + \tau I_n$.
* `ProbabilityTheory.glsGramMatrix`, `ProbabilityTheory.glsDispersionMatrix`: GLS precision Gram
  matrix $F^\top \Psi^{-1} F$ and dispersion matrix $\Gamma = (F^\top \Psi^{-1} F)^{-1}$.
* `ProbabilityTheory.glsEstimator`, `ProbabilityTheory.krigingDualWeights`: GLS trend estimator
  $\hat{\beta} = \Gamma F^\top \Psi^{-1} y$ and dual kriging weights
  $\hat{\alpha} = \Psi^{-1}(y - F\hat{\beta})$.
* `ProbabilityTheory.glsResidualSq`, `ProbabilityTheory.glsVarianceMLE`,
  `ProbabilityTheory.gaussianProfileLogLik`, `ProbabilityTheory.gaussianConcLogLik`: Mahalanobis
  residual quadratic form, profile variance MLE $\hat{\sigma}^2$, and full and concentrated Gaussian
  log-likelihood objectives.
* `ProbabilityTheory.krigingDiscrepancy`, `ProbabilityTheory.krigingMean`,
  `ProbabilityTheory.krigingVariance`: universal kriging trend-discrepancy vector, predictive mean,
  and predictive variance.

## References

* S. Ashwin Renganathan, Jeffrey Larson, Stefan Wild, *Recursive Two-Step Lookahead Expected
  Payoff for Time-Dependent Bayesian Optimization*, arXiv:2006.08037 (2020) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

namespace ProbabilityTheory

section NuggetRegularizedSemiring

variable {n R : Type*} [DecidableEq n] [Semiring R]

/-- For an index type $n$, a semiring $R$, a matrix $\Psi \in R^{n \times n}$, and a regularization
scalar $\tau \in R$, the nugget-regularized matrix is
$\Psi_\tau = \Psi + \tau I_n \in R^{n \times n}$, where $I_n$ denotes the identity matrix on $n$. -/
def nuggetMatrix (Ψ : Matrix n n R) (τ : R) : Matrix n n R :=
  Ψ + τ • (1 : Matrix n n R)

/-- Unfolding equation for `ProbabilityTheory.nuggetMatrix`. -/
lemma nuggetMatrix_def (Ψ : Matrix n n R) (τ : R) :
    nuggetMatrix Ψ τ = Ψ + τ • (1 : Matrix n n R) := rfl

/-- Entrywise evaluation of `ProbabilityTheory.nuggetMatrix`. -/
@[simp, grind =]
lemma nuggetMatrix_apply (Ψ : Matrix n n R) (τ : R) (i j : n) :
    nuggetMatrix Ψ τ i j = Ψ i j + τ * (1 : Matrix n n R) i j := rfl

/-- Diagonal entry of `ProbabilityTheory.nuggetMatrix`: $(\Psi + \tau I_n)_{i, i} = \Psi_{i, i} +
\tau$. -/
lemma nuggetMatrix_diag (Ψ : Matrix n n R) (τ : R) (i : n) :
    nuggetMatrix Ψ τ i i = Ψ i i + τ := by
  simp [nuggetMatrix_apply]

/-- Off-diagonal entry of `ProbabilityTheory.nuggetMatrix`: $(\Psi + \tau I_n)_{i, j} =
\Psi_{i, j}$ for $i \neq j$. -/
lemma nuggetMatrix_off_diag (Ψ : Matrix n n R) (τ : R) {i j : n} (hij : i ≠ j) :
    nuggetMatrix Ψ τ i j = Ψ i j := by
  simp [nuggetMatrix_apply, Matrix.one_apply_ne hij]

/-- At zero nugget $\tau = 0$, `ProbabilityTheory.nuggetMatrix` returns $\Psi$. -/
@[simp, grind =]
theorem nuggetMatrix_zero (Ψ : Matrix n n R) :
    nuggetMatrix Ψ 0 = Ψ := by
  ext i j
  simp [nuggetMatrix_apply]

/-- Over a semiring $R$, if $\Psi \in R^{n \times n}$ is symmetric, then the nugget-regularized
matrix $\Psi + \tau I_n$ is symmetric for every $\tau \in R$. -/
theorem isSymm_nuggetMatrix {Ψ : Matrix n n R} (hΨ : Ψ.IsSymm) (τ : R) :
    (nuggetMatrix Ψ τ).IsSymm := by
  rw [nuggetMatrix_def, Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_smul,
    Matrix.transpose_one, hΨ.eq]

/-- Over a semiring $R$ with an additive star operation, if $\Psi \in R^{n \times n}$ is Hermitian
and $\tau \in R$ is self-adjoint, then the nugget-regularized matrix $\Psi + \tau I_n$ is
Hermitian. -/
theorem isHermitian_nuggetMatrix [StarAddMonoid R] {Ψ : Matrix n n R}
    (hΨ : Ψ.IsHermitian) {τ : R} (hτ : IsSelfAdjoint τ) :
    (nuggetMatrix Ψ τ).IsHermitian := by
  rw [nuggetMatrix_def, Matrix.smul_one_eq_diagonal]
  exact hΨ.add (Matrix.isHermitian_diagonal_of_self_adjoint _ (funext fun _ ↦ hτ))

end NuggetRegularizedSemiring

section NuggetRegularizedPosDef

variable {n R : Type*} [DecidableEq n] [Ring R] [PartialOrder R] [StarRing R] [StarOrderedRing R]

/-- Over a star-ordered ring $R$ without zero divisors, if $\Psi \in R^{n \times n}$ is positive
semidefinite and $\tau > 0$, then the nugget-regularized matrix $\Psi + \tau I_n$ is positive
definite. -/
theorem posDef_nuggetMatrix_of_posSemidef [NoZeroDivisors R] {Ψ : Matrix n n R}
    (hΨ : Ψ.PosSemidef) {τ : R} (hτ : 0 < τ) :
    (nuggetMatrix Ψ τ).PosDef := by
  rw [nuggetMatrix_def, Matrix.smul_one_eq_diagonal]
  exact Matrix.PosDef.posSemidef_add hΨ (.diagonal fun _ ↦ hτ)

/-- Over a star-ordered ring $R$, if $\Psi \in R^{n \times n}$ is positive definite and
$\tau \ge 0$, then the nugget-regularized matrix $\Psi + \tau I_n$ is positive definite. -/
theorem posDef_nuggetMatrix_of_posDef {Ψ : Matrix n n R}
    (hΨ : Ψ.PosDef) {τ : R} (hτ : 0 ≤ τ) :
    (nuggetMatrix Ψ τ).PosDef := by
  rw [nuggetMatrix_def, Matrix.smul_one_eq_diagonal]
  exact hΨ.add_posSemidef (.diagonal fun _ ↦ hτ)

end NuggetRegularizedPosDef

section KrigingDefinitions

open scoped Matrix

variable {n p : Type*} [Fintype n] [DecidableEq n]

/-- Generalized least squares precision Gram matrix
$G(\Psi, F) = F^\top \Psi^{-1} F \in \mathbb{R}^{p \times p}$ for $\Psi \in \mathbb{R}^{n \times n}$
and $F \in \mathbb{R}^{n \times p}$. -/
noncomputable def glsGramMatrix (Ψ : Matrix n n ℝ) (F : Matrix n p ℝ) : Matrix p p ℝ :=
  Fᵀ * Ψ⁻¹ * F

/-- Unfolding equation for `ProbabilityTheory.glsGramMatrix`. -/
lemma glsGramMatrix_def (Ψ : Matrix n n ℝ) (F : Matrix n p ℝ) :
    glsGramMatrix Ψ F = Fᵀ * Ψ⁻¹ * F := rfl

/-- Entrywise evaluation of `ProbabilityTheory.glsGramMatrix`. -/
@[simp, grind =]
lemma glsGramMatrix_apply (Ψ : Matrix n n ℝ) (F : Matrix n p ℝ) (j k : p) :
    glsGramMatrix Ψ F j k = (Fᵀ * Ψ⁻¹ * F) j k := rfl

/-- The GLS precision Gram matrix vanishes for the zero design matrix. -/
@[simp]
lemma glsGramMatrix_zero_right (Ψ : Matrix n n ℝ) :
    glsGramMatrix Ψ (0 : Matrix n p ℝ) = 0 := by
  simp [glsGramMatrix_def]

/-- Generalized least squares dispersion matrix
$\Gamma(\Psi, F) = (F^\top \Psi^{-1} F)^{-1} \in \mathbb{R}^{p \times p}$ using the nonsingular
matrix inverse. -/
noncomputable def glsDispersionMatrix [Fintype p] [DecidableEq p]
    (Ψ : Matrix n n ℝ) (F : Matrix n p ℝ) : Matrix p p ℝ :=
  (glsGramMatrix Ψ F)⁻¹

/-- Unfolding equation for `ProbabilityTheory.glsDispersionMatrix`. -/
lemma glsDispersionMatrix_def [Fintype p] [DecidableEq p]
    (Ψ : Matrix n n ℝ) (F : Matrix n p ℝ) :
    glsDispersionMatrix Ψ F = (glsGramMatrix Ψ F)⁻¹ := rfl

/-- Entrywise evaluation of `ProbabilityTheory.glsDispersionMatrix`. -/
@[grind =]
lemma glsDispersionMatrix_apply [Fintype p] [DecidableEq p]
    (Ψ : Matrix n n ℝ) (F : Matrix n p ℝ) (j k : p) :
    glsDispersionMatrix Ψ F j k = (glsGramMatrix Ψ F)⁻¹ j k := rfl

/-- Generalized least squares trend estimator
$\hat{\beta}(\Psi, F, y) = \Gamma(\Psi, F) F^\top \Psi^{-1} y \in \mathbb{R}^p$. -/
noncomputable def glsEstimator [Fintype p] [DecidableEq p]
    (Ψ : Matrix n n ℝ) (F : Matrix n p ℝ) (y : n → ℝ) : p → ℝ :=
  glsDispersionMatrix Ψ F *ᵥ (Fᵀ *ᵥ (Ψ⁻¹ *ᵥ y))

/-- Unfolding equation for `ProbabilityTheory.glsEstimator`. -/
lemma glsEstimator_def [Fintype p] [DecidableEq p]
    (Ψ : Matrix n n ℝ) (F : Matrix n p ℝ) (y : n → ℝ) :
    glsEstimator Ψ F y = glsDispersionMatrix Ψ F *ᵥ (Fᵀ *ᵥ (Ψ⁻¹ *ᵥ y)) := rfl

/-- Coordinatewise evaluation of `ProbabilityTheory.glsEstimator`. -/
@[grind =]
lemma glsEstimator_apply [Fintype p] [DecidableEq p]
    (Ψ : Matrix n n ℝ) (F : Matrix n p ℝ) (y : n → ℝ) (j : p) :
    glsEstimator Ψ F y j = (glsDispersionMatrix Ψ F *ᵥ (Fᵀ *ᵥ (Ψ⁻¹ *ᵥ y))) j := rfl

/-- The GLS trend estimator vanishes at the zero observation vector. -/
@[simp, grind =]
lemma glsEstimator_zero [Fintype p] [DecidableEq p]
    (Ψ : Matrix n n ℝ) (F : Matrix n p ℝ) :
    glsEstimator Ψ F 0 = 0 := by
  simp [glsEstimator_def]

/-- Dual kriging weight vector
$\hat{\alpha}(\Psi, F, y) = \Psi^{-1}(y - F\hat{\beta}(\Psi, F, y)) \in \mathbb{R}^n$. -/
noncomputable def krigingDualWeights [Fintype p] [DecidableEq p]
    (Ψ : Matrix n n ℝ) (F : Matrix n p ℝ) (y : n → ℝ) : n → ℝ :=
  Ψ⁻¹ *ᵥ (y - F *ᵥ glsEstimator Ψ F y)

/-- Unfolding equation for `ProbabilityTheory.krigingDualWeights`. -/
lemma krigingDualWeights_def [Fintype p] [DecidableEq p]
    (Ψ : Matrix n n ℝ) (F : Matrix n p ℝ) (y : n → ℝ) :
    krigingDualWeights Ψ F y = Ψ⁻¹ *ᵥ (y - F *ᵥ glsEstimator Ψ F y) := rfl

/-- Coordinatewise evaluation of `ProbabilityTheory.krigingDualWeights`. -/
@[grind =]
lemma krigingDualWeights_apply [Fintype p] [DecidableEq p]
    (Ψ : Matrix n n ℝ) (F : Matrix n p ℝ) (y : n → ℝ) (i : n) :
    krigingDualWeights Ψ F y i = (Ψ⁻¹ *ᵥ (y - F *ᵥ glsEstimator Ψ F y)) i := rfl

/-- The dual kriging weight vector vanishes at the zero observation vector. -/
@[simp, grind =]
lemma krigingDualWeights_zero [Fintype p] [DecidableEq p]
    (Ψ : Matrix n n ℝ) (F : Matrix n p ℝ) :
    krigingDualWeights Ψ F 0 = 0 := by
  simp [krigingDualWeights_def]

/-- Mahalanobis residual quadratic form
$Q(\Psi, F, y, \beta) = (y - F\beta)^\top \Psi^{-1} (y - F\beta)$. -/
noncomputable def glsResidualSq [Fintype p]
    (Ψ : Matrix n n ℝ) (F : Matrix n p ℝ) (y : n → ℝ) (β : p → ℝ) : ℝ :=
  (y - F *ᵥ β) ⬝ᵥ (Ψ⁻¹ *ᵥ (y - F *ᵥ β))

/-- Unfolding equation for `ProbabilityTheory.glsResidualSq`. -/
lemma glsResidualSq_def [Fintype p]
    (Ψ : Matrix n n ℝ) (F : Matrix n p ℝ) (y : n → ℝ) (β : p → ℝ) :
    glsResidualSq Ψ F y β = (y - F *ᵥ β) ⬝ᵥ (Ψ⁻¹ *ᵥ (y - F *ᵥ β)) := rfl

/-- The Mahalanobis residual quadratic form vanishes when $y = 0$ and $\beta = 0$. -/
@[simp, grind =]
lemma glsResidualSq_zero [Fintype p] (Ψ : Matrix n n ℝ) (F : Matrix n p ℝ) :
    glsResidualSq Ψ F 0 0 = 0 := by
  simp [glsResidualSq_def]

/-- Profile maximum likelihood process variance estimator
$\hat{\sigma}^2(\Psi, F, y) = |n|^{-1} Q(\Psi, F, y, \hat{\beta}(\Psi, F, y))$
(taking value $0$ when $n$ is empty). -/
noncomputable def glsVarianceMLE [Fintype p] [DecidableEq p]
    (Ψ : Matrix n n ℝ) (F : Matrix n p ℝ) (y : n → ℝ) : ℝ :=
  (Fintype.card n : ℝ)⁻¹ * glsResidualSq Ψ F y (glsEstimator Ψ F y)

/-- Unfolding equation for `ProbabilityTheory.glsVarianceMLE`. -/
lemma glsVarianceMLE_def [Fintype p] [DecidableEq p]
    (Ψ : Matrix n n ℝ) (F : Matrix n p ℝ) (y : n → ℝ) :
    glsVarianceMLE Ψ F y = (Fintype.card n : ℝ)⁻¹ * glsResidualSq Ψ F y (glsEstimator Ψ F y) := rfl

/-- The profile maximum likelihood variance estimator vanishes at the zero observation vector. -/
@[simp, grind =]
lemma glsVarianceMLE_zero [Fintype p] [DecidableEq p]
    (Ψ : Matrix n n ℝ) (F : Matrix n p ℝ) :
    glsVarianceMLE Ψ F 0 = 0 := by
  simp [glsVarianceMLE_def]

/-- Scaled Gaussian profile log-likelihood objective
$\mathcal{L}_N(\Psi, q, \sigma^2) = -N \log(\sigma^2) - \log\det(\Psi) - q / \sigma^2$ with
$N = |n|$ (twice the Gaussian log-likelihood up to the additive constant $-N\log(2\pi)$). -/
noncomputable def gaussianProfileLogLik (Ψ : Matrix n n ℝ) (q σSq : ℝ) : ℝ :=
  -(Fintype.card n : ℝ) * Real.log σSq - Real.log Ψ.det - q / σSq

/-- Unfolding equation for `ProbabilityTheory.gaussianProfileLogLik`. -/
lemma gaussianProfileLogLik_def (Ψ : Matrix n n ℝ) (q σSq : ℝ) :
    gaussianProfileLogLik Ψ q σSq =
      -(Fintype.card n : ℝ) * Real.log σSq - Real.log Ψ.det - q / σSq := rfl

/-- At zero residual quadratic form $q = 0$, `ProbabilityTheory.gaussianProfileLogLik` reduces to
$-|n| \log(\sigma^2) - \log\det(\Psi)$. -/
@[simp, grind =]
lemma gaussianProfileLogLik_zero_residual (Ψ : Matrix n n ℝ) (σSq : ℝ) :
    gaussianProfileLogLik Ψ 0 σSq = -(Fintype.card n : ℝ) * Real.log σSq - Real.log Ψ.det := by
  simp [gaussianProfileLogLik_def]

/-- Concentrated Gaussian log-likelihood objective
$\mathcal{L}_N^{\mathrm{conc}}(\Psi, \sigma^2) = -N \log(\sigma^2) - \log\det(\Psi)$ with
$N = |n|$. -/
noncomputable def gaussianConcLogLik (Ψ : Matrix n n ℝ) (σSq : ℝ) : ℝ :=
  -(Fintype.card n : ℝ) * Real.log σSq - Real.log Ψ.det

/-- Unfolding equation for `ProbabilityTheory.gaussianConcLogLik`. -/
lemma gaussianConcLogLik_def (Ψ : Matrix n n ℝ) (σSq : ℝ) :
    gaussianConcLogLik Ψ σSq = -(Fintype.card n : ℝ) * Real.log σSq - Real.log Ψ.det := rfl

/-- At unit process variance $\sigma^2 = 1$, `ProbabilityTheory.gaussianConcLogLik` equals
$-\log\det(\Psi)$. -/
@[simp, grind =]
lemma gaussianConcLogLik_one_var (Ψ : Matrix n n ℝ) :
    gaussianConcLogLik Ψ 1 = -Real.log Ψ.det := by
  simp [gaussianConcLogLik_def]

/-- Universal kriging trend-discrepancy vector
$g(\Psi, F, f, \psi) = f - F^\top \Psi^{-1} \psi \in \mathbb{R}^p$. -/
noncomputable def krigingDiscrepancy
    (Ψ : Matrix n n ℝ) (F : Matrix n p ℝ) (f : p → ℝ) (ψ : n → ℝ) : p → ℝ :=
  f - Fᵀ *ᵥ (Ψ⁻¹ *ᵥ ψ)

/-- Unfolding equation for `ProbabilityTheory.krigingDiscrepancy`. -/
lemma krigingDiscrepancy_def
    (Ψ : Matrix n n ℝ) (F : Matrix n p ℝ) (f : p → ℝ) (ψ : n → ℝ) :
    krigingDiscrepancy Ψ F f ψ = f - Fᵀ *ᵥ (Ψ⁻¹ *ᵥ ψ) := rfl

/-- Coordinatewise evaluation of `ProbabilityTheory.krigingDiscrepancy`. -/
@[simp, grind =]
lemma krigingDiscrepancy_apply
    (Ψ : Matrix n n ℝ) (F : Matrix n p ℝ) (f : p → ℝ) (ψ : n → ℝ) (j : p) :
    krigingDiscrepancy Ψ F f ψ j = f j - (Fᵀ *ᵥ (Ψ⁻¹ *ᵥ ψ)) j := rfl

/-- At zero cross-covariance vector $\psi = 0$, `ProbabilityTheory.krigingDiscrepancy` equals the
trend vector $f$. -/
@[simp]
lemma krigingDiscrepancy_zero_cov (Ψ : Matrix n n ℝ) (F : Matrix n p ℝ) (f : p → ℝ) :
    krigingDiscrepancy Ψ F f 0 = f := by
  ext j
  simp

/-- Universal kriging BLUP predictive mean
$\mu_{\mathrm{UK}}(\Psi, F, y, f, \psi) = \hat{\beta}(\Psi, F, y)^\top f +
\hat{\alpha}(\Psi, F, y)^\top \psi$. -/
noncomputable def krigingMean [Fintype p] [DecidableEq p]
    (Ψ : Matrix n n ℝ) (F : Matrix n p ℝ) (y : n → ℝ) (f : p → ℝ) (ψ : n → ℝ) : ℝ :=
  glsEstimator Ψ F y ⬝ᵥ f + krigingDualWeights Ψ F y ⬝ᵥ ψ

/-- Unfolding equation for `ProbabilityTheory.krigingMean`. -/
lemma krigingMean_def [Fintype p] [DecidableEq p]
    (Ψ : Matrix n n ℝ) (F : Matrix n p ℝ) (y : n → ℝ) (f : p → ℝ) (ψ : n → ℝ) :
    krigingMean Ψ F y f ψ = glsEstimator Ψ F y ⬝ᵥ f + krigingDualWeights Ψ F y ⬝ᵥ ψ := rfl

/-- The universal kriging predictive mean vanishes at the zero observation vector. -/
@[simp, grind =]
lemma krigingMean_zero_obs [Fintype p] [DecidableEq p]
    (Ψ : Matrix n n ℝ) (F : Matrix n p ℝ) (f : p → ℝ) (ψ : n → ℝ) :
    krigingMean Ψ F 0 f ψ = 0 := by
  simp [krigingMean_def]

/-- Universal kriging BLUP predictive variance
$\Sigma_{\mathrm{UK}}(\Psi, F, \sigma^2, \psi_0, f, \psi) =
\sigma^2 (\psi_0 - \psi^\top \Psi^{-1} \psi + g(\Psi, F, f, \psi)^\top \Gamma(\Psi, F)
g(\Psi, F, f, \psi))$. -/
noncomputable def krigingVariance [Fintype p] [DecidableEq p]
    (Ψ : Matrix n n ℝ) (F : Matrix n p ℝ) (σSq ψ₀ : ℝ) (f : p → ℝ) (ψ : n → ℝ) : ℝ :=
  σSq * (ψ₀ - ψ ⬝ᵥ (Ψ⁻¹ *ᵥ ψ) +
    krigingDiscrepancy Ψ F f ψ ⬝ᵥ (glsDispersionMatrix Ψ F *ᵥ krigingDiscrepancy Ψ F f ψ))

/-- Unfolding equation for `ProbabilityTheory.krigingVariance`. -/
lemma krigingVariance_def [Fintype p] [DecidableEq p]
    (Ψ : Matrix n n ℝ) (F : Matrix n p ℝ) (σSq ψ₀ : ℝ) (f : p → ℝ) (ψ : n → ℝ) :
    krigingVariance Ψ F σSq ψ₀ f ψ =
      σSq * (ψ₀ - ψ ⬝ᵥ (Ψ⁻¹ *ᵥ ψ) +
        krigingDiscrepancy Ψ F f ψ ⬝ᵥ (glsDispersionMatrix Ψ F *ᵥ krigingDiscrepancy Ψ F f ψ)) :=
  rfl

/-- The universal kriging predictive variance vanishes at zero process variance scale
$\sigma^2 = 0$. -/
@[simp, grind =]
lemma krigingVariance_zero_scale [Fintype p] [DecidableEq p]
    (Ψ : Matrix n n ℝ) (F : Matrix n p ℝ) (ψ₀ : ℝ) (f : p → ℝ) (ψ : n → ℝ) :
    krigingVariance Ψ F 0 ψ₀ f ψ = 0 := by
  simp [krigingVariance_def]

end KrigingDefinitions

section GLSNormalEquationsAndProfileMLE

open scoped Matrix

variable {n p : Type*} [Fintype n] [DecidableEq n]

/-- If $\Psi$ is symmetric, then the GLS precision Gram matrix $G(\Psi, F) = F^\top \Psi^{-1} F$ is
symmetric. -/
theorem isSymm_glsGramMatrix {Ψ : Matrix n n ℝ} (hΨ : Ψ.IsSymm) (F : Matrix n p ℝ) :
    (glsGramMatrix Ψ F).IsSymm := by
  rw [glsGramMatrix_def, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, hΨ.inv.eq, Matrix.mul_assoc]

/-- If $\Psi$ is symmetric positive definite and $v \mapsto Fv$ is injective, then the GLS
precision Gram matrix $G(\Psi, F) = F^\top \Psi^{-1} F$ is symmetric positive definite. -/
theorem posDef_glsGramMatrix [Fintype p] {Ψ : Matrix n n ℝ}
    (hΨ : Ψ.PosDef) {F : Matrix n p ℝ} (hF : Function.Injective F.mulVec) :
    (glsGramMatrix Ψ F).PosDef := by
  simpa [glsGramMatrix_def] using hΨ.inv.conjTranspose_mul_mul_same hF

/-- If $\Psi$ is symmetric positive definite and $v \mapsto Fv$ is injective, then the GLS
precision Gram matrix $G(\Psi, F)$ is invertible. -/
theorem isUnit_glsGramMatrix [Fintype p] [DecidableEq p]
    {Ψ : Matrix n n ℝ} (hΨ : Ψ.PosDef) {F : Matrix n p ℝ} (hF : Function.Injective F.mulVec) :
    IsUnit (glsGramMatrix Ψ F) :=
  (posDef_glsGramMatrix hΨ hF).isUnit

/-- If $\Psi$ is symmetric, then the GLS dispersion matrix
$\Gamma(\Psi, F) = (F^\top \Psi^{-1} F)^{-1}$ is symmetric. -/
theorem isSymm_glsDispersionMatrix [Fintype p] [DecidableEq p] {Ψ : Matrix n n ℝ} (hΨ : Ψ.IsSymm)
    (F : Matrix n p ℝ) :
    (glsDispersionMatrix Ψ F).IsSymm :=
  (isSymm_glsGramMatrix hΨ F).inv

/-- If $\Psi$ is symmetric positive definite and $v \mapsto Fv$ is injective, then the GLS
dispersion matrix $\Gamma(\Psi, F) = (F^\top \Psi^{-1} F)^{-1}$ is symmetric positive definite. -/
theorem posDef_glsDispersionMatrix [Fintype p] [DecidableEq p]
    {Ψ : Matrix n n ℝ} (hΨ : Ψ.PosDef) {F : Matrix n p ℝ} (hF : Function.Injective F.mulVec) :
    (glsDispersionMatrix Ψ F).PosDef := by
  rw [glsDispersionMatrix_def]
  exact (posDef_glsGramMatrix hΨ hF).inv

/-- Right-inverse identity $G(\Psi, F) \Gamma(\Psi, F) = I$ for the GLS precision Gram matrix and
dispersion matrix. -/
theorem glsGramMatrix_mul_glsDispersionMatrix [Fintype p] [DecidableEq p]
    {Ψ : Matrix n n ℝ} (hΨ : Ψ.PosDef) {F : Matrix n p ℝ}
    (hF : Function.Injective F.mulVec) :
    glsGramMatrix Ψ F * glsDispersionMatrix Ψ F = 1 := by
  rw [glsDispersionMatrix_def]
  exact Matrix.mul_nonsing_inv _ (posDef_glsGramMatrix hΨ hF).det_pos.ne'.isUnit

/-- Left-inverse identity $\Gamma(\Psi, F) G(\Psi, F) = I$ for the GLS dispersion matrix and
precision Gram matrix. -/
theorem glsDispersionMatrix_mul_glsGramMatrix [Fintype p] [DecidableEq p]
    {Ψ : Matrix n n ℝ} (hΨ : Ψ.PosDef) {F : Matrix n p ℝ}
    (hF : Function.Injective F.mulVec) :
    glsDispersionMatrix Ψ F * glsGramMatrix Ψ F = 1 := by
  rw [glsDispersionMatrix_def]
  exact Matrix.nonsing_inv_mul _ (posDef_glsGramMatrix hΨ hF).det_pos.ne'.isUnit

/-- Exact generalized least squares normal equations:
$(F^\top \Psi^{-1} F) \hat{\beta}(\Psi, F, y) = F^\top \Psi^{-1} y$. -/
theorem glsGramMatrix_mulVec_glsEstimator [Fintype p] [DecidableEq p]
    {Ψ : Matrix n n ℝ} (hΨ : Ψ.PosDef) {F : Matrix n p ℝ} (hF : Function.Injective F.mulVec)
    (y : n → ℝ) :
    glsGramMatrix Ψ F *ᵥ glsEstimator Ψ F y = Fᵀ *ᵥ (Ψ⁻¹ *ᵥ y) := by
  rw [glsEstimator_def, Matrix.mulVec_mulVec, glsGramMatrix_mul_glsDispersionMatrix hΨ hF,
    Matrix.one_mulVec]

/-- Residual orthogonality of the dual kriging weights: $F^\top \hat{\alpha}(\Psi, F, y) = 0$. -/
theorem transpose_mulVec_krigingDualWeights [Fintype p] [DecidableEq p]
    {Ψ : Matrix n n ℝ} (hΨ : Ψ.PosDef) {F : Matrix n p ℝ}
    (hF : Function.Injective F.mulVec) (y : n → ℝ) :
    Fᵀ *ᵥ krigingDualWeights Ψ F y = 0 := by
  calc
    Fᵀ *ᵥ krigingDualWeights Ψ F y =
        Fᵀ *ᵥ (Ψ⁻¹ *ᵥ y) - Fᵀ *ᵥ (Ψ⁻¹ *ᵥ (F *ᵥ glsEstimator Ψ F y)) := by
      rw [krigingDualWeights_def, Matrix.mulVec_sub, Matrix.mulVec_sub]
    _ = Fᵀ *ᵥ (Ψ⁻¹ *ᵥ y) - glsGramMatrix Ψ F *ᵥ glsEstimator Ψ F y := by
      rw [glsGramMatrix_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    _ = 0 := by
      rw [glsGramMatrix_mulVec_glsEstimator hΨ hF y, sub_self]

/-- Exact Mahalanobis Pythagorean decomposition for generalized least squares:
$(y - F\beta)^\top \Psi^{-1} (y - F\beta) =
(y - F\hat{\beta})^\top \Psi^{-1} (y - F\hat{\beta}) +
(\beta - \hat{\beta})^\top (F^\top \Psi^{-1} F) (\beta - \hat{\beta})$. -/
theorem glsResidualSq_eq_add_quadForm [Fintype p] [DecidableEq p]
    {Ψ : Matrix n n ℝ} (hΨ : Ψ.PosDef) {F : Matrix n p ℝ} (hF : Function.Injective F.mulVec)
    (y : n → ℝ) (β : p → ℝ) :
    glsResidualSq Ψ F y β =
      glsResidualSq Ψ F y (glsEstimator Ψ F y) +
        (β - glsEstimator Ψ F y) ⬝ᵥ (glsGramMatrix Ψ F *ᵥ (β - glsEstimator Ψ F y)) := by
  set βHat := glsEstimator Ψ F y
  set r := y - F *ᵥ βHat
  set δ := β - βHat
  have hsplit : y - F *ᵥ β = r - F *ᵥ δ := by
    simp only [r, δ, Matrix.mulVec_sub]
    abel
  have hsymm : (Ψ⁻¹)ᵀ = Ψ⁻¹ := hΨ.inv.isHermitian.isSymm.eq
  have horth : (F *ᵥ δ) ⬝ᵥ (Ψ⁻¹ *ᵥ r) = 0 := by
    rw [← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec]
    have hα : Fᵀ *ᵥ (Ψ⁻¹ *ᵥ r) = 0 := by
      simpa only [krigingDualWeights_def, r, βHat] using transpose_mulVec_krigingDualWeights hΨ hF y
    simp [hα]
  have horth' : r ⬝ᵥ (Ψ⁻¹ *ᵥ (F *ᵥ δ)) = 0 := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsymm, dotProduct_comm, horth]
  have hquad : (F *ᵥ δ) ⬝ᵥ (Ψ⁻¹ *ᵥ (F *ᵥ δ)) = δ ⬝ᵥ (glsGramMatrix Ψ F *ᵥ δ) := by
    calc
      (F *ᵥ δ) ⬝ᵥ (Ψ⁻¹ *ᵥ (F *ᵥ δ)) = (δ ᵥ* Fᵀ) ⬝ᵥ (Ψ⁻¹ *ᵥ (F *ᵥ δ)) := by
        rw [Matrix.vecMul_transpose]
      _ = δ ⬝ᵥ (Fᵀ *ᵥ (Ψ⁻¹ *ᵥ (F *ᵥ δ))) := by
        rw [← Matrix.dotProduct_mulVec]
      _ = δ ⬝ᵥ (glsGramMatrix Ψ F *ᵥ δ) := by
        rw [glsGramMatrix_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have hExpand : (r - F *ᵥ δ) ⬝ᵥ (Ψ⁻¹ *ᵥ (r - F *ᵥ δ)) =
      r ⬝ᵥ (Ψ⁻¹ *ᵥ r) + δ ⬝ᵥ (glsGramMatrix Ψ F *ᵥ δ) := by
    simp only [Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct, horth, horth', hquad]
    ring
  rw [glsResidualSq_def, hsplit, hExpand, ← glsResidualSq_def]

/-- Global optimality of the GLS estimator $\hat{\beta}(\Psi, F, y)$ for the Mahalanobis residual
quadratic form. -/
theorem glsResidualSq_glsEstimator_le [Fintype p] [DecidableEq p]
    {Ψ : Matrix n n ℝ} (hΨ : Ψ.PosDef) {F : Matrix n p ℝ} (hF : Function.Injective F.mulVec)
    (y : n → ℝ) (β : p → ℝ) :
    glsResidualSq Ψ F y (glsEstimator Ψ F y) ≤ glsResidualSq Ψ F y β := by
  rw [glsResidualSq_eq_add_quadForm hΨ hF y β]
  have hnn : 0 ≤ (β - glsEstimator Ψ F y) ⬝ᵥ (glsGramMatrix Ψ F *ᵥ (β - glsEstimator Ψ F y)) := by
    simpa using (posDef_glsGramMatrix hΨ hF).posSemidef.dotProduct_mulVec_nonneg
      (β - glsEstimator Ψ F y)
  linarith

/-- Unique global optimality of the GLS estimator: $Q(\Psi, F, y, \beta) =
Q(\Psi, F, y, \hat{\beta})$ if and only if $\beta = \hat{\beta}$. -/
theorem glsResidualSq_eq_glsEstimator_iff [Fintype p] [DecidableEq p]
    {Ψ : Matrix n n ℝ} (hΨ : Ψ.PosDef) {F : Matrix n p ℝ} (hF : Function.Injective F.mulVec)
    (y : n → ℝ) (β : p → ℝ) :
    glsResidualSq Ψ F y β = glsResidualSq Ψ F y (glsEstimator Ψ F y) ↔
      β = glsEstimator Ψ F y := by
  rw [glsResidualSq_eq_add_quadForm hΨ hF y β, add_eq_left]
  refine ⟨fun h0 ↦ ?_, fun hβ ↦ by simp [hβ]⟩
  by_contra hne
  have hpos : 0 < (β - glsEstimator Ψ F y) ⬝ᵥ (glsGramMatrix Ψ F *ᵥ (β - glsEstimator Ψ F y)) := by
    simpa using (posDef_glsGramMatrix hΨ hF).dotProduct_mulVec_pos (sub_ne_zero.mpr hne)
  linarith

/-- If $\Psi$ is positive semidefinite, then the Mahalanobis residual quadratic form
$Q(\Psi, F, y, \beta)$ is nonnegative for every $\beta$. -/
theorem glsResidualSq_nonneg [Fintype p] {Ψ : Matrix n n ℝ}
    (hΨ : Ψ.PosSemidef) (F : Matrix n p ℝ) (y : n → ℝ) (β : p → ℝ) :
    0 ≤ glsResidualSq Ψ F y β := by
  simpa [glsResidualSq_def] using hΨ.inv.dotProduct_mulVec_nonneg (y - F *ᵥ β)

/-- If $\Psi$ is positive semidefinite, then the profile MLE variance estimator
$\hat{\sigma}^2(\Psi, F, y)$ is nonnegative. -/
theorem glsVarianceMLE_nonneg [Fintype p] [DecidableEq p]
    {Ψ : Matrix n n ℝ} (hΨ : Ψ.PosSemidef) (F : Matrix n p ℝ) (y : n → ℝ) :
    0 ≤ glsVarianceMLE Ψ F y := by
  rw [glsVarianceMLE_def]
  exact mul_nonneg (by positivity) (glsResidualSq_nonneg hΨ F y (glsEstimator Ψ F y))

/-- Relation between the full and concentrated Gaussian log-likelihood objectives at the profile
maximizer $\hat{\sigma}^2 = |n|^{-1} q$ when $|n| > 0$ and $q > 0$:
$\mathcal{L}_N(\Psi, q, \hat{\sigma}^2) =
\mathcal{L}_N^{\mathrm{conc}}(\Psi, \hat{\sigma}^2) - |n|$. -/
theorem gaussianProfileLogLik_at_mle [Nonempty n]
    (Ψ : Matrix n n ℝ) {q : ℝ} (hq : 0 < q) :
    gaussianProfileLogLik Ψ q ((Fintype.card n : ℝ)⁻¹ * q) =
      gaussianConcLogLik Ψ ((Fintype.card n : ℝ)⁻¹ * q) - (Fintype.card n : ℝ) := by
  have hN : (0 : ℝ) < Fintype.card n := Nat.cast_pos.mpr Fintype.card_pos
  rw [gaussianProfileLogLik_def, gaussianConcLogLik_def]
  congr 1
  field_simp

private lemma gaussianProfileLogLik_mle_sub [Nonempty n]
    (Ψ : Matrix n n ℝ) {q σSq : ℝ} (hq : 0 < q) (hσ : 0 < σSq) :
    gaussianProfileLogLik Ψ q ((Fintype.card n : ℝ)⁻¹ * q) - gaussianProfileLogLik Ψ q σSq =
      (Fintype.card n : ℝ) *
        (((Fintype.card n : ℝ)⁻¹ * q) / σSq - 1 -
          Real.log (((Fintype.card n : ℝ)⁻¹ * q) / σSq)) := by
  have hN : (0 : ℝ) < Fintype.card n := Nat.cast_pos.mpr Fintype.card_pos
  have hmle : 0 < (Fintype.card n : ℝ)⁻¹ * q := by positivity
  rw [gaussianProfileLogLik_at_mle Ψ hq, gaussianConcLogLik_def,
    gaussianProfileLogLik_def, Real.log_div hmle.ne' hσ.ne']
  have hdiv : q / σSq = (Fintype.card n : ℝ) * (((Fintype.card n : ℝ)⁻¹ * q) / σSq) := by
    field_simp
  rw [hdiv]
  ring

/-- Global maximization of the Gaussian log-likelihood over $\sigma^2 > 0$ at
$\hat{\sigma}^2 = |n|^{-1} q$ when $|n| > 0$ and $q > 0$. -/
theorem gaussianProfileLogLik_le_at_mle [Nonempty n]
    (Ψ : Matrix n n ℝ) {q σSq : ℝ} (hq : 0 < q) (hσ : 0 < σSq) :
    gaussianProfileLogLik Ψ q σSq ≤ gaussianProfileLogLik Ψ q ((Fintype.card n : ℝ)⁻¹ * q) := by
  have hN : (0 : ℝ) < Fintype.card n := Nat.cast_pos.mpr Fintype.card_pos
  set t := ((Fintype.card n : ℝ)⁻¹ * q) / σSq
  have ht : 0 < t := by positivity
  have hlog : Real.log t ≤ t - 1 := Real.log_le_sub_one_of_pos ht
  have hdiff := gaussianProfileLogLik_mle_sub Ψ hq hσ
  have hnn : 0 ≤ (Fintype.card n : ℝ) * (t - 1 - Real.log t) :=
    mul_nonneg hN.le (by linarith)
  linarith

/-- Unique maximization of the Gaussian log-likelihood over $\sigma^2 > 0$: equality holds at
$\sigma^2 > 0$ if and only if $\sigma^2 = |n|^{-1} q$. -/
theorem gaussianProfileLogLik_eq_at_mle_iff [Nonempty n]
    (Ψ : Matrix n n ℝ) {q σSq : ℝ} (hq : 0 < q) (hσ : 0 < σSq) :
    gaussianProfileLogLik Ψ q σSq =
      gaussianProfileLogLik Ψ q ((Fintype.card n : ℝ)⁻¹ * q) ↔
      σSq = (Fintype.card n : ℝ)⁻¹ * q := by
  have hN : (0 : ℝ) < Fintype.card n := Nat.cast_pos.mpr Fintype.card_pos
  set mle := (Fintype.card n : ℝ)⁻¹ * q
  have hmle : 0 < mle := by positivity
  set t := mle / σSq
  have ht : 0 < t := by positivity
  have hdiff := gaussianProfileLogLik_mle_sub Ψ hq hσ
  refine ⟨fun heq ↦ ?_, fun h ↦ by rw [h]⟩
  have hzero : (Fintype.card n : ℝ) * (t - 1 - Real.log t) = 0 := by linarith
  have htlog : Real.log t = t - 1 := by
    rcases mul_eq_zero.mp hzero with hN0 | hsub
    · linarith
    · linarith
  have ht1 : t = 1 := by by_contra hne; linarith [Real.log_lt_sub_one_of_pos ht hne]
  exact ((div_eq_one_iff_eq hσ.ne').mp ht1).symm

/-- When $|n| > 0$ and the GLS residual quadratic form is strictly positive, the profile MLE
variance $\hat{\sigma}^2(\Psi, F, y)$ maximizes the Gaussian log-likelihood over all
$\sigma^2 > 0$. -/
theorem gaussianProfileLogLik_le_glsVarianceMLE [Nonempty n] [Fintype p] [DecidableEq p]
    (Ψ : Matrix n n ℝ) (F : Matrix n p ℝ) (y : n → ℝ)
    (hq : 0 < glsResidualSq Ψ F y (glsEstimator Ψ F y)) {σSq : ℝ} (hσ : 0 < σSq) :
    gaussianProfileLogLik Ψ (glsResidualSq Ψ F y (glsEstimator Ψ F y)) σSq ≤
      gaussianProfileLogLik Ψ (glsResidualSq Ψ F y (glsEstimator Ψ F y))
        (glsVarianceMLE Ψ F y) := by
  rw [glsVarianceMLE_def]
  exact gaussianProfileLogLik_le_at_mle Ψ hq hσ

/-- Unique maximization of the Gaussian profile log-likelihood at `ProbabilityTheory.glsVarianceMLE`
over all $\sigma^2 > 0$. -/
theorem gaussianProfileLogLik_eq_glsVarianceMLE_iff [Nonempty n] [Fintype p] [DecidableEq p]
    (Ψ : Matrix n n ℝ) (F : Matrix n p ℝ) (y : n → ℝ)
    (hq : 0 < glsResidualSq Ψ F y (glsEstimator Ψ F y)) {σSq : ℝ} (hσ : 0 < σSq) :
    gaussianProfileLogLik Ψ (glsResidualSq Ψ F y (glsEstimator Ψ F y)) σSq =
      gaussianProfileLogLik Ψ (glsResidualSq Ψ F y (glsEstimator Ψ F y))
        (glsVarianceMLE Ψ F y) ↔
      σSq = glsVarianceMLE Ψ F y := by
  rw [glsVarianceMLE_def]
  exact gaussianProfileLogLik_eq_at_mle_iff Ψ hq hσ

end GLSNormalEquationsAndProfileMLE

section KrigingInterpolationAndVariance

open scoped Matrix

variable {n p : Type*} [Fintype n] [DecidableEq n]

/-- For a positive definite matrix $\Psi$, multiplying $\Psi^{-1}$ by the $i$-th column of $\Psi$
yields the $i$-th standard basis vector $e_i$. -/
theorem inv_mulVec_col_eq_single {Ψ : Matrix n n ℝ} (hΨ : Ψ.PosDef) (i : n) :
    Ψ⁻¹ *ᵥ Ψ.col i = Pi.single i 1 := by
  have hcol : Ψ.col i = Ψ *ᵥ Pi.single i 1 := by
    ext j
    simp [Matrix.mulVec_single]
  rw [hcol, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hΨ.det_pos.ne'.isUnit, Matrix.one_mulVec]

/-- At any training site $i \in n$, the universal kriging trend-discrepancy vector vanishes:
$g(\Psi, F, F_{i, \cdot}, \Psi_{\cdot, i}) = 0$. -/
theorem krigingDiscrepancy_col_eq_zero {Ψ : Matrix n n ℝ}
    (hΨ : Ψ.PosDef) (F : Matrix n p ℝ) (i : n) :
    krigingDiscrepancy Ψ F (F.row i) (Ψ.col i) = 0 := by
  rw [krigingDiscrepancy_def, inv_mulVec_col_eq_single hΨ i]
  ext k
  simp [Matrix.mulVec_single]

/-- Exact interpolation of the universal kriging BLUP predictive mean at every training site
$i \in n$: $\mu_{\mathrm{UK}}(\Psi, F, y, F_{i, \cdot}, \Psi_{\cdot, i}) = y_i$. -/
theorem krigingMean_col_eq [Fintype p] [DecidableEq p]
    {Ψ : Matrix n n ℝ} (hΨ : Ψ.PosDef) (F : Matrix n p ℝ) (y : n → ℝ) (i : n) :
    krigingMean Ψ F y (F.row i) (Ψ.col i) = y i := by
  have hdual : krigingDualWeights Ψ F y ⬝ᵥ Ψ.col i = y i - F.row i ⬝ᵥ glsEstimator Ψ F y := by
    have hvec : Ψ.col i ᵥ* Ψ⁻¹ = Pi.single i 1 := by
      rw [← Matrix.mulVec_transpose, (hΨ.inv.isHermitian.isSymm.eq : (Ψ⁻¹)ᵀ = Ψ⁻¹),
        inv_mulVec_col_eq_single hΨ i]
    calc
      krigingDualWeights Ψ F y ⬝ᵥ Ψ.col i =
          Ψ.col i ⬝ᵥ (Ψ⁻¹ *ᵥ (y - F *ᵥ glsEstimator Ψ F y)) := by
        rw [dotProduct_comm, krigingDualWeights_def]
      _ = (Ψ.col i ᵥ* Ψ⁻¹) ⬝ᵥ (y - F *ᵥ glsEstimator Ψ F y) := by
        rw [Matrix.dotProduct_mulVec]
      _ = y i - F.row i ⬝ᵥ glsEstimator Ψ F y := by
        rw [hvec, single_dotProduct, one_mul, Pi.sub_apply]
        rfl
  rw [krigingMean_def, hdual, dotProduct_comm (glsEstimator Ψ F y) (F.row i)]
  ring

/-- Exact vanishing of the universal kriging BLUP predictive variance at every training site
$i \in n$:
$\Sigma_{\mathrm{UK}}(\Psi, F, \sigma^2, \Psi_{i, i}, F_{i, \cdot}, \Psi_{\cdot, i}) = 0$. -/
theorem krigingVariance_col_eq_zero [Fintype p] [DecidableEq p]
    {Ψ : Matrix n n ℝ} (hΨ : Ψ.PosDef) (F : Matrix n p ℝ) (σSq : ℝ) (i : n) :
    krigingVariance Ψ F σSq (Ψ i i) (F.row i) (Ψ.col i) = 0 := by
  rw [krigingVariance_def, inv_mulVec_col_eq_single hΨ i, krigingDiscrepancy_col_eq_zero hΨ F i,
    dotProduct_single, mul_one, Matrix.col_apply, sub_self, Matrix.mulVec_zero, zero_dotProduct,
    add_zero, mul_zero]

/-- Nonnegativity of the universal kriging predictive variance when $\sigma^2 \ge 0$, the GLS
dispersion matrix $\Gamma(\Psi, F)$ is positive semidefinite, and the simple-kriging Schur
complement $\psi_0 - \psi^\top \Psi^{-1} \psi$ is nonnegative. -/
theorem krigingVariance_nonneg [Fintype p] [DecidableEq p]
    {Ψ : Matrix n n ℝ} {F : Matrix n p ℝ} {σSq ψ₀ : ℝ} (hσ : 0 ≤ σSq)
    (hΓ : (glsDispersionMatrix Ψ F).PosSemidef) {ψ : n → ℝ}
    (hschur : 0 ≤ ψ₀ - ψ ⬝ᵥ (Ψ⁻¹ *ᵥ ψ)) (f : p → ℝ) :
    0 ≤ krigingVariance Ψ F σSq ψ₀ f ψ := by
  rw [krigingVariance_def]
  have hquad : 0 ≤ krigingDiscrepancy Ψ F f ψ ⬝ᵥ
      (glsDispersionMatrix Ψ F *ᵥ krigingDiscrepancy Ψ F f ψ) := by
    simpa using hΓ.dotProduct_mulVec_nonneg (krigingDiscrepancy Ψ F f ψ)
  exact mul_nonneg hσ (add_nonneg hschur hquad)

/-- Schur complement nonnegativity for an augmented $(n + 1) \times (n + 1)$ covariance block
matrix: if $\Psi$ is positive definite and
$\begin{psmallmatrix} \Psi & \psi \\ \psi^\top & \psi_0 \end{psmallmatrix}$ is positive
semidefinite, then $0 \le \psi_0 - \psi^\top \Psi^{-1} \psi$. -/
theorem schurComplement_nonneg_of_fromBlocks_posSemidef
    {Ψ : Matrix n n ℝ} (hΨ : Ψ.PosDef) {ψ : n → ℝ} {ψ₀ : ℝ}
    (hblock : (Matrix.fromBlocks Ψ (Matrix.of fun i (_ : Fin 1) ↦ ψ i)
      (Matrix.of fun (_ : Fin 1) j ↦ ψ j) (Matrix.of fun (_ _ : Fin 1) ↦ ψ₀)).PosSemidef) :
    0 ≤ ψ₀ - ψ ⬝ᵥ (Ψ⁻¹ *ᵥ ψ) := by
  set u : n → ℝ := Ψ⁻¹ *ᵥ ψ
  set M := Matrix.fromBlocks Ψ (Matrix.of fun i (_ : Fin 1) ↦ ψ i)
    (Matrix.of fun (_ : Fin 1) j ↦ ψ j) (Matrix.of fun (_ _ : Fin 1) ↦ ψ₀)
  set z : n ⊕ Fin 1 → ℝ := Sum.elim (-u) (fun _ ↦ 1)
  have hz := hblock.dotProduct_mulVec_nonneg z
  have hΨu : Ψ *ᵥ u = ψ := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hΨ.det_pos.ne'.isUnit, Matrix.one_mulVec]
  have hcol1 : (Matrix.of fun i (_ : Fin 1) ↦ ψ i) *ᵥ (fun _ : Fin 1 ↦ (1 : ℝ)) = ψ := by
    ext i
    simp [Matrix.mulVec, dotProduct]
  have hrow1 : (Matrix.of fun (_ : Fin 1) j ↦ ψ j) *ᵥ (-u) = fun _ : Fin 1 ↦ -(ψ ⬝ᵥ u) := by
    ext j
    simp [Matrix.mulVec, dotProduct]
  have hd1 : (Matrix.of fun (_ _ : Fin 1) ↦ ψ₀) *ᵥ (fun _ : Fin 1 ↦ (1 : ℝ)) = fun _ ↦ ψ₀ := by
    ext j
    simp [Matrix.mulVec, dotProduct]
  have hMz : M *ᵥ z = Sum.elim (0 : n → ℝ) (fun _ ↦ -(ψ ⬝ᵥ u) + ψ₀) := by
    rw [Matrix.fromBlocks_mulVec]
    have hl : z ∘ Sum.inl = -u := rfl
    have hr : z ∘ Sum.inr = fun _ ↦ 1 := rfl
    rw [hl, hr, Matrix.mulVec_neg, hΨu, hcol1, hrow1, hd1, neg_add_cancel]
    rfl
  have hdot : star z ⬝ᵥ (M *ᵥ z) = ψ₀ - ψ ⬝ᵥ u := by
    rw [star_trivial, hMz]
    simp only [z, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply,
      mul_zero, Finset.sum_const_zero, zero_add, Fin.sum_univ_one, one_mul]
    ring
  linarith

/-- Nonnegativity of the universal kriging predictive variance directly from positive
definiteness of $\Psi$, injectivity of $F$, and positive semidefiniteness of the augmented
covariance block matrix. -/
theorem krigingVariance_nonneg_of_fromBlocks_posSemidef [Fintype p] [DecidableEq p]
    {Ψ : Matrix n n ℝ} (hΨ : Ψ.PosDef) {F : Matrix n p ℝ}
    (hF : Function.Injective F.mulVec) {σSq ψ₀ : ℝ} (hσ : 0 ≤ σSq) {ψ : n → ℝ}
    (hblock : (Matrix.fromBlocks Ψ (Matrix.of fun i (_ : Fin 1) ↦ ψ i)
      (Matrix.of fun (_ : Fin 1) j ↦ ψ j)
      (Matrix.of fun (_ _ : Fin 1) ↦ ψ₀)).PosSemidef) (f : p → ℝ) :
    0 ≤ krigingVariance Ψ F σSq ψ₀ f ψ :=
  krigingVariance_nonneg hσ (posDef_glsDispersionMatrix hΨ hF).posSemidef
    (schurComplement_nonneg_of_fromBlocks_posSemidef hΨ hblock) f

end KrigingInterpolationAndVariance

section ConcreteKrigingWitness

private def twoNodeConstDesign : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of fun _ _ ↦ 1

private def twoNodeSampleObs : Fin 2 → ℝ :=
  ![1, 3]

@[simp, grind =]
private lemma twoNodeSampleObs_zero : twoNodeSampleObs 0 = 1 := rfl

@[simp, grind =]
private lemma twoNodeSampleObs_one : twoNodeSampleObs 1 = 3 := rfl

/-- Injectivity of $v \mapsto Fv$ for the constant-trend design matrix
$F = \begin{psmallmatrix} 1 \\ 1 \end{psmallmatrix} \in \mathbb{R}^{2 \times 1}$. -/
theorem injective_mulVec_const_fin_two :
    Function.Injective (Matrix.of (fun (_ : Fin 2) (_ : Fin 1) ↦ (1 : ℝ))).mulVec := by
  intro u v huv
  ext j
  fin_cases j
  have h0 := congrFun huv 0
  simpa [Matrix.mulVec, dotProduct] using h0

/-- Evaluation of the GLS precision Gram matrix $G(I_2, F) = (2)$ for
$F = \begin{psmallmatrix} 1 \\ 1 \end{psmallmatrix} \in \mathbb{R}^{2 \times 1}$. -/
theorem glsGramMatrix_one_const_fin_two :
    glsGramMatrix (1 : Matrix (Fin 2) (Fin 2) ℝ)
      (Matrix.of fun (_ : Fin 2) (_ : Fin 1) ↦ (1 : ℝ)) =
      Matrix.of fun _ _ ↦ 2 := by
  ext i j
  fin_cases i
  fin_cases j
  simp [glsGramMatrix_apply, Matrix.mul_apply]

/-- Evaluation of the GLS trend estimator $\hat{\beta}(I_2, F, y) = (2)$ on two training nodes with
$F = \begin{psmallmatrix} 1 \\ 1 \end{psmallmatrix}$ and $y = (1, 3)^\top$. -/
theorem glsEstimator_one_const_fin_two :
    glsEstimator (1 : Matrix (Fin 2) (Fin 2) ℝ)
      (Matrix.of fun (_ : Fin 2) (_ : Fin 1) ↦ (1 : ℝ)) ![1, 3] =
      fun _ ↦ 2 := by
  have hpos : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef := Matrix.PosDef.one
  have hnorm := glsGramMatrix_mulVec_glsEstimator hpos injective_mulVec_const_fin_two
    twoNodeSampleObs
  rw [glsGramMatrix_one_const_fin_two, inv_one, Matrix.one_mulVec] at hnorm
  ext j
  fin_cases j
  have h0 := congrFun hnorm 0
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.transpose_apply, twoNodeSampleObs_zero, twoNodeSampleObs_one] at h0
  exact (by linarith :
    glsEstimator (1 : Matrix (Fin 2) (Fin 2) ℝ)
      (Matrix.of fun (_ : Fin 2) (_ : Fin 1) ↦ (1 : ℝ)) twoNodeSampleObs 0 = 2)

private lemma krigingDualWeights_one_const_fin_two_zero :
    krigingDualWeights (1 : Matrix (Fin 2) (Fin 2) ℝ)
      (Matrix.of fun (_ : Fin 2) (_ : Fin 1) ↦ (1 : ℝ)) ![1, 3] 0 = -1 := by
  rw [krigingDualWeights_def, glsEstimator_one_const_fin_two, inv_one, Matrix.one_mulVec]
  simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.of_apply,
    Matrix.cons_val_zero]
  norm_num

private lemma krigingDualWeights_one_const_fin_two_one :
    krigingDualWeights (1 : Matrix (Fin 2) (Fin 2) ℝ)
      (Matrix.of fun (_ : Fin 2) (_ : Fin 1) ↦ (1 : ℝ)) ![1, 3] 1 = 1 := by
  rw [krigingDualWeights_def, glsEstimator_one_const_fin_two, inv_one, Matrix.one_mulVec]
  simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.of_apply,
    Matrix.cons_val_one, Matrix.cons_val_zero]
  norm_num

/-- Full vector evaluation of the dual kriging weights $\hat{\alpha}(I_2, F, y) = (-1, 1)^\top$ for
$F = \begin{psmallmatrix} 1 \\ 1 \end{psmallmatrix}$ and $y = (1, 3)^\top$. -/
theorem krigingDualWeights_one_const_fin_two :
    krigingDualWeights (1 : Matrix (Fin 2) (Fin 2) ℝ)
      (Matrix.of fun (_ : Fin 2) (_ : Fin 1) ↦ (1 : ℝ)) ![1, 3] = ![-1, 1] := by
  ext i
  fin_cases i
  · simpa using krigingDualWeights_one_const_fin_two_zero
  · simpa using krigingDualWeights_one_const_fin_two_one

/-- Nonzero dual kriging weights $\hat{\alpha}(I_2, F, y) = (-1, 1)^\top \ne 0$ for
$F = \begin{psmallmatrix} 1 \\ 1 \end{psmallmatrix}$ and $y = (1, 3)^\top$. -/
theorem krigingDualWeights_one_const_fin_two_ne_zero :
    krigingDualWeights (1 : Matrix (Fin 2) (Fin 2) ℝ)
      (Matrix.of fun (_ : Fin 2) (_ : Fin 1) ↦ (1 : ℝ)) ![1, 3] ≠ 0 := by
  intro h0
  have hval := congrFun h0 0
  rw [krigingDualWeights_one_const_fin_two_zero, Pi.zero_apply] at hval
  norm_num at hval

/-- Evaluation of the profile MLE variance $\hat{\sigma}^2(I_2, F, y) = 1$ for
$F = \begin{psmallmatrix} 1 \\ 1 \end{psmallmatrix}$ and $y = (1, 3)^\top$. -/
theorem glsVarianceMLE_one_const_fin_two :
    glsVarianceMLE (1 : Matrix (Fin 2) (Fin 2) ℝ)
      (Matrix.of fun (_ : Fin 2) (_ : Fin 1) ↦ (1 : ℝ)) ![1, 3] = 1 := by
  rw [glsVarianceMLE_def, glsResidualSq_def, glsEstimator_one_const_fin_two, inv_one,
    Matrix.one_mulVec]
  simp only [Fintype.card_fin, dotProduct, Fin.sum_univ_two, Pi.sub_apply, Matrix.mulVec,
    Fin.sum_univ_one, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

/-- Exact reproduction of $y_0 = 1$ at training node $0$ for $\Psi = I_2$,
$F = \begin{psmallmatrix} 1 \\ 1 \end{psmallmatrix}$, and $y = (1, 3)^\top$. -/
theorem krigingMean_one_const_fin_two_zero :
    krigingMean (1 : Matrix (Fin 2) (Fin 2) ℝ)
      (Matrix.of fun (_ : Fin 2) (_ : Fin 1) ↦ (1 : ℝ)) ![1, 3]
      ((Matrix.of fun (_ : Fin 2) (_ : Fin 1) ↦ (1 : ℝ)).row 0)
      ((1 : Matrix (Fin 2) (Fin 2) ℝ).col 0) = 1 := by
  rw [krigingMean_col_eq Matrix.PosDef.one
    (Matrix.of fun (_ : Fin 2) (_ : Fin 1) ↦ (1 : ℝ)) ![1, 3] 0]
  rfl

/-- Exact reproduction of $y_1 = 3$ at training node $1$ for $\Psi = I_2$,
$F = \begin{psmallmatrix} 1 \\ 1 \end{psmallmatrix}$, and $y = (1, 3)^\top$. -/
theorem krigingMean_one_const_fin_two_one :
    krigingMean (1 : Matrix (Fin 2) (Fin 2) ℝ)
      (Matrix.of fun (_ : Fin 2) (_ : Fin 1) ↦ (1 : ℝ)) ![1, 3]
      ((Matrix.of fun (_ : Fin 2) (_ : Fin 1) ↦ (1 : ℝ)).row 1)
      ((1 : Matrix (Fin 2) (Fin 2) ℝ).col 1) = 3 := by
  rw [krigingMean_col_eq Matrix.PosDef.one
    (Matrix.of fun (_ : Fin 2) (_ : Fin 1) ↦ (1 : ℝ)) ![1, 3] 1]
  rfl

/-- Genuine nontrivial two-node witness instantiating universal kriging with positive definite
covariance, injective trend design matrix, nonzero dual kriging weights, strictly positive profile
variance MLE, and exact training-node interpolation with zero predictive variance. -/
theorem exists_nontrivial_universalKriging_witness :
    ∃ (n : Type) (_ : Nontrivial n) (_ : Fintype n) (_ : DecidableEq n)
      (Ψ : Matrix n n ℝ) (F : Matrix n (Fin 1) ℝ) (y : n → ℝ),
      Ψ.PosDef ∧ Function.Injective F.mulVec ∧
      krigingDualWeights Ψ F y ≠ 0 ∧ 0 < glsVarianceMLE Ψ F y ∧
      (∀ i : n, krigingMean Ψ F y (F.row i) (Ψ.col i) = y i) ∧
      (∀ i : n, krigingVariance Ψ F (glsVarianceMLE Ψ F y) (Ψ i i) (F.row i) (Ψ.col i) = 0) := by
  refine ⟨Fin 2, inferInstance, inferInstance, inferInstance, 1, twoNodeConstDesign,
    twoNodeSampleObs, Matrix.PosDef.one, injective_mulVec_const_fin_two,
    krigingDualWeights_one_const_fin_two_ne_zero, ?_,
    fun i ↦ krigingMean_col_eq Matrix.PosDef.one twoNodeConstDesign twoNodeSampleObs i,
    fun i ↦ krigingVariance_col_eq_zero Matrix.PosDef.one twoNodeConstDesign _ i⟩
  have hmle : glsVarianceMLE (1 : Matrix (Fin 2) (Fin 2) ℝ) twoNodeConstDesign twoNodeSampleObs =
      1 := glsVarianceMLE_one_const_fin_two
  rw [hmle]
  norm_num

end ConcreteKrigingWitness

end ProbabilityTheory
