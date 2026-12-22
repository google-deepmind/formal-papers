module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import TauCeti.Probability.Distributions.Gaussian.Multivariate

import TauCeti.Probability.Distributions.Gaussian.MixedMoments
import TauCeti.Probability.Distributions.Gaussian.OddMoments

/-!
# Isotropic Gaussian Measures, Moment Criteria, and Julier–Uhlmann Sigma-Point Cubature

This module develops foundational Euclidean Gaussian cubature infrastructure:

1. **Isotropic covariance and Gaussian measures**: `PaperLib.Quadrature.isotropicCov`,
   `PaperLib.Quadrature.isotropicGaussianMeasure`, integrability of multivariate polynomials,
   odd-degree moment vanishing, second and fourth directional inner-product moments, and coordinate
   mixed moments.
2. **Cubature rules and degree exactness**: `PaperLib.Quadrature.CubatureRule`, evaluation
   functional `PaperLib.Quadrature.CubatureRule.eval`, central symmetry
   `PaperLib.Quadrature.CubatureRule.IsCentrallySymmetric`, and polynomial exactness
   `PaperLib.Quadrature.CubatureRule.IsExactOfDegree`.
3. **Directional moment criteria**:
   `PaperLib.Quadrature.CubatureRule.isExactOfDegree_three_of_symmetric_moments`,
   `PaperLib.Quadrature.CubatureRule.isExactOfDegree_five_of_symmetric_moments`, proved via
   odd-moment cancellation and quadratic / eight-term fourth-power polarization identities.
4. **Julier–Uhlmann sigma-point cubature rule**: `PaperLib.Quadrature.SigmaPointIdx`,
   `PaperLib.Quadrature.sigmaPointDelta`, `PaperLib.Quadrature.sigmaPointWeight0`,
   `PaperLib.Quadrature.sigmaPointWeight1`, `PaperLib.Quadrature.sigmaPointRule`, degree-`3`
   exactness (`PaperLib.Quadrature.isExactOfDegree_sigmaPointRule`), and degree-`4` sharpness
   witness (`PaperLib.Quadrature.not_isExactOfDegree_four_sigmaPointRule`).

## Main definitions

* `PaperLib.Quadrature.isotropicCov`, `PaperLib.Quadrature.isotropicGaussianMeasure`: isotropic
  covariance matrix $\sigma^2 I_{\iota}$ and centered isotropic Gaussian measure
  $\mathcal{N}(0, \sigma^2 I_{\iota})$.
* `PaperLib.Quadrature.isProbabilityMeasure_isotropicGaussianMeasure`,
  `PaperLib.Quadrature.isGaussian_isotropicGaussianMeasure`: probability and Gaussian measure
  instances for `PaperLib.Quadrature.isotropicGaussianMeasure`.
* `PaperLib.Quadrature.CubatureRule`, `PaperLib.Quadrature.CubatureRule.eval`,
  `PaperLib.Quadrature.CubatureRule.IsCentrallySymmetric`,
  `PaperLib.Quadrature.CubatureRule.IsExactOfDegree`: weighted finite cubature rules, evaluation
  functional, central symmetry, and polynomial degree exactness.
* `PaperLib.Quadrature.SigmaPointIdx`, `PaperLib.Quadrature.sigmaPointDelta`,
  `PaperLib.Quadrature.sigmaPointWeight0`, `PaperLib.Quadrature.sigmaPointWeight1`,
  `PaperLib.Quadrature.sigmaPointRule`: $(2 n + 1)$-point Julier–Uhlmann sigma-point cubature
  rule.

## Main results

* `PaperLib.Quadrature.isotropicCov_def`, `PaperLib.Quadrature.isotropicCov_apply`,
  `PaperLib.Quadrature.isotropicCov_posSemidef`,
  `PaperLib.Quadrature.isotropicGaussianMeasure_def`: definitional, entrywise, and positive
  semidefinite characterizations of isotropic covariance and Gaussian measure.
* `PaperLib.Quadrature.integrable_eval_mvPolynomial_isotropicGaussianMeasure`,
  `PaperLib.Quadrature.integral_prod_pow_isotropicGaussianMeasure_eq_zero_of_odd`: polynomial
  integrability and odd-degree monomial vanishing.
* `PaperLib.Quadrature.integral_inner_sq_isotropicGaussianMeasure`,
  `PaperLib.Quadrature.integral_inner_pow_four_isotropicGaussianMeasure`,
  `PaperLib.Quadrature.integral_coord_mul_isotropicGaussianMeasure`,
  `PaperLib.Quadrature.integral_coord_mul_four_isotropicGaussianMeasure`: directional and
  coordinate second and fourth Gaussian moments.
* `PaperLib.Quadrature.CubatureRule.eval_def`, `PaperLib.Quadrature.CubatureRule.eval_apply`,
  `PaperLib.Quadrature.CubatureRule.eval_const`, `PaperLib.Quadrature.CubatureRule.eval_add`,
  `PaperLib.Quadrature.CubatureRule.eval_smul`, `PaperLib.Quadrature.CubatureRule.eval_neg`,
  `PaperLib.Quadrature.CubatureRule.eval_sub`,
  `PaperLib.Quadrature.CubatureRule.eval_finset_sum`,
  `PaperLib.Quadrature.CubatureRule.isCentrallySymmetric_iff`,
  `PaperLib.Quadrature.CubatureRule.eval_eq_zero_of_odd`,
  `PaperLib.Quadrature.CubatureRule.isExactOfDegree_iff`,
  `PaperLib.Quadrature.CubatureRule.IsExactOfDegree.mono`: linearity, odd-function annihilation,
  and degree monotonicity for cubature rules.
* `PaperLib.Quadrature.CubatureRule.isExactOfDegree_three_of_symmetric_moments`,
  `PaperLib.Quadrature.CubatureRule.isExactOfDegree_five_of_symmetric_moments`: directional
  moment criteria for degree-$3$ and degree-$5$ exactness.
* `PaperLib.Quadrature.card_sigmaPointIdx`, `PaperLib.Quadrature.sigmaPointDelta_def`,
  `PaperLib.Quadrature.sigmaPointWeight0_def`, `PaperLib.Quadrature.sigmaPointWeight1_def`,
  `PaperLib.Quadrature.sigmaPointRule_def`, `PaperLib.Quadrature.sigmaPointRule_nodes_none`,
  `PaperLib.Quadrature.sigmaPointRule_nodes_some`,
  `PaperLib.Quadrature.sigmaPointRule_weights_none`,
  `PaperLib.Quadrature.sigmaPointRule_weights_some`,
  `PaperLib.Quadrature.sum_sigmaPointRule_weights`,
  `PaperLib.Quadrature.isCentrallySymmetric_sigmaPointRule`,
  `PaperLib.Quadrature.isExactOfDegree_sigmaPointRule`,
  `PaperLib.Quadrature.not_isExactOfDegree_four_sigmaPointRule`: node count, parameter
  identities, weight normalization, central symmetry, degree-$3$ exactness, and degree-$4$
  sharpness for the Julier–Uhlmann sigma-point rule.

## References

* A. H. Stroud and D. Secrest, *Gaussian Quadrature Formulas*, Prentice-Hall, 1966.
* P. J. Davis and P. Rabinowitz, *Methods of Numerical Integration*, Academic Press, 1984,
  DOI `10.1016/c2013-0-10566-1`.
* C. F. Dunkl and Y. Xu, *Orthogonal Polynomials of Several Variables*, Cambridge University
  Press, 2014, DOI `10.1017/cbo9781107786134`.
* J. McNamee and F. Stenger, *Construction of fully symmetric numerical integration formulas*,
  Numer. Math. **10** (1967), 327–344, DOI `10.1007/bf02162032`.
* R. Cools, *Constructing cubature formulae: the science behind the art*, Acta Numerica **6**
  (1997), 1–54, DOI `10.1017/s0962492900002701`.
* Martin Bubel, Jochen Schmid, Maximilian Carmesin, Volodymyr Kozachynskyi, Erik Esche, et al.,
  *Cubature-based uncertainty estimation for nonlinear regression models*, arXiv:2409.08756
  (2024) (source licensed under CC BY 4.0).

## Tags

Gaussian cubature, isotropic Gaussian measure, polynomial polarization, sigma-point rule,
numerical integration
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped MatrixOrder InnerProductSpace Nat

namespace PaperLib.Quadrature

/-! ### 1. Isotropic Covariance and Gaussian Measures -/

/-- The isotropic covariance matrix $\sigma^2 I_{\iota}$ on a finite index set $\iota$. -/
@[expose]
def isotropicCov (ι : Type*) [DecidableEq ι] (σ : ℝ) : Matrix ι ι ℝ :=
  (σ ^ 2) • (1 : Matrix ι ι ℝ)

/-- Definitional unfolding of `PaperLib.Quadrature.isotropicCov`. -/
theorem isotropicCov_def (ι : Type*) [DecidableEq ι] (σ : ℝ) :
    isotropicCov ι σ = (σ ^ 2) • (1 : Matrix ι ι ℝ) := by
  rfl

/-- Entrywise evaluation of `PaperLib.Quadrature.isotropicCov`. -/
@[simp, grind =]
theorem isotropicCov_apply {ι : Type*} [DecidableEq ι] (σ : ℝ) (i j : ι) :
    isotropicCov ι σ i j = if i = j then σ ^ 2 else 0 := by
  simp [isotropicCov_def, Matrix.one_apply, mul_ite]

/-- The isotropic covariance matrix $\sigma^2 I_{\iota}$ is positive semidefinite for every
$\sigma \in \mathbb{R}$. -/
theorem isotropicCov_posSemidef (ι : Type*) [DecidableEq ι] (σ : ℝ) :
    (isotropicCov ι σ).PosSemidef := by
  rw [isotropicCov_def]
  exact Matrix.PosSemidef.one.smul (sq_nonneg σ)

/-- The centered isotropic Gaussian probability measure $\mathcal{N}(0, \sigma^2 I_{\iota})$ on
$\mathbb{R}^{\iota} = \mathrm{EuclideanSpace}\,\mathbb{R}\,\iota$. -/
@[expose]
def isotropicGaussianMeasure (ι : Type*) [Fintype ι] [DecidableEq ι] (σ : ℝ) :
    Measure (EuclideanSpace ℝ ι) :=
  ProbabilityTheory.multivariateGaussian 0 (isotropicCov ι σ)

/-- Definitional unfolding of `PaperLib.Quadrature.isotropicGaussianMeasure`. -/
theorem isotropicGaussianMeasure_def (ι : Type*) [Fintype ι] [DecidableEq ι] (σ : ℝ) :
    isotropicGaussianMeasure ι σ =
      ProbabilityTheory.multivariateGaussian 0 (isotropicCov ι σ) := by
  rfl

/-- `PaperLib.Quadrature.isotropicGaussianMeasure` is a probability measure. -/
instance isProbabilityMeasure_isotropicGaussianMeasure (ι : Type*) [Fintype ι] [DecidableEq ι]
    (σ : ℝ) : IsProbabilityMeasure (isotropicGaussianMeasure ι σ) := by
  rw [isotropicGaussianMeasure_def]
  infer_instance

/-- `PaperLib.Quadrature.isotropicGaussianMeasure` is a Gaussian measure. -/
instance isGaussian_isotropicGaussianMeasure (ι : Type*) [Fintype ι] [DecidableEq ι]
    (σ : ℝ) : IsGaussian (isotropicGaussianMeasure ι σ) := by
  rw [isotropicGaussianMeasure_def]
  infer_instance

/-! ### 2. Integrability and Moments of Polynomials and Inner Products -/

/-- Every multivariate polynomial in $d$ variables is integrable against
`PaperLib.Quadrature.isotropicGaussianMeasure`. -/
theorem integrable_eval_mvPolynomial_isotropicGaussianMeasure
    {ι : Type*} [Fintype ι] [DecidableEq ι] (σ : ℝ) (P : MvPolynomial ι ℝ) :
    Integrable (fun x : EuclideanSpace ℝ ι ↦ MvPolynomial.eval (fun k ↦ x k) P)
      (isotropicGaussianMeasure ι σ) := by
  have heq : (fun x : EuclideanSpace ℝ ι ↦ MvPolynomial.eval (fun k ↦ x k) P) =
      fun x ↦ ∑ α ∈ P.support, P.coeff α * ∏ k, x k ^ α k := by
    ext x
    exact MvPolynomial.eval_eq' (fun k ↦ x k) P
  rw [heq, isotropicGaussianMeasure_def]
  refine integrable_finsetSum P.support fun α _ ↦ ?_
  have hmon : Integrable (fun x : EuclideanSpace ℝ ι ↦ ∏ k, x k ^ α k)
      (multivariateGaussian 0 (isotropicCov ι σ)) := by
    simpa only [PiLp.zero_apply, sub_zero] using
      TauCeti.Probability.integrable_prod_pow_sub_multivariateGaussian
        (0 : EuclideanSpace ℝ ι) 0 (isotropicCov ι σ) α
  exact hmon.const_mul (P.coeff α)

/-- Every coordinate monomial of odd total degree has expectation zero under
`PaperLib.Quadrature.isotropicGaussianMeasure`. -/
theorem integral_prod_pow_isotropicGaussianMeasure_eq_zero_of_odd
    {ι : Type*} [Fintype ι] [DecidableEq ι] (σ : ℝ) (n : ι → ℕ)
    (hn : Odd (∑ i, n i)) :
    (∫ x : EuclideanSpace ℝ ι, ∏ i, x i ^ n i ∂(isotropicGaussianMeasure ι σ)) = 0 := by
  rw [isotropicGaussianMeasure_def]
  simpa only [PiLp.zero_apply, sub_zero] using
    TauCeti.Probability.integral_prod_pow_sub_multivariateGaussian_eq_zero_of_odd
      0 (isotropicCov ι σ) n hn

private lemma covarianceBilinDual_toDualMap_isotropicGaussian
    {ι : Type*} [Fintype ι] [DecidableEq ι] (σ : ℝ) (u : EuclideanSpace ℝ ι) :
    covarianceBilinDual (isotropicGaussianMeasure ι σ)
      (InnerProductSpace.toDualMap ℝ (EuclideanSpace ℝ ι) u)
      (InnerProductSpace.toDualMap ℝ (EuclideanSpace ℝ ι) u) =
      σ ^ 2 * ‖u‖ ^ 2 := by
  rw [← covarianceBilin_eq_covarianceBilinDual, isotropicGaussianMeasure_def,
    covarianceBilin_multivariateGaussian (isotropicCov_posSemidef ι σ), isotropicCov_def,
    Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
  congr 1
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [dotProduct, sq]

private lemma integral_inner_pow_two_mul_isotropicGaussianMeasure
    {ι : Type*} [Fintype ι] [DecidableEq ι] (σ : ℝ) (u : EuclideanSpace ℝ ι) (n : ℕ) :
    (∫ x : EuclideanSpace ℝ ι, ⟪x, u⟫_ℝ ^ (2 * n) ∂(isotropicGaussianMeasure ι σ)) =
      (σ ^ 2 * ‖u‖ ^ 2) ^ n * (2 * n - 1 : ℕ)‼ := by
  let L : StrongDual ℝ (EuclideanSpace ℝ ι) :=
    (InnerProductSpace.toDualMap ℝ (EuclideanSpace ℝ ι)).toContinuousLinearMap u
  have hmean : (isotropicGaussianMeasure ι σ)[id] = 0 := by
    rw [isotropicGaussianMeasure_def]
    exact integral_id_multivariateGaussian'
  have hL : ∀ x : EuclideanSpace ℝ ι, L (x - (isotropicGaussianMeasure ι σ)[id]) = ⟪x, u⟫_ℝ := by
    intro x
    rw [hmean, sub_zero]
    simp [L, real_inner_comm]
  have h := IsGaussian.integral_pow_two_mul_sub_dual (isotropicGaussianMeasure ι σ) L n
  change (∫ x : EuclideanSpace ℝ ι, (L (x - (isotropicGaussianMeasure ι σ)[id])) ^ (2 * n)
      ∂(isotropicGaussianMeasure ι σ)) =
    (covarianceBilinDual (isotropicGaussianMeasure ι σ)
      (InnerProductSpace.toDualMap ℝ (EuclideanSpace ℝ ι) u)
      (InnerProductSpace.toDualMap ℝ (EuclideanSpace ℝ ι) u)) ^ n * (2 * n - 1 : ℕ)‼ at h
  simpa only [hL, covarianceBilinDual_toDualMap_isotropicGaussian] using h

/-- Second directional moment of `PaperLib.Quadrature.isotropicGaussianMeasure`:
$\int \langle x, u \rangle^2 \, d\gamma_{\iota, \sigma}(x) = \sigma^2 \|u\|^2$. -/
theorem integral_inner_sq_isotropicGaussianMeasure
    {ι : Type*} [Fintype ι] [DecidableEq ι] (σ : ℝ) (u : EuclideanSpace ℝ ι) :
    (∫ x : EuclideanSpace ℝ ι, ⟪x, u⟫_ℝ ^ 2 ∂(isotropicGaussianMeasure ι σ)) =
      σ ^ 2 * ‖u‖ ^ 2 := by
  simpa using integral_inner_pow_two_mul_isotropicGaussianMeasure σ u 1

/-- Fourth directional moment of `PaperLib.Quadrature.isotropicGaussianMeasure`:
$\int \langle x, u \rangle^4 \, d\gamma_{\iota, \sigma}(x) = 3 \sigma^4 \|u\|^4$. -/
theorem integral_inner_pow_four_isotropicGaussianMeasure
    {ι : Type*} [Fintype ι] [DecidableEq ι] (σ : ℝ) (u : EuclideanSpace ℝ ι) :
    (∫ x : EuclideanSpace ℝ ι, ⟪x, u⟫_ℝ ^ 4 ∂(isotropicGaussianMeasure ι σ)) =
      3 * σ ^ 4 * ‖u‖ ^ 4 := by
  have h := integral_inner_pow_two_mul_isotropicGaussianMeasure σ u 2
  norm_num [Nat.doubleFactorial] at h
  linarith [show (σ ^ 2 * ‖u‖ ^ 2) ^ 2 = σ ^ 4 * ‖u‖ ^ 4 by ring]

/-- Second coordinate moment of `PaperLib.Quadrature.isotropicGaussianMeasure`. -/
theorem integral_coord_mul_isotropicGaussianMeasure
    {ι : Type*} [Fintype ι] [DecidableEq ι] (σ : ℝ) (i j : ι) :
    (∫ x : EuclideanSpace ℝ ι, x i * x j ∂(isotropicGaussianMeasure ι σ)) =
      if i = j then σ ^ 2 else 0 := by
  rw [isotropicGaussianMeasure_def]
  have hcov := covariance_eval_multivariateGaussian (μ := 0) (isotropicCov_posSemidef ι σ) i j
  rw [isotropicCov_apply] at hcov
  have hmemi : MemLp (fun x : EuclideanSpace ℝ ι ↦ x i) 2
      (multivariateGaussian 0 (isotropicCov ι σ)) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' IsGaussian.memLp_two_id
  have hmemj : MemLp (fun x : EuclideanSpace ℝ ι ↦ x j) 2
      (multivariateGaussian 0 (isotropicCov ι σ)) :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).comp_memLp' IsGaussian.memLp_two_id
  rw [covariance_eq_sub hmemi hmemj,
    TauCeti.Probability.integral_eval_multivariateGaussian,
    TauCeti.Probability.integral_eval_multivariateGaussian] at hcov
  simpa using hcov

/-- Fourth coordinate mixed moment of `PaperLib.Quadrature.isotropicGaussianMeasure` via
Isserlis' identity. -/
theorem integral_coord_mul_four_isotropicGaussianMeasure
    {ι : Type*} [Fintype ι] [DecidableEq ι] (σ : ℝ) (i j k l : ι) :
    (∫ x : EuclideanSpace ℝ ι, x i * x j * x k * x l ∂(isotropicGaussianMeasure ι σ)) =
      (if i = j then σ ^ 2 else 0) * (if k = l then σ ^ 2 else 0) +
      (if i = k then σ ^ 2 else 0) * (if j = l then σ ^ 2 else 0) +
      (if i = l then σ ^ 2 else 0) * (if j = k then σ ^ 2 else 0) := by
  rw [isotropicGaussianMeasure_def]
  simpa only [isotropicCov_apply] using
    TauCeti.Probability.integral_mul_mul_mul_multivariateGaussian
      (isotropicCov_posSemidef ι σ) i j k l

private lemma integrable_inner_pow_isotropicGaussianMeasure
    {ι : Type*} [Fintype ι] [DecidableEq ι] (σ : ℝ) (u : EuclideanSpace ℝ ι) (m : ℕ) :
    Integrable (fun x : EuclideanSpace ℝ ι ↦ ⟪x, u⟫_ℝ ^ m)
      (isotropicGaussianMeasure ι σ) := by
  let L : StrongDual ℝ (EuclideanSpace ℝ ι) :=
    (InnerProductSpace.toDualMap ℝ (EuclideanSpace ℝ ι)).toContinuousLinearMap u
  have h := IsGaussian.integrable_prod_clm (isotropicGaussianMeasure ι σ)
    (Finset.univ : Finset (Fin m)) (fun _ ↦ L) (fun _ ↦ 0)
  simpa [L, real_inner_comm] using h

/-! ### 3. Cubature Rules, Symmetry, and Exactness -/

/-- A weighted finite cubature rule on `EuclideanSpace ℝ ι` indexed by `M`. -/
@[ext]
structure CubatureRule (ι M : Type*) where
  /-- Cubature nodes in $\mathbb{R}^{\iota}$. -/
  nodes : M → EuclideanSpace ℝ ι
  /-- Cubature weights associated with each node. -/
  weights : M → ℝ

namespace CubatureRule

/-- Evaluation functional $Q(h) = \sum_{m \in M} w_m h(z^{(m)})$ of a cubature rule. -/
@[expose]
def eval {ι M : Type*} (Q : CubatureRule ι M) [Fintype M] (h : EuclideanSpace ℝ ι → ℝ) : ℝ :=
  ∑ m : M, Q.weights m * h (Q.nodes m)

/-- Definitional unfolding of `PaperLib.Quadrature.CubatureRule.eval` as a functional. -/
theorem eval_def {ι M : Type*} (Q : CubatureRule ι M) [Fintype M] :
    Q.eval = fun h ↦ ∑ m : M, Q.weights m * h (Q.nodes m) := by
  rfl

/-- Application unfolding of `PaperLib.Quadrature.CubatureRule.eval`. -/
@[simp, grind =]
theorem eval_apply {ι M : Type*} (Q : CubatureRule ι M) [Fintype M]
    (h : EuclideanSpace ℝ ι → ℝ) :
    Q.eval h = ∑ m : M, Q.weights m * h (Q.nodes m) := by
  rfl

/-- Evaluation of a constant function scales the total weight. -/
theorem eval_const {ι M : Type*} (Q : CubatureRule ι M) [Fintype M] (c : ℝ) :
    Q.eval (fun _ ↦ c) = (∑ m : M, Q.weights m) * c := by
  simp only [eval_apply, ← Finset.sum_mul]

/-- Additivity of `PaperLib.Quadrature.CubatureRule.eval`. -/
theorem eval_add {ι M : Type*} (Q : CubatureRule ι M) [Fintype M]
    (h₁ h₂ : EuclideanSpace ℝ ι → ℝ) :
    Q.eval (fun x ↦ h₁ x + h₂ x) = Q.eval h₁ + Q.eval h₂ := by
  simp only [eval_apply, mul_add, Finset.sum_add_distrib]

/-- Scalar homogeneity of `PaperLib.Quadrature.CubatureRule.eval`. -/
theorem eval_smul {ι M : Type*} (Q : CubatureRule ι M) [Fintype M]
    (c : ℝ) (h : EuclideanSpace ℝ ι → ℝ) :
    Q.eval (fun x ↦ c * h x) = c * Q.eval h := by
  simp only [eval_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Negation under `PaperLib.Quadrature.CubatureRule.eval`. -/
theorem eval_neg {ι M : Type*} (Q : CubatureRule ι M) [Fintype M]
    (h : EuclideanSpace ℝ ι → ℝ) :
    Q.eval (fun x ↦ -h x) = -Q.eval h := by
  simp only [eval_apply, mul_neg, Finset.sum_neg_distrib]

/-- Difference under `PaperLib.Quadrature.CubatureRule.eval`. -/
theorem eval_sub {ι M : Type*} (Q : CubatureRule ι M) [Fintype M]
    (h₁ h₂ : EuclideanSpace ℝ ι → ℝ) :
    Q.eval (fun x ↦ h₁ x - h₂ x) = Q.eval h₁ - Q.eval h₂ := by
  simp only [eval_apply, mul_sub, Finset.sum_sub_distrib]

/-- Finite-sum linearity of `PaperLib.Quadrature.CubatureRule.eval`. -/
theorem eval_finset_sum {ι M κ : Type*} (Q : CubatureRule ι M) [Fintype M]
    (s : Finset κ) (f : κ → EuclideanSpace ℝ ι → ℝ) :
    Q.eval (fun x ↦ ∑ k ∈ s, f k x) = ∑ k ∈ s, Q.eval (f k) := by
  simp only [eval_apply, Finset.mul_sum]
  exact Finset.sum_comm

/-- A cubature rule is centrally symmetric if composing integrands with negation preserves its
evaluation functional. -/
@[expose]
def IsCentrallySymmetric {ι M : Type*} (Q : CubatureRule ι M) [Fintype M] : Prop :=
  ∀ h : EuclideanSpace ℝ ι → ℝ, Q.eval (fun x ↦ h (-x)) = Q.eval h

/-- Characterization of `PaperLib.Quadrature.CubatureRule.IsCentrallySymmetric`. -/
theorem isCentrallySymmetric_iff {ι M : Type*} (Q : CubatureRule ι M) [Fintype M] :
    Q.IsCentrallySymmetric ↔ ∀ h : EuclideanSpace ℝ ι → ℝ, Q.eval (fun x ↦ h (-x)) = Q.eval h :=
  Iff.rfl

/-- A centrally symmetric cubature rule annihilates every odd function. -/
theorem eval_eq_zero_of_odd {ι M : Type*} (Q : CubatureRule ι M) [Fintype M]
    (hsym : Q.IsCentrallySymmetric) {h : EuclideanSpace ℝ ι → ℝ} (hodd : Function.Odd h) :
    Q.eval h = 0 := by
  have h1 : Q.eval (fun x ↦ h (-x)) = Q.eval h := hsym h
  have h2 : (fun x ↦ h (-x)) = fun x ↦ -h x := funext hodd
  rw [h2, eval_neg] at h1
  linarith

/-- A cubature rule is exact of degree $d$ against a Borel measure $\mu$ if it reproduces the
$\mu$-integral of every multivariate polynomial of total degree at most $d$. -/
@[expose]
def IsExactOfDegree {ι M : Type*} (Q : CubatureRule ι M) [Fintype M]
    (μ : Measure (EuclideanSpace ℝ ι)) (d : ℕ) : Prop :=
  ∀ P : MvPolynomial ι ℝ, P.totalDegree ≤ d →
    Q.eval (fun x ↦ MvPolynomial.eval (fun k ↦ x k) P) =
      ∫ x, MvPolynomial.eval (fun k ↦ x k) P ∂μ

/-- Characterization of `PaperLib.Quadrature.CubatureRule.IsExactOfDegree`. -/
theorem isExactOfDegree_iff {ι M : Type*} (Q : CubatureRule ι M) [Fintype M]
    (μ : Measure (EuclideanSpace ℝ ι)) (d : ℕ) :
    Q.IsExactOfDegree μ d ↔
      ∀ P : MvPolynomial ι ℝ, P.totalDegree ≤ d →
        Q.eval (fun x ↦ MvPolynomial.eval (fun k ↦ x k) P) =
          ∫ x, MvPolynomial.eval (fun k ↦ x k) P ∂μ :=
  Iff.rfl

/-- Degree monotonicity for `PaperLib.Quadrature.CubatureRule.IsExactOfDegree`. -/
theorem IsExactOfDegree.mono {ι M : Type*} {Q : CubatureRule ι M} [Fintype M]
    {μ : Measure (EuclideanSpace ℝ ι)} {d₁ d₂ : ℕ}
    (hQ : Q.IsExactOfDegree μ d₂) (hle : d₁ ≤ d₂) : Q.IsExactOfDegree μ d₁ :=
  fun P hP ↦ hQ P (hP.trans hle)

/-! ### 4. Directional Moment Criteria for Degree-3 and Degree-5 Exactness -/

private lemma prod_pow_eq_multiset_prod {ι : Type*} [Fintype ι]
    (α : ι →₀ ℕ) (x : EuclideanSpace ℝ ι) :
    (∏ i, x i ^ α i) = (α.toMultiset.map fun i ↦ x i).prod := by
  classical
  induction α using Finsupp.induction with
  | zero => simp
  | single_add a n f _ _ ih =>
    rw [Finsupp.toMultiset_add, Multiset.map_add, Multiset.prod_add,
      Finsupp.toMultiset_single, Multiset.map_nsmul, Multiset.map_singleton,
      Multiset.prod_nsmul, Multiset.prod_singleton, ← ih]
    have hmul : (∏ i, x i ^ (Finsupp.single a n + f) i) =
        (∏ i, x i ^ Finsupp.single a n i) * ∏ i, x i ^ f i := by
      simp_rw [add_apply, pow_add, Finset.prod_mul_distrib]
    rw [hmul]
    congr 1
    rw [Finset.prod_eq_single (f := fun i ↦ x.ofLp i ^ (Finsupp.single a n) i) a
      (fun b _ hb ↦ by simp [hb.symm]) (fun ha_mem ↦ (ha_mem (Finset.mem_univ a)).elim),
      Finsupp.single_eq_same]

private lemma isExactOfDegree_isotropicGaussian_of_monomial
    {ι M : Type*} [Fintype ι] [DecidableEq ι] [Fintype M]
    (Q : CubatureRule ι M) (σ : ℝ) (d : ℕ)
    (hmon : ∀ α : ι →₀ ℕ, (∑ k, α k) ≤ d →
      Q.eval (fun x ↦ ∏ k, x k ^ α k) =
        ∫ x, ∏ k, x k ^ α k ∂(isotropicGaussianMeasure ι σ)) :
    Q.IsExactOfDegree (isotropicGaussianMeasure ι σ) d := by
  intro P hP
  have hPeval : (fun x : EuclideanSpace ℝ ι ↦ MvPolynomial.eval (fun k ↦ x k) P) =
      fun x ↦ ∑ α ∈ P.support, P.coeff α * ∏ k, x k ^ α k := by
    ext x
    exact MvPolynomial.eval_eq' (fun k ↦ x k) P
  rw [hPeval, Q.eval_finset_sum]
  have hint : ∀ α ∈ P.support,
      Integrable (fun x : EuclideanSpace ℝ ι ↦ P.coeff α * ∏ k, x k ^ α k)
        (isotropicGaussianMeasure ι σ) := by
    intro α _
    rw [isotropicGaussianMeasure_def]
    have h0 := TauCeti.Probability.integrable_prod_pow_sub_multivariateGaussian
      (0 : EuclideanSpace ℝ ι) 0 (isotropicCov ι σ) α
    simpa only [PiLp.zero_apply, sub_zero] using h0.const_mul (P.coeff α)
  rw [integral_finsetSum P.support hint]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  rw [Q.eval_smul, integral_const_mul]
  congr 1
  refine hmon α ?_
  have hdeg := (MvPolynomial.le_totalDegree hα).trans hP
  rwa [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at hdeg

private lemma monomial_eval_eq_of_odd
    {ι M : Type*} [Fintype ι] [DecidableEq ι] [Fintype M]
    (Q : CubatureRule ι M) (σ : ℝ) (hsym : Q.IsCentrallySymmetric)
    (α : ι →₀ ℕ) (hodd : Odd (∑ k, α k)) :
    Q.eval (fun x ↦ ∏ k, x k ^ α k) =
      ∫ x, ∏ k, x k ^ α k ∂(isotropicGaussianMeasure ι σ) := by
  have hfun_odd : Function.Odd (fun x : EuclideanSpace ℝ ι ↦ ∏ k, x k ^ α k) := by
    intro x
    have hneg : ∀ k : ι, (-x) k ^ α k = (-1 : ℝ) ^ α k * x k ^ α k := fun k ↦ by
      rw [PiLp.neg_apply, neg_eq_neg_one_mul, mul_pow]
    simp_rw [hneg, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hodd.neg_one_pow,
      neg_one_mul]
  rw [Q.eval_eq_zero_of_odd hsym hfun_odd,
    integral_prod_pow_isotropicGaussianMeasure_eq_zero_of_odd σ α hodd]

private lemma monomial_eval_eq_of_zero
    {ι M : Type*} [Fintype ι] [DecidableEq ι] [Fintype M]
    (Q : CubatureRule ι M) (σ : ℝ) (hsum : ∑ m : M, Q.weights m = 1)
    (α : ι →₀ ℕ) (hzero : ∑ k, α k = 0) :
    Q.eval (fun x ↦ ∏ k, x k ^ α k) =
      ∫ x, ∏ k, x k ^ α k ∂(isotropicGaussianMeasure ι σ) := by
  have hα : ∀ k, α k = 0 := fun k ↦
    Finset.sum_eq_zero_iff.mp hzero k (Finset.mem_univ k)
  have hprod : (fun x : EuclideanSpace ℝ ι ↦ ∏ k, x k ^ α k) = fun _ ↦ 1 := by
    ext x
    simp [hα]
  rw [hprod, Q.eval_const, hsum, one_mul, integral_const, probReal_univ, one_smul]

private lemma monomial_eval_eq_of_two
    {ι M : Type*} [Fintype ι] [DecidableEq ι] [Fintype M]
    (Q : CubatureRule ι M) (σ : ℝ)
    (hquad : ∀ u : EuclideanSpace ℝ ι, Q.eval (fun x ↦ ⟪x, u⟫_ℝ ^ 2) = σ ^ 2 * ‖u‖ ^ 2)
    (α : ι →₀ ℕ) (htwo : ∑ k, α k = 2) :
    Q.eval (fun x ↦ ∏ k, x k ^ α k) =
      ∫ x, ∏ k, x k ^ α k ∂(isotropicGaussianMeasure ι σ) := by
  have hcard : α.toMultiset.card = 2 := by
    rw [Finsupp.card_toMultiset, Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
    simpa using htwo
  obtain ⟨i, j, hij⟩ := Multiset.card_eq_two.mp hcard
  have hprod : (fun x : EuclideanSpace ℝ ι ↦ ∏ k, x k ^ α k) = fun x ↦ x i * x j := by
    ext x
    rw [prod_pow_eq_multiset_prod, hij]
    simp
  rw [hprod]
  let e : ι → EuclideanSpace ℝ ι := EuclideanSpace.basisFun ι ℝ
  have hpolar : ∀ x : EuclideanSpace ℝ ι,
      2 * (x i * x j) = ⟪x, e i + e j⟫_ℝ ^ 2 - ⟪x, e i⟫_ℝ ^ 2 - ⟪x, e j⟫_ℝ ^ 2 := by
    intro x
    rw [inner_add_right, EuclideanSpace.inner_basisFun_real, EuclideanSpace.inner_basisFun_real]
    ring
  have hQ : 2 * Q.eval (fun x ↦ x i * x j) =
      σ ^ 2 * ‖e i + e j‖ ^ 2 - σ ^ 2 * ‖e i‖ ^ 2 - σ ^ 2 * ‖e j‖ ^ 2 := by
    rw [← Q.eval_smul 2, show (fun x ↦ 2 * (x i * x j)) =
      fun x ↦ ⟪x, e i + e j⟫_ℝ ^ 2 - ⟪x, e i⟫_ℝ ^ 2 - ⟪x, e j⟫_ℝ ^ 2 from funext hpolar,
      Q.eval_sub, Q.eval_sub, hquad, hquad, hquad]
  have hint2 (u : EuclideanSpace ℝ ι) :
      Integrable (fun x : EuclideanSpace ℝ ι ↦ ⟪x, u⟫_ℝ ^ 2) (isotropicGaussianMeasure ι σ) :=
    integrable_inner_pow_isotropicGaussianMeasure σ u 2
  have hI : 2 * (∫ x : EuclideanSpace ℝ ι, x i * x j ∂(isotropicGaussianMeasure ι σ)) =
      σ ^ 2 * ‖e i + e j‖ ^ 2 - σ ^ 2 * ‖e i‖ ^ 2 - σ ^ 2 * ‖e j‖ ^ 2 := by
    rw [← integral_const_mul, show (fun x : EuclideanSpace ℝ ι ↦ 2 * (x i * x j)) =
      fun x ↦ ((fun y ↦ ⟪y, e i + e j⟫_ℝ ^ 2) - (fun y ↦ ⟪y, e i⟫_ℝ ^ 2)) x -
        ⟪x, e j⟫_ℝ ^ 2 from funext hpolar,
      integral_sub ((hint2 (e i + e j)).sub (hint2 (e i))) (hint2 (e j))]
    simp only [Pi.sub_apply]
    rw [integral_sub (hint2 (e i + e j)) (hint2 (e i)),
      integral_inner_sq_isotropicGaussianMeasure,
      integral_inner_sq_isotropicGaussianMeasure,
      integral_inner_sq_isotropicGaussianMeasure]
  linarith

private lemma monomial_eval_eq_of_four
    {ι M : Type*} [Fintype ι] [DecidableEq ι] [Fintype M]
    (Q : CubatureRule ι M) (σ : ℝ)
    (hquartic : ∀ u : EuclideanSpace ℝ ι,
      Q.eval (fun x ↦ ⟪x, u⟫_ℝ ^ 4) = 3 * σ ^ 4 * ‖u‖ ^ 4)
    (α : ι →₀ ℕ) (hfour : ∑ k, α k = 4) :
    Q.eval (fun x ↦ ∏ k, x k ^ α k) =
      ∫ x, ∏ k, x k ^ α k ∂(isotropicGaussianMeasure ι σ) := by
  have hcard : α.toMultiset.card = 4 := by
    rw [Finsupp.card_toMultiset, Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
    simpa using hfour
  obtain ⟨i, j, k, l, hijkl⟩ := Multiset.card_eq_four.mp hcard
  have hprod : (fun x : EuclideanSpace ℝ ι ↦ ∏ r, x r ^ α r) =
      fun x ↦ x i * x j * x k * x l := by
    ext x
    rw [prod_pow_eq_multiset_prod, hijkl]
    simp [mul_assoc]
  rw [hprod]
  let e : ι → EuclideanSpace ℝ ι := EuclideanSpace.basisFun ι ℝ
  let s : Fin 8 → EuclideanSpace ℝ ι :=
    ![e i + e j + e k + e l, e i + e j + e k - e l,
      e i + e j - e k + e l, e i + e j - e k - e l,
      e i - e j + e k + e l, e i - e j + e k - e l,
      e i - e j - e k + e l, e i - e j - e k - e l]
  let w : Fin 8 → ℝ := ![1, -1, -1, 1, -1, 1, 1, -1]
  have hpolar : ∀ x : EuclideanSpace ℝ ι,
      192 * (x i * x j * x k * x l) = ∑ p : Fin 8, w p * ⟪x, s p⟫_ℝ ^ 4 := by
    intro x
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, s, w, Matrix.cons_val_zero,
      Matrix.cons_val_succ, Matrix.cons_val_fin_one, add_zero, inner_add_right, inner_sub_right]
    simp only [e, EuclideanSpace.inner_basisFun_real]
    ring
  have hQ : 192 * Q.eval (fun x ↦ x i * x j * x k * x l) =
      ∑ p : Fin 8, w p * (3 * σ ^ 4 * ‖s p‖ ^ 4) := by
    rw [← Q.eval_smul 192, show (fun x ↦ 192 * (x i * x j * x k * x l)) =
      fun x ↦ ∑ p : Fin 8, w p * ⟪x, s p⟫_ℝ ^ 4 from funext hpolar, Q.eval_finset_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Q.eval_smul, hquartic]
  have hint4 (p : Fin 8) :
      Integrable (fun x : EuclideanSpace ℝ ι ↦ w p * ⟪x, s p⟫_ℝ ^ 4)
        (isotropicGaussianMeasure ι σ) :=
    (integrable_inner_pow_isotropicGaussianMeasure σ (s p) 4).const_mul (w p)
  have hI : 192 * (∫ x : EuclideanSpace ℝ ι, x i * x j * x k * x l
        ∂(isotropicGaussianMeasure ι σ)) =
      ∑ p : Fin 8, w p * (3 * σ ^ 4 * ‖s p‖ ^ 4) := by
    rw [← integral_const_mul, show (fun x : EuclideanSpace ℝ ι ↦ 192 * (x i * x j * x k * x l)) =
      fun x ↦ ∑ p : Fin 8, w p * ⟪x, s p⟫_ℝ ^ 4 from funext hpolar,
      integral_finsetSum Finset.univ (fun p _ ↦ hint4 p)]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [integral_const_mul, integral_inner_pow_four_isotropicGaussianMeasure]
  linarith

/-- **Directional moment criterion (degree 3)**: any centrally symmetric cubature rule on
$\mathbb{R}^{\iota}$ with weights summing to $1$ that matches the directional second moments
$Q(x \mapsto \langle x, u \rangle^2) = \sigma^2 \|u\|^2$ for all $u \in \mathbb{R}^{\iota}$ is
exact of degree $3$ against $\mathcal{N}(0, \sigma^2 I_{\iota})$. -/
theorem isExactOfDegree_three_of_symmetric_moments
    {ι M : Type*} [Fintype ι] [DecidableEq ι] [Fintype M]
    (Q : CubatureRule ι M) (σ : ℝ)
    (hsym : Q.IsCentrallySymmetric)
    (hsum : ∑ m : M, Q.weights m = 1)
    (hquad : ∀ u : EuclideanSpace ℝ ι, Q.eval (fun x ↦ ⟪x, u⟫_ℝ ^ 2) = σ ^ 2 * ‖u‖ ^ 2) :
    Q.IsExactOfDegree (isotropicGaussianMeasure ι σ) 3 := by
  refine isExactOfDegree_isotropicGaussian_of_monomial Q σ 3 fun α hα ↦ ?_
  rcases Nat.even_or_odd (∑ k, α k) with ⟨m, hm⟩ | hodd
  · have hm_le : m ≤ 1 := by omega
    interval_cases m
    · exact monomial_eval_eq_of_zero Q σ hsum α (by omega)
    · exact monomial_eval_eq_of_two Q σ hquad α (by omega)
  · exact monomial_eval_eq_of_odd Q σ hsym α hodd

/-- **Directional moment criterion (degree 5)**: if in addition to the degree-$3$ hypotheses a
centrally symmetric cubature rule matches the directional fourth moments
$Q(x \mapsto \langle x, u \rangle^4) = 3 \sigma^4 \|u\|^4$ for all $u \in \mathbb{R}^{\iota}$,
then it is exact of degree $5$ against $\mathcal{N}(0, \sigma^2 I_{\iota})$. -/
theorem isExactOfDegree_five_of_symmetric_moments
    {ι M : Type*} [Fintype ι] [DecidableEq ι] [Fintype M]
    (Q : CubatureRule ι M) (σ : ℝ)
    (hsym : Q.IsCentrallySymmetric)
    (hsum : ∑ m : M, Q.weights m = 1)
    (hquad : ∀ u : EuclideanSpace ℝ ι, Q.eval (fun x ↦ ⟪x, u⟫_ℝ ^ 2) = σ ^ 2 * ‖u‖ ^ 2)
    (hquartic : ∀ u : EuclideanSpace ℝ ι,
      Q.eval (fun x ↦ ⟪x, u⟫_ℝ ^ 4) = 3 * σ ^ 4 * ‖u‖ ^ 4) :
    Q.IsExactOfDegree (isotropicGaussianMeasure ι σ) 5 := by
  refine isExactOfDegree_isotropicGaussian_of_monomial Q σ 5 fun α hα ↦ ?_
  rcases Nat.even_or_odd (∑ k, α k) with ⟨m, hm⟩ | hodd
  · have hm_le : m ≤ 2 := by omega
    interval_cases m
    · exact monomial_eval_eq_of_zero Q σ hsum α (by omega)
    · exact monomial_eval_eq_of_two Q σ hquad α (by omega)
    · exact monomial_eval_eq_of_four Q σ hquartic α (by omega)
  · exact monomial_eval_eq_of_odd Q σ hsym α hodd

end CubatureRule

/-! ### 5. Julier–Uhlmann Sigma-Point Cubature Rule -/

/-- Index type of the $(2 n + 1)$-point Julier–Uhlmann sigma-point cubature rule on
$\mathbb{R}^n$: `none` indexes the center node $0$ and `some (i, b)` indexes $\pm \delta e_i$. -/
abbrev SigmaPointIdx (n : ℕ) : Type := Option (Fin n × Bool)

/-- Cardinality of `PaperLib.Quadrature.SigmaPointIdx n` is $2 n + 1$. -/
theorem card_sigmaPointIdx (n : ℕ) : Fintype.card (SigmaPointIdx n) = 2 * n + 1 := by
  simp only [SigmaPointIdx, Fintype.card_option, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool]
  ring

/-- Step radius $\delta = \sqrt{n + \kappa}\,\sigma$ of the Julier–Uhlmann sigma-point rule. -/
@[expose]
def sigmaPointDelta (n : ℕ) (σ κ : ℝ) : ℝ := √((n : ℝ) + κ) * σ

/-- Definitional unfolding of `PaperLib.Quadrature.sigmaPointDelta`. -/
theorem sigmaPointDelta_def (n : ℕ) (σ κ : ℝ) :
    sigmaPointDelta n σ κ = √((n : ℝ) + κ) * σ := by
  rfl

/-- Center weight $w_0 = \frac{\kappa}{n + \kappa}$ of the Julier–Uhlmann sigma-point rule. -/
@[expose]
def sigmaPointWeight0 (n : ℕ) (κ : ℝ) : ℝ := κ / ((n : ℝ) + κ)

/-- Definitional unfolding of `PaperLib.Quadrature.sigmaPointWeight0`. -/
theorem sigmaPointWeight0_def (n : ℕ) (κ : ℝ) :
    sigmaPointWeight0 n κ = κ / ((n : ℝ) + κ) := by
  rfl

/-- Axial weight $w_1 = \frac{1}{2(n + \kappa)}$ of the Julier–Uhlmann sigma-point rule. -/
@[expose]
def sigmaPointWeight1 (n : ℕ) (κ : ℝ) : ℝ := 1 / (2 * ((n : ℝ) + κ))

/-- Definitional unfolding of `PaperLib.Quadrature.sigmaPointWeight1`. -/
theorem sigmaPointWeight1_def (n : ℕ) (κ : ℝ) :
    sigmaPointWeight1 n κ = 1 / (2 * ((n : ℝ) + κ)) := by
  rfl

/-- The $(2 n + 1)$-point Julier–Uhlmann sigma-point cubature rule on $\mathbb{R}^n$ with scale
parameter $\sigma$ and tuning parameter $\kappa$. -/
@[expose]
def sigmaPointRule (n : ℕ) (σ κ : ℝ) : CubatureRule (Fin n) (SigmaPointIdx n) where
  nodes
    | none => 0
    | some (i, b) =>
        if b then sigmaPointDelta n σ κ • EuclideanSpace.single i 1
        else -(sigmaPointDelta n σ κ • EuclideanSpace.single i 1)
  weights
    | none => sigmaPointWeight0 n κ
    | some _ => sigmaPointWeight1 n κ

/-- Definitional unfolding of `PaperLib.Quadrature.sigmaPointRule`. -/
theorem sigmaPointRule_def (n : ℕ) (σ κ : ℝ) :
    sigmaPointRule n σ κ =
      { nodes := fun
          | none => 0
          | some (i, b) =>
              if b then sigmaPointDelta n σ κ • EuclideanSpace.single i 1
              else -(sigmaPointDelta n σ κ • EuclideanSpace.single i 1)
        weights := fun
          | none => sigmaPointWeight0 n κ
          | some _ => sigmaPointWeight1 n κ } := by
  rfl

/-- The center node of `PaperLib.Quadrature.sigmaPointRule` is $0$. -/
@[simp]
theorem sigmaPointRule_nodes_none (n : ℕ) (σ κ : ℝ) :
    (sigmaPointRule n σ κ).nodes none = 0 := by
  rfl

/-- Axial nodes of `PaperLib.Quadrature.sigmaPointRule` are $\pm \delta e_i$. -/
@[simp]
theorem sigmaPointRule_nodes_some (n : ℕ) (σ κ : ℝ) (i : Fin n) (b : Bool) :
    (sigmaPointRule n σ κ).nodes (some (i, b)) =
      if b then sigmaPointDelta n σ κ • EuclideanSpace.single i 1
      else -(sigmaPointDelta n σ κ • EuclideanSpace.single i 1) := by
  rfl

/-- The center weight of `PaperLib.Quadrature.sigmaPointRule` is `sigmaPointWeight0 n κ`. -/
@[simp]
theorem sigmaPointRule_weights_none (n : ℕ) (σ κ : ℝ) :
    (sigmaPointRule n σ κ).weights none = sigmaPointWeight0 n κ := by
  rfl

/-- Each axial weight of `PaperLib.Quadrature.sigmaPointRule` is `sigmaPointWeight1 n κ`. -/
@[simp]
theorem sigmaPointRule_weights_some (n : ℕ) (σ κ : ℝ) (i : Fin n) (b : Bool) :
    (sigmaPointRule n σ κ).weights (some (i, b)) = sigmaPointWeight1 n κ := by
  rfl

/-- The weights of `PaperLib.Quadrature.sigmaPointRule` sum to $1$ whenever $n + \kappa \neq 0$. -/
theorem sum_sigmaPointRule_weights (n : ℕ) (σ κ : ℝ) (h : (n : ℝ) + κ ≠ 0) :
    ∑ m : SigmaPointIdx n, (sigmaPointRule n σ κ).weights m = 1 := by
  rw [Fintype.sum_option, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_bool, sigmaPointRule_weights_none, sigmaPointRule_weights_some,
    sigmaPointWeight0_def, sigmaPointWeight1_def]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

/-- `PaperLib.Quadrature.sigmaPointRule` is centrally symmetric for all parameters
$n, \sigma, \kappa$. -/
theorem isCentrallySymmetric_sigmaPointRule (n : ℕ) (σ κ : ℝ) :
    (sigmaPointRule n σ κ).IsCentrallySymmetric := by
  let negIdx : SigmaPointIdx n ≃ SigmaPointIdx n :=
    { toFun
        | none => none
        | some (i, b) => some (i, !b)
      invFun
        | none => none
        | some (i, b) => some (i, !b)
      left_inv := fun m ↦ by
        rcases m with _ | ⟨i, b⟩
        · rfl
        · cases b <;> rfl
      right_inv := fun m ↦ by
        rcases m with _ | ⟨i, b⟩
        · rfl
        · cases b <;> rfl }
  intro h
  simp only [CubatureRule.eval_apply]
  refine (Fintype.sum_equiv negIdx _ _ fun m ↦ ?_).symm
  rcases m with _ | ⟨i, b⟩
  · simp [negIdx]
  · cases b <;> simp [negIdx]

/-- Whenever $n + \kappa > 0$, the Julier–Uhlmann sigma-point rule is exact of degree $3$ against
$\mathcal{N}(0, \sigma^2 I_n)$. -/
theorem isExactOfDegree_sigmaPointRule (n : ℕ) (σ κ : ℝ) (h : 0 < (n : ℝ) + κ) :
    (sigmaPointRule n σ κ).IsExactOfDegree (isotropicGaussianMeasure (Fin n) σ) 3 := by
  refine (sigmaPointRule n σ κ).isExactOfDegree_three_of_symmetric_moments σ
    (isCentrallySymmetric_sigmaPointRule n σ κ)
    (sum_sigmaPointRule_weights n σ κ h.ne') fun u ↦ ?_
  rw [CubatureRule.eval_apply, Fintype.sum_option, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_bool]
  simp only [sigmaPointRule_nodes_none, inner_zero_left, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, mul_zero, zero_add, sigmaPointRule_weights_some,
    sigmaPointRule_nodes_some, ite_true, Bool.false_eq_true, ite_false]
  have hinner : ∀ i : Fin n,
      ⟪sigmaPointDelta n σ κ • EuclideanSpace.single i (1 : ℝ), u⟫_ℝ =
        sigmaPointDelta n σ κ * u i := fun i ↦ by
    rw [inner_smul_left, EuclideanSpace.inner_single_left, conj_trivial, map_one, one_mul]
  simp only [inner_neg_left, hinner, neg_sq]
  have hsq : ∀ i : Fin n,
      sigmaPointWeight1 n κ * (sigmaPointDelta n σ κ * u i) ^ 2 +
        sigmaPointWeight1 n κ * (sigmaPointDelta n σ κ * u i) ^ 2 =
        (2 * sigmaPointWeight1 n κ * sigmaPointDelta n σ κ ^ 2) * u i ^ 2 := fun i ↦ by
    ring
  simp_rw [hsq, ← Finset.mul_sum, ← EuclideanSpace.real_norm_sq_eq]
  rw [sigmaPointWeight1_def, sigmaPointDelta_def, mul_pow, Real.sq_sqrt h.le]
  have hne : (n : ℝ) + κ ≠ 0 := h.ne'
  field_simp

/-- Degree-$4$ sharpness witness: for $n = 2$, $\sigma = 1$, and $\kappa = 1$, the Julier–Uhlmann
sigma-point rule fails degree-$4$ exactness on $P(x) = x_0^2 x_1^2$. -/
theorem not_isExactOfDegree_four_sigmaPointRule :
    ¬ (sigmaPointRule 2 1 1).IsExactOfDegree (isotropicGaussianMeasure (Fin 2) 1) 4 := by
  intro hexact
  let P : MvPolynomial (Fin 2) ℝ := MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 2
  have hPdeg : P.totalDegree ≤ 4 := by
    have h0 : (MvPolynomial.X (0 : Fin 2) ^ 2 : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 2 :=
      (MvPolynomial.totalDegree_pow _ 2).trans (by simp)
    have h1 : (MvPolynomial.X (1 : Fin 2) ^ 2 : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 2 :=
      (MvPolynomial.totalDegree_pow _ 2).trans (by simp)
    exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add h0 h1)
  have heq := hexact P hPdeg
  have hQ0 : (sigmaPointRule 2 1 1).eval (fun x ↦ MvPolynomial.eval (fun k ↦ x k) P) = 0 := by
    rw [CubatureRule.eval_apply]
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    have hPm : MvPolynomial.eval (fun k ↦ (sigmaPointRule 2 1 1).nodes m k) P = 0 := by
      simp only [P, map_mul, map_pow, MvPolynomial.eval_X]
      rcases m with _ | ⟨i, b⟩
      · simp
      · fin_cases i <;> cases b <;> simp [PiLp.smul_apply]
    rw [hPm, mul_zero]
  have hI1 : (∫ x : EuclideanSpace ℝ (Fin 2),
      MvPolynomial.eval (fun k ↦ x k) P ∂(isotropicGaussianMeasure (Fin 2) 1)) = 1 := by
    have hfn : (fun x : EuclideanSpace ℝ (Fin 2) ↦ MvPolynomial.eval (fun k ↦ x k) P) =
        fun x ↦ x 0 * x 0 * x 1 * x 1 := by
      ext x
      simp [P, pow_two, mul_assoc]
    rw [hfn, integral_coord_mul_four_isotropicGaussianMeasure]
    norm_num
  linarith

end PaperLib.Quadrature

end
