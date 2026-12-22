module

public import PaperLib.Optimization.Conic.SecondOrderCone
public import PaperLib.Probability.Cdf.QuantileConvergence
public import PaperLib.Probability.Decision.RiskMeasure
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Distributions.Gaussian.Quantile

/-!
# Second-Order Cone Reformulation of Linear Gaussian Chance Constraints and Expected Shortfall

This module develops the exact deterministic second-order cone reformulation of linear Gaussian
chance constraints and Gaussian Conditional Value-at-Risk ($\mathrm{CVaR}$, or Expected Shortfall)
under standard Lean axioms, following Boyd and Vandenberghe (*Convex Optimization*, 2004,
Section 4.4.2), Rockafellar and Uryasev (2000), and Shapiro, Dentcheva, and Ruszczyński (*Lectures
on Stochastic Programming*, 2009):

1. **Affine functionals of multivariate and diagonal Gaussian laws**:
   `ChanceConstrained.diagonalCovMatrix` and `ChanceConstrained.diagonalGaussianMeasure`, together
   with pushforward scalar Gaussian laws, exact expectations, exact variances, and Euclidean norm
   standard deviations of affine functionals `fun ξ ↦ c + ⟪a, ξ⟫` under positive-semidefinite
   `ProbabilityTheory.multivariateGaussian m S` and `fun ξ ↦ c ± ∑ i, a i * ξ i` under
   `ChanceConstrained.diagonalGaussianMeasure σ`.
2. **Exact quantile and Lorentz second-order cone chance-constraint equivalences**:
   upper-tail, lower-tail, tightened two-sided box, and centered symmetric interval chance
   constraints for all violation probabilities `η ∈ Set.Ioo (0 : ℝ) 1` across both positive and
   zero variances, Lorentz cone membership in `ProperCone.secondOrderCone` and convexity of the
   feasible set for `η ∈ Set.Ioc (0 : ℝ) (1 / 2)`, and a sharpness counterexample proving
   non-convexity for every `η ∈ Set.Ioo (1 / 2 : ℝ) 1`.
3. **Closed-form Gaussian Expected Shortfall ($\mathrm{CVaR}$) and convex SOCP epigraph**:
   closed-form evaluation `ChanceConstrained.expectedShortfall_gaussianReal` for all `μ : ℝ`,
   `v : ℝ≥0`, and `ϱ ∈ Set.Ioo (0 : ℝ) 1`, affine specializations under multivariate and diagonal
   Gaussian measures, second-order cone epigraph equivalences, and global convexity across the
   entire tail range `ϱ ∈ Set.Ioo (0 : ℝ) 1`.

## Main declarations

- `ChanceConstrained.diagonalCovMatrix`, `ChanceConstrained.diagonalGaussianMeasure`,
  `ChanceConstrained.posSemidef_diagonalCovMatrix`,
  `ChanceConstrained.map_affine_inner_multivariateGaussian`,
  `ChanceConstrained.map_affine_diagonalGaussianMeasure`,
  `ChanceConstrained.variance_affine_inner_multivariateGaussian`,
  `ChanceConstrained.variance_affine_diagonalGaussianMeasure`,
  `ChanceConstrained.sqrt_variance_affine_diagonalGaussianMeasure`.
- `ChanceConstrained.gaussianReal_Iic_ge_iff`, `ChanceConstrained.gaussianReal_Ici_ge_iff`,
  `ChanceConstrained.gaussianReal_Icc_symm_ge_iff`,
  `ChanceConstrained.multivariateGaussian_inner_le_iff`,
  `ChanceConstrained.diagonalGaussianMeasure_sum_le_iff`,
  `ChanceConstrained.diagonalGaussianMeasure_affine_le_iff`,
  `ChanceConstrained.diagonalGaussianMeasure_affine_mem_Icc_iff`,
  `ChanceConstrained.diagonalGaussianMeasure_sum_le_iff_mem_secondOrderCone`,
  `ChanceConstrained.convex_diagonalGaussian_chanceSet`,
  `ChanceConstrained.not_convex_diagonalGaussian_chance_of_gt_half`.
- `ChanceConstrained.integral_Ioi_mul_gaussianPDFReal_zero_one`,
  `ChanceConstrained.expectedShortfall_gaussianReal`,
  `ChanceConstrained.rvExpectedShortfall_multivariateGaussian_affine`,
  `ChanceConstrained.rvExpectedShortfall_diagonalGaussianMeasure_affine`,
  `ChanceConstrained.rvExpectedShortfall_diagonalGaussianMeasure_affine_le_iff_exists_norm_le`,
  `ChanceConstrained.rvExpectedShortfall_diagonalGaussianMeasure_affine_le_iff_mem_secondOrderCone`,
  `ChanceConstrained.convexOn_rvExpectedShortfall_diagonalGaussianMeasure_affine`.

## References

* Vladimir Dvorkin, Ferdinando Fioretto, Pascal Van Hentenryck, Pierre Pinson, Jalal Kazempour,
  *Differentially Private Optimal Power Flow for Distribution Grids*, arXiv:2004.03921 (2020)
  (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped MatrixOrder NNReal RealInnerProductSpace Topology

namespace ChanceConstrained

/-! ### 1. Affine functionals of multivariate and diagonal Gaussian measures -/

section DiagonalGaussian

/-- Diagonal covariance matrix `Matrix.diagonal (fun i ↦ (σ i) ^ 2)` associated with coordinatewise
scale parameters `σ : ι → ℝ`. -/
def diagonalCovMatrix {ι : Type*} [DecidableEq ι] (σ : ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.diagonal fun i ↦ (σ i) ^ 2

/-- Definitional equality for `ChanceConstrained.diagonalCovMatrix`. -/
theorem diagonalCovMatrix_def {ι : Type*} [DecidableEq ι] (σ : ι → ℝ) :
    diagonalCovMatrix σ = Matrix.diagonal fun i ↦ (σ i) ^ 2 := by rfl

/-- Entrywise evaluation of `ChanceConstrained.diagonalCovMatrix`. -/
@[simp, grind =]
theorem diagonalCovMatrix_apply {ι : Type*} [DecidableEq ι] (σ : ι → ℝ) (i j : ι) :
    diagonalCovMatrix σ i j = if i = j then (σ i) ^ 2 else 0 := by
  rw [diagonalCovMatrix_def, Matrix.diagonal_apply]

/-- Every diagonal covariance matrix `diagonalCovMatrix σ` is symmetric positive semidefinite. -/
theorem posSemidef_diagonalCovMatrix {ι : Type*} [DecidableEq ι] (σ : ι → ℝ) :
    (diagonalCovMatrix σ).PosSemidef := by
  rw [diagonalCovMatrix_def, Matrix.posSemidef_diagonal_iff]
  exact fun i ↦ sq_nonneg (σ i)

/-- Centered multivariate Gaussian probability measure
`multivariateGaussian 0 (diagonalCovMatrix σ)` on `EuclideanSpace ℝ ι` with independent coordinate
variances `(σ i) ^ 2`. -/
noncomputable def diagonalGaussianMeasure {ι : Type*} [Fintype ι] [DecidableEq ι] (σ : ι → ℝ) :
    Measure (EuclideanSpace ℝ ι) :=
  multivariateGaussian 0 (diagonalCovMatrix σ)

/-- Definitional equality for `ChanceConstrained.diagonalGaussianMeasure`. -/
theorem diagonalGaussianMeasure_def {ι : Type*} [Fintype ι] [DecidableEq ι] (σ : ι → ℝ) :
    diagonalGaussianMeasure σ = multivariateGaussian 0 (diagonalCovMatrix σ) := by rfl

/-- `diagonalGaussianMeasure σ` is a probability measure on `EuclideanSpace ℝ ι`. -/
instance instIsProbabilityMeasureDiagonalGaussianMeasure {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ : ι → ℝ) : IsProbabilityMeasure (diagonalGaussianMeasure σ) := by
  rw [diagonalGaussianMeasure_def]
  infer_instance

/-- `diagonalGaussianMeasure σ` is a Gaussian measure on `EuclideanSpace ℝ ι`. -/
instance instIsGaussianDiagonalGaussianMeasure {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ : ι → ℝ) : IsGaussian (diagonalGaussianMeasure σ) := by
  rw [diagonalGaussianMeasure_def]
  infer_instance

end DiagonalGaussian

section AffineMoments

variable {ι : Type*} [Fintype ι]

private lemma sum_mul_eq_inner_toLp (a : ι → ℝ) (ξ : EuclideanSpace ℝ ι) :
    ∑ i, a i * ξ i = ⟪WithLp.toLp 2 a, ξ⟫ := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [mul_comm]

private lemma norm_neg_mul_toLp (a σ : ι → ℝ) :
    ‖WithLp.toLp 2 (fun i ↦ -a i * σ i)‖ = ‖WithLp.toLp 2 (fun i ↦ a i * σ i)‖ := by
  have heq : WithLp.toLp 2 (fun i ↦ -a i * σ i) = -WithLp.toLp 2 (fun i ↦ a i * σ i) := by
    ext i
    simp
  rw [heq, norm_neg]

variable [DecidableEq ι]

/-- For a positive-semidefinite matrix `S`, the Euclidean quadratic form `⟪a, S.toEuclideanLin a⟫`
is nonnegative. -/
theorem inner_toEuclideanLin_nonneg {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    (a : EuclideanSpace ℝ ι) : 0 ≤ ⟪a, S.toEuclideanLin a⟫ :=
  (Matrix.isPositive_toEuclideanLin_iff.mpr hS).inner_nonneg_right a

/-- Pushforward law of an affine inner-product functional `fun ξ ↦ c + ⟪a, ξ⟫` under
`multivariateGaussian m S` (`hS : S.PosSemidef`). -/
theorem map_affine_inner_multivariateGaussian (m a : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) (c : ℝ) :
    (multivariateGaussian m S).map (fun ξ ↦ c + ⟪a, ξ⟫) =
      gaussianReal (c + ⟪a, m⟫)
        (NNReal.mk ⟪a, S.toEuclideanLin a⟫ (inner_toEuclideanLin_nonneg hS a)) := by
  have hcomp : (fun ξ : EuclideanSpace ℝ ι ↦ c + ⟪a, ξ⟫) = (fun y : ℝ ↦ c + y) ∘ fun ξ ↦ ⟪a, ξ⟫ :=
    rfl
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop),
    TauCeti.Probability.map_inner_multivariateGaussian m a hS, gaussianReal_map_const_add,
    add_comm ⟪a, m⟫ c]
  congr 1
  exact NNReal.coe_injective (Real.coe_toNNReal _ (inner_toEuclideanLin_nonneg hS a))

/-- Expectation of `fun ξ ↦ ⟪a, ξ⟫` under `multivariateGaussian m S`. -/
theorem integral_inner_multivariateGaussian (m a : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) :
    ∫ ξ, ⟪a, ξ⟫ ∂(multivariateGaussian m S) = ⟪a, m⟫ := by
  simpa using (innerSL ℝ a).integral_comp_id_comm
    (IsGaussian.integrable_id (μ := multivariateGaussian m S))

/-- Expectation of the affine functional `fun ξ ↦ c + ⟪a, ξ⟫` under `multivariateGaussian m S`. -/
theorem integral_affine_inner_multivariateGaussian (m a : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ)
    (c : ℝ) : ∫ ξ, (c + ⟪a, ξ⟫) ∂(multivariateGaussian m S) = c + ⟪a, m⟫ := by
  have hint : Integrable (fun ξ : EuclideanSpace ℝ ι ↦ ⟪a, ξ⟫) (multivariateGaussian m S) :=
    (innerSL ℝ a).integrable_comp (IsGaussian.integrable_id (μ := multivariateGaussian m S))
  rw [integral_add (integrable_const c) hint, integral_const, smul_eq_mul, probReal_univ,
    one_mul, integral_inner_multivariateGaussian]

/-- Variance of `fun ξ ↦ ⟪a, ξ⟫` under `multivariateGaussian m S` (`hS : S.PosSemidef`). -/
theorem variance_inner_multivariateGaussian (m a : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) : Var[fun ξ ↦ ⟪a, ξ⟫; multivariateGaussian m S] =
      ⟪a, S.toEuclideanLin a⟫ := by
  rw [← covariance_self (by fun_prop),
    ← covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id,
    covarianceBilin_multivariateGaussian hS]
  exact (Matrix.inner_toEuclideanCLM S a a).symm

/-- Variance of `fun ξ ↦ c + ⟪a, ξ⟫` under `multivariateGaussian m S` (`hS : S.PosSemidef`). -/
theorem variance_affine_inner_multivariateGaussian (m a : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) (c : ℝ) :
    Var[fun ξ ↦ c + ⟪a, ξ⟫; multivariateGaussian m S] = ⟪a, S.toEuclideanLin a⟫ := by
  rw [variance_const_add (by fun_prop) c, variance_inner_multivariateGaussian m a hS]

/-- Standard deviation of `fun ξ ↦ c + ⟪a, ξ⟫` under `multivariateGaussian m S`
(`hS : S.PosSemidef`). -/
theorem sqrt_variance_affine_inner_multivariateGaussian (m a : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (c : ℝ) :
    √(Var[fun ξ ↦ c + ⟪a, ξ⟫; multivariateGaussian m S]) = √⟪a, S.toEuclideanLin a⟫ := by
  rw [variance_affine_inner_multivariateGaussian m a hS]

/-- The quadratic form of `diagonalCovMatrix σ` at `WithLp.toLp 2 a` equals the squared Euclidean
norm `‖WithLp.toLp 2 (fun i ↦ a i * σ i)‖ ^ 2`. -/
theorem inner_diagonalCovMatrix_toEuclideanLin (σ a : ι → ℝ) :
    ⟪WithLp.toLp 2 a, (diagonalCovMatrix σ).toEuclideanLin (WithLp.toLp 2 a)⟫ =
      ‖WithLp.toLp 2 (fun i ↦ a i * σ i)‖ ^ 2 := by
  have happly : ((diagonalCovMatrix σ).toEuclideanLin (WithLp.toLp 2 a)).ofLp =
      (diagonalCovMatrix σ).mulVec a := by
    simpa only [Matrix.mulVecLin_apply] using
      Matrix.ofLp_toLpLin 2 2 (diagonalCovMatrix σ) (WithLp.toLp 2 a)
  rw [PiLp.norm_sq_eq_of_L2, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Real.norm_eq_abs, sq_abs, RCLike.inner_apply, conj_trivial]
  rw [happly, diagonalCovMatrix_def, Matrix.mulVec_diagonal]
  ring

/-- Pushforward law of `fun ξ ↦ ∑ i, a i * ξ i` under `diagonalGaussianMeasure σ`. -/
theorem map_sum_diagonalGaussianMeasure (σ a : ι → ℝ) :
    (diagonalGaussianMeasure σ).map (fun ξ ↦ ∑ i, a i * ξ i) =
      gaussianReal 0 (NNReal.mk (‖WithLp.toLp 2 (fun i ↦ a i * σ i)‖ ^ 2) (sq_nonneg _)) := by
  have hfun : (fun ξ : EuclideanSpace ℝ ι ↦ ∑ i, a i * ξ i) = fun ξ ↦ 0 + ⟪WithLp.toLp 2 a, ξ⟫ := by
    ext ξ
    rw [zero_add, sum_mul_eq_inner_toLp]
  rw [hfun, diagonalGaussianMeasure_def,
    map_affine_inner_multivariateGaussian 0 (WithLp.toLp 2 a) (posSemidef_diagonalCovMatrix σ) 0,
    inner_zero_right, add_zero]
  congr 1
  exact NNReal.coe_injective (inner_diagonalCovMatrix_toEuclideanLin σ a)

/-- Pushforward law of `fun ξ ↦ c + ∑ i, a i * ξ i` under `diagonalGaussianMeasure σ`. -/
theorem map_affine_diagonalGaussianMeasure (σ a : ι → ℝ) (c : ℝ) :
    (diagonalGaussianMeasure σ).map (fun ξ ↦ c + ∑ i, a i * ξ i) =
      gaussianReal c (NNReal.mk (‖WithLp.toLp 2 (fun i ↦ a i * σ i)‖ ^ 2) (sq_nonneg _)) := by
  have hfun : (fun ξ : EuclideanSpace ℝ ι ↦ c + ∑ i, a i * ξ i) =
      fun ξ ↦ c + ⟪WithLp.toLp 2 a, ξ⟫ := by
    ext ξ
    rw [sum_mul_eq_inner_toLp]
  rw [hfun, diagonalGaussianMeasure_def,
    map_affine_inner_multivariateGaussian 0 (WithLp.toLp 2 a) (posSemidef_diagonalCovMatrix σ) c,
    inner_zero_right, add_zero]
  congr 1
  exact NNReal.coe_injective (inner_diagonalCovMatrix_toEuclideanLin σ a)

/-- Pushforward law of `fun ξ ↦ c - ∑ i, a i * ξ i` under `diagonalGaussianMeasure σ`. -/
theorem map_sub_sum_diagonalGaussianMeasure (σ a : ι → ℝ) (c : ℝ) :
    (diagonalGaussianMeasure σ).map (fun ξ ↦ c - ∑ i, a i * ξ i) =
      gaussianReal c (NNReal.mk (‖WithLp.toLp 2 (fun i ↦ a i * σ i)‖ ^ 2) (sq_nonneg _)) := by
  have hfun : (fun ξ : EuclideanSpace ℝ ι ↦ c - ∑ i, a i * ξ i) =
      fun ξ ↦ c + ∑ i, (-a i) * ξ i := by
    ext ξ
    simp [sub_eq_add_neg, Finset.sum_neg_distrib]
  rw [hfun, map_affine_diagonalGaussianMeasure]
  congr 1
  exact NNReal.coe_injective (by rw [NNReal.coe_mk, NNReal.coe_mk, norm_neg_mul_toLp])

/-- Expectation of `fun ξ ↦ ∑ i, a i * ξ i` under `diagonalGaussianMeasure σ` vanishes. -/
theorem integral_sum_diagonalGaussianMeasure (σ a : ι → ℝ) :
    ∫ ξ, (∑ i, a i * ξ i) ∂(diagonalGaussianMeasure σ) = 0 := by
  simp_rw [sum_mul_eq_inner_toLp, diagonalGaussianMeasure_def,
    integral_inner_multivariateGaussian, inner_zero_right]

/-- Expectation of `fun ξ ↦ c + ∑ i, a i * ξ i` under `diagonalGaussianMeasure σ` equals `c`. -/
theorem integral_affine_diagonalGaussianMeasure (σ a : ι → ℝ) (c : ℝ) :
    ∫ ξ, (c + ∑ i, a i * ξ i) ∂(diagonalGaussianMeasure σ) = c := by
  simp_rw [sum_mul_eq_inner_toLp, diagonalGaussianMeasure_def,
    integral_affine_inner_multivariateGaussian, inner_zero_right, add_zero]

/-- Expectation of `fun ξ ↦ c - ∑ i, a i * ξ i` under `diagonalGaussianMeasure σ` equals `c`. -/
theorem integral_sub_sum_diagonalGaussianMeasure (σ a : ι → ℝ) (c : ℝ) :
    ∫ ξ, (c - ∑ i, a i * ξ i) ∂(diagonalGaussianMeasure σ) = c := by
  have hfun : (fun ξ : EuclideanSpace ℝ ι ↦ c - ∑ i, a i * ξ i) =
      fun ξ ↦ c + ∑ i, (-a i) * ξ i := by
    ext ξ
    simp [sub_eq_add_neg, Finset.sum_neg_distrib]
  rw [hfun, integral_affine_diagonalGaussianMeasure]

/-- Variance of `fun ξ ↦ ∑ i, a i * ξ i` under `diagonalGaussianMeasure σ`. -/
theorem variance_sum_diagonalGaussianMeasure (σ a : ι → ℝ) :
    Var[fun ξ ↦ ∑ i, a i * ξ i; diagonalGaussianMeasure σ] =
      ‖WithLp.toLp 2 (fun i ↦ a i * σ i)‖ ^ 2 := by
  simp_rw [sum_mul_eq_inner_toLp]
  rw [diagonalGaussianMeasure_def,
    variance_inner_multivariateGaussian 0 (WithLp.toLp 2 a) (posSemidef_diagonalCovMatrix σ),
    inner_diagonalCovMatrix_toEuclideanLin]

/-- Variance of `fun ξ ↦ c + ∑ i, a i * ξ i` under `diagonalGaussianMeasure σ`. -/
theorem variance_affine_diagonalGaussianMeasure (σ a : ι → ℝ) (c : ℝ) :
    Var[fun ξ ↦ c + ∑ i, a i * ξ i; diagonalGaussianMeasure σ] =
      ‖WithLp.toLp 2 (fun i ↦ a i * σ i)‖ ^ 2 := by
  rw [variance_const_add (by fun_prop) c, variance_sum_diagonalGaussianMeasure]

/-- Variance of `fun ξ ↦ c - ∑ i, a i * ξ i` under `diagonalGaussianMeasure σ`. -/
theorem variance_sub_sum_diagonalGaussianMeasure (σ a : ι → ℝ) (c : ℝ) :
    Var[fun ξ ↦ c - ∑ i, a i * ξ i; diagonalGaussianMeasure σ] =
      ‖WithLp.toLp 2 (fun i ↦ a i * σ i)‖ ^ 2 := by
  have hfun : (fun ξ : EuclideanSpace ℝ ι ↦ c - ∑ i, a i * ξ i) =
      fun ξ ↦ c + ∑ i, (-a i) * ξ i := by
    ext ξ
    simp [sub_eq_add_neg, Finset.sum_neg_distrib]
  rw [hfun, variance_affine_diagonalGaussianMeasure, norm_neg_mul_toLp]

/-- Standard deviation of `fun ξ ↦ c + ∑ i, a i * ξ i` under `diagonalGaussianMeasure σ`. -/
theorem sqrt_variance_affine_diagonalGaussianMeasure (σ a : ι → ℝ) (c : ℝ) :
    √(Var[fun ξ ↦ c + ∑ i, a i * ξ i; diagonalGaussianMeasure σ]) =
      ‖WithLp.toLp 2 (fun i ↦ a i * σ i)‖ := by
  rw [variance_affine_diagonalGaussianMeasure, Real.sqrt_sq (norm_nonneg _)]

/-- Standard deviation of `fun ξ ↦ c - ∑ i, a i * ξ i` under `diagonalGaussianMeasure σ`. -/
theorem sqrt_variance_sub_sum_diagonalGaussianMeasure (σ a : ι → ℝ) (c : ℝ) :
    √(Var[fun ξ ↦ c - ∑ i, a i * ξ i; diagonalGaussianMeasure σ]) =
      ‖WithLp.toLp 2 (fun i ↦ a i * σ i)‖ := by
  rw [variance_sub_sum_diagonalGaussianMeasure, Real.sqrt_sq (norm_nonneg _)]

end AffineMoments

/-! ### 2. Exact quantile and Lorentz second-order cone reformulation of chance constraints -/

section ChanceReformulation

/-- Exact scalar upper-tail Gaussian chance-constraint equivalence valid for all `m b : ℝ`,
all `v : ℝ≥0` (both `v ≠ 0` and the Dirac case `v = 0`), and all `η ∈ Set.Ioo (0 : ℝ) 1`. -/
theorem gaussianReal_Iic_ge_iff (m b : ℝ) (v : ℝ≥0) {η : ℝ} (hη : η ∈ Set.Ioo (0 : ℝ) 1) :
    1 - η ≤ (gaussianReal m v).real (Set.Iic b) ↔
      stdNormalQuantile (1 - η) * √(v : ℝ) ≤ b - m := by
  rw [← cdf_eq_real]
  rcases eq_or_ne v 0 with rfl | hv
  · rw [TauCeti.Probability.cdf_gaussianReal_zero]
    simp only [NNReal.coe_zero, Real.sqrt_zero, mul_zero, sub_nonneg]
    split_ifs with hmb
    · exact ⟨fun _ ↦ hmb, fun _ ↦ by linarith [hη.1]⟩
    · exact ⟨fun h ↦ False.elim (by linarith [hη.2]), fun h ↦ False.elim (hmb h)⟩
  · have hv_pos : 0 < √(v : ℝ) := Real.sqrt_pos.mpr (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv))
    rw [TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one m hv b]
    conv_rhs =>
      rw [← le_div_iff₀ hv_pos,
        ← (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).le_iff_le,
        cdf_gaussianReal_stdNormalQuantile (sub_pos.mpr hη.2) (sub_lt_self 1 hη.1)]

/-- Exact scalar lower-tail Gaussian chance-constraint equivalence valid for all `m a : ℝ`,
all `v : ℝ≥0`, and all `η ∈ Set.Ioo (0 : ℝ) 1`. -/
theorem gaussianReal_Ici_ge_iff (m a : ℝ) (v : ℝ≥0) {η : ℝ} (hη : η ∈ Set.Ioo (0 : ℝ) 1) :
    1 - η ≤ (gaussianReal m v).real (Set.Ici a) ↔
      stdNormalQuantile (1 - η) * √(v : ℝ) ≤ m - a := by
  have hpre : (fun x : ℝ ↦ -x) ⁻¹' Set.Iic (-a) = Set.Ici a := by
    ext x
    simp
  have hreal : (gaussianReal m v).real (Set.Ici a) = (gaussianReal (-m) v).real (Set.Iic (-a)) := by
    rw [← gaussianReal_map_neg, map_measureReal_apply measurable_neg measurableSet_Iic, hpre]
  rw [hreal, gaussianReal_Iic_ge_iff (-m) (-a) v hη, sub_neg_eq_add, neg_add_eq_sub]

/-- Exact scalar symmetric interval Gaussian chance-constraint equivalence valid for all `m r : ℝ`,
all `v : ℝ≥0`, and all `η ∈ Set.Ioo (0 : ℝ) 1`. -/
theorem gaussianReal_Icc_symm_ge_iff (m r : ℝ) (v : ℝ≥0) {η : ℝ} (hη : η ∈ Set.Ioo (0 : ℝ) 1) :
    1 - η ≤ (gaussianReal m v).real (Set.Icc (m - r) (m + r)) ↔
      stdNormalQuantile (1 - η / 2) * √(v : ℝ) ≤ r := by
  have hq_pos : 0 < stdNormalQuantile (1 - η / 2) := by
    rw [← stdNormalQuantile_one_half]
    exact strictMonoOn_stdNormalQuantile ⟨by norm_num, by norm_num⟩
      ⟨by linarith [hη.2], by linarith [hη.1]⟩ (by linarith [hη.2])
  rcases lt_or_ge r 0 with hr | hr
  · have hemp : Set.Icc (m - r) (m + r) = ∅ := Set.Icc_eq_empty (by linarith)
    rw [hemp, measureReal_empty]
    have hnonneg : 0 ≤ stdNormalQuantile (1 - η / 2) * √(v : ℝ) :=
      mul_nonneg hq_pos.le (Real.sqrt_nonneg _)
    exact ⟨fun h ↦ False.elim (by linarith [hη.2]), fun h ↦ False.elim (by linarith)⟩
  · rcases eq_or_ne v 0 with rfl | hv
    · have hm_mem : m ∈ Set.Icc (m - r) (m + r) := ⟨by linarith, by linarith⟩
      rw [gaussianReal_zero_var, measureReal_def, Measure.dirac_apply_of_mem hm_mem]
      simp only [ENNReal.toReal_one, NNReal.coe_zero, Real.sqrt_zero, mul_zero]
      exact ⟨fun _ ↦ hr, fun _ ↦ by linarith [hη.1]⟩
    · have hv_pos : 0 < √(v : ℝ) :=
        Real.sqrt_pos.mpr (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv))
      have hprob := TauCeti.Probability.measureReal_gaussianReal_eq_cdf_zero_one m hv
        (l := m - r) (r := m + r) (s := Set.Icc (m - r) (m + r)) (by linarith)
        Set.Ioo_subset_Icc_self Subset.rfl
      have hsub1 : (m + r - m) / √(v : ℝ) = r / √(v : ℝ) := by ring
      have hsub2 : (m - r - m) / √(v : ℝ) = -(r / √(v : ℝ)) := by ring
      rw [hprob, hsub1, hsub2, TauCeti.Probability.cdf_gaussianReal_zero_one_neg]
      have hlin : 1 - η ≤ cdf (gaussianReal 0 1) (r / √(v : ℝ)) -
          (1 - cdf (gaussianReal 0 1) (r / √(v : ℝ))) ↔
          1 - η / 2 ≤ cdf (gaussianReal 0 1) (r / √(v : ℝ)) := by
        constructor <;> intro h <;> linarith
      rw [hlin]
      conv_rhs =>
        rw [← le_div_iff₀ hv_pos,
          ← (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).le_iff_le,
          cdf_gaussianReal_stdNormalQuantile (by linarith [hη.2]) (by linarith [hη.1])]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Boyd–Vandenberghe exact reformulation of a multivariate Gaussian linear chance constraint
`1 - η ≤ (multivariateGaussian m S).real {ξ | ⟪a, ξ⟫ ≤ b}` for `hS : S.PosSemidef` and
`η ∈ Set.Ioo (0 : ℝ) 1`. -/
theorem multivariateGaussian_inner_le_iff (m a : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) (b : ℝ) {η : ℝ} (hη : η ∈ Set.Ioo (0 : ℝ) 1) :
    1 - η ≤ (multivariateGaussian m S).real {ξ | ⟪a, ξ⟫ ≤ b} ↔
      stdNormalQuantile (1 - η) * √⟪a, S.toEuclideanLin a⟫ ≤ b - ⟪a, m⟫ := by
  have hmeas : Measurable fun ξ : EuclideanSpace ℝ ι ↦ 0 + ⟪a, ξ⟫ := by fun_prop
  have hreal : (multivariateGaussian m S).real {ξ | ⟪a, ξ⟫ ≤ b} =
      ((multivariateGaussian m S).map (fun ξ ↦ 0 + ⟪a, ξ⟫)).real (Set.Iic b) := by
    rw [map_measureReal_apply hmeas measurableSet_Iic]
    congr 1
    ext ξ
    simp
  rw [hreal, map_affine_inner_multivariateGaussian m a hS 0, zero_add,
    gaussianReal_Iic_ge_iff ⟪a, m⟫ b _ hη, NNReal.coe_mk]

/-- Lower-tail counterpart for `multivariateGaussian m S`:
`1 - η ≤ (multivariateGaussian m S).real {ξ | a₀ ≤ ⟪a, ξ⟫}`. -/
theorem multivariateGaussian_le_inner_iff (m a : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) (a₀ : ℝ) {η : ℝ} (hη : η ∈ Set.Ioo (0 : ℝ) 1) :
    1 - η ≤ (multivariateGaussian m S).real {ξ | a₀ ≤ ⟪a, ξ⟫} ↔
      stdNormalQuantile (1 - η) * √⟪a, S.toEuclideanLin a⟫ ≤ ⟪a, m⟫ - a₀ := by
  have hmeas : Measurable fun ξ : EuclideanSpace ℝ ι ↦ 0 + ⟪a, ξ⟫ := by fun_prop
  have hreal : (multivariateGaussian m S).real {ξ | a₀ ≤ ⟪a, ξ⟫} =
      ((multivariateGaussian m S).map (fun ξ ↦ 0 + ⟪a, ξ⟫)).real (Set.Ici a₀) := by
    rw [map_measureReal_apply hmeas measurableSet_Ici]
    congr 1
    ext ξ
    simp
  rw [hreal, map_affine_inner_multivariateGaussian m a hS 0, zero_add,
    gaussianReal_Ici_ge_iff ⟪a, m⟫ a₀ _ hη, NNReal.coe_mk]

/-- Affine inner-product chance constraint under `multivariateGaussian m S`. -/
theorem multivariateGaussian_affine_inner_le_iff (m a : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) (c b : ℝ) {η : ℝ} (hη : η ∈ Set.Ioo (0 : ℝ) 1) :
    1 - η ≤ (multivariateGaussian m S).real {ξ | c + ⟪a, ξ⟫ ≤ b} ↔
      stdNormalQuantile (1 - η) * √⟪a, S.toEuclideanLin a⟫ ≤ b - (c + ⟪a, m⟫) := by
  have hmeas : Measurable fun ξ : EuclideanSpace ℝ ι ↦ c + ⟪a, ξ⟫ := by fun_prop
  have hreal : (multivariateGaussian m S).real {ξ | c + ⟪a, ξ⟫ ≤ b} =
      ((multivariateGaussian m S).map (fun ξ ↦ c + ⟪a, ξ⟫)).real (Set.Iic b) := by
    rw [map_measureReal_apply hmeas measurableSet_Iic]
    rfl
  rw [hreal, map_affine_inner_multivariateGaussian m a hS c,
    gaussianReal_Iic_ge_iff (c + ⟪a, m⟫) b _ hη, NNReal.coe_mk]

/-- Diagonal Gaussian linear chance-constraint equivalence:
`1 - η ≤ (diagonalGaussianMeasure σ).real {ξ | ∑ i, a i * ξ i ≤ b}` iff
`stdNormalQuantile (1 - η) * ‖WithLp.toLp 2 (fun i ↦ a i * σ i)‖ ≤ b`. -/
theorem diagonalGaussianMeasure_sum_le_iff (σ a : ι → ℝ) (b : ℝ) {η : ℝ}
    (hη : η ∈ Set.Ioo (0 : ℝ) 1) :
    1 - η ≤ (diagonalGaussianMeasure σ).real {ξ | ∑ i, a i * ξ i ≤ b} ↔
      stdNormalQuantile (1 - η) * ‖WithLp.toLp 2 (fun i ↦ a i * σ i)‖ ≤ b := by
  have hmeas : Measurable fun ξ : EuclideanSpace ℝ ι ↦ ∑ i, a i * ξ i := by fun_prop
  have hreal : (diagonalGaussianMeasure σ).real {ξ | ∑ i, a i * ξ i ≤ b} =
      ((diagonalGaussianMeasure σ).map (fun ξ ↦ ∑ i, a i * ξ i)).real (Set.Iic b) := by
    rw [map_measureReal_apply hmeas measurableSet_Iic]
    rfl
  rw [hreal, map_sum_diagonalGaussianMeasure, gaussianReal_Iic_ge_iff 0 b _ hη, sub_zero,
    NNReal.coe_mk, Real.sqrt_sq (norm_nonneg _)]

/-- Lower-tail diagonal Gaussian linear chance-constraint equivalence. -/
theorem diagonalGaussianMeasure_le_sum_iff (σ a : ι → ℝ) (l : ℝ) {η : ℝ}
    (hη : η ∈ Set.Ioo (0 : ℝ) 1) :
    1 - η ≤ (diagonalGaussianMeasure σ).real {ξ | l ≤ ∑ i, a i * ξ i} ↔
      stdNormalQuantile (1 - η) * ‖WithLp.toLp 2 (fun i ↦ a i * σ i)‖ ≤ -l := by
  have hmeas : Measurable fun ξ : EuclideanSpace ℝ ι ↦ ∑ i, a i * ξ i := by fun_prop
  have hreal : (diagonalGaussianMeasure σ).real {ξ | l ≤ ∑ i, a i * ξ i} =
      ((diagonalGaussianMeasure σ).map (fun ξ ↦ ∑ i, a i * ξ i)).real (Set.Ici l) := by
    rw [map_measureReal_apply hmeas measurableSet_Ici]
    rfl
  rw [hreal, map_sum_diagonalGaussianMeasure, gaussianReal_Ici_ge_iff 0 l _ hη, zero_sub,
    NNReal.coe_mk, Real.sqrt_sq (norm_nonneg _)]

/-- Upper-tail chance constraint for `fun ξ ↦ c + ∑ i, a i * ξ i` under `diagonalGaussianMeasure σ`.
-/
theorem diagonalGaussianMeasure_affine_le_iff (σ a : ι → ℝ) (c u : ℝ) {η : ℝ}
    (hη : η ∈ Set.Ioo (0 : ℝ) 1) :
    1 - η ≤ (diagonalGaussianMeasure σ).real {ξ | c + ∑ i, a i * ξ i ≤ u} ↔
      stdNormalQuantile (1 - η) * ‖WithLp.toLp 2 (fun i ↦ a i * σ i)‖ ≤ u - c := by
  have hmeas : Measurable fun ξ : EuclideanSpace ℝ ι ↦ c + ∑ i, a i * ξ i := by fun_prop
  have hreal : (diagonalGaussianMeasure σ).real {ξ | c + ∑ i, a i * ξ i ≤ u} =
      ((diagonalGaussianMeasure σ).map (fun ξ ↦ c + ∑ i, a i * ξ i)).real (Set.Iic u) := by
    rw [map_measureReal_apply hmeas measurableSet_Iic]
    rfl
  rw [hreal, map_affine_diagonalGaussianMeasure, gaussianReal_Iic_ge_iff c u _ hη,
    NNReal.coe_mk, Real.sqrt_sq (norm_nonneg _)]

/-- Lower-tail chance constraint for `fun ξ ↦ c + ∑ i, a i * ξ i` under `diagonalGaussianMeasure σ`.
-/
theorem diagonalGaussianMeasure_le_affine_iff (σ a : ι → ℝ) (c l : ℝ) {η : ℝ}
    (hη : η ∈ Set.Ioo (0 : ℝ) 1) :
    1 - η ≤ (diagonalGaussianMeasure σ).real {ξ | l ≤ c + ∑ i, a i * ξ i} ↔
      stdNormalQuantile (1 - η) * ‖WithLp.toLp 2 (fun i ↦ a i * σ i)‖ ≤ c - l := by
  have hmeas : Measurable fun ξ : EuclideanSpace ℝ ι ↦ c + ∑ i, a i * ξ i := by fun_prop
  have hreal : (diagonalGaussianMeasure σ).real {ξ | l ≤ c + ∑ i, a i * ξ i} =
      ((diagonalGaussianMeasure σ).map (fun ξ ↦ c + ∑ i, a i * ξ i)).real (Set.Ici l) := by
    rw [map_measureReal_apply hmeas measurableSet_Ici]
    rfl
  rw [hreal, map_affine_diagonalGaussianMeasure, gaussianReal_Ici_ge_iff c l _ hη,
    NNReal.coe_mk, Real.sqrt_sq (norm_nonneg _)]

/-- Upper-tail chance constraint for `fun ξ ↦ c - ∑ i, a i * ξ i` under `diagonalGaussianMeasure σ`.
-/
theorem diagonalGaussianMeasure_sub_sum_le_iff (σ a : ι → ℝ) (c u : ℝ) {η : ℝ}
    (hη : η ∈ Set.Ioo (0 : ℝ) 1) :
    1 - η ≤ (diagonalGaussianMeasure σ).real {ξ | c - ∑ i, a i * ξ i ≤ u} ↔
      stdNormalQuantile (1 - η) * ‖WithLp.toLp 2 (fun i ↦ a i * σ i)‖ ≤ u - c := by
  have hmeas : Measurable fun ξ : EuclideanSpace ℝ ι ↦ c - ∑ i, a i * ξ i := by fun_prop
  have hreal : (diagonalGaussianMeasure σ).real {ξ | c - ∑ i, a i * ξ i ≤ u} =
      ((diagonalGaussianMeasure σ).map (fun ξ ↦ c - ∑ i, a i * ξ i)).real (Set.Iic u) := by
    rw [map_measureReal_apply hmeas measurableSet_Iic]
    rfl
  rw [hreal, map_sub_sum_diagonalGaussianMeasure, gaussianReal_Iic_ge_iff c u _ hη,
    NNReal.coe_mk, Real.sqrt_sq (norm_nonneg _)]

/-- Lower-tail chance constraint for `fun ξ ↦ c - ∑ i, a i * ξ i` under `diagonalGaussianMeasure σ`.
-/
theorem diagonalGaussianMeasure_le_sub_sum_iff (σ a : ι → ℝ) (c l : ℝ) {η : ℝ}
    (hη : η ∈ Set.Ioo (0 : ℝ) 1) :
    1 - η ≤ (diagonalGaussianMeasure σ).real {ξ | l ≤ c - ∑ i, a i * ξ i} ↔
      stdNormalQuantile (1 - η) * ‖WithLp.toLp 2 (fun i ↦ a i * σ i)‖ ≤ c - l := by
  have hmeas : Measurable fun ξ : EuclideanSpace ℝ ι ↦ c - ∑ i, a i * ξ i := by fun_prop
  have hreal : (diagonalGaussianMeasure σ).real {ξ | l ≤ c - ∑ i, a i * ξ i} =
      ((diagonalGaussianMeasure σ).map (fun ξ ↦ c - ∑ i, a i * ξ i)).real (Set.Ici l) := by
    rw [map_measureReal_apply hmeas measurableSet_Ici]
    rfl
  rw [hreal, map_sub_sum_diagonalGaussianMeasure, gaussianReal_Ici_ge_iff c l _ hη,
    NNReal.coe_mk, Real.sqrt_sq (norm_nonneg _)]

/-- Simultaneous lower and upper individual chance constraints on `fun ξ ↦ c + ∑ i, a i * ξ i`
hold iff `c` belongs to the quantile-tightened box interval `[l + z ‖a ⊙ σ‖, u - z ‖a ⊙ σ‖]`. -/
theorem diagonalGaussianMeasure_affine_mem_Icc_iff (σ a : ι → ℝ) (c l u : ℝ) {η : ℝ}
    (hη : η ∈ Set.Ioo (0 : ℝ) 1) :
    (1 - η ≤ (diagonalGaussianMeasure σ).real {ξ | l ≤ c + ∑ i, a i * ξ i} ∧
      1 - η ≤ (diagonalGaussianMeasure σ).real {ξ | c + ∑ i, a i * ξ i ≤ u}) ↔
      c ∈ Set.Icc (l + stdNormalQuantile (1 - η) * ‖WithLp.toLp 2 (fun i ↦ a i * σ i)‖)
        (u - stdNormalQuantile (1 - η) * ‖WithLp.toLp 2 (fun i ↦ a i * σ i)‖) := by
  rw [diagonalGaussianMeasure_le_affine_iff σ a c l hη,
    diagonalGaussianMeasure_affine_le_iff σ a c u hη, Set.mem_Icc]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> exact ⟨by linarith, by linarith⟩

/-- Joint centered symmetric interval chance constraint for `fun ξ ↦ c + ∑ i, a i * ξ i` under
`diagonalGaussianMeasure σ`. -/
theorem diagonalGaussianMeasure_affine_mem_symm_Icc_iff (σ a : ι → ℝ) (c r : ℝ) {η : ℝ}
    (hη : η ∈ Set.Ioo (0 : ℝ) 1) :
    1 - η ≤ (diagonalGaussianMeasure σ).real
        {ξ | c + ∑ i, a i * ξ i ∈ Set.Icc (c - r) (c + r)} ↔
      stdNormalQuantile (1 - η / 2) * ‖WithLp.toLp 2 (fun i ↦ a i * σ i)‖ ≤ r := by
  have hmeas : Measurable fun ξ : EuclideanSpace ℝ ι ↦ c + ∑ i, a i * ξ i := by fun_prop
  have hreal : (diagonalGaussianMeasure σ).real
      {ξ | c + ∑ i, a i * ξ i ∈ Set.Icc (c - r) (c + r)} =
      ((diagonalGaussianMeasure σ).map (fun ξ ↦ c + ∑ i, a i * ξ i)).real
        (Set.Icc (c - r) (c + r)) := by
    rw [map_measureReal_apply hmeas measurableSet_Icc]
    rfl
  rw [hreal, map_affine_diagonalGaussianMeasure, gaussianReal_Icc_symm_ge_iff c r _ hη,
    NNReal.coe_mk, Real.sqrt_sq (norm_nonneg _)]

end ChanceReformulation

section SecondOrderConeAndSharpness

/-- For `η ∈ Set.Ioo (0 : ℝ) (1 / 2)`, the upper critical quantile `stdNormalQuantile (1 - η)` is
strictly positive. -/
theorem stdNormalQuantile_pos_of_mem_Ioo {η : ℝ} (hη : η ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < stdNormalQuantile (1 - η) := by
  rw [← stdNormalQuantile_one_half]
  exact strictMonoOn_stdNormalQuantile ⟨by norm_num, by norm_num⟩
    ⟨by linarith [hη.2], by linarith [hη.1]⟩ (by linarith [hη.2])

/-- For `η ∈ Set.Ioc (0 : ℝ) (1 / 2)`, `stdNormalQuantile (1 - η)` is nonnegative. -/
theorem stdNormalQuantile_nonneg_of_mem_Ioc {η : ℝ} (hη : η ∈ Set.Ioc (0 : ℝ) (1 / 2)) :
    0 ≤ stdNormalQuantile (1 - η) := by
  rcases hη.2.eq_or_lt with rfl | hlt
  · rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, stdNormalQuantile_one_half]
  · exact (stdNormalQuantile_pos_of_mem_Ioo ⟨hη.1, hlt⟩).le

/-- For `η ∈ Set.Ioo (1 / 2 : ℝ) 1`, `stdNormalQuantile (1 - η)` is strictly negative. -/
theorem stdNormalQuantile_neg_of_mem_Ioo {η : ℝ} (hη : η ∈ Set.Ioo (1 / 2 : ℝ) 1) :
    stdNormalQuantile (1 - η) < 0 := by
  rw [← stdNormalQuantile_one_half]
  exact strictMonoOn_stdNormalQuantile ⟨by linarith [hη.2], by linarith [hη.1]⟩
    ⟨by norm_num, by norm_num⟩ (by linarith [hη.1])

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Exact bridge to `ProperCone.secondOrderCone (EuclideanSpace ℝ ι)` for `η ∈ Set.Ioc 0 (1 / 2)`:
the diagonal Gaussian chance constraint holds iff `(b, stdNormalQuantile (1 - η) • (a ⊙ σ))`
belongs to the Lorentz second-order cone. -/
theorem diagonalGaussianMeasure_sum_le_iff_mem_secondOrderCone (σ a : ι → ℝ) (b : ℝ) {η : ℝ}
    (hη : η ∈ Set.Ioc (0 : ℝ) (1 / 2)) :
    1 - η ≤ (diagonalGaussianMeasure σ).real {ξ | ∑ i, a i * ξ i ≤ b} ↔
      WithLp.toLp 2 (b, stdNormalQuantile (1 - η) • WithLp.toLp 2 (fun i ↦ a i * σ i)) ∈
        ProperCone.secondOrderCone (EuclideanSpace ℝ ι) := by
  have hη_Ioo : η ∈ Set.Ioo (0 : ℝ) 1 := ⟨hη.1, hη.2.trans_lt (by norm_num)⟩
  have hq : 0 ≤ stdNormalQuantile (1 - η) := stdNormalQuantile_nonneg_of_mem_Ioc hη
  rw [diagonalGaussianMeasure_sum_le_iff σ a b hη_Ioo, ProperCone.mem_secondOrderCone_iff,
    WithLp.toLp_fst, WithLp.toLp_snd, norm_smul, Real.norm_of_nonneg hq]

/-- Affine Lorentz second-order cone bridge for `fun ξ ↦ c + ∑ i, a i * ξ i` when
`η ∈ Set.Ioc 0 (1 / 2)`. -/
theorem diagonalGaussianMeasure_affine_le_iff_mem_secondOrderCone (σ a : ι → ℝ) (c b : ℝ) {η : ℝ}
    (hη : η ∈ Set.Ioc (0 : ℝ) (1 / 2)) :
    1 - η ≤ (diagonalGaussianMeasure σ).real {ξ | c + ∑ i, a i * ξ i ≤ b} ↔
      WithLp.toLp 2 (b - c, stdNormalQuantile (1 - η) • WithLp.toLp 2 (fun i ↦ a i * σ i)) ∈
        ProperCone.secondOrderCone (EuclideanSpace ℝ ι) := by
  have hη_Ioo : η ∈ Set.Ioo (0 : ℝ) 1 := ⟨hη.1, hη.2.trans_lt (by norm_num)⟩
  have hq : 0 ≤ stdNormalQuantile (1 - η) := stdNormalQuantile_nonneg_of_mem_Ioc hη
  rw [diagonalGaussianMeasure_affine_le_iff σ a c b hη_Ioo, ProperCone.mem_secondOrderCone_iff,
    WithLp.toLp_fst, WithLp.toLp_snd, norm_smul, Real.norm_of_nonneg hq]

private lemma norm_sqrt_toEuclideanLin {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    (a : EuclideanSpace ℝ ι) :
    ‖(CFC.sqrt S).toEuclideanLin a‖ = √⟪a, S.toEuclideanLin a⟫ := by
  have hsa : IsSelfAdjoint (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)) :=
    (CFC.sqrt_nonneg S).isSelfAdjoint.map _
  have hsq : ‖(CFC.sqrt S).toEuclideanLin a‖ ^ 2 = ⟪a, S.toEuclideanLin a⟫ := by
    rw [← real_inner_self_eq_norm_sq]
    change ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) a,
      Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) a⟫ = ⟪a, S.toEuclideanLin a⟫
    rw [← ContinuousLinearMap.adjoint_inner_right, hsa.adjoint_eq,
      ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← map_mul,
      CFC.sqrt_mul_sqrt_self _ hS.nonneg]
    rfl
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

/-- For `η ∈ Set.Ioc (0 : ℝ) (1 / 2)` and `hS : S.PosSemidef`, the multivariate Gaussian
chance-constrained feasible set
`{(a, b) | 1 - η ≤ (multivariateGaussian m S).real {ξ | ⟪a, ξ⟫ ≤ b}}` is convex. -/
theorem convex_multivariateGaussian_chanceSet (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) {η : ℝ} (hη : η ∈ Set.Ioc (0 : ℝ) (1 / 2)) :
    Convex ℝ {p : EuclideanSpace ℝ ι × ℝ |
      1 - η ≤ (multivariateGaussian m S).real {ξ | ⟪p.1, ξ⟫ ≤ p.2}} := by
  have hη_Ioo : η ∈ Set.Ioo (0 : ℝ) 1 := ⟨hη.1, hη.2.trans_lt (by norm_num)⟩
  have hq : 0 ≤ stdNormalQuantile (1 - η) := stdNormalQuantile_nonneg_of_mem_Ioc hη
  let L : (EuclideanSpace ℝ ι × ℝ) →ₗ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ ι) :=
    { toFun := fun p ↦ WithLp.toLp 2
        (p.2 - ⟪p.1, m⟫, stdNormalQuantile (1 - η) • (CFC.sqrt S).toEuclideanLin p.1)
      map_add' := fun p q ↦ by
        refine (WithLp.equiv 2 _).injective (Prod.ext ?_ ?_)
        · simp only [WithLp.equiv_apply, WithLp.ofLp_add, Prod.fst_add, Prod.snd_add,
            inner_add_left]
          ring
        · change stdNormalQuantile (1 - η) • (CFC.sqrt S).toEuclideanLin (p.1 + q.1) =
            stdNormalQuantile (1 - η) • (CFC.sqrt S).toEuclideanLin p.1 +
              stdNormalQuantile (1 - η) • (CFC.sqrt S).toEuclideanLin q.1
          rw [map_add, smul_add]
      map_smul' := fun r p ↦ by
        refine (WithLp.equiv 2 _).injective (Prod.ext ?_ ?_)
        · simp only [WithLp.equiv_apply, WithLp.ofLp_smul, Prod.smul_fst,
            Prod.smul_snd, inner_smul_left, RingHom.id_apply, smul_eq_mul, conj_trivial]
          ring
        · change stdNormalQuantile (1 - η) • (CFC.sqrt S).toEuclideanLin (r • p.1) =
            r • stdNormalQuantile (1 - η) • (CFC.sqrt S).toEuclideanLin p.1
          rw [map_smul, smul_comm] }
  have hset : {p : EuclideanSpace ℝ ι × ℝ |
      1 - η ≤ (multivariateGaussian m S).real {ξ | ⟪p.1, ξ⟫ ≤ p.2}} =
      L ⁻¹' (ProperCone.secondOrderCone (EuclideanSpace ℝ ι) : Set _) := by
    ext p
    rw [Set.mem_ofPred_eq, multivariateGaussian_inner_le_iff m p.1 hS p.2 hη_Ioo,
      Set.mem_preimage, SetLike.mem_coe, ProperCone.mem_secondOrderCone_iff]
    simp only [L, LinearMap.coe_mk, AddHom.coe_mk, WithLp.toLp_fst, WithLp.toLp_snd, norm_smul,
      Real.norm_of_nonneg hq, norm_sqrt_toEuclideanLin hS p.1]
  rw [hset]
  exact (ProperCone.secondOrderCone (EuclideanSpace ℝ ι)).convex.linear_preimage L

/-- For `η ∈ Set.Ioc (0 : ℝ) (1 / 2)`, the diagonal Gaussian chance-constrained feasible set
`{(a, b) | 1 - η ≤ (diagonalGaussianMeasure σ).real {ξ | ∑ i, a i * ξ i ≤ b}}` is convex. -/
theorem convex_diagonalGaussian_chanceSet (σ : ι → ℝ) {η : ℝ}
    (hη : η ∈ Set.Ioc (0 : ℝ) (1 / 2)) :
    Convex ℝ {p : (ι → ℝ) × ℝ |
      1 - η ≤ (diagonalGaussianMeasure σ).real {ξ | ∑ i, p.1 i * ξ i ≤ p.2}} := by
  let L : ((ι → ℝ) × ℝ) →ₗ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ ι) :=
    { toFun := fun p ↦ WithLp.toLp 2
        (p.2, stdNormalQuantile (1 - η) • WithLp.toLp 2 (fun i ↦ p.1 i * σ i))
      map_add' := fun p q ↦ by
        refine (WithLp.equiv 2 _).injective (Prod.ext rfl ?_)
        ext i
        simp only [WithLp.equiv_apply, WithLp.ofLp_add, Prod.fst_add, Prod.snd_add,
          WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      map_smul' := fun r p ↦ by
        refine (WithLp.equiv 2 _).injective (Prod.ext rfl ?_)
        ext i
        simp only [WithLp.equiv_apply, WithLp.ofLp_smul, Prod.smul_fst, Prod.smul_snd,
          Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring }
  have hset : {p : (ι → ℝ) × ℝ |
      1 - η ≤ (diagonalGaussianMeasure σ).real {ξ | ∑ i, p.1 i * ξ i ≤ p.2}} =
      L ⁻¹' (ProperCone.secondOrderCone (EuclideanSpace ℝ ι) : Set _) := by
    ext p
    exact diagonalGaussianMeasure_sum_le_iff_mem_secondOrderCone σ p.1 p.2 hη
  rw [hset]
  exact (ProperCone.secondOrderCone (EuclideanSpace ℝ ι)).convex.linear_preimage L

/-- Sharpness of the `η ≤ 1 / 2` convexity threshold: whenever `∃ i, σ i ≠ 0` and
`η ∈ Set.Ioo (1 / 2 : ℝ) 1`, the diagonal Gaussian chance-constrained feasible set fails to be
convex. -/
theorem not_convex_diagonalGaussian_chance_of_gt_half {σ : ι → ℝ} (hσ : ∃ i, σ i ≠ 0) {η : ℝ}
    (hη : η ∈ Set.Ioo (1 / 2 : ℝ) 1) :
    ¬ Convex ℝ {p : (ι → ℝ) × ℝ |
      1 - η ≤ (diagonalGaussianMeasure σ).real {ξ | ∑ i, p.1 i * ξ i ≤ p.2}} := by
  intro hconv
  obtain ⟨i₀, hi₀⟩ := hσ
  have hη_Ioo : η ∈ Set.Ioo (0 : ℝ) 1 := ⟨(by norm_num : (0 : ℝ) < 1 / 2).trans hη.1, hη.2⟩
  set z := stdNormalQuantile (1 - η)
  have hz : z < 0 := stdNormalQuantile_neg_of_mem_Ioo hη
  let a₁ : ι → ℝ := Pi.single i₀ |σ i₀|⁻¹
  have hnorm₁ : ‖WithLp.toLp 2 (fun i ↦ a₁ i * σ i)‖ = 1 := by
    have hsq : ‖WithLp.toLp 2 (fun i ↦ a₁ i * σ i)‖ ^ 2 = 1 := by
      rw [PiLp.norm_sq_eq_of_L2, Finset.sum_eq_single i₀]
      · simp only [a₁, Pi.single_eq_same, Real.norm_eq_abs, abs_mul, abs_inv, abs_abs,
          inv_mul_cancel₀ (abs_ne_zero.mpr hi₀), one_pow]
      · intro j _ hj
        simp [a₁, Pi.single_eq_of_ne hj]
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ i₀))
    nlinarith [norm_nonneg (WithLp.toLp 2 (fun i ↦ a₁ i * σ i))]
  have hp₁ : (a₁, z) ∈ {p : (ι → ℝ) × ℝ |
      1 - η ≤ (diagonalGaussianMeasure σ).real {ξ | ∑ i, p.1 i * ξ i ≤ p.2}} := by
    rw [Set.mem_ofPred_eq, diagonalGaussianMeasure_sum_le_iff σ a₁ z hη_Ioo, hnorm₁, mul_one]
  have hp₂ : (-a₁, z) ∈ {p : (ι → ℝ) × ℝ |
      1 - η ≤ (diagonalGaussianMeasure σ).real {ξ | ∑ i, p.1 i * ξ i ≤ p.2}} := by
    rw [Set.mem_ofPred_eq, diagonalGaussianMeasure_sum_le_iff σ (-a₁) z hη_Ioo]
    simp only [Pi.neg_apply, norm_neg_mul_toLp, hnorm₁, mul_one]
    exact le_rfl
  have hmid := hconv hp₁ hp₂ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  have hmid_eq : (1 / 2 : ℝ) • (a₁, z) + (1 / 2 : ℝ) • (-a₁, z) = ((0 : ι → ℝ), z) :=
    Prod.ext (by ext i; simp) (by simp; ring)
  rw [hmid_eq, Set.mem_ofPred_eq, diagonalGaussianMeasure_sum_le_iff σ 0 z hη_Ioo] at hmid
  have hzero : WithLp.toLp 2 (fun i ↦ (0 : ι → ℝ) i * σ i) = 0 := by
    ext i
    simp
  rw [hzero, norm_zero, mul_zero] at hmid
  linarith

/-- One-dimensional sharpness specialization on `Fin 1` with unit variance `σ = fun _ ↦ 1`: the
chance-constrained feasible set is non-convex for every `η ∈ Set.Ioo (1 / 2 : ℝ) 1`. -/
theorem not_convex_diagonalGaussian_chance_fin_one_of_gt_half {η : ℝ}
    (hη : η ∈ Set.Ioo (1 / 2 : ℝ) 1) :
    ¬ Convex ℝ {p : (Fin 1 → ℝ) × ℝ |
      1 - η ≤ (diagonalGaussianMeasure (fun _ : Fin 1 ↦ (1 : ℝ))).real
        {ξ | ∑ i, p.1 i * ξ i ≤ p.2}} :=
  not_convex_diagonalGaussian_chance_of_gt_half ⟨0, one_ne_zero⟩ hη

end SecondOrderConeAndSharpness

/-! ### 3. Closed-form Gaussian Expected Shortfall (`CVaR`) and SOCP epigraph -/

section GaussianExpectedShortfall

private lemma tendsto_gaussianPDFReal_zero_one_atTop :
    Tendsto (gaussianPDFReal 0 1) atTop (𝓝 0) := by
  have hmul : Tendsto (fun x : ℝ ↦ (x * gaussianPDFReal 0 1 x) * x⁻¹) atTop (𝓝 (0 * 0)) :=
    ((TauCeti.Probability.tendsto_mul_gaussianPDFReal_cocompact 0 1).mono_left
      atTop_le_cocompact).mul tendsto_inv_atTop_zero
  rw [zero_mul] at hmul
  refine hmul.congr' ?_
  filter_upwards [eventually_ne_atTop (0 : ℝ)] with x hx
  rw [mul_right_comm, mul_inv_cancel₀ hx, one_mul]

/-- Upper-tail first moment of the standard normal density:
`∫ x in Set.Ioi z, x * gaussianPDFReal 0 1 x = gaussianPDFReal 0 1 z` for every `z : ℝ`. -/
theorem integral_Ioi_mul_gaussianPDFReal_zero_one (z : ℝ) :
    ∫ x in Set.Ioi z, x * gaussianPDFReal 0 1 x = gaussianPDFReal 0 1 z := by
  have hderiv : ∀ x ∈ Set.Ici z,
      HasDerivAt (fun t ↦ -gaussianPDFReal 0 1 t) (x * gaussianPDFReal 0 1 x) x := by
    intro x _
    have hd := (TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 x).neg
    convert hd using 1
    simp
  have hint_id : Integrable (fun x : ℝ ↦ x) (gaussianReal 0 1) := IsGaussian.integrable_fun_id
  have hint : IntegrableOn (fun x : ℝ ↦ x * gaussianPDFReal 0 1 x) (Set.Ioi z) := by
    have hfull := (TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
      (μ := 0) (v := 1) one_ne_zero (g := fun x : ℝ ↦ x)).mp hint_id
    simpa only [smul_eq_mul, mul_comm (gaussianPDFReal 0 1 _)] using hfull.integrableOn
  have htend : Tendsto (fun t ↦ -gaussianPDFReal 0 1 t) atTop (𝓝 0) := by
    simpa using tendsto_gaussianPDFReal_zero_one_atTop.neg
  rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend, zero_sub, neg_neg]

/-- Standard normal stop-loss call integral: for every `z : ℝ`,
`∫ x, max (x - z) 0 ∂(gaussianReal 0 1)` equals
`gaussianPDFReal 0 1 z - z * (1 - cdf (gaussianReal 0 1) z)`. -/
theorem integral_max_sub_gaussianReal_zero_one (z : ℝ) :
    ∫ x, max (x - z) 0 ∂(gaussianReal 0 1) =
      gaussianPDFReal 0 1 z - z * (1 - cdf (gaussianReal 0 1) z) := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  have hind : (fun x : ℝ ↦ gaussianPDFReal 0 1 x • max (x - z) 0) =
      (Set.Ioi z).indicator (fun x ↦ x * gaussianPDFReal 0 1 x - z * gaussianPDFReal 0 1 x) := by
    ext x
    simp only [smul_eq_mul]
    by_cases hx : z < x
    · rw [Set.indicator_of_mem hx, max_eq_left (by linarith)]
      ring
    · rw [Set.indicator_of_notMem hx, max_eq_right (by linarith), mul_zero]
  have hint₁ : IntegrableOn (fun x : ℝ ↦ x * gaussianPDFReal 0 1 x) (Set.Ioi z) := by
    have hfull := (TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
      (μ := 0) (v := 1) one_ne_zero (g := fun x : ℝ ↦ x)).mp IsGaussian.integrable_fun_id
    simpa only [smul_eq_mul, mul_comm (gaussianPDFReal 0 1 _)] using hfull.integrableOn
  have hint₂ : IntegrableOn (fun x : ℝ ↦ z * gaussianPDFReal 0 1 x) (Set.Ioi z) :=
    ((integrable_gaussianPDFReal 0 1).const_mul z).integrableOn
  rw [hind, integral_indicator measurableSet_Ioi, integral_sub hint₁ hint₂,
    integral_Ioi_mul_gaussianPDFReal_zero_one z, integral_const_mul,
    TauCeti.Probability.integral_Ioi_gaussianPDFReal_eq_cdf 0 one_ne_zero z]
  simp [TauCeti.Probability.cdf_gaussianReal_zero_one_neg]

/-- Closed-form Expected Shortfall of the standard normal law `gaussianReal 0 1` at confidence
level `1 - ϱ` for `ϱ ∈ Set.Ioo (0 : ℝ) 1`. -/
theorem expectedShortfall_gaussianReal_zero_one {ϱ : ℝ} (hϱ : ϱ ∈ Set.Ioo (0 : ℝ) 1) :
    expectedShortfall (gaussianReal 0 1) (1 - ϱ) =
      gaussianPDFReal 0 1 (stdNormalQuantile (1 - ϱ)) / ϱ := by
  have h1ϱ : 1 - ϱ ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hϱ.2, sub_lt_self 1 hϱ.1⟩
  have hvar : valueAtRisk (gaussianReal 0 1) (1 - ϱ) = stdNormalQuantile (1 - ϱ) := by
    rw [valueAtRisk_apply, stdNormalQuantile_eq_quantile]
  rw [← rockafellarUryasevObj_valueAtRisk IsGaussian.integrable_id h1ϱ, hvar,
    rockafellarUryasevObj_apply, integral_max_sub_gaussianReal_zero_one,
    cdf_gaussianReal_stdNormalQuantile h1ϱ.1 h1ϱ.2]
  have hϱ_ne : ϱ ≠ 0 := hϱ.1.ne'
  field_simp [hϱ_ne]
  ring

/-- Closed-form Expected Shortfall (`CVaR`) of `gaussianReal μ v` for all `μ : ℝ`, all `v : ℝ≥0`
(including `v = 0`), and all `ϱ ∈ Set.Ioo (0 : ℝ) 1`. -/
theorem expectedShortfall_gaussianReal (μ : ℝ) (v : ℝ≥0) {ϱ : ℝ}
    (hϱ : ϱ ∈ Set.Ioo (0 : ℝ) 1) :
    expectedShortfall (gaussianReal μ v) (1 - ϱ) =
      μ + √(v : ℝ) * (gaussianPDFReal 0 1 (stdNormalQuantile (1 - ϱ)) / ϱ) := by
  have h1ϱ : 1 - ϱ ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hϱ.2, sub_lt_self 1 hϱ.1⟩
  have hmap : gaussianReal μ v = (gaussianReal 0 1).map (fun x : ℝ ↦ √(v : ℝ) * x + μ) := by
    have hfun : (fun x : ℝ ↦ √(v : ℝ) * x + μ) = fun x : ℝ ↦ μ + √(v : ℝ) * x := by
      ext x
      ring
    rw [hfun, TauCeti.Probability.gaussianReal_map_const_add_const_mul, mul_zero, add_zero,
      mul_one]
    congr 1
    exact NNReal.coe_injective (Real.sq_sqrt (NNReal.coe_nonneg v)).symm
  have hid : Integrable (fun x : ℝ ↦ x) (gaussianReal 0 1) := IsGaussian.integrable_fun_id
  rw [hmap, ← rvExpectedShortfall_apply,
    rvExpectedShortfall_add_const h1ϱ (hid.const_mul √(v : ℝ)) μ,
    rvExpectedShortfall_const_mul_of_nonneg h1ϱ hid (Real.sqrt_nonneg _),
    rvExpectedShortfall_apply, Measure.map_id', expectedShortfall_gaussianReal_zero_one hϱ,
    add_comm]

section AffineES

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Closed-form Expected Shortfall of an affine inner-product functional `fun ξ ↦ c + ⟪a, ξ⟫`
under `multivariateGaussian m S` (`hS : S.PosSemidef`) for `ϱ ∈ Set.Ioo (0 : ℝ) 1`. -/
theorem rvExpectedShortfall_multivariateGaussian_affine (m a : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (c : ℝ) {ϱ : ℝ} (hϱ : ϱ ∈ Set.Ioo (0 : ℝ) 1) :
    rvExpectedShortfall (multivariateGaussian m S) (1 - ϱ) (fun ξ ↦ c + ⟪a, ξ⟫) =
      c + ⟪a, m⟫ +
        √⟪a, S.toEuclideanLin a⟫ * (gaussianPDFReal 0 1 (stdNormalQuantile (1 - ϱ)) / ϱ) := by
  rw [rvExpectedShortfall_apply, map_affine_inner_multivariateGaussian m a hS c,
    expectedShortfall_gaussianReal _ _ hϱ, NNReal.coe_mk]

/-- Closed-form Expected Shortfall of `fun ξ ↦ ∑ i, a i * ξ i` under `diagonalGaussianMeasure σ`.
-/
theorem rvExpectedShortfall_diagonalGaussianMeasure_sum (σ a : ι → ℝ) {ϱ : ℝ}
    (hϱ : ϱ ∈ Set.Ioo (0 : ℝ) 1) :
    rvExpectedShortfall (diagonalGaussianMeasure σ) (1 - ϱ) (fun ξ ↦ ∑ i, a i * ξ i) =
      ‖WithLp.toLp 2 (fun i ↦ a i * σ i)‖ *
        (gaussianPDFReal 0 1 (stdNormalQuantile (1 - ϱ)) / ϱ) := by
  rw [rvExpectedShortfall_apply, map_sum_diagonalGaussianMeasure,
    expectedShortfall_gaussianReal 0 _ hϱ, zero_add, NNReal.coe_mk, Real.sqrt_sq (norm_nonneg _)]

/-- Closed-form Expected Shortfall (`CVaR`) of `fun ξ ↦ c + ∑ i, a i * ξ i` under
`diagonalGaussianMeasure σ` for `ϱ ∈ Set.Ioo (0 : ℝ) 1`. -/
theorem rvExpectedShortfall_diagonalGaussianMeasure_affine (σ a : ι → ℝ) (c : ℝ) {ϱ : ℝ}
    (hϱ : ϱ ∈ Set.Ioo (0 : ℝ) 1) :
    rvExpectedShortfall (diagonalGaussianMeasure σ) (1 - ϱ) (fun ξ ↦ c + ∑ i, a i * ξ i) =
      c + ‖WithLp.toLp 2 (fun i ↦ a i * σ i)‖ *
        (gaussianPDFReal 0 1 (stdNormalQuantile (1 - ϱ)) / ϱ) := by
  rw [rvExpectedShortfall_apply, map_affine_diagonalGaussianMeasure,
    expectedShortfall_gaussianReal c _ hϱ, NNReal.coe_mk, Real.sqrt_sq (norm_nonneg _)]

/-- Closed-form Expected Shortfall (`CVaR`) of `fun ξ ↦ c - ∑ i, a i * ξ i` under
`diagonalGaussianMeasure σ` for `ϱ ∈ Set.Ioo (0 : ℝ) 1`. -/
theorem rvExpectedShortfall_diagonalGaussianMeasure_sub_sum (σ a : ι → ℝ) (c : ℝ) {ϱ : ℝ}
    (hϱ : ϱ ∈ Set.Ioo (0 : ℝ) 1) :
    rvExpectedShortfall (diagonalGaussianMeasure σ) (1 - ϱ) (fun ξ ↦ c - ∑ i, a i * ξ i) =
      c + ‖WithLp.toLp 2 (fun i ↦ a i * σ i)‖ *
        (gaussianPDFReal 0 1 (stdNormalQuantile (1 - ϱ)) / ϱ) := by
  rw [rvExpectedShortfall_apply, map_sub_sum_diagonalGaussianMeasure,
    expectedShortfall_gaussianReal c _ hϱ, NNReal.coe_mk, Real.sqrt_sq (norm_nonneg _)]

/-- For every `ϱ ∈ Set.Ioo (0 : ℝ) 1`, the Gaussian Expected Shortfall scaling factor
`gaussianPDFReal 0 1 (stdNormalQuantile (1 - ϱ)) / ϱ` is strictly positive. -/
theorem gaussianESFactor_pos {ϱ : ℝ} (hϱ : ϱ ∈ Set.Ioo (0 : ℝ) 1) :
    0 < gaussianPDFReal 0 1 (stdNormalQuantile (1 - ϱ)) / ϱ :=
  div_pos (gaussianPDFReal_pos 0 1 _ one_ne_zero) hϱ.1

/-- Epigraph slack reformulation of a Gaussian Expected Shortfall constraint:
`rvExpectedShortfall (diagonalGaussianMeasure σ) (1 - ϱ) (fun ξ ↦ c + ∑ i, a i * ξ i) ≤ u`
holds iff there exists a standard-deviation upper bound `t : ℝ` satisfying
`‖WithLp.toLp 2 (fun i ↦ a i * σ i)‖ ≤ t` and `c + t * (ϕ(Φ⁻¹(1 - ϱ)) / ϱ) ≤ u`. -/
theorem rvExpectedShortfall_diagonalGaussianMeasure_affine_le_iff_exists_norm_le
    (σ a : ι → ℝ) (c u : ℝ) {ϱ : ℝ} (hϱ : ϱ ∈ Set.Ioo (0 : ℝ) 1) :
    rvExpectedShortfall (diagonalGaussianMeasure σ) (1 - ϱ) (fun ξ ↦ c + ∑ i, a i * ξ i) ≤ u ↔
      ∃ t : ℝ, ‖WithLp.toLp 2 (fun i ↦ a i * σ i)‖ ≤ t ∧
        c + t * (gaussianPDFReal 0 1 (stdNormalQuantile (1 - ϱ)) / ϱ) ≤ u := by
  rw [rvExpectedShortfall_diagonalGaussianMeasure_affine σ a c hϱ]
  have hpos : 0 < gaussianPDFReal 0 1 (stdNormalQuantile (1 - ϱ)) / ϱ := gaussianESFactor_pos hϱ
  refine ⟨fun h ↦ ⟨‖WithLp.toLp 2 (fun i ↦ a i * σ i)‖, le_rfl, h⟩, ?_⟩
  rintro ⟨t, ht, hu⟩
  linarith [mul_le_mul_of_nonneg_right ht hpos.le]

/-- Direct Lorentz second-order cone sublevel characterization of Gaussian Expected Shortfall for
all `ϱ ∈ Set.Ioo (0 : ℝ) 1`. -/
theorem rvExpectedShortfall_diagonalGaussianMeasure_affine_le_iff_mem_secondOrderCone
    (σ a : ι → ℝ) (c u : ℝ) {ϱ : ℝ} (hϱ : ϱ ∈ Set.Ioo (0 : ℝ) 1) :
    rvExpectedShortfall (diagonalGaussianMeasure σ) (1 - ϱ) (fun ξ ↦ c + ∑ i, a i * ξ i) ≤ u ↔
      WithLp.toLp 2 (u - c, (gaussianPDFReal 0 1 (stdNormalQuantile (1 - ϱ)) / ϱ) •
        WithLp.toLp 2 (fun i ↦ a i * σ i)) ∈ ProperCone.secondOrderCone (EuclideanSpace ℝ ι) := by
  have hpos : 0 ≤ gaussianPDFReal 0 1 (stdNormalQuantile (1 - ϱ)) / ϱ :=
    (gaussianESFactor_pos hϱ).le
  rw [rvExpectedShortfall_diagonalGaussianMeasure_affine σ a c hϱ,
    ProperCone.mem_secondOrderCone_iff, WithLp.toLp_fst, WithLp.toLp_snd, norm_smul,
    Real.norm_of_nonneg hpos, mul_comm]
  constructor <;> intro h <;> linarith

end AffineES

/-- The standard-deviation epigraph `{(a, t) | ‖WithLp.toLp 2 (fun i ↦ a i * σ i)‖ ≤ t}` is a
convex subset of `(ι → ℝ) × ℝ`. -/
theorem convex_diagonalGaussian_norm_epigraph {ι : Type*} [Fintype ι] (σ : ι → ℝ) :
    Convex ℝ {p : (ι → ℝ) × ℝ | ‖WithLp.toLp 2 (fun i ↦ p.1 i * σ i)‖ ≤ p.2} := by
  let L : ((ι → ℝ) × ℝ) →ₗ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ ι) :=
    { toFun := fun p ↦ WithLp.toLp 2 (p.2, WithLp.toLp 2 (fun i ↦ p.1 i * σ i))
      map_add' := fun p q ↦ by
        refine (WithLp.equiv 2 _).injective (Prod.ext rfl ?_)
        ext i
        simp [add_mul]
      map_smul' := fun r p ↦ by
        refine (WithLp.equiv 2 _).injective (Prod.ext rfl ?_)
        ext i
        simp [mul_assoc] }
  have hset : {p : (ι → ℝ) × ℝ | ‖WithLp.toLp 2 (fun i ↦ p.1 i * σ i)‖ ≤ p.2} =
      L ⁻¹' (ProperCone.secondOrderCone (EuclideanSpace ℝ ι) : Set _) := rfl
  rw [hset]
  exact (ProperCone.secondOrderCone (EuclideanSpace ℝ ι)).convex.linear_preimage L

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Unlike Gaussian Value-at-Risk, the affine Expected Shortfall functional
`(a, c) ↦ rvExpectedShortfall (diagonalGaussianMeasure σ) (1 - ϱ) (fun ξ ↦ c + ∑ i, a i * ξ i)`
is globally convex on `(ι → ℝ) × ℝ` for every `ϱ ∈ Set.Ioo (0 : ℝ) 1`. -/
theorem convexOn_rvExpectedShortfall_diagonalGaussianMeasure_affine (σ : ι → ℝ) {ϱ : ℝ}
    (hϱ : ϱ ∈ Set.Ioo (0 : ℝ) 1) :
    ConvexOn ℝ Set.univ (fun p : (ι → ℝ) × ℝ ↦
      rvExpectedShortfall (diagonalGaussianMeasure σ) (1 - ϱ)
        (fun ξ ↦ p.2 + ∑ i, p.1 i * ξ i)) := by
  have hpos : 0 ≤ gaussianPDFReal 0 1 (stdNormalQuantile (1 - ϱ)) / ϱ :=
    (gaussianESFactor_pos hϱ).le
  refine ⟨convex_univ, fun p _ q _ α β hα hβ hαβ ↦ ?_⟩
  simp only [rvExpectedShortfall_diagonalGaussianMeasure_affine σ _ _ hϱ, Prod.smul_fst,
    Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
  have hlin : WithLp.toLp 2 (fun i ↦ (α • p.1 + β • q.1) i * σ i) =
      α • WithLp.toLp 2 (fun i ↦ p.1 i * σ i) + β • WithLp.toLp 2 (fun i ↦ q.1 i * σ i) := by
    ext i
    simp [add_mul, mul_assoc]
  have htri : ‖WithLp.toLp 2 (fun i ↦ (α • p.1 + β • q.1) i * σ i)‖ ≤
      α * ‖WithLp.toLp 2 (fun i ↦ p.1 i * σ i)‖ + β * ‖WithLp.toLp 2 (fun i ↦ q.1 i * σ i)‖ := by
    rw [hlin]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hα, Real.norm_of_nonneg hβ]
  have hmul := mul_le_mul_of_nonneg_right htri hpos
  linarith

end GaussianExpectedShortfall

end ChanceConstrained
