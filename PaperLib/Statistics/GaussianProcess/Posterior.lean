module

public import PaperLib.Optimization.Control.PontryaginDifference
public import PaperLib.Statistics.GaussianProcess.Calibration
public import PaperLib.Statistics.GaussianProcess.Defs
public import PaperLib.Statistics.GaussianProcess.SquaredExponential
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic

import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Gaussian Process Posterior Regression, Regularity, and Confidence Tightening

This module develops function-space Gaussian process (GP) posterior regression (simple-kriging
conditioning under additive isotropic Gaussian observation noise), Fréchet smoothness and Lipschitz
regularity of posterior mean and variance functions on normed spaces, arbitrary-order smoothness of
the isotropic squared-exponential covariance kernel on real inner-product spaces, and exact
Gaussian confidence-interval and Pontryagin set-difference chance-constraint bridges. All results
are proved under standard Lean axioms.

## Main declarations

* `ProbabilityTheory.gpGramMatrix`, `ProbabilityTheory.gpCrossCov`,
  `ProbabilityTheory.gpPosteriorMean`, `ProbabilityTheory.gpPosteriorCov`,
  `ProbabilityTheory.gpPosteriorVar`, `ProbabilityTheory.gpPosteriorStd`: GP posterior predictors.
* `ProbabilityTheory.posDef_nuggetMatrix_gpGramMatrix`,
  `ProbabilityTheory.isCovarianceKernel_gpPosteriorCov`,
  `ProbabilityTheory.gpPosteriorVar_nonneg`, `ProbabilityTheory.gpPosteriorVar_le_prior`,
  `ProbabilityTheory.gpPosteriorMean_eval_of_posDef`,
  `ProbabilityTheory.gpJointObservation_hasLaw`: Schur-complement bounds, interpolation, joint law.
* `ProbabilityTheory.contDiffOn_gpPosteriorMean`, `ProbabilityTheory.contDiff_gpPosteriorMean`,
  `ProbabilityTheory.locallyLipschitzOn_gpPosteriorMean_of_convex`,
  `ProbabilityTheory.exists_lipschitzOnWith_gpPosteriorMean_of_isCompact`,
  `ProbabilityTheory.contDiff_squaredExpKernel`,
  `ProbabilityTheory.exists_contDiffOn_isClosed_not_locallyLipschitzOn`: smoothness and sharpness.
* `ProbabilityTheory.gaussianReal_real_Icc_centered_eq_erf`,
  `ProbabilityTheory.HasLaw.measureReal_Icc_ge_erf_of_mem_pontryaginDiff`,
  `ProbabilityTheory.measureReal_mem_ge_of_mem_pontryaginDiff`,
  `ProbabilityTheory.measureReal_mem_ge_one_sub_sum_of_mem_pontryaginDiff`: Gaussian and
  Pontryagin chance-constraint bounds.

## References

* C. E. Rasmussen and C. K. I. Williams, *Gaussian Processes for Machine Learning*, MIT Press,
  2006, ISBN 978-0-262-18253-9.
* R. J. Adler and J. E. Taylor, *Random Fields and Geometry*, Springer, 2007,
  doi:10.1007/978-0-387-48116-6.
* H. Wendland, *Scattered Data Approximation*, Cambridge University Press, 2004,
  doi:10.1017/cbo9780511617539.
* E. Schulz, M. Speekenbrink, and A. Krause, *A tutorial on Gaussian process regression:
  Modelling, exploring, and exploiting functions*, J. Math. Psychol. 85 (2018), 1--16,
  doi:10.1016/j.jmp.2018.03.001.
-/

public section

open Finset Filter Matrix MeasureTheory ProbabilityTheory Set WithLp
open scoped BigOperators InnerProductSpace Matrix MatrixOrder NNReal Topology

namespace ProbabilityTheory

open PaperLib.ProbabilityTheory

/-! ### 1. Function-space Gaussian process posterior regression and Schur-complement bounds -/

section GramAndCrossCov

variable {X ι : Type*}

/-- Finite Gram matrix `(κ (xs i) (xs j))_{i, j}` of `κ : X → X → ℝ` at `xs : ι → X`. -/
def gpGramMatrix (κ : X → X → ℝ) (xs : ι → X) : Matrix ι ι ℝ :=
  kernelGram κ xs xs

/-- Bridge identifying `ProbabilityTheory.gpGramMatrix` with `ProbabilityTheory.kernelGram`. -/
theorem gpGramMatrix_eq_kernelGram (κ : X → X → ℝ) (xs : ι → X) :
    gpGramMatrix κ xs = kernelGram κ xs xs := by rfl

/-- Unfolding equation for `ProbabilityTheory.gpGramMatrix`. -/
theorem gpGramMatrix_def (κ : X → X → ℝ) (xs : ι → X) :
    gpGramMatrix κ xs = Matrix.of fun i j ↦ κ (xs i) (xs j) := by rfl

@[simp, grind =]
theorem gpGramMatrix_apply (κ : X → X → ℝ) (xs : ι → X) (i j : ι) :
    gpGramMatrix κ xs i j = κ (xs i) (xs j) := by rfl

/-- Cross-covariance vector `i ↦ κ (xs i) x` between `xs : ι → X` and query point `x : X`. -/
def gpCrossCov (κ : X → X → ℝ) (xs : ι → X) (x : X) : ι → ℝ :=
  kernelVec κ xs x

/-- Bridge identifying `ProbabilityTheory.gpCrossCov` with `ProbabilityTheory.kernelVec`. -/
theorem gpCrossCov_eq_kernelVec (κ : X → X → ℝ) (xs : ι → X) (x : X) :
    gpCrossCov κ xs x = kernelVec κ xs x := by rfl

/-- Unfolding equation for `ProbabilityTheory.gpCrossCov`. -/
theorem gpCrossCov_def (κ : X → X → ℝ) (xs : ι → X) (x : X) :
    gpCrossCov κ xs x = fun i ↦ κ (xs i) x := by rfl

@[simp, grind =]
theorem gpCrossCov_apply (κ : X → X → ℝ) (xs : ι → X) (x : X) (i : ι) :
    gpCrossCov κ xs x i = κ (xs i) x := by rfl

/-- Compatibility between `gpGramMatrix` and `squaredExpGramMatrix`. -/
@[simp, grind =]
theorem gpGramMatrix_squaredExpKernel {V : Type*} [Norm V] [Sub V] (lam beta : ℝ) (xs : ι → V) :
    gpGramMatrix (squaredExpKernel lam beta) xs = squaredExpGramMatrix lam beta xs := by
  ext i j; simp

/-- Symmetry of `gpGramMatrix` for any symmetric kernel `κ`. -/
theorem isSymm_gpGramMatrix {κ : X → X → ℝ} (hκ : ∀ x y, κ x y = κ y x) (xs : ι → X) :
    (gpGramMatrix κ xs).IsSymm :=
  kernelGram_transpose hκ xs xs

/-- Positive semidefiniteness of `gpGramMatrix κ xs` for any covariance kernel `κ`. -/
theorem posSemidef_gpGramMatrix {κ : X → X → ℝ} (hκ : IsCovarianceKernel κ) (xs : ι → X) :
    (gpGramMatrix κ xs).PosSemidef :=
  posSemidef_kernelGram (IsCovarianceKernel.posSemidef hκ) xs

/-- Strict positive definiteness of `nuggetMatrix (gpGramMatrix κ xs) (σ ^ 2)` for `σ ≠ 0`. -/
theorem posDef_nuggetMatrix_gpGramMatrix [DecidableEq ι] {κ : X → X → ℝ}
    (hκ : IsCovarianceKernel κ) (xs : ι → X) {σ : ℝ} (hσ : σ ≠ 0) :
    (nuggetMatrix (gpGramMatrix κ xs) (σ ^ 2)).PosDef :=
  posDef_regKernelGram (IsCovarianceKernel.posSemidef hκ) xs hσ

private lemma posSemidef_fromBlocks_smul_one_zero [DecidableEq ι] {τ : Type*} (σ : ℝ) :
    (Matrix.fromBlocks (σ ^ 2 • (1 : Matrix ι ι ℝ)) (0 : Matrix ι τ ℝ)
      (0 : Matrix τ ι ℝ) (0 : Matrix τ τ ℝ)).PosSemidef := by
  classical
  have heq : Matrix.fromBlocks (σ ^ 2 • (1 : Matrix ι ι ℝ)) (0 : Matrix ι τ ℝ)
        (0 : Matrix τ ι ℝ) (0 : Matrix τ τ ℝ) =
      Matrix.diagonal (Sum.elim (fun _ : ι ↦ σ ^ 2) (fun _ : τ ↦ 0)) := by
    ext (i | b₁) (j | b₂)
    · by_cases hij : i = j <;> simp [hij]
    · simp
    · simp
    · by_cases hb : b₁ = b₂ <;> simp [hb]
  rw [heq, Matrix.posSemidef_diagonal_iff]
  rintro (i | b); · exact sq_nonneg σ
  exact le_rfl

end GramAndCrossCov

section PosteriorFunctions

variable {X ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Invertibility of `nuggetMatrix (gpGramMatrix κ xs) (σ ^ 2)` whenever `IsCovarianceKernel κ`
and `σ ≠ 0`. -/
theorem isUnit_nuggetMatrix_gpGramMatrix {κ : X → X → ℝ}
    (hκ : IsCovarianceKernel κ) (xs : ι → X) {σ : ℝ} (hσ : σ ≠ 0) :
    IsUnit (nuggetMatrix (gpGramMatrix κ xs) (σ ^ 2)) :=
  isUnit_regKernelGram (IsCovarianceKernel.posSemidef hκ) xs hσ

/-- Function-space Gaussian process posterior mean (simple-kriging predictor) at query location `x`
given prior mean `m`, covariance kernel `κ`, sample locations `xs : ι → X`, noise scale `σ`, and
observations `y : ι → ℝ`. -/
noncomputable def gpPosteriorMean
    (m : X → ℝ) (κ : X → X → ℝ) (xs : ι → X) (σ : ℝ) (y : ι → ℝ) (x : X) : ℝ :=
  m x + gpRegMean κ xs σ (y - fun i ↦ m (xs i)) x

/-- Bridge expressing `ProbabilityTheory.gpPosteriorMean` via `ProbabilityTheory.gpRegMean`. -/
theorem gpPosteriorMean_eq_add_gpRegMean
    (m : X → ℝ) (κ : X → X → ℝ) (xs : ι → X) (σ : ℝ) (y : ι → ℝ) (x : X) :
    gpPosteriorMean m κ xs σ y x = m x + gpRegMean κ xs σ (y - fun i ↦ m (xs i)) x := by rfl

/-- Unfolding equation for `ProbabilityTheory.gpPosteriorMean`. -/
theorem gpPosteriorMean_def (m : X → ℝ) (κ : X → X → ℝ) (xs : ι → X) (σ : ℝ) (y : ι → ℝ) :
    gpPosteriorMean m κ xs σ y = fun x ↦
      m x + gpCrossCov κ xs x ⬝ᵥ
        ((nuggetMatrix (gpGramMatrix κ xs) (σ ^ 2))⁻¹ *ᵥ (y - fun i ↦ m (xs i))) := by rfl

@[simp, grind =]
theorem gpPosteriorMean_apply
    (m : X → ℝ) (κ : X → X → ℝ) (xs : ι → X) (σ : ℝ) (y : ι → ℝ) (x : X) :
    gpPosteriorMean m κ xs σ y x =
      m x + gpCrossCov κ xs x ⬝ᵥ
        ((nuggetMatrix (gpGramMatrix κ xs) (σ ^ 2))⁻¹ *ᵥ (y - fun i ↦ m (xs i))) := by rfl

/-- Function-space Gaussian process posterior covariance kernel at query pair `(x, x')` given
covariance kernel `κ`, sample locations `xs : ι → X`, and noise scale `σ`. -/
noncomputable def gpPosteriorCov (κ : X → X → ℝ) (xs : ι → X) (σ : ℝ) (x x' : X) : ℝ :=
  gpRegCov κ xs σ x x'

/-- Bridge identifying `ProbabilityTheory.gpPosteriorCov` with `ProbabilityTheory.gpRegCov`. -/
theorem gpPosteriorCov_eq_gpRegCov (κ : X → X → ℝ) (xs : ι → X) (σ : ℝ) :
    gpPosteriorCov κ xs σ = gpRegCov κ xs σ := by rfl

/-- Unfolding equation for `ProbabilityTheory.gpPosteriorCov`. -/
theorem gpPosteriorCov_def (κ : X → X → ℝ) (xs : ι → X) (σ : ℝ) :
    gpPosteriorCov κ xs σ = fun x x' ↦
      κ x x' - gpCrossCov κ xs x ⬝ᵥ
        ((nuggetMatrix (gpGramMatrix κ xs) (σ ^ 2))⁻¹ *ᵥ gpCrossCov κ xs x') := by rfl

@[simp, grind =]
theorem gpPosteriorCov_apply (κ : X → X → ℝ) (xs : ι → X) (σ : ℝ) (x x' : X) :
    gpPosteriorCov κ xs σ x x' =
      κ x x' - gpCrossCov κ xs x ⬝ᵥ
        ((nuggetMatrix (gpGramMatrix κ xs) (σ ^ 2))⁻¹ *ᵥ gpCrossCov κ xs x') := by rfl

/-- Function-space Gaussian process posterior marginal variance `gpPosteriorCov κ xs σ x x` at `x`.
-/
noncomputable def gpPosteriorVar (κ : X → X → ℝ) (xs : ι → X) (σ : ℝ) (x : X) : ℝ :=
  gpRegVar κ xs σ x

/-- Bridge identifying `ProbabilityTheory.gpPosteriorVar` with `ProbabilityTheory.gpRegVar`. -/
theorem gpPosteriorVar_eq_gpRegVar (κ : X → X → ℝ) (xs : ι → X) (σ : ℝ) :
    gpPosteriorVar κ xs σ = gpRegVar κ xs σ := by rfl

/-- Unfolding equation for `ProbabilityTheory.gpPosteriorVar`. -/
theorem gpPosteriorVar_def (κ : X → X → ℝ) (xs : ι → X) (σ : ℝ) :
    gpPosteriorVar κ xs σ = fun x ↦ gpPosteriorCov κ xs σ x x := by rfl

@[simp, grind =]
theorem gpPosteriorVar_apply (κ : X → X → ℝ) (xs : ι → X) (σ : ℝ) (x : X) :
    gpPosteriorVar κ xs σ x = gpPosteriorCov κ xs σ x x := by rfl

/-- Function-space Gaussian process posterior standard deviation `√(gpPosteriorVar κ xs σ x)`. -/
noncomputable def gpPosteriorStd (κ : X → X → ℝ) (xs : ι → X) (σ : ℝ) (x : X) : ℝ :=
  gpRegStd κ xs σ x

/-- Bridge identifying `ProbabilityTheory.gpPosteriorStd` with `ProbabilityTheory.gpRegStd`. -/
theorem gpPosteriorStd_eq_gpRegStd (κ : X → X → ℝ) (xs : ι → X) (σ : ℝ) :
    gpPosteriorStd κ xs σ = gpRegStd κ xs σ := by rfl

/-- Unfolding equation for `ProbabilityTheory.gpPosteriorStd`. -/
theorem gpPosteriorStd_def (κ : X → X → ℝ) (xs : ι → X) (σ : ℝ) :
    gpPosteriorStd κ xs σ = fun x ↦ Real.sqrt (gpPosteriorVar κ xs σ x) := by rfl

@[simp, grind =]
theorem gpPosteriorStd_apply (κ : X → X → ℝ) (xs : ι → X) (σ : ℝ) (x : X) :
    gpPosteriorStd κ xs σ x = Real.sqrt (gpPosteriorVar κ xs σ x) := by rfl

/-- Nonnegativity of `gpPosteriorStd`. -/
theorem gpPosteriorStd_nonneg (κ : X → X → ℝ) (xs : ι → X) (σ : ℝ) (x : X) :
    0 ≤ gpPosteriorStd κ xs σ x :=
  gpRegStd_nonneg κ xs σ x

/-- Squaring `gpPosteriorStd` recovers `gpPosteriorVar` whenever `0 ≤ gpPosteriorVar κ xs σ x`. -/
theorem sq_gpPosteriorStd {κ : X → X → ℝ} {xs : ι → X} {σ : ℝ} {x : X}
    (h : 0 ≤ gpPosteriorVar κ xs σ x) : gpPosteriorStd κ xs σ x ^ 2 = gpPosteriorVar κ xs σ x := by
  rw [gpPosteriorStd_apply]; exact Real.sq_sqrt h

/-- Exact bridge from `gpPosteriorMean` to multi-target `simpleKrigingPredMean`. -/
theorem gpPosteriorMean_eq_simpleKrigingPredMean {τ : Type*}
    (m : X → ℝ) (κ : X → X → ℝ) (xs : ι → X) (σ : ℝ) (y : ι → ℝ) (ts : τ → X) (a : τ) :
    gpPosteriorMean m κ xs σ y (ts a) =
      simpleKrigingPredMean (nuggetMatrix (gpGramMatrix κ xs) (σ ^ 2))
        (Matrix.of fun b i ↦ gpCrossCov κ xs (ts b) i)
        y (fun i ↦ m (xs i)) (fun b ↦ m (ts b)) a := by
  simp [gpPosteriorMean_apply, simpleKrigingPredMean_apply, Matrix.mulVec, dotProduct]

/-- Exact bridge from `gpPosteriorCov` Gram matrices to `simpleKrigingPredCov`. -/
theorem gpPosteriorCov_eq_simpleKrigingPredCov {τ : Type*}
    (κ : X → X → ℝ) (xs : ι → X) (σ : ℝ) (ts : τ → X) :
    gpGramMatrix (gpPosteriorCov κ xs σ) ts =
      simpleKrigingPredCov (gpGramMatrix κ ts) (Matrix.of fun a i ↦ gpCrossCov κ xs (ts a) i)
        (nuggetMatrix (gpGramMatrix κ xs) (σ ^ 2)) := by
  ext a b
  rw [gpGramMatrix_apply, gpPosteriorCov_apply, simpleKrigingPredCov_apply, gpGramMatrix_apply]
  congr 1
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, dotProduct, Matrix.mulVec,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Symmetry of `gpPosteriorCov` whenever the prior kernel `κ` is symmetric. -/
theorem gpPosteriorCov_symm {κ : X → X → ℝ} (hκ : ∀ x y, κ x y = κ y x)
    (xs : ι → X) (σ : ℝ) (x x' : X) : gpPosteriorCov κ xs σ x x' = gpPosteriorCov κ xs σ x' x :=
  gpRegCov_symm hκ xs σ x x'

/-- **Schur-complement covariance-kernel preservation**: when `IsCovarianceKernel κ` and `σ ≠ 0`,
the posterior covariance `gpPosteriorCov κ xs σ` is itself a valid covariance kernel on `X`. -/
theorem isCovarianceKernel_gpPosteriorCov {κ : X → X → ℝ}
    (hκ : IsCovarianceKernel κ) (xs : ι → X) {σ : ℝ} (hσ : σ ≠ 0) :
    IsCovarianceKernel (gpPosteriorCov κ xs σ) :=
  isCovarianceKernel_iff_posSemidef.mpr
    (posSemidef_gpRegCov (IsCovarianceKernel.posSemidef hκ) xs hσ)

/-- **Posterior variance nonnegativity** via the Schur complement whenever `IsCovarianceKernel κ`
and `σ ≠ 0`. -/
theorem gpPosteriorVar_nonneg {κ : X → X → ℝ}
    (hκ : IsCovarianceKernel κ) (xs : ι → X) {σ : ℝ} (hσ : σ ≠ 0) (x : X) :
    0 ≤ gpPosteriorVar κ xs σ x :=
  gpRegVar_nonneg (IsCovarianceKernel.posSemidef hκ) xs hσ x

/-- **Posterior variance reduction**: for any covariance kernel `κ` and noise `σ : ℝ`, conditioning
never increases variance beyond the prior `κ x x`. -/
theorem gpPosteriorVar_le_prior {κ : X → X → ℝ}
    (hκ : IsCovarianceKernel κ) (xs : ι → X) (σ : ℝ) (x : X) :
    gpPosteriorVar κ xs σ x ≤ κ x x := by
  have hnug : (nuggetMatrix (gpGramMatrix κ xs) (σ ^ 2)).PosSemidef := by
    rw [nuggetMatrix_def]
    exact (posSemidef_gpGramMatrix hκ xs).add (Matrix.PosSemidef.one.smul (sq_nonneg σ))
  have hle := simpleKrigingPredCov_le (gpGramMatrix κ fun _ : Fin 1 ↦ x)
    (Matrix.of fun _ : Fin 1 ↦ gpCrossCov κ xs x) hnug
  rw [← gpPosteriorCov_eq_simpleKrigingPredCov] at hle
  have hdiag := (Matrix.le_iff.mp hle).diag_nonneg (i := (0 : Fin 1))
  simp only [Matrix.sub_apply, gpGramMatrix_apply] at hdiag
  linarith [gpPosteriorVar_apply κ xs σ x]

private lemma gpCrossCov_eval_eq_mulVec_single (κ : X → X → ℝ) (xs : ι → X) (i : ι) :
    gpCrossCov κ xs (xs i) = gpGramMatrix κ xs *ᵥ Pi.single i 1 := by
  ext j; simp [Matrix.mulVec, dotProduct, Pi.single_apply]

/-- **Noiseless posterior mean interpolation** at `σ = 0` when `(gpGramMatrix κ xs).PosDef`. -/
theorem gpPosteriorMean_eval_of_posDef (m : X → ℝ) {κ : X → X → ℝ} {xs : ι → X}
    (hK : (gpGramMatrix κ xs).PosDef) (y : ι → ℝ) (i : ι) :
    gpPosteriorMean m κ xs 0 y (xs i) = y i := by
  have hsymm : (gpGramMatrix κ xs)ᵀ = gpGramMatrix κ xs := hK.isHermitian
  have hdet : IsUnit (gpGramMatrix κ xs).det := isUnit_iff_isUnit_det _ |>.mp hK.isUnit
  rw [gpPosteriorMean_apply, sq, zero_mul, nuggetMatrix_zero, gpCrossCov_eval_eq_mulVec_single,
    Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, hsymm, Matrix.mul_nonsing_inv _ hdet,
    Matrix.vecMul_one, dotProduct_comm, dotProduct_single_one, Pi.sub_apply, add_sub_cancel]

/-- **Noiseless posterior variance vanishing** at `σ = 0` when `(gpGramMatrix κ xs).PosDef`. -/
theorem gpPosteriorVar_eval_of_posDef
    {κ : X → X → ℝ} {xs : ι → X} (hK : (gpGramMatrix κ xs).PosDef) (i : ι) :
    gpPosteriorVar κ xs 0 (xs i) = 0 := by
  have hdet : IsUnit (gpGramMatrix κ xs).det := isUnit_iff_isUnit_det _ |>.mp hK.isUnit
  rw [gpPosteriorVar_apply, gpPosteriorCov_apply, sq, zero_mul, nuggetMatrix_zero]
  nth_rw 2 [gpCrossCov_eval_eq_mulVec_single]
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec,
    dotProduct_single_one, gpCrossCov_apply, sub_self]

/-- **Joint `(n + 1)`-dimensional observation-target Gaussian marginal law** for a mean-covariance
GP `f` observed at `xs` under independent isotropic Gaussian noise `η ~ N(0, σ ^ 2 • 1)`. -/
theorem gpJointObservation_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : X → Ω → ℝ} {m : X → ℝ} {κ : X → X → ℝ} {xs : ι → X} {xStar : X} {η : ι → Ω → ℝ} {σ : ℝ}
    (hf : IsMeanCovGaussianProcess f m κ P)
    (hη : HasLaw (fun ω ↦ WithLp.toLp 2 fun i ↦ η i ω)
      (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix ι ι ℝ))) P)
    (hindep : IndepFun
      (fun ω ↦ WithLp.toLp 2 (Sum.elim (fun i ↦ f (xs i) ω) (fun _ : Fin 1 ↦ f xStar ω)))
      (fun ω ↦ WithLp.toLp 2 fun i ↦ η i ω) P) :
    HasLaw
      (fun ω ↦ WithLp.toLp 2 (Sum.elim (fun i ↦ f (xs i) ω + η i ω) (fun _ : Fin 1 ↦ f xStar ω)))
      (multivariateGaussian
        (WithLp.toLp 2 (Sum.elim (fun i ↦ m (xs i)) (fun _ : Fin 1 ↦ m xStar)))
        (Matrix.fromBlocks (nuggetMatrix (gpGramMatrix κ xs) (σ ^ 2))
          (Matrix.replicateCol (Fin 1) (gpCrossCov κ xs xStar))
          (Matrix.replicateRow (Fin 1) (gpCrossCov κ xs xStar))
          (Matrix.of fun _ _ : Fin 1 ↦ κ xStar xStar))) P := by
  let xs' : ι ⊕ Fin 1 → X := Sum.elim xs (fun _ ↦ xStar)
  have hf_law₀ := hf.hasLaw_toLp xs'; rw [← gpGramMatrix_def] at hf_law₀
  have hf_eq : (fun ω ↦ WithLp.toLp 2 fun k ↦ f (xs' k) ω) =
      fun ω ↦ WithLp.toLp 2 (Sum.elim (fun i ↦ f (xs i) ω) (fun _ : Fin 1 ↦ f xStar ω)) := by
    ext ω (i | _) <;> rfl
  rw [hf_eq] at hf_law₀
  let L : Matrix (ι ⊕ Fin 1) ι ℝ := Matrix.of fun k j ↦ match k with
    | Sum.inl i => (1 : Matrix ι ι ℝ) i j
    | Sum.inr _ => 0
  let pad : EuclideanSpace ℝ ι → EuclideanSpace ℝ (ι ⊕ Fin 1) := fun u ↦ L.toEuclideanLin u
  have hpad_meas : Measurable pad := L.toEuclideanLin.toContinuousLinearMap.measurable
  have hSη : (σ ^ 2 • (1 : Matrix ι ι ℝ)).PosSemidef := Matrix.PosSemidef.one.smul (sq_nonneg σ)
  have hpad_law : HasLaw (pad ∘ fun ω ↦ WithLp.toLp 2 fun i ↦ η i ω)
      (multivariateGaussian 0 (Matrix.fromBlocks (σ ^ 2 • (1 : Matrix ι ι ℝ)) 0 0 0)) P := by
    refine ⟨hpad_meas.comp_aemeasurable hη.aemeasurable, ?_⟩
    rw [← AEMeasurable.map_map_of_aemeasurable hpad_meas.aemeasurable hη.aemeasurable, hη.map_eq]
    have hmap := TauCeti.Probability.map_affine_multivariateGaussian
      (0 : EuclideanSpace ℝ ι) hSη L 0
    have hLcov : L * (σ ^ 2 • (1 : Matrix ι ι ℝ)) * Lᵀ =
        Matrix.fromBlocks (σ ^ 2 • (1 : Matrix ι ι ℝ)) 0 0 0 := by
      ext (i | _) (j | _) <;> simp [L, Matrix.mul_apply, Matrix.one_apply]
    rw [hLcov] at hmap; simpa [pad] using hmap
  have hindep_pad : IndepFun
      (fun ω ↦ WithLp.toLp 2 (Sum.elim (fun i ↦ f (xs i) ω) (fun _ : Fin 1 ↦ f xStar ω)))
      (pad ∘ fun ω ↦ WithLp.toLp 2 fun i ↦ η i ω) P := hindep.comp measurable_id hpad_meas
  have hsum := hindep_pad.hasLaw_add_multivariateGaussian hf_law₀ hpad_law
    (posSemidef_gpGramMatrix hf.isCovarianceKernel xs') (posSemidef_fromBlocks_smul_one_zero σ)
  have hvec : ((fun ω ↦ WithLp.toLp 2 (Sum.elim (fun i ↦ f (xs i) ω) (fun _ : Fin 1 ↦ f xStar ω))) +
        (pad ∘ fun ω ↦ WithLp.toLp 2 fun i ↦ η i ω)) =
      fun ω ↦ WithLp.toLp 2
        (Sum.elim (fun i ↦ f (xs i) ω + η i ω) (fun _ : Fin 1 ↦ f xStar ω)) := by
    ext ω (i | _) <;> simp [pad, L, Matrix.mulVec, dotProduct, Matrix.one_apply]
  have hmean : (WithLp.toLp 2 fun k ↦ m (xs' k)) + 0 =
      WithLp.toLp 2 (Sum.elim (fun i ↦ m (xs i)) (fun _ : Fin 1 ↦ m xStar)) := by
    ext (i | _) <;> simp [xs']
  have hcov : gpGramMatrix κ xs' + Matrix.fromBlocks (σ ^ 2 • (1 : Matrix ι ι ℝ)) 0 0 0 =
      Matrix.fromBlocks (nuggetMatrix (gpGramMatrix κ xs) (σ ^ 2))
        (Matrix.replicateCol (Fin 1) (gpCrossCov κ xs xStar))
        (Matrix.replicateRow (Fin 1) (gpCrossCov κ xs xStar))
        (Matrix.of fun _ _ : Fin 1 ↦ κ xStar xStar) := by
    ext (i | _) (j | _) <;> simp [xs', nuggetMatrix_def, hf.isCovarianceKernel.symm]
  rwa [hvec, hmean, hcov] at hsum

private lemma gpPosteriorMean_eq_add_sum
    (m : X → ℝ) (κ : X → X → ℝ) (xs : ι → X) (σ : ℝ) (y : ι → ℝ) :
    gpPosteriorMean m κ xs σ y = fun x ↦ m x + ∑ i : ι, κ (xs i) x *
      (((nuggetMatrix (gpGramMatrix κ xs) (σ ^ 2))⁻¹ *ᵥ (y - fun j ↦ m (xs j))) i) := by
  ext x; simp [gpPosteriorMean_apply, dotProduct]

private lemma gpPosteriorVar_eq_sub_sum (κ : X → X → ℝ) (xs : ι → X) (σ : ℝ) :
    gpPosteriorVar κ xs σ = fun x ↦ κ x x - ∑ i : ι, κ (xs i) x *
      ∑ j : ι, (nuggetMatrix (gpGramMatrix κ xs) (σ ^ 2))⁻¹ i j * κ (xs j) x := by
  ext x; simp [gpPosteriorVar_apply, gpPosteriorCov_apply, dotProduct, Matrix.mulVec]

end PosteriorFunctions

/-! ### 2. Smoothness, Lipschitz regularity, and non-convex sharpness -/

section SmoothnessAndLipschitz

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι] [DecidableEq ι]

/-- `C^k` smoothness of `gpPosteriorMean` on `s : Set E` from `ContDiffOn ℝ k` of `m` and each
section `x ↦ κ (xs i) x`. -/
theorem contDiffOn_gpPosteriorMean {m : E → ℝ} {κ : E → E → ℝ} {xs : ι → E}
    {s : Set E} {k : WithTop ℕ∞} (σ : ℝ) (y : ι → ℝ)
    (hm : ContDiffOn ℝ k m s) (hκ : ∀ i : ι, ContDiffOn ℝ k (fun x ↦ κ (xs i) x) s) :
    ContDiffOn ℝ k (gpPosteriorMean m κ xs σ y) s := by
  rw [gpPosteriorMean_eq_add_sum]
  exact hm.add (ContDiffOn.sum fun i _ ↦ (hκ i).mul contDiffOn_const)

/-- `C^k` smoothness of `gpPosteriorMean` on `s` from `ContDiffOn ℝ k (Function.uncurry κ)` on
`s ×ˢ s` when `∀ i, xs i ∈ s`. -/
theorem contDiffOn_gpPosteriorMean_of_uncurry {m : E → ℝ} {κ : E → E → ℝ} {xs : ι → E}
    {s : Set E} {k : WithTop ℕ∞} (σ : ℝ) (y : ι → ℝ) (hm : ContDiffOn ℝ k m s)
    (hκ : ContDiffOn ℝ k (Function.uncurry κ) (s ×ˢ s)) (hxs : ∀ i : ι, xs i ∈ s) :
    ContDiffOn ℝ k (gpPosteriorMean m κ xs σ y) s :=
  contDiffOn_gpPosteriorMean σ y hm fun i ↦
    hκ.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hx ↦ ⟨hxs i, hx⟩

/-- Global `C^k` smoothness of `gpPosteriorMean` from `ContDiff ℝ k` of `m` and sections. -/
theorem contDiff_gpPosteriorMean {m : E → ℝ} {κ : E → E → ℝ} {xs : ι → E} {k : WithTop ℕ∞}
    (σ : ℝ) (y : ι → ℝ) (hm : ContDiff ℝ k m) (hκ : ∀ i : ι, ContDiff ℝ k (fun x ↦ κ (xs i) x)) :
    ContDiff ℝ k (gpPosteriorMean m κ xs σ y) := by
  rw [gpPosteriorMean_eq_add_sum]; exact hm.add (ContDiff.sum fun i _ ↦ (hκ i).mul contDiff_const)

/-- Global `C^k` smoothness of `gpPosteriorMean` from `ContDiff ℝ k (Function.uncurry κ)`. -/
theorem contDiff_gpPosteriorMean_of_uncurry {m : E → ℝ} {κ : E → E → ℝ} {xs : ι → E}
    {k : WithTop ℕ∞} (σ : ℝ) (y : ι → ℝ) (hm : ContDiff ℝ k m)
    (hκ : ContDiff ℝ k (Function.uncurry κ)) : ContDiff ℝ k (gpPosteriorMean m κ xs σ y) :=
  contDiff_gpPosteriorMean (xs := xs) σ y hm fun _ ↦ hκ.comp (contDiff_const.prodMk contDiff_id)

/-- `C^k` smoothness of `gpPosteriorVar` on `s : Set E`. -/
theorem contDiffOn_gpPosteriorVar {κ : E → E → ℝ} {xs : ι → E} {s : Set E} {k : WithTop ℕ∞}
    (σ : ℝ) (hdiag : ContDiffOn ℝ k (fun x ↦ κ x x) s)
    (hκ : ∀ i : ι, ContDiffOn ℝ k (fun x ↦ κ (xs i) x) s) :
    ContDiffOn ℝ k (gpPosteriorVar κ xs σ) s := by
  rw [gpPosteriorVar_eq_sub_sum]
  exact hdiag.sub (ContDiffOn.sum fun i _ ↦
    (hκ i).mul (ContDiffOn.sum fun j _ ↦ contDiffOn_const.mul (hκ j)))

/-- Global `C^k` smoothness of `gpPosteriorVar`. -/
theorem contDiff_gpPosteriorVar {κ : E → E → ℝ} {xs : ι → E} {k : WithTop ℕ∞} (σ : ℝ)
    (hdiag : ContDiff ℝ k (fun x ↦ κ x x)) (hκ : ∀ i : ι, ContDiff ℝ k (fun x ↦ κ (xs i) x)) :
    ContDiff ℝ k (gpPosteriorVar κ xs σ) := by
  rw [gpPosteriorVar_eq_sub_sum]
  exact hdiag.sub (ContDiff.sum fun i _ ↦
    (hκ i).mul (ContDiff.sum fun j _ ↦ contDiff_const.mul (hκ j)))

/-- Continuity of `gpPosteriorStd` on `s : Set E`. -/
theorem continuousOn_gpPosteriorStd {κ : E → E → ℝ} {xs : ι → E} {s : Set E} (σ : ℝ)
    (hdiag : ContinuousOn (fun x ↦ κ x x) s)
    (hκ : ∀ i : ι, ContinuousOn (fun x ↦ κ (xs i) x) s) :
    ContinuousOn (gpPosteriorStd κ xs σ) s := by
  rw [gpPosteriorStd_def]
  exact Real.continuous_sqrt.comp_continuousOn (contDiffOn_zero.mp
    (contDiffOn_gpPosteriorVar σ (contDiffOn_zero.mpr hdiag) fun i ↦ contDiffOn_zero.mpr (hκ i)))

/-- Global continuity of `gpPosteriorStd`. -/
theorem continuous_gpPosteriorStd {κ : E → E → ℝ} {xs : ι → E} (σ : ℝ)
    (hdiag : Continuous (fun x ↦ κ x x)) (hκ : ∀ i : ι, Continuous (fun x ↦ κ (xs i) x)) :
    Continuous (gpPosteriorStd κ xs σ) := by
  rw [← continuousOn_univ]
  exact continuousOn_gpPosteriorStd σ hdiag.continuousOn fun i ↦ (hκ i).continuousOn

private lemma locallyLipschitzOn_mono {α β : Type*} [PseudoEMetricSpace α] [PseudoEMetricSpace β]
    {s t : Set α} {f : α → β} (hst : t ⊆ s) (hf : LocallyLipschitzOn s f) :
    LocallyLipschitzOn t f := fun x hx ↦
  let ⟨K, u, hu, hLip⟩ := hf (hst hx); ⟨K, u, nhdsWithin_mono x hst hu, hLip⟩

/-- **Local Lipschitz regularity of `gpPosteriorMean` on convex sets** when `1 ≤ k`. -/
theorem locallyLipschitzOn_gpPosteriorMean_of_convex {m : E → ℝ} {κ : E → E → ℝ} {xs : ι → E}
    {s : Set E} {k : WithTop ℕ∞} (σ : ℝ) (y : ι → ℝ) (hk : 1 ≤ k) (hs : Convex ℝ s)
    (hm : ContDiffOn ℝ k m s) (hκ : ∀ i : ι, ContDiffOn ℝ k (fun x ↦ κ (xs i) x) s) :
    LocallyLipschitzOn s (gpPosteriorMean m κ xs σ y) :=
  ((contDiffOn_gpPosteriorMean σ y hm hκ).of_le hk).locallyLipschitzOn hs

/-- **Global local Lipschitz regularity of `gpPosteriorMean`** when `1 ≤ k`. -/
theorem locallyLipschitz_gpPosteriorMean {m : E → ℝ} {κ : E → E → ℝ} {xs : ι → E}
    {k : WithTop ℕ∞} (σ : ℝ) (y : ι → ℝ) (hk : 1 ≤ k) (hm : ContDiff ℝ k m)
    (hκ : ∀ i : ι, ContDiff ℝ k (fun x ↦ κ (xs i) x)) :
    LocallyLipschitz (gpPosteriorMean m κ xs σ y) := by
  rw [← locallyLipschitzOn_univ]
  exact locallyLipschitzOn_gpPosteriorMean_of_convex σ y hk convex_univ
    hm.contDiffOn fun i ↦ (hκ i).contDiffOn

/-- **Uniform Lipschitz bound on compact subsets** `K ⊆ s` of a convex `C^k` (`1 ≤ k`) domain `s`.
-/
theorem exists_lipschitzOnWith_gpPosteriorMean_of_isCompact
    {m : E → ℝ} {κ : E → E → ℝ} {xs : ι → E} {s K : Set E} {k : WithTop ℕ∞}
    (σ : ℝ) (y : ι → ℝ) (hk : 1 ≤ k) (hs : Convex ℝ s) (hK : IsCompact K) (hKs : K ⊆ s)
    (hm : ContDiffOn ℝ k m s) (hκ : ∀ i : ι, ContDiffOn ℝ k (fun x ↦ κ (xs i) x) s) :
    ∃ L : ℝ≥0, LipschitzOnWith L (gpPosteriorMean m κ xs σ y) K := by
  have hloc := locallyLipschitzOn_gpPosteriorMean_of_convex σ y hk hs hm hκ
  exact (locallyLipschitzOn_mono hKs hloc).exists_lipschitzOnWith_of_compact hK

end SmoothnessAndLipschitz

section SquaredExpAndCounterexample

/-- Arbitrary-order joint smoothness of `squaredExpKernel` on any real inner-product space `F`. -/
theorem contDiff_squaredExpKernel {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (lam beta : ℝ) (k : WithTop ℕ∞) :
    ContDiff ℝ k (Function.uncurry (squaredExpKernel (V := F) lam beta)) := by
  have heq : Function.uncurry (squaredExpKernel (V := F) lam beta) =
      fun pq : F × F ↦ lam * rbfKernel (1 / (2 * beta ^ 2)) pq.1 pq.2 := by
    ext ⟨x, y⟩
    rw [Function.uncurry_apply_pair, squaredExpKernel_apply, rbfKernel_def]
    congr 2
    ring
  rw [heq]
  exact contDiff_const.mul ((contDiff_rbfKernel (V := F) (1 / (2 * beta ^ 2))).of_le le_top)

private noncomputable def invSeq (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

private noncomputable def oscC1Fun (x : ℝ) : ℝ :=
  @ite ℝ (∃ n : ℕ, Odd n ∧ x = invSeq n) (Classical.propDecidable _) (|x| * Real.sqrt |x|) 0

private lemma abs_oscC1Fun_le (x : ℝ) : |oscC1Fun x| ≤ |x| * Real.sqrt |x| := by
  classical
  dsimp [oscC1Fun]; split_ifs
  · rw [abs_of_nonneg (mul_nonneg (abs_nonneg x) (Real.sqrt_nonneg _))]
  · rw [abs_zero]; exact mul_nonneg (abs_nonneg x) (Real.sqrt_nonneg _)

private lemma invSeq_sub_ge_of_lt {a b : ℕ} (hab : a < b) :
    1 / (((a : ℝ) + 1) * ((a : ℝ) + 2)) ≤ invSeq a - invSeq b := by
  have hab1 : (a : ℝ) + 1 ≤ b := by exact_mod_cast Nat.succ_le_of_lt hab
  have hle : invSeq b ≤ 1 / ((a : ℝ) + 2) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  have hstep : invSeq a - 1 / ((a : ℝ) + 2) = 1 / (((a : ℝ) + 1) * ((a : ℝ) + 2)) := by
    dsimp [invSeq]; field_simp; ring
  linarith

private lemma isolated_invSeq (m : ℕ) :
    let S : Set ℝ := insert 0 (Set.range invSeq)
    ∃ δ > 0, ∀ y ∈ S, |y - invSeq m| < δ → y = invSeq m := by
  let D : ℝ := ((m : ℝ) + 1) * ((m : ℝ) + 2)
  have hD : 0 < D := by positivity
  let δ : ℝ := 1 / (2 * D)
  have hδ : 0 < δ := by positivity
  have h2δ : 2 * δ = 1 / D := by dsimp [δ]; field_simp
  refine ⟨δ, hδ, fun y hy hdist ↦ ?_⟩
  rcases hy with rfl | ⟨k, rfl⟩
  · exfalso
    have hge : 1 / D ≤ invSeq m := by
      dsimp [D, invSeq]; exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
    rw [zero_sub, abs_neg, abs_of_pos (by dsimp [invSeq]; positivity)] at hdist; linarith
  · rcases lt_trichotomy k m with hkm | rfl | hmk
    · exfalso
      have hgap := invSeq_sub_ge_of_lt hkm
      have hk : (k : ℝ) ≤ m := Nat.cast_le.mpr hkm.le
      have hge : 1 / D ≤ 1 / (((k : ℝ) + 1) * ((k : ℝ) + 2)) :=
        one_div_le_one_div_of_le (by positivity) (by dsimp [D]; nlinarith)
      linarith [le_abs_self (invSeq k - invSeq m)]
    · rfl
    · exfalso
      have hgap := invSeq_sub_ge_of_lt hmk
      have habs : invSeq m - invSeq k ≤ |invSeq k - invSeq m| := by
        rw [abs_sub_comm]; exact le_abs_self _
      linarith

private lemma hasFDerivWithinAt_oscC1Fun :
    let S : Set ℝ := insert 0 (Set.range invSeq)
    ∀ x ∈ S, HasFDerivWithinAt oscC1Fun (0 : ℝ →L[ℝ] ℝ) S x := by
  intro S x hx
  rcases hx with rfl | ⟨m, rfl⟩
  · rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro c hc
    have h0 : oscC1Fun 0 = 0 := by simpa using abs_oscC1Fun_le 0
    refine Filter.mem_of_superset (nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 (sq_pos_of_pos hc)))
      fun y hy ↦ ?_
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hy
    have hsqrt : Real.sqrt |y| ≤ c := (Real.sqrt_le_sqrt hy.le).trans_eq (Real.sqrt_sq hc.le)
    calc ‖oscC1Fun y - oscC1Fun 0 - (0 : ℝ →L[ℝ] ℝ) (y - 0)‖
        = |oscC1Fun y| := by simp [h0]
      _ ≤ |y| * Real.sqrt |y| := abs_oscC1Fun_le y
      _ ≤ |y| * c := mul_le_mul_of_nonneg_left hsqrt (abs_nonneg y)
      _ = c * ‖y - 0‖ := by rw [sub_zero, Real.norm_eq_abs, mul_comm]
  · obtain ⟨δ, hδ, hiso⟩ := isolated_invSeq m
    have hev : oscC1Fun =ᶠ[𝓝[S] invSeq m] fun _ ↦ oscC1Fun (invSeq m) := by
      change ∀ᶠ y in 𝓝[S] invSeq m, oscC1Fun y = oscC1Fun (invSeq m)
      rw [Filter.Eventually, mem_nhdsWithin]
      refine ⟨Metric.ball (invSeq m) δ, Metric.isOpen_ball, Metric.mem_ball_self hδ, ?_⟩
      rintro y ⟨hy_ball, hy_S⟩
      rw [Metric.mem_ball, Real.dist_eq] at hy_ball
      exact congr_arg oscC1Fun (hiso y hy_S hy_ball)
    exact (hasFDerivWithinAt_const (oscC1Fun (invSeq m)) (invSeq m) S).congr_of_eventuallyEq
      hev rfl

/-- **Sharpness of convexity for local Lipschitz regularity**: there exist a nonempty compact
(hence closed) set `s : Set ℝ` and a function `f : ℝ → ℝ` such that `ContDiffOn ℝ 1 f s`, yet
`¬ LocallyLipschitzOn s f`. -/
theorem exists_contDiffOn_isClosed_not_locallyLipschitzOn :
    ∃ (s : Set ℝ) (f : ℝ → ℝ),
      s.Nonempty ∧ IsCompact s ∧ IsClosed s ∧ ContDiffOn ℝ 1 f s ∧ ¬ LocallyLipschitzOn s f := by
  let S : Set ℝ := insert 0 (Set.range invSeq)
  have hS_compact : IsCompact S :=
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).isCompact_insert_range
  let p : ℝ → FormalMultilinearSeries ℝ ℝ ℝ := fun x m ↦ match m with
    | 0 => (continuousMultilinearCurryFin0 ℝ ℝ ℝ).symm (oscC1Fun x)
    | _ + 1 => 0
  have hjet : HasFTaylorSeriesUpToOn (1 : ℕ∞) oscC1Fun p S := by
    refine ⟨fun x _ ↦ by simp [p], ?_, ?_⟩
    · intro m hm x hx
      have hm' : m < 1 := by exact_mod_cast hm
      have hm0 : m = 0 := by omega
      subst hm0
      have hcl : (p x 1).curryLeft = 0 := by ext; simp [p]
      have hcomp : ((continuousMultilinearCurryFin0 ℝ ℝ ℝ).toContinuousLinearEquiv ∘
          fun y ↦ p y 0) = oscC1Fun := by ext y; simp [p]
      rw [hcl, ← ((continuousMultilinearCurryFin0 ℝ ℝ ℝ).toContinuousLinearEquiv
        ).comp_hasFDerivWithinAt_iff, hcomp, ContinuousLinearMap.comp_zero]
      exact hasFDerivWithinAt_oscC1Fun x hx
    · intro m hm
      have hm_le : m ≤ 1 := by exact_mod_cast hm
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm_le with rfl | rfl
      · exact (continuousMultilinearCurryFin0 ℝ ℝ ℝ).symm.continuous.comp_continuousOn
          fun x hx ↦ (hasFDerivWithinAt_oscC1Fun x hx).continuousWithinAt
      · exact continuousOn_const
  refine ⟨S, oscC1Fun, ⟨0, Set.mem_insert 0 _⟩, hS_compact, hS_compact.isClosed,
    hjet.contDiffOn, ?_⟩
  intro hloc
  obtain ⟨K, t, ht, hLip⟩ := hloc (Set.mem_insert 0 _)
  rw [mem_nhdsWithin] at ht
  obtain ⟨u, hu_open, hu0, huS⟩ := ht
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hu_open 0 hu0
  obtain ⟨k, hk⟩ := exists_nat_gt (max ((K : ℝ) ^ 2) (1 / r))
  have hk_r : 1 / r < k := lt_of_le_of_lt (le_max_right _ _) hk
  have hk_K : (K : ℝ) ^ 2 < k := lt_of_le_of_lt (le_max_left _ _) hk
  have hk_pos : (0 : ℝ) < k := lt_trans (div_pos zero_lt_one hr) hk_r
  let n₁ : ℕ := 2 * k + 1
  let n₂ : ℕ := 2 * k + 2
  have hn₁_pos : 0 < invSeq n₁ := by dsimp [invSeq]; positivity
  have hn₂_pos : 0 < invSeq n₂ := by dsimp [invSeq]; positivity
  have hn₁_lt_r : invSeq n₁ < r := by
    have hlt : (k : ℝ) < (n₁ : ℝ) + 1 := by dsimp [n₁]; push_cast; linarith
    calc invSeq n₁ < 1 / (k : ℝ) := one_div_lt_one_div_of_lt hk_pos hlt
      _ < r := (div_lt_iff₀ hk_pos).mpr ((div_lt_iff₀ hr).mp hk_r |>.trans_eq (mul_comm _ _))
  have hn₂_le : invSeq n₂ ≤ invSeq n₁ := by
    dsimp [invSeq, n₁, n₂]; exact one_div_le_one_div_of_le (by positivity) (by push_cast; linarith)
  have hn₂_lt_r : invSeq n₂ < r := lt_of_le_of_lt hn₂_le hn₁_lt_r
  have hmem₁ : invSeq n₁ ∈ t := huS ⟨hball (by simpa [Metric.mem_ball, abs_of_pos hn₁_pos]
    using hn₁_lt_r), Set.mem_insert_of_mem _ ⟨n₁, rfl⟩⟩
  have hmem₂ : invSeq n₂ ∈ t := huS ⟨hball (by simpa [Metric.mem_ball, abs_of_pos hn₂_pos]
    using hn₂_lt_r), Set.mem_insert_of_mem _ ⟨n₂, rfl⟩⟩
  have hfn₁ : oscC1Fun (invSeq n₁) = invSeq n₁ * Real.sqrt (invSeq n₁) := by
    classical
    have hex : ∃ n : ℕ, Odd n ∧ invSeq n₁ = invSeq n := ⟨n₁, ⟨k, rfl⟩, rfl⟩
    simp [oscC1Fun, hex, abs_of_pos hn₁_pos]
  have hfn₂ : oscC1Fun (invSeq n₂) = 0 := by
    classical
    have hnot : ¬ ∃ n : ℕ, Odd n ∧ invSeq n₂ = invSeq n := by
      rintro ⟨n, ⟨m, hm⟩, heq⟩; simp only [invSeq, one_div, _root_.inv_inj] at heq
      have hnat : n₂ = n := by exact_mod_cast add_right_cancel heq
      omega
    simp [oscC1Fun, hnot]
  have hbound := hLip.dist_le_mul (invSeq n₁) hmem₁ (invSeq n₂) hmem₂
  rw [hfn₁, hfn₂, Real.dist_eq, sub_zero,
    abs_of_nonneg (mul_nonneg hn₁_pos.le (Real.sqrt_nonneg _)), Real.dist_eq] at hbound
  have hdiff : |invSeq n₁ - invSeq n₂| < invSeq n₁ ^ 2 := by
    have hsub : invSeq n₁ - invSeq n₂ = 1 / (((n₁ : ℝ) + 1) * ((n₁ : ℝ) + 2)) := by
      dsimp [invSeq, n₁, n₂]; push_cast; field_simp; ring
    rw [abs_of_pos (by rw [hsub]; positivity), hsub]; dsimp [invSeq]; rw [div_pow, one_pow]
    exact one_div_lt_one_div_of_lt (by positivity) (by nlinarith)
  have hK_pos : 0 < (K : ℝ) := by
    by_contra hK0
    rw [le_antisymm (not_lt.mp hK0) K.coe_nonneg, zero_mul] at hbound
    exact not_lt_of_ge hbound (mul_pos hn₁_pos (Real.sqrt_pos.mpr hn₁_pos))
  have hlt2 : Real.sqrt (invSeq n₁) < (K : ℝ) * invSeq n₁ := by
    have := lt_of_le_of_lt hbound (mul_lt_mul_of_pos_left hdiff hK_pos); nlinarith [hn₁_pos]
  have hsq := pow_lt_pow_left₀ hlt2 (Real.sqrt_nonneg _) two_ne_zero
  rw [Real.sq_sqrt hn₁_pos.le, mul_pow] at hsq
  have hinv_gt : 1 < (K : ℝ) ^ 2 * invSeq n₁ := by nlinarith [hn₁_pos]
  dsimp [invSeq] at hinv_gt; rw [mul_one_div, one_lt_div (by positivity)] at hinv_gt
  have : (k : ℝ) < (n₁ : ℝ) + 1 := by dsimp [n₁]; push_cast; linarith
  linarith

end SquaredExpAndCounterexample

/-! ### 3. Gaussian confidence intervals and Pontryagin chance-constraint tightening -/

section GaussianAndPontryagin

/-- Exact centered symmetric confidence-interval probability of a one-dimensional Gaussian law
`gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩` (`0 < σ`, `0 ≤ k`) in terms of `TauCeti.Real.erf`. -/
theorem gaussianReal_real_Icc_centered_eq_erf (μ : ℝ) {σ k : ℝ} (hσ : 0 < σ) (hk : 0 ≤ k) :
    (gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩).real (Set.Icc (μ - k * σ) (μ + k * σ)) =
      TauCeti.Real.erf (k / Real.sqrt 2) := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hv : v ≠ 0 := fun h0 ↦ (sq_pos_of_pos hσ).ne' (congr_arg Nonneg.val h0)
  have hlr : μ - k * σ ≤ μ + k * σ := by linarith [mul_nonneg hk hσ.le]
  have hcdf := TauCeti.Probability.measureReal_gaussianReal_eq_cdf_zero_one μ hv hlr
    Ioo_subset_Icc_self Subset.rfl
  have hsqrt : Real.sqrt (v : ℝ) = σ := Real.sqrt_sq hσ.le
  have hr : (μ + k * σ - μ) / Real.sqrt (v : ℝ) = k := by
    rw [hsqrt, add_sub_cancel_left, mul_div_cancel_right₀ _ hσ.ne']
  have hl : (μ - k * σ - μ) / Real.sqrt (v : ℝ) = -k := by
    rw [hsqrt, sub_right_comm, sub_self, zero_sub, neg_mul_eq_neg_mul,
      mul_div_cancel_right₀ _ hσ.ne']
  rw [hcdf, hr, hl, TauCeti.Probability.cdf_gaussianReal_zero_one,
    TauCeti.Probability.cdf_gaussianReal_zero_one, neg_div, TauCeti.Real.erf_neg]; ring

/-- Random-variable version of `gaussianReal_real_Icc_centered_eq_erf`. -/
theorem HasLaw.measureReal_Icc_centered_eq_erf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {μ σ k : ℝ}
    (hX : HasLaw X (gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩) P) (hσ : 0 < σ) (hk : 0 ≤ k) :
    P.real {ω | X ω ∈ Set.Icc (μ - k * σ) (μ + k * σ)} = TauCeti.Real.erf (k / Real.sqrt 2) := by
  rw [Measure.real, show {ω | X ω ∈ Set.Icc (μ - k * σ) (μ + k * σ)} =
      X ⁻¹' Set.Icc (μ - k * σ) (μ + k * σ) from rfl,
    ← Measure.map_apply_of_aemeasurable hX.aemeasurable measurableSet_Icc, hX.map_eq,
    ← Measure.real]
  exact gaussianReal_real_Icc_centered_eq_erf μ hσ hk

/-- **General Pontryagin event inclusion**: if `μ ∈ Y_set.pontryaginDiff R`, then centered
deviation membership `Y ω - μ ∈ R` implies target membership `Y ω ∈ Y_set`. -/
theorem sub_mem_subset_of_mem_pontryaginDiff {Ω E : Type*} [AddCommGroup E]
    (Y : Ω → E) {μ : E} {R Y_set : Set E} (hμ : μ ∈ Y_set.pontryaginDiff R) :
    {ω | Y ω - μ ∈ R} ⊆ {ω | Y ω ∈ Y_set} := fun ω hω ↦ by
  simpa [add_sub_cancel] using Set.mem_pontryaginDiff_iff.mp hμ (Y ω - μ) hω

/-- **Vector-valued Pontryagin chance-constraint lower bound**: under `[IsFiniteMeasure P]`, if
`μ ∈ Y_set.pontryaginDiff R` and `p_Y ≤ P.real {ω | Y ω - μ ∈ R}`, then
`p_Y ≤ P.real {ω | Y ω ∈ Y_set}`. -/
theorem measureReal_mem_ge_of_mem_pontryaginDiff {Ω E : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] [AddCommGroup E]
    {Y : Ω → E} {μ : E} {R Y_set : Set E} {p_Y : ℝ}
    (hμ : μ ∈ Y_set.pontryaginDiff R) (hp : p_Y ≤ P.real {ω | Y ω - μ ∈ R}) :
    p_Y ≤ P.real {ω | Y ω ∈ Y_set} :=
  hp.trans (ENNReal.toReal_mono (measure_ne_top P _)
    (measure_mono (sub_mem_subset_of_mem_pontryaginDiff Y hμ)))

/-- **Scalar Gaussian interval chance-constraint bridge**: if `X` has law
`gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩` (`0 < σ`, `0 ≤ k`) and
`μ ∈ (Set.Icc a b).pontryaginDiff (Set.Icc (-k * σ) (k * σ))`, then `a ≤ μ - k * σ`,
`μ + k * σ ≤ b`, and `TauCeti.Real.erf (k / √2) ≤ P.real {ω | X ω ∈ Set.Icc a b}`. -/
theorem HasLaw.measureReal_Icc_ge_erf_of_mem_pontryaginDiff
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ} {μ σ k a b : ℝ}
    (hX : HasLaw X (gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩) P) (hσ : 0 < σ) (hk : 0 ≤ k)
    (hμ : μ ∈ (Set.Icc a b).pontryaginDiff (Set.Icc (-k * σ) (k * σ))) :
    a ≤ μ - k * σ ∧ μ + k * σ ≤ b ∧
      TauCeti.Real.erf (k / Real.sqrt 2) ≤ P.real {ω | X ω ∈ Set.Icc a b} := by
  have _ : IsProbabilityMeasure P := ⟨by
    rw [← Set.preimage_univ (f := X),
      ← Measure.map_apply_of_aemeasurable hX.aemeasurable MeasurableSet.univ, hX.map_eq]
    exact @measure_univ _ _ _ (instIsProbabilityMeasureGaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩)⟩
  have hks : 0 ≤ k * σ := mul_nonneg hk hσ.le
  refine ⟨by linarith [(Set.mem_pontryaginDiff_iff.mp hμ (-k * σ) ⟨le_rfl, by linarith⟩).1],
    by linarith [(Set.mem_pontryaginDiff_iff.mp hμ (k * σ) ⟨by linarith, le_rfl⟩).2], ?_⟩
  have hsub : {ω | X ω ∈ Set.Icc (μ - k * σ) (μ + k * σ)} =
      {ω | X ω - μ ∈ Set.Icc (-k * σ) (k * σ)} := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_Icc]
    constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  refine measureReal_mem_ge_of_mem_pontryaginDiff hμ ?_
  rw [← hsub, hX.measureReal_Icc_centered_eq_erf hσ hk]

/-- **Multi-constraint union-bound Pontryagin chance-constraint bridge**: on a probability space,
if `μ ∈ Y_set.pontryaginDiff {v | ∀ i : ι, v ∈ R i}` for finite `ι` and each `{ω | Y ω - μ ∈ R i}`
is measurable with probability at least `1 - ε i`, then `1 - ∑ i, ε i ≤ P.real {ω | Y ω ∈ Y_set}`.
-/
theorem measureReal_mem_ge_one_sub_sum_of_mem_pontryaginDiff
    {Ω E ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [AddCommGroup E] [Fintype ι] {Y : Ω → E} {μ : E} {R : ι → Set E} {Y_set : Set E} {ε : ι → ℝ}
    (hμ : μ ∈ Y_set.pontryaginDiff {v | ∀ i, v ∈ R i})
    (hmeas : ∀ i, MeasurableSet {ω | Y ω - μ ∈ R i})
    (hprob : ∀ i, 1 - ε i ≤ P.real {ω | Y ω - μ ∈ R i}) :
    1 - ∑ i : ι, ε i ≤ P.real {ω | Y ω ∈ Y_set} := by
  refine measureReal_mem_ge_of_mem_pontryaginDiff hμ ?_
  let A : Set Ω := ⋂ i : ι, {ω | Y ω - μ ∈ R i}
  have hA_meas : MeasurableSet A := MeasurableSet.iInter hmeas
  rw [show {ω | Y ω - μ ∈ {v | ∀ i, v ∈ R i}} = A by ext ω; simp [A]]
  have hunion : P.real Aᶜ ≤ ∑ i : ι, P.real ({ω | Y ω - μ ∈ R i})ᶜ := by
    rw [Set.compl_iInter]; exact measureReal_iUnion_fintype_le _
  have hterm : ∑ i : ι, P.real ({ω | Y ω - μ ∈ R i})ᶜ ≤ ∑ i : ι, ε i :=
    Finset.sum_le_sum fun i _ ↦ by
      rw [probReal_compl_eq_one_sub (μ := P) (hmeas i)]; linarith [hprob i]
  linarith [probReal_compl_eq_one_sub (μ := P) hA_meas]

end GaussianAndPontryagin

/-! ### 4. Concrete two-site planar posterior and Gaussian confidence witness -/

section Witness

/-- Concrete two-site witness on `EuclideanSpace ℝ (Fin 2)` instantiating `gpPosteriorMean`,
`gpPosteriorVar`, `gpPosteriorStd`, smooth/locally-Lipschitz regularity, and `erf` bounds. -/
private theorem exists_gpPosterior_fin_two_witness :
    ∃ (xs : Fin 2 → EuclideanSpace ℝ (Fin 2)) (y : Fin 2 → ℝ),
      let κ := squaredExpKernel (V := EuclideanSpace ℝ (Fin 2)) 1 1
      Function.Injective xs ∧ (gpGramMatrix κ xs).PosDef ∧
      gpPosteriorMean 0 κ xs 0 y (xs 0) = 1 ∧ gpPosteriorMean 0 κ xs 0 y (xs 1) = -1 ∧
      gpPosteriorVar κ xs 0 (xs 0) = 0 ∧
      (∀ x, 0 ≤ gpPosteriorVar κ xs 1 x ∧ gpPosteriorVar κ xs 1 x ≤ 1 ∧
        gpPosteriorStd κ xs 1 x ^ 2 = gpPosteriorVar κ xs 1 x) ∧
      ContDiff ℝ (⊤ : ℕ∞) (gpPosteriorMean 0 κ xs 1 y) ∧
      LocallyLipschitz (gpPosteriorMean 0 κ xs 1 y) ∧
      (gaussianReal 0 ⟨1 ^ 2, sq_nonneg 1⟩).real (Set.Icc (-1) 1) =
        TauCeti.Real.erf (1 / Real.sqrt 2) ∧
      0 < TauCeti.Real.erf (1 / Real.sqrt 2) := by
  let xs : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![0, EuclideanSpace.single 0 1]
  let y : Fin 2 → ℝ := ![1, -1]
  let κ := squaredExpKernel (V := EuclideanSpace ℝ (Fin 2)) 1 1
  have hxs : Function.Injective xs := fun i j hij ↦ by
    have h0 : xs i 0 = xs j 0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hij
    fin_cases i <;> fin_cases j <;> first | rfl | simp [xs] at h0
  have hpd : (gpGramMatrix κ xs).PosDef := by
    rw [gpGramMatrix_squaredExpKernel]
    exact posDef_squaredExpGramMatrix hxs zero_lt_one one_ne_zero
  have hcov : IsCovarianceKernel κ := isCovarianceKernel_squaredExpKernel zero_le_one one_ne_zero
  have hsmooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (gpPosteriorMean 0 κ xs 1 y) :=
    contDiff_gpPosteriorMean_of_uncurry 1 y contDiff_const (contDiff_squaredExpKernel 1 1 _)
  refine ⟨xs, y, hxs, hpd, ?_, ?_, gpPosteriorVar_eval_of_posDef hpd 0, ?_, hsmooth, ?_, ?_, ?_⟩
  · rw [gpPosteriorMean_eval_of_posDef 0 hpd y 0]; rfl
  · rw [gpPosteriorMean_eval_of_posDef 0 hpd y 1]; rfl
  · intro x
    have hnn := gpPosteriorVar_nonneg hcov xs one_ne_zero x
    exact ⟨hnn, by simpa [κ, squaredExpKernel_self] using gpPosteriorVar_le_prior hcov xs 1 x,
      sq_gpPosteriorStd hnn⟩
  · rw [← locallyLipschitzOn_univ]
    exact (hsmooth.contDiffOn.of_le (WithTop.coe_le_coe.mpr le_top)).locallyLipschitzOn convex_univ
  · simpa using gaussianReal_real_Icc_centered_eq_erf 0 zero_lt_one zero_le_one
  · exact TauCeti.Real.erf_pos (div_pos zero_lt_one (Real.sqrt_pos.mpr zero_lt_two))

end Witness

end ProbabilityTheory
