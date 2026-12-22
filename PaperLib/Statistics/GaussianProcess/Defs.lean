module

public import PaperLib.Analysis.PositiveDefinite.Aronszajn
public import PaperLib.Statistics.Bayesian.UniversalKriging
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Statistics.GaussianProcess.SquaredExponential
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Gaussian Process Posterior Predictors and Squared-Exponential Kernels

Kernel Gram matrices, nugget-regularized Gram operators, closed-form Gaussian process posterior
mean and covariance predictors, residual-variance decompositions in reproducing kernel Hilbert
spaces, and squared-exponential (Gaussian radial basis function) kernels:

1. **Kernel Gram operators & posterior predictors (`ProbabilityTheory.kernelGram`,
   `ProbabilityTheory.regKernelGram`, `ProbabilityTheory.gpRegMean`,
   `ProbabilityTheory.gpRegCov`)**: pairwise cross-covariance Gram matrices $K_{Z Z'}$,
   nugget-regularized training Gram matrix $\tilde{K}_{ZZ} = K_{ZZ} + \lambda^2 I_D$ via
   `ProbabilityTheory.nuggetMatrix`, dual weight vectors $w_{Z, \lambda}(x) = \tilde{K}_{ZZ}^{-1}
   k_Z(x)$, scalar and batch posterior means, and scalar and batch posterior covariances.
2. **Positivity & RKHS residual-variance decomposition**: symmetry and positive semidefiniteness of
   $K_{ZZ}$, strict positive definiteness and invertibility of $\tilde{K}_{ZZ}$ when
   $\lambda \neq 0$, positive semidefiniteness of the posterior covariance kernel $k_{Z, \lambda}$
   and batch matrices $\Sigma_{Z, \lambda}(Z_\star, Z_\star)$, bounds
   $0 \le \sigma_{Z, \lambda}^2(x) \le k(x, x)$, and the exact RKHS identity
   $\sigma_{Z, \lambda}^2(x) = \|r_{Z, \lambda}(x)\|_{\mathcal{H}_k}^2 + \lambda^2
   \|w_{Z, \lambda}(x)\|_2^2$.
3. **Squared-exponential kernels (`ProbabilityTheory.rbfKernel`)**: realization of
   $k_{\mathrm{RBF}, c}(x, y) = \exp(-c \|x - y\|^2)$ on arbitrary real inner-product spaces,
   diagonal normalization, positive semidefiniteness for $c \ge 0$, $C^\infty$ joint smoothness, and
   concrete non-vacuity witnesses on `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

* `ProbabilityTheory.kernelGram`, `ProbabilityTheory.kernelVec`,
  `ProbabilityTheory.regKernelGram`, `ProbabilityTheory.gpDualWeights`,
  `ProbabilityTheory.gpRegMean`, `ProbabilityTheory.gpRegCov`,
  `ProbabilityTheory.gpRegVar`, `ProbabilityTheory.gpRegStd`,
  `ProbabilityTheory.gpRegBatchMean`, `ProbabilityTheory.gpRegBatchCov`.
* `ProbabilityTheory.posSemidef_kernelGram`, `ProbabilityTheory.posDef_regKernelGram`,
  `ProbabilityTheory.det_regKernelGram_pos`, `ProbabilityTheory.gpRegBatchMean_eq_mulVec`,
  `ProbabilityTheory.gpRegBatchCov_eq_sub`.
* `ProbabilityTheory.gpRegCov_eq_inner_residual_add`,
  `ProbabilityTheory.gpRegVar_eq_norm_sq_add_rkhs`,
  `ProbabilityTheory.posSemidef_gpRegBatchCov`, `ProbabilityTheory.posSemidef_gpRegCov`,
  `ProbabilityTheory.gpRegVar_nonneg`, `ProbabilityTheory.gpRegVar_le_diag`.
* `ProbabilityTheory.rbfKernel`, `ProbabilityTheory.posSemidef_rbfKernel`,
  `ProbabilityTheory.contDiff_rbfKernel`,
  `ProbabilityTheory.exists_nontrivial_gpPosterior_rbf_finTwo`.

## References

* C. E. Rasmussen and C. K. I. Williams, *Gaussian Processes for Machine Learning*, MIT Press,
  2006, ISBN 978-0-262-18253-9.
* H. Wendland, *Scattered Data Approximation*, Cambridge University Press, 2004,
  doi:10.1017/cbo9780511617539.
-/

public section

open Matrix InnerProductSpace
open scoped RealInnerProductSpace

namespace ProbabilityTheory

/-! ### Kernel Gram matrices and Gaussian process posterior predictors -/

section PosteriorDefinitions

variable {X ι : Type*}

/-- Cross-covariance Gram matrix $K_{Z Z'} \in \mathbb{R}^{\iota \times \kappa}$ with entries
$(K_{Z Z'})_{i j} = k(Z_i, Z'_j)$. -/
@[expose] def kernelGram {κ : Type*} (k : X → X → ℝ) (Z : ι → X) (Z' : κ → X) : Matrix ι κ ℝ :=
  Matrix.of fun i j ↦ k (Z i) (Z' j)

/-- Unfolding identity for `ProbabilityTheory.kernelGram`. -/
theorem kernelGram_def {κ : Type*} (k : X → X → ℝ) (Z : ι → X) (Z' : κ → X) :
    kernelGram k Z Z' = Matrix.of fun i j ↦ k (Z i) (Z' j) := rfl

/-- Entrywise evaluation of `ProbabilityTheory.kernelGram`. -/
@[simp, grind =]
lemma kernelGram_apply {κ : Type*} (k : X → X → ℝ) (Z : ι → X) (Z' : κ → X) (i : ι) (j : κ) :
    kernelGram k Z Z' i j = k (Z i) (Z' j) := rfl

/-- Query covariance vector $k_Z(x) \in \mathbb{R}^\iota$ with entries $k(Z_i, x)$. -/
@[expose] def kernelVec (k : X → X → ℝ) (Z : ι → X) (x : X) : ι → ℝ :=
  fun i ↦ k (Z i) x

/-- Unfolding identity for `ProbabilityTheory.kernelVec`. -/
theorem kernelVec_def (k : X → X → ℝ) (Z : ι → X) (x : X) :
    kernelVec k Z x = fun i ↦ k (Z i) x := rfl

/-- Coordinatewise evaluation of `ProbabilityTheory.kernelVec`. -/
@[simp, grind =]
lemma kernelVec_apply (k : X → X → ℝ) (Z : ι → X) (x : X) (i : ι) :
    kernelVec k Z x i = k (Z i) x := rfl

section RegGram

variable [DecidableEq ι]

/-- Regularized training Gram matrix $\tilde{K}_{ZZ} = K_{ZZ} + \lambda^2 I_\iota$, built directly
on `ProbabilityTheory.nuggetMatrix`. -/
@[expose] def regKernelGram (k : X → X → ℝ) (Z : ι → X) (lam : ℝ) : Matrix ι ι ℝ :=
  nuggetMatrix (kernelGram k Z Z) (lam ^ 2)

/-- Unfolding identity for `ProbabilityTheory.regKernelGram`. -/
theorem regKernelGram_def (k : X → X → ℝ) (Z : ι → X) (lam : ℝ) :
    regKernelGram k Z lam = nuggetMatrix (kernelGram k Z Z) (lam ^ 2) := rfl

/-- Entrywise evaluation of `ProbabilityTheory.regKernelGram`. -/
@[simp, grind =]
lemma regKernelGram_apply (k : X → X → ℝ) (Z : ι → X) (lam : ℝ) (i j : ι) :
    regKernelGram k Z lam i j = k (Z i) (Z j) + lam ^ 2 * (1 : Matrix ι ι ℝ) i j := rfl

/-- Zero regularization recovers the unregularized Gram matrix $K_{ZZ}$. -/
@[simp, grind =]
theorem regKernelGram_zero (k : X → X → ℝ) (Z : ι → X) :
    regKernelGram k Z 0 = kernelGram k Z Z := by
  simp [regKernelGram_def]

end RegGram

section PosteriorPredictors

variable [Fintype ι] [DecidableEq ι]

/-- Dual prediction weights $w_{Z, \lambda}(x) = \tilde{K}_{ZZ}^{-1} k_Z(x) \in \mathbb{R}^\iota$.
-/
@[expose] noncomputable def gpDualWeights (k : X → X → ℝ) (Z : ι → X) (lam : ℝ) (x : X) :
    ι → ℝ :=
  (regKernelGram k Z lam)⁻¹ *ᵥ kernelVec k Z x

/-- Unfolding identity for `ProbabilityTheory.gpDualWeights`. -/
theorem gpDualWeights_def (k : X → X → ℝ) (Z : ι → X) (lam : ℝ) (x : X) :
    gpDualWeights k Z lam x = (regKernelGram k Z lam)⁻¹ *ᵥ kernelVec k Z x := rfl

/-- Coordinatewise evaluation of `ProbabilityTheory.gpDualWeights`. -/
@[simp, grind =]
lemma gpDualWeights_apply (k : X → X → ℝ) (Z : ι → X) (lam : ℝ) (x : X) (i : ι) :
    gpDualWeights k Z lam x i = ((regKernelGram k Z lam)⁻¹ *ᵥ kernelVec k Z x) i := rfl

/-- Scalar Gaussian process posterior mean
$\mu_{Z, \lambda, Y}(x) = k_Z(x)^\top \tilde{K}_{ZZ}^{-1} Y$. -/
@[expose] noncomputable def gpRegMean (k : X → X → ℝ) (Z : ι → X) (lam : ℝ) (Y : ι → ℝ) (x : X) :
    ℝ :=
  kernelVec k Z x ⬝ᵥ ((regKernelGram k Z lam)⁻¹ *ᵥ Y)

/-- Unfolding identity for `ProbabilityTheory.gpRegMean`. -/
theorem gpRegMean_def (k : X → X → ℝ) (Z : ι → X) (lam : ℝ) (Y : ι → ℝ) (x : X) :
    gpRegMean k Z lam Y x = kernelVec k Z x ⬝ᵥ ((regKernelGram k Z lam)⁻¹ *ᵥ Y) := rfl

/-- Posterior mean vanishes for zero observations. -/
@[simp, grind =]
theorem gpRegMean_zero_obs (k : X → X → ℝ) (Z : ι → X) (lam : ℝ) (x : X) :
    gpRegMean k Z lam 0 x = 0 := by
  simp [gpRegMean_def]

/-- Scalar Gaussian process posterior covariance kernel
$k_{Z, \lambda}(x, x') = k(x, x') - k_Z(x)^\top \tilde{K}_{ZZ}^{-1} k_Z(x')$. -/
@[expose] noncomputable def gpRegCov (k : X → X → ℝ) (Z : ι → X) (lam : ℝ) (x x' : X) : ℝ :=
  k x x' - kernelVec k Z x ⬝ᵥ gpDualWeights k Z lam x'

/-- Unfolding identity for `ProbabilityTheory.gpRegCov`. -/
theorem gpRegCov_def (k : X → X → ℝ) (Z : ι → X) (lam : ℝ) (x x' : X) :
    gpRegCov k Z lam x x' = k x x' - kernelVec k Z x ⬝ᵥ gpDualWeights k Z lam x' := rfl

/-- Scalar Gaussian process posterior variance
$\sigma_{Z, \lambda}^2(x) = k_{Z, \lambda}(x, x)$. -/
@[expose] noncomputable def gpRegVar (k : X → X → ℝ) (Z : ι → X) (lam : ℝ) (x : X) : ℝ :=
  gpRegCov k Z lam x x

/-- Unfolding identity for `ProbabilityTheory.gpRegVar`. -/
theorem gpRegVar_def (k : X → X → ℝ) (Z : ι → X) (lam : ℝ) (x : X) :
    gpRegVar k Z lam x = gpRegCov k Z lam x x := rfl

/-- Scalar Gaussian process posterior standard deviation
$\sigma_{Z, \lambda}(x) = \sqrt{\sigma_{Z, \lambda}^2(x)}$. -/
@[expose] noncomputable def gpRegStd (k : X → X → ℝ) (Z : ι → X) (lam : ℝ) (x : X) : ℝ :=
  Real.sqrt (gpRegVar k Z lam x)

/-- Unfolding identity for `ProbabilityTheory.gpRegStd`. -/
theorem gpRegStd_def (k : X → X → ℝ) (Z : ι → X) (lam : ℝ) (x : X) :
    gpRegStd k Z lam x = Real.sqrt (gpRegVar k Z lam x) := rfl

/-- Nonnegativity of `ProbabilityTheory.gpRegStd`. -/
theorem gpRegStd_nonneg (k : X → X → ℝ) (Z : ι → X) (lam : ℝ) (x : X) :
    0 ≤ gpRegStd k Z lam x :=
  Real.sqrt_nonneg _

/-- Batch Gaussian process posterior mean $\mu_{Z, \lambda, Y}(Z_\star) \in \mathbb{R}^\kappa$. -/
@[expose] noncomputable def gpRegBatchMean {κ : Type*} (k : X → X → ℝ) (Z : ι → X) (lam : ℝ)
    (Y : ι → ℝ) (Z' : κ → X) : κ → ℝ :=
  fun i ↦ gpRegMean k Z lam Y (Z' i)

/-- Unfolding identity for `ProbabilityTheory.gpRegBatchMean`. -/
theorem gpRegBatchMean_def {κ : Type*} (k : X → X → ℝ) (Z : ι → X) (lam : ℝ) (Y : ι → ℝ)
    (Z' : κ → X) :
    gpRegBatchMean k Z lam Y Z' = fun i ↦ gpRegMean k Z lam Y (Z' i) := rfl

/-- Coordinatewise evaluation of `ProbabilityTheory.gpRegBatchMean`. -/
@[simp, grind =]
lemma gpRegBatchMean_apply {κ : Type*} (k : X → X → ℝ) (Z : ι → X) (lam : ℝ) (Y : ι → ℝ)
    (Z' : κ → X) (i : κ) :
    gpRegBatchMean k Z lam Y Z' i = gpRegMean k Z lam Y (Z' i) := rfl

/-- Batch Gaussian process posterior covariance matrix
$\Sigma_{Z, \lambda}(Z_\star, Z'_\star) \in \mathbb{R}^{\kappa \times \nu}$. -/
@[expose] noncomputable def gpRegBatchCov {κ ν : Type*} (k : X → X → ℝ) (Z : ι → X) (lam : ℝ)
    (Z₁ : κ → X) (Z₂ : ν → X) : Matrix κ ν ℝ :=
  Matrix.of fun i j ↦ gpRegCov k Z lam (Z₁ i) (Z₂ j)

/-- Unfolding identity for `ProbabilityTheory.gpRegBatchCov`. -/
theorem gpRegBatchCov_def {κ ν : Type*} (k : X → X → ℝ) (Z : ι → X) (lam : ℝ)
    (Z₁ : κ → X) (Z₂ : ν → X) :
    gpRegBatchCov k Z lam Z₁ Z₂ = Matrix.of fun i j ↦ gpRegCov k Z lam (Z₁ i) (Z₂ j) := rfl

/-- Entrywise evaluation of `ProbabilityTheory.gpRegBatchCov`. -/
@[simp, grind =]
lemma gpRegBatchCov_apply {κ ν : Type*} (k : X → X → ℝ) (Z : ι → X) (lam : ℝ)
    (Z₁ : κ → X) (Z₂ : ν → X) (i : κ) (j : ν) :
    gpRegBatchCov k Z lam Z₁ Z₂ i j = gpRegCov k Z lam (Z₁ i) (Z₂ j) := rfl

end PosteriorPredictors

end PosteriorDefinitions

/-! ### Gram positive definiteness, matrix batch identities, and RKHS variance decomposition -/

section PosteriorPosDef

variable {X ι : Type*}

/-- Any principal submatrix Gram matrix $K_{ZZ}$ of a positive-semidefinite kernel $k$ is positive
semidefinite. -/
theorem posSemidef_kernelGram {k : X → X → ℝ} (hk : Matrix.PosSemidef k) (Z : ι → X) :
    (kernelGram k Z Z).PosSemidef := by
  have heq : kernelGram k Z Z = (Matrix.of k).submatrix Z Z := rfl
  exact heq ▸ hk.submatrix Z

/-- For a symmetric kernel $k$, $(K_{Z Z'})^\top = K_{Z' Z}$. -/
theorem kernelGram_transpose {κ : Type*} {k : X → X → ℝ} (hk : ∀ x y, k x y = k y x)
    (Z : ι → X) (Z' : κ → X) :
    (kernelGram k Z Z')ᵀ = kernelGram k Z' Z := by
  ext i j
  exact hk (Z j) (Z' i)

/-- For a positive-semidefinite kernel $k$, $(K_{Z Z'})^\top = K_{Z' Z}$. -/
theorem kernelGram_transpose_of_posSemidef {κ : Type*} {k : X → X → ℝ} (hk : Matrix.PosSemidef k)
    (Z : ι → X) (Z' : κ → X) :
    (kernelGram k Z Z')ᵀ = kernelGram k Z' Z :=
  kernelGram_transpose (fun x y ↦ by simpa using hk.isHermitian.apply y x) Z Z'

section RegGramPosDef

variable [DecidableEq ι]

/-- Symmetry of the regularized training Gram matrix $\tilde{K}_{ZZ}$ when $k$ is symmetric. -/
theorem isSymm_regKernelGram {k : X → X → ℝ} (hk : ∀ x y, k x y = k y x)
    (Z : ι → X) (lam : ℝ) :
    (regKernelGram k Z lam).IsSymm :=
  isSymm_nuggetMatrix (kernelGram_transpose hk Z Z) (lam ^ 2)

/-- For a positive-semidefinite kernel $k$ and nonzero noise scale $\lambda \neq 0$, the
regularized Gram matrix $\tilde{K}_{ZZ} = K_{ZZ} + \lambda^2 I_\iota$ is positive definite. -/
theorem posDef_regKernelGram {k : X → X → ℝ} (hk : Matrix.PosSemidef k) (Z : ι → X)
    {lam : ℝ} (hlam : lam ≠ 0) :
    (regKernelGram k Z lam).PosDef :=
  posDef_nuggetMatrix_of_posSemidef (posSemidef_kernelGram hk Z) (sq_pos_of_ne_zero hlam)

end RegGramPosDef

section PosteriorIdentities

variable [Fintype ι] [DecidableEq ι]

/-- Unit invertibility of $\tilde{K}_{ZZ}$ for a positive-semidefinite kernel and $\lambda \neq 0$.
-/
theorem isUnit_regKernelGram {k : X → X → ℝ} (hk : Matrix.PosSemidef k) (Z : ι → X)
    {lam : ℝ} (hlam : lam ≠ 0) :
    IsUnit (regKernelGram k Z lam) :=
  (posDef_regKernelGram hk Z hlam).isUnit

/-- Strict positivity of $\det \tilde{K}_{ZZ}$ for a positive-semidefinite kernel and
$\lambda \neq 0$. -/
theorem det_regKernelGram_pos {k : X → X → ℝ} (hk : Matrix.PosSemidef k) (Z : ι → X)
    {lam : ℝ} (hlam : lam ≠ 0) :
    0 < (regKernelGram k Z lam).det :=
  (posDef_regKernelGram hk Z hlam).det_pos

/-- Normal equation $\tilde{K}_{ZZ} w_{Z, \lambda}(x) = k_Z(x)$ for the dual weights. -/
theorem regKernelGram_mulVec_gpDualWeights {k : X → X → ℝ} (hk : Matrix.PosSemidef k) (Z : ι → X)
    {lam : ℝ} (hlam : lam ≠ 0) (x : X) :
    regKernelGram k Z lam *ᵥ gpDualWeights k Z lam x = kernelVec k Z x := by
  rw [gpDualWeights_def, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ (det_regKernelGram_pos hk Z hlam).ne'.isUnit, Matrix.one_mulVec]

/-- Dual-weight symmetry expression for the scalar posterior mean:
$\mu_{Z, \lambda, Y}(x) = w_{Z, \lambda}(x)^\top Y$. -/
theorem gpRegMean_eq_dotProduct_gpDualWeights {k : X → X → ℝ} (hk : ∀ x y, k x y = k y x)
    (Z : ι → X) (lam : ℝ) (Y : ι → ℝ) (x : X) :
    gpRegMean k Z lam Y x = gpDualWeights k Z lam x ⬝ᵥ Y := by
  have hsymm : ((regKernelGram k Z lam)⁻¹)ᵀ = (regKernelGram k Z lam)⁻¹ :=
    ((isSymm_regKernelGram hk Z lam).inv).eq
  rw [gpRegMean_def, gpDualWeights_def, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose, hsymm]

/-- Matrix form of the batch posterior mean:
$\mu_{Z, \lambda, Y}(Z_\star) = K_{Z_\star Z} \tilde{K}_{ZZ}^{-1} Y$. -/
theorem gpRegBatchMean_eq_mulVec {κ : Type*} {k : X → X → ℝ} (hk : ∀ x y, k x y = k y x)
    (Z : ι → X) (lam : ℝ) (Y : ι → ℝ) (Z' : κ → X) :
    gpRegBatchMean k Z lam Y Z' = kernelGram k Z' Z *ᵥ ((regKernelGram k Z lam)⁻¹ *ᵥ Y) := by
  ext i
  simp only [gpRegBatchMean_apply, gpRegMean_def, Matrix.mulVec, dotProduct, kernelGram_apply,
    kernelVec_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hk (Z j) (Z' i)]

/-- Matrix form of the batch posterior covariance:
$\Sigma_{Z, \lambda}(Z_1, Z_2) = K_{Z_1 Z_2} - K_{Z_1 Z} \tilde{K}_{ZZ}^{-1} K_{Z Z_2}$. -/
theorem gpRegBatchCov_eq_sub {κ ν : Type*} {k : X → X → ℝ} (hk : ∀ x y, k x y = k y x)
    (Z : ι → X) (lam : ℝ) (Z₁ : κ → X) (Z₂ : ν → X) :
    gpRegBatchCov k Z lam Z₁ Z₂ =
      kernelGram k Z₁ Z₂ - kernelGram k Z₁ Z * (regKernelGram k Z lam)⁻¹ * kernelGram k Z Z₂ := by
  ext i j
  rw [gpRegBatchCov_apply, gpRegCov_def, gpDualWeights_def, Matrix.sub_apply, kernelGram_apply,
    Matrix.mul_assoc]
  congr 1
  simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, kernelVec_apply, kernelGram_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [hk (Z a) (Z₁ i)]

/-- Symmetry of the scalar posterior covariance kernel $k_{Z, \lambda}$ for a symmetric kernel
$k$. -/
theorem gpRegCov_symm {k : X → X → ℝ} (hk : ∀ x y, k x y = k y x)
    (Z : ι → X) (lam : ℝ) (x x' : X) :
    gpRegCov k Z lam x x' = gpRegCov k Z lam x' x := by
  have hsymm : ((regKernelGram k Z lam)⁻¹)ᵀ = (regKernelGram k Z lam)⁻¹ :=
    ((isSymm_regKernelGram hk Z lam).inv).eq
  rw [gpRegCov_def, gpRegCov_def, hk x x', gpDualWeights_def, gpDualWeights_def]
  congr 1
  calc kernelVec k Z x ⬝ᵥ ((regKernelGram k Z lam)⁻¹ *ᵥ kernelVec k Z x')
      = (kernelVec k Z x ᵥ* (regKernelGram k Z lam)⁻¹) ⬝ᵥ kernelVec k Z x' :=
        Matrix.dotProduct_mulVec _ _ _
    _ = (((regKernelGram k Z lam)⁻¹)ᵀ *ᵥ kernelVec k Z x) ⬝ᵥ kernelVec k Z x' := by
        rw [Matrix.mulVec_transpose]
    _ = kernelVec k Z x' ⬝ᵥ ((regKernelGram k Z lam)⁻¹ *ᵥ kernelVec k Z x) := by
        rw [hsymm, dotProduct_comm]

section RKHSVariance

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [RKHS ℝ H X ℝ]
  [CompleteSpace H]

/-- Exact reproducing-kernel residual-covariance decomposition: for any scalar RKHS `H` with
reproducing kernel `RKHS.kernel H a b 1 = k a b` and any $\lambda \neq 0$,
$$k_{Z, \lambda}(x, x') = \langle r_{Z, \lambda}(x), r_{Z, \lambda}(x') \rangle_{\mathcal{H}_k}
  + \lambda^2 \langle w_{Z, \lambda}(x), w_{Z, \lambda}(x') \rangle_2,$$
where $r_{Z, \lambda}(x) := \phi(x) - \sum_{i \in \iota} w_{Z, \lambda}(x)_i \phi(Z_i)$ and
$\phi(y) := \mathrm{kerFun}\ H\ y\ 1$. -/
theorem gpRegCov_eq_inner_residual_add {k : X → X → ℝ}
    (hk : ∀ a b, RKHS.kernel H a b 1 = k a b) (Z : ι → X) {lam : ℝ} (hlam : lam ≠ 0)
    (x x' : X) :
    let φ : X → H := fun y ↦ RKHS.kerFun H y 1
    let w : X → ι → ℝ := gpDualWeights k Z lam
    let r : X → H := fun y ↦ φ y - ∑ i, w y i • φ (Z i)
    gpRegCov k Z lam x x' = ⟪r x, r x'⟫_ℝ + lam ^ 2 * (w x ⬝ᵥ w x') := by
  have hk_pos := TauCeti.posSemidef_of_scalar_rkhs_kernel_eq hk
  have hk_inner : ∀ a b, ⟪RKHS.kerFun H a 1, RKHS.kerFun H b 1⟫_ℝ = k a b := hk_pos.2
  have hk_symm : ∀ a b, k a b = k b a := fun a b ↦ by simpa using hk_pos.1.isHermitian.apply b a
  dsimp only
  set φ : X → H := fun y ↦ RKHS.kerFun H y 1
  set w : X → ι → ℝ := gpDualWeights k Z lam
  set r : X → H := fun y ↦ φ y - ∑ i, w y i • φ (Z i)
  have hr_inner :
      ⟪r x, r x'⟫_ℝ = k x x' - w x' ⬝ᵥ kernelVec k Z x - w x ⬝ᵥ kernelVec k Z x' +
        w x ⬝ᵥ (kernelGram k Z Z *ᵥ w x') := by
    simp only [r, φ, inner_sub_left, inner_sub_right, inner_sum, sum_inner, real_inner_smul_left,
      real_inner_smul_right, hk_inner, Finset.sum_sub_distrib]
    have h1 : (∑ i : ι, w x' i * k x (Z i)) = w x' ⬝ᵥ kernelVec k Z x := by
      simp [dotProduct, kernelVec_apply, hk_symm x]
    have h2 : (∑ i : ι, w x i * k (Z i) x') = w x ⬝ᵥ kernelVec k Z x' := by
      simp [dotProduct, kernelVec_apply]
    have h3 : (∑ i : ι, ∑ j : ι, w x' i * (w x j * k (Z j) (Z i))) =
        w x ⬝ᵥ (kernelGram k Z Z *ᵥ w x') := by
      rw [Finset.sum_comm]
      simp only [dotProduct, Matrix.mulVec, kernelGram_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
    rw [h1, h2, h3]
    ring
  have hnorm_eq : kernelGram k Z Z *ᵥ w x' + lam ^ 2 • w x' = kernelVec k Z x' := by
    have h := regKernelGram_mulVec_gpDualWeights hk_pos.1 Z hlam x'
    rwa [regKernelGram_def, nuggetMatrix_def, Matrix.add_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec] at h
  have hw_dot : w x ⬝ᵥ (kernelGram k Z Z *ᵥ w x') + lam ^ 2 * (w x ⬝ᵥ w x') =
      w x ⬝ᵥ kernelVec k Z x' := by
    calc w x ⬝ᵥ (kernelGram k Z Z *ᵥ w x') + lam ^ 2 * (w x ⬝ᵥ w x')
        = w x ⬝ᵥ (kernelGram k Z Z *ᵥ w x' + lam ^ 2 • w x') := by
          rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
      _ = w x ⬝ᵥ kernelVec k Z x' := by rw [hnorm_eq]
  have hcross : w x' ⬝ᵥ kernelVec k Z x = kernelVec k Z x ⬝ᵥ w x' := dotProduct_comm _ _
  rw [hr_inner, hcross, add_assoc, hw_dot, sub_add_cancel, gpRegCov_def]

/-- Exact RKHS residual-variance decomposition:
$\sigma_{Z, \lambda}^2(x) = \|r_{Z, \lambda}(x)\|_{\mathcal{H}_k}^2 + \lambda^2
\|w_{Z, \lambda}(x)\|_2^2$. -/
theorem gpRegVar_eq_norm_sq_add_rkhs {k : X → X → ℝ}
    (hk : ∀ a b, RKHS.kernel H a b 1 = k a b) (Z : ι → X) {lam : ℝ} (hlam : lam ≠ 0)
    (x : X) :
    let φ : X → H := fun y ↦ RKHS.kerFun H y 1
    let w : ι → ℝ := gpDualWeights k Z lam x
    let r : H := φ x - ∑ i, w i • φ (Z i)
    gpRegVar k Z lam x =
      ‖r‖ ^ 2 + lam ^ 2 * ‖WithLp.toLp 2 w‖ ^ 2 := by
  dsimp only
  have h := gpRegCov_eq_inner_residual_add hk Z hlam x x
  dsimp only at h
  rw [gpRegVar_def, h, real_inner_self_eq_norm_sq, EuclideanSpace.norm_sq_eq]
  congr 2
  simp [dotProduct, Real.norm_eq_abs, sq]

end RKHSVariance

/-- Every posterior covariance kernel $k_{Z, \lambda}$ of a positive-semidefinite kernel $k$ with
$\lambda \neq 0$ is positive semidefinite on $X$. -/
theorem posSemidef_gpRegCov {k : X → X → ℝ} (hk : Matrix.PosSemidef k) (Z : ι → X)
    {lam : ℝ} (hlam : lam ≠ 0) :
    Matrix.PosSemidef (gpRegCov k Z lam) := by
  let : Fact (TauCeti.positiveDefiniteKernelOperator k).PosSemidef :=
    ⟨TauCeti.posSemidef_positiveDefiniteKernelOperator hk⟩
  let H := RKHS.OfKernel (TauCeti.positiveDefiniteKernelOperator k)
  have hker : ∀ a b, RKHS.kernel H a b 1 = k a b := fun a b ↦ by
    rw [RKHS.OfKernel.kernel_ofKernel]
    simp
  let φ : X → H := fun y ↦ RKHS.kerFun H y 1
  let r : X → H := fun y ↦ φ y - ∑ i, gpDualWeights k Z lam y i • φ (Z i)
  have hr_psd : Matrix.PosSemidef (fun x x' ↦ ⟪r x, r x'⟫_ℝ) :=
    TauCeti.posSemidef_of_inner_eq fun _ _ ↦ rfl
  have hw_psd : Matrix.PosSemidef (fun x x' ↦
      ⟪WithLp.toLp 2 (lam • gpDualWeights k Z lam x),
        WithLp.toLp 2 (lam • gpDualWeights k Z lam x')⟫_ℝ) :=
    TauCeti.posSemidef_of_inner_eq fun _ _ ↦ rfl
  have hw_eq : (fun x x' ↦
      ⟪WithLp.toLp 2 (lam • gpDualWeights k Z lam x),
        WithLp.toLp 2 (lam • gpDualWeights k Z lam x')⟫_ℝ) =
      fun x x' ↦ lam ^ 2 * (gpDualWeights k Z lam x ⬝ᵥ gpDualWeights k Z lam x') := by
    ext x x'
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_smul,
      smul_dotProduct, smul_eq_mul]
    rw [dotProduct_comm]
    ring
  have hsum := hr_psd.add (hw_eq ▸ hw_psd)
  have hcov : gpRegCov k Z lam =
      (fun x x' ↦ ⟪r x, r x'⟫_ℝ +
        lam ^ 2 * (gpDualWeights k Z lam x ⬝ᵥ gpDualWeights k Z lam x')) := by
    ext x x'
    exact gpRegCov_eq_inner_residual_add hker Z hlam x x'
  exact hcov ▸ hsum

/-- Positive semidefiniteness of the batch posterior covariance matrix
$\Sigma_{Z, \lambda}(Z_\star, Z_\star)$. -/
theorem posSemidef_gpRegBatchCov {κ : Type*} {k : X → X → ℝ} (hk : Matrix.PosSemidef k) (Z : ι → X)
    {lam : ℝ} (hlam : lam ≠ 0) (Z' : κ → X) :
    (gpRegBatchCov k Z lam Z' Z').PosSemidef := by
  have heq : gpRegBatchCov k Z lam Z' Z' = (Matrix.of (gpRegCov k Z lam)).submatrix Z' Z' := rfl
  exact heq ▸ (posSemidef_gpRegCov hk Z hlam).submatrix Z'

/-- Nonnegativity of the posterior variance: $0 \le \sigma_{Z, \lambda}^2(x)$. -/
theorem gpRegVar_nonneg {k : X → X → ℝ} (hk : Matrix.PosSemidef k) (Z : ι → X)
    {lam : ℝ} (hlam : lam ≠ 0) (x : X) :
    0 ≤ gpRegVar k Z lam x :=
  (posSemidef_gpRegCov hk Z hlam).diag_nonneg

/-- Posterior variance contraction bound: $\sigma_{Z, \lambda}^2(x) \le k(x, x)$. -/
theorem gpRegVar_le_diag {k : X → X → ℝ} (hk : Matrix.PosSemidef k) (Z : ι → X)
    {lam : ℝ} (hlam : lam ≠ 0) (x : X) :
    gpRegVar k Z lam x ≤ k x x := by
  have hquad : 0 ≤ kernelVec k Z x ⬝ᵥ ((regKernelGram k Z lam)⁻¹ *ᵥ kernelVec k Z x) := by
    simpa using (posDef_regKernelGram hk Z hlam).inv.posSemidef.dotProduct_mulVec_nonneg
      (kernelVec k Z x)
  rw [gpRegVar_def, gpRegCov_def, gpDualWeights_def]
  linarith

/-- Squaring `ProbabilityTheory.gpRegStd` recovers `ProbabilityTheory.gpRegVar` when
$k$ is positive semidefinite and $\lambda \neq 0$. -/
@[simp, grind =]
theorem sq_gpRegStd {k : X → X → ℝ} (hk : Matrix.PosSemidef k) (Z : ι → X)
    {lam : ℝ} (hlam : lam ≠ 0) (x : X) :
    gpRegStd k Z lam x ^ 2 = gpRegVar k Z lam x :=
  Real.sq_sqrt (gpRegVar_nonneg hk Z hlam x)

/-- Upper bound $\sigma_{Z, \lambda}(x) \le \sqrt{k(x, x)}$ on the posterior standard deviation. -/
theorem gpRegStd_le_sqrt_diag {k : X → X → ℝ} (hk : Matrix.PosSemidef k) (Z : ι → X)
    {lam : ℝ} (hlam : lam ≠ 0) (x : X) :
    gpRegStd k Z lam x ≤ Real.sqrt (k x x) :=
  Real.sqrt_le_sqrt (gpRegVar_le_diag hk Z hlam x)

end PosteriorIdentities

end PosteriorPosDef

/-! ### Squared-exponential (Gaussian radial basis function) kernels -/

section RBFKernel

variable {V : Type*} [SeminormedAddCommGroup V]

/-- Squared-exponential (Gaussian RBF) kernel $k_{\mathrm{RBF}, c}(x, y) = \exp(-c \|x - y\|^2)$
on a seminormed additive group $V$. -/
@[expose] noncomputable def rbfKernel (c : ℝ) (x y : V) : ℝ :=
  Real.exp (-c * ‖x - y‖ ^ 2)

/-- Unfolding identity for `ProbabilityTheory.rbfKernel`. -/
theorem rbfKernel_def (c : ℝ) (x y : V) :
    rbfKernel c x y = Real.exp (-c * ‖x - y‖ ^ 2) := rfl

/-- Pointwise evaluation of `ProbabilityTheory.rbfKernel`. -/
@[grind =]
lemma rbfKernel_apply (c : ℝ) (x y : V) :
    rbfKernel c x y = Real.exp (-c * ‖x - y‖ ^ 2) := rfl

/-- Diagonal value $k_{\mathrm{RBF}, c}(x, x) = 1$. -/
@[simp, grind =]
theorem rbfKernel_self (c : ℝ) (x : V) :
    rbfKernel c x x = 1 := by
  simp [rbfKernel_def]

/-- Symmetry of the squared-exponential kernel:
$k_{\mathrm{RBF}, c}(x, y) = k_{\mathrm{RBF}, c}(y, x)$. -/
theorem rbfKernel_symm (c : ℝ) (x y : V) :
    rbfKernel c x y = rbfKernel c y x := by
  simp only [rbfKernel_def, norm_sub_rev]

/-- Strict positivity $0 < k_{\mathrm{RBF}, c}(x, y)$. -/
theorem rbfKernel_pos (c : ℝ) (x y : V) :
    0 < rbfKernel c x y :=
  Real.exp_pos _

/-- Unit upper bound $k_{\mathrm{RBF}, c}(x, y) \le 1$ when $0 \le c$. -/
theorem rbfKernel_le_one {c : ℝ} (hc : 0 ≤ c) (x y : V) :
    rbfKernel c x y ≤ 1 := by
  rw [rbfKernel_def, Real.exp_le_one_iff]
  nlinarith [sq_nonneg ‖x - y‖]

end RBFKernel

section RBFInnerProduct

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- For every real inner-product space $V$ and every $c \ge 0$, the squared-exponential kernel
$k_{\mathrm{RBF}, c}(x, y) = \exp(-c \|x - y\|^2)$ is positive semidefinite. -/
theorem posSemidef_rbfKernel {c : ℝ} (hc : 0 ≤ c) :
    Matrix.PosSemidef (rbfKernel (V := V) c) := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · exact TauCeti.posSemidef_of_inner_eq (Φ₀ := fun _ : V ↦ (1 : ℝ)) fun x y ↦ by
      simp [rbfKernel_apply]
  · let beta : ℝ := (Real.sqrt (2 * c))⁻¹
    have hbeta : beta ≠ 0 := inv_ne_zero (Real.sqrt_ne_zero'.mpr (by positivity))
    have heq : rbfKernel (V := V) c = PaperLib.ProbabilityTheory.squaredExpKernel 1 beta := by
      ext x y
      rw [rbfKernel_def, PaperLib.ProbabilityTheory.squaredExpKernel_apply, one_mul]
      congr 1
      have hsq : beta ^ 2 = (2 * c)⁻¹ := by
        simp only [beta, inv_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 * c)]
      rw [hsq]
      field_simp
    exact heq ▸ PaperLib.ProbabilityTheory.posSemidef_squaredExpKernel zero_le_one hbeta

/-- Joint $C^\infty$ smoothness of `rbfKernel` on any real inner-product space $V$. -/
theorem contDiff_rbfKernel (c : ℝ) :
    ContDiff ℝ ⊤ (fun p : V × V ↦ rbfKernel c p.1 p.2) := by
  have hsub : ContDiff ℝ ⊤ (fun p : V × V ↦ p.1 - p.2) :=
    contDiff_fst.sub contDiff_snd
  have hnormSq : ContDiff ℝ ⊤ (fun x : V ↦ ‖x‖ ^ 2) := by
    simpa only [id_eq, real_inner_self_eq_norm_sq] using
      (contDiff_id.inner ℝ contDiff_id : ContDiff ℝ ⊤ (fun x : V ↦ ⟪x, x⟫_ℝ))
  change ContDiff ℝ ⊤ (fun p : V × V ↦ Real.exp (-c * ‖p.1 - p.2‖ ^ 2))
  convert Real.contDiff_exp.comp ((contDiff_const (c := -c)).mul (hnormSq.comp hsub))
  rfl

end RBFInnerProduct

/-! ### Non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` -/

section Witness

private noncomputable def rbfOneNode : Fin 1 → EuclideanSpace ℝ (Fin 2) :=
  fun _ ↦ 0

private noncomputable def rbfTestPoint : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![1, 0]

private lemma gpRegVar_rbfOneNode :
    gpRegVar (rbfKernel (1 / 2)) rbfOneNode 1 rbfTestPoint =
      1 - (1 / 2 : ℝ) * Real.exp (-1) := by
  have hreg : regKernelGram (rbfKernel (1 / 2)) rbfOneNode 1 =
      (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j
    fin_cases i; fin_cases j
    simp [regKernelGram_apply, rbfOneNode]
    norm_num
  have hinv : (regKernelGram (rbfKernel (1 / 2)) rbfOneNode 1)⁻¹ =
      ((2⁻¹ : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
    rw [hreg]
    exact Matrix.inv_eq_right_inv (by ext i j; fin_cases i; fin_cases j; simp)
  have hnorm : ‖(0 : EuclideanSpace ℝ (Fin 2)) - rbfTestPoint‖ ^ 2 = 1 := by
    rw [zero_sub, norm_neg, EuclideanSpace.norm_sq_eq]
    simp [rbfTestPoint, Fin.sum_univ_two]
  have hkzx : kernelVec (rbfKernel (1 / 2)) rbfOneNode rbfTestPoint 0 = Real.exp (-(1 / 2)) := by
    rw [kernelVec_apply, rbfKernel_def, show rbfOneNode 0 = 0 from rfl, hnorm]
    ring_nf
  rw [gpRegVar_def, gpRegCov_def, gpDualWeights_def, hinv]
  simp only [rbfKernel_self, dotProduct, Matrix.mulVec, Fin.sum_univ_one, Matrix.smul_apply,
    Matrix.one_apply_eq, smul_eq_mul, hkzx]
  have hmul : Real.exp (-(1 / 2 : ℝ)) * Real.exp (-(1 / 2 : ℝ)) = Real.exp (-1) := by
    rw [← Real.exp_add]; ring_nf
  linarith [hmul]

/-- Non-vacuity witness: on `EuclideanSpace ℝ (Fin 2)` with `rbfKernel (1 / 2)`, training node
`Z = ![0]`, noise `λ = 1`, and query point `x = (1, 0)`, the regularized Gram matrix is positive
definite, and the posterior variance satisfies `0 < σ² < 1`. -/
theorem exists_nontrivial_gpPosterior_rbf_finTwo :
    ∃ (Z : Fin 1 → EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2)) (lam : ℝ),
      0 < lam ∧
      (regKernelGram (rbfKernel (1 / 2)) Z lam).PosDef ∧
      0 < gpRegVar (rbfKernel (1 / 2)) Z lam x ∧
      gpRegVar (rbfKernel (1 / 2)) Z lam x < 1 := by
  refine ⟨rbfOneNode, rbfTestPoint, 1, zero_lt_one,
    posDef_regKernelGram (posSemidef_rbfKernel (by norm_num)) rbfOneNode one_ne_zero, ?_, ?_⟩
  · rw [gpRegVar_rbfOneNode]
    linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0)]
  · rw [gpRegVar_rbfOneNode]
    linarith [Real.exp_pos (-1 : ℝ)]

end Witness

end ProbabilityTheory
