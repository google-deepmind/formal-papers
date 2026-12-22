module

public import PaperLib.Probability.HypoellipticDiffusion.ObservableGrowth
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Probability.Moments.Covariance.Basic
public import TauCeti.Probability.Moments.Covariance.InfiniteMeasure

import PaperLib.Probability.HypoellipticDiffusion.GaussianSteinFisher
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.Morse.Linearization
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Multivariate Gaussian Stein and Bonnet–Price Identities

Euclidean Hessian matrices on `EuclideanSpace ℝ ι`, polynomial-growth and bounded-Hessian Bochner
integrability under `ProbabilityTheory.multivariateGaussian`, first-order multivariate Gaussian
Stein integration-by-parts identities for arbitrary positive-semidefinite covariance matrices `S`
(including rank-deficient / singular Gaussians), the second-order Bonnet–Price (Opper–Winther)
covariance-Hessian matrix identity, and explicit planar (`Fin 2`) positive and negative witnesses.

## Main declarations

- `ProbabilityTheory.euclidHessianMatrix`, `ProbabilityTheory.isSymm_euclidHessianMatrix`,
  `ProbabilityTheory.euclidHessianMatrix_half_inner_sub_toEuclideanLin_of_isSymm`,
  `ProbabilityTheory.euclidHessianMatrix_sum_comp_inner`: Euclidean Hessian matrix, Schwarz
  symmetry, shifted quadratic-form Hessian, and sum-of-ridge-functions Hessian formula.
- `ProbabilityTheory.integrable_multivariateGaussian_of_le_one_add_norm_pow`,
  `ProbabilityTheory.integrable_sub_smul_multivariateGaussian_of_le_one_add_norm_pow`,
  `ProbabilityTheory.integrable_sub_mul_sub_smul_multivariateGaussian_of_le_one_add_norm_pow`,
  `ProbabilityTheory.hasPolynomialGrowth_gradient_of_hasPolynomialGrowth_fderiv_gradient`,
  `ProbabilityTheory.hasPolynomialGrowth_of_hasPolynomialGrowth_fderiv_gradient`,
  `ProbabilityTheory.norm_gradient_le_of_norm_fderiv_gradient_le`,
  `ProbabilityTheory.abs_le_of_norm_fderiv_gradient_le`: polynomial-growth and bounded-Hessian
  growth and Bochner integrability under `multivariateGaussian m S`.
- `ProbabilityTheory.integral_sub_mul_multivariateGaussian`,
  `ProbabilityTheory.integral_sub_smul_multivariateGaussian`,
  `ProbabilityTheory.integral_sub_integral_smul_sub_multivariateGaussian`,
  `ProbabilityTheory.integral_sub_integral_smul_multivariateGaussian`: first-order multivariate
  Gaussian Stein identities for positive-semidefinite `S`.
- `ProbabilityTheory.bonnetPrice_multivariateGaussian_of_integrable`,
  `ProbabilityTheory.bonnetPrice_multivariateGaussian_of_hasPolynomialGrowth`,
  `ProbabilityTheory.bonnetPrice_multivariateGaussian_of_norm_fderiv_gradient_le`: second-order
  multivariate Bonnet–Price covariance-Hessian identities.
- `ProbabilityTheory.planarVec`, `ProbabilityTheory.planarPosDefCov`,
  `ProbabilityTheory.planarRankOneCov`, `ProbabilityTheory.planarIsotropicRademacher`,
  `ProbabilityTheory.planarDiagonalTwoPoint`: explicit planar positive-definite, rank-one
  degenerate, and non-Gaussian counterexample witnesses.

## References

* Jakiw Pidstrigach, Sebastian Reich, *Affine-invariant ensemble transform methods for logistic
  regression*, arXiv:2104.08061 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Set
open scoped ENNReal Gradient MatrixOrder NNReal RealInnerProductSpace Topology

namespace ProbabilityTheory

private lemma euclid_single_apply {ι : Type*} [DecidableEq ι] (j k : ι) (c : ℝ) :
    (EuclideanSpace.single j c : EuclideanSpace ℝ ι) k = if k = j then c else 0 := by
  rw [EuclideanSpace.single, PiLp.ofLp_single, Pi.single_apply]

/-! ### Euclidean Hessian Matrix and Differential Calculus -/

section RidgeGradient

variable {ι : Type*} [Fintype ι]

private lemma hasGradientAt_inner_const_left (a x : EuclideanSpace ℝ ι) :
    HasGradientAt (fun y ↦ ⟪a, y⟫) a x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  exact (innerSL ℝ a).hasFDerivAt.congr_fderiv (by ext v; simp)

private lemma hasGradientAt_finset_sum {ν : Type*} (s : Finset ν)
    {F : ν → EuclideanSpace ℝ ι → ℝ} {F' : ν → EuclideanSpace ℝ ι} {x : EuclideanSpace ℝ ι}
    (hF : ∀ n ∈ s, HasGradientAt (F n) (F' n) x) :
    HasGradientAt (fun y ↦ ∑ n ∈ s, F n y) (∑ n ∈ s, F' n) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  exact (HasFDerivAt.fun_sum fun n hn ↦ (hF n hn).hasFDerivAt).congr_fderiv (by ext v; simp)

/-- Gradient of a finite sum of ridge functions `x ↦ ∑ n : ν, g n ⟪a n, x⟫`. -/
theorem gradient_sum_comp_inner {ν : Type*} [Fintype ν] {g : ν → ℝ → ℝ}
    (hg : ∀ n, Differentiable ℝ (g n)) (a : ν → EuclideanSpace ℝ ι) (x : EuclideanSpace ℝ ι) :
    gradient (fun y ↦ ∑ n : ν, g n ⟪a n, y⟫) x = ∑ n : ν, deriv (g n) ⟪a n, x⟫ • a n :=
  (hasGradientAt_finset_sum Finset.univ fun n _ ↦
    ((hg n ⟪a n, x⟫).hasDerivAt.comp_hasGradientAt
      (hasGradientAt_inner_const_left (a n) x))).gradient

end RidgeGradient

section EuclidHessian

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Euclidean Hessian matrix $D^2 f(x) \in \mathbb{R}^{\iota \times \iota}$ of
$f : \mathrm{EuclideanSpace}\,\mathbb{R}\,\iota \to \mathbb{R}$ at $x$, with $(i, j)$-entry given by
`fderiv ℝ (gradient f) x (EuclideanSpace.single j 1) i`. -/
def euclidHessianMatrix (f : EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ fderiv ℝ (gradient f) x (EuclideanSpace.single j 1) i

/-- Matrix-level definitional equation for `ProbabilityTheory.euclidHessianMatrix`. -/
lemma euclidHessianMatrix_def (f : EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι) :
    euclidHessianMatrix f x =
      Matrix.of fun i j ↦ fderiv ℝ (gradient f) x (EuclideanSpace.single j 1) i := by
  unfold euclidHessianMatrix; rfl

/-- Entrywise evaluation of `ProbabilityTheory.euclidHessianMatrix`. -/
@[simp, grind =]
lemma euclidHessianMatrix_apply (f : EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι) (i j : ι) :
    euclidHessianMatrix f x i j = fderiv ℝ (gradient f) x (EuclideanSpace.single j 1) i := by
  rw [euclidHessianMatrix_def, Matrix.of_apply]

/-- The Euclidean Hessian matrix of a constant function vanishes everywhere. -/
@[simp]
lemma euclidHessianMatrix_const (c : ℝ) (x : EuclideanSpace ℝ ι) :
    euclidHessianMatrix (fun _ ↦ c) x = 0 := by ext i j; simp

/-- The Euclidean Hessian matrix of `0` vanishes everywhere. -/
@[simp, grind =]
lemma euclidHessianMatrix_zero (x : EuclideanSpace ℝ ι) :
    euclidHessianMatrix (0 : EuclideanSpace ℝ ι → ℝ) x = 0 := euclidHessianMatrix_const 0 x

private lemma gradient_apply_eq_fderiv_single (g : EuclideanSpace ℝ ι → ℝ)
    (x : EuclideanSpace ℝ ι) (j : ι) :
    gradient g x j = fderiv ℝ g x (EuclideanSpace.single j 1) := by
  rw [← inner_gradient_left (𝕜 := ℝ) (f := g) (x := x) (y := EuclideanSpace.single j 1),
    PiLp.inner_apply]; simp

/-- Every entry of `euclidHessianMatrix f x` is bounded in absolute value by the operator norm
`‖fderiv ℝ (gradient f) x‖`. -/
theorem abs_euclidHessianMatrix_apply_le (f : EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι)
    (i j : ι) : |euclidHessianMatrix f x i j| ≤ ‖fderiv ℝ (gradient f) x‖ := by
  rw [euclidHessianMatrix_apply, ← Real.norm_eq_abs]
  calc ‖fderiv ℝ (gradient f) x (EuclideanSpace.single j 1) i‖
      ≤ ‖fderiv ℝ (gradient f) x (EuclideanSpace.single j 1)‖ := PiLp.norm_apply_le _ i
    _ ≤ ‖fderiv ℝ (gradient f) x‖ * ‖EuclideanSpace.single j (1 : ℝ)‖ :=
        (fderiv ℝ (gradient f) x).le_opNorm _
    _ = ‖fderiv ℝ (gradient f) x‖ := by simp

/-- Each entry `x ↦ euclidHessianMatrix f x i j` is Borel measurable without regularity assumptions
on `f`. -/
theorem measurable_euclidHessianMatrix_apply (f : EuclideanSpace ℝ ι → ℝ) (i j : ι) :
    Measurable fun x ↦ euclidHessianMatrix f x i j := by
  simp_rw [euclidHessianMatrix_apply]
  exact (EuclideanSpace.proj i).measurable.comp
    ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ ι)
      (EuclideanSpace.single j 1)).measurable.comp (measurable_fderiv ℝ (gradient f)))

/-- The matrix-valued map `x ↦ euclidHessianMatrix f x` is Borel measurable without regularity
assumptions on `f`. -/
theorem measurable_euclidHessianMatrix (f : EuclideanSpace ℝ ι → ℝ) :
    Measurable (euclidHessianMatrix f) :=
  Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ measurable_euclidHessianMatrix_apply f i j

/-- When `gradient f` is differentiable at `x`, the `j`-th coordinate of the gradient of the `i`-th
coordinate of `gradient f` equals `euclidHessianMatrix f x i j`. -/
theorem gradient_coord_gradient_apply {f : EuclideanSpace ℝ ι → ℝ} {x : EuclideanSpace ℝ ι}
    (hf : DifferentiableAt ℝ (gradient f) x) (i j : ι) :
    gradient (fun y ↦ gradient f y i) x j = euclidHessianMatrix f x i j := by
  rw [gradient_apply_eq_fderiv_single, euclidHessianMatrix_apply]
  exact DFunLike.congr_fun
    ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x hf.hasFDerivAt).fderiv
    (EuclideanSpace.single j 1)

/-- Schwarz symmetry: if `f` is `C²` at `x`, then `euclidHessianMatrix f x` is symmetric. -/
theorem isSymm_euclidHessianMatrix {f : EuclideanSpace ℝ ι → ℝ} {x : EuclideanSpace ℝ ι}
    (hf : ContDiffAt ℝ 2 f x) : (euclidHessianMatrix f x).IsSymm := by
  ext i j
  rw [Matrix.transpose_apply, euclidHessianMatrix_apply, euclidHessianMatrix_apply,
    TauCeti.fderiv_gradient, TauCeti.hessianOperator_single_apply hf,
    TauCeti.hessianOperator_single_apply hf]
  exact hf.isSymmSndFDerivAt (by simp) _ _

/-- Entrywise symmetry of `euclidHessianMatrix f x` when `f` is `C²` at `x`. -/
theorem euclidHessianMatrix_apply_comm {f : EuclideanSpace ℝ ι → ℝ} {x : EuclideanSpace ℝ ι}
    (hf : ContDiffAt ℝ 2 f x) (i j : ι) :
    euclidHessianMatrix f x i j = euclidHessianMatrix f x j i :=
  (isSymm_euclidHessianMatrix hf).apply j i

private lemma hasGradientAt_half_inner_sub_toEuclideanLin (m₀ : EuclideanSpace ℝ ι)
    (A : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    HasGradientAt (fun y ↦ (1 / 2 : ℝ) * ⟪y - m₀, A.toEuclideanLin (y - m₀)⟫)
      (((1 / 2 : ℝ) • (A + A.transpose)).toEuclideanLin (x - m₀)) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  let T : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι := Matrix.toEuclideanCLM (𝕜 := ℝ) A
  have hu : HasFDerivAt (fun y : EuclideanSpace ℝ ι ↦ y - m₀)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι)) x := (hasFDerivAt_id x).sub_const m₀
  have hv : HasFDerivAt (fun y : EuclideanSpace ℝ ι ↦ T y - T m₀) T x :=
    T.hasFDerivAt.sub_const (T m₀)
  rw [show (fun y ↦ (1 / 2 : ℝ) * ⟪y - m₀, A.toEuclideanLin (y - m₀)⟫) =
      fun y ↦ (1 / 2 : ℝ) * ⟪y - m₀, T y - T m₀⟫ from by
    funext y; rw [← map_sub T y m₀]; simp [T]]
  refine ((hu.inner ℝ hv).const_mul (1 / 2 : ℝ)).congr_fderiv ?_
  ext h
  simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, fderivInnerCLM_apply, toDual_apply_apply, smul_eq_mul, T,
    Matrix.toEuclideanCLM_apply]
  have hadj : ⟪x - m₀, A.toEuclideanLin h⟫ = ⟪A.transpose.toEuclideanLin (x - m₀), h⟫ := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial A,
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]
  rw [← map_sub (Matrix.toEuclideanLin A) x m₀, real_inner_comm (A.toEuclideanLin (x - m₀)) h,
    hadj, map_smul, map_add, LinearMap.smul_apply, LinearMap.add_apply, inner_smul_left,
    inner_add_left]
  simp only [RCLike.conj_to_real]; ring

/-- Gradient of the shifted quadratic form `x ↦ (1 / 2) * ⟪x - m₀, A.toEuclideanLin (x - m₀)⟫`. -/
theorem gradient_half_inner_sub_toEuclideanLin (m₀ : EuclideanSpace ℝ ι) (A : Matrix ι ι ℝ)
    (x : EuclideanSpace ℝ ι) :
    gradient (fun y ↦ (1 / 2 : ℝ) * ⟪y - m₀, A.toEuclideanLin (y - m₀)⟫) x =
      ((1 / 2 : ℝ) • (A + A.transpose)).toEuclideanLin (x - m₀) :=
  (hasGradientAt_half_inner_sub_toEuclideanLin m₀ A x).gradient

private lemma gradient_half_inner_sub_toEuclideanLin_of_isSymm (m₀ : EuclideanSpace ℝ ι)
    {A : Matrix ι ι ℝ} (hA : A.IsSymm) (x : EuclideanSpace ℝ ι) :
    gradient (fun y ↦ (1 / 2 : ℝ) * ⟪y - m₀, A.toEuclideanLin (y - m₀)⟫) x =
      A.toEuclideanLin (x - m₀) := by
  rw [gradient_half_inner_sub_toEuclideanLin, hA.eq, ← two_smul ℝ A, smul_smul]; norm_num

/-- Euclidean Hessian matrix of `x ↦ (1 / 2) * ⟪x - m₀, A.toEuclideanLin (x - m₀)⟫`. -/
theorem euclidHessianMatrix_half_inner_sub_toEuclideanLin (m₀ : EuclideanSpace ℝ ι)
    (A : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    euclidHessianMatrix (fun y ↦ (1 / 2 : ℝ) * ⟪y - m₀, A.toEuclideanLin (y - m₀)⟫) x =
      (1 / 2 : ℝ) • (A + A.transpose) := by
  let B : Matrix ι ι ℝ := (1 / 2 : ℝ) • (A + A.transpose)
  let TB : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι := Matrix.toEuclideanCLM (𝕜 := ℝ) B
  have hgrad : gradient (fun y ↦ (1 / 2 : ℝ) * ⟪y - m₀, A.toEuclideanLin (y - m₀)⟫) =
      fun y ↦ TB y - TB m₀ := by
    funext y; rw [gradient_half_inner_sub_toEuclideanLin, ← map_sub TB y m₀]; simp [TB, B]
  ext i j
  rw [euclidHessianMatrix_apply, hgrad, (TB.hasFDerivAt.sub_const (TB m₀)).fderiv,
    Matrix.toEuclideanCLM_apply_apply]
  simp only [euclid_single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte, B, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply, smul_eq_mul]

/-- Euclidean Hessian matrix of `x ↦ (1 / 2) * ⟪x - m₀, A.toEuclideanLin (x - m₀)⟫` equals `A`
when `A.IsSymm`. -/
theorem euclidHessianMatrix_half_inner_sub_toEuclideanLin_of_isSymm (m₀ : EuclideanSpace ℝ ι)
    {A : Matrix ι ι ℝ} (hA : A.IsSymm) (x : EuclideanSpace ℝ ι) :
    euclidHessianMatrix (fun y ↦ (1 / 2 : ℝ) * ⟪y - m₀, A.toEuclideanLin (y - m₀)⟫) x = A := by
  rw [euclidHessianMatrix_half_inner_sub_toEuclideanLin, hA.eq, ← two_smul ℝ A, smul_smul]; norm_num

/-- Euclidean Hessian matrix of a finite sum of ridge functions `x ↦ ∑ n : ν, g n ⟪a n, x⟫`:
`D²(∑_n g_n(⟪a_n, ·⟫))(x) = ∑_n g_n''(⟪a_n, x⟫) a_n a_nᵀ`. -/
theorem euclidHessianMatrix_sum_comp_inner {ν : Type*} [Fintype ν] {g : ν → ℝ → ℝ}
    (hg : ∀ n, Differentiable ℝ (g n)) (a : ν → EuclideanSpace ℝ ι) {x : EuclideanSpace ℝ ι}
    (hg' : ∀ n, DifferentiableAt ℝ (deriv (g n)) ⟪a n, x⟫) :
    euclidHessianMatrix (fun y ↦ ∑ n : ν, g n ⟪a n, y⟫) x =
      ∑ n : ν, deriv (deriv (g n)) ⟪a n, x⟫ • Matrix.vecMulVec (a n).ofLp (a n).ofLp := by
  have hterm : ∀ n : ν, HasFDerivAt (fun y ↦ deriv (g n) ⟪a n, y⟫ • a n)
      ((innerSL ℝ (a n)).smulRight (deriv (deriv (g n)) ⟪a n, x⟫ • a n)) x := fun n ↦ by
    have h1 : HasFDerivAt (fun y ↦ deriv (g n) ⟪a n, y⟫)
        (deriv (deriv (g n)) ⟪a n, x⟫ • innerSL ℝ (a n)) x :=
      ((hg' n).hasDerivAt.comp_hasFDerivAt x (innerSL ℝ (a n)).hasFDerivAt).congr_fderiv
        (by ext v; simp)
    refine (h1.smul_const (a n)).congr_fderiv ?_
    ext v i; simp only [smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
      PiLp.smul_apply, smul_eq_mul]; ring
  ext i j
  rw [euclidHessianMatrix_apply, funext (gradient_sum_comp_inner hg a),
    (HasFDerivAt.fun_sum fun n _ ↦ hterm n).fderiv]
  change EuclideanSpace.proj (𝕜 := ℝ) i
    ((∑ n : ν, (innerSL ℝ (a n)).smulRight (deriv (deriv (g n)) ⟪a n, x⟫ • a n))
      (EuclideanSpace.single j 1)) = _
  rw [FunLike.coe_sum, Finset.sum_apply, map_sum]
  simp only [EuclideanSpace.coe_proj, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
    PiLp.smul_apply, smul_eq_mul, Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hj : ⟪a n, EuclideanSpace.single j 1⟫ = a n j := by rw [PiLp.inner_apply]; simp
  rw [hj]; ring

/-- Euclidean Hessian matrix of `x ↦ ∑ n : ν, g n ⟪a n, x⟫` for `C²` profiles `g n`. -/
theorem euclidHessianMatrix_sum_comp_inner_of_contDiff {ν : Type*} [Fintype ν] {g : ν → ℝ → ℝ}
    (hg : ∀ n, ContDiff ℝ 2 (g n)) (a : ν → EuclideanSpace ℝ ι) (x : EuclideanSpace ℝ ι) :
    euclidHessianMatrix (fun y ↦ ∑ n : ν, g n ⟪a n, y⟫) x =
      ∑ n : ν, deriv (deriv (g n)) ⟪a n, x⟫ • Matrix.vecMulVec (a n).ofLp (a n).ofLp := by
  refine euclidHessianMatrix_sum_comp_inner (fun n ↦ (hg n).differentiable (by simp)) a fun n ↦ ?_
  rw [show deriv (g n) = gradient (g n) from funext fun _ ↦ gradient_eq_deriv'.symm]
  exact ((hg n).gradient_right (m := 1) le_rfl).differentiable one_ne_zero _

end EuclidHessian

/-! ### Polynomial-Growth and Bounded-Hessian Integrability under `multivariateGaussian` -/

section HessianGrowth

variable {ι : Type*} [Fintype ι]

private lemma one_add_norm_mul_one_add_norm_pow_le {V : Type*} [SeminormedAddCommGroup V]
    (x : V) (k : ℕ) : (1 + ‖x‖) * (1 + ‖x‖ ^ k) ≤ 4 * (1 + ‖x‖ ^ (k + 1)) := by
  by_cases hx : ‖x‖ ≤ 1
  · have hk : ‖x‖ ^ k ≤ 1 := pow_le_one₀ (norm_nonneg x) hx
    have hm : (1 + ‖x‖) * (1 + ‖x‖ ^ k) ≤ 2 * 2 :=
      mul_le_mul (by linarith) (by linarith) (by positivity) (by norm_num)
    linarith [pow_nonneg (norm_nonneg x) (k + 1)]
  · have hx1 : 1 ≤ ‖x‖ := le_of_not_ge hx
    have h1 : ‖x‖ ≤ ‖x‖ ^ (k + 1) := by simpa using pow_le_pow_right₀ hx1 (Nat.succ_pos k)
    have h2 : ‖x‖ ^ k ≤ ‖x‖ ^ (k + 1) := pow_le_pow_right₀ hx1 (Nat.le_succ k)
    have h3 : ‖x‖ * ‖x‖ ^ k = ‖x‖ ^ (k + 1) := by rw [pow_succ']
    linarith [pow_nonneg (norm_nonneg x) (k + 1)]

private lemma norm_le_of_mem_segment_zero {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {x y : E} (hy : y ∈ segment ℝ (0 : E) x) : ‖y‖ ≤ ‖x‖ := by
  rcases hy with ⟨a, b, _, hb, hab, rfl⟩
  rw [smul_zero, zero_add, norm_smul, Real.norm_eq_abs, abs_of_nonneg hb]
  exact mul_le_of_le_one_left (norm_nonneg x) (by linarith)

private lemma hasPolynomialGrowth_of_fderiv_poly {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {G : EuclideanSpace ℝ ι → E} (hG : Differentiable ℝ G)
    (hdG : HasPolynomialGrowth (fderiv ℝ G)) : HasPolynomialGrowth G := by
  obtain ⟨C, k, hC, hb⟩ := hdG
  refine ⟨‖G 0‖ + 4 * C, k + 1, by positivity, fun x ↦ ?_⟩
  have hseg := (convex_segment (0 : EuclideanSpace ℝ ι) x).norm_image_sub_le_of_norm_fderiv_le
    (fun y _ ↦ hG y)
    (fun y hy ↦ (hb y).trans (mul_le_mul_of_nonneg_left
      (add_le_add_right (pow_le_pow_left₀ (norm_nonneg y) (norm_le_of_mem_segment_zero hy) k) 1)
      hC))
    (left_mem_segment ℝ 0 x) (right_mem_segment ℝ 0 x)
  rw [sub_zero] at hseg
  have htri : ‖G x‖ ≤ ‖G 0‖ + ‖G x - G 0‖ :=
    ( by abel_nf : ‖G x‖ = ‖G 0 + (G x - G 0)‖).le.trans (norm_add_le _ _)
  have hm := one_add_norm_mul_one_add_norm_pow_le x k
  nlinarith [norm_nonneg (G 0), pow_nonneg (norm_nonneg x) k, pow_nonneg (norm_nonneg x) (k + 1)]

/-- If `f ∈ C²` and `fderiv ℝ (gradient f)` has polynomial growth, then `gradient f` has polynomial
growth. -/
theorem hasPolynomialGrowth_gradient_of_hasPolynomialGrowth_fderiv_gradient
    {f : EuclideanSpace ℝ ι → ℝ} (hf : ContDiff ℝ 2 f)
    (hH : HasPolynomialGrowth (fderiv ℝ (gradient f))) : HasPolynomialGrowth (gradient f) :=
  hasPolynomialGrowth_of_fderiv_poly
    ((hf.gradient_right (m := 1) le_rfl).differentiable one_ne_zero) hH

/-- If `f ∈ C²` and `fderiv ℝ (gradient f)` has polynomial growth, then `f` has polynomial growth.
-/
theorem hasPolynomialGrowth_of_hasPolynomialGrowth_fderiv_gradient
    {f : EuclideanSpace ℝ ι → ℝ} (hf : ContDiff ℝ 2 f)
    (hH : HasPolynomialGrowth (fderiv ℝ (gradient f))) : HasPolynomialGrowth f := by
  obtain ⟨C, k, hC, hb⟩ := hasPolynomialGrowth_gradient_of_hasPolynomialGrowth_fderiv_gradient hf hH
  exact hasPolynomialGrowth_of_fderiv_poly (hf.differentiable (by simp))
    ⟨C, k, hC, fun y ↦ by rw [← TauCeti.norm_gradient_eq_norm_fderiv]; exact hb y⟩

/-- Linear growth bound `‖gradient f x‖ ≤ ‖gradient f 0‖ + B * ‖x‖` for `f ∈ C²` with
`∀ x, ‖fderiv ℝ (gradient f) x‖ ≤ B`. -/
theorem norm_gradient_le_of_norm_fderiv_gradient_le {f : EuclideanSpace ℝ ι → ℝ} {B : ℝ}
    (hf : ContDiff ℝ 2 f) (hB : ∀ x, ‖fderiv ℝ (gradient f) x‖ ≤ B) (x : EuclideanSpace ℝ ι) :
    ‖gradient f x‖ ≤ ‖gradient f 0‖ + B * ‖x‖ := by
  have hseg := convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun y _ ↦ (hf.gradient_right (m := 1) le_rfl).differentiable one_ne_zero y)
    (fun y _ ↦ hB y) (mem_univ (0 : EuclideanSpace ℝ ι)) (mem_univ x)
  rw [sub_zero] at hseg
  have htri : ‖gradient f x‖ ≤ ‖gradient f 0‖ + ‖gradient f x - gradient f 0‖ :=
    (by abel_nf : ‖gradient f x‖ = ‖gradient f 0 + (gradient f x - gradient f 0)‖).le.trans
      (norm_add_le _ _)
  linarith

/-- Quadratic growth bound `|f x| ≤ |f 0| + ‖gradient f 0‖ * ‖x‖ + B * ‖x‖ ^ 2` for `f ∈ C²` with
`∀ x, ‖fderiv ℝ (gradient f) x‖ ≤ B`. -/
theorem abs_le_of_norm_fderiv_gradient_le {f : EuclideanSpace ℝ ι → ℝ} {B : ℝ}
    (hf : ContDiff ℝ 2 f) (hB : ∀ x, ‖fderiv ℝ (gradient f) x‖ ≤ B) (x : EuclideanSpace ℝ ι) :
    |f x| ≤ |f 0| + ‖gradient f 0‖ * ‖x‖ + B * ‖x‖ ^ 2 := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hseg := (convex_segment (0 : EuclideanSpace ℝ ι) x).norm_image_sub_le_of_norm_fderiv_le
    (fun y _ ↦ hf.differentiable (by simp) y)
    (fun y hy ↦ by
      rw [← TauCeti.norm_gradient_eq_norm_fderiv]
      exact (norm_gradient_le_of_norm_fderiv_gradient_le hf hB y).trans
        (add_le_add_right (mul_le_mul_of_nonneg_left (norm_le_of_mem_segment_zero hy) hB0) _))
    (left_mem_segment ℝ 0 x) (right_mem_segment ℝ 0 x)
  rw [sub_zero, Real.norm_eq_abs] at hseg
  have htri : |f x| ≤ |f 0| + |f x - f 0| :=
    (by ring_nf : |f x| = |f 0 + (f x - f 0)|).le.trans (abs_add_le _ _)
  nlinarith

private lemma hasPolynomialGrowth_fderiv_gradient_of_bound {f : EuclideanSpace ℝ ι → ℝ} {B : ℝ}
    (hB : ∀ x, ‖fderiv ℝ (gradient f) x‖ ≤ B) :
    HasPolynomialGrowth (fderiv ℝ (gradient f)) :=
  ⟨B, 0, (norm_nonneg _).trans (hB 0),
    fun x ↦ by rw [pow_zero]; linarith [(norm_nonneg _).trans (hB 0), hB x]⟩

private lemma mul_norm_sub_poly_bound (m x : EuclideanSpace ℝ ι) {u C : ℝ} {k : ℕ}
    (hu0 : 0 ≤ u) (hu : u ≤ C * (1 + ‖x‖ ^ k)) :
    ‖x - m‖ * u ≤ (4 * (1 + ‖m‖) * max C 0) * (1 + ‖x‖ ^ (k + 1)) := by
  have hsub : ‖x - m‖ ≤ (1 + ‖m‖) * (1 + ‖x‖) := by
    nlinarith [norm_sub_le x m, norm_nonneg x, norm_nonneg m]
  have hu' : u ≤ max C 0 * (1 + ‖x‖ ^ k) :=
    hu.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity))
  calc ‖x - m‖ * u
      ≤ ((1 + ‖m‖) * (1 + ‖x‖)) * (max C 0 * (1 + ‖x‖ ^ k)) :=
        mul_le_mul hsub hu' hu0 (by positivity)
    _ = (1 + ‖m‖) * max C 0 * ((1 + ‖x‖) * (1 + ‖x‖ ^ k)) := by ring
    _ ≤ (1 + ‖m‖) * max C 0 * (4 * (1 + ‖x‖ ^ (k + 1))) :=
        mul_le_mul_of_nonneg_left (one_add_norm_mul_one_add_norm_pow_le x k) (by positivity)
    _ = (4 * (1 + ‖m‖) * max C 0) * (1 + ‖x‖ ^ (k + 1)) := by ring

end HessianGrowth

section PolynomialGrowthIntegrability

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma integrable_norm_pow_multivariateGaussian (m : EuclideanSpace ℝ ι)
    (S : Matrix ι ι ℝ) (k : ℕ) :
    Integrable (fun x : EuclideanSpace ℝ ι ↦ ‖x‖ ^ k) (multivariateGaussian m S) := by
  by_cases hk : k = 0
  · subst hk; simp
  · simpa [id_eq] using (IsGaussian.memLp_id (multivariateGaussian m S) (k : ℝ≥0∞)
      (ENNReal.natCast_ne_top k)).integrable_norm_pow hk

/-- Any `multivariateGaussian m S`-a.e. strongly measurable map `g` into a normed group satisfying
`∀ x, ‖g x‖ ≤ C * (1 + ‖x‖ ^ k)` is Bochner integrable under `multivariateGaussian m S`. -/
theorem integrable_multivariateGaussian_of_le_one_add_norm_pow {E : Type*} [NormedAddCommGroup E]
    (m : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) {g : EuclideanSpace ℝ ι → E} {C : ℝ} {k : ℕ}
    (hg_meas : AEStronglyMeasurable g (multivariateGaussian m S))
    (hg_bound : ∀ x, ‖g x‖ ≤ C * (1 + ‖x‖ ^ k)) :
    Integrable g (multivariateGaussian m S) :=
  (((integrable_const (1 : ℝ)).add
    (integrable_norm_pow_multivariateGaussian m S k)).const_mul (max C 0)).mono' hg_meas
    (ae_of_all _ fun x ↦
      (hg_bound x).trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity)))

/-- Any `multivariateGaussian m S`-a.e. strongly measurable map `g` with `HasPolynomialGrowth g` is
Bochner integrable under `multivariateGaussian m S`. -/
theorem integrable_multivariateGaussian_of_hasPolynomialGrowth {E : Type*} [NormedAddCommGroup E]
    (m : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) {g : EuclideanSpace ℝ ι → E}
    (hg_meas : AEStronglyMeasurable g (multivariateGaussian m S))
    (hg_poly : HasPolynomialGrowth g) :
    Integrable g (multivariateGaussian m S) := by
  obtain ⟨C, k, _, hb⟩ := hg_poly
  exact integrable_multivariateGaussian_of_le_one_add_norm_pow m S hg_meas hb

/-- Polynomial-growth maps remain Bochner integrable under `multivariateGaussian m S` after
multiplying by a centered coordinate `(x i - m i)`. -/
theorem integrable_sub_smul_multivariateGaussian_of_le_one_add_norm_pow {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (m : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (i : ι)
    {g : EuclideanSpace ℝ ι → E} {C : ℝ} {k : ℕ}
    (hg_meas : AEStronglyMeasurable g (multivariateGaussian m S))
    (hg_bound : ∀ x, ‖g x‖ ≤ C * (1 + ‖x‖ ^ k)) :
    Integrable (fun x ↦ (x i - m i) • g x) (multivariateGaussian m S) :=
  integrable_multivariateGaussian_of_le_one_add_norm_pow m S
    (((EuclideanSpace.proj i).continuous.sub continuous_const).aestronglyMeasurable.smul hg_meas)
    fun x ↦ by
      rw [norm_smul]
      exact (mul_le_mul_of_nonneg_right (PiLp.norm_apply_le (x - m) i) (norm_nonneg _)).trans
        (mul_norm_sub_poly_bound m x (norm_nonneg _) (hg_bound x))

/-- Polynomial-growth maps remain Bochner integrable under `multivariateGaussian m S` after
multiplying by a centered quadratic product `(x i - m i) * (x j - m j)`. -/
theorem integrable_sub_mul_sub_smul_multivariateGaussian_of_le_one_add_norm_pow {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (m : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (i j : ι)
    {g : EuclideanSpace ℝ ι → E} {C : ℝ} {k : ℕ}
    (hg_meas : AEStronglyMeasurable g (multivariateGaussian m S))
    (hg_bound : ∀ x, ‖g x‖ ≤ C * (1 + ‖x‖ ^ k)) :
    Integrable (fun x ↦ ((x i - m i) * (x j - m j)) • g x) (multivariateGaussian m S) := by
  have hj_meas : AEStronglyMeasurable (fun x ↦ (x j - m j) • g x) (multivariateGaussian m S) :=
    ((EuclideanSpace.proj j).continuous.sub continuous_const).aestronglyMeasurable.smul hg_meas
  simpa only [mul_smul] using
    integrable_sub_smul_multivariateGaussian_of_le_one_add_norm_pow m S i hj_meas fun x ↦ by
      rw [norm_smul]
      exact (mul_le_mul_of_nonneg_right (PiLp.norm_apply_le (x - m) j) (norm_nonneg _)).trans
        (mul_norm_sub_poly_bound m x (norm_nonneg _) (hg_bound x))

/-- For a scalar polynomial-growth function `f`, `x ↦ f x • (x - m)` is Bochner integrable under
`multivariateGaussian m S`. -/
theorem integrable_smul_sub_multivariateGaussian_of_le_one_add_norm_pow
    (m : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) {f : EuclideanSpace ℝ ι → ℝ} {C : ℝ} {k : ℕ}
    (hf_meas : AEStronglyMeasurable f (multivariateGaussian m S))
    (hf_bound : ∀ x, ‖f x‖ ≤ C * (1 + ‖x‖ ^ k)) :
    Integrable (fun x ↦ f x • (x - m)) (multivariateGaussian m S) :=
  integrable_multivariateGaussian_of_le_one_add_norm_pow m S
    (hf_meas.smul (continuous_id.sub continuous_const).aestronglyMeasurable) fun x ↦ by
      rw [norm_smul, mul_comm]; exact mul_norm_sub_poly_bound m x (norm_nonneg _) (hf_bound x)

/-- Automatic integrability of `f` under `multivariateGaussian m S` when `f ∈ C²` has bounded
Hessian. -/
theorem integrable_multivariateGaussian_of_norm_fderiv_gradient_le (m : EuclideanSpace ℝ ι)
    (S : Matrix ι ι ℝ) {f : EuclideanSpace ℝ ι → ℝ} {B : ℝ} (hf : ContDiff ℝ 2 f)
    (hB : ∀ x, ‖fderiv ℝ (gradient f) x‖ ≤ B) : Integrable f (multivariateGaussian m S) :=
  integrable_multivariateGaussian_of_hasPolynomialGrowth m S hf.continuous.aestronglyMeasurable
    (hasPolynomialGrowth_of_hasPolynomialGrowth_fderiv_gradient hf
      (hasPolynomialGrowth_fderiv_gradient_of_bound hB))

/-- Automatic Bochner integrability of `gradient f` under `multivariateGaussian m S` when `f ∈ C²`
has bounded Hessian. -/
theorem integrable_gradient_multivariateGaussian_of_norm_fderiv_gradient_le
    (m : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) {f : EuclideanSpace ℝ ι → ℝ} {B : ℝ}
    (hf : ContDiff ℝ 2 f) (hB : ∀ x, ‖fderiv ℝ (gradient f) x‖ ≤ B) :
    Integrable (gradient f) (multivariateGaussian m S) :=
  integrable_multivariateGaussian_of_hasPolynomialGrowth m S
    (hf.continuous_gradient (by simp)).aestronglyMeasurable
    (hasPolynomialGrowth_gradient_of_hasPolynomialGrowth_fderiv_gradient hf
      (hasPolynomialGrowth_fderiv_gradient_of_bound hB))

/-- Automatic Bochner integrability of `x ↦ f x • (x - m)` under `multivariateGaussian m S` when
`f ∈ C²` has bounded Hessian. -/
theorem integrable_smul_sub_of_norm_fderiv_gradient_le (m : EuclideanSpace ℝ ι)
    (S : Matrix ι ι ℝ) {f : EuclideanSpace ℝ ι → ℝ} {B : ℝ} (hf : ContDiff ℝ 2 f)
    (hB : ∀ x, ‖fderiv ℝ (gradient f) x‖ ≤ B) :
    Integrable (fun x ↦ f x • (x - m)) (multivariateGaussian m S) := by
  obtain ⟨C, k, _, hb⟩ := hasPolynomialGrowth_of_hasPolynomialGrowth_fderiv_gradient hf
    (hasPolynomialGrowth_fderiv_gradient_of_bound hB)
  exact integrable_smul_sub_multivariateGaussian_of_le_one_add_norm_pow m S
    hf.continuous.aestronglyMeasurable hb

/-- Automatic integrability of `x ↦ (x i - m i) * (x j - m j) * (f x - c)` under
`multivariateGaussian m S` when `f ∈ C²` has bounded Hessian. -/
theorem integrable_bonnetPrice_of_norm_fderiv_gradient_le (m : EuclideanSpace ℝ ι)
    (S : Matrix ι ι ℝ) (i j : ι) (c : ℝ) {f : EuclideanSpace ℝ ι → ℝ} {B : ℝ}
    (hf : ContDiff ℝ 2 f) (hB : ∀ x, ‖fderiv ℝ (gradient f) x‖ ≤ B) :
    Integrable (fun x ↦ (x i - m i) * (x j - m j) * (f x - c)) (multivariateGaussian m S) := by
  obtain ⟨C, k, _, hb⟩ := (hasPolynomialGrowth_of_hasPolynomialGrowth_fderiv_gradient hf
    (hasPolynomialGrowth_fderiv_gradient_of_bound hB)).sub (hasPolynomialGrowth_const c)
  have hb' : ∀ x, ‖f x - c‖ ≤ C * (1 + ‖x‖ ^ k) := hb
  simpa only [smul_eq_mul] using
    integrable_sub_mul_sub_smul_multivariateGaussian_of_le_one_add_norm_pow m S i j
      (g := fun x ↦ f x - c) (hf.continuous.sub continuous_const).aestronglyMeasurable hb'

/-- Automatic integrability of every Hessian entry `x ↦ euclidHessianMatrix f x k l` under
`multivariateGaussian m S` when `f ∈ C²` has bounded Hessian. -/
theorem integrable_euclidHessianMatrix_of_norm_fderiv_gradient_le (m : EuclideanSpace ℝ ι)
    (S : Matrix ι ι ℝ) (k l : ι) {f : EuclideanSpace ℝ ι → ℝ} {B : ℝ}
    (hB : ∀ x, ‖fderiv ℝ (gradient f) x‖ ≤ B) :
    Integrable (fun x ↦ euclidHessianMatrix f x k l) (multivariateGaussian m S) :=
  integrable_multivariateGaussian_of_le_one_add_norm_pow m S
    (measurable_euclidHessianMatrix_apply f k l).aestronglyMeasurable (C := B) (k := 0) fun x ↦ by
      rw [Real.norm_eq_abs, pow_zero]
      linarith [(norm_nonneg _).trans (hB 0), abs_euclidHessianMatrix_apply_le f x k l, hB x]

end PolynomialGrowthIntegrability

/-! ### First-Order Multivariate Gaussian Stein Identities -/

section FirstOrderStein

private lemma integrable_finset_sum_aux {α β E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} (s : Finset β) {g : β → α → E}
    (hg : ∀ b ∈ s, Integrable (g b) μ) : Integrable (fun a ↦ ∑ b ∈ s, g b a) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert b s hbs ih =>
      simp_rw [Finset.sum_insert hbs]
      exact (hg b (Finset.mem_insert_self b s)).add
        (ih fun c hc ↦ hg c (Finset.mem_insert_of_mem hc))

private lemma integral_finset_sum_aux {α β E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ : Measure α} (s : Finset β) {g : β → α → E}
    (hg : ∀ b ∈ s, Integrable (g b) μ) : ∫ a, ∑ b ∈ s, g b a ∂μ = ∑ b ∈ s, ∫ a, g b a ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert b s hbs ih =>
      simp_rw [Finset.sum_insert hbs]
      rw [integral_add (hg b (Finset.mem_insert_self b s))
        (integrable_finset_sum_aux s fun c hc ↦ hg c (Finset.mem_insert_of_mem hc)),
        ih fun c hc ↦ hg c (Finset.mem_insert_of_mem hc)]

variable {ι : Type*} [Fintype ι]

private lemma integrable_euclideanSpace_of_coord {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {g : α → EuclideanSpace ℝ ι} (hg : ∀ r : ι, Integrable (fun a ↦ g a r) μ) :
    Integrable g μ := by
  rw [show g = fun a ↦ ∑ r : ι, g a r • EuclideanSpace.basisFun ι ℝ r from
    funext fun a ↦ ((EuclideanSpace.basisFun ι ℝ).sum_repr (g a)).symm]
  exact integrable_finset_sum_aux Finset.univ fun r _ ↦ (hg r).smul_const _

/-- Any differentiable function `f` on `EuclideanSpace ℝ ι` whose centered first moment
`x ↦ f x • (x - m)` is integrable against a finite measure `μ` is itself `μ`-integrable. -/
theorem integrable_of_differentiable_of_integrable_smul_sub
    {μ : Measure (EuclideanSpace ℝ ι)} [IsFiniteMeasure μ] {m : EuclideanSpace ℝ ι}
    {f : EuclideanSpace ℝ ι → ℝ} (hf : Differentiable ℝ f)
    (hxf : Integrable (fun x ↦ f x • (x - m)) μ) : Integrable f μ := by
  obtain ⟨C, hC⟩ :=
    (isCompact_closedBall m 1).exists_bound_of_continuousOn hf.continuous.continuousOn
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC m (Metric.mem_closedBall_self zero_le_one))
  refine ((integrable_const C).add hxf.norm).mono' hf.continuous.aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  by_cases hx : x ∈ Metric.closedBall m 1
  · exact (hC x hx).trans (le_add_of_nonneg_right (norm_nonneg _))
  · rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hx
    calc ‖f x‖ ≤ ‖f x‖ * ‖x - m‖ := le_mul_of_one_le_right (norm_nonneg _) hx.le
      _ = ‖f x • (x - m)‖ := (norm_smul _ _).symm
      _ ≤ C + ‖f x • (x - m)‖ := le_add_of_nonneg_left hC0

variable [DecidableEq ι]

private lemma multivariateGaussian_eq_map_stdGaussian {m : EuclideanSpace ℝ ι}
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) :
    multivariateGaussian m S =
      (stdGaussian (EuclideanSpace ℝ ι)).map
        (fun y ↦ m + Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) y) := by
  have h1 := TauCeti.Probability.map_affine_multivariateGaussian
    (0 : EuclideanSpace ℝ ι) Matrix.PosSemidef.one (CFC.sqrt S) m
  rw [map_zero, zero_add, Matrix.mul_one, hS.sqrt_mul_transpose_sqrt,
    multivariateGaussian_zero_one] at h1
  rw [← h1]; congr 1; ext y i; simp [add_comm]

private lemma multivariateGaussian_eq_map_gaussianRefMeasure {m : EuclideanSpace ℝ ι}
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) :
    multivariateGaussian m S =
      (gaussianRefMeasure ι 1).map
        (fun z ↦ m + Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) (WithLp.toLp 2 z)) := by
  have hpi : stdGaussian (EuclideanSpace ℝ ι) = (gaussianRefMeasure ι 1).map (WithLp.toLp 2) := by
    rw [gaussianRefMeasure_def, map_pi_eq_stdGaussian]
  rw [multivariateGaussian_eq_map_stdGaussian hS, hpi, Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

private lemma integrable_eval_mul_comp_gaussianRefMeasure {m : EuclideanSpace ℝ ι}
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) {f : EuclideanSpace ℝ ι → ℝ} (hf : Differentiable ℝ f)
    (hxf : Integrable (fun x ↦ f x • (x - m)) (multivariateGaussian m S)) (k : ι) :
    Integrable
      (fun z : ι → ℝ ↦
        z k * f (m + Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) (WithLp.toLp 2 z)))
      (gaussianRefMeasure ι 1) := by
  let T : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι := Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)
  let P : Measure (EuclideanSpace ℝ ι) := stdGaussian (EuclideanSpace ℝ ι)
  have hf_int := integrable_of_differentiable_of_integrable_smul_sub hf hxf
  have hmapP : multivariateGaussian m S = P.map (fun y ↦ m + T y) :=
    multivariateGaussian_eq_map_stdGaussian hS
  have hfP : Integrable (fun y ↦ f (m + T y)) P := by
    rw [hmapP] at hf_int
    exact (integrable_map_measure hf.continuous.aestronglyMeasurable (by fun_prop)).1 hf_int
  have hxfP : Integrable (fun y ↦ f (m + T y) • T y) P := by
    rw [hmapP] at hxf
    simpa [Function.comp_def] using (integrable_map_measure
      (hf.continuous.aestronglyMeasurable.smul
        (continuous_id.sub continuous_const).aestronglyMeasurable) (by fun_prop)).1 hxf
  let K : Submodule ℝ (EuclideanSpace ℝ ι) := LinearMap.range T.toLinearMap
  let ek : EuclideanSpace ℝ ι := EuclideanSpace.single k 1
  let w₁ : EuclideanSpace ℝ ι := K.starProjection ek
  let w₂ : EuclideanSpace ℝ ι := ek - w₁
  obtain ⟨u, hu⟩ : ∃ u : EuclideanSpace ℝ ι, T u = w₁ := Submodule.starProjection_apply_mem K ek
  have hw₂_orth : ∀ v, ⟪w₂, T v⟫ = 0 := fun v ↦
    (Submodule.mem_orthogonal' K w₂).1 (Submodule.sub_starProjection_mem_orthogonal ek) (T v)
      ⟨v, rfl⟩
  have hT_symm : ∀ x y, ⟪T x, y⟫ = ⟪x, T y⟫ := fun x y ↦ by
    have hA_symm : (CFC.sqrt S).IsSymm := Matrix.isHermitian_iff_isSymm.1
      (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg S)).isHermitian
    rw [← ContinuousLinearMap.adjoint_inner_right, Matrix.adjoint_toEuclideanCLM,
      Matrix.conjTranspose_eq_transpose_of_trivial, hA_symm.eq]
  have hint1 : Integrable (fun y ↦ ⟪w₁, y⟫ * f (m + T y)) P := by
    refine (hxfP.norm.const_mul ‖u‖).mono'
      (((innerSL ℝ w₁).continuous.mul
        (hf.continuous.comp (continuous_const.add T.continuous))).aestronglyMeasurable)
      (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_eq_abs, show ⟪w₁, y⟫ * f (m + T y) = ⟪u, f (m + T y) • T y⟫ from by
      rw [← hu, hT_symm u y, inner_smul_right, mul_comm], ← Real.norm_eq_abs]
    exact norm_inner_le_norm u (f (m + T y) • T y)
  have hint2 : Integrable (fun y ↦ ⟪w₂, y⟫ * f (m + T y)) P := by
    let L : EuclideanSpace ℝ ι →L[ℝ] ℝ × EuclideanSpace ℝ ι := (innerSL ℝ w₂).prod T
    have hGL : HasGaussianLaw L P := by
      simpa [Function.comp_def] using
        HasGaussianLaw.map_of_measurable L (IsGaussian.hasGaussianLaw_id (μ := P)) (by fun_prop)
    have hind : IndepFun (fun y : EuclideanSpace ℝ ι ↦ ⟪w₂, y⟫) T P := by
      refine HasGaussianLaw.indepFun_of_covariance_inner hGL fun r v ↦ ?_
      rw [show (fun q : EuclideanSpace ℝ ι ↦ ⟪r, ⟪w₂, q⟫⟫_ℝ) = fun q ↦ ⟪r • w₂, q⟫ from by
          ext q; simp [RCLike.inner_apply, inner_smul_left, mul_comm],
        show (fun q : EuclideanSpace ℝ ι ↦ ⟪v, T q⟫) = fun q ↦ ⟪T v, q⟫ from by
          ext q; rw [← hT_symm v q, real_inner_comm],
        ← covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id, covarianceBilin_stdGaussian,
        innerSL_apply_apply, inner_smul_left, hw₂_orth v, mul_zero]
    have hind_f : IndepFun (fun y : EuclideanSpace ℝ ι ↦ ⟪w₂, y⟫) (fun y ↦ f (m + T y)) P :=
      hind.comp measurable_id (hf.continuous.measurable.comp (measurable_const_add m))
    simpa [smul_eq_mul] using
      hind_f.integrable_smul ((innerSL ℝ w₂).integrable_comp IsGaussian.integrable_fun_id) hfP
  have hintP : Integrable (fun y ↦ y k * f (m + T y)) P := by
    refine (hint1.add hint2).congr (ae_of_all _ fun y ↦ ?_)
    have hek : ⟪w₁, y⟫ + ⟪w₂, y⟫ = y k := by
      rw [← inner_add_left, show w₁ + w₂ = ek by simp [w₂], PiLp.inner_apply]; simp [ek]
    dsimp only [Pi.add_apply]; rw [← add_mul, hek]
  have hpi : P = (gaussianRefMeasure ι 1).map (WithLp.toLp 2) := by
    rw [gaussianRefMeasure_def, map_pi_eq_stdGaussian]
  have haesm : AEStronglyMeasurable (fun y : EuclideanSpace ℝ ι ↦ y k * f (m + T y))
      ((gaussianRefMeasure ι 1).map (WithLp.toLp 2)) := by
    rw [← hpi]; exact hintP.aestronglyMeasurable
  rw [hpi] at hintP
  exact (integrable_map_measure haesm
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι ↦ ℝ)).symm.continuous.aemeasurable).1 hintP

/-- Coordinatewise first-order multivariate Gaussian Stein identity for arbitrary
positive-semidefinite covariance matrix `S`. -/
theorem integral_sub_mul_multivariateGaussian (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) {f : EuclideanSpace ℝ ι → ℝ} (hf : Differentiable ℝ f)
    (hxf : Integrable (fun x ↦ f x • (x - m)) (multivariateGaussian m S))
    (hdf : Integrable (gradient f) (multivariateGaussian m S)) (i : ι) :
    ∫ x, (x i - m i) * f x ∂(multivariateGaussian m S) =
      ∑ j : ι, S i j * ∫ x, gradient f x j ∂(multivariateGaussian m S) := by
  let ν := gaussianRefMeasure ι 1
  let A : Matrix ι ι ℝ := CFC.sqrt S
  have hA_symm : A.IsSymm := Matrix.isHermitian_iff_isSymm.1
    (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg S)).isHermitian
  have hA_sq : A * A = S := CFC.sqrt_mul_sqrt_self S hS.nonneg
  let eLp : (ι → ℝ) →L[ℝ] EuclideanSpace ℝ ι :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι ↦ ℝ)).symm.toContinuousLinearMap
  let L : (ι → ℝ) →L[ℝ] EuclideanSpace ℝ ι := (Matrix.toEuclideanCLM (𝕜 := ℝ) A).comp eLp
  let Φ : (ι → ℝ) → EuclideanSpace ℝ ι := fun z ↦ m + L z
  have hΦ_meas : Measurable Φ := by fun_prop
  have hμ_map : multivariateGaussian m S = ν.map Φ :=
    multivariateGaussian_eq_map_gaussianRefMeasure hS
  let F : (ι → ℝ) → ℝ := fun z ↦ f (Φ z)
  have hF_diff : Differentiable ℝ F := fun z ↦ (hf (Φ z)).comp z (L.differentiableAt.const_add m)
  have hF_upd : ∀ (k : ι) (z : ι → ℝ), Differentiable ℝ fun t ↦ F (Function.update z k t) :=
      fun k z ↦ by
    rw [show (fun t ↦ F (Function.update z k t)) =
        F ∘ fun t : ℝ ↦ z + (t - z k) • Pi.single k (1 : ℝ) from by
      ext t; congr 1; ext j; by_cases hjk : j = k <;> simp [hjk]]
    exact hF_diff.comp
      ((differentiable_const z).add ((differentiable_id.sub_const _).smul_const _))
  have hF_part : ∀ (k : ι) (z : ι → ℝ),
      coordPartial k F z = ∑ j : ι, A k j * gradient f (Φ z) j := fun k z ↦ by
    have hd : HasFDerivAt F ((fderiv ℝ f (Φ z)).comp L) z :=
      (hf (Φ z)).hasFDerivAt.comp z (L.hasFDerivAt.const_add m)
    rw [coordPartial_apply, (hF_diff z).lineDeriv_eq_fderiv, hd.fderiv,
      ContinuousLinearMap.comp_apply, ← inner_gradient_left, PiLp.inner_apply]
    have hL_single : ∀ j : ι, L (Pi.single k 1) j = A j k := fun j ↦ by
      have he : eLp (Pi.single k 1) = WithLp.toLp 2 (Pi.single k 1) := rfl
      simp [L, he, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [RCLike.inner_apply, RCLike.conj_to_real, hL_single j, hA_symm.apply j k, mul_comm]
  have hdf_coord : ∀ j : ι, Integrable (fun x ↦ gradient f x j) (multivariateGaussian m S) :=
    fun j ↦ (EuclideanSpace.proj (𝕜 := ℝ) j).integrable_comp hdf
  have hdf_ν : ∀ j : ι, Integrable (fun z ↦ gradient f (Φ z) j) ν := fun j ↦ by
    have hj := hdf_coord j
    have haesm : AEStronglyMeasurable (fun x : EuclideanSpace ℝ ι ↦ gradient f x j) (ν.map Φ) := by
      rw [← hμ_map]; exact (hdf_coord j).aestronglyMeasurable
    rw [hμ_map] at hj; exact (integrable_map_measure haesm hΦ_meas.aemeasurable).1 hj
  have hpart_int : ∀ k : ι, Integrable (coordPartial k F) ν := fun k ↦ by
    rw [funext (hF_part k)]
    exact integrable_finset_sum_aux Finset.univ fun j _ ↦ (hdf_ν j).const_mul (A k j)
  have hzk_int : ∀ k : ι, Integrable (fun z ↦ z k * F z) ν :=
    integrable_eval_mul_comp_gaussianRefMeasure hS hf hxf
  have hibp : ∀ k : ι,
      ∫ z, z k * F z ∂ν =
        ∑ j : ι, A k j * ∫ x, gradient f x j ∂(multivariateGaussian m S) := fun k ↦ by
    have hstep := integral_eval_mul_eq_mul_integral_coordPartial_gaussianRefMeasure
      k 1 (hF_upd k) (hpart_int k) (hzk_int k)
    simp only [NNReal.coe_one, one_mul] at hstep
    rw [hstep, funext (hF_part k),
      integral_finset_sum_aux Finset.univ fun j _ ↦ (hdf_ν j).const_mul (A k j)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_const_mul, hμ_map, integral_map hΦ_meas.aemeasurable
      (by rw [← hμ_map]; exact (hdf_coord j).aestronglyMeasurable)]
  have hxf_i : Integrable (fun x ↦ (x i - m i) * f x) (multivariateGaussian m S) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp hxf).congr
      (ae_of_all _ fun x ↦ by simp [mul_comm])
  calc ∫ x, (x i - m i) * f x ∂(multivariateGaussian m S)
      = ∫ z, (Φ z i - m i) * F z ∂ν := by
          rw [hμ_map, integral_map hΦ_meas.aemeasurable
            (by rw [← hμ_map]; exact hxf_i.aestronglyMeasurable)]
    _ = ∫ z, ∑ k : ι, A i k * (z k * F z) ∂ν := by
          refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
          dsimp only
          have hcoord : Φ z i - m i = ∑ k : ι, A i k * z k := by
            have he : eLp z = WithLp.toLp 2 z := rfl
            simp [Φ, L, he, Matrix.mulVec, dotProduct]
          rw [hcoord, Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    _ = ∑ k : ι, A i k * ∫ z, z k * F z ∂ν := by
          rw [integral_finset_sum_aux Finset.univ fun k _ ↦ (hzk_int k).const_mul (A i k)]
          exact Finset.sum_congr rfl fun k _ ↦ integral_const_mul (A i k) _
    _ = ∑ k : ι, A i k * ∑ j : ι, A k j * ∫ x, gradient f x j ∂(multivariateGaussian m S) :=
          Finset.sum_congr rfl fun k _ ↦ by rw [hibp k]
    _ = ∑ j : ι, S i j * ∫ x, gradient f x j ∂(multivariateGaussian m S) := by
          simp_rw [Finset.mul_sum, ← mul_assoc]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← Finset.sum_mul, ← Matrix.mul_apply, hA_sq]

/-- Vector first-order multivariate Gaussian Stein identity for positive-semidefinite `S`. -/
theorem integral_sub_smul_multivariateGaussian (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) {f : EuclideanSpace ℝ ι → ℝ} (hf : Differentiable ℝ f)
    (hxf : Integrable (fun x ↦ f x • (x - m)) (multivariateGaussian m S))
    (hdf : Integrable (gradient f) (multivariateGaussian m S)) :
    ∫ x, f x • (x - m) ∂(multivariateGaussian m S) =
      S.toEuclideanLin (∫ x, gradient f x ∂(multivariateGaussian m S)) := by
  let μ := multivariateGaussian m S
  ext i
  have hproj := (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm hxf
  simp only [EuclideanSpace.coe_proj, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul] at hproj
  rw [← hproj, integral_congr_ae (ae_of_all _ fun x ↦ mul_comm (f x) (x i - m i)),
    integral_sub_mul_multivariateGaussian m hS hf hxf hdf i,
    ← Matrix.toEuclideanCLM_apply (𝕜 := ℝ), Matrix.toEuclideanCLM_apply_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hrhs := (EuclideanSpace.proj (𝕜 := ℝ) j).integral_comp_comm hdf
  simp only [EuclideanSpace.coe_proj] at hrhs; rw [hrhs]

/-- Centered `(f x - E[f]) • (x - m)` form of the first-order multivariate Gaussian Stein
identity. -/
theorem integral_sub_integral_smul_sub_multivariateGaussian (m : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) {f : EuclideanSpace ℝ ι → ℝ} (hf : Differentiable ℝ f)
    (hxf : Integrable (fun x ↦ f x • (x - m)) (multivariateGaussian m S))
    (hdf : Integrable (gradient f) (multivariateGaussian m S)) :
    ∫ x, (f x - ∫ y, f y ∂(multivariateGaussian m S)) • (x - m) ∂(multivariateGaussian m S) =
      S.toEuclideanLin (∫ x, gradient f x ∂(multivariateGaussian m S)) := by
  let μ := multivariateGaussian m S
  let c : ℝ := ∫ y, f y ∂μ
  have hsub_zero : ∫ x : EuclideanSpace ℝ ι, (x - m) ∂μ = 0 := by
    rw [integral_sub IsGaussian.integrable_fun_id (integrable_const m),
      integral_id_multivariateGaussian, integral_const, probReal_univ, one_smul, sub_self]
  have hsub_int : Integrable (fun x : EuclideanSpace ℝ ι ↦ c • (x - m)) μ :=
    (IsGaussian.integrable_fun_id.sub (integrable_const m)).smul c
  rw [show (fun x ↦ (f x - c) • (x - m)) = fun x ↦ f x • (x - m) - c • (x - m) from
      funext fun x ↦ sub_smul (f x) c (x - m),
    integral_sub hxf hsub_int, integral_smul, hsub_zero, smul_zero, sub_zero]
  exact integral_sub_smul_multivariateGaussian m hS hf hxf hdf

/-- Centered `(f x - E[f]) • x` covariance form of the first-order multivariate Gaussian Stein
identity. -/
theorem integral_sub_integral_smul_multivariateGaussian (m : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) {f : EuclideanSpace ℝ ι → ℝ} (hf : Differentiable ℝ f)
    (hxf : Integrable (fun x ↦ f x • (x - m)) (multivariateGaussian m S))
    (hdf : Integrable (gradient f) (multivariateGaussian m S)) :
    ∫ x, (f x - ∫ y, f y ∂(multivariateGaussian m S)) • x ∂(multivariateGaussian m S) =
      S.toEuclideanLin (∫ x, gradient f x ∂(multivariateGaussian m S)) := by
  let μ := multivariateGaussian m S
  let c : ℝ := ∫ y, f y ∂μ
  have hf_int : Integrable f μ := integrable_of_differentiable_of_integrable_smul_sub hf hxf
  have hfc_int : Integrable (fun x ↦ f x - c) μ := hf_int.sub (integrable_const c)
  have hsub_int : Integrable (fun x ↦ (f x - c) • (x - m)) μ := by
    rw [show (fun x ↦ (f x - c) • (x - m)) = fun x ↦ f x • (x - m) - c • (x - m) from
      funext fun x ↦ sub_smul (f x) c (x - m)]
    exact hxf.sub ((IsGaussian.integrable_fun_id.sub (integrable_const m)).smul c)
  have hfc_zero : ∫ x, (f x - c) ∂μ = 0 := by
    rw [integral_sub hf_int (integrable_const c), integral_const, probReal_univ, smul_eq_mul,
      one_mul, sub_self]
  rw [show (fun x ↦ (f x - c) • x) = fun x ↦ (f x - c) • (x - m) + (f x - c) • m from
      funext fun x ↦ by rw [← smul_add, sub_add_cancel],
    integral_add hsub_int (hfc_int.smul_const m), integral_smul_const, hfc_zero, zero_smul,
    add_zero]
  exact integral_sub_integral_smul_sub_multivariateGaussian m hS hf hxf hdf

/-- First-order multivariate Gaussian Stein identity for polynomial-growth `f` and `gradient f`. -/
theorem integral_sub_smul_multivariateGaussian_of_hasPolynomialGrowth (m : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) {f : EuclideanSpace ℝ ι → ℝ} (hf : Differentiable ℝ f)
    (hf_poly : HasPolynomialGrowth f) (hg_poly : HasPolynomialGrowth (gradient f)) :
    ∫ x, f x • (x - m) ∂(multivariateGaussian m S) =
      S.toEuclideanLin (∫ x, gradient f x ∂(multivariateGaussian m S)) := by
  obtain ⟨C, k, _, hb⟩ := hf_poly
  exact integral_sub_smul_multivariateGaussian m hS hf
    (integrable_smul_sub_multivariateGaussian_of_le_one_add_norm_pow m S
      hf.continuous.aestronglyMeasurable hb)
    (integrable_multivariateGaussian_of_hasPolynomialGrowth m S
      (TauCeti.measurable_gradient f).aestronglyMeasurable hg_poly)

/-- First-order multivariate Gaussian Stein identity for `f ∈ C²` with bounded Hessian. -/
theorem integral_sub_smul_multivariateGaussian_of_norm_fderiv_gradient_le (m : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) {f : EuclideanSpace ℝ ι → ℝ} {B : ℝ}
    (hf : ContDiff ℝ 2 f) (hB : ∀ x, ‖fderiv ℝ (gradient f) x‖ ≤ B) :
    ∫ x, f x • (x - m) ∂(multivariateGaussian m S) =
      S.toEuclideanLin (∫ x, gradient f x ∂(multivariateGaussian m S)) :=
  integral_sub_smul_multivariateGaussian m hS (hf.differentiable (by simp))
    (integrable_smul_sub_of_norm_fderiv_gradient_le m S hf hB)
    (integrable_gradient_multivariateGaussian_of_norm_fderiv_gradient_le m S hf hB)

end FirstOrderStein

/-! ### Second-Order Multivariate Bonnet–Price / Opper–Winther Identities -/

section BonnetPrice

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma hasGradientAt_mul_real {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {u v : E → ℝ} {u' v' x : E}
    (hu : HasGradientAt u u' x) (hv : HasGradientAt v v' x) :
    HasGradientAt (fun y ↦ u y * v y) (u x • v' + v x • u') x := by
  rw [hasGradientAt_iff_hasFDerivAt] at hu hv ⊢
  refine (hu.mul hv).congr_fderiv ?_
  ext w; simp only [add_apply, smul_apply, toDual_apply_apply, map_add, map_smul, smul_eq_mul]

/-- Second-order multivariate Bonnet–Price / Opper–Winther matrix identity under `L¹` Bochner
integrability assumptions (`hS : S.PosSemidef`). -/
theorem bonnetPrice_multivariateGaussian_of_integrable (m : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) {f : EuclideanSpace ℝ ι → ℝ} (hf : ContDiff ℝ 2 f)
    (hxf : Integrable (fun x ↦ f x • (x - m)) (multivariateGaussian m S))
    (hxxf : ∀ i j : ι, Integrable
      (fun x ↦ (x i - m i) * (x j - m j) * (f x - ∫ y, f y ∂(multivariateGaussian m S)))
      (multivariateGaussian m S))
    (hxg : ∀ j : ι, Integrable (fun x ↦ (x j - m j) • gradient f x) (multivariateGaussian m S))
    (hH : ∀ k l : ι, Integrable (fun x ↦ euclidHessianMatrix f x k l) (multivariateGaussian m S)) :
    Matrix.of (fun i j ↦
      ∫ x, (x i - m i) * (x j - m j) * (f x - ∫ y, f y ∂(multivariateGaussian m S))
        ∂(multivariateGaussian m S)) =
      S * (Matrix.of fun k l ↦
        ∫ x, euclidHessianMatrix f x k l ∂(multivariateGaussian m S)) * S := by
  let μ := multivariateGaussian m S
  let c : ℝ := ∫ y, f y ∂μ
  have hS_symm : S.IsSymm := Matrix.isHermitian_iff_isSymm.1 hS.isHermitian
  have hf_diff : Differentiable ℝ f := hf.differentiable (by simp)
  have hgrad_diff : Differentiable ℝ (gradient f) :=
    (hf.gradient_right (m := 1) le_rfl).differentiable one_ne_zero
  have hf_int : Integrable f μ := integrable_of_differentiable_of_integrable_smul_sub hf_diff hxf
  have hfc_int : Integrable (fun x ↦ f x - c) μ := hf_int.sub (integrable_const c)
  have hfc_zero : ∫ x, (f x - c) ∂μ = 0 := by
    rw [integral_sub hf_int (integrable_const c), integral_const, probReal_univ, smul_eq_mul,
      one_mul, sub_self]
  ext i j
  rw [Matrix.of_apply, Matrix.mul_assoc, Matrix.mul_apply]
  let gj : EuclideanSpace ℝ ι → ℝ := fun x ↦ (x j - m j) * (f x - c)
  have hgj_grad_at : ∀ x, HasGradientAt gj
      ((x j - m j) • gradient f x + (f x - c) • EuclideanSpace.single j 1) x := fun x ↦ by
    have h1 : HasGradientAt (fun y : EuclideanSpace ℝ ι ↦ y j - m j)
        (EuclideanSpace.single j 1) x := by
      rw [show (fun y : EuclideanSpace ℝ ι ↦ y j - m j) =
          fun y ↦ ⟪EuclideanSpace.single j 1, y⟫ - m j from by
        funext y; rw [PiLp.inner_apply]; simp, hasGradientAt_iff_hasFDerivAt]
      exact ((hasGradientAt_inner_const_left (EuclideanSpace.single j 1) x).hasFDerivAt).sub_const _
    have h2 : HasGradientAt (fun y ↦ f y - c) (gradient f x) x := by
      rw [hasGradientAt_iff_hasFDerivAt]; exact (hf_diff x).hasGradientAt.hasFDerivAt.sub_const c
    exact hasGradientAt_mul_real h1 h2
  have hgj_grad : gradient gj =
      fun x ↦ (x j - m j) • gradient f x + (f x - c) • EuclideanSpace.single j 1 :=
    funext fun x ↦ (hgj_grad_at x).gradient
  have hgj_xf : Integrable (fun x ↦ gj x • (x - m)) μ :=
    integrable_euclideanSpace_of_coord fun r ↦ (hxxf r j).congr (ae_of_all _ fun x ↦ by
      dsimp only [gj]; simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring)
  have hgj_df : Integrable (gradient gj) μ := by
    rw [hgj_grad]; exact (hxg j).add (hfc_int.smul_const (EuclideanSpace.single j 1))
  rw [integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only [gj]; ring :
      (fun x ↦ (x i - m i) * (x j - m j) * (f x - c)) =ᵐ[μ] fun x ↦ (x i - m i) * gj x),
    integral_sub_mul_multivariateGaussian m hS (fun x ↦ (hgj_grad_at x).differentiableAt)
      hgj_xf hgj_df i]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.mul_apply]; congr 1
  have hk1 : Integrable (fun x ↦ (x j - m j) * gradient f x k) μ := by
    simpa only [Function.comp_def, EuclideanSpace.coe_proj, PiLp.smul_apply, smul_eq_mul] using
      (EuclideanSpace.proj (𝕜 := ℝ) k).integrable_comp (hxg j)
  have hgrad_k : ∫ x, gradient gj x k ∂μ = ∫ x, (x j - m j) * gradient f x k ∂μ := by
    rw [show (fun x ↦ gradient gj x k) = fun x ↦
        (x j - m j) * gradient f x k + (f x - c) * (EuclideanSpace.single j (1 : ℝ)) k from by
      funext x; rw [hgj_grad]; simp,
      integral_add hk1 (hfc_int.mul_const _), integral_mul_const, hfc_zero, zero_mul, add_zero]
  rw [hgrad_k]
  let hk : EuclideanSpace ℝ ι → ℝ := fun x ↦ gradient f x k
  have hhk_diff : Differentiable ℝ hk :=
    fun x ↦ (EuclideanSpace.proj (𝕜 := ℝ) k).differentiableAt.comp x (hgrad_diff x)
  have hhk_grad : ∀ x l, gradient hk x l = euclidHessianMatrix f x k l :=
    fun x l ↦ gradient_coord_gradient_apply (hgrad_diff x) k l
  have hhk_xf : Integrable (fun x ↦ hk x • (x - m)) μ :=
    integrable_euclideanSpace_of_coord fun r ↦
      ((EuclideanSpace.proj (𝕜 := ℝ) k).integrable_comp (hxg r)).congr
        (ae_of_all _ fun x ↦ by simp [hk, mul_comm])
  have hhk_df : Integrable (gradient hk) μ :=
    integrable_euclideanSpace_of_coord fun l ↦
      (hH k l).congr (ae_of_all _ fun x ↦ (hhk_grad x l).symm)
  rw [integral_sub_mul_multivariateGaussian m hS hhk_diff hhk_xf hhk_df j]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [integral_congr_ae (ae_of_all _ fun x ↦ hhk_grad x l), Matrix.of_apply,
    hS_symm.apply j l, mul_comm]

/-- Second-order multivariate Bonnet–Price / Opper–Winther matrix identity under polynomial growth
of the Hessian `fderiv ℝ (gradient f)`. -/
theorem bonnetPrice_multivariateGaussian_of_hasPolynomialGrowth (m : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) {f : EuclideanSpace ℝ ι → ℝ} (hf : ContDiff ℝ 2 f)
    (hH_poly : HasPolynomialGrowth (fderiv ℝ (gradient f))) :
    Matrix.of (fun i j ↦
      ∫ x, (x i - m i) * (x j - m j) * (f x - ∫ y, f y ∂(multivariateGaussian m S))
        ∂(multivariateGaussian m S)) =
      S * (Matrix.of fun k l ↦
        ∫ x, euclidHessianMatrix f x k l ∂(multivariateGaussian m S)) * S := by
  let c : ℝ := ∫ y, f y ∂(multivariateGaussian m S)
  obtain ⟨Cf, kf, _, hfb⟩ := hasPolynomialGrowth_of_hasPolynomialGrowth_fderiv_gradient hf hH_poly
  obtain ⟨Cg, kg, _, hgb⟩ :=
    hasPolynomialGrowth_gradient_of_hasPolynomialGrowth_fderiv_gradient hf hH_poly
  obtain ⟨Cfc, kfc, _, hfcb⟩ :=
    (hasPolynomialGrowth_of_hasPolynomialGrowth_fderiv_gradient hf hH_poly).sub
      (hasPolynomialGrowth_const c)
  obtain ⟨CH, kH, _, hHb⟩ := hH_poly
  refine bonnetPrice_multivariateGaussian_of_integrable m hS hf
    (integrable_smul_sub_multivariateGaussian_of_le_one_add_norm_pow m S
      hf.continuous.aestronglyMeasurable hfb)
    (fun i j ↦ ?_)
    (fun j ↦ integrable_sub_smul_multivariateGaussian_of_le_one_add_norm_pow m S j
      (hf.continuous_gradient (by simp)).aestronglyMeasurable hgb)
    (fun k l ↦ integrable_multivariateGaussian_of_le_one_add_norm_pow m S
      (measurable_euclidHessianMatrix_apply f k l).aestronglyMeasurable fun x ↦ by
        rw [Real.norm_eq_abs]; exact (abs_euclidHessianMatrix_apply_le f x k l).trans (hHb x))
  have hfcb' : ∀ x, ‖f x - c‖ ≤ Cfc * (1 + ‖x‖ ^ kfc) := hfcb
  simpa only [smul_eq_mul] using
    integrable_sub_mul_sub_smul_multivariateGaussian_of_le_one_add_norm_pow m S i j
      (g := fun x ↦ f x - c) (hf.continuous.sub continuous_const).aestronglyMeasurable hfcb'

/-- Zero-boilerplate second-order multivariate Bonnet–Price / Opper–Winther matrix identity for
`f ∈ C²` with uniformly bounded Hessian `∀ x, ‖fderiv ℝ (gradient f) x‖ ≤ B`. -/
theorem bonnetPrice_multivariateGaussian_of_norm_fderiv_gradient_le (m : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) {f : EuclideanSpace ℝ ι → ℝ} {B : ℝ}
    (hf : ContDiff ℝ 2 f) (hB : ∀ x, ‖fderiv ℝ (gradient f) x‖ ≤ B) :
    Matrix.of (fun i j ↦
      ∫ x, (x i - m i) * (x j - m j) * (f x - ∫ y, f y ∂(multivariateGaussian m S))
        ∂(multivariateGaussian m S)) =
      S * (Matrix.of fun k l ↦
        ∫ x, euclidHessianMatrix f x k l ∂(multivariateGaussian m S)) * S :=
  bonnetPrice_multivariateGaussian_of_hasPolynomialGrowth m hS hf
    (hasPolynomialGrowth_fderiv_gradient_of_bound hB)

end BonnetPrice

/-! ### Explicit Planar (`Fin 2`) Positive and Negative Witnesses -/

section PlanarWitnesses

/-- Non-diagonal strictly positive-definite `2 × 2` covariance matrix `[[2, 1], [1, 2]]`. -/
def planarPosDefCov : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 2 else 1

/-- Definitional equation for `ProbabilityTheory.planarPosDefCov`. -/
lemma planarPosDefCov_def :
    planarPosDefCov = Matrix.of fun i j : Fin 2 ↦ if i = j then 2 else 1 := by
  unfold planarPosDefCov; rfl

/-- Entrywise evaluation of `ProbabilityTheory.planarPosDefCov`. -/
@[simp, grind =]
lemma planarPosDefCov_apply (i j : Fin 2) : planarPosDefCov i j = if i = j then 2 else 1 := by
  rw [planarPosDefCov_def, Matrix.of_apply]

/-- Rank-one degenerate positive-semidefinite `2 × 2` covariance matrix `[[1, 1], [1, 1]]`. -/
def planarRankOneCov : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1

/-- Definitional equation for `ProbabilityTheory.planarRankOneCov`. -/
lemma planarRankOneCov_def : planarRankOneCov = Matrix.of fun _ _ : Fin 2 ↦ 1 := by
  unfold planarRankOneCov; rfl

/-- Entrywise evaluation of `ProbabilityTheory.planarRankOneCov`. -/
@[simp, grind =]
lemma planarRankOneCov_apply (i j : Fin 2) : planarRankOneCov i j = 1 := by
  rw [planarRankOneCov_def, Matrix.of_apply]

/-- Explicit planar vector `(a, b) ∈ EuclideanSpace ℝ (Fin 2)`. -/
def planarVec (a b : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then a else b

/-- Definitional equation for `ProbabilityTheory.planarVec`. -/
lemma planarVec_def (a b : ℝ) :
    planarVec a b = WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then a else b := by
  unfold planarVec; rfl

/-- Coordinate evaluation of `ProbabilityTheory.planarVec`. -/
@[simp, grind =]
lemma planarVec_apply (a b : ℝ) (i : Fin 2) : planarVec a b i = if i = 0 then a else b := by
  rw [planarVec_def]

/-- Centered four-point isotropic Rademacher probability measure on `EuclideanSpace ℝ (Fin 2)`
supported equally on `(±1, ±1)`, matching mean `0` and covariance `I₂` while refuting both Stein
and Bonnet–Price identities. -/
def planarIsotropicRademacher : Measure (EuclideanSpace ℝ (Fin 2)) :=
  ENNReal.ofReal (1 / 4) • Measure.dirac (planarVec 1 1) +
    ENNReal.ofReal (1 / 4) • Measure.dirac (planarVec 1 (-1)) +
    ENNReal.ofReal (1 / 4) • Measure.dirac (planarVec (-1) 1) +
    ENNReal.ofReal (1 / 4) • Measure.dirac (planarVec (-1) (-1))

/-- Definitional equation for `ProbabilityTheory.planarIsotropicRademacher`. -/
lemma planarIsotropicRademacher_def :
    planarIsotropicRademacher =
      ENNReal.ofReal (1 / 4) • Measure.dirac (planarVec 1 1) +
        ENNReal.ofReal (1 / 4) • Measure.dirac (planarVec 1 (-1)) +
        ENNReal.ofReal (1 / 4) • Measure.dirac (planarVec (-1) 1) +
        ENNReal.ofReal (1 / 4) • Measure.dirac (planarVec (-1) (-1)) := by
  unfold planarIsotropicRademacher; rfl

/-- Centered two-point probability measure on `EuclideanSpace ℝ (Fin 2)` supported equally on
`(1, 1)` and `(-1, -1)`, matching mean `0` and covariance `planarRankOneCov` while refuting both
Stein and Bonnet–Price identities. -/
def planarDiagonalTwoPoint : Measure (EuclideanSpace ℝ (Fin 2)) :=
  ENNReal.ofReal (1 / 2) • Measure.dirac (planarVec 1 1) +
    ENNReal.ofReal (1 / 2) • Measure.dirac (planarVec (-1) (-1))

/-- Definitional equation for `ProbabilityTheory.planarDiagonalTwoPoint`. -/
lemma planarDiagonalTwoPoint_def :
    planarDiagonalTwoPoint =
      ENNReal.ofReal (1 / 2) • Measure.dirac (planarVec 1 1) +
        ENNReal.ofReal (1 / 2) • Measure.dirac (planarVec (-1) (-1)) := by
  unfold planarDiagonalTwoPoint; rfl

/-- `planarPosDefCov` is strictly positive definite with nonzero off-diagonal entry `1`. -/
theorem posDef_planarPosDefCov : planarPosDefCov.PosDef ∧ planarPosDefCov 0 1 = 1 := by
  refine ⟨Matrix.posDef_iff_dotProduct_mulVec.2 ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp,
    fun v hv ↦ ?_⟩, by simp⟩
  simp only [star_trivial]
  rw [show dotProduct v (planarPosDefCov.mulVec v) = v 0 ^ 2 + v 1 ^ 2 + (v 0 + v 1) ^ 2 from by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, planarPosDefCov_apply, ↓reduceIte,
      Fin.isValue, one_ne_zero, zero_ne_one]; ring]
  have hne : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
    by_contra h; push Not at h; apply hv; ext i; fin_cases i <;> simp [h]
  rcases hne with h0 | h1 <;> [have := sq_pos_of_ne_zero h0; have := sq_pos_of_ne_zero h1] <;>
    positivity

private lemma contDiff_half_norm_sq :
    ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * ⟪x, x⟫) :=
  contDiff_const.mul (contDiff_id.inner ℝ contDiff_id)

private lemma half_inner_one_eq :
    (fun z : EuclideanSpace ℝ (Fin 2) ↦
      (1 / 2 : ℝ) * ⟪z - 0, (1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin (z - 0)⟫) =
      fun z ↦ (1 / 2 : ℝ) * ⟪z, z⟫ := by
  funext z; rw [sub_zero, ← Matrix.toEuclideanCLM_apply (𝕜 := ℝ), map_one, one_apply_eq_self]

private lemma norm_fderiv_gradient_half_norm_sq_le (x : EuclideanSpace ℝ (Fin 2)) :
    ‖fderiv ℝ (gradient fun y : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * ⟪y, y⟫) x‖ ≤ 1 := by
  have hgrad : gradient (fun y : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * ⟪y, y⟫) = fun y ↦ y := by
    funext y
    have h := gradient_half_inner_sub_toEuclideanLin_of_isSymm
      (0 : EuclideanSpace ℝ (Fin 2)) (A := (1 : Matrix (Fin 2) (Fin 2) ℝ)) Matrix.isSymm_one y
    rwa [half_inner_one_eq, sub_zero, ← Matrix.toEuclideanCLM_apply (𝕜 := ℝ), map_one,
      one_apply_eq_self] at h
  rw [hgrad, fderiv_fun_id]; exact ContinuousLinearMap.norm_id_le

private lemma euclidHessianMatrix_half_norm_sq (x : EuclideanSpace ℝ (Fin 2)) :
    euclidHessianMatrix (fun y : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * ⟪y, y⟫) x = 1 := by
  have h := euclidHessianMatrix_half_inner_sub_toEuclideanLin_of_isSymm
    (0 : EuclideanSpace ℝ (Fin 2)) (A := (1 : Matrix (Fin 2) (Fin 2) ℝ)) Matrix.isSymm_one x
  rwa [half_inner_one_eq] at h

/-- Positive non-diagonal planar Gaussian Bonnet–Price witness (`[[5, 4], [4, 5]]`). -/
theorem bonnetPrice_planarPosDefCov_half_norm_sq :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (1 / 2 : ℝ) * ⟪x, x⟫
    let μ := multivariateGaussian 0 planarPosDefCov
    Matrix.of (fun i j ↦ ∫ x, x i * x j * (f x - ∫ y, f y ∂μ) ∂μ) =
      Matrix.of fun i j ↦ if i = j then 5 else 4 := by
  intro f μ
  have hbp := bonnetPrice_multivariateGaussian_of_norm_fderiv_gradient_le
    (0 : EuclideanSpace ℝ (Fin 2)) posDef_planarPosDefCov.1.posSemidef contDiff_half_norm_sq
    norm_fderiv_gradient_half_norm_sq_le
  simp only [PiLp.zero_apply, sub_zero, euclidHessianMatrix_half_norm_sq, integral_const,
    probReal_univ, one_smul] at hbp
  rw [hbp]; ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, planarPosDefCov_apply] <;> norm_num

/-- `planarRankOneCov` is positive semidefinite, has determinant `0`, and is not positive definite.
-/
theorem posSemidef_and_not_posDef_planarRankOneCov :
    planarRankOneCov.PosSemidef ∧ planarRankOneCov.det = 0 ∧ ¬ planarRankOneCov.PosDef := by
  have hpsd : planarRankOneCov.PosSemidef := by
    refine Matrix.posSemidef_iff_dotProduct_mulVec.2 ⟨by ext i j; simp, fun v ↦ ?_⟩
    simp only [star_trivial]
    rw [show dotProduct v (planarRankOneCov.mulVec v) = (v 0 + v 1) ^ 2 from by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, planarRankOneCov_apply]; ring]
    positivity
  have hdet : planarRankOneCov.det = 0 := by rw [Matrix.det_fin_two]; simp
  exact ⟨hpsd, hdet, fun hpd ↦ (ne_of_gt hpd.det_pos) hdet⟩

/-- Degenerate rank-one planar Gaussian Bonnet–Price witness (`[[2, 2], [2, 2]]`). -/
theorem bonnetPrice_planarRankOneCov_half_norm_sq :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (1 / 2 : ℝ) * ⟪x, x⟫
    let μ := multivariateGaussian 0 planarRankOneCov
    Matrix.of (fun i j ↦ ∫ x, x i * x j * (f x - ∫ y, f y ∂μ) ∂μ) = Matrix.of fun _ _ ↦ 2 := by
  intro f μ
  have hbp := bonnetPrice_multivariateGaussian_of_norm_fderiv_gradient_le
    (0 : EuclideanSpace ℝ (Fin 2)) posSemidef_and_not_posDef_planarRankOneCov.1
    contDiff_half_norm_sq norm_fderiv_gradient_half_norm_sq_le
  simp only [PiLp.zero_apply, sub_zero, euclidHessianMatrix_half_norm_sq, integral_const,
    probReal_univ, one_smul] at hbp
  rw [hbp]; ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, planarRankOneCov_apply] <;> norm_num

private lemma integral_planarIsotropicRademacher {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {g : EuclideanSpace ℝ (Fin 2) → E} (hg : Continuous g) :
    ∫ x, g x ∂planarIsotropicRademacher =
      (1 / 4 : ℝ) • g (planarVec 1 1) + (1 / 4 : ℝ) • g (planarVec 1 (-1)) +
        (1 / 4 : ℝ) • g (planarVec (-1) 1) + (1 / 4 : ℝ) • g (planarVec (-1) (-1)) := by
  have hi : ∀ p, Integrable g (ENNReal.ofReal (1 / 4) • Measure.dirac p) :=
    fun _ ↦ (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [planarIsotropicRademacher_def,
    integral_add_measure (((hi _).add_measure (hi _)).add_measure (hi _)) (hi _),
    integral_add_measure ((hi _).add_measure (hi _)) (hi _), integral_add_measure (hi _) (hi _)]
  simp only [integral_smul_measure, integral_dirac' _ _ hg.stronglyMeasurable,
    ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 4)]

private lemma integral_planarDiagonalTwoPoint {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {g : EuclideanSpace ℝ (Fin 2) → E} (hg : Continuous g) :
    ∫ x, g x ∂planarDiagonalTwoPoint =
      (1 / 2 : ℝ) • g (planarVec 1 1) + (1 / 2 : ℝ) • g (planarVec (-1) (-1)) := by
  have hi : ∀ p, Integrable g (ENNReal.ofReal (1 / 2) • Measure.dirac p) :=
    fun _ ↦ (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [planarDiagonalTwoPoint_def, integral_add_measure (hi _) (hi _)]
  simp only [integral_smul_measure, integral_dirac' _ _ hg.stronglyMeasurable,
    ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2)]

/-- `planarIsotropicRademacher` is a Borel probability measure on `EuclideanSpace ℝ (Fin 2)`. -/
instance isProbabilityMeasure_planarIsotropicRademacher :
    IsProbabilityMeasure planarIsotropicRademacher where
  measure_univ := by
    simp only [planarIsotropicRademacher_def, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
      Pi.smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
      smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (0 : ℝ) ≤ 1 / 4),
      ← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 1 / 4 + 1 / 4) (by norm_num : (0 : ℝ) ≤ 1 / 4),
      ← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 1 / 4 + 1 / 4 + 1 / 4)
        (by norm_num : (0 : ℝ) ≤ 1 / 4)]
    norm_num

/-- `planarDiagonalTwoPoint` is a Borel probability measure on `EuclideanSpace ℝ (Fin 2)`. -/
instance isProbabilityMeasure_planarDiagonalTwoPoint :
    IsProbabilityMeasure planarDiagonalTwoPoint where
  measure_univ := by
    simp only [planarDiagonalTwoPoint_def, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
      Pi.smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
      smul_eq_mul, mul_one,
      ← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    norm_num

private lemma gradient_first_coord_cube (x : EuclideanSpace ℝ (Fin 2)) :
    gradient (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 ^ 3) x =
      (3 * x 0 ^ 2) • EuclideanSpace.single 0 1 := by
  have he0 : HasGradientAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0)
      (EuclideanSpace.single 0 1) x := by
    rw [show (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) =
        fun y ↦ ⟪EuclideanSpace.single (0 : Fin 2) (1 : ℝ), y⟫ from by
      funext y; rw [PiLp.inner_apply]; simp]
    exact hasGradientAt_inner_const_left _ x
  exact (HasDerivAt.comp_hasGradientAt (g := fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0)
    (x := x) (hasDerivAt_pow 3 (x 0)) he0).gradient

private lemma half_inner_planarVec_pm_one (a b : ℝ) (ha : a ^ 2 = 1) (hb : b ^ 2 = 1) :
    (1 / 2 : ℝ) * ⟪planarVec a b, planarVec a b⟫ = 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, RCLike.conj_to_real, planarVec_apply, ↓reduceIte, Fin.isValue,
    one_ne_zero]
  linear_combination (1 / 2 : ℝ) * ha + (1 / 2 : ℝ) * hb

private lemma pm_one_refutes_stein_and_bonnetPrice {μ : Measure (EuclideanSpace ℝ (Fin 2))}
    [IsProbabilityMeasure μ] {S : Matrix (Fin 2) (Fin 2) ℝ} (hS00 : S 0 0 = 1)
    (hS_sq_pos : 0 < (S * S) 0 0)
    (hint : ∀ {E : Type} [NormedAddCommGroup E] {g : EuclideanSpace ℝ (Fin 2) → E},
      Continuous g → Integrable g μ)
    (hconst_pm : ∀ (g : EuclideanSpace ℝ (Fin 2) → ℝ), Continuous g →
      ∀ c : ℝ, (∀ a b : ℝ, a ^ 2 = 1 → b ^ 2 = 1 → g (planarVec a b) = c) → ∫ x, g x ∂μ = c) :
    let f₃ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ x 0 ^ 3
    let fq : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (1 / 2 : ℝ) * ⟪x, x⟫
    (∫ x, f₃ x • x ∂μ ≠ S.toEuclideanLin (∫ x, gradient f₃ x ∂μ)) ∧
      (Matrix.of (fun i j ↦ ∫ x, x i * x j * (fq x - ∫ y, fq y ∂μ) ∂μ) ≠
        S * (Matrix.of fun k l ↦ ∫ x, euclidHessianMatrix fq x k l ∂μ) * S) := by
  intro f₃ fq; refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    have hf3_cont : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ f₃ x • x) :=
      ((EuclideanSpace.proj 0).continuous.pow 3).smul continuous_id
    have hlhs : (∫ x, f₃ x • x ∂μ) 0 = 1 := by
      have hp := (EuclideanSpace.proj (𝕜 := ℝ) 0).integral_comp_comm (hint hf3_cont)
      simp only [EuclideanSpace.coe_proj, PiLp.smul_apply, smul_eq_mul] at hp; rw [← hp]
      exact hconst_pm (fun x ↦ f₃ x * x 0)
        (((EuclideanSpace.proj 0).continuous.pow 3).mul (EuclideanSpace.proj 0).continuous) 1
        fun a _ ha _ ↦ by
          dsimp only [f₃]; simp only [planarVec_apply, ↓reduceIte]
          calc a ^ 3 * a = (a ^ 2) ^ 2 := by ring
            _ = 1 := by rw [ha]; norm_num
    have hg_cont : Continuous (gradient f₃) := by
      rw [funext gradient_first_coord_cube]
      exact (continuous_const.mul ((EuclideanSpace.proj 0).continuous.pow 2)).smul continuous_const
    have hg0 : (∫ x, gradient f₃ x ∂μ) 0 = 3 := by
      have hp := (EuclideanSpace.proj (𝕜 := ℝ) 0).integral_comp_comm (hint hg_cont)
      simp only [EuclideanSpace.coe_proj] at hp; rw [← hp]
      exact hconst_pm (fun x ↦ gradient f₃ x 0) ((EuclideanSpace.proj 0).continuous.comp hg_cont) 3
        fun a _ ha _ ↦ by
          simp only [f₃, gradient_first_coord_cube, PiLp.smul_apply, euclid_single_apply,
            ↓reduceIte, smul_eq_mul, planarVec_apply, mul_one]
          rw [ha]; norm_num
    have hg1 : (∫ x, gradient f₃ x ∂μ) 1 = 0 := by
      have hp := (EuclideanSpace.proj (𝕜 := ℝ) 1).integral_comp_comm (hint hg_cont)
      simp only [EuclideanSpace.coe_proj] at hp; rw [← hp]
      exact hconst_pm (fun x ↦ gradient f₃ x 1) ((EuclideanSpace.proj 1).continuous.comp hg_cont) 0
        fun _ _ _ _ ↦ by simp [f₃, gradient_first_coord_cube]
    have hrhs : (S.toEuclideanLin (∫ x, gradient f₃ x ∂μ)) 0 = 3 := by
      rw [← Matrix.toEuclideanCLM_apply (𝕜 := ℝ), Matrix.toEuclideanCLM_apply_apply,
        Fin.sum_univ_two, hg0, hg1, hS00]; ring
    linarith
  · have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h
    have hfq_mean : ∫ y, fq y ∂μ = 1 :=
      hconst_pm fq contDiff_half_norm_sq.continuous 1 half_inner_planarVec_pm_one
    have hlhs : (Matrix.of fun i j ↦ ∫ x, x i * x j * (fq x - ∫ y, fq y ∂μ) ∂μ) 0 0 = 0 := by
      rw [Matrix.of_apply, hfq_mean]
      exact hconst_pm (fun x ↦ x 0 * x 0 * (fq x - 1))
        ((((EuclideanSpace.proj 0).continuous.mul (EuclideanSpace.proj 0).continuous)).mul
          (contDiff_half_norm_sq.continuous.sub continuous_const)) 0 fun a b ha hb ↦ by
          dsimp only [fq]; rw [half_inner_planarVec_pm_one a b ha hb]; ring
    have hH : (Matrix.of fun k l ↦ ∫ x, euclidHessianMatrix fq x k l ∂μ) = 1 := by
      ext k l; rw [Matrix.of_apply, show (fun x ↦ euclidHessianMatrix fq x k l) =
        fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ) k l from
          funext fun x ↦ by dsimp only [fq]; rw [euclidHessianMatrix_half_norm_sq],
        integral_const, probReal_univ, smul_eq_mul, one_mul]
    rw [hlhs, hH, Matrix.mul_one] at h00; linarith

/-- Non-Gaussian isotropic planar counterexample: `planarIsotropicRademacher` has mean `0` and
identity covariance matrix `1`, yet refutes the first-order Stein identity at `x ↦ x 0 ^ 3` and
refutes the second-order Bonnet–Price identity at `x ↦ (1 / 2) * ⟪x, x⟫`. -/
theorem planarIsotropicRademacher_counterexample :
    let μ := planarIsotropicRademacher
    let f₃ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ x 0 ^ 3
    let fq : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (1 / 2 : ℝ) * ⟪x, x⟫
    (∫ x, x ∂μ = 0) ∧ TauCeti.covMatrix μ = (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
      (∫ x, f₃ x • x ∂μ ≠ (1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin (∫ x, gradient f₃ x ∂μ)) ∧
      (Matrix.of (fun i j ↦ ∫ x, x i * x j * (fq x - ∫ y, fq y ∂μ) ∂μ) ≠
        (1 : Matrix (Fin 2) (Fin 2) ℝ) *
          (Matrix.of fun k l ↦ ∫ x, euclidHessianMatrix fq x k l ∂μ) *
          (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
  intro μ f₃ fq
  have hmean : ∫ x, x ∂μ = 0 := by
    rw [integral_planarIsotropicRademacher (g := fun x ↦ x) continuous_id]
    ext i; fin_cases i <;> simp
  have hcov : TauCeti.covMatrix μ = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j; rw [TauCeti.covMatrix_apply, covariance]
    have hm_c : ∀ r : Fin 2, ∫ x : EuclideanSpace ℝ (Fin 2), x r ∂μ = 0 := fun r ↦ by
      rw [integral_planarIsotropicRademacher (g := fun x ↦ x r) (EuclideanSpace.proj r).continuous]
      fin_cases r <;> simp
    rw [hm_c i, hm_c j]; simp only [sub_zero]
    have hc : Continuous (fun z : EuclideanSpace ℝ (Fin 2) ↦ z i * z j) :=
      ((EuclideanSpace.proj i).continuous).mul ((EuclideanSpace.proj j).continuous)
    rw [integral_planarIsotropicRademacher hc]
    fin_cases i <;> fin_cases j <;> simp <;> norm_num
  have href := pm_one_refutes_stein_and_bonnetPrice (μ := μ) (S := 1) rfl (by simp)
    (fun {E} _ {g} _ ↦ by
      dsimp only [μ]; rw [planarIsotropicRademacher_def]
      have hi : ∀ p, Integrable g (ENNReal.ofReal (1 / 4) • Measure.dirac p) :=
        fun _ ↦ (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
      exact (((hi _).add_measure (hi _)).add_measure (hi _)).add_measure (hi _))
    (fun g hg c hc ↦ by
      rw [integral_planarIsotropicRademacher hg, hc 1 1 (by norm_num) (by norm_num),
        hc 1 (-1) (by norm_num) (by norm_num), hc (-1) 1 (by norm_num) (by norm_num),
        hc (-1) (-1) (by norm_num) (by norm_num)]; simp only [smul_eq_mul]; ring)
  exact ⟨hmean, hcov, href.1, href.2⟩

/-- Non-Gaussian two-point planar counterexample: `planarDiagonalTwoPoint` has mean `0` and
covariance matrix `planarRankOneCov`, yet refutes both the first-order Stein identity at
`x ↦ x 0 ^ 3` and the second-order Bonnet–Price identity at `x ↦ (1 / 2) * ⟪x, x⟫`. -/
theorem planarDiagonalTwoPoint_counterexample :
    let μ := planarDiagonalTwoPoint
    let f₃ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ x 0 ^ 3
    let fq : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (1 / 2 : ℝ) * ⟪x, x⟫
    (∫ x, x ∂μ = 0) ∧ TauCeti.covMatrix μ = planarRankOneCov ∧
      (∫ x, f₃ x • x ∂μ ≠ planarRankOneCov.toEuclideanLin (∫ x, gradient f₃ x ∂μ)) ∧
      (Matrix.of (fun i j ↦ ∫ x, x i * x j * (fq x - ∫ y, fq y ∂μ) ∂μ) ≠
        planarRankOneCov *
          (Matrix.of fun k l ↦ ∫ x, euclidHessianMatrix fq x k l ∂μ) * planarRankOneCov) := by
  intro μ f₃ fq
  have hmean : ∫ x, x ∂μ = 0 := by
    rw [integral_planarDiagonalTwoPoint (g := fun x ↦ x) continuous_id]
    ext i; fin_cases i <;> simp
  have hcov : TauCeti.covMatrix μ = planarRankOneCov := by
    ext i j; rw [TauCeti.covMatrix_apply, covariance]
    have hm_c : ∀ r : Fin 2, ∫ x : EuclideanSpace ℝ (Fin 2), x r ∂μ = 0 := fun r ↦ by
      rw [integral_planarDiagonalTwoPoint (g := fun x ↦ x r) (EuclideanSpace.proj r).continuous]
      fin_cases r <;> simp
    rw [hm_c i, hm_c j]; simp only [sub_zero]
    have hc : Continuous (fun z : EuclideanSpace ℝ (Fin 2) ↦ z i * z j) :=
      ((EuclideanSpace.proj i).continuous).mul ((EuclideanSpace.proj j).continuous)
    rw [integral_planarDiagonalTwoPoint hc]
    fin_cases i <;> fin_cases j <;> simp <;> norm_num
  have href := pm_one_refutes_stein_and_bonnetPrice (μ := μ) (S := planarRankOneCov) rfl
    (by simp [Matrix.mul_apply])
    (fun {E} _ {g} _ ↦ by
      dsimp only [μ]; rw [planarDiagonalTwoPoint_def]
      have hi : ∀ p, Integrable g (ENNReal.ofReal (1 / 2) • Measure.dirac p) :=
        fun _ ↦ (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
      exact (hi _).add_measure (hi _))
    (fun g hg c hc ↦ by
      rw [integral_planarDiagonalTwoPoint hg, hc 1 1 (by norm_num) (by norm_num),
        hc (-1) (-1) (by norm_num) (by norm_num)]; simp only [smul_eq_mul]; ring)
  exact ⟨hmean, hcov, href.1, href.2⟩

end PlanarWitnesses

end ProbabilityTheory
