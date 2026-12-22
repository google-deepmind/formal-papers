module

public import PaperLib.Statistics.GaussianProcess.SquaredExponential
public import Mathlib.Probability.Distributions.Gamma

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Rational Quadratic Gaussian Process Covariance Kernels

This module develops the isotropic rational quadratic covariance kernel (Rasmussen and Williams,
*Gaussian Processes for Machine Learning*, MIT Press, 2006, Section 4.2) under standard Lean
axioms, establishing its Gamma scale-mixture representation over squared-exponential kernels,
infinite-dimensional strict positive definiteness, finite Gram matrix invertibility and nugget
regularization, canonical Kolmogorov Gaussian process laws, convergence to the squared-exponential
kernel as the shape parameter $\alpha \to \infty$, and parameter sharpness and planar witnesses:

1. **Kernel and Gram Matrix Definitions and Elementary Properties**:
   `ProbabilityTheory.rationalQuadKernel`, `ProbabilityTheory.rationalQuadGramMatrix`, diagonal
   evaluation, symmetry, positivity, upper bounds, and joint continuity (`@[fun_prop]`) for
   $\alpha > 0$.
2. **Gamma Scale-Mixture Representation and Strict Positive Definiteness**:
   Laplace-transform identity `ProbabilityTheory.one_add_rpow_neg_eq_integral_gammaPDFReal` and
   scale-mixture identity `ProbabilityTheory.rationalQuadKernel_eq_integral_squaredExpKernel`,
   yielding `ProbabilityTheory.posSemidef_rationalQuadKernel`,
   `ProbabilityTheory.isCovarianceKernel_rationalQuadKernel`, and infinite-dimensional strict
   positive definiteness `ProbabilityTheory.isStrictlyPosDef_rationalQuadKernel` on arbitrary real
   inner-product spaces.
3. **Finite Gram Matrices, Nugget Regularization, and Canonical Gaussian Process Law**:
   `ProbabilityTheory.posSemidef_rationalQuadGramMatrix`,
   `ProbabilityTheory.posDef_rationalQuadGramMatrix`,
   `ProbabilityTheory.det_rationalQuadGramMatrix_pos`,
   `ProbabilityTheory.isUnit_rationalQuadGramMatrix`, nugget-regularized positive definiteness
   `ProbabilityTheory.posDef_nuggetMatrix_rationalQuadGramMatrix` without site injectivity, and the
   canonical Kolmogorov Gaussian process law `ProbabilityTheory.rationalQuadProcessLaw` with exact
   Gaussianity, mean, covariance, and marginal variance formulas.
4. **Squared-Exponential Limit as $\alpha \to \infty$**:
   `ProbabilityTheory.tendsto_rationalQuadKernel_atTop` and entrywise Gram matrix convergence
   `ProbabilityTheory.tendsto_rationalQuadGramMatrix_atTop`.
5. **Parameter Sharpness and Planar Witness**:
   `ProbabilityTheory.not_isStrictlyPosDef_rationalQuadKernel_zero`,
   `ProbabilityTheory.not_isStrictlyPosDef_rationalQuadKernel_of_nonpos`,
   `ProbabilityTheory.not_isCovarianceKernel_rationalQuadKernel_neg`,
   `ProbabilityTheory.not_posSemidef_rationalQuadKernel_neg`,
   `ProbabilityTheory.not_posSemidef_rationalQuadKernel_neg_one`, and
   `ProbabilityTheory.exists_nontrivial_rationalQuadGramMatrix_witness` on
   `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

* `ProbabilityTheory.rationalQuadKernel`, `ProbabilityTheory.rationalQuadGramMatrix`: isotropic
  rational quadratic covariance kernel and associated finite Gram matrices.
* `ProbabilityTheory.one_add_rpow_neg_eq_integral_gammaPDFReal`,
  `ProbabilityTheory.rationalQuadKernel_eq_integral_squaredExpKernel`: Gamma scale-mixture
  representation of inverse power functions and of `rationalQuadKernel`.
* `ProbabilityTheory.posSemidef_rationalQuadKernel`,
  `ProbabilityTheory.isCovarianceKernel_rationalQuadKernel`,
  `ProbabilityTheory.isStrictlyPosDef_rationalQuadKernel`: positive semidefiniteness,
  covariance-kernel property, and strict positive definiteness on arbitrary real inner-product
  spaces.
* `ProbabilityTheory.posDef_rationalQuadGramMatrix`,
  `ProbabilityTheory.det_rationalQuadGramMatrix_pos`,
  `ProbabilityTheory.isUnit_rationalQuadGramMatrix`,
  `ProbabilityTheory.posDef_nuggetMatrix_rationalQuadGramMatrix`: Gram matrix positive definiteness,
  determinant positivity, invertibility, and nugget regularization.
* `ProbabilityTheory.rationalQuadProcessLaw`,
  `ProbabilityTheory.isGaussianProcess_eval_rationalQuadProcessLaw`,
  `ProbabilityTheory.integral_eval_rationalQuadProcessLaw`,
  `ProbabilityTheory.covariance_eval_rationalQuadProcessLaw`,
  `ProbabilityTheory.variance_eval_rationalQuadProcessLaw`: canonical rational quadratic Gaussian
  process law and coordinate moments.
* `ProbabilityTheory.tendsto_rationalQuadKernel_atTop`,
  `ProbabilityTheory.tendsto_rationalQuadGramMatrix_atTop`: pointwise and Gram-matrix convergence
  to `squaredExpKernel` as $\alpha \to \infty$.
* `ProbabilityTheory.not_isStrictlyPosDef_rationalQuadKernel_zero`,
  `ProbabilityTheory.not_posSemidef_rationalQuadKernel_neg`,
  `ProbabilityTheory.not_posSemidef_rationalQuadKernel_neg_one`,
  `ProbabilityTheory.exists_nontrivial_rationalQuadGramMatrix_witness`: parameter sharpness and
  nontrivial two-node planar witness.

## References

* Oren Bassik, Alexander Demin, Alexey Ovchinnikov, *Practical Algebraic Parameter Estimation
  for Noisy Data via Gaussian Process Regression*, arXiv:2609.30451 (2026) (source licensed
  under CC BY 4.0).
-/

public section

open Filter Finset Matrix MeasureTheory ProbabilityTheory Set
open scoped ComplexOrder InnerProductSpace MatrixOrder Topology

namespace ProbabilityTheory

/-! ### Kernel and Gram matrix definitions and elementary properties -/

section Defs

variable {ι V : Type*} [Norm V] [Sub V]

/-- The isotropic rational quadratic covariance kernel
$k^{\mathrm{RQ}}_{\lambda, \alpha, \beta}(x, y) =
\lambda (1 + \|x - y\|^2 / (2\alpha\beta^2))^{-\alpha}$ with signal variance $\lambda$, shape
parameter $\alpha$, and length scale $\beta$. -/
noncomputable def rationalQuadKernel (lam alpha beta : ℝ) (x y : V) : ℝ :=
  lam * (1 + ‖x - y‖ ^ 2 / (2 * alpha * beta ^ 2)) ^ (-alpha)

/-- Functional unfolding equation for `ProbabilityTheory.rationalQuadKernel`. -/
theorem rationalQuadKernel_def (lam alpha beta : ℝ) :
    rationalQuadKernel (V := V) lam alpha beta =
      fun x y ↦ lam * (1 + ‖x - y‖ ^ 2 / (2 * alpha * beta ^ 2)) ^ (-alpha) := by rfl

/-- Pointwise evaluation formula for `ProbabilityTheory.rationalQuadKernel`. -/
@[grind =]
theorem rationalQuadKernel_apply (lam alpha beta : ℝ) (x y : V) :
    rationalQuadKernel lam alpha beta x y =
      lam * (1 + ‖x - y‖ ^ 2 / (2 * alpha * beta ^ 2)) ^ (-alpha) := by rfl

private theorem one_le_rationalQuadBase {alpha : ℝ} (halpha : 0 < alpha) (beta : ℝ) (x y : V) :
    1 ≤ 1 + ‖x - y‖ ^ 2 / (2 * alpha * beta ^ 2) := by
  have hnonneg : 0 ≤ ‖x - y‖ ^ 2 / (2 * alpha * beta ^ 2) :=
    div_nonneg (sq_nonneg _) (by positivity)
  linarith

/-- At zero signal amplitude $\lambda = 0$, `rationalQuadKernel` vanishes identically. -/
@[simp, grind =]
theorem rationalQuadKernel_zero_left (alpha beta : ℝ) (x y : V) :
    rationalQuadKernel 0 alpha beta x y = 0 := by
  simp [rationalQuadKernel_apply]

/-- At degenerate zero length scale $\beta = 0$ (under $0 / 0 = 0$), `rationalQuadKernel` reduces
to the constant $\lambda$. -/
@[simp, grind =]
theorem rationalQuadKernel_zero_right (lam alpha : ℝ) (x y : V) :
    rationalQuadKernel lam alpha 0 x y = lam := by
  simp [rationalQuadKernel_apply]

/-- When $\lambda \ge 0$ and $\alpha > 0$, `rationalQuadKernel lam alpha beta x y` is
nonnegative. -/
theorem rationalQuadKernel_nonneg {lam alpha : ℝ} (hlam : 0 ≤ lam) (halpha : 0 < alpha) (beta : ℝ)
    (x y : V) : 0 ≤ rationalQuadKernel lam alpha beta x y := by
  rw [rationalQuadKernel_apply]
  have hb : 0 < 1 + ‖x - y‖ ^ 2 / (2 * alpha * beta ^ 2) :=
    lt_of_lt_of_le zero_lt_one (one_le_rationalQuadBase halpha beta x y)
  exact mul_nonneg hlam (Real.rpow_pos_of_pos hb _).le

/-- When $\lambda > 0$ and $\alpha > 0$, `rationalQuadKernel lam alpha beta x y` is strictly
positive. -/
theorem rationalQuadKernel_pos {lam alpha : ℝ} (hlam : 0 < lam) (halpha : 0 < alpha) (beta : ℝ)
    (x y : V) : 0 < rationalQuadKernel lam alpha beta x y := by
  rw [rationalQuadKernel_apply]
  have hb : 0 < 1 + ‖x - y‖ ^ 2 / (2 * alpha * beta ^ 2) :=
    lt_of_lt_of_le zero_lt_one (one_le_rationalQuadBase halpha beta x y)
  exact mul_pos hlam (Real.rpow_pos_of_pos hb _)

/-- When $\lambda \ge 0$ and $\alpha > 0$, `rationalQuadKernel lam alpha beta x y` never exceeds
$\lambda$. -/
theorem rationalQuadKernel_le {lam alpha : ℝ} (hlam : 0 ≤ lam) (halpha : 0 < alpha) (beta : ℝ)
    (x y : V) : rationalQuadKernel lam alpha beta x y ≤ lam := by
  rw [rationalQuadKernel_apply]
  have hrpow : (1 + ‖x - y‖ ^ 2 / (2 * alpha * beta ^ 2)) ^ (-alpha) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (one_le_rationalQuadBase halpha beta x y)
      (neg_nonpos.mpr halpha.le)
  exact mul_le_of_le_one_right hlam hrpow

/-- Finite Gram matrix $(k^{\mathrm{RQ}}_{\lambda, \alpha, \beta}(x_i, x_j))_{i, j \in \iota}$ of
`rationalQuadKernel` at evaluation sites `xs : ι → V`. -/
noncomputable def rationalQuadGramMatrix (lam alpha beta : ℝ) (xs : ι → V) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ rationalQuadKernel lam alpha beta (xs i) (xs j)

/-- Unfolding equation for `ProbabilityTheory.rationalQuadGramMatrix`. -/
theorem rationalQuadGramMatrix_def (lam alpha beta : ℝ) (xs : ι → V) :
    rationalQuadGramMatrix lam alpha beta xs =
      Matrix.of fun i j ↦ rationalQuadKernel lam alpha beta (xs i) (xs j) := by rfl

/-- Entrywise evaluation of `ProbabilityTheory.rationalQuadGramMatrix`. -/
@[simp, grind =]
theorem rationalQuadGramMatrix_apply (lam alpha beta : ℝ) (xs : ι → V) (i j : ι) :
    rationalQuadGramMatrix lam alpha beta xs i j =
      rationalQuadKernel lam alpha beta (xs i) (xs j) := by rfl

end Defs

end ProbabilityTheory

section Continuity

/-- Composition continuity rule for `ProbabilityTheory.rationalQuadKernel` when $\alpha > 0$. -/
@[fun_prop]
theorem Continuous.rationalQuadKernel {α V : Type*} [TopologicalSpace α]
    [SeminormedAddCommGroup V] {f g : α → V} (hf : Continuous f) (hg : Continuous g) (lam : ℝ)
    {alpha : ℝ} (halpha : 0 < alpha) (beta : ℝ) :
    Continuous fun a ↦ ProbabilityTheory.rationalQuadKernel lam alpha beta (f a) (g a) := by
  simp only [ProbabilityTheory.rationalQuadKernel_apply]
  have hbase : Continuous fun a ↦ 1 + ‖f a - g a‖ ^ 2 / (2 * alpha * beta ^ 2) :=
    continuous_const.add (((hf.sub hg).norm.pow 2).div_const _)
  have hne : ∀ a, 1 + ‖f a - g a‖ ^ 2 / (2 * alpha * beta ^ 2) ≠ 0 ∨ 0 < -alpha := fun a ↦ by
    left
    have hnonneg : 0 ≤ ‖f a - g a‖ ^ 2 / (2 * alpha * beta ^ 2) :=
      div_nonneg (sq_nonneg _) (by positivity)
    linarith
  exact continuous_const.mul (hbase.rpow continuous_const hne)

end Continuity

namespace ProbabilityTheory

open PaperLib.ProbabilityTheory

section Seminormed

variable {ι V : Type*} [SeminormedAddCommGroup V]

/-- Diagonal evaluation of `rationalQuadKernel`:
$k^{\mathrm{RQ}}_{\lambda, \alpha, \beta}(x, x) = \lambda$. -/
@[simp, grind =]
theorem rationalQuadKernel_self (lam alpha beta : ℝ) (x : V) :
    rationalQuadKernel lam alpha beta x x = lam := by
  simp [rationalQuadKernel_apply]

/-- Symmetry of `rationalQuadKernel`:
$k^{\mathrm{RQ}}_{\lambda, \alpha, \beta}(x, y) =
k^{\mathrm{RQ}}_{\lambda, \alpha, \beta}(y, x)$. -/
theorem rationalQuadKernel_comm (lam alpha beta : ℝ) (x y : V) :
    rationalQuadKernel lam alpha beta x y = rationalQuadKernel lam alpha beta y x := by
  simp only [rationalQuadKernel_apply, norm_sub_rev]

/-- Joint continuity of `Function.uncurry (rationalQuadKernel lam alpha beta)` on $V \times V$
when $\alpha > 0$. -/
@[fun_prop]
theorem continuous_rationalQuadKernel_uncurry (lam : ℝ) {alpha : ℝ} (halpha : 0 < alpha)
    (beta : ℝ) : Continuous (Function.uncurry (rationalQuadKernel (V := V) lam alpha beta)) :=
  continuous_fst.rationalQuadKernel continuous_snd lam halpha beta

/-- Continuity of `rationalQuadKernel lam alpha beta` in its first argument when $\alpha > 0$. -/
theorem continuous_rationalQuadKernel_left (lam : ℝ) {alpha : ℝ} (halpha : 0 < alpha) (beta : ℝ)
    (y : V) : Continuous fun x : V ↦ rationalQuadKernel lam alpha beta x y :=
  continuous_id.rationalQuadKernel continuous_const lam halpha beta

/-- Continuity of `rationalQuadKernel lam alpha beta` in its second argument when $\alpha > 0$. -/
theorem continuous_rationalQuadKernel_right (lam : ℝ) {alpha : ℝ} (halpha : 0 < alpha) (beta : ℝ)
    (x : V) : Continuous (rationalQuadKernel lam alpha beta x) :=
  continuous_const.rationalQuadKernel continuous_id lam halpha beta

/-- Diagonal entries of `rationalQuadGramMatrix` equal $\lambda$. -/
@[grind =]
theorem rationalQuadGramMatrix_diag (lam alpha beta : ℝ) (xs : ι → V) (i : ι) :
    rationalQuadGramMatrix lam alpha beta xs i i = lam := by
  simp

/-- `rationalQuadGramMatrix lam alpha beta xs` is symmetric for every node family `xs`. -/
theorem isSymm_rationalQuadGramMatrix (lam alpha beta : ℝ) (xs : ι → V) :
    (rationalQuadGramMatrix lam alpha beta xs).IsSymm :=
  Matrix.IsSymm.ext fun i j ↦ rationalQuadKernel_comm lam alpha beta (xs j) (xs i)

/-- `rationalQuadGramMatrix lam alpha beta xs` is Hermitian over $\mathbb{R}$. -/
theorem isHermitian_rationalQuadGramMatrix (lam alpha beta : ℝ) (xs : ι → V) :
    (rationalQuadGramMatrix lam alpha beta xs).IsHermitian :=
  Matrix.IsHermitian.ext fun i j ↦ by
    simpa using rationalQuadKernel_comm lam alpha beta (xs j) (xs i)

end Seminormed

/-! ### Gamma scale-mixture representation and strict positive definiteness -/

section GammaMixture

private theorem gammaPDFReal_eq_ite (a r x : ℝ) :
    gammaPDFReal a r x =
      if 0 ≤ x then r ^ a / Real.Gamma a * x ^ (a - 1) * Real.exp (-(r * x)) else 0 := rfl

private theorem gammaPDF_eq_ofReal (a r x : ℝ) :
    gammaPDF a r x = ENNReal.ofReal (gammaPDFReal a r x) := rfl

private theorem integral_gammaPDFReal_eq_one {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    ∫ τ : ℝ, gammaPDFReal a r τ = 1 := by
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall (gammaPDFReal_nonneg ha hr))
    (measurable_gammaPDFReal a r).aestronglyMeasurable]
  simp_rw [← gammaPDF_eq_ofReal, lintegral_gammaPDF_eq_one ha hr, ENNReal.toReal_one]

private theorem integrable_gammaPDFReal {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    Integrable (gammaPDFReal a r) := by
  refine ⟨(measurable_gammaPDFReal a r).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall (gammaPDFReal_nonneg ha hr))]
  simp_rw [← gammaPDF_eq_ofReal, lintegral_gammaPDF_eq_one ha hr]
  exact ENNReal.one_lt_top

private theorem gammaPDFReal_one_mul_exp_neg {alpha c : ℝ} (hc : 0 ≤ c) (τ : ℝ) :
    gammaPDFReal alpha 1 τ * Real.exp (-(c * τ)) =
      (1 + c) ^ (-alpha) * gammaPDFReal alpha (1 + c) τ := by
  have hc1 : 0 < 1 + c := by linarith
  simp only [gammaPDFReal_eq_ite]
  split_ifs with hτ
  · have hrpow : (1 + c) ^ (-alpha) * (1 + c) ^ alpha = 1 := by
      rw [← Real.rpow_add hc1, neg_add_cancel, Real.rpow_zero]
    rw [Real.one_rpow]
    calc
      1 / Real.Gamma alpha * τ ^ (alpha - 1) * Real.exp (-(1 * τ)) * Real.exp (-(c * τ))
          = 1 / Real.Gamma alpha * τ ^ (alpha - 1) *
              (Real.exp (-(1 * τ)) * Real.exp (-(c * τ))) := by ring
      _ = 1 / Real.Gamma alpha * τ ^ (alpha - 1) * Real.exp (-((1 + c) * τ)) := by
          rw [← Real.exp_add]
          congr 2
          ring
      _ = ((1 + c) ^ (-alpha) * (1 + c) ^ alpha) / Real.Gamma alpha * τ ^ (alpha - 1) *
            Real.exp (-((1 + c) * τ)) := by rw [hrpow]
      _ = (1 + c) ^ (-alpha) *
            ((1 + c) ^ alpha / Real.Gamma alpha * τ ^ (alpha - 1) *
              Real.exp (-((1 + c) * τ))) := by ring
  · simp

/-- **Gamma Laplace-transform / scale-mixture identity.** For $\alpha > 0$ and $c \ge 0$,
$(1 + c)^{-\alpha} = \int_{\mathbb{R}} p_{\mathrm{Gamma}(\alpha, 1)}(\tau)\, e^{-c\tau}\, d\tau$.
-/
theorem one_add_rpow_neg_eq_integral_gammaPDFReal {alpha c : ℝ} (halpha : 0 < alpha) (hc : 0 ≤ c) :
    (1 + c) ^ (-alpha) = ∫ τ : ℝ, gammaPDFReal alpha 1 τ * Real.exp (-(c * τ)) := by
  have hc1 : 0 < 1 + c := by linarith
  simp_rw [gammaPDFReal_one_mul_exp_neg hc]
  rw [integral_const_mul, integral_gammaPDFReal_eq_one halpha hc1, mul_one]

private theorem gammaPDFReal_mul_squaredExpKernel_eq {V : Type*} [Norm V] [Sub V] (lam : ℝ)
    {alpha : ℝ} (halpha : 0 < alpha) (beta : ℝ) (x y : V) (τ : ℝ) :
    gammaPDFReal alpha 1 τ * squaredExpKernel lam (beta * Real.sqrt (alpha / τ)) x y =
      lam * ((1 + ‖x - y‖ ^ 2 / (2 * alpha * beta ^ 2)) ^ (-alpha) *
        gammaPDFReal alpha (1 + ‖x - y‖ ^ 2 / (2 * alpha * beta ^ 2)) τ) := by
  let c : ℝ := ‖x - y‖ ^ 2 / (2 * alpha * beta ^ 2)
  have hc : 0 ≤ c := div_nonneg (sq_nonneg _) (by positivity)
  rw [← gammaPDFReal_one_mul_exp_neg hc τ]
  rcases lt_trichotomy τ 0 with hτ | rfl | hτ
  · have h0 : gammaPDFReal alpha 1 τ = 0 := by
      rw [gammaPDFReal_eq_ite, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hτ)]
    simp [h0]
  · simp [c]
    ring
  · rcases eq_or_ne beta 0 with rfl | hbeta
    · simp [c]
      ring
    · have hdiv : 0 < alpha / τ := div_pos halpha hτ
      have hsq : (beta * Real.sqrt (alpha / τ)) ^ 2 = beta ^ 2 * (alpha / τ) := by
        rw [mul_pow, Real.sq_sqrt hdiv.le]
      have hexp : -‖x - y‖ ^ 2 / (2 * (beta * Real.sqrt (alpha / τ)) ^ 2) = -(c * τ) := by
        rw [hsq]
        have halpha_ne : alpha ≠ 0 := halpha.ne'
        have hτ_ne : τ ≠ 0 := hτ.ne'
        dsimp only [c]
        field_simp
      rw [squaredExpKernel_apply, hexp]
      ring

private theorem integrable_gammaPDFReal_mul_squaredExpKernel {V : Type*} [Norm V] [Sub V]
    (lam : ℝ) {alpha : ℝ} (halpha : 0 < alpha) (beta : ℝ) (x y : V) :
    Integrable fun τ : ℝ ↦
      gammaPDFReal alpha 1 τ * squaredExpKernel lam (beta * Real.sqrt (alpha / τ)) x y := by
  have hc1 : 0 < 1 + ‖x - y‖ ^ 2 / (2 * alpha * beta ^ 2) := by
    have hnonneg : 0 ≤ ‖x - y‖ ^ 2 / (2 * alpha * beta ^ 2) :=
      div_nonneg (sq_nonneg _) (by positivity)
    linarith
  have heq : (fun τ : ℝ ↦
      gammaPDFReal alpha 1 τ * squaredExpKernel lam (beta * Real.sqrt (alpha / τ)) x y) =
      fun τ : ℝ ↦ (lam * (1 + ‖x - y‖ ^ 2 / (2 * alpha * beta ^ 2)) ^ (-alpha)) *
        gammaPDFReal alpha (1 + ‖x - y‖ ^ 2 / (2 * alpha * beta ^ 2)) τ := by
    ext τ
    rw [gammaPDFReal_mul_squaredExpKernel_eq lam halpha beta x y τ]
    ring
  rw [heq]
  exact (integrable_gammaPDFReal halpha hc1).const_mul _

/-- **Scale-mixture representation of the rational quadratic kernel.** For $\alpha > 0$ and all
$\lambda, \beta \in \mathbb{R}$, `rationalQuadKernel lam alpha beta x y` equals the Gamma$(α, 1)$
scale mixture of `squaredExpKernel lam (beta * √(alpha / τ)) x y`. -/
theorem rationalQuadKernel_eq_integral_squaredExpKernel {V : Type*} [Norm V] [Sub V] (lam : ℝ)
    {alpha : ℝ} (halpha : 0 < alpha) (beta : ℝ) (x y : V) :
    rationalQuadKernel lam alpha beta x y =
      ∫ τ : ℝ, gammaPDFReal alpha 1 τ *
        squaredExpKernel lam (beta * Real.sqrt (alpha / τ)) x y := by
  have hc1 : 0 < 1 + ‖x - y‖ ^ 2 / (2 * alpha * beta ^ 2) := by
    have hnonneg : 0 ≤ ‖x - y‖ ^ 2 / (2 * alpha * beta ^ 2) :=
      div_nonneg (sq_nonneg _) (by positivity)
    linarith
  simp_rw [gammaPDFReal_mul_squaredExpKernel_eq lam halpha beta x y, ← mul_assoc]
  rw [integral_const_mul, integral_gammaPDFReal_eq_one halpha hc1, mul_one,
    rationalQuadKernel_apply]

end GammaMixture

section StrictPosDef

private theorem quadForm_rationalQuad_eq_integral {ι V : Type*} [Fintype ι] [Norm V] [Sub V]
    (lam : ℝ) {alpha : ℝ} (halpha : 0 < alpha) (beta : ℝ) (x : ι → V) (c : ι → ℝ) :
    star c ⬝ᵥ (Matrix.of fun i j : ι ↦ rationalQuadKernel lam alpha beta (x i) (x j)).mulVec c =
      ∫ τ : ℝ, gammaPDFReal alpha 1 τ *
        (star c ⬝ᵥ (Matrix.of fun i j : ι ↦
          squaredExpKernel lam (beta * Real.sqrt (alpha / τ)) (x i) (x j)).mulVec c) := by
  have hint (i j : ι) : Integrable fun τ : ℝ ↦ c i * c j *
      (gammaPDFReal alpha 1 τ * squaredExpKernel lam (beta * Real.sqrt (alpha / τ)) (x i) (x j)) :=
    (integrable_gammaPDFReal_mul_squaredExpKernel lam halpha beta (x i) (x j)).const_mul _
  have hpoint (τ : ℝ) :
      gammaPDFReal alpha 1 τ *
        (star c ⬝ᵥ (Matrix.of fun i j : ι ↦
          squaredExpKernel lam (beta * Real.sqrt (alpha / τ)) (x i) (x j)).mulVec c) =
        ∑ i : ι, ∑ j : ι, c i * c j *
          (gammaPDFReal alpha 1 τ *
            squaredExpKernel lam (beta * Real.sqrt (alpha / τ)) (x i) (x j)) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply, star_trivial,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  simp_rw [hpoint, integral_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ hint i j]
  simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply, star_trivial,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun j _ ↦ hint i j]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_const_mul, ← rationalQuadKernel_eq_integral_squaredExpKernel lam halpha beta]
  ring

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private theorem quadForm_integrand_nonneg {ι : Type*} [Fintype ι] {lam alpha beta : ℝ}
    (hlam : 0 ≤ lam) (halpha : 0 < alpha) (hbeta : beta ≠ 0) (x : ι → V) (c : ι → ℝ) (τ : ℝ) :
    0 ≤ gammaPDFReal alpha 1 τ *
      (star c ⬝ᵥ (Matrix.of fun i j : ι ↦
        squaredExpKernel lam (beta * Real.sqrt (alpha / τ)) (x i) (x j)).mulVec c) := by
  rcases lt_trichotomy τ 0 with hτ | rfl | hτ
  · have h0 : gammaPDFReal alpha 1 τ = 0 := by
      rw [gammaPDFReal_eq_ite, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hτ)]
    simp [h0]
  · have hquad : star c ⬝ᵥ (Matrix.of fun i j : ι ↦
        squaredExpKernel lam (beta * Real.sqrt (alpha / 0)) (x i) (x j)).mulVec c =
        lam * (∑ i : ι, c i) ^ 2 := by
      simp only [div_zero, Real.sqrt_zero, mul_zero, squaredExpKernel_zero_right, dotProduct,
        Matrix.mulVec, Matrix.of_apply, Pi.star_apply, star_trivial, sq, Finset.sum_mul,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hquad]
    exact mul_nonneg (gammaPDFReal_nonneg halpha zero_lt_one 0) (mul_nonneg hlam (sq_nonneg _))
  · have hscale : beta * Real.sqrt (alpha / τ) ≠ 0 :=
      mul_ne_zero hbeta (Real.sqrt_pos.mpr (div_pos halpha hτ)).ne'
    have hpsd : (Matrix.of fun i j : ι ↦
        squaredExpKernel lam (beta * Real.sqrt (alpha / τ)) (x i) (x j)).PosSemidef :=
      (posSemidef_squaredExpKernel hlam hscale).submatrix x
    exact mul_nonneg (gammaPDFReal_nonneg halpha zero_lt_one τ) (hpsd.dotProduct_mulVec_nonneg c)

/-- On any real inner-product space `V`, `rationalQuadKernel lam alpha beta` is a covariance kernel
whenever $\lambda \ge 0$, $\alpha > 0$, and $\beta \ne 0$. -/
theorem isCovarianceKernel_rationalQuadKernel {lam alpha beta : ℝ} (hlam : 0 ≤ lam)
    (halpha : 0 < alpha) (hbeta : beta ≠ 0) :
    IsCovarianceKernel (rationalQuadKernel lam alpha beta : V → V → ℝ) := by
  intro I
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    ⟨isHermitian_rationalQuadGramMatrix lam alpha beta (Subtype.val : I → V), fun c ↦ ?_⟩
  rw [quadForm_rationalQuad_eq_integral lam halpha beta (Subtype.val : I → V) c]
  exact integral_nonneg (quadForm_integrand_nonneg hlam halpha hbeta (Subtype.val : I → V) c)

/-- On any real inner-product space `V`, `rationalQuadKernel lam alpha beta` is positive
semidefinite whenever $\lambda \ge 0$, $\alpha > 0$, and $\beta \ne 0$. -/
theorem posSemidef_rationalQuadKernel {lam alpha beta : ℝ} (hlam : 0 ≤ lam) (halpha : 0 < alpha)
    (hbeta : beta ≠ 0) : Matrix.PosSemidef (rationalQuadKernel lam alpha beta : V → V → ℝ) :=
  IsCovarianceKernel.posSemidef (isCovarianceKernel_rationalQuadKernel hlam halpha hbeta)

/-- **Infinite-dimensional strict positive definiteness of the rational quadratic kernel.**
On any (possibly infinite-dimensional) real inner-product space `V`, if $\lambda > 0$,
$\alpha > 0$, and $\beta \ne 0$, then `rationalQuadKernel lam alpha beta` is strictly positive
definite on `V`. -/
theorem isStrictlyPosDef_rationalQuadKernel {lam alpha beta : ℝ} (hlam : 0 < lam)
    (halpha : 0 < alpha) (hbeta : beta ≠ 0) :
    Matrix.IsStrictlyPosDef (rationalQuadKernel lam alpha beta : V → V → ℝ) := by
  refine Matrix.isStrictlyPosDef_iff.mpr
    ⟨(posSemidef_rationalQuadKernel hlam.le halpha hbeta).isHermitian, fun n x hx ↦ ?_⟩
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr
    ⟨isHermitian_rationalQuadGramMatrix lam alpha beta x, fun c hc ↦ ?_⟩
  rw [quadForm_rationalQuad_eq_integral lam halpha beta x c]
  let g : ℝ → ℝ := fun τ ↦ gammaPDFReal alpha 1 τ *
    (star c ⬝ᵥ (Matrix.of fun i j : Fin n ↦
      squaredExpKernel lam (beta * Real.sqrt (alpha / τ)) (x i) (x j)).mulVec c)
  have hg_eq : g = fun τ : ℝ ↦ ∑ i : Fin n, ∑ j : Fin n, c i * c j *
      (gammaPDFReal alpha 1 τ *
        squaredExpKernel lam (beta * Real.sqrt (alpha / τ)) (x i) (x j)) := by
    ext τ
    simp only [g, dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply, star_trivial,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hg_int : Integrable g := by
    rw [hg_eq]
    exact integrable_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦
        (integrable_gammaPDFReal_mul_squaredExpKernel lam halpha beta (x i) (x j)).const_mul _
  have hg_nonneg : ∀ τ : ℝ, 0 ≤ g τ :=
    quadForm_integrand_nonneg hlam.le halpha hbeta x c
  have hg1_pos : 0 < g 1 := by
    have hscale1 : beta * Real.sqrt (alpha / 1) ≠ 0 :=
      mul_ne_zero hbeta (Real.sqrt_pos.mpr (div_pos halpha zero_lt_one)).ne'
    have hpd1 : (Matrix.of fun i j : Fin n ↦
        squaredExpKernel lam (beta * Real.sqrt (alpha / 1)) (x i) (x j)).PosDef :=
      (Matrix.isStrictlyPosDef_iff.mp (isStrictlyPosDef_squaredExpKernel hlam hscale1)).2 n x hx
    exact mul_pos (gammaPDFReal_pos halpha zero_lt_one zero_lt_one)
      (hpd1.dotProduct_mulVec_pos hc)
  have hg_cont : ContinuousAt g 1 := by
    let C : Fin n → Fin n → ℝ := fun i j ↦ ‖x i - x j‖ ^ 2 / (2 * alpha * beta ^ 2)
    let G : ℝ → ℝ := fun τ ↦ ∑ i : Fin n, ∑ j : Fin n, c i * c j *
      (lam * ((1 + C i j) ^ (-alpha) * ((1 + C i j) ^ alpha / Real.Gamma alpha *
        (max τ (1 / 2)) ^ (alpha - 1) * Real.exp (-((1 + C i j) * τ)))))
    have hG_cont : Continuous G := by
      refine continuous_finsetSum Finset.univ fun i _ ↦
        continuous_finsetSum Finset.univ fun j _ ↦ ?_
      refine continuous_const.mul (continuous_const.mul (continuous_const.mul ?_))
      refine (continuous_const.mul ?_).mul ?_
      · refine (continuous_id'.max continuous_const).rpow continuous_const fun τ ↦ Or.inl ?_
        have hle : (1 / 2 : ℝ) ≤ max τ (1 / 2) := le_max_right _ _
        linarith
      · exact Real.continuous_exp.comp (continuous_const.mul continuous_id').neg
    refine hG_cont.continuousAt.congr ?_
    filter_upwards [Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)] with τ hτ
    have hτ_pos : (1 / 2 : ℝ) < τ := hτ
    have hτ0 : 0 ≤ τ := by linarith
    have hmax : max τ (1 / 2) = τ := max_eq_left hτ_pos.le
    rw [hg_eq]
    dsimp only [G, C]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [gammaPDFReal_mul_squaredExpKernel_eq lam halpha beta (x i) (x j) τ]
    simp only [hmax, gammaPDFReal_eq_ite, ite_eq_left_iff.mpr fun h ↦ absurd hτ0 h]
  rw [integral_pos_iff_support_of_nonneg_ae (Filter.Eventually.of_forall hg_nonneg) hg_int]
  obtain ⟨W, hW_sub, hW_open, h1W⟩ := mem_nhds_iff.mp (hg_cont.eventually_ne hg1_pos.ne')
  exact lt_of_lt_of_le (pos_iff_ne_zero.mpr (hW_open.measure_ne_zero volume ⟨1, h1W⟩))
    (measure_mono hW_sub)

end StrictPosDef

/-! ### Finite Gram matrices, nugget regularization, and canonical Gaussian process law -/

section GramMatrices

variable {ι V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private theorem posDef_submatrix_of_isStrictlyPosDef {X : Type*} {K : X → X → ℝ}
    (hK : Matrix.IsStrictlyPosDef K) {xs : ι → X} (hxs : Function.Injective xs) :
    (Matrix.of fun i j : ι ↦ K (xs i) (xs j)).PosDef := by
  classical
  refine ⟨hK.isHermitian.submatrix xs, fun c hc ↦ ?_⟩
  let S : Finset ι := c.support
  have hS_pos : (Matrix.of fun i j : S ↦ K (xs i.val) (xs j.val)).PosDef :=
    hK.posDef_submatrix (hxs.comp Subtype.coe_injective)
  let d : S → ℝ := fun i ↦ c i.val
  have hd : d ≠ 0 := by
    obtain ⟨i₀, hi₀⟩ := Finsupp.support_nonempty_iff.mpr hc
    exact fun h ↦ (Finsupp.mem_support_iff.mp hi₀) (congrFun h ⟨i₀, hi₀⟩)
  have hdot := hS_pos.dotProduct_mulVec_pos hd
  refine hdot.trans_eq ?_
  simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply, Finset.mul_sum, d,
    Finsupp.sum]
  rw [Finset.sum_coe_sort S (fun a ↦ ∑ j : S, star (c a) * (K (xs a) (xs j.val) * c j.val))]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_coe_sort S (fun b ↦ star (c a) * (K (xs a) (xs b) * c b))]
  exact Finset.sum_congr rfl fun b _ ↦ (mul_assoc _ _ _).symm

/-- For any family `xs : ι → V` with $\lambda \ge 0$, $\alpha > 0$, and $\beta \ne 0$,
`rationalQuadGramMatrix lam alpha beta xs` is positive semidefinite. -/
theorem posSemidef_rationalQuadGramMatrix (xs : ι → V) {lam alpha beta : ℝ} (hlam : 0 ≤ lam)
    (halpha : 0 < alpha) (hbeta : beta ≠ 0) :
    (rationalQuadGramMatrix lam alpha beta xs).PosSemidef :=
  (posSemidef_rationalQuadKernel hlam halpha hbeta).submatrix xs

/-- For any injective family `xs : ι → V` of pairwise distinct points in an arbitrary real
inner-product space `V`, if $\lambda > 0$, $\alpha > 0$, and $\beta \ne 0$, then
`rationalQuadGramMatrix lam alpha beta xs` is positive definite. -/
theorem posDef_rationalQuadGramMatrix {xs : ι → V} {lam alpha beta : ℝ}
    (hxs : Function.Injective xs) (hlam : 0 < lam) (halpha : 0 < alpha) (hbeta : beta ≠ 0) :
    (rationalQuadGramMatrix lam alpha beta xs).PosDef :=
  posDef_submatrix_of_isStrictlyPosDef (isStrictlyPosDef_rationalQuadKernel hlam halpha hbeta) hxs

/-- Every finite Gram matrix of `rationalQuadKernel` at pairwise distinct sites has strictly
positive determinant when $\lambda > 0$, $\alpha > 0$, and $\beta \ne 0$. -/
theorem det_rationalQuadGramMatrix_pos [Fintype ι] [DecidableEq ι] {xs : ι → V}
    {lam alpha beta : ℝ} (hxs : Function.Injective xs) (hlam : 0 < lam) (halpha : 0 < alpha)
    (hbeta : beta ≠ 0) : 0 < (rationalQuadGramMatrix lam alpha beta xs).det :=
  (isStrictlyPosDef_rationalQuadKernel hlam halpha hbeta).det_submatrix_pos hxs

/-- Every finite Gram matrix of `rationalQuadKernel` at pairwise distinct sites is invertible when
$\lambda > 0$, $\alpha > 0$, and $\beta \ne 0$. -/
theorem isUnit_rationalQuadGramMatrix [Fintype ι] [DecidableEq ι] {xs : ι → V}
    {lam alpha beta : ℝ} (hxs : Function.Injective xs) (hlam : 0 < lam) (halpha : 0 < alpha)
    (hbeta : beta ≠ 0) : IsUnit (rationalQuadGramMatrix lam alpha beta xs) :=
  (posDef_rationalQuadGramMatrix hxs hlam halpha hbeta).isUnit

/-- **Nugget-regularized Gram positive definiteness without site injectivity.** For any node family
`xs : ι → V` (allowing repeated sites), $\lambda \ge 0$, $\alpha > 0$, $\beta \ne 0$, and noise
scale $\sigma \ne 0$, `nuggetMatrix (rationalQuadGramMatrix lam alpha beta xs) (sigma ^ 2)` is
positive definite. -/
theorem posDef_nuggetMatrix_rationalQuadGramMatrix [DecidableEq ι] (xs : ι → V)
    {lam alpha beta sigma : ℝ} (hlam : 0 ≤ lam) (halpha : 0 < alpha) (hbeta : beta ≠ 0)
    (hsigma : sigma ≠ 0) :
    (nuggetMatrix (rationalQuadGramMatrix lam alpha beta xs) (sigma ^ 2)).PosDef :=
  posDef_nuggetMatrix_of_posSemidef (posSemidef_rationalQuadGramMatrix xs hlam halpha hbeta)
    (sq_pos_of_ne_zero hsigma)

/-- Every finite nugget-regularized rational quadratic Gram matrix is invertible for
$\lambda \ge 0$, $\alpha > 0$, $\beta \ne 0$, and $\sigma \ne 0$, without requiring injective
design sites. -/
theorem isUnit_nuggetMatrix_rationalQuadGramMatrix [Fintype ι] [DecidableEq ι] (xs : ι → V)
    {lam alpha beta sigma : ℝ} (hlam : 0 ≤ lam) (halpha : 0 < alpha) (hbeta : beta ≠ 0)
    (hsigma : sigma ≠ 0) :
    IsUnit (nuggetMatrix (rationalQuadGramMatrix lam alpha beta xs) (sigma ^ 2)) :=
  (posDef_nuggetMatrix_rationalQuadGramMatrix xs hlam halpha hbeta hsigma).isUnit

/-- Every finite nugget-regularized rational quadratic Gram matrix has strictly positive
determinant for $\lambda \ge 0$, $\alpha > 0$, $\beta \ne 0$, and $\sigma \ne 0$, without requiring
injective design sites. -/
theorem det_nuggetMatrix_rationalQuadGramMatrix_pos [Fintype ι] [DecidableEq ι] (xs : ι → V)
    {lam alpha beta sigma : ℝ} (hlam : 0 ≤ lam) (halpha : 0 < alpha) (hbeta : beta ≠ 0)
    (hsigma : sigma ≠ 0) :
    0 < (nuggetMatrix (rationalQuadGramMatrix lam alpha beta xs) (sigma ^ 2)).det := by
  have hpos := posDef_nuggetMatrix_rationalQuadGramMatrix xs hlam halpha hbeta hsigma
  rw [hpos.isHermitian.det_eq_prod_eigenvalues]
  exact Finset.prod_pos fun i _ ↦ hpos.eigenvalues_pos i

end GramMatrices

section CanonicalGaussianProcess

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- **Canonical rational quadratic Gaussian process law** on `V → ℝ` with mean function `m : V → ℝ`
and covariance kernel `rationalQuadKernel lam alpha beta` ($\lambda \ge 0$, $\alpha > 0$,
$\beta \ne 0$). -/
noncomputable def rationalQuadProcessLaw (m : V → ℝ) (lam alpha beta : ℝ) (hlam : 0 ≤ lam)
    (halpha : 0 < alpha) (hbeta : beta ≠ 0) : Measure (V → ℝ) :=
  gaussianProcessLaw m (rationalQuadKernel lam alpha beta)
    (isCovarianceKernel_rationalQuadKernel hlam halpha hbeta)

/-- Explicit `gaussianProcessLaw` representation of `ProbabilityTheory.rationalQuadProcessLaw`. -/
theorem rationalQuadProcessLaw_def (m : V → ℝ) (lam alpha beta : ℝ) (hlam : 0 ≤ lam)
    (halpha : 0 < alpha) (hbeta : beta ≠ 0) :
    rationalQuadProcessLaw m lam alpha beta hlam halpha hbeta =
      gaussianProcessLaw m (rationalQuadKernel lam alpha beta)
        (isCovarianceKernel_rationalQuadKernel hlam halpha hbeta) := by rfl

/-- `rationalQuadProcessLaw m lam alpha beta hlam halpha hbeta` is a probability measure on
`V → ℝ`. -/
instance instIsProbabilityMeasureRationalQuadProcessLaw (m : V → ℝ) (lam alpha beta : ℝ)
    (hlam : 0 ≤ lam) (halpha : 0 < alpha) (hbeta : beta ≠ 0) :
    IsProbabilityMeasure (rationalQuadProcessLaw m lam alpha beta hlam halpha hbeta) := by
  rw [rationalQuadProcessLaw_def]
  infer_instance

/-- Finite-dimensional marginal pushforward of `rationalQuadProcessLaw` along `I.restrict`. -/
@[simp, grind =]
theorem map_restrict_rationalQuadProcessLaw (m : V → ℝ) (lam alpha beta : ℝ) (hlam : 0 ≤ lam)
    (halpha : 0 < alpha) (hbeta : beta ≠ 0) (I : Finset V) :
    (rationalQuadProcessLaw m lam alpha beta hlam halpha hbeta).map I.restrict =
      gaussianProjectiveFamily m (rationalQuadKernel lam alpha beta) I :=
  map_restrict_gaussianProcessLaw m (rationalQuadKernel lam alpha beta)
    (isCovarianceKernel_rationalQuadKernel hlam halpha hbeta) I

/-- Coordinate evaluation `(x, ω) ↦ ω x` under `rationalQuadProcessLaw` is a Gaussian stochastic
process. -/
theorem isGaussianProcess_eval_rationalQuadProcessLaw (m : V → ℝ) (lam alpha beta : ℝ)
    (hlam : 0 ≤ lam) (halpha : 0 < alpha) (hbeta : beta ≠ 0) :
    IsGaussianProcess (fun x (ω : V → ℝ) ↦ ω x)
      (rationalQuadProcessLaw m lam alpha beta hlam halpha hbeta) :=
  isGaussianProcess_eval_gaussianProcessLaw m (rationalQuadKernel lam alpha beta)
    (isCovarianceKernel_rationalQuadKernel hlam halpha hbeta)

/-- Coordinate expectation under `rationalQuadProcessLaw` equals `m x`. -/
@[simp]
theorem integral_eval_rationalQuadProcessLaw (m : V → ℝ) (lam alpha beta : ℝ) (hlam : 0 ≤ lam)
    (halpha : 0 < alpha) (hbeta : beta ≠ 0) (x : V) :
    ∫ ω, ω x ∂rationalQuadProcessLaw m lam alpha beta hlam halpha hbeta = m x :=
  integral_eval_gaussianProcessLaw m (rationalQuadKernel lam alpha beta)
    (isCovarianceKernel_rationalQuadKernel hlam halpha hbeta) x

/-- Coordinate covariance under `rationalQuadProcessLaw` equals
`rationalQuadKernel lam alpha beta x y`. -/
@[simp]
theorem covariance_eval_rationalQuadProcessLaw (m : V → ℝ) (lam alpha beta : ℝ) (hlam : 0 ≤ lam)
    (halpha : 0 < alpha) (hbeta : beta ≠ 0) (x y : V) :
    cov[fun ω ↦ ω x, fun ω ↦ ω y;
        rationalQuadProcessLaw m lam alpha beta hlam halpha hbeta] =
      rationalQuadKernel lam alpha beta x y :=
  covariance_eval_gaussianProcessLaw m (rationalQuadKernel lam alpha beta)
    (isCovarianceKernel_rationalQuadKernel hlam halpha hbeta) x y

/-- Coordinate variance under `rationalQuadProcessLaw` equals the signal variance $\lambda$. -/
@[simp]
theorem variance_eval_rationalQuadProcessLaw (m : V → ℝ) (lam alpha beta : ℝ) (hlam : 0 ≤ lam)
    (halpha : 0 < alpha) (hbeta : beta ≠ 0) (x : V) :
    Var[fun ω ↦ ω x; rationalQuadProcessLaw m lam alpha beta hlam halpha hbeta] = lam := by
  rw [rationalQuadProcessLaw_def, variance_eval_gaussianProcessLaw, rationalQuadKernel_self]

end CanonicalGaussianProcess

/-! ### Squared-exponential limit as $\alpha \to \infty$ -/

section SquaredExpLimit

variable {ι V : Type*} [Norm V] [Sub V]

private theorem tendsto_one_add_div_rpow_neg_atTop {u : ℝ} (hu : 0 ≤ u) :
    Tendsto (fun alpha : ℝ ↦ (1 + u / alpha) ^ (-alpha)) atTop (𝓝 (Real.exp (-u))) := by
  have hd : HasDerivAt (fun t : ℝ ↦ Real.log (1 + u * t)) (u * 1 / (1 + u * 0)) 0 :=
    (((hasDerivAt_id' (0 : ℝ)).const_mul u).const_add 1).log (by norm_num)
  have hslope := hd.tendsto_slope_zero
  simp only [mul_one, mul_zero, add_zero, div_one, Real.log_one, sub_zero, smul_eq_mul] at hslope
  have hinv : Tendsto (fun alpha : ℝ ↦ alpha⁻¹) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_inv_atTop_zero,
      (eventually_gt_atTop (0 : ℝ)).mono fun alpha hα ↦ inv_ne_zero hα.ne'⟩
  have hmul : Tendsto (fun alpha : ℝ ↦ Real.log (1 + u / alpha) * (-alpha)) atTop (𝓝 (-u)) := by
    refine (hslope.comp hinv).neg.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with alpha hα
    simp only [Function.comp_apply, zero_add, inv_inv, ← div_eq_mul_inv]
    ring
  refine (Real.continuous_exp.continuousAt.tendsto.comp hmul).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with alpha hα
  have hbase : 0 < 1 + u / alpha := by
    have hdiv : 0 ≤ u / alpha := div_nonneg hu hα.le
    linarith
  simp only [Function.comp_apply, Real.rpow_def_of_pos hbase]

/-- **Squared-exponential limit as $\alpha \to \infty$.** For all $\lambda, \beta \in \mathbb{R}$
and $x, y \in V$, `rationalQuadKernel lam alpha beta x y` converges to
`squaredExpKernel lam beta x y` as $\alpha \to \infty$. -/
theorem tendsto_rationalQuadKernel_atTop (lam beta : ℝ) (x y : V) :
    Tendsto (fun alpha : ℝ ↦ rationalQuadKernel lam alpha beta x y) atTop
      (𝓝 (squaredExpKernel lam beta x y)) := by
  let u : ℝ := ‖x - y‖ ^ 2 / (2 * beta ^ 2)
  have hu : 0 ≤ u := div_nonneg (sq_nonneg _) (by positivity)
  have heq : (fun alpha : ℝ ↦ rationalQuadKernel lam alpha beta x y) =
      fun alpha : ℝ ↦ lam * (1 + u / alpha) ^ (-alpha) := by
    ext alpha
    simp only [rationalQuadKernel_apply, u, div_div]
    congr 3
    ring
  have hlim : squaredExpKernel lam beta x y = lam * Real.exp (-u) := by
    simp only [squaredExpKernel_apply, u, neg_div]
  rw [heq, hlim]
  exact tendsto_const_nhds.mul (tendsto_one_add_div_rpow_neg_atTop hu)

/-- Entrywise convergence of `rationalQuadGramMatrix lam alpha beta xs` to
`squaredExpGramMatrix lam beta xs` as $\alpha \to \infty$. -/
theorem tendsto_rationalQuadGramMatrix_atTop (lam beta : ℝ) (xs : ι → V) :
    Tendsto (fun alpha : ℝ ↦ rationalQuadGramMatrix lam alpha beta xs) atTop
      (𝓝 (squaredExpGramMatrix lam beta xs)) :=
  tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦
    tendsto_rationalQuadKernel_atTop lam beta (xs i) (xs j)

end SquaredExpLimit

/-! ### Parameter sharpness and concrete planar witness -/

section Witnesses

/-- **Sharpness of $\beta \ne 0$:** on any nontrivial carrier `V` equipped with `Norm` and `Sub`,
`rationalQuadKernel lam alpha 0` is constant and therefore not strictly positive definite for any
$\lambda, \alpha \in \mathbb{R}$. -/
theorem not_isStrictlyPosDef_rationalQuadKernel_zero {V : Type*} [Norm V] [Sub V] [Nontrivial V]
    (lam alpha : ℝ) : ¬ Matrix.IsStrictlyPosDef (rationalQuadKernel lam alpha 0 : V → V → ℝ) := by
  have heq : (rationalQuadKernel lam alpha 0 : V → V → ℝ) = fun _ _ : V ↦ lam := by
    ext x y
    exact rationalQuadKernel_zero_right lam alpha x y
  exact heq ▸ Matrix.not_isStrictlyPosDef_const lam

/-- **Sharpness of $\lambda > 0$:** on any seminormed additive commutative group `V`, if
$\lambda \le 0$, then `rationalQuadKernel lam alpha beta` is not strictly positive definite for any
$\alpha, \beta \in \mathbb{R}$. -/
theorem not_isStrictlyPosDef_rationalQuadKernel_of_nonpos {V : Type*} [SeminormedAddCommGroup V]
    {lam : ℝ} (hlam : lam ≤ 0) (alpha beta : ℝ) :
    ¬ Matrix.IsStrictlyPosDef (rationalQuadKernel lam alpha beta : V → V → ℝ) := fun hK ↦
  not_lt_of_ge hlam (by simpa using hK.diag_pos (0 : V))

/-- **Sharpness of $\lambda \ge 0$ (`IsCovarianceKernel`):** on any seminormed additive commutative
group `V`, if $\lambda < 0$, then `rationalQuadKernel lam alpha beta` is not a covariance kernel
for any $\alpha, \beta \in \mathbb{R}$. -/
theorem not_isCovarianceKernel_rationalQuadKernel_neg {V : Type*} [SeminormedAddCommGroup V]
    {lam : ℝ} (hlam : lam < 0) (alpha beta : ℝ) :
    ¬ IsCovarianceKernel (rationalQuadKernel lam alpha beta : V → V → ℝ) := fun hK ↦
  not_le_of_gt hlam (by simpa using hK.diag_nonneg (0 : V))

/-- **Sharpness of $\lambda \ge 0$ (`Matrix.PosSemidef`):** on any seminormed additive commutative
group `V`, if $\lambda < 0$, then `rationalQuadKernel lam alpha beta` is not positive semidefinite
for any $\alpha, \beta \in \mathbb{R}$. -/
theorem not_posSemidef_rationalQuadKernel_neg {V : Type*} [SeminormedAddCommGroup V]
    {lam : ℝ} (hlam : lam < 0) (alpha beta : ℝ) :
    ¬ Matrix.PosSemidef (rationalQuadKernel lam alpha beta : V → V → ℝ) := fun hK ↦
  not_isCovarianceKernel_rationalQuadKernel_neg hlam alpha beta
    (IsCovarianceKernel.of_posSemidef hK)

/-- **Sharpness of $\alpha > 0$:** at negative shape parameter $\alpha = -1$ with $\lambda = 1$ and
$\beta = 1$ on $\mathbb{R}$, `rationalQuadKernel 1 (-1) 1` fails to be positive semidefinite. -/
theorem not_posSemidef_rationalQuadKernel_neg_one :
    ¬ Matrix.PosSemidef (rationalQuadKernel 1 (-1) 1 : ℝ → ℝ → ℝ) := by
  intro hK
  have hK' : (Matrix.of (rationalQuadKernel 1 (-1) 1 : ℝ → ℝ → ℝ)).PosSemidef := hK
  have hsub := hK'.submatrix (![0, 3] : Fin 2 → ℝ)
  have hnonneg := hsub.dotProduct_mulVec_nonneg (![1, 1] : Fin 2 → ℝ)
  have hval : star (![1, 1] : Fin 2 → ℝ) ⬝ᵥ
      ((Matrix.of (rationalQuadKernel 1 (-1) 1 : ℝ → ℝ → ℝ)).submatrix (![0, 3]) (![0, 3])).mulVec
        (![1, 1]) = -5 := by
    simp only [Fin.sum_univ_two, dotProduct, Matrix.mulVec, Matrix.submatrix_apply,
      Matrix.of_apply, Pi.star_apply, star_trivial, Matrix.cons_val_zero, Matrix.cons_val_one,
      rationalQuadKernel_apply, Real.norm_eq_abs, neg_neg, Real.rpow_one]
    norm_num
  linarith

/-- **Concrete nontrivial planar Gram witness.** On `EuclideanSpace ℝ (Fin 2)` at $\lambda = 1$,
$\alpha = 1$, and $\beta = 1$, the two-point configuration $x_0 = (0, 0)$, $x_1 = (1, 0)$ is
injective and yields a positive-definite Gram matrix with off-diagonal entry $2/3 \in (0, 1)$ and
strictly positive determinant $5/9 > 0$. -/
theorem exists_nontrivial_rationalQuadGramMatrix_witness :
    ∃ xs : Fin 2 → EuclideanSpace ℝ (Fin 2),
      Function.Injective xs ∧
      rationalQuadGramMatrix 1 1 1 xs 0 1 = 2 / 3 ∧
      0 < rationalQuadGramMatrix 1 1 1 xs 0 1 ∧
      rationalQuadGramMatrix 1 1 1 xs 0 1 < 1 ∧
      (rationalQuadGramMatrix 1 1 1 xs).PosDef ∧
      0 < (rationalQuadGramMatrix 1 1 1 xs).det ∧
      (rationalQuadGramMatrix 1 1 1 xs).det = 5 / 9 := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let xs : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![0, e₀]
  have hne : (0 : EuclideanSpace ℝ (Fin 2)) ≠ e₀ := fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    simp [e₀] at h0
  have hxs : Function.Injective xs := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hij hne | exact absurd hij.symm hne
  have hnorm : ‖(0 : EuclideanSpace ℝ (Fin 2)) - e₀‖ = 1 := by
    rw [PiLp.norm_eq_of_L2]
    simp [e₀]
  have h01 : rationalQuadGramMatrix 1 1 1 xs 0 1 = 2 / 3 := by
    simp only [rationalQuadGramMatrix_apply, rationalQuadKernel_apply, xs, Matrix.cons_val_zero,
      Matrix.cons_val_one, hnorm, Real.rpow_neg_one]
    norm_num
  have h10 : rationalQuadGramMatrix 1 1 1 xs 1 0 = 2 / 3 := by
    rw [rationalQuadGramMatrix_apply, rationalQuadKernel_comm, ← rationalQuadGramMatrix_apply, h01]
  refine ⟨xs, hxs, h01, ?_, ?_, posDef_rationalQuadGramMatrix hxs zero_lt_one zero_lt_one
    one_ne_zero, det_rationalQuadGramMatrix_pos hxs zero_lt_one zero_lt_one one_ne_zero, ?_⟩
  · rw [h01]; norm_num
  · rw [h01]; norm_num
  · rw [Matrix.det_fin_two, rationalQuadGramMatrix_diag, rationalQuadGramMatrix_diag, h01, h10]
    norm_num

end Witnesses

end ProbabilityTheory
