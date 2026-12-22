module

public import PaperLib.Analysis.PositiveDefinite.StrictPosDef
public import PaperLib.Probability.StochasticProcess.ProjectiveLimit.Gaussian
public import PaperLib.Statistics.Bayesian.UniversalKriging
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic

import PaperLib.Analysis.SpecialFunctions.GaussianTiltedIntegrals
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Bochner.Gaussian.Basic

/-!
# Isotropic and Anisotropic Squared-Exponential Gaussian Process Kernels

This module develops isotropic and anisotropic product squared-exponential (Gaussian radial basis
function) covariance kernels, their $L^2$-product tensor-product factorizations,
infinite-dimensional strict positive definiteness, finite Gram matrix invertibility and nugget
regularization, canonical Kolmogorov Gaussian process laws, and exact single- and double-cell
volume-averaged 1D kernels and spatial derivatives, all proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.ProbabilityTheory.squaredExpKernel`,
  `PaperLib.ProbabilityTheory.anisoSquaredExpKernel`: isotropic and anisotropic product
  squared-exponential covariance kernels.
* `PaperLib.ProbabilityTheory.squaredExpGramMatrix`,
  `PaperLib.ProbabilityTheory.anisoSquaredExpGramMatrix`: finite Gram matrices associated with
  arbitrary evaluation families.
* `PaperLib.ProbabilityTheory.squaredExpProcessLaw`: canonical Kolmogorov projective-limit
  Gaussian process law on `V → ℝ` with squared-exponential covariance.
* `PaperLib.ProbabilityTheory.cellAvgSquaredExp1D`,
  `PaperLib.ProbabilityTheory.doubleCellAvgSquaredExp1D`,
  `PaperLib.ProbabilityTheory.secondDerivCellAvgSquaredExp1D`: dimensionless 1D single-cell and
  double-cell averaged squared-exponential kernels and second spatial derivative factor.

## Main results

* `PaperLib.ProbabilityTheory.anisoSquaredExpKernel_eq_mul`,
  `PaperLib.ProbabilityTheory.anisoSquaredExpKernel_eq_squaredExpKernel_withLp`,
  `PaperLib.ProbabilityTheory.squaredExpKernel_real_eq`,
  `PaperLib.ProbabilityTheory.squaredExpKernel_piLp_eq_mul_prod`,
  `PaperLib.ProbabilityTheory.squaredExpKernel_euclidean_eq_exp_sum`,
  `PaperLib.ProbabilityTheory.squaredExpKernel_euclidean_eq_prod`: tensor-product factorizations
  and $L^2$-product coordinate rescaling.
* `PaperLib.ProbabilityTheory.continuous_squaredExpKernel_comp`,
  `PaperLib.ProbabilityTheory.continuous_anisoSquaredExpKernel_comp`: joint continuity rules
  (`@[fun_prop]`).
* `PaperLib.ProbabilityTheory.isCovarianceKernel_iff_posSemidef`,
  `PaperLib.ProbabilityTheory.posSemidef_squaredExpKernel`,
  `PaperLib.ProbabilityTheory.isCovarianceKernel_squaredExpKernel`,
  `PaperLib.ProbabilityTheory.posSemidef_anisoSquaredExpKernel`,
  `PaperLib.ProbabilityTheory.isCovarianceKernel_anisoSquaredExpKernel`: positive semidefiniteness
  and covariance-kernel characterizations.
* `PaperLib.ProbabilityTheory.isStrictlyPosDef_squaredExpKernel`,
  `PaperLib.ProbabilityTheory.isStrictlyPosDef_anisoSquaredExpKernel`: strict positive definiteness
  on arbitrary (possibly infinite-dimensional) real inner-product spaces.
* `PaperLib.ProbabilityTheory.posDef_squaredExpGramMatrix`,
  `PaperLib.ProbabilityTheory.det_squaredExpGramMatrix_pos`,
  `PaperLib.ProbabilityTheory.isUnit_squaredExpGramMatrix`,
  `PaperLib.ProbabilityTheory.posDef_anisoSquaredExpGramMatrix`,
  `PaperLib.ProbabilityTheory.posDef_nuggetMatrix_squaredExpGramMatrix`: Gram matrix positive
  definiteness, determinant positivity, invertibility, and nugget regularization.
* `PaperLib.ProbabilityTheory.isGaussianProcess_eval_squaredExpProcessLaw`,
  `PaperLib.ProbabilityTheory.integral_eval_squaredExpProcessLaw`,
  `PaperLib.ProbabilityTheory.covariance_eval_squaredExpProcessLaw`,
  `PaperLib.ProbabilityTheory.variance_eval_squaredExpProcessLaw`: canonical squared-exponential
  Gaussian process law and coordinate moments.
* `PaperLib.ProbabilityTheory.integral_squaredExpKernel_eq_cellAvg`,
  `PaperLib.ProbabilityTheory.integral_squaredExpKernel_one_eq_cellAvg`,
  `PaperLib.ProbabilityTheory.integral_cellAvgSquaredExp1D_eq_doubleCellAvg`,
  `PaperLib.ProbabilityTheory.doubleCellAvgSquaredExp1D_neg`,
  `PaperLib.ProbabilityTheory.doubleCellAvgSquaredExp1D_zero`,
  `PaperLib.ProbabilityTheory.hasDerivAt_cellAvgSquaredExp1D`,
  `PaperLib.ProbabilityTheory.hasDerivAt_deriv_cellAvgSquaredExp1D`: exact cell-averaged integral
  identities, symmetry, and first/second spatial derivatives.
* `PaperLib.ProbabilityTheory.not_isStrictlyPosDef_squaredExpKernel_zero`,
  `PaperLib.ProbabilityTheory.not_isStrictlyPosDef_squaredExpKernel_of_nonpos`,
  `PaperLib.ProbabilityTheory.not_isCovarianceKernel_squaredExpKernel_neg`,
  `PaperLib.ProbabilityTheory.not_posSemidef_squaredExpKernel_neg`: parameter sharpness theorems.

## References

* C. E. Rasmussen and C. K. I. Williams, *Gaussian Processes for Machine Learning*, MIT Press,
  2006, ISBN 978-0-262-18253-9.
* H. Wendland, *Scattered Data Approximation*, Cambridge University Press, 2004,
  doi:10.1017/cbo9780511617539.
* R. J. Adler, *An Introduction to Continuity, Extrema, and Related Topics for General Gaussian
  Processes*, IMS Lecture Notes--Monograph Series, 1990, doi:10.1214/lnms/1215467924.
* M. Scheuerer, R. Schaback, and M. Schlather, *Interpolation of spatial data -- A stochastic or a
  deterministic problem?*, European J. Appl. Math. 24 (2013), doi:10.1017/s0956792513000016.

## Tags

Gaussian process, squared-exponential kernel, radial basis function, strict positive definiteness,
nugget regularization, cell-averaged kernel
-/

public section

open Finset Matrix MeasureTheory _root_.ProbabilityTheory WithLp
open scoped ComplexOrder InnerProductSpace MatrixOrder Topology

namespace PaperLib.ProbabilityTheory

/-! ### Kernel and Gram matrix definitions and elementary properties -/

section Defs

variable {ι V V₁ V₂ : Type*} [Norm V] [Sub V] [Norm V₁] [Sub V₁] [Norm V₂] [Sub V₂]

/-- The isotropic squared-exponential (radial basis function) covariance kernel
$k_{\lambda, \beta}(x, y) = \lambda \exp(-\|x - y\|^2 / (2\beta^2))$. -/
@[expose] noncomputable def squaredExpKernel (lam beta : ℝ) (x y : V) : ℝ :=
  lam * Real.exp (-‖x - y‖ ^ 2 / (2 * beta ^ 2))

/-- Functional unfolding equation for `PaperLib.ProbabilityTheory.squaredExpKernel`. -/
theorem squaredExpKernel_def (lam beta : ℝ) :
    squaredExpKernel (V := V) lam beta =
      fun x y ↦ lam * Real.exp (-‖x - y‖ ^ 2 / (2 * beta ^ 2)) := rfl

/-- Pointwise evaluation formula for `PaperLib.ProbabilityTheory.squaredExpKernel`. -/
@[grind =]
theorem squaredExpKernel_apply (lam beta : ℝ) (x y : V) :
    squaredExpKernel lam beta x y = lam * Real.exp (-‖x - y‖ ^ 2 / (2 * beta ^ 2)) := rfl

/-- At zero signal amplitude $\lambda = 0$, `squaredExpKernel` vanishes identically. -/
@[simp, grind =]
theorem squaredExpKernel_zero_left (beta : ℝ) (x y : V) :
    squaredExpKernel 0 beta x y = 0 := by
  simp [squaredExpKernel_apply]

/-- At degenerate zero length scale $\beta = 0$ (under $0 / 0 = 0$), `squaredExpKernel` reduces to
the constant $\lambda$. -/
@[simp, grind =]
theorem squaredExpKernel_zero_right (lam : ℝ) (x y : V) :
    squaredExpKernel lam 0 x y = lam := by
  simp [squaredExpKernel_apply]

/-- When $\lambda \ge 0$, `squaredExpKernel lam beta x y` is nonnegative. -/
theorem squaredExpKernel_nonneg {lam : ℝ} (hlam : 0 ≤ lam) (beta : ℝ) (x y : V) :
    0 ≤ squaredExpKernel lam beta x y :=
  mul_nonneg hlam (Real.exp_pos _).le

/-- When $\lambda > 0$, `squaredExpKernel lam beta x y` is strictly positive. -/
theorem squaredExpKernel_pos {lam : ℝ} (hlam : 0 < lam) (beta : ℝ) (x y : V) :
    0 < squaredExpKernel lam beta x y :=
  mul_pos hlam (Real.exp_pos _)

/-- When $\lambda \ge 0$, `squaredExpKernel lam beta x y` never exceeds $\lambda$. -/
theorem squaredExpKernel_le {lam : ℝ} (hlam : 0 ≤ lam) (beta : ℝ) (x y : V) :
    squaredExpKernel lam beta x y ≤ lam := by
  rw [squaredExpKernel_apply]
  have hexp : Real.exp (-‖x - y‖ ^ 2 / (2 * beta ^ 2)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
  exact mul_le_of_le_one_right hlam hexp

/-- The anisotropic product squared-exponential covariance kernel on $V_1 \times V_2$:
$k^{\mathrm{aniso}}_{\lambda, \beta_1, \beta_2}(p, q) =
\lambda \exp(-\|p_1 - q_1\|^2 / (2\beta_1^2) - \|p_2 - q_2\|^2 / (2\beta_2^2))$. -/
@[expose] noncomputable def anisoSquaredExpKernel (lam beta₁ beta₂ : ℝ) (p q : V₁ × V₂) : ℝ :=
  lam * Real.exp (-‖p.1 - q.1‖ ^ 2 / (2 * beta₁ ^ 2) - ‖p.2 - q.2‖ ^ 2 / (2 * beta₂ ^ 2))

/-- Functional unfolding equation for `PaperLib.ProbabilityTheory.anisoSquaredExpKernel`. -/
theorem anisoSquaredExpKernel_def (lam beta₁ beta₂ : ℝ) :
    anisoSquaredExpKernel (V₁ := V₁) (V₂ := V₂) lam beta₁ beta₂ = fun p q ↦
      lam * Real.exp (-‖p.1 - q.1‖ ^ 2 / (2 * beta₁ ^ 2) - ‖p.2 - q.2‖ ^ 2 / (2 * beta₂ ^ 2)) :=
  rfl

/-- Pointwise evaluation formula for `PaperLib.ProbabilityTheory.anisoSquaredExpKernel`. -/
@[grind =]
theorem anisoSquaredExpKernel_apply (lam beta₁ beta₂ : ℝ) (p q : V₁ × V₂) :
    anisoSquaredExpKernel lam beta₁ beta₂ p q =
      lam * Real.exp (-‖p.1 - q.1‖ ^ 2 / (2 * beta₁ ^ 2) - ‖p.2 - q.2‖ ^ 2 / (2 * beta₂ ^ 2)) :=
  rfl

/-- At zero signal amplitude $\lambda = 0$, `anisoSquaredExpKernel` vanishes identically. -/
@[simp, grind =]
theorem anisoSquaredExpKernel_zero_left (beta₁ beta₂ : ℝ) (p q : V₁ × V₂) :
    anisoSquaredExpKernel 0 beta₁ beta₂ p q = 0 := by
  simp [anisoSquaredExpKernel_apply]

/-- When both length scales vanish ($\beta_1 = \beta_2 = 0$), `anisoSquaredExpKernel` reduces to the
constant $\lambda$. -/
@[simp, grind =]
theorem anisoSquaredExpKernel_zero_zero (lam : ℝ) (p q : V₁ × V₂) :
    anisoSquaredExpKernel lam 0 0 p q = lam := by
  simp [anisoSquaredExpKernel_apply]

/-- Tensor-product factorization of `anisoSquaredExpKernel` into coordinate isotropic kernels. -/
theorem anisoSquaredExpKernel_eq_mul (lam beta₁ beta₂ : ℝ) (p q : V₁ × V₂) :
    anisoSquaredExpKernel lam beta₁ beta₂ p q =
      squaredExpKernel lam beta₁ p.1 q.1 * squaredExpKernel 1 beta₂ p.2 q.2 := by
  have hexp :
      -‖p.1 - q.1‖ ^ 2 / (2 * beta₁ ^ 2) - ‖p.2 - q.2‖ ^ 2 / (2 * beta₂ ^ 2) =
        (-‖p.1 - q.1‖ ^ 2 / (2 * beta₁ ^ 2)) + (-‖p.2 - q.2‖ ^ 2 / (2 * beta₂ ^ 2)) := by
    ring
  rw [anisoSquaredExpKernel_apply, squaredExpKernel_apply, squaredExpKernel_apply, hexp,
    Real.exp_add]
  ring

/-- When $\lambda \ge 0$, `anisoSquaredExpKernel lam beta₁ beta₂ p q` is nonnegative. -/
theorem anisoSquaredExpKernel_nonneg {lam : ℝ} (hlam : 0 ≤ lam) (beta₁ beta₂ : ℝ)
    (p q : V₁ × V₂) : 0 ≤ anisoSquaredExpKernel lam beta₁ beta₂ p q :=
  mul_nonneg hlam (Real.exp_pos _).le

/-- When $\lambda > 0$, `anisoSquaredExpKernel lam beta₁ beta₂ p q` is strictly positive. -/
theorem anisoSquaredExpKernel_pos {lam : ℝ} (hlam : 0 < lam) (beta₁ beta₂ : ℝ)
    (p q : V₁ × V₂) : 0 < anisoSquaredExpKernel lam beta₁ beta₂ p q :=
  mul_pos hlam (Real.exp_pos _)

/-- When $\lambda \ge 0$, `anisoSquaredExpKernel lam beta₁ beta₂ p q` never exceeds $\lambda$. -/
theorem anisoSquaredExpKernel_le {lam : ℝ} (hlam : 0 ≤ lam) (beta₁ beta₂ : ℝ)
    (p q : V₁ × V₂) : anisoSquaredExpKernel lam beta₁ beta₂ p q ≤ lam := by
  rw [anisoSquaredExpKernel_eq_mul]
  have h1 := squaredExpKernel_le hlam beta₁ p.1 q.1
  have h2 := squaredExpKernel_le zero_le_one beta₂ p.2 q.2
  have hnn := squaredExpKernel_nonneg hlam beta₁ p.1 q.1
  nlinarith

/-- Finite Gram matrix $(k_{\lambda, \beta}(x_i, x_j))_{i, j \in \iota}$ of `squaredExpKernel` at
evaluation sites `xs : ι → V`. -/
@[expose] noncomputable def squaredExpGramMatrix (lam beta : ℝ) (xs : ι → V) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ squaredExpKernel lam beta (xs i) (xs j)

/-- Unfolding equation for `PaperLib.ProbabilityTheory.squaredExpGramMatrix`. -/
theorem squaredExpGramMatrix_def (lam beta : ℝ) (xs : ι → V) :
    squaredExpGramMatrix lam beta xs =
      Matrix.of fun i j ↦ squaredExpKernel lam beta (xs i) (xs j) := rfl

/-- Entrywise evaluation of `PaperLib.ProbabilityTheory.squaredExpGramMatrix`. -/
@[simp, grind =]
theorem squaredExpGramMatrix_apply (lam beta : ℝ) (xs : ι → V) (i j : ι) :
    squaredExpGramMatrix lam beta xs i j = squaredExpKernel lam beta (xs i) (xs j) := rfl

/-- Finite Gram matrix $(k^{\mathrm{aniso}}_{\lambda, \beta_1, \beta_2}(p_i, p_j))_{i, j \in \iota}$
of `anisoSquaredExpKernel` at evaluation sites `ps : ι → V₁ × V₂`. -/
@[expose] noncomputable def anisoSquaredExpGramMatrix (lam beta₁ beta₂ : ℝ) (ps : ι → V₁ × V₂) :
    Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ anisoSquaredExpKernel lam beta₁ beta₂ (ps i) (ps j)

/-- Unfolding equation for `PaperLib.ProbabilityTheory.anisoSquaredExpGramMatrix`. -/
theorem anisoSquaredExpGramMatrix_def (lam beta₁ beta₂ : ℝ) (ps : ι → V₁ × V₂) :
    anisoSquaredExpGramMatrix lam beta₁ beta₂ ps =
      Matrix.of fun i j ↦ anisoSquaredExpKernel lam beta₁ beta₂ (ps i) (ps j) := rfl

/-- Entrywise evaluation of `PaperLib.ProbabilityTheory.anisoSquaredExpGramMatrix`. -/
@[simp, grind =]
theorem anisoSquaredExpGramMatrix_apply (lam beta₁ beta₂ : ℝ) (ps : ι → V₁ × V₂) (i j : ι) :
    anisoSquaredExpGramMatrix lam beta₁ beta₂ ps i j =
      anisoSquaredExpKernel lam beta₁ beta₂ (ps i) (ps j) := rfl

end Defs

section Seminormed

variable {ι V V₁ V₂ : Type*} [SeminormedAddCommGroup V] [SeminormedAddCommGroup V₁]
  [SeminormedAddCommGroup V₂]

/-- Diagonal evaluation of `squaredExpKernel`: $k_{\lambda, \beta}(x, x) = \lambda$. -/
@[simp, grind =]
theorem squaredExpKernel_self (lam beta : ℝ) (x : V) :
    squaredExpKernel lam beta x x = lam := by
  simp [squaredExpKernel_apply]

/-- Symmetry of `squaredExpKernel`: $k_{\lambda, \beta}(x, y) = k_{\lambda, \beta}(y, x)$. -/
theorem squaredExpKernel_comm (lam beta : ℝ) (x y : V) :
    squaredExpKernel lam beta x y = squaredExpKernel lam beta y x := by
  simp only [squaredExpKernel_apply, norm_sub_rev]

/-- Composition continuity rule for `squaredExpKernel`. -/
@[fun_prop]
theorem continuous_squaredExpKernel_comp {α : Type*} [TopologicalSpace α] {f g : α → V}
    (hf : Continuous f) (hg : Continuous g) (lam beta : ℝ) :
    Continuous fun a ↦ squaredExpKernel lam beta (f a) (g a) := by
  simp only [squaredExpKernel_apply]
  fun_prop

/-- Joint continuity of `Function.uncurry (squaredExpKernel lam beta)` on $V \times V$. -/
@[fun_prop]
theorem continuous_squaredExpKernel_uncurry (lam beta : ℝ) :
    Continuous (Function.uncurry (squaredExpKernel (V := V) lam beta)) :=
  continuous_squaredExpKernel_comp continuous_fst continuous_snd lam beta

/-- Continuity of `squaredExpKernel lam beta` in its first argument. -/
theorem continuous_squaredExpKernel_left (lam beta : ℝ) (y : V) :
    Continuous fun x : V ↦ squaredExpKernel lam beta x y := by
  fun_prop

/-- Continuity of `squaredExpKernel lam beta` in its second argument. -/
theorem continuous_squaredExpKernel_right (lam beta : ℝ) (x : V) :
    Continuous (squaredExpKernel lam beta x) := by
  fun_prop

/-- Diagonal evaluation of `anisoSquaredExpKernel`:
$k^{\mathrm{aniso}}_{\lambda, \beta_1, \beta_2}(p, p) = \lambda$. -/
@[simp, grind =]
theorem anisoSquaredExpKernel_self (lam beta₁ beta₂ : ℝ) (p : V₁ × V₂) :
    anisoSquaredExpKernel lam beta₁ beta₂ p p = lam := by
  simp [anisoSquaredExpKernel_apply]

/-- Symmetry of `anisoSquaredExpKernel`:
$k^{\mathrm{aniso}}_{\lambda, \beta_1, \beta_2}(p, q) =
k^{\mathrm{aniso}}_{\lambda, \beta_1, \beta_2}(q, p)$. -/
theorem anisoSquaredExpKernel_comm (lam beta₁ beta₂ : ℝ) (p q : V₁ × V₂) :
    anisoSquaredExpKernel lam beta₁ beta₂ p q = anisoSquaredExpKernel lam beta₁ beta₂ q p := by
  simp only [anisoSquaredExpKernel_apply, norm_sub_rev]

/-- Composition continuity rule for `anisoSquaredExpKernel`. -/
@[fun_prop]
theorem continuous_anisoSquaredExpKernel_comp {α : Type*} [TopologicalSpace α]
    {f g : α → V₁ × V₂} (hf : Continuous f) (hg : Continuous g) (lam beta₁ beta₂ : ℝ) :
    Continuous fun a ↦ anisoSquaredExpKernel lam beta₁ beta₂ (f a) (g a) := by
  simp only [anisoSquaredExpKernel_apply]
  fun_prop

/-- Joint continuity of `Function.uncurry (anisoSquaredExpKernel lam beta₁ beta₂)` on
$(V_1 \times V_2) \times (V_1 \times V_2)$. -/
@[fun_prop]
theorem continuous_anisoSquaredExpKernel_uncurry (lam beta₁ beta₂ : ℝ) :
    Continuous (Function.uncurry (anisoSquaredExpKernel (V₁ := V₁) (V₂ := V₂) lam beta₁ beta₂)) :=
  continuous_anisoSquaredExpKernel_comp continuous_fst continuous_snd lam beta₁ beta₂

/-- Continuity of `anisoSquaredExpKernel lam beta₁ beta₂` in its first argument. -/
theorem continuous_anisoSquaredExpKernel_left (lam beta₁ beta₂ : ℝ) (q : V₁ × V₂) :
    Continuous fun p : V₁ × V₂ ↦ anisoSquaredExpKernel lam beta₁ beta₂ p q := by
  fun_prop

/-- Continuity of `anisoSquaredExpKernel lam beta₁ beta₂` in its second argument. -/
theorem continuous_anisoSquaredExpKernel_right (lam beta₁ beta₂ : ℝ) (p : V₁ × V₂) :
    Continuous (anisoSquaredExpKernel lam beta₁ beta₂ p) := by
  fun_prop

/-- Diagonal entries of `squaredExpGramMatrix` equal $\lambda$. -/
theorem squaredExpGramMatrix_diag (lam beta : ℝ) (xs : ι → V) (i : ι) :
    squaredExpGramMatrix lam beta xs i i = lam := by
  simp

/-- `squaredExpGramMatrix lam beta xs` is symmetric for every node family `xs`. -/
theorem isSymm_squaredExpGramMatrix (lam beta : ℝ) (xs : ι → V) :
    (squaredExpGramMatrix lam beta xs).IsSymm :=
  Matrix.IsSymm.ext fun i j ↦ squaredExpKernel_comm lam beta (xs j) (xs i)

/-- `squaredExpGramMatrix lam beta xs` is Hermitian over $\mathbb{R}$. -/
theorem isHermitian_squaredExpGramMatrix (lam beta : ℝ) (xs : ι → V) :
    (squaredExpGramMatrix lam beta xs).IsHermitian :=
  Matrix.IsHermitian.ext fun i j ↦ by simpa using squaredExpKernel_comm lam beta (xs j) (xs i)

/-- Diagonal entries of `anisoSquaredExpGramMatrix` equal $\lambda$. -/
theorem anisoSquaredExpGramMatrix_diag (lam beta₁ beta₂ : ℝ) (ps : ι → V₁ × V₂) (i : ι) :
    anisoSquaredExpGramMatrix lam beta₁ beta₂ ps i i = lam := by
  simp

/-- `anisoSquaredExpGramMatrix lam beta₁ beta₂ ps` is symmetric for every node family `ps`. -/
theorem isSymm_anisoSquaredExpGramMatrix (lam beta₁ beta₂ : ℝ) (ps : ι → V₁ × V₂) :
    (anisoSquaredExpGramMatrix lam beta₁ beta₂ ps).IsSymm :=
  Matrix.IsSymm.ext fun i j ↦ anisoSquaredExpKernel_comm lam beta₁ beta₂ (ps j) (ps i)

/-- `anisoSquaredExpGramMatrix lam beta₁ beta₂ ps` is Hermitian over $\mathbb{R}$. -/
theorem isHermitian_anisoSquaredExpGramMatrix (lam beta₁ beta₂ : ℝ) (ps : ι → V₁ × V₂) :
    (anisoSquaredExpGramMatrix lam beta₁ beta₂ ps).IsHermitian :=
  Matrix.IsHermitian.ext fun i j ↦
    by simpa using anisoSquaredExpKernel_comm lam beta₁ beta₂ (ps j) (ps i)

end Seminormed

section AnisoBridge

variable {V₁ V₂ : Type*} [SeminormedAddCommGroup V₁] [NormedSpace ℝ V₁]
  [SeminormedAddCommGroup V₂] [NormedSpace ℝ V₂]

/-- **Anisotropic-to-isotropic $L^2$-product bridge.** For $\beta_1 \ne 0$ and $\beta_2 \ne 0$,
`anisoSquaredExpKernel lam beta₁ beta₂` on $V_1 \times V_2$ coincides with `squaredExpKernel lam 1`
on `WithLp 2 (V₁ × V₂)` pulled back along `p ↦ WithLp.toLp 2 (beta₁⁻¹ • p.1, beta₂⁻¹ • p.2)`. -/
theorem anisoSquaredExpKernel_eq_squaredExpKernel_withLp (lam : ℝ) {beta₁ beta₂ : ℝ}
    (hβ₁ : beta₁ ≠ 0) (hβ₂ : beta₂ ≠ 0) (p q : V₁ × V₂) :
    anisoSquaredExpKernel lam beta₁ beta₂ p q =
      squaredExpKernel lam 1
        (WithLp.toLp 2 (beta₁⁻¹ • p.1, beta₂⁻¹ • p.2))
        (WithLp.toLp 2 (beta₁⁻¹ • q.1, beta₂⁻¹ • q.2)) := by
  rw [anisoSquaredExpKernel_apply, squaredExpKernel_apply]
  congr 2
  have hsub :
      WithLp.toLp 2 (beta₁⁻¹ • p.1, beta₂⁻¹ • p.2) -
        WithLp.toLp 2 (beta₁⁻¹ • q.1, beta₂⁻¹ • q.2) =
      WithLp.toLp 2 (beta₁⁻¹ • (p.1 - q.1), beta₂⁻¹ • (p.2 - q.2)) := by
    apply (WithLp.equiv 2 (V₁ × V₂)).injective
    ext <;> simp [smul_sub]
  rw [hsub, WithLp.prod_norm_sq_eq_of_L2]
  simp only [WithLp.toLp_fst, WithLp.toLp_snd, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  field_simp [hβ₁, hβ₂]
  ring

end AnisoBridge

section TensorFactorization

/-- Explicit 1D specialization of `squaredExpKernel` on `ℝ`. -/
theorem squaredExpKernel_real_eq (lam beta x y : ℝ) :
    squaredExpKernel (V := ℝ) lam beta x y =
      lam * Real.exp (-((x - y) ^ 2 / (2 * beta ^ 2))) := by
  rw [squaredExpKernel_apply, Real.norm_eq_abs, sq_abs, neg_div]

/-- Tensor-product factorization of `squaredExpKernel` on `PiLp 2 E` into 1-unit coordinate
squared-exponential kernels. -/
theorem squaredExpKernel_piLp_eq_mul_prod {ι : Type*} [Fintype ι] {E : ι → Type*}
    [∀ k, SeminormedAddCommGroup (E k)] (lam beta : ℝ) (x y : PiLp 2 E) :
    squaredExpKernel lam beta x y = lam * ∏ k : ι, squaredExpKernel 1 beta (x k) (y k) := by
  rw [squaredExpKernel_apply, PiLp.norm_sq_eq_of_L2]
  have hsum : (∑ k : ι, ‖(x - y).ofLp k‖ ^ 2) = ∑ k : ι, ‖x k - y k‖ ^ 2 :=
    Finset.sum_congr rfl fun k _ ↦ rfl
  rw [hsum, neg_div, Finset.sum_div, ← Finset.sum_neg_distrib, Real.exp_sum]
  congr 1
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [squaredExpKernel_apply, one_mul, neg_div]

/-- Explicit coordinate formula for `squaredExpKernel` on `EuclideanSpace ℝ ι`. -/
theorem squaredExpKernel_euclidean_eq_exp_sum {ι : Type*} [Fintype ι] (lam beta : ℝ)
    (x y : ι → ℝ) :
    squaredExpKernel (V := EuclideanSpace ℝ ι) lam beta (WithLp.toLp 2 x) (WithLp.toLp 2 y) =
      lam * Real.exp (-(∑ k : ι, (x k - y k) ^ 2) / (2 * beta ^ 2)) := by
  rw [squaredExpKernel_apply, PiLp.norm_sq_eq_of_L2]
  have hsum :
      (∑ k : ι, ‖(WithLp.toLp 2 x - WithLp.toLp 2 y).ofLp k‖ ^ 2) =
        ∑ k : ι, (x k - y k) ^ 2 := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [Real.norm_eq_abs]
  rw [hsum]

/-- Tensor-product factorization of unit-amplitude `squaredExpKernel` on `EuclideanSpace ℝ ι` into
1D squared-exponential factors. -/
theorem squaredExpKernel_euclidean_eq_prod {ι : Type*} [Fintype ι] (beta : ℝ) (x y : ι → ℝ) :
    squaredExpKernel (V := EuclideanSpace ℝ ι) 1 beta (WithLp.toLp 2 x) (WithLp.toLp 2 y) =
      ∏ k : ι, squaredExpKernel (V := ℝ) 1 beta (x k) (y k) := by
  simpa using squaredExpKernel_piLp_eq_mul_prod 1 beta (WithLp.toLp 2 x) (WithLp.toLp 2 y)

end TensorFactorization

/-! ### Positive semidefiniteness and infinite-dimensional strict positive definiteness -/

section CovarianceKernelEquiv

variable {T : Type*} {K : T → T → ℝ}

/-- Every `IsCovarianceKernel` on `T` is positive semidefinite as a `Matrix T T ℝ`. -/
theorem IsCovarianceKernel.posSemidef (hK : IsCovarianceKernel K) : Matrix.PosSemidef K :=
  Matrix.posSemidef_iff_submatrix_finset.mpr hK

/-- Every positive-semidefinite real kernel `K : T → T → ℝ` is a covariance kernel. -/
theorem IsCovarianceKernel.of_posSemidef (hK : Matrix.PosSemidef K) : IsCovarianceKernel K :=
  fun I ↦ hK.submatrix (Subtype.val : I → T)

/-- Equivalence between `ProbabilityTheory.IsCovarianceKernel` and `Matrix.PosSemidef` for real
kernels on an arbitrary index type `T`. -/
theorem isCovarianceKernel_iff_posSemidef : IsCovarianceKernel K ↔ Matrix.PosSemidef K :=
  ⟨IsCovarianceKernel.posSemidef, IsCovarianceKernel.of_posSemidef⟩

end CovarianceKernelEquiv

section StrictPosDef

variable {V V₁ V₂ : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁]
  [NormedAddCommGroup V₂] [InnerProductSpace ℝ V₂]

/-- On any real inner-product space `V`, `squaredExpKernel lam beta` is positive semidefinite
whenever $\lambda \ge 0$ and $\beta \ne 0$. -/
theorem posSemidef_squaredExpKernel {lam beta : ℝ} (hlam : 0 ≤ lam) (hbeta : beta ≠ 0) :
    Matrix.PosSemidef (squaredExpKernel lam beta : V → V → ℝ) := by
  have hc : 0 < (2 * beta ^ 2)⁻¹ := inv_pos.mpr (mul_pos zero_lt_two (sq_pos_of_ne_zero hbeta))
  have hre : Matrix.PosSemidef
      (fun x y : V ↦ RCLike.re (Complex.exp (-(((2 * beta ^ 2)⁻¹ * ‖x - y‖ ^ 2 : ℝ) : ℂ)))) :=
    (TauCeti.posSemidef_cexp_neg_mul_sq_norm (V := V) hc.le).re
  have hscaled := hre.smul hlam
  have heq : (lam • fun x y : V ↦
      RCLike.re (Complex.exp (-(((2 * beta ^ 2)⁻¹ * ‖x - y‖ ^ 2 : ℝ) : ℂ)))) =
      (squaredExpKernel lam beta : V → V → ℝ) := by
    ext x y
    simp only [Pi.smul_apply, smul_eq_mul, RCLike.re_to_complex, ← Complex.ofReal_neg,
      Complex.exp_ofReal_re, squaredExpKernel_apply]
    congr 2
    ring
  exact heq ▸ hscaled

/-- On any real inner-product space `V`, `squaredExpKernel lam beta` is a covariance kernel
whenever $\lambda \ge 0$ and $\beta \ne 0$. -/
theorem isCovarianceKernel_squaredExpKernel {lam beta : ℝ} (hlam : 0 ≤ lam) (hbeta : beta ≠ 0) :
    IsCovarianceKernel (squaredExpKernel lam beta : V → V → ℝ) :=
  IsCovarianceKernel.of_posSemidef (posSemidef_squaredExpKernel hlam hbeta)

/-- On any product $V_1 \times V_2$ of real inner-product spaces,
`anisoSquaredExpKernel lam beta₁ beta₂` is positive semidefinite whenever $\lambda \ge 0$,
$\beta_1 \ne 0$, and $\beta_2 \ne 0$. -/
theorem posSemidef_anisoSquaredExpKernel {lam beta₁ beta₂ : ℝ} (hlam : 0 ≤ lam)
    (hβ₁ : beta₁ ≠ 0) (hβ₂ : beta₂ ≠ 0) :
    Matrix.PosSemidef (anisoSquaredExpKernel lam beta₁ beta₂ : V₁ × V₂ → V₁ × V₂ → ℝ) := by
  let g : V₁ × V₂ → WithLp 2 (V₁ × V₂) := fun p ↦ WithLp.toLp 2 (beta₁⁻¹ • p.1, beta₂⁻¹ • p.2)
  have hpull := (posSemidef_squaredExpKernel
    (V := WithLp 2 (V₁ × V₂)) hlam one_ne_zero).submatrix g
  have heq : (Matrix.of (squaredExpKernel lam 1 :
      WithLp 2 (V₁ × V₂) → WithLp 2 (V₁ × V₂) → ℝ)).submatrix g g =
      (anisoSquaredExpKernel lam beta₁ beta₂ : V₁ × V₂ → V₁ × V₂ → ℝ) := by
    ext p q
    exact (anisoSquaredExpKernel_eq_squaredExpKernel_withLp lam hβ₁ hβ₂ p q).symm
  exact heq ▸ hpull

/-- On any product $V_1 \times V_2$ of real inner-product spaces,
`anisoSquaredExpKernel lam beta₁ beta₂` is a covariance kernel whenever $\lambda \ge 0$,
$\beta_1 \ne 0$, and $\beta_2 \ne 0$. -/
theorem isCovarianceKernel_anisoSquaredExpKernel {lam beta₁ beta₂ : ℝ} (hlam : 0 ≤ lam)
    (hβ₁ : beta₁ ≠ 0) (hβ₂ : beta₂ ≠ 0) :
    IsCovarianceKernel (anisoSquaredExpKernel lam beta₁ beta₂ : V₁ × V₂ → V₁ × V₂ → ℝ) :=
  IsCovarianceKernel.of_posSemidef (posSemidef_anisoSquaredExpKernel hlam hβ₁ hβ₂)

/-- **Infinite-dimensional strict positive definiteness of the squared-exponential kernel.**
On any (possibly infinite-dimensional) real inner-product space `V`, if $\lambda > 0$ and
$\beta \ne 0$, then `squaredExpKernel lam beta` is strictly positive definite on `V`. -/
theorem isStrictlyPosDef_squaredExpKernel {lam beta : ℝ} (hlam : 0 < lam) (hbeta : beta ≠ 0) :
    Matrix.IsStrictlyPosDef (squaredExpKernel lam beta : V → V → ℝ) := by
  refine Matrix.isStrictlyPosDef_iff.mpr
    ⟨(posSemidef_squaredExpKernel hlam.le hbeta).isHermitian, fun n x hx ↦ ?_⟩
  let W : Submodule ℝ V := Submodule.span ℝ (Set.range x)
  have hFD : FiniteDimensional ℝ W := .span_of_finite ℝ (Set.finite_range x)
  let _mW : MeasurableSpace W := borel W
  have hBorel : BorelSpace W := ⟨rfl⟩
  let c : ℝ := (2 * beta ^ 2)⁻¹
  have hc : 0 < c := inv_pos.mpr (mul_pos zero_lt_two (sq_pos_of_ne_zero hbeta))
  let F : W → ℂ := fun u ↦ Complex.exp (-(c * ‖u‖ ^ 2 : ℝ))
  have hF_pd : TauCeti.IsPositiveDefiniteSub F :=
    .of_posSemidef (TauCeti.posSemidef_cexp_neg_mul_sq_norm (V := W) hc.le)
  have hF_strict : TauCeti.IsStrictlyPositiveDefiniteSub F :=
    hF_pd.isStrictlyPositiveDefiniteSub_of_integrable
      (TauCeti.continuous_cexp_neg_mul_sq_norm (V := W) c)
      (TauCeti.integrable_cexp_neg_mul_sq_norm (V := W) hc)
      ⟨0, Complex.exp_ne_zero _⟩
  have hW_strict : Matrix.IsStrictlyPosDef
      (fun u v : W ↦ (lam : ℝ) * RCLike.re (F (u - v))) :=
    ((TauCeti.isStrictlyPositiveDefiniteSub_iff.mp hF_strict).re).const_mul_of_pos hlam
  let w : Fin n → W := fun i ↦ ⟨x i, Submodule.subset_span (Set.mem_range_self i)⟩
  have hw : Function.Injective w := fun i j hij ↦ hx (congrArg Subtype.val hij)
  have hpos := (Matrix.isStrictlyPosDef_iff.mp hW_strict).2 n w hw
  have hnorm (i j : Fin n) : ‖w i - w j‖ = ‖x i - x j‖ := by simp [w]
  have hmat : (Matrix.of fun i j : Fin n ↦ (lam : ℝ) * RCLike.re (F (w i - w j))) =
      Matrix.of fun i j : Fin n ↦ squaredExpKernel lam beta (x i) (x j) := by
    ext i j
    simp only [Matrix.of_apply, F, RCLike.re_to_complex, ← Complex.ofReal_neg,
      Complex.exp_ofReal_re, hnorm, squaredExpKernel_apply, c]
    congr 2
    ring
  exact hmat ▸ hpos

/-- **Infinite-dimensional strict positive definiteness of the anisotropic squared-exponential
kernel.** On any product $V_1 \times V_2$ of real inner-product spaces, if $\lambda > 0$,
$\beta_1 \ne 0$, and $\beta_2 \ne 0$, then `anisoSquaredExpKernel lam beta₁ beta₂` is strictly
positive definite on $V_1 \times V_2$. -/
theorem isStrictlyPosDef_anisoSquaredExpKernel {lam beta₁ beta₂ : ℝ} (hlam : 0 < lam)
    (hβ₁ : beta₁ ≠ 0) (hβ₂ : beta₂ ≠ 0) :
    Matrix.IsStrictlyPosDef (anisoSquaredExpKernel lam beta₁ beta₂ : V₁ × V₂ → V₁ × V₂ → ℝ) := by
  let g : V₁ × V₂ → WithLp 2 (V₁ × V₂) := fun p ↦ WithLp.toLp 2 (beta₁⁻¹ • p.1, beta₂⁻¹ • p.2)
  have hg : Function.Injective g := by
    intro p q hpq
    have hpq' : (beta₁⁻¹ • p.1, beta₂⁻¹ • p.2) = (beta₁⁻¹ • q.1, beta₂⁻¹ • q.2) :=
      congrArg WithLp.ofLp hpq
    exact Prod.ext
      (smul_right_injective V₁ (inv_ne_zero hβ₁) (congrArg Prod.fst hpq'))
      (smul_right_injective V₂ (inv_ne_zero hβ₂) (congrArg Prod.snd hpq'))
  have hpull := (isStrictlyPosDef_squaredExpKernel
    (V := WithLp 2 (V₁ × V₂)) hlam one_ne_zero).comp_injective hg
  have heq : (fun p q : V₁ × V₂ ↦ squaredExpKernel lam 1 (g p) (g q)) =
      anisoSquaredExpKernel lam beta₁ beta₂ := by
    ext p q
    exact (anisoSquaredExpKernel_eq_squaredExpKernel_withLp lam hβ₁ hβ₂ p q).symm
  exact heq ▸ hpull

end StrictPosDef

/-! ### Finite Gram matrices, nugget regularization, and canonical Gaussian process law -/

section GramMatrices

variable {ι V V₁ V₂ : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁]
  [NormedAddCommGroup V₂] [InnerProductSpace ℝ V₂]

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

/-- For any family `xs : ι → V` with $\lambda \ge 0$ and $\beta \ne 0$,
`squaredExpGramMatrix lam beta xs` is positive semidefinite. -/
theorem posSemidef_squaredExpGramMatrix (xs : ι → V) {lam beta : ℝ} (hlam : 0 ≤ lam)
    (hbeta : beta ≠ 0) : (squaredExpGramMatrix lam beta xs).PosSemidef :=
  (posSemidef_squaredExpKernel hlam hbeta).submatrix xs

/-- For any family `ps : ι → V₁ × V₂` with $\lambda \ge 0$, $\beta_1 \ne 0$, and $\beta_2 \ne 0$,
`anisoSquaredExpGramMatrix lam beta₁ beta₂ ps` is positive semidefinite. -/
theorem posSemidef_anisoSquaredExpGramMatrix (ps : ι → V₁ × V₂) {lam beta₁ beta₂ : ℝ}
    (hlam : 0 ≤ lam) (hβ₁ : beta₁ ≠ 0) (hβ₂ : beta₂ ≠ 0) :
    (anisoSquaredExpGramMatrix lam beta₁ beta₂ ps).PosSemidef :=
  (posSemidef_anisoSquaredExpKernel hlam hβ₁ hβ₂).submatrix ps

/-- For any injective family `xs : ι → V` of pairwise distinct points in an arbitrary real
inner-product space `V`, if $\lambda > 0$ and $\beta \ne 0$, then
`squaredExpGramMatrix lam beta xs` is positive definite. -/
theorem posDef_squaredExpGramMatrix {xs : ι → V} {lam beta : ℝ} (hxs : Function.Injective xs)
    (hlam : 0 < lam) (hbeta : beta ≠ 0) : (squaredExpGramMatrix lam beta xs).PosDef :=
  posDef_submatrix_of_isStrictlyPosDef (isStrictlyPosDef_squaredExpKernel hlam hbeta) hxs

/-- Every finite Gram matrix of `squaredExpKernel` at pairwise distinct sites has strictly positive
determinant when $\lambda > 0$ and $\beta \ne 0$. -/
theorem det_squaredExpGramMatrix_pos [Fintype ι] [DecidableEq ι] {xs : ι → V} {lam beta : ℝ}
    (hxs : Function.Injective xs) (hlam : 0 < lam) (hbeta : beta ≠ 0) :
    0 < (squaredExpGramMatrix lam beta xs).det :=
  (isStrictlyPosDef_squaredExpKernel hlam hbeta).det_submatrix_pos hxs

/-- Every finite Gram matrix of `squaredExpKernel` at pairwise distinct sites is invertible when
$\lambda > 0$ and $\beta \ne 0$. -/
theorem isUnit_squaredExpGramMatrix [Fintype ι] [DecidableEq ι] {xs : ι → V} {lam beta : ℝ}
    (hxs : Function.Injective xs) (hlam : 0 < lam) (hbeta : beta ≠ 0) :
    IsUnit (squaredExpGramMatrix lam beta xs) :=
  (posDef_squaredExpGramMatrix hxs hlam hbeta).isUnit

/-- For any injective family `ps : ι → V₁ × V₂` of pairwise distinct points, if $\lambda > 0$,
$\beta_1 \ne 0$, and $\beta_2 \ne 0$, then `anisoSquaredExpGramMatrix lam beta₁ beta₂ ps` is
positive definite. -/
theorem posDef_anisoSquaredExpGramMatrix {ps : ι → V₁ × V₂} {lam beta₁ beta₂ : ℝ}
    (hps : Function.Injective ps) (hlam : 0 < lam) (hβ₁ : beta₁ ≠ 0) (hβ₂ : beta₂ ≠ 0) :
    (anisoSquaredExpGramMatrix lam beta₁ beta₂ ps).PosDef :=
  posDef_submatrix_of_isStrictlyPosDef (isStrictlyPosDef_anisoSquaredExpKernel hlam hβ₁ hβ₂) hps

/-- Every finite Gram matrix of `anisoSquaredExpKernel` at pairwise distinct sites has strictly
positive determinant when $\lambda > 0$, $\beta_1 \ne 0$, and $\beta_2 \ne 0$. -/
theorem det_anisoSquaredExpGramMatrix_pos [Fintype ι] [DecidableEq ι] {ps : ι → V₁ × V₂}
    {lam beta₁ beta₂ : ℝ} (hps : Function.Injective ps) (hlam : 0 < lam) (hβ₁ : beta₁ ≠ 0)
    (hβ₂ : beta₂ ≠ 0) : 0 < (anisoSquaredExpGramMatrix lam beta₁ beta₂ ps).det :=
  (isStrictlyPosDef_anisoSquaredExpKernel hlam hβ₁ hβ₂).det_submatrix_pos hps

/-- Every finite Gram matrix of `anisoSquaredExpKernel` at pairwise distinct sites is invertible
when $\lambda > 0$, $\beta_1 \ne 0$, and $\beta_2 \ne 0$. -/
theorem isUnit_anisoSquaredExpGramMatrix [Fintype ι] [DecidableEq ι] {ps : ι → V₁ × V₂}
    {lam beta₁ beta₂ : ℝ} (hps : Function.Injective ps) (hlam : 0 < lam) (hβ₁ : beta₁ ≠ 0)
    (hβ₂ : beta₂ ≠ 0) : IsUnit (anisoSquaredExpGramMatrix lam beta₁ beta₂ ps) :=
  (posDef_anisoSquaredExpGramMatrix hps hlam hβ₁ hβ₂).isUnit

/-- **Nugget-regularized Gram positive definiteness without site injectivity.** For any node family
`xs : ι → V` (allowing repeated sites), $\lambda \ge 0$, $\beta \ne 0$, and noise scale
$\sigma \ne 0$, `nuggetMatrix (squaredExpGramMatrix lam beta xs) (sigma ^ 2)` is positive definite.
-/
theorem posDef_nuggetMatrix_squaredExpGramMatrix [DecidableEq ι] (xs : ι → V)
    {lam beta sigma : ℝ} (hlam : 0 ≤ lam) (hbeta : beta ≠ 0) (hsigma : sigma ≠ 0) :
    (nuggetMatrix (squaredExpGramMatrix lam beta xs) (sigma ^ 2)).PosDef :=
  posDef_nuggetMatrix_of_posSemidef (posSemidef_squaredExpGramMatrix xs hlam hbeta)
    (sq_pos_of_ne_zero hsigma)

/-- Every finite nugget-regularized squared-exponential Gram matrix is invertible for
$\lambda \ge 0$, $\beta \ne 0$, and $\sigma \ne 0$, without requiring injective design sites. -/
theorem isUnit_nuggetMatrix_squaredExpGramMatrix [Fintype ι] [DecidableEq ι] (xs : ι → V)
    {lam beta sigma : ℝ} (hlam : 0 ≤ lam) (hbeta : beta ≠ 0) (hsigma : sigma ≠ 0) :
    IsUnit (nuggetMatrix (squaredExpGramMatrix lam beta xs) (sigma ^ 2)) :=
  (posDef_nuggetMatrix_squaredExpGramMatrix xs hlam hbeta hsigma).isUnit

/-- Every finite nugget-regularized squared-exponential Gram matrix has strictly positive
determinant for $\lambda \ge 0$, $\beta \ne 0$, and $\sigma \ne 0$, without requiring injective
design sites. -/
theorem det_nuggetMatrix_squaredExpGramMatrix_pos [Fintype ι] [DecidableEq ι] (xs : ι → V)
    {lam beta sigma : ℝ} (hlam : 0 ≤ lam) (hbeta : beta ≠ 0) (hsigma : sigma ≠ 0) :
    0 < (nuggetMatrix (squaredExpGramMatrix lam beta xs) (sigma ^ 2)).det := by
  have hpos := posDef_nuggetMatrix_squaredExpGramMatrix xs hlam hbeta hsigma
  rw [hpos.isHermitian.det_eq_prod_eigenvalues]
  exact Finset.prod_pos fun i _ ↦ hpos.eigenvalues_pos i

/-- Nugget-regularized anisotropic squared-exponential Gram matrices are positive definite for any
node family `ps : ι → V₁ × V₂` whenever $\lambda \ge 0$, $\beta_1 \ne 0$, $\beta_2 \ne 0$, and
$\sigma \ne 0$. -/
theorem posDef_nuggetMatrix_anisoSquaredExpGramMatrix [DecidableEq ι] (ps : ι → V₁ × V₂)
    {lam beta₁ beta₂ sigma : ℝ} (hlam : 0 ≤ lam) (hβ₁ : beta₁ ≠ 0) (hβ₂ : beta₂ ≠ 0)
    (hsigma : sigma ≠ 0) :
    (nuggetMatrix (anisoSquaredExpGramMatrix lam beta₁ beta₂ ps) (sigma ^ 2)).PosDef :=
  posDef_nuggetMatrix_of_posSemidef (posSemidef_anisoSquaredExpGramMatrix ps hlam hβ₁ hβ₂)
    (sq_pos_of_ne_zero hsigma)

end GramMatrices

section CanonicalGaussianProcess

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- **Canonical squared-exponential Gaussian process law** on `V → ℝ` with mean function `m : V → ℝ`
and covariance kernel `squaredExpKernel lam beta` ($\lambda \ge 0$, $\beta \ne 0$). -/
noncomputable def squaredExpProcessLaw (m : V → ℝ) (lam beta : ℝ) (hlam : 0 ≤ lam)
    (hbeta : beta ≠ 0) : Measure (V → ℝ) :=
  gaussianProcessLaw m (squaredExpKernel lam beta) (isCovarianceKernel_squaredExpKernel hlam hbeta)

/-- Explicit `gaussianProcessLaw` representation of
`PaperLib.ProbabilityTheory.squaredExpProcessLaw`. -/
theorem squaredExpProcessLaw_def (m : V → ℝ) (lam beta : ℝ) (hlam : 0 ≤ lam) (hbeta : beta ≠ 0) :
    squaredExpProcessLaw m lam beta hlam hbeta =
      gaussianProcessLaw m (squaredExpKernel lam beta)
        (isCovarianceKernel_squaredExpKernel hlam hbeta) := by rfl

/-- `squaredExpProcessLaw m lam beta hlam hbeta` is a probability measure on `V → ℝ`. -/
instance instIsProbabilityMeasureSquaredExpProcessLaw (m : V → ℝ) (lam beta : ℝ) (hlam : 0 ≤ lam)
    (hbeta : beta ≠ 0) : IsProbabilityMeasure (squaredExpProcessLaw m lam beta hlam hbeta) := by
  rw [squaredExpProcessLaw_def]
  infer_instance

/-- Finite-dimensional marginal pushforward of `squaredExpProcessLaw` along `I.restrict`. -/
@[simp, grind =]
theorem map_restrict_squaredExpProcessLaw (m : V → ℝ) (lam beta : ℝ) (hlam : 0 ≤ lam)
    (hbeta : beta ≠ 0) (I : Finset V) :
    (squaredExpProcessLaw m lam beta hlam hbeta).map I.restrict =
      gaussianProjectiveFamily m (squaredExpKernel lam beta) I :=
  map_restrict_gaussianProcessLaw m (squaredExpKernel lam beta)
    (isCovarianceKernel_squaredExpKernel hlam hbeta) I

/-- Coordinate evaluation `(x, ω) ↦ ω x` under `squaredExpProcessLaw m lam beta hlam hbeta` is a
Gaussian stochastic process. -/
theorem isGaussianProcess_eval_squaredExpProcessLaw (m : V → ℝ) (lam beta : ℝ) (hlam : 0 ≤ lam)
    (hbeta : beta ≠ 0) :
    IsGaussianProcess (fun x (ω : V → ℝ) ↦ ω x) (squaredExpProcessLaw m lam beta hlam hbeta) :=
  isGaussianProcess_eval_gaussianProcessLaw m (squaredExpKernel lam beta)
    (isCovarianceKernel_squaredExpKernel hlam hbeta)

/-- Coordinate expectation under `squaredExpProcessLaw` equals `m x`. -/
@[simp]
theorem integral_eval_squaredExpProcessLaw (m : V → ℝ) (lam beta : ℝ) (hlam : 0 ≤ lam)
    (hbeta : beta ≠ 0) (x : V) :
    ∫ ω, ω x ∂squaredExpProcessLaw m lam beta hlam hbeta = m x :=
  integral_eval_gaussianProcessLaw m (squaredExpKernel lam beta)
    (isCovarianceKernel_squaredExpKernel hlam hbeta) x

/-- Coordinate covariance under `squaredExpProcessLaw` equals `squaredExpKernel lam beta x y`. -/
@[simp]
theorem covariance_eval_squaredExpProcessLaw (m : V → ℝ) (lam beta : ℝ) (hlam : 0 ≤ lam)
    (hbeta : beta ≠ 0) (x y : V) :
    cov[fun ω ↦ ω x, fun ω ↦ ω y; squaredExpProcessLaw m lam beta hlam hbeta] =
      squaredExpKernel lam beta x y :=
  covariance_eval_gaussianProcessLaw m (squaredExpKernel lam beta)
    (isCovarianceKernel_squaredExpKernel hlam hbeta) x y

/-- Coordinate variance under `squaredExpProcessLaw` equals the signal variance $\lambda$. -/
@[simp]
theorem variance_eval_squaredExpProcessLaw (m : V → ℝ) (lam beta : ℝ) (hlam : 0 ≤ lam)
    (hbeta : beta ≠ 0) (x : V) :
    Var[fun ω ↦ ω x; squaredExpProcessLaw m lam beta hlam hbeta] = lam := by
  rw [squaredExpProcessLaw_def, variance_eval_gaussianProcessLaw, squaredExpKernel_self]

end CanonicalGaussianProcess

/-! ### Cell-averaged and double cell-averaged 1D squared-exponential kernels -/

section CellAveraged

/-- Dimensionless 1D cell-averaged squared-exponential prediction kernel factor
`√(π / 2) * σ * (erf ((δ + 1 / 2) / (√2 * σ)) - erf ((δ - 1 / 2) / (√2 * σ)))`
with correlation-to-grid ratio `σ = ℓ / Δ` and normalized offset `δ = (x_* - x_m) / Δ`. -/
noncomputable def cellAvgSquaredExp1D (σ δ : ℝ) : ℝ :=
  Real.sqrt (Real.pi / 2) * σ *
    (TauCeti.Real.erf ((δ + 1 / 2) / (Real.sqrt 2 * σ)) -
      TauCeti.Real.erf ((δ - 1 / 2) / (Real.sqrt 2 * σ)))

/-- Defining equation for `PaperLib.ProbabilityTheory.cellAvgSquaredExp1D`. -/
theorem cellAvgSquaredExp1D_def (σ δ : ℝ) :
    cellAvgSquaredExp1D σ δ =
      Real.sqrt (Real.pi / 2) * σ *
        (TauCeti.Real.erf ((δ + 1 / 2) / (Real.sqrt 2 * σ)) -
          TauCeti.Real.erf ((δ - 1 / 2) / (Real.sqrt 2 * σ))) := by rfl

/-- Exact 1D cell-average integral of `squaredExpKernel (V := ℝ) 1 ℓ xs y` over
`[xm - Δ / 2, xm + Δ / 2]`. -/
theorem integral_squaredExpKernel_one_eq_cellAvg {ℓ Δ : ℝ} (hℓ : 0 < ℓ) (hΔ : 0 < Δ)
    (xm xs : ℝ) :
    Δ⁻¹ * ∫ y in (xm - Δ / 2)..(xm + Δ / 2), squaredExpKernel (V := ℝ) 1 ℓ xs y =
      cellAvgSquaredExp1D (ℓ / Δ) ((xs - xm) / Δ) := by
  let c : ℝ := Real.sqrt 2 * ℓ
  have hc2 : c ^ 2 = 2 * ℓ ^ 2 := by
    dsimp [c]
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
  let F : ℝ → ℝ := fun y ↦ -Real.sqrt (Real.pi / 2) * ℓ * TauCeti.Real.erf ((xs - y) / c)
  have hF : ∀ y : ℝ, HasDerivAt F (squaredExpKernel (V := ℝ) 1 ℓ xs y) y := by
    intro y
    have hlin : HasDerivAt (fun t : ℝ ↦ (xs - t) / c) (-1 / c) y := by
      simpa using ((hasDerivAt_const y xs).sub (hasDerivAt_id y)).div_const c
    have herf := (TauCeti.Real.hasDerivAt_erf ((xs - y) / c)).comp y hlin
    refine (herf.const_mul (-Real.sqrt (Real.pi / 2) * ℓ)).congr_deriv ?_
    rw [squaredExpKernel_real_eq, one_mul]
    have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
    have h2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hpi2 : Real.sqrt (Real.pi / 2) = Real.sqrt Real.pi / Real.sqrt 2 :=
      Real.sqrt_div Real.pi_pos.le 2
    have hsq : ((xs - y) / c) ^ 2 = (xs - y) ^ 2 / (2 * ℓ ^ 2) := by
      rw [div_pow, hc2]
    rw [hsq, hpi2]
    dsimp [c]
    field_simp [hpi.ne', h2.ne', hℓ.ne']
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hcont : Continuous fun y : ℝ ↦ squaredExpKernel (V := ℝ) 1 ℓ xs y :=
    continuous_squaredExpKernel_right 1 ℓ xs
  have hint :
      ∫ y in (xm - Δ / 2)..(xm + Δ / 2), squaredExpKernel (V := ℝ) 1 ℓ xs y =
        F (xm + Δ / 2) - F (xm - Δ / 2) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ ↦ hF y) (hcont.intervalIntegrable _ _)
  rw [hint, cellAvgSquaredExp1D_def]
  dsimp [F, c]
  have harg1 : (xs - (xm + Δ / 2)) / (Real.sqrt 2 * ℓ) =
      ((xs - xm) / Δ - 1 / 2) / (Real.sqrt 2 * (ℓ / Δ)) := by
    field_simp [hΔ.ne', hℓ.ne']
    ring
  have harg2 : (xs - (xm - Δ / 2)) / (Real.sqrt 2 * ℓ) =
      ((xs - xm) / Δ + 1 / 2) / (Real.sqrt 2 * (ℓ / Δ)) := by
    field_simp [hΔ.ne', hℓ.ne']
    ring
  rw [harg1, harg2]
  field_simp [hΔ.ne']
  ring

/-- Exact 1D cell-average integral of `squaredExpKernel (V := ℝ) lam ℓ xs y` over
`[xm - Δ / 2, xm + Δ / 2]`. -/
theorem integral_squaredExpKernel_eq_cellAvg {ℓ Δ : ℝ} (hℓ : 0 < ℓ) (hΔ : 0 < Δ)
    (lam xm xs : ℝ) :
    Δ⁻¹ * ∫ y in (xm - Δ / 2)..(xm + Δ / 2), squaredExpKernel (V := ℝ) lam ℓ xs y =
      lam * cellAvgSquaredExp1D (ℓ / Δ) ((xs - xm) / Δ) := by
  have hscale :
      (fun y : ℝ ↦ squaredExpKernel (V := ℝ) lam ℓ xs y) =
        fun y : ℝ ↦ lam * squaredExpKernel (V := ℝ) 1 ℓ xs y := by
    ext y
    simp only [squaredExpKernel_real_eq, one_mul]
  rw [hscale, intervalIntegral.integral_const_mul, mul_left_comm,
    integral_squaredExpKernel_one_eq_cellAvg hℓ hΔ xm xs]

/-- Dimensionless 1D double cell-averaged squared-exponential covariance factor with
correlation-to-grid ratio `σ = ℓ / Δ` and normalized cell-center offset `δ = (x_n - x_m) / Δ`. -/
noncomputable def doubleCellAvgSquaredExp1D (σ δ : ℝ) : ℝ :=
  Real.sqrt Real.pi * σ ^ 2 *
    (((δ + 1) / (Real.sqrt 2 * σ) * TauCeti.Real.erf ((δ + 1) / (Real.sqrt 2 * σ)) +
        (δ - 1) / (Real.sqrt 2 * σ) * TauCeti.Real.erf ((δ - 1) / (Real.sqrt 2 * σ))) +
      (1 / Real.sqrt Real.pi) *
        (Real.exp (-((δ + 1) ^ 2 / (2 * σ ^ 2))) +
         Real.exp (-((δ - 1) ^ 2 / (2 * σ ^ 2)))) -
      2 * (δ / (Real.sqrt 2 * σ) * TauCeti.Real.erf (δ / (Real.sqrt 2 * σ)) +
        (1 / Real.sqrt Real.pi) * Real.exp (-(δ ^ 2 / (2 * σ ^ 2)))))

/-- Defining equation for `PaperLib.ProbabilityTheory.doubleCellAvgSquaredExp1D`. -/
theorem doubleCellAvgSquaredExp1D_def (σ δ : ℝ) :
    doubleCellAvgSquaredExp1D σ δ =
      Real.sqrt Real.pi * σ ^ 2 *
        (((δ + 1) / (Real.sqrt 2 * σ) * TauCeti.Real.erf ((δ + 1) / (Real.sqrt 2 * σ)) +
            (δ - 1) / (Real.sqrt 2 * σ) * TauCeti.Real.erf ((δ - 1) / (Real.sqrt 2 * σ))) +
          (1 / Real.sqrt Real.pi) *
            (Real.exp (-((δ + 1) ^ 2 / (2 * σ ^ 2))) +
             Real.exp (-((δ - 1) ^ 2 / (2 * σ ^ 2)))) -
          2 * (δ / (Real.sqrt 2 * σ) * TauCeti.Real.erf (δ / (Real.sqrt 2 * σ)) +
            (1 / Real.sqrt Real.pi) * Real.exp (-(δ ^ 2 / (2 * σ ^ 2))))) := by rfl

private lemma integral_erf_affine {a b c d : ℝ} (hc : c ≠ 0) :
    ∫ x in a..b, TauCeti.Real.erf (c * x + d) =
      c⁻¹ * (Real.erfPrimitive (c * b + d) - Real.erfPrimitive (c * a + d)) := by
  have hF : ∀ x : ℝ,
      HasDerivAt (fun t ↦ c⁻¹ * Real.erfPrimitive (c * t + d)) (TauCeti.Real.erf (c * x +
        d)) x := by
    intro x
    have hlin : HasDerivAt (fun t : ℝ ↦ c * t + d) c x := by
      simpa using ((hasDerivAt_id x).const_mul c).add_const d
    have hcomp := (Real.hasDerivAt_erfPrimitive (c * x + d)).comp x hlin
    refine (hcomp.const_mul c⁻¹).congr_deriv ?_
    field_simp [hc]
  have hcont : Continuous fun x : ℝ ↦ TauCeti.Real.erf (c * x + d) :=
    TauCeti.Real.continuous_erf.comp (by fun_prop)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hF x)
    (hcont.intervalIntegrable a b)]
  ring

/-- Exact 1D double cell-average integral of `cellAvgSquaredExp1D σ ((x - xm) / Δ)` over
`[xn - Δ / 2, xn + Δ / 2]`. -/
theorem integral_cellAvgSquaredExp1D_eq_doubleCellAvg {σ Δ : ℝ} (hσ : 0 < σ) (hΔ : 0 < Δ)
    (xm xn : ℝ) :
    Δ⁻¹ * ∫ x in (xn - Δ / 2)..(xn + Δ / 2), cellAvgSquaredExp1D σ ((x - xm) / Δ) =
      doubleCellAvgSquaredExp1D σ ((xn - xm) / Δ) := by
  let c : ℝ := (Real.sqrt 2 * σ * Δ)⁻¹
  have hc : c ≠ 0 := by positivity
  let d1 : ℝ := (1 / 2 - xm / Δ) / (Real.sqrt 2 * σ)
  let d2 : ℝ := (-1 / 2 - xm / Δ) / (Real.sqrt 2 * σ)
  have h1 : ∀ x : ℝ,
      TauCeti.Real.erf (((x - xm) / Δ + 1 / 2) / (Real.sqrt 2 * σ)) =
        TauCeti.Real.erf (c * x + d1) := by
    intro x
    congr 1
    dsimp [c, d1]
    field_simp [hΔ.ne', hσ.ne']
    ring
  have h2 : ∀ x : ℝ,
      TauCeti.Real.erf (((x - xm) / Δ - 1 / 2) / (Real.sqrt 2 * σ)) =
        TauCeti.Real.erf (c * x + d2) := by
    intro x
    congr 1
    dsimp [c, d2]
    field_simp [hΔ.ne', hσ.ne']
    ring
  have hint1 : IntervalIntegrable (fun x : ℝ ↦ TauCeti.Real.erf (c * x + d1))
      MeasureTheory.volume (xn - Δ / 2) (xn + Δ / 2) :=
    (TauCeti.Real.continuous_erf.comp (by fun_prop : Continuous fun x : ℝ ↦ c * x +
      d1)).intervalIntegrable
      _ _
  have hint2 : IntervalIntegrable (fun x : ℝ ↦ TauCeti.Real.erf (c * x + d2))
      MeasureTheory.volume (xn - Δ / 2) (xn + Δ / 2) :=
    (TauCeti.Real.continuous_erf.comp (by fun_prop : Continuous fun x : ℝ ↦ c * x +
      d2)).intervalIntegrable
      _ _
  simp_rw [cellAvgSquaredExp1D_def, h1, h2]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hint1 hint2,
    integral_erf_affine hc, integral_erf_affine hc]
  let δ : ℝ := (xn - xm) / Δ
  have hp1 : c * (xn + Δ / 2) + d1 = (δ + 1) / (Real.sqrt 2 * σ) := by
    dsimp [c, d1, δ]; field_simp [hΔ.ne', hσ.ne']; ring
  have hm1 : c * (xn - Δ / 2) + d1 = δ / (Real.sqrt 2 * σ) := by
    dsimp [c, d1, δ]; field_simp [hΔ.ne', hσ.ne']; ring
  have hp2 : c * (xn + Δ / 2) + d2 = δ / (Real.sqrt 2 * σ) := by
    dsimp [c, d2, δ]; field_simp [hΔ.ne', hσ.ne']; ring
  have hm2 : c * (xn - Δ / 2) + d2 = (δ - 1) / (Real.sqrt 2 * σ) := by
    dsimp [c, d2, δ]; field_simp [hΔ.ne', hσ.ne']; ring
  rw [hp1, hm1, hp2, hm2]
  simp only [doubleCellAvgSquaredExp1D_def, Real.erfPrimitive_def]
  dsimp [δ]
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have h2pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hpi2 : Real.sqrt (Real.pi / 2) = Real.sqrt Real.pi / Real.sqrt 2 :=
    Real.sqrt_div Real.pi_pos.le 2
  have hsq1 : (((xn - xm) / Δ + 1) / (Real.sqrt 2 * σ)) ^ 2 =
      ((xn - xm) / Δ + 1) ^ 2 / (2 * σ ^ 2) := by
    rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]
  have hsq2 : (((xn - xm) / Δ - 1) / (Real.sqrt 2 * σ)) ^ 2 =
      ((xn - xm) / Δ - 1) ^ 2 / (2 * σ ^ 2) := by
    rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]
  have hsq0 : ((xn - xm) / Δ / (Real.sqrt 2 * σ)) ^ 2 =
      ((xn - xm) / Δ) ^ 2 / (2 * σ ^ 2) := by
    rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]
  rw [hpi2, hsq1, hsq2, hsq0]
  dsimp [c]
  field_simp [hΔ.ne', hσ.ne', h2pos.ne', hpi.ne']
  ring

/-- Symmetry of `doubleCellAvgSquaredExp1D` under sign reversal of the offset `δ`. -/
theorem doubleCellAvgSquaredExp1D_neg (σ δ : ℝ) :
    doubleCellAvgSquaredExp1D σ (-δ) = doubleCellAvgSquaredExp1D σ δ := by
  simp only [doubleCellAvgSquaredExp1D_def]
  have ha : (-δ + 1) / (Real.sqrt 2 * σ) = -((δ - 1) / (Real.sqrt 2 * σ)) := by ring
  have hb : (-δ - 1) / (Real.sqrt 2 * σ) = -((δ + 1) / (Real.sqrt 2 * σ)) := by ring
  have hc : -δ / (Real.sqrt 2 * σ) = -(δ / (Real.sqrt 2 * σ)) := by ring
  rw [ha, hb, hc, TauCeti.Real.erf_neg, TauCeti.Real.erf_neg, TauCeti.Real.erf_neg]
  have hs1 : (-δ + 1) ^ 2 = (δ - 1) ^ 2 := by ring
  have hs2 : (-δ - 1) ^ 2 = (δ + 1) ^ 2 := by ring
  have hs0 : (-δ) ^ 2 = δ ^ 2 := by ring
  rw [hs1, hs2, hs0]
  ring

/-- Diagonal value `doubleCellAvgSquaredExp1D σ 0` at zero cell offset. -/
theorem doubleCellAvgSquaredExp1D_zero (σ : ℝ) :
    doubleCellAvgSquaredExp1D σ 0 =
      2 * Real.sqrt Real.pi * σ ^ 2 *
        (1 / (Real.sqrt 2 * σ) * TauCeti.Real.erf (1 / (Real.sqrt 2 * σ)) +
          (1 / Real.sqrt Real.pi) * (Real.exp (-(1 / (2 * σ ^ 2))) - 1)) := by
  simp only [doubleCellAvgSquaredExp1D_def]
  have h1 : (0 - 1 : ℝ) / (Real.sqrt 2 * σ) = -(1 / (Real.sqrt 2 * σ)) := by ring
  rw [h1, TauCeti.Real.erf_neg]
  norm_num
  ring

/-- Closed-form second spatial derivative `∂²/∂x_*²` of the 1D cell-averaged squared-exponential
kernel `cellAvgSquaredExp1D (ℓ / Δ) ((x_* - x_m) / Δ)` with `σ = ℓ / Δ` and
`δ = (x_* - x_m) / Δ`. -/
noncomputable def secondDerivCellAvgSquaredExp1D (ℓ σ δ : ℝ) : ℝ :=
  (1 / ℓ ^ 2) *
    ((δ - 1 / 2) * Real.exp (-((δ - 1 / 2) ^ 2 / (2 * σ ^ 2))) -
      (δ + 1 / 2) * Real.exp (-((δ + 1 / 2) ^ 2 / (2 * σ ^ 2))))

/-- Defining equation for `PaperLib.ProbabilityTheory.secondDerivCellAvgSquaredExp1D`. -/
theorem secondDerivCellAvgSquaredExp1D_def (ℓ σ δ : ℝ) :
    secondDerivCellAvgSquaredExp1D ℓ σ δ =
      (1 / ℓ ^ 2) *
        ((δ - 1 / 2) * Real.exp (-((δ - 1 / 2) ^ 2 / (2 * σ ^ 2))) -
          (δ + 1 / 2) * Real.exp (-((δ + 1 / 2) ^ 2 / (2 * σ ^ 2)))) := by rfl

/-- First spatial derivative of `xs ↦ cellAvgSquaredExp1D (ℓ / Δ) ((xs - xm) / Δ)` equals the
scaled difference of squared-exponential kernel evaluations at the cell faces. -/
theorem hasDerivAt_cellAvgSquaredExp1D {ℓ Δ : ℝ} (hℓ : 0 < ℓ) (hΔ : 0 < Δ) (xm xs : ℝ) :
    HasDerivAt (fun t : ℝ ↦ cellAvgSquaredExp1D (ℓ / Δ) ((t - xm) / Δ))
      ((1 / Δ) *
        (Real.exp (-(((xs - xm) / Δ + 1 / 2) ^ 2 / (2 * (ℓ / Δ) ^ 2))) -
          Real.exp (-(((xs - xm) / Δ - 1 / 2) ^ 2 / (2 * (ℓ / Δ) ^ 2))))) xs := by
  let c : ℝ := Real.sqrt 2 * (ℓ / Δ)
  have hc2 : c ^ 2 = 2 * (ℓ / Δ) ^ 2 := by
    dsimp [c]
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
  have hp : HasDerivAt (fun t : ℝ ↦ ((t - xm) / Δ + 1 / 2) / c) (1 / (Δ * c)) xs := by
    have h1 : HasDerivAt (fun t : ℝ ↦ (t - xm) / Δ + 1 / 2) (1 / Δ) xs := by
      simpa using (((hasDerivAt_id xs).sub_const xm).div_const Δ).add_const (1 / 2 : ℝ)
    refine h1.div_const c |>.congr_deriv ?_
    ring
  have hm : HasDerivAt (fun t : ℝ ↦ ((t - xm) / Δ - 1 / 2) / c) (1 / (Δ * c)) xs := by
    have h1 : HasDerivAt (fun t : ℝ ↦ (t - xm) / Δ - 1 / 2) (1 / Δ) xs := by
      simpa using (((hasDerivAt_id xs).sub_const xm).div_const Δ).sub_const (1 / 2 : ℝ)
    refine h1.div_const c |>.congr_deriv ?_
    ring
  have hd := ((TauCeti.Real.hasDerivAt_erf _).comp xs hp).sub
    ((TauCeti.Real.hasDerivAt_erf _).comp xs hm)
  simp only [cellAvgSquaredExp1D_def]
  refine (hd.const_mul (Real.sqrt (Real.pi / 2) * (ℓ / Δ))).congr_deriv ?_
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have h2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hpi2 : Real.sqrt (Real.pi / 2) = Real.sqrt Real.pi / Real.sqrt 2 :=
    Real.sqrt_div Real.pi_pos.le 2
  have hsqp : (((xs - xm) / Δ + 1 / 2) / c) ^ 2 =
      ((xs - xm) / Δ + 1 / 2) ^ 2 / (2 * (ℓ / Δ) ^ 2) := by
    rw [div_pow, hc2]
  have hsqm : (((xs - xm) / Δ - 1 / 2) / c) ^ 2 =
      ((xs - xm) / Δ - 1 / 2) ^ 2 / (2 * (ℓ / Δ) ^ 2) := by
    rw [div_pow, hc2]
  rw [hsqp, hsqm, hpi2]
  dsimp [c]
  field_simp [hΔ.ne', hℓ.ne', hpi.ne', h2.ne']
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

/-- Second spatial derivative of `xs ↦ cellAvgSquaredExp1D (ℓ / Δ) ((xs - xm) / Δ)` equals
`secondDerivCellAvgSquaredExp1D ℓ (ℓ / Δ) ((xs - xm) / Δ)`. -/
theorem hasDerivAt_deriv_cellAvgSquaredExp1D {ℓ Δ : ℝ} (hℓ : 0 < ℓ) (hΔ : 0 < Δ)
    (xm xs : ℝ) :
    HasDerivAt
      (fun t : ℝ ↦ deriv (fun s : ℝ ↦ cellAvgSquaredExp1D (ℓ / Δ) ((s - xm) / Δ)) t)
      (secondDerivCellAvgSquaredExp1D ℓ (ℓ / Δ) ((xs - xm) / Δ)) xs := by
  have heq : (fun t : ℝ ↦ deriv (fun s : ℝ ↦ cellAvgSquaredExp1D (ℓ / Δ) ((s - xm) / Δ)) t) =
      fun t : ℝ ↦ (1 / Δ) *
        (Real.exp (-(((t - xm) / Δ + 1 / 2) ^ 2 / (2 * (ℓ / Δ) ^ 2))) -
          Real.exp (-(((t - xm) / Δ - 1 / 2) ^ 2 / (2 * (ℓ / Δ) ^ 2)))) :=
    funext fun t ↦ (hasDerivAt_cellAvgSquaredExp1D hℓ hΔ xm t).deriv
  rw [heq]
  let σ : ℝ := ℓ / Δ
  have hp_in : HasDerivAt (fun t : ℝ ↦ -(((t - xm) / Δ + 1 / 2) ^ 2 / (2 * σ ^ 2)))
      (-(2 * ((xs - xm) / Δ + 1 / 2) * (1 / Δ) / (2 * σ ^ 2))) xs := by
    have hlin : HasDerivAt (fun t : ℝ ↦ (t - xm) / Δ + 1 / 2) (1 / Δ) xs := by
      simpa using (((hasDerivAt_id xs).sub_const xm).div_const Δ).add_const (1 / 2 : ℝ)
    exact (((hasDerivAt_pow 2 ((xs - xm) / Δ + 1 / 2)).comp xs hlin).div_const
      (2 * σ ^ 2)).fun_neg.congr_deriv (by ring)
  have hm_in : HasDerivAt (fun t : ℝ ↦ -(((t - xm) / Δ - 1 / 2) ^ 2 / (2 * σ ^ 2)))
      (-(2 * ((xs - xm) / Δ - 1 / 2) * (1 / Δ) / (2 * σ ^ 2))) xs := by
    have hlin : HasDerivAt (fun t : ℝ ↦ (t - xm) / Δ - 1 / 2) (1 / Δ) xs := by
      simpa using (((hasDerivAt_id xs).sub_const xm).div_const Δ).sub_const (1 / 2 : ℝ)
    exact (((hasDerivAt_pow 2 ((xs - xm) / Δ - 1 / 2)).comp xs hlin).div_const
      (2 * σ ^ 2)).fun_neg.congr_deriv (by ring)
  refine ((hp_in.exp.sub hm_in.exp).const_mul (1 / Δ)).congr_deriv ?_
  rw [secondDerivCellAvgSquaredExp1D_def]
  dsimp [σ]
  field_simp [hΔ.ne', hℓ.ne']
  ring

end CellAveraged

/-! ### Parameter sharpness and concrete planar witness -/

section Witnesses

/-- **Sharpness of $\beta \ne 0$:** on any nontrivial carrier `V` equipped with `Norm` and `Sub`,
`squaredExpKernel lam 0` is constant and therefore not strictly positive definite for any
$\lambda \in \mathbb{R}$. -/
theorem not_isStrictlyPosDef_squaredExpKernel_zero {V : Type*} [Norm V] [Sub V] [Nontrivial V]
    (lam : ℝ) : ¬ Matrix.IsStrictlyPosDef (squaredExpKernel lam 0 : V → V → ℝ) := by
  have heq : (squaredExpKernel lam 0 : V → V → ℝ) = fun _ _ : V ↦ lam := by
    ext x y
    exact squaredExpKernel_zero_right lam x y
  exact heq ▸ Matrix.not_isStrictlyPosDef_const lam

/-- **Sharpness of $\lambda > 0$:** on any seminormed additive commutative group `V`, if
$\lambda \le 0$, then `squaredExpKernel lam beta` is not strictly positive definite for any
$\beta \in \mathbb{R}$. -/
theorem not_isStrictlyPosDef_squaredExpKernel_of_nonpos {V : Type*} [SeminormedAddCommGroup V]
    {lam : ℝ} (hlam : lam ≤ 0) (beta : ℝ) :
    ¬ Matrix.IsStrictlyPosDef (squaredExpKernel lam beta : V → V → ℝ) := fun hK ↦
  not_lt_of_ge hlam (by simpa using hK.diag_pos (0 : V))

/-- **Sharpness of $\lambda \ge 0$ (`IsCovarianceKernel`):** on any seminormed additive commutative
group `V`, if $\lambda < 0$, then `squaredExpKernel lam beta` is not a covariance kernel for any
$\beta \in \mathbb{R}$. -/
theorem not_isCovarianceKernel_squaredExpKernel_neg {V : Type*} [SeminormedAddCommGroup V]
    {lam : ℝ} (hlam : lam < 0) (beta : ℝ) :
    ¬ IsCovarianceKernel (squaredExpKernel lam beta : V → V → ℝ) := fun hK ↦
  not_le_of_gt hlam (by simpa using hK.diag_nonneg (0 : V))

/-- **Sharpness of $\lambda \ge 0$ (`Matrix.PosSemidef`):** on any seminormed additive commutative
group `V`, if $\lambda < 0$, then `squaredExpKernel lam beta` is not positive semidefinite for any
$\beta \in \mathbb{R}$. -/
theorem not_posSemidef_squaredExpKernel_neg {V : Type*} [SeminormedAddCommGroup V]
    {lam : ℝ} (hlam : lam < 0) (beta : ℝ) :
    ¬ Matrix.PosSemidef (squaredExpKernel lam beta : V → V → ℝ) := fun hK ↦
  not_isCovarianceKernel_squaredExpKernel_neg hlam beta (IsCovarianceKernel.of_posSemidef hK)

private theorem exists_nontrivial_squaredExpGramMatrix_witness :
    ∃ xs : Fin 2 → EuclideanSpace ℝ (Fin 2),
      Function.Injective xs ∧
      0 < squaredExpGramMatrix 1 1 xs 0 1 ∧
      squaredExpGramMatrix 1 1 xs 0 1 < 1 ∧
      (squaredExpGramMatrix 1 1 xs).PosDef ∧
      0 < (squaredExpGramMatrix 1 1 xs).det ∧
      (squaredExpGramMatrix 1 1 xs).det = 1 - Real.exp (-1) := by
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
  have h01 : squaredExpGramMatrix 1 1 xs 0 1 = Real.exp (-1 / 2) := by
    simp only [squaredExpGramMatrix_apply, squaredExpKernel_apply, xs, Matrix.cons_val_zero,
      Matrix.cons_val_one, hnorm]
    ring_nf
  have h10 : squaredExpGramMatrix 1 1 xs 1 0 = Real.exp (-1 / 2) := by
    rw [squaredExpGramMatrix_apply, squaredExpKernel_comm, ← squaredExpGramMatrix_apply, h01]
  refine ⟨xs, hxs, ?_, ?_, posDef_squaredExpGramMatrix hxs zero_lt_one one_ne_zero,
    det_squaredExpGramMatrix_pos hxs zero_lt_one one_ne_zero, ?_⟩
  · rw [h01]; exact Real.exp_pos _
  · rw [h01]; exact Real.exp_lt_one_iff.mpr (by norm_num)
  · rw [Matrix.det_fin_two, squaredExpGramMatrix_diag, squaredExpGramMatrix_diag, h01, h10,
      ← Real.exp_add]
    ring_nf

private theorem exists_cellAvg_witness :
    0 < cellAvgSquaredExp1D 1 0 ∧
    0 < doubleCellAvgSquaredExp1D 1 0 ∧
    doubleCellAvgSquaredExp1D 1 (-1) = doubleCellAvgSquaredExp1D 1 1 := by
  have hpos_cell : ∀ x : ℝ, 0 < cellAvgSquaredExp1D 1 x := fun x ↦ by
    rw [cellAvgSquaredExp1D_def]
    refine mul_pos (mul_pos (Real.sqrt_pos.mpr (by positivity)) one_pos) ?_
    refine sub_pos.mpr (TauCeti.Real.strictMono_erf ?_)
    exact div_lt_div_of_pos_right (by linarith) (by positivity)
  have hcont_cell : Continuous fun x : ℝ ↦ cellAvgSquaredExp1D 1 x := by
    simp only [cellAvgSquaredExp1D_def]
    exact continuous_const.mul
      ((TauCeti.Real.continuous_erf.comp (by fun_prop)).sub
        (TauCeti.Real.continuous_erf.comp (by fun_prop)))
  have hpos_double : 0 < doubleCellAvgSquaredExp1D 1 0 := by
    have hEq := integral_cellAvgSquaredExp1D_eq_doubleCellAvg zero_lt_one zero_lt_one 0 0
    norm_num at hEq
    rw [← hEq]
    exact intervalIntegral.integral_pos (by norm_num) hcont_cell.continuousOn
      (fun x _ ↦ (hpos_cell x).le)
      ⟨0, ⟨by norm_num, by norm_num⟩, hpos_cell 0⟩
  exact ⟨hpos_cell 0, hpos_double, doubleCellAvgSquaredExp1D_neg 1 1⟩

end Witnesses

end PaperLib.ProbabilityTheory
