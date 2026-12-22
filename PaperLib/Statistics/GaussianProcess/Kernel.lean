/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PositiveDefinite.StrictPosDef
public import PaperLib.Statistics.Bayesian.OrdinaryKriging
public import Mathlib.Analysis.Matrix.Order

import PaperLib.Statistics.Bayesian.RidgePrecision
import PaperLib.Statistics.GaussianProcess.SquaredExponential
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Matrix.QuadraticBounds

/-!
# Anisotropic Gaussian RBF Kernels, Loewner Dominance, and Kriging Schur Bounds

Anisotropic Gaussian radial basis function (RBF) kernels, strict positive definiteness,
Loewner reproducing-kernel inclusion and sharp 1D non-inclusion, variational Loewner inverse
inequalities, Kriging Schur-complement variance bounds, scale- and noise-uniform Stochastic
Kriging predictor bounds, and uniform compact-box coercivity.

## Main declarations

* `ProbabilityTheory.gaussianRBFKernel`, `ProbabilityTheory.gaussianRBFKernel_def`,
  `ProbabilityTheory.gaussianRBFKernel_self`, `ProbabilityTheory.gaussianRBFKernel_symm`,
  `ProbabilityTheory.gaussianRBFKernel_pos`, `ProbabilityTheory.gaussianRBFKernel_le_one`,
  `ProbabilityTheory.gaussianRBFKernel_lt_one_of_ne`: anisotropic Gaussian RBF kernel and basic
  pointwise bounds.
* `ProbabilityTheory.isStrictlyPosDef_gaussianRBFKernel`,
  `ProbabilityTheory.posDef_gaussianRBFKernel_submatrix`,
  `ProbabilityTheory.posSemidef_gaussianRBFKernel`: strict positive definiteness, nodal positive
  definiteness, and positive semidefiniteness.
* `ProbabilityTheory.posSemidef_sub_gaussianRBFKernel_of_le`,
  `ProbabilityTheory.not_posSemidef_sub_gaussianRBFKernel_one_of_lt`,
  `ProbabilityTheory.not_posSemidef_sub_gaussianRBFKernel_of_lt`: Loewner inclusion and sharp
  1D/multivariate non-inclusion.
* `ProbabilityTheory.dotProduct_inv_mulVec_le_of_le`,
  `ProbabilityTheory.inv_posSemidef_sub_inv_of_le`,
  `ProbabilityTheory.simpleKrigingVar_le_of_add_posSemidef`,
  `ProbabilityTheory.simpleKrigingVar_le_krigingVariance`,
  `ProbabilityTheory.ones_dotProduct_add_inv_le`,
  `ProbabilityTheory.krigingVariance_pos_of_add_posSemidef`: variational Loewner inverse
  monotonicity and Kriging Schur variance bounds.
* `ProbabilityTheory.abs_ordinaryKrigingMean_add_diagonal_le`,
  `ProbabilityTheory.abs_krigingMean_add_diagonal_le`,
  `ProbabilityTheory.abs_krigingMean_smul_add_diagonal_le`,
  `ProbabilityTheory.exists_pos_coercivity_on_compact_box`: uniform Stochastic Kriging mean bounds
  and compact-box kernel coercivity.

## References

* H. Wendland, *Scattered Data Approximation*, Cambridge University Press, 2004,
  doi:10.1017/cbo9780511617539.
* M. L. Stein, *Interpolation of Spatial Data: Some Theory for Kriging*, Springer, 1999,
  ISBN 0-387-98629-4.
* C. E. Rasmussen and C. K. I. Williams, *Gaussian Processes for Machine Learning*, MIT Press,
  2006, ISBN 978-0-262-18253-9.
* A. D. Bull, *Convergence rates of efficient global optimization algorithms*, J. Mach. Learn.
  Res. 12 (2011), 2879--2904, doi:10.48550/arxiv.1101.3501.
-/

public section

open Filter MeasureTheory Set
open scoped ComplexConjugate ComplexOrder Matrix MatrixOrder Real Topology

namespace ProbabilityTheory

/-! ### 1. Anisotropic Gaussian RBF kernel and strict positive definiteness -/

section GaussianRBFKernel

/-- Anisotropic Gaussian radial basis function (RBF) kernel
$k_\varphi(x, y) = \exp\bigl(-\sum_{j \in \iota} \varphi_j (x_j - y_j)^2\bigr)$ on
$\mathbb{R}^\iota$ with inverse-squared-lengthscale weights $\varphi : \iota \to \mathbb{R}$. -/
@[expose] noncomputable def gaussianRBFKernel {ι : Type*} [Fintype ι] (φ : ι → ℝ)
    (x y : ι → ℝ) : ℝ :=
  Real.exp (-∑ j : ι, φ j * (x j - y j) ^ 2)

/-- Unfolding equation for `ProbabilityTheory.gaussianRBFKernel`. -/
lemma gaussianRBFKernel_def {ι : Type*} [Fintype ι] (φ : ι → ℝ) (x y : ι → ℝ) :
    gaussianRBFKernel φ x y = Real.exp (-∑ j : ι, φ j * (x j - y j) ^ 2) := rfl

/-- On the diagonal $x = y$, the anisotropic Gaussian RBF kernel equals $1$. -/
@[simp, grind =]
lemma gaussianRBFKernel_self {ι : Type*} [Fintype ι] (φ : ι → ℝ) (x : ι → ℝ) :
    gaussianRBFKernel φ x x = 1 := by
  simp [gaussianRBFKernel_def]

/-- At zero lengthscale weights $\varphi = 0$, the anisotropic Gaussian RBF kernel is $1$. -/
@[simp, grind =]
lemma gaussianRBFKernel_zero {ι : Type*} [Fintype ι] (x y : ι → ℝ) :
    gaussianRBFKernel 0 x y = 1 := by
  simp [gaussianRBFKernel_def]

/-- Symmetry of the anisotropic Gaussian RBF kernel: $k_\varphi(x, y) = k_\varphi(y, x)$. -/
lemma gaussianRBFKernel_symm {ι : Type*} [Fintype ι] (φ : ι → ℝ) (x y : ι → ℝ) :
    gaussianRBFKernel φ x y = gaussianRBFKernel φ y x := by
  simp only [gaussianRBFKernel_def]
  congr 2; exact Finset.sum_congr rfl fun j _ ↦ by rw [sub_sq_comm]

/-- Strict positivity of the anisotropic Gaussian RBF kernel: $0 < k_\varphi(x, y)$. -/
lemma gaussianRBFKernel_pos {ι : Type*} [Fintype ι] (φ : ι → ℝ) (x y : ι → ℝ) :
    0 < gaussianRBFKernel φ x y := by
  rw [gaussianRBFKernel_def]; exact Real.exp_pos _

/-- When $\varphi_j \ge 0$ for all $j$, $k_\varphi(x, y) \le 1$. -/
lemma gaussianRBFKernel_le_one {ι : Type*} [Fintype ι] {φ : ι → ℝ} (hφ : ∀ j, 0 ≤ φ j)
    (x y : ι → ℝ) :
    gaussianRBFKernel φ x y ≤ 1 := by
  rw [gaussianRBFKernel_def, Real.exp_le_one_iff, neg_nonpos]
  exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hφ j) (sq_nonneg _)

/-- When $\varphi_j > 0$ for all $j$ and $x \ne y$, $k_\varphi(x, y) < 1$. -/
lemma gaussianRBFKernel_lt_one_of_ne {ι : Type*} [Fintype ι] {φ : ι → ℝ}
    (hφ : ∀ j, 0 < φ j) {x y : ι → ℝ} (hne : x ≠ y) :
    gaussianRBFKernel φ x y < 1 := by
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hne
  have hterm : 0 < φ j₀ * (x j₀ - y j₀) ^ 2 :=
    mul_pos (hφ j₀) (sq_pos_of_ne_zero (sub_ne_zero.mpr hj₀))
  have hsum : 0 < ∑ j : ι, φ j * (x j - y j) ^ 2 :=
    lt_of_lt_of_le hterm <| Finset.single_le_sum
      (f := fun j : ι ↦ φ j * (x j - y j) ^ 2)
      (fun j _ ↦ mul_nonneg (hφ j).le (sq_nonneg _)) (Finset.mem_univ j₀)
  rw [gaussianRBFKernel_def, Real.exp_lt_one_iff]; linarith

private lemma gaussianRBFKernel_eq_prod {ι : Type*} [Fintype ι] (φ : ι → ℝ) (x y : ι → ℝ) :
    gaussianRBFKernel φ x y = ∏ j : ι, Real.exp (-(φ j * (x j - y j) ^ 2)) := by
  rw [gaussianRBFKernel_def, ← Finset.sum_neg_distrib, Real.exp_sum]

private noncomputable def sqrtScaleToEuclidean {ι : Type*} (φ : ι → ℝ)
    (x : ι → ℝ) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (fun j ↦ Real.sqrt (φ j) * x j)

private lemma norm_sq_sqrtScaleToEuclidean_sub {ι : Type*} [Fintype ι] {φ : ι → ℝ}
    (hφ : ∀ j, 0 ≤ φ j) (x y : ι → ℝ) :
    ‖sqrtScaleToEuclidean φ x - sqrtScaleToEuclidean φ y‖ ^ 2 =
      ∑ j : ι, φ j * (x j - y j) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  change |Real.sqrt (φ j) * x j - Real.sqrt (φ j) * y j| ^ 2 = φ j * (x j - y j) ^ 2
  rw [sq_abs, show (Real.sqrt (φ j) * x j - Real.sqrt (φ j) * y j) ^ 2 =
    (Real.sqrt (φ j)) ^ 2 * (x j - y j) ^ 2 by ring, Real.sq_sqrt (hφ j)]

private lemma injective_sqrtScaleToEuclidean {ι : Type*} {φ : ι → ℝ}
    (hφ : ∀ j, 0 < φ j) : Function.Injective (sqrtScaleToEuclidean φ) := by
  intro x y hxy; ext j
  exact mul_left_cancel₀ (Real.sqrt_ne_zero'.mpr (hφ j)) (congrFun (congrArg WithLp.ofLp hxy) j)

private lemma squaredExpKernel_sqrtScaleToEuclidean {ι : Type*} [Fintype ι] {φ : ι → ℝ}
    (hφ : ∀ j, 0 ≤ φ j) :
    (fun x y : ι → ℝ ↦
      PaperLib.ProbabilityTheory.squaredExpKernel (V := EuclideanSpace ℝ ι) 1 (Real.sqrt 2)⁻¹
        (sqrtScaleToEuclidean φ x) (sqrtScaleToEuclidean φ y)) =
      gaussianRBFKernel φ := by
  ext x y
  rw [PaperLib.ProbabilityTheory.squaredExpKernel_apply,
    norm_sq_sqrtScaleToEuclidean_sub hφ, gaussianRBFKernel_def, one_mul]
  congr 1
  have hden : 2 * ((Real.sqrt 2)⁻¹) ^ 2 = 1 := by
    rw [inv_pow, Real.sq_sqrt zero_le_two]
    norm_num
  rw [hden, div_one]

/-- **Strict positive definiteness of the anisotropic Gaussian RBF kernel**: if $\varphi_j > 0$
for all $j \in \iota$, then `gaussianRBFKernel φ` is strictly positive definite on
$\mathbb{R}^\iota$. -/
theorem isStrictlyPosDef_gaussianRBFKernel {ι : Type*} [Fintype ι] {φ : ι → ℝ}
    (hφ : ∀ j, 0 < φ j) :
    Matrix.IsStrictlyPosDef (gaussianRBFKernel φ) := by
  have hpull := (PaperLib.ProbabilityTheory.isStrictlyPosDef_squaredExpKernel
    (V := EuclideanSpace ℝ ι) zero_lt_one (inv_ne_zero (Real.sqrt_ne_zero'.mpr zero_lt_two))
    ).comp_injective (injective_sqrtScaleToEuclidean hφ)
  exact (squaredExpKernel_sqrtScaleToEuclidean fun j ↦ (hφ j).le) ▸ hpull

/-- Any finite nodal Gram matrix of `gaussianRBFKernel φ` at pairwise distinct points
(`Function.Injective x`) is positive definite when $\varphi_j > 0$. -/
theorem posDef_gaussianRBFKernel_submatrix {ι I : Type*} [Fintype ι] [Finite I]
    {φ : ι → ℝ} (hφ : ∀ j, 0 < φ j) {x : I → (ι → ℝ)} (hx : Function.Injective x) :
    (Matrix.of fun i j : I ↦ gaussianRBFKernel φ (x i) (x j)).PosDef :=
  (isStrictlyPosDef_gaussianRBFKernel hφ).posDef_submatrix hx

/-- The anisotropic Gaussian RBF kernel is positive semidefinite whenever $\varphi_j \ge 0$ for all
$j \in \iota$. -/
theorem posSemidef_gaussianRBFKernel {ι : Type*} [Fintype ι] {φ : ι → ℝ}
    (hφ : ∀ j, 0 ≤ φ j) :
    Matrix.PosSemidef (gaussianRBFKernel φ) := by
  have hpsd := (PaperLib.ProbabilityTheory.posSemidef_squaredExpKernel
    (V := EuclideanSpace ℝ ι) zero_le_one
    (inv_ne_zero (Real.sqrt_ne_zero'.mpr zero_lt_two))).submatrix (sqrtScaleToEuclidean φ)
  exact (squaredExpKernel_sqrtScaleToEuclidean hφ) ▸ hpsd

end GaussianRBFKernel

/-! ### 2. Loewner RKHS inclusion and sharp 1D non-inclusion -/

section LoewnerGaussianRBF

private lemma integrable_cexp_I_mul_exp_neg {φ : ℝ} (hφ : 0 < φ) (r : ℝ) :
    Integrable (fun ξ : ℝ ↦
      Complex.exp (Complex.I * (r : ℂ) * (ξ : ℂ)) *
        ((Real.exp (-(4 * φ)⁻¹ * ξ ^ 2) : ℝ) : ℂ)) := by
  have hnorm (ξ : ℝ) : ‖Complex.exp (Complex.I * (r : ℂ) * (ξ : ℂ)) *
      ((Real.exp (-(4 * φ)⁻¹ * ξ ^ 2) : ℝ) : ℂ)‖ = Real.exp (-(4 * φ)⁻¹ * ξ ^ 2) := by
    have hre : (Complex.I * (r : ℂ) * (ξ : ℂ)).re = 0 := by simp [Complex.mul_re]
    rw [norm_mul, Complex.norm_exp, hre, Real.exp_zero, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le]
  refine ⟨by fun_prop, ?_⟩
  rw [← hasFiniteIntegral_norm_iff]; simp_rw [hnorm]
  exact (integrable_exp_neg_mul_sq (by positivity)).hasFiniteIntegral

private lemma integral_cexp_I_mul_exp_neg {φ : ℝ} (hφ : 0 < φ) (r : ℝ) :
    ∫ ξ : ℝ, Complex.exp (Complex.I * (r : ℂ) * (ξ : ℂ)) *
        ((Real.exp (-(4 * φ)⁻¹ * ξ ^ 2) : ℝ) : ℂ) =
      ((2 * √(Real.pi * φ) * Real.exp (-φ * r ^ 2) : ℝ) : ℂ) := by
  have hfun : (fun ξ : ℝ ↦ Complex.exp (Complex.I * (r : ℂ) * (ξ : ℂ)) *
        ((Real.exp (-(4 * φ)⁻¹ * ξ ^ 2) : ℝ) : ℂ)) =
      fun ξ : ℝ ↦ Complex.exp (Complex.I * (r : ℂ) * (ξ : ℂ)) *
        Complex.exp (-(((4 * φ)⁻¹ : ℝ) : ℂ) * (ξ : ℂ) ^ 2) := by
    ext ξ; rw [Complex.ofReal_exp]; push_cast; ring_nf
  rw [hfun, fourierIntegral_gaussian (b := (((4 * φ)⁻¹ : ℝ) : ℂ))
    (by simpa using (by positivity : (0 : ℝ) < (4 * φ)⁻¹)) r]
  have hdiv : ((Real.pi : ℂ) / (((4 * φ)⁻¹ : ℝ) : ℂ)) ^ (1 / 2 : ℂ) =
      ((2 * √(Real.pi * φ) : ℝ) : ℂ) := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_div,
      ← Complex.ofReal_cpow (by positivity), ← Real.sqrt_eq_rpow]
    congr 1
    rw [div_inv_eq_mul, show Real.pi * (4 * φ) = 2 ^ 2 * (Real.pi * φ) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq zero_le_two]
  have hexp : Complex.exp (-((r : ℂ) ^ 2) / (4 * (((4 * φ)⁻¹ : ℝ) : ℂ))) =
      ((Real.exp (-φ * r ^ 2) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]; congr 1; push_cast; field_simp [hφ.ne']
  rw [hdiv, hexp]; push_cast; rfl

private lemma quadForm_gaussianRBF_one_eq_integral {φ : ℝ} (hφ : 0 < φ) {I : Type*}
    [Fintype I] (c t : I → ℝ) :
    (∑ i : I, ∑ j : I, c i * Real.exp (-φ * (t i - t j) ^ 2) * c j) =
      (2 * √(Real.pi * φ))⁻¹ *
        ∫ ξ : ℝ, ‖∑ i : I, (c i : ℂ) * Complex.exp (Complex.I * (t i : ℂ) * (ξ : ℂ))‖ ^ 2 *
          Real.exp (-(4 * φ)⁻¹ * ξ ^ 2) := by
  let g : I → ℝ → ℂ := fun i ξ ↦ (c i : ℂ) * Complex.exp (Complex.I * (t i : ℂ) * (ξ : ℂ))
  let w : ℝ → ℝ := fun ξ ↦ Real.exp (-(4 * φ)⁻¹ * ξ ^ 2)
  have hint_pair (i j : I) : Integrable (fun ξ : ℝ ↦ (c i : ℂ) * (c j : ℂ) *
      (Complex.exp (Complex.I * ((t i - t j : ℝ) : ℂ) * (ξ : ℂ)) * (w ξ : ℂ))) :=
    (integrable_cexp_I_mul_exp_neg hφ (t i - t j)).const_mul _
  have hpoint (ξ : ℝ) : ((‖∑ i : I, g i ξ‖ ^ 2 * w ξ : ℝ) : ℂ) =
      ∑ i : I, ∑ j : I, (c i : ℂ) * (c j : ℂ) *
        (Complex.exp (Complex.I * ((t i - t j : ℝ) : ℂ) * (ξ : ℂ)) * (w ξ : ℂ)) := by
    rw [Complex.ofReal_mul, Complex.ofReal_pow, ← Complex.mul_conj', map_sum,
      Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hconj : conj (g j ξ) =
        (c j : ℂ) * Complex.exp (-(Complex.I * (t j : ℂ) * (ξ : ℂ))) := by
      simp only [g, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, Complex.conj_I]
      congr 2; ring
    have hexp : Complex.exp (Complex.I * (t i : ℂ) * (ξ : ℂ)) *
        Complex.exp (-(Complex.I * (t j : ℂ) * (ξ : ℂ))) =
        Complex.exp (Complex.I * ((t i - t j : ℝ) : ℂ) * (ξ : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [hconj, show (g i ξ * ((c j : ℂ) * Complex.exp (-(Complex.I * (t j : ℂ) * (ξ : ℂ))))) *
        (w ξ : ℂ) = (c i : ℂ) * (c j : ℂ) * ((Complex.exp (Complex.I * (t i : ℂ) * (ξ : ℂ)) *
        Complex.exp (-(Complex.I * (t j : ℂ) * (ξ : ℂ)))) * (w ξ : ℂ)) by dsimp [g]; ring, hexp]
  have hcomplex : ((∫ ξ : ℝ, ‖∑ i : I, g i ξ‖ ^ 2 * w ξ : ℝ) : ℂ) =
      ∑ i : I, ∑ j : I, (c i : ℂ) * (c j : ℂ) *
        ∫ ξ : ℝ, Complex.exp (Complex.I * ((t i - t j : ℝ) : ℂ) * (ξ : ℂ)) * (w ξ : ℂ) := by
    rw [← integral_complex_ofReal]; simp_rw [hpoint]
    rw [integral_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ hint_pair i j]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun j _ ↦ hint_pair i j]
    exact Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _
  dsimp only [w] at hcomplex
  simp_rw [integral_cexp_I_mul_exp_neg hφ] at hcomplex
  have hterm_re (i j : I) :
      (c i : ℂ) * (c j : ℂ) *
        ((2 * √(Real.pi * φ) * Real.exp (-φ * (t i - t j) ^ 2) : ℝ) : ℂ) =
        ((c i * c j * (2 * √(Real.pi * φ) * Real.exp (-φ * (t i - t j) ^ 2)) : ℝ) : ℂ) := by
    push_cast; rfl
  simp_rw [hterm_re] at hcomplex
  have hreal := congrArg Complex.re hcomplex
  simp only [Complex.re_sum, Complex.ofReal_re] at hreal
  have hsqrt_pos : 0 < 2 * √(Real.pi * φ) := by positivity
  change (∑ i : I, ∑ j : I, c i * Real.exp (-φ * (t i - t j) ^ 2) * c j) =
    (2 * √(Real.pi * φ))⁻¹ * ∫ ξ : ℝ, ‖∑ i : I, g i ξ‖ ^ 2 * w ξ
  rw [hreal, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by field_simp [hsqrt_pos.ne']

private lemma integrable_norm_sq_exp_sum {φ : ℝ} (hφ : 0 < φ) {I : Type*} [Fintype I]
    (c t : I → ℝ) :
    Integrable (fun ξ : ℝ ↦
      ‖∑ i : I, (c i : ℂ) * Complex.exp (Complex.I * (t i : ℂ) * (ξ : ℂ))‖ ^ 2 *
        Real.exp (-(4 * φ)⁻¹ * ξ ^ 2)) := by
  have hcont : Continuous (fun ξ : ℝ ↦
      ‖∑ i : I, (c i : ℂ) * Complex.exp (Complex.I * (t i : ℂ) * (ξ : ℂ))‖ ^ 2 *
        Real.exp (-(4 * φ)⁻¹ * ξ ^ 2)) := by
    have hg : Continuous (fun ξ : ℝ ↦
        ∑ i : I, (c i : ℂ) * Complex.exp (Complex.I * (t i : ℂ) * (ξ : ℂ))) := by fun_prop
    exact ((continuous_norm.comp hg).pow 2).mul (by fun_prop)
  refine ((integrable_exp_neg_mul_sq (b := (4 * φ)⁻¹) (by positivity)).const_mul
    ((∑ i : I, |c i|) ^ 2)).mono' hcont.aestronglyMeasurable (ae_of_all _ fun ξ ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]
  refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) ?_ 2) (Real.exp_pos _).le
  calc ‖∑ i : I, (c i : ℂ) * Complex.exp (Complex.I * (t i : ℂ) * (ξ : ℂ))‖
      ≤ ∑ i : I, ‖(c i : ℂ) * Complex.exp (Complex.I * (t i : ℂ) * (ξ : ℂ))‖ := norm_sum_le _ _
    _ = ∑ i : I, |c i| := Finset.sum_congr rfl fun i _ ↦ by
        have hre : (Complex.I * (t i : ℂ) * (ξ : ℂ)).re = 0 := by simp [Complex.mul_re]
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp, hre,
          Real.exp_zero, mul_one]

private lemma posSemidef_sub_gaussianRBF_oneD {φ₁ φ₂ : ℝ} (hφ₁ : 0 < φ₁) (hle : φ₁ ≤ φ₂) :
    Matrix.PosSemidef (fun x y : ℝ ↦
      Real.sqrt (φ₂ / φ₁) * Real.exp (-φ₂ * (x - y) ^ 2) - Real.exp (-φ₁ * (x - y) ^ 2)) := by
  have hφ₂ : 0 < φ₂ := lt_of_lt_of_le hφ₁ hle
  refine ⟨Matrix.ext fun x y ↦ ?_, fun v ↦ ?_⟩
  · change √(φ₂ / φ₁) * Real.exp (-φ₂ * (y - x) ^ 2) - Real.exp (-φ₁ * (y - x) ^ 2) =
      √(φ₂ / φ₁) * Real.exp (-φ₂ * (x - y) ^ 2) - Real.exp (-φ₁ * (x - y) ^ 2)
    simp only [sub_sq_comm]
  let c : v.support → ℝ := fun i ↦ v i.val
  let t : v.support → ℝ := fun i ↦ i.val
  have hsum_eq (φ : ℝ) :
      (∑ x ∈ v.support, ∑ y ∈ v.support, v x * Real.exp (-φ * (x - y) ^ 2) * v y) =
        ∑ i : v.support, ∑ j : v.support, c i * Real.exp (-φ * (t i - t j) ^ 2) * c j := by
    rw [← Finset.sum_coe_sort v.support]
    exact Finset.sum_congr rfl fun i _ ↦ (Finset.sum_coe_sort v.support _).symm
  have hsplit : (v.sum fun x vx ↦ v.sum fun y vy ↦
      star vx * (Real.sqrt (φ₂ / φ₁) * Real.exp (-φ₂ * (x - y) ^ 2) -
        Real.exp (-φ₁ * (x - y) ^ 2)) * vy) =
      Real.sqrt (φ₂ / φ₁) * (∑ i, ∑ j, c i * Real.exp (-φ₂ * (t i - t j) ^ 2) * c j) -
        ∑ i, ∑ j, c i * Real.exp (-φ₁ * (t i - t j) ^ 2) * c j := by
    simp only [star_trivial, mul_sub, sub_mul, Finsupp.sum, Finset.sum_sub_distrib]
    rw [← hsum_eq φ₁, ← hsum_eq φ₂, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ ↦ by ring
  rw [hsplit, quadForm_gaussianRBF_one_eq_integral hφ₂ c t,
    quadForm_gaussianRBF_one_eq_integral hφ₁ c t]
  have hconst : Real.sqrt (φ₂ / φ₁) * (2 * √(Real.pi * φ₂))⁻¹ = (2 * √(Real.pi * φ₁))⁻¹ := by
    rw [Real.sqrt_div hφ₂.le, Real.sqrt_mul Real.pi_pos.le, Real.sqrt_mul Real.pi_pos.le]
    field_simp [(Real.sqrt_ne_zero'.mpr hφ₁), (Real.sqrt_ne_zero'.mpr hφ₂),
      (Real.sqrt_ne_zero'.mpr Real.pi_pos)]
  rw [← mul_assoc, hconst, ← mul_sub,
    ← integral_sub (integrable_norm_sq_exp_sum hφ₂ c t) (integrable_norm_sq_exp_sum hφ₁ c t)]
  refine mul_nonneg (by positivity) (integral_nonneg fun ξ ↦ ?_)
  rw [← mul_sub]
  exact mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg (inv_anti₀ (by positivity) (by linarith)))
      (sq_nonneg ξ))))

/-- **Loewner RKHS inclusion for anisotropic Gaussian RBF kernels**: if
$0 < \varphi_{1, j} \le \varphi_{2, j}$ for all $j \in \iota$, then
$\bigl(\prod_j \sqrt{\varphi_{2, j} / \varphi_{1, j}}\bigr) k_{\varphi_2} - k_{\varphi_1}$ is
positive semidefinite. -/
theorem posSemidef_sub_gaussianRBFKernel_of_le {ι : Type*} [Fintype ι] {φ₁ φ₂ : ι → ℝ}
    (hφ₁ : ∀ j, 0 < φ₁ j) (hle : ∀ j, φ₁ j ≤ φ₂ j) :
    Matrix.PosSemidef ((∏ j : ι, Real.sqrt (φ₂ j / φ₁ j)) • gaussianRBFKernel φ₂ -
      gaussianRBFKernel φ₁) := by
  classical
  let k1 (φ : ι → ℝ) (j : ι) (x y : ι → ℝ) : ℝ := Real.exp (-(φ j * (x j - y j) ^ 2))
  have hk1_psd (φ : ι → ℝ) (hφ : ∀ j, 0 ≤ φ j) (j : ι) : Matrix.PosSemidef (k1 φ j) := by
    have h := (posSemidef_gaussianRBFKernel
      (φ := fun _ : Fin 1 ↦ φ j) (fun _ ↦ hφ j)).submatrix
      (fun x : ι → ℝ ↦ fun _ : Fin 1 ↦ x j)
    have heq : Matrix.submatrix (Matrix.of (gaussianRBFKernel fun _ : Fin 1 ↦ φ j))
        (fun x _ ↦ x j) (fun x _ ↦ x j) = k1 φ j := by
      ext x y; simp [Matrix.submatrix_apply, gaussianRBFKernel_def, k1]
    exact heq ▸ h
  have hprod_ind : ∀ s : Finset ι,
      Matrix.PosSemidef (fun x y : ι → ℝ ↦
        (∏ j ∈ s, Real.sqrt (φ₂ j / φ₁ j)) * (∏ j ∈ s, k1 φ₂ j x y) - ∏ j ∈ s, k1 φ₁ j x y) ∧
      Matrix.PosSemidef (fun x y : ι → ℝ ↦ ∏ j ∈ s, k1 φ₁ j x y) ∧
      Matrix.PosSemidef (fun x y : ι → ℝ ↦ ∏ j ∈ s, k1 φ₂ j x y) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have hz : (fun x y : ι → ℝ ↦ (∏ j ∈ ∅, Real.sqrt (φ₂ j / φ₁ j)) *
          (∏ j ∈ ∅, k1 φ₂ j x y) - ∏ j ∈ ∅, k1 φ₁ j x y) = 0 := by ext x y; simp
      have h1 : (fun x y : ι → ℝ ↦ ∏ j ∈ (∅ : Finset ι), k1 φ₁ j x y) = gaussianRBFKernel 0 := by
        ext x y; simp [gaussianRBFKernel_zero]
      have h2 : (fun x y : ι → ℝ ↦ ∏ j ∈ (∅ : Finset ι), k1 φ₂ j x y) = gaussianRBFKernel 0 := by
        ext x y; simp [gaussianRBFKernel_zero]
      exact ⟨hz ▸ Matrix.PosSemidef.zero,
        h1 ▸ posSemidef_gaussianRBFKernel (φ := 0) (fun _ ↦ le_rfl),
        h2 ▸ posSemidef_gaussianRBFKernel (φ := 0) (fun _ ↦ le_rfl)⟩
    | @insert a s has ih =>
      rcases ih with ⟨ih_diff, ih₁, ih₂⟩
      have ha₁ := hk1_psd φ₁ (fun j ↦ (hφ₁ j).le) a
      have ha₂ := hk1_psd φ₂ (fun j ↦ (lt_of_lt_of_le (hφ₁ j) (hle j)).le) a
      have ha_diff : Matrix.PosSemidef (fun x y : ι → ℝ ↦
          Real.sqrt (φ₂ a / φ₁ a) * k1 φ₂ a x y - k1 φ₁ a x y) := by
        have h := (posSemidef_sub_gaussianRBF_oneD (hφ₁ a) (hle a)).submatrix (fun x : ι → ℝ ↦ x a)
        have heq : Matrix.submatrix (Matrix.of fun x y : ℝ ↦
            Real.sqrt (φ₂ a / φ₁ a) * Real.exp (-φ₂ a * (x - y) ^ 2) -
              Real.exp (-φ₁ a * (x - y) ^ 2)) (fun x : ι → ℝ ↦ x a) (fun x : ι → ℝ ↦ x a) =
            fun x y : ι → ℝ ↦ Real.sqrt (φ₂ a / φ₁ a) * k1 φ₂ a x y - k1 φ₁ a x y := by
          ext x y; simp [Matrix.submatrix_apply, k1, neg_mul]
        exact heq ▸ h
      let C_s : ℝ := ∏ j ∈ s, Real.sqrt (φ₂ j / φ₁ j)
      have hC_nn : 0 ≤ C_s := Finset.prod_nonneg fun j _ ↦ Real.sqrt_nonneg _
      have hsum := (ha_diff.hadamard (ih₂.smul hC_nn)).add (ha₁.hadamard ih_diff)
      have heq_diff : (fun x y : ι → ℝ ↦
          (∏ j ∈ insert a s, Real.sqrt (φ₂ j / φ₁ j)) * (∏ j ∈ insert a s, k1 φ₂ j x y) -
            ∏ j ∈ insert a s, k1 φ₁ j x y) =
          ((fun x y : ι → ℝ ↦ Real.sqrt (φ₂ a / φ₁ a) * k1 φ₂ a x y - k1 φ₁ a x y) ⊙
            ((∏ j ∈ s, Real.sqrt (φ₂ j / φ₁ j)) • fun x y : ι → ℝ ↦ ∏ j ∈ s, k1 φ₂ j x y) +
          (k1 φ₁ a) ⊙ fun x y : ι → ℝ ↦
            (∏ j ∈ s, Real.sqrt (φ₂ j / φ₁ j)) * (∏ j ∈ s, k1 φ₂ j x y) -
              ∏ j ∈ s, k1 φ₁ j x y) := by
        ext x y
        change (∏ j ∈ insert a s, Real.sqrt (φ₂ j / φ₁ j)) * (∏ j ∈ insert a s, k1 φ₂ j x y) -
            ∏ j ∈ insert a s, k1 φ₁ j x y =
          (Real.sqrt (φ₂ a / φ₁ a) * k1 φ₂ a x y - k1 φ₁ a x y) *
              ((∏ j ∈ s, Real.sqrt (φ₂ j / φ₁ j)) * ∏ j ∈ s, k1 φ₂ j x y) +
            k1 φ₁ a x y * ((∏ j ∈ s, Real.sqrt (φ₂ j / φ₁ j)) * ∏ j ∈ s, k1 φ₂ j x y -
              ∏ j ∈ s, k1 φ₁ j x y)
        rw [Finset.prod_insert has, Finset.prod_insert has, Finset.prod_insert has]
        ring
      have heq₁ : (fun x y : ι → ℝ ↦ ∏ j ∈ insert a s, k1 φ₁ j x y) =
          (k1 φ₁ a) ⊙ fun x y : ι → ℝ ↦ ∏ j ∈ s, k1 φ₁ j x y := by
        ext x y; change ∏ j ∈ insert a s, k1 φ₁ j x y = k1 φ₁ a x y * ∏ j ∈ s, k1 φ₁ j x y
        rw [Finset.prod_insert has]
      have heq₂ : (fun x y : ι → ℝ ↦ ∏ j ∈ insert a s, k1 φ₂ j x y) =
          (k1 φ₂ a) ⊙ fun x y : ι → ℝ ↦ ∏ j ∈ s, k1 φ₂ j x y := by
        ext x y; change ∏ j ∈ insert a s, k1 φ₂ j x y = k1 φ₂ a x y * ∏ j ∈ s, k1 φ₂ j x y
        rw [Finset.prod_insert has]
      exact ⟨heq_diff ▸ hsum, heq₁ ▸ ha₁.hadamard ih₁, heq₂ ▸ ha₂.hadamard ih₂⟩
  have heq_univ : ((∏ j : ι, Real.sqrt (φ₂ j / φ₁ j)) • gaussianRBFKernel φ₂ -
      gaussianRBFKernel φ₁) =
      fun x y : ι → ℝ ↦ (∏ j : ι, Real.sqrt (φ₂ j / φ₁ j)) * (∏ j : ι, k1 φ₂ j x y) -
        ∏ j : ι, k1 φ₁ j x y := by
    ext x y
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, gaussianRBFKernel_eq_prod, k1]
  exact heq_univ ▸ (hprod_ind Finset.univ).1

private lemma integrable_pow_mul_exp_neg_mul_sq {b : ℝ} (hb : 0 < b) (k : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ (2 * k) * Real.exp (-b * x ^ 2)) := by
  have hs : (-1 : ℝ) < (2 * k : ℝ) := by linarith [show (0 : ℝ) ≤ 2 * k by positivity]
  have hIoi : IntegrableOn (fun x : ℝ ↦ x ^ (2 * k) * Real.exp (-b * x ^ 2)) (Set.Ioi 0) := by
    refine (integrableOn_rpow_mul_exp_neg_mul_sq hb hs).congr_fun
      (fun x _ ↦ ?_) measurableSet_Ioi
    rw [← Real.rpow_natCast x (2 * k)]; push_cast; rfl
  have hIio : IntegrableOn (fun x : ℝ ↦ x ^ (2 * k) * Real.exp (-b * x ^ 2)) (Set.Iio 0) := by
    rw [← (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding]
    simpa [Function.comp_def, neg_preimage, neg_Iio, neg_zero, pow_mul, neg_sq]
      using hIoi
  rw [← integrableOn_univ, ← Set.Iio_union_Ici (a := (0 : ℝ)), integrableOn_union,
    integrableOn_Ici_iff_integrableOn_Ioi]
  exact ⟨hIio, hIoi⟩

private lemma norm_sq_binom_cexp_sum (m : ℕ) (θ : ℝ) :
    ‖∑ k ∈ Finset.range (m + 1),
        ((-1 : ℂ) ^ k * (Nat.choose m k : ℂ)) *
          Complex.exp (Complex.I * ((k : ℂ) * (θ : ℂ)))‖ ^ 2 =
      (2 * Real.sin (θ / 2)) ^ (2 * m) := by
  let z : ℂ := Complex.exp (Complex.I * (θ : ℂ))
  have hsum : (∑ k ∈ Finset.range (m + 1),
      ((-1 : ℂ) ^ k * (Nat.choose m k : ℂ)) *
        Complex.exp (Complex.I * ((k : ℂ) * (θ : ℂ)))) = (1 - z) ^ m := by
    rw [sub_eq_add_neg, add_comm (1 : ℂ) (-z), add_pow]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hexp : Complex.exp (Complex.I * ((k : ℂ) * (θ : ℂ))) = z ^ k := by
      rw [← Complex.exp_natCast_mul]; congr 1; ring
    rw [hexp, one_pow, mul_one, neg_pow]; ring
  have hnorm_sq : ‖1 - z‖ ^ 2 = (2 * Real.sin (θ / 2)) ^ 2 := by
    have hz : z = (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
      simpa [z, mul_comm] using Complex.exp_mul_I (θ : ℂ)
    rw [hz, ← Complex.normSq_eq_norm_sq,
      show 1 - ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I) =
        ((1 - Real.cos θ : ℝ) : ℂ) + ((-Real.sin θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.normSq_add_mul_I]
    have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
      have h2 := Real.cos_two_mul (θ / 2)
      rw [mul_div_cancel₀ θ two_ne_zero, Real.cos_sq'] at h2; linarith
    linarith [hcos, Real.cos_sq_add_sin_sq θ,
      show (2 * Real.sin (θ / 2)) ^ 2 = 4 * Real.sin (θ / 2) ^ 2 by ring]
  rw [hsum, norm_pow, pow_right_comm, hnorm_sq, ← pow_mul]

private lemma tendsto_quadForm_binom_diff {φ : ℝ} (hφ : 0 < φ) (m : ℕ) :
    Tendsto (fun n : ℕ ↦
      let d : ℝ := ((n : ℝ) + 1)⁻¹
      ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        ((-1 : ℝ) ^ (i : ℕ) * (Nat.choose m i : ℝ) / d ^ m) *
          Real.exp (-φ * ((i : ℝ) * d - (j : ℝ) * d) ^ 2) *
          ((-1 : ℝ) ^ (j : ℕ) * (Nat.choose m j : ℝ) / d ^ m))
      atTop
      (𝓝 ((2 * √(Real.pi * φ))⁻¹ *
        ∫ ξ : ℝ, ξ ^ (2 * m) * Real.exp (-(4 * φ)⁻¹ * ξ ^ 2))) := by
  let d : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  have hd_pos (n : ℕ) : 0 < d n := by positivity
  have hd_tendsto : Tendsto d atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  let F : ℕ → ℝ → ℝ := fun n ξ ↦
    (2 * Real.sin (ξ * d n / 2) / d n) ^ (2 * m) * Real.exp (-(4 * φ)⁻¹ * ξ ^ 2)
  have hrewrite (n : ℕ) :
      (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        ((-1 : ℝ) ^ (i : ℕ) * (Nat.choose m i : ℝ) / d n ^ m) *
          Real.exp (-φ * ((i : ℝ) * d n - (j : ℝ) * d n) ^ 2) *
          ((-1 : ℝ) ^ (j : ℕ) * (Nat.choose m j : ℝ) / d n ^ m)) =
        (2 * √(Real.pi * φ))⁻¹ * ∫ ξ : ℝ, F n ξ := by
    let c : Fin (m + 1) → ℝ := fun i ↦ (-1 : ℝ) ^ (i : ℕ) * (Nat.choose m i : ℝ) / d n ^ m
    let t : Fin (m + 1) → ℝ := fun i ↦ (i : ℝ) * d n
    rw [quadForm_gaussianRBF_one_eq_integral hφ c t]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
    have hsum_c : (∑ i : Fin (m + 1), (c i : ℂ) * Complex.exp (Complex.I * (t i : ℂ) * (ξ : ℂ))) =
        ((d n : ℂ) ^ m)⁻¹ * ∑ k ∈ Finset.range (m + 1),
          ((-1 : ℂ) ^ k * (Nat.choose m k : ℂ)) *
            Complex.exp (Complex.I * ((k : ℂ) * ((ξ * d n : ℝ) : ℂ))) := by
      rw [← Fin.sum_univ_eq_sum_range (f := fun k ↦
        ((-1 : ℂ) ^ k * (Nat.choose m k : ℂ)) *
          Complex.exp (Complex.I * ((k : ℂ) * ((ξ * d n : ℝ) : ℂ)))), Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [c, t, div_eq_inv_mul, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_pow,
        Complex.ofReal_natCast, Complex.ofReal_neg, Complex.ofReal_one]
      rw [show Complex.I * ((k : ℂ) * (d n : ℂ)) * (ξ : ℂ) =
        Complex.I * ((k : ℂ) * ((ξ : ℂ) * (d n : ℂ))) by ring]
      ring
    change ‖∑ i : Fin (m + 1), (c i : ℂ) * Complex.exp (Complex.I * (t i : ℂ) * (ξ : ℂ))‖ ^ 2 *
        Real.exp (-(4 * φ)⁻¹ * ξ ^ 2) =
      (2 * Real.sin (ξ * d n / 2) / d n) ^ (2 * m) * Real.exp (-(4 * φ)⁻¹ * ξ ^ 2)
    rw [hsum_c, norm_mul, mul_pow, norm_inv, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg (hd_pos n).le, norm_sq_binom_cexp_sum]
    congr 1
    rw [← inv_pow, ← pow_mul, mul_comm m 2, ← mul_pow, mul_comm, ← div_eq_mul_inv]
  have hfun : (fun n : ℕ ↦
      let d : ℝ := ((n : ℝ) + 1)⁻¹
      ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        ((-1 : ℝ) ^ (i : ℕ) * (Nat.choose m i : ℝ) / d ^ m) *
          Real.exp (-φ * ((i : ℝ) * d - (j : ℝ) * d) ^ 2) *
          ((-1 : ℝ) ^ (j : ℕ) * (Nat.choose m j : ℝ) / d ^ m)) =
      fun n : ℕ ↦ (2 * √(Real.pi * φ))⁻¹ * ∫ ξ : ℝ, F n ξ := funext hrewrite
  rw [hfun]
  refine Tendsto.const_mul _ (tendsto_integral_of_dominated_convergence
    (fun ξ : ℝ ↦ ξ ^ (2 * m) * Real.exp (-(4 * φ)⁻¹ * ξ ^ 2))
    (fun n ↦ (by fun_prop : Continuous (F n)).aestronglyMeasurable)
    (integrable_pow_mul_exp_neg_mul_sq (by positivity) m)
    (fun n ↦ ae_of_all _ fun ξ ↦ ?_) (ae_of_all _ fun ξ ↦ ?_))
  · have habs : |2 * Real.sin (ξ * d n / 2) / d n| ≤ |ξ| := by
      rw [abs_div, abs_mul, abs_of_pos zero_lt_two, abs_of_pos (hd_pos n)]
      have hsin := Real.abs_sin_le_abs (x := ξ * d n / 2)
      rw [abs_div, abs_mul, abs_two, abs_of_pos (hd_pos n)] at hsin
      calc 2 * |Real.sin (ξ * d n / 2)| / d n ≤ 2 * (|ξ| * d n / 2) / d n := by gcongr
        _ = |ξ| := by field_simp [(hd_pos n).ne']
    rw [Real.norm_of_nonneg (mul_nonneg (by rw [pow_mul]; positivity) (Real.exp_pos _).le)]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    calc (2 * Real.sin (ξ * d n / 2) / d n) ^ (2 * m)
        = |2 * Real.sin (ξ * d n / 2) / d n| ^ (2 * m) := by rw [pow_mul, pow_mul, sq_abs]
      _ ≤ |ξ| ^ (2 * m) := pow_le_pow_left₀ (abs_nonneg _) habs (2 * m)
      _ = ξ ^ (2 * m) := by rw [pow_mul, pow_mul, sq_abs]
  · refine Tendsto.mul (Tendsto.pow ?_ (2 * m)) tendsto_const_nhds
    by_cases hξ : ξ = 0
    · subst hξ; simp
    · have harg : Tendsto (fun n ↦ ξ * d n / 2) atTop (𝓝[≠] 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (by simpa using (tendsto_const_nhds.mul hd_tendsto).div_const 2)
          (Eventually.of_forall fun n ↦ mul_ne_zero (mul_ne_zero hξ (hd_pos n).ne') (by norm_num))
      have hEq (n : ℕ) : 2 * Real.sin (ξ * d n / 2) / d n =
          ξ * (Real.sin (ξ * d n / 2) / (ξ * d n / 2)) := by field_simp [hξ, (hd_pos n).ne']
      simp_rw [hEq]
      have h1 := (tendsto_const_nhds (x := ξ)).mul (Real.tendsto_sin_div_nhdsNE_zero.comp harg)
      rwa [mul_one] at h1

private lemma integral_pow_mul_exp_neg_scale {φ : ℝ} (hφ : 0 < φ) (m : ℕ) :
    (2 * √(Real.pi * φ))⁻¹ *
        ∫ ξ : ℝ, ξ ^ (2 * m) * Real.exp (-(4 * φ)⁻¹ * ξ ^ 2) =
      (4 * φ) ^ m * ((√Real.pi)⁻¹ * ∫ u : ℝ, u ^ (2 * m) * Real.exp (-u ^ 2)) := by
  let a : ℝ := 2 * √φ
  have ha : 0 < a := by positivity
  have ha_sq : a ^ 2 = 4 * φ := by dsimp [a]; rw [mul_pow, Real.sq_sqrt hφ.le]; ring
  have hsub := Measure.integral_comp_mul_left
    (fun ξ : ℝ ↦ ξ ^ (2 * m) * Real.exp (-(4 * φ)⁻¹ * ξ ^ 2)) a
  have hintegrand (u : ℝ) :
      (a * u) ^ (2 * m) * Real.exp (-(4 * φ)⁻¹ * (a * u) ^ 2) =
        (4 * φ) ^ m * (u ^ (2 * m) * Real.exp (-u ^ 2)) := by
    rw [mul_pow, ← ha_sq, show -(a ^ 2)⁻¹ * (a * u) ^ 2 = -u ^ 2 by field_simp [ha.ne'],
      pow_mul (a := a), ha_sq]; ring
  rw [abs_of_pos (inv_pos.mpr ha), smul_eq_mul] at hsub
  have hsub2 : ∫ u : ℝ, (a * u) ^ (2 * m) * Real.exp (-(4 * φ)⁻¹ * (a * u) ^ 2) =
      (4 * φ) ^ m * ∫ u : ℝ, u ^ (2 * m) * Real.exp (-u ^ 2) := by
    simp_rw [hintegrand, integral_const_mul]
  rw [hsub2] at hsub
  have heq_int : ∫ ξ : ℝ, ξ ^ (2 * m) * Real.exp (-(4 * φ)⁻¹ * ξ ^ 2) =
      a * ((4 * φ) ^ m * ∫ u : ℝ, u ^ (2 * m) * Real.exp (-u ^ 2)) := by
    rw [hsub, ← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul]
  rw [heq_int, Real.sqrt_mul Real.pi_pos.le]
  dsimp [a]
  field_simp [(Real.sqrt_ne_zero'.mpr Real.pi_pos), (Real.sqrt_ne_zero'.mpr hφ)]

/-- **Sharp 1D non-inclusion for Gaussian RBF kernels**: when $0 < \varphi_2 < \varphi_1$, no
constant $C \in \mathbb{R}$ makes $C k_{\varphi_2} - k_{\varphi_1}$ positive semidefinite on
$\mathbb{R}^1$ (`Fin 1 → ℝ`). -/
theorem not_posSemidef_sub_gaussianRBFKernel_one_of_lt {φ₁ φ₂ : ℝ} (hφ₂ : 0 < φ₂)
    (hlt : φ₂ < φ₁) (C : ℝ) :
    ¬ Matrix.PosSemidef (C • gaussianRBFKernel (fun _ : Fin 1 ↦ φ₂) -
      gaussianRBFKernel (fun _ : Fin 1 ↦ φ₁)) := by
  intro hpsd
  have hφ₁ : 0 < φ₁ := lt_trans hφ₂ hlt
  have m0_pos (m : ℕ) : 0 < (√Real.pi)⁻¹ * ∫ u : ℝ, u ^ (2 * m) * Real.exp (-u ^ 2) := by
    refine mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr Real.pi_pos)) ?_
    have hint := integrable_pow_mul_exp_neg_mul_sq one_pos m
    have hnn (u : ℝ) : 0 ≤ u ^ (2 * m) * Real.exp (-1 * u ^ 2) :=
      mul_nonneg (by rw [pow_mul]; positivity) (Real.exp_pos _).le
    rw [show (fun u : ℝ ↦ u ^ (2 * m) * Real.exp (-u ^ 2)) =
        fun u : ℝ ↦ u ^ (2 * m) * Real.exp (-1 * u ^ 2) by ext u; ring_nf,
      integral_pos_iff_support_of_nonneg hnn hint]
    have hsub : Set.Ioi (0 : ℝ) ⊆ Function.support
        (fun u : ℝ ↦ u ^ (2 * m) * Real.exp (-1 * u ^ 2)) := fun u hu ↦ by
      rw [Function.mem_support]
      exact mul_ne_zero (pow_ne_zero _ (Set.mem_Ioi.mp hu).ne') (Real.exp_ne_zero _)
    exact lt_of_lt_of_le (by simp) (measure_mono hsub)
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt C ((one_lt_div hφ₂).mpr hlt)
  have hquad_nn (n : ℕ) :
      0 ≤ C * (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          ((-1 : ℝ) ^ (i : ℕ) * (Nat.choose m i : ℝ) / (((n : ℝ) + 1)⁻¹) ^ m) *
            Real.exp (-φ₂ * ((i : ℝ) * ((n : ℝ) + 1)⁻¹ - (j : ℝ) * ((n : ℝ) + 1)⁻¹) ^ 2) *
            ((-1 : ℝ) ^ (j : ℕ) * (Nat.choose m j : ℝ) / (((n : ℝ) + 1)⁻¹) ^ m)) -
        (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          ((-1 : ℝ) ^ (i : ℕ) * (Nat.choose m i : ℝ) / (((n : ℝ) + 1)⁻¹) ^ m) *
            Real.exp (-φ₁ * ((i : ℝ) * ((n : ℝ) + 1)⁻¹ - (j : ℝ) * ((n : ℝ) + 1)⁻¹) ^ 2) *
            ((-1 : ℝ) ^ (j : ℕ) * (Nat.choose m j : ℝ) / (((n : ℝ) + 1)⁻¹) ^ m)) := by
    let d : ℝ := ((n : ℝ) + 1)⁻¹
    let x : Fin (m + 1) → (Fin 1 → ℝ) := fun k _ ↦ (k : ℝ) * d
    let c : Fin (m + 1) → ℝ := fun k ↦ (-1 : ℝ) ^ (k : ℕ) * (Nat.choose m k : ℝ) / d ^ m
    have hnn := (hpsd.submatrix x).dotProduct_mulVec_nonneg c
    have hval : star c ⬝ᵥ ((Matrix.submatrix (Matrix.of (C • gaussianRBFKernel
        (fun _ : Fin 1 ↦ φ₂) - gaussianRBFKernel (fun _ : Fin 1 ↦ φ₁))) x x) *ᵥ c) =
        C * (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          c i * Real.exp (-φ₂ * ((i : ℝ) * d - (j : ℝ) * d) ^ 2) * c j) -
        ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          c i * Real.exp (-φ₁ * ((i : ℝ) * d - (j : ℝ) * d) ^ 2) * c j := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.submatrix_apply, Matrix.of_apply,
        Pi.sub_apply, Pi.smul_apply, smul_eq_mul, gaussianRBFKernel_def, Fin.sum_univ_one,
        Finset.mul_sum, x, mul_sub, sub_mul, Finset.sum_sub_distrib, neg_mul]
      congr 1
      · exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      · exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    exact hval ▸ hnn
  have hlim_ge := ge_of_tendsto (((tendsto_quadForm_binom_diff hφ₂ m).const_mul C).sub
    (tendsto_quadForm_binom_diff hφ₁ m)) (Eventually.of_forall hquad_nn)
  rw [integral_pow_mul_exp_neg_scale hφ₂ m, integral_pow_mul_exp_neg_scale hφ₁ m] at hlim_ge
  have hfac : (4 * φ₁) ^ m ≤ C * (4 * φ₂) ^ m := by nlinarith [m0_pos m]
  have hratio_le : (φ₁ / φ₂) ^ m ≤ C := by
    rw [show (φ₁ / φ₂) ^ m = (4 * φ₁) ^ m / (4 * φ₂) ^ m by
      rw [← div_pow, mul_div_mul_left _ _ (by norm_num)]]
    exact (div_le_iff₀ (pow_pos (by positivity) m)).mpr hfac
  linarith

/-- **Multivariate sharp non-inclusion**: if $\varphi_{2, j_0} < \varphi_{1, j_0}$ for some
coordinate $j_0 \in \iota$ with $0 < \varphi_{2, j_0}$, then no constant $C \in \mathbb{R}$ makes
$C k_{\varphi_2} - k_{\varphi_1}$ positive semidefinite on $\mathbb{R}^\iota$. -/
theorem not_posSemidef_sub_gaussianRBFKernel_of_lt {ι : Type*} [Fintype ι] {φ₁ φ₂ : ι → ℝ}
    {j₀ : ι} (hφ₂ : 0 < φ₂ j₀) (hlt : φ₂ j₀ < φ₁ j₀) (C : ℝ) :
    ¬ Matrix.PosSemidef (C • gaussianRBFKernel φ₂ - gaussianRBFKernel φ₁) := by
  classical
  intro hpsd
  let embed : (Fin 1 → ℝ) → (ι → ℝ) := fun x j ↦ if j = j₀ then x 0 else 0
  have heq : Matrix.submatrix (Matrix.of (C • gaussianRBFKernel φ₂ - gaussianRBFKernel φ₁))
      embed embed = C • gaussianRBFKernel (fun _ : Fin 1 ↦ φ₂ j₀) -
        gaussianRBFKernel (fun _ : Fin 1 ↦ φ₁ j₀) := by
    ext x y
    simp only [Matrix.submatrix_apply, Matrix.of_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      gaussianRBFKernel_def, Fin.sum_univ_one]
    have hsum (φ : ι → ℝ) :
        (∑ j : ι, φ j * (embed x j - embed y j) ^ 2) = φ j₀ * (x 0 - y 0) ^ 2 := by
      rw [Finset.sum_eq_single j₀]
      · simp [embed]
      · intro j _ hj; simp [embed, hj]
      · simp
    rw [hsum φ₂, hsum φ₁]
  exact not_posSemidef_sub_gaussianRBFKernel_one_of_lt hφ₂ hlt C (heq ▸ hpsd.submatrix embed)

end LoewnerGaussianRBF

/-! ### 3. Variational Loewner inverse inequality and Kriging Schur bounds -/

section LoewnerInverseAndSchur

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma two_mul_dot_sub_quad_le_inv_quad {A : Matrix n n ℝ} (hA : A.PosDef)
    (α y : n → ℝ) :
    2 * (α ⬝ᵥ y) - α ⬝ᵥ (A *ᵥ α) ≤ y ⬝ᵥ (A⁻¹ *ᵥ y) := by
  have hsq : 0 ≤ (α - A⁻¹ *ᵥ y) ⬝ᵥ (A *ᵥ (α - A⁻¹ *ᵥ y)) := by
    simpa only [star_trivial] using hA.posSemidef.dotProduct_mulVec_nonneg (α - A⁻¹ *ᵥ y)
  have hAAinv : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv _ hA.det_pos.ne'.isUnit
  have h1 : (A⁻¹ *ᵥ y) ⬝ᵥ (A *ᵥ α) = α ⬝ᵥ y := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hA.isHermitian.isSymm.eq,
      Matrix.mulVec_mulVec, hAAinv, Matrix.one_mulVec, dotProduct_comm]
  have h2 : α ⬝ᵥ (A *ᵥ (A⁻¹ *ᵥ y)) = α ⬝ᵥ y := by
    rw [Matrix.mulVec_mulVec, hAAinv, Matrix.one_mulVec]
  have h3 : (A⁻¹ *ᵥ y) ⬝ᵥ (A *ᵥ (A⁻¹ *ᵥ y)) = y ⬝ᵥ (A⁻¹ *ᵥ y) := by
    rw [Matrix.mulVec_mulVec, hAAinv, Matrix.one_mulVec, dotProduct_comm]
  rw [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, h1, h2, h3] at hsq
  linarith

/-- **Variational Loewner inverse inequality**: if $A$ is positive definite and $A \le B$ in the
Loewner order (so $B - A$ is positive semidefinite and $B$ is positive definite), then for every
vector $v \in \mathbb{R}^n$, $v^\top B^{-1} v \le v^\top A^{-1} v$. -/
theorem dotProduct_inv_mulVec_le_of_le {A B : Matrix n n ℝ} (hA : A.PosDef) (hAB : A ≤ B)
    (v : n → ℝ) :
    v ⬝ᵥ (B⁻¹ *ᵥ v) ≤ v ⬝ᵥ (A⁻¹ *ᵥ v) := by
  have hB : B.PosDef := by
    simpa only [add_sub_cancel] using hA.add_posSemidef (Matrix.le_iff.mp hAB)
  let w : n → ℝ := B⁻¹ *ᵥ v
  have hBw : B *ᵥ w = v := by
    dsimp [w]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hB.det_pos.ne'.isUnit, Matrix.one_mulVec]
  have hvw : v ⬝ᵥ w = w ⬝ᵥ (B *ᵥ w) := by rw [← hBw, dotProduct_comm]
  have hABw : w ⬝ᵥ (A *ᵥ w) ≤ w ⬝ᵥ (B *ᵥ w) := by
    have hnn := (Matrix.le_iff.mp hAB).dotProduct_mulVec_nonneg w
    simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub] at hnn; linarith
  have hvar := two_mul_dot_sub_quad_le_inv_quad hA w v
  have hvw_eq : v ⬝ᵥ w = v ⬝ᵥ (B⁻¹ *ᵥ v) := rfl
  linarith [hvar, hABw, hvw, hvw_eq, dotProduct_comm w v]

/-- **Loewner order-reversing matrix inversion**: if $A$ is positive definite and $A \le B$, then
$A^{-1} - B^{-1}$ is positive semidefinite (i.e., $B^{-1} \le A^{-1}$). -/
theorem inv_posSemidef_sub_inv_of_le {A B : Matrix n n ℝ} (hA : A.PosDef) (hAB : A ≤ B) :
    (A⁻¹ - B⁻¹).PosSemidef := by
  have hB : B.PosDef := by
    simpa only [add_sub_cancel] using hA.add_posSemidef (Matrix.le_iff.mp hAB)
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (hA.inv.isHermitian.sub hB.inv.isHermitian) fun v ↦ ?_
  simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub, sub_nonneg]
  exact dotProduct_inv_mulVec_le_of_le hA hAB v

/-- Adding a positive semidefinite noise/perturbation matrix $M$ never decreases the simple kriging
predictive variance when $\Psi \succ 0$ and $\sigma^2 \ge 0$. -/
theorem simpleKrigingVar_le_of_add_posSemidef {Ψ M : Matrix n n ℝ} (hΨ : Ψ.PosDef)
    (hM : M.PosSemidef) (v : n → ℝ) {σSq : ℝ} (hσ : 0 ≤ σSq) :
    simpleKrigingVar Ψ v σSq ≤ simpleKrigingVar (Ψ + M) v σSq := by
  have hle : Ψ ≤ Ψ + M := Matrix.le_iff.mpr (by simpa only [add_sub_cancel_left] using hM)
  have hinv := dotProduct_inv_mulVec_le_of_le hΨ hle v
  rw [simpleKrigingVar_def, simpleKrigingVar_def]
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left hinv 1) hσ

/-- For any positive semidefinite covariance matrix $\Psi$, trend design $F$, target regressor
$f$, and $\sigma^2 \ge 0$, simple kriging variance is at most the universal kriging variance at
unit prior target correlation $\psi_0 = 1$. -/
theorem simpleKrigingVar_le_krigingVariance {p : Type*} [Fintype p] [DecidableEq p]
    {Ψ : Matrix n n ℝ} (hΨ : Ψ.PosSemidef) (F : Matrix n p ℝ) (f : p → ℝ) (v : n → ℝ)
    {σSq : ℝ} (hσ : 0 ≤ σSq) :
    simpleKrigingVar Ψ v σSq ≤ krigingVariance Ψ F σSq 1 f v := by
  have hgram : (glsGramMatrix Ψ F).PosSemidef := by
    rw [glsGramMatrix_def]
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hΨ.inv.conjTranspose_mul_mul_same F
  have hdisp : (glsDispersionMatrix Ψ F).PosSemidef := by
    rw [glsDispersionMatrix_def]; exact hgram.inv
  have hpen : 0 ≤ krigingDiscrepancy Ψ F f v ⬝ᵥ
      (glsDispersionMatrix Ψ F *ᵥ krigingDiscrepancy Ψ F f v) := by
    simpa only [star_trivial] using hdisp.dotProduct_mulVec_nonneg _
  rw [simpleKrigingVar_def, krigingVariance_def]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hpen) hσ

/-- Monotonicity of the GLS precision denominator $\mathbf{1}^\top (\Psi + M)^{-1} \mathbf{1} \le
\mathbf{1}^\top \Psi^{-1} \mathbf{1}$ under adding a positive semidefinite matrix $M$. -/
theorem ones_dotProduct_add_inv_le {Ψ M : Matrix n n ℝ} (hΨ : Ψ.PosDef) (hM : M.PosSemidef) :
    dotProduct (fun _ ↦ 1) ((Ψ + M)⁻¹ *ᵥ (fun _ ↦ 1)) ≤
      dotProduct (fun _ ↦ 1) (Ψ⁻¹ *ᵥ (fun _ ↦ 1)) :=
  dotProduct_inv_mulVec_le_of_le hΨ (Matrix.le_iff.mpr (by simpa using hM)) (fun _ ↦ 1)

/-- **Strict Kriging Schur variance positivity under PSD noise**: if the bordered matrix
$\begin{psmallmatrix} \Psi & v \\ v^\top & 1 \end{psmallmatrix}$ is positive definite,
$M \succeq 0$ is positive semidefinite, and $\sigma^2 > 0$, then the universal kriging variance
at $\Psi + M$ and $\psi_0 = 1$ is strictly positive. -/
theorem krigingVariance_pos_of_add_posSemidef {p : Type*} [Fintype p] [DecidableEq p]
    {Ψ M : Matrix n n ℝ} {v : n → ℝ}
    (hB : (Matrix.fromBlocks Ψ (Matrix.replicateCol (Fin 1) v)
      (Matrix.replicateRow (Fin 1) v) (1 : Matrix (Fin 1) (Fin 1) ℝ)).PosDef)
    (hM : M.PosSemidef) (F : Matrix n p ℝ) (f : p → ℝ) {σSq : ℝ} (hσ : 0 < σSq) :
    0 < krigingVariance (Ψ + M) F σSq 1 f v := by
  have hsk_pos : 0 < simpleKrigingVar Ψ v σSq := simpleKrigingVar_pos_of_fromBlocks_posDef hB hσ
  have hΨ : Ψ.PosDef := posDef_of_fromBlocks_posDef hB
  exact lt_of_lt_of_le (lt_of_lt_of_le hsk_pos
    (simpleKrigingVar_le_of_add_posSemidef hΨ hM v hσ.le))
    (simpleKrigingVar_le_krigingVariance (hΨ.add_posSemidef hM).posSemidef F f v hσ.le)

end LoewnerInverseAndSchur

/-! ### 4. Scale- and noise-uniform Stochastic Kriging predictor bounds and compact coercivity -/

section StochasticKrigingUniformBounds

private lemma abs_dotProduct_mulVec_le_sqrt {n : Type*} [Fintype n]
    {A : Matrix n n ℝ} (hA : A.PosDef) (x y : n → ℝ) :
    |x ⬝ᵥ (A *ᵥ y)| ≤ √(x ⬝ᵥ (A *ᵥ x)) * √(y ⬝ᵥ (A *ᵥ y)) := by
  have hcs := hA.star_dotProduct_mulVec_mul_le x y
  simp only [star_trivial, ← sq] at hcs
  have hx : 0 ≤ x ⬝ᵥ (A *ᵥ x) := by
    simpa only [star_trivial] using hA.posSemidef.dotProduct_mulVec_nonneg x
  rw [← Real.sqrt_mul hx, ← Real.sqrt_sq_eq_abs (x ⬝ᵥ (A *ᵥ y))]
  exact Real.sqrt_le_sqrt hcs

private lemma sum_dite_mem_eq {n : Type*} [Fintype n] [DecidableEq n]
    (T : Finset n) (f : T → ℝ) :
    (∑ i : n, if h : i ∈ T then f ⟨i, h⟩ else 0) = ∑ i : T, f i := by
  have h1 : (∑ i : n, if h : i ∈ T then f ⟨i, h⟩ else 0) =
      ∑ i ∈ Finset.univ.filter (· ∈ T), if h : i ∈ T then f ⟨i, h⟩ else 0 := by
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun i _ ↦ by by_cases h : i ∈ T <;> simp [h]
  rw [h1]
  refine Finset.sum_bij (fun i hi ↦ ⟨i, (Finset.mem_filter.mp hi).2⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h) ?_ ?_
  · rintro ⟨b, hb⟩ _; exact ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb⟩, rfl⟩
  · intro a ha; simp [(Finset.mem_filter.mp ha).2]

private lemma sum_dite_ne_eq {T : Type*} [Fintype T] [DecidableEq T]
    (j₀ : T) (f : {k : T // k ≠ j₀} → ℝ) :
    (∑ k : T, if hk : k = j₀ then 0 else f ⟨k, hk⟩) = ∑ r : {k : T // k ≠ j₀}, f r := by
  have h := sum_dite_mem_eq (Finset.univ.erase j₀)
    (fun r : ↥(Finset.univ.erase j₀) ↦ f ⟨r.val, (Finset.mem_erase.mp r.property).1⟩)
  have hL : (∑ k : T, if hk : k = j₀ then 0 else f ⟨k, hk⟩) =
      ∑ k : T, if h : k ∈ Finset.univ.erase j₀ then f ⟨k, (Finset.mem_erase.mp h).1⟩ else 0 :=
    Finset.sum_congr rfl fun k _ ↦ by by_cases hk : k = j₀ <;> simp [hk]
  have hR : (∑ r : ↥(Finset.univ.erase j₀), f ⟨r.val, (Finset.mem_erase.mp r.property).1⟩) =
      ∑ r : {k : T // k ≠ j₀}, f r :=
    Fintype.sum_equiv
      { toFun := fun r ↦ ⟨r.val, (Finset.mem_erase.mp r.property).1⟩
        invFun := fun r ↦ ⟨r.val, Finset.mem_erase.mpr ⟨r.property, Finset.mem_univ _⟩⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl } _ _ (fun _ ↦ rfl)
  rw [hL, h, hR]

private lemma submatrix_quad_le_quad {n : Type*} [Fintype n] [DecidableEq n]
    {Ψ : Matrix n n ℝ} (hΨ : Ψ.PosDef) (T : Finset n) (y : n → ℝ) :
    (fun i : T ↦ y i.val) ⬝ᵥ ((Ψ.submatrix Subtype.val Subtype.val)⁻¹ *ᵥ (fun i : T ↦ y i.val)) ≤
      y ⬝ᵥ (Ψ⁻¹ *ᵥ y) := by
  let ΨT : Matrix T T ℝ := Ψ.submatrix Subtype.val Subtype.val
  have hΨT : ΨT.PosDef := hΨ.submatrix Subtype.coe_injective
  let yT : T → ℝ := fun i ↦ y i.val
  let αT : T → ℝ := ΨT⁻¹ *ᵥ yT
  let α : n → ℝ := fun i ↦ if h : i ∈ T then αT ⟨i, h⟩ else 0
  have hΨT_αT : ΨT *ᵥ αT = yT := by
    dsimp [αT]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hΨT.det_pos.ne'.isUnit, Matrix.one_mulVec]
  have hα_y : α ⬝ᵥ y = αT ⬝ᵥ yT := by
    simp only [dotProduct, α, dite_mul, zero_mul]
    exact sum_dite_mem_eq T (fun i ↦ αT i * y i.val)
  have hα_Ψα : α ⬝ᵥ (Ψ *ᵥ α) = αT ⬝ᵥ (ΨT *ᵥ αT) := by
    simp only [dotProduct, Matrix.mulVec, α, dite_mul, zero_mul, mul_dite, mul_zero]
    rw [sum_dite_mem_eq T (fun i ↦ αT i * ∑ j : n, if h : j ∈ T then Ψ i.val j * αT ⟨j, h⟩ else 0)]
    exact Finset.sum_congr rfl fun i _ ↦ congrArg (αT i * ·)
      (sum_dite_mem_eq T (fun j ↦ Ψ i.val j.val * αT j))
  have hvar := two_mul_dot_sub_quad_le_inv_quad hΨ α y
  rw [hα_y, hα_Ψα, hΨT_αT, dotProduct_comm αT yT] at hvar
  linarith

private lemma inv_trace_le_ones_dotProduct_inv_ones {n : Type*} [Fintype n] [DecidableEq n]
    {Ψ : Matrix n n ℝ} (hΨ : Ψ.PosDef) {T : Finset n} (hT : T.Nonempty) :
    (Ψ.trace)⁻¹ ≤
      (fun _ : T ↦ (1 : ℝ)) ⬝ᵥ ((Ψ.submatrix Subtype.val Subtype.val)⁻¹ *ᵥ (fun _ : T ↦ 1)) := by
  obtain ⟨i₀, hi₀⟩ := hT
  let t₀ : T := ⟨i₀, hi₀⟩
  let ΨT : Matrix T T ℝ := Ψ.submatrix Subtype.val Subtype.val
  have hΨT : ΨT.PosDef := hΨ.submatrix Subtype.coe_injective
  have hdiag_pos : 0 < Ψ i₀ i₀ := hΨ.diag_pos
  let β : T → ℝ := (Ψ i₀ i₀)⁻¹ • Pi.single t₀ (1 : ℝ)
  have hβ_ones : β ⬝ᵥ (fun _ : T ↦ (1 : ℝ)) = (Ψ i₀ i₀)⁻¹ := by
    simp [β, smul_dotProduct, single_dotProduct]
  have hβ_Ψβ : β ⬝ᵥ (ΨT *ᵥ β) = (Ψ i₀ i₀)⁻¹ := by
    have hmul : ΨT *ᵥ β = fun i : T ↦ ΨT i t₀ * (Ψ i₀ i₀)⁻¹ := by
      ext i; simp only [β, Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      rw [Finset.sum_eq_single t₀]
      · simp [mul_comm]
      · intro j _ hj; simp [hj]
      · simp
    rw [hmul]
    simp only [β, smul_dotProduct, single_dotProduct, smul_eq_mul, one_mul, ΨT,
      Matrix.submatrix_apply, t₀]
    field_simp [hdiag_pos.ne']
  have hvar := two_mul_dot_sub_quad_le_inv_quad hΨT β (fun _ ↦ 1)
  rw [hβ_ones, hβ_Ψβ] at hvar
  have hle_tr : Ψ i₀ i₀ ≤ Ψ.trace := Finset.single_le_sum (f := fun j : n ↦ Ψ j j)
    (fun j _ ↦ (hΨ.diag_pos (i := j)).le) (Finset.mem_univ i₀)
  exact (inv_anti₀ hdiag_pos hle_tr).trans (by linarith)

private lemma abs_ordinaryKrigingMean_submatrix_le {n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] {Ψ : Matrix n n ℝ} (hΨ : Ψ.PosDef) {T : Finset n} (hT : T.Nonempty)
    (y : n → ℝ) :
    |ordinaryKrigingMean (Ψ.submatrix Subtype.val Subtype.val) (fun i : T ↦ y i.val)| ≤
      √(Ψ.trace * (y ⬝ᵥ (Ψ⁻¹ *ᵥ y))) := by
  let ΨT : Matrix T T ℝ := Ψ.submatrix Subtype.val Subtype.val
  have hΨT : ΨT.PosDef := hΨ.submatrix Subtype.coe_injective
  let yT : T → ℝ := fun i ↦ y i.val
  let den : ℝ := (fun _ : T ↦ (1 : ℝ)) ⬝ᵥ (ΨT⁻¹ *ᵥ (fun _ : T ↦ (1 : ℝ)))
  have htr_pos : 0 < Ψ.trace := hΨ.trace_pos
  have hden_ge : (Ψ.trace)⁻¹ ≤ den := inv_trace_le_ones_dotProduct_inv_ones hΨ hT
  have hden_pos : 0 < den := lt_of_lt_of_le (inv_pos.mpr htr_pos) hden_ge
  have hcs := abs_dotProduct_mulVec_le_sqrt hΨT.inv (fun _ ↦ 1) yT
  have hquad : yT ⬝ᵥ (ΨT⁻¹ *ᵥ yT) ≤ y ⬝ᵥ (Ψ⁻¹ *ᵥ y) := submatrix_quad_le_quad hΨ T y
  rw [ordinaryKrigingMean_def, abs_div, abs_of_pos hden_pos]
  calc |dotProduct (fun _ ↦ 1) (ΨT⁻¹ *ᵥ yT)| / den
      ≤ (√den * √(yT ⬝ᵥ (ΨT⁻¹ *ᵥ yT))) / den := div_le_div_of_nonneg_right hcs hden_pos.le
    _ = √(yT ⬝ᵥ (ΨT⁻¹ *ᵥ yT)) / √den := by
        have hs : √den ≠ 0 := (Real.sqrt_pos.mpr hden_pos).ne'
        conv_lhs => enter [2]; rw [← Real.mul_self_sqrt hden_pos.le]
        field_simp [hs]
    _ ≤ √(y ⬝ᵥ (Ψ⁻¹ *ᵥ y)) / √((Ψ.trace)⁻¹) :=
        div_le_div₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt hquad)
          (Real.sqrt_pos.mpr (inv_pos.mpr htr_pos)) (Real.sqrt_le_sqrt hden_ge)
    _ = √(Ψ.trace * (y ⬝ᵥ (Ψ⁻¹ *ᵥ y))) := by
        rw [Real.sqrt_inv, div_inv_eq_mul, mul_comm, Real.sqrt_mul htr_pos.le]

private lemma ordinaryKrigingMean_submatrix_equiv {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (e : α ≃ β) (A : Matrix β β ℝ) (w : β → ℝ) :
    ordinaryKrigingMean (A.submatrix e e) (w ∘ e) = ordinaryKrigingMean A w := by
  rw [ordinaryKrigingMean_def, ordinaryKrigingMean_def, Matrix.inv_submatrix_equiv]
  have hmul (z : β → ℝ) : (A⁻¹.submatrix e e *ᵥ (z ∘ e)) = (A⁻¹ *ᵥ z) ∘ e := by
    ext i; simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Function.comp_apply]
    exact Fintype.sum_equiv e _ _ (fun _ ↦ rfl)
  have hdot (z : β → ℝ) : (fun _ : α ↦ (1 : ℝ)) ⬝ᵥ (A⁻¹.submatrix e e *ᵥ (z ∘ e)) =
      (fun _ : β ↦ (1 : ℝ)) ⬝ᵥ (A⁻¹ *ᵥ z) := by
    rw [hmul z]; simp only [dotProduct, Function.comp_apply]
    exact Fintype.sum_equiv e _ _ (fun _ ↦ rfl)
  have h2 : (fun _ : α ↦ (1 : ℝ)) ⬝ᵥ (A⁻¹.submatrix e e *ᵥ (fun _ : α ↦ (1 : ℝ))) =
      (fun _ : β ↦ (1 : ℝ)) ⬝ᵥ (A⁻¹ *ᵥ (fun _ : β ↦ (1 : ℝ))) := hdot (fun _ ↦ 1)
  rw [hdot w, h2]

private lemma schur_ones_dotProduct_inv {T : Type*} [Fintype T] [DecidableEq T]
    {P : Matrix T T ℝ} (hP : P.PosDef) (j₀ : T) (w : T → ℝ) :
    (fun _ : {k : T // k ≠ j₀} ↦ (1 : ℝ)) ⬝ᵥ
        ((P.submatrix Subtype.val Subtype.val)⁻¹ *ᵥ (fun r : {k : T // k ≠ j₀} ↦ w r.val)) =
      (fun _ : T ↦ (1 : ℝ)) ⬝ᵥ (P⁻¹ *ᵥ w) -
        ((P⁻¹ *ᵥ (fun _ : T ↦ (1 : ℝ))) j₀) * ((P⁻¹ *ᵥ w) j₀) / (P⁻¹ j₀ j₀) := by
  let T' := {k : T // k ≠ j₀}
  let P' : Matrix T' T' ℝ := P.submatrix Subtype.val Subtype.val
  have hP' : P'.PosDef := hP.submatrix Subtype.coe_injective
  let u' : T' → ℝ := P'⁻¹ *ᵥ (fun r : T' ↦ w r.val)
  let u₀ : T → ℝ := fun k ↦ if hk : k = j₀ then 0 else u' ⟨k, hk⟩
  have hu₀_ones : (fun _ : T ↦ (1 : ℝ)) ⬝ᵥ u₀ = (fun _ : T' ↦ (1 : ℝ)) ⬝ᵥ u' := by
    simp only [dotProduct, u₀, one_mul]; exact sum_dite_ne_eq j₀ u'
  have hP'u' : P' *ᵥ u' = fun r : T' ↦ w r.val := by
    dsimp [u']
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hP'.det_pos.ne'.isUnit, Matrix.one_mulVec]
  have hPu₀ (k : T) (hk : k ≠ j₀) : (P *ᵥ u₀) k = w k := by
    have h1 : (P *ᵥ u₀) k = (P' *ᵥ u') ⟨k, hk⟩ := by
      simp only [Matrix.mulVec, dotProduct, u₀, mul_dite, mul_zero, P', Matrix.submatrix_apply]
      exact sum_dite_ne_eq j₀ (fun r ↦ P k r.val * u' r)
    rw [h1, hP'u']
  have hPu₀_eq : P *ᵥ u₀ = w + ((P *ᵥ u₀) j₀ - w j₀) • Pi.single j₀ (1 : ℝ) := by
    ext k; by_cases hk : k = j₀
    · subst hk; simp
    · simp [hPu₀ k hk, Pi.single_eq_of_ne hk]
  have hu₀_sol : u₀ = P⁻¹ *ᵥ w + ((P *ᵥ u₀) j₀ - w j₀) • (P⁻¹ *ᵥ Pi.single j₀ (1 : ℝ)) := by
    have hmul := congrArg (P⁻¹ *ᵥ ·) hPu₀_eq
    rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hP.det_pos.ne'.isUnit,
      Matrix.one_mulVec, Matrix.mulVec_add, Matrix.mulVec_smul] at hmul
  have hp : 0 < P⁻¹ j₀ j₀ := hP.inv.diag_pos
  have hj₀_eval := congrFun hu₀_sol j₀
  have hPinv_j₀ : (P⁻¹ *ᵥ Pi.single j₀ (1 : ℝ)) j₀ = P⁻¹ j₀ j₀ := by
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [show u₀ j₀ = 0 by simp [u₀], Pi.add_apply, Pi.smul_apply, smul_eq_mul, hPinv_j₀] at hj₀_eval
  have hdelta : (P *ᵥ u₀) j₀ - w j₀ = -((P⁻¹ *ᵥ w) j₀) / P⁻¹ j₀ j₀ := by
    field_simp [hp.ne']; linarith
  have hdot_sol := congrArg (dotProduct (fun _ : T ↦ (1 : ℝ))) hu₀_sol
  have hones_col : (fun _ : T ↦ (1 : ℝ)) ⬝ᵥ (P⁻¹ *ᵥ Pi.single j₀ (1 : ℝ)) =
      (P⁻¹ *ᵥ (fun _ : T ↦ (1 : ℝ))) j₀ := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hP.inv.isHermitian.isSymm.eq,
      dotProduct_single, mul_one]
  rw [hu₀_ones, dotProduct_add, dotProduct_smul, smul_eq_mul, hdelta, hones_col] at hdot_sol
  rw [hdot_sol]; ring

private lemma ordinaryKrigingMean_eq_of_subsingleton
    {T : Type*} [Fintype T] [DecidableEq T] [Subsingleton T]
    {A : Matrix T T ℝ} (hA : A.PosDef) (j₀ : T) (y : T → ℝ) :
    ordinaryKrigingMean A y = y j₀ := by
  have hy_eq : y = y j₀ • (fun _ : T ↦ (1 : ℝ)) := by ext k; simp [Subsingleton.elim k j₀]
  have hden : (fun _ : T ↦ (1 : ℝ)) ⬝ᵥ (A⁻¹ *ᵥ (fun _ : T ↦ (1 : ℝ))) ≠ 0 :=
    (hA.inv.dotProduct_mulVec_pos fun h0 ↦ absurd (congrFun h0 j₀) one_ne_zero).ne'
  rw [ordinaryKrigingMean_def]
  conv_lhs => rw [hy_eq, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul,
    mul_div_cancel_right₀ _ hden]

private lemma abs_ordinaryKrigingMean_add_single_le_of_nontrivial
    {T : Type*} [Fintype T] [DecidableEq T] [Nontrivial T]
    {P : Matrix T T ℝ} (hP : P.PosDef) (j₀ : T) {u : ℝ} (hu : 0 ≤ u) (y : T → ℝ) :
    |ordinaryKrigingMean (P + Matrix.single j₀ j₀ u) y| ≤
      max |ordinaryKrigingMean P y|
        |ordinaryKrigingMean (P.submatrix (Subtype.val : {k : T // k ≠ j₀} → T) Subtype.val)
          (fun r ↦ y r.val)| := by
  let p : ℝ := P⁻¹ j₀ j₀
  have hp : 0 < p := hP.inv.diag_pos
  have hden_ne : 1 + u * p ≠ 0 := by positivity
  let t : ℝ := u / (1 + u * p)
  let θ : ℝ := t * p
  have hθ_nn : 0 ≤ θ := mul_nonneg (div_nonneg hu (by positivity)) hp.le
  have h1mθ_pos : 0 < 1 - θ := by
    rw [show 1 - θ = (1 + u * p)⁻¹ by dsimp [θ, t]; field_simp [hden_ne]; ring]; positivity
  have hinv_Q := inv_add_single_eq hP.det_pos.ne'.isUnit j₀ hden_ne
  let a : ℝ := (fun _ : T ↦ (1 : ℝ)) ⬝ᵥ (P⁻¹ *ᵥ y)
  let b : ℝ := (fun _ : T ↦ (1 : ℝ)) ⬝ᵥ (P⁻¹ *ᵥ (fun _ : T ↦ (1 : ℝ)))
  let c : ℝ := (P⁻¹ *ᵥ (fun _ : T ↦ (1 : ℝ))) j₀
  let d : ℝ := (P⁻¹ *ᵥ y) j₀
  have hb_pos : 0 < b := hP.inv.dotProduct_mulVec_pos fun h0 ↦ absurd (congrFun h0 j₀) one_ne_zero
  have hcol1 : (fun _ : T ↦ (1 : ℝ)) ⬝ᵥ (P⁻¹.col j₀) = c := by
    simp only [dotProduct, Matrix.col_apply, Matrix.mulVec, c]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [← hP.inv.isHermitian.isSymm.apply k j₀]; ring
  have hvecMulVec (w : T → ℝ) :
      (fun _ : T ↦ (1 : ℝ)) ⬝ᵥ (Matrix.vecMulVec (P⁻¹.col j₀) (P⁻¹.row j₀) *ᵥ w) =
        c * (P⁻¹ *ᵥ w) j₀ := by
    have hmv : Matrix.vecMulVec (P⁻¹.col j₀) (P⁻¹.row j₀) *ᵥ w =
        (P⁻¹.row j₀ ⬝ᵥ w) • P⁻¹.col j₀ := by
      ext k; simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply,
        smul_eq_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun l _ ↦ by ring
    rw [hmv, dotProduct_smul, hcol1, show P⁻¹.row j₀ ⬝ᵥ w = (P⁻¹ *ᵥ w) j₀ from rfl,
      smul_eq_mul, mul_comm]
  have hnum_Q : (fun _ : T ↦ (1 : ℝ)) ⬝ᵥ ((P + Matrix.single j₀ j₀ u)⁻¹ *ᵥ y) =
      a - t * c * d := by
    rw [hinv_Q, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
      hvecMulVec y, smul_eq_mul]; dsimp [a, d]; ring
  have hden_Q : (fun _ : T ↦ (1 : ℝ)) ⬝ᵥ ((P + Matrix.single j₀ j₀ u)⁻¹ *ᵥ
      (fun _ : T ↦ (1 : ℝ))) = b - t * c ^ 2 := by
    rw [hinv_Q, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
      hvecMulVec _, smul_eq_mul]; dsimp [b, c]; ring
  let T' := {k : T // k ≠ j₀}
  obtain ⟨r₀, hr₀⟩ := exists_ne j₀
  have hT'_ne : Nonempty T' := ⟨⟨r₀, hr₀⟩⟩
  let P' : Matrix T' T' ℝ := P.submatrix Subtype.val Subtype.val
  let a' : ℝ := (fun _ : T' ↦ (1 : ℝ)) ⬝ᵥ (P'⁻¹ *ᵥ (fun r : T' ↦ y r.val))
  let b' : ℝ := (fun _ : T' ↦ (1 : ℝ)) ⬝ᵥ (P'⁻¹ *ᵥ (fun _ : T' ↦ (1 : ℝ)))
  have ha'_eq : a' = a - c * d / p := schur_ones_dotProduct_inv hP j₀ y
  have hb'_eq : b' = b - c ^ 2 / p := by
    simpa only [sq] using schur_ones_dotProduct_inv hP j₀ (fun _ ↦ 1)
  have hb'_pos : 0 < b' := (hP.submatrix Subtype.coe_injective).inv.dotProduct_mulVec_pos
    fun h0 ↦ absurd (congrFun h0 ⟨r₀, hr₀⟩) one_ne_zero
  have hnum_split : a - t * c * d = (1 - θ) * a + θ * a' := by
    rw [ha'_eq]; dsimp [θ]; field_simp [hp.ne']; ring
  have hden_split : b - t * c ^ 2 = (1 - θ) * b + θ * b' := by
    rw [hb'_eq]; dsimp [θ]; field_simp [hp.ne']; ring
  have hden_Q_pos : 0 < (1 - θ) * b + θ * b' := by positivity
  let M : ℝ := max |ordinaryKrigingMean P y| |ordinaryKrigingMean P' (fun r ↦ y r.val)|
  have ha_bd : |a| ≤ M * b := by
    have hle : |a / b| ≤ M := (ordinaryKrigingMean_def P y) ▸ le_max_left _ _
    rwa [abs_div, abs_of_pos hb_pos, div_le_iff₀ hb_pos] at hle
  have ha'_bd : |a'| ≤ M * b' := by
    have hle : |a' / b'| ≤ M := (ordinaryKrigingMean_def P' (fun r ↦ y r.val)) ▸ le_max_right _ _
    rwa [abs_div, abs_of_pos hb'_pos, div_le_iff₀ hb'_pos] at hle
  rw [ordinaryKrigingMean_def, hnum_Q, hden_Q, hnum_split, hden_split, abs_div,
    abs_of_pos hden_Q_pos, div_le_iff₀ hden_Q_pos]
  calc |(1 - θ) * a + θ * a'| ≤ |(1 - θ) * a| + |θ * a'| := abs_add_le _ _
    _ = (1 - θ) * |a| + θ * |a'| := by
        rw [abs_mul, abs_mul, abs_of_pos h1mθ_pos, abs_of_nonneg hθ_nn]
    _ ≤ (1 - θ) * (M * b) + θ * (M * b') := by gcongr
    _ = M * ((1 - θ) * b + θ * b') := by ring

private lemma abs_ordinaryKrigingMean_add_diagonal_one_le
    {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {Ψ : Matrix n n ℝ} (hΨ : Ψ.PosDef) {vDiag : n → ℝ} (hv : ∀ i, 0 ≤ vDiag i)
    (y : n → ℝ) :
    |ordinaryKrigingMean (Ψ + Matrix.diagonal vDiag) y| ≤
      √(Ψ.trace * (y ⬝ᵥ (Ψ⁻¹ *ᵥ y))) := by
  classical
  let M : ℝ := √(Ψ.trace * (y ⬝ᵥ (Ψ⁻¹ *ᵥ y)))
  have hind : ∀ k : ℕ, ∀ (S T : Finset n), S.card ≤ k → T.Nonempty → S ⊆ T →
      |ordinaryKrigingMean (Ψ.submatrix Subtype.val Subtype.val +
          Matrix.diagonal (fun i : T ↦ if i.val ∈ S then vDiag i.val else 0))
        (fun i : T ↦ y i.val)| ≤ M := by
    intro k
    induction k with
    | zero =>
      intro S T hcard hT _
      have hS : S = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
      subst hS; simpa using abs_ordinaryKrigingMean_submatrix_le hΨ hT y
    | succ k ih =>
      intro S T hcard hT hST
      rcases Nat.lt_or_eq_of_le hcard with hlt | heq
      · exact ih S T (Nat.lt_succ_iff.mp hlt) hT hST
      · obtain ⟨j, hjS⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
        let j₀ : T := ⟨j, hST hjS⟩
        let S' : Finset n := S.erase j
        have hS'_card : S'.card ≤ k := by
          have hce : S'.card + 1 = S.card := Finset.card_erase_add_one hjS; omega
        have hS'T : S' ⊆ T := (Finset.erase_subset j S).trans hST
        let P : Matrix T T ℝ := Ψ.submatrix Subtype.val Subtype.val +
          Matrix.diagonal (fun i : T ↦ if i.val ∈ S' then vDiag i.val else 0)
        have hP : P.PosDef := (hΨ.submatrix Subtype.coe_injective).add_posSemidef
          (Matrix.PosSemidef.diagonal fun i ↦ by split_ifs <;> [exact hv i.val; exact le_rfl])
        have hP_add : Ψ.submatrix Subtype.val Subtype.val +
            Matrix.diagonal (fun i : T ↦ if i.val ∈ S then vDiag i.val else 0) =
            P + Matrix.single j₀ j₀ (vDiag j) := by
          ext a b
          have hnot : j ∉ S' := Finset.notMem_erase j S
          simp only [P, Matrix.add_apply, Matrix.diagonal_apply, Matrix.single_apply]
          by_cases ha : a = j₀
          · subst ha
            by_cases hb : b = j₀
            · subst hb; simp [j₀, hjS, hnot]
            · simp [Ne.symm hb]
          · by_cases hb : b = j₀
            · subst hb; simp [ha, Ne.symm ha]
            · by_cases hab : a = b
              · subst hab
                have hmem : a.val ∈ S' ↔ a.val ∈ S :=
                  Finset.mem_erase.trans (and_iff_right fun h ↦ ha (Subtype.ext h))
                simp [Ne.symm ha, hmem]
              · simp [hab, Ne.symm ha, Ne.symm hb]
        rw [hP_add]
        by_cases hnt : Nontrivial T
        · refine (abs_ordinaryKrigingMean_add_single_le_of_nontrivial hP j₀ (hv j) _).trans
            (max_le (ih S' T hS'_card hT hS'T) ?_)
          let T' : Finset n := T.erase j
          have hT' : T'.Nonempty := by
            obtain ⟨a, ha⟩ := exists_ne j₀
            exact ⟨a.val, Finset.mem_erase.mpr ⟨fun h ↦ ha (Subtype.ext h), a.property⟩⟩
          have hS'T' : S' ⊆ T' := fun x hx ↦
            Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1, hS'T hx⟩
          let e : T' ≃ {r : T // r ≠ j₀} :=
            { toFun := fun x ↦ ⟨⟨x.val, Finset.mem_of_mem_erase x.property⟩,
                fun h ↦ (Finset.ne_of_mem_erase x.property) (congrArg Subtype.val h)⟩
              invFun := fun r ↦ ⟨r.val.val,
                Finset.mem_erase.mpr ⟨fun h ↦ r.property (Subtype.ext h), r.val.property⟩⟩
              left_inv := fun _ ↦ rfl
              right_inv := fun _ ↦ rfl }
          have hsub_eq : P.submatrix (Subtype.val : {r : T // r ≠ j₀} → T) Subtype.val =
              (Ψ.submatrix Subtype.val Subtype.val +
                Matrix.diagonal (fun i : T' ↦ if i.val ∈ S' then vDiag i.val else 0)).submatrix
                e.symm e.symm := by
            ext r s
            simp only [P, Matrix.submatrix_apply, Matrix.add_apply, Matrix.diagonal_apply, e]
            by_cases hrs : r = s
            · subst hrs; simp
            · simp [Subtype.coe_injective.ne hrs]
          rw [hsub_eq, show (fun r : {r : T // r ≠ j₀} ↦ y r.val.val) =
            (fun i : T' ↦ y i.val) ∘ e.symm from rfl, ordinaryKrigingMean_submatrix_equiv]
          exact ih S' T' hS'_card hT' hS'T'
        · have : Subsingleton T := not_nontrivial_iff_subsingleton.mp hnt
          have hP_pos : (P + Matrix.single j₀ j₀ (vDiag j)).PosDef := hP.add_posSemidef (by
            have hsingle : Matrix.single j₀ j₀ (vDiag j) =
                Matrix.diagonal (Pi.single j₀ (vDiag j)) := by
              ext x z; simp [Matrix.single_apply, Matrix.diagonal_apply, Pi.single_apply]; aesop
            rw [hsingle]
            exact Matrix.PosSemidef.diagonal fun k ↦ by
              rw [Subsingleton.elim k j₀]; simp [hv j])
          rw [ordinaryKrigingMean_eq_of_subsingleton hP_pos j₀ (fun i : T ↦ y i.val),
            ← ordinaryKrigingMean_eq_of_subsingleton hP j₀ (fun i : T ↦ y i.val)]
          exact ih S' T hS'_card hT hS'T
  let e : n ≃ (Finset.univ : Finset n) := (Equiv.subtypeUnivEquiv Finset.mem_univ).symm
  have hmat_eq : Ψ + Matrix.diagonal vDiag =
      (Ψ.submatrix Subtype.val Subtype.val +
        Matrix.diagonal (fun i : (Finset.univ : Finset n) ↦
          if i.val ∈ (Finset.univ : Finset n) then vDiag i.val else 0)).submatrix e e := by
    ext i j; by_cases hij : i = j
    · subst hij; simp [e]
    · simp [e, hij]
  rw [hmat_eq, show y = (fun i : (Finset.univ : Finset n) ↦ y i.val) ∘ e from rfl,
    ordinaryKrigingMean_submatrix_equiv]
  exact hind Finset.univ.card Finset.univ Finset.univ le_rfl Finset.univ_nonempty
    (Finset.Subset.refl _)

private lemma smul_add_diagonal_eq {n : Type*} [DecidableEq n]
    (Ψ : Matrix n n ℝ) {τ : ℝ} (hτ : τ ≠ 0) (vDiag : n → ℝ) :
    let v' : n → ℝ := fun i ↦ (τ ^ 2)⁻¹ * vDiag i
    τ ^ 2 • Ψ + Matrix.diagonal vDiag = τ ^ 2 • (Ψ + Matrix.diagonal v') := by
  ext i j; by_cases hij : i = j
  · subst hij; simp; field_simp [pow_ne_zero 2 hτ]
  · simp [hij]

private lemma ordinaryKrigingMean_smul_eq {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.PosDef) {c : ℝ} (hc : 0 < c) (y : n → ℝ) :
    ordinaryKrigingMean (c • A) y = ordinaryKrigingMean A y := by
  have : Invertible c := invertibleOfNonzero hc.ne'
  have hinv : (c • A)⁻¹ = c⁻¹ • A⁻¹ := by
    rw [Matrix.inv_smul _ c hA.det_pos.ne'.isUnit, invOf_eq_inv]
  rw [ordinaryKrigingMean_def, ordinaryKrigingMean_def, hinv, Matrix.smul_mulVec,
    Matrix.smul_mulVec, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    mul_div_mul_left _ _ (inv_ne_zero hc.ne')]

/-- **Scale- and noise-uniform ordinary kriging mean bound**: for a nonempty positive definite
base correlation matrix $\Psi \succ 0$, arbitrary scaling $\tau \in \mathbb{R}$, and arbitrary
nonnegative diagonal noise variances $v_{\mathrm{diag}} \ge 0$, the ordinary kriging GLS mean
satisfies
$\bigl|\hat{\mu}_{\mathrm{OK}}(\tau^2 \Psi + \mathrm{diag}(v_{\mathrm{diag}}), y)\bigr| \le
\sqrt{\mathrm{tr}(\Psi) \, y^\top \Psi^{-1} y}$,
uniformly independent of both $v_{\mathrm{diag}}$ and $\tau$. -/
theorem abs_ordinaryKrigingMean_add_diagonal_le {n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] {Ψ : Matrix n n ℝ} (hΨ : Ψ.PosDef) (τ : ℝ) {vDiag : n → ℝ}
    (hv : ∀ i, 0 ≤ vDiag i) (y : n → ℝ) :
    |ordinaryKrigingMean (τ ^ 2 • Ψ + Matrix.diagonal vDiag) y| ≤
      √(Ψ.trace * (y ⬝ᵥ (Ψ⁻¹ *ᵥ y))) := by
  by_cases hτ : τ = 0
  · subst hτ
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_smul, zero_add]
    by_cases h0 : ∃ i, vDiag i = 0
    · obtain ⟨i₀, hi₀⟩ := h0
      have hdet0 : (Matrix.diagonal vDiag).det = 0 := by
        rw [Matrix.det_diagonal]; exact Finset.prod_eq_zero (Finset.mem_univ i₀) hi₀
      have hinv0 : (Matrix.diagonal vDiag)⁻¹ = 0 :=
        Matrix.nonsing_inv_apply_not_isUnit _ (by simp [hdet0])
      simp only [ordinaryKrigingMean_def, hinv0, Matrix.zero_mulVec, dotProduct_zero, div_zero,
        abs_zero]
      exact Real.sqrt_nonneg _
    · push Not at h0
      have hv_pos : ∀ i, 0 < vDiag i := fun i ↦ lt_of_le_of_ne (hv i) (Ne.symm (h0 i))
      have hinv_eq : (Matrix.diagonal vDiag)⁻¹ = Matrix.diagonal (fun i ↦ (vDiag i)⁻¹) := by
        refine Matrix.inv_eq_right_inv ?_
        rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
        congr 1; ext i; exact mul_inv_cancel₀ (hv_pos i).ne'
      have hden_pos : 0 < ∑ i : n, (vDiag i)⁻¹ :=
        Finset.sum_pos (fun i _ ↦ inv_pos.mpr (hv_pos i)) Finset.univ_nonempty
      have hy_bd (i : n) : |y i| ≤ √(Ψ.trace * (y ⬝ᵥ (Ψ⁻¹ *ᵥ y))) := by
        have hsub :=
          abs_ordinaryKrigingMean_submatrix_le hΨ (T := {i}) (Finset.singleton_nonempty i) y
        let t₀ : ({i} : Finset n) := ⟨i, Finset.mem_singleton_self i⟩
        have hP := hΨ.submatrix
          (Subtype.coe_injective : Function.Injective (Subtype.val : ({i} : Finset n) → n))
        rwa [ordinaryKrigingMean_eq_of_subsingleton hP t₀ _] at hsub
      have hnum_eq : (fun _ : n ↦ (1 : ℝ)) ⬝ᵥ ((Matrix.diagonal vDiag)⁻¹ *ᵥ y) =
          ∑ i : n, (vDiag i)⁻¹ * y i := by simp [hinv_eq, dotProduct, Matrix.mulVec_diagonal]
      have hden_eq : (fun _ : n ↦ (1 : ℝ)) ⬝ᵥ ((Matrix.diagonal vDiag)⁻¹ *ᵥ
          (fun _ : n ↦ (1 : ℝ))) = ∑ i : n, (vDiag i)⁻¹ := by
        simp [hinv_eq, dotProduct, Matrix.mulVec_diagonal]
      rw [ordinaryKrigingMean_def, hnum_eq, hden_eq, abs_div, abs_of_pos hden_pos,
        div_le_iff₀ hden_pos]
      calc |∑ i : n, (vDiag i)⁻¹ * y i| ≤ ∑ i : n, |(vDiag i)⁻¹ * y i| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i : n, (vDiag i)⁻¹ * |y i| := Finset.sum_congr rfl fun i _ ↦ by
            rw [abs_mul, abs_of_pos (inv_pos.mpr (hv_pos i))]
        _ ≤ ∑ i : n, (vDiag i)⁻¹ * √(Ψ.trace * (y ⬝ᵥ (Ψ⁻¹ *ᵥ y))) :=
            Finset.sum_le_sum fun i _ ↦
              mul_le_mul_of_nonneg_left (hy_bd i) (inv_pos.mpr (hv_pos i)).le
        _ = √(Ψ.trace * (y ⬝ᵥ (Ψ⁻¹ *ᵥ y))) * ∑ i : n, (vDiag i)⁻¹ := by
            rw [← Finset.sum_mul, mul_comm]
  · let v' : n → ℝ := fun i ↦ (τ ^ 2)⁻¹ * vDiag i
    have hv' : ∀ i, 0 ≤ v' i := fun i ↦ mul_nonneg (inv_nonneg.mpr (sq_nonneg τ)) (hv i)
    have hP' : (Ψ + Matrix.diagonal v').PosDef :=
      hΨ.add_posSemidef (Matrix.PosSemidef.diagonal hv')
    rw [smul_add_diagonal_eq Ψ hτ vDiag, ordinaryKrigingMean_smul_eq hP' (sq_pos_of_ne_zero hτ)]
    exact abs_ordinaryKrigingMean_add_diagonal_one_le hΨ hv' y

/-- **Noise-uniform Stochastic Kriging predictive mean bound**: for a nonempty positive definite
covariance matrix $\Psi \succ 0$ and arbitrary nonnegative diagonal observation noise
$v_{\mathrm{diag}} \ge 0$, the universal kriging mean at constant trend satisfies
$\bigl|\mu_{\mathrm{UK}}(\Psi + \mathrm{diag}(v_{\mathrm{diag}}),
F_{\mathrm{const}}, y, (1), v)\bigr| \le
\sqrt{\mathrm{tr}(\Psi) \, y^\top \Psi^{-1} y} +
\sqrt{y^\top \Psi^{-1} y} \sqrt{v^\top \Psi^{-1} v}$,
uniformly independent of $v_{\mathrm{diag}}$. -/
theorem abs_krigingMean_add_diagonal_le {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {Ψ : Matrix n n ℝ} (hΨ : Ψ.PosDef) {vDiag : n → ℝ} (hv : ∀ i, 0 ≤ vDiag i)
    (y v : n → ℝ) :
    |krigingMean (Ψ + Matrix.diagonal vDiag) (constDesign n) y (fun _ ↦ 1) v| ≤
      √(Ψ.trace * (y ⬝ᵥ (Ψ⁻¹ *ᵥ y))) + √(y ⬝ᵥ (Ψ⁻¹ *ᵥ y)) * √(v ⬝ᵥ (Ψ⁻¹ *ᵥ v)) := by
  let Ψv : Matrix n n ℝ := Ψ + Matrix.diagonal vDiag
  have hΨv : Ψv.PosDef := hΨ.add_posSemidef (Matrix.PosSemidef.diagonal hv)
  have hle_mat : Ψ ≤ Ψv :=
    Matrix.le_iff.mpr (by simpa only [Ψv, add_sub_cancel_left] using Matrix.PosSemidef.diagonal hv)
  rw [krigingMean_constDesign hΨv.isHermitian.isSymm y v, simpleKrigingMean_def]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · simpa only [one_pow, one_smul] using abs_ordinaryKrigingMean_add_diagonal_le hΨ 1 hv y
  · have hcs := abs_dotProduct_mulVec_le_sqrt hΨv.inv
      (y - ordinaryKrigingMean Ψv y • (fun _ ↦ 1)) v
    have hgls : (y - ordinaryKrigingMean Ψv y • (fun _ ↦ 1)) ⬝ᵥ
        (Ψv⁻¹ *ᵥ (y - ordinaryKrigingMean Ψv y • (fun _ ↦ 1))) ≤ y ⬝ᵥ (Ψv⁻¹ *ᵥ y) := by
      have hinj : Function.Injective (constDesign n).mulVec := by
        obtain ⟨i₀⟩ := ‹Nonempty n›
        intro a b hab; ext j; fin_cases j
        simpa [Matrix.mulVec, dotProduct] using congrFun hab i₀
      have hopt := glsResidualSq_glsEstimator_le hΨv hinj y 0
      rw [glsResidualSq_def, glsResidualSq_def, Matrix.mulVec_zero, sub_zero] at hopt
      have hconst_vec : (constDesign n) *ᵥ glsEstimator Ψv (constDesign n) y =
          ordinaryKrigingMean Ψv y • (fun _ : n ↦ (1 : ℝ)) := by
        ext i; simp [Matrix.mulVec, dotProduct, glsEstimator_constDesign_apply]
      rwa [hconst_vec] at hopt
    exact hcs.trans (mul_le_mul
      (Real.sqrt_le_sqrt (hgls.trans (dotProduct_inv_mulVec_le_of_le hΨ hle_mat y)))
      (Real.sqrt_le_sqrt (dotProduct_inv_mulVec_le_of_le hΨ hle_mat v))
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

/-- **Scale- and noise-uniform Stochastic Kriging predictive mean bound**: for $\Psi \succ 0$,
arbitrary scaling $\tau \in \mathbb{R}$, and nonnegative diagonal noise $v_{\mathrm{diag}} \ge 0$,
$\bigl|\mu_{\mathrm{UK}}(\tau^2 \Psi + \mathrm{diag}(v_{\mathrm{diag}}), F_{\mathrm{const}},
y, (1), \tau^2 v)\bigr| \le
\sqrt{\mathrm{tr}(\Psi) \, y^\top \Psi^{-1} y} +
\sqrt{y^\top \Psi^{-1} y} \sqrt{v^\top \Psi^{-1} v}$,
uniformly independent of both $v_{\mathrm{diag}}$ and $\tau$. -/
theorem abs_krigingMean_smul_add_diagonal_le {n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] {Ψ : Matrix n n ℝ} (hΨ : Ψ.PosDef) (τ : ℝ) {vDiag : n → ℝ}
    (hv : ∀ i, 0 ≤ vDiag i) (y v : n → ℝ) :
    |krigingMean (τ ^ 2 • Ψ + Matrix.diagonal vDiag) (constDesign n) y (fun _ ↦ 1)
        (τ ^ 2 • v)| ≤
      √(Ψ.trace * (y ⬝ᵥ (Ψ⁻¹ *ᵥ y))) + √(y ⬝ᵥ (Ψ⁻¹ *ᵥ y)) * √(v ⬝ᵥ (Ψ⁻¹ *ᵥ v)) := by
  by_cases hτ : τ = 0
  · subst hτ
    have hsymm : (Matrix.diagonal vDiag).IsSymm := Matrix.isSymm_diagonal vDiag
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_smul, zero_add]
    rw [krigingMean_constDesign hsymm, simpleKrigingMean_zero_cov]
    have h1 := abs_ordinaryKrigingMean_add_diagonal_le hΨ 0 hv y
    rw [zero_pow two_ne_zero, zero_smul, zero_add] at h1
    exact h1.trans (le_add_of_nonneg_right (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
  · have hτ2 : 0 < τ ^ 2 := sq_pos_of_ne_zero hτ
    let v' : n → ℝ := fun i ↦ (τ ^ 2)⁻¹ * vDiag i
    have hv' : ∀ i, 0 ≤ v' i := fun i ↦ mul_nonneg (inv_nonneg.mpr (sq_nonneg τ)) (hv i)
    have hP' : (Ψ + Matrix.diagonal v').PosDef :=
      hΨ.add_posSemidef (Matrix.PosSemidef.diagonal hv')
    have : Invertible (τ ^ 2) := invertibleOfNonzero hτ2.ne'
    have hinv_smul : (τ ^ 2 • (Ψ + Matrix.diagonal v'))⁻¹ =
        (τ ^ 2)⁻¹ • (Ψ + Matrix.diagonal v')⁻¹ := by
      rw [Matrix.inv_smul _ (τ ^ 2) hP'.det_pos.ne'.isUnit, invOf_eq_inv]
    have hkrig_eq : krigingMean (τ ^ 2 • Ψ + Matrix.diagonal vDiag) (constDesign n) y
        (fun _ ↦ 1) (τ ^ 2 • v) =
        krigingMean (Ψ + Matrix.diagonal v') (constDesign n) y (fun _ ↦ 1) v := by
      rw [smul_add_diagonal_eq Ψ hτ vDiag,
        krigingMean_constDesign (hP'.smul hτ2).isHermitian.isSymm,
        krigingMean_constDesign hP'.isHermitian.isSymm, simpleKrigingMean_def,
        simpleKrigingMean_def, ordinaryKrigingMean_smul_eq hP' hτ2 y, hinv_smul,
        Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul, inv_mul_cancel₀ hτ2.ne', one_smul]
    rw [hkrig_eq]
    exact abs_krigingMean_add_diagonal_le hΨ hv' y v

/-- **Uniform positive coercivity on a compact hyperparameter box**: for a finite set of
distinct points $p : X \to \mathbb{R}^\iota$ (`Function.Injective p`) and any compact box
$\prod_j [\varphi_{\min, j}, \varphi_{\max, j}]$ with $\varphi_{\min, j} > 0$, there exists a
uniform coercivity constant $c > 0$ such that
$c \, w^\top w \le w^\top K_S(\varphi) w$ for every $\varphi$ in the box, every subset
$S : \mathrm{Finset}\ X$, and every vector $w : S \to \mathbb{R}$. -/
theorem exists_pos_coercivity_on_compact_box {ι X : Type*} [Fintype ι] [Finite X]
    {φMin φMax : ι → ℝ} (hφMin : ∀ j, 0 < φMin j)
    {p : X → (ι → ℝ)} (hp : Function.Injective p) :
    ∃ c : ℝ, 0 < c ∧
      ∀ φ : ι → ℝ, (∀ j, φ j ∈ Set.Icc (φMin j) (φMax j)) →
        ∀ (S : Finset X) (w : S → ℝ),
          c * (w ⬝ᵥ w) ≤
            w ⬝ᵥ ((Matrix.of fun i j : S ↦ gaussianRBFKernel φ (p i.val) (p j.val)) *ᵥ w) := by
  classical
  let _ : Fintype X := Fintype.ofFinite X
  let B : Set (ι → ℝ) := Set.pi Set.univ fun j ↦ Set.Icc (φMin j) (φMax j)
  have : CompactSpace B := isCompact_iff_compactSpace.mp (isCompact_univ_pi fun _ ↦ isCompact_Icc)
  let A : B → Matrix X X ℝ := fun φ ↦ Matrix.of fun i j ↦ gaussianRBFKernel φ.val (p i) (p j)
  have hA_cont : Continuous A := by
    refine continuous_matrix fun i j ↦ ?_
    simp only [A, Matrix.of_apply, gaussianRBFKernel_def]
    exact Real.continuous_exp.comp (continuous_neg.comp (continuous_finsetSum Finset.univ
      fun k _ ↦ (((continuous_apply k).comp continuous_subtypeVal).mul continuous_const)))
  have hA_pos : ∀ φ : B, (A φ).PosDef := fun φ ↦
    posDef_gaussianRBFKernel_submatrix (fun j ↦ lt_of_lt_of_le (hφMin j)
        (φ.property j trivial).1) hp
  obtain ⟨c, _, hc_pos, _, hbd⟩ := TauCeti.exists_uniform_quadratic_bounds A hA_cont hA_pos
  refine ⟨c, hc_pos, fun φ hφ S w ↦ ?_⟩
  let φB : B := ⟨φ, fun j _ ↦ hφ j⟩
  let wVec : X → ℝ := fun x ↦ if h : x ∈ S then w ⟨x, h⟩ else 0
  let ξ : EuclideanSpace ℝ X := WithLp.toLp 2 wVec
  have hnorm_sq : ‖ξ‖ ^ 2 = w ⬝ᵥ w := by
    rw [EuclideanSpace.norm_sq_eq]
    have hpt (x : X) : ‖ξ x‖ ^ 2 = if h : x ∈ S then w ⟨x, h⟩ * w ⟨x, h⟩ else 0 := by
      rw [Real.norm_eq_abs, sq_abs, sq]; change wVec x * wVec x = _
      by_cases h : x ∈ S <;> simp [wVec, h]
    simp_rw [hpt]
    exact sum_dite_mem_eq S (fun i ↦ w i * w i)
  have hquad : (A φB).toQuadraticForm' ξ =
      w ⬝ᵥ ((Matrix.of fun i j : S ↦ gaussianRBFKernel φ (p i.val) (p j.val)) *ᵥ w) := by
    rw [Matrix.toQuadraticForm'_apply]
    change wVec ⬝ᵥ (A φB *ᵥ wVec) = _
    simp only [dotProduct, Matrix.mulVec, wVec, dite_mul, zero_mul, mul_dite, mul_zero, A,
      Matrix.of_apply, φB]
    rw [sum_dite_mem_eq S (fun i ↦ w i * ∑ j : X,
      if h : j ∈ S then gaussianRBFKernel φ (p i.val) (p j) * w ⟨j, h⟩ else 0)]
    exact Finset.sum_congr rfl fun i _ ↦ congrArg (w i * ·)
      (sum_dite_mem_eq S (fun j ↦ gaussianRBFKernel φ (p i.val) (p j.val) * w j))
  simpa only [hnorm_sq, hquad] using (hbd φB ξ).1

end StochasticKrigingUniformBounds

/-! ### 5. Nontrivial `Fin 2` witnesses -/

section FinTwoWitnesses

/-- Concrete nontrivial `Fin 2` witness package verifying strict positive definiteness, strict
Loewner separation, and strict Kriging predictive variance positivity under diagonal noise. -/
private theorem exists_nontrivial_gaussianRBF_finTwo_witness :
    let φ₁ : Fin 1 → ℝ := fun _ ↦ 1
    let φ₂ : Fin 1 → ℝ := fun _ ↦ 4
    let x : Fin 2 → (Fin 1 → ℝ) := ![fun _ ↦ 0, fun _ ↦ 1]
    let xStar : Fin 1 → ℝ := fun _ ↦ 2
    let Ψ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ gaussianRBFKernel φ₁ (x i) (x j)
    let v : Fin 2 → ℝ := fun i ↦ gaussianRBFKernel φ₁ (x i) xStar
    let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
    Ψ.PosDef ∧ 0 < Ψ.det ∧ Ψ 0 1 < 1 ∧
      Matrix.PosSemidef ((2 : ℝ) • gaussianRBFKernel φ₂ - gaussianRBFKernel φ₁) ∧
      ((2 : ℝ) • gaussianRBFKernel φ₂ - gaussianRBFKernel φ₁) (fun _ ↦ 0) (fun _ ↦ 0) = 1 ∧
      (∀ C : ℝ, ¬ Matrix.PosSemidef (C • gaussianRBFKernel φ₁ - gaussianRBFKernel φ₂)) ∧
      0 < simpleKrigingVar Ψ v 1 ∧
      simpleKrigingVar Ψ v 1 ≤ simpleKrigingVar (Ψ + M) v 1 ∧
      0 < krigingVariance (Ψ + M) (constDesign (Fin 2)) 1 1 (fun _ ↦ 1) v := by
  dsimp only
  let φ₁ : Fin 1 → ℝ := fun _ ↦ 1
  let φ₂ : Fin 1 → ℝ := fun _ ↦ 4
  let x : Fin 2 → (Fin 1 → ℝ) := ![fun _ ↦ 0, fun _ ↦ 1]
  let xStar : Fin 1 → ℝ := fun _ ↦ 2
  let Ψ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ gaussianRBFKernel φ₁ (x i) (x j)
  let v : Fin 2 → ℝ := fun i ↦ gaussianRBFKernel φ₁ (x i) xStar
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
  have hx_inj : Function.Injective x := by
    intro i j hij; fin_cases i <;> fin_cases j
    · rfl
    · have := congrFun hij 0; norm_num [x] at this
    · have := congrFun hij 0; norm_num [x] at this
    · rfl
  have hΨ : Ψ.PosDef := posDef_gaussianRBFKernel_submatrix (fun _ ↦ zero_lt_one) hx_inj
  have hne01 : x 0 ≠ x 1 := fun h ↦ absurd (hx_inj h) (by decide)
  have hloew : Matrix.PosSemidef ((2 : ℝ) • gaussianRBFKernel φ₂ - gaussianRBFKernel φ₁) := by
    have h := posSemidef_sub_gaussianRBFKernel_of_le (φ₁ := φ₁) (φ₂ := φ₂)
      (fun _ ↦ zero_lt_one) (fun _ ↦ by norm_num [φ₁, φ₂])
    have hprod : (∏ j : Fin 1, Real.sqrt (φ₂ j / φ₁ j)) = 2 := by
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_one, φ₁, φ₂, div_one]
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    rwa [hprod] at h
  have haug_inj : Function.Injective (Sum.elim x (fun _ : Fin 1 ↦ xStar)) := by
    intro a b hab; rcases a with i | i <;> rcases b with j | j
    · exact congrArg Sum.inl (hx_inj hab)
    · have h0 := congrFun hab 0; fin_cases i <;> norm_num [x, xStar] at h0
    · have h0 := congrFun hab 0; fin_cases j <;> norm_num [x, xStar] at h0
    · exact congrArg Sum.inr (Subsingleton.elim i j)
  have hB : (Matrix.fromBlocks Ψ (Matrix.replicateCol (Fin 1) v)
      (Matrix.replicateRow (Fin 1) v) (1 : Matrix (Fin 1) (Fin 1) ℝ)).PosDef := by
    have hsub := posDef_gaussianRBFKernel_submatrix (φ := φ₁) (fun _ ↦ zero_lt_one) haug_inj
    have heq : (Matrix.of fun i j : Fin 2 ⊕ Fin 1 ↦
        gaussianRBFKernel φ₁ (Sum.elim x (fun _ ↦ xStar) i)
          (Sum.elim x (fun _ ↦ xStar) j)) =
        Matrix.fromBlocks Ψ (Matrix.replicateCol (Fin 1) v)
          (Matrix.replicateRow (Fin 1) v) (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      ext (i | i) (j | j)
      · rfl
      · simp [v]
      · simp [v, gaussianRBFKernel_symm]
      · fin_cases i; fin_cases j; simp [gaussianRBFKernel_self]
    exact heq ▸ hsub
  have hM : M.PosSemidef := Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  refine ⟨hΨ, hΨ.det_pos, gaussianRBFKernel_lt_one_of_ne (fun _ ↦ zero_lt_one) hne01, hloew,
    by simp [gaussianRBFKernel_self]; norm_num,
    fun C ↦ not_posSemidef_sub_gaussianRBFKernel_one_of_lt zero_lt_one (by norm_num) C,
    simpleKrigingVar_pos_of_fromBlocks_posDef hB zero_lt_one,
    simpleKrigingVar_le_of_add_posSemidef hΨ hM v zero_le_one,
    krigingVariance_pos_of_add_posSemidef hB hM (constDesign (Fin 2)) (fun _ ↦ 1) zero_lt_one⟩

end FinTwoWitnesses

end ProbabilityTheory
