module

public import PaperLib.Analysis.OrthogonalPolynomials.Hermite
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Analysis.Complex.Wirtinger.Basic

import PaperLib.Analysis.SpecialFunctions.LogCosine
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import TauCeti.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Complex-Scaled Hermite Polynomials, Parametric Complex Gaussians, and Wirtinger Gradients

This module develops the theory of complex-scaled physicists' Hermite polynomials, parametric
complex Gaussian functions in $L^2(\mathbb{R}, \mathbb{C})$, closed-form monomial Gaussian
moments, parametric differentiation under the integral sign, and Wirtinger derivatives of
complex inner products and polynomial-weighted Gaussian pairings.

## Main declarations

* `Polynomial.complexScaledHermite`, `Polynomial.complexScaledHermite_def`,
  `Polynomial.complexScaledHermite_zero`, `Polynomial.complexScaledHermite_one`,
  `Polynomial.complexScaledHermite_add_two`, `Polynomial.complexScaledHermite_succ`,
  `Polynomial.complexScaledHermite_two`,
  `Polynomial.derivative_complexScaledHermite_succ`,
  `Polynomial.derivative_complexScaledHermite`,
  `Polynomial.complexScaledHermite_succ_eq_two_mul_X_add_derivative`,
  `Polynomial.degree_complexScaledHermite`, `Polynomial.natDegree_complexScaledHermite`,
  `Polynomial.leadingCoeff_complexScaledHermite`, `Polynomial.complexScaledHermite_ne_zero`,
  `Polynomial.aeval_complexScaledHermite_eq_physicistsHermite`:
  complex-scaled physicists' Hermite polynomials
  $\tilde{H}_n(x) = (-\mathrm{i})^n H_n(\mathrm{i}x)$.
* `Complex.paramGaussian`, `Complex.paramGaussian_def`,
  `Complex.paramGaussian_mul_paramGaussian`, `Complex.star_paramGaussian`,
  `Complex.continuous_paramGaussian`, `Complex.measurable_paramGaussian`,
  `Complex.norm_paramGaussian`, `Complex.integrable_pow_mul_paramGaussian`,
  `Complex.integrable_paramGaussian`, `Complex.integrable_eval_mul_paramGaussian`,
  `Complex.memLp_pow_mul_paramGaussian`, `Complex.memLp_paramGaussian`,
  `Complex.memLp_eval_mul_paramGaussian`, `Complex.paramGaussianLp`,
  `Complex.paramGaussianLp_def`, `Complex.coeFn_paramGaussianLp_ae`,
  `Complex.evalParamGaussianLp`, `Complex.evalParamGaussianLp_def`,
  `Complex.coeFn_evalParamGaussianLp_ae`, `Complex.evalParamGaussianLp_one`:
  parametric complex Gaussians $\exp(-a x^2 + \kappa x + \gamma)$ and their
  $L^2(\mathbb{R}, \mathbb{C})$ embeddings for $\mathrm{Re}(a) > 0$.
* `Complex.abs_arg_cpow_half_lt_pi_div_four`, `Complex.cpow_half_re_pos`,
  `Complex.ofReal_div_cpow_of_arg_ne_pi`, `Complex.ofReal_pi_div_cpow_half`:
  principal square-root branch estimates on the open right half-plane.
* `Complex.gaussianMoment`, `Complex.gaussianMoment_def`, `Complex.star_gaussianMoment`,
  `Complex.gaussianMoment_zero`, `Complex.gaussianMoment_eq_complexScaledHermite`,
  `Complex.hasFDerivAt_gaussianMoment`, `Complex.differentiableAt_gaussianMoment`,
  `Complex.differentiableOn_gaussianMoment`, `Complex.hasDerivAt_gaussianMoment_left`,
  `Complex.hasDerivAt_gaussianMoment_middle`, `Complex.hasDerivAt_gaussianMoment_right`:
  monomial Gaussian integrals and their holomorphic parameter derivatives.
* `Complex.wirtingerDeriv_inner`, `Complex.conjWirtingerDeriv_inner`,
  `Complex.wirtingerDeriv_star_mul`, `Complex.wirtingerDeriv_fun_sum`,
  `Complex.coeff_map_star_mul`, `Complex.integral_star_eval_paramGaussian_mul`,
  `Complex.inner_evalParamGaussianLp`, `Complex.inner_paramGaussianLp`,
  `Complex.hasFDerivAt_powParamGaussianLp`, `Complex.hasFDerivAt_evalParamGaussianLp`,
  `Complex.wirtingerDeriv_inner_evalParamGaussianLp`,
  `Complex.wirtingerDeriv_integral_star_paramGaussian_left`,
  `Complex.wirtingerDeriv_integral_star_paramGaussian_right`:
  Wirtinger calculus for complex inner products and polynomial-weighted Gaussian pairings.
* `Complex.gaussianMoment_zero_one_zero_zero`, `Complex.gaussianMoment_two_one_zero_zero`,
  `Complex.not_integrable_paramGaussian_zero`, `Complex.integrable_paramGaussian_iff`:
  positive and negative benchmark witnesses.

## References

* Eddy de Leon, Caroline Lasser, *Residual-Based Time Discretization on Nonlinear Approximation
  Manifolds: Analysis and Gaussian Applications*, arXiv:2607.15086 (2026) (source licensed under
  CC BY 4.0).
-/

@[expose] public section

open PaperLib.Polynomial

noncomputable section

open Filter MeasureTheory Polynomial Set
open scoped ComplexConjugate InnerProductSpace Nat Topology

namespace Polynomial

/-! ### 1. Complex-Scaled Physicists' Hermite Polynomials -/

/-- The `n`-th complex-scaled physicists' Hermite polynomial `H̃ₙ ∈ ℤ[X]`, defined recursively by
`H̃₀ = 1`, `H̃₁ = 2X`, and `H̃_{n+2} = 2X · H̃_{n+1} + 2(n + 1) · H̃ₙ`. Over `ℂ`, it satisfies
`H̃ₙ(z) = (-i)ⁿ Hₙ(i z)`. -/
def complexScaledHermite : ℕ → ℤ[X]
  | 0 => 1
  | 1 => 2 * X
  | n + 2 =>
    2 * X * complexScaledHermite (n + 1) + (2 * (n + 1) : ℤ) • complexScaledHermite n

/-- Defining recursive characterization of `complexScaledHermite`. -/
theorem complexScaledHermite_def (n : ℕ) :
    complexScaledHermite n = match n with
      | 0 => 1
      | 1 => 2 * X
      | k + 2 =>
        2 * X * complexScaledHermite (k + 1) + (2 * (k + 1) : ℤ) • complexScaledHermite k := by
  cases n with | zero => rfl | succ k => cases k <;> rfl

/-- The zeroth complex-scaled physicists' Hermite polynomial is `1`. -/
@[simp, grind =] theorem complexScaledHermite_zero : complexScaledHermite 0 = 1 := rfl

/-- The first complex-scaled physicists' Hermite polynomial is `2 * X`. -/
@[simp, grind =] theorem complexScaledHermite_one : complexScaledHermite 1 = 2 * X := rfl

/-- Three-term recurrence for the complex-scaled physicists' Hermite polynomials:
`H̃_{n+2} = 2X · H̃_{n+1} + 2(n + 1) · H̃ₙ`. -/
@[simp, grind =] theorem complexScaledHermite_add_two (n : ℕ) :
    complexScaledHermite (n + 2) =
      2 * X * complexScaledHermite (n + 1) + (2 * (n + 1) : ℤ) • complexScaledHermite n := rfl

/-- Index-shifted three-term recurrence `H̃_{n+1} = 2X · H̃ₙ + 2n · H̃_{n-1}`, valid for all
`n : ℕ`. -/
theorem complexScaledHermite_succ (n : ℕ) :
    complexScaledHermite (n + 1) =
      2 * X * complexScaledHermite n + (2 * n : ℤ) • complexScaledHermite (n - 1) := by
  cases n with | zero => simp | succ n => simp

/-- Explicit formula for `complexScaledHermite 2`: `H̃₂ = 4X² + 2`. -/
theorem complexScaledHermite_two : complexScaledHermite 2 = 4 * X ^ 2 + 2 := by
  rw [complexScaledHermite_add_two 0, complexScaledHermite_one, complexScaledHermite_zero]
  simp only [Nat.cast_zero, zero_add, mul_one, zsmul_eq_mul, Int.cast_ofNat]; ring

/-- Lowering derivative identity for complex-scaled physicists' Hermite polynomials:
`H̃'_{n+1} = 2(n + 1) · H̃ₙ`. -/
theorem derivative_complexScaledHermite_succ (n : ℕ) :
    derivative (complexScaledHermite (n + 1)) =
      (2 * (n + 1) : ℤ) • complexScaledHermite n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => rw [complexScaledHermite_two, complexScaledHermite_one]; simp [zsmul_eq_mul]
  | more n ih1 ih2 =>
    rw [complexScaledHermite_add_two (n + 1), derivative_add, derivative_mul, derivative_mul,
      derivative_ofNat, zero_mul, derivative_X, mul_one, zero_add, ih2, derivative_smul, ih1]
    simp only [zsmul_eq_mul, Int.cast_mul, Int.cast_ofNat, Nat.cast_add, Nat.cast_one,
      complexScaledHermite_add_two n]
    push_cast; ring

/-- Lowering derivative identity at index `n`: `H̃'ₙ = 2n · H̃_{n-1}`. -/
@[simp]
theorem derivative_complexScaledHermite (n : ℕ) :
    derivative (complexScaledHermite n) = (2 * n : ℤ) • complexScaledHermite (n - 1) := by
  cases n with | zero => simp | succ n => simpa using derivative_complexScaledHermite_succ n

/-- Differential generating step for the complex-scaled physicists' Hermite polynomials:
`H̃_{n+1} = 2X · H̃ₙ + H̃'ₙ`. -/
theorem complexScaledHermite_succ_eq_two_mul_X_add_derivative (n : ℕ) :
    complexScaledHermite (n + 1) =
      2 * X * complexScaledHermite n + derivative (complexScaledHermite n) := by
  rw [complexScaledHermite_succ, derivative_complexScaledHermite]

/-- Every complex-scaled physicists' Hermite polynomial `H̃ₙ ∈ ℤ[X]` has degree `n`. -/
@[simp]
theorem degree_complexScaledHermite (n : ℕ) : (complexScaledHermite n).degree = n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one =>
    rw [complexScaledHermite_one, ← C_ofNat, degree_C_mul_X (by decide : (2 : ℤ) ≠ 0)]; norm_cast
  | more n ih1 ih2 =>
    have hdeg : (2 * X * complexScaledHermite (n + 1)).degree = ↑(n + 2) := by
      rw [mul_assoc, ← C_ofNat, degree_C_mul (by decide : (2 : ℤ) ≠ 0), mul_comm X,
        degree_mul_X, ih2]
      norm_cast
    have hlt : ((2 * (n + 1) : ℤ) • complexScaledHermite n).degree <
        (2 * X * complexScaledHermite (n + 1)).degree := by
      rw [hdeg]; refine lt_of_le_of_lt (degree_smul_le _ _) ?_; rw [ih1]; norm_cast; omega
    rw [complexScaledHermite_add_two, degree_add_eq_left_of_degree_lt hlt, hdeg]

/-- Every complex-scaled physicists' Hermite polynomial `H̃ₙ ∈ ℤ[X]` has `natDegree` equal
to `n`. -/
@[simp]
theorem natDegree_complexScaledHermite (n : ℕ) : (complexScaledHermite n).natDegree = n :=
  natDegree_eq_of_degree_eq_some (degree_complexScaledHermite n)

/-- The leading coefficient of `complexScaledHermite n` is `2 ^ n`. -/
@[simp]
theorem leadingCoeff_complexScaledHermite (n : ℕ) :
    (complexScaledHermite n).leadingCoeff = 2 ^ n := by
  have h2 : (2 : ℤ[X]).leadingCoeff = 2 := by rw [← C_ofNat, leadingCoeff_C]
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp [h2]
  | more n _ ih2 =>
    have hlt : ((2 * (n + 1) : ℤ) • complexScaledHermite n).degree <
        (2 * X * complexScaledHermite (n + 1)).degree := by
      rw [mul_assoc, ← C_ofNat, degree_C_mul (by decide : (2 : ℤ) ≠ 0), mul_comm X,
        degree_mul_X, degree_complexScaledHermite]
      refine lt_of_le_of_lt (degree_smul_le _ _) ?_
      rw [degree_complexScaledHermite]; norm_cast; omega
    rw [complexScaledHermite_add_two, add_comm, leadingCoeff_add_of_degree_lt hlt,
      leadingCoeff_mul, leadingCoeff_mul, h2, leadingCoeff_X, mul_one, ih2]
    ring

/-- No complex-scaled physicists' Hermite polynomial `H̃ₙ ∈ ℤ[X]` is zero. -/
theorem complexScaledHermite_ne_zero (n : ℕ) : complexScaledHermite n ≠ 0 :=
  (complexScaledHermite n).degree_ne_bot.mp (by simp)

/-- Complex evaluation bridge relating `complexScaledHermite` to `physicistsHermite`:
`H̃ₙ(z) = (-i)ⁿ · Hₙ(i z)` for all `n : ℕ` and `z : ℂ`. -/
theorem aeval_complexScaledHermite_eq_physicistsHermite (n : ℕ) (z : ℂ) :
    aeval z (complexScaledHermite n) =
      (-Complex.I) ^ n * aeval (Complex.I * z) (physicistsHermite n) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp [map_ofNat]; ring_nf; simp
  | more n ih1 ih2 =>
    rw [complexScaledHermite_add_two, map_add, map_mul, map_mul, map_ofNat, aeval_X, map_zsmul,
      zsmul_eq_mul, ih1, ih2, aeval_physicistsHermite_add_two]
    push_cast
    have h1 : (-Complex.I) ^ (n + 2) * (2 * (Complex.I * z)) = 2 * z * (-Complex.I) ^ (n + 1) := by
      rw [pow_succ _ (n + 1)]
      calc
        (-Complex.I) ^ (n + 1) * (-Complex.I) * (2 * (Complex.I * z))
          = 2 * z * (-Complex.I) ^ (n + 1) * ((-Complex.I) * Complex.I) := by ring
        _ = 2 * z * (-Complex.I) ^ (n + 1) := by simp
    have h2 : (-Complex.I) ^ (n + 2) * (2 * ((n : ℂ) + 1)) =
        -(2 * ((n : ℂ) + 1) * (-Complex.I) ^ n) := by
      rw [pow_add, pow_two]; simp; ring
    calc
      2 * z * ((-Complex.I) ^ (n + 1) * aeval (Complex.I * z) (physicistsHermite (n + 1))) +
          2 * ((n : ℂ) + 1) * ((-Complex.I) ^ n * aeval (Complex.I * z) (physicistsHermite n))
        = (2 * z * (-Complex.I) ^ (n + 1)) * aeval (Complex.I * z) (physicistsHermite (n + 1)) -
            (-(2 * ((n : ℂ) + 1) * (-Complex.I) ^ n)) *
              aeval (Complex.I * z) (physicistsHermite n) := by ring
      _ = _ := by rw [← h1, ← h2]; ring

end Polynomial

namespace Complex

/-! ### 2. Parametric Complex Gaussians and `L²(ℝ, ℂ)` Embeddings -/

/-- Parametric complex Gaussian `x ↦ exp(-a x² + κ x + γ)` for parameters `a, κ, γ : ℂ` and
real variable `x : ℝ`. -/
def paramGaussian (a κ γ : ℂ) (x : ℝ) : ℂ :=
  Complex.exp (-a * (x : ℂ) ^ 2 + κ * (x : ℂ) + γ)

/-- Defining formula for `Complex.paramGaussian`. -/
theorem paramGaussian_def (a κ γ : ℂ) (x : ℝ) :
    paramGaussian a κ γ x = Complex.exp (-a * (x : ℂ) ^ 2 + κ * (x : ℂ) + γ) := rfl

/-- Pointwise product of two parametric complex Gaussians adds their parameters. -/
@[simp]
theorem paramGaussian_mul_paramGaussian (a₁ κ₁ γ₁ a₂ κ₂ γ₂ : ℂ) (x : ℝ) :
    paramGaussian a₁ κ₁ γ₁ x * paramGaussian a₂ κ₂ γ₂ x =
      paramGaussian (a₁ + a₂) (κ₁ + κ₂) (γ₁ + γ₂) x := by
  rw [paramGaussian_def, paramGaussian_def, paramGaussian_def, ← Complex.exp_add]
  congr 1; ring

/-- Complex conjugation of a parametric complex Gaussian conjugates its three parameters. -/
@[simp]
theorem star_paramGaussian (a κ γ : ℂ) (x : ℝ) :
    star (paramGaussian a κ γ x) = paramGaussian (star a) (star κ) (star γ) x := by
  rw [paramGaussian_def, paramGaussian_def, Complex.star_def, ← Complex.exp_conj]
  congr 1; simp only [map_add, map_mul, map_neg, map_pow, conj_ofReal]

/-- Continuity of `x ↦ paramGaussian a κ γ x` on `ℝ`. -/
theorem continuous_paramGaussian (a κ γ : ℂ) : Continuous (paramGaussian a κ γ) := by
  rw [show paramGaussian a κ γ = fun x : ℝ ↦ Complex.exp (-a * (x : ℂ) ^ 2 + κ * (x : ℂ) + γ)
    from funext (paramGaussian_def a κ γ)]
  fun_prop

/-- Measurability of `x ↦ paramGaussian a κ γ x` on `ℝ`. -/
theorem measurable_paramGaussian (a κ γ : ℂ) : Measurable (paramGaussian a κ γ) :=
  (continuous_paramGaussian a κ γ).measurable

/-- Exact pointwise norm of `paramGaussian a κ γ x`. -/
theorem norm_paramGaussian (a κ γ : ℂ) (x : ℝ) :
    ‖paramGaussian a κ γ x‖ = Real.exp (-a.re * x ^ 2 + κ.re * x + γ.re) := by
  rw [paramGaussian_def, Complex.norm_exp]; congr 1; simp [sq, mul_re]

private lemma norm_paramGaussian_le {a κ γ : ℂ} {b K G : ℝ} (hb : 0 < b) (ha : b ≤ a.re)
    (hκ : |κ.re| ≤ K) (hγ : γ.re ≤ G) (x : ℝ) :
    ‖paramGaussian a κ γ x‖ ≤ Real.exp (K ^ 2 / (2 * b) + G) * Real.exp (-(b / 2) * x ^ 2) := by
  rw [norm_paramGaussian, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hx2 : -a.re * x ^ 2 ≤ -b * x ^ 2 := mul_le_mul_of_nonneg_right (neg_le_neg ha) (sq_nonneg x)
  have hκx : κ.re * x ≤ K * |x| :=
    (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right hκ (abs_nonneg x))
  have hsq : 0 ≤ (b * |x| - K) ^ 2 / (2 * b) := by positivity
  have hid : (K ^ 2 / (2 * b) + G) + -(b / 2) * x ^ 2 - (-b * x ^ 2 + K * |x| + G) =
      (b * |x| - K) ^ 2 / (2 * b) := by
    rw [← sq_abs x]; field_simp [hb.ne']; ring
  linarith

/-- For `0 < a.re` and every `n : ℕ`, `x ↦ (x : ℂ) ^ n * paramGaussian a κ γ x` is Lebesgue
integrable on `ℝ`. -/
theorem integrable_pow_mul_paramGaussian {a : ℂ} (ha : 0 < a.re) (κ γ : ℂ) (n : ℕ) :
    Integrable (fun x : ℝ ↦ (x : ℂ) ^ n * paramGaussian a κ γ x) := by
  have hcont : Continuous (fun x : ℝ ↦ (x : ℂ) ^ n * paramGaussian a κ γ x) :=
    (Complex.continuous_ofReal.pow n).mul (continuous_paramGaussian a κ γ)
  have hdom : Integrable (fun x : ℝ ↦ Real.exp (|κ.re| ^ 2 / (2 * a.re) + γ.re) *
      (|x| ^ n * Real.exp (-(a.re / 2) * x ^ 2))) :=
    (Real.integrable_abs_pow_mul_exp_neg_mul_sq n (half_pos ha)).const_mul _
  refine hdom.mono' hcont.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  calc
    |x| ^ n * ‖paramGaussian a κ γ x‖
      ≤ |x| ^ n * (Real.exp (|κ.re| ^ 2 / (2 * a.re) + γ.re) *
          Real.exp (-(a.re / 2) * x ^ 2)) :=
        mul_le_mul_of_nonneg_left (norm_paramGaussian_le ha le_rfl le_rfl le_rfl x) (by positivity)
    _ = _ := by ring

/-- For `0 < a.re`, `paramGaussian a κ γ` is Lebesgue integrable on `ℝ`. -/
theorem integrable_paramGaussian {a : ℂ} (ha : 0 < a.re) (κ γ : ℂ) :
    Integrable (paramGaussian a κ γ) := by
  simpa using integrable_pow_mul_paramGaussian ha κ γ 0

/-- For `0 < a.re` and any polynomial `p : ℂ[X]`, `x ↦ p.eval (x : ℂ) * paramGaussian a κ γ x`
is Lebesgue integrable on `ℝ`. -/
theorem integrable_eval_mul_paramGaussian (p : ℂ[X]) {a : ℂ} (ha : 0 < a.re) (κ γ : ℂ) :
    Integrable (fun x : ℝ ↦ p.eval (x : ℂ) * paramGaussian a κ γ x) := by
  have hsum : (fun x : ℝ ↦ p.eval (x : ℂ) * paramGaussian a κ γ x) =
      fun x : ℝ ↦ ∑ k ∈ Finset.range (p.natDegree + 1),
        p.coeff k * ((x : ℂ) ^ k * paramGaussian a κ γ x) := by
    ext x; rw [eval_eq_sum_range, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hsum]
  exact integrable_finsetSum _ fun k _ ↦ (integrable_pow_mul_paramGaussian ha κ γ k).const_mul _

/-- For `0 < a.re` and every `n : ℕ`, `x ↦ (x : ℂ) ^ n * paramGaussian a κ γ x` belongs to
`L²(ℝ, ℂ)`. -/
theorem memLp_pow_mul_paramGaussian {a : ℂ} (ha : 0 < a.re) (κ γ : ℂ) (n : ℕ) :
    MemLp (fun x : ℝ ↦ (x : ℂ) ^ n * paramGaussian a κ γ x) 2 volume := by
  have hcont : Continuous (fun x : ℝ ↦ (x : ℂ) ^ n * paramGaussian a κ γ x) :=
    (Complex.continuous_ofReal.pow n).mul (continuous_paramGaussian a κ γ)
  refine (memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable).mpr ?_
  have ha2 : 0 < (2 * a).re := by simpa using mul_pos two_pos ha
  refine (integrable_pow_mul_paramGaussian ha2 (2 * κ) (2 * γ) (2 * n)).norm.congr
    (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [norm_mul, norm_mul, norm_pow, norm_pow, mul_pow, ← pow_mul, mul_comm n 2, Complex.norm_real,
    Real.norm_eq_abs, ← norm_pow, sq, paramGaussian_mul_paramGaussian, ← two_mul, ← two_mul,
    ← two_mul]

/-- For `0 < a.re`, `paramGaussian a κ γ` belongs to `L²(ℝ, ℂ)`. -/
theorem memLp_paramGaussian {a : ℂ} (ha : 0 < a.re) (κ γ : ℂ) :
    MemLp (paramGaussian a κ γ) 2 volume := by
  simpa using memLp_pow_mul_paramGaussian ha κ γ 0

private lemma star_eval_ofReal (p : ℂ[X]) (x : ℝ) :
    star (p.eval (x : ℂ)) = (p.map (starRingEnd ℂ)).eval (x : ℂ) := by
  rw [Complex.star_def]
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ hp₁ hp₂ => simp [hp₁, hp₂]
  | monomial n a => simp [Complex.conj_ofReal]

/-- For `0 < a.re` and any polynomial `p : ℂ[X]`, `x ↦ p.eval (x : ℂ) * paramGaussian a κ γ x`
belongs to `L²(ℝ, ℂ)`. -/
theorem memLp_eval_mul_paramGaussian (p : ℂ[X]) {a : ℂ} (ha : 0 < a.re) (κ γ : ℂ) :
    MemLp (fun x : ℝ ↦ p.eval (x : ℂ) * paramGaussian a κ γ x) 2 volume := by
  have hcont : Continuous (fun x : ℝ ↦ p.eval (x : ℂ) * paramGaussian a κ γ x) := by
    have hpe : Continuous (fun x : ℝ ↦ p.eval (x : ℂ)) := by
      rw [show (fun x : ℝ ↦ p.eval (x : ℂ)) =
          fun x : ℝ ↦ ∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k * (x : ℂ) ^ k from
        funext fun x ↦ eval_eq_sum_range (x : ℂ)]
      fun_prop
    exact hpe.mul (continuous_paramGaussian a κ γ)
  refine (memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable).mpr ?_
  have ha2 : 0 < (star a + a).re := by simpa using add_pos ha ha
  refine (integrable_eval_mul_paramGaussian (p.map (starRingEnd ℂ) * p) ha2 (star κ + κ)
    (star γ + γ)).norm.congr (ae_of_all _ fun x ↦ ?_)
  dsimp only
  have hstar : star (p.eval (x : ℂ) * paramGaussian a κ γ x) *
      (p.eval (x : ℂ) * paramGaussian a κ γ x) =
      (p.map (starRingEnd ℂ) * p).eval (x : ℂ) *
        paramGaussian (star a + a) (star κ + κ) (star γ + γ) x := by
    rw [star_mul, star_paramGaussian, star_eval_ofReal, eval_mul]
    calc
      paramGaussian (star a) (star κ) (star γ) x * (p.map (starRingEnd ℂ)).eval (x : ℂ) *
          (p.eval (x : ℂ) * paramGaussian a κ γ x)
        = (p.map (starRingEnd ℂ)).eval (x : ℂ) * p.eval (x : ℂ) *
            (paramGaussian (star a) (star κ) (star γ) x * paramGaussian a κ γ x) := by ring
      _ = _ := by rw [paramGaussian_mul_paramGaussian]
  rw [← hstar, norm_mul, norm_star, ← sq]

/-- Canonical `L²(ℝ, ℂ)` embedding of `paramGaussian a κ γ` for `0 < a.re`. -/
def paramGaussianLp (a κ γ : ℂ) (ha : 0 < a.re) :
    MeasureTheory.Lp ℂ 2 (volume : Measure ℝ) :=
  (memLp_paramGaussian ha κ γ).toLp (paramGaussian a κ γ)

/-- Defining equation for `Complex.paramGaussianLp`. -/
theorem paramGaussianLp_def (a κ γ : ℂ) (ha : 0 < a.re) :
    paramGaussianLp a κ γ ha = (memLp_paramGaussian ha κ γ).toLp (paramGaussian a κ γ) := rfl

/-- Almost-everywhere representative of `paramGaussianLp a κ γ ha`. -/
@[simp]
theorem coeFn_paramGaussianLp_ae (a κ γ : ℂ) (ha : 0 < a.re) :
    (paramGaussianLp a κ γ ha : ℝ → ℂ) =ᵐ[volume] paramGaussian a κ γ :=
  (memLp_paramGaussian ha κ γ).coeFn_toLp

/-- Canonical `L²(ℝ, ℂ)` embedding of `x ↦ p.eval (x : ℂ) * paramGaussian a κ γ x` for
`0 < a.re`. -/
def evalParamGaussianLp (p : ℂ[X]) (a κ γ : ℂ) (ha : 0 < a.re) :
    MeasureTheory.Lp ℂ 2 (volume : Measure ℝ) :=
  (memLp_eval_mul_paramGaussian p ha κ γ).toLp
    (fun x : ℝ ↦ p.eval (x : ℂ) * paramGaussian a κ γ x)

/-- Defining equation for `Complex.evalParamGaussianLp`. -/
theorem evalParamGaussianLp_def (p : ℂ[X]) (a κ γ : ℂ) (ha : 0 < a.re) :
    evalParamGaussianLp p a κ γ ha =
      (memLp_eval_mul_paramGaussian p ha κ γ).toLp
        (fun x : ℝ ↦ p.eval (x : ℂ) * paramGaussian a κ γ x) := rfl

/-- Almost-everywhere representative of `evalParamGaussianLp p a κ γ ha`. -/
@[simp]
theorem coeFn_evalParamGaussianLp_ae (p : ℂ[X]) (a κ γ : ℂ) (ha : 0 < a.re) :
    (evalParamGaussianLp p a κ γ ha : ℝ → ℂ) =ᵐ[volume]
      fun x : ℝ ↦ p.eval (x : ℂ) * paramGaussian a κ γ x :=
  (memLp_eval_mul_paramGaussian p ha κ γ).coeFn_toLp

/-- At the polynomial `1`, `evalParamGaussianLp` reduces to `paramGaussianLp`. -/
@[simp]
theorem evalParamGaussianLp_one (a κ γ : ℂ) (ha : 0 < a.re) :
    evalParamGaussianLp 1 a κ γ ha = paramGaussianLp a κ γ ha := by
  apply MeasureTheory.Lp.ext
  filter_upwards [coeFn_evalParamGaussianLp_ae 1 a κ γ ha, coeFn_paramGaussianLp_ae a κ γ ha]
    with x hx1 hx2
  simp [hx1, hx2]

/-! ### Principal Square-Root Branch Lemmas -/

/-- For `0 < a.re`, the principal square root `a ^ (1 / 2 : ℂ)` lies in the sector
`|arg (a ^ (1 / 2))| < π / 4`. -/
theorem abs_arg_cpow_half_lt_pi_div_four {a : ℂ} (ha : 0 < a.re) :
    |(a ^ (1 / 2 : ℂ)).arg| < Real.pi / 4 := by
  have ha0 : a ≠ 0 := fun h ↦ by simp [h] at ha
  have ha_arg : |a.arg| < Real.pi / 2 := abs_arg_lt_pi_div_two_iff.mpr (Or.inl ha)
  have hpow : a ^ (1 / 2 : ℂ) = Complex.exp (Complex.log a * (1 / 2 : ℂ)) :=
    cpow_def_of_ne_zero ha0 _
  have him : (Complex.log a * (1 / 2 : ℂ)).im = a.arg / 2 := by simp [Complex.log_im]; ring
  have hmod : toIocMod Real.two_pi_pos (-Real.pi) (a.arg / 2) = a.arg / 2 := by
    rw [toIocMod_eq_self]; have h1 := abs_lt.mp ha_arg; constructor <;> linarith [Real.pi_pos]
  rw [hpow, arg_exp, him, hmod, abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
  linarith

/-- For `0 < a.re`, the principal square root `a ^ (1 / 2 : ℂ)` has strictly positive real
part. -/
theorem cpow_half_re_pos {a : ℂ} (ha : 0 < a.re) : 0 < (a ^ (1 / 2 : ℂ)).re := by
  have h : |(a ^ (1 / 2 : ℂ)).arg| < Real.pi / 2 :=
    (abs_arg_cpow_half_lt_pi_div_four ha).trans (by linarith [Real.pi_pos])
  rcases abs_arg_lt_pi_div_two_iff.mp h with hre | h0
  · exact hre
  · exfalso
    exact (cpow_ne_zero_iff_of_exponent_ne_zero (by norm_num)).mpr
      (fun hz ↦ by simp [hz] at ha) h0

/-- For `r ≥ 0` and `a` off the negative real axis (`a.arg ≠ π`), the principal complex power
distributes over `(r : ℂ) / a`. -/
theorem ofReal_div_cpow_of_arg_ne_pi {r : ℝ} (hr : 0 ≤ r) {a : ℂ} (ha : a.arg ≠ Real.pi) (s : ℂ) :
    ((r : ℂ) / a) ^ s = (r : ℂ) ^ s / a ^ s := by
  rw [div_eq_mul_inv, Complex.ofReal_mul_cpow hr, Complex.inv_cpow a s ha, div_eq_mul_inv]

/-- For `0 < a.re`,
`(↑Real.pi / a) ^ (1 / 2 : ℂ) = (Real.pi : ℂ) ^ (1 / 2 : ℂ) / a ^ (1 / 2 : ℂ)`. -/
theorem ofReal_pi_div_cpow_half {a : ℂ} (ha : 0 < a.re) :
    (↑Real.pi / a) ^ (1 / 2 : ℂ) = (Real.pi : ℂ) ^ (1 / 2 : ℂ) / a ^ (1 / 2 : ℂ) := by
  have harg : a.arg ≠ Real.pi :=
    (abs_lt.mp ((abs_arg_lt_pi_div_two_iff.mpr (Or.inl ha)).trans
      (by linarith [Real.pi_pos] : Real.pi / 2 < Real.pi))).2.ne
  exact ofReal_div_cpow_of_arg_ne_pi Real.pi_pos.le harg (1 / 2 : ℂ)

/-! ### 3. Monomial Gaussian Integrals and Parameter Derivatives -/

/-- The `n`-th monomial complex Gaussian moment
`Gₙ(a, κ, γ) := ∫ x : ℝ, (x : ℂ) ^ n * exp(-a x² + κ x + γ)`. -/
def gaussianMoment (n : ℕ) (a κ γ : ℂ) : ℂ :=
  ∫ x : ℝ, (x : ℂ) ^ n * paramGaussian a κ γ x

/-- Defining integral formula for `Complex.gaussianMoment`. -/
theorem gaussianMoment_def (n : ℕ) (a κ γ : ℂ) :
    gaussianMoment n a κ γ = ∫ x : ℝ, (x : ℂ) ^ n * paramGaussian a κ γ x := rfl

/-- Complex conjugation of a Gaussian moment conjugates its three parameters. -/
@[simp]
theorem star_gaussianMoment (n : ℕ) (a κ γ : ℂ) :
    star (gaussianMoment n a κ γ) = gaussianMoment n (star a) (star κ) (star γ) := by
  rw [gaussianMoment_def, gaussianMoment_def, Complex.star_def, ← integral_conj]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [map_mul, map_pow, conj_ofReal, ← Complex.star_def, star_paramGaussian]

/-- Closed form for the zeroth Gaussian moment for `0 < a.re`:
`G₀(a, κ, γ) = exp(κ² / (4 a) + γ) * (π / a) ^ (1 / 2)`. -/
theorem gaussianMoment_zero {a : ℂ} (ha : 0 < a.re) (κ γ : ℂ) :
    gaussianMoment 0 a κ γ = Complex.exp (κ ^ 2 / (4 * a) + γ) * (↑Real.pi / a) ^ (1 / 2 : ℂ) := by
  rw [gaussianMoment_def]
  have h : (fun x : ℝ ↦ (x : ℂ) ^ 0 * paramGaussian a κ γ x) =
      fun x : ℝ ↦ Complex.exp (-a * (x : ℂ) ^ 2 + κ * (x : ℂ) + γ) := by
    ext x; simp [paramGaussian_def]
  rw [h, integral_cexp_quadratic (show (-a).re < 0 by simpa using ha) κ γ, neg_neg, mul_comm]
  congr 2
  have ha0 : a ≠ 0 := fun hz ↦ by simp [hz] at ha
  field_simp [ha0]; ring

private lemma prod_norm_coords (v : ℂ × ℂ × ℂ) :
    ‖v.1‖ ≤ ‖v‖ ∧ ‖v.2.1‖ ≤ ‖v‖ ∧ ‖v.2.2‖ ≤ ‖v‖ :=
  ⟨norm_fst_le v, (norm_fst_le v.2).trans (norm_snd_le v),
    (norm_snd_le v.2).trans (norm_snd_le v)⟩

private lemma norm_triple_quad_le (v : ℂ × ℂ × ℂ) (x : ℝ) :
    ‖-v.1 * (x : ℂ) ^ 2 + v.2.1 * (x : ℂ) + v.2.2‖ ≤ ‖v‖ * (x ^ 2 + |x| + 1) := by
  obtain ⟨hv1, hv2, hv3⟩ := prod_norm_coords v
  have h12 : ‖-v.1 * (x : ℂ) ^ 2 + v.2.1 * (x : ℂ)‖ ≤ ‖v.1‖ * x ^ 2 + ‖v.2.1‖ * |x| := by
    calc
      ‖-v.1 * (x : ℂ) ^ 2 + v.2.1 * (x : ℂ)‖
        ≤ ‖-v.1 * (x : ℂ) ^ 2‖ + ‖v.2.1 * (x : ℂ)‖ := norm_add_le _ _
      _ = ‖v.1‖ * x ^ 2 + ‖v.2.1‖ * |x| := by simp [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have htri : ‖-v.1 * (x : ℂ) ^ 2 + v.2.1 * (x : ℂ) + v.2.2‖ ≤
      ‖v.1‖ * x ^ 2 + ‖v.2.1‖ * |x| + ‖v.2.2‖ :=
    (norm_add_le (-v.1 * (x : ℂ) ^ 2 + v.2.1 * (x : ℂ)) v.2.2).trans (add_le_add h12 le_rfl)
  calc
    ‖-v.1 * (x : ℂ) ^ 2 + v.2.1 * (x : ℂ) + v.2.2‖
      ≤ ‖v.1‖ * x ^ 2 + ‖v.2.1‖ * |x| + ‖v.2.2‖ := htri
    _ ≤ ‖v‖ * x ^ 2 + ‖v‖ * |x| + ‖v‖ := by gcongr
    _ = ‖v‖ * (x ^ 2 + |x| + 1) := by ring

/-- Joint holomorphic Fréchet differentiability of `(a, κ, γ) ↦ gaussianMoment n a κ γ` on the
open right half-plane `{p : ℂ × ℂ × ℂ | 0 < p.1.re}`. -/
theorem hasFDerivAt_gaussianMoment (n : ℕ) {p : ℂ × ℂ × ℂ} (hp : 0 < p.1.re) :
    HasFDerivAt (fun q : ℂ × ℂ × ℂ ↦ gaussianMoment n q.1 q.2.1 q.2.2)
      ((-gaussianMoment (n + 2) p.1 p.2.1 p.2.2) • ContinuousLinearMap.fst ℂ ℂ (ℂ × ℂ) +
        (gaussianMoment (n + 1) p.1 p.2.1 p.2.2) •
          ((ContinuousLinearMap.fst ℂ ℂ ℂ).comp (ContinuousLinearMap.snd ℂ ℂ (ℂ × ℂ))) +
        (gaussianMoment n p.1 p.2.1 p.2.2) •
          ((ContinuousLinearMap.snd ℂ ℂ ℂ).comp (ContinuousLinearMap.snd ℂ ℂ (ℂ × ℂ)))) p := by
  let L : ℝ → ℂ × ℂ × ℂ →L[ℂ] ℂ := fun x ↦
    (-(x : ℂ) ^ 2) • ContinuousLinearMap.fst ℂ ℂ (ℂ × ℂ) +
      (x : ℂ) • ((ContinuousLinearMap.fst ℂ ℂ ℂ).comp (ContinuousLinearMap.snd ℂ ℂ (ℂ × ℂ))) +
      (ContinuousLinearMap.snd ℂ ℂ ℂ).comp (ContinuousLinearMap.snd ℂ ℂ (ℂ × ℂ))
  let F : ℂ × ℂ × ℂ → ℝ → ℂ := fun q x ↦ (x : ℂ) ^ n * paramGaussian q.1 q.2.1 q.2.2 x
  let F' : ℂ × ℂ × ℂ → ℝ → ℂ × ℂ × ℂ →L[ℂ] ℂ := fun q x ↦ F q x • L x
  set b : ℝ := p.1.re / 2 with hb_def
  have hb : 0 < b := half_pos hp
  set r : ℝ := min b 1
  have hr : 0 < r := lt_min hb zero_lt_one
  set C₀ : ℝ := Real.exp ((‖p.2.1‖ + 1) ^ 2 / (2 * b) + (‖p.2.2‖ + 1))
  let bound : ℝ → ℝ := fun x ↦
    C₀ * ((|x| ^ (n + 2) + |x| ^ (n + 1) + |x| ^ n) * Real.exp (-(b / 2) * x ^ 2))
  have hL_apply : ∀ (x : ℝ) (q : ℂ × ℂ × ℂ), L x q = -q.1 * (x : ℂ) ^ 2 + q.2.1 * (x : ℂ) + q.2.2 :=
    fun x q ↦ by
      simp only [L, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]; ring
  have hL_norm : ∀ x : ℝ, ‖L x‖ ≤ x ^ 2 + |x| + 1 := fun x ↦ by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    rw [hL_apply, mul_comm (x ^ 2 + |x| + 1) ‖v‖]; exact norm_triple_quad_le v x
  have hL_cont : Continuous L :=
    (((Complex.continuous_ofReal.pow 2).neg).smul continuous_const).add
      (Complex.continuous_ofReal.smul continuous_const) |>.add continuous_const
  have hF_cont : ∀ q, Continuous (F q) := fun q ↦
    (Complex.continuous_ofReal.pow n).mul (continuous_paramGaussian q.1 q.2.1 q.2.2)
  have hF'_cont : Continuous (F' p) := (hF_cont p).smul hL_cont
  have hbound_int : Integrable bound := by
    have h_int := fun m ↦ Real.integrable_abs_pow_mul_exp_neg_mul_sq m (half_pos hb)
    refine ((((h_int (n + 2)).add (h_int (n + 1))).add (h_int n)).const_mul C₀).congr
      (ae_of_all _ fun x ↦ ?_)
    simp only [bound, Pi.add_apply]; ring
  have h_bound : ∀ x : ℝ, ∀ q ∈ Metric.ball p r, ‖F' q x‖ ≤ bound x := by
    intro x q hq
    rw [Metric.mem_ball, dist_eq_norm] at hq
    obtain ⟨hq1, hq2, hq3⟩ := prod_norm_coords (q - p)
    have hr_b : r ≤ b := min_le_left _ _
    have hr_1 : r ≤ 1 := min_le_right _ _
    have hq1' : ‖q.1 - p.1‖ < r := hq1.trans_lt hq
    have hq2' : ‖q.2.1 - p.2.1‖ < r := hq2.trans_lt hq
    have hq3' : ‖q.2.2 - p.2.2‖ < r := hq3.trans_lt hq
    have ha_le : b ≤ q.1.re := by
      have hre : |q.1.re - p.1.re| ≤ ‖q.1 - p.1‖ := by
        simpa using Complex.abs_re_le_norm (q.1 - p.1)
      have hb_eq : p.1.re - b = b := by linarith [hb_def]
      linarith [(abs_le.mp (hre.trans hq1'.le)).1]
    have hκ_le : |q.2.1.re| ≤ ‖p.2.1‖ + 1 := by
      have h1 := (Complex.abs_re_le_norm q.2.1).trans (norm_le_norm_sub_add q.2.1 p.2.1)
      linarith [hq2', hr_1]
    have hγ_le : q.2.2.re ≤ ‖p.2.2‖ + 1 := by
      have h1 := (Complex.re_le_norm q.2.2).trans (norm_le_norm_sub_add q.2.2 p.2.2)
      linarith [hq3', hr_1]
    have hF_le : ‖F q x‖ ≤ C₀ * (|x| ^ n * Real.exp (-(b / 2) * x ^ 2)) := by
      rw [show F q x = (x : ℂ) ^ n * paramGaussian q.1 q.2.1 q.2.2 x from rfl, norm_mul, norm_pow,
        Complex.norm_real, Real.norm_eq_abs]
      calc
        |x| ^ n * ‖paramGaussian q.1 q.2.1 q.2.2 x‖
          ≤ |x| ^ n * (C₀ * Real.exp (-(b / 2) * x ^ 2)) :=
            mul_le_mul_of_nonneg_left (norm_paramGaussian_le hb ha_le hκ_le hγ_le x) (by positivity)
        _ = _ := by ring
    calc
      ‖F' q x‖ = ‖F q x‖ * ‖L x‖ := norm_smul _ _
      _ ≤ (C₀ * (|x| ^ n * Real.exp (-(b / 2) * x ^ 2))) * (x ^ 2 + |x| + 1) :=
          mul_le_mul hF_le (hL_norm x) (norm_nonneg _) (by positivity)
      _ = bound x := by simp only [bound, pow_add, pow_one, ← sq_abs x]; ring
  have hdiff : ∀ x : ℝ, ∀ q ∈ Metric.ball p r, HasFDerivAt (fun z ↦ F z x) (F' q x) q := by
    intro x q _
    rw [show (fun z : ℂ × ℂ × ℂ ↦ F z x) = fun z ↦ (x : ℂ) ^ n * Complex.exp (L x z) from
      funext fun z ↦ by rw [hL_apply]; rfl]
    refine ((L x).hasFDerivAt.cexp.const_mul ((x : ℂ) ^ n)).congr_fderiv ?_
    apply ContinuousLinearMap.ext; intro v
    simp only [F', F, paramGaussian_def, hL_apply, smul_apply, smul_eq_mul]; ring
  have hint_main := hasFDerivAt_integral_of_dominated_of_fderiv_le (Metric.ball_mem_nhds p hr)
    (Eventually.of_forall fun q ↦ (hF_cont q).aestronglyMeasurable)
    (integrable_pow_mul_paramGaussian hp p.2.1 p.2.2 n) hF'_cont.aestronglyMeasurable
    (ae_of_all _ h_bound) hbound_int (ae_of_all _ hdiff)
  have hF'p_int : Integrable (F' p) :=
    hbound_int.mono' hF'_cont.aestronglyMeasurable
      (ae_of_all _ fun x ↦ h_bound x p (Metric.mem_ball_self hr))
  refine hint_main.congr_fderiv ?_
  apply ContinuousLinearMap.ext; intro v
  rw [ContinuousLinearMap.integral_apply hF'p_int]
  simp only [F', F, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul, hL_apply]
  have hid_int : (fun x : ℝ ↦ (x : ℂ) ^ n * paramGaussian p.1 p.2.1 p.2.2 x *
      (-v.1 * (x : ℂ) ^ 2 + v.2.1 * (x : ℂ) + v.2.2)) =
      fun x : ℝ ↦ (-v.1) * ((x : ℂ) ^ (n + 2) * paramGaussian p.1 p.2.1 p.2.2 x) +
        v.2.1 * ((x : ℂ) ^ (n + 1) * paramGaussian p.1 p.2.1 p.2.2 x) +
        v.2.2 * ((x : ℂ) ^ n * paramGaussian p.1 p.2.1 p.2.2 x) := by
    ext x; rw [pow_add, pow_add, pow_one]; ring
  rw [hid_int, integral_add, integral_add]
  · simp only [integral_const_mul, gaussianMoment_def]; ring
  · exact (integrable_pow_mul_paramGaussian hp p.2.1 p.2.2 (n + 2)).const_mul _
  · exact (integrable_pow_mul_paramGaussian hp p.2.1 p.2.2 (n + 1)).const_mul _
  · exact ((integrable_pow_mul_paramGaussian hp p.2.1 p.2.2 (n + 2)).const_mul _).add
      ((integrable_pow_mul_paramGaussian hp p.2.1 p.2.2 (n + 1)).const_mul _)
  · exact (integrable_pow_mul_paramGaussian hp p.2.1 p.2.2 n).const_mul _

/-- Complex differentiability of `(a, κ, γ) ↦ gaussianMoment n a κ γ` at any point with
`0 < a.re`. -/
theorem differentiableAt_gaussianMoment (n : ℕ) {p : ℂ × ℂ × ℂ} (hp : 0 < p.1.re) :
    DifferentiableAt ℂ (fun q : ℂ × ℂ × ℂ ↦ gaussianMoment n q.1 q.2.1 q.2.2) p :=
  (hasFDerivAt_gaussianMoment n hp).differentiableAt

/-- Complex differentiability of `(a, κ, γ) ↦ gaussianMoment n a κ γ` on the open domain
`{p : ℂ × ℂ × ℂ | 0 < p.1.re}`. -/
theorem differentiableOn_gaussianMoment (n : ℕ) :
    DifferentiableOn ℂ (fun q : ℂ × ℂ × ℂ ↦ gaussianMoment n q.1 q.2.1 q.2.2)
      {p : ℂ × ℂ × ℂ | 0 < p.1.re} :=
  fun _ hp ↦ (differentiableAt_gaussianMoment n hp).differentiableWithinAt

/-- Derivative of `a ↦ gaussianMoment n a κ γ` with respect to `a`: `∂_a Gₙ = -G_{n+2}`. -/
theorem hasDerivAt_gaussianMoment_left (n : ℕ) {a : ℂ} (ha : 0 < a.re) (κ γ : ℂ) :
    HasDerivAt (fun z : ℂ ↦ gaussianMoment n z κ γ) (-gaussianMoment (n + 2) a κ γ) a := by
  have h := ((hasFDerivAt_gaussianMoment n ha).comp a
    ((hasFDerivAt_id a).prodMk (hasFDerivAt_const (κ, γ) a))).hasDerivAt
  change HasDerivAt (fun z : ℂ ↦ gaussianMoment n z κ γ) _ a at h; simpa using h

/-- Derivative of `κ ↦ gaussianMoment n a κ γ` with respect to `κ`: `∂_κ Gₙ = G_{n+1}`. -/
theorem hasDerivAt_gaussianMoment_middle (n : ℕ) {a : ℂ} (ha : 0 < a.re) (κ γ : ℂ) :
    HasDerivAt (fun z : ℂ ↦ gaussianMoment n a z γ) (gaussianMoment (n + 1) a κ γ) κ := by
  have h := ((hasFDerivAt_gaussianMoment n ha).comp κ
    ((hasFDerivAt_const a κ).prodMk ((hasFDerivAt_id κ).prodMk (hasFDerivAt_const γ κ)))).hasDerivAt
  change HasDerivAt (fun z : ℂ ↦ gaussianMoment n a z γ) _ κ at h; simpa using h

/-- Derivative of `γ ↦ gaussianMoment n a κ γ` with respect to `γ`: `∂_γ Gₙ = Gₙ`. -/
theorem hasDerivAt_gaussianMoment_right (n : ℕ) {a : ℂ} (ha : 0 < a.re) (κ γ : ℂ) :
    HasDerivAt (fun z : ℂ ↦ gaussianMoment n a κ z) (gaussianMoment n a κ γ) γ := by
  have h := ((hasFDerivAt_gaussianMoment n ha).comp γ
    ((hasFDerivAt_const a γ).prodMk ((hasFDerivAt_const κ γ).prodMk (hasFDerivAt_id γ)))).hasDerivAt
  change HasDerivAt (fun z : ℂ ↦ gaussianMoment n a κ z) _ γ at h; simpa using h

/-- Closed-form representation of the `n`-th monomial complex Gaussian integral in terms of
`complexScaledHermite`:
`Gₙ(a, κ, γ) = (2 a^{1/2})⁻¹ ^ n * H̃ₙ(κ / (2 a^{1/2})) * G₀(a, κ, γ)` for `0 < a.re`. -/
theorem gaussianMoment_eq_complexScaledHermite {a : ℂ} (ha : 0 < a.re) (κ γ : ℂ) (n : ℕ) :
    gaussianMoment n a κ γ =
      (2 * a ^ (1 / 2 : ℂ))⁻¹ ^ n *
        aeval (κ / (2 * a ^ (1 / 2 : ℂ))) (complexScaledHermite n) *
        gaussianMoment 0 a κ γ := by
  set s : ℂ := a ^ (1 / 2 : ℂ) with hs_def
  set c : ℂ := (2 * s)⁻¹
  have hs0 : s ≠ 0 := fun h ↦ by
    have hre := cpow_half_re_pos ha; rw [← hs_def, h, zero_re] at hre; exact lt_irrefl 0 hre
  have hs2 : s ^ 2 = a := by simp [s, one_div]
  have ha0 : a ≠ 0 := fun h ↦ by simp [h] at ha
  induction n generalizing κ with
  | zero => simp
  | succ n ih =>
    have hleft := hasDerivAt_gaussianMoment_middle n ha κ γ
    have heq_fun : (fun w : ℂ ↦ gaussianMoment n a w γ) =
        fun w : ℂ ↦ c ^ n * aeval (w / (2 * s)) (complexScaledHermite n) *
          (Complex.exp (w ^ 2 / (4 * a) + γ) * (↑Real.pi / a) ^ (1 / 2 : ℂ)) := by
      ext w; rw [ih w, gaussianMoment_zero ha w γ]
    have h_arg : HasDerivAt (fun w : ℂ ↦ w / (2 * s)) c κ := by
      simpa [div_eq_mul_inv, c] using (hasDerivAt_id κ).div_const (2 * s)
    have h_poly : HasDerivAt (fun w : ℂ ↦ aeval (w / (2 * s)) (complexScaledHermite n))
        (aeval (κ / (2 * s)) (derivative (complexScaledHermite n)) * c) κ := by
      simpa only [Function.comp_def] using
        ((complexScaledHermite n).hasDerivAt_aeval (κ / (2 * s))).comp κ h_arg
    have h_g0 : HasDerivAt
        (fun w : ℂ ↦ Complex.exp (w ^ 2 / (4 * a) + γ) * (↑Real.pi / a) ^ (1 / 2 : ℂ))
        ((κ / (2 * a)) *
          (Complex.exp (κ ^ 2 / (4 * a) + γ) * (↑Real.pi / a) ^ (1 / 2 : ℂ))) κ := by
      have hexp : HasDerivAt (fun w : ℂ ↦ Complex.exp (w ^ 2 / (4 * a) + γ))
          (Complex.exp (κ ^ 2 / (4 * a) + γ) * (2 * κ / (4 * a))) κ := by
        simpa using (((hasDerivAt_pow 2 κ).div_const (4 * a)).add_const γ).cexp
      refine (hexp.mul_const _).congr_deriv ?_; field_simp [ha0]; ring
    have hright : HasDerivAt (fun w : ℂ ↦ gaussianMoment n a w γ)
        (c ^ n * (aeval (κ / (2 * s)) (derivative (complexScaledHermite n)) * c *
            (Complex.exp (κ ^ 2 / (4 * a) + γ) * (↑Real.pi / a) ^ (1 / 2 : ℂ)) +
          aeval (κ / (2 * s)) (complexScaledHermite n) *
            ((κ / (2 * a)) *
              (Complex.exp (κ ^ 2 / (4 * a) + γ) * (↑Real.pi / a) ^ (1 / 2 : ℂ))))) κ := by
      rw [heq_fun]; exact ((h_poly.const_mul (c ^ n)).mul h_g0).congr_deriv (by ring)
    have huniq := hleft.unique hright
    rw [huniq, ← gaussianMoment_zero ha κ γ, complexScaledHermite_succ_eq_two_mul_X_add_derivative,
      map_add, map_mul, map_mul, map_ofNat, aeval_X]
    have hκa : κ / (2 * a) = c * (2 * (κ / (2 * s))) := by
      dsimp only [c]; rw [← hs2]; field_simp [hs0]
    rw [hκa, pow_succ]; ring

end Complex

/-! ### 4. Inner-Product Wirtinger Derivatives and Polynomial Gaussian Pairings -/

namespace Complex

open TauCeti

private lemma fderiv_inner_complex {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {h₁ h₂ : V → H} {x : V} (hh₁ : DifferentiableAt ℂ h₁ x) (hh₂ : DifferentiableAt ℂ h₂ x)
    (w : V) :
    fderiv ℝ (fun y ↦ ⟪h₁ y, h₂ y⟫_ℂ) x w =
      ⟪h₁ x, fderiv ℂ h₂ x w⟫_ℂ + ⟪fderiv ℂ h₁ x w, h₂ x⟫_ℂ := by
  let : NormedSpace ℝ H := NormedSpace.restrictScalars ℝ ℂ H
  rw [fderiv_inner_apply ℂ (hh₁.restrictScalars ℝ) (hh₂.restrictScalars ℝ),
    hh₁.fderiv_restrictScalars ℝ, hh₂.fderiv_restrictScalars ℝ]
  rfl

/-- **Wirtinger derivative of a complex inner product.** For `ℂ`-differentiable maps
`h₁, h₂ : V → H` into a complex inner product space, the complex-linear Wirtinger derivative of
`y ↦ ⟪h₁ y, h₂ y⟫_ℂ` differentiates only the second slot:
`∂(⟪h₁, h₂⟫_ℂ)(x) v = ⟪h₁ x, fderiv ℂ h₂ x v⟫_ℂ`. -/
theorem wirtingerDeriv_inner {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {h₁ h₂ : V → H} {x : V} (hh₁ : DifferentiableAt ℂ h₁ x) (hh₂ : DifferentiableAt ℂ h₂ x)
    (v : V) :
    wirtingerDeriv (fun y ↦ ⟪h₁ y, h₂ y⟫_ℂ) x v = ⟪h₁ x, fderiv ℂ h₂ x v⟫_ℂ := by
  rw [wirtingerDeriv_apply, fderiv_inner_complex hh₁ hh₂ v,
    fderiv_inner_complex hh₁ hh₂ (Complex.I • v), map_smul, map_smul, inner_smul_right,
    inner_smul_left, Complex.conj_I]
  simp only [smul_eq_mul]
  ring_nf; simp only [Complex.I_sq]; ring

/-- **Conjugate Wirtinger derivative of a complex inner product.** For `ℂ`-differentiable maps
`h₁, h₂ : V → H` into a complex inner product space,
`∂̄(⟪h₁, h₂⟫_ℂ)(x) v = ⟪fderiv ℂ h₁ x v, h₂ x⟫_ℂ`. -/
theorem conjWirtingerDeriv_inner {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {h₁ h₂ : V → H} {x : V} (hh₁ : DifferentiableAt ℂ h₁ x) (hh₂ : DifferentiableAt ℂ h₂ x)
    (v : V) :
    conjWirtingerDeriv (fun y ↦ ⟪h₁ y, h₂ y⟫_ℂ) x v = ⟪fderiv ℂ h₁ x v, h₂ x⟫_ℂ := by
  rw [conjWirtingerDeriv_apply, fderiv_inner_complex hh₁ hh₂ v,
    fderiv_inner_complex hh₁ hh₂ (Complex.I • v), map_smul, map_smul, inner_smul_right,
    inner_smul_left, Complex.conj_I]
  simp only [smul_eq_mul]
  ring_nf; simp only [Complex.I_sq]; ring

/-- The Wirtinger derivative of a conjugate-holomorphic product `y ↦ star (f y) * g y`
differentiates only `g`. -/
theorem wirtingerDeriv_star_mul {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {f g : V → ℂ} {x : V} (hf : DifferentiableAt ℂ f x) (hg : DifferentiableAt ℂ g x) (v : V) :
    wirtingerDeriv (fun y ↦ star (f y) * g y) x v = star (f x) * fderiv ℂ g x v := by
  have h : (fun y ↦ star (f y) * g y) = fun y ↦ ⟪f y, g y⟫_ℂ := by
    ext y; simp [RCLike.inner_apply, mul_comm]
  rw [h, wirtingerDeriv_inner hf hg v]; simp [RCLike.inner_apply, mul_comm]

/-- The Wirtinger derivative of a finite sum of real-differentiable functions is the sum of their
Wirtinger derivatives. -/
theorem wirtingerDeriv_fun_sum {V W ι : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W] {s : Finset ι} {g : ι → V → W} {x : V}
    (h : ∀ i ∈ s, DifferentiableAt ℝ (g i) x) :
    wirtingerDeriv (fun y ↦ ∑ i ∈ s, g i y) x = ∑ i ∈ s, wirtingerDeriv (g i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => ext v; rw [wirtingerDeriv_apply]; simp
  | insert i s hi ih =>
    have hsum_diff : DifferentiableAt ℝ (fun y ↦ ∑ j ∈ s, g j y) x :=
      DifferentiableAt.fun_sum fun j hj ↦ h j (Finset.mem_insert_of_mem hj)
    have h_rew : (fun y ↦ ∑ j ∈ insert i s, g j y) = g i + fun y ↦ ∑ j ∈ s, g j y := by
      ext y; simp [Finset.sum_insert hi]
    rw [h_rew, wirtingerDeriv_add (h i (Finset.mem_insert_self i s)) hsum_diff,
      Finset.sum_insert hi, ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj)]

end Complex

namespace Complex

/-- Coefficient of `(p.map (starRingEnd ℂ) * q)` at degree `s` as an antidiagonal convolution. -/
theorem coeff_map_star_mul (p q : ℂ[X]) (s : ℕ) :
    (p.map (starRingEnd ℂ) * q).coeff s =
      ∑ ij ∈ Finset.antidiagonal s, star (p.coeff ij.1) * q.coeff ij.2 := by
  rw [Polynomial.coeff_mul]
  exact Finset.sum_congr rfl fun ij _ ↦ by rw [Polynomial.coeff_map, Complex.star_def]

/-- Polynomial-weighted Gaussian pairing integral expressed as a finite linear combination of
monomial Gaussian moments `gaussianMoment s (star a₁ + a₂) (star κ₁ + κ₂) (star γ₁ + γ₂)`. -/
theorem integral_star_eval_paramGaussian_mul (p q : ℂ[X]) {a₁ a₂ : ℂ} (ha₁ : 0 < a₁.re)
    (ha₂ : 0 < a₂.re) (κ₁ γ₁ κ₂ γ₂ : ℂ) :
    ∫ x : ℝ, star (p.eval (x : ℂ) * paramGaussian a₁ κ₁ γ₁ x) *
        (q.eval (x : ℂ) * paramGaussian a₂ κ₂ γ₂ x) =
      ∑ s ∈ Finset.range (p.natDegree + q.natDegree + 1),
        ((p.map (starRingEnd ℂ) * q).coeff s) *
          gaussianMoment s (star a₁ + a₂) (star κ₁ + κ₂) (star γ₁ + γ₂) := by
  have ha : 0 < (star a₁ + a₂).re := by simpa using add_pos ha₁ ha₂
  have hdeg : (p.map (starRingEnd ℂ) * q).natDegree < p.natDegree + q.natDegree + 1 :=
    (natDegree_mul_le (p := p.map (starRingEnd ℂ)) (q := q).trans
      (add_le_add natDegree_map_le le_rfl)).trans_lt (Nat.lt_succ_self _)
  have hrew : (fun x : ℝ ↦ star (p.eval (x : ℂ) * paramGaussian a₁ κ₁ γ₁ x) *
      (q.eval (x : ℂ) * paramGaussian a₂ κ₂ γ₂ x)) =
      fun x : ℝ ↦ ∑ s ∈ Finset.range (p.natDegree + q.natDegree + 1),
        ((p.map (starRingEnd ℂ) * q).coeff s) *
          ((x : ℂ) ^ s * paramGaussian (star a₁ + a₂) (star κ₁ + κ₂) (star γ₁ + γ₂) x) := by
    ext x; rw [star_mul, star_paramGaussian, star_eval_ofReal]
    calc
      paramGaussian (star a₁) (star κ₁) (star γ₁) x * (p.map (starRingEnd ℂ)).eval (x : ℂ) *
          (q.eval (x : ℂ) * paramGaussian a₂ κ₂ γ₂ x)
        = (p.map (starRingEnd ℂ) * q).eval (x : ℂ) *
            (paramGaussian (star a₁) (star κ₁) (star γ₁) x * paramGaussian a₂ κ₂ γ₂ x) := by
          rw [eval_mul]; ring
      _ = _ := by
          rw [paramGaussian_mul_paramGaussian, eval_eq_sum_range' hdeg, Finset.sum_mul]
          exact Finset.sum_congr rfl fun s _ ↦ by ring
  rw [hrew, integral_finsetSum _ fun s _ ↦
    (integrable_pow_mul_paramGaussian ha (star κ₁ + κ₂) (star γ₁ + γ₂) s).const_mul _]
  exact Finset.sum_congr rfl fun s _ ↦ by rw [integral_const_mul, gaussianMoment_def]

/-- `L²(ℝ, ℂ)` inner product of two polynomial-weighted complex Gaussians expressed as a finite
combination of monomial Gaussian moments. -/
theorem inner_evalParamGaussianLp (p q : ℂ[X]) {a₁ a₂ : ℂ} (ha₁ : 0 < a₁.re) (ha₂ : 0 < a₂.re)
    (κ₁ γ₁ κ₂ γ₂ : ℂ) :
    ⟪evalParamGaussianLp p a₁ κ₁ γ₁ ha₁, evalParamGaussianLp q a₂ κ₂ γ₂ ha₂⟫_ℂ =
      ∑ s ∈ Finset.range (p.natDegree + q.natDegree + 1),
        ((p.map (starRingEnd ℂ) * q).coeff s) *
          gaussianMoment s (star a₁ + a₂) (star κ₁ + κ₂) (star γ₁ + γ₂) := by
  rw [MeasureTheory.L2.inner_def]
  have hae : (fun x : ℝ ↦
      ⟪evalParamGaussianLp p a₁ κ₁ γ₁ ha₁ x, evalParamGaussianLp q a₂ κ₂ γ₂ ha₂ x⟫_ℂ) =ᵐ[volume]
      fun x : ℝ ↦ star (p.eval (x : ℂ) * paramGaussian a₁ κ₁ γ₁ x) *
        (q.eval (x : ℂ) * paramGaussian a₂ κ₂ γ₂ x) := by
    filter_upwards [coeFn_evalParamGaussianLp_ae p a₁ κ₁ γ₁ ha₁,
      coeFn_evalParamGaussianLp_ae q a₂ κ₂ γ₂ ha₂] with x hx1 hx2
    simp only [hx1, hx2, RCLike.inner_apply, Complex.star_def]; ring
  rw [integral_congr_ae hae, integral_star_eval_paramGaussian_mul p q ha₁ ha₂ κ₁ γ₁ κ₂ γ₂]

/-- `L²(ℝ, ℂ)` inner product of two pure parametric complex Gaussians equals the zeroth Gaussian
moment at the conjugated-sum parameters. -/
theorem inner_paramGaussianLp {a₁ a₂ : ℂ} (ha₁ : 0 < a₁.re) (ha₂ : 0 < a₂.re)
    (κ₁ γ₁ κ₂ γ₂ : ℂ) :
    ⟪paramGaussianLp a₁ κ₁ γ₁ ha₁, paramGaussianLp a₂ κ₂ γ₂ ha₂⟫_ℂ =
      gaussianMoment 0 (star a₁ + a₂) (star κ₁ + κ₂) (star γ₁ + γ₂) := by
  simpa using inner_evalParamGaussianLp 1 1 ha₁ ha₂ κ₁ γ₁ κ₂ γ₂

private lemma norm_cexp_sub_one_sub_id_le (w : ℂ) :
    ‖Complex.exp w - 1 - w‖ ≤ 3 * ‖w‖ ^ 2 * Real.exp ‖w‖ := by
  by_cases hw : ‖w‖ ≤ 1
  · have := Real.one_le_exp (norm_nonneg w)
    calc
      ‖Complex.exp w - 1 - w‖ ≤ ‖w‖ ^ 2 := Complex.norm_exp_sub_one_sub_id_le hw
      _ ≤ 3 * ‖w‖ ^ 2 * Real.exp ‖w‖ := by nlinarith [sq_nonneg ‖w‖]
  · push Not at hw
    have h1 : (1 : ℝ) ≤ Real.exp ‖w‖ := Real.one_le_exp (norm_nonneg w)
    have hw_exp : ‖w‖ ≤ Real.exp ‖w‖ := by linarith [Real.add_one_le_exp ‖w‖]
    have hre : ‖Complex.exp w‖ ≤ Real.exp ‖w‖ := by
      rw [Complex.norm_exp]; exact Real.exp_le_exp.mpr (Complex.re_le_norm w)
    have htri1 : ‖Complex.exp w - 1‖ ≤ ‖Complex.exp w‖ + 1 :=
      (norm_sub_le (Complex.exp w) 1).trans_eq (by simp)
    have htri : ‖Complex.exp w - 1 - w‖ ≤ ‖Complex.exp w‖ + 1 + ‖w‖ :=
      (norm_sub_le _ _).trans (add_le_add htri1 le_rfl)
    have hsq : (1 : ℝ) ≤ ‖w‖ ^ 2 := by nlinarith
    calc
      ‖Complex.exp w - 1 - w‖ ≤ 3 * Real.exp ‖w‖ := by linarith
      _ = 3 * 1 * Real.exp ‖w‖ := by ring
      _ ≤ 3 * ‖w‖ ^ 2 * Real.exp ‖w‖ := by gcongr

private lemma paramGaussian_taylor_rem_sq_le (k : ℕ) {p : ℂ × ℂ × ℂ} (hp : 0 < p.1.re)
    {v : ℂ × ℂ × ℂ} (hv : ‖v‖ ≤ p.1.re / 8) (x : ℝ) :
    ‖((x : ℂ) ^ k * paramGaussian p.1 p.2.1 p.2.2 x) *
        (Complex.exp (-v.1 * (x : ℂ) ^ 2 + v.2.1 * (x : ℂ) + v.2.2) - 1 -
          (-v.1 * (x : ℂ) ^ 2 + v.2.1 * (x : ℂ) + v.2.2))‖ ^ 2 ≤
      (‖v‖ ^ 2 * (3 * Real.exp (|p.2.1.re| ^ 2 / (2 * p.1.re) + p.2.2.re) *
          Real.exp (p.1.re / 4))) ^ 2 *
        (256 * (|x| ^ (2 * k + 8) + |x| ^ (2 * k)) * Real.exp (-(p.1.re / 2) * x ^ 2)) := by
  set w : ℂ := -v.1 * (x : ℂ) ^ 2 + v.2.1 * (x : ℂ) + v.2.2
  have hw_le : ‖w‖ ≤ ‖v‖ * (x ^ 2 + |x| + 1) := norm_triple_quad_le v x
  have hx_quad : x ^ 2 + |x| + 1 ≤ 2 * x ^ 2 + 2 := by nlinarith [sq_abs x, abs_nonneg x]
  have hexp_w : Real.exp ‖w‖ ≤ Real.exp (p.1.re / 4) * Real.exp (p.1.re / 4 * x ^ 2) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr ((hw_le.trans (mul_le_mul hv hx_quad (by positivity)
      (by positivity))).trans_eq (by ring))
  have hrem_norm :
      ‖((x : ℂ) ^ k * paramGaussian p.1 p.2.1 p.2.2 x) * (Complex.exp w - 1 - w)‖ ≤
        ‖v‖ ^ 2 * (3 * Real.exp (|p.2.1.re| ^ 2 / (2 * p.1.re) + p.2.2.re) *
            Real.exp (p.1.re / 4)) *
          (|x| ^ k * (x ^ 2 + |x| + 1) ^ 2 * Real.exp (-(p.1.re / 4) * x ^ 2)) := by
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    have hw_sq : ‖w‖ ^ 2 ≤ (‖v‖ * (x ^ 2 + |x| + 1)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hw_le 2
    have hexp_sum : Real.exp (-(p.1.re / 2) * x ^ 2) * Real.exp (p.1.re / 4 * x ^ 2) =
        Real.exp (-(p.1.re / 4) * x ^ 2) := by
      rw [← Real.exp_add]; congr 1; ring
    calc
      |x| ^ k * ‖paramGaussian p.1 p.2.1 p.2.2 x‖ * ‖Complex.exp w - 1 - w‖
        ≤ |x| ^ k * (Real.exp (|p.2.1.re| ^ 2 / (2 * p.1.re) + p.2.2.re) *
              Real.exp (-(p.1.re / 2) * x ^ 2)) *
            (3 * (‖v‖ * (x ^ 2 + |x| + 1)) ^ 2 *
              (Real.exp (p.1.re / 4) * Real.exp (p.1.re / 4 * x ^ 2))) := by
            gcongr
            · exact norm_paramGaussian_le hp le_rfl le_rfl le_rfl x
            · exact (norm_cexp_sub_one_sub_id_le w).trans
                (mul_le_mul (mul_le_mul_of_nonneg_left hw_sq (by norm_num))
                  hexp_w (Real.exp_pos _).le (by positivity))
      _ = ‖v‖ ^ 2 * (3 * Real.exp (|p.2.1.re| ^ 2 / (2 * p.1.re) + p.2.2.re) *
            Real.exp (p.1.re / 4)) *
          (|x| ^ k * (x ^ 2 + |x| + 1) ^ 2 *
            (Real.exp (-(p.1.re / 2) * x ^ 2) * Real.exp (p.1.re / 4 * x ^ 2))) := by ring
      _ = _ := by rw [hexp_sum]
  have hpoly_sq : (x ^ 2 + |x| + 1) ^ 4 ≤ 256 * (|x| ^ 8 + 1) := by
    have h1 : x ^ 2 + |x| + 1 ≤ (|x| + 1) ^ 2 := by nlinarith [sq_abs x, abs_nonneg x]
    have h2 : |x| + 1 ≤ 2 * max |x| 1 := by nlinarith [le_max_left |x| 1, le_max_right |x| 1]
    have h4 : (max |x| 1) ^ 8 ≤ |x| ^ 8 + 1 := by
      rcases le_total |x| 1 with hx1 | hx1
      · rw [max_eq_right hx1]; simp
      · rw [max_eq_left hx1]; linarith
    calc
      (x ^ 2 + |x| + 1) ^ 4 ≤ ((|x| + 1) ^ 2) ^ 4 := pow_le_pow_left₀ (by positivity) h1 4
      _ ≤ (2 * max |x| 1) ^ 8 := by rw [← pow_mul]; exact pow_le_pow_left₀ (by positivity) h2 8
      _ ≤ 256 * (|x| ^ 8 + 1) := by rw [mul_pow]; norm_num; gcongr
  have hsq_le :
      (|x| ^ k * (x ^ 2 + |x| + 1) ^ 2 * Real.exp (-(p.1.re / 4) * x ^ 2)) ^ 2 ≤
        256 * (|x| ^ (2 * k + 8) + |x| ^ (2 * k)) * Real.exp (-(p.1.re / 2) * x ^ 2) := by
    have hexp2 : (Real.exp (-(p.1.re / 4) * x ^ 2)) ^ 2 = Real.exp (-(p.1.re / 2) * x ^ 2) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    rw [mul_pow, mul_pow, ← pow_mul, mul_comm k 2, ← pow_mul, hexp2]
    calc
      |x| ^ (2 * k) * (x ^ 2 + |x| + 1) ^ 4 * Real.exp (-(p.1.re / 2) * x ^ 2)
        ≤ |x| ^ (2 * k) * (256 * (|x| ^ 8 + 1)) * Real.exp (-(p.1.re / 2) * x ^ 2) := by gcongr
      _ = _ := by rw [pow_add]; ring
  refine (pow_le_pow_left₀ (norm_nonneg _) hrem_norm 2).trans ?_
  rw [mul_pow]; gcongr

/-- Holomorphic `L²(ℝ, ℂ)` Fréchet differentiability of monomial-weighted complex Gaussians
`q ↦ x ^ k * paramGaussian q.1 q.2.1 q.2.2 x` near any parameter `p` with `0 < p.1.re`. -/
theorem hasFDerivAt_powParamGaussianLp (k : ℕ) {p : ℂ × ℂ × ℂ} (hp : 0 < p.1.re)
    {u : ℂ × ℂ × ℂ → MeasureTheory.Lp ℂ 2 (volume : Measure ℝ)}
    (hu : ∀ᶠ q in 𝓝 p, (u q : ℝ → ℂ) =ᵐ[volume]
      fun x : ℝ ↦ (x : ℂ) ^ k * paramGaussian q.1 q.2.1 q.2.2 x) :
    HasFDerivAt u
      ((ContinuousLinearMap.fst ℂ ℂ (ℂ × ℂ)).smulRight
          (-evalParamGaussianLp (X ^ (k + 2)) p.1 p.2.1 p.2.2 hp) +
        ((ContinuousLinearMap.fst ℂ ℂ ℂ).comp
          (ContinuousLinearMap.snd ℂ ℂ (ℂ × ℂ))).smulRight
            (evalParamGaussianLp (X ^ (k + 1)) p.1 p.2.1 p.2.2 hp) +
        ((ContinuousLinearMap.snd ℂ ℂ ℂ).comp
          (ContinuousLinearMap.snd ℂ ℂ (ℂ × ℂ))).smulRight
            (evalParamGaussianLp (X ^ k) p.1 p.2.1 p.2.2 hp)) p := by
  let D : ℂ × ℂ × ℂ →L[ℂ] MeasureTheory.Lp ℂ 2 (volume : Measure ℝ) :=
    (ContinuousLinearMap.fst ℂ ℂ (ℂ × ℂ)).smulRight
        (-evalParamGaussianLp (X ^ (k + 2)) p.1 p.2.1 p.2.2 hp) +
      ((ContinuousLinearMap.fst ℂ ℂ ℂ).comp
        (ContinuousLinearMap.snd ℂ ℂ (ℂ × ℂ))).smulRight
          (evalParamGaussianLp (X ^ (k + 1)) p.1 p.2.1 p.2.2 hp) +
      ((ContinuousLinearMap.snd ℂ ℂ ℂ).comp
        (ContinuousLinearMap.snd ℂ ℂ (ℂ × ℂ))).smulRight
          (evalParamGaussianLp (X ^ k) p.1 p.2.1 p.2.2 hp)
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.eventually_nhds_iff.mp hu
  have hu_p := hδ₀ (Metric.mem_ball_self hδ₀_pos)
  set δ : ℝ := min δ₀ (p.1.re / 8)
  have hδ_pos : 0 < δ := lt_min hδ₀_pos (by positivity)
  set C₁ : ℝ := 3 * Real.exp (|p.2.1.re| ^ 2 / (2 * p.1.re) + p.2.2.re) * Real.exp (p.1.re / 4)
  let ψ : ℝ → ℝ := fun x ↦
    256 * (|x| ^ (2 * k + 8) + |x| ^ (2 * k)) * Real.exp (-(p.1.re / 2) * x ^ 2)
  have hψ_int : Integrable ψ := by
    have h1 := Real.integrable_abs_pow_mul_exp_neg_mul_sq (2 * k + 8) (half_pos hp)
    have h2 := Real.integrable_abs_pow_mul_exp_neg_mul_sq (2 * k) (half_pos hp)
    refine ((h1.add h2).const_mul 256).congr (ae_of_all _ fun x ↦ ?_)
    simp only [ψ, Pi.add_apply, pow_add]; ring
  set M : ℝ := C₁ ^ 2 * ∫ x : ℝ, ψ x
  have hM_nonneg : 0 ≤ M :=
    mul_nonneg (sq_nonneg _) (integral_nonneg fun x ↦ by dsimp only [ψ]; positivity)
  have hbound : ∀ q ∈ Metric.ball p δ, ‖u q - u p - D (q - p)‖ ≤ Real.sqrt M * ‖q - p‖ ^ 2 := by
    intro q hq
    rw [Metric.mem_ball] at hq
    have hu_q := hδ₀ (hq.trans_le (min_le_left _ _))
    set v : ℂ × ℂ × ℂ := q - p
    have hv_norm : ‖v‖ ≤ p.1.re / 8 := by
      rw [dist_eq_norm] at hq; exact hq.le.trans (min_le_right _ _)
    let g₂ := evalParamGaussianLp (X ^ (k + 2)) p.1 p.2.1 p.2.2 hp
    let g₁ := evalParamGaussianLp (X ^ (k + 1)) p.1 p.2.1 p.2.2 hp
    let g₀ := evalParamGaussianLp (X ^ k) p.1 p.2.1 p.2.2 hp
    have hDv : D v = (-v.1) • g₂ + v.2.1 • g₁ + v.2.2 • g₀ := by
      simp only [D, add_apply, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', g₂, g₁, g₀, smul_neg, neg_smul]
    have hae_D : (D v : ℝ → ℂ) =ᵐ[volume] fun x : ℝ ↦
        (-v.1 * (x : ℂ) ^ 2 + v.2.1 * (x : ℂ) + v.2.2) *
          ((x : ℂ) ^ k * paramGaussian p.1 p.2.1 p.2.2 x) := by
      rw [hDv]
      filter_upwards [MeasureTheory.Lp.coeFn_add ((-v.1) • g₂ + v.2.1 • g₁) (v.2.2 • g₀),
        MeasureTheory.Lp.coeFn_add ((-v.1) • g₂) (v.2.1 • g₁),
        MeasureTheory.Lp.coeFn_smul (-v.1) g₂, MeasureTheory.Lp.coeFn_smul v.2.1 g₁,
        MeasureTheory.Lp.coeFn_smul v.2.2 g₀,
        coeFn_evalParamGaussianLp_ae (X ^ (k + 2)) p.1 p.2.1 p.2.2 hp,
        coeFn_evalParamGaussianLp_ae (X ^ (k + 1)) p.1 p.2.1 p.2.2 hp,
        coeFn_evalParamGaussianLp_ae (X ^ k) p.1 p.2.1 p.2.2 hp]
        with x h1 h2 hs2 hs1 hs0 hg2 hg1 hg0
      rw [h1, Pi.add_apply, h2, Pi.add_apply, hs2, hs1, hs0, Pi.smul_apply, Pi.smul_apply,
        Pi.smul_apply, hg2, hg1, hg0]
      simp only [eval_pow, eval_X, smul_eq_mul]; rw [pow_add, pow_add, pow_one]; ring
    have hae_rem : ((u q - u p - D v : MeasureTheory.Lp ℂ 2 volume) : ℝ → ℂ) =ᵐ[volume]
        fun x : ℝ ↦ ((x : ℂ) ^ k * paramGaussian p.1 p.2.1 p.2.2 x) *
          (Complex.exp (-v.1 * (x : ℂ) ^ 2 + v.2.1 * (x : ℂ) + v.2.2) - 1 -
            (-v.1 * (x : ℂ) ^ 2 + v.2.1 * (x : ℂ) + v.2.2)) := by
      filter_upwards [MeasureTheory.Lp.coeFn_sub (u q - u p) (D v),
        MeasureTheory.Lp.coeFn_sub (u q) (u p), hu_q, hu_p, hae_D]
        with x hsub1 hsub2 hxq hxp hxD
      rw [hsub1, Pi.sub_apply, hsub2, Pi.sub_apply, hxq, hxp, hxD]
      have hpg : paramGaussian q.1 q.2.1 q.2.2 x =
          paramGaussian p.1 p.2.1 p.2.2 x *
            Complex.exp (-v.1 * (x : ℂ) ^ 2 + v.2.1 * (x : ℂ) + v.2.2) := by
        rw [paramGaussian_def, paramGaussian_def, ← Complex.exp_add]
        congr 1; simp only [v, Prod.fst_sub, Prod.snd_sub]; ring
      rw [hpg]; ring
    have hint_norm_sq : ‖u q - u p - D v‖ ^ 2 ≤ (‖v‖ ^ 2) ^ 2 * M := by
      let rem : ℝ → ℂ := fun x ↦ ((x : ℂ) ^ k * paramGaussian p.1 p.2.1 p.2.2 x) *
        (Complex.exp (-v.1 * (x : ℂ) ^ 2 + v.2.1 * (x : ℂ) + v.2.2) - 1 -
          (-v.1 * (x : ℂ) ^ 2 + v.2.1 * (x : ℂ) + v.2.2))
      have h_eq : ∫ x : ℝ, ‖(u q - u p - D v) x‖ ^ 2 = ∫ x : ℝ, ‖rem x‖ ^ 2 :=
        integral_congr_ae (hae_rem.mono fun x hx ↦ by dsimp only [rem]; rw [hx])
      rw [← MeasureTheory.Lp.integral_norm_sq_eq_norm_sq, h_eq]
      refine (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ by positivity) (hψ_int.const_mul _)
        (ae_of_all _ fun x ↦ paramGaussian_taylor_rem_sq_le k hp hv_norm x)).trans_eq ?_
      rw [integral_const_mul]; dsimp only [M]; ring
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp ?_
    rw [mul_pow, Real.sq_sqrt hM_nonneg]; simpa [mul_comm] using hint_norm_sq
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  refine Asymptotics.isLittleO_iff.mpr fun ε hε ↦ ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ × ℂ × ℂ) (lt_min hδ_pos (by positivity) :
      0 < min δ (ε / (Real.sqrt M + 1)))] with h hh
  rw [Metric.mem_ball, dist_zero_right] at hh
  have h1 := hbound (p + h) (by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]; exact hh.trans_le (min_le_left _ _))
  rw [add_sub_cancel_left] at h1
  have h2 : Real.sqrt M * ‖h‖ ≤ ε :=
    (mul_le_mul (le_add_of_nonneg_right zero_le_one) (hh.trans_le (min_le_right _ _)).le
      (norm_nonneg h) (by positivity)).trans_eq (mul_div_cancel₀ _ (by positivity))
  exact (h1.trans_eq (by ring)).trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg h))

/-- Holomorphic `L²(ℝ, ℂ)` Fréchet differentiability of a parameter-dependent polynomial-weighted
complex Gaussian `y ↦ (∑ i ∈ range N, c i y * t^i) * paramGaussian (θ y).1 (θ y).2.1 (θ y).2.2 t`
whenever each coefficient `c i` and parameter map `θ` are `ℂ`-differentiable at `x` with
`0 < (θ x).1.re`. -/
theorem hasFDerivAt_evalParamGaussianLp {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (N : ℕ) {c : ℕ → V → ℂ} {θ : V → ℂ × ℂ × ℂ} {x : V}
    (hc : ∀ i ∈ Finset.range N, DifferentiableAt ℂ (c i) x)
    (hθ : DifferentiableAt ℂ θ x) (ha : 0 < (θ x).1.re)
    {u : V → MeasureTheory.Lp ℂ 2 (volume : Measure ℝ)}
    (hu : ∀ᶠ y in 𝓝 x, (u y : ℝ → ℂ) =ᵐ[volume]
      fun t : ℝ ↦ (∑ i ∈ Finset.range N, c i y * (t : ℂ) ^ i) *
        paramGaussian (θ y).1 (θ y).2.1 (θ y).2.2 t) :
    HasFDerivAt u
      (∑ i ∈ Finset.range N,
        ((fderiv ℂ (c i) x).smulRight
            (evalParamGaussianLp (X ^ i) (θ x).1 (θ x).2.1 (θ x).2.2 ha) +
          (c i x) •
            (((ContinuousLinearMap.fst ℂ ℂ (ℂ × ℂ)).smulRight
                  (-evalParamGaussianLp (X ^ (i + 2)) (θ x).1 (θ x).2.1 (θ x).2.2 ha) +
                ((ContinuousLinearMap.fst ℂ ℂ ℂ).comp
                  (ContinuousLinearMap.snd ℂ ℂ (ℂ × ℂ))).smulRight
                    (evalParamGaussianLp (X ^ (i + 1)) (θ x).1 (θ x).2.1 (θ x).2.2 ha) +
                ((ContinuousLinearMap.snd ℂ ℂ ℂ).comp
                  (ContinuousLinearMap.snd ℂ ℂ (ℂ × ℂ))).smulRight
                    (evalParamGaussianLp (X ^ i) (θ x).1 (θ x).2.1 (θ x).2.2 ha)).comp
              (fderiv ℂ θ x)))) x := by
  classical
  let g : ℕ → ℂ × ℂ × ℂ → MeasureTheory.Lp ℂ 2 (volume : Measure ℝ) := fun i q ↦
    if hq : 0 < q.1.re then evalParamGaussianLp (X ^ i) q.1 q.2.1 q.2.2 hq else 0
  have hopen : IsOpen {q : ℂ × ℂ × ℂ | 0 < q.1.re} :=
    isOpen_lt continuous_const (Complex.continuous_re.comp continuous_fst)
  have hg_diff := fun i : ℕ ↦ hasFDerivAt_powParamGaussianLp i ha (u := g i) (by
    filter_upwards [hopen.mem_nhds ha] with q hq
    rw [show g i q = evalParamGaussianLp (X ^ i) q.1 q.2.1 q.2.2 hq from by simp [g, hq]]
    filter_upwards [coeFn_evalParamGaussianLp_ae (X ^ i) q.1 q.2.1 q.2.2 hq] with t ht
    simpa only [eval_pow, eval_X] using ht)
  let termF' : ℕ → V →L[ℂ] MeasureTheory.Lp ℂ 2 (volume : Measure ℝ) := fun i ↦
    c i x •
        (((ContinuousLinearMap.fst ℂ ℂ (ℂ × ℂ)).smulRight
              (-evalParamGaussianLp (X ^ (i + 2)) (θ x).1 (θ x).2.1 (θ x).2.2 ha) +
            ((ContinuousLinearMap.fst ℂ ℂ ℂ).comp
              (ContinuousLinearMap.snd ℂ ℂ (ℂ × ℂ))).smulRight
                (evalParamGaussianLp (X ^ (i + 1)) (θ x).1 (θ x).2.1 (θ x).2.2 ha) +
            ((ContinuousLinearMap.snd ℂ ℂ ℂ).comp
              (ContinuousLinearMap.snd ℂ ℂ (ℂ × ℂ))).smulRight
                (evalParamGaussianLp (X ^ i) (θ x).1 (θ x).2.1 (θ x).2.2 ha)).comp
          (fderiv ℂ θ x)) +
      (fderiv ℂ (c i) x).smulRight (g i (θ x))
  have hterm_diff : ∀ i ∈ Finset.range N, HasFDerivAt (fun y ↦ c i y • g i (θ y)) (termF' i) x :=
    fun i hi ↦ (hc i hi).hasFDerivAt.smul ((hg_diff i).comp x hθ.hasFDerivAt)
  refine ((HasFDerivAt.fun_sum hterm_diff).congr_fderiv ?_).congr_of_eventuallyEq ?_
  · apply ContinuousLinearMap.ext; intro w
    simp only [termF', sum_apply, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hgx : g i (θ x) = evalParamGaussianLp (X ^ i) (θ x).1 (θ x).2.1 (θ x).2.2 ha := by
      simp [g, ha]
    rw [hgx]; abel
  · filter_upwards [hu, hθ.continuousAt.preimage_mem_nhds (hopen.mem_nhds ha)] with y hy hyθ
    have hy' : 0 < (θ y).1.re := hyθ
    apply MeasureTheory.Lp.ext
    have hsum_ae : ((∑ i ∈ Finset.range N, c i y • g i (θ y) :
        MeasureTheory.Lp ℂ 2 volume) : ℝ → ℂ) =ᵐ[volume]
        fun t : ℝ ↦ ∑ i ∈ Finset.range N,
          c i y * ((t : ℂ) ^ i * paramGaussian (θ y).1 (θ y).2.1 (θ y).2.2 t) := by
      induction Finset.range N using Finset.induction_on with
      | empty =>
        exact (MeasureTheory.Lp.coeFn_zero ℂ 2 volume).trans (Eventually.of_forall fun _ ↦ rfl)
      | insert a s has ih =>
        rw [Finset.sum_insert has]; simp_rw [Finset.sum_insert has]
        have hga : g a (θ y) = evalParamGaussianLp (X ^ a) (θ y).1 (θ y).2.1 (θ y).2.2 hy' := by
          simp [g, hy']
        have ha_ae : ((c a y • g a (θ y) : MeasureTheory.Lp ℂ 2 volume) : ℝ → ℂ) =ᵐ[volume]
            fun t : ℝ ↦ c a y * ((t : ℂ) ^ a * paramGaussian (θ y).1 (θ y).2.1 (θ y).2.2 t) := by
          rw [hga]
          filter_upwards [MeasureTheory.Lp.coeFn_smul (c a y)
              (evalParamGaussianLp (X ^ a) (θ y).1 (θ y).2.1 (θ y).2.2 hy'),
            coeFn_evalParamGaussianLp_ae (X ^ a) (θ y).1 (θ y).2.1 (θ y).2.2 hy'] with t ht1 ht2
          rw [ht1, Pi.smul_apply, ht2, eval_pow, eval_X, smul_eq_mul]
        filter_upwards [MeasureTheory.Lp.coeFn_add (c a y • g a (θ y))
            (∑ i ∈ s, c i y • g i (θ y)), ha_ae, ih] with t htadd hta hts
        rw [htadd, Pi.add_apply, hta, hts]
    filter_upwards [hy, hsum_ae] with t ht1 ht2
    rw [ht1, ht2, Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ by ring

private lemma sum_range_sum_range_eq_sum_antidiagonal (m n : ℕ)
    (f : ℕ → ℕ → ℂ) (G : ℕ → ℂ) :
    (∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (n + 1), f i j * G (i + j)) =
      ∑ s ∈ Finset.range (m + n + 1),
        (∑ ij ∈ Finset.antidiagonal s with ij.1 ≤ m ∧ ij.2 ≤ n, f ij.1 ij.2) * G s := by
  simp_rw [Finset.sum_mul, ← Finset.sum_product']
  rw [Finset.sum_sigma' (s := Finset.range (m + n + 1))
    (t := fun s ↦ (Finset.antidiagonal s).filter fun ij ↦ ij.1 ≤ m ∧ ij.2 ≤ n)
    (f := fun s ij ↦ f ij.1 ij.2 * G s)]
  refine Finset.sum_nbij' (fun ij : ℕ × ℕ ↦ ⟨ij.1 + ij.2, ij⟩) (fun p ↦ p.2)
    (fun ij hij ↦ by simp_all [Finset.mem_product, Finset.mem_range]; omega)
    (fun p hp ↦ by simp_all [Finset.mem_sigma, Finset.mem_range])
    (fun _ _ ↦ rfl)
    (fun p hp ↦ by
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_antidiagonal] at hp
      exact Sigma.ext hp.2.1 (heq_of_eq rfl))
    (fun _ _ ↦ rfl)

/-- General `L²(ℝ, ℂ)` Wirtinger derivative of a polynomial-weighted Gaussian inner product
with respect to an arbitrary complex parameter `y : V` in direction `v : V`. -/
theorem wirtingerDeriv_inner_evalParamGaussianLp {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] {m n : ℕ} {α β : ℕ → V → ℂ} {θ₁ θ₂ : V → ℂ × ℂ × ℂ} {x : V}
    (hα : ∀ i ∈ Finset.range (m + 1), DifferentiableAt ℂ (α i) x)
    (hβ : ∀ j ∈ Finset.range (n + 1), DifferentiableAt ℂ (β j) x)
    (hθ₁ : DifferentiableAt ℂ θ₁ x) (hθ₂ : DifferentiableAt ℂ θ₂ x)
    (ha₁ : 0 < (θ₁ x).1.re) (ha₂ : 0 < (θ₂ x).1.re)
    {h₁ h₂ : V → MeasureTheory.Lp ℂ 2 (volume : Measure ℝ)}
    (hh₁ : ∀ᶠ y in 𝓝 x, (h₁ y : ℝ → ℂ) =ᵐ[volume]
      fun t : ℝ ↦ (∑ i ∈ Finset.range (m + 1), α i y * (t : ℂ) ^ i) *
        paramGaussian (θ₁ y).1 (θ₁ y).2.1 (θ₁ y).2.2 t)
    (hh₂ : ∀ᶠ y in 𝓝 x, (h₂ y : ℝ → ℂ) =ᵐ[volume]
      fun t : ℝ ↦ (∑ j ∈ Finset.range (n + 1), β j y * (t : ℂ) ^ j) *
        paramGaussian (θ₂ y).1 (θ₂ y).2.1 (θ₂ y).2.2 t)
    (v : V) :
    TauCeti.wirtingerDeriv (fun y ↦ ⟪h₁ y, h₂ y⟫_ℂ) x v =
      ∑ s ∈ Finset.range (m + n + 1),
        ((∑ ij ∈ Finset.antidiagonal s with ij.1 ≤ m ∧ ij.2 ≤ n,
            star (α ij.1 x) * fderiv ℂ (β ij.2) x v) *
          gaussianMoment s (star (θ₁ x).1 + (θ₂ x).1) (star (θ₁ x).2.1 + (θ₂ x).2.1)
            (star (θ₁ x).2.2 + (θ₂ x).2.2) +
          (∑ ij ∈ Finset.antidiagonal s with ij.1 ≤ m ∧ ij.2 ≤ n,
            star (α ij.1 x) * β ij.2 x) *
          (-gaussianMoment (s + 2) (star (θ₁ x).1 + (θ₂ x).1) (star (θ₁ x).2.1 + (θ₂ x).2.1)
              (star (θ₁ x).2.2 + (θ₂ x).2.2) * (fderiv ℂ θ₂ x v).1 +
            gaussianMoment (s + 1) (star (θ₁ x).1 + (θ₂ x).1) (star (θ₁ x).2.1 + (θ₂ x).2.1)
              (star (θ₁ x).2.2 + (θ₂ x).2.2) * (fderiv ℂ θ₂ x v).2.1 +
            gaussianMoment s (star (θ₁ x).1 + (θ₂ x).1) (star (θ₁ x).2.1 + (θ₂ x).2.1)
              (star (θ₁ x).2.2 + (θ₂ x).2.2) * (fderiv ℂ θ₂ x v).2.2)) := by
  have hd₁ := hasFDerivAt_evalParamGaussianLp (m + 1) hα hθ₁ ha₁ hh₁
  have hd₂ := hasFDerivAt_evalParamGaussianLp (n + 1) hβ hθ₂ ha₂ hh₂
  rw [wirtingerDeriv_inner hd₁.differentiableAt hd₂.differentiableAt v, hd₂.fderiv]
  set G : ℕ → ℂ := fun s ↦
    gaussianMoment s (star (θ₁ x).1 + (θ₂ x).1) (star (θ₁ x).2.1 + (θ₂ x).2.1)
      (star (θ₁ x).2.2 + (θ₂ x).2.2)
  have ha₁₂ : 0 < (star (θ₁ x).1 + (θ₂ x).1).re := by simpa using add_pos ha₁ ha₂
  have hinner_pow : ∀ k : ℕ,
      ⟪h₁ x, evalParamGaussianLp (X ^ k) (θ₂ x).1 (θ₂ x).2.1 (θ₂ x).2.2 ha₂⟫_ℂ =
        ∑ i ∈ Finset.range (m + 1), star (α i x) * G (i + k) := by
    intro k
    rw [MeasureTheory.L2.inner_def]
    have hae : (fun t : ℝ ↦
        ⟪h₁ x t, evalParamGaussianLp (X ^ k) (θ₂ x).1 (θ₂ x).2.1 (θ₂ x).2.2 ha₂ t⟫_ℂ) =ᵐ[volume]
        fun t : ℝ ↦ ∑ i ∈ Finset.range (m + 1), star (α i x) *
          ((t : ℂ) ^ (i + k) *
            paramGaussian (star (θ₁ x).1 + (θ₂ x).1) (star (θ₁ x).2.1 + (θ₂ x).2.1)
              (star (θ₁ x).2.2 + (θ₂ x).2.2) t) := by
      filter_upwards [hh₁.self_of_nhds, coeFn_evalParamGaussianLp_ae (X ^ k) (θ₂ x).1 (θ₂ x).2.1
          (θ₂ x).2.2 ha₂] with t ht1 ht2
      rw [RCLike.inner_apply, ht1, ht2, Complex.star_def, eval_pow, eval_X]
      simp only [← Complex.star_def, star_mul, star_paramGaussian, map_sum, Finset.sum_mul,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Complex.star_def, map_pow, conj_ofReal, ← Complex.star_def, pow_add]
      calc
        (t : ℂ) ^ k * paramGaussian (θ₂ x).1 (θ₂ x).2.1 (θ₂ x).2.2 t *
            (paramGaussian (star (θ₁ x).1) (star (θ₁ x).2.1) (star (θ₁ x).2.2) t *
              ((t : ℂ) ^ i * star (α i x)))
          = star (α i x) * ((t : ℂ) ^ i * (t : ℂ) ^ k *
              (paramGaussian (star (θ₁ x).1) (star (θ₁ x).2.1) (star (θ₁ x).2.2) t *
                paramGaussian (θ₂ x).1 (θ₂ x).2.1 (θ₂ x).2.2 t)) := by ring
        _ = _ := by rw [paramGaussian_mul_paramGaussian]
    rw [integral_congr_ae hae, integral_finsetSum _ fun i _ ↦
      (integrable_pow_mul_paramGaussian ha₁₂ _ _ (i + k)).const_mul _]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [integral_const_mul]; dsimp only [G]; rw [gaussianMoment_def]
  rw [sum_apply, inner_sum]
  have hterm : ∀ j ∈ Finset.range (n + 1),
      ⟪h₁ x,
        (((fderiv ℂ (β j) x).smulRight
              (evalParamGaussianLp (X ^ j) (θ₂ x).1 (θ₂ x).2.1 (θ₂ x).2.2 ha₂) +
            (β j x) •
              (((ContinuousLinearMap.fst ℂ ℂ (ℂ × ℂ)).smulRight
                    (-evalParamGaussianLp (X ^ (j + 2)) (θ₂ x).1 (θ₂ x).2.1 (θ₂ x).2.2 ha₂) +
                  ((ContinuousLinearMap.fst ℂ ℂ ℂ).comp
                    (ContinuousLinearMap.snd ℂ ℂ (ℂ × ℂ))).smulRight
                      (evalParamGaussianLp (X ^ (j + 1)) (θ₂ x).1 (θ₂ x).2.1 (θ₂ x).2.2 ha₂) +
                  ((ContinuousLinearMap.snd ℂ ℂ ℂ).comp
                    (ContinuousLinearMap.snd ℂ ℂ (ℂ × ℂ))).smulRight
                      (evalParamGaussianLp (X ^ j) (θ₂ x).1 (θ₂ x).2.1 (θ₂ x).2.2 ha₂)).comp
                (fderiv ℂ θ₂ x))) v)⟫_ℂ =
        ∑ i ∈ Finset.range (m + 1),
          ((star (α i x) * fderiv ℂ (β j) x v) * G (i + j) +
            (star (α i x) * β j x) * (-G (i + j + 2) * (fderiv ℂ θ₂ x v).1 +
              G (i + j + 1) * (fderiv ℂ θ₂ x v).2.1 + G (i + j) * (fderiv ℂ θ₂ x v).2.2)) := by
    intro j _
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_neg]
    rw [inner_add_right, inner_smul_right, inner_smul_right, inner_add_right, inner_add_right,
      inner_neg_right, inner_smul_right, inner_smul_right, inner_smul_right, hinner_pow j,
      hinner_pow (j + 2), hinner_pow (j + 1)]
    simp_rw [Finset.mul_sum]; simp_rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [show i + (j + 2) = i + j + 2 by omega, show i + (j + 1) = i + j + 1 by omega]; ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  simp_rw [Finset.sum_add_distrib]
  rw [sum_range_sum_range_eq_sum_antidiagonal m n
    (fun i j ↦ star (α i x) * fderiv ℂ (β j) x v) G]
  simp_rw [mul_add, Finset.sum_add_distrib,
    sum_range_sum_range_eq_sum_antidiagonal m n (fun i j ↦ star (α i x) * β j x)
      (fun k ↦ -G (k + 2) * (fderiv ℂ θ₂ x v).1),
    sum_range_sum_range_eq_sum_antidiagonal m n (fun i j ↦ star (α i x) * β j x)
      (fun k ↦ G (k + 1) * (fderiv ℂ θ₂ x v).2.1),
    sum_range_sum_range_eq_sum_antidiagonal m n (fun i j ↦ star (α i x) * β j x)
      (fun k ↦ G k * (fderiv ℂ θ₂ x v).2.2),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ ↦ ?_; ring

private lemma memLp_sum_mul_paramGaussian (N : ℕ) (c : ℕ → ℂ) {a : ℂ} (ha : 0 < a.re) (κ γ : ℂ) :
    MemLp (fun t : ℝ ↦ (∑ i ∈ Finset.range N, c i * (t : ℂ) ^ i) * paramGaussian a κ γ t)
      2 volume := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hrew : (fun t : ℝ ↦ (∑ i ∈ Finset.range (N + 1), c i * (t : ℂ) ^ i) *
        paramGaussian a κ γ t) =
        (fun t : ℝ ↦ (∑ i ∈ Finset.range N, c i * (t : ℂ) ^ i) * paramGaussian a κ γ t) +
          fun t : ℝ ↦ c N • ((t : ℂ) ^ N * paramGaussian a κ γ t) := by
      ext t; simp [Finset.sum_range_succ, add_mul, mul_assoc]
    rw [hrew]; exact ih.add ((memLp_pow_mul_paramGaussian ha κ γ N).const_smul (c N))

private lemma eventuallyEq_inner_toLp_integral
    {f : (ℂ × ℂ × ℂ) → ℝ → ℂ} {θ₁ θ₂ : (ℂ × ℂ × ℂ) → ℂ × ℂ × ℂ}
    {m n : ℕ} {α β : ℕ → (ℂ × ℂ × ℂ) → ℂ} {z₀ : ℂ × ℂ × ℂ}
    (ha₁ : ∀ᶠ z in 𝓝 z₀, 0 < (θ₁ z).1.re) (ha₂ : ∀ᶠ z in 𝓝 z₀, 0 < (θ₂ z).1.re)
    (h₁ h₂ : (ℂ × ℂ × ℂ) → MeasureTheory.Lp ℂ 2 (volume : Measure ℝ))
    (hh₁ : ∀ z, 0 < (θ₁ z).1.re → (h₁ z : ℝ → ℂ) =ᵐ[volume]
      fun t : ℝ ↦ (∑ i ∈ Finset.range (m + 1), α i z * (t : ℂ) ^ i) *
        paramGaussian (θ₁ z).1 (θ₁ z).2.1 (θ₁ z).2.2 t)
    (hh₂ : ∀ z, 0 < (θ₂ z).1.re → (h₂ z : ℝ → ℂ) =ᵐ[volume]
      fun t : ℝ ↦ (∑ j ∈ Finset.range (n + 1), β j z * (t : ℂ) ^ j) *
        paramGaussian (θ₂ z).1 (θ₂ z).2.1 (θ₂ z).2.2 t)
    (hf : ∀ z, f z = fun x : ℝ ↦
      star ((∑ i ∈ Finset.range (m + 1), α i z * (x : ℂ) ^ i) *
          paramGaussian (θ₁ z).1 (θ₁ z).2.1 (θ₁ z).2.2 x) *
        ((∑ j ∈ Finset.range (n + 1), β j z * (x : ℂ) ^ j) *
          paramGaussian (θ₂ z).1 (θ₂ z).2.1 (θ₂ z).2.2 x)) :
    (fun z ↦ ∫ x : ℝ, f z x) =ᶠ[𝓝 z₀] fun z ↦ ⟪h₁ z, h₂ z⟫_ℂ := by
  filter_upwards [ha₁, ha₂] with z hz₁ hz₂
  rw [MeasureTheory.L2.inner_def, hf z]
  refine (integral_congr_ae ?_).symm
  filter_upwards [hh₁ z hz₁, hh₂ z hz₂] with x hx1 hx2
  rw [RCLike.inner_apply, hx1, hx2, mul_comm, ← Complex.star_def]

/-- Wirtinger derivative with respect to the first parameter vector `ξ = (a₁, κ₁, γ₁)` of a
polynomial-weighted Gaussian integral pairing with parameter-dependent polynomial coefficients:
only the second factor `Q₂` contributes. -/
theorem wirtingerDeriv_integral_star_paramGaussian_left
    {m n : ℕ} {α β : ℕ → (ℂ × ℂ × ℂ) × (ℂ × ℂ × ℂ) → ℂ}
    {ξ η : ℂ × ℂ × ℂ} (hξ : 0 < ξ.1.re) (hη : 0 < η.1.re)
    (hα : ∀ i ∈ Finset.range (m + 1), DifferentiableAt ℂ (fun z ↦ α i (z, η)) ξ)
    (hβ : ∀ j ∈ Finset.range (n + 1), DifferentiableAt ℂ (fun z ↦ β j (z, η)) ξ)
    (v : ℂ × ℂ × ℂ) :
    TauCeti.wirtingerDeriv (fun z : ℂ × ℂ × ℂ ↦
      ∫ x : ℝ,
        star ((∑ i ∈ Finset.range (m + 1), α i (z, η) * (x : ℂ) ^ i) *
            paramGaussian z.1 z.2.1 z.2.2 x) *
          ((∑ j ∈ Finset.range (n + 1), β j (z, η) * (x : ℂ) ^ j) *
            paramGaussian η.1 η.2.1 η.2.2 x)) ξ v =
      ∑ s ∈ Finset.range (m + n + 1),
        (∑ ij ∈ Finset.antidiagonal s with ij.1 ≤ m ∧ ij.2 ≤ n,
          star (α ij.1 (ξ, η)) * fderiv ℂ (fun z ↦ β ij.2 (z, η)) ξ v) *
            gaussianMoment s (star ξ.1 + η.1) (star ξ.2.1 + η.2.1) (star ξ.2.2 + η.2.2) := by
  classical
  let h₁ : ℂ × ℂ × ℂ → MeasureTheory.Lp ℂ 2 (volume : Measure ℝ) := fun z ↦
    if hz : 0 < z.1.re then
      (memLp_sum_mul_paramGaussian (m + 1) (fun i ↦ α i (z, η)) hz z.2.1 z.2.2).toLp _
    else 0
  let h₂ : ℂ × ℂ × ℂ → MeasureTheory.Lp ℂ 2 (volume : Measure ℝ) := fun z ↦
    (memLp_sum_mul_paramGaussian (n + 1) (fun j ↦ β j (z, η)) hη η.2.1 η.2.2).toLp _
  have hopen : IsOpen {z : ℂ × ℂ × ℂ | 0 < z.1.re} :=
    isOpen_lt continuous_const (Complex.continuous_re.comp continuous_fst)
  have hh₁ : ∀ z, 0 < z.1.re → (h₁ z : ℝ → ℂ) =ᵐ[volume] _ := fun z hz ↦ by
    simp only [h₁, hz, ↓reduceDIte]; exact MemLp.coeFn_toLp _
  have hh₂ : ∀ z, 0 < η.1.re → (h₂ z : ℝ → ℂ) =ᵐ[volume] _ := fun z _ ↦ MemLp.coeFn_toLp _
  rw [(eventuallyEq_inner_toLp_integral (hopen.mem_nhds hξ) (Eventually.of_forall fun _ ↦ hη)
    h₁ h₂ hh₁ hh₂ fun _ ↦ rfl).wirtingerDeriv_eq]
  have hres := wirtingerDeriv_inner_evalParamGaussianLp hα hβ differentiableAt_id
    (differentiableAt_const η) hξ hη (eventually_of_mem (hopen.mem_nhds hξ) hh₁)
    (Eventually.of_forall fun z ↦ hh₂ z hη) v
  have hf0 : fderiv ℂ (fun _ : ℂ × ℂ × ℂ ↦ η) ξ v = 0 := by simp
  simpa only [hf0, id_eq, Prod.fst_zero, Prod.snd_zero, mul_zero, neg_zero, add_zero,
    zero_add] using hres

/-- Wirtinger derivative with respect to the second parameter vector `η = (a₂, κ₂, γ₂)` of a
polynomial-weighted Gaussian integral pairing with parameter-dependent polynomial coefficients:
both `Q₂` and `g(η)` contribute. -/
theorem wirtingerDeriv_integral_star_paramGaussian_right
    {m n : ℕ} {α β : ℕ → (ℂ × ℂ × ℂ) × (ℂ × ℂ × ℂ) → ℂ}
    {ξ η : ℂ × ℂ × ℂ} (hξ : 0 < ξ.1.re) (hη : 0 < η.1.re)
    (hα : ∀ i ∈ Finset.range (m + 1), DifferentiableAt ℂ (fun w ↦ α i (ξ, w)) η)
    (hβ : ∀ j ∈ Finset.range (n + 1), DifferentiableAt ℂ (fun w ↦ β j (ξ, w)) η)
    (v : ℂ × ℂ × ℂ) :
    TauCeti.wirtingerDeriv (fun w : ℂ × ℂ × ℂ ↦
      ∫ x : ℝ,
        star ((∑ i ∈ Finset.range (m + 1), α i (ξ, w) * (x : ℂ) ^ i) *
            paramGaussian ξ.1 ξ.2.1 ξ.2.2 x) *
          ((∑ j ∈ Finset.range (n + 1), β j (ξ, w) * (x : ℂ) ^ j) *
            paramGaussian w.1 w.2.1 w.2.2 x)) η v =
      ∑ s ∈ Finset.range (m + n + 1),
        ((∑ ij ∈ Finset.antidiagonal s with ij.1 ≤ m ∧ ij.2 ≤ n,
            star (α ij.1 (ξ, η)) * fderiv ℂ (fun w ↦ β ij.2 (ξ, w)) η v) *
          gaussianMoment s (star ξ.1 + η.1) (star ξ.2.1 + η.2.1) (star ξ.2.2 + η.2.2) +
          (∑ ij ∈ Finset.antidiagonal s with ij.1 ≤ m ∧ ij.2 ≤ n,
            star (α ij.1 (ξ, η)) * β ij.2 (ξ, η)) *
          (-gaussianMoment (s + 2) (star ξ.1 + η.1) (star ξ.2.1 + η.2.1)
              (star ξ.2.2 + η.2.2) * v.1 +
            gaussianMoment (s + 1) (star ξ.1 + η.1) (star ξ.2.1 + η.2.1)
              (star ξ.2.2 + η.2.2) * v.2.1 +
            gaussianMoment s (star ξ.1 + η.1) (star ξ.2.1 + η.2.1)
              (star ξ.2.2 + η.2.2) * v.2.2)) := by
  classical
  let h₁ : ℂ × ℂ × ℂ → MeasureTheory.Lp ℂ 2 (volume : Measure ℝ) := fun w ↦
    (memLp_sum_mul_paramGaussian (m + 1) (fun i ↦ α i (ξ, w)) hξ ξ.2.1 ξ.2.2).toLp _
  let h₂ : ℂ × ℂ × ℂ → MeasureTheory.Lp ℂ 2 (volume : Measure ℝ) := fun w ↦
    if hw : 0 < w.1.re then
      (memLp_sum_mul_paramGaussian (n + 1) (fun j ↦ β j (ξ, w)) hw w.2.1 w.2.2).toLp _
    else 0
  have hopen : IsOpen {w : ℂ × ℂ × ℂ | 0 < w.1.re} :=
    isOpen_lt continuous_const (Complex.continuous_re.comp continuous_fst)
  have hh₁ : ∀ w, 0 < ξ.1.re → (h₁ w : ℝ → ℂ) =ᵐ[volume] _ := fun w _ ↦ MemLp.coeFn_toLp _
  have hh₂ : ∀ w, 0 < w.1.re → (h₂ w : ℝ → ℂ) =ᵐ[volume] _ := fun w hw ↦ by
    simp only [h₂, hw, ↓reduceDIte]; exact MemLp.coeFn_toLp _
  rw [(eventuallyEq_inner_toLp_integral (Eventually.of_forall fun _ ↦ hξ) (hopen.mem_nhds hη)
    h₁ h₂ hh₁ hh₂ fun _ ↦ rfl).wirtingerDeriv_eq]
  have hres := wirtingerDeriv_inner_evalParamGaussianLp hα hβ (differentiableAt_const ξ)
    differentiableAt_id hξ hη (Eventually.of_forall fun w ↦ hh₁ w hξ)
    (eventually_of_mem (hopen.mem_nhds hη) hh₂) v
  have hf1 : fderiv ℂ id η v = v := by simp
  simpa only [hf1, id_eq] using hres

/-! ### 5. Positive and Negative Benchmark Witnesses -/

/-- Benchmark evaluation: `gaussianMoment 0 1 0 0 = √π`. -/
theorem gaussianMoment_zero_one_zero_zero :
    gaussianMoment 0 1 0 0 = (Real.sqrt Real.pi : ℂ) := by
  rw [gaussianMoment_zero (by norm_num : (0 : ℝ) < (1 : ℂ).re) 0 0]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_one, zero_div,
    add_zero, Complex.exp_zero, div_one, one_mul, Real.sqrt_eq_rpow]
  rw [Complex.ofReal_cpow Real.pi_pos.le]; norm_num

/-- Benchmark evaluation: `gaussianMoment 2 1 0 0 = √π / 2`. -/
theorem gaussianMoment_two_one_zero_zero :
    gaussianMoment 2 1 0 0 = (Real.sqrt Real.pi : ℂ) / 2 := by
  rw [gaussianMoment_eq_complexScaledHermite (by norm_num : (0 : ℝ) < (1 : ℂ).re) 0 0 2,
    gaussianMoment_zero_one_zero_zero, complexScaledHermite_two]
  norm_num [map_ofNat]; ring

/-- Negative benchmark witness: `paramGaussian 0 0 0` (the constant function `1`) is not
integrable on `ℝ`. -/
theorem not_integrable_paramGaussian_zero :
    ¬ Integrable (fun x : ℝ ↦ paramGaussian 0 0 0 x) := by
  rw [show (fun x : ℝ ↦ paramGaussian 0 0 0 x) = fun _ : ℝ ↦ (1 : ℂ) from
    funext fun x ↦ by simp [paramGaussian_def],
    integrable_const_iff, isFiniteMeasure_iff, Real.volume_univ]
  simp

/-- Sharpness characterization: `paramGaussian a κ γ` is integrable on `ℝ` if and only if
`0 < a.re`. -/
theorem integrable_paramGaussian_iff {a κ γ : ℂ} :
    Integrable (fun x : ℝ ↦ paramGaussian a κ γ x) ↔ 0 < a.re := by
  refine ⟨fun hint ↦ by_contra fun ha ↦ ?_, fun ha ↦ integrable_paramGaussian ha κ γ⟩
  have ha' : a.re ≤ 0 := le_of_not_gt ha
  have hcontra : ∀ (s : Set ℝ), MeasurableSet s → volume s = ⊤ →
      (∀ x ∈ s, 0 ≤ κ.re * x) → False := by
    intro s hs_meas hs_vol hκs
    have hs_int : IntegrableOn (fun _ : ℝ ↦ Real.exp γ.re) s := by
      refine hint.norm.integrableOn.mono' (by fun_prop) ?_
      filter_upwards [ae_restrict_mem hs_meas] with x hx
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, norm_paramGaussian]
      refine Real.exp_le_exp.mpr ?_
      nlinarith [mul_nonneg (neg_nonneg.mpr ha') (sq_nonneg x), hκs x hx]
    rw [integrableOn_const_iff] at hs_int
    exact hs_int.elim (fun h0 ↦ (Real.exp_pos _).ne' (eNorm_eq_zero.mp h0)) (·.ne hs_vol)
  by_cases hκ : 0 ≤ κ.re
  · exact hcontra (Set.Ici 0) measurableSet_Ici Real.volume_Ici fun x hx ↦ mul_nonneg hκ hx
  · exact hcontra (Set.Iic 0) measurableSet_Iic Real.volume_Iic
      fun x hx ↦ mul_nonneg_of_nonpos_of_nonpos (le_of_not_ge hκ) hx

end Complex
