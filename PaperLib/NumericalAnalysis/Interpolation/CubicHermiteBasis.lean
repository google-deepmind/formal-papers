module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Canonical Cubic Hermite Basis, Two-Point Interpolation, and Sharp $O(h^4)$ Error Bounds

Canonical cubic Hermite basis functions $(H_{00}, H_{10}, H_{01}, H_{11})$ and their analytic first
derivatives on $[0, 1]$, endpoint Kronecker identities, reflection symmetries, partition of unity
and first-moment identity, sharp $[0, 1]$ value and derivative magnitude bounds, vector-valued
two-point cubic Hermite interpolation on $[t_0, t_0 + h]$ and scalar interval interpolation on
$[a, b]$, exact reproduction of polynomials of degree at most $3$, the sharp $O(h^4)$ four-fold
Rolle remainder identity and `1 / 384` error bounds (Atkinson 1974) in both scalar and real normed
spaces, perturbation stability, and a quartic sharpness witness.

## Main declarations

* `NumericalAnalysis.hermiteH00`, `NumericalAnalysis.hermiteH10`,
  `NumericalAnalysis.hermiteH01`, `NumericalAnalysis.hermiteH11`,
  `NumericalAnalysis.hermiteH00Deriv`, `NumericalAnalysis.hermiteH10Deriv`,
  `NumericalAnalysis.hermiteH01Deriv`, `NumericalAnalysis.hermiteH11Deriv`: canonical cubic Hermite
  basis functions and explicit first-derivative profiles on `[0, 1]`, with endpoint Kronecker
  identities, `hermiteH00_add_hermiteH01`, `hermiteH01_add_hermiteH10_add_hermiteH11`, reflection
  symmetries `hermiteH00_one_sub`..`hermiteH11_one_sub`, and sharp `[0, 1]` value and derivative
  bounds (`hermiteH10_le`, `abs_hermiteH10_le`, `neg_le_hermiteH11`, `abs_hermiteH11_le`,
  `abs_hermiteH10_add_abs_hermiteH11_eq`, `abs_hermiteH10_add_abs_hermiteH11_le`,
  `abs_deriv_hermiteH00_le`, `abs_deriv_hermiteH01_le`,
  `abs_deriv_hermiteH10_add_abs_deriv_hermiteH11_le`).
* `NumericalAnalysis.cubicHermite`, `NumericalAnalysis.cubicHermiteIntervalInterp`: vector-valued
  cubic Hermite interpolant on `[t₀, t₀ + h]` in any real vector space and scalar two-point
  interpolant on `[a, b]`, with `cubicHermite_left`, `cubicHermite_right`,
  `hasDerivAt_cubicHermite`, `hasDerivAt_cubicHermite_left`, `hasDerivAt_cubicHermite_right`,
  `contDiff_cubicHermite`, `cubicHermite_eval_poly`, `cubicHermiteIntervalInterp_eq_cubicHermite`,
  and `cubicHermiteIntervalInterp_reproduces_cubic`.
* `NumericalAnalysis.exists_sub_cubicHermite_eq_iteratedDerivWithin`,
  `NumericalAnalysis.abs_sub_cubicHermite_le`, `NumericalAnalysis.norm_sub_cubicHermite_le`:
  four-fold Rolle remainder and sharp `M₄ / 384 * h ^ 4` scalar and normed-space error bounds.
* `NumericalAnalysis.norm_cubicHermite_sub_le`, `NumericalAnalysis.norm_cubicHermite_sub_le_max`,
  `NumericalAnalysis.cubicHermite_quartic_sharpness`: perturbation stability and quartic sharpness.

## References

* Wenqiang Yang, Wenyuan Wu, Robert M. Corless, *Optimal Solution of Linear Ordinary
  Differential Equations by Conjugate Gradient Method*, arXiv:1805.01085 (2018) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open scoped Polynomial

namespace NumericalAnalysis

/-! ### 1. Canonical cubic Hermite basis functions and derivatives on `[0, 1]` -/

/-- First value basis function $H_{00}(\tau) = 2\tau^3 - 3\tau^2 + 1$ on $[0, 1]$. -/
def hermiteH00 (τ : ℝ) : ℝ := 2 * τ ^ 3 - 3 * τ ^ 2 + 1

/-- Function-level unfolding of `hermiteH00`. -/
theorem hermiteH00_def : hermiteH00 = fun τ ↦ 2 * τ ^ 3 - 3 * τ ^ 2 + 1 := rfl

/-- Pointwise evaluation of `hermiteH00`. -/
@[simp, grind =] theorem hermiteH00_apply (τ : ℝ) : hermiteH00 τ = 2 * τ ^ 3 - 3 * τ ^ 2 + 1 := rfl

/-- First derivative basis function $H_{10}(\tau) = \tau^3 - 2\tau^2 + \tau$ on $[0, 1]$. -/
def hermiteH10 (τ : ℝ) : ℝ := τ ^ 3 - 2 * τ ^ 2 + τ

/-- Function-level unfolding of `hermiteH10`. -/
theorem hermiteH10_def : hermiteH10 = fun τ ↦ τ ^ 3 - 2 * τ ^ 2 + τ := rfl

/-- Pointwise evaluation of `hermiteH10`. -/
@[simp, grind =] theorem hermiteH10_apply (τ : ℝ) : hermiteH10 τ = τ ^ 3 - 2 * τ ^ 2 + τ := rfl

/-- Second value basis function $H_{01}(\tau) = -2\tau^3 + 3\tau^2$ on $[0, 1]$. -/
def hermiteH01 (τ : ℝ) : ℝ := -2 * τ ^ 3 + 3 * τ ^ 2

/-- Function-level unfolding of `hermiteH01`. -/
theorem hermiteH01_def : hermiteH01 = fun τ ↦ -2 * τ ^ 3 + 3 * τ ^ 2 := rfl

/-- Pointwise evaluation of `hermiteH01`. -/
@[simp, grind =] theorem hermiteH01_apply (τ : ℝ) : hermiteH01 τ = -2 * τ ^ 3 + 3 * τ ^ 2 := rfl

/-- Second derivative basis function $H_{11}(\tau) = \tau^3 - \tau^2$ on $[0, 1]$. -/
def hermiteH11 (τ : ℝ) : ℝ := τ ^ 3 - τ ^ 2

/-- Function-level unfolding of `hermiteH11`. -/
theorem hermiteH11_def : hermiteH11 = fun τ ↦ τ ^ 3 - τ ^ 2 := rfl

/-- Pointwise evaluation of `hermiteH11`. -/
@[simp, grind =] theorem hermiteH11_apply (τ : ℝ) : hermiteH11 τ = τ ^ 3 - τ ^ 2 := rfl

/-- Analytic first derivative $H_{00}'(\tau) = 6\tau^2 - 6\tau$ of `hermiteH00`. -/
def hermiteH00Deriv (τ : ℝ) : ℝ := 6 * τ ^ 2 - 6 * τ

/-- Function-level unfolding of `hermiteH00Deriv`. -/
theorem hermiteH00Deriv_def : hermiteH00Deriv = fun τ ↦ 6 * τ ^ 2 - 6 * τ := rfl

/-- Pointwise evaluation of `hermiteH00Deriv`. -/
@[simp, grind =] theorem hermiteH00Deriv_apply (τ : ℝ) :
    hermiteH00Deriv τ = 6 * τ ^ 2 - 6 * τ := rfl

/-- Analytic first derivative $H_{10}'(\tau) = 3\tau^2 - 4\tau + 1$ of `hermiteH10`. -/
def hermiteH10Deriv (τ : ℝ) : ℝ := 3 * τ ^ 2 - 4 * τ + 1

/-- Function-level unfolding of `hermiteH10Deriv`. -/
theorem hermiteH10Deriv_def : hermiteH10Deriv = fun τ ↦ 3 * τ ^ 2 - 4 * τ + 1 := rfl

/-- Pointwise evaluation of `hermiteH10Deriv`. -/
@[simp, grind =] theorem hermiteH10Deriv_apply (τ : ℝ) :
    hermiteH10Deriv τ = 3 * τ ^ 2 - 4 * τ + 1 := rfl

/-- Analytic first derivative $H_{01}'(\tau) = -6\tau^2 + 6\tau$ of `hermiteH01`. -/
def hermiteH01Deriv (τ : ℝ) : ℝ := -6 * τ ^ 2 + 6 * τ

/-- Function-level unfolding of `hermiteH01Deriv`. -/
theorem hermiteH01Deriv_def : hermiteH01Deriv = fun τ ↦ -6 * τ ^ 2 + 6 * τ := rfl

/-- Pointwise evaluation of `hermiteH01Deriv`. -/
@[simp, grind =] theorem hermiteH01Deriv_apply (τ : ℝ) :
    hermiteH01Deriv τ = -6 * τ ^ 2 + 6 * τ := rfl

/-- Analytic first derivative $H_{11}'(\tau) = 3\tau^2 - 2\tau$ of `hermiteH11`. -/
def hermiteH11Deriv (τ : ℝ) : ℝ := 3 * τ ^ 2 - 2 * τ

/-- Function-level unfolding of `hermiteH11Deriv`. -/
theorem hermiteH11Deriv_def : hermiteH11Deriv = fun τ ↦ 3 * τ ^ 2 - 2 * τ := rfl

/-- Pointwise evaluation of `hermiteH11Deriv`. -/
@[simp, grind =] theorem hermiteH11Deriv_apply (τ : ℝ) :
    hermiteH11Deriv τ = 3 * τ ^ 2 - 2 * τ := rfl

/-- Value of `hermiteH00` at `0`. -/
theorem hermiteH00_zero : hermiteH00 0 = 1 := by norm_num

/-- Value of `hermiteH00` at `1`. -/
theorem hermiteH00_one : hermiteH00 1 = 0 := by norm_num

/-- Value of `hermiteH10` at `0`. -/
theorem hermiteH10_zero : hermiteH10 0 = 0 := by norm_num

/-- Value of `hermiteH10` at `1`. -/
theorem hermiteH10_one : hermiteH10 1 = 0 := by norm_num

/-- Value of `hermiteH01` at `0`. -/
theorem hermiteH01_zero : hermiteH01 0 = 0 := by norm_num

/-- Value of `hermiteH01` at `1`. -/
theorem hermiteH01_one : hermiteH01 1 = 1 := by norm_num

/-- Value of `hermiteH11` at `0`. -/
theorem hermiteH11_zero : hermiteH11 0 = 0 := by norm_num

/-- Value of `hermiteH11` at `1`. -/
theorem hermiteH11_one : hermiteH11 1 = 0 := by norm_num

/-- Value of `hermiteH00Deriv` at `0`. -/
theorem hermiteH00Deriv_zero : hermiteH00Deriv 0 = 0 := by norm_num

/-- Value of `hermiteH00Deriv` at `1`. -/
theorem hermiteH00Deriv_one : hermiteH00Deriv 1 = 0 := by norm_num

/-- Value of `hermiteH10Deriv` at `0`. -/
theorem hermiteH10Deriv_zero : hermiteH10Deriv 0 = 1 := by norm_num

/-- Value of `hermiteH10Deriv` at `1`. -/
theorem hermiteH10Deriv_one : hermiteH10Deriv 1 = 0 := by norm_num

/-- Value of `hermiteH01Deriv` at `0`. -/
theorem hermiteH01Deriv_zero : hermiteH01Deriv 0 = 0 := by norm_num

/-- Value of `hermiteH01Deriv` at `1`. -/
theorem hermiteH01Deriv_one : hermiteH01Deriv 1 = 0 := by norm_num

/-- Value of `hermiteH11Deriv` at `0`. -/
theorem hermiteH11Deriv_zero : hermiteH11Deriv 0 = 0 := by norm_num

/-- Value of `hermiteH11Deriv` at `1`. -/
theorem hermiteH11Deriv_one : hermiteH11Deriv 1 = 1 := by norm_num

/-- Exact derivative $H_{00}'(\tau) = 6\tau^2 - 6\tau$. -/
theorem hasDerivAt_hermiteH00 (τ : ℝ) : HasDerivAt hermiteH00 (6 * τ ^ 2 - 6 * τ) τ := by
  rw [hermiteH00_def]
  exact (((hasDerivAt_pow 3 τ).const_mul (2 : ℝ)).sub
    ((hasDerivAt_pow 2 τ).const_mul (3 : ℝ)) |>.add
    (hasDerivAt_const τ (1 : ℝ))).congr_deriv (by push_cast; ring)

/-- Derivative formula `deriv hermiteH00 τ = 6 * τ ^ 2 - 6 * τ`. -/
theorem deriv_hermiteH00 (τ : ℝ) : deriv hermiteH00 τ = 6 * τ ^ 2 - 6 * τ :=
  (hasDerivAt_hermiteH00 τ).deriv

/-- Endpoint derivative `deriv hermiteH00 0 = 0`. -/
@[simp] theorem deriv_hermiteH00_zero : deriv hermiteH00 0 = 0 := by rw [deriv_hermiteH00]; norm_num

/-- Endpoint derivative `deriv hermiteH00 1 = 0`. -/
@[simp] theorem deriv_hermiteH00_one : deriv hermiteH00 1 = 0 := by rw [deriv_hermiteH00]; norm_num

/-- Exact derivative $H_{10}'(\tau) = 3\tau^2 - 4\tau + 1$. -/
theorem hasDerivAt_hermiteH10 (τ : ℝ) : HasDerivAt hermiteH10 (3 * τ ^ 2 - 4 * τ + 1) τ := by
  rw [hermiteH10_def]
  exact (((hasDerivAt_pow 3 τ).sub ((hasDerivAt_pow 2 τ).const_mul (2 : ℝ))).add
    (hasDerivAt_id' τ)).congr_deriv (by push_cast; ring)

/-- Derivative formula `deriv hermiteH10 τ = 3 * τ ^ 2 - 4 * τ + 1`. -/
theorem deriv_hermiteH10 (τ : ℝ) : deriv hermiteH10 τ = 3 * τ ^ 2 - 4 * τ + 1 :=
  (hasDerivAt_hermiteH10 τ).deriv

/-- Endpoint derivative `deriv hermiteH10 0 = 1`. -/
@[simp] theorem deriv_hermiteH10_zero : deriv hermiteH10 0 = 1 := by rw [deriv_hermiteH10]; norm_num

/-- Endpoint derivative `deriv hermiteH10 1 = 0`. -/
@[simp] theorem deriv_hermiteH10_one : deriv hermiteH10 1 = 0 := by rw [deriv_hermiteH10]; norm_num

/-- Exact derivative $H_{01}'(\tau) = -6\tau^2 + 6\tau$. -/
theorem hasDerivAt_hermiteH01 (τ : ℝ) : HasDerivAt hermiteH01 (-6 * τ ^ 2 + 6 * τ) τ := by
  rw [hermiteH01_def]
  exact (((hasDerivAt_pow 3 τ).const_mul (-2 : ℝ)).add
    ((hasDerivAt_pow 2 τ).const_mul (3 : ℝ))).congr_deriv (by push_cast; ring)

/-- Derivative formula `deriv hermiteH01 τ = -6 * τ ^ 2 + 6 * τ`. -/
theorem deriv_hermiteH01 (τ : ℝ) : deriv hermiteH01 τ = -6 * τ ^ 2 + 6 * τ :=
  (hasDerivAt_hermiteH01 τ).deriv

/-- Endpoint derivative `deriv hermiteH01 0 = 0`. -/
@[simp] theorem deriv_hermiteH01_zero : deriv hermiteH01 0 = 0 := by rw [deriv_hermiteH01]; norm_num

/-- Endpoint derivative `deriv hermiteH01 1 = 0`. -/
@[simp] theorem deriv_hermiteH01_one : deriv hermiteH01 1 = 0 := by rw [deriv_hermiteH01]; norm_num

/-- Exact derivative $H_{11}'(\tau) = 3\tau^2 - 2\tau$. -/
theorem hasDerivAt_hermiteH11 (τ : ℝ) : HasDerivAt hermiteH11 (3 * τ ^ 2 - 2 * τ) τ := by
  rw [hermiteH11_def]
  exact ((hasDerivAt_pow 3 τ).sub (hasDerivAt_pow 2 τ)).congr_deriv (by push_cast; ring)

/-- Derivative formula `deriv hermiteH11 τ = 3 * τ ^ 2 - 2 * τ`. -/
theorem deriv_hermiteH11 (τ : ℝ) : deriv hermiteH11 τ = 3 * τ ^ 2 - 2 * τ :=
  (hasDerivAt_hermiteH11 τ).deriv

/-- Endpoint derivative `deriv hermiteH11 0 = 0`. -/
@[simp] theorem deriv_hermiteH11_zero : deriv hermiteH11 0 = 0 := by rw [deriv_hermiteH11]; norm_num

/-- Endpoint derivative `deriv hermiteH11 1 = 1`. -/
@[simp] theorem deriv_hermiteH11_one : deriv hermiteH11 1 = 1 := by rw [deriv_hermiteH11]; norm_num

/-- Smoothness of `hermiteH00` of arbitrary order `n`. -/
@[fun_prop] theorem contDiff_hermiteH00 (n : WithTop ℕ∞) : ContDiff ℝ n hermiteH00 := by
  rw [hermiteH00_def]; fun_prop

/-- Smoothness of `hermiteH10` of arbitrary order `n`. -/
@[fun_prop] theorem contDiff_hermiteH10 (n : WithTop ℕ∞) : ContDiff ℝ n hermiteH10 := by
  rw [hermiteH10_def]; fun_prop

/-- Smoothness of `hermiteH01` of arbitrary order `n`. -/
@[fun_prop] theorem contDiff_hermiteH01 (n : WithTop ℕ∞) : ContDiff ℝ n hermiteH01 := by
  rw [hermiteH01_def]; fun_prop

/-- Smoothness of `hermiteH11` of arbitrary order `n`. -/
@[fun_prop] theorem contDiff_hermiteH11 (n : WithTop ℕ∞) : ContDiff ℝ n hermiteH11 := by
  rw [hermiteH11_def]; fun_prop

/-- Smoothness of `hermiteH00Deriv` of arbitrary order `n`. -/
@[fun_prop] theorem contDiff_hermiteH00Deriv (n : WithTop ℕ∞) : ContDiff ℝ n hermiteH00Deriv := by
  rw [hermiteH00Deriv_def]; fun_prop

/-- Smoothness of `hermiteH10Deriv` of arbitrary order `n`. -/
@[fun_prop] theorem contDiff_hermiteH10Deriv (n : WithTop ℕ∞) : ContDiff ℝ n hermiteH10Deriv := by
  rw [hermiteH10Deriv_def]; fun_prop

/-- Smoothness of `hermiteH01Deriv` of arbitrary order `n`. -/
@[fun_prop] theorem contDiff_hermiteH01Deriv (n : WithTop ℕ∞) : ContDiff ℝ n hermiteH01Deriv := by
  rw [hermiteH01Deriv_def]; fun_prop

/-- Smoothness of `hermiteH11Deriv` of arbitrary order `n`. -/
@[fun_prop] theorem contDiff_hermiteH11Deriv (n : WithTop ℕ∞) : ContDiff ℝ n hermiteH11Deriv := by
  rw [hermiteH11Deriv_def]; fun_prop

/-- Partition of unity for the value cubic Hermite basis functions:
$H_{00}(\tau) + H_{01}(\tau) = 1$. -/
theorem hermiteH00_add_hermiteH01 (τ : ℝ) : hermiteH00 τ + hermiteH01 τ = 1 := by
  simp only [hermiteH00_apply, hermiteH01_apply]; ring

/-- First-moment reproduction identity $H_{01}(\tau) + H_{10}(\tau) + H_{11}(\tau) = \tau$. -/
theorem hermiteH01_add_hermiteH10_add_hermiteH11 (τ : ℝ) :
    hermiteH01 τ + hermiteH10 τ + hermiteH11 τ = τ := by
  simp only [hermiteH01_apply, hermiteH10_apply, hermiteH11_apply]; ring

/-- Reflection symmetry $H_{00}(1 - \tau) = H_{01}(\tau)$ of the value basis functions. -/
theorem hermiteH00_one_sub (τ : ℝ) : hermiteH00 (1 - τ) = hermiteH01 τ := by
  simp only [hermiteH00_apply, hermiteH01_apply]; ring

/-- Reflection symmetry $H_{01}(1 - \tau) = H_{00}(\tau)$ of the value basis functions. -/
theorem hermiteH01_one_sub (τ : ℝ) : hermiteH01 (1 - τ) = hermiteH00 τ := by
  simp only [hermiteH01_apply, hermiteH00_apply]; ring

/-- Reflection antisymmetry $H_{10}(1 - \tau) = -H_{11}(\tau)$ of the slope basis functions. -/
theorem hermiteH10_one_sub (τ : ℝ) : hermiteH10 (1 - τ) = -hermiteH11 τ := by
  simp only [hermiteH10_apply, hermiteH11_apply]; ring

/-- Reflection antisymmetry $H_{11}(1 - \tau) = -H_{10}(\tau)$ of the slope basis functions. -/
theorem hermiteH11_one_sub (τ : ℝ) : hermiteH11 (1 - τ) = -hermiteH10 τ := by
  simp only [hermiteH11_apply, hermiteH10_apply]; ring

/-! #### Sharp value and derivative bounds on `[0, 1]` -/

/-- Nonnegativity of $H_{00}(\tau) = (1 - \tau)^2 (1 + 2\tau)$ on $[0, 1]$. -/
theorem hermiteH00_nonneg {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ hermiteH00 τ := by
  rw [hermiteH00_apply, show 2 * τ ^ 3 - 3 * τ ^ 2 + 1 = (1 - τ) ^ 2 * (1 + 2 * τ) by ring]
  exact mul_nonneg (sq_nonneg _) (by linarith [hτ.1])

/-- Nonnegativity of $H_{01}(\tau) = \tau^2 (3 - 2\tau)$ on $[0, 1]$. -/
theorem hermiteH01_nonneg {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ hermiteH01 τ := by
  rw [hermiteH01_apply, show -2 * τ ^ 3 + 3 * τ ^ 2 = τ ^ 2 * (3 - 2 * τ) by ring]
  exact mul_nonneg (sq_nonneg _) (by linarith [hτ.2])

/-- Upper bound $H_{00}(\tau) \le 1$ on $[0, 1]$ (sharp at $\tau = 0$). -/
theorem hermiteH00_le_one {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) : hermiteH00 τ ≤ 1 := by
  linarith [hermiteH01_nonneg hτ, hermiteH00_add_hermiteH01 τ]

/-- Upper bound $H_{01}(\tau) \le 1$ on $[0, 1]$ (sharp at $\tau = 1$). -/
theorem hermiteH01_le_one {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) : hermiteH01 τ ≤ 1 := by
  linarith [hermiteH00_nonneg hτ, hermiteH00_add_hermiteH01 τ]

/-- Nonnegativity of $H_{10}(\tau) = \tau (1 - \tau)^2$ on $[0, 1]$. -/
theorem hermiteH10_nonneg {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ hermiteH10 τ := by
  rw [hermiteH10_apply, show τ ^ 3 - 2 * τ ^ 2 + τ = τ * (1 - τ) ^ 2 by ring]
  exact mul_nonneg hτ.1 (sq_nonneg _)

/-- Sharp upper bound $H_{10}(\tau) \le 4/27$ on $[0, 1]$ (attained at $\tau = 1/3$). -/
theorem hermiteH10_le {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) : hermiteH10 τ ≤ 4 / 27 := by
  have hnn : 0 ≤ (4 - 3 * τ) * (3 * τ - 1) ^ 2 / 27 :=
    div_nonneg (mul_nonneg (by linarith [hτ.2]) (sq_nonneg _)) (by norm_num)
  linarith [hermiteH10_apply τ,
    show (4 : ℝ) / 27 - (τ ^ 3 - 2 * τ ^ 2 + τ) = (4 - 3 * τ) * (3 * τ - 1) ^ 2 / 27 by ring]

/-- Sharp magnitude bound $|H_{10}(\tau)| \le 4/27$ on $[0, 1]$. -/
theorem abs_hermiteH10_le {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) : |hermiteH10 τ| ≤ 4 / 27 := by
  rw [abs_of_nonneg (hermiteH10_nonneg hτ)]; exact hermiteH10_le hτ

/-- Nonpositivity of $H_{11}(\tau) = -\tau^2 (1 - \tau)$ on $[0, 1]$. -/
theorem hermiteH11_nonpos {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) : hermiteH11 τ ≤ 0 := by
  have hnn : 0 ≤ τ ^ 2 * (1 - τ) := mul_nonneg (sq_nonneg _) (by linarith [hτ.2])
  linarith [hermiteH11_apply τ, show -(τ ^ 3 - τ ^ 2) = τ ^ 2 * (1 - τ) by ring]

/-- Sharp lower bound $-4/27 \le H_{11}(\tau)$ on $[0, 1]$ (attained at $\tau = 2/3$). -/
theorem neg_le_hermiteH11 {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) : -(4 / 27 : ℝ) ≤ hermiteH11 τ := by
  have hnn : 0 ≤ (3 * τ + 1) * (3 * τ - 2) ^ 2 / 27 :=
    div_nonneg (mul_nonneg (by linarith [hτ.1]) (sq_nonneg _)) (by norm_num)
  linarith [hermiteH11_apply τ,
    show (τ ^ 3 - τ ^ 2) + 4 / 27 = (3 * τ + 1) * (3 * τ - 2) ^ 2 / 27 by ring]

/-- Sharp magnitude bound $|H_{11}(\tau)| \le 4/27$ on $[0, 1]$. -/
theorem abs_hermiteH11_le {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) : |hermiteH11 τ| ≤ 4 / 27 := by
  rw [abs_of_nonpos (hermiteH11_nonpos hτ)]; linarith [neg_le_hermiteH11 hτ]

/-- Exact slope-basis $\ell^1$ identity $|H_{10}(\tau)| + |H_{11}(\tau)| = \tau(1 - \tau)$
on $[0, 1]$. -/
theorem abs_hermiteH10_add_abs_hermiteH11_eq {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    |hermiteH10 τ| + |hermiteH11 τ| = τ * (1 - τ) := by
  rw [abs_of_nonneg (hermiteH10_nonneg hτ), abs_of_nonpos (hermiteH11_nonpos hτ),
    hermiteH10_apply, hermiteH11_apply]
  ring

/-- Sharp combined slope-basis bound $|H_{10}(\tau)| + |H_{11}(\tau)| \le 1 / 4$ on $[0, 1]$
(attained at $\tau = 1/2$). -/
theorem abs_hermiteH10_add_abs_hermiteH11_le {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    |hermiteH10 τ| + |hermiteH11 τ| ≤ 1 / 4 := by
  rw [abs_hermiteH10_add_abs_hermiteH11_eq hτ]
  nlinarith [sq_nonneg (τ - 1 / 2)]

/-- Derivative magnitude bound $|H_{00}'(\tau)| \le 3 / 2$ on $\tau \in [0, 1]$. -/
theorem abs_deriv_hermiteH00_le {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    |deriv hermiteH00 τ| ≤ 3 / 2 := by
  rw [deriv_hermiteH00, show 6 * τ ^ 2 - 6 * τ = -(6 * τ * (1 - τ)) by ring, abs_neg,
    abs_of_nonneg (mul_nonneg (by linarith [hτ.1]) (sub_nonneg.mpr hτ.2))]
  nlinarith [sq_nonneg (τ - 1 / 2)]

/-- Derivative magnitude bound $|H_{01}'(\tau)| \le 3 / 2$ on $\tau \in [0, 1]$. -/
theorem abs_deriv_hermiteH01_le {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    |deriv hermiteH01 τ| ≤ 3 / 2 := by
  rw [deriv_hermiteH01, show -6 * τ ^ 2 + 6 * τ = 6 * τ * (1 - τ) by ring,
    abs_of_nonneg (mul_nonneg (by linarith [hτ.1]) (sub_nonneg.mpr hτ.2))]
  nlinarith [sq_nonneg (τ - 1 / 2)]

/-- Combined slope-derivative $\ell^1$ bound $|H_{10}'(\tau)| + |H_{11}'(\tau)| \le 1$ on
$\tau \in [0, 1]$. -/
theorem abs_deriv_hermiteH10_add_abs_deriv_hermiteH11_le {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    |deriv hermiteH10 τ| + |deriv hermiteH11 τ| ≤ 1 := by
  rw [deriv_hermiteH10, deriv_hermiteH11]
  rcases le_or_gt τ (1 / 3) with hs1 | hs1
  · have h10 : 0 ≤ 3 * τ ^ 2 - 4 * τ + 1 := by
      rw [show 3 * τ ^ 2 - 4 * τ + 1 = (1 - τ) * (1 - 3 * τ) by ring]
      exact mul_nonneg (by linarith [hτ.2]) (by linarith)
    have h11 : 3 * τ ^ 2 - 2 * τ ≤ 0 := by
      rw [show 3 * τ ^ 2 - 2 * τ = τ * (3 * τ - 2) by ring]
      exact mul_nonpos_of_nonneg_of_nonpos hτ.1 (by linarith)
    rw [abs_of_nonneg h10, abs_of_nonpos h11]; linarith [hτ.1]
  · rcases le_or_gt τ (2 / 3) with hs2 | hs2
    · have h10 : 3 * τ ^ 2 - 4 * τ + 1 ≤ 0 := by
        rw [show 3 * τ ^ 2 - 4 * τ + 1 = (1 - τ) * (1 - 3 * τ) by ring]
        exact mul_nonpos_of_nonneg_of_nonpos (by linarith [hτ.2]) (by linarith)
      have h11 : 3 * τ ^ 2 - 2 * τ ≤ 0 := by
        rw [show 3 * τ ^ 2 - 2 * τ = τ * (3 * τ - 2) by ring]
        exact mul_nonpos_of_nonneg_of_nonpos hτ.1 (by linarith)
      rw [abs_of_nonpos h10, abs_of_nonpos h11]; nlinarith [sq_nonneg (τ - 1 / 2)]
    · have h10 : 3 * τ ^ 2 - 4 * τ + 1 ≤ 0 := by
        rw [show 3 * τ ^ 2 - 4 * τ + 1 = (1 - τ) * (1 - 3 * τ) by ring]
        exact mul_nonpos_of_nonneg_of_nonpos (by linarith [hτ.2]) (by linarith)
      have h11 : 0 ≤ 3 * τ ^ 2 - 2 * τ := by
        rw [show 3 * τ ^ 2 - 2 * τ = τ * (3 * τ - 2) by ring]
        exact mul_nonneg hτ.1 (by linarith)
      rw [abs_of_nonpos h10, abs_of_nonneg h11]; linarith [hτ.2]

/-! ### 2. Vector-valued cubic Hermite interpolant on `[t₀, t₀ + h]` -/

section VectorInterp

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Vector-valued cubic Hermite interpolant on $[t_0, t_0 + h]$ matching endpoint values
`x₀, x₁ : E` and endpoint derivatives `v₀, v₁ : E`, parametrized by $\tau = (t - t_0) / h$:
$$H(t) = H_{00}(\tau) x_0 + h H_{10}(\tau) v_0 + H_{01}(\tau) x_1 + h H_{11}(\tau) v_1.$$ -/
noncomputable def cubicHermite (t₀ h : ℝ) (x₀ v₀ x₁ v₁ : E) (t : ℝ) : E :=
  let τ := (t - t₀) / h
  hermiteH00 τ • x₀ + (h * hermiteH10 τ) • v₀ + hermiteH01 τ • x₁ + (h * hermiteH11 τ) • v₁

/-- Function-level unfolding of `cubicHermite`. -/
theorem cubicHermite_def (t₀ h : ℝ) (x₀ v₀ x₁ v₁ : E) :
    cubicHermite t₀ h x₀ v₀ x₁ v₁ = fun t ↦
      let τ := (t - t₀) / h
      hermiteH00 τ • x₀ + (h * hermiteH10 τ) • v₀ +
        hermiteH01 τ • x₁ + (h * hermiteH11 τ) • v₁ := rfl

/-- Pointwise evaluation of `cubicHermite`. -/
@[simp, grind =]
theorem cubicHermite_apply (t₀ h : ℝ) (x₀ v₀ x₁ v₁ : E) (t : ℝ) :
    cubicHermite t₀ h x₀ v₀ x₁ v₁ t =
      hermiteH00 ((t - t₀) / h) • x₀ + (h * hermiteH10 ((t - t₀) / h)) • v₀ +
        hermiteH01 ((t - t₀) / h) • x₁ + (h * hermiteH11 ((t - t₀) / h)) • v₁ := rfl

/-- Left endpoint value interpolation: `cubicHermite t₀ h x₀ v₀ x₁ v₁ t₀ = x₀`. -/
theorem cubicHermite_left (t₀ h : ℝ) (x₀ v₀ x₁ v₁ : E) :
    cubicHermite t₀ h x₀ v₀ x₁ v₁ t₀ = x₀ := by
  rw [cubicHermite_apply, sub_self, zero_div, hermiteH00_zero, hermiteH10_zero,
    hermiteH01_zero, hermiteH11_zero]; simp

/-- Right endpoint value interpolation: `cubicHermite t₀ h x₀ v₀ x₁ v₁ (t₀ + h) = x₁`
for `h ≠ 0`. -/
theorem cubicHermite_right {t₀ h : ℝ} (hh : h ≠ 0) (x₀ v₀ x₁ v₁ : E) :
    cubicHermite t₀ h x₀ v₀ x₁ v₁ (t₀ + h) = x₁ := by
  rw [cubicHermite_apply, add_sub_cancel_left, div_self hh, hermiteH00_one, hermiteH10_one,
    hermiteH01_one, hermiteH11_one]; simp

/-- Linearity of `cubicHermite` in its endpoint value and derivative arguments. -/
theorem cubicHermite_sub (t₀ h : ℝ) (x₀ v₀ x₁ v₁ x₀' v₀' x₁' v₁' : E) (t : ℝ) :
    cubicHermite t₀ h x₀ v₀ x₁ v₁ t - cubicHermite t₀ h x₀' v₀' x₁' v₁' t =
      cubicHermite t₀ h (x₀ - x₀') (v₀ - v₀') (x₁ - x₁') (v₁ - v₁') t := by
  simp only [cubicHermite_apply, smul_sub]; abel

/-- Constant vector reproduction: `cubicHermite t₀ h c 0 c 0 t = c`. -/
theorem cubicHermite_const (t₀ h : ℝ) (c : E) (t : ℝ) :
    cubicHermite t₀ h c 0 c 0 t = c := by
  simp only [cubicHermite_apply, smul_zero, add_zero]
  rw [← add_smul, hermiteH00_add_hermiteH01, one_smul]

end VectorInterp

section NormedInterp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Explicit derivative of `cubicHermite` at any point `t : ℝ` when `h ≠ 0`. -/
theorem hasDerivAt_cubicHermite {t₀ h : ℝ} (hh : h ≠ 0) (x₀ v₀ x₁ v₁ : E) (t : ℝ) :
    HasDerivAt (cubicHermite t₀ h x₀ v₀ x₁ v₁)
      (((6 * ((t - t₀) / h) ^ 2 - 6 * ((t - t₀) / h)) / h) • x₀ +
        (3 * ((t - t₀) / h) ^ 2 - 4 * ((t - t₀) / h) + 1) • v₀ +
        ((-6 * ((t - t₀) / h) ^ 2 + 6 * ((t - t₀) / h)) / h) • x₁ +
        (3 * ((t - t₀) / h) ^ 2 - 2 * ((t - t₀) / h)) • v₁) t := by
  set τ := (t - t₀) / h
  have hτ : HasDerivAt (fun s : ℝ ↦ (s - t₀) / h) (1 / h) t :=
    ((hasDerivAt_id' t).sub_const t₀).div_const h
  have hd00 : HasDerivAt (fun s : ℝ ↦ hermiteH00 ((s - t₀) / h) • x₀)
      (((6 * τ ^ 2 - 6 * τ) / h) • x₀) t :=
    (((hasDerivAt_hermiteH00 τ).comp t hτ).smul_const x₀).congr_deriv
      (congrArg (· • x₀) (by ring))
  have hd10 : HasDerivAt (fun s : ℝ ↦ (h * hermiteH10 ((s - t₀) / h)) • v₀)
      ((3 * τ ^ 2 - 4 * τ + 1) • v₀) t :=
    ((((hasDerivAt_hermiteH10 τ).comp t hτ).const_mul h).smul_const v₀).congr_deriv
      (congrArg (· • v₀) (by field_simp [hh]))
  have hd01 : HasDerivAt (fun s : ℝ ↦ hermiteH01 ((s - t₀) / h) • x₁)
      (((-6 * τ ^ 2 + 6 * τ) / h) • x₁) t :=
    (((hasDerivAt_hermiteH01 τ).comp t hτ).smul_const x₁).congr_deriv
      (congrArg (· • x₁) (by ring))
  have hd11 : HasDerivAt (fun s : ℝ ↦ (h * hermiteH11 ((s - t₀) / h)) • v₁)
      ((3 * τ ^ 2 - 2 * τ) • v₁) t :=
    ((((hasDerivAt_hermiteH11 τ).comp t hτ).const_mul h).smul_const v₁).congr_deriv
      (congrArg (· • v₁) (by field_simp [hh]))
  rw [cubicHermite_def]
  exact ((hd00.add hd10).add hd01).add hd11

/-- Left endpoint derivative interpolation: `HasDerivAt (cubicHermite t₀ h x₀ v₀ x₁ v₁) v₀ t₀`
for `h ≠ 0`. -/
theorem hasDerivAt_cubicHermite_left {t₀ h : ℝ} (hh : h ≠ 0) (x₀ v₀ x₁ v₁ : E) :
    HasDerivAt (cubicHermite t₀ h x₀ v₀ x₁ v₁) v₀ t₀ := by
  simpa using hasDerivAt_cubicHermite (t₀ := t₀) hh x₀ v₀ x₁ v₁ t₀

/-- Right endpoint derivative interpolation:
`HasDerivAt (cubicHermite t₀ h x₀ v₀ x₁ v₁) v₁ (t₀ + h)` for `h ≠ 0`. -/
theorem hasDerivAt_cubicHermite_right {t₀ h : ℝ} (hh : h ≠ 0) (x₀ v₀ x₁ v₁ : E) :
    HasDerivAt (cubicHermite t₀ h x₀ v₀ x₁ v₁) v₁ (t₀ + h) := by
  have hd := hasDerivAt_cubicHermite (t₀ := t₀) hh x₀ v₀ x₁ v₁ (t₀ + h)
  rw [show (t₀ + h - t₀) / h = 1 by rw [add_sub_cancel_left, div_self hh]] at hd
  refine hd.congr_deriv ?_
  simp only [one_pow, mul_one, show (6 - 6 : ℝ) / h = 0 by norm_num,
    show (3 - 4 + 1 : ℝ) = 0 by norm_num, show (-6 + 6 : ℝ) / h = 0 by norm_num,
    show (3 - 2 : ℝ) = 1 by norm_num, zero_smul, one_smul, zero_add]

/-- Smoothness of `cubicHermite t₀ h x₀ v₀ x₁ v₁` for every order `n : WithTop ℕ∞`. -/
@[fun_prop]
theorem contDiff_cubicHermite (t₀ h : ℝ) (x₀ v₀ x₁ v₁ : E) (n : WithTop ℕ∞) :
    ContDiff ℝ n (cubicHermite t₀ h x₀ v₀ x₁ v₁) := by
  have haff : ContDiff ℝ n (fun t : ℝ ↦ (t - t₀) / h) := by fun_prop
  rw [cubicHermite_def]
  exact (((((contDiff_hermiteH00 n).comp haff).smul contDiff_const).add
    ((contDiff_const.mul ((contDiff_hermiteH10 n).comp haff)).smul contDiff_const)).add
    (((contDiff_hermiteH01 n).comp haff).smul contDiff_const)).add
    ((contDiff_const.mul ((contDiff_hermiteH11 n).comp haff)).smul contDiff_const)

private theorem norm_cubicHermite_le_aux {h : ℝ} (hh : 0 < h) {τ : ℝ}
    (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (dx₀ dv₀ dx₁ dv₁ : E) :
    ‖hermiteH00 τ • dx₀ + (h * hermiteH10 τ) • dv₀ +
        hermiteH01 τ • dx₁ + (h * hermiteH11 τ) • dv₁‖ ≤
      (hermiteH00 τ * ‖dx₀‖ + hermiteH01 τ * ‖dx₁‖) +
        h * (|hermiteH10 τ| * ‖dv₀‖ + |hermiteH11 τ| * ‖dv₁‖) := by
  have h1 := norm_add_le
    (hermiteH00 τ • dx₀ + (h * hermiteH10 τ) • dv₀ + hermiteH01 τ • dx₁) ((h * hermiteH11 τ) • dv₁)
  have h2 := norm_add_le (hermiteH00 τ • dx₀ + (h * hermiteH10 τ) • dv₀) (hermiteH01 τ • dx₁)
  have h3 := norm_add_le (hermiteH00 τ • dx₀) ((h * hermiteH10 τ) • dv₀)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hermiteH00_nonneg hτ),
    norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hh] at h3
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hermiteH01_nonneg hτ)] at h2
  rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hh] at h1
  linarith

/-- Componentwise perturbation-stability estimate for `cubicHermite` on `[t₀, t₀ + h]` (`h > 0`):
$$\|H(t) - H'(t)\| \le \|x_0 - x_0'\| + \|x_1 - x_1'\| + \frac{4}{27}\,h\,\|v_0 - v_0'\|
+ \frac{4}{27}\,h\,\|v_1 - v_1'\|.$$ -/
theorem norm_cubicHermite_sub_le {t₀ h : ℝ} (hh : 0 < h) (x₀ v₀ x₁ v₁ x₀' v₀' x₁' v₁' : E)
    {t : ℝ} (ht : t ∈ Set.Icc t₀ (t₀ + h)) :
    ‖cubicHermite t₀ h x₀ v₀ x₁ v₁ t - cubicHermite t₀ h x₀' v₀' x₁' v₁' t‖ ≤
      ‖x₀ - x₀'‖ + ‖x₁ - x₁'‖ + (4 / 27) * (h * ‖v₀ - v₀'‖) + (4 / 27) * (h * ‖v₁ - v₁'‖) := by
  have hτ : (t - t₀) / h ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr ht.1) hh.le, (div_le_one hh).mpr (by linarith [ht.2])⟩
  rw [cubicHermite_sub, cubicHermite_apply]
  have hbase := norm_cubicHermite_le_aux hh hτ (x₀ - x₀') (v₀ - v₀') (x₁ - x₁') (v₁ - v₁')
  have h1 := mul_le_of_le_one_left (norm_nonneg (x₀ - x₀')) (hermiteH00_le_one hτ)
  have h3 := mul_le_of_le_one_left (norm_nonneg (x₁ - x₁')) (hermiteH01_le_one hτ)
  have h2 := mul_le_mul_of_nonneg_right (abs_hermiteH10_le hτ)
    (mul_nonneg hh.le (norm_nonneg (v₀ - v₀')))
  have h4 := mul_le_mul_of_nonneg_right (abs_hermiteH11_le hτ)
    (mul_nonneg hh.le (norm_nonneg (v₁ - v₁')))
  linarith

/-- Sharp uniform perturbation-stability estimate on `[t₀, t₀ + h]` (`h > 0`) using the partition
of unity $H_{00}(\tau) + H_{01}(\tau) = 1$ and $|H_{10}(\tau)| + |H_{11}(\tau)| \le 1 / 4$. -/
theorem norm_cubicHermite_sub_le_max {t₀ h : ℝ} (hh : 0 < h)
    (x₀ v₀ x₁ v₁ x₀' v₀' x₁' v₁' : E) {t : ℝ} (ht : t ∈ Set.Icc t₀ (t₀ + h)) :
    ‖cubicHermite t₀ h x₀ v₀ x₁ v₁ t - cubicHermite t₀ h x₀' v₀' x₁' v₁' t‖ ≤
      max ‖x₀ - x₀'‖ ‖x₁ - x₁'‖ + (h / 4) * max ‖v₀ - v₀'‖ ‖v₁ - v₁'‖ := by
  set τ := (t - t₀) / h
  have hτ : τ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr ht.1) hh.le, (div_le_one hh).mpr (by linarith [ht.2])⟩
  rw [cubicHermite_sub, cubicHermite_apply]
  have hbase := norm_cubicHermite_le_aux hh hτ (x₀ - x₀') (v₀ - v₀') (x₁ - x₁') (v₁ - v₁')
  have hv_le : hermiteH00 τ * ‖x₀ - x₀'‖ + hermiteH01 τ * ‖x₁ - x₁'‖ ≤
      max ‖x₀ - x₀'‖ ‖x₁ - x₁'‖ := by
    have h0 := mul_le_mul_of_nonneg_left (le_max_left ‖x₀ - x₀'‖ ‖x₁ - x₁'‖) (hermiteH00_nonneg hτ)
    have h1 := mul_le_mul_of_nonneg_left (le_max_right ‖x₀ - x₀'‖ ‖x₁ - x₁'‖) (hermiteH01_nonneg hτ)
    linarith [show hermiteH00 τ * max ‖x₀ - x₀'‖ ‖x₁ - x₁'‖ +
      hermiteH01 τ * max ‖x₀ - x₀'‖ ‖x₁ - x₁'‖ = max ‖x₀ - x₀'‖ ‖x₁ - x₁'‖ by
      rw [← add_mul, hermiteH00_add_hermiteH01, one_mul]]
  have hd_le : h * (|hermiteH10 τ| * ‖v₀ - v₀'‖ + |hermiteH11 τ| * ‖v₁ - v₁'‖) ≤
      (h / 4) * max ‖v₀ - v₀'‖ ‖v₁ - v₁'‖ := by
    have h0 := mul_le_mul_of_nonneg_left (le_max_left ‖v₀ - v₀'‖ ‖v₁ - v₁'‖)
      (abs_nonneg (hermiteH10 τ))
    have h1 := mul_le_mul_of_nonneg_left (le_max_right ‖v₀ - v₀'‖ ‖v₁ - v₁'‖)
      (abs_nonneg (hermiteH11 τ))
    have hs := mul_le_mul_of_nonneg_right (abs_hermiteH10_add_abs_hermiteH11_le hτ)
      ((norm_nonneg _).trans (le_max_left ‖v₀ - v₀'‖ ‖v₁ - v₁'‖))
    nlinarith
  linarith

end NormedInterp

/-! #### Exact reproduction of cubic polynomials and scalar interval form -/

/-- Exact reproduction of cubic polynomials: for any `p : ℝ[X]` of degree at most `3` and
`h ≠ 0`, `cubicHermite` reproduces `p.eval t` identically on `ℝ`. -/
theorem cubicHermite_eval_poly {t₀ h : ℝ} (hh : h ≠ 0) {p : ℝ[X]} (hp : p.natDegree ≤ 3) (t : ℝ) :
    cubicHermite t₀ h (p.eval t₀) (p.derivative.eval t₀) (p.eval (t₀ + h))
      (p.derivative.eval (t₀ + h)) t = p.eval t := by
  have hp_eval : ∀ s : ℝ, p.eval s =
      p.coeff 0 + p.coeff 1 * s + p.coeff 2 * s ^ 2 + p.coeff 3 * s ^ 3 := fun s ↦ by
    rw [p.eval_eq_sum_range' (Nat.lt_succ_of_le hp), Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one]; ring
  have hp_deriv : ∀ s : ℝ, p.derivative.eval s =
      p.coeff 1 + 2 * p.coeff 2 * s + 3 * p.coeff 3 * s ^ 2 := fun s ↦ by
    have hdeg' : p.derivative.natDegree ≤ 2 := by
      have hle := Polynomial.natDegree_derivative_le p; omega
    rw [p.derivative.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg'), Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Polynomial.coeff_derivative]; push_cast; ring
  rw [cubicHermite_apply, hermiteH00_apply, hermiteH10_apply, hermiteH01_apply, hermiteH11_apply]
  simp only [smul_eq_mul, hp_eval, hp_deriv]; field_simp [hh]; ring

/-- Scalar two-point cubic Hermite interpolant $H_{[a, b]}[v_0, d_0, v_1, d_1](x)$ on an interval
$[a, b]$ with normalized coordinate $s = (x - a) / (b - a)$. -/
noncomputable def cubicHermiteIntervalInterp (a b v₀ d₀ v₁ d₁ x : ℝ) : ℝ :=
  let s := (x - a) / (b - a)
  hermiteH00 s * v₀ + hermiteH10 s * ((b - a) * d₀) +
    hermiteH01 s * v₁ + hermiteH11 s * ((b - a) * d₁)

/-- Function-level unfolding of `cubicHermiteIntervalInterp`. -/
theorem cubicHermiteIntervalInterp_def (a b v₀ d₀ v₁ d₁ : ℝ) :
    cubicHermiteIntervalInterp a b v₀ d₀ v₁ d₁ = fun x ↦
      hermiteH00 ((x - a) / (b - a)) * v₀ +
        hermiteH10 ((x - a) / (b - a)) * ((b - a) * d₀) +
        hermiteH01 ((x - a) / (b - a)) * v₁ +
        hermiteH11 ((x - a) / (b - a)) * ((b - a) * d₁) := rfl

/-- Pointwise evaluation of `cubicHermiteIntervalInterp`. -/
@[simp, grind =]
theorem cubicHermiteIntervalInterp_apply (a b v₀ d₀ v₁ d₁ x : ℝ) :
    cubicHermiteIntervalInterp a b v₀ d₀ v₁ d₁ x =
      hermiteH00 ((x - a) / (b - a)) * v₀ +
        hermiteH10 ((x - a) / (b - a)) * ((b - a) * d₀) +
        hermiteH01 ((x - a) / (b - a)) * v₁ +
        hermiteH11 ((x - a) / (b - a)) * ((b - a) * d₁) := rfl

/-- Exact bridge equating `cubicHermiteIntervalInterp a b` with scalar
`cubicHermite a (b - a)`. -/
theorem cubicHermiteIntervalInterp_eq_cubicHermite (a b v₀ d₀ v₁ d₁ x : ℝ) :
    cubicHermiteIntervalInterp a b v₀ d₀ v₁ d₁ x =
      cubicHermite a (b - a) v₀ d₀ v₁ d₁ x := by
  simp only [cubicHermiteIntervalInterp_apply, cubicHermite_apply, smul_eq_mul]; ring

/-- Exact cubic polynomial reproduction on $[a, b]$ ($a < b$): for every real polynomial `P` of
degree at most `3` and every `x : ℝ`, `cubicHermiteIntervalInterp` reproduces `P.eval x`. -/
theorem cubicHermiteIntervalInterp_reproduces_cubic {a b : ℝ} (hab : a < b) {P : ℝ[X]}
    (hP : P.degree ≤ 3) (x : ℝ) :
    cubicHermiteIntervalInterp a b (P.eval a) (deriv (fun y ↦ P.eval y) a)
      (P.eval b) (deriv (fun y ↦ P.eval y) b) x = P.eval x := by
  rw [cubicHermiteIntervalInterp_eq_cubicHermite, (P.hasDerivAt a).deriv, (P.hasDerivAt b).deriv]
  simpa only [add_sub_cancel] using
    cubicHermite_eval_poly (t₀ := a) (sub_ne_zero.mpr hab.ne')
      (Polynomial.natDegree_le_of_degree_le hP) x

/-! ### 3. Sharp $O(h^4)$ error bounds (Atkinson 1974) -/

private theorem iteratedDerivWithin_clm_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} (hab : a < b) (φ : StrongDual ℝ E) {k : ℕ} {f : ℝ → E}
    (hf : ContDiffOn ℝ k f (Set.Icc a b)) {s : ℝ} (hs : s ∈ Set.Icc a b) :
    iteratedDerivWithin k (fun t ↦ φ (f t)) (Set.Icc a b) s =
      φ (iteratedDerivWithin k f (Set.Icc a b) s) := by
  have h := φ.iteratedFDerivWithin_comp_left (hf s hs) (uniqueDiffOn_Icc hab) hs le_rfl
  change (iteratedFDerivWithin ℝ k (φ ∘ f) (Set.Icc a b) s) (fun _ ↦ 1) =
    φ ((iteratedFDerivWithin ℝ k f (Set.Icc a b) s) (fun _ ↦ 1))
  rw [h]; rfl

private theorem derivWithin_clm_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} (hab : a < b) (φ : StrongDual ℝ E) {f : ℝ → E}
    (hf : ContDiffOn ℝ 4 f (Set.Icc a b)) {s : ℝ} (hs : s ∈ Set.Icc a b) :
    derivWithin (fun t ↦ φ (f t)) (Set.Icc a b) s = φ (derivWithin f (Set.Icc a b) s) := by
  have h1 : ContDiffOn ℝ 1 f (Set.Icc a b) := hf.of_le (by norm_cast)
  simpa only [iteratedDerivWithin_one] using iteratedDerivWithin_clm_comp hab φ h1 hs

private theorem iteratedDerivWithin_poly_eval {a b : ℝ} (hab : a < b) (k : ℕ) (p : ℝ[X])
    {c : ℝ} (hc : c ∈ Set.Icc a b) :
    iteratedDerivWithin k (fun s ↦ p.eval s) (Set.Icc a b) c =
      (Polynomial.derivative^[k] p).eval c := by
  induction k generalizing p c with
  | zero => simp
  | succ k ih =>
      rw [iteratedDerivWithin_succ']
      have hcongr : Set.EqOn (derivWithin (fun s ↦ p.eval s) (Set.Icc a b))
          (fun s ↦ p.derivative.eval s) (Set.Icc a b) := fun s hs ↦
        (Polynomial.hasDerivAt p s).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hab s hs)
      rw [iteratedDerivWithin_congr hcongr hc, ih p.derivative hc, Function.iterate_succ_apply]

private theorem iteratedDerivWithin_four_cubicHermite {t₀ h : ℝ} (hh : 0 < h)
    (x₀ v₀ x₁ v₁ : ℝ) {s : ℝ} (hs : s ∈ Set.Icc t₀ (t₀ + h)) :
    iteratedDerivWithin 4 (cubicHermite t₀ h x₀ v₀ x₁ v₁) (Set.Icc t₀ (t₀ + h)) s = 0 := by
  have hab : t₀ < t₀ + h := lt_add_of_pos_right t₀ hh
  set a₃ : ℝ := (2 * x₀ + h * v₀ - 2 * x₁ + h * v₁) / h ^ 3
  set a₂ : ℝ := (-3 * x₀ - 2 * h * v₀ + 3 * x₁ - h * v₁) / h ^ 2
  let q : ℝ[X] := Polynomial.C a₃ * (Polynomial.X - Polynomial.C t₀) ^ 3 +
    Polynomial.C a₂ * (Polynomial.X - Polynomial.C t₀) ^ 2 +
    Polynomial.C v₀ * (Polynomial.X - Polynomial.C t₀) + Polynomial.C x₀
  have hpoly : cubicHermite t₀ h x₀ v₀ x₁ v₁ = fun u ↦ q.eval u := by
    funext u
    rw [cubicHermite_apply, hermiteH00_apply, hermiteH10_apply, hermiteH01_apply, hermiteH11_apply]
    simp only [q, smul_eq_mul, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, a₃, a₂]
    field_simp [hh.ne']; ring
  have hdeg : q.natDegree < 4 := by
    have hXsub : (Polynomial.X - Polynomial.C t₀ : ℝ[X]).natDegree ≤ 1 :=
      (Polynomial.natDegree_sub_le _ _).trans (by simp)
    have hd3 : (Polynomial.C a₃ * (Polynomial.X - Polynomial.C t₀) ^ 3).natDegree ≤ 3 :=
      (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_pow_le.trans (by omega))
    have hd2 : (Polynomial.C a₂ * (Polynomial.X - Polynomial.C t₀) ^ 2).natDegree ≤ 2 :=
      (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_pow_le.trans (by omega))
    have hd1 : (Polynomial.C v₀ * (Polynomial.X - Polynomial.C t₀)).natDegree ≤ 1 :=
      (Polynomial.natDegree_C_mul_le _ _).trans hXsub
    have hle : q.natDegree ≤ 3 := by
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by simp))
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by omega))
      exact (Polynomial.natDegree_add_le _ _).trans (max_le hd3 (by omega))
    omega
  rw [hpoly, iteratedDerivWithin_poly_eval hab 4 q hs,
    Polynomial.iterate_derivative_eq_zero hdeg, Polynomial.eval_zero]

private theorem iteratedDerivWithin_four_omega {t₀ h : ℝ} (hh : 0 < h)
    {s : ℝ} (hs : s ∈ Set.Icc t₀ (t₀ + h)) :
    iteratedDerivWithin 4 (fun u : ℝ ↦ (u - t₀) ^ 2 * (u - (t₀ + h)) ^ 2)
      (Set.Icc t₀ (t₀ + h)) s = 24 := by
  have hab : t₀ < t₀ + h := lt_add_of_pos_right t₀ hh
  let ωp : ℝ[X] := (Polynomial.X - Polynomial.C t₀) ^ 2 * (Polynomial.X - Polynomial.C (t₀ + h)) ^ 2
  have heval : (fun u : ℝ ↦ (u - t₀) ^ 2 * (u - (t₀ + h)) ^ 2) = fun u ↦ ωp.eval u := by
    funext u; simp [ωp]
  have hmonic : ωp.Monic :=
    ((Polynomial.monic_X_sub_C t₀).pow 2).mul ((Polynomial.monic_X_sub_C (t₀ + h)).pow 2)
  have hdeg : ωp.natDegree = 4 := by
    rw [Polynomial.natDegree_mul
        ((Polynomial.monic_X_sub_C t₀).pow 2).ne_zero
        ((Polynomial.monic_X_sub_C (t₀ + h)).pow 2).ne_zero,
      Polynomial.natDegree_pow, Polynomial.natDegree_pow,
      Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_sub_C]
  have hconst : (Polynomial.derivative^[4] ωp).natDegree = 0 :=
    Nat.eq_zero_of_le_zero ((Polynomial.natDegree_iterate_derivative ωp 4).trans (by omega))
  rw [heval, iteratedDerivWithin_poly_eval hab 4 ωp hs,
    Polynomial.eq_C_of_natDegree_eq_zero hconst, Polynomial.eval_C,
    Polynomial.coeff_iterate_derivative, zero_add, Nat.descFactorial_self,
    ← hdeg, Polynomial.coeff_natDegree, hmonic.leadingCoeff, nsmul_eq_mul, mul_one, hdeg]
  exact_mod_cast (rfl : Nat.factorial 4 = 24)

private theorem exists_rolle_step {a b : ℝ} {g : ℝ → ℝ}
    (hcont : ContinuousOn g (Set.Icc a b)) {x y : ℝ} (hxy : x < y)
    (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b) (heq : g x = g y) :
    ∃ z ∈ Set.Ioo x y, derivWithin g (Set.Icc a b) z = 0 := by
  obtain ⟨z, hz, hdz⟩ := exists_deriv_eq_zero hxy
    (hcont.mono (Set.Icc_subset_Icc hx.1 hy.2)) heq
  have hz_ab : z ∈ Set.Ioo a b := ⟨lt_of_le_of_lt hx.1 hz.1, lt_of_lt_of_le hz.2 hy.2⟩
  exact ⟨z, hz, (derivWithin_of_mem_nhds (Icc_mem_nhds hz_ab.1 hz_ab.2)).trans hdz⟩

/-- **Exact four-fold Rolle remainder for scalar cubic Hermite interpolation (Atkinson 1974)**:
for $h > 0$, $f \in C^4([t_0, t_0 + h], \mathbb{R})$, and any interior point
$t \in (t_0, t_0 + h)$, there exists $\xi \in (t_0, t_0 + h)$ such that
$$f(t) - H(t) = \frac{f^{(4)}(\xi)}{24}\,(t - t_0)^2\,(t - (t_0 + h))^2.$$ -/
theorem exists_sub_cubicHermite_eq_iteratedDerivWithin {t₀ h : ℝ} (hh : 0 < h) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 4 f (Set.Icc t₀ (t₀ + h))) {t : ℝ} (ht : t ∈ Set.Ioo t₀ (t₀ + h)) :
    ∃ ξ ∈ Set.Ioo t₀ (t₀ + h),
      f t - cubicHermite t₀ h (f t₀) (derivWithin f (Set.Icc t₀ (t₀ + h)) t₀)
          (f (t₀ + h)) (derivWithin f (Set.Icc t₀ (t₀ + h)) (t₀ + h)) t =
        iteratedDerivWithin 4 f (Set.Icc t₀ (t₀ + h)) ξ / 24 *
          (t - t₀) ^ 2 * (t - (t₀ + h)) ^ 2 := by
  have hab : t₀ < t₀ + h := lt_add_of_pos_right t₀ hh
  set I : Set ℝ := Set.Icc t₀ (t₀ + h)
  have hu : UniqueDiffOn ℝ I := uniqueDiffOn_Icc hab
  set H : ℝ → ℝ := cubicHermite t₀ h (f t₀) (derivWithin f I t₀) (f (t₀ + h))
    (derivWithin f I (t₀ + h))
  set ω : ℝ → ℝ := fun s ↦ (s - t₀) ^ 2 * (s - (t₀ + h)) ^ 2
  have hω_pos : 0 < ω t :=
    mul_pos (sq_pos_of_pos (sub_pos.mpr ht.1)) (sq_pos_of_neg (sub_neg.mpr ht.2))
  set c : ℝ := (f t - H t) / ω t
  let g : ℝ → ℝ := fun s ↦ f s - H s - c * ω s
  have hH_cd : ContDiffOn ℝ 4 H I := (contDiff_cubicHermite t₀ h _ _ _ _ 4).contDiffOn
  have hω_cd : ContDiffOn ℝ 4 ω I := (by fun_prop : ContDiff ℝ 4 ω).contDiffOn
  have hg_cd4 : ContDiffOn ℝ 4 g I := (hf.sub hH_cd).sub (contDiffOn_const.mul hω_cd)
  have hg_cd3 : ContDiffOn ℝ 3 (derivWithin g I) I := hg_cd4.derivWithin hu (by norm_cast)
  have hg_cd2 : ContDiffOn ℝ 2 (derivWithin (derivWithin g I) I) I :=
    hg_cd3.derivWithin hu (by norm_cast)
  have hg_cd1 : ContDiffOn ℝ 1 (derivWithin (derivWithin (derivWithin g I) I) I) I :=
    hg_cd2.derivWithin hu (by norm_cast)
  have hleft_mem : t₀ ∈ I := Set.left_mem_Icc.mpr hab.le
  have hright_mem : t₀ + h ∈ I := Set.right_mem_Icc.mpr hab.le
  have ht_mem : t ∈ I := Set.Ioo_subset_Icc_self ht
  have hH_left : H t₀ = f t₀ := cubicHermite_left t₀ h _ _ _ _
  have hH_right : H (t₀ + h) = f (t₀ + h) := cubicHermite_right hh.ne' _ _ _ _
  have hg_left : g t₀ = 0 := by simp [g, hH_left, ω]
  have hg_right : g (t₀ + h) = 0 := by simp [g, hH_right, ω]
  have hg_t : g t = 0 := by simp only [g, c, div_mul_cancel₀ _ hω_pos.ne', sub_self]
  have hω_deriv : ∀ u : ℝ,
      HasDerivAt ω (2 * (u - t₀) * (u - (t₀ + h)) ^ 2 + (u - t₀) ^ 2 * (2 * (u - (t₀ + h)))) u :=
    fun u ↦ (((hasDerivAt_id' u).sub_const t₀).pow 2 |>.mul
      (((hasDerivAt_id' u).sub_const (t₀ + h)).pow 2)).congr_deriv (by simp)
  have hf_diff : DifferentiableOn ℝ f I := hf.differentiableOn (by norm_cast)
  have hdg_left : derivWithin g I t₀ = 0 := by
    have hf' : HasDerivWithinAt f (derivWithin f I t₀) I t₀ :=
      (hf_diff t₀ hleft_mem).hasDerivWithinAt
    have hH' : HasDerivWithinAt H (derivWithin f I t₀) I t₀ :=
      (hasDerivAt_cubicHermite_left hh.ne' _ _ _ _).hasDerivWithinAt
    have hω' : HasDerivWithinAt (fun s ↦ c * ω s) 0 I t₀ := by
      simpa using ((hω_deriv t₀).const_mul c).hasDerivWithinAt (s := I)
    have hg' : HasDerivWithinAt g (derivWithin f I t₀ - derivWithin f I t₀ - 0) I t₀ :=
      (hf'.sub hH').sub hω'
    simpa using hg'.derivWithin (hu t₀ hleft_mem)
  have hdg_right : derivWithin g I (t₀ + h) = 0 := by
    have hf' : HasDerivWithinAt f (derivWithin f I (t₀ + h)) I (t₀ + h) :=
      (hf_diff (t₀ + h) hright_mem).hasDerivWithinAt
    have hH' : HasDerivWithinAt H (derivWithin f I (t₀ + h)) I (t₀ + h) :=
      (hasDerivAt_cubicHermite_right hh.ne' _ _ _ _).hasDerivWithinAt
    have hω' : HasDerivWithinAt (fun s ↦ c * ω s) 0 I (t₀ + h) := by
      simpa using ((hω_deriv (t₀ + h)).const_mul c).hasDerivWithinAt (s := I)
    have hg' : HasDerivWithinAt g (derivWithin f I (t₀ + h) - derivWithin f I (t₀ + h) - 0) I
        (t₀ + h) := (hf'.sub hH').sub hω'
    simpa using hg'.derivWithin (hu (t₀ + h) hright_mem)
  obtain ⟨z₁, hz₁, hdz₁⟩ :=
    exists_rolle_step hg_cd4.continuousOn ht.1 hleft_mem ht_mem (hg_left.trans hg_t.symm)
  obtain ⟨z₂, hz₂, hdz₂⟩ :=
    exists_rolle_step hg_cd4.continuousOn ht.2 ht_mem hright_mem (hg_t.trans hg_right.symm)
  have hz₁_mem : z₁ ∈ I := ⟨hz₁.1.le, hz₁.2.le.trans ht.2.le⟩
  have hz₂_mem : z₂ ∈ I := ⟨ht.1.le.trans hz₂.1.le, hz₂.2.le⟩
  obtain ⟨w₁, hw₁, hdw₁⟩ :=
    exists_rolle_step hg_cd3.continuousOn hz₁.1 hleft_mem hz₁_mem (hdg_left.trans hdz₁.symm)
  obtain ⟨w₂, hw₂, hdw₂⟩ := exists_rolle_step hg_cd3.continuousOn (hz₁.2.trans hz₂.1)
    hz₁_mem hz₂_mem (hdz₁.trans hdz₂.symm)
  obtain ⟨w₃, hw₃, hdw₃⟩ :=
    exists_rolle_step hg_cd3.continuousOn hz₂.2 hz₂_mem hright_mem (hdz₂.trans hdg_right.symm)
  have hw₁_mem : w₁ ∈ I := ⟨hw₁.1.le, hw₁.2.le.trans hz₁_mem.2⟩
  have hw₂_mem : w₂ ∈ I := ⟨hz₁_mem.1.trans hw₂.1.le, hw₂.2.le.trans hz₂_mem.2⟩
  have hw₃_mem : w₃ ∈ I := ⟨hz₂_mem.1.trans hw₃.1.le, hw₃.2.le⟩
  obtain ⟨u₁, hu₁, hdu₁⟩ := exists_rolle_step hg_cd2.continuousOn (hw₁.2.trans hw₂.1)
    hw₁_mem hw₂_mem (hdw₁.trans hdw₂.symm)
  obtain ⟨u₂, hu₂, hdu₂⟩ := exists_rolle_step hg_cd2.continuousOn (hw₂.2.trans hw₃.1)
    hw₂_mem hw₃_mem (hdw₂.trans hdw₃.symm)
  have hu₁_mem : u₁ ∈ I := ⟨hw₁_mem.1.trans hu₁.1.le, hu₁.2.le.trans hw₂_mem.2⟩
  have hu₂_mem : u₂ ∈ I := ⟨hw₂_mem.1.trans hu₂.1.le, hu₂.2.le.trans hw₃_mem.2⟩
  obtain ⟨ξ, hξ, hdξ⟩ := exists_rolle_step hg_cd1.continuousOn (hu₁.2.trans hu₂.1)
    hu₁_mem hu₂_mem (hdu₁.trans hdu₂.symm)
  have hξ_Ioo : ξ ∈ Set.Ioo t₀ (t₀ + h) :=
    ⟨lt_of_le_of_lt hu₁_mem.1 hξ.1, lt_of_lt_of_le hξ.2 hu₂_mem.2⟩
  have hξ_mem : ξ ∈ I := Set.Ioo_subset_Icc_self hξ_Ioo
  have hg4_zero : iteratedDerivWithin 4 g I ξ = 0 := by
    rwa [show (4 : ℕ) = 3 + 1 from rfl, iteratedDerivWithin_succ',
      show (3 : ℕ) = 2 + 1 from rfl, iteratedDerivWithin_succ',
      show (2 : ℕ) = 1 + 1 from rfl, iteratedDerivWithin_succ', iteratedDerivWithin_one]
  have h4_sub1 : iteratedDerivWithin 4 g I ξ = iteratedDerivWithin 4 (fun s ↦ f s - H s) I ξ -
      iteratedDerivWithin 4 (fun s ↦ c * ω s) I ξ :=
    iteratedDerivWithin_sub hξ_mem hu ((hf ξ hξ_mem).sub (hH_cd ξ hξ_mem))
      (contDiffWithinAt_const.mul (hω_cd ξ hξ_mem))
  have h4_sub2 : iteratedDerivWithin 4 (fun s ↦ f s - H s) I ξ =
      iteratedDerivWithin 4 f I ξ - iteratedDerivWithin 4 H I ξ :=
    iteratedDerivWithin_sub hξ_mem hu (hf ξ hξ_mem) (hH_cd ξ hξ_mem)
  rw [h4_sub1, h4_sub2, iteratedDerivWithin_const_mul_field,
    iteratedDerivWithin_four_cubicHermite hh _ _ _ _ hξ_mem,
    iteratedDerivWithin_four_omega hh hξ_mem, sub_zero] at hg4_zero
  refine ⟨ξ, hξ_Ioo, ?_⟩
  have hc_eq : c = iteratedDerivWithin 4 f I ξ / 24 := by linarith
  rw [show f t - H t = c * ω t by simp only [c, div_mul_cancel₀ _ hω_pos.ne'], hc_eq]
  simp only [ω]; ring

/-- Sharp scalar $O(h^4)$ error bound for cubic Hermite interpolation on $[t_0, t_0 + h]$:
if $h > 0$, $f \in C^4([t_0, t_0 + h], \mathbb{R})$, and $|f^{(4)}(s)| \le M_4$ on
$[t_0, t_0 + h]$, then for every $t \in [t_0, t_0 + h]$,
$$|f(t) - H(t)| \le \frac{M_4}{384}\,h^4.$$ -/
theorem abs_sub_cubicHermite_le {t₀ h M₄ : ℝ} (hh : 0 < h) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 4 f (Set.Icc t₀ (t₀ + h)))
    (hM₄ : ∀ s ∈ Set.Icc t₀ (t₀ + h), |iteratedDerivWithin 4 f (Set.Icc t₀ (t₀ + h)) s| ≤ M₄)
    {t : ℝ} (ht : t ∈ Set.Icc t₀ (t₀ + h)) :
    |f t - cubicHermite t₀ h (f t₀) (derivWithin f (Set.Icc t₀ (t₀ + h)) t₀)
        (f (t₀ + h)) (derivWithin f (Set.Icc t₀ (t₀ + h)) (t₀ + h)) t| ≤
      M₄ / 384 * h ^ 4 := by
  have hM₄_nn : 0 ≤ M₄ :=
    (abs_nonneg _).trans (hM₄ t₀ (Set.left_mem_Icc.mpr (lt_add_of_pos_right t₀ hh).le))
  rcases eq_or_lt_of_le ht.1 with rfl | ht_left
  · rw [cubicHermite_left, sub_self, abs_zero]; positivity
  rcases eq_or_lt_of_le ht.2 with rfl | ht_right
  · rw [cubicHermite_right hh.ne', sub_self, abs_zero]; positivity
  obtain ⟨ξ, hξ, hEq⟩ := exists_sub_cubicHermite_eq_iteratedDerivWithin hh hf ⟨ht_left, ht_right⟩
  rw [hEq, abs_mul, abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 24),
    abs_of_nonneg (sq_nonneg (t - t₀)), abs_of_nonneg (sq_nonneg (t - (t₀ + h)))]
  have hprod : (t - t₀) ^ 2 * (t - (t₀ + h)) ^ 2 ≤ h ^ 4 / 16 := by
    have hmid : (t - t₀) * ((t₀ + h) - t) ≤ h ^ 2 / 4 := by
      nlinarith [sq_nonneg (2 * t - (2 * t₀ + h))]
    have hmid_nn : 0 ≤ (t - t₀) * ((t₀ + h) - t) :=
      mul_nonneg (sub_nonneg.mpr ht.1) (sub_nonneg.mpr ht.2)
    nlinarith [show (t - t₀) ^ 2 * (t - (t₀ + h)) ^ 2 = ((t - t₀) * ((t₀ + h) - t)) ^ 2 by ring,
      show (h ^ 2 / 4) ^ 2 = h ^ 4 / 16 by ring]
  have hf4_le := hM₄ ξ (Set.Ioo_subset_Icc_self hξ)
  calc |iteratedDerivWithin 4 f (Set.Icc t₀ (t₀ + h)) ξ| / 24 * (t - t₀) ^ 2 *
          (t - (t₀ + h)) ^ 2
      = |iteratedDerivWithin 4 f (Set.Icc t₀ (t₀ + h)) ξ| / 24 *
          ((t - t₀) ^ 2 * (t - (t₀ + h)) ^ 2) := by ring
    _ ≤ M₄ / 24 * (h ^ 4 / 16) := by gcongr
    _ = M₄ / 384 * h ^ 4 := by ring

/-- **Sharp normed-space $O(h^4)$ error bound for cubic Hermite interpolation (Atkinson 1974)**:
for any real normed space `E`, $h > 0$, $f \in C^4([t_0, t_0 + h], E)$ with
$\|f^{(4)}(s)\| \le M_4$ on $[t_0, t_0 + h]$, and every $t \in [t_0, t_0 + h]$,
$$\|f(t) - H(t)\| \le \frac{M_4}{384}\,h^4.$$ -/
theorem norm_sub_cubicHermite_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {t₀ h M₄ : ℝ} (hh : 0 < h) {f : ℝ → E} (hf : ContDiffOn ℝ 4 f (Set.Icc t₀ (t₀ + h)))
    (hM₄ : ∀ s ∈ Set.Icc t₀ (t₀ + h), ‖iteratedDerivWithin 4 f (Set.Icc t₀ (t₀ + h)) s‖ ≤ M₄)
    {t : ℝ} (ht : t ∈ Set.Icc t₀ (t₀ + h)) :
    ‖f t - cubicHermite t₀ h (f t₀) (derivWithin f (Set.Icc t₀ (t₀ + h)) t₀)
        (f (t₀ + h)) (derivWithin f (Set.Icc t₀ (t₀ + h)) (t₀ + h)) t‖ ≤
      M₄ / 384 * h ^ 4 := by
  have hab : t₀ < t₀ + h := lt_add_of_pos_right t₀ hh
  set I : Set ℝ := Set.Icc t₀ (t₀ + h)
  set H := cubicHermite t₀ h (f t₀) (derivWithin f I t₀) (f (t₀ + h)) (derivWithin f I (t₀ + h))
  obtain ⟨φ, hφ_norm, hφ_eq⟩ := exists_dual_vector'' ℝ (f t - H t)
  have hφ_H : φ (H t) =
      cubicHermite t₀ h (φ (f t₀)) (derivWithin (fun s ↦ φ (f s)) I t₀)
        (φ (f (t₀ + h))) (derivWithin (fun s ↦ φ (f s)) I (t₀ + h)) t := by
    have hdl : derivWithin (fun s ↦ φ (f s)) I t₀ = φ (derivWithin f I t₀) :=
      derivWithin_clm_comp hab φ hf (Set.left_mem_Icc.mpr hab.le)
    have hdr : derivWithin (fun s ↦ φ (f s)) I (t₀ + h) = φ (derivWithin f I (t₀ + h)) :=
      derivWithin_clm_comp hab φ hf (Set.right_mem_Icc.mpr hab.le)
    simp only [H, cubicHermite_apply, map_add, map_smul, smul_eq_mul, hdl, hdr]
  have hφ_M₄ : ∀ s ∈ I, |iteratedDerivWithin 4 (fun u ↦ φ (f u)) I s| ≤ M₄ := fun s hs ↦ by
    rw [iteratedDerivWithin_clm_comp hab φ hf hs, ← Real.norm_eq_abs]
    exact (φ.le_opNorm _).trans
      ((mul_le_mul hφ_norm (hM₄ s hs) (norm_nonneg _) zero_le_one).trans (by rw [one_mul]))
  calc ‖f t - H t‖
      = |φ (f t - H t)| := by
          rw [hφ_eq, RCLike.ofReal_real_eq_id, id_eq, abs_of_nonneg (norm_nonneg _)]
    _ = |φ (f t) - cubicHermite t₀ h (φ (f t₀)) (derivWithin (fun s ↦ φ (f s)) I t₀)
          (φ (f (t₀ + h))) (derivWithin (fun s ↦ φ (f s)) I (t₀ + h)) t| := by rw [map_sub, hφ_H]
    _ ≤ M₄ / 384 * h ^ 4 := abs_sub_cubicHermite_le hh (φ.contDiff.comp_contDiffOn hf) hφ_M₄ ht

/-! ### 4. Quartic sharpness witness -/

/-- **Sharpness of the `1 / 384` cubic Hermite error constant**: for $f(t) = t^4$ on $[0, 1]$
(whose fourth derivative is identically $24$), the cubic Hermite interpolant at $t = 1/2$
attains the exact error $|f(1/2) - H(1/2)| = 1/16 = (24 / 384) \cdot 1^4$. -/
theorem cubicHermite_quartic_sharpness :
    let f : ℝ → ℝ := fun t ↦ t ^ 4
    let I : Set ℝ := Set.Icc (0 : ℝ) 1
    |f (1 / 2) - cubicHermite 0 1 (f 0) (derivWithin f I 0) (f 1) (derivWithin f I 1) (1 / 2)| =
      (1 : ℝ) / 16 ∧ (1 : ℝ) / 16 = 24 / 384 * (1 : ℝ) ^ 4 := by
  intro f I
  have hu : UniqueDiffOn ℝ I := uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1)
  have hd0 : derivWithin f I 0 = 0 := by
    simpa [f] using ((hasDerivAt_pow 4 (0 : ℝ)).hasDerivWithinAt (s := I)).derivWithin
      (hu 0 (by simp [I]))
  have hd1 : derivWithin f I 1 = 4 := by
    simpa [f] using ((hasDerivAt_pow 4 (1 : ℝ)).hasDerivWithinAt (s := I)).derivWithin
      (hu 1 (by simp [I]))
  refine ⟨?_, by norm_num⟩
  rw [hd0, hd1, cubicHermite_apply, hermiteH00_apply, hermiteH10_apply, hermiteH01_apply,
    hermiteH11_apply]
  norm_num [f]

end NumericalAnalysis

end
