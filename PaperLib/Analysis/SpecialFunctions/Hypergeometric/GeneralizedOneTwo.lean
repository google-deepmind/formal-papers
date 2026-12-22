module

public import Mathlib.Analysis.SpecialFunctions.RegularizedHypergeometric

import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Balance
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Basic
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.CircleOfConvergence
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Contiguous
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.CubeArgument
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Derivative
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Elementary
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Gauss
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.LargeParameter
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.ProductZeroOne
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Saalschutz
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Shift
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.SquareArgument
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Terminating
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.UnitArgumentThreeTerm
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.WellPoisedSums

/-!
# Generalized Hypergeometric Function `₁F₂` and Power-Kernel Volterra ODE

This module develops the complex and real theory of the generalized hypergeometric function
`₁F₂(a; b₁, b₂; z)` and the second-order differential and Volterra integral equations satisfied by
the singular power-weighted kernel
`x ^ β * (₁F₂(1; (β + 1) / 2, (β + 2) / 2; k ^ 2 * x ^ 2 / 4) - 1)`:

1. **Complex generalized hypergeometric function (`Complex.hypergeometric1F2`)**: series definition,
   origin and zero-parameter evaluations, lower-parameter symmetry, Gamma bridge to
   `Complex.regularizedHGFun {a} {b₁, b₂}`, entireness on `ℂ`, and termwise differentiation.
2. **Real generalized hypergeometric function (`Real.hypergeometric1F2`)**: real-axis
   compatibility, special values, symmetry, convergent power series, derivatives, `C^∞` smoothness,
   positivity for nonnegative parameters/arguments, and strict monotonicity on `[0, ∞)` for
   positive parameters.
3. **Power-hypergeometric ODE and Volterra integral (`Real.hypergeometricPowerSubOne`)**: for
   `-1 < β < 0` and `k > 0`, first and second derivatives on `(0, ∞)`, the inhomogeneous linear ODE
   `g''(x) - k ^ 2 * g(x) = k ^ 2 * x ^ β`, right-hand vanishing of `g` and `g'` at `0⁺`, and
   the Volterra integral identity
   `g(τ) = ∫ s in (0 : ℝ)..τ, (τ - s) * (k ^ 2 * g(s) + k ^ 2 * s ^ β)`.

## Main declarations

* `Complex.hypergeometric1F2`, `Complex.hypergeometric1F2_def`,
  `Complex.hypergeometric1F2_zero_right`, `Complex.hypergeometric1F2_zero_left`,
  `Complex.hypergeometric1F2_symm_lower`, `Complex.hasSum_hypergeometric1F2`,
  `Complex.hypergeometric1F2_eq_Gamma_mul_regularizedHGFun`,
  `Complex.analyticOnNhd_hypergeometric1F2`, `Complex.hasDerivAt_hypergeometric1F2`,
  `Complex.deriv_hypergeometric1F2`.
* `Real.hypergeometric1F2`, `Real.hypergeometric1F2_def`,
  `Real.complex_hypergeometric1F2_ofReal`, `Real.hypergeometric1F2_zero_right`,
  `Real.hypergeometric1F2_zero_left`, `Real.hypergeometric1F2_symm_lower`,
  `Real.hasSum_hypergeometric1F2`, `Real.hasDerivAt_hypergeometric1F2`,
  `Real.deriv_hypergeometric1F2`, `Real.contDiff_hypergeometric1F2`,
  `Real.continuous_hypergeometric1F2`, `Real.hypergeometric1F2_pos_of_nonneg`,
  `Real.hypergeometric1F2_strictMonoOn_of_pos`.
* `Real.hypergeometricPowerSubOne`, `Real.hypergeometricPowerSubOne_def`,
  `Real.hypergeometricPowerSubOne_zero`, `Real.hasDerivAt_hypergeometricPowerSubOne_of_pos`,
  `Real.deriv_hypergeometricPowerSubOne_of_pos`,
  `Real.hasDerivAt_deriv_hypergeometricPowerSubOne_of_pos`,
  `Real.hypergeometricPowerSubOne_ode`, `Real.tendsto_hypergeometricPowerSubOne_zero`,
  `Real.tendsto_deriv_hypergeometricPowerSubOne_zero`,
  `Real.hypergeometricPowerSubOne_eq_volterra_integral`.

## References

* Baruch Meerson, Pavel V. Sasorov, *Fractional Brownian Motion with Negative Hurst Exponent*,
  arXiv:2507.05977 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory Polynomial Topology
open scoped ContDiff Interval Nat

section Helpers

private lemma eval_ascPochhammer_succ_left {R : Type*} [CommSemiring R] (n : ℕ) (a : R) :
    (ascPochhammer R (n + 1)).eval a = a * (ascPochhammer R n).eval (a + 1) := by
  have h1 : (X + 1 : R[X]) = (X + 1 : ℕ[X]).map (algebraMap ℕ R) := by simp
  rw [ascPochhammer_succ_left, eval_mul, eval_X, h1, ascPochhammer_eval_comp]
  simp

private lemma eval_ascPochhammer_one (R : Type*) [CommSemiring R] (n : ℕ) :
    (ascPochhammer R n).eval 1 = (n ! : R) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval, ih, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
    ring

private lemma eval_ascPochhammer_two (R : Type*) [CommSemiring R] (n : ℕ) :
    (ascPochhammer R n).eval 2 = ((n + 1)! : R) := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hfact : ((k + 2)! : R) = ((k + 2 : ℕ) : R) * ((k + 1)! : R) := by
      rw [← Nat.cast_mul, Nat.factorial_succ]
    rw [ascPochhammer_succ_eval, ih, show k + 1 + 1 = k + 2 by ring, hfact]
    push_cast
    ring

private lemma ofReal_ascPochhammer_eval (a : ℝ) (n : ℕ) :
    (((ascPochhammer ℝ n).eval a : ℝ) : ℂ) = (ascPochhammer ℂ n).eval (a : ℂ) := by
  induction n with
  | zero => simp
  | succ k ih => simp [ascPochhammer_succ_eval, ih]

private lemma ofReal_add_natCast_ne_zero {b : ℝ} (hb : ∀ n : ℕ, b + n ≠ 0) (n : ℕ) :
    (b : ℂ) + n ≠ 0 := by
  exact_mod_cast hb n

private lemma add_natCast_ne_zero_of_pos {b : ℝ} (hb : 0 < b) (n : ℕ) : b + n ≠ 0 := by
  linarith [Nat.cast_nonneg (α := ℝ) n]

private lemma ascPochhammer_eval_nonneg_of_nonneg {a : ℝ} (ha : 0 ≤ a) (n : ℕ) :
    0 ≤ (ascPochhammer ℝ n).eval a := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval]
    positivity

end Helpers

namespace Complex

/-! ### Complex Generalized Hypergeometric Function `₁F₂` -/

/-- Generalized hypergeometric function
`₁F₂(a; b₁, b₂; z) = ∑' n, (a)_n / ((b₁)_n * (b₂)_n * n!) * z ^ n`. -/
def hypergeometric1F2 (a b₁ b₂ z : ℂ) : ℂ :=
  ∑' n : ℕ, (ascPochhammer ℂ n).eval a /
    ((ascPochhammer ℂ n).eval b₁ * (ascPochhammer ℂ n).eval b₂ * (n ! : ℂ)) * z ^ n

/-- Defining series formula for `Complex.hypergeometric1F2`. -/
theorem hypergeometric1F2_def (a b₁ b₂ z : ℂ) :
    hypergeometric1F2 a b₁ b₂ z =
      ∑' n : ℕ, (ascPochhammer ℂ n).eval a /
        ((ascPochhammer ℂ n).eval b₁ * (ascPochhammer ℂ n).eval b₂ * (n ! : ℂ)) * z ^ n :=
  (rfl)

/-- Origin evaluation `Complex.hypergeometric1F2 a b₁ b₂ 0 = 1`. -/
@[simp, grind =]
theorem hypergeometric1F2_zero_right (a b₁ b₂ : ℂ) :
    hypergeometric1F2 a b₁ b₂ 0 = 1 := by
  rw [hypergeometric1F2_def, tsum_eq_single 0]
  · simp
  · intro n hn; simp [zero_pow hn]

/-- Zero upper-parameter evaluation `Complex.hypergeometric1F2 0 b₁ b₂ z = 1`. -/
@[simp, grind =]
theorem hypergeometric1F2_zero_left (b₁ b₂ z : ℂ) :
    hypergeometric1F2 0 b₁ b₂ z = 1 := by
  rw [hypergeometric1F2_def, tsum_eq_single 0]
  · simp
  · intro n hn; simp [ascPochhammer_ne_zero_eval_zero ℂ hn]

/-- Lower-parameter symmetry
`Complex.hypergeometric1F2 a b₁ b₂ z = Complex.hypergeometric1F2 a b₂ b₁ z`. -/
theorem hypergeometric1F2_symm_lower (a b₁ b₂ z : ℂ) :
    hypergeometric1F2 a b₁ b₂ z = hypergeometric1F2 a b₂ b₁ z := by
  simp_rw [hypergeometric1F2_def,
    mul_comm ((ascPochhammer ℂ _).eval b₁) ((ascPochhammer ℂ _).eval b₂)]

private lemma regularizedHGFunCoeff_one_two (a b₁ b₂ : ℂ) (n : ℕ) :
    regularizedHGFunCoeff {a} {b₁, b₂} n =
      (ascPochhammer ℂ n).eval a / (n ! * (Gamma (b₁ + n) * Gamma (b₂ + n))) := by
  simp [regularizedHGFunCoeff]

private lemma Gamma_mul_regularizedHGFunCoeff_one_two (a : ℂ) {b₁ b₂ : ℂ}
    (hb₁ : ∀ n : ℕ, b₁ + n ≠ 0) (hb₂ : ∀ n : ℕ, b₂ + n ≠ 0) (n : ℕ) :
    Gamma b₁ * Gamma b₂ * regularizedHGFunCoeff {a} {b₁, b₂} n =
      (ascPochhammer ℂ n).eval a /
        ((ascPochhammer ℂ n).eval b₁ * (ascPochhammer ℂ n).eval b₂ * (n ! : ℂ)) := by
  have hb₁' : ∀ k : ℕ, b₁ ≠ -k := fun k hk ↦ hb₁ k (by linear_combination hk)
  have hb₂' : ∀ k : ℕ, b₂ ≠ -k := fun k hk ↦ hb₂ k (by linear_combination hk)
  have hΓ₁ : Gamma b₁ ≠ 0 := Gamma_ne_zero hb₁'
  have hΓ₂ : Gamma b₂ ≠ 0 := Gamma_ne_zero hb₂'
  have hb₁n : Gamma (b₁ + n) = (ascPochhammer ℂ n).eval b₁ * Gamma b₁ :=
    (div_eq_iff hΓ₁).mp (Gamma_add_nat_div_Gamma_eq (n := n) b₁ hb₁')
  have hb₂n : Gamma (b₂ + n) = (ascPochhammer ℂ n).eval b₂ * Gamma b₂ :=
    (div_eq_iff hΓ₂).mp (Gamma_add_nat_div_Gamma_eq (n := n) b₂ hb₂')
  rw [regularizedHGFunCoeff_one_two, hb₁n, hb₂n]
  field_simp [hΓ₁, hΓ₂]

/-- When `b₁ + n ≠ 0` and `b₂ + n ≠ 0` for all `n : ℕ`, the defining power series converges to
`Complex.hypergeometric1F2 a b₁ b₂ z`. -/
theorem hasSum_hypergeometric1F2 (a : ℂ) {b₁ b₂ : ℂ}
    (hb₁ : ∀ n : ℕ, b₁ + n ≠ 0) (hb₂ : ∀ n : ℕ, b₂ + n ≠ 0) (z : ℂ) :
    HasSum (fun n : ℕ ↦ (ascPochhammer ℂ n).eval a /
      ((ascPochhammer ℂ n).eval b₁ * (ascPochhammer ℂ n).eval b₂ * (n ! : ℂ)) * z ^ n)
      (hypergeometric1F2 a b₁ b₂ z) := by
  have hreg := ((hasSum_regularizedHGFun (a := {a}) (b := {b₁, b₂}) (by simp) z).mul_left
    (Gamma b₁ * Gamma b₂)).congr_fun fun n ↦ by
      rw [← mul_assoc, Gamma_mul_regularizedHGFunCoeff_one_two a hb₁ hb₂ n]
  rw [hypergeometric1F2_def]
  exact hreg.summable.hasSum

/-- Gamma bridge
`Complex.hypergeometric1F2 a b₁ b₂ z =`
`Complex.Gamma b₁ * Complex.Gamma b₂ * Complex.regularizedHGFun {a} {b₁, b₂} z`
whenever `b₁ + n ≠ 0` and `b₂ + n ≠ 0` for all `n : ℕ`. -/
theorem hypergeometric1F2_eq_Gamma_mul_regularizedHGFun (a : ℂ) {b₁ b₂ : ℂ}
    (hb₁ : ∀ n : ℕ, b₁ + n ≠ 0) (hb₂ : ∀ n : ℕ, b₂ + n ≠ 0) (z : ℂ) :
    hypergeometric1F2 a b₁ b₂ z = Gamma b₁ * Gamma b₂ * regularizedHGFun {a} {b₁, b₂} z :=
  (hasSum_hypergeometric1F2 a hb₁ hb₂ z).unique
    (((hasSum_regularizedHGFun (a := {a}) (b := {b₁, b₂}) (by simp) z).mul_left
      (Gamma b₁ * Gamma b₂)).congr_fun fun n ↦ by
        rw [← mul_assoc, Gamma_mul_regularizedHGFunCoeff_one_two a hb₁ hb₂ n])

/-- `Complex.hypergeometric1F2 a b₁ b₂` is entire on `ℂ` whenever `b₁ + n ≠ 0` and `b₂ + n ≠ 0`
for all `n : ℕ`. -/
theorem analyticOnNhd_hypergeometric1F2 (a : ℂ) {b₁ b₂ : ℂ}
    (hb₁ : ∀ n : ℕ, b₁ + n ≠ 0) (hb₂ : ∀ n : ℕ, b₂ + n ≠ 0) :
    AnalyticOnNhd ℂ (hypergeometric1F2 a b₁ b₂) Set.univ := by
  rw [funext (hypergeometric1F2_eq_Gamma_mul_regularizedHGFun a hb₁ hb₂)]
  exact analyticOnNhd_const.mul (analyticOnNhd_regularizedHGFun_of_card_le (by simp))

private lemma mul_succ_regularizedHGFunCoeff_one_two (a b₁ b₂ : ℂ) (n : ℕ) :
    ((n : ℂ) + 1) * regularizedHGFunCoeff {a} {b₁, b₂} (n + 1) =
      a * regularizedHGFunCoeff {a + 1} {b₁ + 1, b₂ + 1} n := by
  rw [regularizedHGFunCoeff_one_two, regularizedHGFunCoeff_one_two,
    eval_ascPochhammer_succ_left, Nat.factorial_succ, Nat.cast_succ,
    show b₁ + ((n : ℂ) + 1) = b₁ + 1 + n by ring,
    show b₂ + ((n : ℂ) + 1) = b₂ + 1 + n by ring]
  have hn1 : ((n : ℂ) + 1) ≠ 0 := by norm_cast
  push_cast
  field_simp [hn1]

private lemma hasDerivAt_regularizedHGFun_one_two (a b₁ b₂ z : ℂ) :
    HasDerivAt (regularizedHGFun {a} {b₁, b₂})
      (a * regularizedHGFun {a + 1} {b₁ + 1, b₂ + 1} z) z := by
  have hdiff :=
    (analyticOnNhd_regularizedHGFun_of_card_le (a := {a}) (b := {b₁, b₂}) (by simp) z
      (Set.mem_univ z)).differentiableAt
  have hd := hasSum_deriv_regularizedHGFun (a := {a}) (b := {b₁, b₂}) (by simp) z
  have hrhs :=
    (hasSum_regularizedHGFun (a := {a + 1}) (b := {b₁ + 1, b₂ + 1}) (by simp) z).mul_left a
  have hval : deriv (regularizedHGFun {a} {b₁, b₂}) z =
      a * regularizedHGFun {a + 1} {b₁ + 1, b₂ + 1} z :=
    hd.unique (hrhs.congr_fun fun n ↦ by
      rw [← mul_assoc, mul_succ_regularizedHGFunCoeff_one_two])
  exact hval ▸ hdiff.hasDerivAt

/-- Derivative of `Complex.hypergeometric1F2 a b₁ b₂` in `HasDerivAt` form when
`b₁ + n ≠ 0` and `b₂ + n ≠ 0` for all `n : ℕ`. -/
theorem hasDerivAt_hypergeometric1F2 (a : ℂ) {b₁ b₂ : ℂ}
    (hb₁ : ∀ n : ℕ, b₁ + n ≠ 0) (hb₂ : ∀ n : ℕ, b₂ + n ≠ 0) (z : ℂ) :
    HasDerivAt (hypergeometric1F2 a b₁ b₂)
      (a / (b₁ * b₂) * hypergeometric1F2 (a + 1) (b₁ + 1) (b₂ + 1) z) z := by
  have hb₁0 : b₁ ≠ 0 := by simpa using hb₁ 0
  have hb₂0 : b₂ ≠ 0 := by simpa using hb₂ 0
  have hb₁1 : ∀ n : ℕ, b₁ + 1 + n ≠ 0 := fun n ↦ by
    simpa [add_assoc, Nat.cast_succ, add_comm (1 : ℂ)] using hb₁ (n + 1)
  have hb₂1 : ∀ n : ℕ, b₂ + 1 + n ≠ 0 := fun n ↦ by
    simpa [add_assoc, Nat.cast_succ, add_comm (1 : ℂ)] using hb₂ (n + 1)
  rw [funext (hypergeometric1F2_eq_Gamma_mul_regularizedHGFun a hb₁ hb₂)]
  refine ((hasDerivAt_regularizedHGFun_one_two a b₁ b₂ z).const_mul
    (Gamma b₁ * Gamma b₂)).congr_deriv ?_
  rw [hypergeometric1F2_eq_Gamma_mul_regularizedHGFun (a + 1) hb₁1 hb₂1 z,
    Gamma_add_one b₁ hb₁0, Gamma_add_one b₂ hb₂0]
  field_simp [hb₁0, hb₂0]

/-- Derivative formula
`deriv (Complex.hypergeometric1F2 a b₁ b₂) z =`
`a / (b₁ * b₂) * Complex.hypergeometric1F2 (a + 1) (b₁ + 1) (b₂ + 1) z`
when `b₁ + n ≠ 0` and `b₂ + n ≠ 0` for all `n : ℕ`. -/
theorem deriv_hypergeometric1F2 (a : ℂ) {b₁ b₂ : ℂ}
    (hb₁ : ∀ n : ℕ, b₁ + n ≠ 0) (hb₂ : ∀ n : ℕ, b₂ + n ≠ 0) (z : ℂ) :
    deriv (hypergeometric1F2 a b₁ b₂) z =
      a / (b₁ * b₂) * hypergeometric1F2 (a + 1) (b₁ + 1) (b₂ + 1) z :=
  (hasDerivAt_hypergeometric1F2 a hb₁ hb₂ z).deriv

end Complex

namespace Real

/-! ### Real Generalized Hypergeometric Function `₁F₂` -/

/-- Real generalized hypergeometric function
`₁F₂(a; b₁, b₂; x) = Re(Complex.hypergeometric1F2 a b₁ b₂ x)`. -/
def hypergeometric1F2 (a b₁ b₂ x : ℝ) : ℝ :=
  (Complex.hypergeometric1F2 (a : ℂ) (b₁ : ℂ) (b₂ : ℂ) (x : ℂ)).re

/-- Defining formula for `Real.hypergeometric1F2`. -/
theorem hypergeometric1F2_def (a b₁ b₂ x : ℝ) :
    hypergeometric1F2 a b₁ b₂ x =
      (Complex.hypergeometric1F2 (a : ℂ) (b₁ : ℂ) (b₂ : ℂ) (x : ℂ)).re :=
  (rfl)

/-- Every real-parameter, real-argument value of `Complex.hypergeometric1F2` is real and
coincides with `(Real.hypergeometric1F2 a b₁ b₂ x : ℂ)`. -/
theorem complex_hypergeometric1F2_ofReal (a b₁ b₂ x : ℝ) :
    Complex.hypergeometric1F2 (a : ℂ) (b₁ : ℂ) (b₂ : ℂ) (x : ℂ) =
      (hypergeometric1F2 a b₁ b₂ x : ℂ) := by
  have hterm :
      (fun n : ℕ ↦ (ascPochhammer ℂ n).eval (a : ℂ) /
        ((ascPochhammer ℂ n).eval (b₁ : ℂ) * (ascPochhammer ℂ n).eval (b₂ : ℂ) *
          (n ! : ℂ)) * (x : ℂ) ^ n) =
      fun n : ℕ ↦ ((((ascPochhammer ℝ n).eval a /
        ((ascPochhammer ℝ n).eval b₁ * (ascPochhammer ℝ n).eval b₂ *
          (n ! : ℝ)) * x ^ n : ℝ)) : ℂ) := by
    ext n
    simp [ofReal_ascPochhammer_eval]
  have heq : Complex.hypergeometric1F2 (a : ℂ) (b₁ : ℂ) (b₂ : ℂ) (x : ℂ) =
      ((∑' n : ℕ, (ascPochhammer ℝ n).eval a /
        ((ascPochhammer ℝ n).eval b₁ * (ascPochhammer ℝ n).eval b₂ *
          (n ! : ℝ)) * x ^ n : ℝ) : ℂ) := by
    rw [Complex.hypergeometric1F2_def, hterm, Complex.ofReal_tsum]
  rw [hypergeometric1F2_def, heq, Complex.ofReal_re]

/-- Origin evaluation `Real.hypergeometric1F2 a b₁ b₂ 0 = 1`. -/
@[simp, grind =]
theorem hypergeometric1F2_zero_right (a b₁ b₂ : ℝ) : hypergeometric1F2 a b₁ b₂ 0 = 1 := by
  simp [hypergeometric1F2_def]

/-- Zero upper-parameter evaluation `Real.hypergeometric1F2 0 b₁ b₂ x = 1`. -/
@[simp, grind =]
theorem hypergeometric1F2_zero_left (b₁ b₂ x : ℝ) : hypergeometric1F2 0 b₁ b₂ x = 1 := by
  simp [hypergeometric1F2_def]

/-- Lower-parameter symmetry
`Real.hypergeometric1F2 a b₁ b₂ x = Real.hypergeometric1F2 a b₂ b₁ x`. -/
theorem hypergeometric1F2_symm_lower (a b₁ b₂ x : ℝ) :
    hypergeometric1F2 a b₁ b₂ x = hypergeometric1F2 a b₂ b₁ x := by
  rw [hypergeometric1F2_def, Complex.hypergeometric1F2_symm_lower, hypergeometric1F2_def]

/-- When `b₁ + n ≠ 0` and `b₂ + n ≠ 0` for all `n : ℕ`, the defining power series converges to
`Real.hypergeometric1F2 a b₁ b₂ x`. -/
theorem hasSum_hypergeometric1F2 (a : ℝ) {b₁ b₂ : ℝ}
    (hb₁ : ∀ n : ℕ, b₁ + n ≠ 0) (hb₂ : ∀ n : ℕ, b₂ + n ≠ 0) (x : ℝ) :
    HasSum (fun n : ℕ ↦ (ascPochhammer ℝ n).eval a /
      ((ascPochhammer ℝ n).eval b₁ * (ascPochhammer ℝ n).eval b₂ * (n ! : ℝ)) * x ^ n)
      (hypergeometric1F2 a b₁ b₂ x) := by
  have hC := Complex.hasSum_hypergeometric1F2 (a : ℂ)
    (ofReal_add_natCast_ne_zero hb₁) (ofReal_add_natCast_ne_zero hb₂) (x : ℂ)
  refine (Complex.hasSum_re hC).congr_fun fun n ↦ ?_
  have heq : (ascPochhammer ℂ n).eval (a : ℂ) /
      ((ascPochhammer ℂ n).eval (b₁ : ℂ) * (ascPochhammer ℂ n).eval (b₂ : ℂ) *
        (n ! : ℂ)) * (x : ℂ) ^ n =
      (((ascPochhammer ℝ n).eval a /
        ((ascPochhammer ℝ n).eval b₁ * (ascPochhammer ℝ n).eval b₂ *
          (n ! : ℝ)) * x ^ n : ℝ) : ℂ) := by
    push_cast [ofReal_ascPochhammer_eval]
    rfl
  rw [heq, Complex.ofReal_re]

/-- Derivative of `Real.hypergeometric1F2 a b₁ b₂` in `HasDerivAt` form when
`b₁ + n ≠ 0` and `b₂ + n ≠ 0` for all `n : ℕ`. -/
theorem hasDerivAt_hypergeometric1F2 (a : ℝ) {b₁ b₂ : ℝ}
    (hb₁ : ∀ n : ℕ, b₁ + n ≠ 0) (hb₂ : ∀ n : ℕ, b₂ + n ≠ 0) (x : ℝ) :
    HasDerivAt (hypergeometric1F2 a b₁ b₂)
      (a / (b₁ * b₂) * hypergeometric1F2 (a + 1) (b₁ + 1) (b₂ + 1) x) x := by
  have hc : HasDerivAt (fun t : ℝ ↦ Complex.hypergeometric1F2 (a : ℂ) (b₁ : ℂ) (b₂ : ℂ) (t : ℂ))
      ((a : ℂ) / ((b₁ : ℂ) * (b₂ : ℂ)) *
        Complex.hypergeometric1F2 ((a : ℂ) + 1) ((b₁ : ℂ) + 1) ((b₂ : ℂ) + 1) (x : ℂ)) x := by
    simpa [mul_one] using
      (Complex.hasDerivAt_hypergeometric1F2 (a : ℂ)
        (ofReal_add_natCast_ne_zero hb₁) (ofReal_add_natCast_ne_zero hb₂) (x : ℂ)).comp_ofReal
  refine (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hc).congr_deriv ?_
  change (((a : ℂ) / ((b₁ : ℂ) * (b₂ : ℂ)) *
    Complex.hypergeometric1F2 ((a : ℂ) + 1) ((b₁ : ℂ) + 1) ((b₂ : ℂ) + 1) (x : ℂ)).re) = _
  rw [← Complex.ofReal_one, ← Complex.ofReal_add, ← Complex.ofReal_add, ← Complex.ofReal_add,
    complex_hypergeometric1F2_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_div,
    ← Complex.ofReal_mul, Complex.ofReal_re]

/-- Derivative formula
`deriv (Real.hypergeometric1F2 a b₁ b₂) x =`
`a / (b₁ * b₂) * Real.hypergeometric1F2 (a + 1) (b₁ + 1) (b₂ + 1) x`
when `b₁ + n ≠ 0` and `b₂ + n ≠ 0` for all `n : ℕ`. -/
theorem deriv_hypergeometric1F2 (a : ℝ) {b₁ b₂ : ℝ}
    (hb₁ : ∀ n : ℕ, b₁ + n ≠ 0) (hb₂ : ∀ n : ℕ, b₂ + n ≠ 0) (x : ℝ) :
    deriv (hypergeometric1F2 a b₁ b₂) x =
      a / (b₁ * b₂) * hypergeometric1F2 (a + 1) (b₁ + 1) (b₂ + 1) x :=
  (hasDerivAt_hypergeometric1F2 a hb₁ hb₂ x).deriv

/-- `Real.hypergeometric1F2 a b₁ b₂` is `C^∞`-smooth on `ℝ` whenever `b₁ + n ≠ 0` and
`b₂ + n ≠ 0` for all `n : ℕ`. -/
theorem contDiff_hypergeometric1F2 (a : ℝ) {b₁ b₂ : ℝ}
    (hb₁ : ∀ n : ℕ, b₁ + n ≠ 0) (hb₂ : ∀ n : ℕ, b₂ + n ≠ 0) :
    ContDiff ℝ ∞ (hypergeometric1F2 a b₁ b₂) := by
  have hc : ContDiff ℝ ∞ (Complex.hypergeometric1F2 (a : ℂ) (b₁ : ℂ) (b₂ : ℂ)) :=
    ((Complex.analyticOnNhd_hypergeometric1F2 (a : ℂ)
      (ofReal_add_natCast_ne_zero hb₁) (ofReal_add_natCast_ne_zero hb₂)).contDiff
      (n := ∞)).restrict_scalars ℝ
  exact Complex.reCLM.contDiff.comp (hc.comp Complex.ofRealCLM.contDiff)

/-- `Real.hypergeometric1F2 a b₁ b₂` is continuous on `ℝ` whenever `b₁ + n ≠ 0` and
`b₂ + n ≠ 0` for all `n : ℕ`. -/
theorem continuous_hypergeometric1F2 (a : ℝ) {b₁ b₂ : ℝ}
    (hb₁ : ∀ n : ℕ, b₁ + n ≠ 0) (hb₂ : ∀ n : ℕ, b₂ + n ≠ 0) :
    Continuous (hypergeometric1F2 a b₁ b₂) :=
  (contDiff_hypergeometric1F2 a hb₁ hb₂).continuous

/-- Strict positivity `0 < Real.hypergeometric1F2 a b₁ b₂ x` for `0 ≤ a`, `0 < b₁`, `0 < b₂`,
and `0 ≤ x`. -/
theorem hypergeometric1F2_pos_of_nonneg {a b₁ b₂ x : ℝ}
    (ha : 0 ≤ a) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hx : 0 ≤ x) :
    0 < hypergeometric1F2 a b₁ b₂ x := by
  have hsum := hasSum_hypergeometric1F2 a
    (add_natCast_ne_zero_of_pos hb₁) (add_natCast_ne_zero_of_pos hb₂) x
  have hle := le_hasSum hsum 0 fun n _ ↦ by
    have ha_nn : 0 ≤ (ascPochhammer ℝ n).eval a := ascPochhammer_eval_nonneg_of_nonneg ha n
    have hb₁_pos : 0 < (ascPochhammer ℝ n).eval b₁ := ascPochhammer_pos n b₁ hb₁
    have hb₂_pos : 0 < (ascPochhammer ℝ n).eval b₂ := ascPochhammer_pos n b₂ hb₂
    positivity
  simp only [ascPochhammer_zero, eval_one, Nat.factorial_zero, Nat.cast_one, mul_one, div_one,
    pow_zero] at hle
  linarith

/-- Strict monotonicity of `Real.hypergeometric1F2 a b₁ b₂` on `[0, ∞)` when `0 < a`, `0 < b₁`,
and `0 < b₂`. -/
theorem hypergeometric1F2_strictMonoOn_of_pos {a b₁ b₂ : ℝ}
    (ha : 0 < a) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) :
    StrictMonoOn (hypergeometric1F2 a b₁ b₂) (Set.Ici 0) := by
  have hb₁' := add_natCast_ne_zero_of_pos hb₁
  have hb₂' := add_natCast_ne_zero_of_pos hb₂
  refine strictMonoOn_of_deriv_pos (convex_Ici 0)
    (continuous_hypergeometric1F2 a hb₁' hb₂').continuousOn fun x hx ↦ ?_
  rw [interior_Ici] at hx
  rw [deriv_hypergeometric1F2 a hb₁' hb₂' x]
  have hpos := hypergeometric1F2_pos_of_nonneg (a := a + 1) (b₁ := b₁ + 1) (b₂ := b₂ + 1)
    (by linarith) (by linarith) (by linarith) hx.le
  positivity

/-! ### Power-Hypergeometric Kernel, Second-Order ODE, and Volterra Integral -/

/-- Power-weighted subtracted generalized hypergeometric kernel
`g(x) = x ^ β * (₁F₂(1; (β + 1) / 2, (β + 2) / 2; k ^ 2 * x ^ 2 / 4) - 1)`. -/
def hypergeometricPowerSubOne (β k x : ℝ) : ℝ :=
  x ^ β * (hypergeometric1F2 1 ((β + 1) / 2) ((β + 2) / 2) (k ^ 2 * x ^ 2 / 4) - 1)

/-- Defining formula for `Real.hypergeometricPowerSubOne`. -/
theorem hypergeometricPowerSubOne_def (β k x : ℝ) :
    hypergeometricPowerSubOne β k x =
      x ^ β * (hypergeometric1F2 1 ((β + 1) / 2) ((β + 2) / 2) (k ^ 2 * x ^ 2 / 4) - 1) :=
  (rfl)

/-- Origin evaluation `Real.hypergeometricPowerSubOne β k 0 = 0`. -/
@[simp, grind =]
theorem hypergeometricPowerSubOne_zero (β k : ℝ) : hypergeometricPowerSubOne β k 0 = 0 := by
  simp [hypergeometricPowerSubOne_def]

private def powerKernelHG (β w : ℝ) : ℝ :=
  hypergeometric1F2 1 ((β + 1) / 2) ((β + 2) / 2) w

private def powerKernelCoeff (β : ℝ) (n : ℕ) : ℝ :=
  ((ascPochhammer ℝ n).eval ((β + 1) / 2) * (ascPochhammer ℝ n).eval ((β + 2) / 2))⁻¹

private lemma powerKernelHG_hb₁ {β : ℝ} (hβ : -1 < β) (n : ℕ) :
    (β + 1) / 2 + (n : ℝ) ≠ 0 :=
  add_natCast_ne_zero_of_pos (by linarith) n

private lemma powerKernelHG_hb₂ {β : ℝ} (hβ : -1 < β) (n : ℕ) :
    (β + 2) / 2 + (n : ℝ) ≠ 0 :=
  add_natCast_ne_zero_of_pos (by linarith) n

private lemma hasSum_powerKernelHG {β : ℝ} (hβ : -1 < β) (w : ℝ) :
    HasSum (fun n : ℕ ↦ powerKernelCoeff β n * w ^ n) (powerKernelHG β w) := by
  refine (hasSum_hypergeometric1F2 1 (powerKernelHG_hb₁ hβ) (powerKernelHG_hb₂ hβ) w).congr_fun
    fun n ↦ ?_
  have hn_ne : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  rw [eval_ascPochhammer_one]
  dsimp only [powerKernelCoeff]
  field_simp [hn_ne]

private lemma powerKernelCoeff_succ_eq {β : ℝ} (hβ : -1 < β) (n : ℕ) :
    powerKernelCoeff β (n + 1) = 4 / ((β + 1) * (β + 2)) * powerKernelCoeff (β + 2) n := by
  have h1 : β + 1 ≠ 0 := by linarith
  have h2 : β + 2 ≠ 0 := by linarith
  dsimp only [powerKernelCoeff]
  rw [eval_ascPochhammer_succ_left, eval_ascPochhammer_succ_left,
    show ((β + 1) / 2 : ℝ) + 1 = (β + 2 + 1) / 2 by ring,
    show ((β + 2) / 2 : ℝ) + 1 = (β + 2 + 2) / 2 by ring]
  field_simp [h1, h2]
  norm_num

private lemma powerKernelCoeff_succ_mul_eq {β : ℝ} (hβ : -1 < β) (n : ℕ) :
    (β + 2 * ((n : ℝ) + 1)) * powerKernelCoeff β (n + 1) =
      4 / (β + 1) * powerKernelCoeff (β + 1) n := by
  have hβ1 : β + 1 ≠ 0 := by linarith
  have hlin_ne : β + 2 * ((n : ℝ) + 1) ≠ 0 := by linarith
  dsimp only [powerKernelCoeff]
  rw [eval_ascPochhammer_succ_left n ((β + 1) / 2),
    ascPochhammer_succ_eval n ((β + 2) / 2),
    show ((β + 1) / 2 : ℝ) + 1 = (β + 1 + 2) / 2 by ring,
    show ((β + 2) / 2 : ℝ) = (β + 1 + 1) / 2 by ring,
    show (β + 1 + 1) / 2 + (n : ℝ) = (β + 2 * ((n : ℝ) + 1)) / 2 by ring]
  field_simp [hβ1, hlin_ne]
  norm_num

private lemma hasSum_deriv_powerKernelHG {β : ℝ} (hβ : -1 < β) (w : ℝ) :
    HasSum (fun n : ℕ ↦ ((n : ℝ) + 1) * powerKernelCoeff β (n + 1) * w ^ n)
      (deriv (powerKernelHG β) w) := by
  have hb₁1 : ∀ n : ℕ, ((β + 1) / 2 + 1) + (n : ℝ) ≠ 0 :=
    fun n ↦ add_natCast_ne_zero_of_pos (by linarith) n
  have hb₂1 : ∀ n : ℕ, ((β + 2) / 2 + 1) + (n : ℝ) ≠ 0 :=
    fun n ↦ add_natCast_ne_zero_of_pos (by linarith) n
  have hsum := (hasSum_hypergeometric1F2 (1 + 1) hb₁1 hb₂1 w).mul_left
    (1 / (((β + 1) / 2) * ((β + 2) / 2)))
  have hd : deriv (powerKernelHG β) w =
      1 / (((β + 1) / 2) * ((β + 2) / 2)) *
        hypergeometric1F2 (1 + 1) ((β + 1) / 2 + 1) ((β + 2) / 2 + 1) w :=
    deriv_hypergeometric1F2 1 (powerKernelHG_hb₁ hβ) (powerKernelHG_hb₂ hβ) w
  rw [← hd] at hsum
  refine hsum.congr_fun fun n ↦ ?_
  have hn_ne : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  rw [show (1 + 1 : ℝ) = 2 by norm_num, eval_ascPochhammer_two, Nat.factorial_succ,
    Nat.cast_mul, Nat.cast_succ]
  dsimp only [powerKernelCoeff]
  rw [eval_ascPochhammer_succ_left n ((β + 1) / 2),
    eval_ascPochhammer_succ_left n ((β + 2) / 2)]
  field_simp [hn_ne]

private lemma powerKernelHG_sub_one {β : ℝ} (hβ : -1 < β) (w : ℝ) :
    powerKernelHG β w - 1 = 4 * w / ((β + 1) * (β + 2)) * powerKernelHG (β + 2) w := by
  have hshift := (hasSum_nat_add_iff' 1).mpr (hasSum_powerKernelHG hβ w)
  have h0 : powerKernelCoeff β 0 = 1 := by simp [powerKernelCoeff]
  simp only [range_one, sum_singleton, h0, pow_zero, mul_one] at hshift
  have hrhs := (hasSum_powerKernelHG (by linarith : -1 < β + 2) w).mul_left
    (4 * w / ((β + 1) * (β + 2)))
  refine hshift.unique (hrhs.congr_fun fun n ↦ ?_)
  rw [powerKernelCoeff_succ_eq hβ n, pow_succ]
  ring

private lemma powerKernelHG_contiguous {β : ℝ} (hβ : -1 < β) (w : ℝ) :
    β * powerKernelHG β w + 2 * w * deriv (powerKernelHG β) w =
      β + 4 * w / (β + 1) * powerKernelHG (β + 1) w := by
  have hshift := ((hasSum_nat_add_iff' 1).mpr (hasSum_powerKernelHG hβ w)).mul_left β
  have h0 : powerKernelCoeff β 0 = 1 := by simp [powerKernelCoeff]
  simp only [range_one, sum_singleton, h0, pow_zero, mul_one] at hshift
  have hderiv := ((hasSum_deriv_powerKernelHG hβ w).mul_left w).mul_left 2
  have hrhs := (hasSum_powerKernelHG (by linarith : -1 < β + 1) w).mul_left
    (4 * w / (β + 1))
  have heq : β * (powerKernelHG β w - 1) + 2 * (w * deriv (powerKernelHG β) w) =
      4 * w / (β + 1) * powerKernelHG (β + 1) w := by
    refine (hshift.add hderiv).unique (hrhs.congr_fun fun n ↦ ?_)
    have hcoeff := powerKernelCoeff_succ_mul_eq hβ n
    calc β * (powerKernelCoeff β (n + 1) * w ^ (n + 1)) +
          2 * (w * (((n : ℝ) + 1) * powerKernelCoeff β (n + 1) * w ^ n))
        = ((β + 2 * ((n : ℝ) + 1)) * powerKernelCoeff β (n + 1)) * w ^ (n + 1) := by
          rw [pow_succ]; ring
      _ = (4 / (β + 1) * powerKernelCoeff (β + 1) n) * w ^ (n + 1) := by rw [hcoeff]
      _ = 4 * w / (β + 1) * (powerKernelCoeff (β + 1) n * w ^ n) := by rw [pow_succ]; ring
  linear_combination heq

private lemma hypergeometricPowerSubOne_eq_of_pos {β : ℝ} (hβ : -1 < β) (k : ℝ)
    {x : ℝ} (hx : 0 < x) :
    hypergeometricPowerSubOne β k x =
      k ^ 2 / ((β + 1) * (β + 2)) * x ^ (β + 2) *
        powerKernelHG (β + 2) (k ^ 2 * x ^ 2 / 4) := by
  rw [hypergeometricPowerSubOne_def]
  change x ^ β * (powerKernelHG β (k ^ 2 * x ^ 2 / 4) - 1) = _
  rw [powerKernelHG_sub_one hβ]
  have hx2 : x ^ β * x ^ 2 = x ^ (β + 2) := by
    rw [← Real.rpow_two x, ← Real.rpow_add hx]
  calc x ^ β * (4 * (k ^ 2 * x ^ 2 / 4) / ((β + 1) * (β + 2)) *
          powerKernelHG (β + 2) (k ^ 2 * x ^ 2 / 4))
      = k ^ 2 / ((β + 1) * (β + 2)) * (x ^ β * x ^ 2) *
          powerKernelHG (β + 2) (k ^ 2 * x ^ 2 / 4) := by ring
    _ = k ^ 2 / ((β + 1) * (β + 2)) * x ^ (β + 2) *
          powerKernelHG (β + 2) (k ^ 2 * x ^ 2 / 4) := by rw [hx2]

private lemma hasDerivAt_powerKernelHG_comp {β : ℝ} (hβ : -1 < β) (k x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ powerKernelHG β (k ^ 2 * t ^ 2 / 4))
      (deriv (powerKernelHG β) (k ^ 2 * x ^ 2 / 4) * (k ^ 2 * x / 2)) x := by
  have hw : HasDerivAt (fun t : ℝ ↦ k ^ 2 * t ^ 2 / 4) (k ^ 2 * x / 2) x := by
    have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x := by
      simpa using hasDerivAt_pow 2 x
    exact ((hsq.const_mul (k ^ 2)).div_const 4).congr_deriv (by ring)
  have hF : HasDerivAt (powerKernelHG β) (deriv (powerKernelHG β) (k ^ 2 * x ^ 2 / 4))
      (k ^ 2 * x ^ 2 / 4) :=
    (hasDerivAt_hypergeometric1F2 1 (powerKernelHG_hb₁ hβ) (powerKernelHG_hb₂ hβ)
      (k ^ 2 * x ^ 2 / 4)).differentiableAt.hasDerivAt
  exact hF.comp x hw

/-- First derivative of `Real.hypergeometricPowerSubOne β k` on `(0, ∞)`:
`g'(x) = k ^ 2 / (β + 1) * x ^ (β + 1) * ₁F₂(1; (β + 2) / 2, (β + 3) / 2; k ^ 2 * x ^ 2 / 4)`. -/
theorem hasDerivAt_hypergeometricPowerSubOne_of_pos {β k x : ℝ}
    (hβ₁ : -1 < β) (_hβ₀ : β < 0) (_hk : 0 < k) (hx : 0 < x) :
    HasDerivAt (hypergeometricPowerSubOne β k)
      (k ^ 2 / (β + 1) * x ^ (β + 1) *
        hypergeometric1F2 1 ((β + 2) / 2) ((β + 3) / 2) (k ^ 2 * x ^ 2 / 4)) x := by
  have hpow : HasDerivAt (fun t : ℝ ↦ t ^ β) (β * x ^ (β - 1)) x :=
    Real.hasDerivAt_rpow_const (Or.inl hx.ne')
  have hF := (hasDerivAt_powerKernelHG_comp hβ₁ k x).sub_const 1
  refine (hpow.mul hF).congr_deriv ?_
  set w : ℝ := k ^ 2 * x ^ 2 / 4
  have hcontig := powerKernelHG_contiguous hβ₁ w
  have hx1 : x ^ β = x ^ (β - 1) * x := by
    calc x ^ β = x ^ ((β - 1) + 1) := by ring_nf
      _ = x ^ (β - 1) * x ^ (1 : ℝ) := Real.rpow_add hx _ _
      _ = x ^ (β - 1) * x := by rw [Real.rpow_one]
  have hx2 : x ^ (β - 1) * x ^ 2 = x ^ (β + 1) := by
    rw [← Real.rpow_two x, ← Real.rpow_add hx]
    ring_nf
  have h1 : ((β + 1 + 1) / 2 : ℝ) = (β + 2) / 2 := by ring
  have h2 : ((β + 1 + 2) / 2 : ℝ) = (β + 3) / 2 := by ring
  calc β * x ^ (β - 1) * (powerKernelHG β w - 1) +
        x ^ β * (deriv (powerKernelHG β) w * (k ^ 2 * x / 2))
      = x ^ (β - 1) * (β * powerKernelHG β w + 2 * w * deriv (powerKernelHG β) w - β) := by
        rw [hx1]
        dsimp only [w]
        ring
    _ = x ^ (β - 1) * (4 * w / (β + 1) * powerKernelHG (β + 1) w) := by
        rw [hcontig, add_sub_cancel_left]
    _ = k ^ 2 / (β + 1) * (x ^ (β - 1) * x ^ 2) * powerKernelHG (β + 1) w := by
        dsimp only [w]
        ring
    _ = k ^ 2 / (β + 1) * x ^ (β + 1) *
          hypergeometric1F2 1 ((β + 2) / 2) ((β + 3) / 2) w := by
        rw [hx2]
        dsimp only [powerKernelHG]
        rw [h1, h2]

/-- First-derivative formula for `Real.hypergeometricPowerSubOne β k` on `(0, ∞)`. -/
theorem deriv_hypergeometricPowerSubOne_of_pos {β k x : ℝ}
    (hβ₁ : -1 < β) (hβ₀ : β < 0) (hk : 0 < k) (hx : 0 < x) :
    deriv (hypergeometricPowerSubOne β k) x =
      k ^ 2 / (β + 1) * x ^ (β + 1) *
        hypergeometric1F2 1 ((β + 2) / 2) ((β + 3) / 2) (k ^ 2 * x ^ 2 / 4) :=
  (hasDerivAt_hypergeometricPowerSubOne_of_pos hβ₁ hβ₀ hk hx).deriv

/-- Second derivative of `Real.hypergeometricPowerSubOne β k` on `(0, ∞)`:
`g''(x) = k ^ 2 * g(x) + k ^ 2 * x ^ β`. -/
theorem hasDerivAt_deriv_hypergeometricPowerSubOne_of_pos {β k x : ℝ}
    (hβ₁ : -1 < β) (hβ₀ : β < 0) (hk : 0 < k) (hx : 0 < x) :
    HasDerivAt (deriv (hypergeometricPowerSubOne β k))
      (k ^ 2 * hypergeometricPowerSubOne β k x + k ^ 2 * x ^ β) x := by
  have heq : deriv (hypergeometricPowerSubOne β k) =ᶠ[𝓝 x]
      fun t : ℝ ↦ k ^ 2 / (β + 1) * (t ^ (β + 1) *
        powerKernelHG (β + 1) (k ^ 2 * t ^ 2 / 4)) := by
    filter_upwards [isOpen_Ioi.mem_nhds hx] with t ht
    rw [deriv_hypergeometricPowerSubOne_of_pos hβ₁ hβ₀ hk ht]
    dsimp only [powerKernelHG]
    rw [show ((β + 1 + 1) / 2 : ℝ) = (β + 2) / 2 by ring,
      show ((β + 1 + 2) / 2 : ℝ) = (β + 3) / 2 by ring]
    ring
  have hβ1 : -1 < β + 1 := by linarith
  have hβ1_ne : β + 1 ≠ 0 := by linarith
  have hβ2_ne : β + 2 ≠ 0 := by linarith
  have hpow : HasDerivAt (fun t : ℝ ↦ t ^ (β + 1)) ((β + 1) * x ^ β) x := by
    simpa [add_sub_cancel_right] using Real.hasDerivAt_rpow_const (p := β + 1) (Or.inl hx.ne')
  have hF := hasDerivAt_powerKernelHG_comp hβ1 k x
  refine ((hpow.mul hF).const_mul (k ^ 2 / (β + 1))).congr_of_eventuallyEq heq |>.congr_deriv ?_
  set w : ℝ := k ^ 2 * x ^ 2 / 4
  have hcontig := powerKernelHG_contiguous hβ1 w
  have hx1 : x ^ (β + 1) * x = x ^ β * x ^ 2 := by
    calc x ^ (β + 1) * x = x ^ (β + 1) * x ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = x ^ (β + 2) := by rw [← Real.rpow_add hx]; ring_nf
      _ = x ^ β * x ^ (2 : ℝ) := by rw [← Real.rpow_add hx]
      _ = x ^ β * x ^ 2 := by rw [Real.rpow_two]
  have hsub := hypergeometricPowerSubOne_eq_of_pos hβ₁ k hx
  calc k ^ 2 / (β + 1) * ((β + 1) * x ^ β * powerKernelHG (β + 1) w +
          x ^ (β + 1) * (deriv (powerKernelHG (β + 1)) w * (k ^ 2 * x / 2)))
      = k ^ 2 / (β + 1) * x ^ β *
          ((β + 1) * powerKernelHG (β + 1) w + 2 * w * deriv (powerKernelHG (β + 1)) w) := by
        have hmul : x ^ (β + 1) * (deriv (powerKernelHG (β + 1)) w * (k ^ 2 * x / 2)) =
            x ^ β * (2 * w * deriv (powerKernelHG (β + 1)) w) := by
          dsimp only [w]
          calc x ^ (β + 1) * (deriv (powerKernelHG (β + 1)) (k ^ 2 * x ^ 2 / 4) *
                (k ^ 2 * x / 2))
              = (x ^ (β + 1) * x) * (k ^ 2 / 2 *
                  deriv (powerKernelHG (β + 1)) (k ^ 2 * x ^ 2 / 4)) := by ring
            _ = (x ^ β * x ^ 2) * (k ^ 2 / 2 *
                  deriv (powerKernelHG (β + 1)) (k ^ 2 * x ^ 2 / 4)) := by rw [hx1]
            _ = x ^ β * (2 * (k ^ 2 * x ^ 2 / 4) *
                  deriv (powerKernelHG (β + 1)) (k ^ 2 * x ^ 2 / 4)) := by ring
        rw [hmul]
        ring
    _ = k ^ 2 / (β + 1) * x ^ β *
          ((β + 1) + 4 * w / (β + 2) * powerKernelHG (β + 2) w) := by
        rw [hcontig, show β + 1 + 1 = β + 2 by ring]
    _ = k ^ 2 * (k ^ 2 / ((β + 1) * (β + 2)) * x ^ (β + 2) *
          powerKernelHG (β + 2) w) + k ^ 2 * x ^ β := by
        have hx2 : x ^ β * x ^ 2 = x ^ (β + 2) := by
          rw [← Real.rpow_two x, ← Real.rpow_add hx]
        dsimp only [w]
        rw [← hx2]
        field_simp [hβ1_ne, hβ2_ne]
        ring
    _ = k ^ 2 * hypergeometricPowerSubOne β k x + k ^ 2 * x ^ β := by
        rw [hsub]

/-- Second-order inhomogeneous linear ODE on `(0, ∞)`:
`deriv (deriv g) x - k ^ 2 * g x = k ^ 2 * x ^ β` for `g = Real.hypergeometricPowerSubOne β k`. -/
theorem hypergeometricPowerSubOne_ode {β k x : ℝ}
    (hβ₁ : -1 < β) (hβ₀ : β < 0) (hk : 0 < k) (hx : 0 < x) :
    deriv (deriv (hypergeometricPowerSubOne β k)) x -
      k ^ 2 * hypergeometricPowerSubOne β k x = k ^ 2 * x ^ β := by
  rw [(hasDerivAt_deriv_hypergeometricPowerSubOne_of_pos hβ₁ hβ₀ hk hx).deriv]
  ring

/-- Right-hand limit at `0⁺`: `Real.hypergeometricPowerSubOne β k x → 0` as `x → 0⁺`. -/
theorem tendsto_hypergeometricPowerSubOne_zero {β k : ℝ}
    (hβ₁ : -1 < β) (_hβ₀ : β < 0) (_hk : 0 < k) :
    Tendsto (hypergeometricPowerSubOne β k) (𝓝[>] 0) (𝓝 0) := by
  have hβ2 : 0 < β + 2 := by linarith
  have hrpow : Tendsto (fun x : ℝ ↦ x ^ (β + 2)) (𝓝[>] 0) (𝓝 0) := by
    have hc := (Real.continuousAt_rpow_const (0 : ℝ) (β + 2) (Or.inr hβ2.le)).tendsto
    rw [Real.zero_rpow hβ2.ne'] at hc
    exact hc.mono_left nhdsWithin_le_nhds
  have hhg : Tendsto (fun x : ℝ ↦ powerKernelHG (β + 2) (k ^ 2 * x ^ 2 / 4))
      (𝓝[>] 0) (𝓝 1) := by
    have hcont : Continuous (fun x : ℝ ↦ powerKernelHG (β + 2) (k ^ 2 * x ^ 2 / 4)) :=
      (continuous_hypergeometric1F2 1 (powerKernelHG_hb₁ (by linarith))
        (powerKernelHG_hb₂ (by linarith))).comp (by fun_prop)
    have h0 : powerKernelHG (β + 2) (k ^ 2 * (0 : ℝ) ^ 2 / 4) = 1 := by
      simp [powerKernelHG]
    simpa only [h0] using (hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have hprod : Tendsto (fun x : ℝ ↦ k ^ 2 / ((β + 1) * (β + 2)) * x ^ (β + 2) *
      powerKernelHG (β + 2) (k ^ 2 * x ^ 2 / 4)) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((hrpow.const_mul (k ^ 2 / ((β + 1) * (β + 2)))).mul hhg)
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact (hypergeometricPowerSubOne_eq_of_pos hβ₁ k hx).symm

/-- Right-hand limit of the first derivative at `0⁺`:
`deriv (Real.hypergeometricPowerSubOne β k) x → 0` as `x → 0⁺`. -/
theorem tendsto_deriv_hypergeometricPowerSubOne_zero {β k : ℝ}
    (hβ₁ : -1 < β) (hβ₀ : β < 0) (hk : 0 < k) :
    Tendsto (deriv (hypergeometricPowerSubOne β k)) (𝓝[>] 0) (𝓝 0) := by
  have hβ1 : 0 < β + 1 := by linarith
  have hrpow : Tendsto (fun x : ℝ ↦ x ^ (β + 1)) (𝓝[>] 0) (𝓝 0) := by
    have hc := (Real.continuousAt_rpow_const (0 : ℝ) (β + 1) (Or.inr hβ1.le)).tendsto
    rw [Real.zero_rpow hβ1.ne'] at hc
    exact hc.mono_left nhdsWithin_le_nhds
  have hhg : Tendsto (fun x : ℝ ↦ hypergeometric1F2 1 ((β + 2) / 2) ((β + 3) / 2)
      (k ^ 2 * x ^ 2 / 4)) (𝓝[>] 0) (𝓝 1) := by
    have hcont : Continuous (fun x : ℝ ↦ hypergeometric1F2 1 ((β + 2) / 2) ((β + 3) / 2)
        (k ^ 2 * x ^ 2 / 4)) :=
      (continuous_hypergeometric1F2 1 (add_natCast_ne_zero_of_pos (by linarith))
        (add_natCast_ne_zero_of_pos (by linarith))).comp (by fun_prop)
    have h0 : hypergeometric1F2 1 ((β + 2) / 2) ((β + 3) / 2) (k ^ 2 * (0 : ℝ) ^ 2 / 4) = 1 := by
      simp
    simpa only [h0] using (hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have hprod : Tendsto (fun x : ℝ ↦ k ^ 2 / (β + 1) * x ^ (β + 1) *
      hypergeometric1F2 1 ((β + 2) / 2) ((β + 3) / 2) (k ^ 2 * x ^ 2 / 4))
      (𝓝[>] 0) (𝓝 0) := by
    simpa using ((hrpow.const_mul (k ^ 2 / (β + 1))).mul hhg)
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact (deriv_hypergeometricPowerSubOne_of_pos hβ₁ hβ₀ hk hx).symm

/-- Volterra integral representation on `[0, ∞)`: for `-1 < β < 0`, `k > 0`, and `0 ≤ τ`,
`g(τ) = ∫ s in (0 : ℝ)..τ, (τ - s) * (k ^ 2 * g(s) + k ^ 2 * s ^ β)` where
`g(s) = Real.hypergeometricPowerSubOne β k s`. -/
theorem hypergeometricPowerSubOne_eq_volterra_integral {β k τ : ℝ}
    (hβ₁ : -1 < β) (hβ₀ : β < 0) (hk : 0 < k) (hτ : 0 ≤ τ) :
    hypergeometricPowerSubOne β k τ =
      ∫ s in (0 : ℝ)..τ,
        (τ - s) * (k ^ 2 * hypergeometricPowerSubOne β k s + k ^ 2 * s ^ β) := by
  rcases eq_or_lt_of_le hτ with rfl | hτ_pos
  · simp
  · set g : ℝ → ℝ := hypergeometricPowerSubOne β k
    set f : ℝ → ℝ := fun s ↦ (τ - s) * (k ^ 2 * g s + k ^ 2 * s ^ β)
    have hg_cont : ContinuousOn g (Set.Icc 0 τ) := by
      have heq : Set.EqOn g
          (fun s : ℝ ↦ k ^ 2 / ((β + 1) * (β + 2)) * s ^ (β + 2) *
            powerKernelHG (β + 2) (k ^ 2 * s ^ 2 / 4))
          (Set.Icc 0 τ) := by
        intro s hs
        rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
        · have hne : β + 2 ≠ 0 := by linarith
          simp [g, Real.zero_rpow hne]
        · exact hypergeometricPowerSubOne_eq_of_pos hβ₁ k hs_pos
      refine ContinuousOn.congr ?_ heq
      have hrpow : Continuous (fun s : ℝ ↦ s ^ (β + 2)) :=
        Real.continuous_rpow_const (by linarith)
      have hhg : Continuous (fun s : ℝ ↦ powerKernelHG (β + 2) (k ^ 2 * s ^ 2 / 4)) :=
        (continuous_hypergeometric1F2 1 (powerKernelHG_hb₁ (by linarith))
          (powerKernelHG_hb₂ (by linarith))).comp (by fun_prop)
      exact ((continuous_const.mul hrpow).mul hhg).continuousOn
    have hint1 : IntervalIntegrable (fun s : ℝ ↦ (τ - s) * (k ^ 2 * g s)) volume 0 τ :=
      ((continuousOn_const.sub continuousOn_id).mul
        (continuousOn_const.mul hg_cont)).intervalIntegrable_of_Icc hτ_pos.le
    have hint2 : IntervalIntegrable (fun s : ℝ ↦ (τ - s) * (k ^ 2 * s ^ β)) volume 0 τ :=
      ((intervalIntegral.intervalIntegrable_rpow' hβ₁).const_mul (k ^ 2)).continuousOn_mul
        (continuousOn_const.sub continuousOn_id)
    have hint : IntervalIntegrable f volume 0 τ := by
      simpa only [f, mul_add] using hint1.add hint2
    have hftc : ∀ ε ∈ Set.Ioo (0 : ℝ) τ,
        ∫ s in ε..τ, f s = g τ - ((τ - ε) * deriv g ε + g ε) := by
      intro ε hε
      have hε_mem : ε ∈ Set.uIcc (0 : ℝ) τ := by
        rw [Set.uIcc_of_le hτ_pos.le]
        exact ⟨hε.1.le, hε.2.le⟩
      have hint_sub : IntervalIntegrable f volume ε τ :=
        hint.mono_set (Set.uIcc_subset_uIcc_right hε_mem)
      have hderiv : ∀ s ∈ Set.uIcc ε τ,
          HasDerivAt (fun t : ℝ ↦ (τ - t) * deriv g t + g t) (f s) s := by
        intro s hs
        rw [Set.uIcc_of_le hε.2.le] at hs
        have hs_pos : 0 < s := hε.1.trans_le hs.1
        have hlin : HasDerivAt (fun t : ℝ ↦ τ - t) (-1) s := by
          simpa using (hasDerivAt_id s).const_sub τ
        have hd1 : HasDerivAt g (deriv g s) s :=
          (hasDerivAt_hypergeometricPowerSubOne_of_pos
            hβ₁ hβ₀ hk hs_pos).differentiableAt.hasDerivAt
        have hd2 : HasDerivAt (deriv g) (k ^ 2 * g s + k ^ 2 * s ^ β) s :=
          hasDerivAt_deriv_hypergeometricPowerSubOne_of_pos hβ₁ hβ₀ hk hs_pos
        refine ((hlin.mul hd2).add hd1).congr_deriv ?_
        dsimp only [f]
        ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_sub]
      simp only [sub_self, zero_mul, zero_add]
    have hlim_rhs : Tendsto (fun ε : ℝ ↦ g τ - ((τ - ε) * deriv g ε + g ε))
        (𝓝[>] 0) (𝓝 (g τ)) := by
      have h1 : Tendsto (fun ε : ℝ ↦ τ - ε) (𝓝[>] 0) (𝓝 τ) := by
        simpa using ((tendsto_id (α := ℝ)).const_sub τ).mono_left
          (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
      have h2 := tendsto_deriv_hypergeometricPowerSubOne_zero hβ₁ hβ₀ hk
      have h3 := tendsto_hypergeometricPowerSubOne_zero hβ₁ hβ₀ hk
      simpa using ((h1.mul h2).add h3).const_sub (g τ)
    have hlim_lhs : Tendsto (fun ε : ℝ ↦ ∫ s in ε..τ, f s)
        (𝓝[>] 0) (𝓝 (∫ s in (0 : ℝ)..τ, f s)) := by
      have hprim : ContinuousOn (fun t : ℝ ↦ ∫ s in (0 : ℝ)..t, f s) (Set.Icc 0 τ) := by
        simpa only [Set.uIcc_of_le hτ_pos.le] using
          intervalIntegral.continuousOn_primitive_interval' hint
            (by simp : (0 : ℝ) ∈ Set.uIcc 0 τ)
      have hprim_lim : Tendsto (fun t : ℝ ↦ ∫ s in (0 : ℝ)..t, f s) (𝓝[>] 0) (𝓝 0) := by
        have h0 := (hprim 0 ⟨le_rfl, hτ_pos.le⟩).mono_left
          (le_inf nhdsWithin_le_nhds
            (le_principal_iff.mpr (mem_of_superset (Ioo_mem_nhdsGT hτ_pos)
              Set.Ioo_subset_Icc_self)))
        simpa only [intervalIntegral.integral_same] using h0
      have hsub := hprim_lim.const_sub (∫ s in (0 : ℝ)..τ, f s)
      rw [sub_zero] at hsub
      refine hsub.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hτ_pos] with ε hε
      have hε_mem : ε ∈ Set.uIcc (0 : ℝ) τ := by
        rw [Set.uIcc_of_le hτ_pos.le]
        exact ⟨hε.1.le, hε.2.le⟩
      have h0ε : IntervalIntegrable f volume 0 ε :=
        hint.mono_set (Set.uIcc_subset_uIcc_left hε_mem)
      have hετ : IntervalIntegrable f volume ε τ :=
        hint.mono_set (Set.uIcc_subset_uIcc_right hε_mem)
      linarith [intervalIntegral.integral_add_adjacent_intervals h0ε hετ]
    exact (tendsto_nhds_unique hlim_lhs (hlim_rhs.congr' (by
      filter_upwards [Ioo_mem_nhdsGT hτ_pos] with ε hε using (hftc ε hε).symm))).symm

end Real

end
