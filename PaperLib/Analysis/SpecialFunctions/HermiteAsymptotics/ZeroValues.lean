module

public import PaperLib.Analysis.SpecialFunctions.CentralBinom
public import PaperLib.Analysis.OrthogonalPolynomials.Hermite
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Basic

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Pi.Wallis
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.RingTheory.Polynomial.Hermite.Gaussian
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Schwartz.Basic
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Schwartz.Complex
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Schwartz.Seminorm
import TauCeti.MeasureTheory.Integral.Gamma

/-!
# Hermite Functions: Rodrigues Identity, Origin Values, Wallis Bounds, and Gaussian Moments

This module establishes the foundational pointwise and integral formulas for the normalized real
Hermite functions `TauCeti.hermiteFunction`:

1. **Physicists' Hermite bridge and Rodrigues identities**: expressing `TauCeti.hermiteFunction`
   via `PaperLib.Polynomial.physicistsHermite` and deriving the $n$-th-derivative Rodrigues formulas
   `TauCeti.physicistsHermite_eq_rodrigues` and `TauCeti.hermiteFunction_eq_rodrigues`.
2. **Origin values**: vanishing of odd modes at `0` and closed-form evaluation of even modes
   `h_{2r}(0) = (-1)^r \pi^{-1/4} (\binom{2r}{r} 4^{-r})^{1/2}` via `Real.centralBinomHalf`.
3. **Sharp two-sided Wallis bounds**:
   `\pi^{-1/2} (r + 1/2)^{-1/4} \le |h_{2r}(0)| \le \pi^{-1/2} r^{-1/4}` (`r \ge 1`) together with
   the uniform fourth-root upper bound `\pi^{-1/4} (2r + 1)^{-1/4}` for all `r : ℕ`.
4. **Closed-form Gaussian power and complex-exponential Hermite moments**: integrability and
   exact evaluation of `\int |x|^\alpha e^{-x^2/2} h_n(x)\,dx` for `\alpha > -1` and
   `\int e^{-x^2/2 + dx} h_k(x)\,dx` for `d : ℂ`.
5. **Non-vacuity and sharpness witnesses**: concrete evaluation at `(n, x) = (2, 0)` and strict
   two-sided Wallis separation at `r = 1`.

## Main declarations

* `Real.hermiteFunction_eq_physicistsHermite`, `Real.physicistsHermite_eq_rodrigues`,
  `Real.hermiteFunction_eq_rodrigues`: physicists' Hermite representation and Rodrigues
  formulas.
* `Real.hermiteFunction_two_mul_add_one_zero`, `Real.hermiteFunction_zero_of_odd`,
  `Real.hermiteFunction_two_mul_zero`, `Real.hermiteFunction_two_mul_zero_eq_choose`,
  `Real.abs_hermiteFunction_two_mul_zero`: exact origin evaluations and modulus formula.
* `Real.le_abs_hermiteFunction_two_mul_zero`, `Real.abs_hermiteFunction_two_mul_zero_le`,
  `Real.abs_hermiteFunction_two_mul_zero_le_inv_fourth`: sharp Wallis bounds at the origin.
* `Real.integrable_rpow_abs_mul_exp_mul_hermiteFunction`,
  `Real.integral_rpow_abs_mul_exp_mul_hermiteFunction_odd`,
  `Real.integral_rpow_abs_mul_exp_mul_hermiteFunction_even`,
  `Real.integrable_cexp_mul_hermiteFunction`,
  `Real.integral_cexp_mul_hermiteFunction`: Gaussian power and complex-exponential moments.
* `Real.hermiteFunction_two_zero_witness`,
  `Real.wallis_hermite_origin_one_witness`: concrete origin value and Wallis sharpness
  witnesses.

## References

* S. G. Solodky, Y. A. Volynets, *Diagonal recovery from noisy Fourier--Hermite coefficients:
  exact orders of the error*, arXiv:2610.15610 (2026) (source licensed under CC0 1.0).
-/

public section

open PaperLib.Polynomial

open Filter MeasureTheory Polynomial Set TauCeti
open scoped Nat Topology

namespace Real

/-! ### 1. Physicists' Hermite Representation and Rodrigues Identities -/

private lemma sqrt_two_pow (n : ℕ) : Real.sqrt ((2 : ℝ) ^ n) = (Real.sqrt 2) ^ n := by
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_natCast (2 : ℝ) n,
    ← Real.rpow_mul zero_le_two, ← Real.rpow_natCast (2 ^ (1 / 2 : ℝ)) n,
    ← Real.rpow_mul zero_le_two, mul_comm]

private lemma sqrt_two_pow_mul_factorial_mul_sqrt_pi (n : ℕ) :
    Real.sqrt ((2 : ℝ) ^ n * (n.factorial : ℝ) * Real.sqrt Real.pi) =
      (Real.sqrt 2) ^ n * Real.sqrt ((n.factorial : ℝ) * Real.sqrt Real.pi) := by
  rw [mul_assoc, Real.sqrt_mul (by positivity), sqrt_two_pow]

/-- Explicit representation of the normalized Hermite function in terms of the physicists'
Hermite polynomial:
`hermiteFunction n x = aeval x (physicistsHermite n) * exp (-(x ^ 2 / 2)) / √(2 ^ n * n! * √π)`. -/
theorem hermiteFunction_eq_physicistsHermite (n : ℕ) (x : ℝ) :
    hermiteFunction n x =
      aeval x (physicistsHermite n) * Real.exp (-(x ^ 2 / 2)) /
        Real.sqrt (2 ^ n * (n.factorial : ℝ) * Real.sqrt Real.pi) := by
  rw [hermiteFunction_def, aeval_physicistsHermite_eq_hermite_real, mul_comm (Real.sqrt 2) x,
    sqrt_two_pow_mul_factorial_mul_sqrt_pi]
  have hs2 : (Real.sqrt 2) ^ n ≠ 0 := pow_ne_zero n (Real.sqrt_pos.mpr zero_lt_two).ne'
  have hfac : Real.sqrt ((n.factorial : ℝ) * Real.sqrt Real.pi) ≠ 0 :=
    sqrt_factorial_mul_sqrt_pi_ne_zero n
  field_simp

/-- **Rodrigues identity for physicists' Hermite polynomials.**
`aeval x (physicistsHermite n)` equals
`(-1) ^ n * exp (x ^ 2) * iteratedDeriv n (fun y ↦ exp (-y ^ 2)) x`. -/
theorem physicistsHermite_eq_rodrigues (n : ℕ) (x : ℝ) :
    aeval x (physicistsHermite n) =
      (-1 : ℝ) ^ n * Real.exp (x ^ 2) * iteratedDeriv n (fun y : ℝ ↦ Real.exp (-y ^ 2)) x := by
  let g : ℝ → ℝ := fun y ↦ Real.exp (-(y ^ 2 / 2))
  have hg : ContDiff ℝ n g := by dsimp only [g]; fun_prop
  have hfun : (fun y : ℝ ↦ Real.exp (-y ^ 2)) = fun y : ℝ ↦ g (Real.sqrt 2 * y) := by
    ext y; dsimp only [g]; rw [mul_pow, Real.sq_sqrt zero_le_two]; ring_nf
  have hiter : iteratedDeriv n (fun y : ℝ ↦ Real.exp (-y ^ 2)) x =
      (-1 : ℝ) ^ n * aeval x (physicistsHermite n) * Real.exp (-x ^ 2) := by
    rw [hfun, iteratedDeriv_comp_const_mul hg (Real.sqrt 2)]
    dsimp only
    rw [iteratedDeriv_eq_iterate, deriv_gaussian_eq_hermite_mul_gaussian,
      aeval_physicistsHermite_eq_hermite_real, mul_pow, Real.sq_sqrt zero_le_two]
    have htwo : 2 * x ^ 2 / 2 = x ^ 2 := by ring
    rw [htwo]
    ring
  have hsign : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  have hexp : Real.exp (x ^ 2) * Real.exp (-x ^ 2) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [hiter]
  calc
    aeval x (physicistsHermite n)
      = ((-1 : ℝ) ^ n * (-1 : ℝ) ^ n) * (Real.exp (x ^ 2) * Real.exp (-x ^ 2)) *
          aeval x (physicistsHermite n) := by rw [hsign, hexp, one_mul, one_mul]
    _ = (-1 : ℝ) ^ n * Real.exp (x ^ 2) *
          ((-1 : ℝ) ^ n * aeval x (physicistsHermite n) * Real.exp (-x ^ 2)) := by ring

/-- **Rodrigues identity for Hermite functions.**
`hermiteFunction n x = (-1) ^ n * exp (x ^ 2 / 2) / √(2 ^ n * n! * √π) * dⁿ/dxⁿ (exp (-x ^ 2))`. -/
theorem hermiteFunction_eq_rodrigues (n : ℕ) (x : ℝ) :
    hermiteFunction n x =
      (-1 : ℝ) ^ n * Real.exp (x ^ 2 / 2) /
        Real.sqrt (2 ^ n * (n.factorial : ℝ) * Real.sqrt Real.pi) *
        iteratedDeriv n (fun y : ℝ ↦ Real.exp (-y ^ 2)) x := by
  rw [hermiteFunction_eq_physicistsHermite, physicistsHermite_eq_rodrigues]
  have hexp : Real.exp (x ^ 2) * Real.exp (-(x ^ 2 / 2)) = Real.exp (x ^ 2 / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  linear_combination
    ((-1 : ℝ) ^ n * iteratedDeriv n (fun y : ℝ ↦ Real.exp (-y ^ 2)) x /
      Real.sqrt (2 ^ n * (n.factorial : ℝ) * Real.sqrt Real.pi)) * hexp

/-! ### 2. Origin Values -/

/-- Odd-indexed Hermite functions vanish at the origin. -/
theorem hermiteFunction_zero_of_odd {n : ℕ} (hn : Odd n) :
    hermiteFunction n 0 = 0 := by
  have h := hermiteFunction_neg n 0
  rw [neg_zero, hn.neg_one_pow, neg_one_mul] at h
  linarith

/-- Every odd-index Hermite function vanishes at `0`: `hermiteFunction (2 * r + 1) 0 = 0`. -/
@[simp]
theorem hermiteFunction_two_mul_add_one_zero (r : ℕ) :
    hermiteFunction (2 * r + 1) 0 = 0 :=
  hermiteFunction_zero_of_odd (odd_two_mul_add_one r)

private lemma pi_rpow_neg_quarter_eq_inv_sqrt_sqrt_pi :
    Real.pi ^ (-(1 / 4 : ℝ)) = (Real.sqrt (Real.sqrt Real.pi))⁻¹ := by
  rw [Real.rpow_neg Real.pi_pos.le, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
    ← Real.rpow_mul Real.pi_pos.le]
  norm_num

private lemma doubleFactorial_div_sqrt_two_mul_factorial (r : ℕ) :
    ((2 * r - 1)‼ : ℝ) / Real.sqrt ((2 * r).factorial : ℝ) =
      Real.sqrt (Real.centralBinomHalf r) := by
  have hfac_df : (2 * r)! = 2 ^ r * r ! * (2 * r - 1)‼ := by
    cases r with
    | zero => simp
    | succ k =>
      have h1 := Nat.factorial_eq_mul_doubleFactorial (2 * k + 1)
      rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega, h1,
        show 2 * k + 1 + 1 = 2 * (k + 1) by omega, Nat.doubleFactorial_two_mul,
        show 2 * (k + 1) - 1 = 2 * k + 1 by omega]
  have hfac_cb : (2 * r)! = Nat.centralBinom r * r ! ^ 2 := by
    rw [Nat.centralBinom_eq_two_mul_choose]
    have hc := Nat.choose_mul_factorial_mul_factorial (by omega : r ≤ 2 * r)
    rw [show 2 * r - r = r by omega] at hc
    linarith [show (2 * r).choose r * r ! * r ! = (2 * r).choose r * r ! ^ 2 by ring]
  have hr_ne : (r ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr r.factorial_ne_zero
  have h2r_ne : ((2 * r)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (2 * r).factorial_ne_zero
  have hsq : (((2 * r - 1)‼ : ℝ) / Real.sqrt ((2 * r).factorial : ℝ)) ^ 2 =
      Real.centralBinomHalf r := by
    rw [div_pow, Real.sq_sqrt (by positivity), Real.centralBinomHalf_def,
      eq_div_iff (by positivity : (4 : ℝ) ^ r ≠ 0), div_mul_eq_mul_div, div_eq_iff h2r_ne]
    have h1 : ((2 * r)! : ℝ) = (2 : ℝ) ^ r * (r ! : ℝ) * ((2 * r - 1)‼ : ℝ) := by
      exact_mod_cast hfac_df
    have h2 : ((2 * r)! : ℝ) = (Nat.centralBinom r : ℝ) * (r ! : ℝ) ^ 2 := by
      exact_mod_cast hfac_cb
    have h4 : (4 : ℝ) ^ r = ((2 : ℝ) ^ r) ^ 2 := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    refine mul_right_cancel₀ (pow_ne_zero 2 hr_ne) ?_
    calc
      ((2 * r - 1)‼ : ℝ) ^ 2 * (4 : ℝ) ^ r * (r ! : ℝ) ^ 2
        = ((2 : ℝ) ^ r * (r ! : ℝ) * ((2 * r - 1)‼ : ℝ)) ^ 2 := by rw [h4]; ring
      _ = ((2 * r)! : ℝ) ^ 2 := by rw [h1]
      _ = ((Nat.centralBinom r : ℝ) * (r ! : ℝ) ^ 2) * ((2 * r)! : ℝ) := by rw [h2]; ring
      _ = (Nat.centralBinom r : ℝ) * ((2 * r)! : ℝ) * (r ! : ℝ) ^ 2 := by ring
  rw [← hsq, Real.sqrt_sq (by positivity)]

/-- Closed-form origin value of even-index Hermite functions in terms of
`Real.centralBinomHalf`:
`hermiteFunction (2 * r) 0 = (-1) ^ r * π ^ (-(1 / 4 : ℝ)) * √(Real.centralBinomHalf r)`. -/
theorem hermiteFunction_two_mul_zero (r : ℕ) :
    hermiteFunction (2 * r) 0 =
      (-1 : ℝ) ^ r * Real.pi ^ (-(1 / 4 : ℝ)) * Real.sqrt (Real.centralBinomHalf r) := by
  rw [hermiteFunction_eq_physicistsHermite, aeval_zero_physicistsHermite_two_mul]
  have hexp : Real.exp (-((0 : ℝ) ^ 2 / 2)) = 1 := by simp
  have hsqrt : Real.sqrt ((2 : ℝ) ^ (2 * r) * ((2 * r).factorial : ℝ) * Real.sqrt Real.pi) =
      (2 : ℝ) ^ r * Real.sqrt ((2 * r).factorial : ℝ) * Real.sqrt (Real.sqrt Real.pi) := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
      show (2 : ℝ) ^ (2 * r) = ((2 : ℝ) ^ r) ^ 2 by rw [← pow_mul]; ring,
      Real.sqrt_sq (by positivity)]
  rw [hexp, mul_one, hsqrt, show (-2 : ℝ) = (-1 : ℝ) * 2 by norm_num, mul_pow]
  have h2r : (2 : ℝ) ^ r ≠ 0 := by positivity
  have hfac : Real.sqrt ((2 * r).factorial : ℝ) ≠ 0 :=
    (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (2 * r).factorial_pos)).ne'
  have hpi : Real.sqrt (Real.sqrt Real.pi) ≠ 0 :=
    (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr Real.pi_pos)).ne'
  rw [pi_rpow_neg_quarter_eq_inv_sqrt_sqrt_pi, ← doubleFactorial_div_sqrt_two_mul_factorial]
  field_simp

/-- Binomial closed form for the origin value of even-index Hermite functions:
`hermiteFunction (2 * r) 0 = (-1) ^ r * π ^ (-(1 / 4 : ℝ)) * √((2 * r).choose r / 4 ^ r)`. -/
theorem hermiteFunction_two_mul_zero_eq_choose (r : ℕ) :
    hermiteFunction (2 * r) 0 =
      (-1 : ℝ) ^ r * Real.pi ^ (-(1 / 4 : ℝ)) * Real.sqrt (((2 * r).choose r : ℝ) / 4 ^ r) := by
  rw [hermiteFunction_two_mul_zero, Real.centralBinomHalf_def, Nat.centralBinom_eq_two_mul_choose]

/-- Modulus of even-index Hermite functions at the origin:
`|hermiteFunction (2 * r) 0| = π ^ (-(1 / 4 : ℝ)) * √(Real.centralBinomHalf r)`. -/
theorem abs_hermiteFunction_two_mul_zero (r : ℕ) :
    |hermiteFunction (2 * r) 0| =
      Real.pi ^ (-(1 / 4 : ℝ)) * Real.sqrt (Real.centralBinomHalf r) := by
  rw [hermiteFunction_two_mul_zero, mul_assoc, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
    one_mul, abs_of_nonneg (by positivity)]

/-! ### 3. Sharp Wallis Bounds -/

private lemma wallis_W_mul_centralBinomHalf_sq (r : ℕ) :
    Real.Wallis.W r * ((2 * (r : ℝ) + 1) * Real.centralBinomHalf r ^ 2) = 1 := by
  rw [Real.Wallis.W_eq_factorial_ratio, Real.centralBinomHalf_def]
  have hfac_cb : ((2 * r)! : ℝ) = (Nat.centralBinom r : ℝ) * (r ! : ℝ) ^ 2 := by
    have hc := Nat.choose_mul_factorial_mul_factorial (by omega : r ≤ 2 * r)
    rw [show 2 * r - r = r by omega, ← Nat.centralBinom_eq_two_mul_choose,
      mul_assoc, ← pow_two] at hc
    exact_mod_cast hc.symm
  have h4 : (4 : ℝ) ^ (2 * r) = (2 : ℝ) ^ (4 * r) := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]; congr 1; ring
  have h2r_ne : ((2 * r)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (2 * r).factorial_ne_zero
  have hr_ne : (r ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr r.factorial_ne_zero
  have hcb_ne : (Nat.centralBinom r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.centralBinom_pos r).ne'
  have hlin : 2 * (r : ℝ) + 1 ≠ 0 := by positivity
  rw [div_pow, ← pow_mul, mul_comm r 2, h4, hfac_cb]
  field_simp

private lemma pi_rpow_neg_quarter_sq :
    Real.pi ^ (-(1 / 4 : ℝ)) * Real.pi ^ (-(1 / 4 : ℝ)) = Real.pi ^ (-(1 / 2 : ℝ)) := by
  rw [← Real.rpow_add Real.pi_pos]
  norm_num

private lemma rpow_two_mul_quarter {x : ℝ} (hx : 0 ≤ x) :
    (x ^ 2) ^ (1 / 4 : ℝ) = Real.sqrt x := by
  rw [← Real.rpow_natCast x 2, ← Real.rpow_mul hx, Real.sqrt_eq_rpow]
  norm_num

private lemma inv_rpow_quarter {x : ℝ} (hx : 0 < x) :
    (x⁻¹) ^ (1 / 4 : ℝ) = x ^ (-(1 / 4 : ℝ)) := by
  rw [Real.inv_rpow hx.le, Real.rpow_neg hx.le]

/-- Sharp Wallis lower bound at the origin for all `r : ℕ`:
`π ^ (-(1 / 2 : ℝ)) * (r + 1 / 2) ^ (-(1 / 4 : ℝ)) ≤ |hermiteFunction (2 * r) 0|`. -/
theorem le_abs_hermiteFunction_two_mul_zero (r : ℕ) :
    Real.pi ^ (-(1 / 2 : ℝ)) * ((r : ℝ) + 1 / 2) ^ (-(1 / 4 : ℝ)) ≤
      |hermiteFunction (2 * r) 0| := by
  have hr_pos : (0 : ℝ) < (r : ℝ) + 1 / 2 := by positivity
  have hcb_pos : 0 < Real.centralBinomHalf r := Real.centralBinomHalf_pos r
  have hW_le := Real.Wallis.W_le r
  have hmul : 1 ≤ (Real.pi / 2) * ((2 * (r : ℝ) + 1) * Real.centralBinomHalf r ^ 2) := by
    calc
      1 = Real.Wallis.W r * ((2 * (r : ℝ) + 1) * Real.centralBinomHalf r ^ 2) :=
          (wallis_W_mul_centralBinomHalf_sq r).symm
      _ ≤ (Real.pi / 2) * ((2 * (r : ℝ) + 1) * Real.centralBinomHalf r ^ 2) :=
          mul_le_mul_of_nonneg_right hW_le (by positivity)
  have hsq : (Real.pi * ((r : ℝ) + 1 / 2))⁻¹ ≤ Real.centralBinomHalf r ^ 2 := by
    rw [inv_le_iff_one_le_mul₀ (mul_pos Real.pi_pos hr_pos)]
    linarith [show (Real.pi / 2) * ((2 * (r : ℝ) + 1) * Real.centralBinomHalf r ^ 2) =
      Real.pi * ((r : ℝ) + 1 / 2) * Real.centralBinomHalf r ^ 2 by ring]
  have hpow := Real.rpow_le_rpow (by positivity) hsq (by norm_num : (0 : ℝ) ≤ 1 / 4)
  rw [inv_rpow_quarter (mul_pos Real.pi_pos hr_pos),
    Real.mul_rpow Real.pi_pos.le hr_pos.le,
    rpow_two_mul_quarter hcb_pos.le] at hpow
  rw [abs_hermiteFunction_two_mul_zero]
  calc
    Real.pi ^ (-(1 / 2 : ℝ)) * ((r : ℝ) + 1 / 2) ^ (-(1 / 4 : ℝ))
      = Real.pi ^ (-(1 / 4 : ℝ)) *
          (Real.pi ^ (-(1 / 4 : ℝ)) * ((r : ℝ) + 1 / 2) ^ (-(1 / 4 : ℝ))) := by
        rw [← mul_assoc, pi_rpow_neg_quarter_sq]
    _ ≤ Real.pi ^ (-(1 / 4 : ℝ)) * Real.sqrt (Real.centralBinomHalf r) :=
        mul_le_mul_of_nonneg_left hpow (by positivity)

/-- Sharp Wallis upper bound at the origin for `1 ≤ r`:
`|hermiteFunction (2 * r) 0| ≤ π ^ (-(1 / 2 : ℝ)) * r ^ (-(1 / 4 : ℝ))`. -/
theorem abs_hermiteFunction_two_mul_zero_le {r : ℕ} (hr : 1 ≤ r) :
    |hermiteFunction (2 * r) 0| ≤ Real.pi ^ (-(1 / 2 : ℝ)) * (r : ℝ) ^ (-(1 / 4 : ℝ)) := by
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hcb_pos : 0 < Real.centralBinomHalf r := Real.centralBinomHalf_pos r
  have hle_W := Real.Wallis.le_W r
  have hmul : ((2 * (r : ℝ) + 1) / (2 * (r : ℝ) + 2) * (Real.pi / 2)) *
      ((2 * (r : ℝ) + 1) * Real.centralBinomHalf r ^ 2) ≤ 1 := by
    calc
      ((2 * (r : ℝ) + 1) / (2 * (r : ℝ) + 2) * (Real.pi / 2)) *
          ((2 * (r : ℝ) + 1) * Real.centralBinomHalf r ^ 2)
        ≤ Real.Wallis.W r * ((2 * (r : ℝ) + 1) * Real.centralBinomHalf r ^ 2) :=
          mul_le_mul_of_nonneg_right hle_W (by positivity)
      _ = 1 := wallis_W_mul_centralBinomHalf_sq r
  have hquad : 4 * (r : ℝ) * ((r : ℝ) + 1) ≤ (2 * (r : ℝ) + 1) ^ 2 := by nlinarith
  have hcoeff : Real.pi * (r : ℝ) ≤
      (2 * (r : ℝ) + 1) / (2 * (r : ℝ) + 2) * (Real.pi / 2) * (2 * (r : ℝ) + 1) := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity : (0 : ℝ) < 2 * r + 2)]
    nlinarith [Real.pi_pos]
  have hsq : Real.centralBinomHalf r ^ 2 ≤ (Real.pi * (r : ℝ))⁻¹ := by
    rw [← one_div, le_div_iff₀ (mul_pos Real.pi_pos hr_pos)]
    calc
      Real.centralBinomHalf r ^ 2 * (Real.pi * (r : ℝ))
        ≤ Real.centralBinomHalf r ^ 2 *
            ((2 * (r : ℝ) + 1) / (2 * (r : ℝ) + 2) * (Real.pi / 2) * (2 * (r : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left hcoeff (sq_nonneg _)
      _ = ((2 * (r : ℝ) + 1) / (2 * (r : ℝ) + 2) * (Real.pi / 2)) *
            ((2 * (r : ℝ) + 1) * Real.centralBinomHalf r ^ 2) := by ring
      _ ≤ 1 := hmul
  have hpow := Real.rpow_le_rpow (sq_nonneg _) hsq (by norm_num : (0 : ℝ) ≤ 1 / 4)
  rw [rpow_two_mul_quarter hcb_pos.le, inv_rpow_quarter (mul_pos Real.pi_pos hr_pos),
    Real.mul_rpow Real.pi_pos.le hr_pos.le] at hpow
  rw [abs_hermiteFunction_two_mul_zero]
  calc
    Real.pi ^ (-(1 / 4 : ℝ)) * Real.sqrt (Real.centralBinomHalf r)
      ≤ Real.pi ^ (-(1 / 4 : ℝ)) * (Real.pi ^ (-(1 / 4 : ℝ)) * (r : ℝ) ^ (-(1 / 4 : ℝ))) :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = Real.pi ^ (-(1 / 2 : ℝ)) * (r : ℝ) ^ (-(1 / 4 : ℝ)) := by
        rw [← mul_assoc, pi_rpow_neg_quarter_sq]

/-- Uniform fourth-root upper bound at the origin for all `r : ℕ`:
`|hermiteFunction (2 * r) 0| ≤ π ^ (-(1 / 4 : ℝ)) * (2 * r + 1) ^ (-(1 / 4 : ℝ))`. -/
theorem abs_hermiteFunction_two_mul_zero_le_inv_fourth (r : ℕ) :
    |hermiteFunction (2 * r) 0| ≤
      Real.pi ^ (-(1 / 4 : ℝ)) * (2 * (r : ℝ) + 1) ^ (-(1 / 4 : ℝ)) := by
  have hpos : (0 : ℝ) < 2 * (r : ℝ) + 1 := by positivity
  have hcb : Real.centralBinomHalf r ≤ (2 * (r : ℝ) + 1) ^ (-(1 / 2 : ℝ)) := by
    have h := Real.centralBinomHalf_le_inv_sqrt r
    rwa [one_div, Real.sqrt_eq_rpow, ← Real.rpow_neg hpos.le] at h
  have hle : Real.sqrt (Real.centralBinomHalf r) ≤ (2 * (r : ℝ) + 1) ^ (-(1 / 4 : ℝ)) := by
    calc
      Real.sqrt (Real.centralBinomHalf r)
        ≤ Real.sqrt ((2 * (r : ℝ) + 1) ^ (-(1 / 2 : ℝ))) := Real.sqrt_le_sqrt hcb
      _ = ((2 * (r : ℝ) + 1) ^ (-(1 / 2 : ℝ))) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _
      _ = (2 * (r : ℝ) + 1) ^ (-(1 / 4 : ℝ)) := by
        rw [← Real.rpow_mul hpos.le]; norm_num
  rw [abs_hermiteFunction_two_mul_zero]
  exact mul_le_mul_of_nonneg_left hle (by positivity)

/-! ### 4. Gaussian Power and Complex-Exponential Hermite Moments -/

private lemma integrable_rpow_abs_mul_exp_half {α : ℝ} (hα : -1 < α) :
    Integrable (fun x : ℝ ↦ |x| ^ α * Real.exp (-(x ^ 2 / 2))) := by
  have hbase : Integrable (fun u : ℝ ↦ |u| ^ α * Real.exp (-|u| ^ (2 : ℝ))) :=
    (integrable_abs_rpow_mul_exp_neg_abs_rpow_iff two_pos).mpr hα
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hcomp := (hbase.comp_mul_left' (inv_ne_zero hs2.ne')).const_mul ((Real.sqrt 2) ^ α)
  refine hcomp.congr (Eventually.of_forall fun x ↦ ?_)
  have hexp : |(Real.sqrt 2)⁻¹ * x| ^ (2 : ℝ) = x ^ 2 / 2 := by
    rw [Real.rpow_two, abs_mul, mul_pow, sq_abs, sq_abs, inv_pow, Real.sq_sqrt zero_le_two]
    ring
  dsimp only
  rw [hexp]
  rcases eq_or_ne x 0 with rfl | hx
  · simp only [mul_zero, abs_zero, zero_pow two_ne_zero, zero_div, neg_zero, Real.exp_zero,
      mul_one]
    by_cases h0 : α = 0
    · subst h0; simp
    · simp [Real.zero_rpow h0]
  · rw [abs_mul, abs_of_pos (inv_pos.mpr hs2),
      Real.mul_rpow (inv_pos.mpr hs2).le (abs_nonneg x), Real.inv_rpow hs2.le]
    have hmul : (Real.sqrt 2) ^ α * ((Real.sqrt 2) ^ α)⁻¹ = 1 :=
      mul_inv_cancel₀ (Real.rpow_pos_of_pos hs2 α).ne'
    linear_combination (|x| ^ α * Real.exp (-(x ^ 2 / 2))) * hmul

/-- For every `α > -1` and `n : ℕ`, `x ↦ |x| ^ α * exp (-(x ^ 2 / 2)) * hermiteFunction n x` is
Lebesgue integrable on `ℝ`. -/
theorem integrable_rpow_abs_mul_exp_mul_hermiteFunction {α : ℝ} (hα : -1 < α) (n : ℕ) :
    Integrable (fun x : ℝ ↦ |x| ^ α * Real.exp (-(x ^ 2 / 2)) * hermiteFunction n x) := by
  let C : ℝ := SchwartzMap.seminorm ℝ 0 0 (hermiteSchwartzMap n)
  have hC : ∀ x : ℝ, |hermiteFunction n x| ≤ C := fun x ↦ by
    simpa [hermiteSchwartzMap_apply] using SchwartzMap.le_seminorm ℝ 0 0 (hermiteSchwartzMap n) x
  have hmeas : AEStronglyMeasurable
      (fun x : ℝ ↦ |x| ^ α * Real.exp (-(x ^ 2 / 2)) * hermiteFunction n x) volume := by
    have hm1 : Measurable (fun x : ℝ ↦ |x| ^ α) := continuous_abs.measurable.pow_const α
    have hm2 : Measurable (fun x : ℝ ↦ Real.exp (-(x ^ 2 / 2))) := by fun_prop
    have hm3 : Measurable (hermiteFunction n) := (continuous_hermiteFunction n).measurable
    exact ((hm1.mul hm2).mul hm3).aestronglyMeasurable
  refine ((integrable_rpow_abs_mul_exp_half hα).const_mul C).mono' hmeas
    (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg x) α),
    abs_of_pos (Real.exp_pos _)]
  calc
    |x| ^ α * Real.exp (-(x ^ 2 / 2)) * |hermiteFunction n x|
      ≤ |x| ^ α * Real.exp (-(x ^ 2 / 2)) * C :=
        mul_le_mul_of_nonneg_left (hC x) (by positivity)
    _ = C * (|x| ^ α * Real.exp (-(x ^ 2 / 2))) := by ring

/-- Odd-index Hermite functions have vanishing Gaussian power moments for every `α > -1`. -/
theorem integral_rpow_abs_mul_exp_mul_hermiteFunction_odd {α : ℝ} (hα : -1 < α) (m : ℕ) :
    ∫ x : ℝ, |x| ^ α * Real.exp (-(x ^ 2 / 2)) * hermiteFunction (2 * m + 1) x = 0 := by
  let f : ℝ → ℝ := fun x ↦ |x| ^ α * Real.exp (-(x ^ 2 / 2)) * hermiteFunction (2 * m + 1) x
  have hf : Integrable f := integrable_rpow_abs_mul_exp_mul_hermiteFunction hα (2 * m + 1)
  have hsplit : (∫ x in Iic (0 : ℝ), f x) + (∫ x in Ioi (0 : ℝ), f x) = ∫ x : ℝ, f x := by
    rw [← setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hf.integrableOn
      hf.integrableOn, Iic_union_Ioi, setIntegral_univ]
  have hodd : ∀ x : ℝ, f (-x) = -f x := fun x ↦ by
    dsimp only [f]
    rw [abs_neg, neg_sq, hermiteFunction_neg, Odd.neg_one_pow (odd_two_mul_add_one m)]
    ring
  have hIic : ∫ x in Iic (0 : ℝ), f x = -∫ x in Ioi (0 : ℝ), f x := by
    have hcomp := integral_comp_neg_Ioi (0 : ℝ) f
    rw [neg_zero] at hcomp
    rw [← hcomp]
    simp_rw [hodd, integral_neg]
  rw [← hsplit, hIic, neg_add_cancel]

private lemma integrable_rpow_abs_mul_exp_mul_physicistsHermite {α : ℝ} (hα : -1 < α) (k : ℕ) :
    Integrable
      (fun x : ℝ ↦ |x| ^ α * Real.exp (-x ^ 2) * aeval x (physicistsHermite k)) := by
  let c : ℝ := Real.sqrt (2 ^ k * (k.factorial : ℝ) * Real.sqrt Real.pi)
  have hfun : (fun x : ℝ ↦ |x| ^ α * Real.exp (-x ^ 2) * aeval x (physicistsHermite k)) =
      fun x : ℝ ↦ c * (|x| ^ α * Real.exp (-(x ^ 2 / 2)) * hermiteFunction k x) := by
    ext x
    have hc_ne : c ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hexp : Real.exp (-x ^ 2) = Real.exp (-(x ^ 2 / 2)) * Real.exp (-(x ^ 2 / 2)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hermiteFunction_eq_physicistsHermite, hexp]
    change _ = c * (_ * _ * (_ * _ / c))
    field_simp
  rw [hfun]
  exact (integrable_rpow_abs_mul_exp_mul_hermiteFunction hα k).const_mul c

private lemma integrableOn_Ioi_rpow_mul_exp_mul_physicistsHermite {α : ℝ} (hα : -1 < α)
    (k : ℕ) :
    IntegrableOn
      (fun x : ℝ ↦ x ^ α * Real.exp (-x ^ 2) * aeval x (physicistsHermite k)) (Ioi 0) := by
  refine (integrable_rpow_abs_mul_exp_mul_physicistsHermite hα k).integrableOn.congr_fun
    (fun x hx ↦ ?_) measurableSet_Ioi
  dsimp only
  rw [abs_of_pos hx]

private lemma hasDerivAt_exp_neg_sq_mul_physicistsHermite (k : ℕ) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.exp (-t ^ 2) * aeval t (physicistsHermite k))
      (-Real.exp (-x ^ 2) * aeval x (physicistsHermite (k + 1))) x := by
  have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-t ^ 2)) (-2 * x * Real.exp (-x ^ 2)) x := by
    have hsq : HasDerivAt (fun t : ℝ ↦ -t ^ 2) (-(2 * x)) x := by
      simpa using (hasDerivAt_pow 2 x).fun_neg
    simpa [mul_comm, neg_mul] using hsq.exp
  have hpoly : HasDerivAt (fun t : ℝ ↦ aeval t (physicistsHermite k))
      (aeval x (derivative (physicistsHermite k))) x :=
    (physicistsHermite k).hasDerivAt_aeval x
  have hstep : aeval x (physicistsHermite (k + 1)) =
      2 * x * aeval x (physicistsHermite k) - aeval x (derivative (physicistsHermite k)) := by
    have h := congrArg (aeval x) (physicistsHermite_succ_eq_two_mul_X_sub_derivative k)
    rw [map_sub, map_mul, map_mul, map_ofNat, aeval_X] at h
    exact h
  refine (hexp.mul hpoly).congr_deriv ?_
  linear_combination Real.exp (-x ^ 2) * hstep

private lemma tendsto_rpow_mul_exp_neg_sq_mul_physicistsHermite_atTop (β : ℝ) (k : ℕ) :
    Tendsto (fun x : ℝ ↦ -2 * x ^ β * (Real.exp (-x ^ 2) * aeval x (physicistsHermite k)))
      atTop (𝓝 0) := by
  let m : ℕ := ⌈max β 0⌉₊
  let C : ℝ := SchwartzMap.seminorm ℝ m 0 (hermiteSchwartzMap k)
  let c : ℝ := Real.sqrt (2 ^ k * (k.factorial : ℝ) * Real.sqrt Real.pi)
  have hC : ∀ x : ℝ, |x| ^ m * |hermiteFunction k x| ≤ C := fun x ↦ by
    simpa [hermiteSchwartzMap_apply, Real.norm_eq_abs] using
      SchwartzMap.le_seminorm ℝ m 0 (hermiteSchwartzMap k) x
  have hbound : ∀ x : ℝ, 1 ≤ x →
      ‖-2 * x ^ β * (Real.exp (-x ^ 2) * aeval x (physicistsHermite k))‖ ≤
        (2 * c * C) * Real.exp (-(x ^ 2 / 2)) := fun x hx ↦ by
    have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx
    have hβ_le : β ≤ (m : ℝ) := (le_max_left β 0).trans (Nat.le_ceil _)
    have hrpow_le : x ^ β ≤ x ^ (m : ℝ) := Real.rpow_le_rpow_of_exponent_le hx hβ_le
    have hrew : -2 * x ^ β * (Real.exp (-x ^ 2) * aeval x (physicistsHermite k)) =
        -2 * c * x ^ β * Real.exp (-(x ^ 2 / 2)) * hermiteFunction k x := by
      have hc_ne : c ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      have hexp : Real.exp (-x ^ 2) = Real.exp (-(x ^ 2 / 2)) * Real.exp (-(x ^ 2 / 2)) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hermiteFunction_eq_physicistsHermite, hexp]
      change _ = -2 * c * x ^ β * Real.exp (-(x ^ 2 / 2)) * (_ * _ / c)
      field_simp
    rw [hrew, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul,
      show |(-2 : ℝ)| = 2 by norm_num, abs_of_pos (Real.sqrt_pos.mpr (by positivity)),
      abs_of_nonneg (Real.rpow_nonneg hx_pos.le β), abs_of_pos (Real.exp_pos _)]
    calc
      2 * c * x ^ β * Real.exp (-(x ^ 2 / 2)) * |hermiteFunction k x|
        ≤ 2 * c * x ^ (m : ℝ) * Real.exp (-(x ^ 2 / 2)) * |hermiteFunction k x| := by
          gcongr
      _ = 2 * c * (|x| ^ m * |hermiteFunction k x|) * Real.exp (-(x ^ 2 / 2)) := by
          rw [Real.rpow_natCast, abs_of_pos hx_pos]; ring
      _ ≤ 2 * c * C * Real.exp (-(x ^ 2 / 2)) := by
          gcongr; exact hC x
  have hlim : Tendsto (fun x : ℝ ↦ (2 * c * C) * Real.exp (-(x ^ 2 / 2))) atTop (𝓝 0) := by
    have hsq : Tendsto (fun x : ℝ ↦ -(x ^ 2 / 2)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp ((tendsto_pow_atTop two_ne_zero).atTop_div_const zero_lt_two)
    simpa using (Real.tendsto_exp_atBot.comp hsq).const_mul (2 * c * C)
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  exact hbound x hx

private lemma integral_Ioi_rpow_mul_exp_mul_physicistsHermite_two_mul_succ
    {α : ℝ} (hα : -1 < α) (m : ℕ) :
    ∫ x in Ioi (0 : ℝ), x ^ α * Real.exp (-x ^ 2) * aeval x (physicistsHermite (2 * (m + 1))) =
      2 * (α - 2 * (m : ℝ)) *
        ∫ x in Ioi (0 : ℝ), x ^ α * Real.exp (-x ^ 2) * aeval x (physicistsHermite (2 * m)) := by
  have hint_m : IntegrableOn
      (fun x : ℝ ↦ x ^ α * Real.exp (-x ^ 2) * aeval x (physicistsHermite (2 * m))) (Ioi 0) :=
    integrableOn_Ioi_rpow_mul_exp_mul_physicistsHermite hα (2 * m)
  have hint_m1 : IntegrableOn
      (fun x : ℝ ↦ x ^ (α + 1) * Real.exp (-x ^ 2) *
        aeval x (physicistsHermite (2 * m + 1))) (Ioi 0) :=
    integrableOn_Ioi_rpow_mul_exp_mul_physicistsHermite (by linarith) (2 * m + 1)
  let u : ℝ → ℝ := fun x ↦ -2 * x ^ (α + 1)
  let u' : ℝ → ℝ := fun x ↦ -2 * (α + 1) * x ^ α
  let v : ℝ → ℝ := fun x ↦ Real.exp (-x ^ 2) * aeval x (physicistsHermite (2 * m))
  let v' : ℝ → ℝ := fun x ↦ -Real.exp (-x ^ 2) * aeval x (physicistsHermite (2 * m + 1))
  have hu : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt u (u' x) x := fun x hx ↦ by
    have hpow := Real.hasDerivAt_rpow_const (p := α + 1) (Or.inl (mem_Ioi.mp hx).ne')
    rw [add_sub_cancel_right] at hpow
    simpa [u, u', mul_assoc] using hpow.const_mul (-2 : ℝ)
  have hv : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt v (v' x) x := fun x _ ↦
    hasDerivAt_exp_neg_sq_mul_physicistsHermite (2 * m) x
  have huv' : IntegrableOn (u * v') (Ioi 0) := by
    have hpt : u * v' = fun x ↦
        2 * (x ^ (α + 1) * Real.exp (-x ^ 2) * aeval x (physicistsHermite (2 * m + 1))) := by
      ext x; dsimp only [Pi.mul_apply, u, v']; ring
    rw [hpt]
    exact hint_m1.const_mul 2
  have hu'v : IntegrableOn (u' * v) (Ioi 0) := by
    have hpt : u' * v = fun x ↦
        (-2 * (α + 1)) * (x ^ α * Real.exp (-x ^ 2) * aeval x (physicistsHermite (2 * m))) := by
      ext x; dsimp only [Pi.mul_apply, u', v]; ring
    rw [hpt]
    exact hint_m.const_mul (-2 * (α + 1))
  have h_zero : Tendsto (u * v) (𝓝[>] 0) (𝓝 0) := by
    have hrpow : Tendsto (fun x : ℝ ↦ x ^ (α + 1)) (𝓝[>] 0) (𝓝 0) := by
      have hc := (Real.continuous_rpow_const (by linarith : (0 : ℝ) ≤ α + 1)).tendsto 0
      rw [Real.zero_rpow (by linarith)] at hc
      exact hc.mono_left nhdsWithin_le_nhds
    have hv_cont : Continuous v := (Real.continuous_exp.comp (continuous_pow 2).neg).mul
      ((physicistsHermite (2 * m)).continuous_aeval)
    have hlim := (hrpow.const_mul (-2 : ℝ)).mul ((hv_cont.tendsto 0).mono_left nhdsWithin_le_nhds)
    simpa only [neg_mul, zero_mul, mul_zero, neg_zero, Pi.mul_def, u, v] using hlim
  have h_infty : Tendsto (u * v) atTop (𝓝 0) :=
    tendsto_rpow_mul_exp_neg_sq_mul_physicistsHermite_atTop (α + 1) (2 * m)
  have hibp := integral_Ioi_mul_deriv_eq_deriv_mul hu hv huv' hu'v h_zero h_infty
  have hibp_clean : ∫ x in Ioi (0 : ℝ),
      x ^ (α + 1) * Real.exp (-x ^ 2) * aeval x (physicistsHermite (2 * m + 1)) =
      (α + 1) * ∫ x in Ioi (0 : ℝ),
        x ^ α * Real.exp (-x ^ 2) * aeval x (physicistsHermite (2 * m)) := by
    have h1 : (∫ x in Ioi (0 : ℝ), u x * v' x) = 2 * ∫ x in Ioi (0 : ℝ),
        x ^ (α + 1) * Real.exp (-x ^ 2) * aeval x (physicistsHermite (2 * m + 1)) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
      dsimp only [u, v']; ring
    have h2 : (∫ x in Ioi (0 : ℝ), u' x * v x) = (-2 * (α + 1)) * ∫ x in Ioi (0 : ℝ),
        x ^ α * Real.exp (-x ^ 2) * aeval x (physicistsHermite (2 * m)) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
      dsimp only [u', v]; ring
    rw [h1, h2] at hibp
    linarith
  have hrec : ∫ x in Ioi (0 : ℝ),
      x ^ α * Real.exp (-x ^ 2) * aeval x (physicistsHermite (2 * (m + 1))) =
      2 * (∫ x in Ioi (0 : ℝ),
        x ^ (α + 1) * Real.exp (-x ^ 2) * aeval x (physicistsHermite (2 * m + 1))) -
      2 * (2 * (m : ℝ) + 1) * (∫ x in Ioi (0 : ℝ),
        x ^ α * Real.exp (-x ^ 2) * aeval x (physicistsHermite (2 * m))) := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_sub (hint_m1.const_mul 2)
      (hint_m.const_mul (2 * (2 * (m : ℝ) + 1)))]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    rw [show 2 * (m + 1) = 2 * m + 2 by omega, aeval_physicistsHermite_add_two]
    have hpow : x ^ (α + 1) = x ^ α * x := by
      rw [Real.rpow_add_one (mem_Ioi.mp hx).ne']
    rw [hpow]
    push_cast
    ring
  rw [hrec, hibp_clean]
  ring

private lemma integral_rpow_abs_mul_exp_neg_sq_mul_physicistsHermite_even
    {α : ℝ} (hα : -1 < α) (m : ℕ) :
    ∫ x : ℝ, |x| ^ α * Real.exp (-x ^ 2) * aeval x (physicistsHermite (2 * m)) =
      (-1 : ℝ) ^ m * 4 ^ m * Real.Gamma ((α + 1) / 2) *
        (ascPochhammer ℝ m).eval (-α / 2) := by
  have hsymm : ∀ k : ℕ,
      ∫ x : ℝ, |x| ^ α * Real.exp (-x ^ 2) * aeval x (physicistsHermite (2 * k)) =
        2 * ∫ x in Ioi (0 : ℝ),
          x ^ α * Real.exp (-x ^ 2) * aeval x (physicistsHermite (2 * k)) := fun k ↦ by
    have heq : (fun x : ℝ ↦ |x| ^ α * Real.exp (-x ^ 2) * aeval x (physicistsHermite (2 * k))) =
        fun x : ℝ ↦ |x| ^ α * Real.exp (-|x| ^ 2) * aeval |x| (physicistsHermite (2 * k)) := by
      ext x
      rw [sq_abs]
      congr 1
      rcases le_total 0 x with hx | hx
      · rw [abs_of_nonneg hx]
      · rw [abs_of_nonpos hx, physicistsHermite_aeval_neg, Even.neg_one_pow (even_two_mul k),
          one_mul]
    rw [heq]
    exact integral_comp_abs (f := fun t : ℝ ↦
      t ^ α * Real.exp (-t ^ 2) * aeval t (physicistsHermite (2 * k)))
  rw [hsymm m]
  induction m with
  | zero =>
    have h0 : 2 * ∫ x in Ioi (0 : ℝ),
        x ^ α * Real.exp (-x ^ 2) * aeval x (physicistsHermite (2 * 0)) =
        ∫ x : ℝ, |x| ^ α * Real.exp (-|x| ^ (2 : ℝ)) := by
      rw [integral_comp_abs (f := fun t : ℝ ↦ t ^ α * Real.exp (-t ^ (2 : ℝ)))]
      congr 1
      refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
      simp
    rw [h0, integral_abs_rpow_mul_exp_neg_abs_rpow two_pos hα]
    simp
  | succ m ih =>
    rw [integral_Ioi_rpow_mul_exp_mul_physicistsHermite_two_mul_succ hα m]
    have hmul : 2 * (2 * (α - 2 * (m : ℝ)) * ∫ x in Ioi (0 : ℝ),
        x ^ α * Real.exp (-x ^ 2) * aeval x (physicistsHermite (2 * m))) =
        2 * (α - 2 * (m : ℝ)) * (2 * ∫ x in Ioi (0 : ℝ),
          x ^ α * Real.exp (-x ^ 2) * aeval x (physicistsHermite (2 * m))) := by ring
    rw [hmul, ih, ascPochhammer_succ_eval, pow_succ (-1 : ℝ), pow_succ (4 : ℝ)]
    ring

/-- Closed-form Gaussian power moment for even-index Hermite functions (`α > -1`):
`∫ x, |x| ^ α * exp (-(x ^ 2 / 2)) * hermiteFunction (2 * m) x` equals
`(-1)^m * 2^m * Γ((α + 1) / 2) * (ascPochhammer ℝ m).eval (-α / 2) / (π^(1/4) * √((2*m)!))`. -/
theorem integral_rpow_abs_mul_exp_mul_hermiteFunction_even {α : ℝ} (hα : -1 < α) (m : ℕ) :
    ∫ x : ℝ, |x| ^ α * Real.exp (-(x ^ 2 / 2)) * hermiteFunction (2 * m) x =
      (-1 : ℝ) ^ m * 2 ^ m * Real.Gamma ((α + 1) / 2) *
        (ascPochhammer ℝ m).eval (-α / 2) /
          (Real.pi ^ (1 / 4 : ℝ) * Real.sqrt ((2 * m).factorial : ℝ)) := by
  have hpt : (fun x : ℝ ↦ |x| ^ α * Real.exp (-(x ^ 2 / 2)) * hermiteFunction (2 * m) x) =
      fun x : ℝ ↦ (|x| ^ α * Real.exp (-x ^ 2) * aeval x (physicistsHermite (2 * m))) /
        Real.sqrt (2 ^ (2 * m) * ((2 * m).factorial : ℝ) * Real.sqrt Real.pi) := by
    ext x
    have hexp : Real.exp (-(x ^ 2 / 2)) * Real.exp (-(x ^ 2 / 2)) = Real.exp (-x ^ 2) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hermiteFunction_eq_physicistsHermite]
    linear_combination
      (|x| ^ α * aeval x (physicistsHermite (2 * m)) /
        Real.sqrt (2 ^ (2 * m) * ((2 * m).factorial : ℝ) * Real.sqrt Real.pi)) * hexp
  have hpi : Real.sqrt (Real.sqrt Real.pi) = Real.pi ^ (1 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul Real.pi_pos.le]; norm_num
  have hden : Real.sqrt ((2 : ℝ) ^ (2 * m) * ((2 * m).factorial : ℝ) * Real.sqrt Real.pi) =
      (2 : ℝ) ^ m * (Real.pi ^ (1 / 4 : ℝ) * Real.sqrt ((2 * m).factorial : ℝ)) := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
      show (2 : ℝ) ^ (2 * m) = ((2 : ℝ) ^ m) ^ 2 by rw [← pow_mul]; ring,
      Real.sqrt_sq (by positivity), hpi]
    ring
  rw [hpt, integral_div, integral_rpow_abs_mul_exp_neg_sq_mul_physicistsHermite_even hα m, hden]
  have h2m_ne : (2 : ℝ) ^ m ≠ 0 := by positivity
  have h4 : (4 : ℝ) ^ m = (2 : ℝ) ^ m * (2 : ℝ) ^ m := by
    rw [← mul_pow]; norm_num
  rw [h4]
  field_simp

/-- For every `d : ℂ` and `k : ℕ`,
`x ↦ Complex.exp (-(x : ℂ) ^ 2 / 2 + d * x) * hermiteFunction k x` is integrable on `ℝ`. -/
theorem integrable_cexp_mul_hermiteFunction (d : ℂ) (k : ℕ) :
    Integrable (fun x : ℝ ↦
      Complex.exp (-(x : ℂ) ^ 2 / 2 + d * (x : ℂ)) * (hermiteFunction k x : ℂ)) := by
  let C : ℝ := SchwartzMap.seminorm ℝ 0 0 (hermiteSchwartzMap k)
  have hC : ∀ x : ℝ, |hermiteFunction k x| ≤ C := fun x ↦ by
    simpa [hermiteSchwartzMap_apply] using SchwartzMap.le_seminorm ℝ 0 0 (hermiteSchwartzMap k) x
  have hb : (0 : ℝ) < (1 / 2 : ℂ).re := by norm_num
  have hquad : Integrable
      (fun x : ℝ ↦ Complex.exp (-(1 / 2 : ℂ) * (x : ℂ) ^ 2 + d * (x : ℂ) + 0)) :=
    integrable_cexp_quadratic hb d 0
  have hmeas : AEStronglyMeasurable
      (fun x : ℝ ↦ Complex.exp (-(x : ℂ) ^ 2 / 2 + d * (x : ℂ)) * (hermiteFunction k x : ℂ))
      volume :=
    ((Complex.continuous_exp.comp (((Complex.continuous_ofReal.pow 2).neg.div_const 2).add
      (continuous_const.mul Complex.continuous_ofReal))).mul
      (Complex.continuous_ofReal.comp (continuous_hermiteFunction k))).aestronglyMeasurable
  refine (hquad.norm.const_mul C).mono' hmeas (Eventually.of_forall fun x ↦ ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hnorm_eq : ‖Complex.exp (-(x : ℂ) ^ 2 / 2 + d * (x : ℂ))‖ =
      ‖Complex.exp (-(1 / 2 : ℂ) * (x : ℂ) ^ 2 + d * (x : ℂ) + 0)‖ := by
    congr 2; ring
  rw [hnorm_eq, mul_comm C _]
  exact mul_le_mul_of_nonneg_left (hC x) (norm_nonneg _)

private lemma integral_cexp_mul_exp_neg_sq_mul_physicistsHermite (d : ℂ) (k : ℕ) :
    ∫ x : ℝ, Complex.exp (d * (x : ℂ)) *
        ((Real.exp (-x ^ 2) * aeval x (physicistsHermite k) : ℝ) : ℂ) =
      ((Real.pi ^ (1 / 2 : ℝ) : ℝ) : ℂ) * Complex.exp (d ^ 2 / 4) * d ^ k := by
  induction k with
  | zero =>
    have hpt : (fun x : ℝ ↦ Complex.exp (d * (x : ℂ)) *
          ((Real.exp (-x ^ 2) * aeval x (physicistsHermite 0) : ℝ) : ℂ)) =
        fun x : ℝ ↦ Complex.exp (-1 * (x : ℂ) ^ 2 + d * (x : ℂ) + 0) := by
      ext x
      rw [physicistsHermite_zero, map_one, mul_one, Complex.ofReal_exp, Complex.ofReal_neg,
        Complex.ofReal_pow, ← Complex.exp_add]
      congr 1; ring
    have hquad := integral_cexp_quadratic (b := -1) (show (-1 : ℂ).re < 0 by norm_num) d 0
    have hpi : (Real.pi / -(-1 : ℂ)) ^ (1 / 2 : ℂ) = ((Real.pi ^ (1 / 2 : ℝ) : ℝ) : ℂ) := by
      rw [neg_neg, div_one, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_cpow Real.pi_pos.le]
    rw [hpt, hquad, hpi]
    simp [div_neg]
  | succ k ih =>
    let u : ℝ → ℂ := fun x ↦ Complex.exp (d * (x : ℂ))
    let u' : ℝ → ℂ := fun x ↦ d * Complex.exp (d * (x : ℂ))
    let v : ℝ → ℂ := fun x ↦ ((Real.exp (-x ^ 2) * aeval x (physicistsHermite k) : ℝ) : ℂ)
    let v' : ℝ → ℂ := fun x ↦ ((-Real.exp (-x ^ 2) * aeval x (physicistsHermite (k + 1)) : ℝ) : ℂ)
    have hu : ∀ x ∈ tsupport v, HasDerivAt u (u' x) x := fun x _ ↦ by
      have hlin : HasDerivAt (fun t : ℝ ↦ d * (t : ℂ)) d x := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul d
      simpa [u, u', mul_comm] using hlin.cexp
    have hv : ∀ x ∈ tsupport u, HasDerivAt v (v' x) x := fun x _ ↦
      (hasDerivAt_exp_neg_sq_mul_physicistsHermite k x).ofReal_comp
    have hint_k : Integrable (u * v) := by
      let c : ℂ := ((Real.sqrt (2 ^ k * (k.factorial : ℝ) * Real.sqrt Real.pi) : ℝ) : ℂ)
      have hpt : u * v = fun x : ℝ ↦
          c * (Complex.exp (-(x : ℂ) ^ 2 / 2 + d * (x : ℂ)) * (hermiteFunction k x : ℂ)) := by
        ext x
        have hc_ne : c ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
        have hexp : ((Real.exp (-x ^ 2) : ℝ) : ℂ) =
            Complex.exp (-(x : ℂ) ^ 2 / 2) * ((Real.exp (-(x ^ 2 / 2)) : ℝ) : ℂ) := by
          rw [Complex.ofReal_exp, Complex.ofReal_exp, ← Complex.exp_add]
          congr 1; push_cast; ring
        have hcexp : Complex.exp (d * (x : ℂ)) * Complex.exp (-(x : ℂ) ^ 2 / 2) =
            Complex.exp (-(x : ℂ) ^ 2 / 2 + d * (x : ℂ)) := by
          rw [← Complex.exp_add]; congr 1; ring
        dsimp only [Pi.mul_apply, u, v]
        rw [hermiteFunction_eq_physicistsHermite, Complex.ofReal_mul, hexp, Complex.ofReal_div,
          Complex.ofReal_mul]
        have hc_eq : ((Real.sqrt (2 ^ k * (k.factorial : ℝ) * Real.sqrt Real.pi) : ℝ) : ℂ) = c :=
          rfl
        rw [hc_eq, ← hcexp]
        field_simp
      rw [hpt]
      exact (integrable_cexp_mul_hermiteFunction d k).const_mul c
    have hint_k1 : Integrable (u * v') := by
      let c : ℂ := ((Real.sqrt (2 ^ (k + 1) * ((k + 1).factorial : ℝ) *
        Real.sqrt Real.pi) : ℝ) : ℂ)
      have hpt : u * v' = fun x : ℝ ↦
          (-c) * (Complex.exp (-(x : ℂ) ^ 2 / 2 + d * (x : ℂ)) *
            (hermiteFunction (k + 1) x : ℂ)) := by
        ext x
        have hc_ne : c ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
        have hexp : ((Real.exp (-x ^ 2) : ℝ) : ℂ) =
            Complex.exp (-(x : ℂ) ^ 2 / 2) * ((Real.exp (-(x ^ 2 / 2)) : ℝ) : ℂ) := by
          rw [Complex.ofReal_exp, Complex.ofReal_exp, ← Complex.exp_add]
          congr 1; push_cast; ring
        have hcexp : Complex.exp (d * (x : ℂ)) * Complex.exp (-(x : ℂ) ^ 2 / 2) =
            Complex.exp (-(x : ℂ) ^ 2 / 2 + d * (x : ℂ)) := by
          rw [← Complex.exp_add]; congr 1; ring
        dsimp only [Pi.mul_apply, u, v']
        rw [hermiteFunction_eq_physicistsHermite, Complex.ofReal_mul, Complex.ofReal_neg, hexp,
          Complex.ofReal_div, Complex.ofReal_mul]
        have hc_eq : ((Real.sqrt (2 ^ (k + 1) * ((k + 1).factorial : ℝ) *
            Real.sqrt Real.pi) : ℝ) : ℂ) = c := rfl
        rw [hc_eq, ← hcexp]
        field_simp
      rw [hpt]
      exact (integrable_cexp_mul_hermiteFunction d (k + 1)).const_mul (-c)
    have hu'v : Integrable (u' * v) := by
      have hpt : u' * v = fun x : ℝ ↦ d * (u x * v x) := by
        ext x; dsimp only [Pi.mul_apply, u', u, v]; ring
      rw [hpt]
      exact hint_k.const_mul d
    have hibp := integral_mul_deriv_eq_deriv_mul_of_integrable hu hv hint_k1 hu'v hint_k
    have hneg_k1 : ∫ x : ℝ, u x * v' x = -∫ x : ℝ, Complex.exp (d * (x : ℂ)) *
        ((Real.exp (-x ^ 2) * aeval x (physicistsHermite (k + 1)) : ℝ) : ℂ) := by
      rw [← integral_neg]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only [u, v']
      push_cast; ring
    have hd_k : ∫ x : ℝ, u' x * v x = d * ∫ x : ℝ, Complex.exp (d * (x : ℂ)) *
        ((Real.exp (-x ^ 2) * aeval x (physicistsHermite k) : ℝ) : ℂ) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only [u', v]; ring
    rw [hneg_k1, hd_k, neg_inj, ih] at hibp
    rw [hibp, pow_succ']
    ring

/-- Closed-form complex-exponential Hermite moment for every `d : ℂ` and `k : ℕ`:
`∫ x, exp (-(x : ℂ) ^ 2 / 2 + d * x) * hermiteFunction k x =`
`(π ^ (1 / 4 : ℝ) : ℂ) * exp (d ^ 2 / 4) / (√(k! : ℝ) : ℂ) * (d / (√2 : ℂ)) ^ k`. -/
theorem integral_cexp_mul_hermiteFunction (d : ℂ) (k : ℕ) :
    ∫ x : ℝ, Complex.exp (-(x : ℂ) ^ 2 / 2 + d * (x : ℂ)) * (hermiteFunction k x : ℂ) =
      ((Real.pi ^ (1 / 4 : ℝ) : ℝ) : ℂ) * Complex.exp (d ^ 2 / 4) /
        (Real.sqrt (k.factorial : ℝ) : ℂ) * (d / (Real.sqrt 2 : ℂ)) ^ k := by
  let c : ℂ := ((Real.sqrt (2 ^ k * (k.factorial : ℝ) * Real.sqrt Real.pi) : ℝ) : ℂ)
  have hpt : (fun x : ℝ ↦
        Complex.exp (-(x : ℂ) ^ 2 / 2 + d * (x : ℂ)) * (hermiteFunction k x : ℂ)) =
      fun x : ℝ ↦ (Complex.exp (d * (x : ℂ)) *
        ((Real.exp (-x ^ 2) * aeval x (physicistsHermite k) : ℝ) : ℂ)) / c := by
    ext x
    have hc_ne : c ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
    have hexp : ((Real.exp (-x ^ 2) : ℝ) : ℂ) =
        Complex.exp (-(x : ℂ) ^ 2 / 2) * ((Real.exp (-(x ^ 2 / 2)) : ℝ) : ℂ) := by
      rw [Complex.ofReal_exp, Complex.ofReal_exp, ← Complex.exp_add]
      congr 1; push_cast; ring
    have hcexp : Complex.exp (d * (x : ℂ)) * Complex.exp (-(x : ℂ) ^ 2 / 2) =
        Complex.exp (-(x : ℂ) ^ 2 / 2 + d * (x : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; ring
    rw [hermiteFunction_eq_physicistsHermite, Complex.ofReal_div, Complex.ofReal_mul,
      Complex.ofReal_mul, hexp]
    have hc_eq : ((Real.sqrt (2 ^ k * (k.factorial : ℝ) * Real.sqrt Real.pi) : ℝ) : ℂ) = c := rfl
    rw [hc_eq, ← hcexp]
    field_simp
  have hpi_sqrt : Real.sqrt (Real.sqrt Real.pi) = Real.pi ^ (1 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul Real.pi_pos.le]; norm_num
  have hden : Real.sqrt ((2 : ℝ) ^ k * (k.factorial : ℝ) * Real.sqrt Real.pi) =
      (Real.sqrt 2) ^ k * Real.sqrt (k.factorial : ℝ) * Real.pi ^ (1 / 4 : ℝ) := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
      sqrt_two_pow, hpi_sqrt]
  rw [hpt, integral_div, integral_cexp_mul_exp_neg_sq_mul_physicistsHermite]
  dsimp only [c]
  rw [hden]
  have hs2 : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr zero_lt_two).ne'
  have hfac : ((Real.sqrt (k.factorial : ℝ) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr k.factorial_pos)).ne'
  have hpi_ne : ((Real.pi ^ (1 / 4 : ℝ) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos Real.pi_pos _).ne'
  have hpi_c : ((Real.pi ^ (1 / 2 : ℝ) : ℝ) : ℂ) =
      ((Real.pi ^ (1 / 4 : ℝ) : ℝ) : ℂ) * ((Real.pi ^ (1 / 4 : ℝ) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.rpow_add Real.pi_pos]; norm_num
  rw [hpi_c, div_pow]
  push_cast
  field_simp

/-! ### 5. Base and Sharpness Witnesses -/

/-- Base origin-value witness at `n = 2`: `hermiteFunction 2 0 = -π ^ (-(1 / 4 : ℝ)) / √2`. -/
theorem hermiteFunction_two_zero_witness :
    hermiteFunction 2 0 = -Real.pi ^ (-(1 / 4 : ℝ)) / Real.sqrt 2 := by
  have h := hermiteFunction_two_mul_zero 1
  rw [mul_one, pow_one, Real.centralBinomHalf_one, Real.sqrt_div zero_le_one, Real.sqrt_one] at h
  rw [h]; ring

/-- Sharpness witness for the two-sided Wallis bounds at `r = 1`: both inequalities are strict at
`n = 2`,
`π ^ (-(1 / 2 : ℝ)) * (3 / 2) ^ (-(1 / 4 : ℝ)) < |hermiteFunction 2 0| < π ^ (-(1 / 2 : ℝ))`. -/
theorem wallis_hermite_origin_one_witness :
    Real.pi ^ (-(1 / 2 : ℝ)) * (3 / 2 : ℝ) ^ (-(1 / 4 : ℝ)) < |hermiteFunction 2 0| ∧
      |hermiteFunction 2 0| < Real.pi ^ (-(1 / 2 : ℝ)) := by
  have hval : |hermiteFunction 2 0| = Real.pi ^ (-(1 / 4 : ℝ)) / Real.sqrt 2 := by
    rw [hermiteFunction_two_zero_witness, neg_div, abs_neg,
      abs_of_pos (div_pos (Real.rpow_pos_of_pos Real.pi_pos _) (Real.sqrt_pos.mpr zero_lt_two))]
  have hpi3 : (8 : ℝ) / 3 < Real.pi := by linarith [Real.pi_gt_three]
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  have hleft4 : ((3 / 2 : ℝ) ^ (-(1 / 4 : ℝ))) ^ 4 < (Real.pi ^ (1 / 4 : ℝ) / Real.sqrt 2) ^ 4 := by
    rw [← Real.rpow_natCast ((3 / 2 : ℝ) ^ (-(1 / 4 : ℝ))) 4, ← Real.rpow_mul (by norm_num),
      div_pow, ← Real.rpow_natCast (Real.pi ^ (1 / 4 : ℝ)) 4, ← Real.rpow_mul Real.pi_pos.le,
      show (Real.sqrt 2) ^ 4 = (Real.sqrt 2 ^ 2) ^ 2 by ring, Real.sq_sqrt zero_le_two]
    norm_num
    linarith
  have hleft : (3 / 2 : ℝ) ^ (-(1 / 4 : ℝ)) < Real.pi ^ (1 / 4 : ℝ) / Real.sqrt 2 :=
    lt_of_pow_lt_pow_left₀ 4 (by positivity) hleft4
  have hright4 : (Real.pi ^ (1 / 4 : ℝ) / Real.sqrt 2) ^ 4 < 1 ^ 4 := by
    rw [div_pow, ← Real.rpow_natCast (Real.pi ^ (1 / 4 : ℝ)) 4, ← Real.rpow_mul Real.pi_pos.le,
      show (Real.sqrt 2) ^ 4 = (Real.sqrt 2 ^ 2) ^ 2 by ring, Real.sq_sqrt zero_le_two]
    norm_num
    linarith
  have hright : Real.pi ^ (1 / 4 : ℝ) / Real.sqrt 2 < 1 :=
    lt_of_pow_lt_pow_left₀ 4 zero_le_one hright4
  have hpi_rel : Real.pi ^ (-(1 / 2 : ℝ)) * Real.pi ^ (1 / 4 : ℝ) = Real.pi ^ (-(1 / 4 : ℝ)) := by
    rw [← Real.rpow_add Real.pi_pos]; norm_num
  have hpi_pos : 0 < Real.pi ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos Real.pi_pos _
  refine ⟨?_, ?_⟩
  · rw [hval, ← hpi_rel, mul_div_assoc]
    exact mul_lt_mul_of_pos_left hleft hpi_pos
  · rw [hval, ← hpi_rel, mul_div_assoc]
    simpa only [mul_one] using mul_lt_mul_of_pos_left hright hpi_pos

end Real
