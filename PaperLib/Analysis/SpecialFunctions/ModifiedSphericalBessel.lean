module

public import PaperLib.Analysis.Approximation.LegendreProjection
public import PaperLib.Analysis.SpecialFunctions.SphericalBessel.Basic
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Modified Spherical Bessel Functions and Exponential Legendre Expansions

Develops higher-order endpoint derivatives of classical Legendre polynomials $P_n^{(k)}(\pm 1)$,
the modified spherical Bessel functions of the first kind `Complex.sphericalBesselI`, their
imaginary-argument bridge to `Complex.sphericalBesselJ`, the DLMF §10.47.7 Gamma-function series,
parity, low-degree hyperbolic closed forms, three-term recurrences, entireness, global exponential
bounds, small-argument Taylor remainder asymptotics, the Sonine–Gegenbauer exponential Legendre
projections, Ahmad's repeated integration-by-parts boundary identity, and Bauer's plane-wave
Legendre expansion on $[-1, 1]$.

## Main declarations

* `Polynomial.iterate_derivative_legendre_eval_one`,
  `Polynomial.iterate_derivative_legendre_eval_one_pos`,
  `Polynomial.iterate_derivative_legendre_eval_neg_one`.
* `Complex.sphericalBesselITerm`, `Complex.sphericalBesselI`,
  `Complex.sphericalBesselITerm_eq_mul_sphericalBesselJTerm`,
  `Complex.sphericalBesselI_eq_mul_sphericalBesselJ`, `Complex.summable_sphericalBesselITerm`,
  `Complex.hasSum_sphericalBesselI`, `Complex.hasSum_sphericalBesselI_gamma`,
  `Complex.sphericalBesselI_eq_tsum_gamma`.
* `Complex.sphericalBesselI_zero_arg`, `Complex.sphericalBesselI_succ_zero_arg`,
  `Complex.sphericalBesselI_neg`, `Complex.sphericalBesselI_zero_eq`,
  `Complex.sphericalBesselI_one_eq`, `Complex.mul_sphericalBesselI_add_two`,
  `Complex.sphericalBesselI_add_two`, `Complex.analyticAt_sphericalBesselI`,
  `Complex.differentiable_sphericalBesselI`, `Complex.continuous_sphericalBesselI`.
* `Complex.sphericalBesselITerm_zero_eq_factorial`, `Complex.norm_sphericalBesselI_le`,
  `Complex.sphericalBesselI_sub_term_zero_isBigO`,
  `Complex.sphericalBesselI_sub_two_terms_isBigO`.
* `Complex.integral_exp_mul_legendre`, `Complex.integral_exp_neg_mul_legendre`,
  `Complex.exp_legendre_boundary_sum_eq_sphericalBesselI`.
* `Complex.hasSum_sphericalBesselI_mul_legendre`,
  `Complex.hasSum_sphericalBesselI_mul_legendre_cos`, `Complex.hasSum_sphericalBesselI_exp`.
* `Polynomial.iterate_derivative_legendre_eval_one_two_one`,
  `Polynomial.not_iterate_derivative_legendre_eval_one_pos_of_lt`,
  `Complex.sphericalBesselI_zero_ne_sinh_div_zero`, `Complex.sphericalBesselI_one_at_one`,
  `Complex.sphericalBesselI_one_at_one_ne_zero`, `Complex.exp_legendre_boundary_sum_one_zero_ne`.

## References

* Mathias Dufresne-Piché, Siva Nadarajah, *On the Superconvergence of ESFR Schemes*,
  arXiv:2510.24111 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Nat Topology

namespace Polynomial

/-! ### Higher-order endpoint derivatives of classical Legendre polynomials -/

private lemma iterate_derivative_legendre_eval_one_of_le (n : ℕ) :
    ∀ k : ℕ, k ≤ n →
      (derivative^[k] (legendre n)).eval 1 =
        ((n + k).factorial : ℝ) / ((2 ^ k * k.factorial * (n - k).factorial : ℕ) : ℝ)
  | 0, _ => by
    rw [Function.iterate_zero_apply, legendre_eval_one]
    simp [Nat.factorial_ne_zero]
  | k + 1, hk => by
    have hk_le : k ≤ n := Nat.le_of_succ_le hk
    have ih := iterate_derivative_legendre_eval_one_of_le n k hk_le
    have hode := iterate_derivative_legendre_eval_ode n k 1
    rw [one_pow, sub_self, zero_mul, zero_sub, mul_one] at hode
    have h2k : 2 * ((k : ℝ) + 1) ≠ 0 := by positivity
    have hstep : (derivative^[k + 1] (legendre n)).eval 1 =
        (((n : ℝ) - k) * ((n : ℝ) + k + 1) / (2 * ((k : ℝ) + 1))) *
          (derivative^[k] (legendre n)).eval 1 := by
      rw [div_mul_eq_mul_div, eq_div_iff h2k]
      linarith
    rw [hstep, ih]
    have hnk_sub : n - k = (n - (k + 1)) + 1 := by omega
    have hfac_sub : (n - k).factorial = (n - k) * (n - (k + 1)).factorial := by
      conv_lhs => rw [hnk_sub, Nat.factorial_succ, ← hnk_sub]
    have hfac_add : (n + (k + 1)).factorial = (n + k + 1) * (n + k).factorial := by
      rw [show n + (k + 1) = (n + k) + 1 by omega, Nat.factorial_succ]
    have hfac_k : (k + 1).factorial = (k + 1) * k.factorial := Nat.factorial_succ k
    have hpow2 : 2 ^ (k + 1) = 2 * 2 ^ k := pow_succ' 2 k
    have hnk_real : (n : ℝ) - k ≠ 0 :=
      sub_ne_zero.mpr (by exact_mod_cast (by omega : n ≠ k))
    have hk1_ne : (k : ℝ) + 1 ≠ 0 := by positivity
    have hf1_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hf2_ne : ((n - (k + 1)).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - (k + 1)))
    have hpow2_ne : (2 : ℝ) ^ k ≠ 0 := pow_ne_zero k two_ne_zero
    rw [hfac_add, hpow2, hfac_k, hfac_sub]
    push_cast [hk_le]
    field_simp [hnk_real, hk1_ne, hf1_ne, hf2_ne, hpow2_ne]

/-- Exact closed form for the `k`-th derivative of `Polynomial.legendre n` at `1`:
`(derivative^[k] (legendre n)).eval 1 = (n + k)! / (2^k * k! * (n - k)!)` for `k ≤ n`,
and `0` for `k > n`. -/
theorem iterate_derivative_legendre_eval_one (n k : ℕ) :
    (derivative^[k] (legendre n)).eval 1 =
      if k ≤ n then
        ((n + k).factorial : ℝ) / ((2 ^ k * k.factorial * (n - k).factorial : ℕ) : ℝ)
      else 0 := by
  split_ifs with hk
  · exact iterate_derivative_legendre_eval_one_of_le n k hk
  · have hlt : (legendre n).natDegree < k := by rw [natDegree_legendre]; omega
    rw [iterate_derivative_eq_zero hlt, eval_zero]

/-- Strict positivity of `(derivative^[k] (legendre n)).eval 1` whenever `k ≤ n`. -/
theorem iterate_derivative_legendre_eval_one_pos {n k : ℕ} (hk : k ≤ n) :
    0 < (derivative^[k] (legendre n)).eval 1 := by
  simp only [iterate_derivative_legendre_eval_one, hk, ↓reduceIte]
  have hden : 0 < 2 ^ k * k.factorial * (n - k).factorial :=
    Nat.mul_pos (Nat.mul_pos (pow_pos (by omega) k) (Nat.factorial_pos k))
      (Nat.factorial_pos (n - k))
  exact div_pos (Nat.cast_pos.mpr (Nat.factorial_pos (n + k))) (Nat.cast_pos.mpr hden)

/-- Endpoint parity for higher derivatives of `Polynomial.legendre`:
`(derivative^[k] (legendre n)).eval (-1) = (-1)^ (n + k) * (derivative^[k] (legendre n)).eval 1`.
-/
theorem iterate_derivative_legendre_eval_neg_one (n k : ℕ) :
    (derivative^[k] (legendre n)).eval (-1) =
      (-1 : ℝ) ^ (n + k) * (derivative^[k] (legendre n)).eval 1 := by
  have h := congr_arg (eval (1 : ℝ)) (iterate_derivative_legendre_comp_neg n k)
  simpa only [eval_comp, eval_neg, eval_X, eval_one, eval_mul, eval_C] using h

/-- Non-vacuity witness: `(derivative (legendre 2)).eval 1 = 3`. -/
theorem iterate_derivative_legendre_eval_one_two_one :
    (derivative^[1] (legendre 2)).eval 1 = 3 := by
  rw [iterate_derivative_legendre_eval_one 2 1]
  norm_num [Nat.factorial]

/-- Sharpness witness for `k ≤ n` in `Polynomial.iterate_derivative_legendre_eval_one_pos`:
for `n = 1` and `k = 2`, the second derivative vanishes at `1`. -/
theorem not_iterate_derivative_legendre_eval_one_pos_of_lt :
    ¬ (0 < (derivative^[2] (legendre 1)).eval 1) := by
  rw [iterate_derivative_legendre_eval_one 1 2]
  norm_num

end Polynomial

namespace Complex

/-! ### Modified spherical Bessel functions of the first kind -/

/-- The `k`-th power-series summand `z^{n + 2k} / (2^k k! (2(n+k)+1)!!)` of `i_n^{(1)}(z)`. -/
noncomputable def sphericalBesselITerm (n k : ℕ) (z : ℂ) : ℂ :=
  z ^ (n + 2 * k) / ((2 ^ k * k.factorial * (2 * (n + k) + 1)‼ : ℕ) : ℂ)

theorem sphericalBesselITerm_def (n k : ℕ) (z : ℂ) :
    sphericalBesselITerm n k z =
      z ^ (n + 2 * k) / ((2 ^ k * k.factorial * (2 * (n + k) + 1)‼ : ℕ) : ℂ) := rfl

@[simp, grind =]
theorem sphericalBesselITerm_zero_right (n : ℕ) (z : ℂ) :
    sphericalBesselITerm n 0 z = z ^ n / ((2 * n + 1)‼ : ℂ) := by
  simp [sphericalBesselITerm_def]

@[simp, grind =]
theorem sphericalBesselITerm_succ_zero_arg (n k : ℕ) :
    sphericalBesselITerm n (k + 1) 0 = 0 := by
  simp [sphericalBesselITerm_def, zero_pow (by omega : n + 2 * (k + 1) ≠ 0)]

/-- The modified spherical Bessel function of the first kind `i_n^{(1)}(z)`, defined on `ℂ` by
its power series. -/
noncomputable def sphericalBesselI (n : ℕ) (z : ℂ) : ℂ :=
  ∑' k : ℕ, sphericalBesselITerm n k z

theorem sphericalBesselI_def (n : ℕ) (z : ℂ) :
    sphericalBesselI n z = ∑' k : ℕ, sphericalBesselITerm n k z := rfl

/-- Termwise relation between `sphericalBesselITerm` and `sphericalBesselJTerm`:
`sphericalBesselITerm n k z = (-I) ^ n * sphericalBesselJTerm n k (I * z)`. -/
theorem sphericalBesselITerm_eq_mul_sphericalBesselJTerm (n k : ℕ) (z : ℂ) :
    sphericalBesselITerm n k z = (-I) ^ n * sphericalBesselJTerm n k (I * z) := by
  rw [sphericalBesselITerm_def, sphericalBesselJTerm_def, mul_pow, pow_add I n (2 * k),
    pow_mul I 2 k, I_sq]
  have hI : (-I) ^ n * I ^ n = 1 := by
    rw [← mul_pow, show (-I) * I = (1 : ℂ) by linear_combination -I_sq, one_pow]
  have hk : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by rw [← mul_pow]; norm_num
  calc z ^ (n + 2 * k) / ((2 ^ k * k.factorial * (2 * (n + k) + 1)‼ : ℕ) : ℂ)
      = ((-I) ^ n * I ^ n) * ((-1 : ℂ) ^ k * (-1 : ℂ) ^ k) * z ^ (n + 2 * k) /
          ((2 ^ k * k.factorial * (2 * (n + k) + 1)‼ : ℕ) : ℂ) := by rw [hI, hk]; ring
    _ = (-I) ^ n * ((-1 : ℂ) ^ k * (I ^ n * (-1 : ℂ) ^ k * z ^ (n + 2 * k)) /
          ((2 ^ k * k.factorial * (2 * (n + k) + 1)‼ : ℕ) : ℂ)) := by ring

/-- Unconditional summability of the power series defining `Complex.sphericalBesselI n z`. -/
theorem summable_sphericalBesselITerm (n : ℕ) (z : ℂ) :
    Summable fun k : ℕ ↦ sphericalBesselITerm n k z :=
  ((summable_sphericalBesselJTerm n (I * z)).mul_left ((-I) ^ n)).congr fun k ↦
    (sphericalBesselITerm_eq_mul_sphericalBesselJTerm n k z).symm

/-- The power series `sphericalBesselITerm n · z` sums to `sphericalBesselI n z`. -/
theorem hasSum_sphericalBesselI (n : ℕ) (z : ℂ) :
    HasSum (fun k : ℕ ↦ sphericalBesselITerm n k z) (sphericalBesselI n z) :=
  (summable_sphericalBesselITerm n z).hasSum

/-- Imaginary-argument bridge `i_n^{(1)}(z) = (-i)^n j_n(iz)` valid for all `z : ℂ`. -/
theorem sphericalBesselI_eq_mul_sphericalBesselJ (n : ℕ) (z : ℂ) :
    sphericalBesselI n z = (-I) ^ n * sphericalBesselJ n (I * z) :=
  (hasSum_sphericalBesselI n z).unique
    (((hasSum_sphericalBesselJ n (I * z)).mul_left ((-I) ^ n)).congr_fun fun k ↦
      sphericalBesselITerm_eq_mul_sphericalBesselJTerm n k z)

private lemma sqrt_pi_eq_gamma_one_half : (Real.sqrt Real.pi : ℂ) = Gamma (1 / 2) := by
  rw [Gamma_one_half_eq, Real.sqrt_eq_rpow, Complex.ofReal_cpow Real.pi_pos.le]
  norm_num

private lemma gamma_nat_add_three_halves :
    ∀ m : ℕ, Gamma ((m : ℂ) + 3 / 2) =
      ((2 * m + 1)‼ : ℂ) * (Real.sqrt Real.pi : ℂ) / (2 : ℂ) ^ (m + 1)
  | 0 => by
    rw [Nat.cast_zero, zero_add, show (3 / 2 : ℂ) = (1 / 2 : ℂ) + 1 by norm_num,
      Gamma_add_one (1 / 2 : ℂ) (by norm_num), ← sqrt_pi_eq_gamma_one_half]
    norm_num [Nat.doubleFactorial]; ring
  | m + 1 => by
    have hne : (m : ℂ) + 3 / 2 ≠ 0 := by
      intro h
      have hre := congr_arg Complex.re h
      norm_num at hre
      linarith [Nat.cast_nonneg (α := ℝ) m]
    rw [Nat.cast_add, Nat.cast_one, show (m : ℂ) + 1 + 3 / 2 = ((m : ℂ) + 3 / 2) + 1 by ring,
      Gamma_add_one ((m : ℂ) + 3 / 2) hne, gamma_nat_add_three_halves m,
      show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by omega, Nat.doubleFactorial_add_two,
      pow_succ (2 : ℂ)]
    push_cast; ring

/-- DLMF §10.47.7 Gamma-function power-series representation of `Complex.sphericalBesselI n z`. -/
theorem hasSum_sphericalBesselI_gamma (n : ℕ) (z : ℂ) :
    HasSum (fun k : ℕ ↦ ((Real.sqrt Real.pi : ℂ) / 2) * (z / 2) ^ (2 * k + n) /
      ((k.factorial : ℂ) * Complex.Gamma ((k : ℂ) + n + 3 / 2))) (sphericalBesselI n z) := by
  refine (hasSum_sphericalBesselI n z).congr_fun fun k ↦ ?_
  have hpi_ne : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr Real.pi_pos)
  have hgam : Gamma ((k : ℂ) + n + 3 / 2) =
      ((2 * (n + k) + 1)‼ : ℂ) * (Real.sqrt Real.pi : ℂ) / (2 : ℂ) ^ (k + n + 1) := by
    rw [show (k : ℂ) + n + 3 / 2 = ((k + n : ℕ) : ℂ) + 3 / 2 by push_cast; ring,
      gamma_nat_add_three_halves (k + n), add_comm k n]
  have hdf_ne : ((2 * (n + k) + 1)‼ : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.doubleFactorial_pos _).ne'
  have hfac_ne : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have h2k_ne : (2 : ℂ) ^ k ≠ 0 := pow_ne_zero k two_ne_zero
  have h2nk_ne : (2 : ℂ) ^ (n + 2 * k) ≠ 0 := pow_ne_zero (n + 2 * k) two_ne_zero
  have h2kn1_ne : (2 : ℂ) ^ (k + n + 1) ≠ 0 := pow_ne_zero (k + n + 1) two_ne_zero
  have hpow2 : (2 : ℂ) ^ (k + n + 1) = (2 : ℂ) * (2 : ℂ) ^ k * (2 : ℂ) ^ n := by
    rw [pow_succ', pow_add]; ring
  have hpow2' : (2 : ℂ) ^ (n + 2 * k) = (2 : ℂ) ^ k * (2 : ℂ) ^ k * (2 : ℂ) ^ n := by
    rw [pow_add, two_mul, pow_add]; ring
  rw [sphericalBesselITerm_def, hgam, div_pow, show 2 * k + n = n + 2 * k by omega]
  push_cast
  field_simp [hpi_ne, hdf_ne, hfac_ne, h2k_ne, h2nk_ne, h2kn1_ne]
  rw [hpow2, hpow2']; ring

/-- Series equality expressing `Complex.sphericalBesselI n z` via the Gamma power series. -/
theorem sphericalBesselI_eq_tsum_gamma (n : ℕ) (z : ℂ) :
    sphericalBesselI n z =
      ∑' k : ℕ, ((Real.sqrt Real.pi : ℂ) / 2) * (z / 2) ^ (2 * k + n) /
        ((k.factorial : ℂ) * Complex.Gamma ((k : ℂ) + n + 3 / 2)) :=
  (hasSum_sphericalBesselI_gamma n z).tsum_eq.symm

/-! ### Origin values, parity, low-degree closed forms, and three-term recurrence -/

@[simp, grind =]
theorem sphericalBesselI_zero_arg : sphericalBesselI 0 0 = 1 := by
  simp [sphericalBesselI_eq_mul_sphericalBesselJ]

@[simp, grind =]
theorem sphericalBesselI_succ_zero_arg (n : ℕ) : sphericalBesselI (n + 1) 0 = 0 := by
  simp [sphericalBesselI_eq_mul_sphericalBesselJ]

/-- Parity identity `i_n^{(1)}(-z) = (-1)^n i_n^{(1)}(z)` for all `z : ℂ`. -/
theorem sphericalBesselI_neg (n : ℕ) (z : ℂ) :
    sphericalBesselI n (-z) = (-1 : ℂ) ^ n * sphericalBesselI n z := by
  refine (hasSum_sphericalBesselI n (-z)).unique
    (((hasSum_sphericalBesselI n z).mul_left ((-1 : ℂ) ^ n)).congr_fun fun k ↦ ?_)
  rw [sphericalBesselITerm_def, sphericalBesselITerm_def, neg_eq_neg_one_mul, mul_pow, pow_add,
    pow_mul (-1 : ℂ) 2 k, show (-1 : ℂ) ^ 2 = 1 by norm_num, one_pow, mul_one]
  ring

/-- Closed form `i_0^{(1)}(z) = sinh z / z` for `z ≠ 0`. -/
theorem sphericalBesselI_zero_eq {z : ℂ} (hz : z ≠ 0) :
    sphericalBesselI 0 z = Complex.sinh z / z := by
  rw [sphericalBesselI_eq_mul_sphericalBesselJ 0 z, pow_zero, one_mul,
    sphericalBesselJ_zero_eq (mul_ne_zero I_ne_zero hz), mul_comm I z, sin_mul_I]
  field_simp [I_ne_zero, hz]

/-- Closed form `i_1^{(1)}(z) = cosh z / z - sinh z / z^2` for `z ≠ 0`. -/
theorem sphericalBesselI_one_eq {z : ℂ} (hz : z ≠ 0) :
    sphericalBesselI 1 z = Complex.cosh z / z - Complex.sinh z / z ^ 2 := by
  rw [sphericalBesselI_eq_mul_sphericalBesselJ 1 z, pow_one,
    sphericalBesselJ_one_eq (mul_ne_zero I_ne_zero hz), mul_comm I z, sin_mul_I, cos_mul_I]
  field_simp [hz, I_ne_zero]
  ring

/-- Global polynomial-form three-term recurrence
`z * i_{n+2}^{(1)}(z) = z * i_n^{(1)}(z) - (2n + 3) * i_{n+1}^{(1)}(z)` valid for all `z : ℂ`. -/
theorem mul_sphericalBesselI_add_two (n : ℕ) (z : ℂ) :
    z * sphericalBesselI (n + 2) z =
      z * sphericalBesselI n z - (2 * (n : ℂ) + 3) * sphericalBesselI (n + 1) z := by
  have hrec := mul_sphericalBesselJ_add_two n (I * z)
  have hj (m : ℕ) : sphericalBesselJ m (I * z) = I ^ m * sphericalBesselI m z := by
    rw [sphericalBesselI_eq_mul_sphericalBesselJ, ← mul_assoc, ← mul_pow,
      show I * (-I) = (1 : ℂ) by linear_combination -I_sq, one_pow, one_mul]
  rw [hj (n + 2), hj n, hj (n + 1)] at hrec
  have hmult := congr_arg (fun w : ℂ ↦ (-I) ^ (n + 1) * w) hrec
  have hp : (-I) ^ (n + 1) * I ^ (n + 1) = 1 := by
    rw [← mul_pow, show (-I) * I = (1 : ℂ) by linear_combination -I_sq, one_pow]
  have hpow0 : (-I) ^ (n + 1) * ((I * z) * (I ^ (n + 2) * sphericalBesselI (n + 2) z)) =
      -(z * sphericalBesselI (n + 2) z) := by
    rw [show I ^ (n + 2) = I * I ^ (n + 1) by rw [pow_succ']]
    calc (-I) ^ (n + 1) * (I * z * (I * I ^ (n + 1) * sphericalBesselI (n + 2) z))
        = ((-I) ^ (n + 1) * I ^ (n + 1)) * I ^ 2 * (z * sphericalBesselI (n + 2) z) := by ring
      _ = 1 * (-1) * (z * sphericalBesselI (n + 2) z) := by rw [hp, I_sq]
      _ = -(z * sphericalBesselI (n + 2) z) := by ring
  have hpow1 : (-I) ^ (n + 1) * ((I * z) * (I ^ n * sphericalBesselI n z)) =
      z * sphericalBesselI n z := by
    calc (-I) ^ (n + 1) * (I * z * (I ^ n * sphericalBesselI n z))
        = ((-I) ^ (n + 1) * (I ^ n * I)) * (z * sphericalBesselI n z) := by ring
      _ = ((-I) ^ (n + 1) * I ^ (n + 1)) * (z * sphericalBesselI n z) := by rw [← pow_succ]
      _ = z * sphericalBesselI n z := by rw [hp, one_mul]
  have hpow2 : (-I) ^ (n + 1) * ((2 * (n : ℂ) + 3) * (I ^ (n + 1) * sphericalBesselI (n + 1) z)) =
      (2 * (n : ℂ) + 3) * sphericalBesselI (n + 1) z := by
    calc (-I) ^ (n + 1) * ((2 * (n : ℂ) + 3) * (I ^ (n + 1) * sphericalBesselI (n + 1) z))
        = ((-I) ^ (n + 1) * I ^ (n + 1)) * ((2 * (n : ℂ) + 3) * sphericalBesselI (n + 1) z) := by
            ring
      _ = (2 * (n : ℂ) + 3) * sphericalBesselI (n + 1) z := by rw [hp, one_mul]
  rw [mul_add, hpow0, hpow1, hpow2] at hmult
  linear_combination -hmult

/-- Three-term contiguous recurrence
`i_{n+2}^{(1)}(z) = i_n^{(1)}(z) - ((2n + 3) / z) * i_{n+1}^{(1)}(z)` for `z ≠ 0`. -/
theorem sphericalBesselI_add_two (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    sphericalBesselI (n + 2) z =
      sphericalBesselI n z - (2 * (n : ℂ) + 3) / z * sphericalBesselI (n + 1) z := by
  refine mul_left_cancel₀ hz ?_
  have h := mul_sphericalBesselI_add_two n z
  field_simp [hz]
  linear_combination h

/-! ### Entireness, exponential upper bound, and Taylor remainder estimates -/

/-- `Complex.sphericalBesselI n` is complex differentiable on `ℂ`. -/
@[fun_prop]
theorem differentiable_sphericalBesselI (n : ℕ) : Differentiable ℂ (sphericalBesselI n) := by
  rw [show sphericalBesselI n = fun z : ℂ ↦ (-I) ^ n * sphericalBesselJ n (I * z) from
    funext (sphericalBesselI_eq_mul_sphericalBesselJ n)]
  exact ((differentiable_sphericalBesselJ n).comp (differentiable_id.const_mul I)).const_mul _

/-- `Complex.sphericalBesselI n` is complex analytic at every point `z : ℂ`. -/
@[fun_prop]
theorem analyticAt_sphericalBesselI (n : ℕ) (z : ℂ) : AnalyticAt ℂ (sphericalBesselI n) z :=
  (differentiable_sphericalBesselI n).analyticAt z

/-- `Complex.sphericalBesselI n` is continuous on `ℂ`. -/
@[fun_prop]
theorem continuous_sphericalBesselI (n : ℕ) : Continuous (sphericalBesselI n) :=
  (differentiable_sphericalBesselI n).continuous

private lemma odd_factorial_eq_pow_mul_doubleFactorial (n : ℕ) :
    (2 * n + 1).factorial = 2 ^ n * n.factorial * (2 * n + 1)‼ := by
  rw [Nat.factorial_eq_mul_doubleFactorial, Nat.doubleFactorial_two_mul, mul_comm]

/-- Factorial form of the leading summand:
`sphericalBesselITerm n 0 z = (2^n n! / (2n + 1)!) * z^n`. -/
theorem sphericalBesselITerm_zero_eq_factorial (n : ℕ) (z : ℂ) :
    sphericalBesselITerm n 0 z =
      ((2 ^ n * n.factorial : ℕ) : ℂ) / ((2 * n + 1).factorial : ℂ) * z ^ n := by
  have h2n : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero n two_ne_zero
  have hf : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hdf : ((2 * n + 1)‼ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.doubleFactorial_pos _).ne'
  rw [sphericalBesselITerm_zero_right, odd_factorial_eq_pow_mul_doubleFactorial n]
  push_cast
  field_simp [h2n, hf, hdf]

private lemma doubleFactorial_odd_le_add (n : ℕ) :
    ∀ k : ℕ, (2 * n + 1)‼ ≤ (2 * (n + k) + 1)‼
  | 0 => le_rfl
  | k + 1 => by
    rw [show 2 * (n + (k + 1)) + 1 = (2 * (n + k) + 1) + 2 by omega, Nat.doubleFactorial_add_two]
    exact (doubleFactorial_odd_le_add n k).trans (Nat.le_mul_of_pos_left _ (by omega))

private lemma norm_sphericalBesselITerm (n k : ℕ) (z : ℂ) :
    ‖sphericalBesselITerm n k z‖ =
      ‖z‖ ^ (n + 2 * k) / ((2 ^ k * k.factorial * (2 * (n + k) + 1)‼ : ℕ) : ℝ) := by
  rw [sphericalBesselITerm_def, norm_div, norm_pow, norm_natCast]

/-- Global exponential modulus bound
`‖i_n^{(1)}(z)‖ ≤ ‖z‖^n * Real.exp (‖z‖^2) / (2n + 1)!!` for all `z : ℂ`. -/
theorem norm_sphericalBesselI_le (n : ℕ) (z : ℂ) :
    ‖sphericalBesselI n z‖ ≤ ‖z‖ ^ n * Real.exp (‖z‖ ^ 2) / ((2 * n + 1)‼ : ℝ) := by
  have hterm : ∀ k : ℕ,
      ‖sphericalBesselITerm n k z‖ ≤
        (‖z‖ ^ n / ((2 * n + 1)‼ : ℝ)) * ((‖z‖ ^ 2) ^ k / (k.factorial : ℝ)) := fun k ↦ by
    rw [norm_sphericalBesselITerm, pow_add, pow_mul, div_mul_div_comm]
    refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
    exact_mod_cast (calc (2 * n + 1)‼ * k.factorial
        = 1 * k.factorial * (2 * n + 1)‼ := by ring
      _ ≤ 2 ^ k * k.factorial * (2 * (n + k) + 1)‼ :=
        Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.one_le_pow k 2 (by omega)))
          (doubleFactorial_odd_le_add n k))
  have hsum_exp : HasSum (fun k : ℕ ↦ (‖z‖ ^ 2) ^ k / (k.factorial : ℝ))
      (Real.exp (‖z‖ ^ 2)) := by
    simpa only [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) (‖z‖ ^ 2)
  have hsum_norm : Summable fun k : ℕ ↦ ‖sphericalBesselITerm n k z‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm
      (hsum_exp.summable.mul_left (‖z‖ ^ n / ((2 * n + 1)‼ : ℝ)))
  calc ‖sphericalBesselI n z‖
      ≤ ∑' k : ℕ, ‖sphericalBesselITerm n k z‖ := norm_tsum_le_tsum_norm hsum_norm
    _ ≤ ∑' k : ℕ, (‖z‖ ^ n / ((2 * n + 1)‼ : ℝ)) * ((‖z‖ ^ 2) ^ k / (k.factorial : ℝ)) :=
        hsum_norm.tsum_le_tsum hterm (hsum_exp.summable.mul_left _)
    _ = (‖z‖ ^ n / ((2 * n + 1)‼ : ℝ)) * Real.exp (‖z‖ ^ 2) :=
        (hsum_exp.mul_left _).tsum_eq
    _ = ‖z‖ ^ n * Real.exp (‖z‖ ^ 2) / ((2 * n + 1)‼ : ℝ) := by ring

private lemma norm_sphericalBesselI_sub_partial_sum_le (n m : ℕ) (z : ℂ) :
    ‖sphericalBesselI n z - ∑ j ∈ Finset.range m, sphericalBesselITerm n j z‖ ≤
      ‖z‖ ^ (n + 2 * m) * Real.exp (‖z‖ ^ 2) := by
  have hshift := (hasSum_nat_add_iff' m).mpr (hasSum_sphericalBesselI n z)
  have hterm : ∀ k : ℕ,
      ‖sphericalBesselITerm n (k + m) z‖ ≤
        ‖z‖ ^ (n + 2 * m) * ((‖z‖ ^ 2) ^ k / (k.factorial : ℝ)) := fun k ↦ by
    rw [norm_sphericalBesselITerm, show n + 2 * (k + m) = (n + 2 * m) + 2 * k by omega,
      pow_add, pow_mul, mul_div_assoc]
    refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity)
      (Nat.cast_pos.mpr (Nat.factorial_pos k)) ?_) (by positivity)
    exact_mod_cast (calc k.factorial = 1 * k.factorial * 1 := by ring
      _ ≤ 2 ^ (k + m) * (k + m).factorial * (2 * (n + (k + m)) + 1)‼ :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.one_le_pow _ 2 (by omega))
          (Nat.factorial_le (Nat.le_add_right k m))) (Nat.doubleFactorial_pos _))
  have hsum_exp : HasSum (fun k : ℕ ↦ (‖z‖ ^ 2) ^ k / (k.factorial : ℝ))
      (Real.exp (‖z‖ ^ 2)) := by
    simpa only [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) (‖z‖ ^ 2)
  have hsum_norm : Summable fun k : ℕ ↦ ‖sphericalBesselITerm n (k + m) z‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm
      (hsum_exp.summable.mul_left (‖z‖ ^ (n + 2 * m)))
  rw [← hshift.tsum_eq]
  calc ‖∑' k : ℕ, sphericalBesselITerm n (k + m) z‖
      ≤ ∑' k : ℕ, ‖sphericalBesselITerm n (k + m) z‖ := norm_tsum_le_tsum_norm hsum_norm
    _ ≤ ∑' k : ℕ, ‖z‖ ^ (n + 2 * m) * ((‖z‖ ^ 2) ^ k / (k.factorial : ℝ)) :=
        hsum_norm.tsum_le_tsum hterm (hsum_exp.summable.mul_left _)
    _ = ‖z‖ ^ (n + 2 * m) * Real.exp (‖z‖ ^ 2) := (hsum_exp.mul_left _).tsum_eq

private lemma sphericalBesselI_sub_partial_sum_isBigO (n m : ℕ) :
    (fun z : ℂ ↦ sphericalBesselI n z - ∑ j ∈ Finset.range m, sphericalBesselITerm n j z)
      =O[𝓝 (0 : ℂ)] (fun z : ℂ ↦ z ^ (n + 2 * m)) := by
  refine Asymptotics.IsBigO.of_bound (Real.exp 1) ?_
  filter_upwards [Metric.closedBall_mem_nhds (0 : ℂ) zero_lt_one] with z hz
  rw [Metric.mem_closedBall, dist_zero_right] at hz
  have hexp : Real.exp (‖z‖ ^ 2) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by nlinarith [norm_nonneg z])
  refine (norm_sphericalBesselI_sub_partial_sum_le n m z).trans ?_
  rw [norm_pow, mul_comm (Real.exp 1)]
  exact mul_le_mul_of_nonneg_left hexp (by positivity)

/-- Leading one-term small-argument Taylor remainder bound `i_n^{(1)}(z) - t_{n,0}(z) = O(z^{n+2})`
as `z → 0`. -/
theorem sphericalBesselI_sub_term_zero_isBigO (n : ℕ) :
    (fun z : ℂ ↦ sphericalBesselI n z - sphericalBesselITerm n 0 z)
      =O[𝓝 (0 : ℂ)] (fun z : ℂ ↦ z ^ (n + 2)) := by
  simpa only [Finset.sum_range_one, mul_one] using sphericalBesselI_sub_partial_sum_isBigO n 1

/-- Two-term small-argument Taylor remainder bound
`i_n^{(1)}(z) - (t_{n,0}(z) + t_{n,1}(z)) = O(z^{n+4})` as `z → 0`. -/
theorem sphericalBesselI_sub_two_terms_isBigO (n : ℕ) :
    (fun z : ℂ ↦
        sphericalBesselI n z - (sphericalBesselITerm n 0 z + sphericalBesselITerm n 1 z))
      =O[𝓝 (0 : ℂ)] (fun z : ℂ ↦ z ^ (n + 4)) := by
  simpa only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, mul_two,
    show 2 + 2 = 4 by norm_num] using sphericalBesselI_sub_partial_sum_isBigO n 2

/-! ### Sonine–Gegenbauer projections and Ahmad's boundary identity -/

private lemma hasDerivAt_ofReal_poly (P : Polynomial ℝ) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ ((P.eval t : ℝ) : ℂ)) ((P.derivative.eval x : ℝ) : ℂ) x :=
  Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x (P.hasDerivAt x)

private lemma continuous_ofReal_poly (P : Polynomial ℝ) :
    Continuous (fun x : ℝ ↦ ((P.eval x : ℝ) : ℂ)) :=
  continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_ofReal_poly P x).continuousAt

private lemma hasDerivAt_exp_mul_ofReal (z : ℂ) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Complex.exp (z * (t : ℂ))) (z * Complex.exp (z * (x : ℂ))) x := by
  have hz : HasDerivAt (fun t : ℝ ↦ z * (t : ℂ)) z x := by
    simpa only [Complex.ofRealCLM_apply, ofReal_one, mul_one] using
      (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul z
  simpa only [mul_comm (Complex.exp _)] using hz.cexp

private lemma integral_exp_mul_legendre_nz {z : ℂ} (hz : z ≠ 0) :
    ∀ n : ℕ, ∫ x in (-1 : ℝ)..1,
      Complex.exp (z * (x : ℂ)) * (((Polynomial.legendre n).eval x : ℝ) : ℂ) =
      2 * sphericalBesselI n z
  | 0 => by
    have hderiv : ∀ x ∈ Set.uIcc (-1 : ℝ) 1,
        HasDerivAt (fun t : ℝ ↦ Complex.exp (z * (t : ℂ)) / z) (Complex.exp (z * (x : ℂ))) x :=
      fun x _ ↦ ((hasDerivAt_exp_mul_ofReal z x).div_const z).congr_deriv (by field_simp [hz])
    have hint : IntervalIntegrable (fun x : ℝ ↦ Complex.exp (z * (x : ℂ))) volume (-1) 1 :=
      (by fun_prop : Continuous fun x : ℝ ↦ Complex.exp (z * (x : ℂ))).intervalIntegrable (-1) 1
    simp only [Polynomial.legendre_zero, Polynomial.eval_one, ofReal_one, mul_one]
    have h2s : 2 * Complex.sinh z = Complex.exp z - Complex.exp (-z) := Complex.two_sinh z
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, sphericalBesselI_zero_eq hz]
    simp only [ofReal_one, mul_one, ofReal_neg, mul_neg]
    field_simp [hz]; linear_combination -h2s
  | 1 => by
    have hderiv : ∀ x ∈ Set.uIcc (-1 : ℝ) 1,
        HasDerivAt (fun t : ℝ ↦ ((t : ℂ) / z - 1 / z ^ 2) * Complex.exp (z * (t : ℂ)))
          (Complex.exp (z * (x : ℂ)) * (x : ℂ)) x := fun x _ ↦ by
      have hlin : HasDerivAt (fun t : ℝ ↦ (t : ℂ) / z - 1 / z ^ 2) (1 / z) x := by
        simpa only [Complex.ofRealCLM_apply, ofReal_one, sub_zero] using
          ((Complex.ofRealCLM.hasDerivAt (x := x)).div_const z).sub_const (1 / z ^ 2)
      refine (hlin.mul (hasDerivAt_exp_mul_ofReal z x)).congr_deriv ?_
      field_simp [hz]; ring
    have hint : IntervalIntegrable (fun x : ℝ ↦ Complex.exp (z * (x : ℂ)) * (x : ℂ))
        volume (-1) 1 :=
      (by fun_prop : Continuous fun x : ℝ ↦
        Complex.exp (z * (x : ℂ)) * (x : ℂ)).intervalIntegrable (-1) 1
    simp only [Polynomial.legendre_one, Polynomial.eval_X]
    have h2c : 2 * Complex.cosh z = Complex.exp z + Complex.exp (-z) := Complex.two_cosh z
    have h2s : 2 * Complex.sinh z = Complex.exp z - Complex.exp (-z) := Complex.two_sinh z
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, sphericalBesselI_one_eq hz]
    simp only [ofReal_one, ofReal_neg, mul_one, mul_neg]
    field_simp [hz]
    linear_combination -z * h2c + h2s
  | n + 2 => by
    have ih0 := integral_exp_mul_legendre_nz hz n
    have ih1 := integral_exp_mul_legendre_nz hz (n + 1)
    let Q : Polynomial ℝ := Polynomial.legendre (n + 2) - Polynomial.legendre n
    have hQ_deriv : ∀ x : ℝ, ((Q.derivative.eval x : ℝ) : ℂ) =
        (2 * (n : ℂ) + 3) * (((Polynomial.legendre (n + 1)).eval x : ℝ) : ℂ) := fun x ↦ by
      have h := congr_arg (Polynomial.eval x) (Polynomial.derivative_legendre_succ_two_sub n)
      dsimp only [Q]
      rw [Polynomial.derivative_sub, h, Polynomial.eval_mul, Polynomial.eval_C]
      push_cast; ring
    have hderiv : ∀ x ∈ Set.uIcc (-1 : ℝ) 1,
        HasDerivAt (fun t : ℝ ↦ (Complex.exp (z * (t : ℂ)) / z) * ((Q.eval t : ℝ) : ℂ))
          (Complex.exp (z * (x : ℂ)) * ((Q.eval x : ℝ) : ℂ) +
            ((2 * (n : ℂ) + 3) / z) *
              (Complex.exp (z * (x : ℂ)) * (((Polynomial.legendre (n + 1)).eval x : ℝ) : ℂ)))
          x :=
      fun x _ ↦ by
        have hexp : HasDerivAt (fun t : ℝ ↦ Complex.exp (z * (t : ℂ)) / z)
            (Complex.exp (z * (x : ℂ))) x :=
          ((hasDerivAt_exp_mul_ofReal z x).div_const z).congr_deriv (by field_simp [hz])
        refine (hexp.mul (hasDerivAt_ofReal_poly Q x)).congr_deriv ?_
        rw [hQ_deriv]; field_simp [hz]
    have hint1 : IntervalIntegrable
        (fun x : ℝ ↦ Complex.exp (z * (x : ℂ)) * ((Q.eval x : ℝ) : ℂ)) volume (-1) 1 :=
      ((by fun_prop : Continuous fun x : ℝ ↦ Complex.exp (z * (x : ℂ))).mul
        (continuous_ofReal_poly Q)).intervalIntegrable (-1) 1
    have hint2 : IntervalIntegrable (fun x : ℝ ↦ ((2 * (n : ℂ) + 3) / z) *
        (Complex.exp (z * (x : ℂ)) * (((Polynomial.legendre (n + 1)).eval x : ℝ) : ℂ)))
        volume (-1) 1 :=
      (continuous_const.mul ((by fun_prop : Continuous fun x : ℝ ↦ Complex.exp (z * (x : ℂ))).mul
        (continuous_ofReal_poly (Polynomial.legendre (n + 1))))).intervalIntegrable (-1) 1
    have hibp := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hint1.add hint2)
    have hQ1 : Q.eval 1 = 0 := by
      dsimp only [Q]
      rw [Polynomial.eval_sub, Polynomial.legendre_eval_one, Polynomial.legendre_eval_one, sub_self]
    have hQm1 : Q.eval (-1) = 0 := by
      dsimp only [Q]
      rw [Polynomial.eval_sub, Polynomial.legendre_eval_neg_one, Polynomial.legendre_eval_neg_one,
        pow_add]
      norm_num
    rw [hQ1, hQm1, ofReal_zero, mul_zero, mul_zero, sub_self,
      intervalIntegral.integral_add hint1 hint2] at hibp
    have hsplit : ∫ x in (-1 : ℝ)..1, Complex.exp (z * (x : ℂ)) * ((Q.eval x : ℝ) : ℂ) =
        (∫ x in (-1 : ℝ)..1,
            Complex.exp (z * (x : ℂ)) * (((Polynomial.legendre (n + 2)).eval x : ℝ) : ℂ)) -
          ∫ x in (-1 : ℝ)..1,
            Complex.exp (z * (x : ℂ)) * (((Polynomial.legendre n).eval x : ℝ) : ℂ) := by
      rw [show (fun x : ℝ ↦ Complex.exp (z * (x : ℂ)) * ((Q.eval x : ℝ) : ℂ)) =
          fun x : ℝ ↦ Complex.exp (z * (x : ℂ)) *
              (((Polynomial.legendre (n + 2)).eval x : ℝ) : ℂ) -
            Complex.exp (z * (x : ℂ)) * (((Polynomial.legendre n).eval x : ℝ) : ℂ) by
          ext x; simp only [Q, Polynomial.eval_sub, ofReal_sub]; ring]
      exact intervalIntegral.integral_sub
        (((by fun_prop : Continuous fun x : ℝ ↦ Complex.exp (z * (x : ℂ))).mul
          (continuous_ofReal_poly (Polynomial.legendre (n + 2)))).intervalIntegrable (-1) 1)
        (((by fun_prop : Continuous fun x : ℝ ↦ Complex.exp (z * (x : ℂ))).mul
          (continuous_ofReal_poly (Polynomial.legendre n))).intervalIntegrable (-1) 1)
    rw [hsplit, intervalIntegral.integral_const_mul, ih0, ih1] at hibp
    rw [sphericalBesselI_add_two n hz]
    linear_combination hibp

/-- **Sonine–Gegenbauer exponential Legendre projection**:
`∫ x in (-1)..1, exp (z * x) * P_n(x) = 2 * i_n^{(1)}(z)` for all `n : ℕ` and `z : ℂ`. -/
theorem integral_exp_mul_legendre (n : ℕ) (z : ℂ) :
    ∫ x in (-1 : ℝ)..1, Complex.exp (z * (x : ℂ)) * (((Polynomial.legendre n).eval x : ℝ) : ℂ) =
      2 * sphericalBesselI n z := by
  rcases eq_or_ne z 0 with rfl | hz
  · have hreal := Polynomial.integral_legendre_mul_legendre 0 n
    simp only [Polynomial.legendre_zero, Polynomial.eval_one, one_mul] at hreal
    have hcast : ∫ x in (-1 : ℝ)..1, (((Polynomial.legendre n).eval x : ℝ) : ℂ) =
        ((∫ x in (-1 : ℝ)..1, (Polynomial.legendre n).eval x : ℝ) : ℂ) :=
      intervalIntegral.integral_ofReal
    simp only [zero_mul, Complex.exp_zero, one_mul, hcast, hreal]
    rcases n with _ | m <;> simp
  · exact integral_exp_mul_legendre_nz hz n

/-- Reflected Sonine–Gegenbauer projection:
`∫ x in (-1)..1, exp (-z * x) * P_n(x) = 2 * (-1)^n * i_n^{(1)}(z)`. -/
theorem integral_exp_neg_mul_legendre (n : ℕ) (z : ℂ) :
    ∫ x in (-1 : ℝ)..1,
        Complex.exp (-z * (x : ℂ)) * (((Polynomial.legendre n).eval x : ℝ) : ℂ) =
      2 * (-1 : ℂ) ^ n * sphericalBesselI n z := by
  simpa only [neg_mul, sphericalBesselI_neg n z, mul_assoc] using
    integral_exp_mul_legendre n (-z)

/-- **Ahmad's repeated integration-by-parts boundary identity**: for `n ≤ p` and `z ≠ 0`,
integrating `exp (-z * x) * P_n(x)` by parts `p + 1` times yields
`2 * (-1)^n * i_n^{(1)}(z)`. -/
theorem exp_legendre_boundary_sum_eq_sphericalBesselI {n p : ℕ} (hnp : n ≤ p) {z : ℂ}
    (hz : z ≠ 0) :
    (-Complex.exp (-z) * ∑ k ∈ Finset.range (p + 1),
        (((Polynomial.derivative^[k] (Polynomial.legendre n)).eval 1 : ℝ) : ℂ) / z ^ (k + 1)) -
      (-Complex.exp z * ∑ k ∈ Finset.range (p + 1),
        (((Polynomial.derivative^[k] (Polynomial.legendre n)).eval (-1) : ℝ) : ℂ) / z ^ (k + 1)) =
      2 * (-1 : ℂ) ^ n * sphericalBesselI n z := by
  have htrunc (x : ℝ) :
      ∑ k ∈ Finset.range (p + 1),
          (((Polynomial.derivative^[k] (Polynomial.legendre n)).eval x : ℝ) : ℂ) / z ^ (k + 1) =
        ∑ k ∈ Finset.range (n + 1),
          (((Polynomial.derivative^[k] (Polynomial.legendre n)).eval x : ℝ) : ℂ) / z ^ (k + 1) := by
    refine (Finset.sum_subset (Finset.range_mono (by omega)) fun k hk hk_not ↦ ?_).symm
    have hlt : (Polynomial.legendre n).natDegree < k := by
      rw [Polynomial.natDegree_legendre]
      simp only [Finset.mem_range, not_lt] at hk hk_not
      omega
    rw [Polynomial.iterate_derivative_eq_zero hlt, Polynomial.eval_zero, ofReal_zero, zero_div]
  rw [htrunc 1, htrunc (-1)]
  let S : ℝ → ℂ := fun x ↦ ∑ k ∈ Finset.range (n + 1),
    (((Polynomial.derivative^[k] (Polynomial.legendre n)).eval x : ℝ) : ℂ) / z ^ (k + 1)
  have hS_deriv (x : ℝ) :
      HasDerivAt S (∑ k ∈ Finset.range (n + 1),
        (((Polynomial.derivative^[k + 1] (Polynomial.legendre n)).eval x : ℝ) : ℂ) /
          z ^ (k + 1)) x := by
    refine HasDerivAt.fun_sum fun k _ ↦ ?_
    have hp := hasDerivAt_ofReal_poly (Polynomial.derivative^[k] (Polynomial.legendre n)) x
    rw [← Function.iterate_succ_apply' Polynomial.derivative k (Polynomial.legendre n)] at hp
    exact hp.div_const (z ^ (k + 1))
  have hG_deriv : ∀ x ∈ Set.uIcc (-1 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ -Complex.exp (-z * (t : ℂ)) * S t)
        (Complex.exp (-z * (x : ℂ)) * (((Polynomial.legendre n).eval x : ℝ) : ℂ)) x :=
    fun x _ ↦ by
      have hexp := (hasDerivAt_exp_mul_ofReal (-z) x).neg
      refine (hexp.mul (hS_deriv x)).congr_deriv ?_
      have hzS : z * S x = ∑ k ∈ Finset.range (n + 1),
          (((Polynomial.derivative^[k] (Polynomial.legendre n)).eval x : ℝ) : ℂ) / z ^ k := by
        dsimp only [S]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [pow_succ']
        field_simp [hz]
      have htel :
          z * S x - ∑ k ∈ Finset.range (n + 1),
              (((Polynomial.derivative^[k + 1] (Polynomial.legendre n)).eval x : ℝ) : ℂ) /
                z ^ (k + 1) =
            (((Polynomial.legendre n).eval x : ℝ) : ℂ) := by
        rw [hzS, ← Finset.sum_sub_distrib, Finset.sum_range_sub' (fun k ↦
          (((Polynomial.derivative^[k] (Polynomial.legendre n)).eval x : ℝ) : ℂ) / z ^ k) (n + 1)]
        have htop : (Polynomial.derivative^[n + 1] (Polynomial.legendre n)).eval x = 0 := by
          rw [Polynomial.iterate_derivative_eq_zero (by rw [Polynomial.natDegree_legendre]; omega),
            Polynomial.eval_zero]
        rw [Function.iterate_zero_apply, pow_zero, div_one, htop, ofReal_zero, zero_div, sub_zero]
      calc -(-z * Complex.exp (-z * (x : ℂ))) * S x + -Complex.exp (-z * (x : ℂ)) *
              ∑ k ∈ Finset.range (n + 1),
                (((Polynomial.derivative^[k + 1] (Polynomial.legendre n)).eval x : ℝ) : ℂ) /
                  z ^ (k + 1)
          = Complex.exp (-z * (x : ℂ)) *
              (z * S x - ∑ k ∈ Finset.range (n + 1),
                (((Polynomial.derivative^[k + 1] (Polynomial.legendre n)).eval x : ℝ) : ℂ) /
                  z ^ (k + 1)) := by ring
        _ = Complex.exp (-z * (x : ℂ)) * (((Polynomial.legendre n).eval x : ℝ) : ℂ) := by rw [htel]
  have hint : IntervalIntegrable
      (fun x : ℝ ↦ Complex.exp (-z * (x : ℂ)) * (((Polynomial.legendre n).eval x : ℝ) : ℂ))
      volume (-1) 1 :=
    ((by fun_prop : Continuous fun x : ℝ ↦ Complex.exp (-z * (x : ℂ))).mul
      (continuous_ofReal_poly (Polynomial.legendre n))).intervalIntegrable (-1) 1
  have hibp := intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv hint
  rw [integral_exp_neg_mul_legendre] at hibp
  simpa only [S, ofReal_one, mul_one, ofReal_neg, mul_neg, neg_mul, neg_neg] using hibp.symm

/-! ### Bauer's plane-wave Legendre expansion -/

private lemma succ_factorial_le_doubleFactorial : ∀ m : ℕ, (m + 1).factorial ≤ (2 * m + 1)‼
  | 0 => by simp
  | m + 1 => by
    rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by omega, Nat.doubleFactorial_add_two,
      Nat.factorial_succ (m + 1)]
    exact Nat.mul_le_mul (by omega) (succ_factorial_le_doubleFactorial m)

private lemma two_mul_add_one_div_doubleFactorial_le (n : ℕ) :
    (2 * (n : ℝ) + 1) / ((2 * n + 1)‼ : ℝ) ≤ 1 / (n.factorial : ℝ) := by
  rcases n with _ | m
  · simp
  · have hstep : (2 * ((m + 1 : ℕ) : ℝ) + 1) / ((2 * (m + 1) + 1)‼ : ℝ) =
        1 / ((2 * m + 1)‼ : ℝ) := by
      rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by omega, Nat.doubleFactorial_add_two]
      have h1 : (2 * ((m : ℝ) + 1) + 1) ≠ 0 := by positivity
      have h2 : ((2 * m + 1)‼ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.doubleFactorial_pos _).ne'
      have heq : (2 * (m : ℝ) + 1 + 2) = 2 * ((m : ℝ) + 1) + 1 := by ring
      push_cast; rw [heq]; field_simp [h1, h2]
    push_cast at hstep ⊢
    rw [hstep]
    exact one_div_le_one_div_of_le (Nat.cast_pos.mpr (Nat.factorial_pos (m + 1)))
      (by exact_mod_cast succ_factorial_le_doubleFactorial m)

private lemma norm_bauerTerm_le (z : ℂ) (n : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    ‖(2 * (n : ℂ) + 1) * sphericalBesselI n z * (((Polynomial.legendre n).eval x : ℝ) : ℂ)‖ ≤
      Real.exp (‖z‖ ^ 2) * (‖z‖ ^ n / (n.factorial : ℝ)) := by
  have h2n : ‖2 * (n : ℂ) + 1‖ = 2 * (n : ℝ) + 1 := by
    rw [show 2 * (n : ℂ) + 1 = (((2 * (n : ℝ) + 1 : ℝ) : ℂ)) by push_cast; rfl,
      Complex.norm_of_nonneg (by positivity)]
  have hP : ‖(((Polynomial.legendre n).eval x : ℝ) : ℂ)‖ ≤ 1 := by
    rw [norm_real, Real.norm_eq_abs]
    exact Polynomial.abs_legendre_eval_le_one n hx
  rw [norm_mul, norm_mul, h2n]
  calc (2 * (n : ℝ) + 1) * ‖sphericalBesselI n z‖ *
          ‖(((Polynomial.legendre n).eval x : ℝ) : ℂ)‖
      ≤ (2 * (n : ℝ) + 1) * (‖z‖ ^ n * Real.exp (‖z‖ ^ 2) / ((2 * n + 1)‼ : ℝ)) * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_left (norm_sphericalBesselI_le n z) (by positivity))
          hP (norm_nonneg _) (by positivity)
    _ = ((2 * (n : ℝ) + 1) / ((2 * n + 1)‼ : ℝ)) * (Real.exp (‖z‖ ^ 2) * ‖z‖ ^ n) := by ring
    _ ≤ (1 / (n.factorial : ℝ)) * (Real.exp (‖z‖ ^ 2) * ‖z‖ ^ n) :=
        mul_le_mul_of_nonneg_right (two_mul_add_one_div_doubleFactorial_le n) (by positivity)
    _ = Real.exp (‖z‖ ^ 2) * (‖z‖ ^ n / (n.factorial : ℝ)) := by ring

private lemma continuousOn_zero_one_eq_zero_of_legendreIP_zero {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1))
    (hip : ∀ m : ℕ, Polynomial.legendreIP f m = 0) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, f t = 0 := by
  have hproj : ∀ N : ℕ, Polynomial.legendreProj N f = 0 := fun N ↦ by
    ext t
    rw [Polynomial.legendreProj_apply]
    simp [Polynomial.legendreCoeff_eq_sqrt_mul_legendreIP, hip]
  have htend := Polynomial.tendsto_integral_sub_legendreProj_sq hf
  simp_rw [hproj, Pi.zero_apply, sub_zero] at htend
  have hint0 : ∫ t in (0 : ℝ)..1, (f t) ^ 2 = 0 := tendsto_const_nhds_iff.mp htend
  have hint_sq : IntervalIntegrable (fun t : ℝ ↦ (f t) ^ 2) volume 0 1 :=
    (hf.pow 2).intervalIntegrable_of_Icc zero_le_one
  have hae_Ioc : (fun t : ℝ ↦ (f t) ^ 2) =ᵐ[volume.restrict (Set.Ioc 0 1)] 0 :=
    (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae zero_le_one
      (Eventually.of_forall fun _ ↦ sq_nonneg _) hint_sq).mp hint0
  have hae_Icc : (fun t : ℝ ↦ (f t) ^ 2) =ᵐ[volume.restrict (Set.Icc 0 1)] 0 := by
    rwa [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
  have heqOn : Set.EqOn (fun t : ℝ ↦ (f t) ^ 2) 0 (Set.Icc (0 : ℝ) 1) :=
    Measure.eqOn_Icc_of_ae_eq volume zero_ne_one hae_Icc (hf.pow 2) continuousOn_const
  intro t ht
  exact sq_eq_zero_iff.mp (heqOn ht)

/-- **Bauer's plane-wave Legendre expansion**:
`exp (z * x) = ∑' n, (2n + 1) * i_n^{(1)}(z) * P_n(x)` for all `x ∈ [-1, 1]` and `z : ℂ`. -/
theorem hasSum_sphericalBesselI_mul_legendre {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) (z : ℂ) :
    HasSum (fun n : ℕ ↦
        (2 * (n : ℂ) + 1) * sphericalBesselI n z * (((Polynomial.legendre n).eval x : ℝ) : ℂ))
      (Complex.exp (z * (x : ℂ))) := by
  let term : ℕ → ℝ → ℂ := fun n y ↦
    (2 * (n : ℂ) + 1) * sphericalBesselI n z * (((Polynomial.legendre n).eval y : ℝ) : ℂ)
  let majorant : ℕ → ℝ := fun n ↦ Real.exp (‖z‖ ^ 2) * (‖z‖ ^ n / (n.factorial : ℝ))
  have hmaj_sum : Summable majorant :=
    (NormedSpace.expSeries_div_summable (𝔸 := ℝ) ‖z‖).mul_left (Real.exp (‖z‖ ^ 2))
  have hterm_sum (y : ℝ) (hy : y ∈ Set.Icc (-1 : ℝ) 1) : Summable (fun n : ℕ ↦ term n y) :=
    Summable.of_norm_bounded hmaj_sum fun n ↦ norm_bauerTerm_le z n hy
  let S : ℝ → ℂ := fun y ↦ ∑' n : ℕ, term n y
  have hS_cont : ContinuousOn S (Set.Icc (-1 : ℝ) 1) :=
    continuousOn_tsum
      (fun n ↦ (continuous_const.mul (continuous_ofReal_poly (Polynomial.legendre n))).continuousOn)
      hmaj_sum fun n y hy ↦ norm_bauerTerm_le z n hy
  have hmoment (m : ℕ) :
      ∫ y in (-1 : ℝ)..1, S y * (((Polynomial.legendre m).eval y : ℝ) : ℂ) =
        ∫ y in (-1 : ℝ)..1,
          Complex.exp (z * (y : ℂ)) * (((Polynomial.legendre m).eval y : ℝ) : ℂ) := by
    have hcomm :
        HasSum (fun n : ℕ ↦ ∫ y in (-1 : ℝ)..1,
            term n y * (((Polynomial.legendre m).eval y : ℝ) : ℂ))
          (∫ y in (-1 : ℝ)..1,
            (∑' n : ℕ, term n y * (((Polynomial.legendre m).eval y : ℝ) : ℂ))) := by
      refine intervalIntegral.hasSum_integral_of_dominated_convergence
        (fun n _ ↦ majorant n)
        (fun n ↦ ((continuous_const.mul (continuous_ofReal_poly (Polynomial.legendre n))).mul
          (continuous_ofReal_poly (Polynomial.legendre m))).aestronglyMeasurable)
        (fun n ↦ ae_of_all _ fun y hy ↦ ?_) (ae_of_all _ fun _ _ ↦ hmaj_sum)
        intervalIntegrable_const (ae_of_all _ fun y hy ↦ Summable.hasSum ?_)
      · rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hy
        have hyIcc : y ∈ Set.Icc (-1 : ℝ) 1 := ⟨hy.1.le, hy.2⟩
        have hPm : ‖(((Polynomial.legendre m).eval y : ℝ) : ℂ)‖ ≤ 1 := by
          rw [norm_real, Real.norm_eq_abs]; exact Polynomial.abs_legendre_eval_le_one m hyIcc
        calc ‖term n y * (((Polynomial.legendre m).eval y : ℝ) : ℂ)‖
            = ‖term n y‖ * ‖(((Polynomial.legendre m).eval y : ℝ) : ℂ)‖ := norm_mul _ _
          _ ≤ majorant n * 1 :=
              mul_le_mul (norm_bauerTerm_le z n hyIcc) hPm (norm_nonneg _) (by positivity)
          _ = majorant n := mul_one _
      · rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hy
        exact (hterm_sum y ⟨hy.1.le, hy.2⟩).mul_right _
    have hsum_eq :
        (fun y : ℝ ↦ ∑' n : ℕ, term n y * (((Polynomial.legendre m).eval y : ℝ) : ℂ)) =
          fun y : ℝ ↦ S y * (((Polynomial.legendre m).eval y : ℝ) : ℂ) := by
      ext y
      exact tsum_mul_right
    rw [hsum_eq] at hcomm
    have hterm_int (n : ℕ) :
        ∫ y in (-1 : ℝ)..1, term n y * (((Polynomial.legendre m).eval y : ℝ) : ℂ) =
          if n = m then 2 * sphericalBesselI m z else 0 := by
      have hreal :
          ∫ y in (-1 : ℝ)..1,
              (((Polynomial.legendre n).eval y : ℝ) : ℂ) *
                (((Polynomial.legendre m).eval y : ℝ) : ℂ) =
            ((∫ y in (-1 : ℝ)..1,
              (Polynomial.legendre n).eval y * (Polynomial.legendre m).eval y : ℝ) : ℂ) := by
        simp_rw [← ofReal_mul]
        exact intervalIntegral.integral_ofReal
      rw [show (fun y : ℝ ↦ term n y * (((Polynomial.legendre m).eval y : ℝ) : ℂ)) =
          fun y : ℝ ↦ ((2 * (n : ℂ) + 1) * sphericalBesselI n z) *
            ((((Polynomial.legendre n).eval y : ℝ) : ℂ) *
              (((Polynomial.legendre m).eval y : ℝ) : ℂ)) by
          ext y; dsimp only [term]; ring,
        intervalIntegral.integral_const_mul, hreal, Polynomial.integral_legendre_mul_legendre n m]
      split_ifs with hnm
      · subst hnm
        have h2m : (2 * (n : ℂ) + 1) ≠ 0 := by
          rw [show (2 * (n : ℂ) + 1) = (((2 * (n : ℝ) + 1 : ℝ) : ℂ)) by push_cast; rfl]
          exact ofReal_ne_zero.mpr (by positivity)
        push_cast; field_simp [h2m]
      · simp
    have htsum_single :=
      (hcomm.congr_fun fun n ↦ (hterm_int n).symm).unique
        (hasSum_ite_eq m (2 * sphericalBesselI m z))
    exact htsum_single.trans (integral_exp_mul_legendre m z).symm
  let h : ℝ → ℂ := fun t ↦ S (2 * t - 1) - Complex.exp (z * ((2 * t - 1 : ℝ) : ℂ))
  have hh_cont : ContinuousOn h (Set.Icc (0 : ℝ) 1) := by
    have hmap : MapsTo (fun t : ℝ ↦ 2 * t - 1) (Set.Icc (0 : ℝ) 1) (Set.Icc (-1 : ℝ) 1) :=
      fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
    exact (hS_cont.comp (by fun_prop : Continuous fun t : ℝ ↦ 2 * t - 1).continuousOn hmap).sub
      (by fun_prop : Continuous fun t : ℝ ↦ Complex.exp (z * ((2 * t - 1 : ℝ) : ℂ))).continuousOn
  have hh_ip (m : ℕ) :
      ∫ t in (0 : ℝ)..1, h t * (((Polynomial.legendre m).eval (2 * t - 1) : ℝ) : ℂ) = 0 := by
    have hsub := intervalIntegral.integral_comp_mul_sub (a := (0 : ℝ)) (b := 1)
      (fun y : ℝ ↦
        (S y - Complex.exp (z * (y : ℂ))) * (((Polynomial.legendre m).eval y : ℝ) : ℂ))
      (by norm_num : (2 : ℝ) ≠ 0) 1
    simp only [mul_zero, zero_sub, mul_one, show (2 : ℝ) - 1 = 1 by ring] at hsub
    have hdiff : ∫ y in (-1 : ℝ)..1,
        (S y - Complex.exp (z * (y : ℂ))) * (((Polynomial.legendre m).eval y : ℝ) : ℂ) = 0 := by
      have hi1 : IntervalIntegrable
          (fun y : ℝ ↦ S y * (((Polynomial.legendre m).eval y : ℝ) : ℂ)) volume (-1) 1 :=
        (hS_cont.mul (continuous_ofReal_poly (Polynomial.legendre m)).continuousOn
          ).intervalIntegrable_of_Icc (by norm_num)
      have hi2 : IntervalIntegrable (fun y : ℝ ↦
          Complex.exp (z * (y : ℂ)) * (((Polynomial.legendre m).eval y : ℝ) : ℂ))
          volume (-1) 1 :=
        ((by fun_prop : Continuous fun y : ℝ ↦ Complex.exp (z * (y : ℂ))).mul
          (continuous_ofReal_poly (Polynomial.legendre m))).intervalIntegrable (-1) 1
      rw [show (fun y : ℝ ↦
            (S y - Complex.exp (z * (y : ℂ))) * (((Polynomial.legendre m).eval y : ℝ) : ℂ)) =
          fun y : ℝ ↦ S y * (((Polynomial.legendre m).eval y : ℝ) : ℂ) -
            Complex.exp (z * (y : ℂ)) * (((Polynomial.legendre m).eval y : ℝ) : ℂ) by
          ext y; ring,
        intervalIntegral.integral_sub hi1 hi2, hmoment m, sub_self]
    rw [show (fun t : ℝ ↦ h t * (((Polynomial.legendre m).eval (2 * t - 1) : ℝ) : ℂ)) =
        fun t : ℝ ↦ (S (2 * t - 1) - Complex.exp (z * ((2 * t - 1 : ℝ) : ℂ))) *
          (((Polynomial.legendre m).eval (2 * t - 1) : ℝ) : ℂ) by rfl, hsub, hdiff, smul_zero]
  have hh_int_re_im (m : ℕ) :
      IntervalIntegrable (fun t : ℝ ↦ h t * (((Polynomial.legendre m).eval (2 * t - 1) : ℝ) : ℂ))
        volume 0 1 :=
    (hh_cont.mul ((continuous_ofReal_poly (Polynomial.legendre m)).comp
      (by fun_prop : Continuous fun t : ℝ ↦ 2 * t - 1)).continuousOn
      ).intervalIntegrable_of_Icc zero_le_one
  have hre_ip (m : ℕ) : Polynomial.legendreIP (fun t ↦ (h t).re) m = 0 := by
    have hcomm := Complex.reCLM.intervalIntegral_comp_comm (hh_int_re_im m)
    rw [hh_ip m, map_zero] at hcomm
    simpa only [Polynomial.legendreIP_def, Complex.reCLM_apply, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero] using hcomm
  have him_ip (m : ℕ) : Polynomial.legendreIP (fun t ↦ (h t).im) m = 0 := by
    have hcomm := Complex.imCLM.intervalIntegral_comp_comm (hh_int_re_im m)
    rw [hh_ip m, map_zero] at hcomm
    simpa only [Polynomial.legendreIP_def, Complex.imCLM_apply, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, zero_add] using hcomm
  have hre_zero := continuousOn_zero_one_eq_zero_of_legendreIP_zero
    (Complex.continuous_re.comp_continuousOn hh_cont) hre_ip
  have him_zero := continuousOn_zero_one_eq_zero_of_legendreIP_zero
    (Complex.continuous_im.comp_continuousOn hh_cont) him_ip
  let t : ℝ := (x + 1) / 2
  have ht_mem : t ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by dsimp [t]; linarith [hx.1], by dsimp [t]; linarith [hx.2]⟩
  have htx : 2 * t - 1 = x := by dsimp [t]; ring
  have hht : h t = 0 := Complex.ext (hre_zero t ht_mem) (him_zero t ht_mem)
  have hSx : S x = Complex.exp (z * (x : ℂ)) := by
    have := sub_eq_zero.mp hht
    rwa [htx] at this
  exact hSx ▸ (hterm_sum x hx).hasSum

/-- Angular specialization of Bauer's expansion at `x = Real.cos α`. -/
theorem hasSum_sphericalBesselI_mul_legendre_cos (α : ℝ) (z : ℂ) :
    HasSum (fun n : ℕ ↦
        (2 * (n : ℂ) + 1) * sphericalBesselI n z *
          (((Polynomial.legendre n).eval (Real.cos α) : ℝ) : ℂ))
      (Complex.exp (z * (Real.cos α : ℂ))) :=
  hasSum_sphericalBesselI_mul_legendre ⟨Real.neg_one_le_cos α, Real.cos_le_one α⟩ z

/-- Exponential sum rule `exp z = ∑' n, (2n + 1) * i_n^{(1)}(z)` obtained from Bauer's expansion
at `x = 1`. -/
theorem hasSum_sphericalBesselI_exp (z : ℂ) :
    HasSum (fun n : ℕ ↦ (2 * (n : ℂ) + 1) * sphericalBesselI n z) (Complex.exp z) := by
  simpa only [Polynomial.legendre_eval_one, ofReal_one, mul_one] using
    hasSum_sphericalBesselI_mul_legendre ⟨by norm_num, le_rfl⟩ z

/-! ### Non-vacuity and sharpness witnesses -/

/-- Sharpness witness for `z ≠ 0` in `sphericalBesselI_zero_eq`: at `z = 0`, `i_0^{(1)}(0) = 1`
whereas `sinh 0 / 0 = 0`. -/
theorem sphericalBesselI_zero_ne_sinh_div_zero :
    sphericalBesselI 0 0 ≠ Complex.sinh 0 / 0 := by
  simp

/-- Non-vacuity witness: `i_1^{(1)}(1) = exp (-1) ≠ 0`. -/
theorem sphericalBesselI_one_at_one : sphericalBesselI 1 1 = Complex.exp (-1) := by
  rw [sphericalBesselI_one_eq one_ne_zero, div_one, one_pow, div_one]
  simp

/-- Nonvanishing witness: `i_1^{(1)}(1) ≠ 0`. -/
theorem sphericalBesselI_one_at_one_ne_zero : sphericalBesselI 1 1 ≠ 0 := by
  rw [sphericalBesselI_one_at_one]
  exact Complex.exp_ne_zero _

/-- Sharpness witness for `n ≤ p` in `exp_legendre_boundary_sum_eq_sphericalBesselI`:
when `n = 1`, `p = 0`, and `z = 1`, the `p = 0` boundary truncation differs from
`2 * (-1)^1 * i_1^{(1)}(1)`. -/
theorem exp_legendre_boundary_sum_one_zero_ne :
    (-Complex.exp (-1) * ∑ k ∈ Finset.range 1,
        (((Polynomial.derivative^[k] (Polynomial.legendre 1)).eval 1 : ℝ) : ℂ) /
          (1 : ℂ) ^ (k + 1)) -
      (-Complex.exp 1 * ∑ k ∈ Finset.range 1,
        (((Polynomial.derivative^[k] (Polynomial.legendre 1)).eval (-1) : ℝ) : ℂ) /
          (1 : ℂ) ^ (k + 1)) ≠
      2 * (-1 : ℂ) ^ 1 * sphericalBesselI 1 1 := by
  simp only [Finset.sum_range_one, Function.iterate_zero, id_eq, Polynomial.legendre_eval_one,
    Polynomial.legendre_eval_neg_one, pow_one, ofReal_one, ofReal_neg, mul_one,
    mul_neg, sphericalBesselI_one_at_one]
  intro h
  have h1 : Complex.exp (1 : ℂ) = Complex.exp (-1 : ℂ) := by linear_combination -h
  have hre := congr_arg Complex.re h1
  simp only [← Complex.ofReal_one, ← Complex.ofReal_neg, ← Complex.ofReal_exp,
    Complex.ofReal_re] at hre
  have hgt : Real.exp (-1 : ℝ) < Real.exp (1 : ℝ) := Real.exp_lt_exp.mpr (by norm_num)
  linarith

end Complex
