module

public import PaperLib.NumberTheory.LucasLehmer.LucasNumber
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.NumberTheory.Real.GoldenRatio
public import Mathlib.RingTheory.Polynomial.Chebyshev

import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Chebyshev Special Evaluations and Twisted Discrete-Circle Trigonometric Sums

This module develops the Laurent-polynomial evaluations, double-argument identities, golden-ratio
specializations (using Binet's Lucas formula `PaperLib.Real.coe_lucas_eq` from
`PaperLib.NumberTheory.LucasLehmer.LucasNumber`), and discrete-circle resolvent summation formulas
for the Chebyshev polynomials of the first and second kinds (`Polynomial.Chebyshev.T` and
`Polynomial.Chebyshev.U`):

1. **Laurent evaluations (`Polynomial.Chebyshev.T_eval_half_add_inv`,
   `Polynomial.Chebyshev.sub_inv_mul_U_eval_half_add_inv`)**: over any field `K` of characteristic
   different from `2`, evaluating `T K n` and `U K n` at `(q + q⁻¹) / 2` for `q ≠ 0` and `n : ℤ`
   produces `(q ^ n + q ^ (-n)) / 2` and `(q ^ (n + 1) - q ^ (-(n + 1))) / (q - q⁻¹)`.
2. **Double-argument and Pell identities**: over any commutative ring `R` and for all `n : ℤ`,
   `(T R n).comp (2 * X ^ 2 - 1) = T R (2 * n)`,
   `T R n ^ 2 - (X ^ 2 - 1) * U R (n - 1) ^ 2 = 1`,
   `X * (U R (n - 1)).comp (2 * X ^ 2 - 1) = T R n * U R (n - 1)`, and
   `T R n * (1 - (T R n).comp (2 * X ^ 2 - 1)) =
     -2 * X * (X ^ 2 - 1) * U R (n - 1) * (U R (n - 1)).comp (2 * X ^ 2 - 1)`.
3. **Golden-ratio evaluations**: closed forms for `T ℝ n` and `U ℝ n` at `3 / 2`, `7 / 2`,
   `√5 / 2`, `√5`, `(Nat.lucas (2 * m) : ℝ) / 2`, and `√5 * (Nat.fib r : ℝ) / 2` (for odd `r`)
   in terms of Fibonacci and Lucas numbers.
4. **Twisted discrete-circle resolvent sum and hyperbolic cosine kernel sum**: closed forms for
   `(1 / m) * ∑ j ∈ Finset.range m, exp (2πi j ℓ / m) / (s + 2 sin²(π(j + β)/m))` (`0 ≤ ℓ ≤ m`),
   its untwisted `β = 0` specialization, and the real kernel average
   `(1 / m) * ∑ j ∈ Finset.range m, cos (2ℓjπ / m) / (cosh λ - cos (2jπ / m))`.

## Main declarations

* `Polynomial.Chebyshev.T_eval_half_add_inv`,
  `Polynomial.Chebyshev.sub_inv_mul_U_eval_half_add_inv`: Laurent evaluations of `T` and `U` at
  `(q + q⁻¹) / 2`.
* `Polynomial.Chebyshev.T_comp_two_mul_X_sq_sub_one`,
  `Polynomial.Chebyshev.T_sq_sub_mul_U_sq`,
  `Polynomial.Chebyshev.X_mul_U_comp_two_mul_X_sq_sub_one`,
  `Polynomial.Chebyshev.T_mul_one_sub_T_comp_two_mul_X_sq_sub_one`,
  `Polynomial.Chebyshev.T_eval_mul_one_sub_T_eval_two_mul_sq_sub_one`: double-argument and Pell
  identities for Chebyshev polynomials over arbitrary commutative rings.
* `Polynomial.Chebyshev.T_eval_half_lucas_two_mul`,
  `Polynomial.Chebyshev.U_eval_half_lucas_two_mul`,
  `Polynomial.Chebyshev.T_eval_three_halves`, `Polynomial.Chebyshev.U_eval_three_halves`,
  `Polynomial.Chebyshev.T_eval_seven_halves`, `Polynomial.Chebyshev.U_eval_seven_halves`,
  `Polynomial.Chebyshev.T_eval_odd_power_goldenRatio`,
  `Polynomial.Chebyshev.U_eval_odd_power_goldenRatio`,
  `Polynomial.Chebyshev.T_eval_sqrt_five_div_two`,
  `Polynomial.Chebyshev.T_eval_sqrt_five_div_two_of_even`,
  `Polynomial.Chebyshev.T_eval_sqrt_five_div_two_of_odd`,
  `Polynomial.Chebyshev.U_eval_sqrt_five_div_two`,
  `Polynomial.Chebyshev.U_eval_sqrt_five_div_two_of_even`,
  `Polynomial.Chebyshev.U_eval_sqrt_five_div_two_of_odd`,
  `Polynomial.Chebyshev.T_eval_sqrt_five`,
  `Polynomial.Chebyshev.T_eval_sqrt_five_of_even`,
  `Polynomial.Chebyshev.T_eval_sqrt_five_of_odd`,
  `Polynomial.Chebyshev.U_eval_sqrt_five`,
  `Polynomial.Chebyshev.U_eval_sqrt_five_of_even`,
  `Polynomial.Chebyshev.U_eval_sqrt_five_of_odd`: golden-ratio special evaluations.
* `Polynomial.Chebyshev.add_two_mul_sin_sq_ne_zero_of_T_eval_ne`,
  `Polynomial.Chebyshev.sum_twisted_circle_resolvent`,
  `Polynomial.Chebyshev.sum_circle_resolvent`,
  `Polynomial.Chebyshev.sum_cos_div_cosh_sub_cos`: nonvanishing of twisted discrete-circle
  denominators, the twisted and untwisted discrete-circle Chebyshev resolvent sums, and the
  hyperbolic cosine kernel sum.

## References

* Lejla Smajlović, Zenan Šabanac, Lamija Šćeta, *Relations between Chebyshev, Fibonacci and
  Lucas polynomials via trigonometric sums*, arXiv:2403.12516 (2024) (source licensed under CC
  BY 4.0).
-/

public section

namespace Polynomial.Chebyshev

open Polynomial

/-! ### Laurent evaluations of Chebyshev polynomials -/

section Laurent

variable {K : Type*} [Field K] [NeZero (2 : K)]

/-- Over any field `K` with `2 ≠ 0`, evaluating the `n`-th Chebyshev polynomial of the first kind
at `(q + q⁻¹) / 2` (`q ≠ 0`, `n : ℤ`) gives `(q ^ n + q ^ (-n)) / 2`. -/
theorem T_eval_half_add_inv {q : K} (hq : q ≠ 0) (n : ℤ) :
    (T K n).eval ((q + q⁻¹) / 2) = (q ^ n + q ^ (-n)) / 2 := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  induction n using Polynomial.Chebyshev.induct' with
  | zero => simp
  | one => simp
  | add_two n ih1 ih2 =>
    rw [T_add_two, eval_sub, eval_mul, eval_mul, eval_ofNat, eval_X, ih1, ih2]
    have hq1 : q * q ^ ((n : ℤ) + 1) = q ^ ((n : ℤ) + 2) := by
      rw [← zpow_one_add₀ hq]; congr 1; ring
    have hq2 : q⁻¹ * q ^ ((n : ℤ) + 1) = q ^ (n : ℤ) := by
      rw [← zpow_neg_one, ← zpow_add₀ hq]; congr 1; ring
    have hq3 : q * q ^ (-((n : ℤ) + 1)) = q ^ (-(n : ℤ)) := by
      rw [← zpow_one_add₀ hq]; congr 1; ring
    have hq4 : q⁻¹ * q ^ (-((n : ℤ) + 1)) = q ^ (-((n : ℤ) + 2)) := by
      rw [← zpow_neg_one, ← zpow_add₀ hq]; congr 1; ring
    calc
      2 * ((q + q⁻¹) / 2) * ((q ^ ((n : ℤ) + 1) + q ^ (-((n : ℤ) + 1))) / 2) -
          (q ^ (n : ℤ) + q ^ (-(n : ℤ))) / 2
        = (q + q⁻¹) * ((q ^ ((n : ℤ) + 1) + q ^ (-((n : ℤ) + 1))) / 2) -
            (q ^ (n : ℤ) + q ^ (-(n : ℤ))) / 2 := by
          rw [mul_div_cancel₀ _ h2]
      _ = ((q + q⁻¹) * (q ^ ((n : ℤ) + 1) + q ^ (-((n : ℤ) + 1))) -
            (q ^ (n : ℤ) + q ^ (-(n : ℤ)))) / 2 := by
          rw [mul_div_assoc', sub_div]
      _ = (q * q ^ ((n : ℤ) + 1) + q⁻¹ * q ^ ((n : ℤ) + 1) +
            q * q ^ (-((n : ℤ) + 1)) + q⁻¹ * q ^ (-((n : ℤ) + 1)) -
            (q ^ (n : ℤ) + q ^ (-(n : ℤ)))) / 2 := by ring
      _ = (q ^ ((n : ℤ) + 2) + q ^ (-((n : ℤ) + 2))) / 2 := by
          rw [hq1, hq2, hq3, hq4]; ring
  | neg n ih =>
    rw [T_neg, ih, neg_neg, add_comm]

/-- Over any field `K` with `2 ≠ 0`, multiplying the evaluation of the `n`-th Chebyshev polynomial
of the second kind at `(q + q⁻¹) / 2` (`q ≠ 0`, `n : ℤ`) by `q - q⁻¹` gives
`q ^ (n + 1) - q ^ (-(n + 1))`. -/
theorem sub_inv_mul_U_eval_half_add_inv {q : K} (hq : q ≠ 0) (n : ℤ) :
    (q - q⁻¹) * (U K n).eval ((q + q⁻¹) / 2) = q ^ (n + 1) - q ^ (-(n + 1)) := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  have hstep : ∀ k : ℤ,
      (q + q⁻¹) * (q ^ k - q ^ (-k)) =
        (q ^ (k + 1) - q ^ (-(k + 1))) + (q ^ (k - 1) - q ^ (-(k - 1))) := fun k ↦ by
    have h1 : q * q ^ k = q ^ (k + 1) := by rw [← zpow_one_add₀ hq]; congr 1; ring
    have h2' : q⁻¹ * q ^ k = q ^ (k - 1) := by
      rw [← zpow_neg_one, ← zpow_add₀ hq]; congr 1; ring
    have h3 : q * q ^ (-k) = q ^ (-(k - 1)) := by rw [← zpow_one_add₀ hq]; congr 1; ring
    have h4 : q⁻¹ * q ^ (-k) = q ^ (-(k + 1)) := by
      rw [← zpow_neg_one, ← zpow_add₀ hq]; congr 1; ring
    calc
      (q + q⁻¹) * (q ^ k - q ^ (-k))
        = q * q ^ k - q * q ^ (-k) + q⁻¹ * q ^ k - q⁻¹ * q ^ (-k) := by ring
      _ = (q ^ (k + 1) - q ^ (-(k + 1))) + (q ^ (k - 1) - q ^ (-(k - 1))) := by
        rw [h1, h2', h3, h4]; ring
  induction n using Polynomial.Chebyshev.induct with
  | zero => simp
  | one =>
    rw [U_one, eval_mul, eval_ofNat, eval_X, mul_div_cancel₀ _ h2]
    have hq2 : q * q = q ^ (2 : ℤ) := (zpow_two q).symm
    have hqi2 : q⁻¹ * q⁻¹ = q ^ (-2 : ℤ) := by
      rw [← mul_inv, hq2, ← zpow_neg]
    calc
      (q - q⁻¹) * (q + q⁻¹) = q * q - q⁻¹ * q⁻¹ := by ring
      _ = q ^ ((1 : ℤ) + 1) - q ^ (-((1 : ℤ) + 1)) := by rw [hq2, hqi2]; ring_nf
  | add_two n ih1 ih2 =>
    rw [U_add_two, eval_sub, eval_mul, eval_mul, eval_ofNat, eval_X, mul_div_cancel₀ _ h2]
    calc
      (q - q⁻¹) * ((q + q⁻¹) * (U K (n + 1)).eval ((q + q⁻¹) / 2) -
          (U K n).eval ((q + q⁻¹) / 2))
        = (q + q⁻¹) * ((q - q⁻¹) * (U K (n + 1)).eval ((q + q⁻¹) / 2)) -
            (q - q⁻¹) * (U K n).eval ((q + q⁻¹) / 2) := by ring
      _ = (q + q⁻¹) * (q ^ ((n : ℤ) + 1 + 1) - q ^ (-((n : ℤ) + 1 + 1))) -
            (q ^ ((n : ℤ) + 1) - q ^ (-((n : ℤ) + 1))) := by rw [ih1, ih2]
      _ = q ^ ((n : ℤ) + 2 + 1) - q ^ (-((n : ℤ) + 2 + 1)) := by
          have hs := hstep ((n : ℤ) + 2)
          ring_nf at hs ⊢
          linear_combination hs
  | neg_add_one n ih1 ih2 =>
    rw [U_sub_one, eval_sub, eval_mul, eval_mul, eval_ofNat, eval_X, mul_div_cancel₀ _ h2]
    calc
      (q - q⁻¹) * ((q + q⁻¹) * (U K (-n)).eval ((q + q⁻¹) / 2) -
          (U K (-n + 1)).eval ((q + q⁻¹) / 2))
        = (q + q⁻¹) * ((q - q⁻¹) * (U K (-n)).eval ((q + q⁻¹) / 2)) -
            (q - q⁻¹) * (U K (-n + 1)).eval ((q + q⁻¹) / 2) := by ring
      _ = (q + q⁻¹) * (q ^ (-(n : ℤ) + 1) - q ^ (-(-(n : ℤ) + 1))) -
            (q ^ (-(n : ℤ) + 1 + 1) - q ^ (-(-(n : ℤ) + 1 + 1))) := by rw [ih1, ih2]
      _ = q ^ (-(n : ℤ) - 1 + 1) - q ^ (-(-(n : ℤ) - 1 + 1)) := by
          have hs := hstep (-(n : ℤ) + 1)
          ring_nf at hs ⊢
          linear_combination hs

end Laurent

/-! ### Double-argument and Pell identities for Chebyshev polynomials -/

section DoubleArgument

/-- Composing the `n`-th Chebyshev polynomial of the first kind with `2 * X ^ 2 - 1` yields the
`(2 * n)`-th Chebyshev polynomial of the first kind over any commutative ring `R`. -/
theorem T_comp_two_mul_X_sq_sub_one (R : Type*) [CommRing R] (n : ℤ) :
    (T R n).comp (2 * X ^ 2 - 1) = T R (2 * n) := by
  rw [← T_two, ← T_mul, mul_comm]

/-- Polynomial Pell identity `T_n(X)^2 - (X^2 - 1) * U_{n-1}(X)^2 = 1` for Chebyshev polynomials
over any commutative ring `R` and integer index `n : ℤ`. -/
theorem T_sq_sub_mul_U_sq (R : Type*) [CommRing R] (n : ℤ) :
    T R n ^ 2 - (X ^ 2 - 1) * U R (n - 1) ^ 2 = 1 := by
  have hstep : ∀ k : ℤ,
      T R (k + 1) ^ 2 - (X ^ 2 - 1) * U R k ^ 2 =
        T R k ^ 2 - (X ^ 2 - 1) * U R (k - 1) ^ 2 := fun k ↦ by
    have hT := T_eq_X_mul_T_sub_pol_U R (k - 1)
    have hU := U_eq_X_mul_U_add_T R (k - 1)
    rw [sub_add_cancel] at hU
    rw [show k - 1 + 2 = k + 1 by ring, sub_add_cancel] at hT
    rw [hT, hU]
    ring
  induction n with
  | zero => simp
  | succ k ih =>
    rw [add_sub_cancel_right, hstep k, ih]
  | pred k ih =>
    have hs := hstep (-(k : ℤ) - 1)
    rw [sub_add_cancel] at hs
    rw [← hs, ih]

/-- Double-argument identity `X * U_{n-1}(2X^2 - 1) = T_n(X) * U_{n-1}(X)` over any commutative
ring `R` and integer index `n : ℤ`. -/
theorem X_mul_U_comp_two_mul_X_sq_sub_one (R : Type*) [CommRing R] (n : ℤ) :
    X * (U R (n - 1)).comp (2 * X ^ 2 - 1) = T R n * U R (n - 1) := by
  induction n using Polynomial.Chebyshev.induct' with
  | zero => simp
  | one => simp
  | add_two n ih1 ih2 =>
    have hcomp : (U R ((n : ℤ) + 2 - 1)).comp (2 * X ^ 2 - 1) =
        2 * (2 * X ^ 2 - 1) * (U R ((n : ℤ) + 1 - 1)).comp (2 * X ^ 2 - 1) -
          (U R ((n : ℤ) - 1)).comp (2 * X ^ 2 - 1) := by
      have hu := congrArg (·.comp (2 * X ^ 2 - 1)) (U_add_two R ((n : ℤ) - 1))
      simp only [sub_comp, mul_comp, ofNat_comp, X_comp] at hu
      convert hu using 2 <;> ring_nf
    have hT1 : T R ((n : ℤ) + 1) = X * T R n - (1 - X ^ 2) * U R ((n : ℤ) - 1) := by
      have h := T_eq_X_mul_T_sub_pol_U R ((n : ℤ) - 1)
      rw [show (n : ℤ) - 1 + 2 = n + 1 by ring, sub_add_cancel] at h
      exact h
    have hU1 : U R n = X * U R ((n : ℤ) - 1) + T R n := by
      have h := U_eq_X_mul_U_add_T R ((n : ℤ) - 1)
      rw [sub_add_cancel] at h
      exact h
    have hT2 : T R ((n : ℤ) + 2) = X * T R ((n : ℤ) + 1) - (1 - X ^ 2) * U R n :=
      T_eq_X_mul_T_sub_pol_U R n
    have hU2 : U R ((n : ℤ) + 1) = X * U R n + T R ((n : ℤ) + 1) :=
      U_eq_X_mul_U_add_T R n
    calc
      X * (U R ((n : ℤ) + 2 - 1)).comp (2 * X ^ 2 - 1)
        = 2 * (2 * X ^ 2 - 1) * (X * (U R ((n : ℤ) + 1 - 1)).comp (2 * X ^ 2 - 1)) -
            X * (U R ((n : ℤ) - 1)).comp (2 * X ^ 2 - 1) := by rw [hcomp]; ring
      _ = 2 * (2 * X ^ 2 - 1) * (T R ((n : ℤ) + 1) * U R ((n : ℤ) + 1 - 1)) -
            T R n * U R ((n : ℤ) - 1) := by rw [ih1, ih2]
      _ = T R ((n : ℤ) + 2) * U R ((n : ℤ) + 2 - 1) := by
          rw [add_sub_cancel_right, show (n : ℤ) + 2 - 1 = (n : ℤ) + 1 by ring,
            hT2, hU2, hT1, hU1]
          ring
  | neg n ih =>
    rw [U_neg_sub_one, neg_comp, mul_neg, ih, T_neg, mul_neg]

/-- Double-argument factorization
`T_n(X) * (1 - T_n(2X^2 - 1)) = -2X(X^2 - 1) * U_{n-1}(X) * U_{n-1}(2X^2 - 1)` over any
commutative ring `R` and integer index `n : ℤ`. -/
theorem T_mul_one_sub_T_comp_two_mul_X_sq_sub_one (R : Type*) [CommRing R] (n : ℤ) :
    T R n * (1 - (T R n).comp (2 * X ^ 2 - 1)) =
      -2 * X * (X ^ 2 - 1) * U R (n - 1) * (U R (n - 1)).comp (2 * X ^ 2 - 1) := by
  have hT2n : (T R n).comp (2 * X ^ 2 - 1) = 2 * T R n ^ 2 - 1 := by
    rw [T_comp_two_mul_X_sq_sub_one, T_mul, T_two]
    simp [sub_comp, mul_comp, pow_comp, ofNat_comp, X_comp, one_comp]
  have hpell : T R n ^ 2 - 1 = (X ^ 2 - 1) * U R (n - 1) ^ 2 := by
    linear_combination T_sq_sub_mul_U_sq R n
  calc
    T R n * (1 - (T R n).comp (2 * X ^ 2 - 1))
      = -2 * T R n * (T R n ^ 2 - 1) := by rw [hT2n]; ring
    _ = -2 * (X ^ 2 - 1) * U R (n - 1) * (T R n * U R (n - 1)) := by rw [hpell]; ring
    _ = -2 * (X ^ 2 - 1) * U R (n - 1) * (X * (U R (n - 1)).comp (2 * X ^ 2 - 1)) := by
        rw [← X_mul_U_comp_two_mul_X_sq_sub_one]
    _ = -2 * X * (X ^ 2 - 1) * U R (n - 1) * (U R (n - 1)).comp (2 * X ^ 2 - 1) := by ring

/-- Pointwise evaluation form of the double-argument Chebyshev factorization over any commutative
ring `R`: `T_n(x) * (1 - T_n(2x^2 - 1)) = -2x(x^2 - 1) * U_{n-1}(x) * U_{n-1}(2x^2 - 1)`. -/
theorem T_eval_mul_one_sub_T_eval_two_mul_sq_sub_one {R : Type*} [CommRing R] (n : ℤ) (x : R) :
    (T R n).eval x * (1 - (T R n).eval (2 * x ^ 2 - 1)) =
      -2 * x * (x ^ 2 - 1) * (U R (n - 1)).eval x * (U R (n - 1)).eval (2 * x ^ 2 - 1) := by
  have h := congrArg (eval x) (T_mul_one_sub_T_comp_two_mul_X_sq_sub_one R n)
  simpa [eval_comp] using h

end DoubleArgument

/-! ### Golden-ratio special evaluations -/

section GoldenEvaluations

open scoped goldenRatio

private lemma coe_fib_mul_sqrt_five (k : ℕ) :
    Real.sqrt 5 * (Nat.fib k : ℝ) = φ ^ k - ψ ^ k := by
  rw [Real.coe_fib_eq, mul_div_cancel₀ _ (by positivity)]

private lemma inv_goldenRatio_pow_two_mul (m : ℕ) :
    (φ ^ (2 * m))⁻¹ = ψ ^ (2 * m) := by
  rw [← inv_pow, Real.inv_goldenRatio, pow_mul, neg_sq, ← pow_mul]

private lemma inv_goldenRatio_pow_odd {r : ℕ} (hr : Odd r) :
    (φ ^ r)⁻¹ = -ψ ^ r := by
  rw [← inv_pow, Real.inv_goldenRatio, hr.neg_pow]

/-- Evaluation of the `n`-th Chebyshev polynomial of the first kind at `lucas (2 * m) / 2`:
`T_n(L_{2m} / 2) = L_{2nm} / 2`. -/
theorem T_eval_half_lucas_two_mul (m n : ℕ) :
    (T ℝ n).eval ((Nat.lucas (2 * m) : ℝ) / 2) = (Nat.lucas (2 * n * m) : ℝ) / 2 := by
  have hq : φ ^ (2 * m) ≠ 0 := pow_ne_zero _ Real.goldenRatio_ne_zero
  have hx : (Nat.lucas (2 * m) : ℝ) / 2 = (φ ^ (2 * m) + (φ ^ (2 * m))⁻¹) / 2 := by
    rw [PaperLib.Real.coe_lucas_eq, inv_goldenRatio_pow_two_mul]
  rw [hx, T_eval_half_add_inv hq n, zpow_natCast, zpow_neg, zpow_natCast, ← inv_pow,
    inv_goldenRatio_pow_two_mul, ← pow_mul, ← pow_mul,
    show 2 * m * n = 2 * n * m by ring, ← PaperLib.Real.coe_lucas_eq]

/-- Evaluation of the `(n - 1)`-st Chebyshev polynomial of the second kind at
`lucas (2 * m) / 2` for `1 ≤ m`: `U_{n-1}(L_{2m} / 2) = F_{2nm} / F_{2m}`. -/
theorem U_eval_half_lucas_two_mul {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    (U ℝ ((n : ℤ) - 1)).eval ((Nat.lucas (2 * m) : ℝ) / 2) =
      (Nat.fib (2 * n * m) : ℝ) / (Nat.fib (2 * m) : ℝ) := by
  have hq : φ ^ (2 * m) ≠ 0 := pow_ne_zero _ Real.goldenRatio_ne_zero
  have hx : (Nat.lucas (2 * m) : ℝ) / 2 = (φ ^ (2 * m) + (φ ^ (2 * m))⁻¹) / 2 := by
    rw [PaperLib.Real.coe_lucas_eq, inv_goldenRatio_pow_two_mul]
  have hU := sub_inv_mul_U_eval_half_add_inv hq ((n : ℤ) - 1)
  rw [← hx, sub_add_cancel, zpow_natCast, zpow_neg, zpow_natCast] at hU
  have hpow1 : (φ ^ (2 * m)) ^ n = φ ^ (2 * n * m) := by
    rw [← pow_mul, show 2 * m * n = 2 * n * m by ring]
  have hpow2 : (φ ^ (2 * n * m))⁻¹ = ψ ^ (2 * n * m) := by
    rw [show 2 * n * m = 2 * (n * m) by ring, inv_goldenRatio_pow_two_mul]
  have hdiff : φ ^ (2 * m) - (φ ^ (2 * m))⁻¹ = Real.sqrt 5 * (Nat.fib (2 * m) : ℝ) := by
    rw [inv_goldenRatio_pow_two_mul, coe_fib_mul_sqrt_five]
  rw [hdiff, hpow1, hpow2, ← coe_fib_mul_sqrt_five] at hU
  have hfpos : (0 : ℝ) < Nat.fib (2 * m) :=
    Nat.cast_pos.mpr (Nat.fib_pos.mpr (by omega))
  rw [eq_div_iff hfpos.ne']
  apply mul_left_cancel₀ (show Real.sqrt 5 ≠ 0 by positivity)
  linear_combination hU

/-- Special evaluation `T_n(3 / 2) = L_{2n} / 2` for every `n : ℕ`. -/
theorem T_eval_three_halves (n : ℕ) :
    (T ℝ n).eval (3 / 2) = (Nat.lucas (2 * n) : ℝ) / 2 := by
  have h := T_eval_half_lucas_two_mul 1 n
  rw [Nat.mul_one, Nat.lucas_two, Nat.cast_ofNat, mul_one] at h
  exact h

/-- Special evaluation `U_n(3 / 2) = F_{2n + 2}` for every `n : ℕ`. -/
theorem U_eval_three_halves (n : ℕ) :
    (U ℝ n).eval (3 / 2) = (Nat.fib (2 * n + 2) : ℝ) := by
  have h := U_eval_half_lucas_two_mul le_rfl (n + 1)
  have hF2 : Nat.fib 2 = 1 := by norm_num
  rw [Nat.mul_one, Nat.lucas_two, hF2, Nat.cast_ofNat, Nat.cast_one, div_one,
    Nat.cast_add, Nat.cast_one, add_sub_cancel_right,
    show 2 * (n + 1) * 1 = 2 * n + 2 by ring] at h
  exact h

private lemma lucas_four : Nat.lucas 4 = 7 := by
  rw [show (4 : ℕ) = 2 + 2 from rfl, Nat.lucas_add_two, Nat.lucas_two]
  rw [show (2 + 1 : ℕ) = 1 + 2 from rfl, Nat.lucas_add_two, Nat.lucas_one, Nat.lucas_two]

/-- Special evaluation `T_n(7 / 2) = L_{4n} / 2` for every `n : ℕ`. -/
theorem T_eval_seven_halves (n : ℕ) :
    (T ℝ n).eval (7 / 2) = (Nat.lucas (4 * n) : ℝ) / 2 := by
  have h := T_eval_half_lucas_two_mul 2 n
  rw [show 2 * 2 = 4 from rfl, lucas_four, Nat.cast_ofNat, show 2 * n * 2 = 4 * n by ring] at h
  exact h

/-- Special evaluation `U_n(7 / 2) = F_{4n + 4} / 3` for every `n : ℕ`. -/
theorem U_eval_seven_halves (n : ℕ) :
    (U ℝ n).eval (7 / 2) = (Nat.fib (4 * n + 4) : ℝ) / 3 := by
  have h := U_eval_half_lucas_two_mul (m := 2) (by omega) (n + 1)
  have hF4 : Nat.fib 4 = 3 := by norm_num
  rw [show 2 * 2 = 4 from rfl, lucas_four, hF4, Nat.cast_ofNat, Nat.cast_ofNat,
    Nat.cast_add, Nat.cast_one, add_sub_cancel_right,
    show 2 * (n + 1) * 2 = 4 * n + 4 by ring] at h
  exact h

/-- Parity-split evaluation of `T_n(√5 * F_r / 2)` for odd `r` in terms of `L_{r * n}` and
`F_{r * n}`. -/
theorem T_eval_odd_power_goldenRatio {r : ℕ} (hr : Odd r) (n : ℕ) :
    (T ℝ n).eval (Real.sqrt 5 * (Nat.fib r : ℝ) / 2) =
      if Even n then (Nat.lucas (r * n) : ℝ) / 2
      else Real.sqrt 5 * (Nat.fib (r * n) : ℝ) / 2 := by
  have hq : φ ^ r ≠ 0 := pow_ne_zero _ Real.goldenRatio_ne_zero
  have hx : Real.sqrt 5 * (Nat.fib r : ℝ) / 2 = (φ ^ r + (φ ^ r)⁻¹) / 2 := by
    rw [coe_fib_mul_sqrt_five, inv_goldenRatio_pow_odd hr, sub_eq_add_neg]
  rw [hx, T_eval_half_add_inv hq n, zpow_natCast, zpow_neg, zpow_natCast, ← inv_pow,
    inv_goldenRatio_pow_odd hr, ← pow_mul]
  by_cases hn : Even n
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hn h, hn.neg_pow, ← pow_mul,
      ← PaperLib.Real.coe_lucas_eq]
  · have hodd : Odd n := Nat.not_even_iff_odd.mp hn
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hn, hodd.neg_pow, ← pow_mul, ← sub_eq_add_neg,
      ← coe_fib_mul_sqrt_five]

/-- Parity-split evaluation of `L_r * U_n(√5 * F_r / 2)` for odd `r` in terms of
`L_{r * (n + 1)}` and `F_{r * (n + 1)}`. -/
theorem U_eval_odd_power_goldenRatio {r : ℕ} (hr : Odd r) (n : ℕ) :
    (Nat.lucas r : ℝ) * (U ℝ n).eval (Real.sqrt 5 * (Nat.fib r : ℝ) / 2) =
      if Even n then (Nat.lucas (r * (n + 1)) : ℝ)
      else Real.sqrt 5 * (Nat.fib (r * (n + 1)) : ℝ) := by
  have hq : φ ^ r ≠ 0 := pow_ne_zero _ Real.goldenRatio_ne_zero
  have hx : Real.sqrt 5 * (Nat.fib r : ℝ) / 2 = (φ ^ r + (φ ^ r)⁻¹) / 2 := by
    rw [coe_fib_mul_sqrt_five, inv_goldenRatio_pow_odd hr, sub_eq_add_neg]
  have hsub : (Nat.lucas r : ℝ) = φ ^ r - (φ ^ r)⁻¹ := by
    rw [PaperLib.Real.coe_lucas_eq, inv_goldenRatio_pow_odd hr, sub_neg_eq_add]
  rw [hsub, hx, sub_inv_mul_U_eval_half_add_inv hq n,
    show (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) by push_cast; rfl,
    zpow_natCast, zpow_neg, zpow_natCast, ← inv_pow, inv_goldenRatio_pow_odd hr, ← pow_mul]
  by_cases hn : Even n
  · have hodd1 : Odd (n + 1) := hn.add_one
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hn h, hodd1.neg_pow, ← pow_mul, sub_neg_eq_add,
      ← PaperLib.Real.coe_lucas_eq]
  · have heven1 : Even (n + 1) := (Nat.not_even_iff_odd.mp hn).add_one
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hn, heven1.neg_pow, ← pow_mul,
      ← coe_fib_mul_sqrt_five]

/-- Parity-split evaluation of `T_n(√5 / 2)` in terms of companion Lucas and Fibonacci numbers. -/
theorem T_eval_sqrt_five_div_two (n : ℕ) :
    (T ℝ n).eval (Real.sqrt 5 / 2) =
      if Even n then (Nat.lucas n : ℝ) / 2 else Real.sqrt 5 * (Nat.fib n : ℝ) / 2 := by
  simpa using T_eval_odd_power_goldenRatio odd_one n

/-- For even `n`, `T_n(√5 / 2) = L_n / 2`. -/
theorem T_eval_sqrt_five_div_two_of_even {n : ℕ} (hn : Even n) :
    (T ℝ n).eval (Real.sqrt 5 / 2) = (Nat.lucas n : ℝ) / 2 := by
  rw [T_eval_sqrt_five_div_two, ite_eq_left_iff.mpr fun h ↦ absurd hn h]

/-- For odd `n`, `T_n(√5 / 2) = √5 * F_n / 2`. -/
theorem T_eval_sqrt_five_div_two_of_odd {n : ℕ} (hn : Odd n) :
    (T ℝ n).eval (Real.sqrt 5 / 2) = Real.sqrt 5 * (Nat.fib n : ℝ) / 2 := by
  rw [T_eval_sqrt_five_div_two, ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.not_even_iff_odd.mpr hn)]

/-- Parity-split evaluation of `U_n(√5 / 2)` in terms of companion Lucas and Fibonacci numbers. -/
theorem U_eval_sqrt_five_div_two (n : ℕ) :
    (U ℝ n).eval (Real.sqrt 5 / 2) =
      if Even n then (Nat.lucas (n + 1) : ℝ) else Real.sqrt 5 * (Nat.fib (n + 1) : ℝ) := by
  simpa using U_eval_odd_power_goldenRatio odd_one n

/-- For even `n`, `U_n(√5 / 2) = L_{n + 1}`. -/
theorem U_eval_sqrt_five_div_two_of_even {n : ℕ} (hn : Even n) :
    (U ℝ n).eval (Real.sqrt 5 / 2) = (Nat.lucas (n + 1) : ℝ) := by
  rw [U_eval_sqrt_five_div_two, ite_eq_left_iff.mpr fun h ↦ absurd hn h]

/-- For odd `n`, `U_n(√5 / 2) = √5 * F_{n + 1}`. -/
theorem U_eval_sqrt_five_div_two_of_odd {n : ℕ} (hn : Odd n) :
    (U ℝ n).eval (Real.sqrt 5 / 2) = Real.sqrt 5 * (Nat.fib (n + 1) : ℝ) := by
  rw [U_eval_sqrt_five_div_two, ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.not_even_iff_odd.mpr hn)]

/-- Parity-split evaluation of `T_n(√5)` in terms of `L_{3n}` and `F_{3n}`. -/
theorem T_eval_sqrt_five (n : ℕ) :
    (T ℝ n).eval (Real.sqrt 5) =
      if Even n then (Nat.lucas (3 * n) : ℝ) / 2 else Real.sqrt 5 * (Nat.fib (3 * n) : ℝ) / 2 := by
  have h := T_eval_odd_power_goldenRatio (r := 3) (by decide) n
  have hF3 : Nat.fib 3 = 2 := by norm_num
  rw [hF3, Nat.cast_ofNat, mul_div_cancel_right₀ _ two_ne_zero] at h
  exact h

/-- For even `n`, `T_n(√5) = L_{3n} / 2`. -/
theorem T_eval_sqrt_five_of_even {n : ℕ} (hn : Even n) :
    (T ℝ n).eval (Real.sqrt 5) = (Nat.lucas (3 * n) : ℝ) / 2 := by
  rw [T_eval_sqrt_five, ite_eq_left_iff.mpr fun h ↦ absurd hn h]

/-- For odd `n`, `T_n(√5) = √5 * F_{3n} / 2`. -/
theorem T_eval_sqrt_five_of_odd {n : ℕ} (hn : Odd n) :
    (T ℝ n).eval (Real.sqrt 5) = Real.sqrt 5 * (Nat.fib (3 * n) : ℝ) / 2 := by
  rw [T_eval_sqrt_five, ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.not_even_iff_odd.mpr hn)]

/-- Parity-split evaluation of `U_n(√5)` in terms of `L_{3n + 3}` and `F_{3n + 3}`. -/
theorem U_eval_sqrt_five (n : ℕ) :
    (U ℝ n).eval (Real.sqrt 5) =
      if Even n then (Nat.lucas (3 * n + 3) : ℝ) / 4
      else Real.sqrt 5 * (Nat.fib (3 * n + 3) : ℝ) / 4 := by
  have h := U_eval_odd_power_goldenRatio (r := 3) (by decide) n
  have hF3 : Nat.fib 3 = 2 := by norm_num
  have hL3 : Nat.lucas 3 = 4 := by
    rw [show (3 : ℕ) = 1 + 2 from rfl, Nat.lucas_add_two, Nat.lucas_one, Nat.lucas_two]
  rw [hF3, hL3, Nat.cast_ofNat, Nat.cast_ofNat, mul_div_cancel_right₀ _ two_ne_zero,
    show 3 * (n + 1) = 3 * n + 3 by ring] at h
  apply mul_left_cancel₀ (show (4 : ℝ) ≠ 0 by norm_num)
  rw [h]
  split_ifs <;> ring

/-- For even `n`, `U_n(√5) = L_{3n + 3} / 4`. -/
theorem U_eval_sqrt_five_of_even {n : ℕ} (hn : Even n) :
    (U ℝ n).eval (Real.sqrt 5) = (Nat.lucas (3 * n + 3) : ℝ) / 4 := by
  rw [U_eval_sqrt_five, ite_eq_left_iff.mpr fun h ↦ absurd hn h]

/-- For odd `n`, `U_n(√5) = √5 * F_{3n + 3} / 4`. -/
theorem U_eval_sqrt_five_of_odd {n : ℕ} (hn : Odd n) :
    (U ℝ n).eval (Real.sqrt 5) = Real.sqrt 5 * (Nat.fib (3 * n + 3) : ℝ) / 4 := by
  rw [U_eval_sqrt_five, ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.not_even_iff_odd.mpr hn)]

end GoldenEvaluations

/-! ### Twisted discrete-circle resolvent sum and hyperbolic cosine kernel sum -/

section CircleResolvent

private lemma sum_U_zpow_telescoping (z : ℂ) {ζ : ℂ} (hζ : ζ ≠ 0) (m : ℕ) :
    (2 * z - (ζ + ζ⁻¹)) * ∑ k ∈ Finset.range m, (U ℂ ((k : ℤ) - 1)).eval z * ζ ^ (-(k : ℤ)) =
      ((U ℂ ((m : ℤ) - 1)).eval z * ζ - (U ℂ ((m : ℤ) - 2)).eval z) * ζ ^ (-(m : ℤ)) - 1 := by
  let P : ℤ → ℂ := fun k ↦
    (U ℂ k).eval z * ζ ^ (-k) - (U ℂ (k - 1)).eval z * ζ ^ (-(k + 1))
  have hstep : ∀ k : ℕ, P k - P ((k : ℤ) - 1) =
      (2 * z - (ζ + ζ⁻¹)) * ((U ℂ ((k : ℤ) - 1)).eval z * ζ ^ (-(k : ℤ))) := fun k ↦ by
    have hU := congrArg (eval z) (U_eq ℂ k)
    simp only [eval_sub, eval_mul, eval_ofNat, eval_X] at hU
    have hz1 : ζ ^ (-((k : ℤ) + 1)) = ζ ^ (-(k : ℤ)) * ζ⁻¹ := by
      rw [← zpow_neg_one, ← zpow_add₀ hζ]; congr 1; ring
    have hz2 : ζ ^ (-((k : ℤ) - 1)) = ζ ^ (-(k : ℤ)) * ζ := by
      rw [← zpow_add_one₀ hζ]; congr 1; ring
    dsimp only [P]
    rw [show (k : ℤ) - 1 + 1 = (k : ℤ) by ring, show (k : ℤ) - 1 - 1 = (k : ℤ) - 2 by ring,
      hz1, hz2, hU]
    ring
  rw [Finset.mul_sum, ← Finset.sum_congr rfl fun k _ ↦ hstep k]
  have htel : ∑ k ∈ Finset.range m, (P k - P ((k : ℤ) - 1)) = P ((m : ℤ) - 1) - P (-1) := by
    have hshift := Finset.sum_range_sub (fun t : ℕ ↦ P ((t : ℤ) - 1)) m
    simpa [Nat.cast_add, Nat.cast_one, add_sub_cancel_right] using hshift
  rw [htel]
  dsimp only [P]
  have hm1 : ζ ^ (-(((m : ℤ) - 1) + 1)) = ζ ^ (-(m : ℤ)) := by congr 1; ring
  have hm2 : ζ ^ (-((m : ℤ) - 1)) = ζ * ζ ^ (-(m : ℤ)) := by
    rw [← zpow_one_add₀ hζ]; congr 1; ring
  rw [hm1, hm2, show (m : ℤ) - 1 - 1 = (m : ℤ) - 2 by ring]
  simp only [show (-1 : ℤ) - 1 = -2 from rfl, show (-1 : ℤ) + 1 = 0 from rfl, U_neg_one,
    eval_zero, zero_mul, U_neg_two, eval_neg, eval_one, neg_zero, zpow_zero, mul_one, zero_sub,
    neg_neg]
  ring

private lemma mul_sum_U_zpow_eq_two_mul_T_sub (z : ℂ) {ζ : ℂ} (hζ : ζ ≠ 0) (m : ℕ) :
    (2 * z - (ζ + ζ⁻¹)) *
        ∑ k ∈ Finset.range m,
          ((U ℂ ((m : ℤ) - k - 1)).eval z + ζ ^ m * (U ℂ ((k : ℤ) - 1)).eval z) *
            ζ ^ (-(k : ℤ)) =
      2 * (T ℂ m).eval z - (ζ ^ m + (ζ ^ m)⁻¹) := by
  have h1 := congrArg (ζ ^ m * ·) (sum_U_zpow_telescoping z hζ m)
  have h2 := congrArg (ζ ^ (-(m : ℤ)) * ·)
    (sum_U_zpow_telescoping z (inv_ne_zero hζ) (m + 1))
  rw [inv_inv, add_comm ζ⁻¹ ζ] at h2
  have hzinv : ∀ a : ℤ, (ζ⁻¹) ^ (-a) = ζ ^ a := fun a ↦ by
    rw [inv_zpow, zpow_neg, inv_inv]
  have hsum2 : ζ ^ (-(m : ℤ)) *
      ((2 * z - (ζ + ζ⁻¹)) *
        ∑ r ∈ Finset.range (m + 1), (U ℂ ((r : ℤ) - 1)).eval z * (ζ⁻¹) ^ (-(r : ℤ))) =
      (2 * z - (ζ + ζ⁻¹)) *
        ∑ k ∈ Finset.range m, (U ℂ ((m : ℤ) - k - 1)).eval z * ζ ^ (-(k : ℤ)) := by
    rw [← mul_assoc, mul_comm (ζ ^ (-(m : ℤ))), mul_assoc, Finset.mul_sum,
      Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_sub, U_neg_one, eval_zero, zero_mul, mul_zero, add_zero]
    rw [← Finset.sum_range_reflect]
    refine congrArg ((2 * z - (ζ + ζ⁻¹)) * ·) (Finset.sum_congr rfl fun k hk ↦ ?_)
    have hkm : k < m := Finset.mem_range.mp hk
    have hidx : (m - 1 - k + 1 : ℕ) = m - k := by omega
    rw [hidx, hzinv, Nat.cast_sub hkm.le, ← mul_assoc,
      mul_comm (ζ ^ (-(m : ℤ))), mul_assoc, ← zpow_add₀ hζ]
    congr 2
    ring
  rw [hsum2] at h2
  have hzm : ζ ^ m * ζ ^ (-(m : ℤ)) = 1 := by
    rw [← zpow_natCast, ← zpow_add₀ hζ, add_neg_cancel, zpow_zero]
  have hrhs1 : ζ ^ m *
      (((U ℂ ((m : ℤ) - 1)).eval z * ζ - (U ℂ ((m : ℤ) - 2)).eval z) * ζ ^ (-(m : ℤ)) - 1) =
      (U ℂ ((m : ℤ) - 1)).eval z * ζ - (U ℂ ((m : ℤ) - 2)).eval z - ζ ^ m := by
    calc
      ζ ^ m * (((U ℂ ((m : ℤ) - 1)).eval z * ζ - (U ℂ ((m : ℤ) - 2)).eval z) *
          ζ ^ (-(m : ℤ)) - 1)
        = ((U ℂ ((m : ℤ) - 1)).eval z * ζ - (U ℂ ((m : ℤ) - 2)).eval z) *
            (ζ ^ m * ζ ^ (-(m : ℤ))) - ζ ^ m := by ring
      _ = (U ℂ ((m : ℤ) - 1)).eval z * ζ - (U ℂ ((m : ℤ) - 2)).eval z - ζ ^ m := by
          rw [hzm, mul_one]
  have hrhs2 : ζ ^ (-(m : ℤ)) *
      (((U ℂ (((m + 1 : ℕ) : ℤ) - 1)).eval z * ζ⁻¹ -
          (U ℂ (((m + 1 : ℕ) : ℤ) - 2)).eval z) * (ζ⁻¹) ^ (-((m + 1 : ℕ) : ℤ)) - 1) =
      (U ℂ m).eval z - (U ℂ ((m : ℤ) - 1)).eval z * ζ - (ζ ^ m)⁻¹ := by
    rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right,
      show (m : ℤ) + 1 - 2 = (m : ℤ) - 1 by ring, hzinv, zpow_add_one₀ hζ, zpow_natCast]
    calc
      ζ ^ (-(m : ℤ)) *
          (((U ℂ m).eval z * ζ⁻¹ - (U ℂ ((m : ℤ) - 1)).eval z) * (ζ ^ m * ζ) - 1)
        = ((U ℂ m).eval z * (ζ⁻¹ * ζ) - (U ℂ ((m : ℤ) - 1)).eval z * ζ) *
            (ζ ^ m * ζ ^ (-(m : ℤ))) - ζ ^ (-(m : ℤ)) := by ring
      _ = (U ℂ m).eval z - (U ℂ ((m : ℤ) - 1)).eval z * ζ - (ζ ^ m)⁻¹ := by
          rw [inv_mul_cancel₀ hζ, hzm, mul_one, mul_one, zpow_neg, zpow_natCast]
  rw [hrhs1] at h1
  rw [hrhs2] at h2
  have hTU := congrArg (eval z) (two_mul_T_eq_U_sub_U ℂ ((m : ℤ) - 2))
  rw [sub_add_cancel] at hTU
  simp only [eval_mul, eval_ofNat, eval_sub] at hTU
  have hsum1 : ζ ^ m *
      ((2 * z - (ζ + ζ⁻¹)) *
        ∑ k ∈ Finset.range m, (U ℂ ((k : ℤ) - 1)).eval z * ζ ^ (-(k : ℤ))) =
      (2 * z - (ζ + ζ⁻¹)) *
        ∑ k ∈ Finset.range m, ζ ^ m * (U ℂ ((k : ℤ) - 1)).eval z * ζ ^ (-(k : ℤ)) := by
    rw [← mul_assoc, mul_comm (ζ ^ m), mul_assoc, Finset.mul_sum]
    refine congrArg ((2 * z - (ζ + ζ⁻¹)) * ·) (Finset.sum_congr rfl fun k _ ↦ ?_)
    ring
  rw [hsum1] at h1
  have hadd := congrArg₂ (· + ·) h2 h1
  rw [← mul_add, ← Finset.sum_add_distrib] at hadd
  refine Eq.trans ?_ (hadd.trans ?_)
  · refine congrArg ((2 * z - (ζ + ζ⁻¹)) * ·) (Finset.sum_congr rfl fun k _ ↦ ?_)
    ring
  · linear_combination -hTU

private lemma exp_add_inv_eq_two_mul_cos (θ : ℝ) :
    Complex.exp (2 * Real.pi * Complex.I * θ) +
        (Complex.exp (2 * Real.pi * Complex.I * θ))⁻¹ =
      2 * (Real.cos (2 * Real.pi * θ) : ℂ) := by
  rw [← Complex.exp_neg, Complex.ofReal_cos, Complex.cos, Complex.ofReal_mul, Complex.ofReal_mul,
    Complex.ofReal_ofNat]
  have h1 : 2 * (Real.pi : ℂ) * Complex.I * θ = 2 * Real.pi * θ * Complex.I := by ring
  have h2 : -(2 * (Real.pi : ℂ) * Complex.I * θ) = -(2 * Real.pi * θ) * Complex.I := by ring
  rw [h1, neg_mul, ← neg_mul]
  ring

private lemma twisted_root_pow {m : ℕ} (hm : 1 ≤ m) (β : ℝ) (j : ℕ) :
    Complex.exp (2 * Real.pi * Complex.I * (j + β) / m) ^ m =
      Complex.exp (2 * Real.pi * Complex.I * β) := by
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [← Complex.exp_natCast_mul,
    show (m : ℂ) * (2 * Real.pi * Complex.I * ((j : ℂ) + β) / m) =
      (j : ℂ) * (2 * Real.pi * Complex.I) + 2 * Real.pi * Complex.I * β by
      field_simp [hm0],
    Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, one_mul]

private lemma cos_two_mul_eq_one_sub_two_mul_sin_sq (θ : ℝ) :
    Real.cos (2 * θ) = 1 - 2 * Real.sin θ ^ 2 := by
  rw [Real.cos_two_mul']
  have h := Real.sin_sq_add_cos_sq θ
  linarith

private lemma two_mul_add_one_sub_root_sum (m : ℕ) (s : ℂ) (β : ℝ) (j : ℕ) :
    2 * (s + 1) - (Complex.exp (2 * Real.pi * Complex.I * (j + β) / m) +
        (Complex.exp (2 * Real.pi * Complex.I * (j + β) / m))⁻¹) =
      2 * (s + 2 * (Real.sin (Real.pi * (j + β) / m) : ℂ) ^ 2) := by
  have hexp : 2 * (Real.pi : ℂ) * Complex.I * ((j : ℂ) + β) / m =
      2 * Real.pi * Complex.I * (((j + β) / m : ℝ) : ℂ) := by
    push_cast; ring
  rw [hexp, exp_add_inv_eq_two_mul_cos]
  have hcos : Real.cos (2 * Real.pi * ((j + β) / m)) =
      1 - 2 * Real.sin (Real.pi * (j + β) / m) ^ 2 := by
    rw [show 2 * Real.pi * ((j + β) / m) = 2 * (Real.pi * (j + β) / m) by ring,
      cos_two_mul_eq_one_sub_two_mul_sin_sq]
  rw [hcos]
  push_cast
  ring

/-- Nonvanishing of every twisted discrete-circle denominator
`s + 2 * sin(π * (j + β) / m)^2` when `1 ≤ m` and `T_m(s + 1) ≠ cos(2πβ)`. -/
theorem add_two_mul_sin_sq_ne_zero_of_T_eval_ne {m : ℕ} (hm : 1 ≤ m) {s : ℂ} {β : ℝ}
    (hT : (T ℂ m).eval (s + 1) ≠ (Real.cos (2 * Real.pi * β) : ℂ)) (j : ℕ) :
    s + 2 * (Real.sin (Real.pi * (j + β) / m) : ℂ) ^ 2 ≠ 0 := by
  intro hzero
  have hid := mul_sum_U_zpow_eq_two_mul_T_sub (s + 1)
    (Complex.exp_ne_zero (2 * Real.pi * Complex.I * (j + β) / m)) m
  rw [two_mul_add_one_sub_root_sum, hzero, mul_zero, zero_mul, twisted_root_pow hm,
    exp_add_inv_eq_two_mul_cos] at hid
  apply hT
  linear_combination -hid / 2

private lemma sum_exp_int_div_eq {m : ℕ} (hm : 1 ≤ m) {d : ℤ}
    (hd_lo : -(m : ℤ) < d) (hd_hi : d < (m : ℤ)) :
    ∑ j ∈ Finset.range m,
        Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * d / m) =
      if d = 0 then (m : ℂ) else 0 := by
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  split_ifs with hd0
  · subst hd0
    simp
  · set ω : ℂ := Complex.exp (2 * Real.pi * Complex.I * d / m)
    have hpow : ∀ j : ℕ, Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * d / m) = ω ^ j :=
      fun j ↦ by
        rw [← Complex.exp_natCast_mul]
        congr 1
        ring
    simp_rw [hpow]
    have hω1 : ω ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨r, hr⟩ := h1
      have hpi : 2 * (Real.pi : ℂ) * Complex.I ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
          Complex.I_ne_zero
      have hdr : (d : ℂ) = (r : ℂ) * m := by
        apply mul_left_cancel₀ hpi
        calc
          2 * (Real.pi : ℂ) * Complex.I * d = (2 * Real.pi * Complex.I * d / m) * m := by
            rw [div_mul_cancel₀ _ hm0]
          _ = r * (2 * Real.pi * Complex.I) * m := by rw [hr]
          _ = 2 * Real.pi * Complex.I * (r * m) := by ring
      have hd_eq : d = r * (m : ℤ) := by exact_mod_cast hdr
      subst hd_eq
      rcases lt_trichotomy r 0 with hrlt | rfl | hrgt
      · nlinarith
      · exact hd0 (zero_mul _)
      · nlinarith
    rw [geom_sum_eq hω1, ← Complex.exp_natCast_mul, mul_div_cancel₀ _ hm0,
      show 2 * (Real.pi : ℂ) * Complex.I * d = d * (2 * Real.pi * Complex.I) by ring,
      Complex.exp_int_mul_two_pi_mul_I, sub_self, zero_div]

private lemma sum_twisted_circle_resolvent_lt {m r : ℕ} (hm : 1 ≤ m) (hr : r < m) {s : ℂ} {β : ℝ}
    (hT : (T ℂ m).eval (s + 1) ≠ (Real.cos (2 * Real.pi * β) : ℂ)) :
    (1 / (m : ℂ)) * ∑ j ∈ Finset.range m,
        Complex.exp (2 * Real.pi * Complex.I * (j * r : ℝ) / m) /
          (s + 2 * (Real.sin (Real.pi * (j + β) / m) : ℂ) ^ 2) =
      Complex.exp (-2 * Real.pi * Complex.I * (β * r) / m) *
        ((U ℂ ((m : ℤ) - r - 1)).eval (s + 1) +
          Complex.exp (2 * Real.pi * Complex.I * β) * (U ℂ ((r : ℤ) - 1)).eval (s + 1)) /
        ((T ℂ m).eval (s + 1) - (Real.cos (2 * Real.pi * β) : ℂ)) := by
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hTsub : (T ℂ m).eval (s + 1) - (Real.cos (2 * Real.pi * β) : ℂ) ≠ 0 := sub_ne_zero.mpr hT
  set α : ℂ := Complex.exp (2 * Real.pi * Complex.I * β)
  let c : ℕ → ℂ := fun k ↦
    (U ℂ ((m : ℤ) - k - 1)).eval (s + 1) + α * (U ℂ ((k : ℤ) - 1)).eval (s + 1)
  have hj_eq : ∀ j : ℕ,
      ((T ℂ m).eval (s + 1) - (Real.cos (2 * Real.pi * β) : ℂ)) *
        (Complex.exp (2 * Real.pi * Complex.I * (j * r : ℝ) / m) /
          (s + 2 * (Real.sin (Real.pi * (j + β) / m) : ℂ) ^ 2)) =
        ∑ k ∈ Finset.range m,
          c k * Complex.exp (-2 * Real.pi * Complex.I * (β * k) / m) *
            Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * ((r : ℤ) - (k : ℤ)) / m) := by
    intro j
    have hden := add_two_mul_sin_sq_ne_zero_of_T_eval_ne hm hT j
    have hid := mul_sum_U_zpow_eq_two_mul_T_sub (s + 1)
      (Complex.exp_ne_zero (2 * Real.pi * Complex.I * (j + β) / m)) m
    rw [two_mul_add_one_sub_root_sum, twisted_root_pow hm, exp_add_inv_eq_two_mul_cos] at hid
    have hid' : (T ℂ m).eval (s + 1) - (Real.cos (2 * Real.pi * β) : ℂ) =
        (s + 2 * (Real.sin (Real.pi * (j + β) / m) : ℂ) ^ 2) *
          ∑ k ∈ Finset.range m,
            c k * (Complex.exp (2 * Real.pi * Complex.I * (j + β) / m)) ^ (-(k : ℤ)) := by
      linear_combination -hid / 2
    rw [mul_div_assoc', div_eq_iff hden]
    calc
      ((T ℂ m).eval (s + 1) - (Real.cos (2 * Real.pi * β) : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * (j * r : ℝ) / m)
        = (s + 2 * (Real.sin (Real.pi * (j + β) / m) : ℂ) ^ 2) *
            ∑ k ∈ Finset.range m,
              c k * (Complex.exp (2 * Real.pi * Complex.I * (j + β) / m)) ^ (-(k : ℤ)) *
                Complex.exp (2 * Real.pi * Complex.I * (j * r : ℝ) / m) := by
          rw [hid', mul_assoc, Finset.sum_mul]
      _ = (∑ k ∈ Finset.range m,
            c k * Complex.exp (-2 * Real.pi * Complex.I * (β * k) / m) *
              Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * ((r : ℤ) - (k : ℤ)) / m)) *
            (s + 2 * (Real.sin (Real.pi * (j + β) / m) : ℂ) ^ 2) := by
          rw [mul_comm (s + _), Finset.sum_mul]
          conv_rhs => rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hexp :
              Complex.exp (2 * Real.pi * Complex.I * (j + β) / m) ^ (-(k : ℤ)) *
                Complex.exp (2 * Real.pi * Complex.I * (j * r : ℝ) / m) =
                Complex.exp (-2 * Real.pi * Complex.I * (β * k) / m) *
                  Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * ((r : ℤ) - (k : ℤ)) / m) := by
            rw [← Complex.exp_intCast_mul, ← Complex.exp_add, ← Complex.exp_add]
            congr 1
            push_cast
            ring
          calc
            c k * Complex.exp (2 * Real.pi * Complex.I * (j + β) / m) ^ (-(k : ℤ)) *
                  Complex.exp (2 * Real.pi * Complex.I * (j * r : ℝ) / m) *
                  (s + 2 * (Real.sin (Real.pi * (j + β) / m) : ℂ) ^ 2)
              = c k * (Complex.exp (2 * Real.pi * Complex.I * (j + β) / m) ^ (-(k : ℤ)) *
                  Complex.exp (2 * Real.pi * Complex.I * (j * r : ℝ) / m)) *
                  (s + 2 * (Real.sin (Real.pi * (j + β) / m) : ℂ) ^ 2) := by ring
            _ = c k * Complex.exp (-2 * Real.pi * Complex.I * (β * k) / m) *
                  Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * ((r : ℤ) - (k : ℤ)) / m) *
                  (s + 2 * (Real.sin (Real.pi * (j + β) / m) : ℂ) ^ 2) := by
                rw [hexp]; ring
  rw [eq_div_iff hTsub, mul_comm _ ((T ℂ m).eval (s + 1) - _), ← mul_assoc,
    mul_comm _ (1 / (m : ℂ)), mul_assoc, Finset.mul_sum]
  simp_rw [hj_eq]
  rw [Finset.sum_comm]
  have hinner : ∀ k ∈ Finset.range m,
      ∑ j ∈ Finset.range m,
        c k * Complex.exp (-2 * Real.pi * Complex.I * (β * k) / m) *
          Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * ((r : ℤ) - (k : ℤ)) / m) =
      if k = r then (m : ℂ) * (c r * Complex.exp (-2 * Real.pi * Complex.I * (β * r) / m))
      else 0 := by
    intro k hk
    have hkm : k < m := Finset.mem_range.mp hk
    rw [← Finset.mul_sum]
    have hsum := sum_exp_int_div_eq hm (d := (r : ℤ) - (k : ℤ)) (by omega) (by omega)
    rw [Int.cast_sub] at hsum
    rw [hsum]
    by_cases hkr : k = r
    · subst hkr
      simp [mul_comm]
    · have hne : (r : ℤ) - (k : ℤ) ≠ 0 := by omega
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne, ite_eq_right_iff.mpr fun h ↦ absurd h hkr,
        mul_zero]
  rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq_of_mem' _ _ _ (Finset.mem_range.mpr hr)]
  dsimp only [c]
  rw [one_div, inv_mul_cancel_left₀ hm0, mul_comm]

/-- Closed form for the twisted discrete-circle Chebyshev resolvent sum (`1 ≤ m`, `ℓ ≤ m`):
when `T_m(s + 1) ≠ cos(2πβ)`, averaging `exp(2πi j ℓ / m) / (s + 2 sin²(π(j + β)/m))` over
`0 ≤ j < m` equals
`exp(-2πi β ℓ / m) * (U_{m - ℓ - 1}(s + 1) + exp(2πiβ) * U_{ℓ - 1}(s + 1)) /
  (T_m(s + 1) - cos(2πβ))`. -/
theorem sum_twisted_circle_resolvent {m ℓ : ℕ} (hm : 1 ≤ m) (hℓ : ℓ ≤ m) {s : ℂ} {β : ℝ}
    (hT : (T ℂ m).eval (s + 1) ≠ (Real.cos (2 * Real.pi * β) : ℂ)) :
    (1 / (m : ℂ)) * ∑ j ∈ Finset.range m,
        Complex.exp (2 * Real.pi * Complex.I * (j * ℓ : ℝ) / m) /
          (s + 2 * (Real.sin (Real.pi * (j + β) / m) : ℂ) ^ 2) =
      Complex.exp (-2 * Real.pi * Complex.I * (β * ℓ) / m) *
        ((U ℂ ((m : ℤ) - ℓ - 1)).eval (s + 1) +
          Complex.exp (2 * Real.pi * Complex.I * β) * (U ℂ ((ℓ : ℤ) - 1)).eval (s + 1)) /
        ((T ℂ m).eval (s + 1) - (Real.cos (2 * Real.pi * β) : ℂ)) := by
  obtain hr | hEq := hℓ.lt_or_eq
  · exact sum_twisted_circle_resolvent_lt hm hr hT
  · subst hEq
    have hℓ0 : (ℓ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h0 := sum_twisted_circle_resolvent_lt hm hm hT
    have hlhs : ∑ j ∈ Finset.range ℓ,
        Complex.exp (2 * Real.pi * Complex.I * (j * ℓ : ℝ) / ℓ) /
          (s + 2 * (Real.sin (Real.pi * (j + β) / ℓ) : ℂ) ^ 2) =
      ∑ j ∈ Finset.range ℓ,
        Complex.exp (2 * Real.pi * Complex.I * (j * (0 : ℕ) : ℝ) / ℓ) /
          (s + 2 * (Real.sin (Real.pi * (j + β) / ℓ) : ℂ) ^ 2) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      congr 1
      push_cast
      rw [mul_zero, mul_zero, zero_div, Complex.exp_zero,
        show 2 * (Real.pi : ℂ) * Complex.I * (j * ℓ) / ℓ =
          (2 * Real.pi * Complex.I * j * ℓ) / ℓ by ring,
        mul_div_cancel_right₀ _ hℓ0,
        show 2 * (Real.pi : ℂ) * Complex.I * j = j * (2 * Real.pi * Complex.I) by ring,
        Complex.exp_nat_mul_two_pi_mul_I]
    rw [hlhs, h0]
    congr 1
    simp only [Nat.cast_zero, mul_zero, zero_div, Complex.exp_zero, one_mul, sub_zero, zero_sub,
      U_neg_one, eval_zero, add_zero, sub_self]
    rw [zero_add, show -2 * (Real.pi : ℂ) * Complex.I * (β * ℓ) / ℓ =
      (-2 * Real.pi * Complex.I * β * ℓ) / ℓ by ring,
      mul_div_cancel_right₀ _ hℓ0, ← mul_assoc, ← Complex.exp_add]
    have hexp0 : -2 * (Real.pi : ℂ) * Complex.I * β + 2 * Real.pi * Complex.I * β = 0 := by ring
    rw [hexp0, Complex.exp_zero, one_mul]

/-- Untwisted (`β = 0`) discrete-circle Chebyshev resolvent sum (`1 ≤ m`, `ℓ ≤ m`):
when `T_m(s + 1) ≠ 1`, averaging `exp(2πi j ℓ / m) / (s + 2 sin²(πj/m))` over `0 ≤ j < m` equals
`(U_{m - ℓ - 1}(s + 1) + U_{ℓ - 1}(s + 1)) / (T_m(s + 1) - 1)`. -/
theorem sum_circle_resolvent {m ℓ : ℕ} (hm : 1 ≤ m) (hℓ : ℓ ≤ m) {s : ℂ}
    (hT : (T ℂ m).eval (s + 1) ≠ 1) :
    (1 / (m : ℂ)) * ∑ j ∈ Finset.range m,
        Complex.exp (2 * Real.pi * Complex.I * (j * ℓ : ℝ) / m) /
          (s + 2 * (Real.sin (Real.pi * j / m) : ℂ) ^ 2) =
      ((U ℂ ((m : ℤ) - ℓ - 1)).eval (s + 1) + (U ℂ ((ℓ : ℤ) - 1)).eval (s + 1)) /
        ((T ℂ m).eval (s + 1) - 1) := by
  have hT0 : (T ℂ m).eval (s + 1) ≠ (Real.cos (2 * Real.pi * (0 : ℝ)) : ℂ) := by
    rw [mul_zero, Real.cos_zero, Complex.ofReal_one]
    exact hT
  have h := sum_twisted_circle_resolvent hm hℓ hT0
  have hexp0 : Complex.exp (2 * Real.pi * Complex.I * (0 : ℝ)) = 1 := by simp
  have hexp0' : Complex.exp (-2 * Real.pi * Complex.I * ((0 : ℝ) * ℓ) / m) = 1 := by simp
  have hcos0 : (Real.cos (2 * Real.pi * (0 : ℝ)) : ℂ) = 1 := by simp
  rw [hexp0, hexp0', hcos0, one_mul, one_mul] at h
  simpa using h

/-- Closed form for the discrete-circle hyperbolic cosine kernel sum (`1 ≤ m`, `ℓ ≤ m`, `lam ≠ 0`):
averaging `cos(2ℓjπ / m) / (cosh lam - cos(2jπ / m))` over `0 ≤ j < m` yields
`cosh(((m / 2 - ℓ) * lam)) / (sinh lam * sinh(m * lam / 2))`. -/
theorem sum_cos_div_cosh_sub_cos {m ℓ : ℕ} (hm : 1 ≤ m) (hℓ : ℓ ≤ m) {lam : ℝ}
    (hlam : lam ≠ 0) :
    (1 / (m : ℝ)) * ∑ j ∈ Finset.range m,
        Real.cos (2 * ℓ * j * Real.pi / m) /
          (Real.cosh lam - Real.cos (2 * j * Real.pi / m)) =
      Real.cosh (((m : ℝ) / 2 - ℓ) * lam) / (Real.sinh lam * Real.sinh (m * lam / 2)) := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmlam : (m : ℝ) * lam ≠ 0 := mul_ne_zero hm0 hlam
  have hTm : (T ℝ m).eval (Real.cosh lam) = Real.cosh (m * lam) := by simp
  have hcosh_gt : 1 < Real.cosh ((m : ℝ) * lam) := Real.one_lt_cosh.mpr hmlam
  have hT_ne : (T ℂ m).eval (((Real.cosh lam - 1 : ℝ) : ℂ) + 1) ≠ 1 := by
    rw [show ((Real.cosh lam - 1 : ℝ) : ℂ) + 1 = (Real.cosh lam : ℂ) by push_cast; ring,
      ← complex_ofReal_eval_T, hTm]
    exact_mod_cast hcosh_gt.ne'
  have hres := congrArg Complex.re (sum_circle_resolvent hm hℓ hT_ne)
  have hlhs : ((1 / (m : ℂ)) * ∑ j ∈ Finset.range m,
      Complex.exp (2 * Real.pi * Complex.I * (j * ℓ : ℝ) / m) /
        (((Real.cosh lam - 1 : ℝ) : ℂ) + 2 * (Real.sin (Real.pi * j / m) : ℂ) ^ 2)).re =
      (1 / (m : ℝ)) * ∑ j ∈ Finset.range m,
        Real.cos (2 * ℓ * j * Real.pi / m) /
          (Real.cosh lam - Real.cos (2 * j * Real.pi / m)) := by
    rw [show (1 / (m : ℂ)) = ((1 / (m : ℝ) : ℝ) : ℂ) by push_cast; rfl,
      Complex.re_ofReal_mul, Complex.re_sum]
    refine congrArg ((1 / (m : ℝ)) * ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
    have hden : ((Real.cosh lam - 1 : ℝ) : ℂ) + 2 * (Real.sin (Real.pi * j / m) : ℂ) ^ 2 =
        ((Real.cosh lam - Real.cos (2 * j * Real.pi / m) : ℝ) : ℂ) := by
      have hcos : Real.cos (2 * j * Real.pi / m) = 1 - 2 * Real.sin (Real.pi * j / m) ^ 2 := by
        rw [show 2 * (j : ℝ) * Real.pi / m = 2 * (Real.pi * j / m) by ring,
          cos_two_mul_eq_one_sub_two_mul_sin_sq]
      rw [hcos]
      push_cast
      ring
    have hnum : 2 * (Real.pi : ℂ) * Complex.I * (j * ℓ : ℝ) / m =
        ((2 * ℓ * j * Real.pi / m : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hden, hnum, Complex.div_ofReal_re, Complex.exp_ofReal_mul_I_re]
  have hrhs_re : (((U ℂ ((m : ℤ) - ℓ - 1)).eval (((Real.cosh lam - 1 : ℝ) : ℂ) + 1) +
        (U ℂ ((ℓ : ℤ) - 1)).eval (((Real.cosh lam - 1 : ℝ) : ℂ) + 1)) /
        ((T ℂ m).eval (((Real.cosh lam - 1 : ℝ) : ℂ) + 1) - 1)).re =
      ((U ℝ ((m : ℤ) - ℓ - 1)).eval (Real.cosh lam) +
        (U ℝ ((ℓ : ℤ) - 1)).eval (Real.cosh lam)) / (Real.cosh ((m : ℝ) * lam) - 1) := by
    rw [show ((Real.cosh lam - 1 : ℝ) : ℂ) + 1 = (Real.cosh lam : ℂ) by push_cast; ring,
      ← complex_ofReal_eval_U, ← complex_ofReal_eval_U, ← complex_ofReal_eval_T, hTm]
    norm_cast
  rw [hlhs, hrhs_re] at hres
  rw [hres]
  have hsinh_lam : Real.sinh lam ≠ 0 := Real.sinh_ne_zero.mpr hlam
  have hsinh_half : Real.sinh ((m : ℝ) * lam / 2) ≠ 0 :=
    Real.sinh_ne_zero.mpr (div_ne_zero hmlam two_ne_zero)
  have hU1 := U_real_cosh lam ((m : ℤ) - ℓ - 1)
  have hU2 := U_real_cosh lam ((ℓ : ℤ) - 1)
  have h1c : ((↑((m : ℤ) - ℓ - 1) : ℝ) + 1) = (m : ℝ) - ℓ := by push_cast; ring
  have h2c : ((↑((ℓ : ℤ) - 1) : ℝ) + 1) = (ℓ : ℝ) := by push_cast; ring
  rw [h1c] at hU1
  rw [h2c] at hU2
  set a : ℝ := (m : ℝ) * lam / 2
  set b : ℝ := ((m : ℝ) / 2 - ℓ) * lam
  have hnum_id : Real.sinh (((m : ℝ) - ℓ) * lam) + Real.sinh (ℓ * lam) =
      2 * Real.sinh a * Real.cosh b := by
    rw [show ((m : ℝ) - ℓ) * lam = a + b by dsimp [a, b]; ring,
      show (ℓ : ℝ) * lam = a - b by dsimp [a, b]; ring,
      Real.sinh_add, Real.sinh_sub]
    ring
  have hden_id : Real.cosh ((m : ℝ) * lam) - 1 = 2 * Real.sinh a ^ 2 := by
    have hsq := Real.cosh_sq_sub_sinh_sq a
    rw [show (m : ℝ) * lam = a + a by dsimp [a]; ring, Real.cosh_add]
    linear_combination hsq
  have hden_ne : Real.cosh ((m : ℝ) * lam) - 1 ≠ 0 := sub_ne_zero.mpr hcosh_gt.ne'
  rw [div_eq_div_iff hden_ne (mul_ne_zero hsinh_lam hsinh_half)]
  calc
    ((U ℝ ((m : ℤ) - ℓ - 1)).eval (Real.cosh lam) +
        (U ℝ ((ℓ : ℤ) - 1)).eval (Real.cosh lam)) * (Real.sinh lam * Real.sinh a)
      = ((U ℝ ((m : ℤ) - ℓ - 1)).eval (Real.cosh lam) * Real.sinh lam +
          (U ℝ ((ℓ : ℤ) - 1)).eval (Real.cosh lam) * Real.sinh lam) * Real.sinh a := by ring
    _ = (2 * Real.sinh a * Real.cosh b) * Real.sinh a := by rw [hU1, hU2, hnum_id]
    _ = Real.cosh b * (2 * Real.sinh a ^ 2) := by ring
    _ = Real.cosh b * (Real.cosh ((m : ℝ) * lam) - 1) := by rw [hden_id]

end CircleResolvent

end Polynomial.Chebyshev
