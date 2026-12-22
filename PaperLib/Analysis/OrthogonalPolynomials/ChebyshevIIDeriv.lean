module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.RingTheory.Polynomial.Chebyshev

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic

/-!
# First-Order Differential Recurrence and Trigonometric Evaluation for Chebyshev `U`

This module extends Mathlib's `Polynomial.Chebyshev.U` with the first-order differential
recurrence over an arbitrary commutative ring `R : Type*` and its trigonometric derivative formula
at `cos α`.

## Main declarations

* `Polynomial.Chebyshev.two_mul_one_sub_X_sq_mul_derivative_U`: differential recurrence
  `2 * (1 - X^2) * (U R n).derivative = (n + 2) * U R (n - 1) - n * U R (n + 1)` over any
  commutative ring `R : Type*`.
* `Polynomial.Chebyshev.derivative_U_natCast_eval_cos`: trigonometric evaluation of
  `(U ℝ m).derivative.eval (Real.cos α)` when `Real.sin α ≠ 0`.

## References

* Dmitriy Dmitrishin, Daniel Gray, Alexander Stokolos, Iryna Tarasenko, *An extremal problem for
  odd univalent polynomials*, arXiv:2208.02054 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace Polynomial.Chebyshev

open Polynomial

/-- Differential recurrence for Chebyshev polynomials of the second kind:
`2 * (1 - X^2) * (U_n)' = (n + 2) * U_{n-1} - n * U_{n+1}`. -/
theorem two_mul_one_sub_X_sq_mul_derivative_U (R : Type*) [CommRing R] (n : ℤ) :
    2 * (1 - X ^ 2) * (U R n).derivative =
      (n + 2 : R[X]) * U R (n - 1) - (n : R[X]) * U R (n + 1) := by
  have h1 := add_one_mul_T_eq_poly_in_U (R := R) n
  have h2 := two_mul_T_eq_U_sub_U R (n - 1)
  have h3 := U_add_one R n
  have hsub : n - 1 + 2 = n + 1 := by ring
  rw [hsub] at h2
  linear_combination (norm := (push_cast; ring))
    2 * h1 - ((n : R[X]) + 1) * h2 - h3

/-- Trigonometric evaluation of the derivative `(U ℝ m).derivative` at `cos α` when `sin α ≠ 0`. -/
theorem derivative_U_natCast_eval_cos {α : ℝ} (hα : Real.sin α ≠ 0) (m : ℕ) :
    (U ℝ (m : ℤ)).derivative.eval (Real.cos α) =
      (((m : ℝ) + 2) * Real.sin ((m : ℝ) * α) -
        (m : ℝ) * Real.sin (((m : ℝ) + 2) * α)) / (2 * Real.sin α ^ 3) := by
  have hrec := congrArg (fun P : ℝ[X] ↦ P.eval (Real.cos α) * Real.sin α)
    (two_mul_one_sub_X_sq_mul_derivative_U ℝ (m : ℤ))
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_pow,
    Polynomial.eval_ofNat, Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_natCast,
    Int.cast_natCast] at hrec
  have h1 : 1 - Real.cos α ^ 2 = Real.sin α ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq α]
  have hu_prev := U_real_cos α ((m : ℤ) - 1)
  have hu_next := U_real_cos α ((m : ℤ) + 1)
  have hprev_arg : (((m : ℤ) - 1 : ℤ) + 1 : ℝ) * α = (m : ℝ) * α := by push_cast; ring
  have hnext_arg : (((m : ℤ) + 1 : ℤ) + 1 : ℝ) * α = ((m : ℝ) + 2) * α := by push_cast; ring
  rw [hprev_arg] at hu_prev
  rw [hnext_arg] at hu_next
  have hlhs :
      2 * (1 - Real.cos α ^ 2) *
        (U ℝ (m : ℤ)).derivative.eval (Real.cos α) * Real.sin α =
      (U ℝ (m : ℤ)).derivative.eval (Real.cos α) *
        (2 * Real.sin α ^ 3) := by
    rw [h1]
    ring
  have hrhs :
      (((m : ℝ) + 2) * (U ℝ ((m : ℤ) - 1)).eval (Real.cos α) -
        (m : ℝ) * (U ℝ ((m : ℤ) + 1)).eval (Real.cos α)) * Real.sin α =
      ((m : ℝ) + 2) * Real.sin ((m : ℝ) * α) - (m : ℝ) * Real.sin (((m : ℝ) + 2) * α) := by
    calc
      (((m : ℝ) + 2) * (U ℝ ((m : ℤ) - 1)).eval (Real.cos α) -
          (m : ℝ) * (U ℝ ((m : ℤ) + 1)).eval (Real.cos α)) * Real.sin α
        = ((m : ℝ) + 2) * ((U ℝ ((m : ℤ) - 1)).eval (Real.cos α) * Real.sin α) -
          (m : ℝ) * ((U ℝ ((m : ℤ) + 1)).eval (Real.cos α) * Real.sin α) := by ring
      _ = ((m : ℝ) + 2) * Real.sin ((m : ℝ) * α) - (m : ℝ) * Real.sin (((m : ℝ) + 2) * α) := by
        rw [hu_prev, hu_next]
  rw [hlhs, hrhs] at hrec
  have hden : 2 * Real.sin α ^ 3 ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero 3 hα)
  exact (eq_div_iff hden).mpr hrec

end Polynomial.Chebyshev
