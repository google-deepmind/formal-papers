module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.RingTheory.Polynomial.Chebyshev

import PaperLib.Analysis.OrthogonalPolynomials.ChebyshevBasis
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import TauCeti.Analysis.Calculus.Deriv.Polynomial

/-!
# Iterated Derivatives, Endpoint Evaluations, and Real Expansions of Chebyshev Polynomials

This module extends Mathlib's `Polynomial.Chebyshev.T`, TauCeti's `Polynomial.iteratedDeriv`, and
`PaperLib.Analysis.OrthogonalPolynomials.ChebyshevBasis` with algebraic and real-analytic
derivative theory for Chebyshev polynomials of the first kind:

1. **General polynomial derivative bridges**: left-multiplication by `X` under iterated formal
   derivatives (`Polynomial.iterate_derivative_X_mul`), reflection parity under `X ↦ -X`
   (`Polynomial.iterate_derivative_comp_neg_X`, `Polynomial.eval_iterate_derivative_comp_neg_X`),
   and smooth/iterated-derivative bridges (`Polynomial.contDiff_eval`,
   `Polynomial.iteratedDeriv_eval`).
2. **Formal iterated-derivative recurrences and parity for `T_k`**: base vanishing at degrees `0`
   and `1`, three-term iterated-derivative recurrences (`iterate_derivative_T_add_two`,
   `iterate_derivative_T_add_one`), reflection parity over arbitrary commutative rings
   (`T_comp_neg_X`, `iterate_derivative_T_comp_neg_X`, `iterate_derivative_T_eval_neg`,
   `iterate_derivative_T_eval_neg_one`), and closed-form first and second endpoint derivative
   evaluations at `±1` (`derivative_T_eval_neg_one`,
   `three_mul_iterate_derivative_two_T_eval_one`, `iterate_derivative_two_T_eval_one_real`,
   `iterate_derivative_two_T_eval_neg_one_real`).
3. **Real analytic Chebyshev functions**: smoothness (`contDiff_eval_T`), real iterated-derivative
   recurrences (`iteratedDeriv_eval_T_add_two`, `iteratedDeriv_eval_T_add_one`), real endpoint
   derivatives (`deriv_eval_T_one`, `deriv_eval_T_neg_one`, `iteratedDeriv_two_eval_T_one`,
   `iteratedDeriv_two_eval_T_neg_one`), and low-degree (`k ≤ 1`) boundary-basis vanishing lemmas
   for initial-value and two-point Dirichlet boundary-value interpolation operators.
4. **Finite Chebyshev expansions and linear independence**: `chebyshevSeries`, its smoothness,
   termwise derivatives, endpoint evaluations at `±1`, linear independence of real Chebyshev
   functions (`linearIndependent_eval_T_fin`, `linearIndependent_eval_T`), coefficient uniqueness
   (`chebyshevSeries_eq_zero_iff`, `chebyshevSeries_eq_iff`), and concrete non-vacuity and
   sharpness witnesses.

## Main declarations

* General polynomial derivative bridges: `Polynomial.iterate_derivative_X_mul`,
  `Polynomial.iterate_derivative_comp_neg_X`, `Polynomial.eval_iterate_derivative_comp_neg_X`,
  `Polynomial.contDiff_eval`, `Polynomial.iteratedDeriv_eval`.
* Formal Chebyshev iterated derivatives and endpoint formulas:
  `Polynomial.Chebyshev.iterate_derivative_T_zero`, `Polynomial.Chebyshev.derivative_T_one`,
  `Polynomial.Chebyshev.iterate_derivative_T_one`,
  `Polynomial.Chebyshev.iterate_derivative_T_add_two`,
  `Polynomial.Chebyshev.iterate_derivative_T_add_one`, `Polynomial.Chebyshev.T_comp_neg_X`,
  `Polynomial.Chebyshev.T_eval_neg_one_nat`,
  `Polynomial.Chebyshev.iterate_derivative_T_comp_neg_X`,
  `Polynomial.Chebyshev.iterate_derivative_T_eval_neg`,
  `Polynomial.Chebyshev.iterate_derivative_T_eval_neg_one`,
  `Polynomial.Chebyshev.derivative_T_eval_neg_one`,
  `Polynomial.Chebyshev.three_mul_iterate_derivative_two_T_eval_one`,
  `Polynomial.Chebyshev.iterate_derivative_two_T_eval_one_real`,
  `Polynomial.Chebyshev.iterate_derivative_two_T_eval_neg_one_real`.
* Real analytic Chebyshev functions and low-degree boundary vanishing:
  `Polynomial.Chebyshev.contDiff_eval_T`, `Polynomial.Chebyshev.differentiable_eval_T`,
  `Polynomial.Chebyshev.iteratedDeriv_eval_T_zero`,
  `Polynomial.Chebyshev.iteratedDeriv_eval_T_one`,
  `Polynomial.Chebyshev.iteratedDeriv_eval_T_add_two`,
  `Polynomial.Chebyshev.iteratedDeriv_eval_T_add_one`,
  `Polynomial.Chebyshev.iteratedDeriv_eval_T_neg`,
  `Polynomial.Chebyshev.iteratedDeriv_eval_T_neg_one`,
  `Polynomial.Chebyshev.deriv_eval_T_one`, `Polynomial.Chebyshev.deriv_eval_T_neg_one`,
  `Polynomial.Chebyshev.iteratedDeriv_two_eval_T_one`,
  `Polynomial.Chebyshev.iteratedDeriv_two_eval_T_neg_one`,
  `Polynomial.Chebyshev.iteratedDeriv_two_eval_T_eq_zero_of_le_one`,
  `Polynomial.Chebyshev.deriv_eval_T_sub_deriv_neg_one_eq_zero_of_le_one`,
  `Polynomial.Chebyshev.eval_T_sub_ivp_interp_eq_zero_of_le_one`,
  `Polynomial.Chebyshev.eval_T_sub_dirichlet_interp_eq_zero_of_le_one`,
  `Polynomial.Chebyshev.deriv_eval_T_sub_dirichlet_slope_eq_zero_of_le_one`.
* Finite Chebyshev expansions and linear independence: `Polynomial.Chebyshev.chebyshevSeries`,
  `Polynomial.Chebyshev.chebyshevSeries_def`, `Polynomial.Chebyshev.chebyshevSeries_eq_eval`,
  `Polynomial.Chebyshev.contDiff_chebyshevSeries`,
  `Polynomial.Chebyshev.iteratedDeriv_chebyshevSeries`,
  `Polynomial.Chebyshev.deriv_chebyshevSeries`,
  `Polynomial.Chebyshev.iteratedDeriv_two_chebyshevSeries`,
  `Polynomial.Chebyshev.chebyshevSeries_eval_one`,
  `Polynomial.Chebyshev.chebyshevSeries_eval_neg_one`,
  `Polynomial.Chebyshev.deriv_chebyshevSeries_eval_one`,
  `Polynomial.Chebyshev.deriv_chebyshevSeries_eval_neg_one`,
  `Polynomial.Chebyshev.iteratedDeriv_two_chebyshevSeries_eval_one`,
  `Polynomial.Chebyshev.iteratedDeriv_two_chebyshevSeries_eval_neg_one`,
  `Polynomial.Chebyshev.linearIndependent_eval_T_fin`,
  `Polynomial.Chebyshev.linearIndependent_eval_T`,
  `Polynomial.Chebyshev.chebyshevSeries_eq_zero_iff`,
  `Polynomial.Chebyshev.chebyshevSeries_eq_iff`.
-/

@[expose] public section

open scoped Polynomial

/-! ### Section 1: General Polynomial Derivative Bridges -/

namespace Polynomial

section AlgebraicBridges

/-- Iterated formal derivative of `X * p` over any commutative semiring `R`:
`derivative^[d + 1] (X * p) = X * derivative^[d + 1] p + (d + 1) * derivative^[d] p`. -/
theorem iterate_derivative_X_mul {R : Type*} [CommSemiring R] (p : R[X]) (d : ℕ) :
    derivative^[d + 1] (X * p) =
      X * derivative^[d + 1] p + (d + 1 : R[X]) * derivative^[d] p := by
  rw [mul_comm X p, iterate_derivative_mul_X, mul_comm _ X]
  simp [nsmul_eq_mul]

/-- Iterated formal derivative of a reflected polynomial `p(-X)` over any commutative ring `R`:
`derivative^[d] (p.comp (-X)) = C ((-1)^d) * (derivative^[d] p).comp (-X)`. -/
theorem iterate_derivative_comp_neg_X {R : Type*} [CommRing R] (p : R[X]) (d : ℕ) :
    derivative^[d] (p.comp (-X)) = C ((-1 : R) ^ d) * (derivative^[d] p).comp (-X) := by
  induction d generalizing p with
  | zero => simp
  | succ d ih =>
    have h1 : derivative (p.comp (-X)) = -(derivative p).comp (-X) := by
      rw [derivative_comp, derivative_neg, derivative_X]
      ring
    rw [Function.iterate_succ_apply, h1, iterate_derivative_neg, ih (derivative p),
      Function.iterate_succ_apply, pow_succ', C_mul, C_neg, C_1]
    ring

/-- Pointwise evaluation of the `d`-th formal derivative of `p(-X)` over any commutative ring `R`:
`(derivative^[d] (p.comp (-X))).eval x = (-1)^d * (derivative^[d] p).eval (-x)`. -/
theorem eval_iterate_derivative_comp_neg_X {R : Type*} [CommRing R] (p : R[X]) (d : ℕ) (x : R) :
    (derivative^[d] (p.comp (-X))).eval x = (-1 : R) ^ d * (derivative^[d] p).eval (-x) := by
  rw [iterate_derivative_comp_neg_X, eval_mul, eval_C, eval_comp, eval_neg, eval_X]

end AlgebraicBridges

section AnalyticBridges

/-- Every polynomial evaluation map `x ↦ p.eval x` over a nontrivially normed field `𝕜` is
`C^n` for every smoothness order `n : WithTop ℕ∞`. -/
@[fun_prop]
theorem contDiff_eval {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    (p : 𝕜[X]) (n : WithTop ℕ∞) :
    ContDiff 𝕜 n (fun x : 𝕜 ↦ p.eval x) := by
  simpa using p.contDiff_aeval (𝕜 := 𝕜) n

/-- Pointwise bridge between the `d`-th analytic iterated derivative and the `d`-th formal
polynomial derivative over any nontrivially normed field `𝕜`. -/
theorem iteratedDeriv_eval {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    (p : 𝕜[X]) (d : ℕ) (x : 𝕜) :
    iteratedDeriv d (fun y : 𝕜 ↦ p.eval y) x = (derivative^[d] p).eval x :=
  congrFun (p.iteratedDeriv d) x

end AnalyticBridges

end Polynomial

/-! ### Section 2: Formal Iterated-Derivative Recurrences and Parity for `T_k` -/

namespace Polynomial.Chebyshev

open Polynomial

section FormalDerivatives

variable {R : Type*} [CommRing R]

/-- Every positive-order formal derivative of `T_0 = 1` vanishes. -/
theorem iterate_derivative_T_zero (d : ℕ) (hd : 1 ≤ d) :
    derivative^[d] (T R 0) = 0 := by
  rw [T_zero, iterate_derivative_one (by omega)]

/-- The first formal derivative of `T_1 = X` equals `1`. -/
theorem derivative_T_one : derivative (T R 1) = 1 := by
  simp

/-- Every formal derivative of `T_1 = X` of order `d ≥ 2` vanishes. -/
theorem iterate_derivative_T_one (d : ℕ) (hd : 2 ≤ d) :
    derivative^[d] (T R 1) = 0 := by
  rw [T_one, iterate_derivative_X (by omega)]

/-- Three-term formal iterated-derivative recurrence for Chebyshev polynomials of the first kind
over any commutative ring `R`:
`T_{k + 2}^{(d + 1)} = 2 X T_{k + 1}^{(d + 1)} + 2 (d + 1) T_{k + 1}^{(d)} - T_k^{(d + 1)}`. -/
theorem iterate_derivative_T_add_two (k : ℤ) (d : ℕ) :
    derivative^[d + 1] (T R (k + 2)) =
      2 * X * derivative^[d + 1] (T R (k + 1)) +
        2 * (d + 1 : R[X]) * derivative^[d] (T R (k + 1)) -
        derivative^[d + 1] (T R k) := by
  have hrec : T R (k + 2) = ((2 : ℕ) : R[X]) * (X * T R (k + 1)) - T R k := by
    rw [T_add_two]
    push_cast
    ring
  rw [hrec, iterate_derivative_sub, iterate_derivative_natCast_mul, iterate_derivative_X_mul]
  push_cast
  ring

/-- Shifted three-term formal iterated-derivative recurrence for `T_{k + 1}` in terms of `T_k` and
`T_{k - 1}` over any commutative ring `R`. -/
theorem iterate_derivative_T_add_one (k : ℤ) (d : ℕ) :
    derivative^[d + 1] (T R (k + 1)) =
      2 * X * derivative^[d + 1] (T R k) +
        2 * (d + 1 : R[X]) * derivative^[d] (T R k) -
        derivative^[d + 1] (T R (k - 1)) := by
  have h := iterate_derivative_T_add_two (R := R) (k - 1) d
  rwa [show k - 1 + 2 = k + 1 by ring, show k - 1 + 1 = k by ring] at h

/-- Reflection symmetry of `T_k` as a formal polynomial identity over any commutative ring `R`:
`(T R k).comp (-X) = Polynomial.C ((-1)^k) * T R k`. -/
theorem T_comp_neg_X (k : ℕ) :
    (T R k).comp (-X) = Polynomial.C ((-1 : R) ^ k) * T R k := by
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more k ih1 ih2 =>
    have hstep : T R (k + 2 : ℕ) = 2 * X * T R (k + 1 : ℕ) - T R (k : ℕ) := by
      have h := T_add_two R (k : ℕ)
      norm_cast at h ⊢
    rw [hstep, sub_comp, mul_comp, mul_comp, ofNat_comp, X_comp, ih1, ih2]
    simp only [pow_succ, map_mul, map_neg, map_one]
    ring

/-- Evaluation of `T_k` at `-1` for natural indices `k : ℕ`: `(T R k).eval (-1) = (-1)^k`. -/
theorem T_eval_neg_one_nat (k : ℕ) : (T R k).eval (-1) = (-1 : R) ^ k := by
  have h := congrArg (eval 1) (T_comp_neg_X (R := R) k)
  simp only [eval_comp, eval_neg, eval_X, eval_mul, eval_C, T_eval_one, mul_one] at h
  exact h

/-- Formal reflection parity of the `d`-th derivative of `T_k` over any commutative ring `R`:
`(derivative^[d] (T R k)).comp (-X) = Polynomial.C ((-1)^(k + d)) * derivative^[d] (T R k)`. -/
theorem iterate_derivative_T_comp_neg_X (k d : ℕ) :
    (derivative^[d] (T R k)).comp (-X) =
      Polynomial.C ((-1 : R) ^ (k + d)) * derivative^[d] (T R k) := by
  have h := congrArg (derivative^[d]) (T_comp_neg_X (R := R) k)
  rw [iterate_derivative_comp_neg_X, iterate_derivative_C_mul] at h
  have hmul := congrArg (Polynomial.C ((-1 : R) ^ d) * ·) h
  rw [← mul_assoc, ← map_mul, ← mul_pow, show (-1 : R) * -1 = 1 by ring, one_pow, map_one,
    one_mul, ← mul_assoc, ← map_mul, ← pow_add, add_comm d k] at hmul
  exact hmul

/-- Pointwise reflection parity of the `d`-th formal derivative of `T_k` over any commutative
ring `R`: `(derivative^[d] (T R k)).eval (-x) = (-1)^(k + d) * (derivative^[d] (T R k)).eval x`. -/
theorem iterate_derivative_T_eval_neg (k d : ℕ) (x : R) :
    (derivative^[d] (T R k)).eval (-x) =
      (-1 : R) ^ (k + d) * (derivative^[d] (T R k)).eval x := by
  have h := congrArg (eval x) (iterate_derivative_T_comp_neg_X (R := R) k d)
  simpa [eval_comp] using h

/-- Left-endpoint reflection formula for the `d`-th formal derivative of `T_k`:
`T_k^{(d)}(-1) = (-1)^(k + d) * T_k^{(d)}(1)`. -/
theorem iterate_derivative_T_eval_neg_one (k d : ℕ) :
    (derivative^[d] (T R k)).eval (-1) =
      (-1 : R) ^ (k + d) * (derivative^[d] (T R k)).eval 1 :=
  iterate_derivative_T_eval_neg k d 1

/-- First formal derivative of `T_k` at `-1` over any commutative ring `R`:
`T_k'(-1) = (-1)^(k + 1) * k^2`. -/
theorem derivative_T_eval_neg_one (k : ℕ) :
    (derivative (T R k)).eval (-1) = (-1 : R) ^ (k + 1) * (k : R) ^ 2 := by
  have h := iterate_derivative_T_eval_neg_one (R := R) k 1
  simp only [Function.iterate_one, derivative_T_eval_one, Int.cast_natCast] at h
  exact h

/-- Denominator-free second formal derivative of `T_k` at `1` over any commutative ring `R`:
`3 * T_k''(1) = k^2 * (k^2 - 1)`. -/
theorem three_mul_iterate_derivative_two_T_eval_one (k : ℕ) :
    3 * (derivative^[2] (T R k)).eval 1 = (k : R) ^ 2 * ((k : R) ^ 2 - 1) := by
  have h := iterate_derivative_T_eval_one (R := R) (k : ℤ) 2
  simp only [Finset.prod_range_succ, Finset.range_zero, Finset.prod_empty, one_mul,
    Nat.cast_zero, Nat.cast_one] at h
  push_cast at h
  linear_combination h

/-- Second formal derivative of `T_k` at `1` over `ℝ`: `T_k''(1) = k^2 * (k^2 - 1) / 3`. -/
theorem iterate_derivative_two_T_eval_one_real (k : ℕ) :
    (derivative^[2] (T ℝ k)).eval 1 = (k : ℝ) ^ 2 * ((k : ℝ) ^ 2 - 1) / 3 := by
  linarith [three_mul_iterate_derivative_two_T_eval_one (R := ℝ) k]

/-- Second formal derivative of `T_k` at `-1` over `ℝ`:
`T_k''(-1) = (-1)^k * (k^2 * (k^2 - 1) / 3)`. -/
theorem iterate_derivative_two_T_eval_neg_one_real (k : ℕ) :
    (derivative^[2] (T ℝ k)).eval (-1) =
      (-1 : ℝ) ^ k * ((k : ℝ) ^ 2 * ((k : ℝ) ^ 2 - 1) / 3) := by
  rw [iterate_derivative_T_eval_neg_one, iterate_derivative_two_T_eval_one_real, pow_add]
  norm_num

end FormalDerivatives

/-! ### Section 3: Real Analytic Chebyshev Functions & Iterated Derivatives -/

section RealAnalytic

/-- Every real Chebyshev polynomial function `x ↦ (T ℝ k).eval x` is `C^n` for every order
`n : WithTop ℕ∞`. -/
@[fun_prop]
theorem contDiff_eval_T (k : ℤ) (n : WithTop ℕ∞) :
    ContDiff ℝ n (fun x : ℝ ↦ (T ℝ k).eval x) :=
  (T ℝ k).contDiff_eval n

/-- Every real Chebyshev polynomial function `x ↦ (T ℝ k).eval x` is differentiable on `ℝ`. -/
@[fun_prop]
theorem differentiable_eval_T (k : ℤ) :
    Differentiable ℝ (fun x : ℝ ↦ (T ℝ k).eval x) :=
  (T ℝ k).differentiable

/-- Every positive-order analytic derivative of `x ↦ (T ℝ 0).eval x` vanishes. -/
theorem iteratedDeriv_eval_T_zero (d : ℕ) (hd : 1 ≤ d) (x : ℝ) :
    iteratedDeriv d (fun y : ℝ ↦ (T ℝ 0).eval y) x = 0 := by
  rw [iteratedDeriv_eval, iterate_derivative_T_zero d hd, eval_zero]

/-- Every analytic derivative of order `d ≥ 2` of `x ↦ (T ℝ 1).eval x` vanishes. -/
theorem iteratedDeriv_eval_T_one (d : ℕ) (hd : 2 ≤ d) (x : ℝ) :
    iteratedDeriv d (fun y : ℝ ↦ (T ℝ 1).eval y) x = 0 := by
  rw [iteratedDeriv_eval, iterate_derivative_T_one d hd, eval_zero]

/-- Real analytic three-term recurrence for the `(d + 1)`-st derivative of `T_{k + 2}`:
`T_{k + 2}^{(d + 1)}(x) = 2 x T_{k + 1}^{(d + 1)}(x) + 2(d + 1) T_{k + 1}^{(d)}(x) -
T_k^{(d + 1)}(x)`. -/
theorem iteratedDeriv_eval_T_add_two (k : ℤ) (d : ℕ) (x : ℝ) :
    iteratedDeriv (d + 1) (fun y : ℝ ↦ (T ℝ (k + 2)).eval y) x =
      2 * x * iteratedDeriv (d + 1) (fun y : ℝ ↦ (T ℝ (k + 1)).eval y) x +
        2 * ((d : ℝ) + 1) * iteratedDeriv d (fun y : ℝ ↦ (T ℝ (k + 1)).eval y) x -
        iteratedDeriv (d + 1) (fun y : ℝ ↦ (T ℝ k).eval y) x := by
  simp only [iteratedDeriv_eval]
  have h := congrArg (eval x) (iterate_derivative_T_add_two (R := ℝ) k d)
  simpa [eval_sub, eval_add, eval_mul, eval_X, eval_ofNat, eval_natCast] using h

/-- Shifted real analytic three-term recurrence for the `(d + 1)`-st derivative of `T_{k + 1}` in
terms of `T_k` and `T_{k - 1}`. -/
theorem iteratedDeriv_eval_T_add_one (k : ℤ) (d : ℕ) (x : ℝ) :
    iteratedDeriv (d + 1) (fun y : ℝ ↦ (T ℝ (k + 1)).eval y) x =
      2 * x * iteratedDeriv (d + 1) (fun y : ℝ ↦ (T ℝ k).eval y) x +
        2 * ((d : ℝ) + 1) * iteratedDeriv d (fun y : ℝ ↦ (T ℝ k).eval y) x -
        iteratedDeriv (d + 1) (fun y : ℝ ↦ (T ℝ (k - 1)).eval y) x := by
  have h := iteratedDeriv_eval_T_add_two (k - 1) d x
  rwa [show k - 1 + 2 = k + 1 by ring, show k - 1 + 1 = k by ring] at h

/-- Reflection parity for the `d`-th real analytic derivative of `T_k`:
`T_k^{(d)}(-x) = (-1)^(k + d) * T_k^{(d)}(x)`. -/
theorem iteratedDeriv_eval_T_neg (k d : ℕ) (x : ℝ) :
    iteratedDeriv d (fun y : ℝ ↦ (T ℝ k).eval y) (-x) =
      (-1 : ℝ) ^ (k + d) * iteratedDeriv d (fun y : ℝ ↦ (T ℝ k).eval y) x := by
  simp only [iteratedDeriv_eval]
  exact iterate_derivative_T_eval_neg k d x

/-- Left-endpoint reflection parity for the `d`-th real analytic derivative of `T_k`:
`T_k^{(d)}(-1) = (-1)^(k + d) * T_k^{(d)}(1)`. -/
theorem iteratedDeriv_eval_T_neg_one (k d : ℕ) :
    iteratedDeriv d (fun y : ℝ ↦ (T ℝ k).eval y) (-1) =
      (-1 : ℝ) ^ (k + d) * iteratedDeriv d (fun y : ℝ ↦ (T ℝ k).eval y) 1 :=
  iteratedDeriv_eval_T_neg k d 1

/-- Right-endpoint first analytic derivative of `T_k`: `T_k'(1) = k^2`. -/
theorem deriv_eval_T_one (k : ℕ) :
    deriv (fun x : ℝ ↦ (T ℝ k).eval x) 1 = (k : ℝ) ^ 2 := by
  rw [(T ℝ k).deriv, derivative_T_eval_one, Int.cast_natCast]

/-- Left-endpoint first analytic derivative of `T_k`: `T_k'(-1) = (-1)^(k + 1) * k^2`. -/
theorem deriv_eval_T_neg_one (k : ℕ) :
    deriv (fun x : ℝ ↦ (T ℝ k).eval x) (-1) = (-1 : ℝ) ^ (k + 1) * (k : ℝ) ^ 2 := by
  rw [(T ℝ k).deriv, derivative_T_eval_neg_one]

/-- Right-endpoint second analytic derivative of `T_k`: `T_k''(1) = k^2 * (k^2 - 1) / 3`. -/
theorem iteratedDeriv_two_eval_T_one (k : ℕ) :
    iteratedDeriv 2 (fun x : ℝ ↦ (T ℝ k).eval x) 1 =
      (k : ℝ) ^ 2 * ((k : ℝ) ^ 2 - 1) / 3 := by
  rw [iteratedDeriv_eval, iterate_derivative_two_T_eval_one_real]

/-- Left-endpoint second analytic derivative of `T_k`:
`T_k''(-1) = (-1)^k * (k^2 * (k^2 - 1) / 3)`. -/
theorem iteratedDeriv_two_eval_T_neg_one (k : ℕ) :
    iteratedDeriv 2 (fun x : ℝ ↦ (T ℝ k).eval x) (-1) =
      (-1 : ℝ) ^ k * ((k : ℝ) ^ 2 * ((k : ℝ) ^ 2 - 1) / 3) := by
  rw [iteratedDeriv_eval, iterate_derivative_two_T_eval_neg_one_real]

/-- For `k ≤ 1`, the second analytic derivative of `T_k` vanishes identically on `ℝ`. -/
theorem iteratedDeriv_two_eval_T_eq_zero_of_le_one {k : ℕ} (hk : k ≤ 1) (x : ℝ) :
    iteratedDeriv 2 (fun y : ℝ ↦ (T ℝ k).eval y) x = 0 := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with rfl | rfl
  · exact iteratedDeriv_eval_T_zero 2 (by omega) x
  · exact iteratedDeriv_eval_T_one 2 (by omega) x

/-- For `k ≤ 1`, the first-derivative IVP residual `T_k'(x) - T_k'(-1)` vanishes identically. -/
theorem deriv_eval_T_sub_deriv_neg_one_eq_zero_of_le_one {k : ℕ} (hk : k ≤ 1) (x : ℝ) :
    deriv (fun y : ℝ ↦ (T ℝ k).eval y) x -
        deriv (fun y : ℝ ↦ (T ℝ k).eval y) (-1) = 0 := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with rfl | rfl <;> simp

/-- For `k ≤ 1`, the position-velocity IVP residual
`T_k(x) - T_k(-1) - (x + 1) * T_k'(-1)` vanishes identically on `ℝ`. -/
theorem eval_T_sub_ivp_interp_eq_zero_of_le_one {k : ℕ} (hk : k ≤ 1) (x : ℝ) :
    (T ℝ k).eval x - (T ℝ k).eval (-1) -
        (x + 1) * deriv (fun y : ℝ ↦ (T ℝ k).eval y) (-1) = 0 := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with rfl | rfl <;> simp

/-- For `k ≤ 1`, the first derivative of the position-velocity IVP residual vanishes identically
on `ℝ`. -/
theorem deriv_eval_T_sub_ivp_interp_eq_zero_of_le_one {k : ℕ} (hk : k ≤ 1) (x : ℝ) :
    deriv (fun y : ℝ ↦
      (T ℝ k).eval y - (T ℝ k).eval (-1) -
        (y + 1) * deriv (fun z : ℝ ↦ (T ℝ k).eval z) (-1)) x = 0 := by
  have hfun : (fun y : ℝ ↦
      (T ℝ k).eval y - (T ℝ k).eval (-1) -
        (y + 1) * deriv (fun z : ℝ ↦ (T ℝ k).eval z) (-1)) = fun _ ↦ 0 :=
    _root_.funext fun y ↦ eval_T_sub_ivp_interp_eq_zero_of_le_one hk y
  rw [hfun, deriv_const]

/-- For `k ≤ 1`, the second derivative of the position-velocity IVP residual vanishes identically
on `ℝ`. -/
theorem iteratedDeriv_two_eval_T_sub_ivp_interp_eq_zero_of_le_one {k : ℕ} (hk : k ≤ 1)
    (x : ℝ) :
    iteratedDeriv 2 (fun y : ℝ ↦
      (T ℝ k).eval y - (T ℝ k).eval (-1) -
        (y + 1) * deriv (fun z : ℝ ↦ (T ℝ k).eval z) (-1)) x = 0 := by
  have hfun : (fun y : ℝ ↦
      (T ℝ k).eval y - (T ℝ k).eval (-1) -
        (y + 1) * deriv (fun z : ℝ ↦ (T ℝ k).eval z) (-1)) = fun _ ↦ 0 :=
    _root_.funext fun y ↦ eval_T_sub_ivp_interp_eq_zero_of_le_one hk y
  rw [hfun, iteratedDeriv_const]
  simp

/-- For `k ≤ 1`, the two-point Dirichlet interpolation residual
`T_k(x) - ((1 - x) / 2) * T_k(-1) - ((1 + x) / 2) * T_k(1)` vanishes identically on `ℝ`. -/
theorem eval_T_sub_dirichlet_interp_eq_zero_of_le_one {k : ℕ} (hk : k ≤ 1) (x : ℝ) :
    (T ℝ k).eval x - ((1 - x) / 2) * (T ℝ k).eval (-1) -
        ((1 + x) / 2) * (T ℝ k).eval 1 = 0 := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with rfl | rfl <;> simp <;> ring

/-- For `k ≤ 1`, the first-derivative Dirichlet residual
`T_k'(x) - (T_k(1) - T_k(-1)) / 2` vanishes identically on `ℝ`. -/
theorem deriv_eval_T_sub_dirichlet_slope_eq_zero_of_le_one {k : ℕ} (hk : k ≤ 1) (x : ℝ) :
    deriv (fun y : ℝ ↦ (T ℝ k).eval y) x -
        ((T ℝ k).eval 1 - (T ℝ k).eval (-1)) / 2 = 0 := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with rfl | rfl <;> simp

/-- For `k ≤ 1`, the first derivative of the two-point Dirichlet interpolation residual vanishes
identically on `ℝ`. -/
theorem deriv_eval_T_sub_dirichlet_interp_eq_zero_of_le_one {k : ℕ} (hk : k ≤ 1) (x : ℝ) :
    deriv (fun y : ℝ ↦
      (T ℝ k).eval y - ((1 - y) / 2) * (T ℝ k).eval (-1) -
        ((1 + y) / 2) * (T ℝ k).eval 1) x = 0 := by
  have hfun : (fun y : ℝ ↦
      (T ℝ k).eval y - ((1 - y) / 2) * (T ℝ k).eval (-1) -
        ((1 + y) / 2) * (T ℝ k).eval 1) = fun _ ↦ 0 :=
    _root_.funext fun y ↦ eval_T_sub_dirichlet_interp_eq_zero_of_le_one hk y
  rw [hfun, deriv_const]

/-- For `k ≤ 1`, the second derivative of the two-point Dirichlet interpolation residual vanishes
identically on `ℝ`. -/
theorem iteratedDeriv_two_eval_T_sub_dirichlet_interp_eq_zero_of_le_one {k : ℕ} (hk : k ≤ 1)
    (x : ℝ) :
    iteratedDeriv 2 (fun y : ℝ ↦
      (T ℝ k).eval y - ((1 - y) / 2) * (T ℝ k).eval (-1) -
        ((1 + y) / 2) * (T ℝ k).eval 1) x = 0 := by
  have hfun : (fun y : ℝ ↦
      (T ℝ k).eval y - ((1 - y) / 2) * (T ℝ k).eval (-1) -
        ((1 + y) / 2) * (T ℝ k).eval 1) = fun _ ↦ 0 :=
    _root_.funext fun y ↦ eval_T_sub_dirichlet_interp_eq_zero_of_le_one hk y
  rw [hfun, iteratedDeriv_const]
  simp

end RealAnalytic

/-! ### Section 4: Finite Chebyshev Expansions (`chebyshevSeries`) & Linear Independence -/

section ChebyshevSeriesAndLinearIndependence

/-- Finite real Chebyshev expansion indexed by a finset `s : Finset ℕ` with real coefficient
sequence `ξ : ℕ → ℝ`: `chebyshevSeries s ξ x = ∑ k ∈ s, ξ k * (T ℝ k).eval x`. -/
noncomputable def chebyshevSeries (s : Finset ℕ) (ξ : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑ k ∈ s, ξ k * (T ℝ (k : ℤ)).eval x

theorem chebyshevSeries_def (s : Finset ℕ) (ξ : ℕ → ℝ) (x : ℝ) :
    chebyshevSeries s ξ x = ∑ k ∈ s, ξ k * (T ℝ (k : ℤ)).eval x :=
  rfl

@[simp]
theorem chebyshevSeries_empty (ξ : ℕ → ℝ) (x : ℝ) :
    chebyshevSeries ∅ ξ x = 0 := by
  simp [chebyshevSeries_def]

@[simp]
theorem chebyshevSeries_singleton (k : ℕ) (ξ : ℕ → ℝ) (x : ℝ) :
    chebyshevSeries {k} ξ x = ξ k * (T ℝ (k : ℤ)).eval x := by
  simp [chebyshevSeries_def]

@[simp]
theorem chebyshevSeries_insert {s : Finset ℕ} {k : ℕ} (hk : k ∉ s)
    (ξ : ℕ → ℝ) (x : ℝ) :
    chebyshevSeries (insert k s) ξ x =
      ξ k * (T ℝ (k : ℤ)).eval x + chebyshevSeries s ξ x := by
  simp [chebyshevSeries_def, Finset.sum_insert hk]

@[simp]
theorem chebyshevSeries_zero_coeff (s : Finset ℕ) (x : ℝ) :
    chebyshevSeries s 0 x = 0 := by
  simp [chebyshevSeries_def]

@[simp]
theorem chebyshevSeries_add (s : Finset ℕ) (ξ η : ℕ → ℝ) (x : ℝ) :
    chebyshevSeries s (ξ + η) x = chebyshevSeries s ξ x + chebyshevSeries s η x := by
  simp [chebyshevSeries_def, add_mul, Finset.sum_add_distrib]

@[simp]
theorem chebyshevSeries_neg (s : Finset ℕ) (ξ : ℕ → ℝ) (x : ℝ) :
    chebyshevSeries s (-ξ) x = -chebyshevSeries s ξ x := by
  simp [chebyshevSeries_def, Finset.sum_neg_distrib]

@[simp]
theorem chebyshevSeries_sub (s : Finset ℕ) (ξ η : ℕ → ℝ) (x : ℝ) :
    chebyshevSeries s (ξ - η) x = chebyshevSeries s ξ x - chebyshevSeries s η x := by
  simp [chebyshevSeries_def, sub_mul, Finset.sum_sub_distrib]

@[simp]
theorem chebyshevSeries_smul (s : Finset ℕ) (c : ℝ) (ξ : ℕ → ℝ) (x : ℝ) :
    chebyshevSeries s (c • ξ) x = c * chebyshevSeries s ξ x := by
  simp [chebyshevSeries_def, Finset.mul_sum, mul_assoc]

/-- Congruence lemma for `chebyshevSeries`: two coefficient sequences agreeing on `s` define the
same Chebyshev expansion. -/
theorem chebyshevSeries_congr {s : Finset ℕ} {ξ η : ℕ → ℝ}
    (h : ∀ k ∈ s, ξ k = η k) (x : ℝ) :
    chebyshevSeries s ξ x = chebyshevSeries s η x := by
  rw [chebyshevSeries_def, chebyshevSeries_def]
  exact Finset.sum_congr rfl fun k hk ↦ by rw [h k hk]

/-- Any finite Chebyshev expansion equals the evaluation of the polynomial
`∑ k ∈ s, Polynomial.C (ξ k) * T ℝ k`. -/
theorem chebyshevSeries_eq_eval (s : Finset ℕ) (ξ : ℕ → ℝ) (x : ℝ) :
    chebyshevSeries s ξ x = (∑ k ∈ s, Polynomial.C (ξ k) * T ℝ (k : ℤ)).eval x := by
  rw [chebyshevSeries_def, eval_finsetSum]
  exact Finset.sum_congr rfl fun k _ ↦ by simp

/-- Every finite Chebyshev expansion `chebyshevSeries s ξ` is `C^n` on `ℝ` for every order
`n : WithTop ℕ∞`. -/
@[fun_prop]
theorem contDiff_chebyshevSeries (s : Finset ℕ) (ξ : ℕ → ℝ) (n : WithTop ℕ∞) :
    ContDiff ℝ n (chebyshevSeries s ξ) := by
  have hfun : chebyshevSeries s ξ =
      fun x ↦ (∑ k ∈ s, Polynomial.C (ξ k) * T ℝ (k : ℤ)).eval x :=
    _root_.funext (chebyshevSeries_eq_eval s ξ)
  rw [hfun]
  exact contDiff_eval _ n

/-- Every finite Chebyshev expansion `chebyshevSeries s ξ` is differentiable on `ℝ`. -/
@[fun_prop]
theorem differentiable_chebyshevSeries (s : Finset ℕ) (ξ : ℕ → ℝ) :
    Differentiable ℝ (chebyshevSeries s ξ) := by
  have hfun : chebyshevSeries s ξ =
      fun x ↦ (∑ k ∈ s, Polynomial.C (ξ k) * T ℝ (k : ℤ)).eval x :=
    _root_.funext (chebyshevSeries_eq_eval s ξ)
  rw [hfun]
  exact Polynomial.differentiable _

/-- Termwise `d`-th analytic derivative of a finite Chebyshev expansion. -/
theorem iteratedDeriv_chebyshevSeries (s : Finset ℕ) (ξ : ℕ → ℝ) (d : ℕ) (x : ℝ) :
    iteratedDeriv d (chebyshevSeries s ξ) x =
      ∑ k ∈ s, ξ k * iteratedDeriv d (fun y : ℝ ↦ (T ℝ (k : ℤ)).eval y) x := by
  have hfun : chebyshevSeries s ξ =
      fun y ↦ (∑ k ∈ s, Polynomial.C (ξ k) * T ℝ (k : ℤ)).eval y :=
    _root_.funext (chebyshevSeries_eq_eval s ξ)
  rw [hfun, iteratedDeriv_eval, iterate_derivative_sum, eval_finsetSum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [iterate_derivative_C_mul, eval_mul, eval_C, iteratedDeriv_eval]

/-- Termwise first analytic derivative of a finite Chebyshev expansion. -/
theorem deriv_chebyshevSeries (s : Finset ℕ) (ξ : ℕ → ℝ) (x : ℝ) :
    deriv (chebyshevSeries s ξ) x =
      ∑ k ∈ s, ξ k * deriv (fun y : ℝ ↦ (T ℝ (k : ℤ)).eval y) x := by
  simpa only [iteratedDeriv_one] using iteratedDeriv_chebyshevSeries s ξ 1 x

/-- Termwise second analytic derivative of a finite Chebyshev expansion. -/
theorem iteratedDeriv_two_chebyshevSeries (s : Finset ℕ) (ξ : ℕ → ℝ) (x : ℝ) :
    iteratedDeriv 2 (chebyshevSeries s ξ) x =
      ∑ k ∈ s, ξ k * iteratedDeriv 2 (fun y : ℝ ↦ (T ℝ (k : ℤ)).eval y) x :=
  iteratedDeriv_chebyshevSeries s ξ 2 x

/-- Right-endpoint evaluation of a finite Chebyshev expansion at `x = 1`:
`chebyshevSeries s ξ 1 = ∑ k ∈ s, ξ k`. -/
theorem chebyshevSeries_eval_one (s : Finset ℕ) (ξ : ℕ → ℝ) :
    chebyshevSeries s ξ 1 = ∑ k ∈ s, ξ k := by
  simp [chebyshevSeries_def]

/-- Left-endpoint evaluation of a finite Chebyshev expansion at `x = -1`:
`chebyshevSeries s ξ (-1) = ∑ k ∈ s, ξ k * (-1)^k`. -/
theorem chebyshevSeries_eval_neg_one (s : Finset ℕ) (ξ : ℕ → ℝ) :
    chebyshevSeries s ξ (-1) = ∑ k ∈ s, ξ k * (-1 : ℝ) ^ k := by
  rw [chebyshevSeries_def]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [T_eval_neg_one_nat]

/-- Right-endpoint first derivative of a finite Chebyshev expansion at `x = 1`:
`deriv (chebyshevSeries s ξ) 1 = ∑ k ∈ s, ξ k * k^2`. -/
theorem deriv_chebyshevSeries_eval_one (s : Finset ℕ) (ξ : ℕ → ℝ) :
    deriv (chebyshevSeries s ξ) 1 = ∑ k ∈ s, ξ k * (k : ℝ) ^ 2 := by
  rw [deriv_chebyshevSeries]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [deriv_eval_T_one]

/-- Left-endpoint first derivative of a finite Chebyshev expansion at `x = -1`:
`deriv (chebyshevSeries s ξ) (-1) = ∑ k ∈ s, ξ k * ((-1)^(k + 1) * k^2)`. -/
theorem deriv_chebyshevSeries_eval_neg_one (s : Finset ℕ) (ξ : ℕ → ℝ) :
    deriv (chebyshevSeries s ξ) (-1) =
      ∑ k ∈ s, ξ k * ((-1 : ℝ) ^ (k + 1) * (k : ℝ) ^ 2) := by
  rw [deriv_chebyshevSeries]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [deriv_eval_T_neg_one]

/-- Right-endpoint second derivative of a finite Chebyshev expansion at `x = 1`:
`iteratedDeriv 2 (chebyshevSeries s ξ) 1 = ∑ k ∈ s, ξ k * (k^2 * (k^2 - 1) / 3)`. -/
theorem iteratedDeriv_two_chebyshevSeries_eval_one (s : Finset ℕ) (ξ : ℕ → ℝ) :
    iteratedDeriv 2 (chebyshevSeries s ξ) 1 =
      ∑ k ∈ s, ξ k * ((k : ℝ) ^ 2 * ((k : ℝ) ^ 2 - 1) / 3) := by
  rw [iteratedDeriv_two_chebyshevSeries]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [iteratedDeriv_two_eval_T_one]

/-- Left-endpoint second derivative of a finite Chebyshev expansion at `x = -1`:
`iteratedDeriv 2 (chebyshevSeries s ξ) (-1)` equals
`∑ k ∈ s, ξ k * ((-1)^k * (k^2 * (k^2 - 1) / 3))`. -/
theorem iteratedDeriv_two_chebyshevSeries_eval_neg_one (s : Finset ℕ) (ξ : ℕ → ℝ) :
    iteratedDeriv 2 (chebyshevSeries s ξ) (-1) =
      ∑ k ∈ s, ξ k * ((-1 : ℝ) ^ k * ((k : ℝ) ^ 2 * ((k : ℝ) ^ 2 - 1) / 3)) := by
  rw [iteratedDeriv_two_chebyshevSeries]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [iteratedDeriv_two_eval_T_neg_one]

private noncomputable def evalDegreeLELinearMap (m : ℕ) :
    Polynomial.degreeLE ℝ m →ₗ[ℝ] (ℝ → ℝ) where
  toFun p x := (p : ℝ[X]).eval x
  map_add' _ _ := _root_.funext fun _ ↦ eval_add
  map_smul' _ _ := _root_.funext fun _ ↦ by
    simp [Polynomial.smul_eq_C_mul]

private lemma evalDegreeLELinearMap_injective (m : ℕ) :
    Function.Injective (evalDegreeLELinearMap m) := fun _ _ hpq ↦
  Subtype.ext (Polynomial.funext fun x ↦ congrFun hpq x)

/-- The first `m + 1` real Chebyshev polynomial functions `x ↦ (T ℝ k).eval x`
(`k : Fin (m + 1)`) are linearly independent over `ℝ`. -/
theorem linearIndependent_eval_T_fin (m : ℕ) :
    LinearIndependent ℝ (fun k : Fin (m + 1) ↦ fun x : ℝ ↦ (T ℝ (k : ℕ)).eval x) := by
  have hli := (chebyshevBasisDegreeLE ℝ m).linearIndependent.map' (evalDegreeLELinearMap m)
    (LinearMap.ker_eq_bot.mpr (evalDegreeLELinearMap_injective m))
  convert hli using 1
  funext k x
  simp [evalDegreeLELinearMap]

/-- The entire family of real Chebyshev polynomial functions `x ↦ (T ℝ k).eval x` (`k : ℕ`) is
linearly independent over `ℝ`. -/
theorem linearIndependent_eval_T :
    LinearIndependent ℝ (fun k : ℕ ↦ fun x : ℝ ↦ (T ℝ k).eval x) := by
  rw [linearIndependent_iff']
  intro s g hsum i hi
  let m : ℕ := s.sup id
  have hmem : ∀ k ∈ s, k < m + 1 := fun k hk ↦
    Nat.lt_succ_of_le (Finset.le_sup (f := id) hk)
  let sFin : Finset (Fin (m + 1)) := s.attach.image fun k ↦ ⟨k.val, hmem k.val k.property⟩
  have hsumFin : ∑ k ∈ sFin, g k.val • (fun x : ℝ ↦ (T ℝ (k : ℕ)).eval x) = 0 := by
    rw [Finset.sum_image]
    · convert hsum using 1
      rw [← Finset.sum_attach (s := s)]
    · intro a _ b _ hab
      exact Subtype.ext (congrArg Fin.val hab)
  have hzero := linearIndependent_iff'.mp (linearIndependent_eval_T_fin m) sFin
    (fun k ↦ g k.val) hsumFin ⟨i, hmem i hi⟩
    (Finset.mem_image.mpr ⟨⟨i, hi⟩, Finset.mem_attach _ _, rfl⟩)
  exact hzero

/-- Uniqueness of vanishing finite Chebyshev expansions: `chebyshevSeries s ξ` vanishes identically
on `ℝ` if and only if every coefficient `ξ k` (`k ∈ s`) is zero. -/
theorem chebyshevSeries_eq_zero_iff (s : Finset ℕ) (ξ : ℕ → ℝ) :
    (∀ x : ℝ, chebyshevSeries s ξ x = 0) ↔ ∀ k ∈ s, ξ k = 0 := by
  constructor
  · intro h
    have hsum : ∑ k ∈ s, ξ k • (fun x : ℝ ↦ (T ℝ k).eval x) = 0 := by
      funext x
      simpa [chebyshevSeries_def, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h x
    exact linearIndependent_iff'.mp linearIndependent_eval_T s ξ hsum
  · intro h x
    rw [chebyshevSeries_def]
    exact Finset.sum_eq_zero fun k hk ↦ by rw [h k hk, zero_mul]

/-- Uniqueness of coefficients in finite Chebyshev expansions: two expansions over the same index
finset `s` agree everywhere on `ℝ` if and only if their coefficients agree on `s`. -/
theorem chebyshevSeries_eq_iff (s : Finset ℕ) (ξ η : ℕ → ℝ) :
    (∀ x : ℝ, chebyshevSeries s ξ x = chebyshevSeries s η x) ↔
      ∀ k ∈ s, ξ k = η k := by
  have hsub : (∀ x : ℝ, chebyshevSeries s ξ x = chebyshevSeries s η x) ↔
      ∀ x : ℝ, chebyshevSeries s (ξ - η) x = 0 := by
    refine forall_congr' fun x ↦ ?_
    rw [chebyshevSeries_sub, sub_eq_zero]
  rw [hsub, chebyshevSeries_eq_zero_iff]
  refine forall₂_congr fun k _ ↦ ?_
  simp [sub_eq_zero]

end ChebyshevSeriesAndLinearIndependence

/-! ### Section 5: Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Concrete low-degree evaluation and endpoint-derivative witness for `T_0, T_1, T_2, T_3`:
`T_0(x) = 1`, `T_1(x) = x`, `T_2(x) = 2 x^2 - 1`, `T_3(x) = 4 x^3 - 3 x`, `T_0'(1) = 0`,
`T_1'(1) = 1`, `T_2'(1) = 4`, `T_2'(-1) = -4`, `T_2''(1) = 4`, `T_3'(1) = 9`, and
`T_3''(-1) = -24`. -/
theorem chebyshev_low_degree_deriv_witness (x : ℝ) :
    (T ℝ (0 : ℕ)).eval x = 1 ∧
      (T ℝ (1 : ℕ)).eval x = x ∧
      (T ℝ (2 : ℕ)).eval x = 2 * x ^ 2 - 1 ∧
      (T ℝ (3 : ℕ)).eval x = 4 * x ^ 3 - 3 * x ∧
      deriv (fun y : ℝ ↦ (T ℝ (0 : ℕ)).eval y) 1 = 0 ∧
      deriv (fun y : ℝ ↦ (T ℝ (1 : ℕ)).eval y) 1 = 1 ∧
      deriv (fun y : ℝ ↦ (T ℝ (2 : ℕ)).eval y) 1 = 4 ∧
      deriv (fun y : ℝ ↦ (T ℝ (2 : ℕ)).eval y) (-1) = -4 ∧
      iteratedDeriv 2 (fun y : ℝ ↦ (T ℝ (2 : ℕ)).eval y) 1 = 4 ∧
      deriv (fun y : ℝ ↦ (T ℝ (3 : ℕ)).eval y) 1 = 9 ∧
      iteratedDeriv 2 (fun y : ℝ ↦ (T ℝ (3 : ℕ)).eval y) (-1) = -24 := by
  have hT3 : T ℝ (3 : ℕ) = 4 * X ^ 3 - 3 * X := by
    have h := T_add_two ℝ 1
    rw [show (1 : ℤ) + 2 = (3 : ℕ) by rfl, show (1 : ℤ) + 1 = 2 by rfl, T_two, T_one] at h
    rw [h]
    ring
  refine ⟨by simp, by simp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show (2 : ℕ) = (2 : ℤ) by rfl, T_two]
    simp [eval_sub, eval_mul, eval_pow, eval_X, eval_ofNat]
  · rw [hT3]
    simp [eval_sub, eval_mul, eval_pow, eval_X, eval_ofNat]
  · rw [deriv_eval_T_one 0]
    norm_num
  · rw [deriv_eval_T_one 1]
    norm_num
  · rw [deriv_eval_T_one 2]
    norm_num
  · rw [deriv_eval_T_neg_one 2]
    norm_num
  · rw [iteratedDeriv_two_eval_T_one 2]
    norm_num
  · rw [deriv_eval_T_one 3]
    norm_num
  · rw [iteratedDeriv_two_eval_T_neg_one 3]
    norm_num

/-- Sharpness witness for the `k ≤ 1` low-degree vanishing lemmas: at `k = 2`, the second
derivative, IVP residual, and Dirichlet residual are all nonzero at `x = 0`. -/
theorem chebyshev_degree_two_residuals_ne_zero :
    iteratedDeriv 2 (fun y : ℝ ↦ (T ℝ (2 : ℕ)).eval y) 0 ≠ 0 ∧
      ((T ℝ (2 : ℕ)).eval 0 - (T ℝ (2 : ℕ)).eval (-1) -
        (0 + 1) * deriv (fun y : ℝ ↦ (T ℝ (2 : ℕ)).eval y) (-1)) ≠ 0 ∧
      ((T ℝ (2 : ℕ)).eval 0 - ((1 - 0) / 2) * (T ℝ (2 : ℕ)).eval (-1) -
        ((1 + 0) / 2) * (T ℝ (2 : ℕ)).eval 1) ≠ 0 := by
  have hT2_0 : (T ℝ (2 : ℕ)).eval 0 = -1 := by
    rw [show (2 : ℕ) = (2 : ℤ) by rfl, T_two]
    simp
  have hT2_dd0 : iteratedDeriv 2 (fun y : ℝ ↦ (T ℝ (2 : ℕ)).eval y) 0 = 4 := by
    rw [iteratedDeriv_eval, show (2 : ℕ) = (2 : ℤ) by rfl, T_two]
    simp [Function.iterate_succ_apply', derivative_sub, derivative_mul, derivative_pow]
    norm_num
  have hT2_dneg1 : deriv (fun y : ℝ ↦ (T ℝ (2 : ℕ)).eval y) (-1) = -4 := by
    rw [deriv_eval_T_neg_one 2]
    norm_num
  refine ⟨by rw [hT2_dd0]; norm_num, ?_, ?_⟩
  · rw [hT2_0, T_eval_neg_one_nat 2, hT2_dneg1]
    norm_num
  · rw [hT2_0, T_eval_neg_one_nat 2, T_eval_one]
    norm_num

/-- Non-vacuity witness for `chebyshevSeries` and `chebyshevSeries_eq_zero_iff`: the expansion
`T_0(x) + 2 T_2(x)` takes value `3` at `x = 1`, `-1` at `x = 0`, and is not identically zero. -/
theorem chebyshevSeries_nonvacuity_witness :
    let ξ : ℕ → ℝ := fun k ↦ if k = 0 then 1 else if k = 2 then 2 else 0
    chebyshevSeries {0, 2} ξ 1 = 3 ∧
      chebyshevSeries {0, 2} ξ 0 = -1 ∧
      ¬ ∀ x : ℝ, chebyshevSeries {0, 2} ξ x = 0 := by
  intro ξ
  have h1 : chebyshevSeries {0, 2} ξ 1 = 3 := by
    rw [chebyshevSeries_eval_one]
    norm_num [ξ]
  have h0 : chebyshevSeries {0, 2} ξ 0 = -1 := by
    rw [chebyshevSeries_def, Finset.sum_pair (by decide : (0 : ℕ) ≠ 2)]
    simp [ξ, T_two]
    norm_num
  refine ⟨h1, h0, ?_⟩
  rw [chebyshevSeries_eq_zero_iff]
  intro h
  have hzero := h 0 (by simp)
  norm_num [ξ] at hzero

end Witnesses

end Polynomial.Chebyshev
