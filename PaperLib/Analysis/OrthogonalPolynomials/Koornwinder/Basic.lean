module

public import PaperLib.Analysis.OrthogonalPolynomials.Legendre
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.Matrix.Block

import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Koornwinder Polynomials and Derivative Transition System

This module develops the algebraic and real-analytic foundations of Koornwinder's classical
orthogonal polynomials $K_n$ associated with the Legendre weight plus a Dirac point mass at the
right endpoint $1$:
$$K_n(X) = -(1 + X) P_n'(X) + (n^2 + n + 1) P_n(X),$$
where $P_n \in \mathbb{Q}[X]$ denotes the $n$-th classical Legendre polynomial
`PaperLib.Polynomial.legendre n`.

1. **Algebraic and real Koornwinder polynomials**: `Polynomial.koornwinder` over $\mathbb{Q}[X]$,
   its real specialization `Polynomial.koornwinderReal` over $\mathbb{R}[X]$, and pointwise `eval`
   and `aeval` bridges.
2. **Exact Legendre expansion**: the derivative identity
   $(1 + X) P_n'(X) = n P_n(X) + \sum_{i=0}^{n-1} (2i + 1) P_i(X)$ and the resulting expansion
   $K_n(X) = (n^2 + 1) P_n(X) - \sum_{i=0}^{n-1} (2i + 1) P_i(X)$.
3. **Low degrees, degree, leading coefficient, and endpoint values**: closed forms for $K_0$,
   $K_1$, $K_2$, $K_3$, endpoint evaluations $K_n(1) = 1$ and $K_n(-1) = (n^2 + n + 1)(-1)^n$,
   nonvanishing, exact degree $\deg K_n = n$, and positive leading coefficient.
4. **Upper triangular transition matrix and differential system**: the invertible upper triangular
   transition matrix `Polynomial.koornwinderTransMatrix`, the parity-split derivative vector
   `Polynomial.koornwinderDerivRhs`, the expansion coefficient vector
   `Polynomial.koornwinderDerivCoeff`, the differential relation
   $K_n'(X) = \sum_{k=0}^{n-1} a_{n,k} K_k(X)$ (both algebraically and via `HasDerivAt`/`deriv`),
   closed-form coefficient vectors for $1 \le n \le 5$, and a sign-perturbation sharpness check.

## Main declarations

- Core definitions and bridges: `Polynomial.koornwinder`, `Polynomial.koornwinder_def`,
  `Polynomial.koornwinderReal`, `Polynomial.koornwinderReal_def`, `Polynomial.koornwinderReal_eq`,
  `Polynomial.eval_koornwinderReal_eq_aeval`, `Polynomial.eval_koornwinderReal`.
- Legendre expansions: `Polynomial.one_add_X_mul_derivative_legendre`,
  `Polynomial.koornwinder_eq_legendre_sub_sum`, `Polynomial.koornwinderReal_eq_legendre_sub_sum`,
  `Polynomial.eval_koornwinderReal_eq_legendre_sub_sum`.
- Low degrees, degree, leading coefficient, and endpoints: `Polynomial.koornwinder_zero`,
  `Polynomial.koornwinderReal_zero`, `Polynomial.koornwinder_one`,
  `Polynomial.koornwinderReal_one`, `Polynomial.koornwinder_two`,
  `Polynomial.koornwinderReal_two`, `Polynomial.koornwinder_three`,
  `Polynomial.koornwinderReal_three`, `Polynomial.eval_one_koornwinder`,
  `Polynomial.eval_one_koornwinderReal`, `Polynomial.eval_neg_one_koornwinder`,
  `Polynomial.eval_neg_one_koornwinderReal`, `Polynomial.koornwinder_ne_zero`,
  `Polynomial.koornwinderReal_ne_zero`, `Polynomial.degree_koornwinder`,
  `Polynomial.degree_koornwinderReal`, `Polynomial.leadingCoeff_koornwinder`,
  `Polynomial.leadingCoeff_koornwinder_pos`, `Polynomial.leadingCoeff_koornwinderReal`,
  `Polynomial.leadingCoeff_koornwinderReal_pos`.
- Upper triangular transition matrix and derivative expansion:
  `Polynomial.koornwinderTransMatrix`, `Polynomial.blockTriangular_koornwinderTransMatrix`,
  `Polynomial.det_koornwinderTransMatrix`, `Polynomial.det_koornwinderTransMatrix_pos`,
  `Polynomial.isUnit_det_koornwinderTransMatrix`, `Polynomial.isUnit_koornwinderTransMatrix`,
  `Polynomial.koornwinderDerivRhs`, `Polynomial.koornwinderDerivRhs_of_odd_eq`,
  `Polynomial.koornwinderDerivCoeff`,
  `Polynomial.koornwinderTransMatrix_mulVec_koornwinderDerivCoeff`,
  `Polynomial.eq_koornwinderDerivCoeff_of_mulVec`, `Polynomial.derivative_legendre_eq_sum_odd`,
  `Polynomial.derivative_koornwinderReal_eq_sum_legendre`,
  `Polynomial.sum_C_mul_koornwinderReal_eq_sum_legendre`,
  `Polynomial.derivative_koornwinderReal_eq_sum`, `Polynomial.hasDerivAt_eval_koornwinderReal`,
  `Polynomial.deriv_eval_koornwinderReal`, `Polynomial.koornwinderDerivCoeff_one`,
  `Polynomial.koornwinderDerivCoeff_two`, `Polynomial.koornwinderDerivCoeff_three`,
  `Polynomial.koornwinderDerivCoeff_four`, `Polynomial.koornwinderDerivCoeff_five`,
  `Polynomial.sum_koornwinderReal_flip_sign_ne_derivative_two`.

## References

* Mickaël D. Chekroun, Honghu Liu, *Galerkin-Koornwinder approximations of delay differential
  equations for physicists*, arXiv:2304.02228 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open PaperLib.Polynomial

namespace Polynomial

open Matrix

section BasicDefs

/-- The `n`-th algebraic Koornwinder polynomial `Kₙ ∈ ℚ[X]` associated with the classical Legendre
polynomial `Pₙ = legendre n`:
`Kₙ(X) = -(1 + X) Pₙ'(X) + (n² + n + 1) Pₙ(X)`. -/
noncomputable def koornwinder (n : ℕ) : ℚ[X] :=
  -(1 + X) * derivative (legendre n) + C ((n : ℚ) ^ 2 + n + 1) * legendre n

/-- Definitional equation for `Polynomial.koornwinder`. -/
theorem koornwinder_def (n : ℕ) :
    koornwinder n = -(1 + X) * derivative (legendre n) + C ((n : ℚ) ^ 2 + n + 1) * legendre n :=
  rfl

/-- The `n`-th real Koornwinder polynomial `Kₙ ∈ ℝ[X]`, obtained by mapping `koornwinder n` along
`algebraMap ℚ ℝ`. -/
noncomputable def koornwinderReal (n : ℕ) : ℝ[X] :=
  (koornwinder n).map (algebraMap ℚ ℝ)

/-- Definitional equation for `Polynomial.koornwinderReal`. -/
theorem koornwinderReal_def (n : ℕ) :
    koornwinderReal n = (koornwinder n).map (algebraMap ℚ ℝ) :=
  rfl

/-- Representation of `koornwinderReal n` directly in terms of `(legendre n).map (algebraMap ℚ ℝ)`
and its formal derivative in `ℝ[X]`. -/
theorem koornwinderReal_eq (n : ℕ) :
    koornwinderReal n =
      -(1 + X) * derivative ((legendre n).map (algebraMap ℚ ℝ)) +
        C ((n : ℝ) ^ 2 + n + 1) * (legendre n).map (algebraMap ℚ ℝ) := by
  rw [koornwinderReal_def, koornwinder_def]
  simp [derivative_map]

/-- Evaluating `koornwinderReal n` at `s : ℝ` agrees with `aeval s (koornwinder n)`. -/
theorem eval_koornwinderReal_eq_aeval (n : ℕ) (s : ℝ) :
    (koornwinderReal n).eval s = aeval s (koornwinder n) := by
  rw [koornwinderReal_def, eval_map_algebraMap]

/-- Pointwise differential representation of `(koornwinderReal n).eval s` in terms of `aeval` and
the real derivative `deriv` of `t ↦ aeval t (legendre n)`. -/
theorem eval_koornwinderReal (n : ℕ) (s : ℝ) :
    (koornwinderReal n).eval s =
      -(1 + s) * deriv (fun t : ℝ ↦ aeval t (legendre n)) s +
        ((n : ℝ) ^ 2 + n + 1) * aeval s (legendre n) := by
  have hfun : (fun t : ℝ ↦ aeval t (legendre n)) =
      fun t : ℝ ↦ ((legendre n).map (algebraMap ℚ ℝ)).eval t :=
    funext fun t ↦ (eval_map_algebraMap (legendre n) t).symm
  rw [koornwinderReal_eq, hfun, ((legendre n).map (algebraMap ℚ ℝ)).deriv]
  simp [eval_map_algebraMap]

end BasicDefs

section LegendreExpansion

private theorem derivative_legendre_succ_add_derivative_legendre (m : ℕ) :
    derivative (legendre (m + 1)) + derivative (legendre m) =
      ∑ i ∈ Finset.range (m + 1), C (2 * (i : ℚ) + 1) * legendre i := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hstep := derivative_legendre_add_two_sub_derivative_legendre m
    rw [Finset.sum_range_succ, ← ih]
    have hcast : C (2 * ((m + 1 : ℕ) : ℚ) + 1) = C (2 * (m : ℚ) + 3) := by
      congr 1; push_cast; ring
    rw [hcast]
    linear_combination hstep

private theorem X_mul_derivative_legendre_succ_sub_derivative_legendre (m : ℕ) :
    X * derivative (legendre (m + 1)) - derivative (legendre m) =
      C ((m : ℚ) + 1) * legendre (m + 1) := by
  rw [derivative_legendre_succ]
  linear_combination sub_one_mul_derivative_legendre m

/-- Exact Legendre expansion of `(1 + X) Pₙ'(X)`:
`(1 + X) Pₙ'(X) = n Pₙ(X) + ∑_{i=0}^{n-1} (2i + 1) Pᵢ(X)`. -/
theorem one_add_X_mul_derivative_legendre (n : ℕ) :
    (1 + X) * derivative (legendre n) =
      C (n : ℚ) * legendre n + ∑ i ∈ Finset.range n, C (2 * (i : ℚ) + 1) * legendre i := by
  rcases n with _ | m
  · simp
  · have h1 := derivative_legendre_succ_add_derivative_legendre m
    have h2 := X_mul_derivative_legendre_succ_sub_derivative_legendre m
    have hcast : C ((m + 1 : ℕ) : ℚ) = C ((m : ℚ) + 1) := by push_cast; rfl
    rw [hcast]
    linear_combination h1 + h2

/-- Exact Legendre expansion of the algebraic Koornwinder polynomial `koornwinder n`:
`Kₙ(X) = (n² + 1) Pₙ(X) - ∑_{i=0}^{n-1} (2i + 1) Pᵢ(X)`. -/
theorem koornwinder_eq_legendre_sub_sum (n : ℕ) :
    koornwinder n =
      C ((n : ℚ) ^ 2 + 1) * legendre n -
        ∑ i ∈ Finset.range n, C (2 * (i : ℚ) + 1) * legendre i := by
  have hexp := one_add_X_mul_derivative_legendre n
  have hC : C ((n : ℚ) ^ 2 + n + 1) = C ((n : ℚ) ^ 2 + 1) + C (n : ℚ) := by
    rw [← C_add]; congr 1; ring
  rw [koornwinder_def, neg_mul, hexp, hC]
  ring

/-- Exact Legendre expansion of the real Koornwinder polynomial `koornwinderReal n` in `ℝ[X]`. -/
theorem koornwinderReal_eq_legendre_sub_sum (n : ℕ) :
    koornwinderReal n =
      C ((n : ℝ) ^ 2 + 1) * (legendre n).map (algebraMap ℚ ℝ) -
        ∑ i ∈ Finset.range n, C (2 * (i : ℝ) + 1) * (legendre i).map (algebraMap ℚ ℝ) := by
  rw [koornwinderReal_def, koornwinder_eq_legendre_sub_sum]
  simp [Polynomial.map_sum]

/-- Pointwise Legendre expansion of `(koornwinderReal n).eval s` for `s : ℝ`. -/
theorem eval_koornwinderReal_eq_legendre_sub_sum (n : ℕ) (s : ℝ) :
    (koornwinderReal n).eval s =
      ((n : ℝ) ^ 2 + 1) * aeval s (legendre n) -
        ∑ i ∈ Finset.range n, (2 * (i : ℝ) + 1) * aeval s (legendre i) := by
  rw [koornwinderReal_eq_legendre_sub_sum]
  simp [eval_finsetSum, eval_map_algebraMap]

end LegendreExpansion

section LowDegreesAndEndpoints

/-- The degree-0 algebraic Koornwinder polynomial is `1`. -/
@[simp, grind =]
theorem koornwinder_zero : koornwinder 0 = 1 := by
  simp [koornwinder_eq_legendre_sub_sum]

/-- The degree-0 real Koornwinder polynomial is `1`. -/
@[simp, grind =]
theorem koornwinderReal_zero : koornwinderReal 0 = 1 := by
  simp [koornwinderReal_def]

/-- Closed form for the degree-1 algebraic Koornwinder polynomial: `K₁(X) = 2 X - 1`. -/
theorem koornwinder_one : koornwinder 1 = 2 * X - 1 := by
  rw [koornwinder_eq_legendre_sub_sum]
  simp only [Nat.cast_one, one_pow, Finset.sum_range_one, Nat.cast_zero, mul_zero, zero_add,
    map_one, legendre_one, legendre_zero, mul_one]
  rw [show (1 : ℚ) + 1 = 2 by norm_num, C_ofNat]

/-- Closed form for the degree-1 real Koornwinder polynomial: `K₁(X) = 2 X - 1`. -/
theorem koornwinderReal_one : koornwinderReal 1 = 2 * X - 1 := by
  simpa [koornwinderReal_def] using congrArg (Polynomial.map (algebraMap ℚ ℝ)) koornwinder_one

/-- Closed form for the degree-2 algebraic Koornwinder polynomial:
`K₂(X) = (15 / 2) X² - 3 X - 7 / 2`. -/
theorem koornwinder_two :
    koornwinder 2 = C (15 / 2 : ℚ) * X ^ 2 - 3 * X - C (7 / 2 : ℚ) := by
  rw [koornwinder_eq_legendre_sub_sum]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    legendre_two, legendre_one, legendre_zero, mul_one]
  have h1 : C (((2 : ℕ) : ℚ) ^ 2 + 1) * C (3 / 2 : ℚ) = C (15 / 2 : ℚ) := by
    rw [← C_mul]; norm_num
  have h2 : C (2 * ((1 : ℕ) : ℚ) + 1) = (3 : ℚ[X]) := by
    rw [← C_ofNat]; congr 1; norm_num
  have h3 : C (((2 : ℕ) : ℚ) ^ 2 + 1) * C (1 / 2 : ℚ) + C (2 * ((0 : ℕ) : ℚ) + 1) =
      C (7 / 2 : ℚ) := by
    rw [← C_mul, ← C_add]; congr 1; norm_num
  linear_combination X ^ 2 * h1 - X * h2 - h3

/-- Closed form for the degree-2 real Koornwinder polynomial:
`K₂(X) = (15 / 2) X² - 3 X - 7 / 2`. -/
theorem koornwinderReal_two :
    koornwinderReal 2 = C (15 / 2 : ℝ) * X ^ 2 - 3 * X - C (7 / 2 : ℝ) := by
  simpa [koornwinderReal_def, map_ofNat] using
    congrArg (Polynomial.map (algebraMap ℚ ℝ)) koornwinder_two

/-- Closed form for the degree-3 algebraic Koornwinder polynomial:
`K₃(X) = 25 X³ - (15 / 2) X² - 18 X + 3 / 2`. -/
theorem koornwinder_three :
    koornwinder 3 = 25 * X ^ 3 - C (15 / 2 : ℚ) * X ^ 2 - 18 * X + C (3 / 2 : ℚ) := by
  rw [koornwinder_eq_legendre_sub_sum]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    legendre_three, legendre_two, legendre_one, legendre_zero, mul_one]
  have h3 : C (((3 : ℕ) : ℚ) ^ 2 + 1) * C (5 / 2 : ℚ) = (25 : ℚ[X]) := by
    rw [← C_mul, ← C_ofNat]; congr 1; norm_num
  have h2 : C (2 * ((2 : ℕ) : ℚ) + 1) * C (3 / 2 : ℚ) = C (15 / 2 : ℚ) := by
    rw [← C_mul]; norm_num
  have h1 : C (((3 : ℕ) : ℚ) ^ 2 + 1) * C (3 / 2 : ℚ) + C (2 * ((1 : ℕ) : ℚ) + 1) =
      (18 : ℚ[X]) := by
    rw [← C_mul, ← C_add, ← C_ofNat]; congr 1; norm_num
  have h0 : C (2 * ((2 : ℕ) : ℚ) + 1) * C (1 / 2 : ℚ) - C (2 * ((0 : ℕ) : ℚ) + 1) =
      C (3 / 2 : ℚ) := by
    rw [← C_mul, ← C_sub]; congr 1; norm_num
  linear_combination X ^ 3 * h3 - X ^ 2 * h2 - X * h1 + h0

/-- Closed form for the degree-3 real Koornwinder polynomial:
`K₃(X) = 25 X³ - (15 / 2) X² - 18 X + 3 / 2`. -/
theorem koornwinderReal_three :
    koornwinderReal 3 = 25 * X ^ 3 - C (15 / 2 : ℝ) * X ^ 2 - 18 * X + C (3 / 2 : ℝ) := by
  simpa [koornwinderReal_def, map_ofNat] using
    congrArg (Polynomial.map (algebraMap ℚ ℝ)) koornwinder_three

private theorem sum_two_mul_add_one_rat (n : ℕ) :
    ∑ i ∈ Finset.range n, (2 * (i : ℚ) + 1) = (n : ℚ) ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

/-- Right-endpoint normalization of the algebraic Koornwinder polynomial: `Kₙ(1) = 1`. -/
@[simp, grind =]
theorem eval_one_koornwinder (n : ℕ) : (koornwinder n).eval 1 = 1 := by
  rw [koornwinder_eq_legendre_sub_sum]
  simp only [eval_sub, eval_mul, eval_C, legendre_eval_one, mul_one, eval_finsetSum]
  rw [sum_two_mul_add_one_rat]
  ring

/-- Right-endpoint normalization of the real Koornwinder polynomial: `Kₙ(1) = 1`. -/
@[simp, grind =]
theorem eval_one_koornwinderReal (n : ℕ) : (koornwinderReal n).eval 1 = 1 := by
  rw [koornwinderReal_def, ← map_one (algebraMap ℚ ℝ), eval_map_apply, eval_one_koornwinder,
    map_one]

/-- Left-endpoint value of the algebraic Koornwinder polynomial:
`Kₙ(-1) = (n² + n + 1) (-1)ⁿ`. -/
@[simp, grind =]
theorem eval_neg_one_koornwinder (n : ℕ) :
    (koornwinder n).eval (-1) = ((n : ℚ) ^ 2 + n + 1) * (-1 : ℚ) ^ n := by
  rw [koornwinder_def]
  simp

/-- Left-endpoint value of the real Koornwinder polynomial:
`Kₙ(-1) = (n² + n + 1) (-1)ⁿ`. -/
@[simp, grind =]
theorem eval_neg_one_koornwinderReal (n : ℕ) :
    (koornwinderReal n).eval (-1) = ((n : ℝ) ^ 2 + n + 1) * (-1 : ℝ) ^ n := by
  have h1 : (-1 : ℝ) = algebraMap ℚ ℝ (-1) := by simp
  rw [koornwinderReal_def, h1, eval_map_apply, eval_neg_one_koornwinder]
  simp

/-- Every algebraic Koornwinder polynomial `koornwinder n` is nonzero. -/
@[simp]
theorem koornwinder_ne_zero (n : ℕ) : koornwinder n ≠ 0 := by
  intro h0
  have h1 := eval_one_koornwinder n
  rw [h0, eval_zero] at h1
  exact zero_ne_one h1

/-- Every real Koornwinder polynomial `koornwinderReal n` is nonzero. -/
@[simp]
theorem koornwinderReal_ne_zero (n : ℕ) : koornwinderReal n ≠ 0 := by
  intro h0
  have h1 := eval_one_koornwinderReal n
  rw [h0, eval_zero] at h1
  exact zero_ne_one h1

private theorem degree_sum_legendre_lt (n : ℕ) :
    (∑ i ∈ Finset.range n, C (2 * (i : ℚ) + 1) * legendre i).degree < (n : WithBot ℕ) := by
  refine lt_of_le_of_lt (degree_sum_le _ _) ?_
  refine (Finset.sup_lt_iff (WithBot.bot_lt_coe n)).mpr fun i hi ↦ ?_
  have hi_lt : i < n := Finset.mem_range.mp hi
  have hne : (2 * (i : ℚ) + 1) ≠ 0 := by positivity
  rw [degree_C_mul hne, degree_legendre]
  exact WithBot.coe_lt_coe.mpr hi_lt

/-- The degree of the algebraic Koornwinder polynomial `koornwinder n` is `n`. -/
@[simp]
theorem degree_koornwinder (n : ℕ) : (koornwinder n).degree = n := by
  have hc : ((n : ℚ) ^ 2 + 1) ≠ 0 := by positivity
  have hmain : (C ((n : ℚ) ^ 2 + 1) * legendre n).degree = (n : WithBot ℕ) := by
    rw [degree_C_mul hc, degree_legendre]
  rw [koornwinder_eq_legendre_sub_sum,
    degree_sub_eq_left_of_degree_lt (hmain ▸ degree_sum_legendre_lt n), hmain]

/-- The degree of the real Koornwinder polynomial `koornwinderReal n` is `n`. -/
@[simp]
theorem degree_koornwinderReal (n : ℕ) : (koornwinderReal n).degree = n := by
  rw [koornwinderReal_def, degree_map_eq_of_injective (RingHom.injective (algebraMap ℚ ℝ)),
    degree_koornwinder]

/-- The leading coefficient of `koornwinder n` is `(n² + 1) * (2n).choose n / 2ⁿ`. -/
theorem leadingCoeff_koornwinder (n : ℕ) :
    (koornwinder n).leadingCoeff = ((n : ℚ) ^ 2 + 1) * (((2 * n).choose n : ℚ) / 2 ^ n) := by
  have hc : ((n : ℚ) ^ 2 + 1) ≠ 0 := by positivity
  have hmain : (C ((n : ℚ) ^ 2 + 1) * legendre n).degree = (n : WithBot ℕ) := by
    rw [degree_C_mul hc, degree_legendre]
  rw [koornwinder_eq_legendre_sub_sum,
    leadingCoeff_sub_of_degree_lt (hmain ▸ degree_sum_legendre_lt n),
    leadingCoeff_mul, leadingCoeff_C, leadingCoeff_legendre]

/-- The leading coefficient of `koornwinder n` is strictly positive. -/
theorem leadingCoeff_koornwinder_pos (n : ℕ) : 0 < (koornwinder n).leadingCoeff := by
  rw [leadingCoeff_koornwinder, ← leadingCoeff_legendre]
  exact mul_pos (by positivity) (leadingCoeff_legendre_pos n)

/-- The leading coefficient of `koornwinderReal n` is `(n² + 1) * (2n).choose n / 2ⁿ`. -/
theorem leadingCoeff_koornwinderReal (n : ℕ) :
    (koornwinderReal n).leadingCoeff = ((n : ℝ) ^ 2 + 1) * (((2 * n).choose n : ℝ) / 2 ^ n) := by
  rw [koornwinderReal_def, leadingCoeff_map_of_injective (RingHom.injective (algebraMap ℚ ℝ)),
    leadingCoeff_koornwinder]
  simp

/-- The leading coefficient of `koornwinderReal n` is strictly positive. -/
theorem leadingCoeff_koornwinderReal_pos (n : ℕ) : 0 < (koornwinderReal n).leadingCoeff := by
  rw [leadingCoeff_koornwinderReal]
  exact mul_pos (by positivity)
    (div_pos (Nat.cast_pos.mpr (Nat.choose_pos (by omega))) (by positivity))

end LowDegreesAndEndpoints

section DerivativeSystem

/-- The `n × n` upper triangular transition matrix `T` expressing linear combinations of
`K₀, …, Kₙ₋₁` in the Legendre basis `P₀, …, Pₙ₋₁`:
`Tᵢⱼ = 0` for `j < i`, `Tᵢᵢ = i² + 1`, and `Tᵢⱼ = -(2i + 1)` for `j > i`. -/
def koornwinderTransMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun (i j : Fin n) ↦
    if (j : ℕ) < (i : ℕ) then 0
    else if (j : ℕ) = (i : ℕ) then (((i : ℕ) : ℝ) ^ 2 + 1)
    else -(2 * ((i : ℕ) : ℝ) + 1)

/-- Definitional equation for `Polynomial.koornwinderTransMatrix`. -/
theorem koornwinderTransMatrix_def (n : ℕ) :
    koornwinderTransMatrix n =
      Matrix.of fun (i j : Fin n) ↦
        if (j : ℕ) < (i : ℕ) then 0
        else if (j : ℕ) = (i : ℕ) then (((i : ℕ) : ℝ) ^ 2 + 1)
        else -(2 * ((i : ℕ) : ℝ) + 1) :=
  rfl

/-- Entrywise formula for `koornwinderTransMatrix n i j`. -/
@[grind =]
theorem koornwinderTransMatrix_apply (n : ℕ) (i j : Fin n) :
    koornwinderTransMatrix n i j =
      if (j : ℕ) < (i : ℕ) then 0
      else if (j : ℕ) = (i : ℕ) then (((i : ℕ) : ℝ) ^ 2 + 1)
      else -(2 * ((i : ℕ) : ℝ) + 1) :=
  rfl

/-- Entries of `koornwinderTransMatrix n` strictly below the main diagonal vanish. -/
theorem koornwinderTransMatrix_apply_of_lt {n : ℕ} {i j : Fin n} (h : j < i) :
    koornwinderTransMatrix n i j = 0 := by
  have hlt : (j : ℕ) < (i : ℕ) := h
  simp [koornwinderTransMatrix_apply, hlt]

/-- Diagonal entries of `koornwinderTransMatrix n` equal `i² + 1`. -/
@[simp, grind =]
theorem koornwinderTransMatrix_apply_self (n : ℕ) (i : Fin n) :
    koornwinderTransMatrix n i i = ((i : ℕ) : ℝ) ^ 2 + 1 := by
  simp [koornwinderTransMatrix_apply]

/-- Entries of `koornwinderTransMatrix n` strictly above the main diagonal equal `-(2i + 1)`. -/
theorem koornwinderTransMatrix_apply_of_gt {n : ℕ} {i j : Fin n} (h : i < j) :
    koornwinderTransMatrix n i j = -(2 * ((i : ℕ) : ℝ) + 1) := by
  have hnot_lt : ¬((j : ℕ) < (i : ℕ)) := Nat.not_lt.mpr (le_of_lt h)
  have hne : (j : ℕ) ≠ (i : ℕ) := ne_of_gt h
  simp [koornwinderTransMatrix_apply, hnot_lt, hne]

/-- `koornwinderTransMatrix n` is upper triangular (`BlockTriangular id`). -/
theorem blockTriangular_koornwinderTransMatrix (n : ℕ) :
    (koornwinderTransMatrix n).BlockTriangular id :=
  fun _ _ h ↦ koornwinderTransMatrix_apply_of_lt h

/-- Determinant of `koornwinderTransMatrix n`: `det T = ∏_{i=0}^{n-1} (i² + 1)`. -/
theorem det_koornwinderTransMatrix (n : ℕ) :
    (koornwinderTransMatrix n).det = ∏ i : Fin n, (((i : ℕ) : ℝ) ^ 2 + 1) := by
  rw [Matrix.det_of_isUpperTriangular (blockTriangular_koornwinderTransMatrix n)]
  simp

/-- The determinant of `koornwinderTransMatrix n` is strictly positive. -/
theorem det_koornwinderTransMatrix_pos (n : ℕ) : 0 < (koornwinderTransMatrix n).det := by
  rw [det_koornwinderTransMatrix]
  exact Finset.prod_pos fun _ _ ↦ by positivity

/-- The determinant of `koornwinderTransMatrix n` is a unit in `ℝ`. -/
theorem isUnit_det_koornwinderTransMatrix (n : ℕ) : IsUnit (koornwinderTransMatrix n).det :=
  (det_koornwinderTransMatrix_pos n).ne'.isUnit

/-- `koornwinderTransMatrix n` is invertible in `Matrix (Fin n) (Fin n) ℝ`. -/
theorem isUnit_koornwinderTransMatrix (n : ℕ) : IsUnit (koornwinderTransMatrix n) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_det_koornwinderTransMatrix n)

/-- Right-hand side vector `bₙ ∈ ℝⁿ` of the upper triangular derivative transition system
`T aₙ = bₙ`, representing the Legendre expansion coefficients of `Kₙ'(X)`. -/
noncomputable def koornwinderDerivRhs (n : ℕ) (i : Fin n) : ℝ :=
  if Even (n + (i : ℕ)) then
    -(1 / 2 : ℝ) * (2 * ((i : ℕ) : ℝ) + 1) * ((n : ℝ) + (i : ℕ) + 1) * ((n : ℝ) - (i : ℕ))
  else
    ((n : ℝ) ^ 2 + n) * (2 * ((i : ℕ) : ℝ) + 1) -
      (((i : ℕ) : ℝ) / 2) * ((n : ℝ) + (i : ℕ)) * ((n : ℝ) - (i : ℕ) + 1) -
      ((((i : ℕ) : ℝ) + 1) / 2) * ((n : ℝ) - (i : ℕ) - 1) * ((n : ℝ) + (i : ℕ) + 2)

/-- Definitional equation for `Polynomial.koornwinderDerivRhs`. -/
theorem koornwinderDerivRhs_def (n : ℕ) (i : Fin n) :
    koornwinderDerivRhs n i =
      if Even (n + (i : ℕ)) then
        -(1 / 2 : ℝ) * (2 * ((i : ℕ) : ℝ) + 1) * ((n : ℝ) + (i : ℕ) + 1) * ((n : ℝ) - (i : ℕ))
      else
        ((n : ℝ) ^ 2 + n) * (2 * ((i : ℕ) : ℝ) + 1) -
          (((i : ℕ) : ℝ) / 2) * ((n : ℝ) + (i : ℕ)) * ((n : ℝ) - (i : ℕ) + 1) -
          ((((i : ℕ) : ℝ) + 1) / 2) * ((n : ℝ) - (i : ℕ) - 1) * ((n : ℝ) + (i : ℕ) + 2) :=
  rfl

/-- Formula for `koornwinderDerivRhs n i` when `n + i` is even. -/
theorem koornwinderDerivRhs_of_even {n : ℕ} {i : Fin n} (h : Even (n + (i : ℕ))) :
    koornwinderDerivRhs n i =
      -(1 / 2 : ℝ) * (2 * ((i : ℕ) : ℝ) + 1) * ((n : ℝ) + (i : ℕ) + 1) * ((n : ℝ) - (i : ℕ)) := by
  simp only [koornwinderDerivRhs_def, h, ↓reduceIte]

/-- Unfactored formula for `koornwinderDerivRhs n i` when `n + i` is odd. -/
theorem koornwinderDerivRhs_of_odd {n : ℕ} {i : Fin n} (h : ¬Even (n + (i : ℕ))) :
    koornwinderDerivRhs n i =
      ((n : ℝ) ^ 2 + n) * (2 * ((i : ℕ) : ℝ) + 1) -
        (((i : ℕ) : ℝ) / 2) * ((n : ℝ) + (i : ℕ)) * ((n : ℝ) - (i : ℕ) + 1) -
        ((((i : ℕ) : ℝ) + 1) / 2) * ((n : ℝ) - (i : ℕ) - 1) * ((n : ℝ) + (i : ℕ) + 2) := by
  simp only [koornwinderDerivRhs_def, h, ↓reduceIte]

/-- Factored form of `koornwinderDerivRhs n i` when `n + i` is odd:
`bₙ,ᵢ = (1 / 2) (2i + 1) (n² + n + i² + i + 2)`. -/
theorem koornwinderDerivRhs_of_odd_eq {n : ℕ} {i : Fin n} (h : ¬Even (n + (i : ℕ))) :
    koornwinderDerivRhs n i =
      (1 / 2 : ℝ) * (2 * ((i : ℕ) : ℝ) + 1) *
        ((n : ℝ) ^ 2 + n + ((i : ℕ) : ℝ) ^ 2 + (i : ℕ) + 2) := by
  rw [koornwinderDerivRhs_of_odd h]
  ring

/-- Expansion coefficient vector `aₙ = T⁻¹ bₙ ∈ ℝⁿ` expressing `Kₙ'(X)` in the lower-degree
Koornwinder basis `K₀, …, Kₙ₋₁`. -/
noncomputable def koornwinderDerivCoeff (n : ℕ) : Fin n → ℝ :=
  (koornwinderTransMatrix n)⁻¹ *ᵥ koornwinderDerivRhs n

/-- Definitional equation for `Polynomial.koornwinderDerivCoeff`. -/
theorem koornwinderDerivCoeff_def (n : ℕ) :
    koornwinderDerivCoeff n = (koornwinderTransMatrix n)⁻¹ *ᵥ koornwinderDerivRhs n :=
  rfl

/-- `koornwinderDerivCoeff n` solves the upper triangular linear system `T aₙ = bₙ`. -/
theorem koornwinderTransMatrix_mulVec_koornwinderDerivCoeff (n : ℕ) :
    koornwinderTransMatrix n *ᵥ koornwinderDerivCoeff n = koornwinderDerivRhs n := by
  rw [koornwinderDerivCoeff_def, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ (isUnit_det_koornwinderTransMatrix n), Matrix.one_mulVec]

/-- Uniqueness of the solution to `koornwinderTransMatrix n *ᵥ a = koornwinderDerivRhs n`. -/
theorem eq_koornwinderDerivCoeff_of_mulVec {n : ℕ} {a : Fin n → ℝ}
    (ha : koornwinderTransMatrix n *ᵥ a = koornwinderDerivRhs n) :
    a = koornwinderDerivCoeff n := by
  rw [koornwinderDerivCoeff_def, ← ha, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ (isUnit_det_koornwinderTransMatrix n), Matrix.one_mulVec]

/-- Parity Legendre expansion of `derivative (legendre m)`:
`Pₘ'(X) = ∑_{0 ≤ i < m, m + i odd} (2i + 1) Pᵢ(X)`. -/
theorem derivative_legendre_eq_sum_odd (m : ℕ) :
    derivative (legendre m) =
      ∑ i ∈ (Finset.range m).filter (fun i ↦ Odd (m + i)), C (2 * (i : ℚ) + 1) * legendre i := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    rcases m with _ | _ | m
    · simp
    · simp [Finset.filter_singleton]
    · have hm := ih m (by omega)
      have hstep := derivative_legendre_add_two_sub_derivative_legendre m
      have hodd_iff (i : ℕ) : Odd (m + 2 + i) ↔ Odd (m + i) := by
        rw [show m + 2 + i = (m + i) + 2 by omega]
        exact ⟨fun ⟨k, hk⟩ ↦ ⟨k - 1, by omega⟩, fun ⟨k, hk⟩ ↦ ⟨k + 1, by omega⟩⟩
      have hodd_top : Odd (m + 2 + (m + 1)) := ⟨m + 1, by omega⟩
      have hnot_odd_mid : ¬Odd (m + 2 + m) := by
        rintro ⟨k, hk⟩; omega
      rw [Finset.range_add_one, Finset.filter_insert]
      simp only [hodd_top, ↓reduceIte]
      rw [Finset.sum_insert (by simp), Finset.range_add_one, Finset.filter_insert]
      simp only [hnot_odd_mid, ↓reduceIte]
      have hfilt : (Finset.range m).filter (fun i ↦ Odd (m + 2 + i)) =
          (Finset.range m).filter (fun i ↦ Odd (m + i)) :=
        Finset.filter_congr fun i _ ↦ hodd_iff i
      have hcast : C (2 * ((m + 1 : ℕ) : ℚ) + 1) = C (2 * (m : ℚ) + 3) := by
        congr 1; push_cast; ring
      rw [hfilt, ← hm, hcast]
      linear_combination hstep

private theorem sum_Ioo_odd_two_mul_add_one_aux {i n : ℕ} (hle : i + 1 ≤ n) :
    ∑ j ∈ (Finset.Ioo i n).filter (fun j ↦ Odd (j + i)), (2 * (j : ℝ) + 1) =
      if Even (n + i) then
        (1 / 2 : ℝ) * ((n : ℝ) + i + 1) * ((n : ℝ) - i)
      else
        (1 / 2 : ℝ) * ((n : ℝ) + i) * ((n : ℝ) - i - 1) := by
  induction n, hle using Nat.le_induction with
  | base =>
    have hnot : ¬Even (i + 1 + i) := by
      rw [Nat.not_even_iff_odd]; exact ⟨i, by omega⟩
    simp only [hnot, ↓reduceIte]
    have hempty : Finset.Ioo i (i + 1) = ∅ := by
      ext j
      simp only [Finset.mem_Ioo, Finset.notMem_empty, iff_false]
      omega
    rw [hempty]
    simp only [Finset.filter_empty, Finset.sum_empty]
    push_cast
    ring
  | succ n _ ih =>
    have hIoo : Finset.Ioo i (n + 1) = insert n (Finset.Ioo i n) := by
      ext j
      simp only [Finset.mem_Ioo, Finset.mem_insert]
      omega
    have hn_mem : n ∉ (Finset.Ioo i n).filter (fun j ↦ Odd (j + i)) := by simp
    rw [hIoo, Finset.filter_insert]
    by_cases hev : Even (n + i)
    · have hnot_odd : ¬Odd (n + i) := Nat.not_odd_iff_even.mpr hev
      have hnot_ev_succ : ¬Even (n + 1 + i) := by
        rcases hev with ⟨k, hk⟩
        rw [Nat.not_even_iff_odd]
        exact ⟨k, by omega⟩
      simp only [hnot_odd, ↓reduceIte, hnot_ev_succ]
      rw [ih]
      simp only [hev, ↓reduceIte]
      push_cast
      ring
    · have hodd : Odd (n + i) := Nat.not_even_iff_odd.mp hev
      have hev_succ : Even (n + 1 + i) := by
        rcases hodd with ⟨k, hk⟩
        exact ⟨k + 1, by omega⟩
      simp only [hodd, ↓reduceIte, hev_succ]
      rw [Finset.sum_insert hn_mem, ih]
      simp only [hev, ↓reduceIte]
      push_cast
      ring

private theorem sum_Ioo_odd_two_mul_add_one {n i : ℕ} (hi : i < n) :
    ∑ j ∈ (Finset.Ioo i n).filter (fun j ↦ Odd (j + i)), (2 * (j : ℝ) + 1) =
      if Even (n + i) then
        (1 / 2 : ℝ) * ((n : ℝ) + i + 1) * ((n : ℝ) - i)
      else
        (1 / 2 : ℝ) * ((n : ℝ) + i) * ((n : ℝ) - i - 1) :=
  sum_Ioo_odd_two_mul_add_one_aux (Nat.succ_le_of_lt hi)

private theorem derivative_map_legendre_eq_sum_fin {m n : ℕ} (hm : m ≤ n) :
    derivative ((legendre m).map (algebraMap ℚ ℝ)) =
      ∑ i : Fin n,
        C (if (i : ℕ) < m ∧ Odd (m + (i : ℕ)) then 2 * ((i : ℕ) : ℝ) + 1 else 0) *
          (legendre (i : ℕ)).map (algebraMap ℚ ℝ) := by
  have hmap := congrArg (Polynomial.map (algebraMap ℚ ℝ)) (derivative_legendre_eq_sum_odd m)
  rw [← derivative_map, Polynomial.map_sum, Finset.sum_filter] at hmap
  rw [hmap]
  have hsplit : ∑ i : Fin n,
      C (if (i : ℕ) < m ∧ Odd (m + (i : ℕ)) then 2 * ((i : ℕ) : ℝ) + 1 else 0) *
        (legendre (i : ℕ)).map (algebraMap ℚ ℝ) =
      ∑ i ∈ Finset.range n,
        C (if i < m ∧ Odd (m + i) then 2 * (i : ℝ) + 1 else 0) *
          (legendre i).map (algebraMap ℚ ℝ) :=
    Fin.sum_univ_eq_sum_range
      (fun i ↦ C (if i < m ∧ Odd (m + i) then 2 * (i : ℝ) + 1 else 0) *
        (legendre i).map (algebraMap ℚ ℝ)) n
  rw [hsplit, ← Finset.sum_subset (Finset.range_mono hm)]
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    have him : i < m := Finset.mem_range.mp hi
    by_cases ho : Odd (m + i) <;> simp [him, ho]
  · intro i _ hi_not
    have him : ¬(i < m) := fun h ↦ hi_not (Finset.mem_range.mpr h)
    simp [him]

/-- Legendre expansion of `derivative (koornwinderReal n)` with coefficients
`koornwinderDerivRhs n`:
`Kₙ'(X) = ∑_{i=0}^{n-1} bₙ,ᵢ Pᵢ(X)`. -/
theorem derivative_koornwinderReal_eq_sum_legendre (n : ℕ) :
    derivative (koornwinderReal n) =
      ∑ i : Fin n, C (koornwinderDerivRhs n i) * (legendre (i : ℕ)).map (algebraMap ℚ ℝ) := by
  rw [koornwinderReal_eq_legendre_sub_sum, derivative_sub, derivative_C_mul, derivative_sum]
  rw [← Fin.sum_univ_eq_sum_range
    (fun j ↦ derivative (C (2 * (j : ℝ) + 1) * (legendre j).map (algebraMap ℚ ℝ))) n]
  rw [derivative_map_legendre_eq_sum_fin (le_refl n), Finset.mul_sum]
  have hinner :
      ∑ j : Fin n, derivative (C (2 * ((j : ℕ) : ℝ) + 1) *
          (legendre (j : ℕ)).map (algebraMap ℚ ℝ)) =
        ∑ i : Fin n,
          C ((2 * ((i : ℕ) : ℝ) + 1) *
            ∑ j ∈ (Finset.Ioo (i : ℕ) n).filter (fun j ↦ Odd (j + (i : ℕ))),
              (2 * (j : ℝ) + 1)) *
            (legendre (i : ℕ)).map (algebraMap ℚ ℝ) := by
    calc
      ∑ j : Fin n, derivative (C (2 * ((j : ℕ) : ℝ) + 1) *
            (legendre (j : ℕ)).map (algebraMap ℚ ℝ))
        = ∑ j : Fin n, ∑ i : Fin n,
            C ((2 * ((j : ℕ) : ℝ) + 1) *
              (if (i : ℕ) < (j : ℕ) ∧ Odd ((j : ℕ) + (i : ℕ)) then
                2 * ((i : ℕ) : ℝ) + 1 else 0)) *
              (legendre (i : ℕ)).map (algebraMap ℚ ℝ) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [derivative_C_mul, derivative_map_legendre_eq_sum_fin (le_of_lt j.isLt),
            Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← mul_assoc, ← C_mul]
      _ = ∑ i : Fin n, (∑ j : Fin n,
            C ((2 * ((j : ℕ) : ℝ) + 1) *
              (if (i : ℕ) < (j : ℕ) ∧ Odd ((j : ℕ) + (i : ℕ)) then
                2 * ((i : ℕ) : ℝ) + 1 else 0))) *
              (legendre (i : ℕ)).map (algebraMap ℚ ℝ) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_mul]
      _ = ∑ i : Fin n,
            C ((2 * ((i : ℕ) : ℝ) + 1) *
              ∑ j ∈ (Finset.Ioo (i : ℕ) n).filter (fun j ↦ Odd (j + (i : ℕ))),
                (2 * (j : ℝ) + 1)) *
              (legendre (i : ℕ)).map (algebraMap ℚ ℝ) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          congr 1
          rw [← map_sum, Fin.sum_univ_eq_sum_range
              (fun j ↦ (2 * (j : ℝ) + 1) *
                if (i : ℕ) < j ∧ Odd (j + (i : ℕ)) then 2 * ((i : ℕ) : ℝ) + 1 else 0) n,
            Finset.mul_sum, Finset.sum_filter]
          congr 1
          rw [← Finset.sum_subset (fun j hj ↦ Finset.mem_range.mpr (Finset.mem_Ioo.mp hj).2)]
          · refine Finset.sum_congr rfl fun j hj ↦ ?_
            have hij : (i : ℕ) < j := (Finset.mem_Ioo.mp hj).1
            by_cases ho : Odd (j + (i : ℕ)) <;> simp [hij, ho, mul_comm]
          · intro j hj hj_not
            have hij : ¬((i : ℕ) < j) := fun h ↦
              hj_not (Finset.mem_Ioo.mpr ⟨h, Finset.mem_range.mp hj⟩)
            simp [hij]
  rw [hinner, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← mul_assoc, ← C_mul, ← sub_mul, ← C_sub]
  congr 2
  simp only [i.isLt, true_and]
  rw [sum_Ioo_odd_two_mul_add_one i.isLt]
  by_cases hev : Even (n + (i : ℕ))
  · have hno : ¬Odd (n + (i : ℕ)) := Nat.not_odd_iff_even.mpr hev
    simp only [hno, hev, ↓reduceIte, koornwinderDerivRhs_of_even hev]
    ring
  · have ho : Odd (n + (i : ℕ)) := Nat.not_even_iff_odd.mp hev
    simp only [ho, hev, ↓reduceIte, koornwinderDerivRhs_of_odd_eq hev]
    ring

/-- Change-of-basis identity expressing any linear combination of `K₀, …, Kₙ₋₁` in the Legendre
basis `P₀, …, Pₙ₋₁` via multiplication by `koornwinderTransMatrix n`. -/
theorem sum_C_mul_koornwinderReal_eq_sum_legendre (n : ℕ) (a : Fin n → ℝ) :
    ∑ k : Fin n, C (a k) * koornwinderReal (k : ℕ) =
      ∑ i : Fin n,
        C ((koornwinderTransMatrix n *ᵥ a) i) * (legendre (i : ℕ)).map (algebraMap ℚ ℝ) := by
  have hK (k : Fin n) :
      koornwinderReal (k : ℕ) =
        ∑ i : Fin n,
          C (koornwinderTransMatrix n i k) * (legendre (i : ℕ)).map (algebraMap ℚ ℝ) := by
    rw [koornwinderReal_eq_legendre_sub_sum]
    have hsum :
        ∑ i : Fin n,
            C (koornwinderTransMatrix n i k) * (legendre (i : ℕ)).map (algebraMap ℚ ℝ) =
          ∑ i ∈ Finset.range n,
            C (if (k : ℕ) < i then 0
              else if (k : ℕ) = i then ((i : ℝ) ^ 2 + 1)
              else -(2 * (i : ℝ) + 1)) * (legendre i).map (algebraMap ℚ ℝ) :=
      Fin.sum_univ_eq_sum_range
        (fun i ↦ C (if (k : ℕ) < i then 0
          else if (k : ℕ) = i then ((i : ℝ) ^ 2 + 1)
          else -(2 * (i : ℝ) + 1)) * (legendre i).map (algebraMap ℚ ℝ)) n
    rw [hsum]
    have hk_le : (k : ℕ) + 1 ≤ n := k.isLt
    rw [← Finset.sum_subset (Finset.range_mono hk_le)]
    · rw [Finset.sum_range_succ]
      simp only [lt_irrefl, ↓reduceIte, add_comm (∑ _ ∈ Finset.range (k : ℕ), _)]
      rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
      congr 1
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hik : i < (k : ℕ) := Finset.mem_range.mp hi
      have hnot_lt : ¬((k : ℕ) < i) := Nat.not_lt.mpr (le_of_lt hik)
      have hne : (k : ℕ) ≠ i := ne_of_gt hik
      simp only [hnot_lt, hne, ↓reduceIte, map_neg, map_add, map_mul, map_ofNat, map_natCast,
        map_one]
      ring
    · intro i _ hi_not
      have hki : (k : ℕ) < i := by
        have : ¬(i < (k : ℕ) + 1) := fun h ↦ hi_not (Finset.mem_range.mpr h)
        omega
      simp [hki]
  calc
    ∑ k : Fin n, C (a k) * koornwinderReal (k : ℕ)
      = ∑ k : Fin n, ∑ i : Fin n,
          C (koornwinderTransMatrix n i k * a k) *
            (legendre (i : ℕ)).map (algebraMap ℚ ℝ) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [hK k, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← mul_assoc, ← C_mul, mul_comm (a k)]
    _ = ∑ i : Fin n, (∑ k : Fin n, C (koornwinderTransMatrix n i k * a k)) *
          (legendre (i : ℕ)).map (algebraMap ℚ ℝ) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_mul]
    _ = ∑ i : Fin n,
          C ((koornwinderTransMatrix n *ᵥ a) i) * (legendre (i : ℕ)).map (algebraMap ℚ ℝ) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← map_sum, Matrix.mulVec, dotProduct]

/-- **Koornwinder Derivative Expansion Theorem** (formal polynomial form):
`Kₙ'(X) = ∑_{k=0}^{n-1} aₙ,ₖ Kₖ(X)` in `ℝ[X]`, where `aₙ = koornwinderDerivCoeff n`. -/
theorem derivative_koornwinderReal_eq_sum (n : ℕ) :
    derivative (koornwinderReal n) =
      ∑ k : Fin n, C (koornwinderDerivCoeff n k) * koornwinderReal (k : ℕ) := by
  rw [sum_C_mul_koornwinderReal_eq_sum_legendre,
    koornwinderTransMatrix_mulVec_koornwinderDerivCoeff,
    derivative_koornwinderReal_eq_sum_legendre]

/-- Pointwise `HasDerivAt` form of the Koornwinder derivative expansion on `ℝ`. -/
theorem hasDerivAt_eval_koornwinderReal (n : ℕ) (s : ℝ) :
    HasDerivAt (fun t ↦ (koornwinderReal n).eval t)
      (∑ k : Fin n, koornwinderDerivCoeff n k * (koornwinderReal (k : ℕ)).eval s) s := by
  have hd := (koornwinderReal n).hasDerivAt s
  rw [derivative_koornwinderReal_eq_sum, eval_finsetSum] at hd
  simpa using hd

/-- Pointwise `deriv` form of the Koornwinder derivative expansion on `ℝ`. -/
theorem deriv_eval_koornwinderReal (n : ℕ) (s : ℝ) :
    deriv (fun t ↦ (koornwinderReal n).eval t) s =
      ∑ k : Fin n, koornwinderDerivCoeff n k * (koornwinderReal (k : ℕ)).eval s :=
  (hasDerivAt_eval_koornwinderReal n s).deriv

private theorem koornwinderDerivCoeff_eq_of_forall {n : ℕ} {v : Fin n → ℝ}
    (hv : ∀ i : Fin n,
      ∑ j : Fin n, koornwinderTransMatrix n i j * v j = koornwinderDerivRhs n i) :
    koornwinderDerivCoeff n = v :=
  (eq_koornwinderDerivCoeff_of_mulVec (funext hv)).symm

/-- Closed-form derivative expansion coefficient vector for `n = 1`: `a₁ = ![2]`. -/
theorem koornwinderDerivCoeff_one : koornwinderDerivCoeff 1 = ![2] := by
  refine koornwinderDerivCoeff_eq_of_forall fun i ↦ ?_
  fin_cases i
  simp only [Fin.sum_univ_one, Fin.isValue, Fin.val_zero, koornwinderTransMatrix_apply,
    koornwinderDerivRhs_def, Nat.even_iff]
  norm_num

/-- Closed-form derivative expansion coefficient vector for `n = 2`: `a₂ = ![9 / 2, 15 / 2]`. -/
theorem koornwinderDerivCoeff_two : koornwinderDerivCoeff 2 = ![9 / 2, 15 / 2] := by
  refine koornwinderDerivCoeff_eq_of_forall fun i ↦ ?_
  fin_cases i <;>
    simp only [Fin.sum_univ_two, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.val_zero, Fin.val_one,
      Matrix.cons_val_zero, Matrix.cons_val_one, koornwinderTransMatrix_apply,
      koornwinderDerivRhs_def, Nat.even_iff] <;>
    norm_num

/-- Closed-form derivative expansion coefficient vector for `n = 3`:
`a₃ = ![49 / 2, 15 / 2, 10]`. -/
theorem koornwinderDerivCoeff_three :
    koornwinderDerivCoeff 3 = ![49 / 2, 15 / 2, 10] := by
  refine koornwinderDerivCoeff_eq_of_forall fun i ↦ ?_
  fin_cases i <;>
    simp only [Fin.sum_univ_three, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.val_zero,
      Fin.val_one, Fin.val_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Nat.succ_eq_add_one, Nat.reduceAdd, koornwinderTransMatrix_apply, koornwinderDerivRhs_def,
      Nat.even_iff] <;>
    norm_num

/-- Closed-form derivative expansion coefficient vector for `n = 4`:
`a₄ = ![50, 216 / 5, 49 / 10, 119 / 10]`. -/
theorem koornwinderDerivCoeff_four :
    koornwinderDerivCoeff 4 = ![50, 216 / 5, 49 / 10, 119 / 10] := by
  refine koornwinderDerivCoeff_eq_of_forall fun i ↦ ?_
  fin_cases i <;>
    simp only [Fin.sum_univ_four, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.val_zero,
      Fin.val_one, Fin.val_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Nat.succ_eq_add_one, Nat.reduceAdd, koornwinderTransMatrix_apply,
      koornwinderDerivRhs_def, Nat.even_iff] <;>
    norm_num

/-- Closed-form derivative expansion coefficient vector for `n = 5`:
`a₅ = ![128, 294 / 5, 361 / 10, 567 / 170, 234 / 17]`. -/
theorem koornwinderDerivCoeff_five :
    koornwinderDerivCoeff 5 = ![128, 294 / 5, 361 / 10, 567 / 170, 234 / 17] := by
  refine koornwinderDerivCoeff_eq_of_forall fun i ↦ ?_
  fin_cases i <;>
    simp only [Fin.sum_univ_five, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.val_zero,
      Fin.val_one, Fin.val_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.cons_val_four, Nat.succ_eq_add_one, Nat.reduceAdd,
      koornwinderTransMatrix_apply, koornwinderDerivRhs_def, Nat.even_iff] <;>
    norm_num

/-- Sharpness of the sign convention in `koornwinderDerivRhs`: flipping the sign of the even-parity
entry `koornwinderDerivRhs 2 0` yields a coefficient vector whose Koornwinder combination does not
equal `derivative (koornwinderReal 2)`. -/
theorem sum_koornwinderReal_flip_sign_ne_derivative_two :
    ∑ k : Fin 2,
        C (((koornwinderTransMatrix 2)⁻¹ *ᵥ
          ![-koornwinderDerivRhs 2 0, koornwinderDerivRhs 2 1]) k) *
          koornwinderReal (k : ℕ) ≠
      derivative (koornwinderReal 2) := by
  set bFlip : Fin 2 → ℝ := ![-koornwinderDerivRhs 2 0, koornwinderDerivRhs 2 1]
  set aFlip : Fin 2 → ℝ := (koornwinderTransMatrix 2)⁻¹ *ᵥ bFlip
  intro heq
  have hmul : koornwinderTransMatrix 2 *ᵥ aFlip = bFlip := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_det_koornwinderTransMatrix 2),
      Matrix.one_mulVec]
  rw [sum_C_mul_koornwinderReal_eq_sum_legendre, hmul,
    derivative_koornwinderReal_eq_sum_legendre] at heq
  have hev := congrArg (eval (1 : ℝ)) heq
  simp only [Fin.sum_univ_two, Fin.isValue, eval_add, eval_mul, eval_C, eval_map_algebraMap,
    aeval_one_legendre, mul_one, bFlip, Matrix.cons_val_zero, Matrix.cons_val_one,
    koornwinderDerivRhs_def, Fin.val_zero, Fin.val_one, Nat.even_iff] at hev
  norm_num at hev

end DerivativeSystem

end Polynomial
