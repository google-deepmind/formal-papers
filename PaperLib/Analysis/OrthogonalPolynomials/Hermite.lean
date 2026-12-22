module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.RingTheory.Polynomial.Hermite.Basic
public import TauCeti.RingTheory.Polynomial.Hermite.Derivative

import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Tactic.LinearCombination

/-!
# Physicists' Hermite Polynomials

This module defines the physicists' Hermite polynomials `PaperLib.Polynomial.physicistsHermite : ℕ →
ℤ[X]`
and develops their algebraic, differential, parity, evaluation, coefficient, and rescaling API
over Mathlib's `Polynomial.hermite` and `TauCeti.RingTheory.Polynomial.Hermite.Derivative`.

1. **Definition and recurrence**: $H_0 = 1$, $H_1 = 2X$, and
   $H_{n+2} = 2X H_{n+1} - 2(n+1) H_n$.
2. **Derivatives, generating step, and ODE**: $H'_{n+1} = 2(n+1) H_n$, iterated lowering,
   $H_{n+1} = 2X H_n - H'_n$, and $H''_n - 2X H'_n + 2n H_n = 0$ in `ℤ[X]` and under `aeval`.
3. **Degree and leading coefficient**: `degree = n` and `leadingCoeff = 2 ^ n`, plus scalar maps.
4. **Parity, zero evaluations, and arbitrary-ring recurrence**: $H_n(-x) = (-1)^n H_n(x)$,
   closed-form values at `0`, and `aeval` recurrences over any ring `R`.
5. **Bridge to `Polynomial.hermite`**: over any commutative ring `R` with `a ^ 2 = 2`,
   $H_n(x) = a^n He_n(ax)$, specialized over `ℝ` ($a = \sqrt{2}$) with its inverse.
6. **Coefficients and closed-form sums**: odd-even vanishing, explicit double-factorial
   coefficients, polynomial sum expansion, and characteristic-zero factorial expansion.

## Main declarations

* `PaperLib.Polynomial.physicistsHermite`, `PaperLib.Polynomial.physicistsHermite_def`,
  `PaperLib.Polynomial.physicistsHermite_zero`, `PaperLib.Polynomial.physicistsHermite_one`,
  `PaperLib.Polynomial.physicistsHermite_two`, `PaperLib.Polynomial.physicistsHermite_three`,
  `PaperLib.Polynomial.physicistsHermite_four`, `PaperLib.Polynomial.physicistsHermite_add_two`,
  `PaperLib.Polynomial.physicistsHermite_succ`.
* `PaperLib.Polynomial.derivative_physicistsHermite_succ`,
  `PaperLib.Polynomial.derivative_physicistsHermite`,
  `PaperLib.Polynomial.iterate_derivative_physicistsHermite`,
  `PaperLib.Polynomial.physicistsHermite_succ_eq_two_mul_X_sub_derivative`,
  `PaperLib.Polynomial.physicistsHermite_eq_iterate`, `PaperLib.Polynomial.physicistsHermite_ode`,
  `PaperLib.Polynomial.aeval_physicistsHermite_ode`.
* `PaperLib.Polynomial.degree_physicistsHermite`, `PaperLib.Polynomial.natDegree_physicistsHermite`,
  `PaperLib.Polynomial.leadingCoeff_physicistsHermite`,
  `PaperLib.Polynomial.coeff_physicistsHermite_self`,
  `PaperLib.Polynomial.coeff_physicistsHermite_of_lt`,
  `PaperLib.Polynomial.physicistsHermite_ne_zero`,
  `PaperLib.Polynomial.degree_map_physicistsHermite`,
  `PaperLib.Polynomial.natDegree_map_physicistsHermite`,
  `PaperLib.Polynomial.leadingCoeff_map_physicistsHermite`.
* `PaperLib.Polynomial.physicistsHermite_comp_neg_X`,
  `PaperLib.Polynomial.physicistsHermite_aeval_neg`,
  `PaperLib.Polynomial.aeval_physicistsHermite_zero`,
  `PaperLib.Polynomial.aeval_physicistsHermite_one`,
  `PaperLib.Polynomial.aeval_physicistsHermite_two`,
  `PaperLib.Polynomial.aeval_physicistsHermite_three`,
  `PaperLib.Polynomial.aeval_physicistsHermite_add_two`,
  `PaperLib.Polynomial.aeval_physicistsHermite_succ`,
  `PaperLib.Polynomial.coeff_physicistsHermite_zero_two_mul`,
  `PaperLib.Polynomial.coeff_physicistsHermite_zero_two_mul_add_one`,
  `PaperLib.Polynomial.aeval_zero_physicistsHermite_two_mul`,
  `PaperLib.Polynomial.aeval_zero_physicistsHermite_two_mul_add_one`,
  `PaperLib.Polynomial.aeval_zero_physicistsHermite_of_odd`,
  `PaperLib.Polynomial.aeval_zero_physicistsHermite`.
* `PaperLib.Polynomial.physicistsHermite_map_eq_hermite_comp`,
  `PaperLib.Polynomial.aeval_physicistsHermite_eq_hermite`,
  `PaperLib.Polynomial.hermite_map_eq_physicistsHermite_comp`,
  `PaperLib.Polynomial.aeval_hermite_eq_physicistsHermite`,
  `PaperLib.Polynomial.aeval_physicistsHermite_eq_hermite_real`,
  `PaperLib.Polynomial.aeval_hermite_eq_physicistsHermite_real`.
* `PaperLib.Polynomial.coeff_physicistsHermite_succ_zero`,
  `PaperLib.Polynomial.coeff_physicistsHermite_succ_succ`,
  `PaperLib.Polynomial.coeff_physicistsHermite_of_odd_add`,
  `PaperLib.Polynomial.coeff_physicistsHermite_of_even_add_eq_hermite`,
  `PaperLib.Polynomial.coeff_physicistsHermite_explicit`,
  `PaperLib.Polynomial.coeff_physicistsHermite_of_even_add`,
  `PaperLib.Polynomial.coeff_physicistsHermite`,
  `PaperLib.Polynomial.physicistsHermite_eq_sum_range`,
  `PaperLib.Polynomial.aeval_physicistsHermite_eq_sum_range`,
  `PaperLib.Polynomial.aeval_physicistsHermite_eq_sum_range_div`.
-/

public section

noncomputable section

open Polynomial
namespace PaperLib.Polynomial

open scoped Nat

/-! ### 1. Definition and Three-Term Recurrence -/

/-- The `n`-th physicists' Hermite polynomial `Hₙ ∈ ℤ[X]`, defined recursively by `H₀ = 1`,
`H₁ = 2X`, and `H_{n+2} = 2X · H_{n+1} - 2(n + 1) · Hₙ`. -/
@[expose] def physicistsHermite : ℕ → ℤ[X]
  | 0 => 1
  | 1 => 2 * X
  | n + 2 => 2 * X * physicistsHermite (n + 1) - (2 * (n + 1) : ℤ) • physicistsHermite n

/-- Defining recursive characterization of `physicistsHermite`. -/
theorem physicistsHermite_def (n : ℕ) :
    physicistsHermite n = match n with
      | 0 => 1
      | 1 => 2 * X
      | k + 2 => 2 * X * physicistsHermite (k + 1) - (2 * (k + 1) : ℤ) • physicistsHermite k := by
  cases n with | zero => rfl | succ k => cases k <;> rfl

/-- The zeroth physicists' Hermite polynomial is `1`. -/
@[simp, grind =] theorem physicistsHermite_zero : physicistsHermite 0 = 1 := rfl

/-- The first physicists' Hermite polynomial is `2 * X`. -/
@[simp, grind =] theorem physicistsHermite_one : physicistsHermite 1 = 2 * X := rfl

/-- Three-term recurrence for the physicists' Hermite polynomials:
`H_{n+2} = 2X · H_{n+1} - 2(n + 1) · Hₙ`. -/
@[simp] theorem physicistsHermite_add_two (n : ℕ) :
    physicistsHermite (n + 2) =
      2 * X * physicistsHermite (n + 1) - (2 * (n + 1) : ℤ) • physicistsHermite n := rfl

/-- Index-shifted three-term recurrence `H_{n+1} = 2X · Hₙ - 2n · H_{n-1}`, valid for all
`n : ℕ` (the `n = 0` term vanishes via `2 * 0 = 0`). -/
theorem physicistsHermite_succ (n : ℕ) :
    physicistsHermite (n + 1) =
      2 * X * physicistsHermite n - (2 * n : ℤ) • physicistsHermite (n - 1) := by
  cases n with | zero => simp | succ n => simp

/-- Explicit formula for the second physicists' Hermite polynomial: `H₂ = 4X² - 2`. -/
theorem physicistsHermite_two : physicistsHermite 2 = 4 * X ^ 2 - 2 := by
  rw [physicistsHermite_add_two 0, physicistsHermite_one, physicistsHermite_zero]
  simp only [Nat.cast_zero, zero_add, mul_one, zsmul_eq_mul, Int.cast_ofNat]; ring

/-- Explicit formula for the third physicists' Hermite polynomial: `H₃ = 8X³ - 12X`. -/
theorem physicistsHermite_three : physicistsHermite 3 = 8 * X ^ 3 - 12 * X := by
  rw [physicistsHermite_add_two 1, physicistsHermite_two, physicistsHermite_one]
  simp only [Nat.cast_one, one_add_one_eq_two, zsmul_eq_mul, Int.cast_mul, Int.cast_ofNat]; ring

/-- Explicit formula for the fourth physicists' Hermite polynomial: `H₄ = 16X⁴ - 48X² + 12`. -/
theorem physicistsHermite_four : physicistsHermite 4 = 16 * X ^ 4 - 48 * X ^ 2 + 12 := by
  rw [physicistsHermite_add_two 2, physicistsHermite_three, physicistsHermite_two]
  simp only [Nat.cast_ofNat, zsmul_eq_mul, Int.cast_mul, Int.cast_ofNat]; ring

/-! ### 2. Derivatives, Generating Step, and Differential Equation -/

/-- Lowering derivative identity for physicists' Hermite polynomials:
`H'_{n+1} = 2(n + 1) · Hₙ`.

Not tagged `@[simp]` because its left-hand side is normalized by
`PaperLib.Polynomial.derivative_physicistsHermite`. -/
theorem derivative_physicistsHermite_succ (n : ℕ) :
    derivative (physicistsHermite (n + 1)) = (2 * (n + 1) : ℤ) • physicistsHermite n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => rw [physicistsHermite_two, physicistsHermite_one]; simp [zsmul_eq_mul]
  | more n ih1 ih2 =>
    rw [physicistsHermite_add_two (n + 1), derivative_sub, derivative_mul, derivative_mul,
      derivative_ofNat, zero_mul, derivative_X, mul_one, zero_add, ih2, derivative_smul, ih1]
    simp only [zsmul_eq_mul, Int.cast_mul, Int.cast_ofNat, Nat.cast_add, Nat.cast_one,
      physicistsHermite_add_two n]
    push_cast; ring

/-- Lowering derivative identity at index `n`: `H'ₙ = 2n · H_{n-1}`. -/
@[simp]
theorem derivative_physicistsHermite (n : ℕ) :
    derivative (physicistsHermite n) = (2 * n : ℤ) • physicistsHermite (n - 1) := by
  cases n with | zero => simp | succ n => simpa using derivative_physicistsHermite_succ n

/-- Iterated lowering identity: the `k`-th derivative of `Hₙ` is `2ᵏ · n.descFactorial k · H_{n-k}`.
For `k > n` both sides vanish via `n.descFactorial k = 0`. -/
@[simp]
theorem iterate_derivative_physicistsHermite (n k : ℕ) :
    derivative^[k] (physicistsHermite n) =
      (2 ^ k * n.descFactorial k : ℤ) • physicistsHermite (n - k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, derivative_smul, derivative_physicistsHermite,
      smul_smul, Nat.descFactorial_succ, Nat.sub_sub]
    congr 1; push_cast; ring

/-- Differential generating step for the physicists' Hermite polynomials:
`H_{n+1} = 2X · Hₙ - H'ₙ`. -/
theorem physicistsHermite_succ_eq_two_mul_X_sub_derivative (n : ℕ) :
    physicistsHermite (n + 1) =
      2 * X * physicistsHermite n - derivative (physicistsHermite n) := by
  rw [physicistsHermite_succ, derivative_physicistsHermite]

/-- Iterated differential-operator representation of `physicistsHermite n`:
`Hₙ = (p ↦ 2X · p - p')^[n] 1`. -/
theorem physicistsHermite_eq_iterate (n : ℕ) :
    physicistsHermite n = (fun p : ℤ[X] ↦ 2 * X * p - derivative p)^[n] 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ← ih, physicistsHermite_succ_eq_two_mul_X_sub_derivative]

/-- The physicists' Hermite differential equation in `ℤ[X]`:
`H''ₙ - 2X · H'ₙ + 2n · Hₙ = 0`. -/
theorem physicistsHermite_ode (n : ℕ) :
    derivative^[2] (physicistsHermite n) - 2 * X * derivative (physicistsHermite n) +
      (2 * n : ℤ) • physicistsHermite n = 0 := by
  cases n with
  | zero => simp
  | succ m =>
    have hstep := physicistsHermite_succ_eq_two_mul_X_sub_derivative m
    have hder := derivative_physicistsHermite_succ m
    have hder2 : derivative^[2] (physicistsHermite (m + 1)) =
        (2 * (m + 1) : ℤ) • derivative (physicistsHermite m) := by
      rw [Function.iterate_succ_apply', Function.iterate_one, hder, derivative_smul]
    rw [hder2, hder]
    simp only [zsmul_eq_mul, Int.cast_mul, Int.cast_ofNat]
    push_cast; linear_combination (2 * ((m : ℤ[X]) + 1)) * hstep

/-- The physicists' Hermite differential equation evaluated via `aeval x` over any ring `R`:
`(H''ₙ)(x) - 2x · (H'ₙ)(x) + 2n · Hₙ(x) = 0`. -/
theorem aeval_physicistsHermite_ode {R : Type*} [Ring R] (n : ℕ) (x : R) :
    aeval x (derivative^[2] (physicistsHermite n)) -
      2 * x * aeval x (derivative (physicistsHermite n)) +
      2 * (n : R) * aeval x (physicistsHermite n) = 0 := by
  have h := congrArg (aeval x) (physicistsHermite_ode n)
  rw [map_zero, map_add, map_sub, map_mul, map_mul, map_ofNat, aeval_X, map_zsmul,
    zsmul_eq_mul] at h
  simpa [mul_assoc] using h

/-! ### 3. Degree, Leading Coefficient, and Nonvanishing -/

/-- Every physicists' Hermite polynomial `Hₙ ∈ ℤ[X]` has degree `n`. -/
@[simp]
theorem degree_physicistsHermite (n : ℕ) : (physicistsHermite n).degree = n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one =>
    rw [physicistsHermite_one, ← C_ofNat, degree_C_mul_X (by decide : (2 : ℤ) ≠ 0)]; norm_cast
  | more n ih1 ih2 =>
    have hdeg : (2 * X * physicistsHermite (n + 1)).degree = ↑(n + 2) := by
      rw [mul_assoc, ← C_ofNat, degree_C_mul (by decide : (2 : ℤ) ≠ 0), mul_comm X,
        degree_mul_X, ih2]
      norm_cast
    have hlt : ((2 * (n + 1) : ℤ) • physicistsHermite n).degree <
        (2 * X * physicistsHermite (n + 1)).degree := by
      rw [hdeg]
      refine lt_of_le_of_lt (degree_smul_le _ _) ?_
      rw [ih1]; norm_cast; omega
    rw [physicistsHermite_add_two, degree_sub_eq_left_of_degree_lt hlt, hdeg]

/-- Every physicists' Hermite polynomial `Hₙ ∈ ℤ[X]` has `natDegree` equal to `n`. -/
@[simp]
theorem natDegree_physicistsHermite (n : ℕ) : (physicistsHermite n).natDegree = n :=
  natDegree_eq_of_degree_eq_some (degree_physicistsHermite n)

/-- The leading coefficient of `physicistsHermite n` is `2 ^ n`. -/
@[simp]
theorem leadingCoeff_physicistsHermite (n : ℕ) :
    (physicistsHermite n).leadingCoeff = 2 ^ n := by
  have h2 : (2 : ℤ[X]).leadingCoeff = 2 := by rw [← C_ofNat, leadingCoeff_C]
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp [h2]
  | more n _ ih2 =>
    have hlt : ((2 * (n + 1) : ℤ) • physicistsHermite n).degree <
        (2 * X * physicistsHermite (n + 1)).degree := by
      rw [mul_assoc, ← C_ofNat, degree_C_mul (by decide : (2 : ℤ) ≠ 0), mul_comm X,
        degree_mul_X, degree_physicistsHermite]
      refine lt_of_le_of_lt (degree_smul_le _ _) ?_
      rw [degree_physicistsHermite]; norm_cast; omega
    rw [physicistsHermite_add_two, leadingCoeff_sub_of_degree_lt hlt, leadingCoeff_mul,
      leadingCoeff_mul, h2, leadingCoeff_X, mul_one, ih2]
    ring

/-- The `n`-th coefficient of `physicistsHermite n` is `2 ^ n`. -/
@[simp]
theorem coeff_physicistsHermite_self (n : ℕ) : (physicistsHermite n).coeff n = 2 ^ n := by
  rw [← leadingCoeff_physicistsHermite n, leadingCoeff, natDegree_physicistsHermite]

/-- Coefficients of `physicistsHermite n` vanish strictly above degree `n`. -/
theorem coeff_physicistsHermite_of_lt {n k : ℕ} (hnk : n < k) :
    (physicistsHermite n).coeff k = 0 :=
  coeff_eq_zero_of_degree_lt ((degree_physicistsHermite n).trans_lt (Nat.cast_lt.mpr hnk))

/-- No physicists' Hermite polynomial `Hₙ ∈ ℤ[X]` is zero. -/
theorem physicistsHermite_ne_zero (n : ℕ) : physicistsHermite n ≠ 0 :=
  (physicistsHermite n).degree_ne_bot.mp (by simp)

/-- Over any ring `R` with `(2 : R) ^ n ≠ 0`, `physicistsHermite n` mapped to `R[X]`
retains degree `n`. -/
theorem degree_map_physicistsHermite {R : Type*} [Ring R] {n : ℕ} (h2 : (2 : R) ^ n ≠ 0) :
    ((physicistsHermite n).map (Int.castRingHom R)).degree = n := by
  refine degree_eq_of_le_of_coeff_ne_zero (degree_map_le.trans (degree_physicistsHermite n).le) ?_
  rw [coeff_map, coeff_physicistsHermite_self]
  simpa using h2

/-- Over any ring `R` with `(2 : R) ^ n ≠ 0`, `physicistsHermite n` mapped to `R[X]`
retains `natDegree` equal to `n`. -/
theorem natDegree_map_physicistsHermite {R : Type*} [Ring R] {n : ℕ} (h2 : (2 : R) ^ n ≠ 0) :
    ((physicistsHermite n).map (Int.castRingHom R)).natDegree = n :=
  natDegree_eq_of_degree_eq_some (degree_map_physicistsHermite h2)

/-- Over any ring `R` with `(2 : R) ^ n ≠ 0`, `physicistsHermite n` mapped to `R[X]`
has leading coefficient `2 ^ n`. -/
theorem leadingCoeff_map_physicistsHermite {R : Type*} [Ring R] {n : ℕ} (h2 : (2 : R) ^ n ≠ 0) :
    ((physicistsHermite n).map (Int.castRingHom R)).leadingCoeff = 2 ^ n := by
  rw [leadingCoeff, natDegree_map_physicistsHermite h2, coeff_map, coeff_physicistsHermite_self]
  simp

/-! ### 4. Parity, Zero Evaluations, and Arbitrary-Ring Recurrence -/

/-- Parity of `physicistsHermite` as a polynomial identity in `ℤ[X]`:
`Hₙ(-X) = (-1)ⁿ · Hₙ(X)`. -/
theorem physicistsHermite_comp_neg_X (n : ℕ) :
    (physicistsHermite n).comp (-X) = (-1) ^ n * physicistsHermite n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih1 ih2 =>
    rw [physicistsHermite_add_two, zsmul_eq_mul, sub_comp, mul_comp, mul_comp, mul_comp,
      ofNat_comp, X_comp, intCast_comp, ih1, ih2]
    simp only [Int.cast_mul, Int.cast_ofNat, pow_add, pow_one]
    push_cast; ring

/-- **Parity of physicists' Hermite polynomials.** `Hₙ(-x) = (-1)ⁿ Hₙ(x)` in any ring `R`. -/
@[simp]
theorem physicistsHermite_aeval_neg {R : Type*} [Ring R] (n : ℕ) (x : R) :
    aeval (-x) (physicistsHermite n) = (-1) ^ n * aeval x (physicistsHermite n) := by
  have hx : aeval x (-X : ℤ[X]) = -x := by simp
  rw [← hx, ← aeval_comp, physicistsHermite_comp_neg_X, map_mul, map_pow, map_neg, map_one]

/-- Evaluation of `physicistsHermite 0` at `x : R` is `1`. -/
theorem aeval_physicistsHermite_zero {R : Type*} [Ring R] (x : R) :
    aeval x (physicistsHermite 0) = 1 := by simp

/-- Evaluation of `physicistsHermite 1` at `x : R` is `2 * x`. -/
theorem aeval_physicistsHermite_one {R : Type*} [Ring R] (x : R) :
    aeval x (physicistsHermite 1) = 2 * x := by simp [map_ofNat]

/-- Evaluation of `physicistsHermite 2` at `x : R` is `4 * x ^ 2 - 2`. -/
theorem aeval_physicistsHermite_two {R : Type*} [Ring R] (x : R) :
    aeval x (physicistsHermite 2) = 4 * x ^ 2 - 2 := by
  rw [physicistsHermite_two]; simp [map_ofNat]

/-- Evaluation of `physicistsHermite 3` at `x : R` is `8 * x ^ 3 - 12 * x`. -/
theorem aeval_physicistsHermite_three {R : Type*} [Ring R] (x : R) :
    aeval x (physicistsHermite 3) = 8 * x ^ 3 - 12 * x := by
  rw [physicistsHermite_three]; simp [map_ofNat]

/-- Three-term recurrence for `physicistsHermite` evaluated at `x` in any ring `R`:
`H_{n+2}(x) = 2x · H_{n+1}(x) - 2(n + 1) · Hₙ(x)`. -/
theorem aeval_physicistsHermite_add_two {R : Type*} [Ring R] (n : ℕ) (x : R) :
    aeval x (physicistsHermite (n + 2)) =
      2 * x * aeval x (physicistsHermite (n + 1)) -
        2 * ((n : R) + 1) * aeval x (physicistsHermite n) := by
  rw [physicistsHermite_add_two, map_sub, map_mul, map_mul, map_ofNat, aeval_X, map_zsmul,
    zsmul_eq_mul]
  push_cast; rfl

/-- Index-shifted three-term recurrence for `physicistsHermite` evaluated at `x` in any ring `R`:
`H_{n+1}(x) = 2x · Hₙ(x) - 2n · H_{n-1}(x)`, valid for all `n : ℕ`. -/
theorem aeval_physicistsHermite_succ {R : Type*} [Ring R] (n : ℕ) (x : R) :
    aeval x (physicistsHermite (n + 1)) =
      2 * x * aeval x (physicistsHermite n) -
        2 * (n : R) * aeval x (physicistsHermite (n - 1)) := by
  cases n with
  | zero => simp [map_ofNat]
  | succ n => simpa [Nat.cast_add, Nat.cast_one] using aeval_physicistsHermite_add_two n x

private lemma coeff_two_mul_X_mul_zero (p : ℤ[X]) : (2 * X * p).coeff 0 = 0 := by
  rw [show 2 * X * p = (2 * p) * X by ring, coeff_mul_X_zero]

/-- Constant term (value at `0`) of even-index physicists' Hermite polynomials:
`(physicistsHermite (2 * n)).coeff 0 = (-2 : ℤ) ^ n * (2 * n - 1)‼`. -/
theorem coeff_physicistsHermite_zero_two_mul (n : ℕ) :
    (physicistsHermite (2 * n)).coeff 0 = (-2 : ℤ) ^ n * (2 * n - 1)‼ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_add, mul_one, physicistsHermite_add_two, coeff_sub, coeff_two_mul_X_mul_zero,
      zero_sub, zsmul_eq_mul, ← C_eq_intCast, coeff_C_mul, ih,
      show 2 * n + 2 - 1 = 2 * n + 1 by omega, Nat.doubleFactorial_add_one]
    push_cast; rw [pow_succ']; ring

/-- Constant term (value at `0`) of odd-index physicists' Hermite polynomials vanishes:
`(physicistsHermite (2 * n + 1)).coeff 0 = 0`. -/
@[simp]
theorem coeff_physicistsHermite_zero_two_mul_add_one (n : ℕ) :
    (physicistsHermite (2 * n + 1)).coeff 0 = 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_add, mul_one, show 2 * n + 2 + 1 = (2 * n + 1) + 2 by omega,
      physicistsHermite_add_two, coeff_sub, coeff_two_mul_X_mul_zero, zsmul_eq_mul,
      ← C_eq_intCast, coeff_C_mul, ih]
    simp

/-- Evaluation at `0` of even-index physicists' Hermite polynomials in any ring `R`:
`H_{2n}(0) = (-2)ⁿ · (2n - 1)‼`. -/
theorem aeval_zero_physicistsHermite_two_mul {R : Type*} [Ring R] (n : ℕ) :
    aeval (0 : R) (physicistsHermite (2 * n)) = (-2 : R) ^ n * ((2 * n - 1)‼ : R) := by
  rw [← eval_map_algebraMap, ← coeff_zero_eq_eval_zero, coeff_map,
    coeff_physicistsHermite_zero_two_mul]
  simp

/-- Evaluation at `0` of odd-index physicists' Hermite polynomials vanishes in any ring `R`:
`H_{2n+1}(0) = 0`. -/
@[simp]
theorem aeval_zero_physicistsHermite_two_mul_add_one {R : Type*} [Ring R] (n : ℕ) :
    aeval (0 : R) (physicistsHermite (2 * n + 1)) = 0 := by
  rw [← eval_map_algebraMap, ← coeff_zero_eq_eval_zero, coeff_map,
    coeff_physicistsHermite_zero_two_mul_add_one, map_zero]

/-- Evaluation at `0` of any odd-index physicists' Hermite polynomial vanishes in any ring `R`. -/
theorem aeval_zero_physicistsHermite_of_odd {R : Type*} [Ring R] {n : ℕ} (hn : Odd n) :
    aeval (0 : R) (physicistsHermite n) = 0 := by
  obtain ⟨k, rfl⟩ := hn
  exact aeval_zero_physicistsHermite_two_mul_add_one k

/-- Closed form for `Hₙ(0)` in any ring `R`: `(-2)^{n/2} · (n - 1)‼` when `n` is even,
and `0` when `n` is odd. -/
theorem aeval_zero_physicistsHermite {R : Type*} [Ring R] (n : ℕ) :
    aeval (0 : R) (physicistsHermite n) =
      if Even n then (-2 : R) ^ (n / 2) * ((n - 1)‼ : R) else 0 := by
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | hn
  · simp [← two_mul, even_two_mul k, aeval_zero_physicistsHermite_two_mul]
  · simp [Nat.not_even_iff_odd.mpr hn, aeval_zero_physicistsHermite_of_odd hn]

/-! ### 5. Bridge to Mathlib's Probabilists' Hermite Polynomials -/

/-- Rescaling bridge in `R[X]`: over any commutative ring `R` containing an element `a` with
`a ^ 2 = 2`, the physicists' Hermite polynomial `Hₙ` equals `aⁿ · Heₙ(aX)`. -/
theorem physicistsHermite_map_eq_hermite_comp {R : Type*} [CommRing R] {a : R}
    (ha : a ^ 2 = 2) (n : ℕ) :
    (physicistsHermite n).map (Int.castRingHom R) =
      C (a ^ n) * ((hermite n).map (Int.castRingHom R)).comp (C a * X) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one =>
    simp only [physicistsHermite_one, Polynomial.map_mul, Polynomial.map_ofNat, map_X,
      pow_one, hermite_one, X_comp, ← mul_assoc]
    rw [← C_mul, ← pow_two, ha, C_ofNat]
  | more n ih1 ih2 =>
    rw [physicistsHermite_add_two, zsmul_eq_mul, ← C_eq_intCast]
    simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_ofNat, map_X,
      Polynomial.map_C, Int.coe_castRingHom]
    rw [ih1, ih2, hermite_add_two, ← C_eq_natCast]
    simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_add, Polynomial.map_one,
      map_X, Polynomial.map_C, sub_comp, mul_comp, add_comp, one_comp, C_comp, X_comp,
      Int.coe_castRingHom]
    rw [show (2 : R[X]) = C (a ^ 2) by rw [ha, C_ofNat]]
    push_cast; rw [← ha]; simp only [C_pow, C_mul, C_add, map_one]; ring

/-- Evaluation bridge over any commutative ring `R` with `a ^ 2 = 2`:
`Hₙ(x) = aⁿ · Heₙ(a · x)`. -/
theorem aeval_physicistsHermite_eq_hermite {R : Type*} [CommRing R] {a : R}
    (ha : a ^ 2 = 2) (n : ℕ) (x : R) :
    aeval x (physicistsHermite n) = a ^ n * aeval (a * x) (hermite n) := by
  have h := congrArg (eval x) (physicistsHermite_map_eq_hermite_comp ha n)
  simpa [← algebraMap_int_eq, eval_comp] using h

/-- Inverse polynomial bridge over any commutative ring `R` with `a ^ 2 = 2` and `a * b = 1`:
`Heₙ(X) = bⁿ · Hₙ(bX)`. -/
theorem hermite_map_eq_physicistsHermite_comp {R : Type*} [CommRing R] {a b : R}
    (ha : a ^ 2 = 2) (hab : a * b = 1) (n : ℕ) :
    (hermite n).map (Int.castRingHom R) =
      C (b ^ n) * ((physicistsHermite n).map (Int.castRingHom R)).comp (C b * X) := by
  have h := congrArg (·.comp (C b * X)) (physicistsHermite_map_eq_hermite_comp ha n)
  rw [mul_comp, C_comp, comp_assoc, mul_comp, C_comp, X_comp, ← mul_assoc, ← C_mul, hab,
    C_1, one_mul, comp_X] at h
  calc
    (hermite n).map (Int.castRingHom R)
      = C ((b * a) ^ n) * (hermite n).map (Int.castRingHom R) := by
        rw [mul_comm b a, hab, one_pow, map_one, one_mul]
    _ = C (b ^ n) * (C (a ^ n) * (hermite n).map (Int.castRingHom R)) := by
        rw [mul_pow, map_mul, mul_assoc]
    _ = C (b ^ n) * ((physicistsHermite n).map (Int.castRingHom R)).comp (C b * X) := by rw [← h]

/-- Inverse evaluation bridge over any commutative ring `R` with `a ^ 2 = 2` and `a * b = 1`:
`Heₙ(x) = bⁿ · Hₙ(b · x)`. -/
theorem aeval_hermite_eq_physicistsHermite {R : Type*} [CommRing R] {a b : R}
    (ha : a ^ 2 = 2) (hab : a * b = 1) (n : ℕ) (x : R) :
    aeval x (hermite n) = b ^ n * aeval (b * x) (physicistsHermite n) := by
  have h := congrArg (eval x) (hermite_map_eq_physicistsHermite_comp ha hab n)
  simpa [← algebraMap_int_eq, eval_comp] using h

/-- Real evaluation bridge: `Hₙ(x) = (√2)ⁿ · Heₙ(√2 · x)` for all `n : ℕ` and `x : ℝ`. -/
theorem aeval_physicistsHermite_eq_hermite_real (n : ℕ) (x : ℝ) :
    aeval x (physicistsHermite n) = (Real.sqrt 2) ^ n * aeval (Real.sqrt 2 * x) (hermite n) :=
  aeval_physicistsHermite_eq_hermite (Real.sq_sqrt zero_le_two) n x

/-- Inverse real evaluation bridge: `Heₙ(x) = (√2)⁻ⁿ · Hₙ(x / √2)` for all `n : ℕ` and
`x : ℝ`. -/
theorem aeval_hermite_eq_physicistsHermite_real (n : ℕ) (x : ℝ) :
    aeval x (hermite n) =
      (Real.sqrt 2)⁻¹ ^ n * aeval (x / Real.sqrt 2) (physicistsHermite n) := by
  have hne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  simpa [div_eq_inv_mul] using aeval_hermite_eq_physicistsHermite (Real.sq_sqrt zero_le_two)
    (mul_inv_cancel₀ hne) n x

/-! ### 6. Coefficients and Explicit Closed-Form Formula -/

/-- Coefficient recurrence on constant terms:
`(H_{n+1}).coeff 0 = -2n · (H_{n-1}).coeff 0`. -/
theorem coeff_physicistsHermite_succ_zero (n : ℕ) :
    (physicistsHermite (n + 1)).coeff 0 =
      -(2 * (n : ℤ)) * (physicistsHermite (n - 1)).coeff 0 := by
  rw [physicistsHermite_succ, coeff_sub, coeff_two_mul_X_mul_zero, zsmul_eq_mul, ← C_eq_intCast,
    coeff_C_mul, zero_sub]
  push_cast; ring

/-- Differential-step coefficient recurrence:
`(H_{n+1}).coeff (k + 1) = 2 · Hₙ.coeff k - (k + 2) · Hₙ.coeff (k + 2)`. -/
theorem coeff_physicistsHermite_succ_succ (n k : ℕ) :
    (physicistsHermite (n + 1)).coeff (k + 1) =
      2 * (physicistsHermite n).coeff k - (k + 2) * (physicistsHermite n).coeff (k + 2) := by
  rw [physicistsHermite_succ_eq_two_mul_X_sub_derivative, coeff_sub,
    show 2 * X * physicistsHermite n = C 2 * (X * physicistsHermite n) by simp [mul_assoc],
    coeff_C_mul, coeff_X_mul, coeff_derivative]
  push_cast; ring

private lemma cast_coeff_physicistsHermite_real (n k : ℕ) :
    ((physicistsHermite n).coeff k : ℝ) = (Real.sqrt 2) ^ (n + k) * ((hermite n).coeff k : ℝ) := by
  have h := congrArg (·.coeff k)
    (physicistsHermite_map_eq_hermite_comp (R := ℝ) (Real.sq_sqrt zero_le_two) n)
  rw [coeff_map, coeff_C_mul, comp_C_mul_X_coeff, coeff_map] at h
  simp only [eq_intCast] at h; rw [h, pow_add]; ring

/-- Coefficient of `physicistsHermite n` at index `k` vanishes whenever `n + k` is odd. -/
theorem coeff_physicistsHermite_of_odd_add {n k : ℕ} (hnk : Odd (n + k)) :
    (physicistsHermite n).coeff k = 0 := by
  have h := cast_coeff_physicistsHermite_real n k
  rw [coeff_hermite_of_odd_add hnk, Int.cast_zero, mul_zero] at h
  exact Int.cast_eq_zero.mp h

/-- Whenever `n + k` is even,
`(physicistsHermite n).coeff k = 2 ^ ((n + k) / 2) * (hermite n).coeff k`. -/
theorem coeff_physicistsHermite_of_even_add_eq_hermite {n k : ℕ} (hnk : Even (n + k)) :
    (physicistsHermite n).coeff k = 2 ^ ((n + k) / 2) * (hermite n).coeff k := by
  obtain ⟨t, ht⟩ := hnk
  have h := cast_coeff_physicistsHermite_real n k
  have hpow : (Real.sqrt 2) ^ (n + k) = ((2 ^ ((n + k) / 2) : ℤ) : ℝ) := by
    rw [show n + k = 2 * t by omega, pow_mul, Real.sq_sqrt zero_le_two,
      Nat.mul_div_right t two_pos]
    norm_cast
  rw [hpow, ← Int.cast_mul] at h
  exact Int.cast_injective h

/-- Explicit closed-form formula for the nonvanishing coefficients of `physicistsHermite`:
`(H_{2m+k}).coeff k = (-1)ᵐ · (2m - 1)‼ · (2m + k).choose k · 2ᵐ⁺ᵏ`. -/
theorem coeff_physicistsHermite_explicit (m k : ℕ) :
    (physicistsHermite (2 * m + k)).coeff k =
      (-1 : ℤ) ^ m * (2 * m - 1)‼ * (2 * m + k).choose k * 2 ^ (m + k) := by
  have hev : Even ((2 * m + k) + k) := ⟨m + k, by ring⟩
  rw [coeff_physicistsHermite_of_even_add_eq_hermite hev,
    show (2 * m + k + k) / 2 = m + k by omega, coeff_hermite_explicit]
  ring

/-- Closed-form coefficient formula when `n + k` is even:
`Hₙ.coeff k = (-1)^{(n-k)/2} · (n - k - 1)‼ · n.choose k · 2^{(n+k)/2}`. -/
theorem coeff_physicistsHermite_of_even_add {n k : ℕ} (hnk : Even (n + k)) :
    (physicistsHermite n).coeff k =
      (-1 : ℤ) ^ ((n - k) / 2) * (n - k - 1)‼ * n.choose k * 2 ^ ((n + k) / 2) := by
  rw [coeff_physicistsHermite_of_even_add_eq_hermite hnk, coeff_hermite_of_even_add hnk]; ring

/-- Complete closed-form coefficient formula for `physicistsHermite n` at any index `k`. -/
theorem coeff_physicistsHermite (n k : ℕ) :
    (physicistsHermite n).coeff k =
      if Even (n + k) then
        (-1 : ℤ) ^ ((n - k) / 2) * (n - k - 1)‼ * n.choose k * 2 ^ ((n + k) / 2)
      else 0 := by
  split_ifs with h
  · exact coeff_physicistsHermite_of_even_add h
  · exact coeff_physicistsHermite_of_odd_add (Nat.not_even_iff_odd.mp h)

/-- Explicit polynomial sum expansion of `physicistsHermite n` in `ℤ[X]`:
`Hₙ = ∑ m ∈ range (n / 2 + 1), C ((-1)ᵐ · (2m - 1)‼ · n.choose (2m) · 2^{n-m}) · X^{n-2m}`. -/
theorem physicistsHermite_eq_sum_range (n : ℕ) :
    physicistsHermite n =
      ∑ m ∈ Finset.range (n / 2 + 1),
        C ((-1 : ℤ) ^ m * (2 * m - 1)‼ * n.choose (2 * m) * 2 ^ (n - m)) * X ^ (n - 2 * m) := by
  ext k
  rw [finsetSum_coeff]
  simp_rw [coeff_C_mul_X_pow]
  by_cases hkn : k ≤ n
  · rcases Nat.even_or_odd (n + k) with hev | hodd
    · have hmk : (n - k) / 2 ∈ Finset.range (n / 2 + 1) := by rw [Finset.mem_range]; omega
      have huniq : ∀ m ∈ Finset.range (n / 2 + 1), m ≠ (n - k) / 2 →
          (if k = n - 2 * m then
            (-1 : ℤ) ^ m * (2 * m - 1)‼ * n.choose (2 * m) * 2 ^ (n - m) else 0) = 0 := by
        intro m hm hne
        rw [Finset.mem_range] at hm
        exact ite_eq_right (fun hk ↦ hne (by omega))
      rw [Finset.sum_eq_single ((n - k) / 2) huniq (fun h ↦ absurd hmk h)]
      have h2m : 2 * ((n - k) / 2) = n - k := by
        obtain ⟨t, ht⟩ := (Nat.even_sub hkn).mpr (Nat.even_add.mp hev)
        omega
      rw [ite_eq_left (by omega), coeff_physicistsHermite_of_even_add hev, h2m,
        ← Nat.choose_symm hkn, show n - (n - k) / 2 = (n + k) / 2 by omega]
    · rw [coeff_physicistsHermite_of_odd_add hodd, Finset.sum_eq_zero]
      intro m hm; rw [Finset.mem_range] at hm
      exact ite_eq_right (fun hk ↦ Nat.not_even_iff_odd.mpr hodd ⟨n - m, by omega⟩)
  · rw [coeff_physicistsHermite_of_lt (Nat.lt_of_not_ge hkn), Finset.sum_eq_zero]
    exact fun m _ ↦ ite_eq_right (fun hk ↦ by omega)

/-- Explicit closed-form sum evaluation of `physicistsHermite n` in any ring `R`:
`Hₙ(x) = ∑ m ∈ range (n / 2 + 1), ((-1)ᵐ · (2m - 1)‼ · n.choose (2m) · 2^{n-m}) · x^{n-2m}`. -/
theorem aeval_physicistsHermite_eq_sum_range {R : Type*} [Ring R] (n : ℕ) (x : R) :
    aeval x (physicistsHermite n) =
      ∑ m ∈ Finset.range (n / 2 + 1),
        ((-1 : R) ^ m * (2 * m - 1)‼ * n.choose (2 * m) * 2 ^ (n - m)) * x ^ (n - 2 * m) := by
  conv_lhs => rw [physicistsHermite_eq_sum_range n]
  rw [map_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [map_mul, aeval_C, map_pow, aeval_X]; simp

private lemma doubleFactorial_mul_choose_mul_pow_mul_factorial {n m : ℕ} (hm : 2 * m ≤ n) :
    (2 * m - 1)‼ * n.choose (2 * m) * 2 ^ (n - m) * (m ! * (n - 2 * m)!) =
      n ! * 2 ^ (n - 2 * m) := by
  have h2mf : (2 * m)! = (2 * m)‼ * (2 * m - 1)‼ := by
    cases m with
    | zero => simp
    | succ k => simpa [Nat.mul_add] using Nat.factorial_eq_mul_doubleFactorial (2 * k + 1)
  have hpow : 2 ^ (n - m) = 2 ^ m * 2 ^ (n - 2 * m) := by rw [← pow_add]; congr 1; omega
  have hchoose := Nat.choose_mul_factorial_mul_factorial hm
  calc
    (2 * m - 1)‼ * n.choose (2 * m) * 2 ^ (n - m) * (m ! * (n - 2 * m)!)
      = ((2 ^ m * m !) * (2 * m - 1)‼) * (n.choose (2 * m) * (n - 2 * m)!) * 2 ^ (n - 2 * m) := by
          rw [hpow]; ring
    _ = (n.choose (2 * m) * (2 * m)! * (n - 2 * m)!) * 2 ^ (n - 2 * m) := by
          rw [← Nat.doubleFactorial_two_mul, ← h2mf]; ring
    _ = n ! * 2 ^ (n - 2 * m) := by rw [hchoose]

/-- Factorial closed-form expansion of `physicistsHermite n` over any field `K` of characteristic
zero: `Hₙ(x) = ∑ m ∈ range (n / 2 + 1), (-1)ᵐ · (n! / (m! · (n - 2m)!)) · (2x)^{n-2m}`. -/
theorem aeval_physicistsHermite_eq_sum_range_div {K : Type*} [Field K] [CharZero K]
    (n : ℕ) (x : K) :
    aeval x (physicistsHermite n) =
      ∑ m ∈ Finset.range (n / 2 + 1),
        (-1 : K) ^ m * ((n ! : K) / ((m ! : K) * ((n - 2 * m)! : K))) * (2 * x) ^ (n - 2 * m) := by
  rw [aeval_physicistsHermite_eq_sum_range]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [Finset.mem_range] at hm
  have hden : (m ! : K) * ((n - 2 * m)! : K) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr m.factorial_ne_zero)
      (Nat.cast_ne_zero.mpr (n - 2 * m).factorial_ne_zero)
  have hid :
      ((2 * m - 1)‼ : K) * (n.choose (2 * m) : K) * (2 : K) ^ (n - m) =
        (n ! : K) / ((m ! : K) * ((n - 2 * m)! : K)) * (2 : K) ^ (n - 2 * m) := by
    rw [div_mul_eq_mul_div, eq_div_iff hden]
    have hnat := congrArg (Nat.cast (R := K))
      (doubleFactorial_mul_choose_mul_pow_mul_factorial (by omega : 2 * m ≤ n))
    push_cast at hnat; linear_combination hnat
  calc
    ((-1 : K) ^ m * (2 * m - 1)‼ * n.choose (2 * m) * 2 ^ (n - m)) * x ^ (n - 2 * m)
      = (-1 : K) ^ m * (((2 * m - 1)‼ : K) * (n.choose (2 * m) : K) * (2 : K) ^ (n - m)) *
          x ^ (n - 2 * m) := by ring
    _ = (-1 : K) ^ m * ((n ! : K) / ((m ! : K) * ((n - 2 * m)! : K))) *
          (2 * x) ^ (n - 2 * m) := by rw [hid, mul_pow]; ring

end PaperLib.Polynomial
