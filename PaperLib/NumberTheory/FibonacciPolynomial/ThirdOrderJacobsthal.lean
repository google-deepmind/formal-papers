module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.RingDivision

import Mathlib.Tactic.FieldSimp

/-!
# Third-Order Jacobsthal Numbers and Polynomials

This module develops the theory of the **third-order Jacobsthal numbers**
`Nat.thirdOrderJacobsthal` and the **third-order Jacobsthal polynomials**
`Polynomial.thirdOrderJacobsthalPoly R n` over a ring `R`.

The third-order Jacobsthal numbers are defined recursively by $J^{(3)}_0 = 0$, $J^{(3)}_1 = 1$,
$J^{(3)}_2 = 1$, and $J^{(3)}_{n+3} = J^{(3)}_{n+2} + J^{(3)}_{n+1} + 2 J^{(3)}_n$, satisfying
the three-term power identity $J^{(3)}_{n+2} + J^{(3)}_{n+1} + J^{(3)}_n = 2^{n+1}$. Over any ring
`R`, the third-order Jacobsthal polynomials are defined by $J^{(3)}_0(X) = 0$,
$J^{(3)}_1(X) = 1$, $J^{(3)}_2(X) = X - 1$, and
$J^{(3)}_{n+3}(X) = (X - 1) J^{(3)}_{n+2}(X) + (X - 1) J^{(3)}_{n+1}(X) + X J^{(3)}_n(X)$.
They commute with coefficient base change, specialize at $X = 2$ to $J^{(3)}_n$, satisfy the
inhomogeneous two-step relation $J^{(3)}_{n+2}(X) = -J^{(3)}_{n+1}(X) - J^{(3)}_n(X) + X^{n+1}$,
admit closed-form partial-sum formulas over commutative rings and fields, and satisfy explicit
Binet formulas over any field `L` containing distinct roots $\omega_1, \omega_2$ of
$X^2 + X + 1 = 0$.

## Main declarations

* `Nat.thirdOrderJacobsthal`: recursive definition of the third-order Jacobsthal numbers, with
  `Nat.thirdOrderJacobsthal_def`, `Nat.thirdOrderJacobsthal_zero`, `Nat.thirdOrderJacobsthal_one`,
  `Nat.thirdOrderJacobsthal_two`, `Nat.thirdOrderJacobsthal_add_three`,
  `Nat.thirdOrderJacobsthal_three`, `Nat.thirdOrderJacobsthal_four`,
  `Nat.thirdOrderJacobsthal_five`, and `Nat.thirdOrderJacobsthal_add_two`.
* `Polynomial.thirdOrderJacobsthalPoly`: recursive definition of the third-order Jacobsthal
  polynomials over a ring `R`, with `Polynomial.thirdOrderJacobsthalPoly_def`,
  `Polynomial.thirdOrderJacobsthalPoly_zero`, `Polynomial.thirdOrderJacobsthalPoly_one`,
  `Polynomial.thirdOrderJacobsthalPoly_two`, `Polynomial.thirdOrderJacobsthalPoly_add_three`,
  `Polynomial.thirdOrderJacobsthalPoly_three`, `Polynomial.thirdOrderJacobsthalPoly_four`,
  `Polynomial.map_thirdOrderJacobsthalPoly`, `Polynomial.eval_two_thirdOrderJacobsthalPoly`, and
  `Polynomial.thirdOrderJacobsthalPoly_add_two`.
* `Polynomial.eval_thirdOrderJacobsthalPoly_add_two`,
  `Polynomial.three_mul_X_sub_one_mul_sum_thirdOrderJacobsthalPoly`,
  `Polynomial.three_mul_sub_one_mul_sum_eval_thirdOrderJacobsthalPoly`,
  `Polynomial.sum_eval_thirdOrderJacobsthalPoly_eq_div`,
  `Polynomial.sum_eval_thirdOrderJacobsthalPoly_eq_div_of_cube_ne_one`: evaluation recurrence and
  partial-sum identities over commutative rings and fields.
* `Polynomial.eval_thirdOrderJacobsthalPoly_eq_binet`,
  `Polynomial.cast_thirdOrderJacobsthal_eq_binet`: Binet formulas for evaluated third-order
  Jacobsthal polynomials and for cast third-order Jacobsthal numbers.

## References

* Gamaliel Cerda-Morales, *On Generalized Bihyperbolic Third-order Jacobsthal Polynomials*,
  arXiv:2404.05738 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Nat

/-! ### Third-order Jacobsthal numbers -/

/-- The third-order Jacobsthal sequence `(J^{(3)}_n)_{n ∈ ℕ}`, defined recursively by
`J^{(3)}_0 = 0`, `J^{(3)}_1 = 1`, `J^{(3)}_2 = 1`, and
`J^{(3)}_{n+3} = J^{(3)}_{n+2} + J^{(3)}_{n+1} + 2 * J^{(3)}_n`. -/
def thirdOrderJacobsthal : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 1
  | n + 3 =>
    thirdOrderJacobsthal (n + 2) + thirdOrderJacobsthal (n + 1) + 2 * thirdOrderJacobsthal n

/-- Explicit recursive unfolding equation for `Nat.thirdOrderJacobsthal`. -/
theorem thirdOrderJacobsthal_def (n : ℕ) :
    thirdOrderJacobsthal n = match n with
      | 0 => 0
      | 1 => 1
      | 2 => 1
      | n + 3 =>
        thirdOrderJacobsthal (n + 2) + thirdOrderJacobsthal (n + 1) +
          2 * thirdOrderJacobsthal n := by
  cases n with
  | zero => rfl
  | succ n =>
    cases n with
    | zero => rfl
    | succ n =>
      cases n with
      | zero => rfl
      | succ n => rfl

/-- The zeroth third-order Jacobsthal number is `0`. -/
@[simp, grind =]
theorem thirdOrderJacobsthal_zero : thirdOrderJacobsthal 0 = 0 := rfl

/-- The first third-order Jacobsthal number is `1`. -/
@[simp, grind =]
theorem thirdOrderJacobsthal_one : thirdOrderJacobsthal 1 = 1 := rfl

/-- The second third-order Jacobsthal number is `1`. -/
@[simp, grind =]
theorem thirdOrderJacobsthal_two : thirdOrderJacobsthal 2 = 1 := rfl

/-- Fourth-order linear recurrence
`J^{(3)}_{n+3} = J^{(3)}_{n+2} + J^{(3)}_{n+1} + 2 * J^{(3)}_n`. -/
@[simp, grind =]
theorem thirdOrderJacobsthal_add_three (n : ℕ) :
    thirdOrderJacobsthal (n + 3) =
      thirdOrderJacobsthal (n + 2) + thirdOrderJacobsthal (n + 1) +
        2 * thirdOrderJacobsthal n := rfl

/-- Small value `thirdOrderJacobsthal 3 = 2`. -/
theorem thirdOrderJacobsthal_three : thirdOrderJacobsthal 3 = 2 := rfl

/-- Small value `thirdOrderJacobsthal 4 = 5`. -/
theorem thirdOrderJacobsthal_four : thirdOrderJacobsthal 4 = 5 := rfl

/-- Small value `thirdOrderJacobsthal 5 = 9`. -/
theorem thirdOrderJacobsthal_five : thirdOrderJacobsthal 5 = 9 := rfl

/-- Three-term power sum `J^{(3)}_{n+2} + J^{(3)}_{n+1} + J^{(3)}_n = 2 ^ (n + 1)`. -/
theorem thirdOrderJacobsthal_add_two (n : ℕ) :
    thirdOrderJacobsthal (n + 2) + thirdOrderJacobsthal (n + 1) + thirdOrderJacobsthal n =
      2 ^ (n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    calc
      thirdOrderJacobsthal (n + 1 + 2) + thirdOrderJacobsthal (n + 1 + 1) +
          thirdOrderJacobsthal (n + 1)
        = (thirdOrderJacobsthal (n + 2) + thirdOrderJacobsthal (n + 1) +
            2 * thirdOrderJacobsthal n) +
          thirdOrderJacobsthal (n + 2) + thirdOrderJacobsthal (n + 1) := rfl
      _ = 2 * (thirdOrderJacobsthal (n + 2) + thirdOrderJacobsthal (n + 1) +
            thirdOrderJacobsthal n) := by omega
      _ = 2 * 2 ^ (n + 1) := by rw [ih]
      _ = 2 ^ (n + 1 + 1) := by rw [pow_succ]; ring

end Nat

namespace Polynomial

/-! ### Third-order Jacobsthal polynomials -/

section Ring

variable (R : Type*) [Ring R]

/-- The third-order Jacobsthal polynomials `J^{(3)}_n(X) ∈ R[X]` over a ring `R`, defined
recursively by `J^{(3)}_0(X) = 0`, `J^{(3)}_1(X) = 1`, `J^{(3)}_2(X) = X - 1`, and
`J^{(3)}_{n+3}(X) = (X - 1) * J^{(3)}_{n+2}(X) + (X - 1) * J^{(3)}_{n+1}(X) + X * J^{(3)}_n(X)`.
-/
noncomputable def thirdOrderJacobsthalPoly : ℕ → R[X]
  | 0 => 0
  | 1 => 1
  | 2 => X - 1
  | n + 3 =>
    (X - 1) * thirdOrderJacobsthalPoly (n + 2) +
      (X - 1) * thirdOrderJacobsthalPoly (n + 1) +
      X * thirdOrderJacobsthalPoly n

/-- Explicit recursive unfolding equation for `Polynomial.thirdOrderJacobsthalPoly`. -/
theorem thirdOrderJacobsthalPoly_def (n : ℕ) :
    thirdOrderJacobsthalPoly R n = match n with
      | 0 => 0
      | 1 => 1
      | 2 => X - 1
      | n + 3 =>
        (X - 1) * thirdOrderJacobsthalPoly R (n + 2) +
          (X - 1) * thirdOrderJacobsthalPoly R (n + 1) +
          X * thirdOrderJacobsthalPoly R n := by
  cases n with
  | zero => rfl
  | succ n =>
    cases n with
    | zero => rfl
    | succ n =>
      cases n with
      | zero => rfl
      | succ n => rfl

/-- The zeroth third-order Jacobsthal polynomial is `0`. -/
@[simp, grind =]
theorem thirdOrderJacobsthalPoly_zero : thirdOrderJacobsthalPoly R 0 = 0 := rfl

/-- The first third-order Jacobsthal polynomial is `1`. -/
@[simp, grind =]
theorem thirdOrderJacobsthalPoly_one : thirdOrderJacobsthalPoly R 1 = 1 := rfl

/-- The second third-order Jacobsthal polynomial is `X - 1`. -/
@[simp, grind =]
theorem thirdOrderJacobsthalPoly_two : thirdOrderJacobsthalPoly R 2 = X - 1 := rfl

/-- Fourth-order polynomial recurrence
`J^{(3)}_{n+3}(X) = (X - 1) * J^{(3)}_{n+2}(X) + (X - 1) * J^{(3)}_{n+1}(X) + X * J^{(3)}_n(X)`.
-/
@[simp, grind =]
theorem thirdOrderJacobsthalPoly_add_three (n : ℕ) :
    thirdOrderJacobsthalPoly R (n + 3) =
      (X - 1) * thirdOrderJacobsthalPoly R (n + 2) +
        (X - 1) * thirdOrderJacobsthalPoly R (n + 1) +
        X * thirdOrderJacobsthalPoly R n := rfl

/-- Inhomogeneous two-step recurrence
`J^{(3)}_{n+2}(X) = -J^{(3)}_{n+1}(X) - J^{(3)}_n(X) + X ^ (n + 1)` over any ring `R`. -/
theorem thirdOrderJacobsthalPoly_add_two (n : ℕ) :
    thirdOrderJacobsthalPoly R (n + 2) =
      -thirdOrderJacobsthalPoly R (n + 1) - thirdOrderJacobsthalPoly R n + X ^ (n + 1) := by
  induction n with
  | zero =>
    rw [zero_add, thirdOrderJacobsthalPoly_two, thirdOrderJacobsthalPoly_one,
      thirdOrderJacobsthalPoly_zero, pow_one]
    abel
  | succ n ih =>
    rw [show n + 1 + 2 = n + 3 from rfl, thirdOrderJacobsthalPoly_add_three, sub_mul, sub_mul,
      one_mul, one_mul]
    have hsum : thirdOrderJacobsthalPoly R (n + 2) + thirdOrderJacobsthalPoly R (n + 1) +
        thirdOrderJacobsthalPoly R n = X ^ (n + 1) := by
      rw [ih]
      abel
    calc
      X * thirdOrderJacobsthalPoly R (n + 2) - thirdOrderJacobsthalPoly R (n + 2) +
          (X * thirdOrderJacobsthalPoly R (n + 1) - thirdOrderJacobsthalPoly R (n + 1)) +
          X * thirdOrderJacobsthalPoly R n
        = X * (thirdOrderJacobsthalPoly R (n + 2) + thirdOrderJacobsthalPoly R (n + 1) +
            thirdOrderJacobsthalPoly R n) -
          thirdOrderJacobsthalPoly R (n + 2) - thirdOrderJacobsthalPoly R (n + 1) := by
            simp only [mul_add]
            abel
      _ = X * X ^ (n + 1) - thirdOrderJacobsthalPoly R (n + 2) -
            thirdOrderJacobsthalPoly R (n + 1) := by rw [hsum]
      _ = -thirdOrderJacobsthalPoly R (n + 2) - thirdOrderJacobsthalPoly R (n + 1) +
            X ^ (n + 1 + 1) := by
            rw [← pow_succ']
            abel

/-- The third third-order Jacobsthal polynomial is `X ^ 2 - X`. -/
theorem thirdOrderJacobsthalPoly_three : thirdOrderJacobsthalPoly R 3 = X ^ 2 - X := by
  rw [show (3 : ℕ) = 1 + 2 from rfl, thirdOrderJacobsthalPoly_add_two,
    thirdOrderJacobsthalPoly_two, thirdOrderJacobsthalPoly_one]
  abel

/-- The fourth third-order Jacobsthal polynomial is `X ^ 3 - X ^ 2 + 1`. -/
theorem thirdOrderJacobsthalPoly_four :
    thirdOrderJacobsthalPoly R 4 = X ^ 3 - X ^ 2 + 1 := by
  rw [show (4 : ℕ) = 2 + 2 from rfl, thirdOrderJacobsthalPoly_add_two,
    thirdOrderJacobsthalPoly_three, thirdOrderJacobsthalPoly_two]
  abel

end Ring

/-- Mapping coefficients along a ring homomorphism preserves third-order Jacobsthal polynomials. -/
@[simp]
theorem map_thirdOrderJacobsthalPoly {R S : Type*} [Ring R] [Ring S] (f : R →+* S) (n : ℕ) :
    (thirdOrderJacobsthalPoly R n).map f = thirdOrderJacobsthalPoly S n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | _ | m
    · simp
    · simp
    · simp
    · rw [thirdOrderJacobsthalPoly_add_three, Polynomial.map_add, Polynomial.map_add,
        Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_sub,
        map_X, Polynomial.map_one, ih (m + 2) (by omega), ih (m + 1) (by omega),
        ih m (by omega), thirdOrderJacobsthalPoly_add_three]

/-- Evaluating the `n`-th third-order Jacobsthal polynomial over a ring `R` at `2` yields the
`n`-th third-order Jacobsthal number cast into `R`. -/
@[simp]
theorem eval_two_thirdOrderJacobsthalPoly (R : Type*) [Ring R] (n : ℕ) :
    (thirdOrderJacobsthalPoly R n).eval 2 = (Nat.thirdOrderJacobsthal n : R) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih0 ih1 =>
    rw [thirdOrderJacobsthalPoly_add_two, eval_add, eval_sub, eval_neg, eval_X_pow, ih1, ih0]
    have hsum := congrArg (Nat.cast : ℕ → R) (Nat.thirdOrderJacobsthal_add_two n)
    push_cast at hsum
    rw [← hsum]
    abel

/-- Polynomial partial-sum identity
`3 * (X - 1) * ∑ s ∈ Finset.range (n + 1), J^{(3)}_s(X) = J^{(3)}_{n+2}(X) - (X - 2) *
J^{(3)}_{n+1}(X) + X * J^{(3)}_n(X) - 1` over any commutative ring `R`. -/
theorem three_mul_X_sub_one_mul_sum_thirdOrderJacobsthalPoly (R : Type*) [CommRing R] (n : ℕ) :
    3 * (X - 1) * ∑ s ∈ Finset.range (n + 1), thirdOrderJacobsthalPoly R s =
      thirdOrderJacobsthalPoly R (n + 2) -
        (X - 2) * thirdOrderJacobsthalPoly R (n + 1) +
        X * thirdOrderJacobsthalPoly R n - 1 := by
  induction n with
  | zero =>
    rw [Finset.sum_range_one, thirdOrderJacobsthalPoly_zero, mul_zero,
      thirdOrderJacobsthalPoly_two, thirdOrderJacobsthalPoly_one]
    ring
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih, show n + 1 + 2 = n + 3 from rfl,
      thirdOrderJacobsthalPoly_add_three]
    ring

section CommRing

variable {R : Type*} [CommRing R]

/-- Evaluated inhomogeneous two-step recurrence
`J^{(3)}_{n+2}(x) = -J^{(3)}_{n+1}(x) - J^{(3)}_n(x) + x ^ (n + 1)` over a commutative ring
`R`. -/
theorem eval_thirdOrderJacobsthalPoly_add_two (x : R) (n : ℕ) :
    (thirdOrderJacobsthalPoly R (n + 2)).eval x =
      -(thirdOrderJacobsthalPoly R (n + 1)).eval x -
        (thirdOrderJacobsthalPoly R n).eval x + x ^ (n + 1) := by
  have h := congrArg (eval x) (thirdOrderJacobsthalPoly_add_two R n)
  simpa only [eval_add, eval_sub, eval_neg, eval_pow, eval_X] using h

/-- Evaluated partial-sum identity
`3 * (x - 1) * ∑ s ∈ Finset.range (n + 1), J^{(3)}_s(x) = J^{(3)}_{n+2}(x) - (x - 2) *
J^{(3)}_{n+1}(x) + x * J^{(3)}_n(x) - 1` over any commutative ring `R`. -/
theorem three_mul_sub_one_mul_sum_eval_thirdOrderJacobsthalPoly (x : R) (n : ℕ) :
    3 * (x - 1) * ∑ s ∈ Finset.range (n + 1), (thirdOrderJacobsthalPoly R s).eval x =
      (thirdOrderJacobsthalPoly R (n + 2)).eval x -
        (x - 2) * (thirdOrderJacobsthalPoly R (n + 1)).eval x +
        x * (thirdOrderJacobsthalPoly R n).eval x - 1 := by
  have h := congrArg (eval x) (three_mul_X_sub_one_mul_sum_thirdOrderJacobsthalPoly R n)
  simpa only [eval_mul, eval_sub, eval_add, eval_X, eval_one, eval_ofNat, eval_finsetSum] using h

end CommRing

section Field

variable {K : Type*} [Field K]

/-- Closed-form partial-sum formula for evaluated third-order Jacobsthal polynomials over a field
`K` with `(3 : K) ≠ 0` and `x ≠ 1`. -/
theorem sum_eval_thirdOrderJacobsthalPoly_eq_div (h3 : (3 : K) ≠ 0) {x : K} (hx : x ≠ 1)
    (n : ℕ) :
    ∑ s ∈ Finset.range (n + 1), (thirdOrderJacobsthalPoly K s).eval x =
      (3 * (x - 1))⁻¹ *
        ((thirdOrderJacobsthalPoly K (n + 2)).eval x -
          (x - 2) * (thirdOrderJacobsthalPoly K (n + 1)).eval x +
          x * (thirdOrderJacobsthalPoly K n).eval x - 1) := by
  have hne : (3 * (x - 1) : K) ≠ 0 := mul_ne_zero h3 (sub_ne_zero.mpr hx)
  rw [← three_mul_sub_one_mul_sum_eval_thirdOrderJacobsthalPoly x n, inv_mul_cancel_left₀ hne]

/-- Closed-form partial-sum formula for evaluated third-order Jacobsthal polynomials over a field
`K` with `(3 : K) ≠ 0` and `x ^ 3 ≠ 1`. -/
theorem sum_eval_thirdOrderJacobsthalPoly_eq_div_of_cube_ne_one (h3 : (3 : K) ≠ 0) {x : K}
    (hx : x ^ 3 ≠ 1) (n : ℕ) :
    ∑ s ∈ Finset.range (n + 1), (thirdOrderJacobsthalPoly K s).eval x =
      (3 * (x - 1))⁻¹ *
        ((thirdOrderJacobsthalPoly K (n + 2)).eval x -
          (x - 2) * (thirdOrderJacobsthalPoly K (n + 1)).eval x +
          x * (thirdOrderJacobsthalPoly K n).eval x - 1) :=
  sum_eval_thirdOrderJacobsthalPoly_eq_div h3 (fun h ↦ hx (by rw [h, one_pow])) n

end Field

section Binet

private lemma cube_root_pair_identities {L : Type*} [Field L] {ω₁ ω₂ : L}
    (hω₁ : ω₁ ^ 2 + ω₁ + 1 = 0) (hω₂ : ω₂ ^ 2 + ω₂ + 1 = 0) (hne : ω₁ ≠ ω₂) :
    ω₁ + ω₂ = -1 ∧ ω₁ * ω₂ = 1 ∧ ω₁ ^ 3 = 1 ∧ ω₂ ^ 3 = 1 ∧
      ∀ x : L, (x - ω₁) * (x - ω₂) = x ^ 2 + x + 1 := by
  have hmul : (ω₁ - ω₂) * (ω₁ + ω₂ + 1) = 0 := by
    calc
      (ω₁ - ω₂) * (ω₁ + ω₂ + 1) = (ω₁ ^ 2 + ω₁ + 1) - (ω₂ ^ 2 + ω₂ + 1) := by ring
      _ = 0 := by rw [hω₁, hω₂, sub_zero]
  have hsum1 : ω₁ + ω₂ + 1 = 0 := (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hne)
  have hsum : ω₁ + ω₂ = -1 := eq_neg_of_add_eq_zero_left hsum1
  have hprod0 : 1 - ω₁ * ω₂ = 0 := by
    calc
      1 - ω₁ * ω₂ = (ω₁ ^ 2 + ω₁ + 1) - ω₁ * (ω₁ + ω₂ + 1) := by ring
      _ = 0 := by rw [hω₁, hsum1, mul_zero, sub_zero]
  have hprod : ω₁ * ω₂ = 1 := (sub_eq_zero.mp hprod0).symm
  have hcube₁ : ω₁ ^ 3 = 1 := by
    calc
      ω₁ ^ 3 = (ω₁ - 1) * (ω₁ ^ 2 + ω₁ + 1) + 1 := by ring
      _ = 1 := by rw [hω₁, mul_zero, zero_add]
  have hcube₂ : ω₂ ^ 3 = 1 := by
    calc
      ω₂ ^ 3 = (ω₂ - 1) * (ω₂ ^ 2 + ω₂ + 1) + 1 := by ring
      _ = 1 := by rw [hω₂, mul_zero, zero_add]
  refine ⟨hsum, hprod, hcube₁, hcube₂, fun x ↦ ?_⟩
  calc
    (x - ω₁) * (x - ω₂) = x ^ 2 - (ω₁ + ω₂) * x + ω₁ * ω₂ := by ring
    _ = x ^ 2 + x + 1 := by rw [hsum, hprod]; ring

/-- **Binet formula for third-order Jacobsthal polynomials.** Over any field `L` containing
distinct roots `ω₁ ≠ ω₂` of `X ^ 2 + X + 1 = 0`, for any `x : L` with `x ^ 3 ≠ 1` and all
`n : ℕ`,
`(thirdOrderJacobsthalPoly L n).eval x = x ^ (n + 1) / (x ^ 2 + x + 1) -
  ω₁ ^ (n + 1) / ((x - ω₁) * (ω₁ - ω₂)) + ω₂ ^ (n + 1) / ((x - ω₂) * (ω₁ - ω₂))`. -/
theorem eval_thirdOrderJacobsthalPoly_eq_binet {L : Type*} [Field L] {ω₁ ω₂ : L}
    (hω₁ : ω₁ ^ 2 + ω₁ + 1 = 0) (hω₂ : ω₂ ^ 2 + ω₂ + 1 = 0) (hne : ω₁ ≠ ω₂)
    {x : L} (hx : x ^ 3 ≠ 1) (n : ℕ) :
    (thirdOrderJacobsthalPoly L n).eval x =
      x ^ (n + 1) / (x ^ 2 + x + 1) -
        ω₁ ^ (n + 1) / ((x - ω₁) * (ω₁ - ω₂)) +
        ω₂ ^ (n + 1) / ((x - ω₂) * (ω₁ - ω₂)) := by
  obtain ⟨_, _, _, _, hpoly⟩ := cube_root_pair_identities hω₁ hω₂ hne
  have hquad_ne : x ^ 2 + x + 1 ≠ 0 := by
    intro h
    apply hx
    calc
      x ^ 3 = (x - 1) * (x ^ 2 + x + 1) + 1 := by ring
      _ = 1 := by rw [h, mul_zero, zero_add]
  have hmul_ne : (x - ω₁) * (x - ω₂) ≠ 0 := by rw [hpoly]; exact hquad_ne
  have hxω₁ : x - ω₁ ≠ 0 := left_ne_zero_of_mul hmul_ne
  have hxω₂ : x - ω₂ ≠ 0 := right_ne_zero_of_mul hmul_ne
  have hω_ne : ω₁ - ω₂ ≠ 0 := sub_ne_zero.mpr hne
  rw [← hpoly x]
  induction n using Nat.twoStepInduction with
  | zero =>
    rw [thirdOrderJacobsthalPoly_zero, eval_zero, zero_add, pow_one, pow_one, pow_one]
    field_simp
    ring
  | one =>
    rw [thirdOrderJacobsthalPoly_one, eval_one]
    field_simp
    rw [hpoly x]
    calc
      (x ^ 2 + x + 1) * (ω₁ - ω₂)
        = (x ^ (1 + 1) * (ω₁ - ω₂) - (x - ω₂) * ω₁ ^ (1 + 1) +
            (x - ω₁) * ω₂ ^ (1 + 1)) +
          (x - ω₂) * (ω₁ ^ 2 + ω₁ + 1) - (x - ω₁) * (ω₂ ^ 2 + ω₂ + 1) := by ring
      _ = x ^ (1 + 1) * (ω₁ - ω₂) - (x - ω₂) * ω₁ ^ (1 + 1) +
            (x - ω₁) * ω₂ ^ (1 + 1) := by
          rw [hω₁, hω₂]
          ring
  | more n ih0 ih1 =>
    rw [eval_thirdOrderJacobsthalPoly_add_two, ih1, ih0]
    have hxsum :
        x ^ (n + 2 + 1) / ((x - ω₁) * (x - ω₂)) +
          x ^ (n + 1 + 1) / ((x - ω₁) * (x - ω₂)) +
          x ^ (n + 1) / ((x - ω₁) * (x - ω₂)) = x ^ (n + 1) := by
      field_simp
      rw [hpoly x]
      ring
    have h1sum :
        ω₁ ^ (n + 1 + 1) / ((x - ω₁) * (ω₁ - ω₂)) +
          ω₁ ^ (n + 1) / ((x - ω₁) * (ω₁ - ω₂)) +
          ω₁ ^ (n + 2 + 1) / ((x - ω₁) * (ω₁ - ω₂)) = 0 := by
      field_simp
      rw [mul_zero]
      calc
        ω₁ ^ (n + 1 + 1) + ω₁ ^ (n + 1) + ω₁ ^ (n + 2 + 1)
          = ω₁ ^ (n + 1) * (ω₁ ^ 2 + ω₁ + 1) := by ring
        _ = 0 := by rw [hω₁, mul_zero]
    have h2sum :
        ω₂ ^ (n + 1 + 1) / ((x - ω₂) * (ω₁ - ω₂)) +
          ω₂ ^ (n + 1) / ((x - ω₂) * (ω₁ - ω₂)) +
          ω₂ ^ (n + 2 + 1) / ((x - ω₂) * (ω₁ - ω₂)) = 0 := by
      field_simp
      rw [mul_zero]
      calc
        ω₂ ^ (n + 1 + 1) + ω₂ ^ (n + 1) + ω₂ ^ (n + 2 + 1)
          = ω₂ ^ (n + 1) * (ω₂ ^ 2 + ω₂ + 1) := by ring
        _ = 0 := by rw [hω₂, mul_zero]
    have hx' :
        x ^ (n + 1) - x ^ (n + 1 + 1) / ((x - ω₁) * (x - ω₂)) -
          x ^ (n + 1) / ((x - ω₁) * (x - ω₂)) =
          x ^ (n + 2 + 1) / ((x - ω₁) * (x - ω₂)) := by
      nth_rw 1 [← hxsum]
      ring
    have h1' :
        ω₁ ^ (n + 1 + 1) / ((x - ω₁) * (ω₁ - ω₂)) +
          ω₁ ^ (n + 1) / ((x - ω₁) * (ω₁ - ω₂)) =
          -(ω₁ ^ (n + 2 + 1) / ((x - ω₁) * (ω₁ - ω₂))) :=
      eq_neg_of_add_eq_zero_left h1sum
    have h2' :
        ω₂ ^ (n + 1 + 1) / ((x - ω₂) * (ω₁ - ω₂)) +
          ω₂ ^ (n + 1) / ((x - ω₂) * (ω₁ - ω₂)) =
          -(ω₂ ^ (n + 2 + 1) / ((x - ω₂) * (ω₁ - ω₂))) :=
      eq_neg_of_add_eq_zero_left h2sum
    calc
      -(x ^ (n + 1 + 1) / ((x - ω₁) * (x - ω₂)) -
            ω₁ ^ (n + 1 + 1) / ((x - ω₁) * (ω₁ - ω₂)) +
            ω₂ ^ (n + 1 + 1) / ((x - ω₂) * (ω₁ - ω₂))) -
          (x ^ (n + 1) / ((x - ω₁) * (x - ω₂)) -
            ω₁ ^ (n + 1) / ((x - ω₁) * (ω₁ - ω₂)) +
            ω₂ ^ (n + 1) / ((x - ω₂) * (ω₁ - ω₂))) +
          x ^ (n + 1)
        = (x ^ (n + 1) - x ^ (n + 1 + 1) / ((x - ω₁) * (x - ω₂)) -
            x ^ (n + 1) / ((x - ω₁) * (x - ω₂))) +
          (ω₁ ^ (n + 1 + 1) / ((x - ω₁) * (ω₁ - ω₂)) +
            ω₁ ^ (n + 1) / ((x - ω₁) * (ω₁ - ω₂))) -
          (ω₂ ^ (n + 1 + 1) / ((x - ω₂) * (ω₁ - ω₂)) +
            ω₂ ^ (n + 1) / ((x - ω₂) * (ω₁ - ω₂))) := by ring
      _ = x ^ (n + 2 + 1) / ((x - ω₁) * (x - ω₂)) -
            ω₁ ^ (n + 2 + 1) / ((x - ω₁) * (ω₁ - ω₂)) +
            ω₂ ^ (n + 2 + 1) / ((x - ω₂) * (ω₁ - ω₂)) := by
          rw [hx', h1', h2']
          ring

/-- **Binet formula for third-order Jacobsthal numbers.** Over any field `L` with `(7 : L) ≠ 0`
containing distinct roots `ω₁ ≠ ω₂` of `X ^ 2 + X + 1 = 0`, for all `n : ℕ`,
`(Nat.thirdOrderJacobsthal n : L) = 2 ^ (n + 1) / 7 -
  ω₁ ^ (n + 1) / ((2 - ω₁) * (ω₁ - ω₂)) + ω₂ ^ (n + 1) / ((2 - ω₂) * (ω₁ - ω₂))`. -/
theorem cast_thirdOrderJacobsthal_eq_binet {L : Type*} [Field L] {ω₁ ω₂ : L}
    (hω₁ : ω₁ ^ 2 + ω₁ + 1 = 0) (hω₂ : ω₂ ^ 2 + ω₂ + 1 = 0) (hne : ω₁ ≠ ω₂)
    (h7 : (7 : L) ≠ 0) (n : ℕ) :
    (Nat.thirdOrderJacobsthal n : L) =
      2 ^ (n + 1) / 7 -
        ω₁ ^ (n + 1) / ((2 - ω₁) * (ω₁ - ω₂)) +
        ω₂ ^ (n + 1) / ((2 - ω₂) * (ω₁ - ω₂)) := by
  have hx : (2 : L) ^ 3 ≠ 1 := by
    intro h
    apply h7
    calc
      (7 : L) = 2 ^ 3 - 1 := by norm_num
      _ = 0 := sub_eq_zero.mpr h
  have h := eval_thirdOrderJacobsthalPoly_eq_binet hω₁ hω₂ hne hx n
  rw [eval_two_thirdOrderJacobsthalPoly] at h
  rwa [show (2 : L) ^ 2 + 2 + 1 = 7 by norm_num] at h

end Binet

end Polynomial

/-! ### Benchmark evaluations and sanity checks -/

example : ([Nat.thirdOrderJacobsthal 0, Nat.thirdOrderJacobsthal 1, Nat.thirdOrderJacobsthal 2,
    Nat.thirdOrderJacobsthal 3, Nat.thirdOrderJacobsthal 4, Nat.thirdOrderJacobsthal 5] :
    List ℕ) = [0, 1, 1, 2, 5, 9] := by decide

example : (Polynomial.thirdOrderJacobsthalPoly ℚ 4).eval 2 = 5 ∧
    (Polynomial.thirdOrderJacobsthalPoly ℚ 4).eval 3 = 19 := by
  rw [Polynomial.thirdOrderJacobsthalPoly_four]
  norm_num

example : ∑ s ∈ Finset.range 3, (Polynomial.thirdOrderJacobsthalPoly ℚ s).eval 3 = 3 := by
  rw [Polynomial.sum_eval_thirdOrderJacobsthalPoly_eq_div (by norm_num) (by norm_num),
    Polynomial.thirdOrderJacobsthalPoly_four, Polynomial.thirdOrderJacobsthalPoly_three,
    Polynomial.thirdOrderJacobsthalPoly_two]
  norm_num

example {L : Type*} [Field L] {ω₁ ω₂ : L} (hω₁ : ω₁ ^ 2 + ω₁ + 1 = 0)
    (hω₂ : ω₂ ^ 2 + ω₂ + 1 = 0) (hne : ω₁ ≠ ω₂) (h7 : (7 : L) ≠ 0) :
    2 ^ 5 / 7 - ω₁ ^ 5 / ((2 - ω₁) * (ω₁ - ω₂)) +
      ω₂ ^ 5 / ((2 - ω₂) * (ω₁ - ω₂)) = 5 := by
  simpa [Nat.thirdOrderJacobsthal_four] using
    (Polynomial.cast_thirdOrderJacobsthal_eq_binet hω₁ hω₂ hne h7 4).symm
