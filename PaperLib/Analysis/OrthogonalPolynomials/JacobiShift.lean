module

public import PaperLib.Analysis.OrthogonalPolynomials.GegenbauerClassical
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import PaperLib.Analysis.OrthogonalPolynomials.JacobiRecurrence
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Polynomial

/-!
# Algebraic Recurrences, Parameter Shifts, and Chebyshev Bridges for Jacobi Polynomials

Develops algebraic parameter-shift identities, boundary `α = -1` factorizations, differential
shifts, and the algebraic three-term recurrence for `Polynomial.jacobiPoly K α β n` over any
characteristic-zero field `K`, together with Chebyshev-of-the-first-kind interval integrals,
iterated derivatives in terms of `Polynomial.gegenbauerPoly`, the Jacobi normalization bridge for
`Polynomial.Chebyshev.T`, and Rodrigues' differentiation formula for `T_i` on `(-1, 1)`.

## Main declarations

* Boundary `α = -1` factorization and parameter shifts:
  `Polynomial.jacobiPoly_neg_one_succ`, `Polynomial.jacobiPoly_param_shift_beta_cleared`,
  `Polynomial.jacobiPoly_neg_one_param_shift_right`, `Polynomial.one_add_X_mul_jacobiPoly_cleared`,
  `Polynomial.half_one_add_X_mul_jacobiPoly_neg_one`,
  `Polynomial.jacobiPoly_param_shift_alpha_cleared`,
  `Polynomial.jacobiPoly_zero_sub_prev_eq_neg_one_cleared`,
  `Polynomial.jacobiPoly_zero_sub_prev_eq_neg_one`,
  `Polynomial.jacobiPoly_neg_one_beta_step_two`,
  `Polynomial.jacobiPoly_neg_one_beta_step_two_zero`.
* Differential shift and algebraic three-term recurrence:
  `Polynomial.jacobiPoly_differential_shift`, `Polynomial.jacobiPoly_three_term_cleared`,
  `Polynomial.X_mul_jacobiPoly_succ`, `Polynomial.X_mul_jacobiPoly_neg_one_succ`.
* Chebyshev integrals, iterated derivatives to Gegenbauer, Jacobi bridge, and Rodrigues formula:
  `Polynomial.Chebyshev.integral_eval_T_Icc`,
  `Polynomial.Chebyshev.iterate_derivative_T_eq_gegenbauerPoly`,
  `Polynomial.Chebyshev.T_eq_C_mul_jacobiPoly`,
  `Polynomial.Chebyshev.T_eq_C_inv_choose_mul_jacobiPoly`,
  `Polynomial.Chebyshev.chebyshev_T_rodrigues`.
* Concrete positive and sharpness witnesses:
  `Polynomial.jacobiPoly_neg_one_one`, `Polynomial.jacobiPoly_neg_one_eval_one_succ`,
  `Polynomial.jacobiPoly_zero_sub_prev_ne_of_pole`,
  `Polynomial.Chebyshev.integral_eval_T_Icc_two`, `Polynomial.Chebyshev.integral_eval_T_Icc_one`,
  `Polynomial.Chebyshev.iterate_derivative_T_two_three`,
  `Polynomial.Chebyshev.iterate_derivative_T_zero_ne_gegenbauerPoly`,
  `Polynomial.Chebyshev.chebyshev_T_rodrigues_zero_at_zero`.

## References

* Yiğit Can Acar, Lorena Acevedo, Şengül Kuru, *Unusual isospectral factorizations of shape
  invariant Hamiltonians with Scarf II potential*, arXiv:2309.06044 (2023) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open Finset
open scoped Nat

namespace Polynomial

section Helpers

variable {K : Type*} [Field K] [CharZero K]

private lemma succ_mul_choose (a : K) (k : ℕ) :
    ((k : K) + 1) * Ring.choose a (k + 1) = a * Ring.choose (a - 1) k := by
  simpa [Nat.choose_one_right, nsmul_eq_mul, Ring.choose_one_right] using
    Ring.choose_smul_choose a (show 1 ≤ k + 1 by omega)

private lemma succ_mul_choose_eq_sub (a : K) (k : ℕ) :
    ((k : K) + 1) * Ring.choose a (k + 1) = (a - k) * Ring.choose a k := by
  have h := Ring.choose_smul_choose a (show k ≤ k + 1 by omega)
  rw [Nat.choose_succ_self_right, nsmul_eq_mul, Nat.add_sub_cancel_left,
    Ring.choose_one_right] at h
  push_cast at h
  linear_combination h

private lemma sub_mul_choose_eq_mul_choose_sub (a : K) (k : ℕ) :
    (a - k) * Ring.choose a k = a * Ring.choose (a - 1) k :=
  (succ_mul_choose_eq_sub a k).symm.trans (succ_mul_choose a k)

private lemma half_sub_half_eq_one :
    (C (2 : K)⁻¹ * (X + 1) - C (2 : K)⁻¹ * (X - 1) : K[X]) = 1 := by
  have h2 : (C (2 : K)⁻¹ * C 2 : K[X]) = 1 := by
    rw [← map_mul, inv_mul_cancel₀ two_ne_zero, map_one]
  calc (C (2 : K)⁻¹ * (X + 1) - C (2 : K)⁻¹ * (X - 1) : K[X])
      = C (2 : K)⁻¹ * C 2 := by rw [C_ofNat]; ring
    _ = 1 := h2

private lemma two_mul_half_linear (c : K) :
    C (2 : K) * (C (2 : K)⁻¹ * (X + C c)) = X + C c := by
  have h2 : (C (2 : K) * C (2 : K)⁻¹ : K[X]) = 1 := by
    rw [← map_mul, mul_inv_cancel₀ two_ne_zero, map_one]
  rw [← mul_assoc, h2, one_mul]

private lemma choose_neg_half_add_eq_factorial (n : ℕ) :
    Ring.choose (-(1 / 2 : K) + n) n =
      ((2 * n).factorial : K) / ((4 : K) ^ n * (n.factorial : K) ^ 2) := by
  induction n with
  | zero => simp
  | succ m ih =>
    have hm1 : ((m : K) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
    have hstep := succ_mul_choose (-(1 / 2 : K) + ((m + 1 : ℕ) : K)) m
    rw [show -(1 / 2 : K) + ((m + 1 : ℕ) : K) - 1 = -(1 / 2 : K) + m by push_cast; ring, ih]
      at hstep
    have hfac2 : ((2 * (m + 1)).factorial : K) =
        (2 * (m : K) + 2) * (2 * (m : K) + 1) * ((2 * m).factorial : K) := by
      rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
      push_cast; ring
    have hfacm : ((m + 1).factorial : K) = ((m : K) + 1) * (m.factorial : K) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have h4 : (4 : K) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
    have hmf : (m.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
    apply mul_left_cancel₀ hm1
    rw [hstep, hfac2, hfacm, pow_succ]
    push_cast
    field_simp [hm1, h4, hmf]
    ring

private lemma choose_neg_half_add_ne_zero (n : ℕ) :
    Ring.choose (-(1 / 2 : K) + n) n ≠ 0 := by
  rw [choose_neg_half_add_eq_factorial]
  refine div_ne_zero (Nat.cast_ne_zero.mpr (2 * n).factorial_ne_zero) ?_
  exact mul_ne_zero (pow_ne_zero n (by norm_num))
    (pow_ne_zero 2 (Nat.cast_ne_zero.mpr n.factorial_ne_zero))

end Helpers

section BoundaryAndParameterShifts

variable (K : Type*) [Field K] [CharZero K]

/-- Boundary `α = -1` factorization of generalized Jacobi polynomials: for every `n : ℕ`,
`P_{n + 1}^{(-1, β)}(X) = ((n + 1 + β) / (2 * (n + 1))) * (X - 1) * P_n^{(1, β)}(X)`. -/
theorem jacobiPoly_neg_one_succ (β : K) (n : ℕ) :
    jacobiPoly K (-1) β (n + 1) =
      C (((n : K) + 1 + β) / (2 * ((n : K) + 1))) * (X - 1) * jacobiPoly K 1 β n := by
  rw [jacobiPoly_eq_sum_sub_one, jacobiPoly_eq_sum_sub_one, sum_range_succ']
  have hzero : Ring.choose ((-1 : K) + ((n + 1 : ℕ) : K)) (n + 1) = 0 := by
    rw [show (-1 : K) + ((n + 1 : ℕ) : K) = (n : K) by push_cast; ring, Ring.choose_natCast,
      Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n), Nat.cast_zero]
  rw [Nat.sub_zero, hzero, zero_mul, map_zero, zero_mul, add_zero, mul_sum]
  refine sum_congr rfl fun r hr ↦ ?_
  have hrn : r ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hr)
  have hn1 : ((n : K) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have hr1 : ((r : K) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero r
  have hnat : ((r : K) + 1) * Ring.choose ((1 : K) + (n : K)) (n - r) =
      ((n : K) + 1) * Ring.choose (n : K) (n - r) := by
    rw [show (1 : K) + (n : K) = ((n + 1 : ℕ) : K) by push_cast; ring, Ring.choose_natCast,
      Ring.choose_natCast, ← Nat.choose_symm (by omega : n - r ≤ n + 1),
      show n + 1 - (n - r) = r + 1 by omega, Nat.choose_symm hrn]
    have hmul : (r + 1) * (n + 1).choose (r + 1) = (n + 1) * n.choose r := by
      simpa [mul_comm] using (Nat.add_one_mul_choose_eq n r).symm
    exact_mod_cast hmul
  have hch := succ_mul_choose_eq_sub (((n + 1 : ℕ) : K) + (-1 : K) + β + ((r + 1 : ℕ) : K)) r
  have harg1 : ((n + 1 : ℕ) : K) + (-1 : K) + β + ((r + 1 : ℕ) : K) - (r : K) =
      (n : K) + 1 + β := by push_cast; ring
  have harg2 : ((n + 1 : ℕ) : K) + (-1 : K) + β + ((r + 1 : ℕ) : K) =
      (n : K) + 1 + β + (r : K) := by push_cast; ring
  rw [harg1, harg2] at hch
  have hscalar : Ring.choose ((-1 : K) + ((n + 1 : ℕ) : K)) (n + 1 - (r + 1)) *
      Ring.choose (((n + 1 : ℕ) : K) + (-1 : K) + β + ((r + 1 : ℕ) : K)) (r + 1) =
      ((n : K) + 1 + β) / ((n : K) + 1) *
        (Ring.choose ((1 : K) + (n : K)) (n - r) *
          Ring.choose ((n : K) + 1 + β + (r : K)) r) := by
    rw [show n + 1 - (r + 1) = n - r by omega,
      show (-1 : K) + ((n + 1 : ℕ) : K) = (n : K) by push_cast; ring, harg2]
    have hprod : ((r : K) + 1) * ((n : K) + 1) *
        (Ring.choose (n : K) (n - r) * Ring.choose ((n : K) + 1 + β + (r : K)) (r + 1)) =
        ((r : K) + 1) * (((n : K) + 1 + β) *
          (Ring.choose ((1 : K) + (n : K)) (n - r) *
            Ring.choose ((n : K) + 1 + β + (r : K)) r)) := by
      calc ((r : K) + 1) * ((n : K) + 1) *
              (Ring.choose (n : K) (n - r) * Ring.choose ((n : K) + 1 + β + (r : K)) (r + 1))
          = (((n : K) + 1) * Ring.choose (n : K) (n - r)) *
              (((r : K) + 1) * Ring.choose ((n : K) + 1 + β + (r : K)) (r + 1)) := by ring
        _ = (((r : K) + 1) * Ring.choose ((1 : K) + (n : K)) (n - r)) *
              (((n : K) + 1 + β) * Ring.choose ((n : K) + 1 + β + (r : K)) r) := by
            rw [← hnat, hch]
        _ = _ := by ring
    have hmul' : ((n : K) + 1) *
        (Ring.choose (n : K) (n - r) * Ring.choose ((n : K) + 1 + β + (r : K)) (r + 1)) =
        ((n : K) + 1 + β) *
          (Ring.choose ((1 : K) + (n : K)) (n - r) *
            Ring.choose ((n : K) + 1 + β + (r : K)) r) :=
      mul_left_cancel₀ hr1 (by linear_combination hprod)
    field_simp [hn1]
    linear_combination hmul'
  have hpow : C (((n : K) + 1 + β) / (2 * ((n : K) + 1))) * (X - 1) =
      C (((n : K) + 1 + β) / ((n : K) + 1)) * (C (2 : K)⁻¹ * (X - 1)) := by
    rw [← mul_assoc, ← map_mul]
    congr 2; field_simp [hn1]
  rw [hpow, pow_succ', hscalar, map_mul]
  ring

/-- General Szegő parameter-shift identity in `β` (cleared denominator form) over any
characteristic-zero field `K`:
`(2(n + 1) + α + β) P_{n + 1}^{(α, β - 1)} = (n + 1 + α + β) P_{n + 1}^{(α, β)}
  + (n + 1 + α) P_n^{(α, β)}`. -/
theorem jacobiPoly_param_shift_beta_cleared (α β : K) (n : ℕ) :
    C (2 * ((n : K) + 1) + α + β) * jacobiPoly K α (β - 1) (n + 1) =
      C ((n : K) + 1 + α + β) * jacobiPoly K α β (n + 1) +
        C ((n : K) + 1 + α) * jacobiPoly K α β n := by
  let A : K[X] := C (2 : K)⁻¹ * (X - 1)
  rw [jacobiPoly_eq_sum_sub_one, jacobiPoly_eq_sum_sub_one, jacobiPoly_eq_sum_sub_one]
  change C (2 * ((n : K) + 1) + α + β) * ∑ j ∈ range (n + 2),
      C (Ring.choose (α + ((n + 1 : ℕ) : K)) (n + 1 - j) *
        Ring.choose (((n + 1 : ℕ) : K) + α + (β - 1) + j) j) * A ^ j =
    C ((n : K) + 1 + α + β) * ∑ j ∈ range (n + 2),
      C (Ring.choose (α + ((n + 1 : ℕ) : K)) (n + 1 - j) *
        Ring.choose (((n + 1 : ℕ) : K) + α + β + j) j) * A ^ j +
    C ((n : K) + 1 + α) * ∑ j ∈ range (n + 1),
      C (Ring.choose (α + (n : K)) (n - j) *
        Ring.choose ((n : K) + α + β + j) j) * A ^ j
  rw [mul_sum, mul_sum, mul_sum, sum_range_succ _ (n + 1), sum_range_succ _ (n + 1)]
  rw [show ∀ (a b c : K[X]), a + b + c = (a + c) + b from fun _ _ _ ↦ by ring, ← sum_add_distrib]
  congr 1
  · refine sum_congr rfl fun j hj ↦ ?_
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hj)
    have h1 := succ_mul_choose (α + ((n + 1 : ℕ) : K)) (n - j)
    rw [show n - j + 1 = n + 1 - j by omega, Nat.cast_sub hjn,
      show α + ((n + 1 : ℕ) : K) - 1 = α + (n : K) by push_cast; ring] at h1
    have h2 := sub_mul_choose_eq_mul_choose_sub ((n : K) + 1 + α + β + (j : K)) j
    rw [show (n : K) + 1 + α + β + (j : K) - (j : K) = (n : K) + 1 + α + β by ring,
      show (n : K) + 1 + α + β + (j : K) - 1 = (n : K) + α + β + (j : K) by ring] at h2
    have hscalar : (2 * ((n : K) + 1) + α + β) *
        (Ring.choose (α + ((n + 1 : ℕ) : K)) (n + 1 - j) *
          Ring.choose (((n + 1 : ℕ) : K) + α + (β - 1) + (j : K)) j) =
        ((n : K) + 1 + α + β) *
          (Ring.choose (α + ((n + 1 : ℕ) : K)) (n + 1 - j) *
            Ring.choose (((n + 1 : ℕ) : K) + α + β + (j : K)) j) +
        ((n : K) + 1 + α) *
          (Ring.choose (α + (n : K)) (n - j) *
            Ring.choose ((n : K) + α + β + (j : K)) j) := by
      rw [show ((n + 1 : ℕ) : K) + α + (β - 1) + (j : K) = (n : K) + α + β + (j : K) by
          push_cast; ring,
        show ((n + 1 : ℕ) : K) + α + β + (j : K) = (n : K) + 1 + α + β + (j : K) by
          push_cast; ring]
      push_cast at h1 ⊢
      rw [show α + ((n : K) + 1) = α + (n : K) + 1 by ring] at h1 ⊢
      linear_combination Ring.choose ((n : K) + α + β + (j : K)) j * h1 -
        Ring.choose (α + (n : K) + 1) (n + 1 - j) * h2
    simp only [← mul_assoc, ← map_mul, ← add_mul, ← map_add]
    congr 2
    linear_combination hscalar
  · have htop := sub_mul_choose_eq_mul_choose_sub
      (((n + 1 : ℕ) : K) + α + β + ((n + 1 : ℕ) : K)) (n + 1)
    rw [show ((n + 1 : ℕ) : K) + α + β + ((n + 1 : ℕ) : K) - ((n + 1 : ℕ) : K) =
        (n : K) + 1 + α + β by push_cast; ring,
      show ((n + 1 : ℕ) : K) + α + β + ((n + 1 : ℕ) : K) - 1 =
        ((n + 1 : ℕ) : K) + α + (β - 1) + ((n + 1 : ℕ) : K) by push_cast; ring] at htop
    simp only [Nat.sub_self, Ring.choose_zero_right, one_mul, ← mul_assoc, ← map_mul]
    congr 2
    push_cast at htop ⊢
    linear_combination -htop

/-- Divided `β`-parameter shift at `α = -1`:
`P_{n + 1}^{(-1, β)} = ((n + 1 + β) / (2(n + 1) + β)) P_{n + 1}^{(-1, β + 1)}
  + (n / (2(n + 1) + β)) P_n^{(-1, β + 1)}` whenever `2(n + 1) + β ≠ 0`. -/
theorem jacobiPoly_neg_one_param_shift_right (β : K) (n : ℕ)
    (hden : 2 * ((n : K) + 1) + β ≠ 0) :
    jacobiPoly K (-1) β (n + 1) =
      C (((n : K) + 1 + β) / (2 * ((n : K) + 1) + β)) * jacobiPoly K (-1) (β + 1) (n + 1) +
        C ((n : K) / (2 * ((n : K) + 1) + β)) * jacobiPoly K (-1) (β + 1) n := by
  have h := jacobiPoly_param_shift_beta_cleared K (-1) (β + 1) n
  rw [add_sub_cancel_right, show 2 * ((n : K) + 1) + (-1) + (β + 1) = 2 * ((n : K) + 1) + β by ring,
    show (n : K) + 1 + (-1) + (β + 1) = (n : K) + 1 + β by ring,
    show (n : K) + 1 + (-1) = (n : K) by ring] at h
  apply mul_left_cancel₀ (show C (2 * ((n : K) + 1) + β) ≠ 0 by rwa [Ne, C_eq_zero])
  rw [h, mul_add, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, mul_div_cancel₀ _ hden,
    mul_div_cancel₀ _ hden]

/-- Multiplication by `(X + 1) / 2` lowering `β + 1` to `β` (cleared denominator form) over any
characteristic-zero field `K`:
`(2n + α + β + 2) ((X + 1) / 2) P_n^{(α, β + 1)} = (n + 1) P_{n + 1}^{(α, β)}
  + (n + β + 1) P_n^{(α, β)}`. -/
theorem one_add_X_mul_jacobiPoly_cleared (α β : K) (n : ℕ) :
    C (2 * (n : K) + α + β + 2) * (C (2 : K)⁻¹ * (X + 1)) * jacobiPoly K α (β + 1) n =
      C ((n : K) + 1) * jacobiPoly K α β (n + 1) +
        C ((n : K) + β + 1) * jacobiPoly K α β n := by
  let A : K[X] := C (2 : K)⁻¹ * (X - 1)
  let B : K[X] := C (2 : K)⁻¹ * (X + 1)
  have hBA : B - A = 1 := half_sub_half_eq_one
  have hL : C (2 * (n : K) + α + β + 2) * B * jacobiPoly K α (β + 1) n =
      ∑ j ∈ range (n + 1),
        C ((2 * (n : K) + α + β + 2) *
          (Ring.choose (α + n) j * Ring.choose (β + 1 + n) (n - j))) *
          (A ^ (n - j) * B ^ (j + 1)) := by
    rw [jacobiPoly_def, mul_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    change C (2 * (n : K) + α + β + 2) * B *
        (C (Ring.choose (α + n) j * Ring.choose (β + 1 + n) (n - j)) * A ^ (n - j) * B ^ j) = _
    simp only [map_mul, pow_succ]; ring
  have hR1 : C ((n : K) + 1) * jacobiPoly K α β (n + 1) =
      C (((n : K) + 1) * Ring.choose (β + ((n + 1 : ℕ) : K)) (n + 1)) * A ^ (n + 1) +
      ∑ j ∈ range (n + 1),
        C (((n : K) + 1) * (Ring.choose (α + ((n + 1 : ℕ) : K)) (j + 1) *
          Ring.choose (β + ((n + 1 : ℕ) : K)) (n - j))) *
          (A ^ (n - j) * B ^ (j + 1)) := by
    rw [jacobiPoly_def, sum_range_succ', mul_add, mul_sum, add_comm]
    congr 1
    · change C ((n : K) + 1) * (C (Ring.choose (α + ((n + 1 : ℕ) : K)) 0 *
          Ring.choose (β + ((n + 1 : ℕ) : K)) (n + 1 - 0)) * A ^ (n + 1 - 0) * B ^ 0) = _
      simp only [Nat.sub_zero, Ring.choose_zero_right, one_mul, pow_zero, mul_one, map_mul]
      ring
    · refine sum_congr rfl fun j _ ↦ ?_
      change C ((n : K) + 1) * (C (Ring.choose (α + ((n + 1 : ℕ) : K)) (j + 1) *
          Ring.choose (β + ((n + 1 : ℕ) : K)) (n + 1 - (j + 1))) *
          A ^ (n + 1 - (j + 1)) * B ^ (j + 1)) = _
      simp only [Nat.succ_sub_succ_eq_sub, map_mul, pow_succ]; ring
  have hR2 : C ((n : K) + β + 1) * jacobiPoly K α β n =
      -C (((n : K) + β + 1) * Ring.choose (β + (n : K)) n) * A ^ (n + 1) +
      ∑ j ∈ range (n + 1),
        C (((n : K) + β + 1) * Ring.choose (α + n) j * Ring.choose (β + n) (n - j) -
          if j < n then
            ((n : K) + β + 1) * Ring.choose (α + n) (j + 1) * Ring.choose (β + n) (n - 1 - j)
          else 0) * (A ^ (n - j) * B ^ (j + 1)) := by
    have hmul : C ((n : K) + β + 1) * jacobiPoly K α β n =
        C ((n : K) + β + 1) * B * jacobiPoly K α β n -
        C ((n : K) + β + 1) * A * jacobiPoly K α β n := by
      linear_combination -(C ((n : K) + β + 1) * jacobiPoly K α β n) * hBA
    rw [hmul, jacobiPoly_def, mul_sum, mul_sum]
    have hBpart : ∑ k ∈ range (n + 1),
        C ((n : K) + β + 1) * B *
          (C (Ring.choose (α + n) k * Ring.choose (β + n) (n - k)) * A ^ (n - k) * B ^ k) =
        ∑ j ∈ range (n + 1),
          C (((n : K) + β + 1) * Ring.choose (α + n) j * Ring.choose (β + n) (n - j)) *
            (A ^ (n - j) * B ^ (j + 1)) :=
      sum_congr rfl fun j _ ↦ by simp only [map_mul, pow_succ]; ring
    have hApart : ∑ k ∈ range (n + 1),
        C ((n : K) + β + 1) * A *
          (C (Ring.choose (α + n) k * Ring.choose (β + n) (n - k)) * A ^ (n - k) * B ^ k) =
        C (((n : K) + β + 1) * Ring.choose (β + (n : K)) n) * A ^ (n + 1) +
        ∑ j ∈ range (n + 1),
          C (if j < n then
            ((n : K) + β + 1) * Ring.choose (α + n) (j + 1) * Ring.choose (β + n) (n - 1 - j)
          else 0) * (A ^ (n - j) * B ^ (j + 1)) := by
      rw [sum_range_succ' _ n, add_comm]
      congr 1
      · simp only [Nat.sub_zero, Ring.choose_zero_right, one_mul, pow_zero, mul_one, map_mul,
          pow_succ]; ring
      · rw [sum_range_succ]
        simp only [lt_irrefl, ↓reduceIte, map_zero, zero_mul, add_zero]
        refine sum_congr rfl fun j hj ↦ ?_
        have hjn : j < n := mem_range.mp hj
        simp only [hjn, ↓reduceIte, map_mul, show n - (j + 1) = n - 1 - j by omega,
          show n - j = (n - 1 - j) + 1 by omega, pow_succ]; ring
    rw [hBpart, hApart]
    have hsub : ∀ (a b c : K[X]), a - (b + c) = -b + (a - c) := fun _ _ _ ↦ by ring
    rw [hsub, ← sum_sub_distrib, neg_mul]
    congr 1
    refine sum_congr rfl fun j _ ↦ by rw [← sub_mul, ← map_sub]
  change C (2 * (n : K) + α + β + 2) * B * jacobiPoly K α (β + 1) n = _
  rw [hL, hR1, hR2]
  have hzero : C (((n : K) + 1) * Ring.choose (β + ((n + 1 : ℕ) : K)) (n + 1)) * A ^ (n + 1) +
      -C (((n : K) + β + 1) * Ring.choose (β + (n : K)) n) * A ^ (n + 1) = 0 := by
    have h := succ_mul_choose (β + ((n + 1 : ℕ) : K)) n
    rw [show β + ((n + 1 : ℕ) : K) - 1 = β + (n : K) by push_cast; ring] at h
    have h' : ((n : K) + 1) * Ring.choose (β + ((n + 1 : ℕ) : K)) (n + 1) =
        ((n : K) + β + 1) * Ring.choose (β + (n : K)) n := by
      push_cast at h ⊢; linear_combination h
    rw [h']; ring
  rw [show ∀ (a b c d : K[X]), (a + b) + (c + d) = (a + c) + (b + d) from fun _ _ _ _ ↦ by ring,
    hzero, zero_add, ← sum_add_distrib]
  refine sum_congr rfl fun j hj ↦ ?_
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hj)
  rw [← add_mul, ← map_add]
  congr 2
  have hβeq : β + ((n + 1 : ℕ) : K) = β + 1 + (n : K) := by push_cast; ring
  have hαeq : α + ((n + 1 : ℕ) : K) = (α + (n : K)) + 1 := by push_cast; ring
  have h1 := sub_mul_choose_eq_mul_choose_sub (β + 1 + (n : K)) (n - j)
  rw [Nat.cast_sub hjn, show β + 1 + (n : K) - ((n : K) - (j : K)) = β + 1 + (j : K) by ring,
    show β + 1 + (n : K) - 1 = β + (n : K) by ring] at h1
  have hαpas := Ring.choose_succ_succ (α + (n : K)) j
  have hαstep := succ_mul_choose_eq_sub (α + (n : K)) j
  rw [hβeq, hαeq, hαpas]
  by_cases hlt : j < n
  · simp only [hlt, ↓reduceIte]
    have h2 := succ_mul_choose (β + 1 + (n : K)) (n - 1 - j)
    have hsub1 : ((n - 1 - j : ℕ) : K) + 1 = (n : K) - (j : K) := by
      rw [Nat.cast_sub (by omega : j ≤ n - 1), Nat.cast_sub (by omega : 1 ≤ n)]
      push_cast; ring
    rw [show n - 1 - j + 1 = n - j by omega, hsub1,
      show β + 1 + (n : K) - 1 = β + (n : K) by ring] at h2
    linear_combination Ring.choose (α + n) j * h1 -
      Ring.choose (α + n) (j + 1) * h2 - Ring.choose (β + 1 + n) (n - j) * hαstep
  · have hjeq : j = n := by omega
    subst hjeq
    simp only [lt_irrefl, ↓reduceIte, Nat.sub_self, Ring.choose_zero_right, mul_one, sub_zero]
    linear_combination -hαstep

/-- Divided multiplication by `(X + 1) / 2` at `α = -1`:
`((X + 1) / 2) P_n^{(-1, β + 1)} = ((n + 1) / (2n + β + 1)) P_{n + 1}^{(-1, β)}
  + ((n + β + 1) / (2n + β + 1)) P_n^{(-1, β)}` whenever `2n + β + 1 ≠ 0`. -/
theorem half_one_add_X_mul_jacobiPoly_neg_one (β : K) (n : ℕ)
    (hden : 2 * (n : K) + β + 1 ≠ 0) :
    C (2 : K)⁻¹ * (X + 1) * jacobiPoly K (-1) (β + 1) n =
      C (((n : K) + 1) / (2 * (n : K) + β + 1)) * jacobiPoly K (-1) β (n + 1) +
        C (((n : K) + β + 1) / (2 * (n : K) + β + 1)) * jacobiPoly K (-1) β n := by
  have h := one_add_X_mul_jacobiPoly_cleared K (-1) β n
  rw [show 2 * (n : K) + (-1) + β + 2 = 2 * (n : K) + β + 1 by ring, mul_assoc] at h
  apply mul_left_cancel₀ (show C (2 * (n : K) + β + 1) ≠ 0 by rwa [Ne, C_eq_zero])
  rw [h, mul_add, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, mul_div_cancel₀ _ hden,
    mul_div_cancel₀ _ hden]

/-- General Szegő parameter-shift identity in `α` (cleared denominator form) over any
characteristic-zero field `K`:
`(2(n + 1) + α + β) P_{n + 1}^{(α - 1, β)} = (n + 1 + α + β) P_{n + 1}^{(α, β)}
  - (n + 1 + β) P_n^{(α, β)}`. -/
theorem jacobiPoly_param_shift_alpha_cleared (α β : K) (n : ℕ) :
    C (2 * ((n : K) + 1) + α + β) * jacobiPoly K (α - 1) β (n + 1) =
      C ((n : K) + 1 + α + β) * jacobiPoly K α β (n + 1) -
        C ((n : K) + 1 + β) * jacobiPoly K α β n := by
  have h := congrArg (fun P : K[X] ↦ P.comp (-X)) (jacobiPoly_param_shift_beta_cleared K β α n)
  simp only [mul_comp, add_comp, C_comp, jacobiPoly_comp_neg_X] at h
  have hsign : C ((-1 : K) ^ (n + 1)) * C ((-1 : K) ^ (n + 1)) = 1 := by
    rw [← map_mul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, map_one]
  have hsign' : C ((-1 : K) ^ (n + 1)) * C ((-1 : K) ^ n) = -1 := by
    rw [← map_mul, ← pow_add, show n + 1 + n = 2 * n + 1 by omega, pow_succ, pow_mul, neg_one_sq,
      one_pow, one_mul, map_neg, map_one]
  have hmul := congrArg (C ((-1 : K) ^ (n + 1)) * ·) h
  rw [show 2 * ((n : K) + 1) + β + α = 2 * ((n : K) + 1) + α + β by ring,
    show (n : K) + 1 + β + α = (n : K) + 1 + α + β by ring] at hmul
  linear_combination hmul -
    (C (2 * ((n : K) + 1) + α + β) * jacobiPoly K (α - 1) β (n + 1) -
      C ((n : K) + 1 + α + β) * jacobiPoly K α β (n + 1)) * hsign +
    (C ((n : K) + 1 + β) * jacobiPoly K α β n) * hsign'

/-- Difference identity relating `α = 0` to `α = -1` (cleared denominator form):
`(n + 1 + β) (P_{n + 1}^{(0, β)} - P_n^{(0, β)}) = (2(n + 1) + β) P_{n + 1}^{(-1, β)}`. -/
theorem jacobiPoly_zero_sub_prev_eq_neg_one_cleared (β : K) (n : ℕ) :
    C ((n : K) + 1 + β) * (jacobiPoly K 0 β (n + 1) - jacobiPoly K 0 β n) =
      C (2 * ((n : K) + 1) + β) * jacobiPoly K (-1) β (n + 1) := by
  have h := jacobiPoly_param_shift_alpha_cleared K 0 β n
  rw [zero_sub, add_zero, add_zero] at h
  linear_combination -h

/-- Divided difference identity relating `α = 0` to `α = -1`:
`P_{n + 1}^{(0, β)} - P_n^{(0, β)} = ((2(n + 1) + β) / (n + 1 + β)) P_{n + 1}^{(-1, β)}`
whenever `n + 1 + β ≠ 0`. -/
theorem jacobiPoly_zero_sub_prev_eq_neg_one (β : K) (n : ℕ) (hden : (n : K) + 1 + β ≠ 0) :
    jacobiPoly K 0 β (n + 1) - jacobiPoly K 0 β n =
      C ((2 * ((n : K) + 1) + β) / ((n : K) + 1 + β)) * jacobiPoly K (-1) β (n + 1) := by
  apply mul_left_cancel₀ (show C ((n : K) + 1 + β) ≠ 0 by rwa [Ne, C_eq_zero])
  rw [jacobiPoly_zero_sub_prev_eq_neg_one_cleared, ← mul_assoc, ← map_mul, mul_div_cancel₀ _ hden]

/-- Step-two `β`-shift relation at `α = -1` for `m + 1`:
`(m + β + 2) ((X + 1) / 2) P_{m + 1}^{(-1, β + 2)} + m ((X + 1) / 2) P_m^{(-1, β + 2)}
  = (m + 2) P_{m + 2}^{(-1, β)} + (m + β + 2) P_{m + 1}^{(-1, β)}`. -/
theorem jacobiPoly_neg_one_beta_step_two (β : K) (m : ℕ) :
    C ((m : K) + β + 2) * (C (2 : K)⁻¹ * (X + 1)) * jacobiPoly K (-1) (β + 2) (m + 1) +
      C (m : K) * (C (2 : K)⁻¹ * (X + 1)) * jacobiPoly K (-1) (β + 2) m =
      C ((m : K) + 2) * jacobiPoly K (-1) β (m + 2) +
        C ((m : K) + β + 2) * jacobiPoly K (-1) β (m + 1) := by
  have h1 := jacobiPoly_param_shift_beta_cleared K (-1) (β + 2) m
  have h2 := one_add_X_mul_jacobiPoly_cleared K (-1) β (m + 1)
  rw [show β + 2 - 1 = β + 1 by ring,
    show 2 * ((m : K) + 1) + (-1) + (β + 2) = 2 * (m : K) + β + 3 by ring,
    show (m : K) + 1 + (-1) + (β + 2) = (m : K) + β + 2 by ring,
    show (m : K) + 1 + (-1) = (m : K) by ring] at h1
  rw [show 2 * ((m + 1 : ℕ) : K) + (-1) + β + 2 = 2 * (m : K) + β + 3 by push_cast; ring,
    show ((m + 1 : ℕ) : K) + 1 = (m : K) + 2 by push_cast; ring,
    show ((m + 1 : ℕ) : K) + β + 1 = (m : K) + β + 2 by push_cast; ring] at h2
  linear_combination -(C (2 : K)⁻¹ * (X + 1)) * h1 + h2

/-- Degree-zero boundary case of the step-two `β`-shift relation at `α = -1`:
`(β + 1) ((X + 1) / 2) P_0^{(-1, β + 2)} = P_1^{(-1, β)} + (β + 1) P_0^{(-1, β)}`. -/
theorem jacobiPoly_neg_one_beta_step_two_zero (β : K) :
    C (β + 1) * (C (2 : K)⁻¹ * (X + 1)) * jacobiPoly K (-1) (β + 2) 0 =
      jacobiPoly K (-1) β 1 + C (β + 1) * jacobiPoly K (-1) β 0 := by
  rw [jacobiPoly_zero, jacobiPoly_one, jacobiPoly_zero, mul_one, mul_one]
  have h1 : ((-1 : K) + β + 2) / 2 = (β + 1) * 2⁻¹ := by ring
  have h2 : ((-1 : K) - β) / 2 + (β + 1) = (β + 1) * 2⁻¹ := by ring
  calc C (β + 1) * (C (2 : K)⁻¹ * (X + 1))
      = C ((β + 1) * 2⁻¹) * X + C ((β + 1) * 2⁻¹) := by rw [map_mul]; ring
    _ = C (((-1 : K) + β + 2) / 2) * X + C (((-1 : K) - β) / 2 + (β + 1)) := by rw [h1, h2]
    _ = C (((-1 : K) + β + 2) / 2) * X + C (((-1 : K) - β) / 2) + C (β + 1) := by
        rw [map_add]; ring

end BoundaryAndParameterShifts

section DifferentialShiftAndThreeTerm

variable (K : Type*) [Field K] [CharZero K]

/-- Differential parameter-shift identity over any characteristic-zero field `K`:
`(X + 1) (P_n^{(α, β)})' + β P_n^{(α, β)} = (n + β) P_n^{(α + 1, β - 1)}`. -/
theorem jacobiPoly_differential_shift (α β : K) (n : ℕ) :
    (X + 1) * (jacobiPoly K α β n).derivative + C β * jacobiPoly K α β n =
      C ((n : K) + β) * jacobiPoly K (α + 1) (β - 1) n := by
  let A : K[X] := C (2 : K)⁻¹ * (X - 1)
  let B : K[X] := C (2 : K)⁻¹ * (X + 1)
  have h2B : X + 1 = C (2 : K) * B := by
    simpa [B] using (two_mul_half_linear (1 : K)).symm
  have hAd : A.derivative = C (2 : K)⁻¹ := by simp [A]
  have hBd : B.derivative = C (2 : K)⁻¹ := by simp [B]
  have h2i : (C (2 : K) * C (2 : K)⁻¹ : K[X]) = 1 := by
    rw [← map_mul, mul_inv_cancel₀ two_ne_zero, map_one]
  have hmon : ∀ k ≤ n, (X + 1) * (A ^ (n - k) * B ^ k).derivative + C β * (A ^ (n - k) * B ^ k) =
      (if k < n then C ((n - k : K)) * (A ^ (n - k - 1) * B ^ (k + 1)) else 0) +
      C ((k : K) + β) * (A ^ (n - k) * B ^ k) := fun k hk ↦ by
    rw [derivative_mul, derivative_pow, derivative_pow, hAd, hBd, h2B]
    have hterm1 :
        C (2 : K) * B * (C ((n - k : ℕ) : K) * A ^ (n - k - 1) * C (2 : K)⁻¹ * B ^ k) =
        if k < n then C ((n - k : K)) * (A ^ (n - k - 1) * B ^ (k + 1)) else 0 := by
      split_ifs with hlt
      · rw [Nat.cast_sub hk]
        calc C (2 : K) * B * (C ((n : K) - k) * A ^ (n - k - 1) * C (2 : K)⁻¹ * B ^ k)
            = (C (2 : K) * C (2 : K)⁻¹) * (C ((n : K) - k) * (A ^ (n - k - 1) * (B * B ^ k))) := by
              ring
          _ = C ((n : K) - k) * (A ^ (n - k - 1) * B ^ (k + 1)) := by rw [h2i, one_mul, pow_succ']
      · have heq : n - k = 0 := by omega
        rw [heq]; simp
    have hterm2 :
        C (2 : K) * B * (A ^ (n - k) * (C (k : K) * B ^ (k - 1) * C (2 : K)⁻¹)) =
        C (k : K) * (A ^ (n - k) * B ^ k) := by
      cases k with
      | zero => simp
      | succ r =>
        rw [Nat.add_sub_cancel]
        calc C (2 : K) * B * (A ^ (n - (r + 1)) * (C ((r + 1 : ℕ) : K) * B ^ r * C (2 : K)⁻¹))
            = (C (2 : K) * C (2 : K)⁻¹) *
                (C ((r + 1 : ℕ) : K) * (A ^ (n - (r + 1)) * (B * B ^ r))) := by ring
          _ = C ((r + 1 : ℕ) : K) * (A ^ (n - (r + 1)) * B ^ (r + 1)) := by
              rw [h2i, one_mul, pow_succ']
    rw [mul_add, hterm1, hterm2, map_add]; ring
  have hP : jacobiPoly K α β n =
      ∑ k ∈ range (n + 1),
        C (Ring.choose (α + n) k * Ring.choose (β + n) (n - k)) * (A ^ (n - k) * B ^ k) := by
    rw [jacobiPoly_def]; refine sum_congr rfl fun k _ ↦ by ring
  rw [hP, derivative_sum, mul_sum, mul_sum, ← sum_add_distrib]
  have hsplit : ∑ k ∈ range (n + 1),
        ((X + 1) * (C (Ring.choose (α + n) k * Ring.choose (β + n) (n - k)) *
          (A ^ (n - k) * B ^ k)).derivative +
         C β * (C (Ring.choose (α + n) k * Ring.choose (β + n) (n - k)) *
          (A ^ (n - k) * B ^ k))) =
      (∑ k ∈ range (n + 1),
        if k < n then
          C ((n - k : K) * Ring.choose (α + n) k * Ring.choose (β + n) (n - k)) *
            (A ^ (n - k - 1) * B ^ (k + 1))
        else 0) +
      (∑ k ∈ range (n + 1),
        C (((k : K) + β) * Ring.choose (α + n) k * Ring.choose (β + n) (n - k)) *
          (A ^ (n - k) * B ^ k)) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    rw [derivative_C_mul]
    have hm := congrArg (C (Ring.choose (α + n) k * Ring.choose (β + n) (n - k)) * ·)
      (hmon k hkn)
    split_ifs at hm ⊢
    · simp only [map_mul] at hm ⊢; linear_combination hm
    · simp only [zero_add, map_mul] at hm ⊢; linear_combination hm
  have hshift : ∑ k ∈ range (n + 1),
      (if k < n then
        C ((n - k : K) * Ring.choose (α + n) k * Ring.choose (β + n) (n - k)) *
          (A ^ (n - k - 1) * B ^ (k + 1))
      else 0) =
      ∑ j ∈ range (n + 1),
        if 0 < j then
          C (((n : K) + 1 - j) * Ring.choose (α + n) (j - 1) *
            Ring.choose (β + n) (n + 1 - j)) * (A ^ (n - j) * B ^ j)
        else 0 := by
    rw [sum_range_succ, sum_range_succ']
    simp only [lt_irrefl, ↓reduceIte, add_zero]
    refine sum_congr rfl fun r hr ↦ ?_
    have hrn : r < n := mem_range.mp hr
    simp only [hrn, ↓reduceIte, Nat.succ_pos, Nat.add_sub_cancel,
      show n - r - 1 = n - (r + 1) by omega, show n + 1 - (r + 1) = n - r by omega,
      show (n : K) + 1 - ((r + 1 : ℕ) : K) = (n : K) - (r : K) by push_cast; ring]
  rw [hsplit, hshift, ← sum_add_distrib, jacobiPoly_def, mul_sum]
  refine sum_congr rfl fun j hj ↦ ?_
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hj)
  change (if 0 < j then _ else 0) + _ =
    C ((n : K) + β) * (C (Ring.choose (α + 1 + n) j * Ring.choose (β - 1 + n) (n - j)) *
      A ^ (n - j) * B ^ j)
  have hstep1 := sub_mul_choose_eq_mul_choose_sub (β + (n : K)) (n - j)
  rw [Nat.cast_sub hjn, show β + (n : K) - ((n : K) - (j : K)) = (j : K) + β by ring,
    show β + (n : K) - 1 = β - 1 + (n : K) by ring] at hstep1
  cases j with
  | zero =>
    simp only [lt_irrefl, ↓reduceIte, zero_add, Nat.sub_zero, Ring.choose_zero_right, mul_one,
      one_mul, Nat.cast_zero]
    have h0 : β * Ring.choose (β + (n : K)) n =
        ((n : K) + β) * Ring.choose (β - 1 + (n : K)) n := by
      simp only [Nat.cast_zero, zero_add, Nat.sub_zero] at hstep1
      linear_combination hstep1
    rw [h0, map_mul]; ring
  | succ r =>
    simp only [Nat.succ_pos, ↓reduceIte, Nat.add_sub_cancel]
    have hstep2 := succ_mul_choose (β + (n : K)) (n - (r + 1))
    rw [show n - (r + 1) + 1 = n + 1 - (r + 1) by omega, Nat.cast_sub hjn,
      show β + (n : K) - 1 = β - 1 + (n : K) by ring] at hstep2
    have hpas := Ring.choose_succ_succ (α + (n : K)) r
    rw [show α + 1 + (n : K) = (α + (n : K)) + 1 by ring, hpas]
    have hcoeff : ((n : K) + 1 - ((r + 1 : ℕ) : K)) * Ring.choose (α + (n : K)) r *
        Ring.choose (β + (n : K)) (n + 1 - (r + 1)) +
        (((r + 1 : ℕ) : K) + β) * Ring.choose (α + (n : K)) (r + 1) *
          Ring.choose (β + (n : K)) (n - (r + 1)) =
        ((n : K) + β) * ((Ring.choose (α + (n : K)) r + Ring.choose (α + (n : K)) (r + 1)) *
          Ring.choose (β - 1 + (n : K)) (n - (r + 1))) := by
      push_cast at hstep1 hstep2 ⊢
      linear_combination Ring.choose (α + (n : K)) r * hstep2 +
        Ring.choose (α + (n : K)) (r + 1) * hstep1
    rw [← add_mul, ← map_add, hcoeff, map_mul, map_mul]; ring

/-- Purely algebraic three-term recurrence for Jacobi polynomials (cleared denominator form) over
any characteristic-zero field `K`:
`2(n + 2)(n + α + β + 2)(2n + α + β + 2) P_{n + 2}^{(α, β)}
  = (2n + α + β + 3)((2n + α + β + 2)(2n + α + β + 4) X + (α^2 - β^2)) P_{n + 1}^{(α, β)}
    - 2(n + 1 + α)(n + 1 + β)(2n + α + β + 4) P_n^{(α, β)}`. -/
theorem jacobiPoly_three_term_cleared (α β : K) (n : ℕ) :
    C (2 * ((n : K) + 2) * ((n : K) + α + β + 2) * (2 * (n : K) + α + β + 2)) *
        jacobiPoly K α β (n + 2) =
      C (2 * (n : K) + α + β + 3) *
        (C ((2 * (n : K) + α + β + 2) * (2 * (n : K) + α + β + 4)) * X +
          C (α ^ 2 - β ^ 2)) * jacobiPoly K α β (n + 1) -
      C (2 * ((n : K) + 1 + α) * ((n : K) + 1 + β) * (2 * (n : K) + α + β + 4)) *
        jacobiPoly K α β n := by
  have hA := jacobiPoly_param_shift_beta_cleared K α (β + 1) n
  have hB1 := one_add_X_mul_jacobiPoly_cleared K α β (n + 1)
  have hB0 := one_add_X_mul_jacobiPoly_cleared K α β n
  rw [add_sub_cancel_right] at hA
  have h2B : C (2 : K) * (C (2 : K)⁻¹ * (X + 1)) = X + 1 := by
    simpa using two_mul_half_linear (1 : K)
  set s := 2 * (n : K) + α + β
  have hA' : C (s + 3) * jacobiPoly K α β (n + 1) =
      C ((n : K) + α + β + 2) * jacobiPoly K α (β + 1) (n + 1) +
        C ((n : K) + 1 + α) * jacobiPoly K α (β + 1) n := by
    rw [show s + 3 = 2 * ((n : K) + 1) + α + (β + 1) by ring,
      show (n : K) + α + β + 2 = (n : K) + 1 + α + (β + 1) by ring]
    exact hA
  have hB1' : C (s + 4) * (C (2 : K)⁻¹ * (X + 1)) * jacobiPoly K α (β + 1) (n + 1) =
      C ((n : K) + 2) * jacobiPoly K α β (n + 2) +
        C ((n : K) + β + 2) * jacobiPoly K α β (n + 1) := by
    rw [show s + 4 = 2 * ((n + 1 : ℕ) : K) + α + β + 2 by push_cast; ring,
      show (n : K) + 2 = ((n + 1 : ℕ) : K) + 1 by push_cast; ring,
      show (n : K) + β + 2 = ((n + 1 : ℕ) : K) + β + 1 by push_cast; ring]
    exact hB1
  have hB0' : C (s + 2) * (C (2 : K)⁻¹ * (X + 1)) * jacobiPoly K α (β + 1) n =
      C ((n : K) + 1) * jacobiPoly K α β (n + 1) +
        C ((n : K) + 1 + β) * jacobiPoly K α β n := by
    rw [show (n : K) + 1 + β = (n : K) + β + 1 by ring]
    exact hB0
  have hmid : (s + 3) * (s + 2) * (s + 4) -
      2 * ((n : K) + α + β + 2) * ((n : K) + β + 2) * (s + 2) -
      2 * ((n : K) + 1 + α) * ((n : K) + 1) * (s + 4) =
      (s + 3) * (α ^ 2 - β ^ 2) := by
    dsimp only [s]; ring
  have hCmid : C ((s + 3) * (s + 2) * (s + 4)) -
      C (2 * ((n : K) + α + β + 2) * ((n : K) + β + 2) * (s + 2)) -
      C (2 * ((n : K) + 1 + α) * ((n : K) + 1) * (s + 4)) =
      C ((s + 3) * (α ^ 2 - β ^ 2)) := by
    rw [← map_sub, ← map_sub, hmid]
  have hcomb := congrArg (C (2 * (s + 2) * (s + 4)) * (C (2 : K)⁻¹ * (X + 1)) * ·) hA'
  simp only [map_mul] at hcomb hCmid ⊢
  linear_combination -hcomb -
    C 2 * C ((n : K) + α + β + 2) * C (s + 2) * hB1' -
    C 2 * C ((n : K) + 1 + α) * C (s + 4) * hB0' +
    C (s + 3) * C (s + 2) * C (s + 4) * jacobiPoly K α β (n + 1) * h2B +
    jacobiPoly K α β (n + 1) * hCmid

/-- Divided three-term multiplication formula `X * P_{n + 1}^{(α, β)}` over any
characteristic-zero field `K` whenever the three denominators `2(n + 1) + α + β`,
`2(n + 1) + α + β + 1`, and `2(n + 1) + α + β + 2` are nonzero. -/
theorem X_mul_jacobiPoly_succ (α β : K) (n : ℕ)
    (hd0 : 2 * ((n : K) + 1) + α + β ≠ 0)
    (hd1 : 2 * ((n : K) + 1) + α + β + 1 ≠ 0)
    (hd2 : 2 * ((n : K) + 1) + α + β + 2 ≠ 0) :
    X * jacobiPoly K α β (n + 1) =
      C (2 * ((n : K) + 2) * ((n : K) + α + β + 2) /
          ((2 * ((n : K) + 1) + α + β + 1) * (2 * ((n : K) + 1) + α + β + 2))) *
        jacobiPoly K α β (n + 2) +
      C ((β ^ 2 - α ^ 2) /
          ((2 * ((n : K) + 1) + α + β) * (2 * ((n : K) + 1) + α + β + 2))) *
        jacobiPoly K α β (n + 1) +
      C (2 * ((n : K) + 1 + α) * ((n : K) + 1 + β) /
          ((2 * ((n : K) + 1) + α + β) * (2 * ((n : K) + 1) + α + β + 1))) *
        jacobiPoly K α β n := by
  set d0 := 2 * ((n : K) + 1) + α + β
  set d1 := 2 * ((n : K) + 1) + α + β + 1
  set d2 := 2 * ((n : K) + 1) + α + β + 2
  have hprod : d0 * d1 * d2 ≠ 0 := mul_ne_zero (mul_ne_zero hd0 hd1) hd2
  have hrec := jacobiPoly_three_term_cleared K α β n
  rw [show 2 * (n : K) + α + β + 2 = d0 by dsimp [d0]; ring,
    show 2 * (n : K) + α + β + 3 = d1 by dsimp [d1]; ring,
    show 2 * (n : K) + α + β + 4 = d2 by dsimp [d2]; ring] at hrec
  apply mul_left_cancel₀ (show C (d0 * d1 * d2) ≠ 0 by rwa [Ne, C_eq_zero])
  have hc1 : d0 * d1 * d2 * (2 * ((n : K) + 2) * ((n : K) + α + β + 2) / (d1 * d2)) =
      2 * ((n : K) + 2) * ((n : K) + α + β + 2) * d0 := by field_simp [hd1, hd2]
  have hc2 : d0 * d1 * d2 * ((β ^ 2 - α ^ 2) / (d0 * d2)) = d1 * (β ^ 2 - α ^ 2) := by
    field_simp [hd0, hd2]
  have hc3 : d0 * d1 * d2 * (2 * ((n : K) + 1 + α) * ((n : K) + 1 + β) / (d0 * d1)) =
      2 * ((n : K) + 1 + α) * ((n : K) + 1 + β) * d2 := by field_simp [hd0, hd1]
  conv_rhs =>
    rw [mul_add, mul_add, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, ← map_mul,
      hc1, hc2, hc3]
  simp only [map_mul, map_sub] at hrec ⊢
  linear_combination -hrec

/-- Divided three-term multiplication formula `X * P_{n + 1}^{(-1, β)}` at the boundary parameter
`α = -1` over any characteristic-zero field `K`. -/
theorem X_mul_jacobiPoly_neg_one_succ (β : K) (n : ℕ)
    (hd0 : 2 * (n : K) + β + 1 ≠ 0)
    (hd1 : 2 * (n : K) + β + 2 ≠ 0)
    (hd2 : 2 * (n : K) + β + 3 ≠ 0) :
    X * jacobiPoly K (-1) β (n + 1) =
      C (2 * ((n : K) + 2) * ((n : K) + β + 1) /
          ((2 * (n : K) + β + 2) * (2 * (n : K) + β + 3))) *
        jacobiPoly K (-1) β (n + 2) +
      C ((β ^ 2 - 1) / ((2 * (n : K) + β + 1) * (2 * (n : K) + β + 3))) *
        jacobiPoly K (-1) β (n + 1) +
      C (2 * (n : K) * ((n : K) + 1 + β) /
          ((2 * (n : K) + β + 1) * (2 * (n : K) + β + 2))) *
        jacobiPoly K (-1) β n := by
  have h := X_mul_jacobiPoly_succ K (-1) β n
    (by convert hd0 using 1; ring) (by convert hd1 using 1; ring) (by convert hd2 using 1; ring)
  rw [h]
  congr 1
  · congr 1
    · congr 2; ring
    · congr 2; ring
  · congr 2; ring

end DifferentialShiftAndThreeTerm

namespace Chebyshev

section ChebyshevBridges

/-- Exact integral of the `n`-th Chebyshev polynomial of the first kind over `[-1, 1]`:
`∫ x in (-1)..1, T_n(x) = 2 / (1 - n^2)` if `n` is even and `0` if `n` is odd. -/
theorem integral_eval_T_Icc (n : ℕ) :
    ∫ x in (-1 : ℝ)..1, (T ℝ n).eval x = if Even n then 2 / (1 - (n : ℝ) ^ 2) else 0 := by
  rcases n with _ | _ | m
  · simp; norm_num
  · have hF : ∀ x ∈ Set.uIcc (-1 : ℝ) 1,
        HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) ((T ℝ (1 : ℕ)).eval x) x := fun x _ ↦ by
      simpa using ((hasDerivAt_pow 2 x).div_const (2 : ℝ)).congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
      ((T ℝ (1 : ℕ)).continuous.intervalIntegrable (-1) 1)]
    simp
  · set a : ℝ := (2 * ((m : ℝ) + 3))⁻¹
    set b : ℝ := (2 * ((m : ℝ) + 1))⁻¹
    let F : ℝ[X] := Polynomial.C a * T ℝ ((m + 3 : ℕ) : ℤ) -
      Polynomial.C b * T ℝ ((m + 1 : ℕ) : ℤ)
    have hFderiv : F.derivative = T ℝ ((m + 2 : ℕ) : ℤ) := by
      have h1 : (T ℝ ((m + 3 : ℕ) : ℤ)).derivative =
          Polynomial.C ((m : ℝ) + 3) * U ℝ ((m + 2 : ℕ) : ℤ) := by
        rw [T_derivative_eq_U, show ((m + 3 : ℕ) : ℤ) - 1 = ((m + 2 : ℕ) : ℤ) by omega,
          Int.cast_natCast, ← Polynomial.C_eq_natCast]
        congr 2; push_cast; ring
      have h2 : (T ℝ ((m + 1 : ℕ) : ℤ)).derivative =
          Polynomial.C ((m : ℝ) + 1) * U ℝ (m : ℤ) := by
        rw [T_derivative_eq_U, show ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) by omega,
          Int.cast_natCast, ← Polynomial.C_eq_natCast]
        congr 2; push_cast; ring
      have hU := two_mul_T_eq_U_sub_U ℝ (m : ℤ)
      rw [show (m : ℤ) + 2 = ((m + 2 : ℕ) : ℤ) by omega] at hU
      have ha : a * ((m : ℝ) + 3) = (2 : ℝ)⁻¹ := by
        dsimp only [a]; field_simp [(by positivity : (m : ℝ) + 3 ≠ 0)]
      have hb : b * ((m : ℝ) + 1) = (2 : ℝ)⁻¹ := by
        dsimp only [b]; field_simp [(by positivity : (m : ℝ) + 1 ≠ 0)]
      have hhalf2 : (Polynomial.C (2 : ℝ)⁻¹ * 2 : ℝ[X]) = 1 := by
        rw [← Polynomial.C_ofNat, ← map_mul, inv_mul_cancel₀ two_ne_zero, map_one]
      dsimp only [F]
      rw [derivative_sub, derivative_C_mul, derivative_C_mul, h1, h2, ← mul_assoc, ← mul_assoc,
        ← map_mul, ← map_mul, ha, hb, ← mul_sub, ← hU]
      linear_combination T ℝ ((m + 2 : ℕ) : ℤ) * hhalf2
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ ↦ hFderiv ▸ F.hasDerivAt x)
      ((T ℝ ((m + 2 : ℕ) : ℤ)).continuous.intervalIntegrable (-1) 1)
    rw [hftc]
    have hF1 : F.eval 1 = a - b := by simp [F]
    have hFm1 : F.eval (-1) = a * ((m + 3 : ℕ) : ℤ).negOnePow -
        b * ((m + 1 : ℕ) : ℤ).negOnePow := by
      simp [F]
    rw [hF1, hFm1]
    have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
    have hm3 : (m : ℝ) + 3 ≠ 0 := by positivity
    by_cases hev : Even (m + 2)
    · simp only [hev, ↓reduceIte]
      have hodd1 : Odd (m + 1) := by
        rcases hev with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩
      have hodd3 : Odd (m + 3) := by
        rcases hev with ⟨k, hk⟩; exact ⟨k, by omega⟩
      have hn1 : (((m + 1 : ℕ) : ℤ).negOnePow : ℝ) = -1 := by
        rw [Int.cast_negOnePow_natCast]; exact hodd1.neg_one_pow
      have hn3 : (((m + 3 : ℕ) : ℤ).negOnePow : ℝ) = -1 := by
        rw [Int.cast_negOnePow_natCast]; exact hodd3.neg_one_pow
      rw [hn1, hn3]
      have hden : 1 - (((m + 2 : ℕ) : ℝ)) ^ 2 = -(((m : ℝ) + 1) * ((m : ℝ) + 3)) := by
        push_cast; ring
      rw [hden]
      dsimp only [a, b]
      field_simp [hm1, hm3]
      ring
    · simp only [hev, ↓reduceIte]
      have hev1 : Even (m + 1) := by
        rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
        · exact absurd ⟨k + 1, by omega⟩ hev
        · exact ⟨k + 1, by omega⟩
      have hev3 : Even (m + 3) := by
        rcases hev1 with ⟨k, hk⟩; exact ⟨k + 1, by omega⟩
      have hn1 : (((m + 1 : ℕ) : ℤ).negOnePow : ℝ) = 1 := by
        rw [Int.cast_negOnePow_natCast]; exact hev1.neg_one_pow
      have hn3 : (((m + 3 : ℕ) : ℤ).negOnePow : ℝ) = 1 := by
        rw [Int.cast_negOnePow_natCast]; exact hev3.neg_one_pow
      rw [hn1, hn3]; ring

/-- Iterated formal derivative of the Chebyshev polynomial `T_j` expressed as a Gegenbauer
polynomial over any characteristic-zero field `K`, for `1 ≤ i ≤ j`:
`derivative^[i] (T K j) = (2 ^ (i - 1) * j * (i - 1)!) * C_{j - i}^i`. -/
theorem iterate_derivative_T_eq_gegenbauerPoly (K : Type*) [Field K] [CharZero K]
    {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) :
    Polynomial.derivative^[i] (T K j) =
      Polynomial.C ((2 : K) ^ (i - 1) * (j : K) * ((i - 1).factorial : K)) *
        gegenbauerPoly K i (j - i) := by
  obtain ⟨r, rfl⟩ : ∃ r, i = r + 1 := ⟨i - 1, by omega⟩
  rw [Function.iterate_succ_apply, T_derivative_eq_U,
    show (j : ℤ) - 1 = ((j - 1 : ℕ) : ℤ) by omega, ← gegenbauerPoly_one_eq_chebyshevU,
    show ((j : ℤ) : K[X]) = Polynomial.C (j : K) by simp, iterate_derivative_C_mul,
    iterate_derivative_gegenbauerPoly (1 : K) (show r ≤ j - 1 by omega), ← mul_assoc, ← map_mul]
  have hpoch : ∀ m : ℕ, (ascPochhammer K m).eval (1 : K) = (m.factorial : K) := fun m ↦ by
    induction m with
    | zero => simp
    | succ k ih =>
      rw [ascPochhammer_succ_eval, ih, Nat.factorial_succ]
      push_cast; ring
  rw [hpoch r, Nat.add_sub_cancel, show (1 : K) + (r : K) = ((r + 1 : ℕ) : K) by push_cast; ring,
    show j - 1 - r = j - (r + 1) by omega]
  congr 2; ring

/-- Bridge between `T K n` and `jacobiPoly K (-(1 / 2)) (-(1 / 2)) n` over any characteristic-zero
field `K`: `Polynomial.C (Ring.choose (-(1 / 2) + n) n) * T K n = P_n^{(-1/2, -1/2)}`. -/
theorem T_eq_C_mul_jacobiPoly (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    Polynomial.C (Ring.choose (-(1 / 2 : K) + n) n) * T K n =
      jacobiPoly K (-(1 / 2)) (-(1 / 2)) n := by
  have hreg : ∀ k < n, (k : K) + n + (-(1 / 2 : K)) + (-(1 / 2 : K)) + 1 ≠ 0 := fun k hk ↦ by
    rw [show (k : K) + n + (-(1 / 2 : K)) + (-(1 / 2 : K)) + 1 = ((k + n : ℕ) : K) by
      push_cast; ring]
    exact Nat.cast_ne_zero.mpr (by omega)
  have hdeg : (T K n).natDegree ≤ n := by rw [natDegree_T]; simp
  have hode : (1 - X ^ 2) * (T K n).derivative.derivative +
      (Polynomial.C (-(1 / 2 : K) - (-(1 / 2 : K))) -
        Polynomial.C (-(1 / 2 : K) + (-(1 / 2 : K)) + 2) * X) * (T K n).derivative +
      Polynomial.C ((n : K) * ((n : K) + (-(1 / 2 : K)) + (-(1 / 2 : K)) + 1)) * T K n = 0 := by
    have hT := one_sub_X_sq_mul_derivative_derivative_T_eq_poly_in_T (R := K) (n : ℤ)
    rw [Function.iterate_succ_apply', Function.iterate_one] at hT
    rw [sub_self, map_zero, zero_sub, show -(1 / 2 : K) + -(1 / 2 : K) + 2 = 1 by ring, map_one,
      one_mul, show (n : K) + -(1 / 2 : K) + -(1 / 2 : K) + 1 = (n : K) by ring,
      show (n : K) * (n : K) = (n : K) ^ 2 by ring, map_pow, Polynomial.C_eq_natCast]
    push_cast at hT
    linear_combination hT
  have huniq := eq_C_mul_jacobiPoly_of_ode (K := K) (-(1 / 2)) (-(1 / 2)) n hreg hdeg hode
  set c := (T K n).coeff n / (jacobiPoly K (-(1 / 2)) (-(1 / 2)) n).coeff n
  have hev := congrArg (eval (1 : K)) huniq
  simp only [T_eval_one, eval_mul, eval_C, eval_one_jacobiPoly] at hev
  have hmul := congrArg (Polynomial.C (Ring.choose (-(1 / 2 : K) + n) n) * ·) huniq
  rw [← mul_assoc, ← map_mul, mul_comm (Ring.choose (-(1 / 2 : K) + n) n) c, ← hev, map_one,
    one_mul] at hmul
  exact hmul

/-- Divided Jacobi representation of `T K n` over any characteristic-zero field `K`:
`T K n = Polynomial.C (Ring.choose (-(1 / 2) + n) n)⁻¹ * P_n^{(-1/2, -1/2)}`. -/
theorem T_eq_C_inv_choose_mul_jacobiPoly (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    T K n =
      Polynomial.C (Ring.choose (-(1 / 2 : K) + n) n)⁻¹ * jacobiPoly K (-(1 / 2)) (-(1 / 2)) n := by
  have hne := choose_neg_half_add_ne_zero (K := K) n
  rw [← T_eq_C_mul_jacobiPoly K n, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hne, map_one, one_mul]

/-- **Rodrigues' differentiation formula** for Chebyshev polynomials of the first kind on `(-1, 1)`:
`T_i(x) / √(1 - x^2) = ((-1)^i * 2^i * i! / (2i)!) * d^i/dx^i [(1 - x^2)^(i - 1/2)]`. -/
theorem chebyshev_T_rodrigues (i : ℕ) {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    (T ℝ i).eval x / Real.sqrt (1 - x ^ 2) =
      (-1 : ℝ) ^ i * (2 : ℝ) ^ i * (i.factorial : ℝ) / ((2 * i).factorial : ℝ) *
        iteratedDeriv i (fun t : ℝ ↦ (1 - t ^ 2) ^ ((i : ℝ) - 1 / 2)) x := by
  have h1x : 0 < 1 - x := sub_pos.mpr hx.2
  have hx1 : 0 < 1 + x := by linarith [hx.1]
  have h1x2 : 0 < 1 - x ^ 2 := by nlinarith
  have hrod := jacobiWeight_mul_jacobiPoly_eq_iteratedDeriv (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ)) i hx
  have hw : jacobiWeight (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ)) x = (Real.sqrt (1 - x ^ 2))⁻¹ := by
    rw [jacobiWeight_def, ← Real.mul_rpow h1x.le hx1.le,
      show (1 - x) * (1 + x) = 1 - x ^ 2 by ring, Real.rpow_neg h1x2.le, Real.sqrt_eq_rpow]
  have hiter_eq :
      iteratedDeriv i (fun t : ℝ ↦ (1 - t) ^ (-(1 / 2 : ℝ) + i) * (1 + t) ^ (-(1 / 2 : ℝ) + i)) x =
      iteratedDeriv i (fun t : ℝ ↦ (1 - t ^ 2) ^ ((i : ℝ) - 1 / 2)) x := by
    refine Filter.EventuallyEq.iteratedDeriv_eq (n := i) ?_
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with t ht
    have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2.le
    have ht2 : 0 ≤ 1 + t := by linarith [ht.1]
    rw [← Real.mul_rpow ht1 ht2, show (1 - t) * (1 + t) = 1 - t ^ 2 by ring,
      show -(1 / 2 : ℝ) + (i : ℝ) = (i : ℝ) - 1 / 2 by ring]
  have hTJ : (jacobiPoly ℝ (-(1 / 2)) (-(1 / 2)) i).eval x =
      (((2 * i).factorial : ℝ) / ((4 : ℝ) ^ i * (i.factorial : ℝ) ^ 2)) * (T ℝ i).eval x := by
    rw [← T_eq_C_mul_jacobiPoly ℝ i, eval_mul, eval_C, choose_neg_half_add_eq_factorial]
  rw [hw, hiter_eq, hTJ] at hrod
  have h2i : ((2 * i).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (2 * i).factorial_ne_zero
  have hif : (i.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr i.factorial_ne_zero
  have h2p : (2 : ℝ) ^ i ≠ 0 := pow_ne_zero i two_ne_zero
  have h4p : (4 : ℝ) ^ i = (2 : ℝ) ^ i * (2 : ℝ) ^ i := by
    rw [← mul_pow]; norm_num
  rw [div_eq_mul_inv, mul_comm ((T ℝ i).eval x)]
  rw [h4p] at hrod
  field_simp [h2i, hif, h2p] at hrod ⊢
  linear_combination hrod

end ChebyshevBridges

end Chebyshev

section ConcreteWitnesses

/-- Concrete positive witness for `jacobiPoly_neg_one_succ`:
`P_1^{(-1, 0)}(X) = (1 / 2) * (X - 1)` over `ℚ`. -/
theorem jacobiPoly_neg_one_one :
    jacobiPoly ℚ (-1) 0 1 = C (1 / 2 : ℚ) * (X - 1) := by
  rw [jacobiPoly_neg_one_succ ℚ 0 0, jacobiPoly_zero]; norm_num

/-- Boundary witness for `jacobiPoly_neg_one_succ`: `P_{n + 1}^{(-1, β)}(1) = 0` for every `n`,
whereas `P_0^{(-1, β)}(1) = 1`, showing that divisibility by `X - 1` requires degree `≥ 1`. -/
theorem jacobiPoly_neg_one_eval_one_succ (K : Type*) [Field K] [CharZero K] (β : K) (n : ℕ) :
    (jacobiPoly K (-1) β (n + 1)).eval 1 = 0 ∧ (jacobiPoly K (-1) β 0).eval 1 = 1 := by
  refine ⟨?_, by simp⟩
  rw [jacobiPoly_neg_one_succ, eval_mul, eval_mul, eval_sub, eval_X, eval_one, sub_self, mul_zero,
    zero_mul]

/-- Sharpness witness for `jacobiPoly_zero_sub_prev_eq_neg_one`: at the pole `β = -1`, `n = 0`
(where `n + 1 + β = 0`), the difference `P_1^{(0, -1)} - P_0^{(0, -1)}` is nonzero while the
totalized right-hand side with denominator `0` vanishes. -/
theorem jacobiPoly_zero_sub_prev_ne_of_pole :
    jacobiPoly ℚ 0 (-1) 1 - jacobiPoly ℚ 0 (-1) 0 ≠
      C ((2 * ((0 : ℚ) + 1) + (-1)) / ((0 : ℚ) + 1 + (-1))) * jacobiPoly ℚ (-1) (-1) 1 := by
  intro h
  have hev := congrArg (eval (0 : ℚ)) h
  rw [jacobiPoly_one, jacobiPoly_zero] at hev; norm_num at hev

namespace Chebyshev

/-- Concrete even-degree witness for `integral_eval_T_Icc`:
`∫ x in (-1)..1, T_2(x) = -2 / 3`. -/
theorem integral_eval_T_Icc_two :
    ∫ x in (-1 : ℝ)..1, (T ℝ 2).eval x = -(2 / 3 : ℝ) := by
  rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, integral_eval_T_Icc 2]
  simp only [even_two, ↓reduceIte]; norm_num

/-- Concrete odd-degree witness for `integral_eval_T_Icc`:
`∫ x in (-1)..1, T_1(x) = 0`. -/
theorem integral_eval_T_Icc_one :
    ∫ x in (-1 : ℝ)..1, (T ℝ 1).eval x = 0 := by
  rw [show (1 : ℤ) = ((1 : ℕ) : ℤ) by rfl, integral_eval_T_Icc 1]; simp

/-- Concrete positive witness for `iterate_derivative_T_eq_gegenbauerPoly`:
`derivative^[2] (T ℚ 3) = Polynomial.C 24 * X`. -/
theorem iterate_derivative_T_two_three :
    Polynomial.derivative^[2] (T ℚ 3) = Polynomial.C (24 : ℚ) * X := by
  rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) by rfl,
    iterate_derivative_T_eq_gegenbauerPoly ℚ (i := 2) (j := 3) (by omega) (by omega),
    show 3 - 2 = 1 by rfl, gegenbauerPoly_one, ← mul_assoc, ← map_mul]; norm_num

/-- Sharpness witness for `1 ≤ i` in `iterate_derivative_T_eq_gegenbauerPoly`: at `i = 0`, `j = 1`,
the left-hand side is `X` while the right-hand side vanishes because `C_1^0 = 0`. -/
theorem iterate_derivative_T_zero_ne_gegenbauerPoly :
    Polynomial.derivative^[0] (T ℚ 1) ≠
      Polynomial.C ((2 : ℚ) ^ (0 - 1) * (1 : ℚ) * ((0 - 1).factorial : ℚ)) *
        gegenbauerPoly ℚ 0 (1 - 0) := by
  simp

/-- Concrete witness for `chebyshev_T_rodrigues` at `i = 0`, `x = 0`, where both sides equal `1`. -/
theorem chebyshev_T_rodrigues_zero_at_zero :
    (T ℝ 0).eval 0 / Real.sqrt (1 - (0 : ℝ) ^ 2) = 1 ∧
      (-1 : ℝ) ^ 0 * (2 : ℝ) ^ 0 * ((0 : ℕ).factorial : ℝ) / ((2 * 0).factorial : ℝ) *
        iteratedDeriv 0 (fun t : ℝ ↦ (1 - t ^ 2) ^ ((0 : ℝ) - 1 / 2)) 0 = 1 := by
  have h := chebyshev_T_rodrigues 0 (x := (0 : ℝ)) ⟨by norm_num, by norm_num⟩
  simp only [Nat.cast_zero] at h
  have hlhs : (T ℝ 0).eval 0 / Real.sqrt (1 - (0 : ℝ) ^ 2) = 1 := by norm_num
  exact ⟨hlhs, h.symm.trans hlhs⟩

end Chebyshev
end ConcreteWitnesses
end Polynomial
