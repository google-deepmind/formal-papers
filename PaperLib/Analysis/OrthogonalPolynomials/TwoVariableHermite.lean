module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.RingTheory.Polynomial.Hermite.Basic

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.MeasureTheory.Integral.Gamma
import TauCeti.MeasureTheory.Integral.OddSymmetric
import TauCeti.RingTheory.Polynomial.Hermite.Derivative

/-!
# Two-Variable Hermite Polynomials, Operational Identities, and Gaussian Moments

This module develops the two-variable Kampé de Fériet / Appell–Hermite polynomials
`Polynomial.twoVarHermite n x y` over an arbitrary commutative semiring `R`:
$$H_n(x, y) = \sum_{r=0}^{\lfloor n/2 \rfloor} \frac{n!}{(n - 2r)!\,r!}\, x^{n - 2r} y^r.$$
We prove low-degree closed forms, boundary evaluations, ring homomorphism compatibility, parity,
parabolic homogeneity, the three-term recurrence, the bridge to `Polynomial.hermite n` at
`y = -1 / 2`, partial derivatives and the heat equation $\partial_y H_n = \partial_{xx} H_n$,
operational Gaussian derivative identities over `ℝ` and `ℂ`, and shifted Gaussian moments.

## Main declarations

- `Polynomial.twoVarHermite`, `Polynomial.twoVarHermite_def`: definition and unfolding.
- `Polynomial.twoVarHermite_zero`, `Polynomial.twoVarHermite_one`,
  `Polynomial.twoVarHermite_two`, `Polynomial.twoVarHermite_three`,
  `Polynomial.twoVarHermite_four`, `Polynomial.twoVarHermite_zero_right`,
  `Polynomial.twoVarHermite_two_mul_zero_left`,
  `Polynomial.twoVarHermite_two_mul_add_one_zero_left`: closed forms and boundary evaluations.
- `Polynomial.twoVarHermite_map`, `Polynomial.twoVarHermite_neg_left`,
  `Polynomial.twoVarHermite_rescale`, `Polynomial.twoVarHermite_add_two`,
  `Polynomial.twoVarHermite_add_one`, `Polynomial.twoVarHermite_eq_aeval_hermite`: algebraic
  identities and univariate Hermite specialization.
- `Polynomial.hasDerivAt_twoVarHermite_left`, `Polynomial.hasDerivAt_twoVarHermite_right`,
  `Polynomial.deriv_twoVarHermite_left`, `Polynomial.deriv_twoVarHermite_right`,
  `Polynomial.iteratedDeriv_twoVarHermite_left`,
  `Polynomial.deriv_twoVarHermite_right_eq_iteratedDeriv_left`: derivatives and heat equation.
- `Real.hasDerivAt_twoVarHermite_mul_exp`, `Real.iteratedDeriv_exp_mul_sq`,
  `Complex.hasDerivAt_twoVarHermite_mul_exp`, `Complex.iteratedDeriv_exp_mul_sq`,
  `Real.iteratedDeriv_exp_sq_div`: operational Gaussian derivative identities.
- `Real.integral_pow_mul_exp_neg_mul_sq_odd`, `Real.integral_pow_mul_exp_neg_mul_sq_even`,
  `Real.integrable_pow_mul_exp_neg_sub_sq`, `Real.integral_pow_mul_exp_neg_sub_sq`,
  `Real.integrable_pow_mul_exp_neg_mul_sq_add`,
  `Real.exp_neg_mul_sq_mul_integral_pow_mul_exp`: centered and shifted Gaussian moments.
- `Polynomial.twoVarHermite_two_nat`, `Polynomial.twoVarHermite_three_int`,
  `Real.iteratedDeriv_exp_mul_sq_two_benchmark`, `Real.integral_sq_mul_exp_neg_sub_one_sq`,
  `Real.integral_pow_four_mul_exp_neg_half_sq`: concrete non-vacuity benchmarks.

## References

* A. Curcio, G. Dattoli, E. Di Palma, P. Natalini, P. E. Ricci, *Nearly cosine series and
  generalized trigonometric functions*, arXiv:2410.22850 (2024) (source licensed under CC BY
  4.0).
-/

public section

open scoped Nat

namespace Polynomial

/-! ### 1. Definition, exact divisibility, and low-degree evaluations -/

private lemma mul_twoVarHermiteCoeff (n r : ℕ) (hr : 2 * r ≤ n) :
    (n - 2 * r)! * r ! * (n ! / ((n - 2 * r)! * r !)) = n ! := by
  have h1 : (n - 2 * r)! * r ! ∣ (n - 2 * r)! * (2 * r)! :=
    Nat.mul_dvd_mul_left _ (Nat.factorial_dvd_factorial (by omega))
  have h2 : (n - 2 * r)! * (2 * r)! ∣ n ! :=
    ⟨n.choose (2 * r), by linarith [Nat.choose_mul_factorial_mul_factorial hr]⟩
  exact Nat.mul_div_cancel' (h1.trans h2)

private lemma coeff_add_two_of_le (n r : ℕ) (hr1 : 1 ≤ r) (hr2 : 2 * r ≤ n + 1) :
    (n + 2)! / ((n + 2 - 2 * r)! * r !) =
      (n + 1)! / ((n + 1 - 2 * r)! * r !) +
        2 * (n + 1) * (n ! / ((n - 2 * (r - 1))! * (r - 1)!)) := by
  refine Nat.mul_left_cancel
    (Nat.mul_pos (Nat.factorial_pos (n + 2 - 2 * r)) (Nat.factorial_pos r)) ?_
  have hc0 := mul_twoVarHermiteCoeff (n + 2) r (by omega)
  have hc1 := mul_twoVarHermiteCoeff (n + 1) r hr2
  have hc2 := mul_twoVarHermiteCoeff n (r - 1) (by omega)
  have hsub1 : n + 2 - 2 * r = (n + 1 - 2 * r) + 1 := by omega
  have hr_eq : r = (r - 1) + 1 := by omega
  have ht1 : (n + 2 - 2 * r)! * r ! * ((n + 1)! / ((n + 1 - 2 * r)! * r !)) =
      (n + 2 - 2 * r) * (n + 1)! := by
    calc (n + 2 - 2 * r)! * r ! * ((n + 1)! / ((n + 1 - 2 * r)! * r !))
        = (n + 2 - 2 * r) * ((n + 1 - 2 * r)! * r ! *
            ((n + 1)! / ((n + 1 - 2 * r)! * r !))) := by
          nth_rw 1 [hsub1, Nat.factorial_succ, ← hsub1]; ring
      _ = (n + 2 - 2 * r) * (n + 1)! := by rw [hc1]
  have ht2 : (n + 2 - 2 * r)! * r ! *
      (2 * (n + 1) * (n ! / ((n - 2 * (r - 1))! * (r - 1)!))) = 2 * r * (n + 1)! := by
    calc (n + 2 - 2 * r)! * r ! * (2 * (n + 1) * (n ! / ((n - 2 * (r - 1))! * (r - 1)!)))
        = 2 * r * (n + 1) * ((n - 2 * (r - 1))! * (r - 1)! *
            (n ! / ((n - 2 * (r - 1))! * (r - 1)!))) := by
          nth_rw 2 [hr_eq]; rw [Nat.factorial_succ (r - 1), ← hr_eq,
            show n + 2 - 2 * r = n - 2 * (r - 1) by omega]; ring
      _ = 2 * r * (n + 1)! := by rw [hc2, mul_assoc (2 * r) (n + 1) n !, ← Nat.factorial_succ n]
  rw [hc0, mul_add, ht1, ht2, ← add_mul, show n + 2 - 2 * r + 2 * r = n + 2 by omega,
    ← Nat.factorial_succ]

private lemma coeff_two_mul_add_two_top (m : ℕ) :
    (2 * m + 2)! / ((2 * m + 2 - 2 * (m + 1))! * (m + 1)!) =
      2 * (2 * m + 1) * ((2 * m)! / ((2 * m - 2 * m)! * m !)) := by
  refine Nat.mul_left_cancel (Nat.factorial_pos (m + 1)) ?_
  have hc0 := mul_twoVarHermiteCoeff (2 * m + 2) (m + 1) (by omega)
  have hc1 := mul_twoVarHermiteCoeff (2 * m) m (by omega)
  rw [show 2 * m + 2 - 2 * (m + 1) = 0 by omega, Nat.factorial_zero, one_mul] at hc0 ⊢
  rw [show 2 * m - 2 * m = 0 by omega, Nat.factorial_zero, one_mul] at hc1 ⊢
  calc (m + 1)! * ((2 * m + 2)! / (m + 1)!) = (2 * m + 2)! := hc0
    _ = 2 * (m + 1) * ((2 * m + 1) * (m ! * ((2 * m)! / m !))) := by
        rw [Nat.factorial_succ (2 * m + 1), Nat.factorial_succ (2 * m), hc1]; ring
    _ = (m + 1)! * (2 * (2 * m + 1) * ((2 * m)! / m !)) := by rw [Nat.factorial_succ m]; ring

private lemma coeff_succ_left (n r : ℕ) (hr : 2 * r ≤ n) :
    (n + 1 - 2 * r) * ((n + 1)! / ((n + 1 - 2 * r)! * r !)) =
      (n + 1) * (n ! / ((n - 2 * r)! * r !)) := by
  refine Nat.mul_left_cancel
    (Nat.mul_pos (Nat.factorial_pos (n - 2 * r)) (Nat.factorial_pos r)) ?_
  have hc1 := mul_twoVarHermiteCoeff (n + 1) r (by omega)
  have hc0 := mul_twoVarHermiteCoeff n r hr
  have hsub : n + 1 - 2 * r = (n - 2 * r) + 1 := by omega
  calc (n - 2 * r)! * r ! * ((n + 1 - 2 * r) * ((n + 1)! / ((n + 1 - 2 * r)! * r !)))
      = (n + 1 - 2 * r)! * r ! * ((n + 1)! / ((n + 1 - 2 * r)! * r !)) := by
        rw [show (n + 1 - 2 * r)! = (n + 1 - 2 * r) * (n - 2 * r)! by
          rw [hsub, Nat.factorial_succ, ← hsub]]
        ring
    _ = (n + 1) * ((n - 2 * r)! * r ! * (n ! / ((n - 2 * r)! * r !))) := by
        rw [hc1, Nat.factorial_succ n, hc0]
    _ = (n - 2 * r)! * r ! * ((n + 1) * (n ! / ((n - 2 * r)! * r !))) := by ring

private lemma coeff_add_two_right (n s : ℕ) (hs : 2 * s ≤ n) :
    (s + 1) * ((n + 2)! / ((n + 2 - 2 * (s + 1))! * (s + 1)!)) =
      (n + 2) * (n + 1) * (n ! / ((n - 2 * s)! * s !)) := by
  refine Nat.mul_left_cancel
    (Nat.mul_pos (Nat.factorial_pos (n - 2 * s)) (Nat.factorial_pos s)) ?_
  have hc2 := mul_twoVarHermiteCoeff (n + 2) (s + 1) (by omega)
  have hc0 := mul_twoVarHermiteCoeff n s hs
  calc (n - 2 * s)! * s ! * ((s + 1) * ((n + 2)! / ((n + 2 - 2 * (s + 1))! * (s + 1)!)))
      = (n + 2 - 2 * (s + 1))! * (s + 1)! *
          ((n + 2)! / ((n + 2 - 2 * (s + 1))! * (s + 1)!)) := by
        rw [show n + 2 - 2 * (s + 1) = n - 2 * s by omega, Nat.factorial_succ s]; ring
    _ = (n + 2) * (n + 1) * ((n - 2 * s)! * s ! * (n ! / ((n - 2 * s)! * s !))) := by
        rw [hc2, Nat.factorial_succ (n + 1), Nat.factorial_succ n, hc0]; ring
    _ = (n - 2 * s)! * s ! * ((n + 2) * (n + 1) * (n ! / ((n - 2 * s)! * s !))) := by ring

/-- The `n`-th **two-variable Hermite polynomial**
$H_n(x, y) = \sum_{r=0}^{\lfloor n / 2 \rfloor} \frac{n!}{(n - 2r)!\,r!}\,x^{n - 2r} y^r$
over an arbitrary commutative semiring `R`. -/
def twoVarHermite {R : Type*} [CommSemiring R] (n : ℕ) (x y : R) : R :=
  ∑ r ∈ Finset.range (n / 2 + 1),
    ((n ! / ((n - 2 * r)! * r !) : ℕ) : R) * x ^ (n - 2 * r) * y ^ r

/-- Unfolding identity for `Polynomial.twoVarHermite`. -/
theorem twoVarHermite_def {R : Type*} [CommSemiring R] (n : ℕ) (x y : R) :
    twoVarHermite n x y =
      ∑ r ∈ Finset.range (n / 2 + 1),
        ((n ! / ((n - 2 * r)! * r !) : ℕ) : R) * x ^ (n - 2 * r) * y ^ r := by rfl

@[simp, grind =]
theorem twoVarHermite_zero {R : Type*} [CommSemiring R] (x y : R) :
    twoVarHermite 0 x y = 1 := by simp [twoVarHermite_def]

@[simp, grind =]
theorem twoVarHermite_one {R : Type*} [CommSemiring R] (x y : R) :
    twoVarHermite 1 x y = x := by simp [twoVarHermite_def]

@[simp, grind =]
theorem twoVarHermite_two {R : Type*} [CommSemiring R] (x y : R) :
    twoVarHermite 2 x y = x ^ 2 + 2 * y := by
  simp [twoVarHermite_def, Finset.sum_range_succ]

@[simp, grind =]
theorem twoVarHermite_three {R : Type*} [CommSemiring R] (x y : R) :
    twoVarHermite 3 x y = x ^ 3 + 6 * x * y := by
  simp [twoVarHermite_def, Finset.sum_range_succ]; norm_num

@[simp, grind =]
theorem twoVarHermite_four {R : Type*} [CommSemiring R] (x y : R) :
    twoVarHermite 4 x y = x ^ 4 + 12 * x ^ 2 * y + 12 * y ^ 2 := by
  simp [twoVarHermite_def, Finset.sum_range_succ]; norm_num

@[simp, grind =]
theorem twoVarHermite_zero_right {R : Type*} [CommSemiring R] (n : ℕ) (x : R) :
    twoVarHermite n x 0 = x ^ n := by
  rw [twoVarHermite_def, Finset.sum_range_succ', Finset.sum_eq_zero (fun _ _ ↦ by simp)]
  simp [Nat.div_self (Nat.factorial_pos n)]

@[simp]
theorem twoVarHermite_two_mul_zero_left {R : Type*} [CommSemiring R] (m : ℕ) (y : R) :
    twoVarHermite (2 * m) 0 y = (((2 * m)! / m ! : ℕ) : R) * y ^ m := by
  rw [twoVarHermite_def, show 2 * m / 2 = m by omega, Finset.sum_range_succ, Finset.sum_eq_zero]
  · simp
  · intro r hr; rw [Finset.mem_range] at hr; simp [zero_pow (by omega : 2 * m - 2 * r ≠ 0)]

@[simp]
theorem twoVarHermite_two_mul_add_one_zero_left {R : Type*} [CommSemiring R] (m : ℕ) (y : R) :
    twoVarHermite (2 * m + 1) 0 y = 0 := by
  rw [twoVarHermite_def, Finset.sum_eq_zero]
  intro r hr; rw [Finset.mem_range] at hr; simp [zero_pow (by omega : 2 * m + 1 - 2 * r ≠ 0)]

/-! ### 2. Homomorphisms, parity, rescaling, recurrence, and univariate Hermite bridge -/

/-- Ring homomorphisms commute with `Polynomial.twoVarHermite`. -/
theorem twoVarHermite_map {R S : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (n : ℕ) (x y : R) :
    f (twoVarHermite n x y) = twoVarHermite n (f x) (f y) := by simp [twoVarHermite_def]

@[simp, grind =]
theorem twoVarHermite_neg_left {R : Type*} [CommRing R] (n : ℕ) (x y : R) :
    twoVarHermite n (-x) y = (-1) ^ n * twoVarHermite n x y := by
  rw [twoVarHermite_def, twoVarHermite_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  rw [Finset.mem_range] at hr
  have hpar : (-x) ^ (n - 2 * r) = (-1) ^ n * x ^ (n - 2 * r) := by
    rw [neg_eq_neg_one_mul, mul_pow, neg_one_pow_eq_pow_mod_two,
      neg_one_pow_eq_pow_mod_two (n := n), show (n - 2 * r) % 2 = n % 2 by omega]
  rw [hpar]; ring

/-- Parabolic homogeneity: $H_n(c x, c^2 y) = c^n H_n(x, y)$. -/
theorem twoVarHermite_rescale {R : Type*} [CommSemiring R] (n : ℕ) (c x y : R) :
    twoVarHermite n (c * x) (c ^ 2 * y) = c ^ n * twoVarHermite n x y := by
  rw [twoVarHermite_def, twoVarHermite_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  rw [Finset.mem_range] at hr
  have hpow : c ^ (n - 2 * r) * (c ^ 2) ^ r = c ^ n := by
    rw [← pow_mul, ← pow_add]; congr 1; omega
  rw [mul_pow, mul_pow]
  calc ((n ! / ((n - 2 * r)! * r !) : ℕ) : R) * (c ^ (n - 2 * r) * x ^ (n - 2 * r)) *
        ((c ^ 2) ^ r * y ^ r)
      = ((n ! / ((n - 2 * r)! * r !) : ℕ) : R) * (c ^ (n - 2 * r) * (c ^ 2) ^ r) *
          x ^ (n - 2 * r) * y ^ r := by ring
    _ = c ^ n * (((n ! / ((n - 2 * r)! * r !) : ℕ) : R) * x ^ (n - 2 * r) * y ^ r) := by
        rw [hpow]; ring

/-- Three-term recurrence:
$H_{n+2}(x, y) = x\,H_{n+1}(x, y) + 2(n + 1)\,y\,H_n(x, y)$. -/
theorem twoVarHermite_add_two {R : Type*} [CommSemiring R] (n : ℕ) (x y : R) :
    twoVarHermite (n + 2) x y =
      x * twoVarHermite (n + 1) x y + 2 * ((n : R) + 1) * y * twoVarHermite n x y := by
  let T (m r : ℕ) : R := ((m ! / ((m - 2 * r)! * r !) : ℕ) : R) * x ^ (m - 2 * r) * y ^ r
  have h0 (k : ℕ) : T (k + 2) 0 = x * T (k + 1) 0 := by
    simp only [T, mul_zero, Nat.sub_zero, Nat.factorial_zero, mul_one,
      Nat.div_self (Nat.factorial_pos _), Nat.cast_one, one_mul, pow_zero, pow_succ']
  have hstep (k s : ℕ) (hs : 2 * (s + 1) ≤ k + 1) :
      T (k + 2) (s + 1) = x * T (k + 1) (s + 1) + (2 * ((k : R) + 1) * y) * T k s := by
    dsimp only [T]
    have hnat := coeff_add_two_of_le k (s + 1) (by omega) hs
    simp only [Nat.add_sub_cancel] at hnat
    have hc := congrArg (Nat.cast (R := R)) hnat; push_cast at hc
    have hpow1 : x ^ (k - 2 * s) = x * x ^ (k + 1 - 2 * (s + 1)) := by
      rw [← pow_succ']; congr 1; omega
    rw [show k + 2 - 2 * (s + 1) = k - 2 * s by omega] at hc ⊢
    rw [hc, add_mul, add_mul, pow_succ' y s]; nth_rw 1 [hpow1]; ring
  rw [twoVarHermite_def, twoVarHermite_def, twoVarHermite_def, Finset.mul_sum, Finset.mul_sum]
  change ∑ r ∈ Finset.range ((n + 2) / 2 + 1), T (n + 2) r =
    (∑ r ∈ Finset.range ((n + 1) / 2 + 1), x * T (n + 1) r) +
      ∑ s ∈ Finset.range (n / 2 + 1), (2 * ((n : R) + 1) * y) * T n s
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · rw [show (2 * m + 2) / 2 + 1 = m + 2 by omega, show (2 * m + 1) / 2 + 1 = m + 1 by omega,
      show (2 * m) / 2 + 1 = m + 1 by omega]
    conv_lhs => rw [Finset.sum_range_succ', Finset.sum_range_succ]
    conv_rhs => arg 1; rw [Finset.sum_range_succ']
    conv_rhs => arg 2; rw [Finset.sum_range_succ]
    have htop : T (2 * m + 2) (m + 1) = (2 * (((2 * m : ℕ) : R) + 1) * y) * T (2 * m) m := by
      dsimp only [T]
      have hc := congrArg (Nat.cast (R := R)) (coeff_two_mul_add_two_top m)
      rw [show 2 * m + 2 - 2 * (m + 1) = 0 by omega, show 2 * m - 2 * m = 0 by omega] at hc ⊢
      push_cast at hc; rw [pow_succ' y m, hc]; push_cast; ring
    have hmid : ∑ s ∈ Finset.range m, T (2 * m + 2) (s + 1) =
        (∑ s ∈ Finset.range m, x * T (2 * m + 1) (s + 1)) +
          ∑ s ∈ Finset.range m, (2 * (((2 * m : ℕ) : R) + 1) * y) * T (2 * m) s := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun s hs ↦
        hstep (2 * m) s (by rw [Finset.mem_range] at hs; omega)
    rw [h0 (2 * m), htop, hmid]; ring
  · rw [show (2 * m + 1 + 2) / 2 + 1 = m + 2 by omega,
      show (2 * m + 1 + 1) / 2 + 1 = m + 2 by omega,
      show (2 * m + 1) / 2 + 1 = m + 1 by omega]
    conv_lhs => rw [Finset.sum_range_succ']
    conv_rhs => arg 1; rw [Finset.sum_range_succ']
    have hmid : ∑ s ∈ Finset.range (m + 1), T (2 * m + 1 + 2) (s + 1) =
        (∑ s ∈ Finset.range (m + 1), x * T (2 * m + 1 + 1) (s + 1)) +
          ∑ s ∈ Finset.range (m + 1),
            (2 * (((2 * m + 1 : ℕ) : R) + 1) * y) * T (2 * m + 1) s := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun s hs ↦
        hstep (2 * m + 1) s (by rw [Finset.mem_range] at hs; omega)
    rw [h0 (2 * m + 1), hmid]; ring

/-- One-step recurrence valid for all `n : ℕ`:
$H_{n+1}(x, y) = x\,H_n(x, y) + 2 n\,y\,H_{n-1}(x, y)$. -/
theorem twoVarHermite_add_one {R : Type*} [CommSemiring R] (n : ℕ) (x y : R) :
    twoVarHermite (n + 1) x y =
      x * twoVarHermite n x y + 2 * (n : R) * y * twoVarHermite (n - 1) x y := by
  cases n with
  | zero => simp
  | succ m => simpa [Nat.cast_add, Nat.cast_one] using twoVarHermite_add_two m x y

/-- Evaluating `Polynomial.hermite n` at `x` in any characteristic-zero field recovers the
two-variable Hermite polynomial at `(x, -1 / 2)`. -/
theorem twoVarHermite_eq_aeval_hermite {K : Type*} [Field K] [CharZero K]
    (n : ℕ) (x : K) :
    Polynomial.aeval x (Polynomial.hermite n) = twoVarHermite n x (-1 / 2) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih0 ih1 =>
    rw [Polynomial.hermite_add_two, map_sub, map_mul, Polynomial.aeval_X, map_mul, map_add,
      map_natCast, map_one, ih1, ih0, twoVarHermite_add_two]
    ring

/-! ### 3. Partial derivatives and the forward heat equation -/

/-- First partial derivative in the first variable:
$\partial_x H_n(x, y) = n\,H_{n-1}(x, y)$. -/
theorem hasDerivAt_twoVarHermite_left {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    (n : ℕ) (x y : 𝕜) :
    HasDerivAt (fun t : 𝕜 ↦ twoVarHermite n t y)
      ((n : 𝕜) * twoVarHermite (n - 1) x y) x := by
  cases n with
  | zero => simpa [twoVarHermite_zero] using hasDerivAt_const x (1 : 𝕜)
  | succ m =>
    let g (r : ℕ) (t : 𝕜) : 𝕜 :=
      (((m + 1)! / ((m + 1 - 2 * r)! * r !) : ℕ) : 𝕜) * t ^ (m + 1 - 2 * r) * y ^ r
    have hg (r : ℕ) : HasDerivAt (g r)
        ((((m + 1)! / ((m + 1 - 2 * r)! * r !) : ℕ) : 𝕜) *
          (((m + 1 - 2 * r : ℕ) : 𝕜) * x ^ (m + 1 - 2 * r - 1)) * y ^ r) x :=
      ((hasDerivAt_pow (m + 1 - 2 * r) x).const_mul _).mul_const (y ^ r)
    have hsum := HasDerivAt.sum (u := Finset.range ((m + 1) / 2 + 1)) (A := g) fun r _ ↦ hg r
    rw [show (∑ r ∈ Finset.range ((m + 1) / 2 + 1), g r) =
      fun t : 𝕜 ↦ twoVarHermite (m + 1) t y from _root_.funext fun t ↦ by
        simp [g, twoVarHermite_def]] at hsum
    refine hsum.congr_deriv ?_
    have hterm (r : ℕ) (hr : 2 * r ≤ m) :
        (((m + 1)! / ((m + 1 - 2 * r)! * r !) : ℕ) : 𝕜) *
            (((m + 1 - 2 * r : ℕ) : 𝕜) * x ^ (m + 1 - 2 * r - 1)) * y ^ r =
          ((m + 1 : ℕ) : 𝕜) *
            (((m ! / ((m - 2 * r)! * r !) : ℕ) : 𝕜) * x ^ (m - 2 * r) * y ^ r) := by
      have hc := congrArg (Nat.cast (R := 𝕜)) (coeff_succ_left m r hr)
      push_cast at hc
      rw [show m + 1 - 2 * r - 1 = m - 2 * r by omega]
      calc (((m + 1)! / ((m + 1 - 2 * r)! * r !) : ℕ) : 𝕜) *
            (((m + 1 - 2 * r : ℕ) : 𝕜) * x ^ (m - 2 * r)) * y ^ r
          = (((m + 1 - 2 * r : ℕ) : 𝕜) *
              (((m + 1)! / ((m + 1 - 2 * r)! * r !) : ℕ) : 𝕜)) * x ^ (m - 2 * r) * y ^ r := by
            ring
        _ = ((m + 1 : ℕ) : 𝕜) *
              (((m ! / ((m - 2 * r)! * r !) : ℕ) : 𝕜) * x ^ (m - 2 * r) * y ^ r) := by
            rw [hc]; push_cast; ring
    rw [Nat.succ_sub_one, twoVarHermite_def, Finset.mul_sum]
    rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
    · rw [show (2 * k + 1) / 2 + 1 = k + 1 by omega, show (2 * k) / 2 + 1 = k + 1 by omega]
      exact Finset.sum_congr rfl fun r hr ↦ hterm r (by rw [Finset.mem_range] at hr; omega)
    · rw [show (2 * k + 1 + 1) / 2 + 1 = k + 2 by omega,
        show (2 * k + 1) / 2 + 1 = k + 1 by omega, Finset.sum_range_succ _ (k + 1),
        show 2 * k + 1 + 1 - 2 * (k + 1) = 0 by omega, Nat.cast_zero, zero_mul, mul_zero,
        zero_mul, add_zero]
      exact Finset.sum_congr rfl fun r hr ↦ hterm r (by rw [Finset.mem_range] at hr; omega)

/-- First partial derivative in the second variable:
$\partial_y H_n(x, y) = n(n - 1)\,H_{n-2}(x, y)$. -/
theorem hasDerivAt_twoVarHermite_right {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    (n : ℕ) (x y : 𝕜) :
    HasDerivAt (fun s : 𝕜 ↦ twoVarHermite n x s)
      ((n : 𝕜) * ((n - 1 : ℕ) : 𝕜) * twoVarHermite (n - 2) x y) y := by
  match n with
  | 0 => simpa using hasDerivAt_const y (1 : 𝕜)
  | 1 => simpa using hasDerivAt_const y x
  | m + 2 =>
    let g (r : ℕ) (s : 𝕜) : 𝕜 :=
      (((m + 2)! / ((m + 2 - 2 * r)! * r !) : ℕ) : 𝕜) * x ^ (m + 2 - 2 * r) * s ^ r
    have hg (r : ℕ) : HasDerivAt (g r)
        ((((m + 2)! / ((m + 2 - 2 * r)! * r !) : ℕ) : 𝕜) *
          x ^ (m + 2 - 2 * r) * ((r : 𝕜) * y ^ (r - 1))) y :=
      (hasDerivAt_pow r y).const_mul _
    have hsum := HasDerivAt.sum (u := Finset.range ((m + 2) / 2 + 1)) (A := g) fun r _ ↦ hg r
    rw [show (∑ r ∈ Finset.range ((m + 2) / 2 + 1), g r) =
      fun s : 𝕜 ↦ twoVarHermite (m + 2) x s from _root_.funext fun s ↦ by
        simp [g, twoVarHermite_def]] at hsum
    refine hsum.congr_deriv ?_
    rw [show (m + 2) / 2 = m / 2 + 1 by omega, Finset.sum_range_succ' _ (m / 2 + 1)]
    simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero]
    rw [show m + 2 - 1 = m + 1 by omega, Nat.add_sub_cancel, twoVarHermite_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [Finset.mem_range] at hs
    have hc := congrArg (Nat.cast (R := 𝕜)) (coeff_add_two_right m s (by omega))
    rw [show m + 2 - 2 * (s + 1) = m - 2 * s by omega] at hc ⊢
    push_cast at hc; rw [show s + 1 - 1 = s by omega]
    calc (((m + 2)! / ((m - 2 * s)! * (s + 1)!) : ℕ) : 𝕜) * x ^ (m - 2 * s) *
          (((s + 1 : ℕ) : 𝕜) * y ^ s)
        = (((s : 𝕜) + 1) * (((m + 2)! / ((m - 2 * s)! * (s + 1)!) : ℕ) : 𝕜)) *
            x ^ (m - 2 * s) * y ^ s := by push_cast; ring
      _ = ((m + 2 : ℕ) : 𝕜) * ((m + 1 : ℕ) : 𝕜) *
            (((m ! / ((m - 2 * s)! * s !) : ℕ) : 𝕜) * x ^ (m - 2 * s) * y ^ s) := by
          rw [hc]; push_cast; ring

/-- `deriv` form of $\partial_x H_n(x, y) = n\,H_{n-1}(x, y)$. -/
theorem deriv_twoVarHermite_left {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    (n : ℕ) (x y : 𝕜) :
    deriv (fun t : 𝕜 ↦ twoVarHermite n t y) x = (n : 𝕜) * twoVarHermite (n - 1) x y :=
  (hasDerivAt_twoVarHermite_left n x y).deriv

/-- `deriv` form of $\partial_y H_n(x, y) = n(n - 1)\,H_{n-2}(x, y)$. -/
theorem deriv_twoVarHermite_right {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    (n : ℕ) (x y : 𝕜) :
    deriv (fun s : 𝕜 ↦ twoVarHermite n x s) y =
      (n : 𝕜) * ((n - 1 : ℕ) : 𝕜) * twoVarHermite (n - 2) x y :=
  (hasDerivAt_twoVarHermite_right n x y).deriv

/-- Iterated partial derivative in the first variable:
$\partial_x^k H_n(x, y) = \frac{n!}{(n - k)!}\,H_{n - k}(x, y)$. -/
theorem iteratedDeriv_twoVarHermite_left {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    (k n : ℕ) (x y : 𝕜) :
    iteratedDeriv k (fun t : 𝕜 ↦ twoVarHermite n t y) x =
      (n.descFactorial k : 𝕜) * twoVarHermite (n - k) x y := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, _root_.funext ih,
      ((hasDerivAt_twoVarHermite_left (n - k) x y).const_mul (n.descFactorial k : 𝕜)).deriv,
      Nat.sub_sub, Nat.descFactorial_succ]
    push_cast; ring

/-- **Forward heat equation**: $\partial_y H_n(x, y) = \partial_{xx} H_n(x, y)$. -/
theorem deriv_twoVarHermite_right_eq_iteratedDeriv_left {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    (n : ℕ) (x y : 𝕜) :
    deriv (fun s : 𝕜 ↦ twoVarHermite n x s) y =
      iteratedDeriv 2 (fun t : 𝕜 ↦ twoVarHermite n t y) x := by
  rw [deriv_twoVarHermite_right, iteratedDeriv_twoVarHermite_left,
    Nat.descFactorial_succ, Nat.descFactorial_one]
  push_cast; ring

end Polynomial

/-! ### 4. Operational Gaussian derivative identities over `ℝ` and `ℂ` -/

namespace Real

/-- One-step differentiation of $t \mapsto H_n(2 a t, a) e^{a t^2}$. -/
theorem hasDerivAt_twoVarHermite_mul_exp (n : ℕ) (a x : ℝ) :
    HasDerivAt
      (fun t : ℝ ↦ Polynomial.twoVarHermite n (2 * a * t) a * Real.exp (a * t ^ 2))
      (Polynomial.twoVarHermite (n + 1) (2 * a * x) a * Real.exp (a * x ^ 2)) x := by
  have h0 : HasDerivAt (fun t : ℝ ↦ 2 * a * t) (2 * a) x := by
    simpa using (hasDerivAt_id x).const_mul (2 * a)
  have h1 : HasDerivAt (fun t : ℝ ↦ Polynomial.twoVarHermite n (2 * a * t) a)
      ((n : ℝ) * Polynomial.twoVarHermite (n - 1) (2 * a * x) a * (2 * a)) x :=
    (Polynomial.hasDerivAt_twoVarHermite_left n (2 * a * x) a).comp x h0
  have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (a * t ^ 2))
      (Real.exp (a * x ^ 2) * (a * (2 * x))) x := by
    simpa using ((hasDerivAt_pow 2 x).const_mul a).exp
  refine (h1.mul h2).congr_deriv ?_
  rw [Polynomial.twoVarHermite_add_one]; ring

/-- **Operational Gaussian derivative identity over `ℝ`**:
$\frac{\mathrm{d}^n}{\mathrm{d}x^n}\bigl(e^{a x^2}\bigr) = H_n(2 a x, a)\,e^{a x^2}$. -/
theorem iteratedDeriv_exp_mul_sq (n : ℕ) (a x : ℝ) :
    iteratedDeriv n (fun t : ℝ ↦ Real.exp (a * t ^ 2)) x =
      Polynomial.twoVarHermite n (2 * a * x) a * Real.exp (a * x ^ 2) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, funext ih, (hasDerivAt_twoVarHermite_mul_exp n a x).deriv]

/-- Scaled Gaussian operational formula at $\beta = 2 \alpha x$ for $\alpha \neq 0$:
$e^{-\alpha x^2}\,\frac{\mathrm{d}^n}{\mathrm{d}\beta^n}\bigl(e^{\beta^2 / (4\alpha)}\bigr)
\big|_{\beta = 2\alpha x} = H_n(x, \tfrac{1}{4\alpha})$. -/
theorem iteratedDeriv_exp_sq_div {α : ℝ} (hα : α ≠ 0) (n : ℕ) (x : ℝ) :
    Real.exp (-α * x ^ 2) *
        iteratedDeriv n (fun β : ℝ ↦ Real.exp (β ^ 2 / (4 * α))) (2 * α * x) =
      Polynomial.twoVarHermite n x (1 / (4 * α)) := by
  have hfun : (fun β : ℝ ↦ Real.exp (β ^ 2 / (4 * α))) =
      fun β : ℝ ↦ Real.exp (1 / (4 * α) * β ^ 2) := by ext β; ring_nf
  rw [hfun, iteratedDeriv_exp_mul_sq,
    show 2 * (1 / (4 * α)) * (2 * α * x) = x by field_simp; ring,
    show 1 / (4 * α) * (2 * α * x) ^ 2 = α * x ^ 2 by field_simp; ring,
    ← mul_assoc, mul_comm (Real.exp (-α * x ^ 2)), mul_assoc, ← Real.exp_add]
  simp

end Real

namespace Complex

/-- One-step complex differentiation of $t \mapsto H_n(2 a t, a) e^{a t^2}$. -/
theorem hasDerivAt_twoVarHermite_mul_exp (n : ℕ) (a z : ℂ) :
    HasDerivAt
      (fun t : ℂ ↦ Polynomial.twoVarHermite n (2 * a * t) a * Complex.exp (a * t ^ 2))
      (Polynomial.twoVarHermite (n + 1) (2 * a * z) a * Complex.exp (a * z ^ 2)) z := by
  have h0 : HasDerivAt (fun t : ℂ ↦ 2 * a * t) (2 * a) z := by
    simpa using (hasDerivAt_id z).const_mul (2 * a)
  have h1 : HasDerivAt (fun t : ℂ ↦ Polynomial.twoVarHermite n (2 * a * t) a)
      ((n : ℂ) * Polynomial.twoVarHermite (n - 1) (2 * a * z) a * (2 * a)) z :=
    (Polynomial.hasDerivAt_twoVarHermite_left n (2 * a * z) a).comp z h0
  have h2 : HasDerivAt (fun t : ℂ ↦ Complex.exp (a * t ^ 2))
      (Complex.exp (a * z ^ 2) * (a * (2 * z))) z := by
    simpa using ((hasDerivAt_pow 2 z).const_mul a).cexp
  refine (h1.mul h2).congr_deriv ?_
  rw [Polynomial.twoVarHermite_add_one]; ring

/-- **Operational Gaussian derivative identity over `ℂ`**:
$\frac{\mathrm{d}^n}{\mathrm{d}z^n}\bigl(e^{a z^2}\bigr) = H_n(2 a z, a)\,e^{a z^2}$. -/
theorem iteratedDeriv_exp_mul_sq (n : ℕ) (a z : ℂ) :
    iteratedDeriv n (fun t : ℂ ↦ Complex.exp (a * t ^ 2)) z =
      Polynomial.twoVarHermite n (2 * a * z) a * Complex.exp (a * z ^ 2) := by
  induction n generalizing z with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, funext ih, (hasDerivAt_twoVarHermite_mul_exp n a z).deriv]

end Complex

/-! ### 5. Centered and shifted Gaussian moments -/

namespace Real

open MeasureTheory

private lemma integrable_pow_mul_exp_neg_mul_sq_aux {α : ℝ} (hα : 0 < α) (n : ℕ) :
    Integrable (fun u : ℝ ↦ u ^ n * Real.exp (-α * u ^ 2)) := by
  have hsqrt_pos : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα
  have hint1 : Integrable (fun u : ℝ ↦
      |Real.sqrt α * u| ^ (n : ℝ) * Real.exp (-|Real.sqrt α * u| ^ (2 : ℝ))) :=
    ((TauCeti.integrable_abs_rpow_mul_exp_neg_abs_rpow_iff two_pos).mpr
      (by linarith [Nat.cast_nonneg (α := ℝ) n])).comp_mul_left' hsqrt_pos.ne'
  have hfun : (fun u : ℝ ↦
      |Real.sqrt α * u| ^ (n : ℝ) * Real.exp (-|Real.sqrt α * u| ^ (2 : ℝ))) =
      fun u : ℝ ↦ Real.sqrt α ^ n * (|u| ^ n * Real.exp (-α * u ^ 2)) := by
    ext u
    rw [Real.rpow_two, sq_abs, mul_pow, Real.sq_sqrt hα.le, neg_mul, abs_mul,
      abs_of_pos hsqrt_pos, Real.rpow_natCast, mul_pow]
    ring
  rw [hfun] at hint1
  have hint2 :=
    (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (pow_ne_zero n hsqrt_pos.ne')) _).mp hint1
  refine hint2.mono' ((continuous_id.pow n).mul
    (Real.continuous_exp.comp (continuous_const.mul (continuous_id.pow 2)))).aestronglyMeasurable
    (Filter.Eventually.of_forall fun u ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]

/-- Every odd centered Gaussian moment vanishes unconditionally:
$\int_{\mathbb{R}} u^n e^{-\alpha u^2}\,\mathrm{d}u = 0$ whenever `Odd n`. -/
theorem integral_pow_mul_exp_neg_mul_sq_odd (α : ℝ) {n : ℕ} (hn : Odd n) :
    ∫ u : ℝ, u ^ n * Real.exp (-α * u ^ 2) = 0 :=
  MeasureTheory.integral_eq_zero_of_odd
    (Filter.Eventually.of_forall fun u ↦ by rw [hn.neg_pow, neg_sq, neg_mul])

/-- Even centered Gaussian moment in closed factorial form for `0 < α`:
$\int_{\mathbb{R}} u^{2r} e^{-\alpha u^2}\,\mathrm{d}u =
\sqrt{\frac{\pi}{\alpha}}\,\frac{(2r)!}{r!}\,(4\alpha)^{-r}$. -/
theorem integral_pow_mul_exp_neg_mul_sq_even {α : ℝ} (hα : 0 < α) (r : ℕ) :
    ∫ u : ℝ, u ^ (2 * r) * Real.exp (-α * u ^ 2) =
      Real.sqrt (Real.pi / α) * (((2 * r)! / r ! : ℕ) : ℝ) * (1 / (4 * α)) ^ r := by
  have hsqrt_pos : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα
  have hscale := MeasureTheory.Measure.integral_comp_mul_left
    (fun v : ℝ ↦ v ^ (2 * r) * Real.exp (-v ^ 2)) (Real.sqrt α)
  have hlhs : (fun u : ℝ ↦ (Real.sqrt α * u) ^ (2 * r) * Real.exp (-(Real.sqrt α * u) ^ 2)) =
      fun u : ℝ ↦ α ^ r * (u ^ (2 * r) * Real.exp (-α * u ^ 2)) := by
    ext u; rw [mul_pow, pow_mul (Real.sqrt α) 2 r, Real.sq_sqrt hα.le, mul_pow,
      Real.sq_sqrt hα.le, neg_mul]; ring
  have hrhs : (fun v : ℝ ↦ v ^ (2 * r) * Real.exp (-v ^ 2)) =
      fun v : ℝ ↦ |v| ^ ((2 * r : ℕ) : ℝ) * Real.exp (-|v| ^ (2 : ℝ)) := by
    ext v; rw [Real.rpow_two, sq_abs, Real.rpow_natCast, pow_mul, ← sq_abs v, ← pow_mul]
  rw [hlhs, MeasureTheory.integral_const_mul, smul_eq_mul, hrhs,
    TauCeti.integral_abs_rpow_mul_exp_neg_abs_rpow two_pos
      (by linarith [Nat.cast_nonneg (α := ℝ) (2 * r)]),
    show (((2 * r : ℕ) : ℝ) + 1) / 2 = (r : ℝ) + 1 / 2 by push_cast; ring,
    Real.Gamma_nat_add_half_eq_factorial r, abs_of_pos (inv_pos.mpr hsqrt_pos)] at hscale
  have hdiv_cast : (((2 * r)! / r ! : ℕ) : ℝ) = ((2 * r)! : ℝ) / (r ! : ℝ) :=
    Nat.cast_div (Nat.factorial_dvd_factorial (by omega))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r))
  have hαr_ne : α ^ r ≠ 0 := pow_ne_zero r hα.ne'
  rw [hdiv_cast, Real.sqrt_div Real.pi_nonneg α]
  calc ∫ u : ℝ, u ^ (2 * r) * Real.exp (-α * u ^ 2)
      = (α ^ r)⁻¹ * (α ^ r * ∫ u : ℝ, u ^ (2 * r) * Real.exp (-α * u ^ 2)) := by
        rw [← mul_assoc, inv_mul_cancel₀ hαr_ne, one_mul]
    _ = (α ^ r)⁻¹ * ((Real.sqrt α)⁻¹ * (2 / 2 * (((2 * r)! : ℝ) * Real.sqrt Real.pi /
          (4 ^ r * (r ! : ℝ))))) := by rw [hscale]
    _ = Real.sqrt Real.pi / Real.sqrt α * (((2 * r)! : ℝ) / (r ! : ℝ)) * (1 / (4 * α)) ^ r := by
        rw [one_div_pow, mul_pow]
        field_simp [hα.ne', hsqrt_pos.ne', Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)]

/-- Integrability of the shifted Gaussian moment integrand for `0 < α`:
$\xi \mapsto \xi^n e^{-\alpha(\xi - x)^2}$ is Lebesgue integrable on `ℝ`. -/
theorem integrable_pow_mul_exp_neg_sub_sq {α : ℝ} (hα : 0 < α) (n : ℕ) (x : ℝ) :
    Integrable (fun ξ : ℝ ↦ ξ ^ n * Real.exp (-α * (ξ - x) ^ 2)) := by
  have hint : Integrable (fun u : ℝ ↦ (u + x) ^ n * Real.exp (-α * u ^ 2)) := by
    have hfun : (fun u : ℝ ↦ (u + x) ^ n * Real.exp (-α * u ^ 2)) =
        fun u : ℝ ↦ ∑ k ∈ Finset.range (n + 1),
          (x ^ (n - k) * (n.choose k : ℝ)) * (u ^ k * Real.exp (-α * u ^ 2)) := by
      ext u; rw [add_pow, Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hfun]
    exact integrable_finsetSum (Finset.range (n + 1)) fun k _ ↦
      (integrable_pow_mul_exp_neg_mul_sq_aux hα k).const_mul _
  simpa only [sub_add_cancel] using hint.comp_sub_right x

/-- **Shifted Gaussian moment formula** for `0 < α`:
$\int_{\mathbb{R}} \xi^n e^{-\alpha(\xi - x)^2}\,\mathrm{d}\xi =
\sqrt{\frac{\pi}{\alpha}}\,H_n\bigl(x, \tfrac{1}{4\alpha}\bigr)$. -/
theorem integral_pow_mul_exp_neg_sub_sq {α : ℝ} (hα : 0 < α) (n : ℕ) (x : ℝ) :
    ∫ ξ : ℝ, ξ ^ n * Real.exp (-α * (ξ - x) ^ 2) =
      Real.sqrt (Real.pi / α) * Polynomial.twoVarHermite n x (1 / (4 * α)) := by
  have hshift : (∫ u : ℝ, (u + x) ^ n * Real.exp (-α * u ^ 2)) =
      ∫ ξ : ℝ, ξ ^ n * Real.exp (-α * (ξ - x) ^ 2) := by
    simpa only [add_sub_cancel_right] using MeasureTheory.integral_add_right_eq_self
      (μ := volume) (fun ξ : ℝ ↦ ξ ^ n * Real.exp (-α * (ξ - x) ^ 2)) x
  rw [← hshift]
  have hexpand : (fun u : ℝ ↦ (u + x) ^ n * Real.exp (-α * u ^ 2)) =
      fun u : ℝ ↦ ∑ k ∈ Finset.range (n + 1),
        (x ^ (n - k) * (n.choose k : ℝ)) * (u ^ k * Real.exp (-α * u ^ 2)) := by
    ext u; rw [add_pow, Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hexpand, MeasureTheory.integral_finsetSum]
  · simp_rw [MeasureTheory.integral_const_mul]
    have hodd_zero : ∀ k ∈ Finset.range (n + 1), ¬Even k →
        x ^ (n - k) * (n.choose k : ℝ) * ∫ u : ℝ, u ^ k * Real.exp (-α * u ^ 2) = 0 :=
      fun k _ hnot ↦ by
        rw [integral_pow_mul_exp_neg_mul_sq_odd α (Nat.not_even_iff_odd.mp hnot), mul_zero]
    rw [← Finset.sum_filter_of_ne (p := Even)
        fun k hk hne ↦ by_contra fun hnot ↦ hne (hodd_zero k hk hnot),
      Polynomial.twoVarHermite_def, Finset.mul_sum]
    symm
    refine Finset.sum_bij (fun r _ ↦ 2 * r) ?_ ?_ ?_ ?_
    · intro r hr; rw [Finset.mem_range] at hr
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), even_two_mul r⟩
    · intro _ _ _ _ heq; omega
    · intro k hk
      rw [Finset.mem_filter, Finset.mem_range] at hk
      obtain ⟨hk_lt, ⟨r, rfl⟩⟩ := hk
      exact ⟨r, Finset.mem_range.mpr (by omega), by omega⟩
    · intro r hr
      rw [Finset.mem_range] at hr; rw [integral_pow_mul_exp_neg_mul_sq_even hα r]
      have hprod : (n - 2 * r)! * r ! * (n.choose (2 * r) * ((2 * r)! / r !)) = n ! := by
        calc (n - 2 * r)! * r ! * (n.choose (2 * r) * ((2 * r)! / r !))
            = n.choose (2 * r) * (r ! * ((2 * r)! / r !)) * (n - 2 * r)! := by ring
          _ = n.choose (2 * r) * (2 * r)! * (n - 2 * r)! := by
              rw [Nat.mul_div_cancel' (Nat.factorial_dvd_factorial (by omega))]
          _ = n ! := Nat.choose_mul_factorial_mul_factorial (by omega)
      have hnat : n.choose (2 * r) * ((2 * r)! / r !) = n ! / ((n - 2 * r)! * r !) :=
        Nat.mul_left_cancel (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _))
          (hprod.trans
            (Nat.mul_div_cancel' ⟨n.choose (2 * r) * ((2 * r)! / r !), hprod.symm⟩).symm)
      have hcast := congrArg (Nat.cast (R := ℝ)) hnat; push_cast at hcast; rw [← hcast]; ring
  · intro k _; exact (integrable_pow_mul_exp_neg_mul_sq_aux hα k).const_mul _

/-- Integrability of the completed-square Gaussian moment integrand for `0 < α`:
$\xi \mapsto \xi^n e^{-\alpha \xi^2 + 2\alpha x \xi}$ is Lebesgue integrable on `ℝ`. -/
theorem integrable_pow_mul_exp_neg_mul_sq_add {α : ℝ} (hα : 0 < α) (n : ℕ) (x : ℝ) :
    Integrable (fun ξ : ℝ ↦ ξ ^ n * Real.exp (-α * ξ ^ 2 + 2 * α * x * ξ)) := by
  have hfun : (fun ξ : ℝ ↦ ξ ^ n * Real.exp (-α * ξ ^ 2 + 2 * α * x * ξ)) =
      fun ξ : ℝ ↦ Real.exp (α * x ^ 2) * (ξ ^ n * Real.exp (-α * (ξ - x) ^ 2)) := by
    ext ξ; rw [mul_left_comm, ← Real.exp_add,
      show α * x ^ 2 + (-α * (ξ - x) ^ 2) = -α * ξ ^ 2 + 2 * α * x * ξ by ring]
  rw [hfun]; exact (integrable_pow_mul_exp_neg_sub_sq hα n x).const_mul _

/-- **Completed-square Gaussian moment identity** for `0 < α`:
$e^{-\alpha x^2}\int_{\mathbb{R}} \xi^n e^{-\alpha \xi^2 + 2\alpha x \xi}\,\mathrm{d}\xi =
\sqrt{\frac{\pi}{\alpha}}\,H_n\bigl(x, \tfrac{1}{4\alpha}\bigr)$. -/
theorem exp_neg_mul_sq_mul_integral_pow_mul_exp {α : ℝ} (hα : 0 < α) (n : ℕ) (x : ℝ) :
    Real.exp (-α * x ^ 2) * ∫ ξ : ℝ, ξ ^ n * Real.exp (-α * ξ ^ 2 + 2 * α * x * ξ) =
      Real.sqrt (Real.pi / α) * Polynomial.twoVarHermite n x (1 / (4 * α)) := by
  rw [← MeasureTheory.integral_const_mul, ← integral_pow_mul_exp_neg_sub_sq hα n x]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
  dsimp only
  rw [mul_left_comm, ← Real.exp_add,
    show -α * x ^ 2 + (-α * ξ ^ 2 + 2 * α * x * ξ) = -α * (ξ - x) ^ 2 by ring]

end Real

/-! ### 6. Concrete non-vacuity and benchmark evaluations -/

namespace Polynomial

/-- Non-vacuity benchmark over `ℕ`: $H_2(3, 5) = 19$. -/
theorem twoVarHermite_two_nat : twoVarHermite 2 (3 : ℕ) (5 : ℕ) = 19 := by simp

/-- Non-vacuity benchmark over `ℤ`: $H_3(-2, 1) = -20$. -/
theorem twoVarHermite_three_int : twoVarHermite 3 (-2 : ℤ) (1 : ℤ) = -20 := by simp

end Polynomial

namespace Real

/-- Benchmark for `Real.iteratedDeriv_exp_mul_sq` at `n = 2`, `a = 3`, `x = 1`. -/
theorem iteratedDeriv_exp_mul_sq_two_benchmark :
    iteratedDeriv 2 (fun t : ℝ ↦ Real.exp (3 * t ^ 2)) 1 = 42 * Real.exp 3 := by
  rw [iteratedDeriv_exp_mul_sq]; simp; norm_num

/-- Benchmark for the shifted Gaussian moment at `n = 2`, `α = 1`, `x = 1`:
$\int_{\mathbb{R}} \xi^2 e^{-(\xi - 1)^2}\,\mathrm{d}\xi = \frac{3}{2}\sqrt{\pi}$. -/
theorem integral_sq_mul_exp_neg_sub_one_sq :
    ∫ ξ : ℝ, ξ ^ 2 * Real.exp (-(ξ - 1) ^ 2) = Real.sqrt Real.pi * (3 / 2) := by
  have h := integral_pow_mul_exp_neg_sub_sq (α := 1) one_pos 2 1
  simp only [neg_one_mul, div_one, mul_one, Polynomial.twoVarHermite_two, one_pow] at h
  rw [h]; norm_num

/-- Benchmark for the centered fourth Gaussian moment at `α = 1 / 2`:
$\int_{\mathbb{R}} \xi^4 e^{-\xi^2 / 2}\,\mathrm{d}\xi = 3\sqrt{2\pi}$. -/
theorem integral_pow_four_mul_exp_neg_half_sq :
    ∫ ξ : ℝ, ξ ^ 4 * Real.exp (-(1 / 2 : ℝ) * ξ ^ 2) = Real.sqrt (2 * Real.pi) * 3 := by
  have h := integral_pow_mul_exp_neg_sub_sq (α := 1 / 2) (by norm_num) 4 0
  simp only [sub_zero, Polynomial.twoVarHermite_four] at h
  rw [h]; congr 1
  · congr 1; ring
  · norm_num

end Real
