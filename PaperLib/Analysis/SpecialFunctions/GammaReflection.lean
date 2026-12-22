module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-!
# Gamma Reflection Identities on Vertical Lines

Exact closed-form evaluations of products $\Gamma(s) \Gamma(\bar{s})$ for complex arguments on
the vertical lines $\mathrm{Re}(s) = 1$, $\mathrm{Re}(s) = \frac{1}{2}$, $\mathrm{Re}(s) = d + 1$,
and $\mathrm{Re}(s) = d + \frac{1}{2}$ ($d \in \mathbb{N}$) in terms of hyperbolic functions.

## Main declarations

- `Complex.Gamma_one_add_mul_Gamma_one_sub_pure_im`:
  $\Gamma(1 + iy) \Gamma(1 - iy) = \frac{\pi y}{\sinh(\pi y)}$ for real $y \neq 0$.
- `Complex.Gamma_one_half_add_mul_Gamma_one_half_sub_pure_im`:
  $\Gamma(\tfrac{1}{2} + iy) \Gamma(\tfrac{1}{2} - iy) = \frac{\pi}{\cosh(\pi y)}$ for all
  $y \in \mathbb{R}$.
- `Complex.Gamma_nat_add_mul_Gamma_nat_sub_pure_im`:
  $\Gamma(d + 1 + iy) \Gamma(d + 1 - iy) =
  \frac{\pi y}{\sinh(\pi y)} \prod_{k=1}^d (k^2 + y^2)$ for all $d \in \mathbb{N}$ and real
  $y \neq 0$.
- `Complex.Gamma_nat_add_half_mul_Gamma_nat_sub_half_pure_im`:
  $\Gamma(d + \tfrac{1}{2} + iy) \Gamma(d + \tfrac{1}{2} - iy) =
  \frac{\pi}{\cosh(\pi y)} \prod_{k=1}^d \bigl((k - \tfrac{1}{2})^2 + y^2\bigr)$ for all
  $d \in \mathbb{N}$ and $y \in \mathbb{R}$.

## Implementation notes

These identities follow from Euler's reflection formula $\Gamma(z) \Gamma(1 - z) = \pi / \sin(\pi
z)$,
the recurrence $\Gamma(z + 1) = z \Gamma(z)$, and the circular-hyperbolic relations
$\sin(i w) = i \sinh(w)$ and $\sin(\pi / 2 + i w) = \cosh(w)$. All proofs use standard Lean
axioms.

## References

* Xiaowei Wang, *A New Series Representation Involving Root Of Unity For The Values Of Riemann
  Zeta Function At Integer Arguments*, arXiv:2010.07112 (2020) (source licensed under CC BY
  4.0).
-/

namespace Complex

open scoped BigOperators
open Finset

public section

private lemma sin_pi_mul_pure_im (y : ℝ) :
    Complex.sin ((Real.pi : ℂ) * ((y : ℂ) * Complex.I)) =
      ((Real.sinh (Real.pi * y) : ℝ) : ℂ) * Complex.I := by
  have harg : (Real.pi : ℂ) * ((y : ℂ) * Complex.I) = (((Real.pi * y : ℝ) : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [harg, Complex.sin_mul_I, ← Complex.ofReal_sinh]

private lemma sin_pi_mul_half_add_pure_im (y : ℝ) :
    Complex.sin ((Real.pi : ℂ) * (1 / 2 + (y : ℂ) * Complex.I)) =
      ((Real.cosh (Real.pi * y) : ℝ) : ℂ) := by
  have harg : (Real.pi : ℂ) * (1 / 2 + (y : ℂ) * Complex.I) =
      (((Real.pi * y : ℝ) : ℂ) * Complex.I) + (Real.pi : ℂ) / 2 := by
    push_cast
    ring
  rw [harg, Complex.sin_add_pi_div_two, Complex.cos_mul_I, ← Complex.ofReal_cosh]

/-- Reflection identity on the vertical line $\mathrm{Re}(s) = 1$: for every nonzero
$y \in \mathbb{R}$,
$$\Gamma(1 + iy) \Gamma(1 - iy) = \frac{\pi y}{\sinh(\pi y)}.$$ -/
theorem Gamma_one_add_mul_Gamma_one_sub_pure_im {y : ℝ} (hy : y ≠ 0) :
    Complex.Gamma (1 + (y : ℂ) * Complex.I) * Complex.Gamma (1 - (y : ℂ) * Complex.I) =
      ((Real.pi * y / Real.sinh (Real.pi * y) : ℝ) : ℂ) := by
  have hiy : (y : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hy) Complex.I_ne_zero
  have hrec : Complex.Gamma (1 + (y : ℂ) * Complex.I) =
      ((y : ℂ) * Complex.I) * Complex.Gamma ((y : ℂ) * Complex.I) := by
    rw [add_comm, Complex.Gamma_add_one _ hiy]
  have hrefl := Complex.Gamma_mul_Gamma_one_sub ((y : ℂ) * Complex.I)
  rw [sin_pi_mul_pure_im] at hrefl
  have hsinh : ((Real.sinh (Real.pi * y) : ℝ) : ℂ) ≠ 0 := by
    refine Complex.ofReal_ne_zero.mpr fun h ↦ ?_
    rw [Real.sinh_eq] at h
    have h1 : Real.exp (Real.pi * y) = Real.exp (-(Real.pi * y)) := by linarith
    have h2 := Real.exp_injective h1
    exact mul_ne_zero Real.pi_ne_zero hy (by linarith)
  rw [hrec, mul_assoc, hrefl]
  push_cast
  field_simp [hsinh, Complex.I_ne_zero]

/-- Reflection identity on the critical line $\mathrm{Re}(s) = \frac{1}{2}$: for every
$y \in \mathbb{R}$,
$$\Gamma\bigl(\tfrac{1}{2} + iy\bigr) \Gamma\bigl(\tfrac{1}{2} - iy\bigr) =
  \frac{\pi}{\cosh(\pi y)}.$$ -/
theorem Gamma_one_half_add_mul_Gamma_one_half_sub_pure_im (y : ℝ) :
    Complex.Gamma (1 / 2 + (y : ℂ) * Complex.I) * Complex.Gamma (1 / 2 - (y : ℂ) * Complex.I) =
      ((Real.pi / Real.cosh (Real.pi * y) : ℝ) : ℂ) := by
  have hsub : 1 - (1 / 2 + (y : ℂ) * Complex.I) = 1 / 2 - (y : ℂ) * Complex.I := by ring
  have hrefl := Complex.Gamma_mul_Gamma_one_sub (1 / 2 + (y : ℂ) * Complex.I)
  rw [hsub, sin_pi_mul_half_add_pure_im] at hrefl
  simpa [Complex.ofReal_div] using hrefl

/-- Vertical-line Gamma product identity at integer abscissae $\mathrm{Re}(s) = d + 1$: for all
$d \in \mathbb{N}$ and nonzero $y \in \mathbb{R}$,
$$\Gamma(d + 1 + iy) \Gamma(d + 1 - iy) =
  \frac{\pi y}{\sinh(\pi y)} \prod_{k=1}^d (k^2 + y^2).$$ -/
theorem Gamma_nat_add_mul_Gamma_nat_sub_pure_im (d : ℕ) {y : ℝ} (hy : y ≠ 0) :
    Complex.Gamma ((d + 1 : ℂ) + (y : ℂ) * Complex.I) *
        Complex.Gamma ((d + 1 : ℂ) - (y : ℂ) * Complex.I) =
      (((Real.pi * y / Real.sinh (Real.pi * y)) *
        ∏ k ∈ Finset.Icc 1 d, ((k : ℝ) ^ 2 + y ^ 2) : ℝ) : ℂ) := by
  induction d with
  | zero =>
    simp only [Nat.cast_zero, zero_add, Finset.Icc_eq_empty_of_lt zero_lt_one,
      Finset.prod_empty, mul_one]
    exact Gamma_one_add_mul_Gamma_one_sub_pure_im hy
  | succ d ih =>
    have h1_ne : (d + 1 : ℂ) + (y : ℂ) * Complex.I ≠ 0 := by
      intro h0
      have hre := congrArg Complex.re h0
      simp only [add_re, natCast_re, one_re, mul_I_re, ofReal_im, neg_zero, zero_re] at hre
      linarith [Nat.cast_nonneg (α := ℝ) d]
    have h2_ne : (d + 1 : ℂ) - (y : ℂ) * Complex.I ≠ 0 := by
      intro h0
      have hre := congrArg Complex.re h0
      simp only [sub_re, add_re, natCast_re, one_re, mul_I_re, ofReal_im, neg_zero, zero_re] at hre
      linarith [Nat.cast_nonneg (α := ℝ) d]
    have hG1 : Complex.Gamma (((d + 1 : ℕ) : ℂ) + 1 + (y : ℂ) * Complex.I) =
        ((d + 1 : ℂ) + (y : ℂ) * Complex.I) *
          Complex.Gamma ((d + 1 : ℂ) + (y : ℂ) * Complex.I) := by
      rw [show ((d + 1 : ℕ) : ℂ) + 1 + (y : ℂ) * Complex.I =
            ((d + 1 : ℂ) + (y : ℂ) * Complex.I) + 1 by push_cast; ring,
        Complex.Gamma_add_one _ h1_ne]
    have hG2 : Complex.Gamma (((d + 1 : ℕ) : ℂ) + 1 - (y : ℂ) * Complex.I) =
        ((d + 1 : ℂ) - (y : ℂ) * Complex.I) *
          Complex.Gamma ((d + 1 : ℂ) - (y : ℂ) * Complex.I) := by
      rw [show ((d + 1 : ℕ) : ℂ) + 1 - (y : ℂ) * Complex.I =
            ((d + 1 : ℂ) - (y : ℂ) * Complex.I) + 1 by push_cast; ring,
        Complex.Gamma_add_one _ h2_ne]
    have hIcc : Finset.Icc 1 (d + 1) = insert (d + 1) (Finset.Icc 1 d) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : d + 1 ∉ Finset.Icc 1 d := by simp
    rw [hG1, hG2, hIcc, Finset.prod_insert hnot]
    have hstep : ((d : ℂ) + 1 + (y : ℂ) * Complex.I) *
        ((d : ℂ) + 1 - (y : ℂ) * Complex.I) =
        (((((d + 1 : ℕ) : ℝ) ^ 2 + y ^ 2 : ℝ) : ℂ)) := by
      push_cast
      calc
        ((d : ℂ) + 1 + (y : ℂ) * Complex.I) * ((d : ℂ) + 1 - (y : ℂ) * Complex.I)
            = ((d : ℂ) + 1) ^ 2 - (y : ℂ) ^ 2 * Complex.I ^ 2 := by ring
        _ = ((d : ℂ) + 1) ^ 2 - (y : ℂ) ^ 2 * (-1) := by rw [Complex.I_sq]
        _ = ((d : ℂ) + 1) ^ 2 + (y : ℂ) ^ 2 := by ring
    calc
      ((d : ℂ) + 1 + (y : ℂ) * Complex.I) *
          Complex.Gamma ((d + 1 : ℂ) + (y : ℂ) * Complex.I) *
          (((d : ℂ) + 1 - (y : ℂ) * Complex.I) *
            Complex.Gamma ((d + 1 : ℂ) - (y : ℂ) * Complex.I))
          = (((d : ℂ) + 1 + (y : ℂ) * Complex.I) *
              ((d : ℂ) + 1 - (y : ℂ) * Complex.I)) *
              (Complex.Gamma ((d + 1 : ℂ) + (y : ℂ) * Complex.I) *
                Complex.Gamma ((d + 1 : ℂ) - (y : ℂ) * Complex.I)) := by ring
      _ = ((((d + 1 : ℕ) : ℝ) ^ 2 + y ^ 2 : ℝ) : ℂ) *
            (((Real.pi * y / Real.sinh (Real.pi * y)) *
              ∏ k ∈ Finset.Icc 1 d, ((k : ℝ) ^ 2 + y ^ 2) : ℝ) : ℂ) := by
            rw [hstep, ih]
      _ = (((Real.pi * y / Real.sinh (Real.pi * y)) *
            ((((d + 1 : ℕ) : ℝ) ^ 2 + y ^ 2) *
              ∏ k ∈ Finset.Icc 1 d, ((k : ℝ) ^ 2 + y ^ 2)) : ℝ) : ℂ) := by
            rw [← Complex.ofReal_mul]
            congr 1
            ring

/-- Vertical-line Gamma product identity at half-integer abscissae
$\mathrm{Re}(s) = d + \frac{1}{2}$: for all $d \in \mathbb{N}$ and $y \in \mathbb{R}$,
$$\Gamma\bigl(d + \tfrac{1}{2} + iy\bigr) \Gamma\bigl(d + \tfrac{1}{2} - iy\bigr) =
  \frac{\pi}{\cosh(\pi y)} \prod_{k=1}^d \bigl((k - \tfrac{1}{2})^2 + y^2\bigr).$$ -/
theorem Gamma_nat_add_half_mul_Gamma_nat_sub_half_pure_im (d : ℕ) (y : ℝ) :
    Complex.Gamma ((d : ℂ) + 1 / 2 + (y : ℂ) * Complex.I) *
        Complex.Gamma ((d : ℂ) + 1 / 2 - (y : ℂ) * Complex.I) =
      (((Real.pi / Real.cosh (Real.pi * y)) *
        ∏ k ∈ Finset.Icc 1 d, (((k : ℝ) - 1 / 2) ^ 2 + y ^ 2) : ℝ) : ℂ) := by
  induction d with
  | zero =>
    simp only [Nat.cast_zero, zero_add, Finset.Icc_eq_empty_of_lt zero_lt_one,
      Finset.prod_empty, mul_one]
    exact Gamma_one_half_add_mul_Gamma_one_half_sub_pure_im y
  | succ d ih =>
    have h1_ne : (d : ℂ) + 1 / 2 + (y : ℂ) * Complex.I ≠ 0 := by
      intro h0
      have hre := congrArg Complex.re h0
      simp only [add_re, natCast_re, div_ofNat_re, one_re, mul_I_re, ofReal_im,
        neg_zero, zero_re] at hre
      linarith [Nat.cast_nonneg (α := ℝ) d]
    have h2_ne : (d : ℂ) + 1 / 2 - (y : ℂ) * Complex.I ≠ 0 := by
      intro h0
      have hre := congrArg Complex.re h0
      simp only [sub_re, add_re, natCast_re, div_ofNat_re, one_re, mul_I_re, ofReal_im,
        neg_zero, zero_re] at hre
      linarith [Nat.cast_nonneg (α := ℝ) d]
    have hG1 : Complex.Gamma (((d + 1 : ℕ) : ℂ) + 1 / 2 + (y : ℂ) * Complex.I) =
        ((d : ℂ) + 1 / 2 + (y : ℂ) * Complex.I) *
          Complex.Gamma ((d : ℂ) + 1 / 2 + (y : ℂ) * Complex.I) := by
      rw [show ((d + 1 : ℕ) : ℂ) + 1 / 2 + (y : ℂ) * Complex.I =
            ((d : ℂ) + 1 / 2 + (y : ℂ) * Complex.I) + 1 by push_cast; ring,
        Complex.Gamma_add_one _ h1_ne]
    have hG2 : Complex.Gamma (((d + 1 : ℕ) : ℂ) + 1 / 2 - (y : ℂ) * Complex.I) =
        ((d : ℂ) + 1 / 2 - (y : ℂ) * Complex.I) *
          Complex.Gamma ((d : ℂ) + 1 / 2 - (y : ℂ) * Complex.I) := by
      rw [show ((d + 1 : ℕ) : ℂ) + 1 / 2 - (y : ℂ) * Complex.I =
            ((d : ℂ) + 1 / 2 - (y : ℂ) * Complex.I) + 1 by push_cast; ring,
        Complex.Gamma_add_one _ h2_ne]
    have hIcc : Finset.Icc 1 (d + 1) = insert (d + 1) (Finset.Icc 1 d) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : d + 1 ∉ Finset.Icc 1 d := by simp
    rw [hG1, hG2, hIcc, Finset.prod_insert hnot]
    have hstep : ((d : ℂ) + 1 / 2 + (y : ℂ) * Complex.I) *
        ((d : ℂ) + 1 / 2 - (y : ℂ) * Complex.I) =
        (((((d + 1 : ℕ) : ℝ) - 1 / 2) ^ 2 + y ^ 2 : ℝ) : ℂ) := by
      push_cast
      calc
        ((d : ℂ) + 1 / 2 + (y : ℂ) * Complex.I) * ((d : ℂ) + 1 / 2 - (y : ℂ) * Complex.I)
            = ((d : ℂ) + 1 / 2) ^ 2 - (y : ℂ) ^ 2 * Complex.I ^ 2 := by ring
        _ = ((d : ℂ) + 1 / 2) ^ 2 - (y : ℂ) ^ 2 * (-1) := by rw [Complex.I_sq]
        _ = ((d : ℂ) + 1 - 1 / 2) ^ 2 + (y : ℂ) ^ 2 := by ring
    calc
      ((d : ℂ) + 1 / 2 + (y : ℂ) * Complex.I) *
          Complex.Gamma ((d : ℂ) + 1 / 2 + (y : ℂ) * Complex.I) *
          (((d : ℂ) + 1 / 2 - (y : ℂ) * Complex.I) *
            Complex.Gamma ((d : ℂ) + 1 / 2 - (y : ℂ) * Complex.I))
          = (((d : ℂ) + 1 / 2 + (y : ℂ) * Complex.I) *
              ((d : ℂ) + 1 / 2 - (y : ℂ) * Complex.I)) *
              (Complex.Gamma ((d : ℂ) + 1 / 2 + (y : ℂ) * Complex.I) *
                Complex.Gamma ((d : ℂ) + 1 / 2 - (y : ℂ) * Complex.I)) := by ring
      _ = (((((d + 1 : ℕ) : ℝ) - 1 / 2) ^ 2 + y ^ 2 : ℝ) : ℂ) *
            (((Real.pi / Real.cosh (Real.pi * y)) *
              ∏ k ∈ Finset.Icc 1 d, (((k : ℝ) - 1 / 2) ^ 2 + y ^ 2) : ℝ) : ℂ) := by
            rw [hstep, ih]
      _ = (((Real.pi / Real.cosh (Real.pi * y)) *
            (((((d + 1 : ℕ) : ℝ) - 1 / 2) ^ 2 + y ^ 2) *
              ∏ k ∈ Finset.Icc 1 d, (((k : ℝ) - 1 / 2) ^ 2 + y ^ 2)) : ℝ) : ℂ) := by
            rw [← Complex.ofReal_mul]
            congr 1
            ring

end

end Complex
