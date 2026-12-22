/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Analysis.Fourier.ExpCos

/-!
# Linear-Phase Exponential Circle Integrals for Modified Bessel Functions

This module evaluates the linear-phase exponential circle integrals
`∫ x in -π..π, exp (a * cos x + b * sin x) = 2 * π * I₀(√(a² + b²))`, the normalized Haar-period
form `(1 / (2 * π)) * ∫ x in -π..π, exp (a * cos x + b * sin x) = I₀(√(a² + b²))`, and the
`[0, 2 * π]` period-shifted equivalent for arbitrary `a b : ℝ`, together with concrete witness
evaluations at `(0, 0)`, `(2, 0)`, and `(3, 4)`.

## Main declarations

* `Real.integral_exp_mul_cos_add_mul_sin`:
  `∫ x in -π..π, exp (a * cos x + b * sin x) = 2 * π * besselI 0 √(a ^ 2 + b ^ 2)`.
* `Real.one_div_two_pi_mul_integral_exp_mul_cos_add_mul_sin`:
  `(1 / (2 * π)) * ∫ x in -π..π, exp (a * cos x + b * sin x) = besselI 0 √(a ^ 2 + b ^ 2)`.
* `Real.integral_zero_two_pi_exp_mul_cos_add_mul_sin`:
  `∫ x in 0..(2 * π), exp (a * cos x + b * sin x) = 2 * π * besselI 0 √(a ^ 2 + b ^ 2)`.
* `Real.integral_exp_zero_phase`, `Real.two_pi_lt_integral_exp_three_four_phase`,
  `Real.integral_exp_two_cos_eq`: concrete witnesses at `(0, 0)`, `(3, 4)`, and `(2, 0)`.

## References

* Hassan Jolany, *An identity for the infinite sum $\sum_{n=0}^\infty\frac{1}{(n!)^3}$*,
  arXiv:1809.10607 (2018) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory AddCircle
open scoped Real

namespace Real

private lemma linear_cos_sin_eq_norm_mul_cos_sub (a b x : ℝ) :
    a * cos x + b * sin x =
      √(a ^ 2 + b ^ 2) * cos (x - Complex.arg (a + b * Complex.I)) := by
  let z : ℂ := (a : ℂ) + (b : ℂ) * Complex.I
  have hnorm : ‖z‖ = √(a ^ 2 + b ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_apply]
    simp [z, sq]
  have ha : ‖z‖ * cos (Complex.arg z) = a := by simp [z]
  have hb : ‖z‖ * sin (Complex.arg z) = b := by simp [z]
  calc a * cos x + b * sin x
      = ‖z‖ * cos (Complex.arg z) * cos x + ‖z‖ * sin (Complex.arg z) * sin x := by
        rw [ha, hb]
    _ = ‖z‖ * cos (x - Complex.arg z) := by
        rw [cos_sub]
        ring
    _ = √(a ^ 2 + b ^ 2) * cos (x - Complex.arg (a + b * Complex.I)) := by rw [hnorm]

private lemma exp_linear_phase_periodic (a b : ℝ) :
    Function.Periodic (fun x : ℝ ↦ exp (a * cos x + b * sin x)) (2 * π) := by
  intro x
  simp [cos_add_two_pi, sin_add_two_pi]

/-- **Linear-phase exponential circle integral for `I₀`, normalized form.** For all `a b : ℝ`,
`(1 / (2 * π)) * ∫ x in -π..π, exp (a * cos x + b * sin x) = I₀(√(a² + b²))`. -/
theorem one_div_two_pi_mul_integral_exp_mul_cos_add_mul_sin (a b : ℝ) :
    (1 / (2 * Real.pi)) * ∫ x in -Real.pi..Real.pi, Real.exp (a * Real.cos x + b * Real.sin x) =
      Real.besselI 0 (Real.sqrt (a ^ 2 + b ^ 2)) := by
  let : Fact (0 < 2 * π) := ⟨two_pi_pos⟩
  let φ : ℝ := Complex.arg ((a : ℂ) + (b : ℂ) * Complex.I)
  let r : ℝ := √(a ^ 2 + b ^ 2)
  have hcircle := integral_exp_mul_cos_sub (φ : AddCircle (2 * π)) r
  rw [integral_haarAddCircle, ← AddCircle.intervalIntegral_preimage (2 * π) (-π)
    (fun θ : AddCircle (2 * π) ↦ exp (r * cos_periodic.lift (θ - (φ : AddCircle (2 * π))))),
    show -π + 2 * π = π by ring, smul_eq_mul, ← one_div] at hcircle
  refine Eq.trans ?_ hcircle
  congr 1
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  rw [← AddCircle.coe_sub, Function.Periodic.lift_coe, linear_cos_sin_eq_norm_mul_cos_sub]

/-- **Linear-phase exponential circle integral for `I₀`.** For all `a b : ℝ`,
`∫ x in -π..π, exp (a * cos x + b * sin x) = 2 * π * I₀(√(a² + b²))`. -/
theorem integral_exp_mul_cos_add_mul_sin (a b : ℝ) :
    ∫ x in -Real.pi..Real.pi, Real.exp (a * Real.cos x + b * Real.sin x) =
      2 * Real.pi * Real.besselI 0 (Real.sqrt (a ^ 2 + b ^ 2)) := by
  have h := one_div_two_pi_mul_integral_exp_mul_cos_add_mul_sin a b
  have hpi : (2 * π) ≠ 0 := two_pi_pos.ne'
  calc ∫ x in -π..π, exp (a * cos x + b * sin x)
      = (2 * π) * ((1 / (2 * π)) * ∫ x in -π..π, exp (a * cos x + b * sin x)) := by
        field_simp [hpi]
    _ = 2 * π * besselI 0 √(a ^ 2 + b ^ 2) := by rw [h]

/-- **Period-shifted linear-phase exponential circle integral for `I₀`.** For all `a b : ℝ`,
`∫ x in 0..(2 * π), exp (a * cos x + b * sin x) = 2 * π * I₀(√(a² + b²))`. -/
theorem integral_zero_two_pi_exp_mul_cos_add_mul_sin (a b : ℝ) :
    ∫ x in (0 : ℝ)..(2 * Real.pi), Real.exp (a * Real.cos x + b * Real.sin x) =
      2 * Real.pi * Real.besselI 0 (Real.sqrt (a ^ 2 + b ^ 2)) := by
  have hshift := (exp_linear_phase_periodic a b).intervalIntegral_add_eq 0 (-π)
  rw [zero_add, show -π + 2 * π = π by ring] at hshift
  exact hshift.trans (integral_exp_mul_cos_add_mul_sin a b)

/-- Concrete zero-phase witness:
`∫ x in -π..π, exp (0 * cos x + 0 * sin x) = 2 * π`. -/
theorem integral_exp_zero_phase :
    ∫ x in -Real.pi..Real.pi, Real.exp (0 * Real.cos x + 0 * Real.sin x) = 2 * Real.pi := by
  rw [integral_exp_mul_cos_add_mul_sin]
  norm_num [besselI_zero]

/-- Concrete pure-cosine witness:
`∫ x in -π..π, exp (2 * cos x) = 2 * π * I₀(2)`. -/
theorem integral_exp_two_cos_eq :
    ∫ x in -Real.pi..Real.pi, Real.exp (2 * Real.cos x) = 2 * Real.pi * Real.besselI 0 2 := by
  have h := integral_exp_mul_cos_add_mul_sin 2 0
  have hsq : √((2 : ℝ) ^ 2 + 0 ^ 2) = 2 := by
    rw [show (2 : ℝ) ^ 2 + 0 ^ 2 = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)]
  simpa [hsq] using h

/-- Concrete Pythagorean witness showing the phase integral strictly exceeds `2 * π` at
`(a, b) = (3, 4)`: `2 * π < ∫ x in -π..π, exp (3 * cos x + 4 * sin x)`. -/
theorem two_pi_lt_integral_exp_three_four_phase :
    2 * Real.pi < ∫ x in -Real.pi..Real.pi, Real.exp (3 * Real.cos x + 4 * Real.sin x) := by
  rw [integral_exp_mul_cos_add_mul_sin]
  have hsq : √((3 : ℝ) ^ 2 + 4 ^ 2) = 5 := by
    rw [show (3 : ℝ) ^ 2 + 4 ^ 2 = 5 ^ 2 by norm_num, sqrt_sq (by norm_num)]
  rw [hsq]
  have hsum := hasSum_besselI_natCast 0 5
  simp only [Nat.cast_zero, add_zero] at hsum
  have h01 := sum_le_hasSum (Finset.range 2) (fun j _ ↦ by positivity) hsum
  have h1lt : 1 < besselI 0 5 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial] at h01
    linarith
  nlinarith [two_pi_pos]

end Real
