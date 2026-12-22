module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import PaperLib.Geometry.IndexTheory.BismutGoetteGenus
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Periodic Cylinder Green Kernel, Poisson Fourier Series, and Hyperbolic Cotangent Asymptotics

This module develops the periodic image sum of the radial-circle Laplace/Coulomb denominator on a
cylinder of circumference `2 π R`, its hyperbolic-trigonometric closed form, term-by-term radial
differentiation, bilateral Poisson Fourier and `coth`-convolution expansions, and Laurent-Taylor
asymptotics of `Real.coth` and `1 / Real.sinh ^ 2` near the origin:

1. **Periodic cylinder lattice sum and closed form**: unconditional `ℤ`-summability and identity
   `\sum_{n \in \mathbb{Z}} (r^2 + (w - 2 π n R)^2)^{-1} =
   (2 R r)^{-1} \sinh(r / R) / (\cosh(r / R) - \cos(w / R))` for `0 < r` and `0 < R`, normalized
   form `\sum_{n \in \mathbb{Z}} ((a - n)^2 + b^2)^{-1}`, strict exponential-screening comparison,
   and term-by-term radial derivative `\sum_{n \in \mathbb{Z}} 2 r (r^2 + (w - 2 π n R)^2)^{-2}`.
2. **Bilateral Poisson Fourier series and `coth` convolution**: exact `ℤ`-Fourier expansion of
   `\sinh x / (\cosh x - \cos y)`, discrete bilateral exponential convolution
   `\sum_{k \in \mathbb{Z}} e^{-(|k| + |n - k|) x} = (|n| + \coth x) e^{-|n| x}`, and `ℤ`-Fourier
   series of the squared cylinder kernel.
3. **Origin Laurent-Taylor asymptotics**: `\coth u - 1 / u - u / 3 = O(u^3)` and
   `1 / \sinh^2 u - 1 / u^2 + 1 / 3 = O(u^2)` as `u → 0` through `u ≠ 0`.

## Main declarations

* `Real.periodicCylinderKernel`, `Real.periodicCylinderKernel_def`,
  `Real.periodicCylinderClosedForm`, `Real.periodicCylinderClosedForm_def`,
  `Real.cosh_div_sub_cos_div_pos`, `Real.summable_periodicCylinderKernel`,
  `Real.periodicCylinderKernel_eq_closedForm`, `Real.tsum_inv_sub_int_sq_add_sq`,
  `Real.tsum_exp_neg_mul_sqrt_div_lt_coulomb`, `Real.hasDerivAt_periodicCylinderClosedForm_r`,
  `Real.tsum_two_mul_div_periodicCylinder_sq`, `Real.periodicCylinderKernel_unit_pos`: periodic
  cylinder kernel, closed form, normalized and screened sums, radial derivative, and unit witness.
* `Real.hasSum_exp_neg_abs_mul_cexp`, `Real.tsum_exp_neg_abs_add_abs_sub_eq_add_coth`,
  `Real.periodicCylinderClosedForm_sq_eq_fourier`: bilateral Poisson Fourier series, discrete
  exponential convolution with `Real.coth`, and squared cylinder kernel Fourier series.
* `Real.isBigO_coth_sub_inv_sub_div_three`, `Real.isBigO_inv_sinh_sq_sub_inv_sq_add_inv_three`:
  Laurent-Taylor remainders of `Real.coth` and `1 / Real.sinh ^ 2` on `𝓝[≠] 0`.

## References

* Sêcloka Lazare Guedezounme, Antonin Danvidé Kanfon, Dine Ousmane Samary, *Spherically
  symmetric potential in noncommutative spacetime with a compactified extra dimensions*,
  arXiv:1602.04610 (2016) (source licensed under CC0 1.0).
-/

@[expose] public section

noncomputable section

open Asymptotics Complex Filter Set
open scoped Topology

namespace Real

/-! ### Section 1: Periodic Cylinder Lattice Kernel and Radial Differentiation -/

/-- Periodic cylinder image sum `\sum_{n \in \mathbb{Z}} (r^2 + (w - 2 π n R)^2)^{-1}` on a circle
of radius `R`. -/
def periodicCylinderKernel (R r w : ℝ) : ℝ :=
  ∑' n : ℤ, 1 / (r ^ 2 + (w - 2 * Real.pi * (n : ℝ) * R) ^ 2)

/-- Definitional unfolding of `Real.periodicCylinderKernel`. -/
theorem periodicCylinderKernel_def (R r w : ℝ) :
    periodicCylinderKernel R r w =
      ∑' n : ℤ, 1 / (r ^ 2 + (w - 2 * Real.pi * (n : ℝ) * R) ^ 2) :=
  rfl

/-- Hyperbolic-trigonometric closed form
`(2 R r)^{-1} \sinh(r / R) / (\cosh(r / R) - \cos(w / R))` of `Real.periodicCylinderKernel`. -/
def periodicCylinderClosedForm (R r w : ℝ) : ℝ :=
  (1 / (2 * R * r)) * (Real.sinh (r / R) / (Real.cosh (r / R) - Real.cos (w / R)))

/-- Definitional unfolding of `Real.periodicCylinderClosedForm`. -/
theorem periodicCylinderClosedForm_def (R r w : ℝ) :
    periodicCylinderClosedForm R r w =
      (1 / (2 * R * r)) * (Real.sinh (r / R) / (Real.cosh (r / R) - Real.cos (w / R))) :=
  rfl

/-- Strict positivity of `\cosh(r / R) - \cos(w / R)` for `0 < r` and `0 < R`. -/
theorem cosh_div_sub_cos_div_pos {R r : ℝ} (hr : 0 < r) (hR : 0 < R) (w : ℝ) :
    0 < Real.cosh (r / R) - Real.cos (w / R) := by
  have h1 : 1 < Real.cosh (r / R) := Real.one_lt_cosh.mpr (ne_of_gt (div_pos hr hR))
  have h2 : Real.cos (w / R) ≤ 1 := Real.cos_le_one (w / R)
  linarith

private lemma im_ne_zero_mem_integerComplement {z : ℂ} (hz : z.im ≠ 0) :
    z ∈ Complex.integerComplement := by
  rintro ⟨n, rfl⟩
  simp at hz

private lemma cylinder_coth_term_eq {R : ℝ} (hR : R ≠ 0) (r w : ℝ) (n : ℤ) :
    let w₁ : ℂ := ((r : ℂ) - Complex.I * (w : ℂ)) / (R : ℂ)
    let w₂ : ℂ := (-(r : ℂ) - Complex.I * (w : ℂ)) / (R : ℂ)
    (w₂ - w₁) /
        ((2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) + w₁) *
          (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) + w₂)) =
      ((2 * r * R / (r ^ 2 + (w - 2 * Real.pi * (n : ℝ) * R) ^ 2) : ℝ) : ℂ) := by
  intro w₁ w₂
  have hRC : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR
  by_cases hden : r ^ 2 + (w - 2 * Real.pi * (n : ℝ) * R) ^ 2 = 0
  · have hdenC : ((r : ℂ) ^ 2 + ((w : ℂ) - 2 * (Real.pi : ℂ) * (n : ℂ) * (R : ℂ)) ^ 2) = 0 := by
      exact_mod_cast hden
    have hprod : (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) + w₁) *
        (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) + w₂) = 0 := by
      simp only [w₁, w₂]
      field_simp [hRC]
      calc
        (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (R : ℂ) + ((r : ℂ) - Complex.I * (w : ℂ))) *
            (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (R : ℂ) +
              (-(r : ℂ) - Complex.I * (w : ℂ)))
          = -((r : ℂ) ^ 2) +
              Complex.I ^ 2 * ((w : ℂ) - 2 * (Real.pi : ℂ) * (n : ℂ) * (R : ℂ)) ^ 2 := by
            ring
        _ = -((r : ℂ) ^ 2 + ((w : ℂ) - 2 * (Real.pi : ℂ) * (n : ℂ) * (R : ℂ)) ^ 2) := by
            rw [Complex.I_sq]; ring
        _ = (R : ℂ) ^ 2 * 0 := by rw [hdenC, neg_zero, mul_zero]
    rw [hprod, div_zero, hden, div_zero, Complex.ofReal_zero]
  · have hdenC : ((r : ℂ) ^ 2 + ((w : ℂ) - 2 * (Real.pi : ℂ) * (n : ℂ) * (R : ℂ)) ^ 2) ≠ 0 := by
      exact_mod_cast hden
    have hprod : (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) + w₁) *
        (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) + w₂) =
        -((r : ℂ) ^ 2 + ((w : ℂ) - 2 * (Real.pi : ℂ) * (n : ℂ) * (R : ℂ)) ^ 2) / (R : ℂ) ^ 2 := by
      simp only [w₁, w₂]
      field_simp [hRC]
      calc
        (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (R : ℂ) + ((r : ℂ) - Complex.I * (w : ℂ))) *
            (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (R : ℂ) +
              (-(r : ℂ) - Complex.I * (w : ℂ)))
          = -((r : ℂ) ^ 2) +
              Complex.I ^ 2 * ((w : ℂ) - 2 * (Real.pi : ℂ) * (n : ℂ) * (R : ℂ)) ^ 2 := by
            ring
        _ = -((r : ℂ) ^ 2 + ((w : ℂ) - 2 * (Real.pi : ℂ) * (n : ℂ) * (R : ℂ)) ^ 2) := by
            rw [Complex.I_sq]; ring
    rw [hprod]
    have hnum : w₂ - w₁ = -2 * (r : ℂ) / (R : ℂ) := by
      simp only [w₁, w₂]
      ring
    rw [hnum]
    push_cast
    field_simp [hRC, hdenC]

private lemma sinh_half_mul_cos_half_sq_add {x y : ℝ} :
    (Real.sinh (x / 2) * Real.cos (y / 2)) ^ 2 + (Real.cosh (x / 2) * Real.sin (y / 2)) ^ 2 =
      (Real.cosh x - Real.cos y) / 2 := by
  have hx : Real.cosh x = Real.cosh (x / 2) ^ 2 + Real.sinh (x / 2) ^ 2 := by
    simpa [two_mul] using Real.cosh_two_mul (x / 2)
  have hch : Real.cosh (x / 2) ^ 2 - Real.sinh (x / 2) ^ 2 = 1 :=
    Real.cosh_sq_sub_sinh_sq (x / 2)
  have hcs : Real.cos (y / 2) ^ 2 + Real.sin (y / 2) ^ 2 = 1 :=
    Real.cos_sq_add_sin_sq (y / 2)
  have hy : Real.cos y = Real.cos (y / 2) ^ 2 - Real.sin (y / 2) ^ 2 := by
    have h2 := Real.cos_two_mul (y / 2)
    rw [show 2 * (y / 2) = y by ring] at h2
    linarith
  linear_combination
    -(1 / 2 : ℝ) * hx + (1 / 2 : ℝ) * hy +
      ((1 / 2 : ℝ) * (Real.cosh (x / 2) ^ 2 + Real.sinh (x / 2) ^ 2)) * hcs -
      ((1 / 2 : ℝ) * (Real.cos (y / 2) ^ 2 - Real.sin (y / 2) ^ 2)) * hch

private lemma cylinder_coth_closedForm_eq {R r : ℝ} (hr : 0 < r) (hR : 0 < R) (w : ℝ) :
    let w₁ : ℂ := ((r : ℂ) - Complex.I * (w : ℂ)) / (R : ℂ)
    let w₂ : ℂ := (-(r : ℂ) - Complex.I * (w : ℂ)) / (R : ℂ)
    (Complex.coth (w₁ / 2) - Complex.coth (w₂ / 2)) / 2 =
      ((Real.sinh (r / R) / (Real.cosh (r / R) - Real.cos (w / R)) : ℝ) : ℂ) := by
  intro w₁ w₂
  set x : ℝ := r / R
  set y : ℝ := w / R
  set u : ℝ := x / 2
  set v : ℝ := y / 2
  have hw₁ : w₁ / 2 = (u : ℂ) - Complex.I * (v : ℂ) := by
    simp only [w₁, u, v, x, y]
    push_cast
    ring
  have hw₂ : w₂ / 2 = -(u : ℂ) - Complex.I * (v : ℂ) := by
    simp only [w₂, u, v, x, y]
    push_cast
    ring
  rw [hw₁, hw₂, Complex.coth_eq_cosh_div_sinh, Complex.coth_eq_cosh_div_sinh]
  have hs1 : Complex.sinh ((u : ℂ) - Complex.I * (v : ℂ)) =
      ((Real.sinh u * Real.cos v : ℝ) : ℂ) - Complex.I * ((Real.cosh u * Real.sin v : ℝ) : ℂ) := by
    rw [Complex.sinh_sub, mul_comm Complex.I (v : ℂ), Complex.cosh_mul_I, Complex.sinh_mul_I,
      ← Complex.ofReal_sinh, ← Complex.ofReal_cosh, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    push_cast
    ring
  have hs2 : Complex.sinh (-(u : ℂ) - Complex.I * (v : ℂ)) =
      -(((Real.sinh u * Real.cos v : ℝ) : ℂ) +
        Complex.I * ((Real.cosh u * Real.sin v : ℝ) : ℂ)) := by
    rw [Complex.sinh_sub, Complex.sinh_neg, Complex.cosh_neg, mul_comm Complex.I (v : ℂ),
      Complex.cosh_mul_I, Complex.sinh_mul_I, ← Complex.ofReal_sinh, ← Complex.ofReal_cosh,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    push_cast
    ring
  have hden_pos : 0 < Real.cosh x - Real.cos y := cosh_div_sub_cos_div_pos hr hR w
  have hprod : Complex.sinh ((u : ℂ) - Complex.I * (v : ℂ)) *
      Complex.sinh (-(u : ℂ) - Complex.I * (v : ℂ)) =
      -((Real.cosh x - Real.cos y : ℝ) : ℂ) / 2 := by
    rw [hs1, hs2]
    calc
      (((Real.sinh u * Real.cos v : ℝ) : ℂ) - Complex.I * ((Real.cosh u * Real.sin v : ℝ) : ℂ)) *
          -(((Real.sinh u * Real.cos v : ℝ) : ℂ) +
            Complex.I * ((Real.cosh u * Real.sin v : ℝ) : ℂ))
        = -((((Real.sinh u * Real.cos v : ℝ) : ℂ) ^ 2) -
            Complex.I ^ 2 * ((Real.cosh u * Real.sin v : ℝ) : ℂ) ^ 2) := by ring
      _ = -((((Real.sinh u * Real.cos v) ^ 2 + (Real.cosh u * Real.sin v) ^ 2 : ℝ) : ℂ)) := by
          rw [Complex.I_sq]
          push_cast
          ring
      _ = -((Real.cosh x - Real.cos y : ℝ) : ℂ) / 2 := by
          rw [sinh_half_mul_cos_half_sq_add]
          push_cast
          ring
  have hprod_ne : Complex.sinh ((u : ℂ) - Complex.I * (v : ℂ)) *
      Complex.sinh (-(u : ℂ) - Complex.I * (v : ℂ)) ≠ 0 := by
    rw [hprod]
    have hdenC : ((Real.cosh x - Real.cos y : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr hden_pos.ne'
    exact div_ne_zero (neg_ne_zero.mpr hdenC) two_ne_zero
  have hs1_ne : Complex.sinh ((u : ℂ) - Complex.I * (v : ℂ)) ≠ 0 := left_ne_zero_of_mul hprod_ne
  have hs2_ne : Complex.sinh (-(u : ℂ) - Complex.I * (v : ℂ)) ≠ 0 := right_ne_zero_of_mul hprod_ne
  have hnum : Complex.cosh ((u : ℂ) - Complex.I * (v : ℂ)) *
      Complex.sinh (-(u : ℂ) - Complex.I * (v : ℂ)) -
      Complex.sinh ((u : ℂ) - Complex.I * (v : ℂ)) *
        Complex.cosh (-(u : ℂ) - Complex.I * (v : ℂ)) = -((Real.sinh x : ℝ) : ℂ) := by
    have hsub :=
      Complex.sinh_sub (-(u : ℂ) - Complex.I * (v : ℂ)) ((u : ℂ) - Complex.I * (v : ℂ))
    have harg : (-(u : ℂ) - Complex.I * (v : ℂ)) - ((u : ℂ) - Complex.I * (v : ℂ)) =
        -((x : ℂ)) := by
      simp only [u, x]
      push_cast
      ring
    rw [harg, Complex.sinh_neg, ← Complex.ofReal_sinh] at hsub
    linear_combination -hsub
  have hdenC : ((Real.cosh x - Real.cos y : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hden_pos.ne'
  rw [div_sub_div _ _ hs1_ne hs2_ne, hnum, hprod]
  push_cast
  field_simp [hdenC]

/-- Unconditional `ℤ`-summability of `\sum_{n \in \mathbb{Z}} (r^2 + (w - 2 π n R)^2)^{-1}` for
`0 < r` and `0 < R`. -/
theorem summable_periodicCylinderKernel {R r : ℝ} (hr : 0 < r) (hR : 0 < R) (w : ℝ) :
    Summable (fun n : ℤ ↦ 1 / (r ^ 2 + (w - 2 * Real.pi * (n : ℝ) * R) ^ 2)) := by
  let w₁ : ℂ := ((r : ℂ) - Complex.I * (w : ℂ)) / (R : ℂ)
  let w₂ : ℂ := (-(r : ℂ) - Complex.I * (w : ℂ)) / (R : ℂ)
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have h2piI : 2 * (Real.pi : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero hpi_ne) Complex.I_ne_zero
  have hcot := Complex.summable_cot_sub_term
    (w₁ / (2 * (Real.pi : ℂ) * Complex.I)) (w₂ / (2 * (Real.pi : ℂ) * Complex.I))
  have hscaled : Summable (fun n : ℤ ↦
      ((2 * r * R / (r ^ 2 + (w - 2 * Real.pi * (n : ℝ) * R) ^ 2) : ℝ) : ℂ)) := by
    refine (hcot.mul_left (-Complex.I / (2 * (Real.pi : ℂ)))).congr fun n ↦ ?_
    rw [← cylinder_coth_term_eq hR.ne' r w n]
    have h1 : 2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) + w₁ =
        2 * (Real.pi : ℂ) * Complex.I * (w₁ / (2 * (Real.pi : ℂ) * Complex.I) + (n : ℂ)) := by
      field_simp [h2piI]; ring
    have h2 : 2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) + w₂ =
        2 * (Real.pi : ℂ) * Complex.I * (w₂ / (2 * (Real.pi : ℂ) * Complex.I) + (n : ℂ)) := by
      field_simp [h2piI]; ring
    rw [h1, h2]
    set u₁ : ℂ := w₁ / (2 * (Real.pi : ℂ) * Complex.I) + (n : ℂ)
    set u₂ : ℂ := w₂ / (2 * (Real.pi : ℂ) * Complex.I) + (n : ℂ)
    have hnum : (-Complex.I / (2 * (Real.pi : ℂ))) *
        (w₂ / (2 * (Real.pi : ℂ) * Complex.I) - w₁ / (2 * (Real.pi : ℂ) * Complex.I)) =
        (w₂ - w₁) / ((2 * (Real.pi : ℂ) * Complex.I) ^ 2) := by
      field_simp [hpi_ne, Complex.I_ne_zero]
      linear_combination -(w₂ - w₁) * Complex.I_sq
    calc
      (-Complex.I / (2 * (Real.pi : ℂ))) *
          ((w₂ / (2 * (Real.pi : ℂ) * Complex.I) - w₁ / (2 * (Real.pi : ℂ) * Complex.I)) /
            (u₁ * u₂))
        = ((-Complex.I / (2 * (Real.pi : ℂ))) *
            (w₂ / (2 * (Real.pi : ℂ) * Complex.I) - w₁ / (2 * (Real.pi : ℂ) * Complex.I))) /
            (u₁ * u₂) := by ring
      _ = ((w₂ - w₁) / ((2 * (Real.pi : ℂ) * Complex.I) ^ 2)) / (u₁ * u₂) := by rw [hnum]
      _ = (w₂ - w₁) /
            ((2 * (Real.pi : ℂ) * Complex.I * u₁) * (2 * (Real.pi : ℂ) * Complex.I * u₂)) := by
          rw [div_div]
          ring
  have hreal : Summable (fun n : ℤ ↦
      2 * r * R / (r ^ 2 + (w - 2 * Real.pi * (n : ℝ) * R) ^ 2)) := by
    simpa only [Complex.reCLM_apply, Complex.ofReal_re] using Complex.reCLM.summable hscaled
  have h2rR : 2 * r * R ≠ 0 := by positivity
  refine (hreal.mul_left (1 / (2 * r * R))).congr fun n ↦ ?_
  field_simp [h2rR]

/-- Exact closed-form evaluation `periodicCylinderKernel R r w = periodicCylinderClosedForm R r w`
for `0 < r` and `0 < R`. -/
theorem periodicCylinderKernel_eq_closedForm {R r : ℝ} (hr : 0 < r) (hR : 0 < R) (w : ℝ) :
    periodicCylinderKernel R r w = periodicCylinderClosedForm R r w := by
  let w₁ : ℂ := ((r : ℂ) - Complex.I * (w : ℂ)) / (R : ℂ)
  let w₂ : ℂ := (-(r : ℂ) - Complex.I * (w : ℂ)) / (R : ℂ)
  have hw₁_im : (w₁ / (2 * (Real.pi : ℂ) * Complex.I)).im ≠ 0 := by
    have heq : w₁ / (2 * (Real.pi : ℂ) * Complex.I) =
        ((-(w / (2 * Real.pi * R)) : ℝ) : ℂ) +
          Complex.I * ((-(r / (2 * Real.pi * R)) : ℝ) : ℂ) := by
      have hRC : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
      have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      simp only [w₁]
      push_cast
      field_simp [hRC, hpiC, Complex.I_ne_zero]
      linear_combination (r : ℂ) * Complex.I_sq
    rw [heq]
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, zero_mul, one_mul, zero_add]
    have : 0 < r / (2 * Real.pi * R) := by positivity
    linarith
  have hw₂_im : (w₂ / (2 * (Real.pi : ℂ) * Complex.I)).im ≠ 0 := by
    have heq : w₂ / (2 * (Real.pi : ℂ) * Complex.I) =
        ((-(w / (2 * Real.pi * R)) : ℝ) : ℂ) + Complex.I * ((r / (2 * Real.pi * R) : ℝ) : ℂ) := by
      have hRC : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
      have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      simp only [w₂]
      push_cast
      field_simp [hRC, hpiC, Complex.I_ne_zero]
      linear_combination -(r : ℂ) * Complex.I_sq
    rw [heq]
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, zero_mul, one_mul, zero_add]
    have : 0 < r / (2 * Real.pi * R) := by positivity
    linarith
  have hrep := Complex.coth_half_sub_coth_half_series_rep
    (im_ne_zero_mem_integerComplement hw₁_im) (im_ne_zero_mem_integerComplement hw₂_im)
  rw [cylinder_coth_closedForm_eq hr hR w] at hrep
  have hterm : ∀ n : ℤ, (w₂ - w₁) /
      ((2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) + w₁) *
        (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) + w₂)) =
      ((2 * r * R / (r ^ 2 + (w - 2 * Real.pi * (n : ℝ) * R) ^ 2) : ℝ) : ℂ) := fun n ↦
    cylinder_coth_term_eq hR.ne' r w n
  have htsum : (∑' n : ℤ, (w₂ - w₁) /
      ((2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) + w₁) *
        (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) + w₂))) =
      ((2 * r * R * periodicCylinderKernel R r w : ℝ) : ℂ) := by
    simp_rw [hterm]
    rw [← Complex.ofReal_tsum]
    congr 1
    rw [periodicCylinderKernel_def, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    ring
  rw [htsum] at hrep
  have hreal := Complex.ofReal_injective hrep
  rw [periodicCylinderClosedForm_def]
  have h2rR : 2 * r * R ≠ 0 := by positivity
  calc
    periodicCylinderKernel R r w =
        (1 / (2 * r * R)) * (2 * r * R * periodicCylinderKernel R r w) := by field_simp [h2rR]
    _ = (1 / (2 * r * R)) * (Real.sinh (r / R) / (Real.cosh (r / R) - Real.cos (w / R))) := by
        rw [hreal]
    _ = (1 / (2 * R * r)) * (Real.sinh (r / R) / (Real.cosh (r / R) - Real.cos (w / R))) := by
        ring

/-- Normalized `ℤ`-lattice Poisson sum identity for `0 < b` and `a : ℝ`:
`\sum_{n \in \mathbb{Z}} ((a - n)^2 + b^2)^{-1} =
(π / b) \sinh(2 π b) / (\cosh(2 π b) - \cos(2 π a))`. -/
theorem tsum_inv_sub_int_sq_add_sq {b : ℝ} (hb : 0 < b) (a : ℝ) :
    ∑' n : ℤ, 1 / ((a - (n : ℝ)) ^ 2 + b ^ 2) =
      (Real.pi / b) *
        (Real.sinh (2 * Real.pi * b) /
          (Real.cosh (2 * Real.pi * b) - Real.cos (2 * Real.pi * a))) := by
  let R : ℝ := 1 / (2 * Real.pi)
  have hR : 0 < R := by dsimp [R]; positivity
  have hspec := periodicCylinderKernel_eq_closedForm hb hR a
  have hlhs : periodicCylinderKernel R b a = ∑' n : ℤ, 1 / ((a - (n : ℝ)) ^ 2 + b ^ 2) := by
    simp only [periodicCylinderKernel_def]
    refine tsum_congr fun n ↦ ?_
    have h2piR : 2 * Real.pi * (n : ℝ) * R = (n : ℝ) := by
      dsimp [R]
      field_simp [Real.pi_ne_zero]
    rw [h2piR, add_comm]
  have hrhs : periodicCylinderClosedForm R b a =
      (Real.pi / b) *
        (Real.sinh (2 * Real.pi * b) /
          (Real.cosh (2 * Real.pi * b) - Real.cos (2 * Real.pi * a))) := by
    simp only [periodicCylinderClosedForm_def]
    have h1 : 1 / (2 * R * b) = Real.pi / b := by
      dsimp [R]
      field_simp [Real.pi_ne_zero, hb.ne']
    have h2 : b / R = 2 * Real.pi * b := by
      dsimp [R]
      field_simp [Real.pi_ne_zero]
    have h3 : a / R = 2 * Real.pi * a := by
      dsimp [R]
      field_simp [Real.pi_ne_zero]
    rw [h1, h2, h3]
  rw [← hlhs, ← hrhs, hspec]

/-- Strict upper bound on the exponentially screened periodic lattice sum for `0 < c`, `0 < b`,
and `a : ℝ`. -/
theorem tsum_exp_neg_mul_sqrt_div_lt_coulomb {c b : ℝ} (hc : 0 < c) (hb : 0 < b) (a : ℝ) :
    ∑' n : ℤ, Real.exp (-c * Real.sqrt ((a - (n : ℝ)) ^ 2 + b ^ 2)) /
        ((a - (n : ℝ)) ^ 2 + b ^ 2) <
      (Real.pi / b) *
        (Real.sinh (2 * Real.pi * b) /
          (Real.cosh (2 * Real.pi * b) - Real.cos (2 * Real.pi * a))) := by
  let R : ℝ := 1 / (2 * Real.pi)
  have hR : 0 < R := by dsimp [R]; positivity
  let f : ℤ → ℝ := fun n ↦
    Real.exp (-c * Real.sqrt ((a - (n : ℝ)) ^ 2 + b ^ 2)) / ((a - (n : ℝ)) ^ 2 + b ^ 2)
  let g : ℤ → ℝ := fun n ↦ 1 / ((a - (n : ℝ)) ^ 2 + b ^ 2)
  have hg_sum : Summable g := by
    refine (summable_periodicCylinderKernel hb hR a).congr fun n ↦ ?_
    dsimp [g]
    have h2piR : 2 * Real.pi * (n : ℝ) * R = (n : ℝ) := by
      dsimp [R]
      field_simp [Real.pi_ne_zero]
    rw [h2piR, add_comm]
  have hf_lt_g : ∀ n : ℤ, f n < g n := by
    intro n
    dsimp [f, g]
    have hden_pos : 0 < (a - (n : ℝ)) ^ 2 + b ^ 2 := by positivity
    have hsqrt_pos : 0 < Real.sqrt ((a - (n : ℝ)) ^ 2 + b ^ 2) := Real.sqrt_pos.mpr hden_pos
    have hexp_lt : Real.exp (-c * Real.sqrt ((a - (n : ℝ)) ^ 2 + b ^ 2)) < 1 :=
      Real.exp_lt_one_iff.mpr (by nlinarith)
    exact div_lt_div_of_pos_right hexp_lt hden_pos
  have hf_sum : Summable f :=
    Summable.of_nonneg_of_le (fun n ↦ by dsimp [f]; positivity) (fun n ↦ (hf_lt_g n).le) hg_sum
  calc
    ∑' n : ℤ, f n < ∑' n : ℤ, g n :=
      hf_sum.tsum_lt_tsum (fun n ↦ (hf_lt_g n).le) (hf_lt_g 0) hg_sum
    _ = (Real.pi / b) *
          (Real.sinh (2 * Real.pi * b) /
            (Real.cosh (2 * Real.pi * b) - Real.cos (2 * Real.pi * a))) :=
      tsum_inv_sub_int_sq_add_sq hb a

/-- Radial derivative of `ρ ↦ periodicCylinderClosedForm R ρ w` at `r` for `0 < r` and `0 < R`. -/
theorem hasDerivAt_periodicCylinderClosedForm_r {R r : ℝ} (hr : 0 < r) (hR : 0 < R) (w : ℝ) :
    HasDerivAt (fun ρ ↦ periodicCylinderClosedForm R ρ w)
      (-(1 / (2 * R * r ^ 2)) * (Real.sinh (r / R) / (Real.cosh (r / R) - Real.cos (w / R))) +
        (1 / (2 * R ^ 2 * r)) *
          ((1 - Real.cosh (r / R) * Real.cos (w / R)) /
            (Real.cosh (r / R) - Real.cos (w / R)) ^ 2)) r := by
  have hden_pos : 0 < Real.cosh (r / R) - Real.cos (w / R) := cosh_div_sub_cos_div_pos hr hR w
  have hden_ne : Real.cosh (r / R) - Real.cos (w / R) ≠ 0 := hden_pos.ne'
  have h2Rr_ne : 2 * R * r ≠ 0 := by positivity
  have h1 : HasDerivAt (fun ρ : ℝ ↦ 1 / (2 * R * ρ)) (-(2 * R) / (2 * R * r) ^ 2) r := by
    have hmul : HasDerivAt (fun ρ : ℝ ↦ 2 * R * ρ) (2 * R) r := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id r).const_mul (2 * R)
    have hinv := (hasDerivAt_inv h2Rr_ne).comp r hmul
    simpa only [Function.comp_def, one_div] using hinv.congr_deriv (by ring)
  have hdivR : HasDerivAt (fun ρ : ℝ ↦ ρ / R) (1 / R) r := by
    simpa only [id_eq, one_mul, div_eq_mul_inv] using (hasDerivAt_id r).div_const R
  have hsinh : HasDerivAt (fun ρ : ℝ ↦ Real.sinh (ρ / R)) (Real.cosh (r / R) * (1 / R)) r := by
    simpa only [Function.comp_def] using (Real.hasDerivAt_sinh (r / R)).comp r hdivR
  have hcosh : HasDerivAt (fun ρ : ℝ ↦ Real.cosh (ρ / R) - Real.cos (w / R))
      (Real.sinh (r / R) * (1 / R)) r := by
    simpa only [Function.comp_def] using
      ((Real.hasDerivAt_cosh (r / R)).comp r hdivR).sub_const (Real.cos (w / R))
  have hquot : HasDerivAt (fun ρ : ℝ ↦ Real.sinh (ρ / R) / (Real.cosh (ρ / R) - Real.cos (w / R)))
      ((Real.cosh (r / R) * (1 / R) * (Real.cosh (r / R) - Real.cos (w / R)) -
          Real.sinh (r / R) * (Real.sinh (r / R) * (1 / R))) /
        (Real.cosh (r / R) - Real.cos (w / R)) ^ 2) r :=
    hsinh.div hcosh hden_ne
  have hfn : (fun ρ : ℝ ↦
      (1 / (2 * R * ρ)) * (Real.sinh (ρ / R) / (Real.cosh (ρ / R) - Real.cos (w / R)))) =
      fun ρ ↦ periodicCylinderClosedForm R ρ w := rfl
  rw [← hfn]
  refine (h1.mul hquot).congr_deriv ?_
  have hid : Real.cosh (r / R) ^ 2 - Real.sinh (r / R) ^ 2 = 1 :=
    Real.cosh_sq_sub_sinh_sq (r / R)
  have hmul := congrArg (fun t : ℝ ↦ (r - 1) * t) hid
  field_simp [hR.ne', hr.ne', hden_ne]
  linarith

private lemma hasDerivAt_periodicCylinderKernel_r {R r : ℝ} (hr : 0 < r) (hR : 0 < R) (w : ℝ) :
    HasDerivAt (fun ρ ↦ periodicCylinderKernel R ρ w)
      (∑' n : ℤ, -(2 * r) / (r ^ 2 + (w - 2 * Real.pi * (n : ℝ) * R) ^ 2) ^ 2) r := by
  let a : ℝ := r / 2
  let b : ℝ := 2 * r
  have ha : 0 < a := by dsimp [a]; positivity
  have hr_mem : r ∈ Ioo a b := ⟨by dsimp [a]; linarith, by dsimp [b]; linarith⟩
  let f : ℤ → ℝ → ℝ := fun n ρ ↦ 1 / (ρ ^ 2 + (w - 2 * Real.pi * (n : ℝ) * R) ^ 2)
  let f' : ℤ → ℝ → ℝ := fun n ρ ↦ -(2 * ρ) / (ρ ^ 2 + (w - 2 * Real.pi * (n : ℝ) * R) ^ 2) ^ 2
  let u : ℤ → ℝ := fun n ↦
    (4 * r / a ^ 2) * (1 / (a ^ 2 + (w - 2 * Real.pi * (n : ℝ) * R) ^ 2))
  have hu_sum : Summable u :=
    (summable_periodicCylinderKernel ha hR w).mul_left (4 * r / a ^ 2)
  have hf_deriv : ∀ n : ℤ, ∀ ρ ∈ Ioo a b, HasDerivAt (f n) (f' n ρ) ρ := by
    intro n ρ hρ
    have hρ_pos : 0 < ρ := lt_trans ha hρ.1
    have hden_pos : 0 < ρ ^ 2 + (w - 2 * Real.pi * (n : ℝ) * R) ^ 2 := by positivity
    have hden_deriv : HasDerivAt (fun t : ℝ ↦ t ^ 2 + (w - 2 * Real.pi * (n : ℝ) * R) ^ 2)
        (2 * ρ) ρ := by
      simpa only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_one] using
        ((hasDerivAt_pow 2 ρ).add_const ((w - 2 * Real.pi * (n : ℝ) * R) ^ 2))
    have hinv := (hasDerivAt_inv hden_pos.ne').comp ρ hden_deriv
    simpa only [Function.comp_def, f, f', one_div] using hinv.congr_deriv (by ring)
  have hf'_bound : ∀ n : ℤ, ∀ ρ ∈ Ioo a b, ‖f' n ρ‖ ≤ u n := by
    intro n ρ hρ
    have hρ_pos : 0 < ρ := lt_trans ha hρ.1
    set c : ℝ := (w - 2 * Real.pi * (n : ℝ) * R) ^ 2
    have hc : 0 ≤ c := sq_nonneg _
    have hden_ge : a ^ 2 + c ≤ ρ ^ 2 + c := by nlinarith [hρ.1]
    have hden_a_pos : 0 < a ^ 2 + c := by positivity
    have hden_ρ_pos : 0 < ρ ^ 2 + c := by positivity
    rw [Real.norm_eq_abs, abs_div, abs_neg, abs_of_pos (by positivity : 0 < 2 * ρ),
      abs_of_pos (sq_pos_of_pos hden_ρ_pos)]
    have hsq_ge : a ^ 2 * (a ^ 2 + c) ≤ (ρ ^ 2 + c) ^ 2 := by
      calc
        a ^ 2 * (a ^ 2 + c) ≤ (a ^ 2 + c) * (a ^ 2 + c) := by nlinarith
        _ = (a ^ 2 + c) ^ 2 := by ring
        _ ≤ (ρ ^ 2 + c) ^ 2 := by nlinarith
    calc
      2 * ρ / (ρ ^ 2 + c) ^ 2 ≤ (4 * r) / (a ^ 2 * (a ^ 2 + c)) := by
        apply div_le_div₀ (by positivity) _ (by positivity) hsq_ge
        dsimp [b] at hρ
        linarith [hρ.2]
      _ = (4 * r / a ^ 2) * (1 / (a ^ 2 + c)) := by
        field_simp [ha.ne', hden_a_pos.ne']
  exact hasDerivAt_tsum_of_isPreconnected hu_sum isOpen_Ioo isPreconnected_Ioo
    hf_deriv hf'_bound hr_mem (summable_periodicCylinderKernel hr hR w) hr_mem

/-- Term-by-term differentiated cylinder lattice sum for `0 < r` and `0 < R`:
`\sum_{n \in \mathbb{Z}} 2 r (r^2 + (w - 2 π n R)^2)^{-2} = -\partial_r A(r, w)`. -/
theorem tsum_two_mul_div_periodicCylinder_sq {R r : ℝ} (hr : 0 < r) (hR : 0 < R) (w : ℝ) :
    ∑' n : ℤ, 2 * r / (r ^ 2 + (w - 2 * Real.pi * (n : ℝ) * R) ^ 2) ^ 2 =
      -(-(1 / (2 * R * r ^ 2)) * (Real.sinh (r / R) / (Real.cosh (r / R) - Real.cos (w / R))) +
        (1 / (2 * R ^ 2 * r)) *
          ((1 - Real.cosh (r / R) * Real.cos (w / R)) /
            (Real.cosh (r / R) - Real.cos (w / R)) ^ 2)) := by
  have hev : (fun ρ ↦ periodicCylinderKernel R ρ w) =ᶠ[𝓝 r]
      (fun ρ ↦ periodicCylinderClosedForm R ρ w) := by
    filter_upwards [Ioi_mem_nhds hr] with ρ hρ
    exact periodicCylinderKernel_eq_closedForm hρ hR w
  have hd1 := (hasDerivAt_periodicCylinderKernel_r hr hR w).congr_of_eventuallyEq hev.symm
  have hd2 := hasDerivAt_periodicCylinderClosedForm_r hr hR w
  have heq := hd1.unique hd2
  calc
    ∑' n : ℤ, 2 * r / (r ^ 2 + (w - 2 * Real.pi * (n : ℝ) * R) ^ 2) ^ 2
      = -(∑' n : ℤ, -(2 * r) / (r ^ 2 + (w - 2 * Real.pi * (n : ℝ) * R) ^ 2) ^ 2) := by
          rw [← tsum_neg]
          refine tsum_congr fun n ↦ ?_
          ring
    _ = _ := by rw [heq]

/-- Concrete positivity witness for `periodicCylinderKernel` at `R = 1`, `r = 1`, `w = 0`:
`periodicCylinderKernel 1 1 0 = \sinh 1 / (2 (\cosh 1 - 1)) > 0`. -/
theorem periodicCylinderKernel_unit_pos :
    periodicCylinderKernel 1 1 0 = Real.sinh 1 / (2 * (Real.cosh 1 - 1)) ∧
    0 < periodicCylinderKernel 1 1 0 := by
  have hch : 1 < Real.cosh 1 := Real.one_lt_cosh.mpr one_ne_zero
  have hden : Real.cosh 1 - 1 ≠ 0 := by linarith
  have heq : periodicCylinderKernel 1 1 0 = Real.sinh 1 / (2 * (Real.cosh 1 - 1)) := by
    rw [periodicCylinderKernel_eq_closedForm zero_lt_one zero_lt_one 0,
      periodicCylinderClosedForm_def, div_one, zero_div, Real.cos_zero]
    field_simp [hden]
  refine ⟨heq, ?_⟩
  rw [heq]
  have hsh : 0 < Real.sinh 1 := Real.sinh_pos_iff.mpr zero_lt_one
  exact div_pos hsh (by linarith)

/-! ### Section 2: Bilateral Poisson Fourier Series and Discrete `coth` Convolution -/

private lemma poisson_geometric_algebra {x y : ℝ} (hx : 0 < x) :
    let z₁ : ℂ := ((Real.exp (-x) : ℝ) : ℂ) * Complex.exp (Complex.I * (y : ℂ))
    let z₂ : ℂ := ((Real.exp (-x) : ℝ) : ℂ) * Complex.exp (-Complex.I * (y : ℂ))
    1 + z₁ * (1 - z₁)⁻¹ + z₂ * (1 - z₂)⁻¹ =
      ((Real.sinh x / (Real.cosh x - Real.cos y) : ℝ) : ℂ) := by
  intro z₁ z₂
  have hexp_lt : Real.exp (-x) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx)
  have hz₁_norm : ‖z₁‖ = Real.exp (-x) := by
    simp only [z₁, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
      Complex.norm_exp_I_mul_ofReal, mul_one]
  have hz₂_norm : ‖z₂‖ = Real.exp (-x) := by
    have harg : -Complex.I * (y : ℂ) = Complex.I * ((-y : ℝ) : ℂ) := by push_cast; ring
    simp only [z₂, harg, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _), Complex.norm_exp_I_mul_ofReal, mul_one]
  have h1z₁ : 1 - z₁ ≠ 0 := sub_ne_zero.mpr (fun h ↦ by linarith [h ▸ hz₁_norm, norm_one (α := ℂ)])
  have h1z₂ : 1 - z₂ ≠ 0 := sub_ne_zero.mpr (fun h ↦ by linarith [h ▸ hz₂_norm, norm_one (α := ℂ)])
  have hprod : z₁ * z₂ = ((Real.exp (-2 * x) : ℝ) : ℂ) := by
    simp only [z₁, z₂]
    calc
      ((Real.exp (-x) : ℝ) : ℂ) * Complex.exp (Complex.I * (y : ℂ)) *
          (((Real.exp (-x) : ℝ) : ℂ) * Complex.exp (-Complex.I * (y : ℂ)))
        = (((Real.exp (-x) * Real.exp (-x) : ℝ) : ℂ)) *
            (Complex.exp (Complex.I * (y : ℂ)) * Complex.exp (-Complex.I * (y : ℂ))) := by
            push_cast; ring
      _ = ((Real.exp (-2 * x) : ℝ) : ℂ) := by
          rw [← Real.exp_add, ← Complex.exp_add]
          have : -x + -x = -2 * x := by ring
          have : Complex.I * (y : ℂ) + -Complex.I * (y : ℂ) = 0 := by ring
          simp [*]
  have hsum : z₁ + z₂ = ((2 * Real.exp (-x) * Real.cos y : ℝ) : ℂ) := by
    simp only [z₁, z₂]
    have hcos : Complex.exp (Complex.I * (y : ℂ)) + Complex.exp (-Complex.I * (y : ℂ)) =
        2 * Complex.cos (y : ℂ) := by
      have h1 : Complex.I * (y : ℂ) = (y : ℂ) * Complex.I := mul_comm _ _
      have h2 : -Complex.I * (y : ℂ) = -((y : ℂ) * Complex.I) := by ring
      rw [h1, h2, Complex.cos]
      ring_nf
    calc
      ((Real.exp (-x) : ℝ) : ℂ) * Complex.exp (Complex.I * (y : ℂ)) +
          ((Real.exp (-x) : ℝ) : ℂ) * Complex.exp (-Complex.I * (y : ℂ))
        = ((Real.exp (-x) : ℝ) : ℂ) *
            (Complex.exp (Complex.I * (y : ℂ)) + Complex.exp (-Complex.I * (y : ℂ))) := by ring
      _ = ((2 * Real.exp (-x) * Real.cos y : ℝ) : ℂ) := by
          rw [hcos, ← Complex.ofReal_cos]
          push_cast
          ring
  have hden_pos : 0 < Real.cosh x - Real.cos y := by
    have h1 : 1 < Real.cosh x := Real.one_lt_cosh.mpr hx.ne'
    have h2 : Real.cos y ≤ 1 := Real.cos_le_one y
    linarith
  have hden_alg : 1 - (z₁ + z₂) + z₁ * z₂ =
      ((2 * Real.exp (-x) * (Real.cosh x - Real.cos y) : ℝ) : ℂ) := by
    rw [hsum, hprod, ← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_add]
    congr 1
    rw [Real.cosh_eq]
    have hexp_cancel : Real.exp (-x) * Real.exp x = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hexp_sq : Real.exp (-2 * x) = Real.exp (-x) * Real.exp (-x) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc
      1 - 2 * Real.exp (-x) * Real.cos y + Real.exp (-2 * x)
        = Real.exp (-x) * Real.exp x + Real.exp (-x) * Real.exp (-x) -
            2 * Real.exp (-x) * Real.cos y := by rw [hexp_cancel, hexp_sq]; ring
      _ = 2 * Real.exp (-x) * ((Real.exp x + Real.exp (-x)) / 2 - Real.cos y) := by ring
  have hnum_alg : 1 - z₁ * z₂ = ((2 * Real.exp (-x) * Real.sinh x : ℝ) : ℂ) := by
    rw [hprod, ← Complex.ofReal_one, ← Complex.ofReal_sub]
    congr 1
    rw [Real.sinh_eq]
    have hexp_cancel : Real.exp (-x) * Real.exp x = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hexp_sq : Real.exp (-2 * x) = Real.exp (-x) * Real.exp (-x) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc
      1 - Real.exp (-2 * x)
        = Real.exp (-x) * Real.exp x - Real.exp (-x) * Real.exp (-x) := by
            rw [hexp_cancel, hexp_sq]
      _ = 2 * Real.exp (-x) * ((Real.exp x - Real.exp (-x)) / 2) := by ring
  have h2exp_ne : ((2 * Real.exp (-x) : ℝ) : ℂ) ≠ 0 := by
    have : 0 < 2 * Real.exp (-x) := by positivity
    exact Complex.ofReal_ne_zero.mpr this.ne'
  have hcos_ne : ((Real.cosh x - Real.cos y : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hden_pos.ne'
  have h1z_prod : (1 - z₁) * (1 - z₂) =
      ((2 * Real.exp (-x) * (Real.cosh x - Real.cos y) : ℝ) : ℂ) := by
    calc
      (1 - z₁) * (1 - z₂) = 1 - (z₁ + z₂) + z₁ * z₂ := by ring
      _ = ((2 * Real.exp (-x) * (Real.cosh x - Real.cos y) : ℝ) : ℂ) := hden_alg
  calc
    1 + z₁ * (1 - z₁)⁻¹ + z₂ * (1 - z₂)⁻¹
      = (1 - z₁ * z₂) / ((1 - z₁) * (1 - z₂)) := by
          field_simp [h1z₁, h1z₂]
          ring
    _ = ((2 * Real.exp (-x) * Real.sinh x : ℝ) : ℂ) /
          ((2 * Real.exp (-x) * (Real.cosh x - Real.cos y) : ℝ) : ℂ) := by
          rw [hnum_alg, h1z_prod]
    _ = ((Real.sinh x / (Real.cosh x - Real.cos y) : ℝ) : ℂ) := by
          push_cast
          field_simp [h2exp_ne, hcos_ne]

/-- Exact bilateral Poisson Fourier expansion for `0 < x` and `y : ℝ`:
`\sum_{n \in \mathbb{Z}} e^{-|n| x} e^{i n y} = \sinh x / (\cosh x - \cos y)`. -/
theorem hasSum_exp_neg_abs_mul_cexp {x : ℝ} (hx : 0 < x) (y : ℝ) :
    HasSum (fun n : ℤ ↦
        ((Real.exp (-((|n| : ℝ) * x)) : ℝ) : ℂ) * Complex.exp (Complex.I * (n : ℂ) * (y : ℂ)))
      ((Real.sinh x / (Real.cosh x - Real.cos y) : ℝ) : ℂ) := by
  let f : ℤ → ℂ := fun n ↦
    ((Real.exp (-((|n| : ℝ) * x)) : ℝ) : ℂ) * Complex.exp (Complex.I * (n : ℂ) * (y : ℂ))
  let z₁ : ℂ := ((Real.exp (-x) : ℝ) : ℂ) * Complex.exp (Complex.I * (y : ℂ))
  let z₂ : ℂ := ((Real.exp (-x) : ℝ) : ℂ) * Complex.exp (-Complex.I * (y : ℂ))
  have hexp_lt : Real.exp (-x) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx)
  have hz₁_norm : ‖z₁‖ < 1 := by
    have hnorm : ‖z₁‖ = Real.exp (-x) := by
      simp only [z₁, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
        Complex.norm_exp_I_mul_ofReal, mul_one]
    rwa [hnorm]
  have hz₂_norm : ‖z₂‖ < 1 := by
    have harg : -Complex.I * (y : ℂ) = Complex.I * ((-y : ℝ) : ℂ) := by push_cast; ring
    have hnorm : ‖z₂‖ = Real.exp (-x) := by
      simp only [z₂, harg, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _), Complex.norm_exp_I_mul_ofReal, mul_one]
    rwa [hnorm]
  have hpos_term : ∀ n : ℕ, f (n + 1 : ℤ) = z₁ ^ (n + 1) := by
    intro n
    simp only [f, z₁, Int.cast_add, Int.cast_natCast, Int.cast_one]
    have habs : |(n : ℝ) + 1| = (n : ℝ) + 1 := abs_of_pos (by positivity)
    rw [habs, mul_pow, ← Complex.ofReal_pow, ← Real.exp_natCast_mul, ← Complex.exp_natCast_mul]
    congr 1
    · congr 2; push_cast; ring
    · congr 1; push_cast; ring
  have hneg_term : ∀ n : ℕ, f (-(n + 1 : ℤ)) = z₂ ^ (n + 1) := by
    intro n
    simp only [f, z₂, Int.cast_neg, Int.cast_add, Int.cast_natCast, Int.cast_one, abs_neg]
    have habs : |(n : ℝ) + 1| = (n : ℝ) + 1 := abs_of_pos (by positivity)
    rw [habs, mul_pow, ← Complex.ofReal_pow, ← Real.exp_natCast_mul, ← Complex.exp_natCast_mul]
    congr 1
    · congr 2; push_cast; ring
    · congr 1; push_cast; ring
  have hs_pos : HasSum (fun n : ℕ ↦ f (n + 1 : ℤ)) (z₁ * (1 - z₁)⁻¹) := by
    simp_rw [hpos_term, pow_succ']
    exact (hasSum_geometric_of_norm_lt_one hz₁_norm).mul_left z₁
  have hs_neg : HasSum (fun n : ℕ ↦ f (-(n + 1 : ℤ))) (z₂ * (1 - z₂)⁻¹) := by
    simp_rw [hneg_term, pow_succ']
    exact (hasSum_geometric_of_norm_lt_one hz₂_norm).mul_left z₂
  have hnat_sum : Summable (fun n : ℕ ↦ f n) := by
    rw [← summable_nat_add_iff 1]
    simpa [Nat.cast_add, Nat.cast_one] using hs_pos.summable
  have hf_sum : Summable f := Summable.of_nat_of_neg_add_one hnat_sum (by
    simpa [neg_add, sub_eq_add_neg] using hs_neg.summable)
  have hf0 : f 0 = 1 := by simp [f]
  have htot : ∑' n : ℤ, f n = ((Real.sinh x / (Real.cosh x - Real.cos y) : ℝ) : ℂ) := by
    rw [tsum_of_nat_of_neg_add_one hnat_sum hs_neg.summable, hnat_sum.tsum_eq_zero_add]
    simp only [Nat.cast_zero, hf0, Nat.cast_add, Nat.cast_one, hs_pos.tsum_eq, hs_neg.tsum_eq]
    exact poisson_geometric_algebra hx
  rw [← htot]
  exact hf_sum.hasSum

private lemma one_add_exp_neg_two_div_sub_eq_coth {x : ℝ} (hx : 0 < x) :
    (1 + Real.exp (-x) ^ 2) / (1 - Real.exp (-x) ^ 2) = Real.coth x := by
  have hp_lt : Real.exp (-x) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx)
  have hp_nn : 0 ≤ Real.exp (-x) := Real.exp_nonneg _
  have hden1 : 1 - Real.exp (-x) ^ 2 ≠ 0 := by nlinarith
  have hsh : Real.sinh x ≠ 0 := Real.sinh_ne_zero.mpr hx.ne'
  have hprod : Real.exp (-x) * Real.exp x = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rw [Real.coth_eq_cosh_div_sinh, div_eq_div_iff hden1 hsh, Real.cosh_eq, Real.sinh_eq]
  linear_combination Real.exp (-x) * hprod

private lemma summable_exp_neg_mul_abs {γ : ℝ} (hγ : 0 < γ) :
    Summable (fun n : ℤ ↦ Real.exp (-γ * (|n| : ℝ))) := by
  let p : ℝ := Real.exp (-γ)
  have hp_nonneg : 0 ≤ p := Real.exp_nonneg _
  have hp_lt : p < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hγ)
  have hgeom : Summable (fun n : ℕ ↦ p ^ n) := summable_geometric_of_lt_one hp_nonneg hp_lt
  have hnat : Summable (fun n : ℕ ↦ Real.exp (-γ * ((n : ℤ) : ℝ))) := by
    refine hgeom.congr fun n ↦ ?_
    simp only [Int.cast_natCast, p, ← Real.exp_natCast_mul]
    congr 1
    ring
  refine Summable.of_nat_of_neg ?_ ?_
  · refine hnat.congr fun n ↦ ?_
    simp only [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ (n : ℝ))]
  · refine hnat.congr fun n ↦ ?_
    simp only [Int.cast_neg, Int.cast_natCast, abs_neg,
      abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ (n : ℝ))]

private lemma natAbs_cast_real (m : ℤ) : (m.natAbs : ℝ) = |(m : ℝ)| := by
  rcases le_total 0 m with hm | hm
  · lift m to ℕ using hm
    simp only [Int.natAbs_natCast, Int.cast_natCast,
      abs_of_nonneg (Nat.cast_nonneg m : (0 : ℝ) ≤ (m : ℝ))]
  · lift -m to ℕ using (by linarith) with a ha
    have hm_eq : m = -(a : ℤ) := by omega
    rw [hm_eq, Int.natAbs_neg, Int.natAbs_natCast, Int.cast_neg, Int.cast_natCast, abs_neg,
      abs_of_nonneg (Nat.cast_nonneg a : (0 : ℝ) ≤ (a : ℝ))]

/-- Discrete bilateral exponential convolution identity for `0 < x` and `n : ℤ`:
`\sum_{k \in \mathbb{Z}} e^{-(|k| + |n - k|) x} = (|n| + \coth x) e^{-|n| x}`. -/
theorem tsum_exp_neg_abs_add_abs_sub_eq_add_coth {x : ℝ} (hx : 0 < x) (n : ℤ) :
    ∑' k : ℤ, Real.exp (-((|k| : ℝ) + (|n - k| : ℝ)) * x) =
      ((|n| : ℝ) + Real.coth x) * Real.exp (-((|n| : ℝ) * x)) := by
  wlog hn : 0 ≤ n generalizing n
  · have hneg := this (-n) (by linarith)
    have hrhs : ((|((-n : ℤ) : ℝ)| : ℝ) + Real.coth x) *
          Real.exp (-((|((-n : ℤ) : ℝ)| : ℝ) * x)) =
        ((|n| : ℝ) + Real.coth x) * Real.exp (-((|n| : ℝ) * x)) := by
      simp only [Int.cast_neg, abs_neg]
    have hlhs : (∑' k : ℤ, Real.exp (-((|k| : ℝ) + (|((-n : ℤ) : ℝ) - k| : ℝ)) * x)) =
        ∑' k : ℤ, Real.exp (-((|k| : ℝ) + (|n - k| : ℝ)) * x) := by
      refine (tsum_congr fun k ↦ ?_).trans
        ((Equiv.neg ℤ).tsum_eq (fun k : ℤ ↦ Real.exp (-((|k| : ℝ) + (|n - k| : ℝ)) * x)))
      simp only [Equiv.neg_apply, Int.cast_neg, abs_neg]
      congr 2
      have habs : |-(n : ℝ) - (k : ℝ)| = |(n : ℝ) - -(k : ℝ)| := by
        rw [show -(n : ℝ) - (k : ℝ) = -((n : ℝ) - -(k : ℝ)) by ring, abs_neg]
      linarith
    rw [hlhs, hrhs] at hneg
    exact hneg
  lift n to ℕ using hn
  let p : ℝ := Real.exp (-x)
  have hp_nonneg : 0 ≤ p := Real.exp_nonneg _
  have hp_lt : p < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx)
  have hp2_nonneg : 0 ≤ p ^ 2 := sq_nonneg p
  have hp2_lt : p ^ 2 < 1 := by nlinarith
  have h1p2_ne : 1 - p ^ 2 ≠ 0 := by linarith
  let f : ℤ → ℝ := fun k ↦ Real.exp (-((|k| : ℝ) + (|(n : ℤ) - k| : ℝ)) * x)
  have hf_pow : ∀ k : ℤ, f k = p ^ (k.natAbs + ((n : ℤ) - k).natAbs) := by
    intro k
    dsimp only [f, p]
    rw [← Real.exp_natCast_mul, Nat.cast_add, natAbs_cast_real, natAbs_cast_real, Int.cast_sub]
    congr 1
    ring
  have hneg_term : ∀ j : ℕ, f (-((j : ℤ) + 1)) = (p ^ n * p ^ 2) * (p ^ 2) ^ j := by
    intro j
    rw [hf_pow]
    have h1 : (-((j : ℤ) + 1)).natAbs = j + 1 := by
      rw [show -((j : ℤ) + 1) = -((j + 1 : ℕ) : ℤ) by push_cast; ring, Int.natAbs_neg,
        Int.natAbs_natCast]
    have h2 : ((n : ℤ) - -((j : ℤ) + 1)).natAbs = n + j + 1 := by
      rw [show (n : ℤ) - -((j : ℤ) + 1) = ((n + j + 1 : ℕ) : ℤ) by push_cast; ring,
        Int.natAbs_natCast]
    rw [h1, h2, show j + 1 + (n + j + 1) = n + 2 + 2 * j by omega, pow_add, pow_add, pow_mul]
  have hmid_term : ∀ j ∈ Finset.range (n + 1), f (j : ℤ) = p ^ n := by
    intro j hj
    rw [Finset.mem_range, Nat.lt_succ_iff] at hj
    rw [hf_pow, Int.natAbs_natCast, show (n : ℤ) - (j : ℤ) = ((n - j : ℕ) : ℤ) from
      (Int.ofNat_sub hj).symm, Int.natAbs_natCast, show j + (n - j) = n by omega]
  have htail_term : ∀ j : ℕ, f ((j + (n + 1) : ℕ) : ℤ) = (p ^ n * p ^ 2) * (p ^ 2) ^ j := by
    intro j
    rw [hf_pow, Int.natAbs_natCast]
    have h2 : ((n : ℤ) - ((j + (n + 1) : ℕ) : ℤ)).natAbs = j + 1 := by
      rw [show (n : ℤ) - ((j + (n + 1) : ℕ) : ℤ) = -((j + 1 : ℕ) : ℤ) by push_cast; ring,
        Int.natAbs_neg, Int.natAbs_natCast]
    rw [h2, show j + (n + 1) + (j + 1) = n + 2 + 2 * j by omega, pow_add, pow_add, pow_mul]
  have hgeom2 : Summable (fun j : ℕ ↦ (p ^ n * p ^ 2) * (p ^ 2) ^ j) :=
    (summable_geometric_of_lt_one hp2_nonneg hp2_lt).mul_left (p ^ n * p ^ 2)
  have hgeom2_tsum : (∑' j : ℕ, (p ^ n * p ^ 2) * (p ^ 2) ^ j) = p ^ n * p ^ 2 / (1 - p ^ 2) := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one hp2_nonneg hp2_lt]; ring
  have hs_neg : Summable (fun j : ℕ ↦ f (-((j : ℤ) + 1))) := by simp_rw [hneg_term]; exact hgeom2
  have hs_tail : Summable (fun j : ℕ ↦ f ((j + (n + 1) : ℕ) : ℤ)) := by
    simp_rw [htail_term]; exact hgeom2
  have hs_nat : Summable (fun j : ℕ ↦ f (j : ℤ)) := (summable_nat_add_iff (n + 1)).mp hs_tail
  have hsplit := tsum_of_nat_of_neg_add_one hs_nat hs_neg
  rw [← hs_nat.sum_add_tsum_nat_add (n + 1)] at hsplit
  have hmid_sum : ∑ j ∈ Finset.range (n + 1), f (j : ℤ) = ((n : ℝ) + 1) * p ^ n := by
    rw [Finset.sum_congr rfl hmid_term, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast; ring
  have hneg_sum : (∑' j : ℕ, f (-((j : ℤ) + 1))) = p ^ n * p ^ 2 / (1 - p ^ 2) := by
    simp_rw [hneg_term]; exact hgeom2_tsum
  have htail_sum : (∑' j : ℕ, f ((j + (n + 1) : ℕ) : ℤ)) = p ^ n * p ^ 2 / (1 - p ^ 2) := by
    simp_rw [htail_term]; exact hgeom2_tsum
  change ∑' k : ℤ, f k = _
  rw [hsplit, hmid_sum, htail_sum, hneg_sum]
  have habs_n : (|((n : ℤ) : ℝ)| : ℝ) = (n : ℝ) := by
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ (n : ℝ))]
  have hexp_n : Real.exp (-((n : ℝ) * x)) = p ^ n := by
    dsimp only [p]
    rw [← Real.exp_natCast_mul]
    congr 1
    ring
  have hcoth_p : Real.coth x = (1 + p ^ 2) / (1 - p ^ 2) :=
    (one_add_exp_neg_two_div_sub_eq_coth hx).symm
  rw [habs_n, hexp_n, hcoth_p]
  field_simp [h1p2_ne]
  ring

/-- Exact `ℤ`-Fourier series expansion of `(periodicCylinderClosedForm R r w)^2` for `0 < r` and
`0 < R`: `A(r, w)^2 = (2 R r)^{-2} \sum_{n \in \mathbb{Z}} (|n| + \coth(r / R))`
`e^{-|n| r / R} e^{i n w / R}`. -/
theorem periodicCylinderClosedForm_sq_eq_fourier {R r : ℝ} (hr : 0 < r) (hR : 0 < R) (w : ℝ) :
    ((periodicCylinderClosedForm R r w ^ 2 : ℝ) : ℂ) =
      ∑' n : ℤ,
        ((1 / (2 * R * r) ^ 2) * ((|n| : ℝ) + Real.coth (r / R)) *
            Real.exp (-((|n| : ℝ) * r / R)) : ℂ) *
          Complex.exp (Complex.I * (n : ℂ) * (w : ℂ) / (R : ℂ)) := by
  have hx : 0 < r / R := div_pos hr hR
  let a : ℤ → ℂ := fun n ↦
    ((Real.exp (-((|n| : ℝ) * (r / R))) : ℝ) : ℂ) *
      Complex.exp (Complex.I * (n : ℂ) * ((w / R : ℝ) : ℂ))
  have ha_hasSum := hasSum_exp_neg_abs_mul_cexp hx (w / R)
  have ha_norm_sum : Summable (fun n : ℤ ↦ ‖a n‖) := by
    refine (summable_exp_neg_mul_abs hx).congr fun n ↦ ?_
    have hphase : ‖Complex.exp (Complex.I * (n : ℂ) * ((w / R : ℝ) : ℂ))‖ = 1 := by
      have harg : Complex.I * (n : ℂ) * ((w / R : ℝ) : ℂ) =
          Complex.I * (((n : ℝ) * (w / R) : ℝ) : ℂ) := by push_cast; ring
      rw [harg, Complex.norm_exp_I_mul_ofReal]
    simp only [a, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
      hphase, mul_one]
    congr 1
    ring
  have hprod_sum : Summable (fun p : ℤ × ℤ ↦ a p.1 * a p.2) :=
    Summable.mul_of_nonneg ha_norm_sum ha_norm_sum (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
      |>.of_norm_bounded (fun p ↦ by rw [norm_mul])
  have hsq : ((Real.sinh (r / R) / (Real.cosh (r / R) - Real.cos (w / R)) : ℝ) : ℂ) ^ 2 =
      ∑' p : ℤ × ℤ, a p.1 * a p.2 := by
    rw [sq, ← ha_hasSum.tsum_eq, tsum_mul_tsum_of_summable_norm ha_norm_sum ha_norm_sum]
  let e : ℤ × ℤ ≃ ℤ × ℤ :=
    { toFun := fun p ↦ (p.1 + p.2, p.1)
      invFun := fun q ↦ (q.2, q.1 - q.2)
      left_inv := fun ⟨k, m⟩ ↦ by ext <;> simp
      right_inv := fun ⟨n, k⟩ ↦ by ext <;> simp }
  have hreidx : (∑' p : ℤ × ℤ, a p.1 * a p.2) = ∑' q : ℤ × ℤ, a q.2 * a (q.1 - q.2) :=
    (tsum_congr fun p ↦ by simp [e]).trans (e.tsum_eq (fun q : ℤ × ℤ ↦ a q.2 * a (q.1 - q.2)))
  have hprod_sum' : Summable (fun q : ℤ × ℤ ↦ a q.2 * a (q.1 - q.2)) :=
    (e.summable_iff).mp (hprod_sum.congr fun p ↦ by simp [e])
  have hterm_eq : ∀ n k : ℤ, a k * a (n - k) =
      ((Real.exp (-((|k| : ℝ) + (|n - k| : ℝ)) * (r / R)) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (n : ℂ) * (w : ℂ) / (R : ℂ)) := by
    intro n k
    simp only [a, Int.cast_sub]
    calc
      ((Real.exp (-((|k| : ℝ) * (r / R))) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (k : ℂ) * ((w / R : ℝ) : ℂ)) *
          (((Real.exp (-((|(n : ℝ) - (k : ℝ)| : ℝ) * (r / R))) : ℝ) : ℂ) *
            Complex.exp (Complex.I * ((n : ℂ) - (k : ℂ)) * ((w / R : ℝ) : ℂ)))
        = (((Real.exp (-((|k| : ℝ) * (r / R))) *
              Real.exp (-((|(n : ℝ) - (k : ℝ)| : ℝ) * (r / R))) : ℝ) : ℂ)) *
            (Complex.exp (Complex.I * (k : ℂ) * ((w / R : ℝ) : ℂ)) *
              Complex.exp (Complex.I * ((n : ℂ) - (k : ℂ)) * ((w / R : ℝ) : ℂ))) := by
            push_cast; ring
      _ = ((Real.exp (-((|k| : ℝ) + (|(n : ℝ) - (k : ℝ)| : ℝ)) * (r / R)) : ℝ) : ℂ) *
            Complex.exp (Complex.I * (n : ℂ) * (w : ℂ) / (R : ℂ)) := by
          rw [← Real.exp_add, ← Complex.exp_add]
          congr 1
          · congr 2; ring
          · congr 1; push_cast; ring
  have hinner : ∀ n : ℤ, (∑' k : ℤ, a k * a (n - k)) =
      ((((|n| : ℝ) + Real.coth (r / R)) * Real.exp (-((|n| : ℝ) * r / R)) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (n : ℂ) * (w : ℂ) / (R : ℂ)) := by
    intro n
    simp_rw [hterm_eq]
    have hpull : (∑' k : ℤ,
        ((Real.exp (-((|k| : ℝ) + (|n - k| : ℝ)) * (r / R)) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (n : ℂ) * (w : ℂ) / (R : ℂ))) =
        (∑' k : ℤ, ((Real.exp (-((|k| : ℝ) + (|n - k| : ℝ)) * (r / R)) : ℝ) : ℂ)) *
          Complex.exp (Complex.I * (n : ℂ) * (w : ℂ) / (R : ℂ)) :=
      tsum_mul_right
    rw [hpull, ← Complex.ofReal_tsum, tsum_exp_neg_abs_add_abs_sub_eq_add_coth hx n]
    have hexp_eq : -((|n| : ℝ) * (r / R)) = -((|n| : ℝ) * r / R) := by ring
    rw [hexp_eq]
  calc
    ((periodicCylinderClosedForm R r w ^ 2 : ℝ) : ℂ)
      = ((1 / (2 * R * r) ^ 2 : ℝ) : ℂ) *
          ((Real.sinh (r / R) / (Real.cosh (r / R) - Real.cos (w / R)) : ℝ) : ℂ) ^ 2 := by
        simp only [periodicCylinderClosedForm_def]
        push_cast
        ring
    _ = ((1 / (2 * R * r) ^ 2 : ℝ) : ℂ) * ∑' n : ℤ, ∑' k : ℤ, a k * a (n - k) := by
        rw [hsq, hreidx, hprod_sum'.tsum_prod]
    _ = ∑' n : ℤ,
          ((1 / (2 * R * r) ^ 2) * ((|n| : ℝ) + Real.coth (r / R)) *
              Real.exp (-((|n| : ℝ) * r / R)) : ℂ) *
            Complex.exp (Complex.I * (n : ℂ) * (w : ℂ) / (R : ℂ)) := by
        rw [← tsum_mul_left]
        refine tsum_congr fun n ↦ ?_
        rw [hinner n, ← mul_assoc, ← Complex.ofReal_mul]
        congr 2
        push_cast
        ring

/-! ### Section 3: Laurent-Taylor Asymptotics of `Real.coth` and `1 / Real.sinh ^ 2` -/

private lemma nonneg_le_sinh {u : ℝ} (hu : 0 ≤ u) : u ≤ Real.sinh u := by
  have hm : Monotone (fun t : ℝ ↦ Real.sinh t - t) := by
    refine monotone_of_deriv_nonneg (fun t ↦ by fun_prop) fun t ↦ ?_
    have hd : HasDerivAt (fun s : ℝ ↦ Real.sinh s - s) (Real.cosh t - 1) t :=
      (Real.hasDerivAt_sinh t).sub (hasDerivAt_id t)
    rw [hd.deriv]
    linarith [Real.one_le_cosh t]
  have h0 := hm hu
  simp only [Real.sinh_zero, sub_self, sub_nonneg] at h0
  exact h0

private lemma abs_le_abs_sinh (u : ℝ) : |u| ≤ |Real.sinh u| := by
  rcases le_total 0 u with hu | hu
  · rw [abs_of_nonneg hu, abs_of_nonneg (Real.sinh_nonneg_iff.mpr hu)]
    exact nonneg_le_sinh hu
  · have hneg : 0 ≤ -u := by linarith
    rw [abs_of_nonpos hu, abs_of_nonpos (Real.sinh_nonpos_iff.mpr hu), ← Real.sinh_neg]
    exact nonneg_le_sinh hneg

private lemma abs_le_mul_abs_pow_succ {f f' : ℝ → ℝ} {C : ℝ} {k : ℕ} (hC : 0 ≤ C)
    (hf0 : f 0 = 0) (hf : ∀ t : ℝ, HasDerivAt f (f' t) t)
    (hb : ∀ t ∈ Metric.closedBall (0 : ℝ) 1, |f' t| ≤ C * |t| ^ k) :
    ∀ t ∈ Metric.closedBall (0 : ℝ) 1, |f t| ≤ C * |t| ^ (k + 1) := by
  intro t ht
  have ht_le : |t| ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using ht
  have hseg : ∀ s ∈ segment ℝ (0 : ℝ) t, ‖deriv f s‖ ≤ C * |t| ^ k := by
    intro s hs
    rw [(hf s).deriv, Real.norm_eq_abs]
    have hs_abs : |s| ≤ |t| := by
      rw [segment_eq_image] at hs
      rcases hs with ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
      simp only [smul_eq_mul, mul_zero, zero_add, abs_mul, abs_of_nonneg hθ0]
      exact mul_le_of_le_one_left (abs_nonneg t) hθ1
    have hs_ball : s ∈ Metric.closedBall (0 : ℝ) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
      exact le_trans hs_abs ht_le
    exact le_trans (hb s hs_ball)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg s) hs_abs k) hC)
  have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ)
    (fun s _ ↦ (hf s).differentiableAt) hseg (convex_segment (0 : ℝ) t)
    (left_mem_segment ℝ (0 : ℝ) t) (right_mem_segment ℝ (0 : ℝ) t)
  rw [hf0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hmv
  calc
    |f t| ≤ C * |t| ^ k * |t| := hmv
    _ = C * |t| ^ (k + 1) := by rw [pow_succ]; ring

private lemma exp_le_three_of_le_one {x : ℝ} (hx : x ≤ 1) : Real.exp x ≤ 3 :=
  le_trans (Real.exp_le_exp.mpr hx) (le_trans Real.exp_one_lt_d9.le (by norm_num))

private lemma abs_cosh_le_three {t : ℝ} (ht : |t| ≤ 1) : |Real.cosh t| ≤ 3 := by
  rw [abs_of_pos (Real.cosh_pos t), Real.cosh_eq]
  linarith [exp_le_three_of_le_one ((le_abs_self t).trans ht),
    exp_le_three_of_le_one ((neg_le_abs t).trans ht)]

private lemma abs_sinh_le_three {t : ℝ} (ht : |t| ≤ 1) : |Real.sinh t| ≤ 3 := by
  rw [Real.sinh_eq, abs_div]
  have habs : |Real.exp t - Real.exp (-t)| ≤ |Real.exp t| + |Real.exp (-t)| := abs_sub _ _
  rw [abs_of_pos (Real.exp_pos t), abs_of_pos (Real.exp_pos (-t))] at habs
  linarith [exp_le_three_of_le_one ((le_abs_self t).trans ht),
    exp_le_three_of_le_one ((neg_le_abs t).trans ht)]

private lemma abs_cosh_two_le_nine {t : ℝ} (ht : |t| ≤ 1) : |Real.cosh (2 * t)| ≤ 9 := by
  rw [abs_of_pos (Real.cosh_pos (2 * t)), Real.cosh_eq]
  have he1 := exp_le_three_of_le_one ((le_abs_self t).trans ht)
  have he2 := exp_le_three_of_le_one ((neg_le_abs t).trans ht)
  have h2t : Real.exp (2 * t) = Real.exp t * Real.exp t := by
    rw [← Real.exp_add]; congr 1; ring
  have hm2t : Real.exp (-(2 * t)) = Real.exp (-t) * Real.exp (-t) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [h2t, hm2t]
  nlinarith [Real.exp_pos t, Real.exp_pos (-t)]

private lemma abs_sinh_two_le_eighteen {t : ℝ} (ht : |t| ≤ 1) : |Real.sinh (2 * t)| ≤ 18 := by
  rw [Real.sinh_two_mul, abs_mul, abs_mul, abs_of_pos two_pos]
  have hch := abs_cosh_le_three ht
  have hsh := abs_sinh_le_three ht
  nlinarith [abs_nonneg (Real.cosh t), abs_nonneg (Real.sinh t)]

/-- Laurent-Taylor asymptotic `\coth u - 1 / u - u / 3 = O(u^3)` as `u → 0` through `u ≠ 0`. -/
theorem isBigO_coth_sub_inv_sub_div_three :
    (fun u : ℝ ↦ Real.coth u - 1 / u - u / 3) =O[𝓝[≠] 0] (fun u : ℝ ↦ u ^ 3) := by
  let g0 : ℝ → ℝ := fun t ↦ t * Real.cosh t - (1 + t ^ 2 / 3) * Real.sinh t
  let g1 : ℝ → ℝ := fun t ↦ -(t ^ 2 / 3) * Real.cosh t + (t / 3) * Real.sinh t
  let g2 : ℝ → ℝ := fun t ↦ -(t / 3) * Real.cosh t + (1 / 3 - t ^ 2 / 3) * Real.sinh t
  let g3 : ℝ → ℝ := fun t ↦ -(t ^ 2 / 3) * Real.cosh t - t * Real.sinh t
  let g4 : ℝ → ℝ := fun t ↦ -(5 * t / 3) * Real.cosh t - (1 + t ^ 2 / 3) * Real.sinh t
  let g5 : ℝ → ℝ := fun t ↦ -(8 / 3 + t ^ 2 / 3) * Real.cosh t - (7 * t / 3) * Real.sinh t
  have hg0 : ∀ t : ℝ, HasDerivAt g0 (g1 t) t := fun t ↦ by
    have h1 := (hasDerivAt_id t).mul (Real.hasDerivAt_cosh t)
    have h2 : HasDerivAt (fun s : ℝ ↦ (1 + s ^ 2 / 3) * Real.sinh s)
        ((2 * t / 3) * Real.sinh t + (1 + t ^ 2 / 3) * Real.cosh t) t := by
      have hp : HasDerivAt (fun s : ℝ ↦ 1 + s ^ 2 / 3) (2 * t / 3) t := by
        simpa using ((hasDerivAt_pow 2 t).div_const 3).const_add 1
      exact hp.mul (Real.hasDerivAt_sinh t)
    refine (h1.sub h2).congr_deriv (by dsimp [g1]; ring)
  have hg1 : ∀ t : ℝ, HasDerivAt g1 (g2 t) t := fun t ↦ by
    have hp1 : HasDerivAt (fun s : ℝ ↦ -(s ^ 2 / 3)) (-(2 * t / 3)) t :=
      (((hasDerivAt_pow 2 t).div_const 3).neg).congr_deriv (by ring)
    have hp2 : HasDerivAt (fun s : ℝ ↦ s / 3) (1 / 3) t := by
      simpa only [id_eq, one_mul, div_eq_mul_inv] using (hasDerivAt_id t).div_const 3
    refine ((hp1.mul (Real.hasDerivAt_cosh t)).add
      (hp2.mul (Real.hasDerivAt_sinh t))).congr_deriv (by dsimp [g2]; ring)
  have hg2 : ∀ t : ℝ, HasDerivAt g2 (g3 t) t := fun t ↦ by
    have hp1 : HasDerivAt (fun s : ℝ ↦ -(s / 3)) (-(1 / 3)) t :=
      (((hasDerivAt_id t).div_const 3).neg).congr_deriv (by ring)
    have hp2 : HasDerivAt (fun s : ℝ ↦ 1 / 3 - s ^ 2 / 3) (-(2 * t / 3)) t :=
      (((hasDerivAt_pow 2 t).div_const 3).const_sub (1 / 3)).congr_deriv (by ring)
    refine ((hp1.mul (Real.hasDerivAt_cosh t)).add
      (hp2.mul (Real.hasDerivAt_sinh t))).congr_deriv (by dsimp [g3]; ring)
  have hg3 : ∀ t : ℝ, HasDerivAt g3 (g4 t) t := fun t ↦ by
    have hp1 : HasDerivAt (fun s : ℝ ↦ -(s ^ 2 / 3)) (-(2 * t / 3)) t :=
      (((hasDerivAt_pow 2 t).div_const 3).neg).congr_deriv (by ring)
    refine ((hp1.mul (Real.hasDerivAt_cosh t)).sub
      ((hasDerivAt_id t).mul (Real.hasDerivAt_sinh t))).congr_deriv (by dsimp [g4]; ring)
  have hg4 : ∀ t : ℝ, HasDerivAt g4 (g5 t) t := fun t ↦ by
    have hp1 : HasDerivAt (fun s : ℝ ↦ -(5 * s / 3)) (-(5 / 3)) t :=
      ((((hasDerivAt_id t).const_mul 5).div_const 3).neg).congr_deriv (by ring)
    have hp2 : HasDerivAt (fun s : ℝ ↦ 1 + s ^ 2 / 3) (2 * t / 3) t :=
      (((hasDerivAt_pow 2 t).div_const 3).const_add 1).congr_deriv (by ring)
    refine ((hp1.mul (Real.hasDerivAt_cosh t)).sub
      (hp2.mul (Real.hasDerivAt_sinh t))).congr_deriv (by dsimp [g5]; ring)
  have hb5 : ∀ t ∈ Metric.closedBall (0 : ℝ) 1, |g5 t| ≤ 16 * |t| ^ 0 := by
    intro t ht
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at ht
    have hch := abs_cosh_le_three ht
    have hsh := abs_sinh_le_three ht
    have ht2 : |t| ^ 2 ≤ 1 := by nlinarith [abs_nonneg t]
    dsimp [g5]
    calc
      |-(8 / 3 + t ^ 2 / 3) * Real.cosh t - 7 * t / 3 * Real.sinh t|
        ≤ |-(8 / 3 + t ^ 2 / 3) * Real.cosh t| + |7 * t / 3 * Real.sinh t| := abs_sub _ _
      _ = (8 / 3 + |t| ^ 2 / 3) * |Real.cosh t| + (7 / 3) * |t| * |Real.sinh t| := by
          have h73 : 7 * t / 3 = (7 / 3) * t := by ring
          rw [abs_mul, abs_neg, abs_of_pos (by positivity : 0 < 8 / 3 + t ^ 2 / 3),
            ← sq_abs t, h73, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 7 / 3)]
      _ ≤ (8 / 3 + 1 / 3) * 3 + (7 / 3) * 1 * 3 := by gcongr
      _ = 16 * |t| ^ 0 := by norm_num
  have hb4 := abs_le_mul_abs_pow_succ (by norm_num) (by simp [g4]) hg4 hb5
  have hb3 := abs_le_mul_abs_pow_succ (by norm_num) (by simp [g3]) hg3 hb4
  have hb2 := abs_le_mul_abs_pow_succ (by norm_num) (by simp [g2]) hg2 hb3
  have hb1 := abs_le_mul_abs_pow_succ (by norm_num) (by simp [g1]) hg1 hb2
  have hb0 := abs_le_mul_abs_pow_succ (by norm_num) (by simp [g0]) hg0 hb1
  rw [Asymptotics.isBigO_iff]
  refine ⟨16, ?_⟩
  filter_upwards [nhdsWithin_le_nhds (Metric.closedBall_mem_nhds (0 : ℝ) zero_lt_one),
    self_mem_nhdsWithin] with u hu_ball hu_ne
  rw [Set.mem_compl_singleton_iff] at hu_ne
  have hsh_ne : Real.sinh u ≠ 0 := Real.sinh_ne_zero.mpr hu_ne
  have hquot : Real.coth u - 1 / u - u / 3 = g0 u / (u * Real.sinh u) := by
    rw [Real.coth_eq_cosh_div_sinh]; dsimp [g0]; field_simp [hu_ne, hsh_ne]; ring
  rw [Real.norm_eq_abs, Real.norm_eq_abs, hquot, abs_div, abs_mul]
  have hden_ge : |u| ^ 2 ≤ |u| * |Real.sinh u| := by
    rw [sq]; exact mul_le_mul_of_nonneg_left (abs_le_abs_sinh u) (abs_nonneg u)
  have hden_pos : 0 < |u| ^ 2 := sq_pos_of_pos (abs_pos.mpr hu_ne)
  calc
    |g0 u| / (|u| * |Real.sinh u|) ≤ |g0 u| / |u| ^ 2 :=
      div_le_div_of_nonneg_left (abs_nonneg _) hden_pos hden_ge
    _ ≤ (16 * |u| ^ 5) / |u| ^ 2 :=
      div_le_div_of_nonneg_right (hb0 u hu_ball) hden_pos.le
    _ = 16 * |u ^ 3| := by
      rw [abs_pow]
      have hu_abs_ne : |u| ≠ 0 := abs_ne_zero.mpr hu_ne
      field_simp [hu_abs_ne]

/-- Laurent-Taylor asymptotic `1 / \sinh^2 u - 1 / u^2 + 1 / 3 = O(u^2)` as `u → 0` through
`u ≠ 0`. -/
theorem isBigO_inv_sinh_sq_sub_inv_sq_add_inv_three :
    (fun u : ℝ ↦ 1 / Real.sinh u ^ 2 - 1 / u ^ 2 + 1 / 3) =O[𝓝[≠] 0] (fun u : ℝ ↦ u ^ 2) := by
  let f0 : ℝ → ℝ := fun t ↦ 3 + 5 * t ^ 2 + (t ^ 2 - 3) * Real.cosh (2 * t)
  let f1 : ℝ → ℝ :=
    fun t ↦ 10 * t + 2 * t * Real.cosh (2 * t) + (2 * t ^ 2 - 6) * Real.sinh (2 * t)
  let f2 : ℝ → ℝ :=
    fun t ↦ 10 + (4 * t ^ 2 - 10) * Real.cosh (2 * t) + 8 * t * Real.sinh (2 * t)
  let f3 : ℝ → ℝ := fun t ↦ 24 * t * Real.cosh (2 * t) + (8 * t ^ 2 - 12) * Real.sinh (2 * t)
  let f4 : ℝ → ℝ := fun t ↦ (16 * t ^ 2) * Real.cosh (2 * t) + 64 * t * Real.sinh (2 * t)
  let f5 : ℝ → ℝ := fun t ↦ 160 * t * Real.cosh (2 * t) + (32 * t ^ 2 + 64) * Real.sinh (2 * t)
  let f6 : ℝ → ℝ := fun t ↦ (64 * t ^ 2 + 288) * Real.cosh (2 * t) + 384 * t * Real.sinh (2 * t)
  have h2t : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ 2 * s) 2 t := fun t ↦ by
    simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
  have hch2 : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ Real.cosh (2 * s)) (2 * Real.sinh (2 * t)) t :=
    fun t ↦ by
      simpa [Function.comp_def, mul_comm] using (Real.hasDerivAt_cosh (2 * t)).comp t (h2t t)
  have hsh2 : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ Real.sinh (2 * s)) (2 * Real.cosh (2 * t)) t :=
    fun t ↦ by
      simpa [Function.comp_def, mul_comm] using (Real.hasDerivAt_sinh (2 * t)).comp t (h2t t)
  have hf0 : ∀ t : ℝ, HasDerivAt f0 (f1 t) t := fun t ↦ by
    have hp1 : HasDerivAt (fun s : ℝ ↦ 3 + 5 * s ^ 2) (5 * (2 * t)) t := by
      simpa using ((hasDerivAt_pow 2 t).const_mul 5).const_add 3
    have hp2 : HasDerivAt (fun s : ℝ ↦ s ^ 2 - 3) (2 * t) t := by
      simpa using (hasDerivAt_pow 2 t).sub_const 3
    exact (hp1.add (hp2.mul (hch2 t))).congr_deriv (by dsimp [f1]; ring)
  have hf1 : ∀ t : ℝ, HasDerivAt f1 (f2 t) t := fun t ↦ by
    have hp0 : HasDerivAt (fun s : ℝ ↦ 10 * s) 10 t := by
      simpa using (hasDerivAt_id t).const_mul (10 : ℝ)
    have hp1 : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 t := h2t t
    have hp2 : HasDerivAt (fun s : ℝ ↦ 2 * s ^ 2 - 6) (2 * (2 * t)) t := by
      simpa using ((hasDerivAt_pow 2 t).const_mul 2).sub_const 6
    exact ((hp0.add (hp1.mul (hch2 t))).add (hp2.mul (hsh2 t))).congr_deriv (by dsimp [f2]; ring)
  have hf2 : ∀ t : ℝ, HasDerivAt f2 (f3 t) t := fun t ↦ by
    have hp1 : HasDerivAt (fun s : ℝ ↦ 4 * s ^ 2 - 10) (4 * (2 * t)) t := by
      simpa using ((hasDerivAt_pow 2 t).const_mul 4).sub_const 10
    have hp2 : HasDerivAt (fun s : ℝ ↦ 8 * s) 8 t := by
      simpa using (hasDerivAt_id t).const_mul (8 : ℝ)
    exact (((hp1.mul (hch2 t)).const_add 10).add (hp2.mul (hsh2 t))).congr_deriv
      (by dsimp [f3]; ring)
  have hf3 : ∀ t : ℝ, HasDerivAt f3 (f4 t) t := fun t ↦ by
    have hp1 : HasDerivAt (fun s : ℝ ↦ 24 * s) 24 t := by
      simpa using (hasDerivAt_id t).const_mul (24 : ℝ)
    have hp2 : HasDerivAt (fun s : ℝ ↦ 8 * s ^ 2 - 12) (8 * (2 * t)) t := by
      simpa using ((hasDerivAt_pow 2 t).const_mul 8).sub_const 12
    exact ((hp1.mul (hch2 t)).add (hp2.mul (hsh2 t))).congr_deriv (by dsimp [f4]; ring)
  have hf4 : ∀ t : ℝ, HasDerivAt f4 (f5 t) t := fun t ↦ by
    have hp1 : HasDerivAt (fun s : ℝ ↦ 16 * s ^ 2) (16 * (2 * t)) t := by
      simpa using (hasDerivAt_pow 2 t).const_mul 16
    have hp2 : HasDerivAt (fun s : ℝ ↦ 64 * s) 64 t := by
      simpa using (hasDerivAt_id t).const_mul (64 : ℝ)
    exact ((hp1.mul (hch2 t)).add (hp2.mul (hsh2 t))).congr_deriv (by dsimp [f5]; ring)
  have hf5 : ∀ t : ℝ, HasDerivAt f5 (f6 t) t := fun t ↦ by
    have hp1 : HasDerivAt (fun s : ℝ ↦ 160 * s) 160 t := by
      simpa using (hasDerivAt_id t).const_mul (160 : ℝ)
    have hp2 : HasDerivAt (fun s : ℝ ↦ 32 * s ^ 2 + 64) (32 * (2 * t)) t := by
      simpa using ((hasDerivAt_pow 2 t).const_mul 32).const_add 64
    exact ((hp1.mul (hch2 t)).add (hp2.mul (hsh2 t))).congr_deriv (by dsimp [f6]; ring)
  have hb6 : ∀ t ∈ Metric.closedBall (0 : ℝ) 1, |f6 t| ≤ 12000 * |t| ^ 0 := by
    intro t ht
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at ht
    have hch := abs_cosh_two_le_nine ht
    have hsh := abs_sinh_two_le_eighteen ht
    have ht2 : |t| ^ 2 ≤ 1 := by nlinarith [abs_nonneg t]
    dsimp [f6]
    calc
      |(64 * t ^ 2 + 288) * Real.cosh (2 * t) + 384 * t * Real.sinh (2 * t)|
        ≤ |(64 * t ^ 2 + 288) * Real.cosh (2 * t)| + |384 * t * Real.sinh (2 * t)| :=
          abs_add_le _ _
      _ = (64 * |t| ^ 2 + 288) * |Real.cosh (2 * t)| + 384 * |t| * |Real.sinh (2 * t)| := by
          rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 64 * t ^ 2 + 288),
            abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 384), ← sq_abs t]
      _ ≤ (64 * 1 + 288) * 9 + 384 * 1 * 18 := by gcongr
      _ ≤ 12000 * |t| ^ 0 := by norm_num
  have hb5 := abs_le_mul_abs_pow_succ (by norm_num) (by simp [f5]) hf5 hb6
  have hb4 := abs_le_mul_abs_pow_succ (by norm_num) (by simp [f4]) hf4 hb5
  have hb3 := abs_le_mul_abs_pow_succ (by norm_num) (by simp [f3]) hf3 hb4
  have hb2 := abs_le_mul_abs_pow_succ (by norm_num) (by simp [f2]) hf2 hb3
  have hb1 := abs_le_mul_abs_pow_succ (by norm_num) (by simp [f1]) hf1 hb2
  have hb0 := abs_le_mul_abs_pow_succ (by norm_num) (by simp [f0]) hf0 hb1
  rw [Asymptotics.isBigO_iff]
  refine ⟨2000, ?_⟩
  filter_upwards [nhdsWithin_le_nhds (Metric.closedBall_mem_nhds (0 : ℝ) zero_lt_one),
    self_mem_nhdsWithin] with u hu_ball hu_ne
  rw [Set.mem_compl_singleton_iff] at hu_ne
  have hsh_ne : Real.sinh u ≠ 0 := Real.sinh_ne_zero.mpr hu_ne
  have hquot :
      1 / Real.sinh u ^ 2 - 1 / u ^ 2 + 1 / 3 = f0 u / (6 * u ^ 2 * Real.sinh u ^ 2) := by
    have h2 : Real.cosh (2 * u) = Real.cosh u ^ 2 + Real.sinh u ^ 2 := Real.cosh_two_mul u
    have hid : Real.cosh u ^ 2 - Real.sinh u ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq u
    dsimp [f0]
    rw [h2]
    field_simp [hu_ne, hsh_ne]
    nlinarith [hid, sq_nonneg u]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, hquot, abs_div, abs_mul, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 6)]
  have hden_ge : 6 * |u| ^ 4 ≤ 6 * |u ^ 2| * |Real.sinh u ^ 2| := by
    have hsh2_ge : |u| ^ 2 ≤ |Real.sinh u ^ 2| := by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg u) (abs_le_abs_sinh u) 2
    rw [abs_pow]
    nlinarith [sq_nonneg |u|]
  have hden_pos : 0 < 6 * |u| ^ 4 := by positivity
  calc
    |f0 u| / (6 * |u ^ 2| * |Real.sinh u ^ 2|) ≤ |f0 u| / (6 * |u| ^ 4) :=
      div_le_div_of_nonneg_left (abs_nonneg _) hden_pos hden_ge
    _ ≤ (12000 * |u| ^ 6) / (6 * |u| ^ 4) :=
      div_le_div_of_nonneg_right (hb0 u hu_ball) hden_pos.le
    _ = 2000 * |u ^ 2| := by
      rw [abs_pow]
      have hu_abs_ne : |u| ≠ 0 := abs_ne_zero.mpr hu_ne
      field_simp [hu_abs_ne]
      ring

end Real
