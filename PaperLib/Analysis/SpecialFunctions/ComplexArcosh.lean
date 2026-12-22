module

public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import TauCeti.Analysis.Complex.Sqrt

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Complex Inverse Hyperbolic Cosine

This module defines the principal complex inverse hyperbolic cosine `Complex.arcosh` on `ℂ` with
branch cut `(-∞, 1]` via
$$\mathrm{arcosh}\,z = \mathrm{Log}\bigl(z + \sqrt{z - 1}\sqrt{z + 1}\bigr),$$
establishes nonvanishing of `z + Complex.sqrt (z - 1) * Complex.sqrt (z + 1)` and the global
right-inversion identity `Complex.cosh (Complex.arcosh z) = z` on `ℂ`, determines the principal
strip range `0 ≤ (Complex.arcosh z).re` and `(Complex.arcosh z).im ∈ Set.Ioc (-Real.pi) Real.pi`,
computes real-axis specializations on `[1, ∞)`, `[-1, 1]`, and `(-∞, -1]` together with special
values at `1`, `0`, and `-1`, establishes the single-square-root and complex-power formulas on the
open right half-plane `0 < z.re`, and proves continuity, complex differentiability with derivative
`(Complex.sqrt (z - 1) * Complex.sqrt (z + 1))⁻¹`, and holomorphy on the slit domain
`{z : ℂ | ¬ (z.im = 0 ∧ z.re ≤ 1)}`.

## Main declarations

* `Complex.arcosh`, `Complex.arcosh_def`: principal complex inverse hyperbolic cosine on `ℂ` and
  its defining logarithmic formula.
* `Complex.add_sqrt_sub_one_mul_sqrt_add_one_ne_zero`, `Complex.cosh_arcosh`,
  `Complex.arcosh_re_nonneg`, `Complex.arcosh_im_mem_Ioc`: global nonvanishing of the logarithmic
  argument, right-inversion of `Complex.cosh`, and principal-strip range bounds.
* `Complex.arcosh_ofReal_of_one_le`, `Complex.arcosh_ofReal_of_mem_Icc`,
  `Complex.arcosh_ofReal_of_le_neg_one`, `Complex.arcosh_one`, `Complex.arcosh_zero`,
  `Complex.arcosh_neg_one`: real-axis formulas across the three intervals `1 ≤ x`, `-1 ≤ x ≤ 1`,
  and `x ≤ -1`, and special values at `1`, `0`, and `-1`.
* `Complex.arcosh_eq_log_add_sqrt_sq_sub_one`, `Complex.arcosh_eq_log_add_sq_sub_one_cpow`:
  single-square-root and `(1 / 2 : ℂ)` power representations on the open right half-plane
  `0 < z.re`.
* `Complex.continuousOn_arcosh`, `Complex.hasDerivAt_arcosh`, `Complex.differentiableOn_arcosh`,
  `Complex.analyticAt_arcosh`, `Complex.analyticOnNhd_arcosh`: continuity, complex derivative,
  differentiability, and analyticity on `ℂ \ (-∞, 1]`.

## References

* Prakash Pant, Hem Lal Dhungana, Sudip Rokaya, *An Analysis of the Generalized Gaussian
  Integrals and Gaussian Like Integrals of Type I and II*, arXiv:2508.07939 (2025) (source
  licensed under CC0 1.0).
-/

public section

noncomputable section

namespace Complex

open scoped ComplexOrder

/-! ### Definition, global inversion, and principal strip -/

/-- Principal complex inverse hyperbolic cosine on `ℂ` with branch cut `(-∞, 1]`, defined by
`arcosh z = Complex.log (z + Complex.sqrt (z - 1) * Complex.sqrt (z + 1))`. -/
@[expose]
def arcosh (z : ℂ) : ℂ :=
  Complex.log (z + Complex.sqrt (z - 1) * Complex.sqrt (z + 1))

/-- Definitional unfolding of `Complex.arcosh`. -/
theorem arcosh_def (z : ℂ) :
    arcosh z = Complex.log (z + Complex.sqrt (z - 1) * Complex.sqrt (z + 1)) := rfl

/-- For every `z : ℂ`, `z + Complex.sqrt (z - 1) * Complex.sqrt (z + 1)` is nonzero. -/
theorem add_sqrt_sub_one_mul_sqrt_add_one_ne_zero (z : ℂ) :
    z + Complex.sqrt (z - 1) * Complex.sqrt (z + 1) ≠ 0 := by
  intro h
  have hsq : (Complex.sqrt (z - 1) + Complex.sqrt (z + 1)) ^ 2 = 0 := by
    calc
      (Complex.sqrt (z - 1) + Complex.sqrt (z + 1)) ^ 2
          = Complex.sqrt (z - 1) ^ 2 + Complex.sqrt (z + 1) ^ 2 +
              2 * (Complex.sqrt (z - 1) * Complex.sqrt (z + 1)) := by ring
      _ = (z - 1) + (z + 1) + 2 * (Complex.sqrt (z - 1) * Complex.sqrt (z + 1)) := by
          rw [Complex.sq_sqrt, Complex.sq_sqrt]
      _ = 2 * (z + Complex.sqrt (z - 1) * Complex.sqrt (z + 1)) := by ring
      _ = 0 := by rw [h, mul_zero]
  have hsum : Complex.sqrt (z - 1) + Complex.sqrt (z + 1) = 0 := sq_eq_zero_iff.mp hsq
  have heq : Complex.sqrt (z - 1) = -Complex.sqrt (z + 1) := eq_neg_of_add_eq_zero_left hsum
  have h2 : z - 1 = z + 1 := by
    calc
      z - 1 = Complex.sqrt (z - 1) ^ 2 := (Complex.sq_sqrt (z - 1)).symm
      _ = (-Complex.sqrt (z + 1)) ^ 2 := by rw [heq]
      _ = Complex.sqrt (z + 1) ^ 2 := neg_sq _
      _ = z + 1 := Complex.sq_sqrt (z + 1)
  have h1 : (-1 : ℂ) = 1 := by linear_combination h2
  norm_num at h1

private lemma add_sqrt_mul_inv (z : ℂ) :
    (z + Complex.sqrt (z - 1) * Complex.sqrt (z + 1))⁻¹ =
      z - Complex.sqrt (z - 1) * Complex.sqrt (z + 1) := by
  apply inv_eq_of_mul_eq_one_right
  calc
    (z + Complex.sqrt (z - 1) * Complex.sqrt (z + 1)) *
        (z - Complex.sqrt (z - 1) * Complex.sqrt (z + 1))
        = z ^ 2 - Complex.sqrt (z - 1) ^ 2 * Complex.sqrt (z + 1) ^ 2 := by ring
    _ = z ^ 2 - (z - 1) * (z + 1) := by rw [Complex.sq_sqrt, Complex.sq_sqrt]
    _ = 1 := by ring

/-- `Complex.arcosh` is a global right inverse to `Complex.cosh` on `ℂ`. -/
@[simp]
theorem cosh_arcosh (z : ℂ) : Complex.cosh (arcosh z) = z := by
  rw [arcosh_def, Complex.cosh, Complex.exp_neg,
    Complex.exp_log (add_sqrt_sub_one_mul_sqrt_add_one_ne_zero z), add_sqrt_mul_inv]
  ring

/-- For every `z : ℂ`, `arcosh z` has nonnegative real part. -/
theorem arcosh_re_nonneg (z : ℂ) : 0 ≤ (arcosh z).re := by
  rw [arcosh_def, Complex.log_re]
  apply Real.log_nonneg
  set u := Complex.sqrt (z - 1)
  set v := Complex.sqrt (z + 1)
  set w := z + u * v
  have h2w : (2 : ℂ) * w = (u + v) ^ 2 := by
    calc
      (2 : ℂ) * w = 2 * z + 2 * (u * v) := by ring
      _ = (z - 1) + (z + 1) + 2 * (u * v) := by ring
      _ = u ^ 2 + v ^ 2 + 2 * (u * v) := by rw [Complex.sq_sqrt, Complex.sq_sqrt]
      _ = (u + v) ^ 2 := by ring
  have hnorm_w : 2 * ‖w‖ = ‖u + v‖ ^ 2 := by
    calc
      2 * ‖w‖ = ‖(2 : ℂ)‖ * ‖w‖ := by norm_num
      _ = ‖(2 : ℂ) * w‖ := (norm_mul _ _).symm
      _ = ‖(u + v) ^ 2‖ := by rw [h2w]
      _ = ‖u + v‖ ^ 2 := norm_pow _ 2
  have hnorm_uv : 2 ≤ ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
    calc
      (2 : ℝ) = ‖(2 : ℂ)‖ := by norm_num
      _ = ‖v ^ 2 - u ^ 2‖ := by rw [Complex.sq_sqrt, Complex.sq_sqrt]; ring_nf
      _ ≤ ‖v ^ 2‖ + ‖u ^ 2‖ := norm_sub_le _ _
      _ = ‖u‖ ^ 2 + ‖v‖ ^ 2 := by rw [norm_pow, norm_pow, add_comm]
  have hu_re : 0 ≤ u.re := Complex.sqrt_re_nonneg (z - 1)
  have hv_re : 0 ≤ v.re := Complex.sqrt_re_nonneg (z + 1)
  have him_prod : 0 ≤ u.im * v.im := by
    by_cases hz_im : 0 ≤ z.im
    · exact mul_nonneg (Complex.sqrt_im_nonneg (by simpa using hz_im))
        (Complex.sqrt_im_nonneg (by simpa using hz_im))
    · have hz_neg : z.im < 0 := not_le.mp hz_im
      have hu2 : 2 * u.re * u.im = z.im := by
        have h := congr_arg Complex.im (Complex.sq_sqrt (z - 1))
        simp only [sq, Complex.mul_im, Complex.sub_im, Complex.one_im, sub_zero] at h
        linarith
      have hv2 : 2 * v.re * v.im = z.im := by
        have h := congr_arg Complex.im (Complex.sq_sqrt (z + 1))
        simp only [sq, Complex.mul_im, Complex.add_im, Complex.one_im, add_zero] at h
        linarith
      have hu_im : u.im ≤ 0 := by nlinarith
      have hv_im : v.im ≤ 0 := by nlinarith
      exact mul_nonneg_of_nonpos_of_nonpos hu_im hv_im
  have hsum_sq : ‖u‖ ^ 2 + ‖v‖ ^ 2 ≤ ‖u + v‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq u, ← Complex.normSq_eq_norm_sq v,
      ← Complex.normSq_eq_norm_sq (u + v), Complex.normSq_apply, Complex.normSq_apply,
      Complex.normSq_apply, Complex.add_re, Complex.add_im]
    nlinarith [mul_nonneg hu_re hv_re, him_prod]
  linarith

/-- For every `z : ℂ`, the imaginary part of `arcosh z` lies in `(-π, π]`. -/
theorem arcosh_im_mem_Ioc (z : ℂ) : (arcosh z).im ∈ Set.Ioc (-Real.pi) Real.pi :=
  ⟨Complex.neg_pi_lt_log_im _, Complex.log_im_le_pi _⟩

/-! ### Real-axis specializations and special values -/

private lemma sqrt_ofReal_of_nonneg {r : ℝ} (hr : 0 ≤ r) :
    Complex.sqrt (r : ℂ) = (Real.sqrt r : ℂ) := by
  have h : (0 : ℂ) ≤ (r : ℂ) := by exact_mod_cast hr
  rw [Complex.sqrt_of_nonneg h, Complex.ofReal_re]

private lemma sqrt_neg_ofReal_of_nonneg {r : ℝ} (hr : 0 ≤ r) :
    Complex.sqrt (-(r : ℂ)) = Complex.I * (Real.sqrt r : ℂ) := by
  have h : (0 : ℂ) ≤ (r : ℂ) := by exact_mod_cast hr
  rw [Complex.sqrt_neg_of_nonneg h, Complex.sqrt_of_nonneg h, Complex.ofReal_re]

/-- On `[1, ∞)`, `Complex.arcosh` agrees with `Real.arcosh`. -/
theorem arcosh_ofReal_of_one_le {x : ℝ} (hx : 1 ≤ x) :
    arcosh (x : ℂ) = (Real.arcosh x : ℂ) := by
  rw [arcosh_def, Real.arcosh]
  have hsub_nonneg : 0 ≤ x - 1 := sub_nonneg.mpr hx
  have hadd_nonneg : 0 ≤ x + 1 := by linarith
  have hsqrt1 : Complex.sqrt ((x : ℂ) - 1) = (Real.sqrt (x - 1) : ℂ) := by
    rw [show (x : ℂ) - 1 = ((x - 1 : ℝ) : ℂ) by push_cast; ring,
      sqrt_ofReal_of_nonneg hsub_nonneg]
  have hsqrt2 : Complex.sqrt ((x : ℂ) + 1) = (Real.sqrt (x + 1) : ℂ) := by
    rw [show (x : ℂ) + 1 = ((x + 1 : ℝ) : ℂ) by push_cast; ring,
      sqrt_ofReal_of_nonneg hadd_nonneg]
  rw [hsqrt1, hsqrt2, ← Complex.ofReal_mul, ← Real.sqrt_mul hsub_nonneg]
  have hsq : (x - 1) * (x + 1) = x ^ 2 - 1 := by ring
  rw [hsq, ← Complex.ofReal_add, ← Complex.ofReal_log (by positivity)]

/-- On `[-1, 1]`, `Complex.arcosh x` equals `(Real.arccos x : ℂ) * Complex.I`. -/
theorem arcosh_ofReal_of_mem_Icc {x : ℝ} (hx0 : -1 ≤ x) (hx1 : x ≤ 1) :
    arcosh (x : ℂ) = (Real.arccos x : ℂ) * Complex.I := by
  rw [arcosh_def]
  have h1sub : 0 ≤ 1 - x := sub_nonneg.mpr hx1
  have hadd1 : 0 ≤ x + 1 := by linarith
  have hsqrt1 : Complex.sqrt ((x : ℂ) - 1) = Complex.I * (Real.sqrt (1 - x) : ℂ) := by
    rw [show (x : ℂ) - 1 = -((1 - x : ℝ) : ℂ) by push_cast; ring,
      sqrt_neg_ofReal_of_nonneg h1sub]
  have hsqrt2 : Complex.sqrt ((x : ℂ) + 1) = (Real.sqrt (x + 1) : ℂ) := by
    rw [show (x : ℂ) + 1 = ((x + 1 : ℝ) : ℂ) by push_cast; ring,
      sqrt_ofReal_of_nonneg hadd1]
  have hmul : Complex.sqrt ((x : ℂ) - 1) * Complex.sqrt ((x : ℂ) + 1) =
      (Real.sqrt (1 - x ^ 2) : ℂ) * Complex.I := by
    rw [hsqrt1, hsqrt2]
    calc
      Complex.I * (Real.sqrt (1 - x) : ℂ) * (Real.sqrt (x + 1) : ℂ)
          = ((Real.sqrt (1 - x) * Real.sqrt (x + 1) : ℝ) : ℂ) * Complex.I := by
              push_cast; ring
      _ = (Real.sqrt ((1 - x) * (x + 1)) : ℂ) * Complex.I := by
              rw [← Real.sqrt_mul h1sub]
      _ = (Real.sqrt (1 - x ^ 2) : ℂ) * Complex.I := by ring_nf
  rw [hmul]
  have hexp : (x : ℂ) + (Real.sqrt (1 - x ^ 2) : ℂ) * Complex.I =
      Complex.exp ((Real.arccos x : ℂ) * Complex.I) := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_arccos hx0 hx1, Real.sin_arccos x]
  rw [hexp]
  apply Complex.log_exp
  · simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im,
      Complex.I_re, mul_zero, add_zero]
    linarith [Real.pi_pos, Real.arccos_nonneg x]
  · simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im,
      Complex.I_re, mul_zero, add_zero]
    exact Real.arccos_le_pi x

/-- On `(-∞, -1]`, `Complex.arcosh x` equals `(Real.arcosh (-x) : ℂ) + Real.pi * Complex.I`. -/
theorem arcosh_ofReal_of_le_neg_one {x : ℝ} (hx : x ≤ -1) :
    arcosh (x : ℂ) = (Real.arcosh (-x) : ℂ) + Real.pi * Complex.I := by
  rw [arcosh_def, Real.arcosh]
  have h1 : 0 ≤ -x + 1 := by linarith
  have h2 : 0 ≤ -x - 1 := by linarith
  have hsqrt1 : Complex.sqrt ((x : ℂ) - 1) = Complex.I * (Real.sqrt (-x + 1) : ℂ) := by
    rw [show (x : ℂ) - 1 = -((-x + 1 : ℝ) : ℂ) by push_cast; ring,
      sqrt_neg_ofReal_of_nonneg h1]
  have hsqrt2 : Complex.sqrt ((x : ℂ) + 1) = Complex.I * (Real.sqrt (-x - 1) : ℂ) := by
    rw [show (x : ℂ) + 1 = -((-x - 1 : ℝ) : ℂ) by push_cast; ring,
      sqrt_neg_ofReal_of_nonneg h2]
  have hmul : Complex.sqrt ((x : ℂ) - 1) * Complex.sqrt ((x : ℂ) + 1) =
      -(Real.sqrt ((-x) ^ 2 - 1) : ℂ) := by
    rw [hsqrt1, hsqrt2]
    calc
      (Complex.I * (Real.sqrt (-x + 1) : ℂ)) * (Complex.I * (Real.sqrt (-x - 1) : ℂ))
          = (Complex.I * Complex.I) * ((Real.sqrt (-x + 1) * Real.sqrt (-x - 1) : ℝ) : ℂ) := by
              push_cast; ring
      _ = -(Real.sqrt ((-x + 1) * (-x - 1)) : ℂ) := by
              rw [Complex.I_mul_I, neg_one_mul, ← Real.sqrt_mul h1]
      _ = -(Real.sqrt ((-x) ^ 2 - 1) : ℂ) := by ring_nf
  set r : ℝ := -x + Real.sqrt ((-x) ^ 2 - 1)
  have hr_pos : 0 < r := by
    have hneg_x : 1 ≤ -x := by linarith
    positivity
  have harg : (x : ℂ) + Complex.sqrt ((x : ℂ) - 1) * Complex.sqrt ((x : ℂ) + 1) =
      Complex.exp ((Real.log r : ℂ) + Real.pi * Complex.I) := by
    rw [hmul, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hr_pos, Complex.exp_pi_mul_I]
    simp only [r]
    push_cast
    ring
  rw [harg]
  apply Complex.log_exp
  · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add]
    linarith [Real.pi_pos]
  · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add, le_refl]

/-- Value of `Complex.arcosh` at `1`: `arcosh 1 = 0`. -/
@[simp]
theorem arcosh_one : arcosh 1 = 0 := by
  simpa using arcosh_ofReal_of_one_le (le_refl 1)

/-- Value of `Complex.arcosh` at `0`: `arcosh 0 = (Real.pi / 2 : ℂ) * Complex.I`. -/
@[simp]
theorem arcosh_zero : arcosh 0 = (Real.pi / 2 : ℂ) * Complex.I := by
  have h := arcosh_ofReal_of_mem_Icc (x := 0) (by norm_num) (by norm_num)
  simpa [Real.arccos_zero] using h

/-- Value of `Complex.arcosh` at `-1`: `arcosh (-1) = Real.pi * Complex.I`. -/
@[simp]
theorem arcosh_neg_one : arcosh (-1) = Real.pi * Complex.I := by
  have h := arcosh_ofReal_of_le_neg_one (x := -1) (le_refl (-1))
  simpa using h

/-! ### Right-half-plane single-square-root and complex-power formulas -/

private lemma eq_sqrt_of_sq_eq {q w : ℂ} (hq : q ^ 2 = w)
    (hbranch : 0 < q.re ∨ q.re = 0 ∧ 0 ≤ q.im) : q = Complex.sqrt w := by
  have hdiff : (q - Complex.sqrt w) * (q + Complex.sqrt w) = 0 := by
    linear_combination hq - Complex.sq_sqrt w
  rcases mul_eq_zero.mp hdiff with hsub | hadd
  · exact sub_eq_zero.mp hsub
  · have hneg : q = -Complex.sqrt w := eq_neg_of_add_eq_zero_left hadd
    have hre_nonneg : 0 ≤ (Complex.sqrt w).re := Complex.sqrt_re_nonneg w
    rcases hbranch with hre_pos | ⟨hre_zero, him_nonneg⟩
    · rw [hneg, Complex.neg_re] at hre_pos
      linarith
    · have hsqrt_re : (Complex.sqrt w).re = 0 := by
        rw [hneg, Complex.neg_re] at hre_zero
        linarith
      have hw_not_slit : w ∉ Complex.slitPlane := by
        rw [← Complex.sqrt_re_pos_iff]
        linarith
      rw [Complex.mem_slitPlane_iff, not_or, not_lt, not_ne_iff] at hw_not_slit
      have him1 : 0 ≤ (Complex.sqrt w).im := Complex.sqrt_im_nonneg hw_not_slit.2.ge
      have him2 : (Complex.sqrt w).im ≤ 0 := by
        rw [hneg, Complex.neg_im] at him_nonneg
        linarith
      have him_zero : (Complex.sqrt w).im = 0 := le_antisymm him2 him1
      have hsqrt_zero : Complex.sqrt w = 0 := Complex.ext hsqrt_re him_zero
      rw [hneg, hsqrt_zero, neg_zero]

private lemma sqrt_sub_one_mul_sqrt_add_one_of_re_pos {z : ℂ} (hz : 0 < z.re) :
    Complex.sqrt (z - 1) * Complex.sqrt (z + 1) = Complex.sqrt (z ^ 2 - 1) := by
  set u := Complex.sqrt (z - 1)
  set v := Complex.sqrt (z + 1)
  apply eq_sqrt_of_sq_eq
  · calc
      (u * v) ^ 2 = u ^ 2 * v ^ 2 := mul_pow u v 2
      _ = (z - 1) * (z + 1) := by rw [Complex.sq_sqrt, Complex.sq_sqrt]
      _ = z ^ 2 - 1 := by ring
  · have ha : 0 ≤ u.re := Complex.sqrt_re_nonneg (z - 1)
    have hc : 0 ≤ v.re := Complex.sqrt_re_nonneg (z + 1)
    have hu2 : u ^ 2 = z - 1 := Complex.sq_sqrt (z - 1)
    have hv2 : v ^ 2 = z + 1 := Complex.sq_sqrt (z + 1)
    have hu_re : u.re ^ 2 - u.im ^ 2 = z.re - 1 := by
      have h := congr_arg Complex.re hu2
      simpa [sq, Complex.mul_re] using h
    have hv_re : v.re ^ 2 - v.im ^ 2 = z.re + 1 := by
      have h := congr_arg Complex.re hv2
      simpa [sq, Complex.mul_re] using h
    have hu_im : 2 * u.re * u.im = z.im := by
      have h := congr_arg Complex.im hu2
      simp only [sq, Complex.mul_im, Complex.sub_im, Complex.one_im, sub_zero] at h
      linarith
    have hv_im : 2 * v.re * v.im = z.im := by
      have h := congr_arg Complex.im hv2
      simp only [sq, Complex.mul_im, Complex.add_im, Complex.one_im, add_zero] at h
      linarith
    have hab : u.re * u.im = v.re * v.im := by linarith
    have hc_pos : 0 < v.re := by
      have hc_ne : v.re ≠ 0 := by
        intro h0
        rw [h0] at hv_re
        nlinarith [sq_nonneg v.im]
      exact lt_of_le_of_ne hc hc_ne.symm
    have hcb : z.re < v.re ^ 2 - u.im ^ 2 := by
      have hu_sub : u.re ^ 2 - z.re + 1 = u.im ^ 2 := by linarith
      have hv_sub : v.re ^ 2 - z.re - 1 = v.im ^ 2 := by linarith
      have hid : (v.re ^ 2 - u.im ^ 2 - z.re) * (z.re + u.im ^ 2 + v.im ^ 2) = z.re := by
        calc
          (v.re ^ 2 - u.im ^ 2 - z.re) * (z.re + u.im ^ 2 + v.im ^ 2)
              = (v.re ^ 2 - (u.re ^ 2 - z.re + 1) - z.re) *
                  (z.re + (u.re ^ 2 - z.re + 1) + (v.re ^ 2 - z.re - 1)) := by
                  rw [hu_sub, hv_sub]
          _ = (v.re ^ 2 - z.re - 1) * v.re ^ 2 - (u.re ^ 2 - z.re + 1) * u.re ^ 2 + z.re := by
                  ring
          _ = v.im ^ 2 * v.re ^ 2 - u.im ^ 2 * u.re ^ 2 + z.re := by
                  rw [hu_sub, hv_sub]
          _ = (v.re * v.im) ^ 2 - (u.re * u.im) ^ 2 + z.re := by ring
          _ = z.re := by rw [hab, sub_self, zero_add]
      have hpos : 0 < z.re + u.im ^ 2 + v.im ^ 2 := by positivity
      nlinarith
    have hprod_re : v.re * (u * v).re = u.re * (v.re ^ 2 - u.im ^ 2) := by
      rw [Complex.mul_re]
      calc
        v.re * (u.re * v.re - u.im * v.im)
            = u.re * v.re ^ 2 - u.im * (v.re * v.im) := by ring
        _ = u.re * v.re ^ 2 - u.im * (u.re * u.im) := by rw [hab]
        _ = u.re * (v.re ^ 2 - u.im ^ 2) := by ring
    rcases eq_or_lt_of_le ha with ha0 | ha_pos
    · right
      have hre0 : (u * v).re = 0 := by
        rw [← ha0, zero_mul] at hprod_re
        exact (mul_eq_zero.mp hprod_re).resolve_left hc_pos.ne'
      refine ⟨hre0, ?_⟩
      have him_zero : z.im = 0 := by rw [← hu_im, ← ha0, mul_zero, zero_mul]
      have hd0 : v.im = 0 := by
        rw [← ha0, zero_mul] at hab
        exact (mul_eq_zero.mp hab.symm).resolve_left hc_pos.ne'
      have hb_nonneg : 0 ≤ u.im := Complex.sqrt_im_nonneg (by simp [him_zero])
      rw [Complex.mul_im, ← ha0, hd0, zero_mul, zero_add]
      exact mul_nonneg hb_nonneg hc
    · left
      have hmul_pos : 0 < v.re * (u * v).re := by
        rw [hprod_re]
        exact mul_pos ha_pos (hz.trans hcb)
      exact (mul_pos_iff_of_pos_left hc_pos).mp hmul_pos

/-- On the open right half-plane `0 < z.re`, `Complex.arcosh` admits the single-square-root
representation `Complex.log (z + Complex.sqrt (z ^ 2 - 1))`. -/
theorem arcosh_eq_log_add_sqrt_sq_sub_one {z : ℂ} (hz : 0 < z.re) :
    arcosh z = Complex.log (z + Complex.sqrt (z ^ 2 - 1)) := by
  rw [arcosh_def, sqrt_sub_one_mul_sqrt_add_one_of_re_pos hz]

/-- On the open right half-plane `0 < z.re`, `Complex.arcosh` admits the complex-power
representation `Complex.log (z + (z ^ 2 - 1) ^ (1 / 2 : ℂ))`. -/
theorem arcosh_eq_log_add_sq_sub_one_cpow {z : ℂ} (hz : 0 < z.re) :
    arcosh z = Complex.log (z + (z ^ 2 - 1) ^ (1 / 2 : ℂ)) := by
  rw [arcosh_eq_log_add_sqrt_sq_sub_one hz, Complex.sqrt, one_div]

/-! ### Continuity, complex derivative, and holomorphy on `ℂ \ (-∞, 1]` -/

private lemma sub_one_mem_slitPlane {z : ℂ} (hz : ¬ (z.im = 0 ∧ z.re ≤ 1)) :
    z - 1 ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff, Complex.sub_re, Complex.one_re, Complex.sub_im,
    Complex.one_im, sub_zero, sub_pos]
  rw [not_and_or, not_le, or_comm] at hz
  exact hz

private lemma add_one_mem_slitPlane {z : ℂ} (hz : ¬ (z.im = 0 ∧ z.re ≤ 1)) :
    z + 1 ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff, Complex.add_re, Complex.one_re, Complex.add_im,
    Complex.one_im, add_zero]
  rcases not_and_or.mp hz with him | hre
  · exact Or.inr him
  · exact Or.inl (by linarith [not_le.mp hre])

private lemma add_sqrt_mul_mem_slitPlane {z : ℂ} (hz : ¬ (z.im = 0 ∧ z.re ≤ 1)) :
    z + Complex.sqrt (z - 1) * Complex.sqrt (z + 1) ∈ Complex.slitPlane := by
  by_contra hnot
  rw [Complex.mem_slitPlane_iff, not_or, not_lt, not_ne_iff] at hnot
  obtain ⟨hw_re, hw_im⟩ := hnot
  set w := z + Complex.sqrt (z - 1) * Complex.sqrt (z + 1)
  have hw_ne : w ≠ 0 := add_sqrt_sub_one_mul_sqrt_add_one_ne_zero z
  set t : ℝ := w.re
  have hw_eq : w = (t : ℂ) := Complex.ext rfl hw_im
  have ht_neg : t < 0 := lt_of_le_of_ne hw_re fun h0 ↦
    hw_ne (by rw [hw_eq, h0, Complex.ofReal_zero])
  have hcosh : Complex.cosh (arcosh z) = z := cosh_arcosh z
  have hlog_eq : Complex.cosh (arcosh z) = (w + w⁻¹) / 2 := by
    rw [arcosh_def, Complex.cosh, Complex.exp_neg, Complex.exp_log hw_ne]
  have hz_eq : z = (((t + t⁻¹) / 2 : ℝ) : ℂ) := by
    rw [← hcosh, hlog_eq, hw_eq]
    push_cast
    rfl
  have hz_im : z.im = 0 := by rw [hz_eq, Complex.ofReal_im]
  have hz_re : z.re ≤ 1 := by
    rw [hz_eq, Complex.ofReal_re]
    have hnonpos : (t + 1) ^ 2 / t ≤ 0 := div_nonpos_of_nonneg_of_nonpos (sq_nonneg _) ht_neg.le
    have hle_neg_two : t + t⁻¹ ≤ -2 := by
      have hid : t + t⁻¹ + 2 = (t + 1) ^ 2 / t := by
        field_simp [ht_neg.ne]
        ring
      linarith
    linarith
  exact hz ⟨hz_im, hz_re⟩

/-- `Complex.arcosh` is continuous on the slit domain `ℂ \ (-∞, 1]`. -/
theorem continuousOn_arcosh :
    ContinuousOn arcosh {z : ℂ | ¬ (z.im = 0 ∧ z.re ≤ 1)} := by
  rw [funext arcosh_def]
  refine ContinuousOn.clog ?_ fun z hz ↦ add_sqrt_mul_mem_slitPlane hz
  refine continuousOn_id.add (ContinuousOn.mul ?_ ?_)
  · exact (continuousOn_id.sub continuousOn_const).cpow_const fun z hz ↦
      sub_one_mem_slitPlane hz
  · exact (continuousOn_id.add continuousOn_const).cpow_const fun z hz ↦
      add_one_mem_slitPlane hz

/-- Complex derivative of `Complex.arcosh` on the slit domain `ℂ \ (-∞, 1]`. -/
theorem hasDerivAt_arcosh {z : ℂ} (hz : ¬ (z.im = 0 ∧ z.re ≤ 1)) :
    HasDerivAt arcosh ((Complex.sqrt (z - 1) * Complex.sqrt (z + 1))⁻¹) z := by
  have hz_sub : z - 1 ∈ Complex.slitPlane := sub_one_mem_slitPlane hz
  have hz_add : z + 1 ∈ Complex.slitPlane := add_one_mem_slitPlane hz
  have hw_slit : z + Complex.sqrt (z - 1) * Complex.sqrt (z + 1) ∈ Complex.slitPlane :=
    add_sqrt_mul_mem_slitPlane hz
  have hw_ne : z + Complex.sqrt (z - 1) * Complex.sqrt (z + 1) ≠ 0 :=
    Complex.slitPlane_ne_zero hw_slit
  have hd_sub : HasDerivAt (fun ζ : ℂ ↦ Complex.sqrt (ζ - 1))
      ((2 * Complex.sqrt (z - 1))⁻¹) z := by
    have h1 : HasDerivAt (fun ζ : ℂ ↦ (ζ - 1) ^ (2⁻¹ : ℂ))
        ((2⁻¹ : ℂ) * (z - 1) ^ (2⁻¹ - 1 : ℂ) * 1) z :=
      ((hasDerivAt_id z).sub_const 1).cpow_const hz_sub
    refine h1.congr_deriv ?_
    have hexp : (2⁻¹ - 1 : ℂ) = -(2⁻¹ : ℂ) := by norm_num
    have hsqrt : (z - 1) ^ (2⁻¹ : ℂ) = Complex.sqrt (z - 1) := rfl
    rw [hexp, Complex.cpow_neg, hsqrt, mul_one, mul_inv, mul_comm]
  have hd_add : HasDerivAt (fun ζ : ℂ ↦ Complex.sqrt (ζ + 1))
      ((2 * Complex.sqrt (z + 1))⁻¹) z := by
    have h1 : HasDerivAt (fun ζ : ℂ ↦ (ζ + 1) ^ (2⁻¹ : ℂ))
        ((2⁻¹ : ℂ) * (z + 1) ^ (2⁻¹ - 1 : ℂ) * 1) z :=
      ((hasDerivAt_id z).add_const 1).cpow_const hz_add
    refine h1.congr_deriv ?_
    have hexp : (2⁻¹ - 1 : ℂ) = -(2⁻¹ : ℂ) := by norm_num
    have hsqrt : (z + 1) ^ (2⁻¹ : ℂ) = Complex.sqrt (z + 1) := rfl
    rw [hexp, Complex.cpow_neg, hsqrt, mul_one, mul_inv, mul_comm]
  have hd_w : HasDerivAt (fun ζ : ℂ ↦ ζ + Complex.sqrt (ζ - 1) * Complex.sqrt (ζ + 1))
      ((z + Complex.sqrt (z - 1) * Complex.sqrt (z + 1)) *
        (Complex.sqrt (z - 1) * Complex.sqrt (z + 1))⁻¹) z := by
    refine ((hasDerivAt_id z).add (hd_sub.mul hd_add)).congr_deriv ?_
    set u := Complex.sqrt (z - 1)
    set v := Complex.sqrt (z + 1)
    have hu2 : u ^ 2 = z - 1 := Complex.sq_sqrt (z - 1)
    have hv2 : v ^ 2 = z + 1 := Complex.sq_sqrt (z + 1)
    have hu_ne : u ≠ 0 := fun h ↦ Complex.slitPlane_ne_zero hz_sub (by rw [← hu2, h]; norm_num)
    have hv_ne : v ≠ 0 := fun h ↦ Complex.slitPlane_ne_zero hz_add (by rw [← hv2, h]; norm_num)
    have hnum : 2 * u * v + u ^ 2 + v ^ 2 = 2 * (z + u * v) := by
      rw [hu2, hv2]
      ring
    field_simp [hu_ne, hv_ne]
    linear_combination hnum
  rw [funext arcosh_def]
  refine (hd_w.clog hw_slit).congr_deriv ?_
  exact mul_div_cancel_left₀ _ hw_ne

/-- `Complex.arcosh` is complex differentiable on the slit domain `ℂ \ (-∞, 1]`. -/
theorem differentiableOn_arcosh :
    DifferentiableOn ℂ arcosh {z : ℂ | ¬ (z.im = 0 ∧ z.re ≤ 1)} :=
  fun _ hz ↦ (hasDerivAt_arcosh hz).differentiableAt.differentiableWithinAt

private lemma isOpen_slitDomain : IsOpen {z : ℂ | ¬ (z.im = 0 ∧ z.re ≤ 1)} := by
  have hset : {z : ℂ | ¬ (z.im = 0 ∧ z.re ≤ 1)} = (fun z : ℂ ↦ z - 1) ⁻¹' Complex.slitPlane := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Complex.mem_slitPlane_iff,
      Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero, sub_pos,
      not_and_or, not_le, or_comm]
  rw [hset]
  exact Complex.isOpen_slitPlane.preimage (continuous_id.sub continuous_const)

/-- `Complex.arcosh` is complex analytic at every point of `ℂ \ (-∞, 1]`. -/
theorem analyticAt_arcosh {z : ℂ} (hz : ¬ (z.im = 0 ∧ z.re ≤ 1)) :
    AnalyticAt ℂ arcosh z :=
  differentiableOn_arcosh.analyticAt (isOpen_slitDomain.mem_nhds hz)

/-- `Complex.arcosh` is complex analytic on the slit domain `ℂ \ (-∞, 1]`. -/
theorem analyticOnNhd_arcosh :
    AnalyticOnNhd ℂ arcosh {z : ℂ | ¬ (z.im = 0 ∧ z.re ≤ 1)} :=
  differentiableOn_arcosh.analyticOnNhd isOpen_slitDomain

end Complex

end
