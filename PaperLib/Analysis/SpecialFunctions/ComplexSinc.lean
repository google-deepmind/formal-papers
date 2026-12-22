/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.IteratedDeriv.Analytic
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Complex Sinc Function, Taylor Derivatives, Covariance Positive-Definiteness, and Strip Bounds

This module defines the complex unnormalized sinc function `PaperLib.Complex.sinc` extending
`Real.sinc` to an entire function on $\mathbb{C}$, establishes its global Maclaurin series,
analyticity, $C^\infty$-smoothness of `Real.sinc`, and exact Taylor derivatives at $0$, derives the
spectral cosine-integral representation of `Real.sinc`, introduces the stationary sinc
derivative-covariance matrix `PaperLib.Real.sincDerivCovMatrix` for an arbitrary index type, sample
points, and derivative orders, proves its positive semidefiniteness and exact positive-definiteness
characterization, and establishes concave sine and strip trigonometric bounds, all under standard
Lean axioms.

## Main definitions

* `PaperLib.Complex.sinc`: the complex unnormalized sinc function `z ↦ sin z / z` for `z ≠ 0`
  with value `1` at `0`.
* `PaperLib.Real.sincDerivCovMatrix`: the stationary sinc derivative-covariance matrix
  `(-1) ^ (a j) * iteratedDeriv (a i + a j) Real.sinc (t i - t j)` for arbitrary index type
  `ι`, sample points `t : ι → ℝ`, and derivative orders `a : ι → ℕ`.

## Main results

* `PaperLib.Complex.sinc_def`, `PaperLib.Complex.sinc_zero`, `PaperLib.Complex.sinc_of_ne_zero`,
  `PaperLib.Complex.sinc_neg`, `PaperLib.Complex.sinc_ofReal`: definition, origin value, evenness,
  and compatibility with `Real.sinc`.
* `PaperLib.Complex.hasSum_sinc`, `PaperLib.Complex.analyticAt_sinc`,
  `PaperLib.Complex.differentiable_sinc`, `PaperLib.Complex.continuous_sinc`,
  `PaperLib.Real.contDiff_sinc`: power-series expansion, entireness on $\mathbb{C}$, and
  $C^\infty$-smoothness on $\mathbb{R}$.
* `PaperLib.Real.iteratedDeriv_even_sinc_zero`, `PaperLib.Real.iteratedDeriv_odd_sinc_zero`,
  `PaperLib.Real.deriv_sinc_zero`, `PaperLib.Real.iteratedDeriv_two_sinc_zero`,
  `PaperLib.Real.iteratedDeriv_three_sinc_zero`, `PaperLib.Real.iteratedDeriv_four_sinc_zero`,
  `PaperLib.Real.iteratedDeriv_five_sinc_zero`, `PaperLib.Real.iteratedDeriv_six_sinc_zero`: exact
  Maclaurin derivatives of `Real.sinc` at $0$.
* `PaperLib.Real.sinc_eq_half_integral_cos`, `PaperLib.Real.sincDerivCovMatrix_def`,
  `PaperLib.Real.sincDerivCovMatrix_apply`, `PaperLib.Real.isSymm_sincDerivCovMatrix`,
  `PaperLib.Real.isHermitian_sincDerivCovMatrix`,
  `PaperLib.Real.dotProduct_mulVec_sincDerivCovMatrix`,
  `PaperLib.Real.posSemidef_sincDerivCovMatrix`, `PaperLib.Real.posDef_sincDerivCovMatrix`,
  `PaperLib.Real.posDef_sincDerivCovMatrix_iff`: spectral representation, positive semidefiniteness,
  and injectivity characterization of strict positive definiteness for `sincDerivCovMatrix`.
* `PaperLib.Real.sin_div_mul_abs_le_abs_sin`, `PaperLib.Complex.abs_sin_re_le_norm_sin`,
  `PaperLib.Complex.norm_sin_le_cosh_im`, `PaperLib.Complex.norm_cos_le_cosh_im`,
  `PaperLib.Complex.one_lt_norm_sinc_I`: concave sine lower bound, horizontal-strip bounds, and
  off-axis imaginary growth.

## References

* F. Stenger, *Numerical Methods Based on Whittaker Cardinal, or Sinc Functions*,
  SIAM Review (1981), doi:10.1137/1023037.
* P. L. Butzer and R. L. Stens, *Sampling Theory for not Necessarily Band-Limited Functions:
  A Historical Overview*, SIAM Review (1992), doi:10.1137/1034002.
* F. Stenger, *Numerical Methods Based on Sinc and Analytic Functions*, Springer-Verlag,
  New York, 1993, doi:10.1007/978-1-4612-2706-9.
* B. Ya. Levin, *Lectures on Entire Functions*, American Mathematical Society,
  Providence, RI, 1996, doi:10.1090/mmono/150.
* K. B. Oldham, J. Myland, and J. Spanier, *An Atlas of Functions*, Springer, New York, 2008,
  doi:10.1007/978-0-387-48807-3.
* Louis Gass, *Variance of the number of zeros of dependent Gaussian trigonometric polynomials*,
  arXiv:2103.08002 (2021) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff Interval Matrix Nat Topology

namespace PaperLib.Complex

open _root_.Complex

/-! ### Definition, symmetry, and real compatibility -/

/-- The complex unnormalized sinc function, defined as `sin z / z` for `z ≠ 0` and `1` at `0`. -/
@[expose, pp_nodot]
noncomputable def sinc (z : ℂ) : ℂ :=
  if z = 0 then 1 else sin z / z

/-- Definitional unfolding of `PaperLib.Complex.sinc`. -/
theorem sinc_def (z : ℂ) : sinc z = if z = 0 then 1 else sin z / z :=
  rfl

/-- Value of `PaperLib.Complex.sinc` at `0`. -/
@[simp, grind =]
theorem sinc_zero : sinc 0 = 1 := by
  simp [sinc]

/-- Away from `0`, `PaperLib.Complex.sinc z` equals `Complex.sin z / z`. -/
@[grind =]
theorem sinc_of_ne_zero {z : ℂ} (hz : z ≠ 0) : sinc z = sin z / z := by
  simp [sinc, hz]

/-- `PaperLib.Complex.sinc` is an even function on `ℂ`. -/
@[simp]
theorem sinc_neg (z : ℂ) : sinc (-z) = sinc z := by
  by_cases hz : z = 0
  · simp [hz]
  · simp [sinc_of_ne_zero hz, sinc_of_ne_zero (neg_ne_zero.mpr hz)]

/-- On the real axis, `PaperLib.Complex.sinc` agrees with `Real.sinc`. -/
@[simp]
theorem sinc_ofReal (x : ℝ) : sinc (x : ℂ) = (_root_.Real.sinc x : ℂ) := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [sinc_of_ne_zero (ofReal_ne_zero.mpr hx), _root_.Real.sinc_of_ne_zero hx]
    push_cast
    rfl

/-! ### Power series and entireness -/

/-- Global Maclaurin series expansion of `PaperLib.Complex.sinc`:
`∑' n, (-1) ^ n * z ^ (2 * n) / (2 * n + 1)! = PaperLib.Complex.sinc z`. -/
theorem hasSum_sinc (z : ℂ) :
    HasSum (fun n : ℕ ↦ (-1) ^ n * z ^ (2 * n) / (Nat.factorial (2 * n + 1) : ℂ)) (sinc z) := by
  by_cases hz : z = 0
  · subst hz
    rw [sinc_zero]
    convert hasSum_single (0 : ℕ) (f := fun n : ℕ ↦
      (-1 : ℂ) ^ n * (0 : ℂ) ^ (2 * n) / (Nat.factorial (2 * n + 1) : ℂ)) (fun n hn ↦ by
        rw [zero_pow (by omega : 2 * n ≠ 0), mul_zero, zero_div])
    norm_num
  · rw [sinc_of_ne_zero hz]
    have hsin := (_root_.Complex.hasSum_sin z).div_const z
    refine hsin.congr_fun fun n ↦ ?_
    rw [pow_succ]
    field_simp [hz]

private noncomputable def sincCoeff : ℕ → ℂ :=
  fun m ↦ if Even m then (-1 : ℂ) ^ (m / 2) / (Nat.factorial (m + 1) : ℂ) else 0

private lemma hasFPowerSeriesOnBall_sinc :
    HasFPowerSeriesOnBall sinc (FormalMultilinearSeries.ofScalars ℂ sincCoeff) 0 ⊤ := by
  let p := FormalMultilinearSeries.ofScalars ℂ sincCoeff
  have hrad : p.radius = ⊤ := by
    refine FormalMultilinearSeries.radius_eq_top_of_summable_norm _ fun r ↦ ?_
    refine (_root_.Real.summable_pow_div_factorial r).of_nonneg_of_le
      (fun _ ↦ by positivity) fun m ↦ ?_
    simp only [p, FormalMultilinearSeries.ofScalars_norm, sincCoeff]
    split_ifs
    · have hle : (Nat.factorial m : ℝ) ≤ (Nat.factorial (m + 1) : ℝ) := by
        exact_mod_cast Nat.factorial_le (Nat.le_succ m)
      have hpos : (0 : ℝ) < Nat.factorial m := by positivity
      rw [norm_div, norm_pow, norm_neg, norm_one, one_pow, _root_.Complex.norm_natCast, one_div]
      calc (Nat.factorial (m + 1) : ℝ)⁻¹ * (r : ℝ) ^ m
          ≤ (Nat.factorial m : ℝ)⁻¹ * (r : ℝ) ^ m := by gcongr
        _ = (r : ℝ) ^ m / Nat.factorial m := by ring
    · simp only [norm_zero, zero_mul]
      positivity
  refine ⟨hrad ▸ le_rfl, WithTop.top_pos, fun {y} _ ↦ ?_⟩
  rw [zero_add]
  have hinj : Function.Injective (fun n : ℕ ↦ 2 * n) := fun a b hab ↦ by
    dsimp at hab
    omega
  have hsum_coeff : HasSum (fun m : ℕ ↦ sincCoeff m * y ^ m) (sinc y) := by
    refine (hinj.hasSum_iff (f := fun m : ℕ ↦ sincCoeff m * y ^ m) fun m hm ↦ ?_).mp ?_
    · have hodd : ¬ Even m := by
        rintro ⟨k, rfl⟩
        exact hm ⟨k, by ring⟩
      simp [sincCoeff, hodd]
    · refine (hasSum_sinc y).congr_fun fun n ↦ ?_
      simp [sincCoeff, Nat.mul_div_cancel_left _ (by omega : 0 < 2)]
      ring
  refine hsum_coeff.congr_fun fun m ↦ ?_
  simp [mul_comm]

/-- `PaperLib.Complex.sinc` is complex analytic at every point of `ℂ`. -/
@[fun_prop]
theorem analyticAt_sinc (z : ℂ) : AnalyticAt ℂ sinc z :=
  hasFPowerSeriesOnBall_sinc.analyticAt_of_mem (by simp)

/-- `PaperLib.Complex.sinc` is complex differentiable on all of `ℂ`. -/
@[fun_prop]
theorem differentiable_sinc : Differentiable ℂ sinc :=
  fun z ↦ (analyticAt_sinc z).differentiableAt

/-- `PaperLib.Complex.sinc` is continuous on all of `ℂ`. -/
@[fun_prop]
theorem continuous_sinc : Continuous sinc :=
  differentiable_sinc.continuous

/-! ### Complex strip sine and cosine bounds -/

/-- The imaginary part of `z` never decreases `‖Complex.sin z‖` below `|Real.sin z.re|`. -/
theorem abs_sin_re_le_norm_sin (z : ℂ) : |_root_.Real.sin z.re| ≤ ‖sin z‖ := by
  have hsq : _root_.Real.sin z.re ^ 2 ≤ ‖sin z‖ ^ 2 := by
    rw [_root_.Complex.sq_norm, _root_.Complex.sin_eq, _root_.Complex.normSq_apply]
    have hre : (sin (z.re : ℂ) * cosh (z.im : ℂ) +
        cos (z.re : ℂ) * sinh (z.im : ℂ) * I).re =
        _root_.Real.sin z.re * _root_.Real.cosh z.im := by
      simp [← _root_.Complex.ofReal_sin, ← _root_.Complex.ofReal_cos,
        ← _root_.Complex.ofReal_cosh, ← _root_.Complex.ofReal_sinh]
    rw [hre]
    have h1 : 1 ≤ _root_.Real.cosh z.im := _root_.Real.one_le_cosh z.im
    have h2 : |_root_.Real.sin z.re| ≤ |_root_.Real.sin z.re * _root_.Real.cosh z.im| := by
      rw [abs_mul, abs_of_pos (_root_.Real.cosh_pos z.im)]
      exact le_mul_of_one_le_right (abs_nonneg _) h1
    have h3 : _root_.Real.sin z.re ^ 2 ≤ (_root_.Real.sin z.re * _root_.Real.cosh z.im) ^ 2 :=
      sq_le_sq.mpr h2
    linarith [sq_nonneg ((sin (z.re : ℂ) * cosh (z.im : ℂ) +
      cos (z.re : ℂ) * sinh (z.im : ℂ) * I).im)]
  simpa [abs_of_nonneg (norm_nonneg _)] using sq_le_sq.mp hsq

/-- Upper bound `‖Complex.sin z‖ ≤ Real.cosh z.im` on every horizontal line. -/
theorem norm_sin_le_cosh_im (z : ℂ) : ‖sin z‖ ≤ _root_.Real.cosh z.im := by
  have hsq : ‖sin z‖ ^ 2 ≤ _root_.Real.cosh z.im ^ 2 := by
    rw [_root_.Complex.sq_norm, _root_.Complex.sin_eq, _root_.Complex.normSq_apply]
    have hre : (sin (z.re : ℂ) * cosh (z.im : ℂ) +
        cos (z.re : ℂ) * sinh (z.im : ℂ) * I).re =
        _root_.Real.sin z.re * _root_.Real.cosh z.im := by
      simp [← _root_.Complex.ofReal_sin, ← _root_.Complex.ofReal_cos,
        ← _root_.Complex.ofReal_cosh, ← _root_.Complex.ofReal_sinh]
    have him : (sin (z.re : ℂ) * cosh (z.im : ℂ) +
        cos (z.re : ℂ) * sinh (z.im : ℂ) * I).im =
        _root_.Real.cos z.re * _root_.Real.sinh z.im := by
      simp [← _root_.Complex.ofReal_sin, ← _root_.Complex.ofReal_cos,
        ← _root_.Complex.ofReal_cosh, ← _root_.Complex.ofReal_sinh]
    rw [hre, him]
    have htrig := _root_.Real.sin_sq_add_cos_sq z.re
    have hhyp := _root_.Real.cosh_sq_sub_sinh_sq z.im
    nlinarith [sq_nonneg (_root_.Real.cos z.re)]
  exact le_of_sq_le_sq hsq (_root_.Real.cosh_pos z.im).le

/-- Upper bound `‖Complex.cos z‖ ≤ Real.cosh z.im` on every horizontal line. -/
theorem norm_cos_le_cosh_im (z : ℂ) : ‖cos z‖ ≤ _root_.Real.cosh z.im := by
  have hsq : ‖cos z‖ ^ 2 ≤ _root_.Real.cosh z.im ^ 2 := by
    rw [_root_.Complex.sq_norm, _root_.Complex.cos_eq, _root_.Complex.normSq_apply]
    have hre : (cos (z.re : ℂ) * cosh (z.im : ℂ) -
        sin (z.re : ℂ) * sinh (z.im : ℂ) * I).re =
        _root_.Real.cos z.re * _root_.Real.cosh z.im := by
      simp [← _root_.Complex.ofReal_sin, ← _root_.Complex.ofReal_cos,
        ← _root_.Complex.ofReal_cosh, ← _root_.Complex.ofReal_sinh]
    have him : (cos (z.re : ℂ) * cosh (z.im : ℂ) -
        sin (z.re : ℂ) * sinh (z.im : ℂ) * I).im =
        -(_root_.Real.sin z.re * _root_.Real.sinh z.im) := by
      simp [← _root_.Complex.ofReal_sin, ← _root_.Complex.ofReal_cos,
        ← _root_.Complex.ofReal_cosh, ← _root_.Complex.ofReal_sinh]
    rw [hre, him]
    have htrig := _root_.Real.sin_sq_add_cos_sq z.re
    have hhyp := _root_.Real.cosh_sq_sub_sinh_sq z.im
    nlinarith [sq_nonneg (_root_.Real.sin z.re)]
  exact le_of_sq_le_sq hsq (_root_.Real.cosh_pos z.im).le

/-- Along the imaginary axis, `PaperLib.Complex.sinc` exceeds its real-axis bound `1`:
specifically, `1 < ‖PaperLib.Complex.sinc Complex.I‖`. -/
theorem one_lt_norm_sinc_I : 1 < ‖sinc I‖ := by
  rw [sinc_of_ne_zero I_ne_zero, show (I : ℂ) = ((1 : ℝ) : ℂ) * I by simp, sin_mul_I,
    ← ofReal_sinh, _root_.Complex.ofReal_one, one_mul, mul_div_cancel_right₀ _ I_ne_zero, norm_real,
    _root_.Real.norm_eq_abs, abs_of_pos (_root_.Real.sinh_pos_iff.mpr zero_lt_one),
    _root_.Real.sinh_eq]
  have h1 : (2.7 : ℝ) < _root_.Real.exp 1 := by linarith [_root_.Real.exp_one_gt_d9]
  have h2 : _root_.Real.exp (-1) < (1 / 2 : ℝ) := by
    rw [_root_.Real.exp_neg, one_div]
    exact inv_strictAnti₀ (by norm_num) (by linarith)
  linarith

end PaperLib.Complex

namespace PaperLib.Real

open _root_.Real

/-! ### Smoothness and exact Taylor derivatives of `Real.sinc` at `0` -/

/-- `Real.sinc` is $C^\infty$-smooth on all of `ℝ`. -/
@[fun_prop]
theorem contDiff_sinc : ContDiff ℝ ⊤ sinc := by
  have hcomp : (fun x : ℝ ↦ (PaperLib.Complex.sinc x).re) = sinc := by
    ext x
    simp
  rw [← hcomp]
  have hC : ContDiff ℂ ⊤ PaperLib.Complex.sinc :=
    contDiff_iff_contDiffAt.mpr fun z ↦ (PaperLib.Complex.analyticAt_sinc z).contDiffAt
  exact hC.real_of_complex

private noncomputable def realSincCoeff : ℕ → ℝ :=
  fun m ↦ if Even m then (-1 : ℝ) ^ (m / 2) / (Nat.factorial (m + 1) : ℝ) else 0

private lemma hasFPowerSeriesOnBall_real_sinc :
    HasFPowerSeriesOnBall sinc (FormalMultilinearSeries.ofScalars ℝ realSincCoeff) 0 ⊤ := by
  let p := FormalMultilinearSeries.ofScalars ℝ realSincCoeff
  have hrad : p.radius = ⊤ := by
    refine FormalMultilinearSeries.radius_eq_top_of_summable_norm _ fun r ↦ ?_
    refine (summable_pow_div_factorial r).of_nonneg_of_le (fun _ ↦ by positivity) fun m ↦ ?_
    simp only [p, FormalMultilinearSeries.ofScalars_norm, realSincCoeff]
    split_ifs
    · have hle : (Nat.factorial m : ℝ) ≤ (Nat.factorial (m + 1) : ℝ) := by
        exact_mod_cast Nat.factorial_le (Nat.le_succ m)
      have hpos : (0 : ℝ) < Nat.factorial m := by positivity
      rw [norm_div, norm_pow, norm_neg, norm_one, one_pow, norm_natCast, one_div]
      calc (Nat.factorial (m + 1) : ℝ)⁻¹ * (r : ℝ) ^ m
          ≤ (Nat.factorial m : ℝ)⁻¹ * (r : ℝ) ^ m := by gcongr
        _ = (r : ℝ) ^ m / Nat.factorial m := by ring
    · simp only [norm_zero, zero_mul]
      positivity
  refine ⟨hrad ▸ le_rfl, WithTop.top_pos, fun {y} _ ↦ ?_⟩
  rw [zero_add]
  have hC := PaperLib.Complex.hasSum_sinc (y : ℂ)
  have hR : HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ n * y ^ (2 * n) / (Nat.factorial (2 * n + 1) : ℝ))
      (sinc y) := by
    have h := hC.map _root_.Complex.reCLM _root_.Complex.reCLM.continuous
    refine h.congr_fun ?_ |>.trans ?_
    · intro n
      simp only [Function.comp_apply, _root_.Complex.reCLM_apply]
      norm_cast
    · simp
  have hinj : Function.Injective (fun n : ℕ ↦ 2 * n) := fun a b hab ↦ by
    dsimp at hab
    omega
  have hsum_coeff : HasSum (fun m : ℕ ↦ realSincCoeff m * y ^ m) (sinc y) := by
    refine (hinj.hasSum_iff (f := fun m : ℕ ↦ realSincCoeff m * y ^ m) fun m hm ↦ ?_).mp ?_
    · have hodd : ¬ Even m := by
        rintro ⟨k, rfl⟩
        exact hm ⟨k, by ring⟩
      simp [realSincCoeff, hodd]
    · refine hR.congr_fun fun n ↦ ?_
      simp [realSincCoeff, Nat.mul_div_cancel_left _ (by omega : 0 < 2)]
      ring
  refine hsum_coeff.congr_fun fun m ↦ ?_
  simp [mul_comm]

private lemma iteratedDeriv_real_sinc_zero (n : ℕ) :
    iteratedDeriv n sinc 0 = (Nat.factorial n : ℝ) * realSincCoeff n := by
  rw [iteratedDeriv_eq_iteratedFDeriv, ← hasFPowerSeriesOnBall_real_sinc.factorial_smul 1 n,
    FormalMultilinearSeries.ofScalars_apply_eq, one_pow, smul_eq_mul, mul_one, nsmul_eq_mul]

/-- Exact even-order Maclaurin derivatives of `Real.sinc` at `0`:
`iteratedDeriv (2 * k) Real.sinc 0 = (-1) ^ k / (2 * k + 1)`. -/
theorem iteratedDeriv_even_sinc_zero (k : ℕ) :
    iteratedDeriv (2 * k) sinc 0 = (-1 : ℝ) ^ k / (2 * k + 1 : ℝ) := by
  rw [iteratedDeriv_real_sinc_zero]
  simp only [realSincCoeff, even_two.mul_right, ↓reduceIte,
    Nat.mul_div_cancel_left _ (by omega : 0 < 2), Nat.factorial_succ]
  have hpos : (Nat.factorial (2 * k) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  push_cast
  field_simp [hpos]

/-- Exact odd-order Maclaurin derivatives of `Real.sinc` at `0` vanish. -/
theorem iteratedDeriv_odd_sinc_zero (k : ℕ) :
    iteratedDeriv (2 * k + 1) sinc 0 = 0 := by
  rw [iteratedDeriv_real_sinc_zero]
  have hodd : ¬ Even (2 * k + 1) := Nat.not_even_two_mul_add_one k
  simp [realSincCoeff, hodd]

/-- First derivative of `Real.sinc` at `0` vanishes. -/
theorem deriv_sinc_zero : deriv sinc 0 = 0 := by
  rw [← iteratedDeriv_one]
  exact iteratedDeriv_odd_sinc_zero 0

/-- Second derivative of `Real.sinc` at `0` equals `-1 / 3`. -/
theorem iteratedDeriv_two_sinc_zero : iteratedDeriv 2 sinc 0 = -1 / 3 := by
  rw [iteratedDeriv_even_sinc_zero 1]
  norm_num

/-- Third derivative of `Real.sinc` at `0` vanishes. -/
theorem iteratedDeriv_three_sinc_zero : iteratedDeriv 3 sinc 0 = 0 := by
  simpa using iteratedDeriv_odd_sinc_zero 1

/-- Fourth derivative of `Real.sinc` at `0` equals `1 / 5`. -/
theorem iteratedDeriv_four_sinc_zero : iteratedDeriv 4 sinc 0 = 1 / 5 := by
  rw [iteratedDeriv_even_sinc_zero 2]
  norm_num

/-- Fifth derivative of `Real.sinc` at `0` vanishes. -/
theorem iteratedDeriv_five_sinc_zero : iteratedDeriv 5 sinc 0 = 0 := by
  simpa using iteratedDeriv_odd_sinc_zero 2

/-- Sixth derivative of `Real.sinc` at `0` equals `-1 / 7`. -/
theorem iteratedDeriv_six_sinc_zero : iteratedDeriv 6 sinc 0 = -1 / 7 := by
  rw [iteratedDeriv_even_sinc_zero 3]
  norm_num

/-! ### Spectral integral representation and covariance matrix positive-definiteness -/

/-- Spectral cosine integral representation `Real.sinc x = 2⁻¹ * ∫ u in (-1)..1, cos (u * x)`. -/
theorem sinc_eq_half_integral_cos (x : ℝ) :
    sinc x = (2 : ℝ)⁻¹ * ∫ u in (-1 : ℝ)..1, cos (u * x) := by
  by_cases hx : x = 0
  · subst hx
    simp
    norm_num
  · rw [sinc_of_ne_zero hx]
    let F : ℝ → ℝ := fun u ↦ sin (u * x) / x
    have hderiv : ∀ u ∈ Set.uIcc (-1 : ℝ) 1, HasDerivAt F (cos (u * x)) u := fun u _ ↦ by
      have hd := (((hasDerivAt_id' u).mul_const x).sin).div_const x
      convert hd using 1
      field_simp [hx]
    have hint : IntervalIntegrable (fun u ↦ cos (u * x)) volume (-1) 1 :=
      Continuous.intervalIntegrable (by fun_prop) (-1) 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    simp only [F, one_mul, neg_one_mul, sin_neg]
    ring

private lemma integral_exp_I_mul (x : ℝ) :
    (2 : ℂ)⁻¹ * ∫ u in (-1 : ℝ)..1, _root_.Complex.exp (_root_.Complex.I * u * x) =
      (sinc x : ℂ) := by
  have heq : (fun u : ℝ ↦ _root_.Complex.exp (_root_.Complex.I * u * x)) =
      fun u : ℝ ↦ (cos (u * x) : ℂ) + _root_.Complex.I * (sin (u * x) : ℂ) := by
    ext u
    rw [show _root_.Complex.I * (u : ℂ) * (x : ℂ) = ((u * x : ℝ) : ℂ) * _root_.Complex.I by
        push_cast; ring,
      _root_.Complex.exp_mul_I]
    simp only [← _root_.Complex.ofReal_cos, ← _root_.Complex.ofReal_sin]
    ring
  rw [heq, intervalIntegral.integral_add
    ((by fun_prop : Continuous fun u : ℝ ↦ (cos (u * x) : ℂ)).intervalIntegrable _ _)
    ((by fun_prop : Continuous fun u : ℝ ↦
      _root_.Complex.I * (sin (u * x) : ℂ)).intervalIntegrable _ _)]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
    intervalIntegral.integral_ofReal]
  have hsin0 : ∫ u in (-1 : ℝ)..1, sin (u * x) = 0 := by
    by_cases hx : x = 0
    · subst hx; simp
    · let G : ℝ → ℝ := fun u ↦ -cos (u * x) / x
      have hd : ∀ u ∈ Set.uIcc (-1 : ℝ) 1, HasDerivAt G (sin (u * x)) u := fun u _ ↦ by
        have h := (((hasDerivAt_id' u).mul_const x).cos.neg).div_const x
        convert h using 1
        field_simp [hx]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((by fun_prop : Continuous fun u : ℝ ↦ sin (u * x)).intervalIntegrable _ _)]
      simp [G, cos_neg]
  rw [hsin0, _root_.Complex.ofReal_zero, mul_zero, add_zero, sinc_eq_half_integral_cos]
  push_cast
  ring

private lemma hasDerivAt_integral_pow_mul_exp (k : ℕ) (x₀ : ℝ) :
    HasDerivAt
      (fun y : ℝ ↦ ∫ u in (-1 : ℝ)..1,
        (_root_.Complex.I * u) ^ k * _root_.Complex.exp (_root_.Complex.I * u * y))
      (∫ u in (-1 : ℝ)..1,
        (_root_.Complex.I * u) ^ (k + 1) * _root_.Complex.exp (_root_.Complex.I * u * x₀)) x₀ := by
  let F : ℝ → ℝ → ℂ := fun y u ↦
    (_root_.Complex.I * u) ^ k * _root_.Complex.exp (_root_.Complex.I * u * y)
  let F' : ℝ → ℝ → ℂ := fun y u ↦
    (_root_.Complex.I * u) ^ (k + 1) * _root_.Complex.exp (_root_.Complex.I * u * y)
  have hF_meas : ∀ᶠ y in 𝓝 x₀, AEStronglyMeasurable (F y) (volume.restrict (Ι (-1) 1)) :=
    Eventually.of_forall fun y ↦ (by fun_prop : Continuous (F y)).aestronglyMeasurable
  have hF_int : IntervalIntegrable (F x₀) volume (-1) 1 :=
    (by fun_prop : Continuous (F x₀)).intervalIntegrable (-1) 1
  have hF'_meas : AEStronglyMeasurable (F' x₀) (volume.restrict (Ι (-1) 1)) :=
    (by fun_prop : Continuous (F' x₀)).aestronglyMeasurable
  have h_bound : ∀ᵐ u ∂volume, u ∈ Ι (-1 : ℝ) 1 → ∀ y ∈ Set.univ, ‖F' y u‖ ≤ (1 : ℝ) := by
    refine ae_of_all _ fun u hu y _ ↦ ?_
    rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hu
    have hu1 : |u| ≤ 1 := abs_le.mpr ⟨hu.1.le, hu.2⟩
    have hexp : ‖_root_.Complex.exp (_root_.Complex.I * u * y)‖ = 1 := by
      rw [show _root_.Complex.I * (u : ℂ) * (y : ℂ) = ((u * y : ℝ) : ℂ) * _root_.Complex.I by
        push_cast; ring]
      exact _root_.Complex.norm_exp_ofReal_mul_I (u * y)
    simp only [F', norm_mul, norm_pow, _root_.Complex.norm_I, one_mul, _root_.Complex.norm_real,
      norm_eq_abs, hexp, mul_one]
    exact pow_le_one₀ (abs_nonneg u) hu1
  have h_diff : ∀ᵐ u ∂volume, u ∈ Ι (-1 : ℝ) 1 → ∀ y ∈ Set.univ,
      HasDerivAt (fun t ↦ F t u) (F' y u) y := by
    refine ae_of_all _ fun u _ y _ ↦ ?_
    have hexp : HasDerivAt (fun t : ℝ ↦ _root_.Complex.exp (_root_.Complex.I * u * t))
        (_root_.Complex.exp (_root_.Complex.I * u * y) * (_root_.Complex.I * u)) y := by
      have hlin : HasDerivAt (fun t : ℝ ↦ _root_.Complex.I * (u : ℂ) * (t : ℂ))
          (_root_.Complex.I * u) y := by
        simpa using (_root_.Complex.ofRealCLM.hasDerivAt (x := y)).const_mul (_root_.Complex.I * u)
      simpa using hlin.cexp
    simpa [F, F', pow_succ, mul_assoc, mul_comm, mul_left_comm] using
      hexp.const_mul ((_root_.Complex.I * u) ^ k)
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    Filter.univ_mem hF_meas hF_int hF'_meas h_bound intervalIntegrable_const h_diff).2

private lemma iteratedDeriv_half_integral_exp (k : ℕ) (x : ℝ) :
    iteratedDeriv k sinc x =
      ((2 : ℂ)⁻¹ * ∫ u in (-1 : ℝ)..1,
        (_root_.Complex.I * u) ^ k * _root_.Complex.exp (_root_.Complex.I * u * x)).re := by
  let I : ℕ → ℝ → ℂ := fun m y ↦
    (2 : ℂ)⁻¹ * ∫ u in (-1 : ℝ)..1,
      (_root_.Complex.I * u) ^ m * _root_.Complex.exp (_root_.Complex.I * u * y)
  have hstep : ∀ m, deriv (I m) = I (m + 1) := fun m ↦ by
    ext y
    exact ((hasDerivAt_integral_pow_mul_exp m y).const_mul (2 : ℂ)⁻¹).deriv
  have hiter : ∀ n m, iteratedDeriv n (I m) = I (m + n) := by
    intro n
    induction n with
    | zero => intro m; simp
    | succ n ih =>
      intro m
      rw [iteratedDeriv_succ', hstep m, ih (m + 1), add_assoc, add_comm 1 n]
  have hI0 : (fun y : ℝ ↦ (sinc y : ℂ)) = I 0 := by
    ext y
    simp [I, integral_exp_I_mul]
  have hcomp : iteratedDeriv k (fun y : ℝ ↦ (sinc y : ℂ)) x =
      _root_.Complex.ofReal (iteratedDeriv k sinc x) := by
    clear hstep hiter hI0 I
    induction k generalizing x with
    | zero => simp
    | succ k ih =>
      conv_lhs => rw [iteratedDeriv_succ]
      conv_rhs => rw [iteratedDeriv_succ]
      have hdiff : DifferentiableAt ℝ (iteratedDeriv k sinc) x :=
        (contDiff_sinc.differentiable_iteratedDeriv k
          (WithTop.coe_lt_top (k : ℕ∞))).differentiableAt
      have hdC : HasDerivAt (fun y : ℝ ↦ _root_.Complex.ofReal (iteratedDeriv k sinc y))
          (_root_.Complex.ofReal (deriv (iteratedDeriv k sinc) x)) x :=
        _root_.Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hdiff.hasDerivAt
      have heq : (iteratedDeriv k fun t : ℝ ↦ (sinc t : ℂ)) =
          fun y : ℝ ↦ _root_.Complex.ofReal (iteratedDeriv k sinc y) := funext fun y ↦ ih y
      rw [heq, hdC.deriv]
  have hk := congrArg _root_.Complex.re (congrFun (hiter k 0) x)
  rw [zero_add, ← hI0, hcomp, _root_.Complex.ofReal_re] at hk
  exact hk

/-- Stationary sinc derivative-covariance matrix for an arbitrary index type `ι`, sample points
`t : ι → ℝ`, and derivative orders `a : ι → ℕ`, whose `(i, j)` entry is
`(-1) ^ (a j) * iteratedDeriv (a i + a j) Real.sinc (t i - t j)`, corresponding to
$\mathrm{Cov}(Y^{(a_i)}(t_i), Y^{(a_j)}(t_j))$ for a stationary process with covariance kernel
$r(s, u) = \mathrm{sinc}(s - u)$. -/
@[expose] noncomputable def sincDerivCovMatrix {ι : Type*} (t : ι → ℝ) (a : ι → ℕ) :
    _root_.Matrix ι ι ℝ :=
  _root_.Matrix.of fun i j ↦
    (-1 : ℝ) ^ (a j) * iteratedDeriv (a i + a j) _root_.Real.sinc (t i - t j)

/-- Definitional unfolding of `PaperLib.Real.sincDerivCovMatrix`. -/
theorem sincDerivCovMatrix_def {ι : Type*} (t : ι → ℝ) (a : ι → ℕ) :
    sincDerivCovMatrix t a = _root_.Matrix.of fun i j ↦
      (-1 : ℝ) ^ (a j) * iteratedDeriv (a i + a j) _root_.Real.sinc (t i - t j) :=
  rfl

/-- Component formula for `PaperLib.Real.sincDerivCovMatrix`. -/
@[simp, grind =]
theorem sincDerivCovMatrix_apply {ι : Type*} (t : ι → ℝ) (a : ι → ℕ) (i j : ι) :
    sincDerivCovMatrix t a i j =
      (-1 : ℝ) ^ (a j) * iteratedDeriv (a i + a j) _root_.Real.sinc (t i - t j) :=
  rfl

private lemma iteratedDeriv_sinc_neg (n : ℕ) (x : ℝ) :
    iteratedDeriv n sinc (-x) = (-1 : ℝ) ^ n * iteratedDeriv n sinc x := by
  have heven : (fun t ↦ sinc (-t)) = sinc := funext sinc_neg
  have h := iteratedDeriv_comp_neg n sinc (-x)
  rw [heven, neg_neg, smul_eq_mul] at h
  exact h

/-- `PaperLib.Real.sincDerivCovMatrix t a` is symmetric for every `t` and `a`. -/
theorem isSymm_sincDerivCovMatrix {ι : Type*} (t : ι → ℝ) (a : ι → ℕ) :
    (sincDerivCovMatrix t a).IsSymm := by
  ext i j
  simp only [_root_.Matrix.transpose_apply, sincDerivCovMatrix_apply]
  have hneg : t j - t i = -(t i - t j) := by ring
  rw [hneg, iteratedDeriv_sinc_neg, add_comm (a j) (a i), ← mul_assoc, ← pow_add]
  have hpow : (-1 : ℝ) ^ (a i + (a i + a j)) = (-1 : ℝ) ^ (a j) := by
    rw [show a i + (a i + a j) = 2 * a i + a j by ring, pow_add, pow_mul]
    simp
  rw [hpow]

/-- `PaperLib.Real.sincDerivCovMatrix t a` is Hermitian for every `t` and `a`. -/
theorem isHermitian_sincDerivCovMatrix {ι : Type*} (t : ι → ℝ) (a : ι → ℕ) :
    (sincDerivCovMatrix t a).IsHermitian := by
  rw [_root_.Matrix.IsHermitian, _root_.Matrix.conjTranspose_eq_transpose_of_trivial]
  exact isSymm_sincDerivCovMatrix t a

/-- Exact spectral integral representation of the quadratic form of
`PaperLib.Real.sincDerivCovMatrix t a` for any finite index type `ι`. -/
theorem dotProduct_mulVec_sincDerivCovMatrix {ι : Type*} [Fintype ι]
    (t : ι → ℝ) (a : ι → ℕ) (v : ι → ℝ) :
    star v ⬝ᵥ (sincDerivCovMatrix t a *ᵥ v) =
      (2 : ℝ)⁻¹ * ∫ u in (-1 : ℝ)..1,
        ‖∑ i : ι, (v i : ℂ) * (_root_.Complex.I * u) ^ (a i) *
          _root_.Complex.exp (_root_.Complex.I * u * t i)‖ ^ 2 := by
  let ψ : ι → ℝ → ℂ := fun i u ↦
    (v i : ℂ) * (_root_.Complex.I * u) ^ (a i) * _root_.Complex.exp (_root_.Complex.I * u * t i)
  have hterm : ∀ i j : ι, ∀ u : ℝ,
      (ψ i u * star (ψ j u)).re =
        (v i * v j) * ((-1 : ℝ) ^ (a j) *
          ((_root_.Complex.I * u) ^ (a i + a j) *
            _root_.Complex.exp (_root_.Complex.I * u * (t i - t j))).re) := by
    intro i j u
    have hconj_exp : star (_root_.Complex.exp (_root_.Complex.I * u * t j)) =
        _root_.Complex.exp (-_root_.Complex.I * u * t j) := by
      rw [_root_.Complex.star_def, ← _root_.Complex.exp_conj]
      congr 1
      simp [map_mul]
    have hmul : ψ i u * star (ψ j u) =
        ((v i * v j : ℝ) : ℂ) * (((-1 : ℝ) ^ (a j) : ℝ) : ℂ) *
          ((_root_.Complex.I * u) ^ (a i + a j) *
            _root_.Complex.exp (_root_.Complex.I * u * (t i - t j))) := by
      simp only [ψ, star_mul, star_pow, _root_.Complex.star_def, _root_.Complex.conj_ofReal,
        _root_.Complex.conj_I]
      rw [← _root_.Complex.star_def, hconj_exp, mul_pow, pow_add,
        show (u : ℂ) * -_root_.Complex.I = (-1 : ℂ) * (_root_.Complex.I * u) by ring, mul_pow,
        show _root_.Complex.I * (u : ℂ) * ((t i : ℂ) - (t j : ℂ)) =
          _root_.Complex.I * u * t i + (-_root_.Complex.I * u * t j) by ring,
        _root_.Complex.exp_add]
      push_cast
      ring
    rw [hmul, ← _root_.Complex.ofReal_mul, _root_.Complex.re_ofReal_mul]
    ring
  have hnormSq : ∀ u : ℝ,
      ‖∑ i : ι, ψ i u‖ ^ 2 =
        ∑ i : ι, ∑ j : ι,
          (v i * v j) * ((-1 : ℝ) ^ (a j) *
            ((_root_.Complex.I * u) ^ (a i + a j) *
              _root_.Complex.exp (_root_.Complex.I * u * (t i - t j))).re) := by
    intro u
    rw [_root_.Complex.sq_norm,
      ← _root_.Complex.ofReal_re (_root_.Complex.normSq (∑ i : ι, ψ i u)),
      ← _root_.Complex.mul_conj, mul_comm]
    simp only [Finset.sum_mul, map_sum, Finset.mul_sum, _root_.Complex.re_sum,
      ← _root_.Complex.star_def]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_comm]
    exact hterm i j u
  change star v ⬝ᵥ (sincDerivCovMatrix t a *ᵥ v) =
    (2 : ℝ)⁻¹ * ∫ u in (-1 : ℝ)..1, ‖∑ i : ι, ψ i u‖ ^ 2
  simp_rw [hnormSq]
  have hint : ∀ i j : ι, IntervalIntegrable
      (fun u : ℝ ↦ (v i * v j) * ((-1 : ℝ) ^ (a j) *
        ((_root_.Complex.I * u) ^ (a i + a j) *
          _root_.Complex.exp (_root_.Complex.I * u * (t i - t j))).re)) volume (-1) 1 := fun i j ↦
    (by fun_prop : Continuous _).intervalIntegrable _ _
  have hint_outer : ∀ i : ι, IntervalIntegrable (fun u : ℝ ↦ ∑ j : ι,
      (v i * v j) * ((-1 : ℝ) ^ (a j) *
        ((_root_.Complex.I * u) ^ (a i + a j) *
          _root_.Complex.exp (_root_.Complex.I * u * (t i - t j))).re)) volume (-1) 1 := fun i ↦
    (by fun_prop : Continuous _).intervalIntegrable _ _
  rw [intervalIntegral.integral_finsetSum fun i _ ↦ hint_outer i]
  simp_rw [intervalIntegral.integral_finsetSum fun j _ ↦ hint _ j,
    intervalIntegral.integral_const_mul, Finset.mul_sum]
  have hid : ∀ i j : ι,
      (2 : ℝ)⁻¹ * ((v i * v j) * ((-1 : ℝ) ^ (a j) *
        ∫ u in (-1 : ℝ)..1, ((_root_.Complex.I * u) ^ (a i + a j) *
          _root_.Complex.exp (_root_.Complex.I * u * (t i - t j))).re)) =
        v i * (sincDerivCovMatrix t a i j * v j) := by
    intro i j
    have hreC : ∫ u in (-1 : ℝ)..1, ((_root_.Complex.I * u) ^ (a i + a j) *
          _root_.Complex.exp (_root_.Complex.I * u * (t i - t j))).re =
        (∫ u in (-1 : ℝ)..1, (_root_.Complex.I * u) ^ (a i + a j) *
          _root_.Complex.exp (_root_.Complex.I * u * (t i - t j))).re := by
      have hcont_c : Continuous fun u : ℝ ↦ (_root_.Complex.I * u) ^ (a i + a j) *
          _root_.Complex.exp (_root_.Complex.I * u * (t i - t j)) := by fun_prop
      simpa only [_root_.Complex.reCLM_apply] using _root_.Complex.reCLM.intervalIntegral_comp_comm
        (hcont_c.intervalIntegrable (-1) 1 : IntervalIntegrable _ volume (-1) 1)
    have hcast : (fun u : ℝ ↦ (_root_.Complex.I * u) ^ (a i + a j) *
        _root_.Complex.exp (_root_.Complex.I * u * (t i - t j))) =
        fun u : ℝ ↦ (_root_.Complex.I * u) ^ (a i + a j) *
          _root_.Complex.exp (_root_.Complex.I * u * ((t i - t j : ℝ) : ℂ)) := by
      ext u
      push_cast
      rfl
    have h2 : (2 : ℝ)⁻¹ * (∫ u in (-1 : ℝ)..1, (_root_.Complex.I * u) ^ (a i + a j) *
          _root_.Complex.exp (_root_.Complex.I * u * (t i - t j))).re =
        iteratedDeriv (a i + a j) sinc (t i - t j) := by
      rw [hcast, iteratedDeriv_half_integral_exp,
        ← _root_.Complex.re_ofReal_mul (2 : ℝ)⁻¹]
      simp only [_root_.Complex.ofReal_inv, _root_.Complex.ofReal_ofNat]
    calc
      (2 : ℝ)⁻¹ * ((v i * v j) * ((-1 : ℝ) ^ (a j) *
          ∫ u in (-1 : ℝ)..1, ((_root_.Complex.I * u) ^ (a i + a j) *
            _root_.Complex.exp (_root_.Complex.I * u * (t i - t j))).re))
          = (v i * v j) * ((-1 : ℝ) ^ (a j) * ((2 : ℝ)⁻¹ *
              (∫ u in (-1 : ℝ)..1, (_root_.Complex.I * u) ^ (a i + a j) *
                _root_.Complex.exp (_root_.Complex.I * u * (t i - t j))).re)) := by
            rw [hreC]
            ring
      _ = (v i * v j) *
            ((-1 : ℝ) ^ (a j) * iteratedDeriv (a i + a j) sinc (t i - t j)) := by
            rw [h2]
      _ = v i * (sincDerivCovMatrix t a i j * v j) := by
            simp only [sincDerivCovMatrix_apply]
            ring
  simp_rw [hid]
  simp [dotProduct, _root_.Matrix.mulVec, Finset.mul_sum]

private lemma finsupp_sum_sincDerivCovMatrix_eq {ι : Type*} (t : ι → ℝ) (a : ι → ℕ)
    (x : ι →₀ ℝ) :
    (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * sincDerivCovMatrix t a i j * xj) =
      star (fun i : x.support ↦ x i.val) ⬝ᵥ
        (sincDerivCovMatrix (fun i : x.support ↦ t i.val) (fun i : x.support ↦ a i.val) *ᵥ
          fun i : x.support ↦ x i.val) := by
  simp only [Finsupp.sum, dotProduct, _root_.Matrix.mulVec, star_trivial,
    sincDerivCovMatrix_apply]
  rw [← Finset.sum_coe_sort x.support]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_coe_sort x.support, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- For every index type `ι`, points `t : ι → ℝ`, and derivative orders `a : ι → ℕ`,
`PaperLib.Real.sincDerivCovMatrix t a` is positive semidefinite. -/
theorem posSemidef_sincDerivCovMatrix {ι : Type*} (t : ι → ℝ) (a : ι → ℕ) :
    (sincDerivCovMatrix t a).PosSemidef := by
  refine ⟨isHermitian_sincDerivCovMatrix t a, fun x ↦ ?_⟩
  rw [finsupp_sum_sincDerivCovMatrix_eq, dotProduct_mulVec_sincDerivCovMatrix]
  exact mul_nonneg (by positivity)
    (intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _)

private lemma tendsto_finset_sum_zero {α : Type*} (s : Finset α) (f : α → ℝ → ℝ)
    (h : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 0)) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert b s hb ih =>
    simp_rw [Finset.sum_insert hb]
    simpa using (h b (Finset.mem_insert_self b s)).add
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

/-- For any index type `ι`, points `t : ι → ℝ`, and derivative orders `a : ι → ℕ`, if
`i ↦ (t i, a i)` is injective, then `PaperLib.Real.sincDerivCovMatrix t a` is strictly positive
definite. -/
theorem posDef_sincDerivCovMatrix {ι : Type*} {t : ι → ℝ} {a : ι → ℕ}
    (ht : Function.Injective fun i ↦ (t i, a i)) :
    (sincDerivCovMatrix t a).PosDef := by
  classical
  refine ⟨isHermitian_sincDerivCovMatrix t a, fun x hx ↦ ?_⟩
  rw [finsupp_sum_sincDerivCovMatrix_eq, dotProduct_mulVec_sincDerivCovMatrix]
  let G : ℂ → ℂ := fun z ↦ ∑ i : x.support,
    (x i.val : ℂ) * (_root_.Complex.I * z) ^ (a i.val) *
      _root_.Complex.exp (_root_.Complex.I * z * t i.val)
  have hcont : Continuous fun u : ℝ ↦ ‖G (u : ℂ)‖ ^ 2 := by fun_prop
  refine mul_pos (by norm_num) ?_
  by_contra hnot
  have hG_Ioo : ∀ u ∈ Set.Ioo (-1 : ℝ) 1, G (u : ℂ) = 0 := by
    intro u hu
    by_contra hGu
    exact hnot (intervalIntegral.integral_pos (by norm_num) hcont.continuousOn
      (fun _ _ ↦ sq_nonneg _)
      ⟨u, ⟨hu.1.le, hu.2.le⟩, sq_pos_iff.mpr (norm_ne_zero_iff.mpr hGu)⟩)
  have hG_diff : Differentiable ℂ G := by
    refine Differentiable.fun_sum fun i _ ↦ ?_
    exact ((differentiable_const _).mul
      ((differentiable_id.const_mul _root_.Complex.I).pow _)).mul
      ((differentiable_id.const_mul _root_.Complex.I |>.mul_const _).cexp)
  have hG_ana : AnalyticOnNhd ℂ G Set.univ := fun z _ ↦ hG_diff.analyticAt z
  have hG_freq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), G z = 0 := by
    let seq : ℕ → ℂ := fun n ↦ ((1 / (n + 2 : ℝ) : ℝ) : ℂ)
    have hseq_ne : ∀ n : ℕ, seq n ≠ 0 := fun n ↦
      _root_.Complex.ofReal_ne_zero.mpr (div_ne_zero one_ne_zero (by positivity))
    have hseq_tend : Tendsto seq atTop (𝓝[≠] (0 : ℂ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Eventually.of_forall hseq_ne⟩
      have hR : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 (0 : ℝ)) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hC := _root_.Complex.continuous_ofReal.continuousAt.tendsto.comp hR
      simpa [seq, Function.comp_def] using hC
    refine hseq_tend.frequently (Eventually.of_forall fun n ↦ ?_).frequently
    refine hG_Ioo (1 / (n + 2 : ℝ)) ⟨by
      have hpos : (0 : ℝ) < 1 / (n + 2 : ℝ) := by positivity
      linarith, ?_⟩
    rw [div_lt_one (by positivity)]
    linarith
  have hG_zero : ∀ z : ℂ, G z = 0 := fun z ↦
    hG_ana.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ
      (Set.mem_univ 0) hG_freq (Set.mem_univ z)
  have hsum_real : ∀ s : ℝ,
      ∑ i : x.support, x i.val * s ^ (a i.val) * _root_.Real.exp (s * t i.val) = 0 := by
    intro s
    have hz := congrArg _root_.Complex.re (hG_zero (-_root_.Complex.I * (s : ℂ)))
    have hcast : G (-_root_.Complex.I * (s : ℂ)) =
        ((∑ i : x.support, x i.val * s ^ (a i.val) * _root_.Real.exp (s * t i.val) : ℝ) : ℂ) := by
      simp only [G, _root_.Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hIz : _root_.Complex.I * (-_root_.Complex.I * (s : ℂ)) = (s : ℂ) := by
        rw [← mul_assoc, mul_neg, _root_.Complex.I_mul_I, neg_neg, one_mul]
      rw [hIz, ← _root_.Complex.ofReal_pow, ← _root_.Complex.ofReal_mul _ (s ^ a i.val),
        ← _root_.Complex.ofReal_mul s (t i.val), ← _root_.Complex.ofReal_exp,
        ← _root_.Complex.ofReal_mul]
    rw [hcast, _root_.Complex.ofReal_re] at hz
    exact hz
  have hsupp_ne : x.support.Nonempty := Finsupp.support_nonempty_iff.mpr hx
  have huniv_ne : (Finset.univ : Finset x.support).Nonempty :=
    let ⟨i_init, hi_init⟩ := hsupp_ne
    ⟨⟨i_init, hi_init⟩, Finset.mem_univ _⟩
  obtain ⟨i₁, -, hi₁⟩ := Finset.exists_max_image (Finset.univ : Finset x.support)
    (fun i ↦ t i.val) huniv_ne
  let S_top : Finset x.support := Finset.univ.filter fun i ↦ t i.val = t i₁.val
  have htop_ne : S_top.Nonempty := ⟨i₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  obtain ⟨i₀, hi₀_mem, hi₀⟩ := Finset.exists_max_image S_top (fun i ↦ a i.val) htop_ne
  have htop_eq : t i₀.val = t i₁.val := (Finset.mem_filter.mp hi₀_mem).2
  have hlt : ∀ i : x.support, i ≠ i₀ →
      t i.val < t i₀.val ∨ (t i.val = t i₀.val ∧ a i.val < a i₀.val) := by
    intro i hine
    have htle : t i.val ≤ t i₀.val := htop_eq ▸ hi₁ i (Finset.mem_univ i)
    rcases htle.lt_or_eq with hlt_t | heq_t
    · exact Or.inl hlt_t
    · refine Or.inr ⟨heq_t, ?_⟩
      have hi_top : i ∈ S_top := Finset.mem_filter.mpr ⟨Finset.mem_univ i, heq_t.trans htop_eq⟩
      have hale : a i.val ≤ a i₀.val := hi₀ i hi_top
      refine lt_of_le_of_ne hale fun heq_a ↦ hine ?_
      apply Subtype.ext
      exact ht (Prod.ext heq_t heq_a)
  have htail_tend : ∀ i ∈ Finset.univ.erase i₀,
      Tendsto (fun s : ℝ ↦ x i.val * (s ^ (a i.val) / s ^ (a i₀.val)) *
        _root_.Real.exp (s * (t i.val - t i₀.val))) atTop (𝓝 (0 : ℝ)) := by
    intro i hi
    have hine : i ≠ i₀ := Finset.ne_of_mem_erase hi
    have hcore : Tendsto (fun s : ℝ ↦ (s ^ (a i.val) / s ^ (a i₀.val)) *
        _root_.Real.exp (s * (t i.val - t i₀.val))) atTop (𝓝 (0 : ℝ)) := by
      rcases hlt i hine with hlt_t | ⟨heq_t, hlt_a⟩
      · have hδ : 0 < t i₀.val - t i.val := sub_pos.mpr hlt_t
        let δ : ℝ := t i₀.val - t i.val
        have hexp_u : Tendsto (fun s : ℝ ↦ (δ * s) ^ (a i.val) * _root_.Real.exp (-(δ * s)))
            atTop (𝓝 0) :=
          (_root_.Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (a i.val)).comp
            (tendsto_id.const_mul_atTop hδ)
        have hexp_tend : Tendsto (fun s : ℝ ↦
            s ^ (a i.val) * _root_.Real.exp (-δ * s)) atTop (𝓝 0) := by
          have hmul := hexp_u.const_mul (δ⁻¹ ^ (a i.val))
          rw [mul_zero] at hmul
          refine hmul.congr fun s ↦ ?_
          simp only [mul_pow, neg_mul]
          rw [← mul_assoc (δ⁻¹ ^ a i.val), ← mul_assoc (δ⁻¹ ^ a i.val), ← mul_pow,
            inv_mul_cancel₀ hδ.ne', one_pow, one_mul]
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp_tend ?_ ?_
        · filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs
          positivity
        · filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs
          have hpow_ge : (1 : ℝ) ≤ s ^ (a i₀.val) := one_le_pow₀ hs
          have hdiv_le : s ^ (a i.val) / s ^ (a i₀.val) ≤ s ^ (a i.val) :=
            div_le_self (by positivity) hpow_ge
          calc (s ^ (a i.val) / s ^ (a i₀.val)) * _root_.Real.exp (s * (t i.val - t i₀.val))
              ≤ s ^ (a i.val) * _root_.Real.exp (s * (t i.val - t i₀.val)) := by gcongr
            _ = s ^ (a i.val) * _root_.Real.exp (-δ * s) := by
                congr 2
                dsimp only [δ]
                ring
      · have hdiff : 0 < a i₀.val - a i.val := Nat.sub_pos_of_lt hlt_a
        have hpow_tend : Tendsto (fun s : ℝ ↦ (s ^ (a i₀.val - a i.val))⁻¹) atTop (𝓝 0) :=
          (tendsto_pow_atTop hdiff.ne').inv_tendsto_atTop
        refine hpow_tend.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
        rw [heq_t, sub_self, mul_zero, _root_.Real.exp_zero, mul_one]
        have hsplit : a i₀.val = a i.val + (a i₀.val - a i.val) := (Nat.add_sub_of_le hlt_a.le).symm
        conv_rhs => rw [hsplit, pow_add]
        have hpne : s ^ (a i.val) ≠ 0 := pow_ne_zero _ hs.ne'
        have hdne : s ^ (a i₀.val - a i.val) ≠ 0 := pow_ne_zero _ hs.ne'
        field_simp [hpne, hdne]
    simpa [mul_assoc] using hcore.const_mul (x i.val)
  have hsum_tend : Tendsto (fun s : ℝ ↦ x i₀.val + ∑ i ∈ Finset.univ.erase i₀,
      x i.val * (s ^ (a i.val) / s ^ (a i₀.val)) *
        _root_.Real.exp (s * (t i.val - t i₀.val))) atTop (𝓝 (x i₀.val)) := by
    have hfin := tendsto_finset_sum_zero (Finset.univ.erase i₀) _ htail_tend
    simpa using tendsto_const_nhds.add hfin
  have hev_zero : ∀ᶠ s : ℝ in atTop,
      x i₀.val + ∑ i ∈ Finset.univ.erase i₀,
        x i.val * (s ^ (a i.val) / s ^ (a i₀.val)) *
          _root_.Real.exp (s * (t i.val - t i₀.val)) = 0 := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    have hden_ne : s ^ (a i₀.val) * _root_.Real.exp (s * t i₀.val) ≠ 0 := by positivity
    have hdiv : (∑ i : x.support, x i.val * s ^ (a i.val) * _root_.Real.exp (s * t i.val)) /
        (s ^ (a i₀.val) * _root_.Real.exp (s * t i₀.val)) = 0 := by
      rw [hsum_real s, zero_div]
    rw [← hdiv, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), add_div, Finset.sum_div]
    congr 1
    · field_simp [hden_ne]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [show s * (t i.val - t i₀.val) = s * t i.val - s * t i₀.val by ring,
        _root_.Real.exp_sub]
      field_simp [hden_ne]
  have hx0 : x i₀.val = 0 :=
    tendsto_nhds_unique hsum_tend (tendsto_const_nhds.congr' (hev_zero.mono fun _ h ↦ h.symm))
  exact Finsupp.mem_support_iff.mp i₀.property hx0

/-- Characterization of strict positive definiteness for `PaperLib.Real.sincDerivCovMatrix`:
`sincDerivCovMatrix t a` is strictly positive definite if and only if `i ↦ (t i, a i)` is
injective. -/
theorem posDef_sincDerivCovMatrix_iff {ι : Type*} (t : ι → ℝ) (a : ι → ℕ) :
    (sincDerivCovMatrix t a).PosDef ↔ Function.Injective fun i ↦ (t i, a i) := by
  refine ⟨fun hpos i j hij ↦ ?_, posDef_sincDerivCovMatrix⟩
  by_contra hij_ne
  let e : Fin 2 → ι := ![i, j]
  have he_inj : Function.Injective e := by
    intro p q hpq
    fin_cases p <;> fin_cases q
    · rfl
    · simp only [e] at hpq
      exact absurd hpq hij_ne
    · simp only [e] at hpq
      exact absurd hpq.symm hij_ne
    · rfl
  have hsub : (sincDerivCovMatrix (t ∘ e) (a ∘ e)).PosDef := by
    have hs := hpos.submatrix he_inj
    convert hs using 1
    ext p q
    simp [sincDerivCovMatrix_apply]
  let v : Fin 2 → ℝ := ![1, -1]
  have hv : v ≠ 0 := by
    intro h0
    have := congrFun h0 0
    simp [v] at this
  have hlt := hsub.dotProduct_mulVec_pos hv
  rw [dotProduct_mulVec_sincDerivCovMatrix] at hlt
  have hta : t i = t j ∧ a i = a j := Prod.ext_iff.mp hij
  have hzero : ∀ u : ℝ,
      (∑ k : Fin 2, (v k : ℂ) * (_root_.Complex.I * u) ^ ((a ∘ e) k) *
        _root_.Complex.exp (_root_.Complex.I * u * (t ∘ e) k)) = 0 := fun u ↦ by
    rw [Fin.sum_univ_two]
    simp [v, e, hta.1, hta.2]
  simp_rw [hzero] at hlt
  simp at hlt

example : (sincDerivCovMatrix (![0, 1, 0, 1] : Fin 4 → ℝ) ![0, 0, 1, 1]).PosDef := by
  refine posDef_sincDerivCovMatrix fun p q hpq ↦ ?_
  fin_cases p <;> fin_cases q <;> simp at hpq ⊢

example : ¬ (sincDerivCovMatrix (![0, 0] : Fin 2 → ℝ) ![0, 0]).PosDef := by
  rw [posDef_sincDerivCovMatrix_iff]
  intro hinj
  have h01 : (0 : Fin 2) = 1 := hinj rfl
  exact absurd h01 (by decide)

/-! ### Real strip sine estimate -/

private lemma mul_cos_sub_sin_neg_of_mem_Ioo {x : ℝ} (hx : x ∈ Set.Ioo 0 _root_.Real.pi) :
    x * cos x - sin x < 0 := by
  let h : ℝ → ℝ := fun y ↦ y * cos y - sin y
  have hcont : ContinuousOn h (Set.Icc 0 _root_.Real.pi) := by fun_prop
  have hderiv : ∀ y ∈ interior (Set.Icc 0 _root_.Real.pi), deriv h y < 0 := by
    intro y hy
    rw [interior_Icc] at hy
    have hd1 : HasDerivAt (fun t ↦ t * cos t) (1 * cos y + y * (-sin y)) y :=
      (hasDerivAt_id' y).mul (hasDerivAt_cos y)
    have hd : HasDerivAt h (-y * sin y) y := by
      convert hd1.sub (hasDerivAt_sin y) using 1
      ring
    rw [hd.deriv]
    have hsin : 0 < sin y := sin_pos_of_pos_of_lt_pi hy.1 hy.2
    nlinarith [hy.1]
  have hanti : StrictAntiOn h (Set.Icc 0 _root_.Real.pi) :=
    strictAntiOn_of_deriv_neg (convex_Icc 0 _root_.Real.pi) hcont hderiv
  have h0 : h 0 = 0 := by simp [h]
  simpa [h, h0] using hanti (Set.left_mem_Icc.mpr pi_pos.le) ⟨hx.1.le, hx.2.le⟩ hx.1

private lemma antitoneOn_real_sinc_Icc : AntitoneOn sinc (Set.Icc 0 _root_.Real.pi) := by
  refine (strictAntiOn_of_deriv_neg (convex_Icc 0 _root_.Real.pi)
    contDiff_sinc.continuous.continuousOn ?_).antitoneOn
  intro x hx
  rw [interior_Icc] at hx
  have hxne : x ≠ 0 := hx.1.ne'
  have hdsinc : HasDerivAt sinc ((x * cos x - sin x) / x ^ 2) x := by
    have hev : (fun t ↦ sin t / t) =ᶠ[𝓝 x] sinc := by
      filter_upwards [eventually_ne_nhds hxne] with t ht
      exact (sinc_of_ne_zero ht).symm
    have hdq : HasDerivAt (fun t ↦ sin t / t) ((cos x * x - sin x * 1) / x ^ 2) x :=
      (hasDerivAt_sin x).div (hasDerivAt_id' x) hxne
    refine (hdq.congr_of_eventuallyEq hev.symm).congr_deriv ?_
    ring
  rw [hdsinc.deriv]
  exact div_neg_of_neg_of_pos (mul_cos_sub_sin_neg_of_mem_Ioo hx) (sq_pos_of_ne_zero hxne)

/-- Concave lower bound `(_root_.Real.sin c / c) * |x| ≤ |_root_.Real.sin x|` for `0 < c ≤ π` and
`|x| ≤ c`. -/
theorem sin_div_mul_abs_le_abs_sin {c x : ℝ} (hc₀ : 0 < c) (hcπ : c ≤ _root_.Real.pi)
    (hx : |x| ≤ c) : (_root_.Real.sin c / c) * |x| ≤ |_root_.Real.sin x| := by
  wlog hx₀ : 0 ≤ x
  · simpa using this hc₀ hcπ (by rwa [abs_neg]) (neg_nonneg.mpr (le_of_not_ge hx₀))
  rw [abs_of_nonneg hx₀] at hx ⊢
  have hsin_nonneg : 0 ≤ sin x := sin_nonneg_of_nonneg_of_le_pi hx₀ (hx.trans hcπ)
  rw [abs_of_nonneg hsin_nonneg]
  rcases eq_or_lt_of_le hx₀ with rfl | hx_pos
  · simp
  · have hle_sinc : sinc c ≤ sinc x :=
      antitoneOn_real_sinc_Icc ⟨hx_pos.le, hx.trans hcπ⟩ ⟨hc₀.le, hcπ⟩ hx
    rw [sinc_of_ne_zero hc₀.ne', sinc_of_ne_zero hx_pos.ne'] at hle_sinc
    exact (le_div_iff₀ hx_pos).mp hle_sinc

end PaperLib.Real
