module

public import PaperLib.Analysis.SpecialFunctions.Mehler

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Complex and Real Imaginary Error Functions

This module defines the complex imaginary error function `Complex.erfi z = -I * Complex.erf (I * z)`
and the real imaginary error function `Real.erfi x = (2 / √π) * ∫ t in 0..x, exp (t ^ 2)`,
establishes their basic symmetries, derivatives, entireness, $C^\infty$-smoothness, global
Maclaurin series, Schwarz reflection, path and segment integral representations, and real-axis
compatibility, and proves monotonicity, linear and quadratic-exponential growth bounds, limits at
$\pm\infty$, and strict unit-disk boundedness along the imaginary axis.

## Main declarations

* `Complex.erfi`, `Complex.erfi_def`, `Complex.erf_I_mul`, `Complex.erfi_I_mul`,
  `Complex.erfi_zero`, `Complex.erfi_neg`: definition, imaginary-rotation identities with
  `Complex.erf`, origin value, and oddness on `ℂ`.
* `Complex.hasDerivAt_erfi`, `Complex.deriv_erfi`, `Complex.differentiable_erfi`,
  `Complex.analyticAt_erfi`, `Complex.analyticOnNhd_erfi`, `Complex.continuous_erfi`: complex
  derivative `(2 / √π) * exp (z ^ 2)` and entireness on `ℂ`.
* `Complex.hasSum_erfi`, `Complex.erfi_conj`, `Complex.erfi_conj_re`: global Maclaurin series
  with positive coefficients and Schwarz reflection identities.
* `Complex.erfi_sub_erfi_eq_integral_of_hasDerivAt`, `Complex.erfi_eq_integral_segment`: path and
  segment integral representations of `Complex.erfi`.
* `Real.erfi`, `Real.erfi_def`, `Real.erfi_zero`, `Real.erfi_neg`, `Real.hasStrictDerivAt_erfi`,
  `Real.hasDerivAt_erfi`, `Real.deriv_erfi`, `Real.differentiable_erfi`, `Real.continuous_erfi`,
  `Real.contDiff_erfi`, `Real.strictMono_erfi`, `Real.erfi_pos`, `Real.erfi_nonneg`,
  `Real.erfi_neg_lt_zero`, `Real.erfi_nonpos`, `Real.two_div_sqrt_pi_mul_le_erfi`,
  `Real.tendsto_erfi_atTop`, `Real.tendsto_erfi_atBot`, `Real.hasSum_erfi`: real imaginary error
  function, derivatives, $C^\infty$-smoothness, strict monotonicity, sign properties, growth
  bounds, limits at `±∞`, and Maclaurin series.
* `Complex.erfi_ofReal`, `Complex.norm_erfi_le`, `Complex.norm_erfi_le_of_abs_re_le_abs_im`,
  `Complex.norm_erfi_I_mul_lt_one`, `Real.one_lt_erfi_one`, `Complex.norm_erfi_I_lt_one`:
  real-axis compatibility, global and sector modulus estimates, imaginary-axis unit-disk bound,
  and axis-contrast witnesses.

## References

* Prakash Pant, Hem Lal Dhungana, Sudip Rokaya, *An Analysis of the Generalized Gaussian
  Integrals and Gaussian Like Integrals of Type I and II*, arXiv:2508.07939 (2025) (source
  licensed under CC0 1.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Nat Topology

namespace Complex

/-! ### Definition, imaginary rotation, symmetries, derivatives, and entireness -/

/-- The complex imaginary error function, `erfi z = -I * erf (I * z)`. -/
def erfi (z : ℂ) : ℂ := -I * erf (I * z)

/-- Defining formula for `Complex.erfi`. -/
theorem erfi_def (z : ℂ) : erfi z = -I * erf (I * z) := rfl

/-- Imaginary-axis rotation from `Complex.erf` to `Complex.erfi`: `erf (I * z) = I * erfi z`. -/
@[simp, grind =]
theorem erf_I_mul (z : ℂ) : erf (I * z) = I * erfi z := by
  rw [erfi_def, ← mul_assoc, mul_neg, I_mul_I, neg_neg, one_mul]

/-- Imaginary-axis rotation from `Complex.erfi` to `Complex.erf`: `erfi (I * z) = I * erf z`. -/
@[simp, grind =]
theorem erfi_I_mul (z : ℂ) : erfi (I * z) = I * erf z := by
  rw [erfi_def, ← mul_assoc, I_mul_I, neg_one_mul, erf_neg, mul_neg, neg_mul, neg_neg]

/-- `Complex.erfi` vanishes at the origin. -/
@[simp, grind =]
theorem erfi_zero : erfi 0 = 0 := by
  simp [erfi_def]

/-- `Complex.erfi` is odd on `ℂ`. -/
@[simp, grind =]
theorem erfi_neg (z : ℂ) : erfi (-z) = -erfi z := by
  rw [erfi_def, erfi_def, mul_neg, erf_neg]
  ring

/-- Complex derivative of `Complex.erfi`: `(d/dz) erfi z = (2 / √π) * exp (z ^ 2)`. -/
theorem hasDerivAt_erfi (z : ℂ) :
    HasDerivAt erfi ((2 / Real.sqrt Real.pi : ℂ) * Complex.exp (z ^ 2)) z := by
  rw [funext erfi_def]
  have hlin : HasDerivAt (fun w : ℂ ↦ I * w) I z := by
    simpa using (hasDerivAt_id z).const_mul I
  refine (((hasDerivAt_erf (I * z)).comp z hlin).const_mul (-I)).congr_deriv ?_
  have hsq : -(I * z) ^ 2 = z ^ 2 := by
    rw [mul_pow, I_sq]
    ring
  rw [hsq]
  calc
    -I * ((2 / Real.sqrt Real.pi : ℂ) * Complex.exp (z ^ 2) * I)
        = -(I * I) * ((2 / Real.sqrt Real.pi : ℂ) * Complex.exp (z ^ 2)) := by ring
    _ = (2 / Real.sqrt Real.pi : ℂ) * Complex.exp (z ^ 2) := by
        rw [I_mul_I]
        ring

/-- `deriv` form of the complex derivative of `Complex.erfi`. -/
@[simp]
theorem deriv_erfi :
    deriv erfi = fun z : ℂ ↦ (2 / Real.sqrt Real.pi : ℂ) * Complex.exp (z ^ 2) :=
  funext fun z ↦ (hasDerivAt_erfi z).deriv

/-- `Complex.erfi` is complex differentiable on all of `ℂ`. -/
theorem differentiable_erfi : Differentiable ℂ erfi :=
  fun z ↦ (hasDerivAt_erfi z).differentiableAt

/-- `Complex.erfi` is complex analytic at every point `z : ℂ`. -/
theorem analyticAt_erfi (z : ℂ) : AnalyticAt ℂ erfi z := by
  rw [funext erfi_def]
  exact analyticAt_const.mul ((analyticAt_erf (I * z)).comp (analyticAt_const.mul analyticAt_id))

/-- `Complex.erfi` is entire (`AnalyticOnNhd ℂ erfi Set.univ`). -/
theorem analyticOnNhd_erfi : AnalyticOnNhd ℂ erfi Set.univ :=
  fun z _ ↦ analyticAt_erfi z

/-- `Complex.erfi` is continuous on all of `ℂ`. -/
@[fun_prop]
theorem continuous_erfi : Continuous erfi :=
  differentiable_erfi.continuous

/-! ### Power series and Schwarz reflection -/

/-- Global Maclaurin series representation of `Complex.erfi`:
`erfi z = (2 / √π) * ∑' n : ℕ, z ^ (2 * n + 1) / (n! * (2 * n + 1))`. -/
theorem hasSum_erfi (z : ℂ) :
    HasSum (fun n : ℕ ↦ (2 / Real.sqrt Real.pi : ℂ) *
      (z ^ (2 * n + 1) / ((n ! : ℂ) * (2 * n + 1 : ℂ)))) (erfi z) := by
  have h := (hasSum_erf (I * z)).mul_left (-I)
  rw [← erfi_def] at h
  refine h.congr_fun fun n ↦ ?_
  have hpow : (-1 : ℂ) ^ n * (I * z) ^ (2 * n + 1) = I * z ^ (2 * n + 1) := by
    rw [mul_pow, pow_succ, pow_mul, I_sq]
    have hsign : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by
      rw [← mul_pow]
      norm_num
    calc
      (-1 : ℂ) ^ n * (((-1 : ℂ) ^ n * I) * z ^ (2 * n + 1))
          = ((-1 : ℂ) ^ n * (-1 : ℂ) ^ n) * I * z ^ (2 * n + 1) := by ring
      _ = 1 * I * z ^ (2 * n + 1) := by rw [hsign]
      _ = I * z ^ (2 * n + 1) := by ring
  rw [hpow, show -I * ((2 / Real.sqrt Real.pi : ℂ) *
      (I * z ^ (2 * n + 1) / ((n ! : ℂ) * (2 * n + 1 : ℂ)))) =
    -(I * I) * ((2 / Real.sqrt Real.pi : ℂ) *
      (z ^ (2 * n + 1) / ((n ! : ℂ) * (2 * n + 1 : ℂ)))) by ring, I_mul_I]
  ring

/-- Schwarz reflection for `Complex.erfi`: `erfi (conj z) = conj (erfi z)`. -/
theorem erfi_conj (z : ℂ) : erfi (starRingEnd ℂ z) = starRingEnd ℂ (erfi z) := by
  rw [← (hasSum_erfi (starRingEnd ℂ z)).tsum_eq, ← (hasSum_erfi z).tsum_eq,
    ← Complex.star_def, tsum_star]
  refine tsum_congr fun n ↦ ?_
  rw [Complex.star_def]
  simp only [map_div₀, map_mul, map_pow, map_add, map_one, map_natCast, map_ofNat]
  rw [show starRingEnd ℂ (Real.sqrt Real.pi : ℂ) = (Real.sqrt Real.pi : ℂ) from
    Complex.conj_ofReal _]

/-- Real part invariance of `Complex.erfi` under conjugation:
`(erfi (conj z)).re = (erfi z).re`. -/
theorem erfi_conj_re (z : ℂ) : (erfi (starRingEnd ℂ z)).re = (erfi z).re := by
  rw [erfi_conj, Complex.conj_re]

/-! ### Path and segment integral representations and modulus bounds -/

/-- Path integral formula for differences of `Complex.erfi` along a continuous piecewise
differentiable curve `γ : ℝ → ℂ` on `[a, b]` with `a ≤ b`. -/
theorem erfi_sub_erfi_eq_integral_of_hasDerivAt {a b : ℝ} {γ γ' : ℝ → ℂ} (hab : a ≤ b)
    (hcont : ContinuousOn γ (Set.Icc a b)) (hderiv : ∀ t ∈ Set.Ioo a b, HasDerivAt γ (γ' t) t)
    (hint : IntervalIntegrable (fun t ↦ γ' t * Complex.exp (γ t ^ 2)) volume a b) :
    erfi (γ b) - erfi (γ a) =
      (2 / Real.sqrt Real.pi : ℂ) * ∫ t in a..b, γ' t * Complex.exp (γ t ^ 2) := by
  have hcont' : ContinuousOn (erfi ∘ γ) (Set.Icc a b) :=
    differentiable_erfi.continuous.comp_continuousOn hcont
  have hderiv' : ∀ t ∈ Set.Ioo a b,
      HasDerivAt (erfi ∘ γ)
        ((2 / Real.sqrt Real.pi : ℂ) * (γ' t * Complex.exp (γ t ^ 2))) t := by
    intro t ht
    refine ((hasDerivAt_erfi (γ t)).scomp t (hderiv t ht)).congr_deriv ?_
    simp only [smul_eq_mul]
    ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hcont' hderiv'
    (hint.const_mul (2 / Real.sqrt Real.pi : ℂ))
  rw [← intervalIntegral.integral_const_mul]
  exact hftc.symm

/-- Segment integral representation of `Complex.erfi`:
`erfi z = (2 / √π) * ∫ t in 0..1, z * exp ((t * z) ^ 2)`. -/
theorem erfi_eq_integral_segment (z : ℂ) :
    erfi z =
      (2 / Real.sqrt Real.pi : ℂ) * ∫ t in (0 : ℝ)..1, z * Complex.exp (((t : ℂ) * z) ^ 2) := by
  have h := erfi_sub_erfi_eq_integral_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
    (γ := fun t : ℝ ↦ (t : ℂ) * z) (γ' := fun _ ↦ z) zero_le_one
    (Complex.continuous_ofReal.mul continuous_const).continuousOn
    (fun t _ ↦ by simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const z)
    ((by fun_prop : Continuous fun t : ℝ ↦ z * Complex.exp (((t : ℂ) * z) ^ 2)).intervalIntegrable
      0 1)
  simpa using h

/-- Global quadratic-exponential growth bound for `Complex.erfi`:
`‖erfi z‖ ≤ (2 / √π) * ‖z‖ * Real.exp (max (z.re ^ 2 - z.im ^ 2) 0)`. -/
theorem norm_erfi_le (z : ℂ) :
    ‖erfi z‖ ≤ 2 / Real.sqrt Real.pi * ‖z‖ * Real.exp (max (z.re ^ 2 - z.im ^ 2) 0) := by
  set M : ℝ := max (z.re ^ 2 - z.im ^ 2) 0
  have hM : 0 ≤ M := le_max_right _ _
  have hbound : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      ‖z * Complex.exp (((t : ℂ) * z) ^ 2)‖ ≤ ‖z‖ * Real.exp M := by
    intro t ht
    rw [norm_mul, Complex.norm_exp]
    have hre : (((t : ℂ) * z) ^ 2).re = t ^ 2 * (z.re ^ 2 - z.im ^ 2) := by
      rw [mul_pow, Complex.mul_re]
      have h1 : ((t : ℂ) ^ 2).re = t ^ 2 := by
        rw [← Complex.ofReal_pow, Complex.ofReal_re]
      have h2 : ((t : ℂ) ^ 2).im = 0 := by
        rw [← Complex.ofReal_pow, Complex.ofReal_im]
      have h3 : (z ^ 2).re = z.re ^ 2 - z.im ^ 2 := by
        rw [sq, Complex.mul_re, ← sq, ← sq]
      rw [h1, h2, h3, zero_mul, sub_zero]
    rw [hre]
    have ht2 : t ^ 2 ≤ 1 := pow_le_one₀ ht.1.le ht.2
    have hexp : t ^ 2 * (z.re ^ 2 - z.im ^ 2) ≤ M := by
      calc
        t ^ 2 * (z.re ^ 2 - z.im ^ 2) ≤ t ^ 2 * M :=
          mul_le_mul_of_nonneg_left (le_max_left _ _) (sq_nonneg t)
        _ ≤ 1 * M := mul_le_mul_of_nonneg_right ht2 hM
        _ = M := one_mul M
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (norm_nonneg z)
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (C := ‖z‖ * Real.exp M) fun t ht ↦ by
      rw [Set.uIoc_of_le zero_le_one] at ht
      exact hbound t ht
  rw [sub_zero, abs_one, mul_one] at hint
  rw [erfi_eq_integral_segment z, norm_mul,
    show (2 / Real.sqrt Real.pi : ℂ) = ((2 / Real.sqrt Real.pi : ℝ) : ℂ) by push_cast; rfl,
    Complex.norm_of_nonneg (by positivity)]
  calc
    2 / Real.sqrt Real.pi * ‖∫ t in (0 : ℝ)..1, z * Complex.exp (((t : ℂ) * z) ^ 2)‖
        ≤ 2 / Real.sqrt Real.pi * (‖z‖ * Real.exp M) :=
          mul_le_mul_of_nonneg_left hint (by positivity)
    _ = 2 / Real.sqrt Real.pi * ‖z‖ * Real.exp M := by ring

/-- Linear modulus bound in the vertical hourglass sector `|z.re| ≤ |z.im|`:
`‖erfi z‖ ≤ (2 / √π) * ‖z‖`. -/
theorem norm_erfi_le_of_abs_re_le_abs_im {z : ℂ} (hz : |z.re| ≤ |z.im|) :
    ‖erfi z‖ ≤ 2 / Real.sqrt Real.pi * ‖z‖ := by
  have hsq : z.re ^ 2 ≤ z.im ^ 2 := sq_le_sq.mpr hz
  have hmax : max (z.re ^ 2 - z.im ^ 2) 0 = 0 := max_eq_right (sub_nonpos.mpr hsq)
  have h := norm_erfi_le z
  rwa [hmax, Real.exp_zero, mul_one] at h

/-- Strict unit-disk bound along the imaginary axis: `‖erfi (I * y)‖ < 1` for every `y : ℝ`. -/
theorem norm_erfi_I_mul_lt_one (y : ℝ) : ‖erfi (I * y)‖ < 1 := by
  rw [erfi_I_mul, erf_ofReal, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_eq_abs]
  exact TauCeti.Real.abs_erf_lt_one y

end Complex

namespace Real

/-! ### Real imaginary error function -/

/-- The real imaginary error function, `erfi x = (2 / √π) * ∫ t in 0..x, exp (t ^ 2)`. -/
def erfi (x : ℝ) : ℝ := 2 / Real.sqrt Real.pi * ∫ t in (0 : ℝ)..x, Real.exp (t ^ 2)

/-- Defining integral formula for `Real.erfi`. -/
theorem erfi_def (x : ℝ) :
    erfi x = 2 / Real.sqrt Real.pi * ∫ t in (0 : ℝ)..x, Real.exp (t ^ 2) := rfl

/-- `Real.erfi` vanishes at the origin. -/
@[simp, grind =]
theorem erfi_zero : erfi 0 = 0 := by
  simp [erfi_def]

/-- `Real.erfi` is odd on `ℝ`. -/
@[simp, grind =]
theorem erfi_neg (x : ℝ) : erfi (-x) = -erfi x := by
  have h := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := x)
    fun t : ℝ ↦ Real.exp (t ^ 2)
  simp only [neg_sq, neg_zero] at h
  rw [erfi_def, erfi_def, h, intervalIntegral.integral_symm]
  ring

/-- `Real.erfi` is strictly differentiable on `ℝ`, with derivative `2 / √π * exp (x ^ 2)`. -/
theorem hasStrictDerivAt_erfi (x : ℝ) :
    HasStrictDerivAt erfi (2 / Real.sqrt Real.pi * Real.exp (x ^ 2)) x :=
  ((by fun_prop : Continuous fun t : ℝ ↦ Real.exp (t ^ 2)).integral_hasStrictDerivAt
    0 x).const_mul (2 / Real.sqrt Real.pi)

/-- Derivative of `Real.erfi`: `(d/dx) erfi x = 2 / √π * exp (x ^ 2)`. -/
theorem hasDerivAt_erfi (x : ℝ) :
    HasDerivAt erfi (2 / Real.sqrt Real.pi * Real.exp (x ^ 2)) x :=
  (hasStrictDerivAt_erfi x).hasDerivAt

/-- `deriv` form of the derivative of `Real.erfi`. -/
@[simp]
theorem deriv_erfi :
    deriv erfi = fun x : ℝ ↦ 2 / Real.sqrt Real.pi * Real.exp (x ^ 2) :=
  funext fun x ↦ (hasDerivAt_erfi x).deriv

/-- `Real.erfi` is differentiable on `ℝ`. -/
theorem differentiable_erfi : Differentiable ℝ erfi :=
  fun x ↦ (hasDerivAt_erfi x).differentiableAt

/-- `Real.erfi` is continuous on `ℝ`. -/
@[fun_prop]
theorem continuous_erfi : Continuous erfi :=
  differentiable_erfi.continuous

/-- `Real.erfi` is infinitely differentiable (`C^∞`) on `ℝ`. -/
theorem contDiff_erfi : ContDiff ℝ ∞ erfi := by
  rw [contDiff_infty_iff_deriv]
  exact ⟨differentiable_erfi, by rw [deriv_erfi]; fun_prop⟩

/-- `Real.erfi` is strictly increasing on `ℝ`. -/
theorem strictMono_erfi : StrictMono erfi :=
  strictMono_of_hasDerivAt_pos hasDerivAt_erfi fun x ↦ by positivity

/-- `Real.erfi` is strictly positive on `(0, ∞)`. -/
theorem erfi_pos {x : ℝ} (hx : 0 < x) : 0 < erfi x := by
  simpa using strictMono_erfi hx

/-- `Real.erfi` is nonnegative on `[0, ∞)`. -/
theorem erfi_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ erfi x := by
  simpa using strictMono_erfi.monotone hx

/-- `Real.erfi` is strictly negative on `(-∞, 0)`. -/
theorem erfi_neg_lt_zero {x : ℝ} (hx : x < 0) : erfi x < 0 := by
  simpa using strictMono_erfi hx

/-- `Real.erfi` is nonpositive on `(-∞, 0]`. -/
theorem erfi_nonpos {x : ℝ} (hx : x ≤ 0) : erfi x ≤ 0 := by
  simpa using strictMono_erfi.monotone hx

/-- Linear lower bound for `Real.erfi` on `[0, ∞)`: `(2 / √π) * x ≤ erfi x`. -/
theorem two_div_sqrt_pi_mul_le_erfi {x : ℝ} (hx : 0 ≤ x) :
    2 / Real.sqrt Real.pi * x ≤ erfi x := by
  have hint : x ≤ ∫ t in (0 : ℝ)..x, Real.exp (t ^ 2) := by
    have h := intervalIntegral.integral_mono_on hx
      (intervalIntegrable_const (μ := volume) (c := (1 : ℝ)))
      ((by fun_prop : Continuous fun t : ℝ ↦ Real.exp (t ^ 2)).intervalIntegrable 0 x)
      fun t _ ↦ Real.one_le_exp (sq_nonneg t)
    simpa using h
  rw [erfi_def]
  exact mul_le_mul_of_nonneg_left hint (by positivity)

/-- `Real.erfi` tends to `+∞` at `+∞`. -/
theorem tendsto_erfi_atTop : Tendsto erfi atTop atTop := by
  have hlin : Tendsto (fun x : ℝ ↦ 2 / Real.sqrt Real.pi * x) atTop atTop :=
    tendsto_id.const_mul_atTop (by positivity)
  exact tendsto_atTop_mono' atTop
    (eventually_ge_atTop (0 : ℝ) |>.mono fun x hx ↦ two_div_sqrt_pi_mul_le_erfi hx) hlin

/-- `Real.erfi` tends to `-∞` at `-∞`. -/
theorem tendsto_erfi_atBot : Tendsto erfi atBot atBot := by
  have h := (tendsto_neg_atTop_atBot.comp tendsto_erfi_atTop).comp tendsto_neg_atBot_atTop
  exact h.congr fun x ↦ by simp [Function.comp_apply, erfi_neg]

/-- Non-tautology witness on the real axis: `1 < Real.erfi 1`. -/
theorem one_lt_erfi_one : 1 < erfi 1 := by
  have hsqrt : Real.sqrt Real.pi < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num [Real.pi_lt_four]
  have h1 : 1 < 2 / Real.sqrt Real.pi :=
    (one_lt_div (Real.sqrt_pos.mpr Real.pi_pos)).mpr hsqrt
  have h2 := two_div_sqrt_pi_mul_le_erfi zero_le_one
  linarith

end Real

namespace Complex

/-! ### Real-axis compatibility and imaginary-axis witness -/

/-- On the real axis, `Complex.erfi` agrees with `Real.erfi`. -/
@[simp, grind =]
theorem erfi_ofReal (x : ℝ) : erfi (x : ℂ) = (Real.erfi x : ℂ) := by
  let D : ℝ → ℂ := fun t ↦ erfi (t : ℂ) - (Real.erfi t : ℂ)
  have hD_deriv : ∀ t : ℝ, HasDerivAt D 0 t := fun t ↦ by
    have h1 : HasDerivAt (fun u : ℝ ↦ erfi (u : ℂ))
        ((2 / Real.sqrt Real.pi * Real.exp (t ^ 2) : ℝ) : ℂ) t :=
      (hasDerivAt_erfi (t : ℂ)).comp_ofReal.congr_deriv (by
        rw [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_exp,
          Complex.ofReal_pow])
    simpa [D] using h1.fun_sub (Real.hasDerivAt_erfi t).ofReal_comp
  have hD_eq := is_const_of_deriv_eq_zero (fun t ↦ (hD_deriv t).differentiableAt)
    (fun t ↦ (hD_deriv t).deriv) x 0
  rw [show D 0 = 0 by simp [D]] at hD_eq
  exact sub_eq_zero.mp hD_eq

/-- Imaginary-axis boundedness witness: `‖erfi I‖ < 1` (in contrast to `1 < Real.erfi 1`). -/
theorem norm_erfi_I_lt_one : ‖erfi I‖ < 1 := by
  simpa using norm_erfi_I_mul_lt_one 1

end Complex

namespace Real

/-- Global Maclaurin series representation of `Real.erfi`:
`erfi x = (2 / √π) * ∑' n : ℕ, x ^ (2 * n + 1) / (n! * (2 * n + 1))`. -/
theorem hasSum_erfi (x : ℝ) :
    HasSum (fun n : ℕ ↦ 2 / Real.sqrt Real.pi *
      (x ^ (2 * n + 1) / ((n ! : ℝ) * (2 * n + 1 : ℝ)))) (erfi x) := by
  have h := Complex.reCLM.hasSum (Complex.hasSum_erfi (x : ℂ))
  rw [Complex.erfi_ofReal, Complex.reCLM_apply, Complex.ofReal_re] at h
  refine h.congr_fun fun n ↦ ?_
  rw [Complex.reCLM_apply]
  norm_cast

end Real

end
