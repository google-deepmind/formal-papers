module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.Instances.AddCircle.Real

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Topology.ContinuousMap.Ascoli

/-!
# Periodic Green-Kernel Operators and Circle Compactness

This module constructs explicit periodic inverse operators for linear first- and second-order
ordinary differential equations on the circle and establishes compactness criteria in
`C(AddCircle (2 * Real.pi), ℝ)` via Arzelà–Ascoli:

1. **First-order periodic damped inverse operator** (`PaperLib.ODE.periodicDampedInv`): explicit
   Green convolution inverting `(d/dt + a) u = h` for `a > 0` on continuous `2π`-periodic
   functions, with exact differentiability (`PaperLib.ODE.hasDerivAt_periodicDampedInv`) and
   supremum Lipschitz bound `1 / a` (`PaperLib.ODE.abs_periodicDampedInv_le`,
   `PaperLib.ODE.abs_periodicDampedInv_sub_le`).
2. **Second-order shifted harmonic periodic Green operator**
   (`PaperLib.ODE.periodicShiftedHarmonicInv`, `PaperLib.ODE.periodicShiftedHarmonicInvDeriv`):
   explicit Green convolution inverting `u'' + (n^2 + 1/2) u = h` on continuous `2π`-periodic
   functions using the non-integer frequency `PaperLib.ODE.shiftedFreq n = Real.sqrt (n^2 + 1/2)`,
   with `C²` differentiability and uniform supremum bounds.
3. **Periodic Arzelà–Ascoli compactness** (`PaperLib.ODE.periodicContinuousMap`,
   `PaperLib.ODE.norm_periodicContinuousMap_le`,
   `PaperLib.ODE.isCompact_closure_of_uniform_bound_and_deriv`,
   `PaperLib.ODE.isCompact_closure_of_uniform_bound_and_hasDerivAt`): quotient lifting of continuous
   periodic functions to `C(AddCircle T, ℝ)` and relative compactness of uniformly bounded,
   uniformly Lipschitz (or derivative-bounded) families on `C(AddCircle (2 * Real.pi), ℝ)`.
4. **Exact constant-forcing evaluations** (`PaperLib.ODE.periodicDampedInv_const_one`,
   `PaperLib.ODE.periodicShiftedHarmonicInv_const_one`): exact evaluations on constant unit forcing.

## Main declarations

* `PaperLib.ODE.periodicDampedInv`, `PaperLib.ODE.hasDerivAt_periodicDampedInv`,
  `PaperLib.ODE.abs_periodicDampedInv_le`, `PaperLib.ODE.periodicDampedInv_sub`,
  `PaperLib.ODE.abs_periodicDampedInv_sub_le`
* `PaperLib.ODE.shiftedFreq`, `PaperLib.ODE.shiftedFreq_pos`, `PaperLib.ODE.shiftedFreq_sq`,
  `PaperLib.ODE.sin_shiftedFreq_mul_pi_ne_zero`, `PaperLib.ODE.periodicShiftedHarmonicInv`,
  `PaperLib.ODE.periodicShiftedHarmonicInvDeriv`,
  `PaperLib.ODE.hasDerivAt_periodicShiftedHarmonicInv`,
  `PaperLib.ODE.hasDerivAt_periodicShiftedHarmonicInvDeriv`,
  `PaperLib.ODE.abs_periodicShiftedHarmonicInv_le`,
  `PaperLib.ODE.abs_periodicShiftedHarmonicInvDeriv_le`,
  `PaperLib.ODE.periodicShiftedHarmonicInv_sub`,
  `PaperLib.ODE.abs_periodicShiftedHarmonicInv_sub_le`
* `PaperLib.ODE.periodicContinuousMap`, `PaperLib.ODE.norm_periodicContinuousMap_le`,
  `PaperLib.ODE.isCompact_closure_of_uniform_bound_and_deriv`,
  `PaperLib.ODE.isCompact_closure_of_uniform_bound_and_hasDerivAt`
* `PaperLib.ODE.periodicDampedInv_const_one`, `PaperLib.ODE.periodicShiftedHarmonicInv_const_one`

## References

* Philip Korman, Yi Li, *Nonlinear oscillators at resonance with periodic forcing*,
  arXiv:2512.14940 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped Real Interval

namespace PaperLib.ODE

private lemma hasDerivAt_integral_periodic_interval {g : ℝ → ℝ} (hg : Continuous g) (t : ℝ) :
    HasDerivAt (fun x ↦ ∫ r in (x - 2 * Real.pi)..x, g r) (g t - g (t - 2 * Real.pi)) t := by
  have h1 : HasDerivAt (fun x ↦ ∫ r in (0 : ℝ)..x, g r) (g t) t :=
    intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable _ _)
      (hg.stronglyMeasurableAtFilter _ _) hg.continuousAt
  have h2_inner : HasDerivAt (fun x ↦ x - 2 * Real.pi) 1 t :=
    (hasDerivAt_id t).sub_const (2 * Real.pi)
  have h2 : HasDerivAt (fun x ↦ ∫ r in (0 : ℝ)..(x - 2 * Real.pi), g r)
      (g (t - 2 * Real.pi)) t := by
    have h2_outer : HasDerivAt (fun u ↦ ∫ r in (0 : ℝ)..u, g r) (g (t - 2 * Real.pi))
        (t - 2 * Real.pi) :=
      intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable _ _)
        (hg.stronglyMeasurableAtFilter _ _) hg.continuousAt
    exact (HasDerivAt.comp t h2_outer h2_inner).congr_deriv (mul_one _)
  have hsplit : (fun x ↦ ∫ r in (x - 2 * Real.pi)..x, g r) =
      fun x ↦ (∫ r in (0 : ℝ)..x, g r) - ∫ r in (0 : ℝ)..(x - 2 * Real.pi), g r := by
    ext x
    rw [eq_sub_iff_add_eq', intervalIntegral.integral_add_adjacent_intervals
      (hg.intervalIntegrable _ _) (hg.intervalIntegrable _ _)]
  rw [hsplit]
  exact h1.sub h2

private lemma periodic_sub_two_pi {h : ℝ → ℝ} (hh : Periodic h (2 * Real.pi)) (t : ℝ) :
    h (t - 2 * Real.pi) = h t := by
  have := hh (t - 2 * Real.pi)
  rw [sub_add_cancel] at this
  exact this.symm

/-! ### 1. First-Order Periodic Damped Inverse Operator -/

/-- The periodic Green inverse operator for the first-order damped linear differential operator
`u' + a u = h` on `2π`-periodic functions, defined by convolution over `[0, 2π]` against the
exponential kernel `(1 - exp(-2πa))⁻¹ exp(-a s)`. -/
@[expose] noncomputable def periodicDampedInv (a : ℝ) (h : ℝ → ℝ) (t : ℝ) : ℝ :=
  (1 - Real.exp (-2 * Real.pi * a))⁻¹ *
    ∫ s in (0 : ℝ)..(2 * Real.pi), Real.exp (-a * s) * h (t - s)

/-- Unfolding lemma for `PaperLib.ODE.periodicDampedInv`. -/
theorem periodicDampedInv_def (a : ℝ) (h : ℝ → ℝ) :
    periodicDampedInv a h = fun t ↦
      (1 - Real.exp (-2 * Real.pi * a))⁻¹ *
        ∫ s in (0 : ℝ)..(2 * Real.pi), Real.exp (-a * s) * h (t - s) :=
  rfl

@[simp, grind =]
theorem periodicDampedInv_apply (a : ℝ) (h : ℝ → ℝ) (t : ℝ) :
    periodicDampedInv a h t =
      (1 - Real.exp (-2 * Real.pi * a))⁻¹ *
        ∫ s in (0 : ℝ)..(2 * Real.pi), Real.exp (-a * s) * h (t - s) :=
  rfl

/-- If `h` is `2π`-periodic, then `periodicDampedInv a h` is `2π`-periodic. -/
theorem periodic_periodicDampedInv (a : ℝ) {h : ℝ → ℝ} (hh : Periodic h (2 * Real.pi)) :
    Periodic (periodicDampedInv a h) (2 * Real.pi) := by
  intro t
  simp only [periodicDampedInv_apply]
  congr 1
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  have hts : t + 2 * Real.pi - s = t - s + 2 * Real.pi := by ring
  rw [hts, hh (t - s)]

/-- Change-of-variables representation `r = t - s` of `periodicDampedInv a h t`, factoring out
`exp (-a * t)` from the interval integral so `t` appears only in the integration limits and outer
exponential factor. -/
theorem periodicDampedInv_eq_exp_mul_integral (a : ℝ) (h : ℝ → ℝ) (t : ℝ) :
    periodicDampedInv a h t =
      (1 - Real.exp (-2 * Real.pi * a))⁻¹ * Real.exp (-a * t) *
        ∫ r in (t - 2 * Real.pi)..t, Real.exp (a * r) * h r := by
  have hsub := intervalIntegral.integral_comp_sub_left (fun r ↦ Real.exp (a * r) * h r) t
    (a := 0) (b := 2 * Real.pi)
  rw [sub_zero] at hsub
  have hint : ∫ s in (0 : ℝ)..(2 * Real.pi), Real.exp (-a * s) * h (t - s) =
      Real.exp (-a * t) * ∫ r in (t - 2 * Real.pi)..t, Real.exp (a * r) * h r := by
    rw [← hsub, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [← mul_assoc, ← Real.exp_add]
    congr 2
    ring
  rw [periodicDampedInv_apply, hint, ← mul_assoc]

private lemma one_sub_exp_neg_two_pi_mul_pos {a : ℝ} (ha : 0 < a) :
    0 < 1 - Real.exp (-2 * Real.pi * a) := by
  have hneg : -2 * Real.pi * a < 0 := by nlinarith [Real.pi_pos]
  linarith [Real.exp_lt_one_iff.mpr hneg]

private lemma integral_exp_neg_mul_two_pi {a : ℝ} (ha : a ≠ 0) :
    ∫ s in (0 : ℝ)..(2 * Real.pi), Real.exp (-a * s) =
      (1 - Real.exp (-2 * Real.pi * a)) / a := by
  have hderiv : ∀ s ∈ uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun x ↦ -a⁻¹ * Real.exp (-a * x)) (Real.exp (-a * s)) s := by
    intro s _
    have h1 : HasDerivAt (fun x ↦ -a * x) (-a) s := by
      simpa using (hasDerivAt_id s).const_mul (-a)
    have h2 : HasDerivAt (fun x ↦ Real.exp (-a * x)) (Real.exp (-a * s) * (-a)) s :=
      HasDerivAt.comp s (Real.hasDerivAt_exp (-a * s)) h1
    exact (h2.const_mul (-a⁻¹)).congr_deriv (by field_simp)
  have hint : IntervalIntegrable (fun x ↦ Real.exp (-a * x)) volume 0 (2 * Real.pi) :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [mul_zero, Real.exp_zero, mul_one]
  have hexp : -a * (2 * Real.pi) = -2 * Real.pi * a := by ring
  rw [hexp]
  field_simp
  ring

/-- For `a > 0` and continuous `2π`-periodic `h`, `u = periodicDampedInv a h` is differentiable
everywhere with `u'(t) = h(t) - a * u(t)`, i.e. `u' + a u = h`. -/
theorem hasDerivAt_periodicDampedInv {a : ℝ} (ha : 0 < a) {h : ℝ → ℝ}
    (hh_cont : Continuous h) (hh_per : Periodic h (2 * Real.pi)) (t : ℝ) :
    HasDerivAt (periodicDampedInv a h) (h t - a * periodicDampedInv a h t) t := by
  set c := (1 - Real.exp (-2 * Real.pi * a))⁻¹
  have hc_ne : 1 - Real.exp (-2 * Real.pi * a) ≠ 0 := (one_sub_exp_neg_two_pi_mul_pos ha).ne'
  let g : ℝ → ℝ := fun r ↦ Real.exp (a * r) * h r
  have hg_cont : Continuous g := by fun_prop
  have heq : periodicDampedInv a h =
      fun x ↦ c * Real.exp (-a * x) * ∫ r in (x - 2 * Real.pi)..x, g r := by
    ext x
    exact periodicDampedInv_eq_exp_mul_integral a h x
  rw [heq]
  have hexp_deriv :
      HasDerivAt (fun x ↦ c * Real.exp (-a * x)) (c * (-a * Real.exp (-a * t))) t := by
    have h1 : HasDerivAt (fun x ↦ -a * x) (-a) t := by
      simpa using (hasDerivAt_id t).const_mul (-a)
    have h2 : HasDerivAt (fun x ↦ Real.exp (-a * x)) (Real.exp (-a * t) * (-a)) t :=
      HasDerivAt.comp t (Real.hasDerivAt_exp (-a * t)) h1
    exact (h2.const_mul c).congr_deriv (by ring)
  have hprod := hexp_deriv.mul (hasDerivAt_integral_periodic_interval hg_cont t)
  refine hprod.congr_deriv ?_
  simp only [g, periodic_sub_two_pi hh_per t]
  have hexp_shift : Real.exp (a * (t - 2 * Real.pi)) =
      Real.exp (a * t) * Real.exp (-2 * Real.pi * a) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hexp_cancel : Real.exp (-a * t) * Real.exp (a * t) = 1 := by
    rw [← Real.exp_add]
    ring_nf
    exact Real.exp_zero
  rw [hexp_shift]
  have hdiff : c * Real.exp (-a * t) *
      (Real.exp (a * t) * h t - Real.exp (a * t) * Real.exp (-2 * Real.pi * a) * h t) = h t := by
    calc c * Real.exp (-a * t) *
          (Real.exp (a * t) * h t - Real.exp (a * t) * Real.exp (-2 * Real.pi * a) * h t)
      _ = c * (1 - Real.exp (-2 * Real.pi * a)) * (Real.exp (-a * t) * Real.exp (a * t)) * h t := by
        ring
      _ = 1 * 1 * h t := by rw [inv_mul_cancel₀ hc_ne, hexp_cancel]
      _ = h t := by ring
  linarith [hdiff]

/-- Uniform supremum bound for `periodicDampedInv`: if `a > 0` and `|h s| ≤ M` everywhere, then
`|periodicDampedInv a h t| ≤ M / a`. -/
theorem abs_periodicDampedInv_le {a : ℝ} (ha : 0 < a) {h : ℝ → ℝ}
    {M : ℝ} (hM : ∀ s, |h s| ≤ M) (t : ℝ) :
    |periodicDampedInv a h t| ≤ M / a := by
  have hc_pos : 0 < 1 - Real.exp (-2 * Real.pi * a) := one_sub_exp_neg_two_pi_mul_pos ha
  rw [periodicDampedInv_apply, abs_mul, abs_of_pos (inv_pos.mpr hc_pos), ← Real.norm_eq_abs]
  have hint_le : ‖∫ s in (0 : ℝ)..(2 * Real.pi), Real.exp (-a * s) * h (t - s)‖ ≤
      ∫ s in (0 : ℝ)..(2 * Real.pi), Real.exp (-a * s) * M := by
    refine intervalIntegral.norm_integral_le_of_norm_le Real.two_pi_pos.le ?_
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    filter_upwards with s _
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left (hM (t - s)) (Real.exp_pos _).le
  rw [intervalIntegral.integral_mul_const, integral_exp_neg_mul_two_pi ha.ne'] at hint_le
  calc (1 - Real.exp (-2 * Real.pi * a))⁻¹ *
        ‖∫ s in (0 : ℝ)..(2 * Real.pi), Real.exp (-a * s) * h (t - s)‖
    _ ≤ (1 - Real.exp (-2 * Real.pi * a))⁻¹ * ((1 - Real.exp (-2 * Real.pi * a)) / a * M) :=
      mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr hc_pos.le)
    _ = M / a := by
      have hexp : -2 * Real.pi * a = -(2 * Real.pi * a) := by ring
      have hc_ne : 1 - Real.exp (-(2 * Real.pi * a)) ≠ 0 := by
        simpa only [← hexp] using hc_pos.ne'
      rw [hexp]
      field_simp

/-- Linearity of `periodicDampedInv` with respect to subtraction of continuous forcings. -/
theorem periodicDampedInv_sub (a : ℝ) {h₁ h₂ : ℝ → ℝ} (hh₁ : Continuous h₁) (hh₂ : Continuous h₂)
    (t : ℝ) :
    periodicDampedInv a h₁ t - periodicDampedInv a h₂ t =
      periodicDampedInv a (fun s ↦ h₁ s - h₂ s) t := by
  simp only [periodicDampedInv_apply, ← mul_sub]
  congr 1
  rw [← intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  ring

/-- Supremum Lipschitz continuity of `periodicDampedInv` with constant `1 / a`. -/
theorem abs_periodicDampedInv_sub_le {a : ℝ} (ha : 0 < a) {h₁ h₂ : ℝ → ℝ}
    (hh₁ : Continuous h₁) (hh₂ : Continuous h₂) {M : ℝ}
    (hM : ∀ s, |h₁ s - h₂ s| ≤ M) (t : ℝ) :
    |periodicDampedInv a h₁ t - periodicDampedInv a h₂ t| ≤ M / a := by
  rw [periodicDampedInv_sub a hh₁ hh₂ t]
  exact abs_periodicDampedInv_le ha hM t

/-! ### 2. Second-Order Shifted Harmonic Periodic Green Operator -/

/-- The non-integer shifted frequency `√(n² + 1/2)` associated with the invertible operator
`u'' + (n² + 1/2) u` on `2π`-periodic functions. -/
@[expose] noncomputable def shiftedFreq (n : ℕ) : ℝ :=
  Real.sqrt ((n : ℝ) ^ 2 + 1 / 2)

/-- Unfolding lemma for `PaperLib.ODE.shiftedFreq`. -/
theorem shiftedFreq_def (n : ℕ) :
    shiftedFreq n = Real.sqrt ((n : ℝ) ^ 2 + 1 / 2) :=
  rfl

/-- The shifted frequency `shiftedFreq n = √(n² + 1/2)` is strictly positive for every `n : ℕ`. -/
theorem shiftedFreq_pos (n : ℕ) : 0 < shiftedFreq n := by
  rw [shiftedFreq_def]
  exact Real.sqrt_pos.mpr (by positivity)

@[simp, grind =]
theorem shiftedFreq_sq (n : ℕ) : shiftedFreq n ^ 2 = (n : ℝ) ^ 2 + 1 / 2 := by
  rw [shiftedFreq_def, Real.sq_sqrt (by positivity)]

/-- Because `shiftedFreq n ^ 2 = n² + 1/2` is not an integer, `shiftedFreq n` is not an integer,
so `sin (shiftedFreq n * π) ≠ 0`. -/
theorem sin_shiftedFreq_mul_pi_ne_zero (n : ℕ) : Real.sin (shiftedFreq n * Real.pi) ≠ 0 := by
  intro hsin
  rw [Real.sin_eq_zero_iff] at hsin
  obtain ⟨k, hk⟩ := hsin
  have hfreq : shiftedFreq n = (k : ℝ) := mul_right_cancel₀ Real.pi_ne_zero hk.symm
  have hsq : (n : ℝ) ^ 2 + 1 / 2 = (k : ℝ) ^ 2 := by
    rw [← shiftedFreq_sq n, hfreq]
  have hint : (2 * (n : ℤ) ^ 2 + 1 : ℝ) = (2 * k ^ 2 : ℤ) := by
    push_cast
    linarith
  have hmod : 2 * (n : ℤ) ^ 2 + 1 = 2 * k ^ 2 := by exact_mod_cast hint
  omega

/-- The periodic Green inverse operator for `u'' + (n² + 1/2) u = h` on `2π`-periodic functions. -/
@[expose] noncomputable def periodicShiftedHarmonicInv (n : ℕ) (h : ℝ → ℝ) (t : ℝ) : ℝ :=
  (2 * shiftedFreq n * Real.sin (shiftedFreq n * Real.pi))⁻¹ *
    ∫ s in (0 : ℝ)..(2 * Real.pi), Real.cos (shiftedFreq n * (Real.pi - s)) * h (t - s)

/-- Unfolding lemma for `PaperLib.ODE.periodicShiftedHarmonicInv`. -/
theorem periodicShiftedHarmonicInv_def (n : ℕ) (h : ℝ → ℝ) :
    periodicShiftedHarmonicInv n h = fun t ↦
      (2 * shiftedFreq n * Real.sin (shiftedFreq n * Real.pi))⁻¹ *
        ∫ s in (0 : ℝ)..(2 * Real.pi), Real.cos (shiftedFreq n * (Real.pi - s)) * h (t - s) :=
  rfl

@[simp, grind =]
theorem periodicShiftedHarmonicInv_apply (n : ℕ) (h : ℝ → ℝ) (t : ℝ) :
    periodicShiftedHarmonicInv n h t =
      (2 * shiftedFreq n * Real.sin (shiftedFreq n * Real.pi))⁻¹ *
        ∫ s in (0 : ℝ)..(2 * Real.pi), Real.cos (shiftedFreq n * (Real.pi - s)) * h (t - s) :=
  rfl

/-- The first-derivative Green operator associated with `periodicShiftedHarmonicInv n h`. -/
@[expose] noncomputable def periodicShiftedHarmonicInvDeriv (n : ℕ) (h : ℝ → ℝ) (t : ℝ) : ℝ :=
  (2 * Real.sin (shiftedFreq n * Real.pi))⁻¹ *
    ∫ s in (0 : ℝ)..(2 * Real.pi), Real.sin (shiftedFreq n * (Real.pi - s)) * h (t - s)

/-- Unfolding lemma for `PaperLib.ODE.periodicShiftedHarmonicInvDeriv`. -/
theorem periodicShiftedHarmonicInvDeriv_def (n : ℕ) (h : ℝ → ℝ) :
    periodicShiftedHarmonicInvDeriv n h = fun t ↦
      (2 * Real.sin (shiftedFreq n * Real.pi))⁻¹ *
        ∫ s in (0 : ℝ)..(2 * Real.pi), Real.sin (shiftedFreq n * (Real.pi - s)) * h (t - s) :=
  rfl

@[simp, grind =]
theorem periodicShiftedHarmonicInvDeriv_apply (n : ℕ) (h : ℝ → ℝ) (t : ℝ) :
    periodicShiftedHarmonicInvDeriv n h t =
      (2 * Real.sin (shiftedFreq n * Real.pi))⁻¹ *
        ∫ s in (0 : ℝ)..(2 * Real.pi), Real.sin (shiftedFreq n * (Real.pi - s)) * h (t - s) :=
  rfl

/-- If `h` is `2π`-periodic, then `periodicShiftedHarmonicInv n h` is `2π`-periodic. -/
theorem periodic_periodicShiftedHarmonicInv (n : ℕ) {h : ℝ → ℝ} (hh : Periodic h (2 * Real.pi)) :
    Periodic (periodicShiftedHarmonicInv n h) (2 * Real.pi) := by
  intro t
  simp only [periodicShiftedHarmonicInv_apply]
  congr 1
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  have hts : t + 2 * Real.pi - s = t - s + 2 * Real.pi := by ring
  rw [hts, hh (t - s)]

/-- If `h` is `2π`-periodic, then `periodicShiftedHarmonicInvDeriv n h` is `2π`-periodic. -/
theorem periodic_periodicShiftedHarmonicInvDeriv (n : ℕ) {h : ℝ → ℝ}
    (hh : Periodic h (2 * Real.pi)) :
    Periodic (periodicShiftedHarmonicInvDeriv n h) (2 * Real.pi) := by
  intro t
  simp only [periodicShiftedHarmonicInvDeriv_apply]
  congr 1
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  have hts : t + 2 * Real.pi - s = t - s + 2 * Real.pi := by ring
  rw [hts, hh (t - s)]

private lemma shiftedHarmonic_cos_decomp (ω t : ℝ) {h : ℝ → ℝ} (hh : Continuous h) :
    ∫ s in (0 : ℝ)..(2 * Real.pi), Real.cos (ω * (Real.pi - s)) * h (t - s) =
      Real.cos (ω * (t - Real.pi)) *
        (∫ r in (t - 2 * Real.pi)..t, Real.cos (ω * r) * h r) +
      Real.sin (ω * (t - Real.pi)) *
        (∫ r in (t - 2 * Real.pi)..t, Real.sin (ω * r) * h r) := by
  have hsub := intervalIntegral.integral_comp_sub_left
    (fun r ↦ Real.cos (ω * (Real.pi - (t - r))) * h r) t (a := 0) (b := 2 * Real.pi)
  rw [sub_zero] at hsub
  have hc_int : IntervalIntegrable (fun r ↦ Real.cos (ω * r) * h r) volume (t - 2 * Real.pi) t :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hs_int : IntervalIntegrable (fun r ↦ Real.sin (ω * r) * h r) volume (t - 2 * Real.pi) t :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (hc_int.const_mul _) (hs_int.const_mul _)]
  have hlhs : ∫ s in (0 : ℝ)..(2 * Real.pi), Real.cos (ω * (Real.pi - s)) * h (t - s) =
      ∫ r in (t - 2 * Real.pi)..t, Real.cos (ω * (Real.pi - (t - r))) * h r := by
    rw [← hsub]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    congr 2
    ring
  rw [hlhs]
  refine intervalIntegral.integral_congr fun r _ ↦ ?_
  have hang : ω * (Real.pi - (t - r)) = ω * r - ω * (t - Real.pi) := by ring
  rw [hang, Real.cos_sub]
  ring

private lemma shiftedHarmonic_sin_decomp (ω t : ℝ) {h : ℝ → ℝ} (hh : Continuous h) :
    ∫ s in (0 : ℝ)..(2 * Real.pi), Real.sin (ω * (Real.pi - s)) * h (t - s) =
      Real.cos (ω * (t - Real.pi)) *
        (∫ r in (t - 2 * Real.pi)..t, Real.sin (ω * r) * h r) -
      Real.sin (ω * (t - Real.pi)) *
        (∫ r in (t - 2 * Real.pi)..t, Real.cos (ω * r) * h r) := by
  have hsub := intervalIntegral.integral_comp_sub_left
    (fun r ↦ Real.sin (ω * (Real.pi - (t - r))) * h r) t (a := 0) (b := 2 * Real.pi)
  rw [sub_zero] at hsub
  have hc_int : IntervalIntegrable (fun r ↦ Real.cos (ω * r) * h r) volume (t - 2 * Real.pi) t :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hs_int : IntervalIntegrable (fun r ↦ Real.sin (ω * r) * h r) volume (t - 2 * Real.pi) t :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub (hs_int.const_mul _) (hc_int.const_mul _)]
  have hlhs : ∫ s in (0 : ℝ)..(2 * Real.pi), Real.sin (ω * (Real.pi - s)) * h (t - s) =
      ∫ r in (t - 2 * Real.pi)..t, Real.sin (ω * (Real.pi - (t - r))) * h r := by
    rw [← hsub]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    congr 2
    ring
  rw [hlhs]
  refine intervalIntegral.integral_congr fun r _ ↦ ?_
  have hang : ω * (Real.pi - (t - r)) = ω * r - ω * (t - Real.pi) := by ring
  rw [hang, Real.sin_sub]
  ring

private lemma hasDerivAt_cos_mul_sub_pi (ω t : ℝ) :
    HasDerivAt (fun x ↦ Real.cos (ω * (x - Real.pi))) (-ω * Real.sin (ω * (t - Real.pi))) t := by
  have h1 : HasDerivAt (fun x ↦ ω * (x - Real.pi)) ω t := by
    simpa using ((hasDerivAt_id t).sub_const Real.pi).const_mul ω
  refine (HasDerivAt.comp t (Real.hasDerivAt_cos (ω * (t - Real.pi))) h1).congr_deriv ?_
  ring

private lemma hasDerivAt_sin_mul_sub_pi (ω t : ℝ) :
    HasDerivAt (fun x ↦ Real.sin (ω * (x - Real.pi))) (ω * Real.cos (ω * (t - Real.pi))) t := by
  have h1 : HasDerivAt (fun x ↦ ω * (x - Real.pi)) ω t := by
    simpa using ((hasDerivAt_id t).sub_const Real.pi).const_mul ω
  refine (HasDerivAt.comp t (Real.hasDerivAt_sin (ω * (t - Real.pi))) h1).congr_deriv ?_
  ring

/-- For continuous `2π`-periodic `h`, `periodicShiftedHarmonicInv n h` is differentiable everywhere
with derivative `periodicShiftedHarmonicInvDeriv n h`. -/
theorem hasDerivAt_periodicShiftedHarmonicInv (n : ℕ) {h : ℝ → ℝ}
    (hh_cont : Continuous h) (hh_per : Periodic h (2 * Real.pi)) (t : ℝ) :
    HasDerivAt (periodicShiftedHarmonicInv n h) (periodicShiftedHarmonicInvDeriv n h t) t := by
  set ω := shiftedFreq n
  set C := (2 * ω * Real.sin (ω * Real.pi))⁻¹
  have hω_ne : ω ≠ 0 := (shiftedFreq_pos n).ne'
  have hsin_ne : Real.sin (ω * Real.pi) ≠ 0 := sin_shiftedFreq_mul_pi_ne_zero n
  let Ic : ℝ → ℝ := fun x ↦ ∫ r in (x - 2 * Real.pi)..x, Real.cos (ω * r) * h r
  let Is : ℝ → ℝ := fun x ↦ ∫ r in (x - 2 * Real.pi)..x, Real.sin (ω * r) * h r
  have heq : periodicShiftedHarmonicInv n h =
      fun x ↦ C * (Real.cos (ω * (x - Real.pi)) * Ic x +
        Real.sin (ω * (x - Real.pi)) * Is x) := by
    ext x
    rw [periodicShiftedHarmonicInv_apply, shiftedHarmonic_cos_decomp ω x hh_cont]
  rw [heq]
  have hIc := hasDerivAt_integral_periodic_interval
    (g := fun r ↦ Real.cos (ω * r) * h r) (by fun_prop) t
  have hIs := hasDerivAt_integral_periodic_interval
    (g := fun r ↦ Real.sin (ω * r) * h r) (by fun_prop) t
  have hderiv := (((hasDerivAt_cos_mul_sub_pi ω t).mul hIc).add
    ((hasDerivAt_sin_mul_sub_pi ω t).mul hIs)).const_mul C
  refine hderiv.congr_deriv ?_
  rw [periodicShiftedHarmonicInvDeriv_apply, shiftedHarmonic_sin_decomp ω t hh_cont]
  rw [periodic_sub_two_pi hh_per t]
  have hbdry :
      Real.cos (ω * (t - Real.pi)) *
          (Real.cos (ω * t) * h t - Real.cos (ω * (t - 2 * Real.pi)) * h t) +
        Real.sin (ω * (t - Real.pi)) *
          (Real.sin (ω * t) * h t - Real.sin (ω * (t - 2 * Real.pi)) * h t) = 0 := by
    have h1 : Real.cos (ω * (t - Real.pi)) * Real.cos (ω * t) +
        Real.sin (ω * (t - Real.pi)) * Real.sin (ω * t) = Real.cos (ω * Real.pi) := by
      rw [← Real.cos_sub]
      have : ω * (t - Real.pi) - ω * t = -(ω * Real.pi) := by ring
      rw [this, Real.cos_neg]
    have h2 : Real.cos (ω * (t - Real.pi)) * Real.cos (ω * (t - 2 * Real.pi)) +
        Real.sin (ω * (t - Real.pi)) * Real.sin (ω * (t - 2 * Real.pi)) =
        Real.cos (ω * Real.pi) := by
      rw [← Real.cos_sub]
      have : ω * (t - Real.pi) - ω * (t - 2 * Real.pi) = ω * Real.pi := by ring
      rw [this]
    linear_combination h t * h1 - h t * h2
  have hCω : C * ω = (2 * Real.sin (ω * Real.pi))⁻¹ := by
    simp only [C]
    field_simp
  calc C * ((-ω * Real.sin (ω * (t - Real.pi)) * Ic t +
          Real.cos (ω * (t - Real.pi)) *
            (Real.cos (ω * t) * h t - Real.cos (ω * (t - 2 * Real.pi)) * h t)) +
        (ω * Real.cos (ω * (t - Real.pi)) * Is t +
          Real.sin (ω * (t - Real.pi)) *
            (Real.sin (ω * t) * h t - Real.sin (ω * (t - 2 * Real.pi)) * h t)))
    _ = C * ω * (Real.cos (ω * (t - Real.pi)) * Is t - Real.sin (ω * (t - Real.pi)) * Ic t) +
        C * (Real.cos (ω * (t - Real.pi)) *
            (Real.cos (ω * t) * h t - Real.cos (ω * (t - 2 * Real.pi)) * h t) +
          Real.sin (ω * (t - Real.pi)) *
            (Real.sin (ω * t) * h t - Real.sin (ω * (t - 2 * Real.pi)) * h t)) := by ring
    _ = (2 * Real.sin (ω * Real.pi))⁻¹ *
          (Real.cos (ω * (t - Real.pi)) * Is t - Real.sin (ω * (t - Real.pi)) * Ic t) := by
      rw [hbdry, hCω, mul_zero, add_zero]

/-- For continuous `2π`-periodic `h`, `periodicShiftedHarmonicInvDeriv n h` is differentiable
everywhere with derivative `h t - ((n : ℝ)^2 + 1/2) * periodicShiftedHarmonicInv n h t`, so
`u = periodicShiftedHarmonicInv n h` solves `u'' + (n² + 1/2) u = h`. -/
theorem hasDerivAt_periodicShiftedHarmonicInvDeriv (n : ℕ) {h : ℝ → ℝ}
    (hh_cont : Continuous h) (hh_per : Periodic h (2 * Real.pi)) (t : ℝ) :
    HasDerivAt (periodicShiftedHarmonicInvDeriv n h)
      (h t - ((n : ℝ) ^ 2 + 1 / 2) * periodicShiftedHarmonicInv n h t) t := by
  set ω := shiftedFreq n
  set D := (2 * Real.sin (ω * Real.pi))⁻¹
  have hω_ne : ω ≠ 0 := (shiftedFreq_pos n).ne'
  have hsin_ne : Real.sin (ω * Real.pi) ≠ 0 := sin_shiftedFreq_mul_pi_ne_zero n
  let Ic : ℝ → ℝ := fun x ↦ ∫ r in (x - 2 * Real.pi)..x, Real.cos (ω * r) * h r
  let Is : ℝ → ℝ := fun x ↦ ∫ r in (x - 2 * Real.pi)..x, Real.sin (ω * r) * h r
  have heq : periodicShiftedHarmonicInvDeriv n h =
      fun x ↦ D * (Real.cos (ω * (x - Real.pi)) * Is x -
        Real.sin (ω * (x - Real.pi)) * Ic x) := by
    ext x
    rw [periodicShiftedHarmonicInvDeriv_apply, shiftedHarmonic_sin_decomp ω x hh_cont]
  rw [heq]
  have hIc := hasDerivAt_integral_periodic_interval
    (g := fun r ↦ Real.cos (ω * r) * h r) (by fun_prop) t
  have hIs := hasDerivAt_integral_periodic_interval
    (g := fun r ↦ Real.sin (ω * r) * h r) (by fun_prop) t
  have hderiv := (((hasDerivAt_cos_mul_sub_pi ω t).mul hIs).sub
    ((hasDerivAt_sin_mul_sub_pi ω t).mul hIc)).const_mul D
  refine hderiv.congr_deriv ?_
  rw [periodicShiftedHarmonicInv_apply, shiftedHarmonic_cos_decomp ω t hh_cont]
  rw [periodic_sub_two_pi hh_per t]
  have hbdry :
      Real.cos (ω * (t - Real.pi)) *
          (Real.sin (ω * t) * h t - Real.sin (ω * (t - 2 * Real.pi)) * h t) -
        Real.sin (ω * (t - Real.pi)) *
          (Real.cos (ω * t) * h t - Real.cos (ω * (t - 2 * Real.pi)) * h t) =
      2 * Real.sin (ω * Real.pi) * h t := by
    have h1 : Real.sin (ω * t) * Real.cos (ω * (t - Real.pi)) -
        Real.cos (ω * t) * Real.sin (ω * (t - Real.pi)) = Real.sin (ω * Real.pi) := by
      rw [← Real.sin_sub]
      have : ω * t - ω * (t - Real.pi) = ω * Real.pi := by ring
      rw [this]
    have h2 : Real.sin (ω * (t - 2 * Real.pi)) * Real.cos (ω * (t - Real.pi)) -
        Real.cos (ω * (t - 2 * Real.pi)) * Real.sin (ω * (t - Real.pi)) =
        -Real.sin (ω * Real.pi) := by
      rw [← Real.sin_sub]
      have : ω * (t - 2 * Real.pi) - ω * (t - Real.pi) = -(ω * Real.pi) := by ring
      rw [this, Real.sin_neg]
    linear_combination h t * h1 - h t * h2
  have hD_bdry : D * (2 * Real.sin (ω * Real.pi) * h t) = h t := by
    simp only [D]
    field_simp
  have hDω : D * ω = ((n : ℝ) ^ 2 + 1 / 2) * (2 * ω * Real.sin (ω * Real.pi))⁻¹ := by
    rw [← shiftedFreq_sq n]
    simp only [D, ω]
    field_simp
  calc D * ((-ω * Real.sin (ω * (t - Real.pi)) * Is t +
          Real.cos (ω * (t - Real.pi)) *
            (Real.sin (ω * t) * h t - Real.sin (ω * (t - 2 * Real.pi)) * h t)) -
        (ω * Real.cos (ω * (t - Real.pi)) * Ic t +
          Real.sin (ω * (t - Real.pi)) *
            (Real.cos (ω * t) * h t - Real.cos (ω * (t - 2 * Real.pi)) * h t)))
    _ = D * (Real.cos (ω * (t - Real.pi)) *
            (Real.sin (ω * t) * h t - Real.sin (ω * (t - 2 * Real.pi)) * h t) -
          Real.sin (ω * (t - Real.pi)) *
            (Real.cos (ω * t) * h t - Real.cos (ω * (t - 2 * Real.pi)) * h t)) -
        D * ω * (Real.cos (ω * (t - Real.pi)) * Ic t + Real.sin (ω * (t - Real.pi)) * Is t) := by
      ring
    _ = h t - ((n : ℝ) ^ 2 + 1 / 2) * ((2 * ω * Real.sin (ω * Real.pi))⁻¹ *
          (Real.cos (ω * (t - Real.pi)) * Ic t + Real.sin (ω * (t - Real.pi)) * Is t)) := by
      rw [hbdry, hD_bdry, hDω, mul_assoc]

/-- Uniform supremum bound for `periodicShiftedHarmonicInv`. -/
theorem abs_periodicShiftedHarmonicInv_le (n : ℕ) {h : ℝ → ℝ}
    {M : ℝ} (hM : ∀ s, |h s| ≤ M) (t : ℝ) :
    |periodicShiftedHarmonicInv n h t| ≤
      (Real.pi / (shiftedFreq n * |Real.sin (shiftedFreq n * Real.pi)|)) * M := by
  have hω_pos : 0 < shiftedFreq n := shiftedFreq_pos n
  have hsin_pos : 0 < |Real.sin (shiftedFreq n * Real.pi)| :=
    abs_pos.mpr (sin_shiftedFreq_mul_pi_ne_zero n)
  rw [periodicShiftedHarmonicInv_apply, abs_mul, abs_inv, abs_mul, abs_mul,
    abs_of_pos (by positivity : (0 : ℝ) < 2), abs_of_pos hω_pos, ← Real.norm_eq_abs]
  have hint_le : ‖∫ s in (0 : ℝ)..(2 * Real.pi),
        Real.cos (shiftedFreq n * (Real.pi - s)) * h (t - s)‖ ≤ 2 * Real.pi * M := by
    have hconst := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ))
      (b := 2 * Real.pi) (C := M)
      (f := fun s ↦ Real.cos (shiftedFreq n * (Real.pi - s)) * h (t - s)) fun s _ ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        calc |Real.cos (shiftedFreq n * (Real.pi - s))| * |h (t - s)|
          _ ≤ 1 * M := mul_le_mul (Real.abs_cos_le_one _) (hM (t - s)) (abs_nonneg _) zero_le_one
          _ = M := one_mul M
    rw [sub_zero, abs_of_pos Real.two_pi_pos] at hconst
    linarith
  calc (2 * shiftedFreq n * |Real.sin (shiftedFreq n * Real.pi)|)⁻¹ *
        ‖∫ s in (0 : ℝ)..(2 * Real.pi), Real.cos (shiftedFreq n * (Real.pi - s)) * h (t - s)‖
    _ ≤ (2 * shiftedFreq n * |Real.sin (shiftedFreq n * Real.pi)|)⁻¹ * (2 * Real.pi * M) :=
      mul_le_mul_of_nonneg_left hint_le (by positivity)
    _ = (Real.pi / (shiftedFreq n * |Real.sin (shiftedFreq n * Real.pi)|)) * M := by
      have hω_ne := hω_pos.ne'
      have hsin_ne := hsin_pos.ne'
      field_simp

/-- Uniform supremum bound for `periodicShiftedHarmonicInvDeriv`. -/
theorem abs_periodicShiftedHarmonicInvDeriv_le (n : ℕ) {h : ℝ → ℝ}
    {M : ℝ} (hM : ∀ s, |h s| ≤ M) (t : ℝ) :
    |periodicShiftedHarmonicInvDeriv n h t| ≤
      (Real.pi / |Real.sin (shiftedFreq n * Real.pi)|) * M := by
  have hsin_pos : 0 < |Real.sin (shiftedFreq n * Real.pi)| :=
    abs_pos.mpr (sin_shiftedFreq_mul_pi_ne_zero n)
  rw [periodicShiftedHarmonicInvDeriv_apply, abs_mul, abs_inv, abs_mul,
    abs_of_pos (by positivity : (0 : ℝ) < 2), ← Real.norm_eq_abs]
  have hint_le : ‖∫ s in (0 : ℝ)..(2 * Real.pi),
        Real.sin (shiftedFreq n * (Real.pi - s)) * h (t - s)‖ ≤ 2 * Real.pi * M := by
    have hconst := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ))
      (b := 2 * Real.pi) (C := M)
      (f := fun s ↦ Real.sin (shiftedFreq n * (Real.pi - s)) * h (t - s)) fun s _ ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        calc |Real.sin (shiftedFreq n * (Real.pi - s))| * |h (t - s)|
          _ ≤ 1 * M := mul_le_mul (Real.abs_sin_le_one _) (hM (t - s)) (abs_nonneg _) zero_le_one
          _ = M := one_mul M
    rw [sub_zero, abs_of_pos Real.two_pi_pos] at hconst
    linarith
  calc (2 * |Real.sin (shiftedFreq n * Real.pi)|)⁻¹ *
        ‖∫ s in (0 : ℝ)..(2 * Real.pi), Real.sin (shiftedFreq n * (Real.pi - s)) * h (t - s)‖
    _ ≤ (2 * |Real.sin (shiftedFreq n * Real.pi)|)⁻¹ * (2 * Real.pi * M) :=
      mul_le_mul_of_nonneg_left hint_le (by positivity)
    _ = (Real.pi / |Real.sin (shiftedFreq n * Real.pi)|) * M := by
      have hsin_ne := hsin_pos.ne'
      field_simp

/-- Linearity of `periodicShiftedHarmonicInv` with respect to subtraction of continuous forcings. -/
theorem periodicShiftedHarmonicInv_sub (n : ℕ) {h₁ h₂ : ℝ → ℝ} (hh₁ : Continuous h₁)
    (hh₂ : Continuous h₂) (t : ℝ) :
    periodicShiftedHarmonicInv n h₁ t - periodicShiftedHarmonicInv n h₂ t =
      periodicShiftedHarmonicInv n (fun s ↦ h₁ s - h₂ s) t := by
  simp only [periodicShiftedHarmonicInv_apply, ← mul_sub]
  congr 1
  rw [← intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  ring

/-- Supremum Lipschitz continuity of `periodicShiftedHarmonicInv`. -/
theorem abs_periodicShiftedHarmonicInv_sub_le (n : ℕ) {h₁ h₂ : ℝ → ℝ} (hh₁ : Continuous h₁)
    (hh₂ : Continuous h₂) {M : ℝ} (hM : ∀ s, |h₁ s - h₂ s| ≤ M) (t : ℝ) :
    |periodicShiftedHarmonicInv n h₁ t - periodicShiftedHarmonicInv n h₂ t| ≤
      (Real.pi / (shiftedFreq n * |Real.sin (shiftedFreq n * Real.pi)|)) * M := by
  rw [periodicShiftedHarmonicInv_sub n hh₁ hh₂ t]
  exact abs_periodicShiftedHarmonicInv_le n hM t

/-! ### 3. Compactness in `C(AddCircle (2 * Real.pi), ℝ)` via Arzelà–Ascoli -/

/-- Lift of a continuous `T`-periodic function `u : ℝ → ℝ` to a bundled continuous map on
`AddCircle T`. -/
@[expose] noncomputable def periodicContinuousMap {T : ℝ} (u : ℝ → ℝ) (hu_cont : Continuous u)
    (hu_per : Periodic u T) : C(AddCircle T, ℝ) :=
  ⟨hu_per.lift, continuous_quot_lift _ hu_cont⟩

/-- Unfolding lemma for `PaperLib.ODE.periodicContinuousMap`. -/
theorem periodicContinuousMap_def {T : ℝ} (u : ℝ → ℝ) (hu_cont : Continuous u)
    (hu_per : Periodic u T) :
    periodicContinuousMap u hu_cont hu_per = ⟨hu_per.lift, continuous_quot_lift _ hu_cont⟩ :=
  rfl

@[simp, grind =]
theorem periodicContinuousMap_coe {T : ℝ} (u : ℝ → ℝ) (hu_cont : Continuous u)
    (hu_per : Periodic u T) (t : ℝ) :
    periodicContinuousMap u hu_cont hu_per (t : AddCircle T) = u t :=
  hu_per.lift_coe t

/-- A uniform pointwise bound `|u t| ≤ M` bounds the supremum norm of `periodicContinuousMap`. -/
theorem norm_periodicContinuousMap_le {T : ℝ} [Fact (0 < T)] (u : ℝ → ℝ)
    (hu_cont : Continuous u) (hu_per : Periodic u T)
    {M : ℝ} (hM : ∀ t, |u t| ≤ M) :
    ‖periodicContinuousMap u hu_cont hu_per‖ ≤ M := by
  refine (ContinuousMap.norm_le _ ((abs_nonneg (u 0)).trans (hM 0))).mpr fun x ↦ ?_
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
  simpa only [periodicContinuousMap_coe, Real.norm_eq_abs] using hM t

/-- **Arzelà–Ascoli compactness on `AddCircle (2 * Real.pi)` (Lipschitz form).** Any family
`S ⊆ C(AddCircle (2 * Real.pi), ℝ)` that is uniformly bounded and uniformly Lipschitz on lifts to
`ℝ` has compact closure in `C(AddCircle (2 * Real.pi), ℝ)`. -/
theorem isCompact_closure_of_uniform_bound_and_deriv
    {S : Set C(AddCircle (2 * Real.pi), ℝ)} {M₀ M₁ : ℝ}
    (hbound : ∀ u ∈ S, ∀ t : ℝ, |u (t : AddCircle (2 * Real.pi))| ≤ M₀)
    (hlip : ∀ u ∈ S, ∀ t s : ℝ,
      |u (t : AddCircle (2 * Real.pi)) - u (s : AddCircle (2 * Real.pi))| ≤ M₁ * |t - s|) :
    IsCompact (closure S) := by
  have hdist_le : ∀ u ∈ S, ∀ x y : AddCircle (2 * Real.pi), dist (u x) (u y) ≤ M₁ * dist x y := by
    intro u hu x y
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
    obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective y
    set k : ℤ := round ((2 * Real.pi)⁻¹ * (t - s))
    set s' : ℝ := s + (k : ℝ) * (2 * Real.pi)
    have hs'_eq : (s' : AddCircle (2 * Real.pi)) = (s : AddCircle (2 * Real.pi)) := by
      have : s' = s + k • (2 * Real.pi) := by simp [s', zsmul_eq_mul]
      rw [this, AddCircle.coe_add, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero, add_zero]
    have hdist : dist (t : AddCircle (2 * Real.pi)) (s : AddCircle (2 * Real.pi)) = |t - s'| := by
      rw [dist_eq_norm, ← QuotientAddGroup.mk_sub, AddCircle.norm_eq]
      congr 1
      simp only [s', k]
      ring
    rw [Real.dist_eq, hdist, ← hs'_eq]
    exact hlip u hu t s'
  have hequi : Equicontinuous (fun u : S ↦ ⇑(u : C(AddCircle (2 * Real.pi), ℝ))) := by
    intro x
    rw [Metric.equicontinuousAt_iff]
    intro ε hε
    refine ⟨ε / (max M₁ 0 + 1), by positivity, fun y hy u ↦ ?_⟩
    rw [dist_comm] at hy
    have hM1_le : M₁ ≤ max M₁ 0 := le_max_left M₁ 0
    have hdenom_pos : 0 < max M₁ 0 + 1 := by positivity
    calc dist (u.val x) (u.val y)
      _ ≤ M₁ * dist x y := hdist_le u.val u.property x y
      _ ≤ max M₁ 0 * dist x y := mul_le_mul_of_nonneg_right hM1_le dist_nonneg
      _ ≤ (max M₁ 0 + 1) * dist x y := by nlinarith [dist_nonneg (x := x) (y := y)]
      _ < (max M₁ 0 + 1) * (ε / (max M₁ 0 + 1)) := mul_lt_mul_of_pos_left hy hdenom_pos
      _ = ε := mul_div_cancel₀ ε hdenom_pos.ne'
  have hpt : ∀ x : AddCircle (2 * Real.pi),
      ∃ Q : Set ℝ, IsCompact Q ∧ ∀ u : S, (u : C(AddCircle (2 * Real.pi), ℝ)) x ∈ Q := by
    intro x
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
    exact ⟨Icc (-M₀) M₀, isCompact_Icc, fun u ↦ abs_le.mp (hbound u.val u.property t)⟩
  simpa only [Subtype.range_coe] using
    ArzelaAscoli.isCompact_closure_range_of_equicontinuous hequi hpt

/-- **Arzelà–Ascoli compactness on `AddCircle (2 * Real.pi)` (derivative-bound form).** Any family
`S ⊆ C(AddCircle (2 * Real.pi), ℝ)` whose lifts to `ℝ` are uniformly bounded and have uniformly
bounded derivatives everywhere has compact closure in `C(AddCircle (2 * Real.pi), ℝ)`. -/
theorem isCompact_closure_of_uniform_bound_and_hasDerivAt
    {S : Set C(AddCircle (2 * Real.pi), ℝ)} {M₀ M₁ : ℝ}
    (hbound : ∀ u ∈ S, ∀ t : ℝ, |u (t : AddCircle (2 * Real.pi))| ≤ M₀)
    (hderiv : ∀ u ∈ S, ∃ u' : ℝ → ℝ,
      (∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ u (s : AddCircle (2 * Real.pi))) (u' t) t) ∧
      (∀ t : ℝ, |u' t| ≤ M₁)) :
    IsCompact (closure S) := by
  refine isCompact_closure_of_uniform_bound_and_deriv (M₁ := M₁) hbound fun u hu t s ↦ ?_
  obtain ⟨u', hu'_deriv, hu'_bound⟩ := hderiv u hu
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun r : ℝ ↦ u (r : AddCircle (2 * Real.pi))) (f' := u') (s := univ) (C := M₁)
    (fun r _ ↦ (hu'_deriv r).hasDerivWithinAt)
    (fun r _ ↦ by simpa only [Real.norm_eq_abs] using hu'_bound r)
    convex_univ (mem_univ s) (mem_univ t)
  simpa only [Real.norm_eq_abs] using hmv

/-! ### 4. Non-Vacuity Witnesses -/

/-- Exact evaluation witness: `periodicDampedInv 1` maps the constant function `1` to `1`. -/
theorem periodicDampedInv_const_one : ∀ t : ℝ, periodicDampedInv 1 (fun _ ↦ 1) t = 1 := by
  intro t
  rw [periodicDampedInv_apply]
  simp only [mul_one]
  rw [integral_exp_neg_mul_two_pi one_ne_zero, div_one]
  simpa only [mul_one] using inv_mul_cancel₀ (one_sub_exp_neg_two_pi_mul_pos one_pos).ne'

/-- Exact evaluation witness: `periodicShiftedHarmonicInv 1` maps the constant function `1` to
`2 / 3`, matching `((1 : ℝ)^2 + 1/2)⁻¹ = 2/3`. -/
theorem periodicShiftedHarmonicInv_const_one :
    ∀ t : ℝ, periodicShiftedHarmonicInv 1 (fun _ ↦ 1) t = 2 / 3 := by
  intro t
  set ω := shiftedFreq 1
  have hω_pos : 0 < ω := shiftedFreq_pos 1
  have hω_ne : ω ≠ 0 := hω_pos.ne'
  have hsin_ne : Real.sin (ω * Real.pi) ≠ 0 := sin_shiftedFreq_mul_pi_ne_zero 1
  rw [periodicShiftedHarmonicInv_apply]
  simp only [mul_one]
  have hderiv : ∀ s ∈ uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun x ↦ -ω⁻¹ * Real.sin (ω * (Real.pi - x)))
        (Real.cos (ω * (Real.pi - s))) s := by
    intro s _
    have h1 : HasDerivAt (fun x ↦ ω * (Real.pi - x)) (-ω) s := by
      simpa using ((hasDerivAt_id s).const_sub Real.pi).const_mul ω
    exact ((HasDerivAt.comp s (Real.hasDerivAt_sin _) h1).const_mul (-ω⁻¹)).congr_deriv
      (by field_simp)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  have hsub : Real.pi - 2 * Real.pi = -Real.pi := by ring
  rw [hsub, sub_zero, mul_neg, Real.sin_neg]
  have hω_sq : ω ^ 2 = 3 / 2 := by
    rw [show ω = shiftedFreq 1 from rfl, shiftedFreq_sq]
    norm_num
  have hcalc : (2 * ω * Real.sin (ω * Real.pi))⁻¹ *
      (-ω⁻¹ * -Real.sin (ω * Real.pi) - -ω⁻¹ * Real.sin (ω * Real.pi)) = (ω ^ 2)⁻¹ := by
    field_simp
    ring
  rw [hcalc, hω_sq]
  norm_num

end PaperLib.ODE
