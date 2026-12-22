module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Fourier.FourierCoeffOn

/-!
# Resonant-Complement Projections and Uniform Fourier Bounds

This module develops the `L²(0, 2π)`-orthogonal projection onto the `n`-th resonant harmonic plane
`span{cos(nt), sin(nt)}` and proves uniform `C⁰` a priori bounds on the complementary subspace via
Parseval's identity and the one-dimensional periodic Sobolev embedding:

1. **Resonant projection and complement** (`PaperLib.ODE.resonantProj`,
   `PaperLib.ODE.resonantCompl`): periodicity (`PaperLib.ODE.periodic_resonantProj`,
   `PaperLib.ODE.periodic_resonantCompl`), continuity (`PaperLib.ODE.continuous_resonantProj`,
   `PaperLib.ODE.continuous_resonantCompl`), `L²`-orthogonality to `cos(nt)` and `sin(nt)`
   (`PaperLib.ODE.integral_resonantCompl_mul_cos_eq_zero`,
   `PaperLib.ODE.integral_resonantCompl_mul_sin_eq_zero`), and Fourier coefficient formulas on
   `[0, 2π]` (`PaperLib.ODE.fourierCoeffOn_resonantCompl_eq_zero`,
   `PaperLib.ODE.fourierCoeffOn_resonantCompl_eq`).
2. **Periodic Sobolev embedding and uniform `C⁰` a priori bounds**: the one-dimensional periodic
   embedding `H¹ ↪ C⁰` on `[0, 2π]` (`PaperLib.ODE.abs_le_of_L2_and_deriv_L2`) and uniform `C⁰`
   bounds on `resonantCompl n x` for shifted harmonic ODEs `x'' + (n² + μ) x = rhs`
   (`0 ≤ μ ≤ 1/2`, `PaperLib.ODE.abs_resonantCompl_le_of_shifted_ode`) and damped Liénard-form
   ODEs `x'' + c x' + n² x = p' + q` (`PaperLib.ODE.abs_resonantCompl_le_of_damped_deriv_ode`),
   with constants independent of `μ` and `c`.
3. **Exact evaluations** (`PaperLib.ODE.resonantCompl_cos_eq_zero`,
   `PaperLib.ODE.resonantCompl_const_one`): concrete evaluations showing `resonantCompl n`
   annihilates the resonant mode `cos(nt)` and fixes constant functions.

## Main declarations

* `PaperLib.ODE.resonantProj`, `PaperLib.ODE.resonantCompl`, `PaperLib.ODE.periodic_resonantProj`,
  `PaperLib.ODE.periodic_resonantCompl`, `PaperLib.ODE.continuous_resonantProj`,
  `PaperLib.ODE.continuous_resonantCompl`
* `PaperLib.ODE.integral_resonantCompl_mul_cos_eq_zero`,
  `PaperLib.ODE.integral_resonantCompl_mul_sin_eq_zero`
* `PaperLib.ODE.fourierCoeffOn_resonantCompl_eq_zero`,
  `PaperLib.ODE.fourierCoeffOn_resonantCompl_eq`
* `PaperLib.ODE.abs_le_of_L2_and_deriv_L2`, `PaperLib.ODE.abs_resonantCompl_le_of_shifted_ode`,
  `PaperLib.ODE.abs_resonantCompl_le_of_damped_deriv_ode`
* `PaperLib.ODE.resonantCompl_cos_eq_zero`, `PaperLib.ODE.resonantCompl_const_one`

## References

* Philip Korman, Yi Li, *Nonlinear oscillators at resonance with periodic forcing*,
  arXiv:2512.14940 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped Real Interval

namespace PaperLib.ODE

/-! ### 1. Resonant Projection, Complement, and Fourier Orthogonality -/

/-- The `L²(0, 2π)`-orthogonal projection of `x` onto the `n`-th resonant harmonic subspace
`span{cos(nt), sin(nt)}`. -/
@[expose] noncomputable def resonantProj (n : ℕ) (x : ℝ → ℝ) (t : ℝ) : ℝ :=
  (1 / Real.pi) * (∫ s in (0 : ℝ)..(2 * Real.pi), x s * Real.cos ((n : ℝ) * s)) *
    Real.cos ((n : ℝ) * t) +
  (1 / Real.pi) * (∫ s in (0 : ℝ)..(2 * Real.pi), x s * Real.sin ((n : ℝ) * s)) *
    Real.sin ((n : ℝ) * t)

/-- Unfolding lemma for `PaperLib.ODE.resonantProj`. -/
theorem resonantProj_def (n : ℕ) (x : ℝ → ℝ) :
    resonantProj n x = fun t ↦
      (1 / Real.pi) * (∫ s in (0 : ℝ)..(2 * Real.pi), x s * Real.cos ((n : ℝ) * s)) *
        Real.cos ((n : ℝ) * t) +
      (1 / Real.pi) * (∫ s in (0 : ℝ)..(2 * Real.pi), x s * Real.sin ((n : ℝ) * s)) *
        Real.sin ((n : ℝ) * t) :=
  rfl

@[simp, grind =]
theorem resonantProj_apply (n : ℕ) (x : ℝ → ℝ) (t : ℝ) :
    resonantProj n x t =
      (1 / Real.pi) * (∫ s in (0 : ℝ)..(2 * Real.pi), x s * Real.cos ((n : ℝ) * s)) *
        Real.cos ((n : ℝ) * t) +
      (1 / Real.pi) * (∫ s in (0 : ℝ)..(2 * Real.pi), x s * Real.sin ((n : ℝ) * s)) *
        Real.sin ((n : ℝ) * t) :=
  rfl

/-- The resonant-complement component `x - resonantProj n x`, removing the `n`-th harmonic mode. -/
@[expose] noncomputable def resonantCompl (n : ℕ) (x : ℝ → ℝ) (t : ℝ) : ℝ :=
  x t - resonantProj n x t

/-- Unfolding lemma for `PaperLib.ODE.resonantCompl`. -/
theorem resonantCompl_def (n : ℕ) (x : ℝ → ℝ) :
    resonantCompl n x = fun t ↦ x t - resonantProj n x t :=
  rfl

@[simp, grind =]
theorem resonantCompl_apply (n : ℕ) (x : ℝ → ℝ) (t : ℝ) :
    resonantCompl n x t = x t - resonantProj n x t :=
  rfl

/-- For every `n : ℕ` and `x : ℝ → ℝ`, `resonantProj n x` is `2π`-periodic. -/
theorem periodic_resonantProj (n : ℕ) (x : ℝ → ℝ) :
    Periodic (resonantProj n x) (2 * Real.pi) := by
  intro t
  have hcos : Real.cos ((n : ℝ) * (t + 2 * Real.pi)) = Real.cos ((n : ℝ) * t) := by
    have : (n : ℝ) * (t + 2 * Real.pi) = (n : ℝ) * t + (n : ℕ) * (2 * Real.pi) := by ring
    rw [this, Real.cos_add_nat_mul_two_pi]
  have hsin : Real.sin ((n : ℝ) * (t + 2 * Real.pi)) = Real.sin ((n : ℝ) * t) := by
    have : (n : ℝ) * (t + 2 * Real.pi) = (n : ℝ) * t + (n : ℕ) * (2 * Real.pi) := by ring
    rw [this, Real.sin_add_nat_mul_two_pi]
  simp only [resonantProj_apply, hcos, hsin]

/-- If `x` is `2π`-periodic, then `resonantCompl n x` is `2π`-periodic. -/
theorem periodic_resonantCompl (n : ℕ) {x : ℝ → ℝ} (hx : Periodic x (2 * Real.pi)) :
    Periodic (resonantCompl n x) (2 * Real.pi) := by
  intro t
  simp only [resonantCompl_apply, hx t, periodic_resonantProj n x t]

/-- For every `n : ℕ` and `x : ℝ → ℝ`, `resonantProj n x` is continuous. -/
theorem continuous_resonantProj (n : ℕ) (x : ℝ → ℝ) : Continuous (resonantProj n x) := by
  rw [resonantProj_def]
  fun_prop

/-- If `x` is continuous, then `resonantCompl n x` is continuous. -/
theorem continuous_resonantCompl (n : ℕ) {x : ℝ → ℝ} (hx : Continuous x) :
    Continuous (resonantCompl n x) :=
  hx.sub (continuous_resonantProj n x)

private lemma integral_cos_nat_mul_two_pi {m : ℕ} (hm : 1 ≤ m) :
    ∫ t in (0 : ℝ)..(2 * Real.pi), Real.cos ((m : ℝ) * t) = 0 := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun x ↦ Real.sin ((m : ℝ) * x) / (m : ℝ)) (Real.cos ((m : ℝ) * t)) t := by
    intro t _
    have h1 : HasDerivAt (fun x ↦ (m : ℝ) * x) (m : ℝ) t := by
      simpa using (hasDerivAt_id t).const_mul (m : ℝ)
    refine ((HasDerivAt.comp t (Real.hasDerivAt_sin _) h1).div_const _).congr_deriv ?_
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  have hsin : Real.sin ((m : ℝ) * (2 * Real.pi)) = 0 := by
    simpa using Real.sin_add_nat_mul_two_pi 0 m
  simp [hsin]

private lemma integral_sin_nat_mul_two_pi {m : ℕ} (hm : 1 ≤ m) :
    ∫ t in (0 : ℝ)..(2 * Real.pi), Real.sin ((m : ℝ) * t) = 0 := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun x ↦ -Real.cos ((m : ℝ) * x) / (m : ℝ)) (Real.sin ((m : ℝ) * t)) t := by
    intro t _
    have h1 : HasDerivAt (fun x ↦ (m : ℝ) * x) (m : ℝ) t := by
      simpa using (hasDerivAt_id t).const_mul (m : ℝ)
    refine (((HasDerivAt.comp t (Real.hasDerivAt_cos _) h1).neg).div_const _).congr_deriv ?_
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  have hcos : Real.cos ((m : ℝ) * (2 * Real.pi)) = 1 := Real.cos_nat_mul_two_pi m
  simp [hcos]

private lemma integral_cos_mul_sq_two_pi {n : ℕ} (hn : 1 ≤ n) :
    ∫ t in (0 : ℝ)..(2 * Real.pi), Real.cos ((n : ℝ) * t) * Real.cos ((n : ℝ) * t) = Real.pi := by
  have hrew : (fun t : ℝ ↦ Real.cos ((n : ℝ) * t) * Real.cos ((n : ℝ) * t)) =
      fun t ↦ (1 / 2 : ℝ) + (1 / 2 : ℝ) * Real.cos (((2 * n : ℕ) : ℝ) * t) := by
    ext t
    have := Real.cos_sq ((n : ℝ) * t)
    have h2 : 2 * ((n : ℝ) * t) = ((2 * n : ℕ) : ℝ) * t := by push_cast; ring
    rw [← sq, this, h2]
    ring
  rw [hrew, intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    integral_cos_nat_mul_two_pi (by omega)]
  simp only [sub_zero, smul_eq_mul, mul_zero, add_zero]
  ring

private lemma integral_sin_mul_sq_two_pi {n : ℕ} (hn : 1 ≤ n) :
    ∫ t in (0 : ℝ)..(2 * Real.pi), Real.sin ((n : ℝ) * t) * Real.sin ((n : ℝ) * t) = Real.pi := by
  have hrew : (fun t : ℝ ↦ Real.sin ((n : ℝ) * t) * Real.sin ((n : ℝ) * t)) =
      fun t ↦ (1 / 2 : ℝ) - (1 / 2 : ℝ) * Real.cos (((2 * n : ℕ) : ℝ) * t) := by
    ext t
    have := Real.sin_sq ((n : ℝ) * t)
    have h2 : 2 * ((n : ℝ) * t) = ((2 * n : ℕ) : ℝ) * t := by push_cast; ring
    rw [← sq, this, Real.cos_sq, h2]
    ring
  rw [hrew, intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    integral_cos_nat_mul_two_pi (by omega)]
  simp only [sub_zero, smul_eq_mul, mul_zero, sub_zero]
  ring

private lemma integral_cos_mul_sin_two_pi {n : ℕ} (hn : 1 ≤ n) :
    ∫ t in (0 : ℝ)..(2 * Real.pi), Real.cos ((n : ℝ) * t) * Real.sin ((n : ℝ) * t) = 0 := by
  have hrew : (fun t : ℝ ↦ Real.cos ((n : ℝ) * t) * Real.sin ((n : ℝ) * t)) =
      fun t ↦ (1 / 2 : ℝ) * Real.sin (((2 * n : ℕ) : ℝ) * t) := by
    ext t
    have h2 : ((2 * n : ℕ) : ℝ) * t = 2 * ((n : ℝ) * t) := by push_cast; ring
    rw [h2, Real.sin_two_mul]
    ring
  rw [hrew, intervalIntegral.integral_const_mul, integral_sin_nat_mul_two_pi (by omega), mul_zero]

/-- For `1 ≤ n` and continuous `x`, `resonantCompl n x` is `L²`-orthogonal to `cos (n t)` on
`[0, 2π]`. -/
theorem integral_resonantCompl_mul_cos_eq_zero {n : ℕ} (hn : 1 ≤ n) {x : ℝ → ℝ}
    (hx : Continuous x) :
    ∫ t in (0 : ℝ)..(2 * Real.pi), resonantCompl n x t * Real.cos ((n : ℝ) * t) = 0 := by
  set a := ∫ s in (0 : ℝ)..(2 * Real.pi), x s * Real.cos ((n : ℝ) * s)
  set b := ∫ s in (0 : ℝ)..(2 * Real.pi), x s * Real.sin ((n : ℝ) * s)
  have hrew : (fun t : ℝ ↦ resonantCompl n x t * Real.cos ((n : ℝ) * t)) =
      fun t ↦ x t * Real.cos ((n : ℝ) * t) -
        ((1 / Real.pi) * a * (Real.cos ((n : ℝ) * t) * Real.cos ((n : ℝ) * t)) +
         (1 / Real.pi) * b * (Real.cos ((n : ℝ) * t) * Real.sin ((n : ℝ) * t))) := by
    ext t
    simp only [resonantCompl_apply, resonantProj_apply, a, b]
    ring
  rw [hrew, intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_cos_mul_sq_two_pi hn, integral_cos_mul_sin_two_pi hn]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  simp only [a]
  field_simp
  ring

/-- For `1 ≤ n` and continuous `x`, `resonantCompl n x` is `L²`-orthogonal to `sin (n t)` on
`[0, 2π]`. -/
theorem integral_resonantCompl_mul_sin_eq_zero {n : ℕ} (hn : 1 ≤ n) {x : ℝ → ℝ}
    (hx : Continuous x) :
    ∫ t in (0 : ℝ)..(2 * Real.pi), resonantCompl n x t * Real.sin ((n : ℝ) * t) = 0 := by
  set a := ∫ s in (0 : ℝ)..(2 * Real.pi), x s * Real.cos ((n : ℝ) * s)
  set b := ∫ s in (0 : ℝ)..(2 * Real.pi), x s * Real.sin ((n : ℝ) * s)
  have hrew : (fun t : ℝ ↦ resonantCompl n x t * Real.sin ((n : ℝ) * t)) =
      fun t ↦ x t * Real.sin ((n : ℝ) * t) -
        ((1 / Real.pi) * a * (Real.cos ((n : ℝ) * t) * Real.sin ((n : ℝ) * t)) +
         (1 / Real.pi) * b * (Real.sin ((n : ℝ) * t) * Real.sin ((n : ℝ) * t))) := by
    ext t
    simp only [resonantCompl_apply, resonantProj_apply, a, b]
    ring
  rw [hrew, intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_cos_mul_sin_two_pi hn, integral_sin_mul_sq_two_pi hn]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  simp only [b]
  field_simp
  ring

private lemma fourier_two_pi_coe (k : ℤ) (t : ℝ) :
    AddCircle.fourier k (t : AddCircle (2 * Real.pi)) =
      (Real.cos ((k : ℝ) * t) : ℂ) + Complex.I * (Real.sin ((k : ℝ) * t) : ℂ) := by
  rw [AddCircle.fourier_coe_apply]
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  have hexp : 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (t : ℂ) / ((2 * Real.pi : ℝ) : ℂ) =
      (((k : ℝ) * t : ℝ) : ℂ) * Complex.I := by
    push_cast
    field_simp
  rw [hexp, Complex.exp_mul_I]
  simp only [Complex.ofReal_cos, Complex.ofReal_sin]
  ring

/-- For `1 ≤ n` and continuous `x`, the Fourier coefficients of `resonantCompl n x` on `[0, 2π]`
vanish at frequencies `k = n` and `k = -n`. -/
theorem fourierCoeffOn_resonantCompl_eq_zero {n : ℕ} (hn : 1 ≤ n) {x : ℝ → ℝ}
    (hx : Continuous x) {k : ℤ} (hk : k = (n : ℤ) ∨ k = -(n : ℤ)) :
    AddCircle.fourierCoeffOn Real.two_pi_pos (fun t ↦ (resonantCompl n x t : ℂ)) k = 0 := by
  rw [AddCircle.fourierCoeffOn_eq_integral]
  simp only [sub_zero, smul_eq_mul]
  suffices h : ∫ t in (0 : ℝ)..(2 * Real.pi),
      AddCircle.fourier (-k) (t : AddCircle (2 * Real.pi - 0)) * (resonantCompl n x t : ℂ) = 0 by
    have h' : (1 / (2 * Real.pi) : ℝ) • ∫ t in (0 : ℝ)..(2 * Real.pi),
        AddCircle.fourier (-k) (t : AddCircle (2 * Real.pi - 0)) * (resonantCompl n x t : ℂ) =
            0 := by
      rw [h, smul_zero]
    exact h'
  have hw_cont : Continuous (resonantCompl n x) := continuous_resonantCompl n hx
  have hcos_zero : ∫ t in (0 : ℝ)..(2 * Real.pi),
      resonantCompl n x t * Real.cos ((k : ℝ) * t) = 0 := by
    rcases hk with rfl | rfl
    · simpa using integral_resonantCompl_mul_cos_eq_zero hn hx
    · simpa [Real.cos_neg] using integral_resonantCompl_mul_cos_eq_zero hn hx
  have hsin_zero : ∫ t in (0 : ℝ)..(2 * Real.pi),
      resonantCompl n x t * Real.sin ((k : ℝ) * t) = 0 := by
    rcases hk with rfl | rfl
    · simpa using integral_resonantCompl_mul_sin_eq_zero hn hx
    · have : (fun t : ℝ ↦ resonantCompl n x t * Real.sin (((-(n : ℤ) : ℤ) : ℝ) * t)) =
          fun t ↦ -(resonantCompl n x t * Real.sin ((n : ℝ) * t)) := by
        ext t
        simp [Real.sin_neg]
      rw [this, intervalIntegral.integral_neg,
        integral_resonantCompl_mul_sin_eq_zero hn hx, neg_zero]
  have hrew : (fun t : ℝ ↦
      AddCircle.fourier (-k) (t : AddCircle (2 * Real.pi - 0)) * (resonantCompl n x t : ℂ)) =
      fun t ↦ ((resonantCompl n x t * Real.cos ((k : ℝ) * t) : ℝ) : ℂ) -
        Complex.I * ((resonantCompl n x t * Real.sin ((k : ℝ) * t) : ℝ) : ℂ) := by
    ext t
    rw [AddCircle.fourier_coe_apply]
    have hpi : ((2 * Real.pi - 0 : ℝ) : ℂ) ≠ 0 := by
      rw [sub_zero]; exact_mod_cast Real.two_pi_pos.ne'
    have hexp : 2 * (Real.pi : ℂ) * Complex.I * ((-k : ℤ) : ℂ) * (t : ℂ) /
        ((2 * Real.pi - 0 : ℝ) : ℂ) = (((-((k : ℝ) * t) : ℝ) : ℂ)) * Complex.I := by
      push_cast; rw [sub_zero]; field_simp
    rw [hexp, Complex.exp_mul_I]
    simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast
    ring
  rw [hrew, intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal,
    hcos_zero, hsin_zero]
  simp

/-- For continuous `x`, `resonantCompl n x` and `x` share the same Fourier coefficients on
`[0, 2π]` at every non-resonant frequency `k ≠ ±n`. -/
theorem fourierCoeffOn_resonantCompl_eq (n : ℕ) {x : ℝ → ℝ} (hx : Continuous x)
    {k : ℤ} (hkn : k ≠ (n : ℤ)) (hkneg : k ≠ -(n : ℤ)) :
    AddCircle.fourierCoeffOn Real.two_pi_pos (fun t ↦ (resonantCompl n x t : ℂ)) k =
      AddCircle.fourierCoeffOn Real.two_pi_pos (fun t ↦ (x t : ℂ)) k := by
  have hsub : (fun t : ℝ ↦ (resonantCompl n x t : ℂ)) =
      fun t ↦ (x t : ℂ) - (resonantProj n x t : ℂ) := by
    ext t
    simp [resonantCompl_apply]
  have hproj_int : IntervalIntegrable (fun t : ℝ ↦ (resonantProj n x t : ℂ)) volume 0
      (2 * Real.pi) :=
    (Complex.continuous_ofReal.comp (continuous_resonantProj n x)).intervalIntegrable _ _
  rw [hsub, TauCeti.fourierCoeffOn_sub Real.two_pi_pos
    (Continuous.intervalIntegrable (by fun_prop) _ _) hproj_int]
  suffices hproj : AddCircle.fourierCoeffOn Real.two_pi_pos (fun t ↦
      (resonantProj n x t : ℂ)) k = 0 by
    rw [hproj, sub_zero]
  set A : ℂ :=
    Complex.ofReal ((1 / Real.pi) * ∫ s in (0 : ℝ)..(2 * Real.pi), x s * Real.cos ((n : ℝ) * s))
  set B : ℂ :=
    Complex.ofReal ((1 / Real.pi) * ∫ s in (0 : ℝ)..(2 * Real.pi), x s * Real.sin ((n : ℝ) * s))
  have hcos_eq (t : ℝ) : (Real.cos ((n : ℝ) * t) : ℂ) =
      (1 / 2 : ℂ) * AddCircle.fourier (n : ℤ) (t : AddCircle (2 * Real.pi)) +
      (1 / 2 : ℂ) * AddCircle.fourier (-(n : ℤ)) (t : AddCircle (2 * Real.pi)) := by
    rw [fourier_two_pi_coe (n : ℤ) t, fourier_two_pi_coe (-(n : ℤ)) t]
    have hneg : ((-(n : ℤ) : ℤ) : ℝ) * t = -((n : ℝ) * t) := by push_cast; ring
    rw [hneg, Real.cos_neg, Real.sin_neg]
    push_cast
    ring
  have hsin_eq (t : ℝ) : (Real.sin ((n : ℝ) * t) : ℂ) =
      (-Complex.I / 2 : ℂ) * AddCircle.fourier (n : ℤ) (t : AddCircle (2 * Real.pi)) +
      (Complex.I / 2 : ℂ) * AddCircle.fourier (-(n : ℤ)) (t : AddCircle (2 * Real.pi)) := by
    rw [fourier_two_pi_coe (n : ℤ) t, fourier_two_pi_coe (-(n : ℤ)) t]
    have hneg : ((-(n : ℤ) : ℤ) : ℝ) * t = -((n : ℝ) * t) := by push_cast; ring
    rw [hneg, Real.cos_neg, Real.sin_neg]
    push_cast
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    linear_combination Complex.sin ((n : ℂ) * (t : ℂ)) * hI2
  have hproj_eq : (fun t : ℝ ↦ (resonantProj n x t : ℂ)) =
      fun t : ℝ ↦ (A * (1 / 2) + B * (-Complex.I / 2)) *
          AddCircle.fourier (n : ℤ) (t : AddCircle (2 * Real.pi)) +
        (A * (1 / 2) + B * (Complex.I / 2)) *
          AddCircle.fourier (-(n : ℤ)) (t : AddCircle (2 * Real.pi)) := by
    ext t
    simp only [resonantProj_apply, Complex.ofReal_add, Complex.ofReal_mul]
    rw [hcos_eq t, hsin_eq t]
    simp only [A, B, Complex.ofReal_mul]
    ring
  have hf_int (m : ℤ) :
      IntervalIntegrable (fun t : ℝ ↦ AddCircle.fourier m (t : AddCircle (2 * Real.pi))) volume 0
        (2 * Real.pi) :=
    ((AddCircle.fourier m).continuous.comp (AddCircle.continuous_mk'
        (2 * Real.pi))).intervalIntegrable _ _
  rw [hproj_eq, TauCeti.fourierCoeffOn_add Real.two_pi_pos ((hf_int (n : ℤ)).const_mul _)
    ((hf_int (-(n : ℤ))).const_mul _),
    AddCircle.fourierCoeffOn_const_mul, AddCircle.fourierCoeffOn_const_mul]
  have hf1 : AddCircle.fourierCoeffOn Real.two_pi_pos
      (fun t : ℝ ↦ AddCircle.fourier (n : ℤ) (t : AddCircle (2 * Real.pi))) k = 0 := by
    have := TauCeti.fourierCoeffOn_fourier Real.two_pi_pos (n : ℤ) k
    rw [sub_zero] at this
    rw [this, Pi.single_eq_of_ne hkn]
  have hf2 : AddCircle.fourierCoeffOn Real.two_pi_pos
      (fun t : ℝ ↦ AddCircle.fourier (-(n : ℤ)) (t : AddCircle (2 * Real.pi))) k = 0 := by
    have := TauCeti.fourierCoeffOn_fourier Real.two_pi_pos (-(n : ℤ)) k
    rw [sub_zero] at this
    rw [this, Pi.single_eq_of_ne hkneg]
  rw [hf1, hf2, mul_zero, mul_zero, add_zero]

/-! ### 2. Periodic Sobolev Embedding and Uniform `C⁰` A Priori Bounds -/

private lemma inv_two_pi_mul_integral_abs_le_sqrt {f : ℝ → ℝ} (hf : Continuous f) :
    (2 * Real.pi)⁻¹ * ∫ s in (0 : ℝ)..(2 * Real.pi), |f s| ≤
      Real.sqrt ((2 * Real.pi)⁻¹ * ∫ s in (0 : ℝ)..(2 * Real.pi), f s ^ 2) := by
  set c := (2 * Real.pi)⁻¹ * ∫ s in (0 : ℝ)..(2 * Real.pi), |f s|
  refine Real.le_sqrt_of_sq_le ?_
  have hnonneg : 0 ≤ ∫ s in (0 : ℝ)..(2 * Real.pi), (|f s| - c) ^ 2 :=
    intervalIntegral.integral_nonneg Real.two_pi_pos.le fun s _ ↦ sq_nonneg _
  have hexpand : (fun s : ℝ ↦ (|f s| - c) ^ 2) =
      fun s ↦ f s ^ 2 - (2 * c * |f s| - c ^ 2) := by
    ext s
    rw [sub_sq, sq_abs]
    ring
  rw [hexpand, intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const] at hnonneg
  simp only [sub_zero, smul_eq_mul] at hnonneg
  have hIc : ∫ s in (0 : ℝ)..(2 * Real.pi), |f s| = 2 * Real.pi * c := by
    simp only [c]
    have hne := Real.two_pi_pos.ne'
    field_simp
  rw [hIc] at hnonneg
  have h2pi_pos := Real.two_pi_pos
  have hsq : 2 * Real.pi * c ^ 2 ≤ ∫ s in (0 : ℝ)..(2 * Real.pi), f s ^ 2 := by linarith
  calc c ^ 2 = (2 * Real.pi)⁻¹ * (2 * Real.pi * c ^ 2) := by field_simp
    _ ≤ (2 * Real.pi)⁻¹ * ∫ s in (0 : ℝ)..(2 * Real.pi), f s ^ 2 :=
      mul_le_mul_of_nonneg_left hsq (inv_nonneg.mpr h2pi_pos.le)

private lemma abs_integral_subinterval_le {f : ℝ → ℝ} (hf : Continuous f) {a b : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 2 * Real.pi) (hb0 : 0 ≤ b) (hb1 : b ≤ 2 * Real.pi) :
    |∫ r in a..b, f r| ≤ ∫ r in (0 : ℝ)..(2 * Real.pi), |f r| := by
  have hint_abs (x y : ℝ) : IntervalIntegrable (fun r ↦ |f r|) volume x y :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hle_sub (x y : ℝ) (hx0 : 0 ≤ x) (hxy : x ≤ y) (hy1 : y ≤ 2 * Real.pi) :
      ∫ r in x..y, |f r| ≤ ∫ r in (0 : ℝ)..(2 * Real.pi), |f r| := by
    have h1 : (∫ r in (0 : ℝ)..x, |f r|) + ∫ r in x..y, |f r| = ∫ r in (0 : ℝ)..y, |f r| :=
      intervalIntegral.integral_add_adjacent_intervals (hint_abs 0 x) (hint_abs x y)
    have h2 : (∫ r in (0 : ℝ)..y, |f r|) + ∫ r in y..(2 * Real.pi), |f r| =
        ∫ r in (0 : ℝ)..(2 * Real.pi), |f r| :=
      intervalIntegral.integral_add_adjacent_intervals (hint_abs 0 y) (hint_abs y (2 * Real.pi))
    have hn1 : 0 ≤ ∫ r in (0 : ℝ)..x, |f r| :=
      intervalIntegral.integral_nonneg hx0 fun r _ ↦ abs_nonneg _
    have hn2 : 0 ≤ ∫ r in y..(2 * Real.pi), |f r| :=
      intervalIntegral.integral_nonneg hy1 fun r _ ↦ abs_nonneg _
    linarith
  rcases le_total a b with hab | hba
  · calc |∫ r in a..b, f r|
      _ ≤ ∫ r in a..b, |f r| := intervalIntegral.abs_integral_le_integral_abs hab
      _ ≤ ∫ r in (0 : ℝ)..(2 * Real.pi), |f r| := hle_sub a b ha0 hab hb1
  · rw [intervalIntegral.integral_symm, abs_neg]
    calc |∫ r in b..a, f r|
      _ ≤ ∫ r in b..a, |f r| := intervalIntegral.abs_integral_le_integral_abs hba
      _ ≤ ∫ r in (0 : ℝ)..(2 * Real.pi), |f r| := hle_sub b a hb0 hba ha1

/-- **One-dimensional periodic Sobolev embedding `H¹ ↪ C⁰` on `[0, 2π]`.** Every `2π`-periodic `C¹`
function `u` satisfies
`|u t| ≤ √((2π)⁻¹ ∫_0^{2π} u² ) + 2π √((2π)⁻¹ ∫_0^{2π} (u')²)`. -/
theorem abs_le_of_L2_and_deriv_L2 {u u' : ℝ → ℝ} (hu_per : Periodic u (2 * Real.pi))
    (hu'_cont : Continuous u') (hderiv : ∀ t, HasDerivAt u (u' t) t) (t : ℝ) :
    |u t| ≤ Real.sqrt ((2 * Real.pi)⁻¹ * ∫ s in (0 : ℝ)..(2 * Real.pi), u s ^ 2) +
      2 * Real.pi * Real.sqrt ((2 * Real.pi)⁻¹ * ∫ s in (0 : ℝ)..(2 * Real.pi), u' s ^ 2) := by
  have hu_cont : Continuous u := continuous_iff_continuousAt.mpr fun r ↦ (hderiv r).continuousAt
  set k : ℤ := ⌊t / (2 * Real.pi)⌋
  set t₀ : ℝ := t - (k : ℝ) * (2 * Real.pi)
  have ht₀_nonneg : 0 ≤ t₀ := by
    have hfl : (k : ℝ) ≤ t / (2 * Real.pi) := Int.floor_le _
    have hmul := (le_div_iff₀ Real.two_pi_pos).mp hfl
    linarith
  have ht₀_le : t₀ ≤ 2 * Real.pi := by
    have hfl : t / (2 * Real.pi) < (k : ℝ) + 1 := Int.lt_floor_add_one _
    have hmul := (div_lt_iff₀ Real.two_pi_pos).mp hfl
    linarith
  have hu_eq : u t = u t₀ := by
    have ht_eq : t = t₀ + (k : ℝ) * (2 * Real.pi) := by ring
    rw [ht_eq]
    simpa [zsmul_eq_mul] using hu_per.int_mul k t₀
  rw [hu_eq]
  have hpt : ∀ s ∈ Icc (0 : ℝ) (2 * Real.pi),
      |u t₀| ≤ |u s| + ∫ r in (0 : ℝ)..(2 * Real.pi), |u' r| := by
    intro s hs
    have hftc : ∫ r in s..t₀, u' r = u t₀ - u s :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦ hderiv r)
        (hu'_cont.intervalIntegrable _ _)
    have htri : |u t₀| ≤ |u s| + |∫ r in s..t₀, u' r| := by
      have : u t₀ = u s + ∫ r in s..t₀, u' r := by linarith
      rw [this]
      exact abs_add_le _ _
    linarith [abs_integral_subinterval_le hu'_cont hs.1 hs.2 ht₀_nonneg ht₀_le]
  have hint_le : ∫ _ in (0 : ℝ)..(2 * Real.pi), |u t₀| ≤
      ∫ s in (0 : ℝ)..(2 * Real.pi), (|u s| + ∫ r in (0 : ℝ)..(2 * Real.pi), |u' r|) :=
    intervalIntegral.integral_mono_on Real.two_pi_pos.le
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _) hpt
  rw [intervalIntegral.integral_const,
    intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const] at hint_le
  simp only [sub_zero, smul_eq_mul] at hint_le
  have h2pi_pos := Real.two_pi_pos
  have hmean : |u t₀| ≤ (2 * Real.pi)⁻¹ * (∫ s in (0 : ℝ)..(2 * Real.pi), |u s|) +
      ∫ r in (0 : ℝ)..(2 * Real.pi), |u' r| := by
    have hmul := mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr h2pi_pos.le)
    have hne := h2pi_pos.ne'
    have hL : (2 * Real.pi)⁻¹ * (2 * Real.pi * |u t₀|) = |u t₀| := by field_simp
    have hR : (2 * Real.pi)⁻¹ *
        ((∫ s in (0 : ℝ)..(2 * Real.pi), |u s|) +
          2 * Real.pi * ∫ r in (0 : ℝ)..(2 * Real.pi), |u' r|) =
        (2 * Real.pi)⁻¹ * (∫ s in (0 : ℝ)..(2 * Real.pi), |u s|) +
          ∫ r in (0 : ℝ)..(2 * Real.pi), |u' r| := by field_simp
    linarith
  have hcs1 := inv_two_pi_mul_integral_abs_le_sqrt hu_cont
  have hcs2 := mul_le_mul_of_nonneg_left (inv_two_pi_mul_integral_abs_le_sqrt hu'_cont) h2pi_pos.le
  have hcs2_lhs : 2 * Real.pi * ((2 * Real.pi)⁻¹ * ∫ r in (0 : ℝ)..(2 * Real.pi), |u' r|) =
      ∫ r in (0 : ℝ)..(2 * Real.pi), |u' r| := by
    have hne := h2pi_pos.ne'
    field_simp
  linarith

private lemma memLp_two_Ioc_of_continuous {u : ℝ → ℝ} (hu : Continuous u) :
    MemLp (fun t : ℝ ↦ (u t : ℂ)) 2 (volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))) := by
  have hcont : Continuous (fun t : ℝ ↦ (u t : ℂ)) := Complex.continuous_ofReal.comp hu
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).exists_bound_of_continuousOn
    hcont.continuousOn
  exact MemLp.of_bound hcont.aestronglyMeasurable C
    (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ hC t (Ioc_subset_Icc_self ht))

private lemma hasSum_sq_fourierCoeffOn_real {u : ℝ → ℝ} (hu : Continuous u) :
    HasSum (fun k : ℤ ↦ ‖AddCircle.fourierCoeffOn Real.two_pi_pos (fun t ↦ (u t : ℂ)) k‖ ^ 2)
      ((2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi), u t ^ 2) := by
  have h := AddCircle.hasSum_sq_fourierCoeffOn Real.two_pi_pos (memLp_two_Ioc_of_continuous hu)
  simpa only [sub_zero, smul_eq_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs] using h

private lemma fourierCoeffOn_hasDerivAt_real {u u' : ℝ → ℝ}
    (hu_per : Periodic u (2 * Real.pi)) (hu'_cont : Continuous u')
    (hderiv : ∀ t, HasDerivAt u (u' t) t) (k : ℤ) :
    AddCircle.fourierCoeffOn Real.two_pi_pos (fun t ↦ (u' t : ℂ)) k =
      Complex.I * (k : ℂ) * AddCircle.fourierCoeffOn Real.two_pi_pos (fun t ↦ (u t : ℂ)) k := by
  have hderivC : ∀ t, HasDerivAt (fun s : ℝ ↦ (u s : ℂ)) (u' t : ℂ) t :=
    fun t ↦ (hderiv t).ofReal_comp
  have hu_end : (u (2 * Real.pi) : ℂ) = (u 0 : ℂ) := by
    have := hu_per 0
    rw [zero_add] at this
    exact congrArg Complex.ofReal this
  rcases eq_or_ne k 0 with rfl | hk
  · simp only [Int.cast_zero, neg_zero, mul_zero, zero_mul, AddCircle.fourierCoeffOn_eq_integral,
      AddCircle.fourier_zero, one_smul, sub_zero]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hderivC t)
      (Continuous.intervalIntegrable (by fun_prop) _ _), hu_end, sub_self, smul_zero]
  · have h := AddCircle.fourierCoeffOn_of_hasDerivAt Real.two_pi_pos hk
      (f := fun t : ℝ ↦ (u t : ℂ)) (f' := fun t : ℝ ↦ (u' t : ℂ))
      (fun t _ ↦ hderivC t) (Continuous.intervalIntegrable (by fun_prop) _ _)
    rw [hu_end, sub_self, mul_zero, zero_sub, Complex.ofReal_zero, sub_zero] at h
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hkC : (k : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hk
    have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
    rw [h]
    push_cast
    field_simp

private lemma exists_deriv_resonantCompl (n : ℕ) {u u' : ℝ → ℝ}
    (hu'_cont : Continuous u') (hderiv : ∀ t, HasDerivAt u (u' t) t) :
    ∃ w' : ℝ → ℝ, Continuous w' ∧ ∀ t, HasDerivAt (resonantCompl n u) (w' t) t := by
  set A := (1 / Real.pi) * ∫ s in (0 : ℝ)..(2 * Real.pi), u s * Real.cos ((n : ℝ) * s)
  set B := (1 / Real.pi) * ∫ s in (0 : ℝ)..(2 * Real.pi), u s * Real.sin ((n : ℝ) * s)
  refine ⟨fun t ↦ u' t - (-A * (n : ℝ) * Real.sin ((n : ℝ) * t) +
    B * (n : ℝ) * Real.cos ((n : ℝ) * t)), by fun_prop, fun t ↦ ?_⟩
  have h1 : HasDerivAt (fun s ↦ (n : ℝ) * s) (n : ℝ) t := by
    simpa using (hasDerivAt_id t).const_mul (n : ℝ)
  have hcos : HasDerivAt (fun s ↦ A * Real.cos ((n : ℝ) * s))
      (-A * (n : ℝ) * Real.sin ((n : ℝ) * t)) t := by
    refine ((HasDerivAt.comp t (Real.hasDerivAt_cos _) h1).const_mul A).congr_deriv ?_
    ring
  have hsin : HasDerivAt (fun s ↦ B * Real.sin ((n : ℝ) * s))
      (B * (n : ℝ) * Real.cos ((n : ℝ) * t)) t := by
    refine ((HasDerivAt.comp t (Real.hasDerivAt_sin _) h1).const_mul B).congr_deriv ?_
    ring
  exact (hderiv t).sub (hcos.add hsin)

private lemma resonant_denom_bounds {n : ℕ} (hn : 1 ≤ n) {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1 / 2)
    {k : ℤ} (hkn : k ≠ (n : ℤ)) (hkneg : k ≠ -(n : ℤ)) :
    1 ≤ |(n : ℝ) ^ 2 + μ - (k : ℝ) ^ 2| ∧ |(k : ℝ)| ≤ |(n : ℝ) ^ 2 + μ - (k : ℝ) ^ 2| := by
  set m : ℕ := k.natAbs
  have hm_ne : m ≠ n := by
    intro hmn
    rcases Int.natAbs_eq k with hk | hk
    · exact hkn (by omega)
    · exact hkneg (by omega)
  have hk_abs : |(k : ℝ)| = (m : ℝ) := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  have hk_sq : (k : ℝ) ^ 2 = (m : ℝ) ^ 2 := by
    rw [← sq_abs, hk_abs]
  rw [hk_abs, hk_sq]
  rcases lt_or_gt_of_ne hm_ne with hlt | hgt
  · have hmn1 : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hlt
    have hdiff_ge : 2 * (m : ℝ) + 1 ≤ (n : ℝ) ^ 2 - (m : ℝ) ^ 2 := by nlinarith
    have hpos : 0 ≤ (n : ℝ) ^ 2 + μ - (m : ℝ) ^ 2 := by linarith
    rw [abs_of_nonneg hpos]
    constructor <;> linarith
  · have hnm1 : (n : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hgt
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hdiff_ge : (m : ℝ) + (n : ℝ) ≤ (m : ℝ) ^ 2 - (n : ℝ) ^ 2 := by nlinarith
    have hneg : (n : ℝ) ^ 2 + μ - (m : ℝ) ^ 2 ≤ 0 := by linarith
    rw [abs_of_nonpos hneg]
    constructor <;> linarith

private lemma resonant_sq_le_mul_denom {n : ℕ} (hn : 1 ≤ n)
    {k : ℤ} (hkn : k ≠ (n : ℤ)) (hkneg : k ≠ -(n : ℤ)) :
    (k : ℝ) ^ 2 ≤ ((n : ℝ) + 1) * |(n : ℝ) ^ 2 - (k : ℝ) ^ 2| := by
  set m : ℕ := k.natAbs
  have hm_ne : m ≠ n := by
    intro hmn
    rcases Int.natAbs_eq k with hk | hk
    · exact hkn (by omega)
    · exact hkneg (by omega)
  have hk_sq : (k : ℝ) ^ 2 = (m : ℝ) ^ 2 := by
    rw [← sq_abs, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  rw [hk_sq]
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  rcases lt_or_gt_of_ne hm_ne with hlt | hgt
  · have hmn1 : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hlt
    have hpos : 0 ≤ (n : ℝ) ^ 2 - (m : ℝ) ^ 2 := by nlinarith
    have hdiff : (n : ℝ) ≤ (n : ℝ) ^ 2 - (m : ℝ) ^ 2 := by nlinarith
    rw [abs_of_nonneg hpos]
    nlinarith
  · have hnm1 : (n : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hgt
    have hneg : (n : ℝ) ^ 2 - (m : ℝ) ^ 2 ≤ 0 := by nlinarith
    have hdiff : (n : ℝ) + 1 ≤ (m : ℝ) ^ 2 - (n : ℝ) ^ 2 - (n : ℝ) := by nlinarith
    rw [abs_of_nonpos hneg]
    nlinarith

private lemma avg_sq_le_sq_of_bound {f : ℝ → ℝ} {M : ℝ} (hM : ∀ t, |f t| ≤ M) :
    (2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi), f t ^ 2 ≤ M ^ 2 := by
  have hint : ∫ t in (0 : ℝ)..(2 * Real.pi), f t ^ 2 ≤
      ∫ _ in (0 : ℝ)..(2 * Real.pi), M ^ 2 := by
    by_cases hf : IntervalIntegrable (fun t ↦ f t ^ 2) volume 0 (2 * Real.pi)
    · refine intervalIntegral.integral_mono_on Real.two_pi_pos.le hf
        (Continuous.intervalIntegrable (by fun_prop) _ _) fun t _ ↦ ?_
      rw [← sq_abs]
      exact sq_le_sq' (by linarith [abs_nonneg (f t), hM t]) (hM t)
    · rw [intervalIntegral.integral_undef hf]
      exact intervalIntegral.integral_nonneg Real.two_pi_pos.le fun _ _ ↦ sq_nonneg M
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint
  have h2pi_pos := Real.two_pi_pos
  calc (2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi), f t ^ 2
    _ ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * M ^ 2) :=
      mul_le_mul_of_nonneg_left hint (inv_nonneg.mpr h2pi_pos.le)
    _ = M ^ 2 := by field_simp

/-- **Resonant-complement `C⁰` a priori bound A (shifted harmonic ODE).**
If `1 ≤ n`, `0 ≤ μ ≤ 1/2`, and `x` is a `2π`-periodic `C²` solution of
`x'' + (n² + μ) x = rhs` with `|rhs t| ≤ M`, then `|resonantCompl n x t| ≤ (1 + 2π) * M`
uniformly in `t` and independently of `μ`. -/
theorem abs_resonantCompl_le_of_shifted_ode {n : ℕ} (hn : 1 ≤ n) {μ : ℝ}
    (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1 / 2) {x x' x'' rhs : ℝ → ℝ}
    (hx_per : Periodic x (2 * Real.pi)) (hx'_per : Periodic x' (2 * Real.pi))
    (hx''_cont : Continuous x'') (hrhs_cont : Continuous rhs)
    (hx_deriv : ∀ t, HasDerivAt x (x' t) t) (hx'_deriv : ∀ t, HasDerivAt x' (x'' t) t)
    (hode : ∀ t, x'' t + ((n : ℝ) ^ 2 + μ) * x t = rhs t)
    {M : ℝ} (hM : ∀ t, |rhs t| ≤ M) (t : ℝ) :
    |resonantCompl n x t| ≤ (1 + 2 * Real.pi) * M := by
  have hx'_cont : Continuous x' :=
    continuous_iff_continuousAt.mpr fun r ↦ (hx'_deriv r).continuousAt
  have hx_cont : Continuous x := continuous_iff_continuousAt.mpr fun r ↦ (hx_deriv r).continuousAt
  have hM_nonneg : 0 ≤ M := (abs_nonneg (rhs 0)).trans (hM 0)
  obtain ⟨w', hw'_cont, hw'_deriv⟩ := exists_deriv_resonantCompl n hx'_cont hx_deriv
  have hw_cont : Continuous (resonantCompl n x) := continuous_resonantCompl n hx_cont
  have hw_per : Periodic (resonantCompl n x) (2 * Real.pi) := periodic_resonantCompl n hx_per
  have hmode : ∀ k : ℤ,
      ‖AddCircle.fourierCoeffOn Real.two_pi_pos (fun s ↦ (resonantCompl n x s : ℂ)) k‖ ≤
        ‖AddCircle.fourierCoeffOn Real.two_pi_pos (fun s ↦ (rhs s : ℂ)) k‖ ∧
      ‖AddCircle.fourierCoeffOn Real.two_pi_pos (fun s ↦ (w' s : ℂ)) k‖ ≤
        ‖AddCircle.fourierCoeffOn Real.two_pi_pos (fun s ↦ (rhs s : ℂ)) k‖ := by
    intro k
    rw [fourierCoeffOn_hasDerivAt_real hw_per hw'_cont hw'_deriv k]
    by_cases hk : k = (n : ℤ) ∨ k = -(n : ℤ)
    · rw [fourierCoeffOn_resonantCompl_eq_zero hn hx_cont hk]
      simp
    · push Not at hk
      rw [fourierCoeffOn_resonantCompl_eq n hx_cont hk.1 hk.2]
      have hode_eq : (fun s : ℝ ↦ (rhs s : ℂ)) =
          fun s ↦ (x'' s : ℂ) + (((n : ℝ) ^ 2 + μ : ℝ) : ℂ) * (x s : ℂ) := by
        ext s
        have := congrArg Complex.ofReal (hode s)
        simpa only [Complex.ofReal_add, Complex.ofReal_mul] using this.symm
      have hf_ode : AddCircle.fourierCoeffOn Real.two_pi_pos (fun s ↦ (rhs s : ℂ)) k =
          (((n : ℝ) ^ 2 + μ - (k : ℝ) ^ 2 : ℝ) : ℂ) *
            AddCircle.fourierCoeffOn Real.two_pi_pos (fun s ↦ (x s : ℂ)) k := by
        rw [hode_eq, TauCeti.fourierCoeffOn_add Real.two_pi_pos
          (Continuous.intervalIntegrable (by fun_prop) _ _)
          (Continuous.intervalIntegrable (by fun_prop) _ _),
          AddCircle.fourierCoeffOn_const_mul,
          fourierCoeffOn_hasDerivAt_real hx'_per hx''_cont hx'_deriv k,
          fourierCoeffOn_hasDerivAt_real hx_per hx'_cont hx_deriv k]
        have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
        push_cast
        linear_combination (k : ℂ) ^ 2 *
          AddCircle.fourierCoeffOn Real.two_pi_pos (fun s ↦ (x s : ℂ)) k * hI2
      have hnorm_eq : ‖AddCircle.fourierCoeffOn Real.two_pi_pos (fun s ↦ (rhs s : ℂ)) k‖ =
          |(n : ℝ) ^ 2 + μ - (k : ℝ) ^ 2| *
            ‖AddCircle.fourierCoeffOn Real.two_pi_pos (fun s ↦ (x s : ℂ)) k‖ := by
        rw [hf_ode, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      obtain ⟨h1, hk_le⟩ := resonant_denom_bounds hn hμ0 hμ1 hk.1 hk.2
      have hIk : ‖Complex.I * (k : ℂ) * AddCircle.fourierCoeffOn Real.two_pi_pos (fun s ↦
        (x s : ℂ)) k‖ =
          |(k : ℝ)| * ‖AddCircle.fourierCoeffOn Real.two_pi_pos (fun s ↦ (x s : ℂ)) k‖ := by
        rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast,
          ← Int.cast_abs, Int.cast_abs]
      rw [hnorm_eq, hIk]
      exact ⟨by nlinarith [norm_nonneg (AddCircle.fourierCoeffOn Real.two_pi_pos (fun s ↦
        (x s : ℂ)) k)],
        mul_le_mul_of_nonneg_right hk_le (norm_nonneg _)⟩
  have hPw := hasSum_sq_fourierCoeffOn_real hw_cont
  have hPw' := hasSum_sq_fourierCoeffOn_real hw'_cont
  have hPrhs := hasSum_sq_fourierCoeffOn_real hrhs_cont
  have hw_L2 :
      (2 * Real.pi)⁻¹ * ∫ s in (0 : ℝ)..(2 * Real.pi), resonantCompl n x s ^ 2 ≤ M ^ 2 := by
    have hsum : (2 * Real.pi)⁻¹ * ∫ s in (0 : ℝ)..(2 * Real.pi), resonantCompl n x s ^ 2 ≤
        (2 * Real.pi)⁻¹ * ∫ s in (0 : ℝ)..(2 * Real.pi), rhs s ^ 2 :=
      hasSum_mono hPw hPrhs fun k ↦ sq_le_sq'
        (by
          have hnn := norm_nonneg (AddCircle.fourierCoeffOn Real.two_pi_pos
            (fun s ↦ (resonantCompl n x s : ℂ)) k)
          linarith [(hmode k).1]) (hmode k).1
    exact hsum.trans (avg_sq_le_sq_of_bound hM)
  have hw'_L2 : (2 * Real.pi)⁻¹ * ∫ s in (0 : ℝ)..(2 * Real.pi), w' s ^ 2 ≤ M ^ 2 := by
    have hsum : (2 * Real.pi)⁻¹ * ∫ s in (0 : ℝ)..(2 * Real.pi), w' s ^ 2 ≤
        (2 * Real.pi)⁻¹ * ∫ s in (0 : ℝ)..(2 * Real.pi), rhs s ^ 2 :=
      hasSum_mono hPw' hPrhs fun k ↦ sq_le_sq'
        (by linarith [norm_nonneg (AddCircle.fourierCoeffOn Real.two_pi_pos (fun s ↦ (w' s : ℂ)) k),
          (hmode k).2]) (hmode k).2
    exact hsum.trans (avg_sq_le_sq_of_bound hM)
  have hsq1 :
      Real.sqrt ((2 * Real.pi)⁻¹ * ∫ s in (0 : ℝ)..(2 * Real.pi), resonantCompl n x s ^ 2) ≤ M :=
    (Real.sqrt_le_sqrt hw_L2).trans_eq (Real.sqrt_sq hM_nonneg)
  have hsq2 : Real.sqrt ((2 * Real.pi)⁻¹ * ∫ s in (0 : ℝ)..(2 * Real.pi), w' s ^ 2) ≤ M :=
    (Real.sqrt_le_sqrt hw'_L2).trans_eq (Real.sqrt_sq hM_nonneg)
  have hsob := abs_le_of_L2_and_deriv_L2 hw_per hw'_cont hw'_deriv t
  nlinarith [Real.pi_pos]

/-- **Resonant-complement `C⁰` a priori bound B (damped Liénard-form ODE).**
If `1 ≤ n`, `c : ℝ`, and `x` is a `2π`-periodic `C²` solution of
`x'' + c x' + n² x = p' + q` with `2π`-periodic `C¹` function `p`, `|p t| ≤ M_p`, and
`|q t| ≤ M_q`, then
`|resonantCompl n x t| ≤ √2 * ((1 + 2π(n + 1)) * M_p + (1 + 2π) * M_q)`
uniformly in `t` and independently of `c`. -/
theorem abs_resonantCompl_le_of_damped_deriv_ode {n : ℕ} (hn : 1 ≤ n) (c : ℝ)
    {x x' x'' p p' q : ℝ → ℝ}
    (hx_per : Periodic x (2 * Real.pi)) (hx'_per : Periodic x' (2 * Real.pi))
    (hp_per : Periodic p (2 * Real.pi))
    (hx''_cont : Continuous x'') (hp'_cont : Continuous p') (hq_cont : Continuous q)
    (hx_deriv : ∀ t, HasDerivAt x (x' t) t) (hx'_deriv : ∀ t, HasDerivAt x' (x'' t) t)
    (hp_deriv : ∀ t, HasDerivAt p (p' t) t)
    (hode : ∀ t, x'' t + c * x' t + (n : ℝ) ^ 2 * x t = p' t + q t)
    {M_p M_q : ℝ} (hMp : ∀ t, |p t| ≤ M_p) (hMq : ∀ t, |q t| ≤ M_q) (t : ℝ) :
    |resonantCompl n x t| ≤
      Real.sqrt 2 * ((1 + 2 * Real.pi * ((n : ℝ) + 1)) * M_p + (1 + 2 * Real.pi) * M_q) := by
  have hx'_cont : Continuous x' :=
    continuous_iff_continuousAt.mpr fun r ↦ (hx'_deriv r).continuousAt
  have hx_cont : Continuous x := continuous_iff_continuousAt.mpr fun r ↦ (hx_deriv r).continuousAt
  have hp_cont : Continuous p := continuous_iff_continuousAt.mpr fun r ↦ (hp_deriv r).continuousAt
  have hMp0 : 0 ≤ M_p := (abs_nonneg (p 0)).trans (hMp 0)
  have hMq0 : 0 ≤ M_q := (abs_nonneg (q 0)).trans (hMq 0)
  obtain ⟨w', hw'_cont, hw'_deriv⟩ := exists_deriv_resonantCompl n hx'_cont hx_deriv
  have hw_cont : Continuous (resonantCompl n x) := continuous_resonantCompl n hx_cont
  have hw_per : Periodic (resonantCompl n x) (2 * Real.pi) := periodic_resonantCompl n hx_per
  have hmode : ∀ k : ℤ,
      ‖AddCircle.fourierCoeffOn Real.two_pi_pos (fun s ↦ (resonantCompl n x s : ℂ)) k‖ ^ 2 ≤
        2 * ‖AddCircle.fourierCoeffOn Real.two_pi_pos (fun s ↦ (p s : ℂ)) k‖ ^ 2 +
        2 * ‖AddCircle.fourierCoeffOn Real.two_pi_pos (fun s ↦ (q s : ℂ)) k‖ ^ 2 ∧
      ‖AddCircle.fourierCoeffOn Real.two_pi_pos (fun s ↦ (w' s : ℂ)) k‖ ^ 2 ≤
        2 * ((n : ℝ) +
          1) ^ 2 * ‖AddCircle.fourierCoeffOn Real.two_pi_pos (fun s ↦ (p s : ℂ)) k‖ ^ 2 +
        2 * ‖AddCircle.fourierCoeffOn Real.two_pi_pos (fun s ↦ (q s : ℂ)) k‖ ^ 2 := by
    intro k
    rw [fourierCoeffOn_hasDerivAt_real hw_per hw'_cont hw'_deriv k]
    set pk := ‖AddCircle.fourierCoeffOn Real.two_pi_pos (fun s ↦ (p s : ℂ)) k‖
    set qk := ‖AddCircle.fourierCoeffOn Real.two_pi_pos (fun s ↦ (q s : ℂ)) k‖
    by_cases hk : k = (n : ℤ) ∨ k = -(n : ℤ)
    · rw [fourierCoeffOn_resonantCompl_eq_zero hn hx_cont hk]
      simp only [norm_zero, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      exact ⟨by positivity, by positivity⟩
    · push Not at hk
      rw [fourierCoeffOn_resonantCompl_eq n hx_cont hk.1 hk.2]
      set xk := ‖AddCircle.fourierCoeffOn Real.two_pi_pos (fun s ↦ (x s : ℂ)) k‖
      have hode_eq :
          (fun s : ℝ ↦ (x'' s : ℂ) + (c : ℂ) * (x' s : ℂ) + ((n : ℝ) ^ 2 : ℂ) * (x s : ℂ)) =
          fun s ↦ (p' s : ℂ) + (q s : ℂ) := by
        ext s
        have := congrArg Complex.ofReal (hode s)
        simpa only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow] using this
      have hlhs : AddCircle.fourierCoeffOn Real.two_pi_pos
            (fun s : ℝ ↦ (x'' s : ℂ) + (c : ℂ) * (x' s : ℂ) + ((n : ℝ) ^ 2 : ℂ) * (x s : ℂ)) k =
          ((((n : ℝ) ^ 2 - (k : ℝ) ^ 2 : ℝ) : ℂ) + Complex.I * ((c * (k : ℝ) : ℝ) : ℂ)) *
            AddCircle.fourierCoeffOn Real.two_pi_pos (fun s ↦ (x s : ℂ)) k := by
        rw [TauCeti.fourierCoeffOn_add Real.two_pi_pos
          (Continuous.intervalIntegrable (by fun_prop) _ _)
          (Continuous.intervalIntegrable (by fun_prop) _ _),
          TauCeti.fourierCoeffOn_add Real.two_pi_pos
          (Continuous.intervalIntegrable (by fun_prop) _ _)
          (Continuous.intervalIntegrable (by fun_prop) _ _),
          AddCircle.fourierCoeffOn_const_mul, AddCircle.fourierCoeffOn_const_mul,
          fourierCoeffOn_hasDerivAt_real hx'_per hx''_cont hx'_deriv k,
          fourierCoeffOn_hasDerivAt_real hx_per hx'_cont hx_deriv k]
        have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
        push_cast
        linear_combination (k : ℂ) ^ 2 *
          AddCircle.fourierCoeffOn Real.two_pi_pos (fun s ↦ (x s : ℂ)) k * hI2
      have hrhs : AddCircle.fourierCoeffOn Real.two_pi_pos (fun s : ℝ ↦ (p' s : ℂ) + (q s : ℂ)) k =
          Complex.I * (k : ℂ) * AddCircle.fourierCoeffOn Real.two_pi_pos (fun s ↦ (p s : ℂ)) k +
          AddCircle.fourierCoeffOn Real.two_pi_pos (fun s ↦ (q s : ℂ)) k := by
        rw [TauCeti.fourierCoeffOn_add Real.two_pi_pos
          (Continuous.intervalIntegrable (by fun_prop) _ _)
          (Continuous.intervalIntegrable (by fun_prop) _ _),
          fourierCoeffOn_hasDerivAt_real hp_per hp'_cont hp_deriv k]
      rw [hode_eq, hrhs] at hlhs
      set z : ℂ := (((n : ℝ) ^ 2 - (k : ℝ) ^ 2 : ℝ) : ℂ) + Complex.I * ((c * (k : ℝ) : ℝ) : ℂ)
      have hz_ge : |(n : ℝ) ^ 2 - (k : ℝ) ^ 2| ≤ ‖z‖ := by
        have hre : z.re = (n : ℝ) ^ 2 - (k : ℝ) ^ 2 := by
          simp only [z, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
            Complex.I_im, Complex.ofReal_im]
          ring
        rw [← hre]
        exact Complex.abs_re_le_norm z
      have htri : ‖z‖ * xk ≤ |(k : ℝ)| * pk + qk := by
        have hnorm : ‖z * AddCircle.fourierCoeffOn Real.two_pi_pos (fun s ↦ (x s : ℂ)) k‖ ≤
            ‖Complex.I * (k : ℂ) * AddCircle.fourierCoeffOn Real.two_pi_pos (fun s ↦ (p s : ℂ)) k‖ +
              qk := by
          rw [← hlhs]
          exact norm_add_le _ _
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast] at hnorm
        simpa [xk, pk] using hnorm
      have hbase : |(n : ℝ) ^ 2 - (k : ℝ) ^ 2| * xk ≤ |(k : ℝ)| * pk + qk :=
        (mul_le_mul_of_nonneg_right hz_ge (norm_nonneg _)).trans htri
      obtain ⟨h1, hk_le⟩ := resonant_denom_bounds hn le_rfl (by norm_num) hk.1 hk.2
      simp only [add_zero] at h1 hk_le
      have hsq_le := resonant_sq_le_mul_denom hn hk.1 hk.2
      have hdenom_pos : 0 < |(n : ℝ) ^ 2 - (k : ℝ) ^ 2| := by linarith
      have hxk_le : xk ≤ pk + qk := by
        have h1' : |(n : ℝ) ^ 2 - (k : ℝ) ^ 2| * xk ≤
            |(n : ℝ) ^ 2 - (k : ℝ) ^ 2| * (pk + qk) := by
          nlinarith [norm_nonneg (AddCircle.fourierCoeffOn Real.two_pi_pos (fun s ↦ (p s : ℂ)) k),
            norm_nonneg (AddCircle.fourierCoeffOn Real.two_pi_pos (fun s ↦ (q s : ℂ)) k)]
        exact le_of_mul_le_mul_left h1' hdenom_pos
      have hk_xk_le : |(k : ℝ)| * xk ≤ ((n : ℝ) + 1) * pk + qk := by
        have hmul := mul_le_mul_of_nonneg_left hbase (abs_nonneg (k : ℝ))
        have h2' : |(n : ℝ) ^ 2 - (k : ℝ) ^ 2| * (|(k : ℝ)| * xk) ≤
            |(n : ℝ) ^ 2 - (k : ℝ) ^ 2| * (((n : ℝ) + 1) * pk + qk) := by
          have hk2 : |(k : ℝ)| * |(k : ℝ)| = (k : ℝ) ^ 2 := by rw [← sq, sq_abs]
          nlinarith [norm_nonneg (AddCircle.fourierCoeffOn Real.two_pi_pos (fun s ↦ (p s : ℂ)) k),
            norm_nonneg (AddCircle.fourierCoeffOn Real.two_pi_pos (fun s ↦ (q s : ℂ)) k)]
        exact le_of_mul_le_mul_left h2' hdenom_pos
      have hIk : ‖Complex.I * (k : ℂ) * AddCircle.fourierCoeffOn Real.two_pi_pos (fun s ↦
        (x s : ℂ)) k‖ =
          |(k : ℝ)| * xk := by
        rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast]
      rw [hIk]
      have hxk0 : 0 ≤ xk := norm_nonneg _
      have hpk0 : 0 ≤ pk := norm_nonneg _
      have hqk0 : 0 ≤ qk := norm_nonneg _
      constructor
      · have hsq : xk ^ 2 ≤ (pk + qk) ^ 2 := sq_le_sq' (by linarith) hxk_le
        nlinarith [sq_nonneg (pk - qk)]
      · have hn1 : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
        have hk_xk0 : 0 ≤ |(k : ℝ)| * xk := mul_nonneg (abs_nonneg _) hxk0
        have hsq : (|(k : ℝ)| * xk) ^ 2 ≤ (((n : ℝ) + 1) * pk + qk) ^ 2 :=
          sq_le_sq' (by nlinarith) hk_xk_le
        nlinarith [sq_nonneg (((n : ℝ) + 1) * pk - qk)]
  have hPw := hasSum_sq_fourierCoeffOn_real hw_cont
  have hPw' := hasSum_sq_fourierCoeffOn_real hw'_cont
  have hPp := hasSum_sq_fourierCoeffOn_real hp_cont
  have hPq := hasSum_sq_fourierCoeffOn_real hq_cont
  have hMp_L2 := avg_sq_le_sq_of_bound hMp
  have hMq_L2 := avg_sq_le_sq_of_bound hMq
  have hw_L2 : (2 * Real.pi)⁻¹ * ∫ s in (0 : ℝ)..(2 * Real.pi), resonantCompl n x s ^ 2 ≤
      2 * (M_p + M_q) ^ 2 := by
    have hrhs_sum := (hPp.mul_left 2).add (hPq.mul_left 2)
    have hsum := hasSum_mono hPw hrhs_sum fun k ↦ (hmode k).1
    nlinarith
  have hw'_L2 : (2 * Real.pi)⁻¹ * ∫ s in (0 : ℝ)..(2 * Real.pi), w' s ^ 2 ≤
      2 * (((n : ℝ) + 1) * M_p + M_q) ^ 2 := by
    have hrhs_sum := (hPp.mul_left (2 * ((n : ℝ) + 1) ^ 2)).add (hPq.mul_left 2)
    have hsum := hasSum_mono hPw' hrhs_sum fun k ↦ (hmode k).2
    nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1) (mul_nonneg hMp0 hMq0)]
  have hsq1 : Real.sqrt ((2 * Real.pi)⁻¹ * ∫ s in (0 : ℝ)..(2 * Real.pi), resonantCompl n x s ^ 2) ≤
      Real.sqrt 2 * (M_p + M_q) := by
    calc Real.sqrt ((2 * Real.pi)⁻¹ * ∫ s in (0 : ℝ)..(2 * Real.pi), resonantCompl n x s ^ 2)
      _ ≤ Real.sqrt (2 * (M_p + M_q) ^ 2) := Real.sqrt_le_sqrt hw_L2
      _ = Real.sqrt 2 * Real.sqrt ((M_p + M_q) ^ 2) := Real.sqrt_mul (by norm_num) _
      _ = Real.sqrt 2 * (M_p + M_q) := by rw [Real.sqrt_sq (by linarith)]
  have hsq2 : Real.sqrt ((2 * Real.pi)⁻¹ * ∫ s in (0 : ℝ)..(2 * Real.pi), w' s ^ 2) ≤
      Real.sqrt 2 * (((n : ℝ) + 1) * M_p + M_q) := by
    calc Real.sqrt ((2 * Real.pi)⁻¹ * ∫ s in (0 : ℝ)..(2 * Real.pi), w' s ^ 2)
      _ ≤ Real.sqrt (2 * (((n : ℝ) + 1) * M_p + M_q) ^ 2) := Real.sqrt_le_sqrt hw'_L2
      _ = Real.sqrt 2 * Real.sqrt ((((n : ℝ) + 1) * M_p + M_q) ^ 2) :=
        Real.sqrt_mul (by norm_num) _
      _ = Real.sqrt 2 * (((n : ℝ) + 1) * M_p + M_q) := by
        rw [Real.sqrt_sq (by positivity)]
  have hsob := abs_le_of_L2_and_deriv_L2 hw_per hw'_cont hw'_deriv t
  nlinarith [Real.pi_pos]

/-! ### 3. Non-Vacuity Witnesses -/

/-- Non-vacuity witness (kernel): for `1 ≤ n`, `resonantCompl n` annihilates `cos (n t)`. -/
theorem resonantCompl_cos_eq_zero {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    resonantCompl n (fun s ↦ Real.cos ((n : ℝ) * s)) t = 0 := by
  simp only [resonantCompl_apply, resonantProj_apply]
  rw [integral_cos_mul_sq_two_pi hn, integral_cos_mul_sin_two_pi hn]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

/-- Non-vacuity witness (fixed point): for `1 ≤ n`, `resonantCompl n` fixes the constant
function `1`. -/
theorem resonantCompl_const_one {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    resonantCompl n (fun _ ↦ 1) t = 1 := by
  simp only [resonantCompl_apply, resonantProj_apply, one_mul]
  rw [integral_cos_nat_mul_two_pi hn, integral_sin_nat_mul_two_pi hn]
  simp

end PaperLib.ODE
