module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Resonant Liénard Oscillators: Trigonometric Integrals, IBP Identities, and Energy Bounds

This module provides foundational analytic infrastructure for forced resonant Liénard oscillators
`x'' + f(x) x' + g(x) + n^2 x = e(t)` with `2π`-periodic forcing:

1. **Core definitions**: the Liénard primitive `PaperLib.ODE.lienardPrimitive`, the `n`-th
   cosine/sine Fourier coefficients and amplitude (`PaperLib.ODE.fourierCosCoeff`,
   `PaperLib.ODE.fourierSinCoeff`, `PaperLib.ODE.fourierAmp`), and global, periodic, and
   compact-interval solution predicates (`PaperLib.ODE.IsResonantOscillatorSol`,
   `PaperLib.ODE.IsPeriodicResonantSol`, `PaperLib.ODE.IsResonantOscillatorSolIcc`).
2. **Phase-amplitude representation and positive/negative trigonometric integrals**: reduction of
   `a cos θ + b sin θ` to `√(a^2 + b^2) cos(θ - δ)`, exact evaluations of integrals of
   `cos(n t - φ)`, `sin(n t - φ)`, and their absolute values over positive/negative loci in
   `(0, 2π)` for all nonzero `n : ℤ`, sharp (non-strict and strict) integral-splitting bounds for
   bounded continuous functions, and the uniform large-amplitude asymptotic lower bound
   `PaperLib.ODE.exists_large_amp_integral_mul_cos_ge`.
3. **Resonant integration-by-parts identity**: the Liénard–Lyapunov functional
   `PaperLib.ODE.resonantLyapunov`, the exact period-increment identity
   `PaperLib.ODE.resonant_ibp_identity_Icc`, and its periodic specialization
   `PaperLib.ODE.resonant_ibp_identity_periodic`.
4. **Discrete Lyapunov divergence and a priori energy bounds**: the Alonso–Ortega discrete
   divergence lemma `PaperLib.ODE.tendsto_norm_iterate_atTop_of_lyapunov` on proper normed spaces,
   the two-sided Liénard energy bound `PaperLib.ODE.lienardEnergy_bound_Icc` (without a lower bound
   on `f`), and the forward energy bound `PaperLib.ODE.energy_bound_Icc_of_lower_bound` under
   `f(x) ≥ α`.
5. **Non-vacuity and sharpness verifications**: concrete verifications for `n = 1` and `n = 0`
   (`PaperLib.ODE.integral_posCosSet_witness_one`, `PaperLib.ODE.integral_posCosSet_zero_ne_two`)
   and an internal `2π`-periodic damped resonant solution check.

## Main declarations

- `PaperLib.ODE.lienardPrimitive`, `PaperLib.ODE.hasDerivAt_lienardPrimitive`,
  `PaperLib.ODE.continuous_lienardPrimitive`: antiderivative `F(x) = ∫_0^x f(z) dz` and its
  regularity.
- `PaperLib.ODE.fourierCosCoeff`, `PaperLib.ODE.fourierSinCoeff`, `PaperLib.ODE.fourierAmp`,
  `PaperLib.ODE.fourierAmp_nonneg`, `PaperLib.ODE.fourierAmp_eq_zero_iff`: `n`-th trigonometric
  Fourier integrals and amplitude.
- `PaperLib.ODE.IsResonantOscillatorSol`, `PaperLib.ODE.IsPeriodicResonantSol`,
  `PaperLib.ODE.IsResonantOscillatorSolIcc`: global, `2π`-periodic, and closed-interval solution
  predicates with regularity, shift, and restriction APIs.
- `PaperLib.ODE.exists_phase_cos_eq`, `PaperLib.ODE.cos_sin_eq_of_phase_cos_eq`: phase-amplitude
  representation.
- `PaperLib.ODE.posCosSet`, `PaperLib.ODE.negCosSet`, `PaperLib.ODE.posSinSet`,
  `PaperLib.ODE.negSinSet`, `PaperLib.ODE.integral_posCosSet_eq_two`,
  `PaperLib.ODE.integral_negCosSet_eq_neg_two`, `PaperLib.ODE.integral_posSinSet_eq_two`,
  `PaperLib.ODE.integral_negSinSet_eq_neg_two`, `PaperLib.ODE.integral_abs_cos_eq_four`,
  `PaperLib.ODE.integral_abs_sin_eq_four`: exact positive/negative and absolute trigonometric
  integrals for all `n : ℤ`, `n ≠ 0`.
- `PaperLib.ODE.integral_mul_cos_le_two_mul_sub`,
  `PaperLib.ODE.integral_mul_cos_lt_two_mul_sub_of_continuous_lt`,
  `PaperLib.ODE.integral_mul_sin_le_two_mul_sub`,
  `PaperLib.ODE.integral_mul_sin_lt_two_mul_sub_of_continuous_lt`,
  `PaperLib.ODE.exists_large_amp_integral_mul_cos_ge`: sharp integral-splitting and large-amplitude
  bounds.
- `PaperLib.ODE.resonantLyapunov`, `PaperLib.ODE.resonant_ibp_identity_Icc`,
  `PaperLib.ODE.resonant_ibp_identity_periodic`: resonant Lyapunov functional and
  integration-by-parts identities.
- `PaperLib.ODE.tendsto_norm_iterate_atTop_of_lyapunov`: Alonso–Ortega discrete divergence lemma.
- `PaperLib.ODE.lienardEnergy`, `PaperLib.ODE.lienardEnergy_le_exp_mul`,
  `PaperLib.ODE.lienardEnergy_bound_Icc`, `PaperLib.ODE.energy_bound_Icc_of_lower_bound`: Liénard
  and lower-bounded damping energy estimates.
- `PaperLib.ODE.integral_posCosSet_witness_one`, `PaperLib.ODE.integral_posCosSet_zero_ne_two`:
  positive and sharpness verifications.

## References

* Philip Korman, Yi Li, *Nonlinear oscillators at resonance with periodic forcing*,
  arXiv:2512.14940 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set Topology

namespace PaperLib.ODE

/-! ### 1. Core Definitions and Solution Predicates -/

/-- The Liénard primitive `F(x) = ∫_0^x f(z) dz`. -/
@[expose] noncomputable def lienardPrimitive (f : ℝ → ℝ) (x : ℝ) : ℝ := ∫ z in (0 : ℝ)..x, f z

/-- Explicit defining formula for `PaperLib.ODE.lienardPrimitive`. -/
theorem lienardPrimitive_def (f : ℝ → ℝ) :
    lienardPrimitive f = fun x ↦ ∫ z in (0 : ℝ)..x, f z := rfl

@[grind =]
theorem lienardPrimitive_apply (f : ℝ → ℝ) (x : ℝ) :
    lienardPrimitive f x = ∫ z in (0 : ℝ)..x, f z := rfl

@[simp, grind =]
theorem lienardPrimitive_zero (f : ℝ → ℝ) : lienardPrimitive f 0 = 0 := by
  rw [lienardPrimitive_apply, intervalIntegral.integral_same]

@[simp, grind =]
theorem lienardPrimitive_const_zero (x : ℝ) : lienardPrimitive 0 x = 0 := by
  rw [lienardPrimitive_apply]; exact intervalIntegral.integral_zero

/-- The Liénard primitive of a continuous function `f` has derivative `f` everywhere. -/
theorem hasDerivAt_lienardPrimitive {f : ℝ → ℝ} (hf : Continuous f) (x : ℝ) :
    HasDerivAt (lienardPrimitive f) (f x) x := by
  rw [lienardPrimitive_def]
  exact intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 x)
    (hf.stronglyMeasurableAtFilter volume (𝓝 x)) hf.continuousAt

/-- The Liénard primitive of a continuous function is continuous. -/
theorem continuous_lienardPrimitive {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous (lienardPrimitive f) :=
  continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_lienardPrimitive hf x).continuousAt

/-- The `n`-th unnormalized cosine Fourier integral `∫_0^{2π} e(t) cos(n t) dt`. -/
@[expose] noncomputable def fourierCosCoeff (e : ℝ → ℝ) (n : ℕ) : ℝ :=
  ∫ t in (0 : ℝ)..(2 * Real.pi), e t * Real.cos ((n : ℝ) * t)

/-- Explicit defining formula for `PaperLib.ODE.fourierCosCoeff`. -/
theorem fourierCosCoeff_def (e : ℝ → ℝ) :
    fourierCosCoeff e = fun n : ℕ ↦ ∫ t in (0 : ℝ)..(2 * Real.pi), e t * Real.cos ((n : ℝ) * t) :=
  rfl

@[simp, grind =]
theorem fourierCosCoeff_apply (e : ℝ → ℝ) (n : ℕ) :
    fourierCosCoeff e n = ∫ t in (0 : ℝ)..(2 * Real.pi), e t * Real.cos ((n : ℝ) * t) := rfl

/-- The `n`-th unnormalized sine Fourier integral `∫_0^{2π} e(t) sin(n t) dt`. -/
@[expose] noncomputable def fourierSinCoeff (e : ℝ → ℝ) (n : ℕ) : ℝ :=
  ∫ t in (0 : ℝ)..(2 * Real.pi), e t * Real.sin ((n : ℝ) * t)

/-- Explicit defining formula for `PaperLib.ODE.fourierSinCoeff`. -/
theorem fourierSinCoeff_def (e : ℝ → ℝ) :
    fourierSinCoeff e = fun n : ℕ ↦ ∫ t in (0 : ℝ)..(2 * Real.pi), e t * Real.sin ((n : ℝ) * t) :=
  rfl

@[simp, grind =]
theorem fourierSinCoeff_apply (e : ℝ → ℝ) (n : ℕ) :
    fourierSinCoeff e n = ∫ t in (0 : ℝ)..(2 * Real.pi), e t * Real.sin ((n : ℝ) * t) := rfl

/-- The `n`-th unnormalized Fourier amplitude `√(a_n^2 + b_n^2)`. -/
@[expose] noncomputable def fourierAmp (e : ℝ → ℝ) (n : ℕ) : ℝ :=
  Real.sqrt (fourierCosCoeff e n ^ 2 + fourierSinCoeff e n ^ 2)

/-- Explicit defining formula for `PaperLib.ODE.fourierAmp`. -/
theorem fourierAmp_def (e : ℝ → ℝ) :
    fourierAmp e = fun n ↦ Real.sqrt (fourierCosCoeff e n ^ 2 + fourierSinCoeff e n ^ 2) := rfl

@[simp, grind =]
theorem fourierAmp_apply (e : ℝ → ℝ) (n : ℕ) :
    fourierAmp e n = Real.sqrt (fourierCosCoeff e n ^ 2 + fourierSinCoeff e n ^ 2) := rfl

/-- The `n`-th Fourier amplitude is nonnegative. -/
theorem fourierAmp_nonneg (e : ℝ → ℝ) (n : ℕ) : 0 ≤ fourierAmp e n := Real.sqrt_nonneg _

/-- The `n`-th Fourier amplitude vanishes iff both cosine and sine coefficients vanish. -/
theorem fourierAmp_eq_zero_iff (e : ℝ → ℝ) (n : ℕ) :
    fourierAmp e n = 0 ↔ fourierCosCoeff e n = 0 ∧ fourierSinCoeff e n = 0 := by
  rw [fourierAmp_apply, Real.sqrt_eq_zero (by positivity),
    add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _), sq_eq_zero_iff, sq_eq_zero_iff]

/-- Global classical solution of `x'' + f(x) x' + g(x) + n^2 x = e(t)` on `ℝ`. -/
@[expose] def IsResonantOscillatorSol (f g : ℝ → ℝ) (n : ℕ) (e x : ℝ → ℝ) : Prop :=
  (∀ t, HasDerivAt x (deriv x t) t) ∧
  (∀ t, HasDerivAt (deriv x) (-f (x t) * deriv x t - g (x t) - (n : ℝ) ^ 2 * x t + e t) t)

/-- Explicit defining formula for `PaperLib.ODE.IsResonantOscillatorSol`. -/
theorem isResonantOscillatorSol_def (f g : ℝ → ℝ) (n : ℕ) (e x : ℝ → ℝ) :
    IsResonantOscillatorSol f g n e x =
      ((∀ t, HasDerivAt x (deriv x t) t) ∧
        (∀ t, HasDerivAt (deriv x) (-f (x t) * deriv x t - g (x t) - (n : ℝ) ^ 2 * x t + e t) t)) :=
  rfl

@[grind =]
theorem isResonantOscillatorSol_iff (f g : ℝ → ℝ) (n : ℕ) (e x : ℝ → ℝ) :
    IsResonantOscillatorSol f g n e x ↔
      (∀ t, HasDerivAt x (deriv x t) t) ∧
      (∀ t, HasDerivAt (deriv x) (-f (x t) * deriv x t - g (x t) - (n : ℝ) ^ 2 * x t + e t) t) :=
  Iff.rfl

/-- Existential characterization of `PaperLib.ODE.IsResonantOscillatorSol` with an explicit
velocity `x'`. -/
theorem isResonantOscillatorSol_iff_exists (f g : ℝ → ℝ) (n : ℕ) (e x : ℝ → ℝ) :
    IsResonantOscillatorSol f g n e x ↔
      ∃ x' : ℝ → ℝ, (∀ t, HasDerivAt x (x' t) t) ∧
        (∀ t, HasDerivAt x' (-f (x t) * x' t - g (x t) - (n : ℝ) ^ 2 * x t + e t) t) := by
  refine ⟨fun h ↦ ⟨deriv x, h.1, h.2⟩, ?_⟩
  rintro ⟨x', hx, hx'⟩
  have hxeq : x' = deriv x := funext fun t ↦ (hx t).deriv.symm
  subst hxeq; exact ⟨hx, hx'⟩

namespace IsResonantOscillatorSol

variable {f g : ℝ → ℝ} {n : ℕ} {e x : ℝ → ℝ}

/-- First-derivative relation at `t` for a global resonant oscillator solution. -/
theorem hasDerivAt (h : IsResonantOscillatorSol f g n e x) (t : ℝ) :
    HasDerivAt x (deriv x t) t := h.1 t

/-- Second-derivative relation at `t` for a global resonant oscillator solution. -/
theorem hasDerivAt_deriv (h : IsResonantOscillatorSol f g n e x) (t : ℝ) :
    HasDerivAt (deriv x) (-f (x t) * deriv x t - g (x t) - (n : ℝ) ^ 2 * x t + e t) t := h.2 t

/-- Every global resonant oscillator solution is differentiable everywhere. -/
theorem differentiable (h : IsResonantOscillatorSol f g n e x) : Differentiable ℝ x :=
  fun t ↦ (h.1 t).differentiableAt

/-- The derivative of a global resonant oscillator solution is differentiable everywhere. -/
theorem differentiable_deriv (h : IsResonantOscillatorSol f g n e x) :
    Differentiable ℝ (deriv x) := fun t ↦ (h.2 t).differentiableAt

/-- Every global resonant oscillator solution is continuous. -/
theorem continuous (h : IsResonantOscillatorSol f g n e x) : Continuous x :=
  h.differentiable.continuous

/-- The derivative of a global resonant oscillator solution is continuous. -/
theorem continuous_deriv (h : IsResonantOscillatorSol f g n e x) : Continuous (deriv x) :=
  h.differentiable_deriv.continuous

/-- Pointwise differential equation satisfied by a global resonant oscillator solution. -/
theorem eq_ode (h : IsResonantOscillatorSol f g n e x) (t : ℝ) :
    deriv (deriv x) t + f (x t) * deriv x t + g (x t) + (n : ℝ) ^ 2 * x t = e t := by
  linarith [(h.2 t).deriv]

/-- Integer-period time shifts preserve solutions when `e` is `2π`-periodic. -/
theorem shift (h : IsResonantOscillatorSol f g n e x) (he : Function.Periodic e (2 * Real.pi))
    (k : ℤ) : IsResonantOscillatorSol f g n e (fun t ↦ x (t + 2 * Real.pi * (k : ℝ))) := by
  rw [isResonantOscillatorSol_iff_exists]
  refine ⟨fun t ↦ deriv x (t + 2 * Real.pi * (k : ℝ)), fun t ↦ ?_, fun t ↦ ?_⟩
  · have hd := (h.1 (t + 2 * Real.pi * (k : ℝ))).comp t
      ((hasDerivAt_id t).add_const (2 * Real.pi * (k : ℝ)))
    rw [mul_one] at hd; exact hd
  · have hper : e (t + 2 * Real.pi * (k : ℝ)) = e t := by
      simpa [mul_comm] using he.int_mul k t
    have hd := (h.2 (t + 2 * Real.pi * (k : ℝ))).comp t
      ((hasDerivAt_id t).add_const (2 * Real.pi * (k : ℝ)))
    rw [mul_one, hper] at hd; exact hd

/-- Chain-rule derivative of the composed Liénard primitive `t ↦ F(x(t))`. -/
theorem hasDerivAt_lienardPrimitive_comp (h : IsResonantOscillatorSol f g n e x)
    (hf : Continuous f) (t : ℝ) :
    HasDerivAt (fun s ↦ lienardPrimitive f (x s)) (f (x t) * deriv x t) t :=
  (hasDerivAt_lienardPrimitive hf (x t)).comp t (h.1 t)

end IsResonantOscillatorSol

/-- A `2π`-periodic global classical solution of the resonant Liénard oscillator. -/
@[expose] def IsPeriodicResonantSol (f g : ℝ → ℝ) (n : ℕ) (e x : ℝ → ℝ) : Prop :=
  IsResonantOscillatorSol f g n e x ∧ Function.Periodic x (2 * Real.pi)

/-- Explicit defining formula for `PaperLib.ODE.IsPeriodicResonantSol`. -/
theorem isPeriodicResonantSol_def (f g : ℝ → ℝ) (n : ℕ) (e x : ℝ → ℝ) :
    IsPeriodicResonantSol f g n e x =
      (IsResonantOscillatorSol f g n e x ∧ Function.Periodic x (2 * Real.pi)) := rfl

@[simp, grind =]
theorem isPeriodicResonantSol_iff (f g : ℝ → ℝ) (n : ℕ) (e x : ℝ → ℝ) :
    IsPeriodicResonantSol f g n e x ↔
      IsResonantOscillatorSol f g n e x ∧ Function.Periodic x (2 * Real.pi) := Iff.rfl

/-- The derivative of a `2π`-periodic resonant oscillator solution is `2π`-periodic. -/
theorem IsPeriodicResonantSol.periodic_deriv {f g : ℝ → ℝ} {n : ℕ} {e x : ℝ → ℝ}
    (h : IsPeriodicResonantSol f g n e x) : Function.Periodic (deriv x) (2 * Real.pi) := by
  intro t
  have h1 : HasDerivAt (fun s ↦ x (s + 2 * Real.pi)) (deriv x (t + 2 * Real.pi)) t := by
    have hd := (h.1.1 (t + 2 * Real.pi)).comp t ((hasDerivAt_id t).add_const (2 * Real.pi))
    rw [mul_one] at hd; exact hd
  have hfun : (fun s ↦ x (s + 2 * Real.pi)) = x := funext h.2
  rw [hfun] at h1; exact h1.deriv.symm

/-- Classical solution of `x'' + f(x) x' + g(x) + n^2 x = e(t)` on a closed interval `[a, b]`. -/
@[expose] def IsResonantOscillatorSolIcc (a b : ℝ) (f g : ℝ → ℝ) (n : ℕ) (e x : ℝ → ℝ) : Prop :=
  ∃ x' : ℝ → ℝ, (∀ t ∈ Icc a b, HasDerivWithinAt x (x' t) (Icc a b) t) ∧
    (∀ t ∈ Icc a b,
      HasDerivWithinAt x' (-f (x t) * x' t - g (x t) - (n : ℝ) ^ 2 * x t + e t) (Icc a b) t)

/-- Explicit defining formula for `PaperLib.ODE.IsResonantOscillatorSolIcc`. -/
theorem isResonantOscillatorSolIcc_def (a b : ℝ) (f g : ℝ → ℝ) (n : ℕ) (e x : ℝ → ℝ) :
    IsResonantOscillatorSolIcc a b f g n e x =
      (∃ x' : ℝ → ℝ, (∀ t ∈ Icc a b, HasDerivWithinAt x (x' t) (Icc a b) t) ∧
        (∀ t ∈ Icc a b,
          HasDerivWithinAt x' (-f (x t) * x' t - g (x t) - (n : ℝ) ^ 2 * x t + e t)
            (Icc a b) t)) := rfl

@[grind =]
theorem isResonantOscillatorSolIcc_iff (a b : ℝ) (f g : ℝ → ℝ) (n : ℕ) (e x : ℝ → ℝ) :
    IsResonantOscillatorSolIcc a b f g n e x ↔
      ∃ x' : ℝ → ℝ, (∀ t ∈ Icc a b, HasDerivWithinAt x (x' t) (Icc a b) t) ∧
        (∀ t ∈ Icc a b,
          HasDerivWithinAt x' (-f (x t) * x' t - g (x t) - (n : ℝ) ^ 2 * x t + e t)
            (Icc a b) t) := Iff.rfl

/-- Restriction of a global resonant oscillator solution to any closed interval `[a, b]`. -/
theorem IsResonantOscillatorSol.on_Icc {f g : ℝ → ℝ} {n : ℕ} {e x : ℝ → ℝ}
    (h : IsResonantOscillatorSol f g n e x) (a b : ℝ) :
    IsResonantOscillatorSolIcc a b f g n e x :=
  ⟨deriv x, fun t _ ↦ (h.1 t).hasDerivWithinAt, fun t _ ↦ (h.2 t).hasDerivWithinAt⟩

/-! ### 2. Phase-Amplitude Representation and Positive/Negative Trigonometric Integrals -/

/-- Phase-amplitude representation `a cos θ + b sin θ = √(a^2 + b^2) cos(θ - δ)` with
`δ ∈ [0, 2π)`. -/
theorem exists_phase_cos_eq (a b : ℝ) :
    ∃ δ ∈ Ico (0 : ℝ) (2 * Real.pi),
      ∀ θ : ℝ, a * Real.cos θ + b * Real.sin θ = Real.sqrt (a ^ 2 + b ^ 2) * Real.cos (θ - δ) := by
  by_cases h0 : a ^ 2 + b ^ 2 = 0
  · have ha : a = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg a, sq_nonneg b])
    have hb : b = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg a, sq_nonneg b])
    exact ⟨0, ⟨le_rfl, Real.two_pi_pos⟩, fun θ ↦ by simp [ha, hb]⟩
  · let z : ℂ := ⟨a, b⟩
    have hz_norm : ‖z‖ = Real.sqrt (a ^ 2 + b ^ 2) := by
      rw [Complex.norm_def, Complex.normSq_apply]; simp [z, sq]
    have hpos : 0 < Real.sqrt (a ^ 2 + b ^ 2) :=
      Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) (Ne.symm h0))
    have hz0 : z ≠ 0 := fun hz ↦ by rw [hz, norm_zero] at hz_norm; linarith
    let δ : ℝ := if 0 ≤ Complex.arg z then Complex.arg z else Complex.arg z + 2 * Real.pi
    have hδ_mem : δ ∈ Ico (0 : ℝ) (2 * Real.pi) := by
      have harg_gt := Complex.neg_pi_lt_arg z
      have harg_le := Complex.arg_le_pi z
      dsimp only [δ]; split_ifs with hle
      · exact ⟨hle, by linarith [Real.pi_pos]⟩
      · exact ⟨by linarith [Real.pi_pos], by linarith⟩
    have hcosδ : Real.cos δ = a / Real.sqrt (a ^ 2 + b ^ 2) := by
      have h1 : Real.cos δ = Real.cos (Complex.arg z) := by
        dsimp only [δ]; split_ifs <;> [rfl; exact Real.cos_add_two_pi _]
      rw [h1, Complex.cos_arg hz0, hz_norm]
    have hsinδ : Real.sin δ = b / Real.sqrt (a ^ 2 + b ^ 2) := by
      have h1 : Real.sin δ = Real.sin (Complex.arg z) := by
        dsimp only [δ]; split_ifs <;> [rfl; exact Real.sin_add_two_pi _]
      rw [h1, Complex.sin_arg, hz_norm]
    refine ⟨δ, hδ_mem, fun θ ↦ ?_⟩
    rw [Real.cos_sub, hcosδ, hsinδ]
    have hne : Real.sqrt (a ^ 2 + b ^ 2) ≠ 0 := ne_of_gt hpos
    field_simp [hne]

/-- Evaluating the phase-amplitude identity at `θ = 0` and `θ = π / 2` recovers `cos δ` and
`sin δ` whenever `a^2 + b^2 ≠ 0`. -/
theorem cos_sin_eq_of_phase_cos_eq {a b δ : ℝ} (h0 : a ^ 2 + b ^ 2 ≠ 0)
    (h : ∀ θ : ℝ, a * Real.cos θ + b * Real.sin θ =
      Real.sqrt (a ^ 2 + b ^ 2) * Real.cos (θ - δ)) :
    Real.cos δ = a / Real.sqrt (a ^ 2 + b ^ 2) ∧
    Real.sin δ = b / Real.sqrt (a ^ 2 + b ^ 2) := by
  have hr : Real.sqrt (a ^ 2 + b ^ 2) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) (Ne.symm h0)))
  have hcos : a = Real.sqrt (a ^ 2 + b ^ 2) * Real.cos δ := by simpa [Real.cos_neg] using h 0
  have hsin : b = Real.sqrt (a ^ 2 + b ^ 2) * Real.sin δ := by
    simpa [Real.cos_pi_div_two_sub] using h (Real.pi / 2)
  exact ⟨(eq_div_iff hr).mpr (by linarith), (eq_div_iff hr).mpr (by linarith)⟩

/-- Positive locus of `cos(n t - φ)` in `(0, 2π)`. -/
@[expose] def posCosSet (n : ℤ) (φ : ℝ) : Set ℝ :=
  {t ∈ Ioo (0 : ℝ) (2 * Real.pi) | 0 < Real.cos ((n : ℝ) * t - φ)}

/-- Explicit defining formula for `PaperLib.ODE.posCosSet`. -/
theorem posCosSet_def (n : ℤ) (φ : ℝ) :
    posCosSet n φ = {t ∈ Ioo (0 : ℝ) (2 * Real.pi) | 0 < Real.cos ((n : ℝ) * t - φ)} := rfl

@[simp, grind =]
theorem mem_posCosSet (n : ℤ) (φ t : ℝ) :
    t ∈ posCosSet n φ ↔ t ∈ Ioo (0 : ℝ) (2 * Real.pi) ∧ 0 < Real.cos ((n : ℝ) * t - φ) := Iff.rfl

/-- Negative locus of `cos(n t - φ)` in `(0, 2π)`. -/
@[expose] def negCosSet (n : ℤ) (φ : ℝ) : Set ℝ :=
  {t ∈ Ioo (0 : ℝ) (2 * Real.pi) | Real.cos ((n : ℝ) * t - φ) < 0}

/-- Explicit defining formula for `PaperLib.ODE.negCosSet`. -/
theorem negCosSet_def (n : ℤ) (φ : ℝ) :
    negCosSet n φ = {t ∈ Ioo (0 : ℝ) (2 * Real.pi) | Real.cos ((n : ℝ) * t - φ) < 0} := rfl

@[simp, grind =]
theorem mem_negCosSet (n : ℤ) (φ t : ℝ) :
    t ∈ negCosSet n φ ↔ t ∈ Ioo (0 : ℝ) (2 * Real.pi) ∧ Real.cos ((n : ℝ) * t - φ) < 0 := Iff.rfl

/-- Positive locus of `sin(n t - φ)` in `(0, 2π)`. -/
@[expose] def posSinSet (n : ℤ) (φ : ℝ) : Set ℝ :=
  {t ∈ Ioo (0 : ℝ) (2 * Real.pi) | 0 < Real.sin ((n : ℝ) * t - φ)}

/-- Explicit defining formula for `PaperLib.ODE.posSinSet`. -/
theorem posSinSet_def (n : ℤ) (φ : ℝ) :
    posSinSet n φ = {t ∈ Ioo (0 : ℝ) (2 * Real.pi) | 0 < Real.sin ((n : ℝ) * t - φ)} := rfl

@[simp, grind =]
theorem mem_posSinSet (n : ℤ) (φ t : ℝ) :
    t ∈ posSinSet n φ ↔ t ∈ Ioo (0 : ℝ) (2 * Real.pi) ∧ 0 < Real.sin ((n : ℝ) * t - φ) := Iff.rfl

/-- Negative locus of `sin(n t - φ)` in `(0, 2π)`. -/
@[expose] def negSinSet (n : ℤ) (φ : ℝ) : Set ℝ :=
  {t ∈ Ioo (0 : ℝ) (2 * Real.pi) | Real.sin ((n : ℝ) * t - φ) < 0}

/-- Explicit defining formula for `PaperLib.ODE.negSinSet`. -/
theorem negSinSet_def (n : ℤ) (φ : ℝ) :
    negSinSet n φ = {t ∈ Ioo (0 : ℝ) (2 * Real.pi) | Real.sin ((n : ℝ) * t - φ) < 0} := rfl

@[simp, grind =]
theorem mem_negSinSet (n : ℤ) (φ t : ℝ) :
    t ∈ negSinSet n φ ↔ t ∈ Ioo (0 : ℝ) (2 * Real.pi) ∧ Real.sin ((n : ℝ) * t - φ) < 0 := Iff.rfl

private lemma integral_periodic_nat_mul {F : ℝ → ℝ} (hF : Continuous F) {T : ℝ}
    (hper : Function.Periodic F T) (b : ℝ) (k : ℕ) :
    ∫ u in b..(b + (k : ℝ) * T), F u = (k : ℝ) * ∫ u in (0 : ℝ)..T, F u := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hF.intervalIntegrable (μ := volume) b (b + (k : ℝ) * T))
      (hF.intervalIntegrable (μ := volume) (b + (k : ℝ) * T) (b + (k : ℝ) * T + T))
    have hstep : ∫ u in (b + (k : ℝ) * T)..(b + (k : ℝ) * T + T), F u =
        ∫ u in (0 : ℝ)..T, F u := by
      simpa [zero_add] using hper.intervalIntegral_add_eq (b + (k : ℝ) * T) 0
    have hrew : b + ((k + 1 : ℕ) : ℝ) * T = b + (k : ℝ) * T + T := by push_cast; ring
    rw [hrew, ← hsplit, ih, hstep]; push_cast; ring

private lemma integral_periodic_int_mul {F : ℝ → ℝ} (hF : Continuous F) {T : ℝ}
    (hper : Function.Periodic F T) (a : ℝ) (n : ℤ) :
    ∫ u in a..(a + (n : ℝ) * T), F u = (n : ℝ) * ∫ u in (0 : ℝ)..T, F u := by
  cases n with
  | ofNat k => simpa using integral_periodic_nat_mul hF hper a k
  | negSucc k =>
    rw [intervalIntegral.integral_symm]
    have h1 := integral_periodic_nat_mul hF hper (a + (Int.negSucc k : ℝ) * T) (k + 1)
    have hrew : a + (Int.negSucc k : ℝ) * T + ((k + 1 : ℕ) : ℝ) * T = a := by push_cast; ring
    rw [hrew] at h1; rw [h1]; push_cast; ring

private lemma integral_abs_cos_unit : ∫ u in (0 : ℝ)..(2 * Real.pi), |Real.cos u| = 4 := by
  have hcont : Continuous (fun u : ℝ ↦ |Real.cos u|) := Real.continuous_cos.abs
  have hsin3 : Real.sin (3 * Real.pi / 2) = -1 := by
    have : 3 * Real.pi / 2 = Real.pi / 2 + Real.pi := by ring
    rw [this, Real.sin_add_pi, Real.sin_pi_div_two]
  have h1 : ∫ u in (0 : ℝ)..(Real.pi / 2), |Real.cos u| = 1 := by
    have hc : ∫ u in (0 : ℝ)..(Real.pi / 2), |Real.cos u| =
        ∫ u in (0 : ℝ)..(Real.pi / 2), Real.cos u := by
      apply intervalIntegral.integral_congr; intro u hu
      rw [uIcc_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2)] at hu
      exact abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hu.1, Real.pi_pos], hu.2⟩)
    rw [hc, integral_cos]; simp
  have h2 : ∫ u in (Real.pi / 2)..(3 * Real.pi / 2), |Real.cos u| = 2 := by
    have hc : ∫ u in (Real.pi / 2)..(3 * Real.pi / 2), |Real.cos u| =
        ∫ u in (Real.pi / 2)..(3 * Real.pi / 2), -Real.cos u := by
      apply intervalIntegral.integral_congr; intro u hu
      rw [uIcc_of_le (by linarith [Real.pi_pos] : Real.pi / 2 ≤ 3 * Real.pi / 2)] at hu
      have hpos := Real.cos_nonneg_of_mem_Icc (x := u - Real.pi)
        ⟨by linarith [hu.1], by linarith [hu.2]⟩
      rw [Real.cos_sub_pi] at hpos; exact abs_of_nonpos (by linarith)
    rw [hc, intervalIntegral.integral_neg, integral_cos, hsin3, Real.sin_pi_div_two]; norm_num
  have h3 : ∫ u in (3 * Real.pi / 2)..(2 * Real.pi), |Real.cos u| = 1 := by
    have hc : ∫ u in (3 * Real.pi / 2)..(2 * Real.pi), |Real.cos u| =
        ∫ u in (3 * Real.pi / 2)..(2 * Real.pi), Real.cos u := by
      apply intervalIntegral.integral_congr; intro u hu
      rw [uIcc_of_le (by linarith [Real.pi_pos] : 3 * Real.pi / 2 ≤ 2 * Real.pi)] at hu
      have hpos := Real.cos_nonneg_of_mem_Icc (x := u - 2 * Real.pi)
        ⟨by linarith [hu.1], by linarith [hu.2, Real.pi_pos]⟩
      rw [Real.cos_sub_two_pi] at hpos; exact abs_of_nonneg hpos
    rw [hc, integral_cos, hsin3, Real.sin_two_pi]; norm_num
  have ha := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) 0 (Real.pi / 2))
    (hcont.intervalIntegrable (μ := volume) (Real.pi / 2) (3 * Real.pi / 2))
  have hb := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) 0 (3 * Real.pi / 2))
    (hcont.intervalIntegrable (μ := volume) (3 * Real.pi / 2) (2 * Real.pi))
  linarith

private lemma integral_cos_mul_sub_zero {n : ℤ} (hn : n ≠ 0) (φ : ℝ) :
    ∫ t in (0 : ℝ)..(2 * Real.pi), Real.cos ((n : ℝ) * t - φ) = 0 := by
  have hnR : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun s ↦ Real.sin ((n : ℝ) * s - φ) / (n : ℝ))
        (Real.cos ((n : ℝ) * t - φ)) t := by
    intro t _
    have h1 : HasDerivAt (fun s ↦ (n : ℝ) * s - φ) (n : ℝ) t := by
      have hd := ((hasDerivAt_id t).const_mul (n : ℝ)).sub_const φ
      rw [mul_one] at hd; exact hd
    have h2 : HasDerivAt (fun s ↦ Real.sin ((n : ℝ) * s - φ) / (n : ℝ))
        (Real.cos ((n : ℝ) * t - φ) * (n : ℝ) / (n : ℝ)) t :=
      h1.sin.div_const (n : ℝ)
    rwa [mul_div_cancel_right₀ _ hnR] at h2
  have hint : IntervalIntegrable (fun t ↦ Real.cos ((n : ℝ) * t - φ)) volume 0 (2 * Real.pi) :=
    (Real.continuous_cos.comp
      ((continuous_const.mul continuous_id).sub continuous_const)).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hper : Real.sin ((n : ℝ) * (2 * Real.pi) - φ) = Real.sin (-φ) := by
    have : (n : ℝ) * (2 * Real.pi) - φ = -φ + (n : ℝ) * (2 * Real.pi) := by ring
    rw [this]; simpa [mul_comm] using Real.sin_periodic.int_mul n (-φ)
  simp [hper]

/-- For every nonzero integer `n` and every phase `φ`, `∫_0^{2π} |cos(n t - φ)| dt = 4`. -/
theorem integral_abs_cos_eq_four {n : ℤ} (hn : n ≠ 0) (φ : ℝ) :
    ∫ t in (0 : ℝ)..(2 * Real.pi), |Real.cos ((n : ℝ) * t - φ)| = 4 := by
  have hnR : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn
  have hcomp := intervalIntegral.integral_comp_mul_sub (f := fun u : ℝ ↦ |Real.cos u|)
    (a := (0 : ℝ)) (b := 2 * Real.pi) hnR φ
  have hper : Function.Periodic (fun u : ℝ ↦ |Real.cos u|) (2 * Real.pi) := fun u ↦ by
    simp [Real.cos_add_two_pi]
  have hper_int := integral_periodic_int_mul Real.continuous_cos.abs hper (-φ) n
  have hrew : (n : ℝ) * (2 * Real.pi) - φ = -φ + (n : ℝ) * (2 * Real.pi) := by ring
  have hrew0 : (n : ℝ) * 0 - φ = -φ := by ring
  rw [hcomp, hrew0, hrew, hper_int, integral_abs_cos_unit, smul_eq_mul]
  field_simp [hnR]

/-- For every nonzero integer `n` and every phase `φ`, `∫_0^{2π} |sin(n t - φ)| dt = 4`. -/
theorem integral_abs_sin_eq_four {n : ℤ} (hn : n ≠ 0) (φ : ℝ) :
    ∫ t in (0 : ℝ)..(2 * Real.pi), |Real.sin ((n : ℝ) * t - φ)| = 4 := by
  refine Eq.trans ?_ (integral_abs_cos_eq_four hn (φ + Real.pi / 2))
  apply intervalIntegral.integral_congr
  intro t _; dsimp only
  have : (n : ℝ) * t - (φ + Real.pi / 2) = ((n : ℝ) * t - φ) - Real.pi / 2 := by ring
  rw [this, Real.cos_sub_pi_div_two]

private lemma integral_max_cos_zero_eq_two {n : ℤ} (hn : n ≠ 0) (φ : ℝ) :
    ∫ t in (0 : ℝ)..(2 * Real.pi), max (Real.cos ((n : ℝ) * t - φ)) 0 = 2 := by
  have hcont_c : Continuous (fun t ↦ Real.cos ((n : ℝ) * t - φ)) :=
    Real.continuous_cos.comp ((continuous_const.mul continuous_id).sub continuous_const)
  have hpt : ∀ t, max (Real.cos ((n : ℝ) * t - φ)) 0 =
      (|Real.cos ((n : ℝ) * t - φ)| + Real.cos ((n : ℝ) * t - φ)) / 2 := fun t ↦ by
    rcases le_total 0 (Real.cos ((n : ℝ) * t - φ)) with h | h
    · rw [max_eq_left h, abs_of_nonneg h]; ring
    · rw [max_eq_right h, abs_of_nonpos h]; ring
  simp_rw [hpt]
  rw [intervalIntegral.integral_div,
    intervalIntegral.integral_add (hcont_c.abs.intervalIntegrable _ _)
      (hcont_c.intervalIntegrable _ _),
    integral_abs_cos_eq_four hn φ, integral_cos_mul_sub_zero hn φ]
  norm_num

private lemma integral_min_cos_zero_eq_neg_two {n : ℤ} (hn : n ≠ 0) (φ : ℝ) :
    ∫ t in (0 : ℝ)..(2 * Real.pi), min (Real.cos ((n : ℝ) * t - φ)) 0 = -2 := by
  have hcont_c : Continuous (fun t ↦ Real.cos ((n : ℝ) * t - φ)) :=
    Real.continuous_cos.comp ((continuous_const.mul continuous_id).sub continuous_const)
  have hpt : ∀ t, min (Real.cos ((n : ℝ) * t - φ)) 0 =
      (Real.cos ((n : ℝ) * t - φ) - |Real.cos ((n : ℝ) * t - φ)|) / 2 := fun t ↦ by
    rcases le_total 0 (Real.cos ((n : ℝ) * t - φ)) with h | h
    · rw [min_eq_right h, abs_of_nonneg h]; ring
    · rw [min_eq_left h, abs_of_nonpos h]; ring
  simp_rw [hpt]
  rw [intervalIntegral.integral_div,
    intervalIntegral.integral_sub (hcont_c.intervalIntegrable _ _)
      (hcont_c.abs.intervalIntegrable _ _),
    integral_abs_cos_eq_four hn φ, integral_cos_mul_sub_zero hn φ]
  norm_num

/-- For every nonzero integer `n` and every phase `φ`,
`∫_{posCosSet n φ} cos(n t - φ) dt = 2`. -/
theorem integral_posCosSet_eq_two {n : ℤ} (hn : n ≠ 0) (φ : ℝ) :
    ∫ t in posCosSet n φ, Real.cos ((n : ℝ) * t - φ) = 2 := by
  have hcont_c : Continuous (fun t ↦ Real.cos ((n : ℝ) * t - φ)) :=
    Real.continuous_cos.comp ((continuous_const.mul continuous_id).sub continuous_const)
  have hmeas : MeasurableSet {t : ℝ | 0 < Real.cos ((n : ℝ) * t - φ)} :=
    measurableSet_lt measurable_const hcont_c.measurable
  have hset : posCosSet n φ = Ioo (0 : ℝ) (2 * Real.pi) ∩ {t | 0 < Real.cos ((n : ℝ) * t - φ)} :=
    rfl
  rw [hset, ← MeasureTheory.setIntegral_indicator hmeas]
  have hfun : ∀ t, ({t : ℝ | 0 < Real.cos ((n : ℝ) * t - φ)}).indicator
      (fun s ↦ Real.cos ((n : ℝ) * s - φ)) t = max (Real.cos ((n : ℝ) * t - φ)) 0 := fun t ↦ by
    by_cases ht : 0 < Real.cos ((n : ℝ) * t - φ)
    · rw [Set.indicator_of_mem ht, max_eq_left (le_of_lt ht)]
    · rw [Set.indicator_of_notMem ht, max_eq_right (le_of_not_gt ht)]
  simp_rw [hfun]
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (le_of_lt Real.two_pi_pos)]
  exact integral_max_cos_zero_eq_two hn φ

/-- For every nonzero integer `n` and every phase `φ`,
`∫_{negCosSet n φ} cos(n t - φ) dt = -2`. -/
theorem integral_negCosSet_eq_neg_two {n : ℤ} (hn : n ≠ 0) (φ : ℝ) :
    ∫ t in negCosSet n φ, Real.cos ((n : ℝ) * t - φ) = -2 := by
  have hcont_c : Continuous (fun t ↦ Real.cos ((n : ℝ) * t - φ)) :=
    Real.continuous_cos.comp ((continuous_const.mul continuous_id).sub continuous_const)
  have hmeas : MeasurableSet {t : ℝ | Real.cos ((n : ℝ) * t - φ) < 0} :=
    measurableSet_lt hcont_c.measurable measurable_const
  have hset : negCosSet n φ = Ioo (0 : ℝ) (2 * Real.pi) ∩ {t | Real.cos ((n : ℝ) * t - φ) < 0} :=
    rfl
  rw [hset, ← MeasureTheory.setIntegral_indicator hmeas]
  have hfun : ∀ t, ({t : ℝ | Real.cos ((n : ℝ) * t - φ) < 0}).indicator
      (fun s ↦ Real.cos ((n : ℝ) * s - φ)) t = min (Real.cos ((n : ℝ) * t - φ)) 0 := fun t ↦ by
    by_cases ht : Real.cos ((n : ℝ) * t - φ) < 0
    · rw [Set.indicator_of_mem ht, min_eq_left (le_of_lt ht)]
    · rw [Set.indicator_of_notMem ht, min_eq_right (le_of_not_gt ht)]
  simp_rw [hfun]
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (le_of_lt Real.two_pi_pos)]
  exact integral_min_cos_zero_eq_neg_two hn φ

/-- For every nonzero integer `n` and every phase `φ`,
`∫_{posSinSet n φ} sin(n t - φ) dt = 2`. -/
theorem integral_posSinSet_eq_two {n : ℤ} (hn : n ≠ 0) (φ : ℝ) :
    ∫ t in posSinSet n φ, Real.sin ((n : ℝ) * t - φ) = 2 := by
  have hid : ∀ t, Real.sin ((n : ℝ) * t - φ) = Real.cos ((n : ℝ) * t - (φ + Real.pi / 2)) :=
    fun t ↦ by
      have : (n : ℝ) * t - (φ + Real.pi / 2) = ((n : ℝ) * t - φ) - Real.pi / 2 := by ring
      rw [this, Real.cos_sub_pi_div_two]
  have hset : posSinSet n φ = posCosSet n (φ + Real.pi / 2) := by
    ext t; simp only [mem_posSinSet, mem_posCosSet, hid t]
  rw [hset]; simp_rw [hid]; exact integral_posCosSet_eq_two hn (φ + Real.pi / 2)

/-- For every nonzero integer `n` and every phase `φ`,
`∫_{negSinSet n φ} sin(n t - φ) dt = -2`. -/
theorem integral_negSinSet_eq_neg_two {n : ℤ} (hn : n ≠ 0) (φ : ℝ) :
    ∫ t in negSinSet n φ, Real.sin ((n : ℝ) * t - φ) = -2 := by
  have hid : ∀ t, Real.sin ((n : ℝ) * t - φ) = Real.cos ((n : ℝ) * t - (φ + Real.pi / 2)) :=
    fun t ↦ by
      have : (n : ℝ) * t - (φ + Real.pi / 2) = ((n : ℝ) * t - φ) - Real.pi / 2 := by ring
      rw [this, Real.cos_sub_pi_div_two]
  have hset : negSinSet n φ = negCosSet n (φ + Real.pi / 2) := by
    ext t; simp only [mem_negSinSet, mem_negCosSet, hid t]
  rw [hset]; simp_rw [hid]; exact integral_negCosSet_eq_neg_two hn (φ + Real.pi / 2)

/-- Non-strict integral-splitting upper bound for bounded continuous functions against
`cos(n t - φ)`. -/
theorem integral_mul_cos_le_two_mul_sub {n : ℤ} (hn : n ≠ 0) (φ : ℝ) {h : ℝ → ℝ}
    (hh : ContinuousOn h (Icc 0 (2 * Real.pi))) {m M : ℝ}
    (hb : ∀ t ∈ Icc 0 (2 * Real.pi), m ≤ h t ∧ h t ≤ M) :
    ∫ t in (0 : ℝ)..(2 * Real.pi), h t * Real.cos ((n : ℝ) * t - φ) ≤ 2 * (M - m) := by
  have hc : Continuous (fun t ↦ Real.cos ((n : ℝ) * t - φ)) :=
    Real.continuous_cos.comp ((continuous_const.mul continuous_id).sub continuous_const)
  have hint_l : IntervalIntegrable (fun t ↦ h t * Real.cos ((n : ℝ) * t - φ))
      volume 0 (2 * Real.pi) :=
    (hh.mul hc.continuousOn).intervalIntegrable_of_Icc (le_of_lt Real.two_pi_pos)
  have hint_M : IntervalIntegrable (fun t ↦ M * max (Real.cos ((n : ℝ) * t - φ)) 0)
      volume 0 (2 * Real.pi) :=
    (continuous_const.mul (hc.max continuous_const)).intervalIntegrable _ _
  have hint_m : IntervalIntegrable (fun t ↦ m * min (Real.cos ((n : ℝ) * t - φ)) 0)
      volume 0 (2 * Real.pi) :=
    (continuous_const.mul (hc.min continuous_const)).intervalIntegrable _ _
  have hle : ∫ t in (0 : ℝ)..(2 * Real.pi), h t * Real.cos ((n : ℝ) * t - φ) ≤
      ∫ t in (0 : ℝ)..(2 * Real.pi),
        (M * max (Real.cos ((n : ℝ) * t - φ)) 0 + m * min (Real.cos ((n : ℝ) * t - φ)) 0) := by
    apply intervalIntegral.integral_mono_on (le_of_lt Real.two_pi_pos) hint_l (hint_M.add hint_m)
    intro t ht; obtain ⟨hm, hM⟩ := hb t ht
    rcases le_total 0 (Real.cos ((n : ℝ) * t - φ)) with h0 | h0
    · rw [max_eq_left h0, min_eq_right h0, mul_zero, add_zero]
      exact mul_le_mul_of_nonneg_right hM h0
    · rw [max_eq_right h0, min_eq_left h0, mul_zero, zero_add]
      exact mul_le_mul_of_nonpos_right hm h0
  rw [intervalIntegral.integral_add hint_M hint_m, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_max_cos_zero_eq_two hn φ,
    integral_min_cos_zero_eq_neg_two hn φ] at hle
  linarith

private lemma exists_sign_change_cos {n : ℤ} (hn : n ≠ 0) (φ : ℝ) :
    ∃ t₀ ∈ Ioo (0 : ℝ) (2 * Real.pi), ∀ δ > 0,
      (∃ t ∈ Ioo (0 : ℝ) (2 * Real.pi), |t - t₀| < δ ∧ 0 < Real.cos ((n : ℝ) * t - φ)) ∧
      (∃ t ∈ Ioo (0 : ℝ) (2 * Real.pi), |t - t₀| < δ ∧ Real.cos ((n : ℝ) * t - φ) < 0) := by
  have hnR : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn
  have habs : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
  let A : ℝ := min (-φ) ((n : ℝ) * (2 * Real.pi) - φ)
  let B : ℝ := max (-φ) ((n : ℝ) * (2 * Real.pi) - φ)
  have hBA : B - A = |(n : ℝ)| * (2 * Real.pi) := by
    dsimp only [A, B]; rw [max_sub_min_eq_abs]
    have hsub : -φ - ((n : ℝ) * (2 * Real.pi) - φ) = -((n : ℝ) * (2 * Real.pi)) := by ring
    have habs_eq : |(n : ℝ) * (2 * Real.pi) - φ - -φ| = |-φ - ((n : ℝ) * (2 * Real.pi) - φ)| :=
      abs_sub_comm _ _
    rw [habs_eq, hsub, abs_neg, abs_mul, abs_of_pos Real.two_pi_pos]
  let k : ℤ := ⌊(A - Real.pi / 2) / Real.pi⌋ + 1
  let u₀ : ℝ := (k : ℝ) * Real.pi + Real.pi / 2
  have hu₀_gt : A < u₀ := by
    have hmul := (mul_lt_mul_iff_left₀ Real.pi_pos).mpr
      (Int.lt_floor_add_one ((A - Real.pi / 2) / Real.pi))
    rw [div_mul_cancel₀ _ (ne_of_gt Real.pi_pos)] at hmul
    dsimp only [u₀, k]; push_cast at hmul ⊢; linarith
  have hu₀_lt : u₀ < B := by
    have hmul := (mul_le_mul_iff_left₀ Real.pi_pos).mpr (Int.floor_le ((A - Real.pi / 2) / Real.pi))
    rw [div_mul_cancel₀ _ (ne_of_gt Real.pi_pos)] at hmul
    have hlen : 2 * Real.pi ≤ B - A := by nlinarith [Real.pi_pos]
    dsimp only [u₀, k]; push_cast; linarith [Real.pi_pos]
  let t₀ : ℝ := (u₀ + φ) / (n : ℝ)
  have ht₀_mem : t₀ ∈ Ioo (0 : ℝ) (2 * Real.pi) := by
    have h1 : (n : ℝ) * t₀ - φ = u₀ := by dsimp only [t₀]; field_simp [hnR]; ring
    rcases lt_or_gt_of_ne hnR with hneg | hpos
    · have hA : A = (n : ℝ) * (2 * Real.pi) - φ :=
        min_eq_right (by nlinarith [Real.two_pi_pos])
      have hB : B = -φ := max_eq_left (by nlinarith [Real.two_pi_pos])
      rw [hA] at hu₀_gt; rw [hB] at hu₀_lt
      exact ⟨by nlinarith, by nlinarith⟩
    · have hA : A = -φ := min_eq_left (by nlinarith [Real.two_pi_pos])
      have hB : B = (n : ℝ) * (2 * Real.pi) - φ :=
        max_eq_right (by nlinarith [Real.two_pi_pos])
      rw [hA] at hu₀_gt; rw [hB] at hu₀_lt
      exact ⟨by nlinarith, by nlinarith⟩
  refine ⟨t₀, ht₀_mem, fun δ hδ ↦ ?_⟩
  let ε : ℝ := min (min (δ / 2) (Real.pi / (4 * |(n : ℝ)|)))
    (min (t₀ / 2) ((2 * Real.pi - t₀) / 2))
  have habs_pos : 0 < |(n : ℝ)| := abs_pos.mpr hnR
  have hε : 0 < ε := lt_min (lt_min (by linarith) (by positivity))
    (lt_min (by linarith [ht₀_mem.1]) (by linarith [ht₀_mem.2]))
  have hε_δ : ε < δ := lt_of_le_of_lt (le_trans (min_le_left _ _) (min_le_left _ _)) (by linarith)
  have hε_pi : ε * |(n : ℝ)| ≤ Real.pi / 4 := by
    have h1 : ε ≤ Real.pi / (4 * |(n : ℝ)|) := le_trans (min_le_left _ _) (min_le_right _ _)
    calc ε * |(n : ℝ)| ≤ (Real.pi / (4 * |(n : ℝ)|)) * |(n : ℝ)| :=
          mul_le_mul_of_nonneg_right h1 (le_of_lt habs_pos)
      _ = Real.pi / 4 := by field_simp [ne_of_gt habs_pos]
  have hε_l : ε < t₀ := lt_of_le_of_lt (le_trans (min_le_right _ _) (min_le_left _ _))
    (by linarith [ht₀_mem.1])
  have hε_r : ε < 2 * Real.pi - t₀ :=
    lt_of_le_of_lt (le_trans (min_le_right _ _) (min_le_right _ _)) (by linarith [ht₀_mem.2])
  have hstep : ∀ s : ℝ,
      Real.cos ((n : ℝ) * (t₀ + s) - φ) = -((-1 : ℝ) ^ k * Real.sin ((n : ℝ) * s)) := fun s ↦ by
    have hu : (n : ℝ) * (t₀ + s) - φ = ((n : ℝ) * s + Real.pi / 2) + (k : ℝ) * Real.pi := by
      dsimp only [t₀, u₀]; field_simp [hnR]; ring
    rw [hu, Real.cos_add_int_mul_pi, Real.cos_add_pi_div_two]; ring
  have hsin_pos : 0 < Real.sin (|(n : ℝ)| * ε) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos habs_pos hε) (by linarith [Real.pi_pos, hε_pi])
  have hval_p : Real.cos ((n : ℝ) * (t₀ + ε) - φ) ≠ 0 := by
    rw [hstep ε, neg_ne_zero]
    apply mul_ne_zero (zpow_ne_zero _ (by norm_num))
    rcases lt_or_gt_of_ne hnR with hneg | hpos
    · have : (n : ℝ) * ε = -(|(n : ℝ)| * ε) := by rw [abs_of_neg hneg]; ring
      rw [this, Real.sin_neg]; linarith
    · have : (n : ℝ) * ε = |(n : ℝ)| * ε := by rw [abs_of_pos hpos]
      rw [this]; linarith
  have hval_opp : Real.cos ((n : ℝ) * (t₀ - ε) - φ) = -Real.cos ((n : ℝ) * (t₀ + ε) - φ) := by
    have hsub : t₀ - ε = t₀ + (-ε) := by ring
    rw [hsub, hstep (-ε), hstep ε, mul_neg, Real.sin_neg]; ring
  have hmp : t₀ + ε ∈ Ioo (0 : ℝ) (2 * Real.pi) := ⟨by linarith [ht₀_mem.1], by linarith⟩
  have hmm : t₀ - ε ∈ Ioo (0 : ℝ) (2 * Real.pi) := ⟨by linarith, by linarith [ht₀_mem.2]⟩
  have hdp : |(t₀ + ε) - t₀| < δ := by simpa [abs_of_pos hε] using hε_δ
  have hdm : |(t₀ - ε) - t₀| < δ := by simpa [abs_of_pos hε] using hε_δ
  rcases lt_or_gt_of_ne hval_p with hlt | hgt
  · exact ⟨⟨t₀ - ε, hmm, hdm, by linarith⟩, ⟨t₀ + ε, hmp, hdp, hlt⟩⟩
  · exact ⟨⟨t₀ + ε, hmp, hdp, hgt⟩, ⟨t₀ - ε, hmm, hdm, by linarith⟩⟩

/-- Strict integral-splitting upper bound when `m < M`: a continuous function on `[0, 2π]`
valued in `[m, M]` cannot simultaneously attain `M` on `{cos > 0}` and `m` on `{cos < 0}`. -/
theorem integral_mul_cos_lt_two_mul_sub_of_continuous_lt {n : ℤ} (hn : n ≠ 0) (φ : ℝ)
    {h : ℝ → ℝ} (hh : ContinuousOn h (Icc 0 (2 * Real.pi))) {m M : ℝ} (hmM : m < M)
    (hb : ∀ t ∈ Icc 0 (2 * Real.pi), m ≤ h t ∧ h t ≤ M) :
    ∫ t in (0 : ℝ)..(2 * Real.pi), h t * Real.cos ((n : ℝ) * t - φ) < 2 * (M - m) := by
  have hc : Continuous (fun t ↦ Real.cos ((n : ℝ) * t - φ)) :=
    Real.continuous_cos.comp ((continuous_const.mul continuous_id).sub continuous_const)
  let D : ℝ → ℝ := fun t ↦
    M * max (Real.cos ((n : ℝ) * t - φ)) 0 + m * min (Real.cos ((n : ℝ) * t - φ)) 0 -
      h t * Real.cos ((n : ℝ) * t - φ)
  have hD_cont : ContinuousOn D (Icc 0 (2 * Real.pi)) :=
    ((continuous_const.mul (hc.max continuous_const)).add
      (continuous_const.mul (hc.min continuous_const))).continuousOn.sub (hh.mul hc.continuousOn)
  have hD_nonneg : ∀ t ∈ Icc 0 (2 * Real.pi), 0 ≤ D t := fun t ht ↦ by
    obtain ⟨hm, hM⟩ := hb t ht; dsimp only [D]
    rcases le_total 0 (Real.cos ((n : ℝ) * t - φ)) with h0 | h0
    · rw [max_eq_left h0, min_eq_right h0]; nlinarith
    · rw [max_eq_right h0, min_eq_left h0]; nlinarith
  obtain ⟨t₀, ht₀_mem, hcos_sign⟩ := exists_sign_change_cos hn φ
  have hex_pos : ∃ t₁ ∈ Ioo (0 : ℝ) (2 * Real.pi), 0 < D t₁ := by
    have hcont_at : ContinuousAt h t₀ := hh.continuousAt (Icc_mem_nhds ht₀_mem.1 ht₀_mem.2)
    by_cases hlt : h t₀ < M
    · obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hcont_at ((M - h t₀) / 2) (by linarith)
      obtain ⟨t₁, ht₁_mem, hdist, hcos⟩ := (hcos_sign δ hδ).1
      have hh1 : h t₁ < M := by
        have := hball (by simpa [Real.dist_eq] using hdist)
        rw [Real.dist_eq] at this; linarith [(abs_lt.mp this).2]
      refine ⟨t₁, ht₁_mem, ?_⟩
      dsimp only [D]; rw [max_eq_left (le_of_lt hcos), min_eq_right (le_of_lt hcos)]; nlinarith
    · have hgt : m < h t₀ := lt_of_lt_of_le hmM (le_of_not_gt hlt)
      obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hcont_at ((h t₀ - m) / 2) (by linarith)
      obtain ⟨t₁, ht₁_mem, hdist, hcos⟩ := (hcos_sign δ hδ).2
      have hh1 : m < h t₁ := by
        have := hball (by simpa [Real.dist_eq] using hdist)
        rw [Real.dist_eq] at this; linarith [(abs_lt.mp this).1]
      refine ⟨t₁, ht₁_mem, ?_⟩
      dsimp only [D]; rw [max_eq_right (le_of_lt hcos), min_eq_left (le_of_lt hcos)]; nlinarith
  obtain ⟨t₁, ht₁_mem, hD₁⟩ := hex_pos
  have hD_int_pos : 0 < ∫ t in (0 : ℝ)..(2 * Real.pi), D t := by
    rw [intervalIntegral.integral_of_le (le_of_lt Real.two_pi_pos)]
    have hD_at : ContinuousAt D t₁ := hD_cont.continuousAt (Icc_mem_nhds ht₁_mem.1 ht₁_mem.2)
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hD_at (D t₁ / 2) (by linarith)
    let r : ℝ := min (δ / 2) (min (t₁ / 2) ((2 * Real.pi - t₁) / 2))
    have hr : 0 < r :=
      lt_min (by linarith) (lt_min (by linarith [ht₁_mem.1]) (by linarith [ht₁_mem.2]))
    have hr_l : r ≤ t₁ / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
    have hr_r : r ≤ (2 * Real.pi - t₁) / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
    have hsub : Icc (t₁ - r) (t₁ + r) ⊆ Icc (0 : ℝ) (2 * Real.pi) := fun t ht ↦
      ⟨by linarith [ht.1, ht₁_mem.1], by linarith [ht.2, ht₁_mem.2]⟩
    have hD_ge : ∀ t ∈ Icc (t₁ - r) (t₁ + r), D t₁ / 2 ≤ D t := fun t ht ↦ by
      have hrδ : r ≤ δ / 2 := min_le_left _ _
      have hd : dist t t₁ < δ := by
        rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have := hball hd; rw [Real.dist_eq] at this; linarith [(abs_lt.mp this).1]
    have hInt_Icc : IntegrableOn D (Icc (0 : ℝ) (2 * Real.pi)) volume := hD_cont.integrableOn_Icc
    have hle1 : ∫ t in Icc (t₁ - r) (t₁ + r), (D t₁ / 2 : ℝ) ≤
        ∫ t in Icc (t₁ - r) (t₁ + r), D t :=
      setIntegral_mono_on (integrableOn_const (by simp)) (hInt_Icc.mono_set hsub)
        measurableSet_Icc hD_ge
    have hle2 : ∫ t in Icc (t₁ - r) (t₁ + r), D t ≤ ∫ t in Icc (0 : ℝ) (2 * Real.pi), D t :=
      setIntegral_mono_set hInt_Icc (ae_restrict_of_forall_mem measurableSet_Icc hD_nonneg)
        (Eventually.of_forall hsub)
    have hconst : ∫ t in Icc (t₁ - r) (t₁ + r), (D t₁ / 2 : ℝ) = (2 * r) * (D t₁ / 2) := by
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith)]; ring
    rw [← MeasureTheory.integral_Icc_eq_integral_Ioc]
    have hpos_val : 0 < (2 * r) * (D t₁ / 2) := by positivity
    linarith
  have hint_l : IntervalIntegrable (fun t ↦ h t * Real.cos ((n : ℝ) * t - φ))
      volume 0 (2 * Real.pi) :=
    (hh.mul hc.continuousOn).intervalIntegrable_of_Icc (le_of_lt Real.two_pi_pos)
  have hint_M : IntervalIntegrable (fun t ↦ M * max (Real.cos ((n : ℝ) * t - φ)) 0)
      volume 0 (2 * Real.pi) :=
    (continuous_const.mul (hc.max continuous_const)).intervalIntegrable _ _
  have hint_m : IntervalIntegrable (fun t ↦ m * min (Real.cos ((n : ℝ) * t - φ)) 0)
      volume 0 (2 * Real.pi) :=
    (continuous_const.mul (hc.min continuous_const)).intervalIntegrable _ _
  have hD_eq : ∫ t in (0 : ℝ)..(2 * Real.pi), D t =
      2 * (M - m) - ∫ t in (0 : ℝ)..(2 * Real.pi), h t * Real.cos ((n : ℝ) * t - φ) := by
    dsimp only [D]
    rw [intervalIntegral.integral_sub (hint_M.add hint_m) hint_l,
      intervalIntegral.integral_add hint_M hint_m, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, integral_max_cos_zero_eq_two hn φ,
      integral_min_cos_zero_eq_neg_two hn φ]
    ring
  linarith

/-- Non-strict integral-splitting upper bound for bounded continuous functions against
`sin(n t - φ)`. -/
theorem integral_mul_sin_le_two_mul_sub {n : ℤ} (hn : n ≠ 0) (φ : ℝ) {h : ℝ → ℝ}
    (hh : ContinuousOn h (Icc 0 (2 * Real.pi))) {m M : ℝ}
    (hb : ∀ t ∈ Icc 0 (2 * Real.pi), m ≤ h t ∧ h t ≤ M) :
    ∫ t in (0 : ℝ)..(2 * Real.pi), h t * Real.sin ((n : ℝ) * t - φ) ≤ 2 * (M - m) := by
  have h1 := integral_mul_cos_le_two_mul_sub hn (φ + Real.pi / 2) hh hb
  have hcongr : ∫ t in (0 : ℝ)..(2 * Real.pi), h t * Real.sin ((n : ℝ) * t - φ) =
      ∫ t in (0 : ℝ)..(2 * Real.pi), h t * Real.cos ((n : ℝ) * t - (φ + Real.pi / 2)) := by
    apply intervalIntegral.integral_congr; intro t _; dsimp only
    have : (n : ℝ) * t - (φ + Real.pi / 2) = ((n : ℝ) * t - φ) - Real.pi / 2 := by ring
    rw [this, Real.cos_sub_pi_div_two]
  linarith

/-- Strict integral-splitting upper bound for bounded continuous functions against `sin(n t - φ)`
when `m < M`. -/
theorem integral_mul_sin_lt_two_mul_sub_of_continuous_lt {n : ℤ} (hn : n ≠ 0) (φ : ℝ)
    {h : ℝ → ℝ} (hh : ContinuousOn h (Icc 0 (2 * Real.pi))) {m M : ℝ} (hmM : m < M)
    (hb : ∀ t ∈ Icc 0 (2 * Real.pi), m ≤ h t ∧ h t ≤ M) :
    ∫ t in (0 : ℝ)..(2 * Real.pi), h t * Real.sin ((n : ℝ) * t - φ) < 2 * (M - m) := by
  have h1 := integral_mul_cos_lt_two_mul_sub_of_continuous_lt hn (φ + Real.pi / 2) hh hmM hb
  have hcongr : ∫ t in (0 : ℝ)..(2 * Real.pi), h t * Real.sin ((n : ℝ) * t - φ) =
      ∫ t in (0 : ℝ)..(2 * Real.pi), h t * Real.cos ((n : ℝ) * t - (φ + Real.pi / 2)) := by
    apply intervalIntegral.integral_congr; intro t _; dsimp only
    have : (n : ℝ) * t - (φ + Real.pi / 2) = ((n : ℝ) * t - φ) - Real.pi / 2 := by ring
    rw [this, Real.cos_sub_pi_div_two]
  linarith

/-- Uniform large-amplitude asymptotic lower bound: for `1 ≤ n`, `δ > 0`, and any `M_w : ℝ`, if
`h` is continuous with limits `L_neg` at `-∞` and `L_pos` at `+∞`, then
`∫_0^{2π} h(R cos(n t - φ) + w(t)) cos(n t - φ) dt` is at least `2 (L_pos - L_neg) - δ` for all
sufficiently large `R`, uniformly in `φ` and continuous `w` satisfying `|w t| ≤ M_w`. -/
theorem exists_large_amp_integral_mul_cos_ge {n : ℕ} (hn : 1 ≤ n) {h : ℝ → ℝ} (hh : Continuous h)
    {L_neg L_pos : ℝ} (hbot : Tendsto h atBot (𝓝 L_neg)) (htop : Tendsto h atTop (𝓝 L_pos))
    {M_w δ : ℝ} (hδ : 0 < δ) :
    ∃ R₀ > 0, ∀ R ≥ R₀, ∀ φ : ℝ, ∀ w : ℝ → ℝ, Continuous w → (∀ t, |w t| ≤ M_w) →
      2 * (L_pos - L_neg) - δ ≤
        ∫ t in (0 : ℝ)..(2 * Real.pi),
          h (R * Real.cos ((n : ℝ) * t - φ) + w t) * Real.cos ((n : ℝ) * t - φ) := by
  have hnZ : (n : ℤ) ≠ 0 := by omega
  obtain ⟨A₁, hA₁⟩ := eventually_atTop.mp (htop.eventually (Metric.ball_mem_nhds L_pos zero_lt_one))
  obtain ⟨A₂, hA₂⟩ := eventually_atBot.mp (hbot.eventually (Metric.ball_mem_nhds L_neg zero_lt_one))
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hh.continuousOn (s := Icc (min A₂ A₁) (max A₂ A₁)))
  let B : ℝ := max (max C 0) (max (|L_pos| + 1) (|L_neg| + 1))
  have hB : ∀ x : ℝ, |h x| ≤ B := fun x ↦ by
    by_cases h1 : A₁ ≤ x
    · have hd : |h x - L_pos| < 1 := by simpa [Real.dist_eq] using hA₁ x h1
      have htri : |h x| ≤ |L_pos| + 1 := by linarith [abs_sub_abs_le_abs_sub (h x) L_pos]
      exact le_trans htri (le_trans (le_max_left _ _) (le_max_right _ _))
    · by_cases h2 : x ≤ A₂
      · have hd : |h x - L_neg| < 1 := by simpa [Real.dist_eq] using hA₂ x h2
        have htri : |h x| ≤ |L_neg| + 1 := by linarith [abs_sub_abs_le_abs_sub (h x) L_neg]
        exact le_trans htri (le_trans (le_max_right _ _) (le_max_right _ _))
      · have hx : x ∈ Icc (min A₂ A₁) (max A₂ A₁) :=
          ⟨le_trans (min_le_left _ _) (le_of_not_ge h2),
           le_trans (le_of_not_ge h1) (le_max_right _ _)⟩
        exact le_trans (by simpa using hC x hx)
          (le_trans (le_max_left _ _) (le_max_left _ _))
  let K : ℝ := B + |L_pos| + |L_neg| + 1
  have hK : 0 < K := by
    have hB0 : 0 ≤ B := le_trans (le_max_right C 0) (le_max_left _ _)
    dsimp only [K]; linarith [abs_nonneg L_pos, abs_nonneg L_neg]
  let ε : ℝ := δ / (4 * Real.pi * K)
  have hε : 0 < ε := by positivity
  obtain ⟨X₁, hX₁⟩ := eventually_atTop.mp
    (htop.eventually (Metric.ball_mem_nhds L_pos (by linarith : 0 < δ / 8)))
  obtain ⟨X₂, hX₂⟩ := eventually_atBot.mp
    (hbot.eventually (Metric.ball_mem_nhds L_neg (by linarith : 0 < δ / 8)))
  let R₀ : ℝ := max 1 ((max X₁ (max (-X₂) 0) + M_w) / ε)
  refine ⟨R₀, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun R hR φ w hw hwb ↦ ?_⟩
  have hRε : max X₁ (max (-X₂) 0) + M_w ≤ R * ε :=
    (div_le_iff₀ hε).mp (le_trans (le_max_right _ _) hR)
  let c : ℝ → ℝ := fun t ↦ Real.cos ((n : ℝ) * t - φ)
  have hc_cont : Continuous c :=
    Real.continuous_cos.comp ((continuous_const.mul continuous_id).sub continuous_const)
  have hpt : ∀ t ∈ Icc (0 : ℝ) (2 * Real.pi),
      (L_pos * max (c t) 0 + L_neg * min (c t) 0) - h (R * c t + w t) * c t ≤
        K * ε + (δ / 8) * |c t| := fun t _ ↦ by
    have hwt := abs_le.mp (hwb t)
    have hR0 : 0 ≤ R := le_trans (le_trans zero_le_one (le_max_left _ _)) hR
    by_cases hc1 : ε ≤ c t
    · have harg : X₁ ≤ R * c t + w t := by
        have := mul_le_mul_of_nonneg_left hc1 hR0
        linarith [le_max_left X₁ (max (-X₂) 0)]
      have hdiff : |h (R * c t + w t) - L_pos| < δ / 8 := by
        simpa [Real.dist_eq] using hX₁ _ harg
      have hpos : 0 ≤ c t := le_trans (le_of_lt hε) hc1
      rw [max_eq_left hpos, min_eq_right hpos, abs_of_nonneg hpos]
      have h1 := mul_le_mul_of_nonneg_right (by linarith [(abs_lt.mp hdiff).1] :
        L_pos - h (R * c t + w t) ≤ δ / 8) hpos
      linarith [mul_nonneg (le_of_lt hK) (le_of_lt hε)]
    · by_cases hc2 : c t ≤ -ε
      · have harg : R * c t + w t ≤ X₂ := by
          have := mul_le_mul_of_nonneg_left hc2 hR0
          have := le_trans (le_max_left (-X₂) 0) (le_max_right X₁ _)
          linarith
        have hdiff : |h (R * c t + w t) - L_neg| < δ / 8 := by
          simpa [Real.dist_eq] using hX₂ _ harg
        have hneg : c t ≤ 0 := by linarith
        rw [max_eq_right hneg, min_eq_left hneg, abs_of_nonpos hneg]
        have hle : h (R * c t + w t) - L_neg ≤ δ / 8 := le_of_lt (abs_lt.mp hdiff).2
        have h2 : 0 ≤ K * ε := by positivity
        nlinarith
      · have habs_c : |c t| < ε := abs_lt.mpr ⟨by linarith, by linarith⟩
        have hBx := abs_le.mp (hB (R * c t + w t))
        have hnonneg : 0 ≤ (δ / 8) * |c t| := by positivity
        rcases le_total 0 (c t) with hpos | hneg
        · rw [max_eq_left hpos, min_eq_right hpos]
          have hdiff : L_pos - h (R * c t + w t) ≤ K := by
            dsimp only [K]; linarith [le_abs_self L_pos, abs_nonneg L_neg]
          have h1 : (L_pos - h (R * c t + w t)) * c t ≤ K * ε := by
            rw [abs_of_nonneg hpos] at habs_c
            nlinarith
          linarith
        · rw [max_eq_right hneg, min_eq_left hneg]
          have hdiff : h (R * c t + w t) - L_neg ≤ K := by
            dsimp only [K]; linarith [neg_le_abs L_neg, abs_nonneg L_pos]
          have h1 : (L_neg - h (R * c t + w t)) * c t ≤ K * ε := by
            rw [abs_of_nonpos hneg] at habs_c
            nlinarith
          linarith
  have hint_max : IntervalIntegrable (fun t ↦ L_pos * max (c t) 0) volume 0 (2 * Real.pi) :=
    (continuous_const.mul (hc_cont.max continuous_const)).intervalIntegrable _ _
  have hint_min : IntervalIntegrable (fun t ↦ L_neg * min (c t) 0) volume 0 (2 * Real.pi) :=
    (continuous_const.mul (hc_cont.min continuous_const)).intervalIntegrable _ _
  have hint_h : IntervalIntegrable (fun t ↦ h (R * c t + w t) * c t) volume 0 (2 * Real.pi) :=
    ((hh.comp ((continuous_const.mul hc_cont).add hw)).mul hc_cont).intervalIntegrable _ _
  have hint_abs : IntervalIntegrable (fun t ↦ (δ / 8) * |c t|) volume 0 (2 * Real.pi) :=
    (continuous_const.mul hc_cont.abs).intervalIntegrable _ _
  have hmono := intervalIntegral.integral_mono_on (le_of_lt Real.two_pi_pos)
    ((hint_max.add hint_min).sub hint_h) (intervalIntegrable_const.add hint_abs) hpt
  have hcast : ((n : ℤ) : ℝ) = (n : ℝ) := by norm_cast
  have hlhs_eval : ∫ t in (0 : ℝ)..(2 * Real.pi),
      ((L_pos * max (c t) 0 + L_neg * min (c t) 0) - h (R * c t + w t) * c t) =
      2 * (L_pos - L_neg) - ∫ t in (0 : ℝ)..(2 * Real.pi), h (R * c t + w t) * c t := by
    rw [intervalIntegral.integral_sub (hint_max.add hint_min) hint_h,
      intervalIntegral.integral_add hint_max hint_min,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have hmax := integral_max_cos_zero_eq_two hnZ φ
    have hmin := integral_min_cos_zero_eq_neg_two hnZ φ
    rw [hcast] at hmax hmin; dsimp only [c]; rw [hmax, hmin]; ring
  have hrhs_eval : ∫ t in (0 : ℝ)..(2 * Real.pi), (K * ε + (δ / 8) * |c t|) = δ := by
    have hadd := intervalIntegral.integral_add
      (intervalIntegrable_const (c := K * ε) (μ := volume) (a := 0) (b := 2 * Real.pi)) hint_abs
    rw [hadd, intervalIntegral.integral_const, intervalIntegral.integral_const_mul, smul_eq_mul]
    have habs := integral_abs_cos_eq_four hnZ φ
    rw [hcast] at habs; dsimp only [c]; rw [habs]
    dsimp only [ε]
    have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
    have hKne : K ≠ 0 := ne_of_gt hK
    field_simp [hpi, hKne]; ring
  linarith

/-! ### 3. Resonant Integration-by-Parts Identity and Lyapunov Increment -/

/-- The resonant Liénard–Lyapunov functional `V(x, v) = v cos δ - n x sin δ + F(x) cos δ`. -/
@[expose] noncomputable def resonantLyapunov (f : ℝ → ℝ) (n : ℕ) (δ : ℝ) (ξ : ℝ × ℝ) : ℝ :=
  ξ.2 * Real.cos δ - (n : ℝ) * ξ.1 * Real.sin δ + lienardPrimitive f ξ.1 * Real.cos δ

/-- Explicit defining formula for `PaperLib.ODE.resonantLyapunov`. -/
theorem resonantLyapunov_def (f : ℝ → ℝ) (n : ℕ) (δ : ℝ) :
    resonantLyapunov f n δ = fun ξ ↦
      ξ.2 * Real.cos δ - (n : ℝ) * ξ.1 * Real.sin δ + lienardPrimitive f ξ.1 * Real.cos δ := rfl

@[simp, grind =]
theorem resonantLyapunov_apply (f : ℝ → ℝ) (n : ℕ) (δ : ℝ) (ξ : ℝ × ℝ) :
    resonantLyapunov f n δ ξ =
      ξ.2 * Real.cos δ - (n : ℝ) * ξ.1 * Real.sin δ + lienardPrimitive f ξ.1 * Real.cos δ := rfl

/-- The resonant Lyapunov functional is continuous whenever `f` is continuous. -/
theorem continuous_resonantLyapunov {f : ℝ → ℝ} (hf : Continuous f) (n : ℕ) (δ : ℝ) :
    Continuous (resonantLyapunov f n δ) := by
  rw [resonantLyapunov_def]
  exact ((continuous_snd.mul continuous_const).sub
    ((continuous_const.mul continuous_fst).mul continuous_const)).add
    (((continuous_lienardPrimitive hf).comp continuous_fst).mul continuous_const)

/-- Fundamental resonant integration-by-parts identity over `[0, 2π]` expressing the increment
of `PaperLib.ODE.resonantLyapunov` along any solution `(x, x')` on `[0, 2π]`. -/
theorem resonant_ibp_identity_Icc {f g e x x' : ℝ → ℝ} {n : ℕ} (δ : ℝ)
    (hf : Continuous f) (hg : Continuous g) (he : Continuous e)
    (hx : ∀ t ∈ Icc (0 : ℝ) (2 * Real.pi), HasDerivWithinAt x (x' t) (Icc 0 (2 * Real.pi)) t)
    (hx' : ∀ t ∈ Icc (0 : ℝ) (2 * Real.pi),
      HasDerivWithinAt x' (-f (x t) * x' t - g (x t) - (n : ℝ) ^ 2 * x t + e t)
        (Icc 0 (2 * Real.pi)) t) :
    resonantLyapunov f n δ (x (2 * Real.pi), x' (2 * Real.pi)) -
        resonantLyapunov f n δ (x 0, x' 0) +
      (n : ℝ) * (∫ t in (0 : ℝ)..(2 * Real.pi),
        lienardPrimitive f (x t) * Real.sin ((n : ℝ) * t - δ)) +
      (∫ t in (0 : ℝ)..(2 * Real.pi), g (x t) * Real.cos ((n : ℝ) * t - δ)) =
      ∫ t in (0 : ℝ)..(2 * Real.pi), e t * Real.cos ((n : ℝ) * t - δ) := by
  let Φ : ℝ → ℝ := fun t ↦
    (x' t + lienardPrimitive f (x t)) * Real.cos ((n : ℝ) * t - δ) +
      (n : ℝ) * x t * Real.sin ((n : ℝ) * t - δ)
  let Φ' : ℝ → ℝ := fun t ↦
    e t * Real.cos ((n : ℝ) * t - δ) - g (x t) * Real.cos ((n : ℝ) * t - δ) -
      (n : ℝ) * (lienardPrimitive f (x t) * Real.sin ((n : ℝ) * t - δ))
  have hΦ_deriv : ∀ t ∈ Icc (0 : ℝ) (2 * Real.pi),
      HasDerivWithinAt Φ (Φ' t) (Icc 0 (2 * Real.pi)) t := by
    intro t ht
    have hF : HasDerivWithinAt (fun s ↦ lienardPrimitive f (x s))
        (f (x t) * x' t) (Icc 0 (2 * Real.pi)) t :=
      (hasDerivAt_lienardPrimitive hf (x t)).comp_hasDerivWithinAt t (hx t ht)
    have hu : HasDerivWithinAt (fun s ↦ x' s + lienardPrimitive f (x s))
        (-g (x t) - (n : ℝ) ^ 2 * x t + e t) (Icc 0 (2 * Real.pi)) t := by
      convert (hx' t ht).add hF using 1; ring
    have hlin : HasDerivAt (fun s ↦ (n : ℝ) * s - δ) (n : ℝ) t := by
      have hd := ((hasDerivAt_id t).const_mul (n : ℝ)).sub_const δ
      rw [mul_one] at hd; exact hd
    have hcos : HasDerivWithinAt (fun s ↦ Real.cos ((n : ℝ) * s - δ))
        (-Real.sin ((n : ℝ) * t - δ) * (n : ℝ)) (Icc 0 (2 * Real.pi)) t :=
      (hlin.cos).hasDerivWithinAt
    have hsin : HasDerivWithinAt (fun s ↦ Real.sin ((n : ℝ) * s - δ))
        (Real.cos ((n : ℝ) * t - δ) * (n : ℝ)) (Icc 0 (2 * Real.pi)) t :=
      (hlin.sin).hasDerivWithinAt
    convert (hu.mul hcos).add (((hx t ht).const_mul (n : ℝ)).mul hsin) using 1
    dsimp only [Φ']; ring
  have hx_cont : ContinuousOn x (Icc 0 (2 * Real.pi)) := fun t ht ↦ (hx t ht).continuousWithinAt
  have hΦ_cont : ContinuousOn Φ (Icc 0 (2 * Real.pi)) :=
    fun t ht ↦ (hΦ_deriv t ht).continuousWithinAt
  have hcos_c : ContinuousOn (fun t ↦ Real.cos ((n : ℝ) * t - δ)) (Icc 0 (2 * Real.pi)) :=
    (Real.continuous_cos.comp
      ((continuous_const.mul continuous_id).sub continuous_const)).continuousOn
  have hsin_c : ContinuousOn (fun t ↦ Real.sin ((n : ℝ) * t - δ)) (Icc 0 (2 * Real.pi)) :=
    (Real.continuous_sin.comp
      ((continuous_const.mul continuous_id).sub continuous_const)).continuousOn
  have hint_e : IntervalIntegrable (fun t ↦ e t * Real.cos ((n : ℝ) * t - δ))
      volume 0 (2 * Real.pi) :=
    (he.continuousOn.mul hcos_c).intervalIntegrable_of_Icc (le_of_lt Real.two_pi_pos)
  have hint_g : IntervalIntegrable (fun t ↦ g (x t) * Real.cos ((n : ℝ) * t - δ))
      volume 0 (2 * Real.pi) :=
    ((hg.comp_continuousOn hx_cont).mul hcos_c).intervalIntegrable_of_Icc
      (le_of_lt Real.two_pi_pos)
  have hint_F : IntervalIntegrable (fun t ↦ lienardPrimitive f (x t) * Real.sin ((n : ℝ) * t - δ))
      volume 0 (2 * Real.pi) :=
    (((continuous_lienardPrimitive hf).comp_continuousOn hx_cont).mul
      hsin_c).intervalIntegrable_of_Icc (le_of_lt Real.two_pi_pos)
  have hftc : ∫ t in (0 : ℝ)..(2 * Real.pi), Φ' t = Φ (2 * Real.pi) - Φ 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (le_of_lt Real.two_pi_pos) hΦ_cont
      (fun t ht ↦ (hΦ_deriv t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
      ((hint_e.sub hint_g).sub (hint_F.const_mul (n : ℝ)))
  have hΦ0 : Φ 0 = resonantLyapunov f n δ (x 0, x' 0) := by
    dsimp only [Φ, resonantLyapunov]; simp [Real.cos_neg, Real.sin_neg]; ring
  have hΦ2pi : Φ (2 * Real.pi) = resonantLyapunov f n δ (x (2 * Real.pi), x' (2 * Real.pi)) := by
    dsimp only [Φ, resonantLyapunov]
    have hc2 : Real.cos ((n : ℝ) * (2 * Real.pi) - δ) = Real.cos δ := by
      have : (n : ℝ) * (2 * Real.pi) - δ = -δ + (n : ℝ) * (2 * Real.pi) := by ring
      rw [this]; simpa [mul_comm, Real.cos_neg] using Real.cos_periodic.nat_mul n (-δ)
    have hs2 : Real.sin ((n : ℝ) * (2 * Real.pi) - δ) = -Real.sin δ := by
      have : (n : ℝ) * (2 * Real.pi) - δ = -δ + (n : ℝ) * (2 * Real.pi) := by ring
      rw [this]; simpa [mul_comm, Real.sin_neg] using Real.sin_periodic.nat_mul n (-δ)
    rw [hc2, hs2]; ring
  have heval : ∫ t in (0 : ℝ)..(2 * Real.pi), Φ' t =
      (∫ t in (0 : ℝ)..(2 * Real.pi), e t * Real.cos ((n : ℝ) * t - δ)) -
      (∫ t in (0 : ℝ)..(2 * Real.pi), g (x t) * Real.cos ((n : ℝ) * t - δ)) -
      (n : ℝ) * (∫ t in (0 : ℝ)..(2 * Real.pi),
        lienardPrimitive f (x t) * Real.sin ((n : ℝ) * t - δ)) := by
    dsimp only [Φ']
    rw [intervalIntegral.integral_sub (hint_e.sub hint_g) (hint_F.const_mul (n : ℝ)),
      intervalIntegral.integral_sub hint_e hint_g, intervalIntegral.integral_const_mul]
  linarith

/-- Periodic resonant integration-by-parts identity: when `x(2π) = x(0)` and `x'(2π) = x'(0)`,
the boundary Lyapunov terms cancel identically. -/
theorem resonant_ibp_identity_periodic {f g e x x' : ℝ → ℝ} {n : ℕ} (δ : ℝ)
    (hf : Continuous f) (hg : Continuous g) (he : Continuous e)
    (hx : ∀ t ∈ Icc (0 : ℝ) (2 * Real.pi), HasDerivWithinAt x (x' t) (Icc 0 (2 * Real.pi)) t)
    (hx' : ∀ t ∈ Icc (0 : ℝ) (2 * Real.pi),
      HasDerivWithinAt x' (-f (x t) * x' t - g (x t) - (n : ℝ) ^ 2 * x t + e t)
        (Icc 0 (2 * Real.pi)) t)
    (hx_per : x (2 * Real.pi) = x 0) (hx'_per : x' (2 * Real.pi) = x' 0) :
    (n : ℝ) * (∫ t in (0 : ℝ)..(2 * Real.pi),
        lienardPrimitive f (x t) * Real.sin ((n : ℝ) * t - δ)) +
      (∫ t in (0 : ℝ)..(2 * Real.pi), g (x t) * Real.cos ((n : ℝ) * t - δ)) =
      ∫ t in (0 : ℝ)..(2 * Real.pi), e t * Real.cos ((n : ℝ) * t - δ) := by
  have h := resonant_ibp_identity_Icc δ hf hg he hx hx'
  rw [hx_per, hx'_per] at h; linarith

/-! ### 4. Alonso–Ortega Discrete Divergence Lemma and Energy Bounds -/

/-- Alonso–Ortega discrete divergence lemma: if `G : E → E` and `V : E → ℝ` are continuous on a
proper normed space `E` and `V(ξ) < V(G ξ)` everywhere, then every forward orbit diverges in norm
to `+∞`. -/
theorem tendsto_norm_iterate_atTop_of_lyapunov {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    {G : E → E} (hG : Continuous G) {V : E → ℝ} (hV : Continuous V)
    (hinc : ∀ ξ, V ξ < V (G ξ)) (ξ₀ : E) :
    Tendsto (fun k ↦ ‖G^[k] ξ₀‖) atTop atTop := by
  by_contra hnot
  rw [Filter.tendsto_atTop_atTop] at hnot
  push Not at hnot
  obtain ⟨M, hM⟩ := hnot
  have hfreq : ∃ᶠ k in atTop, ‖G^[k] ξ₀‖ ≤ M := by
    rw [Filter.frequently_atTop]
    intro N; obtain ⟨k, hkN, hkM⟩ := hM N; exact ⟨k, hkN, le_of_lt hkM⟩
  obtain ⟨φ, hφ_mono, hφ_bdd⟩ := Filter.extraction_of_frequently_atTop hfreq
  have hmem : ∀ j, G^[φ j] ξ₀ ∈ Metric.closedBall (0 : E) M := fun j ↦ by
    simpa [Metric.mem_closedBall, dist_zero_right] using hφ_bdd j
  obtain ⟨η, _, ψ, hψ_mono, hψ_tend⟩ := (isCompact_closedBall (0 : E) M).isSeqCompact hmem
  let m : ℕ → ℕ := φ ∘ ψ
  have hm_mono : StrictMono m := hφ_mono.comp hψ_mono
  have hV_mono : StrictMono (fun k ↦ V (G^[k] ξ₀)) :=
    strictMono_nat_of_lt_succ fun k ↦ by rw [Function.iterate_succ_apply']; exact hinc (G^[k] ξ₀)
  have hV_sub : Tendsto (fun j ↦ V (G^[m j] ξ₀)) atTop (𝓝 (V η)) := (hV.tendsto η).comp hψ_tend
  have hV_succ : Tendsto (fun j ↦ V (G^[m j + 1] ξ₀)) atTop (𝓝 (V (G η))) := by
    have h1 : (fun j ↦ V (G^[m j + 1] ξ₀)) = fun j ↦ V (G (G^[m j] ξ₀)) :=
      funext fun j ↦ by rw [Function.iterate_succ_apply']
    rw [h1]; exact ((hV.comp hG).tendsto η).comp hψ_tend
  have hV_shift : Tendsto (fun j ↦ V (G^[m (j + 1)] ξ₀)) atTop (𝓝 (V η)) :=
    hV_sub.comp (tendsto_add_atTop_nat 1)
  have hle_seq : ∀ j, V (G^[m j + 1] ξ₀) ≤ V (G^[m (j + 1)] ξ₀) := fun j ↦
    hV_mono.monotone (Nat.succ_le_of_lt (hm_mono (Nat.lt_succ_self j)))
  have hle_lim : V (G η) ≤ V η :=
    le_of_tendsto_of_tendsto hV_succ hV_shift (Eventually.of_forall hle_seq)
  linarith [hinc η]

/-- The Liénard energy `E(x, v) = (n^2 x^2 + (v + F(x))^2) / 2`. -/
@[expose] noncomputable def lienardEnergy (f : ℝ → ℝ) (n : ℕ) (x v : ℝ) : ℝ :=
  ((n : ℝ) ^ 2 * x ^ 2 + (v + lienardPrimitive f x) ^ 2) / 2

/-- Explicit defining formula for `PaperLib.ODE.lienardEnergy`. -/
theorem lienardEnergy_def (f : ℝ → ℝ) (n : ℕ) :
    lienardEnergy f n = fun x v ↦ ((n : ℝ) ^ 2 * x ^ 2 + (v + lienardPrimitive f x) ^ 2) / 2 := rfl

@[simp, grind =]
theorem lienardEnergy_apply (f : ℝ → ℝ) (n : ℕ) (x v : ℝ) :
    lienardEnergy f n x v = ((n : ℝ) ^ 2 * x ^ 2 + (v + lienardPrimitive f x) ^ 2) / 2 := rfl

/-- The Liénard energy is everywhere nonnegative. -/
theorem lienardEnergy_nonneg (f : ℝ → ℝ) (n : ℕ) (x v : ℝ) : 0 ≤ lienardEnergy f n x v := by
  rw [lienardEnergy_apply]; positivity

private lemma le_of_hasDerivWithinAt_Icc_nonpos {a b t₀ t : ℝ} {H H' : ℝ → ℝ}
    (ht₀ : t₀ ∈ Icc a b) (ht : t ∈ Icc a b) (hle : t₀ ≤ t)
    (hH : ∀ s ∈ Icc a b, HasDerivWithinAt H (H' s) (Icc a b) s)
    (hnonpos : ∀ s ∈ Icc a b, H' s ≤ 0) : H t ≤ H t₀ := by
  refine antitoneOn_of_deriv_nonpos (convex_Icc a b) (fun s hs ↦ (hH s hs).continuousWithinAt) ?_
    ?_ ht₀ ht hle
  · rw [interior_Icc]
    exact fun s hs ↦ ((hH s (Ioo_subset_Icc_self hs)).hasDerivAt
      (Icc_mem_nhds hs.1 hs.2)).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]; intro s hs
    rw [((hH s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2)).deriv]
    exact hnonpos s (Ioo_subset_Icc_self hs)

private lemma le_of_hasDerivWithinAt_Icc_nonneg {a b t₀ t : ℝ} {H H' : ℝ → ℝ}
    (ht₀ : t₀ ∈ Icc a b) (ht : t ∈ Icc a b) (hle : t ≤ t₀)
    (hH : ∀ s ∈ Icc a b, HasDerivWithinAt H (H' s) (Icc a b) s)
    (hnonneg : ∀ s ∈ Icc a b, 0 ≤ H' s) : H t ≤ H t₀ := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc a b) (fun s hs ↦ (hH s hs).continuousWithinAt) ?_
    ?_ ht ht₀ hle
  · rw [interior_Icc]
    exact fun s hs ↦ ((hH s (Ioo_subset_Icc_self hs)).hasDerivAt
      (Icc_mem_nhds hs.1 hs.2)).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]; intro s hs
    rw [((hH s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2)).deriv]
    exact hnonneg s (Ioo_subset_Icc_self hs)

/-- Two-sided exponential Grönwall estimate for `PaperLib.ODE.lienardEnergy` on `[a, b]`, valid both
forward (`t ≥ t₀`) and backward (`t ≤ t₀`) without any lower bound on `f`. -/
theorem lienardEnergy_le_exp_mul {a b t₀ t M_F M_g M_e : ℝ} {f g e x x' : ℝ → ℝ} {n : ℕ}
    (hf : Continuous f) (ht₀ : t₀ ∈ Icc a b) (ht : t ∈ Icc a b)
    (hx : ∀ s ∈ Icc a b, HasDerivWithinAt x (x' s) (Icc a b) s)
    (hx' : ∀ s ∈ Icc a b,
      HasDerivWithinAt x' (-f (x s) * x' s - g (x s) - (n : ℝ) ^ 2 * x s + e s) (Icc a b) s)
    (hF : ∀ s ∈ Icc a b, |lienardPrimitive f (x s)| ≤ M_F)
    (hg : ∀ s ∈ Icc a b, |g (x s)| ≤ M_g)
    (he : ∀ s ∈ Icc a b, |e s| ≤ M_e) :
    lienardEnergy f n (x t) (x' t) + ((n : ℝ) ^ 2 * M_F ^ 2 + (M_g + M_e) ^ 2) / 2 ≤
      (lienardEnergy f n (x t₀) (x' t₀) + ((n : ℝ) ^ 2 * M_F ^ 2 + (M_g + M_e) ^ 2) / 2) *
        Real.exp |t - t₀| := by
  let C : ℝ := ((n : ℝ) ^ 2 * M_F ^ 2 + (M_g + M_e) ^ 2) / 2
  let E : ℝ → ℝ := fun s ↦ lienardEnergy f n (x s) (x' s)
  let E' : ℝ → ℝ := fun s ↦
    -(n : ℝ) ^ 2 * x s * lienardPrimitive f (x s) +
      (x' s + lienardPrimitive f (x s)) * (e s - g (x s))
  have hE_deriv : ∀ s ∈ Icc a b, HasDerivWithinAt E (E' s) (Icc a b) s := by
    intro s hs
    have hFs : HasDerivWithinAt (fun r ↦ lienardPrimitive f (x r))
        (f (x s) * x' s) (Icc a b) s :=
      (hasDerivAt_lienardPrimitive hf (x s)).comp_hasDerivWithinAt s (hx s hs)
    have hu : HasDerivWithinAt (fun r ↦ x' r + lienardPrimitive f (x r))
        (-g (x s) - (n : ℝ) ^ 2 * x s + e s) (Icc a b) s := by
      convert (hx' s hs).add hFs using 1; ring
    have hE_raw := ((((hx s hs).pow 2).const_mul ((n : ℝ) ^ 2)).add (hu.pow 2)).div_const 2
    refine hE_raw.congr_deriv ?_
    dsimp only [E']; ring
  have hE'_abs : ∀ s ∈ Icc a b, |E' s| ≤ E s + C := by
    intro s hs
    have hFs := hF s hs; have hgs := hg s hs; have hes := he s hs
    have hsqF : lienardPrimitive f (x s) ^ 2 ≤ M_F ^ 2 := by
      nlinarith [sq_abs (lienardPrimitive f (x s)), abs_nonneg (lienardPrimitive f (x s))]
    have hsqeg : (e s - g (x s)) ^ 2 ≤ (M_g + M_e) ^ 2 := by
      have habs : |e s - g (x s)| ≤ M_g + M_e := le_trans (abs_sub (e s) (g (x s))) (by linarith)
      nlinarith [sq_abs (e s - g (x s)), abs_nonneg (e s - g (x s))]
    have h1 : |-(n : ℝ) ^ 2 * x s * lienardPrimitive f (x s)| ≤
        ((n : ℝ) ^ 2 * x s ^ 2 + (n : ℝ) ^ 2 * M_F ^ 2) / 2 := by
      have hneg_eq : -(n : ℝ) ^ 2 * x s * lienardPrimitive f (x s) =
          -((n : ℝ) ^ 2 * x s * lienardPrimitive f (x s)) := by ring
      rw [hneg_eq, abs_neg, abs_mul, abs_mul, abs_pow, abs_of_nonneg (Nat.cast_nonneg n)]
      nlinarith [sq_nonneg ((n : ℝ) * |x s| - (n : ℝ) * |lienardPrimitive f (x s)|),
        sq_abs (x s), sq_abs (lienardPrimitive f (x s))]
    have h2 : |(x' s + lienardPrimitive f (x s)) * (e s - g (x s))| ≤
        ((x' s + lienardPrimitive f (x s)) ^ 2 + (M_g + M_e) ^ 2) / 2 := by
      rw [abs_mul]
      nlinarith [sq_nonneg (|x' s + lienardPrimitive f (x s)| - |e s - g (x s)|),
        sq_abs (x' s + lienardPrimitive f (x s)), sq_abs (e s - g (x s))]
    have htri := abs_add_le (-(n : ℝ) ^ 2 * x s * lienardPrimitive f (x s))
      ((x' s + lienardPrimitive f (x s)) * (e s - g (x s)))
    have hE_eq : E s = ((n : ℝ) ^ 2 * x s ^ 2 + (x' s + lienardPrimitive f (x s)) ^ 2) / 2 := rfl
    have hC_eq : C = ((n : ℝ) ^ 2 * M_F ^ 2 + (M_g + M_e) ^ 2) / 2 := rfl
    linarith
  rcases le_total t₀ t with hle | hle
  · have hH_deriv : ∀ s ∈ Icc a b,
        HasDerivWithinAt (fun r ↦ (E r + C) * Real.exp (-(r - t₀)))
          ((E' s - (E s + C)) * Real.exp (-(s - t₀))) (Icc a b) s := by
      intro s hs
      have hexp : HasDerivWithinAt (fun r ↦ Real.exp (-(r - t₀)))
          (Real.exp (-(s - t₀)) * (-1)) (Icc a b) s := by
        have hlin : HasDerivAt (fun r ↦ -(r - t₀)) (-1) s :=
          ((hasDerivAt_id s).sub_const t₀).neg
        exact ((Real.hasDerivAt_exp (-(s - t₀))).comp s hlin).hasDerivWithinAt
      convert ((hE_deriv s hs).add_const C).mul hexp using 1; ring
    have hmono := le_of_hasDerivWithinAt_Icc_nonpos ht₀ ht hle hH_deriv fun s hs ↦
      mul_nonpos_of_nonpos_of_nonneg (by linarith [(abs_le.mp (hE'_abs s hs)).2])
        (le_of_lt (Real.exp_pos _))
    rw [sub_self, neg_zero, Real.exp_zero, mul_one] at hmono
    rw [abs_of_nonneg (sub_nonneg.mpr hle)]
    have hmul := mul_le_mul_of_nonneg_right hmono (le_of_lt (Real.exp_pos (t - t₀)))
    rwa [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at hmul
  · have hH_deriv : ∀ s ∈ Icc a b,
        HasDerivWithinAt (fun r ↦ (E r + C) * Real.exp (r - t₀))
          ((E' s + (E s + C)) * Real.exp (s - t₀)) (Icc a b) s := by
      intro s hs
      have hexp : HasDerivWithinAt (fun r ↦ Real.exp (r - t₀))
          (Real.exp (s - t₀) * 1) (Icc a b) s :=
        (((hasDerivAt_id s).sub_const t₀).exp).hasDerivWithinAt
      convert ((hE_deriv s hs).add_const C).mul hexp using 1; ring
    have hmono := le_of_hasDerivWithinAt_Icc_nonneg ht₀ ht hle hH_deriv fun s hs ↦
      mul_nonneg (by linarith [(abs_le.mp (hE'_abs s hs)).1]) (le_of_lt (Real.exp_pos _))
    rw [sub_self, Real.exp_zero, mul_one] at hmono
    rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
    have hmul := mul_le_mul_of_nonneg_right hmono (le_of_lt (Real.exp_pos (t₀ - t)))
    have hcancel : t - t₀ + (t₀ - t) = 0 := by ring
    rwa [mul_assoc, ← Real.exp_add, hcancel, Real.exp_zero, mul_one] at hmul

/-- Two-sided uniform phase-space bound on `x(t)^2 + x'(t)^2` on `[a, b]` in terms of
`x(t₀)^2 + x'(t₀)^2`, `|t - t₀|`, and sup bounds `M_F`, `M_g`, `M_e`, valid both forward and
backward without any lower bound on `f`. -/
theorem lienardEnergy_bound_Icc {a b t₀ t M_F M_g M_e : ℝ} {f g e x x' : ℝ → ℝ} {n : ℕ}
    (hn : 1 ≤ n) (hf : Continuous f) (ht₀ : t₀ ∈ Icc a b) (ht : t ∈ Icc a b)
    (hx : ∀ s ∈ Icc a b, HasDerivWithinAt x (x' s) (Icc a b) s)
    (hx' : ∀ s ∈ Icc a b,
      HasDerivWithinAt x' (-f (x s) * x' s - g (x s) - (n : ℝ) ^ 2 * x s + e s) (Icc a b) s)
    (hF : ∀ s ∈ Icc a b, |lienardPrimitive f (x s)| ≤ M_F)
    (hg : ∀ s ∈ Icc a b, |g (x s)| ≤ M_g)
    (he : ∀ s ∈ Icc a b, |e s| ≤ M_e) :
    x t ^ 2 + x' t ^ 2 ≤
      4 * (((n : ℝ) ^ 2 + 1) * (x t₀ ^ 2 + x' t₀ ^ 2) + M_F ^ 2 +
        ((n : ℝ) ^ 2 * M_F ^ 2 + (M_g + M_e) ^ 2) / 2) * Real.exp |t - t₀| + 2 * M_F ^ 2 := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith
  have hFt : lienardPrimitive f (x t) ^ 2 ≤ M_F ^ 2 := by
    have := hF t ht
    nlinarith [sq_abs (lienardPrimitive f (x t)), abs_nonneg (lienardPrimitive f (x t))]
  have hFt₀ : lienardPrimitive f (x t₀) ^ 2 ≤ M_F ^ 2 := by
    have := hF t₀ ht₀
    nlinarith [sq_abs (lienardPrimitive f (x t₀)), abs_nonneg (lienardPrimitive f (x t₀))]
  have hlow : x t ^ 2 + x' t ^ 2 ≤ 4 * lienardEnergy f n (x t) (x' t) + 2 * M_F ^ 2 := by
    rw [lienardEnergy_apply]
    have h1 : x t ^ 2 ≤ (n : ℝ) ^ 2 * x t ^ 2 := by nlinarith [sq_nonneg (x t)]
    have h2 : x' t ^ 2 ≤ 2 * (x' t + lienardPrimitive f (x t)) ^ 2 +
        2 * lienardPrimitive f (x t) ^ 2 := by
      nlinarith [sq_nonneg (x' t + 2 * lienardPrimitive f (x t))]
    nlinarith [sq_nonneg (x t)]
  have hhigh : lienardEnergy f n (x t₀) (x' t₀) ≤
      ((n : ℝ) ^ 2 + 1) * (x t₀ ^ 2 + x' t₀ ^ 2) + M_F ^ 2 := by
    rw [lienardEnergy_apply]
    have h1 : (x' t₀ + lienardPrimitive f (x t₀)) ^ 2 ≤
        2 * x' t₀ ^ 2 + 2 * lienardPrimitive f (x t₀) ^ 2 := by
      nlinarith [sq_nonneg (x' t₀ - lienardPrimitive f (x t₀))]
    nlinarith [sq_nonneg (x t₀), sq_nonneg (x' t₀)]
  have hexp := lienardEnergy_le_exp_mul hf ht₀ ht hx hx' hF hg he
  have hC0 : 0 ≤ ((n : ℝ) ^ 2 * M_F ^ 2 + (M_g + M_e) ^ 2) / 2 := by positivity
  have hpos := Real.exp_pos |t - t₀|
  nlinarith

/-- Forward energy bound on `[0, 2π]` under lower-bounded damping `f(x) ≥ α`, bounded restoring
force `|g(x)| ≤ M_g`, continuous forcing `e`, and `1 ≤ n`. -/
theorem energy_bound_Icc_of_lower_bound {f g e : ℝ → ℝ} {n : ℕ} {α M_g : ℝ}
    (hn : 1 ≤ n) (hf : ∀ z, α ≤ f z) (hg : ∀ z, |g z| ≤ M_g) (he : Continuous e) (c₀ : ℝ) :
    ∃ c : ℝ, ∀ x x' : ℝ → ℝ,
      (∀ t ∈ Icc (0 : ℝ) (2 * Real.pi), HasDerivWithinAt x (x' t) (Icc 0 (2 * Real.pi)) t) →
      (∀ t ∈ Icc (0 : ℝ) (2 * Real.pi),
        HasDerivWithinAt x' (-f (x t) * x' t - g (x t) - (n : ℝ) ^ 2 * x t + e t)
          (Icc 0 (2 * Real.pi)) t) →
      x 0 ^ 2 + (n : ℝ) ^ 2 * x' 0 ^ 2 ≤ c₀ →
      ∀ t ∈ Icc (0 : ℝ) (2 * Real.pi), x t ^ 2 + (n : ℝ) ^ 2 * x' t ^ 2 ≤ c := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith
  have hn4 : (1 : ℝ) ≤ (n : ℝ) ^ 4 := by
    have : (n : ℝ) ^ 4 = ((n : ℝ) ^ 2) ^ 2 := by ring
    rw [this]; nlinarith
  obtain ⟨M_e, hMe⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (he.continuousOn (s := Icc (0 : ℝ) (2 * Real.pi)))
  let M_e' : ℝ := max M_e 0
  have hMe' : ∀ t ∈ Icc (0 : ℝ) (2 * Real.pi), |e t| ≤ M_e' := fun t ht ↦
    le_trans (by simpa using hMe t ht) (le_max_left _ _)
  let lam : ℝ := 2 * max (-α) 0 + 1
  have hlam : 1 ≤ lam := by dsimp only [lam]; linarith [le_max_right (-α) 0]
  let K : ℝ := (M_g + M_e') ^ 2 / 2
  have hK0 : 0 ≤ K := by positivity
  let c : ℝ := 2 * (n : ℝ) ^ 2 * (((n : ℝ) ^ 2 * max c₀ 0 / 2 + K) *
    Real.exp (lam * (2 * Real.pi)))
  refine ⟨c, fun x x' hx hx' hinit t ht ↦ ?_⟩
  let W : ℝ → ℝ := fun s ↦ ((n : ℝ) ^ 2 * x s ^ 2 + x' s ^ 2) / 2
  let W' : ℝ → ℝ := fun s ↦ -f (x s) * x' s ^ 2 + x' s * (e s - g (x s))
  have hW_deriv : ∀ s ∈ Icc (0 : ℝ) (2 * Real.pi),
      HasDerivWithinAt W (W' s) (Icc 0 (2 * Real.pi)) s := by
    intro s hs
    convert ((((hx s hs).pow 2).const_mul ((n : ℝ) ^ 2)).add ((hx' s hs).pow 2)).div_const 2
      using 1
    dsimp only [W']; ring
  have hW'_le : ∀ s ∈ Icc (0 : ℝ) (2 * Real.pi), W' s ≤ lam * (W s + K) := by
    intro s hs
    have hfs : -f (x s) ≤ max (-α) 0 := le_trans (neg_le_neg (hf (x s))) (le_max_left _ _)
    have hge : |e s - g (x s)| ≤ M_g + M_e' :=
      le_trans (abs_sub (e s) (g (x s))) (by linarith [hMe' s hs, hg (x s)])
    have hsq : (e s - g (x s)) ^ 2 ≤ (M_g + M_e') ^ 2 := by
      nlinarith [sq_abs (e s - g (x s)), abs_nonneg (e s - g (x s))]
    have hprod : x' s * (e s - g (x s)) ≤ (x' s ^ 2 + (M_g + M_e') ^ 2) / 2 := by
      nlinarith [sq_nonneg (x' s - (e s - g (x s)))]
    have hterm1 : -f (x s) * x' s ^ 2 ≤ max (-α) 0 * x' s ^ 2 :=
      mul_le_mul_of_nonneg_right hfs (sq_nonneg _)
    have hW_ge : x' s ^ 2 / 2 ≤ W s := by dsimp only [W]; nlinarith [sq_nonneg (x s)]
    have hW0 : 0 ≤ W s := by dsimp only [W]; positivity
    dsimp only [W', lam, K]
    nlinarith [le_max_right (-α) 0]
  have hH_deriv : ∀ s ∈ Icc (0 : ℝ) (2 * Real.pi),
      HasDerivWithinAt (fun r ↦ (W r + K) * Real.exp (-lam * r))
        ((W' s - lam * (W s + K)) * Real.exp (-lam * s)) (Icc 0 (2 * Real.pi)) s := by
    intro s hs
    have hlin : HasDerivAt (fun r ↦ -lam * r) (-lam) s := by
      simpa using (hasDerivAt_id s).const_mul (-lam)
    have hexp : HasDerivWithinAt (fun r ↦ Real.exp (-lam * r))
        (Real.exp (-lam * s) * (-lam)) (Icc 0 (2 * Real.pi)) s :=
      ((Real.hasDerivAt_exp (-lam * s)).comp s hlin).hasDerivWithinAt
    convert ((hW_deriv s hs).add_const K).mul hexp using 1; ring
  have h0_mem : (0 : ℝ) ∈ Icc (0 : ℝ) (2 * Real.pi) := ⟨le_rfl, le_of_lt Real.two_pi_pos⟩
  have hmono := le_of_hasDerivWithinAt_Icc_nonpos h0_mem ht ht.1 hH_deriv fun s hs ↦
    mul_nonpos_of_nonpos_of_nonneg (by linarith [hW'_le s hs]) (le_of_lt (Real.exp_pos _))
  rw [mul_zero, Real.exp_zero, mul_one] at hmono
  have hW_bound : W t + K ≤ (W 0 + K) * Real.exp (lam * (2 * Real.pi)) := by
    have h1 := mul_le_mul_of_nonneg_right hmono (le_of_lt (Real.exp_pos (lam * t)))
    have hcancel : -lam * t + lam * t = 0 := by ring
    rw [mul_assoc, ← Real.exp_add, hcancel, Real.exp_zero, mul_one] at h1
    have hW0_nonneg : 0 ≤ W 0 + K := by dsimp only [W]; positivity
    have hexp_le : Real.exp (lam * t) ≤ Real.exp (lam * (2 * Real.pi)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 (by linarith))
    exact le_trans h1 (mul_le_mul_of_nonneg_left hexp_le hW0_nonneg)
  have hW0_le : W 0 ≤ (n : ℝ) ^ 2 * max c₀ 0 / 2 := by
    dsimp only [W]
    have hle1 : x' 0 ^ 2 ≤ (n : ℝ) ^ 4 * x' 0 ^ 2 :=
      le_mul_of_one_le_left (sq_nonneg _) hn4
    have hle2 : c₀ ≤ max c₀ 0 := le_max_left _ _
    have h3 : (n : ℝ) ^ 2 * x 0 ^ 2 + (n : ℝ) ^ 4 * x' 0 ^ 2 =
        (n : ℝ) ^ 2 * (x 0 ^ 2 + (n : ℝ) ^ 2 * x' 0 ^ 2) := by ring
    have h4 : (n : ℝ) ^ 2 * (x 0 ^ 2 + (n : ℝ) ^ 2 * x' 0 ^ 2) ≤ (n : ℝ) ^ 2 * max c₀ 0 :=
      mul_le_mul_of_nonneg_left (le_trans hinit hle2) (by positivity)
    linarith
  have hquad_le : x t ^ 2 + (n : ℝ) ^ 2 * x' t ^ 2 ≤ 2 * (n : ℝ) ^ 2 * W t := by
    dsimp only [W]
    have hle1 : x t ^ 2 ≤ (n : ℝ) ^ 4 * x t ^ 2 := le_mul_of_one_le_left (sq_nonneg _) hn4
    linarith
  have hWt_le : W t ≤ ((n : ℝ) ^ 2 * max c₀ 0 / 2 + K) * Real.exp (lam * (2 * Real.pi)) := by
    have hstep : (W 0 + K) * Real.exp (lam * (2 * Real.pi)) ≤
        ((n : ℝ) ^ 2 * max c₀ 0 / 2 + K) * Real.exp (lam * (2 * Real.pi)) :=
      mul_le_mul_of_nonneg_right (by linarith) (le_of_lt (Real.exp_pos _))
    linarith
  have hmul_W := mul_le_mul_of_nonneg_left hWt_le (by positivity : (0 : ℝ) ≤ 2 * (n : ℝ) ^ 2)
  exact le_trans hquad_le hmul_W

/-! ### 5. Positive and Sharpness Witnesses -/

/-- Positive witness: for `n = 1` and `φ = 0`, the integral of `cos t` over its positive locus in
`(0, 2π)` equals `2`. -/
theorem integral_posCosSet_witness_one :
    ∫ t in posCosSet 1 0, Real.cos t = 2 := by
  simpa using integral_posCosSet_eq_two (n := 1) (by decide) 0

/-- Sharpness verification: when `n = 0`, the hypothesis `n ≠ 0` in
`PaperLib.ODE.integral_posCosSet_eq_two` is essential, since
`∫_{posCosSet 0 0} cos(0 * t - 0) dt = 2π ≠ 2`. -/
theorem integral_posCosSet_zero_ne_two :
    ∫ t in posCosSet 0 0, Real.cos (((0 : ℤ) : ℝ) * t - 0) ≠ 2 := by
  have hset : posCosSet 0 0 = Ioo (0 : ℝ) (2 * Real.pi) := by
    ext t
    simp only [mem_posCosSet, Int.cast_zero, zero_mul, sub_zero, Real.cos_zero, zero_lt_one,
      and_true]
  rw [hset]
  simp only [Int.cast_zero, zero_mul, sub_zero, Real.cos_zero, setIntegral_const, smul_eq_mul,
    mul_one, Real.volume_real_Ioo_of_le (le_of_lt Real.two_pi_pos), sub_zero]
  linarith [Real.pi_gt_three]

/-- Internal non-vacuity check: `x(t) = cos t` is a nontrivial `2π`-periodic solution of the
resonant oscillator `x'' + x' + x = -sin t` (with `f ≡ 1`, `g ≡ 0`, `n = 1`, `e(t) = -sin t`). -/
private theorem isPeriodicResonantSol_cos_witness :
    IsPeriodicResonantSol (fun _ ↦ 1) (fun _ ↦ 0) 1 (fun t ↦ -Real.sin t) Real.cos := by
  refine ⟨?_, Real.cos_periodic⟩
  rw [isResonantOscillatorSol_iff_exists]
  refine ⟨fun t ↦ -Real.sin t, fun t ↦ Real.hasDerivAt_cos t, fun t ↦ ?_⟩
  convert (Real.hasDerivAt_sin t).neg using 1
  ring

end PaperLib.ODE
