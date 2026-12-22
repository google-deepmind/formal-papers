/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Periodic Floquet Decompositions for Shift-Scaled and Sinusoidal-Dither Linear ODEs

Reusable theory under standard Lean axioms for shift-scaled `C¹` functions and scalar linear
ordinary differential equations with squared-sinusoidal damping `y'(t) + 2a sin²(ωt) y(t) = f(t)`.

## Main definitions

* `PaperLib.PeriodicFloquet.integratingFactor`: the integrating factor
  `exp (a * t - a * sin (2 * ω * t) / (2 * ω))` associated with the operator
  `d/dt + 2 a sin²(ω t)`.

## Main results

* `PaperLib.PeriodicFloquet.eq_const_add_scaled_of_deriv_shift`: if `y` is `C¹` and
  `y'(x + L) = a y'(x)` with `L > 0`, `a > 0`, `a ≠ 1`, then `y(x) = α + X(x)` with
  `X(x + L) = a X(x)`.
* `PaperLib.PeriodicFloquet.eq_const_add_rpow_mul_periodic_of_deriv_shift`: Floquet representation
  `y(x) = α + a^(x/L) P(x)` with `P` `L`-periodic and `C¹`.
* `PaperLib.PeriodicFloquet.exists_periodic_decomp_of_sin_sq_ode_homogeneous`: homogeneous
  decomposition `y(t) = exp (-a t) p₁(t)` with `p₁` `(2π/ω)`-periodic and `C¹`.
* `PaperLib.PeriodicFloquet.exists_periodic_decomp_of_sin_sq_ode`: non-resonant forced
  decomposition `y(t) = exp (-a t) p₁(t) + exp (η t) p₂(t)` for `a + η ≠ 0`.
* `PaperLib.PeriodicFloquet.exists_periodic_decomp_of_sin_sq_ode_zero_init_bounded`: uniform
  quantitative bounds on `p₁` and `p₂` for the zero-initial-value variation-of-parameters solution
  when `ω > 0` and `ε - η > 0`.
* `PaperLib.PeriodicFloquet.not_exists_periodic_decomp_of_sin_sq_ode_resonant`: resonant
  counterexample (`η = -a`) showing that periodic decomposition fails in general.

## References

* G. Floquet, *Sur les équations différentielles linéaires à coefficients périodiques*,
  Ann. Sci. Éc. Norm. Supér. **12** (1883), 47–88.
* E. A. Coddington and N. Levinson, *Theory of Ordinary Differential Equations*,
  McGraw-Hill, New York, 1955.
* G. Teschl, *Ordinary Differential Equations and Dynamical Systems*,
  Graduate Studies in Mathematics **140**, American Mathematical Society, 2012.
* Jan-Henrik Metsch, Jonathan Neuhauser, Jerome Jouffroy, Taous-Meriem Laleg-Kirati, Johann
  Reger, *Accelerating Extremum Seeking Convergence by Richardson Extrapolation Methods*,
  arXiv:2203.11696 (2022) (source licensed under CC BY 4.0).

## Tags

Floquet theory, periodic ODE, integrating factor, sinusoidal dither, variation of parameters
-/

public section

namespace PaperLib.PeriodicFloquet

open scoped intervalIntegral

/-- Integrating factor `exp (a * t - a * sin (2 * ω * t) / (2 * ω))` for the linear
differential operator `d/dt + 2 * a * sin (ω * t) ^ 2`. -/
noncomputable def integratingFactor (a ω t : ℝ) : ℝ :=
  Real.exp (a * t - a * Real.sin (2 * ω * t) / (2 * ω))

/-- Definitional equation for `integratingFactor`. -/
theorem integratingFactor_def (a ω t : ℝ) :
    integratingFactor a ω t = Real.exp (a * t - a * Real.sin (2 * ω * t) / (2 * ω)) := by rfl

/-- Normalization of `integratingFactor` at `t = 0`. -/
@[simp]
theorem integratingFactor_zero (a ω : ℝ) : integratingFactor a ω 0 = 1 := by
  rw [integratingFactor_def, mul_zero, mul_zero, Real.sin_zero, mul_zero, zero_div, sub_zero,
    Real.exp_zero]

private theorem hasDerivAt_ditherExponent (a : ℝ) {ω : ℝ} (hω : ω ≠ 0) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ a * s - a * Real.sin (2 * ω * s) / (2 * ω))
      (2 * a * Real.sin (ω * t) ^ 2) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ a * s) a t := by simpa using (hasDerivAt_id t).const_mul a
  have h2 : HasDerivAt (fun s : ℝ ↦ 2 * ω * s) (2 * ω) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * ω)
  have h5 := h1.sub ((((Real.hasDerivAt_sin (2 * ω * t)).comp t h2).const_mul a).div_const (2 * ω))
  have h2ω : 2 * ω ≠ 0 := mul_ne_zero two_ne_zero hω
  have hcos : Real.cos (2 * ω * t) = 1 - 2 * Real.sin (ω * t) ^ 2 := by
    rw [show 2 * ω * t = 2 * (ω * t) by ring, Real.cos_two_mul']
    linarith [Real.sin_sq_add_cos_sq (ω * t)]
  have htrig : a - a * (Real.cos (2 * ω * t) * (2 * ω)) / (2 * ω) =
      2 * a * Real.sin (ω * t) ^ 2 := by
    rw [mul_div_assoc, mul_div_cancel_right₀ _ h2ω, hcos]
    ring
  rwa [htrig] at h5

private theorem hasDerivAt_integratingFactor (a : ℝ) {ω : ℝ} (hω : ω ≠ 0) (t : ℝ) :
    HasDerivAt (integratingFactor a ω)
      (integratingFactor a ω t * (2 * a * Real.sin (ω * t) ^ 2)) t := by
  rw [show integratingFactor a ω = fun s ↦ Real.exp (a * s - a * Real.sin (2 * ω * s) / (2 * ω))
    from funext (integratingFactor_def a ω)]
  exact (hasDerivAt_ditherExponent a hω t).exp

private theorem hasDerivAt_mul_integratingFactor (a : ℝ) {ω : ℝ} (hω : ω ≠ 0)
    {y : ℝ → ℝ} (hy : Differentiable ℝ y) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ y s * integratingFactor a ω s)
      (integratingFactor a ω t * (deriv y t + 2 * a * Real.sin (ω * t) ^ 2 * y t)) t := by
  have hmul := (hy t).hasDerivAt.mul (hasDerivAt_integratingFactor a hω t)
  convert hmul using 1
  ring

private theorem sin_two_mul_periodic (ω : ℝ) (hω : ω ≠ 0) (t : ℝ) :
    Real.sin (2 * ω * (t + 2 * Real.pi / ω)) = Real.sin (2 * ω * t) := by
  have heq : 2 * ω * (t + 2 * Real.pi / ω) = 2 * ω * t + 2 * (2 * Real.pi) := by
    field_simp
  rw [heq, show 2 * (2 * Real.pi) = ((2 : ℕ) : ℝ) * (2 * Real.pi) by norm_num,
    Real.sin_periodic.nat_mul 2]

/-- If `y` is `C¹` on `ℝ` and satisfies `deriv y (x + L) = a * deriv y x` for all `x` with
`L > 0`, `a > 0`, and `a ≠ 1`, then `y(x) = α + X(x)` for a constant `α` and a `C¹` function `X`
satisfying `X (x + L) = a * X x`. -/
theorem eq_const_add_scaled_of_deriv_shift {L a : ℝ} (_hL : 0 < L) (_ha : 0 < a) (ha1 : a ≠ 1)
    {y : ℝ → ℝ} (hy : ContDiff ℝ 1 y) (hderiv : ∀ x : ℝ, deriv y (x + L) = a * deriv y x) :
    ∃ α : ℝ, ∃ X : ℝ → ℝ, ContDiff ℝ 1 X ∧ (∀ x : ℝ, X (x + L) = a * X x) ∧
      ∀ x : ℝ, y x = α + X x := by
  have hyd : Differentiable ℝ y := hy.differentiable one_ne_zero
  let g : ℝ → ℝ := fun x ↦ y (x + L) - a * y x
  have hg_deriv : ∀ x : ℝ, HasDerivAt g 0 x := fun x ↦ by
    have hshift : HasDerivAt (fun s : ℝ ↦ y (s + L)) (deriv y (x + L)) x := by
      have h1 : HasDerivAt (fun s : ℝ ↦ s + L) 1 x := (hasDerivAt_id x).add_const L
      convert ((hyd (x + L)).hasDerivAt.comp x h1) using 1
      · ext s; simp [add_comm]
      · ring
    have hmul : HasDerivAt (fun s : ℝ ↦ a * y s) (a * deriv y x) x :=
      (hyd x).hasDerivAt.const_mul a
    have hsub := hshift.sub hmul
    rwa [hderiv x, sub_self] at hsub
  have hg_const : ∀ x : ℝ, g x = g 0 := fun x ↦
    is_const_of_deriv_eq_zero (fun s ↦ (hg_deriv s).differentiableAt)
      (fun s ↦ (hg_deriv s).deriv) x 0
  have h1a : 1 - a ≠ 0 := sub_ne_zero.mpr ha1.symm
  let α : ℝ := g 0 / (1 - a)
  let X : ℝ → ℝ := fun x ↦ y x - α
  refine ⟨α, X, hy.sub contDiff_const, ?_, fun x ↦ ?_⟩
  · intro x
    have hxg : y (x + L) - a * y x = g 0 := hg_const x
    have hα : (1 - a) * α = g 0 := mul_div_cancel₀ (g 0) h1a
    dsimp only [X]
    linarith
  · dsimp only [X]
    ring

/-- Floquet-type decomposition for shift-scaled derivatives: if `y` is `C¹` on `ℝ` and
`deriv y (x + L) = a * deriv y x` with `L > 0`, `a > 0`, and `a ≠ 1`, then
`y x = α + a ^ (x / L) * P x` for some constant `α` and `L`-periodic `C¹` function `P`. -/
theorem eq_const_add_rpow_mul_periodic_of_deriv_shift {L a : ℝ} (hL : 0 < L) (ha : 0 < a)
    (ha1 : a ≠ 1) {y : ℝ → ℝ} (hy : ContDiff ℝ 1 y)
    (hderiv : ∀ x : ℝ, deriv y (x + L) = a * deriv y x) :
    ∃ α : ℝ, ∃ P : ℝ → ℝ, Function.Periodic P L ∧ ContDiff ℝ 1 P ∧
      ∀ x : ℝ, y x = α + a ^ (x / L) * P x := by
  obtain ⟨α, X, hXc1, hXscale, hXy⟩ :=
    eq_const_add_scaled_of_deriv_shift hL ha ha1 hy hderiv
  let P : ℝ → ℝ := fun x ↦ a ^ (-x / L) * X x
  refine ⟨α, P, ?_, ?_, ?_⟩
  · intro x
    dsimp only [P]
    have hexp : -(x + L) / L = -x / L + -1 := by
      have hL0 : L ≠ 0 := hL.ne'
      field_simp
      ring
    rw [hexp, Real.rpow_add ha, Real.rpow_neg_one, hXscale x]
    have ha0 : a ≠ 0 := ha.ne'
    calc
      a ^ (-x / L) * a⁻¹ * (a * X x) = a ^ (-x / L) * (a⁻¹ * a) * X x := by ring
      _ = a ^ (-x / L) * X x := by rw [inv_mul_cancel₀ ha0, mul_one]
  · have hrpow_eq : (fun x : ℝ ↦ a ^ (-x / L)) = fun x : ℝ ↦ Real.exp (Real.log a * (-x / L)) :=
      funext fun x ↦ Real.rpow_def_of_pos ha (-x / L)
    have hrpow_c1 : ContDiff ℝ 1 (fun x : ℝ ↦ a ^ (-x / L)) := by
      rw [hrpow_eq]
      exact (contDiff_const.mul (contDiff_id.neg.div_const L)).exp
    exact hrpow_c1.mul hXc1
  · intro x
    dsimp only [P]
    have hmul : a ^ (x / L) * (a ^ (-x / L) * X x) = X x := by
      rw [← mul_assoc, ← Real.rpow_add ha]
      have hzero : x / L + -x / L = 0 := by ring
      rw [hzero, Real.rpow_zero, one_mul]
    rw [hmul, hXy x]

/-- Homogeneous sinusoidal-dither Floquet decomposition: any differentiable solution `y` to
`deriv y t + 2 * a * sin (ω * t) ^ 2 * y t = 0` (`ω ≠ 0`) factors as `y t = exp (-a * t) * p₁ t`
for a `(2 * π / ω)`-periodic `C¹` function `p₁`. -/
theorem exists_periodic_decomp_of_sin_sq_ode_homogeneous {ω a : ℝ} (hω : ω ≠ 0) {y : ℝ → ℝ}
    (hy : Differentiable ℝ y)
    (hode : ∀ t : ℝ, deriv y t + 2 * a * Real.sin (ω * t) ^ 2 * y t = 0) :
    ∃ p₁ : ℝ → ℝ, Function.Periodic p₁ (2 * Real.pi / ω) ∧ ContDiff ℝ 1 p₁ ∧
      ∀ t : ℝ, y t = Real.exp (-a * t) * p₁ t := by
  let z : ℝ → ℝ := fun t ↦ y t * integratingFactor a ω t
  have hz_deriv : ∀ t : ℝ, HasDerivAt z 0 t := fun t ↦ by
    have h := hasDerivAt_mul_integratingFactor a hω hy t
    rwa [hode t, mul_zero] at h
  have hz_const : ∀ t : ℝ, z t = z 0 := fun t ↦
    is_const_of_deriv_eq_zero (fun s ↦ (hz_deriv s).differentiableAt)
      (fun s ↦ (hz_deriv s).deriv) t 0
  let p₁ : ℝ → ℝ := fun t ↦ z 0 * Real.exp (a * Real.sin (2 * ω * t) / (2 * ω))
  refine ⟨p₁, ?_, ?_, ?_⟩
  · intro t
    dsimp only [p₁]
    rw [sin_two_mul_periodic ω hω t]
  · dsimp only [p₁]
    fun_prop
  · intro t
    have hzt := hz_const t
    dsimp only [z] at hzt
    have hfac : integratingFactor a ω t * Real.exp (-a * t + a * Real.sin (2 * ω * t) / (2 * ω)) =
        1 := by
      rw [integratingFactor_def, ← Real.exp_add]
      have hzero :
          a * t - a * Real.sin (2 * ω * t) / (2 * ω) +
            (-a * t + a * Real.sin (2 * ω * t) / (2 * ω)) = 0 := by ring
      rw [hzero, Real.exp_zero]
    calc
      y t = (y t * integratingFactor a ω t) *
          Real.exp (-a * t + a * Real.sin (2 * ω * t) / (2 * ω)) := by
            rw [mul_assoc, hfac, mul_one]
      _ = z 0 * (Real.exp (-a * t) * Real.exp (a * Real.sin (2 * ω * t) / (2 * ω))) := by
            rw [hzt, Real.exp_add]
      _ = Real.exp (-a * t) * p₁ t := by dsimp only [p₁]; ring

private theorem shift_integral_exp_mul_periodic {μ T : ℝ} {Q : ℝ → ℝ}
    (hQ : Continuous Q) (hQ_per : Function.Periodic Q T) (t : ℝ) :
    (∫ s in (0 : ℝ)..(t + T), Real.exp (μ * s) * Q s) =
      (∫ s in (0 : ℝ)..T, Real.exp (μ * s) * Q s) +
        Real.exp (μ * T) * ∫ s in (0 : ℝ)..t, Real.exp (μ * s) * Q s := by
  let f : ℝ → ℝ := fun s ↦ Real.exp (μ * s) * Q s
  have hf : Continuous f := by dsimp only [f]; fun_prop
  have hsplit : (∫ s in (0 : ℝ)..(t + T), f s) =
      (∫ s in (0 : ℝ)..T, f s) + ∫ s in T..(t + T), f s :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable 0 T) (hf.intervalIntegrable T (t + T))).symm
  have hshift : (∫ s in T..(t + T), f s) = ∫ u in (0 : ℝ)..t, f (u + T) := by
    have h := intervalIntegral.integral_comp_add_right f T (a := 0) (b := t)
    simp [add_comm]
  have hper_f : ∀ u : ℝ, f (u + T) = Real.exp (μ * T) * f u := fun u ↦ by
    dsimp only [f]
    rw [hQ_per u, mul_add, Real.exp_add]
    ring
  rw [hsplit, hshift]
  congr 1
  calc
    (∫ u in (0 : ℝ)..t, f (u + T)) = ∫ u in (0 : ℝ)..t, Real.exp (μ * T) * f u := by
        simp_rw [hper_f]
    _ = Real.exp (μ * T) * ∫ u in (0 : ℝ)..t, f u :=
        intervalIntegral.integral_const_mul _ _

/-- Non-resonant sinusoidal-dither Floquet decomposition: for `ω > 0`, `a + η ≠ 0`, continuous
`(2 * π / ω)`-periodic `q`, and `C¹` function `y` solving
`deriv y t + 2 * a * sin (ω * t) ^ 2 * y t = exp (η * t) * q t`, there exist `(2 * π / ω)`-periodic
`C¹` functions `p₁, p₂` such that `y t = exp (-a * t) * p₁ t + exp (η * t) * p₂ t` and
`q = 0 → p₂ = 0`. -/
theorem exists_periodic_decomp_of_sin_sq_ode {η ω a : ℝ} (hω : 0 < ω) (haη : a + η ≠ 0)
    {q y : ℝ → ℝ} (hq : Continuous q) (hq_per : Function.Periodic q (2 * Real.pi / ω))
    (hy : ContDiff ℝ 1 y)
    (hode : ∀ t : ℝ, deriv y t + 2 * a * Real.sin (ω * t) ^ 2 * y t = Real.exp (η * t) * q t) :
    ∃ p₁ p₂ : ℝ → ℝ,
      Function.Periodic p₁ (2 * Real.pi / ω) ∧
      Function.Periodic p₂ (2 * Real.pi / ω) ∧
      ContDiff ℝ 1 p₁ ∧ ContDiff ℝ 1 p₂ ∧
      (∀ t : ℝ, y t = Real.exp (-a * t) * p₁ t + Real.exp (η * t) * p₂ t) ∧
      (q = 0 → p₂ = 0) := by
  let T : ℝ := 2 * Real.pi / ω
  have hT_pos : 0 < T := div_pos (by positivity) hω
  let Q : ℝ → ℝ := fun s ↦ Real.exp (-a * Real.sin (2 * ω * s) / (2 * ω)) * q s
  have hQ_cont : Continuous Q := by dsimp only [Q]; fun_prop
  have hQ_per : Function.Periodic Q T := fun s ↦ by
    dsimp only [Q]
    rw [sin_two_mul_periodic ω hω.ne' s, hq_per s]
  let f : ℝ → ℝ := fun s ↦ Real.exp ((a + η) * s) * Q s
  have hf_cont : Continuous f := by dsimp only [f]; fun_prop
  let Z : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, f s
  have hZ_hasDeriv : ∀ t : ℝ, HasDerivAt Z (f t) t := fun t ↦
    intervalIntegral.integral_hasDerivAt_right (hf_cont.intervalIntegrable 0 t)
      (hf_cont.stronglyMeasurableAtFilter _ _) hf_cont.continuousAt
  have hZ_c1 : ContDiff ℝ 1 Z := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun t ↦ (hZ_hasDeriv t).differentiableAt, ?_⟩
    rwa [show deriv Z = f from funext fun t ↦ (hZ_hasDeriv t).deriv]
  let z : ℝ → ℝ := fun t ↦ y t * integratingFactor a ω t
  have hyd : Differentiable ℝ y := hy.differentiable one_ne_zero
  have hdiff_deriv : ∀ t : ℝ, HasDerivAt (fun s ↦ z s - Z s) 0 t := fun t ↦ by
    have hz_d := hasDerivAt_mul_integratingFactor a hω.ne' hyd t
    have hfac_eq : integratingFactor a ω t * (Real.exp (η * t) * q t) = f t := by
      rw [integratingFactor_def]
      dsimp only [f, Q]
      calc
        Real.exp (a * t - a * Real.sin (2 * ω * t) / (2 * ω)) * (Real.exp (η * t) * q t)
            = (Real.exp (a * t - a * Real.sin (2 * ω * t) / (2 * ω)) * Real.exp (η * t)) *
                q t := by ring
        _ = (Real.exp ((a + η) * t) * Real.exp (-a * Real.sin (2 * ω * t) / (2 * ω))) * q t := by
              rw [← Real.exp_add, ← Real.exp_add]
              congr 2
              ring
        _ = Real.exp ((a + η) * t) * (Real.exp (-a * Real.sin (2 * ω * t) / (2 * ω)) * q t) := by
              ring
    rw [hode t, hfac_eq] at hz_d
    convert hz_d.sub (hZ_hasDeriv t) using 1
    simp
  have hz_eq : ∀ t : ℝ, z t = z 0 + Z t := fun t ↦ by
    have hconst := is_const_of_deriv_eq_zero
      (fun s ↦ (hdiff_deriv s).differentiableAt) (fun s ↦ (hdiff_deriv s).deriv) t 0
    have hZ0 : Z 0 = 0 := intervalIntegral.integral_same
    linarith
  let C : ℝ := ∫ s in (0 : ℝ)..T, f s
  have hmuT : (a + η) * T ≠ 0 := mul_ne_zero haη hT_pos.ne'
  have h1_sub_ne : 1 - Real.exp ((a + η) * T) ≠ 0 := by
    rcases lt_or_gt_of_ne hmuT with h | h
    · have : Real.exp ((a + η) * T) < 1 := Real.exp_lt_one_iff.mpr h; linarith
    · have : 1 < Real.exp ((a + η) * T) := Real.one_lt_exp_iff.mpr h; linarith
  let α : ℝ := C / (1 - Real.exp ((a + η) * T))
  let ρ : ℝ → ℝ := fun t ↦ Real.exp (-(a + η) * t) * (Z t - α)
  have hZ_shift : ∀ t : ℝ, Z (t + T) - α = Real.exp ((a + η) * T) * (Z t - α) := fun t ↦ by
    have hs : Z (t + T) = C + Real.exp ((a + η) * T) * Z t :=
      shift_integral_exp_mul_periodic hQ_cont hQ_per t
    rw [hs]
    dsimp only [α]
    field_simp [h1_sub_ne]
    ring
  have hρ_per : Function.Periodic ρ T := fun t ↦ by
    dsimp only [ρ]
    rw [hZ_shift t, mul_add, Real.exp_add]
    have heq : Real.exp (-(a + η) * t) * Real.exp (-(a + η) * T) *
        (Real.exp ((a + η) * T) * (Z t - α)) =
        Real.exp (-(a + η) * t) * (Z t - α) := by
      have hinv : Real.exp (-(a + η) * T) * Real.exp ((a + η) * T) = 1 := by
        rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]
      calc
        Real.exp (-(a + η) * t) * Real.exp (-(a + η) * T) *
            (Real.exp ((a + η) * T) * (Z t - α))
            = Real.exp (-(a + η) * t) * (Real.exp (-(a + η) * T) * Real.exp ((a + η) * T)) *
                (Z t - α) := by ring
        _ = Real.exp (-(a + η) * t) * (Z t - α) := by rw [hinv, mul_one]
    exact heq
  have hρ_c1 : ContDiff ℝ 1 ρ := by
    dsimp only [ρ]
    exact (ContDiff.exp (contDiff_const.mul contDiff_id)).mul (hZ_c1.sub contDiff_const)
  let p₁ : ℝ → ℝ := fun t ↦ (z 0 + α) * Real.exp (a * Real.sin (2 * ω * t) / (2 * ω))
  let p₂ : ℝ → ℝ := fun t ↦ ρ t * Real.exp (a * Real.sin (2 * ω * t) / (2 * ω))
  refine ⟨p₁, p₂, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t
    dsimp only [p₁]
    rw [sin_two_mul_periodic ω hω.ne' t]
  · intro t
    dsimp only [p₂]
    rw [hρ_per t, sin_two_mul_periodic ω hω.ne' t]
  · dsimp only [p₁]
    fun_prop
  · dsimp only [p₂]
    exact hρ_c1.mul (by fun_prop)
  · intro t
    have hfac_inv : integratingFactor a ω t *
        Real.exp (-a * t + a * Real.sin (2 * ω * t) / (2 * ω)) = 1 := by
      rw [integratingFactor_def, ← Real.exp_add]
      have hzero :
          a * t - a * Real.sin (2 * ω * t) / (2 * ω) +
            (-a * t + a * Real.sin (2 * ω * t) / (2 * ω)) = 0 := by ring
      rw [hzero, Real.exp_zero]
    have hZ_decomp : Z t - α = Real.exp ((a + η) * t) * ρ t := by
      dsimp only [ρ]
      rw [← mul_assoc, ← Real.exp_add]
      have hzero : (a + η) * t + -(a + η) * t = 0 := by ring
      rw [hzero, Real.exp_zero, one_mul]
    have hzt := hz_eq t
    have hy_eq : y t = (z 0 + Z t) * Real.exp (-a * t + a * Real.sin (2 * ω * t) / (2 * ω)) := by
      calc
        y t = (y t * integratingFactor a ω t) *
            Real.exp (-a * t + a * Real.sin (2 * ω * t) / (2 * ω)) := by
              rw [mul_assoc, hfac_inv, mul_one]
        _ = (z 0 + Z t) * Real.exp (-a * t + a * Real.sin (2 * ω * t) / (2 * ω)) := by
              change z t * _ = _; rw [hzt]
    rw [hy_eq]
    have hexp_split :
        Real.exp (-a * t + a * Real.sin (2 * ω * t) / (2 * ω)) =
          Real.exp (-a * t) * Real.exp (a * Real.sin (2 * ω * t) / (2 * ω)) := Real.exp_add _ _
    have hexp_eta : Real.exp (-a * t) * Real.exp ((a + η) * t) = Real.exp (η * t) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc
      (z 0 + Z t) * Real.exp (-a * t + a * Real.sin (2 * ω * t) / (2 * ω))
          = ((z 0 + α) + (Z t - α)) *
              (Real.exp (-a * t) * Real.exp (a * Real.sin (2 * ω * t) / (2 * ω))) := by
                rw [hexp_split]; ring
      _ = Real.exp (-a * t) * ((z 0 + α) * Real.exp (a * Real.sin (2 * ω * t) / (2 * ω))) +
            (Real.exp (-a * t) * Real.exp ((a + η) * t)) *
              (ρ t * Real.exp (a * Real.sin (2 * ω * t) / (2 * ω))) := by
                rw [hZ_decomp]; ring
      _ = Real.exp (-a * t) * p₁ t + Real.exp (η * t) * p₂ t := by
            rw [hexp_eta]
  · intro hq0
    have hQ0 : Q = 0 := by ext s; simp [Q, hq0]
    have hf0 : f = 0 := by ext s; simp [f, hQ0]
    have hZ0 : ∀ s : ℝ, Z s = 0 := fun s ↦ by simp [Z, hf0]
    have hC0 : C = 0 := by simp [C, hf0]
    have hα0 : α = 0 := by simp [α, hC0]
    ext t
    simp [p₂, ρ, hZ0 t, hα0]

private theorem abs_sin_div_le {ε ω : ℝ} (hω : 0 < ω) (s : ℝ) :
    |ε * Real.sin (2 * ω * s) / (2 * ω)| ≤ |ε| / (2 * ω) := by
  have h2ω : (0 : ℝ) < 2 * ω := by positivity
  rw [abs_div, abs_of_pos h2ω, abs_mul]
  refine div_le_div_of_nonneg_right ?_ h2ω.le
  calc
    |ε| * |Real.sin (2 * ω * s)| ≤ |ε| * 1 :=
      mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg ε)
    _ = |ε| := mul_one _

private theorem integral_exp_neg_mul {μ a b : ℝ} (hμ : μ ≠ 0) :
    (∫ s in a..b, Real.exp (-μ * s)) = (Real.exp (-μ * a) - Real.exp (-μ * b)) / μ := by
  have hderiv : ∀ s ∈ Set.uIcc a b,
      HasDerivAt (fun x : ℝ ↦ -Real.exp (-μ * x) / μ) (Real.exp (-μ * s)) s := fun s _ ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ -μ * x) (-μ) s := by
      simpa using (hasDerivAt_id s).const_mul (-μ)
    convert (h1.exp.neg.div_const μ) using 1
    field_simp
  have hint : IntervalIntegrable (fun s : ℝ ↦ Real.exp (-μ * s)) MeasureTheory.volume a b :=
    (by fun_prop : Continuous fun s : ℝ ↦ Real.exp (-μ * s)).intervalIntegrable a b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  ring

/-- Quantitative periodic-drift decomposition for the zero-initial-value variation-of-parameters
integral when `ω > 0` and `ε - η > 0`, giving uniform bounds
`|p₁ t|, |p₂ t| ≤ exp (|ε| / ω) / (ε - η) * M`. -/
theorem exists_periodic_decomp_of_sin_sq_ode_zero_init_bounded {ε η ω M : ℝ} (hω : 0 < ω)
    (hμ : 0 < ε - η) (hM : 0 ≤ M) {q : ℝ → ℝ} (hq : Continuous q)
    (hq_per : Function.Periodic q (2 * Real.pi / ω)) (hq_bound : ∀ t : ℝ, |q t| ≤ M) :
    ∃ p₁ p₂ : ℝ → ℝ,
      Function.Periodic p₁ (2 * Real.pi / ω) ∧
      Function.Periodic p₂ (2 * Real.pi / ω) ∧
      ContDiff ℝ 1 p₁ ∧ ContDiff ℝ 1 p₂ ∧
      (∀ t : ℝ,
        (integratingFactor (-ε) ω t)⁻¹ *
          ∫ s in (0 : ℝ)..t, integratingFactor (-ε) ω s * (Real.exp (η * s) * q s) =
          Real.exp (ε * t) * p₁ t + Real.exp (η * t) * p₂ t) ∧
      (∀ t : ℝ, |p₁ t| ≤ Real.exp (|ε| / ω) / (ε - η) * M) ∧
      (∀ t : ℝ, |p₂ t| ≤ Real.exp (|ε| / ω) / (ε - η) * M) := by
  let μ : ℝ := ε - η
  let T : ℝ := 2 * Real.pi / ω
  have hT_pos : 0 < T := div_pos (by positivity) hω
  let φ : ℝ → ℝ := fun s ↦ ε * Real.sin (2 * ω * s) / (2 * ω)
  let Q : ℝ → ℝ := fun s ↦ Real.exp (φ s) * q s
  have hQ_cont : Continuous Q := by dsimp only [Q, φ]; fun_prop
  have hQ_per : Function.Periodic Q T := fun s ↦ by
    dsimp only [Q, φ]
    rw [sin_two_mul_periodic ω hω.ne' s, hq_per s]
  let f : ℝ → ℝ := fun s ↦ Real.exp (-μ * s) * Q s
  have hf_cont : Continuous f := by dsimp only [f]; fun_prop
  let Y : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, f s
  have hY_hasDeriv : ∀ t : ℝ, HasDerivAt Y (f t) t := fun t ↦
    intervalIntegral.integral_hasDerivAt_right (hf_cont.intervalIntegrable 0 t)
      (hf_cont.stronglyMeasurableAtFilter _ _) hf_cont.continuousAt
  have hY_c1 : ContDiff ℝ 1 Y := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun t ↦ (hY_hasDeriv t).differentiableAt, ?_⟩
    rwa [show deriv Y = f from funext fun t ↦ (hY_hasDeriv t).deriv]
  let C : ℝ := ∫ s in (0 : ℝ)..T, f s
  have hμT_pos : 0 < μ * T := mul_pos hμ hT_pos
  have hexp_lt : Real.exp (-μ * T) < 1 := by
    rw [Real.exp_lt_one_iff]
    linarith
  have hdenom_pos : 0 < 1 - Real.exp (-μ * T) := sub_pos.mpr hexp_lt
  let α : ℝ := C / (1 - Real.exp (-μ * T))
  let ρ : ℝ → ℝ := fun t ↦ Real.exp (μ * t) * (Y t - α)
  have hY_shift : ∀ t : ℝ, Y (t + T) - α = Real.exp (-μ * T) * (Y t - α) := fun t ↦ by
    have hs := shift_integral_exp_mul_periodic hQ_cont hQ_per t (μ := -μ)
    have hα : (1 - Real.exp (-μ * T)) * α = C := mul_div_cancel₀ C hdenom_pos.ne'
    change Y (t + T) = C + Real.exp (-μ * T) * Y t at hs
    linarith
  have hρ_per : Function.Periodic ρ T := fun t ↦ by
    dsimp only [ρ]
    rw [hY_shift t, mul_add, Real.exp_add]
    have hinv : Real.exp (μ * T) * Real.exp (-μ * T) = 1 := by
      rw [← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero]
    calc
      Real.exp (μ * t) * Real.exp (μ * T) * (Real.exp (-μ * T) * (Y t - α))
          = Real.exp (μ * t) * (Real.exp (μ * T) * Real.exp (-μ * T)) * (Y t - α) := by ring
      _ = Real.exp (μ * t) * (Y t - α) := by rw [hinv, mul_one]
  have hρ_c1 : ContDiff ℝ 1 ρ := by
    dsimp only [ρ]
    exact (ContDiff.exp (contDiff_const.mul contDiff_id)).mul (hY_c1.sub contDiff_const)
  let p₁ : ℝ → ℝ := fun t ↦ α * Real.exp (-φ t)
  let p₂ : ℝ → ℝ := fun t ↦ ρ t * Real.exp (-φ t)
  let K : ℝ := M * Real.exp (|ε| / (2 * ω))
  have hφ_bound : ∀ s : ℝ, |φ s| ≤ |ε| / (2 * ω) := fun s ↦ abs_sin_div_le hω s
  have hexp_φ_le : ∀ s : ℝ, Real.exp (φ s) ≤ Real.exp (|ε| / (2 * ω)) := fun s ↦
    Real.exp_le_exp.mpr (le_trans (le_abs_self _) (hφ_bound s))
  have hexp_neg_φ_le : ∀ s : ℝ, Real.exp (-φ s) ≤ Real.exp (|ε| / (2 * ω)) := fun s ↦
    Real.exp_le_exp.mpr (le_trans (neg_le_abs _) (hφ_bound s))
  have hf_bound : ∀ s : ℝ, |f s| ≤ K * Real.exp (-μ * s) := fun s ↦ by
    dsimp only [f, Q, K]
    rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
    have h1 : Real.exp (φ s) * |q s| ≤ Real.exp (|ε| / (2 * ω)) * M :=
      mul_le_mul (hexp_φ_le s) (hq_bound s) (abs_nonneg _) (Real.exp_pos _).le
    calc
      Real.exp (-μ * s) * (Real.exp (φ s) * |q s|)
          ≤ Real.exp (-μ * s) * (Real.exp (|ε| / (2 * ω)) * M) :=
            mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ = M * Real.exp (|ε| / (2 * ω)) * Real.exp (-μ * s) := by ring
  have hint_abs_f : ∀ a b : ℝ, a ≤ b →
      |∫ s in a..b, f s| ≤ K * (Real.exp (-μ * a) - Real.exp (-μ * b)) / μ := fun a b hab ↦ by
    have h1 := intervalIntegral.abs_integral_le_integral_abs
      (μ := MeasureTheory.volume) (f := f) hab
    have h2 : (∫ s in a..b, |f s|) ≤ ∫ s in a..b, K * Real.exp (-μ * s) :=
      intervalIntegral.integral_mono_on hab (hf_cont.abs.intervalIntegrable a b)
        ((by fun_prop : Continuous fun s : ℝ ↦ K * Real.exp (-μ * s)).intervalIntegrable a b)
        fun s _ ↦ hf_bound s
    have h3 : (∫ s in a..b, K * Real.exp (-μ * s)) =
        K * (Real.exp (-μ * a) - Real.exp (-μ * b)) / μ := by
      rw [intervalIntegral.integral_const_mul, integral_exp_neg_mul hμ.ne']
      ring
    linarith
  have hC_bound : |C| ≤ K * (1 - Real.exp (-μ * T)) / μ := by
    have h := hint_abs_f 0 T hT_pos.le
    simpa [C, mul_zero, Real.exp_zero] using h
  have hα_bound : |α| ≤ K / μ := by
    dsimp only [α]
    rw [abs_div, abs_of_pos hdenom_pos, div_le_iff₀ hdenom_pos]
    calc
      |C| ≤ K * (1 - Real.exp (-μ * T)) / μ := hC_bound
      _ = K / μ * (1 - Real.exp (-μ * T)) := by ring
  have hρ_Icc : ∀ t ∈ Set.Icc (0 : ℝ) T, |ρ t| ≤ K / μ := fun t ht ↦ by
    have hsplit : C = (∫ s in (0 : ℝ)..t, f s) + ∫ s in t..T, f s :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hf_cont.intervalIntegrable 0 t) (hf_cont.intervalIntegrable t T)).symm
    have hsub : Y t - α =
        -(Real.exp (-μ * T) * (∫ s in (0 : ℝ)..t, f s) + ∫ s in t..T, f s) /
          (1 - Real.exp (-μ * T)) := by
      have hden_ne : 1 - Real.exp (-(μ * T)) ≠ 0 := by
        simpa [neg_mul] using hdenom_pos.ne'
      dsimp only [Y, α]
      rw [hsplit]
      simp only [neg_mul]
      field_simp [hden_ne]
      ring
    have hnum_bound :
        |Real.exp (-μ * T) * (∫ s in (0 : ℝ)..t, f s) + ∫ s in t..T, f s| ≤
          (K / μ) * Real.exp (-μ * t) * (1 - Real.exp (-μ * T)) := by
      have htri := abs_add_le (Real.exp (-μ * T) * ∫ s in (0 : ℝ)..t, f s) (∫ s in t..T, f s)
      have hb1 : |∫ s in (0 : ℝ)..t, f s| ≤ K * (1 - Real.exp (-μ * t)) / μ := by
        simpa [mul_zero, Real.exp_zero] using hint_abs_f 0 t ht.1
      have hb2 : |∫ s in t..T, f s| ≤ K * (Real.exp (-μ * t) - Real.exp (-μ * T)) / μ :=
        hint_abs_f t T ht.2
      have hmul1 : |Real.exp (-μ * T) * ∫ s in (0 : ℝ)..t, f s| ≤
          Real.exp (-μ * T) * (K * (1 - Real.exp (-μ * t)) / μ) := by
        rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul_of_nonneg_left hb1 (Real.exp_pos _).le
      have hid :
          Real.exp (-μ * T) * (K * (1 - Real.exp (-μ * t)) / μ) +
            K * (Real.exp (-μ * t) - Real.exp (-μ * T)) / μ =
            (K / μ) * Real.exp (-μ * t) * (1 - Real.exp (-μ * T)) := by ring
      linarith
    have hYα_bound : |Y t - α| ≤ (K / μ) * Real.exp (-μ * t) := by
      rw [hsub, abs_div, abs_neg, abs_of_pos hdenom_pos, div_le_iff₀ hdenom_pos]
      exact hnum_bound
    dsimp only [ρ]
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    calc
      Real.exp (μ * t) * |Y t - α| ≤ Real.exp (μ * t) * ((K / μ) * Real.exp (-μ * t)) :=
        mul_le_mul_of_nonneg_left hYα_bound (Real.exp_pos _).le
      _ = (K / μ) * (Real.exp (μ * t) * Real.exp (-μ * t)) := by ring
      _ = K / μ := by
        rw [← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, mul_one]
  have hρ_bound : ∀ t : ℝ, |ρ t| ≤ K / μ := fun t ↦ by
    let k : ℤ := Int.floor (t / T)
    let t₀ : ℝ := t - (k : ℝ) * T
    have ht₀_ge : 0 ≤ t₀ := by
      have hk := Int.floor_le (t / T)
      dsimp only [t₀]
      have := mul_le_mul_of_nonneg_right hk hT_pos.le
      rw [div_mul_cancel₀ t hT_pos.ne'] at this
      linarith
    have ht₀_lt : t₀ < T := by
      have hk := Int.lt_floor_add_one (t / T)
      dsimp only [t₀]
      have := mul_lt_mul_of_pos_right hk hT_pos
      rw [div_mul_cancel₀ t hT_pos.ne'] at this
      linarith
    have hper_eq : ρ t = ρ t₀ := by
      have h1 : t = t₀ + (k : ℤ) • T := by
        dsimp only [t₀, zsmul_eq_mul]
        ring
      conv_lhs => rw [h1]
      exact (hρ_per.zsmul k) t₀
    rw [hper_eq]
    exact hρ_Icc t₀ ⟨ht₀_ge, ht₀_lt.le⟩
  have hK_prod : (K / μ) * Real.exp (|ε| / (2 * ω)) = Real.exp (|ε| / ω) / (ε - η) * M := by
    have hexp_sum : Real.exp (|ε| / (2 * ω)) * Real.exp (|ε| / (2 * ω)) = Real.exp (|ε| / ω) := by
      rw [← Real.exp_add]
      congr 1
      have hω0 : ω ≠ 0 := hω.ne'
      field_simp
      ring
    dsimp only [K, μ]
    calc
      M * Real.exp (|ε| / (2 * ω)) / (ε - η) * Real.exp (|ε| / (2 * ω))
          = (Real.exp (|ε| / (2 * ω)) * Real.exp (|ε| / (2 * ω))) / (ε - η) * M := by ring
      _ = Real.exp (|ε| / ω) / (ε - η) * M := by rw [hexp_sum]
  refine ⟨p₁, p₂, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t
    dsimp only [p₁, φ]
    rw [sin_two_mul_periodic ω hω.ne' t]
  · intro t
    dsimp only [p₂, φ]
    rw [hρ_per t, sin_two_mul_periodic ω hω.ne' t]
  · dsimp only [p₁, φ]
    fun_prop
  · dsimp only [p₂, φ]
    exact hρ_c1.mul (by fun_prop)
  · intro t
    have hint_eq :
        (∫ s in (0 : ℝ)..t, integratingFactor (-ε) ω s * (Real.exp (η * s) * q s)) = Y t := by
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      rw [integratingFactor_def]
      dsimp only [f, Q, φ, μ]
      have hexp1 : Real.exp (-ε * s - -ε * Real.sin (2 * ω * s) / (2 * ω)) * Real.exp (η * s) =
          Real.exp (-(ε - η) * s) * Real.exp (ε * Real.sin (2 * ω * s) / (2 * ω)) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
      calc
        Real.exp (-ε * s - -ε * Real.sin (2 * ω * s) / (2 * ω)) * (Real.exp (η * s) * q s)
            = (Real.exp (-ε * s - -ε * Real.sin (2 * ω * s) / (2 * ω)) * Real.exp (η * s)) *
                q s := by ring
        _ = (Real.exp (-(ε - η) * s) * Real.exp (ε * Real.sin (2 * ω * s) / (2 * ω))) * q s := by
              rw [hexp1]
        _ = Real.exp (-(ε - η) * s) * (Real.exp (ε * Real.sin (2 * ω * s) / (2 * ω)) * q s) := by
              ring
    have hfac_inv : (integratingFactor (-ε) ω t)⁻¹ = Real.exp (ε * t) * Real.exp (-φ t) := by
      rw [integratingFactor_def, ← Real.exp_neg, ← Real.exp_add]
      congr 1
      dsimp only [φ]
      ring
    have hY_eq : Y t = α + Real.exp (-μ * t) * ρ t := by
      dsimp only [ρ]
      rw [← mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, one_mul]
      ring
    have hexp_eta : Real.exp (ε * t) * Real.exp (-μ * t) = Real.exp (η * t) := by
      rw [← Real.exp_add]
      congr 1
      dsimp only [μ]
      ring
    rw [hint_eq, hfac_inv, hY_eq]
    calc
      Real.exp (ε * t) * Real.exp (-φ t) * (α + Real.exp (-μ * t) * ρ t)
          = Real.exp (ε * t) * (α * Real.exp (-φ t)) +
              (Real.exp (ε * t) * Real.exp (-μ * t)) * (ρ t * Real.exp (-φ t)) := by ring
      _ = Real.exp (ε * t) * p₁ t + Real.exp (η * t) * p₂ t := by rw [hexp_eta]
  · intro t
    dsimp only [p₁]
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    calc
      |α| * Real.exp (-φ t) ≤ (K / μ) * Real.exp (|ε| / (2 * ω)) :=
        mul_le_mul hα_bound (hexp_neg_φ_le t) (Real.exp_pos _).le (by positivity)
      _ = Real.exp (|ε| / ω) / (ε - η) * M := hK_prod
  · intro t
    dsimp only [p₂]
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    calc
      |ρ t| * Real.exp (-φ t) ≤ (K / μ) * Real.exp (|ε| / (2 * ω)) :=
        mul_le_mul (hρ_bound t) (hexp_neg_φ_le t) (Real.exp_pos _).le (by positivity)
      _ = Real.exp (|ε| / ω) / (ε - η) * M := hK_prod

/-- Resonant counterexample (`η = -a`) showing that non-resonance `a + η ≠ 0` is essential for
periodic Floquet decomposition of `y'(t) + 2 a sin²(ω t) y(t) = exp (η t) q(t)`. -/
theorem not_exists_periodic_decomp_of_sin_sq_ode_resonant {a ω : ℝ} (hω : 0 < ω) :
    let T : ℝ := 2 * Real.pi / ω
    let η : ℝ := -a
    let q : ℝ → ℝ := fun t ↦ Real.exp (a * Real.sin (2 * ω * t) / (2 * ω))
    let y : ℝ → ℝ := fun t ↦ t * Real.exp (-a * t + a * Real.sin (2 * ω * t) / (2 * ω))
    Continuous q ∧ Function.Periodic q T ∧ ContDiff ℝ 1 y ∧
      (∀ t : ℝ, deriv y t + 2 * a * Real.sin (ω * t) ^ 2 * y t = Real.exp (η * t) * q t) ∧
      ¬ ∃ p₁ p₂ : ℝ → ℝ, Function.Periodic p₁ T ∧ Function.Periodic p₂ T ∧
        ∀ t : ℝ, y t = Real.exp (-a * t) * p₁ t + Real.exp (η * t) * p₂ t := by
  intro T η q y
  have hq_cont : Continuous q := by dsimp only [q]; fun_prop
  have hq_per : Function.Periodic q T := fun t ↦ by
    dsimp only [q, T]
    rw [sin_two_mul_periodic ω hω.ne' t]
  have hy_c1 : ContDiff ℝ 1 y := by dsimp only [y]; fun_prop
  have hode : ∀ t : ℝ, deriv y t + 2 * a * Real.sin (ω * t) ^ 2 * y t = Real.exp (η * t) * q t :=
    fun t ↦ by
      have he_deriv : HasDerivAt (fun s : ℝ ↦ Real.exp (-a * s +
        a * Real.sin (2 * ω * s) / (2 * ω)))
          (Real.exp (-a * t + a * Real.sin (2 * ω * t) / (2 * ω)) *
            (-(2 * a * Real.sin (ω * t) ^ 2))) t := by
        convert (hasDerivAt_ditherExponent a hω.ne' t).neg.exp using 1
        · ext s; dsimp; ring_nf
        · dsimp; ring_nf
      have hy_deriv : HasDerivAt y
          (1 * Real.exp (-a * t + a * Real.sin (2 * ω * t) / (2 * ω)) +
            t * (Real.exp (-a * t + a * Real.sin (2 * ω * t) / (2 * ω)) *
              (-(2 * a * Real.sin (ω * t) ^ 2)))) t :=
        (hasDerivAt_id t).mul he_deriv
      rw [hy_deriv.deriv]
      dsimp only [y, η, q]
      rw [← Real.exp_add]
      ring
  have hnot : ¬ ∃ p₁ p₂ : ℝ → ℝ, Function.Periodic p₁ T ∧ Function.Periodic p₂ T ∧
      ∀ t : ℝ, y t = Real.exp (-a * t) * p₁ t + Real.exp (η * t) * p₂ t := by
    rintro ⟨p₁, p₂, hp₁_per, hp₂_per, hdecomp⟩
    have h0 := hdecomp 0
    have hp0 : p₁ 0 + p₂ 0 = 0 := by
      simp only [y, zero_mul, mul_zero, Real.exp_zero, one_mul] at h0
      linarith
    have hpT : p₁ T + p₂ T = 0 := by
      have h1 : p₁ T = p₁ 0 := by simpa [zero_add] using hp₁_per 0
      have h2 : p₂ T = p₂ 0 := by simpa [zero_add] using hp₂_per 0
      linarith
    have hyT : y T = 0 := by
      have hT := hdecomp T
      dsimp only [η] at hT
      rw [hT, ← mul_add, hpT, mul_zero]
    have hT_pos : 0 < T := div_pos (by positivity) hω
    have hyT_pos : 0 < y T := by
      dsimp only [y]
      exact mul_pos hT_pos (Real.exp_pos _)
    linarith
  exact ⟨hq_cont, hq_per, hy_c1, hode, hnot⟩

-- Non-vacuity and sharpness witness: explicit shift-scaled function y(x) = 1 + 2^x (2 + sin(2π x))
-- satisfies y'(x + 1) = 2 y'(x) and the Floquet decomposition, while resonance (η = -a) fails.
example :
    (∀ x : ℝ, deriv (fun s : ℝ ↦ 1 + (2 : ℝ) ^ s * (2 + Real.sin (2 * Real.pi * s))) (x + 1) =
      2 * deriv (fun s : ℝ ↦ 1 + (2 : ℝ) ^ s * (2 + Real.sin (2 * Real.pi * s))) x) ∧
    (¬ ∃ p₁ p₂ : ℝ → ℝ,
      Function.Periodic p₁ (2 * Real.pi) ∧ Function.Periodic p₂ (2 * Real.pi) ∧
      ∀ t : ℝ, t * Real.exp (-t + Real.sin (2 * t) / 2) =
        Real.exp (-t) * p₁ t + Real.exp (-t) * p₂ t) := by
  refine ⟨fun x ↦ ?_, ?_⟩
  · let y : ℝ → ℝ := fun s ↦ 1 + (2 : ℝ) ^ s * (2 + Real.sin (2 * Real.pi * s))
    have hy_diff : Differentiable ℝ y := by
      have h2 : Differentiable ℝ (fun s : ℝ ↦ (2 : ℝ) ^ s) := by
        have heq : (fun s : ℝ ↦ (2 : ℝ) ^ s) = fun s ↦ Real.exp (Real.log 2 * s) :=
          funext fun s ↦ Real.rpow_def_of_pos (by norm_num) s
        rw [heq]
        fun_prop
      exact (differentiable_const 1).add (h2.mul (by fun_prop))
    have hy_shift : ∀ s : ℝ, y (s + 1) = 2 * y s - 1 := fun s ↦ by
      dsimp only [y]
      have h2pow : (2 : ℝ) ^ (s + 1) = 2 * (2 : ℝ) ^ s := by
        rw [Real.rpow_add (by norm_num), Real.rpow_one]
        ring
      have hsin : Real.sin (2 * Real.pi * (s + 1)) = Real.sin (2 * Real.pi * s) := by
        rw [mul_add, mul_one, Real.sin_add_two_pi]
      rw [h2pow, hsin]
      ring
    have hLHS : HasDerivAt (fun s : ℝ ↦ y (s + 1)) (deriv y (x + 1)) x := by
      convert ((hy_diff (x + 1)).hasDerivAt.comp x ((hasDerivAt_id x).add_const 1)) using 1
      · rfl
      · ring
    have hRHS : HasDerivAt (fun s : ℝ ↦ 2 * y s - 1) (2 * deriv y x) x := by
      simpa using ((hy_diff x).hasDerivAt.const_mul 2).sub_const 1
    have heq : (fun s : ℝ ↦ y (s + 1)) = (fun s : ℝ ↦ 2 * y s - 1) := funext hy_shift
    rw [← heq] at hRHS
    exact hLHS.unique hRHS
  · have hres := not_exists_periodic_decomp_of_sin_sq_ode_resonant (a := 1) (ω := 1) zero_lt_one
    simpa [div_one, one_mul, neg_mul, mul_one] using hres.2.2.2.2

end PaperLib.PeriodicFloquet
