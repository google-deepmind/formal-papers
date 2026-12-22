module

public import PaperLib.Dynamics.PhaseReduction.PeriodicAverage
public import PaperLib.Order.Filter.LiminfLimsup
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Extremum-Seeking Demodulation, Periodic Averaging, and Guarded Asymptotics

Analytical building blocks for sinusoidal perturbation-based extremum seeking on locally quadratic
static maps: (1) locally quadratic static maps on `(yStar, thetaStar, H)` without proxy structs;
(2) sinusoidal dither, signed period $T = 2\pi/\omega$, and multiplicative demodulators for all
$\omega \neq 0$; (3) trig reductions, Fourier expansions, shifted-window averages, and exact
single-period averages via `Dynamics.periodAverage`; (4) first-order low-pass filter ODEs and
exact exponential decay; (5) guarded `Filter.limsup` bounds, $\limsup \sin^2(\omega t) = 1$, and
two-parameter asymptotic order bridged to `Asymptotics.IsBigO`; (6) positive and negative witnesses.

## Main declarations

- Maps & dither: `ODE.quadraticExtremumMap`, `ODE.tendsto_quadraticExtremumMap_iff_of_ne_zero`,
  `ODE.ditherPeriod`, `ODE.sinusoidalDither`, `ODE.ditheredQuadraticOutput`,
  `ODE.gradientDemodulator`, `ODE.hessianDemodulator`.
- Trig & averaging: `ODE.two_mul_sin_sq`, `ODE.two_mul_sin_mul_cos_two`, `ODE.four_mul_sin_cube`,
  `ODE.four_mul_sin_sq_mul_cos_two`, `ODE.gradientDemodulator_mul_ditheredQuadraticOutput`,
  `ODE.hessianDemodulator_mul_ditheredQuadraticOutput`, `ODE.shiftedPeriodAverage`,
  `Function.Periodic.shiftedPeriodAverage_eq_periodAverage`,
  `ODE.periodAverage_comp_mul_ditherPeriod`, `ODE.phaseAverage_sin_int_mul`,
  `ODE.phaseAverage_cos_int_mul`,
  `ODE.periodAverage_gradientDemodulator_mul_ditheredQuadraticOutput`,
  `ODE.periodAverage_hessianDemodulator_mul_ditheredQuadraticOutput`,
  `ODE.shiftedPeriodAverage_gradientDemodulator_mul_ditheredQuadraticOutput`,
  `ODE.shiftedPeriodAverage_hessianDemodulator_mul_ditheredQuadraticOutput`.
- Low-pass filter: `ODE.IsLowPassFilterSolOn`, `ODE.IsLowPassFilterSol`,
  `ODE.IsLowPassFilterSolOn.sub_input_eq_neg_inv_mul_deriv`,
  `ODE.IsLowPassFilterSol.exp_decay_of_const`, `ODE.IsLowPassFilterSol.tendsto_const_of_pos`.
- Guarded asymptotics: `ODE.HasGuardedLimsupAbsLe`, `ODE.limsup_abs_eq_of_tendsto_sub_zero`,
  `ODE.limsup_abs_add_sinusoidalDither_eq`, `ODE.limsup_abs_add_sinusoidalDither_le`,
  `ODE.limsup_abs_quadratic_dithered_eq`, `ODE.limsup_abs_sin_sq_eq_one`,
  `ODE.twoParamAsympFilter`, `ODE.HasGuardedAsymptoticOrderTwo`,
  `ODE.HasGuardedAsymptoticOrderTwo.isBigO_limsup`,
  `ODE.hasGuardedAsymptoticOrderTwo_add_sinusoidalDither`,
  `ODE.hasGuardedAsymptoticOrderTwo_quadratic_dithered`.
- Witnesses: `ODE.exists_isLowPassFilterSol_witness`, `ODE.not_isLowPassFilterSol_const_ne`,
  `ODE.exists_hasGuardedLimsupAbsLe_witness`, `ODE.limsup_abs_id_eq_zero`,
  `ODE.not_hasGuardedLimsupAbsLe_id`, `ODE.exists_hasGuardedAsymptoticOrderTwo_witness`,
  `ODE.not_hasGuardedAsymptoticOrderTwo_id`, `ODE.demodulation_averaging_witness`.

## References

* Mauricio Linhares Galvao, Tiago Roux Oliveira, Miroslav Krstic, *Extremum Seeking for Stefan
  PDE with Moving Boundary*, arXiv:2311.06680 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace ODE
noncomputable section

/-! ### Locally quadratic static maps -/
section QuadraticExtremumMap

/-- Locally quadratic static map $Q(x) = y^\ast + \frac{H}{2}(x - \theta^\ast)^2$. -/
def quadraticExtremumMap (yStar thetaStar H x : ℝ) : ℝ := yStar + (H / 2) * (x - thetaStar) ^ 2

theorem quadraticExtremumMap_def (yStar thetaStar H : ℝ) :
    quadraticExtremumMap yStar thetaStar H = fun x ↦ yStar + (H / 2) * (x - thetaStar) ^ 2 := rfl

@[simp, grind =] theorem quadraticExtremumMap_apply (yStar thetaStar H x : ℝ) :
    quadraticExtremumMap yStar thetaStar H x = yStar + (H / 2) * (x - thetaStar) ^ 2 := rfl

theorem quadraticExtremumMap_self (yStar thetaStar H : ℝ) :
    quadraticExtremumMap yStar thetaStar H thetaStar = yStar := by simp

theorem contDiff_quadraticExtremumMap {n : WithTop ℕ∞} (yStar thetaStar H : ℝ) :
    ContDiff ℝ n (quadraticExtremumMap yStar thetaStar H) := by
  rw [quadraticExtremumMap_def]; fun_prop

theorem hasDerivAt_quadraticExtremumMap (yStar thetaStar H x : ℝ) :
    HasDerivAt (quadraticExtremumMap yStar thetaStar H) (H * (x - thetaStar)) x := by
  rw [quadraticExtremumMap_def]
  exact (((HasDerivAt.fun_pow ((hasDerivAt_id x).sub_const thetaStar) 2).const_mul
    (H / 2)).const_add yStar).congr_deriv (by norm_num; ring)

theorem quadraticExtremumMap_le_of_nonpos {H : ℝ} (hH : H ≤ 0) (yStar thetaStar x : ℝ) :
    quadraticExtremumMap yStar thetaStar H x ≤ yStar := by
  rw [quadraticExtremumMap_apply]; nlinarith [sq_nonneg (x - thetaStar)]

theorem quadraticExtremumMap_ge_of_nonneg {H : ℝ} (hH : 0 ≤ H) (yStar thetaStar x : ℝ) :
    yStar ≤ quadraticExtremumMap yStar thetaStar H x := by
  rw [quadraticExtremumMap_apply]; nlinarith [sq_nonneg (x - thetaStar)]

theorem quadraticExtremumMap_lt_of_neg {H : ℝ} (hH : H < 0) (yStar thetaStar : ℝ) {x : ℝ}
    (hx : x ≠ thetaStar) : quadraticExtremumMap yStar thetaStar H x < yStar := by
  rw [quadraticExtremumMap_apply]; nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hx)]

theorem quadraticExtremumMap_gt_of_pos {H : ℝ} (hH : 0 < H) (yStar thetaStar : ℝ) {x : ℝ}
    (hx : x ≠ thetaStar) : yStar < quadraticExtremumMap yStar thetaStar H x := by
  rw [quadraticExtremumMap_apply]; nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hx)]

theorem quadraticExtremumMap_eq_iff_of_ne_zero {H : ℝ} (hH : H ≠ 0) (yStar thetaStar x : ℝ) :
    quadraticExtremumMap yStar thetaStar H x = yStar ↔ x = thetaStar := by
  rw [quadraticExtremumMap_apply]
  exact ⟨fun h ↦ sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp
    (by linarith : (H / 2) * (x - thetaStar) ^ 2 = 0)).resolve_left
    (div_ne_zero hH (by norm_num)))), fun h ↦ by subst h; simp⟩

/-- For any $H \neq 0$ and arbitrary filter $l$,
$Q(\Theta(t)) \to y^\ast \iff \Theta(t) \to \theta^\ast$ along $l$. -/
theorem tendsto_quadraticExtremumMap_iff_of_ne_zero {α : Type*} {l : Filter α} {Θ : α → ℝ}
    {yStar thetaStar H : ℝ} (hH : H ≠ 0) :
    Tendsto (fun t ↦ quadraticExtremumMap yStar thetaStar H (Θ t)) l (𝓝 yStar) ↔
      Tendsto Θ l (𝓝 thetaStar) := by
  refine ⟨fun hQ ↦ ?_, fun hΘ ↦ ?_⟩
  · have hsub : Tendsto (fun t ↦ (H / 2) * (Θ t - thetaStar) ^ 2) l (𝓝 0) := by
      simpa only [quadraticExtremumMap_apply, add_sub_cancel_left, sub_self] using
        hQ.sub (tendsto_const_nhds (x := yStar))
    have hsq : Tendsto (fun t ↦ (Θ t - thetaStar) ^ 2) l (𝓝 0) := by
      simpa only [← mul_assoc, inv_mul_cancel₀ (div_ne_zero hH (by norm_num : (2 : ℝ) ≠ 0)),
        one_mul, mul_zero] using hsub.const_mul (H / 2)⁻¹
    exact tendsto_iff_norm_sub_tendsto_zero.mpr <| by
      simpa only [Real.norm_eq_abs, Function.comp_def, Real.sqrt_sq_eq_abs, Real.sqrt_zero] using
        (Real.continuous_sqrt.tendsto 0).comp hsq
  · simpa only [Function.comp_def, quadraticExtremumMap_self] using
      ((contDiff_quadraticExtremumMap (n := 0) yStar thetaStar H).continuous.tendsto _).comp hΘ
end QuadraticExtremumMap

/-! ### Sinusoidal dither, period, and multiplicative demodulators -/
section DitherAndDemodulators

/-- The signed fundamental period $T = 2\pi / \omega$ for angular frequency $\omega$. -/
def ditherPeriod (ω : ℝ) : ℝ := 2 * Real.pi / ω

theorem ditherPeriod_def (ω : ℝ) : ditherPeriod ω = 2 * Real.pi / ω := rfl

theorem ditherPeriod_pos {ω : ℝ} (hω : 0 < ω) : 0 < ditherPeriod ω := div_pos Real.two_pi_pos hω

theorem ditherPeriod_neg {ω : ℝ} (hω : ω < 0) : ditherPeriod ω < 0 :=
  div_neg_of_pos_of_neg Real.two_pi_pos hω

theorem ditherPeriod_ne_zero {ω : ℝ} (hω : ω ≠ 0) : ditherPeriod ω ≠ 0 :=
  div_ne_zero Real.two_pi_pos.ne' hω

theorem mul_ditherPeriod {ω : ℝ} (hω : ω ≠ 0) : ω * ditherPeriod ω = 2 * Real.pi := by
  rw [ditherPeriod_def, mul_div_cancel₀ _ hω]

/-- Sinusoidal dither perturbation $t \mapsto a \sin(\omega t)$. -/
def sinusoidalDither (a ω t : ℝ) : ℝ := a * Real.sin (ω * t)

theorem sinusoidalDither_def (a ω : ℝ) : sinusoidalDither a ω = fun t ↦ a * Real.sin (ω * t) := rfl

@[simp, grind =] theorem sinusoidalDither_apply (a ω t : ℝ) :
    sinusoidalDither a ω t = a * Real.sin (ω * t) := rfl

theorem sinusoidalDither_zero_left (ω t : ℝ) : sinusoidalDither 0 ω t = 0 := by simp

theorem sinusoidalDither_zero_mid (a t : ℝ) : sinusoidalDither a 0 t = 0 := by simp

theorem abs_sinusoidalDither_le (a ω t : ℝ) : |sinusoidalDither a ω t| ≤ |a| := by
  rw [sinusoidalDither_apply, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg a) (Real.abs_sin_le_one _)

theorem contDiff_sinusoidalDither {n : WithTop ℕ∞} (a ω : ℝ) :
    ContDiff ℝ n (sinusoidalDither a ω) := by rw [sinusoidalDither_def]; fun_prop

theorem hasDerivAt_sinusoidalDither (a ω t : ℝ) :
    HasDerivAt (sinusoidalDither a ω) (a * ω * Real.cos (ω * t)) t := by
  rw [sinusoidalDither_def]
  exact (((Real.hasDerivAt_sin (ω * t)).comp t
    ((hasDerivAt_id t).const_mul ω)).const_mul a).congr_deriv (by ring)

theorem periodic_sinusoidalDither {ω : ℝ} (hω : ω ≠ 0) (a : ℝ) :
    Function.Periodic (sinusoidalDither a ω) (ditherPeriod ω) := fun t ↦ by
  simp only [sinusoidalDither_apply, mul_add, mul_ditherPeriod hω, Real.sin_add_two_pi]

/-- Output of a quadratic static map driven by a dithered error $\vartheta + a \sin(\omega t)$. -/
def ditheredQuadraticOutput (yStar H ϑ a ω t : ℝ) : ℝ :=
  yStar + (H / 2) * (ϑ + a * Real.sin (ω * t)) ^ 2

theorem ditheredQuadraticOutput_def (yStar H ϑ a ω : ℝ) : ditheredQuadraticOutput yStar H ϑ a ω =
    fun t ↦ yStar + (H / 2) * (ϑ + a * Real.sin (ω * t)) ^ 2 := rfl

@[simp, grind =] theorem ditheredQuadraticOutput_apply (yStar H ϑ a ω t : ℝ) :
    ditheredQuadraticOutput yStar H ϑ a ω t = yStar + (H / 2) * (ϑ + a * Real.sin (ω * t)) ^ 2 :=
  rfl

theorem quadraticExtremumMap_add_sinusoidalDither (yStar thetaStar H ϑ a ω t : ℝ) :
    quadraticExtremumMap yStar thetaStar H (thetaStar + ϑ + sinusoidalDither a ω t) =
      ditheredQuadraticOutput yStar H ϑ a ω t := by
  simp only [quadraticExtremumMap_apply, sinusoidalDither_apply, ditheredQuadraticOutput_apply]
  ring

theorem contDiff_ditheredQuadraticOutput {n : WithTop ℕ∞} (yStar H ϑ a ω : ℝ) :
    ContDiff ℝ n (ditheredQuadraticOutput yStar H ϑ a ω) := by
  rw [ditheredQuadraticOutput_def]; fun_prop

theorem periodic_ditheredQuadraticOutput {ω : ℝ} (hω : ω ≠ 0) (yStar H ϑ a : ℝ) :
    Function.Periodic (ditheredQuadraticOutput yStar H ϑ a ω) (ditherPeriod ω) := fun t ↦ by
  simp only [ditheredQuadraticOutput_apply, mul_add, mul_ditherPeriod hω, Real.sin_add_two_pi]

/-- Multiplicative gradient demodulator $M(t) = \frac{2}{a} \sin(\omega t)$ ($a \neq 0$ guarded).
-/
def gradientDemodulator (a ω t : ℝ) : ℝ := (2 / a) * Real.sin (ω * t)

theorem gradientDemodulator_def (a ω : ℝ) :
    gradientDemodulator a ω = fun t ↦ (2 / a) * Real.sin (ω * t) := rfl

@[simp, grind =] theorem gradientDemodulator_apply (a ω t : ℝ) :
    gradientDemodulator a ω t = (2 / a) * Real.sin (ω * t) := rfl

theorem contDiff_gradientDemodulator {n : WithTop ℕ∞} (a ω : ℝ) :
    ContDiff ℝ n (gradientDemodulator a ω) := by rw [gradientDemodulator_def]; fun_prop

theorem periodic_gradientDemodulator {ω : ℝ} (hω : ω ≠ 0) (a : ℝ) :
    Function.Periodic (gradientDemodulator a ω) (ditherPeriod ω) := fun t ↦ by
  simp only [gradientDemodulator_apply, mul_add, mul_ditherPeriod hω, Real.sin_add_two_pi]

/-- Multiplicative Hessian demodulator $N(t) = -\frac{8}{a^2} \cos(2\omega t)$ ($a \neq 0$ guarded).
-/
def hessianDemodulator (a ω t : ℝ) : ℝ := -(8 / a ^ 2) * Real.cos (2 * ω * t)

theorem hessianDemodulator_def (a ω : ℝ) :
    hessianDemodulator a ω = fun t ↦ -(8 / a ^ 2) * Real.cos (2 * ω * t) := rfl

@[simp, grind =] theorem hessianDemodulator_apply (a ω t : ℝ) :
    hessianDemodulator a ω t = -(8 / a ^ 2) * Real.cos (2 * ω * t) := rfl

theorem contDiff_hessianDemodulator {n : WithTop ℕ∞} (a ω : ℝ) :
    ContDiff ℝ n (hessianDemodulator a ω) := by rw [hessianDemodulator_def]; fun_prop

theorem periodic_hessianDemodulator {ω : ℝ} (hω : ω ≠ 0) (a : ℝ) :
    Function.Periodic (hessianDemodulator a ω) (ditherPeriod ω) := fun t ↦ by
  simp only [hessianDemodulator_apply]
  rw [show 2 * ω * (t + ditherPeriod ω) = 2 * ω * t + 2 * Real.pi + 2 * Real.pi by
    linarith [mul_ditherPeriod hω], Real.cos_add_two_pi, Real.cos_add_two_pi]
end DitherAndDemodulators

/-! ### Harmonic trigonometric decompositions and exact single-period averages -/
section HarmonicAveraging

/-- Power-reduction identity $2 \sin^2 x = 1 - \cos(2x)$. -/
theorem two_mul_sin_sq (x : ℝ) : 2 * Real.sin x ^ 2 = 1 - Real.cos (2 * x) := by
  linarith [Real.cos_two_mul' x, Real.sin_sq_add_cos_sq x]

/-- Product-to-sum identity $2 \sin x \cos(2x) = \sin(3x) - \sin x$. -/
theorem two_mul_sin_mul_cos_two (x : ℝ) :
    2 * Real.sin x * Real.cos (2 * x) = Real.sin (3 * x) - Real.sin x := by
  have h1 := Real.sin_add (2 * x) x; have h2 := Real.sin_sub (2 * x) x
  rw [show (2 : ℝ) * x + x = 3 * x by ring] at h1; rw [show (2 : ℝ) * x - x = x by ring] at h2
  linarith

/-- Cubic power-reduction identity $4 \sin^3 x = 3 \sin x - \sin(3x)$. -/
theorem four_mul_sin_cube (x : ℝ) : 4 * Real.sin x ^ 3 = 3 * Real.sin x - Real.sin (3 * x) := by
  linarith [Real.sin_three_mul x]

/-- Quartic product identity $4 \sin^2 x \cos(2x) = 2 \cos(2x) - \cos(4x) - 1$. -/
theorem four_mul_sin_sq_mul_cos_two (x : ℝ) :
    4 * Real.sin x ^ 2 * Real.cos (2 * x) = 2 * Real.cos (2 * x) - Real.cos (4 * x) - 1 := by
  have h2 := two_mul_sin_sq x; have hc := Real.cos_two_mul (2 * x)
  rw [show 2 * (2 * x) = 4 * x by ring] at hc; nlinarith

/-- Explicit harmonic expansion of $M(t) y(t)$ into $H \vartheta$ plus zero-mean harmonics. -/
theorem gradientDemodulator_mul_ditheredQuadraticOutput {a : ℝ} (ha : a ≠ 0)
    (yStar H ϑ ω t : ℝ) :
    gradientDemodulator a ω t * ditheredQuadraticOutput yStar H ϑ a ω t =
      H * ϑ + ((2 * yStar + H * ϑ ^ 2) / a + (3 / 4) * H * a) * Real.sin (ω * t)
        - H * ϑ * Real.cos (2 * ω * t) - (H * a / 4) * Real.sin (3 * ω * t) := by
  simp only [gradientDemodulator_apply, ditheredQuadraticOutput_apply,
    show 2 * ω * t = 2 * (ω * t) by ring, show 3 * ω * t = 3 * (ω * t) by ring]
  generalize ω * t = θ
  rw [show Real.cos (2 * θ) = 1 - 2 * Real.sin θ ^ 2 by linarith [two_mul_sin_sq θ],
    show Real.sin (3 * θ) = 3 * Real.sin θ - 4 * Real.sin θ ^ 3 by linarith [four_mul_sin_cube θ]]
  field_simp [ha]; ring

/-- Explicit harmonic expansion of $N(t) y(t)$ into $H$ plus zero-mean harmonics. -/
theorem hessianDemodulator_mul_ditheredQuadraticOutput {a : ℝ} (ha : a ≠ 0)
    (yStar H ϑ ω t : ℝ) :
    hessianDemodulator a ω t * ditheredQuadraticOutput yStar H ϑ a ω t =
      H + (4 * H * ϑ / a) * Real.sin (ω * t)
        - ((8 * yStar + 4 * H * ϑ ^ 2) / a ^ 2 + 2 * H) * Real.cos (2 * ω * t)
        - (4 * H * ϑ / a) * Real.sin (3 * ω * t) + H * Real.cos (4 * ω * t) := by
  simp only [hessianDemodulator_apply, ditheredQuadraticOutput_apply,
    show 2 * ω * t = 2 * (ω * t) by ring, show 3 * ω * t = 3 * (ω * t) by ring,
    show 4 * ω * t = 4 * (ω * t) by ring]
  generalize ω * t = θ
  rw [show Real.sin (3 * θ) = 2 * Real.sin θ * Real.cos (2 * θ) + Real.sin θ by
      linarith [two_mul_sin_mul_cos_two θ],
    show Real.cos (4 * θ) = 2 * Real.cos (2 * θ) - 1 - 4 * Real.sin θ ^ 2 * Real.cos (2 * θ) by
      linarith [four_mul_sin_sq_mul_cos_two θ]]
  field_simp [ha]; ring

/-- Period average $T^{-1} \int_{t_0}^{t_0 + T} g(t)\,dt$ over $[t_0, t_0 + T]$. -/
def shiftedPeriodAverage (T t₀ : ℝ) (g : ℝ → ℝ) : ℝ := T⁻¹ * ∫ t in t₀..(t₀ + T), g t

theorem shiftedPeriodAverage_def (T t₀ : ℝ) (g : ℝ → ℝ) :
    shiftedPeriodAverage T t₀ g = T⁻¹ * ∫ t in t₀..(t₀ + T), g t := rfl

@[simp] theorem shiftedPeriodAverage_zero_eq_periodAverage (T : ℝ) (g : ℝ → ℝ) :
    shiftedPeriodAverage T 0 g = Dynamics.periodAverage T g := by
  rw [shiftedPeriodAverage_def, zero_add, Dynamics.periodAverage_def]

/-- For a $T$-periodic observable, `shiftedPeriodAverage T t₀ g = Dynamics.periodAverage T g`
for every $t_0, T \in \mathbb{R}$ (with no sign restriction on $T$). -/
theorem _root_.Function.Periodic.shiftedPeriodAverage_eq_periodAverage {T : ℝ} {g : ℝ → ℝ}
    (hg : Function.Periodic g T) (t₀ : ℝ) :
    shiftedPeriodAverage T t₀ g = Dynamics.periodAverage T g := by
  rw [shiftedPeriodAverage_def, Dynamics.periodAverage_def, hg.intervalIntegral_add_eq t₀ 0,
    zero_add]

/-- Rescaling time by any $\omega \neq 0$ identifies the period average over $T = 2\pi / \omega$
with `Dynamics.phaseAverage`. -/
theorem periodAverage_comp_mul_ditherPeriod {ω : ℝ} (hω : ω ≠ 0) (g : ℝ → ℝ) :
    Dynamics.periodAverage (ditherPeriod ω) (fun t ↦ g (ω * t)) = Dynamics.phaseAverage g := by
  rw [Dynamics.periodAverage_def, Dynamics.phaseAverage_def, ditherPeriod_def,
    intervalIntegral.integral_comp_mul_left g hω, mul_zero, mul_div_cancel₀ _ hω, smul_eq_mul]
  field_simp [hω]

/-- The phase average of $\theta \mapsto \sin(k \theta)$ vanishes for every integer $k \neq 0$. -/
theorem phaseAverage_sin_int_mul {k : ℤ} (hk : k ≠ 0) :
    Dynamics.phaseAverage (fun θ ↦ Real.sin ((k : ℝ) * θ)) = 0 := by
  rw [Dynamics.phaseAverage_def,
    intervalIntegral.integral_comp_mul_left Real.sin (Int.cast_ne_zero.mpr hk), mul_zero,
    integral_sin, Real.cos_zero, show (k : ℝ) * (2 * Real.pi) = 0 + k * (2 * Real.pi) by ring,
    Real.cos_add_int_mul_two_pi, Real.cos_zero, sub_self, smul_zero, mul_zero]

/-- The phase average of $\theta \mapsto \cos(k \theta)$ vanishes for every integer $k \neq 0$. -/
theorem phaseAverage_cos_int_mul {k : ℤ} (hk : k ≠ 0) :
    Dynamics.phaseAverage (fun θ ↦ Real.cos ((k : ℝ) * θ)) = 0 := by
  rw [Dynamics.phaseAverage_def,
    intervalIntegral.integral_comp_mul_left Real.cos (Int.cast_ne_zero.mpr hk), mul_zero,
    integral_cos, Real.sin_zero, show (k : ℝ) * (2 * Real.pi) = 0 + k * (2 * Real.pi) by ring,
    Real.sin_add_int_mul_two_pi, Real.sin_zero, sub_self, smul_zero, mul_zero]

theorem periodAverage_sin_int_mul_ditherPeriod {ω : ℝ} (hω : ω ≠ 0) {k : ℤ} (hk : k ≠ 0) :
    Dynamics.periodAverage (ditherPeriod ω) (fun t ↦ Real.sin ((k : ℝ) * ω * t)) = 0 := by
  rw [show (fun t ↦ Real.sin ((k : ℝ) * ω * t)) = fun t ↦ Real.sin ((k : ℝ) * (ω * t)) from
      funext fun _ ↦ by ring_nf,
    periodAverage_comp_mul_ditherPeriod hω (fun θ ↦ Real.sin ((k : ℝ) * θ)),
    phaseAverage_sin_int_mul hk]

theorem periodAverage_cos_int_mul_ditherPeriod {ω : ℝ} (hω : ω ≠ 0) {k : ℤ} (hk : k ≠ 0) :
    Dynamics.periodAverage (ditherPeriod ω) (fun t ↦ Real.cos ((k : ℝ) * ω * t)) = 0 := by
  rw [show (fun t ↦ Real.cos ((k : ℝ) * ω * t)) = fun t ↦ Real.cos ((k : ℝ) * (ω * t)) from
      funext fun _ ↦ by ring_nf,
    periodAverage_comp_mul_ditherPeriod hω (fun θ ↦ Real.cos ((k : ℝ) * θ)),
    phaseAverage_cos_int_mul hk]

private lemma pa_add_of_zero {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (c : ℝ)
    (h0 : Dynamics.phaseAverage g = 0) :
    Dynamics.phaseAverage (fun θ ↦ f θ + c * g θ) = Dynamics.phaseAverage f := by
  have hcg : Continuous (fun θ ↦ c * g θ) := by fun_prop
  rw [Dynamics.phaseAverage_add (hf.intervalIntegrable _ _) (hcg.intervalIntegrable _ _),
    Dynamics.phaseAverage_smul, h0, mul_zero, add_zero]

/-- Exact single-period average of $M(t) y(t)$ over $[0, 2\pi / \omega]$ ($a, \omega \neq 0$). -/
theorem periodAverage_gradientDemodulator_mul_ditheredQuadraticOutput {a ω : ℝ} (ha : a ≠ 0)
    (hω : ω ≠ 0) (yStar H ϑ : ℝ) :
    Dynamics.periodAverage (ditherPeriod ω)
      (fun t ↦ gradientDemodulator a ω t * ditheredQuadraticOutput yStar H ϑ a ω t) = H * ϑ := by
  let c₁ := (2 * yStar + H * ϑ ^ 2) / a + (3 / 4) * H * a
  let g : ℝ → ℝ := fun θ ↦ ((H * ϑ + c₁ * Real.sin ((1 : ℤ) * θ)) +
    (-(H * ϑ)) * Real.cos ((2 : ℤ) * θ)) + (-(H * a / 4)) * Real.sin ((3 : ℤ) * θ)
  rw [show (fun t ↦ gradientDemodulator a ω t * ditheredQuadraticOutput yStar H ϑ a ω t) =
      fun t ↦ g (ω * t) from funext fun t ↦ by
        rw [gradientDemodulator_mul_ditheredQuadraticOutput ha yStar H ϑ ω t]
        simp only [g, c₁, Int.cast_one, one_mul, Int.cast_ofNat,
          show (2 : ℝ) * (ω * t) = 2 * ω * t by ring, show (3 : ℝ) * (ω * t) = 3 * ω * t by ring]
        ring, periodAverage_comp_mul_ditherPeriod hω g]
  rw [pa_add_of_zero (by fun_prop) (by fun_prop) _ (phaseAverage_sin_int_mul (k := 3) (by decide)),
    pa_add_of_zero (by fun_prop) (by fun_prop) _ (phaseAverage_cos_int_mul (k := 2) (by decide)),
    pa_add_of_zero (by fun_prop) (by fun_prop) _ (phaseAverage_sin_int_mul (k := 1) (by decide)),
    Dynamics.phaseAverage_const]

/-- Exact single-period average of $N(t) y(t)$ over $[0, 2\pi / \omega]$ ($a, \omega \neq 0$). -/
theorem periodAverage_hessianDemodulator_mul_ditheredQuadraticOutput {a ω : ℝ} (ha : a ≠ 0)
    (hω : ω ≠ 0) (yStar H ϑ : ℝ) :
    Dynamics.periodAverage (ditherPeriod ω)
      (fun t ↦ hessianDemodulator a ω t * ditheredQuadraticOutput yStar H ϑ a ω t) = H := by
  let c₁ := 4 * H * ϑ / a; let c₂ := (8 * yStar + 4 * H * ϑ ^ 2) / a ^ 2 + 2 * H
  let g : ℝ → ℝ := fun θ ↦ (((H + c₁ * Real.sin ((1 : ℤ) * θ)) +
    (-c₂) * Real.cos ((2 : ℤ) * θ)) + (-c₁) * Real.sin ((3 : ℤ) * θ)) + H * Real.cos ((4 : ℤ) * θ)
  rw [show (fun t ↦ hessianDemodulator a ω t * ditheredQuadraticOutput yStar H ϑ a ω t) =
      fun t ↦ g (ω * t) from funext fun t ↦ by
        rw [hessianDemodulator_mul_ditheredQuadraticOutput ha yStar H ϑ ω t]
        simp only [g, c₁, c₂, Int.cast_one, one_mul, Int.cast_ofNat,
          show (2 : ℝ) * (ω * t) = 2 * ω * t by ring, show (3 : ℝ) * (ω * t) = 3 * ω * t by ring,
          show (4 : ℝ) * (ω * t) = 4 * ω * t by ring]; ring,
    periodAverage_comp_mul_ditherPeriod hω g]
  rw [pa_add_of_zero (by fun_prop) (by fun_prop) _ (phaseAverage_cos_int_mul (k := 4) (by decide)),
    pa_add_of_zero (by fun_prop) (by fun_prop) _ (phaseAverage_sin_int_mul (k := 3) (by decide)),
    pa_add_of_zero (by fun_prop) (by fun_prop) _ (phaseAverage_cos_int_mul (k := 2) (by decide)),
    pa_add_of_zero (by fun_prop) (by fun_prop) _ (phaseAverage_sin_int_mul (k := 1) (by decide)),
    Dynamics.phaseAverage_const]

/-- Exact single-period average of $M(t) y(t)$ over $[t_0, t_0 + 2\pi / \omega]$. -/
theorem shiftedPeriodAverage_gradientDemodulator_mul_ditheredQuadraticOutput {a ω : ℝ}
    (ha : a ≠ 0) (hω : ω ≠ 0) (yStar H ϑ t₀ : ℝ) :
    shiftedPeriodAverage (ditherPeriod ω) t₀
      (fun t ↦ gradientDemodulator a ω t * ditheredQuadraticOutput yStar H ϑ a ω t) = H * ϑ :=
  ((periodic_gradientDemodulator hω a).mul
    (periodic_ditheredQuadraticOutput hω yStar H ϑ a)).shiftedPeriodAverage_eq_periodAverage t₀
    |>.trans (periodAverage_gradientDemodulator_mul_ditheredQuadraticOutput ha hω yStar H ϑ)

/-- Exact single-period average of $N(t) y(t)$ over $[t_0, t_0 + 2\pi / \omega]$. -/
theorem shiftedPeriodAverage_hessianDemodulator_mul_ditheredQuadraticOutput {a ω : ℝ}
    (ha : a ≠ 0) (hω : ω ≠ 0) (yStar H ϑ t₀ : ℝ) :
    shiftedPeriodAverage (ditherPeriod ω) t₀
      (fun t ↦ hessianDemodulator a ω t * ditheredQuadraticOutput yStar H ϑ a ω t) = H :=
  ((periodic_hessianDemodulator hω a).mul
    (periodic_ditheredQuadraticOutput hω yStar H ϑ a)).shiftedPeriodAverage_eq_periodAverage t₀
    |>.trans (periodAverage_hessianDemodulator_mul_ditheredQuadraticOutput ha hω yStar H ϑ)

end HarmonicAveraging

/-! ### First-order low-pass filter ODE -/
section LowPassFilter

/-- Predicate that $U$ solves $U'(t) = -c U(t) + c u(t)$ within $I \subseteq \mathbb{R}$. -/
def IsLowPassFilterSolOn (c : ℝ) (u U : ℝ → ℝ) (I : Set ℝ) : Prop :=
  ∀ t ∈ I, HasDerivWithinAt U (-c * U t + c * u t) I t

/-- Predicate that $U$ solves $U'(t) = -c U(t) + c u(t)$ globally on $\mathbb{R}$. -/
def IsLowPassFilterSol (c : ℝ) (u U : ℝ → ℝ) : Prop := ∀ t, HasDerivAt U (-c * U t + c * u t) t

theorem isLowPassFilterSolOn_def (c : ℝ) (u U : ℝ → ℝ) (I : Set ℝ) :
    IsLowPassFilterSolOn c u U I = ∀ t ∈ I, HasDerivWithinAt U (-c * U t + c * u t) I t := rfl

@[simp, grind =] theorem isLowPassFilterSolOn_iff (c : ℝ) (u U : ℝ → ℝ) (I : Set ℝ) :
    IsLowPassFilterSolOn c u U I ↔ ∀ t ∈ I, HasDerivWithinAt U (-c * U t + c * u t) I t := Iff.rfl

theorem isLowPassFilterSol_def (c : ℝ) (u U : ℝ → ℝ) :
    IsLowPassFilterSol c u U = ∀ t, HasDerivAt U (-c * U t + c * u t) t := rfl

@[simp, grind =] theorem isLowPassFilterSol_iff (c : ℝ) (u U : ℝ → ℝ) :
    IsLowPassFilterSol c u U ↔ ∀ t, HasDerivAt U (-c * U t + c * u t) t := Iff.rfl

theorem IsLowPassFilterSolOn.mono {c : ℝ} {u U : ℝ → ℝ} {I J : Set ℝ}
    (h : IsLowPassFilterSolOn c u U I) (hJI : J ⊆ I) : IsLowPassFilterSolOn c u U J :=
  fun t ht ↦ (h t (hJI ht)).mono hJI

theorem IsLowPassFilterSol.on {c : ℝ} {u U : ℝ → ℝ} (h : IsLowPassFilterSol c u U) (I : Set ℝ) :
    IsLowPassFilterSolOn c u U I := fun t _ ↦ (h t).hasDerivWithinAt

theorem isLowPassFilterSolOn_univ_iff (c : ℝ) (u U : ℝ → ℝ) :
    IsLowPassFilterSolOn c u U Set.univ ↔ IsLowPassFilterSol c u U := by
  simp only [isLowPassFilterSolOn_iff, isLowPassFilterSol_iff, mem_univ, true_imp_iff,
    hasDerivWithinAt_univ]

theorem isLowPassFilterSol_const (c u₀ : ℝ) : IsLowPassFilterSol c (fun _ ↦ u₀) (fun _ ↦ u₀) :=
  fun t ↦ by rw [show -c * u₀ + c * u₀ = 0 by ring]; exact hasDerivAt_const t u₀

theorem IsLowPassFilterSolOn.sub_input_eq_neg_inv_mul_deriv {c : ℝ} {u U : ℝ → ℝ} {I : Set ℝ}
    (h : IsLowPassFilterSolOn c u U I) (hc : c ≠ 0) {t : ℝ} (ht : t ∈ I)
    (hI : UniqueDiffWithinAt ℝ I t) : U t - u t = -c⁻¹ * derivWithin U I t := by
  rw [(h t ht).derivWithin hI]; field_simp [hc]; ring

theorem IsLowPassFilterSol.sub_input_eq_neg_inv_mul_deriv {c : ℝ} {u U : ℝ → ℝ}
    (h : IsLowPassFilterSol c u U) (hc : c ≠ 0) (t : ℝ) : U t - u t = -c⁻¹ * deriv U t := by
  rw [(h t).deriv]; field_simp [hc]; ring

/-- Exact integrating-factor formula for constant input $u \equiv u_0$:
$U(t) - u_0 = (U(t_0) - u_0) e^{-c(t - t_0)}$. -/
theorem IsLowPassFilterSol.sub_const_eq_mul_exp {c u₀ : ℝ} {U : ℝ → ℝ}
    (h : IsLowPassFilterSol c (fun _ ↦ u₀) U) (t₀ t : ℝ) :
    U t - u₀ = (U t₀ - u₀) * Real.exp (-c * (t - t₀)) := by
  let g : ℝ → ℝ := fun s ↦ Real.exp (c * s) * (U s - u₀)
  have hg : ∀ s, HasDerivAt g 0 s := fun s ↦
    (((Real.hasDerivAt_exp (c * s)).comp s ((hasDerivAt_id s).const_mul c)).mul
      ((h s).sub_const u₀)).congr_deriv (by dsimp only [Function.comp_def]; ring)
  have hconst : Real.exp (c * t) * (U t - u₀) = Real.exp (c * t₀) * (U t₀ - u₀) :=
    is_const_of_deriv_eq_zero (fun s ↦ (hg s).differentiableAt) (fun s ↦ (hg s).deriv) t t₀
  have hmul : U t - u₀ = (Real.exp (c * t))⁻¹ * (Real.exp (c * t₀) * (U t₀ - u₀)) := by
    rw [← hconst, ← mul_assoc, inv_mul_cancel₀ (Real.exp_ne_zero _), one_mul]
  rw [hmul, ← Real.exp_neg]; rw [show (Real.exp (-(c * t))) * (Real.exp (c * t₀) * (U t₀ - u₀)) =
    (U t₀ - u₀) * (Real.exp (-(c * t)) * Real.exp (c * t₀)) by ring, ← Real.exp_add]; congr 2; ring

theorem IsLowPassFilterSol.exp_decay_of_const {c u₀ : ℝ} {U : ℝ → ℝ}
    (h : IsLowPassFilterSol c (fun _ ↦ u₀) U) (t : ℝ) :
    U t - u₀ = (U 0 - u₀) * Real.exp (-c * t) := by
  simpa only [sub_zero] using h.sub_const_eq_mul_exp 0 t

/-- For strictly positive cutoff $c > 0$ and constant input $u \equiv u_0$, $U(t) \to u_0$. -/
theorem IsLowPassFilterSol.tendsto_const_of_pos {c u₀ : ℝ} {U : ℝ → ℝ}
    (h : IsLowPassFilterSol c (fun _ ↦ u₀) U) (hc : 0 < c) : Tendsto U atTop (𝓝 u₀) := by
  rw [show U = fun t ↦ u₀ + (U 0 - u₀) * Real.exp (-c * t) from
    funext fun t ↦ by linarith [h.exp_decay_of_const t]]
  have hexp := Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hc))
  simpa only [Function.comp_def, id_eq, mul_zero, add_zero] using
    (tendsto_const_nhds (x := u₀)).add (hexp.const_mul _)
end LowPassFilter

/-! ### Guarded `Filter.limsup` bounds and two-parameter asymptotic order -/
section GuardedLimsup

/-- Guarded asymptotic bound $\limsup_{t \to \infty} |f(t)| \le B$, requiring both
`IsBoundedUnder` and `IsCoboundedUnder` to exclude `sInf ∅ = 0` on unbounded maps. -/
def HasGuardedLimsupAbsLe (f : ℝ → ℝ) (B : ℝ) : Prop :=
  IsBoundedUnder (· ≤ ·) atTop (fun t ↦ |f t|) ∧
    IsCoboundedUnder (· ≤ ·) atTop (fun t ↦ |f t|) ∧ limsup (fun t ↦ |f t|) atTop ≤ B

theorem hasGuardedLimsupAbsLe_def (f : ℝ → ℝ) (B : ℝ) :
    HasGuardedLimsupAbsLe f B = (IsBoundedUnder (· ≤ ·) atTop (fun t ↦ |f t|) ∧
      IsCoboundedUnder (· ≤ ·) atTop (fun t ↦ |f t|) ∧ limsup (fun t ↦ |f t|) atTop ≤ B) := rfl

@[simp, grind =] theorem hasGuardedLimsupAbsLe_iff (f : ℝ → ℝ) (B : ℝ) :
    HasGuardedLimsupAbsLe f B ↔ IsBoundedUnder (· ≤ ·) atTop (fun t ↦ |f t|) ∧
      IsCoboundedUnder (· ≤ ·) atTop (fun t ↦ |f t|) ∧ limsup (fun t ↦ |f t|) atTop ≤ B := Iff.rfl

theorem HasGuardedLimsupAbsLe.isBoundedUnder {f : ℝ → ℝ} {B : ℝ} (h : HasGuardedLimsupAbsLe f B) :
    IsBoundedUnder (· ≤ ·) atTop (fun t ↦ |f t|) := h.1

theorem HasGuardedLimsupAbsLe.isCoboundedUnder {f : ℝ → ℝ} {B : ℝ}
    (h : HasGuardedLimsupAbsLe f B) : IsCoboundedUnder (· ≤ ·) atTop (fun t ↦ |f t|) := h.2.1

theorem HasGuardedLimsupAbsLe.limsup_le {f : ℝ → ℝ} {B : ℝ} (h : HasGuardedLimsupAbsLe f B) :
    limsup (fun t ↦ |f t|) atTop ≤ B := h.2.2

theorem HasGuardedLimsupAbsLe.limsup_nonneg {f : ℝ → ℝ} {B : ℝ} (h : HasGuardedLimsupAbsLe f B) :
    0 ≤ limsup (fun t ↦ |f t|) atTop :=
  le_limsup_of_frequently_le (Eventually.of_forall fun t ↦ abs_nonneg (f t)).frequently h.1

theorem HasGuardedLimsupAbsLe.nonneg {f : ℝ → ℝ} {B : ℝ} (h : HasGuardedLimsupAbsLe f B) :
    0 ≤ B := h.limsup_nonneg.trans h.2.2

theorem HasGuardedLimsupAbsLe.mono {f : ℝ → ℝ} {B B' : ℝ} (h : HasGuardedLimsupAbsLe f B)
    (hBB' : B ≤ B') : HasGuardedLimsupAbsLe f B' := ⟨h.1, h.2.1, h.2.2.trans hBB'⟩

private lemma isCoboundedUnder_le_nonneg {α : Type*} {l : Filter α} [l.NeBot] {g : α → ℝ}
    (hg : ∀ x, 0 ≤ g x) : l.IsCoboundedUnder (· ≤ ·) g :=
  (isBoundedUnder_of_eventually_ge (a := 0) (Eventually.of_forall hg)).isCoboundedUnder_le

private lemma isBoundedUnder_abs_add_dither {ϑ : ℝ → ℝ} {a ω : ℝ}
    (hb : IsBoundedUnder (· ≤ ·) atTop (fun t ↦ |ϑ t|)) :
    IsBoundedUnder (· ≤ ·) atTop (fun t ↦ |ϑ t + sinusoidalDither a ω t|) := by
  rcases hb with ⟨M, hM⟩; rw [eventually_map] at hM
  exact isBoundedUnder_of_eventually_le (a := M + |a|)
    (hM.mono fun t ht ↦ (abs_add_le _ _).trans (add_le_add ht (abs_sinusoidalDither_le a ω t)))

/-- An eventual pointwise bound $|f(t)| \le B$ establishes `HasGuardedLimsupAbsLe f B`. -/
theorem hasGuardedLimsupAbsLe_of_eventually_le {f : ℝ → ℝ} {B : ℝ}
    (hf : ∀ᶠ t in atTop, |f t| ≤ B) : HasGuardedLimsupAbsLe f B :=
  have hIcc : ∀ᶠ t in atTop, |f t| ∈ Set.Icc 0 B := hf.mono fun t ht ↦ ⟨abs_nonneg (f t), ht⟩
  ⟨isBoundedUnder_le_of_eventually_mem_Icc hIcc, isCoboundedUnder_le_of_eventually_mem_Icc hIcc,
    limsup_le_of_eventually_mem_Icc hIcc⟩

private lemma tendsto_abs_sub_zero {α : Type*} {l : Filter α} {f g : α → ℝ}
    (hfg : Tendsto (fun t ↦ f t - g t) l (𝓝 0)) : Tendsto (fun t ↦ |f t - g t|) l (𝓝 0) := by
  simpa only [abs_zero, Function.comp_def] using (continuous_abs.tendsto (0 : ℝ)).comp hfg

private lemma isBoundedUnder_le_abs_of_tendsto_sub_zero {α : Type*} {l : Filter α} {f g : α → ℝ}
    (hfg : Tendsto (fun t ↦ f t - g t) l (𝓝 0)) (hg : l.IsBoundedUnder (· ≤ ·) (fun t ↦ |g t|)) :
    l.IsBoundedUnder (· ≤ ·) (fun t ↦ |f t|) := by
  rcases hg with ⟨M, hM⟩; rw [eventually_map] at hM
  exact isBoundedUnder_of_eventually_le (a := M + 1) <|
    (hM.and ((tendsto_abs_sub_zero hfg).eventually (ge_mem_nhds zero_lt_one))).mono fun t ⟨h1, h2⟩ ↦
      (by simpa only [add_sub_cancel] using abs_add_le (g t) (f t - g t) :
        |f t| ≤ |g t| + |f t - g t|).trans (add_le_add h1 h2)

private lemma limsup_abs_le_of_tendsto_sub_zero {α : Type*} {l : Filter α} [l.NeBot] {f g : α → ℝ}
    (hfg : Tendsto (fun t ↦ f t - g t) l (𝓝 0)) (hg : l.IsBoundedUnder (· ≤ ·) (fun t ↦ |g t|)) :
    limsup (fun t ↦ |f t|) l ≤ limsup (fun t ↦ |g t|) l := by
  have hd := tendsto_abs_sub_zero hfg; have ⟨M, hM⟩ := hg; rw [eventually_map] at hM
  have h1 : limsup (fun t ↦ |f t|) l ≤ limsup (fun t ↦ |g t| + |f t - g t|) l :=
    limsup_le_limsup (Eventually.of_forall fun t ↦ by
        simpa only [add_sub_cancel] using abs_add_le (g t) (f t - g t))
      (isCoboundedUnder_le_nonneg fun _ ↦ abs_nonneg _)
      (isBoundedUnder_of_eventually_le (a := M + 1) <|
        (hM.and (hd.eventually (ge_mem_nhds zero_lt_one))).mono fun _ h ↦ add_le_add h.1 h.2)
  have h2 := _root_.limsup_add_le (isBoundedUnder_of_eventually_ge (a := 0)
      (Eventually.of_forall fun _ ↦ abs_nonneg _)) hg
    (isCoboundedUnder_le_nonneg fun _ ↦ abs_nonneg _) hd.isBoundedUnder_le
  rw [hd.limsup_eq, add_zero] at h2; exact h1.trans h2

/-- Along any non-bot filter $l$, if $f - g \to 0$ and $|g|$ is bounded above, then
$\limsup_l |f| = \limsup_l |g|$. -/
theorem limsup_abs_eq_of_tendsto_sub_zero {α : Type*} {l : Filter α} [l.NeBot] {f g : α → ℝ}
    (hfg : Tendsto (fun t ↦ f t - g t) l (𝓝 0)) (hg : l.IsBoundedUnder (· ≤ ·) (fun t ↦ |g t|)) :
    limsup (fun t ↦ |f t|) l = limsup (fun t ↦ |g t|) l :=
  le_antisymm (limsup_abs_le_of_tendsto_sub_zero hfg hg)
    (limsup_abs_le_of_tendsto_sub_zero (by simpa only [neg_sub, neg_zero] using hfg.neg)
      (isBoundedUnder_le_abs_of_tendsto_sub_zero hfg hg))

/-- Transfer `HasGuardedLimsupAbsLe` across a vanishing transient $f - g \to 0$. -/
theorem hasGuardedLimsupAbsLe_of_tendsto_sub_zero {f g : ℝ → ℝ} {B : ℝ}
    (hfg : Tendsto (fun t ↦ f t - g t) atTop (𝓝 0)) (hg : HasGuardedLimsupAbsLe g B) :
    HasGuardedLimsupAbsLe f B :=
  ⟨isBoundedUnder_le_abs_of_tendsto_sub_zero hfg hg.1,
    isCoboundedUnder_le_nonneg fun _ ↦ abs_nonneg _,
    (limsup_abs_eq_of_tendsto_sub_zero hfg hg.1).le.trans hg.2.2⟩

/-- If $\vartheta - \vartheta^\Pi \to 0$ and $|\vartheta^\Pi|$ is bounded above, then
$\limsup |\vartheta(t) + a \sin(\omega t)| = \limsup |\vartheta^\Pi(t) + a \sin(\omega t)|$. -/
theorem limsup_abs_add_sinusoidalDither_eq {ϑ ϑPi : ℝ → ℝ} {a ω : ℝ}
    (hϑ : Tendsto (fun t ↦ ϑ t - ϑPi t) atTop (𝓝 0))
    (hb : IsBoundedUnder (· ≤ ·) atTop (fun t ↦ |ϑPi t|)) :
    limsup (fun t ↦ |ϑ t + sinusoidalDither a ω t|) atTop =
      limsup (fun t ↦ |ϑPi t + sinusoidalDither a ω t|) atTop :=
  limsup_abs_eq_of_tendsto_sub_zero (by simpa only [add_sub_add_right_eq_sub] using hϑ)
    (isBoundedUnder_abs_add_dither hb)

/-- Guarded `limsup` bound on $\vartheta(t) + a \sin(\omega t)$ when
$\vartheta - \vartheta^\Pi \to 0$ and `HasGuardedLimsupAbsLe ϑPi B`. -/
theorem hasGuardedLimsupAbsLe_add_sinusoidalDither {ϑ ϑPi : ℝ → ℝ} {a ω B : ℝ}
    (hϑ : Tendsto (fun t ↦ ϑ t - ϑPi t) atTop (𝓝 0)) (hb : HasGuardedLimsupAbsLe ϑPi B) :
    HasGuardedLimsupAbsLe (fun t ↦ ϑ t + sinusoidalDither a ω t) (B + |a|) := by
  have ⟨M, hM⟩ := hb.1; rw [eventually_map] at hM
  have hPi : HasGuardedLimsupAbsLe (fun t ↦ ϑPi t + sinusoidalDither a ω t) (B + |a|) := by
    refine ⟨isBoundedUnder_abs_add_dither hb.1, isCoboundedUnder_le_nonneg fun _ ↦ abs_nonneg _, ?_⟩
    have hle : limsup (fun t ↦ |ϑPi t + sinusoidalDither a ω t|) atTop ≤
        limsup (fun t ↦ |ϑPi t| + |a|) atTop :=
      limsup_le_limsup (Eventually.of_forall fun t ↦ (abs_add_le _ _).trans
          (add_le_add le_rfl (abs_sinusoidalDither_le a ω t)))
        (isCoboundedUnder_le_nonneg fun _ ↦ abs_nonneg _)
        (isBoundedUnder_of_eventually_le (a := M + |a|) (hM.mono fun _ ht ↦ add_le_add ht le_rfl))
    have hshift : limsup (fun t ↦ |ϑPi t| + |a|) atTop = limsup (fun t ↦ |ϑPi t|) atTop + |a| := by
      simpa only [add_comm] using _root_.limsup_const_add atTop (fun t ↦ |ϑPi t|) |a| hb.1 hb.2.1
    linarith [hb.2.2]
  exact hasGuardedLimsupAbsLe_of_tendsto_sub_zero
    (by simpa only [add_sub_add_right_eq_sub] using hϑ) hPi

theorem limsup_abs_add_sinusoidalDither_le {ϑ ϑPi : ℝ → ℝ} {a ω B : ℝ}
    (hϑ : Tendsto (fun t ↦ ϑ t - ϑPi t) atTop (𝓝 0)) (hb : HasGuardedLimsupAbsLe ϑPi B) :
    limsup (fun t ↦ |ϑ t + sinusoidalDither a ω t|) atTop ≤ B + |a| :=
  (hasGuardedLimsupAbsLe_add_sinusoidalDither hϑ hb).2.2

theorem hasGuardedLimsupAbsLe_add_sinusoidalDither_of_mul_le {ϑ ϑPi : ℝ → ℝ} {a ω C : ℝ}
    (hω : 0 < ω) (hϑ : Tendsto (fun t ↦ ϑ t - ϑPi t) atTop (𝓝 0))
    (hbound : ∀ᶠ t in atTop, ω * |ϑPi t| ≤ C) :
    HasGuardedLimsupAbsLe (fun t ↦ ϑ t + sinusoidalDither a ω t) (C / ω + |a|) :=
  hasGuardedLimsupAbsLe_add_sinusoidalDither hϑ <| hasGuardedLimsupAbsLe_of_eventually_le <|
    hbound.mono fun _ ht ↦ (le_div_iff₀ hω).mpr (by rwa [mul_comm])

private lemma limsup_sq_nonneg_eq {f : ℝ → ℝ} (hf_nn : ∀ t, 0 ≤ f t)
    (hf_bdd : IsBoundedUnder (· ≤ ·) atTop f) :
    limsup (fun t ↦ f t ^ 2) atTop = limsup f atTop ^ 2 := by
  have hmap : limsup (fun t ↦ (max (f t) 0) ^ 2) atTop = (max (limsup f atTop) 0) ^ 2 :=
    (Monotone.map_limsSup_of_continuousAt (F := atTop.map f)
      (fun _ _ h ↦ pow_le_pow_left₀ (le_max_right _ _) (max_le_max_right 0 h) 2)
      ((continuous_id.max continuous_const).pow 2).continuousAt hf_bdd
      (isCoboundedUnder_le_nonneg hf_nn)).symm
  rwa [show (fun t ↦ (max (f t) 0) ^ 2) = fun t ↦ f t ^ 2 from
    funext fun t ↦ by rw [max_eq_left (hf_nn t)],
    max_eq_left (le_limsup_of_frequently_le (Eventually.of_forall hf_nn).frequently hf_bdd)] at hmap

private lemma abs_ditheredQuadraticOutput_sub (yStar H a ω : ℝ) (ϑ : ℝ → ℝ) :
    (fun t ↦ |ditheredQuadraticOutput yStar H (ϑ t) a ω t - yStar|) =
      fun t ↦ (|H| / 2) * |ϑ t + sinusoidalDither a ω t| ^ 2 := funext fun t ↦ by
  simp only [ditheredQuadraticOutput_apply, sinusoidalDither_apply, add_sub_cancel_left,
    abs_mul, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_pow]

private lemma limsup_abs_quadratic_eq_mul_sq {ϑ : ℝ → ℝ} {yStar H a ω : ℝ}
    (hb : IsBoundedUnder (· ≤ ·) atTop (fun t ↦ |ϑ t + sinusoidalDither a ω t|)) :
    limsup (fun t ↦ |ditheredQuadraticOutput yStar H (ϑ t) a ω t - yStar|) atTop =
      (|H| / 2) * limsup (fun t ↦ |ϑ t + sinusoidalDither a ω t|) atTop ^ 2 := by
  have ⟨M, hM⟩ := hb; rw [eventually_map] at hM
  rw [abs_ditheredQuadraticOutput_sub,
    limsup_const_mul_of_nonneg (div_nonneg (abs_nonneg H) (by norm_num))
      (isBoundedUnder_of_eventually_le (hM.mono fun _ ht ↦ pow_le_pow_left₀ (abs_nonneg _) ht 2))
      (isCoboundedUnder_le_nonneg fun _ ↦ sq_nonneg _),
    limsup_sq_nonneg_eq (fun _ ↦ abs_nonneg _) hb]

/-- Perturbation invariance for quadratic outputs: if $\vartheta - \vartheta^\Pi \to 0$ and
$|\vartheta^\Pi|$ is bounded above, then $\limsup |y(t) - y^\ast| = \limsup |y^\Pi(t) - y^\ast|$.
-/
theorem limsup_abs_quadratic_dithered_eq {ϑ ϑPi : ℝ → ℝ} {yStar H a ω : ℝ}
    (hϑ : Tendsto (fun t ↦ ϑ t - ϑPi t) atTop (𝓝 0))
    (hb : IsBoundedUnder (· ≤ ·) atTop (fun t ↦ |ϑPi t|)) :
    limsup (fun t ↦ |ditheredQuadraticOutput yStar H (ϑ t) a ω t - yStar|) atTop =
      limsup (fun t ↦ |ditheredQuadraticOutput yStar H (ϑPi t) a ω t - yStar|) atTop := by
  rw [limsup_abs_quadratic_eq_mul_sq
      (isBoundedUnder_abs_add_dither (isBoundedUnder_le_abs_of_tendsto_sub_zero hϑ hb)),
    limsup_abs_quadratic_eq_mul_sq (isBoundedUnder_abs_add_dither hb),
    limsup_abs_add_sinusoidalDither_eq hϑ hb]

/-- Sharp guarded `limsup` bound on $|y(t) - y^\ast|$:
$\limsup_{t \to \infty} |y(t) - y^\ast| \le \frac{|H|}{2} (B + |a|)^2$. -/
theorem hasGuardedLimsupAbsLe_quadratic_dithered {ϑ ϑPi : ℝ → ℝ} {yStar H a ω B : ℝ}
    (hϑ : Tendsto (fun t ↦ ϑ t - ϑPi t) atTop (𝓝 0)) (hb : HasGuardedLimsupAbsLe ϑPi B) :
    HasGuardedLimsupAbsLe (fun t ↦ ditheredQuadraticOutput yStar H (ϑ t) a ω t - yStar)
      ((|H| / 2) * (B + |a|) ^ 2) := by
  have hlin := hasGuardedLimsupAbsLe_add_sinusoidalDither (a := a) (ω := ω) hϑ hb
  have ⟨M, hM⟩ := hlin.1; rw [eventually_map] at hM
  have hH2 : 0 ≤ |H| / 2 := div_nonneg (abs_nonneg H) (by norm_num)
  have hbdd : IsBoundedUnder (· ≤ ·) atTop
      (fun t ↦ |ditheredQuadraticOutput yStar H (ϑ t) a ω t - yStar|) := by
    rw [abs_ditheredQuadraticOutput_sub]
    exact isBoundedUnder_of_eventually_le
      (hM.mono fun _ ht ↦ mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) ht 2) hH2)
  refine ⟨hbdd, isCoboundedUnder_le_nonneg fun _ ↦ abs_nonneg _, ?_⟩
  rw [limsup_abs_quadratic_eq_mul_sq hlin.1]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlin.limsup_nonneg hlin.2.2 2) hH2

/-- Separated quadratic bound $|H| (B^2 + a^2)$ via $(B + |a|)^2 \le 2 (B^2 + a^2)$. -/
theorem hasGuardedLimsupAbsLe_quadratic_dithered_sq_sum {ϑ ϑPi : ℝ → ℝ} {yStar H a ω B : ℝ}
    (hϑ : Tendsto (fun t ↦ ϑ t - ϑPi t) atTop (𝓝 0)) (hb : HasGuardedLimsupAbsLe ϑPi B) :
    HasGuardedLimsupAbsLe (fun t ↦ ditheredQuadraticOutput yStar H (ϑ t) a ω t - yStar)
      (|H| * (B ^ 2 + a ^ 2)) :=
  (hasGuardedLimsupAbsLe_quadratic_dithered hϑ hb).mono <| by
    have : (B + |a|) ^ 2 ≤ 2 * (B ^ 2 + a ^ 2) := by nlinarith [sq_abs a, sq_nonneg (B - |a|)]
    nlinarith [abs_nonneg H]

private lemma eventually_abs_sin_sq_mem_Icc (ω : ℝ) :
    ∀ᶠ t in atTop, |Real.sin (ω * t) ^ 2| ∈ Set.Icc (0 : ℝ) 1 :=
  Eventually.of_forall fun _ ↦ by
    rw [abs_of_nonneg (sq_nonneg _)]; exact ⟨sq_nonneg _, Real.sin_sq_le_one _⟩

/-- For every nonzero angular frequency $\omega \neq 0$,
$\limsup_{t \to \infty} |\sin(\omega t)^2| = 1$. -/
theorem limsup_abs_sin_sq_eq_one {ω : ℝ} (hω : ω ≠ 0) :
    limsup (fun t ↦ |Real.sin (ω * t) ^ 2|) atTop = 1 := by
  have hIcc := eventually_abs_sin_sq_mem_Icc ω
  refine le_antisymm (limsup_le_of_eventually_mem_Icc hIcc)
    (le_limsup_of_frequently_le ?_ (isBoundedUnder_le_of_eventually_mem_Icc hIcc))
  rw [frequently_atTop]; intro M; have hωa : 0 < |ω| := abs_pos.mpr hω
  obtain ⟨n, hn⟩ := exists_nat_gt ((M * |ω| - Real.pi / 2) / (2 * Real.pi))
  refine ⟨(Real.pi / 2 + 2 * Real.pi * (n : ℝ)) / |ω|,
    (le_div_iff₀ hωa).mpr (by linarith [(div_lt_iff₀ Real.two_pi_pos).mp hn]), ?_⟩
  have hsin : ∀ x : ℝ, Real.sin (ω * x) ^ 2 = Real.sin (|ω| * x) ^ 2 := fun x ↦ by
    rcases lt_or_gt_of_ne hω with h | h
    · rw [abs_of_neg h, neg_mul, Real.sin_neg, neg_sq]
    · rw [abs_of_pos h]
  rw [abs_of_nonneg (sq_nonneg _), hsin, mul_div_cancel₀ _ hωa.ne',
    show Real.pi / 2 + 2 * Real.pi * (n : ℝ) = Real.pi / 2 + (n : ℕ) * (2 * Real.pi) by ring,
    Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]; norm_num

/-- Exact output oscillation amplitude at zero estimation error ($\vartheta \equiv 0$):
$\limsup_{t \to \infty} |y(t) - y^\ast| = \frac{|H|}{2} a^2$ for every $\omega \neq 0$. -/
theorem limsup_abs_ditheredQuadraticOutput_zero {ω : ℝ} (hω : ω ≠ 0) (yStar H a : ℝ) :
    limsup (fun t ↦ |ditheredQuadraticOutput yStar H 0 a ω t - yStar|) atTop =
      (|H| / 2) * a ^ 2 := by
  have hIcc := eventually_abs_sin_sq_mem_Icc ω
  rw [show (fun t ↦ |ditheredQuadraticOutput yStar H 0 a ω t - yStar|) =
      fun t ↦ ((|H| / 2) * a ^ 2) * |Real.sin (ω * t) ^ 2| from funext fun t ↦ by
        simp only [ditheredQuadraticOutput_apply, zero_add, add_sub_cancel_left, mul_pow, abs_mul,
          abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_nonneg (sq_nonneg a)]; ring,
    limsup_const_mul_of_nonneg (mul_nonneg (div_nonneg (abs_nonneg H) (by norm_num)) (sq_nonneg a))
      (isBoundedUnder_le_of_eventually_mem_Icc hIcc)
      (isCoboundedUnder_le_of_eventually_mem_Icc hIcc), limsup_abs_sin_sq_eq_one hω, mul_one]

/-- Canonical two-parameter asymptotic filter: $a \to 0$ ($a \neq 0$) and $\omega \to +\infty$. -/
def twoParamAsympFilter : Filter (ℝ × ℝ) := 𝓝[≠] (0 : ℝ) ×ˢ atTop

theorem twoParamAsympFilter_def : twoParamAsympFilter = 𝓝[≠] (0 : ℝ) ×ˢ atTop := rfl

/-- `twoParamAsympFilter` is non-bot (`NeBot`). -/
instance instNeBotTwoParamAsympFilter : twoParamAsympFilter.NeBot := by
  rw [twoParamAsympFilter_def]; exact prod_neBot.mpr ⟨inferInstance, inferInstance⟩

/-- Explicit $\delta$-$\omega_0$ characterization of `twoParamAsympFilter`. -/
theorem eventually_twoParamAsympFilter_iff {P : ℝ × ℝ → Prop} :
    (∀ᶠ p in twoParamAsympFilter, P p) ↔
      ∃ δ > 0, ∃ ω₀ : ℝ, ∀ a ω, 0 < |a| → |a| < δ → ω₀ ≤ ω → P (a, ω) := by
  rw [twoParamAsympFilter_def, eventually_prod_iff]
  refine ⟨fun ⟨_, hpa, _, hpω, h⟩ ↦ ?_, fun ⟨δ, hδ, ω₀, h⟩ ↦ ?_⟩
  · rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hpa
    rcases hpa with ⟨δ, hδ, hpa'⟩; rcases eventually_atTop.mp hpω with ⟨ω₀, hpω'⟩
    exact ⟨δ, hδ, ω₀, fun a ω ha0 haδ hω ↦
      h (hpa' (by simpa only [Real.dist_eq, sub_zero] using haδ) (abs_pos.mp ha0)) (hpω' ω hω)⟩
  · refine ⟨fun a ↦ 0 < |a| ∧ |a| < δ, ?_, fun ω ↦ ω₀ ≤ ω, eventually_ge_atTop ω₀,
      fun {a} ha {ω} hω ↦ h a ω ha.1 ha.2 hω⟩
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
    exact ⟨δ, hδ, fun a haδ ha0 ↦
      ⟨abs_pos.mpr ha0, by simpa only [Real.dist_eq, sub_zero] using haδ⟩⟩

/-- Guarded two-parameter asymptotic order along `twoParamAsympFilter`. -/
def HasGuardedAsymptoticOrderTwo (F : ℝ → ℝ → ℝ → ℝ) (G : ℝ → ℝ → ℝ) : Prop :=
  ∃ K ≥ 0, ∀ᶠ p : ℝ × ℝ in twoParamAsympFilter, HasGuardedLimsupAbsLe (F p.1 p.2) (K * |G p.1 p.2|)

theorem hasGuardedAsymptoticOrderTwo_def (F : ℝ → ℝ → ℝ → ℝ) (G : ℝ → ℝ → ℝ) :
    HasGuardedAsymptoticOrderTwo F G = (∃ K ≥ 0, ∀ᶠ p : ℝ × ℝ in twoParamAsympFilter,
      HasGuardedLimsupAbsLe (F p.1 p.2) (K * |G p.1 p.2|)) := rfl

@[simp, grind =] theorem hasGuardedAsymptoticOrderTwo_iff (F : ℝ → ℝ → ℝ → ℝ) (G : ℝ → ℝ → ℝ) :
    HasGuardedAsymptoticOrderTwo F G ↔ ∃ K ≥ 0, ∀ᶠ p : ℝ × ℝ in twoParamAsympFilter,
      HasGuardedLimsupAbsLe (F p.1 p.2) (K * |G p.1 p.2|) := Iff.rfl

/-- Bridge to `Asymptotics.IsBigO`: guarded two-parameter asymptotic order implies
$\limsup_{t \to \infty} |F(a, \omega, t)| = O(G(a, \omega))$ along `twoParamAsympFilter`. -/
theorem HasGuardedAsymptoticOrderTwo.isBigO_limsup {F : ℝ → ℝ → ℝ → ℝ} {G : ℝ → ℝ → ℝ}
    (h : HasGuardedAsymptoticOrderTwo F G) :
    Asymptotics.IsBigO twoParamAsympFilter
      (fun p : ℝ × ℝ ↦ limsup (fun t ↦ |F p.1 p.2 t|) atTop) (Function.uncurry G) := by
  rcases h with ⟨K, _, hev⟩; rw [Asymptotics.isBigO_iff]
  exact ⟨K, hev.mono fun p hp ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg hp.limsup_nonneg, Function.uncurry_apply_pair,
      Real.norm_eq_abs]; exact hp.2.2⟩

theorem hasGuardedAsymptoticOrderTwo_of_eventually_le {F : ℝ → ℝ → ℝ → ℝ} {G : ℝ → ℝ → ℝ}
    {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ᶠ p : ℝ × ℝ in twoParamAsympFilter, ∀ᶠ t in atTop, |F p.1 p.2 t| ≤ K * |G p.1 p.2|) :
    HasGuardedAsymptoticOrderTwo F G :=
  ⟨K, hK, h.mono fun _ hp ↦ hasGuardedLimsupAbsLe_of_eventually_le hp⟩

private lemma eventually_snd_pos_twoParam : ∀ᶠ p : ℝ × ℝ in twoParamAsympFilter, 0 < p.2 :=
  eventually_twoParamAsympFilter_iff.mpr ⟨1, one_pos, 1, fun _ _ _ _ hω ↦ by linarith⟩

/-- Two-parameter asymptotic order $O(|a| + 1/\omega)$ for $\vartheta(t) + a \sin(\omega t)$. -/
theorem hasGuardedAsymptoticOrderTwo_add_sinusoidalDither {ϑ ϑPi : ℝ → ℝ → ℝ → ℝ} {C : ℝ}
    (hϑ : ∀ᶠ p : ℝ × ℝ in twoParamAsympFilter,
      Tendsto (fun t ↦ ϑ p.1 p.2 t - ϑPi p.1 p.2 t) atTop (𝓝 0))
    (hb : ∀ᶠ p : ℝ × ℝ in twoParamAsympFilter, HasGuardedLimsupAbsLe (ϑPi p.1 p.2) (C / p.2)) :
    HasGuardedAsymptoticOrderTwo (fun a ω t ↦ ϑ a ω t + sinusoidalDither a ω t)
      (fun a ω ↦ |a| + 1 / ω) := by
  refine ⟨max C 1, zero_le_one.trans (le_max_right C 1), ?_⟩
  filter_upwards [hϑ, hb, eventually_snd_pos_twoParam] with p hpϑ hpb hω
  refine (hasGuardedLimsupAbsLe_add_sinusoidalDither hpϑ hpb).mono ?_
  rw [abs_of_nonneg (a := |p.1| + 1 / p.2) (add_nonneg (abs_nonneg _) (by positivity))]
  have h1 : C / p.2 ≤ max C 1 * (1 / p.2) := by
    rw [mul_one_div]; exact div_le_div_of_nonneg_right (le_max_left C 1) hω.le
  linarith [le_mul_of_one_le_left (abs_nonneg p.1) (le_max_right C 1),
    mul_add (max C 1) |p.1| (1 / p.2)]

/-- Two-parameter asymptotic order $O(a^2 + 1/\omega^2)$ for the output error $y(t) - y^\ast$. -/
theorem hasGuardedAsymptoticOrderTwo_quadratic_dithered {ϑ ϑPi : ℝ → ℝ → ℝ → ℝ} {yStar H C : ℝ}
    (hϑ : ∀ᶠ p : ℝ × ℝ in twoParamAsympFilter,
      Tendsto (fun t ↦ ϑ p.1 p.2 t - ϑPi p.1 p.2 t) atTop (𝓝 0))
    (hb : ∀ᶠ p : ℝ × ℝ in twoParamAsympFilter, HasGuardedLimsupAbsLe (ϑPi p.1 p.2) (C / p.2)) :
    HasGuardedAsymptoticOrderTwo
      (fun a ω t ↦ ditheredQuadraticOutput yStar H (ϑ a ω t) a ω t - yStar)
      (fun a ω ↦ a ^ 2 + 1 / ω ^ 2) := by
  refine ⟨|H| * max (C ^ 2) 1, mul_nonneg (abs_nonneg H) (zero_le_one.trans (le_max_right _ _)), ?_⟩
  filter_upwards [hϑ, hb, eventually_snd_pos_twoParam] with p hpϑ hpb hω
  refine (hasGuardedLimsupAbsLe_quadratic_dithered_sq_sum hpϑ hpb).mono ?_
  rw [abs_of_nonneg (a := p.1 ^ 2 + 1 / p.2 ^ 2) (by positivity), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg H)
  have h1 : (C / p.2) ^ 2 ≤ max (C ^ 2) 1 * (1 / p.2 ^ 2) := by
    rw [div_pow, mul_one_div]; exact div_le_div_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
  linarith [le_mul_of_one_le_left (sq_nonneg p.1) (le_max_right (C ^ 2) 1),
    mul_add (max (C ^ 2) 1) (p.1 ^ 2) (1 / p.2 ^ 2)]
end GuardedLimsup

/-! ### Non-vacuity and sharpness witnesses -/
section Witnesses

/-- Positive witness for `IsLowPassFilterSol`: $U(t) = 1 + e^{-c t}$ with $U(0) = 2$. -/
theorem exists_isLowPassFilterSol_witness (c : ℝ) :
    ∃ U : ℝ → ℝ, U 0 = 2 ∧ IsLowPassFilterSol c (fun _ ↦ 1) U :=
  ⟨fun t ↦ 1 + Real.exp (-c * t), by simp; norm_num, fun t ↦
    (((Real.hasDerivAt_exp (-c * t)).comp t
      ((hasDerivAt_id t).const_mul (-c))).const_add (1 : ℝ)).congr_deriv (by ring)⟩

/-- Negative witness for `IsLowPassFilterSol`: for $c \neq 0$, a constant $U_0 \neq u_0$ fails. -/
theorem not_isLowPassFilterSol_const_ne {c u₀ U₀ : ℝ} (hc : c ≠ 0) (hne : U₀ ≠ u₀) :
    ¬ IsLowPassFilterSol c (fun _ ↦ u₀) (fun _ ↦ U₀) := fun h ↦ by
  have hd : (0 : ℝ) = -c * U₀ + c * u₀ := (hasDerivAt_const 0 U₀).unique (h 0)
  exact hne (sub_eq_zero.mp ((mul_eq_zero.mp (by linarith : c * (U₀ - u₀) = 0)).resolve_left hc))

/-- Positive witness for `HasGuardedLimsupAbsLe`: $f(t) = \frac{1}{10} \sin(10 t)$. -/
theorem exists_hasGuardedLimsupAbsLe_witness :
    ∃ f : ℝ → ℝ, f (Real.pi / 20) = 1 / 10 ∧ HasGuardedLimsupAbsLe f (1 / 10) := by
  refine ⟨sinusoidalDither (1 / 10) 10, ?_, hasGuardedLimsupAbsLe_of_eventually_le
    (Eventually.of_forall fun t ↦ by
      simpa only [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 10)] using
        abs_sinusoidalDither_le (1 / 10) 10 t)⟩
  simp only [sinusoidalDither_apply]
  rw [show (10 : ℝ) * (Real.pi / 20) = Real.pi / 2 by ring, Real.sin_pi_div_two, mul_one]

private lemma not_eventually_abs_le (a : ℝ) : ¬ ∀ᶠ t : ℝ in atTop, |t| ≤ a := fun ha ↦ by
  rcases eventually_atTop.mp ha with ⟨M, hM⟩
  linarith [hM (max M (|a| + 1)) (le_max_left _ _), le_max_right M (|a| + 1),
    le_abs_self a, le_abs_self (max M (|a| + 1))]

/-- Mathlib's totalized `sInf ∅ = 0` gives `Filter.limsup (fun t : ℝ ↦ |t|) atTop = 0`. -/
theorem limsup_abs_id_eq_zero : limsup (fun t : ℝ ↦ |t|) atTop = 0 := by
  have hempty : {a : ℝ | ∀ᶠ t in atTop, |t| ≤ a} = ∅ := by
    ext a; simp only [Set.mem_ofPred_eq, mem_empty_iff_false, iff_false]
    exact not_eventually_abs_le a
  change sInf {a : ℝ | ∀ᶠ t in atTop, |t| ≤ a} = 0; rw [hempty, Real.sInf_empty]

/-- Negative witness showing the boundedness guard is essential: `id` fails
`HasGuardedLimsupAbsLe id B` for every $B \in \mathbb{R}$, despite `limsup_abs_id_eq_zero`. -/
theorem not_hasGuardedLimsupAbsLe_id (B : ℝ) : ¬ HasGuardedLimsupAbsLe id B := fun h ↦
  let ⟨M, hM⟩ := h.1; not_eventually_abs_le M (by simpa only [eventually_map, id_eq] using hM)

/-- Positive witness for `HasGuardedAsymptoticOrderTwo`: $F(a, \omega, t) = a \sin(\omega t)$. -/
theorem exists_hasGuardedAsymptoticOrderTwo_witness :
    ∃ F : ℝ → ℝ → ℝ → ℝ, (∀ a ω : ℝ, ω ≠ 0 → F a ω (Real.pi / (2 * ω)) = a) ∧
      HasGuardedAsymptoticOrderTwo F (fun a ω ↦ |a| + 1 / ω) := by
  refine ⟨sinusoidalDither, fun a ω hω ↦ ?_,
    hasGuardedAsymptoticOrderTwo_of_eventually_le (K := 1) zero_le_one ?_⟩
  · simp only [sinusoidalDither_apply]
    rw [show ω * (Real.pi / (2 * ω)) = Real.pi / 2 by field_simp [hω], Real.sin_pi_div_two, mul_one]
  · rw [eventually_twoParamAsympFilter_iff]
    refine ⟨1, one_pos, 1, fun a ω _ _ hω ↦ Eventually.of_forall fun t ↦ ?_⟩
    rw [one_mul, abs_of_nonneg (add_nonneg (abs_nonneg a) (by positivity))]
    exact (abs_sinusoidalDither_le a ω t).trans (le_add_of_nonneg_right (by positivity))

/-- Negative witness for `HasGuardedAsymptoticOrderTwo`: $(a, \omega, t) \mapsto t$ fails for
every rate function $G$. -/
theorem not_hasGuardedAsymptoticOrderTwo_id (G : ℝ → ℝ → ℝ) :
    ¬ HasGuardedAsymptoticOrderTwo (fun _ _ t ↦ t) G := fun ⟨K, _, hev⟩ ↦
  let ⟨p, hp⟩ := hev.exists; not_hasGuardedLimsupAbsLe_id (K * |G p.1 p.2|) hp

/-- Active witness for exact single-period demodulation averaging with
$H = -1$, $a = 1/10$, $\omega = 10$, $y^\ast = 2$, $\vartheta = 3$, and arbitrary shift $t_0$. -/
theorem demodulation_averaging_witness (t₀ : ℝ) :
    Dynamics.periodAverage (ditherPeriod 10) (fun t ↦ gradientDemodulator (1 / 10) 10 t *
      ditheredQuadraticOutput 2 (-1) 3 (1 / 10) 10 t) = -3 ∧
    Dynamics.periodAverage (ditherPeriod 10) (fun t ↦ hessianDemodulator (1 / 10) 10 t *
      ditheredQuadraticOutput 2 (-1) 3 (1 / 10) 10 t) = -1 ∧
    shiftedPeriodAverage (ditherPeriod 10) t₀ (fun t ↦ gradientDemodulator (1 / 10) 10 t *
      ditheredQuadraticOutput 2 (-1) 3 (1 / 10) 10 t) = -3 ∧
    shiftedPeriodAverage (ditherPeriod 10) t₀ (fun t ↦ hessianDemodulator (1 / 10) 10 t *
      ditheredQuadraticOutput 2 (-1) 3 (1 / 10) 10 t) = -1 := by
  have ⟨ha, hω⟩ : (1 / 10 : ℝ) ≠ 0 ∧ (10 : ℝ) ≠ 0 := by norm_num
  exact ⟨by
      simpa using periodAverage_gradientDemodulator_mul_ditheredQuadraticOutput ha hω 2 (-1) 3,
    periodAverage_hessianDemodulator_mul_ditheredQuadraticOutput ha hω 2 (-1) 3,
    by simpa using
      shiftedPeriodAverage_gradientDemodulator_mul_ditheredQuadraticOutput ha hω 2 (-1) 3 t₀,
    shiftedPeriodAverage_hessianDemodulator_mul_ditheredQuadraticOutput ha hω 2 (-1) 3 t₀⟩
end Witnesses
end
end ODE
